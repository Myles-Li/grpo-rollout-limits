"""Optional training replay. Uses one device. No downloads or saved models."""
import argparse
import csv
import hashlib
from pathlib import Path
import struct
import time

from protocol import COLUMNS, EXTRA, REGIMES, SPLIT_SEED, plan, sizes, weights


def split(torch, device):
    ids = torch.randperm(10000, generator=torch.Generator().manual_seed(SPLIT_SEED))
    raw = ids.tolist()
    print("split SHA256", hashlib.sha256(struct.pack("<10000H", *raw)).hexdigest())
    seen = set(raw[:8000])
    if len(set(raw)) != 10000:
        raise ValueError("Not a permutation")
    reverse = [(i % 100)*100 + i//100 in seen for i in raw[8000:]]
    print("held-out ordered pairs with reversed training pair", sum(reverse))
    ids = ids.to(device)
    a, b = ids // 100, ids % 100
    digits = torch.stack([a//10, a%10, b//10, b%10], 1)
    x = torch.nn.functional.one_hot(digits, 10).float().flatten(1)
    sums = (a+b) % 100
    y = torch.stack([sums//10, sums%10], 1)
    return x, y, torch.tensor(reverse, device=device)


def coefficients(torch, group, length, table, hit):
    correct = torch.zeros_like(length).scatter_add_(0, group, hit.long())
    contrast = table[length-7, correct]*.5
    return torch.where(hit, (contrast/correct.clamp(min=1))[group],
                       (-contrast/(length-correct).clamp(min=1))[group])


def verify_coefficients(torch, device):
    """Check every binary outcome in both table sizes, including pure groups."""
    for kind in ("mix", "repair"):
        ref = weights(kind)
        table = torch.tensor(ref, dtype=torch.float32, device=device)
        for n in (7, 8):
            ids = torch.arange(1 << n, device=device)
            values = ((ids[:, None] >> torch.arange(n, device=device)) & 1).bool()
            group = ids.repeat_interleave(n)
            actual = coefficients(torch, group, torch.full_like(ids, n),
                                  table, values.flatten()).view(-1, n)
            # Rebuild the signed contrast with scalar counts and Python arithmetic.
            expected = []
            for i in range(1 << n):
                k = i.bit_count()
                w = ref[n-7][k]
                expected.append([w/(2*k) if (i >> j) & 1 else -w/(2*(n-k))
                                 for j in range(n)])
            torch.testing.assert_close(actual, torch.tensor(expected, device=device),
                                       rtol=0, atol=5e-8)
    print("per-answer coefficient checks passed")


def train(torch, data, steps, lr, seed, method):
    x, y, reverse = data
    device = x.device
    nn = torch.nn
    torch.manual_seed(seed)
    net = nn.Sequential(nn.Linear(40, 96), nn.SiLU(), nn.Linear(96, 96),
                        nn.SiLU(), nn.Linear(96, 20)).to(device)
    opt = torch.optim.AdamW(net.parameters(), lr=lr, weight_decay=.01,
                            fused=device.type == "cuda")
    layout = sizes(method)
    n = torch.tensor(layout, device=device)
    group = torch.arange(len(layout)).repeat_interleave(torch.tensor(layout)).to(device)
    table = torch.tensor(weights(method), device=device, dtype=torch.float32)
    prompts = torch.Generator(device=device).manual_seed(4071 + seed)
    answers = torch.Generator(device=device).manual_seed(7711 + seed)

    def clock():
        if device.type == "cuda":
            torch.cuda.synchronize()
        return time.perf_counter()

    def update():
        chosen = torch.randint(8000, (len(layout),), generator=prompts, device=device)
        logp = net(x[chosen]).reshape(-1, 2, 10).log_softmax(-1)[group]
        with torch.no_grad():
            noise = torch.empty_like(logp).exponential_(generator=answers)
            action = (logp-noise.log()).argmax(-1)
            hit = (action == y[chosen][group]).all(-1)
            scale = coefficients(torch, group, n, table, hit)
        selected = logp.gather(2, action[..., None]).squeeze(2).sum(1)
        loss = -(selected*scale).sum()/len(layout)
        opt.zero_grad(set_to_none=True)
        loss.backward()
        opt.step()

    row = dict(steps=steps, lr=lr, seed=seed, method=method, groups=len(layout),
               answers=steps*sum(layout), seconds=0.)
    for q in range(1, 5):
        start = clock()
        for _ in range(steps//4):
            update()
        row["seconds"] += clock()-start
        with torch.no_grad():
            logits = net(x[8000:]).view(-1, 2, 10)
            test = y[8000:]
            p = logits.softmax(2).gather(2, test[..., None]).squeeze(2).prod(1)
            row[f"prob_{q}"] = float(p.mean())
            row[f"greedy_{q}"] = float((logits.argmax(-1) == test).all(1).float().mean())
            if q == 4:
                row["reverse_prob"] = float(p[reverse].mean())
                row["unseen_prob"] = float(p[~reverse].mean())
    return row


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--device", choices=("cpu", "cuda"), required=True)
    parser.add_argument("--smoke", action="store_true", help="check the split, weights and 12 updates per method")
    parser.add_argument("--out", type=Path, help="new CSV path, never overwritten")
    parser.add_argument("--steps", type=int, choices=[r[0] for r in REGIMES])
    parser.add_argument("--seed", type=int, help="one seed within a selected schedule")
    args = parser.parse_args()
    if args.smoke and any([args.out, args.steps, args.seed]):
        parser.error("--smoke takes only --device")
    if not args.smoke and (not args.out or args.out.exists()):
        parser.error("give a new --out path")
    tasks = [job for job in plan() if args.steps in (None, job[0]) and
             args.seed in (None, job[2])]
    if not tasks:
        parser.error("seed outside that schedule")

    import torch
    torch.set_num_threads(1)
    torch.set_num_interop_threads(1)
    if args.device == "cuda":
        if not torch.cuda.is_available():
            parser.error("CUDA required for this mode")
        torch.backends.cuda.matmul.allow_tf32 = False
        torch.backends.cudnn.allow_tf32 = False
    print("torch", torch.__version__, args.device)
    data = split(torch, args.device)
    verify_coefficients(torch, args.device)

    def warmup(first):
        order = ("short", "full", "repair", "mix") if first else ("full", "repair", "short", "mix")
        for method in order:
            train(torch, data, 12, .004, 900 if first else 910, method)
        print("warm-up complete", flush=True)

    if args.smoke:
        warmup(True)
        return
    warmed = set()
    with args.out.open("x", newline="", encoding="utf-8") as stream:
        rows = csv.DictWriter(stream, fieldnames=COLUMNS + EXTRA, lineterminator="\n")
        rows.writeheader()
        for job in tasks:
            first = job[0] == 400
            if first not in warmed:
                warmup(first)
                warmed.add(first)
            row = train(torch, data, *job)
            rows.writerow(row)
            stream.flush()
            print(*job, row["prob_4"], flush=True)


if __name__ == "__main__":
    main()

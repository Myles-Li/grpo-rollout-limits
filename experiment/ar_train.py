"""Optional two-token policy replay. Use one device and one process per stage."""
import argparse
import hashlib
import json
from pathlib import Path
import struct
import time

import torch
from torch import nn

import train
from ar_analyze import DESIGN, SPLITS, plan, sha
from protocol import sizes, weights


class Policy(nn.Module):
    def __init__(self):
        super().__init__()
        self.hidden = nn.Sequential(nn.Linear(40, 96), nn.SiLU(), nn.Linear(96, 96), nn.SiLU())
        self.first = nn.Linear(96, 10)
        self.embed = nn.Embedding(10, 96)
        self.last = nn.Sequential(nn.SiLU(), nn.Linear(96, 10))

    def second(self, hidden, tens):
        return self.last(hidden + self.embed(tens)).log_softmax(-1)


def dataset(stage, device):
    seed = DESIGN[stage][0]
    saved = train.SPLIT_SEED
    try:
        train.SPLIT_SEED = seed
        x, target, reverse = train.split(torch, device)
    finally:
        train.SPLIT_SEED = saved
    # Decode the inputs to check the permutation, labels and reversal mask independently.
    ids = []
    for a, b, c, d in x.view(-1, 4, 10).argmax(-1).tolist():
        ids.append(1000*a + 100*b + 10*c + d)
    digest, nreverse, nunordered = SPLITS[seed]
    if hashlib.sha256(struct.pack("<10000H", *ids)).hexdigest() != digest:
        raise ValueError("Unexpected CPU permutation for this PyTorch build")
    if target.tolist() != [list(divmod(sum(divmod(i, 100)) % 100, 10)) for i in ids]:
        raise ValueError("Addition labels")
    pool = set(ids[:8000])
    test = set(ids[8000:])
    mask = [(i % 100)*100 + i//100 in pool for i in ids[8000:]]
    if reverse.tolist() != mask or sum(mask) != nreverse:
        raise ValueError("Reverse-pair mask")
    unseen = {i for i, hit in zip(ids[8000:], mask) if not hit}
    facts = {tuple(sorted(divmod(i, 100))) for i in unseen}
    if len(facts) != nunordered:
        raise ValueError("Unordered pair count")
    print(stage, "neither order in pool", len(unseen), "unordered", len(facts))
    return (x, target, reverse), (pool, test, unseen, facts)


@torch.no_grad()
def evaluate(model, x, y, reverse):
    h = model.hidden(x)
    log_a = model.first(h).log_softmax(-1)
    idx = torch.arange(len(y), device=x.device)
    log_b = model.second(h, y[:, 0])
    exact = (log_a[idx, y[:, 0]] + log_b[idx, y[:, 1]]).exp()
    first = log_a.argmax(1)
    second = model.second(h, first).argmax(1)
    greedy = ((first == y[:, 0]) & (second == y[:, 1])).float()
    # Score all 100 paths. This does not use the greedy first symbol.
    kernels = model.second(h[:, None, :], torch.arange(10, device=x.device)[None, :])
    joint = (log_a[:, :, None] + kernels).exp()
    torch.testing.assert_close(joint.sum((1, 2)), torch.ones_like(exact), rtol=0, atol=2e-6)
    torch.testing.assert_close(exact, joint[idx, y[:, 0], y[:, 1]], rtol=1e-5, atol=2e-6)
    tv = (kernels.exp() - kernels.exp().roll(1, 1)).abs().sum(-1).mean()/2
    return dict(prob=exact.mean().item(), greedy=greedy.mean().item(),
                no_reverse=exact[~reverse].mean().item(), sensitivity=tv.item())


@torch.no_grad()
def sample(logp, generator):
    noise = torch.empty_like(logp).exponential_(generator=generator)
    return (logp - noise.log()).argmax(-1)


def run(data, steps, lr, seed, method):
    x, y, reverse = data
    device = x.device
    torch.manual_seed(seed)
    model = Policy().to(device)
    opt = torch.optim.AdamW(model.parameters(), lr=lr, weight_decay=.01, fused=device.type == "cuda")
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

    points = []
    elapsed = 0.
    for _ in range(4):
        start = clock()
        for _ in range(steps//4):
            chosen = torch.randint(8000, (len(layout),), generator=prompts, device=device)
            h = model.hidden(x[chosen])
            first = model.first(h).log_softmax(-1)[group]
            a = sample(first, answers)
            second = model.second(h[group], a)
            b = sample(second, answers)
            target = y[chosen][group]
            hit = (a == target[:, 0]) & (b == target[:, 1])
            scale = train.coefficients(torch, group, n, table, hit)
            lp = first.gather(1, a[:, None]) + second.gather(1, b[:, None])
            loss = -(lp.flatten()*scale).sum()/len(layout)
            opt.zero_grad(set_to_none=True)
            loss.backward()
            opt.step()
        elapsed += clock()-start
        points.append(dict(seconds=elapsed, **evaluate(model, x[8000:], y[8000:], reverse)))
    return dict(seed=seed, lr=lr, method=method, groups=len(layout),
                answers=sum(layout), steps=steps, points=points)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--smoke", action="store_true", help="test both stages and the split overlap")
    parser.add_argument("--device", choices=("cpu", "cuda"), required=True)
    parser.add_argument("--stage", choices=tuple(DESIGN))
    parser.add_argument("--out", type=Path, help="new JSONL log")
    args = parser.parse_args()
    if args.smoke:
        if args.out or args.stage:
            parser.error("--smoke needs only --device")
    elif not args.stage or not args.out or args.out.exists():
        parser.error("specify --stage and a new --out path")
    torch.set_num_threads(1)
    torch.set_num_interop_threads(1)
    cuda = args.device == "cuda"
    if cuda:
        if not torch.cuda.is_available():
            parser.error("CUDA unavailable")
        torch.backends.cuda.matmul.allow_tf32 = False
        torch.backends.cudnn.allow_tf32 = False
    print("torch", torch.__version__, args.device)
    train.verify_coefficients(torch, args.device)
    splits = []
    for stage in (DESIGN if args.smoke else [args.stage]):
        data, sets = dataset(stage, args.device)
        splits.append(sets)
        split, order, _, _, methods = DESIGN[stage]
        for method in methods:
            run(data, 12, .004, 711, method)
        print("warm-up complete", stage, flush=True)
        if args.smoke:
            continue
        header = dict(split_seed=split, gpu=torch.cuda.get_device_name() if cuda else None,
                      torch=torch.__version__, cuda=torch.version.cuda if cuda else None,
                      random_order=order, train=sha("train.py"), protocol=sha("protocol.py"))
        with args.out.open("x", encoding="utf-8", newline="\n") as out:
            print(json.dumps(header), file=out, flush=True)
            for seed, lr, method in plan(stage):
                row = run(data, 800, lr, seed, method)
                print(json.dumps(row, allow_nan=False), file=out, flush=True)
                print(seed, lr, method, flush=True)
        if cuda:
            print("peak MiB", torch.cuda.max_memory_allocated()/2**20)
    if args.smoke:
        first, second = splits
        overlap = tuple(len(x & y) for x,y in zip(first, second))
        print("overlap in pools, tests, neither-order subsets and unordered subsets", overlap)
        if overlap != (6415, 415, 24, 14):
            raise ValueError("Split overlap")


if __name__ == "__main__":
    main()

"""Audit the two-stage addition experiment without importing PyTorch."""
import argparse
import hashlib
import json
from math import isfinite, sqrt
from pathlib import Path
import random
from statistics import fmean, median, stdev

from analyze import audit_weights, require
from protocol import SPLIT_SEED, sizes

HERE = Path(__file__).resolve().parent
# File stem, split seed, order seed, seeds, rates and initial method order
DESIGN = {
    "ar": (SPLIT_SEED, 1627, range(301, 307), (.004, .008), ("short", "full", "repair", "mix")),
    "confirm": (48027, 59373, range(501, 513), (.008,), ("full", "repair", "mix")),
}
SPLITS = {
    21213: ("e6b89b7c6718d2c53ce9609f4e4fa4c6ac8027862fc1f9ee253e1d9c5d0acf81", 1555, 234),
    48027: ("dfc3f4bea65eb8bfea4da67c57ceefd2f0304f710402c5ea77b7e77e31a07f78", 1577, 220),
}
METRICS = ("prob", "greedy", "no_reverse", "sensitivity")


def sha(name):
    return hashlib.sha256((HERE / name).read_bytes()).hexdigest()


def plan(stage):
    _, order, seeds, rates, initial = DESIGN[stage]
    rng = random.Random(order)
    methods = list(initial)
    blocks = [(seed, lr) for seed in seeds for lr in rates]
    rng.shuffle(blocks)
    for seed, lr in blocks:
        rng.shuffle(methods)  # carry over the previous permutation
        for method in methods:
            yield seed, lr, method


def read(path, stage):
    split, order, seeds, rates, methods = DESIGN[stage]
    _, rev, _ = SPLITS[split]
    header, *rows = map(json.loads, path.read_bytes().splitlines())
    require(header.get("split_seed", SPLIT_SEED) == split and header["random_order"] == order,
            "split or run order")
    for name in ("train", "protocol"):
        require(header[name] == sha(name + ".py"), "changed source: " + name)
    require(len(rows) == len(seeds)*len(rates)*len(methods), "incomplete stage")
    result = {}
    for key, row in zip(plan(stage), rows, strict=True):
        require(key == (row["seed"], row["lr"], row["method"]) and key not in result,
                "unexpected or duplicate run")
        layout = sizes(key[2])
        require(row["groups"] == len(layout) and row["answers"] == sum(layout) == 3416
                and row["steps"] == 800, "budget (answers per step)")
        points = row["points"]
        require(len(points) == 4, "missing checkpoint")
        last = 0
        for r in points:
            require(set(r) == set(METRICS) | {"seconds"}, "checkpoint schema")
            require(last < r["seconds"] < float("inf"), "cumulative clock")
            last = r["seconds"]
            require(all(isfinite(r[k]) and 0 <= r[k] <= 1 for k in METRICS), "range")
            require(abs(2000*r["greedy"] - round(2000*r["greedy"])) < .001,
                    "greedy denominator")
            # Sanity bound only. The reverse subgroup was not logged separately.
            implied = (2000*r["prob"] - (2000-rev)*r["no_reverse"])/rev
            require(-1e-6 <= implied <= 1+1e-6, "impossible subgroup")
        result[key] = points
    return result


def paired(d):
    n = len(d)
    avg, sd = fmean(d), stdev(d)
    # Two-sided 95% Student t interval for a mean of independent normal differences.
    # A descriptive scale conditional on this split, unadjusted for selection.
    half = {6: 2.5705818356363, 12: 2.20098516008295}[n]*sd/sqrt(n)
    loo = [(sum(d)-x)/(n-1) for x in d]
    return (f"mean {avg:+.4f} median {median(d):+.4f} sd {sd:.4f} "
            f"wins {sum(x>0 for x in d)}/{n} ties {d.count(0)} "
            f"t95 [{avg-half:+.4f},{avg+half:+.4f}] "
            f"omit-one [{min(loo):+.4f},{max(loo):+.4f}]")


def report(stage, data):
    split, _, seeds, rates, init = DESIGN[stage]
    methods = [m for m in ("full", "short", "mix", "repair") if m in init]
    print(f"\n{stage} split {split} seeds {seeds.start}-{seeds.stop-1} "
          f"runs {len(data)} timed seconds {sum(v[-1]['seconds'] for v in data.values()):.4f}")
    for lr in rates:
        print(f"lr {lr}   mean prob% by update, other summaries at update 800")
        print("method       200     400     600     800   greedy%  no_rev%  mean_TV  median_s")

        def values(method, key, i=-1):
            return [data[s, lr, method][i][key] for s in seeds]

        def delta(ref, key, i=-1):
            return [100*(x-y) for x, y in zip(values("repair", key, i), values(ref, key, i))]

        for method in methods:
            means = [fmean(values(method, "prob", i)) for i in range(4)]
            means += [fmean(values(method, k)) for k in ("greedy", "no_reverse")]
            print(f"{method:8}", *(f"{100*v:7.3f}" for v in means),
                  f"{fmean(values(method, 'sensitivity')):8.4f}",
                  f"{median(values(method, 'seconds')):9.4f}")
        for ref in methods:
            if ref == "repair":
                continue
            print("repair minus", ref, "(percentage points in seed order)")
            for key in ("prob", "no_reverse", "greedy"):
                d = delta(ref, key)
                print(key, *(f"{x:+.4f}" for x in d))
                print(paired(d))
            print("mean prob gaps at 200/400/600/800", *(f"{fmean(delta(ref,'prob',i)):+.4f}"
                                                        for i in range(4)))
            times = list(zip(values("repair", "seconds"), values(ref, "seconds")))
            print("median paired time ratio", f"{median(x/y for x,y in times):.4f}",
                  "median paired seconds difference", f"{median(x-y for x,y in times):+.4f}",
                  "faster", sum(x < y for x, y in times), "of", len(times))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--compare", type=Path, nargs=2, metavar=("INITIAL", "FOLLOWUP"),
                        help="compare two new complete logs against the archived observations")
    args = parser.parse_args()
    audit_weights()
    for i, stage in enumerate(DESIGN):
        path = HERE / (stage + ".jsonl")
        data = read(path, stage)
        if args.compare:
            new = read(args.compare[i], stage)
            errors = [abs(a[k]-b[k]) for key in data for a,b in zip(data[key],new[key])
                      for k in METRICS]
            print(stage, "exact metric matches", errors.count(0), "of", len(errors),
                  "largest absolute error", max(errors))
            data = new
        report(stage, data)


if __name__ == "__main__":
    main()

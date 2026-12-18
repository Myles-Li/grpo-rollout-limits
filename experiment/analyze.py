"""Recompute summaries and check certificate linkage with the Python standard library."""
import argparse
import csv
from fractions import Fraction
from itertools import combinations
from math import isclose, isfinite, sqrt
from pathlib import Path
from statistics import fmean, median, stdev
import struct
import sys

from protocol import COLUMNS, EXTRA, METHODS, REGIMES, SCORES, plan, sizes, weights

HERE = Path(__file__).resolve().parent


def require(test, message):
    if not test:
        raise ValueError(message)


def audit_weights():
    if not __debug__:
        raise RuntimeError("Do not use -O for the certificate")
    sys.path.insert(0, str(HERE.parent))
    import check

    check.cert(8, [(Fraction(3, 8), check.u7)])
    check.cert(64, [(Fraction(1, 4), check.plateau(56, 8))])
    u, z = weights("repair")
    require(u[:-1] == list(map(float, check.u7)), "7-row mismatch")
    for m in METHODS:
        s = sizes(m)
        require(sum(s) == 3416 and len(s) == {"full":427, "short":488,
                "mix":448, "repair":448}[m], m)
        if m in ("mix", "repair"):
            require(s.count(7) == 168 and s.count(8) == 280, m)
        for n in (7, 8):
            row = weights(m)[n-7][:n+1]
            require(row[0] == row[-1] == 0 and min(row) >= 0 and max(row) <= 1, m)
            if m != "repair":
                require(all(isclose(a,b,abs_tol=1e-15,rel_tol=0)
                            for a,b in zip(row,check.h(n))), m)

    def f32(x):
        return struct.unpack("<f", struct.pack("<f", x))[0]

    # Independently enumerate all placements of k successes and read the first 7.
    # Cast table entries only. The residual below does not model arithmetic in AdamW.
    for cast in (float, f32):
        err = []
        for k in range(9):
            sample = [cast(u[sum(j < 7 for j in pos)]) for pos in combinations(range(8), k)]
            err.append(abs((168*fmean(sample)+280*cast(z[k]))/448-sqrt(k*(8-k))/4))
        require(max(err) < (1e-14 if cast is float else 1e-7), "wrong expected weight")
        print("max full-count residual", cast.__name__, f"{max(err):.3g}")


def read(file, extra=False):
    with file.open(newline="", encoding="utf-8") as f:
        reader = csv.DictReader(f)
        require(tuple(reader.fieldnames or []) == COLUMNS + (EXTRA if extra else ()), "columns")
        rows = list(reader)
    require(len(rows) == 72, "incomplete grid")
    records = {}
    for raw, job in zip(rows, plan(), strict=True):
        steps, lr, seed, method = job
        require(None not in raw and None not in raw.values(), "row width")
        require((int(raw["steps"]), float(raw["lr"]), int(raw["seed"]), raw["method"]) == job,
                "schedule, order or seed mismatch")
        require(int(raw["groups"]) == len(sizes(method)) and int(raw["answers"]) == 3416*steps,
                "budget")
        r = {k:float(v) for k,v in raw.items() if k in SCORES + EXTRA + ("seconds",)}
        require(0 < r["seconds"] < float("inf"), "runtime")
        for k, v in r.items():
            if k == "seconds":
                continue
            require(isfinite(v) and 0 <= v <= 1, "metric outside [0,1]")
            if k.startswith("greedy"):
                require(abs(v*2000-round(v*2000)) < .001, "invalid greedy fraction")
        if extra:
            require(abs((1555*r["reverse_prob"] + 445*r["unseen_prob"])/2000
                        -r["prob_4"]) < 2e-7, "split reconstruction")
        records[steps,seed,method] = r
    require(len(records)==72, "duplicate run")
    return records


def report(records, extra=False):
    matches = sum(records[400,s,m][k+"_3"] == records[1200,s,m][k+"_1"]
                  for s in range(91,97) for m in METHODS for k in ("prob","greedy"))
    print("step 300 shared values equal", matches, "of 48")
    print("total timed training seconds", round(sum(r["seconds"] for r in records.values()),4))
    for steps, lr, seeds in REGIMES:
        print(f"\n{steps} updates, lr {lr}, seeds {seeds.start}-{seeds.stop-1}")
        print("method   prob%  greedy%  time_median_s  wins_vs_full")
        def col(m,k):
            return [records[steps,s,m][k] for s in seeds]
        def diffs(m,ref,k="prob_4"):
            return [100*(x-y) for x,y in zip(col(m,k),col(ref,k))]
        for m in METHODS:
            win = sum(x>0 for x in diffs(m,"full"))
            print(f"{m:7} {100*fmean(col(m,'prob_4')):6.3f} {100*fmean(col(m,'greedy_4')):7.3f}"
                  f" {median(col(m,'seconds')):9.4f} {win if m != 'full' else '-':>10}")
        for ref in ("full","short","mix"):
            d = diffs("repair",ref)
            loo = [(sum(d)-x)/5 for x in d]
            print("repair minus",ref,"(pp in seed order)",*[f"{x:+.4f}" for x in d])
            print(f"mean {fmean(d):+.4f} median {median(d):+.4f} sd {stdev(d):.4f}"
                  f" wins {sum(x>0 for x in d)}/6 leave-one-out [{min(loo):+.4f},{max(loo):+.4f}]")
        print("median paired seconds ratio repair/full",
              round(median(x/y for x,y in zip(col("repair","seconds"),col("full","seconds"))),4))
        if extra:
            for k in EXTRA:
                print(k,"means (%) by method",*[f"{100*fmean(col(m,k)):.3f}" for m in METHODS])
                for ref in ("full","mix"):
                    d = diffs("repair",ref,k)
                    print(f"vs {ref} mean {fmean(d):+.4f} pp median {median(d):+.4f} pp"
                          f" wins {sum(x>0 for x in d)}/6")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--compare", type=Path, help="fresh complete run CSV, including subgroups")
    args = parser.parse_args()
    audit_weights()
    reference = read(HERE / "reference.csv")
    print("REFERENCE")
    report(reference)
    if args.compare:
        replay = read(args.compare, extra=True)
        errors = [abs(replay[i][k] - reference[i][k]) for i in reference for k in SCORES]
        print("\nREPLAY")
        print("matching scalar measurements",errors.count(0),"of",len(errors),
              "max absolute difference",max(errors))
        report(replay, extra=True)

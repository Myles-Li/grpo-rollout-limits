"""Frozen small-policy experiment. Only the training entry point imports torch."""
import math
import random

METHODS = ("full", "short", "mix", "repair")
SCHEDULE = {"full": (0, 427), "short": (488, 0),
            "mix": (168, 280), "repair": (168, 280)}
REGIMES = ((400, .004, range(91, 97)), (1200, .004, range(91, 97)),
           (800, .008, range(191, 197)))
KEY = ("steps", "lr", "seed", "method")
SCORES = tuple(f"{metric}_{q}" for q in range(1, 5) for metric in ("prob", "greedy"))
COLUMNS = KEY + ("groups", "answers", "seconds") + SCORES
EXTRA = ("reverse_prob", "unseen_prob")
SPLIT_SEED = 21213


def plan():
    for steps, lr, seeds in REGIMES:
        for seed in seeds:
            order = ["short", "full", "repair", "mix"]
            random.Random(seed if steps == 400 else 517 + seed).shuffle(order)
            for method in order:
                yield steps, lr, seed, method


def sizes(method):
    sevens, eights = SCHEDULE[method]
    if 7*sevens + 8*eights != 3416:
        raise ValueError("Incorrect answer count")
    return [7]*sevens + [8]*eights


def weights(method):
    """Real formula evaluated in binary64, then cast by the trainer."""
    def base(n):
        return [2*math.sqrt(j*(n-j))/n for j in range(n+1)]

    h = base(8)
    if method not in METHODS:
        raise ValueError(method)
    if method != "repair":
        return [base(7) + [0.], h]
    u = [0., .76, .91, 1., 1., .91, .76, 0.]
    # For k successes, deletion removes a success with probability k/8.
    lifted = [0.] + [(k*u[k-1]+(8-k)*u[k])/8 for k in range(1, 8)] + [0.]
    z = [(target-.375*sub)/.625 for target, sub in zip(h, lifted)]
    return [u + [0.], z]

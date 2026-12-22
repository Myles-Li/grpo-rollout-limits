"""Exact finite checks and negative controls for IID.lean. Standard library only."""
from fractions import Fraction as F
from itertools import product
from math import comb, prod


def binary(n, j, p):
    return comb(n, j)*p**j*(1-p)**(n-j)


def row(g, n, k, j):
    return F(comb(k, j)*comb(g-k, n-j), comb(g, n))


def weight(n, j):
    return F(j*(n-j), n*n) if j % 2 else F(2*j*(n-j), n*n)


def check(p):
    # Finite law with non-centered scores, unequal within-class variances,
    # and an extra impossible answer. Class parameters are computed from scratch.
    atoms = [(1, 6, p/3), (1, -3, 2*p/3), (0, 2, (1-p)/4),
             (0, 4, 3*(1-p)/4), (1, 1000, F(0))]
    assert sum(r for _, _, r in atoms) == 1
    mu, var = [], []
    for y in (0, 1):
        mass = sum(r for b, s, r in atoms if b == y)
        m = sum(r*s for b, s, r in atoms if b == y)/mass if mass else F(0)
        mu.append(m)
        var.append(sum(r*(s-m)**2 for b, s, r in atoms if b == y)/mass if mass else F(0))
    d = mu[1] - mu[0]
    sizes = {2: F(2, 7), 3: F(1, 7), 5: F(4, 7)}
    g = max(sizes)
    joint = {(n, j, k): F(0) for n in sizes for j in range(n+1) for k in range(g+1)}
    moments = {(n, j): [F(0)]*3 for n in sizes for j in range(n+1)}
    for path in product(atoms, repeat=g):
        mass = prod(t[2] for t in path)
        if not mass:
            continue
        k = sum(y for y, _, _ in path)
        for n, q in sizes.items():
            pos = [s for y, s, _ in path[:n] if y]
            neg = [s for y, s, _ in path[:n] if not y]
            j = len(pos)
            joint[n, j, k] += q*mass
            contrast = F(sum(pos), j)-F(sum(neg), n-j) if pos and neg else F(0)
            update = weight(n, j)*contrast/2
            for i in range(3):
                moments[n, j][i] += q*mass*update**i
    for (n, j, k), freq in joint.items():
        assert freq == sizes[n]*binary(g, k, p)*row(g, n, k, j)
    mean = second = EW = EW2 = yes = no = F(0)
    for (n, j), (mass, a, b) in moments.items():
        assert mass == sizes[n]*binary(n, j, p)
        w = weight(n, j)
        assert 2*a == mass*w*d
        v1 = var[1]/j if j else 0
        v0 = var[0]/(n-j) if j < n else 0
        assert 4*b == mass*w*w*(d*d+v1+v0)
        mean += a
        second += b
        EW += mass*w
        EW2 += mass*w*w
        yes += mass*w*w*v1
        no += mass*w*w*v0
    assert 2*mean == d*EW
    assert 4*(second-mean**2) == d*d*(EW2-EW**2)+yes+no
    # Project onto full count. Use this projection as the target to test (6)
    # for a nontrivial exactly unbiased table at every p.
    h = [sum(q*row(g, n, k, j)*weight(n, j) for n, q in sizes.items()
             for j in range(n+1)) for k in range(g+1)]
    assert EW == sum(binary(g, k, p)*y for k, y in enumerate(h))
    target_var = sum(binary(g, k, p)*(y-EW)**2 for k, y in enumerate(h))
    error = sum(freq*(weight(n, j)-h[k])**2 for (n, j, k), freq in joint.items())
    assert EW2-EW**2 == target_var + error
    if p in (0, 1):
        assert mean == second == 0
    print("p", p, "E X", mean, "Var X", second-mean**2)


def controls():
    # Same marginals, duplicated labels. No mixed groups.
    assert binary(2, 1, F(1, 2)) == F(1, 2)
    copies = [(z, z) for z in (0, 1)]
    assert all(sum(x[i] for x in copies) == 1 for i in range(2))
    assert sum(sum(x) == 1 for x in copies) == 0
    # Independent labels alone do not suffice. Draw one shared fair score sign.
    # For two mixed draws the conditional E[(S_yes-S_no)^2] would be 2 under iid.
    def mixed_second(scores):
        draws = [(a, b, x, y) for a, b in product((0, 1), repeat=2) for x, y in scores]
        selected = [(x, y) for a, b, x, y in draws if a != b]
        assert 2*len(selected) == len(draws)
        return F(sum((x-y)**2 for x, y in selected), len(selected))
    shared = mixed_second([(-1, -1), (1, 1)])
    iid = mixed_second(list(product((-1, 1), repeat=2)))
    assert shared == 0 and iid == 2
    # Stop at two if mixed, else at three. Given K=1, every stopped pair is mixed.
    paths = [x for x in product((0, 1), repeat=3) if sum(x) == 1]
    short = [x for x in paths if x[0] != x[1]]
    assert F(sum(sum(x[:2]) == 1 for x in short), len(short)) == 1
    assert row(3, 2, 1, 1) == F(2, 3)
    # A rule that knows p can match an entire target polynomial pointwise
    # without a single fixed mixture. Target [0,1,1,1,0], short zero,
    # full [0,2,1,2,0]. These are illustrative weights, not the GRPO table.
    for p in [F(1, 2), F(1, 4)]:
        masses = [binary(4, j, p) for j in range(5)]
        target = sum(masses[1:4])
        q = target / (2*target - masses[2])
        assert 0 < q < 1 and q*(2*target-masses[2]) == target
        assert q != 1 and 2*q != 1
        print("p-dependent full probability", p, q)
    # Actual G=4 GRPO target. Store a+b*sqrt(3) as a pair of fractions.
    # The short probability is (2-sqrt(3))*(1-2b)/(1-b), b=p(1-p).
    # Both sizes use weight one on mixed cells. No bound on noise is claimed.
    probs = set()
    for p in [F(0), F(1, 101), F(1, 4), F(1, 2), F(4, 5), F(1)]:
        b = p*(1-p)
        t = (1-2*b)/(1-b)
        assert F(2, 3) <= t <= 1
        short = (2*t, -t)
        probs.add(short)
        m2 = binary(2, 1, p)
        m4 = sum(binary(4, j, p) for j in range(1, 4))
        truth = (binary(4, 2, p), (binary(4, 1, p)+binary(4, 3, p))/2)
        assert (m4+short[0]*(m2-m4), short[1]*(m2-m4)) == truth
        # Fixing this mixture misses the central row by short/3.
        assert row(4, 2, 2, 1) == F(2, 3)
        assert short[1] != 0
    assert len(probs) == 5
    print("G=4 oracle: exact target at six rates, five distinct size laws")
    print("negative controls: duplicated labels, shared scores, stopping, p-dependent mixture")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run without optimization")
    for p in [F(0), F(1, 101), F(1, 2), F(4, 5), F(1)]:
        check(p)
    controls()

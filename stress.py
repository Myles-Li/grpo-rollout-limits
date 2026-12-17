"""Independent floating-point and small rational checks. No random trials."""
from fractions import Fraction as F
from math import comb, sqrt, fsum, isclose
from itertools import product
from recipe import recipe
from check import details, h, bounds, lift, square, positive, target, u7, repair

if not __debug__:
    raise RuntimeError("Enable assertions")


def all_p(g, eta, a):
    """Enclose the real-valued short AND long tables from Proposition 5.
    Check the cap at peaks by exact equality and other cells by intervals.
    """
    n,qf,_ = recipe(g,float(eta),None if a is None else float(a))
    q = min(F(1,8),eta/2000)
    if a is not None:
        q = min(q,a/(2*a+1))
    assert qf == float(q)
    p = 1-q
    tl,tu = bounds(g)
    lo,hi = bounds(n)
    if a is None:
        for j in range(1,n):
            if abs(2*j-n) <= 2*(g-n):
                lo[j],hi[j] = tl[g//2],tu[g//2]
        cap = tl[g//2]
        assert all(hi[j] <= cap for j in range(n+1) if abs(2*j-n)>2*(g-n))
    else:
        cap = 1+a/g
        assert max(hi) <= cap
    lower = [(x-q*y)/p for x,y in zip(tl,lift(hi,g))]
    upper = [(x-q*y)/p for x,y in zip(tu,lift(lo,g))]
    assert min(lower) >= 0
    for k,z in enumerate(upper):
        if a is None and abs(2*k-g) <= 1:
            # Every supported prefix is on the plateau. Therefore z=H.
            assert all(abs(2*j-n) <= 2*(g-n) for j in range(max(0,k+n-g),min(k,n)+1))
        else:
            assert z <= cap
    c = p+q*F(n,g)
    depths = []
    for noise in [False,True]:
        def moment(w):
            return [v*v/(max(1,j) if noise else 1) for j,v in enumerate(w)]
        left = [q*x+p*y for x,y in zip(lift(moment(hi),g),moment(upper))]
        diff = [(1+eta)*target(g,j)/(max(1,j) if noise else 1)-c*v
                for j,v in enumerate(left)]
        if not noise:
            diff = [u-(1+eta-c)*v for u,v in zip(lift(diff,2*g),square(tu))]
        depths.append(positive(diff))
    print("exact intervals",g,eta,a,"depths",depths)


def rows(g,eta,a):
    n,q,w = recipe(g,eta,a)
    u = [w(n,j) for j in range(n+1)]
    z = [w(g,j) for j in range(g+1)]
    cap = max(h(g)) if a is None else 1+a/g
    assert all(0 <= x <= cap+1e-14 for x in u+z)
    # Forward deletion in degree, independent of recipe.py's complement sum.
    mean = [q*x+(1-q)*y for x,y in zip(lift(u,g),z)]
    err = max(abs(x-y) for x,y in zip(h(g),mean))
    assert err < 1e-13
    ratio = 0.
    for p in (1e-11,1/g,.07,.25,.5-1/sqrt(g),.5,.89,1-1e-9):
        baseline = details([(1,h(g))],p)
        trial = details([(q,u),(1-q,z)],p)
        ratio = max(ratio,*(x/y for x,y in zip(trial[1:],baseline[1:])))
    assert ratio <= 1+eta+1e-10
    print("sampled",g,eta,a,"mean error < 1e-13, max sampled ratio",round(ratio,8))


def paths():
    # Direct computation of score updates by enumerating paths of three
    # distinguishable outcomes, two successes with different scores.
    law = [(0,2,0.5),(1,-1,0.25),(1,3,0.25)]
    design = repair(8,7,3/8,list(map(float,u7)))
    for branches in [[(1,h(8))],design]:
        mu,second,c = 0.,0.,0.
        for q,ws in branches:
            n = len(ws)-1
            c += q*n
            for path in product(law,repeat=n):
                k = sum(y for y,s,p in path)
                if k in (0,n):
                    continue
                prob = q
                score = 0
                for y,s,p in path:
                    prob *= p
                    score += s*(y-k/n)
                val = ws[k]*n*score/(2*k*(n-k))
                if len(branches)==1:
                    assert abs(val-score/sqrt(k*(n-k))) < 1e-14
                mu += prob*val
                second += prob*val*val
        mean,gap,positive_noise,_ = details(branches,.5)
        assert isclose(mu,-mean,abs_tol=1e-12)
        assert isclose(c*(second-mu*mu),gap+4*positive_noise,abs_tol=1e-11)
    print("raw paths matched conditional decomposition")


if __name__ == "__main__":
    for g in (64,65):
        for a in (None,F(1,20)):
            all_p(g,F(1,10),a)
    for g in (64,65,121,256,513):
        for eta,a in ((.1,None),(1e-4,.01),(.5,1.)):
            rows(g,eta,a)
    paths()


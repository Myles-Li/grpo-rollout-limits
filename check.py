"""Finite audits for the rollout bounds. Python 3.10+, standard library.
The certificate uses integers/rationals. Tables and the toy example use floats.
Run without -O, so that a failed audit stops execution.
"""
from fractions import Fraction as F
from math import comb, isqrt, sqrt, exp, fsum, prod
from itertools import product


if not __debug__:
    raise RuntimeError("Enable assertions")


def target(g, k):
    return F(4*k*(g-k), g*g)


def bounds(g):
    d = 10**20
    a = [4*k*(g-k)*d*d for k in range(g+1)]
    return ([F(isqrt(v), g*d) for v in a],
            [F(isqrt(v)+int(isqrt(v)**2 < v), g*d) for v in a])


def lift(y, g):
    # Adding one unobserved position. Repeated deletion in reverse.
    assert len(y) <= g+1
    for n in range(len(y), g+1):
        y = [y[0]] + [F(j,n)*y[j-1]+F(n-j,n)*y[j] for j in range(1,n)] + [y[-1]]
    return y


def square(y):
    n = len(y)-1
    a = [v*comb(n,i) for i,v in enumerate(y)]
    z = [F(0)]*(2*n+1)
    for i, u in enumerate(a):
        for j, v in enumerate(a):
            z[i+j] += u*v
    return [v/comb(2*n,i) for i,v in enumerate(z)]


def positive(a, depth=0):
    if min(a) >= 0:
        return depth
    if min(a[0], a[-1]) < 0 or depth == 13:
        raise ArithmeticError((depth, float(min(a)), float(a[0]), float(a[-1])))
    u, v = [], []
    while a:
        u.append(a[0])
        v.append(a[-1])
        a = [(x+y)/2 for x,y in zip(a,a[1:])]
    return max(positive(u,depth+1),positive(v[::-1],depth+1))


def cert(g, branches, delta=F(0), eta=F(1,10)):
    """Return cost and split depths, with exact repair on size g."""
    assert len(set(len(w) for q,w in branches)) == len(branches)
    lo, hi = bounds(g)
    a = F(1)-sum(q for q,w in branches)
    assert a > 0 and delta >= 0 and eta >= 0
    c = a
    for q,w in branches:
        assert 3 <= len(w) <= g and q > 0 and w == w[::-1] and w[0] == 0
        assert min(w) >= 0 and max(w) <= 1+delta
        c += q*F(len(w)-1,g)

    def partial(mode):
        r = [F(0)]*(g+1)
        for q,w in branches:
            arr = w if mode == 0 else [y*y/(max(j,1) if mode == 2 else 1)
                                        for j,y in enumerate(w)]
            r = [x+q*y for x,y in zip(r,lift(arr,g))]
        return r

    mean = partial(0)
    upper = [(y-u)/a for y,u in zip(hi,mean)]
    assert all(y >= u for y,u in zip(lo,mean)) and max(upper) <= 1+delta
    results = []
    for mode in (1,2):
        diff = []
        for j, (x,z) in enumerate(zip(partial(mode),upper)):
            d = max(j,1) if mode == 2 else 1
            diff.append((1+eta)*target(g,j)/d - c*(x+a*z*z/d))
        if mode == 1:
            diff = [x-(1+eta-c)*y for x,y in zip(lift(diff,2*g),square(hi))]
        results.append(positive(diff))
    print("cert",g,[(len(w)-1,str(q)) for q,w in branches],"cap+",delta,
          "cost",g*c,"saved",1-c,"depths",*results)


def plateau(m, band):
    return [F(1) if abs(2*j-m)<=band else y for j,y in enumerate(bounds(m)[0])]


def decimal_row(*values):
    return [F(i,1000) for i in values]


u7 = decimal_row(0,760,910,1000,1000,910,760,0)
u6 = decimal_row(0,878,952,1000,952,878,0)


def certificates():
    cert(8,[(F(3,8),u7)])
    a = lift(u6,8)
    lo, hi = bounds(8)
    print("fixed 6 relative error <= 1/200, depths",
          positive([200*v-199*y for v,y in zip(a,hi)]),
          positive([201*y-200*v for v,y in zip(a,lo)]))
    for g,m in [(16,12),(32,27),(64,56),(128,117)]:
        cert(g,[(F(1,10 if g==16 else 4),plateau(m,g-m))])
        cert(g,[(F(1,8),bounds(3*g//4)[0])],F(1,g))
    cert(31,[(F(1,8),plateau(24,4))])
    cert(63,[(F(1,8),plateau(55,5)),(F(1,16),plateau(47,9))])
    cert(64,[(F(1,8),plateau(56,8)),(F(1,16),plateau(48,12))],F(1,10**6))
    # Independent failure certificate. Upper-bound the benchmark variance
    # and lower-bound the repaired second moment at p = 1/2.
    lo,hi = bounds(64)
    def mid(y):
        n = len(y)-1
        return sum(comb(n,j)*v for j,v in enumerate(y))/2**n
    for band in [14,16]:
        br = [(F(1,8),plateau(56,8)),(F(1,16),plateau(48,band))]
        a = F(13,16)
        z = [(v-sum(q*lift(w,64)[j] for q,w in br))/a for j,v in enumerate(lo)]
        assert min(z)>=0
        second = a*mid([v*v for v in z])+sum(q*mid([v*v for v in w]) for q,w in br)
        ratio = F(62,64)*(second-mid(hi)**2)/(F(63,64)-mid(lo)**2)
        assert ratio > F(11,10)
        print("failure at p=1/2, band",band,"ratio >",ratio.numerator*10**6//ratio.denominator/10**6)
    assert F(199,200)**2*7 > F(11,10)*6
    print("rare-event obstruction for a deterministic reduction verified")


def h(n):
    return [sqrt(target(n,k)) for k in range(n+1)]


def repair(g, m, q, w):
    # Independent hypergeometric evaluation.
    z = []
    for k,x in enumerate(h(g)):
        u = fsum(comb(k,j)*comb(g-k,m-j)*v for j,v in enumerate(w))/comb(g,m)
        z.append((x-q*u)/(1-q))
    return [(q,w),(1-q,z)]


def details(design, p):
    data = [(q*comb(n,j)*p**j*(1-p)**(n-j),j,n,w[j])
            for q,w in design for n in [len(w)-1] for j in range(n+1)]
    mu = fsum(q*x for q,j,n,x in data)
    cost = sum(q*(len(w)-1) for q,w in design)
    return (mu/2, cost*fsum(q*(x-mu)**2 for q,j,n,x in data)/4,
            cost*fsum(q*x*x/j for q,j,n,x in data if j)/4,
            cost*fsum(q*x*x/(n-j) for q,j,n,x in data if j<n)/4)


def toy(w, repeat, rate, test_mix):
    # Two possible prompts. Exact finite sum evaluated in binary64.
    tasks = [(.1,1.),(.5,-.43)]
    n = len(w)-1
    atoms = []
    for p,b in tasks:
        for j,x in enumerate(w):
            atoms.append((.5*comb(n,j)*p**j*(1-p)**(n-j),b*x/2))
    drift = fsum(q*x for q,x in atoms)
    var = fsum(q*(x-drift)**2 for q,x in atoms)/repeat

    def gain(path):
        theta = rate*fsum(x for q,x in path)/repeat
        return prod(q for q,x in path)*fsum(
            a*(p/(p+(1-p)*exp(-b*theta))-p)
            for a,(p,b) in zip((test_mix,1-test_mix),tasks))
    return drift,var,fsum(gain(path) for path in product(atoms,repeat=repeat))


def audit():
    five = repair(8,5,(8-2*sqrt(7))/3,[0,1,1,1,1,0])
    seven = repair(8,7,3/8,list(map(float,u7)))
    designs = {"8": [(1,h(8))], "6": [(1,h(6))],"6-adj": [(1,list(map(float,u6)))],
               "5/8":five,"7/8":seven}
    print("p design mean, ratios for gap/positive/negative score noise")
    for p in [1e-8,.01,.1,.25,.5]:
        base = details(designs["8"],p)
        for name,design in designs.items():
            v = details(design,p)
            if "/" in name:
                assert abs(v[0]-base[0]) < 1e-13
            print(p,name,"%.9g"%v[0],*(round(x/y,6) for x,y in zip(v[1:],base[1:])))
    print("24 answers, rate .1, test mix, n, mean, variance, expected accuracy change")
    for mix in (.5,.8):
        for w,k in [(h(8),3),(h(6),4),(list(map(float,u6)),4)]:
            print(mix,len(w)-1,*("%.9g"%x for x in toy(w,k,.1,mix)))


if __name__ == "__main__":
    certificates()
    audit()


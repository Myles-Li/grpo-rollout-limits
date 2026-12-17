"""Proposition 5 for arbitrary sizes. Real formulas evaluated in binary64.
No dependencies, training or data. Evaluate one table cell in O(G) or fewer
terms. Integer combinations can be large. Use check.py for rational tests.
"""
import argparse
from math import comb, sqrt, isqrt, fsum, isfinite


def recipe(g, eta, a=None):
    """Return (short size, short probability, weight(n,j)).
    a=None uses the exact peak. Otherwise the cap is 1+a/g.
    """
    if type(g) is not int or g < 64 or not (isfinite(eta) and eta > 0):
        raise ValueError("Need integer G >= 64 and positive finite eta")
    r = isqrt(g) if a is None else g//4
    m = g-r
    q = min(1/8, eta/2000)
    if a is not None:
        if not (isfinite(a) and a > 0):
            raise ValueError("a must be finite and positive")
        q = min(q, 1/(2+1/a))
    if 1-q == 1:
        raise ArithmeticError("Probability below working precision")

    def h(n,j):
        return 2*sqrt(j*(n-j))/n

    peak = h(g,g//2)
    def short(j):
        if a is None and abs(2*j-m) <= 2*r:
            return peak
        return h(m,j)

    def weight(n,j):
        if type(n) is not int or n not in (m,g) or type(j) is not int or not 0<=j<=n:
            raise ValueError("Invalid size or count")
        if j in (0,n):
            return 0.
        if n == m:
            return short(j)
        if a is None and abs(2*j-g) <= r:
            return h(g,j)+(q/(1-q))*(h(g,j)-peak)
        # Complement count in the unobserved part when the full count is j.
        norm = comb(g,r)
        u = fsum(short(j-i)*(comb(j,i)*comb(g-j,r-i)/norm)
                 for i in range(max(0,j-m),min(r,j)+1))
        return h(g,j)+(q/(1-q))*(h(g,j)-u)

    return m, q, weight


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("G",type=int)
    parser.add_argument("eta",type=float)
    parser.add_argument("--a",type=float)
    parser.add_argument("--cell",type=int,nargs=2,metavar=("N","J"))
    args = parser.parse_args()
    m,q,w = recipe(args.G,args.eta,args.a)
    print("short size",m,"short probability",q,"expected saving",q*(args.G-m))
    if args.cell:
        print("weight",w(*args.cell))


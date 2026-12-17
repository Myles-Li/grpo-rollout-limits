"""Exact sum-quota tests. No random simulations or training."""
from fractions import Fraction as F
from itertools import product


def audit(b, law):
    # Formal infinite iid sequence cut after one guaranteed overflow.
    g = max(n for n,x,q in law)
    n0 = min(n for n,x,q in law)
    assert b >= g and sum(q for n,x,q in law)==1
    c = sum(n*q for n,x,q in law)
    mu = sum(x*q for n,x,q in law)
    var = sum((x-mu)**2*q for n,x,q in law)
    estimate = risk = pair = inverse = F(0)
    for path in product(law, repeat=b//n0+1):
        w = F(1)
        used = acc = t = 0
        stop = False
        for n,x,q in path:
            w *= q
            if used+n > b:
                stop = True
            if not stop:
                used += n
                acc += x
                t += 1
        m = F(acc,t)
        estimate += w*m
        risk += w*(m-mu)**2
        pair += w*(path[0][1]-path[1][1])**2/(2*t)
        inverse += w/t
    assert estimate==mu and risk==pair
    if b>3*g:
        assert c*var/(b+2*g) <= risk <= c*var/(b-3*g)
    print("budget",b,"mean",mu,"variance",risk,"independence shortcut",var*inverse)
    return risk


if __name__=="__main__":
    law = [(2,0,F(1,2)), (3,1,F(1,2))]
    for b in [3,4,5,6,10,14,18]:
        risk = audit(b,law)
        if b==4:
            assert risk==F(1,4)
    audit(7,[(2,-1,F(1,3)),(3,2,F(1,6)),(4,0,F(1,2))])

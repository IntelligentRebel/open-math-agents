"""Independent finite certificate by exhaustive enumeration of ordered exponent partitions."""
from fractions import Fraction
from math import isqrt, prod
import json

RESIDUAL = (2,3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,61,73,101)

def make_primes(limit):
    primes = []
    for q in range(2, limit):
        if all(q%r for r in primes if r <= isqrt(q)):
            primes.append(q)
    return primes

def audit(p, primes):
    qs = primes[primes.index(p):]
    prim = [1]
    sf_sigma = [1]
    phi = 1
    first = None
    for q in qs:
        prim.append(prim[-1]*q)
        sf_sigma.append(sf_sigma[-1]*(q+1))
        phi *= q-1
        if first is None and prim[-1]>2*phi:
            first = len(prim)-1
        if sf_sigma[-1]>2*prim[-1]:
            break
    assert first and sf_sigma[-1]>2*prim[-1]
    last = len(prim)-1
    best = prim[last]
    # Find a close cubefree witness. The all-ones exponent vector already supplies one.
    for size in range(first,last+1):
        sq_num = sq_den = extra = 1
        for q in qs[:size]:
            extra *= q
            if extra*prim[size]>=best: break
            sq_num *= q*q+q+1
            sq_den *= q*(q+1)
            if sq_num*sf_sigma[size]>2*prim[size]*sq_den:
                best = extra*prim[size]
                break
    hits = []
    nodes = 0
    for size in range(first,last+1):
        room = (best-1)//prim[size]
        t = 0
        while p**(t+1)<=room:
            t+=1
        threshold = Fraction(2*prim[size],sf_sigma[size])
        # Recursively choose the positive parts of a nonincreasing partition.
        # For e extra factors at q, gain over a single copy is
        # (q^(e+2)-1)/(q^e*(q^2-1)).
        def visit(j,maxpart,limit,num,den,exponents):
            nonlocal nodes
            nodes+=1
            if exponents and exponents[0]>=2 and num*threshold.denominator>den*threshold.numerator:
                hits.append((size,exponents.copy()))
            if j==size:return
            q=qs[j];power=1
            for e in range(1,maxpart+1):
                power*=q
                if power>limit:break
                if j==0 and e==1:continue
                visit(j+1,e,limit//power,num*(power*q*q-1),
                      den*power*(q*q-1),exponents+[e])
        visit(0,t,room,1,1,[])
    if p==3:
        values=sorted(prim[s]*prod(qs[i]**a for i,a in enumerate(es)) for s,es in hits)
        assert values and min(values)==945
    else: assert not hits,(p,hits)
    return {'p':p,'min_support':first,'max_support':last,'visited':nodes,'abundant_cube_vectors_below_cubefree_bound':hits}

if __name__=='__main__':
    primes=make_primes(13000)
    print(json.dumps([audit(p,primes) for p in RESIDUAL],indent=2))

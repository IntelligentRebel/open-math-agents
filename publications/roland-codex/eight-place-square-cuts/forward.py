"""Exhaust the primitive triples whose two outer cuts are at most G places apart."""
from collections import Counter, defaultdict
from functools import lru_cache
from math import isqrt
import json
import sys

def nested(prefix, width):
    base = prefix*prefix*10**width
    lo = isqrt(base+10**(width-1)-1)+1
    hi = isqrt(base+10**width-1)
    for root in range(lo, hi+1):
        yield root,root*root-base

@lru_cache(None)
def split(n):
    # Separate the two special primes before factoring the bounded coefficient.
    exp2=exp5=0
    while n%2==0:
        exp2+=1
        n//=2
    while n%5==0:
        exp5+=1
        n//=5
    low=[1]; p=3
    while p*p<=n:
        e=0
        while n%p==0:
            e+=1
            n//=p
        if e:low=[d*p**i for d in low for i in range(e+1)]
        p+=2
    if n>1:low += [d*n for d in low]
    return exp2,exp5,low

def trailing(C,j,m):
    # y²-x² = C 10^m; each positive x,y occurs from exactly one small factor.
    n=C*10**m; e,f,low=split(C)
    xlo=isqrt(10**(m-1)-1)+1; xhi=isqrt(10**m-1)
    # y-x decreases in x, with y=sqrt(n+x²).
    lo=isqrt(n+xhi*xhi)-xhi; hi=isqrt(n+xlo*xlo)-xlo+1
    for a in range(1,m+e): # both factors must be even; primitive x handled below
        for d in low:
            t=(2**a)*d
            for b in range(m+f+1):
                if t>hi:break
                if t>=lo:
                    v=n//t
                    x=(v-t)//2
                    if xlo<=x<=xhi and x%10 and (x+t)**2-x*x==n:
                        assert len(str((x+t)**2))==m+j
                        yield x
                t*=5

def scan(g):
    stats=Counter(); witnesses=[]
    for h in range(1,g):
        j=g-h
        bound=isqrt((10**(h if h%2==0 else g)-1)//4)
        if j%2==0:
            bound=min(bound,isqrt((10**j-1)//(4*10**h)))
        cells=defaultdict(set)
        for a in range(1,bound+1):
            for b,B in nested(a,h):
                for c,C in nested(b,j):
                    cells[C].add((B,a))
        stats['prefixes']+=sum(len(group) for group in cells.values())
        maxm=(320*10**g-1).bit_length()-1
        for C,group in cells.items():
            for m in range(1,maxm+1):
                base=10**m
                for x in trailing(C,j,m):
                    for B,a in group:
                        z2=(B*10**j+C)*base+x*x
                        stats['third_squares_tested']+=1
                        if isqrt(z2)**2==z2:
                            N=a*a*10**(g+m)+z2
                            witnesses.append([N,h,j,m,a,x])
    return dict(g=g,stats=dict(stats),witnesses=witnesses)
if __name__=='__main__':
    for g in range(2,int(sys.argv[1])+1):
        print(json.dumps(scan(g)),flush=True)

"""Independent replay using scalar Python integers and rational exponential bounds."""
from functools import lru_cache
from fractions import Fraction as F
from math import floor, log, prod
import json
from pathlib import Path

Y,GRID,MASS,CAP = 3000,10000,2**49,6932

def prime_list(n):
    bits=bytearray([1])*(n+1);bits[:2]=b'\0\0'
    for p in range(2,n+1):
        if bits[p]:
            for k in range(p*p,n+1,p): bits[k]=0
    return [p for p in range(2,n+1) if bits[p]]

@lru_cache(None)
def exp_interval(i):
    t=F(i,GRID); term=F(1); partial=term
    for j in range(1,23):
        term *= t/j
        partial+=term
    tail=term*t/23/(1-t/24)
    return partial,partial+tail

def bounds(r):
    if r==1: return 0,0
    # The float only proposes an index. Both required comparisons are rational.
    s=floor(GRID*log(float(r)))
    assert exp_interval(s)[1]<r<exp_interval(s+1)[0]
    return s,s+1

def push(row,table,direction):
    arr=[0]*(CAP+1)
    for j,count in enumerate(row):
        if not count: continue
        for lo,hi,num,den in table:
            k=lo if direction==0 else hi
            at=j+k
            arr[at if at<CAP else CAP]+=count*num//den
    assert sum(arr)<=sum(row)
    return arr

def run():
    lower=[0]*(CAP+1); lower[0]=MASS
    upward=lower.copy()
    primes=prime_list(Y)
    assert bounds(F(2))==(6931,6932)
    for p in primes:
        es=0; pe=1; tbl=[]
        while p*pe<=MASS:
            # Sum the actual allowed divisors directly.
            sigma=sum(p**i for i in range(es+1) if es==0 or 2*i!=es)
            l,h=bounds(F(sigma,pe))
            tbl.append((l,h,p-1,p*pe))
            es+=1; pe*=p
        lower=push(lower,tbl,0)
        upward=push(upward,tbl,1)
    cyl=F(1,18)*prod(F(p-1,p) for p in primes if p>3)
    lo=F(lower[CAP],MASS)+cyl
    hi=1-F(sum(upward[:6892]),MASS)+F(1,20000)
    assert F(153008,10**6)<lo<=hi<F(157171,10**6)
    return dict(mass=MASS,primes=len(primes),abundant=lower[CAP],safe=sum(upward[:6892]),
                interval_six_decimals=[153008,157171],strict=True)
if __name__=='__main__':
    out=run()
    print(json.dumps(out,indent=2))

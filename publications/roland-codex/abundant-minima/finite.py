"""Exact minimization under the consecutive-prime, decreasing-exponent lemma."""
from math import prod
from bisect import bisect_right
from pathlib import Path
from sympy import primerange
import json

def analyze(p):
    primes=list(primerange(p,100000))
    Q=[1]; S=[1]; Smax=[1]
    for q in primes:
        Q.append(Q[-1]*q)
        S.append(S[-1]*(q+1))
        Smax.append(Smax[-1]*(q-1))
        if S[-1]>2*Q[-1]:break
    else:raise ValueError(p)
    smax=len(Q)-1
    # Q[s]/Smax[s] is the supremum over all exponent vectors of length s.
    smin=next(s for s in range(1,smax+1) if Q[s]>2*Smax[s])
    B=Q[smax]; witness=(smax,0)
    # Each cubefree consecutive-prime candidate has two prefix lengths s and j.
    for s in range(smin,smax+1):
        cap=B//Q[s]
        sat_n=S[s]; sat_d=Q[s]
        for j in range(1,min(s,bisect_right(Q,cap)-1)+1):
            q=primes[j-1]
            sat_n*=q*q+q+1
            sat_d*=q*(q+1)
            if sat_n>2*sat_d:
                nc=Q[s]*Q[j]
                if nc<B: B=nc; witness=(s,j)
                break
    ambiguous=[]
    for s in range(smin,smax+1):
        cap=(B-1)//(Q[s]*p)
        j=min(s,bisect_right(Q,cap)-1)
        if j<1:continue
        # Largest possible gain among candidates with s factors and <=j non-unit exponents.
        # R = S[s]/Q[s] * Q[j]^2/(Smax[j]*S[j]).
        if S[s]*Q[j]**2>2*Q[s]*Smax[j]*S[j]:
            ambiguous.append((s,j))
    # The only inconclusive rows in this dataset have j=1. Then all excess
    # exponents belong to p. Exhaust this one-dimensional list exactly.
    smaller_cubes=[]
    power_checks=[]
    for s,j in ambiguous:
        assert j==1
        v=Q[s]*p*p
        exponent=3
        while v<B:
            # sigma(v)=sigma(Q[s])/(p+1) * (1+p+...+p^exponent).
            abundance=(S[s]//(p+1))*((p**(exponent+1)-1)//(p-1))
            power_checks.append([s,exponent,abundance>2*v])
            if abundance>2*v:
                smaller_cubes.append(v)
            exponent+=1
            v*=p
    minimum=min([B]+smaller_cubes)
    return dict(p=p,smin=smin,smax=smax,s=witness[0],j=witness[1],
                ambiguous=ambiguous,power_checks=power_checks,
                smaller_cubes=smaller_cubes,minimum_is_cubefree=minimum==B)
if __name__=='__main__':
    data=[]
    for p in [2,3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,61,73,101]:
        r=analyze(p);data.append(r);print(r,flush=True)
    Path(__file__).with_name('finite.json').write_text(json.dumps(data,indent=1))

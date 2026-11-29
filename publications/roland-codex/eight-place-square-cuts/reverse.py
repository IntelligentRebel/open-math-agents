"""Validate width-bounded decimal square cuts from the longest prefix and outer suffix gap."""
from functools import lru_cache
from math import isqrt
from collections import Counter
import json
from pathlib import Path

def squares_over_prefix(g):
    # Prefix and suffix overlap bounds are supplied by RoaringRagnar.
    # Necessary universal consequence: 4*a*a < 10^g (see the accompanying audit).
    for a in range(1, isqrt((10**g-1)//4)+1):
        A=a*a
        for c in range(isqrt(A*10**g-1)+1,isqrt((A+1)*10**g-1)+1):
            word=str(c*c)
            assert word.startswith(str(A))
            inserts=word[-g:]
            if inserts[0]=='0':continue
            for h in range(1,g):
                if inserts[h]=='0':continue
                b2=int(word[:len(str(A))+h])
                if isqrt(b2)**2!=b2:continue
                yield a,isqrt(b2),c,int(inserts[:h]),int(inserts[h:]),h,g-h

@lru_cache(None)
def prime_factors(n):
    ans={}
    q=2
    while q*q<=n:
        while n%q==0:
            ans[q]=1+ans.get(q,0);n//=q
        q+=1
    if n>1:ans[n]=1
    return ans

@lru_cache(None)
def survivors(coefficient, exponent, digits):
    # All y with digits(y²)=digits and y²+coefficient*10^exponent a square z².
    fac=prime_factors(coefficient).copy()
    for p in (2,5):fac[p]=exponent+fac.get(p,0)
    n=coefficient*10**exponent
    # Use ordinary divisor pairs of n/4: (z-y)/2, (z+y)/2.
    if fac[2]<2:return ()
    fac[2]-=2; prod=n//4
    divs=[1]
    for p,t in fac.items():
        pp=[p**k for k in range(t+1)]
        divs=[a*b for a in divs for b in pp]
    result=[]
    for v in divs:
        if v*v>=prod:continue
        w=prod//v
        y=w-v; z=w+v
        if len(str(y*y))==digits:
            result.append((y,z))
    return tuple(result)

def run(g):
    stats=Counter(); witnesses=[]; example=None; near_example=None
    mlimit=(320*10**g-1).bit_length()-1
    for a,b,c,B,C,h,j in squares_over_prefix(g):
        stats['prefixes']+=1
        for m in range(1,mlimit+1):
            # Opposite route to the main enumerator. First impose z²-y² = B*10^(m+j).
            # y² must begin with C, and x²=y²-C*10^m must be canonical and primitive.
            for y,z in survivors(B,m+j,m+j):
                rem=y*y-C*10**m
                if rem<=0 or len(str(rem))!=m:continue
                if rem%100==0:continue
                N=a*a*10**(g+m)+z*z
                stats['outer_squares']+=1
                if N>=10**18:
                    stats['outer_above_10^18']+=1
                    if example is None or N>example[0]:example=(N,h,j,m,a,b,c,y,z,rem)
                if isqrt(rem)**2==rem:witnesses.append((N,h,j,m))
            # Positive coverage comparator for the independent forward candidate count.
            for x,y in survivors(C,m,m):
                if x%10==0:continue
                z2=y*y+B*10**(m+j)
                assert len(str(z2))==m+g
                N=a*a*10**(g+m)+z2
                stats['inner_squares']+=1
                if N>=10**18:
                    stats['inner_above_10^18']+=1
                    if near_example is None or N>near_example[0]:near_example=(N,h,j,m,a,b,c,x,y,z2)
    return dict(g=g,stats=dict(stats),all_three=witnesses,largest_outer_above=example,largest_inner_above=near_example)
if __name__=='__main__':
    for g in range(2,9):
        print(json.dumps(run(g)),flush=True)
        survivors.cache_clear()

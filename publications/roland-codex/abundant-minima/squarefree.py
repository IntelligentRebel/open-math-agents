"""Exact check of the residual squarefree prefixes for any threshold c >= 2."""
from exchange import sieve
from fractions import Fraction

residual = [2,3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,61,73,101]
primes = sieve(max(residual)*(1+max(residual))+1)
reached=[]
for p in residual:
    abundancy=Fraction(1)
    for q in primes:
        if q<p: continue
        if q>p*(p+1): break
        abundancy *= Fraction(q+1,q)
        if abundancy>=2:
            reached.append((p,q))
assert reached==[(2,3),(2,5)]
print("Residual squarefree prefixes with q <= p(p+1) and H >= 2:",reached)

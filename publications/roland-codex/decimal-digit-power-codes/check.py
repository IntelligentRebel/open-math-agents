"""Exact checks for the direct suffix theorem. Python 3, no dependencies."""
from itertools import combinations

def valuation(n, p):
    e = 0
    while n % p == 0:
        n //= p
        e += 1
    return e

pairs = [(a,b) for a,b in combinations(range(2,10),2)
         if a%2 == b%2 and a%5 and b%5]
assert len(pairs) == 9
for a,b in pairs:
    assert valuation(b**4 - a**4, 5) == (2 if (a,b)==(6,8) else 1)
for k in range(3,20):
    for a,b in combinations([0,*range(2,10)],2):
        assert not str(b**k).endswith(str(a**k))
print("Nine valuations and all digit-pair exceptions for k = 3,...,19 checked.")

"""Finite checks of the circular edge/marked-vertex counting model used at first order."""
from collections import Counter
from fractions import Fraction
from itertools import combinations, permutations
from math import comb, factorial, perm

def derangements(n):
    return sum((-1)**s * factorial(n) // factorial(s) for s in range(n + 1))

def completion(n, b):
    return sum(comb(b, j) * derangements(n-j) for j in range(b+1))

def expected_edge_sum(n, k, c):
    return Fraction(2**c * n**2 * comb(k-1, c-1) * factorial(c-1)
                    * comb(n-k-1, c-1)**2, c * perm(n,k+c))

# For a single edge its endpoints are sent to 2n possible oriented adjacent pairs.
# Every permitted such assignment has exactly as many deranged completions as in (2).
def single_edge_deranged(n):
    target = range(n)
    total = 0
    for s in target:
        for e in [(s+1) % n,(s-1) % n]:
            if s != 0 and e != 1:
                b = 2-len({0,1}.intersection({s,e}))
                total += completion(n-2,b)
    return total

checks = 0
for n in range(5,9):
    edge_counts = Counter()
    marked = 0
    valid = 0
    for p in permutations(range(n)):
        fixed_free = all(i != p[i] for i in range(n))
        edges = [i for i in range(n) if (p[i]-p[(i+1)%n])%n in {1,n-1}]
        marked += fixed_free and 0 in edges
        valid += fixed_free and not edges
        for k in range(1,4):
            for T in combinations(edges,k):
                c = sum((i-1)%n not in T for i in T)
                edge_counts[k,c] += 1
    for (k,c), count in edge_counts.items():
        assert Fraction(count, factorial(n)) == expected_edge_sum(n,k,c)
        checks += 1
    assert marked == single_edge_deranged(n)
    assert valid == {5:0,6:12,7:98,8:842}[n]
    print(n, valid, marked)
print("Exact nonempty edge-subset cells verified:", checks)

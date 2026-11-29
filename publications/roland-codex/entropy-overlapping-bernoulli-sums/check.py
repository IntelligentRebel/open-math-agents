"""Exact supplementary checks for the two entropy theorems."""

from fractions import Fraction
from math import comb, factorial
from sympy import Function, diff, log, simplify, symbols

if not __debug__:
    raise SystemExit("Run without -O so that every assertion is checked.")

p = symbols("p", positive=True)
a, b = (Function(name)(p) for name in ("a", "b"))
loss = (a + b) * log(a + b) - a * log(a) - b * log(b)
curvature = (
    diff(a, p, 2) * (log(a + b) - log(a))
    + diff(b, p, 2) * (log(a + b) - log(b))
    - a * b / (a + b) * (diff(a, p) / a - diff(b, p) / b) ** 2
)
assert simplify(diff(loss, p, 2) - curvature) == 0


def induction_bound(large_side):
    return large_side + 1 + (large_side - 1) ** 2 / 2


u = symbols("u")
assert simplify(
    2 * induction_bound(u) - induction_bound(u + 1) - (u**2 - 2 * u + 2) / 2
) == 0
assert 16 > induction_bound(Fraction(5))
for small_side in (3, 4):
    assert small_side * 8 > small_side + 4 + Fraction((4 - small_side) ** 2, 2)


def curvature_margin(size, small_side):
    large_side = size - small_side
    available = (
        small_side * Fraction(2) ** (1 - small_side)
        + large_side * Fraction(2) ** (1 - large_side)
    )
    penalty = Fraction(2) ** (2 - size) * (
        size + Fraction((large_side - small_side) ** 2, 2)
    )
    return available - penalty


expected = [Fraction(1, 4), Fraction(1, 4), Fraction(5, 16), Fraction(7, 16)]
for size, margin in enumerate(expected, start=3):
    assert min(curvature_margin(size, a) for a in range(1, size // 2 + 1)) == margin
print("Binary merger Hessian, small dimensions and induction identity: OK")

for n, w in ((7, 7), (50, 40), (100, 44)):
    for k in range(n - w + 1):
        original = (n - k) * (k + w) * comb(n, k) * comb(n, k + w)
        reduced = n**2 * comb(n - 1, k) * comb(n - 1, k + w - 1)
        assert original == reduced
    shifted_support = set(range(w, n + w + 1))
    assert len(set(range(n + 1)) & shifted_support) == n - w + 1
print("Binomial coefficient factorization and three overlap counts: OK")

x = Fraction((44 - 1) ** 2, 4 * (100 - 1))
lower_bound_for_exp = sum(x**i / factorial(i) for i in range(16))
assert lower_bound_for_exp > 100
assert Fraction(2) * (1 + Fraction(1, 5)) / 5 + Fraction(1, 2) == Fraction(49, 50)
print("Condition at n=100, w=44 and uniform 49/50 curvature budget: OK")

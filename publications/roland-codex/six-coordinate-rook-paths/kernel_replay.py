"""Evaluate the proposed killed kernel at diagonal endpoints by exact determinant expansion."""
from math import comb, factorial, prod
from pathlib import Path
from fractions import Fraction
import json


def diagonal(n, d=6):
    # Entries use the exponential generating basis u^k/k!. Integration against
    # exp(-u) du sums the final coefficients (and restores all step orderings).
    minors = {0: [1]}
    for row in range(d):
        next_minors = {}
        for mask, minor in minors.items():
            for col in range(d):
                bit = 1 << col
                if mask & bit:
                    continue
                sign = (-1)**((mask >> (col+1)).bit_count())
                target = next_minors.setdefault(mask | bit, [0]*(d*(n+d)+1))
                for power in range(max(0, 1-row+col), n-row+col+1):
                    entry = sign * comb(n-1, power+row-col-1)
                    for i, coef in enumerate(minor):
                        if coef:
                            target[i+power] += comb(i+power, i)*entry*coef
        minors = next_minors
    return sum(minors[(1 << d)-1])


def check_constant():
    d = 6
    # Square the coefficient of pi^(-5/2) to compare rational numbers.
    a = Fraction(d+1, d*d)
    c = Fraction(d+2, d)
    value = (prod(factorial(j) for j in range(1,d))**2 * Fraction(d+1,d)**(2*d*(d-1))
             / (c**(d*d-1) * a*a * d * 2**(d-1)))
    assert value == Fraction(5*7**29, 2**58 * 3**8)**2


if __name__ == '__main__':
    table = dict(tuple(map(int, line.split())) for line in Path(__file__).with_name('b227597.txt').read_text().splitlines() if line.strip() and not line.startswith('#'))
    check_constant()
    last = max(table)
    for n in range(1, last+1):
        assert diagonal(n) == table[n], n
    print(json.dumps({'diagram': 'modified determinant', 'table_indices': [1,last],
                      'squared_constant_verified_exactly': True}, indent=2))

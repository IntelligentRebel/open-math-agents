"""Exact disk certificates for all eight floor-increment prefixes."""
from fractions import Fraction as F
from math import comb, gcd

N = 12


def primitive(poly):
    while len(poly) > 1 and poly[-1] == 0:
        poly.pop()
    divisor = gcd(*poly)
    assert divisor
    return [c // divisor for c in poly]


def disk_count(poly):
    count = 0
    while len(poly) > 1:
        a, b = poly[0], poly[-1]
        assert abs(a) != abs(b)
        if abs(a) > abs(b):
            poly = primitive([a*x - b*y for x,y in zip(poly, reversed(poly))])
        else:
            transformed = [b*x - a*y for x,y in zip(poly, reversed(poly))]
            assert transformed[0] == 0
            poly = primitive(transformed[1:])
            count += 1
    return count


def circle_margin(weights):
    # T_d(2x-1), the Chebyshev polynomials in the power basis.
    cheb = [[1], [-1,2]]
    for degree in range(2, len(weights)):
        poly = [0]*(degree+1)
        for j, c in enumerate(cheb[-1]):
            poly[j] -= 2*c
            poly[j+1] += 4*c
        for j, c in enumerate(cheb[-2]):
            poly[j] -= c
        cheb.append(poly)
    margin = [0]*len(weights)
    for k, poly in enumerate(cheb):
        inner = sum(x*y for x,y in zip(weights, weights[k:]))
        for j, c in enumerate(poly):
            margin[j] += (2 if k else 1)*inner*c
    margin[0] -= 2**(2*(N+1))
    degree = len(weights)-1
    return [sum(margin[j]*F(comb(k,j),comb(degree,j)) for j in range(k+1))
            for k in range(degree+1)]


def subdivide(row):
    left, right = [], []
    while row:
        left.append(row[0])
        right.append(row[-1])
        row = [(a+b)/2 for a,b in zip(row,row[1:])]
    return left, list(reversed(right))


def run():
    slopes = sorted({F(p,q) for q in range(1,N+1)
                     for p in range((3*q+1)//2,(5*q-1)//3+1)})
    assert len(slopes) == 8
    for r in slopes:
        floors = [(k*r.numerator)//r.denominator for k in range(N+1)]
        increments = [b-a for a,b in zip(floors,floors[1:])]
        weights = [d*(-2)**j*3**(N-1-j) for j,d in enumerate(increments)]
        count = disk_count(weights)
        blocks = [circle_margin(weights)]
        for _ in range(2):
            blocks = [sub for b in blocks for sub in subdivide(b)]
        minimum = min(min(block) for block in blocks)
        assert count == 1 and minimum > 0
        print(r, ''.join(map(str,increments)), count, minimum)


if __name__ == '__main__':
    run()

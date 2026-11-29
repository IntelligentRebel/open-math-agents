"""Check Sun's sign formula for 1 <= n,s <= 8; pure Python rational arithmetic."""
from fractions import Fraction
from math import comb, factorial, prod


def det(matrix):
    rows = [row[:] for row in matrix]
    result = Fraction(1)
    for j in range(len(rows)):
        pivot = next((i for i in range(j, len(rows)) if rows[i][j]), None)
        if pivot is None:
            return Fraction(0)
        if pivot != j:
            rows[pivot], rows[j] = rows[j], rows[pivot]
            result = -result
        result *= rows[j][j]
        for i in range(j + 1, len(rows)):
            ratio = rows[i][j] / rows[j][j]
            for k in range(j + 1, len(rows)):
                rows[i][k] -= ratio * rows[j][k]
    return result


def main():
    for s in range(1, 9):
        harmonic = [Fraction(0)]
        for k in range(1, 17):
            harmonic.append(harmonic[-1] + Fraction(1, k**s))
        for n in range(1, 9):
            H = [harmonic[i:i + n + 1] for i in range(n + 1)]
            h = det(H)
            assert (-1)**n * h > 0
            if s == 1:
                known = ((-1)**n * 2 * harmonic[n] /
                         (factorial(n) * prod(comb(2*j, j)*comb(2*j-1, j) for j in range(1, n+1))))
                assert h == known
            v = [Fraction(1, (i+1)**s) for i in range(n)]
            D = []
            for i in range(n):
                row = []
                for j in range(n):
                    a = Fraction(1, i+j+1)
                    b = Fraction(1, i+j+2)
                    difference = H[i+1][j] + H[i][j+1] - H[i+1][j+1] - H[i][j]
                    assert difference == a**s - b**s == sum(a**(s-r)*b**(r+1) for r in range(s))
                    row.append(difference)
                D.append(row)
            assert det(D) > 0
            block = [[Fraction(0), *v], *[[v[i], *[-d for d in D[i]]] for i in range(n)]]
            assert det(block) == h
    print("64 exact determinant signs and block identities verified; 8 ordinary-order evaluations match Cigler.")


if __name__ == "__main__":
    main()

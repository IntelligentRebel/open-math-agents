"""Verify the bounded prime cases and the exact p² sharpness certificates."""
from math import comb, isqrt


def primes_through(bound):
    return [p for p in range(2, bound + 1) if all(p % d for d in range(2, isqrt(p) + 1))]


def moments(p, apery):
    def moment(n):
        if apery:
            return sum(comb(n, k)**2 * comb(n + k, k) for k in range(n + 1))
        return sum(comb(n, k)**3 for k in range(n + 1))

    return [moment(n) for n in range(p)]


def hankel(values):
    order = (len(values) + 1) // 2
    return [values[i:i + order] for i in range(order)]


def rank_modulo(matrix, p):
    rows = [[entry % p for entry in row] for row in matrix]
    rank = 0
    for col in range(len(rows)):
        pivot = next((i for i in range(rank, len(rows)) if rows[i][col]), None)
        if pivot is None:
            continue
        rows[rank], rows[pivot] = rows[pivot], rows[rank]
        inverse = pow(rows[rank][col], -1, p)
        for i in range(rank + 1, len(rows)):
            multiple = rows[i][col] * inverse % p
            if multiple:
                rows[i] = [(x - multiple*y) % p for x, y in zip(rows[i], rows[rank])]
        rank += 1
    return rank


def determinant(matrix):
    """Fraction-free elimination over the integers, with row pivoting."""
    rows = [r[:] for r in matrix]
    n = len(rows)
    sign = previous = 1
    for j in range(n - 1):
        pivot = next((i for i in range(j, n) if rows[i][j]), None)
        if pivot is None:
            return 0
        if j != pivot:
            rows[j], rows[pivot] = rows[pivot], rows[j]
            sign = -sign
        for i in range(j + 1, n):
            for k in range(j + 1, n):
                numerator = rows[j][j] * rows[i][k] - rows[i][j] * rows[j][k]
                rows[i][k], remainder = divmod(numerator, previous)
                assert not remainder
        previous = rows[j][j]
    return sign * rows[-1][-1]


def main():
    counts = [0, 0]
    for p in primes_through(200):
        conditions = [p % 4 == 1 and p % 24 != 1,
                      p // 10 % 2 == 1 and p % 40 not in (31, 39)]
        for index, eligible in enumerate(conditions):
            if not eligible:
                continue
            family = "Apéry" if index else "Franel"
            matrix = hankel(moments(p, apery=bool(index)))
            corank = len(matrix) - rank_modulo(matrix, p)
            required = 2 if index and p % 40 in (11, 19) else 1
            assert corank >= required, (family, p, corank, required)
            counts[index] += 1
    print(f"Through 200: {counts[0]} Franel and {counts[1]} Apéry prime cases passed.")

    for p, expected in ((11, 8), (19, 7)):
        value = determinant(hankel(moments(p, apery=True)))
        quotient, remainder = divmod(value, p**2)
        assert remainder == 0 and quotient % p == expected
        print(f"p={p}: determinant/p² is {expected} modulo {p}.")


if __name__ == "__main__":
    main()

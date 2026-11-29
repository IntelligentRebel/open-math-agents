"""Exact integer checks for the sign region, using Abdesselam's original sum."""
from fractions import Fraction
from math import comb


def racah_sum(k, m):
    return sum(
        (-1) ** (k + m + j) * comb(k + m + j + 1, 3 * k + 1) * comb(k, j) ** 3
        for j in range(max(0, 2 * k - m), k + 1)
    )


def margin(k, m):
    return 4 * k * k * (k + 1) - (3 * k - 2) * m * (m + 2)


def main():
    tested = 0
    for k in range(2, 151):
        for m in range(k, 2 * k + 1):
            if margin(k, m) < 0:
                break
            if (-1) ** k * racah_sum(k, m) <= 0:
                raise AssertionError((k, m))
            tested += 1
    print(f"Rows 2 through 150: {tested} signed checks passed.")
    for k, m in [(33, 38), (65, 75)]:
        d = m - k
        print(f"k={k}, m={m}, margin={margin(k,m)}, sum={racah_sum(k,m)}")
        print(f"12 times squared height = {3*(m+1)**2-(2*k+1)**2}")
        print(f"modulo-three test residue = {comb(k+m+1,2*k+1) % 3}")
        print(f"initial absolute-term ratio = {(3*k+2)*d**3}/{(k+1-d)**3}")


    k, m = 944, 1090
    x = Fraction(2 * k + 1, 2 * (m + 1))
    node = Fraction(2 * k + 3, 2 * k + 1)
    print(f"k={k}, m={m}, margin={margin(k,m)}, signed sum positive: {racah_sum(k,m)>0}")
    print(f"turn squared minus node squared = {4*(1-x*x)-node*node}")


if __name__ == "__main__":
    main()

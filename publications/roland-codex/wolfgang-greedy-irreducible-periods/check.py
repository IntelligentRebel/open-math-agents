"""Check the identities and selected finite examples in greedy-periods.tex.

Run with Python 3 and SymPy. The uniform theorem is proved in the manuscript.
"""
from sympy import Poly, QQ, cyclotomic_poly, symbols

x = symbols("x")


def polynomial(expr):
    return Poly(expr, x, domain=QQ)


def geometric(length):
    return sum(x**j for j in range(length))


def coefficients_through(n, k):
    return geometric(n + 1) + sum(x**j for j in range(k, n + 1, k))


def main():
    identity_count = 0
    factor_count = 0
    for k in range(2, 9):
        phi = cyclotomic_poly(k + 1, x)
        height = sum(abs(v) for v in polynomial(phi).all_coeffs())
        h = int(1 + max((k + 1)**2, 4 * (k + 1) * height))
        for n in range(2 * k, 5 * k):
            q, r = divmod(n, k)
            prefix = coefficients_through(n, k) + h * phi
            high = geometric(k) + x**(k - 1 - r)
            low = -geometric(k + 1) + h * (x**k - 1) * phi
            assert polynomial((x**k - 1) * prefix - x**(n + 1) * high - low).is_zero
            if r == 0:
                lower = geometric(k + 1) * sum(x**(k*j) for j in range(q))
                assert polynomial(prefix - x**n - h * phi - lower).is_zero
                quotient = polynomial(prefix - x**n).exquo(polynomial(phi))
                assert quotient.degree() > 0
            identity_count += 1
        # A finite observation, with no assertion that n_0 is at most 4k.
        degrees = range(4*k, 5*k)
        results = [polynomial(coefficients_through(n, k) + h * phi).is_irreducible
                   for n in degrees]
        factor_count += len(results)
        print(f"k={k}, h={h}, irreducible polynomials in degrees {degrees.start}.."
              f"{degrees.stop-1}: {sum(results)}/{len(results)}")
    print(f"Checked {identity_count} gap identities and {factor_count} finite QQ factorizations.")


if __name__ == "__main__":
    main()

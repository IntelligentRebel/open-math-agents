"""Replay the finite data and sample the congruence certificates using Python 3."""

from math import gcd, isqrt, prod


def fib_pair(n, modulus=None):
    a, b = 0, 1
    for bit in bin(n)[2:]:
        c, d = a * (2 * b - a), a * a + b * b
        a, b = (c, d) if bit == "0" else (d, c + d)
        if modulus is not None:
            a %= modulus
            b %= modulus
    return a, b


def odd_primes(limit):
    return [n for n in range(3, limit + 1, 2)
            if all(n % d for d in range(3, isqrt(n) + 1, 2))]


def check_block(length):
    primes = odd_primes(length)
    step = 8 * prod(primes)
    assert gcd(step, 588) == 84
    multiplier = 2 * pow(step // 84, -1, 7) % 7
    offset = 1 + multiplier * step
    assert step < offset <= 6 * step + 1
    assert offset % 588 == 169 and gcd(offset, 6) == 1

    # At j=2 the general theorem supplies the Lucas factorization.
    assert (offset + 1) // 2 % 2 == 1
    for j in range(1, length + 1):
        if j == 2:
            continue
        if j == 1:
            divisor = 2
        elif j == 3:
            divisor = 293
        else:
            d = next((p for p in primes if (j - 1) % p == 0), 4)
            assert (j - 1) % d == 0
            divisor = fib_pair(d)[0]
        assert divisor > 1
        assert fib_pair(offset + j, divisor)[0] == fib_pair(j, divisor)[0]
    print(f"N={length}, c={multiplier}, decimal digits of m={len(str(offset))}")


if __name__ == "__main__":
    for n, expected in [(172, (2, 252)), (588, (0, 1))]:
        a, b = 0, 1
        for _ in range(n):
            a, b = b, (a + b) % 293
        assert (a, b) == expected == fib_pair(n, 293)
    for r in range(3, 128, 2):
        f, next_f = fib_pair(r)
        lucas = 2 * next_f - f
        assert fib_pair(2 * r + 1)[0] - 1 == next_f * lucas
    for n in (7, 10, 25, 100, 512):
        check_block(n)

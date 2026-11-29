"""Check the interval coupling using exact integer masses; no external packages."""

from collections import defaultdict


def verify_coupling(radius):
    n = radius + 1
    h = 2 * n - 1
    denominator = 4 * n * n * h
    baseline = 2 * h
    extra = defaultdict(int)
    for u in range(-radius, radius + 1):
        residual = denominator // h - (n - abs(u)) * baseline
        assert residual >= 0 and residual % 2 == 0
        lower, odd = divmod(radius - u, 2)
        # If the midpoint is integral both contributions refer to the same pair.
        for a in (lower, lower + odd):
            assert 0 <= a < n and 0 <= a + u < n
            extra[a, a + u] += residual // 2

    marginal = [baseline * n] * n
    differences = [baseline * (n - abs(u)) for u in range(-radius, radius + 1)]
    for (a, b), mass in extra.items():
        assert extra[b, a] == mass
        marginal[a] += mass
        differences[b - a + radius] += mass

    assert sum(marginal) == denominator
    assert all(h * mass == denominator for mass in differences)
    largest = max(marginal)
    assert 2 * n * largest <= 3 * denominator
    # Every pair receives at least the baseline. This single integer
    # inequality checks domination simultaneously for every pair of states.
    assert 9 * baseline * denominator >= 2 * largest**2


if __name__ == "__main__":
    for radius in (*range(1, 21), 100, 1000):
        verify_coupling(radius)
    assert 7 * 81 < 9 * 64
    assert 11**9 < 10**10
    assert 11 * 10**10 * 1000 < 10**100
    print("22 interval couplings and the three numerical comparisons passed.")

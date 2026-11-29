"""Numerical and exact finite-recurrence checks for the accompanying paper.

Run with Python 3.10+ and NumPy. Arrays use signed 64-bit integers. The
assertion before each modular product bounds the largest possible entry.
"""
from functools import cache
from math import comb

import numpy as np


def multinomial(n, left, right):
    if left + right > n:
        return 0
    return comb(n, left) * comb(n - left, right)


def transfer(k, modulus):
    """Build the six nonzero blocks, the initial row and the terminal column."""
    n = k - 1
    weights = np.array([
        [multinomial(n, a, b) % modulus for b in range(k + 1)]
        for a in range(k + 1)
    ], dtype=np.int64)
    initial = np.zeros((3, k), dtype=np.int64)
    terminal = np.zeros_like(initial)
    blocks = {}
    for q in range(3):
        left_shift = int(q == 0)
        for h in range(q, 3):
            right_shift = int(h == 2)
            window = weights[left_shift:left_shift+k, right_shift:right_shift+k]
            blocks[q, h] = np.ascontiguousarray(comb(2-q, h-q) * window % modulus)
        right_shift = int(q == 2)
        initial[q] = comb(2, q) * weights[0, right_shift:right_shift+k] % modulus
        terminal[q] = weights[left_shift:left_shift+k, 0]
    return initial, blocks, terminal


def values(k, modulus, count):
    """A(2,k), ..., A(count+1,k) modulo modulus."""
    assert 3 * k * (modulus - 1)**2 < 2**63
    row, blocks, terminal = transfer(k, modulus)
    for _ in range(count):
        yield int((row * terminal).sum() % modulus)
        row = np.array([
            sum(row[q] @ blocks[q, h] for q in range(h + 1)) % modulus
            for h in range(3)
        ])


def direct_count(d, k):
    """Recursively append letters, without any transfer across alphabet cuts."""
    @cache
    def solve(left, previous):
        if not any(left):
            return 1
        total = 0
        for letter in range(d):
            if left[letter] and (previous == -1 or abs(previous-letter) <= 1):
                nxt = list(left)
                nxt[letter] -= 1
                total += solve(tuple(nxt), letter)
        return total
    return solve((k,) * d, -1)


def reduced_matrix(k, modulus):
    initial, blocks, terminal = transfer(k, modulus)
    zero = np.zeros((k, k), dtype=np.int64)
    full = np.block([[blocks.get((q, h), zero) for h in range(3)] for q in range(3)])
    indices = [i for i in range(3*k) if i not in (k-1, 3*k-1)]
    return full[np.ix_(indices, indices)], terminal.flatten()[indices], initial.flatten()[indices]


def check_operator(p, s):
    k = p**s
    n = k - 1
    period = k // p
    modulus = p**2
    assert 3 * k * (modulus - 1)**2 < 2**63
    matrix, z, initial = reduced_matrix(k, modulus)
    states = [(q, a) for q in range(3) for a in range(n + (q == 1))]
    e = np.array([(-1)**(a + (q == 0)) for q, a in states])
    assert np.all((matrix @ e - z) % modulus == 0)
    assert int(initial @ e) % modulus == 2
    t = matrix % p
    identity = np.eye(len(states), dtype=np.int64)
    assert np.all((((t @ t) % p) @ t - identity) % p == 0)
    assert np.all((z - e) % p == 0)
    g = ((z - e) % modulus) // p
    h = (t @ g) % p
    harmonics = [0]
    for j in range(1, p):
        harmonics.append((harmonics[-1] + pow(j, -1, p)) % p)
    for i, (q, a) in enumerate(states):
        H = harmonics[a // period]
        Hplus = harmonics[(a+1) // period] if q != 1 else 0
        sign = (-1)**a
        assert g[i] == sign * (Hplus, -H, -H)[q] % p
        assert h[i] == sign * (-H, H, Hplus)[q] % p
    index = {state: i for i, state in enumerate(states)}

    def pairing(u, v):
        return sum(comb(2, q) * int(u[i]) * int(v[index[2-q, a]])
                   for i, (q, a) in enumerate(states))
    assert pairing(e, e) == 2
    assert all(pairing(u, v) % p == 0 for u, v in ((g, g), (g, h), (h, h)))
    print(f'Operator, boundary vectors and harmonic identities passed for k={p}^{s}.')


def check_recurrence(p, m, r):
    k, j = m * p**r, m * p**(r-1)
    modulus = p**(3*r)
    dimension = 3*(k+j)
    for d, (a, b) in enumerate(zip(values(k, modulus, dimension),
                                   values(j, modulus, dimension)), 2):
        assert a == b, (p, m, r, d, a, b)
    print(f'p={p}, m={m}, r={r}, modulus={modulus}, widths 2..{dimension+1}: '
          'all widths by Cayley-Hamilton.')


if __name__ == '__main__':
    for k in range(1, 5):
        for d, result in enumerate(values(k, 10**7, 5), 2):
            assert result == direct_count(d, k) % 10**7
    print('20 independent direct word counts passed.')
    for prime, exponent in ((5, 1), (7, 1), (11, 1), (13, 1), (5, 2), (7, 2), (5, 3)):
        check_operator(prime, exponent)
    for triple in ((5,1,1), (5,1,2), (5,1,3), (5,2,1), (5,2,2),
                   (7,1,1), (7,1,2), (11,1,1), (13,1,1)):
        check_recurrence(*triple)

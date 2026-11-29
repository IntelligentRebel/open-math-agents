"""Check the lifting condition on every invertible Lipschitz residue modulo 3."""
from collections import Counter
from itertools import product


def multiply(x, y):
    a, b, c, d = x
    e, f, g, h = y
    return (a*e-b*f-c*g-d*h, a*f+b*e+c*h-d*g,
            a*g-b*h+c*e+d*f, a*h+b*g-c*f+d*e)


def conjugate(x):
    a, b, c, d = x
    return a, -b, -c, -d


def verify():
    alpha = (1, 1, 1, 0)
    units = [(1, 0, 0, 0), (0, 1, 0, 0), (0, 0, 1, 0), (0, 0, 0, 1)]
    choices = Counter()
    for x in product(range(3), repeat=4):
        norm = sum(t*t for t in x)
        if norm % 3 == 0:
            continue
        valid = []
        for idx, v in enumerate(units):
            beta = multiply(alpha, v)
            numerator = multiply(multiply(alpha, x), conjugate(beta))
            if all(t % 3 == 0 for t in numerator):
                y = tuple(t//3 for t in numerator)
                assert sum(t*t for t in y) == norm
                assert y[0] == multiply(conjugate(v), x)[0]
                valid.append(idx)
        assert len(valid) == 1
        choices[valid[0]] += 1
    assert sorted(choices.values()) == [12, 12, 12, 12]
    print('48 invertible residues, each with one correcting unit modulo sign.')
    print('Corrections for 1, i, j, k:', [choices[v] for v in range(4)])


if __name__ == '__main__':
    verify()

"""Distinct signature counts for the two-row, four-column core (Python 3)."""

from itertools import product

VERTICES = tuple(product(range(4), range(2)))
LEFT, RIGHT = (0, 0), (3, 0)


def manhattan(u, v):
    return abs(u[0] - v[0]) + abs(u[1] - v[1])


def distance(u, v):
    return min(manhattan(u, v),
               manhattan(u, LEFT) + 1 + manhattan(RIGHT, v),
               manhattan(u, RIGHT) + 1 + manhattan(LEFT, v))


def signature_count(landmarks):
    return len({tuple(distance(v, s) for s in landmarks) for v in VERTICES})


def label(v):
    return "TB"[v[1]] + str(v[0])


if __name__ == "__main__":
    print("   ", " ".join(map(label, VERTICES)))
    for s in VERTICES[:4]:
        print(label(s), " ".join(str(signature_count((s, t))) for t in VERTICES))
    if max(signature_count((s, t)) for s, t in product(VERTICES, repeat=2)) >= 8:
        raise RuntimeError("Found a resolving pair")
    if signature_count((LEFT, RIGHT, (1, 0))) != 8:
        raise RuntimeError("Proposed landmarks fail")

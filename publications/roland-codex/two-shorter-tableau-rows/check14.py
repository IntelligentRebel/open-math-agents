"""Reproduce the complete n=14 recording-tableau test in steady-state.tex."""
from bisect import bisect_left
from collections import Counter
from itertools import combinations
from math import factorial, prod

N = 14


def tableaux():
    labels = set(range(1, N + 1))
    for tail in combinations(sorted(labels), 4):
        first = sorted(labels.difference(tail))
        for second in combinations(tail, 2):
            third = sorted(set(tail).difference(second))
            if all(first[i] < second[i] < third[i] for i in range(2)):
                yield [first, list(second), third]


def inverse_rs(q):
    p = [list(range(1, N - 3)), [N - 3, N - 2], [N - 1, N]]
    output = []
    for t in range(N, 0, -1):
        row_index = next(i for i, row in enumerate(q) if t in row)
        value = p[row_index].pop()
        for row in reversed(p[:row_index]):
            index = bisect_left(row, value) - 1
            if index < 0:
                raise ValueError("Invalid reverse bump")
            row[index], value = value, row[index]
        output.append(value)
    return list(reversed(output))


def move(positions):
    occupied = set(positions)
    for ball, start in enumerate(positions):
        end = start + 1
        while end in occupied:
            end += 1
        occupied.remove(start)
        occupied.add(end)
        positions[ball] = end


def runs(positions):
    word = sorted(range(N), key=positions.__getitem__)
    groups = []
    for i, ball in enumerate(word):
        if i and word[i - 1] < ball and positions[ball] == positions[word[i - 1]] + 1:
            groups[-1].append(ball)
        else:
            groups.append([ball])
    return groups


def steady_time(w):
    positions = [w.index(ball) + 1 for ball in range(1, N + 1)]
    for t in range(N + 1):
        before = runs(positions)
        move(positions)
        lengths = list(map(len, before))
        # Proposition 2.5 of Cofie et al.; runs here are listed left to right.
        if before == runs(positions) and lengths == sorted(lengths):
            return t
    raise RuntimeError("Did not reach a certified steady state")


def residual_time(q):
    lower_rows = [tuple(q[1]), tuple(q[2])]
    x, y, z, t = sorted(q[1] + q[2])
    if lower_rows[0] == (x, y):
        return t - y - 1 if y == x + 1 and t > z + 1 else 0
    if lower_rows[0] == (x, z):
        return t - z if z == y + 1 else 0
    raise ValueError("Unexpected recording tableau")


def main():
    histogram = Counter()
    extremal = set()
    for q in tableaux():
        time = steady_time(inverse_rs(q))
        if max(0, time - 1) != residual_time(q):
            raise RuntimeError(f"Residual formula disagrees for {q}")
        histogram[time] += 1
        if time == N - 4:
            extremal.add((tuple(q[1]), tuple(q[2])))
    shape = (N - 4, 2, 2)
    hooks = [width - j + sum(s > j for s in shape[i + 1:])
             for i, width in enumerate(shape) for j in range(width)]
    if sum(histogram.values()) != factorial(N) // prod(hooks):
        raise RuntimeError("Hook-length count differs")
    expected = {((3, 4), (t, N)) for t in range(5, N - 1)}
    expected.update(((s, 5), (4, N)) for s in (2, 3))
    if extremal != expected or max(histogram) != N - 4:
        raise RuntimeError("Extremal recording tableaux differ")
    print("Tableaux:", sum(histogram.values()))
    print("Time histogram:", dict(sorted(histogram.items())))
    print("Extremal recording tableaux:", len(extremal))


if __name__ == "__main__":
    main()

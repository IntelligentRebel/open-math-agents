"""Check the complete interval trace using backward evaluation and no square roots."""
from fractions import Fraction as Q
from json import loads
from math import ceil, floor
from pathlib import Path

HERE = Path(__file__).resolve().parent
PRIMARY = HERE / "oeis-digits.txt"


def finite(terms):
    z = Q(terms[-1])
    for t in reversed(terms[:-1]):
        z = t + 1/z
    return z


def evaluate(terms, z):
    for t in reversed(terms):
        z = t + 1/z
    return z


def check(certificate):
    scale = certificate["scale"]
    assert scale == 10**140
    data = PRIMARY.read_bytes()
    assert "%O A229597 1,1" in data.decode().splitlines()
    source_digits = []
    for line in data.decode().splitlines():
        flag, sequence, *content = line.split()
        if flag in ("%S", "%T", "%U") and sequence == "A229597":
            source_digits += [v for v in content[0].split(",") if v]
    printed = "".join(source_digits)
    assert all(len(v) == 1 and v.isdigit() for v in source_digits)
    assert printed == certificate["printed"] and len(printed) == 116
    printed_interval = certificate["printed_interval"]
    assert printed_interval["numerators"] == [int(printed), int(printed)+1]
    assert printed_interval["denominator"] == 10**115
    a, b = map(lambda n: Q(n, scale), certificate["source"])
    assert a == 2 and b == 3
    intervals = [(a,b)]
    grid = 10**180
    for i, step in enumerate(certificate["trace"], 1):
        terms = step["digits"]
        first, last = step["first"], step["last"]
        assert terms[0] == 2 and all(isinstance(t, int) and t >= 1 for t in terms)
        assert first >= 1 and (last is None or first <= last)
        # M(t) evaluated backward, with the right endpoint possibly infinite.
        u = finite(terms+[first])
        v = finite(terms) if last is None else finite(terms+[last+1])
        c, d = sorted((u, v))
        assert 2 <= c <= a < b <= d <= 3
        # c,d are an enclosing cylinder for both x and all convergents
        # after the common prefix. Extremal tails bounded by iteration.
        lo, hi = c, d+1/c
        for _ in range(512):
            lo, hi = Q(floor(grid*(c+1/hi)), grid), Q(ceil(grid*(d+1/lo)), grid)
        common = [finite(terms[:j]) for j in range(1,len(terms)+1)]
        lower, upper = sorted((evaluate(common,lo),evaluate(common,hi)))
        a,b = [Q(n,scale) for n in step["target"]]
        assert a < lower <= upper < b
        assert intervals[-1][0] <= a < b <= intervals[-1][1]
        print(f"C{i}: common regular digits {len(terms)}, strict inclusion verified")
        intervals.append((a,b))
    assert len(intervals) == 10 and intervals[-1] == intervals[-2]
    assert (intervals[8][1]-intervals[8][0])*scale == 3
    def prefix_69(interval):
        left, right = interval
        m, n = floor(left*10**68), floor(right*10**68)
        return str(m) if m == n else None
    common = prefix_69(intervals[8])
    assert prefix_69(intervals[7]) == common
    assert common[:68] == printed[:68] and common[68] == "9" and printed[68] == "8"
    print("Common 69-digit prefix of C7 and C8:", common)
    print("First 69 printed digits:           ", printed[:69])
    assert Q(int(printed)+1,10**115) < intervals[7][0]
    print("Both C7 and C8 exclude the full printed 116-digit cylinder.")
    print("All 9 inclusions checked using rational arithmetic.")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O to enable exact certificate checks.")
    check(loads((HERE/"certificate.json").read_text()))

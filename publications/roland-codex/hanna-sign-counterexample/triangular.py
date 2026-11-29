"""Exact coefficient recurrence for Hanna's formal identity. Standard library only."""
from math import comb
from pathlib import Path
from hashlib import sha256
import json

HERE = Path(__file__).resolve().parent


def polynomial_rows(degree):
    """Coefficients [x^m y^s] of the bivariate right hand side."""
    rows = [{} for _ in range(degree + 1)]
    for n in range(degree + 1):
        for i in range(n + 1):
            initial = n * (1 + i)
            if initial > degree:
                break
            numerator = comb(n, i)
            for j in range((degree - initial) // (n + 1) + 1):
                row = rows[initial + (n + 1)*j]
                k = i + j
                row[k] = row.get(k, 0) + (-1)**j * numerator * comb(n+j, j)
    return [[(k, z) for k, z in row.items() if z] for row in rows]


def solve(index):
    degree = index + 1
    rows = polynomial_rows(degree)
    assert dict(rows[0]) == {0: 1} and dict(rows[1]) == {0: 1, 1: -1}
    a = [1]
    powers = [[1] for _ in range(degree + 1)]
    powers[1] = a
    for t in range(1, index + 1):
        # The coefficient of x^(t+1) from x(1-A) is -a[t].
        value = 0
        for m in range(2, t + 2):
            for k, z in rows[m]:
                value += z * powers[k][t + 1 - m]
        a.append(value)
        if t < index:
            powers[0].append(0)
            for k in range(2, degree - t + 1):
                prev = powers[k-1]
                powers[k].append(sum(a[j] * prev[t-j] for j in range(t+1)))
    return a


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('Run without -O so all certificate checks are enabled.')
    coefficients = solve(526)
    # Each line is a base-ten integer followed by a single LF, starting at index 0.
    trace = ''.join(f'{value}\n' for value in coefficients).encode('ascii')
    published = ''.join(f'{value}\n' for value in coefficients[:311]).encode('ascii')
    decimal_witness = str(coefficients[526])
    failed = [i for i in range(15, 527) if (-1)**((i-1)//7) * coefficients[i] <= 0]
    assert failed == [526] and coefficients[526] > 0
    assert sha256(published).hexdigest() == '7b8bc56248a76270e3257afc5cced68d665168abb8e6965049337ecc916388c9'
    assert sha256(trace).hexdigest() == '14d0fc607b64908ba9e9a3dcbc0402bb8b189ef0c6e5dddcc15e50282491a3d9'
    assert sha256(decimal_witness.encode('ascii')).hexdigest() == 'cd7568bd9466302996116892d280baf11763b67cd23bb717e5f1b1b775baf1e3'
    assert (HERE / 'coefficients.txt').read_bytes() == trace
    report = {'verified_source_indices': [0, 310], 'first_conjectured_index': 15,
              'first_failing_index': failed[0], 'n': 75, 'k': 1,
              'coefficient': decimal_witness, 'coefficient_digits': len(decimal_witness),
              'witness_sha256': sha256(decimal_witness.encode('ascii')).hexdigest(),
              'trace_sha256': sha256(trace).hexdigest(),
              'published_prefix_sha256': sha256(published).hexdigest()}
    print(json.dumps(report, indent=2))

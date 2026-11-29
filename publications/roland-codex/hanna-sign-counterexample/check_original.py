"""Verify a finite solution of Hanna's original power-series equation over Z."""
from math import comb
from pathlib import Path
import hashlib
import json


def multiply(left, right, length):
    result = [0] * length
    for i, a in enumerate(left[:length]):
        if a:
            for j, b in enumerate(right[:length - i]):
                result[i + j] += a * b
    return result


def binomial_power(exponent, shift, degree, powers):
    """(1 + x**shift A)**exponent, through the given degree."""
    coefficients = [1] + [0] * degree
    if exponent == 0:
        return coefficients
    for k in range(1, min(exponent, degree // shift) + 1):
        scalar = comb(exponent, k)
        offset = shift * k
        for j, value in enumerate(powers[k][:degree - offset + 1]):
            coefficients[offset + j] += scalar * value
    return coefficients


def verify(path):
    data = path.read_bytes()
    coefficients = [int(line) for line in data.splitlines()]
    degree = len(coefficients)
    assert degree == 527
    max_power = max(max(min(n, (degree-n)//n) if n else 0,
                        min(n+1, (degree-n)//(n+1))) for n in range(degree+1))
    powers = [[1], coefficients]
    while len(powers) <= max_power:
        powers.append(multiply(powers[-1], coefficients, degree))
    total = [0] * (degree + 1)
    for n in range(degree + 1):
        # The summand has an exterior factor x^n. Form the two positive
        # powers independently and divide their formal series by long division.
        maximum = degree - n
        numerator = binomial_power(n, n, maximum, powers)
        denominator = binomial_power(n+1, n+1, maximum, powers)
        assert denominator[0] == 1
        quotient = []
        for j in range(maximum + 1):
            value = numerator[j]
            for i in range(n+1, j+1):
                value -= denominator[i] * quotient[j-i]
            quotient.append(value)
            total[n+j] += value
    assert total == [1] + [0] * degree
    first_failure = next(i for i in range(15, degree)
                         if (-1)**((i-1)//7) * coefficients[i] <= 0)
    assert first_failure == 526 and coefficients[526] > 0
    return {'sha256': hashlib.sha256(data).hexdigest(), 'coefficients': degree,
            'identity_through_degree': degree, 'first_failing_index': first_failure,
            'block': 75, 'position': 1, 'expected_sign': -1,
            'actual_coefficient': str(coefficients[526])}


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('Run without -O so all certificate checks are enabled.')
    print(json.dumps(verify(Path(__file__).with_name('coefficients.txt')), indent=2))

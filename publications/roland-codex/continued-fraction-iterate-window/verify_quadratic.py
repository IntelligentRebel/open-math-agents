"""Compare both continued-fraction image endpoints as quadratic surds, exactly."""
from fractions import Fraction as F
from itertools import takewhile
from json import loads
from pathlib import Path

HERE = Path(__file__).resolve().parent
IDENTITY = (1, 0, 0, 1)


def adjoin(matrix, term):
    """Right multiplication by [[p,q],[q,0]] for the partial quotient p/q."""
    a, b, c, d = matrix
    p, q = term.numerator, term.denominator
    return a*p+b*q, a*q, c*p+d*q, c*q


def endpoint(matrix, integer):
    a, b, c, d = matrix
    return F(a, c) if integer is None else F(a*integer+b, c*integer+d)


def sgn(x):
    return (x > 0) - (x < 0)


def sign_at_root(linear, constant, shift, product):
    """Sign of linear*r+constant at the positive root of r²-shift*r-product."""
    if linear == 0:
        return sgn(constant)
    threshold = F(-constant, linear)
    if threshold <= 0:
        return sgn(linear)
    return -sgn(linear) * sgn(threshold*threshold-shift*threshold-product)


def compare(matrix, root_parameters, endpoint):
    a, b, c, d = matrix
    h, k = endpoint.numerator, endpoint.denominator
    return sign_at_root(a*k-h*c, b*k-h*d, *root_parameters)


def review():
    data = loads((HERE / "certificate.json").read_bytes())
    grid = data["scale"]
    source = list(map(lambda z: F(z, grid), data["source"]))
    assert grid == 10**140 and source == [2, 3]
    trail = [source]
    for index, step in enumerate(data["trace"], 1):
        m = g = IDENTITY
        digits = step["digits"]
        assert digits[0] == 2 and all(type(t) is int and t > 0 for t in digits)
        for digit in digits:
            m = adjoin(m, digit)
            convergent = endpoint(m, None)
            g = adjoin(g, convergent)
        u, v = step["first"], step["last"]
        assert 1 <= u and (v is None or u <= v)
        c, d = sorted((endpoint(m, u), endpoint(m, v+1 if v is not None else None)))
        left, right = source
        assert 2 <= c <= left < right <= d <= 3
        new = [F(z, grid) for z in step["target"]]
        assert left <= new[0] < new[1] <= right
        for root in [(c, c/d), (d, d/c)]:
            assert compare(g, root, new[0]) == 1
            assert compare(g, root, new[1]) == -1
        print(f"C{index}  regular prefix {len(digits):3}  cylinder and four strict quadratic comparisons PASS")
        source = new
        trail.append(new)
    assert len(trail) == 10 and trail[8] == trail[9] and (trail[8][1]-trail[8][0])*grid == 3
    primary = HERE / 'oeis-digits.txt'
    lines = primary.read_text().splitlines()
    assert '%O A229597 1,1' in lines
    digits = ''.join(line.split()[2].replace(',', '') for line in lines if line[:2] in ['%S','%T','%U'])
    assert len(digits) == 116
    print('OEIS 1-based first mismatch and digits:')
    def word(t):
        return str(t.numerator*10**140//t.denominator)
    for i in [6,7,8]:
        left,right = trail[i]
        constant = ''.join(x for x,y in takewhile(lambda pair: pair[0]==pair[1], zip(word(left),word(right))))
        first = next((j for j,(u,v) in enumerate(zip(digits,constant),1) if u!=v),None)
        print(f'C{i}: {len(constant)} common significant digits, first mismatch {first}')
        if i>=7:
            assert first==69 and digits[first-1]=='8' and constant[first-1]=='9'
            assert F(int(digits)+1,10**115) < left
        else:
            assert first is None
    print('C8 = C9; scaled width is 3.')


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('Run without -O to enable exact certificate checks.')
    review()

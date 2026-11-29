"""Independent A109134 certificate by winding on rational circular arcs."""
from fractions import Fraction as Q
from math import floor

R = Q(2,3)
N = 12
M = 1024
SLOPE_LO = Q(3,2)
SLOPE_HI = Q(5,3)


def series_numerators(coeffs, x, y, d):
    """Return Re, Im and the positive denominator of P((x+i*y)/d)."""
    re, im = coeffs[-1], 0
    denominator = 1
    for c in reversed(coeffs[:-1]):
        denominator *= d
        re, im = re*x - im*y + c*denominator, re*y + im*x
    return re, im, denominator


def vertices(coeffs):
    # On each quadrant z=R*i^j*(1-t²+2it)/(1+t²), 0<=t<=1.
    for j in range(4):
        for k in range(M):
            x, y, d = 2*(M*M-k*k), 4*M*k, 3*(M*M+k*k)
            if j == 1:
                x, y = -y, x
            elif j == 2:
                x, y = -x, -y
            elif j == 3:
                x, y = y, -x
            yield series_numerators(coeffs, x, y, d)


def winding(coeffs):
    # |dP(z(t))/dt| <= 4*sum_{l>=1} l R^l = 24.
    derivative_bound = 4*R/(1-R)**2
    tail = 2*R**N/(1-R)
    margin = tail+derivative_bound/M
    square_n, square_d = margin.numerator**2, margin.denominator**2
    min_n, min_d = None, 1
    rotated_vertices = []
    for re, im, den in vertices(coeffs):
        n, d = re*re+im*im, den*den
        assert n*square_d > d*square_n
        if min_n is None or n*min_d < min_n*d:
            min_n, min_d = n, d
        # The ray used for oriented crossings is arg(z)=pi/4.
        rotated_vertices.append((re+im, im-re))
    oriented_count = 0
    for (x0, y0), (x1, y1) in zip(rotated_vertices, rotated_vertices[1:]+rotated_vertices[:1]):
        det = x0*y1-x1*y0  # Positive denominators cancel in the sign.
        if y0 <= 0 < y1 and det > 0:
            oriented_count += 1
        if y1 <= 0 < y0 and det < 0:
            oriented_count -= 1
    assert oriented_count == 1
    # A common rational modulus bound on all sampled vertices.
    assert min_n*25**2 > min_d*2**2
    return oriented_count


def main():
    boundaries = sorted({Q(k,n) for n in range(1,N+1) for k in range(2*n+1)
                         if SLOPE_LO <= Q(k,n) <= SLOPE_HI})
    assert len(boundaries) == 9
    for left,right in zip(boundaries,boundaries[1:]):
        floors = [floor(n*left) for n in range(N+1)]
        assert all(floor(n*left)+1 >= n*right for n in range(1,N+1))
        coeffs = [(-1)**j*(floors[j+1]-floors[j]) for j in range(N)]
        assert all(abs(c) in (1,2) for c in coeffs)
        value = winding(coeffs)
        print(f"[{left},{right}): winding {value}, all {4*M} grid moduli > 2/25")
    print("Tail plus arc interpolation bound:", 2*R**N/(1-R) + 24*Q(1,M))
    print("All 8 full-circle enclosures checked by integer arithmetic.")


if __name__ == '__main__':
    main()

"""Replay the A215594 cylinder inequalities with integer polynomials (SymPy)."""
from sympy import Poly, symbols, ZZ

u = Poly(symbols("u"), symbols("u"), domain=ZZ)
one = u**0
D = 50


def theta_boxes(x):
    unsigned = signed = 0 * one
    for k in range(-D, D+1):
        exponent = k*(5*k-3)//2
        if exponent <= D:
            term = x**(D-exponent)
            unsigned += term
            signed += (-1 if k % 2 else 1)*term
    return (x-1)*signed, (x-1)*unsigned


def common_prefix(m):
    return [0, 1, m-1, 2, 2*m**2-1, 1, 1, m-1,
               4*m+2, m-1, 2, 2*(m*m+m), 2*(8*m**3-8*m**2+6*m-3)]


def certificate(label, m, entries):
    signed, unsigned = theta_boxes(2*m)
    assert all(Poly(a,u.gens[0],domain=ZZ).eval(0)>0 for a in entries[1:])
    assert all(min(Poly(a,u.gens[0],domain=ZZ).all_coeffs())>=0 for a in entries[1:])
    h_old, h, k_old, k = 0*one, one, one, 0*one
    for a in entries:
        h_old, h = h, a*h+h_old
        k_old, k = k, a*k+k_old
    assert len(entries) % 2 == 1
    lower = (signed-1)*k-(unsigned+1)*h
    upper = (unsigned-1)*(h+h_old)-(signed+1)*(k+k_old)
    for name, poly in (('N-1',signed-1), ('Q-1',unsigned-1),
                       ('lower',lower), ('upper',upper)):
        assert poly.eval(0)>0 and min(poly.all_coeffs())>=0, (label,name,poly)
        print(label, name, poly.degree(), min(poly.all_coeffs()))


certificate("all m=2+u", 2+u, common_prefix(2+u))
certificate("odd m=3+2u", 3+2*u, common_prefix(3+2*u) + [1+u, 1, 1, 1])
certificate("even m=6+2u", 6+2*u, common_prefix(6+2*u) + [3+u, 7, 1, 1+u])
certificate("m=1", one, [0,3,1,1,9,4,7,2,16,1,2,3,4])
certificate("m=2",2*one,common_prefix(2*one)+[1,6,1,48])
certificate("m=4",4*one,common_prefix(4*one)+[2,7,2,161])

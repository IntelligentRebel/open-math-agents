"""Opposite analytic representations and exact inequalities for both OEIS entries."""
from sympy import Poly, ZZ, symbols

T = symbols("t")
t = Poly(T, T, domain=ZZ)
one = t**0

def prefix_endpoints(word):
    # Reverse evaluation, including a terminal fractional part 0 or 1.
    out = []
    for tail in [0, 1]:
        h, k = one*tail + word[-1], one
        for a in reversed(word[:-1]):
            h,k = a*h+k,h
        out.append((h,k))
    return out if len(word)%2 else out[::-1]

def pos(label, expression):
    coeffs = expression.all_coeffs()
    assert min(coeffs)>=0 and coeffs[-1]>0, label
    return (expression.degree(), int(min(coeffs)))

def odd_product(m,suffix):
    x = 2*m
    w=[1,m-1,2,m-1,1,1,m-1,2,m-1,2,4*m**3+m-1]+suffix
    (l,b),(h,k) = prefix_endpoints(w)
    # F^2=theta_3/theta_4. q=x^-1. Omitted exponents start at 36.
    ceiling = 36
    theta3 = x**ceiling + 2*sum((x**(ceiling-j*j) for j in range(1,6)),0*one)
    theta4 = x**ceiling + 2*sum(((-1)**j*x**(ceiling-j*j) for j in range(1,6)),0*one)
    return [pos('theta4 lo', theta4-4),
            pos('lower',(theta3-4)*b*b-(theta4+4)*l*l),
            pos('upper',(theta4-4)*h*h-(theta3+4)*k*k)]

def pent_product(m,w):
    x=2*m
    n=d=one
    # Product over j=1,4 mod 5. At x>=2, loss beyond 40 < 4 x^-41.
    for j in range(1,41):
        if j%5 in (1,4):
            n *= x**j-1
            d *= x**j+1
    (l,b),(h,k)=prefix_endpoints(w)
    return [pos('lower',n*(x**41-4)*b-d*x**41*l),
            pos('upper',d*h-n*k)]

def common(m):
    return [0,1,m-1,2,2*m*m-1,1,1,m-1,4*m+2,m-1,2,2*m*(m+1),16*m**3-16*m*m+12*m-6]

print('A080054 common',odd_product(t+2,[]))
print('A080054 even',odd_product(2*t+4,[1,1,t+1,2,8*t+15]))
print('A080054 odd',odd_product(2*t+5,[1,1,t+1,1,32*t+78]))
print('A215594 common',pent_product(t+2,common(t+2)))
print('A215594 odd',pent_product(2*t+3,common(2*t+3)+[t+1,1,1,1]))
print('A215594 even',pent_product(2*t+6,common(2*t+6)+[t+3,7,1,t+1]))
for m,tail in [(2,[1,6,1,48]),(4,[2,7,2,161])]:
    print('A215594',m,pent_product(m*one,common(m*one)+tail))

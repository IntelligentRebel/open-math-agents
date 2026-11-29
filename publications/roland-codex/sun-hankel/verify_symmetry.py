"""Exact rational-function checks in Q(sqrt(5))(z) for the Franel and Apéry Hankel congruences."""
from sympy import symbols, diff, factor, fraction, rem, discriminant, sqrt, expand, simplify

x,y,z,v=symbols("x y z v")
A=lambda t:t*(t**2+11*t-1)
B=lambda t:3*t**2+22*t-1
C=lambda t:t+3
for T,D in [(-1/z,z),((v*z+1)/(z-v),z-v)]:
    H=[A(z)*diff(T,z)**2-A(T),
       A(z)*(diff(T,z,2)-2*diff(T,z)/D)+B(z)*diff(T,z)-B(T),
       2*A(z)/D**2-B(z)/D+C(z)-C(T)]
    for expr in H:
        num=fraction(factor(expr))[0]
        assert rem(num,v**2+11*v-1,v)==0
R=x*y-z*(1+x)*(1+y)*(1+x+y)
D=x*(x**3*z**2 + 2*x**2*z**2-2*x**2*z + x*z**2-6*x*z+x-4*z)
assert expand(discriminant(R,y)-D)==0
s=sqrt(5); value=(-11+5*s)/2;a=(1+s)/2
Q=value**2*x*(x-8-4*s)
assert expand(D.subs(z,value)-(x-a)**2*Q)==0
assert simplify(5*Q.subs(x,a)+(1+value**2))==0
print("6 pullback identities, quartic discriminant, singular factorization and scalar passed.")
# Franel companion
from sympy import Rational
A=lambda t:t*(t+1)*(8*t-1)
B=lambda t:24*t**2+14*t-1
C=lambda t:8*t+2
for T,D in [(-1/(8*z),z),((-z+Rational(1,8))/(z+1),z+1)]:
    assert factor(A(z)*diff(T,z)**2-A(T))==0
    assert factor(A(z)*(diff(T,z,2)-2*diff(T,z)/D)+B(z)*diff(T,z)-B(T))==0
    assert factor(2*A(z)/D**2-B(z)/D+C(z)-C(T))==0
R=x*y-z*(1+x)*(1+y)*(1+x*y)
assert factor(discriminant(R,y).subs(z,-1)-(x**2+x+1)**2)==0
print("Franel: 6 pullback identities and singular discriminant passed.")

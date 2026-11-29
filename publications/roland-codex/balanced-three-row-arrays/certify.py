"""Exact width-three recurrence certificate. Read the saved official operator verbatim."""
from pathlib import Path
from math import factorial
import re
import sympy as s
from flint import fmpq_poly, fmpq
z, q, E, U, x, y, k = s.symbols("z q E U x y k")
a = (1-2*z)**3
b = z**2
c = (1+2*z+4*z**2)**3
d = -z**2*(1+2*z)**2
D = s.Poly((1-2*z)*(a-b*q)*(c+d*q), z)
T = [s.Rational(3,2), E, 2*U]
for n in range(3,10):
    T.append(s.expand(U*T[n-2]+2*T[n-3]))
# D annihilates the cube of this order-three sequence. Build the numerator
# through degree nine using only these initial polynomial states.
numer = [0]*4
for n in range(10):
    for i in range(n+1):
        for (h,j),val in s.Poly(T[n-i]**3,E,U).terms():
            assert (2*j+h)%3 == 0
            numer[h] += val * z**n * D.nth(i) * q**(j//3)
# The four insertions are 1, E U, E^2 U^2, E^3, multiplied by q^k.
initial=[]
basis=[(0,0),(1,1),(2,2),(3,0)]
for h,j in basis:
    def moment(t):
        l=3*t+j
        total=0
        for g in range(h+1):
            for b1 in range(h-g+1):
                ix=[g,b1,h-g-b1]
                iy=[t+(j-h)//3+v for v in ix]
                if min(iy)>=0:
                    total+=factorial(h)*factorial(l)//s.prod(factorial(v) for v in ix+iy)
        return int(total)
    initial.append([moment(i) for i in range(4)])
# For each pullback, coordinate pair is H and theta H, H=sum (3k)!/k!^3 t^k.
# Columns in each insertion are coefficients of B[k+i],(k+i) B[k+i].
moment_shifts = [
    [1,0,0,0,0,0],
    [9,27,0,-1,0,0],
    [0,0,3,s.Rational(9,2),0,-s.Rational(1,6)],
    [s.Rational(108,5),s.Rational(729,10),s.Rational(1,5),-s.Rational(9,5),0,-s.Rational(1,30)]]
def check_moment_identity(h,j,shifts):
    coeff=0
    for g in range(h+1):
        for v in range(h-g+1):
            ix=[g,v,h-g-v]
            ds=[l+(j-h)//3 for l in ix]
            coeff+=factorial(h)/s.prod(s.factorial(l) for l in ix) * s.rf(3*k+1,j)/s.prod(s.rf(k+1,l) for l in ds)
    ratio=1
    for i in range(3):
        coeff-=(shifts[2*i]+shifts[2*i+1]*(k+i))*ratio
        ratio*=3*(3*(k+i)+1)*(3*(k+i)+2)/(k+i+1)**2
    assert s.cancel(coeff)==0
for hj,shifts in zip(basis,moment_shifts):
    check_moment_identity(*hj,shifts)
base=[0]*5  # rational, H1,theta H1,H2,theta H2
for idx,nu in enumerate(numer):
    # Clear any q-polynomial part. The simple partial fractions are normalized
    # as A/(1-t1*q) and B/(1-t2*q).
    p=s.Poly(s.expand(nu),q)
    dq=s.Poly((1-2*z)*(a-b*q)*(c+d*q),q)
    quotient,rest=s.div(p,dq,domain=s.QQ.frac_field(z))
    for (i,),v in quotient.terms():
        base[0]+=v*initial[idx][i]
    for off,tf,selector in [(1,b/a,a/b),(3,-d/c,-c/d)]:
        other = c+d*selector if off==1 else a-b*selector
        pivot = a if off==1 else c
        weight=s.factor(rest.as_expr().subs(q,selector)/((1-2*z)*pivot*other))
        for i in range(3):
            h,w=moment_shifts[idx][2*i:2*i+2]
            if not (h or w): continue
            base[off]+=weight*h/tf**i
            base[off+1]+=weight*w/tf**i
            for j in range(i):
                Bj=factorial(3*j)//factorial(j)**3
                base[0]-=weight*(h+w*j)*Bj*tf**(j-i)
base=[s.factor(s.cancel(v)) for v in base]
print("Rational components, numerator/denominator degrees:",
      [(s.degree(s.fraction(w)[0],z),s.degree(s.fraction(w)[1],z)) for w in base],flush=True)
class Rat:
    """Univariate rational functions with canonical FLINT polynomial cancellation."""
    def __init__(self,n,d=1):
        if not isinstance(n,fmpq_poly): n=fmpq_poly([n])
        if not isinstance(d,fmpq_poly): d=fmpq_poly([d])
        g=n.gcd(d)
        self.n=n//g; self.d=d//g
        scale=self.d.leading_coefficient()
        self.n=self.n/scale; self.d=self.d/scale
    def __add__(self,v):
        if not isinstance(v,Rat):v=Rat(v)
        return Rat(self.n*v.d+v.n*self.d,self.d*v.d)
    def __mul__(self,v):
        if not isinstance(v,Rat):v=Rat(v)
        return Rat(self.n*v.n,self.d*v.d)
    def theta(self):
        return Rat(fmpq_poly([0,1])*(self.n.derivative()*self.d-self.n*self.d.derivative()),self.d*self.d)
    def zero(self): return not bool(self.n)
def torat(v):
    n,d=s.fraction(s.cancel(v))
    def poly(f):
        return fmpq_poly([fmpq(int(c.p),int(c.q)) for c in s.Poly(f,z,domain=s.QQ).all_coeffs()[::-1]])
    return Rat(poly(n),poly(d))
# t H'' in Euler form: (1-27t) theta^2 H=t (27 theta H+6H).
connection=[]
for t in [b/a,-d/c]:
    l=z*s.diff(t,z)/t
    connection.append(tuple(torat(v) for v in [l,l*6*t/(1-27*t),l*27*t/(1-27*t)]))
jets=[[torat(v) for v in base]]
for _ in range(13):
    row=jets[-1]
    nxt=[v.theta() for v in row]
    for i,(l,u,v) in zip([1,3],connection):
        nxt[i]=nxt[i]+row[i+1]*u
        nxt[i+1]=nxt[i+1]+row[i]*l+row[i+1]*v
    jets.append(nxt)
print("Differentiated all five components through order 13.",flush=True)
source=Path(__file__).with_name('official.lean').read_text()
raw=source.split('def R ')[1].split(':=')[1].split('theorem main')[0]
op=s.Poly(s.sympify(re.sub(r'b (\d+)',r'y**\1',raw).replace('^','**').replace('\n','')),y)
assert op.degree()==9
v=[Rat(0) for _ in base]
for j in range(10):
    pj=s.Poly(op.nth(j).subs(x,x-j),x)
    assert pj.degree()<=13
    for l,jet in enumerate(jets):
        weight=torat(z**(9-j)*pj.nth(l))
        for col in range(5):
            v[col]=v[col]+weight*jet[col]
print("Nonrational components vanish:", [w.zero() for w in v[1:]],flush=True)
assert all(w.zero() for w in v[1:])
r=v[0]
assert r.n % r.d == 0
pol=r.n//r.d
print("Residual polynomial degree:",pol.degree())
print("Residual coefficients, increasing degree:",list(pol))
assert pol.degree()<=9

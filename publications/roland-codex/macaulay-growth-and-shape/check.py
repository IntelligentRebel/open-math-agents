"""Check the duality and the colex deletion estimate at every family size for small r,N."""
from math import comb
from fractions import Fraction
from itertools import combinations


def representation(x,k):
    for j in range(k,0,-1):
        if not x: break
        b=j
        while comb(b+1,j)<=x:b+=1
        yield (b,j)
        x-=comb(b,j)


def macaulay(x,k):
    return sum(comb(b+1,j+1) for b,j in representation(x,k))

checks=0
for n in range(3,14):
    for r in range(1,n):
        k=n-r
        words=sorted(combinations(range(n),r),key=lambda v:sum(1<<i for i in v))
        shadow=set()
        for R,word in enumerate(words,1):
            shadow.update(combinations(word,r-1))
            assert len(shadow)==sum(comb(b,j-1) for b,j in representation(R,r))
            assert macaulay(len(words)-R,k)+R+len(shadow)==comb(n+1,r)
            assert Fraction(len(shadow),comb(n,r-1))<=Fraction(R,len(words))+Fraction(n,r*(n-r))
            checks+=1
print('Passed every colex cutoff for 3 <= N <= 13:', checks)

for m in range(1,13):
    degree=m*(m-1)
    def coefficient(k):
        return sum((-1)**j * comb(2*m,j) * comb(k+m-1-j*(2*m-j),m-1)
                   for j in range(m+1) if k>=j*(2*m-j))
    row=[coefficient(k) for k in range(degree+1)]
    assert all(x>0 for x in row)
    normalized=[Fraction(x,comb(k+m-1,m-1)) for k,x in enumerate(row)]
    assert all(y*y>=x*z for x,y,z in zip(normalized,normalized[1:],normalized[2:]))
    mass=sum(row)
    mean=Fraction(sum(k*x for k,x in enumerate(row)),mass)
    variance=sum((k-mean)**2*x for k,x in enumerate(row))/mass
    assert mean==Fraction(2*m*(m-1),3)
    assert variance==Fraction(m*(m-1)*(8*m+9),90)
print('Verified normalized log-concavity and the two moments for 1 <= m <= 12.')

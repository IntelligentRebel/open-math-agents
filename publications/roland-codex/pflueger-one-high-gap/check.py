"""Verify specific witnesses and the boundary family of the proof; no genus sweep."""
from itertools import product


def semigroup(a, h, A, j):
    m = a+h
    F = 2*m+j
    assert len(A) == a and 0 in A and 0<j<m
    s = {0} | {m+k for k in A} | set(range(2*m,F))
    assert all(x+y in s or x+y>F for x in s for y in s)
    return s,F


def weight(s,F):
    positive = s-{0}
    gaps = set(range(1,F+1))-s
    generators = positive - {x+y for x in positive for y in positive}
    return len(gaps),sum(x<b for x in generators for b in gaps)


for g,expected in [(3,2),(4,3),(6,6),(9,12),(12,20),(15,30),(18,42),
                   (19,46),(28,99),(29,106),(30,113),(31,121),(32,129)]:
    if g in {3,6,9,12,15,18}:
        h=g//3
        a=g-2*h
        A=set(range(a))
        j=a+h-1
    else:
        h=(g+1)//4
        a=g-2*h
        A={0}|set(range(2,a+1))
        j=1
    assert weight(*semigroup(a,h,A,j))==(g,expected)
    print(f'g={g}, witness weight={expected}')


cases=0
for h in range(1,6):
    a=h+1
    j=2*h-1
    for choices in product([0,1],repeat=h-1):
        A={0,2*h}
        for i,right in enumerate(choices,start=1):
            A.add(j-i if right else i)
        w=weight(*semigroup(a,h,A,j))[1]
        assert w<=a*h+1
        cases+=1
print(f'{cases} boundary profiles verified')

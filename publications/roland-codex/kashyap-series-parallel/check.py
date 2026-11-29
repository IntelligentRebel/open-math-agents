"""Exact independent finite examples for the formulas in the accompanying paper. Python 3.9+."""
from fractions import Fraction as F
from itertools import product
from math import comb, prod, factorial


def choose(n, k):
    return comb(n, k) if 0 <= k <= n else 0


def marginal(n, m, b, s):
    return F(choose(b, s) * choose(n-b, m-s), comb(n, m))


def rows(capacities, m):
    return [x for x in product(*(range(min(b, m)+1) for b in capacities)) if sum(x) == m]


def factor(matrix, margin):
    k = len(matrix)
    return F(factorial(margin)) ** (2*k-k*k) * prod(
        F(factorial(margin-v), factorial(v)) for row in matrix for v in row
    )


def direct(matrix, m):
    k = len(matrix)
    n = sum(matrix[0])
    assert all(sum(x) == n for x in (*matrix, *zip(*matrix)))
    coefficient = factor(matrix, n)
    ratio = F(0)
    convolution = F(0)
    feasible = 0
    for a in product(*(rows(row, m) for row in matrix)):
        if not all(sum(col) == m for col in zip(*a)):
            continue
        feasible += 1
        ratio += prod(F(comb(b,s), comb(n-b,m-s)) for b_row,a_row in zip(matrix,a)
                      for b,s in zip(b_row,a_row))
        complement = tuple(tuple(b-s for b,s in zip(b_row,a_row)) for b_row,a_row in zip(matrix,a))
        convolution += factor(a, m) * factor(complement, n-m)
    ratio *= F(comb(n,m)) ** (k*k-2*k)
    assert convolution / coefficient == ratio
    return feasible, ratio


theta = ((0,1,2,3), (1,5,0,0), (2,0,4,0), (3,0,0,3))
n, m, bs = 6, 3, (1,2,3)
p_square = F(0)
event_probability = F(0)
for x in rows(bs, m):
    joint = F(prod(comb(b,a) for b,a in zip(bs,x)), comb(n,m))
    independent = prod(marginal(n,m,b,a) for b,a in zip(bs,x))
    p_square += joint**2 / independent
    event_probability += independent
theta_count, theta_ratio = direct(theta,m)
assert theta_ratio == p_square >= 1/event_probability > 1
print("theta", "assignments",theta_count,"R",theta_ratio,"Cauchy lower bound",1/event_probability)

nested = ((3,2,3,0),(2,2,0,4),(3,0,5,0),(0,4,0,4))
for m in (2,3,4):
    count, r = direct(nested,m)
    assert r > 1
    print("nested","N",8,"M",m,"assignments",count,"R",r)

n,m,b = 7,3,4
fixed = []
for s in range(4):
    val = 0
    for x in rows((2,2),s):
        h = F(prod(comb(2,i) for i in x),comb(4,s))
        val += h*h/prod(marginal(n,m,2,i) for i in x)
    fixed.append(val * marginal(n,m,b,s))
assert fixed == [F(7,20),F(21,20),F(7,5),F(7,10)]
print("fixed-s parallel split", *fixed)

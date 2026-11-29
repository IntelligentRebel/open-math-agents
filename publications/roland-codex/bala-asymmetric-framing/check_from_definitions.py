"""Independent, finite audit computed from the official defining equations alone."""
from math import factorial
from functools import cache
from collections import Counter
import json

C = 15120

@cache
def seed(n):
    return factorial(10*n) // (factorial(n)**3 * factorial(2*n) * factorial(5*n))

def quotient(a, b):
    q, r = divmod(a, b)
    assert r == 0
    return q

def power(f, exponent, degree):
    # Differentiate G=F^t, multiply by F, and compare coefficients in F G'=t F' G.
    out = [1]
    for k in range(1, degree+1):
        num = sum(((exponent+1)*j-k) * f[j] * out[k-j] for j in range(1,k+1) if f[j])
        out.append(quotient(num, k))
    return out[-1]

def defining_series(bound):
    e, f = [1], [1]
    for k in range(1,bound+1):
        e.append(quotient(sum(seed(j)*e[k-j] for j in range(1,k+1)),C*k))
        # Triangular coefficient in x^k of F(x)^(C*k) has slope C*k.
        f.append(0)
        f[k] = quotient(seed(k)-power(f,C*k,k), C*k)
    return e,f

def main():
    base_tests=[(5,1,3),(7,1,2),(11,1,2),(5,5,2),(7,7,1),(13,1,1)]
    e,f = defining_series(max(n*p**r for p,n,r in base_tests))
    counts=Counter()
    for p,n,r in base_tests:
        high=n*p**r
        low=high//p
        for m in (0,1,-1,C,C-p**2,C+p**2,-C,-p,p**2):
            for label, series in [('E',e),('F',f)]:
                delta=power(series,m*high,high)-power(series,m*low,low)
                assert delta % (p**(3*r)) == 0, (p,n,r,m,label)
                counts[label]+=1
    print(json.dumps({'from_official_definitions_through_degree':len(f)-1,'coefficients_after_constant':{'E':e[1:5],'F':f[1:5]},
                      'cases_p_n_r':base_tests,'exponents':'0,1,-1,15120,15120-p²,15120+p²,-15120,-p,p²',
                      'integer_tower_differences_tested':dict(counts),'failures':0},indent=2))

if __name__ == '__main__':
    main()

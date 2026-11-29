"""Integer-polynomial proof of Bala's two finite-threshold predictions, OEIS A080054."""
from sympy import Poly, symbols

u = symbols("u")
def poly(expression):
    return Poly(expression, u, domain="ZZ")
one = poly(1)
zero = poly(0)

def certify(label, m, depth, suffix):
    # On each branch u >= 0. The first omitted odd exponent is 25.
    d = 25
    X = 2*m
    top = bottom = one
    for j in range(1,d,2):
        top *= X**j + one
        bottom *= X**j - one
    word = [one,m-1,2,m-1,1,1,m-1,2,m-1,2,4*m**3+m-1] + suffix
    assert depth == len(word)-1
    a,b,c,e = zero,one,one,zero
    for digit in word:
        if isinstance(digit,int):
            digit=poly(digit)
        assert digit.eval(0)>0 and min(digit.all_coeffs())>=0
        a,b,c,e = b,digit*b+a,e,digit*e+c
    low_num,low_den = b,e
    high_num,high_den = a+b,c+e
    if depth%2:
        low_num,low_den,high_num,high_den = high_num,high_den,low_num,low_den
    lower_gap = top*low_den-bottom*low_num
    upper_gap = bottom*(X**d-3)*high_num-top*X**d*high_den
    for sign,gap in [("lower",lower_gap),("upper",upper_gap)]:
        val=min(gap.all_coeffs())
        assert val>0,(label,sign,gap.degree(),val)
        print(label,sign,"degree",gap.degree(),"minimum coefficient",val)

if __name__=="__main__":
    U=poly(u)
    certify("all",2+U,10,[])
    m=4+2*U
    certify("even",m,15,[1,1,1+U,2,4*m-1])
    m=5+2*U
    certify("odd",m,15,[1,1,1+U,1,16*m-2])

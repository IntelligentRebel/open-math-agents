"""Exact interval/exchange checks. Integer calculations throughout."""
from array import array
from bisect import bisect_left, bisect_right
from fractions import Fraction
from math import isqrt

CUTOFF = 10372
SCALE = 10**12


def sieve(stop):
    flags = bytearray(b'\1') * ((stop+1)//2)
    flags[0] = 0
    for p in range(3, isqrt(stop)+1, 2):
        if flags[p//2]:
            i = p*p//2
            flags[i::p] = bytes((len(flags)-1-i)//p+1)
    primes = array("I", [2])
    primes.extend(2*i+1 for i in range(1, len(flags)) if flags[i])
    return primes


def run():
    P = sieve(120_000_000)
    # log(1+1/t) >= 1/(t+1), -log(1-1/t) <= 1/(t-1).
    # floor and ceil preserve the lower and upper directions.
    weak = array('Q', [0])
    strong = array('Q', [0])
    for q in P:
        weak.append(weak[-1]+SCALE//(q+1))
        strong.append(strong[-1]+(SCALE+q-2)//(q-1))
    # 2*atanh(1/3) = log(2); certify endpoints for the threshold.
    lower = sum(Fraction(2,(2*j+1)*3**(2*j+1)) for j in range(16))
    upper = lower + Fraction(9,4*33*3**33)
    log_lo, log_hi = 693147180559, 693147180560
    assert Fraction(log_lo,SCALE)<lower<upper<Fraction(log_hi,SCALE)
    missed=[]
    for h,p in enumerate(P):
        if p>=CUTOFF:
            break
        # Every support ending at or below L is deficient, even at infinite exponents.
        j = bisect_left(strong,strong[h]+log_lo)-1
        if j<=h or j>=len(P):
            missed.append(p); continue
        L=P[j-1]
        # The squarefree block ending at U is strictly abundant.
        j=bisect_right(weak,weak[h]+log_hi)
        assert h<j<len(P)
        U=P[j-1]
        # If a cube occurs then the first missing prime is <= U.
        success=False
        for idx in range(bisect_right(P, max(p, U//p)),len(P)-2):
            y,z,t=P[idx:idx+3]
            if t>=L or y*y*y>=L*L:
                break
            if (1+Fraction(1,U)) <= (1+Fraction(1,p**3))*(1+Fraction(1,y*y)):
                continue
            gain = (1+Fraction(1,y*(y+1)))*(1+Fraction(1,z*(z+1)))*(1+Fraction(1,t*(t+1)))
            if gain>(1+Fraction(1,L))**2 and y*z*t<L*L:
                success=True
            # Both remaining tests in the y^1 case only worsen as y increases.
            break
        if not success:
            missed.append(p)
    # After the reciprocal-prime cutoff, finite check for three small primes
    # until Dusart Prop. 6.8 takes over for the three successive intervals.
    checks=0
    for p in P:
        if p<10372: continue
        if p>=400000: break
        i=bisect_right(P,109*p//100)
        assert 100*P[i+2] <=114*p
        checks+=1
    print("Mertens intermediate prime count:",bisect_left(P,CUTOFF))
    print("Exchange test unresolved:",missed)
    print("Three-prime interval tests:",checks)

if __name__=="__main__":
    run()

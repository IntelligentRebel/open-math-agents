"""Two certified mass lower bounds for the bi-unitary abundancy distribution.

NumPy is used exclusively for bounded, signed 64-bit integer operations.
"""
from fractions import Fraction
from math import isqrt
import numpy as np

Y = 3000
UNIT = 10_000
MASS = 1 << 49

def primes():
    return [p for p in range(2, Y+1) if all(p % k for k in range(2, isqrt(p)+1))]

def log_units(r):
    # 2*atanh(z) for 1<=r<=2. Return integer lattice bounds on UNIT*log(r).
    z = (r-1)/(r+1)
    if z == 0:
        return 0, 0
    ans = 0
    term = z
    for j in range(14):
        ans += 2*term/(2*j+1)
        term *= z*z
    upper = ans + 2*term/(29*(1-z*z))
    return (ans*UNIT).__floor__(), (upper*UNIT).__ceil__()

def update(row, choices, index):
    other = np.zeros_like(row)
    for interval, num, den in choices:
        shift = interval[index]
        # Maximum product < 3000*2^49 < 2^63.
        part = (row * num) // den
        if shift == 0:
            other += part
            continue
        other[shift:] += part[:-shift]
        other[-1] += part[-shift:].sum()
    return other

def run():
    lower_log2, upper_log2 = log_units(Fraction(2))
    assert (lower_log2,upper_log2)==(6931,6932)
    tail_cutoff = 40  # log units; 0.004 exactly
    lower = np.zeros(upper_log2+1, dtype=np.int64)
    upper = np.zeros_like(lower)
    lower[0]=upper[0]=MASS
    for p in primes():
        choices = []
        power = 1
        for e in range(100):
            denom = p*power
            # Any omitted transition mass is simply absent from each lower bound.
            if denom > MASS:
                break
            total = (denom-1)//(p-1)
            if e and e%2==0:
                total -= p**(e//2)
            bounds=log_units(Fraction(total,power))
            assert 0 <= bounds[0] <= bounds[1] <= upper_log2
            choices.append((bounds,p-1,denom))
            power = denom
        lower = update(lower,choices,0)
        upper = update(upper,choices,1)
    abundant = int(lower[-1])
    safe = int(upper[:lower_log2-tail_cutoff+1].sum())
    # P(tail>0.004) <= exp(e-1-12)<exp(-10)<1/20000.
    # The configuration 2*3=6 has finite-prime abundancy exactly 2.
    # The independent tail is almost surely strictly positive. This cylinder
    # is disjoint from the rounded-down strict abundancy event.
    perfect = Fraction(1,4)*Fraction(2,9)
    for p in primes():
        if p >= 5:
            perfect *= Fraction(p-1,p)
    lo = Fraction(abundant,MASS) + perfect
    hi = 1-Fraction(safe,MASS)+Fraction(1,20000)
    assert Fraction(153008,10**6) < lo <= hi < Fraction(157171,10**6)
    print('mass scale:',MASS,'primes:',len(primes()))
    print('abundant lower mass:',abundant,'safe lower mass:',safe)
    print('exact enclosure:',lo,hi)
    print('outward six decimals:',(lo*10**6).__floor__(),(hi*10**6).__ceil__())
if __name__=='__main__':
    run()

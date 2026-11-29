"""Use the necessary congruence modulo p² first, after canceling W(q)."""
from math import isqrt, prod
import json

primes = [p for p in range(2, 2000)
          if all(p % d != 0 for d in range(2, isqrt(p) + 1))]
pairs = lifted = 0
candidates = []
histogram = {}
for j, p in enumerate(primes):
    H = 1
    for u in range(j-1, -1, -1):
        q = primes[u]
        H *= q
        pairs += 1
        modulus = p*p
        i = -pow(H, -1, modulus) % modulus
        if i >= p:
            continue
        lifted += 1
        x = i*H+1
        e = 3
        while x % (p**e) == 0:
            e += 1
        histogram[e] = histogram.get(e,0)+1
        if i > e:
            continue
        Wq = prod(primes[:u])
        w = x*Wq
        deriv = p**(e-1)*(p+e*q)
        candidates.append(dict(p=p,q=q,i=i,e=e,w=w,derivative=deriv,
                               derivative_residue_7=deriv%7,w_residue_7=w%7))
print(json.dumps(dict(pairs=pairs,passing_mod_p_squared=lifted,
                      exponent_histogram_of_lifts=histogram,candidates=candidates),indent=2))

assert pairs == 45753 and lifted == 66 and histogram == {3:66}
assert [(x['p'], x['q'], x['i'], x['e'], x['w_residue_7'], x['derivative_residue_7']) for x in candidates] == [(229,197,2,3,0,4)]
weight = prod(p for p in primes if p < 1999)
assert weight.bit_length() == 2788 and (201 * 4096**200).bit_length() == 2408

"""Exhaustive four-atom test for a ten-color improvement, reduced by color symmetry."""
from fractions import Fraction as Q
from functools import cache
from itertools import combinations, permutations
import json
from pathlib import Path
import sys

HERE=Path(__file__).resolve().parent
TARGET=Q(23,36)
TYPES=(1,2,4,8,3,5,9,6,10,12)
I=range(4)


def compositions(n,k):
    if k==1:
        yield (n,)
        return
    for i in range(n+1):
        for tail in compositions(n-i,k-1):
            yield (i,)+tail


def permute(t,p):
    return sum(1<<p[j] for j in I if t&(1<<j))


PERM_INDICES=[tuple(TYPES.index(permute(t,p)) for t in TYPES) for p in permutations(I)]


def canonical(counts):
    return min(tuple(counts[i] for i in indices) for indices in PERM_INDICES)


def profiles():
    seen=set()
    for pairtypes in [(3,5,9),(3,5,6)]:
        slots=TYPES[:4]+pairtypes
        for v in compositions(10,7):
            data=dict(zip(slots,v))
            n=tuple(data.get(t,0) for t in TYPES)
            sets=[{t for t,k in zip(TYPES,n) if k and t&(1<<i)} for i in I]
            if any(sum(n[TYPES.index(t)] for t in s)<3 for s in sets):
                continue
            if any(sets[i] <= sets[j] for i in I for j in I if i!=j):
                continue
            seen.add(canonical(n))
    return sorted(seen)


@cache
def covers(types):
    all_covers=[]
    for k in range(1,len(types)+1):
        for s in combinations(range(len(types)),k):
            bits=0
            for i in s:
                bits |= types[i]
            if bits==15 and not any(all(i in s for i in smaller) for smaller in all_covers):
                all_covers.append(s)
    return all_covers


def optimize(counts):
    from scipy.optimize import linprog
    types=tuple(t for t,n in zip(TYPES,counts) if n)
    sizes=[n for n in counts if n]
    cc=covers(types)
    # Four primal rows, then one variable per inclusion-minimal transversal, then objective.
    ineq=[[float(bool(t & (1<<j))) for j in I]+[float(i in s)/n for s in cc]+[-1]
          for i,(t,n) in enumerate(zip(types,sizes))]
    sol=linprog([0]*(4+len(cc))+[1], A_ub=ineq,b_ub=[0]*len(types),
                A_eq=[[1]*4+[0]*(len(cc)+1), [0]*4+[1]*len(cc)+[0]],
                b_eq=[1,1],bounds=(0,None),method='highs')
    if not sol.success: raise RuntimeError(sol.message)
    rr=lambda x:str(Q(float(x)).limit_denominator(10**7))
    return {'counts':list(counts),'row':list(map(rr,sol.x[:4])),
            'col':{str(i):rr(v) for i,v in enumerate(sol.x[4:-1]) if v>1e-12},
            'dual':list(map(lambda z:rr(-z),sol.ineqlin.marginals))}


def check(counts,case):
    if tuple(case['counts'])!=counts: raise ValueError('profile mismatch')
    types=tuple(t for t,n in zip(TYPES,counts) if n)
    sizes=[n for n in counts if n]
    cc=covers(types)
    x=list(map(Q,case['row']));y={int(i):Q(v) for i,v in case['col'].items()};w=list(map(Q,case['dual']))
    if len(x)!=4 or len(w)!=len(types) or any(i<0 or i>=len(cc) for i in y):raise ValueError('invalid certificate size')
    for distribution in [x,list(y.values()),w]:
        if sum(distribution)!=1 or min(distribution)<0:raise ValueError('invalid probability')
    upper=max(sum(x[j] for j in I if t&(1<<j)) +
              sum(v for i,v in y.items() if jtype in cc[i])/size
              for jtype,(t,size) in enumerate(zip(types,sizes)))
    lower=min(sum(w[i] for i,t in enumerate(types) if t&(1<<k)) for k in I) + min(
              sum(w[i]/sizes[i] for i in s) for s in cc)
    if upper!=lower:raise ValueError(f'primal {upper} differs from dual {lower} for {counts}')
    return upper


def main():
    plist=profiles(); fp=HERE/'four_certificates.json'
    if sys.argv[1:]==['--generate']:
        certs=[optimize(p) for p in plist]
        for n,c in zip(plist,certs):check(n,c)
        fp.write_text(json.dumps(certs,separators=(',',':'))+'\n')
    elif sys.argv[1:]==['--count']:
        print(len(plist));return
    elif sys.argv[1:]:
        raise SystemExit('use --generate, --count, or no arguments')
    cs=json.loads(fp.read_text())
    if len(plist)!=len(cs):raise ValueError('missing certificates')
    vals=[check(p,c) for p,c in zip(plist,cs)]
    print('Profiles',len(plist),'minimum',min(vals),'strict improvements',sum(v<TARGET for v in vals),
          'equalities',sum(v==TARGET for v in vals))
    print('Smallest distinct values:',', '.join(map(str,sorted(set(vals))[:8])))
    for p,c,v in zip(plist,cs,vals):
        if v<=TARGET:print('Profile at or below goal:',p,v,'row masses:',c['row'])
    if any(v<TARGET for v in vals):print('Strict improvement witnessed by an exact primal.')


if __name__=='__main__':
    main()

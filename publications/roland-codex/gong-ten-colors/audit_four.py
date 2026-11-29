"""Alternative exhaustive labeled enumeration and full ten-color certificate replay."""
from collections import Counter
from fractions import Fraction as Q
from itertools import combinations,combinations_with_replacement,permutations
from pathlib import Path
import json

TYPES=[(0,),(1,),(2,),(3,),(0,1),(0,2),(0,3),(1,2),(1,3),(2,3)]
ATOMS=range(4)
K=Q(23,36)
HERE=Path(__file__).resolve().parent


def audit():
    certs=json.loads((HERE/'four_certificates.json').read_text())
    certified_labeled=set()
    eq=0; min_slack=None
    for cert in certs:
        counts=tuple(cert['counts'])
        assert counts not in certified_labeled
        for p in permutations(ATOMS):
            new=[0]*len(TYPES)
            for t,n in zip(TYPES,counts):
                new[TYPES.index(tuple(sorted(p[i] for i in t)))]=n
            certified_labeled.add(tuple(new))
        active=[(t,n) for t,n in zip(TYPES,counts) if n]
        multiplicities=[n for _,n in active]
        weights=list(map(Q,cert['dual'])); assert sum(weights)==1 and min(weights)>=0
        colors=[(j,t,w/n) for j,((t,n),w) in enumerate(zip(active,weights)) for _ in range(n)]
        rows=[set(i for i,(_,t,w) in enumerate(colors) if j in t) for j in ATOMS]
        rowcost=[sum(colors[i][2] for i in row) for row in rows]
        trans=[s for size in range(1,11) for s in combinations(range(10),size)
               if all(set(s)&row for row in rows)]
        mincost=min(sum(colors[i][2] for i in s) for s in trans)
        bound=min(rowcost)+mincost
        assert bound>=K
        if bound==K:
            assert rowcost.count(min(rowcost))==3
            slack=max(rowcost)-min(rowcost)
            min_slack=slack if min_slack is None else min(min_slack,slack)
            eq+=1
        # Recover feasible opposite distribution from the rational encoded masses.
        typecovers=sorted({tuple(sorted({colors[i][0] for i in s})) for s in trans},key=lambda s:(len(s),s))
        minimal=[]
        for s in typecovers:
            if not any(set(p)<=set(s) for p in minimal):
                minimal.append(s)
        x=list(map(Q,cert['row']));y={minimal[int(i)]:Q(v) for i,v in cert['col'].items()}
        assert sum(x)==sum(y.values())==1 and min(x)>=0 and min(y.values())>=0
        objective=max(sum(x[j] for j in c)+sum(v for s,v in y.items() if typ in s)/multiplicities[typ]
                      for typ,c,w in colors)
        assert objective==bound

    admissible=set()
    # Every color marked on one or two of four labeled rows is considered.
    for labels in combinations_with_replacement(range(10),10):
        count=Counter(labels)
        edges=[set(TYPES[i]) for i in count if len(TYPES[i])==2]
        if any(not s&t for s,t in combinations(edges,2)):
            continue
        rows=[{i for i,t in enumerate(TYPES) if j in t and i in count} for j in ATOMS]
        if any(sum(count[i] for i in row)<3 for row in rows):
            continue
        if any(rows[i]<=rows[j] for i in ATOMS for j in ATOMS if i!=j):
            continue
        admissible.add(tuple(count[j] for j in range(10)))
    assert certified_labeled==admissible and len(certs)==53 and eq==13
    print('Unrestricted labeled multisets:',92378)
    print('Admissible labeled profiles:',len(admissible))
    print('Unlabeled rational certificates:',len(certs),'closure equalities:',eq)
    print('Minimum positive dual gap on the excluded row among equality profiles:',min_slack)


if __name__=='__main__':
    if not __debug__:
        raise SystemExit('run without -O')
    audit()

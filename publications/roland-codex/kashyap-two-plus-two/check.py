"""Exact finite checks of the margin-four identities. Python 3.9+, standard library."""
from collections import Counter, defaultdict
from fractions import Fraction as F
from itertools import product
from math import comb, prod


class Components:
    def __init__(self, vertices):
        self.parent = {v: v for v in vertices}

    def find(self, v):
        while v != self.parent[v]:
            self.parent[v] = self.parent[self.parent[v]]
            v = self.parent[v]
        return v

    def join(self, u, v):
        self.parent[self.find(u)] = self.find(v)


def direct(matrix):
    k = len(matrix)
    assert all(sum(row) == 4 for row in (*matrix, *zip(*matrix)))
    options = [[a for a in product(*(range(min(b,2)+1) for b in row)) if sum(a) == 2]
               for row in matrix]
    count, raw = 0, F(0)
    for a in product(*options):
        if any(sum(column) != 2 for column in zip(*a)):
            continue
        count += 1
        raw += prod(F(comb(b,s),comb(4-b,2-s)) for row,part in zip(matrix,a)
                    for b,s in zip(row,part))
    return count, raw * F(6)**(k*k-2*k)


def contract(matrix):
    k = len(matrix)
    vertices = range(2*k)
    uf = Components(vertices)
    twos = []
    odds = []
    for i,row in enumerate(matrix):
        for j,b in enumerate(row,k):
            if b == 2:
                twos.append((i,j))
                uf.join(i,j)
            if b % 2 == 1:
                odds.append((i,j))
    contracted = [(uf.find(i),uf.find(j)) for i,j in odds]
    odd_roots = {x for e in contracted for x in e}
    pure_cycles = len({uf.find(i) for i,j in twos} - odd_roots)
    return contracted, pure_cycles


def orientations(edges):
    count = 0
    for signs in product((-1,1),repeat=len(edges)):
        net = Counter()
        for (i,j),s in zip(edges,signs):
            net[i] += s
            net[j] -= s
        count += all(x == 0 for x in net.values())
    return count


def pairings(ends):
    if not ends:
        yield []
        return
    for i in range(1,len(ends)):
        for rest in pairings(ends[1:i] + ends[i+1:]):
            yield [(ends[0],ends[i]), *rest]


def circuit_moment(edges):
    ends = defaultdict(list)
    for i,(u,v) in enumerate(edges):
        ends[u].append(2*i)
        ends[v].append(2*i+1)
    count, moment = 0, 0
    half_edges = range(2*len(edges))
    for system in product(*(tuple(pairings(x)) for x in ends.values())):
        uf = Components(half_edges)
        for i in range(len(edges)):
            uf.join(2*i,2*i+1)
        for local in system:
            for x,y in local:
                uf.join(x,y)
        circuits = len({uf.find(x) for x in half_edges})
        moment += 2**circuits
        count += 1
    return F(moment,count)


examples = {
    "permutation": ((4,0),(0,4)),
    "pure two-cycle component": ((2,2),(2,2)),
    "sharp factor two": ((3,1),(1,3)),
    "loop after contraction": ((1,2,1),(2,2,0),(1,0,3)),
    "full K3,3": ((2,1,1),(1,2,1),(1,1,2)),
    "binary K4,4": ((1,1,1,1),)*4,
}
for name,b in examples.items():
    count, ratio = direct(b)
    edges, cycles = contract(b)
    eps = orientations(edges)
    moment = circuit_moment(edges)
    n = Counter(x for row in b for x in row)
    assert (n[1] - n[3]) % 2 == 0
    w4 = F(3,2)**((n[1]-n[3])//2)
    assert count == 3**cycles * eps
    assert ratio == count/w4 == 3**cycles * moment
    print(f"{name}: feasible={count}, W4={w4}, cycles={cycles}, "
          f"orientations={eps}, loops={sum(u == v for u,v in edges)}, R={ratio}")

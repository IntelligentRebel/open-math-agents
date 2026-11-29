"""Z3 odd-span test on [0,k], including both corner endpoints.

The landmarks have arbitrary order. For each of the thirteen candidate columns,
try all four forward local diagonals and two-step same-row collisions. No ISL
heuristic, chosen templates, or small-k enumeration is imported.
"""
from independent_lower import HEAD, check


def odd_query(r, s):
    cols = ['0','1','(- k 1)','k']
    for center in ['middle','p','q']:
        cols.extend([f'(- {center} 1)',center,f'(+ {center} 1)'])
    commands = [HEAD, '(assert (= k (+ (* 2 middle) 1)))',
                '(assert (and (<= 0 p) (<= p k) (<= 0 q) (<= q k)))']
    for i, x in enumerate(cols):
        for height in [0, 1]:
            for delta, other in [(1, 1-height), (2, height)]:
                z = f'(+ {x} {delta})'
                def separated(mark, mark_row):
                    return (f'(distinct (chord {mark} {mark_row} {x} {height}) '
                            f'(chord {mark} {mark_row} {z} {other}))')
                commands.append(f'(assert (=> (and (<= 0 {x}) (<= {z} k)) '
                                f'(or {separated("p",r)} {separated("q",s)})))')
    commands.append('(check-sat)')
    return '\n'.join(commands)


if __name__ == '__main__':
    for r, s in [(0,0),(0,1),(1,1)]:
        result = check(odd_query(r,s))
        print(r,s,result,flush=True)
        if result != "unsat":
            raise SystemExit(1)

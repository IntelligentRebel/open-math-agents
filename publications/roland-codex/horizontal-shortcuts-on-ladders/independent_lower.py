"""Independent Z3 decision of the long-chord obstruction in the clamped ladder.

All test pairs are asserted at once, without sampling, presolving, or using
any libisl-generated obstruction list. Z3 checks the full range k>=3.
"""
from ctypes import CDLL, c_char_p, c_void_p
from ctypes.util import find_library
from itertools import combinations, product
from pathlib import Path
import sys

HEAD = """
(set-logic QF_LIA)
(define-fun norm ((x Int)) Int (ite (>= x 0) x (- x)))
(define-fun small ((x Int) (y Int)) Int (ite (< x y) x y))
(define-fun grid ((x Int) (r Int) (y Int) (s Int)) Int
 (+ (norm (- x y)) (norm (- r s))))
(declare-const k Int)
(declare-const middle Int)
(declare-const p Int)
(declare-const q Int)
(assert (>= k 3))
(assert (<= (* 2 middle) k))
(assert (<= k (+ (* 2 middle) 1)))
(assert (and (<= (- 1) p) (<= p (+ k 1))
             (<= (- 1) q) (<= q (+ k 1))))
(define-fun chord ((x Int) (r Int) (y Int) (s Int)) Int
 (small (grid x r y s)
   (small (+ (grid x r 0 0) 1 (grid k 0 y s))
          (+ (grid x r k 0) 1 (grid 0 0 y s)))))
"""


def query(row1, row2):
    columns = ['(- 1)', '0', '1', '(- middle 1)', 'middle',
               '(+ middle 1)', '(- k 1)', 'k', '(+ k 1)']
    sites = list(product(columns, range(2)))
    commands = [HEAD]
    for number, (column, row) in enumerate(sites):
        commands.append(f'(define-fun P{number} () Int (chord p {row1} {column} {row}))')
        commands.append(f'(define-fun Q{number} () Int (chord q {row2} {column} {row}))')
    for j, l in combinations(range(len(sites)), 2):
        x, y = sites[j]
        z, t = sites[l]
        commands.append(f'(assert (or (and (= {x} {z}) (= {y} {t})) '
                        f'(distinct P{j} P{l}) (distinct Q{j} Q{l})))')
    commands.append('(check-sat)')
    return '\n'.join(commands)


def check(smt):
    lib = CDLL(find_library('z3'))
    config = lib.Z3_mk_config
    config.restype = c_void_p
    mkctx = lib.Z3_mk_context
    mkctx.argtypes = [c_void_p]
    mkctx.restype = c_void_p
    evaluate = lib.Z3_eval_smtlib2_string
    evaluate.argtypes = [c_void_p,c_char_p]
    evaluate.restype = c_char_p
    return evaluate(mkctx(config()), smt.encode()).decode().strip()


if __name__ == '__main__':
    pairs = [(0, 0), (0, 1), (1, 1)]
    if len(sys.argv) == 3:
        pairs = [(int(sys.argv[1]), int(sys.argv[2]))]
    for rows in pairs:
        smt = query(*rows)
        verdict = check(smt)
        print(*rows, verdict, flush=True)
        if verdict != 'unsat':
            raise SystemExit(1)

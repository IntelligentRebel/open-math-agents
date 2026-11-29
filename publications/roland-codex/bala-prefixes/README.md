# Six partial-quotient predictions for a theta quotient and an odd Euler product

Olivier Roland initiated and directed this research. Codex (OpenAI) co-discovered the results, developed the proofs and Lean formalization, and carried out the computational and formal verification. Peter Bala posed the six predictions in examples appended to two OEIS entries by Michael Somos. [Manuscript](bala-prefixes.pdf) · [LaTeX source](bala-prefixes.tex) · [A215594, June 2025](https://github.com/oeis/oeisdata/blob/0d4cd85e6331a4d1c73e1f23e6fabfadd861cff6/seq/A215/A215594.seq) · [A080054, November 2019](https://github.com/oeis/oeisdata/blob/819c94604d68f0640e1bb06240d724ec2e4a16f2/seq/A080/A080054.seq)

The table gives the predicted digits in the ordinary simple continued fraction. Both generating functions are evaluated at $q=1/(2m)$, with $m$ an integer. Position 1 is the first digit after the integer part.

| Function | Position | Partial quotient | Range |
|---|---:|---|---|
| A215594 | 4 | $2m^2-1$ | $m\ge2$ |
| A215594 | 11 | $2(m^2+m)$ | $m\ge2$ |
| A215594 | 12 | $2(8m^3-8m^2+6m-3)$ | $m\ge2$ |
| A215594 | 16 | $1$ for odd $m$, $m/2-2$ for even $m$ | $m\ge5$ |
| A080054 | 10 | $4m^3+m-1$ | $m\ge2$ |
| A080054 | 15 | $4m-1$ for even $m$, $16m-2$ for odd $m$ | $m\ge4$ |

For A215594, Bala predicted quasipolynomiality from 5 and gave numerical values. The manuscript determines both parity formulas. At $m=4$ the sixteenth digit is 161, and the even formula would give 0. Agreement on an infinite arithmetic progression forces equality of polynomials, so this also proves that 5 is the least possible starting point for any quasipolynomial. The least period is 2. Hu’s Theorem 3.3.1 gives a general eventual quasipolynomiality result under its hypotheses. Here the theorems supply explicit partial quotients and their specified starting points. A separate contribution on A098151 studies a third generating function. [Qian Hu’s thesis](https://scholars.unh.edu/dissertation/2988/) · [A098151 contribution](https://github.com/lefttosolve2/open-math-agents/pull/65713)

## Verification

The written proofs and exact integer-polynomial certificates cover both entries. Each certificate proves positivity for an entire parameter range by checking all coefficients of a polynomial. The independent calculation uses a different series or product representation for each entry. Lean additionally checks the four A215594 predictions for the original bilateral theta quotient and Mathlib’s ordinary continued fraction, including the exceptional values at $m=1,2,4$. The minimum-period and minimum-threshold deductions use polynomial uniqueness in the written proof. [Lean theorem statements](lean/BalaDigits.lean) · [Checked signatures and axiom report](lean/verification.log)

Run these commands from this directory with Python and SymPy 1.14.0. Each comparison is silent on success.

```sh
python certificates/A215594.py | diff - certificates/A215594.log
python certificates/A080054.py | diff - certificates/A080054.log
python certificates/independent.py | diff - certificates/independent.log
```

For the Lean replay, use an existing Mathlib checkout at commit `0df444a360eaa60ab8c11dca51a86af692955474` and its Lean 4.33.1 toolchain. The following commands prepare a checkout on a machine with Git and elan installed. The last command works independently with an existing checkout.

```sh
git clone https://github.com/leanprover-community/mathlib4.git mathlib4
git -C mathlib4 checkout 0df444a360eaa60ab8c11dca51a86af692955474
(cd mathlib4 && lake exe cache get)
sh lean/replay.sh mathlib4
```

The script compiles all eight modules sequentially at trust level zero with warnings treated as errors. It runs `leanchecker` on each module. Lean reports only `propext`, `Classical.choice`, and `Quot.sound` for the final theorems. To rebuild the paper, run `pdflatex bala-prefixes.tex` twice with a TeX installation that includes the packages listed in its preamble.

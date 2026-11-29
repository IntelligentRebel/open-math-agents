# Prime divisors of Hankel determinants of Franel and Apéry numbers

Olivier Roland initiated and directed this research. Codex (OpenAI) contributed to the co-discovery of the proofs and produced the mathematical certificates. The two conjectures were posed by Zhi-Wei Sun on 20 August 2013. [Manuscript (PDF)](sun-hankel.pdf) · [TeX source](sun-hankel.tex) · [Original conjectures 3.10(ii) and 3.11(ii), equations (3.20) and (3.21)](https://arxiv.org/pdf/1308.2900v5)

For a sequence $c$, write $H_m(c)=\det(c_{i+j})_{0\leq i,j\leq m}$. Let $p$ be an odd prime and $m=(p-1)/2$.

| Moments | Result |
| --- | --- |
| Franel numbers $f_n=\sum_{k=0}^n\binom{n}{k}^3$ | $p$ divides $H_m(f)$ when $p\equiv5,13,17\pmod{24}$. |
| Apéry numbers for $\zeta(2)$, $b_n=\sum_{k=0}^n\binom{n}{k}^2\binom{n+k}{k}$ | $p$ divides $H_m(b)$ when $p\equiv11,13,17,19,33,37\pmod{40}$. For $p\equiv11,19\pmod{40}$, $p^2$ divides the determinant. The exponent is sharp in each progression, as shown by $p=11$ and $p=19$. |

The proof interprets each Hankel matrix as a bilinear form on homogeneous polynomials. Symmetries of a truncated generating polynomial force the form to be singular in the stated residue classes. In the two square-divisibility classes they force two independent kernel vectors. Caruso, Fürnsinn, Vargas-Montoya and Zudilin had already identified the two Franel transformations and their signs. The Apéry transformations occur in Morton's work on the level-five Hasse invariant. The manuscript derives their effect on the Hankel matrices. [Franel transformations, Lemma 7 and §3.2](https://arxiv.org/abs/2510.23298v1) · [Apéry transformations, equation (7)](https://arxiv.org/abs/2002.04134v4)

## Reproduce the certificates

From this directory, run both commands with Python 3. The first uses only the standard library. The second requires SymPy and was tested with version 1.14.0.

```sh
python3 check_certificates.py
python3 verify_symmetry.py
```

The first script constructs the moments from the binomial definitions at every eligible prime through 200. It checks the rank bound and computes two exact integer determinants by fraction-free elimination. The sharpness residues are $H_5(b)/11^2\equiv8\pmod{11}$ and $H_9(b)/19^2\equiv7\pmod{19}$. The second script verifies all twelve rational pullback identities and the two singular-fibre evaluations symbolically. The five-page manuscript supplies the proof for all eligible primes. [Finite arithmetic](check_certificates.py) · [Symbolic identities](verify_symmetry.py)

## Replay the Lean lemmas

Use Lean **4.33.1** and Mathlib commit **0df444a360eaa60ab8c11dca51a86af692955474**. With Git and Elan installed, the following commands prepare a separate Mathlib checkout, fetch its compiled dependencies, and replay the supplied source. For a matching existing checkout, run the final command with its directory.

```sh
git clone https://github.com/leanprover-community/mathlib4.git mathlib-sun
git -C mathlib-sun checkout --detach 0df444a360eaa60ab8c11dca51a86af692955474
(cd mathlib-sun && lake exe cache get)
./replay-lean.sh ./mathlib-sun
```

The script compiles the module at trust level zero with warnings as errors, prints the axioms for each of its five theorems, and runs the compiled-module checker. The formal results are the two odd-dimensional determinant criteria, the six denominator-cleared Apéry pullback identities grouped in two theorems, and the Apéry singular-fibre factorization with its scalar evaluation. The proof that the original binomial sequences satisfy the stated congruences for all eligible primes is given in the manuscript. [Lean source](SunAlgebra.lean) · [Replay script](replay-lean.sh) · [Replay output](lean-replay.txt)

## Build the manuscript

Run `latexmk -pdf -halt-on-error sun-hankel.tex` in this directory with a TeX Live installation. The bibliography is included in the TeX source.

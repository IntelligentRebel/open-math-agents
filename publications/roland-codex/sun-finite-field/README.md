# Two finite-field identities for truncated Franel and Apéry series

This Lean supplement to *Prime divisors of Hankel determinants of Franel and Apéry numbers* verifies the finite-field evaluations used in the proof of Sun's Conjectures 3.10(ii) and 3.11(ii). Olivier Roland directed the research. Codex developed the formal certificates. The determinant conclusions are proved in the manuscript. [Manuscript and original certificates](https://github.com/IntelligentRebel/open-math-agents/tree/b6923397e3cbdba4d841b8a844e47d8b1e59a3ab/publications/roland-codex/sun-hankel) · [Sun, original equations (3.20) and (3.21)](https://arxiv.org/abs/1308.2900v5)

Let $p$ be an odd prime and $m=(p-1)/2$. Put $f_n=\sum_{k=0}^n\binom nk^3$ and $b_n=\sum_{k=0}^n\binom nk^2\binom{n+k}{k}$. In the formulas below these integer moments are evaluated in characteristic $p$.

1. In every integral domain of characteristic $p$, $\sum_{n=0}^{p-1} f_n(-1)^n=(-3)^m$. The exact statement is `SunQuadratic.franel_special_value`.
2. In every field of characteristic $p\ne5$, for every solution of $v^2+11v=1$, $\sum_{n=0}^{p-1} b_n v^n=(-(1+v^2)/5)^m$. The exact statement is `SunQuadratic.apery_at_root`. The module also proves a division-free version over integral domains.

Both proofs use $[Y^{p-1}](aY^2+bY+c)^{p-1}=(b^2-4ac)^m$ for arbitrary coefficients in an integral domain of characteristic $p$, including $a=0$. Translation preserves the middle coefficient through degree $2p-2$. Completing the square then reduces the formula to a binomial coefficient. Applying it over a polynomial ring makes the two successive coefficient extractions possible. A second module identifies their diagonal coefficients with the defining binomial sums. The Franel evaluation also belongs to the earlier literature on truncated Franel polynomials. [Quadratic coefficient and fibre extractions](CentralQuadratic.lean) · [Truncated binomial sums](TruncatedMoments.lean) · [Caruso et al., Lemma 7 and §3.2](https://arxiv.org/abs/2510.23298v1)

## Replay

Use Lean 4.33.1, its Lake and leanchecker, and a built Mathlib checkout at commit `0df444a360eaa60ab8c11dca51a86af692955474`. The script uses the unchanged algebraic factorization from the original supplement. In a checkout containing both supplementary directories, run the command below, substituting the path to Mathlib.

```sh
sh replay.sh /path/to/mathlib4
```

For a standalone download, supply the published dependency as the second argument. The script verifies its SHA-256 checksum. [Pinned SunAlgebra.lean](https://raw.githubusercontent.com/IntelligentRebel/open-math-agents/b6923397e3cbdba4d841b8a844e47d8b1e59a3ab/publications/roland-codex/sun-hankel/SunAlgebra.lean)

```sh
sh replay.sh /path/to/mathlib4 /path/to/SunAlgebra.lean
```

The replay builds from source at trust level zero with warnings promoted to errors, checks each compiled module with leanchecker, and prints the axioms of the endpoint theorems. Their footprints are `propext`, `Classical.choice` and `Quot.sound`. [Verified output](replay.txt)

# Prime exponents in the least abundant integer with restricted prime factors

Olivier Roland initiated and directed the research. Codex, an AI system by OpenAI, contributed as co-discoverer and developed the proofs, computations and partial Lean formalizations.

[Read the manuscript](abundant-minima.pdf) · [LaTeX source](abundant-minima.tex)

For a prime $p$, the least strictly abundant integer with every prime factor at least $p$ is cubefree exactly when $p\ne3$. At $p=3$ it equals 945. This proves Jianing Song’s conjecture recorded at [OEIS A047802](https://oeis.org/A047802/internal).

Given a prime $p$ and a real $c\ge2$, let $M(p,c)$ be the smallest integer $m$ with least prime divisor $p$ and divisor sum at least $cm$. It is squarefree exactly at $(p,c)=(2,2)$, when it equals 6. The manuscript also classifies cubefreeness for the weak threshold $c=2$. [Erdős’s original question, p. 599](https://doi.org/10.4153/CMB-1974-108-5)

## Reproduce the finite calculations

On a 64-bit Linux system, use Python 3 with SymPy (tested with 1.14.0), a C++17 compiler named `g++`, and the GMP and GMP C++ development libraries. From the directory containing this README, run

```sh
./replay-calculations.sh
```

The script uses a temporary folder and checks all five results against the files in `expected/`. The two sieve implementations each generate the primes through 120,000,000. Run Python with its default assertion checks enabled.

| Program | What it checks |
| --- | --- |
| `exchange.py` | The integer inequalities for 1,272 starts below 10,372, with 19 residual starts, and the 32,588 three-prime intervals below 400,000. |
| `check_middle.cpp` | An independent finite sieve and GMP implementation. It finds the same 19 residual starts and certifies the other 1,253. |
| `finite.py` | The cubefree competitor and rational upper bounds at all 19 residual starts. The only smaller abundant integer containing a cube is 945. |
| `independent_partitions.py` | A second residual computation by enumeration of ordered partitions of the extra prime exponents. |
| `squarefree.py` | All eligible residual squarefree prefixes, with prime endpoints 3 and 5 for the start 2. They give 6 and 30. The integer 24 has greater abundancy than 30. |

## Replay the Lean certificates

Use Lean 4.36.0 (commit `611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9`), with `lean`, `leanchecker` and `lake` on the executable path, and Mathlib at commit `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`. If compiling from a fresh Mathlib checkout, obtain the imported modules there first.

```sh
lake exe cache get Mathlib.NumberTheory.ArithmeticFunction.Misc Mathlib.Basic.Real.Basic Mathlib.Tactic.Linarith Mathlib.Tactic.Ring Mathlib.Data.Nat.Prime.Defs
```

From the directory containing this README, run

```sh
./lean/replay.sh /path/to/mathlib4
```

The script checks the revision, recompiles the six modules with warnings fatal and trust level zero, and replays each compiled module with the standalone Lean checker. The printed axiom dependencies are contained in `propext`, `Classical.choice` and `Quot.sound`.

- `FiniteResidual` checks the finite certificate inequalities. `PrimeCorrespondence` identifies the full prime table with Mathlib’s primality predicate.
- `OddException` verifies the divisor sum of 945 and the finite assertion that every smaller positive odd integer is deficient or perfect.
- `SquarefreeBounds` checks the residual prime-product bounds. `SquarefreeMeaning` interprets the odd residual inequalities using the actual divisor sum.
- `SquarefreeSwap` proves the one-prime exchange, preservation of the least prime, and admissibility at weak real thresholds. It computes the divisor sums needed for the even exceptions.

The two complete proofs combine the manuscript’s exchange and analytic arguments with the exact finite computations. End-to-end Lean verification of either classification remains open.

## Build the paper

With pdfLaTeX, the Latin Modern fonts and standard AMS, geometry, booktabs and hyperref packages installed, run

```sh
pdflatex -halt-on-error abundant-minima.tex
pdflatex -halt-on-error abundant-minima.tex
```

## Historical scope

Erdős posed the eventual problem in 1971. Van Lint’s 1973 solution gives its eventual conclusion, and Erdős’s 1974 article asks the exact question about 6. Iannucci gave the prime-product bounds, an algorithm and finite values for the strict minimum. His introduction identifies the contribution of Whalen and Miller for the start 5. The authors did not obtain that 1990 article directly. A separate public Lean development covers the start 5. Historical priority for the two all-input classifications remains open. [1971 problem](https://books.google.com/books?id=KnPDv4fW3jwC&pg=PA597) · [1973 solution](https://books.google.com/books?id=IbLC1pzt8dMC&pg=PA144) · [Iannucci](https://doi.org/10.36045/bbms/1113318127) · [Earlier start-5 formalization](https://github.com/rjwalters/lean-genius/pull/32981)

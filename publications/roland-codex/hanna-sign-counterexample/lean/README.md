# Lean companion to the A354124 sign counterexample

This companion proves that Hanna's defining identity has exactly one solution in rational formal power series. It proves in Lean that the 527 integers from the paper's certificate define a polynomial with positive coefficient at degree 526. One finite identity remains to connect that particular polynomial to the solution in Lean. The paper's independent integer checkers establish that identity outside Lean. [Paper and numerical certificate](https://github.com/IntelligentRebel/open-math-agents/tree/ce2f94a9cb7c5c7d4336acd82b723b5536d0c682/publications/roland-codex/hanna-sign-counterexample)

## Verified statements

* `Hanna.row_diagonal` proves that, for two series with identical coefficients below degree t, the change in the degree-(t+1) coefficient of the finite defining sum equals the negative change of the coefficient of degree t. This is the recursion that constructs the unique infinite solution.
* `Hanna.solution_isGF` constructs the series and proves that it satisfies the exact upstream predicate. `Hanna.isGF_unique` identifies any other solution with it.
* `Hanna.Certificate.last_coefficient` identifies the coefficient at 526 with the integer in the certificate and `Hanna.Certificate.last_positive` proves its strict positivity. The importing script checks the SHA-256 of the original 527 lines and renders an integer literal for each line.
* `Hanna.Certificate.residual_suffices` has the single hypothesis that `X^528` divides the difference between the defining sum for this polynomial (indices 0 through 527) and 1. Its conclusion is the negation of the exact upstream statement, using block 75 and position 1. This finite divisibility hypothesis is the remaining kernel-verification step.

Every audited theorem has dependency axioms `propext`, `Classical.choice`, and `Quot.sound`. The imported project statement contains its registered proof placeholder. The companion references its type only. The axiom audit verifies independence from that placeholder.

## Reproduction

Use Lean 4.33.1 and a Mathlib checkout at commit `0df444a360eaa60ab8c11dca51a86af692955474` with its compiled cache. Use the paper's UTF-8 coefficients.txt and the unmodified upstream statement. The script verifies their hashes and uses a fresh temporary build directory for every run. [Mathlib](https://github.com/leanprover-community/mathlib4/tree/0df444a360eaa60ab8c11dca51a86af692955474) · [Official statement](https://raw.githubusercontent.com/lefttosolve2/open-math-agents/9495105cd9d1da1f8d0a137522d1eb9446253341/statements/oeis-a354124.lean)

```sh
python3 replay.py \
  --mathlib /path/to/mathlib4 \
  --lean-bin /path/to/lean-4.33.1/bin \
  --statement /path/to/statements/oeis-a354124.lean \
  --coefficients /path/to/coefficients.txt
```

The script builds the two companion modules with warnings as errors and trust level zero, then runs leanchecker on both. It builds the official statement with its expected placeholder warning. It does not require a network connection. Paul D. Hanna proposed the sign conjecture and Sudharsan Rajendiran registered its project statement. This supplement accompanies the proof by Olivier Roland and Codex (OpenAI).

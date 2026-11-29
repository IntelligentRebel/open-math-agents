# A381161 · signed coefficient transfer in Lean 4

The proof establishes step H2 for the two formal series in the original conjecture. For every signed integer m different from 15120 and every positive N, the coefficient of degree N in F to the power mN, multiplied by m−15120, equals m times the coefficient of degree N in E to the power (m−15120)N. The proof works with the F supplied by the problem, using its defining coefficient equations. H1 and H3 remain open in this formalization. The paper covers the whole conjecture.

## Authorship and prior work

Olivier Roland initiated and directed the research. Codex developed the signed Lean specialization and uniqueness argument. The change-of-variable formula is classical. Lines 9–108 of the Lean file reproduce six declarations from the A386667 proof by Squee451 with Claude and Codex. That source credits Codex with writing the Lean text. The file is distributed under the upstream project's Apache 2.0 license. [Original source, lines 30–129](https://github.com/lefttosolve2/open-math-agents/blob/bdc7d1a30f45964bccb02c5c932a363a160f7c91/proofs/oeis-a386667.lean#L30) · [Upstream PR](https://github.com/lefttosolve2/open-math-agents/pull/52091) · [Report for A381161](https://github.com/lefttosolve2/open-math-agents/issues/84675).

## Reproduction

Use Lean 4.33.1 and a built Mathlib checkout at revision 0df444a360eaa60ab8c11dca51a86af692955474. Run these commands in this directory with MATHLIB_DIR set to the absolute path of the checkout. The script checks the dependency hashes, type, axioms and proof object. The official statement contains a placeholder. The final H2 term has only the three standard axioms. The checker output was obtained locally with R1 from the fork.

```sh
curl -fL https://raw.githubusercontent.com/lefttosolve2/open-math-agents/200877201dd95df5a269bd00a0733b6779a6a4d4/statements/oeis-a381161.lean -o statement.lean
curl -fL https://raw.githubusercontent.com/IntelligentRebel/open-math-agents/c1b0b3ff91d930e80d275679b9715bb8117f6524/reductions/oeis-a381161.R1.lean -o reduction.lean
STATEMENT_SOURCE="$PWD/statement.lean" REDUCTION_SOURCE="$PWD/reduction.lean" MATHLIB_DIR="${MATHLIB_DIR:?Set MATHLIB_DIR to the built checkout}" sh replay.sh
```

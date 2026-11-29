# Lean certificate for Shannon’s permutation conjecture

The theorem `ShannonPermutation.bijOn` proves that Shannon’s A369303 is a bijection from the positive integers to the positive integers. It has exactly the first conjunct of Left to Solve’s formal statement. The original paper and the separate check of the finite fixed-point list accompany [the project report](https://github.com/lefttosolve2/open-math-agents/issues/91639).

The proof counts intervals of numbers omitting a given decimal word, bounds the terms of the sequence, and shows that every positive integer must eventually appear. The kernel reports the axioms `propext`, `Classical.choice` and `Quot.sound`. An independent replay type-checks the result against the first projection of the original proposition after expressing it as a definition.

Run `MATHLIB_DIR=/path/to/mathlib4 sh replay.sh` with a built Mathlib checkout at commit `0df444a360eaa60ab8c11dca51a86af692955474` and Lean 4.33.1 on PATH. The script fetches the pinned statement, checks both source hashes, and runs the Lean kernel checker. The source of the permutation proof has SHA-256 `06275918fbb6b2e6502c704564d0f1b30a24f2ae8ac0bab0b5c2be2be671186a`.

Scott R. Shannon proposed the sequence and permutation conjecture. Olivier Roland initiated and directed this work. Codex (OpenAI) contributed to co-discovery, the proof, formalization and verification. The use of disjoint digit pairs builds on the estimate credited to Schmelzer and Baillie in the manuscript.

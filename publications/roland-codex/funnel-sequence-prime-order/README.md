# Prime order and a density bound for the Funnel sequence

The paper proves that each prime occurs, in increasing order, in the greedy sequence of David James Sycamore and Michael De Vlieger. Every integer whose largest prime factor is at least its square root occurs. The lower natural density of the range is at least log 2. Whether the sequence is a permutation remains open. This is an independently checked written proof.

[Read the paper](funnel.pdf) · [LaTeX source](funnel.tex) · [Project statement](https://github.com/lefttosolve2/open-math-agents/pull/69135).

Sycamore recorded the prime-order observation in OEIS edit 2 on 28 April 2024. De Vlieger supplied the numerical notes in May. The range proof uses the least-unused-multiple rule, and the density estimate uses the classical prime reciprocal sum. Lagarias, Rains and Sloane established a prime-order result for the distinct EKG sequence. An independent TrureTuring note explored the Funnel rule computationally. [OEIS edit history](https://oeis.org/history?seq=A372368&start=20) · [De Vlieger's notes](https://oeis.org/A372368/a372368.txt) · [EKG paper](https://arxiv.org/abs/math/0204011) · [TrureTuring code and notes](https://github.com/the-omega-institute/trureturing/blob/b34f50bd/Library/Words/oeis2026triage0910.md).

Olivier Roland initiated and directed the work. Codex (OpenAI), an AI system, contributed to co-discovery and proof. The published proof concerns the range of the sequence and the order of its prime terms. The density refers to the fraction of integers up to x that occur somewhere in the infinite sequence.

The prime order, coverage theorem and lower natural density bound in the paper are now fully checked in Lean. The certificate also bounds the first index at which each prime occurs. It uses Lean 4.33.1 and Mathlib at 0df444a360eaa60ab8c11dca51a86af692955474 with its compiled cache. [Certificate and instructions](lean/DENSITY.md).

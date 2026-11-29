# A coefficient inequality for the Bethe permanent on series-parallel supports

For every integral split 0 < M < N, the coefficient inequality proposed by Navin Kashyap holds for nonnegative integer matrices of constant margin N whose bipartite support graph has no K₄ minor. Equality in this class occurs exactly for N times a permutation matrix. The result also gives Huang, Kashyap and Vontobel’s Conjecture 28 on submultiplicativity for all nonnegative matrices in that support class. The unrestricted support question remains open. [Kashyap’s original question](https://mathoverflow.net/questions/198423) · [Huang–Kashyap–Vontobel](https://arxiv.org/abs/2306.02280)

The proof constructs a coupling of the local hypergeometric laws and applies the log-sum inequality. A parallel refinement increases its entropy bound by the total correlation of the new group counts. A series-parallel decomposition with adjacent terminals makes every series step an odd subdivision.

The source question records the degree-two row case. The single-step split was proved by Huang–Kashyap–Vontobel. For binary matrices of arbitrary support, the inequality follows from the orientation theorem of Csikvári and Schweitzer. [Csikvári–Schweitzer, Theorem 1.4](https://arxiv.org/abs/2006.16847)

Olivier Roland initiated and directed the project. Codex (OpenAI) contributed the mathematical co-discovery, proofs, computational checks and independent review passes.

## Files and reproduction

- [Paper](kashyap-series-parallel.pdf) and [LaTeX source](kashyap-series-parallel.tex). Build with two runs of `pdflatex -halt-on-error kashyap-series-parallel.tex`.
- [Exact checker](check.py). Run `python3 check.py` with Python 3.9 or later. It evaluates the original rational sum and the polynomial coefficient convolution independently for explicit examples. For the four-by-four matrix in the paper at N = 8, M = 3, it finds 25 feasible assignments and a normalized ratio of 421792/84375.

The general theorem has a written proof. The finite checks concern specific examples. This release contains no Lean formalization.

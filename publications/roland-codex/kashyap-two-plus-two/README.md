# The two-plus-two coefficient inequality for the Bethe permanent

For every nonnegative integer matrix of arbitrary size with all margins equal to four, the normalized coefficient in Kashyap’s question at the split 2 + 2 is at least one. It equals one at four times a permutation matrix. All other coefficients have a normalized ratio of at least two, and this constant is sharp. Contracting the paths formed by cells equal to two expresses the exact ratio as a classical circuit-partition average.

Consequently the degree-two Bethe permanent is at least the degree-four Bethe permanent for every nonnegative square matrix, with equality precisely when its bipartite support has at most one perfect matching. This gives one unrestricted-support split of Conjecture 28. Other degree splits remain open in general. [Kashyap’s question](https://mathoverflow.net/q/198423) · [Huang, Kashyap and Vontobel](https://arxiv.org/abs/2306.02280)

Olivier Roland initiated and directed the project. Codex (OpenAI) contributed the mathematical co-discovery, proofs, computational checks and independent review passes. The paper credits the circuit-partition identity of Lieb–Wu and Las Vergnas and the classical lower bound for Eulerian orientations.

- [Paper](bethe-two-plus-two.pdf) and [LaTeX source](bethe-two-plus-two.tex). To build, run `pdflatex -halt-on-error bethe-two-plus-two.tex` twice.
- [Exact checker](check.py). Run `python3 check.py` with Python 3.9 or later. It independently counts admissible matrices, evaluates the original binomial sum, enumerates Eulerian orientations and traces all circuit pairings on six explicit examples. The examples include a loop after contraction, a pure cycle, a sharp instance and a matrix of full three-by-three support.

The theorem has a general written proof. The executable checks apply to the listed examples. This release contains no Lean formalization.

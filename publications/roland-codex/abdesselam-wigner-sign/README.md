# An explicit sign region for Abdesselam’s family of Wigner 6j symbols

[Manuscript](wigner-wedge.pdf) · [LaTeX source](wigner-wedge.tex) · [Integer checks](check.py)

For integers m ≥ k ≥ 2, the Wigner 6j symbol with top row (k,k,k) and bottom row (m/2,m/2,m/2) has sign (−1)^k whenever (3k−2)m(m+2) ≤ 4k²(k+1). The paper derives this finite-parameter condition from the exact Schulten–Gordon single-edge recurrence and a standard backward comparison. It quantifies the difference from the positive-volume threshold for the tetrahedron with edge lengths j+1/2. Abdesselam’s conjecture for arbitrary k and m remains open. [Author’s question](https://mathoverflow.net/q/304251) · [Published Conjecture 3](https://arxiv.org/abs/1903.11147)

Run `python3 check.py` to compare the sign with the exact integer Racah sum at every point of the proved region in rows 2 through 150, and to reproduce the worked comparisons at (33,38), (65,75) and (944,1090). The theorem for all rows is proved on paper. To rebuild the PDF, run `pdflatex -halt-on-error wigner-wedge.tex` twice.

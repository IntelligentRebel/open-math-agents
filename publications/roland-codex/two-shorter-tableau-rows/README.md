# The exact box-ball stabilization time in Robinson–Schensted shape (n−4,2,2)

Olivier Roland and Codex (OpenAI), 30 November 2026.

For every n ≥ 6, the maximum steady-state time of a permutation of this shape is n−4. The theorem lists all n−4 recording tableaux attaining it. The proof uses the recording-tableau invariance and carrier description of Cofie, Fugikawa, Gunawan, Stewart and Zeng. After one move the four remaining balls have only two possible relative orders. The transition table accounts for arbitrary gaps, including zeros.

Read `steady-state.pdf` or build the self-contained source by running `pdflatex steady-state.tex` twice. Run `python3 check14.py` with Python 3.8 or later to check the supplementary example at n=14. The script uses the standard library, the ordinary ball-by-ball moves and the permanent steady-state test of Cofie et al., Proposition 2.5. It checks all 1,365 recording tableaux, the formula for the remaining time after one move, and the identities of the ten extremal tableaux.

[Original conjecture](https://arxiv.org/abs/2112.03780) · [Recording-tableau invariance and earlier shape bound](https://arxiv.org/abs/2209.09277) · [Recent work on good tableaux](https://egunawan.github.io/GHOSS25motzkin.pdf).

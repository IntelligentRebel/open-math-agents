# Dimension-free recurrence for uniform lattice-box shifts

The manuscript gives negative answers to both Saúl RM's finite-box question and the measure-preserving question in Remark 3. Its estimates apply to all dimensions and all integer radii M ≥ 1. The probabilistic input is the published reverse hypercontractive inequality of Mossel, Oleszkiewicz and Sen. [MathOverflow question](https://mathoverflow.net/q/491105) · [Mossel–Oleszkiewicz–Sen, Lemma 8.3 and Corollary 8.2](https://arxiv.org/abs/1108.1210)

Read `box-recurrence.pdf`. To rebuild the PDF, use pdfLaTeX with the Latin Modern fonts installed. To check the explicit coupling numerically, use Python 3 with its standard library.

```sh
pdflatex -halt-on-error box-recurrence.tex
pdflatex -halt-on-error box-recurrence.tex
python3 check.py
```

The script uses integer masses to test both marginals, symmetry, the exact distribution of the displacement and the pointwise lower bound on the joint law for 22 interval radii including 1000. The manuscript proves these properties for every radius.

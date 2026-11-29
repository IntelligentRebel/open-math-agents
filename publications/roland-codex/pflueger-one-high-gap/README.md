# The maximum effective weight with one gap at or above twice the multiplicity

[Read the paper](one-high-gap.pdf) · [LaTeX source](one-high-gap.tex)

For every genus $g\ge3$, the largest effective weight among numerical semigroups with exactly one gap at or above twice their multiplicity is $1+\lfloor g^2/8\rfloor$, plus one in genera $6,9,12,15,18$. Lemma 2 gives the exact maximum at fixed genus and multiplicity. The proof is elementary and includes constructions for every case.

The paper verifies Pflueger’s upper bound for this depth-three family. The unrestricted maximum proposed in OEIS A130519 remains open. References include Pflueger’s conjecture and results for Castelnuovo semigroups, Zhao’s depth-three parametrization, and the UC Irvine group’s public working notes and presentations on effective weights. The proof has been independently reviewed within the research team. An end-to-end Lean verification remains open. [Pflueger](https://doi.org/10.2140/ant.2018.12.1923) · [Zhao](https://doi.org/10.1007/s00233-009-9190-9) · [UC Irvine research notes](https://github.com/blackgauss/2024-Numerical-Semigroups-Megadoc/tree/455c392d51e634a41261280eab071c5f1d7714ce)

Olivier Roland initiated and directed the research. Codex, an AI system by OpenAI, contributed as co-discoverer and developed the proof and independent verification.

## Reproduction

With Python 3, run the optional witness checker from this directory.

```sh
python3 check.py
```

It constructs semigroups at the exceptional genera and selected transition cases, computes their minimal generators by direct decomposition, and checks 31 profiles from the boundary case in Lemma 2. The proof in the paper establishes the result for every genus in scope.

To build the PDF, use pdfLaTeX with AMS, Latin Modern, microtype, geometry and hyperref.

```sh
pdflatex -halt-on-error one-high-gap.tex
pdflatex -halt-on-error one-high-gap.tex
```

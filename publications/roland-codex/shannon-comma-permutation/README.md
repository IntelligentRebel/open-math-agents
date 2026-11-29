# Shannon’s comma-transform sequence is a permutation

Every positive integer occurs exactly once in Scott R. Shannon’s sequence A369303. In fact, all 90 possible comma transforms of adjacent terms recur. The proof shows that almost all values in a block of indices with a given leading digit remain in that same block. Enough terms in each such block end in zero to force every one-digit query. [Shannon’s conjecture](https://oeis.org/A369303)

Shannon had already tabulated the eleven fixed points up to 7052. The checker reproduces them directly from the sequence rule. Infinitely many fixed points remain conjectural. [Shannon’s table](https://oeis.org/A369303/b369303.txt)

The digit-avoidance estimate uses Schmelzer and Baillie’s count on disjoint pairs of decimal digits. [Oxford preprint, §2, p. 2](https://ora.ox.ac.uk/objects/uuid:c0d82eaf-1c4b-499d-a799-da4b39ac2713/files/m68c498d232d826ffa099aa1a18f50339) · [Published article](https://doi.org/10.1080/00029890.2008.11920559)

Olivier Roland initiated and directed the project. Codex (OpenAI) contributed the mathematical co-discovery, proofs, computational checks and independent review passes.

- [Paper](comma-permutation.pdf) and [LaTeX source](comma-permutation.tex). Run `pdflatex -halt-on-error comma-permutation.tex` twice to rebuild.
- [Standalone checker](check.py). Run `python3 check.py` with Python 3.9 or later. To compare all 10,000 recomputed terms with Shannon’s b-file, download the linked table and run `python3 check.py b369303.txt`.

The permutation theorem has a written proof, including a finite counting argument with explicit constants. This package contains no Lean formalization.

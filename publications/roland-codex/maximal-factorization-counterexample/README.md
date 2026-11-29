# Two maximal factorizations of PSU(4,3) with no cross factorization

The finite simple group PSU(4,3), of order 3,265,920, answers cryptomaniac's question negatively. Maximal subgroups of indices 540 and 112 factorize the group, as do maximal subgroups of indices 280 and 162. None of the four mixed pairs factorizes it. The paper proves both positive products using unitary geometry and subgroup orders, and excludes all mixed products using the published maximal-subgroup lists. [Paper](two-factorizations.pdf) · [LaTeX source](two-factorizations.tex) · [Original question](https://mathoverflow.net/questions/509580)

## Reproduce the six group products

From this directory run the following commands. Python 3.10 or later needs only its standard library. The permutation test was run with native GAP 4.14.0.

```sh
python3 fetch_data.py
python3 marks.py
gap -q -A -b -T --quitonbreak orbits.g
```

The first command fetches eight published ATLAS permutations and the pinned GAP table of marks credited to Thomas Merkwitz, RWTH Aachen, from their original repositories, verifies the nine SHA-256 hashes and retains them in `atlas-data/`. The following commands work offline. The Python check reconstructs mark rows, verifies subgroup order and maximality, and compares the six orbit decompositions with `U43-six-products.json`. Its records give the two chosen subgroup class numbers followed by tuples of stabilizer class, multiplicity, stabilizer order and orbit size. GAP uses the standard generators on four permutation sets, takes the second derived subgroup, verifies the primitivity of the four chosen actions and directly calculates each pair's orbits. Its expected output is in `gap-expected.txt`. [ATLAS permutation data](https://brauer.maths.qmul.ac.uk/Atlas/clas/U43/U43.html) · [GAP table of marks](https://github.com/gap-packages/tomlib/blob/b47e974088d0a351fe0c15f37af0aa3ee4af5751/data/tmunit.tom)

Rebuild the PDF with two passes of `pdflatex -halt-on-error two-factorizations.tex`. The individual factorizations and classical subgroup data are credited in the paper. Olivier Roland initiated and directed the research. Codex (OpenAI) contributed to the mathematical co-discovery, proof and verification.

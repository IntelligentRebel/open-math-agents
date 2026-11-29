# The first correction for derangements that separate circular neighbors

Liam Courtright's sequence counts permutations of the labeled vertices of a cycle that have no fixed vertex and send no edge to another edge in either orientation. The manuscript proves that the logarithm of the count divided by \(n!\) equals \(-3-5/n+O(n^{-2})\), as conjectured through first order. The higher coefficients and the all-orders expansion remain open in this work. [A393831](https://oeis.org/A393831) · [Registered statement](https://github.com/lefttosolve2/open-math-agents/pull/80497)

In the classical circular dinner-table problem the logarithmic correction is \(-4/n\). Requiring a derangement introduces the additional \(-1/n\). The proof computes the chance of avoiding fixed points after prescribing a collection of neighboring pairs, then controls the resulting inclusion–exclusion sum uniformly through logarithmically many forced edges. [Circular predecessor A089222](https://oeis.org/A089222) · [Tauraso, 2006](https://math.colgate.edu/~integers/g11/g11.pdf)

The PDF contains the complete proof through the stated order. Compile the TeX source twice with the following command.

~~~sh
pdflatex -halt-on-error circle-derangements.tex
~~~

The optional finite check uses Python's standard library. Run it with the following command.

~~~sh
python3 check.py
~~~

For \(5\le n\le8\) it enumerates every permutation, checks counts of edge intersections and the derangement completion formula for one specified edge, and recovers the four original sequence values. The unbounded result follows from the written proof.

# A prime-power congruence for multiset words with adjacent differences at most one

The paper proves that, for every alphabet size $d\ge2$, every prime $p\ge5$ and every $s\ge1$, the number of words with $p^s$ copies of each letter and successive absolute differences at most one is congruent to 2 modulo $p^3$. For $s=1$ this proves the $m=r=1$ case of Peter Bala's conjecture on OEIS A331562 for every row. The conjecture for arbitrary $m,r$ asks for divisibility by $p^{3r}$.

- [Read the paper](prime-multiplicity.pdf) or [inspect its LaTeX source](prime-multiplicity.tex).
- [Run the supplementary checks](verify.py) and [compare the recorded output](verification.txt).
- The paper cites the original [OEIS entry](https://oeis.org/A331562), its related [three-letter](https://oeis.org/A103882) and [four-letter](https://oeis.org/A177316) sequences, and the earlier [rational-diagonal reduction](https://github.com/rbajaj5/a183068-supercongruence/pull/117).

## Reproduce

Run from this directory using Python 3.10 or later with NumPy installed.

```sh
python verify.py > reproduced.txt
diff -u verification.txt reproduced.txt
pdflatex -halt-on-error prime-multiplicity.tex
pdflatex -halt-on-error prime-multiplicity.tex
```

The first checks enumerate small words independently. The second group checks matrix identities, the endpoint vectors, and all harmonic expressions at seven prime powers. The third group verifies the full modulus $p^{3r}$ for nine fixed triples $(p,m,r)$ at every alphabet size. The integer transfer in the paper gives a monic recurrence by Cayley–Hamilton. For two multiplicities $k,j$, the difference of the two counts is a linear functional on a block-diagonal system of dimension at most $3(k+j)$. Thus testing $3(k+j)$ consecutive widths from $d=2$ proves each of these fixed-triple congruences for every $d\ge2$. Widths 0 and 1 have count 1 for both multiplicities. The uniform theorem in the paper is proved symbolically. A complete Lean formalization is outside this package.

Olivier Roland directed the research. Codex (OpenAI) contributed as AI co-discoverer and developed the proof and computational verification.

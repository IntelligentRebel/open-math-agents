# Arithmetic criteria for relative cyclicity in finite subgroup intervals

[Manuscript](palcoux-index.pdf) · [LaTeX source](palcoux-index.tex) · [C++20 verifier](verify.cpp) · [Expected output](verification.txt)

Sébastien Palcoux asked whether distinct orders throughout a finite subgroup interval [H,G] ensure that H and one additional element generate G. The note proves three partial results. [Original question](https://mathoverflow.net/q/206188)

- For even index N satisfying 2σ(N) ≤ 5N, distinct orders among the maximal proper members already suffice. This includes N = m p^e whenever m is even perfect, p ≥ 5 is prime and coprime to m, and e ≥ 1.
- If the assertion with distinct orders throughout the interval holds at every index dividing m, it holds at every index m p^e with p > m prime and e ≥ 1.
- The assertion holds for all indices N ≤ 720 and finite groups of arbitrary order. A complete enumeration of divisor subsets rules out all candidate coset covers through index 719. At 720 all 18 subsets that pass the initial sieve fail a stronger union bound.

The first two proofs are independent of the finite computation. The unrestricted question remains open here. The package contains a mathematical proof and an integer computation. It has no end-to-end Lean verification.

Run the exact finite check with a C++20 compiler and rebuild the manuscript with pdfLaTeX.

```sh
c++ -O2 -Wall -Wextra -pedantic -Werror -std=c++20 verify.cpp -o verify
./verify > observed.txt
diff -u verification.txt observed.txt
pdflatex -halt-on-error palcoux-index.tex
pdflatex -halt-on-error palcoux-index.tex
```

The output lists each surviving subset at index 720 and its bound after adding the two sets with relative sizes 144 and 240 first. The counts include empty and singleton subsets.

Olivier Roland initiated and directed the research. Codex (OpenAI) contributed as AI co-discoverer and developed the proofs and computational verification.

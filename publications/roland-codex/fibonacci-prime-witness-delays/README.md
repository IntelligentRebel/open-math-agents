# Long initial blocks of composite Fibonacci differences

The paper proves that the first N differences are all composite on an explicit arithmetic progression of offsets. Its least positive offset satisfies log m = ϑ(N) + O(1). The existence of a prime at some subsequent index for every admissible offset remains open. [Original question](https://math.stackexchange.com/q/4632595) · [MathOverflow discussion](https://mathoverflow.net/q/441001) · [MSE formal statement](https://github.com/lefttosolve2/open-math-agents/pull/12760/files) · [MO formal statement](https://github.com/lefttosolve2/open-math-agents/pull/11767/files)

Read `fibonacci-delays.pdf`. To rebuild from source, run the following commands in this directory with pdfLaTeX and the Latin Modern fonts installed.

```sh
pdflatex -halt-on-error fibonacci-delays.tex
pdflatex -halt-on-error fibonacci-delays.tex
python3 check.py
```

The Python 3.8+ script uses the standard library. It checks the finite certificate modulo 293 both by ordinary iteration and by fast doubling. It also checks the factorization at 63 odd indices and tests all modular divisibility certificates for sample lengths 7, 10, 25, 100 and 512. The proof for arbitrary lengths is in the paper.

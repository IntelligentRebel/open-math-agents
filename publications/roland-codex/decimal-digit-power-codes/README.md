# When decimal digit powers preserve irrationality

Replace each digit by its ordinary decimal representation after taking the same power. We prove the rationality implication of [mathlove’s question](https://mathoverflow.net/q/151131) for a density-one subset of the even exponents, uniformly for every digit string. We also prove [Hagen von Eitzen’s direct suffix conjecture](https://math.stackexchange.com/a/1940692) for every exponent at least three. The all-even-exponents question remains open.

The English paper contains the written proofs. Compile with two runs of pdflatex on decimal-codes.tex. Run python3 check.py to replay the finite cases of the direct suffix theorem.

The [Lean 4 certificate](lean/DecimalSuffix.lean) verifies the complete direct suffix theorem of von Eitzen for every exponent at least three. Two cold kernel checks replayed this file, including leanchecker. The density result is proved in the paper. [Lean replay instructions](lean/README.md).

# Entropy concavity for two families of overlapping Bernoulli sums

The manuscript proves strict concavity in the common success probability for two families of positive weighted Bernoulli sums. Theorem 1 treats a binomial count plus an independent Bernoulli variable multiplied by an integer w satisfying the stated separation bound. Theorem 2 allows exactly one pair of coincident block counts after equal weights are grouped. The general conjecture of Neunhäuserer remains open.

The PDF contains the complete analytic arguments. The accompanying exact checker uses SymPy to verify the merger Hessian and induction identity, computes the four small-order margins with rational arithmetic, checks the binomial coefficient factorization on three supports, and certifies the 100-unit-weight example and the uniform curvature constant. The checker can run offline with Python 3 and SymPy installed.

```sh
python3 check.py
pdflatex -halt-on-error entropy.tex
pdflatex -halt-on-error entropy.tex
```

Olivier Roland initiated and directed the research. Codex, an AI system by OpenAI, contributed as co-discoverer and developed the proofs and their computational checks. The manuscript credits Neunhäuserer, Amir, Shmalo, Tang and Ding, the mxym/math manuscript, and the TrureTuring discussion for earlier results and examples.

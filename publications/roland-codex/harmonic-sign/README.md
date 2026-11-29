# The sign of generalized harmonic Hankel determinants

Let $H_k^{(s)}=\sum_{j=1}^k j^{-s}$ and $H_0^{(s)}=0$. For every real $s>0$ and every integer $n\ge1$, the matrix $(H_{i+j}^{(s)})_{0\le i,j\le n}$ has exactly one positive and $n$ negative eigenvalues. This gives the sign $(-1)^n$ predicted by Zhi-Wei Sun on 17 August 2013 for positive integer orders. A first-difference change of basis reduces the question to strict positivity of a polynomial Gram matrix on $(0,1)$. The manuscript also gives a Schur-product proof for integer orders. [Manuscript](harmonic-sign.pdf) · [TeX](harmonic-sign.tex) · [Original v5, Conjecture 3.9(i)](https://arxiv.org/pdf/1308.2900v5)

Olivier Roland initiated and directed the research. Codex (OpenAI) contributed to the co-discovery of the proofs and produced the exact arithmetic checks. The ordinary harmonic case $s=1$ has a stronger determinant evaluation by Johann Cigler. In the original MathOverflow discussion Fedor Petrov gave the integral idea in that case. The all-order argument uses classical facts about moments, conditional negative definiteness and inertia. [Cigler](https://arxiv.org/abs/1703.00763) · [MathOverflow discussion](https://mathoverflow.net/q/262177) · [Gnedin and Pitman](https://arxiv.org/abs/math/0602091) · [Al-Saafin and Garloff](https://doi.org/10.1515/spma-2020-0009)

Sun's personal homepage links a version-5 manuscript under *My Conjectures on Determinants*. Version 10 of the preprint retains the sign prediction as Conjecture 4.7(i), equation (4.6). Versions 11–14 omit the harmonic determinant family. The modular assertion printed separately in version 5 was already attributed by Sun to Christian Krattenthaler in version 6. [Author's copy](http://maths.nju.edu.cn/~zwsun/ConjDet.pdf) · [Version 6](https://arxiv.org/pdf/1308.2900v6) · [Version 10](https://arxiv.org/pdf/1308.2900v10) · [Version 11](https://arxiv.org/pdf/1308.2900v11)

## Reproduction

Run the following commands from this directory with Python 3.8 or newer and TeX Live.

    python3 check_sign.py
    latexmk -pdf -halt-on-error harmonic-sign.tex

The Python check uses rational arithmetic for all 64 integer pairs $1\le n,s\le8$, checks the block identities, and compares every ordinary-order determinant to Cigler's formula. The two proofs in the manuscript establish the general results. [Verification script](check_sign.py)

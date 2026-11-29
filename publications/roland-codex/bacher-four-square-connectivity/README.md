# Connecting four-square representations of primes by a shared coordinate

For every prime p congruent to 7 modulo 8, any ordered positive four-square representation of p can be reached from any other by steps that retain one coordinate value. Its position may change. This proves the connectedness asked by Roland Bacher. Olivier Roland initiated and directed the research. Codex (OpenAI) contributed to co-discovery, proof and computational verification. [Original question](https://mathoverflow.net/q/26916) · [Paper](connected-squares.pdf) · [LaTeX source](connected-squares.tex)

The proof uses an existing projective action of quaternion generators. It shows how to realize each step by integral quaternions whose coordinate supports intersect, and proves transitivity using Dickson's classification. [Metacommutation on the projective line](https://arxiv.org/abs/1503.06259) · [Dickson's classification, Theorem 3.13](https://msp.org/ant/2015/9-10/ant-v9-n10-p.pdf)

Run `python3 check.py` to verify the correction step on all 48 invertible quaternion residues modulo 3. It checks divisibility, equality of norms, and equality of the signed coordinate for canonical lifts of the residue classes. The paper proves those identities for all relevant integer representatives. Build the PDF with two runs of `pdflatex -halt-on-error connected-squares.tex`.

# Macaulay growth and log-concavity in Teitler's Hilbert-function question

Zach Teitler asked whether the coefficients of a family of quotient polynomials form the Hilbert functions of standard graded algebras. Timothy Chow restated the question after David Wang proved coefficient positivity. [Chow’s question](https://mathoverflow.net/q/514575) · [Wang’s proof](https://mathoverflow.net/a/317384) · [WhatsUp’s original polynomial](https://mathoverflow.net/q/296465)

The paper proves Macaulay growth from degree $k$ to $k+1$ in two ranges. For sufficiently large $m$, the first covers every $1\le k\le m^2/\log m$ with natural logarithm. The estimates suffice for $m\ge e^{40}$. For every fixed $\varepsilon>0$, the second covers every $k\ge(2/3+\varepsilon)m^2$ once $m$ is sufficiently large. The paper gives a finite upper bound for the mode at each $m$, and proves the early transitions with $k+1<4m-4$ for every positive $m$. The full question extends to degree $m^2-m$, and the intervening degrees remain open.

The coefficients divided by the free Hilbert function are log-concave at every degree. Ordinary log-concavity also follows from earlier work of Olshanski and Okounkov on discrete splines and weight multiplicities. [Olshanski](https://doi.org/10.4213/sm9905e) · [Okounkov](https://doi.org/10.1006/aima.1997.1622)

Compile `macaulay-range.tex` twice with `pdflatex`, or open the accompanying PDF. Run `python3 check.py` using the Python standard library for 16,354 exact finite comparisons of the shadow identity and deletion estimate, plus checks of normalized log-concavity and the moment formulas for $1\le m\le12$. The manuscript gives the proofs for unbounded $m$.

Olivier Roland initiated and directed the research. Codex (OpenAI) contributed to discovery, proof and computational verification.

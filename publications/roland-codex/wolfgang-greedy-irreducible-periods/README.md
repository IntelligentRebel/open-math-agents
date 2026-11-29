# Prescribed periods for greedy irreducible polynomial extensions

For every integer $k\ge2$, infinitely many disjoint trajectories append a two at each degree divisible by $k$ and a one at every other new degree. The paper gives these trajectories by perturbing periodic coefficient prefixes with a multiple of the cyclotomic polynomial $\Phi_{k+1}$. For each sufficiently large perturbation parameter, every sufficiently long prefix is a valid starting seed. The starting-degree threshold may depend on both parameters.

Wolfgang posed the question about families in each class in 2013. The conjecture that every seed has eventually periodic greedy extensions remains open. The proof uses the large-gap theorem of Sawin, Shusterman and Stoll and identifies all the cyclotomic factors in this particular construction. [MathOverflow question](https://mathoverflow.net/q/149560) · [Large-gap theorem](https://doi.org/10.4064/aa180526-12-6)

[Paper (PDF)](greedy-periods.pdf) · [LaTeX source](greedy-periods.tex) · [Finite checks](check.py)

Run `python3 check.py` with SymPy to check 105 polynomial identities for degrees in seven sample periods, including the factorization of the rejected coefficient whenever the new degree is a multiple of the period. It also performs 35 exact rational factorizations. The unrestricted result follows from the proof in the paper. To rebuild the PDF, run `pdflatex -halt-on-error greedy-periods.tex` twice.

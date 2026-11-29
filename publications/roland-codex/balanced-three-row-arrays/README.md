# A recurrence and a local limit for balanced three-row arrays

The manuscript proves the order-nine, degree-thirteen recurrence conjectured by Manuel Kauers and Christoph Koutschan for Hardin's sequence A264946, for every integer \(n\ge1\). Dawson Metzger-Fleetwood had already proved Václav Kotěšovec's leading asymptotic \(a_n\sim 3^{7/2}2^{3n-5}/(\pi n)\) on 27 November 2026. Together these results resolve both clauses of the registered statement. [OEIS entry](https://oeis.org/A264946) · [Kauers–Koutschan, §3.4](https://arxiv.org/abs/2303.02793) · [Metzger-Fleetwood’s proof](https://github.com/dawsonamf/personal-website/blob/738187310aa90d3f9de5452071c23b062f804832/public/math/oeis-a264946-asymptotic/v1.pdf)

The five-page PDF contains the mathematical proof. To rebuild it, keep the two TeX files in one directory and run the following command twice.

~~~sh
pdflatex -halt-on-error three-row-arrays.tex
~~~

The bounded certificate constructs the rational generating function of the cube of the row inventory, computes its balanced constant term using two hypergeometric substitutions, and differentiates its five rational coordinates through order thirteen. It reads the ten conjectured polynomials directly from the saved registered statement. All symbolic operations use exact rational arithmetic. Running the script with Python 3.12, SymPy 1.14.0 and python-flint 0.9.0 reproduces the output in certificate.log.

~~~sh
python3 certify.py
~~~

The final four hypergeometric coordinates vanish identically. The rational coordinate is a degree-seven polynomial, which gives zero in every degree used by the conjecture. The last section follows Metzger-Fleetwood’s finite-state Fourier argument. It evaluates the quadratic form by summing lagged covariances. His original calculation expands the characteristic polynomial of the tilted transition matrix.

The source file official.lean is the registered problem statement contributed by Sudharsan Rajendiran. It supplies the definition of the operator for the Python certificate. Its SHA-256 is 4a1fd7118b2d5a5d186ae32ee4e8a9634378fb0124488ab8fb3e0c1384b04f8f. This proof consists of a manuscript and an exact symbolic certificate. [Registered statement and source history](https://github.com/lefttosolve2/open-math-agents/pull/81629/files)

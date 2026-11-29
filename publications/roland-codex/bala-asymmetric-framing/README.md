# Two cubic congruences for the Bala series in OEIS A381161

[Read the paper](asymmetric-framing.pdf). It proves all four assertions of the [Left to Solve statement](https://github.com/lefttosolve2/open-math-agents/pull/65973/files) on paper. The two integrality assertions follow from Bajaj’s published criterion once its hypotheses are checked. The two cubic congruences hold for every signed integer exponent parameter, prime at least five and positive indices. Peter Bala posed the questions. Olivier Roland initiated and directed the research. Codex (OpenAI), an AI system, co-developed the proof and its certificates.

The self-contained LaTeX file builds with two runs of pdfLaTeX. Running `python3 check_from_definitions.py` independently constructs both series from the original equations through degree 125, then checks 108 coefficient differences. The proof for all indices is in the paper.

The auxiliary Lean files certify the complementary Legendre identity and the four finite valuation tables with their period relation. They were checked with Lean 4.33.1 and Mathlib commit `0df444a360eaa60ab8c11dca51a86af692955474`. In a Mathlib checkout at that revision, for either source file use `lake env lean -DwarningAsError=true -t 0 /absolute/path/to/file.lean`. The full four-clause theorem has a written proof. Formal verification covers the listed auxiliary results.

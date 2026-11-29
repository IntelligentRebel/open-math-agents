# The metric dimension of a ladder with one horizontal chord

Olivier Roland and Codex (OpenAI), 30 November 2026.

For a chord joining two vertices of the same row at column distance k ≥ 2, the metric dimension is two when k = 2 or when k is even and a chord endpoint is a corner. It is three in all other cases. The result holds at every ladder width and position. This proves the horizontal-chord, two-row subfamily of Conjecture 1 of Mashkaria, Ódor and Thiran. Their conjecture includes other rectangles and cross-row chords. The landmark constructions apply the earlier cycle result of Cáceres et al., Lemma 8.2. The lower bounds consider all landmark rows and all tail lengths.

* **Paper.** Read `horizontal-chords.pdf`. Run `pdflatex horizontal-chords.tex` twice to build from the self-contained source.
* **Interior even-span computation.** Run `python3 check_even.py` on a system with Python 3 and the libisl shared library. For k = 4, 6 and 8 it prints the respective maximum signature counts 13, 17 and 21. For k = 2h ≥ 10 it checks the four unbounded integer-set inclusions in the paper and prints four empty-complement confirmations. The lists of collisions are explicit.
* **Independent arithmetic check.** Run `python3 independent_lower.py` with the Z3 shared library installed. The code asks whether arbitrary landmarks distinguish the eighteen site expressions of the paper. Its three unordered landmark-row cases must all print `unsat`. It covers all interior spans k ≥ 3, allowing coincident expressions at small k. Run `python3 independent_odd.py` for the optional odd-span check of the core with both endpoints at corners. The paper also gives an elementary proof for every odd span. Both scripts use Python's standard library to call Z3. On Debian or Ubuntu the runtime libraries are available as libisl23 and libz3-4.
* **Fixed eight-vertex core.** Run `python3 core.py` to print the signature counts of the four-column core directly. In Lean, `FiniteWindow.lean` proves that every ordered pair of landmarks fails and that three explicitly given landmarks resolve the core, using exactly the upstream augmented distance. This module certifies the case k = 3 with no tails. The uniform classification additionally uses the paper arguments and the two exact arithmetic solvers.

## Lean replay

Use Lean 4.33.1 with a built Mathlib checkout at commit `0df444a360eaa60ab8c11dca51a86af692955474`. Download the upstream statement and set the following paths.

```sh
curl -fL https://raw.githubusercontent.com/lefttosolve2/open-math-agents/1ddb4d347a1032ca11e84c7f7c2ba785c71e8d84/statements/arxiv-2010.11023.lean -o /tmp/ladder-official.lean
MATHLIB_DIR=/absolute/path/to/mathlib4 \
LEAN_BIN=/absolute/path/to/lean-4.33.1/bin \
STATEMENT=/tmp/ladder-official.lean sh replay.sh
```

The replay checks the source SHA-256, builds in a fresh directory, compiles the companion with fatal warnings and runs `leanchecker`. The upstream's conjecture itself is an open declaration; its compilation produces the upstream placeholder warning. The two companion theorems use only definitions of that module. Their printed axioms are `propext`, `Classical.choice` and `Quot.sound`.

[Original conjecture](https://doi.org/10.1016/j.dam.2022.02.014) · [Original finite tests](https://doi.org/10.5281/zenodo.3999323) · [Cycle landmark lemma](https://doi.org/10.1137/050641867) · [Mathlib pin](https://github.com/leanprover-community/mathlib4/commit/0df444a360eaa60ab8c11dca51a86af692955474).

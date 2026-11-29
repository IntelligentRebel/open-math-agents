# Interior even horizontal chords of ladders

This standalone Lean companion proves that every resolving set contains at least three vertices when a ladder has one extra horizontal edge between noncorner vertices at even column distance at least ten. The theorem works for every ladder width, either row, either endpoint order and any lengths of the two tails.

The official vertex type is `Fin n × Fin 2`, with the column first. The declaration `EvenChord.resolving_set_lower` in `EvenOfficial.lean` accepts two such vertices `e,f`, a witness `h ≥ 5` that `xGap e f = 2*h`, equal row indices, and the two official noncorner hypotheses. For every finite vertex set satisfying the official `Resolves e f S`, it proves `3 ≤ S.card`.

`EvenWindow.lean` translates the left chord endpoint to column zero and uses the two neighbor columns beyond the endpoints. It proves the single-landmark equalities for explicitly listed pairs of distinct vertices and exhausts the four choices of landmark rows. Each integer coverage and distance equality is checked by Lean. The affine domains were selected from the accompanying Presburger computation in the research dossier. Reproduction requires neither that computation nor an external solver.

`EvenOfficial.lean` clamps a landmark in either tail to the nearest window column, with the same additive offset for distances to all window vertices. It lifts each collision back to the finite ladder, checks the three-route formula against `augmentedDistance`, reflects rows, exchanges endpoints and rules out every resolving set of cardinality at most two.

The resulting certificate covers the interior even lower bound from span ten upward. The exact metric dimension also requires upper bounds. Shorter spans, corner chords, odd spans, other grids and other edge directions are outside this companion's theorem. The archived upstream conjecture has a placeholder. The four audited declarations use its definitions and have only `propext`, `Classical.choice` and `Quot.sound` among their axioms.

## Reproduction

Use Lean 4.33.1 and a compiled checkout of Mathlib at `0df444a360eaa60ab8c11dca51a86af692955474`. Download the official statement at commit `1ddb4d347a1032ca11e84c7f7c2ba785c71e8d84`, path `statements/arxiv-2010.11023.lean`. Its SHA-256 is `7b7234fe172000b1cdb108e467ac3f2d9b7d3e7b445310fd342835c5b2282223`.

```sh
MATHLIB_DIR=/absolute/path/to/mathlib4 \
LEAN_BIN=/absolute/path/to/lean-4.33.1/bin \
STATEMENT=/absolute/path/to/arxiv-2010.11023.lean sh replay.sh
```

The script checks those pins and builds in a fresh directory. Warnings are errors for both new modules. It checks that all four axiom lines match the expected list, then passes both compiled modules to `leanchecker`. The open upstream declaration emits its own expected warning. The archived package is independent of the earlier finite-window companion.

[Official source at the verified pin](https://github.com/lefttosolve2/open-math-agents/blob/1ddb4d347a1032ca11e84c7f7c2ba785c71e8d84/statements/arxiv-2010.11023.lean)

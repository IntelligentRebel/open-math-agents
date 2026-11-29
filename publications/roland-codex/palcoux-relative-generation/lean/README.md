# Lean certificate for the even-index criterion

This standalone Lean file proves Theorem 2 of *Arithmetic criteria for relative cyclicity in finite subgroup intervals*, by Olivier Roland and Codex (OpenAI). It treats an infinite family of indices in Sébastien Palcoux’s question. [Manuscript](https://github.com/IntelligentRebel/open-math-agents/tree/412557bfe05ef32bb66d00725e7d8a4037749d4b/publications/roland-codex/palcoux-relative-generation) · [Original question](https://mathoverflow.net/q/206188)

Let G be any finite group, H a subgroup, and N = [G:H]. Assume that N is even, that twice the sum of the positive divisors of N is at most 5N, and that the maximal proper subgroups of G containing H have pairwise distinct orders. The theorem gives an element x of G such that H and x generate G.

The declaration is `Palcoux.relative_generator_even_index`. The instance `[Finite G]` expresses finiteness. The index is `H.index`, and `H.index.divisors` is the finite set of positive divisors of that index. The uniqueness hypothesis ranges over pairs of subgroups K and L satisfying `IsCoatom K`, `IsCoatom L`, `H ≤ K`, and `H ≤ L`. These are exactly the maximal proper members of the interval [H,G]. The conclusion `H ⊔ Subgroup.zpowers x = ⊤` says that H and x generate the ambient group. The cardinality hypothesis imposes no restriction on other intermediate subgroups, and H may be nonnormal.

## Replay

Use Lean 4.33.1 and Mathlib commit `0df444a360eaa60ab8c11dca51a86af692955474`. With a prepared checkout and its dependencies available, run

```sh
MATHLIB_DIR=/path/to/mathlib4 sh replay.sh
```

To prepare a fresh checkout with Git and Elan, run

```sh
git clone https://github.com/leanprover-community/mathlib4.git mathlib4
git -C mathlib4 checkout 0df444a360eaa60ab8c11dca51a86af692955474
(cd mathlib4 && lake exe cache get)
MATHLIB_DIR="$PWD/mathlib4" sh replay.sh
```

The script compiles the included Lean source in a temporary directory, with trust level zero and warnings treated as errors, then runs `leanchecker` on the compiled module. The axiom report for the main declaration lists `propext`, `Classical.choice`, and `Quot.sound`. See [the recorded replay](replay.txt). The finite enumeration through index 720 and the separate prime-power lifting theorem belong to the manuscript.

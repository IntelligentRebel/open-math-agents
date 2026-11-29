# Lean certificate for lifting relative generation to a large prime power

This certificate proves Theorem 4 of *Arithmetic criteria for relative cyclicity in finite subgroup intervals*, by Olivier Roland and Codex (OpenAI). It also proves the unconditional prime-power corollary. [Manuscript](https://github.com/IntelligentRebel/open-math-agents/tree/412557bfe05ef32bb66d00725e7d8a4037749d4b/publications/roland-codex/palcoux-relative-generation) · [Palcoux’s question](https://mathoverflow.net/q/206188)

Write P(n) for the following assertion. Given any finite group G and subgroup H of index n, if all the intermediate subgroups in [H,G] have pairwise distinct orders, then some element g generates G together with H.

- `Palcoux.AtIndex` formalizes P(n). The two subgroups K and L range over all subgroups containing H. Their orders are `Nat.card K` and `Nat.card L`. The conclusion `H ⊔ Subgroup.zpowers g = ⊤` expresses relative generation.
- `Palcoux.large_prime_lift` proves that if P(d) holds for every divisor of m and p is a prime greater than m, then P(m p^e) holds for every natural exponent e. For m ≥ 1 every divisor is positive. At e = 0 the conclusion is the given case P(m).
- `Palcoux.prime_power_index` establishes P(p^e) for every prime p and every e ≥ 0. It takes m = 1 and proves its sole base case P(1) using H = G. In particular, the result includes p = 2.

The declaration is universe-polymorphic and applies to all finite groups, including nonabelian groups and nonnormal H. The proof partitions maximal overgroups by the exponent of p in their relative orders and counts how much of a coset each can occupy. It bounds the number of possible prime-to-p factors at each exponent by m, which suffices because m < p. The full problem at arbitrary index and the exhaustive calculation through 720 are outside the scope of this certificate.

## Replay

The [Lean source](PalcouxLargePrime.lean) imports Mathlib. It can be compiled on its own or imported alongside the even-index certificate. The recorded versions are Lean 4.33.1 and Mathlib commit `0df444a360eaa60ab8c11dca51a86af692955474`. From this directory, run

```sh
MATHLIB_DIR=/path/to/mathlib4 sh replay.sh
```

To prepare Mathlib using Git and Elan, run

```sh
git clone https://github.com/leanprover-community/mathlib4.git mathlib4
git -C mathlib4 checkout 0df444a360eaa60ab8c11dca51a86af692955474
(cd mathlib4 && lake exe cache get)
MATHLIB_DIR="$PWD/mathlib4" sh replay.sh
```

The script compiles at trust level zero with warnings treated as errors, prints the dependency axioms of both declarations, and runs `leanchecker` on the resulting module. Both reports list only `propext`, `Classical.choice`, and `Quot.sound`. [Recorded output](replay.txt)

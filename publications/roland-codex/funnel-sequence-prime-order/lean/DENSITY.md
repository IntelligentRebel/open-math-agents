# Lower natural density of the actual Funnel range

For every N, let R(N) count the positive integers x≤N such that a(j)=x for some j≥1. In Lean 4.33.1 the theorem `Funnel.lower_density_range` gives

    Real.log 2 ≤ Filter.liminf (fun N : ℕ ↦ (R(N) : ℝ)/N) Filter.atTop.

The theorem states the finite set, the index restriction, and the original function `OMA.S_oeis_a372368.a` directly in its type. Division at N=0 has no effect on the limit inferior. The assertion does not require convergence of these proportions and leaves the full permutation conjecture open. [Final theorem](FunnelDensity.lean) · [official problem](https://github.com/lefttosolve2/open-math-agents/pull/69135).

**Finite count.** For each prime p in (⌊√N⌋,N], the values pk with 1≤k≤⌊N/p⌋ occur by the triangular coverage theorem since k<p. They have greatest prime factor p, so values obtained from distinct p are disjoint. Lean proves the finite inequality

    ∑_{⌊√N⌋<p≤N, p prime} ⌊N/p⌋ ≤ R(N).

For N>0 it implies R(N)/N≥∑1/p−π(N)/N over the same primes. Mathlib’s Chebyshev bound proves π(N)/N→0. [Counting and limit comparison](DensityCount.lean) · [triangular theorem](TriangularRange.lean).

**Analytic input.** The reciprocal-prime sum is the difference of two Mertens sums, at N and √N. In the quantitative second theorem, the same constant occurs at both endpoints and the two errors approach zero. The difference of the leading terms is log 2. The required E₂p error estimate and exact summatory identity use the Lean 4.33.1-compatible PrimeNumberTheoremAnd source, with LeanArchitect as its blueprint dependency. The analytic source replay records its single deprecated-lemma rename. [Mertens source](https://github.com/AlexKontorovich/PrimeNumberTheoremAnd/blob/55270df807213fc3584523d09e0311d7dc073ff5/PrimeNumberTheoremAnd/IEANTN/Mertens.lean) · [window proof](../density-lean/MertensDifference.lean) · [unconditional specialization](../density-lean/MertensWindow.lean).

**Verification.** Use Mathlib `0df444a360eaa60ab8c11dca51a86af692955474` with its cache installed and Lean 4.33.1 on PATH. From this folder run `sha256sum -c DENSITY-SHA256SUMS` and `sh replay-density.sh`. Set `MATHLIB_DIR` and `STATEMENT_SOURCE` when using a different directory layout. The default replay builds the bundled, source-pinned Mertens and blueprint modules in a fresh directory without network access. It then reconstructs all Funnel modules from the byte-exact original definitions, checks compilation with warnings as errors and runs `leanchecker FunnelDensity`. It omits the unproved official parent declaration. The same theorem was separately compiled and kernel-checked against the intact official module. Its axiom audit contains exactly `propext`, `Classical.choice`, and `Quot.sound`. [Replay](replay-density.sh) · [source hashes](DENSITY-SHA256SUMS) · [quantitative Mertens sources and licenses](../density-lean/README.md).

To reproduce, follow [the download and toolchain instructions](README.md). With the official file saved as statement.lean in this directory and MATHLIB_DIR set, run:

```sh
STATEMENT_SOURCE="$PWD/statement.lean" sh replay-density.sh
```

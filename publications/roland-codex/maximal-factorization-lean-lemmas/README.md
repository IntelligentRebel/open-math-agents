# Lean companion to the maximal factorization counterexample

The [paper and the executable witness](https://github.com/IntelligentRebel/open-math-agents/tree/9343b8f5ef228d2bb259735aa3eee578ed90b974/publications/roland-codex/maximal-factorization-counterexample) disprove the conjecture using four maximal subgroups of PSU(4,3). The concrete permutation data are checked by the programs accompanying that paper.

These Lean modules prove three general steps of that argument. FactorizationTransfer.lean derives the required six product conclusions from the indices and three intersection orders. PrimitiveDegree.lean proves divisibility facts about normal subgroups in primitive actions. PerfectFourActions.lean proves that a finite perfect group of order dividing 72 is trivial and that a perfect group of order 3,265,920 with four faithful primitive actions of the four specified degrees is simple.

The remaining formal task is to construct and certify the actual permutation group, its actions and the required subgroup/orbit data in Lean, then assemble an unconditional disproof of the official statement. For replay, use Lean 4.33.1 with Mathlib at the commit given in replay.sh and standard compiled Mathlib dependencies. Set LEAN_BIN to that toolchain's bin directory and MATHLIB_DIR to the Mathlib checkout. Run sh replay.sh.

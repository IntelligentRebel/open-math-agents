# A202454 · Formal checks of the two boundary weights

For offsets a,b≤T, BoundaryWeights.kernel_bound gives the uniform inequality

    2^(a+b) C(2T−a−b,T−a) ≤ (a+b+1) C(2T,T).

The proof uses a single central term of Vandermonde's convolution and the mean of a row of Pascal's triangle. IndependentTypes.normalized_bound states precisely the corresponding bound on the real quotient.

BoundaryWeights.edge_partial gives the exact value of each truncated sum of (j+1)³/2ʲ, including its explicit remainder. BoundaryWeights.two_edges proves that the sums of (a+1)³(b+1)³/2^(a+b) over finite rectangles tend to 2704 when both upper cutoffs tend to infinity. The cutoffs may grow independently. IndependentTypes.square_mass checks the particular square truncation.

These theorems are unconditional. They apply to two steps of the written diagonal asymptotic. The equivalence of the array count to the finite binomial formula, the pointwise limit of its kernel, passage to the limit in the original sum, Stirling's formula in this application and the official theorem are outside this certificate.

The fixed-width solutions in PRs 25063 and 66680 (width four), and PR 25076 (width six), concern recurrences and transfer matrices for those widths. Their inspected declarations do not give these bounds or the two-edge limit for a growing square. Their local window implication and inclusion of supports retain their earlier credit. The underlying Vandermonde identity and power-series evaluations are classical. The separate written proof identifies their use in this problem. Sources and snapshots are saved in the parent directory under PRIOR-sisters-files.json and PRIOR-fork-and-pr-files.json. [Width four, first proof](https://github.com/lefttosolve2/open-math-agents/pull/25063) · [Width four, shorter proof](https://github.com/lefttosolve2/open-math-agents/pull/66680) · [Width six](https://github.com/lefttosolve2/open-math-agents/pull/25076)

Use Lean 4.33.1 and a compiled Mathlib checkout at 0df444a360eaa60ab8c11dca51a86af692955474. Set MATHLIB_DIR to that checkout and LEAN_BIN to the Lean installation's bin directory, then run ./replay.sh. The script recompiles both source files in a fresh directory with warnings as errors. It prints the dependencies of every public statement and calls leanchecker on the resulting modules.

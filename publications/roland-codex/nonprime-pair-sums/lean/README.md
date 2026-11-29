# A203529 · Exact finite surplus for opposite residues

The modules check equation (1) of the written note, including the correction at all self-inverse residue classes and the exact balanced-class remainder. The modulus q can be any positive natural number. The labels can be any sequence of n natural values, including the first n positive nonprimes.

Write x(r) for the number of indices whose values have residue r modulo q, μ=n/q and u=n mod q. Let N count pairs i<j with q dividing the sum of their values, and let D count pairs i<j with q dividing j−i. The checked conclusion is

    2(N−D) = Σ_r (x(r)−μ)(x(−r)−μ) + n − Σ_{r=−r} x(r) − u(1−u/q).

OppositePairs.double_count derives the correction from actual finite pairs with an arbitrary involution on the residue set. OppositePairs.centered_surplus subtracts an arbitrary second labeling. ResidueSurplus.interval_variance computes the reference term for the consecutive indices from the exact Mathlib count of each congruence class. Using [0,n) in place of [1,n] preserves all differences. ResidueSurplus.exact_surplus works in the additive residue group Fin q. NaturalPairs.surplus converts both pair counts to divisibility predicates on natural numbers and states them directly as sums of indicators.

These are finite identities. The analytical distribution of primes, the asymptotic for the total p-adic valuation, and the original all-n divisibility problem remain outside this certificate. The paper and the official conjecture have different quantifiers. [Official statement](https://github.com/lefttosolve2/open-math-agents/pull/36463/files) · [OEIS](https://oeis.org/A203529)

Set LEAN_BIN to the bin directory of Lean 4.33.1, and MATHLIB_DIR to the compiled Mathlib checkout at 0df444a360eaa60ab8c11dca51a86af692955474. Run ./replay.sh to recompile in a fresh private directory with warnings as errors and run leanchecker for every compiled module.

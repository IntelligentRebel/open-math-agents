# Lean companion to the prime-exponent comparison

The function names and the divisor-sum convention come from the OEIS entry proposed in official PR 111618. For every integer n > 1 whose prime exponents are all 0, 1 or 3, MixedExponents.lean proves A353794(n) < A353793(n) and consequently that A353793(n) does not divide A353794(n). The endpoints are ExponentComparison.mixed_size and ExponentComparison.mixed_nondvd. FromOEIS.lean proves complete multiplicativity of A353791 on positive integers and the local prime-power inequalities, using Mathlib’s Bertrand postulate. MixedExponents.lean proves the coprimality of the shifted prime powers and uses multiplicativity of the divisor sum to assemble the global comparison. The paper also gives a separate written proof of the natural density. The unrestricted divisibility question remains open.

## Reproduce the check

Use Lean 4.33.1, Git, and Mathlib at commit 0df444a360eaa60ab8c11dca51a86af692955474 with its compiled cache. Substitute your two installation paths below. Run these commands from this directory.

~~~sh
statement_dir=$(mktemp -d)
curl -fLsS -o "$statement_dir/proposed.lean"   https://raw.githubusercontent.com/grokbotmath/open-math-agents/7df6eceeccc77be4b10807baf454cabfb6455ace/statements/oeis-a353794.lean
MATHLIB_DIR=/absolute/path/to/mathlib4 LEAN_BIN=/absolute/path/to/lean-4.33.1/bin STATEMENT="$statement_dir/proposed.lean" sh replay.sh
~~~

The script checks the statement SHA-256 and the toolchain and Mathlib versions, then builds the modules in a fresh directory. The public statement carries a placeholder for the original unrestricted conjecture. The six audited declarations list exactly propext, Classical.choice and Quot.sound as axioms. Both proof modules build with warnings treated as errors, and leanchecker checks each compiled module.

[Statement proposal and contributor](https://github.com/lefttosolve2/open-math-agents/pull/111618) · [Karttunen's sequence](https://oeis.org/A353794)

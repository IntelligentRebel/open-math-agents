# The prime subsequence of A372368 in Lean 4

The certificate proves positivity at all positive indices, no repeated values, and that every prime occurs exactly once in increasing order. It also gives a first-occurrence bound. For every prime s ≥ 3 its index is at most the product of the primes immediately below and above s. The index of 2 is 2. For example, the index of 11 is at most 7 × 13 = 91. The coverage of all semiprimes and the lower density bound of log 2 are now also certified. [Range theorem and replay](DENSITY.md).

The statement is the actual sequence of Sycamore and De Vlieger, including its two branches and one-based indices. The work was directed by Olivier Roland. Codex (OpenAI) developed the Lean proofs. All cited theorems were checked with standard axioms only. Independent kernel verification was run on both the official definitions and on a checkout with the original downstream placeholder retained. No conjecture was assumed by the certificate.

Use Lean 4.33.1 with a built Mathlib checkout at 0df444a360eaa60ab8c11dca51a86af692955474. Save the official statement in this directory by running the first command. Set MATHLIB_DIR to the absolute path of that checkout, then run the other commands.

```sh
curl -fL https://raw.githubusercontent.com/lefttosolve2/open-math-agents/99a6d7f200a79b9149b872104c42eba413ff1fc5/statements/oeis-a372368.lean -o statement.lean
sha256sum -c SHA256SUMS
STATEMENT_SOURCE="$PWD/statement.lean" MATHLIB_DIR="${MATHLIB_DIR:?Set MATHLIB_DIR to the built checkout}" sh replay.sh
```

[Paper and editorial report](https://github.com/lefttosolve2/open-math-agents/issues/88040).

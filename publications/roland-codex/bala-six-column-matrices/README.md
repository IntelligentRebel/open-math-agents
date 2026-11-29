# Bala's congruence for six-column binary matrices

[Read the paper](bala-matrices.pdf) · [Markdown source](bala-matrices.md)

The paper proves the congruence for every prime and every positive pair of parameters. The bibliography credits the earlier Lean proof of the prime-index case and the independently published recurrence.

[EdgeResidues.lean](EdgeResidues.lean) verifies the two-carry bound and its consequence for the valuation of the multinomial coefficient of an edge profile. The [complete Lean certificate](certified/README.md) proves the general all-prime congruence and the prime-index corollary on the exact counting definition accepted by Left to Solve. Its modules verify the block-product comparison and the sum over profiles. The separate recurrence remains outside this certificate.

To replay the auxiliary certificate, use a checkout of Mathlib at commit `0df444a360eaa60ab8c11dca51a86af692955474` with its pinned Lean 4.33.1 toolchain and dependencies. In the shell below, start in this folder and replace the example directory with the Mathlib checkout.

```sh
proof_dir=$(pwd)
cd /path/to/mathlib4
build=$(mktemp -d)
export LEAN_PATH="$build"
lake env lean -t 0 -DwarningAsError=true -R "$proof_dir" -o "$build/EdgeResidues.olean" "$proof_dir/EdgeResidues.lean"
lake env leanchecker EdgeResidues
```

The file prints its axiom dependencies. Its four principal lemmas use only propext, Classical.choice and Quot.sound.

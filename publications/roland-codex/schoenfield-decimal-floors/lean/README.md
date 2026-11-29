# Lean certificate for the decimal grid argument

The certificate verifies that two close fractions with denominators that are powers of ten are equal. When the numerators are odd multiples of the indices, it verifies the invariant involving their powers of two and the exponential lower bound on successive valuations. The analytic estimate and the counting argument are supplied in the paper.

Use Lean 4.33.1 and a compiled checkout of Mathlib at 0df444a360eaa60ab8c11dca51a86af692955474. Set MATHLIB_DIR to that checkout and LEAN_BIN to the Lean binary directory. Run `sh replay.sh` here. Each module is compiled with warnings as errors and checked by leanchecker. The audited axioms are propext, Classical.choice and Quot.sound.

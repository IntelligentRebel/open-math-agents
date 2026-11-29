# Recovering the exponent in the two-prime derivative equation

Auxiliary Lean certificate for the proof concerning A327859. Let \(p,q\) be distinct primes and \(2\le e<p\). For every natural number \(w\) satisfying \(w=p^{e-1}(p+eq)\), the theorem ExponentRecovery.recover proves the exact equality
\[
 1+w.\mathrm{factorization}(p)=e .
\]
Primality, distinctness and the upper bound on \(e\) imply \(p\nmid p+eq\) in the proof. No condition on the valuation of \(w\) is assumed. [A327859](https://oeis.org/A327859)

For \(W(s)=\prod_{r<s,\;r\ {\rm prime}}r\), the following additional consequences are certified.

* ExponentRecovery.weight_divides_cofactor proves \(W(q)\mid p+eq\) from \(p\) prime, \(q\le p\), and \(W(q)+iW(p)=p^{e-1}(p+eq)\). It proves both the needed divisibility of the left-hand side and its coprimality factor from the actual primorials.
* ExponentRecovery.unique_pair takes two candidate equations for the same ordered prime pair, with \(2\le e,f<p\) and \(i,j<p\). It proves \(i=j\) by cancellation modulo \(p\) and then \(e=f\) by exponent recovery.
* ExponentRecovery.divide_cofactor supplies the general cancellation implication for any \(d\) coprime to \(p\) dividing \(w\).

The Audit module states the valuation conclusion separately and derives uniqueness and divisibility together from two candidate equations, with the weight independently written as a product over all primes in the range \([0,q)\). It uses Mathlib's natural-number factorization, including its natural-valued exponents. The passage from the original divisibility conjecture to the candidate equations, the bound \(e<p\), the finite certificate through \(e=200\), and the counting estimate for exceptional integers belong to the separate manuscript.

## Reproduction

The tested toolchain is Lean 4.33.1 at commit 819816b2e0a3bf405af45ae5c7af2491d8f5bee6 with Mathlib 0df444a360eaa60ab8c11dca51a86af692955474. Set MATHLIB_DIR to the compiled Mathlib checkout and LEAN_BIN to that Lean bin directory, then run the following command.

~~~sh
./replay.sh
~~~

Each run starts from a fresh directory containing only the two Lean sources. The only precompiled dependencies used are Lean, Mathlib and its toolchain dependencies. The script compiles with warnings as errors and trust level zero, prints dependency axioms, and invokes leanchecker separately for both modules. The general cancellation theorem uses propext and Quot.sound. The other audited conclusions use propext, Classical.choice and Quot.sound.

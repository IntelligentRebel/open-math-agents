import Mathlib

/-!
# OEIS A172572: 3n X 6 binary arrays with row sums 2 and column sums n

Source: https://oeis.org/A172572
Credit: Sudharsan Rajendiran

A172572(n) is the number of `3n X 6` `0..1` arrays with row sums 2 and column sums `n`. Conjectured
in the entry: a linear recurrence of order 3 and degree 9 (Christoph Koutschan), and, from Peter
Bala (Oct 28 2024), the congruences `a(p) ≡ 90 (mod p^2)` for all primes `p` and
`a(n p^r) ≡ a(n p^(r-1)) (mod p^(2r))` for all primes `p` and all positive integers `n` and `r`.
We state the recurrence and both congruences as a conjunction (the asymptotic claim is omitted).

Conventions: offset 1 (the recurrence is stated for `n ≥ 1`). A row with sum 2 is identified with
the 2-element set of its columns containing a 1, so an array is `f : Fin (3 * n) → Finset (Fin 6)`
with every `f i` of cardinality 2, and the column sum of column `j` is the number of rows `i` with
`j ∈ f i`.
-/

namespace OMA.S_oeis_a172572

/-- A172572(n). -/
noncomputable def a (n : ℕ) : ℕ :=
  ((Fintype.piFinset fun _ : Fin (3 * n) => (Finset.univ : Finset (Fin 6)).powersetCard 2).filter
    (fun f => ∀ j : Fin 6, (Finset.univ.filter fun i => j ∈ f i).card = n)).card

end OMA.S_oeis_a172572

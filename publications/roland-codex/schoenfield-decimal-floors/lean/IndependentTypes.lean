import DecimalGrid

namespace DecimalAudit

/-- Common-rational conclusion read independently from the arithmetic proof in the paper. -/
theorem grid (P Q : ℤ) {a b : ℕ} (h : a ≤ b)
    (d : |(P : ℝ) / 10^a - (Q : ℝ) / 10^b| < 1 / (10 : ℝ)^b) :
    (P : ℝ) / 10^a = (Q : ℝ) / 10^b :=
  (DecimalGrid.close_decimal h P Q d).2

/-- With unequal indices the conclusions follow directly from the one-mesh hypothesis. -/
theorem block {a b : ℕ} (ha : 0 < a) (hab : a < b)
    {s t : ℤ} (hs : Odd s) (ht : Odd t)
    (d : |(a : ℝ)*s / 10^a - (b : ℝ)*t / 10^b| < 1 / (10 : ℝ)^b) :
    b + padicValNat 2 a = a + padicValNat 2 b ∧
    padicValNat 2 (padicValNat 2 b - padicValNat 2 a) = padicValNat 2 a ∧
    padicValNat 2 a + 2^(padicValNat 2 a) ≤ padicValNat 2 b := by
  have eqn := DecimalGrid.close_odd_invariant ha hab.le hs ht (by simpa using d)
  exact ⟨eqn, DecimalGrid.valuation_gap ha hab eqn⟩

#print axioms grid
#print axioms block
end DecimalAudit

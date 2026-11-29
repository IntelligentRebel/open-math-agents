import Mathlib

namespace BalaWeightTable

/-- Contribution from one prime power to the weighted factorial-ratio valuation. -/
def step (n q : ℤ) : ℤ :=
  (10 * n) / q - 3 * (n / q) - (2 * n) / q - (5 * n) / q

/-- A block of length a multiple of q does not change the level contribution. -/
theorem step_translate (n q b : ℤ) (hq : q ≠ 0) : step (n + b * q) q = step n q := by
  unfold step
  simp only [mul_add, ← mul_assoc, Int.add_mul_ediv_right _ _ hq]
  ring

/-- The normalized seed loses at most four 2-factors on its positive, odd representatives. -/
theorem two_table (a : Fin 8) : (a.val : ℤ) % 2 ≠ 0 →
    4 ≤ step a.val 2 + step a.val 4 + step a.val 8 := by
  fin_cases a <;> decide

theorem three_table (a : Fin 9) : (a.val : ℤ) % 3 ≠ 0 →
    3 ≤ step a.val 3 + step a.val 9 := by
  fin_cases a <;> decide

theorem five_table (a : Fin 5) : (a.val : ℤ) % 5 ≠ 0 →
    1 ≤ step a.val 5 := by
  fin_cases a <;> decide

theorem seven_table (a : Fin 7) : (a.val : ℤ) % 7 ≠ 0 →
    1 ≤ step a.val 7 := by
  fin_cases a <;> decide

#print axioms step_translate
#print axioms two_table
#print axioms three_table
#print axioms five_table
#print axioms seven_table
end BalaWeightTable

import EulerBridge

namespace SokalAudit

open OMA.S_oeis_a206000 PowerSeries

/-- Independent type transcription against the upstream representation of exponents. -/
theorem transfer (B L : PowerSeries ℚ) (a : ℕ → ℚ) (inverseEuler : IsInvEuler B a)
    (identity : X * derivative ℚ B =
      B * mk (fun m => ∑ d ∈ m.divisors, (d:ℚ) * coeff (d - 1 + 1) (X + L)))
    (nonneg : ∀ i, 0 ≤ coeff i L) (convex : ∀ i, 0 ≤ coeff i ((1-X)^2 * L)) :
    (∀ n : ℕ, 0 ≤ a n) ∧ (∀ n : ℕ, a n + a (n + 2) ≥ 2 * a (n + 1)) :=
  SokalBridge.transfer_to_official inverseEuler identity nonneg convex

theorem unique (B : PowerSeries ℚ) (left right : ℕ → ℚ)
    (hl : IsInvEuler B left) (hr : IsInvEuler B right) : ∀ n, left n = right n :=
  congrFun (SokalBridge.invEuler_unique hl hr)

/-- The constant on the first Euler factor contributes at the zeroth sequence term. -/
theorem origin (L : PowerSeries ℚ) :
    coeff 1 ((X:PowerSeries ℚ)+L) + coeff 3 (X+L) - 2*coeff 2 (X+L) =
      1 + coeff 1 L + coeff 3 L - 2*coeff 2 L := by
  simp [PowerSeries.coeff_X]

#print axioms transfer
#print axioms unique
#print axioms origin
end SokalAudit

import OMAStatements.S_oeis_a206000

namespace SokalBridge

open PowerSeries OMA.S_oeis_a206000
abbrev PS := PowerSeries ℚ

def divisorSum (a : ℕ → ℚ) (n : ℕ) : ℚ :=
  ∑ d ∈ n.divisors, (d : ℚ) * a (d-1)

theorem divisorSum_injective : Function.Injective divisorSum := by
  intro a b he
  funext k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    have eq := congrFun he (k+1)
    simp only [divisorSum, ← Nat.insert_self_properDivisors (Nat.succ_ne_zero k),
      Finset.sum_insert Nat.self_notMem_properDivisors] at eq
    have ep : (∑ d ∈ (k+1).properDivisors, (d:ℚ)*a (d-1)) =
        ∑ d ∈ (k+1).properDivisors, (d:ℚ)*b (d-1) := by
      apply Finset.sum_congr rfl
      intro d hd
      have h₁ := (Nat.mem_properDivisors.mp hd).2
      have h₂ := Nat.pos_of_mem_properDivisors hd
      rw [ih (d-1) (by omega)]
    rw [ep] at eq
    exact mul_left_cancel₀ (by positivity : (↑(k+1) : ℚ) ≠ 0) (add_right_cancel eq)

theorem invEuler_unique {B : PS} {a b : ℕ → ℚ}
    (ha : IsInvEuler B a) (hb : IsInvEuler B b) : a=b := by
  have hB : B≠0 := by
    intro he
    have := ha.1
    simp [he] at this
  have he := mul_left_cancel₀ hB (ha.2.symm.trans hb.2)
  apply divisorSum_injective
  funext n
  exact (PowerSeries.coeff_mk n _).symm.trans ((congrArg (PowerSeries.coeff n) he).trans (PowerSeries.coeff_mk n _))

/-- The single Euler factor of weight one adds one to the zeroth official term. -/
theorem shifted_convex (L : PS) (hl : ∀ j, 0 ≤ coeff j L)
    (hc : ∀ j, 0 ≤ coeff j ((1-X)^2 * L)) :
    (∀ n : ℕ, 0 ≤ coeff (n+1) ((X:PS)+L)) ∧
    (∀ n : ℕ, coeff (n+1) ((X:PS)+L) + coeff (n+3) ((X:PS)+L) ≥
        2*coeff (n+2) ((X:PS)+L)) := by
  constructor
  · intro n
    rw [map_add,PowerSeries.coeff_X]
    split <;> linarith [hl (n+1)]
  · intro n
    have he := hc (n+3)
    rw [show ((1-X)^2*L : PS) = L - (X^1*L + X^1*L) + X^2*L by ring,
      map_add, map_sub, map_add] at he
    have h1 := PowerSeries.coeff_X_pow_mul L 1 (n+2)
    have h2 := PowerSeries.coeff_X_pow_mul L 2 (n+1)
    rw [show n+2+1 = n+3 by omega] at h1
    rw [show n+1+2 = n+3 by omega] at h2
    rw [h1,h2] at he
    simp only [map_add,PowerSeries.coeff_X]
    have h3 : n+3≠1 := by omega
    have h4 : n+2≠1 := by omega
    simp [h3,h4]
    split <;> linarith

/-- Transfer the manuscript's logarithmic derivative and its two positivity
conditions to the sequence supplied by the official parent. -/
theorem transfer_to_official {B L : PS} {a : ℕ → ℚ} (ha : IsInvEuler B a)
    (he : PowerSeries.X * PowerSeries.derivative ℚ B = B *
      PowerSeries.mk (divisorSum (fun n => coeff (n+1) ((X:PS)+L))))
    (hl : ∀ j, 0 ≤ coeff j L) (hc : ∀ j, 0 ≤ coeff j ((1-X)^2*L)) :
    (∀ n, 0 ≤ a n) ∧ (∀ n, a n + a (n+2) ≥ 2*a (n+1)) := by
  have hu := invEuler_unique ha (b := fun n => coeff (n+1) ((X:PS)+L)) ⟨ha.1,he⟩
  rw [hu]
  exact shifted_convex L hl hc

#print axioms transfer_to_official
#print axioms divisorSum_injective
#print axioms invEuler_unique
#print axioms shifted_convex

end SokalBridge

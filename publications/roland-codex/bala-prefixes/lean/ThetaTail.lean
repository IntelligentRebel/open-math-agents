import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

set_option maxRecDepth 4096
set_option maxHeartbeats 1500000

open Finset

namespace Bala215594

def exponent (k : ℤ) : ℕ := (k*(5*k-3)/2).toNat

noncomputable def term (s q : ℝ) (k : ℤ) : ℝ := s^k.natAbs * q^(exponent k)

noncomputable def theta (s q : ℝ) : ℝ := ∑' k : ℤ, term s q k

noncomputable def center (s x : ℝ) : ℝ :=
  (x-1)*(x^50 + s*(x^49+x^46) + s^2*(x^43+x^37) +
    s^3*(x^32+x^23) + s^4*(x^16+x^4))

private theorem exponent_ray (k : ℤ) (n : ℕ)
    (hk : k = (n:ℤ)+5 ∨ k = -((n:ℤ)+5)) : 52+n ≤ exponent k := by
  unfold exponent
  have hsq : 0 ≤ (n:ℤ)^2 := sq_nonneg _
  have h : 2*(52+(n:ℤ)) ≤ k*(5*k-3) := by
    rcases hk with rfl | rfl <;> nlinarith
  omega

private theorem ray_tail (g : ℕ → ℤ) (hg : ∀ j, g (j+4) = (j:ℤ)+5 ∨ g (j+4) = -((j:ℤ)+5))
    (s q : ℝ) (hs : |s| = 1) (hq₀ : 0 ≤ q) (hq₁ : q < 1) :
    Summable (fun j => term s q (g j)) ∧
    |∑' j, term s q (g (j+4))| ≤ q^52 * (1-q)⁻¹ := by
  have major := (summable_geometric_of_lt_one hq₀ hq₁).mul_left (q^52)
  have hbound (j : ℕ) : ‖term s q (g (j+4))‖ ≤ q^52*q^j := by
    rw [Real.norm_eq_abs, term, abs_mul, abs_pow, hs, one_pow, one_mul,
      abs_of_nonneg (pow_nonneg hq₀ _), ← pow_add]
    exact pow_le_pow_of_le_one hq₀ hq₁.le (exponent_ray _ _ (hg j))
  have hnorm := Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hbound major
  refine ⟨(summable_nat_add_iff 4).mp hnorm.of_norm, ?_⟩
  calc
    |∑' j, term s q (g (j+4))| ≤ ∑' j, ‖term s q (g (j+4))‖ := norm_tsum_le_tsum_norm hnorm
    _ ≤ ∑' j : ℕ, q^52*q^j := hnorm.tsum_le_tsum hbound major
    _ = _ := by rw [tsum_mul_left, tsum_geometric_of_lt_one hq₀ hq₁]

private noncomputable def centralTerms (s q : ℝ) : ℝ :=
  (∑ j ∈ range 4, term s q ((j:ℤ)+1)) + term s q 0 +
  ∑ j ∈ range 4, term s q (-((j:ℤ)+1))

theorem unscaled_bound (s q : ℝ) (hs : |s| = 1) (hq₀ : 0 ≤ q) (hq₂ : q ≤ 1/2) :
    |theta s q-centralTerms s q| ≤ q^51 * (1-q)⁻¹ := by
  have hq₁ : q < 1 := by linarith
  obtain ⟨hp,hp'⟩ := ray_tail (fun j => (j:ℤ)+1) (fun j => Or.inl (by push_cast; ring))
    s q hs hq₀ hq₁
  obtain ⟨hn,hn'⟩ := ray_tail (fun j => -((j:ℤ)+1)) (fun j => Or.inr (by push_cast; ring))
    s q hs hq₀ hq₁
  have hθ := tsum_of_add_one_of_neg_add_one (f := term s q) hp hn
  have hdiff : theta s q - centralTerms s q =
      (∑' j : ℕ, term s q (((j+4:ℕ):ℤ)+1)) + ∑' j : ℕ, term s q (-(((j+4:ℕ):ℤ)+1)) := by
    unfold theta centralTerms
    rw [hθ, ← hp.sum_add_tsum_nat_add 4, ← hn.sum_add_tsum_nat_add 4]
    ring
  rw [hdiff]
  refine (abs_add_le ..).trans ((add_le_add hp' hn').trans ?_)
  rw [show q^52 = q^51*q by ring]
  have hfactor : 0 ≤ q^51*(1-q)⁻¹ := by positivity
  nlinarith [mul_nonneg hfactor (show 0 ≤ 1-2*q by linarith)]

theorem scaled_bound (s x : ℝ) (hs : |s| = 1) (hx : 2 ≤ x) :
    |x^50*(x-1)*theta s x⁻¹ - center s x| ≤ 1 := by
  have hx₀ : 0 < x := by linarith
  have hq₀ : 0 ≤ x⁻¹ := by positivity
  have hq₂ : x⁻¹ ≤ 1/2 := by rw [inv_eq_one_div]; exact one_div_le_one_div_of_le (by norm_num) hx
  have h := unscaled_bound s x⁻¹ hs hq₀ hq₂
  have hscale : 0 ≤ x^50*(x-1) := mul_nonneg (by positivity) (by linarith)
  have hh := mul_le_mul_of_nonneg_left h hscale
  have hc : x^50*(x-1)*centralTerms s x⁻¹ = center s x := by
    simp only [centralTerms, sum_range_succ, sum_range_zero, term]
    change x^50*(x-1)*((0+s^1*(x⁻¹)^1+s^2*(x⁻¹)^7+s^3*(x⁻¹)^18+s^4*(x⁻¹)^34) +
      s^0*(x⁻¹)^0 + (0+s^1*(x⁻¹)^4+s^2*(x⁻¹)^13+s^3*(x⁻¹)^27+s^4*(x⁻¹)^46)) = center s x
    unfold center
    field_simp
    ring
  have he : x^50*(x-1)*(x⁻¹^51 * (1-x⁻¹)⁻¹) = 1 := by
    field_simp [show x-1 ≠ 0 by linarith]
  rwa [← abs_of_nonneg hscale, ← abs_mul, mul_sub, hc, abs_of_nonneg hscale, he] at hh

#print axioms scaled_bound

end Bala215594

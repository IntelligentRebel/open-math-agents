import ThetaTail
import Mathlib.Algebra.Ring.Int.Parity

namespace Bala215594

def triPlus (k : ℤ) : ℕ := (k*(k+1)/2).toNat
def triMinus (k : ℤ) : ℕ := (k*(k-1)/2).toNat

noncomputable def ramanujan (a b : ℝ) : ℝ :=
  ∑' k : ℤ, a^(triPlus k) * b^(triMinus k)

private theorem triangular_identities (k : ℤ) :
    triPlus k + 4*triMinus k = exponent k ∧
    (triPlus k + triMinus k)%2 = k.natAbs%2 := by
  have h₁ : 0 ≤ k*(k+1) := by
    rcases le_or_gt 0 k with h | h
    · exact mul_nonneg h (by omega)
    · exact mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)
  have h₂ : 0 ≤ k*(k-1) := by
    rcases lt_or_ge 0 k with h | h
    · exact mul_nonneg h.le (by omega)
    · exact mul_nonneg_of_nonpos_of_nonpos h (by omega)
  obtain ⟨u, hu⟩ := Int.even_mul_succ_self k
  obtain ⟨v, hv⟩ := Int.even_mul_pred_self k
  have hA : (triPlus k : ℤ) = u := by unfold triPlus; omega
  have hB : (triMinus k : ℤ) = v := by unfold triMinus; omega
  have hE : k*(5*k-3) = 2*(u+4*v) := by nlinarith only [hu, hv]
  have hD : u-v = k := by nlinarith only [hu, hv]
  constructor
  · unfold exponent
    omega
  · cases k with
    | ofNat j =>
      change u-v = (j:ℤ) at hD
      change _ = j%2
      omega
    | negSucc j =>
      change _ = (j+1)%2
      omega

theorem ramanujan_unsigned (q : ℝ) : ramanujan q (q^4) = theta 1 q := by
  unfold ramanujan theta
  apply tsum_congr
  intro k
  rw [term, one_pow, one_mul, ← pow_mul, ← pow_add, (triangular_identities k).1]

theorem ramanujan_signed (q : ℝ) : ramanujan (-q) (-(q^4)) = theta (-1) q := by
  unfold ramanujan theta
  apply tsum_congr
  intro k
  obtain ⟨he, hs⟩ := triangular_identities k
  have hsign : (-1:ℝ)^(triPlus k + triMinus k) = (-1:ℝ)^k.natAbs := by
    rw [neg_one_pow_eq_pow_mod_two (triPlus k + triMinus k), hs,
      ← neg_one_pow_eq_pow_mod_two]
  calc
    (-q)^triPlus k * (-(q^4))^triMinus k =
        ((-1:ℝ)^triPlus k * (-1:ℝ)^triMinus k) * (q^triPlus k * (q^4)^triMinus k) := by
      rw [show -q = (-1)*q by ring, show -(q^4) = (-1)*q^4 by ring, mul_pow, mul_pow]
      ring
    _ = _ := by rw [← pow_add, hsign, ← pow_mul, ← pow_add, he, term]

noncomputable def generatingValue (q : ℝ) : ℝ :=
  ramanujan (-q) (-(q^4)) / ramanujan q (q^4)

theorem generatingValue_eq (q : ℝ) : generatingValue q = theta (-1) q / theta 1 q := by
  rw [generatingValue, ramanujan_signed, ramanujan_unsigned]

/-- Two positivity certificates place the original Ramanujan quotient between the
last convergent and its mediant with the preceding convergent. -/
theorem generatingValue_in_cylinder (x H H' K K' : ℝ) (hx : 2 ≤ x)
    (hK : 0 < K) (hKs : 0 < K+K') (hS : 0 < center (-1) x - 1)
    (hU : 0 < center 1 x - 1)
    (hL : 0 < (center (-1) x-1)*K - (center 1 x+1)*H)
    (hR : 0 < (center 1 x-1)*(H+H') - (center (-1) x+1)*(K+K')) :
    H/K < generatingValue x⁻¹ ∧ generatingValue x⁻¹ < (H+H')/(K+K') := by
  let z := x^50*(x-1)
  have hx₀ : 0 < x := by linarith
  have hz : 0 < z := mul_pos (by positivity) (by linarith)
  obtain ⟨hSl,hSu⟩ := abs_le.mp (scaled_bound (-1) x (by norm_num) hx)
  obtain ⟨hUl,hUu⟩ := abs_le.mp (scaled_bound 1 x (by norm_num) hx)
  change -1 ≤ z*_ - _ at hSl hUl
  change z*_ - _ ≤ 1 at hSu hUu
  have hSl' : center (-1) x-1 ≤ z*theta (-1) x⁻¹ := by linarith only [hSl]
  have hUl' : center 1 x-1 ≤ z*theta 1 x⁻¹ := by linarith only [hUl]
  have hSu' : z*theta (-1) x⁻¹ ≤ center (-1) x+1 := by linarith only [hSu]
  have hUu' : z*theta 1 x⁻¹ ≤ center 1 x+1 := by linarith only [hUu]
  have hN := hS.trans_le hSl'
  have hD := hU.trans_le hUl'
  rw [generatingValue_eq, ← mul_div_mul_left (theta (-1) x⁻¹) (theta 1 x⁻¹) hz.ne']
  constructor
  · refine lt_of_lt_of_le ?_ (div_le_div₀ hN.le hSl' hD hUu')
    apply (div_lt_div_iff₀ hK (hD.trans_le hUu')).2
    linarith only [hL]
  · refine lt_of_le_of_lt (div_le_div₀ (hN.le.trans hSu') hSu' hU hUl') ?_
    apply (div_lt_div_iff₀ hU hKs).2
    linarith only [hR]

#print axioms generatingValue_eq
#print axioms generatingValue_in_cylinder

end Bala215594

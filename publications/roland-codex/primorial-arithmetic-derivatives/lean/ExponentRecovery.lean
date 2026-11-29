import Mathlib

namespace ExponentRecovery

/-- Under the small-exponent condition the cofactor has no further p. -/
theorem recover {p q e w : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q)
    (he : 2 ≤ e) (hep : e < p) (hw : w = p^(e-1) * (p + e*q)) :
    1 + w.factorization p = e := by
  have he0 : 0 < e := by omega
  have hpe : ¬p ∣ e := fun h => (Nat.not_le_of_gt hep) (Nat.le_of_dvd he0 h)
  have hnq : ¬p ∣ q := fun h => hpq ((Nat.prime_dvd_prime_iff_eq hp hq).mp h)
  have hco : ¬p ∣ p + e*q := by
    intro h
    have hprod := (Nat.dvd_add_iff_right (dvd_refl p)).mpr h
    exact (hp.dvd_mul.mp hprod).elim hpe hnq
  rw [hw, Nat.factorization_mul (pow_ne_zero _ hp.ne_zero) (by have := hp.pos; omega),
    Finsupp.add_apply, hp.factorization_pow, Finsupp.single_eq_same,
    Nat.factorization_eq_zero_of_not_dvd hco]
  omega

/-- W(s) is the product of all primes strictly below s. -/
def weight (s : ℕ) : ℕ := primorial (s-1)

theorem coprime_weight {p s : ℕ} (hp : p.Prime) (hsp : s ≤ p) :
    p.Coprime (weight s) := by
  apply hp.coprime_iff_not_dvd.mpr
  intro h
  have hs := hp.dvd_primorial_iff.mp h
  have := hp.pos
  omega

theorem divide_cofactor {p q e w d : ℕ}
    (hw : w = p^(e-1) * (p + e*q)) (hdp : d.Coprime p) (hd : d ∣ w) :
    d ∣ p + e*q :=
  (hdp.pow_right (e-1)).dvd_of_dvd_mul_left (hw ▸ hd)

/-- The paper's W(q) divides the cofactor using only q≤p and the digit identity. -/
theorem weight_divides_cofactor {p q e i : ℕ} (hp : p.Prime) (hqp : q ≤ p)
    (h : weight q + i * weight p = p^(e-1) * (p + e*q)) :
    weight q ∣ p + e*q := by
  have hw : weight q ∣ weight p :=
    primorial_dvd_primorial (Nat.sub_le_sub_right hqp 1)
  apply divide_cofactor h (coprime_weight hp hqp).symm
  exact dvd_add (dvd_refl _) (dvd_mul_of_dvd_right hw i)

private theorem digit_mod {p q e i : ℕ} (he : 2 ≤ e)
    (h : weight q + i * weight p = p^(e-1) * (p + e*q)) :
    weight q + i * weight p ≡ 0 [MOD p] := by
  rw [h, Nat.modEq_zero_iff_dvd]
  exact dvd_mul_of_dvd_left (dvd_pow_self p (by omega : e-1 ≠ 0)) _

/-- A fixed ordered prime pair admits at most one exponent and digit in this range. -/
theorem unique_pair {p q e f i j : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q)
    (he : 2 ≤ e) (hep : e < p) (hf : 2 ≤ f) (hfp : f < p)
    (hi : i < p) (hj : j < p)
    (h1 : weight q + i * weight p = p^(e-1) * (p + e*q))
    (h2 : weight q + j * weight p = p^(f-1) * (p + f*q)) :
    i = j ∧ e = f := by
  have heq := (digit_mod he h1).trans (digit_mod hf h2).symm
  have hmul := Nat.ModEq.add_left_cancel' (weight q) heq
  have hd := Nat.ModEq.cancel_right_of_coprime (coprime_weight hp le_rfl).gcd_eq_one hmul
  have hij := hd.eq_of_lt_of_lt hi hj
  subst j
  exact ⟨rfl, (recover hp hq hpq he hep h1).symm.trans (recover hp hq hpq hf hfp h2)⟩

#print axioms recover
#print axioms weight_divides_cofactor
#print axioms divide_cofactor
#print axioms unique_pair
end ExponentRecovery

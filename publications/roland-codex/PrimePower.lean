import Mathlib.Algebra.EuclideanDomain.Int
import Mathlib.NumberTheory.Padics.PadicVal.Basic
import Mathlib.RingTheory.PrincipalIdealDomain
import Mathlib.Data.Nat.Prime.Int
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

namespace PrimePowerGrid

private theorem product_divisible {p e : ℕ} (hp : p.Prime) {h r A K : ℤ}
    (hu : ¬ (p : ℤ) ∣ h) (hr : 0 < r) (hrm : r < (p : ℤ) ^ e) (hA : A ≠ 0)
    (heq : ((p : ℤ) ^ e - h * r) * A = (p : ℤ) ^ e * r * K) :
    (p : ℤ) ^ e ∣ A := by
  let : Fact p.Prime := ⟨hp⟩
  have hP : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  have fin (x : ℤ) (hx : x ≠ 0) : FiniteMultiplicity (p : ℤ) x :=
    padicValRat.finite_int_prime_iff.mpr hx
  have mval := multiplicity_pow_self_of_prime hP e
  have rsmall : multiplicity (p : ℤ) r < e := by
    by_contra! h
    exact (not_le_of_gt hrm) (Int.le_of_dvd hr (pow_dvd_of_le_multiplicity h))
  have hne : h ≠ 0 := fun hz => hu (hz ▸ dvd_zero _)
  have xne := mul_ne_zero hne hr.ne'
  have xval : multiplicity (p : ℤ) (h * r) = multiplicity (p : ℤ) r := by
    rw [multiplicity_mul hP (fin _ xne), multiplicity_eq_zero_of_not_dvd hu, zero_add]
  have strict : multiplicity (p : ℤ) (h * r) < multiplicity (p : ℤ) ((p : ℤ) ^ e) := by omega
  have cval := multiplicity_sub_of_gt strict (fin _ xne)
  have cne : (p : ℤ) ^ e - h * r ≠ 0 := fun hz =>
    (ne_of_gt strict) (congrArg (multiplicity (p : ℤ)) (sub_eq_zero.mp hz))
  have kz : K ≠ 0 := by
    intro hz
    rw [hz, mul_zero] at heq
    exact mul_ne_zero cne hA heq
  have mz : (p : ℤ) ^ e ≠ 0 := pow_ne_zero _ hP.ne_zero
  have eqval := congrArg (multiplicity (p : ℤ)) heq
  rw [multiplicity_mul hP (fin _ (mul_ne_zero cne hA)),
      multiplicity_mul hP (fin _ (mul_ne_zero (mul_ne_zero mz hr.ne') kz)),
      multiplicity_mul hP (fin _ (mul_ne_zero mz hr.ne'))] at eqval
  exact pow_dvd_of_le_multiplicity (by omega)

/-- Arithmetic obstruction for a triple crossing on a prime-power grid.
Here `h` is the integer parameter `2−c` from the chord-line calculation. -/
theorem impossible (p e : ℕ) (hp : p.Prime) (h : ℤ) (hu : ¬ (p : ℤ) ∣ h)
    (a b r : ℤ) (ha : 0 < a) (hb : 0 < b) (hr : 0 < r)
    (ham : a < (p : ℤ) ^ e) (hbm : b < (p : ℤ) ^ e) (hrm : r < (p : ℤ) ^ e)
    (hprod : a * b < (p : ℤ) ^ e * r)
    (heq : ((p : ℤ) ^ e - h * r) * a * b = (p : ℤ) ^ e * r * ((p : ℤ) ^ e - a - b - r)) :
    False := by
  induction e generalizing a b r with
  | zero => simp at ham; omega
  | succ e ih =>
    let m := (p : ℤ) ^ (e+1)
    change (m - h * r) * a * b = m * r * (m - a - b - r) at heq
    have hP := Nat.prime_iff_prime_int.mp hp
    have ppos : 0 < (p : ℤ) := Int.natCast_pos.mpr hp.pos
    have hab : m ∣ a * b := product_divisible hp hu hr hrm (mul_ne_zero ha.ne' hb.ne')
      (by simpa only [mul_assoc] using heq)
    have cop {z : ℤ} (hz : ¬ (p : ℤ) ∣ z) : IsCoprime m z :=
      (hP.irreducible.isCoprime_or_dvd z).resolve_right hz |>.pow_left
    have pa : (p : ℤ) ∣ a := by
      by_contra hna
      exact (not_le_of_gt hbm) (Int.le_of_dvd hb ((cop hna).dvd_of_dvd_mul_left hab))
    have pb : (p : ℤ) ∣ b := by
      by_contra hnb
      exact (not_le_of_gt ham) (Int.le_of_dvd ha ((cop hnb).dvd_of_dvd_mul_right hab))
    have pr : (p : ℤ) ∣ r := by
      by_contra hnr
      have rdvd : r ∣ m * (a * b) := by
        use (m * (m - a - b - r) + h * (a * b))
        linear_combination heq
      have both := (cop hnr).mul_dvd hab ((cop hnr).symm.dvd_of_dvd_mul_left rdvd)
      exact (not_le_of_gt hprod) (Int.le_of_dvd (mul_pos ha hb) both)
    obtain ⟨a', rfl⟩ := pa
    obtain ⟨b', rfl⟩ := pb
    obtain ⟨r', rfl⟩ := pr
    have mh : m = (p : ℤ) * (p : ℤ) ^ e := pow_succ' _ _
    rw [mh] at heq
    simp only [pow_succ' (p : ℤ) e] at ham hbm hrm hprod
    apply ih a' b' r'
    · exact pos_of_mul_pos_right ha ppos.le
    · exact pos_of_mul_pos_right hb ppos.le
    · exact pos_of_mul_pos_right hr ppos.le
    · exact (Int.mul_lt_mul_left ppos).mp ham
    · exact (Int.mul_lt_mul_left ppos).mp hbm
    · exact (Int.mul_lt_mul_left ppos).mp hrm
    · have hscaled : ((p : ℤ) * p) * (a' * b') < ((p : ℤ) * p) * ((p : ℤ) ^ e * r') := by
        simpa only [mul_mul_mul_comm] using hprod
      exact (Int.mul_lt_mul_left (mul_pos ppos ppos)).mp hscaled
    · apply mul_left_cancel₀ (pow_ne_zero 3 hP.ne_zero)
      linear_combination heq

#print axioms impossible
end PrimePowerGrid

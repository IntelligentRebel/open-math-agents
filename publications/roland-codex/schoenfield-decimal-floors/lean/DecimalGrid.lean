import Mathlib

namespace DecimalGrid

/-- Integer numerators on nested decimal grids less than one finer mesh apart coincide. -/
theorem close_decimal {n m : ℕ} (hnm : n ≤ m) (p q : ℤ)
    (h : |(p : ℝ) / 10^n - (q : ℝ) / 10^m| < 1 / (10 : ℝ)^m) :
    q = p * 10^(m-n) ∧ (p : ℝ) / 10^n = (q : ℝ) / 10^m := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hnm
  have rep : (p : ℝ) / 10^n - (q : ℝ) / 10^(n+d) =
      ((p * 10^d - q : ℤ) : ℝ) / 10^(n+d) := by
    push_cast
    rw [pow_add]
    field_simp
  have den : 0 < (10 : ℝ)^(n+d) := by positivity
  rw [rep, abs_div, abs_of_pos den] at h
  have h' := (abs_lt.mp ((div_lt_div_iff_of_pos_right den).mp h))
  have lo : (-1 : ℤ) < p * 10^d - q := by exact_mod_cast h'.1
  have hi : p * 10^d - q < (1 : ℤ) := by exact_mod_cast h'.2
  have z : p * 10^d - q = 0 := by omega
  constructor
  · simpa using (show q = p * 10^d by omega)
  · apply sub_eq_zero.mp
    simp only [rep, z, Int.cast_zero, zero_div]

private theorem val_mul {a b : ℤ} (ha : a ≠ 0) (hb : b ≠ 0) :
    padicValInt 2 (a*b) = padicValInt 2 a + padicValInt 2 b := by
  simp only [padicValInt, Int.natAbs_mul]
  exact padicValNat.mul (Int.natAbs_ne_zero.mpr ha) (Int.natAbs_ne_zero.mpr hb)

private theorem val_odd {a : ℤ} (ha : Odd a) : padicValInt 2 a = 0 := by
  apply padicValNat.eq_zero_of_not_dvd
  intro hd
  have h : (2 : ℤ) ∣ a := by simpa using (Int.ofNat_dvd_left.mpr hd)
  obtain ⟨i, hi⟩ := ha
  obtain ⟨j, hj⟩ := h
  omega

private theorem val_ten_power (d : ℕ) : padicValInt 2 (10^d) = d := by
  have h5 : padicValNat 2 5 = 0 := padicValNat.eq_zero_of_not_dvd (by decide)
  have h10 : padicValNat 2 10 = 1 := by
    change padicValNat 2 (2*5) = 1
    rw [padicValNat.mul (by decide) (by decide), padicValNat_self, h5, add_zero]
  change padicValNat 2 (Int.natAbs ((10 : ℤ)^d)) = d
  simp [Int.natAbs_pow, h10]

/-- The common rational approximant forces the same value of n − v₂(n).
Signed odd multipliers are allowed; the index relation avoids natural subtraction. -/
theorem common_invariant {n m : ℕ} (hn : 0 < n) (hnm : n ≤ m)
    {u v : ℤ} (hu : Odd u) (hv : Odd v)
    (heq : (m : ℤ)*v = ((n : ℤ)*u) * 10^(m-n)) :
    m + padicValNat 2 n = n + padicValNat 2 m := by
  have un : u ≠ 0 := by obtain ⟨i, hi⟩ := hu; omega
  have vn : v ≠ 0 := by obtain ⟨i, hi⟩ := hv; omega
  have nn : (n : ℤ) ≠ 0 := by omega
  have mn : (m : ℤ) ≠ 0 := by omega
  have h := congrArg (padicValInt 2) heq
  rw [val_mul mn vn, val_mul (mul_ne_zero nn un) (by positivity), val_mul nn un,
    val_odd hu, val_odd hv, val_ten_power, padicValInt.of_nat, padicValInt.of_nat] at h
  omega

/-- Strict separation gives the valuation equation directly. -/
theorem close_odd_invariant {n m : ℕ} (hn : 0 < n) (hnm : n ≤ m)
    {u v : ℤ} (hu : Odd u) (hv : Odd v)
    (h : |(((n : ℤ)*u : ℤ) : ℝ) / 10^n - (((m : ℤ)*v : ℤ) : ℝ) / 10^m|
      < 1 / (10 : ℝ)^m) :
    m + padicValNat 2 n = n + padicValNat 2 m :=
  common_invariant hn hnm hu hv (close_decimal hnm _ _ h).1

theorem valuation_gap {n m : ℕ} (hn : 0 < n) (hm : n < m)
    (heq : m + padicValNat 2 n = n + padicValNat 2 m) :
    padicValNat 2 (padicValNat 2 m - padicValNat 2 n) = padicValNat 2 n ∧
    padicValNat 2 n + 2^(padicValNat 2 n) ≤ padicValNat 2 m := by
  let j := padicValNat 2 n
  let j' := padicValNat 2 m
  change m+j = n+j' at heq
  have dg : j' - j = m - n := by omega
  have dj : j < j' := by omega
  have nm : m ≠ 0 := by omega
  have nn : n ≠ 0 := by omega
  have dn : 2^j ∣ n := (padicValNat_dvd_iff_le nn).mpr le_rfl
  have dm : 2^j ∣ m := (padicValNat_dvd_iff_le nm).mpr dj.le
  have dms : 2^(j+1) ∣ m := (padicValNat_dvd_iff_le nm).mpr dj
  have dgap : 2^j ∣ m-n := Nat.dvd_sub dm dn
  have nex : ¬ 2^(j+1) ∣ m-n := by
    intro h
    have dn' := Nat.dvd_sub dms h
    rw [show m - (m-n) = n by omega] at dn'
    have := (padicValNat_dvd_iff_le nn).mp dn'
    omega
  have pos : 0 < m-n := by omega
  have vlow := (padicValNat_dvd_iff_le (ne_of_gt pos)).mp dgap
  have vhigh : ¬ j+1 ≤ padicValNat 2 (m-n) := fun h =>
    nex ((padicValNat_dvd_iff_le (ne_of_gt pos)).mpr h)
  have bound := Nat.le_of_dvd pos dgap
  change padicValNat 2 (j'-j) = j ∧ j+2^j ≤ j'
  rw [dg]
  omega

#print axioms close_decimal
#print axioms common_invariant
#print axioms close_odd_invariant
#print axioms valuation_gap
end DecimalGrid

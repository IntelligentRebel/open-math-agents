import Mathlib

/-! Complementary Legendre levels of the asymmetric multinomial in OEIS A381161. -/

namespace A381161

private def scaledFloor (q a w : ℤ) : ℤ := ⌊((w * a : ℤ) : ℚ) / q⌋

private theorem complementaryFloors (q a w : ℤ) (hq : 0 < q) :
    scaledFloor q a w + scaledFloor q (q - a) w =
      w - 1 + (if q ∣ w * a then 1 else 0) := by
  let x : ℚ := ((w * a : ℤ) : ℚ) / q
  have hq0 : (q : ℚ) ≠ 0 := by exact_mod_cast ne_of_gt hq
  have h : (((w * (q - a) : ℤ) : ℚ) / q) = (w : ℚ) + -x := by
    dsimp [x]
    push_cast
    field_simp
    ring
  unfold scaledFloor
  rw [h, Int.floor_intCast_add, Int.floor_neg]
  change ⌊x⌋ + (w + -⌈x⌉) = _
  by_cases hd : q ∣ w * a
  · rcases hd with ⟨b, hb⟩
    have hx : x = b := by
      apply (div_eq_iff hq0).2
      exact_mod_cast hb.trans (mul_comm q b)
    simp [show q ∣ w * a from ⟨b, hb⟩, hx]
  · have hxr : x ∉ Set.range (Int.cast : ℤ → ℚ) := by
      rintro ⟨b, hb⟩
      apply hd
      refine ⟨b, ?_⟩
      have hmul := (div_eq_iff hq0).1 hb.symm
      exact_mod_cast hmul.trans (mul_comm (b : ℚ) q)
    rw [(Int.ceil_eq_floor_add_one_iff_notMem x).2 hxr, if_neg hd]
    omega

private theorem odd_cancel_two (q z : ℤ) (ho : Odd q) (h : q ∣ 2 * z) : q ∣ z := by
  rcases ho with ⟨v, hv⟩
  rcases h with ⟨w, hw⟩
  refine ⟨z - v * w, ?_⟩
  calc
    z = (q - 2 * v) * z := by rw [hv]; ring
    _ = q * z - v * (2 * z) := by ring
    _ = q * (z - v * w) := by rw [hw]; ring

/-- Contribution of the level q in Legendre's formula for (10a)!/(a!³(2a)!(5a)!). -/
def legendreLevel (q a : ℤ) : ℤ :=
  scaledFloor q a 10 - 3 * scaledFloor q a 1 - scaledFloor q a 2 - scaledFloor q a 5

/-- Every odd modulus and every nonzero proper residue give exactly four complementary carries. -/
theorem complementaryLevel (q a : ℤ) (hq : 0 < q) (ho : Odd q) (ha : 0 < a) (hal : a < q) :
    legendreLevel q a + legendreLevel q (q - a) = 4 := by
  have h1 : ¬q ∣ 1 * a := by
    simpa using (fun h : q ∣ a => (Int.le_of_dvd ha h).not_gt hal)
  have h2 : ¬q ∣ 2 * a := fun h => h1 (by simpa using odd_cancel_two q a ho h)
  have heq : q ∣ 10 * a ↔ q ∣ 5 * a := by
    constructor
    · intro h
      exact odd_cancel_two q (5 * a) ho (by rwa [show 2 * (5 * a) = 10 * a by ring])
    · intro h
      rw [show 10 * a = 2 * (5 * a) by ring]
      exact dvd_mul_of_dvd_right h 2
  have h_one := complementaryFloors q a 1 hq
  have h_two := complementaryFloors q a 2 hq
  have h_five := complementaryFloors q a 5 hq
  have h_ten := complementaryFloors q a 10 hq
  rw [if_neg h1] at h_one
  rw [if_neg h2] at h_two
  simp only [heq] at h_ten
  unfold legendreLevel
  omega

#print axioms complementaryLevel

end A381161

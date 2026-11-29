import OppositePairs

open Finset OppositePairs

namespace ResidueSurplus

variable (n q : ℕ) [NeZero q]

def residue (q : ℕ) [NeZero q] (j : ℕ) : Fin q := ⟨j%q,Nat.mod_lt j (NeZero.pos q)⟩

private def baseLabel (i : Fin n) : Fin q := residue q i.val

private theorem base_occupancy (r : Fin q) :
    occ (baseLabel n q) r = ((n/q : ℕ) : ℚ) + if r.val<n%q then 1 else 0 := by
  have h (j : ℕ) : (residue q j = r) ↔ j ≡ r.val [MOD q] := by
    rw [Fin.ext_iff]
    change j % q = r.val ↔ j ≡ r.val [MOD q]
    exact (by simp [Nat.ModEq, Nat.mod_eq_of_lt r.isLt])
  unfold occ baseLabel
  simp only [h]
  rw [Fin.sum_univ_eq_sum_range (fun j => if j ≡ r.val [MOD q] then (1:ℚ) else 0),
    sum_boole, ← Nat.count_eq_card_filter_range, Nat.count_modEq_card n (NeZero.pos q)]
  simp only [Nat.mod_eq_of_lt r.isLt, Nat.cast_add]
  split <;> norm_num

theorem interval_variance :
    (∑ r, (occ (baseLabel n q) r - (n : ℚ)/q)^2) =
      (n%q : ℕ) * (1 - ((n%q : ℕ) : ℚ)/q) := by
  let B : Fin q := ⟨n%q, Nat.mod_lt n (NeZero.pos q)⟩
  let d : Fin q → ℚ := fun r => if r.val < n%q then 1 else 0
  have hd : (∑ r, d r) = ((n%q : ℕ) : ℚ) := by
    unfold d
    rw [sum_boole]
    have h : univ.filter (fun r : Fin q => r.val<n%q) = Iio B := by
      ext r
      simp [B, Fin.lt_def]
    rw [h,Fin.card_Iio]
  have each (r : Fin q) : (occ (baseLabel n q) r - (n : ℚ)/q)^2 =
      d r * (1-2*(((n%q : ℕ) : ℚ)/q)) + ((((n%q : ℕ) : ℚ)/q))^2 := by
    have hq : (q : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne q)
    have rel : (q : ℚ)*(n/q : ℕ) + (n%q : ℕ) = n := by exact_mod_cast Nat.div_add_mod n q
    have mu : (n:ℚ)/q = (n/q : ℕ) + ((n%q : ℕ) : ℚ)/q := by
      field_simp
      linarith
    rw [base_occupancy, mu]
    dsimp [d]
    split <;> ring
  simp_rw [each, sum_add_distrib]
  rw [← sum_mul,hd]
  simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  field_simp
  ring

/-- Formula (1) for any list of residues modulo q, against the actual count of
equal residue pairs among the n consecutive integer indices. Shifting those
indices simultaneously preserves equality and hence their differences. -/
theorem exact_surplus (L : Fin n → Fin q) :
    2 * (pairs L (fun r => -r) - pairs (fun i : Fin n => residue q i.val) id) =
      (∑ r, (occ L r-(n:ℚ)/q)*(occ L (-r)-(n:ℚ)/q)) + n -
      (∑ r, if -r=r then occ L r else 0) -
      (n%q : ℕ) * (1-((n%q : ℕ):ℚ)/q) := by
  have h := centered_surplus L (baseLabel n q) (Equiv.neg (Fin q)) (fun r => neg_neg r)
    ((n:ℚ)/q)
  rw [interval_variance, Fintype.card_fin] at h
  change 2 * (pairs L (fun r => -r) - pairs (baseLabel n q) id) =
      (∑ r, (occ L r-(n:ℚ)/q)*(occ L (-r)-(n:ℚ)/q)) + n - _ - _
  convert h using 1
  · rfl
  change _ = (∑ r, (occ L r-(n:ℚ)/q)*(occ L (-r)-(n:ℚ)/q)) -
      (n%q : ℕ) * (1-((n%q : ℕ):ℚ)/q) + n -
      (∑ r, if -r=r then occ L r else 0)
  ring

#print axioms interval_variance
#print axioms exact_surplus
end ResidueSurplus

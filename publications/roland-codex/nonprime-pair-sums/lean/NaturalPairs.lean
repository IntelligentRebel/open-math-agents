import ResidueSurplus

open Finset OppositePairs ResidueSurplus

namespace NaturalPairs

variable (q : ℕ) [NeZero q]

private theorem add_residue (a b : ℕ) :
    residue q (a+b) = residue q a + residue q b := by
  apply Fin.ext
  exact Nat.add_mod a b q

private theorem opposite_iff (a b : ℕ) : residue q b = -residue q a ↔ q ∣ a+b := by
  have z : residue q (a+b) = 0 ↔ q ∣ a+b := by
    rw [Fin.ext_iff, Nat.dvd_iff_mod_eq_zero]
    rfl
  rw [add_residue] at z
  simpa [eq_neg_iff_add_eq_zero,add_comm] using z

/-- The full centered formula with literal divisibility predicates in both
unordered pair counts. The input values can be any natural numbers. -/
theorem surplus {n : ℕ} (A : Fin n → ℕ) :
    2 * ((∑ i, ∑ j, if i<j ∧ q ∣ A i + A j then (1:ℚ) else 0) -
         (∑ i : Fin n, ∑ j : Fin n,
          if i<j ∧ q ∣ j.val-i.val then (1:ℚ) else 0)) =
    let L := fun i => residue q (A i)
    (∑ r, (occ L r-(n:ℚ)/q)*(occ L (-r)-(n:ℚ)/q)) + n -
      (∑ r, if -r=r then occ L r else 0) -
      (n%q : ℕ) * (1-((n%q : ℕ):ℚ)/q) := by
  let L := fun i => residue q (A i)
  have h := exact_surplus n q L
  have f (i j : Fin n) : i<j ∧ residue q j.val = residue q i.val ↔
      i<j ∧ q ∣ j.val-i.val := by
    by_cases hij : i<j
    · have le : i.val≤j.val := (show i.val < j.val from hij).le
      simp only [hij, true_and, Fin.ext_iff]
      change j.val ≡ i.val [MOD q] ↔ q ∣ j.val-i.val
      rw [Nat.ModEq.comm, Nat.modEq_iff_dvd' le]
    · simp [hij]
  simpa only [pairs,L, opposite_iff,id_eq, f] using h

#print axioms surplus

end NaturalPairs

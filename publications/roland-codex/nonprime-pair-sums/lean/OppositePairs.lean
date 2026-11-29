import Mathlib

open Finset

namespace OppositePairs

variable {I R : Type*} [Fintype I] [LinearOrder I] [Fintype R] [DecidableEq R]

/-- Occupancy of a residue class for an indexed family. -/
def occ (L : I → R) (r : R) : ℚ := ∑ i, if L i = r then 1 else 0

/-- Unordered distinct pairs, each counted in increasing order of index. -/
def pairs (L : I → R) (s : R → R) : ℚ :=
  ∑ i, ∑ j, if i < j ∧ L j = s (L i) then 1 else 0

omit [LinearOrder I] in
private theorem weighted (L : I → R) (f : R → ℚ) :
    ∑ r, occ L r * f r = ∑ i, f (L i) := by
  simp only [occ, sum_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  simp [ite_mul, eq_comm]

omit [LinearOrder I] in
private theorem occ_sum (L : I → R) : ∑ r, occ L r = Fintype.card I := by
  simpa using weighted L (fun _ => 1)

/-- Pairing by an involution: ordered cross-products count the diagonals
precisely at fixed residue classes. No restriction on the size of that set. -/
theorem double_count (L : I → R) (s : R → R) (hs : Function.Involutive s) :
    2 * pairs L s = (∑ r, occ L r * occ L (s r)) -
      ∑ r, if s r = r then occ L r else 0 := by
  classical
  have symm (i j : I) : L j = s (L i) ↔ L i = s (L j) := by
    constructor <;> intro h
    · rw [h, hs]
    · rw [h, hs]
  have fixsum : (∑ r, if s r = r then occ L r else 0) =
      ∑ i, if s (L i) = L i then (1 : ℚ) else 0 := by
    simpa [mul_ite] using weighted L (fun r => if s r = r then 1 else 0)
  let v (i j : I) : ℚ := if i<j ∧ L j=s (L i) then 1 else 0
  let d (i j : I) : ℚ := if i=j ∧ s (L i)=L i then 1 else 0
  have split (i j : I) : (if L j=s (L i) then (1:ℚ) else 0) =
      v i j + v j i + d i j := by
    rcases lt_trichotomy i j with hij | rfl | hji
    · simp [v,d,hij,not_lt_of_gt hij,ne_of_lt hij]
    · simp [v,d,eq_comm]
    · simp [v,d,hji,not_lt_of_gt hji,ne_of_gt hji,symm i j]
  have diag (i : I) : ∑ j, d i j = if s (L i)=L i then (1:ℚ) else 0 := by
    by_cases h : s (L i)=L i <;> simp [d,h]
  rw [weighted L (fun r => occ L (s r)), fixsum]
  unfold occ
  simp only [split, sum_add_distrib, diag]
  have reverse : (∑ i, ∑ j, v j i) = ∑ i, ∑ j, v i j := sum_comm
  rw [reverse]
  change 2 * (∑ i, ∑ j, v i j) = _
  ring

/-- Exact centered surplus against equal-class pairs in another labeling of
the same index set. With the balanced label on an interval its second moment
is the usual remainder term u(1-u/q). -/
theorem centered_surplus (L B : I → R) (s : Equiv.Perm R)
    (hs : Function.Involutive s) (μ : ℚ) :
    2 * (pairs L s - pairs B id) =
      (∑ r, (occ L r-μ)*(occ L (s r)-μ)) -
      (∑ r, (occ B r-μ)^2) + Fintype.card I -
      (∑ r, if s r=r then occ L r else 0) := by
  have h := double_count L s hs
  have h' := double_count B id (fun _ => rfl)
  have reindex : (∑ r, occ L (s r)) = ∑ r, occ L r := Equiv.sum_comp s _
  simp only [id_eq, if_true, occ_sum] at h'
  simp only [sub_mul, mul_sub, sub_sq, sum_sub_distrib, sum_add_distrib,
    ← sum_mul, ← mul_sum, reindex, occ_sum]
  simp only [sq] at *
  simp only [sum_const, card_univ, nsmul_eq_mul]
  linear_combination h-h'

#print axioms double_count
#print axioms centered_surplus

end OppositePairs

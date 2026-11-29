import ExactGaps
import OddGaps
import EvenGaps
import BoundaryGaps
import Ramanujan

namespace Bala215594

/-- The ordinary kth partial denominator after the integer part, for k ≥ 1.
Using the Mathlib optional stream records a genuine digit even if a rational
continued fraction terminates later. -/
noncomputable def partialDen (m k : ℕ) : Option ℝ :=
  ((GenContFract.of (generatingValue ((2*(m:ℝ))⁻¹))).s.get? (k-1)).map (·.b)

theorem read_good {m : ℕ} {ds : List ℕ} (hm : 1 ≤ m)
    (hs : ∀ n ∈ ds.tail, 0 < n) (hg : Good (2*(m:ℝ)) ds)
    {j : ℕ} (hj : j+1 < ds.length) :
    partialDen m (j+1) = some (ds[j+1] : ℝ) := by
  obtain ⟨hS,hU,hK,hKs,hL,hR⟩ := hg
  have hx : (2:ℝ) ≤ 2*m := by exact_mod_cast (show 2 ≤ 2*m by omega)
  have h := generatingValue_in_cylinder (2*m) _ _ _ _ hx hK hKs hS hU hL hR
  have r := PrefixCylinder.partial_quotient_of_between hs hK hKs (Or.inl h) j hj
  simpa [partialDen] using congrArg (Option.map (GenContFract.Pair.b (α := ℝ))) r

theorem first_formulas (m : ℕ) (hm : 2 ≤ m) :
    partialDen m 4 = some (2*(m:ℝ)^2-1) ∧
    partialDen m 11 = some (2*((m:ℝ)^2+m)) ∧
    partialDen m 12 = some (2*(8*(m:ℝ)^3-8*(m:ℝ)^2+6*m-3)) := by
  obtain ⟨u,rfl⟩ : ∃ u : ℕ, m=u+2 := ⟨m-2,by omega⟩
  have hg : Good (2*((u+2:ℕ):ℝ)) (prefix12 u) := by exact_mod_cast good_prefix12 u
  have hs : ∀ n ∈ (prefix12 u).tail, 0<n := by
    simp [prefix12]
  have getDigit := @read_good (u+2) (prefix12 u) (by omega) hs hg
  refine ⟨?_,?_,?_⟩
  · convert getDigit (j:=3) (by simp [prefix12]) using 1
    simp [prefix12]
    ring
  · convert getDigit (j:=10) (by simp [prefix12]) using 1
    simp [prefix12]
    ring
  · convert getDigit (j:=11) (by simp [prefix12]) using 1
    simp [prefix12]
    ring

theorem odd_sixteenth (u : ℕ) : partialDen (2*u+3) 16 = some 1 := by
  have hg : Good (2*((2*u+3:ℕ):ℝ)) (odd16 u) := by exact_mod_cast good_odd16 u
  have hs : ∀ n ∈ (odd16 u).tail, 0<n := by simp [odd16,prefix12]
  simpa [odd16,prefix12] using
    read_good (by omega : 1 ≤ 2*u+3) hs hg (j:=15) (by simp [odd16,prefix12])

theorem even_sixteenth (u : ℕ) : partialDen (2*u+6) 16 = some ((u:ℝ)+1) := by
  have hg : Good (2*((2*u+6:ℕ):ℝ)) (even16 u) := by exact_mod_cast good_even16 u
  have hs : ∀ n ∈ (even16 u).tail, 0<n := by simp [even16,prefix12]
  simpa [even16,prefix12] using
    read_good (by omega : 1 ≤ 2*u+6) hs hg (j:=15) (by simp [even16,prefix12])

/-- The two constituent polynomials with their common starting point. -/
theorem sixteenth_formula (m : ℕ) (hm : 5 ≤ m) :
    partialDen m 16 = some (if m % 2 = 0 then (m:ℝ)/2 - 2 else 1) := by
  by_cases h : m % 2 = 0
  · rw [if_pos h]
    obtain ⟨u,rfl⟩ : ∃ u : ℕ, m=2*u+6 := ⟨(m-6)/2,by omega⟩
    rw [even_sixteenth]
    congr 1
    push_cast
    ring
  · rw [if_neg h]
    obtain ⟨u,rfl⟩ : ∃ u : ℕ, m=2*u+3 := ⟨(m-3)/2,by omega⟩
    exact odd_sixteenth u

theorem boundary_four : partialDen 4 16 = some 161 := by
  have hs : ∀ n ∈ boundary4.tail, 0<n := by norm_num [boundary4,prefix12]
  simpa [boundary4,prefix12] using
    read_good (by decide : 1≤4) hs (by exact_mod_cast good_m4) (j:=15)
      (by decide : 15+1 < boundary4.length)

theorem boundary_one : partialDen 1 4 = some 9 ∧ partialDen 1 11 = some 3 ∧
    partialDen 1 12 = some 4 := by
  have hs : ∀ n ∈ boundary1.tail, 0<n := by norm_num [boundary1]
  have hg : Good (2*((1:ℕ):ℝ)) boundary1 := by simpa using good_m1
  have getDigit := @read_good 1 boundary1 (by decide) hs hg
  exact ⟨by simpa [boundary1] using getDigit (j:=3) (by decide),
    by simpa [boundary1] using getDigit (j:=10) (by decide),
    by simpa [boundary1] using getDigit (j:=11) (by decide)⟩

theorem boundary_two : partialDen 2 16 = some 48 := by
  have hs : ∀ n ∈ boundary2.tail, 0<n := by norm_num [boundary2,prefix12]
  simpa [boundary2,prefix12] using
    read_good (by decide : 1≤2) hs (by exact_mod_cast good_m2) (j:=15)
      (by decide : 15+1 < boundary2.length)

#check @first_formulas
#check @sixteenth_formula
#check @boundary_one
#check @boundary_two
#check @boundary_four

#print axioms first_formulas
#print axioms odd_sixteenth
#print axioms even_sixteenth
#print axioms sixteenth_formula
#print axioms boundary_one
#print axioms boundary_two
#print axioms boundary_four
end Bala215594

import Mathlib

open Finset Filter Topology

namespace HardinBoundary

/-- A uniform majorant for the positive-core binomial appearing in the square count.
The power of two is kept on the left so that the statement uses exact integers. -/
theorem kernel_bound {T a b : ℕ} (ha : a ≤ T) (hb : b ≤ T) :
    2^(a+b) * (2*T-(a+b)).choose (T-a) ≤
      (a+b+1) * (2*T).choose T := by
  let s := a+b
  let d := 2*T-s
  have hd : s+d = 2*T := by dsimp [d, s]; omega
  have centers : s/2 + (d+1)/2 = T := by dsimp [d, s]; omega
  have odd_center : d.choose ((d+1)/2) = d.choose (d/2) := by
    have hd' : (d+1)/2 = d-d/2 := by omega
    rw [hd', Nat.choose_symm (by omega)]
  have peak : s.choose (s/2) * d.choose (d/2) ≤ (2*T).choose T := by
    rw [← odd_center, ← hd, Nat.add_choose_eq s d T]
    exact Finset.single_le_sum (f := fun p : ℕ × ℕ => s.choose p.1 * d.choose p.2)
      (fun p _ => Nat.zero_le _) (show (s/2,(d+1)/2) ∈ Finset.HasAntidiagonal.antidiagonal T from
        Finset.HasAntidiagonal.mem_antidiagonal.mpr centers)
  have mean : 2^s ≤ (s+1) * s.choose (s/2) := by
    calc
      2^s = ∑ j ∈ range (s+1), s.choose j := (Nat.sum_range_choose s).symm
      _ ≤ ∑ _j ∈ range (s+1), s.choose (s/2) :=
        Finset.sum_le_sum fun j _ => Nat.choose_le_middle j s
      _ = _ := by simp
  change 2^s * d.choose (T-a) ≤ (s+1) * (2*T).choose T
  calc
    _ ≤ ((s+1)*s.choose (s/2)) * d.choose (d/2) :=
      Nat.mul_le_mul mean (Nat.choose_le_middle (T-a) d)
    _ = (s+1) * (s.choose (s/2) * d.choose (d/2)) := Nat.mul_assoc _ _ _
    _ ≤ _ := Nat.mul_le_mul_left _ peak

/-- The tail after a finite cutoff for the geometric series with cubic edge weights. -/
theorem edge_partial (k : ℕ) :
    (∑ j ∈ range k, ((j : ℝ)+1)^3 * (1/2 : ℝ)^j) =
      52 - (2*(k:ℝ)^3 + 12*(k:ℝ)^2 + 36*(k:ℝ) + 52) * (1/2 : ℝ)^k := by
  induction k with
  | zero => norm_num
  | succ k ih =>
    rw [sum_range_succ, ih, pow_succ]
    push_cast
    ring

private theorem edge_limit :
    Tendsto (fun k : ℕ => ∑ j ∈ range k, ((j : ℝ)+1)^3 * (1/2 : ℝ)^j)
      atTop (𝓝 52) := by
  have decay (d : ℕ) := tendsto_pow_const_mul_const_pow_of_lt_one d
    (r := (1/2 : ℝ)) (by norm_num) (by norm_num)
  have h0 := decay 0
  have h1 := decay 1
  simp only [pow_zero, one_mul] at h0
  simp only [pow_one] at h1
  have h := (tendsto_const_nhds (x := (52 : ℝ))).sub
    (((((decay 3).const_mul 2).add ((decay 2).const_mul 12)).add
      (h1.const_mul 36)).add (h0.const_mul 52))
  simp only [mul_zero, add_zero, sub_zero] at h
  convert h using 1
  ext k
  rw [edge_partial]
  ring

/-- On finite rectangular cutoffs tending to infinity in both coordinates, the
two boundary weights have total limiting mass 2704. -/
theorem two_edges {ι : Type*} {l : Filter ι} {U V : ι → ℕ}
    (hu : Tendsto U l atTop) (hv : Tendsto V l atTop) :
    Tendsto (fun i => ∑ a ∈ range (U i), ∑ b ∈ range (V i),
      (((a : ℝ)+1)^3 * ((b : ℝ)+1)^3) * (1/2 : ℝ)^(a+b)) l (𝓝 (2704 : ℝ)) := by
  have h := (edge_limit.comp hu).mul (edge_limit.comp hv)
  norm_num at h
  convert h using 1
  ext i
  rw [sum_mul]
  simp only [mul_sum, pow_add]
  exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring

#print axioms kernel_bound
#print axioms edge_partial
#print axioms two_edges

end HardinBoundary

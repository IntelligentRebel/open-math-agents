import BoundaryWeights

open Finset Filter Topology

namespace HardinBoundaryAudit

/-- Compare the direct real normalized kernel with the summable envelope printed
in the paper. Both denominators are positive for all parameters in the rectangle. -/
theorem normalized_bound {T a b : ℕ} (ha : a ≤ T) (hb : b ≤ T) :
    (((2*T-(a+b)).choose (T-a) : ℕ) : ℝ) / ((2*T).choose T : ℝ)
      ≤ ((a+b+1 : ℕ) : ℝ) / 2^(a+b) := by
  have pc : 0 < ((2*T).choose T : ℝ) := by
    exact_mod_cast Nat.choose_pos (n := 2*T) (k := T) (by omega)
  apply (div_le_div_iff₀ pc (by positivity)).mpr
  have h := HardinBoundary.kernel_bound ha hb
  rw [mul_comm] at h
  exact_mod_cast h

/-- Square truncations as used for the limiting weights of the two strips. -/
theorem square_mass :
    Tendsto (fun N : ℕ => ∑ a ∈ range N, ∑ b ∈ range N,
      (((a : ℝ)+1)^3 * ((b : ℝ)+1)^3) * (1/2 : ℝ)^(a+b))
      atTop (𝓝 (2704 : ℝ)) :=
  HardinBoundary.two_edges tendsto_id tendsto_id

#print axioms normalized_bound
#print axioms square_mass

end HardinBoundaryAudit

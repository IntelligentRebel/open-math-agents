import DensityCount
import MertensWindow

open Filter Finset
open scoped Topology

namespace Funnel
open OMA.S_oeis_a372368

open Classical in
/-- Among the integers from 1 to N, count each value that occurs at a positive
index of the original Funnel sequence exactly once. The lower natural density
of this range is at least log 2. -/
theorem lower_density_range :
    Real.log 2 ≤ liminf (fun N : ℕ ↦
      (((Finset.Icc 1 N).filter (fun x => ∃ j : ℕ, 1 ≤ j ∧ a j = x)).card : ℝ) / N)
      atTop :=
  density_of_harmonic_limit FunnelDensity.primeWindow_tendsto_log_two

#print axioms lower_density_range
end Funnel

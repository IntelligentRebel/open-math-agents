import ExactGaps

set_option maxRecDepth 10000
set_option maxHeartbeats 9000000

namespace Bala215594

theorem good_even16 (u : ℕ) : Good (2*(2*(u:ℝ)+6)) (even16 u) := by
  simp only [Good, even16, prefix12, List.cons_append, List.nil_append, PrefixCylinder.coeffs, center]
  push_cast
  constructor
  · ring_nf
    positivity
  constructor
  · ring_nf
    positivity
  constructor
  · positivity
  constructor
  · positivity
  constructor <;> ring_nf <;> positivity

#print axioms good_even16
end Bala215594

import ThetaTail
import PrefixCylinder
import Mathlib.Tactic

set_option maxRecDepth 10000
set_option maxHeartbeats 9000000

namespace Bala215594

/-- The OEIS prefix, encoded with r = m-2 to avoid truncated natural subtraction. -/
def prefix12 (r : ℕ) : List ℕ :=
  [0, 1, r+1, 2, 2*r^2+8*r+7, 1, 1, r+1, 4*r+10, r+1,
   2, 2*r^2+10*r+12, 16*r^3+80*r^2+140*r+82]

def odd16 (u : ℕ) := prefix12 (2*u+1) ++ [u+1,1,1,1]
def even16 (u : ℕ) := prefix12 (2*u+4) ++ [u+3,7,1,u+1]

/-- Strict certificate signs for the signed-over-unsigned theta ratio. -/
def Good (x : ℝ) (ds : List ℕ) : Prop :=
  let n := center (-1) x
  let q := center 1 x
  let h := PrefixCylinder.coeffs ds
  0 < n-1 ∧ 0 < q-1 ∧ 0 < h.c ∧ 0 < h.c+h.d ∧
    0 < (n-1)*h.c - (q+1)*h.a ∧
    0 < (q-1)*(h.a+h.b) - (n+1)*(h.c+h.d)

theorem good_prefix12 (u : ℕ) : Good (2*((u:ℝ)+2)) (prefix12 u) := by
  simp only [Good, prefix12, PrefixCylinder.coeffs, center]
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

#print axioms good_prefix12
end Bala215594

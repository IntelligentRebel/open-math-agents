import ExactGaps

namespace Bala215594

def boundary1 : List ℕ := [0,3,1,1,9,4,7,2,16,1,2,3,4]
def boundary2 := prefix12 0 ++ [1,6,1,48]
def boundary4 := prefix12 2 ++ [2,7,2,161]

set_option maxRecDepth 10000
set_option maxHeartbeats 2500000

theorem good_m1 : Good 2 boundary1 := by
  norm_num [Good, boundary1, center, PrefixCylinder.coeffs]

theorem good_m2 : Good 4 boundary2 := by
  norm_num [Good, boundary2, prefix12, center, PrefixCylinder.coeffs]

theorem good_m4 : Good 8 boundary4 := by
  norm_num [Good, boundary4, prefix12, center, PrefixCylinder.coeffs]

#print axioms good_m1
#print axioms good_m2
#print axioms good_m4
end Bala215594

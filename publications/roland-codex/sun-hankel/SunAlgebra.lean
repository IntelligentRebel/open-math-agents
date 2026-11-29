import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

namespace SunAlgebra
open Matrix
variable {K : Type*} [Field K] {n : Type*} [Fintype n] [DecidableEq n]

/-- In odd dimension an involution taking a form to its negative forces singularity. -/
theorem odd_antisymmetry (H V : Matrix n n K) (hchar : (2 : K) ≠ 0)
    (hodd : Odd (Fintype.card n)) (hsquare : V*V = 1)
    (haction : V.transpose * H * V = -H) : H.det = 0 := by
  have hs := congrArg Matrix.det hsquare
  have ha := congrArg Matrix.det haction
  simp only [det_mul, det_one] at hs
  simp only [det_mul, det_transpose, det_neg, hodd.neg_one_pow, neg_one_mul] at ha
  have h : (2:K) * H.det = 0 := by linear_combination ha - H.det * hs
  exact (mul_eq_zero.mp h).resolve_left hchar

/-- The alternating form on the half-dimensional eigenspace is singular in odd dimension. -/
theorem odd_skew (C : Matrix n n K) (hchar : (2:K) ≠ 0) (hodd : Odd (Fintype.card n))
    (hskew : C.transpose = -C) : C.det = 0 := by
  have h := congrArg Matrix.det hskew
  simp only [det_transpose, det_neg, hodd.neg_one_pow, neg_one_mul] at h
  have hh : (2:K)*C.det = 0 := by linear_combination h
  exact (mul_eq_zero.mp hh).resolve_left hchar

section RingIdentities
variable {R : Type*} [CommRing R]

def cubic (z : R) := z*(z^2+11*z-1)
def derivCubic (z : R) := 3*z^2+22*z-1

/-- Cleared numerators in the pullback of the differential equation by
the Möbius transformation with numerator N, denominator D and determinant t.
Both transformations in Sun's proof have bottom-left entry one. -/
def covariance (z N D t : R) : Prop :=
  cubic z*t^2 = D*N*(N^2+11*N*D-D^2) ∧
  t*(-4*cubic z+derivCubic z*D) = D*(3*N^2+22*N*D-D^2) ∧
  2*cubic z-derivCubic z*D+(z+3)*D^2 = (N+3*D)*D

theorem covariance_J (z : R) : covariance z (-1) z 1 := by
  unfold covariance cubic derivCubic
  exact ⟨by ring, by ring, by ring⟩

theorem covariance_M (z v : R) (hv : v^2+11*v-1=0) :
    covariance z (v*z+1) (z-v) (-1-v^2) := by
  unfold covariance cubic derivCubic
  refine ⟨?_, ?_, ?_⟩
  · linear_combination -(-2*v*z+z^2-1)*(v*z^2-v+2*z)*hv
  · linear_combination -2*(-3*v*z^2+v+z^3-3*z)*hv
  · linear_combination 2*z*hv

def quartic (v x : R) := x*(x^3*v^2+2*x^2*v^2-2*x^2*v+x*v^2-6*x*v+x-4*v)
def quad (v a x : R) := v^2*x*(x-4-8*a)

/-- The singular-fibre parameter a=(1+sqrt(5))/2; here v=5a-8.
The last identity is 5 Q(a) = det M, with no division in the statement. -/
theorem singular_fibre (x a : R) (ha : a^2-a-1=0) :
    let v := 5*a-8
    v^2+11*v-1=0 ∧ quartic v x = (x-a)^2*quad v a x ∧
      5*quad v a a = -(1+v^2) := by
  dsimp only
  refine ⟨?_, ?_, ?_⟩
  · linear_combination 25*ha
  · unfold quartic quad
    linear_combination x*(200*a^3-425*a^2*x-340*a^2+250*a*x^2+735*a*x+52*a-
                            400*x^2-113*x-32)*ha
  · unfold quad
    linear_combination -5*(175*a^2-285*a+13)*ha

end RingIdentities
#print axioms covariance_J
#print axioms covariance_M
#print axioms singular_fibre
#print axioms odd_antisymmetry
#print axioms odd_skew
end SunAlgebra

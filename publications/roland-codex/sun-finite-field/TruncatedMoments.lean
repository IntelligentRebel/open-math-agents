import CentralQuadratic
open Polynomial Finset

namespace SunQuadratic

variable {R : Type*} [CommRing R]

noncomputable def xy : R[X][X] := C (X : R[X])*X

noncomputable def diagonal (f : R[X][X]) (n : ℕ) : R := (f.coeff n).coeff n

private theorem diagonal_shift (f : R[X][X]) (n k : ℕ) :
    diagonal (xy^k*f) (n+k) = diagonal f n := by
  unfold diagonal xy
  rw [mul_pow, ← C_pow, mul_assoc, coeff_C_mul, coeff_X_pow_mul, coeff_X_pow_mul]

private theorem diagonal_const (z : R) (f : R[X][X]) (n : ℕ) :
    diagonal (C (C z)*f) n = z*diagonal f n := by
  simp [diagonal, coeff_C_mul]

private theorem diagonal_sum {ι : Type*} (s : Finset ι) (f : ι → R[X][X]) (n : ℕ) :
    diagonal (∑ i ∈ s, f i) n = ∑ i ∈ s, diagonal (f i) n := by
  simp only [diagonal, finsetSum_coeff]

/-- The diagonal of a power recovers the truncated generating polynomial of
the diagonal moments of B, with all powers of the parameter included. -/
theorem truncated_moments {p : ℕ} [Fact p.Prime] [CharP R p] (z : R) (B : R[X][X]) :
    diagonal ((xy-C (C z)*B)^(p-1)) (p-1) =
    ∑ n ∈ range p, diagonal (B^n) n * z^n := by
  have hp := (Fact.out : p.Prime).two_le
  rw [show xy-C (C z)*B = C (C (-z))*B+xy by simp; ring, add_pow, diagonal_sum,
      show p-1+1=p by omega]
  apply sum_congr rfl
  intro n hn
  have hn' := mem_range.mp hn
  have he : (C (C (-z))*B)^n*xy^(p-1-n)*(((p-1).choose n):R[X][X]) =
      C (C (((p-1).choose n : R)*(-z)^n))*(xy^(p-1-n)*B^n) := by
    simp only [mul_pow, map_mul, map_pow, map_natCast]
    ring
  have hshift := diagonal_shift (B^n) n (p-1-n)
  rw [show n+(p-1-n)=p-1 by omega] at hshift
  rw [he, diagonal_const, hshift, choose_pred n hn', ← mul_pow]
  simp [mul_comm]

private noncomputable def franelProduct : R[X][X] :=
  (1+C (X : R[X]))*(1+X)*(1+xy)

private theorem franel_diagonal (n : ℕ) :
    diagonal ((franelProduct : R[X][X])^n) n = ∑ i ∈ range (n+1), (n.choose i : R)^3 := by
  let V : R[X][X] := C ((1+X : R[X])^n)*(1+X)^n
  have hp : (franelProduct : R[X][X])^n = (xy+1)^n*V := by
    simp only [franelProduct, V, mul_pow, map_pow, map_add, map_one]
    rw [add_comm xy 1]
    ring
  rw [hp, add_pow, Finset.sum_mul, diagonal_sum]
  apply sum_congr rfl
  intro i hi
  have hi' := mem_range.mp hi
  have he : xy^i*(1:R[X][X])^(n-i)*(n.choose i : R[X][X])*V =
    C (C (n.choose i:R))*(xy^i*V) := by simp only [one_pow, mul_one, map_natCast]; ring
  have hshift := diagonal_shift V (n-i) i
  rw [Nat.sub_add_cancel (by omega : i ≤ n)] at hshift
  rw [he, diagonal_const, hshift]
  simp only [V, diagonal, coeff_C_mul, coeff_one_add_X_pow, ← C_eq_natCast, coeff_mul_C]
  rw [Nat.choose_symm (by omega : i ≤ n)]
  ring

/-- Direct evaluation of the actual truncated generating polynomial of the
Franel numbers (sum of cubes of binomial coefficients) at -1. -/
theorem franel_special_value {p : ℕ} [Fact p.Prime] [CharP R p] [IsDomain R] (hp2 : 2 < p) :
    (∑ n ∈ range p, (∑ i ∈ range (n+1), (n.choose i : R)^3)*(-1)^n) =
    (-3:R)^((p-1)/2) := by
  simp_rw [← franel_diagonal]
  rw [← truncated_moments]
  have he : xy-C (C (-1:R)) * franelProduct = franelCurve (X : R[X]) := by
    simp [franelProduct, franelCurve, xy]
    ring
  rw [he]
  exact franel_double_extraction hp2

private noncomputable def aperyProduct : R[X][X] :=
  (1+C (X : R[X]))*(1+X)*(1+C X+X)

/-- Direct extraction of the Apéry numbers attached to ζ(2). -/
private theorem apery_diagonal (n : ℕ) :
    diagonal ((aperyProduct : R[X][X])^n) n =
      ∑ k ∈ range (n+1), (n.choose k : R)^2 * ((n+k).choose k : R) := by
  let A : R[X] := 1+X
  have hp : (aperyProduct : R[X][X])^n = C (A^n) * ((1+X)^n*(X+C A)^n) := by
    dsimp [aperyProduct, A]
    simp only [mul_pow, map_add, map_pow, map_one]
    rw [add_comm X (1+C X)]
    ring
  have inner : (((1+X)^n*(X+C A)^n : R[X][X]).coeff n) =
      ∑ k ∈ range (n+1), ((1+X)^n : R[X][X]).coeff k * ((X+C A)^n).coeff (n-k) := by
    rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  unfold diagonal
  rw [hp, coeff_C_mul, inner, Finset.mul_sum, finsetSum_coeff]
  apply sum_congr rfl
  intro k hk
  have hk' := mem_range.mp hk
  simp only [coeff_one_add_X_pow, coeff_X_add_C_pow]
  rw [show n-(n-k)=k by omega, Nat.choose_symm (by omega : k ≤ n)]
  have he : A^n*((n.choose k:R[X])*(A^k*(n.choose k:R[X]))) =
      C ((n.choose k:R)^2)*A^(n+k) := by
    rw [pow_add, map_pow, map_natCast]
    ring
  rw [he, coeff_C_mul]
  dsimp [A]
  rw [coeff_one_add_X_pow, ← Nat.choose_symm_add]

/-- Evaluation of the actual truncated Apéry sum at its singular parameter,
in a form meaningful throughout odd characteristic. -/
theorem apery_special_value {p : ℕ} [Fact p.Prime] [CharP R p] [IsDomain R]
    (hp2 : 2 < p) (a : R) (ha : a^2-a-1=0) :
    let v := 5*a-8
    let m := (p-1)/2
    5^m * (∑ n ∈ range p, (∑ k ∈ range (n+1),
      (n.choose k : R)^2*((n+k).choose k : R))*v^n) = (-(1+v^2))^m := by
  let v := 5*a-8
  simp only
  simp_rw [← apery_diagonal]
  rw [← truncated_moments]
  have he : xy-C (C v)*aperyProduct = aperyCurve (X : R[X]) (C v) := by
    unfold xy aperyProduct aperyCurve
    ring
  rw [he]
  exact apery_double_extraction hp2 a ha

/-- Field version at either root of v²+11v−1=0, using exactly the
binomial definition in Sun's Apéry determinant. -/
theorem apery_at_root {K : Type*} [Field K] {p : ℕ} [Fact p.Prime] [CharP K p]
    (hp2 : 2 < p) (hp5 : p ≠ 5) (v : K) (hv : v^2+11*v=1) :
    (∑ n ∈ range p, (∑ k ∈ range (n+1),
      (n.choose k : K)^2*((n+k).choose k : K))*v^n) =
    (-(1+v^2)/5)^((p-1)/2) := by
  have h5 : (5:K) ≠ 0 := by
    change (↑(5:ℕ) : K) ≠ 0
    rw [ne_eq, CharP.cast_eq_zero_iff K p]
    rintro h
    exact hp5 ((Nat.prime_dvd_prime_iff_eq (Fact.out : p.Prime) (by decide)).mp h)
  let a := (v+8)/5
  have ha : a^2-a-1=0 := by
    dsimp [a]
    field_simp
    linear_combination hv
  have he : 5*a-8=v := by dsimp [a]; field_simp; ring
  have h := apery_special_value hp2 a ha
  dsimp only at h
  rw [he] at h
  rw [div_pow, eq_div_iff (pow_ne_zero _ h5), mul_comm]
  exact h

#print axioms apery_at_root
#print axioms truncated_moments
#print axioms franel_special_value
#print axioms apery_special_value

end SunQuadratic

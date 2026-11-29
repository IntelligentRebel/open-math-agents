import Mathlib
import SunAlgebra

open Polynomial
namespace SunQuadratic

variable {R : Type*} [CommRing R] {p : ℕ} [Fact p.Prime] [CharP R p]

/-- Translation fixes the middle coefficient throughout this full degree window. -/
theorem middle_translate (t : R) (f : R[X]) (hf : f.natDegree ≤ 2*(p-1)) :
    (taylor t f).coeff (p-1) = f.coeff (p-1) := by
  have hp := (Fact.out : p.Prime).two_le
  have hd : hasseDeriv (p-1) f = C (f.coeff (p-1)) := by
    ext n
    rw [hasseDeriv_coeff]
    by_cases hn : n=0
    · subst n
      simp
    · rw [coeff_C_of_ne_zero hn]
      by_cases h : n+(p-1) ≤ f.natDegree
      · have hdiv := (Fact.out : p.Prime).dvd_choose (a := p-1) (b := n+(p-1))
                          (by omega) (by omega) (by omega)
        rw [(CharP.cast_eq_zero_iff R p _).2 hdiv, zero_mul]
      · rw [coeff_eq_zero_of_natDegree_lt (by omega), mul_zero]
  rw [taylor_coeff, hd, eval_C]

/-- Pascal's row immediately below p in characteristic p. -/
theorem choose_pred (k : ℕ) (hk : k < p) : ((p-1).choose k : R) = (-1)^k := by
  have hp := (Fact.out : p.Prime).two_le
  induction k with
  | zero => simp
  | succ k ih =>
    have hdiv := (Fact.out : p.Prime).dvd_choose_self (k := k+1) (by omega) hk
    have hz : ((p.choose (k+1)):R) = 0 := (CharP.cast_eq_zero_iff R p _).2 hdiv
    have he : p.choose (k+1) = (p-1).choose k+(p-1).choose (k+1) := by
      convert Nat.choose_succ_succ (p-1) k using 1
      congr 1
      omega
    rw [he, Nat.cast_add, ih (by omega)] at hz
    rw [pow_succ]
    linear_combination hz

private theorem even_binomial (r : R) (m : ℕ) (hm : 2*m=p-1) :
    (((X^2 + C r : R[X])^(2*m)).coeff (2*m)) = r^m * (-1)^m := by
  have hp := (Fact.out : p.Prime).two_le
  have he : expand R 2 ((X + C r)^(2*m)) = (X^2 + C r)^(2*m) := by simp
  rw [← he, coeff_expand_mul' (by decide), coeff_X_add_C_pow]
  rw [show 2*m-m=m by omega, hm, choose_pred m (by omega)]

private theorem central_field {K : Type*} [Field K] [CharP K p] (hp2 : 2 < p) (a b c : K) :
    (((C a * X^2 + C b * X + C c : K[X])^(p-1)).coeff (p-1)) =
    (b^2 - 4*a*c)^((p-1)/2) := by
  let m := (p-1)/2
  have hodd := (Fact.out : p.Prime).odd_of_ne_two (by omega)
  obtain ⟨s,hs⟩ := hodd
  have hm : 2*m = p-1 := by dsimp [m]; omega
  have htwo : (2:K) ≠ 0 := by
    change (↑(2:ℕ) : K) ≠ 0
    rw [ne_eq, CharP.cast_eq_zero_iff K p]
    exact Nat.not_dvd_of_pos_of_lt (by decide) hp2
  change _ = _^m
  by_cases ha : a=0
  · subst a
    simp only [map_zero, zero_mul, zero_add, mul_zero, sub_zero]
    have hd : (C b * X + C c : K[X]).natDegree ≤ 1 := by compute_degree
    have he := coeff_pow_of_natDegree_le (m := p-1) hd
    simpa [coeff_C_mul, coeff_X, ← pow_mul, hm] using he
  let t := b/(2*a)
  let r := c/a-t^2
  let g := C a * (X^2+C r : K[X])
  have ht : 2*a*t=b := by dsimp [t]; field_simp
  have hr : a*(t^2+r)=c := by dsimp [r]; field_simp; ring
  have hform : taylor t g = C a*X^2 + C b*X + C c := by
    dsimp [g]
    simp only [taylor_mul, map_add, taylor_C, taylor_X_pow]
    rw [← ht, ← hr]
    simp only [map_mul, map_add, map_pow, map_ofNat]
    ring
  have hdg : g.natDegree ≤ 2 := by dsimp [g]; compute_degree
  have hdeg := natDegree_pow_le_of_le (p-1) hdg
  rw [← hform, ← taylor_pow, middle_translate t _ (by simpa [Nat.mul_comm] using hdeg)]
  dsimp only [g]
  rw [mul_pow, ← C_pow, coeff_C_mul, ← hm, even_binomial r m hm]
  have htwoP : (2:K)^p=2 := by
    simpa only [one_add_one_eq_two, one_pow] using (add_pow_char (1:K) 1 p)
  have hfour : (4:K)^m=1 := by
    apply mul_right_cancel₀ htwo
    rw [one_mul, show (4:K)=(2:K)^2 by ring, ← pow_mul, hm,
        ← pow_succ, show p-1+1=p by omega, htwoP]
  have hdisc : b^2-4*a*c = 4*(a^2*r*(-1)) := by
    rw [← ht, ← hr]
    ring
  rw [hdisc, mul_pow, hfour, one_mul, mul_pow, mul_pow, ← pow_mul]
  ring

/-- The middle coefficient of a quadratic to the power p−1. The domain can itself
be a polynomial ring, as required before the second coefficient extraction. -/
theorem central_quadratic [IsDomain R] (hp2 : 2 < p) (a b c : R) :
    (((C a * X^2 + C b * X + C c : R[X])^(p-1)).coeff (p-1)) =
    (b^2 - 4*a*c)^((p-1)/2) := by
  let K := FractionRing R
  let φ := algebraMap R K
  let : CharP K p := IsFractionRing.charP_of_isFractionRing R p
  apply IsFractionRing.injective R K
  change φ _ = φ _
  rw [← coeff_map]
  simp only [Polynomial.map_pow, Polynomial.map_add, Polynomial.map_mul, map_C, map_X,
    map_sub, map_pow, map_mul, map_ofNat]
  exact central_field hp2 (φ a) (φ b) (φ c)

/-- First coefficient extraction on the Apéry curve in its original coordinates. -/
theorem apery_extraction [IsDomain R] (hp2 : 2 < p) (x z : R) :
    (((C x*X-C z*(1+C x)*(1+X)*(1+C x+X) : R[X])^(p-1)).coeff (p-1)) =
    (x*(x^3*z^2+2*x^2*z^2-2*x^2*z+x*z^2-6*x*z+x-4*z))^((p-1)/2) := by
  let a := -z*(1+x)
  let b := x-z*(1+x)*(2+x)
  let c := -z*(1+x)^2
  have h : C x*X-C z*(1+C x)*(1+X)*(1+C x+X) =
      C a*X^2+C b*X+C c := by
    dsimp [a,b,c]; simp only [map_neg, map_sub, map_mul, map_add, map_pow, map_one, map_ofNat]; ring
  rw [h, central_quadratic hp2]
  congr 1
  dsimp [a,b,c]
  ring

/-- The inner extraction at the Franel fibre z=−1. -/
theorem franel_extraction [IsDomain R] (hp2 : 2 < p) (x : R) :
    (((C x*X+(1+C x)*(1+X)*(1+C x*X) : R[X])^(p-1)).coeff (p-1)) =
    (x^2+x+1)^(p-1) := by
  let a := x*(1+x)
  let b := x+(1+x)^2
  let c := 1+x
  have h : C x*X+(1+C x)*(1+X)*(1+C x*X) = C a*X^2+C b*X+C c := by
    dsimp [a,b,c]; simp only [map_mul, map_add, map_pow, map_one]; ring
  have hd : b^2-4*a*c = (x^2+x+1)^2 := by dsimp [a,b,c]; ring
  obtain ⟨k,hk⟩ := (Fact.out : p.Prime).odd_of_ne_two (by omega)
  rw [h, central_quadratic hp2, hd, ← pow_mul, show 2*((p-1)/2)=p-1 by omega]

noncomputable def franelCurve (x : R) : R[X] := C x*X+(1+C x)*(1+X)*(1+C x*X)
noncomputable def aperyCurve (x z : R) : R[X] := C x*X-C z*(1+C x)*(1+X)*(1+C x+X)

/-- Both middle coefficient extractions at the Franel fibre. -/
theorem franel_double_extraction [IsDomain R] (hp2 : 2 < p) :
    (((franelCurve (X : R[X]))^(p-1)).coeff (p-1)).coeff (p-1) = (-3:R)^((p-1)/2) := by
  unfold franelCurve
  rw [franel_extraction hp2]
  simpa only [map_one, one_mul, one_pow, mul_one, show (1:R)-4 = -3 by ring] using
    (central_quadratic hp2 (1:R) 1 1)

/-- Evaluating the residual polynomial at a repeated root in the singular fibre. -/
theorem middle_at_root (a : R) (Q : R[X]) (hQ : Q.natDegree ≤ p-1) :
    (((X-C a)^(p-1) * Q).coeff (p-1)) = Q.eval a := by
  have hd : ((X-C a : R[X])^(p-1)).natDegree ≤ p-1 := by
    simpa using natDegree_pow_le_of_le (p-1) (show (X-C a : R[X]).natDegree ≤ 1 by compute_degree)
  have hf : ((X-C a)^(p-1)*Q).natDegree ≤ 2*(p-1) := by
    exact natDegree_mul_le.trans (by omega)
  rw [← middle_translate a _ hf, taylor_mul, taylor_pow, map_sub, taylor_X, taylor_C,
    add_sub_cancel_right, coeff_X_pow_mul', if_pos le_rfl, Nat.sub_self, taylor_coeff_zero]

/-- The Apéry double extraction, scaled by 5^m to keep the statement
polynomial in the golden-ratio parameter a, with v=5a−8. -/
theorem apery_double_extraction [IsDomain R] (hp2 : 2 < p) (a : R) (ha : a^2-a-1=0) :
    let v := 5*a-8
    let m := (p-1)/2
    5^m * (((aperyCurve (X : R[X]) (C v))^(p-1)).coeff (p-1)).coeff (p-1) =
    (-(1+v^2))^m := by
  let v := 5*a-8
  let m := (p-1)/2
  let q := SunAlgebra.quad (C v) (C a) (X : R[X])
  change (5:R)^m * _ = (-(1+v^2))^m
  unfold aperyCurve
  rw [apery_extraction hp2]
  have hc : (C a : R[X])^2-C a-1=0 := by
    simpa only [map_sub, map_pow, map_one, map_zero] using congrArg (C : R →+* R[X]) ha
  have hcv : 5*C a-8 = C v := by simp only [v, map_sub, map_mul, map_ofNat]
  have hf := (SunAlgebra.singular_fibre (X : R[X]) (C a) hc).2.1
  rw [hcv] at hf
  change (5:R)^m * ((SunAlgebra.quartic (C v) X)^m).coeff (p-1) = _
  obtain ⟨k,hk⟩ := (Fact.out : p.Prime).odd_of_ne_two (by omega)
  have hm : 2*m=p-1 := by dsimp [m]; omega
  have hdeg : q.natDegree ≤ 2 := by dsimp [q, SunAlgebra.quad]; compute_degree
  have hd : (q^m).natDegree ≤ p-1 := (natDegree_pow_le_of_le m hdeg).trans (by omega)
  rw [hf, mul_pow, ← pow_mul, hm, middle_at_root a _ hd, eval_pow, ← mul_pow]
  have hs := (SunAlgebra.singular_fibre a a ha).2.2
  simpa [q, SunAlgebra.quad, v] using congrArg (fun z : R => z^m) hs

#print axioms central_quadratic
#print axioms apery_extraction
#print axioms franel_double_extraction
#print axioms apery_double_extraction
#print axioms middle_translate
end SunQuadratic

import OMAReductions.R_oeis_a381161_R1

/-! Univariate formal residue change over ℚ. Lines 30–129 of OMA A386667 at
c333a7c1bff7372d5cce13a1d480feac54629ba8, by @Squee451 with Claude and Codex.
The import and namespace are adjusted to make the generic lemmas standalone. -/
namespace BalaLagrange
open PowerSeries

lemma coeff_pow_low (A : PowerSeries ℚ) (hA : constantCoeff A = 0)
    (n j : ℕ) (hn : n < j) : coeff n (A ^ j) = 0 := by
  obtain ⟨U, rfl⟩ := X_dvd_iff.mpr hA
  simp [mul_pow, coeff_X_pow_mul', Nat.not_le.mpr hn]

lemma coeff_subst_bound (A F : PowerSeries ℚ) (hA : constantCoeff A = 0)
    (n M : ℕ) (hn : n ≤ M) :
    coeff n (subst A F) =
      ∑ j ∈ Finset.range (M + 1), coeff j F * coeff n (A ^ j) := by
  rw [coeff_subst' (HasSubst.of_constantCoeff_zero hA)]
  simp only [smul_eq_mul]
  apply finsum_eq_sum_of_support_subset
  intro j hj
  apply Finset.mem_range.mpr
  by_contra hjM
  have hjn : n < j := by omega
  exact hj (by simp [coeff_pow_low A hA n j hjn])

lemma coeff_subst_mul (A F K : PowerSeries ℚ) (hA : constantCoeff A = 0)
    (n : ℕ) :
    coeff n (subst A F * K) =
      ∑ j ∈ Finset.range (n + 1), coeff j F * coeff n (A ^ j * K) := by
  calc
    _ = ∑ p ∈ Finset.HasAntidiagonal.antidiagonal n,
        (∑ j ∈ Finset.range (n + 1), coeff j F * coeff p.1 (A ^ j)) *
          coeff p.2 K := by
      rw [coeff_mul]
      apply Finset.sum_congr rfl
      intro p hp
      rw [coeff_subst_bound A F hA p.1 n
        (by have := Finset.HasAntidiagonal.mem_antidiagonal.mp hp; omega)]
    _ = _ := by
      simp_rw [Finset.sum_mul, coeff_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro j hj
      apply Finset.sum_congr rfl
      intro p hp
      ring

lemma diagonal (A h : PowerSeries ℚ) (hA : constantCoeff A = 0)
    (hh : h * A = X) (m : ℕ) :
    coeff m (derivative ℚ A * h ^ (m + 1)) = if m = 0 then 1 else 0 := by
  have hd : derivative ℚ h * A + h * derivative ℚ A = 1 := by
    simpa only [Derivation.leibniz, derivative_X, smul_eq_mul, mul_comm,
      add_comm] using congrArg (derivative ℚ) hh
  cases m with
  | zero =>
    have hd0 := congrArg (constantCoeff (R := ℚ)) hd
    simpa [hA, mul_comm, coeff_zero_eq_constantCoeff] using hd0
  | succ m =>
    have he : C (m + 1 : ℚ) * (derivative ℚ A * h ^ (m + 2)) +
        X * derivative ℚ (h ^ (m + 1)) = C (m + 1 : ℚ) * h ^ (m + 1) := by
      rw [derivative_pow]
      simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one, map_add, map_natCast,
        map_one]
      calc
        _ = (m + 1) * h ^ (m + 1) *
            (derivative ℚ h * A + h * derivative ℚ A) := by
          rw [← hh]
          ring
        _ = _ := by rw [hd]; ring
    have hc := congrArg (coeff (m + 1) (R := ℚ)) he
    rw [map_add, coeff_C_mul, coeff_C_mul, coeff_succ_X_mul, coeff_derivative] at hc
    have hm : (m + 1 : ℚ) ≠ 0 := by positivity
    have hz : coeff (m + 1) (derivative ℚ A * h ^ (m + 2)) = 0 := by
      apply (mul_eq_zero.mp (show (m + 1 : ℚ) *
        coeff (m + 1) (derivative ℚ A * h ^ (m + 2)) = 0 by linarith)).resolve_left hm
    simpa only [Nat.succ_eq_add_one, Nat.add_assoc, Nat.reduceAdd,
      Nat.add_eq_zero_iff, one_ne_zero, and_false, if_false] using hz

lemma coefficient_weight (A h : PowerSeries ℚ) (hA : constantCoeff A = 0)
    (hh : h * A = X) (n j : ℕ) (hj : j ≤ n) :
    coeff n (A ^ j * (derivative ℚ A * h ^ (n + 1))) =
      if j = n then 1 else 0 := by
  have hp : h ^ (n + 1) = h ^ j * h ^ (n - j + 1) := by
    rw [← pow_add]
    congr 1
    omega
  have he : A ^ j * (derivative ℚ A * h ^ (n + 1)) =
      X ^ j * (derivative ℚ A * h ^ (n - j + 1)) := by
    rw [hp, ← hh, mul_pow]
    ring
  rw [he, coeff_X_pow_mul', if_pos hj, diagonal A h hA hh]
  split_ifs <;> first | rfl | omega

lemma subst_derivative_coeff (A h F : PowerSeries ℚ) (hA : constantCoeff A = 0)
    (hh : h * A = X) (n : ℕ) :
    coeff n (derivative ℚ (subst A F) * h ^ (n + 1)) =
      (n + 1 : ℚ) * coeff (n + 1) F := by
  rw [derivative_subst (HasSubst.of_constantCoeff_zero hA), mul_assoc,
    coeff_subst_mul A (derivative ℚ F) (derivative ℚ A * h ^ (n + 1)) hA]
  rw [Finset.sum_eq_single n]
  · rw [coefficient_weight A h hA hh n n le_rfl, if_pos rfl, mul_one,
      coeff_derivative]
    ring
  · intro j hj hjn
    rw [coefficient_weight A h hA hh n j (by simpa using hj), if_neg hjn, mul_zero]
  · simp

end BalaLagrange

namespace BalaFraming
open PowerSeries OMA.S_oeis_a381161

abbrev PS := PowerSeries ℚ

noncomputable def logDerivative : PSˣ →* Multiplicative PS where
  toFun u := Multiplicative.ofAdd (derivative ℚ (u : PS) * (↑u⁻¹ : PS))
  map_one' := by change derivative ℚ (1 : PS) * 1 = 0; simp
  map_mul' a b := by
    change derivative ℚ ((a : PS) * (b : PS)) * ((↑b⁻¹ : PS) * ↑a⁻¹) = _
    change _ = derivative ℚ (a : PS) * ↑a⁻¹ + derivative ℚ (b : PS) * ↑b⁻¹
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
    calc
      _ = derivative ℚ (a : PS) * ↑a⁻¹ * ((b : PS)*↑b⁻¹) +
          derivative ℚ (b : PS) * ↑b⁻¹ * ((a : PS)*↑a⁻¹) := by ring
      _ = _ := by simp

lemma deriv_signed (u : PSˣ) (z : ℤ) :
    derivative ℚ (↑(u^z) : PS) =
    C (z : ℚ) * (logDerivative u).toAdd * (↑(u^z) : PS) := by
  have h := congrArg Multiplicative.toAdd (map_zpow logDerivative u z)
  change derivative ℚ (↑(u^z) : PS) * (↑(u^z)⁻¹ : PS) = z • (logDerivative u).toAdd at h
  have hh := congrArg (· * (↑(u^z) : PS)) h
  simpa only [mul_assoc, Units.inv_mul, mul_one, zsmul_eq_mul, map_intCast] using hh

lemma official_power (u : PSˣ) (m : ℤ) (n : ℕ) :
    zpw (u : PS) m n = (↑(u ^ (m * (n : ℤ))) : PS) := by
  have hu : (↑u⁻¹ : PS) = (u : PS)⁻¹ := by
    apply (PowerSeries.eq_inv_iff_mul_eq_one ?_).2 u.inv_mul
    exact isUnit_iff_ne_zero.mp (PowerSeries.isUnit_iff_constantCoeff.mp u.isUnit)
  cases m with
  | ofNat t =>
    change zpw (u : PS) (t : ℤ) n = (↑(u^((t:ℤ)*(n:ℤ))) : PS)
    rw [zpw, if_pos (Int.natCast_nonneg t)]
    change (u : PS)^(t*n) = ↑(u^((t:ℤ)*(n:ℤ)))
    rw [← Nat.cast_mul, zpow_natCast, Units.val_pow_eq_pow_val]
  | negSucc t =>
    rw [zpw, if_neg (by omega)]
    rw [show Int.negSucc t = -((t+1:ℕ):ℤ) by omega, neg_mul, ← Nat.cast_mul, zpow_neg,
      zpow_natCast, ← inv_pow, Units.val_pow_eq_pow_val, hu]
    rw [Int.natAbs_neg, Int.natAbs_natCast]

lemma diagonal_unique (F B : PS) (k : ℕ → ℕ)
    (hF : constantCoeff F = 1) (hB : constantCoeff B = 1)
    (hk : ∀ n > 0, 0 < k n)
    (hd : ∀ n > 0, coeff n (F ^ k n) = coeff n (B ^ k n)) : F = B := by
  ext n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hn : n = 0
    · simp [hn, coeff_zero_eq_constantCoeff, hF, hB]
    have hdiv : (X : PS)^n ∣ F-B := X_pow_dvd_iff.mpr fun i hi => by simp [ih i hi]
    obtain ⟨R,hR⟩ := hdiv
    let T : PS := ∑ i ∈ Finset.range (k n), F^i * B^(k n-1-i)
    have hT : constantCoeff T = (k n : ℚ) := by simp [T, hF, hB]
    have hdiff : (F-B)*T = F^(k n)-B^(k n) := (Commute.all F B).mul_geom_sum₂ _
    have hc := congrArg (coeff n) hdiff
    rw [hR, mul_assoc, coeff_X_pow_mul', if_pos le_rfl, Nat.sub_self,
      coeff_zero_eq_constantCoeff_apply, map_mul, hT, map_sub, hd n (Nat.pos_of_ne_zero hn),
      sub_self] at hc
    have hconst := (mul_eq_zero.mp hc).resolve_right (Nat.cast_ne_zero.mpr (hk n (Nat.pos_of_ne_zero hn)).ne')
    have hb := congrArg (coeff n) hR
    rw [map_sub, coeff_X_pow_mul', if_pos le_rfl, Nat.sub_self,
      coeff_zero_eq_constantCoeff_apply, hconst] at hb
    exact sub_eq_zero.mp hb

lemma single_coefficient (u w : PSˣ) (c m : ℤ) (n : ℕ) (hn : 0 < n) (S : PS)
    (hs : constantCoeff S=0) (hh : (↑(u^(-c)) : PS) * S = X)
    (hw : Units.map (substAlgHom (R := ℚ) (HasSubst.of_constantCoeff_zero hs)).toRingHom.toMonoidHom w = u) :
    coeff n (↑(w^(m*(n:ℤ))) : PS) =
      (m:ℚ) * coeff (n-1) ((logDerivative u).toAdd * (↑(u^((m-c)*(n:ℤ))) : PS)) := by
  let f := (substAlgHom (R := ℚ) (HasSubst.of_constantCoeff_zero hs)).toRingHom
  have hsigned : subst S (↑(w^(m*(n:ℤ))) : PS) = (↑(u^(m*(n:ℤ))) : PS) := by
    rw [← coe_substAlgHom (HasSubst.of_constantCoeff_zero hs)]
    exact congrArg Units.val ((map_zpow (Units.map f.toMonoidHom) w _).trans
      (congrArg (· ^ (m*(n:ℤ))) hw))
  have h := BalaLagrange.subst_derivative_coeff S _ (↑(w^(m*(n:ℤ))) : PS) hs hh (n-1)
  rw [hsigned, deriv_signed] at h
  have hn1 : n-1+1=n := by omega
  rw [hn1] at h
  have hnq : ((n-1:ℕ):ℚ)+1=n := by exact_mod_cast hn1
  rw [hnq] at h
  have poweq : (↑(u^(m*(n:ℤ))) : PS) * (↑(u^(-c)) : PS)^n = (↑(u^((m-c)*(n:ℤ))) : PS) := by
    change (↑(u^(m*(n:ℤ))*(u^(-c))^n) : PS) = _
    rw [← zpow_natCast (u^(-c)) n, ← zpow_mul, ← zpow_add, sub_mul, neg_mul, sub_eq_add_neg]
  rw [mul_assoc, mul_assoc, poweq, coeff_C_mul] at h
  apply (mul_left_cancel₀ (Nat.cast_ne_zero.mpr hn.ne' : (n:ℚ)≠0))
  push_cast at h
  linear_combination -h

end BalaFraming

namespace BalaFraming
open PowerSeries OMA.S_oeis_a381161

lemma unframed (u : PSˣ) (t : ℤ) (n : ℕ) (hn : 0 < n) :
    coeff n (↑(u^(t*(n:ℤ))) : PS) =
      (t:ℚ) * coeff (n-1) ((logDerivative u).toAdd * (↑(u^(t*(n:ℤ))) : PS)) := by
  have hx : constantCoeff (X : PS)=0 := constantCoeff_X
  have hid : Units.map (substAlgHom (R := ℚ) (HasSubst.of_constantCoeff_zero hx)).toRingHom.toMonoidHom u = u := by
    apply Units.ext
    change substAlgHom _ (u : PS) = _
    rw [coe_substAlgHom, X_subst]
  simpa using single_coefficient u u 0 t n hn X hx (by simp) hid

/-- The second hypothesis of the pinned three-step reduction, for the exact signed-power definition. -/
theorem certified_H2 : OMA.R_oeis_a381161_R1.H2 := by
  intro E F hE ode hF diagonal
  obtain ⟨u,rfl⟩ := PowerSeries.isUnit_iff_constantCoeff.mpr (hE ▸ isUnit_one)
  let S : PS := X * (↑(u^(15120:ℕ)) : PS)
  have hs : constantCoeff S = 0 := by simp [S]
  have hs1 : IsUnit (coeff 1 S) := by
    have hc : coeff 1 S =1 := by
      change coeff (0+1) (X * (↑(u^(15120:ℕ)) : PS))=1
      rw [coeff_succ_X_mul, coeff_zero_eq_constantCoeff_apply, Units.val_pow_eq_pow_val, map_pow, hE, one_pow]
    exact hc ▸ isUnit_one
  let J := S.substInvOfIsUnit hs1
  have hj : constantCoeff J = 0 := constantCoeff_substInvOfIsUnit S hs1
  let sj := substAlgHom (R := ℚ) (HasSubst.of_constantCoeff_zero hj)
  let w : PSˣ := Units.map sj.toRingHom.toMonoidHom u
  have hw : (w : PS) = subst J (u : PS) := congrFun (coe_substAlgHom _) _
  have hw0 : constantCoeff (w : PS) = 1 := by
    rw [hw, ← coeff_zero_eq_constantCoeff_apply, BalaLagrange.coeff_subst_bound J _ hj 0 0 le_rfl]
    simp [coeff_zero_eq_constantCoeff, hE]
  have hframe : Units.map (substAlgHom (R := ℚ) (HasSubst.of_constantCoeff_zero hs)).toRingHom.toMonoidHom w = u := by
    apply Units.ext
    change substAlgHom _ (w : PS) = _
    rw [coe_substAlgHom, hw, subst_comp_subst_apply (HasSubst.of_constantCoeff_zero hj)
      (HasSubst.of_constantCoeff_zero hs), subst_substInvOfIsUnit_left S hs hs1, X_subst]
  have hunit : (↑(u^(-(15120:ℤ))) : PS) * S = X := by
    rw [zpow_neg]
    change (↑((u^(15120:ℕ))⁻¹) : PS) * ((X : PS) * (↑(u^(15120:ℕ)) : PS)) = X
    rw [mul_left_comm, Units.inv_mul, mul_one]
  have logode : (X : PS) * (logDerivative u).toAdd =
      (PowerSeries.mk fun n => if n = 0 then 0 else a n / 15120) := by
    change X * (derivative ℚ (u : PS) * (↑u⁻¹ : PS)) = _
    rw [← mul_assoc, ode, mul_right_comm, Units.mul_inv, one_mul]
  have logcoeff (n : ℕ) (hn : 0 < n) : coeff (n-1) (logDerivative u).toAdd = a n / 15120 := by
    obtain ⟨d,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
    have hh := congrArg (coeff (d+1)) logode
    simpa [coeff_succ_X_mul, coeff_mk] using hh
  have hident : F = (w : PS) := by
    apply diagonal_unique F (w : PS) (fun n => 15120*n) hF hw0 (by intro n hn; positivity)
    intro n hn
    rw [diagonal]
    have hc := single_coefficient u w 15120 15120 n hn S hs hunit hframe
    have hx : (↑(w^(15120*(n:ℤ))) : PS) = (w : PS)^(15120*n) := by
      rw [← Units.val_pow_eq_pow_val]
      exact congrArg Units.val (by norm_cast)
    rw [hx] at hc
    simp only [sub_self, zero_mul, zpow_zero, Units.val_one, mul_one, logcoeff n hn] at hc
    rw [hc]
    ring
  intro m n _ hn
  rw [hident, official_power, official_power]
  have h1 := single_coefficient u w 15120 m n hn S hs hunit hframe
  have h2 := unframed u (m-15120) n hn
  rw [h1,h2]
  push_cast
  ring

end BalaFraming

theorem OMA.solution : OMA.R_oeis_a381161_R1.H2 := BalaFraming.certified_H2

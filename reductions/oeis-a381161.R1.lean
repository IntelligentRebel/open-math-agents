import OMAStatements.S_oeis_a381161

/-!
# Integral lifts, Lagrange transfer, a strengthened coefficient estimate and finite truncations

The signed exponent in the transfer changes from m to m − 15120.
The surplus p-adic valuation in H3 pays for precisely that denominator.
At resonance a finite truncation of an integral unit is periodic modulo the requested modulus.
-/

namespace OMA.R_oeis_a381161_R1

open PowerSeries OMA.S_oeis_a381161

/-- Integral unit lifts, obtainable by the Euler product and integral series reversion. -/
def H1 : Prop :=
  ∀ E F : PowerSeries ℚ, constantCoeff E = 1 →
    X * derivative ℚ E = E * (PowerSeries.mk fun n => if n = 0 then 0 else a n / 15120) →
    constantCoeff F = 1 → (∀ n : ℕ, coeff n (F ^ (15120 * n)) = a n) →
    ∃ U V : (PowerSeries ℤ)ˣ,
      PowerSeries.map (Int.castRingHom ℚ) (U : PowerSeries ℤ) = E ∧
      PowerSeries.map (Int.castRingHom ℚ) (V : PowerSeries ℤ) = F

/-- The single-scale Lagrange identity has no prime or congruence parameter. -/
def H2 : Prop :=
  ∀ E F : PowerSeries ℚ, constantCoeff E = 1 →
    X * derivative ℚ E = E * (PowerSeries.mk fun n => if n = 0 then 0 else a n / 15120) →
    constantCoeff F = 1 → (∀ n : ℕ, coeff n (F ^ (15120 * n)) = a n) →
    ∀ (m : ℤ) (N : ℕ), m ≠ 15120 → 0 < N →
      (m - 15120 : ℚ) * coeff N (zpw F m N) =
        (m : ℚ) * coeff N (zpw E (m - 15120) N)

/-- A low/high coefficient comparison with an extra valuation at nonzero signed exponents. -/
def H3 : Prop :=
  ∀ E : PowerSeries ℚ, constantCoeff E = 1 →
    X * derivative ℚ E = E * (PowerSeries.mk fun n => if n = 0 then 0 else a n / 15120) →
    ∀ t : ℤ, t ≠ 0 → ∀ p : ℕ, p.Prime → 5 ≤ p → ∀ n k : ℕ, 0 < n → 0 < k →
      ∃ b : ℤ, coeff (n * p ^ k) (zpw E t (n * p ^ k)) -
        coeff (n * p ^ (k - 1)) (zpw E t (n * p ^ (k - 1))) =
          (p : ℚ) ^ (3 * k + padicValInt p t) * b

lemma integral_power (U : (PowerSeries ℤ)ˣ) (G : PowerSeries ℚ)
    (h : PowerSeries.map (Int.castRingHom ℚ) (U : PowerSeries ℤ) = G)
    (hc : constantCoeff G = 1) (m : ℤ) (j i : ℕ) :
    ∃ b : ℤ, coeff i (zpw G m j) = b := by
  let f := PowerSeries.map (Int.castRingHom ℚ)
  have hi : f (↑(U⁻¹) : PowerSeries ℤ) = G⁻¹ := by
    apply (PowerSeries.eq_inv_iff_mul_eq_one (by rw [hc]; norm_num)).2
    rw [← h]
    change f _ * f _ = 1
    rw [← map_mul]
    simp
  unfold zpw
  split
  · refine ⟨coeff i ((U : PowerSeries ℤ) ^ (m.toNat * j)), ?_⟩
    rw [← h, ← map_pow, coeff_map]
    rfl
  · refine ⟨coeff i ((↑(U⁻¹) : PowerSeries ℤ) ^ (m.natAbs * j)), ?_⟩
    rw [← hi, ← map_pow]
    change coeff i (PowerSeries.map _ _) = _
    rw [coeff_map]
    rfl

lemma cancel_margin (p k : ℕ) (hp : p.Prime) (t b : ℤ) (ht : t ≠ 0)
    (h : (p : ℤ) ^ (k + padicValInt p t) ∣ t * b) :
    (p : ℤ) ^ k ∣ b := by
  let : Fact p.Prime := ⟨hp⟩
  by_cases hb : b = 0
  · simp [hb]
  · have bound := ((padicValInt_dvd_iff _ _).1 h).resolve_left (mul_ne_zero ht hb)
    rw [padicValInt.mul ht hb] at bound
    exact (padicValInt_dvd_iff _ _).2 (Or.inr (by omega))


/-- Coefficients of powers of an integral unit in any fixed range are periodic in the
exponent modulo every positive modulus. The same period works on every diagonal j. -/
lemma diagonal_period (V : (PowerSeries ℤ)ˣ) (q D : ℕ) [NeZero q] :
    ∃ L : ℕ, 0 < L ∧ ∀ c j : ℕ, j < D →
      coeff j ((V : PowerSeries ℤ)^((c+L)*j)) ≡
        coeff j ((V : PowerSeries ℤ)^(c*j)) [ZMOD (q : ℤ)] := by
  let f := PowerSeries.map (Int.castRingHom (ZMod q))
  let W := Units.map f.toMonoidHom V
  let v (b : ℕ) (d : Fin D) := coeff d.val ((W ^ b : (PowerSeries (ZMod q))ˣ) : PowerSeries (ZMod q))
  obtain ⟨i, b, hne, heq⟩ := Finite.exists_ne_map_eq_of_infinite v
  obtain ⟨i, b, hib, heq⟩ : ∃ i b, i < b ∧ v i = v b := by
    rcases lt_or_gt_of_ne hne with h | h
    · exact ⟨i, b, h, heq⟩
    · exact ⟨b, i, h, heq.symm⟩
  let L := b - i
  have hi : i+L=b := by dsimp [L]; omega
  have htr : trunc D (↑(W ^ i) : PowerSeries (ZMod q)) =
      trunc D (↑(W ^ (i+L)) : PowerSeries (ZMod q)) := by
    rw [hi]
    ext d
    rw [coeff_trunc, coeff_trunc]
    split_ifs with hd
    · exact congrFun heq ⟨d, hd⟩
    · rfl
  have shift (U T S : (PowerSeries (ZMod q))ˣ)
      (h : trunc D (U : PowerSeries (ZMod q)) = trunc D (T : PowerSeries (ZMod q))) :
      trunc D (↑(U*S) : PowerSeries (ZMod q)) = trunc D (↑(T*S) : PowerSeries (ZMod q)) := by
    change trunc D (_ * _) = trunc D (_ * _)
    rw [← trunc_trunc_mul, h, trunc_trunc_mul]
  have hz := shift _ _ ((W^i)⁻¹) htr
  rw [pow_add] at hz
  simp only [mul_inv_cancel, mul_right_comm (W^i) (W^L) ((W^i)⁻¹), one_mul] at hz
  refine ⟨L, by dsimp [L]; omega, ?_⟩
  intro c j hj
  have hc := shift _ _ (W^c) hz
  simp only [one_mul, mul_comm (W^L) (W^c), ← pow_add] at hc
  have hjpow : trunc D ((W : PowerSeries (ZMod q))^((c+L)*j)) =
      trunc D ((W : PowerSeries (ZMod q))^(c*j)) := by
    simp only [Units.val_pow_eq_pow_val] at hc
    rw [pow_mul, pow_mul, ← trunc_trunc_pow, ← hc, trunc_trunc_pow]
  have hcoeff := congrArg (fun P : Polynomial (ZMod q) => P.coeff j) hjpow
  simp only [coeff_trunc, if_pos hj] at hcoeff
  apply (ZMod.intCast_eq_intCast_iff _ _ _).1
  change coeff j (f _) = coeff j (f _)
  simp only [map_pow f]
  exact hcoeff

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a381161.main := by
  intro lifts transfer estimate E F he hed hf hfd
  obtain ⟨U, V, hu, hv⟩ := lifts E F he hed hf hfd
  have cint (W : (PowerSeries ℤ)ˣ) (G : PowerSeries ℚ)
      (h : PowerSeries.map (Int.castRingHom ℚ) (W : PowerSeries ℤ) = G) (i : ℕ) :
      ∃ b : ℤ, coeff i G = b := by
    refine ⟨coeff i (W : PowerSeries ℤ), ?_⟩
    rw [← h, coeff_map]
    rfl
  refine ⟨cint U E hu, cint V F hv, ?_⟩
  intro m p hp hp5 n hn k hk
  let A := n * p^k
  let B := n * p^(k-1)
  have ha : 0 < A := Nat.mul_pos hn (pow_pos hp.pos _)
  have hb : 0 < B := Nat.mul_pos hn (pow_pos hp.pos _)
  have nonresonant (m : ℤ) (hm : m ≠ 15120) :
      ∃ z : ℤ, coeff A (zpw F m A) - coeff B (zpw F m B) = (p : ℚ)^(3*k) * z := by
    have ht : m - 15120 ≠ 0 := sub_ne_zero.mpr hm
    obtain ⟨w, hw⟩ := estimate E he hed (m-15120) ht p hp hp5 n k hn hk
    obtain ⟨u, hu'⟩ := integral_power V F hv hf m A A
    obtain ⟨v, hv'⟩ := integral_power V F hv hf m B B
    change coeff A (zpw E (m-15120) A) - coeff B (zpw E (m-15120) B) = _ at hw
    have h1 := transfer E F he hed hf hfd m A hm ha
    have h2 := transfer E F he hed hf hfd m B hm hb
    rw [hu'] at h1
    rw [hv'] at h2
    have hq : (m - 15120 : ℚ) * ((u:ℚ) - v) =
        (p:ℚ)^(3*k + padicValInt p (m-15120)) * ((m:ℚ) * w) := by
      linear_combination h1 - h2 + (m : ℚ) * hw
    have hz : (m - 15120) * (u-v) =
        (p:ℤ)^(3*k + padicValInt p (m-15120)) * (m * w) := by exact_mod_cast hq
    obtain ⟨z, hz'⟩ := cancel_margin p (3*k) hp (m-15120) (u-v) ht ⟨m*w, hz⟩
    refine ⟨z, ?_⟩
    rw [hu', hv']
    exact_mod_cast hz'
  have natural_coeff (c j : ℕ) :
      coeff j (zpw F (c : ℤ) j) = ((coeff j ((V : PowerSeries ℤ)^(c*j)) : ℤ) : ℚ) := by
    simp [zpw, ← hv, ← map_pow, coeff_map]
  refine ⟨?_, ?_⟩
  · by_cases hm : m = 15120
    · subst m
      let q := p^(3*k)
      let : NeZero q := ⟨pow_ne_zero _ hp.ne_zero⟩
      obtain ⟨L, hL, period⟩ := diagonal_period V q (A+B+1)
      have hne : ((15120+L : ℕ) : ℤ) ≠ 15120 := by omega
      obtain ⟨z, hz⟩ := nonresonant (15120+L : ℕ) hne
      rw [natural_coeff, natural_coeff] at hz
      have hz' : (q : ℤ) ∣ coeff A ((V : PowerSeries ℤ)^((15120+L)*A)) -
          coeff B ((V : PowerSeries ℤ)^((15120+L)*B)) := by
        refine ⟨z, ?_⟩
        dsimp [q]
        exact_mod_cast hz
      have higher := period 15120 A (by omega)
      have lower := period 15120 B (by omega)
      have eqmod := (lower.symm.trans (Int.modEq_iff_dvd.2 hz')).trans higher
      obtain ⟨w, hw⟩ := Int.modEq_iff_dvd.1 eqmod
      refine ⟨w, ?_⟩
      change coeff A (zpw F ((15120 : ℕ) : ℤ) A) - coeff B (zpw F ((15120 : ℕ) : ℤ) B) = _
      rw [natural_coeff, natural_coeff]
      dsimp [q] at hw
      exact_mod_cast hw
    · exact nonresonant m hm
  · by_cases hm : m = 0
    · subst m
      simp [zpw, Nat.ne_of_gt ha, Nat.ne_of_gt hb, A, B] at *
    · obtain ⟨e, he'⟩ := estimate E he hed m hm p hp hp5 n k hn hk
      refine ⟨(p : ℤ) ^ padicValInt p m * e, ?_⟩
      rw [he', pow_add]
      push_cast
      ring

end OMA.R_oeis_a381161_R1

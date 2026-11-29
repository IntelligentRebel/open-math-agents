import OMAStatements.S_oeis_a354124

namespace Hanna

open PowerSeries
abbrev PS := PowerSeries ℚ
private noncomputable abbrev Xq : PS := PowerSeries.X
private noncomputable def block (A : PS) (n : ℕ) : PS :=
  (1 + Xq ^ n * A) ^ n * ((1 + Xq ^ (n+1) * A) ^ (n+1))⁻¹
noncomputable def row (A : PS) (t : ℕ) : ℚ :=
  coeff (t+1) (∑ n ∈ Finset.range (t+2), Xq^n * block A n)

private theorem inv_delta (u v : PS) (hu : constantCoeff u ≠ 0) (hv : constantCoeff v ≠ 0) :
    u⁻¹-v⁻¹ = -(u-v)*(u⁻¹*v⁻¹) := by
  calc
    _ = u⁻¹*(v*v⁻¹) - v⁻¹*(u*u⁻¹) := by rw [PowerSeries.mul_inv_cancel _ hu, PowerSeries.mul_inv_cancel _ hv]; ring
    _ = _ := by ring

private theorem block_dvd (A B : PS) (t n : ℕ) (h : Xq^t ∣ A-B) :
    Xq^(t+n) ∣ block A n - block B n := by
  let u := fun (k : ℕ) (C : PS) => 1 + Xq^k*C
  have powdiff (k e : ℕ) : Xq^(t+k) ∣ (u k A)^e - (u k B)^e := by
    apply dvd_trans _ (sub_dvd_pow_sub_pow _ _ e)
    obtain ⟨c,hc⟩ := h
    refine ⟨c, ?_⟩
    dsimp [u]
    rw [show 1 + Xq ^ k * A - (1 + Xq ^ k * B) = Xq ^ k * (A-B) by ring, hc, pow_add]
    ring
  have unitC (C : PS) : constantCoeff ((u (n+1) C)^(n+1)) ≠ 0 := by simp [u,Xq]
  have hd : Xq^(t+n) ∣ (u (n+1) A)^(n+1) - (u (n+1) B)^(n+1) :=
    dvd_trans (pow_dvd_pow Xq (by omega : t+n ≤ t+(n+1))) (powdiff _ _)
  have hi : Xq^(t+n) ∣ ((u (n+1) A)^(n+1))⁻¹ - ((u (n+1) B)^(n+1))⁻¹ := by
    rw [inv_delta _ _ (unitC A) (unitC B)]
    exact dvd_mul_of_dvd_left (dvd_neg.mpr hd) _
  change _ ∣ (u n A)^n * _ - (u n B)^n * _
  have h₁ := dvd_mul_of_dvd_left (powdiff n n) (((u (n+1) A)^(n+1))⁻¹)
  have h₂ := dvd_mul_of_dvd_left hi ((u n B)^n)
  convert dvd_add h₁ h₂ using 1; ring


private theorem term_succ_dvd (A B : PS) (t n : ℕ) (h : Xq^t ∣ A-B) :
    Xq^(t+2) ∣ Xq^(n+1)*block A (n+1) - Xq^(n+1)*block B (n+1) := by
  obtain ⟨c,hc⟩ := block_dvd A B t (n+1) h
  rw [← mul_sub, hc, ← mul_assoc, ← pow_add]
  exact dvd_mul_of_dvd_left (pow_dvd_pow Xq (by omega)) _

private theorem term_zero_dvd (A B : PS) (t : ℕ) (h : Xq^t ∣ A-B) :
    Xq^(t+2) ∣ block A 0-block B 0+Xq*(A-B) := by
  let u := 1+Xq*A
  let v := 1+Xq*B
  have hu : constantCoeff u ≠ 0 := by simp [u,Xq]
  have hv : constantCoeff v ≠ 0 := by simp [v,Xq]
  have q : Xq ∣ 1-u⁻¹*v⁻¹ := by
    apply PowerSeries.X_dvd_iff.mpr
    simp [u,v,Xq,PowerSeries.constantCoeff_inv]
  obtain ⟨a,ha⟩ := h
  obtain ⟨c,hc⟩ := q
  have hsub : u-v = Xq*(A-B) := by dsimp [u,v]; ring
  simp only [block, Nat.reduceAdd, pow_zero, pow_one, one_mul]
  change _ ∣ u⁻¹-v⁻¹+Xq*(A-B)
  rw [inv_delta _ _ hu hv,hsub,show -(Xq*(A-B))*(u⁻¹*v⁻¹)+Xq*(A-B) = Xq*(A-B)*(1-u⁻¹*v⁻¹) by ring, hc, ha]
  exact ⟨a*c, by rw [pow_add]; ring⟩

theorem row_diagonal (A B : PS) (t : ℕ) (h : ∀ k<t, coeff k A=coeff k B) :
    row A t+coeff t A = row B t+coeff t B := by
  have hd : Xq^t ∣ A-B := by
    apply PowerSeries.X_pow_dvd_iff.mpr
    intro k hk
    simp [h k hk]
  let f := fun (C : PS) n => Xq^n*block C n
  have cert : Xq^(t+2) ∣ (∑ n ∈ Finset.range (t+2), f A n) -
      (∑ n ∈ Finset.range (t+2), f B n) + Xq*(A-B) := by
    rw [Finset.sum_range_succ' (f A), Finset.sum_range_succ' (f B)]
    have hsum : Xq^(t+2) ∣ ∑ n ∈ Finset.range (t+1), (f A (n+1)-f B (n+1)) :=
      Finset.dvd_sum fun n _ => term_succ_dvd A B t n hd
    have hzero : Xq^(t+2) ∣ f A 0-f B 0+Xq*(A-B) := by simpa [f] using term_zero_dvd A B t hd
    rw [Finset.sum_sub_distrib] at hsum
    convert dvd_add hsum hzero using 1; ring
  have eq := PowerSeries.X_pow_dvd_iff.mp cert (t+1) (by omega)
  change coeff (t+1) (_-_+Xq*(A-B))=0 at eq
  rw [map_add,map_sub,show Xq*(A-B) = Xq^1*(A-B) by rw [pow_one],PowerSeries.coeff_X_pow_mul,map_sub] at eq
  change row A t-row B t+(coeff t A-coeff t B)=0 at eq
  linarith


noncomputable def triangularCoeff (t : ℕ) : ℚ :=
  row (PowerSeries.mk fun k => if _ : k<t then triangularCoeff k else 0) t
termination_by t

noncomputable def solution : PS := PowerSeries.mk triangularCoeff

private theorem row_eq_zero (t : ℕ) : row solution t = 0 := by
  let B : PS := PowerSeries.mk fun k => if k<t then triangularCoeff k else 0
  have he := row_diagonal solution B t (fun k hk => by simp [solution,B,hk])
  have ht : coeff t B = 0 := by simp [B]
  have hs : coeff t solution = row B t := by
    rw [solution, PowerSeries.coeff_mk,triangularCoeff]
    apply congrArg (fun P : PS => row P t)
    ext i
    by_cases hi : i<t <;> simp [B,hi]
  rw [hs,ht,add_zero] at he
  linarith

theorem solution_isGF : OMA.S_oeis_a354124.IsGF solution := by
  intro m
  cases m with
  | zero =>
    simp [PowerSeries.coeff_zero_eq_constantCoeff_apply,PowerSeries.constantCoeff_inv]
  | succ t =>
    simpa only [Nat.succ_ne_zero,if_false,row,block,Xq,mul_assoc] using row_eq_zero t

theorem isGF_unique (A : PS) (hA : OMA.S_oeis_a354124.IsGF A) : A = solution := by
  ext t
  induction t using Nat.strong_induction_on with
  | h t ih =>
    have he := row_diagonal A solution t ih
    have ha : row A t=0 := by simpa only [Nat.succ_ne_zero,if_false,row,block,Xq,mul_assoc] using hA (t+1)
    rw [ha,row_eq_zero,zero_add,zero_add] at he
    exact he

theorem disproof_of_coefficient_nonneg (h : 0 ≤ triangularCoeff 526) :
    ¬ (∀ A : PS, OMA.S_oeis_a354124.IsGF A →
       ∀ n : ℕ, 1 < n → ∀ k : ℕ, 1 ≤ k → k ≤ 7 →
         0 < (-1:ℚ)^n * PowerSeries.coeff (7*n+k) A) := by
  intro hall
  have bad := hall solution solution_isGF 75 (by decide) 1 (by decide) (by decide)
  norm_num [solution] at bad
  linarith

theorem finite_residual_identifies (A : PS) (N : ℕ) (h : ∀ j ≤ N, row A j = 0) :
    ∀ j ≤ N, coeff j A = triangularCoeff j := by
  intro j
  induction j using Nat.strong_induction_on with
  | h j ih =>
    intro hj
    have he := row_diagonal A solution j (fun i hi => by simpa [solution] using ih i hi (by omega))
    rw [h j hj,row_eq_zero,zero_add,zero_add] at he
    simpa [solution] using he

theorem disproof_of_finite_residual (A : PS) (h : ∀ j ≤ 526, row A j = 0)
    (hA : 0 ≤ coeff 526 A) : ¬ (type_of% @OMA.S_oeis_a354124.main) := by
  apply disproof_of_coefficient_nonneg
  rwa [← finite_residual_identifies A 526 h 526 (by decide)]


/-- A single truncated identity suffices for all the original finite rows. -/
theorem finite_disproof (A : PS)
    (h : (X : PS)^528 ∣ (∑ n ∈ Finset.range 528,
      X^n * (1 + X^n*A)^n * ((1 + X^(n+1)*A)^(n+1))⁻¹) - 1)
    (sign : 0 ≤ coeff 526 A) : ¬ (type_of% @OMA.S_oeis_a354124.main) := by
  apply disproof_of_finite_residual A _ sign
  intro j hj
  let f := fun n => Xq^n * block A n
  have hc := PowerSeries.X_pow_dvd_iff.mp h (j+1) (by omega)
  rw [map_sub,PowerSeries.coeff_one] at hc
  have hz : coeff (j+1) (∑ n ∈ Finset.range 528, f n) = 0 := by
    simpa [f,block,Xq,mul_assoc] using hc
  have eq : (∑ n ∈ Finset.range (j+2), coeff (j+1) (f n)) =
      ∑ n ∈ Finset.range 528, coeff (j+1) (f n) := by
    apply Finset.sum_subset (Finset.range_mono (by omega))
    intro n _ hn
    simp only [Finset.mem_range, not_lt] at hn
    have hlt : j+1<n := by omega
    exact PowerSeries.X_pow_dvd_iff.mp (dvd_mul_right (Xq^n) (block A n)) (j+1) hlt
  change coeff (j+1) (∑ n ∈ Finset.range (j+2), f n) = 0
  rw [map_sum,eq,← map_sum,hz]

#print axioms row_diagonal
#print axioms solution_isGF
#print axioms isGF_unique
#print axioms finite_disproof
end Hanna

import TriangularRange

namespace Funnel
open OMA.S_oeis_a372368
open Filter Finset
open scoped Topology

/-- The actual range among the positive integers 1,...,N. -/
noncomputable def rangeUpTo (N : ℕ) : Finset ℕ := open Classical in
  (Icc 1 N).filter (fun x => ∃ j : ℕ, 1 ≤ j ∧ a j=x)

def primeWindow (N : ℕ) : Finset ℕ := (Ioc N.sqrt N).filter Nat.Prime

def multiples (N p : ℕ) : Finset ℕ := (Icc 1 (N/p)).image (fun k => p*k)

theorem window_factors {N p k : ℕ} (hp : p ∈ primeWindow N) (hk : k ∈ Icc 1 (N/p)) :
    p.Prime ∧ 0 < k ∧ k ≤ p ∧ p*k ≤ N := by
  obtain ⟨hi,hr⟩ := mem_filter.1 hp
  have hgt := Nat.sqrt_lt.1 (mem_Ioc.1 hi).1
  obtain ⟨hk1,hk2⟩ := mem_Icc.1 hk
  have hkn := (Nat.le_div_iff_mul_le hr.pos).1 hk2
  have hkp := Nat.lt_of_mul_lt_mul_left (show p*k < p*p by simpa [Nat.mul_comm p k] using hkn.trans_lt hgt)
  exact ⟨hr,hk1,hkp.le,Nat.mul_comm k p ▸ hkn⟩

theorem window_disjoint (N : ℕ) : (primeWindow N : Set ℕ).PairwiseDisjoint (multiples N) := by
  intro p hp q hq hpq
  apply disjoint_left.2
  intro x hpx hqx
  obtain ⟨i,hi,rfl⟩ := mem_image.1 hpx
  obtain ⟨j,hj,he⟩ := mem_image.1 hqx
  obtain ⟨hpp,hip,hip',_⟩ := window_factors hp hi
  obtain ⟨hqq,hjp,hjp',_⟩ := window_factors hq hj
  exact hpq ((small_product_gpf hpp hip hip').symm.trans
    (he ▸ small_product_gpf hqq hjp hjp'))

/-- The exact sum of floors over sqrt(N)<p≤N is a lower bound for the
number of different actual sequence values among 1,...,N. -/
theorem floor_sum_le_range (N : ℕ) : ∑ p ∈ primeWindow N, N/p ≤ (rangeUpTo N).card := by
  classical
  have hsub : (primeWindow N).biUnion (multiples N) ⊆ rangeUpTo N := by
    intro x hx
    obtain ⟨p,hp,hx⟩ := mem_biUnion.1 hx
    obtain ⟨k,hk,rfl⟩ := mem_image.1 hx
    obtain ⟨hr,hpos,hkp,hN⟩ := window_factors hp hk
    exact mem_filter.2 ⟨mem_Icc.2 ⟨Nat.mul_pos hr.pos hpos,hN⟩,triangular_range hr hpos hkp⟩
  have hc := card_le_card hsub
  rw [card_biUnion (window_disjoint N)] at hc
  refine le_trans (Finset.sum_le_sum (fun p hp => ?_)) hc
  have hpos := (mem_filter.1 (show p ∈ primeWindow N from hp)).2.pos
  unfold multiples
  rw [card_image_of_injective _ (fun _ _ h => Nat.eq_of_mul_eq_mul_left hpos h),Nat.card_Icc]
  omega

noncomputable def harmonicWindow (N : ℕ) : ℝ := ∑ p ∈ primeWindow N, (p:ℝ)⁻¹
noncomputable def proportion (N : ℕ) : ℝ := ((rangeUpTo N).card:ℝ)/N

/-- A single prime costs at most one when passing to the floor. -/
theorem proportion_ge (N : ℕ) (hN : 0 < N) :
    harmonicWindow N - (Nat.primeCounting N:ℝ)/N ≤ proportion N := by
  have hcard : (primeWindow N).card ≤ Nat.primeCounting N := by
    rw [← Nat.primesLE_card_eq_primeCounting]
    apply card_le_card
    intro p hp
    obtain ⟨hi,hr⟩ := mem_filter.1 hp
    exact Nat.mem_primesLE.2 ⟨(mem_Ioc.1 hi).2,hr⟩
  have hsum : ∑ p ∈ primeWindow N, ((N:ℝ)*(p:ℝ)⁻¹-1) ≤
      ∑ p ∈ primeWindow N, (↑(N/p) : ℝ) := by
    apply sum_le_sum
    intro p hp
    have hprime := (mem_filter.1 (show p ∈ primeWindow N from hp)).2
    have hlt : N < (N/p+1)*p := by simpa [Nat.mul_comm] using Nat.lt_mul_div_succ N hprime.pos
    have hlt' : (N:ℝ) < (((N/p : ℕ):ℝ)+1)*p := by exact_mod_cast hlt
    rw [← div_eq_mul_inv]
    have hp' : 0 < (p:ℝ) := by exact_mod_cast hprime.pos
    linarith [(div_lt_iff₀ hp').2 hlt']
  have hcount : (∑ p ∈ primeWindow N, (↑(N/p) : ℝ)) ≤ ((rangeUpTo N).card : ℝ) := by
    exact_mod_cast floor_sum_le_range N
  rw [sum_sub_distrib, ← mul_sum, sum_const, nsmul_eq_mul, mul_one] at hsum
  have hcard' : ((primeWindow N).card:ℝ) ≤ (Nat.primeCounting N:ℝ) := by exact_mod_cast hcard
  change (∑ p ∈ primeWindow N, (p:ℝ)⁻¹) - _ ≤ _/_
  rw [sub_div' (by exact_mod_cast hN.ne'),div_le_div_iff_of_pos_right (by exact_mod_cast hN)]
  linarith [hsum.trans hcount, mul_comm (N:ℝ) (∑ p ∈ primeWindow N, (p:ℝ)⁻¹)]

theorem primeCounting_ratio_zero :
    Tendsto (fun N : ℕ => (Nat.primeCounting N:ℝ)/N) atTop (𝓝 0) := by
  have hu := (tendsto_natCast_atTop_atTop (R := ℝ)).eventually
      (Chebyshev.eventually_primeCounting_le (ε := (1:ℝ)) zero_lt_one)
  have hz : Tendsto (fun N : ℕ => (Real.log 4+1) / Real.log (N:ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  apply squeeze_zero' _ _ hz
  · exact Eventually.of_forall fun _ => by positivity
  · filter_upwards [hu,eventually_gt_atTop (0:ℕ)] with N hn hn0
    change (Nat.primeCounting ⌊(N:ℝ)⌋₊ : ℝ) ≤ (Real.log 4+1)*N/Real.log N at hn
    simp only [Nat.floor_natCast] at hn
    have hN' : (0:ℝ)<N := by exact_mod_cast hn0
    rw [div_le_iff₀ hN']
    simpa only [div_eq_mul_inv, mul_assoc, mul_left_comm, mul_comm] using hn

theorem proportion_le_one (N : ℕ) : proportion N ≤ 1 := by
  classical
  have hcard : (rangeUpTo N).card ≤ N := by
    have hh := Finset.card_filter_le (Icc 1 N) (fun x => ∃ j : ℕ, 1 ≤ j ∧ a j=x)
    simpa [rangeUpTo] using hh
  by_cases hn : N=0
  · simp [proportion,hn]
  · exact (div_le_one (by exact_mod_cast (Nat.pos_of_ne_zero hn))).2 (by exact_mod_cast hcard)

/-- The analytic input is explicitly isolated as the prime reciprocal sum
over the natural-number square-root window. -/
theorem density_of_harmonic_limit
    (H : Tendsto harmonicWindow atTop (𝓝 (Real.log 2))) :
    Real.log 2 ≤ liminf proportion atTop := by
  have ht := H.sub primeCounting_ratio_zero
  rw [sub_zero] at ht
  rw [← ht.liminf_eq]
  apply liminf_le_liminf
  · filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
    exact proportion_ge n hn
  · exact ht.isBoundedUnder_ge
  · exact (isBoundedUnder_of_eventually_le (a := 1) (Eventually.of_forall proportion_le_one)).isCoboundedUnder_ge

#print axioms floor_sum_le_range
#print axioms density_of_harmonic_limit
end Funnel

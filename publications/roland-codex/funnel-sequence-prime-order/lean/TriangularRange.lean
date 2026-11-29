import RowCoverage

namespace Funnel
open OMA.S_oeis_a372368

theorem five_of_prime_above {p r : ℕ} (hp : 3 ≤ p) (hpr : p < r) (hr : r.Prime) : 5 ≤ r := by
  have h4 : r ≠ 4 := by rintro rfl; norm_num at hr
  omega

theorem inherit_segment {p : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p) (r : ℕ) (hr : r.Prime)
    (hpr : p ≤ r) (hseg : Segment r) : Segment p := by
  induction r using Nat.strong_induction_on with
  | h r ih =>
    rcases eq_or_lt_of_le hpr with he | hlt
    · exact he ▸ hseg
    have h5 := five_of_prime_above hp3 hlt hr
    have hh := below_prime_lt (by omega : 2 < r)
    exact ih (primeBelow r) hh.2 hh.1 (le_csSup (below_bdd r) ⟨hp,hlt⟩)
        (descend_segment hr h5 hseg)

/-- If a target segment fails, any row at or above it must descend in
successive steps to an actual selection of the target row. -/
theorem descend_rows {p : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p) (hmiss : ¬Segment p)
    (r : ℕ) (hr : r.Prime) (hpr : p ≤ r) (i : ℕ) (hrow : BAt i r) :
    ∃ k, i ≤ k ∧ BAt k p := by
  induction r using Nat.strong_induction_on generalizing i with
  | h r ih =>
    rcases eq_or_lt_of_le hpr with he | hlt
    · exact ⟨i,le_rfl,he ▸ hrow⟩
    have h5 := five_of_prime_above hp3 hlt hr
    have hh := below_prime_lt (by omega : 2 < r)
    have hbad : ¬Segment r := fun hs => hmiss (inherit_segment hp hp3 r hr hpr hs)
    unfold Segment at hbad
    push Not at hbad
    obtain ⟨j,hj,hjr,hm⟩ := hbad
    obtain ⟨m,hmp,hmj,he⟩ := bounded_row hrow hr.pos hj hm
    have next := small_forces_row ((tail_succ i).trans he) hr h5 hmp (hmj.le.trans hjr)
    obtain ⟨k,hik,hk⟩ := ih (primeBelow r) hh.2 hh.1
        (le_csSup (below_bdd r) ⟨hp,hlt⟩) (i+1) next
    exact ⟨k,by omega,hk⟩

theorem segment_of_three_le {p : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p) : Segment p := by
  by_contra hm
  obtain ⟨K,hK⟩ := Filter.tendsto_atTop_atTop.1 pick_inj.nat_tendsto_atTop (p*p+1)
  obtain ⟨b,hb⟩ := (seqList K).toFinset.finite_toSet.bddAbove
  obtain ⟨r,hr,hrp⟩ := Nat.exists_infinite_primes (max (p+1) (b+1))
  have hpr : p < r := by omega
  obtain ⟨i,hi⟩ := occurs_iff.2 (prime_presence hrp)
  have hKi : K ≤ i := by
    by_contra! hh
    have hh' : tail i ∈ seqList K := seq_prefix hh.le (tail_mem i)
    have hsmall : tail i ≤ b := hb (by simpa using hh')
    omega
  have h5 := five_of_prime_above hp3 hpr hrp
  have hrow : BAt i (primeBelow r) := small_forces_row
      (by simpa using hi : tail i=r*1) hrp h5 (by decide) hrp.pos
  obtain ⟨l,hil,hl⟩ := descend_rows hp hp3 hm (primeBelow r)
      (below_prime_lt (by omega : 2 < r)).1 (le_csSup (below_bdd r) ⟨hp,hpr⟩) i hrow
  have hbound := hK l (hKi.trans hil)
  unfold Segment at hm
  push Not at hm
  obtain ⟨j,hj,hjp,hm⟩ := hm
  obtain ⟨m,_,hmj,he⟩ := bounded_row hl hp.pos hj hm
  have hmpp := Nat.mul_le_mul_left p (hmj.le.trans hjp)
  omega

theorem segment_two : Segment 2 := by
  have h3p : Nat.Prime 3 := by decide
  obtain ⟨i,hi⟩ := occurs_iff.2 (prime_presence h3p)
  have hrow : BAt i 2 := by
    constructor
    · rw [hi]
      intro ⟨k,hk⟩
      have he : rad 3 = 3 := by simp [rad,h3p.primeFactors]
      rw [he] at hk
      have hk3 : 3 ≤ k := h3p.dvd_primorial_iff.1 (by rw [hk])
      have hd : 2 ∣ 3 := hk ▸ Nat.prime_two.dvd_primorial_iff.2 (by omega)
      norm_num at hd
    · unfold row
      rw [hi,show gpf 3=3 by simpa using small_product_gpf h3p (j := 1) (by decide) (by decide)]
      exact below_eq Nat.prime_two (by decide) (by omega)
  intro j hj hjp
  have hj2 : j=1 ∨ j=2 := by omega
  rcases hj2 with rfl | rfl
  · simpa using occurs_iff.2 (prime_presence Nat.prime_two)
  · by_contra hm
    obtain ⟨m,hmp,hm2,he⟩ := bounded_row hrow (by decide) (by decide) hm
    have he2 : pick i=2 := by rw [he,show m=1 by omega,Nat.mul_one]
    have ha3 : a (i+1)=3 := (a_tail i).trans hi
    obtain ⟨k,hk,hki,hk2⟩ := prime_index_order (s := 2) (n := i+1) Nat.prime_two
      (ha3 ▸ h3p) (ha3 ▸ (by decide : 2 < 3))
    have ha2 : a (i+2)=2 := (a_tail (i+1)).trans ((tail_succ i).trans he2)
    exact term_ne_later hk (show k < i+2 by omega) (hk2.trans ha2.symm)

/-- Every product p*k with p prime and 1 ≤ k ≤ p occurs at a positive
index in the exact official sequence. -/
theorem triangular_range {p k : ℕ} (hp : p.Prime) (hk : 1 ≤ k) (hkp : k ≤ p) :
    ∃ n : ℕ, 1 ≤ n ∧ a n=p*k := by
  by_cases h2 : p=2
  · subst p
    exact occurs_iff.1 (segment_two k hk hkp)
  · exact occurs_iff.1 (segment_of_three_le hp (by have := hp.two_le; omega) k hk hkp)

/-- The square-root coverage criterion, with its threshold expressed over
natural numbers and gpf taken from the original problem. -/
theorem large_prime_factor_range {x : ℕ} (hx : 1 < x) (hlarge : x ≤ (gpf x)^2) :
    ∃ n : ℕ, 1 ≤ n ∧ a n=x := by
  have hmem : gpf x ∈ x.primeFactors := Nat.sSup_mem
      (s := (x.primeFactors : Set ℕ)) (Nat.nonempty_primeFactors.2 hx) x.primeFactors.finite_toSet.bddAbove
  have hp := Nat.prime_of_mem_primeFactors hmem
  obtain ⟨k,hk⟩ := Nat.dvd_of_mem_primeFactors hmem
  have hkp : 0 < k := by
    by_contra! he
    simp [Nat.le_zero.1 he] at hk
    omega
  have hmul : gpf x * k ≤ gpf x * gpf x := by
    rw [← hk,← pow_two]
    exact hlarge
  have he := triangular_range hp hkp (Nat.le_of_mul_le_mul_left hmul hp.pos)
  rwa [← hk] at he

/-- All products of two primes occur, including squares. -/
theorem semiprime_range {p q : ℕ} (hp : p.Prime) (hq : q.Prime) :
    ∃ n : ℕ, 1 ≤ n ∧ a n=p*q := by
  rcases le_total p q with h | h
  · simpa [Nat.mul_comm q p] using triangular_range hq hp.pos h
  · exact triangular_range hp hq.pos h

#print axioms large_prime_factor_range
#print axioms semiprime_range
#print axioms triangular_range
end Funnel

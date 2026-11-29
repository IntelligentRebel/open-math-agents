import ArrayProfiles
import Mathlib.Data.Nat.Factorial.BigOperators

namespace BalaArrayAudit

open Finset

private def unitBlock (p k z : ℕ) :=
  ∏ i ∈ range k, if p ∣ i+1 then 1 else z+(i+1)

private def units (p k : ℕ) := unitBlock p k 0

private lemma block_add {p a : ℕ} (h : p ∣ a) (b : ℕ) :
    units p (a+b) = units p a * unitBlock p b a := by
  unfold units unitBlock
  rw [prod_range_add]
  congr 1
  apply prod_congr rfl
  intro i _
  simp only [Nat.add_assoc, Nat.dvd_add_right h, zero_add]

private lemma pair_units (p d z : ℕ) (hq : p ∣ 2*d+1) :
    unitBlock p (2*d+1) z = ∏ i ∈ range d,
      (if p ∣ i+1 then 1 else z+(i+1)) *
      (if p ∣ d+(d-1-i)+1 then 1 else z+(d+(d-1-i)+1)) := by
  unfold unitBlock
  rw [prod_range_succ, if_pos hq, mul_one, two_mul, prod_range_add]
  rw [← prod_range_reflect (fun i => if p ∣ d+i+1 then 1 else z+(d+i+1)) d, ← prod_mul_distrib]

private theorem odd_block_shift (p q j : ℕ) (hq : Odd q) (hdiv : p ∣ q) :
    unitBlock p q (j*q) ≡ units p q [MOD q^2] := by
  obtain ⟨d,rfl⟩ := hq
  unfold units
  rw [pair_units _ _ _ hdiv, pair_units _ _ _ hdiv]
  apply Nat.ModEq.prod
  intro i hi
  let u := i+1
  let v := d+(d-1-i)+1
  let q := 2*d+1
  have hsum : u+v=q := by have := mem_range.mp hi; dsimp [u,v,q]; omega
  have equiv : p ∣ u ↔ p ∣ v := by
    constructor
    · intro hu
      exact (Nat.dvd_add_right hu).mp (hsum ▸ hdiv)
    · intro hv
      exact (Nat.dvd_add_left hv).mp (hsum ▸ hdiv)
  change (if p ∣ u then 1 else j*q+u)*(if p ∣ v then 1 else j*q+v) ≡
    (if p ∣ u then 1 else 0+u)*(if p ∣ v then 1 else 0+v) [MOD q^2]
  simp only [equiv]
  split_ifs with h
  · rfl
  · have eq : (j*q+u)*(j*q+v) = u*v+j*(j+1)*q^2 := by
      calc _ = u*v+j*q*(u+v)+(j*q)^2 := by ring
           _ = _ := by rw [hsum]; ring
    simp [eq,Nat.ModEq]

private theorem odd_unit_blocks (p q h : ℕ) (oddQ : Odd q) (hdiv : p ∣ q) :
    units p (q*h) ≡ (units p q)^h [MOD q^2] := by
  induction h with
  | zero => simp [units,unitBlock,Nat.ModEq]
  | succ h ih =>
    rw [Nat.mul_succ, block_add (dvd_mul_of_dvd_left hdiv h), pow_succ]
    exact ih.mul (by simpa only [Nat.mul_comm q h] using odd_block_shift p q h oddQ hdiv)

private theorem p_factorial_split (p m : ℕ) (hp : 0 < p) :
    (p*m).factorial = p^m * m.factorial * units p (p*m) := by
  induction m with
  | zero => simp [units,unitBlock]
  | succ m ih =>
    have split : (p*(m+1)).factorial =
        (p*m).factorial * ∏ i ∈ range p, (p*m+i+1) := by
      simp only [Nat.mul_succ, Nat.factorial_eq_prod_range_add_one, prod_range_add]
    have tail : (∏ i ∈ range p, (p*m+i+1)) = unitBlock p p (p*m) * (p*(m+1)) := by
      obtain ⟨b,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hp.ne'
      unfold unitBlock
      rw [prod_range_succ, prod_range_succ]
      simp only [dvd_refl, if_true, mul_one]
      congr 1
      · apply prod_congr rfl
        intro i hi
        have hlt : i+1 < b+1 := by have := mem_range.mp hi; omega
        have hn : ¬ b+1 ∣ i+1 := Nat.not_dvd_of_pos_of_lt (by omega) hlt
        simp [hn,Nat.add_assoc]
    rw [split,tail,ih,pow_succ,Nat.factorial_succ,Nat.mul_succ,
      block_add (dvd_mul_right p m)]
    ring

private theorem p_profile_identity {α : Type*} (S : Finset α) (m : α → ℕ) (p : ℕ) (hp : 0 < p) :
    Nat.multinomial S (fun e => p*m e) * (∏ e ∈ S, units p (p*m e)) =
      Nat.multinomial S m * units p (p*(∑ e ∈ S, m e)) := by
  let N := ∑ e ∈ S, m e
  let D := ∏ e ∈ S, (m e).factorial
  let U := ∏ e ∈ S, units p (p*m e)
  have h := Nat.multinomial_spec S (fun e => p*m e)
  simp only [← mul_sum, p_factorial_split p _ hp, prod_mul_distrib, prod_pow_eq_pow_sum] at h
  change p^N*D*U*Nat.multinomial S (fun e => p*m e) =
    p^N*N.factorial*units p (p*N) at h
  rw [← (Nat.multinomial_spec S m : D * Nat.multinomial S m = N.factorial)] at h
  apply Nat.eq_of_mul_eq_mul_left (Nat.mul_pos (pow_pos hp N) (Nat.prod_factorial_pos S m))
  change (p^N*D)*(Nat.multinomial S (fun e => p*m e)*U) =
    (p^N*D)*(Nat.multinomial S m*units p (p*N))
  simpa only [mul_assoc,mul_comm,mul_left_comm] using h


private theorem coprime_units {p : ℕ} (hp : p.Prime) (k : ℕ) : Nat.Coprime p (units p k) := by
  unfold units unitBlock
  apply Nat.Coprime.prod_right
  intro i _
  split_ifs with h
  · exact Nat.coprime_one_right _
  · simpa using hp.coprime_iff_not_dvd.mpr h

private lemma last_prime_level {α : Type*} (S : Finset α) (m : α → ℕ) (p r : ℕ) :
    ∃ s ≤ r, (∀ e ∈ S, p^s ∣ m e) ∧ (s = r ∨ ∃ e ∈ S, ¬ p^(s+1) ∣ m e) := by
  classical
  induction r with
  | zero => exact ⟨0,le_rfl,by simp,Or.inl rfl⟩
  | succ r ih =>
    by_cases h : ∀ e ∈ S, p^(r+1) ∣ m e
    · exact ⟨r+1,le_rfl,h,Or.inl rfl⟩
    · obtain ⟨s,hs,hh,hh'⟩ := ih
      refine ⟨s, by omega, hh, Or.inr ?_⟩
      rcases hh' with rfl | ha
      · by_contra! hn
        exact h (fun e he => hn e he)
      · exact ha

/-- All higher powers at odd primes, for one profile with admissible margins. -/
theorem odd_profile_comparison {V : Type*} [DecidableEq V] (S : Finset (Finset V))
    (m : Finset V → ℕ) (p r : ℕ) (hp : p.Prime) (hodd : Odd p)
    (total : p^r ∣ ∑ e ∈ S, m e)
    (degrees : ∀ v : V, p^r ∣ ∑ e ∈ S.filter (v ∈ ·), m e) :
    Nat.multinomial S (fun e => p*m e) ≡ Nat.multinomial S m [MOD p^(2*(r+1))] := by
  classical
  obtain ⟨s,hs,every,last⟩ := last_prime_level S m p r
  let a := fun e => m e / p^s
  let q := p^(s+1)
  let t := 2*(r-s)
  let D := ∏ e ∈ S, units p (p*m e)
  let U := units p (p*(∑ e ∈ S, m e))
  have low : p^t ∣ Nat.multinomial S m := by
    rcases last with h | h
    · have : t = 0 := by dsimp [t]; omega
      simp [this]
    · exact profile_pow_dvd S m hp h total degrees
  have pd : p ∣ q := dvd_pow_self p (by omega : s+1 ≠ 0)
  have oddq : Odd q := hodd.pow
  have mul_eq (e) (he : e ∈ S) : p*m e = q*a e := by
    dsimp [q,a]
    rw [pow_succ',Nat.mul_assoc,Nat.mul_div_cancel' (every e he)]
  have fac : p*(∑ e ∈ S, m e) = q*(∑ e ∈ S, a e) := by
    rw [mul_sum,mul_sum]
    exact sum_congr rfl mul_eq
  have hu : U ≡ D [MOD q^2] := by
    dsimp only [U,D]
    rw [fac]
    apply (odd_unit_blocks p q _ oddq pd).trans
    rw [← prod_pow_eq_pow_sum]
    exact Nat.ModEq.prod (fun e he => by rw [mul_eq e he]; exact (odd_unit_blocks p q _ oddq pd).symm)
  have cop : Nat.Coprime (p^(2*(r+1))) D :=
    (Nat.Coprime.prod_right (fun e _ => coprime_units hp (p*m e))).pow_left _
  have modulus : p^t * q^2 = p^(2*(r+1)) := by
    dsimp [q,t]
    rw [← pow_mul, ← pow_add]
    congr 1
    omega
  apply Nat.ModEq.cancel_right_of_coprime cop (c := D)
  rw [show Nat.multinomial S (fun e => p*m e) * D = Nat.multinomial S m * U from
    p_profile_identity S m p hp.pos]
  obtain ⟨z,hz⟩ := low
  rw [hz,← modulus,mul_assoc,mul_assoc]
  exact (hu.mul_left z).mul_left' _

/-- Bala's full second congruence with the count and quantifiers of the
merged statement. The two-adic branch includes the exceptional sign. -/
theorem official_all_prime_tower : ∀ p n r : ℕ, p.Prime → 1 ≤ n → 1 ≤ r →
    (OMA.S_oeis_a172572.a (n*p^r) : ℤ) ≡ OMA.S_oeis_a172572.a (n*p^(r-1))
      [ZMOD (p : ℤ)^(2*r)] := by
  intro p n r hp hn hr
  rcases hp.eq_two_or_odd with rfl | hodd
  · exact official_binary_tower n r hn hr
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : r ≠ 0)
  have h := array_step_of_profile_step p n k hp (by
    intro x hx
    have hm := (Finset.mem_filter.mp hx)
    apply odd_profile_comparison edges x p k hp (Nat.odd_iff.mpr hodd)
    · rw [(mem_piAntidiag.mp hm.1).1]
      exact ⟨3*n,by ring⟩
    · intro v
      change p^k ∣ profileDegree x v
      rw [hm.2 v]
      exact dvd_mul_left _ _)
  exact_mod_cast h

set_option maxRecDepth 50000 in
set_option maxHeartbeats 2000000 in
private theorem base_ninety : OMA.S_oeis_a172572.a 1 = 90 := by
  unfold OMA.S_oeis_a172572.a
  decide +kernel

/-- The prime-level congruence follows by specializing the tower at n=r=1. -/
theorem official_prime_level : ∀ p : ℕ, p.Prime →
    (OMA.S_oeis_a172572.a p : ℤ) ≡ 90 [ZMOD (p : ℤ)^2] := by
  intro p hp
  simpa [base_ninety] using official_all_prime_tower p 1 1 hp (by decide) (by decide)

#print axioms official_prime_level
#print axioms odd_profile_comparison
#print axioms official_all_prime_tower

end BalaArrayAudit

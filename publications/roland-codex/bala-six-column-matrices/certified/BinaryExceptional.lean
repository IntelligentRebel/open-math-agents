import EdgeResidues
import BinaryBlocks

namespace BalaArrayAudit

open Finset

private theorem first_odd_pair (m : ℕ) :
    oddProduct (m+1) = oddProduct m * (2*m+1) := prod_range_succ _ _

/-- A product of m odd integers has a sign modulo 4 determined by the
number of complete pairs among those m factors. -/
theorem odd_product_mod_four (m : ℕ) : oddProduct m ≡ 3^(m/2) [MOD 4] := by
  induction m using Nat.twoStepInduction with
  | zero => decide
  | one => decide
  | more m h _ =>
    rw [first_odd_pair (m+1), first_odd_pair m, mul_assoc,
      show (m+2)/2 = m/2+1 by omega, pow_succ]
    apply h.mul
    change (2*m+1)*(2*(m+1)+1) % 4 = 3 % 4
    rw [show (2*m+1)*(2*(m+1)+1) = 3+(m*m+2*m)*4 by ring]
    simp

private theorem transfer_odd_mod_four {α : Type*} (S : Finset α) (m : α → ℕ)
    (hc : Even ((∑ i ∈ S, m i)/2 - ∑ i ∈ S, m i/2)) :
    oddProduct (∑ i ∈ S, m i) ≡ ∏ i ∈ S, oddProduct (m i) [MOD 4] := by
  let b := ∑ i ∈ S, m i / 2
  let a := (∑ i ∈ S, m i)/2
  have hba : b ≤ a := by
    apply (Nat.le_div_iff_mul_le (by decide : 0 < 2)).mpr
    rw [show b = _ from rfl, sum_mul]
    exact sum_le_sum (fun i _ => Nat.div_mul_le_self (m i) 2)
  have heven : Even (a-b) := hc
  obtain ⟨j,hj⟩ := heven
  have hab : a = b+2*j := by omega
  apply (odd_product_mod_four _).trans
  change 3^a ≡ _ [MOD 4]
  rw [hab, pow_add, pow_mul]
  have H : 3^2 ≡ 1 [MOD 4] := by decide
  have H' : (3^2)^j ≡ 1 [MOD 4] := by simpa using H.pow j
  apply (show 3^b*((3^2)^j) ≡ 3^b [MOD 4] from by simpa using H'.mul_left (3^b)).trans
  dsimp [b]
  rw [← prod_pow_eq_pow_sum]
  exact Nat.ModEq.prod (fun i _ => (odd_product_mod_four _).symm)

private theorem cube_carries {α : Type*} (S : Finset α) (m : α → ℕ) {p t : ℕ}
    (hp : p.Prime) :
    (∑ i ∈ Ioc 0 t, ((∑ e ∈ S, m e) / p^i - ∑ e ∈ S, m e / p^i)) ≤
      (Nat.multinomial S m).factorization p := by
  classical
  let N := ∑ e ∈ S, m e
  let B := max (Nat.log p N) t + 1
  let levels := Ico 1 B
  let floors := fun i => ∑ e ∈ S, m e / p ^ i
  let carry := fun i => N / p ^ i - floors i
  have leTotal (e) (he : e ∈ S) : m e ≤ N := single_le_sum (fun _ _ => Nat.zero_le _) he
  have base (i : ℕ) : floors i ≤ N / p ^ i := by
    apply (Nat.le_div_iff_mul_le (pow_pos hp.pos i)).mpr
    simp only [floors, N, sum_mul]
    exact sum_le_sum (fun e _ => Nat.div_mul_le_self _ _)
  have eqn := congrArg (fun n : ℕ => n.factorization p) (Nat.multinomial_spec S m)
  change ((∏ e ∈ S, (m e).factorial) * Nat.multinomial S m).factorization p =
    N.factorial.factorization p at eqn
  rw [Nat.factorization_mul (Nat.prod_factorial_pos S m).ne'
    (Nat.multinomial_pos S m).ne', Finsupp.add_apply, Nat.factorization_prod_apply
      (fun _ _ => Nat.factorial_ne_zero _)] at eqn
  have atN : Nat.log p N < B := Nat.lt_succ_of_le (Nat.le_max_left _ _)
  rw [Nat.factorization_factorial hp atN] at eqn
  have individual (e) (he : e ∈ S) : (m e).factorial.factorization p =
      ∑ i ∈ levels, m e / p ^ i :=
    Nat.factorization_factorial hp ((Nat.log_mono_right (leTotal e he)).trans_lt atN)
  rw [sum_congr rfl individual, sum_comm] at eqn
  change (∑ i ∈ levels, floors i) + (Nat.multinomial S m).factorization p =
    ∑ i ∈ levels, N / p ^ i at eqn
  have breakdown : (∑ i ∈ levels, floors i) + (∑ i ∈ levels, carry i) =
      ∑ i ∈ levels, N / p ^ i := by
    rw [← sum_add_distrib]
    exact sum_congr rfl (fun i _ => Nat.add_sub_of_le (base i))
  have sub : Ioc 0 t ⊆ levels := by
    intro i hi
    obtain ⟨hlo,hhi⟩ := mem_Ioc.mp hi
    exact mem_Ico.mpr ⟨hlo,hhi.trans_lt (Nat.lt_succ_of_le (Nat.le_max_right _ _))⟩
  have le : (∑ i ∈ Ioc 0 t, carry i) ≤ ∑ i ∈ levels, carry i := sum_le_sum_of_subset sub
  change (∑ i ∈ Ioc 0 t, carry i) ≤ _
  omega


/-- Compare a doubled binary row profile to its predecessor when at least
one lower multiplicity is odd. This includes the exceptional sign modulo 4. -/
theorem binary_primitive_profile {V : Type*} [DecidableEq V] (S : Finset (Finset V))
    (m : Finset V → ℕ) (r : ℕ) (active : ∃ e ∈ S, ¬ 2 ∣ m e)
    (total : 2^r ∣ ∑ e ∈ S, m e)
    (degrees : ∀ v : V, 2^r ∣ ∑ e ∈ S.filter (v ∈ ·), m e) :
    Nat.multinomial S (fun e => 2*m e) ≡ Nat.multinomial S m [MOD 2^(2*(r+1))] := by
  classical
  let c := fun i : ℕ => (∑ e ∈ S, m e) / 2^i - ∑ e ∈ S, m e / 2^i
  have base : 2^(2*r) ∣ Nat.multinomial S m := by
    simpa using profile_pow_dvd S m (s := 0) Nat.prime_two (by simpa using active) total degrees
  by_cases hc : Even (c 1)
  · have hu := transfer_odd_mod_four S m (by simpa [c] using hc)
    have h := binary_double_of_units S m (2*r) 2 hu base
    simpa [Nat.mul_add] using h
  have lower (i : ℕ) (hi : i ∈ Ioc 0 r) : 2 ≤ c i := by
    obtain ⟨hlo,hhi⟩ := mem_Ioc.mp hi
    obtain ⟨e,he,ha⟩ := active
    have two : 2 ∣ 2^i := by
      simpa only [pow_one] using (pow_dvd_pow 2 (show 1 ≤ i by omega))
    have hdiv : 2^i ∣ 2^r := pow_dvd_pow _ hhi
    have h := floor_sum_two_carries S m (2^i) (pow_pos (by decide) _)
      ⟨e,he,fun hd => ha (two.trans hd)⟩ (hdiv.trans total)
      (fun v => hdiv.trans (degrees v))
    dsimp [c]
    omega
  have extra : 2*r+1 ≤ (Nat.multinomial S m).factorization 2 := by
    by_cases hr : r = 0
    · have h := cube_carries S m (t:=1) Nat.prime_two
      change (∑ i ∈ Ioc 0 1, c i) ≤ _ at h
      rw [show Ioc 0 1 = ({1} : Finset ℕ) by decide, sum_singleton] at h
      have h1 : 0 < c 1 := Nat.pos_of_ne_zero (fun he => hc (he ▸ Even.zero))
      omega
    have hh : 1 ∈ Ioc 0 r := mem_Ioc.mpr ⟨by omega,by omega⟩
    have c2 := lower 1 hh
    have c3 : 3 ≤ c 1 := by
      by_contra! he
      have heq : c 1 = 2 := by omega
      exact hc (heq ▸ (by decide))
    have ref : Ioc 0 r = insert 1 (Ioc 1 r) := by
      ext i
      simp only [mem_Ioc, mem_insert]
      omega
    have tail : 2*(r-1) ≤ ∑ i ∈ Ioc 1 r, c i := by
      calc
        _ = ∑ _i ∈ Ioc 1 r, 2 := by simp [mul_comm]
        _ ≤ _ := sum_le_sum (fun i hi => lower i
          (mem_Ioc.mpr ⟨by have := (mem_Ioc.mp hi).1; omega,(mem_Ioc.mp hi).2⟩))
    have h := cube_carries S m (t:=r) Nat.prime_two
    change (∑ i ∈ Ioc 0 r, c i) ≤ _ at h
    rw [ref,sum_insert (by simp)] at h
    omega
  have cop : ∀ n : ℕ, oddProduct n ≡ 1 [MOD 2] :=
    fun n => Nat.odd_iff.mp (Nat.coprime_two_left.mp (coprime_odd_product n))
  have hu := (cop (∑ e ∈ S, m e)).trans
    (Nat.ModEq.prod_one (s := S) (fun e _ => cop (m e))).symm
  have h := binary_double_of_units S m (2*r+1) 1 hu
    ((Nat.prime_two.pow_dvd_iff_le_factorization (Nat.multinomial_pos S m).ne').mpr extra)
  simpa [show 2*r+1+1 = 2*(r+1) by omega] using h


private lemma last_level {α : Type*} (S : Finset α) (m : α → ℕ) (r : ℕ) :
    ∃ s ≤ r, (∀ e ∈ S, 2^s ∣ m e) ∧ (s = r ∨ ∃ e ∈ S, ¬ 2^(s+1) ∣ m e) := by
  classical
  induction r with
  | zero => exact ⟨0,le_rfl,by simp,Or.inl rfl⟩
  | succ r ih =>
    by_cases h : ∀ e ∈ S, 2^(r+1) ∣ m e
    · exact ⟨r+1,le_rfl,h,Or.inl rfl⟩
    · obtain ⟨s,hs,hh,hh'⟩ := ih
      refine ⟨s, by omega, hh, Or.inr ?_⟩
      rcases hh' with rfl | ha
      · by_contra! hn
        exact h (fun e he => hn e he)
      · exact ha

/-- For any prime-two level and any finite alphabet of binary rows, doubling
all multiplicities preserves the individual profile weight modulo 2^(2r+2)
when the unscaled number of rows and every column sum are divisible by 2^r. -/
theorem binary_profile_comparison {V : Type*} [DecidableEq V] (S : Finset (Finset V))
    (m : Finset V → ℕ) (r : ℕ)
    (total : 2^r ∣ ∑ e ∈ S, m e)
    (degrees : ∀ v : V, 2^r ∣ ∑ e ∈ S.filter (v ∈ ·), m e) :
    Nat.multinomial S (fun e => 2*m e) ≡ Nat.multinomial S m [MOD 2^(2*(r+1))] := by
  classical
  obtain ⟨s,_,every,last⟩ := last_level S m (max r 1)
  cases s with
  | zero =>
    rcases last with h | h
    · omega
    · exact binary_primitive_profile S m r (by simpa only [Nat.zero_add, pow_one] using h) total degrees
  | succ b =>
    let a := fun e => m e / 2^(b+1)
    let x := fun e => (2*2^b) * a e
    have equal (e) (he : e ∈ S) : m e = x e := by
      dsimp [x,a]
      rw [← pow_succ']
      exact (Nat.mul_div_cancel' (every e he)).symm
    let t := 2*(r-(b+1))
    have low : 2^t ∣ Nat.multinomial S m := by
      rcases last with h | h
      · have : t = 0 := by dsimp [t]; omega
        simp [this]
      · exact profile_pow_dvd S m Nat.prime_two h total degrees
    have hlow : Nat.multinomial S m = Nat.multinomial S x := Nat.multinomial_congr equal
    have hhigh : Nat.multinomial S (fun e => 2*m e) = Nat.multinomial S (fun e => 2*x e) :=
      Nat.multinomial_congr (fun e he => by rw [equal e he])
    rw [hhigh, hlow]
    apply (binary_dilated_profile S a b t (hlow ▸ low)).of_dvd
    apply pow_dvd_pow
    dsimp [t]
    omega

#print axioms binary_profile_comparison

#print axioms binary_primitive_profile

#print axioms odd_product_mod_four
end BalaArrayAudit

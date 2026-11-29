import OMAStatements.S_oeis_a353794

set_option autoImplicit false
namespace ExponentComparison
open OMA.S_oeis_a353794

private def weight (p : ℕ) : ℕ := (p-1) * (if p=2 then 1 else prevPrime p)

private theorem rewrite_F (n : ℕ) : A353791 n = n.factorization.prod (fun p e => weight p ^ e) := by
  rw [Nat.prod_factorization_eq_prod_primeFactors]
  unfold A353791 A003958 A064989
  rw [← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro p hp
  rw [Nat.factorization_def _ (Nat.prime_of_mem_primeFactors hp), weight, mul_pow]

theorem F_mul {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) :
    A353791 (a*b)=A353791 a*A353791 b := by
  simp only [rewrite_F,Nat.factorization_mul ha hb]
  exact Finsupp.prod_add_index' (fun _ => pow_zero _) (fun _ => pow_add _)

private theorem F_prime {r : ℕ} (hr : r.Prime) : A353791 r=weight r := by
  rw [rewrite_F,hr.factorization]
  simp

theorem F_le_square {m : ℕ} (hm : m≠0) : A353791 m ≤ m^2 := by
  have prod := Nat.prod_factorization_pow_eq_self hm
  rw [Nat.prod_factorization_eq_prod_primeFactors] at prod
  rw [rewrite_F,Nat.prod_factorization_eq_prod_primeFactors]
  calc
    _ ≤ ∏ p ∈ m.primeFactors, (p ^ m.factorization p)^2 := by
      apply Finset.prod_le_prod (fun _ _ => Nat.zero_le _)
      intro p hp
      have le : weight p ≤ p*p := by
        unfold weight prevPrime
        apply Nat.mul_le_mul (by omega)
        split
        · have := (Nat.prime_of_mem_primeFactors hp).two_le
          omega
        · exact (Nat.findGreatest_le _).trans (by omega)
      calc
        _ ≤ (p*p) ^ m.factorization p := Nat.pow_le_pow_left le _
        _ = _ := by rw [mul_pow]; ring
    _ = _ := by rw [Finset.prod_pow,prod]

private theorem F_two : A353791 2=1 := by rw [F_prime Nat.prime_two]; decide

private theorem F_four : A353791 4=1 := by
  rw [show 4=2*2 by decide,F_mul (by decide) (by decide),F_two]

private theorem F_even {m : ℕ} (hm : m≠0) : A353791 (2*m) ≤ m^2 := by
  rw [F_mul (by decide) hm,F_two,one_mul]
  exact F_le_square hm

private theorem F_fourfold {m : ℕ} (hm : m≠0) : A353791 (4*m) ≤ m^2 := by
  rw [F_mul (by decide) hm,F_four,one_mul]
  exact F_le_square hm

private theorem consecutive {p : ℕ} (hp : p.Prime) :
    (nextPrime p).Prime ∧ p < nextPrime p ∧ nextPrime p ≤ 2*p := by
  obtain ⟨r,hr,hl,hb⟩ := Nat.exists_prime_lt_and_le_two_mul p hp.ne_zero
  have h := Nat.find_spec (Nat.exists_infinite_primes (p+1))
  refine ⟨h.2,h.1,?_⟩
  exact (Nat.find_min' _ (show p+1 ≤ r ∧ r.Prime from ⟨hl,hr⟩)).trans hb


private theorem first_of_bounds {p q : ℕ} (hp : 2≤p) (hq : q.Prime)
    (hl : p<q) (hb : q≤2*p) : A353791 (q+1) < p*(q-1) := by
  obtain ⟨t,ht⟩ := hq.odd_of_ne_two (by omega)
  by_cases small : q=3
  · rw [small]
    change A353791 4 < p*2
    rw [F_four]
    omega
  · have gt : 5≤q := by omega
    have odd : q+1=2*(t+1) := by omega
    rw [odd]
    calc
      _ ≤ (t+1)^2 := F_even (by omega)
      _ < (t+1)*(q-1) := by
        rw [pow_two]
        exact Nat.mul_lt_mul_of_pos_left (by omega) (by omega)
      _ ≤ p*(q-1) := Nat.mul_le_mul_right _ (by omega)

private theorem cube_bound {p q : ℕ} (hq : 11≤q) (hb : q≤2*p) :
    ((q+1)*(q^2+1))^2 < 16*(p*(q-1))^3 := by
  calc
    _ < 2*(q*(q-1))^3 := by
      obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le hq
      rw [show 11+t-1=10+t by omega]
      ring_nf
      omega
    _ ≤ 2*((2*p)*(q-1))^3 := by gcongr
    _ = _ := by ring

private theorem F_small : A353791 40=12 ∧ A353791 156=528 ∧ A353791 400=144 := by
  have prime5 : A353791 5=12 := by rw [F_prime (by decide)]; decide
  have prime3 : A353791 3=4 := by rw [F_prime (by decide)]; decide
  have prime13 : A353791 13=132 := by rw [F_prime (by decide)]; decide
  constructor
  · rw [show 40=4*(2*5) by decide,F_mul (by decide) (by decide),F_mul (by decide) (by decide),F_four,F_two,prime5]
  constructor
  · rw [show 156=4*(3*13) by decide,F_mul (by decide) (by decide),F_mul (by decide) (by decide),F_four,prime3,prime13]
  · rw [show 400=4*(4*(5*5)) by decide,F_mul (by decide) (by decide),F_mul (by decide) (by decide),F_mul (by decide) (by decide),F_four,prime5]

private theorem third_of_bounds {p q : ℕ} (hp : 2≤p) (hq : q.Prime)
    (hl : p<q) (hb : q≤2*p) : A353791 ((q+1)*(q^2+1)) < (p*(q-1))^3 := by
  obtain ⟨t,ht⟩ := hq.odd_of_ne_two (by omega)
  by_cases large : 11≤q
  · let m := 2*t^3+4*t^2+3*t+1
    have fm : (q+1)*(q^2+1)=4*m := by rw [ht]; dsimp [m]; ring
    have ml : m≠0 := by dsimp [m]; omega
    have h_le : A353791 ((q+1)*(q^2+1)) ≤ m^2 := fm ▸ F_fourfold ml
    have ub := cube_bound large hb
    rw [fm, mul_pow] at ub
    norm_num1 at ub
    omega
  · have ne9 : q ≠ 9 := by rintro rfl; norm_num at hq
    have cases : q=3 ∨ q=5 ∨ q=7 := by omega
    rcases cases with rfl|rfl|rfl
    · change A353791 40 < (p*2)^3
      rw [F_small.1]
      calc 12 < (2*2)^3 := by decide
           _ ≤ _ := by gcongr
    · change A353791 156 < (p*4)^3
      rw [F_small.2.1]
      have : 3≤p := by omega
      calc 528 < (3*4)^3 := by decide
           _ ≤ _ := by gcongr
    · change A353791 400 < (p*6)^3
      rw [F_small.2.2]
      calc 144 < (2*6)^3 := by decide
           _ ≤ _ := by gcongr

/-- Both local estimates with the successor and arithmetic function of PR 111618. -/
theorem local_prime_inequalities {p : ℕ} (hp : p.Prime) :
    let q := nextPrime p
    A353791 (q+1) < p*(q-1) ∧ A353791 ((q+1)*(q^2+1)) < (p*(q-1))^3 := by
  obtain ⟨hq,hl,hb⟩ := consecutive hp
  exact ⟨first_of_bounds hp.two_le hq hl hb,third_of_bounds hp.two_le hq hl hb⟩

private theorem local_formulas {p e : ℕ} (hp : p.Prime) (he : e≠0) :
    A353794 (p^e) = A353791 (∑ j ∈ Finset.range (e+1), (nextPrime p)^j) ∧
    A353793 (p^e) = ((nextPrime p-1)*p)^e := by
  have val : padicValNat p (p^e)=e := by
    rw [←Nat.factorization_def _ hp,hp.factorization_pow]
    simp
  have up : A003961 (p^e)=(nextPrime p)^e := by
    simp only [A003961,Nat.primeFactors_prime_pow he hp,Finset.prod_singleton,val]
  constructor
  · rw [A353794,up,Nat.sum_divisors_prime_pow (consecutive hp).1]
  · simp only [A353793,Nat.primeFactors_prime_pow he hp,Finset.prod_singleton,val]

/-- The two strict comparisons on prime powers for the exact proposed sequence definitions. -/
theorem comparisons_at_prime_powers {p : ℕ} (hp : p.Prime) :
    A353794 p < A353793 p ∧ A353794 (p^3) < A353793 (p^3) := by
  obtain ⟨ha,hb⟩ := local_prime_inequalities hp
  obtain ⟨a,b⟩ := local_formulas (e:=1) hp (by decide)
  obtain ⟨a',b'⟩ := local_formulas (e:=3) hp (by decide)
  simp only [pow_one,Finset.sum_range_succ, Finset.sum_range_zero,
    pow_zero,zero_add] at a b a'
  constructor
  · rw [a,b,add_comm,mul_comm]
    exact ha
  · rw [a',b',mul_comm (nextPrime p-1)]
    convert hb using 2
    ring

#check @comparisons_at_prime_powers
#print axioms comparisons_at_prime_powers

#check @local_prime_inequalities
#print axioms F_mul
#print axioms F_le_square
#print axioms local_prime_inequalities
end ExponentComparison

import FromOEIS

set_option autoImplicit false

namespace ExponentComparison
open OMA.S_oeis_a353794 ArithmeticFunction

private theorem F_pos (m : ℕ) : 0 < A353791 m := by
  unfold A353791 A003958 A064989
  apply Nat.mul_pos
  · apply Finset.prod_pos
    intro p hp
    have h := (Nat.prime_of_mem_primeFactors hp).two_le
    exact pow_pos (by omega) _
  · apply Finset.prod_pos
    intro p hp
    apply pow_pos
    split
    · decide
    · rename_i ne
      have h := (Nat.prime_of_mem_primeFactors hp).two_le
      exact Nat.findGreatest_pos.mpr ⟨2,by decide,by omega,Nat.prime_two⟩

private theorem F_prod {ι : Type*} (s : Finset ι) (g : ι → ℕ)
    (nz : ∀ i ∈ s, g i ≠ 0) :
    A353791 (∏ i ∈ s, g i) = ∏ i ∈ s, A353791 (g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [A353791,A003958,A064989]
  | @insert a s ha ih =>
    have tail : ∀ i ∈ s, g i ≠ 0 := fun i hi => nz i (Finset.mem_insert_of_mem hi)
    simp only [Finset.prod_insert ha]
    rw [F_mul (nz a (Finset.mem_insert_self a s)) (Finset.prod_ne_zero_iff.mpr tail),ih tail]

private theorem successor_spec (p : ℕ) : p+1 ≤ nextPrime p ∧ (nextPrime p).Prime :=
  Nat.find_spec (Nat.exists_infinite_primes (p+1))

private theorem successor_strict {p q : ℕ} (lt : p<q) (prime : q.Prime) :
    nextPrime p < nextPrime q := by
  have lower : nextPrime p ≤ q := Nat.find_min' _ (show p+1 ≤ q ∧ q.Prime from ⟨lt,prime⟩)
  exact lower.trans_lt (successor_spec q).1

private theorem numerator_product (n : ℕ) : A353794 n =
    ∏ p ∈ n.primeFactors, A353791 (sigma 1 ((nextPrime p) ^ padicValNat p n)) := by
  let g (p : ℕ) := (nextPrime p)^padicValNat p n
  have hpair : (n.primeFactors : Set ℕ).Pairwise (fun p q => Nat.Coprime (g p) (g q)) := by
    intro p hp q hq ne
    have np := Nat.prime_of_mem_primeFactors hp
    have nq := Nat.prime_of_mem_primeFactors hq
    apply Nat.coprime_pow_primes _ _ (successor_spec p).2 (successor_spec q).2
    rcases lt_or_gt_of_ne ne with lt|gt
    · exact (successor_strict lt nq).ne
    · exact (successor_strict gt np).ne'
  have hσ := IsMultiplicative.map_prod g (isMultiplicative_sigma (k:=1)) n.primeFactors hpair
  change A353791 (∑ d ∈ (∏ p ∈ n.primeFactors, g p).divisors, d) = _
  rw [←sigma_one_apply,hσ,F_prod]
  intro p _
  exact (sigma_pos 1 (g p) (pow_ne_zero _ (successor_spec p).2.ne_zero)).ne'

/-- Strict comparison on all products whose prime exponents belong to {0,1,3}. -/
theorem mixed_size {n : ℕ} (hn : 1<n)
    (family : ∀ p : ℕ, p.Prime → padicValNat p n=0 ∨ padicValNat p n=1 ∨ padicValNat p n=3) :
    A353794 n < A353793 n := by
  rw [numerator_product,A353793]
  apply Finset.prod_lt_prod_of_nonempty (fun _ _ => F_pos _) _ (Nat.nonempty_primeFactors.mpr hn)
  intro p hp
  have pp := Nat.prime_of_mem_primeFactors hp
  have ne : n.factorization p≠0 := Finsupp.mem_support_iff.mp hp
  rw [Nat.factorization_def _ pp] at ne
  obtain ⟨ha,hb⟩ := local_prime_inequalities pp
  rcases (family p pp).resolve_left ne with h|h
  · rw [h,sigma_one_apply_prime_pow (successor_spec p).2]
    simp only [Finset.sum_range_succ,Finset.sum_range_zero,pow_one,pow_zero,zero_add]
    simpa only [add_comm 1,mul_comm p] using ha
  · rw [h,sigma_one_apply_prime_pow (successor_spec p).2]
    simp only [Finset.sum_range_succ,Finset.sum_range_zero,pow_one,pow_zero,zero_add]
    rw [mul_comm (nextPrime p-1)]
    rw [show 1+nextPrime p+(nextPrime p)^2+(nextPrime p)^3 =
        (nextPrime p+1)*((nextPrime p)^2+1) by ring]
    exact hb

/-- Karttunen's nondivisibility on this family, using the proposed definitions. -/
theorem mixed_nondvd {n : ℕ} (hn : 1<n)
    (family : ∀ p : ℕ, p.Prime → padicValNat p n=0 ∨ padicValNat p n=1 ∨ padicValNat p n=3) :
    ¬ A353793 n ∣ A353794 n := by
  intro divides
  exact (mixed_size hn family).not_ge (Nat.le_of_dvd (F_pos _) divides)

#check @mixed_size
#check @mixed_nondvd
#print axioms mixed_size
#print axioms mixed_nondvd
end ExponentComparison

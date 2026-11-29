import PrimeBarrier

namespace Funnel
open OMA.S_oeis_a372368

theorem novel_positive (k : ℕ) : 0 < pick k ∧ pick k ∉ seqList k := by
  classical
  by_cases h : IsPrimorial (rad (tail k))
  · obtain ⟨b,hb⟩ := (seqList k).toFinset.finite_toSet.bddAbove
    obtain ⟨q,hq,hprime⟩ := Nat.exists_infinite_primes (b+1)
    have hn : q ∉ seqList k := fun hh =>
      (by omega : ¬q ≤ b) (hb (by simpa using hh))
    rw [pick,if_pos h]
    let S : Set ℕ := {p | p.Prime ∧ p ∉ seqList k}
    have ha := Nat.sInf_mem (s := S) ⟨q,hprime,hn⟩
    exact ⟨ha.1.pos,ha.2⟩
  · exact ⟨(pick_B h).1,(pick_B h).2.2⟩

theorem seq_nodup (k : ℕ) : (seqList k).Nodup := by
  induction k with
  | zero => simp [seqList]
  | succ k ih =>
    rw [grow,List.nodup_append_comm]
    simpa using And.intro (novel_positive k).2 ih

theorem bounded_missing {s t P : ℕ} (hs : s.Prime) (ht : t.Prime) (hst : s < t)
    (gap : ∀ p : ℕ, p.Prime → p < t → p ≤ s) (hP : P.Prime) (htP : t < P)
    (k : ℕ) (hn : s ∉ seqList k) :
    ∀ x ∈ seqList k, 1 ≤ x ∧ x ≤ s*P := by
  induction k with
  | zero =>
    intro x hx
    change x ∈ [1] at hx
    simp at hx
    rw [hx]
    exact ⟨le_rfl,Nat.mul_pos hs.pos hP.pos⟩
  | succ k ih =>
    have hn' : s ∉ seqList k := fun h => hn (mem_succ.2 (Or.inl h))
    intro x hx
    obtain (hx | rfl) := mem_succ.1 hx
    · exact ih hn' _ hx
    refine ⟨(novel_positive k).1,?_⟩
    by_cases ha : IsPrimorial (rad (tail k))
    · exact (pick_A ha hs hn').2.trans (Nat.le_mul_of_pos_right s hP.pos)
    have hrow := below_prime_lt (gpf_nonprimorial ha)
    change (row k).Prime ∧ row k < gpf (tail k) at hrow
    have fac := prime_factor_barrier hs ht hst gap k hn'
    have hgt : gpf (tail k) ≤ t := csSup_le' (fun _ h => fac _ (tail_mem k) _ h)
    have hq := gap _ hrow.1 (hrow.2.trans_le hgt)
    have hnot : row k * P ∉ seqList k := by
      intro h
      have hfac := hP.mem_primeFactors (dvd_mul_left P (row k)) (Nat.mul_ne_zero hrow.1.ne_zero hP.ne_zero)
      exact htP.not_ge (fac _ h _ hfac)
    exact (pick_B_le ha (Nat.mul_pos hrow.1.pos hP.pos) (dvd_mul_right _ _) hnot).trans
      (Nat.mul_le_mul_right _ hq)

/-- Since s itself is missing, a prefix avoiding s occupies strictly fewer
than s*P places among 1,...,s*P. -/
theorem missing_length {s t P : ℕ} (hs : s.Prime) (ht : t.Prime) (hst : s < t)
    (gap : ∀ p : ℕ, p.Prime → p < t → p ≤ s) (hP : P.Prime) (htP : t < P)
    (k : ℕ) (hn : s ∉ seqList k) : k+1 < s*P := by
  have hm : insert s (seqList k).toFinset ⊆ Finset.Icc 1 (s*P) := by
    intro x hx
    rcases Finset.mem_insert.1 hx with rfl | h
    · exact Finset.mem_Icc.2 ⟨hs.pos, Nat.le_mul_of_pos_right _ hP.pos⟩
    · exact Finset.mem_Icc.2 (bounded_missing hs ht hst gap hP htP k hn x (List.mem_toFinset.1 h))
  have hc := Finset.card_le_card hm
  rw [Finset.card_insert_of_notMem (by simpa using hn),
      List.toFinset_card_of_nodup (seq_nodup k), length_seq, Nat.card_Icc] at hc
  omega

/-- A prime s appears no later than the positive index s*P, for any prime P
strictly larger than the immediate successor-prime t of s. -/
theorem prime_present_by {s t P : ℕ} (hs : s.Prime) (ht : t.Prime) (hst : s < t)
    (gap : ∀ p : ℕ, p.Prime → p < t → p ≤ s) (hP : P.Prime) (htP : t < P) :
    ∃ j : ℕ, 1 ≤ j ∧ j ≤ s*P ∧ a j = s := by
  have hpos := Nat.mul_pos hs.pos hP.pos
  have hm : s ∈ seqList (s*P-1) := by
    by_contra hn
    have hlt := missing_length hs ht hst gap hP htP _ hn
    omega
  obtain ⟨j,hj,hle,he⟩ := mem_index hm
  exact ⟨j,hj,by omega,he⟩

theorem prime_presence {s : ℕ} (hs : s.Prime) : ∃ j : ℕ, 1 ≤ j ∧ a j = s := by
  let S : Set ℕ := {p | p.Prime ∧ s < p}
  obtain ⟨r,hr,hrp⟩ := Nat.exists_infinite_primes (s+1)
  let t := sInf S
  have ht : t.Prime ∧ s < t := Nat.sInf_mem (s := S) ⟨r,hrp,by omega⟩
  have gap (p : ℕ) (hp : p.Prime) (hpt : p < t) : p ≤ s := by
    by_contra! hh
    exact hpt.not_ge (Nat.sInf_le (s := S) ⟨hp,hh⟩)
  obtain ⟨P,hP,hpP⟩ := Nat.exists_infinite_primes (t+1)
  obtain ⟨j,hj,_,he⟩ := prime_present_by hs ht.1 ht.2 gap hpP (by omega : t < P)
  exact ⟨j,hj,he⟩

theorem seq_prefix {i k : ℕ} (hik : i ≤ k) : seqList i ⊆ seqList k := by
  induction k with
  | zero =>
    rw [Nat.le_zero.1 hik]
    exact List.Subset.refl _
  | succ k ih =>
    rcases Nat.eq_or_lt_of_le hik with h | h
    · rw [h]
      exact List.Subset.refl _
    · intro x hx
      exact mem_succ.2 (Or.inl (ih (by omega) hx))

theorem term_ne_later {i j : ℕ} (hi : 1 ≤ i) (hij : i < j) : a i ≠ a j := by
  obtain ⟨v,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : i ≠ 0)
  obtain ⟨k,hk⟩ : ∃ k, j=k+2 := ⟨j-2,by omega⟩
  subst j
  rw [a_tail, a_tail, tail_succ]
  intro he
  exact (novel_positive k).2 (he ▸ seq_prefix (show v ≤ k by omega) (tail_mem v))

/-- The prime-valued subsequence at positive indices is strictly increasing. -/
theorem strictly_ordered_primes {i j : ℕ} (hi : 1 ≤ i) (hij : i < j)
    (hpi : (a i).Prime) (hpj : (a j).Prime) : a i < a j := by
  rcases lt_or_gt_of_ne (term_ne_later hi hij) with h | h
  · exact h
  · obtain ⟨k,hk,hki,he⟩ := prime_index_order hpj hpi h
    exact False.elim (term_ne_later hk (hki.trans hij) he)

/-- The first conjunct of the official permutation conjecture. -/
theorem positive_terms : ∀ n : ℕ, 1 ≤ n → 1 ≤ a n := by
  intro n hn
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  rw [a_tail]
  cases k with
  | zero => decide
  | succ k => exact (tail_succ k).symm ▸ (novel_positive k).1

/-- Every prime satisfies the unique occurrence conclusion of the conjecture. -/
theorem prime_unique {s : ℕ} (hs : s.Prime) : ∃! n : ℕ, 1 ≤ n ∧ a n = s := by
  obtain ⟨j,hj,hjs⟩ := prime_presence hs
  refine ⟨j, ⟨hj,hjs⟩, ?_⟩
  rintro i ⟨hi,his⟩
  rcases lt_trichotomy i j with h | h | h
  · exact (term_ne_later hi h (his.trans hjs.symm)).elim
  · exact h
  · exact (term_ne_later hj h (hjs.trans his.symm)).elim

#print axioms positive_terms
#print axioms prime_unique
#print axioms strictly_ordered_primes
#print axioms prime_present_by
#print axioms prime_presence
end Funnel

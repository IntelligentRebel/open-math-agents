import FirstPrime

namespace Funnel
open OMA.S_oeis_a372368

/-- Before s appears, every earlier term lies in the interval with endpoint
max s (prevPrime(s)*nextPrime(s)). -/
theorem adjacent_interval {s t : ℕ} (hs : s.Prime) (ht : t.Prime) (hst : s < t)
    (gap : ∀ p : ℕ, p.Prime → p < t → p ≤ s)
    (k : ℕ) (hn : s ∉ seqList k) :
    ∀ x ∈ seqList k, 1 ≤ x ∧ x ≤ max s (primeBelow s * t) := by
  induction k with
  | zero =>
    intro x hx
    change x ∈ [1] at hx
    simp at hx
    rw [hx]
    exact ⟨le_rfl,hs.pos.trans_le (le_max_left ..)⟩
  | succ k ih =>
    have hn' : s ∉ seqList k := fun h => hn (mem_succ.2 (Or.inl h))
    intro x hx
    rcases mem_succ.1 hx with hx | rfl
    · exact ih hn' _ hx
    refine ⟨(novel_positive k).1,?_⟩
    by_cases ha : IsPrimorial (rad (tail k))
    · exact (pick_A ha hs hn').2.trans (le_max_left ..)
    have hrow := below_prime_lt (gpf_nonprimorial ha)
    change (row k).Prime ∧ row k < gpf (tail k) at hrow
    have fac := prime_factor_barrier hs ht hst gap k hn'
    have hgt : gpf (tail k) ≤ t := csSup_le' (fun _ h => fac _ (tail_mem k) _ h)
    have hq := gap _ hrow.1 (hrow.2.trans_le hgt)
    have hqs : row k < s := lt_of_le_of_ne hq (by
      intro he
      exact hn (mem_succ.2 (Or.inr (row_choice ha he hs hn').symm)))
    have hnot : row k * t ∉ seqList k := by
      intro hm
      have he := gate_tail hs ht hst gap hrow.1 hqs k hn' hm
      have hg := (composite_row hrow.1 hs ht hqs hst gap).2
      exact hqs.ne (show row k = s by
        change primeBelow (gpf (tail k)) = s
        rw [he,hg])
    have hr : row k ≤ primeBelow s := le_csSup (below_bdd s) ⟨hrow.1,hqs⟩
    exact (pick_B_le ha (Nat.mul_pos hrow.1.pos ht.pos) (dvd_mul_right _ _) hnot).trans
      ((Nat.mul_le_mul_right t hr).trans (le_max_right ..))

/-- For s≥3 the bound equals the product of the two primes immediately
adjacent to s. At s=2 the max keeps the endpoint equal to two. -/
theorem prime_by_adjacent {s t : ℕ} (hs : s.Prime) (ht : t.Prime) (hst : s < t)
    (gap : ∀ p : ℕ, p.Prime → p < t → p ≤ s) :
    ∃ j : ℕ, 1 ≤ j ∧ j ≤ max s (primeBelow s * t) ∧ a j = s := by
  let B := max s (primeBelow s * t)
  have hsB : s ≤ B := le_max_left .. 
  have hB : 1 ≤ B := hs.pos.trans_le hsB
  have hm : s ∈ seqList (B-1) := by
    by_contra hn
    have hm : insert s (seqList (B-1)).toFinset ⊆ Finset.Icc 1 B := by
      intro x hx
      rcases Finset.mem_insert.1 hx with rfl | h
      · exact Finset.mem_Icc.2 ⟨hs.pos,hsB⟩
      · exact Finset.mem_Icc.2 (adjacent_interval hs ht hst gap _ hn x (List.mem_toFinset.1 h))
    have hc := Finset.card_le_card hm
    rw [Finset.card_insert_of_notMem (by simpa using hn),
      List.toFinset_card_of_nodup (seq_nodup _), length_seq, Nat.card_Icc] at hc
    omega
  obtain ⟨j,hj,hle,he⟩ := mem_index hm
  exact ⟨j,hj,by change j ≤ B; omega,he⟩

theorem prime_by_neighbors {s t : ℕ} (hs : s.Prime) (hs3 : 3 ≤ s)
    (ht : t.Prime) (hst : s < t) (gap : ∀ p : ℕ, p.Prime → p < t → p ≤ s) :
    ∃ j : ℕ, 1 ≤ j ∧ j ≤ primeBelow s * t ∧ a j = s := by
  have hrow := (below_prime_lt (by omega : 2 < s)).1.pos
  have hle := hst.le.trans (Nat.le_mul_of_pos_left t hrow)
  simpa [max_eq_right hle] using prime_by_adjacent hs ht hst gap

#print axioms prime_by_adjacent
#print axioms prime_by_neighbors
end Funnel

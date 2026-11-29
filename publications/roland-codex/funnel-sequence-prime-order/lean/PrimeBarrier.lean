import FunnelBase

namespace Funnel
open OMA.S_oeis_a372368

theorem row_choice {k s : ℕ} (h : ¬ IsPrimorial (rad (tail k)))
    (hr : row k = s) (hs : s.Prime) (hn : s ∉ seqList k) : pick k = s := by
  apply le_antisymm
  · exact pick_B_le h hs.pos (hr ▸ dvd_refl _) hn
  · exact Nat.le_of_dvd (pick_B h).1 (hr ▸ (pick_B h).2.1)

/-- If a smaller prime q multiplied by the next prime t has appeared while s
is absent, q*t is still the final term: its immediate successor would be s. -/
theorem gate_tail {s t q : ℕ} (hs : s.Prime) (ht : t.Prime) (hst : s < t)
    (gap : ∀ p : ℕ, p.Prime → p < t → p ≤ s) (hq : q.Prime) (hqs : q < s)
    (k : ℕ) (hn : s ∉ seqList k) (hm : q*t ∈ seqList k) : tail k=q*t := by
  induction k with
  | zero =>
    change q*t ∈ [1] at hm
    simp at hm
    have := hq.two_le
    have := ht.two_le
    nlinarith
  | succ k ih =>
    rcases mem_succ.1 hm with hm | hm
    · have hn' : s ∉ seqList k := fun h => hn (mem_succ.2 (Or.inl h))
      have hz := ih hn' hm
      obtain ⟨hb,hr⟩ := composite_row hq hs ht hqs hst gap
      have hb' : ¬IsPrimorial (rad (tail k)) := hz ▸ hb
      have hr' : row k = s := by unfold row; rw [hz,hr]
      have eqs := row_choice hb' hr' hs hn'
      exact (hn (mem_succ.2 (Or.inr eqs.symm))).elim
    · exact (tail_succ k).trans hm.symm

/-- All prime factors in the official prefix lie at most at the next prime t
while the prime s is absent. -/
theorem prime_factor_barrier {s t : ℕ} (hs : s.Prime) (ht : t.Prime) (hst : s < t)
    (gap : ∀ p : ℕ, p.Prime → p < t → p ≤ s) (k : ℕ) (hn : s ∉ seqList k) :
    ∀ x ∈ seqList k, ∀ p ∈ x.primeFactors, p ≤ t := by
  induction k with
  | zero =>
    intro x hx p hp
    change x ∈ [1] at hx
    simp at hx
    simp [hx] at hp
  | succ k ih =>
    have hn' : s ∉ seqList k := fun h => hn (mem_succ.2 (Or.inl h))
    have old := ih hn'
    intro x hx p hp
    obtain (hx | rfl) := mem_succ.1 hx
    · exact old x hx p hp
    by_cases hA : IsPrimorial (rad (tail k))
    · exact (Nat.le_of_mem_primeFactors hp).trans ((pick_A hA hs hn').2.trans hst.le)
    have hbelow := below_prime_lt (gpf_nonprimorial hA)
    change (row k).Prime ∧ row k < gpf (tail k) at hbelow
    have hg : gpf (tail k) ≤ t := csSup_le' (fun _ h => old _ (tail_mem k) _ h)
    have hq := gap _ hbelow.1 (hbelow.2.trans_le hg)
    have hne : row k ≠ s := by
      intro hh
      exact hn (mem_succ.2 (Or.inr (row_choice hA hh hs hn').symm))
    have hqs := lt_of_le_of_ne hq hne
    by_contra! htp
    have hgatemem : row k * t ∈ seqList k := by
      by_contra ha
      have bound := pick_B_le hA (Nat.mul_pos hbelow.1.pos ht.pos) (dvd_mul_right _ _) ha
      obtain ⟨z,hz⟩ := (pick_B hA).2.1
      have hpq : ¬p ∣ row k := fun hd =>
        htp.not_ge ((Nat.le_of_dvd hbelow.1.pos hd).trans (hq.trans hst.le))
      have hpz : p ∣ z := ((Nat.prime_of_mem_primeFactors hp).dvd_mul.1
          (hz ▸ Nat.dvd_of_mem_primeFactors hp)).resolve_left hpq
      have hzpos : 0 < z := by
        have hxpos := (pick_B hA).1
        rw [hz,mul_pos_iff_of_pos_left hbelow.1.pos] at hxpos
        exact hxpos
      have htz := htp.trans_le (Nat.le_of_dvd hzpos hpz)
      rw [hz] at bound
      exact (Nat.mul_lt_mul_of_pos_left htz hbelow.1.pos).not_ge bound
    have htail := gate_tail hs ht hst gap hbelow.1 hqs k hn' hgatemem
    have hr := (composite_row hbelow.1 hs ht hqs hst gap).2
    exact hne (show row k = s by
      change primeBelow (gpf (tail k)) = s
      rw [htail,hr])

/-- The rule never outputs a larger prime while s is missing, including when
the prime output comes from the least-novel-multiple branch. -/
theorem prime_before_pick {s k : ℕ} (hs : s.Prime) (hr : (pick k).Prime)
    (hlt : s < pick k) : s ∈ seqList k := by
  by_contra hn
  let primes : Set ℕ := {p | p.Prime ∧ s < p}
  obtain ⟨P,hP,hPprime⟩ := Nat.exists_infinite_primes (s+1)
  have nonempty : primes.Nonempty := ⟨P,hPprime,by omega⟩
  let t := sInf primes
  have ht : t.Prime ∧ s<t := Nat.sInf_mem nonempty
  have gap (p : ℕ) (hp : p.Prime) (hpt : p<t) : p ≤ s := by
    by_contra! hh
    exact hpt.not_ge (Nat.sInf_le (s := primes) ⟨hp,hh⟩)
  by_cases ha : IsPrimorial (rad (tail k))
  · exact hlt.not_ge (pick_A ha hs hn).2
  have hbelow := below_prime_lt (gpf_nonprimorial ha)
  change (row k).Prime ∧ row k < gpf (tail k) at hbelow
  have hg : gpf (tail k) ≤ t :=
    csSup_le' (fun _ h => prime_factor_barrier hs ht.1 ht.2 gap k hn _ (tail_mem k) _ h)
  have he := (Nat.prime_dvd_prime_iff_eq hbelow.1 hr).1 (pick_B ha).2.1
  exact hlt.not_ge (he ▸ gap _ hbelow.1 (hbelow.2.trans_le hg))

theorem a_tail (k : ℕ) : a (k+1)=tail k := by
  unfold a tail
  rw [grow]
  simp only [Nat.add_sub_cancel,length_seq]
  exact List.getD_append _ _ _ _ (by simp)

theorem mem_index {k x : ℕ} (hm : x ∈ seqList k) :
    ∃ j : ℕ, 1 ≤ j ∧ j ≤ k+1 ∧ a j=x := by
  induction k with
  | zero =>
    change x ∈ [1] at hm
    simp at hm
    subst x
    exact ⟨1,le_rfl,le_rfl,a_tail 0⟩
  | succ k ih =>
    rcases mem_succ.1 hm with h | h
    · obtain ⟨j,hj,hj',hjx⟩ := ih h
      exact ⟨j,hj,by omega,hjx⟩
    · exact ⟨k+2,by omega,le_rfl,(a_tail (k+1)).trans ((tail_succ k).trans h.symm)⟩

/-- Every smaller prime occurs at a strictly earlier positive index than any
given prime-valued term of the original sequence. -/
theorem prime_index_order {s n : ℕ} (hs : s.Prime) (hr : (a n).Prime)
    (hlt : s < a n) : ∃ j : ℕ, 1 ≤ j ∧ j < n ∧ a j = s := by
  cases n with
  | zero => exact (Nat.not_prime_one hr).elim
  | succ n =>
    cases n with
    | zero => rw [a_tail] at hr; exact (Nat.not_prime_one hr).elim
    | succ k =>
      rw [a_tail,tail_succ] at hr hlt
      obtain ⟨j,hj,hj',hjx⟩ := mem_index (prime_before_pick hs hr hlt)
      exact ⟨j,hj,by omega,hjx⟩

#print axioms prime_factor_barrier
#print axioms prime_index_order
end Funnel

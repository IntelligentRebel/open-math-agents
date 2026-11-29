import OMAStatements.S_oeis_a372368

namespace OMA.R_oeis_a372368_R1
open OMA.S_oeis_a372368

/-- Each prime p is the selected divisor at p distinct least-unused-multiple steps. -/
def H1 : Prop :=
  ∀ p : ℕ, p.Prime → ∃ I : Fin p → ℕ, Function.Injective I ∧
    ∀ j, ¬IsPrimorial (rad (a (I j+1))) ∧ primeBelow (gpf (a (I j+1))) = p

/-- Coverage for integers whose largest prime factor is below their square root. -/
def H2 : Prop :=
  ∀ x : ℕ, 1 < x → (gpf x)^2 < x → ∃ n : ℕ, 1 ≤ n ∧ a n=x

lemma seq_length (k : ℕ) : (seqList k).length=k+1 := by
  induction k with
  | zero => rfl
  | succ k ih => simp [seqList,ih]

lemma end_term (k : ℕ) : a (k+1)=(seqList k).getD ((seqList k).length-1) 0 := by
  unfold a
  rw [seqList]
  simp only [Nat.add_sub_cancel,seq_length]
  exact List.getD_append _ _ _ _ (by rw [seq_length]; omega)

open Classical in
lemma next_term (k : ℕ) : a (k+2) = if IsPrimorial (rad (a (k+1))) then
    sInf {p : ℕ | p.Prime ∧ p ∉ seqList k} else sInf {x : ℕ | 0<x ∧
    primeBelow (gpf (a (k+1))) ∣ x ∧ x ∉ seqList k} := by
  rw [end_term (k+1),seqList,end_term k]
  simp

lemma append_term (k : ℕ) : seqList (k+1)=seqList k ++ [a (k+2)] := by
  classical
  rw [next_term,end_term k]
  rfl

lemma term_mem {n k : ℕ} (hn : 1 ≤ n) (hnk : n ≤ k+1) : a n ∈ seqList k := by
  induction k with
  | zero =>
    have he : n=1 := by omega
    rw [he]
    decide
  | succ k ih =>
    rw [append_term]
    rcases eq_or_lt_of_le hnk with he | h
    · simp [he]
    · exact List.mem_append_left _ (ih (by omega))

lemma mem_term {k x : ℕ} (hm : x ∈ seqList k) : ∃ n : ℕ, 1 ≤ n ∧ a n=x := by
  induction k with
  | zero =>
    change x ∈ [1] at hm
    simp at hm
    subst x
    exact ⟨1,le_rfl,rfl⟩
  | succ k ih =>
    rw [append_term] at hm
    rcases List.mem_append.1 hm with h | h
    · exact ih h
    · exact ⟨k+2,by omega,(List.mem_singleton.1 h).symm⟩

lemma gpf_nonprimorial {x : ℕ} (h : ¬IsPrimorial (rad x)) : 2 < gpf x := by
  by_contra! hle
  have bound {p : ℕ} (hp : p ∈ x.primeFactors) : p=2 :=
    le_antisymm (le_trans (le_csSup x.primeFactors.finite_toSet.bddAbove hp) hle)
      (Nat.prime_of_mem_primeFactors hp).two_le
  by_cases hh : 2 ∈ x.primeFactors
  · have he : x.primeFactors={2} := by
      ext p
      simpa using (show p ∈ x.primeFactors ↔ p=2 from ⟨bound, fun e => e ▸ hh⟩)
    exact h ⟨2, by simp [rad,he]⟩
  · have he : x.primeFactors=∅ := Finset.eq_empty_iff_forall_notMem.mpr
        (fun p hp => hh (bound hp ▸ hp))
    exact h ⟨0, by simp [rad,he]⟩

lemma next_multiple {k : ℕ} (h : ¬IsPrimorial (rad (a (k+1)))) :
    0 < a (k+2) ∧ primeBelow (gpf (a (k+1))) ∣ a (k+2) ∧ a (k+2) ∉ seqList k := by
  classical
  let q := primeBelow (gpf (a (k+1)))
  let S : Set ℕ := {p : ℕ | p.Prime ∧ p < gpf (a (k+1))}
  have hq : q ∈ S := Nat.sSup_mem (s := S) ⟨2,Nat.prime_two,gpf_nonprimorial h⟩
      ⟨gpf (a (k+1)),fun _ hp => hp.2.le⟩
  obtain ⟨b,hb⟩ := (seqList k).toFinset.finite_toSet.bddAbove
  have hqpos := hq.1.pos
  have habove : b < q*(b+1) := by nlinarith
  rw [next_term,if_neg h]
  apply Nat.sInf_mem (s := {x : ℕ | 0<x ∧ q ∣ x ∧ x ∉ seqList k})
  refine ⟨q*(b+1),by omega,dvd_mul_right _ _,?_⟩
  exact fun hm => habove.not_ge (hb (by simpa using hm))

lemma next_pos_novel (k : ℕ) : 0 < a (k+2) ∧ a (k+2) ∉ seqList k := by
  classical
  by_cases h : IsPrimorial (rad (a (k+1)))
  · obtain ⟨b,hb⟩ := (seqList k).toFinset.finite_toSet.bddAbove
    obtain ⟨q,hq,hprime⟩ := Nat.exists_infinite_primes (b+1)
    have hn : q ∉ seqList k := fun hh =>
      (by omega : ¬q ≤ b) (hb (by simpa using hh))
    rw [next_term,if_pos h]
    let S : Set ℕ := {p | p.Prime ∧ p ∉ seqList k}
    have ha := Nat.sInf_mem (s := S) ⟨q,hprime,hn⟩
    exact ⟨ha.1.pos,ha.2⟩
  · exact ⟨(next_multiple h).1,(next_multiple h).2.2⟩

lemma ne_later {i j : ℕ} (hi : 1 ≤ i) (hij : i < j) : a i ≠ a j := by
  obtain ⟨k,hk⟩ : ∃ k, j=k+2 := ⟨j-2,by omega⟩
  subst j
  intro he
  exact (next_pos_novel k).2 (he ▸ term_mem hi (show i ≤ k+1 by omega))

lemma small_multiple (h1 : H1) {p j : ℕ} (hp : p.Prime) (hj : 0 < j) (hle : j ≤ p) :
    ∃ n : ℕ, 1 ≤ n ∧ a n=p*j := by
  classical
  by_contra hm
  obtain ⟨I,hI,rows⟩ := h1 p hp
  have one (k : Fin p) : ∃ m, 0 < m ∧ m < j ∧ a (I k+2)=p*m := by
    obtain ⟨ha,hr⟩ := rows k
    obtain ⟨hx,hd,_⟩ := next_multiple ha
    rw [hr] at hd
    obtain ⟨m,he⟩ := hd
    have hnot : p*j ∉ seqList (I k) := fun hh => hm (mem_term hh)
    have hbound : a (I k+2) ≤ p*j := by
      rw [next_term,if_neg ha,hr]
      exact Nat.sInf_le ⟨Nat.mul_pos hp.pos hj,dvd_mul_right _ _,hnot⟩
    have hpos : 0 < m := by
      rwa [he,mul_pos_iff_of_pos_left hp.pos] at hx
    have hne : m ≠ j := fun h => hm ⟨I k+2,by omega,h ▸ he⟩
    exact ⟨m,hpos,lt_of_le_of_ne (Nat.le_of_mul_le_mul_left (he ▸ hbound) hp.pos) hne,he⟩
  choose m hp' hlt he using one
  let f : Fin p → Fin (j-1) := fun k => ⟨m k-1,by have := hp' k; have := hlt k; omega⟩
  have hf : Function.Injective f := by
    intro u v hh
    have hh' := congrArg Fin.val hh
    change m u-1=m v-1 at hh'
    have hu := hp' u
    have hv := hp' v
    have heq : m u=m v := by omega
    have hae : a (I u+2)=a (I v+2) := (he u).trans ((congrArg (p*·) heq).trans (he v).symm)
    apply hI
    rcases lt_trichotomy (I u) (I v) with h | h | h
    · exact (ne_later (i := I u+2) (j := I v+2) (by omega) (by omega) hae).elim
    · exact h
    · exact (ne_later (i := I v+2) (j := I u+2) (by omega) (by omega) hae.symm).elim
  have hc := Fintype.card_le_of_injective f hf
  simp only [Fintype.card_fin] at hc
  omega

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a372368.main := by
  intro h1 h2
  constructor
  · intro n hn
    rcases eq_or_lt_of_le hn with he | h
    · rw [← he]
      decide
    · obtain ⟨k,hk⟩ : ∃ k, n=k+2 := ⟨n-2,by omega⟩
      exact hk ▸ (next_pos_novel k).1
  · intro x hx
    have hex : ∃ n : ℕ, 1 ≤ n ∧ a n=x := by
      rcases eq_or_lt_of_le hx with he | h
      · exact ⟨1,le_rfl,he ▸ rfl⟩
      by_cases hs : (gpf x)^2 < x
      · exact h2 x h hs
      have hmem : gpf x ∈ x.primeFactors := Nat.sSup_mem (s := (x.primeFactors : Set ℕ))
        (Nat.nonempty_primeFactors.2 h) x.primeFactors.finite_toSet.bddAbove
      have hp := Nat.prime_of_mem_primeFactors hmem
      obtain ⟨k,hk⟩ := Nat.dvd_of_mem_primeFactors hmem
      have hkp : 0 < k := by
        by_contra! he
        simp [Nat.le_zero.1 he] at hk
        omega
      have hmul : gpf x * k ≤ gpf x * gpf x := by
        rw [← hk,← pow_two]
        omega
      obtain ⟨n,hn,he⟩ := small_multiple h1 hp hkp (Nat.le_of_mul_le_mul_left hmul hp.pos)
      exact ⟨n,hn,he.trans hk.symm⟩
    obtain ⟨n,hn,he⟩ := hex
    refine ⟨n,⟨hn,he⟩,?_⟩
    rintro i ⟨hi,hix⟩
    rcases lt_trichotomy i n with h | h | h
    · exact (ne_later hi h (hix.trans he.symm)).elim
    · exact h
    · exact (ne_later hn h (he.trans hix.symm)).elim

end OMA.R_oeis_a372368_R1

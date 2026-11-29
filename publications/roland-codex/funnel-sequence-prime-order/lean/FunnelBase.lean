import OMAStatements.S_oeis_a372368

namespace Funnel
open OMA.S_oeis_a372368

noncomputable def tail (k : ℕ) := (seqList k).getD ((seqList k).length-1) 0
noncomputable def row (k : ℕ) := primeBelow (gpf (tail k))
noncomputable def pick (k : ℕ) := open Classical in
  if IsPrimorial (rad (tail k)) then sInf {p : ℕ | p.Prime ∧ p ∉ seqList k}
  else sInf {x : ℕ | 0 < x ∧ row k ∣ x ∧ x ∉ seqList k}

theorem grow (k : ℕ) : seqList (k+1)=seqList k ++ [pick k] := rfl

@[simp] theorem length_seq (k : ℕ) : (seqList k).length=k+1 := by
  induction k with
  | zero => rfl
  | succ k ih => simp [grow,ih]

@[simp] theorem tail_succ (k : ℕ) : tail (k+1)=pick k := by
  unfold tail
  rw [grow]
  simp

theorem mem_succ {k x : ℕ} : x ∈ seqList (k+1) ↔ x ∈ seqList k ∨ x=pick k := by
  simp [grow]

theorem tail_mem (k : ℕ) : tail k ∈ seqList k := by
  cases k with
  | zero => decide +revert
  | succ k => exact mem_succ.2 (Or.inr (tail_succ k))

theorem below_bdd (g : ℕ) : BddAbove {p : ℕ | p.Prime ∧ p<g} :=
  ⟨g, fun _ h => h.2.le⟩

theorem below_prime_lt {g : ℕ} (h : 2 < g) :
    (primeBelow g).Prime ∧ primeBelow g < g :=
  Nat.sSup_mem (s := {p : ℕ | p.Prime ∧ p < g}) ⟨2,Nat.prime_two,h⟩ (below_bdd g)

theorem below_eq {s t : ℕ} (hs : s.Prime) (hst : s<t)
    (gap : ∀ p : ℕ, p.Prime → p < t → p ≤ s) : primeBelow t=s := by
  apply le_antisymm
  · exact csSup_le (s := {p : ℕ | p.Prime ∧ p < t}) ⟨s,hs,hst⟩ (fun p h => gap p h.1 h.2)
  · exact le_csSup (below_bdd t) ⟨hs,hst⟩

theorem gpf_nonprimorial {x : ℕ} (h : ¬IsPrimorial (rad x)) : 2 < gpf x := by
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

theorem composite_row {q s t : ℕ} (hq : q.Prime) (hs : s.Prime) (ht : t.Prime)
    (hqs : q<s) (hst : s<t) (gap : ∀ p : ℕ, p.Prime → p < t → p ≤ s) :
    ¬IsPrimorial (rad (q*t)) ∧ primeBelow (gpf (q*t))=s := by
  have hqt := hqs.trans hst
  have he : (q*t).primeFactors={q,t} := by
    rw [Nat.primeFactors_mul hq.ne_zero ht.ne_zero,hq.primeFactors,ht.primeFactors]
    simp
  have hr : rad (q*t)=q*t := by simp [rad,he,hqt.ne]
  constructor
  · rintro ⟨k,hk⟩
    rw [hr] at hk
    have htk : t ≤ k := ht.dvd_primorial_iff.1 (hk ▸ dvd_mul_left t q)
    have hd : s ∣ q*t := hk ▸ hs.dvd_primorial_iff.2 (hst.le.trans htk)
    rcases hs.dvd_mul.1 hd with h | h
    · exact hqs.ne ((Nat.prime_dvd_prime_iff_eq hs hq).1 h).symm
    · exact hst.ne ((Nat.prime_dvd_prime_iff_eq hs ht).1 h)
  · have hg : gpf (q*t)=t := by
      unfold gpf
      rw [he]
      apply le_antisymm
      · apply csSup_le ⟨t,by simp⟩
        intro p hp
        simp at hp
        rcases hp with rfl | rfl <;> omega
      · apply le_csSup (Finset.finite_toSet _).bddAbove
        simp
    rw [hg]
    exact below_eq hs hst gap

theorem pick_A {k s : ℕ} (h : IsPrimorial (rad (tail k))) (hs : s.Prime)
    (hn : s ∉ seqList k) : (pick k).Prime ∧ pick k ≤ s := by
  classical
  rw [pick, if_pos h]
  let A : Set ℕ := {p | p.Prime ∧ p ∉ seqList k}
  have hm : s ∈ A := ⟨hs,hn⟩
  exact ⟨(Nat.sInf_mem ⟨s,hm⟩).1, Nat.sInf_le hm⟩

theorem pick_B {k : ℕ} (h : ¬IsPrimorial (rad (tail k))) :
    0 < pick k ∧ row k ∣ pick k ∧ pick k ∉ seqList k := by
  classical
  rw [pick,if_neg h]
  obtain ⟨b,hb⟩ := (seqList k).toFinset.finite_toSet.bddAbove
  have hrow := (below_prime_lt (gpf_nonprimorial h)).1.pos
  change 0 < row k at hrow
  have hmul : b < row k * (b+1) := by nlinarith
  apply Nat.sInf_mem (s := {x : ℕ | 0 < x ∧ row k ∣ x ∧ x ∉ seqList k})
  refine ⟨row k * (b+1), by omega, dvd_mul_right _ _, ?_⟩
  intro hm
  exact hmul.not_ge (hb (by simpa using hm))

theorem pick_B_le {k x : ℕ} (h : ¬IsPrimorial (rad (tail k))) (hx : 0<x)
    (hd : row k ∣ x) (hn : x ∉ seqList k) : pick k ≤ x := by
  classical
  rw [pick,if_neg h]
  exact Nat.sInf_le ⟨hx,hd,hn⟩

end Funnel

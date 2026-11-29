import FirstPrime

namespace Funnel
open OMA.S_oeis_a372368

def Occurs (x : ℕ) := ∃ i, tail i = x
def Segment (p : ℕ) := ∀ j, 0 < j → j ≤ p → Occurs (p*j)
def BAt (i p : ℕ) := ¬IsPrimorial (rad (tail i)) ∧ row i = p

theorem occurs_iff {x : ℕ} : Occurs x ↔ ∃ i, 1 ≤ i ∧ a i=x := by
  constructor
  · rintro ⟨k,hk⟩
    exact ⟨k+1,by omega,(a_tail k).trans hk⟩
  · rintro ⟨i,hi,hx⟩
    obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : i ≠ 0)
    exact ⟨k,(a_tail k).symm.trans hx⟩

theorem occurs_of_mem {x i : ℕ} (h : x ∈ seqList i) : Occurs x := by
  obtain ⟨k,hk,_,he⟩ := mem_index h
  exact occurs_iff.2 ⟨k,hk,he⟩

theorem tail_inj : Function.Injective tail := by
  intro i j he
  rcases lt_trichotomy i j with h | h | h
  · exact (term_ne_later (i := i+1) (j := j+1) (by omega) (by omega)
      ((a_tail i).trans (he.trans (a_tail j).symm))).elim
  · exact h
  · exact (term_ne_later (i := j+1) (j := i+1) (by omega) (by omega)
      ((a_tail j).trans (he.symm.trans (a_tail i).symm))).elim

theorem pick_inj : Function.Injective pick := by
  intro i j h
  have hh := tail_inj ((tail_succ i).trans (h.trans (tail_succ j).symm))
  omega

theorem small_product_gpf {r j : ℕ} (hr : r.Prime) (hj : 0 < j) (hle : j ≤ r) :
    gpf (r*j)=r := by
  apply le_antisymm
  · apply csSup_le'
    intro p hp
    have hh := (Nat.prime_of_mem_primeFactors hp).dvd_mul.1 (Nat.dvd_of_mem_primeFactors hp)
    rcases hh with h | h
    · exact Nat.le_of_dvd hr.pos h
    · exact (Nat.le_of_dvd hj h).trans hle
  · exact le_csSup (r*j).primeFactors.finite_toSet.bddAbove
      (hr.mem_primeFactors (dvd_mul_right _ _) (Nat.mul_ne_zero hr.ne_zero hj.ne'))

theorem small_product_bad {r j : ℕ} (hr : r.Prime) (hr5 : 5 ≤ r) (hj : 0 < j) (hle : j ≤ r) :
    ¬IsPrimorial (rad (r*j)) := by
  obtain ⟨z,hz⟩ := hr.odd_of_ne_two (by omega)
  obtain ⟨q,hq,hzq,hqz⟩ := Nat.exists_prime_lt_and_le_two_mul z (by omega)
  have hqt : 2 < q := by omega
  have hqr : q < r := by omega
  have h2qr : r < 2*q := by omega
  rintro ⟨m,hm⟩
  have hrd : r ∣ rad (r*j) := Finset.dvd_prod_of_mem id
      (hr.mem_primeFactors (dvd_mul_right _ _) (Nat.mul_ne_zero hr.ne_zero hj.ne'))
  have hrm := hr.dvd_primorial_iff.1 (hm ▸ hrd)
  have divide (p : ℕ) (hp : p.Prime) (hpr : p < r) : p ∣ j := by
    have h1 : p ∣ rad (r*j) := hm ▸ hp.dvd_primorial_iff.2 (hpr.le.trans hrm)
    have h2 : p ∣ r*j := h1.trans (Nat.prod_primeFactors_dvd _)
    exact (hp.dvd_mul.1 h2).resolve_left (fun hh => hpr.ne ((Nat.prime_dvd_prime_iff_eq hp hr).1 hh))
  have hd := ((Nat.coprime_primes Nat.prime_two hq).2 hqt.ne).mul_dvd_of_dvd_of_dvd
      (divide 2 Nat.prime_two (by omega)) (divide q hq hqr)
  exact h2qr.not_ge ((Nat.le_of_dvd hj hd).trans hle)

theorem small_forces_row {i r j : ℕ} (he : tail i = r*j) (hr : r.Prime)
    (hr5 : 5 ≤ r) (hj : 0 < j) (hle : j ≤ r) : BAt i (primeBelow r) := by
  constructor
  · rw [he]
    exact small_product_bad hr hr5 hj hle
  · unfold row
    rw [he,small_product_gpf hr hj hle]

/-- If some positive multiple q*j is permanently missing, any choice of row q
has the form q*m with 0<m<j. -/
theorem bounded_row {i q j : ℕ} (h : BAt i q) (hq : 0 < q) (hj : 0 < j)
    (hm : ¬Occurs (q*j)) : ∃ m, 0 < m ∧ m < j ∧ pick i=q*m := by
  have hnot : q*j ∉ seqList i := fun hh => hm (occurs_of_mem hh)
  have hle := pick_B_le h.1 (Nat.mul_pos hq hj) (h.2 ▸ dvd_mul_right q j) hnot
  obtain ⟨m,he⟩ := h.2 ▸ (pick_B h.1).2.1
  have hmp : 0 < m := by
    have hh := (pick_B h.1).1
    rw [he,mul_pos_iff_of_pos_left hq] at hh
    exact hh
  have hne : m ≠ j := fun hh => hm ⟨i+1,(tail_succ i).trans (he.trans (hh ▸ rfl))⟩
  exact ⟨m,hmp,lt_of_le_of_ne ((Nat.le_of_mul_le_mul_left (he ▸ hle) hq)) hne,he⟩

/-- h different choices of row q force each of its first h positive multiples. -/
theorem row_count {q h : ℕ} (hq : 0 < q) (I : Fin h → ℕ) (inj : Function.Injective I)
    (rows : ∀ k, BAt (I k) q) (j : ℕ) (hj : 0 < j) (hjh : j ≤ h) : Occurs (q*j) := by
  by_contra hm
  choose m hp hlt he using fun k => bounded_row (rows k) hq hj hm
  let f : Fin h → Fin (j-1) := fun k => ⟨m k-1,by have := hp k; have := hlt k; omega⟩
  have hf : Function.Injective f := by
    intro u v hh
    have hh' := congrArg Fin.val hh
    change m u-1=m v-1 at hh'
    have hu := hp u
    have hv := hp v
    have heq : m u=m v := by omega
    exact inj (pick_inj ((he u).trans ((congrArg (q*·) heq).trans (he v).symm)))
  have card := Fintype.card_le_of_injective f hf
  simp only [Fintype.card_fin] at card
  omega

theorem descend_segment {r : ℕ} (hr : r.Prime) (hr5 : 5 ≤ r) (seg : Segment r) :
    Segment (primeBelow r) := by
  have hp := below_prime_lt (by omega : 2 < r)
  choose I hI using (fun k : Fin r => seg (k.val+1) (by omega) (by omega))
  have hinj : Function.Injective I := by
    intro i j he
    have hh : r*(i.val+1)=r*(j.val+1) := (hI i).symm.trans (he ▸ hI j)
    apply Fin.ext
    have hh' := Nat.eq_of_mul_eq_mul_left hr.pos hh
    omega
  intro j hj hjp
  exact row_count hp.1.pos I hinj
    (fun k => small_forces_row (hI k) hr hr5 (by omega) (by omega)) j hj (hjp.trans hp.2.le)

#print axioms descend_segment
end Funnel

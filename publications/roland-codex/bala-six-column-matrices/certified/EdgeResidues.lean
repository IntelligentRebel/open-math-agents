import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.Nat.Choose.Factorization
import Mathlib.Data.Nat.Choose.Multinomial
import Mathlib.Tactic

namespace BalaArrayAudit

/-- In a finite family of distinct sets, positive edge residues below q cannot
have total weight q if every vertex degree is divisible by q. -/
theorem residue_lower_bound {V : Type*} [DecidableEq V]
    (edges : Finset (Finset V)) (w : Finset V → ℕ) (q : ℕ)
    (small : ∀ e ∈ edges, w e < q)
    (positive : ∃ e ∈ edges, 0 < w e)
    (total : q ∣ ∑ e ∈ edges, w e)
    (degrees : ∀ v : V, q ∣ ∑ e ∈ edges.filter (v ∈ ·), w e) :
    2 * q ≤ ∑ e ∈ edges, w e := by
  classical
  obtain ⟨e, he, hp⟩ := positive
  have positiveSum : 0 < ∑ f ∈ edges, w f :=
    hp.trans_le (Finset.single_le_sum (fun _ _ => Nat.zero_le _) he)
  by_contra! smallSum
  have eq_q : ∑ f ∈ edges, w f = q := by
    obtain ⟨k, hk⟩ := total
    by_cases hk2 : 2 ≤ k
    · exact False.elim (smallSum.not_ge (by
        simpa [hk, Nat.mul_comm] using Nat.mul_le_mul_left q hk2))
    · interval_cases k <;> simp_all
  have other : ∃ f ∈ edges, f ≠ e ∧ 0 < w f := by
    by_contra! h
    have lone : ∑ f ∈ edges, w f = w e :=
      Finset.sum_eq_single e (fun f hf hne => Nat.eq_zero_of_le_zero (h f hf hne))
        (fun hne => False.elim (hne he))
    have := small e he
    omega
  obtain ⟨f, hf, hne, hfpos⟩ := other
  have nesting (a b : Finset V) (ha : a ∈ edges) (hb : b ∈ edges)
      (wa : 0 < w a) (wb : 0 < w b) : a ⊆ b := by
    intro v hva
    by_contra hvb
    have ltDegree : (∑ g ∈ edges.filter (v ∈ ·), w g) < ∑ g ∈ edges, w g :=
      Finset.sum_lt_sum_of_subset (Finset.filter_subset _ _) hb
        (by simpa [hb] using hvb) wb (fun _ _ _ => Nat.zero_le _)
    have posDegree : 0 < ∑ g ∈ edges.filter (v ∈ ·), w g :=
      wa.trans_le (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_filter.mpr ⟨ha,hva⟩))
    have := Nat.le_of_dvd posDegree (degrees v)
    omega
  exact hne (Finset.Subset.antisymm (nesting f e hf he hfpos hp) (nesting e f he hf hp hfpos))

/-- The fifteen edge types used as possible rows for A172572. -/
theorem six_column_residues (w : Finset (Fin 6) → ℕ) (q : ℕ)
    (small : ∀ e ∈ (Finset.univ : Finset (Fin 6)).powersetCard 2, w e < q)
    (positive : ∃ e ∈ (Finset.univ : Finset (Fin 6)).powersetCard 2, 0 < w e)
    (total : q ∣ ∑ e ∈ (Finset.univ : Finset (Fin 6)).powersetCard 2, w e)
    (degrees : ∀ v : Fin 6, q ∣ ∑ e ∈
      ((Finset.univ : Finset (Fin 6)).powersetCard 2).filter (v ∈ ·), w e) :
    2 * q ≤ ∑ e ∈ (Finset.univ : Finset (Fin 6)).powersetCard 2, w e :=
  residue_lower_bound _ w q small positive total degrees

/-- Each active modulus contributes at least two units to the difference
of the floor sums in Legendre's factorial valuation formula. -/
theorem floor_sum_two_carries {V : Type*} [DecidableEq V]
    (edges : Finset (Finset V)) (m : Finset V → ℕ) (q : ℕ) (hq : 0 < q)
    (active : ∃ e ∈ edges, ¬ q ∣ m e)
    (total : q ∣ ∑ e ∈ edges, m e)
    (degrees : ∀ v : V, q ∣ ∑ e ∈ edges.filter (v ∈ ·), m e) :
    2 + ∑ e ∈ edges, m e / q ≤ (∑ e ∈ edges, m e) / q := by
  classical
  have transfer (S : Finset (Finset V)) (h : q ∣ ∑ e ∈ S, m e) :
      q ∣ ∑ e ∈ S, m e % q := by
    rw [Nat.dvd_iff_mod_eq_zero, ← Finset.sum_nat_mod]
    exact Nat.mod_eq_zero_of_dvd h
  have lower := residue_lower_bound edges (fun e => m e % q) q
    (fun e _ => Nat.mod_lt _ hq)
    (by obtain ⟨e, he, ha⟩ := active
        exact ⟨e, he, Nat.pos_of_ne_zero (fun h => ha (Nat.dvd_of_mod_eq_zero h))⟩)
    (transfer _ total) (fun v => transfer _ (degrees v))
  have split : (∑ e ∈ edges, m e % q) + (∑ e ∈ edges, m e / q) * q =
      ∑ e ∈ edges, m e := by
    rw [Finset.sum_mul, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun e _ => by simpa [Nat.mul_comm] using Nat.mod_add_div (m e) q)
  apply (Nat.le_div_iff_mul_le hq).mpr
  rw [Nat.add_mul, ← split]
  exact Nat.add_le_add_right lower _


/-- The multinomial weight of an individual edge profile has at least
two p-adic carries per active level s < i ≤ r. -/
theorem profile_pow_dvd {V : Type*} [DecidableEq V]
    (edges : Finset (Finset V)) (m : Finset V → ℕ) {p s r : ℕ} (hp : p.Prime)
    (active : ∃ e ∈ edges, ¬ p ^ (s + 1) ∣ m e)
    (total : p ^ r ∣ ∑ e ∈ edges, m e)
    (degrees : ∀ v : V, p ^ r ∣ ∑ e ∈ edges.filter (v ∈ ·), m e) :
    p ^ (2 * (r-s)) ∣ Nat.multinomial edges m := by
  classical
  let N := ∑ e ∈ edges, m e
  let B := max (Nat.log p N) r + 1
  let levels := Finset.Ico 1 B
  let floors := fun i => ∑ e ∈ edges, m e / p ^ i
  let carry := fun i => N / p ^ i - floors i
  have leTotal (e) (he : e ∈ edges) : m e ≤ N :=
    Finset.single_le_sum (fun _ _ => Nat.zero_le _) he
  have base (i : ℕ) : floors i ≤ N / p ^ i := by
    apply (Nat.le_div_iff_mul_le (pow_pos hp.pos i)).mpr
    simp only [floors, N, Finset.sum_mul]
    exact Finset.sum_le_sum (fun e _ => Nat.div_mul_le_self _ _)
  have mainEq := congrArg (fun n : ℕ => n.factorization p) (Nat.multinomial_spec edges m)
  change ((∏ e ∈ edges, (m e).factorial) * Nat.multinomial edges m).factorization p =
    N.factorial.factorization p at mainEq
  rw [Nat.factorization_mul (Nat.prod_factorial_pos edges m).ne'
    (Nat.multinomial_pos edges m).ne', Finsupp.add_apply, Nat.factorization_prod_apply
      (fun _ _ => Nat.factorial_ne_zero _)] at mainEq
  have atN : Nat.log p N < B := Nat.lt_succ_of_le (Nat.le_max_left _ _)
  rw [Nat.factorization_factorial hp atN] at mainEq
  have individual (e) (he : e ∈ edges) : (m e).factorial.factorization p =
      ∑ i ∈ levels, m e / p ^ i :=
    Nat.factorization_factorial hp ((Nat.log_mono_right (leTotal e he)).trans_lt atN)
  rw [Finset.sum_congr rfl individual, Finset.sum_comm] at mainEq
  change (∑ i ∈ levels, floors i) + (Nat.multinomial edges m).factorization p =
    ∑ i ∈ levels, N / p ^ i at mainEq
  have breakdown : (∑ i ∈ levels, floors i) + (∑ i ∈ levels, carry i) =
      ∑ i ∈ levels, N / p ^ i := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun i _ => Nat.add_sub_of_le (base i))
  have act (i) (hi : i ∈ Finset.Ioc s r) : 2 ≤ carry i := by
    obtain ⟨hlo, hhi⟩ := Finset.mem_Ioc.mp hi
    have divHigh : p ^ i ∣ p ^ r := pow_dvd_pow p hhi
    obtain ⟨e, he, hn⟩ := active
    have h := floor_sum_two_carries edges m (p^i) (pow_pos hp.pos _)
      ⟨e, he, fun hd => hn ((pow_dvd_pow p hlo).trans hd)⟩
      (divHigh.trans total) (fun v => divHigh.trans (degrees v))
    change 2 ≤ N / p ^ i - floors i
    change 2 + floors i ≤ N / p ^ i at h
    omega
  have subset : Finset.Ioc s r ⊆ levels := by
    intro i hi
    obtain ⟨hlo, hhi⟩ := Finset.mem_Ioc.mp hi
    exact Finset.mem_Ico.mpr ⟨by omega, hhi.trans_lt (Nat.lt_succ_of_le (Nat.le_max_right _ _))⟩
  apply (hp.pow_dvd_iff_le_factorization (Nat.multinomial_pos edges m).ne').mpr
  calc
    2 * (r - s) = ∑ _i ∈ Finset.Ioc s r, 2 := by simp [mul_comm]
    _ ≤ ∑ i ∈ Finset.Ioc s r, carry i := Finset.sum_le_sum act
    _ ≤ ∑ i ∈ levels, carry i := Finset.sum_le_sum_of_subset subset
    _ = (Nat.multinomial edges m).factorization p := by omega

#print axioms profile_pow_dvd

#print axioms floor_sum_two_carries
#print axioms residue_lower_bound
#print axioms six_column_residues

end BalaArrayAudit

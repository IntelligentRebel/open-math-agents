import Mathlib

/-!
# Relative generation after adjoining a large prime power to the index

Theorem 4 of Olivier Roland and Codex (OpenAI), *Arithmetic criteria for relative
cyclicity in finite subgroup intervals*, on Sébastien Palcoux's question,
https://mathoverflow.net/q/206188.
-/

namespace Palcoux.LiftProof
open scoped Pointwise
variable {G : Type*} [Group G] [Finite G]

/-- A simultaneous factorial bound, also for a family with no members. -/
theorem intersection_index_dvd_factorials {ι : Type*} [Fintype ι] (M : ι → Subgroup G) :
    (⨅ i, M i).index ∣ ∏ i, (M i).index.factorial := by
  classical
  let f : G →* ((i : ι) → Equiv.Perm (G ⧸ M i)) :=
    MonoidHom.pi fun i => MulAction.toPermHom G (G ⧸ M i)
  have h : f.ker ≤ ⨅ i, M i := by
    refine le_iInf fun i g hg => (M i).normalCore_le ?_
    rw [Subgroup.normalCore_eq_ker]
    exact congrFun (MonoidHom.mem_ker.mp hg) i
  apply (Subgroup.index_dvd_of_le h).trans
  rw [Subgroup.index_ker]
  have hd := Subgroup.card_subgroup_dvd_card f.range
  rwa [Nat.card_pi, show (∏ i, Nat.card (Equiv.Perm (G ⧸ M i))) =
    ∏ i, (M i).index.factorial from Finset.prod_congr rfl fun i _ =>
      Nat.card_perm.trans (congrArg Nat.factorial (M i).index_eq_card.symm)] at hd

/-- At the intersection of overgroups of index below p, the full p-power
dividing the original index is retained in the relative index above H. -/
theorem index_split {ι : Type*} [Fintype ι] (M : ι → Subgroup G) (H : Subgroup G)
    {p m e : ℕ} (hp : p.Prime) (hM : ∀ i, (M i).index < p)
    (hH : ∀ i, H ≤ M i) (hN : H.index = m * p^e) :
    (⨅ i, M i).index ∣ m ∧ p^e ∣ H.relIndex (⨅ i, M i) := by
  let T := ⨅ i, M i
  have hHT : H ≤ T := le_iInf hH
  have hc : p.Coprime T.index :=
    (Nat.coprime_prod_right_iff.mpr fun i _ => hp.coprime_factorial_of_lt (hM i)).of_dvd_right
      (intersection_index_dvd_factorials M)
  have hmul := (Subgroup.relIndex_mul_index hHT).trans hN
  constructor
  · exact (hc.symm.pow_right e).dvd_mul_right.mp (hN ▸ Subgroup.index_dvd_of_le hHT)
  · apply (hc.pow_left e).dvd_mul_right.mp
    rw [hmul]
    exact dvd_mul_left _ _

omit [Finite G] in
/-- If a coset of T meets K, the intersection has exactly |T ∩ K| elements. -/
theorem intersecting_coset_count (T K : Subgroup G) (g : G)
    (hne : ((g • (T : Set G)) ∩ (K : Set G)).Nonempty) :
    ((g • (T : Set G)) ∩ (K : Set G)).ncard = Nat.card (T ⊓ K : Subgroup G) := by
  obtain ⟨x, hx, hxK⟩ := hne
  obtain ⟨t, ht, rfl⟩ := hx
  have hx : (g * t) • (T : Set G) = g • (T : Set G) := by
    rw [mul_smul, smul_coe_set ht]
  change g * t ∈ K at hxK
  rw [← hx, ← smul_coe_set hxK, ← Set.smul_set_inter]
  exact Nat.card_congr (Subgroup.leftCosetEquivSubgroup (s := T ⊓ K) (g*t))

/-- A subgroup with too little p-part covers at most the fraction p^(j-e)
of any coset of T. No normality hypotheses are imposed. -/
theorem coset_overlap_bound (H T K : Subgroup G) (g : G) {p e j : ℕ} (hp : p.Prime)
    (hT : H ≤ T) (hK : H ≤ K) (large : p^e ∣ H.relIndex T)
    (small : ¬ p^(j+1) ∣ H.relIndex K) :
    ((g • (T : Set G)) ∩ (K : Set G)).ncard * p^(e-j) ≤ Nat.card T := by
  let S := T ⊓ K
  have hHS : H ≤ S := le_inf hT hK
  have hST : S ≤ T := inf_le_left
  have hSK : S ≤ K := inf_le_right
  have nz (A B : Subgroup G) : A.relIndex B ≠ 0 := Subgroup.index_ne_zero_of_finite
  have nsmall : ¬ p^(j+1) ∣ H.relIndex S := by
    intro h
    apply small
    rw [← Subgroup.relIndex_mul_relIndex H S K hHS hSK]
    exact dvd_mul_of_dvd_left h _
  have hj := mt (Nat.pow_dvd_iff_le_padicValNat hp.ne_one (nz H S)).2 nsmall
  have he := (Nat.pow_dvd_iff_le_padicValNat hp.ne_one (nz H T)).1 large
  let : Fact p.Prime := ⟨hp⟩
  rw [← Subgroup.relIndex_mul_relIndex H S T hHS hST, padicValNat.mul (nz H S) (nz S T)] at he
  have hd := (Nat.pow_dvd_iff_le_padicValNat (k := e-j) hp.ne_one (nz S T)).2 (by omega)
  by_cases hn : ((g • (T : Set G)) ∩ (K : Set G)).Nonempty
  · rw [intersecting_coset_count T K g hn]
    have hc := Subgroup.relIndex_mul_relIndex (⊥ : Subgroup G) S T bot_le hST
    simp only [Subgroup.relIndex_bot_left] at hc
    change Nat.card S * p^(e-j) ≤ Nat.card T
    rw [← hc]
    exact Nat.mul_le_mul_left _ (Nat.le_of_dvd (Nat.pos_of_ne_zero (nz S T)) hd)
  · simp [Set.not_nonempty_iff_eq_empty.mp hn]

/-- Exact maximal-overgroup criterion. -/
theorem outside_coatoms_iff_generates (H : Subgroup G) (g : G) :
    (∀ K : Subgroup G, IsCoatom K → H ≤ K → g ∉ K) ↔ H ⊔ Subgroup.zpowers g = ⊤ := by
  constructor
  · intro h
    rcases eq_top_or_exists_le_coatom (H ⊔ Subgroup.zpowers g) with top | ⟨K, hK, hle⟩
    · exact top
    · exact (h K hK (le_sup_left.trans hle) (Subgroup.zpowers_le.mp (le_sup_right.trans hle))).elim
  · intro top K hK hHK hg
    exact hK.ne_top (top_le_iff.mp (top ▸ sup_le hHK (Subgroup.zpowers_le.mpr hg)))

/-- A coset whose surviving maximal overgroups have insufficient total capacity
contains a relative generator. Capacity counts are in elements of G. -/
theorem generator_from_coset_budget {ι : Type*} [Fintype ι] (H T : Subgroup G)
    (g : G) (K : ι → Subgroup G)
    (exhaust : ∀ M : Subgroup G, IsCoatom M → H ≤ M →
      Disjoint (g • (T : Set G)) (M : Set G) ∨ ∃ i, K i = M)
    (budget : (∑ i, Nat.card (T ⊓ K i : Subgroup G)) < Nat.card T) :
    ∃ x ∈ g • (T : Set G), H ⊔ Subgroup.zpowers x = ⊤ := by
  let A := g • (T : Set G)
  let B (i : ι) := A ∩ (K i : Set G)
  have upper (i : ι) : (B i).ncard ≤ Nat.card (T ⊓ K i : Subgroup G) := by
    by_cases hn : (B i).Nonempty
    · exact (intersecting_coset_count T (K i) g hn).le
    · simp [Set.not_nonempty_iff_eq_empty.mp hn]
  have hcard : (⋃ i, B i).ncard < A.ncard :=
    calc
      _ ≤ ∑ i, (B i).ncard := Set.ncard_iUnion_le_of_fintype B
      _ ≤ _ := Finset.sum_le_sum fun i _ => upper i
      _ < Nat.card T := budget
      _ = A.ncard := (Nat.card_congr (Subgroup.leftCosetEquivSubgroup (s := T) g)).symm
  obtain ⟨x, hx, houtside⟩ := Set.sdiff_nonempty_of_ncard_lt_ncard hcard
  refine ⟨x, hx, (outside_coatoms_iff_generates H x).1 ?_⟩
  intro M hM hHM hmem
  rcases exhaust M hM hHM with disj | ⟨i, rfl⟩
  · exact Set.disjoint_left.mp disj hx hmem
  · exact houtside (Set.mem_iUnion.mpr ⟨i, hx, hmem⟩)

end Palcoux.LiftProof

namespace Palcoux
open LiftProof
open scoped Pointwise
open Finset
universe u

/-- The fixed-index version of Palcoux's question. -/
def AtIndex (n : ℕ) : Prop :=
  ∀ (G : Type u) [Group G] [Finite G] (H : Subgroup G), H.index = n →
    (∀ K L : Subgroup G, H ≤ K → H ≤ L → Nat.card K = Nat.card L → K = L) →
    ∃ g : G, H ⊔ Subgroup.zpowers g = ⊤

private lemma capacity_sum {p m : ℕ} (hlt : m < p) (e : ℕ) :
    m * (∑ a ∈ range e, p^a) < p^e := by
  induction e with
  | zero => simp
  | succ e ih =>
    rw [sum_range_succ, Nat.mul_add, pow_succ]
    calc
      _ < p^e + m * p^e := Nat.add_lt_add_right ih _
      _ = p^e * (m+1) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ hlt

/-- Relative cyclicity at every divisor of m propagates to m p^e when p is prime
and p>m. The exponent e may be zero; the ambient group is arbitrary. -/
theorem large_prime_lift {m p : ℕ} (hp : p.Prime) (hlt : m < p)
    (base : ∀ d : ℕ, d ∣ m → AtIndex.{u} d) (e : ℕ) : AtIndex.{u} (m*p^e) := by
  classical
  intro G _ _ H hN unique
  have hm : 0 < m := by
    by_contra! h
    have h0 : m=0 := by omega
    simp [h0] at hN
    exact Subgroup.index_ne_zero_of_finite hN
  let I := {K : Subgroup G // IsCoatom K ∧ H ≤ K}
  have repr (i : I) :
      ∃ b j : ℕ, 0 < b ∧ b ≤ m ∧ j ≤ e ∧ H.relIndex i.val = b*p^j := by
    have hd := Subgroup.relIndex_dvd_index_of_le i.property.2
    rw [hN] at hd
    obtain ⟨b,s,hb,hs,eq⟩ := exists_dvd_and_dvd_of_dvd_mul hd
    obtain ⟨j,hj,rfl⟩ := (Nat.dvd_prime_pow hp).1 hs
    exact ⟨b,j,Nat.pos_of_dvd_of_pos hb hm, Nat.le_of_dvd hm hb, hj,eq⟩
  choose b j hb hbnd hj decomp using repr
  let Big := {i : I // j i=e}
  let Small := {i : I // j i<e}
  let : Fintype Big := Fintype.ofFinite _
  let : Fintype Small := Fintype.ofFinite _
  let T := ⨅ i : Big, i.val.val
  have hHT : H ≤ T := le_iInf fun i : Big => i.val.property.2
  have hlarge (i : Big) : i.val.val.index < p := by
    have prod := (Subgroup.relIndex_mul_index i.val.property.2).trans hN
    rw [decomp, i.property] at prod
    have cancel : b i.val * i.val.val.index = m := by
      apply Nat.eq_of_mul_eq_mul_right (pow_pos hp.pos e)
      calc
        b i.val * i.val.val.index * p^e = b i.val * p^e * i.val.val.index := by ring
        _ = m*p^e := prod
    exact (Nat.le_of_dvd hm ⟨b i.val, by rw [← cancel]; ring⟩).trans_lt hlt
  obtain ⟨hTm,heT⟩ := index_split (fun i : Big => i.val.val) H hp hlarge
    (fun i => i.val.property.2) hN
  obtain ⟨g,hgen⟩ := base T.index hTm G T rfl
    (fun K L hK hL => unique K L (hHT.trans hK) (hHT.trans hL))
  let slot (i : Small) : Fin m × Fin e :=
    (⟨b i.val-1,by have := hb i.val; have := hbnd i.val; omega⟩, ⟨j i.val,i.property⟩)
  have inj : Function.Injective slot := by
    intro x y heq
    have h1 : b x.val - 1 = b y.val - 1 := congrArg (fun z : Fin m × Fin e => z.1.val) heq
    have h2 : j x.val = j y.val := congrArg (fun z : Fin m × Fin e => z.2.val) heq
    have h3 : b x.val = b y.val := by have := hb x.val; have := hb y.val; omega
    apply Subtype.ext
    apply Subtype.ext
    apply unique _ _ x.val.property.2 y.val.property.2
    have size (i : I) : Nat.card H * H.relIndex i.val = Nat.card i.val := by
      simpa only [Subgroup.relIndex_bot_left] using
        Subgroup.relIndex_mul_relIndex (⊥ : Subgroup G) H i.val bot_le i.property.2
    rw [← size x.val, ← size y.val, decomp x.val, decomp y.val, h2, h3]
  have weight : (∑ i : Small, p^(j i.val)) < p^e := by
    calc
      _ = ∑ v ∈ univ.image slot, p^v.2.val := by
        rw [sum_image]; exact fun _ _ _ _ => @inj _ _
      _ ≤ ∑ v : Fin m × Fin e, p^v.2.val :=
        sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => by omega)
      _ = m * (∑ a ∈ range e, p^a) := by simp [Fintype.sum_prod_type, Fin.sum_univ_eq_sum_range]
      _ < _ := capacity_sum hlt e
  have localBound (i : Small) : Nat.card (T ⊓ i.val.val : Subgroup G) * p^e ≤
      Nat.card T * p^(j i.val) := by
    have small : ¬p^(j i.val + 1) ∣ H.relIndex i.val.val := by
      rw [decomp, pow_succ, Nat.mul_comm (b i.val)]
      intro hd
      have hd' := (Nat.mul_dvd_mul_iff_left (pow_pos hp.pos (j i.val))).1 hd
      exact (not_le_of_gt ((hbnd i.val).trans_lt hlt)) (Nat.le_of_dvd (hb i.val) hd')
    have h := coset_overlap_bound H T i.val.val (1:G) hp hHT i.val.property.2 heT small
    simp only [one_smul] at h
    change Nat.card (T ⊓ i.val.val : Subgroup G) * p^(e - j i.val) ≤ Nat.card T at h
    calc
      _ = (Nat.card (T ⊓ i.val.val : Subgroup G) * p^(e-j i.val)) * p^(j i.val) := by
        rw [mul_assoc, ← pow_add, Nat.sub_add_cancel (hj i.val)]
      _ ≤ _ := Nat.mul_le_mul_right _ h
  have budget : (∑ i : Small, Nat.card (T ⊓ i.val.val : Subgroup G)) < Nat.card T := by
    apply Nat.lt_of_mul_lt_mul_right (a := p^e)
    calc
      _ = ∑ i : Small, Nat.card (T ⊓ i.val.val : Subgroup G) * p^e := sum_mul _ _ _
      _ ≤ ∑ i : Small, Nat.card T * p^(j i.val) := sum_le_sum fun i _ => localBound i
      _ = Nat.card T * ∑ i : Small, p^(j i.val) := by rw [mul_sum]
      _ < _ := Nat.mul_lt_mul_of_pos_left weight Nat.card_pos
  obtain ⟨x,_,host⟩ := generator_from_coset_budget H T g (fun i : Small => i.val.val)
    (fun K hK hHK => by
      let i : I := ⟨K,hK,hHK⟩
      by_cases he : j i=e
      · left
        let v : Big := ⟨i,he⟩
        have hTK : T ≤ K := iInf_le (fun z : Big => z.val.val) v
        have hg : g ∉ K := (outside_coatoms_iff_generates T g).2 hgen K hK hTK
        apply Set.disjoint_left.mpr
        rintro _ ⟨t,ht,rfl⟩ hmem
        exact hg ((K.mul_mem_cancel_right (hTK ht)).mp hmem)
      · exact Or.inr ⟨⟨i,lt_of_le_of_ne (hj i) he⟩,rfl⟩) budget
  exact ⟨x,host⟩

/-- Fully unconditional special case at every prime-power index. -/
theorem prime_power_index {p : ℕ} (hp : p.Prime) (e : ℕ) : AtIndex.{u} (p^e) := by
  have one : AtIndex.{u} 1 := by
    intro G _ _ H hH _
    exact ⟨1, by simp [Subgroup.index_eq_one.mp hH]⟩
  simpa only [one_mul] using large_prime_lift hp hp.one_lt
    (fun d hd => (Nat.eq_one_of_dvd_one hd).symm ▸ one) e

#print axioms prime_power_index
#print axioms large_prime_lift
end Palcoux

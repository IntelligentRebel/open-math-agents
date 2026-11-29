import Mathlib

/-!
# Maximal factorizations of finite simple groups

Source: https://mathoverflow.net/questions/509580
Credit: Sudharsan Rajendiran

Let `G` be a finite simple group and `M_1, M_2, M_3, M_4` four distinct, non-conjugate maximal
subgroups of `G` with `M_1 M_2 = G = M_3 M_4`. The asker conjectures that there are
`i ∈ {1, 2}` and `j ∈ {3, 4}` with `M_i M_j = G`, and reports checking it for all simple groups of
order less than `600000`.

Conventions: maximal subgroup means `IsCoatom` in the subgroup lattice; simple means
`IsSimpleGroup`. The four subgroups are read as pairwise non-conjugate (which implies distinct),
where `N` is conjugate to `M` if `N = g M g⁻¹` for some `g`. The product `M N = G` means every element
of `G` is `m * n` with `m ∈ M`, `n ∈ N`. The four subgroups are `M 0, M 1, M 2, M 3`
(for `M_1, ..., M_4`).
-/

namespace OMA.S_mo_509580

/-- `N` is conjugate to `M`: `N = g M g⁻¹` for some `g ∈ G`. -/
def IsConj' {G : Type} [Group G] (M N : Subgroup G) : Prop :=
  ∃ g : G, ∀ x : G, x ∈ N ↔ g⁻¹ * x * g ∈ M

/-- The product set `M N` is the whole group: every element is `m * n`, `m ∈ M`, `n ∈ N`. -/
def Factorizes {G : Type} [Group G] (M N : Subgroup G) : Prop :=
  ∀ g : G, ∃ m ∈ M, ∃ n ∈ N, g = m * n

/-- Injectivity follows by taking the same coset equality inside H as in G. -/
private def leftCosetEmbedding {G : Type} [Group G] (H K : Subgroup G) :
    (H ⧸ K.subgroupOf H) ↪ G ⧸ K where
  toFun := Quotient.map' (fun a : H => (a : G)) (by
    intro a b h
    simpa only [QuotientGroup.leftRel_eq, Subgroup.mem_subgroupOf, Subgroup.coe_mul,
      Subgroup.coe_inv] using h)
  inj' := Quotient.ind₂' (by
    intro a b heq
    change (QuotientGroup.mk (a : G) : G ⧸ K) = QuotientGroup.mk (b : G) at heq
    apply QuotientGroup.eq.mpr
    simpa only [Subgroup.mem_subgroupOf, Subgroup.coe_mul, Subgroup.coe_inv] using
      (QuotientGroup.eq.mp heq))

/-- An exact bridge from the project's product definition to transitivity on cosets. -/
theorem factorizes_iff_coset_surjective {G : Type} [Group G] (H K : Subgroup G) :
    Factorizes H K ↔ Function.Surjective (leftCosetEmbedding H K) := by
  constructor
  · intro hp
    refine Quotient.ind' (fun g => ?_)
    obtain ⟨m,hm,n,hn,rfl⟩ := hp g
    refine ⟨QuotientGroup.mk (⟨m,hm⟩ : H), QuotientGroup.eq.mpr ?_⟩
    simpa using hn
  · intro hs g
    obtain ⟨q,hq⟩ := hs (QuotientGroup.mk g)
    induction q using Quotient.inductionOn' with
    | h m =>
      have hmem : (m : G)⁻¹ * g ∈ K := QuotientGroup.eq.mp hq
      exact ⟨m, m.property, (m : G)⁻¹ * g, hmem, by simp⟩

theorem factorizes_iff_relIndex {G : Type} [Group G] [Finite G] (H K : Subgroup G) :
    Factorizes H K ↔ K.relIndex H = K.index := by
  rw [factorizes_iff_coset_surjective]
  let f := leftCosetEmbedding H K
  constructor
  · intro h
    exact Nat.card_eq_of_bijective f ⟨f.injective,h⟩
  · intro h
    exact ((Nat.bijective_iff_injective_and_card f).mpr ⟨f.injective,h⟩).surjective

theorem factorizes_iff_intersection_index {G : Type} [Group G] [Finite G] (H K : Subgroup G) :
    Factorizes H K ↔ (H ⊓ K).index = H.index * K.index := by
  rw [factorizes_iff_relIndex, ← Subgroup.relIndex_mul_index (show H ⊓ K ≤ H from inf_le_left),
    Subgroup.inf_relIndex_left, Nat.mul_comm H.index]
  exact (Nat.mul_left_inj (Subgroup.index_ne_zero_of_finite (H := H))).symm

theorem index_product_dvd_card {G : Type} [Group G] [Finite G] {H K : Subgroup G}
    (h : Factorizes H K) : H.index * K.index ∣ Nat.card G := by
  rw [← (factorizes_iff_intersection_index H K).mp h]
  exact (H ⊓ K).index_dvd_card

theorem isConj'_index_eq {G : Type} [Group G] (H K : Subgroup G) (h : IsConj' H K) :
    H.index = K.index := by
  obtain ⟨g,hg⟩ := h
  have he : K = H.comap (MulAut.conj g⁻¹).toMonoidHom := by
    ext x
    simpa [MulAut.conj_apply, mul_assoc] using hg x
  rw [he]
  exact (H.index_comap_of_surjective (f := (MulAut.conj g⁻¹).toMonoidHom)
    (MulAut.conj g⁻¹).surjective).symm

/-- These constants are input data and never name actual subgroups in Mathlib. -/
def witnessIndices : Fin 4 → ℕ := ![540,112,280,162]

/-- Three actual intersection orders and the individual subgroup indices suffice.
The hypotheses about a concrete finite group are mathematical obligations. -/
theorem numbers_imply_counterexample {G : Type} [Group G] [Finite G]
    (M : Fin 4 → Subgroup G) (hn : Nat.card G = 3265920)
    (hi : ∀ i, (M i).index = witnessIndices i)
    (h01 : Nat.card (M 0 ⊓ M 1 : Subgroup G) = 54)
    (h23 : Nat.card (M 2 ⊓ M 3 : Subgroup G) = 72)
    (h13 : Nat.card (M 1 ⊓ M 3 : Subgroup G) = 360) :
    (∀ i j, i ≠ j → ¬ IsConj' (M i) (M j)) ∧
    Factorizes (M 0) (M 1) ∧ Factorizes (M 2) (M 3) ∧
    ¬ (∃ i ∈ ({0,1} : Finset (Fin 4)), ∃ j ∈ ({2,3} : Finset (Fin 4)),
      Factorizes (M i) (M j)) := by
  have hinj : Function.Injective witnessIndices := by
    intro i j
    fin_cases i <;> fin_cases j <;> decide
  have first := (M 0 ⊓ M 1).card_mul_index
  have second := (M 2 ⊓ M 3).card_mul_index
  have last := (M 1 ⊓ M 3).card_mul_index
  rw [h01,hn] at first
  rw [h23,hn] at second
  rw [h13,hn] at last
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i j hij hc
    apply hij
    apply hinj
    simpa only [hi] using isConj'_index_eq (M i) (M j) hc
  · rw [factorizes_iff_intersection_index, hi, hi]
    change (M 0 ⊓ M 1).index = 60480
    omega
  · rw [factorizes_iff_intersection_index, hi, hi]
    change (M 2 ⊓ M 3).index = 45360
    omega
  · have impossible (i j : Fin 4) (h : ¬witnessIndices i * witnessIndices j ∣ 3265920) :
        ¬Factorizes (M i) (M j) := by
      intro ht
      exact h (by simpa only [hi,hn] using index_product_dvd_card ht)
    rintro ⟨i,hi',j,hj',h⟩
    simp only [Finset.mem_insert, Finset.mem_singleton] at hi' hj'
    rcases hi' with rfl|rfl <;> rcases hj' with rfl|rfl
    · exact impossible 0 2 (by decide) h
    · exact impossible 0 3 (by decide) h
    · exact impossible 1 2 (by decide) h
    · have h' := (factorizes_iff_intersection_index (M 1) (M 3)).mp h
      rw [hi,hi] at h'
      change (M 1 ⊓ M 3).index = 18144 at h'
      omega

/-- The entire official proposition, copied verbatim as a type, with no admitted declaration. -/
def ProjectClaim : Prop :=
    ∀ (G : Type) [Group G] [Finite G], IsSimpleGroup G →
      ∀ M : Fin 4 → Subgroup G, (∀ i, IsCoatom (M i)) →
        (∀ i j, i ≠ j → ¬ IsConj' (M i) (M j)) →
        Factorizes (M 0) (M 1) → Factorizes (M 2) (M 3) →
        ∃ i ∈ ({0, 1} : Finset (Fin 4)), ∃ j ∈ ({2, 3} : Finset (Fin 4)),
          Factorizes (M i) (M j)

theorem disproof_from_verified_group_data {G : Type} [Group G] [Finite G]
    (hsimple : IsSimpleGroup G) (M : Fin 4 → Subgroup G)
    (hmax : ∀ i, IsCoatom (M i))
    (hn : Nat.card G = 3265920) (hi : ∀ i, (M i).index = witnessIndices i)
    (h01 : Nat.card (M 0 ⊓ M 1 : Subgroup G) = 54)
    (h23 : Nat.card (M 2 ⊓ M 3 : Subgroup G) = 72)
    (h13 : Nat.card (M 1 ⊓ M 3 : Subgroup G) = 360) : ¬ ProjectClaim := by
  intro claimed
  obtain ⟨hconj, first, second, hnone⟩ :=
    numbers_imply_counterexample M hn hi h01 h23 h13
  exact hnone (claimed G hsimple M hmax hconj first second)

#print axioms disproof_from_verified_group_data
#print axioms factorizes_iff_intersection_index
#print axioms numbers_imply_counterexample
end OMA.S_mo_509580

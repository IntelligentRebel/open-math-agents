import Mathlib

/-!
# Relative generation at even index

Theorem 2 of Olivier Roland and Codex (OpenAI), *Arithmetic criteria for relative
cyclicity in finite subgroup intervals*, on Sébastien Palcoux's MathOverflow
question 206188 (https://mathoverflow.net/q/206188).
-/

namespace Palcoux
open scoped Pointwise
open Finset
variable {G : Type*} [Group G] [Finite G]

omit [Finite G] in
/-- Every other maximal subgroup not contained in an index-two subgroup M
has exactly half of its elements in M. Maximality itself is unnecessary. -/
theorem half_intersection (M K : Subgroup G) (hm : M.index = 2) (hk : ¬K ≤ M) :
    (M ⊓ K).relIndex K = 2 := by
  let : M.Normal := Subgroup.normal_of_index_eq_two hm
  rw [Subgroup.inf_relIndex_right]
  have h := Subgroup.relIndex_dvd_index_of_normal M K
  rw [hm, Nat.dvd_prime Nat.prime_two] at h
  exact h.resolve_left (fun h1 => hk (Subgroup.relIndex_eq_one.mp h1))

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

private abbrev Other (H : Subgroup G) :=
  {K : Subgroup G // IsCoatom K ∧ H ≤ K ∧ K.index ≠ 2}

omit [Finite G] in
private lemma size_tower (H K : Subgroup G) (hk : H ≤ K) :
    Nat.card H * H.relIndex K = Nat.card K := by
  simpa only [Subgroup.relIndex_bot_left] using
    (Subgroup.relIndex_mul_relIndex (⊥ : Subgroup G) H K bot_le hk)

private lemma maximal_base (H : Subgroup G) (hH : IsCoatom H) :
    ∃ x : G, H ⊔ Subgroup.zpowers x = ⊤ := by
  obtain ⟨x, hx⟩ : ∃ x : G, x ∉ H := by
    by_contra! hall
    exact hH.ne_top (top_le_iff.mp fun g _ => hall g)
  refine ⟨x, (outside_coatoms_iff_generates H x).1 ?_⟩
  intro K hK hHK
  rw [(hH.le_iff_eq hK.ne_top).mp hHK]
  exact hx

private lemma outside_size_test (H : Subgroup G)
    (unique : ∀ K L : Subgroup G, IsCoatom K → IsCoatom L →
      H ≤ K → H ≤ L → Nat.card K = Nat.card L → K = L)
    [Fintype (Other H)] (hsize : (∑ i : Other H, Nat.card i.val) < Nat.card G) :
    ∃ x : G, H ⊔ Subgroup.zpowers x = ⊤ := by
  classical
  by_cases hex : ∃ M : Subgroup G, IsCoatom M ∧ H ≤ M ∧ M.index = 2
  · obtain ⟨M,hM,hHM,h2⟩ := hex
    obtain ⟨g,hg⟩ : ∃ g : G, g ∉ M := by
      by_contra! hall
      exact hM.ne_top (top_le_iff.mp fun g _ => hall g)
    have count (i : Other H) : Nat.card (M ⊓ i.val : Subgroup G) * 2 = Nat.card i.val := by
      have hn : ¬i.val ≤ M := by
        intro h
        exact i.property.2.2 (((i.property.1.le_iff_eq hM.ne_top).mp h) ▸ h2)
      simpa only [half_intersection M i.val h2 hn] using size_tower (M ⊓ i.val) i.val inf_le_right
    have hs : (∑ i : Other H, Nat.card (M ⊓ i.val : Subgroup G)) < Nat.card M := by
      apply Nat.lt_of_mul_lt_mul_right (a := 2)
      have hmG : Nat.card M * 2 = Nat.card G := h2 ▸ M.card_mul_index
      rw [Finset.sum_mul, hmG]
      simpa only [count] using hsize
    obtain ⟨x, _, gen⟩ := generator_from_coset_budget H M g (fun i : Other H => i.val)
      (fun K hK hHK => by
        by_cases h : K.index = 2
        · left
          have heq : K = M := by
            apply unique K M hK hM hHK hHM
            have hc : 2 * Nat.card K = 2 * Nat.card M := by
              rw [← h, K.index_mul_card, ← M.index_mul_card, h2, h]
            omega
          subst K
          apply Set.disjoint_left.mpr
          rintro _ ⟨t,ht,rfl⟩ hmem
          exact hg ((M.mul_mem_cancel_right ht).mp hmem)
        · exact Or.inr ⟨⟨K,hK,hHK,h⟩, rfl⟩) hs
    exact ⟨x,gen⟩
  · obtain ⟨x, _, gen⟩ := generator_from_coset_budget H ⊤ (1:G) (fun i : Other H => i.val)
      (fun K hK hHK => Or.inr ⟨⟨K,hK,hHK,fun h => hex ⟨K,hK,hHK,h⟩⟩,rfl⟩)
      (by simpa using hsize)
    exact ⟨x,gen⟩

private lemma divisor_budget (n : ℕ) (hn : 0 < n) (he : Even n)
    (hs : 2 * (∑ d ∈ n.divisors, d) ≤ 5*n) :
    (∑ d ∈ (n.properDivisors.erase 1).erase (n/2), d) < n := by
  rcases he with ⟨s,he⟩
  have hh : n/2=s := by omega
  by_cases hsmall : s ≤ 1
  · have h : n=2 := by omega
    rw [h]
    decide
  have h1 : 1 ∈ n.properDivisors := Nat.one_mem_properDivisors_iff_one_lt.2 (by omega)
  have hd : s ∈ n.properDivisors.erase 1 := Finset.mem_erase.mpr
    ⟨by omega, Nat.mem_properDivisors.mpr ⟨⟨2, by omega⟩, by omega⟩⟩
  have a := Finset.sum_erase_add n.properDivisors id h1
  have b := Finset.sum_erase_add (n.properDivisors.erase 1) id hd
  simp only [id_eq] at a b
  rw [Nat.sum_divisors_eq_sum_properDivisors_add_self] at hs
  rw [hh]
  omega

/-- If the maximal proper overgroups of H have distinct orders, then H and one
additional element generate G whenever its even index n satisfies 2 σ(n) ≤ 5 n. -/
theorem relative_generator_even_index (H : Subgroup G) (he : Even H.index)
    (hs : 2 * (∑ d ∈ H.index.divisors, d) ≤ 5 * H.index)
    (unique : ∀ K L : Subgroup G, IsCoatom K → IsCoatom L →
      H ≤ K → H ≤ L → Nat.card K = Nat.card L → K = L) :
    ∃ x : G, H ⊔ Subgroup.zpowers x = ⊤ := by
  classical
  by_cases hH : IsCoatom H
  · exact maximal_base H hH
  let : Fintype (Other H) := Fintype.ofFinite _
  let f (i : Other H) := H.relIndex i.val
  have sizes (i : Other H) : Nat.card H * f i = Nat.card i.val := size_tower H i.val i.property.2.1
  have inj : Function.Injective f := by
    intro i j hij
    apply Subtype.ext
    apply unique _ _ i.property.1 j.property.1 i.property.2.1 j.property.2.1
    rw [← sizes i, ← sizes j, hij]
  let D := (H.index.properDivisors.erase 1).erase (H.index/2)
  have sub : Finset.univ.image f ⊆ D := by
    intro v hv
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hv
    have hm : f i * i.val.index = H.index := Subgroup.relIndex_mul_index i.property.2.1
    have hpos : 0 < f i := Nat.pos_of_ne_zero Subgroup.index_ne_zero_of_finite
    have hi : 1 < i.val.index := Subgroup.one_lt_index_of_ne_top i.property.1.ne_top
    have hf1 : f i ≠ 1 := by
      intro h
      have heq : H=i.val := le_antisymm i.property.2.1 (Subgroup.relIndex_eq_one.mp h)
      exact hH (heq ▸ i.property.1)
    have hf2 : f i ≠ H.index/2 := by
      intro h
      obtain ⟨s,hh⟩ := he
      have hf : f i * i.val.index = f i * 2 := by omega
      exact i.property.2.2 (Nat.eq_of_mul_eq_mul_left hpos hf)
    exact Finset.mem_erase.mpr ⟨hf2, Finset.mem_erase.mpr ⟨hf1,
      Nat.mem_properDivisors.mpr ⟨⟨_,hm.symm⟩, hm ▸ by simpa using Nat.mul_lt_mul_of_pos_left hi hpos⟩⟩⟩
  have bound : (∑ i : Other H, f i) < H.index := calc
    _ = ∑ d ∈ Finset.univ.image f, d := by rw [Finset.sum_image]; exact fun _ _ _ _ => @inj _ _
    _ ≤ ∑ d ∈ D, d := Finset.sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => by omega)
    _ < H.index := divisor_budget H.index (Nat.pos_of_ne_zero Subgroup.index_ne_zero_of_finite) he hs
  apply outside_size_test H unique
  calc
    _ = ∑ i : Other H, Nat.card H * f i := Finset.sum_congr rfl fun i _ => (sizes i).symm
    _ = Nat.card H * ∑ i : Other H, f i := by rw [Finset.mul_sum]
    _ < Nat.card H * H.index := Nat.mul_lt_mul_of_pos_left bound Nat.card_pos
    _ = Nat.card G := H.card_mul_index

#print axioms relative_generator_even_index
end Palcoux

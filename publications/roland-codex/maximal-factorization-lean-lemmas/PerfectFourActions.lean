import PrimitiveDegree
import Mathlib.GroupTheory.SpecificGroups.Alternating.KleinFour
import Mathlib.GroupTheory.IsPerfect

namespace PermutationSimplicity

private theorem solvable_perm_four (X : Type*) [Fintype X] [DecidableEq X]
    (hx : Nat.card X = 4) : Group.IsSolvable (Equiv.Perm X) := by
  let A := alternatingGroup X
  have hfour : Nat.card (commutator A) = 4 := by
    change Nat.card (commutator (alternatingGroup X)) = 4
    rw [← alternatingGroup.kleinFour_eq_commutator hx,
      alternatingGroup.kleinFour_card_of_card_eq_four hx]
  have : Group.IsNilpotent (commutator A) :=
    (IsPGroup.of_card (p := 2) (n := 2) hfour).isNilpotent
  have : Group.IsSolvable A := Group.isSolvable_of_ker_le_range
    (commutator A).subtype (Abelianization.of (G := ↥A)) (by simp)
  apply Group.isSolvable_of_ker_le_range A.subtype Equiv.Perm.sign
  exact fun g hg => ⟨⟨g,hg⟩,rfl⟩

private theorem sylow_count_table (q : ℕ) (hq : q ∣ 72) (hm : q % 3 = 1) :
    q = 1 ∨ q = 4 := by
  have bound := Nat.le_of_dvd (by decide : 0 < 72) hq
  exact (by decide : ∀ t : Fin 73, (t : ℕ) ∣ 72 → (t : ℕ) % 3 = 1 →
      (t : ℕ) = 1 ∨ (t : ℕ) = 4) ⟨q,by omega⟩ hq hm

private theorem sylow_index_table (q : ℕ) (hq : q ∣ 72) (hm : ¬3 ∣ q) : q ∣ 8 := by
  have bound := Nat.le_of_dvd (by decide : 0 < 72) hq
  exact (by decide : ∀ t : Fin 73, (t : ℕ) ∣ 72 → ¬3 ∣ (t : ℕ) →
      (t : ℕ) ∣ 8) ⟨q,by omega⟩ hq hm

/-- The perfect group of any order dividing 72 is trivial. -/
theorem subsingleton_of_perfect_card_dvd_seventy_two (G : Type*) [Group G]
    [Finite G] [Group.IsPerfect G] (hg : Nat.card G ∣ 72) : Subsingleton G := by
  classical
  let P : Sylow 3 G := default
  let X := Sylow 3 G
  let : Fintype X := Fintype.ofFinite X
  have hn : Nat.card X ∣ 72 := P.card_dvd_index.trans (P.index_dvd_card.trans hg)
  have hm : Nat.card X % 3 = 1 := card_sylow_modEq_one 3 G
  have hone : Nat.card X = 1 := by
    rcases sylow_count_table _ hn hm with he|he
    · exact he
    · let φ := MulAction.toPermHom G X
      have : Group.IsSolvable (Equiv.Perm X) := solvable_perm_four X he
      have : Group.IsPerfect φ.range := Group.IsPerfect.range φ
      have sub : Subsingleton φ.range := by
        rcases subsingleton_or_nontrivial φ.range with h|h
        · exact h
        · exact False.elim (Group.IsPerfect.not_isSolvable φ.range inferInstance)
      have trivial (g : G) : φ g = 1 :=
        congrArg Subtype.val (sub.elim (φ.rangeRestrict g) 1)
      have points : Subsingleton X := ⟨fun x y => by
        obtain ⟨g,h⟩ := MulAction.exists_smul_eq G x y
        have hfix := Equiv.congr_fun (trivial g) x
        exact hfix.symm.trans h⟩
      exact Nat.card_unique
  have : Subsingleton (Sylow 3 G) := Finite.card_le_one_iff_subsingleton.mp hone.le
  have : P.Normal := P.normal_of_subsingleton
  have hs : Group.IsNilpotent P := P.isPGroup'.isNilpotent
  have hq : Nat.card (G ⧸ P.toSubgroup) ∣ 2^3 :=
    sylow_index_table _ (P.index_dvd_card.trans hg) P.not_dvd_index
  have : Group.IsNilpotent (G ⧸ P.toSubgroup) := (IsPGroup.of_card_dvd_pow hq).isNilpotent
  have : Group.IsSolvable G :=
    (Group.isSolvable_iff_subgroup_quotient P.toSubgroup).mpr ⟨inferInstance, inferInstance⟩
  rcases subsingleton_or_nontrivial G with h|h
  · exact h
  · exact False.elim (Group.IsPerfect.not_isSolvable G inferInstance)

/-- The simplicity inference is unconditional once the four actions, perfectness
and group order are given; it does not use an identification of the group. -/
theorem simple_of_four_faithful_primitive_actions (G : Type*) [Group G] [Finite G]
    [Group.IsPerfect G] (hg : Nat.card G = 3265920)
    [MulAction G (Fin 540)] [FaithfulSMul G (Fin 540)] [MulAction.IsPreprimitive G (Fin 540)]
    [MulAction G (Fin 112)] [FaithfulSMul G (Fin 112)] [MulAction.IsPreprimitive G (Fin 112)]
    [MulAction G (Fin 280)] [FaithfulSMul G (Fin 280)] [MulAction.IsPreprimitive G (Fin 280)]
    [MulAction G (Fin 162)] [FaithfulSMul G (Fin 162)] [MulAction.IsPreprimitive G (Fin 162)] :
    IsSimpleGroup G := by
  have : Nontrivial G := Finite.one_lt_card_iff_nontrivial.mp (by omega)
  apply IsSimpleGroup.mk
  intro N hN
  by_cases trivial : N = ⊥
  · exact Or.inl trivial
  right
  have hi := quotient_index_dvd_seventy_two N hg
    (by simpa using degree_dvd_normal_card (0 : Fin 540) N trivial)
    (by simpa using degree_dvd_normal_card (0 : Fin 112) N trivial)
    (by simpa using degree_dvd_normal_card (0 : Fin 280) N trivial)
    (by simpa using degree_dvd_normal_card (0 : Fin 162) N trivial)
  have : Subsingleton (G ⧸ N) := subsingleton_of_perfect_card_dvd_seventy_two (G ⧸ N) hi
  exact Subgroup.index_eq_one.mp (show Nat.card (G ⧸ N) = 1 from Nat.card_unique)

#print axioms subsingleton_of_perfect_card_dvd_seventy_two
#print axioms simple_of_four_faithful_primitive_actions
end PermutationSimplicity

import Mathlib.GroupTheory.GroupAction.Primitive
import Mathlib.GroupTheory.Index
import Mathlib.Tactic

namespace PermutationSimplicity

/-- A nontrivial normal subgroup is transitive in any faithful primitive action. -/
theorem degree_dvd_normal_card {G X : Type*} [Group G] [Finite G] [MulAction G X]
    [FaithfulSMul G X] [MulAction.IsPreprimitive G X] (x : X)
    (N : Subgroup G) [N.Normal] (hn : N ≠ ⊥) : Nat.card X ∣ Nat.card N := by
  have moving : MulAction.fixedPoints N X ≠ Set.univ := by
    intro hf
    apply hn
    refine N.eq_bot_iff_forall.mpr (fun n h => ?_)
    apply FaithfulSMul.eq_of_smul_eq_smul (α := X)
    intro y
    rw [one_smul]
    exact Set.eq_univ_iff_forall.mp hf y ⟨n,h⟩
  let : MulAction.IsPretransitive N X :=
    MulAction.IsQuasiPreprimitive.isPretransitive_of_normal moving
  rw [← MulAction.index_stabilizer_of_transitive N x]
  exact (MulAction.stabilizer N x).index_dvd_card

/-- Applied to four faithful primitive actions, this bounds the order of every
proper quotient with nontrivial kernel by a divisor of 72. -/
theorem quotient_index_dvd_seventy_two {G : Type*} [Group G] [Finite G]
    (N : Subgroup G) (horder : Nat.card G = 3265920)
    (ha : 540 ∣ Nat.card N) (hb : 112 ∣ Nat.card N)
    (hc : 280 ∣ Nat.card N) (hd : 162 ∣ Nat.card N) : N.index ∣ 72 := by
  have hh := Nat.lcm_dvd (Nat.lcm_dvd ha hb) (Nat.lcm_dvd hc hd)
  change 45360 ∣ Nat.card N at hh
  obtain ⟨q,hq⟩ := hh
  have he := N.card_mul_index
  rw [horder,hq,Nat.mul_assoc] at he
  have eq : q * N.index = 72 := by omega
  exact ⟨q, by rw [Nat.mul_comm]; exact eq.symm⟩

#print axioms degree_dvd_normal_card
#print axioms quotient_index_dvd_seventy_two
end PermutationSimplicity

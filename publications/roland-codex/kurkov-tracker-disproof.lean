import OMAStatements.S_oeis_a380971

/-!
Two independent counterexamples from the source recurrences. The second
counterexample is included even though the first already refutes the conjunction.
-/
namespace KurkovEvidence
open OMA.S_oeis_a380971

theorem first_values : b 10 = 5 ∧ firstRHS 1 2 = 4 := by decide +kernel

theorem second_values : triangle 2 0 = 1 ∧ secondRHS 2 0 = 3 := by decide +kernel

theorem first_refuted : ¬ firstConjecture := by
  intro h
  have impossible : (5 : Int) = 4 := first_values.1.symm.trans ((h 1 2).trans first_values.2)
  exact (by decide : (5 : Int) ≠ 4) impossible

theorem second_refuted : ¬ secondConjecture := by
  intro h
  have impossible : (1 : Rat) = 3 :=
    second_values.1.symm.trans ((h 2 0 (by decide)).trans second_values.2)
  exact (by decide : (1 : Rat) ≠ 3) impossible

end KurkovEvidence

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a380971.main) := by
  intro h
  exact KurkovEvidence.first_refuted h.1

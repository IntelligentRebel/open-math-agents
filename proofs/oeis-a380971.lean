import OMAStatements.S_oeis_a380971

/-!
Two independent counterexamples from the source recurrences. The second
counterexample is included even though the first already refutes the conjunction.
-/
namespace KurkovEvidence
open OMA.S_oeis_a380971

theorem first_values : b 10 = 5 ∧ firstRHS 1 2 = 4 := by decide +kernel

theorem second_values : triangle 2 0 = 1 ∧ secondRHS 2 0 = 3 := by decide +kernel

theorem first_refuted : ¬ firstConjecture := fun h =>
  (by decide +kernel : b 10 ≠ firstRHS 1 2) (h 1 2)

theorem second_refuted : ¬ secondConjecture := fun h =>
  (by decide +kernel : triangle 2 0 ≠ secondRHS 2 0) (h 2 0 (by decide))

end KurkovEvidence

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a380971.main) := by
  intro h
  exact KurkovEvidence.first_refuted h.1

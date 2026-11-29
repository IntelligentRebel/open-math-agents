import PrimeCorrespondence

/-! Finite arithmetic part of the uniform squarefree classification at c ≥ 2.
The included prime list is certified from Mathlib's Nat.Prime, separately from
our independent trial-division Python calculation. -/
namespace SquarefreeBounds

set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem table_eq : (List.range 11412).filter (fun n => decide n.Prime) =
    AbundantResidual.primes := by
  rw [← AbundantResidual.primes_table]
  congr 1
  funext n
  simp [← AbundantResidual.trialPrime_correct n]

/-- The numerator and denominator of the product of (q+1)/q for the given
entries in the inclusive interval [p,endpoint]. -/
def products (table : List Nat) (p endpoint : Nat) : Nat × Nat :=
  table.foldl (fun (z : Nat × Nat) q =>
    if p ≤ q ∧ q ≤ endpoint then (z.1*(q+1), z.2*q) else z) (1,1)

def deficient (table : List Nat) (p : Nat) : Bool :=
  let z := products table p (p*(p+1))
  decide (z.1 < 2*z.2)

/-- All odd residual intervals fit strictly below the cutoff 11412 and the
full terminal product of each has abundancy strictly below 2. -/
theorem residual_odd :
    [3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,61,73,101].all
      (fun p => decide (p*(p+1)<11412) &&
        deficient ((List.range 11412).filter (fun q => decide q.Prime)) p) := by
  rw [table_eq]
  decide +kernel

/-- The p=2 cut is six and the three possible endpoints are 2,3,5. -/
theorem small_even :
    (List.range 7).filter (fun q => decide q.Prime) = [2,3,5] ∧
    products [2,3,5] 2 2 = (3,2) ∧ products [2,3,5] 2 3 = (12,6) ∧
    products [2,3,5] 2 5 = (72,30) := by decide +kernel

#print axioms residual_odd
#print axioms small_even
end SquarefreeBounds

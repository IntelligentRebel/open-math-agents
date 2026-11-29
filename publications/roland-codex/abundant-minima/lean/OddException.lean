import Std

/- The source's p=3 case, expressed without Mathlib. divisorSum is the ordinary
   sum of all positive divisors, including 1 and n. The finite universal prevents
   smaller odd strictly abundant positive integers. -/
namespace AbundantResidual

def divisorSum (n : Nat) : Nat :=
  ((List.range (n+1)).filter (fun d => 0 < d && n % d == 0)).sum

set_option maxHeartbeats 0 in
set_option maxRecDepth 2000000 in
theorem smallestOddAbundant :
    945 % 2 = 1 ∧ 2*945 < divisorSum 945 ∧
      (∀ n : Fin 945, n.val % 2 = 1 → divisorSum n.val ≤ 2*n.val) := by
  decide +kernel

end AbundantResidual
#print axioms AbundantResidual.smallestOddAbundant

import Mathlib.Data.Nat.Prime.Defs
import FiniteResidual

namespace AbundantResidual

theorem trialPrime_correct (n : Nat) : trialPrime n = true ↔ n.Prime := by
  rw [Nat.prime_def_le_sqrt]
  simp only [trialPrime, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    List.mem_range, bne_iff_ne]
  constructor
  · rintro ⟨hn, hs⟩
    refine ⟨hn, ?_⟩
    intro m hm hu hd
    have h := hs (m-2) (by omega)
    have e : m-2+2 = m := by omega
    exact h (by simpa only [e] using Nat.mod_eq_zero_of_dvd hd)
  · rintro ⟨hn, hs⟩
    refine ⟨hn, ?_⟩
    intro k hk hd
    exact hs (k+2) (by omega) (by omega) (Nat.dvd_of_mod_eq_zero hd)

theorem finitePrimeTable_complete (n : Nat) :
    n ∈ primes ↔ n < 11412 ∧ n.Prime := by
  rw [← primes_table, List.mem_filter, List.mem_range, trialPrime_correct]

end AbundantResidual
#print axioms AbundantResidual.finitePrimeTable_complete

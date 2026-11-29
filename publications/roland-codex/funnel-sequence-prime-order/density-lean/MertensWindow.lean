import PrimeNumberTheoremAnd.IEANTN.Mertens
import MertensDifference

open Filter Finset
open scoped Topology

namespace FunnelDensity

theorem primeWindow_tendsto_log_two :
    Tendsto (fun n : ℕ ↦ ∑ p ∈ (Ioc n.sqrt n).filter Nat.Prime, (p : ℝ)⁻¹)
      atTop (𝓝 (Real.log 2)) :=
  window_of_mertens Mertens.M Mertens.E₂p
    ((Asymptotics.isLittleO_one_iff ℝ).mp Mertens.E₂p.bound') Mertens.sum_prime_div_eq

#print axioms primeWindow_tendsto_log_two

end FunnelDensity

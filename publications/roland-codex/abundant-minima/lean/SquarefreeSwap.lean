import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! A one-prime exchange in the *actual* arithmetic function sigma 1. It
eliminates every squarefree terminal prime q > p(p+1) for all real thresholds:
the new number is smaller and has strictly larger abundancy. -/
namespace SquarefreeSwap
open ArithmeticFunction

private theorem sigma_prime {p : Nat} (hp : p.Prime) : sigma 1 p = 1+p := by
  simpa [Finset.sum_range_succ] using sigma_one_apply_prime_pow (i := 1) hp

private theorem sigma_prime_squared {p : Nat} (hp : p.Prime) : sigma 1 (p^2) = 1+p+p^2 := by
  simpa [Finset.sum_range_succ] using sigma_one_apply_prime_pow (i := 2) hp

/-- Write a squarefree candidate as R*p*q with distinct primes p and q and
coprime remainder R. Compare abundancies by cross-multiplication. -/
theorem exchange {p q R : Nat} (hp : p.Prime) (hq : q.Prime) (hR : 0<R)
    (hrp : R.Coprime p) (hrq : R.Coprime q) (bound : p*(p+1)<q) :
    R*p^2 < R*(p*q) ∧
    sigma 1 (R*(p*q)) * (R*p^2) < sigma 1 (R*p^2) * (R*(p*q)) := by
  have hpq : p<q := by nlinarith
  have cop := (Nat.coprime_primes hp hq).mpr (ne_of_lt hpq)
  have hsize := Nat.mul_lt_mul_of_pos_left (Nat.mul_lt_mul_of_pos_left hpq hp.pos) hR
  refine ⟨by simpa [pow_two] using hsize, ?_⟩
  rw [isMultiplicative_sigma.map_mul_of_coprime (hrp.mul_right hrq),
      isMultiplicative_sigma.map_mul_of_coprime cop,
      isMultiplicative_sigma.map_mul_of_coprime (hrp.pow_right 2),
      sigma_prime hp, sigma_prime hq, sigma_prime_squared hp]
  have gain : (1+p)*(1+q)*p^2 < (1+p+p^2)*(p*q) := by
    nlinarith [Nat.mul_lt_mul_of_pos_left bound hp.pos]
  have hs : 0 < sigma 1 R := sigma_pos_iff.mpr hR
  have hmul := Nat.mul_lt_mul_of_pos_left gain (Nat.mul_pos hs hR)
  simpa only [Nat.mul_comm, Nat.mul_left_comm, Nat.mul_assoc] using hmul

noncomputable def abundancy (n : Nat) : ℝ := (sigma 1 n : ℝ) / (n : ℝ)

/-- A number qualifying at a *weak* real threshold gives, by the exchange, a
strictly smaller number whose ratio is *strictly* above that same threshold.
No restriction on c is needed. -/
theorem preserves_threshold {p q R : Nat} (hp : p.Prime) (hq : q.Prime) (hR : 0<R)
    (hrp : R.Coprime p) (hrq : R.Coprime q) (bound : p*(p+1)<q)
    (c : ℝ) (hc : c ≤ abundancy (R*(p*q))) :
    R*p^2 < R*(p*q) ∧ c < abundancy (R*p^2) := by
  obtain ⟨hne, hcross⟩ := exchange hp hq hR hrp hrq bound
  have hn : 0 < ((R*(p*q) : Nat) : ℝ) := by
    exact_mod_cast Nat.mul_pos hR (Nat.mul_pos hp.pos hq.pos)
  have hm : 0 < ((R*p^2 : Nat) : ℝ) := by
    exact_mod_cast Nat.mul_pos hR (pow_pos hp.pos 2)
  refine ⟨hne, hc.trans_lt ((div_lt_div_iff₀ hn hm).mpr ?_)⟩
  exact_mod_cast hcross

/-- The exchange keeps the prescribed least prime factor. -/
theorem minFac_preserved {p q R : Nat} (hp : p.Prime) (hR : 0<R)
    (hmin : (R*(p*q)).minFac=p) : (R*p^2).minFac=p := by
  have hlarge : 1 < R*p^2 := by
    calc 1 < p^2 := by nlinarith [hp.two_le]
         _ ≤ R*p^2 := Nat.le_mul_of_pos_left _ hR
  let d := (R*p^2).minFac
  have hd : d.Prime := Nat.minFac_prime (ne_of_gt hlarge)
  have divides_new : d ∣ R*p^2 := Nat.minFac_dvd _
  have divides_old : d ∣ R*(p*q) := by
    rcases hd.dvd_mul.mp divides_new with hr | hpow
    · exact dvd_mul_of_dvd_left hr _
    · have hdv : d ∣ p := hd.dvd_of_dvd_pow hpow
      exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_left hdv _) _
  refine le_antisymm (Nat.minFac_le_of_dvd hp.two_le ?_) ?_
  · rw [pow_two]
    exact dvd_mul_of_dvd_right (dvd_mul_right p p) _
  · calc p = (R*(p*q)).minFac := hmin.symm
         _ ≤ (R*p^2).minFac := Nat.minFac_le_of_dvd hd.two_le divides_old

/-- Finite even comparisons use the divisor sum from Mathlib. -/
theorem even_divisor_sums : sigma 1 2 = 3 ∧ sigma 1 4 = 7 ∧ sigma 1 6 = 12 ∧
    sigma 1 24 = 60 ∧ sigma 1 30 = 72 := by decide +kernel

#print axioms even_divisor_sums
#print axioms minFac_preserved
#print axioms preserves_threshold
#print axioms exchange
end SquarefreeSwap

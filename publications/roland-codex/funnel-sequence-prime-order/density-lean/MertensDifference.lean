import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic

open Filter Finset
open scoped Topology

namespace FunnelDensity

/-- Cancelling the constant in Mertens' second theorem on the interval (√n,n]. -/
theorem window_of_mertens (C : ℝ) (E : ℝ → ℝ)
    (hE : Tendsto E atTop (𝓝 0))
    (hM : ∀ x : ℝ, ∑ p ∈ Ioc 0 ⌊x⌋₊ with p.Prime, (1 : ℝ) / p =
      Real.log (Real.log x) + C + E x) :
    Tendsto (fun n : ℕ ↦ ∑ p ∈ (Ioc n.sqrt n).filter Nat.Prime, (p : ℝ)⁻¹)
      atTop (𝓝 (Real.log 2)) := by
  have hn : Tendsto (fun n : ℕ ↦ (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hs : Tendsto (fun n : ℕ ↦ Real.sqrt (n : ℝ)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp hn
  have ht : Tendsto (fun n : ℕ ↦ Real.log 2 + E n - E (Real.sqrt n)) atTop
      (𝓝 (Real.log 2)) := by
    simpa using ((tendsto_const_nhds (x := Real.log 2)).add (hE.comp hn)).sub (hE.comp hs)
  apply ht.congr'
  filter_upwards [eventually_ge_atTop 2] with n hn2
  have hx : 1 < (n : ℝ) := by exact_mod_cast (show 1 < n by omega)
  have hlog := (Real.log_pos hx).ne'
  have hsum := Finset.sum_Ioc_consecutive
    (fun p : ℕ ↦ if p.Prime then (p : ℝ)⁻¹ else 0) (Nat.zero_le n.sqrt) (Nat.sqrt_le_self n)
  have htop := hM n
  have hbot := hM (Real.sqrt n)
  simp only [Finset.sum_filter, one_div, Nat.floor_natCast,
    Real.nat_floor_real_sqrt_eq_nat_sqrt] at htop hbot ⊢
  rw [Real.log_sqrt (Nat.cast_nonneg _), Real.log_div hlog (by norm_num)] at hbot
  linarith

end FunnelDensity

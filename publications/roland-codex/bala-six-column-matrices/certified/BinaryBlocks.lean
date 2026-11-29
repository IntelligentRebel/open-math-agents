import Mathlib.Algebra.BigOperators.ModEq
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Data.Nat.Choose.Multinomial
import Mathlib.Data.Nat.GCD.BigOperators
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic

namespace BalaArrayAudit

open Finset

/-- Product of the first m positive odd integers. -/
def oddProduct (m : ℕ) : ℕ := ∏ i ∈ range m, (2*i+1)

private lemma oddProduct_succ (m : ℕ) : oddProduct (m+1) = oddProduct m * (2*m+1) :=
  prod_range_succ _ _

/-- Product of 2d odd offsets starting after z, for an even z. -/
private def block (d z : ℕ) := ∏ i ∈ range (2*d), (z + (2*i+1))

private lemma pair_block (d z : ℕ) :
    block d z = ∏ i ∈ range d, (z + (2*i+1)) * (z + (2*(d+(d-1-i))+1)) := by
  rw [block, two_mul, prod_range_add]
  rw [← prod_range_reflect (fun i => z + (2*(d+i)+1)) d, ← prod_mul_distrib]

private lemma shift_block (d j : ℕ) :
    block d (j*(4*d)) ≡ block d 0 [MOD (4*d)^2] := by
  rw [pair_block, pair_block]
  apply Nat.ModEq.prod
  intro i hi
  have hi' := mem_range.mp hi
  let u := 2*i + 1
  let v := 2*(d+(d-1-i))+1
  have huv : u+v=4*d := by dsimp [u,v]; omega
  change (j*(4*d)+u)*(j*(4*d)+v) ≡ (0+u)*(0+v) [MOD (4*d)^2]
  have eq : (j*(4*d)+u)*(j*(4*d)+v) = u*v + j*(j+1)*(4*d)^2 := by
    calc
      _ = u*v + j*(4*d)*(u+v) + (j*(4*d))^2 := by ring
      _ = _ := by rw [huv]; ring
  simp [eq, Nat.ModEq]

/-- Odd factors in h complete blocks of length 4d, modulo (4d)^2. -/
theorem odd_product_blocks (d h : ℕ) :
    oddProduct ((2*d)*h) ≡ oddProduct (2*d)^h [MOD (4*d)^2] := by
  induction h with
  | zero => simp [oddProduct, Nat.ModEq]
  | succ h ih =>
    have split : oddProduct ((2*d)*(h+1)) = oddProduct ((2*d)*h) * block d (h*(4*d)) := by
      rw [oddProduct, Nat.mul_succ, prod_range_add]
      congr 1
      apply prod_congr rfl
      intro i _
      ring
    have base : block d 0 = oddProduct (2*d) := by simp [block, oddProduct]
    rw [split, pow_succ]
    exact ih.mul (base ▸ shift_block d h)


private theorem odd_product_profile {α : Type*} (S : Finset α) (a : α → ℕ) (d : ℕ) :
    oddProduct ((2*d)*(∑ e ∈ S, a e)) ≡ ∏ e ∈ S, oddProduct ((2*d)*a e) [MOD (4*d)^2] := by
  apply (odd_product_blocks d _).trans
  rw [← prod_pow_eq_pow_sum]
  exact Nat.ModEq.prod (fun e _ => (odd_product_blocks d (a e)).symm)

private theorem double_factorial_split (m : ℕ) :
    (2*m).factorial = 2^m * m.factorial * oddProduct m := by
  induction m with
  | zero => simp [oddProduct]
  | succ m ih =>
    rw [Nat.mul_succ, Nat.factorial_succ (2*m+1), Nat.factorial_succ (2*m), ih,
      Nat.factorial_succ, pow_succ, oddProduct_succ]
    ring

/-- Exact multinomial doubling identity, with all powers of two canceled. -/
theorem double_profile_identity {α : Type*} (S : Finset α) (a : α → ℕ) :
    Nat.multinomial S (fun e => 2*a e) * (∏ e ∈ S, oddProduct (a e)) =
      Nat.multinomial S a * oddProduct (∑ e ∈ S, a e) := by
  classical
  let N := ∑ e ∈ S, a e
  let D := ∏ e ∈ S, (a e).factorial
  let U := ∏ e ∈ S, oddProduct (a e)
  have h := Nat.multinomial_spec S (fun e => 2*a e)
  simp only [← Finset.mul_sum, double_factorial_split, prod_mul_distrib, prod_pow_eq_pow_sum] at h
  change 2^N * D * U * Nat.multinomial S (fun e => 2*a e) =
    2^N * N.factorial * oddProduct N at h
  have low : D * Nat.multinomial S a = N.factorial := Nat.multinomial_spec S a
  rw [← low] at h
  have hp : 0 < 2^N*D := Nat.mul_pos (pow_pos (by decide) _) (Nat.prod_factorial_pos S a)
  apply Nat.eq_of_mul_eq_mul_left hp
  change (2^N*D) * (Nat.multinomial S (fun e => 2*a e) * U) =
    (2^N*D) * (Nat.multinomial S a * oddProduct N)
  simpa only [mul_assoc, mul_comm, mul_left_comm] using h


theorem coprime_odd_product (m : ℕ) : Nat.Coprime 2 (oddProduct m) :=
  Nat.Coprime.prod_right (fun i _ => Nat.coprime_two_left.mpr ⟨i, rfl⟩)

/-- Lift a congruence between the products of odd factors by the valuation
of the lower multinomial. -/
theorem binary_double_of_units {α : Type*} (S : Finset α) (x : α → ℕ) (t b : ℕ)
    (units : oddProduct (∑ e ∈ S, x e) ≡ ∏ e ∈ S, oddProduct (x e) [MOD 2^b])
    (low : 2^t ∣ Nat.multinomial S x) :
    Nat.multinomial S (fun e => 2*x e) ≡ Nat.multinomial S x [MOD 2^(t+b)] := by
  let D := ∏ e ∈ S, oddProduct (x e)
  let U := oddProduct (∑ e ∈ S, x e)
  have cop : Nat.Coprime (2^(t+b)) D :=
    (Nat.Coprime.prod_right (fun e _ => coprime_odd_product (x e))).pow_left _
  apply Nat.ModEq.cancel_right_of_coprime cop (c := D)
  rw [show Nat.multinomial S (fun e => 2*x e) * D = Nat.multinomial S x * U from
    double_profile_identity S x]
  obtain ⟨z, hz⟩ := low
  rw [hz, pow_add, mul_assoc, mul_assoc]
  exact (units.mul_left z).mul_left' _

/-- Compare arbitrary doubled multinomial profiles when every upper
multiplicity contains 2^(b+2). Any known valuation t of the lower
multinomial adds to the modulus from the blocks. -/
theorem binary_dilated_profile {α : Type*} (S : Finset α) (a : α → ℕ) (b t : ℕ)
    (low : 2^t ∣ Nat.multinomial S (fun e => (2*2^b) * a e)) :
    Nat.multinomial S (fun e => 2*((2*2^b)*a e)) ≡
      Nat.multinomial S (fun e => (2*2^b)*a e) [MOD 2^(t+2*(b+2))] := by
  let x := fun e => (2*2^b)*a e
  let D := ∏ e ∈ S, oddProduct (x e)
  let U := oddProduct (∑ e ∈ S, x e)
  have units : U ≡ D [MOD (4*2^b)^2] := by
    dsimp [U,D,x]
    rw [← mul_sum]
    exact odd_product_profile S a (2^b)
  apply binary_double_of_units S x t (2*(b+2)) _ low
  change U ≡ D [MOD 2^(2*(b+2))]
  convert! units using 1
  rw [mul_comm 2 (b+2), pow_mul, pow_add]
  ring

#print axioms binary_dilated_profile

#print axioms double_profile_identity

#print axioms odd_product_blocks
end BalaArrayAudit

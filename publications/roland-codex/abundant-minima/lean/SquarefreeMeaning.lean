import SquarefreeSwap
import SquarefreeBounds

namespace SquarefreeMeaning
open ArithmeticFunction

def primesBelow : List Nat := (List.range 11412).filter (fun q => decide q.Prime)

def window (p u : Nat) (table : List Nat) := table.filter (fun q => decide (p ≤ q ∧ q ≤ u))

private theorem fold_factors (table : List Nat) (p u A B : Nat) :
    table.foldl (fun (z : Nat × Nat) q =>
      if p ≤ q ∧ q ≤ u then (z.1*(q+1),z.2*q) else z) (A,B) =
    (A*((window p u table).map (·+1)).prod, B*(window p u table).prod) := by
  induction table generalizing A B with
  | nil => simp [window]
  | cons q t ih =>
    by_cases h : p ≤ q ∧ q ≤ u
    · simpa [window, h, Nat.mul_assoc] using ih (A*(q+1)) (B*q)
    · simpa [window, h] using ih A B

private theorem products_factors (table : List Nat) (p u : Nat) :
    SquarefreeBounds.products table p u =
    (((window p u table).map (·+1)).prod, (window p u table).prod) := by
  simpa only [SquarefreeBounds.products, one_mul] using fold_factors table p u 1 1

private theorem deficient_iff (table : List Nat) (p : Nat) :
    SquarefreeBounds.deficient table p ↔
    ((window p (p*(p+1)) table).map (·+1)).prod < 2*(window p (p*(p+1)) table).prod := by
  simp only [SquarefreeBounds.deficient, products_factors, decide_eq_true_eq]

private theorem sigma_product (xs : List Nat) (distinct : xs.Nodup)
    (primes : ∀ q ∈ xs, q.Prime) : sigma 1 xs.prod = (xs.map (·+1)).prod := by
  have h := (isMultiplicative_sigma (k := 1)).map_prod_of_prime xs.toFinset (by simpa using primes)
  simp only [List.prod_toFinset _ distinct, List.map_id'] at h
  rw [h]
  apply congrArg List.prod
  apply List.map_congr_left
  intro q hq
  simpa [Finset.sum_range_succ, Nat.add_comm] using sigma_one_apply_prime_pow (i := 1) (primes q hq)

/-- Express the exact interval candidate as the product of all its primes. -/
def candidate (p : Nat) : Nat := (window p (p*(p+1)) primesBelow).prod

/-- For each residual odd start the entire allowed prime interval through
p(p+1) has strict deficiency, in the actual arithmetic divisor sum. -/
theorem residual_odd_sigma (p : Nat)
    (hp : p ∈ [3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,61,73,101]) :
    p*(p+1)<11412 ∧ sigma 1 (candidate p) < 2*(candidate p) := by
  have hv := List.all_eq_true.mp SquarefreeBounds.residual_odd p hp
  change (decide (p*(p+1)<11412) && SquarefreeBounds.deficient primesBelow p) = true at hv
  obtain ⟨hcap,hdef⟩ := Bool.and_eq_true_iff.mp hv
  refine ⟨of_decide_eq_true hcap, ?_⟩
  let xs := window p (p*(p+1)) primesBelow
  have hs : xs.Nodup := ((List.nodup_range.filter _).filter _)
  have hpr : ∀ q ∈ xs, q.Prime := by
    intro q hq
    have hlow := (List.mem_filter.mp hq).1
    exact of_decide_eq_true (List.mem_filter.mp hlow).2
  change sigma 1 xs.prod < 2*xs.prod
  rw [sigma_product xs hs hpr]
  exact (deficient_iff primesBelow p).mp hdef

#print axioms residual_odd_sigma
end SquarefreeMeaning

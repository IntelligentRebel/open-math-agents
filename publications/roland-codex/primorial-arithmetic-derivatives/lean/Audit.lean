import ExponentRecovery

namespace ExponentAudit

/-- Independent spelling of the factorization clause using only Nat.factorization. -/
theorem recover_index {p q e : ℕ} (pr : Nat.Prime p) (qr : Nat.Prime q)
    (hne : p ≠ q) (lo : 2 ≤ e) (hi : e < p) :
    (p^(e-1)*(p+e*q)).factorization p + 1 = e := by
  simpa only [Nat.add_comm] using ExponentRecovery.recover pr qr hne lo hi rfl

private def W (s : ℕ) : ℕ := ∏ r ∈ Finset.range s with r.Prime, r

private theorem weight_eq {s : ℕ} (hs : 0 < s) : W s = ExponentRecovery.weight s := by
  simp only [W, ExponentRecovery.weight, primorial, show s-1+1 = s by omega]

/-- The independent statement writes the paper's weight explicitly as a strict prime product. -/
theorem pair_and_divisibility {p q e f i j : ℕ} (pr : p.Prime) (qr : q.Prime) (qp : q < p)
    (emin : 2 ≤ e) (emax : e < p) (fmin : 2 ≤ f) (fmax : f < p) (ip : i < p) (jp : j < p)
    (a : p^(e-1)*(p+e*q) = W q + i * W p)
    (b : p^(f-1)*(p+f*q) = W q + j * W p) :
    e = f ∧ i = j ∧ (∏ r ∈ Finset.range q with r.Prime, r) ∣ p+e*q := by
  rw [weight_eq qr.pos, weight_eq pr.pos] at a b
  have h := ExponentRecovery.unique_pair pr qr (by omega) emin emax fmin fmax ip jp a.symm b.symm
  refine ⟨h.2, h.1, ?_⟩
  change W q ∣ p+e*q
  rw [weight_eq qr.pos]
  exact ExponentRecovery.weight_divides_cofactor pr qp.le a.symm

#print axioms recover_index
#print axioms pair_and_divisibility
end ExponentAudit

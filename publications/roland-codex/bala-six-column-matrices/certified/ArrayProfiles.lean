import OMAStatements.S_oeis_a172572
import BinaryExceptional

namespace BalaArrayAudit
open Finset MvPolynomial OMA.S_oeis_a172572

def edges : Finset (Finset (Fin 6)) := (univ : Finset (Fin 6)).powersetCard 2

noncomputable def incidence (e : Finset (Fin 6)) : Fin 6 →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm (fun v => if v ∈ e then 1 else 0)

noncomputable def margin (n : ℕ) : Fin 6 →₀ ℕ := Finsupp.equivFunOnFinite.symm (fun _ => n)

noncomputable def rowPoly : MvPolynomial (Fin 6) ℕ := ∑ e ∈ edges, monomial (incidence e) 1

theorem array_coefficient (n : ℕ) : a n = coeff (margin n) (rowPoly ^ (3*n)) := by
  classical
  have data (f : Fin (3*n) → Finset (Fin 6)) :
      (∑ i, incidence (f i)) = margin n ↔
        ∀ v : Fin 6, (univ.filter (fun i => v ∈ f i)).card = n := by
    rw [DFunLike.ext_iff]
    simp [Finsupp.finsetSum_apply, incidence, margin]
  unfold rowPoly
  rw [Finset.sum_pow', coeff_sum]
  simp_rw [← monomial_sum_one, coeff_monomial, data]
  simp [a, edges]

def profileDegree (m : Finset (Fin 6) → ℕ) (v : Fin 6) : ℕ :=
  ∑ e ∈ edges.filter (v ∈ ·), m e

noncomputable def profiles (n : ℕ) : Finset (Finset (Fin 6) → ℕ) := by
  classical exact (piAntidiag edges (3*n)).filter fun m => ∀ v, profileDegree m v = n

theorem count_profiles (n : ℕ) : a n = ∑ m ∈ profiles n, Nat.multinomial edges m := by
  classical
  have data (m : Finset (Fin 6) → ℕ) :
      (∑ e ∈ edges, m e • incidence e) = margin n ↔ ∀ v, profileDegree m v = n := by
    rw [DFunLike.ext_iff]
    simp [Finsupp.finsetSum_apply, incidence, margin, profileDegree, Finset.sum_filter, mul_ite]
  rw [array_coefficient, rowPoly, sum_pow_eq_sum_piAntidiag, coeff_sum, profiles, sum_filter]
  apply sum_congr rfl
  intro m _
  rw [← map_natCast (C : ℕ →+* MvPolynomial (Fin 6) ℕ), coeff_C_mul]
  simp_rw [monomial_pow, one_pow, ← monomial_sum_one, coeff_monomial, data]
  split <;> simp_all


private def scale (p : ℕ) (hp : p ≠ 0) : (Finset (Fin 6) → ℕ) ↪ (Finset (Fin 6) → ℕ) :=
  ⟨(p • ·), nsmul_right_injective hp⟩

private lemma degree_scale (p : ℕ) (m : Finset (Fin 6) → ℕ) (v : Fin 6) :
    profileDegree (p • m) v = p * profileDegree m v := by
  simp [profileDegree, Pi.smul_apply, mul_sum]

private lemma mem_profiles (m : Finset (Fin 6) → ℕ) (n : ℕ) :
    m ∈ profiles n ↔ m ∈ piAntidiag edges (3*n) ∧ ∀ v, profileDegree m v = n := by
  classical exact mem_filter

private lemma map_profiles (p n : ℕ) (hp : p ≠ 0) :
    (profiles n).map (scale p hp) =
      (profiles (p*n)).filter (fun m => ∀ e ∈ edges, p ∣ m e) := by
  classical
  have raw : (piAntidiag edges (3*n)).map (scale p hp) =
      (piAntidiag edges (3*(p*n))).filter (fun m => ∀ e ∈ edges, p ∣ m e) := by
    rw [show 3*(p*n) = p*(3*n) by ring]
    ext x
    simpa only [mem_map, mem_filter, scale] using
      (Finset.ext_iff.mp (map_nsmul_piAntidiag edges (3*n) hp) x)
  ext m
  constructor
  · intro h
    obtain ⟨x,hx,rfl⟩ := mem_map.mp h
    have hlow := (mem_profiles x n).mp hx
    have hraw : scale p hp x ∈ (piAntidiag edges (3*n)).map (scale p hp) :=
      mem_map.mpr ⟨x,hlow.1,rfl⟩
    rw [raw] at hraw
    obtain ⟨hdiag,hdiv⟩ := mem_filter.mp hraw
    apply mem_filter.mpr
    refine ⟨(mem_profiles _ _).mpr ⟨hdiag,?_⟩, hdiv⟩
    intro v
    exact (degree_scale p x v).trans (congrArg (p*·) (hlow.2 v))
  · intro h
    obtain ⟨hhi,hdiv⟩ := mem_filter.mp h
    obtain ⟨hdiag,hdeg⟩ := (mem_profiles _ _).mp hhi
    have hraw : m ∈ (piAntidiag edges (3*n)).map (scale p hp) := by
      rw [raw]
      exact mem_filter.mpr ⟨hdiag,hdiv⟩
    obtain ⟨x,hx,rfl⟩ := mem_map.mp hraw
    refine mem_map.mpr ⟨x,(mem_profiles _ _).mpr ⟨hx,?_⟩,rfl⟩
    intro v
    exact Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero hp)
      ((degree_scale p x v).symm.trans (hdeg v))

/-- Grouping by profiles turns a termwise comparison of a profile and its
dilate into the entire congruence for the officially defined array count. -/
theorem array_step_of_profile_step (p n r : ℕ) (hp : p.Prime)
    (compare : ∀ x ∈ profiles (n*p^r), Nat.multinomial edges (p • x) ≡
      Nat.multinomial edges x [MOD p^(2*(r+1))]) :
    a (n*p^(r+1)) ≡ a (n*p^r) [MOD p^(2*(r+1))] := by
  classical
  let k := n*p^r
  let Q := p^(2*(r+1))
  let pred := fun x : Finset (Fin 6) → ℕ => ∀ e ∈ edges, p ∣ x e
  have index : n*p^(r+1) = p*k := by dsimp [k]; ring
  have zero (m : Finset (Fin 6) → ℕ) (hm : m ∈ profiles (p*k)) (hn : ¬ pred m) :
      Q ∣ Nat.multinomial edges m := by
    obtain ⟨dg,deg⟩ := (mem_profiles _ _).mp hm
    have tot := (mem_piAntidiag.mp dg).1
    have powers : p^(r+1) ∣ p*k := ⟨n, by dsimp [k]; ring⟩
    have ha : ∃ e ∈ edges, ¬ p^(0+1) ∣ m e := by
      by_contra! h
      apply hn
      simpa only [Nat.zero_add, pow_one] using h
    apply profile_pow_dvd edges m (s:=0) (r:=r+1) hp ha
    · rw [tot]
      exact dvd_mul_of_dvd_right powers _
    · intro v
      change p^(r+1) ∣ profileDegree m v
      rw [deg v]
      exact powers
  rw [index, count_profiles, count_profiles]
  change (∑ m ∈ profiles (p*k), Nat.multinomial edges m) ≡
    ∑ m ∈ profiles k, Nat.multinomial edges m [MOD Q]
  calc
    _ ≡ ∑ m ∈ profiles (p*k), (if pred m then Nat.multinomial edges m else 0) [MOD Q] := by
      apply Nat.ModEq.sum
      intro m hm
      by_cases h : pred m
      · simp [h, Nat.ModEq]
      · simpa only [if_neg h] using (Nat.modEq_zero_iff_dvd.mpr (zero m hm h))
    _ = ∑ m ∈ (profiles (p*k)).filter pred, Nat.multinomial edges m := (sum_filter ..).symm
    _ = ∑ x ∈ profiles k, Nat.multinomial edges (p • x) := by
      rw [show (profiles (p*k)).filter pred = _ from (map_profiles p k hp.ne_zero).symm]
      simp [scale]
    _ ≡ _ [MOD Q] := Nat.ModEq.sum compare

/-- The full p=2 branch of the official second congruence for all n and r. -/
theorem official_binary_tower : ∀ n r : ℕ, 1 ≤ n → 1 ≤ r →
    (a (n*2^r) : ℤ) ≡ a (n*2^(r-1)) [ZMOD (2 : ℤ)^(2*r)] := by
  intro n r _ hr
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : r ≠ 0)
  have h := array_step_of_profile_step 2 n k Nat.prime_two (by
    intro x hx
    obtain ⟨hdiag,hdeg⟩ := (mem_profiles _ _).mp hx
    apply binary_profile_comparison edges x k
    · rw [(mem_piAntidiag.mp hdiag).1]
      exact ⟨3*n,by ring⟩
    · intro v
      change 2^k ∣ profileDegree x v
      rw [hdeg v]
      exact dvd_mul_left _ _)
  exact_mod_cast h
#print axioms array_step_of_profile_step
#print axioms official_binary_tower

#print axioms array_coefficient
#print axioms count_profiles
end BalaArrayAudit

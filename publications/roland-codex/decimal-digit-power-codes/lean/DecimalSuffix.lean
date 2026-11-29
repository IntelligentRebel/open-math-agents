import Mathlib.NumberTheory.Multiplicity
import Mathlib.NumberTheory.Padics.PadicVal.Basic
import Mathlib.Data.Nat.Digits.Lemmas
import Mathlib.Tactic

/-! Hagen von Eitzen's Conjecture 2 on individual decimal digit-power words. -/
namespace DecimalDigitPowers

/-- Ordinary decimal notation in reading order; zero is the one-letter word [0]. -/
def decimalWord (n : ℕ) : List ℕ :=
  if n = 0 then [0] else (Nat.digits 10 n).reverse

theorem decimalWord_length (n : ℕ) :
    (decimalWord n).length = Nat.log 10 n + 1 := by
  by_cases hn : n = 0
  · simp [hn, decimalWord]
  · simp [decimalWord, hn, Nat.length_digits 10 n (by decide) hn]

/-- This is the block length used in the official MO151131 definition. -/
theorem decimalWord_length_max (n : ℕ) :
    (decimalWord n).length = max 1 (Nat.digits 10 n).length := by
  by_cases hn : n = 0
  · simp [hn, decimalWord]
  · have hd : 0 < (Nat.digits 10 n).length :=
      List.length_pos_iff.mpr (fun h => hn (Nat.digits_eq_nil_iff_eq_zero.mp h))
    simp [decimalWord, hn, max_eq_right (show 1 ≤ (Nat.digits 10 n).length by omega)]

private theorem value_word (n : ℕ) :
    Nat.ofDigits 10 (decimalWord n).reverse = n := by
  by_cases hn : n = 0
  · simp [hn, decimalWord]
  · simp [decimalWord, hn, Nat.ofDigits_digits]

/-- Reading a suffix gives both the value inequality and the precise congruence. -/
theorem suffix_arithmetic {x y : ℕ} (h : (decimalWord x).IsSuffix (decimalWord y)) :
    x ≤ y ∧ x ≡ y [MOD 10 ^ (Nat.log 10 x + 1)] := by
  obtain ⟨pre, hp⟩ := h
  have hv := congrArg (fun l : List ℕ => Nat.ofDigits 10 l.reverse) hp
  simp only [List.reverse_append, Nat.ofDigits_append, value_word, List.length_reverse,
    decimalWord_length] at hv
  have hxy : x ≤ y := by omega
  exact ⟨hxy, (Nat.modEq_iff_exists_eq_add hxy).2 ⟨_, hv.symm⟩⟩

private theorem digit_table :
    ∀ a b : Fin 10, a < b → (a : ℕ) ≠ 1 →
      (2 ∣ (a : ℕ) ↔ 2 ∣ (b : ℕ)) → (5 ∣ (a : ℕ) ↔ 5 ∣ (b : ℕ)) →
      2 ≤ (a : ℕ) ∧ 5 ∣ (b : ℕ)^4 - (a : ℕ)^4 ∧
      ¬ 5 ∣ (b : ℕ)^4 ∧ ¬ 125 ∣ (b : ℕ)^4 - (a : ℕ)^4 := by decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
private theorem small_exponents :
    ∀ a b : Fin 10, ∀ k : Fin 20, 2 ≤ (a : ℕ) → a < b → 3 ≤ (k : ℕ) →
    ¬ (a : ℕ)^(k : ℕ) ≡ (b : ℕ)^(k : ℕ)
      [MOD 10 ^ (Nat.log 10 ((a : ℕ)^(k : ℕ)) + 1)] := by decide

private theorem large_power_bound (k : ℕ) (hk : 20 ≤ k) :
    (25*k)^2 ≤ 2^k := by
  induction k, hk using Nat.le_induction with
  | base => decide
  | succ k hk ih =>
    rw [pow_succ 2 k]
    nlinarith [Nat.mul_le_mul_left k (show 3 ≤ k by omega)]

private theorem lte_bound {a b k m : ℕ} (hab : a < b) (hk : k ≠ 0)
    (hfive : 5 ∣ b^4-a^4) (hunit : ¬5 ∣ b^4) (h125 : ¬125 ∣ b^4-a^4)
    (h : a^k ≡ b^k [MOD 10^m]) : 5^m ≤ 25*k := by
  have h' := (h.of_dvd (pow_dvd_pow_of_dvd (by decide : 5 ∣ 10) m)).pow 4
  have hp : (a^4)^k ≡ (b^4)^k [MOD 5^m] := by
    simpa only [← pow_mul, Nat.mul_comm k 4] using h'
  have hd := (Nat.modEq_iff_dvd' (Nat.pow_le_pow_left
    (Nat.pow_le_pow_left hab.le 4) k)).1 hp
  have hv := pow_dvd_iff_le_emultiplicity.mp hd
  rw [Nat.emultiplicity_pow_sub_pow (by decide : Nat.Prime 5) (by decide : Odd (5:ℕ))
    hfive hunit k] at hv
  have hn : b^4-a^4 ≠ 0 := by
    have := Nat.pow_lt_pow_left hab (by decide : 4 ≠ 0)
    omega
  have hval := padicValNat_eq_emultiplicity_of_ne_one (by decide : 5 ≠ 1) hn
  have hvalk := padicValNat_eq_emultiplicity_of_ne_one (by decide : 5 ≠ 1) hk
  rw [← hval, ← hvalk, ← Nat.cast_add] at hv
  have hmm : m ≤ padicValNat 5 (b^4-a^4) + padicValNat 5 k := by exact_mod_cast hv
  have hv2 : padicValNat 5 (b^4-a^4) ≤ 2 := by
    by_contra! hbig
    apply h125
    exact (pow_dvd_pow 5 (by omega : 3 ≤ padicValNat 5 (b^4-a^4))).trans pow_padicValNat_dvd
  have hkval := Nat.le_of_dvd (Nat.pos_of_ne_zero hk) (pow_padicValNat_dvd (p := 5) (n := k))
  calc
    5^m ≤ 5^(2+padicValNat 5 k) := Nat.pow_le_pow_right (by decide) (by omega)
    _ = 25 * 5^padicValNat 5 k := by rw [pow_add]; rfl
    _ ≤ 25*k := Nat.mul_le_mul_left 25 hkval

/-- Conjecture 2 of Hagen von Eitzen. The integer digit zero denotes the word [0]. -/
theorem vonEitzen_conjecture_two (a b : Fin 10) (k : ℕ) (hk : 3 ≤ k)
    (hs : (decimalWord ((a : ℕ)^k)).IsSuffix (decimalWord ((b : ℕ)^k))) :
    a = b ∨ (a : ℕ) = 1 := by
  by_contra! hbad
  obtain ⟨hle, hc⟩ := suffix_arithmetic hs
  have hk0 : k ≠ 0 := by omega
  have hab : a < b := by
    by_contra! hle'
    have : (b : ℕ) < (a : ℕ) := lt_of_le_of_ne hle' (fun h => hbad.1 (Fin.ext h.symm))
    exact (Nat.not_lt_of_ge hle) (Nat.pow_lt_pow_left this hk0)
  let m := Nat.log 10 ((a : ℕ)^k) + 1
  have hten : 10 ∣ 10^m := (dvd_refl 10).pow (by dsimp [m]; omega)
  have divisors (p : ℕ) (hp : p.Prime) (hd : p ∣ 10) :
      p ∣ (a : ℕ) ↔ p ∣ (b : ℕ) := by
    have hh := hc.dvd_iff (hd.trans hten)
    exact ⟨fun h => hp.dvd_of_dvd_pow (hh.mp (h.pow hk0)),
           fun h => hp.dvd_of_dvd_pow (hh.mpr (h.pow hk0))⟩
  obtain ⟨ha,hfive,hunit,h125⟩ := digit_table a b hab hbad.2
    (divisors 2 (by decide) (by decide)) (divisors 5 (by decide) (by decide))
  by_cases hsmall : k < 20
  · exact small_exponents a b ⟨k,hsmall⟩ ha hab hk hc
  have hbound := lte_bound (a := (a : ℕ)) (b := (b : ℕ)) (m := m) hab hk0 hfive hunit h125 hc
  have hwidth : (a : ℕ)^k < 10^m := Nat.lt_pow_succ_log_self (by decide) _
  have hlarge := large_power_bound k (by omega)
  have hsq : 10^m ≤ (5^m)^2 := by
    rw [← pow_mul, Nat.mul_comm m 2, pow_mul]
    exact Nat.pow_le_pow_left (by decide : 10 ≤ 5^2) m
  have hlower := Nat.pow_le_pow_left ha k
  nlinarith [Nat.mul_le_mul hbound hbound]

#print axioms vonEitzen_conjecture_two
end DecimalDigitPowers

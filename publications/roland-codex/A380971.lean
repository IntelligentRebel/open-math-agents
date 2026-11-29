import Std

/-!
Two counterexamples to the `%F` identities of OEIS A380971. Definitions below
follow A380971 (the coefficients), A380944 (the sequence `b`), and A380179
(the finite rational sum). The signs in the second formula use integer
exponents, including when the printed exponent is negative.
-/
namespace A380971

/-- Sum the terms `f(0)` through `f(n-1)`. -/
def sumBelow {α : Type} [Add α] [Zero α] (n : Nat) (f : Nat → α) : α :=
  ((List.range n).map f).sum

/-- Pascal's recurrence, with zero when the lower argument is too large. -/
def choose : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, k + 1 => choose n k + choose n (k + 1)

def factorial : Nat → Nat
  | 0 => 1
  | n + 1 => (n + 1) * factorial n

/-- Number of ones in the binary expansion, A000120. -/
def wt (n : Nat) : Nat :=
  if _h : n = 0 then 0 else wt (n / 2) + n % 2
termination_by n
decreasing_by omega

/-- Coefficient of `x^j` in `R(n,x)`. The even step uses the binomial theorem.
The source's sum over `1 ≤ j ≤ wt(n/2)` and the subtracted leading monomial
imply that all higher coefficients vanish at this step. -/
def T (n j : Nat) : Nat :=
  if _h : n = 0 then 0 else
    if j = 0 then 0 else
      if n % 2 = 1 then T (n / 2) (j - 1) else
        let w := wt (n / 2)
        if j ≤ w then w * choose w (j - 1) + j * T (n / 2) j else 0
termination_by n
decreasing_by all_goals omega

/-- Two-index recurrence defining A380944. In the even branch the recurrence
for `b(2t+1,j)` is substituted to make descent in the first argument explicit. -/
def B (n j : Nat) : Int :=
  if _h : n = 0 then (if j = 0 then 1 else 0) else
    if j = 0 then 1 else
      let pair := B (n / 2) j + B (n / 2) (j - 1)
      if n % 2 = 1 then pair else ((wt (n / 2) : Int) - j + 1) * pair
termination_by n
decreasing_by all_goals omega

def b (n : Nat) : Int := B n (wt n)

/-- The defining formula of A380179, evaluated in the rational numbers. -/
def triangle (n k : Nat) : Rat :=
  -(choose (n + 1) k : Rat) + sumBelow (k + 1) fun i =>
    sumBelow (i + 2) fun j =>
      (i + 1 : Rat) ^ (n - i + j) * (-1 : Rat) ^ (k - i) /
        ((factorial j : Rat) * (factorial (k - i) : Rat))

def firstRHS (m k : Nat) : Int :=
  b (2 ^ m * (2 ^ wt k - 1)) + sumBelow (wt k) fun t =>
    let i := t + 1
    (i + 1 : Int) ^ m * (T k i : Int) * (-1 : Int) ^ (wt k - i)

def secondRHS (n k : Nat) : Rat :=
  sumBelow (2 ^ (n + 1)) fun i =>
    if wt i ≤ k + 1 then (T i (k + 1) : Rat) * (-1 : Rat) ^ ((wt i : Int) - k + 1)
    else 0

/-- First printed conjecture, with both variables quantified over nonnegative integers. -/
def firstConjecture : Prop := ∀ m k : Nat, b (2 ^ m * (2 * k + 1)) = firstRHS m k

/-- Second printed conjecture, for every `0 ≤ k < n`. -/
def secondConjecture : Prop := ∀ n k : Nat, k < n → triangle n k = secondRHS n k

theorem first_values : b 10 = 5 ∧ firstRHS 1 2 = 4 := by decide +kernel

theorem second_values : triangle 2 0 = 1 ∧ secondRHS 2 0 = 3 := by decide +kernel

theorem first_refuted : ¬ firstConjecture := by
  intro h
  have impossible : (5 : Int) = 4 := first_values.1.symm.trans ((h 1 2).trans first_values.2)
  exact (by decide : (5 : Int) ≠ 4) impossible

theorem second_refuted : ¬ secondConjecture := by
  intro h
  have impossible : (1 : Rat) = 3 :=
    second_values.1.symm.trans ((h 2 0 (by decide)).trans second_values.2)
  exact (by decide : (1 : Rat) ≠ 3) impossible

#print axioms first_refuted
#print axioms second_refuted
end A380971

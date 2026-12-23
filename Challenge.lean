module

public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Data.Finset.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# Pure Classical `p`-Adic Half-Integer Padé Elimination for Base-3 and Base-9 Squares

Six pure classical Mathlib theorems (ZERO `OAI`, ZERO `TauCeti`, ZERO `abc`
hypothesis, ZERO `megatheorem`, ZERO `MirrorDigits`).
-/

@[expose] public section

def pellPadeA (m : ℕ) (z : ℤ) : ℤ :=
  ∑ j ∈ Finset.range (m + 1), (Nat.choose (2 * m + 1) (2 * j) : ℤ) * (1 + z) ^ j

def pellPadeB (m : ℕ) (z : ℤ) : ℤ :=
  ∑ j ∈ Finset.range (m + 1), (Nat.choose (2 * m + 1) (2 * j + 1) : ℤ) * (1 + z) ^ j

namespace TernaryPadeA176189

theorem odd_prime_trinomial_sq_elim_of_pade_bounds
    {p a b z v0 : ℕ} {δ P0 Q0 : ℤ}
    (hp : p.Prime) (hp3 : 3 ≤ p) (hb : 1 ≤ b) (ha : b + 1 ≤ a)
    (hδ : δ = 1 ∨ δ = -1)
    (heq : (z : ℤ) ^ 2 = (p : ℤ) ^ a + δ * (p : ℤ) ^ b + 1)
    (hQ_dvd : (p : ℤ) ^ v0 ∣ Q0) (hQ_ndvd : ¬ (p : ℤ) ^ (v0 + 1) ∣ Q0)
    (hR_dvd : (p : ℤ) ^ (a + 2 * v0 + 1) ∣ P0 ^ 2 - (1 + δ * (p : ℤ) ^ b) * Q0 ^ 2)
    (hsum : P0.natAbs + z * Q0.natAbs < p ^ (a + v0)) : False := by
  sorry

theorem odd_prime_trinomial_sq_pade_bound
    {p a b z : ℕ} {δ : ℤ}
    (hp : p.Prime) (hp3 : 3 ≤ p) (hb : 12 ≤ b)
    (hδ : δ = 1 ∨ δ = -1)
    (heq : (z : ℤ) ^ 2 = (p : ℤ) ^ a + δ * (p : ℤ) ^ b + 1) :
    a < 29 * b := by
  sorry

theorem ternary_trinomial_sq_pade_bound
    {a b z : ℕ} {δ : ℤ} (hb : 12 ≤ b) (hδ : δ = 1 ∨ δ = -1)
    (heq : (z : ℤ) ^ 2 = (3 : ℤ) ^ a + δ * (3 : ℤ) ^ b + 1) :
    a < 29 * b := by
  sorry

theorem odd_prime_wt4_even_c_asymmetric_pade_bound
    {p a b C R : ℕ}
    (hp : p.Prime) (hp3 : 3 ≤ p) (ha : 12 ≤ a) (hab : a < b) (hbC : b < 2 * C)
    (heq : R ^ 2 = 1 + p ^ a + p ^ b + p ^ (2 * C)) :
    (13 * a - 51) * C < 153 * a ^ 2 + 1137 * a + 408 ∨
    (111 * a - 102) * C < 64 * a * b + 51 * a ^ 2 + 762 * a + 816 := by
  sorry

theorem base9_wt4_beats_four_thirds
    {A B C R : ℕ} (hA : 6 ≤ A) (hAB : A < B) (hBC : B < C)
    (heq : R ^ 2 = 1 + 9 ^ A + 9 ^ B + 9 ^ C) :
    4 * C < 5 * B + 232 * A ∧ (12 ≤ A → 5 * C < 6 * B + 290 * A) := by
  sorry

theorem pell_binomial_pade_identity (m : ℕ) (z : ℤ) :
    (pellPadeA m z) ^ 2 - (1 + z) * (pellPadeB m z) ^ 2 = -z ^ (2 * m + 1) := by
  sorry

end TernaryPadeA176189

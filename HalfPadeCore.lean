module

public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Data.Nat.Factorization.Basic

import Mathlib.Algebra.BigOperators.NatAntidiagonal
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Monoid.Unbundled.Pow
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.Ring.Parity
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Data.Nat.Choose.Central
import Mathlib.Data.Nat.Choose.Factorization
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Nat.Factorization.PrimePow
import Mathlib.Data.Nat.Log
import Mathlib.RingTheory.Int.Basic
import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Pure Classical Half-Integer Hypergeometric Padé Core

Self-contained pure-Mathlib `v4.35.0-rc2` port of the off-diagonal `[n₁ / n₂]`
hypergeometric Padé approximants from `google-deepmind/formal-papers`
(`PaperLib.NumberTheory.UnitEquation.EvertsePade` and
`PaperLib.NumberTheory.Diophantine.HalfIntegerPade`, Apache-2.0; upstream math
by Xuda Ye, arXiv:2610.10660, CC BY 4.0, following Beukers 1981 and Szalay 2002),
extended with odd-prime homogenized approximants `(padePStar, padeQStar)` for
`(1 + t)^{1/2}`, uniform `[3m / m]` archimedean bounds for `|t| ≥ 256`, and
odd-prime binomial `p`-valuation control via `Nat.pow_factorization_choose_le`.
-/

@[expose] public section

namespace HalfPadeCore

open Finset



/-- Rational binomial coefficient `α (α - 1) ⋯ (α - n + 1) / n!`. -/
def ratChoose (α : ℚ) : ℕ → ℚ
  | 0 => 1
  | n + 1 => ratChoose α n * (α - n) / (n + 1)

@[simp] lemma ratChoose_zero (α : ℚ) : ratChoose α 0 = 1 := rfl

/-- Successor recurrence `ratChoose α (n + 1) = ratChoose α n * (α - n) / (n + 1)`. -/
lemma ratChoose_succ (α : ℚ) (n : ℕ) :
    ratChoose α (n + 1) = ratChoose α n * (α - n) / (n + 1) := rfl

private noncomputable def polyChoose : ℕ → Polynomial ℚ
  | 0 => 1
  | n + 1 => Polynomial.C ((n + 1 : ℚ)⁻¹) * (polyChoose n * (Polynomial.X - Polynomial.C (n : ℚ)))

private lemma polyChoose_eval (α : ℚ) : ∀ n : ℕ, (polyChoose n).eval α = ratChoose α n
  | 0 => by simp [polyChoose]
  | n + 1 => by
      simp only [polyChoose, ratChoose_succ, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_sub, Polynomial.eval_X,
        polyChoose_eval α n]; ring

private lemma natDegree_polyChoose_le : ∀ n : ℕ, (polyChoose n).natDegree ≤ n
  | 0 => by simp [polyChoose]
  | n + 1 => (Polynomial.natDegree_C_mul_le _ _).trans <| Polynomial.natDegree_mul_le.trans <|
      Nat.add_le_add (natDegree_polyChoose_le n) ((Polynomial.natDegree_sub_le _ _).trans (by simp))

/-- On natural numbers, `ratChoose` agrees with `Nat.choose`. -/
lemma ratChoose_natCast (m : ℕ) : ∀ n : ℕ, ratChoose (m : ℚ) n = (Nat.choose m n : ℚ)
  | 0 => by simp
  | n + 1 => by
      rw [ratChoose_succ, ratChoose_natCast m n, div_eq_iff (by positivity : (n + 1 : ℚ) ≠ 0)]
      by_cases hmn : m < n
      · simp [Nat.choose_eq_zero_of_lt (Nat.lt_succ_of_lt hmn), Nat.choose_eq_zero_of_lt hmn]
      · push Not at hmn
        have hq : (Nat.choose m (n + 1) * (n + 1) : ℚ) = (Nat.choose m n * (m - n) : ℚ) := by
          exact_mod_cast (by linarith [Nat.choose_succ_right_eq m n] :
            Nat.choose m (n + 1) * (n + 1) = Nat.choose m n * (m - n))
        simpa [Nat.cast_mul, Nat.cast_sub hmn, eq_comm] using hq

/-- Chu–Vandermonde identity for rational binomial coefficients. -/
theorem ratChoose_add (α β : ℚ) : ∀ n : ℕ,
    ∑ k ∈ range (n + 1), ratChoose α k * ratChoose β (n - k) = ratChoose (α + β) n
  | 0 => by simp
  | n + 1 => by
      have hne : (n + 1 : ℚ) ≠ 0 := by positivity
      apply mul_right_cancel₀ hne
      rw [ratChoose_succ, div_mul_cancel₀ _ hne, ← ratChoose_add α β n, Finset.sum_mul]
      have hsplit :
          ∑ k ∈ range (n + 2), ratChoose α k * ratChoose β (n + 1 - k) * (n + 1 : ℚ) =
            ∑ k ∈ range (n + 2), ratChoose α k * ratChoose β (n + 1 - k) * (k : ℚ) +
            ∑ k ∈ range (n + 2),
              ratChoose α k * ratChoose β (n + 1 - k) * ((n + 1 - k : ℕ) : ℚ) := by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun k hk ↦ by
          rw [Nat.cast_sub (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))]; push_cast; ring
      have h1 :
          ∑ k ∈ range (n + 2), ratChoose α k * ratChoose β (n + 1 - k) * (k : ℚ) =
            ∑ k ∈ range (n + 1), ratChoose α k * ratChoose β (n - k) * (α - k) := by
        rw [Finset.sum_range_succ']; simp only [Nat.cast_zero, mul_zero, add_zero]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [ratChoose_succ, Nat.succ_sub_succ_eq_sub]
        have hk1 : (k + 1 : ℚ) ≠ 0 := by positivity
        push_cast; field_simp [hk1]
      have h2 :
          ∑ k ∈ range (n + 2),
              ratChoose α k * ratChoose β (n + 1 - k) * ((n + 1 - k : ℕ) : ℚ) =
            ∑ k ∈ range (n + 1), ratChoose α k * ratChoose β (n - k) * (β - (n - k : ℕ)) := by
        rw [Finset.sum_range_succ]; simp only [Nat.sub_self, Nat.cast_zero, mul_zero, add_zero]
        refine Finset.sum_congr rfl fun k hk ↦ ?_
        have hk' : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
        rw [show n + 1 - k = (n - k) + 1 by omega, ratChoose_succ,
          show (((n - k) + 1 : ℕ) : ℚ) = ((n - k : ℕ) : ℚ) + 1 by push_cast; ring]
        have hne' : ((n - k : ℕ) + 1 : ℚ) ≠ 0 := by positivity
        field_simp [hne']
      rw [hsplit, h1, h2, ← Finset.sum_add_distrib, Finset.sum_mul]
      exact Finset.sum_congr rfl fun k hk ↦ by
        rw [Nat.cast_sub (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))]; ring

private lemma finset_sum_coeff {R ι : Type*} [Semiring R] (s : Finset ι) (f : ι → Polynomial R)
    (n : ℕ) : (∑ i ∈ s, f i).coeff n = ∑ i ∈ s, (f i).coeff n :=
  map_sum (Polynomial.lcoeff R n) f s

private lemma eval_finset_sum {R ι : Type*} [CommSemiring R] (s : Finset ι) (f : ι → Polynomial R)
    (x : R) : (∑ i ∈ s, f i).eval x = ∑ i ∈ s, (f i).eval x :=
  map_sum (Polynomial.evalRingHom x) f s

/-! ### Part 1: Scaled Half-Integer Pochhammer Numbers and Parity -/

/-- Scaled half-integer falling factorial computing `4^k * C(z / 2, k)` for odd integers `z`. -/
def halfPoch (z : ℤ) : ℕ → ℤ
  | 0 => 1
  | k + 1 => (halfPoch z k * 2 * (z - 2 * k)) / (k + 1)

/-- Base evaluation `halfPoch z 0 = 1`. -/
@[simp] lemma halfPoch_zero (z : ℤ) : halfPoch z 0 = 1 := by rfl

/-- Recursive step for `halfPoch z (k + 1)`. -/
@[simp] lemma halfPoch_succ (z : ℤ) (k : ℕ) :
    halfPoch z (k + 1) = (halfPoch z k * 2 * (z - 2 * k)) / (k + 1) := by rfl

private lemma four_pow_ratChoose_neg_half :
    ∀ j : ℕ, (-4 : ℚ) ^ j * ratChoose (-1 / 2 : ℚ) j = (Nat.choose (2 * j) j : ℚ)
  | 0 => by simp
  | j + 1 => by
      have hj1 : (j + 1 : ℚ) ≠ 0 := by positivity
      have hch : Nat.choose (2 * (j + 1)) (j + 1) * (j + 1) =
          2 * (2 * j + 1) * Nat.choose (2 * j) j := by
        have h1 := Nat.add_one_mul_choose_eq (2 * j + 1) j
        have h2 := Nat.add_one_mul_choose_eq (2 * j) j
        have hsym : (2 * j + 1).choose (j + 1) = (2 * j + 1).choose j := by
          rw [← Nat.choose_symm (by omega : j + 1 ≤ 2 * j + 1),
            show 2 * j + 1 - (j + 1) = j by omega]
        rw [show 2 * (j + 1) = (2 * j + 1) + 1 by omega, ← h1]; nlinarith [hsym, h2]
      have hchQ : (Nat.choose (2 * (j + 1)) (j + 1) : ℚ) * (j + 1 : ℚ) =
          2 * (2 * (j : ℚ) + 1) * (Nat.choose (2 * j) j : ℚ) := by exact_mod_cast hch
      rw [pow_succ, ratChoose_succ]
      calc (-4 : ℚ) ^ j * (-4 : ℚ) * (ratChoose (-1 / 2 : ℚ) j * (-1 / 2 - (j : ℚ)) / (j + 1 : ℚ))
          = ((Nat.choose (2 * j) j : ℚ) * (2 * (2 * (j : ℚ) + 1))) / (j + 1 : ℚ) := by
            rw [show (-4 : ℚ) ^ j * (-4 : ℚ) *
                (ratChoose (-1 / 2 : ℚ) j * (-1 / 2 - (j : ℚ)) / (j + 1 : ℚ)) =
              ((-4 : ℚ) ^ j * ratChoose (-1 / 2 : ℚ) j) *
                (2 * (2 * (j : ℚ) + 1) / (j + 1 : ℚ)) by field_simp [hj1]; ring,
              four_pow_ratChoose_neg_half j]; ring
        _ = (Nat.choose (2 * (j + 1)) (j + 1) : ℚ) := by rw [div_eq_iff hj1]; linarith

private lemma exists_int_four_pow_ratChoose_nat_add_half (a k : ℕ) :
    ∃ m : ℤ, (m : ℚ) = (4 : ℚ) ^ k * ratChoose ((a : ℚ) + 1 / 2) k ∧ (1 ≤ k → (2 : ℤ) ∣ m) := by
  let m : ℤ := ∑ j ∈ range (k + 1), (4 : ℤ) ^ j * (Nat.choose (a + 1) j : ℤ) *
    (-1 : ℤ) ^ (k - j) * (Nat.choose (2 * (k - j)) (k - j) : ℤ)
  have hsum : (4 : ℚ) ^ k * ratChoose ((a : ℚ) + 1 / 2) k = (m : ℚ) := by
    rw [show (a : ℚ) + 1 / 2 = ((a + 1 : ℕ) : ℚ) + (-1 / 2 : ℚ) by push_cast; ring,
      ← ratChoose_add, Finset.mul_sum]
    simp only [m, Int.cast_sum, Int.cast_mul, Int.cast_pow, Int.cast_ofNat, Int.cast_neg,
      Int.cast_one, Int.cast_natCast]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hjk : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have hpow : (4 : ℚ) ^ k = (4 : ℚ) ^ j * ((-1 : ℚ) ^ (k - j) * (-4 : ℚ) ^ (k - j)) := by
      rw [← mul_pow, show (-1 : ℚ) * (-4 : ℚ) = 4 by norm_num, ← pow_add, Nat.add_sub_cancel' hjk]
    rw [ratChoose_natCast, hpow,
      show (4 : ℚ) ^ j * ((-1 : ℚ) ^ (k - j) * (-4 : ℚ) ^ (k - j)) *
          ((Nat.choose (a + 1) j : ℚ) * ratChoose (-1 / 2 : ℚ) (k - j)) =
        (4 : ℚ) ^ j * (Nat.choose (a + 1) j : ℚ) * (-1 : ℚ) ^ (k - j) *
          ((-4 : ℚ) ^ (k - j) * ratChoose (-1 / 2 : ℚ) (k - j)) by ring,
      four_pow_ratChoose_neg_half]
  refine ⟨m, hsum.symm, fun hk ↦ Finset.dvd_sum fun j _ ↦ ?_⟩
  rcases j with _ | j
  · simp only [Nat.sub_zero, pow_zero, one_mul, Nat.choose_zero_right, Nat.cast_one, mul_one]
    have h1 := Nat.choose_succ_succ (2 * k - 1) (k - 1)
    have hsym : (2 * k - 1).choose (k - 1) = (2 * k - 1).choose k := by
      rw [← Nat.choose_symm (by omega : k ≤ 2 * k - 1), show 2 * k - 1 - k = k - 1 by omega]
    rw [show (2 * k - 1).succ = 2 * k by omega, show (k - 1).succ = k by omega, ← hsym] at h1
    rcases (⟨(2 * k - 1).choose (k - 1), by omega⟩ : 2 ∣ Nat.choose (2 * k) k) with ⟨c, hc⟩
    exact ⟨(-1 : ℤ) ^ k * (c : ℤ), by rw [hc]; push_cast; ring⟩
  · have h4 := dvd_trans (by decide : (2 : ℤ) ∣ 4) (dvd_pow_self 4 (by omega : j + 1 ≠ 0))
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left h4 _) _) _

private lemma halfPoch_eq_ratChoose (a : ℕ) :
    ∀ k : ℕ, (halfPoch (2 * (a : ℤ) + 1) k : ℚ) = (4 : ℚ) ^ k * ratChoose ((a : ℚ) + 1 / 2) k
  | 0 => by simp
  | k + 1 => by
      obtain ⟨m, hm, _⟩ := exists_int_four_pow_ratChoose_nat_add_half a (k + 1)
      have hk1 : (k + 1 : ℚ) ≠ 0 := by positivity
      have hrecQ : (m : ℚ) * ((k : ℚ) + 1) =
          (halfPoch (2 * (a : ℤ) + 1) k : ℚ) * 2 * (2 * (a : ℚ) + 1 - 2 * (k : ℚ)) := by
        rw [hm, pow_succ, ratChoose_succ, halfPoch_eq_ratChoose a k]; field_simp [hk1]; ring
      have hrecZ : m * ((k : ℤ) + 1) =
          halfPoch (2 * (a : ℤ) + 1) k * 2 * (2 * (a : ℤ) + 1 - 2 * (k : ℤ)) := by
        exact_mod_cast hrecQ
      rw [halfPoch_succ, ← hrecZ, Int.mul_ediv_cancel m (by omega), hm]

private lemma two_dvd_halfPoch {a k : ℕ} (hk : 1 ≤ k) :
    (2 : ℤ) ∣ halfPoch (2 * (a : ℤ) + 1) k := by
  obtain ⟨m, hm, hd⟩ := exists_int_four_pow_ratChoose_nat_add_half a k
  exact (by exact_mod_cast (halfPoch_eq_ratChoose a k).trans hm.symm :
    halfPoch (2 * (a : ℤ) + 1) k = m) ▸ hd hk

/-! ### Part 2: Off-Diagonal Padé Polynomials and Order-`(n₁ + n₂ + 1)` Remainder -/

/-- Degree-`k` integer coefficient of the `[n₁ / n₂]` Padé numerator `padeP n₁ n₂`. -/
def padePCoeff (n1 n2 k : ℕ) : ℤ :=
  (-1) ^ k * halfPoch (2 * (n2 : ℤ) + 1) k * (Nat.choose (n1 + n2 - k) (n1 - k) : ℤ)

/-- Unfolding equation for `padePCoeff`. -/
lemma padePCoeff_def (n1 n2 k : ℕ) : padePCoeff n1 n2 k =
    (-1) ^ k * halfPoch (2 * (n2 : ℤ) + 1) k * (Nat.choose (n1 + n2 - k) (n1 - k) : ℤ) := by rfl

/-- Degree-`k` integer coefficient of the `[n₁ / n₂]` Padé denominator `padeQ n₁ n₂`. -/
def padeQCoeff (n1 n2 k : ℕ) : ℤ :=
  (-1) ^ k * halfPoch (2 * (n1 : ℤ) - 1) k * (Nat.choose (n1 + n2 - k) (n2 - k) : ℤ)

/-- Unfolding equation for `padeQCoeff`. -/
lemma padeQCoeff_def (n1 n2 k : ℕ) : padeQCoeff n1 n2 k =
    (-1) ^ k * halfPoch (2 * (n1 : ℤ) - 1) k * (Nat.choose (n1 + n2 - k) (n2 - k) : ℤ) := by rfl

/-- Numerator polynomial `P_{n₁, n₂}(X) ∈ ℤ[X]` of the `[n₁ / n₂]` Padé approximant. -/
noncomputable def padeP (n1 n2 : ℕ) : Polynomial ℤ :=
  ∑ k ∈ range (n1 + 1), Polynomial.C (padePCoeff n1 n2 k) * Polynomial.X ^ k

/-- Unfolding equation for `padeP`. -/
lemma padeP_def (n1 n2 : ℕ) : padeP n1 n2 =
    ∑ k ∈ range (n1 + 1), Polynomial.C (padePCoeff n1 n2 k) * Polynomial.X ^ k := by rfl

/-- Denominator polynomial `Q_{n₁, n₂}(X) ∈ ℤ[X]` of the `[n₁ / n₂]` Padé approximant. -/
noncomputable def padeQ (n1 n2 : ℕ) : Polynomial ℤ :=
  ∑ k ∈ range (n2 + 1), Polynomial.C (padeQCoeff n1 n2 k) * Polynomial.X ^ k

/-- Unfolding equation for `padeQ`. -/
lemma padeQ_def (n1 n2 : ℕ) : padeQ n1 n2 =
    ∑ k ∈ range (n2 + 1), Polynomial.C (padeQCoeff n1 n2 k) * Polynomial.X ^ k := by rfl

/-- Whenever `1 ≤ n₁` and `2^k ∣ y`, `Q_{n₁, n₂}(y) ≡ C(n₁ + n₂, n₂) (mod 2^{k + 1})`. -/
theorem two_pow_sub_one_dvd_padeQ_sub_choose {n1 n2 k : ℕ} (hn1 : 1 ≤ n1) {y : ℤ}
    (hy : (2 : ℤ) ^ k ∣ y) :
    (2 : ℤ) ^ (k + 1) ∣ (padeQ n1 n2).eval y - (Nat.choose (n1 + n2) n2 : ℤ) := by
  rw [padeQ, eval_finset_sum]
  simp_rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
  rw [Finset.sum_range_succ', show padeQCoeff n1 n2 0 * y ^ 0 = (Nat.choose (n1 + n2) n2 : ℤ) by
    simp [padeQCoeff], add_sub_cancel_right]
  refine Finset.dvd_sum fun j _ ↦ ?_
  have hp_dvd : (2 : ℤ) ∣ halfPoch (2 * (n1 : ℤ) - 1) (j + 1) := by
    rw [show 2 * (n1 : ℤ) - 1 = 2 * ((n1 - 1 : ℕ) : ℤ) + 1 by omega]
    exact two_dvd_halfPoch (by omega)
  rcases (show (2 : ℤ) ^ (k + 1) ∣ y ^ (j + 1) * halfPoch (2 * (n1 : ℤ) - 1) (j + 1) by
    rw [pow_succ]; exact mul_dvd_mul (dvd_trans hy (dvd_pow_self y (Nat.succ_ne_zero j))) hp_dvd)
    with ⟨c, hc⟩
  refine ⟨(-1 : ℤ) ^ (j + 1) * (Nat.choose (n1 + n2 - (j + 1)) (n2 - (j + 1)) : ℤ) * c, ?_⟩
  rw [padeQCoeff]
  linear_combination (-1 : ℤ) ^ (j + 1) * (Nat.choose (n1 + n2 - (j + 1)) (n2 - (j + 1)) : ℤ) * hc

private lemma coeff_one_add_X_pow {R : Type*} [CommSemiring R] (r m : ℕ) :
    ((1 + Polynomial.X : Polynomial R) ^ m).coeff r = (Nat.choose m r : R) := by
  rw [add_comm, add_pow, finset_sum_coeff]
  simp_rw [one_pow, mul_one, ← Polynomial.C_eq_natCast, mul_comm (Polynomial.X ^ _),
    Polynomial.coeff_C_mul_X_pow]
  rw [Finset.sum_ite_eq (range (m + 1)) r]; by_cases hrm : r ≤ m
  · simp [Finset.mem_range.mpr (Nat.lt_succ_of_le hrm)]
  · simp [show r ∉ range (m + 1) from fun hc ↦ hrm (Nat.lt_succ_iff.mp (Finset.mem_range.mp hc)),
      Nat.choose_eq_zero_of_lt (by omega : m < r)]

private lemma sum_range_eq_min {M : Type*} [AddCommMonoid M] {a b : ℕ} (f : ℕ → M)
    (h : ∀ k, min a b < k → k ≤ a → f k = 0) :
    ∑ k ∈ range (a + 1), f k = ∑ k ∈ range (min a b + 1), f k :=
  (Finset.sum_subset_zero_on_sdiff
    (fun _ hx ↦ Finset.mem_range.mpr (by have := Finset.mem_range.mp hx; omega))
    (fun k hk ↦ h k (by have := Finset.mem_sdiff.mp hk; simp only [mem_range] at this; omega)
      (by have := Finset.mem_range.mp (Finset.mem_sdiff.mp hk).1; omega))
    (fun _ _ ↦ rfl)).symm

private lemma sum_range_eq_of_zero {M : Type*} [AddCommMonoid M] {a b : ℕ} (f : ℕ → M)
    (ha : ∀ k, b < k → k ≤ a → f k = 0) (hb : ∀ k, a < k → k ≤ b → f k = 0) :
    ∑ k ∈ range (a + 1), f k = ∑ k ∈ range (b + 1), f k := by
  rw [sum_range_eq_min (a := a) (b := b) f fun k h1 h2 ↦ ha k (by omega) h2,
    sum_range_eq_min (a := b) (b := a) f fun k h1 h2 ↦ hb k (by omega) h2, min_comm]

private lemma pade_two_way_poly_offdiag (n1 n2 a b : ℕ) (hab : a + b = n1 + n2) :
    (1 + Polynomial.X) ^ a * ∑ k ∈ range (n2 + 1),
        Polynomial.C ((Nat.choose b k : ℚ) * (Nat.choose (n1 + n2 - k) (n2 - k) : ℚ)) *
          Polynomial.X ^ k =
    (1 + Polynomial.X) ^ n2 * ∑ m ∈ range (n1 + 1),
        Polynomial.C ((Nat.choose a m : ℚ) * (Nat.choose (n1 + n2 - m) (n1 - m) : ℚ)) *
          Polynomial.X ^ m := by
  let Z : Polynomial (Polynomial ℚ) := Polynomial.C Polynomial.X
  let F : Polynomial (Polynomial ℚ) :=
    (1 + Polynomial.X) ^ a * (1 + Z) ^ a * (1 + Polynomial.X + Z) ^ b
  have hway1 : F.coeff n1 = (1 + Polynomial.X) ^ a * ∑ k ∈ range (n2 + 1),
      Polynomial.C ((Nat.choose b k : ℚ) * (Nat.choose (n1 + n2 - k) (n2 - k) : ℚ)) *
        Polynomial.X ^ k := by
    have hF1 : F = (1 + Z) ^ a * ∑ k ∈ range (b + 1),
        Polynomial.C (Polynomial.C (Nat.choose b k : ℚ) * Polynomial.X ^ k) *
          (1 + Polynomial.X) ^ (n1 + n2 - k) := by
      have h1 : (1 + Polynomial.X + Z) ^ b = ∑ k ∈ range (b + 1), Z ^ k *
          (1 + Polynomial.X) ^ (b - k) * (Nat.choose b k : Polynomial (Polynomial ℚ)) := by
        simpa [add_comm] using add_pow Z (1 + Polynomial.X) b
      rw [show F = (1 + Z) ^ a * ((1 + Polynomial.X) ^ a * (1 + Polynomial.X + Z) ^ b) by
        simp only [F]; ring, h1, Finset.mul_sum]
      congr 1; refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hkb : k ≤ b := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      rw [show Z ^ k = Polynomial.C (Polynomial.X ^ k) by simp [Z],
        show (Nat.choose b k : Polynomial (Polynomial ℚ)) =
          Polynomial.C (Polynomial.C (Nat.choose b k : ℚ)) by simp,
        ← show a + (b - k) = n1 + n2 - k by omega, pow_add, Polynomial.C_mul]; ring
    rw [hF1, show (1 + Z) ^ a = Polynomial.C ((1 + Polynomial.X) ^ a) by simp [Z],
      Polynomial.coeff_C_mul, finset_sum_coeff]
    congr 1; simp_rw [Polynomial.coeff_C_mul, coeff_one_add_X_pow]
    have hteq (k : ℕ) : Polynomial.C (Nat.choose b k : ℚ) * Polynomial.X ^ k *
        (Nat.choose (n1 + n2 - k) n1 : Polynomial ℚ) =
        Polynomial.C ((Nat.choose b k : ℚ) * (Nat.choose (n1 + n2 - k) n1 : ℚ)) *
          Polynomial.X ^ k := by rw [← Polynomial.C_eq_natCast, Polynomial.C_mul]; ring
    simp_rw [hteq]
    rw [sum_range_eq_of_zero (a := b) (b := n2) _
      (fun k hk _ ↦ by simp [Nat.choose_eq_zero_of_lt (by omega : n1 + n2 - k < n1)])
      (fun k hk _ ↦ by simp [Nat.choose_eq_zero_of_lt (by omega : b < k)])]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hk' : k ≤ n2 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    rw [← Nat.choose_symm (by omega : n1 ≤ n1 + n2 - k), show n1 + n2 - k - n1 = n2 - k by omega]
  have hway2 : F.coeff n1 = (1 + Polynomial.X) ^ n2 * ∑ m ∈ range (n1 + 1),
      Polynomial.C ((Nat.choose a m : ℚ) * (Nat.choose (n1 + n2 - m) (n1 - m) : ℚ)) *
        Polynomial.X ^ m := by
    have hF2 : F = ∑ m ∈ range (a + 1),
        Polynomial.C (Polynomial.C (Nat.choose a m : ℚ) * Polynomial.X ^ m) *
          (Polynomial.X ^ m * (Polynomial.X + (1 + Z)) ^ (n1 + n2 - m)) := by
      rw [show F = (Polynomial.X * Z + (1 + Polynomial.X + Z)) ^ a * (1 + Polynomial.X + Z) ^ b by
        simp only [F]; rw [← mul_pow]; congr 2; ring, add_pow, Finset.sum_mul]
      refine Finset.sum_congr rfl fun m hm ↦ ?_
      have hma : m ≤ a := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
      rw [show (Polynomial.X * Z) ^ m = Polynomial.C (Polynomial.X ^ m) * Polynomial.X ^ m by
          rw [mul_pow]; simp [Z, mul_comm],
        show (Nat.choose a m : Polynomial (Polynomial ℚ)) =
          Polynomial.C (Polynomial.C (Nat.choose a m : ℚ)) by simp,
        show 1 + Polynomial.X + Z = Polynomial.X + (1 + Z) by ring,
        ← show a - m + b = n1 + n2 - m by omega, pow_add, Polynomial.C_mul]; ring
    have hshift (m : ℕ) (hm : m ≤ n1) :
        ((Polynomial.X : Polynomial (Polynomial ℚ)) ^ m *
          (Polynomial.X + (1 + Z)) ^ (n1 + n2 - m)).coeff n1 =
          Polynomial.C (Nat.choose (n1 + n2 - m) (n1 - m) : ℚ) * (1 + Polynomial.X) ^ n2 := by
      rw [Polynomial.coeff_X_pow_mul']; simp only [hm, ↓reduceIte]; rw [add_pow, finset_sum_coeff]
      have hterm (k : ℕ) : ((Polynomial.X : Polynomial (Polynomial ℚ)) ^ k *
          (1 + Z) ^ (n1 + n2 - m - k) *
          (Nat.choose (n1 + n2 - m) k : Polynomial (Polynomial ℚ))).coeff (n1 - m) =
            if n1 - m = k then (1 + Polynomial.X) ^ (n1 + n2 - m - k) *
              Polynomial.C (Nat.choose (n1 + n2 - m) k : ℚ) else 0 := by
        rw [show (1 + Z) ^ (n1 + n2 - m - k) =
            Polynomial.C ((1 + Polynomial.X) ^ (n1 + n2 - m - k)) by simp [Z],
          show (Nat.choose (n1 + n2 - m) k : Polynomial (Polynomial ℚ)) =
            Polynomial.C (Polynomial.C (Nat.choose (n1 + n2 - m) k : ℚ)) by simp,
          mul_assoc, ← Polynomial.C_mul, mul_comm, Polynomial.coeff_C_mul_X_pow]
      simp_rw [hterm]; rw [Finset.sum_ite_eq (range (n1 + n2 - m + 1)) (n1 - m)]
      simp only [Finset.mem_range.mpr (by omega : n1 - m < n1 + n2 - m + 1), ↓reduceIte,
        show n1 + n2 - m - (n1 - m) = n2 by omega]; ring
    rw [hF2, finset_sum_coeff]; simp_rw [Polynomial.coeff_C_mul]; rw [Finset.mul_sum,
      sum_range_eq_min (a := a) (b := n1) _ fun m hm _ ↦ by
        rw [Polynomial.coeff_X_pow_mul']; simp [show ¬ m ≤ n1 by omega],
      sum_range_eq_min (a := n1) (b := a) _ fun m hm _ ↦ by
        simp [Nat.choose_eq_zero_of_lt (by omega : a < m)], min_comm n1 a]
    exact Finset.sum_congr rfl fun m hm ↦ by
      rw [hshift m (by have := Finset.mem_range.mp hm; omega), Polynomial.C_mul]; ring
  exact hway1.symm.trans hway2

private noncomputable def binomSeries (α : ℚ) : PowerSeries ℚ :=
  PowerSeries.mk fun n ↦ ratChoose α n

private lemma binomSeries_mul (α β : ℚ) :
    binomSeries α * binomSeries β = binomSeries (α + β) := by
  ext n; rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun i j ↦ PowerSeries.coeff i (binomSeries α) * PowerSeries.coeff j (binomSeries β))]
  simpa [binomSeries] using ratChoose_add α β n

private lemma pade_binom_identity_offdiag_nat (n1 n2 n a : ℕ) (ha : a ≤ n1 + n2) :
    ∑ k ∈ range (n2 + 1), (if k ≤ n then
        ratChoose ((a : ℚ) - (n2 : ℚ)) (n - k) * ratChoose ((n1 + n2 - a : ℕ) : ℚ) k *
          (Nat.choose (n1 + n2 - k) (n2 - k) : ℚ) else 0) =
    if n ≤ n1 then ratChoose (a : ℚ) n * (Nat.choose (n1 + n2 - n) (n1 - n) : ℚ) else 0 := by
  set b : ℕ := n1 + n2 - a
  let P (c len : ℕ) (flag : Bool) : Polynomial ℚ := ∑ j ∈ range (len + 1),
    Polynomial.C ((Nat.choose c j : ℚ) * (if flag then (Nat.choose (n1 + n2 - j) (n1 - j) : ℚ)
      else (Nat.choose (n1 + n2 - j) (n2 - j) : ℚ))) * Polynomial.X ^ j
  have hpow (m : ℕ) : (((1 + Polynomial.X : Polynomial ℚ) ^ m : Polynomial ℚ) : PowerSeries ℚ) =
      binomSeries (m : ℚ) := by
    ext k; rw [Polynomial.coeff_coe, coeff_one_add_X_pow, binomSeries, PowerSeries.coeff_mk,
      ratChoose_natCast]
  have heq_ps : binomSeries ((a : ℚ) - n2) * (P b n2 false : PowerSeries ℚ) =
      (P a n1 true : PowerSeries ℚ) := by
    have hlift := congrArg (fun p : Polynomial ℚ ↦ binomSeries (-(n2 : ℚ)) * (p : PowerSeries ℚ))
      (pade_two_way_poly_offdiag n1 n2 a b (Nat.add_sub_cancel' ha))
    simp only [Polynomial.coe_mul, ← mul_assoc] at hlift
    rw [hpow a, hpow n2, binomSeries_mul, binomSeries_mul,
      show -(n2 : ℚ) + (a : ℚ) = (a : ℚ) - (n2 : ℚ) by ring,
      show -(n2 : ℚ) + (n2 : ℚ) = 0 by ring,
      show binomSeries 0 = 1 by simpa using (hpow 0).symm, one_mul] at hlift
    simpa [P] using hlift
  have hsc (c len : ℕ) (flag : Bool) (m : ℕ) :
      PowerSeries.coeff m (P c len flag : PowerSeries ℚ) = if m ≤ len then
        ratChoose (c : ℚ) m * (if flag then (Nat.choose (n1 + n2 - m) (n1 - m) : ℚ)
          else (Nat.choose (n1 + n2 - m) (n2 - m) : ℚ)) else 0 := by
    rw [Polynomial.coeff_coe, finset_sum_coeff]; simp_rw [Polynomial.coeff_C_mul_X_pow]
    rw [Finset.sum_ite_eq (range (len + 1)) m]
    by_cases hm : m ≤ len
    · simp [Finset.mem_range.mpr (Nat.lt_succ_of_le hm), hm, ratChoose_natCast]
    · simp [hm, show m ∉ range (len + 1) from
        fun hc ↦ hm (Nat.lt_succ_iff.mp (Finset.mem_range.mp hc))]
  have hcoeff := congrArg (PowerSeries.coeff n) heq_ps
  rw [PowerSeries.coeff_mul, hsc a n1 true n, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun i j ↦ PowerSeries.coeff i (binomSeries ((a : ℚ) - (n2 : ℚ))) *
      PowerSeries.coeff j (P b n2 false : PowerSeries ℚ)), ← Finset.sum_range_reflect] at hcoeff
  simp only [↓reduceIte] at hcoeff; rw [← hcoeff]
  have hrefl : ∑ j ∈ range (n + 1),
      PowerSeries.coeff (n + 1 - 1 - j) (binomSeries ((a : ℚ) - (n2 : ℚ))) *
        PowerSeries.coeff (n - (n + 1 - 1 - j)) (P b n2 false : PowerSeries ℚ) =
      ∑ k ∈ range (n + 1), ratChoose ((a : ℚ) - (n2 : ℚ)) (n - k) *
        (if k ≤ n2 then ratChoose (b : ℚ) k * (Nat.choose (n1 + n2 - k) (n2 - k) : ℚ) else 0) :=
    Finset.sum_congr rfl fun j hj ↦ by
      have hjn : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      rw [show n + 1 - 1 - j = n - j by omega, Nat.sub_sub_self hjn, binomSeries,
        PowerSeries.coeff_mk, hsc b n2 false j]; simp
  rw [hrefl, sum_range_eq_min (a := n2) (b := n) _ fun k hk _ ↦ by simp [show ¬ k ≤ n by omega],
    sum_range_eq_min (a := n) (b := n2) _ fun k hk _ ↦ by simp [show ¬ k ≤ n2 by omega],
    min_comm n n2]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hk2 : k ≤ n2 := by have := Finset.mem_range.mp hk; omega
  have hkn : k ≤ n := by have := Finset.mem_range.mp hk; omega
  simp only [hk2, hkn, ↓reduceIte]; ring

private lemma pade_binom_identity_offdiag (α : ℚ) (n1 n2 n : ℕ) (hn : n ≤ n1 + n2) :
    ∑ k ∈ range (n2 + 1), (if k ≤ n then
        ratChoose (α - (n2 : ℚ)) (n - k) * ratChoose (((n1 + n2 : ℕ) : ℚ) - α) k *
          (Nat.choose (n1 + n2 - k) (n2 - k) : ℚ) else 0) =
    if n ≤ n1 then ratChoose α n * (Nat.choose (n1 + n2 - n) (n1 - n) : ℚ) else 0 := by
  let lhsP : Polynomial ℚ := ∑ k ∈ range (n2 + 1), if k ≤ n then
    (polyChoose (n - k)).comp (Polynomial.X - Polynomial.C (n2 : ℚ)) *
    (polyChoose k).comp (Polynomial.C ((n1 + n2 : ℕ) : ℚ) - Polynomial.X) *
    Polynomial.C (Nat.choose (n1 + n2 - k) (n2 - k) : ℚ) else 0
  let rhsP : Polynomial ℚ :=
    if n ≤ n1 then polyChoose n * Polynomial.C (Nat.choose (n1 + n2 - n) (n1 - n) : ℚ) else 0
  let D : Polynomial ℚ := lhsP - rhsP
  have heval (x : ℚ) : D.eval x =
      (∑ k ∈ range (n2 + 1), (if k ≤ n then ratChoose (x - (n2 : ℚ)) (n - k) *
        ratChoose (((n1 + n2 : ℕ) : ℚ) - x) k * (Nat.choose (n1 + n2 - k) (n2 - k) : ℚ) else 0)) -
      (if n ≤ n1 then ratChoose x n * (Nat.choose (n1 + n2 - n) (n1 - n) : ℚ) else 0) := by
    simp only [D, lhsP, rhsP, Polynomial.eval_sub, eval_finset_sum]; congr 1
    · exact Finset.sum_congr rfl fun k _ ↦ by by_cases hkn : k ≤ n <;> simp [hkn, polyChoose_eval]
    · by_cases hnn : n ≤ n1 <;> simp [hnn, polyChoose_eval]
  have hdeg_comp (m : ℕ) (q : Polynomial ℚ) (hq : q.natDegree ≤ 1) :
      ((polyChoose m).comp q).natDegree ≤ m := Polynomial.natDegree_comp_le.trans <|
    (Nat.mul_le_mul (natDegree_polyChoose_le m) hq).trans_eq (mul_one m)
  have hdeg_D : D.natDegree ≤ n1 + n2 := by
    refine ((Polynomial.natDegree_sub_le _ _).trans (max_le ?_ ?_)).trans hn
    · refine (Polynomial.natDegree_sum_le _ _).trans ?_
      rw [Finset.fold_max_le]; refine ⟨Nat.zero_le n, fun k _ ↦ ?_⟩
      dsimp only [Function.comp_apply]; split_ifs with hkn
      · have h1 := hdeg_comp (n - k) (Polynomial.X - Polynomial.C (n2 : ℚ))
          ((Polynomial.natDegree_sub_le _ _).trans (by simp))
        have h2 := hdeg_comp k (Polynomial.C ((n1 + n2 : ℕ) : ℚ) - Polynomial.X)
          ((Polynomial.natDegree_sub_le _ _).trans
            (by rw [Polynomial.natDegree_C, Polynomial.natDegree_X]; decide))
        exact (Polynomial.natDegree_mul_C_le _ _).trans
          (Polynomial.natDegree_mul_le.trans (by omega))
      · simp
    · dsimp only [rhsP]; split_ifs
      · exact (Polynomial.natDegree_mul_C_le _ _).trans (natDegree_polyChoose_le n)
      · simp
  have hD_zero : D = 0 := by
    by_contra hne
    let pts : Finset ℚ := (range (n1 + n2 + 1)).image (fun a : ℕ ↦ (a : ℚ))
    have hcard : pts.card = n1 + n2 + 1 := by
      rw [Finset.card_image_of_injective _ (fun a b hab ↦ by exact_mod_cast hab)]
      exact Finset.card_range _
    have hsub : pts.val ⊆ D.roots := fun x hx ↦ by
      rw [Polynomial.mem_roots hne, Polynomial.IsRoot.def]
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp (Finset.mem_def.mpr hx)
      have ha' : a ≤ n1 + n2 := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)
      rw [heval, show ((n1 + n2 : ℕ) : ℚ) - (a : ℚ) = ((n1 + n2 - a : ℕ) : ℚ) by
        rw [Nat.cast_sub ha']]
      exact sub_eq_zero.mpr (pade_binom_identity_offdiag_nat n1 n2 n a ha')
    have hle : pts.card ≤ D.roots.card :=
      Multiset.card_le_card (Finset.val_le_iff_val_subset.mpr hsub)
    have hbound := Polynomial.card_roots' D; omega
  have h0 := congrArg (Polynomial.eval α) hD_zero
  rw [heval, Polynomial.eval_zero, sub_eq_zero] at h0; exact h0

/-- Exact order-`(n₁ + n₂ + 1)` algebraic Padé remainder divisibility in `ℤ[X]`. -/
theorem pade_X_pow_dvd (n1 n2 : ℕ) (hn1 : 1 ≤ n1) :
    (Polynomial.X ^ (n1 + n2 + 1) : Polynomial ℤ) ∣
      padeP n1 n2 ^ 2 - (1 - 4 * Polynomial.X) * padeQ n1 n2 ^ 2 := by
  rw [Polynomial.X_pow_dvd_iff]; intro n hn
  let Pq : Polynomial ℚ := (padeP n1 n2).map (Int.castRingHom ℚ)
  let Qq : Polynomial ℚ := (padeQ n1 n2).map (Int.castRingHom ℚ)
  let Sq : Polynomial ℚ := ∑ j ∈ range (n1 + n2 + 1),
    Polynomial.C ((-4 : ℚ) ^ j * ratChoose (1 / 2 : ℚ) j) * Polynomial.X ^ j
  have hm4 (m : ℕ) : (-4 : ℚ) ^ m = (-1 : ℚ) ^ m * (4 : ℚ) ^ m := by rw [← mul_pow]; norm_num
  have hPq_coeff (m : ℕ) : Pq.coeff m = if m ≤ n1 then (-4 : ℚ) ^ m *
      ratChoose ((n2 : ℚ) + 1 / 2) m * (Nat.choose (n1 + n2 - m) (n1 - m) : ℚ) else 0 := by
    rw [Polynomial.coeff_map, padeP, finset_sum_coeff]; simp_rw [Polynomial.coeff_C_mul_X_pow]
    rw [Finset.sum_ite_eq (range (n1 + 1)) m]; by_cases hm : m ≤ n1
    · simp only [Finset.mem_range.mpr (Nat.lt_succ_of_le hm), hm, ↓reduceIte, padePCoeff,
        eq_intCast, Int.cast_mul, Int.cast_pow, Int.cast_neg, Int.cast_one, Int.cast_natCast,
        halfPoch_eq_ratChoose, hm4]; ring
    · simp [hm, show m ∉ range (n1 + 1) from
        fun hc ↦ hm (Nat.lt_succ_iff.mp (Finset.mem_range.mp hc))]
  have hQq_coeff (m : ℕ) : Qq.coeff m = if m ≤ n2 then (-4 : ℚ) ^ m *
      ratChoose ((n1 : ℚ) - 1 / 2) m * (Nat.choose (n1 + n2 - m) (n2 - m) : ℚ) else 0 := by
    rw [Polynomial.coeff_map, padeQ, finset_sum_coeff]; simp_rw [Polynomial.coeff_C_mul_X_pow]
    rw [Finset.sum_ite_eq (range (n2 + 1)) m]; by_cases hm : m ≤ n2
    · have hp := halfPoch_eq_ratChoose (n1 - 1) m
      rw [show 2 * ((n1 - 1 : ℕ) : ℤ) + 1 = 2 * (n1 : ℤ) - 1 by omega,
        show ((n1 - 1 : ℕ) : ℚ) + 1 / 2 = (n1 : ℚ) - 1 / 2 by
          rw [Nat.cast_sub hn1]; push_cast; ring] at hp
      simp only [Finset.mem_range.mpr (Nat.lt_succ_of_le hm), hm, ↓reduceIte, padeQCoeff,
        eq_intCast, Int.cast_mul, Int.cast_pow, Int.cast_neg, Int.cast_one, Int.cast_natCast,
        hp, hm4]; ring
    · simp [hm, show m ∉ range (n2 + 1) from
        fun hc ↦ hm (Nat.lt_succ_iff.mp (Finset.mem_range.mp hc))]
  have hSq_coeff (m : ℕ) (hm : m ≤ n1 + n2) :
      Sq.coeff m = (-4 : ℚ) ^ m * ratChoose (1 / 2 : ℚ) m := by
    rw [finset_sum_coeff]; simp_rw [Polynomial.coeff_C_mul_X_pow]
    rw [Finset.sum_ite_eq (range (n1 + n2 + 1)) m]
    simp [Finset.mem_range.mpr (Nat.lt_succ_of_le hm)]
  have hP_sub_SQ (m : ℕ) (hm : m ≤ n1 + n2) : (Pq - Sq * Qq).coeff m = 0 := by
    rw [Polynomial.coeff_sub, Polynomial.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun i j ↦ Sq.coeff i * Qq.coeff j), ← Finset.sum_range_reflect]
    have hid' := congrArg ((-4 : ℚ) ^ m * ·)
      (pade_binom_identity_offdiag ((n2 : ℚ) + 1 / 2) n1 n2 m hm)
    rw [Finset.mul_sum] at hid'
    have hlhs : ∑ j ∈ range (m + 1), Sq.coeff (m + 1 - 1 - j) * Qq.coeff (m - (m + 1 - 1 - j)) =
        ∑ i ∈ range (n2 + 1), (-4 : ℚ) ^ m * (if i ≤ m then
          ratChoose ((n2 : ℚ) + 1 / 2 - (n2 : ℚ)) (m - i) *
            ratChoose (((n1 + n2 : ℕ) : ℚ) - ((n2 : ℚ) + 1 / 2)) i *
            (Nat.choose (n1 + n2 - i) (n2 - i) : ℚ) else 0) := by
      rw [Finset.sum_congr rfl fun k hk ↦ by
          have hkm : k ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
          rw [show m + 1 - 1 - k = m - k by omega, Nat.sub_sub_self hkm],
        sum_range_eq_min (a := m) (b := n2) _ fun k hk _ ↦ by
          simp [hQq_coeff k, show ¬ k ≤ n2 by omega],
        sum_range_eq_min (a := n2) (b := m) _ fun k hk _ ↦ by simp [show ¬ k ≤ m by omega],
        min_comm m n2]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hkm : k ≤ m := by have := Finset.mem_range.mp hk; omega
      have hkn2 : k ≤ n2 := by have := Finset.mem_range.mp hk; omega
      rw [hSq_coeff (m - k) (by omega), hQq_coeff k]; simp only [hkn2, hkm, ↓reduceIte]
      rw [show (n2 : ℚ) + 1 / 2 - (n2 : ℚ) = 1 / 2 by ring,
        show ((n1 + n2 : ℕ) : ℚ) - ((n2 : ℚ) + 1 / 2) = (n1 : ℚ) - 1 / 2 by push_cast; ring,
        show (-4 : ℚ) ^ m = (-4 : ℚ) ^ (m - k) * (-4 : ℚ) ^ k by
          rw [← pow_add, Nat.sub_add_cancel hkm]]; ring
    have hrhs : Pq.coeff m = (-4 : ℚ) ^ m * (if m ≤ n1 then ratChoose ((n2 : ℚ) + 1 / 2) m *
        (Nat.choose (n1 + n2 - m) (n1 - m) : ℚ) else 0) := by rw [hPq_coeff m]; split_ifs <;> ring
    change Pq.coeff m -
      ∑ j ∈ range (m + 1), Sq.coeff (m + 1 - 1 - j) * Qq.coeff (m - (m + 1 - 1 - j)) = 0
    rw [hlhs, hid', ← hrhs, sub_self]
  have hSq_sq (m : ℕ) (hm : m ≤ n1 + n2) :
      (Sq ^ 2 - (1 - 4 * Polynomial.X : Polynomial ℚ)).coeff m = 0 := by
    rw [sq, Polynomial.coeff_sub, Polynomial.coeff_mul,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j ↦ Sq.coeff i * Sq.coeff j)]
    have hsum : ∑ i ∈ range (m + 1), Sq.coeff i * Sq.coeff (m - i) =
        (-4 : ℚ) ^ m * ratChoose 1 m := by
      rw [show (1 : ℚ) = 1 / 2 + 1 / 2 by norm_num, ← ratChoose_add (1 / 2 : ℚ) (1 / 2 : ℚ) m,
        Finset.mul_sum]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have him : i ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      rw [hSq_coeff i (by omega), hSq_coeff (m - i) (by omega),
        show (-4 : ℚ) ^ m = (-4 : ℚ) ^ i * (-4 : ℚ) ^ (m - i) by
          rw [← pow_add, Nat.add_sub_cancel' him]]; ring
    rw [hsum, show (1 : ℚ) = ((1 : ℕ) : ℚ) by norm_num, ratChoose_natCast,
      show (1 - 4 * Polynomial.X : Polynomial ℚ) =
        Polynomial.C 1 - Polynomial.C 4 * Polynomial.X by simp [Polynomial.C_ofNat]]
    rcases m with _ | _ | m <;>
      rw [Polynomial.coeff_sub, Polynomial.coeff_C_mul_X, Polynomial.coeff_C]
    · norm_num
    · norm_num
    · simp [Nat.choose_eq_zero_of_lt (by omega : 1 < m + 2)]
  have hQ_coeff_zero : (Pq ^ 2 - (1 - 4 * Polynomial.X) * Qq ^ 2).coeff n = 0 := by
    rw [show Pq ^ 2 - (1 - 4 * Polynomial.X) * Qq ^ 2 =
        (Pq - Sq * Qq) * (Pq + Sq * Qq) + (Sq ^ 2 - (1 - 4 * Polynomial.X)) * Qq ^ 2 by ring,
      Polynomial.coeff_add, Polynomial.coeff_mul, Polynomial.coeff_mul,
      Finset.sum_eq_zero fun x hx ↦ by
        rw [hP_sub_SQ x.1 (by have := Finset.mem_antidiagonal.mp hx; omega), zero_mul],
      Finset.sum_eq_zero fun x hx ↦ by
        rw [hSq_sq x.1 (by have := Finset.mem_antidiagonal.mp hx; omega), zero_mul], zero_add]
  have hcast : (((padeP n1 n2 ^ 2 -
      (1 - 4 * Polynomial.X) * padeQ n1 n2 ^ 2).coeff n : ℤ) : ℚ) = 0 := by
    rw [← hQ_coeff_zero, show Pq ^ 2 - (1 - 4 * Polynomial.X) * Qq ^ 2 =
      (padeP n1 n2 ^ 2 - (1 - 4 * Polynomial.X) * padeQ n1 n2 ^ 2).map (Int.castRingHom ℚ) by
      simp [Pq, Qq], Polynomial.coeff_map, eq_intCast]
  exact_mod_cast hcast


private lemma choose_pred_left_mul {N r : ℕ} (hNr : r + 1 ≤ N) :
    Nat.choose (N - 1) r * N = Nat.choose N r * (N - r) := by
  have h1 := Nat.add_one_mul_choose_eq (N - 1) (N - 1 - r)
  rw [show N - 1 + 1 = N by omega, show N - 1 - r + 1 = N - r by omega,
    Nat.choose_symm (by omega : r ≤ N - 1), Nat.choose_symm (by omega : r ≤ N)] at h1
  linarith

private lemma choose_le_two_pow (n k : ℕ) : Nat.choose n k ≤ 2 ^ n := by
  by_cases hk : k ≤ n
  · rw [← Nat.sum_range_choose n]
    exact Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_range.mpr (by omega))
  · rw [Nat.choose_eq_zero_of_lt (by omega)]; exact Nat.zero_le _

private lemma ratChoose_sub_half_bounds {n k : ℕ} (hk : k ≤ n) :
    0 ≤ ratChoose ((n : ℚ) - 1 / 2) k ∧
      ratChoose ((n : ℚ) - 1 / 2) k ≤ (Nat.choose n k : ℚ) := by
  rw [← ratChoose_natCast n k]
  induction k with
  | zero => simp
  | succ k ih =>
      obtain ⟨h0, hle⟩ := ih (by omega)
      rw [ratChoose_succ, ratChoose_succ]
      have hf1 : 0 ≤ (n : ℚ) - 1 / 2 - (k : ℚ) := by
        have : (k + 1 : ℚ) ≤ (n : ℚ) := by exact_mod_cast hk
        linarith
      exact ⟨div_nonneg (mul_nonneg h0 hf1) (by positivity),
        div_le_div_of_nonneg_right (mul_le_mul hle (by linarith) hf1 (by linarith))
          (by positivity)⟩


theorem abs_evalQ_rat_le {n1 n2 : ℕ} (hn2 : 1 ≤ n2) (hn1 : n2 ≤ n1) (y : ℚ) :
    |((padeQ n1 n2).map (Int.castRingHom ℚ)).eval y| ≤ (Nat.choose (n1 + n2) n2 : ℚ) *
      (1 + (4 * (n1 : ℚ) / ((n1 : ℚ) + (n2 : ℚ))) * |y|) ^ n2 := by
  have hn1_pos : 1 ≤ n1 := hn2.trans hn1
  have h1 : |((padeQ n1 n2).map (Int.castRingHom ℚ)).eval y| ≤
      ∑ k ∈ range (n2 + 1), |(padeQCoeff n1 n2 k : ℚ)| * |y| ^ k := by
    rw [padeQ, Polynomial.eval_map, Polynomial.eval₂_finsetSum]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ => ?_)
    simp only [Polynomial.eval₂_mul, Polynomial.eval₂_pow, Polynomial.eval₂_X,
      abs_mul, abs_pow, eq_intCast]
    rw [show Polynomial.eval₂ (Int.castRingHom ℚ) y (padeQCoeff n1 n2 k : Polynomial ℤ) =
      (padeQCoeff n1 n2 k : ℚ) by simp [Polynomial.eval₂_eq_eval_map]]
  have hchoose_id (k : ℕ) (hk : k ≤ n2) :
      Nat.choose n1 k * Nat.choose (n1 + n2 - k) (n2 - k) =
        Nat.choose (n1 + n2 - k) n2 * Nat.choose n2 k := by
    have hL := Nat.choose_mul_factorial_mul_factorial (hk.trans hn1)
    have hM := Nat.choose_mul_factorial_mul_factorial (by omega : n2 - k ≤ n1 + n2 - k)
    have hR1 := Nat.choose_mul_factorial_mul_factorial (by omega : n2 ≤ n1 + n2 - k)
    have hR2 := Nat.choose_mul_factorial_mul_factorial hk
    rw [show n1 + n2 - k - (n2 - k) = n1 by omega] at hM
    rw [show n1 + n2 - k - n2 = n1 - k by omega] at hR1
    refine Nat.mul_right_cancel
      (Nat.mul_pos (Nat.mul_pos k.factorial_pos (n1 - k).factorial_pos) (n2 - k).factorial_pos) ?_
    calc (Nat.choose n1 k * Nat.choose (n1 + n2 - k) (n2 - k)) *
          (k.factorial * (n1 - k).factorial * (n2 - k).factorial)
        = Nat.choose (n1 + n2 - k) (n2 - k) * (n2 - k).factorial *
            (Nat.choose n1 k * k.factorial * (n1 - k).factorial) := by ring
      _ = Nat.choose (n1 + n2 - k) n2 * (Nat.choose n2 k * k.factorial * (n2 - k).factorial) *
            (n1 - k).factorial := by rw [hL, hM, ← hR1, ← hR2]
      _ = (Nat.choose (n1 + n2 - k) n2 * Nat.choose n2 k) *
            (k.factorial * (n1 - k).factorial * (n2 - k).factorial) := by ring
  have hdecay (k : ℕ) (hk : k ≤ n2) :
      (Nat.choose (n1 + n2 - k) n2 : ℚ) ≤
        (Nat.choose (n1 + n2) n2 : ℚ) * ((n1 : ℚ) / ((n1 : ℚ) + (n2 : ℚ))) ^ k := by
    induction k with
    | zero => simp
    | succ k ih =>
        have hstepN := choose_pred_left_mul (N := n1 + n2 - k) (r := n2) (by omega)
        rw [show n1 + n2 - k - 1 = n1 + n2 - (k + 1) by omega,
          show n1 + n2 - k - n2 = n1 - k by omega] at hstepN
        have hden1 : 0 < ((n1 + n2 - k : ℕ) : ℚ) := by exact_mod_cast (by omega : 0 < n1 + n2 - k)
        have hfrac : ((n1 - k : ℕ) : ℚ) / ((n1 + n2 - k : ℕ) : ℚ) ≤
            (n1 : ℚ) / ((n1 : ℚ) + (n2 : ℚ)) := by
          rw [div_le_div_iff₀ hden1 (by positivity), Nat.cast_sub (by omega : k ≤ n1),
            Nat.cast_sub (by omega : k ≤ n1 + n2), Nat.cast_add]
          nlinarith [show (0 : ℚ) ≤ (k : ℚ) * (n2 : ℚ) by positivity]
        have hdiv : (Nat.choose (n1 + n2 - (k + 1)) n2 : ℚ) = (Nat.choose (n1 + n2 - k) n2 : ℚ) *
            (((n1 - k : ℕ) : ℚ) / ((n1 + n2 - k : ℕ) : ℚ)) := by
          rw [← mul_div_assoc, eq_div_iff hden1.ne']; exact_mod_cast hstepN
        rw [hdiv, pow_succ, ← mul_assoc]
        exact mul_le_mul (ih (by omega)) hfrac (by positivity) (by positivity)
  refine h1.trans ?_
  set r : ℚ := (4 * (n1 : ℚ) / ((n1 : ℚ) + (n2 : ℚ))) * |y|
  rw [show (Nat.choose (n1 + n2) n2 : ℚ) * (1 + r) ^ n2 =
      ∑ k ∈ range (n2 + 1), (Nat.choose (n1 + n2) n2 : ℚ) * ((Nat.choose n2 k : ℚ) * r ^ k) by
    rw [add_comm 1 r, add_pow, Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ ↦ by simp only [one_pow, mul_one]; ring]
  refine Finset.sum_le_sum fun k hk ↦ ?_
  have hk_le : k ≤ n2 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  have hp : (halfPoch (2 * (n1 : ℤ) - 1) k : ℚ) =
      (4 : ℚ) ^ k * ratChoose ((n1 : ℚ) - 1 / 2) k := by
    have hp' := halfPoch_eq_ratChoose (n1 - 1) k
    rwa [show 2 * ((n1 - 1 : ℕ) : ℤ) + 1 = 2 * (n1 : ℤ) - 1 by omega,
      show ((n1 - 1 : ℕ) : ℚ) + 1 / 2 = (n1 : ℚ) - 1 / 2 by
        rw [Nat.cast_sub hn1_pos]; push_cast; ring] at hp'
  obtain ⟨h0, hle⟩ := ratChoose_sub_half_bounds (hk_le.trans hn1)
  have hcoeff : |(padeQCoeff n1 n2 k : ℚ)| ≤
      (4 : ℚ) ^ k * ((Nat.choose (n1 + n2 - k) n2 : ℚ) * (Nat.choose n2 k : ℚ)) := by
    rw [padeQCoeff, Int.cast_mul, Int.cast_mul, Int.cast_pow, Int.cast_neg, Int.cast_one,
      Int.cast_natCast, hp, abs_mul, abs_mul, abs_neg_one_pow, one_mul, abs_mul,
      abs_of_nonneg (by positivity : (0 : ℚ) ≤ (4 : ℚ) ^ k), abs_of_nonneg h0,
      abs_of_nonneg (Nat.cast_nonneg _), mul_assoc, ← Nat.cast_mul, ← hchoose_id k hk_le,
      Nat.cast_mul]
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right hle (Nat.cast_nonneg _)) (by positivity)
  calc |(padeQCoeff n1 n2 k : ℚ)| * |y| ^ k
      ≤ (4 : ℚ) ^ k * (((Nat.choose (n1 + n2) n2 : ℚ) *
          ((n1 : ℚ) / ((n1 : ℚ) + (n2 : ℚ))) ^ k) * (Nat.choose n2 k : ℚ)) * |y| ^ k :=
        mul_le_mul_of_nonneg_right (hcoeff.trans (mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right (hdecay k hk_le) (by positivity)) (by positivity)))
          (by positivity)
    _ = (Nat.choose (n1 + n2) n2 : ℚ) * ((Nat.choose n2 k : ℚ) * r ^ k) := by
        simp only [r, mul_pow, div_pow]; ring


private lemma halfPoch_natAbs_le_of_le {m k : ℕ} (hk : k ≤ m + 1) :
    (halfPoch (2 * (m : ℤ) + 1) k).natAbs ≤ 4 ^ k * Nat.choose (m + 1) k := by
  have hp := halfPoch_eq_ratChoose m k
  rw [show (m : ℚ) + 1 / 2 = ((m + 1 : ℕ) : ℚ) - 1 / 2 by push_cast; ring] at hp
  obtain ⟨h0, hle⟩ := ratChoose_sub_half_bounds hk
  have hQ : ((halfPoch (2 * (m : ℤ) + 1) k).natAbs : ℚ) ≤
      (4 : ℚ) ^ k * (Nat.choose (m + 1) k : ℚ) := by
    rw [← Int.cast_natCast (R := ℚ), Int.natCast_natAbs, Int.cast_abs, hp, abs_mul,
      abs_of_nonneg (by positivity), abs_of_nonneg h0]
    exact mul_le_mul_of_nonneg_left hle (by positivity)
  exact_mod_cast hQ

private lemma halfPoch_natAbs_mul_choose_le {m k : ℕ} (hk : m + 1 ≤ k) :
    (halfPoch (2 * (m : ℤ) + 1) k).natAbs * Nat.choose k (m + 1) ≤ 4 ^ k := by
  have hrc : ∀ j, m + 1 ≤ j →
      |ratChoose ((m : ℚ) + 1 / 2) j| * (Nat.choose j (m + 1) : ℚ) ≤ 1 := by
    intro j hj; obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hj
    induction d with
    | zero =>
        rw [add_zero, Nat.choose_self, Nat.cast_one, mul_one,
          show (m : ℚ) + 1 / 2 = ((m + 1 : ℕ) : ℚ) - 1 / 2 by push_cast; ring]
        obtain ⟨h0, hle⟩ := ratChoose_sub_half_bounds (le_rfl : m + 1 ≤ m + 1)
        rw [abs_of_nonneg h0]; simpa using hle
    | succ d ih =>
        set n := m + 1 + d
        have hstepN := choose_pred_left_mul (N := n + 1) (r := m + 1) (by omega)
        rw [Nat.add_sub_cancel, show n + 1 - (m + 1) = d + 1 by omega] at hstepN
        have hstepQ : (Nat.choose (n + 1) (m + 1) : ℚ) * ((d + 1 : ℕ) : ℚ) =
            (Nat.choose n (m + 1) : ℚ) * ((n + 1 : ℕ) : ℚ) := by exact_mod_cast hstepN.symm
        have hdiff : |(m : ℚ) + 1 / 2 - (n : ℚ)| ≤ ((d + 1 : ℕ) : ℚ) := by
          rw [show (n : ℚ) = (m : ℚ) + 1 + (d : ℚ) by simp [n, add_assoc], abs_le]
          push_cast; constructor <;> linarith
        have hn1 : (0 : ℚ) < ((n + 1 : ℕ) : ℚ) := by positivity
        rw [show m + 1 + (d + 1) = n + 1 by omega, ratChoose_succ, abs_div, abs_mul,
          abs_of_pos (by positivity : (0 : ℚ) < (n : ℚ) + 1),
          show (n : ℚ) + 1 = ((n + 1 : ℕ) : ℚ) by push_cast; ring, div_mul_eq_mul_div,
          div_le_iff₀ hn1, one_mul]
        calc |ratChoose ((m : ℚ) + 1 / 2) n| * |(m : ℚ) + 1 / 2 - (n : ℚ)| *
              (Nat.choose (n + 1) (m + 1) : ℚ)
            ≤ |ratChoose ((m : ℚ) + 1 / 2) n| * ((d + 1 : ℕ) : ℚ) *
              (Nat.choose (n + 1) (m + 1) : ℚ) :=
              mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left hdiff (abs_nonneg _)) (by positivity)
          _ = (|ratChoose ((m : ℚ) + 1 / 2) n| * (Nat.choose n (m + 1) : ℚ)) *
              ((n + 1 : ℕ) : ℚ) := by
              linear_combination |ratChoose ((m : ℚ) + 1 / 2) n| * hstepQ
          _ ≤ ((n + 1 : ℕ) : ℚ) := by
              simpa using mul_le_mul_of_nonneg_right (ih (by omega)) hn1.le
  have hQ : ((halfPoch (2 * (m : ℤ) + 1) k).natAbs : ℚ) * (Nat.choose k (m + 1) : ℚ) ≤
      (4 : ℚ) ^ k := by
    rw [← Int.cast_natCast (R := ℚ), Int.natCast_natAbs, Int.cast_abs, halfPoch_eq_ratChoose,
      abs_mul, abs_of_nonneg (by positivity : (0 : ℚ) ≤ (4 : ℚ) ^ k), mul_assoc]
    simpa using mul_le_mul_of_nonneg_left (hrc k hk) (by positivity : (0 : ℚ) ≤ (4 : ℚ) ^ k)
  exact_mod_cast hQ

private lemma twenty_seven_pow_le_choose_three_mul (m : ℕ) :
    27 ^ m ≤ (3 * m + 1) * 4 ^ m * Nat.choose (3 * m) m := by
  induction m with
  | zero => simp
  | succ m ih =>
      have hch : Nat.choose (3 * m + 3) (m + 1) * (2 * (m + 1) * (2 * m + 1)) =
          Nat.choose (3 * m) m * (3 * (3 * m + 2) * (3 * m + 1)) := by
        have h1 := Nat.choose_mul_factorial_mul_factorial (by omega : m + 1 ≤ 3 * m + 3)
        have h2 := Nat.choose_mul_factorial_mul_factorial (by omega : m ≤ 3 * m)
        rw [show 3 * m + 3 - (m + 1) = 2 * m + 2 by omega] at h1
        rw [show 3 * m - m = 2 * m by omega] at h2
        have hf3 : (3 * m + 3).factorial =
            3 * (m + 1) * (3 * m + 2) * (3 * m + 1) * (3 * m).factorial := by
          rw [Nat.factorial_succ, Nat.factorial_succ, Nat.factorial_succ]; ring
        have hf2 : (2 * m + 2).factorial = 2 * (m + 1) * (2 * m + 1) * (2 * m).factorial := by
          rw [Nat.factorial_succ, Nat.factorial_succ]; ring
        refine Nat.mul_right_cancel
          (Nat.mul_pos (Nat.mul_pos (Nat.succ_pos m) m.factorial_pos) (2 * m).factorial_pos) ?_
        calc (Nat.choose (3 * m + 3) (m + 1) * (2 * (m + 1) * (2 * m + 1))) *
              ((m + 1) * m.factorial * (2 * m).factorial)
            = Nat.choose (3 * m + 3) (m + 1) * (m + 1).factorial * (2 * m + 2).factorial := by
                rw [Nat.factorial_succ m, hf2]; ring
          _ = (Nat.choose (3 * m) m * (3 * (3 * m + 2) * (3 * m + 1))) *
                ((m + 1) * m.factorial * (2 * m).factorial) := by rw [h1, hf3, ← h2]; ring
      refine Nat.le_of_mul_le_mul_right ?_ (by positivity : 0 < 2 * (m + 1) * (2 * m + 1))
      rw [show 3 * (m + 1) = 3 * m + 3 by omega]
      calc 27 ^ (m + 1) * (2 * (m + 1) * (2 * m + 1))
          = (54 * (m + 1) * (2 * m + 1)) * 27 ^ m := by rw [pow_succ]; ring
        _ ≤ (12 * (3 * m + 4) * (3 * m + 2)) * ((3 * m + 1) * 4 ^ m * Nat.choose (3 * m) m) :=
            Nat.mul_le_mul (by nlinarith) ih
        _ = (3 * m + 4) * 4 ^ (m + 1) *
              (Nat.choose (3 * m) m * (3 * (3 * m + 2) * (3 * m + 1))) := by rw [pow_succ]; ring
        _ = ((3 * (m + 1) + 1) * 4 ^ (m + 1) * Nat.choose (3 * m + 3) (m + 1)) *
              (2 * (m + 1) * (2 * m + 1)) := by
            rw [← hch, show 3 * (m + 1) + 1 = 3 * m + 4 by omega]; ring

private lemma choose_three_mul_le_two_pow_mul {m : ℕ} :
    ∀ j, j < m → Nat.choose (3 * m) (m + 1) ≤ 2 ^ j * Nat.choose (3 * m - j) (m + 1)
  | 0, _ => by simp
  | j + 1, hj => by
      have hstep := choose_pred_left_mul (N := 3 * m - j) (r := m + 1) (by omega)
      rw [show 3 * m - j - 1 = 3 * m - (j + 1) by omega] at hstep
      have hle : Nat.choose (3 * m - j) (m + 1) ≤ 2 * Nat.choose (3 * m - (j + 1)) (m + 1) := by
        refine Nat.le_of_mul_le_mul_right ?_ (by omega : 0 < 3 * m - j - (m + 1))
        rw [← hstep, mul_comm 2 _, mul_assoc]; exact Nat.mul_le_mul_left _ (by omega)
      exact (choose_three_mul_le_two_pow_mul j (by omega)).trans
        ((Nat.mul_le_mul_left (2 ^ j) hle).trans_eq (by rw [pow_succ]; ring))

private lemma sq_three_mul_add_one_eleven_pow_lt (m : ℕ) :
    (3 * m + 1) ^ 2 * 11 ^ m < 64 * 16 ^ m := by
  induction m with
  | zero => norm_num
  | succ n ih =>
      rcases n with _ | _ | _ | _ | _ | k <;> try norm_num
      refine Nat.lt_of_mul_lt_mul_right (a := (3 * (k + 5) + 1) ^ 2) ?_
      have hstep : 11 * (3 * (k + 5 + 1) + 1) ^ 2 ≤ 16 * (3 * (k + 5) + 1) ^ 2 := by
        have hid : 11 * (3 * (k + 5 + 1) + 1) ^ 2 + (45 * k ^ 2 + 282 * k + 125) =
            16 * (3 * (k + 5) + 1) ^ 2 := by ring
        omega
      calc ((3 * (k + 5 + 1) + 1) ^ 2 * 11 ^ (k + 5 + 1)) * (3 * (k + 5) + 1) ^ 2
          = (11 * (3 * (k + 5 + 1) + 1) ^ 2) * ((3 * (k + 5) + 1) ^ 2 * 11 ^ (k + 5)) := by
            rw [pow_succ]; ring
        _ ≤ (16 * (3 * (k + 5) + 1) ^ 2) * ((3 * (k + 5) + 1) ^ 2 * 11 ^ (k + 5)) :=
            Nat.mul_le_mul_right _ hstep
        _ < (16 * (3 * (k + 5) + 1) ^ 2) * (64 * 16 ^ (k + 5)) :=
            Nat.mul_lt_mul_of_pos_left ih (by positivity)
        _ = (64 * 16 ^ (k + 5 + 1)) * (3 * (k + 5) + 1) ^ 2 := by rw [pow_succ]; ring




/-! ### Part 4: Homogenized Odd-Prime Padé Approximants for `(1 + t)^{1/2}` -/

/-- Degree-`k` integer coefficient of `P*_{n₁, n₂}(t) = 4^{n₁} P_{n₁, n₂}(-t/4)`. -/
def padePStarCoeff (n1 n2 k : ℕ) : ℤ :=
  halfPoch (2 * (n2 : ℤ) + 1) k * (Nat.choose (n1 + n2 - k) (n1 - k) : ℤ) * 4 ^ (n1 - k)

/-- Degree-`k` integer coefficient of `Q*_{n₁, n₂}(t) = 4^{n₁} Q_{n₁, n₂}(-t/4)`. -/
def padeQStarCoeff (n1 n2 k : ℕ) : ℤ :=
  halfPoch (2 * (n1 : ℤ) - 1) k * (Nat.choose (n1 + n2 - k) (n2 - k) : ℤ) * 4 ^ (n1 - k)

/-- Homogenized numerator polynomial `P*_{n₁, n₂}(X) ∈ ℤ[X]`. -/
noncomputable def padePStar (n1 n2 : ℕ) : Polynomial ℤ :=
  ∑ k ∈ range (n1 + 1), Polynomial.C (padePStarCoeff n1 n2 k) * Polynomial.X ^ k

/-- Homogenized denominator polynomial `Q*_{n₁, n₂}(X) ∈ ℤ[X]`. -/
noncomputable def padeQStar (n1 n2 : ℕ) : Polynomial ℤ :=
  ∑ k ∈ range (n2 + 1), Polynomial.C (padeQStarCoeff n1 n2 k) * Polynomial.X ^ k

lemma eval_padePStar_eq_rat {n1 n2 : ℕ} (t : ℤ) :
    (((padePStar n1 n2).eval t : ℤ) : ℚ) =
      (4 : ℚ) ^ n1 * ((padeP n1 n2).map (Int.castRingHom ℚ)).eval (-(t : ℚ) / 4) := by
  rw [padePStar, padeP, eval_finset_sum, Polynomial.eval_map, Polynomial.eval₂_finsetSum,
    Int.cast_sum, Finset.mul_sum]
  simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X,
    Polynomial.eval₂_mul, Polynomial.eval₂_C, Polynomial.eval₂_pow, Polynomial.eval₂_X,
    Int.cast_mul, Int.cast_pow, Int.coe_castRingHom]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hk_le : k ≤ n1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  have h4 : (4 : ℚ) ^ n1 = (4 : ℚ) ^ (n1 - k) * (4 : ℚ) ^ k := by
    rw [← pow_add, Nat.sub_add_cancel hk_le]
  have hsign : (-1 : ℚ) ^ k * (-1 : ℚ) ^ k = 1 := by
    rw [← mul_pow]; norm_num
  have hdiv : (-(t : ℚ) / 4) ^ k = (-1 : ℚ) ^ k * (t : ℚ) ^ k / (4 : ℚ) ^ k := by
    rw [show -(t : ℚ) / 4 = (-1 : ℚ) * (t : ℚ) / 4 by ring, div_pow, mul_pow]
  rw [padePStarCoeff, padePCoeff]
  push_cast
  rw [h4, hdiv]
  have h4k : (4 : ℚ) ^ k ≠ 0 := by positivity
  field_simp [h4k]
  rw [sq, hsign, mul_one]

lemma eval_padeQStar_eq_rat {n1 n2 : ℕ} (hn : n2 ≤ n1) (t : ℤ) :
    (((padeQStar n1 n2).eval t : ℤ) : ℚ) =
      (4 : ℚ) ^ n1 * ((padeQ n1 n2).map (Int.castRingHom ℚ)).eval (-(t : ℚ) / 4) := by
  rw [padeQStar, padeQ, eval_finset_sum, Polynomial.eval_map, Polynomial.eval₂_finsetSum,
    Int.cast_sum, Finset.mul_sum]
  simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X,
    Polynomial.eval₂_mul, Polynomial.eval₂_C, Polynomial.eval₂_pow, Polynomial.eval₂_X,
    Int.cast_mul, Int.cast_pow, Int.coe_castRingHom]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hk_le : k ≤ n1 := (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)).trans hn
  have h4 : (4 : ℚ) ^ n1 = (4 : ℚ) ^ (n1 - k) * (4 : ℚ) ^ k := by
    rw [← pow_add, Nat.sub_add_cancel hk_le]
  have hsign : (-1 : ℚ) ^ k * (-1 : ℚ) ^ k = 1 := by
    rw [← mul_pow]; norm_num
  have hdiv : (-(t : ℚ) / 4) ^ k = (-1 : ℚ) ^ k * (t : ℚ) ^ k / (4 : ℚ) ^ k := by
    rw [show -(t : ℚ) / 4 = (-1 : ℚ) * (t : ℚ) / 4 by ring, div_pow, mul_pow]
  rw [padeQStarCoeff, padeQCoeff]
  push_cast
  rw [h4, hdiv]
  have h4k : (4 : ℚ) ^ k ≠ 0 := by positivity
  field_simp [h4k]
  rw [sq, hsign, mul_one]

private lemma natDegree_padeP_le (n1 n2 : ℕ) : (padeP n1 n2).natDegree ≤ n1 := by
  refine (Polynomial.natDegree_sum_le _ _).trans ?_
  refine Finset.sup_le fun k hk => ?_
  exact (Polynomial.natDegree_C_mul_X_pow_le _ k).trans (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))

private lemma natDegree_padeQ_le (n1 n2 : ℕ) : (padeQ n1 n2).natDegree ≤ n2 := by
  refine (Polynomial.natDegree_sum_le _ _).trans ?_
  refine Finset.sup_le fun k hk => ?_
  exact (Polynomial.natDegree_C_mul_X_pow_le _ k).trans (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))

/-- Exact order-`(n₁ + n₂ + 1)` remainder divisibility for `(padePStar, padeQStar)` in `ℤ`. -/
theorem pow_dvd_eval_padeStar_rem {n1 n2 : ℕ} (h : n2 < n1) (t : ℤ) :
    t ^ (n1 + n2 + 1) ∣
      ((padePStar n1 n2).eval t) ^ 2 - (1 + t) * ((padeQStar n1 n2).eval t) ^ 2 := by
  rcases pade_X_pow_dvd n1 n2 (by omega) with ⟨R, hR⟩
  have hdeg_lhs : (padeP n1 n2 ^ 2 - (1 - 4 * Polynomial.X) * padeQ n1 n2 ^ 2).natDegree ≤
      2 * n1 := by
    have hP2 : (padeP n1 n2 ^ 2).natDegree ≤ 2 * n1 :=
      Polynomial.natDegree_pow_le.trans (by linarith [natDegree_padeP_le n1 n2])
    have hQ2 : (padeQ n1 n2 ^ 2).natDegree ≤ 2 * n2 :=
      Polynomial.natDegree_pow_le.trans (by linarith [natDegree_padeQ_le n1 n2])
    have hlin : (1 - 4 * (Polynomial.X : Polynomial ℤ)).natDegree ≤ 1 := by
      refine (Polynomial.natDegree_sub_le _ _).trans ?_
      have h4x : (4 * (Polynomial.X : Polynomial ℤ)).natDegree ≤ 1 := by
        rw [show (4 : Polynomial ℤ) = Polynomial.C 4 by norm_num,
          show (Polynomial.X : Polynomial ℤ) = Polynomial.X ^ 1 by simp]
        exact Polynomial.natDegree_C_mul_X_pow_le 4 1
      exact max_le (by simp) h4x
    have h2 : ((1 - 4 * Polynomial.X) * padeQ n1 n2 ^ 2).natDegree ≤ 2 * n1 :=
      Polynomial.natDegree_mul_le.trans (by omega)
    exact (Polynomial.natDegree_sub_le _ _).trans (max_le hP2 h2)
  have hdeg_R : R.natDegree ≤ n1 - n2 - 1 := by
    by_cases hR0 : R = 0
    · simp [hR0]
    · have hXne : (Polynomial.X ^ (n1 + n2 + 1) : Polynomial ℤ) ≠ 0 :=
        pow_ne_zero _ Polynomial.X_ne_zero
      rw [hR, Polynomial.natDegree_mul hXne hR0, Polynomial.natDegree_X_pow] at hdeg_lhs
      omega
  let c : ℤ := (-1 : ℤ) ^ (n1 + n2 + 1) *
    ∑ k ∈ range (R.natDegree + 1),
      R.coeff k * (-1 : ℤ) ^ k * 4 ^ (n1 - n2 - 1 - k) * t ^ k
  have hcQ : (c : ℚ) = (-1 : ℚ) ^ (n1 + n2 + 1) * (4 : ℚ) ^ (n1 - n2 - 1) *
      (R.map (Int.castRingHom ℚ)).eval (-(t : ℚ) / 4) := by
    rw [Polynomial.eval_map, Polynomial.eval₂_eq_sum_range]
    dsimp [c]
    push_cast
    rw [mul_assoc]
    apply congrArg ((-1 : ℚ) ^ (n1 + n2 + 1) * ·)
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hk_le : k ≤ n1 - n2 - 1 := (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)).trans hdeg_R
    have h4 : (4 : ℚ) ^ (n1 - n2 - 1) = (4 : ℚ) ^ (n1 - n2 - 1 - k) * (4 : ℚ) ^ k := by
      rw [← pow_add, Nat.sub_add_cancel hk_le]
    have hdiv : (-(t : ℚ) / 4) ^ k = (-1 : ℚ) ^ k * (t : ℚ) ^ k / (4 : ℚ) ^ k := by
      rw [show -(t : ℚ) / 4 = (-1 : ℚ) * (t : ℚ) / 4 by ring, div_pow, mul_pow]
    have h4k : (4 : ℚ) ^ k ≠ 0 := by positivity
    rw [h4, hdiv]
    field_simp [h4k]
  have hQeq : ((((padePStar n1 n2).eval t) ^ 2 - (1 + t) * ((padeQStar n1 n2).eval t) ^ 2 : ℤ) : ℚ) =
      ((t ^ (n1 + n2 + 1) * c : ℤ) : ℚ) := by
    have hev := congrArg (fun p : Polynomial ℤ =>
      (p.map (Int.castRingHom ℚ)).eval (-(t : ℚ) / 4)) hR
    simp only [Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_mul, Polynomial.map_one,
      Polynomial.map_ofNat, Polynomial.map_X, Polynomial.eval_sub, Polynomial.eval_pow,
      Polynomial.eval_mul, Polynomial.eval_one, Polynomial.eval_ofNat, Polynomial.eval_X] at hev
    have h1t : (1 : ℚ) - 4 * (-(t : ℚ) / 4) = 1 + (t : ℚ) := by ring
    rw [h1t] at hev
    push_cast
    rw [eval_padePStar_eq_rat t, eval_padeQStar_eq_rat h.le t, hcQ]
    have h4pow : ((4 : ℚ) ^ n1) ^ 2 = (4 : ℚ) ^ (n1 + n2 + 1) * (4 : ℚ) ^ (n1 - n2 - 1) := by
      rw [← pow_mul, ← pow_add]; congr 1; omega
    have htpow : (-(t : ℚ) / 4) ^ (n1 + n2 + 1) =
        (-1 : ℚ) ^ (n1 + n2 + 1) * (t : ℚ) ^ (n1 + n2 + 1) / (4 : ℚ) ^ (n1 + n2 + 1) := by
      rw [show -(t : ℚ) / 4 = (-1 : ℚ) * (t : ℚ) / 4 by ring, div_pow, mul_pow]
    have h4ne : (4 : ℚ) ^ (n1 + n2 + 1) ≠ 0 := by positivity
    calc ((4 : ℚ) ^ n1 * ((padeP n1 n2).map (Int.castRingHom ℚ)).eval (-(t : ℚ) / 4)) ^ 2 -
          (1 + (t : ℚ)) *
            ((4 : ℚ) ^ n1 * ((padeQ n1 n2).map (Int.castRingHom ℚ)).eval (-(t : ℚ) / 4)) ^ 2
        = ((4 : ℚ) ^ n1) ^ 2 *
            (((padeP n1 n2).map (Int.castRingHom ℚ)).eval (-(t : ℚ) / 4) ^ 2 -
              (1 + (t : ℚ)) *
                ((padeQ n1 n2).map (Int.castRingHom ℚ)).eval (-(t : ℚ) / 4) ^ 2) := by ring
      _ = ((4 : ℚ) ^ n1) ^ 2 * ((-(t : ℚ) / 4) ^ (n1 + n2 + 1) *
            (R.map (Int.castRingHom ℚ)).eval (-(t : ℚ) / 4)) := by rw [hev]
      _ = (t : ℚ) ^ (n1 + n2 + 1) * ((-1 : ℚ) ^ (n1 + n2 + 1) * (4 : ℚ) ^ (n1 - n2 - 1) *
            (R.map (Int.castRingHom ℚ)).eval (-(t : ℚ) / 4)) := by
            rw [h4pow, htpow]; field_simp [h4ne]
  exact ⟨c, by exact_mod_cast hQeq⟩

/-- Constant-term congruence: `Q*_{n₁, n₂}(t) ≡ 4^{n₁} * C(n₁ + n₂, n₂) (mod t)`. -/
theorem padeQStar_sub_const_dvd {n1 n2 : ℕ} (t : ℤ) :
    t ∣ (padeQStar n1 n2).eval t - 4 ^ n1 * (Nat.choose (n1 + n2) n2 : ℤ) := by
  rw [padeQStar, eval_finset_sum]
  simp_rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
  rw [Finset.sum_range_succ',
    show padeQStarCoeff n1 n2 0 * t ^ 0 = 4 ^ n1 * (Nat.choose (n1 + n2) n2 : ℤ) by
      simp [padeQStarCoeff]; ring,
    add_sub_cancel_right]
  refine Finset.dvd_sum fun j _ => ?_
  exact dvd_mul_of_dvd_right (dvd_pow_self t (Nat.succ_ne_zero j)) _

/-- Uniform archimedean bound `|Q*_{3m, m}(t)| < 458^m * |t|^m` for `m ≥ 1`, `|t| ≥ 256`. -/
theorem natAbs_eval_padeQStar_three_mul_lt {m : ℕ} (hm : 1 ≤ m) {t : ℤ} (ht : 256 ≤ t.natAbs) :
    ((padeQStar (3 * m) m).eval t).natAbs < 458 ^ m * t.natAbs ^ m := by
  have hQ := abs_evalQ_rat_le hm (by omega : m ≤ 3 * m) (-(t : ℚ) / 4)
  have hmQ : (m : ℚ) ≠ 0 := by positivity
  rw [show 3 * m + m = 4 * m by omega,
    show 4 * ((3 * m : ℕ) : ℚ) / (((3 * m : ℕ) : ℚ) + (m : ℚ)) = 3 by push_cast; field_simp; ring,
    show |-(t : ℚ) / 4| = (t.natAbs : ℚ) / 4 by
      rw [abs_div, abs_neg, abs_of_pos (by norm_num : (0 : ℚ) < 4), ← Int.cast_abs,
        ← Int.natCast_natAbs, Int.cast_natCast]] at hQ
  have hchQ : (Nat.choose (4 * m) m : ℚ) ≤ (256 / 27 : ℚ) ^ m := by
    have hsum : ∑ k ∈ range (4 * m + 1), 1 ^ k * 3 ^ (4 * m - k) * Nat.choose (4 * m) k =
        4 ^ (4 * m) := by simpa using (add_pow (1 : ℕ) 3 (4 * m)).symm
    have hle := Finset.single_le_sum (f := fun k => 1 ^ k * 3 ^ (4 * m - k) * Nat.choose (4 * m) k)
      (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr (by omega : m < 4 * m + 1))
    rw [one_pow, one_mul, show 4 * m - m = 3 * m by omega, pow_mul 3 3 m, hsum,
      pow_mul 4 4 m] at hle
    rw [div_pow, le_div_iff₀ (by positivity), mul_comm]; exact_mod_cast hle
  have htQ : (256 : ℚ) ≤ (t.natAbs : ℚ) := by exact_mod_cast ht
  have hlin : 4 + 3 * (t.natAbs : ℚ) ≤ (193 / 64 : ℚ) * (t.natAbs : ℚ) := by linarith
  have hbase : (4096 / 27 : ℚ) * (193 / 64 : ℚ) < 458 := by norm_num
  have hQstar : (((padeQStar (3 * m) m).eval t).natAbs : ℚ) <
      (458 : ℚ) ^ m * (t.natAbs : ℚ) ^ m := by
    calc (((padeQStar (3 * m) m).eval t).natAbs : ℚ)
        = |(((padeQStar (3 * m) m).eval t : ℤ) : ℚ)| := by
            rw [← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast]
      _ = (4 : ℚ) ^ (3 * m) * |((padeQ (3 * m) m).map (Int.castRingHom ℚ)).eval (-(t : ℚ) / 4)| := by
            rw [eval_padeQStar_eq_rat (by omega : m ≤ 3 * m) t, abs_mul,
              abs_of_nonneg (by positivity : (0 : ℚ) ≤ (4 : ℚ) ^ (3 * m))]
      _ ≤ (4 : ℚ) ^ (3 * m) * ((Nat.choose (4 * m) m : ℚ) * (1 + 3 * ((t.natAbs : ℚ) / 4)) ^ m) :=
            mul_le_mul_of_nonneg_left hQ (by positivity)
      _ = ((16 : ℚ) ^ m * (Nat.choose (4 * m) m : ℚ)) * (4 + 3 * (t.natAbs : ℚ)) ^ m := by
            have h4eq : (4 : ℚ) ^ (3 * m) = (16 : ℚ) ^ m * (4 : ℚ) ^ m := by
              rw [show (16 : ℚ) = (4 : ℚ) ^ 2 by norm_num, ← pow_mul, ← pow_add]; congr 1; ring
            have hlin_pow : (4 : ℚ) ^ m * (1 + 3 * ((t.natAbs : ℚ) / 4)) ^ m =
                (4 + 3 * (t.natAbs : ℚ)) ^ m := by
              rw [← mul_pow]; congr 1; ring
            rw [h4eq]
            calc (16 : ℚ) ^ m * (4 : ℚ) ^ m *
                  ((Nat.choose (4 * m) m : ℚ) * (1 + 3 * ((t.natAbs : ℚ) / 4)) ^ m)
                = ((16 : ℚ) ^ m * (Nat.choose (4 * m) m : ℚ)) *
                  ((4 : ℚ) ^ m * (1 + 3 * ((t.natAbs : ℚ) / 4)) ^ m) := by ring
              _ = ((16 : ℚ) ^ m * (Nat.choose (4 * m) m : ℚ)) * (4 + 3 * (t.natAbs : ℚ)) ^ m := by
                  rw [hlin_pow]
      _ ≤ ((16 : ℚ) ^ m * (256 / 27 : ℚ) ^ m) * ((193 / 64 : ℚ) * (t.natAbs : ℚ)) ^ m :=
            mul_le_mul (mul_le_mul_of_nonneg_left hchQ (by positivity))
              (pow_le_pow_left₀ (by positivity) hlin m) (by positivity) (by positivity)
      _ = ((4096 / 27 : ℚ) * (193 / 64 : ℚ)) ^ m * (t.natAbs : ℚ) ^ m := by
            rw [← mul_pow, mul_pow ((193 / 64 : ℚ)), ← mul_assoc, ← mul_pow]; norm_num
      _ < (458 : ℚ) ^ m * (t.natAbs : ℚ) ^ m :=
            mul_lt_mul_of_pos_right (pow_lt_pow_left₀ hbase (by positivity) (by omega)) (by positivity)
  exact_mod_cast hQstar

/-- Uniform archimedean bound `|P*_{3m, m}(t)| < 64 * 16^m * |t|^{3m}` for `m ≥ 1`, `|t| ≥ 256`. -/
theorem natAbs_eval_padePStar_three_mul_lt {m : ℕ} (hm : 1 ≤ m) {t : ℤ} (ht : 256 ≤ t.natAbs) :
    ((padePStar (3 * m) m).eval t).natAbs < 64 * 16 ^ m * t.natAbs ^ (3 * m) := by
  have hsum_le : ((padePStar (3 * m) m).eval t).natAbs ≤
      ∑ k ∈ range (3 * m + 1),
        (halfPoch (2 * (m : ℤ) + 1) k).natAbs * Nat.choose (4 * m - k) m *
          4 ^ (3 * m - k) * t.natAbs ^ k := by
    rw [padePStar, eval_finset_sum]
    refine (Int.natAbs_sum_le _ _).trans (Finset.sum_le_sum fun k hk => ?_)
    have hk_le : k ≤ 3 * m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X,
      Int.natAbs_mul, Int.natAbs_pow, padePStarCoeff]
    rw [show (4 : ℤ).natAbs = 4 by norm_num, Int.natAbs_natCast,
      show 3 * m + m - k = 4 * m - k by omega,
      ← Nat.choose_symm (by omega : 3 * m - k ≤ 4 * m - k),
      show 4 * m - k - (3 * m - k) = m by omega]
  have h3m_lt : 3 * m + 1 < 2 ^ (m + 2) := by
    have hm2 : m < 2 ^ m := m.lt_two_pow_self
    rw [pow_add, show 2 ^ 2 = 4 by norm_num]; omega
  have hterm (k : ℕ) (hk : k ∈ range (3 * m + 1)) :
      (3 * m + 1) * ((halfPoch (2 * (m : ℤ) + 1) k).natAbs * Nat.choose (4 * m - k) m *
        4 ^ (3 * m - k) * t.natAbs ^ k) < 64 * 16 ^ m * t.natAbs ^ (3 * m) := by
    have hk_le : k ≤ 3 * m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    set Tk := (halfPoch (2 * (m : ℤ) + 1) k).natAbs * Nat.choose (4 * m - k) m *
      4 ^ (3 * m - k) * t.natAbs ^ k
    by_cases hkm : k ≤ m
    · have hp : (halfPoch (2 * (m : ℤ) + 1) k).natAbs ≤ 2 ^ (3 * m + 1) :=
        (halfPoch_natAbs_le_of_le (by omega)).trans <|
          (Nat.mul_le_mul (Nat.pow_le_pow_right (by norm_num) hkm)
            (choose_le_two_pow (m + 1) k)).trans_eq
            (by rw [show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_mul, ← pow_add]; congr 1; omega)
      have hch := (choose_le_two_pow (4 * m - k) m).trans
        (Nat.pow_le_pow_right (by norm_num) (by omega : 4 * m - k ≤ 4 * m))
      have hpow_fac : 64 ^ (2 * m) * (4 ^ (3 * m - k) * t.natAbs ^ k) ≤ t.natAbs ^ (3 * m) := by
        calc 64 ^ (2 * m) * (4 ^ (3 * m - k) * t.natAbs ^ k)
            ≤ 64 ^ (3 * m - k) * (4 ^ (3 * m - k) * t.natAbs ^ k) :=
              Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by norm_num) (by omega))
          _ = 256 ^ (3 * m - k) * t.natAbs ^ k := by
              rw [← mul_assoc, ← mul_pow]; norm_num
          _ ≤ t.natAbs ^ (3 * m - k) * t.natAbs ^ k :=
              Nat.mul_le_mul_right _ (Nat.pow_le_pow_left ht _)
          _ = t.natAbs ^ (3 * m) := by rw [← pow_add, Nat.sub_add_cancel hk_le]
      have hmain : 64 ^ (2 * m) * ((3 * m + 1) * Tk) <
          64 ^ (2 * m) * (64 * 16 ^ m * t.natAbs ^ (3 * m)) := by
        calc 64 ^ (2 * m) * ((3 * m + 1) * Tk)
            = (3 * m + 1) * ((halfPoch (2 * (m : ℤ) + 1) k).natAbs * Nat.choose (4 * m - k) m *
                (64 ^ (2 * m) * (4 ^ (3 * m - k) * t.natAbs ^ k))) := by dsimp [Tk]; ring
          _ < 2 ^ (m + 2) * (2 ^ (3 * m + 1) * 2 ^ (4 * m) * t.natAbs ^ (3 * m)) :=
              Nat.mul_lt_mul_of_lt_of_le h3m_lt
                (Nat.mul_le_mul (Nat.mul_le_mul hp hch) hpow_fac) (by positivity)
          _ = 2 ^ (8 * m + 3) * t.natAbs ^ (3 * m) := by
              rw [← mul_assoc (2 ^ (m + 2)), ← mul_assoc (2 ^ (m + 2)), ← pow_add, ← pow_add]
              congr 2; omega
          _ ≤ 2 ^ (16 * m + 6) * t.natAbs ^ (3 * m) :=
              Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by norm_num) (by omega))
          _ = 64 ^ (2 * m) * (64 * 16 ^ m * t.natAbs ^ (3 * m)) := by
              have h1 : 64 ^ (2 * m) * (64 * 16 ^ m) = 2 ^ (16 * m + 6) := by
                rw [show (64 : ℕ) = 2 ^ 6 by norm_num, show (16 : ℕ) = 2 ^ 4 by norm_num,
                  ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]
                congr 1; ring
              rw [← mul_assoc, h1]
      exact Nat.lt_of_mul_lt_mul_left hmain
    · by_cases hk2m : k ≤ 2 * m
      · have hp : (halfPoch (2 * (m : ℤ) + 1) k).natAbs ≤ 2 ^ (4 * m) :=
          ((Nat.le_mul_of_pos_right _ (Nat.choose_pos (by omega))).trans
            (halfPoch_natAbs_mul_choose_le (m := m) (k := k) (by omega))).trans
            ((Nat.pow_le_pow_right (by norm_num) hk2m).trans_eq
              (by rw [show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_mul]; congr 1; omega))
        have hch := (choose_le_two_pow (4 * m - k) m).trans
          (Nat.pow_le_pow_right (by norm_num) (by omega : 4 * m - k ≤ 3 * m))
        have hpow_fac : 64 ^ m * (4 ^ (3 * m - k) * t.natAbs ^ k) ≤ t.natAbs ^ (3 * m) := by
          calc 64 ^ m * (4 ^ (3 * m - k) * t.natAbs ^ k)
              ≤ 64 ^ (3 * m - k) * (4 ^ (3 * m - k) * t.natAbs ^ k) :=
                Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by norm_num) (by omega))
            _ = 256 ^ (3 * m - k) * t.natAbs ^ k := by rw [← mul_assoc, ← mul_pow]; norm_num
            _ ≤ t.natAbs ^ (3 * m - k) * t.natAbs ^ k :=
                Nat.mul_le_mul_right _ (Nat.pow_le_pow_left ht _)
            _ = t.natAbs ^ (3 * m) := by rw [← pow_add, Nat.sub_add_cancel hk_le]
        have hmain : 64 ^ m * ((3 * m + 1) * Tk) <
            64 ^ m * (64 * 16 ^ m * t.natAbs ^ (3 * m)) := by
          calc 64 ^ m * ((3 * m + 1) * Tk)
              = (3 * m + 1) * ((halfPoch (2 * (m : ℤ) + 1) k).natAbs * Nat.choose (4 * m - k) m *
                  (64 ^ m * (4 ^ (3 * m - k) * t.natAbs ^ k))) := by dsimp [Tk]; ring
            _ < 2 ^ (m + 2) * (2 ^ (4 * m) * 2 ^ (3 * m) * t.natAbs ^ (3 * m)) :=
                Nat.mul_lt_mul_of_lt_of_le h3m_lt
                  (Nat.mul_le_mul (Nat.mul_le_mul hp hch) hpow_fac) (by positivity)
            _ = 2 ^ (8 * m + 2) * t.natAbs ^ (3 * m) := by
                rw [← mul_assoc (2 ^ (m + 2)), ← mul_assoc (2 ^ (m + 2)), ← pow_add, ← pow_add]
                congr 2; omega
            _ ≤ 2 ^ (10 * m + 6) * t.natAbs ^ (3 * m) :=
                Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by norm_num) (by omega))
            _ = 64 ^ m * (64 * 16 ^ m * t.natAbs ^ (3 * m)) := by
                have h1 : 64 ^ m * (64 * 16 ^ m) = 2 ^ (10 * m + 6) := by
                  rw [show (64 : ℕ) = 2 ^ 6 by norm_num, show (16 : ℕ) = 2 ^ 4 by norm_num,
                    ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]
                  congr 1; ring
                rw [← mul_assoc, h1]
        exact Nat.lt_of_mul_lt_mul_left hmain
      · set j := 3 * m - k
        have hch_m1 : Nat.choose (3 * m) m ≤ Nat.choose (3 * m) (m + 1) := by
          have h1 := Nat.choose_succ_right_eq (3 * m) m
          refine Nat.le_of_mul_le_mul_right ?_ (Nat.succ_pos m)
          rw [h1, show 3 * m - m = 2 * m by omega]; exact Nat.mul_le_mul_left _ (by omega)
        have h27 : 27 ^ m * 4 ^ j * (halfPoch (2 * (m : ℤ) + 1) k).natAbs ≤
            (3 * m + 1) * 256 ^ m * 2 ^ j := by
          have hlow : 27 ^ m ≤ (3 * m + 1) * 4 ^ m * (2 ^ j * Nat.choose k (m + 1)) :=
            (twenty_seven_pow_le_choose_three_mul m).trans <| Nat.mul_le_mul_left _ <|
              hch_m1.trans ((show k = 3 * m - j by omega) ▸
                choose_three_mul_le_two_pow_mul j (by omega))
          have hp := halfPoch_natAbs_mul_choose_le (m := m) (k := k) (by omega)
          have h4jk : 4 ^ j * 4 ^ k = 64 ^ m := by
            rw [← pow_add, show j + k = 3 * m by omega, pow_mul, show 4 ^ 3 = 64 by norm_num]
          calc 27 ^ m * 4 ^ j * (halfPoch (2 * (m : ℤ) + 1) k).natAbs
              ≤ ((3 * m + 1) * 4 ^ m * (2 ^ j * Nat.choose k (m + 1))) *
                  4 ^ j * (halfPoch (2 * (m : ℤ) + 1) k).natAbs :=
                Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hlow)
            _ = (3 * m + 1) * 4 ^ m * 2 ^ j * 4 ^ j *
                  ((halfPoch (2 * (m : ℤ) + 1) k).natAbs * Nat.choose k (m + 1)) := by ring
            _ ≤ (3 * m + 1) * 4 ^ m * 2 ^ j * 4 ^ j * 4 ^ k := Nat.mul_le_mul_left _ hp
            _ = (3 * m + 1) * 256 ^ m * 2 ^ j := by
                rw [show (3 * m + 1) * 4 ^ m * 2 ^ j * 4 ^ j * 4 ^ k =
                  (3 * m + 1) * (4 ^ m * (4 ^ j * 4 ^ k)) * 2 ^ j by ring, h4jk, ← mul_pow,
                  show 4 * 64 = 256 by norm_num]
        have h7 : 7 ^ m * Nat.choose (4 * m - k) m ≤ 8 ^ m * 8 ^ j := by
          rw [show 4 * m - k = m + j by omega]
          have hsum : ∑ i ∈ range (m + j + 1), 7 ^ i * 1 ^ (m + j - i) * Nat.choose (m + j) i =
              8 ^ (m + j) := by simpa using (add_pow (7 : ℕ) 1 (m + j)).symm
          have hle := Finset.single_le_sum
            (f := fun i => 7 ^ i * 1 ^ (m + j - i) * Nat.choose (m + j) i)
            (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr (by omega : m < m + j + 1))
          rwa [one_pow, mul_one, hsum, pow_add] at hle
        have h64 : 64 ^ j * (4 ^ j * t.natAbs ^ k) ≤ t.natAbs ^ (3 * m) := by
          calc 64 ^ j * (4 ^ j * t.natAbs ^ k)
              = 256 ^ j * t.natAbs ^ k := by rw [← mul_assoc, ← mul_pow]; norm_num
            _ ≤ t.natAbs ^ j * t.natAbs ^ k := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left ht j)
            _ = t.natAbs ^ (3 * m) := by rw [← pow_add, show j + k = 3 * m by omega]
        have hcomb : (189 ^ m * 256 ^ j) * ((3 * m + 1) * Tk) ≤
            (189 ^ m * 256 ^ j) * ((3 * m + 1) ^ 2 * 11 ^ m * t.natAbs ^ (3 * m)) := by
          have hprod := Nat.mul_le_mul (Nat.mul_le_mul h27 h7) h64
          have h2048 : 2048 ^ m * 16 ^ j ≤ (11 * 189) ^ m * 256 ^ j :=
            Nat.mul_le_mul (Nat.pow_le_pow_left (by norm_num) m)
              (Nat.pow_le_pow_left (by norm_num) j)
          calc (189 ^ m * 256 ^ j) * ((3 * m + 1) * Tk)
              = (3 * m + 1) * ((27 ^ m * 4 ^ j * (halfPoch (2 * (m : ℤ) + 1) k).natAbs) *
                  (7 ^ m * Nat.choose (4 * m - k) m) * (64 ^ j * (4 ^ j * t.natAbs ^ k))) := by
                dsimp [Tk]
                rw [show (189 : ℕ) ^ m = 27 ^ m * 7 ^ m by rw [← mul_pow]; norm_num,
                  show (256 : ℕ) ^ j = 4 ^ j * 64 ^ j by rw [← mul_pow]; norm_num]; ring
            _ ≤ (3 * m + 1) * (((3 * m + 1) * 256 ^ m * 2 ^ j) *
                  (8 ^ m * 8 ^ j) * t.natAbs ^ (3 * m)) := Nat.mul_le_mul_left _ hprod
            _ = (3 * m + 1) ^ 2 * (2048 ^ m * 16 ^ j) * t.natAbs ^ (3 * m) := by
                rw [show (2048 : ℕ) ^ m = 256 ^ m * 8 ^ m by rw [← mul_pow]; norm_num,
                  show (16 : ℕ) ^ j = 2 ^ j * 8 ^ j by rw [← mul_pow]; norm_num]; ring
            _ ≤ (189 ^ m * 256 ^ j) * ((3 * m + 1) ^ 2 * 11 ^ m * t.natAbs ^ (3 * m)) := by
                refine (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ h2048)).trans_eq ?_
                rw [mul_pow]; ring
        refine (Nat.le_of_mul_le_mul_left hcomb (by positivity)).trans_lt ?_
        exact Nat.mul_lt_mul_of_pos_right (sq_three_mul_add_one_eleven_pow_lt m) (by positivity)
  refine hsum_le.trans_lt (Nat.lt_of_mul_lt_mul_left (a := 3 * m + 1) ?_)
  rw [Finset.mul_sum]
  exact (Finset.sum_lt_sum_of_nonempty (Finset.nonempty_range_iff.mpr (by omega)) hterm).trans_eq
    (by simp [Finset.sum_const])

/-! ### Part 5: Odd-Prime `p`-Adic Valuation Control for `C(4m, m)` -/

private lemma factorization_prime_factorial_prime_mul {p : ℕ} (hp : p.Prime) :
    ∀ n : ℕ, (Nat.factorial (p * n)).factorization p = n + (Nat.factorial n).factorization p
  | 0 => by simp
  | n + 1 => by
      have hblock : ∀ r : ℕ, 1 ≤ r → r < p → (p * n + r).factorization p = 0 := by
        intro r hr1 hrp
        refine Nat.factorization_eq_zero_of_not_dvd fun ⟨q, hq⟩ => ?_
        have hpr : p ∣ r := ⟨q - n, by rw [Nat.mul_sub]; omega⟩
        have := Nat.le_of_dvd hr1 hpr
        omega
      have hprod_eq : (Nat.factorial (p * (n + 1))).factorization p =
          (p * (n + 1)).factorization p + (Nat.factorial (p * n)).factorization p := by
        have hstep : ∀ s : ℕ, s < p →
            (Nat.factorial (p * n + s)).factorization p = (Nat.factorial (p * n)).factorization p := by
          intro s hs
          induction s with
          | zero => simp
          | succ s ih =>
              have hfac : Nat.factorial (p * n + (s + 1)) =
                  (p * n + (s + 1)) * Nat.factorial (p * n + s) := by
                rw [show p * n + (s + 1) = (p * n + s) + 1 by omega, Nat.factorial_succ]
              rw [hfac, Nat.factorization_mul (by omega) (Nat.factorial_ne_zero _),
                Finsupp.coe_add, Pi.add_apply, hblock (s + 1) (by omega) hs, zero_add, ih (by omega)]
        have htop : Nat.factorial (p * (n + 1)) =
            (p * (n + 1)) * Nat.factorial (p * n + (p - 1)) := by
          have hp1 : 1 ≤ p := hp.one_lt.le
          rw [show p * (n + 1) = (p * n + (p - 1)) + 1 by rw [mul_add, mul_one]; omega, Nat.factorial_succ]
        rw [htop, Nat.factorization_mul (mul_ne_zero hp.ne_zero (Nat.succ_ne_zero n)) (Nat.factorial_ne_zero _),
          Finsupp.coe_add, Pi.add_apply, hstep (p - 1) (by have := hp.one_lt; omega)]
      rw [hprod_eq, Nat.factorization_mul hp.ne_zero (Nat.succ_ne_zero n),
        Finsupp.coe_add, Pi.add_apply, hp.factorization_self,
        factorization_prime_factorial_prime_mul hp n,
        Nat.factorial_succ, Nat.factorization_mul (Nat.succ_ne_zero n) (Nat.factorial_ne_zero n),
        Finsupp.coe_add, Pi.add_apply]
      omega

private lemma factorization_prime_choose_prime_mul {p n k : ℕ} (hp : p.Prime) (hk : k ≤ n) :
    (Nat.choose (p * n) (p * k)).factorization p = (Nat.choose n k).factorization p := by
  have hp1 := congrArg (fun x => x.factorization p)
    (Nat.choose_mul_factorial_mul_factorial (Nat.mul_le_mul_left p hk))
  have hp2 := congrArg (fun x => x.factorization p)
    (Nat.choose_mul_factorial_mul_factorial hk)
  have hne1 : Nat.choose (p * n) (p * k) * (p * k).factorial ≠ 0 :=
    mul_ne_zero (Nat.choose_pos (Nat.mul_le_mul_left p hk)).ne' (Nat.factorial_ne_zero _)
  rw [Nat.factorization_mul hne1 (Nat.factorial_ne_zero _), Finsupp.coe_add, Pi.add_apply,
    Nat.factorization_mul (Nat.choose_pos (Nat.mul_le_mul_left p hk)).ne' (Nat.factorial_ne_zero _),
    Finsupp.coe_add, Pi.add_apply, show p * n - p * k = p * (n - k) by rw [Nat.mul_sub],
    factorization_prime_factorial_prime_mul hp, factorization_prime_factorial_prime_mul hp,
    factorization_prime_factorial_prime_mul hp] at hp1
  rw [Nat.factorization_mul (mul_ne_zero (Nat.choose_pos hk).ne' (Nat.factorial_ne_zero _))
      (Nat.factorial_ne_zero _), Finsupp.coe_add, Pi.add_apply,
    Nat.factorization_mul (Nat.choose_pos hk).ne' (Nat.factorial_ne_zero _),
    Finsupp.coe_add, Pi.add_apply] at hp2
  omega

theorem factorization_prime_choose_prime_pow_mul {p : ℕ} (hp : p.Prime) :
    ∀ r A B : ℕ, B ≤ A →
      (Nat.choose (p ^ r * A) (p ^ r * B)).factorization p = (Nat.choose A B).factorization p
  | 0, _, _, _ => by simp
  | r + 1, A, B, hBA => by
      rw [pow_succ', mul_assoc, mul_assoc,
        factorization_prime_choose_prime_mul hp (Nat.mul_le_mul_left _ hBA),
        factorization_prime_choose_prime_pow_mul hp r A B hBA]

/-- For every odd prime `p ≥ 3` and every `M ≥ 1`, there exists `m` with
`M ≤ m`, `16 * m ≤ 17 * M`, and `v_p(C(4m, m)) ≤ 4`. -/
theorem exists_pade_param_odd_prime {p M : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p) (hM : 1 ≤ M) :
    ∃ m : ℕ, M ≤ m ∧ 16 * m ≤ 17 * M ∧ (Nat.choose (4 * m) m).factorization p ≤ 4 := by
  have hval_le4 : ∀ c : ℕ, 1 ≤ c → c ≤ 16 * p → (Nat.choose (4 * c) c).factorization p ≤ 4 := by
    intro c hc1 hcp
    by_contra h
    push Not at h
    have h5 : 5 ≤ (Nat.choose (4 * c) c).factorization p := h
    have hpow_le : p ^ 5 ≤ 4 * c :=
      (Nat.pow_le_pow_right hp.pos h5).trans (Nat.pow_factorization_choose_le (by omega))
    have h64p_lt : 64 * p < p ^ 5 := by
      have hp4 : 81 ≤ p ^ 4 := by
        calc 81 = 3 ^ 4 := by norm_num
          _ ≤ p ^ 4 := Nat.pow_le_pow_left hp3 4
      rw [pow_succ]
      nlinarith
    omega
  by_cases hsmall : M ≤ 16 * p
  · exact ⟨M, le_rfl, by omega, hval_le4 M hM hsmall⟩
  · push Not at hsmall
    let Q := M / 16
    have hQ_ge : p ≤ Q := by dsimp [Q]; omega
    let r : ℕ := Nat.log p Q
    have hr_pos : 1 ≤ r := Nat.le_log_of_pow_le hp.one_lt (by simpa using hQ_ge)
    have hpr_le : 16 * p ^ r ≤ M := by
      have : p ^ r ≤ Q := Nat.pow_log_le_self p (by omega : Q ≠ 0)
      dsimp [Q] at this
      omega
    have hM_lt : M < 16 * p ^ (r + 1) := by
      have : Q < p ^ (r + 1) := Nat.lt_pow_succ_log_self hp.one_lt Q
      dsimp [Q] at this
      omega
    let pr : ℕ := p ^ r
    have hpr_pos : 0 < pr := pow_pos hp.pos r
    let c : ℕ := (M + pr - 1) / pr
    have hc_ge : 16 ≤ c := by
      apply Nat.le_div_iff_mul_le hpr_pos |>.mpr
      dsimp [pr] at hpr_le ⊢
      omega
    have hc_le : c ≤ 16 * p := by
      have hnum_lt : M + pr - 1 < (16 * p + 1) * pr := by
        have h1 : 16 * p * pr = 16 * p ^ (r + 1) := by dsimp [pr]; rw [pow_succ]; ring
        have h2 : M < 16 * p * pr := by linarith
        rw [add_mul, one_mul]; omega
      have hlt : c < 16 * p + 1 :=
        (Nat.div_lt_iff_lt_mul hpr_pos).mpr hnum_lt
      omega
    let m : ℕ := c * pr
    have hM_le_m : M ≤ m := by
      have hmod := Nat.div_add_mod (M + pr - 1) pr
      have hrem : (M + pr - 1) % pr < pr := Nat.mod_lt _ hpr_pos
      have hcomm : (M + pr - 1) / pr * pr = pr * ((M + pr - 1) / pr) := mul_comm _ _
      dsimp [m, c]
      omega
    have hm_lt : m < M + pr := by
      have hle : c * pr ≤ M + pr - 1 := Nat.div_mul_le_self _ _
      dsimp [m]
      omega
    have h16m : 16 * m ≤ 17 * M := by dsimp [pr] at hm_lt; omega
    have hval : (Nat.choose (4 * m) m).factorization p ≤ 4 := by
      have hrw : Nat.choose (4 * m) m = Nat.choose (p ^ r * (4 * c)) (p ^ r * c) := by
        congr 1 <;> (dsimp [m, pr]; ring)
      rw [hrw, factorization_prime_choose_prime_pow_mul hp r (4 * c) c (by omega)]
      exact hval_le4 c (by omega) hc_le
    exact ⟨m, hM_le_m, h16m, hval⟩

end HalfPadeCore

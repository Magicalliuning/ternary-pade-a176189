module

import HalfPadeCore
public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Data.Finset.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.Factorization.PrimePow
import Mathlib.NumberTheory.Zsqrtd.Basic
import Mathlib.RingTheory.Int.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Pure Classical `p`-Adic Half-Integer Padé Elimination for Base-3 and Base-9 Squares

Proves all six theorems declared in `Challenge.lean` purely classically in Mathlib
(ZERO `OAI`, ZERO `TauCeti`, ZERO `abc`, ZERO `megatheorem`, ZERO `MirrorDigits`).
-/

@[expose] public section

def pellPadeA (m : ℕ) (z : ℤ) : ℤ :=
  ∑ j ∈ Finset.range (m + 1), (Nat.choose (2 * m + 1) (2 * j) : ℤ) * (1 + z) ^ j

def pellPadeB (m : ℕ) (z : ℤ) : ℤ :=
  ∑ j ∈ Finset.range (m + 1), (Nat.choose (2 * m + 1) (2 * j + 1) : ℤ) * (1 + z) ^ j

namespace TernaryPadeA176189

section Helpers

open HalfPadeCore

private lemma int_dvd_of_prime_pow_dvd_sq {p k : ℕ} (hp : p.Prime) {x : ℤ}
    (hx : (p : ℤ) ^ (2 * k) ∣ x ^ 2) : (p : ℤ) ^ k ∣ x := by
  by_cases hx0 : x = 0
  · subst hx0; exact dvd_zero _
  · have hnat : p ^ (2 * k) ∣ x.natAbs ^ 2 :=
      Int.natCast_dvd_natCast.mp (by push_cast; rwa [sq_abs])
    have hle := (hp.pow_dvd_iff_le_factorization
      (pow_ne_zero 2 (Int.natAbs_ne_zero.mpr hx0))).mp hnat
    rw [Nat.factorization_pow, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul] at hle
    exact Int.natCast_dvd.mpr
      ((hp.pow_dvd_iff_le_factorization (Int.natAbs_ne_zero.mpr hx0)).mpr (by omega))

private lemma prime_not_dvd_of_sq_sub_one {p : ℕ} (hp : p.Prime) {d : ℕ}
    (hd : (p : ℤ) ∣ (d : ℤ) ^ 2 - 1) : ¬ (p : ℤ) ∣ (d : ℤ) := by
  intro hpd
  have h1 : (p : ℤ) ∣ (1 : ℤ) := by
    have hsq : (p : ℤ) ∣ (d : ℤ) ^ 2 := dvd_pow hpd (by norm_num)
    simpa using dvd_sub hsq hd
  have : p ∣ 1 := Int.natCast_dvd_natCast.mp h1
  exact hp.not_dvd_one this

private lemma odd_prime_pow_dvd_left_or_right {p a : ℕ} (hp : p.Prime) {X Y : ℤ}
    (hdvd : (p : ℤ) ^ a ∣ X * Y) (hdiff : ¬ (p : ℤ) ∣ Y - X) :
    (p : ℤ) ^ a ∣ X ∨ (p : ℤ) ^ a ∣ Y := by
  have hpZ : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  by_cases hX : (p : ℤ) ∣ X
  · have hY : ¬ (p : ℤ) ∣ Y := fun hY => hdiff (dvd_sub hY hX)
    left
    have hcop : IsCoprime ((p : ℤ) ^ a) Y :=
      (hpZ.coprime_iff_not_dvd.mpr hY).pow_left
    exact hcop.dvd_of_dvd_mul_right hdvd
  · right
    have hcop : IsCoprime ((p : ℤ) ^ a) X :=
      (hpZ.coprime_iff_not_dvd.mpr hX).pow_left
    exact hcop.dvd_of_dvd_mul_left hdvd

/-- Generalized odd-prime `p`-adic Padé elimination for `d^2 ≡ 1 + t (mod p^E)` with exact
valuation `v_p(d^2 - (1 + t)) = E`. -/
private theorem odd_prime_cong_sq_elim_of_pade_bounds
    {p E d v0 : ℕ} {t u P0 Q0 : ℤ}
    (hp : p.Prime) (hp3 : 3 ≤ p) (hE : 1 ≤ E)
    (heq : (d : ℤ) ^ 2 - (1 + t) = (p : ℤ) ^ E * u)
    (hu_ndvd : ¬ (p : ℤ) ∣ u)
    (ht_dvd : (p : ℤ) ∣ t)
    (hQ_dvd : (p : ℤ) ^ v0 ∣ Q0) (hQ_ndvd : ¬ (p : ℤ) ^ (v0 + 1) ∣ Q0)
    (hR_dvd : (p : ℤ) ^ (E + 2 * v0 + 1) ∣ P0 ^ 2 - (1 + t) * Q0 ^ 2)
    (hsum : P0.natAbs + d * Q0.natAbs < p ^ (E + v0)) : False := by
  have hpZ : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  have hd_ndvd : ¬ (p : ℤ) ∣ (d : ℤ) := by
    refine prime_not_dvd_of_sq_sub_one hp ?_
    have h1 : (p : ℤ) ∣ (d : ℤ) ^ 2 - (1 + t) :=
      heq ▸ dvd_mul_of_dvd_left (dvd_pow_self (p : ℤ) (by omega)) u
    simpa [sub_eq_add_neg, add_assoc] using dvd_add h1 ht_dvd
  set R0 : ℤ := P0 ^ 2 - (1 + t) * Q0 ^ 2
  have hprod : (P0 - (d : ℤ) * Q0) * (P0 + (d : ℤ) * Q0) = R0 - (p : ℤ) ^ E * u * Q0 ^ 2 := by
    dsimp only [R0]; linear_combination -Q0 ^ 2 * heq
  have hP0_dvd : (p : ℤ) ^ v0 ∣ P0 := by
    refine int_dvd_of_prime_pow_dvd_sq hp ?_
    have hR2 : (p : ℤ) ^ (2 * v0) ∣ R0 :=
      dvd_trans (pow_dvd_pow (p : ℤ) (by omega : 2 * v0 ≤ E + 2 * v0 + 1)) hR_dvd
    have hQ2 : (p : ℤ) ^ (2 * v0) ∣ (1 + t) * Q0 ^ 2 := by
      rw [show (p : ℤ) ^ (2 * v0) = ((p : ℤ) ^ v0) ^ 2 by rw [← pow_mul, mul_comm v0 2]]
      exact dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd hQ_dvd 2) _
    simpa [R0] using dvd_add hR2 hQ2
  obtain ⟨P', hP'⟩ := hP0_dvd
  obtain ⟨Q', hQ'⟩ := hQ_dvd
  have hQ'_ndvd : ¬ (p : ℤ) ∣ Q' := fun ⟨q, hq⟩ => hQ_ndvd ⟨q, by rw [hQ', hq, pow_succ']; ring⟩
  set A' : ℤ := P' - (d : ℤ) * Q'
  set B' : ℤ := P' + (d : ℤ) * Q'
  have hA_eq : P0 - (d : ℤ) * Q0 = (p : ℤ) ^ v0 * A' := by rw [hP', hQ']; dsimp only [A']; ring
  have hB_eq : P0 + (d : ℤ) * Q0 = (p : ℤ) ^ v0 * B' := by rw [hP', hQ']; dsimp only [B']; ring
  have hprod_AB : (p : ℤ) ^ (2 * v0) * (A' * B') =
      R0 - (p : ℤ) ^ E * u * ((p : ℤ) ^ (2 * v0) * Q' ^ 2) := by
    have hQ2_eq : Q0 ^ 2 = (p : ℤ) ^ (2 * v0) * Q' ^ 2 := by
      rw [hQ', mul_pow, ← pow_mul, mul_comm v0 2]
    rw [← hQ2_eq, ← hprod, hA_eq, hB_eq,
      show ((p : ℤ) ^ v0 * A') * ((p : ℤ) ^ v0 * B') = ((p : ℤ) ^ v0) ^ 2 * (A' * B') by ring,
      ← pow_mul, mul_comm v0 2]
  rcases hR_dvd with ⟨cR, hcR⟩
  rw [show E + 2 * v0 + 1 = 2 * v0 + (E + 1) by omega, pow_add] at hcR
  have hAB_eq : A' * B' = (p : ℤ) ^ E * ((p : ℤ) * cR - u * Q' ^ 2) :=
    mul_left_cancel₀ (by positivity : (p : ℤ) ^ (2 * v0) ≠ 0)
      (by rw [hprod_AB, hcR, pow_succ]; ring)
  have hAB_dvd : (p : ℤ) ^ E ∣ A' * B' := ⟨(p : ℤ) * cR - u * Q' ^ 2, hAB_eq⟩
  have hAB_ndvd : ¬ (p : ℤ) ^ (E + 1) ∣ A' * B' := fun ⟨cAB, hcAB⟩ => by
    have hq : u * Q' ^ 2 = (p : ℤ) * (cR - cAB) :=
      mul_left_cancel₀ (by positivity : (p : ℤ) ^ E ≠ 0)
        (by rw [pow_succ' (p : ℤ) E] at hcAB; linarith [hAB_eq])
    have hp_div : (p : ℤ) ∣ u * Q' ^ 2 := ⟨cR - cAB, hq⟩
    rcases hpZ.dvd_or_dvd hp_div with hpu | hpQ2
    · exact hu_ndvd hpu
    · exact hQ'_ndvd (hpZ.dvd_of_dvd_pow hpQ2)
  have hAB_ne : A' * B' ≠ 0 := fun h0 => hAB_ndvd (h0 ▸ dvd_zero _)
  have hdiff_ndvd : ¬ (p : ℤ) ∣ B' - A' := by
    intro hdiv
    have hBA : B' - A' = 2 * (d : ℤ) * Q' := by dsimp [A', B']; ring
    rw [hBA] at hdiv
    have hp_not_2 : ¬ (p : ℤ) ∣ (2 : ℤ) := by
      intro h2
      have : p ∣ 2 := Int.natCast_dvd_natCast.mp h2
      have := Nat.le_of_dvd (by norm_num) this
      omega
    rcases hpZ.dvd_or_dvd hdiv with h2d | hq'
    · rcases hpZ.dvd_or_dvd h2d with h2 | hd'
      · exact hp_not_2 h2
      · exact hd_ndvd hd'
    · exact hQ'_ndvd hq'
  have hobs (X W : ℤ) (hX_ne : X ≠ 0) (hX_dvd : (p : ℤ) ^ E ∣ X)
      (hW : W = (p : ℤ) ^ v0 * X) (hW_lt : W.natAbs < p ^ (E + v0)) : False := by
    have hX_ge : p ^ E ≤ X.natAbs :=
      Nat.le_of_dvd (Int.natAbs_pos.mpr hX_ne) (Int.natCast_dvd.mp (by simpa using hX_dvd))
    have hW_ge : p ^ (E + v0) ≤ W.natAbs := by
      rw [hW, Int.natAbs_mul, show ((p : ℤ) ^ v0).natAbs = p ^ v0 by simp,
        show E + v0 = v0 + E by omega, pow_add]
      exact Nat.mul_le_mul_left _ hX_ge
    omega
  have hsum_eq : P0.natAbs + ((d : ℤ) * Q0).natAbs < p ^ (E + v0) := by
    simpa [Int.natAbs_mul, Int.natAbs_natCast] using hsum
  rcases odd_prime_pow_dvd_left_or_right hp hAB_dvd hdiff_ndvd with hA_dvd | hB_dvd
  · exact hobs A' _ (left_ne_zero_of_mul hAB_ne) hA_dvd hA_eq
      ((Int.natAbs_sub_le _ _).trans_lt hsum_eq)
  · exact hobs B' _ (right_ne_zero_of_mul hAB_ne) hB_dvd hB_eq
      ((Int.natAbs_add_le _ _).trans_lt hsum_eq)

private lemma padeQStar_val_exact {p m : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p)
    {t : ℤ} {e : ℕ} (ht_dvd : (p : ℤ) ^ e ∣ t)
    (hv_lt : (Nat.choose (4 * m) m).factorization p < e) :
    let v0 := (Nat.choose (4 * m) m).factorization p
    (p : ℤ) ^ v0 ∣ (padeQStar (3 * m) m).eval t ∧
    ¬ (p : ℤ) ^ (v0 + 1) ∣ (padeQStar (3 * m) m).eval t := by
  intro v0
  have hconst := padeQStar_sub_const_dvd (n1 := 3 * m) (n2 := m) t
  rw [show 3 * m + m = 4 * m by omega] at hconst
  have hdiff_dvd : (p : ℤ) ^ e ∣
      (padeQStar (3 * m) m).eval t - 4 ^ (3 * m) * (Nat.choose (4 * m) m : ℤ) :=
    dvd_trans ht_dvd hconst
  have hch_pos : 0 < Nat.choose (4 * m) m := Nat.choose_pos (by omega)
  have hch_dvd : (p : ℤ) ^ v0 ∣ (Nat.choose (4 * m) m : ℤ) :=
    Int.natCast_dvd_natCast.mpr ((hp.pow_dvd_iff_le_factorization hch_pos.ne').mpr le_rfl)
  have hch_ndvd : ¬ (p : ℤ) ^ (v0 + 1) ∣ (Nat.choose (4 * m) m : ℤ) := by
    intro hd
    have hnat : p ^ (v0 + 1) ∣ Nat.choose (4 * m) m := Int.natCast_dvd_natCast.mp hd
    have := (hp.pow_dvd_iff_le_factorization hch_pos.ne').mp hnat
    omega
  have h4_ndvd : ¬ (p : ℤ) ∣ (4 : ℤ) ^ (3 * m) := by
    intro h4
    have hpZ : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
    have h2 : (p : ℤ) ∣ (2 : ℤ) := by
      have : (4 : ℤ) = 2 ^ 2 := by norm_num
      rw [this] at h4
      exact hpZ.dvd_of_dvd_pow (hpZ.dvd_of_dvd_pow h4)
    have h2N : p ∣ 2 := by exact_mod_cast h2
    have := Nat.le_of_dvd (by norm_num) h2N
    omega
  refine ⟨?_, ?_⟩
  · have h1 := dvd_trans (pow_dvd_pow (p : ℤ) (by omega : v0 ≤ e)) hdiff_dvd
    have h2 := dvd_mul_of_dvd_right hch_dvd ((4 : ℤ) ^ (3 * m))
    simpa using dvd_add h1 h2
  · intro hQ1
    have h1 := dvd_trans (pow_dvd_pow (p : ℤ) (by omega : v0 + 1 ≤ e)) hdiff_dvd
    have h2 : (p : ℤ) ^ (v0 + 1) ∣ (4 : ℤ) ^ (3 * m) * (Nat.choose (4 * m) m : ℤ) := by
      simpa using dvd_sub hQ1 h1
    have hcop : IsCoprime ((p : ℤ) ^ (v0 + 1)) ((4 : ℤ) ^ (3 * m)) := by
      have hpZ : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
      have h4' : ¬ (p : ℤ) ∣ (4 : ℤ) := by
        intro h4
        have : (4 : ℤ) = 2 ^ 2 := by norm_num
        rw [this] at h4
        have h2 : p ∣ 2 := Int.natCast_dvd_natCast.mp (hpZ.dvd_of_dvd_pow h4)
        have := Nat.le_of_dvd (by norm_num) h2
        omega
      exact (hpZ.coprime_iff_not_dvd.mpr h4').pow
    exact hch_ndvd (hcop.dvd_of_dvd_mul_left h2)

end Helpers

theorem odd_prime_trinomial_sq_elim_of_pade_bounds
    {p a b z v0 : ℕ} {δ P0 Q0 : ℤ}
    (hp : p.Prime) (hp3 : 3 ≤ p) (hb : 1 ≤ b) (ha : b + 1 ≤ a)
    (_hδ : δ = 1 ∨ δ = -1)
    (heq : (z : ℤ) ^ 2 = (p : ℤ) ^ a + δ * (p : ℤ) ^ b + 1)
    (hQ_dvd : (p : ℤ) ^ v0 ∣ Q0) (hQ_ndvd : ¬ (p : ℤ) ^ (v0 + 1) ∣ Q0)
    (hR_dvd : (p : ℤ) ^ (a + 2 * v0 + 1) ∣ P0 ^ 2 - (1 + δ * (p : ℤ) ^ b) * Q0 ^ 2)
    (hsum : P0.natAbs + z * Q0.natAbs < p ^ (a + v0)) : False :=
  odd_prime_cong_sq_elim_of_pade_bounds hp hp3 (by omega)
    (t := δ * (p : ℤ) ^ b) (u := 1)
    (by linarith)
    (fun h => hp.not_dvd_one (Int.natCast_dvd_natCast.mp h))
    (dvd_mul_of_dvd_right (dvd_pow_self (p : ℤ) (by omega)) δ)
    hQ_dvd hQ_ndvd hR_dvd hsum

theorem odd_prime_trinomial_sq_pade_bound
    {p a b z : ℕ} {δ : ℤ}
    (hp : p.Prime) (hp3 : 3 ≤ p) (hb : 12 ≤ b)
    (hδ : δ = 1 ∨ δ = -1)
    (heq : (z : ℤ) ^ 2 = (p : ℤ) ^ a + δ * (p : ℤ) ^ b + 1) :
    a < 29 * b := by
  by_contra h
  push Not at h
  have ha29 : 29 * b ≤ a := h
  let M : ℕ := (a + 3 * b + 8) / (4 * b)
  have hM_pos : 1 ≤ M := (Nat.le_div_iff_mul_le (by omega)).mpr (by omega)
  obtain ⟨m, hm_ge, hm_le, hv0_le4⟩ := HalfPadeCore.exists_pade_param_odd_prime hp hp3 hM_pos
  have hm_pos : 1 ≤ m := hM_pos.trans hm_ge
  let v0 : ℕ := (Nat.choose (4 * m) m).factorization p
  have h4Mb_ge : a + 9 ≤ (4 * M + 1) * b := by
    have hmod := Nat.div_add_mod (a + 3 * b + 8) (4 * b)
    have hrem : (a + 3 * b + 8) % (4 * b) < 4 * b := Nat.mod_lt _ (by omega)
    have h1 : a + 3 * b + 8 < 4 * b * (M + 1) := by rw [mul_add, mul_one]; dsimp [M]; omega
    have h2 : 4 * b * (M + 1) = (4 * M + 4) * b := by ring
    linarith
  have h4mb_ge : a + 2 * v0 + 1 ≤ (4 * m + 1) * b := by
    have : (4 * M + 1) * b ≤ (4 * m + 1) * b := Nat.mul_le_mul_right b (by omega)
    omega
  have h64bm_le : 64 * b * m ≤ 17 * (a + 3 * b + 8) := by
    have h4Mb_le : 4 * b * M ≤ a + 3 * b + 8 := by rw [mul_comm]; exact Nat.div_mul_le_self _ _
    calc 64 * b * m = 4 * b * (16 * m) := by ring
      _ ≤ 4 * b * (17 * M) := Nat.mul_le_mul_left _ hm_le
      _ = 17 * (4 * b * M) := by ring
      _ ≤ 17 * (a + 3 * b + 8) := Nat.mul_le_mul_left _ h4Mb_le
  let t : ℤ := δ * (p : ℤ) ^ b
  have ht_natAbs : t.natAbs = p ^ b := by
    dsimp [t]
    rcases hδ with rfl | rfl <;> simp
  have ht_ge256 : 256 ≤ t.natAbs := by
    rw [ht_natAbs]
    calc 256 ≤ 3 ^ 12 := by norm_num
      _ ≤ p ^ 12 := Nat.pow_le_pow_left hp3 12
      _ ≤ p ^ b := Nat.pow_le_pow_right hp.pos hb
  have ht_dvd : (p : ℤ) ^ b ∣ t := dvd_mul_of_dvd_right (dvd_refl _) δ
  obtain ⟨hQ_dvd, hQ_ndvd⟩ := padeQStar_val_exact hp hp3 ht_dvd (by omega : v0 < b)
  let P0 : ℤ := (HalfPadeCore.padePStar (3 * m) m).eval t
  let Q0 : ℤ := (HalfPadeCore.padeQStar (3 * m) m).eval t
  have hR_dvd : (p : ℤ) ^ (a + 2 * v0 + 1) ∣ P0 ^ 2 - (1 + t) * Q0 ^ 2 := by
    have hd := HalfPadeCore.pow_dvd_eval_padeStar_rem (n1 := 3 * m) (n2 := m) (by omega) t
    rw [show 3 * m + m + 1 = 4 * m + 1 by omega] at hd
    have hpt : (p : ℤ) ^ ((4 * m + 1) * b) ∣ t ^ (4 * m + 1) := by
      rw [mul_comm, pow_mul]
      exact pow_dvd_pow_of_dvd ht_dvd _
    exact dvd_trans (pow_dvd_pow (p : ℤ) h4mb_ge) (dvd_trans hpt hd)
  -- Archimedean bound on P0: 2 * |P0| < p^a
  have hI_exp : 5 + (3 * b + 3) * m ≤ a := by
    have hquad : 17 * (3 * b + 3) * (a + 3 * b + 8) ≤ 64 * b * (a - 9) := by
      have hbZ : (12 : ℤ) ≤ b := by exact_mod_cast hb
      have haZ : 29 * (b : ℤ) ≤ a := by exact_mod_cast ha29
      zify [show 9 ≤ a by omega]
      nlinarith [mul_nonneg (show (0 : ℤ) ≤ 13 * b - 51 by linarith) (show (0 : ℤ) ≤ a - 29 * b by linarith),
        mul_nonneg (show (0 : ℤ) ≤ b - 12 by linarith) (show (0 : ℤ) ≤ 224 * b + 72 by linarith)]
    have hmul : 64 * b * ((3 * b + 3) * m) ≤ 64 * b * (a - 9) := by
      calc 64 * b * ((3 * b + 3) * m) = (3 * b + 3) * (64 * b * m) := by ring
        _ ≤ (3 * b + 3) * (17 * (a + 3 * b + 8)) := Nat.mul_le_mul_left _ h64bm_le
        _ = 17 * (3 * b + 3) * (a + 3 * b + 8) := by ring
        _ ≤ 64 * b * (a - 9) := hquad
    have := Nat.le_of_mul_le_mul_left hmul (by omega : 0 < 64 * b)
    omega
  have h2P_lt : 2 * P0.natAbs < p ^ (a + v0) := by
    have hP := HalfPadeCore.natAbs_eval_padePStar_three_mul_lt hm_pos ht_ge256
    rw [ht_natAbs] at hP
    have h128 : 128 < p ^ 5 := by
      calc 128 < 3 ^ 5 := by norm_num
        _ ≤ p ^ 5 := Nat.pow_le_pow_left hp3 5
    have h16 : 16 ≤ p ^ 3 := by
      calc 16 ≤ 3 ^ 3 := by norm_num
        _ ≤ p ^ 3 := Nat.pow_le_pow_left hp3 3
    calc 2 * P0.natAbs < 2 * (64 * 16 ^ m * (p ^ b) ^ (3 * m)) := Nat.mul_lt_mul_of_pos_left hP (by norm_num)
      _ = 128 * 16 ^ m * (p ^ b) ^ (3 * m) := by ring
      _ < p ^ 5 * (p ^ 3) ^ m * (p ^ b) ^ (3 * m) := by
          have h1 : 128 * 16 ^ m ≤ 128 * (p ^ 3) ^ m := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h16 m)
          have h2 : 128 * (p ^ 3) ^ m < p ^ 5 * (p ^ 3) ^ m := Nat.mul_lt_mul_of_pos_right h128 (by positivity)
          exact Nat.mul_lt_mul_of_pos_right (h1.trans_lt h2) (by positivity)
      _ = p ^ (5 + (3 * b + 3) * m) := by
          rw [← pow_mul, ← pow_mul, ← pow_add, ← pow_add]; congr 1; ring
      _ ≤ p ^ a := Nat.pow_le_pow_right hp.pos hI_exp
      _ ≤ p ^ (a + v0) := Nat.pow_le_pow_right hp.pos (by omega)
  -- Archimedean bound on z * Q0: 2 * z * |Q0| < p^a
  have hII_exp : 2 + 2 * (b + 6) * m ≤ a := by
    have hquad : 34 * (b + 6) * (a + 3 * b + 8) ≤ 64 * b * (a - 10) := by
      have hbZ : (12 : ℤ) ≤ b := by exact_mod_cast hb
      have haZ : 29 * (b : ℤ) ≤ a := by exact_mod_cast ha29
      zify [show 10 ≤ a by omega]
      nlinarith [mul_nonneg (show (0 : ℤ) ≤ 30 * b - 204 by linarith) (show (0 : ℤ) ≤ a - 29 * b by linarith),
        mul_nonneg (show (0 : ℤ) ≤ b - 12 by linarith) (show (0 : ℤ) ≤ 768 * b + 1776 by linarith)]
    have hmul : 64 * b * (2 * (b + 6) * m) ≤ 64 * b * (a - 10) := by
      calc 64 * b * (2 * (b + 6) * m) = 2 * (b + 6) * (64 * b * m) := by ring
        _ ≤ 2 * (b + 6) * (17 * (a + 3 * b + 8)) := Nat.mul_le_mul_left _ h64bm_le
        _ = 34 * (b + 6) * (a + 3 * b + 8) := by ring
        _ ≤ 64 * b * (a - 10) := hquad
    have := Nat.le_of_mul_le_mul_left hmul (by omega : 0 < 64 * b)
    omega
  have hz2_le : z ^ 2 < 2 * p ^ a := by
    have hpb_lt : (p : ℤ) ^ b < (p : ℤ) ^ a := pow_lt_pow_right₀ (by omega : (1 : ℤ) < p) (by omega)
    have hpb_ge1 : (1 : ℤ) ≤ (p : ℤ) ^ b := one_le_pow₀ (by omega : (1 : ℤ) ≤ p)
    have hpa_ge : 3 * (p : ℤ) ^ b ≤ (p : ℤ) ^ a := by
      have h1 : (p : ℤ) ^ (b + 1) ≤ (p : ℤ) ^ a := pow_le_pow_right₀ (by omega) (by omega)
      rw [pow_succ'] at h1
      have hp3Z : (3 : ℤ) ≤ p := by exact_mod_cast hp3
      nlinarith
    have hZ : (z : ℤ) ^ 2 < 2 * (p : ℤ) ^ a := by
      rw [heq]
      rcases hδ with rfl | rfl <;> linarith
    exact_mod_cast hZ
  have h2zQ_lt : 2 * (z * Q0.natAbs) < p ^ (a + v0) := by
    suffices 2 * z * Q0.natAbs < p ^ (a + v0) by linarith
    have hQ := HalfPadeCore.natAbs_eval_padeQStar_three_mul_lt hm_pos ht_ge256
    rw [ht_natAbs] at hQ
    have h458 : 458 ≤ p ^ 6 := by
      calc 458 ≤ 3 ^ 6 := by norm_num
        _ ≤ p ^ 6 := Nat.pow_le_pow_left hp3 6
    have h8 : 8 ≤ p ^ 2 := by
      calc 8 ≤ 3 ^ 2 := by norm_num
        _ ≤ p ^ 2 := Nat.pow_le_pow_left hp3 2
    have hsq : (2 * z * Q0.natAbs) ^ 2 < (p ^ (a + v0)) ^ 2 := by
      calc (2 * z * Q0.natAbs) ^ 2 = 4 * z ^ 2 * Q0.natAbs ^ 2 := by ring
        _ ≤ 4 * (2 * p ^ a) * (458 ^ m * (p ^ b) ^ m) ^ 2 := by
            have hz' : z ^ 2 ≤ 2 * p ^ a := hz2_le.le
            have hQ' : Q0.natAbs ^ 2 ≤ (458 ^ m * (p ^ b) ^ m) ^ 2 := Nat.pow_le_pow_left hQ.le 2
            -- Use strictness on `z ^ 2 < 2 * p ^ a`!
            exact Nat.mul_le_mul (Nat.mul_le_mul_left 4 hz') hQ'
        _ < 9 * p ^ a * ((p ^ 6) ^ m * (p ^ b) ^ m) ^ 2 := by
            have hQ' : (458 ^ m * (p ^ b) ^ m) ^ 2 ≤ ((p ^ 6) ^ m * (p ^ b) ^ m) ^ 2 :=
              Nat.pow_le_pow_left (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left h458 m)) 2
            have h89 : 8 * p ^ a < 9 * p ^ a := by have := pow_pos hp.pos a; omega
            calc 4 * (2 * p ^ a) * (458 ^ m * (p ^ b) ^ m) ^ 2
                = 8 * p ^ a * (458 ^ m * (p ^ b) ^ m) ^ 2 := by ring
              _ ≤ 8 * p ^ a * ((p ^ 6) ^ m * (p ^ b) ^ m) ^ 2 := Nat.mul_le_mul_left _ hQ'
              _ < 9 * p ^ a * ((p ^ 6) ^ m * (p ^ b) ^ m) ^ 2 := Nat.mul_lt_mul_of_pos_right h89 (by positivity)
        _ ≤ p ^ 2 * p ^ a * ((p ^ 6) ^ m * (p ^ b) ^ m) ^ 2 := by
            have h9 : 9 ≤ p ^ 2 := by
              calc 9 = 3 ^ 2 := by norm_num
                _ ≤ p ^ 2 := Nat.pow_le_pow_left hp3 2
            exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ h9)
        _ = p ^ (a + (2 + 2 * (b + 6) * m)) := by
            have h1 : ((p ^ 6) ^ m * (p ^ b) ^ m) ^ 2 = p ^ (2 * (b + 6) * m) := by
              rw [← pow_mul, ← pow_mul, ← pow_add, ← pow_mul]; congr 1; ring
            rw [h1, ← pow_add, ← pow_add]; congr 1; ring
        _ ≤ p ^ (2 * a) := Nat.pow_le_pow_right hp.pos (by omega)
        _ ≤ (p ^ (a + v0)) ^ 2 := by
            rw [← pow_mul]
            exact Nat.pow_le_pow_right hp.pos (by omega)
    have : 2 * z * Q0.natAbs < p ^ (a + v0) := lt_of_pow_lt_pow_left₀ 2 (Nat.zero_le _) hsq
    exact this
  have hsum : P0.natAbs + z * Q0.natAbs < p ^ (a + v0) := by omega
  exact odd_prime_trinomial_sq_elim_of_pade_bounds hp hp3 (by omega) (by omega) hδ heq
    hQ_dvd hQ_ndvd hR_dvd hsum

theorem ternary_trinomial_sq_pade_bound
    {a b z : ℕ} {δ : ℤ} (hb : 12 ≤ b) (hδ : δ = 1 ∨ δ = -1)
    (heq : (z : ℤ) ^ 2 = (3 : ℤ) ^ a + δ * (3 : ℤ) ^ b + 1) :
    a < 29 * b :=
  odd_prime_trinomial_sq_pade_bound Nat.prime_three (le_refl 3) hb hδ heq

example : (5 : ℤ) ^ 2 = 3 ^ 3 + (-1) * 3 ^ 1 + 1 := by norm_num

theorem odd_prime_wt4_even_c_asymmetric_pade_bound
    {p a b C R : ℕ}
    (hp : p.Prime) (hp3 : 3 ≤ p) (ha : 12 ≤ a) (hab : a < b) (hbC : b < 2 * C)
    (heq : R ^ 2 = 1 + p ^ a + p ^ b + p ^ (2 * C)) :
    (13 * a - 51) * C < 153 * a ^ 2 + 1137 * a + 408 ∨
    (111 * a - 102) * C < 64 * a * b + 51 * a ^ 2 + 762 * a + 816 := by
  by_contra h
  push Not at h
  obtain ⟨hC1, hC2⟩ := h
  have hC_ge_a : a + 1 ≤ C := by
    by_contra hlt
    push Not at hlt
    have hmul : (13 * a - 51) * C < (13 * a - 51) * (a + 1) :=
      Nat.mul_lt_mul_of_pos_left hlt (by omega)
    have hle : (13 * a - 51) * (a + 1) ≤ 13 * a * (a + 1) := Nat.mul_le_mul_right _ (Nat.sub_le _ _)
    nlinarith
  have hpC_lt_R : p ^ C < R := by
    have : (p ^ C) ^ 2 < R ^ 2 := by
      rw [heq, ← pow_mul, mul_comm C 2]
      have : 0 < 1 + p ^ a + p ^ b := by positivity
      omega
    exact lt_of_pow_lt_pow_left₀ 2 (Nat.zero_le _) this
  let d : ℕ := R - p ^ C
  have hd_pos : 1 ≤ d := by omega
  have hR_eq : R = p ^ C + d := by dsimp [d]; omega
  have hdeq : 2 * d * p ^ C + d ^ 2 = 1 + p ^ a + p ^ b := by
    have h1 : (p ^ C + d) ^ 2 = 1 + p ^ a + p ^ b + p ^ (2 * C) := by rwa [← hR_eq]
    have h2 : (p ^ C) ^ 2 = p ^ (2 * C) := by rw [← pow_mul, mul_comm C 2]
    have h3 : (p ^ C + d) ^ 2 = (p ^ C) ^ 2 + 2 * d * p ^ C + d ^ 2 := by ring
    omega
  have hC_lt_b : C + 1 ≤ b := by
    by_contra hle
    push Not at hle
    have hpb_le : p ^ b ≤ p ^ C := Nat.pow_le_pow_right hp.pos (by omega)
    have hpa_lt : p ^ a < p ^ C := pow_lt_pow_right₀ hp.one_lt (by omega)
    have hd_sq : 1 ≤ d ^ 2 := by nlinarith
    have : 2 * p ^ C + 1 ≤ 2 * d * p ^ C + d ^ 2 := Nat.add_le_add (Nat.mul_le_mul_right _ (by omega : 2 ≤ 2 * d)) hd_sq
    omega
  have hd_lt : d < p ^ (b - C) := by
    have hpb_eq : p ^ b = p ^ C * p ^ (b - C) := by rw [← pow_add, Nat.add_sub_cancel' (by omega)]
    have hpa_lt : 1 + p ^ a < p ^ b := by
      have h1 : p ^ a < p ^ (b - 1) := by
        have hlt : a < b - 1 := by omega
        exact pow_lt_pow_right₀ hp.one_lt hlt
      have h2 : p ^ b = p * p ^ (b - 1) := by
        conv_lhs => rw [show b = 1 + (b - 1) by omega, pow_add, pow_one]
      have h3 : 3 * p ^ (b - 1) ≤ p * p ^ (b - 1) := Nat.mul_le_mul_right _ hp3
      have h4 : 1 ≤ p ^ (b - 1) := Nat.one_le_pow _ _ hp.pos
      omega
    have hlt1 : 2 * d * p ^ C < 2 * (p ^ C * p ^ (b - C)) := by rw [← hpb_eq]; omega
    have hlt2 : (2 * p ^ C) * d < (2 * p ^ C) * p ^ (b - C) := by linarith
    exact Nat.lt_of_mul_lt_mul_left hlt2
  have hd_cong : (d : ℤ) ^ 2 - (1 + (p : ℤ) ^ a) = (p : ℤ) ^ C * ((p : ℤ) ^ (b - C) - 2 * (d : ℤ)) := by
    have hpb_eq : (p : ℤ) ^ b = (p : ℤ) ^ C * (p : ℤ) ^ (b - C) := by
      rw [← pow_add, Nat.add_sub_cancel' (by omega)]
    have hdeqZ : 2 * (d : ℤ) * (p : ℤ) ^ C + (d : ℤ) ^ 2 = 1 + (p : ℤ) ^ a + (p : ℤ) ^ b := by
      exact_mod_cast hdeq
    linarith
  have hu_ndvd : ¬ (p : ℤ) ∣ (p : ℤ) ^ (b - C) - 2 * (d : ℤ) := by
    intro hu
    have hpbC : (p : ℤ) ∣ (p : ℤ) ^ (b - C) := dvd_pow_self (p : ℤ) (by omega)
    have h2d : (p : ℤ) ∣ 2 * (d : ℤ) := by simpa using dvd_sub hpbC hu
    have hpZ : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
    have hd_ndvd : ¬ (p : ℤ) ∣ (d : ℤ) := by
      refine prime_not_dvd_of_sq_sub_one hp ?_
      have h1 : (p : ℤ) ∣ (d : ℤ) ^ 2 - (1 + (p : ℤ) ^ a) :=
        hd_cong ▸ dvd_mul_of_dvd_left (dvd_pow_self (p : ℤ) (by omega)) _
      have h2 : (p : ℤ) ∣ (p : ℤ) ^ a := dvd_pow_self (p : ℤ) (by omega)
      simpa [sub_eq_add_neg, add_assoc] using dvd_add h1 h2
    rcases hpZ.dvd_or_dvd h2d with h2 | hd'
    · have h2N : p ∣ 2 := by exact_mod_cast h2
      have := Nat.le_of_dvd (by norm_num) h2N; omega
    · exact hd_ndvd hd'
  let M : ℕ := (C + 3 * a + 8) / (4 * a)
  have hM_pos : 1 ≤ M := (Nat.le_div_iff_mul_le (by omega)).mpr (by omega)
  obtain ⟨m, hm_ge, hm_le, hv0_le4⟩ := HalfPadeCore.exists_pade_param_odd_prime hp hp3 hM_pos
  have hm_pos : 1 ≤ m := hM_pos.trans hm_ge
  let v0 : ℕ := (Nat.choose (4 * m) m).factorization p
  have h4Ma_ge : C + 9 ≤ (4 * M + 1) * a := by
    have hmod := Nat.div_add_mod (C + 3 * a + 8) (4 * a)
    have hrem : (C + 3 * a + 8) % (4 * a) < 4 * a := Nat.mod_lt _ (by omega)
    have h1 : C + 3 * a + 8 < 4 * a * (M + 1) := by rw [mul_add, mul_one]; dsimp [M]; omega
    have h2 : 4 * a * (M + 1) = (4 * M + 4) * a := by ring
    linarith
  have h4ma_ge : C + 2 * v0 + 1 ≤ (4 * m + 1) * a := by
    have : (4 * M + 1) * a ≤ (4 * m + 1) * a := Nat.mul_le_mul_right a (by omega)
    omega
  have h64am_le : 64 * a * m ≤ 17 * (C + 3 * a + 8) := by
    have h4Ma_le : 4 * a * M ≤ C + 3 * a + 8 := by rw [mul_comm]; exact Nat.div_mul_le_self _ _
    calc 64 * a * m = 4 * a * (16 * m) := by ring
      _ ≤ 4 * a * (17 * M) := Nat.mul_le_mul_left _ hm_le
      _ = 17 * (4 * a * M) := by ring
      _ ≤ 17 * (C + 3 * a + 8) := Nat.mul_le_mul_left _ h4Ma_le
  let t : ℤ := (p : ℤ) ^ a
  have ht_natAbs : t.natAbs = p ^ a := by simp [t]
  have ht_ge256 : 256 ≤ t.natAbs := by
    rw [ht_natAbs]
    calc 256 ≤ 3 ^ 12 := by norm_num
      _ ≤ p ^ 12 := Nat.pow_le_pow_left hp3 12
      _ ≤ p ^ a := Nat.pow_le_pow_right hp.pos ha
  have ht_dvd : (p : ℤ) ^ a ∣ t := dvd_refl _
  obtain ⟨hQ_dvd, hQ_ndvd⟩ := padeQStar_val_exact hp hp3 ht_dvd (by omega : v0 < a)
  let P0 : ℤ := (HalfPadeCore.padePStar (3 * m) m).eval t
  let Q0 : ℤ := (HalfPadeCore.padeQStar (3 * m) m).eval t
  have hR_dvd : (p : ℤ) ^ (C + 2 * v0 + 1) ∣ P0 ^ 2 - (1 + t) * Q0 ^ 2 := by
    have hd := HalfPadeCore.pow_dvd_eval_padeStar_rem (n1 := 3 * m) (n2 := m) (by omega) t
    rw [show 3 * m + m + 1 = 4 * m + 1 by omega] at hd
    have hpt : (p : ℤ) ^ ((4 * m + 1) * a) ∣ t ^ (4 * m + 1) := by
      dsimp [t]; rw [mul_comm, pow_mul]
    exact dvd_trans (pow_dvd_pow (p : ℤ) h4ma_ge) (dvd_trans hpt hd)
  -- Bound 1: 2 * |P0| < p^C
  have hI_exp : 5 + (3 * a + 3) * m ≤ C := by
    have hmul : 64 * a * ((3 * a + 3) * m) ≤ 64 * a * (C - 9) := by
      calc 64 * a * ((3 * a + 3) * m) = (3 * a + 3) * (64 * a * m) := by ring
        _ ≤ (3 * a + 3) * (17 * (C + 3 * a + 8)) := Nat.mul_le_mul_left _ h64am_le
        _ = 17 * (3 * a + 3) * (C + 3 * a + 8) := by ring
        _ ≤ 64 * a * (C - 9) := by
            have haZ : (12 : ℤ) ≤ a := by exact_mod_cast ha
            have hC1Z : 153 * (a : ℤ) ^ 2 + 1137 * a + 408 ≤ (13 * a - 51) * C := by
              zify [show 51 ≤ 13 * a by omega] at hC1; exact hC1
            zify [show 9 ≤ C by omega]
            linarith
    have := Nat.le_of_mul_le_mul_left hmul (by omega : 0 < 64 * a)
    omega
  have h2P_lt : 2 * P0.natAbs < p ^ (C + v0) := by
    have hP := HalfPadeCore.natAbs_eval_padePStar_three_mul_lt hm_pos ht_ge256
    rw [ht_natAbs] at hP
    have h128 : 128 < p ^ 5 := by
      calc 128 < 3 ^ 5 := by norm_num
        _ ≤ p ^ 5 := Nat.pow_le_pow_left hp3 5
    have h16 : 16 ≤ p ^ 3 := by
      calc 16 ≤ 3 ^ 3 := by norm_num
        _ ≤ p ^ 3 := Nat.pow_le_pow_left hp3 3
    calc 2 * P0.natAbs < 2 * (64 * 16 ^ m * (p ^ a) ^ (3 * m)) := Nat.mul_lt_mul_of_pos_left hP (by norm_num)
      _ = 128 * 16 ^ m * (p ^ a) ^ (3 * m) := by ring
      _ < p ^ 5 * (p ^ 3) ^ m * (p ^ a) ^ (3 * m) := by
          have h1 : 128 * 16 ^ m ≤ 128 * (p ^ 3) ^ m := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h16 m)
          have h2 : 128 * (p ^ 3) ^ m < p ^ 5 * (p ^ 3) ^ m := Nat.mul_lt_mul_of_pos_right h128 (by positivity)
          exact Nat.mul_lt_mul_of_pos_right (h1.trans_lt h2) (by positivity)
      _ = p ^ (5 + (3 * a + 3) * m) := by
          rw [← pow_mul, ← pow_mul, ← pow_add, ← pow_add]; congr 1; ring
      _ ≤ p ^ C := Nat.pow_le_pow_right hp.pos hI_exp
      _ ≤ p ^ (C + v0) := Nat.pow_le_pow_right hp.pos (by omega)
  -- Bound 2: 2 * d * |Q0| < p^C
  have hII_exp : 1 + b + (a + 6) * m ≤ 2 * C := by
    have hmul : 64 * a * ((a + 6) * m) ≤ 64 * a * (2 * C - b - 1) := by
      have hb_le : b + 1 ≤ 2 * C := by omega
      calc 64 * a * ((a + 6) * m) = (a + 6) * (64 * a * m) := by ring
        _ ≤ (a + 6) * (17 * (C + 3 * a + 8)) := Nat.mul_le_mul_left _ h64am_le
        _ = 17 * (a + 6) * (C + 3 * a + 8) := by ring
        _ ≤ 64 * a * (2 * C - b - 1) := by
            have hlin : 17 * (a + 6) * (C + 3 * a + 8) + 64 * a * (b + 1) ≤ 128 * a * C := by
              have hC2Z : 64 * (a : ℤ) * b + 51 * a ^ 2 + 762 * a + 816 ≤ (111 * a - 102) * C := by
                zify [show 102 ≤ 111 * a by omega] at hC2; exact hC2
              zify
              linarith
            have hsub : 64 * a * (2 * C - b - 1) = 128 * a * C - 64 * a * (b + 1) := by
              have h2C : 2 * C - b - 1 = 2 * C - (b + 1) := by omega
              rw [h2C, Nat.mul_sub]
              ring_nf
            omega
    have := Nat.le_of_mul_le_mul_left hmul (by omega : 0 < 64 * a)
    omega
  have h2dQ_lt : 2 * (d * Q0.natAbs) < p ^ (C + v0) := by
    suffices 2 * d * Q0.natAbs < p ^ (C + v0) by linarith
    have hQ := HalfPadeCore.natAbs_eval_padeQStar_three_mul_lt hm_pos ht_ge256
    rw [ht_natAbs] at hQ
    have h458 : 458 ≤ p ^ 6 := by
      calc 458 ≤ 3 ^ 6 := by norm_num
        _ ≤ p ^ 6 := Nat.pow_le_pow_left hp3 6
    have h2p : 2 < p := by omega
    calc 2 * d * Q0.natAbs
        ≤ 2 * p ^ (b - C) * (458 ^ m * (p ^ a) ^ m) := by
            have h1 : 2 * d ≤ 2 * p ^ (b - C) := Nat.mul_le_mul_left 2 hd_lt.le
            exact Nat.mul_le_mul h1 hQ.le
      _ < p * p ^ (b - C) * ((p ^ 6) ^ m * (p ^ a) ^ m) := by
            have h1 : 2 * p ^ (b - C) < p * p ^ (b - C) := Nat.mul_lt_mul_of_pos_right h2p (by positivity)
            have h2 : 458 ^ m * (p ^ a) ^ m ≤ (p ^ 6) ^ m * (p ^ a) ^ m :=
              Nat.mul_le_mul_right _ (Nat.pow_le_pow_left h458 m)
            exact Nat.mul_lt_mul_of_lt_of_le h1 h2 (by positivity)
      _ = p ^ (1 + (b - C) + (a + 6) * m) := by
            rw [← pow_mul, ← pow_mul, ← pow_add, ← pow_succ', ← pow_add]; congr 1; ring
      _ ≤ p ^ C := Nat.pow_le_pow_right hp.pos (by omega)
      _ ≤ p ^ (C + v0) := Nat.pow_le_pow_right hp.pos (by omega)
  have hsum : P0.natAbs + d * Q0.natAbs < p ^ (C + v0) := by omega
  exact odd_prime_cong_sq_elim_of_pade_bounds hp hp3 (by omega) hd_cong hu_ndvd
    (dvd_pow_self (p : ℤ) (by omega)) hQ_dvd hQ_ndvd hR_dvd hsum

theorem base9_wt4_beats_four_thirds
    {A B C R : ℕ} (hA : 6 ≤ A) (hAB : A < B) (hBC : B < C)
    (heq : R ^ 2 = 1 + 9 ^ A + 9 ^ B + 9 ^ C) :
    4 * C < 5 * B + 232 * A ∧ (12 ≤ A → 5 * C < 6 * B + 290 * A) := by
  have heq3 : R ^ 2 = 1 + 3 ^ (2 * A) + 3 ^ (2 * B) + 3 ^ (2 * C) := by
    have h9 (n : ℕ) : 9 ^ n = 3 ^ (2 * n) := by
      rw [show (9 : ℕ) = 3 ^ 2 by norm_num, ← pow_mul]
    simpa [h9] using heq
  have hmain := odd_prime_wt4_even_c_asymmetric_pade_bound
    Nat.prime_three (le_refl 3) (by omega : 12 ≤ 2 * A) (by omega : 2 * A < 2 * B)
    (by omega : 2 * B < 2 * C) heq3
  have hAZ : (6 : ℤ) ≤ A := by exact_mod_cast hA
  have hBZ : (0 : ℤ) ≤ B := by exact_mod_cast Nat.zero_le B
  have hsub1 : (13 * (2 * A) - 51 : ℕ) = 26 * A - 51 := by omega
  have hsub2 : (111 * (2 * A) - 102 : ℕ) = 222 * A - 102 := by omega
  rw [hsub1, hsub2] at hmain
  have hcase1 : (26 * A - 51) * C < 153 * (2 * A) ^ 2 + 1137 * (2 * A) + 408 → C < 58 * A := by
    intro h1
    by_contra hge
    push Not at hge
    have hgeZ : 58 * (A : ℤ) ≤ C := by exact_mod_cast hge
    have h1Z : (26 * (A : ℤ) - 51) * C < 153 * (2 * A) ^ 2 + 1137 * (2 * A) + 408 := by
      zify [show 51 ≤ 26 * A by omega] at h1; exact h1
    nlinarith [mul_nonneg (show (0 : ℤ) ≤ 26 * A - 51 by linarith) (show (0 : ℤ) ≤ C - 58 * A by linarith),
      mul_nonneg (show (0 : ℤ) ≤ A - 6 by linarith) (show (0 : ℤ) ≤ 896 * A + 144 by linarith)]
  constructor
  · rcases hmain with h1 | h2
    · have := hcase1 h1; omega
    · by_contra hge
      push Not at hge
      have hgeZ : 5 * (B : ℤ) + 232 * A ≤ 4 * C := by exact_mod_cast hge
      have h2Z : (222 * (A : ℤ) - 102) * C < 64 * (2 * A) * (2 * B) + 51 * (2 * A) ^ 2 + 762 * (2 * A) + 816 := by
        zify [show 102 ≤ 222 * A by omega] at h2; exact h2
      nlinarith [mul_nonneg (show (0 : ℤ) ≤ 222 * A - 102 by linarith) (show (0 : ℤ) ≤ 4 * C - 5 * B - 232 * A by linarith),
        mul_nonneg (show (0 : ℤ) ≤ 86 * A - 510 by linarith) hBZ,
        mul_nonneg (show (0 : ℤ) ≤ A - 6 by linarith) (show (0 : ℤ) ≤ 50688 * A + 274320 by linarith)]
  · intro hA12
    have hA12Z : (12 : ℤ) ≤ A := by exact_mod_cast hA12
    rcases hmain with h1 | h2
    · have := hcase1 h1; omega
    · by_contra hge
      push Not at hge
      have hgeZ : 6 * (B : ℤ) + 290 * A ≤ 5 * C := by exact_mod_cast hge
      have h2Z : (222 * (A : ℤ) - 102) * C < 64 * (2 * A) * (2 * B) + 51 * (2 * A) ^ 2 + 762 * (2 * A) + 816 := by
        zify [show 102 ≤ 222 * A by omega] at h2; exact h2
      nlinarith [mul_nonneg (show (0 : ℤ) ≤ 222 * A - 102 by linarith) (show (0 : ℤ) ≤ 5 * C - 6 * B - 290 * A by linarith),
        mul_nonneg (show (0 : ℤ) ≤ 52 * A - 612 by linarith) hBZ,
        mul_nonneg (show (0 : ℤ) ≤ A - 12 by linarith) (show (0 : ℤ) ≤ 63360 * A + 722880 by linarith)]

theorem pell_binomial_pade_identity (m : ℕ) (z : ℤ) :
    (pellPadeA m z) ^ 2 - (1 + z) * (pellPadeB m z) ^ 2 = -z ^ (2 * m + 1) := by
  let d : ℤ := 1 + z
  let P : ℕ → ℤ := fun n => ∑ j ∈ Finset.range (n / 2 + 1),
    (Nat.choose n (2 * j) : ℤ) * d ^ j
  let Q : ℕ → ℤ := fun n => ∑ j ∈ Finset.range ((n + 1) / 2),
    (Nat.choose n (2 * j + 1) : ℤ) * d ^ j
  have hP_step (n : ℕ) : P (n + 1) = P n + d * Q n := by
    rcases Nat.even_or_odd n with ⟨r, rfl⟩ | ⟨r, rfl⟩
    · dsimp only [P, Q]
      rw [show (r + r + 1) / 2 = r by omega, show (r + r) / 2 = r by omega]
      rw [Finset.sum_range_succ' _ r, Finset.sum_range_succ' _ r]
      simp only [mul_zero, Nat.choose_zero_right, Nat.cast_one, pow_zero, mul_one]
      rw [Finset.mul_sum]
      have hterm : ∑ k ∈ Finset.range r,
          (Nat.choose (r + r + 1) (2 * (k + 1)) : ℤ) * d ^ (k + 1) =
          ∑ k ∈ Finset.range r,
            ((Nat.choose (r + r) (2 * (k + 1)) : ℤ) * d ^ (k + 1) +
             d * ((Nat.choose (r + r) (2 * k + 1) : ℤ) * d ^ k)) := by
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [show 2 * (k + 1) = (2 * k + 1) + 1 by omega, Nat.choose_succ_succ, pow_succ]
        push_cast; ring
      rw [hterm, Finset.sum_add_distrib]
      ring
    · dsimp only [P, Q]
      rw [show (2 * r + 1 + 1) / 2 = r + 1 by omega, show (2 * r + 1) / 2 = r by omega]
      rw [Finset.sum_range_succ (f := fun j => (Nat.choose (2 * r + 1 + 1) (2 * j) : ℤ) * d ^ j) (r + 1),
        Finset.sum_range_succ' (f := fun j => (Nat.choose (2 * r + 1 + 1) (2 * j) : ℤ) * d ^ j) r,
        Finset.sum_range_succ' (f := fun j => (Nat.choose (2 * r + 1) (2 * j) : ℤ) * d ^ j) r,
        Finset.sum_range_succ (f := fun j => (Nat.choose (2 * r + 1) (2 * j + 1) : ℤ) * d ^ j) r]
      simp only [mul_zero, Nat.choose_zero_right, Nat.cast_one, pow_zero, mul_one,
        show 2 * (r + 1) = 2 * r + 1 + 1 by omega, Nat.choose_self, one_mul]
      have hterm : ∑ k ∈ Finset.range r,
          (Nat.choose (2 * r + 1 + 1) (2 * (k + 1)) : ℤ) * d ^ (k + 1) =
          ∑ k ∈ Finset.range r,
            ((Nat.choose (2 * r + 1) (2 * (k + 1)) : ℤ) * d ^ (k + 1) +
             d * ((Nat.choose (2 * r + 1) (2 * k + 1) : ℤ) * d ^ k)) := by
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [show 2 * (k + 1) = (2 * k + 1) + 1 by omega, Nat.choose_succ_succ, pow_succ]
        push_cast; ring
      rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum, pow_succ]
      ring
  have hQ_step (n : ℕ) : Q (n + 1) = P n + Q n := by
    rcases Nat.even_or_odd n with ⟨r, rfl⟩ | ⟨r, rfl⟩
    · dsimp only [P, Q]
      rw [show (r + r + 1 + 1) / 2 = r + 1 by omega, show (r + r) / 2 = r by omega,
        show (r + r + 1) / 2 = r by omega]
      rw [Finset.sum_range_succ _ r, Finset.sum_range_succ _ r]
      have hterm : ∑ j ∈ Finset.range r,
          (Nat.choose (r + r + 1) (2 * j + 1) : ℤ) * d ^ j =
          ∑ j ∈ Finset.range r,
            ((Nat.choose (r + r) (2 * j) : ℤ) * d ^ j +
             (Nat.choose (r + r) (2 * j + 1) : ℤ) * d ^ j) := by
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Nat.choose_succ_succ]; push_cast; ring
      rw [hterm, Finset.sum_add_distrib, show 2 * r + 1 = r + r + 1 by omega, Nat.choose_self,
        show 2 * r = r + r by omega, Nat.choose_self]
      push_cast; ring
    · dsimp only [P, Q]
      rw [show (2 * r + 1 + 1 + 1) / 2 = r + 1 by omega, show (2 * r + 1) / 2 = r by omega,
        show (2 * r + 1 + 1) / 2 = r + 1 by omega]
      have hterm : ∑ j ∈ Finset.range (r + 1),
          (Nat.choose (2 * r + 1 + 1) (2 * j + 1) : ℤ) * d ^ j =
          ∑ j ∈ Finset.range (r + 1),
            ((Nat.choose (2 * r + 1) (2 * j) : ℤ) * d ^ j +
             (Nat.choose (2 * r + 1) (2 * j + 1) : ℤ) * d ^ j) := by
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Nat.choose_succ_succ]; push_cast; ring
      rw [hterm, Finset.sum_add_distrib]
  have hnorm : ∀ n : ℕ, P n ^ 2 - d * Q n ^ 2 = (-z) ^ n := by
    intro n
    induction n with
    | zero => simp [P, Q]
    | succ n ih =>
        rw [pow_succ (-z) n, hP_step, hQ_step]
        have hstep_id : (P n + d * Q n) ^ 2 - d * (P n + Q n) ^ 2 =
            (1 - d) * (P n ^ 2 - d * Q n ^ 2) := by ring
        rw [hstep_id, ih]
        dsimp only [d]; ring
  have hA : P (2 * m + 1) = pellPadeA m z := by
    dsimp only [P, pellPadeA, d]
    rw [show (2 * m + 1) / 2 = m by omega]
  have hB : Q (2 * m + 1) = pellPadeB m z := by
    dsimp only [Q, pellPadeB, d]
    rw [show (2 * m + 1 + 1) / 2 = m + 1 by omega]
  have hodd : (-z) ^ (2 * m + 1) = -z ^ (2 * m + 1) := by
    rw [pow_succ, pow_mul, neg_sq, ← pow_mul, pow_succ]; ring
  rw [← hA, ← hB, hnorm (2 * m + 1), hodd]

end TernaryPadeA176189

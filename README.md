# TernaryPadeA176189

Pure classical Mathlib 4 (`v4.35.0-rc2`) formalization of odd-prime homogenized
`[3m/m]` `p`-adic half-integer Padé elimination theorems for base-`p` trinomial
and weight-4 squares (including `p = 3` / base `9`, relevant to OEIS A176189 and
base-9 weight-4 square bounds).

**Zero `OAI`, zero `TauCeti`, zero `abc` hypothesis, zero `megatheorem`, zero
`MirrorDigits`, zero `sorry`.** Every theorem depends solely on the three
standard Lean axioms `[propext, Classical.choice, Quot.sound]`.

## Contents

- `HalfPadeCore.lean`: ported Evertse/half-integer Padé core plus odd-prime
  homogenized `(padePStar, padeQStar)` estimates (`|P*_{3m,m}(t)| < 64 * 16^m *
  |t|^(3m)`, `|Q*_{3m,m}(t)| < 458^m * |t|^m` for `m ≥ 1, |t| ≥ 256`) and the
  selector `exists_pade_param_odd_prime` (for any odd prime `p ≥ 3` and `M ≥ 1`,
  `∃ m, M ≤ m ∧ 16 * m ≤ 17 * M ∧ (Nat.choose (4 * m) m).factorization p ≤ 4`).
- `Challenge.lean`: statement-only challenge file with 6 theorems (with `sorry`).
- `Solution.lean`: complete proofs of all 6 theorems (zero forbidden tokens).
- `comparator.json`: `lake comparator` config with `enable_nanoda: true` and
  permitted axioms `[propext, Quot.sound, Classical.choice]`.
- `lakefile.toml`, `lake-manifest.json`, `lean-toolchain`: standalone Mathlib 4
  package pinned to rev `065356127b1dc0016f66b7283ce0ce2c4055aa55`.
- `TernaryPadeA176189.pdf`, `TernaryPadeA176189.typ`, `paper.md`:
  companion preprint (A4 Typst PDF, source, and Markdown summary).
- `formalization.yaml`: structured `v0.4` formalization metadata.
- `VERIFICATION.txt`: sanitized transcript of `lake build`, comment-stripped
  forbidden-token scan, `#print axioms`, and `lake comparator`.
- `LICENSE`, `NOTICE`, `SHA256SUMS`: Apache-2.0 license, upstream attribution,
  and SHA-256 checksum manifest.
- Repository: `https://github.com/Magicalliuning/ternary-pade-a176189`
  (standalone pure classical Mathlib 4 repository).

## Theorems

1. `TernaryPadeA176189.odd_prime_trinomial_sq_elim_of_pade_bounds`:
   general `p`-adic Padé elimination criterion for
   `z^2 = p^a + δ * p^b + 1` (`p ≥ 3` prime, `1 ≤ b < a`, `δ ∈ {1, -1}`).
2. `TernaryPadeA176189.odd_prime_trinomial_sq_pade_bound`:
   unconditional bound `a < 29 * b` for all odd primes `p ≥ 3`, `b ≥ 12`,
   `δ ∈ {1, -1}`, generalizing Szalay-type trinomial square bounds to all odd
   primes.
3. `TernaryPadeA176189.ternary_trinomial_sq_pade_bound`:
   `p = 3` specialization (`z^2 = 3^a + δ * 3^b + 1, b ≥ 12 ⇒ a < 29 * b`).
4. `TernaryPadeA176189.odd_prime_wt4_even_c_asymmetric_pade_bound`:
   for `R^2 = 1 + p^a + p^b + p^(2C)` (`p ≥ 3` prime, `12 ≤ a < b < 2C`),
   ```
   (13 * a - 51) * C < 153 * a^2 + 1137 * a + 408
   ∨ (111 * a - 102) * C < 64 * a * b + 51 * a^2 + 762 * a + 816
   ```
   (asymptotic slope `128 / 111 ≈ 1.153` in `B = b / 2`).
5. `TernaryPadeA176189.base9_wt4_beats_four_thirds`:
   for `R^2 = 1 + 9^A + 9^B + 9^C` (`6 ≤ A < B < C`),
   ```
   4 * C < 5 * B + 232 * A ∧ (12 ≤ A → 5 * C < 6 * B + 290 * A)
   ```
   strictly improving the elementary `(4/3) * B` barrier (`#D69`) to `(5/4) * B`
   for `A ≥ 6` and `(6/5) * B` for `A ≥ 12`.
6. `TernaryPadeA176189.pell_binomial_pade_identity`:
   exact algebraic identity
   `(pellPadeA m z)^2 - (1 + z) * (pellPadeB m z)^2 = -z^(2 * m + 1)`.

## Reproduction

```sh
lake build --fail-fast HalfPadeCore Challenge Solution
lake comparator
```
(On hosts without `bwrap`, `lake comparator --inadvisably-no-sandbox` runs both
`nanoda` and the Lean default kernel without OS sandboxing.)

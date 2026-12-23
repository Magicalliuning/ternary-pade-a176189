# Pure classical $p$-adic half-integer Padé elimination for odd-prime trinomial and base-9 weight-4 squares

**Liuning Peng** · Independent Researcher · 23 December 2026

> **Companion PDF / 配套排版论文**：[`TernaryPadeA176189.pdf`](TernaryPadeA176189.pdf) (source: [`TernaryPadeA176189.typ`](TernaryPadeA176189.typ)).
>
> **Repository / 代码仓库**：[`Magicalliuning/ternary-pade-a176189`](https://github.com/Magicalliuning/ternary-pade-a176189) (Apache-2.0).
>
> **Dependencies / 形式化依赖**：Pure classical Mathlib 4 (`leanprover/lean4:v4.35.0-rc2`, rev `065356127b1dc0016f66b7283ce0ce2c4055aa55`). **Zero `OAI`, zero `TauCeti`, zero `abc` hypothesis, zero `megatheorem`, zero `MirrorDigits`, zero `sorry`.**

---

## Abstract / 摘要

**English.** We construct and verify in pure classical Lean 4 / Mathlib 4 a self-contained odd-prime homogenized $[3m/m]$ $p$-adic half-integer Padé elimination package (`TernaryPadeA176189`). Adapting `EvertsePade.lean` and `HalfIntegerPade.lean` from `google-deepmind/formal-papers` (Apache-2.0; upstream math by Xuda Ye, `arXiv:2610.10660`, CC BY 4.0) to Lean `v4.35.0-rc2`, we prove six theorems strictly from `[propext, Classical.choice, Quot.sound]`, accepted by both `nanoda` and the Lean default kernel:

1. **General $p$-adic Padé elimination** (`odd_prime_trinomial_sq_elim_of_pade_bounds`): eliminates $z^2 = p^a + \delta p^b + 1$ ($p \ge 3$ prime, $1 \le b < a$, $\delta \in \{1, -1\}$) given integer approximations $(P_0, Q_0)$ with $p^{v_0} \parallel Q_0$, $p^{a + 2v_0 + 1} \mid P_0^2 - (1 + \delta p^b) Q_0^2$, and $|P_0| + z |Q_0| < p^{a + v_0}$.
2. **Odd-prime trinomial square bound** (`odd_prime_trinomial_sq_pade_bound`): for all odd primes $p \ge 3$, $b \ge 12$, $\delta \in \{1, -1\}$, and $z \in \mathbb{N}$, $z^2 = p^a + \delta p^b + 1 \implies a < 29b$.
3. **Ternary specialization** (`ternary_trinomial_sq_pade_bound`): $p = 3$ specialization ($z^2 = 3^a + \delta 3^b + 1, b \ge 12 \implies a < 29b$).
4. **Odd-prime asymmetric weight-4 bound** (`odd_prime_wt4_even_c_asymmetric_pade_bound`): for $R^2 = 1 + p^a + p^b + p^{2C}$ ($p \ge 3$ prime, $12 \le a < b < 2C$),
   $$(13a - 51)C < 153a^2 + 1137a + 408 \;\lor\; (111a - 102)C < 64ab + 51a^2 + 762a + 816$$
   (asymptotic slope $128/111 \approx 1.153$ in $B = b/2$).
5. **Base-9 weight-4 barrier breakthrough** (`base9_wt4_beats_four_thirds`): for $R^2 = 1 + 9^A + 9^B + 9^C$ ($6 \le A < B < C$),
   $$4C < 5B + 232A \quad \land \quad (12 \le A \implies 5C < 6B + 290A),$$
   strictly improving the elementary $(4/3)B$ barrier down to $(5/4)B$ ($A \ge 6$) and $(6/5)B$ ($A \ge 12$).
6. **Pell binomial Padé identity** (`pell_binomial_pade_identity`): $(P_m(z))^2 - (1 + z)(Q_m(z))^2 = -z^{2m+1}$ for all $m \in \mathbb{N}, z \in \mathbb{Z}$.

**中文.** 本包在**零 `OAI`、零 `TauCeti`、零 `abc` 假设、零 `megatheorem`、零 `MirrorDigits`、零 `sorry`** 的纯经典 Mathlib 4（`v4.35.0-rc2`）环境中，将 `google-deepmind/formal-papers` 的 `EvertsePade.lean` 与 `HalfIntegerPade.lean` 扩展为奇素数齐次 $[3m/m]$ $p$-adic 半整数 Padé 消去引擎（`HalfPadeCore.lean`），并给出 6 条仅依赖标准三公理的定理，同时通过 `nanoda` 与 Lean 默认内核双核验收：对所有奇素数 $p \ge 3, b \ge 12$ 证明三项平方界 $a < 29b$，对九进制四项平方 $R^2 = 1 + 9^A + 9^B + 9^C$ 将初等 $(4/3)B$ 界压至 $(5/4)B$（$A \ge 6$）、$(6/5)B$（$A \ge 12$）与渐近 $(128/111)B \approx 1.153B$。

---

## 1. Core Homogenized $[3m/m]$ Padé Bounds (`HalfPadeCore.lean`)

Scaling `padeP (3*m) m` and `padeQ (3*m) m` by $4^{3m}$ yields integer polynomials `padePStar (3*m) m` and `padeQStar (3*m) m` with:

- `natAbs_eval_padePStar_three_mul_lt`: for $m \ge 1$ and $|t| \ge 256$, $|P^*_{3m,m}(t)| < 64 \cdot 16^m \cdot |t|^{3m}$.
- `natAbs_eval_padeQStar_three_mul_lt`: for $m \ge 1$ and $|t| \ge 256$, $|Q^*_{3m,m}(t)| < 458^m \cdot |t|^m$.
- `exists_pade_param_odd_prime`: for every odd prime $p \ge 3$ and $M \ge 1$, there exists $m$ with $M \le m$, $16m \le 17M$, and $v_p(\binom{4m}{m}) \le 4$ (proved via Mathlib's `Nat.pow_factorization_choose_le`).

---

## 2. Main Results & Barrier Comparison

| Regime | Asymptotic slope in $B$ | Exact verified bound | Theorem |
| :--- | :--- | :--- | :--- |
| Elementary baseline | $4/3 \approx 1.333$ | $(4/3)B$ barrier | Prior base-9 bound |
| Base 9, $A \ge 6$ | $5/4 = 1.250$ | $4C < 5B + 232A$ | `base9_wt4_beats_four_thirds` |
| Base 9, $A \ge 12$ | $6/5 = 1.200$ | $5C < 6B + 290A$ | `base9_wt4_beats_four_thirds` |
| Asymptotic ($p=3, a=2A, b=2B$) | $128/111 \approx 1.153$ | $(111a - 102)C < 64ab + 51a^2 + 762a + 816$ | `odd_prime_wt4_even_c_asymmetric_pade_bound` |

---

## 3. Formal Verification & Provenance

- **Toolchain:** `leanprover/lean4:v4.35.0-rc2`; Mathlib rev `065356127b1dc0016f66b7283ce0ce2c4055aa55`.
- **Build:** `lake build --fail-fast HalfPadeCore Challenge Solution` (`1602` jobs), zero errors and zero warnings in `HalfPadeCore.lean` and `Solution.lean`.
- **Forbidden-token scan:** Comment-stripped scan for `sorry|admit|axiom|native_decide` returns `[]` on both files.
- **Axioms:** All 6 theorems depend solely on `[propext, Classical.choice, Quot.sound]`.
- **Comparator:** `lake comparator --inadvisably-no-sandbox` (no `bwrap` on build host) reports `nanoda kernel accepts the solution`, `Lean default kernel accepts the solution`, and `Your solution is okay!`. See [`VERIFICATION.txt`](VERIFICATION.txt) and [`SHA256SUMS`](SHA256SUMS).

**Disclosure and attribution.** Liuning Peng directed the problem formulation, verification strategy, and publication. Google Antigravity assisted with Lean porting, proof construction, verification, and drafting. `HalfPadeCore.lean` adapts `EvertsePade.lean` and `HalfIntegerPade.lean` from `google-deepmind/formal-papers` (Apache-2.0); upstream mathematical proof structure by Xuda Ye (`arXiv:2610.10660`, CC BY 4.0). No independent human peer review is claimed.

#set document(title: "Pure classical p-adic half-integer Pade elimination for odd-prime trinomial and weight-4 squares", author: "Liuning Peng", date: datetime(year: 2026, month: 12, day: 23))
#set page(paper: "a4", margin: (x: 20mm, y: 20mm), header: context [#set text(size: 8.5pt, fill: rgb("34556b")); LIUNING PENG #h(1fr) NUMBER THEORY  /  PREPRINT #h(8pt) #counter(page).display()], footer: [#line(length: 100%, stroke: 0.4pt + rgb("bdcbd3"))#text(size: 8.5pt, fill: rgb("34556b"))[TernaryPadeA176189   /   Pure classical Padé elimination #h(1fr) 23 December 2026]])
#set text(size: 10.6pt, lang: "en")
#set par(justify: true, leading: 0.68em, spacing: 0.78em)
#show heading: set text(fill: rgb("163c54"))
#show link: set text(fill: rgb("046956"))
#show raw: set text(size: 8.8pt)
#show list: set par(justify: false)
#let tag(t) = text(weight: "bold", fill: rgb("075f59"), t)
#let card(body) = block(width: 100%, breakable: false, inset: 9pt, fill: rgb("eff5f5"), stroke: (left: 2pt + rgb("14726e")), body)

#text(21pt, weight: "bold", fill: rgb("163c54"))[Pure classical $p$-adic half-integer Padé #linebreak() elimination for odd-prime trinomial and #linebreak() base-9 weight-4 squares]
#v(4pt)
*Liuning Peng* #h(9pt) Independent Researcher #h(9pt) 23 December 2026
#v(6pt)
#tag[Abstract.] We construct and formally verify in Lean 4 (`v4.35.0-rc2`, pure Mathlib 4) a self-contained odd-prime homogenized $[3m\/m]$ $p$-adic half-integer Padé elimination engine for exponential Diophantine equations of the form $z^2 equiv 1 + delta p^b mod p^a$. Unlike `abc`-based arguments, the package `TernaryPadeA176189` uses *zero* `OAI`, *zero* `TauCeti`, *zero* `abc` hypothesis, *zero* `megatheorem`, and *zero* `MirrorDigits` assumption; all six exported theorems depend strictly on `[propext, Classical.choice, Quot.sound]`, and both `nanoda` and the Lean default kernel accept the solution. We establish: (i) the uniform odd-prime trinomial square bound $a < 29 b$ for all odd primes $p >= 3$, $b >= 12$, and $delta in {1, -1}$ (specializing at $p = 3$ to OEIS A176189 trinomial squares); (ii) an asymmetric weight-4 bound for $R^2 = 1 + p^a + p^b + p^(2C)$ with asymptotic slope $128\/111 approx 1.153$ in $b\/2$; (iii) its base-9 corollary $4C < 5B + 232A$ ($A >= 6$) and $5C < 6B + 290A$ ($A >= 12$), strictly breaking the elementary $(4\/3)B$ barrier down to $(5\/4)B$ and $(6\/5)B$; and (iv) an exact algebraic Pell binomial Padé identity.

= 1. Motivation and scope

Elementary congruence methods for base-3 and base-9 digit-restricted squares (OEIS A402459 and A176189) quickly confront sparse exponential equations such as $z^2 = 3^a plus.minus 3^b + 1$ and $R^2 = 1 + 9^A + 9^B + 9^C$. While `abc`-based formalizations yield qualitative finiteness (`Set.Finite`), they are ineffective and depend on large external libraries. Conversely, elementary mod-$9$ and Archimedean root bounds stall at $C < (4\/3)B$ for base-9 weight-4 squares $R^2 = 1 + 9^A + 9^B + 9^C$.

Adapting the rational binomial and half-integer Padé core of `google-deepmind/formal-papers` (`EvertsePade.lean` and `HalfIntegerPade.lean`, Apache-2.0, reflecting the proof structure of Xuda Ye, `arXiv:2610.10660`, CC BY 4.0) to Lean `v4.35.0-rc2`, we develop a fully effective, odd-prime homogenized $[3m\/m]$ $p$-adic Padé framework in #raw("HalfPadeCore.lean") and prove six theorems in #raw("Solution.lean") with zero external conjectures.

= 2. Homogenized $[3m\/m]$ Padé core (`HalfPadeCore.lean`)

Define the rational binomial coefficient `ratChoose`, half-integer Pochhammer symbol `halfPoch`, and the standard Padé polynomials `padeP n1 n2` and `padeQ n1 n2` satisfying the order-$(n_1 + n_2 + 1)$ approximation identity (`pade_X_pow_dvd`) and rational bound (`abs_evalQ_rat_le`). Scaling by $4^(n_1)$ yields integer-coefficient polynomials `padePStar n1 n2` and `padeQStar n1 n2` specialized at $(n_1, n_2) = (3m, m)$.

#card[*Core estimates* (#raw("HalfPadeCore.lean")). For every integer $m >= 1$ and every $t in ZZ$ with $|t| >= 256$:
$ |"padePStar"(3m, m)(t)| < 64 dot 16^m dot |t|^(3m), quad |"padeQStar"(3m, m)(t)| < 458^m dot |t|^m. $
Moreover, for every odd prime $p >= 3$ and every integer $M >= 1$, `exists_pade_param_odd_prime` produces $m in NN$ with
$ M <= m, quad 16 m <= 17 M, quad v_p(binom(4m, m)) <= 4. $]

The parameter selector ensures that clearing the $p$-adic valuation $v_0 = v_p(Q_0)$ of the denominator evaluation $Q_0 = "padeQStar"(3m, m)(delta p^b)$ costs at most $4$ powers of $p$, while $m$ stays within a factor $17\/16$ of any target cutoff $M$. Note that the proof of `exists_pade_param_odd_prime` uses Mathlib's `Nat.pow_factorization_choose_le`, avoiding any prime-table computations.

= 3. Main theorems (`Challenge.lean` / `Solution.lean`)

#card[*Theorem 1* (#raw("odd_prime_trinomial_sq_elim_of_pade_bounds")). Let $p >= 3$ be prime, $1 <= b$, $b + 1 <= a$, $delta in {1, -1}$, and suppose $z^2 = p^a + delta p^b + 1$. If $P_0, Q_0 in ZZ$ and $v_0 in NN$ satisfy
$ p^(v_0) | Q_0, quad p^(v_0 + 1) divides.not Q_0, quad p^(a + 2 v_0 + 1) | P_0^2 - (1 + delta p^b) Q_0^2, $
and $|P_0| + z |Q_0| < p^(a + v_0)$, then `False`.]

*Proof idea.* From $z^2 equiv 1 + delta p^b mod p^a$ and $p^(a + 2v_0 + 1) | P_0^2 - (1 + delta p^b) Q_0^2$, we obtain $p^(a + 2v_0) | P_0^2 - z^2 Q_0^2 = (P_0 - z Q_0)(P_0 + z Q_0)$. Since $p$ is odd and $p^(v_0) || Q_0$, we cannot have $p^(v_0 + 1)$ dividing both $P_0 - z Q_0$ and $P_0 + z Q_0$ (otherwise it divides their difference $2 z Q_0$, contradicting $p divides.not z$ and $p^(v_0 + 1) divides.not Q_0$). Hence $p^(a + v_0)$ divides one of the two nonzero factors $P_0 plus.minus z Q_0$, contradicting $|P_0| + z |Q_0| < p^(a + v_0)$. #h(1fr) $square$

#card[*Theorem 2* (#raw("odd_prime_trinomial_sq_pade_bound")). Let $p >= 3$ be prime, $b >= 12$, $delta in {1, -1}$, and $z in NN$. If $z^2 = p^a + delta p^b + 1$, then $a < 29 b$.]

#card[*Theorem 3* (#raw("ternary_trinomial_sq_pade_bound")). For all $a, b, z in NN$ with $b >= 12$ and $delta in {1, -1}$, if $z^2 = 3^a + delta 3^b + 1$, then $a < 29 b$.]

Theorem 2 instantiates Theorem 1 (via the internal congruence wrapper `odd_prime_cong_sq_elim_of_pade_bounds`) with $t = delta p^b$ (so $|t| = p^b >= 3^(12) > 256$) and $m$ chosen by `exists_pade_param_odd_prime`. The explicit constants $64 dot 16^m$ and $458^m$ yield a contradiction whenever $a >= 29 b$, generalizing Szalay-type base-$p$ trinomial square bounds uniformly to all odd primes $p >= 3$ (with witness $5^2 = 3^3 + (-1) dot 3^1 + 1$ at small $b$). Theorem 3 is the immediate $p = 3$ specialization.

#card[*Theorem 4* (#raw("odd_prime_wt4_even_c_asymmetric_pade_bound")). Let $p >= 3$ be prime and $a, b, C, R in NN$ satisfy $12 <= a < b < 2C$ and $R^2 = 1 + p^a + p^b + p^(2C)$. Then
$ (13 a - 51) C < 153 a^2 + 1137 a + 408 #h(8pt) or #h(8pt) (111 a - 102) C < 64 a b + 51 a^2 + 762 a + 816. $]

#card[*Theorem 5* (#raw("base9_wt4_beats_four_thirds")). Let $A, B, C, R in NN$ satisfy $6 <= A < B < C$ and $R^2 = 1 + 9^A + 9^B + 9^C$. Then
$ 4 C < 5 B + 232 A quad and quad (12 <= A arrow.r.double 5 C < 6 B + 290 A). $]

For $R^2 = 1 + p^a + p^b + p^(2C)$, writing $R = p^C + u$ shifts the problem to the congruence $R^2 equiv 1 + p^a + p^b mod p^(2C)$. Applying the homogenized $[3m\/m]$ Padé approximant at $t = p^a$ with $p$-adic congruence depth $b$ and balancing the resulting Archimedean factor against $p^C$ yields the asymmetric disjunction of Theorem 4. The second branch has asymptotic slope $64\/111$ in $b$, i.e., $128\/111 approx 1.153$ in $B = b\/2$ when $p = 3$, $a = 2A$, and $b = 2B$. Table 1 records the improvement over the elementary $(4\/3)B$ threshold.

#block(breakable: false)[#table(
  columns: (auto, 1fr, 1fr, 1fr),
  inset: 5.5pt,
  stroke: 0.5pt + rgb("bdcbd3"),
  fill: (x, y) => if y == 0 { rgb("eff5f5") } else { none },
  [*Regime*], [*Slope in $B$*], [*Exact inequality*], [*Source*],
  [Elementary baseline], [$4\/3 approx 1.333$], [$(4\/3)B$ barrier], [Prior base-9 bound],
  [Base 9, $A >= 6$], [$5\/4 = 1.250$], [$4C < 5B + 232A$], [Theorem 5],
  [Base 9, $A >= 12$], [$6\/5 = 1.200$], [$5C < 6B + 290A$], [Theorem 5],
  [Asymptotic ($A arrow.r infinity$)], [$128\/111 approx 1.153$], [Theorem 4 ($p = 3, a = 2A, b = 2B$)], [Theorem 4],
)]

#card[*Theorem 6* (#raw("pell_binomial_pade_identity")). For every $m in NN$ and $z in ZZ$, define
$ P_m(z) = sum_(j=0)^m binom(2m+1, 2j) (1 + z)^j, quad Q_m(z) = sum_(j=0)^m binom(2m+1, 2j+1) (1 + z)^j. $
Then $P_m(z)^2 - (1 + z) Q_m(z)^2 = -z^(2m+1)$.]

Theorem 6 is proved directly in `Solution.lean` by Pascal-step induction on $(P_m, Q_m)$, matching the binomial identities for $(1 + sqrt(1 + z))^(2m+1)$ without importing quadratic-ring wrappers.

= 4. Formal verification and provenance

All six theorems are verified in a standalone Mathlib-only Lean 4 workspace (no `OAI/`, no `TauCeti`, no `megatheorem`, no `abc` conjecture):

- *Lean toolchain:* `leanprover/lean4:v4.35.0-rc2`
- *Mathlib:* commit `065356127b1dc0016f66b7283ce0ce2c4055aa55`
- *Build:* `lake build --fail-fast HalfPadeCore Challenge Solution` completed successfully (`1602` jobs), zero errors and zero warnings in #raw("HalfPadeCore.lean") and #raw("Solution.lean").
- *Forbidden-token scan:* Comment-stripped scan for `sorry|admit|axiom|native_decide` returned `[]` on both #raw("HalfPadeCore.lean") and #raw("Solution.lean").
- *Axioms:* `#print axioms` reports strictly `[propext, Classical.choice, Quot.sound]` for all six theorems in `TernaryPadeA176189`.
- *Comparator:* `lake comparator --inadvisably-no-sandbox` (sandbox disabled because `bwrap` is unavailable on the build host) reported `nanoda kernel accepts the solution`, `Lean default kernel accepts the solution`, and `Your solution is okay!`. Full transcript and digests appear in #raw("VERIFICATION.txt") and #raw("SHA256SUMS").

*Repository:* #link("https://github.com/Magicalliuning/ternary-pade-a176189")[`Magicalliuning/ternary-pade-a176189`] (Apache-2.0).

*Disclosure and attribution.* Liuning Peng directed the problem formulation, verification strategy, and publication. Google Antigravity (dual-model planning and execution) assisted substantially with Lean porting, proof construction, verification, and drafting. #raw("HalfPadeCore.lean") adapts `EvertsePade.lean` and `HalfIntegerPade.lean` from `google-deepmind/formal-papers` (Apache-2.0), whose underlying mathematics builds on Xuda Ye (`arXiv:2610.10660`, CC BY 4.0). No independent human peer review is claimed.

= References
#set text(size: 9.5pt)
#set par(leading: 0.48em, spacing: 0.44em)

[1] Google DeepMind. #link("https://github.com/google-deepmind/formal-papers")[`formal-papers` (`PaperLib/NumberTheory/UnitEquation/EvertsePade.lean` and `Diophantine/HalfIntegerPade.lean`)], Apache-2.0.

[2] Xuda Ye. `arXiv:2610.10660`, CC BY 4.0 (upstream mathematical structure for `HalfIntegerPade.lean`).

[3] OEIS Foundation. #link("https://oeis.org/A176189")[A176189] and #link("https://oeis.org/A402459")[A402459].

[4] Mathlib Community. #link("https://github.com/leanprover-community/mathlib4")[`mathlib4`], revision `065356127b1dc0016f66b7283ce0ce2c4055aa55`.

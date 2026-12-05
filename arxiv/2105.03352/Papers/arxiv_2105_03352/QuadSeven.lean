module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Maila Brucal-Hallare, Eva G. Goedhart,
Ryan Max Riley, Vaishavi Sharma, and Bianca Thompson, "Solving Quadratic and Cubic Diophantine
Equations using 2-adic Valuation Trees", arXiv:2105.03352 (v1), https://arxiv.org/abs/2105.03352.
Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original authors
is implied. See README.md. -/

public import PaperLib.NumberTheory.Padics.PolynomialValuationTree
public import Papers.arxiv_2105_03352.Defs

import Mathlib.Tactic.Positivity

/-!
# The $2$-adic Valuation Tree and Recursive Solutions for $x^2 + 7 = 2^c y$

Complete formalization of Section 2 (``) and Table 1 (``) of
Maila Brucal-Hallare, Eva G. Goedhart, Ryan Max Riley, Vaishavi Sharma, and Bianca Thompson,
*Solving Quadratic and Cubic Diophantine Equations using 2-adic Valuation Trees*
(`arXiv:2105.03352v1`).

We compute the first three levels of the $2$-adic valuation tree of $x \mapsto x^2 + 7$, prove the
general characterization of nonterminal congruence classes at every level $\ell \ge 2$ and all
branch residues at every level $\ell \ge 3$ via the recursive sequence $(x_c, y_c)$
(`Papers.arxiv_2105_03352.quadSevenX`, `Papers.arxiv_2105_03352.quadSevenY`), establish the
recursive lifting step from level $c - 1$ to level $c$, determine the exact solvability exponent
set $\{0\} \cup \{c \in \mathbb{N} \mid 3 \le c\}$ for odd-$y$ solutions of $x^2 + 7 = 2^c y$, and
verify all twenty-four rows ($3 \le c \le 26$) of the recursion table.

## Main declarations

- **First three levels of the $2$-adic valuation tree of $x^2 + 7$**:
  - `Papers.arxiv_2105_03352.padicValInt_sq_add_seven_of_even`,
    `Papers.arxiv_2105_03352.three_le_padicValInt_sq_add_seven_of_odd`,
    `Papers.arxiv_2105_03352.padicValInt_sq_add_seven_mod_eight_one`,
    `Papers.arxiv_2105_03352.padicValInt_sq_add_seven_mod_eight_seven`.
  - `Papers.arxiv_2105_03352.intTreeVertices_sq_add_seven_one`,
    `Papers.arxiv_2105_03352.nonterminalIntVertices_sq_add_seven_one`,
    `Papers.arxiv_2105_03352.intTreeVertices_sq_add_seven_two`,
    `Papers.arxiv_2105_03352.nonterminalIntVertices_sq_add_seven_two`,
    `Papers.arxiv_2105_03352.intTreeVertices_sq_add_seven_three`,
    `Papers.arxiv_2105_03352.nonterminalIntVertices_sq_add_seven_three`.
- **Tree-recursion correspondence at arbitrary level**:
  - `Papers.arxiv_2105_03352.not_isIntTerminalClass_sq_add_seven_iff`,
    `Papers.arxiv_2105_03352.mem_nonterminalIntVertices_sq_add_seven_iff`,
    `Papers.arxiv_2105_03352.setOf_two_pow_dvd_sq_add_seven_eq`.
  - `Papers.arxiv_2105_03352.nonterminalIntVertices_sq_add_seven_eq`,
    `Papers.arxiv_2105_03352.intTreeVertices_sq_add_seven_eq`,
    `Papers.arxiv_2105_03352.isLeast_nonterminalIntVertices_quadSevenX`,
    `Papers.arxiv_2105_03352.even_quadSevenY_iff_not_isIntTerminalClass`,
    `Papers.arxiv_2105_03352.odd_quadSevenY_iff_isIntTerminalClass`.
- **Recursive solution step and exponent classification for $x^2 + 7 = 2^c y$**:
  - `Papers.arxiv_2105_03352.quadSevenNext_spec`.
  - `Papers.arxiv_2105_03352.exists_isQuadTwoPowSol_seven_iff`,
    `Papers.arxiv_2105_03352.exists_pos_isQuadTwoPowSol_seven_iff`,
    `Papers.arxiv_2105_03352.isQuadTwoPowSol_seven_zero_iff`,
    `Papers.arxiv_2105_03352.quadSeven_odd_step_spec`,
    `Papers.arxiv_2105_03352.quadSeven_odd_step_even_counterexample_six`,
    `Papers.arxiv_2105_03352.quadSeven_odd_step_repaired_isQuadTwoPowSol`.
  - `Papers.arxiv_2105_03352.quadSevenPair_table_values`.

## Source correspondence

- Section 2 (``, `arXiv:2105.03352v1`):
  - Level-1 through level-3 valuation and vertex calculations (Figures 1--3,
    ``, ``, ``, equations
    `` and ``):
    `Papers.arxiv_2105_03352.padicValInt_sq_add_seven_of_even`,
    `Papers.arxiv_2105_03352.three_le_padicValInt_sq_add_seven_of_odd`,
    `Papers.arxiv_2105_03352.padicValInt_sq_add_seven_mod_eight_one`,
    `Papers.arxiv_2105_03352.padicValInt_sq_add_seven_mod_eight_seven`,
    `Papers.arxiv_2105_03352.intTreeVertices_sq_add_seven_one`,
    `Papers.arxiv_2105_03352.nonterminalIntVertices_sq_add_seven_one`,
    `Papers.arxiv_2105_03352.intTreeVertices_sq_add_seven_two`,
    `Papers.arxiv_2105_03352.nonterminalIntVertices_sq_add_seven_two`,
    `Papers.arxiv_2105_03352.intTreeVertices_sq_add_seven_three`,
    `Papers.arxiv_2105_03352.nonterminalIntVertices_sq_add_seven_three`.
  - Proposition 2.1 (``):
    `Papers.arxiv_2105_03352.not_isIntTerminalClass_sq_add_seven_iff`,
    `Papers.arxiv_2105_03352.mem_nonterminalIntVertices_sq_add_seven_iff`,
    `Papers.arxiv_2105_03352.setOf_two_pow_dvd_sq_add_seven_eq`,
    `Papers.arxiv_2105_03352.nonterminalIntVertices_sq_add_seven_eq`,
    `Papers.arxiv_2105_03352.intTreeVertices_sq_add_seven_eq`,
    `Papers.arxiv_2105_03352.isLeast_nonterminalIntVertices_quadSevenX`,
    `Papers.arxiv_2105_03352.even_quadSevenY_iff_not_isIntTerminalClass`,
    `Papers.arxiv_2105_03352.odd_quadSevenY_iff_isIntTerminalClass`.
  - Corollary 2.2 (``):
    `Papers.arxiv_2105_03352.quadSevenNext_spec`.
  - Unlabelled Theorem 2.3 (`main.tex`, line 397):
    `Papers.arxiv_2105_03352.exists_isQuadTwoPowSol_seven_iff`,
    `Papers.arxiv_2105_03352.exists_pos_isQuadTwoPowSol_seven_iff`,
    `Papers.arxiv_2105_03352.isQuadTwoPowSol_seven_zero_iff`,
    `Papers.arxiv_2105_03352.quadSeven_odd_step_spec`,
    `Papers.arxiv_2105_03352.quadSeven_odd_step_even_counterexample_six`,
    `Papers.arxiv_2105_03352.quadSeven_odd_step_repaired_isQuadTwoPowSol`.
- Section 6 (``, Table 1 ``, `arXiv:2105.03352v1`):
  - Example recursion values for $3 \le c \le 26$:
    `Papers.arxiv_2105_03352.quadSevenPair_table_values`.

## Formalization Notes

- **Parity of $y_c$ in the odd-step formula of Theorem 2.3 (`main.tex`, line 397, and Table 1
  ``, `arXiv:2105.03352v1`)**: The first claim of Theorem 2.3 — that
  $x^2 + 7 = 2^c y$ with $y$ odd has integer solutions precisely when $c = 0$ or $c \ge 3$ — holds
  as stated (`Papers.arxiv_2105_03352.exists_isQuadTwoPowSol_seven_iff`). For the second claim,
  starting from an odd-$y$ solution $(x_{c - 1}, y_{c - 1})$ of $x^2 + 7 = 2^{c - 1} y$ with
  $c \ge 4$, setting $x_c = 2^{c - 2} - x_{c - 1}$ and $y_c = (x_c^2 + 7) / 2^c$ always produces a
  positive integer $y_c$ satisfying $x_c^2 + 7 = 2^c y_c$
  (`Papers.arxiv_2105_03352.quadSeven_odd_step_spec`), but $y_c$ can be even rather than odd: at
  $c = 6$ from $(x_5, y_5) = (5, 1)$, this formula gives $(x_6, y_6) = (11, 2)$ with $2 \mid y_6$
  (matching the $c = 6$ row of Table 1; see
  `Papers.arxiv_2105_03352.quadSeven_odd_step_even_counterexample_six`).
  Testing both sign lifts $x_1 = 2^{c - 2} - x_{c - 1}$ and $x_2 = 2^{c - 2} + x_{c - 1}$ repairs
  the odd-$y$ requirement at every level $c \ge 4$: their quotients $y_1, y_2$ differ by the odd
  integer $x_{c - 1}$, so one of $(x_1, y_1)$ or $(x_2, y_2)$ always has $y_i$ odd
  (`Papers.arxiv_2105_03352.quadSeven_odd_step_repaired_isQuadTwoPowSol`).
-/

public section

namespace Papers.arxiv_2105_03352

/-! ### Explicit valuations and the first three levels of the $2$-adic valuation tree -/

/-- For every even integer $x$, the integer $x^2 + 7$ is odd and therefore has $2$-adic valuation
$0$. -/
theorem padicValInt_sq_add_seven_of_even {x : ℤ} (hx : Even x) :
    padicValInt 2 (x ^ 2 + 7) = 0 := by
  obtain ⟨k, rfl⟩ := hx
  apply padicValInt.eq_zero_of_not_dvd
  rintro ⟨m, hm⟩
  have hodd : (k + k) ^ 2 + 7 = 2 * (2 * k ^ 2 + 3) + 1 := by ring
  omega

/-- For every odd integer $x$, $x^2 + 7$ is divisible by $8$ and hence satisfies
$3 \le \nu_2(x^2 + 7)$. -/
theorem three_le_padicValInt_sq_add_seven_of_odd {x : ℤ} (hx : Odd x) :
    3 ≤ padicValInt 2 (x ^ 2 + 7) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨n, rfl⟩ := hx
  have hdvd : ((2 : ℕ) : ℤ) ^ 3 ∣ (2 * n + 1) ^ 2 + 7 := by
    rcases Int.even_or_odd n with ⟨k, rfl⟩ | ⟨k, rfl⟩
    · exact ⟨2 * k ^ 2 + k + 1, by ring⟩
    · exact ⟨2 * k ^ 2 + 3 * k + 2, by ring⟩
  have hne : (2 * n + 1) ^ 2 + 7 ≠ 0 := by
    have hpos : 0 < (2 * n + 1) ^ 2 + 7 := by positivity
    exact hpos.ne'
  exact ((padicValInt_dvd_iff 3 ((2 * n + 1) ^ 2 + 7)).mp hdvd).resolve_left hne

/-- Every integer $x \equiv 1 \pmod{8}$ satisfies $\nu_2(x^2 + 7) = 3$. -/
theorem padicValInt_sq_add_seven_mod_eight_one {x : ℤ} (hx : x ≡ 1 [ZMOD 8]) :
    padicValInt 2 (x ^ 2 + 7) = 3 := by
  obtain ⟨n, hn⟩ := hx.symm.dvd
  have hx_eq : x = 8 * n + 1 := by linarith
  have hsol : IsQuadTwoPowSol 7 x (8 * n ^ 2 + 2 * n + 1) 3 := by
    rw [isQuadTwoPowSol_iff]
    refine ⟨?_, by rw [hx_eq]; ring⟩
    rintro ⟨m, hm⟩
    omega
  exact (isQuadTwoPowSol_iff_padicValInt.mp hsol).2.1

/-- Every integer $x \equiv 7 \pmod{8}$ satisfies $\nu_2(x^2 + 7) = 3$. -/
theorem padicValInt_sq_add_seven_mod_eight_seven {x : ℤ} (hx : x ≡ 7 [ZMOD 8]) :
    padicValInt 2 (x ^ 2 + 7) = 3 := by
  have hneg : -x ≡ 1 [ZMOD 8] := by
    obtain ⟨n, hn⟩ := hx.symm.dvd
    rw [Int.modEq_iff_dvd]
    exact ⟨n + 1, by linarith⟩
  have hsq : (-x) ^ 2 + 7 = x ^ 2 + 7 := by ring
  rw [← hsq]
  exact padicValInt_sq_add_seven_mod_eight_one hneg

private lemma odd_of_two_dvd_sq_add_seven {x : ℤ} (hdvd : (2 : ℤ) ∣ x ^ 2 + 7) : Odd x := by
  rcases Int.even_or_odd x with ⟨k, rfl⟩ | hodd
  · exfalso
    obtain ⟨m, hm⟩ := hdvd
    have h : (k + k) ^ 2 + 7 = 2 * (2 * k ^ 2 + 3) + 1 := by ring
    omega
  · exact hodd

private lemma intTreeVertices_two_succ (f : ℤ → ℤ) (ℓ : ℕ) :
    Padic.intTreeVertices f 2 (ℓ + 1) =
      {b : ℤ | ∃ a ∈ Padic.nonterminalIntVertices f 2 ℓ,
        b = a ∨ b = a + (2 : ℤ) ^ ℓ} := by
  ext b
  rw [Padic.intTreeVertices_succ]
  simp only [Set.mem_ofPred_eq, Padic.mem_nonterminalIntVertices_iff]
  constructor
  · rintro ⟨a, ha, hnt, j, hj, rfl⟩
    have hj01 : j = 0 ∨ j = 1 := by omega
    rcases hj01 with rfl | rfl
    · exact ⟨a, ⟨ha, hnt⟩, Or.inl (by ring)⟩
    · exact ⟨a, ⟨ha, hnt⟩, Or.inr (by push_cast; ring)⟩
  · rintro ⟨a, ⟨ha, hnt⟩, hb | hb⟩
    · exact ⟨a, ha, hnt, 0, by decide, by rw [hb]; ring⟩
    · exact ⟨a, ha, hnt, 1, by decide, by rw [hb]; push_cast; ring⟩

private lemma not_isIntTerminalClass_sq_add_seven_zero :
    ¬ Padic.IsIntTerminalClass (fun x ↦ x ^ 2 + 7) 2 0 0 := by
  rw [Padic.isIntTerminalClass_iff]
  rintro ⟨v, hv⟩
  have h0 : padicValInt 2 ((0 : ℤ) ^ 2 + 7) = 0 :=
    padicValInt_sq_add_seven_of_even ⟨0, rfl⟩
  have h1 : padicValInt 2 ((1 : ℤ) ^ 2 + 7) = 3 :=
    padicValInt_sq_add_seven_mod_eight_one Int.ModEq.rfl
  have hv0 := (hv 0 (by simp)).2
  have hv1 := (hv 1 (by simp)).2
  omega

/-- Level $1$ of the $2$-adic valuation tree of $x^2 + 7$ consists of the residues $\{0, 1\}$. -/
theorem intTreeVertices_sq_add_seven_one :
    Padic.intTreeVertices (fun x ↦ x ^ 2 + 7) 2 1 = {0, 1} := by
  rw [intTreeVertices_two_succ]
  ext b
  simp only [Set.mem_ofPred_eq, Padic.mem_nonterminalIntVertices_iff, Padic.intTreeVertices_zero,
    Set.mem_singleton_iff, pow_zero, Set.mem_insert_iff]
  constructor
  · rintro ⟨a, ⟨rfl, _⟩, hb⟩
    simpa using hb
  · intro hb
    exact ⟨0, ⟨rfl, not_isIntTerminalClass_sq_add_seven_zero⟩, by simpa using hb⟩

/-! ### Characterization of nonterminal vertices and recursive branch residues -/

private lemma sq_add_seven_modEq_succ_of_modEq {ℓ : ℕ} (hℓ : 1 ≤ ℓ) {x r : ℤ}
    (hx : x ≡ r [ZMOD (2 : ℤ) ^ ℓ]) :
    x ^ 2 + 7 ≡ r ^ 2 + 7 [ZMOD (2 : ℤ) ^ (ℓ + 1)] := by
  obtain ⟨k, hk⟩ := hx.symm.dvd
  have hx_eq : x = r + (2 : ℤ) ^ ℓ * k := by linarith
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hℓ
  rw [Int.modEq_iff_dvd]
  refine ⟨-(r * k + (2 : ℤ) ^ m * k ^ 2), ?_⟩
  have hp1 : (2 : ℤ) ^ (m + 1) = 2 * (2 : ℤ) ^ m := by rw [pow_add]; ring
  have hp2 : (2 : ℤ) ^ (m + 1 + 1) = 4 * (2 : ℤ) ^ m := by rw [pow_add]; ring
  rw [hx_eq, hp1, hp2]
  ring

/-- At any level $\ell \ge 1$, the integer congruence class $r + 2^\ell \mathbb{Z}$ is nonterminal
for $x \mapsto x^2 + 7$ if and only if $2^{\ell + 1} \mid r^2 + 7$. -/
theorem not_isIntTerminalClass_sq_add_seven_iff {ℓ : ℕ} (hℓ : 1 ≤ ℓ) {r : ℤ} :
    ¬ Padic.IsIntTerminalClass (fun x ↦ x ^ 2 + 7) 2 ℓ r ↔
      (2 : ℤ) ^ (ℓ + 1) ∣ (r ^ 2 + 7) := by
  constructor
  · intro hnt
    by_contra hndvd
    refine hnt ?_
    let v := padicValInt 2 (r ^ 2 + 7)
    have hr_pos : 0 < r ^ 2 + 7 := by positivity
    have hv_lt : v < ℓ + 1 := by
      by_contra! hge
      exact hndvd (dvd_trans (pow_dvd_pow (2 : ℤ) hge) (padicValInt_dvd (r ^ 2 + 7)))
    set y₀ := (r ^ 2 + 7) / (2 : ℤ) ^ v
    have hsol_r : IsQuadTwoPowSol 7 r y₀ v :=
      isQuadTwoPowSol_iff_padicValInt.mpr ⟨hr_pos.ne', rfl, rfl⟩
    rcases isQuadTwoPowSol_iff.mp hsol_r with ⟨hy₀_ndvd, hr_eq⟩
    rw [Padic.isIntTerminalClass_iff]
    refine ⟨v, fun x hx ↦ ?_⟩
    have hmod_succ := sq_add_seven_modEq_succ_of_modEq hℓ hx
    have hmod_v : x ^ 2 + 7 ≡ r ^ 2 + 7 [ZMOD (2 : ℤ) ^ (v + 1)] :=
      hmod_succ.of_dvd (pow_dvd_pow (2 : ℤ) hv_lt)
    obtain ⟨t, ht⟩ := hmod_v.symm.dvd
    have hx_eq : x ^ 2 + 7 = (2 : ℤ) ^ v * (y₀ + 2 * t) := by
      have hsub : x ^ 2 + 7 = (r ^ 2 + 7) + (2 : ℤ) ^ (v + 1) * t := by linarith
      rw [hsub, hr_eq, pow_succ]
      ring
    have hsol_x : IsQuadTwoPowSol 7 x (y₀ + 2 * t) v := by
      rw [isQuadTwoPowSol_iff]
      refine ⟨?_, hx_eq⟩
      rintro ⟨m, hm⟩
      exact hy₀_ndvd ⟨m - t, by linarith⟩
    have hx_val := isQuadTwoPowSol_iff_padicValInt.mp hsol_x
    exact ⟨hx_val.1, hx_val.2.1⟩
  · intro hdvd ht
    rcases Padic.isIntTerminalClass_iff.mp ht with ⟨v, hv⟩
    have hr_odd : Odd r :=
      odd_of_two_dvd_sq_add_seven (dvd_trans (dvd_pow_self (2 : ℤ) (by omega)) hdvd)
    rcases eq_or_lt_of_le hℓ with rfl | hℓ2
    · obtain ⟨k, hk⟩ := hr_odd
      have h1_mod : (1 : ℤ) ≡ r [ZMOD (2 : ℤ) ^ 1] := by
        rw [Int.modEq_iff_dvd]
        exact ⟨k, by linarith⟩
      have h3_mod : (3 : ℤ) ≡ r [ZMOD (2 : ℤ) ^ 1] := by
        rw [Int.modEq_iff_dvd]
        exact ⟨k - 1, by linarith⟩
      have hv1 : padicValInt 2 ((1 : ℤ) ^ 2 + 7) = 3 :=
        padicValInt_sq_add_seven_mod_eight_one Int.ModEq.rfl
      have hsol3 : IsQuadTwoPowSol 7 3 1 4 := by
        rw [isQuadTwoPowSol_iff]
        exact ⟨by omega, by norm_num⟩
      have hv3 : padicValInt 2 ((3 : ℤ) ^ 2 + 7) = 4 :=
        (isQuadTwoPowSol_iff_padicValInt.mp hsol3).2.1
      have h_eq1 := (hv 1 h1_mod).2
      have h_eq3 := (hv 3 h3_mod).2
      omega
    · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' (Nat.succ_le_of_lt hℓ2)
      obtain ⟨q₀, hq₀⟩ := hdvd
      obtain ⟨a, ha⟩ := hr_odd
      let x₁ : ℤ := r + (2 : ℤ) ^ (m + 2)
      let q₁ : ℤ := q₀ + r + (2 : ℤ) ^ (m + 1)
      have hx₁_eq : x₁ ^ 2 + 7 = (2 : ℤ) ^ (m + 2 + 1) * q₁ := by
        dsimp only [x₁, q₁]
        have hp1 : (2 : ℤ) ^ (m + 1) = 2 * (2 : ℤ) ^ m := by rw [pow_add]; ring
        have hp2 : (2 : ℤ) ^ (m + 2) = 4 * (2 : ℤ) ^ m := by rw [pow_add]; ring
        have hp3 : (2 : ℤ) ^ (m + 2 + 1) = 8 * (2 : ℤ) ^ m := by rw [pow_add]; ring
        calc
          (r + (2 : ℤ) ^ (m + 2)) ^ 2 + 7
              = (r ^ 2 + 7) + 2 * (2 : ℤ) ^ (m + 2) * r + ((2 : ℤ) ^ (m + 2)) ^ 2 := by ring
          _ = (2 : ℤ) ^ (m + 2 + 1) * (q₀ + r + (2 : ℤ) ^ (m + 1)) := by
              rw [hq₀, hp1, hp2, hp3]; ring
      have hx₀_mod : r ≡ r [ZMOD (2 : ℤ) ^ (m + 2)] := Int.ModEq.rfl
      have hx₁_mod : x₁ ≡ r [ZMOD (2 : ℤ) ^ (m + 2)] := by
        rw [Int.modEq_iff_dvd]
        exact ⟨-1, by dsimp only [x₁]; ring⟩
      have hpow_ne : (2 : ℤ) ^ (m + 2 + 1) ≠ 0 := pow_ne_zero _ (by decide)
      have hq₀_div : q₀ = (r ^ 2 + 7) / (2 : ℤ) ^ (m + 2 + 1) := by
        rw [hq₀, Int.mul_ediv_cancel_left _ hpow_ne]
      have hq₁_div : q₁ = (x₁ ^ 2 + 7) / (2 : ℤ) ^ (m + 2 + 1) := by
        rw [hx₁_eq, Int.mul_ediv_cancel_left _ hpow_ne]
      have hdiff : q₁ - q₀ = 2 * (a + (2 : ℤ) ^ m) + 1 := by
        dsimp only [q₁]
        have hp1 : (2 : ℤ) ^ (m + 1) = 2 * (2 : ℤ) ^ m := by rw [pow_add]; ring
        rw [hp1, ha]
        ring
      by_cases hq₀_dvd : (2 : ℤ) ∣ q₀
      · have hq₁_ndvd : ¬ ((2 : ℤ) ∣ q₁) := by
          obtain ⟨s, hs⟩ := hq₀_dvd
          rintro ⟨t, ht⟩
          omega
        have hsol₁ : IsQuadTwoPowSol 7 x₁ q₁ (m + 2 + 1) :=
          isQuadTwoPowSol_iff.mpr ⟨hq₁_ndvd, hx₁_eq⟩
        have hv_eq : v = m + 2 + 1 := by
          have hval₁ := (isQuadTwoPowSol_iff_padicValInt.mp hsol₁).2.1
          have hv₁ := (hv x₁ hx₁_mod).2
          omega
        rcases hv r hx₀_mod with ⟨hr_ne, hr_val⟩
        have hsol₀ : IsQuadTwoPowSol 7 r q₀ (m + 2 + 1) :=
          isQuadTwoPowSol_iff_padicValInt.mpr ⟨hr_ne, hr_val.trans hv_eq, hq₀_div⟩
        exact (isQuadTwoPowSol_iff.mp hsol₀).1 hq₀_dvd
      · have hq₁_dvd : (2 : ℤ) ∣ q₁ := by
          rcases Int.even_or_odd q₀ with ⟨s, hs⟩ | ⟨s, hs⟩
          · exact absurd ⟨s, by linarith⟩ hq₀_dvd
          · exact ⟨s + a + (2 : ℤ) ^ m + 1, by linarith⟩
        have hsol₀ : IsQuadTwoPowSol 7 r q₀ (m + 2 + 1) :=
          isQuadTwoPowSol_iff.mpr ⟨hq₀_dvd, hq₀⟩
        have hv_eq : v = m + 2 + 1 := by
          have hval₀ := (isQuadTwoPowSol_iff_padicValInt.mp hsol₀).2.1
          have hv₀ := (hv r hx₀_mod).2
          omega
        rcases hv x₁ hx₁_mod with ⟨hx₁_ne, hx₁_val⟩
        have hsol₁ : IsQuadTwoPowSol 7 x₁ q₁ (m + 2 + 1) :=
          isQuadTwoPowSol_iff_padicValInt.mpr ⟨hx₁_ne, hx₁_val.trans hv_eq, hq₁_div⟩
        exact (isQuadTwoPowSol_iff.mp hsol₁).1 hq₁_dvd

/-- The sole nonterminal vertex at level $1$ of the $2$-adic valuation tree of $x^2 + 7$ is $1$. -/
theorem nonterminalIntVertices_sq_add_seven_one :
    Padic.nonterminalIntVertices (fun x ↦ x ^ 2 + 7) 2 1 = {1} := by
  ext b
  rw [Padic.mem_nonterminalIntVertices_iff, intTreeVertices_sq_add_seven_one,
    not_isIntTerminalClass_sq_add_seven_iff le_rfl]
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨rfl | rfl, hdvd⟩
    · exfalso
      norm_num at hdvd
    · rfl
  · rintro rfl
    exact ⟨Or.inr rfl, by norm_num⟩

/-- At every level $\ell \ge 1$, an integer $r$ is a nonterminal vertex of the $2$-adic valuation
tree of $x^2 + 7$ if and only if $0 \le r < 2^\ell$ and $2^{\ell + 1} \mid r^2 + 7$. -/
theorem mem_nonterminalIntVertices_sq_add_seven_iff {ℓ : ℕ} (hℓ : 1 ≤ ℓ) {r : ℤ} :
    r ∈ Padic.nonterminalIntVertices (fun x ↦ x ^ 2 + 7) 2 ℓ ↔
      0 ≤ r ∧ r < (2 : ℤ) ^ ℓ ∧ (2 : ℤ) ^ (ℓ + 1) ∣ (r ^ 2 + 7) := by
  induction ℓ, hℓ using Nat.le_induction generalizing r with
  | base =>
    rw [nonterminalIntVertices_sq_add_seven_one, Set.mem_singleton_iff]
    constructor
    · rintro rfl
      exact ⟨by norm_num, by norm_num, by norm_num⟩
    · rintro ⟨hr0, hr2, hdvd⟩
      have h01 : r = 0 ∨ r = 1 := by norm_num at hr2; omega
      rcases h01 with rfl | rfl
      · norm_num at hdvd
      · rfl
  | succ ℓ hℓ ih =>
    rw [Padic.mem_nonterminalIntVertices_iff, not_isIntTerminalClass_sq_add_seven_iff (by omega)]
    constructor
    · rintro ⟨hmem, hdvd⟩
      exact ⟨Padic.nonneg_of_mem_intTreeVertices hmem,
        Padic.lt_of_mem_intTreeVertices (by decide) hmem, hdvd⟩
    · rintro ⟨hr0, hr_lt, hdvd⟩
      refine ⟨?_, hdvd⟩
      rw [intTreeVertices_two_succ]
      simp only [Set.mem_ofPred_eq]
      have hdvd_prev : (2 : ℤ) ^ (ℓ + 1) ∣ (r ^ 2 + 7) :=
        dvd_trans (pow_dvd_pow (2 : ℤ) (Nat.le_succ (ℓ + 1))) hdvd
      by_cases hlt : r < (2 : ℤ) ^ ℓ
      · exact ⟨r, ih.mpr ⟨hr0, hlt, hdvd_prev⟩, Or.inl rfl⟩
      · push Not at hlt
        let a : ℤ := r - (2 : ℤ) ^ ℓ
        have ha_lt : a < (2 : ℤ) ^ ℓ := by
          have hp : (2 : ℤ) ^ (ℓ + 1) = 2 * (2 : ℤ) ^ ℓ := by ring
          dsimp only [a]
          linarith
        have hmod : r ≡ a [ZMOD (2 : ℤ) ^ ℓ] := by
          rw [Int.modEq_iff_dvd]
          exact ⟨-1, by dsimp only [a]; ring⟩
        have hcong := sq_add_seven_modEq_succ_of_modEq hℓ hmod
        have ha_dvd : (2 : ℤ) ^ (ℓ + 1) ∣ (a ^ 2 + 7) :=
          (Int.ModEq.dvd_iff hcong).mp hdvd_prev
        exact ⟨a, ih.mpr ⟨by dsimp only [a]; linarith, ha_lt, ha_dvd⟩,
          Or.inr (by dsimp only [a]; ring)⟩

private lemma two_pow_dvd_of_dvd_mul_of_not_two_dvd {k : ℕ} {a b : ℤ}
    (hb : ¬ ((2 : ℤ) ∣ b)) (hdvd : (2 : ℤ) ^ k ∣ a * b) : (2 : ℤ) ^ k ∣ a := by
  induction k generalizing a with
  | zero => simp
  | succ k ih =>
    have h2 : (2 : ℤ) ∣ a * b := dvd_trans (dvd_pow_self (2 : ℤ) (by omega)) hdvd
    have ha_even : Even a := by
      rcases Int.even_or_odd a with ha | ⟨m, rfl⟩
      · exact ha
      · exfalso
        rcases Int.even_or_odd b with ⟨n, rfl⟩ | ⟨n, rfl⟩
        · exact hb ⟨n, by ring⟩
        · obtain ⟨t, ht⟩ := h2
          have hprod : (2 * m + 1) * (2 * n + 1) = 2 * (2 * m * n + m + n) + 1 := by ring
          omega
    obtain ⟨m, rfl⟩ := ha_even
    obtain ⟨t, ht⟩ := hdvd
    have hm_dvd : (2 : ℤ) ^ k ∣ m * b := by
      refine ⟨t, ?_⟩
      have hmul : 2 * (m * b) = 2 * ((2 : ℤ) ^ k * t) := by
        calc
          2 * (m * b) = (m + m) * b := by ring
          _ = (2 : ℤ) ^ (k + 1) * t := ht
          _ = 2 * ((2 : ℤ) ^ k * t) := by rw [pow_succ]; ring
      exact mul_left_cancel₀ (by decide) hmul
    obtain ⟨s, hs⟩ := ih hm_dvd
    exact ⟨s, by rw [hs, pow_succ]; ring⟩

/-- For every $c \ge 3$, the integers $r \in [0, 2^{c - 1})$ satisfying $2^c \mid r^2 + 7$ are
precisely $x_c$ (`quadSevenX c`) and $2^{c - 1} - x_c$. -/
theorem setOf_two_pow_dvd_sq_add_seven_eq {c : ℕ} (hc : 3 ≤ c) :
    {r : ℤ | 0 ≤ r ∧ r < (2 : ℤ) ^ (c - 1) ∧ (2 : ℤ) ^ c ∣ (r ^ 2 + 7)} =
      {quadSevenX c, (2 : ℤ) ^ (c - 1) - quadSevenX c} := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hc
  have hc_ge : 3 ≤ m + 3 := by omega
  have hsub1 : m + 3 - 1 = m + 2 := by omega
  have hsub2 : m + 3 - 2 = m + 1 := by omega
  rw [hsub1]
  set x₀ := quadSevenX (m + 3)
  have hx₀_pos : 0 < x₀ := quadSevenX_pos hc_ge
  have hx₀_lt : x₀ < (2 : ℤ) ^ (m + 1) := by simpa [hsub2] using quadSevenX_lt hc_ge
  have hx₀_odd : Odd x₀ := odd_quadSevenX hc_ge
  have hx₀_dvd : (2 : ℤ) ^ (m + 3) ∣ (x₀ ^ 2 + 7) :=
    ⟨quadSevenY (m + 3), quadSevenX_sq_add_seven hc_ge⟩
  have hp2_lt : (2 : ℤ) ^ (m + 1) < (2 : ℤ) ^ (m + 2) := by
    have hp : (2 : ℤ) ^ (m + 2) = 2 * (2 : ℤ) ^ (m + 1) := by ring
    have hpos : 0 < (2 : ℤ) ^ (m + 1) := by positivity
    linarith
  ext r
  simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨hr0, hr_lt, hr_dvd⟩
    have hr_odd : Odd r :=
      odd_of_two_dvd_sq_add_seven (dvd_trans (dvd_pow_self (2 : ℤ) (by omega)) hr_dvd)
    obtain ⟨u, hu⟩ := hr_odd
    obtain ⟨v, hv⟩ := hx₀_odd
    let A : ℤ := u - v
    let B : ℤ := u + v + 1
    have hA : r - x₀ = 2 * A := by dsimp only [A]; linarith
    have hB : r + x₀ = 2 * B := by dsimp only [B]; linarith
    have hprod_dvd : (2 : ℤ) ^ (m + 3) ∣ 4 * (A * B) := by
      have hdiff : 4 * (A * B) = (r ^ 2 + 7) - (x₀ ^ 2 + 7) := by
        calc
          4 * (A * B) = (2 * A) * (2 * B) := by ring
          _ = (r - x₀) * (r + x₀) := by rw [← hA, ← hB]
          _ = (r ^ 2 + 7) - (x₀ ^ 2 + 7) := by ring
      rw [hdiff]
      exact dvd_sub hr_dvd hx₀_dvd
    have hAB_dvd : (2 : ℤ) ^ (m + 1) ∣ A * B := by
      obtain ⟨t, ht⟩ := hprod_dvd
      refine ⟨t, ?_⟩
      have hp : (2 : ℤ) ^ (m + 3) = 4 * (2 : ℤ) ^ (m + 1) := by rw [pow_add]; ring
      rw [hp] at ht
      linarith
    have hBA_diff : B - A = 2 * v + 1 := by dsimp only [A, B]; ring
    by_cases hB_dvd : (2 : ℤ) ∣ B
    · have hA_ndvd : ¬ ((2 : ℤ) ∣ A) := by
        obtain ⟨s, hs⟩ := hB_dvd
        rintro ⟨w, hw⟩
        omega
      have hB_pow : (2 : ℤ) ^ (m + 1) ∣ B :=
        two_pow_dvd_of_dvd_mul_of_not_two_dvd hA_ndvd (mul_comm A B ▸ hAB_dvd)
      obtain ⟨q, hq⟩ := hB_pow
      have hsum_eq : r + x₀ = (2 : ℤ) ^ (m + 2) * q := by
        rw [hB, hq]
        ring
      have hsum_pos : 0 < r + x₀ := by linarith
      have hsum_ub : r + x₀ < 2 * (2 : ℤ) ^ (m + 2) := by linarith
      have hpow_pos : 0 < (2 : ℤ) ^ (m + 2) := by positivity
      have hq_pos : 0 < q := pos_of_mul_pos_right (hsum_eq ▸ hsum_pos) hpow_pos.le
      have hq_lt : q < 2 := by
        by_contra! hge
        have hle : (2 : ℤ) ^ (m + 2) * 2 ≤ (2 : ℤ) ^ (m + 2) * q :=
          mul_le_mul_of_nonneg_left hge hpow_pos.le
        linarith
      have hq1 : q = 1 := by omega
      rw [hq1, mul_one] at hsum_eq
      exact Or.inr (by linarith)
    · have hA_pow : (2 : ℤ) ^ (m + 1) ∣ A :=
        two_pow_dvd_of_dvd_mul_of_not_two_dvd hB_dvd hAB_dvd
      obtain ⟨q, hq⟩ := hA_pow
      have hdiff_eq : r - x₀ = (2 : ℤ) ^ (m + 2) * q := by
        rw [hA, hq]
        ring
      have hpow_pos : 0 < (2 : ℤ) ^ (m + 2) := by positivity
      have hq_gt : -1 < q := by
        by_contra! hle
        have hmul : (2 : ℤ) ^ (m + 2) * q ≤ (2 : ℤ) ^ (m + 2) * (-1) :=
          mul_le_mul_of_nonneg_left hle hpow_pos.le
        linarith
      have hq_lt : q < 1 := by
        by_contra! hge
        have hmul : (2 : ℤ) ^ (m + 2) * 1 ≤ (2 : ℤ) ^ (m + 2) * q :=
          mul_le_mul_of_nonneg_left hge hpow_pos.le
        linarith
      have hq0 : q = 0 := by omega
      rw [hq0, mul_zero] at hdiff_eq
      exact Or.inl (by linarith)
  · rintro (rfl | rfl)
    · exact ⟨hx₀_pos.le, lt_trans hx₀_lt hp2_lt, hx₀_dvd⟩
    · refine ⟨by linarith, by linarith, ?_⟩
      obtain ⟨y₀, hy₀⟩ := hx₀_dvd
      refine ⟨2 * (2 : ℤ) ^ m - x₀ + y₀, ?_⟩
      have hp2 : (2 : ℤ) ^ (m + 2) = 4 * (2 : ℤ) ^ m := by rw [pow_add]; ring
      have hp3 : (2 : ℤ) ^ (m + 3) = 8 * (2 : ℤ) ^ m := by rw [pow_add]; ring
      calc
        ((2 : ℤ) ^ (m + 2) - x₀) ^ 2 + 7
            = ((2 : ℤ) ^ (m + 2)) ^ 2 - 2 * (2 : ℤ) ^ (m + 2) * x₀ + (x₀ ^ 2 + 7) := by ring
        _ = (2 : ℤ) ^ (m + 3) * (2 * (2 : ℤ) ^ m - x₀ + y₀) := by
            rw [hy₀, hp2, hp3]; ring

/-- At every level $\ell \ge 2$, the nonterminal vertices of the $2$-adic valuation tree of
$x^2 + 7$ are precisely $\{x_{\ell + 1}, 2^\ell - x_{\ell + 1}\}$. -/
theorem nonterminalIntVertices_sq_add_seven_eq {ℓ : ℕ} (hℓ : 2 ≤ ℓ) :
    Padic.nonterminalIntVertices (fun x ↦ x ^ 2 + 7) 2 ℓ =
      {quadSevenX (ℓ + 1), (2 : ℤ) ^ ℓ - quadSevenX (ℓ + 1)} := by
  have hc : 3 ≤ ℓ + 1 := by omega
  have hset := setOf_two_pow_dvd_sq_add_seven_eq hc
  simp only [Nat.add_sub_cancel] at hset
  rw [← hset]
  ext r
  rw [mem_nonterminalIntVertices_sq_add_seven_iff (by omega)]
  rfl

/-- At every level $\ell \ge 3$, the vertices of the $2$-adic valuation tree of $x^2 + 7$ are
precisely the four symmetric branch residues
$\{x_\ell, x_\ell + 2^{\ell - 1}, 2^{\ell - 1} - x_\ell, 2^\ell - x_\ell\}$. -/
theorem intTreeVertices_sq_add_seven_eq {ℓ : ℕ} (hℓ : 3 ≤ ℓ) :
    Padic.intTreeVertices (fun x ↦ x ^ 2 + 7) 2 ℓ =
      {quadSevenX ℓ, quadSevenX ℓ + (2 : ℤ) ^ (ℓ - 1),
        (2 : ℤ) ^ (ℓ - 1) - quadSevenX ℓ, (2 : ℤ) ^ ℓ - quadSevenX ℓ} := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hℓ
  have hsub1 : m + 3 - 1 = m + 2 := by omega
  have hsub2 : m + 2 + 1 = m + 3 := by omega
  rw [hsub1, intTreeVertices_two_succ (fun x ↦ x ^ 2 + 7) (m + 2),
    nonterminalIntVertices_sq_add_seven_eq (ℓ := m + 2) (by omega), hsub2]
  have hp : (2 : ℤ) ^ (m + 3) = 2 * (2 : ℤ) ^ (m + 2) := by rw [pow_succ]; ring
  ext b
  simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff, exists_eq_or_imp,
    exists_eq_left]
  rw [hp]
  omega

/-- At every level $\ell \ge 2$, the recursive coordinate $x_{\ell + 1}$ (`quadSevenX (ℓ + 1)`) is
the least nonterminal vertex of the $2$-adic valuation tree of $x^2 + 7$. -/
theorem isLeast_nonterminalIntVertices_quadSevenX {ℓ : ℕ} (hℓ : 2 ≤ ℓ) :
    IsLeast (Padic.nonterminalIntVertices (fun x ↦ x ^ 2 + 7) 2 ℓ) (quadSevenX (ℓ + 1)) := by
  rw [nonterminalIntVertices_sq_add_seven_eq hℓ]
  refine ⟨Set.mem_insert _ _, ?_⟩
  rintro b (rfl | rfl)
  · exact le_rfl
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hℓ
    have hx_lt : quadSevenX (m + 2 + 1) < (2 : ℤ) ^ (m + 1) := by
      simpa using quadSevenX_lt (c := m + 2 + 1) (by omega)
    have hp : (2 : ℤ) ^ (m + 2) = 2 * (2 : ℤ) ^ (m + 1) := by ring
    linarith

/-- Level $2$ of the $2$-adic valuation tree of $x^2 + 7$ consists of the residues $\{1, 3\}$. -/
theorem intTreeVertices_sq_add_seven_two :
    Padic.intTreeVertices (fun x ↦ x ^ 2 + 7) 2 2 = {1, 3} := by
  rw [intTreeVertices_two_succ, nonterminalIntVertices_sq_add_seven_one]
  ext b
  simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff, exists_eq_left, pow_one,
    Set.mem_insert_iff]
  omega

/-- Both level-$2$ vertices $\{1, 3\}$ of the $2$-adic valuation tree of $x^2 + 7$ are
nonterminal. -/
theorem nonterminalIntVertices_sq_add_seven_two :
    Padic.nonterminalIntVertices (fun x ↦ x ^ 2 + 7) 2 2 = {1, 3} := by
  rw [nonterminalIntVertices_sq_add_seven_eq le_rfl, quadSevenX_three]
  norm_num

/-- Level $3$ of the $2$-adic valuation tree of $x^2 + 7$ consists of the odd residues
$\{1, 3, 5, 7\}$. -/
theorem intTreeVertices_sq_add_seven_three :
    Padic.intTreeVertices (fun x ↦ x ^ 2 + 7) 2 3 = {1, 3, 5, 7} := by
  rw [intTreeVertices_two_succ, nonterminalIntVertices_sq_add_seven_two]
  ext b
  simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff, exists_eq_or_imp,
    exists_eq_left]
  omega

/-- The nonterminal vertices at level $3$ of the $2$-adic valuation tree of $x^2 + 7$ are
$\{3, 5\}$. -/
theorem nonterminalIntVertices_sq_add_seven_three :
    Padic.nonterminalIntVertices (fun x ↦ x ^ 2 + 7) 2 3 = {3, 5} := by
  have hx4 : quadSevenX 4 = 3 := by
    rw [quadSevenX_succ (c := 3) le_rfl, quadSevenNextX_def, quadSevenX_three, quadSevenY_three]
    have hnot : ¬ Even (1 : ℤ) := Int.not_even_iff_odd.mpr ⟨0, by norm_num⟩
    simp [hnot]
  rw [nonterminalIntVertices_sq_add_seven_eq (by decide), hx4]
  norm_num

/-- For every level $\ell \ge 3$, the recursive cofactor $y_\ell$ (`quadSevenY ℓ`) is even if and
only if the congruence class $x_\ell + 2^\ell \mathbb{Z}$ is nonterminal for $x \mapsto x^2 + 7$. -/
theorem even_quadSevenY_iff_not_isIntTerminalClass {ℓ : ℕ} (hℓ : 3 ≤ ℓ) :
    Even (quadSevenY ℓ) ↔ ¬ Padic.IsIntTerminalClass (fun x ↦ x ^ 2 + 7) 2 ℓ (quadSevenX ℓ) := by
  rw [not_isIntTerminalClass_sq_add_seven_iff (by omega), quadSevenX_sq_add_seven hℓ, pow_succ,
    even_iff_two_dvd]
  exact (mul_dvd_mul_iff_left (pow_ne_zero ℓ (by decide))).symm

/-- For every level $\ell \ge 3$, the recursive cofactor $y_\ell$ (`quadSevenY ℓ`) is odd if and
only if the congruence class $x_\ell + 2^\ell \mathbb{Z}$ is terminal for $x \mapsto x^2 + 7$. -/
theorem odd_quadSevenY_iff_isIntTerminalClass {ℓ : ℕ} (hℓ : 3 ≤ ℓ) :
    Odd (quadSevenY ℓ) ↔ Padic.IsIntTerminalClass (fun x ↦ x ^ 2 + 7) 2 ℓ (quadSevenX ℓ) := by
  rw [← Int.not_even_iff_odd, even_quadSevenY_iff_not_isIntTerminalClass hℓ, not_not]

/-! ### Recursive lifting step and complete solvability of $x^2 + 7 = 2^c y$ -/

/-- For any $c \ge 2$ and any integer solution $(x, y)$ of $x^2 + 7 = 2^{c - 1} y$, the recursive
pair `(quadSevenNextX c x y, quadSevenNextY c x y)` satisfies $2^c \mid x_c^2 + 7$,
$x_c^2 + 7 = 2^c y_c$, and $0 < y_c$. -/
theorem quadSevenNext_spec {c : ℕ} (hc : 2 ≤ c) {x y : ℤ}
    (hxy : x ^ 2 + 7 = (2 : ℤ) ^ (c - 1) * y) :
    (2 : ℤ) ^ c ∣ (quadSevenNextX c x y) ^ 2 + 7 ∧
      (quadSevenNextX c x y) ^ 2 + 7 = (2 : ℤ) ^ c * quadSevenNextY c x y ∧
      0 < quadSevenNextY c x y := by
  have hdvd : (2 : ℤ) ^ c ∣ (quadSevenNextX c x y) ^ 2 + 7 := by
    rw [quadSevenNextX_def]
    by_cases hy : Even y
    · simp only [hy, ↓reduceIte]
      obtain ⟨k, rfl⟩ := hy
      obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hc
      refine ⟨k, ?_⟩
      have hsub : m + 2 - 1 = m + 1 := by omega
      rw [hsub] at hxy
      rw [hxy, pow_succ]
      ring
    · have hx_odd : Odd x := by
        have h2 : (2 : ℤ) ∣ x ^ 2 + 7 := by
          rw [hxy]
          exact dvd_mul_of_dvd_left (dvd_pow_self (2 : ℤ) (by omega)) y
        exact odd_of_two_dvd_sq_add_seven h2
      have h8 : (2 : ℤ) ^ 3 ∣ x ^ 2 + 7 := by
        have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
        exact (padicValInt_dvd_iff 3 (x ^ 2 + 7)).mpr
          (Or.inr (three_le_padicValInt_sq_add_seven_of_odd hx_odd))
      have hc4 : 4 ≤ c := by
        by_contra! hlt
        have hc23 : c = 2 ∨ c = 3 := by omega
        obtain ⟨t, ht⟩ := h8
        rcases hc23 with rfl | rfl
        · norm_num at hxy ht
          exact hy ⟨2 * t, by omega⟩
        · norm_num at hxy ht
          exact hy ⟨t, by omega⟩
      simp only [hy, ↓reduceIte]
      obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hc4
      obtain ⟨k, hk⟩ := Int.not_even_iff_odd.mp hy
      obtain ⟨n, hn⟩ := hx_odd
      have hsub1 : m + 4 - 1 = m + 3 := by omega
      have hsub2 : m + 4 - 2 = m + 2 := by omega
      rw [hsub1] at hxy
      rw [hsub2]
      refine ⟨(2 : ℤ) ^ m + k - n, ?_⟩
      have hp2 : (2 : ℤ) ^ (m + 2) = 4 * (2 : ℤ) ^ m := by rw [pow_add]; ring
      have hp3 : (2 : ℤ) ^ (m + 3) = 8 * (2 : ℤ) ^ m := by rw [pow_add]; ring
      have hp4 : (2 : ℤ) ^ (m + 4) = 16 * (2 : ℤ) ^ m := by rw [pow_add]; ring
      calc
        ((2 : ℤ) ^ (m + 2) - x) ^ 2 + 7
            = ((2 : ℤ) ^ (m + 2)) ^ 2 - 2 * (2 : ℤ) ^ (m + 2) * x + (x ^ 2 + 7) := by ring
        _ = (4 * (2 : ℤ) ^ m) ^ 2 - 2 * (4 * (2 : ℤ) ^ m) * (2 * n + 1) +
              8 * (2 : ℤ) ^ m * (2 * k + 1) := by
            rw [hxy, hk, hp2, hp3]
            nth_rw 1 [hn]
        _ = (2 : ℤ) ^ (m + 4) * ((2 : ℤ) ^ m + k - n) := by
            rw [hp4]
            ring
  have heq : (quadSevenNextX c x y) ^ 2 + 7 = (2 : ℤ) ^ c * quadSevenNextY c x y := by
    rw [quadSevenNextY_def]
    exact (Int.mul_ediv_cancel' hdvd).symm
  have hpos : 0 < quadSevenNextY c x y := by
    have hlhs : 0 < (quadSevenNextX c x y) ^ 2 + 7 := by positivity
    have hpow : 0 < (2 : ℤ) ^ c := by positivity
    rw [heq] at hlhs
    exact pos_of_mul_pos_right hlhs hpow.le
  exact ⟨hdvd, heq, hpos⟩

/-- At exponent $c = 0$, $(x, y)$ is an odd-$y$ solution to $x^2 + 7 = 2^0 y$ if and only if $x$ is
even and $y = x^2 + 7$. -/
theorem isQuadTwoPowSol_seven_zero_iff {x y : ℤ} :
    IsQuadTwoPowSol 7 x y 0 ↔ Even x ∧ y = x ^ 2 + 7 := by
  rw [isQuadTwoPowSol_iff, pow_zero, one_mul]
  constructor
  · rintro ⟨hy, hxy⟩
    refine ⟨?_, hxy.symm⟩
    rcases Int.even_or_odd x with hx | hx
    · exact hx
    · exfalso
      have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
      have h3 := three_le_padicValInt_sq_add_seven_of_odd hx
      have h8 : ((2 : ℕ) : ℤ) ^ 3 ∣ x ^ 2 + 7 :=
        (padicValInt_dvd_iff 3 (x ^ 2 + 7)).mpr (Or.inr h3)
      exact hy (dvd_trans (by norm_num) (hxy ▸ h8))
  · rintro ⟨⟨k, rfl⟩, rfl⟩
    refine ⟨?_, rfl⟩
    rintro ⟨m, hm⟩
    have h : (k + k) ^ 2 + 7 = 2 * (2 * k ^ 2 + 3) + 1 := by ring
    omega

/-- For any $c \ge 4$ and any integer solution $(x, y)$ of $x^2 + 7 = 2^{c - 1} y$ with $y$ odd,
the reflected value $x' = 2^{c - 2} - x$ satisfies $2^c \mid (x'^2 + 7)$ and yields a strictly
positive integer quotient $(x'^2 + 7) / 2^c$. -/
theorem quadSeven_odd_step_spec {c : ℕ} (hc : 4 ≤ c) {x y : ℤ} (hy : Odd y)
    (hxy : x ^ 2 + 7 = (2 : ℤ) ^ (c - 1) * y) :
    let x' := (2 : ℤ) ^ (c - 2) - x
    (2 : ℤ) ^ c ∣ (x' ^ 2 + 7) ∧
      x' ^ 2 + 7 = (2 : ℤ) ^ c * ((x' ^ 2 + 7) / (2 : ℤ) ^ c) ∧
      0 < (x' ^ 2 + 7) / (2 : ℤ) ^ c := by
  have hspec := quadSevenNext_spec (by omega) hxy
  have hnot_even : ¬ Even y := Int.not_even_iff_odd.mpr hy
  have hx' : quadSevenNextX c x y = (2 : ℤ) ^ (c - 2) - x := by
    rw [quadSevenNextX_def]
    simp only [hnot_even, ↓reduceIte]
  have hy' : quadSevenNextY c x y = (((2 : ℤ) ^ (c - 2) - x) ^ 2 + 7) / (2 : ℤ) ^ c := by
    rw [quadSevenNextY_def, hx']
  rw [hx', hy'] at hspec
  exact hspec

/-- Explicit counterexample at $c = 6$ showing that starting from the positive odd-$y$ solution
$(x_5, y_5) = (5, 1)$ of $x^2 + 7 = 2^5 y$, the reflection step $x_6 = 2^{6 - 2} - 5 = 11$ yields
$y_6 = (11^2 + 7) / 2^6 = 2$, which is even and therefore does not satisfy `IsQuadTwoPowSol 7 11 2
6`. -/
theorem quadSeven_odd_step_even_counterexample_six :
    0 < (5 : ℤ) ∧ 0 < (1 : ℤ) ∧ IsQuadTwoPowSol 7 5 1 5 ∧
      (let x₆ : ℤ := (2 : ℤ) ^ (6 - 2) - 5
       let y₆ : ℤ := (x₆ ^ 2 + 7) / (2 : ℤ) ^ 6
       x₆ = 11 ∧ y₆ = 2 ∧ Even y₆ ∧ ¬ IsQuadTwoPowSol 7 x₆ y₆ 6) := by
  refine ⟨by norm_num, by norm_num, ?_, ?_⟩
  · rw [isQuadTwoPowSol_iff]
    exact ⟨by omega, by norm_num⟩
  · refine ⟨by norm_num, by norm_num, ⟨1, by norm_num⟩, ?_⟩
    rw [isQuadTwoPowSol_iff]
    rintro ⟨hndvd, _⟩
    exact hndvd ⟨1, by norm_num⟩

/-- Repaired odd-$y$ lifting step: for every $c \ge 4$ and any odd-$y$ solution $(x, y)$ to
$x^2 + 7 = 2^{c - 1} y$, at least one of the two sign lifts $x_1 = 2^{c - 2} - x$ or
$x_2 = 2^{c - 2} + x$ produces an odd quotient $y_i = (x_i^2 + 7) / 2^c$ solving
$x_i^2 + 7 = 2^c y_i$. -/
theorem quadSeven_odd_step_repaired_isQuadTwoPowSol {c : ℕ} (hc : 4 ≤ c) {x y : ℤ}
    (hsol : IsQuadTwoPowSol 7 x y (c - 1)) :
    let x₁ := (2 : ℤ) ^ (c - 2) - x
    let y₁ := (x₁ ^ 2 + 7) / (2 : ℤ) ^ c
    let x₂ := (2 : ℤ) ^ (c - 2) + x
    let y₂ := (x₂ ^ 2 + 7) / (2 : ℤ) ^ c
    IsQuadTwoPowSol 7 x₁ y₁ c ∨ IsQuadTwoPowSol 7 x₂ y₂ c := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hc
  have hsub1 : m + 4 - 1 = m + 3 := by omega
  have hsub2 : m + 4 - 2 = m + 2 := by omega
  rw [hsub1] at hsol
  rcases isQuadTwoPowSol_iff.mp hsol with ⟨hy_ndvd, hxy⟩
  have hy_odd : Odd y := by
    rcases Int.even_or_odd y with ⟨k, rfl⟩ | hy_odd
    · exact absurd ⟨k, by ring⟩ hy_ndvd
    · exact hy_odd
  have hx_odd : Odd x := by
    have h2 : (2 : ℤ) ∣ x ^ 2 + 7 := by
      rw [hxy]
      exact dvd_mul_of_dvd_left (dvd_pow_self (2 : ℤ) (by omega)) y
    exact odd_of_two_dvd_sq_add_seven h2
  obtain ⟨a, ha⟩ := hx_odd
  obtain ⟨b, hb⟩ := hy_odd
  dsimp only
  rw [hsub2]
  let q₁ : ℤ := (2 : ℤ) ^ m + b - a
  let q₂ : ℤ := (2 : ℤ) ^ m + b + a + 1
  have hp2 : (2 : ℤ) ^ (m + 2) = 4 * (2 : ℤ) ^ m := by rw [pow_add]; ring
  have hp3 : (2 : ℤ) ^ (m + 3) = 8 * (2 : ℤ) ^ m := by rw [pow_add]; ring
  have hp4 : (2 : ℤ) ^ (m + 4) = 16 * (2 : ℤ) ^ m := by rw [pow_add]; ring
  have hx₁_eq : ((2 : ℤ) ^ (m + 2) - x) ^ 2 + 7 = (2 : ℤ) ^ (m + 4) * q₁ := by
    dsimp only [q₁]
    calc
      ((2 : ℤ) ^ (m + 2) - x) ^ 2 + 7
          = ((2 : ℤ) ^ (m + 2)) ^ 2 - 2 * (2 : ℤ) ^ (m + 2) * x + (x ^ 2 + 7) := by ring
      _ = (4 * (2 : ℤ) ^ m) ^ 2 - 2 * (4 * (2 : ℤ) ^ m) * (2 * a + 1) +
            8 * (2 : ℤ) ^ m * (2 * b + 1) := by
          rw [hxy, hb, hp2, hp3]
          nth_rw 1 [ha]
      _ = (2 : ℤ) ^ (m + 4) * ((2 : ℤ) ^ m + b - a) := by
          rw [hp4]
          ring
  have hx₂_eq : ((2 : ℤ) ^ (m + 2) + x) ^ 2 + 7 = (2 : ℤ) ^ (m + 4) * q₂ := by
    dsimp only [q₂]
    calc
      ((2 : ℤ) ^ (m + 2) + x) ^ 2 + 7
          = ((2 : ℤ) ^ (m + 2)) ^ 2 + 2 * (2 : ℤ) ^ (m + 2) * x + (x ^ 2 + 7) := by ring
      _ = (4 * (2 : ℤ) ^ m) ^ 2 + 2 * (4 * (2 : ℤ) ^ m) * (2 * a + 1) +
            8 * (2 : ℤ) ^ m * (2 * b + 1) := by
          rw [hxy, hb, hp2, hp3]
          nth_rw 1 [ha]
      _ = (2 : ℤ) ^ (m + 4) * ((2 : ℤ) ^ m + b + a + 1) := by
          rw [hp4]
          ring
  have hpow_ne : (2 : ℤ) ^ (m + 4) ≠ 0 := pow_ne_zero _ (by decide)
  have hy₁_eq : (((2 : ℤ) ^ (m + 2) - x) ^ 2 + 7) / (2 : ℤ) ^ (m + 4) = q₁ := by
    rw [hx₁_eq, Int.mul_ediv_cancel_left _ hpow_ne]
  have hy₂_eq : (((2 : ℤ) ^ (m + 2) + x) ^ 2 + 7) / (2 : ℤ) ^ (m + 4) = q₂ := by
    rw [hx₂_eq, Int.mul_ediv_cancel_left _ hpow_ne]
  rw [hy₁_eq, hy₂_eq]
  have hdiff : q₂ - q₁ = 2 * a + 1 := by dsimp only [q₁, q₂]; ring
  by_cases hq₁ : (2 : ℤ) ∣ q₁
  · right
    rw [isQuadTwoPowSol_iff]
    refine ⟨?_, hx₂_eq⟩
    obtain ⟨s, hs⟩ := hq₁
    rintro ⟨t, ht⟩
    omega
  · left
    exact isQuadTwoPowSol_iff.mpr ⟨hq₁, hx₁_eq⟩

/-- The Diophantine equation $x^2 + 7 = 2^c y$ with $y$ odd has an integer solution $(x, y)$ if and
only if $c = 0$ or $3 \le c$. -/
theorem exists_isQuadTwoPowSol_seven_iff (c : ℕ) :
    (∃ x y : ℤ, IsQuadTwoPowSol 7 x y c) ↔ c = 0 ∨ 3 ≤ c := by
  constructor
  · intro h
    obtain ⟨x, hx⟩ := (exists_isQuadTwoPowSol_iff_padicValInt (by norm_num) c).mp h
    rcases Int.even_or_odd x with heven | hodd
    · left
      rw [← hx, padicValInt_sq_add_seven_of_even heven]
    · right
      rw [← hx]
      exact three_le_padicValInt_sq_add_seven_of_odd hodd
  · rintro (rfl | hc)
    · exact ⟨0, 7, isQuadTwoPowSol_seven_zero_iff.mpr ⟨⟨0, rfl⟩, by norm_num⟩⟩
    · induction c, hc using Nat.le_induction with
      | base =>
        refine ⟨1, 1, ?_⟩
        rw [isQuadTwoPowSol_iff]
        exact ⟨by omega, by norm_num⟩
      | succ c hc ih =>
        obtain ⟨x, y, hsol⟩ := ih
        have hstep := quadSeven_odd_step_repaired_isQuadTwoPowSol (c := c + 1) (by omega) hsol
        dsimp only at hstep
        rcases hstep with h₁ | h₂
        · exact ⟨(2 : ℤ) ^ (c + 1 - 2) - x,
            (((2 : ℤ) ^ (c + 1 - 2) - x) ^ 2 + 7) / (2 : ℤ) ^ (c + 1), h₁⟩
        · exact ⟨(2 : ℤ) ^ (c + 1 - 2) + x,
            (((2 : ℤ) ^ (c + 1 - 2) + x) ^ 2 + 7) / (2 : ℤ) ^ (c + 1), h₂⟩

/-- The Diophantine equation $x^2 + 7 = 2^c y$ with $y$ odd has a solution in positive integers
$x > 0$, $y > 0$ if and only if $c = 0$ or $3 \le c$. -/
theorem exists_pos_isQuadTwoPowSol_seven_iff (c : ℕ) :
    (∃ x y : ℤ, 0 < x ∧ 0 < y ∧ IsQuadTwoPowSol 7 x y c) ↔ c = 0 ∨ 3 ≤ c :=
  (exists_isQuadTwoPowSol_iff_exists_pos (by norm_num) c).symm.trans
    (exists_isQuadTwoPowSol_seven_iff c)

/-! ### Explicit recursion table values ($3 \le c \le 26$) -/

private lemma quadSevenPair_step_odd {c : ℕ} {x y x' y' : ℤ} (hc : 3 ≤ c)
    (hp : quadSevenPair c = (x, y)) (hy : Odd y)
    (hx' : (2 : ℤ) ^ (c + 1 - 2) - x = x')
    (hy' : (x' ^ 2 + 7) / (2 : ℤ) ^ (c + 1) = y') :
    quadSevenPair (c + 1) = (x', y') := by
  have hnot_even : ¬ Even y := Int.not_even_iff_odd.mpr hy
  rw [quadSevenPair_succ hc, hp, quadSevenNextY_def, quadSevenNextX_def]
  simp only [hnot_even, ↓reduceIte, hx', hy']

private lemma quadSevenPair_step_even {c : ℕ} {x y y' : ℤ} (hc : 3 ≤ c)
    (hp : quadSevenPair c = (x, y)) (hy : Even y)
    (hy' : (x ^ 2 + 7) / (2 : ℤ) ^ (c + 1) = y') :
    quadSevenPair (c + 1) = (x, y') := by
  rw [quadSevenPair_succ hc, hp, quadSevenNextY_def, quadSevenNextX_def]
  simp only [hy, ↓reduceIte, hy']

/-- Exact values of the recursive sequence `quadSevenPair c = (quadSevenX c, quadSevenY c)` for
$3 \le c \le 26$. -/
theorem quadSevenPair_table_values :
    quadSevenPair 3 = (1, 1) ∧
    quadSevenPair 4 = (3, 1) ∧
    quadSevenPair 5 = (5, 1) ∧
    quadSevenPair 6 = (11, 2) ∧
    quadSevenPair 7 = (11, 1) ∧
    quadSevenPair 8 = (53, 11) ∧
    quadSevenPair 9 = (75, 11) ∧
    quadSevenPair 10 = (181, 32) ∧
    quadSevenPair 11 = (181, 16) ∧
    quadSevenPair 12 = (181, 8) ∧
    quadSevenPair 13 = (181, 4) ∧
    quadSevenPair 14 = (181, 2) ∧
    quadSevenPair 15 = (181, 1) ∧
    quadSevenPair 16 = (16203, 4006) ∧
    quadSevenPair 17 = (16203, 2003) ∧
    quadSevenPair 18 = (49333, 9284) ∧
    quadSevenPair 19 = (49333, 4642) ∧
    quadSevenPair 20 = (49333, 2321) ∧
    quadSevenPair 21 = (474955, 107566) ∧
    quadSevenPair 22 = (474955, 53783) ∧
    quadSevenPair 23 = (1622197, 313702) ∧
    quadSevenPair 24 = (1622197, 156851) ∧
    quadSevenPair 25 = (6766411, 1364479) ∧
    quadSevenPair 26 = (10010805, 1493338) := by
  have h3 : quadSevenPair 3 = (1, 1) := quadSevenPair_three
  have h4 : quadSevenPair 4 = (3, 1) :=
    quadSevenPair_step_odd (by decide) h3 ⟨0, by norm_num⟩ (by norm_num) (by norm_num)
  have h5 : quadSevenPair 5 = (5, 1) :=
    quadSevenPair_step_odd (by decide) h4 ⟨0, by norm_num⟩ (by norm_num) (by norm_num)
  have h6 : quadSevenPair 6 = (11, 2) :=
    quadSevenPair_step_odd (by decide) h5 ⟨0, by norm_num⟩ (by norm_num) (by norm_num)
  have h7 : quadSevenPair 7 = (11, 1) :=
    quadSevenPair_step_even (by decide) h6 ⟨1, by norm_num⟩ (by norm_num)
  have h8 : quadSevenPair 8 = (53, 11) :=
    quadSevenPair_step_odd (by decide) h7 ⟨0, by norm_num⟩ (by norm_num) (by norm_num)
  have h9 : quadSevenPair 9 = (75, 11) :=
    quadSevenPair_step_odd (by decide) h8 ⟨5, by norm_num⟩ (by norm_num) (by norm_num)
  have h10 : quadSevenPair 10 = (181, 32) :=
    quadSevenPair_step_odd (by decide) h9 ⟨5, by norm_num⟩ (by norm_num) (by norm_num)
  have h11 : quadSevenPair 11 = (181, 16) :=
    quadSevenPair_step_even (by decide) h10 ⟨16, by norm_num⟩ (by norm_num)
  have h12 : quadSevenPair 12 = (181, 8) :=
    quadSevenPair_step_even (by decide) h11 ⟨8, by norm_num⟩ (by norm_num)
  have h13 : quadSevenPair 13 = (181, 4) :=
    quadSevenPair_step_even (by decide) h12 ⟨4, by norm_num⟩ (by norm_num)
  have h14 : quadSevenPair 14 = (181, 2) :=
    quadSevenPair_step_even (by decide) h13 ⟨2, by norm_num⟩ (by norm_num)
  have h15 : quadSevenPair 15 = (181, 1) :=
    quadSevenPair_step_even (by decide) h14 ⟨1, by norm_num⟩ (by norm_num)
  have h16 : quadSevenPair 16 = (16203, 4006) :=
    quadSevenPair_step_odd (by decide) h15 ⟨0, by norm_num⟩ (by norm_num) (by norm_num)
  have h17 : quadSevenPair 17 = (16203, 2003) :=
    quadSevenPair_step_even (by decide) h16 ⟨2003, by norm_num⟩ (by norm_num)
  have h18 : quadSevenPair 18 = (49333, 9284) :=
    quadSevenPair_step_odd (by decide) h17 ⟨1001, by norm_num⟩ (by norm_num) (by norm_num)
  have h19 : quadSevenPair 19 = (49333, 4642) :=
    quadSevenPair_step_even (by decide) h18 ⟨4642, by norm_num⟩ (by norm_num)
  have h20 : quadSevenPair 20 = (49333, 2321) :=
    quadSevenPair_step_even (by decide) h19 ⟨2321, by norm_num⟩ (by norm_num)
  have h21 : quadSevenPair 21 = (474955, 107566) :=
    quadSevenPair_step_odd (by decide) h20 ⟨1160, by norm_num⟩ (by norm_num) (by norm_num)
  have h22 : quadSevenPair 22 = (474955, 53783) :=
    quadSevenPair_step_even (by decide) h21 ⟨53783, by norm_num⟩ (by norm_num)
  have h23 : quadSevenPair 23 = (1622197, 313702) :=
    quadSevenPair_step_odd (by decide) h22 ⟨26891, by norm_num⟩ (by norm_num) (by norm_num)
  have h24 : quadSevenPair 24 = (1622197, 156851) :=
    quadSevenPair_step_even (by decide) h23 ⟨156851, by norm_num⟩ (by norm_num)
  have h25 : quadSevenPair 25 = (6766411, 1364479) :=
    quadSevenPair_step_odd (by decide) h24 ⟨78425, by norm_num⟩ (by norm_num) (by norm_num)
  have h26 : quadSevenPair 26 = (10010805, 1493338) :=
    quadSevenPair_step_odd (by decide) h25 ⟨682239, by norm_num⟩ (by norm_num) (by norm_num)
  exact ⟨h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20, h21,
    h22, h23, h24, h25, h26⟩

end Papers.arxiv_2105_03352

end

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mai Nam Phong, "Global behavior of positive
   solutions of a third order difference equations system", arXiv:2108.05534,
   https://arxiv.org/abs/2108.05534. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2108_05534.Defs

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Boundedness and Persistence of Positive Solutions

This module formalizes Section 3 of Mai Nam Phong, *Global behavior of positive solutions of a
third order difference equations system* (`arXiv:2108.05534`), establishing explicit lower and
upper bounds and uniform persistence for every positive solution of `\eqref{E:pt1}` in the
parameter regime $\alpha > 1$ and $0 < p, q \le 1$:

- **Comparison inequalities (`\eqref{E:pt25}`)**: for $n \ge 4$,
  $x_n < \alpha + \alpha^{-p} y_{n-1}$ and $y_n < \alpha + \alpha^{-q} x_{n-1}$
  (`sol_lt_linear_step`).
- **Auxiliary linear comparison system (`\eqref{E:pt26}`–`\eqref{E:pt27}`)**: sequences
  $s_n = \mathrm{compS}\,\alpha\,p\,q\,x\,y\,n$ and $t_n = \mathrm{compT}\,\alpha\,p\,q\,x\,y\,n$
  initialized at $s_i = x_i, t_i = y_i$ ($i = 1, 2, 3$) and satisfying
  $s_n = \alpha + \alpha^{-p} t_{n-1}$, $t_n = \alpha + \alpha^{-q} s_{n-1}$ for $n \ge 4$,
  strictly dominating $(x_n, y_n)$ for all $n \ge 4$ (`sol_lt_comp`, `\eqref{E:pt28}`).
- **Decoupled two-step recurrences (`\eqref{E:pt29}`–`\eqref{E:pt30}`) and closed forms
  (`\eqref{E:pt31}`–`\eqref{E:pt32}`)**: for $n \ge 3$, $s_{n+2} = a s_n + b$ and
  $t_{n+2} = a t_n + c$ with $a = \alpha^{-(p+q)}$, $b = \alpha^{1-p} + \alpha$,
  $c = \alpha^{1-q} + \alpha$ (`compS_add_two`, `compT_add_two`), yielding closed-form solutions
  on odd indices $2n + 3$ ($n \ge 0$) and even indices $2n + 4$ ($n \ge 0$)
  (`compS_two_mul_add_three`, `compT_two_mul_add_three`, `compS_two_mul_add_four`,
  `compT_two_mul_add_four`).
- **Theorem 3.1 and uniform boundedness**: explicit subsequence bounds
  (`theorem_3_1_boundedness_and_persistence`), uniform lower bound $\alpha$ and explicit uniform
  upper bounds for all $n \ge 1$ (`positive_solution_bddAbove_and_persists`), and a counterexample
  showing why the even-indexed upper bound in `\eqref{E:pt33}`–`\eqref{E:pt34}` begins at index
  $2n + 4$ (with $s_4 = \alpha + \alpha^{-p} y_3$, $t_4 = \alpha + \alpha^{-q} x_3$) rather than
  $2n + 2$ with $x_2, y_2$ (`theorem_3_1_even_bound_counterexample`).

## Main declarations

- `Papers.arxiv_2108_05534.compPair`, `Papers.arxiv_2108_05534.compS`,
  `Papers.arxiv_2108_05534.compT`
- `Papers.arxiv_2108_05534.sol_lt_linear_step`, `Papers.arxiv_2108_05534.sol_lt_comp`
- `Papers.arxiv_2108_05534.compS_add_two`, `Papers.arxiv_2108_05534.compT_add_two`
- `Papers.arxiv_2108_05534.compS_two_mul_add_three`,
  `Papers.arxiv_2108_05534.compT_two_mul_add_three`,
  `Papers.arxiv_2108_05534.compS_two_mul_add_four`,
  `Papers.arxiv_2108_05534.compT_two_mul_add_four`
- `Papers.arxiv_2108_05534.theorem_3_1_boundedness_and_persistence`
- `Papers.arxiv_2108_05534.positive_solution_bddAbove_and_persists`
- `Papers.arxiv_2108_05534.theorem_3_1_even_bound_counterexample`

## Source correspondence

Corresponds to `Phonghptspht08_8_2021.tex`, Section 3:
- Equation `\eqref{E:pt25}`: `sol_lt_linear_step`.
- Equations `\eqref{E:pt26}`–`\eqref{E:pt27}`: `compPair`, `compS`, `compT`.
- Equation `\eqref{E:pt28}`: `sol_lt_comp`.
- Equations `\eqref{E:pt29}`–`\eqref{E:pt30}`: `compS_add_two`, `compT_add_two`.
- Equations `\eqref{E:pt31}`–`\eqref{E:pt32}`: `compS_two_mul_add_three`,
  `compT_two_mul_add_three`, `compS_two_mul_add_four`, `compT_two_mul_add_four`.
- Theorem 3.1 (`\label{T:dl1}`, `\eqref{E:pt33}`–`\eqref{E:pt34}`):
  `theorem_3_1_boundedness_and_persistence`, `positive_solution_bddAbove_and_persists`.

## Formalization Notes

In `Phonghptspht08_8_2021.tex` (Section 3, `\eqref{E:pt29}`),
the decoupled recurrence $s_{n+2} = a s_n + b$, $t_{n+2} = a t_n + c$ is stated for $n \ge 2$ and
used at $n = 2$ to write $s_{2n+2} = x_2 a^n + \frac{b}{1-a}(1-a^n)$ and
$t_{2n+2} = y_2 a^n + \frac{c}{1-a}(1-a^n)$ for $n \ge 0$ in `\eqref{E:pt31}`–`\eqref{E:pt34}`.
However, `\eqref{E:pt26}` defines $s_n, t_n$ recursively only for $n \ge 4$ (with $s_i = x_i$,
$t_i = y_i$ for $i = 1, 2, 3$), so `\eqref{E:pt29}` holds for $n \ge 3$ and the even-indexed
closed form starts at $s_4 = \alpha + \alpha^{-p} y_3$, $t_4 = \alpha + \alpha^{-q} x_3$ for
indices $2n + 4$ ($n \ge 0$). `theorem_3_1_even_bound_counterexample` constructs an explicit
counterexample at $n = 1$ ($2n + 2 = 4$), and `theorem_3_1_boundedness_and_persistence` proves
the sharp repaired bounds on $2n + 4$ and $2n + 3$ ($n \ge 0$).
-/

@[expose] public section

namespace Papers.arxiv_2108_05534

/-! ### 1. Linear comparison inequalities (`\eqref{E:pt25}`) -/

/-- Equation `\eqref{E:pt25}`: for `1 < α`, `0 < p ≤ 1`, `0 < q ≤ 1`, and any positive solution
`(x, y)` of `\eqref{E:pt1}`, `x n < α + (1 / α ^ p) * y (n - 1)` and
`y n < α + (1 / α ^ q) * x (n - 1)` for all `n ≥ 4`. -/
theorem sol_lt_linear_step {α p q : ℝ} (hα : 1 < α) (hp0 : 0 < p) (hp1 : p ≤ 1)
    (hq0 : 0 < q) (hq1 : q ≤ 1) {x y : ℤ → ℝ} (hsol : IsPositiveSolution α p q x y)
    {n : ℤ} (hn : 4 ≤ n) :
    x n < α + (1 / α ^ p) * y (n - 1) ∧ y n < α + (1 / α ^ q) * x (n - 1) := by
  have hα_pos : 0 < α := zero_lt_one.trans hα
  obtain ⟨hx_m1_gt, hy_m1_gt⟩ := hsol.gt_alpha (n := n - 1) (by omega)
  obtain ⟨hx_m3_gt, hy_m3_gt⟩ := hsol.gt_alpha (n := n - 3) (by omega)
  have hx_m1_gt_one : 1 < x (n - 1) := hα.trans hx_m1_gt
  have hy_m1_gt_one : 1 < y (n - 1) := hα.trans hy_m1_gt
  have hx_m1_pos : 0 < x (n - 1) := zero_lt_one.trans hx_m1_gt_one
  have hy_m1_pos : 0 < y (n - 1) := zero_lt_one.trans hy_m1_gt_one
  obtain ⟨hrec_x, hrec_y⟩ := hsol.2 (n - 1) (by omega)
  have hn_eq : n - 1 + 1 = n := by omega
  have hm3_eq : n - 1 - 2 = n - 3 := by omega
  rw [hn_eq, hm3_eq] at hrec_x hrec_y
  have hy_pow_le : y (n - 1) ^ p ≤ y (n - 1) := by
    simpa using Real.rpow_le_rpow_of_exponent_le hy_m1_gt_one.le hp1
  have hx_pow_le : x (n - 1) ^ q ≤ x (n - 1) := by
    simpa using Real.rpow_le_rpow_of_exponent_le hx_m1_gt_one.le hq1
  have hy_denom_lt : α ^ p < y (n - 3) ^ p := Real.rpow_lt_rpow hα_pos.le hy_m3_gt hp0
  have hx_denom_lt : α ^ q < x (n - 3) ^ q := Real.rpow_lt_rpow hα_pos.le hx_m3_gt hq0
  have hy_div_lt : y (n - 1) ^ p / y (n - 3) ^ p < (1 / α ^ p) * y (n - 1) := by
    calc y (n - 1) ^ p / y (n - 3) ^ p
        < y (n - 1) ^ p / α ^ p :=
          div_lt_div_of_pos_left (Real.rpow_pos_of_pos hy_m1_pos p)
            (Real.rpow_pos_of_pos hα_pos p) hy_denom_lt
      _ = (1 / α ^ p) * y (n - 1) ^ p := by ring
      _ ≤ (1 / α ^ p) * y (n - 1) :=
          mul_le_mul_of_nonneg_left hy_pow_le (by positivity)
  have hx_div_lt : x (n - 1) ^ q / x (n - 3) ^ q < (1 / α ^ q) * x (n - 1) := by
    calc x (n - 1) ^ q / x (n - 3) ^ q
        < x (n - 1) ^ q / α ^ q :=
          div_lt_div_of_pos_left (Real.rpow_pos_of_pos hx_m1_pos q)
            (Real.rpow_pos_of_pos hα_pos q) hx_denom_lt
      _ = (1 / α ^ q) * x (n - 1) ^ q := by ring
      _ ≤ (1 / α ^ q) * x (n - 1) :=
          mul_le_mul_of_nonneg_left hx_pow_le (by positivity)
  exact ⟨by linarith, by linarith⟩

/-! ### 2. Auxiliary linear comparison sequences (`\eqref{E:pt26}`–`\eqref{E:pt28}`) -/

/-- Shifted non-negative-indexed auxiliary comparison sequence `(s (k + 1), t (k + 1))`
generated from `(x₁, x₂, x₃, y₁, y₂, y₃)` via `\eqref{E:pt26}`–`\eqref{E:pt27}`. -/
noncomputable def compPair (α p q x₁ x₂ x₃ y₁ y₂ y₃ : ℝ) : ℕ → ℝ × ℝ
  | 0 => (x₁, y₁)
  | 1 => (x₂, y₂)
  | 2 => (x₃, y₃)
  | k + 3 =>
    let prev := compPair α p q x₁ x₂ x₃ y₁ y₂ y₃ (k + 2)
    (α + (1 / α ^ p) * prev.2, α + (1 / α ^ q) * prev.1)

/-- Auxiliary comparison sequence `s_n` (`\eqref{E:pt26}`–`\eqref{E:pt27}`) for `n ≥ 1`
(defaulting to `0` for `n < 1`). -/
noncomputable def compS (α p q : ℝ) (x y : ℤ → ℝ) (n : ℤ) : ℝ :=
  if 1 ≤ n then (compPair α p q (x 1) (x 2) (x 3) (y 1) (y 2) (y 3) (n - 1).toNat).1 else 0

/-- Auxiliary comparison sequence `t_n` (`\eqref{E:pt26}`–`\eqref{E:pt27}`) for `n ≥ 1`
(defaulting to `0` for `n < 1`). -/
noncomputable def compT (α p q : ℝ) (x y : ℤ → ℝ) (n : ℤ) : ℝ :=
  if 1 ≤ n then (compPair α p q (x 1) (x 2) (x 3) (y 1) (y 2) (y 3) (n - 1).toNat).2 else 0

@[simp]
theorem compS_one (α p q : ℝ) (x y : ℤ → ℝ) : compS α p q x y 1 = x 1 := by
  simp [compS, compPair]

@[simp]
theorem compS_two (α p q : ℝ) (x y : ℤ → ℝ) : compS α p q x y 2 = x 2 := by
  simp [compS, compPair]

@[simp]
theorem compS_three (α p q : ℝ) (x y : ℤ → ℝ) : compS α p q x y 3 = x 3 := by
  simp [compS, compPair]

@[simp]
theorem compT_one (α p q : ℝ) (x y : ℤ → ℝ) : compT α p q x y 1 = y 1 := by
  simp [compT, compPair]

@[simp]
theorem compT_two (α p q : ℝ) (x y : ℤ → ℝ) : compT α p q x y 2 = y 2 := by
  simp [compT, compPair]

@[simp]
theorem compT_three (α p q : ℝ) (x y : ℤ → ℝ) : compT α p q x y 3 = y 3 := by
  simp [compT, compPair]

/-- Recurrence relation `\eqref{E:pt26}` for `compS` at `n ≥ 4`. -/
theorem compS_recurrence (α p q : ℝ) (x y : ℤ → ℝ) {n : ℤ} (hn : 4 ≤ n) :
    compS α p q x y n = α + (1 / α ^ p) * compT α p q x y (n - 1) := by
  have hn1 : 1 ≤ n := by omega
  have hnm1 : 1 ≤ n - 1 := by omega
  simp only [compS, compT, hn1, hnm1, ↓reduceIte]
  set k : ℕ := (n - 4).toNat
  have hk3 : (n - 1).toNat = k + 3 := by omega
  have hk2 : (n - 1 - 1).toNat = k + 2 := by omega
  rw [hk3, hk2]
  simp [compPair]

/-- Recurrence relation `\eqref{E:pt26}` for `compT` at `n ≥ 4`. -/
theorem compT_recurrence (α p q : ℝ) (x y : ℤ → ℝ) {n : ℤ} (hn : 4 ≤ n) :
    compT α p q x y n = α + (1 / α ^ q) * compS α p q x y (n - 1) := by
  have hn1 : 1 ≤ n := by omega
  have hnm1 : 1 ≤ n - 1 := by omega
  simp only [compS, compT, hn1, hnm1, ↓reduceIte]
  set k : ℕ := (n - 4).toNat
  have hk3 : (n - 1).toNat = k + 3 := by omega
  have hk2 : (n - 1 - 1).toNat = k + 2 := by omega
  rw [hk3, hk2]
  simp [compPair]

@[simp]
theorem compS_four (α p q : ℝ) (x y : ℤ → ℝ) :
    compS α p q x y 4 = α + (1 / α ^ p) * y 3 := by
  rw [compS_recurrence α p q x y le_rfl]
  norm_num

@[simp]
theorem compT_four (α p q : ℝ) (x y : ℤ → ℝ) :
    compT α p q x y 4 = α + (1 / α ^ q) * x 3 := by
  rw [compT_recurrence α p q x y le_rfl]
  norm_num

/-- Equation `\eqref{E:pt28}`: `x n < compS α p q x y n` and `y n < compT α p q x y n` for all
`n ≥ 4`. -/
theorem sol_lt_comp {α p q : ℝ} (hα : 1 < α) (hp0 : 0 < p) (hp1 : p ≤ 1)
    (hq0 : 0 < q) (hq1 : q ≤ 1) {x y : ℤ → ℝ} (hsol : IsPositiveSolution α p q x y)
    {n : ℤ} (hn : 4 ≤ n) :
    x n < compS α p q x y n ∧ y n < compT α p q x y n := by
  have hα_pos : 0 < α := zero_lt_one.trans hα
  suffices h : ∀ k : ℕ,
      x ((k : ℤ) + 4) < compS α p q x y ((k : ℤ) + 4) ∧
      y ((k : ℤ) + 4) < compT α p q x y ((k : ℤ) + 4) by
    have hk := h (n - 4).toNat
    have heq : ((n - 4).toNat : ℤ) + 4 = n := by omega
    rwa [heq] at hk
  intro k
  induction k with
  | zero =>
    obtain ⟨hx4, hy4⟩ := sol_lt_linear_step hα hp0 hp1 hq0 hq1 hsol (n := 4) le_rfl
    norm_num at hx4 hy4 ⊢
    exact ⟨hx4, hy4⟩
  | succ k ih =>
    have hm : (4 : ℤ) ≤ (k + 1 : ℕ) + 4 := by omega
    obtain ⟨hx_lin, hy_lin⟩ := sol_lt_linear_step hα hp0 hp1 hq0 hq1 hsol hm
    have hidx : ((k + 1 : ℕ) : ℤ) + 4 - 1 = (k : ℤ) + 4 := by push_cast; ring
    rw [hidx] at hx_lin hy_lin
    rw [compS_recurrence α p q x y hm, compT_recurrence α p q x y hm, hidx]
    have hcp : 0 < 1 / α ^ p := by positivity
    have hcq : 0 < 1 / α ^ q := by positivity
    have hx_step : (1 / α ^ p) * y ((k : ℤ) + 4) < (1 / α ^ p) * compT α p q x y ((k : ℤ) + 4) :=
      mul_lt_mul_of_pos_left ih.2 hcp
    have hy_step : (1 / α ^ q) * x ((k : ℤ) + 4) < (1 / α ^ q) * compS α p q x y ((k : ℤ) + 4) :=
      mul_lt_mul_of_pos_left ih.1 hcq
    exact ⟨by linarith, by linarith⟩

/-! ### 3. Decoupled two-step recurrences (`\eqref{E:pt29}`–`\eqref{E:pt32}`) -/

/-- Decoupled two-step recurrence `\eqref{E:pt29}`–`\eqref{E:pt30}` for `compS` at `n ≥ 3`. -/
theorem compS_add_two {α : ℝ} (hα : 0 < α) (p q : ℝ) (x y : ℤ → ℝ) {n : ℤ} (hn : 3 ≤ n) :
    compS α p q x y (n + 2) =
      (1 / α ^ (p + q)) * compS α p q x y n + (α ^ (1 - p) + α) := by
  rw [compS_recurrence α p q x y (by omega), compT_recurrence α p q x y (by omega)]
  have hsub : n + 2 - 1 = n + 1 := by omega
  have hsub2 : n + 1 - 1 = n := by omega
  rw [hsub, hsub2]
  have hpow_sub : α ^ (1 - p) = (1 / α ^ p) * α := by
    rw [Real.rpow_sub hα, Real.rpow_one, one_div_mul_eq_div]
  have hpow_add : 1 / α ^ (p + q) = (1 / α ^ p) * (1 / α ^ q) := by
    rw [Real.rpow_add hα, one_div_mul_one_div]
  rw [hpow_sub, hpow_add]
  ring

/-- Decoupled two-step recurrence `\eqref{E:pt29}`–`\eqref{E:pt30}` for `compT` at `n ≥ 3`. -/
theorem compT_add_two {α : ℝ} (hα : 0 < α) (p q : ℝ) (x y : ℤ → ℝ) {n : ℤ} (hn : 3 ≤ n) :
    compT α p q x y (n + 2) =
      (1 / α ^ (p + q)) * compT α p q x y n + (α ^ (1 - q) + α) := by
  rw [compT_recurrence α p q x y (by omega), compS_recurrence α p q x y (by omega)]
  have hsub : n + 2 - 1 = n + 1 := by omega
  have hsub2 : n + 1 - 1 = n := by omega
  rw [hsub, hsub2]
  have hpow_sub : α ^ (1 - q) = (1 / α ^ q) * α := by
    rw [Real.rpow_sub hα, Real.rpow_one, one_div_mul_eq_div]
  have hpow_add : 1 / α ^ (p + q) = (1 / α ^ q) * (1 / α ^ p) := by
    rw [Real.rpow_add hα, mul_comm (α ^ p), one_div_mul_one_div]
  rw [hpow_sub, hpow_add]
  ring

private lemma linear_recurrence_closed_form {u : ℕ → ℝ} {a d : ℝ} (ha : a ≠ 1)
    (hrec : ∀ n : ℕ, u (n + 1) = a * u n + d) (n : ℕ) :
    u n = u 0 * a ^ n + (d / (1 - a)) * (1 - a ^ n) := by
  have h1a : 1 - a ≠ 0 := sub_ne_zero.mpr ha.symm
  induction n with
  | zero => simp
  | succ n ih =>
    rw [hrec n, ih, pow_succ]
    have hd : d = (d / (1 - a)) * (1 - a) := by field_simp [h1a]
    calc a * (u 0 * a ^ n + (d / (1 - a)) * (1 - a ^ n)) + d
        = a * (u 0 * a ^ n + (d / (1 - a)) * (1 - a ^ n)) + (d / (1 - a)) * (1 - a) := by
          nth_rw 2 [hd]
      _ = u 0 * (a ^ n * a) + (d / (1 - a)) * (1 - a ^ n * a) := by ring

private lemma one_div_rpow_add_lt_one {α p q : ℝ} (hα : 1 < α) (hp : 0 < p) (hq : 0 < q) :
    1 / α ^ (p + q) < 1 := by
  have hpq : 0 < p + q := add_pos hp hq
  have h1 : 1 < α ^ (p + q) := Real.one_lt_rpow hα hpq
  exact (div_lt_one (zero_lt_one.trans h1)).mpr h1

/-- Odd-indexed closed form `\eqref{E:pt31}` for `compS`: for all `n ≥ 0`,
`compS α p q x y (2 * n + 3) = x 3 * a ^ n + (b / (1 - a)) * (1 - a ^ n)`. -/
theorem compS_two_mul_add_three {α p q : ℝ} (hα : 1 < α) (hp : 0 < p) (hq : 0 < q)
    (x y : ℤ → ℝ) (n : ℕ) :
    compS α p q x y (2 * (n : ℤ) + 3) =
      x 3 * (1 / α ^ (p + q)) ^ n +
        ((α ^ (1 - p) + α) / (1 - 1 / α ^ (p + q))) * (1 - (1 / α ^ (p + q)) ^ n) := by
  have hα_pos : 0 < α := zero_lt_one.trans hα
  have ha : 1 / α ^ (p + q) ≠ 1 := (one_div_rpow_add_lt_one hα hp hq).ne
  have h := linear_recurrence_closed_form
    (u := fun m : ℕ ↦ compS α p q x y (2 * (m : ℤ) + 3)) (d := α ^ (1 - p) + α) ha
    (fun m ↦ ?_) n
  · simpa using h
  · have hm : (3 : ℤ) ≤ 2 * (m : ℤ) + 3 := by omega
    have hidx : 2 * ((m + 1 : ℕ) : ℤ) + 3 = 2 * (m : ℤ) + 3 + 2 := by push_cast; ring
    rw [hidx]
    exact compS_add_two hα_pos p q x y hm

/-- Odd-indexed closed form `\eqref{E:pt32}` for `compT`: for all `n ≥ 0`,
`compT α p q x y (2 * n + 3) = y 3 * a ^ n + (c / (1 - a)) * (1 - a ^ n)`. -/
theorem compT_two_mul_add_three {α p q : ℝ} (hα : 1 < α) (hp : 0 < p) (hq : 0 < q)
    (x y : ℤ → ℝ) (n : ℕ) :
    compT α p q x y (2 * (n : ℤ) + 3) =
      y 3 * (1 / α ^ (p + q)) ^ n +
        ((α ^ (1 - q) + α) / (1 - 1 / α ^ (p + q))) * (1 - (1 / α ^ (p + q)) ^ n) := by
  have hα_pos : 0 < α := zero_lt_one.trans hα
  have ha : 1 / α ^ (p + q) ≠ 1 := (one_div_rpow_add_lt_one hα hp hq).ne
  have h := linear_recurrence_closed_form
    (u := fun m : ℕ ↦ compT α p q x y (2 * (m : ℤ) + 3)) (d := α ^ (1 - q) + α) ha
    (fun m ↦ ?_) n
  · simpa using h
  · have hm : (3 : ℤ) ≤ 2 * (m : ℤ) + 3 := by omega
    have hidx : 2 * ((m + 1 : ℕ) : ℤ) + 3 = 2 * (m : ℤ) + 3 + 2 := by push_cast; ring
    rw [hidx]
    exact compT_add_two hα_pos p q x y hm

/-- Even-indexed closed form for `compS` starting at index `4`: for all `n ≥ 0`,
`compS α p q x y (2 * n + 4) = (α + (1 / α ^ p) * y 3) * a ^ n + (b / (1 - a)) * (1 - a ^ n)`. -/
theorem compS_two_mul_add_four {α p q : ℝ} (hα : 1 < α) (hp : 0 < p) (hq : 0 < q)
    (x y : ℤ → ℝ) (n : ℕ) :
    compS α p q x y (2 * (n : ℤ) + 4) =
      (α + (1 / α ^ p) * y 3) * (1 / α ^ (p + q)) ^ n +
        ((α ^ (1 - p) + α) / (1 - 1 / α ^ (p + q))) * (1 - (1 / α ^ (p + q)) ^ n) := by
  have hα_pos : 0 < α := zero_lt_one.trans hα
  have ha : 1 / α ^ (p + q) ≠ 1 := (one_div_rpow_add_lt_one hα hp hq).ne
  have h := linear_recurrence_closed_form
    (u := fun m : ℕ ↦ compS α p q x y (2 * (m : ℤ) + 4)) (d := α ^ (1 - p) + α) ha
    (fun m ↦ ?_) n
  · have hz : compS α p q x y (2 * ((0 : ℕ) : ℤ) + 4) = α + (1 / α ^ p) * y 3 := by
      norm_num
    rwa [hz] at h
  · have hm : (3 : ℤ) ≤ 2 * (m : ℤ) + 4 := by omega
    have hidx : 2 * ((m + 1 : ℕ) : ℤ) + 4 = 2 * (m : ℤ) + 4 + 2 := by push_cast; ring
    rw [hidx]
    exact compS_add_two hα_pos p q x y hm

/-- Even-indexed closed form for `compT` starting at index `4`: for all `n ≥ 0`,
`compT α p q x y (2 * n + 4) = (α + (1 / α ^ q) * x 3) * a ^ n + (c / (1 - a)) * (1 - a ^ n)`. -/
theorem compT_two_mul_add_four {α p q : ℝ} (hα : 1 < α) (hp : 0 < p) (hq : 0 < q)
    (x y : ℤ → ℝ) (n : ℕ) :
    compT α p q x y (2 * (n : ℤ) + 4) =
      (α + (1 / α ^ q) * x 3) * (1 / α ^ (p + q)) ^ n +
        ((α ^ (1 - q) + α) / (1 - 1 / α ^ (p + q))) * (1 - (1 / α ^ (p + q)) ^ n) := by
  have hα_pos : 0 < α := zero_lt_one.trans hα
  have ha : 1 / α ^ (p + q) ≠ 1 := (one_div_rpow_add_lt_one hα hp hq).ne
  have h := linear_recurrence_closed_form
    (u := fun m : ℕ ↦ compT α p q x y (2 * (m : ℤ) + 4)) (d := α ^ (1 - q) + α) ha
    (fun m ↦ ?_) n
  · have hz : compT α p q x y (2 * ((0 : ℕ) : ℤ) + 4) = α + (1 / α ^ q) * x 3 := by
      norm_num
    rwa [hz] at h
  · have hm : (3 : ℤ) ≤ 2 * (m : ℤ) + 4 := by omega
    have hidx : 2 * ((m + 1 : ℕ) : ℤ) + 4 = 2 * (m : ℤ) + 4 + 2 := by push_cast; ring
    rw [hidx]
    exact compT_add_two hα_pos p q x y hm

/-! ### 4. Theorem 3.1: Boundedness and persistence -/

/-- **Theorem 3.1**: for `1 < α`, `0 < p ≤ 1`, `0 < q ≤ 1`, and any positive
solution `(x, y)` of `\eqref{E:pt1}`, every term for `n ≥ 1` persists strictly above `α` and
satisfies explicit geometric upper bounds on the even subsequence `2 * n + 4` and the odd
subsequence `2 * n + 3` for all `n : ℕ`. -/
theorem theorem_3_1_boundedness_and_persistence {α p q : ℝ}
    (hα : 1 < α) (hp0 : 0 < p) (hp1 : p ≤ 1) (hq0 : 0 < q) (hq1 : q ≤ 1)
    {x y : ℤ → ℝ} (hsol : IsPositiveSolution α p q x y) (n : ℕ) :
    (α < x (2 * (n : ℤ) + 4) ∧
      x (2 * (n : ℤ) + 4) ≤
        (α + (1 / α ^ p) * y 3) * (1 / α ^ (p + q)) ^ n +
          ((α ^ (1 - p) + α) / (1 - 1 / α ^ (p + q))) * (1 - (1 / α ^ (p + q)) ^ n)) ∧
    (α < x (2 * (n : ℤ) + 3) ∧
      x (2 * (n : ℤ) + 3) ≤
        x 3 * (1 / α ^ (p + q)) ^ n +
          ((α ^ (1 - p) + α) / (1 - 1 / α ^ (p + q))) * (1 - (1 / α ^ (p + q)) ^ n)) ∧
    (α < y (2 * (n : ℤ) + 4) ∧
      y (2 * (n : ℤ) + 4) ≤
        (α + (1 / α ^ q) * x 3) * (1 / α ^ (p + q)) ^ n +
          ((α ^ (1 - q) + α) / (1 - 1 / α ^ (p + q))) * (1 - (1 / α ^ (p + q)) ^ n)) ∧
    (α < y (2 * (n : ℤ) + 3) ∧
      y (2 * (n : ℤ) + 3) ≤
        y 3 * (1 / α ^ (p + q)) ^ n +
          ((α ^ (1 - q) + α) / (1 - 1 / α ^ (p + q))) * (1 - (1 / α ^ (p + q)) ^ n)) := by
  have heven_ge : (4 : ℤ) ≤ 2 * (n : ℤ) + 4 := by omega
  have hodd_ge : (3 : ℤ) ≤ 2 * (n : ℤ) + 3 := by omega
  obtain ⟨hx_even_gt, hy_even_gt⟩ := hsol.gt_alpha (by omega : (1 : ℤ) ≤ 2 * (n : ℤ) + 4)
  obtain ⟨hx_odd_gt, hy_odd_gt⟩ := hsol.gt_alpha (by omega : (1 : ℤ) ≤ 2 * (n : ℤ) + 3)
  obtain ⟨hx_even_lt, hy_even_lt⟩ := sol_lt_comp hα hp0 hp1 hq0 hq1 hsol heven_ge
  rw [compS_two_mul_add_four hα hp0 hq0 x y n] at hx_even_lt
  rw [compT_two_mul_add_four hα hp0 hq0 x y n] at hy_even_lt
  have hx_odd_le : x (2 * (n : ℤ) + 3) ≤ compS α p q x y (2 * (n : ℤ) + 3) := by
    cases n with
    | zero => norm_num
    | succ m =>
      have hm4 : (4 : ℤ) ≤ 2 * ((m + 1 : ℕ) : ℤ) + 3 := by omega
      exact (sol_lt_comp hα hp0 hp1 hq0 hq1 hsol hm4).1.le
  have hy_odd_le : y (2 * (n : ℤ) + 3) ≤ compT α p q x y (2 * (n : ℤ) + 3) := by
    cases n with
    | zero => norm_num
    | succ m =>
      have hm4 : (4 : ℤ) ≤ 2 * ((m + 1 : ℕ) : ℤ) + 3 := by omega
      exact (sol_lt_comp hα hp0 hp1 hq0 hq1 hsol hm4).2.le
  rw [compS_two_mul_add_three hα hp0 hq0 x y n] at hx_odd_le
  rw [compT_two_mul_add_three hα hp0 hq0 x y n] at hy_odd_le
  exact ⟨⟨hx_even_gt, hx_even_lt.le⟩, ⟨hx_odd_gt, hx_odd_le⟩,
    ⟨hy_even_gt, hy_even_lt.le⟩, ⟨hy_odd_gt, hy_odd_le⟩⟩

private lemma convex_comb_le_max {u L a : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (n : ℕ) :
    u * a ^ n + L * (1 - a ^ n) ≤ max u L := by
  have han0 : 0 ≤ a ^ n := pow_nonneg ha0 n
  have han1 : 0 ≤ 1 - a ^ n := sub_nonneg.mpr (pow_le_one₀ ha0 ha1)
  calc u * a ^ n + L * (1 - a ^ n)
      ≤ max u L * a ^ n + max u L * (1 - a ^ n) :=
        add_le_add (mul_le_mul_of_nonneg_right (le_max_left u L) han0)
          (mul_le_mul_of_nonneg_right (le_max_right u L) han1)
    _ = max u L := by ring

/-- Uniform persistence and explicit uniform upper bounds for all `n ≥ 1`: when `1 < α` and
`0 < p, q ≤ 1`, every positive solution `(x, y)` satisfies `α < x n ≤ M_x` and `α < y n ≤ M_y`
for all `n ≥ 1`. -/
theorem positive_solution_bddAbove_and_persists {α p q : ℝ}
    (hα : 1 < α) (hp0 : 0 < p) (hp1 : p ≤ 1) (hq0 : 0 < q) (hq1 : q ≤ 1)
    {x y : ℤ → ℝ} (hsol : IsPositiveSolution α p q x y) :
    ∃ M_x M_y : ℝ, ∀ n : ℤ, 1 ≤ n →
      α < x n ∧ x n ≤ M_x ∧ α < y n ∧ y n ≤ M_y := by
  let a : ℝ := 1 / α ^ (p + q)
  let L_x : ℝ := (α ^ (1 - p) + α) / (1 - a)
  let L_y : ℝ := (α ^ (1 - q) + α) / (1 - a)
  let s4 : ℝ := α + (1 / α ^ p) * y 3
  let t4 : ℝ := α + (1 / α ^ q) * x 3
  refine ⟨max (x 1) (max (x 2) (max (x 3) (max s4 L_x))),
    max (y 1) (max (y 2) (max (y 3) (max t4 L_y))), fun n hn ↦ ?_⟩
  have ha0 : 0 ≤ a := by dsimp [a]; positivity
  have ha1 : a ≤ 1 := (one_div_rpow_add_lt_one hα hp0 hq0).le
  obtain ⟨hx_gt, hy_gt⟩ := hsol.gt_alpha hn
  refine ⟨hx_gt, ?_, hy_gt, ?_⟩
  · by_cases hn1 : n = 1
    · subst hn1; exact le_max_left _ _
    · by_cases hn2 : n = 2
      · subst hn2; exact (le_max_left _ _).trans (le_max_right _ _)
      · have hn3 : 3 ≤ n := by omega
        set m : ℕ := (n - 3).toNat
        have hm_eq : n = 2 * (m / 2 : ℕ) + 3 ∨ n = 2 * (m / 2 : ℕ) + 4 := by omega
        obtain ⟨⟨_, hxe4⟩, ⟨_, hxe3⟩, _, _⟩ :=
          theorem_3_1_boundedness_and_persistence hα hp0 hp1 hq0 hq1 hsol (m / 2)
        rcases hm_eq with heq | heq
        · rw [heq]
          refine hxe3.trans ((convex_comb_le_max ha0 ha1 (m / 2)).trans (max_le ?_ ?_))
          · exact (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
          · exact (le_max_right _ _).trans
              ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))
        · rw [heq]
          exact hxe4.trans ((convex_comb_le_max ha0 ha1 (m / 2)).trans
            ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))))
  · by_cases hn1 : n = 1
    · subst hn1; exact le_max_left _ _
    · by_cases hn2 : n = 2
      · subst hn2; exact (le_max_left _ _).trans (le_max_right _ _)
      · have hn3 : 3 ≤ n := by omega
        set m : ℕ := (n - 3).toNat
        have hm_eq : n = 2 * (m / 2 : ℕ) + 3 ∨ n = 2 * (m / 2 : ℕ) + 4 := by omega
        obtain ⟨_, _, ⟨_, hye4⟩, ⟨_, hye3⟩⟩ :=
          theorem_3_1_boundedness_and_persistence hα hp0 hp1 hq0 hq1 hsol (m / 2)
        rcases hm_eq with heq | heq
        · rw [heq]
          refine hye3.trans ((convex_comb_le_max ha0 ha1 (m / 2)).trans (max_le ?_ ?_))
          · exact (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
          · exact (le_max_right _ _).trans
              ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))
        · rw [heq]
          exact hye4.trans ((convex_comb_le_max ha0 ha1 (m / 2)).trans
            ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))))

/-! ### 5. Counterexample to the `2n + 2` upper bound in `\eqref{E:pt33}` -/

/-- Counterexample on a genuine positive solution (`α = 2`, `p = 1`, `q = 1`, initial data
`(2, 2, 1/100, 2, 2, 2)`) showing that the `2n + 2` upper bound
`x (2n + 2) ≤ x 2 * a ^ n + (b / (1 - a)) * (1 - a ^ n)` written in `\eqref{E:pt33}` fails at
`n = 1` (`2n + 2 = 4`, where `x 4 = 61252 / 401 > 152` while the bound equals `6001 / 1600 < 4`). -/
theorem theorem_3_1_even_bound_counterexample :
    ∃ (α p q : ℝ) (x y : ℤ → ℝ),
      1 < α ∧ 0 < p ∧ p ≤ 1 ∧ 0 < q ∧ q ≤ 1 ∧
      IsPositiveSolution α p q x y ∧
      ¬ (x (2 * (1 : ℤ) + 2) ≤
          x 2 * (1 / α ^ (p + q)) ^ (1 : ℕ) +
            ((α ^ (1 - p) + α) / (1 - 1 / α ^ (p + q))) *
              (1 - (1 / α ^ (p + q)) ^ (1 : ℕ))) := by
  let x := solX 2 1 1 2 2 (1 / 100) 2 2 2
  let y := solY 2 1 1 2 2 (1 / 100) 2 2 2
  have hsol : IsPositiveSolution 2 1 1 x y :=
    isPositiveSolution_sol (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hx1 : x 1 = 3 := by
    have h := (hsol.2 0 le_rfl).1
    norm_num [x, y] at h ⊢
    linarith
  have hy1 : y 1 = 401 / 200 := by
    have h := (hsol.2 0 le_rfl).2
    norm_num [x, y] at h ⊢
    linarith
  have hx2 : x 2 = 1201 / 400 := by
    have h := (hsol.2 1 (by norm_num)).1
    norm_num [x, y, hy1] at h ⊢
    linarith
  have hy2 : y 2 = 7 / 2 := by
    have h := (hsol.2 1 (by norm_num)).2
    norm_num [x, y, hx1] at h ⊢
    linarith
  have hy3 : y 3 = 1209 / 4 := by
    have h := (hsol.2 2 (by norm_num)).2
    norm_num [x, y, hx2] at h ⊢
    linarith
  have hx4 : x 4 = 61252 / 401 := by
    have h := (hsol.2 3 (by norm_num)).1
    norm_num [x, y, hy3, hy1] at h ⊢
    linarith
  refine ⟨2, 1, 1, x, y, by norm_num, by norm_num, le_rfl, by norm_num, le_rfl, hsol, ?_⟩
  norm_num [hx2, hx4]

end Papers.arxiv_2108_05534

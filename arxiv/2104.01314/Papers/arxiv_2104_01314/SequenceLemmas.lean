module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Quoc Tran-Dinh, "A Unified Convergence Rate
   Analysis of The Accelerated Smoothed Gap Reduction Algorithm", arXiv:2104.01314 (v2),
   https://arxiv.org/abs/2104.01314. Original paper copyright (c) 2021 Quoc Tran-Dinh, licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4 (licensed under Apache-2.0); no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.Basic

import Mathlib.Tactic.Positivity

/-!
# Technical Sequence Recurrences, Norm Identities, and Momentum Estimates for ASGARD+

Complete formalization of the scalar step-size recurrences, smoothing-parameter products,
Hilbert-space norm identities, and Nesterov momentum extrapolation bounds from Appendix 1 of
Quoc Tran-Dinh, *A Unified Convergence Rate Analysis of The Accelerated Smoothed Gap Reduction
Algorithm* (`arXiv:2104.01314v2`).

## Main declarations

- **Step products and smoothness recursion**: `Papers.arxiv_2104_01314.stepProdOneSub`,
  `Papers.arxiv_2104_01314.stepProdOneSub_def`,
  `Papers.arxiv_2104_01314.stepProdOneSub_of_lt`,
  `Papers.arxiv_2104_01314.stepProdOneSub_self`,
  `Papers.arxiv_2104_01314.stepProdOneSub_succ_right`,
  `Papers.arxiv_2104_01314.stepProdOneSub_succ_left`,
  `Papers.arxiv_2104_01314.stepProdOneSub_nonneg`,
  `Papers.arxiv_2104_01314.stepProdOneSub_const`,
  `Papers.arxiv_2104_01314.stepProdOneSub_const_one_pred`,
  `Papers.arxiv_2104_01314.stepProdOneAdd`,
  `Papers.arxiv_2104_01314.stepProdOneAdd_def`,
  `Papers.arxiv_2104_01314.stepProdOneAdd_of_lt`,
  `Papers.arxiv_2104_01314.stepProdOneAdd_self`,
  `Papers.arxiv_2104_01314.stepProdOneAdd_succ_right`,
  `Papers.arxiv_2104_01314.stepProdOneAdd_pos`,
  `Papers.arxiv_2104_01314.stepProdOneAdd_const`,
  `Papers.arxiv_2104_01314.asgardBeta`, `Papers.arxiv_2104_01314.asgardBeta_def`,
  `Papers.arxiv_2104_01314.asgardBeta_zero`, `Papers.arxiv_2104_01314.asgardBeta_succ`,
  `Papers.arxiv_2104_01314.asgardBeta_pos`, `Papers.arxiv_2104_01314.asgardBeta_nonneg`,
  `Papers.arxiv_2104_01314.asgardBeta_eq_div_stepProdOneAdd`,
  `Papers.arxiv_2104_01314.asgardBeta_const`.
- **Quadratic step-size sequence**: `Papers.arxiv_2104_01314.asgardQuadTau`,
  `Papers.arxiv_2104_01314.asgardQuadTau_def`,
  `Papers.arxiv_2104_01314.asgardQuadTau_zero`,
  `Papers.arxiv_2104_01314.asgardQuadTau_succ`,
  `Papers.arxiv_2104_01314.asgardQuadTau_pos`,
  `Papers.arxiv_2104_01314.asgardQuadTau_le_one`,
  `Papers.arxiv_2104_01314.asgardQuadTau_mem_Ioc`,
  `Papers.arxiv_2104_01314.asgardQuadTau_lt_one`,
  `Papers.arxiv_2104_01314.asgardQuadTau_mem_Ioo`,
  `Papers.arxiv_2104_01314.asgardQuadTau_strictAnti`,
  `Papers.arxiv_2104_01314.asgardQuadTau_succ_sq`,
  `Papers.arxiv_2104_01314.asgardQuadTau_sq_eq`,
  `Papers.arxiv_2104_01314.inv_add_inv_le_asgardQuadTau`,
  `Papers.arxiv_2104_01314.asgardQuadTau_lt_two_div`,
  `Papers.arxiv_2104_01314.asgardQuadTau_le_two_div`,
  `Papers.arxiv_2104_01314.inv_one_add_le_one_sub_asgardQuadTau`,
  `Papers.arxiv_2104_01314.inv_one_add_le_one_sub_asgardQuadTau_of_two_le`,
  `Papers.arxiv_2104_01314.one_sub_asgardQuadTau_le_inv_one_add`,
  `Papers.arxiv_2104_01314.one_sub_asgardQuadTau_le_inv_one_add_of_one_le`,
  `Papers.arxiv_2104_01314.stepProdOneSub_asgardQuadTau_eq`,
  `Papers.arxiv_2104_01314.stepProdOneSub_asgardQuadTau_zero`,
  `Papers.arxiv_2104_01314.stepProdOneSub_asgardQuadTau_zero_le`,
  `Papers.arxiv_2104_01314.div_sq_le_stepProdOneAdd_asgardQuadTau`,
  `Papers.arxiv_2104_01314.stepProdOneAdd_asgardQuadTau_le_div_sq`,
  `Papers.arxiv_2104_01314.div_sq_add_one_le_mul_asgardQuadTau_sq`,
  `Papers.arxiv_2104_01314.mul_asgardQuadTau_sq_le_asgardBeta`,
  `Papers.arxiv_2104_01314.asgardBeta_le_mul_asgardQuadTau_sq`,
  `Papers.arxiv_2104_01314.mul_asgardQuadTau_sq_le_four_mul_div`,
  `Papers.arxiv_2104_01314.mul_asgardQuadTau_sq_lt_four_mul_div`,
  `Papers.arxiv_2104_01314.asgardQuadTau_erratum_lower_bound_false`,
  `Papers.arxiv_2104_01314.asgardQuadTau_one_one_sq`,
  `Papers.arxiv_2104_01314.asgardQuadTau_one_one_sq_le`,
  `Papers.arxiv_2104_01314.four_div_asgardQuadTau_one_two_sq_le`,
  `Papers.arxiv_2104_01314.asgardBeta_asgardQuadTau_one_pred_le`,
  `Papers.arxiv_2104_01314.stepProdOneSub_asgardQuadTau_one_pred_le`.
- **Cubic step-size sequence**: `Papers.arxiv_2104_01314.existsUnique_cubicStepRoot`,
  `Papers.arxiv_2104_01314.cubicStepRoot`,
  `Papers.arxiv_2104_01314.cubicStepRoot_def`,
  `Papers.arxiv_2104_01314.cubicStepRoot_mem_Ioo`,
  `Papers.arxiv_2104_01314.cubicStepRoot_pos`,
  `Papers.arxiv_2104_01314.cubicStepRoot_lt_one`,
  `Papers.arxiv_2104_01314.cubicStepRoot_cubic_eq`,
  `Papers.arxiv_2104_01314.eq_cubicStepRoot_iff`,
  `Papers.arxiv_2104_01314.asgardCubicTau`,
  `Papers.arxiv_2104_01314.asgardCubicTau_def`,
  `Papers.arxiv_2104_01314.asgardCubicTau_zero`,
  `Papers.arxiv_2104_01314.asgardCubicTau_succ`,
  `Papers.arxiv_2104_01314.asgardCubicTau_pos`,
  `Papers.arxiv_2104_01314.asgardCubicTau_le_one`,
  `Papers.arxiv_2104_01314.asgardCubicTau_mem_Ioc`,
  `Papers.arxiv_2104_01314.asgardCubicTau_succ_mem_Ioo`,
  `Papers.arxiv_2104_01314.asgardCubicTau_cubic_eq`,
  `Papers.arxiv_2104_01314.asgardCubicTau_one_add_mul_sq`,
  `Papers.arxiv_2104_01314.inv_add_one_le_asgardCubicTau`,
  `Papers.arxiv_2104_01314.asgardCubicTau_le_two_div`,
  `Papers.arxiv_2104_01314.stepProdOneSub_asgardCubicTau_le`,
  `Papers.arxiv_2104_01314.stepProdOneSub_asgardCubicTau_pred_le`,
  `Papers.arxiv_2104_01314.asgardBeta_asgardCubicTau_le`,
  `Papers.arxiv_2104_01314.asgardBeta_asgardCubicTau_pred_le`.
- **Hilbert-space norm identities and momentum extrapolation bounds**:
  `Papers.arxiv_2104_01314.mul_norm_sub_sq_add_mul_norm_sub_sq`,
  `Papers.arxiv_2104_01314.mul_one_sub_norm_sub_sq_add_eq`,
  `Papers.arxiv_2104_01314.omegaLowerBound_le_omegaUpperBound`,
  `Papers.arxiv_2104_01314.momentum_norm_sq_sub_le_of_omega_mem`,
  `Papers.arxiv_2104_01314.momentum_norm_sub_smul_sq_le_of_omega_mem`,
  `Papers.arxiv_2104_01314.momentum_norm_sq_sub_le_of_eta`,
  `Papers.arxiv_2104_01314.momentum_mul_sq_norm_one_div_smul_sub_le_of_eta`.

## Source correspondence

Anchored to `OptLetter2021_Revision_June.tex` (`arXiv:2104.01314v2`):
- `\eqref{eq:Lk_m_k}` and constant-step Case 3 formulas (`lines 413, 681`):
  `asgardBeta`, `asgardBeta_eq_div_stepProdOneAdd`, `asgardBeta_const`, `stepProdOneSub_const`.
- Lemma 5(a) (`\label{le:tech_lemma}`, `lines 882–898, 908–918`) and Case 2 numerical bounds
  (`lines 601–602, 619–623`): `asgardQuadTau`, `asgardQuadTau_succ_sq`, `asgardQuadTau_sq_eq`,
  `inv_add_inv_le_asgardQuadTau`, `asgardQuadTau_lt_two_div`,
  `inv_one_add_le_one_sub_asgardQuadTau`, `one_sub_asgardQuadTau_le_inv_one_add`,
  `stepProdOneSub_asgardQuadTau_eq`, `stepProdOneSub_asgardQuadTau_zero`,
  `stepProdOneSub_asgardQuadTau_zero_le`, `div_sq_le_stepProdOneAdd_asgardQuadTau`,
  `stepProdOneAdd_asgardQuadTau_le_div_sq`, `div_sq_add_one_le_mul_asgardQuadTau_sq`,
  `mul_asgardQuadTau_sq_le_asgardBeta`, `asgardBeta_le_mul_asgardQuadTau_sq`,
  `mul_asgardQuadTau_sq_le_four_mul_div`, `asgardQuadTau_one_one_sq`,
  `asgardQuadTau_one_one_sq_le`, `four_div_asgardQuadTau_one_two_sq_le`,
  `asgardBeta_asgardQuadTau_one_pred_le`, `stepProdOneSub_asgardQuadTau_one_pred_le`.
- Lemma 5(b) (`\label{le:tech_lemma}`, `lines 899–903, 919–934`):
  `existsUnique_cubicStepRoot`, `cubicStepRoot`, `asgardCubicTau`, `asgardCubicTau_cubic_eq`,
  `asgardCubicTau_one_add_mul_sq`, `inv_add_one_le_asgardCubicTau`, `asgardCubicTau_le_two_div`,
  `stepProdOneSub_asgardCubicTau_le`, `asgardBeta_asgardCubicTau_le`.
- Lemma 6 (`\label{le:tech_lemma2}`, `lines 939–955`):
  `mul_norm_sub_sq_add_mul_norm_sub_sq`, `mul_one_sub_norm_sub_sq_add_eq`.
- Lemma 7 (`\label{le:element_est12}`, `lines 960–1061`) and unified `\eqref{eq:param_cond}`
  extrapolation (`lines 418–425, 1219–1228`): `omegaLowerBound_le_omegaUpperBound`,
  `momentum_norm_sq_sub_le_of_omega_mem`, `momentum_norm_sub_smul_sq_le_of_omega_mem`,
  `momentum_norm_sq_sub_le_of_eta`, `momentum_mul_sq_norm_one_div_smul_sub_le_of_eta`.

## Formalization Notes

- In Lemma 5(a) (`\label{le:tech_lemma}`, `line 897` of `arXiv:2104.01314v2`), the leftmost
  inequality in the displayed chain writes
  $\frac{4\beta_0\tau_0^2}{\tau_1^2[\tau_0(k+1)+2]^2} \le \frac{\beta_0\tau_{k+1}^2}{\tau_1^2}$,
  applying the upper-bound expression $\frac{2}{(k+1)+2/\tau_0}$ in place of the lower-bound
  expression $\frac{1}{(k+1)+1/\tau_0}$. Since $\tau_{k+1} < \frac{2}{(k+1)+2/\tau_0}$ for every
  $k \in \mathbb{N}$ and $\tau_0 \in (0, 1]$, the strict reverse inequality holds for all
  $\beta_0 > 0$, $\tau_0 \in (0, 1]$, and $k \in \mathbb{N}$
  (`mul_asgardQuadTau_sq_lt_four_mul_div`, `asgardQuadTau_erratum_lower_bound_false`). The
  repaired sharp lower bound using $\tau_{k+1} \ge \frac{1}{(k+1)+1/\tau_0}$ is proved in
  `div_sq_add_one_le_mul_asgardQuadTau_sq` (and downstream convergence theorems in the paper only
  use $\frac{\beta_0\tau_{k+1}^2}{\tau_1^2} \le \beta_k$ and the upper bounds on $\beta_k$).
-/

public section

namespace Papers.arxiv_2104_01314

/-! ### Step products and smoothness parameter recursion -/

section StepProducts

/-- The step contraction product $\Theta_{l, k} = \prod_{i = l}^k (1 - \tau_i)$ over $[l, k]$. -/
noncomputable def stepProdOneSub (τ : ℕ → ℝ) (l k : ℕ) : ℝ := ∏ i ∈ Finset.Icc l k, (1 - τ i)

theorem stepProdOneSub_def (τ : ℕ → ℝ) (l k : ℕ) :
    stepProdOneSub τ l k = ∏ i ∈ Finset.Icc l k, (1 - τ i) := by
  rw [stepProdOneSub]

@[simp, grind =] theorem stepProdOneSub_of_lt (τ : ℕ → ℝ) {l k : ℕ} (h : k < l) :
    stepProdOneSub τ l k = 1 := by
  rw [stepProdOneSub_def, Finset.Icc_eq_empty_of_lt h, Finset.prod_empty]

@[simp, grind =] theorem stepProdOneSub_self (τ : ℕ → ℝ) (l : ℕ) :
    stepProdOneSub τ l l = 1 - τ l := by
  rw [stepProdOneSub_def, Finset.Icc_self, Finset.prod_singleton]

/-- Right-endpoint recursion $\Theta_{l, k + 1} = \Theta_{l, k} (1 - \tau_{k + 1})$ for
$l \le k + 1$. -/
theorem stepProdOneSub_succ_right (τ : ℕ → ℝ) {l k : ℕ} (hlk : l ≤ k + 1) :
    stepProdOneSub τ l (k + 1) = stepProdOneSub τ l k * (1 - τ (k + 1)) := by
  rw [stepProdOneSub_def, stepProdOneSub_def, ← Finset.insert_Icc_right_eq_Icc_add_one hlk,
    Finset.prod_insert (by simp), mul_comm]

/-- Left-endpoint recursion $\Theta_{l, k} = (1 - \tau_l) \Theta_{l + 1, k}$ for $l \le k$. -/
theorem stepProdOneSub_succ_left (τ : ℕ → ℝ) {l k : ℕ} (hlk : l ≤ k) :
    stepProdOneSub τ l k = (1 - τ l) * stepProdOneSub τ (l + 1) k := by
  rw [stepProdOneSub_def, stepProdOneSub_def, ← Finset.insert_Icc_add_one_left_eq_Icc hlk,
    Finset.prod_insert (by simp)]

/-- Nonnegativity of $\Theta_{l, k}$ when $\tau_i \le 1$ on $[l, k]$. -/
theorem stepProdOneSub_nonneg {τ : ℕ → ℝ} {l k : ℕ} (hτ : ∀ i ∈ Finset.Icc l k, τ i ≤ 1) :
    0 ≤ stepProdOneSub τ l k :=
  Finset.prod_nonneg fun i hi ↦ sub_nonneg.mpr (hτ i hi)

/-- Constant-step closed form $\prod_{i = l}^k (1 - c) = (1 - c)^{k + 1 - l}$ for $l \le k$. -/
@[simp] theorem stepProdOneSub_const (c : ℝ) {l k : ℕ} (hlk : l ≤ k) :
    stepProdOneSub (fun _ ↦ c) l k = (1 - c) ^ (k + 1 - l) := by
  induction k, hlk using Nat.le_induction with
  | base => rw [stepProdOneSub_self, Nat.add_sub_cancel_left, pow_one]
  | succ m hlm ih =>
    rw [stepProdOneSub_succ_right (fun _ ↦ c) (Nat.le_succ_of_le hlm), ih,
      show m + 1 + 1 - l = (m + 1 - l) + 1 by omega, pow_succ]

/-- Constant-step closed form $\Theta_{1, k - 1} = (1 - c)^{k - 1}$ for $1 \le k$. -/
theorem stepProdOneSub_const_one_pred (c : ℝ) {k : ℕ} (hk : 1 ≤ k) :
    stepProdOneSub (fun _ ↦ c) 1 (k - 1) = (1 - c) ^ (k - 1) := by
  rcases k with _ | _ | n
  · exact absurd hk (by omega)
  · simp
  · simp

/-- The inverse-smoothness growth product $\Gamma_{l, k} = \prod_{i = l}^k (1 + \tau_i)$ over
$[l, k]$. -/
noncomputable def stepProdOneAdd (τ : ℕ → ℝ) (l k : ℕ) : ℝ := ∏ i ∈ Finset.Icc l k, (1 + τ i)

theorem stepProdOneAdd_def (τ : ℕ → ℝ) (l k : ℕ) :
    stepProdOneAdd τ l k = ∏ i ∈ Finset.Icc l k, (1 + τ i) := by
  rw [stepProdOneAdd]

@[simp, grind =] theorem stepProdOneAdd_of_lt (τ : ℕ → ℝ) {l k : ℕ} (h : k < l) :
    stepProdOneAdd τ l k = 1 := by
  rw [stepProdOneAdd_def, Finset.Icc_eq_empty_of_lt h, Finset.prod_empty]

@[simp, grind =] theorem stepProdOneAdd_self (τ : ℕ → ℝ) (l : ℕ) :
    stepProdOneAdd τ l l = 1 + τ l := by
  rw [stepProdOneAdd_def, Finset.Icc_self, Finset.prod_singleton]

/-- Right-endpoint recursion $\Gamma_{l, k + 1} = \Gamma_{l, k} (1 + \tau_{k + 1})$ for
$l \le k + 1$. -/
theorem stepProdOneAdd_succ_right (τ : ℕ → ℝ) {l k : ℕ} (hlk : l ≤ k + 1) :
    stepProdOneAdd τ l (k + 1) = stepProdOneAdd τ l k * (1 + τ (k + 1)) := by
  rw [stepProdOneAdd_def, stepProdOneAdd_def, ← Finset.insert_Icc_right_eq_Icc_add_one hlk,
    Finset.prod_insert (by simp), mul_comm]

/-- Positivity of $\Gamma_{l, k} = \prod_{i = l}^k (1 + \tau_i)$ when $-1 < \tau_i$ for all $i$. -/
theorem stepProdOneAdd_pos {τ : ℕ → ℝ} (hτ : ∀ i, -1 < τ i) (l k : ℕ) :
    0 < stepProdOneAdd τ l k :=
  Finset.prod_pos fun i _ ↦ by linarith [hτ i]

/-- Constant-step closed form $\prod_{i = l}^k (1 + c) = (1 + c)^{k + 1 - l}$ for $l \le k$. -/
@[simp] theorem stepProdOneAdd_const (c : ℝ) {l k : ℕ} (hlk : l ≤ k) :
    stepProdOneAdd (fun _ ↦ c) l k = (1 + c) ^ (k + 1 - l) := by
  induction k, hlk using Nat.le_induction with
  | base => rw [stepProdOneAdd_self, Nat.add_sub_cancel_left, pow_one]
  | succ m hlm ih =>
    rw [stepProdOneAdd_succ_right (fun _ ↦ c) (Nat.le_succ_of_le hlm), ih,
      show m + 1 + 1 - l = (m + 1 - l) + 1 by omega, pow_succ]

/-- The smoothing parameter sequence $(\beta_k)_{k \in \mathbb{N}}$ updated recursively by
$\beta_0$ at $k = 0$ and $\beta_{k + 1} = \beta_k / (1 + \tau_{k + 1})$. -/
noncomputable def asgardBeta (τ : ℕ → ℝ) (β₀ : ℝ) : ℕ → ℝ
  | 0 => β₀
  | k + 1 => asgardBeta τ β₀ k / (1 + τ (k + 1))

theorem asgardBeta_def (τ : ℕ → ℝ) (β₀ : ℝ) (k : ℕ) :
    asgardBeta τ β₀ k =
      match k with | 0 => β₀ | k + 1 => asgardBeta τ β₀ k / (1 + τ (k + 1)) := by
  cases k <;> rfl

@[simp, grind =] theorem asgardBeta_zero (τ : ℕ → ℝ) (β₀ : ℝ) :
    asgardBeta τ β₀ 0 = β₀ := by
  rw [asgardBeta_def]

@[simp, grind =] theorem asgardBeta_succ (τ : ℕ → ℝ) (β₀ : ℝ) (k : ℕ) :
    asgardBeta τ β₀ (k + 1) = asgardBeta τ β₀ k / (1 + τ (k + 1)) := by
  rw [asgardBeta_def]

/-- Positivity of $\beta_k$ when $\beta_0 > 0$ and $\tau_{k + 1} > -1$ for all
$k \in \mathbb{N}$. -/
theorem asgardBeta_pos {τ : ℕ → ℝ} {β₀ : ℝ} (hβ₀ : 0 < β₀) (hτ : ∀ k, -1 < τ (k + 1)) :
    ∀ k : ℕ, 0 < asgardBeta τ β₀ k
  | 0 => hβ₀
  | k + 1 => div_pos (asgardBeta_pos hβ₀ hτ k) (by linarith [hτ k])

/-- Nonnegativity of $\beta_k$ when $\beta_0 \ge 0$ and $\tau_{k + 1} > -1$ for all
$k \in \mathbb{N}$. -/
theorem asgardBeta_nonneg {τ : ℕ → ℝ} {β₀ : ℝ} (hβ₀ : 0 ≤ β₀) (hτ : ∀ k, -1 < τ (k + 1)) :
    ∀ k : ℕ, 0 ≤ asgardBeta τ β₀ k
  | 0 => hβ₀
  | k + 1 => div_nonneg (asgardBeta_nonneg hβ₀ hτ k) (by linarith [hτ k])

/-- Exact product representation $\beta_k = \beta_0 / \Gamma_{1, k}$ for all $k \in \mathbb{N}$. -/
theorem asgardBeta_eq_div_stepProdOneAdd (τ : ℕ → ℝ) (β₀ : ℝ) :
    ∀ k : ℕ, asgardBeta τ β₀ k = β₀ / stepProdOneAdd τ 1 k
  | 0 => by simp
  | k + 1 => by
    rw [asgardBeta_succ, asgardBeta_eq_div_stepProdOneAdd τ β₀ k, div_div,
      stepProdOneAdd_succ_right τ (by omega : 1 ≤ k + 1)]

/-- Constant-step closed form $\beta_k = \beta_0 / (1 + c)^k$ for all $k \in \mathbb{N}$. -/
@[simp] theorem asgardBeta_const (c β₀ : ℝ) :
    ∀ k : ℕ, asgardBeta (fun _ ↦ c) β₀ k = β₀ / (1 + c) ^ k
  | 0 => by simp
  | k + 1 => by rw [asgardBeta_succ, asgardBeta_const c β₀ k, div_div, pow_succ]

end StepProducts

/-! ### Quadratic step-size sequence -/

section QuadSequence

/-- The quadratic step-size sequence $(\tau_k)_{k \in \mathbb{N}}$ defined recursively by
$\tau_0$ at $k = 0$ and $\tau_{k + 1} = \frac{\tau_k}{2} (\sqrt{\tau_k^2 + 4} - \tau_k)$. -/
noncomputable def asgardQuadTau (τ₀ : ℝ) : ℕ → ℝ
  | 0 => τ₀
  | k + 1 =>
    asgardQuadTau τ₀ k / 2 * (Real.sqrt (asgardQuadTau τ₀ k ^ 2 + 4) - asgardQuadTau τ₀ k)

theorem asgardQuadTau_def (τ₀ : ℝ) (k : ℕ) :
    asgardQuadTau τ₀ k =
      match k with
      | 0 => τ₀
      | k + 1 =>
        asgardQuadTau τ₀ k / 2 *
          (Real.sqrt (asgardQuadTau τ₀ k ^ 2 + 4) - asgardQuadTau τ₀ k) := by
  cases k <;> rfl

@[simp, grind =] theorem asgardQuadTau_zero (τ₀ : ℝ) : asgardQuadTau τ₀ 0 = τ₀ := by
  rw [asgardQuadTau_def]

@[simp, grind =] theorem asgardQuadTau_succ (τ₀ : ℝ) (k : ℕ) :
    asgardQuadTau τ₀ (k + 1) =
      asgardQuadTau τ₀ k / 2 *
        (Real.sqrt (asgardQuadTau τ₀ k ^ 2 + 4) - asgardQuadTau τ₀ k) := by
  rw [asgardQuadTau_def]

/-- Exact quadratic recurrence $\tau_{k + 1}^2 = (1 - \tau_{k + 1}) \tau_k^2$. -/
theorem asgardQuadTau_succ_sq (τ₀ : ℝ) (k : ℕ) :
    (asgardQuadTau τ₀ (k + 1)) ^ 2 =
      (1 - asgardQuadTau τ₀ (k + 1)) * (asgardQuadTau τ₀ k) ^ 2 := by
  set t := asgardQuadTau τ₀ k
  set s := Real.sqrt (t ^ 2 + 4)
  have hs : s ^ 2 = t ^ 2 + 4 := Real.sq_sqrt (by positivity)
  rw [asgardQuadTau_succ]
  change (t / 2 * (s - t)) ^ 2 = (1 - t / 2 * (s - t)) * t ^ 2
  linear_combination (t ^ 2 / 4) * hs

/-- Shifted quadratic recurrence $\tau_k^2 = (1 - \tau_k) \tau_{k - 1}^2$ for $1 \le k$. -/
theorem asgardQuadTau_sq_eq (τ₀ : ℝ) {k : ℕ} (hk : 1 ≤ k) :
    (asgardQuadTau τ₀ k) ^ 2 = (1 - asgardQuadTau τ₀ k) * (asgardQuadTau τ₀ (k - 1)) ^ 2 := by
  rcases k with _ | m
  · exact absurd hk (by omega)
  · simpa using asgardQuadTau_succ_sq τ₀ m

private lemma asgardQuadTau_mul_sqrt_add (τ₀ : ℝ) (k : ℕ) :
    asgardQuadTau τ₀ (k + 1) *
        (Real.sqrt (asgardQuadTau τ₀ k ^ 2 + 4) + asgardQuadTau τ₀ k) =
      2 * asgardQuadTau τ₀ k := by
  set t := asgardQuadTau τ₀ k
  set s := Real.sqrt (t ^ 2 + 4)
  have hs : s ^ 2 = t ^ 2 + 4 := Real.sq_sqrt (by positivity)
  rw [asgardQuadTau_succ]
  change t / 2 * (s - t) * (s + t) = 2 * t
  linear_combination (t / 2) * hs

private lemma asgardQuadTau_pos_of_pos {τ₀ : ℝ} (h₀ : 0 < τ₀) :
    ∀ k : ℕ, 0 < asgardQuadTau τ₀ k
  | 0 => h₀
  | k + 1 => by
    have ht : 0 < asgardQuadTau τ₀ k := asgardQuadTau_pos_of_pos h₀ k
    have hsum : 0 < Real.sqrt (asgardQuadTau τ₀ k ^ 2 + 4) + asgardQuadTau τ₀ k := by positivity
    have hmul := asgardQuadTau_mul_sqrt_add τ₀ k
    exact pos_of_mul_pos_left (by linarith) hsum.le

/-- Every iterate $\tau_k$ of the quadratic step-size sequence is strictly positive when
$\tau_0 \in (0, 1]$. -/
theorem asgardQuadTau_pos {τ₀ : ℝ} (hτ₀ : τ₀ ∈ Set.Ioc 0 1) (k : ℕ) :
    0 < asgardQuadTau τ₀ k :=
  asgardQuadTau_pos_of_pos hτ₀.1 k

private lemma asgardQuadTau_succ_lt_self {τ₀ : ℝ} (hτ₀ : τ₀ ∈ Set.Ioc 0 1) (k : ℕ) :
    asgardQuadTau τ₀ (k + 1) < asgardQuadTau τ₀ k := by
  have ht : 0 < asgardQuadTau τ₀ k := asgardQuadTau_pos hτ₀ k
  have ht' : 0 < asgardQuadTau τ₀ (k + 1) := asgardQuadTau_pos hτ₀ (k + 1)
  have hsq : (asgardQuadTau τ₀ (k + 1)) ^ 2 < (asgardQuadTau τ₀ k) ^ 2 := by
    rw [asgardQuadTau_succ_sq]
    nlinarith [mul_pos ht' (pow_pos ht 2)]
  nlinarith

/-- The quadratic step-size sequence $(\tau_k)_{k \in \mathbb{N}}$ is strictly decreasing when
$\tau_0 \in (0, 1]$. -/
theorem asgardQuadTau_strictAnti {τ₀ : ℝ} (hτ₀ : τ₀ ∈ Set.Ioc 0 1) :
    StrictAnti (asgardQuadTau τ₀) :=
  strictAnti_nat_of_succ_lt (asgardQuadTau_succ_lt_self hτ₀)

/-- Every iterate $\tau_k$ satisfies $\tau_k \le 1$ when $\tau_0 \in (0, 1]$. -/
theorem asgardQuadTau_le_one {τ₀ : ℝ} (hτ₀ : τ₀ ∈ Set.Ioc 0 1) (k : ℕ) :
    asgardQuadTau τ₀ k ≤ 1 := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · exact hτ₀.2
  · exact ((asgardQuadTau_strictAnti hτ₀ hk).trans_le hτ₀.2).le

/-- Every iterate $\tau_k$ lies in $(0, 1]$ when $\tau_0 \in (0, 1]$. -/
theorem asgardQuadTau_mem_Ioc {τ₀ : ℝ} (hτ₀ : τ₀ ∈ Set.Ioc 0 1) (k : ℕ) :
    asgardQuadTau τ₀ k ∈ Set.Ioc 0 1 :=
  ⟨asgardQuadTau_pos hτ₀ k, asgardQuadTau_le_one hτ₀ k⟩

/-- Every positive-index iterate $\tau_{k + 1}$ satisfies $\tau_{k + 1} < 1$ when
$\tau_0 \in (0, 1]$. -/
theorem asgardQuadTau_lt_one {τ₀ : ℝ} (hτ₀ : τ₀ ∈ Set.Ioc 0 1) (k : ℕ) :
    asgardQuadTau τ₀ (k + 1) < 1 :=
  (asgardQuadTau_strictAnti hτ₀ (Nat.succ_pos k)).trans_le hτ₀.2

/-- Every positive-index iterate $\tau_{k + 1}$ lies in $(0, 1)$ when $\tau_0 \in (0, 1]$. -/
theorem asgardQuadTau_mem_Ioo {τ₀ : ℝ} (hτ₀ : τ₀ ∈ Set.Ioc 0 1) (k : ℕ) :
    asgardQuadTau τ₀ (k + 1) ∈ Set.Ioo 0 1 :=
  ⟨asgardQuadTau_pos hτ₀ (k + 1), asgardQuadTau_lt_one hτ₀ k⟩

private lemma one_div_asgardQuadTau_succ_lt {τ₀ : ℝ} (hτ₀ : τ₀ ∈ Set.Ioc 0 1) (k : ℕ) :
    1 / asgardQuadTau τ₀ (k + 1) < 1 / asgardQuadTau τ₀ k + 1 := by
  set t := asgardQuadTau τ₀ k
  set t' := asgardQuadTau τ₀ (k + 1)
  have ht : 0 < t := asgardQuadTau_pos hτ₀ k
  have ht' : 0 < t' := asgardQuadTau_pos hτ₀ (k + 1)
  have hsqrt : Real.sqrt (t ^ 2 + 4) < t + 2 := by
    rw [Real.sqrt_lt' (by positivity)]; nlinarith
  have hmul : 2 * t < t' * (2 * t + 2) := by
    calc 2 * t = t' * (Real.sqrt (t ^ 2 + 4) + t) := (asgardQuadTau_mul_sqrt_add τ₀ k).symm
      _ < t' * ((t + 2) + t) := by nlinarith
      _ = t' * (2 * t + 2) := by ring
  rw [div_add_one ht.ne', div_lt_div_iff₀ ht' ht]
  linarith

private lemma two_div_asgardQuadTau_lt_succ {τ₀ : ℝ} (hτ₀ : τ₀ ∈ Set.Ioc 0 1) (k : ℕ) :
    2 / asgardQuadTau τ₀ k + 1 < 2 / asgardQuadTau τ₀ (k + 1) := by
  set t := asgardQuadTau τ₀ k
  set t' := asgardQuadTau τ₀ (k + 1)
  have ht : 0 < t := asgardQuadTau_pos hτ₀ k
  have ht' : 0 < t' := asgardQuadTau_pos hτ₀ (k + 1)
  have hsqrt : 2 < Real.sqrt (t ^ 2 + 4) := by
    rw [Real.lt_sqrt (by norm_num)]; nlinarith
  have hmul : t' * (2 + t) < 2 * t := by
    calc t' * (2 + t) < t' * (Real.sqrt (t ^ 2 + 4) + t) := by nlinarith
      _ = 2 * t := asgardQuadTau_mul_sqrt_add τ₀ k
  rw [div_add_one ht.ne', div_lt_div_iff₀ ht ht']
  linarith

/-- Lower rate bound $\frac{1}{k + 1 / \tau_0} \le \tau_k$ for all $k \in \mathbb{N}$ when
$\tau_0 \in (0, 1]$. -/
theorem inv_add_inv_le_asgardQuadTau {τ₀ : ℝ} (hτ₀ : τ₀ ∈ Set.Ioc 0 1) (k : ℕ) :
    1 / ((k : ℝ) + 1 / τ₀) ≤ asgardQuadTau τ₀ k := by
  have hrec : ∀ n : ℕ, 1 / asgardQuadTau τ₀ n ≤ (n : ℝ) + 1 / τ₀ := by
    intro n
    induction n with
    | zero => simp
    | succ m ih => push_cast; linarith [one_div_asgardQuadTau_succ_lt hτ₀ m]
  have ht : 0 < asgardQuadTau τ₀ k := asgardQuadTau_pos hτ₀ k
  have hτ₀_pos : 0 < τ₀ := hτ₀.1
  rw [one_div_le (by positivity) ht]
  exact hrec k

/-- Strict upper rate bound $\tau_k < \frac{2}{k + 2 / \tau_0}$ for all $1 \le k$ when
$\tau_0 \in (0, 1]$. -/
theorem asgardQuadTau_lt_two_div {τ₀ : ℝ} (hτ₀ : τ₀ ∈ Set.Ioc 0 1) {k : ℕ} (hk : 1 ≤ k) :
    asgardQuadTau τ₀ k < 2 / ((k : ℝ) + 2 / τ₀) := by
  have hrec : ∀ m : ℕ, ((m + 1 : ℕ) : ℝ) + 2 / τ₀ < 2 / asgardQuadTau τ₀ (m + 1) := by
    intro m
    induction m with
    | zero => simpa [add_comm] using two_div_asgardQuadTau_lt_succ hτ₀ 0
    | succ n ih =>
      have hstep := two_div_asgardQuadTau_lt_succ hτ₀ (n + 1)
      push_cast at ih ⊢; linarith
  rcases k with _ | m
  · exact absurd hk (by omega)
  · have ht : 0 < asgardQuadTau τ₀ (m + 1) := asgardQuadTau_pos hτ₀ (m + 1)
    have hτ₀_pos : 0 < τ₀ := hτ₀.1
    rw [lt_div_iff₀ (by positivity), ← lt_div_iff₀' ht]
    exact hrec m

/-- Non-strict upper rate bound $\tau_k \le \frac{2}{k + 2 / \tau_0}$ for all $k \in \mathbb{N}$
when $\tau_0 \in (0, 1]$. -/
theorem asgardQuadTau_le_two_div {τ₀ : ℝ} (hτ₀ : τ₀ ∈ Set.Ioc 0 1) (k : ℕ) :
    asgardQuadTau τ₀ k ≤ 2 / ((k : ℝ) + 2 / τ₀) := by
  rcases k with _ | m
  · simp
  · exact (asgardQuadTau_lt_two_div hτ₀ (Nat.succ_pos m)).le

/-- Upper one-step bound $1 - \tau_{k + 1} \le \frac{1}{1 + \tau_k}$ for all $k \in \mathbb{N}$
when $\tau_0 \in (0, 1]$. -/
theorem one_sub_asgardQuadTau_le_inv_one_add {τ₀ : ℝ} (hτ₀ : τ₀ ∈ Set.Ioc 0 1) (k : ℕ) :
    1 - asgardQuadTau τ₀ (k + 1) ≤ 1 / (1 + asgardQuadTau τ₀ k) := by
  set t₀ := asgardQuadTau τ₀ k
  set t₁ := asgardQuadTau τ₀ (k + 1)
  have ht₀ : 0 < t₀ := asgardQuadTau_pos hτ₀ k
  have ht₁ : 0 < t₁ := asgardQuadTau_pos hτ₀ (k + 1)
  have hlt : t₁ < t₀ := asgardQuadTau_succ_lt_self hτ₀ k
  have hsq : t₁ ^ 2 = (1 - t₁) * t₀ ^ 2 := asgardQuadTau_succ_sq τ₀ k
  have hmul : (1 - t₁) * t₀ ≤ t₁ := by nlinarith
  rw [le_div_iff₀ (by positivity)]
  linarith

/-- Shifted upper one-step bound $1 - \tau_k \le \frac{1}{1 + \tau_{k - 1}}$ for $1 \le k$ when
$\tau_0 \in (0, 1]$. -/
theorem one_sub_asgardQuadTau_le_inv_one_add_of_one_le {τ₀ : ℝ} (hτ₀ : τ₀ ∈ Set.Ioc 0 1)
    {k : ℕ} (hk : 1 ≤ k) :
    1 - asgardQuadTau τ₀ k ≤ 1 / (1 + asgardQuadTau τ₀ (k - 1)) := by
  rcases k with _ | m
  · exact absurd hk (by omega)
  · simpa using one_sub_asgardQuadTau_le_inv_one_add hτ₀ m

/-- Lower two-step bound $\frac{1}{1 + \tau_k} \le 1 - \tau_{k + 2}$ for all $k \in \mathbb{N}$
when $\tau_0 \in (0, 1]$. -/
theorem inv_one_add_le_one_sub_asgardQuadTau {τ₀ : ℝ} (hτ₀ : τ₀ ∈ Set.Ioc 0 1) (k : ℕ) :
    1 / (1 + asgardQuadTau τ₀ k) ≤ 1 - asgardQuadTau τ₀ (k + 2) := by
  set t₀ := asgardQuadTau τ₀ k
  set t₁ := asgardQuadTau τ₀ (k + 1)
  set t₂ := asgardQuadTau τ₀ (k + 2)
  have ht₀ : 0 < t₀ := asgardQuadTau_pos hτ₀ k
  have ht₁ : 0 < t₁ := asgardQuadTau_pos hτ₀ (k + 1)
  have ht₂ : 0 < t₂ := asgardQuadTau_pos hτ₀ (k + 2)
  have ht₁_lt_one : t₁ < 1 := asgardQuadTau_lt_one hτ₀ k
  have hlt₀₁ : t₁ < t₀ := asgardQuadTau_succ_lt_self hτ₀ k
  have hsq₁ : t₁ ^ 2 = (1 - t₁) * t₀ ^ 2 := asgardQuadTau_succ_sq τ₀ k
  have hsq₂ : t₂ ^ 2 = (1 - t₂) * t₁ ^ 2 := asgardQuadTau_succ_sq τ₀ (k + 1)
  have hprod₁ : (1 - t₁) * (1 + t₀) ≤ 1 :=
    (le_div_iff₀ (by positivity)).mp (one_sub_asgardQuadTau_le_inv_one_add hτ₀ k)
  have hdiff : 0 ≤ (2 * t₀ - t₁ ^ 2) ^ 2 - (t₁ * Real.sqrt (t₁ ^ 2 + 4)) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by positivity)]
    have haux : t₁ ^ 2 * (1 + t₀) ≤ t₀ ^ 2 := by
      calc t₁ ^ 2 * (1 + t₀)
          = (1 - t₁) * (1 + t₀) * t₀ ^ 2 := by linear_combination (1 + t₀) * hsq₁
        _ ≤ 1 * t₀ ^ 2 := by nlinarith
        _ = t₀ ^ 2 := one_mul _
    nlinarith
  have hpos_rhs : 0 ≤ 2 * t₀ - t₁ ^ 2 := by nlinarith
  have hsqrt_le : t₁ * Real.sqrt (t₁ ^ 2 + 4) ≤ 2 * t₀ - t₁ ^ 2 := by
    nlinarith [Real.sqrt_nonneg (t₁ ^ 2 + 4)]
  have ht₁_sq_le : t₁ ^ 2 ≤ t₀ * t₂ := by
    have hmul₂ := asgardQuadTau_mul_sqrt_add τ₀ (k + 1)
    change t₂ * (Real.sqrt (t₁ ^ 2 + 4) + t₁) = 2 * t₁ at hmul₂
    have hstep : 2 * t₁ ^ 2 ≤ 2 * (t₀ * t₂) := by
      calc 2 * t₁ ^ 2 = t₂ * (t₁ * Real.sqrt (t₁ ^ 2 + 4) + t₁ ^ 2) := by
            linear_combination -t₁ * hmul₂
        _ ≤ t₂ * (2 * t₀) := by nlinarith
        _ = 2 * (t₀ * t₂) := by ring
    linarith
  have ht₂_lt_one : t₂ < 1 := asgardQuadTau_lt_one hτ₀ (k + 1)
  have ht₂_le : t₂ ≤ t₀ * (1 - t₂) := by nlinarith
  rw [div_le_iff₀ (by positivity)]
  linarith

/-- Shifted lower two-step bound $\frac{1}{1 + \tau_{k - 2}} \le 1 - \tau_k$ for $2 \le k$ when
$\tau_0 \in (0, 1]$. -/
theorem inv_one_add_le_one_sub_asgardQuadTau_of_two_le {τ₀ : ℝ} (hτ₀ : τ₀ ∈ Set.Ioc 0 1)
    {k : ℕ} (hk : 2 ≤ k) :
    1 / (1 + asgardQuadTau τ₀ (k - 2)) ≤ 1 - asgardQuadTau τ₀ k := by
  rcases k with _ | _ | m
  · exact absurd hk (by omega)
  · exact absurd hk (by omega)
  · simpa using inv_one_add_le_one_sub_asgardQuadTau hτ₀ m

/-- Exact telescoping identity $\Theta_{l, k} = \frac{\tau_k^2}{\tau_{l - 1}^2}$ for the quadratic
step-size sequence when $\tau_0 \in (0, 1]$ and $1 \le l \le k$. -/
theorem stepProdOneSub_asgardQuadTau_eq {τ₀ : ℝ} (hτ₀ : τ₀ ∈ Set.Ioc 0 1)
    {l k : ℕ} (hl : 1 ≤ l) (hlk : l ≤ k) :
    stepProdOneSub (asgardQuadTau τ₀) l k =
      (asgardQuadTau τ₀ k) ^ 2 / (asgardQuadTau τ₀ (l - 1)) ^ 2 := by
  induction k, hlk using Nat.le_induction with
  | base =>
    have hpos : 0 < asgardQuadTau τ₀ (l - 1) := asgardQuadTau_pos hτ₀ (l - 1)
    rw [stepProdOneSub_self, asgardQuadTau_sq_eq τ₀ hl,
      mul_div_cancel_right₀ _ (pow_ne_zero 2 hpos.ne')]
  | succ m hlm ih =>
    have hm : 0 < asgardQuadTau τ₀ m := asgardQuadTau_pos hτ₀ m
    have hl' : 0 < asgardQuadTau τ₀ (l - 1) := asgardQuadTau_pos hτ₀ (l - 1)
    rw [stepProdOneSub_succ_right (asgardQuadTau τ₀) (Nat.le_succ_of_le hlm), ih,
      asgardQuadTau_succ_sq τ₀ m]
    field_simp [hm.ne', hl'.ne']

/-- Exact product formula $\Theta_{0, k} = \frac{(1 - \tau_0) \tau_k^2}{\tau_0^2}$ for all
$k \in \mathbb{N}$ when $\tau_0 \in (0, 1]$. -/
theorem stepProdOneSub_asgardQuadTau_zero {τ₀ : ℝ} (hτ₀ : τ₀ ∈ Set.Ioc 0 1) (k : ℕ) :
    stepProdOneSub (asgardQuadTau τ₀) 0 k =
      (1 - τ₀) * (asgardQuadTau τ₀ k) ^ 2 / τ₀ ^ 2 := by
  have h0 : τ₀ ≠ 0 := hτ₀.1.ne'
  rcases k with _ | m
  · simp [mul_div_cancel_right₀ _ (pow_ne_zero 2 h0)]
  · rw [stepProdOneSub_succ_left (asgardQuadTau τ₀) (Nat.zero_le (m + 1)), asgardQuadTau_zero,
      stepProdOneSub_asgardQuadTau_eq hτ₀ le_rfl (by omega : 1 ≤ m + 1)]
    simp [mul_div_assoc]

/-- Explicit upper bound $\Theta_{0, k} \le \frac{4 (1 - \tau_0)}{(\tau_0 k + 2)^2}$ for all
$k \in \mathbb{N}$ when $\tau_0 \in (0, 1]$. -/
theorem stepProdOneSub_asgardQuadTau_zero_le {τ₀ : ℝ} (hτ₀ : τ₀ ∈ Set.Ioc 0 1) (k : ℕ) :
    stepProdOneSub (asgardQuadTau τ₀) 0 k ≤ 4 * (1 - τ₀) / (τ₀ * (k : ℝ) + 2) ^ 2 := by
  have h0 : 0 < τ₀ := hτ₀.1
  have h1 : 0 ≤ 1 - τ₀ := sub_nonneg.mpr hτ₀.2
  have htk_pos : 0 < asgardQuadTau τ₀ k := asgardQuadTau_pos hτ₀ k
  have htk_le : asgardQuadTau τ₀ k ≤ 2 * τ₀ / (τ₀ * (k : ℝ) + 2) := by
    calc asgardQuadTau τ₀ k ≤ 2 / ((k : ℝ) + 2 / τ₀) := asgardQuadTau_le_two_div hτ₀ k
      _ = 2 * τ₀ / (τ₀ * (k : ℝ) + 2) := by field_simp [h0.ne']
  have hsq_le : (asgardQuadTau τ₀ k) ^ 2 ≤ (2 * τ₀ / (τ₀ * (k : ℝ) + 2)) ^ 2 :=
    pow_le_pow_left₀ htk_pos.le htk_le 2
  rw [stepProdOneSub_asgardQuadTau_zero hτ₀ k]
  calc (1 - τ₀) * (asgardQuadTau τ₀ k) ^ 2 / τ₀ ^ 2
      ≤ (1 - τ₀) * (2 * τ₀ / (τ₀ * (k : ℝ) + 2)) ^ 2 / τ₀ ^ 2 := by gcongr
    _ = 4 * (1 - τ₀) / (τ₀ * (k : ℝ) + 2) ^ 2 := by
        have hden : 0 < τ₀ * (k : ℝ) + 2 := by positivity
        field_simp [h0.ne', hden.ne']; ring

/-- Lower telescoping bound $\frac{\tau_{l + 1}^2}{\tau_{k + 2}^2} \le \Gamma_{l, k}$ for
$l \le k$ when $\tau_0 \in (0, 1]$. -/
theorem div_sq_le_stepProdOneAdd_asgardQuadTau {τ₀ : ℝ} (hτ₀ : τ₀ ∈ Set.Ioc 0 1)
    {l k : ℕ} (hlk : l ≤ k) :
    (asgardQuadTau τ₀ (l + 1)) ^ 2 / (asgardQuadTau τ₀ (k + 2)) ^ 2 ≤
      stepProdOneAdd (asgardQuadTau τ₀) l k := by
  have hstep : ∀ i : ℕ,
      (asgardQuadTau τ₀ (i + 1)) ^ 2 / (asgardQuadTau τ₀ (i + 2)) ^ 2 ≤
        1 + asgardQuadTau τ₀ i := by
    intro i
    have hi₀ : 0 < asgardQuadTau τ₀ i := asgardQuadTau_pos hτ₀ i
    have hi₁ : 0 < asgardQuadTau τ₀ (i + 1) := asgardQuadTau_pos hτ₀ (i + 1)
    have hi₂ : 0 < asgardQuadTau τ₀ (i + 2) := asgardQuadTau_pos hτ₀ (i + 2)
    have hinv := (div_le_iff₀ (by positivity)).mp (inv_one_add_le_one_sub_asgardQuadTau hτ₀ i)
    have hsq := asgardQuadTau_succ_sq τ₀ (i + 1)
    rw [div_le_iff₀ (by positivity)]
    calc (asgardQuadTau τ₀ (i + 1)) ^ 2
        ≤ (1 - asgardQuadTau τ₀ (i + 2)) * (1 + asgardQuadTau τ₀ i) *
            (asgardQuadTau τ₀ (i + 1)) ^ 2 := by nlinarith
      _ = (1 + asgardQuadTau τ₀ i) * (asgardQuadTau τ₀ (i + 2)) ^ 2 := by
            linear_combination -(1 + asgardQuadTau τ₀ i) * hsq
  induction k, hlk using Nat.le_induction with
  | base => simpa using hstep l
  | succ m hlm ih =>
    have hm₂ : 0 < asgardQuadTau τ₀ (m + 2) := asgardQuadTau_pos hτ₀ (m + 2)
    have hm₃ : 0 < asgardQuadTau τ₀ (m + 3) := asgardQuadTau_pos hτ₀ (m + 3)
    rw [stepProdOneAdd_succ_right (asgardQuadTau τ₀) (Nat.le_succ_of_le hlm)]
    calc (asgardQuadTau τ₀ (l + 1)) ^ 2 / (asgardQuadTau τ₀ (m + 3)) ^ 2
        = ((asgardQuadTau τ₀ (l + 1)) ^ 2 / (asgardQuadTau τ₀ (m + 2)) ^ 2) *
            ((asgardQuadTau τ₀ (m + 2)) ^ 2 / (asgardQuadTau τ₀ (m + 3)) ^ 2) := by
          field_simp [hm₂.ne', hm₃.ne']
      _ ≤ stepProdOneAdd (asgardQuadTau τ₀) l m * (1 + asgardQuadTau τ₀ (m + 1)) :=
          mul_le_mul ih (hstep (m + 1)) (by positivity)
            (stepProdOneAdd_pos (fun j ↦ by linarith [asgardQuadTau_pos hτ₀ j]) l m).le

/-- Upper telescoping bound $\Gamma_{l, k} \le \frac{\tau_l^2}{\tau_{k + 1}^2}$ for $l \le k$
when $\tau_0 \in (0, 1]$. -/
theorem stepProdOneAdd_asgardQuadTau_le_div_sq {τ₀ : ℝ} (hτ₀ : τ₀ ∈ Set.Ioc 0 1)
    {l k : ℕ} (hlk : l ≤ k) :
    stepProdOneAdd (asgardQuadTau τ₀) l k ≤
      (asgardQuadTau τ₀ l) ^ 2 / (asgardQuadTau τ₀ (k + 1)) ^ 2 := by
  have hstep : ∀ i : ℕ,
      1 + asgardQuadTau τ₀ i ≤
        (asgardQuadTau τ₀ i) ^ 2 / (asgardQuadTau τ₀ (i + 1)) ^ 2 := by
    intro i
    have hi₀ : 0 < asgardQuadTau τ₀ i := asgardQuadTau_pos hτ₀ i
    have hi₁ : 0 < asgardQuadTau τ₀ (i + 1) := asgardQuadTau_pos hτ₀ (i + 1)
    have hinv := (le_div_iff₀ (by positivity)).mp (one_sub_asgardQuadTau_le_inv_one_add hτ₀ i)
    have hsq := asgardQuadTau_succ_sq τ₀ i
    rw [le_div_iff₀ (by positivity)]
    calc (1 + asgardQuadTau τ₀ i) * (asgardQuadTau τ₀ (i + 1)) ^ 2
        = (1 - asgardQuadTau τ₀ (i + 1)) * (1 + asgardQuadTau τ₀ i) *
            (asgardQuadTau τ₀ i) ^ 2 := by linear_combination (1 + asgardQuadTau τ₀ i) * hsq
      _ ≤ 1 * (asgardQuadTau τ₀ i) ^ 2 := by nlinarith
      _ = (asgardQuadTau τ₀ i) ^ 2 := one_mul _
  induction k, hlk using Nat.le_induction with
  | base => simpa using hstep l
  | succ m hlm ih =>
    have hm₁ : 0 < asgardQuadTau τ₀ (m + 1) := asgardQuadTau_pos hτ₀ (m + 1)
    have hm₂ : 0 < asgardQuadTau τ₀ (m + 2) := asgardQuadTau_pos hτ₀ (m + 2)
    rw [stepProdOneAdd_succ_right (asgardQuadTau τ₀) (Nat.le_succ_of_le hlm)]
    calc stepProdOneAdd (asgardQuadTau τ₀) l m * (1 + asgardQuadTau τ₀ (m + 1))
        ≤ ((asgardQuadTau τ₀ l) ^ 2 / (asgardQuadTau τ₀ (m + 1)) ^ 2) *
            ((asgardQuadTau τ₀ (m + 1)) ^ 2 / (asgardQuadTau τ₀ (m + 2)) ^ 2) :=
          mul_le_mul ih (hstep (m + 1))
            (by linarith [asgardQuadTau_pos hτ₀ (m + 1)]) (by positivity)
      _ = (asgardQuadTau τ₀ l) ^ 2 / (asgardQuadTau τ₀ (m + 2)) ^ 2 := by
          field_simp [hm₁.ne', hm₂.ne']

/-- Sharp rational lower bound
$\frac{\beta_0 \tau_0^2}{\tau_1^2 (\tau_0 (k + 1) + 1)^2} \le
\frac{\beta_0 \tau_{k + 1}^2}{\tau_1^2}$ for $\beta_0 > 0$, $\tau_0 \in (0, 1]$, and
$k \in \mathbb{N}$. -/
theorem div_sq_add_one_le_mul_asgardQuadTau_sq {β₀ τ₀ : ℝ} (hβ₀ : 0 < β₀)
    (hτ₀ : τ₀ ∈ Set.Ioc 0 1) (k : ℕ) :
    β₀ * τ₀ ^ 2 / ((asgardQuadTau τ₀ 1) ^ 2 * (τ₀ * ((k : ℝ) + 1) + 1) ^ 2) ≤
      β₀ * (asgardQuadTau τ₀ (k + 1)) ^ 2 / (asgardQuadTau τ₀ 1) ^ 2 := by
  have h0 : 0 < τ₀ := hτ₀.1
  have ht₁ : 0 < asgardQuadTau τ₀ 1 := asgardQuadTau_pos hτ₀ 1
  have hden : 0 < τ₀ * ((k : ℝ) + 1) + 1 := by positivity
  have hlow : τ₀ / (τ₀ * ((k : ℝ) + 1) + 1) ≤ asgardQuadTau τ₀ (k + 1) := by
    calc τ₀ / (τ₀ * ((k : ℝ) + 1) + 1)
        = 1 / (((k + 1 : ℕ) : ℝ) + 1 / τ₀) := by push_cast; field_simp [h0.ne']
      _ ≤ asgardQuadTau τ₀ (k + 1) := inv_add_inv_le_asgardQuadTau hτ₀ (k + 1)
  have hsq : (τ₀ / (τ₀ * ((k : ℝ) + 1) + 1)) ^ 2 ≤ (asgardQuadTau τ₀ (k + 1)) ^ 2 :=
    pow_le_pow_left₀ (by positivity) hlow 2
  calc β₀ * τ₀ ^ 2 / ((asgardQuadTau τ₀ 1) ^ 2 * (τ₀ * ((k : ℝ) + 1) + 1) ^ 2)
      = β₀ * (τ₀ / (τ₀ * ((k : ℝ) + 1) + 1)) ^ 2 / (asgardQuadTau τ₀ 1) ^ 2 := by
        field_simp [ht₁.ne', hden.ne']
    _ ≤ β₀ * (asgardQuadTau τ₀ (k + 1)) ^ 2 / (asgardQuadTau τ₀ 1) ^ 2 :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hsq hβ₀.le) (by positivity)

/-- Lower smoothing bound $\frac{\beta_0 \tau_{k + 1}^2}{\tau_1^2} \le \beta_k$ for $\beta_0 > 0$,
$\tau_0 \in (0, 1]$, and $k \in \mathbb{N}$. -/
theorem mul_asgardQuadTau_sq_le_asgardBeta {β₀ τ₀ : ℝ} (hβ₀ : 0 < β₀)
    (hτ₀ : τ₀ ∈ Set.Ioc 0 1) (k : ℕ) :
    β₀ * (asgardQuadTau τ₀ (k + 1)) ^ 2 / (asgardQuadTau τ₀ 1) ^ 2 ≤
      asgardBeta (asgardQuadTau τ₀) β₀ k := by
  have ht₁ : 0 < asgardQuadTau τ₀ 1 := asgardQuadTau_pos hτ₀ 1
  rcases k with _ | m
  · rw [Nat.zero_add, asgardBeta_zero, mul_div_cancel_right₀ _ (pow_ne_zero 2 ht₁.ne')]
  · have hm₂ : 0 < asgardQuadTau τ₀ (m + 2) := asgardQuadTau_pos hτ₀ (m + 2)
    have hprod_pos : 0 < stepProdOneAdd (asgardQuadTau τ₀) 1 (m + 1) :=
      stepProdOneAdd_pos (fun j ↦ by linarith [asgardQuadTau_pos hτ₀ j]) 1 (m + 1)
    have hprod_le := stepProdOneAdd_asgardQuadTau_le_div_sq hτ₀ (by omega : 1 ≤ m + 1)
    rw [asgardBeta_eq_div_stepProdOneAdd]
    calc β₀ * (asgardQuadTau τ₀ (m + 2)) ^ 2 / (asgardQuadTau τ₀ 1) ^ 2
        = β₀ / ((asgardQuadTau τ₀ 1) ^ 2 / (asgardQuadTau τ₀ (m + 2)) ^ 2) := by
          field_simp [ht₁.ne', hm₂.ne']
      _ ≤ β₀ / stepProdOneAdd (asgardQuadTau τ₀) 1 (m + 1) :=
          div_le_div_of_nonneg_left hβ₀.le hprod_pos hprod_le

/-- Upper smoothing bound $\beta_k \le \frac{\beta_0 \tau_{k + 2}^2}{\tau_2^2}$ for $\beta_0 > 0$,
$\tau_0 \in (0, 1]$, and $k \in \mathbb{N}$. -/
theorem asgardBeta_le_mul_asgardQuadTau_sq {β₀ τ₀ : ℝ} (hβ₀ : 0 < β₀)
    (hτ₀ : τ₀ ∈ Set.Ioc 0 1) (k : ℕ) :
    asgardBeta (asgardQuadTau τ₀) β₀ k ≤
      β₀ * (asgardQuadTau τ₀ (k + 2)) ^ 2 / (asgardQuadTau τ₀ 2) ^ 2 := by
  have ht₂ : 0 < asgardQuadTau τ₀ 2 := asgardQuadTau_pos hτ₀ 2
  rcases k with _ | m
  · rw [Nat.zero_add, asgardBeta_zero, mul_div_cancel_right₀ _ (pow_ne_zero 2 ht₂.ne')]
  · have hm₃ : 0 < asgardQuadTau τ₀ (m + 3) := asgardQuadTau_pos hτ₀ (m + 3)
    have hprod_ge := div_sq_le_stepProdOneAdd_asgardQuadTau hτ₀ (by omega : 1 ≤ m + 1)
    rw [asgardBeta_eq_div_stepProdOneAdd]
    calc β₀ / stepProdOneAdd (asgardQuadTau τ₀) 1 (m + 1)
        ≤ β₀ / ((asgardQuadTau τ₀ 2) ^ 2 / (asgardQuadTau τ₀ (m + 3)) ^ 2) :=
          div_le_div_of_nonneg_left hβ₀.le (by positivity) hprod_ge
      _ = β₀ * (asgardQuadTau τ₀ (m + 3)) ^ 2 / (asgardQuadTau τ₀ 2) ^ 2 := by
          field_simp [ht₂.ne', hm₃.ne']

/-- Explicit rational upper bound
$\frac{\beta_0 \tau_{k + 2}^2}{\tau_2^2} \le
\frac{4 \beta_0 \tau_0^2}{\tau_2^2 (\tau_0 (k + 2) + 2)^2}$ for $\beta_0 > 0$,
$\tau_0 \in (0, 1]$, and $k \in \mathbb{N}$. -/
theorem mul_asgardQuadTau_sq_le_four_mul_div {β₀ τ₀ : ℝ} (hβ₀ : 0 < β₀)
    (hτ₀ : τ₀ ∈ Set.Ioc 0 1) (k : ℕ) :
    β₀ * (asgardQuadTau τ₀ (k + 2)) ^ 2 / (asgardQuadTau τ₀ 2) ^ 2 ≤
      4 * β₀ * τ₀ ^ 2 / ((asgardQuadTau τ₀ 2) ^ 2 * (τ₀ * ((k : ℝ) + 2) + 2) ^ 2) := by
  have h0 : 0 < τ₀ := hτ₀.1
  have ht₂ : 0 < asgardQuadTau τ₀ 2 := asgardQuadTau_pos hτ₀ 2
  have htk : 0 < asgardQuadTau τ₀ (k + 2) := asgardQuadTau_pos hτ₀ (k + 2)
  have hden : 0 < τ₀ * ((k : ℝ) + 2) + 2 := by positivity
  have hupp : asgardQuadTau τ₀ (k + 2) ≤ 2 * τ₀ / (τ₀ * ((k : ℝ) + 2) + 2) := by
    calc asgardQuadTau τ₀ (k + 2)
        ≤ 2 / (((k + 2 : ℕ) : ℝ) + 2 / τ₀) := asgardQuadTau_le_two_div hτ₀ (k + 2)
      _ = 2 * τ₀ / (τ₀ * ((k : ℝ) + 2) + 2) := by push_cast; field_simp [h0.ne']
  have hsq : (asgardQuadTau τ₀ (k + 2)) ^ 2 ≤ (2 * τ₀ / (τ₀ * ((k : ℝ) + 2) + 2)) ^ 2 :=
    pow_le_pow_left₀ htk.le hupp 2
  calc β₀ * (asgardQuadTau τ₀ (k + 2)) ^ 2 / (asgardQuadTau τ₀ 2) ^ 2
      ≤ β₀ * (2 * τ₀ / (τ₀ * ((k : ℝ) + 2) + 2)) ^ 2 / (asgardQuadTau τ₀ 2) ^ 2 :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hsq hβ₀.le) (by positivity)
    _ = 4 * β₀ * τ₀ ^ 2 / ((asgardQuadTau τ₀ 2) ^ 2 * (τ₀ * ((k : ℝ) + 2) + 2) ^ 2) := by
        field_simp [ht₂.ne', hden.ne']; ring

/-- Strict inequality
$\frac{\beta_0 \tau_{k + 1}^2}{\tau_1^2} <
\frac{4 \beta_0 \tau_0^2}{\tau_1^2 (\tau_0 (k + 1) + 2)^2}$ holding for every $\beta_0 > 0$,
$\tau_0 \in (0, 1]$, and $k \in \mathbb{N}$. -/
theorem mul_asgardQuadTau_sq_lt_four_mul_div {β₀ τ₀ : ℝ} (hβ₀ : 0 < β₀)
    (hτ₀ : τ₀ ∈ Set.Ioc 0 1) (k : ℕ) :
    β₀ * (asgardQuadTau τ₀ (k + 1)) ^ 2 / (asgardQuadTau τ₀ 1) ^ 2 <
      4 * β₀ * τ₀ ^ 2 / ((asgardQuadTau τ₀ 1) ^ 2 * (τ₀ * ((k : ℝ) + 1) + 2) ^ 2) := by
  have h0 : 0 < τ₀ := hτ₀.1
  have ht₁ : 0 < asgardQuadTau τ₀ 1 := asgardQuadTau_pos hτ₀ 1
  have htk : 0 < asgardQuadTau τ₀ (k + 1) := asgardQuadTau_pos hτ₀ (k + 1)
  have hden : 0 < τ₀ * ((k : ℝ) + 1) + 2 := by positivity
  have hlt : asgardQuadTau τ₀ (k + 1) < 2 * τ₀ / (τ₀ * ((k : ℝ) + 1) + 2) := by
    calc asgardQuadTau τ₀ (k + 1)
        < 2 / (((k + 1 : ℕ) : ℝ) + 2 / τ₀) := asgardQuadTau_lt_two_div hτ₀ (Nat.succ_pos k)
      _ = 2 * τ₀ / (τ₀ * ((k : ℝ) + 1) + 2) := by push_cast; field_simp [h0.ne']
  have hsq : (asgardQuadTau τ₀ (k + 1)) ^ 2 < (2 * τ₀ / (τ₀ * ((k : ℝ) + 1) + 2)) ^ 2 :=
    pow_lt_pow_left₀ hlt htk.le (by norm_num)
  calc β₀ * (asgardQuadTau τ₀ (k + 1)) ^ 2 / (asgardQuadTau τ₀ 1) ^ 2
      < β₀ * (2 * τ₀ / (τ₀ * ((k : ℝ) + 1) + 2)) ^ 2 / (asgardQuadTau τ₀ 1) ^ 2 :=
        div_lt_div_of_pos_right (mul_lt_mul_of_pos_left hsq hβ₀) (by positivity)
    _ = 4 * β₀ * τ₀ ^ 2 / ((asgardQuadTau τ₀ 1) ^ 2 * (τ₀ * ((k : ℝ) + 1) + 2) ^ 2) := by
        field_simp [ht₁.ne', hden.ne']; ring

/-- Disproof of the reversed inequality
$\frac{4 \beta_0 \tau_0^2}{\tau_1^2 (\tau_0 (k + 1) + 2)^2} \le
\frac{\beta_0 \tau_{k + 1}^2}{\tau_1^2}$ for every $\beta_0 > 0$, $\tau_0 \in (0, 1]$, and
$k \in \mathbb{N}$. -/
theorem asgardQuadTau_erratum_lower_bound_false {β₀ τ₀ : ℝ} (hβ₀ : 0 < β₀)
    (hτ₀ : τ₀ ∈ Set.Ioc 0 1) (k : ℕ) :
    ¬ (4 * β₀ * τ₀ ^ 2 / ((asgardQuadTau τ₀ 1) ^ 2 * (τ₀ * ((k : ℝ) + 1) + 2) ^ 2) ≤
        β₀ * (asgardQuadTau τ₀ (k + 1)) ^ 2 / (asgardQuadTau τ₀ 1) ^ 2) :=
  not_le_of_gt (mul_asgardQuadTau_sq_lt_four_mul_div hβ₀ hτ₀ k)

/-- Exact golden-ratio square $\tau_1^2 = \frac{3 - \sqrt{5}}{2}$ when $\tau_0 = 1$. -/
theorem asgardQuadTau_one_one_sq : (asgardQuadTau 1 1) ^ 2 = (3 - Real.sqrt 5) / 2 := by
  have hs5 : (Real.sqrt 5) ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  rw [asgardQuadTau_succ, asgardQuadTau_zero, show (1 : ℝ) ^ 2 + 4 = 5 by norm_num]
  linear_combination (1 / 4 : ℝ) * hs5

/-- Rational upper bound $\tau_1^2 \le \frac{382}{1000}$ when $\tau_0 = 1$. -/
theorem asgardQuadTau_one_one_sq_le : (asgardQuadTau 1 1) ^ 2 ≤ 382 / 1000 := by
  rw [asgardQuadTau_one_one_sq]
  linarith [Real.le_sqrt_of_sq_le (by norm_num : ((559 / 250 : ℝ)) ^ 2 ≤ 5)]

/-- Explicit numerical bound $\frac{4}{\tau_2^2} \le 20$ when $\tau_0 = 1$. -/
theorem four_div_asgardQuadTau_one_two_sq_le : 4 / (asgardQuadTau 1 2) ^ 2 ≤ 20 := by
  have h1_mem : (1 : ℝ) ∈ Set.Ioc 0 1 := ⟨by norm_num, le_rfl⟩
  set t₁ := asgardQuadTau 1 1
  set t₂ := asgardQuadTau 1 2
  have ht₁_pos : 0 < t₁ := asgardQuadTau_pos h1_mem 1
  have ht₂_pos : 0 < t₂ := asgardQuadTau_pos h1_mem 2
  have hs5_pos : 0 < Real.sqrt 5 := Real.sqrt_pos.mpr (by norm_num)
  have hs5_mul : Real.sqrt 5 * Real.sqrt 5 = 5 := Real.mul_self_sqrt (by norm_num)
  have ht₁_sq : t₁ ^ 2 = (3 - Real.sqrt 5) / 2 := asgardQuadTau_one_one_sq
  have ht₂_rec : t₂ ^ 2 + t₁ ^ 2 * t₂ - t₁ ^ 2 = 0 := by linarith [asgardQuadTau_succ_sq 1 1]
  set r := 1 / Real.sqrt 5
  have hr_pos : 0 < r := by positivity
  have hr_sq : r ^ 2 = 1 / 5 := by dsimp [r]; rw [div_pow, one_pow, sq, hs5_mul]
  have h20_le : (20 : ℝ) ≤ 9 * Real.sqrt 5 := by
    linarith [Real.le_sqrt_of_sq_le (by norm_num : ((20 / 9 : ℝ)) ^ 2 ≤ 5)]
  have hq_r : r ^ 2 + t₁ ^ 2 * r - t₁ ^ 2 ≤ 0 := by
    have hmul : 10 * Real.sqrt 5 * (r ^ 2 + t₁ ^ 2 * r - t₁ ^ 2) = 2 * (20 - 9 * Real.sqrt 5) := by
      rw [hr_sq, ht₁_sq]; dsimp [r]; field_simp [hs5_pos.ne']
      linear_combination 50 * hs5_mul
    have hprod_le : 10 * Real.sqrt 5 * (r ^ 2 + t₁ ^ 2 * r - t₁ ^ 2) ≤ 0 := by linarith
    exact nonpos_of_mul_nonpos_right hprod_le (by positivity)
  have hr_le_t₂ : r ≤ t₂ := by
    have hdiff : 0 ≤ (t₂ - r) * (t₂ + r + t₁ ^ 2) := by nlinarith
    have hsum_pos : 0 < t₂ + r + t₁ ^ 2 := by positivity
    nlinarith
  have hfifth_le : (1 / 5 : ℝ) ≤ t₂ ^ 2 := hr_sq ▸ pow_le_pow_left₀ hr_pos.le hr_le_t₂ 2
  rw [div_le_iff₀ (by positivity)]
  linarith

/-- Concrete smoothing bound $\beta_{k - 1} \le \frac{20 \beta_0}{(k + 3)^2}$ for $\tau_0 = 1$,
$\beta_0 \ge 0$, and $1 \le k$. -/
theorem asgardBeta_asgardQuadTau_one_pred_le {β₀ : ℝ} (hβ₀ : 0 ≤ β₀) {k : ℕ} (hk : 1 ≤ k) :
    asgardBeta (asgardQuadTau 1) β₀ (k - 1) ≤ 20 * β₀ / ((k : ℝ) + 3) ^ 2 := by
  have h1_mem : (1 : ℝ) ∈ Set.Ioc 0 1 := ⟨by norm_num, le_rfl⟩
  rcases k with _ | m
  · exact absurd hk (by omega)
  · rcases eq_or_lt_of_le hβ₀ with rfl | hβ₀_pos
    · simp [asgardBeta_eq_div_stepProdOneAdd]
    · have hbeta := (asgardBeta_le_mul_asgardQuadTau_sq hβ₀_pos h1_mem m).trans
        (mul_asgardQuadTau_sq_le_four_mul_div hβ₀_pos h1_mem m)
      have ht₂ : 0 < asgardQuadTau 1 2 := asgardQuadTau_pos h1_mem 2
      have hden : 0 < ((m : ℝ) + 4) ^ 2 := by positivity
      calc asgardBeta (asgardQuadTau 1) β₀ (m + 1 - 1)
          = asgardBeta (asgardQuadTau 1) β₀ m := by simp
        _ ≤ 4 * β₀ * 1 ^ 2 / ((asgardQuadTau 1 2) ^ 2 * (1 * ((m : ℝ) + 2) + 2) ^ 2) := hbeta
        _ = (4 / (asgardQuadTau 1 2) ^ 2) * β₀ / ((m : ℝ) + 4) ^ 2 := by
          field_simp [ht₂.ne', hden.ne']; ring
        _ ≤ 20 * β₀ / ((m : ℝ) + 4) ^ 2 :=
          div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_right four_div_asgardQuadTau_one_two_sq_le hβ₀) hden.le
        _ = 20 * β₀ / (((m + 1 : ℕ) : ℝ) + 3) ^ 2 := by push_cast; ring_nf

/-- Concrete contraction product bound $\Theta_{1, k - 1} \le \frac{4}{(k + 1)^2}$ for $\tau_0 = 1$
and $1 \le k$. -/
theorem stepProdOneSub_asgardQuadTau_one_pred_le {k : ℕ} (hk : 1 ≤ k) :
    stepProdOneSub (asgardQuadTau 1) 1 (k - 1) ≤ 4 / ((k : ℝ) + 1) ^ 2 := by
  have h1_mem : (1 : ℝ) ∈ Set.Ioc 0 1 := ⟨by norm_num, le_rfl⟩
  rcases k with _ | _ | n
  · exact absurd hk (by omega)
  · norm_num
  · rw [Nat.add_sub_cancel, stepProdOneSub_asgardQuadTau_eq h1_mem le_rfl (Nat.succ_pos n)]
    simp only [Nat.sub_self, asgardQuadTau_zero, one_pow, div_one]
    have hpos : 0 < asgardQuadTau 1 (n + 1) := asgardQuadTau_pos h1_mem (n + 1)
    have hle : asgardQuadTau 1 (n + 1) ≤ 2 / (((n + 1 + 1 : ℕ) : ℝ) + 1) := by
      calc asgardQuadTau 1 (n + 1)
          ≤ 2 / (((n + 1 : ℕ) : ℝ) + 2 / 1) := asgardQuadTau_le_two_div h1_mem (n + 1)
        _ = 2 / (((n + 1 + 1 : ℕ) : ℝ) + 1) := by push_cast; ring_nf
    calc (asgardQuadTau 1 (n + 1)) ^ 2
        ≤ (2 / (((n + 1 + 1 : ℕ) : ℝ) + 1)) ^ 2 := pow_le_pow_left₀ hpos.le hle 2
      _ = 4 / (((n + 1 + 1 : ℕ) : ℝ) + 1) ^ 2 := by rw [div_pow]; norm_num

end QuadSequence

/-! ### Cubic step-size sequence -/

section CubicSequence

/-- For every $c > 0$, the cubic polynomial $\tau^3 + \tau^2 + c^2 \tau - c^2$ admits a unique root
in the open unit interval $(0, 1)$. -/
theorem existsUnique_cubicStepRoot {c : ℝ} (hc : 0 < c) :
    ∃! τ : ℝ, τ ∈ Set.Ioo 0 1 ∧ τ ^ 3 + τ ^ 2 + c ^ 2 * τ - c ^ 2 = 0 := by
  let φ : ℝ → ℝ := fun τ ↦ τ ^ 3 + τ ^ 2 + c ^ 2 * τ - c ^ 2
  have hmono : StrictMonoOn φ (Set.Ici 0) := by
    intro x hx y hy hxy
    dsimp [φ]
    have hx0 : 0 ≤ x := hx
    have hy0 : 0 ≤ y := hy
    have hdiff : 0 < y - x := sub_pos.mpr hxy
    have hfac : (y ^ 3 + y ^ 2 + c ^ 2 * y - c ^ 2) - (x ^ 3 + x ^ 2 + c ^ 2 * x - c ^ 2) =
        (y - x) * (y ^ 2 + y * x + x ^ 2 + y + x + c ^ 2) := by ring
    have hpos_fac : 0 < y ^ 2 + y * x + x ^ 2 + y + x + c ^ 2 := by positivity
    linarith [mul_pos hdiff hpos_fac]
  have hcont : ContinuousOn φ (Set.Icc 0 1) := by dsimp [φ]; fun_prop
  have h0 : φ 0 < 0 := by dsimp [φ]; nlinarith
  have h1 : 0 < φ 1 := by dsimp [φ]; linarith
  rcases intermediate_value_Ioo zero_le_one hcont ⟨h0, h1⟩ with ⟨τ, hτ_mem, hτ_eq⟩
  refine ⟨τ, ⟨hτ_mem, hτ_eq⟩, fun τ' ⟨hτ'_mem, hτ'_eq⟩ ↦ ?_⟩
  exact hmono.injOn hτ'_mem.1.le hτ_mem.1.le (hτ'_eq.trans hτ_eq.symm)

/-- For $c > 0$, the unique root in $(0, 1)$ of $\tau^3 + \tau^2 + c^2 \tau - c^2 = 0$
(and $0$ when $c \le 0$). -/
noncomputable def cubicStepRoot (c : ℝ) : ℝ :=
  if hc : 0 < c then (existsUnique_cubicStepRoot hc).choose else 0

theorem cubicStepRoot_def (c : ℝ) :
    cubicStepRoot c = if hc : 0 < c then (existsUnique_cubicStepRoot hc).choose else 0 := by
  rw [cubicStepRoot]

/-- When $c > 0$, `cubicStepRoot c` lies strictly between $0$ and $1$. -/
theorem cubicStepRoot_mem_Ioo {c : ℝ} (hc : 0 < c) : cubicStepRoot c ∈ Set.Ioo 0 1 := by
  simp only [cubicStepRoot_def, hc, ↓reduceDIte]
  exact (existsUnique_cubicStepRoot hc).choose_spec.1.1

/-- Positivity of `cubicStepRoot c` when $c > 0$. -/
theorem cubicStepRoot_pos {c : ℝ} (hc : 0 < c) : 0 < cubicStepRoot c :=
  (cubicStepRoot_mem_Ioo hc).1

/-- Upper bound `cubicStepRoot c < 1` when $c > 0$. -/
theorem cubicStepRoot_lt_one {c : ℝ} (hc : 0 < c) : cubicStepRoot c < 1 :=
  (cubicStepRoot_mem_Ioo hc).2

/-- Defining cubic equation $(\mathrm{cubicStepRoot}\,c)^3 + (\mathrm{cubicStepRoot}\,c)^2 +
c^2 \mathrm{cubicStepRoot}\,c - c^2 = 0$ for $c > 0$. -/
theorem cubicStepRoot_cubic_eq {c : ℝ} (hc : 0 < c) :
    (cubicStepRoot c) ^ 3 + (cubicStepRoot c) ^ 2 + c ^ 2 * cubicStepRoot c - c ^ 2 = 0 := by
  simp only [cubicStepRoot_def, hc, ↓reduceDIte]
  exact (existsUnique_cubicStepRoot hc).choose_spec.1.2

/-- Uniqueness characterization of `cubicStepRoot c` in $(0, 1)$ for $c > 0$. -/
theorem eq_cubicStepRoot_iff {c τ : ℝ} (hc : 0 < c) :
    τ = cubicStepRoot c ↔ τ ∈ Set.Ioo 0 1 ∧ τ ^ 3 + τ ^ 2 + c ^ 2 * τ - c ^ 2 = 0 := by
  refine ⟨?_, fun h ↦ ?_⟩
  · rintro rfl; exact ⟨cubicStepRoot_mem_Ioo hc, cubicStepRoot_cubic_eq hc⟩
  · simp only [cubicStepRoot_def, hc, ↓reduceDIte]
    exact (existsUnique_cubicStepRoot hc).choose_spec.2 τ h

/-- The cubic step-size sequence $(\tau_k)_{k \in \mathbb{N}}$ initialized at $\tau_0 = 1$ and
updated by $\tau_{k + 1} = \mathrm{cubicStepRoot}(\tau_k)$ for all $k \in \mathbb{N}$. -/
noncomputable def asgardCubicTau : ℕ → ℝ
  | 0 => 1
  | k + 1 => cubicStepRoot (asgardCubicTau k)

theorem asgardCubicTau_def (k : ℕ) :
    asgardCubicTau k = match k with | 0 => 1 | k + 1 => cubicStepRoot (asgardCubicTau k) := by
  cases k <;> rfl

@[simp, grind =] theorem asgardCubicTau_zero : asgardCubicTau 0 = 1 := by
  rw [asgardCubicTau_def]

@[simp, grind =] theorem asgardCubicTau_succ (k : ℕ) :
    asgardCubicTau (k + 1) = cubicStepRoot (asgardCubicTau k) := by
  rw [asgardCubicTau_def]

/-- Positivity of every iterate $\tau_k$ of the cubic step-size sequence. -/
theorem asgardCubicTau_pos : ∀ k : ℕ, 0 < asgardCubicTau k
  | 0 => one_pos
  | k + 1 => cubicStepRoot_pos (asgardCubicTau_pos k)

/-- Every positive-index iterate $\tau_{k + 1}$ of the cubic step-size sequence lies in $(0, 1)$. -/
theorem asgardCubicTau_succ_mem_Ioo (k : ℕ) : asgardCubicTau (k + 1) ∈ Set.Ioo 0 1 :=
  cubicStepRoot_mem_Ioo (asgardCubicTau_pos k)

/-- Every iterate $\tau_k$ of the cubic step-size sequence satisfies $\tau_k \le 1$. -/
theorem asgardCubicTau_le_one : ∀ k : ℕ, asgardCubicTau k ≤ 1
  | 0 => le_rfl
  | k + 1 => (asgardCubicTau_succ_mem_Ioo k).2.le

/-- Every iterate $\tau_k$ of the cubic step-size sequence lies in $(0, 1]$. -/
theorem asgardCubicTau_mem_Ioc (k : ℕ) : asgardCubicTau k ∈ Set.Ioc 0 1 :=
  ⟨asgardCubicTau_pos k, asgardCubicTau_le_one k⟩

/-- Exact cubic recurrence $\tau_{k + 1}^3 + \tau_{k + 1}^2 + \tau_k^2 \tau_{k + 1} - \tau_k^2 = 0$
for all $k \in \mathbb{N}$. -/
theorem asgardCubicTau_cubic_eq (k : ℕ) :
    (asgardCubicTau (k + 1)) ^ 3 + (asgardCubicTau (k + 1)) ^ 2 +
      (asgardCubicTau k) ^ 2 * asgardCubicTau (k + 1) - (asgardCubicTau k) ^ 2 = 0 :=
  cubicStepRoot_cubic_eq (asgardCubicTau_pos k)

/-- Factored cubic recurrence $(1 + \tau_{k + 1}) \tau_{k + 1}^2 = (1 - \tau_{k + 1}) \tau_k^2$
for all $k \in \mathbb{N}$. -/
theorem asgardCubicTau_one_add_mul_sq (k : ℕ) :
    (1 + asgardCubicTau (k + 1)) * (asgardCubicTau (k + 1)) ^ 2 =
      (1 - asgardCubicTau (k + 1)) * (asgardCubicTau k) ^ 2 := by
  linarith [asgardCubicTau_cubic_eq k]

/-- Lower rate bound $\frac{1}{k + 1} \le \tau_k$ for all $k \in \mathbb{N}$. -/
theorem inv_add_one_le_asgardCubicTau (k : ℕ) : 1 / ((k : ℝ) + 1) ≤ asgardCubicTau k := by
  have hrec : ∀ n : ℕ, 1 / asgardCubicTau n ≤ (n : ℝ) + 1 := by
    intro n
    induction n with
    | zero => simp
    | succ m ih =>
      set c := asgardCubicTau m
      set t := asgardCubicTau (m + 1)
      have hc : 0 < c := asgardCubicTau_pos m
      have ht_mem : t ∈ Set.Ioo 0 1 := asgardCubicTau_succ_mem_Ioo m
      have ht : 0 < t := ht_mem.1
      have ht1 : 0 < 1 - t := sub_pos.mpr ht_mem.2
      have hcub := asgardCubicTau_one_add_mul_sq m
      change (1 + t) * t ^ 2 = (1 - t) * c ^ 2 at hcub
      have hsq : ((1 - t) * c) ^ 2 ≤ t ^ 2 := by
        calc ((1 - t) * c) ^ 2 = (1 - t) * ((1 - t) * c ^ 2) := by ring
          _ = ((1 - t) * (1 + t)) * t ^ 2 := by rw [← hcub]; ring
          _ ≤ 1 * t ^ 2 := by nlinarith
          _ = t ^ 2 := one_mul _
      have hlin : (1 - t) * c ≤ t := by nlinarith
      have hstep : 1 / t ≤ 1 / c + 1 := by
        rw [div_add_one hc.ne', div_le_div_iff₀ ht hc]; linarith
      push_cast; linarith
  rw [one_div_le (by positivity) (asgardCubicTau_pos k)]
  exact hrec k

/-- Upper rate bound $\tau_k \le \frac{2}{k + 2}$ for all $k \in \mathbb{N}$. -/
theorem asgardCubicTau_le_two_div (k : ℕ) : asgardCubicTau k ≤ 2 / ((k : ℝ) + 2) := by
  have hrec : ∀ n : ℕ, (n : ℝ) + 2 ≤ 2 / asgardCubicTau n := by
    intro n
    induction n with
    | zero => norm_num
    | succ m ih =>
      set c := asgardCubicTau m
      set t := asgardCubicTau (m + 1)
      have hc : 0 < c := asgardCubicTau_pos m
      have ht : 0 < t := asgardCubicTau_pos (m + 1)
      have hc2 : 0 < c + 2 := by positivity
      set r := 2 * c / (c + 2)
      have hr : 0 < r := by positivity
      have hcub := asgardCubicTau_cubic_eq m
      change t ^ 3 + t ^ 2 + c ^ 2 * t - c ^ 2 = 0 at hcub
      have hqr : r ^ 2 + c ^ 2 * r - c ^ 2 = c ^ 4 / (c + 2) ^ 2 := by
        dsimp [r]; field_simp [hc2.ne']; ring
      have hdiff : 0 < (r - t) * (r + t + c ^ 2) := by
        calc 0 < c ^ 4 / (c + 2) ^ 2 + t ^ 3 := by positivity
          _ = (r ^ 2 + c ^ 2 * r - c ^ 2) - (t ^ 2 + c ^ 2 * t - c ^ 2) := by rw [hqr]; linarith
          _ = (r - t) * (r + t + c ^ 2) := by ring
      have ht_lt_r : t < r := by
        have : 0 < r + t + c ^ 2 := by positivity
        nlinarith
      have hr_inv : 2 / r = 2 / c + 1 := by dsimp [r]; field_simp [hc.ne', hc2.ne']; ring
      have hstep : 2 / c + 1 ≤ 2 / t := hr_inv ▸ (div_lt_div_of_pos_left two_pos ht ht_lt_r).le
      push_cast; linarith
  rw [le_div_iff₀ (by positivity), ← le_div_iff₀' (asgardCubicTau_pos k)]
  exact hrec k

/-- Contraction product bound $\Theta_{1, k} = \prod_{i = 1}^k (1 - \tau_i) \le \frac{1}{k + 1}$
for the cubic step-size sequence and all $k \in \mathbb{N}$. -/
theorem stepProdOneSub_asgardCubicTau_le (k : ℕ) :
    stepProdOneSub asgardCubicTau 1 k ≤ 1 / ((k : ℝ) + 1) := by
  induction k with
  | zero => simp
  | succ m ih =>
    rw [stepProdOneSub_succ_right asgardCubicTau (by omega : 1 ≤ m + 1)]
    have hlow : 1 / ((m : ℝ) + 2) ≤ asgardCubicTau (m + 1) := by
      simpa [add_assoc, one_add_one_eq_two] using inv_add_one_le_asgardCubicTau (m + 1)
    have hupp : asgardCubicTau (m + 1) ≤ 1 := asgardCubicTau_le_one (m + 1)
    have hm1 : 0 < (m : ℝ) + 1 := by positivity
    have hm2 : 0 < (m : ℝ) + 2 := by positivity
    have hfactor : 1 - asgardCubicTau (m + 1) ≤ ((m : ℝ) + 1) / ((m : ℝ) + 2) := by
      have : 1 - 1 / ((m : ℝ) + 2) = ((m : ℝ) + 1) / ((m : ℝ) + 2) := by
        field_simp [hm2.ne']; ring
      linarith
    calc stepProdOneSub asgardCubicTau 1 m * (1 - asgardCubicTau (m + 1))
        ≤ (1 / ((m : ℝ) + 1)) * (((m : ℝ) + 1) / ((m : ℝ) + 2)) :=
          mul_le_mul ih hfactor (sub_nonneg.mpr hupp) (by positivity)
      _ = 1 / (((m + 1 : ℕ) : ℝ) + 1) := by push_cast; field_simp [hm1.ne', hm2.ne']; ring_nf

/-- Shifted contraction product bound $\Theta_{1, k - 1} \le \frac{1}{k}$ for the cubic step-size
sequence and $1 \le k$. -/
theorem stepProdOneSub_asgardCubicTau_pred_le {k : ℕ} (hk : 1 ≤ k) :
    stepProdOneSub asgardCubicTau 1 (k - 1) ≤ 1 / (k : ℝ) := by
  rcases k with _ | m
  · exact absurd hk (by omega)
  · simpa using stepProdOneSub_asgardCubicTau_le m

private lemma half_add_two_le_stepProdOneAdd_asgardCubicTau (k : ℕ) :
    ((k : ℝ) + 2) / 2 ≤ stepProdOneAdd asgardCubicTau 1 k := by
  induction k with
  | zero => norm_num
  | succ m ih =>
    rw [stepProdOneAdd_succ_right asgardCubicTau (by omega : 1 ≤ m + 1)]
    have hlow : 1 / ((m : ℝ) + 2) ≤ asgardCubicTau (m + 1) := by
      simpa [add_assoc, one_add_one_eq_two] using inv_add_one_le_asgardCubicTau (m + 1)
    have hm2 : 0 < (m : ℝ) + 2 := by positivity
    calc (((m + 1 : ℕ) : ℝ) + 2) / 2
        = (((m : ℝ) + 2) / 2) * (1 + 1 / ((m : ℝ) + 2)) := by
          push_cast; field_simp [hm2.ne']; ring
      _ ≤ stepProdOneAdd asgardCubicTau 1 m * (1 + asgardCubicTau (m + 1)) :=
          mul_le_mul ih (by linarith) (by positivity)
            (stepProdOneAdd_pos (fun j ↦ by linarith [asgardCubicTau_pos j]) 1 m).le

/-- Smoothing parameter bound $\beta_k \le \frac{2 \beta_0}{k + 2}$ for the cubic step-size
sequence when $\beta_0 \ge 0$. -/
theorem asgardBeta_asgardCubicTau_le {β₀ : ℝ} (hβ₀ : 0 ≤ β₀) (k : ℕ) :
    asgardBeta asgardCubicTau β₀ k ≤ 2 * β₀ / ((k : ℝ) + 2) := by
  have hk2 : 0 < (k : ℝ) + 2 := by positivity
  rw [asgardBeta_eq_div_stepProdOneAdd]
  calc β₀ / stepProdOneAdd asgardCubicTau 1 k
      ≤ β₀ / (((k : ℝ) + 2) / 2) :=
        div_le_div_of_nonneg_left hβ₀ (by positivity)
          (half_add_two_le_stepProdOneAdd_asgardCubicTau k)
    _ = 2 * β₀ / ((k : ℝ) + 2) := by field_simp [hk2.ne']

/-- Shifted smoothing parameter bound $\beta_{k - 1} \le \frac{2 \beta_0}{k + 1}$ for the cubic
step-size sequence when $\beta_0 \ge 0$ and $1 \le k$. -/
theorem asgardBeta_asgardCubicTau_pred_le {β₀ : ℝ} (hβ₀ : 0 ≤ β₀) {k : ℕ} (hk : 1 ≤ k) :
    asgardBeta asgardCubicTau β₀ (k - 1) ≤ 2 * β₀ / ((k : ℝ) + 1) := by
  rcases k with _ | m
  · exact absurd hk (by omega)
  · simpa [add_assoc, one_add_one_eq_two] using asgardBeta_asgardCubicTau_le hβ₀ m

end CubicSequence

/-! ### Hilbert-space norm identities and Nesterov momentum extrapolation bounds -/

section NormAndMomentum

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Weighted three-point squared-norm identity: for any $u, v, w \in E$ and
$t_1, t_2 \in \mathbb{R}$ with $t_1 + t_2 \ne 0$,
$$t_1 \|u - w\|^2 + t_2 \|v - w\|^2 =
  (t_1 + t_2) \left\|w - \frac{1}{t_1 + t_2}(t_1 u + t_2 v)\right\|^2 +
  \frac{t_1 t_2}{t_1 + t_2} \|u - v\|^2.$$ -/
theorem mul_norm_sub_sq_add_mul_norm_sub_sq (u v w : E) {t₁ t₂ : ℝ} (ht : t₁ + t₂ ≠ 0) :
    t₁ * ‖u - w‖ ^ 2 + t₂ * ‖v - w‖ ^ 2 =
      (t₁ + t₂) * ‖w - (1 / (t₁ + t₂)) • (t₁ • u + t₂ • v)‖ ^ 2 +
        t₁ * t₂ / (t₁ + t₂) * ‖u - v‖ ^ 2 := by
  set s := t₁ + t₂
  set a := u - w
  set b := v - w
  have hw : w - (1 / s) • (t₁ • u + t₂ • v) = -((1 / s) • (t₁ • a + t₂ • b)) := by
    have hsw : w = (1 / s) • (s • w) := by rw [smul_smul, one_div_mul_cancel ht, one_smul]
    nth_rw 1 [hsw]
    rw [← smul_sub, ← smul_neg]
    congr 1; dsimp [s, a, b]; rw [add_smul, smul_sub, smul_sub]; abel
  have huv : u - v = a - b := by dsimp [a, b]; abel
  have hnorm_combo : ‖t₁ • a + t₂ • b‖ ^ 2 + t₁ * t₂ * ‖a - b‖ ^ 2 =
      s * (t₁ * ‖a‖ ^ 2 + t₂ * ‖b‖ ^ 2) := by
    rw [norm_add_sq_real, norm_sub_sq_real, norm_smul, norm_smul, Real.norm_eq_abs,
      Real.norm_eq_abs, mul_pow, mul_pow, sq_abs, sq_abs, real_inner_smul_left,
      real_inner_smul_right]
    dsimp [s]; ring
  rw [hw, norm_neg, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, one_div_pow, huv]
  calc t₁ * ‖a‖ ^ 2 + t₂ * ‖b‖ ^ 2
      = (s * (t₁ * ‖a‖ ^ 2 + t₂ * ‖b‖ ^ 2)) / s := (mul_div_cancel_left₀ _ ht).symm
    _ = (‖t₁ • a + t₂ • b‖ ^ 2 + t₁ * t₂ * ‖a - b‖ ^ 2) / s := by rw [hnorm_combo]
    _ = s * (1 / s ^ 2 * ‖t₁ • a + t₂ • b‖ ^ 2) + t₁ * t₂ / s * ‖a - b‖ ^ 2 := by
        field_simp [ht]

/-- Primal-dual smoothing residual identity: for any $\tau, \hat{\beta}, \beta \in \mathbb{R}$ and
$w, z \in E$,
$$\beta (1 - \tau) \|w - z\|^2 + \beta \tau \|w\|^2 - (1 - \tau)(\hat{\beta} - \beta) \|z\|^2 =
  \beta \|w - (1 - \tau) z\|^2 +
  (1 - \tau)\big(\tau \beta - (\hat{\beta} - \beta)\big) \|z\|^2.$$ -/
theorem mul_one_sub_norm_sub_sq_add_eq (τ βHat β : ℝ) (w z : E) :
    β * (1 - τ) * ‖w - z‖ ^ 2 + β * τ * ‖w‖ ^ 2 - (1 - τ) * (βHat - β) * ‖z‖ ^ 2 =
      β * ‖w - (1 - τ) • z‖ ^ 2 + (1 - τ) * (τ * β - (βHat - β)) * ‖z‖ ^ 2 := by
  rw [norm_sub_sq_real, norm_sub_sq_real, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
    real_inner_smul_right]
  ring

private lemma mul_sq_norm_one_div_smul_sub_eq {τ : ℝ} (hτ : τ ≠ 0) (u x : E) :
    τ ^ 2 * ‖(1 / τ) • u - x‖ ^ 2 = ‖u - τ • x‖ ^ 2 := by
  have hx : (1 / τ) • u - x = (1 / τ) • (u - τ • x) := by
    rw [smul_sub, smul_smul, one_div_mul_cancel hτ, one_smul]
  rw [hx, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, one_div_pow, ← mul_assoc,
    mul_one_div_cancel (pow_ne_zero 2 hτ), one_mul]

/-- Nonemptiness of the admissible extrapolation-parameter interval for $\omega_k$: under
$L_k \ge 0$, $\mu_f \ge 0$, $L_{\mathrm{prev}} + \mu_f > 0$, $\tau_{\mathrm{prev}} \in (0, 1)$, and
$\tau_k \in (0, 1)$, with $m_k = \frac{L_k + \mu_f}{L_{\mathrm{prev}} + \mu_f}$ and
$a_k = \frac{L_k}{L_{\mathrm{prev}} + \mu_f}$, if
$(1 - \tau_k)(\tau_{\mathrm{prev}}^2 + m_k \tau_k) \ge a_k \tau_k$ and
$m_k \tau_k \tau_{\mathrm{prev}}^2 + m_k^2 \tau_k^2 \ge a_k \tau_{\mathrm{prev}}^2$, then
$$\max\left\{\frac{\tau_{\mathrm{prev}} + \sqrt{\tau_{\mathrm{prev}}^2 + 4 a_k}}
  {2 (1 - \tau_{\mathrm{prev}})},
  \frac{a_k \tau_k}{(1 - \tau_k)(1 - \tau_{\mathrm{prev}})\tau_{\mathrm{prev}}}\right\} \le
  \frac{\tau_{\mathrm{prev}}^2 + m_k \tau_k}{\tau_{\mathrm{prev}} (1 - \tau_{\mathrm{prev}})}.$$ -/
theorem omegaLowerBound_le_omegaUpperBound
    {L_prev L_k μ_f τ_prev τ_k : ℝ}
    (hLk : 0 ≤ L_k) (hμf : 0 ≤ μ_f) (hLprev : 0 < L_prev + μ_f)
    (hτ_prev : τ_prev ∈ Set.Ioo 0 1) (hτ_k : τ_k ∈ Set.Ioo 0 1)
    (hcond₁ :
      L_k / (L_prev + μ_f) * τ_k ≤
        (1 - τ_k) * (τ_prev ^ 2 + (L_k + μ_f) / (L_prev + μ_f) * τ_k))
    (hcond₂ :
      L_k / (L_prev + μ_f) * τ_prev ^ 2 ≤
        (L_k + μ_f) / (L_prev + μ_f) * τ_k * τ_prev ^ 2 +
          ((L_k + μ_f) / (L_prev + μ_f)) ^ 2 * τ_k ^ 2) :
    max ((τ_prev + Real.sqrt (τ_prev ^ 2 + 4 * (L_k / (L_prev + μ_f)))) / (2 * (1 - τ_prev)))
        (L_k / (L_prev + μ_f) * τ_k / ((1 - τ_k) * (1 - τ_prev) * τ_prev)) ≤
      (τ_prev ^ 2 + (L_k + μ_f) / (L_prev + μ_f) * τ_k) / (τ_prev * (1 - τ_prev)) := by
  set a_k := L_k / (L_prev + μ_f)
  set m_k := (L_k + μ_f) / (L_prev + μ_f)
  have ha_nonneg : 0 ≤ a_k := div_nonneg hLk hLprev.le
  have hm_nonneg : 0 ≤ m_k := div_nonneg (add_nonneg hLk hμf) hLprev.le
  have htp0 : 0 < τ_prev := hτ_prev.1
  have htp1 : 0 < 1 - τ_prev := sub_pos.mpr hτ_prev.2
  have htk0 : 0 < τ_k := hτ_k.1
  have htk1 : 0 < 1 - τ_k := sub_pos.mpr hτ_k.2
  refine max_le ?_ ?_
  · rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have hsqrt_le : τ_prev * Real.sqrt (τ_prev ^ 2 + 4 * a_k) ≤ τ_prev ^ 2 + 2 * m_k * τ_k := by
      have hrhs_nonneg : 0 ≤ τ_prev ^ 2 + 2 * m_k * τ_k := by positivity
      have hlhs_nonneg : 0 ≤ τ_prev * Real.sqrt (τ_prev ^ 2 + 4 * a_k) := by positivity
      have hsq_le : (τ_prev * Real.sqrt (τ_prev ^ 2 + 4 * a_k)) ^ 2 ≤
          (τ_prev ^ 2 + 2 * m_k * τ_k) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (by positivity)]; nlinarith
      nlinarith
    nlinarith
  · rw [div_le_div_iff₀ (by positivity) (by positivity)]
    calc a_k * τ_k * (τ_prev * (1 - τ_prev))
        ≤ (1 - τ_k) * (τ_prev ^ 2 + m_k * τ_k) * (τ_prev * (1 - τ_prev)) :=
          mul_le_mul_of_nonneg_right hcond₁ (by positivity)
      _ = (τ_prev ^ 2 + m_k * τ_k) * ((1 - τ_k) * (1 - τ_prev) * τ_prev) := by ring

/-- Division-free Nesterov momentum extrapolation estimate for any $\omega_k$ in the admissible
interval: setting $\hat{x} = x_k + \frac{1}{\omega_k}(x_k - x_{\mathrm{prev}})$, for all $x \in E$,
$$L_k \|\hat{x} - (1 - \tau_k) x_k - \tau_k x\|^2 - \mu_f \tau_k (1 - \tau_k) \|x_k - x\|^2 \le
  (1 - \tau_k)(L_{\mathrm{prev}} + \mu_f)
  \|x_k - (1 - \tau_{\mathrm{prev}}) x_{\mathrm{prev}} - \tau_{\mathrm{prev}} x\|^2.$$ -/
theorem momentum_norm_sub_smul_sq_le_of_omega_mem
    {L_prev L_k μ_f τ_prev τ_k ω_k : ℝ}
    (hLk : 0 ≤ L_k) (hLprev : 0 < L_prev + μ_f)
    (hτ_prev : τ_prev ∈ Set.Ioo 0 1) (hτ_k : τ_k ∈ Set.Ioo 0 1)
    (hω : ω_k ∈ Set.Icc
      (max ((τ_prev + Real.sqrt (τ_prev ^ 2 + 4 * (L_k / (L_prev + μ_f)))) / (2 * (1 - τ_prev)))
           (L_k / (L_prev + μ_f) * τ_k / ((1 - τ_k) * (1 - τ_prev) * τ_prev)))
      ((τ_prev ^ 2 + (L_k + μ_f) / (L_prev + μ_f) * τ_k) / (τ_prev * (1 - τ_prev))))
    (x_prev x_k x : E) :
    L_k * ‖(x_k + (1 / ω_k) • (x_k - x_prev)) - (1 - τ_k) • x_k - τ_k • x‖ ^ 2 -
        μ_f * τ_k * (1 - τ_k) * ‖x_k - x‖ ^ 2 ≤
      (1 - τ_k) * (L_prev + μ_f) * ‖x_k - (1 - τ_prev) • x_prev - τ_prev • x‖ ^ 2 := by
  set a_k := L_k / (L_prev + μ_f)
  set m_k := (L_k + μ_f) / (L_prev + μ_f)
  have ha_nonneg : 0 ≤ a_k := div_nonneg hLk hLprev.le
  have htp0 : 0 < τ_prev := hτ_prev.1
  have htp1 : 0 < 1 - τ_prev := sub_pos.mpr hτ_prev.2
  have htk0 : 0 < τ_k := hτ_k.1
  have htk1 : 0 < 1 - τ_k := sub_pos.mpr hτ_k.2
  have hω_ge1 : (τ_prev + Real.sqrt (τ_prev ^ 2 + 4 * a_k)) / (2 * (1 - τ_prev)) ≤ ω_k :=
    (le_max_left _ _).trans hω.1
  have hω_ge2 : a_k * τ_k / ((1 - τ_k) * (1 - τ_prev) * τ_prev) ≤ ω_k :=
    (le_max_right _ _).trans hω.1
  have hω_le : ω_k ≤ (τ_prev ^ 2 + m_k * τ_k) / (τ_prev * (1 - τ_prev)) := hω.2
  have hω_pos : 0 < ω_k := lt_of_lt_of_le (by positivity) hω_ge1
  set c₁ := (L_prev + μ_f) * (1 - τ_k) * (1 - τ_prev) * τ_prev * ω_k - L_k * τ_k
  set c₂ := (L_prev + μ_f) * (1 - τ_k) * (1 - τ_prev) ^ 2 * ω_k ^ 2 - L_k
  set c₃ := (L_prev + μ_f) * (1 - τ_k) * τ_prev ^ 2 - L_k * τ_k ^ 2 + μ_f * (1 - τ_k) * τ_k
  have ha_mul : a_k * (L_prev + μ_f) = L_k := div_mul_cancel₀ L_k hLprev.ne'
  have hm_mul : m_k * (L_prev + μ_f) = L_k + μ_f := div_mul_cancel₀ (L_k + μ_f) hLprev.ne'
  have hc₁_nonneg : 0 ≤ c₁ := by
    rw [div_le_iff₀ (by positivity)] at hω_ge2
    have := mul_le_mul_of_nonneg_left hω_ge2 hLprev.le
    dsimp [c₁]; nlinarith
  have hc₂_ge : c₁ ≤ c₂ := by
    rw [div_le_iff₀ (by positivity)] at hω_ge1
    have hsub : Real.sqrt (τ_prev ^ 2 + 4 * a_k) ≤ 2 * (1 - τ_prev) * ω_k - τ_prev := by linarith
    have hsq : τ_prev ^ 2 + 4 * a_k ≤ (2 * (1 - τ_prev) * ω_k - τ_prev) ^ 2 := by
      calc τ_prev ^ 2 + 4 * a_k
          = (Real.sqrt (τ_prev ^ 2 + 4 * a_k)) ^ 2 := (Real.sq_sqrt (by positivity)).symm
        _ ≤ (2 * (1 - τ_prev) * ω_k - τ_prev) ^ 2 :=
            pow_le_pow_left₀ (Real.sqrt_nonneg _) hsub 2
    have hquad : a_k ≤ (1 - τ_prev) ^ 2 * ω_k ^ 2 - (1 - τ_prev) * τ_prev * ω_k := by linarith
    have hmul := mul_le_mul_of_nonneg_left hquad (mul_nonneg hLprev.le htk1.le)
    dsimp [c₁, c₂]; nlinarith
  have hc₃_ge : c₁ ≤ c₃ := by
    rw [le_div_iff₀ (by positivity)] at hω_le
    have hmul := mul_le_mul_of_nonneg_left hω_le (mul_nonneg hLprev.le htk1.le)
    dsimp [c₁, c₃]; nlinarith
  let d : E := (1 / ω_k) • (x_k - x_prev)
  let e : E := x - x_k
  have hvec₁ : (x_k + (1 / ω_k) • (x_k - x_prev)) - (1 - τ_k) • x_k - τ_k • x =
      d - τ_k • e := by
    simp only [d, e, sub_smul, one_smul, smul_sub]; abel
  have hvec₂ : x_k - (1 - τ_prev) • x_prev - τ_prev • x =
      ((1 - τ_prev) * ω_k) • d - τ_prev • e := by
    have hωd : ω_k • d = x_k - x_prev := by
      simp only [d, smul_smul, mul_one_div_cancel hω_pos.ne', one_smul]
    rw [mul_smul, hωd]; simp only [e, sub_smul, one_smul, smul_sub]; abel
  have hvec₃ : ‖x_k - x‖ = ‖e‖ := norm_sub_rev x_k x
  rw [hvec₁, hvec₂, hvec₃]
  have hid : ∀ u₁ u₂ : E,
      (1 - τ_k) * (L_prev + μ_f) * ‖((1 - τ_prev) * ω_k) • u₁ - τ_prev • u₂‖ ^ 2 -
        (L_k * ‖u₁ - τ_k • u₂‖ ^ 2 - μ_f * τ_k * (1 - τ_k) * ‖u₂‖ ^ 2) =
        (c₂ - c₁) * ‖u₁‖ ^ 2 + (c₃ - c₁) * ‖u₂‖ ^ 2 + c₁ * ‖u₁ - u₂‖ ^ 2 := by
    intro u₁ u₂
    rw [norm_sub_sq_real, norm_sub_sq_real, norm_sub_sq_real, norm_smul, norm_smul, norm_smul,
      Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs, mul_pow, mul_pow, mul_pow, sq_abs,
      sq_abs, sq_abs, real_inner_smul_left, real_inner_smul_right, real_inner_smul_right]
    dsimp [c₁, c₂, c₃]; ring
  have hnonneg : 0 ≤ (c₂ - c₁) * ‖d‖ ^ 2 + (c₃ - c₁) * ‖e‖ ^ 2 + c₁ * ‖d - e‖ ^ 2 :=
    add_nonneg
      (add_nonneg (mul_nonneg (sub_nonneg.mpr hc₂_ge) (sq_nonneg _))
        (mul_nonneg (sub_nonneg.mpr hc₃_ge) (sq_nonneg _)))
      (mul_nonneg hc₁_nonneg (sq_nonneg _))
  linarith [hid d e]

/-- Rescaled Nesterov momentum extrapolation estimate for any $\omega_k$ in the admissible interval:
setting $\hat{x} = x_k + \frac{1}{\omega_k}(x_k - x_{\mathrm{prev}})$, for all $x \in E$,
$$L_k \tau_k^2 \left\|\frac{1}{\tau_k}(\hat{x} - (1 - \tau_k) x_k) - x\right\|^2 -
    \mu_f \tau_k (1 - \tau_k) \|x_k - x\|^2 \le
  (1 - \tau_k)(L_{\mathrm{prev}} + \mu_f) \tau_{\mathrm{prev}}^2
    \left\|\frac{1}{\tau_{\mathrm{prev}}}(x_k - (1 - \tau_{\mathrm{prev}}) x_{\mathrm{prev}}) -
      x\right\|^2.$$ -/
theorem momentum_norm_sq_sub_le_of_omega_mem
    {L_prev L_k μ_f τ_prev τ_k ω_k : ℝ}
    (hLk : 0 ≤ L_k) (hLprev : 0 < L_prev + μ_f)
    (hτ_prev : τ_prev ∈ Set.Ioo 0 1) (hτ_k : τ_k ∈ Set.Ioo 0 1)
    (hω : ω_k ∈ Set.Icc
      (max ((τ_prev + Real.sqrt (τ_prev ^ 2 + 4 * (L_k / (L_prev + μ_f)))) / (2 * (1 - τ_prev)))
           (L_k / (L_prev + μ_f) * τ_k / ((1 - τ_k) * (1 - τ_prev) * τ_prev)))
      ((τ_prev ^ 2 + (L_k + μ_f) / (L_prev + μ_f) * τ_k) / (τ_prev * (1 - τ_prev))))
    (x_prev x_k x : E) :
    L_k * τ_k ^ 2 *
        ‖(1 / τ_k) • ((x_k + (1 / ω_k) • (x_k - x_prev)) - (1 - τ_k) • x_k) - x‖ ^ 2 -
        μ_f * τ_k * (1 - τ_k) * ‖x_k - x‖ ^ 2 ≤
      (1 - τ_k) * (L_prev + μ_f) * τ_prev ^ 2 *
        ‖(1 / τ_prev) • (x_k - (1 - τ_prev) • x_prev) - x‖ ^ 2 := by
  rw [mul_assoc L_k, mul_sq_norm_one_div_smul_sub_eq hτ_k.1.ne',
    mul_assoc ((1 - τ_k) * (L_prev + μ_f)), mul_sq_norm_one_div_smul_sub_eq hτ_prev.1.ne']
  exact momentum_norm_sub_smul_sq_le_of_omega_mem hLk hLprev hτ_prev hτ_k hω x_prev x_k x

/-- Unified division-free Nesterov momentum extrapolation estimate for $\tau_{\mathrm{prev}},
\tau_k \in (0, 1]$ (covering boundary step sizes $\tau_{\mathrm{prev}} = 1$ and $\tau_k = 1$):
with $m_k = \frac{L_k + \mu_f}{L_{\mathrm{prev}} + \mu_f}$,
$\eta_k = \frac{(1 - \tau_{\mathrm{prev}}) \tau_{\mathrm{prev}}}
{\tau_{\mathrm{prev}}^2 + m_k \tau_k}$, and $\hat{x} = x_k + \eta_k (x_k - x_{\mathrm{prev}})$,
under the two parameter conditions
$(L_{\mathrm{prev}} + \mu_f)(1 - \tau_k)\tau_{\mathrm{prev}}^2 +
\mu_f (1 - \tau_k) \tau_k \ge L_k \tau_k^2$ and
$(L_{\mathrm{prev}} + \mu_f)(L_k + \mu_f)\tau_k \tau_{\mathrm{prev}}^2 +
(L_k + \mu_f)^2 \tau_k^2 \ge (L_{\mathrm{prev}} + \mu_f) L_k \tau_{\mathrm{prev}}^2$,
for all $x \in E$,
$$L_k \|\hat{x} - (1 - \tau_k) x_k - \tau_k x\|^2 - \mu_f \tau_k (1 - \tau_k) \|x_k - x\|^2 \le
  (1 - \tau_k)(L_{\mathrm{prev}} + \mu_f)
  \|x_k - (1 - \tau_{\mathrm{prev}}) x_{\mathrm{prev}} - \tau_{\mathrm{prev}} x\|^2.$$ -/
theorem momentum_norm_sq_sub_le_of_eta
    {L_prev L_k μ_f τ_prev τ_k : ℝ}
    (hLk : 0 ≤ L_k) (hμf : 0 ≤ μ_f) (hLprev : 0 < L_prev + μ_f)
    (hτ_prev : τ_prev ∈ Set.Ioc 0 1) (hτ_k : τ_k ∈ Set.Ioc 0 1)
    (hcond₁ :
      L_k * τ_k ^ 2 ≤
        (L_prev + μ_f) * (1 - τ_k) * τ_prev ^ 2 + μ_f * (1 - τ_k) * τ_k)
    (hcond₂ :
      (L_prev + μ_f) * L_k * τ_prev ^ 2 ≤
        (L_prev + μ_f) * (L_k + μ_f) * τ_k * τ_prev ^ 2 + (L_k + μ_f) ^ 2 * τ_k ^ 2)
    (x_prev x_k x : E) :
    L_k * ‖(x_k + ((1 - τ_prev) * τ_prev /
            (τ_prev ^ 2 + (L_k + μ_f) / (L_prev + μ_f) * τ_k)) • (x_k - x_prev)) -
          (1 - τ_k) • x_k - τ_k • x‖ ^ 2 -
        μ_f * τ_k * (1 - τ_k) * ‖x_k - x‖ ^ 2 ≤
      (1 - τ_k) * (L_prev + μ_f) * ‖x_k - (1 - τ_prev) • x_prev - τ_prev • x‖ ^ 2 := by
  set p := L_prev + μ_f
  set q := L_k + μ_f
  set S := p * τ_prev ^ 2 + q * τ_k
  have hp : 0 < p := hLprev
  have hq : 0 ≤ q := add_nonneg hLk hμf
  have htp0 : 0 < τ_prev := hτ_prev.1
  have htk0 : 0 < τ_k := hτ_k.1
  have htk1 : 0 ≤ 1 - τ_k := sub_nonneg.mpr hτ_k.2
  have hS : 0 < S := add_pos_of_pos_of_nonneg (by positivity) (mul_nonneg hq htk0.le)
  have heta : (1 - τ_prev) * τ_prev / (τ_prev ^ 2 + q / p * τ_k) =
      p * τ_prev / S * (1 - τ_prev) := by
    dsimp [S]; field_simp [hp.ne', hS.ne']
  let w : E := (1 - τ_prev) • (x_k - x_prev)
  let v : E := x_k - x
  have hvec₁ : (x_k + ((1 - τ_prev) * τ_prev / (τ_prev ^ 2 + q / p * τ_k)) • (x_k - x_prev)) -
      (1 - τ_k) • x_k - τ_k • x = (p * τ_prev / S) • w + τ_k • v := by
    rw [heta, mul_smul]; simp only [w, v, sub_smul, one_smul, smul_sub]; abel
  have hvec₂ : x_k - (1 - τ_prev) • x_prev - τ_prev • x = w + τ_prev • v := by
    simp only [w, v, sub_smul, one_smul, smul_sub]; abel
  rw [hvec₁, hvec₂]
  set C₁ := p * (1 - τ_k) * τ_prev ^ 2 + μ_f * (1 - τ_k) * τ_k - L_k * τ_k ^ 2
  set C₂ := p * q * τ_k * τ_prev ^ 2 + q ^ 2 * τ_k ^ 2 - p * L_k * τ_prev ^ 2
  have hC₁ : 0 ≤ C₁ := sub_nonneg.mpr hcond₁
  have hC₂ : 0 ≤ C₂ := sub_nonneg.mpr hcond₂
  have hid : ∀ u₁ u₂ : E,
      S ^ 2 * ((1 - τ_k) * p * ‖u₁ + τ_prev • u₂‖ ^ 2 -
        (L_k * ‖(p * τ_prev / S) • u₁ + τ_k • u₂‖ ^ 2 - μ_f * τ_k * (1 - τ_k) * ‖u₂‖ ^ 2)) =
        C₁ * ‖(p * τ_prev) • u₁ + S • u₂‖ ^ 2 + (1 - τ_k) * p * C₂ * ‖u₁‖ ^ 2 := by
    intro u₁ u₂
    rw [norm_add_sq_real, norm_add_sq_real, norm_add_sq_real, norm_smul, norm_smul, norm_smul,
      norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs,
      Real.norm_eq_abs, mul_pow, mul_pow, mul_pow, mul_pow, mul_pow, sq_abs, sq_abs, sq_abs,
      sq_abs, sq_abs, real_inner_smul_right, real_inner_smul_left, real_inner_smul_right,
      real_inner_smul_left, real_inner_smul_right]
    dsimp [C₁, C₂, S, q]; field_simp [hS.ne']; ring
  have hrhs_nonneg : 0 ≤ C₁ * ‖(p * τ_prev) • w + S • v‖ ^ 2 + (1 - τ_k) * p * C₂ * ‖w‖ ^ 2 :=
    add_nonneg (mul_nonneg hC₁ (sq_nonneg _))
      (mul_nonneg (mul_nonneg (mul_nonneg htk1 hp.le) hC₂) (sq_nonneg _))
  have hprod_nonneg : 0 ≤ S ^ 2 * ((1 - τ_k) * p * ‖w + τ_prev • v‖ ^ 2 -
      (L_k * ‖(p * τ_prev / S) • w + τ_k • v‖ ^ 2 - μ_f * τ_k * (1 - τ_k) * ‖v‖ ^ 2)) := by
    rw [hid w v]; exact hrhs_nonneg
  have hdiff_nonneg := nonneg_of_mul_nonneg_right hprod_nonneg (pow_pos hS 2)
  linarith

/-- Unified rescaled Nesterov momentum extrapolation estimate for $\tau_{\mathrm{prev}},
\tau_k \in (0, 1]$ with $\eta_k = \frac{(1 - \tau_{\mathrm{prev}}) \tau_{\mathrm{prev}}}
{\tau_{\mathrm{prev}}^2 + m_k \tau_k}$ and $\hat{x} = x_k + \eta_k (x_k - x_{\mathrm{prev}})$:
$$L_k \tau_k^2 \left\|\frac{1}{\tau_k}(\hat{x} - (1 - \tau_k) x_k) - x\right\|^2 -
    \mu_f \tau_k (1 - \tau_k) \|x_k - x\|^2 \le
  (1 - \tau_k)(L_{\mathrm{prev}} + \mu_f) \tau_{\mathrm{prev}}^2
    \left\|\frac{1}{\tau_{\mathrm{prev}}}(x_k - (1 - \tau_{\mathrm{prev}}) x_{\mathrm{prev}}) -
      x\right\|^2.$$ -/
theorem momentum_mul_sq_norm_one_div_smul_sub_le_of_eta
    {L_prev L_k μ_f τ_prev τ_k : ℝ}
    (hLk : 0 ≤ L_k) (hμf : 0 ≤ μ_f) (hLprev : 0 < L_prev + μ_f)
    (hτ_prev : τ_prev ∈ Set.Ioc 0 1) (hτ_k : τ_k ∈ Set.Ioc 0 1)
    (hcond₁ :
      L_k * τ_k ^ 2 ≤
        (L_prev + μ_f) * (1 - τ_k) * τ_prev ^ 2 + μ_f * (1 - τ_k) * τ_k)
    (hcond₂ :
      (L_prev + μ_f) * L_k * τ_prev ^ 2 ≤
        (L_prev + μ_f) * (L_k + μ_f) * τ_k * τ_prev ^ 2 + (L_k + μ_f) ^ 2 * τ_k ^ 2)
    (x_prev x_k x : E) :
    L_k * τ_k ^ 2 *
        ‖(1 / τ_k) • ((x_k + ((1 - τ_prev) * τ_prev /
            (τ_prev ^ 2 + (L_k + μ_f) / (L_prev + μ_f) * τ_k)) • (x_k - x_prev)) -
          (1 - τ_k) • x_k) - x‖ ^ 2 -
        μ_f * τ_k * (1 - τ_k) * ‖x_k - x‖ ^ 2 ≤
      (1 - τ_k) * (L_prev + μ_f) * τ_prev ^ 2 *
        ‖(1 / τ_prev) • (x_k - (1 - τ_prev) • x_prev) - x‖ ^ 2 := by
  rw [mul_assoc L_k, mul_sq_norm_one_div_smul_sub_eq hτ_k.1.ne',
    mul_assoc ((1 - τ_k) * (L_prev + μ_f)), mul_sq_norm_one_div_smul_sub_eq hτ_prev.1.ne']
  exact momentum_norm_sq_sub_le_of_eta hLk hμf hLprev hτ_prev hτ_k hcond₁ hcond₂ x_prev x_k x

end NormAndMomentum

end Papers.arxiv_2104_01314

end

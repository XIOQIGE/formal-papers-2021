module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kimberly Ayers, Dmitry Dmitrishin, Ami
   Radunskaya, Alexander Stokolos, Constantine Stokolos, "Search for Invariant Sets of the
   Generalized Tent Map", arXiv:2111.08904, https://arxiv.org/abs/2111.08904. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Dynamics.IntervalMap.TentLogistic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Papers.arxiv_2111_08904.PredictiveControl

import PaperLib.Optimization.Control.DiscreteLyapunov.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Generalized Tent Map and Predictive Control Stabilization of Cycles

This module specializes the predictive control stabilization framework of
`Papers.arxiv_2111_08904.PredictiveControl` to the one-dimensional generalized tent map
$f(x) = H(1/2 - |x - 1/2|)$ (`arXiv:2111.08904`, Section 2):

1. **Generalized tent map (`Papers.arxiv_2111_08904.genTentMap`)**: piecewise-linear tent map
   with slope parameter $H \in \mathbb{R}$, bridged to `Dynamics.tentMapFamily`, with branch
   evaluations, global upper bounds and Lipschitz continuity, exact formulas for iterates on
   $(-\infty, 0]$ and $[1, \infty)$, fixed-point classification $\{0, H/(H+1)\}$ for $H \ge 2$,
   and non-turning ($\eta_k \neq 1/2$) on every cycle for $H \ge 2$.
2. **Local derivatives, cycle multipliers, and instability criteria**: one-sided branch slope
   `Papers.arxiv_2111_08904.tentBranchSlope`, cycle multiplier
   `Papers.arxiv_2111_08904.tentCycleMultiplier` with $|\mu| = H^T$ and $\mu \in \{\pm H^T\}$,
   and reusable local-instability criteria
   `Papers.arxiv_2111_08904.not_isLocallyAsymptoticallyStableCycle_of_one_lt_abs_deriv` and
   `Papers.arxiv_2111_08904.not_isLocallyAsymptoticallyStableCycle_of_neg_id_nhds`.
3. **Two-term predictive control system (`Papers.arxiv_2111_08904.tentControlMap`)**: controlled
   map $F(x) = f(\vartheta x + (1 - \vartheta) f^T(x))$ via auxiliary state
   `Papers.arxiv_2111_08904.tentControlArg`, bridge to `predictiveControlMap`, cycle preservation,
   chain-rule derivative $F'(\eta_k) = f'(\eta_k)(\vartheta + (1 - \vartheta)\mu)$ and period-$T$
   multiplier $\lambda = \mu(\vartheta + (1 - \vartheta)\mu)^T$, and local asymptotic stability for
   $\|\lambda\| < 1$.
4. **Stability parameter intervals and stabilization theorem**: explicit open parameter intervals
   $( \mathrm{posParamLower}, \mathrm{posParamUpper} ) \subseteq (1, 5/2]$ for $\mu > 0$ and
   $( \mathrm{negParamLower}, \mathrm{negParamUpper} ) \subseteq [1/2, 1)$ for $\mu < 0$,
   equivalence with $|\lambda| < 1$, and local asymptotic stability of $T$-cycles.

## Main declarations

* `Papers.arxiv_2111_08904.genTentMap`, `Papers.arxiv_2111_08904.genTentMap_def`,
  `Papers.arxiv_2111_08904.genTentMap_apply`,
  `Papers.arxiv_2111_08904.genTentMap_eq_tentMapFamily`,
  `Papers.arxiv_2111_08904.genTentMap_eq_tentMapFamily_apply`,
  `Papers.arxiv_2111_08904.genTentMap_of_le_half`,
  `Papers.arxiv_2111_08904.genTentMap_of_half_le`,
  `Papers.arxiv_2111_08904.genTentMap_of_gt_half`, `Papers.arxiv_2111_08904.genTentMap_zero`,
  `Papers.arxiv_2111_08904.genTentMap_one`, `Papers.arxiv_2111_08904.genTentMap_half`,
  `Papers.arxiv_2111_08904.genTentMap_one_sub`,
  `Papers.arxiv_2111_08904.genTentMap_nonneg_iff`,
  `Papers.arxiv_2111_08904.genTentMap_pos_iff`,
  `Papers.arxiv_2111_08904.genTentMap_le_half`, `Papers.arxiv_2111_08904.genTentMap_le_mul`,
  `Papers.arxiv_2111_08904.genTentMap_le_mul_one_sub`,
  `Papers.arxiv_2111_08904.iterate_genTentMap_le_pow_mul`,
  `Papers.arxiv_2111_08904.iterate_genTentMap_le_pow_mul_one_sub`,
  `Papers.arxiv_2111_08904.abs_genTentMap_sub_le`,
  `Papers.arxiv_2111_08904.abs_iterate_genTentMap_sub_le`,
  `Papers.arxiv_2111_08904.continuous_genTentMap`,
  `Papers.arxiv_2111_08904.iterate_genTentMap_of_nonpos`,
  `Papers.arxiv_2111_08904.iterate_genTentMap_of_ge_one`,
  `Papers.arxiv_2111_08904.isFixedPt_genTentMap_iff`,
  `Papers.arxiv_2111_08904.isCycle_genTentMap_ne_half`.
* `Papers.arxiv_2111_08904.tentBranchSlope`, `Papers.arxiv_2111_08904.tentBranchSlope_def`,
  `Papers.arxiv_2111_08904.tentBranchSlope_apply`,
  `Papers.arxiv_2111_08904.tentBranchSlope_of_lt_half`,
  `Papers.arxiv_2111_08904.tentBranchSlope_of_half_lt`,
  `Papers.arxiv_2111_08904.abs_tentBranchSlope`,
  `Papers.arxiv_2111_08904.hasDerivAt_genTentMap_of_ne_half`,
  `Papers.arxiv_2111_08904.tentCycleMultiplier`,
  `Papers.arxiv_2111_08904.tentCycleMultiplier_def`,
  `Papers.arxiv_2111_08904.tentCycleMultiplier_apply`,
  `Papers.arxiv_2111_08904.abs_tentCycleMultiplier`,
  `Papers.arxiv_2111_08904.tentCycleMultiplier_eq_pow_or_neg_pow`,
  `Papers.arxiv_2111_08904.not_isLocallyAsymptoticallyStableCycle_of_one_lt_abs_deriv`,
  `Papers.arxiv_2111_08904.not_isLocallyAsymptoticallyStableCycle_of_neg_id_nhds`.
* `Papers.arxiv_2111_08904.tentControlArg`, `Papers.arxiv_2111_08904.tentControlArg_def`,
  `Papers.arxiv_2111_08904.tentControlArg_apply`,
  `Papers.arxiv_2111_08904.tentControlMap`, `Papers.arxiv_2111_08904.tentControlMap_def`,
  `Papers.arxiv_2111_08904.tentControlMap_apply`,
  `Papers.arxiv_2111_08904.tentControlMap_eq_predictiveControlMap_apply`,
  `Papers.arxiv_2111_08904.tentControlMap_eq_predictiveControlMap`,
  `Papers.arxiv_2111_08904.continuous_tentControlArg`,
  `Papers.arxiv_2111_08904.continuous_tentControlMap`,
  `Papers.arxiv_2111_08904.isCycle_tentControlMap`,
  `Papers.arxiv_2111_08904.hasDerivAt_iterate_genTentMap_of_isCycle`,
  `Papers.arxiv_2111_08904.hasDerivAt_tentControlMap_of_isCycle`,
  `Papers.arxiv_2111_08904.hasDerivAt_iterate_tentControlMap_of_isCycle`,
  `Papers.arxiv_2111_08904.tentControl_cycle_locallyAsymptoticallyStable_of_norm_lt_one`.
* `Papers.arxiv_2111_08904.posParamLower`, `Papers.arxiv_2111_08904.posParamLower_def`,
  `Papers.arxiv_2111_08904.posParamLower_apply`,
  `Papers.arxiv_2111_08904.posParamMid`, `Papers.arxiv_2111_08904.posParamMid_def`,
  `Papers.arxiv_2111_08904.posParamMid_apply`,
  `Papers.arxiv_2111_08904.posParamUpper`, `Papers.arxiv_2111_08904.posParamUpper_def`,
  `Papers.arxiv_2111_08904.posParamUpper_apply`,
  `Papers.arxiv_2111_08904.negParamLower`, `Papers.arxiv_2111_08904.negParamLower_def`,
  `Papers.arxiv_2111_08904.negParamLower_apply`,
  `Papers.arxiv_2111_08904.negParamMid`, `Papers.arxiv_2111_08904.negParamMid_def`,
  `Papers.arxiv_2111_08904.negParamMid_apply`,
  `Papers.arxiv_2111_08904.negParamUpper`, `Papers.arxiv_2111_08904.negParamUpper_def`,
  `Papers.arxiv_2111_08904.negParamUpper_apply`,
  `Papers.arxiv_2111_08904.one_lt_posParamLower`,
  `Papers.arxiv_2111_08904.posParamLower_lt_posParamMid`,
  `Papers.arxiv_2111_08904.posParamMid_lt_posParamUpper`,
  `Papers.arxiv_2111_08904.posParamUpper_le_five_halves`,
  `Papers.arxiv_2111_08904.posParamUpper_lt_five_halves`,
  `Papers.arxiv_2111_08904.half_le_negParamLower`,
  `Papers.arxiv_2111_08904.half_lt_negParamLower`,
  `Papers.arxiv_2111_08904.negParamLower_lt_negParamMid`,
  `Papers.arxiv_2111_08904.negParamMid_lt_negParamUpper`,
  `Papers.arxiv_2111_08904.negParamUpper_lt_one`,
  `Papers.arxiv_2111_08904.abs_pos_multiplier_lt_one_iff`,
  `Papers.arxiv_2111_08904.abs_neg_multiplier_lt_one_iff`,
  `Papers.arxiv_2111_08904.tentCycle_locallyAsymptoticallyStable_of_posParam`,
  `Papers.arxiv_2111_08904.tentCycle_locallyAsymptoticallyStable_of_negParam`.

## Source correspondence

Corresponds to `Tent.tex` (`arXiv:2111.08904`):
* Equation `\label{tent}`: `Papers.arxiv_2111_08904.genTentMap`,
  `Papers.arxiv_2111_08904.genTentMap_of_le_half`,
  `Papers.arxiv_2111_08904.genTentMap_of_gt_half`.
* Equation `\label{ceq}`: `Papers.arxiv_2111_08904.tentControlArg`,
  `Papers.arxiv_2111_08904.tentControlMap`,
  `Papers.arxiv_2111_08904.isCycle_tentControlMap`.
* Equations `\label{inp}` and `\label{inn}`:
  `Papers.arxiv_2111_08904.posParamLower`, `Papers.arxiv_2111_08904.posParamMid`,
  `Papers.arxiv_2111_08904.posParamUpper`, `Papers.arxiv_2111_08904.negParamLower`,
  `Papers.arxiv_2111_08904.negParamMid`, `Papers.arxiv_2111_08904.negParamUpper`,
  `Papers.arxiv_2111_08904.abs_pos_multiplier_lt_one_iff`,
  `Papers.arxiv_2111_08904.abs_neg_multiplier_lt_one_iff`.
* Claim `\label{l1}`:
  `Papers.arxiv_2111_08904.tentCycle_locallyAsymptoticallyStable_of_posParam`,
  `Papers.arxiv_2111_08904.tentCycle_locallyAsymptoticallyStable_of_negParam`.

## Formalization Notes

In `(\ref{inp})` and `(\ref{inn})`, the outer inequalities $< 5 / 2$ and $1 / 2 <$ attain
equality at the boundary case $H = 2$, $T = 1$, and hold strictly whenever $2 < H$ or $2 \le T$;
the inner parameter bounds characterizing $|\lambda| < 1$ hold for all $H \ge 2$ and $T \ge 1$.
-/

@[expose] public section

open Filter
open scoped Topology

namespace Papers.arxiv_2111_08904

/-! ### Section 1: Generalized tent map and cycle non-turning -/

section GeneralizedTentMap

/-- The **generalized tent map** $f(x) = H (1/2 - |x - 1/2|)$ on $\mathbb{R}$ with slope
parameter $H \in \mathbb{R}$. -/
noncomputable def genTentMap (H x : ℝ) : ℝ := H * (1 / 2 - |x - 1 / 2|)

/-- Definitional equality for `genTentMap`. -/
theorem genTentMap_def (H x : ℝ) : genTentMap H x = H * (1 / 2 - |x - 1 / 2|) := rfl

/-- Pointwise evaluation of `genTentMap`. -/
@[simp, grind =]
theorem genTentMap_apply (H x : ℝ) : genTentMap H x = H * (1 / 2 - |x - 1 / 2|) := rfl

/-- Pointwise identification of `genTentMap H` with `Dynamics.tentMapFamily H`. -/
theorem genTentMap_eq_tentMapFamily_apply (H x : ℝ) :
    genTentMap H x = Dynamics.tentMapFamily H x := by
  rw [genTentMap_apply, Dynamics.tentMapFamily_apply]
  rcases le_total x (1 / 2) with hx | hx
  · rw [abs_of_nonpos (by linarith), min_eq_left (by linarith)]
    ring
  · rw [abs_of_nonneg (by linarith), min_eq_right (by linarith)]
    ring

/-- Function-level identification of `genTentMap H` with `Dynamics.tentMapFamily H`. -/
theorem genTentMap_eq_tentMapFamily (H : ℝ) : genTentMap H = Dynamics.tentMapFamily H :=
  funext (genTentMap_eq_tentMapFamily_apply H)

/-- Left-branch formula for `genTentMap`: when $x \le 1/2$, $f(x) = H x$. -/
theorem genTentMap_of_le_half {H x : ℝ} (hx : x ≤ 1 / 2) : genTentMap H x = H * x := by
  rw [genTentMap_apply, abs_of_nonpos (by linarith)]
  ring

/-- Right-branch formula for `genTentMap`: when $1/2 \le x$, $f(x) = H (1 - x)$. -/
theorem genTentMap_of_half_le {H x : ℝ} (hx : 1 / 2 ≤ x) : genTentMap H x = H * (1 - x) := by
  rw [genTentMap_apply, abs_of_nonneg (by linarith)]
  ring

/-- Strict right-branch formula for `genTentMap`: when $1/2 < x$, $f(x) = H (1 - x)$. -/
theorem genTentMap_of_gt_half {H x : ℝ} (hx : 1 / 2 < x) : genTentMap H x = H * (1 - x) :=
  genTentMap_of_half_le hx.le

/-- Value of `genTentMap H` at $0$. -/
theorem genTentMap_zero (H : ℝ) : genTentMap H 0 = 0 := by
  rw [genTentMap_of_le_half (by norm_num), mul_zero]

/-- Value of `genTentMap H` at $1$. -/
theorem genTentMap_one (H : ℝ) : genTentMap H 1 = 0 := by
  rw [genTentMap_of_half_le (by norm_num), sub_self, mul_zero]

/-- Value of `genTentMap H` at the midpoint $1/2$. -/
theorem genTentMap_half (H : ℝ) : genTentMap H (1 / 2) = H / 2 := by
  rw [genTentMap_of_le_half le_rfl]
  ring

/-- Reflection symmetry of `genTentMap` across $1/2$: $f(1 - x) = f(x)$. -/
theorem genTentMap_one_sub (H x : ℝ) : genTentMap H (1 - x) = genTentMap H x := by
  rw [genTentMap_eq_tentMapFamily_apply, genTentMap_eq_tentMapFamily_apply,
    Dynamics.tentMapFamily_one_sub]

/-- Characterization of $0 \le f(x)$ for $0 < H$: $0 \le f(x) \iff 0 \le x \wedge x \le 1$. -/
theorem genTentMap_nonneg_iff {H x : ℝ} (hH : 0 < H) :
    0 ≤ genTentMap H x ↔ 0 ≤ x ∧ x ≤ 1 := by
  rw [genTentMap_apply, mul_nonneg_iff_of_pos_left hH, sub_nonneg, abs_le]
  constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨by linarith, by linarith⟩

/-- Characterization of $0 < f(x)$ for $0 < H$: $0 < f(x) \iff 0 < x \wedge x < 1$. -/
theorem genTentMap_pos_iff {H x : ℝ} (hH : 0 < H) :
    0 < genTentMap H x ↔ 0 < x ∧ x < 1 := by
  rw [genTentMap_apply, mul_pos_iff_of_pos_left hH, sub_pos, abs_lt]
  constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨by linarith, by linarith⟩

/-- Global peak bound $f(x) \le H / 2$ for $0 \le H$. -/
theorem genTentMap_le_half {H : ℝ} (hH : 0 ≤ H) (x : ℝ) : genTentMap H x ≤ H / 2 := by
  rw [genTentMap_apply]
  have hle : 1 / 2 - |x - 1 / 2| ≤ 1 / 2 := sub_le_self _ (abs_nonneg _)
  linarith [mul_le_mul_of_nonneg_left hle hH]

/-- Global left-linear upper bound $f(x) \le H x$ for $0 \le H$. -/
theorem genTentMap_le_mul {H : ℝ} (hH : 0 ≤ H) (x : ℝ) : genTentMap H x ≤ H * x := by
  rcases le_total x (1 / 2) with hx | hx
  · rw [genTentMap_of_le_half hx]
  · rw [genTentMap_of_half_le hx]
    exact mul_le_mul_of_nonneg_left (by linarith) hH

/-- Global right-linear upper bound $f(x) \le H (1 - x)$ for $0 \le H$. -/
theorem genTentMap_le_mul_one_sub {H : ℝ} (hH : 0 ≤ H) (x : ℝ) :
    genTentMap H x ≤ H * (1 - x) := by
  rcases le_total x (1 / 2) with hx | hx
  · rw [genTentMap_of_le_half hx]
    exact mul_le_mul_of_nonneg_left (by linarith) hH
  · rw [genTentMap_of_half_le hx]

/-- Iterated upper bound $f^p(x) \le H^p x$ for all $p \in \mathbb{N}$ when $0 \le H$. -/
theorem iterate_genTentMap_le_pow_mul {H : ℝ} (hH : 0 ≤ H) (x : ℝ) (p : ℕ) :
    (genTentMap H)^[p] x ≤ H ^ p * x := by
  induction p with
  | zero => simp
  | succ p ih =>
    rw [Function.iterate_succ_apply']
    calc genTentMap H ((genTentMap H)^[p] x)
        ≤ H * (genTentMap H)^[p] x := genTentMap_le_mul hH _
      _ ≤ H * (H ^ p * x) := mul_le_mul_of_nonneg_left ih hH
      _ = H ^ (p + 1) * x := by ring

/-- Iterated upper bound $f^p(x) \le H^p (1 - x)$ for all $p \ge 1$ when $0 \le H$. -/
theorem iterate_genTentMap_le_pow_mul_one_sub {H : ℝ} (hH : 0 ≤ H) (x : ℝ)
    {p : ℕ} (hp : 1 ≤ p) :
    (genTentMap H)^[p] x ≤ H ^ p * (1 - x) := by
  obtain ⟨q, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : p ≠ 0)
  rw [Function.iterate_succ_apply]
  calc (genTentMap H)^[q] (genTentMap H x)
      ≤ H ^ q * genTentMap H x := iterate_genTentMap_le_pow_mul hH _ q
    _ ≤ H ^ q * (H * (1 - x)) :=
        mul_le_mul_of_nonneg_left (genTentMap_le_mul_one_sub hH x) (pow_nonneg hH q)
    _ = H ^ (q + 1) * (1 - x) := by ring

/-- Global Lipschitz bound $|f(x) - f(y)| \le H |x - y|$ for $0 \le H$. -/
theorem abs_genTentMap_sub_le {H : ℝ} (hH : 0 ≤ H) (x y : ℝ) :
    |genTentMap H x - genTentMap H y| ≤ H * |x - y| := by
  have hdiff : genTentMap H x - genTentMap H y = H * (|y - 1 / 2| - |x - 1 / 2|) := by
    rw [genTentMap_apply, genTentMap_apply]
    ring
  rw [hdiff, abs_mul, abs_of_nonneg hH]
  refine mul_le_mul_of_nonneg_left ?_ hH
  have htri := abs_abs_sub_abs_le_abs_sub (y - 1 / 2) (x - 1 / 2)
  have hsub : y - 1 / 2 - (x - 1 / 2) = -(x - y) := by ring
  rwa [hsub, abs_neg] at htri

/-- Iterated Lipschitz bound $|f^n(x) - f^n(y)| \le H^n |x - y|$ for $0 \le H$. -/
theorem abs_iterate_genTentMap_sub_le {H : ℝ} (hH : 0 ≤ H) (x y : ℝ) (n : ℕ) :
    |(genTentMap H)^[n] x - (genTentMap H)^[n] y| ≤ H ^ n * |x - y| := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    calc |genTentMap H ((genTentMap H)^[n] x) - genTentMap H ((genTentMap H)^[n] y)|
        ≤ H * |(genTentMap H)^[n] x - (genTentMap H)^[n] y| := abs_genTentMap_sub_le hH _ _
      _ ≤ H * (H ^ n * |x - y|) := mul_le_mul_of_nonneg_left ih hH
      _ = H ^ (n + 1) * |x - y| := by ring

/-- Continuity of `genTentMap H` on $\mathbb{R}$. -/
theorem continuous_genTentMap (H : ℝ) : Continuous (genTentMap H) := by
  rw [genTentMap_eq_tentMapFamily]
  exact Dynamics.continuous_tentMapFamily H

/-- Exact formula for iterates on $(-\infty, 0]$: when $0 \le H$ and $x \le 0$,
$f^n(x) = H^n x$ for all $n \in \mathbb{N}$. -/
theorem iterate_genTentMap_of_nonpos {H x : ℝ} (hH : 0 ≤ H) (hx : x ≤ 0) (n : ℕ) :
    (genTentMap H)^[n] x = H ^ n * x := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hle : (genTentMap H)^[n] x ≤ 1 / 2 := by
      rw [ih]
      exact (mul_nonpos_of_nonneg_of_nonpos (pow_nonneg hH n) hx).trans (by norm_num)
    rw [Function.iterate_succ_apply', genTentMap_of_le_half hle, ih, pow_succ']
    ring

/-- Exact formula for iterates on $[1, \infty)$: when $0 \le H$ and $1 \le x$,
$f^n(x) = H^n (1 - x)$ for all $n \ge 1$. -/
theorem iterate_genTentMap_of_ge_one {H x : ℝ} (hH : 0 ≤ H) (hx : 1 ≤ x)
    {n : ℕ} (hn : 1 ≤ n) :
    (genTentMap H)^[n] x = H ^ n * (1 - x) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  have h1 : genTentMap H x = H * (1 - x) := genTentMap_of_half_le (by linarith)
  have h1_nonpos : genTentMap H x ≤ 0 := by
    rw [h1]
    exact mul_nonpos_of_nonneg_of_nonpos hH (by linarith)
  rw [Function.iterate_succ_apply, iterate_genTentMap_of_nonpos hH h1_nonpos m, h1, pow_succ']
  ring

/-- Fixed points of `genTentMap H` for $H \ge 2$: $f(x) = x \iff x = 0 \vee x = H / (H + 1)$. -/
theorem isFixedPt_genTentMap_iff {H : ℝ} (hH : 2 ≤ H) (x : ℝ) :
    genTentMap H x = x ↔ x = 0 ∨ x = H / (H + 1) := by
  have hH1_pos : 0 < H + 1 := by linarith
  rcases le_total x (1 / 2) with hx | hx
  · rw [genTentMap_of_le_half hx]
    constructor
    · intro hfx
      have hmul : (H - 1) * x = 0 := by linarith
      have hne : H - 1 ≠ 0 := by linarith
      exact Or.inl ((mul_eq_zero.mp hmul).resolve_left hne)
    · rintro (rfl | rfl)
      · ring
      · rw [div_le_iff₀ hH1_pos] at hx
        linarith
  · rw [genTentMap_of_half_le hx]
    constructor
    · intro hfx
      refine Or.inr (eq_div_of_mul_eq hH1_pos.ne' ?_)
      linarith
    · rintro (rfl | rfl)
      · linarith
      · field_simp [hH1_pos.ne']
        ring

/-- Every point of a cycle of `genTentMap H` for $H \ge 2$ avoids the turning point $1/2$. -/
theorem isCycle_genTentMap_ne_half {H : ℝ} (hH : 2 ≤ H) {T : ℕ} {η : Fin T → ℝ}
    (hcyc : IsCycle (genTentMap H) T η) (k : Fin T) : η k ≠ 1 / 2 := by
  intro hk
  have hper : (genTentMap H)^[T] (1 / 2) = 1 / 2 := by
    have hp := hcyc.isPeriodicPt k
    rwa [Function.IsPeriodicPt, Function.IsFixedPt, hk] at hp
  rcases eq_or_lt_of_le (Nat.succ_le_of_lt hcyc.pos) with hT1 | hT2
  · rw [← hT1, Function.iterate_one, genTentMap_half] at hper
    linarith
  · obtain ⟨m, rfl⟩ : ∃ m : ℕ, T = m + 2 := ⟨T - 2, by omega⟩
    have hm1 : 1 ≤ m + 1 := by omega
    rw [Function.iterate_succ_apply, genTentMap_half,
      iterate_genTentMap_of_ge_one (by linarith) (by linarith) hm1] at hper
    have hnonpos : H ^ (m + 1) * (1 - H / 2) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (pow_nonneg (by linarith) _) (by linarith)
    linarith

end GeneralizedTentMap

/-! ### Section 2: Local derivatives, cycle multipliers, and instability criteria -/

section TentDerivativesAndMultipliers

/-- One-sided branch slope of `genTentMap H`:
$H$ on $(-\infty, 1/2)$ and $-H$ on $[1/2, \infty)$. -/
noncomputable def tentBranchSlope (H x : ℝ) : ℝ := if x < 1 / 2 then H else -H

/-- Definitional equality for `tentBranchSlope`. -/
theorem tentBranchSlope_def (H x : ℝ) :
    tentBranchSlope H x = if x < 1 / 2 then H else -H := rfl

/-- Pointwise evaluation of `tentBranchSlope`. -/
@[simp, grind =]
theorem tentBranchSlope_apply (H x : ℝ) :
    tentBranchSlope H x = if x < 1 / 2 then H else -H := rfl

/-- Left-branch evaluation of `tentBranchSlope`. -/
theorem tentBranchSlope_of_lt_half {H x : ℝ} (hx : x < 1 / 2) :
    tentBranchSlope H x = H := by
  rw [tentBranchSlope_apply]
  split_ifs
  rfl

/-- Right-branch evaluation of `tentBranchSlope`. -/
theorem tentBranchSlope_of_half_lt {H x : ℝ} (hx : 1 / 2 < x) :
    tentBranchSlope H x = -H := by
  rw [tentBranchSlope_apply]
  split_ifs with h
  · linarith
  · rfl

/-- Absolute value of `tentBranchSlope` when $0 \le H$. -/
theorem abs_tentBranchSlope {H : ℝ} (hH : 0 ≤ H) (x : ℝ) :
    |tentBranchSlope H x| = H := by
  rw [tentBranchSlope_apply]
  split_ifs
  · exact abs_of_nonneg hH
  · rw [abs_neg, abs_of_nonneg hH]

/-- Differentiability of `genTentMap H` at any $x \neq 1/2$, with derivative
`tentBranchSlope H x`. -/
theorem hasDerivAt_genTentMap_of_ne_half {H x : ℝ} (hx : x ≠ 1 / 2) :
    HasDerivAt (genTentMap H) (tentBranchSlope H x) x := by
  rcases lt_or_gt_of_ne hx with hxlt | hxgt
  · rw [tentBranchSlope_of_lt_half hxlt]
    have hd : HasDerivAt (fun y : ℝ ↦ H * y) H x := by
      simpa using (hasDerivAt_id x).const_mul H
    refine hd.congr_of_eventuallyEq ?_
    filter_upwards [Iio_mem_nhds hxlt] with y hy
    exact genTentMap_of_le_half hy.le
  · rw [tentBranchSlope_of_half_lt hxgt]
    have hd : HasDerivAt (fun y : ℝ ↦ H * (1 - y)) (-H) x := by
      simpa using ((hasDerivAt_const x (1 : ℝ)).sub (hasDerivAt_id x)).const_mul H
    refine hd.congr_of_eventuallyEq ?_
    filter_upwards [Ioi_mem_nhds hxgt] with y hy
    exact genTentMap_of_half_le hy.le

/-- Cycle multiplier $\mu = \prod_{k=0}^{T-1} f'(\eta_k)$ along a $T$-point sequence `η`. -/
noncomputable def tentCycleMultiplier (H : ℝ) {T : ℕ} (η : Fin T → ℝ) : ℝ :=
  ∏ k : Fin T, tentBranchSlope H (η k)

/-- Definitional equality for `tentCycleMultiplier`. -/
theorem tentCycleMultiplier_def (H : ℝ) {T : ℕ} (η : Fin T → ℝ) :
    tentCycleMultiplier H η = ∏ k : Fin T, tentBranchSlope H (η k) := rfl

/-- Pointwise evaluation of `tentCycleMultiplier`. -/
@[simp, grind =]
theorem tentCycleMultiplier_apply (H : ℝ) {T : ℕ} (η : Fin T → ℝ) :
    tentCycleMultiplier H η = ∏ k : Fin T, tentBranchSlope H (η k) := rfl

/-- Modulus of `tentCycleMultiplier` when $0 \le H$: $|\mu| = H^T$. -/
theorem abs_tentCycleMultiplier {H : ℝ} (hH : 0 ≤ H) {T : ℕ} (η : Fin T → ℝ) :
    |tentCycleMultiplier H η| = H ^ T := by
  rw [tentCycleMultiplier_apply, Finset.abs_prod]
  simp_rw [abs_tentBranchSlope hH]
  simp

/-- Sign dichotomy for `tentCycleMultiplier`: $\mu = H^T$ or $\mu = -H^T$. -/
theorem tentCycleMultiplier_eq_pow_or_neg_pow (H : ℝ) {T : ℕ} (η : Fin T → ℝ) :
    tentCycleMultiplier H η = H ^ T ∨ tentCycleMultiplier H η = -(H ^ T) := by
  induction T with
  | zero => simp [tentCycleMultiplier_apply]
  | succ T ih =>
    rw [tentCycleMultiplier_apply, Fin.prod_univ_succ]
    rcases ih (fun k ↦ η k.succ) with h | h <;>
      rw [tentCycleMultiplier_apply] at h <;> rw [h] <;>
      rw [tentBranchSlope_apply] <;> split_ifs <;>
      [left; right; right; left] <;> ring

/-- Local instability criterion for a $T$-cycle of $F : \mathbb{R} \to \mathbb{R}$ when
$|(F^T)'(\eta_0)| > 1$. -/
theorem not_isLocallyAsymptoticallyStableCycle_of_one_lt_abs_deriv
    {F : ℝ → ℝ} {T : ℕ} {η : Fin T → ℝ} (hcyc : IsCycle F T η) {lam : ℝ}
    (hderiv : HasDerivAt (F^[T]) lam (η ⟨0, hcyc.pos⟩)) (hlam : 1 < |lam|) :
    ¬ IsLocallyAsymptoticallyStableCycle F T η := by
  intro hstab
  set p : ℝ := η ⟨0, hcyc.pos⟩
  have hpt := hstab.isDiscreteLocallyAsymptoticallyStable_iterate ⟨0, hcyc.pos⟩
  rw [Dynamics.isDiscreteLocallyAsymptoticallyStable_iff_dist] at hpt
  obtain ⟨hlyap, _⟩ := hpt
  let ε : ℝ := (|lam| - 1) / 2
  have hε : 0 < ε := div_pos (sub_pos.mpr hlam) zero_lt_two
  obtain ⟨δ₀, hδ₀, hrem⟩ := Metric.eventually_nhds_iff.mp (hderiv.isLittleO.bound hε)
  let c : ℝ := (|lam| + 1) / 2
  have hc : 1 < c := by dsimp only [c]; linarith
  have hstep : ∀ x : ℝ, |x - p| < δ₀ → c * |x - p| ≤ |F^[T] x - p| := by
    intro x hx
    have hx_rem : |F^[T] x - p - lam * (x - p)| ≤ ε * |x - p| := by
      have h1 := hrem (by simpa [Real.dist_eq] using hx)
      rw [hcyc.isPeriodicPt ⟨0, hcyc.pos⟩] at h1
      simpa [Real.norm_eq_abs, smul_eq_mul, mul_comm] using h1
    have htri : |lam| * |x - p| - |F^[T] x - p| ≤ |F^[T] x - p - lam * (x - p)| := by
      rw [← abs_mul, abs_sub_comm (F^[T] x - p) (lam * (x - p))]
      exact abs_sub_abs_le_abs_sub (lam * (x - p)) (F^[T] x - p)
    dsimp only [c, ε] at *
    linarith
  obtain ⟨δ₁, hδ₁, hstay⟩ := hlyap δ₀ hδ₀
  have hmin_pos : 0 < min δ₀ δ₁ / 2 := div_pos (lt_min hδ₀ hδ₁) zero_lt_two
  let x₀ : ℝ := p + min δ₀ δ₁ / 2
  have hx₀_pos : 0 < |x₀ - p| := by
    simp only [x₀, add_sub_cancel_left]
    exact abs_pos.mpr hmin_pos.ne'
  have hx₀_lt : |x₀ - p| < δ₁ := by
    simp only [x₀, add_sub_cancel_left, abs_of_pos hmin_pos]
    linarith [min_le_right δ₀ δ₁]
  have hm_lt : ∀ m : ℕ, |(F^[T])^[m] x₀ - p| < δ₀ := fun m ↦ by
    simpa [Real.dist_eq] using hstay x₀ (by simpa [Real.dist_eq] using hx₀_lt) m
  have hgrow : ∀ m : ℕ, c ^ m * |x₀ - p| ≤ |(F^[T])^[m] x₀ - p| := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Function.iterate_succ_apply']
      calc c ^ (m + 1) * |x₀ - p|
          = c * (c ^ m * |x₀ - p|) := by ring
        _ ≤ c * |(F^[T])^[m] x₀ - p| := mul_le_mul_of_nonneg_left ih (by positivity)
        _ ≤ |F^[T] ((F^[T])^[m] x₀) - p| := hstep ((F^[T])^[m] x₀) (hm_lt m)
  obtain ⟨N, hN⟩ :=
    tendsto_atTop_atTop.mp (tendsto_pow_atTop_atTop_of_one_lt hc) (δ₀ / |x₀ - p|)
  have hN_mul : δ₀ ≤ c ^ N * |x₀ - p| := (div_le_iff₀ hx₀_pos).mp (hN N le_rfl)
  linarith [hgrow N, hm_lt N]

/-- Local instability criterion for a $T$-cycle of $F : \mathbb{R} \to \mathbb{R}$ when
$F^T(x) = 2 \eta_0 - x$ on a neighborhood of $\eta_0$. -/
theorem not_isLocallyAsymptoticallyStableCycle_of_neg_id_nhds
    {F : ℝ → ℝ} {T : ℕ} {η : Fin T → ℝ} (hcyc : IsCycle F T η)
    (hloc : ∃ r > 0, ∀ x : ℝ, |x - η ⟨0, hcyc.pos⟩| < r →
      F^[T] x = 2 * η ⟨0, hcyc.pos⟩ - x) :
    ¬ IsLocallyAsymptoticallyStableCycle F T η := by
  intro hstab
  obtain ⟨r₀, hr₀, hneg⟩ := hloc
  set p : ℝ := η ⟨0, hcyc.pos⟩
  have hpt := hstab.isDiscreteLocallyAsymptoticallyStable_iterate ⟨0, hcyc.pos⟩
  rw [Dynamics.isDiscreteLocallyAsymptoticallyStable_iff_dist] at hpt
  obtain ⟨_, r₁, hr₁, hattr⟩ := hpt
  have hx₀_pos : 0 < min r₀ r₁ / 2 := div_pos (lt_min hr₀ hr₁) zero_lt_two
  let x₀ : ℝ := p + min r₀ r₁ / 2
  have hx₀_r₀ : |x₀ - p| < r₀ := by
    simp only [x₀, add_sub_cancel_left, abs_of_pos hx₀_pos]
    linarith [min_le_left r₀ r₁]
  have hx₀_r₁ : dist x₀ p < r₁ := by
    simp only [Real.dist_eq, x₀, add_sub_cancel_left, abs_of_pos hx₀_pos]
    linarith [min_le_right r₀ r₁]
  have horb : ∀ m : ℕ, |(F^[T])^[m] x₀ - p| = |x₀ - p| := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Function.iterate_succ_apply', hneg ((F^[T])^[m] x₀) (ih ▸ hx₀_r₀)]
      have hsub : 2 * p - (F^[T])^[m] x₀ - p = -((F^[T])^[m] x₀ - p) := by ring
      rw [hsub, abs_neg, ih]
  have hconst : Tendsto (fun _ : ℕ ↦ min r₀ r₁ / 2) atTop (𝓝 0) := by
    refine (hattr x₀ hx₀_r₁).congr fun m ↦ ?_
    rw [Real.dist_eq, horb m]
    simp only [x₀, add_sub_cancel_left]
    exact abs_of_pos hx₀_pos
  have hzero : min r₀ r₁ / 2 = 0 := tendsto_const_nhds_iff.mp hconst
  linarith

end TentDerivativesAndMultipliers

/-! ### Section 3: Two-term predictive control system for the tent map -/

section TwoTermControlSystem

/-- Auxiliary linear combination $\zeta(x) = \vartheta x + (1 - \vartheta) f^T(x)$ appearing in
the two-term predictive control system for `genTentMap H`. -/
noncomputable def tentControlArg (H : ℝ) (T : ℕ) (ϑ x : ℝ) : ℝ :=
  ϑ * x + (1 - ϑ) * (genTentMap H)^[T] x

/-- Definitional equality for `tentControlArg`. -/
theorem tentControlArg_def (H : ℝ) (T : ℕ) (ϑ x : ℝ) :
    tentControlArg H T ϑ x = ϑ * x + (1 - ϑ) * (genTentMap H)^[T] x := rfl

/-- Pointwise evaluation of `tentControlArg`. -/
@[simp, grind =]
theorem tentControlArg_apply (H : ℝ) (T : ℕ) (ϑ x : ℝ) :
    tentControlArg H T ϑ x = ϑ * x + (1 - ϑ) * (genTentMap H)^[T] x := rfl

/-- Two-term predictive control map $F(x) = f(\vartheta x + (1 - \vartheta) f^T(x))$ for the
generalized tent map `genTentMap H`. -/
noncomputable def tentControlMap (H : ℝ) (T : ℕ) (ϑ x : ℝ) : ℝ :=
  genTentMap H (tentControlArg H T ϑ x)

/-- Definitional equality for `tentControlMap`. -/
theorem tentControlMap_def (H : ℝ) (T : ℕ) (ϑ x : ℝ) :
    tentControlMap H T ϑ x = genTentMap H (tentControlArg H T ϑ x) := rfl

/-- Pointwise evaluation of `tentControlMap`. -/
@[simp, grind =]
theorem tentControlMap_apply (H : ℝ) (T : ℕ) (ϑ x : ℝ) :
    tentControlMap H T ϑ x = genTentMap H (tentControlArg H T ϑ x) := rfl

/-- Pointwise bridge identifying `tentControlMap H T ϑ` with `predictiveControlMap` at horizon $2$
and weights `![ϑ, 1 - ϑ]`. -/
theorem tentControlMap_eq_predictiveControlMap_apply (H : ℝ) (T : ℕ) (ϑ x : ℝ) :
    tentControlMap H T ϑ x = predictiveControlMap (genTentMap H) T 2 ![ϑ, 1 - ϑ] x := by
  rw [tentControlMap_apply, tentControlArg_apply, predictiveControlMap_apply, Fin.sum_univ_two]
  simp

/-- Function-level bridge identifying `tentControlMap H T ϑ` with `predictiveControlMap` at
horizon $2$ and weights `![ϑ, 1 - ϑ]`. -/
theorem tentControlMap_eq_predictiveControlMap (H : ℝ) (T : ℕ) (ϑ : ℝ) :
    tentControlMap H T ϑ = predictiveControlMap (genTentMap H) T 2 ![ϑ, 1 - ϑ] :=
  funext (tentControlMap_eq_predictiveControlMap_apply H T ϑ)

/-- Continuity of `tentControlArg H T ϑ` on $\mathbb{R}$. -/
theorem continuous_tentControlArg (H : ℝ) (T : ℕ) (ϑ : ℝ) :
    Continuous (tentControlArg H T ϑ) := by
  change Continuous (fun x ↦ ϑ * x + (1 - ϑ) * (genTentMap H)^[T] x)
  exact (continuous_const.mul continuous_id).add
    (continuous_const.mul ((continuous_genTentMap H).iterate T))

/-- Continuity of `tentControlMap H T ϑ` on $\mathbb{R}$. -/
theorem continuous_tentControlMap (H : ℝ) (T : ℕ) (ϑ : ℝ) :
    Continuous (tentControlMap H T ϑ) := by
  change Continuous (fun x ↦ genTentMap H (tentControlArg H T ϑ x))
  exact (continuous_genTentMap H).comp (continuous_tentControlArg H T ϑ)

/-- Every $T$-cycle of `genTentMap H` is also a $T$-cycle of `tentControlMap H T ϑ`. -/
theorem isCycle_tentControlMap {H : ℝ} {T : ℕ} {η : Fin T → ℝ}
    (hcyc : IsCycle (genTentMap H) T η) (ϑ : ℝ) :
    IsCycle (tentControlMap H T ϑ) T η := by
  rw [tentControlMap_eq_predictiveControlMap]
  refine isCycle_predictiveControlMap hcyc ?_
  simp [Fin.sum_univ_two]

private def shiftFin (T : ℕ) (hT : 0 < T) (k : Fin T) : Fin T ≃ Fin T where
  toFun i := ⟨(k.1 + i.1) % T, Nat.mod_lt _ hT⟩
  invFun j := ⟨(T - k.1 + j.1) % T, Nat.mod_lt _ hT⟩
  left_inv i := Fin.ext (by
    dsimp only
    have hk : k.1 < T := k.isLt
    have hi : i.1 < T := i.isLt
    have hsum : T - k.1 + (k.1 + i.1) = T + i.1 := by omega
    rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, hsum, Nat.add_mod, Nat.mod_self, zero_add,
      Nat.mod_mod, Nat.mod_eq_of_lt hi])
  right_inv j := Fin.ext (by
    dsimp only
    have hk : k.1 < T := k.isLt
    have hj : j.1 < T := j.isLt
    have hsum : k.1 + (T - k.1 + j.1) = T + j.1 := by omega
    rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, hsum, Nat.add_mod, Nat.mod_self, zero_add,
      Nat.mod_mod, Nat.mod_eq_of_lt hj])

private lemma hasDerivAt_iterate_of_isCycle {f : ℝ → ℝ} {T : ℕ} {η : Fin T → ℝ}
    (hcyc : IsCycle f T η) {d : Fin T → ℝ}
    (hderiv : ∀ j : Fin T, HasDerivAt f (d j) (η j)) (k : Fin T) :
    HasDerivAt (f^[T]) (∏ j : Fin T, d j) (η k) := by
  have hstep : ∀ n : ℕ,
      HasDerivAt (f^[n])
        (∏ i : Fin n, d ⟨(k.1 + i.1) % T, Nat.mod_lt _ hcyc.pos⟩) (η k) := by
    intro n
    induction n with
    | zero =>
      simp only [Function.iterate_zero, Finset.univ_eq_empty, Finset.prod_empty]
      exact hasDerivAt_id (η k)
    | succ n ih =>
      have hcomp : f^[n + 1] = f ∘ f^[n] := funext fun x ↦ Function.iterate_succ_apply' f n x
      rw [hcomp, Fin.prod_univ_castSucc]
      have hf : HasDerivAt f (d ⟨(k.1 + n) % T, Nat.mod_lt _ hcyc.pos⟩) (f^[n] (η k)) := by
        rw [hcyc.iterate_eq n k]
        exact hderiv _
      have hd := hf.comp (η k) ih
      rwa [mul_comm] at hd
  have hprod :
      (∏ i : Fin T, d ⟨(k.1 + i.1) % T, Nat.mod_lt _ hcyc.pos⟩) = ∏ j : Fin T, d j :=
    Fintype.prod_equiv (shiftFin T hcyc.pos k)
      (fun i : Fin T ↦ d ⟨(k.1 + i.1) % T, Nat.mod_lt _ hcyc.pos⟩) d (fun _ ↦ rfl)
  simpa only [hprod] using hstep T

/-- Chain-rule derivative of `(genTentMap H)^[T]` along a $T$-cycle `η` when $H \ge 2$. -/
theorem hasDerivAt_iterate_genTentMap_of_isCycle {H : ℝ} (hH : 2 ≤ H) {T : ℕ} {η : Fin T → ℝ}
    (hcyc : IsCycle (genTentMap H) T η) (k : Fin T) :
    HasDerivAt ((genTentMap H)^[T]) (tentCycleMultiplier H η) (η k) := by
  rw [tentCycleMultiplier_apply]
  exact hasDerivAt_iterate_of_isCycle hcyc
    (fun j ↦ hasDerivAt_genTentMap_of_ne_half (isCycle_genTentMap_ne_half hH hcyc j)) k

/-- Derivative of `tentControlMap H T ϑ` at a cycle point $\eta_k$ when $H \ge 2$:
$F'(\eta_k) = f'(\eta_k) (\vartheta + (1 - \vartheta) \mu)$. -/
theorem hasDerivAt_tentControlMap_of_isCycle {H : ℝ} (hH : 2 ≤ H) {T : ℕ} {η : Fin T → ℝ}
    (hcyc : IsCycle (genTentMap H) T η) (ϑ : ℝ) (k : Fin T) :
    HasDerivAt (tentControlMap H T ϑ)
      (tentBranchSlope H (η k) * (ϑ + (1 - ϑ) * tentCycleMultiplier H η)) (η k) := by
  have harg_deriv : HasDerivAt (tentControlArg H T ϑ)
      (ϑ + (1 - ϑ) * tentCycleMultiplier H η) (η k) := by
    have h1 := (hasDerivAt_id (η k)).const_mul ϑ
    have h2 := (hasDerivAt_iterate_genTentMap_of_isCycle hH hcyc k).const_mul (1 - ϑ)
    have hsum : HasDerivAt (tentControlArg H T ϑ)
        (ϑ * 1 + (1 - ϑ) * tentCycleMultiplier H η) (η k) := h1.add h2
    simpa only [mul_one] using hsum
  have harg_val : tentControlArg H T ϑ (η k) = η k := by
    have hper : (genTentMap H)^[T] (η k) = η k := hcyc.isPeriodicPt k
    rw [tentControlArg_apply, hper]
    ring
  have hf_deriv : HasDerivAt (genTentMap H) (tentBranchSlope H (η k))
      (tentControlArg H T ϑ (η k)) := by
    rw [harg_val]
    exact hasDerivAt_genTentMap_of_ne_half (isCycle_genTentMap_ne_half hH hcyc k)
  exact hf_deriv.comp (η k) harg_deriv

/-- Period-$T$ iterate derivative of `tentControlMap H T ϑ` at a cycle point $\eta_k$ when
$H \ge 2$: $(F^T)'(\eta_k) = \mu (\vartheta + (1 - \vartheta) \mu)^T$. -/
theorem hasDerivAt_iterate_tentControlMap_of_isCycle {H : ℝ} (hH : 2 ≤ H) {T : ℕ}
    {η : Fin T → ℝ} (hcyc : IsCycle (genTentMap H) T η) (ϑ : ℝ) (k : Fin T) :
    HasDerivAt ((tentControlMap H T ϑ)^[T])
      (tentCycleMultiplier H η * (ϑ + (1 - ϑ) * tentCycleMultiplier H η) ^ T) (η k) := by
  have hcycF := isCycle_tentControlMap hcyc ϑ
  have hprod := hasDerivAt_iterate_of_isCycle hcycF
    (fun j ↦ hasDerivAt_tentControlMap_of_isCycle hH hcyc ϑ j) k
  have hmul :
      (∏ j : Fin T, tentBranchSlope H (η j) * (ϑ + (1 - ϑ) * tentCycleMultiplier H η)) =
        tentCycleMultiplier H η * (ϑ + (1 - ϑ) * tentCycleMultiplier H η) ^ T := by
    rw [Finset.prod_mul_distrib, ← tentCycleMultiplier_apply, Finset.prod_const, Finset.card_fin]
  rwa [hmul] at hprod

private noncomputable def realToFinOne : ℝ ≃L[ℝ] (Fin 1 → ℝ) where
  toFun x _ := x
  invFun v := v 0
  left_inv _ := rfl
  right_inv v := funext fun i ↦ by rw [Fin.eq_zero i]
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  continuous_toFun := continuous_pi fun _ ↦ continuous_id
  continuous_invFun := continuous_apply 0

@[simp]
private lemma realToFinOne_apply (x : ℝ) (i : Fin 1) : realToFinOne x i = x := rfl

@[simp]
private lemma realToFinOne_symm_apply (v : Fin 1 → ℝ) : realToFinOne.symm v = v 0 := rfl

private lemma isDiscreteLocallyAsymptoticallyStable_of_hasDerivAt {g : ℝ → ℝ}
    {xstar lam : ℝ} (hfix : g xstar = xstar) (hderiv : HasDerivAt g lam xstar)
    (hlam : |lam| < 1) :
    Dynamics.IsDiscreteLocallyAsymptoticallyStable g xstar := by
  let e : ℝ ≃L[ℝ] (Fin 1 → ℝ) := realToFinOne
  let G : (Fin 1 → ℝ) → (Fin 1 → ℝ) := fun v _ ↦ g (v 0)
  have hconj : Function.Semiconj e g G := fun _ ↦ rfl
  have hGfix : G (e xstar) = e xstar := funext fun _ ↦ hfix
  let J : Matrix (Fin 1) (Fin 1) ℝ := lam • (1 : Matrix (Fin 1) (Fin 1) ℝ)
  have hGderiv :
      HasFDerivAt G (Matrix.mulVecLin J).toContinuousLinearMap (e xstar) := by
    have hcomp : G = e ∘ g ∘ e.symm := by
      ext v i
      rfl
    have hd := e.hasFDerivAt.comp (e xstar)
      (hderiv.hasFDerivAt.comp (e xstar) e.symm.hasFDerivAt)
    have hlin : e.toContinuousLinearMap.comp
        ((ContinuousLinearMap.toSpanSingleton ℝ lam).comp
          e.symm.toContinuousLinearMap) =
        (Matrix.mulVecLin J).toContinuousLinearMap := by
      ext v i
      simp [e, J, Fin.eq_zero i, mul_comm]
    rw [hcomp, ← hlin]
    exact hd
  have hSchur : J.IsSchurStable := Matrix.isSchurStable_smul_one hlam
  have hGstab := Dynamics.isDiscreteLocallyAsymptoticallyStable_of_hasFDerivAt_of_isSchurStable
    hGfix hGderiv (fun _ ↦ rfl) hSchur
  exact (Dynamics.isDiscreteLocallyAsymptoticallyStable_homeomorph_iff e.toHomeomorph hconj).mp
    hGstab

/-- **Local asymptotic stability of a $T$-cycle for the two-term tent control map**:
if $H \ge 2$, `η` is a $T$-cycle of `genTentMap H`, and the controlled cycle multiplier satisfies
$\|\mu (\vartheta + (1 - \vartheta)\mu)^T\| < 1$, then `η` is locally asymptotically stable for
`tentControlMap H T ϑ`. -/
theorem tentControl_cycle_locallyAsymptoticallyStable_of_norm_lt_one
    {H : ℝ} (hH : 2 ≤ H) {T : ℕ} {η : Fin T → ℝ}
    (hcyc : IsCycle (genTentMap H) T η) {ϑ : ℝ}
    (hnorm : ‖tentCycleMultiplier H η * (ϑ + (1 - ϑ) * tentCycleMultiplier H η) ^ T‖ < 1) :
    IsLocallyAsymptoticallyStableCycle (tentControlMap H T ϑ) T η := by
  have hcycF := isCycle_tentControlMap hcyc ϑ
  have hcontF : ∀ k : Fin T, ContinuousAt (tentControlMap H T ϑ) (η k) :=
    fun k ↦ (continuous_tentControlMap H T ϑ).continuousAt
  refine isLocallyAsymptoticallyStableCycle_of_forall_continuousAt_iterate hcycF hcontF fun k ↦ ?_
  have habs : |tentCycleMultiplier H η * (ϑ + (1 - ϑ) * tentCycleMultiplier H η) ^ T| < 1 := by
    rwa [← Real.norm_eq_abs]
  exact isDiscreteLocallyAsymptoticallyStable_of_hasDerivAt (hcycF.isPeriodicPt k)
    (hasDerivAt_iterate_tentControlMap_of_isCycle hH hcyc ϑ k) habs

end TwoTermControlSystem

/-! ### Section 4: Stability parameter intervals and cycle stabilization -/

section StabilityParameterIntervals

/-- Lower endpoint $(H^T - 1/H)/(H^T - 1)$ of the stabilization parameter interval for cycles with
positive multiplier. -/
noncomputable def posParamLower (H : ℝ) (T : ℕ) : ℝ := (H ^ T - 1 / H) / (H ^ T - 1)

/-- Definitional equality for `posParamLower`. -/
theorem posParamLower_def (H : ℝ) (T : ℕ) :
    posParamLower H T = (H ^ T - 1 / H) / (H ^ T - 1) := rfl

/-- Pointwise evaluation of `posParamLower`. -/
@[simp, grind =]
theorem posParamLower_apply (H : ℝ) (T : ℕ) :
    posParamLower H T = (H ^ T - 1 / H) / (H ^ T - 1) := rfl

/-- Midpoint $H^T / (H^T - 1)$ of the stabilization parameter interval for cycles with positive
multiplier. -/
noncomputable def posParamMid (H : ℝ) (T : ℕ) : ℝ := H ^ T / (H ^ T - 1)

/-- Definitional equality for `posParamMid`. -/
theorem posParamMid_def (H : ℝ) (T : ℕ) :
    posParamMid H T = H ^ T / (H ^ T - 1) := rfl

/-- Pointwise evaluation of `posParamMid`. -/
@[simp, grind =]
theorem posParamMid_apply (H : ℝ) (T : ℕ) :
    posParamMid H T = H ^ T / (H ^ T - 1) := rfl

/-- Upper endpoint $(H^T + 1/H)/(H^T - 1)$ of the stabilization parameter interval for cycles with
positive multiplier. -/
noncomputable def posParamUpper (H : ℝ) (T : ℕ) : ℝ := (H ^ T + 1 / H) / (H ^ T - 1)

/-- Definitional equality for `posParamUpper`. -/
theorem posParamUpper_def (H : ℝ) (T : ℕ) :
    posParamUpper H T = (H ^ T + 1 / H) / (H ^ T - 1) := rfl

/-- Pointwise evaluation of `posParamUpper`. -/
@[simp, grind =]
theorem posParamUpper_apply (H : ℝ) (T : ℕ) :
    posParamUpper H T = (H ^ T + 1 / H) / (H ^ T - 1) := rfl

/-- Lower endpoint $(H^T - 1/H)/(H^T + 1)$ of the stabilization parameter interval for cycles with
negative multiplier. -/
noncomputable def negParamLower (H : ℝ) (T : ℕ) : ℝ := (H ^ T - 1 / H) / (H ^ T + 1)

/-- Definitional equality for `negParamLower`. -/
theorem negParamLower_def (H : ℝ) (T : ℕ) :
    negParamLower H T = (H ^ T - 1 / H) / (H ^ T + 1) := rfl

/-- Pointwise evaluation of `negParamLower`. -/
@[simp, grind =]
theorem negParamLower_apply (H : ℝ) (T : ℕ) :
    negParamLower H T = (H ^ T - 1 / H) / (H ^ T + 1) := rfl

/-- Midpoint $H^T / (H^T + 1)$ of the stabilization parameter interval for cycles with negative
multiplier. -/
noncomputable def negParamMid (H : ℝ) (T : ℕ) : ℝ := H ^ T / (H ^ T + 1)

/-- Definitional equality for `negParamMid`. -/
theorem negParamMid_def (H : ℝ) (T : ℕ) :
    negParamMid H T = H ^ T / (H ^ T + 1) := rfl

/-- Pointwise evaluation of `negParamMid`. -/
@[simp, grind =]
theorem negParamMid_apply (H : ℝ) (T : ℕ) :
    negParamMid H T = H ^ T / (H ^ T + 1) := rfl

/-- Upper endpoint $(H^T + 1/H)/(H^T + 1)$ of the stabilization parameter interval for cycles with
negative multiplier. -/
noncomputable def negParamUpper (H : ℝ) (T : ℕ) : ℝ := (H ^ T + 1 / H) / (H ^ T + 1)

/-- Definitional equality for `negParamUpper`. -/
theorem negParamUpper_def (H : ℝ) (T : ℕ) :
    negParamUpper H T = (H ^ T + 1 / H) / (H ^ T + 1) := rfl

/-- Pointwise evaluation of `negParamUpper`. -/
@[simp, grind =]
theorem negParamUpper_apply (H : ℝ) (T : ℕ) :
    negParamUpper H T = (H ^ T + 1 / H) / (H ^ T + 1) := rfl

private lemma two_le_pow_of_two_le {H : ℝ} (hH : 2 ≤ H) {T : ℕ} (hT : 0 < T) :
    2 ≤ H ^ T := by
  calc (2 : ℝ) ≤ H := hH
    _ = H ^ 1 := (pow_one H).symm
    _ ≤ H ^ T := pow_le_pow_right₀ (by linarith) hT

/-- Strict inequality $1 < (H^T - 1/H)/(H^T - 1)$ for $H \ge 2$ and $T \ge 1$. -/
theorem one_lt_posParamLower {H : ℝ} (hH : 2 ≤ H) {T : ℕ} (hT : 0 < T) :
    1 < posParamLower H T := by
  have hHT := two_le_pow_of_two_le hH hT
  have hsub : 0 < H ^ T - 1 := by linarith
  have hinv : 1 / H < 1 := (div_lt_one (by linarith)).mpr (by linarith)
  rw [posParamLower_apply, one_lt_div hsub]
  linarith

/-- Strict inequality $(H^T - 1/H)/(H^T - 1) < H^T / (H^T - 1)$ for $H \ge 2$ and $T \ge 1$. -/
theorem posParamLower_lt_posParamMid {H : ℝ} (hH : 2 ≤ H) {T : ℕ} (hT : 0 < T) :
    posParamLower H T < posParamMid H T := by
  have hHT := two_le_pow_of_two_le hH hT
  have hsub : 0 < H ^ T - 1 := by linarith
  have hinv : 0 < 1 / H := one_div_pos.mpr (by linarith)
  rw [posParamLower_apply, posParamMid_apply, div_lt_div_iff_of_pos_right hsub]
  linarith

/-- Strict inequality $H^T / (H^T - 1) < (H^T + 1/H)/(H^T - 1)$ for $H \ge 2$ and $T \ge 1$. -/
theorem posParamMid_lt_posParamUpper {H : ℝ} (hH : 2 ≤ H) {T : ℕ} (hT : 0 < T) :
    posParamMid H T < posParamUpper H T := by
  have hHT := two_le_pow_of_two_le hH hT
  have hsub : 0 < H ^ T - 1 := by linarith
  have hinv : 0 < 1 / H := one_div_pos.mpr (by linarith)
  rw [posParamMid_apply, posParamUpper_apply, div_lt_div_iff_of_pos_right hsub]
  linarith

/-- Non-strict upper bound $(H^T + 1/H)/(H^T - 1) \le 5/2$ for $H \ge 2$ and $T \ge 1$. -/
theorem posParamUpper_le_five_halves {H : ℝ} (hH : 2 ≤ H) {T : ℕ} (hT : 0 < T) :
    posParamUpper H T ≤ 5 / 2 := by
  have hHT := two_le_pow_of_two_le hH hT
  have hsub : 0 < H ^ T - 1 := by linarith
  have h2H : 2 / H ≤ 1 := div_le_one_of_le₀ hH (by linarith)
  rw [posParamUpper_apply, div_le_div_iff₀ hsub (by norm_num)]
  have heq : (H ^ T + 1 / H) * 2 = 2 * H ^ T + 2 / H := by ring
  linarith

/-- Strict upper bound $(H^T + 1/H)/(H^T - 1) < 5/2$ whenever $H \ge 2$, $T \ge 1$, and either
$H > 2$ or $T \ge 2$. -/
theorem posParamUpper_lt_five_halves {H : ℝ} (hH : 2 ≤ H) {T : ℕ} (hT : 0 < T)
    (hne : 2 < H ∨ 2 ≤ T) :
    posParamUpper H T < 5 / 2 := by
  have hHT := two_le_pow_of_two_le hH hT
  have hsub : 0 < H ^ T - 1 := by linarith
  rw [posParamUpper_apply, div_lt_div_iff₀ hsub (by norm_num)]
  have heq : (H ^ T + 1 / H) * 2 = 2 * H ^ T + 2 / H := by ring
  rcases hne with hH2 | hT2
  · have h2H : 2 / H < 1 := (div_lt_one (by linarith)).mpr hH2
    linarith
  · have h2H : 2 / H ≤ 1 := div_le_one_of_le₀ hH (by linarith)
    have h4 : 4 ≤ H ^ T := by
      calc (4 : ℝ) = 2 ^ 2 := by norm_num
        _ ≤ H ^ 2 := pow_le_pow_left₀ (by norm_num) hH 2
        _ ≤ H ^ T := pow_le_pow_right₀ (by linarith) hT2
    linarith

/-- Non-strict lower bound $1/2 \le (H^T - 1/H)/(H^T + 1)$ for $H \ge 2$ and $T \ge 1$. -/
theorem half_le_negParamLower {H : ℝ} (hH : 2 ≤ H) {T : ℕ} (hT : 0 < T) :
    1 / 2 ≤ negParamLower H T := by
  have hHT := two_le_pow_of_two_le hH hT
  have hadd : 0 < H ^ T + 1 := by linarith
  have h2H : 2 / H ≤ 1 := div_le_one_of_le₀ hH (by linarith)
  rw [negParamLower_apply, div_le_div_iff₀ (by norm_num) hadd]
  have heq : (H ^ T - 1 / H) * 2 = 2 * H ^ T - 2 / H := by ring
  linarith

/-- Strict lower bound $1/2 < (H^T - 1/H)/(H^T + 1)$ whenever $H \ge 2$, $T \ge 1$, and either
$H > 2$ or $T \ge 2$. -/
theorem half_lt_negParamLower {H : ℝ} (hH : 2 ≤ H) {T : ℕ} (hT : 0 < T)
    (hne : 2 < H ∨ 2 ≤ T) :
    1 / 2 < negParamLower H T := by
  have hHT := two_le_pow_of_two_le hH hT
  have hadd : 0 < H ^ T + 1 := by linarith
  rw [negParamLower_apply, div_lt_div_iff₀ (by norm_num) hadd]
  have heq : (H ^ T - 1 / H) * 2 = 2 * H ^ T - 2 / H := by ring
  rcases hne with hH2 | hT2
  · have h2H : 2 / H < 1 := (div_lt_one (by linarith)).mpr hH2
    linarith
  · have h2H : 2 / H ≤ 1 := div_le_one_of_le₀ hH (by linarith)
    have h4 : 4 ≤ H ^ T := by
      calc (4 : ℝ) = 2 ^ 2 := by norm_num
        _ ≤ H ^ 2 := pow_le_pow_left₀ (by norm_num) hH 2
        _ ≤ H ^ T := pow_le_pow_right₀ (by linarith) hT2
    linarith

/-- Strict inequality $(H^T - 1/H)/(H^T + 1) < H^T / (H^T + 1)$ for $H \ge 2$ and $T \ge 1$. -/
theorem negParamLower_lt_negParamMid {H : ℝ} (hH : 2 ≤ H) {T : ℕ} (hT : 0 < T) :
    negParamLower H T < negParamMid H T := by
  have hHT := two_le_pow_of_two_le hH hT
  have hadd : 0 < H ^ T + 1 := by linarith
  have hinv : 0 < 1 / H := one_div_pos.mpr (by linarith)
  rw [negParamLower_apply, negParamMid_apply, div_lt_div_iff_of_pos_right hadd]
  linarith

/-- Strict inequality $H^T / (H^T + 1) < (H^T + 1/H)/(H^T + 1)$ for $H \ge 2$ and $T \ge 1$. -/
theorem negParamMid_lt_negParamUpper {H : ℝ} (hH : 2 ≤ H) {T : ℕ} (hT : 0 < T) :
    negParamMid H T < negParamUpper H T := by
  have hHT := two_le_pow_of_two_le hH hT
  have hadd : 0 < H ^ T + 1 := by linarith
  have hinv : 0 < 1 / H := one_div_pos.mpr (by linarith)
  rw [negParamMid_apply, negParamUpper_apply, div_lt_div_iff_of_pos_right hadd]
  linarith

/-- Strict inequality $(H^T + 1/H)/(H^T + 1) < 1$ for $H \ge 2$ and $T \ge 1$. -/
theorem negParamUpper_lt_one {H : ℝ} (hH : 2 ≤ H) {T : ℕ} (hT : 0 < T) :
    negParamUpper H T < 1 := by
  have hHT := two_le_pow_of_two_le hH hT
  have hadd : 0 < H ^ T + 1 := by linarith
  have hinv : 1 / H < 1 := (div_lt_one (by linarith)).mpr (by linarith)
  rw [negParamUpper_apply, div_lt_one hadd]
  linarith

private lemma abs_pow_mul_pow_lt_one_iff {H : ℝ} (hH : 0 < H) {T : ℕ} (hT : 0 < T)
    {s a : ℝ} (hs : |s| = 1) :
    |s * H ^ T * a ^ T| < 1 ↔ |a| < 1 / H := by
  have habs_eq : |s * H ^ T * a ^ T| = (H * |a|) ^ T := by
    rw [abs_mul, abs_mul, hs, one_mul, abs_pow, abs_pow, abs_of_pos hH, ← mul_pow]
  rw [habs_eq]
  have hHa_nn : 0 ≤ H * |a| := mul_nonneg hH.le (abs_nonneg a)
  have hpow : (H * |a|) ^ T < 1 ↔ H * |a| < 1 := by
    refine ⟨fun h ↦ ?_, fun h ↦ pow_lt_one₀ hHa_nn h hT.ne'⟩
    by_contra hle
    exact h.not_ge (one_le_pow₀ (not_lt.mp hle))
  rw [hpow, mul_comm, ← lt_div_iff₀ hH]

/-- Characterization of the positive-multiplier stabilization condition:
$|H^T (\vartheta + (1 - \vartheta) H^T)^T| < 1$ iff
$\mathrm{posParamLower}\ H\ T < \vartheta < \mathrm{posParamUpper}\ H\ T$. -/
theorem abs_pos_multiplier_lt_one_iff {H : ℝ} (hH : 2 ≤ H) {T : ℕ} (hT : 0 < T) (ϑ : ℝ) :
    |H ^ T * (ϑ + (1 - ϑ) * H ^ T) ^ T| < 1 ↔
      posParamLower H T < ϑ ∧ ϑ < posParamUpper H T := by
  have hHT := two_le_pow_of_two_le hH hT
  have hsub : 0 < H ^ T - 1 := by linarith
  have h1 : H ^ T * (ϑ + (1 - ϑ) * H ^ T) ^ T =
      1 * H ^ T * (H ^ T - ϑ * (H ^ T - 1)) ^ T := by ring
  rw [h1, abs_pow_mul_pow_lt_one_iff (by linarith) hT abs_one, abs_lt]
  rw [posParamLower_apply, posParamUpper_apply, div_lt_iff₀ hsub, lt_div_iff₀ hsub]
  constructor <;> rintro ⟨hlo, hhi⟩ <;> exact ⟨by linarith, by linarith⟩

/-- Characterization of the negative-multiplier stabilization condition:
$|(-H^T) (\vartheta + (1 - \vartheta) (-H^T))^T| < 1$ iff
$\mathrm{negParamLower}\ H\ T < \vartheta < \mathrm{negParamUpper}\ H\ T$. -/
theorem abs_neg_multiplier_lt_one_iff {H : ℝ} (hH : 2 ≤ H) {T : ℕ} (hT : 0 < T) (ϑ : ℝ) :
    |(-H ^ T) * (ϑ + (1 - ϑ) * (-H ^ T)) ^ T| < 1 ↔
      negParamLower H T < ϑ ∧ ϑ < negParamUpper H T := by
  have hHT := two_le_pow_of_two_le hH hT
  have hadd : 0 < H ^ T + 1 := by linarith
  have h1 : (-H ^ T) * (ϑ + (1 - ϑ) * (-H ^ T)) ^ T =
      (-1) * H ^ T * (ϑ * (H ^ T + 1) - H ^ T) ^ T := by ring
  rw [h1, abs_pow_mul_pow_lt_one_iff (by linarith) hT (by norm_num), abs_lt]
  rw [negParamLower_apply, negParamUpper_apply, div_lt_iff₀ hadd, lt_div_iff₀ hadd]
  constructor <;> rintro ⟨hlo, hhi⟩ <;> exact ⟨by linarith, by linarith⟩

/-- **Cycle stabilization for positive multipliers**: if $H \ge 2$, `η` is a $T$-cycle of
`genTentMap H` with positive cycle multiplier $\mu > 0$, and
$\mathrm{posParamLower}\ H\ T < \vartheta < \mathrm{posParamUpper}\ H\ T$, then `η` is a
locally asymptotically stable $T$-cycle of `tentControlMap H T ϑ`. -/
theorem tentCycle_locallyAsymptoticallyStable_of_posParam
    {H : ℝ} (hH : 2 ≤ H) {T : ℕ} {η : Fin T → ℝ}
    (hcyc : IsCycle (genTentMap H) T η)
    (hpos : 0 < tentCycleMultiplier H η)
    {ϑ : ℝ} (hlo : posParamLower H T < ϑ) (hhi : ϑ < posParamUpper H T) :
    IsLocallyAsymptoticallyStableCycle (tentControlMap H T ϑ) T η := by
  have hμ : tentCycleMultiplier H η = H ^ T := by
    have habs := abs_tentCycleMultiplier (by linarith : 0 ≤ H) η
    rwa [abs_of_pos hpos] at habs
  have hlt : |tentCycleMultiplier H η * (ϑ + (1 - ϑ) * tentCycleMultiplier H η) ^ T| < 1 := by
    rw [hμ]
    exact (abs_pos_multiplier_lt_one_iff hH hcyc.pos ϑ).mpr ⟨hlo, hhi⟩
  rw [← Real.norm_eq_abs] at hlt
  exact tentControl_cycle_locallyAsymptoticallyStable_of_norm_lt_one hH hcyc hlt

/-- **Cycle stabilization for negative multipliers**: if $H \ge 2$, `η` is a $T$-cycle of
`genTentMap H` with negative cycle multiplier $\mu < 0$, and
$\mathrm{negParamLower}\ H\ T < \vartheta < \mathrm{negParamUpper}\ H\ T$, then `η` is a
locally asymptotically stable $T$-cycle of `tentControlMap H T ϑ`. -/
theorem tentCycle_locallyAsymptoticallyStable_of_negParam
    {H : ℝ} (hH : 2 ≤ H) {T : ℕ} {η : Fin T → ℝ}
    (hcyc : IsCycle (genTentMap H) T η)
    (hneg : tentCycleMultiplier H η < 0)
    {ϑ : ℝ} (hlo : negParamLower H T < ϑ) (hhi : ϑ < negParamUpper H T) :
    IsLocallyAsymptoticallyStableCycle (tentControlMap H T ϑ) T η := by
  have hμ : tentCycleMultiplier H η = -(H ^ T) := by
    have habs := abs_tentCycleMultiplier (by linarith : 0 ≤ H) η
    rw [abs_of_neg hneg] at habs
    linarith
  have hlt : |tentCycleMultiplier H η * (ϑ + (1 - ϑ) * tentCycleMultiplier H η) ^ T| < 1 := by
    rw [hμ]
    exact (abs_neg_multiplier_lt_one_iff hH hcyc.pos ϑ).mpr ⟨hlo, hhi⟩
  rw [← Real.norm_eq_abs] at hlt
  exact tentControl_cycle_locallyAsymptoticallyStable_of_norm_lt_one hH hcyc hlt

end StabilityParameterIntervals

end Papers.arxiv_2111_08904

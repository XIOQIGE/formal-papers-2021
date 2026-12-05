module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael B. Marcus, Jay Rosen, "Local and
   uniform moduli of continuity of chi--square processes", arXiv:2106.00542,
   https://arxiv.org/abs/2106.00542, DOI: https://doi.org/10.1214/22-ecp471. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2106_00542.Defs
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Probability.ProductMeasure

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Independence
import Mathlib.Probability.Independence.InfinitePi

/-!
# Multi-Scale Counterexample Base: Parameters, Wavelet Series, and Continuity

This module sets up the multi-scale bipolar-wavelet parameters (`ceExpB`, `ceExpA`, `ceExpM`,
`ceBlockLen`, `ceCount`, `ceSpacing`, `ceWidth`, `ceGamma`, `ceBeta`), the product Gaussian space
`(Ω_ce, P_ce)`, the sample-continuous multi-scale process `ceProcess`, and the comparison modulus
`cePhi` used in `CounterexampleProcess.lean` and `Counterexample.lean`.
-/

public section

open Filter MeasureTheory ProbabilityTheory Real
open scoped ENNReal NNReal ProbabilityTheory Topology

namespace Papers.arxiv_2106_00542

/-! ### 1. Multi-Scale Parameters -/

/-- Recursive width exponent `B_k` (`B_0 = 2`, `B_{k+1} = A_{k+1} + M_{k+1} + 2`). -/
def ceExpB : ℕ → ℕ
  | 0 => 2
  | k + 1 =>
    let a := 2 * ceExpB k
    let m := (k + 3) ^ 2 * a
    a + m + 2

/-- Subinterval dyadic exponent `A_k` (`A_0 = 0`, `A_{k+1} = 2 * B_k`). -/
def ceExpA : ℕ → ℕ
  | 0 => 0
  | k + 1 => 2 * ceExpB k

/-- Multiplicity dyadic exponent `M_k` (`M_0 = 0`, `M_{k+1} = (k + 3)^2 * A_{k+1}`). -/
def ceExpM : ℕ → ℕ
  | 0 => 0
  | k + 1 => (k + 3) ^ 2 * ceExpA (k + 1)

/-- Base width exponent `B_0 = 2`. -/
theorem ceExpB_zero : ceExpB 0 = 2 := by rfl

/-- Recurrence `A_{k+1} = 2 * B_k`. -/
theorem ceExpA_succ (k : ℕ) : ceExpA (k + 1) = 2 * ceExpB k := by rfl

/-- Recurrence `M_{k+1} = (k + 3)^2 * A_{k+1}`. -/
theorem ceExpM_succ (k : ℕ) : ceExpM (k + 1) = (k + 3) ^ 2 * ceExpA (k + 1) := by rfl

/-- Recurrence `B_{k+1} = A_{k+1} + M_{k+1} + 2`. -/
theorem ceExpB_succ (k : ℕ) : ceExpB (k + 1) = ceExpA (k + 1) + ceExpM (k + 1) + 2 := by rfl

/-- Uniform lower bound `2 ≤ B_k`. -/
theorem ceExpB_ge_two (k : ℕ) : 2 ≤ ceExpB k := by
  induction k with
  | zero => simp [ceExpB_zero]
  | succ k ih =>
    rw [ceExpB_succ, ceExpA_succ, ceExpM_succ]
    omega

/-- Geometric growth step `20 * B_k + 2 ≤ B_{k+1}`. -/
theorem ceExpB_step_le (k : ℕ) : 20 * ceExpB k + 2 ≤ ceExpB (k + 1) := by
  rw [ceExpB_succ, ceExpM_succ, ceExpA_succ]
  have h9 : 9 ≤ (k + 3) ^ 2 := by
    simpa using Nat.pow_le_pow_left (by omega : 3 ≤ k + 3) 2
  have hm : 18 * ceExpB k ≤ (k + 3) ^ 2 * (2 * ceExpB k) := by nlinarith
  omega

/-- Monotonicity of `ceExpB`. -/
theorem ceExpB_mono {j k : ℕ} (hjk : j ≤ k) : ceExpB j ≤ ceExpB k := by
  induction hjk with
  | refl => exact le_rfl
  | @step m _ ih => exact ih.trans (by linarith [ceExpB_step_le m, ceExpB_ge_two m])

/-- Quadratic lower bound `4 * (k + 1)^2 ≤ B_k` for `1 ≤ k`. -/
theorem ceExpB_ge_four_mul_sq {k : ℕ} (hk : 1 ≤ k) : 4 * (k + 1) ^ 2 ≤ ceExpB k := by
  induction k, hk using Nat.le_induction with
  | base =>
    simp [ceExpB_succ, ceExpA_succ, ceExpM_succ, ceExpB_zero]
  | succ k hk ih =>
    have hstep := ceExpB_step_le k
    have hsq : (k + 2) ^ 2 ≤ 4 * (k + 1) ^ 2 := by nlinarith
    nlinarith

/-- Linear lower bound `2 * (k + 1) ≤ B_k`. -/
theorem ceExpB_ge_two_mul_succ (k : ℕ) : 2 * (k + 1) ≤ ceExpB k := by
  cases k with
  | zero => simp [ceExpB_zero]
  | succ k =>
    have h := ceExpB_ge_four_mul_sq (k := k + 1) (by omega)
    nlinarith

/-- Uniform lower bound `40 ≤ A_{k+1} + M_{k+1}`. -/
theorem ceExpA_add_ceExpM_ge (k : ℕ) : 40 ≤ ceExpA (k + 1) + ceExpM (k + 1) := by
  have h := ceExpB_step_le k
  rw [ceExpB_succ] at h
  linarith [ceExpB_ge_two k]

/-- Growing lower bound `k + 40 ≤ A_{k+1} + M_{k+1}`. -/
theorem ceExpA_add_ceExpM_ge_succ (k : ℕ) : k + 40 ≤ ceExpA (k + 1) + ceExpM (k + 1) := by
  have h1 := ceExpB_ge_two_mul_succ k
  have h2 := ceExpB_step_le k
  rw [ceExpB_succ] at h2
  omega

/-- Block length `L_k = 2 ^ (-A_{k+1})` at level `k`. -/
noncomputable def ceBlockLen (k : ℕ) : ℝ := (2 : ℝ) ^ (-(ceExpA (k + 1) : ℤ))

/-- Unfolding characterization of `ceBlockLen`. -/
theorem ceBlockLen_def : ceBlockLen = fun k ↦ (2 : ℝ) ^ (-(ceExpA (k + 1) : ℤ)) := by rfl

@[simp] theorem ceBlockLen_apply (k : ℕ) : ceBlockLen k = (2 : ℝ) ^ (-(ceExpA (k + 1) : ℤ)) := by
  rfl

/-- Cell count `N_k = 2 ^ (A_{k+1} + M_{k+1})` at level `k`. -/
def ceCount (k : ℕ) : ℕ := 2 ^ (ceExpA (k + 1) + ceExpM (k + 1))

/-- Unfolding characterization of `ceCount`. -/
theorem ceCount_def : ceCount = fun k ↦ 2 ^ (ceExpA (k + 1) + ceExpM (k + 1)) := by rfl

@[simp] theorem ceCount_apply (k : ℕ) :
    ceCount k = 2 ^ (ceExpA (k + 1) + ceExpM (k + 1)) := by rfl

/-- Cell count `N_k` is always strictly positive. -/
theorem ceCount_pos (k : ℕ) : 0 < ceCount k := by
  rw [ceCount_apply]; positivity

/-- Cell spacing `s_k = 1 / N_k` at level `k`. -/
noncomputable def ceSpacing (k : ℕ) : ℝ := 1 / (ceCount k : ℝ)

/-- Unfolding characterization of `ceSpacing`. -/
theorem ceSpacing_def : ceSpacing = fun k ↦ 1 / (ceCount k : ℝ) := by rfl

@[simp] theorem ceSpacing_apply (k : ℕ) : ceSpacing k = 1 / (ceCount k : ℝ) := by rfl

/-- Tent width `w_k = 1 / (4 * N_k) = 2 ^ (-B_{k+1})` at level `k`. -/
noncomputable def ceWidth (k : ℕ) : ℝ := 1 / (4 * (ceCount k : ℝ))

/-- Unfolding characterization of `ceWidth`. -/
theorem ceWidth_def : ceWidth = fun k ↦ 1 / (4 * (ceCount k : ℝ)) := by rfl

@[simp] theorem ceWidth_apply (k : ℕ) : ceWidth k = 1 / (4 * (ceCount k : ℝ)) := by rfl

/-- Level amplitude `γ_k = 2 ^ (-(k + 1)^2)` at level `k`. -/
noncomputable def ceGamma (k : ℕ) : ℝ := (2 : ℝ) ^ (-(((k + 1) ^ 2 : ℕ) : ℤ))

/-- Unfolding characterization of `ceGamma`. -/
theorem ceGamma_def : ceGamma = fun k ↦ (2 : ℝ) ^ (-(((k + 1) ^ 2 : ℕ) : ℤ)) := by rfl

@[simp] theorem ceGamma_apply (k : ℕ) : ceGamma k = (2 : ℝ) ^ (-(((k + 1) ^ 2 : ℕ) : ℤ)) := by
  rfl

/-- Level Gaussian normalization `β_k = γ_k / √(2 * log N_k)` at level `k`. -/
noncomputable def ceBeta (k : ℕ) : ℝ := ceGamma k / Real.sqrt (2 * Real.log (ceCount k : ℝ))

/-- Unfolding characterization of `ceBeta`. -/
theorem ceBeta_def :
    ceBeta = fun k ↦ ceGamma k / Real.sqrt (2 * Real.log (ceCount k : ℝ)) := by rfl

@[simp] theorem ceBeta_apply (k : ℕ) :
    ceBeta k = ceGamma k / Real.sqrt (2 * Real.log (ceCount k : ℝ)) := by rfl

/-- Uniform lower bound `2^40 ≤ N_k`. -/
theorem ceCount_ge_two_pow_40 (k : ℕ) : 2 ^ 40 ≤ ceCount k := by
  rw [ceCount_apply]
  exact Nat.pow_le_pow_right (by norm_num) (ceExpA_add_ceExpM_ge k)

/-- Exponential lower bound `2^(k+1) ≤ N_k`. -/
theorem ceCount_ge_two_pow_succ (k : ℕ) : 2 ^ (k + 1) ≤ ceCount k := by
  rw [ceCount_apply]
  exact Nat.pow_le_pow_right (by norm_num) (by linarith [ceExpA_add_ceExpM_ge_succ k])

/-- Strict inequality `1 < (N_k : ℝ)`. -/
theorem ceCount_cast_gt_one (k : ℕ) : (1 : ℝ) < (ceCount k : ℝ) := by
  have h : 2 ≤ ceCount k := le_trans (by norm_num) (ceCount_ge_two_pow_40 k)
  exact_mod_cast (by omega : 1 < ceCount k)

/-- Strict positivity `0 < log N_k`. -/
theorem log_ceCount_pos (k : ℕ) : 0 < Real.log (ceCount k : ℝ) :=
  Real.log_pos (ceCount_cast_gt_one k)

/-- Lower bound `36 < 2 * log N_k`. -/
theorem two_log_ceCount_gt_36 (k : ℕ) : 36 < 2 * Real.log (ceCount k : ℝ) := by
  have hpow : (2 : ℝ) ^ (40 : ℕ) ≤ (ceCount k : ℝ) := by
    exact_mod_cast ceCount_ge_two_pow_40 k
  have hlog_ge : 40 * Real.log 2 ≤ Real.log (ceCount k : ℝ) := by
    calc 40 * Real.log 2 = Real.log ((2 : ℝ) ^ (40 : ℕ)) := by rw [Real.log_pow]; norm_num
      _ ≤ Real.log (ceCount k : ℝ) := Real.log_le_log (by positivity) hpow
  have hlog2 := Real.log_two_gt_d9
  linarith

/-- Lower bound `6 < √(2 * log N_k)`. -/
theorem sqrt_two_log_ceCount_gt_six (k : ℕ) :
    6 < Real.sqrt (2 * Real.log (ceCount k : ℝ)) := by
  rw [Real.lt_sqrt (by positivity)]
  linarith [two_log_ceCount_gt_36 k]

/-- Strict positivity `0 < L_k`. -/
theorem ceBlockLen_pos (k : ℕ) : 0 < ceBlockLen k := by
  rw [ceBlockLen_apply]; positivity

/-- Strict upper bound `L_k < 1`. -/
theorem ceBlockLen_lt_one (k : ℕ) : ceBlockLen k < 1 := by
  rw [ceBlockLen_apply, zpow_neg, zpow_natCast]
  have hpos : 0 < ceExpA (k + 1) := by
    rw [ceExpA_succ]; linarith [ceExpB_ge_two k]
  have h1 : (1 : ℝ) < (2 : ℝ) ^ ceExpA (k + 1) := by
    exact_mod_cast Nat.one_lt_pow hpos.ne' (by norm_num : 1 < 2)
  exact inv_lt_one_of_one_lt₀ h1

/-- Strict positivity `0 < s_k`. -/
theorem ceSpacing_pos (k : ℕ) : 0 < ceSpacing k := by
  rw [ceSpacing_apply]; have := ceCount_pos k; positivity

/-- Strict positivity `0 < w_k`. -/
theorem ceWidth_pos (k : ℕ) : 0 < ceWidth k := by
  rw [ceWidth_apply]; have := ceCount_pos k; positivity

/-- Tent width identity `w_k = s_k / 4`. -/
theorem ceWidth_eq_spacing_div_four (k : ℕ) : ceWidth k = ceSpacing k / 4 := by
  rw [ceWidth_apply, ceSpacing_apply]; ring

/-- Dyadic tent width identity `w_k = 2 ^ (-B_{k+1})`. -/
theorem ceWidth_eq_two_zpow (k : ℕ) : ceWidth k = (2 : ℝ) ^ (-(ceExpB (k + 1) : ℤ)) := by
  rw [ceWidth_apply, ceCount_apply, ceExpB_succ]
  push_cast
  rw [zpow_neg, show (ceExpA (k + 1) + ceExpM (k + 1) + 2 : ℤ) =
    ((ceExpA (k + 1) + ceExpM (k + 1) : ℕ) : ℤ) + 2 by push_cast; ring,
    zpow_add₀ (by norm_num), zpow_natCast, zpow_ofNat]
  ring

/-- Block length identity `L_k = 2 ^ M_{k+1} * s_k`. -/
theorem ceBlockLen_eq_mul_spacing (k : ℕ) :
    ceBlockLen k = (2 : ℝ) ^ ceExpM (k + 1) * ceSpacing k := by
  rw [ceBlockLen_apply, ceSpacing_apply, ceCount_apply]
  push_cast
  rw [zpow_neg, zpow_natCast, pow_add]
  have h1 : (2 : ℝ) ^ ceExpA (k + 1) ≠ 0 := by positivity
  have h2 : (2 : ℝ) ^ ceExpM (k + 1) ≠ 0 := by positivity
  field_simp

/-- Strict positivity `0 < γ_k`. -/
theorem ceGamma_pos (k : ℕ) : 0 < ceGamma k := by
  rw [ceGamma_apply]; positivity

/-- Geometric bound `γ_k ≤ (1 / 2) ^ (k + 1)`. -/
theorem ceGamma_le_half_pow (k : ℕ) : ceGamma k ≤ (1 / 2 : ℝ) ^ (k + 1) := by
  rw [ceGamma_apply, zpow_neg, zpow_natCast, inv_eq_one_div, one_div_pow]
  refine one_div_le_one_div_of_le (by positivity) ?_
  have hk : k + 1 ≤ (k + 1) ^ 2 := Nat.le_self_pow (by omega) (k + 1)
  exact_mod_cast Nat.pow_le_pow_right (by norm_num) hk

/-- Strict positivity `0 < β_k`. -/
theorem ceBeta_pos (k : ℕ) : 0 < ceBeta k := by
  rw [ceBeta_apply]
  exact div_pos (ceGamma_pos k) (Real.sqrt_pos.mpr (by linarith [log_ceCount_pos k]))

/-- Summability of `γ_k`. -/
theorem summable_ceGamma : Summable ceGamma :=
  Summable.of_nonneg_of_le (fun k ↦ (ceGamma_pos k).le) ceGamma_le_half_pow
    ((summable_geometric_of_lt_one (by norm_num) (by norm_num)).comp_injective
      (fun _ _ h ↦ by omega))

/-- Summability of `γ_k ^ 2`. -/
theorem summable_ceGamma_sq : Summable (fun k ↦ ceGamma k ^ 2) := by
  refine Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _) (fun k ↦ ?_) summable_ceGamma
  have h0 : 0 ≤ ceGamma k := (ceGamma_pos k).le
  have h1 : ceGamma k ≤ 1 := (ceGamma_le_half_pow k).trans (pow_le_one₀ (by norm_num) (by norm_num))
  rw [sq]
  exact mul_le_of_le_one_left h0 h1

/-- Summability of `β_k ^ 2`. -/
theorem summable_ceBeta_sq : Summable (fun k ↦ ceBeta k ^ 2) := by
  have hle : ∀ k, ceBeta k ^ 2 ≤ ceGamma k ^ 2 := by
    intro k
    rw [ceBeta_apply, div_pow, Real.sq_sqrt (by linarith [log_ceCount_pos k])]
    have hlog_ge : 1 ≤ 2 * Real.log (ceCount k : ℝ) := by linarith [two_log_ceCount_gt_36 k]
    exact div_le_self (sq_nonneg _) hlog_ge
  exact Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _) hle summable_ceGamma_sq

/-! ### 2. Index Space, Probability Space, Bipolar Wavelet, and `ceProcess` -/

/-- Countable coordinate index set `Unit ⊕ Σ k, Fin (ceCount k)`. -/
abbrev CEIdx : Type := Unit ⊕ (Σ k : ℕ, Fin (ceCount k))

/-- Sample space of i.i.d. standard Gaussian coordinates. -/
abbrev Ω_ce : Type := CEIdx → ℝ

/-- Infinite product of standard Gaussian laws on `Ω_ce`. -/
noncomputable def P_ce : Measure Ω_ce :=
  Measure.infinitePi fun _ ↦ gaussianReal 0 1

/-- Unfolding characterization of `P_ce`. -/
theorem P_ce_def : P_ce = Measure.infinitePi fun _ ↦ gaussianReal 0 1 := by rfl

instance instIsProbabilityMeasureP_ce : IsProbabilityMeasure P_ce := by
  rw [P_ce_def]; infer_instance

/-- Odd piecewise-linear bipolar tent supported on `[0, 1]`. -/
noncomputable def bipolarWavelet (x : ℝ) : ℝ :=
  max 0 (1 - 4 * |x - 1 / 4|) - max 0 (1 - 4 * |x - 3 / 4|)

/-- Unfolding characterization of `bipolarWavelet`. -/
theorem bipolarWavelet_def :
    bipolarWavelet = fun x ↦ max 0 (1 - 4 * |x - 1 / 4|) - max 0 (1 - 4 * |x - 3 / 4|) := by
  rfl

@[simp] theorem bipolarWavelet_apply (x : ℝ) :
    bipolarWavelet x = max 0 (1 - 4 * |x - 1 / 4|) - max 0 (1 - 4 * |x - 3 / 4|) := by rfl

private lemma continuous_bipolarWavelet : Continuous bipolarWavelet := by
  rw [bipolarWavelet_def]
  fun_prop

/-- Vanishing of `bipolarWavelet` for `x ≤ 0`. -/
theorem bipolarWavelet_of_nonpos {x : ℝ} (hx : x ≤ 0) : bipolarWavelet x = 0 := by
  rw [bipolarWavelet_apply]
  have h1 : 1 - 4 * |x - 1 / 4| ≤ 0 := by
    rw [abs_of_nonpos (by linarith)]; linarith
  have h2 : 1 - 4 * |x - 3 / 4| ≤ 0 := by
    rw [abs_of_nonpos (by linarith)]; linarith
  rw [max_eq_left h1, max_eq_left h2, sub_zero]

/-- Vanishing of `bipolarWavelet` for `1 ≤ x`. -/
theorem bipolarWavelet_of_ge_one {x : ℝ} (hx : 1 ≤ x) : bipolarWavelet x = 0 := by
  rw [bipolarWavelet_apply]
  have h1 : 1 - 4 * |x - 1 / 4| ≤ 0 := by
    rw [abs_of_nonneg (by linarith)]; linarith
  have h2 : 1 - 4 * |x - 3 / 4| ≤ 0 := by
    rw [abs_of_nonneg (by linarith)]; linarith
  rw [max_eq_left h1, max_eq_left h2, sub_zero]

/-- Peak value `bipolarWavelet (1 / 4) = 1`. -/
theorem bipolarWavelet_one_fourth : bipolarWavelet (1 / 4) = 1 := by
  rw [bipolarWavelet_apply]; norm_num

/-- Trough value `bipolarWavelet (3 / 4) = -1`. -/
theorem bipolarWavelet_three_fourths : bipolarWavelet (3 / 4) = -1 := by
  rw [bipolarWavelet_apply]; norm_num

/-- Uniform bound `|bipolarWavelet x| ≤ 1`. -/
theorem bipolarWavelet_abs_le_one (x : ℝ) : |bipolarWavelet x| ≤ 1 := by
  rw [bipolarWavelet_apply]
  have h10 : 0 ≤ max 0 (1 - 4 * |x - 1 / 4|) := le_max_left _ _
  have h20 : 0 ≤ max 0 (1 - 4 * |x - 3 / 4|) := le_max_left _ _
  have h11 : max 0 (1 - 4 * |x - 1 / 4|) ≤ 1 :=
    max_le zero_le_one (by linarith [abs_nonneg (x - 1 / 4)])
  have h21 : max 0 (1 - 4 * |x - 3 / 4|) ≤ 1 :=
    max_le zero_le_one (by linarith [abs_nonneg (x - 3 / 4)])
  rw [abs_le]; constructor <;> linarith

private lemma tri_lipschitz (c x y : ℝ) :
    |max 0 (1 - 4 * |x - c|) - max 0 (1 - 4 * |y - c|)| ≤ 4 * |x - y| := by
  have h1 : |max 0 (1 - 4 * |x - c|) - max 0 (1 - 4 * |y - c|)| ≤
      |(1 - 4 * |x - c|) - (1 - 4 * |y - c|)| := by
    rcases le_total 0 (1 - 4 * |x - c|) with hx | hx <;>
      rcases le_total 0 (1 - 4 * |y - c|) with hy | hy
    · rw [max_eq_right hx, max_eq_right hy]
    · rw [max_eq_right hx, max_eq_left hy, sub_zero, abs_of_nonneg hx]
      exact (by linarith : 1 - 4 * |x - c| ≤ _).trans (le_abs_self _)
    · rw [max_eq_left hx, max_eq_right hy, zero_sub, abs_neg, abs_of_nonneg hy]
      exact (by linarith : 1 - 4 * |y - c| ≤ _).trans (neg_le_abs _)
    · rw [max_eq_left hx, max_eq_left hy, sub_self, abs_zero]; exact abs_nonneg _
  refine h1.trans ?_
  have heq : (1 - 4 * |x - c|) - (1 - 4 * |y - c|) = -4 * (|x - c| - |y - c|) := by ring
  rw [heq, abs_mul, abs_neg, abs_of_nonneg (by norm_num)]
  have htri : |(|x - c| - |y - c|)| ≤ |x - y| := by
    simpa [sub_sub_sub_cancel_right] using abs_abs_sub_abs_le_abs_sub (x - c) (y - c)
  linarith

/-- Global 4-Lipschitz bound for `bipolarWavelet`. -/
theorem bipolarWavelet_lipschitz (x y : ℝ) :
    |bipolarWavelet x - bipolarWavelet y| ≤ 4 * |x - y| := by
  let a : ℝ → ℝ := fun z ↦ max 0 (1 - 4 * |z - 1 / 4|)
  let b : ℝ → ℝ := fun z ↦ max 0 (1 - 4 * |z - 3 / 4|)
  have ha_ge : ∀ z, 1 / 2 ≤ z → a z = 0 := fun z hz ↦ by
    dsimp [a]; rw [max_eq_left]; rw [abs_of_nonneg (by linarith)]; linarith
  have hb_le : ∀ z, z ≤ 1 / 2 → b z = 0 := fun z hz ↦ by
    dsimp [b]; rw [max_eq_left]; rw [abs_of_nonpos (by linarith)]; linarith
  have hcross : ∀ u v : ℝ, u ≤ 1 / 2 → 1 / 2 ≤ v → a u + b v ≤ 4 * (v - u) := by
    intro u v hu hv
    have hau := tri_lipschitz (1 / 4) u (1 / 2)
    have hbv := tri_lipschitz (3 / 4) v (1 / 2)
    have ha0 : a (1 / 2) = 0 := ha_ge (1 / 2) le_rfl
    have hb0 : b (1 / 2) = 0 := hb_le (1 / 2) le_rfl
    change |a u - a (1 / 2)| ≤ 4 * |u - 1 / 2| at hau
    change |b v - b (1 / 2)| ≤ 4 * |v - 1 / 2| at hbv
    rw [ha0, sub_zero, abs_of_nonneg (le_max_left _ _), abs_of_nonpos (by linarith)] at hau
    rw [hb0, sub_zero, abs_of_nonneg (le_max_left _ _), abs_of_nonneg (by linarith)] at hbv
    linarith
  rw [bipolarWavelet_apply, bipolarWavelet_apply]
  change |a x - b x - (a y - b y)| ≤ 4 * |x - y|
  rcases le_total x (1 / 2) with hx | hx <;> rcases le_total y (1 / 2) with hy | hy
  · rw [hb_le x hx, hb_le y hy, sub_zero, sub_zero]; exact tri_lipschitz (1 / 4) x y
  · rw [hb_le x hx, ha_ge y hy, sub_zero, zero_sub, sub_neg_eq_add,
      abs_of_nonneg (add_nonneg (le_max_left _ _) (le_max_left _ _)), abs_of_nonpos (by linarith)]
    simpa [neg_sub] using hcross x y hx hy
  · rw [ha_ge x hx, hb_le y hy, zero_sub, sub_zero, ← neg_add', abs_neg,
      abs_of_nonneg (add_nonneg (le_max_left _ _) (le_max_left _ _)), abs_of_nonneg (by linarith)]
    linarith [hcross y x hy hx]
  · rw [ha_ge x hx, ha_ge y hy, zero_sub, zero_sub, neg_sub_neg, abs_sub_comm]
    exact tri_lipschitz (3 / 4) x y

private lemma bipolarWavelet_mem_Ioo {k : ℕ} {i : Fin (ceCount k)} {t : ℝ}
    (hi : bipolarWavelet ((t - (i : ℝ) * ceSpacing k) / ceWidth k) ≠ 0) :
    (i : ℝ) * ceSpacing k < t ∧ t < (i : ℝ) * ceSpacing k + ceWidth k := by
  by_contra hnot
  rw [not_and_or, not_lt, not_lt] at hnot
  rcases hnot with hle | hge
  · exact hi (bipolarWavelet_of_nonpos
      (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hle) (ceWidth_pos k).le))
  · exact hi (bipolarWavelet_of_ge_one ((one_le_div (ceWidth_pos k)).mpr (by linarith)))

private lemma bipolarWavelet_interval_sep {k : ℕ} {i j : Fin (ceCount k)} {s t : ℝ}
    (hij : i ≠ j)
    (hs : (i : ℝ) * ceSpacing k < s ∧ s < (i : ℝ) * ceSpacing k + ceWidth k)
    (ht : (j : ℝ) * ceSpacing k < t ∧ t < (j : ℝ) * ceSpacing k + ceWidth k) :
    3 * ceWidth k < |s - t| := by
  have hsp := ceSpacing_pos k
  have hw := ceWidth_eq_spacing_div_four k
  rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with hlt | hgt
  · have hle : ((i : ℝ) + 1) ≤ (j : ℝ) := by exact_mod_cast hlt
    have hts : 3 * ceWidth k < t - s := by nlinarith
    exact hts.trans_le ((le_abs_self _).trans_eq (abs_sub_comm _ _))
  · have hle : ((j : ℝ) + 1) ≤ (i : ℝ) := by exact_mod_cast hgt
    have hst : 3 * ceWidth k < s - t := by nlinarith
    exact hst.trans_le (le_abs_self _)

/-- Disjointness of scaled bipolar-wavelet supports at level `k`. -/
theorem bipolarWavelet_disjoint_support {k : ℕ} {i j : Fin (ceCount k)} {t : ℝ}
    (hi : bipolarWavelet ((t - (i : ℝ) * ceSpacing k) / ceWidth k) ≠ 0)
    (hj : bipolarWavelet ((t - (j : ℝ) * ceSpacing k) / ceWidth k) ≠ 0) :
    i = j := by
  by_contra hij
  have h := bipolarWavelet_interval_sep hij (bipolarWavelet_mem_Ioo hi) (bipolarWavelet_mem_Ioo hj)
  rw [sub_self, abs_zero] at h
  linarith [ceWidth_pos k]

/-- Level-`k` random wavelet sum `ceLevelSum k t ω`. -/
noncomputable def ceLevelSum (k : ℕ) (t : ℝ) (ω : Ω_ce) : ℝ :=
  ∑ i : Fin (ceCount k),
    bipolarWavelet ((t - (i : ℝ) * ceSpacing k) / ceWidth k) * ω (Sum.inr ⟨k, i⟩)

/-- Unfolding characterization of `ceLevelSum`. -/
theorem ceLevelSum_def :
    ceLevelSum = fun k t ω ↦
      ∑ i : Fin (ceCount k),
        bipolarWavelet ((t - (i : ℝ) * ceSpacing k) / ceWidth k) * ω (Sum.inr ⟨k, i⟩) := by
  rfl

@[simp] theorem ceLevelSum_apply (k : ℕ) (t : ℝ) (ω : Ω_ce) :
    ceLevelSum k t ω =
      ∑ i : Fin (ceCount k),
        bipolarWavelet ((t - (i : ℝ) * ceSpacing k) / ceWidth k) * ω (Sum.inr ⟨k, i⟩) := by
  rfl

/-- Maximum absolute Gaussian coordinate at level `k`. -/
noncomputable def ceMaxCoord (k : ℕ) (ω : Ω_ce) : ℝ :=
  have : Nonempty (Fin (ceCount k)) := Fin.pos_iff_nonempty.mp (ceCount_pos k)
  Finset.univ.sup' Finset.univ_nonempty fun i : Fin (ceCount k) ↦ |ω (Sum.inr ⟨k, i⟩)|

/-- Unfolding characterization of `ceMaxCoord`. -/
theorem ceMaxCoord_def (k : ℕ) (ω : Ω_ce) :
    have : Nonempty (Fin (ceCount k)) := Fin.pos_iff_nonempty.mp (ceCount_pos k)
    ceMaxCoord k ω =
      Finset.univ.sup' Finset.univ_nonempty fun i : Fin (ceCount k) ↦ |ω (Sum.inr ⟨k, i⟩)| := by
  rfl

private lemma abs_coord_le_ceMaxCoord {k : ℕ} (i : Fin (ceCount k)) (ω : Ω_ce) :
    |ω (Sum.inr ⟨k, i⟩)| ≤ ceMaxCoord k ω := by
  have : Nonempty (Fin (ceCount k)) := Fin.pos_iff_nonempty.mp (ceCount_pos k)
  rw [ceMaxCoord_def]
  exact Finset.le_sup' (fun j : Fin (ceCount k) ↦ |ω (Sum.inr ⟨k, j⟩)|) (Finset.mem_univ i)

/-- Nonnegativity of `ceMaxCoord`. -/
theorem ceMaxCoord_nonneg (k : ℕ) (ω : Ω_ce) : 0 ≤ ceMaxCoord k ω :=
  (abs_nonneg _).trans (abs_coord_le_ceMaxCoord ⟨0, ceCount_pos k⟩ ω)

/-- Pointwise bound `|ceLevelSum k t ω| ≤ ceMaxCoord k ω`. -/
theorem ceLevelSum_abs_le_ceMaxCoord (k : ℕ) (t : ℝ) (ω : Ω_ce) :
    |ceLevelSum k t ω| ≤ ceMaxCoord k ω := by
  rw [ceLevelSum_apply]
  by_cases hex : ∃ i : Fin (ceCount k),
      bipolarWavelet ((t - (i : ℝ) * ceSpacing k) / ceWidth k) ≠ 0
  · obtain ⟨i₀, hi₀⟩ := hex
    rw [Finset.sum_eq_single i₀]
    · rw [abs_mul]
      calc _ ≤ 1 * ceMaxCoord k ω :=
            mul_le_mul (bipolarWavelet_abs_le_one _) (abs_coord_le_ceMaxCoord i₀ ω)
              (abs_nonneg _) zero_le_one
        _ = ceMaxCoord k ω := one_mul _
    · intro j _ hji
      by_contra hne
      have h0 : bipolarWavelet ((t - (j : ℝ) * ceSpacing k) / ceWidth k) = 0 := by
        by_contra hj0; exact hji (bipolarWavelet_disjoint_support hj0 hi₀)
      exact hne (by rw [h0, zero_mul])
    · intro hnot; exact absurd (Finset.mem_univ i₀) hnot
  · push Not at hex
    rw [Finset.sum_eq_zero (fun i _ ↦ by rw [hex i, zero_mul]), abs_zero]
    exact ceMaxCoord_nonneg k ω

/-- Uniform increment bound on `|ceLevelSum k u ω - ceLevelSum k v ω|`. -/
theorem ceLevelSum_sub_abs_le (k : ℕ) (u v : ℝ) (ω : Ω_ce) :
    |ceLevelSum k u ω - ceLevelSum k v ω| ≤
      min 2 (4 * |u - v| / ceWidth k) * ceMaxCoord k ω := by
  have h2 : |ceLevelSum k u ω - ceLevelSum k v ω| ≤ 2 * ceMaxCoord k ω := by
    calc |ceLevelSum k u ω - ceLevelSum k v ω|
        ≤ |ceLevelSum k u ω| + |ceLevelSum k v ω| := abs_sub _ _
      _ ≤ ceMaxCoord k ω + ceMaxCoord k ω :=
          add_le_add (ceLevelSum_abs_le_ceMaxCoord k u ω) (ceLevelSum_abs_le_ceMaxCoord k v ω)
      _ = 2 * ceMaxCoord k ω := by ring
  have h4 : |ceLevelSum k u ω - ceLevelSum k v ω| ≤
      (4 * |u - v| / ceWidth k) * ceMaxCoord k ω := by
    let ψ : Fin (ceCount k) → ℝ → ℝ := fun i t ↦
      bipolarWavelet ((t - (i : ℝ) * ceSpacing k) / ceWidth k)
    have hψ_lip : ∀ i, |ψ i u - ψ i v| ≤ 4 * |u - v| / ceWidth k := by
      intro i
      have h := bipolarWavelet_lipschitz ((u - (i : ℝ) * ceSpacing k) / ceWidth k)
        ((v - (i : ℝ) * ceSpacing k) / ceWidth k)
      have hdiff : (u - (i : ℝ) * ceSpacing k) / ceWidth k -
          (v - (i : ℝ) * ceSpacing k) / ceWidth k = (u - v) / ceWidth k := by ring
      rw [hdiff, abs_div, abs_of_pos (ceWidth_pos k)] at h
      linarith [show 4 * (|u - v| / ceWidth k) = 4 * |u - v| / ceWidth k by ring]
    have hsub_eq : ceLevelSum k u ω - ceLevelSum k v ω =
        ∑ i : Fin (ceCount k), (ψ i u - ψ i v) * ω (Sum.inr ⟨k, i⟩) := by
      simp only [ceLevelSum_apply, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ by dsimp [ψ]; ring
    by_cases hdist : 3 * ceWidth k ≤ |u - v|
    · have hle2 : (2 : ℝ) ≤ 4 * |u - v| / ceWidth k := by
        rw [le_div_iff₀ (ceWidth_pos k)]; linarith [ceWidth_pos k]
      exact h2.trans (mul_le_mul_of_nonneg_right hle2 (ceMaxCoord_nonneg k ω))
    · push Not at hdist
      have huniq : ∀ i j : Fin (ceCount k),
          (ψ i u ≠ 0 ∨ ψ i v ≠ 0) → (ψ j u ≠ 0 ∨ ψ j v ≠ 0) → i = j := by
        intro i j hi hj
        by_contra hij
        have hbad : ∀ {s t : ℝ}, ψ i s ≠ 0 → ψ j t ≠ 0 → |s - t| ≤ |u - v| → False :=
          fun his hjt hle ↦ by
            have := bipolarWavelet_interval_sep hij (bipolarWavelet_mem_Ioo his)
              (bipolarWavelet_mem_Ioo hjt)
            linarith
        rcases hi with hi | hi <;> rcases hj with hj | hj
        · exact hbad hi hj (by simp [abs_nonneg])
        · exact hbad hi hj le_rfl
        · exact hbad hi hj (by rw [abs_sub_comm])
        · exact hbad hi hj (by simp [abs_nonneg])
      rw [hsub_eq]
      by_cases hex : ∃ i : Fin (ceCount k), ψ i u ≠ 0 ∨ ψ i v ≠ 0
      · obtain ⟨i₀, hi₀⟩ := hex
        rw [Finset.sum_eq_single i₀]
        · rw [abs_mul]
          exact mul_le_mul (hψ_lip i₀) (abs_coord_le_ceMaxCoord i₀ ω) (abs_nonneg _)
            (div_nonneg (by positivity) (ceWidth_pos k).le)
        · intro j _ hji
          have hj0 : ψ j u = 0 ∧ ψ j v = 0 := by
            by_contra hnot; rw [not_and_or] at hnot; exact hji (huniq j i₀ hnot hi₀)
          rw [hj0.1, hj0.2, sub_zero, zero_mul]
        · intro hnot; exact absurd (Finset.mem_univ i₀) hnot
      · push Not at hex
        rw [Finset.sum_eq_zero (fun i _ ↦ by rw [(hex i).1, (hex i).2, sub_zero, zero_mul]),
          abs_zero]
        exact mul_nonneg (div_nonneg (by positivity) (ceWidth_pos k).le) (ceMaxCoord_nonneg k ω)
  rw [min_mul_of_nonneg _ _ (ceMaxCoord_nonneg k ω)]
  exact le_min h2 h4

/-- Vanishing of `ceLevelSum` at `t = 0`. -/
theorem ceLevelSum_zero_time (k : ℕ) (ω : Ω_ce) : ceLevelSum k 0 ω = 0 := by
  rw [ceLevelSum_apply]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  rw [bipolarWavelet_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by nlinarith [ceSpacing_pos k])
    (ceWidth_pos k).le), zero_mul]

private lemma ceLevelSum_at_offset (k : ℕ) (i₀ : Fin (ceCount k)) {r : ℝ}
    (hr : bipolarWavelet r ≠ 0) (ω : Ω_ce) :
    ceLevelSum k ((i₀ : ℝ) * ceSpacing k + r * ceWidth k) ω =
      bipolarWavelet r * ω (Sum.inr ⟨k, i₀⟩) := by
  have hw := (ceWidth_pos k).ne'
  have harg : (((i₀ : ℝ) * ceSpacing k + r * ceWidth k) - (i₀ : ℝ) * ceSpacing k) /
      ceWidth k = r := by
    field_simp; ring
  rw [ceLevelSum_apply, Finset.sum_eq_single i₀]
  · rw [harg]
  · intro j _ hji
    have hi0 : bipolarWavelet ((((i₀ : ℝ) * ceSpacing k + r * ceWidth k) -
        (i₀ : ℝ) * ceSpacing k) / ceWidth k) ≠ 0 := by rwa [harg]
    have hj0 : bipolarWavelet ((((i₀ : ℝ) * ceSpacing k + r * ceWidth k) -
        (j : ℝ) * ceSpacing k) / ceWidth k) = 0 := by
      by_contra hne; exact hji (bipolarWavelet_disjoint_support hne hi0)
    rw [hj0, zero_mul]
  · intro hnot; exact absurd (Finset.mem_univ i₀) hnot

/-- Exact evaluation of `ceLevelSum` at the cell peak `i * s_k + w_k / 4`. -/
theorem ceLevelSum_at_quarter (k : ℕ) (i₀ : Fin (ceCount k)) (ω : Ω_ce) :
    ceLevelSum k ((i₀ : ℝ) * ceSpacing k + ceWidth k / 4) ω = ω (Sum.inr ⟨k, i₀⟩) := by
  have h := ceLevelSum_at_offset k i₀ (by rw [bipolarWavelet_one_fourth]; norm_num) ω
  rw [bipolarWavelet_one_fourth, one_mul] at h
  rw [show ceWidth k / 4 = 1 / 4 * ceWidth k by ring]
  exact h

/-- Exact evaluation of `ceLevelSum` at the cell trough `i * s_k + 3 * w_k / 4`. -/
theorem ceLevelSum_at_three_quarters (k : ℕ) (i₀ : Fin (ceCount k)) (ω : Ω_ce) :
    ceLevelSum k ((i₀ : ℝ) * ceSpacing k + 3 * ceWidth k / 4) ω = -ω (Sum.inr ⟨k, i₀⟩) := by
  have h := ceLevelSum_at_offset k i₀ (by rw [bipolarWavelet_three_fourths]; norm_num) ω
  rw [bipolarWavelet_three_fourths, neg_one_mul] at h
  rw [show 3 * ceWidth k / 4 = 3 / 4 * ceWidth k by ring]
  exact h

/-- Convergence locus where `∑' k, ceBeta k * ceMaxCoord k ω` converges. -/
def ceGoodSet : Set Ω_ce :=
  {ω : Ω_ce | Summable fun k ↦ ceBeta k * ceMaxCoord k ω}

/-- Unfolding characterization of `ceGoodSet`. -/
theorem ceGoodSet_def :
    ceGoodSet = {ω : Ω_ce | Summable fun k ↦ ceBeta k * ceMaxCoord k ω} := by rfl

@[simp] theorem mem_ceGoodSet_iff (ω : Ω_ce) :
    ω ∈ ceGoodSet ↔ Summable fun k ↦ ceBeta k * ceMaxCoord k ω := by rfl

/-- Measurability of `ceMaxCoord k`. -/
theorem measurable_ceMaxCoord (k : ℕ) : Measurable (ceMaxCoord k) := by
  have : Nonempty (Fin (ceCount k)) := Fin.pos_iff_nonempty.mp (ceCount_pos k)
  have hfun : ceMaxCoord k =
      Finset.univ.sup' Finset.univ_nonempty fun i (ω : Ω_ce) ↦ |ω (Sum.inr ⟨k, i⟩)| := by
    ext ω; simp [ceMaxCoord_def, Finset.sup'_apply]
  rw [hfun]
  exact Finset.measurable_sup' Finset.univ_nonempty fun i _ ↦
    (measurable_pi_apply (Sum.inr ⟨k, i⟩ : CEIdx)).norm

/-- Measurability of `ceGoodSet`. -/
theorem measurableSet_ceGoodSet : MeasurableSet ceGoodSet := by
  have heq : ceGoodSet = ⋃ B : ℕ, ⋂ N : ℕ,
      {ω : Ω_ce | ∑ k ∈ Finset.range N, ceBeta k * ceMaxCoord k ω ≤ (B : ℝ)} := by
    ext ω
    rw [mem_ceGoodSet_iff, Set.mem_iUnion]
    have hnonneg : ∀ k, 0 ≤ ceBeta k * ceMaxCoord k ω := fun k ↦
      mul_nonneg (ceBeta_pos k).le (ceMaxCoord_nonneg k ω)
    constructor
    · intro hsum
      obtain ⟨B, hB⟩ := exists_nat_ge (∑' k, ceBeta k * ceMaxCoord k ω)
      refine ⟨B, Set.mem_iInter.mpr fun N ↦ ?_⟩
      exact (hsum.sum_le_tsum (Finset.range N) fun k _ ↦ hnonneg k).trans hB
    · rintro ⟨B, hB⟩
      rw [Set.mem_iInter] at hB
      exact summable_of_sum_range_le hnonneg hB
  rw [heq]
  refine MeasurableSet.iUnion fun B ↦ MeasurableSet.iInter fun N ↦ ?_
  refine measurableSet_le ?_ measurable_const
  exact Finset.measurable_sum (Finset.range N) fun k _ ↦ (measurable_ceMaxCoord k).const_mul _

/-- Marginal standard normal law of each coordinate `ω ↦ ω e` under `P_ce`. -/
theorem hasLaw_coord_P_ce (e : CEIdx) :
    HasLaw (fun ω : Ω_ce ↦ ω e) (gaussianReal 0 1) P_ce where
  aemeasurable := (measurable_pi_apply e).aemeasurable
  map_eq := by rw [P_ce_def]; exact Measure.infinitePi_map_eval _ e

/-- Mutual independence of coordinates under `P_ce`. -/
theorem iIndepFun_coord_P_ce :
    iIndepFun (fun e (ω : Ω_ce) ↦ ω e) P_ce := by
  rw [P_ce_def]
  exact iIndepFun_infinitePi (P := fun _ : CEIdx ↦ gaussianReal 0 1)
    (X := fun _ (x : ℝ) ↦ x) (fun _ ↦ measurable_id)

private lemma ceMaxCoord_tail_bound (k : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    P_ce.real {ω : Ω_ce | t < ceMaxCoord k ω} ≤
      2 * (ceCount k : ℝ) * Real.exp (-t ^ 2 / 2) := by
  have : Nonempty (Fin (ceCount k)) := Fin.pos_iff_nonempty.mp (ceCount_pos k)
  have hsub : {ω : Ω_ce | t < ceMaxCoord k ω} =
      ⋃ i ∈ (Finset.univ : Finset (Fin (ceCount k))),
        {ω : Ω_ce | t < |ω (Sum.inr ⟨k, i⟩)|} := by
    ext ω
    simp only [Set.mem_ofPred_eq, ceMaxCoord_def, Finset.lt_sup'_iff, Finset.mem_univ, true_and,
      Set.mem_iUnion, exists_prop]
  rw [hsub]
  have hle := measureReal_biUnion_finset_le (μ := P_ce)
    (Finset.univ : Finset (Fin (ceCount k)))
    (fun i ↦ {ω : Ω_ce | t < |ω (Sum.inr ⟨k, i⟩)|})
  have hterm : ∀ i : Fin (ceCount k),
      P_ce.real {ω : Ω_ce | t < |ω (Sum.inr ⟨k, i⟩)|} ≤ 2 * Real.exp (-t ^ 2 / 2) := by
    intro i
    simpa using gaussianReal_abs_gt_le_two_exp (hasLaw_coord_P_ce (Sum.inr ⟨k, i⟩))
      zero_le_one (by norm_num : ((1 : ℝ≥0) : ℝ) ≤ 1 ^ 2) ht
  calc P_ce.real (⋃ i ∈ (Finset.univ : Finset (Fin (ceCount k))),
          {ω : Ω_ce | t < |ω (Sum.inr ⟨k, i⟩)|})
      ≤ ∑ i : Fin (ceCount k), P_ce.real {ω : Ω_ce | t < |ω (Sum.inr ⟨k, i⟩)|} := hle
    _ ≤ ∑ _i : Fin (ceCount k), (2 * Real.exp (-t ^ 2 / 2)) :=
        Finset.sum_le_sum fun i _ ↦ hterm i
    _ = 2 * (ceCount k : ℝ) * Real.exp (-t ^ 2 / 2) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring

/-- Power-law tail bound for `ceMaxCoord k` relative to `√(2 * log N_k)`. -/
theorem ceMaxCoord_rpow_tail_bound (k : ℕ) {c : ℝ} (hc : 0 ≤ c) :
    P_ce.real {ω : Ω_ce | c * Real.sqrt (2 * Real.log (ceCount k : ℝ)) < ceMaxCoord k ω} ≤
      2 * (ceCount k : ℝ) ^ (1 - c ^ 2) := by
  have hlog : 0 ≤ Real.log (ceCount k : ℝ) := (log_ceCount_pos k).le
  have ht : 0 ≤ c * Real.sqrt (2 * Real.log (ceCount k : ℝ)) := mul_nonneg hc (Real.sqrt_nonneg _)
  have h := ceMaxCoord_tail_bound k ht
  have hexp : Real.exp (-(c * Real.sqrt (2 * Real.log (ceCount k : ℝ))) ^ 2 / 2) =
      (ceCount k : ℝ) ^ (-(c ^ 2)) := by
    have hsq : -(c * Real.sqrt (2 * Real.log (ceCount k : ℝ))) ^ 2 / 2 =
        Real.log (ceCount k : ℝ) * (-(c ^ 2)) := by
      rw [mul_pow, Real.sq_sqrt (by linarith)]; ring
    rw [hsq, ← Real.rpow_def_of_pos (by exact_mod_cast ceCount_pos k)]
  rw [hexp] at h
  calc P_ce.real _
      ≤ 2 * (ceCount k : ℝ) * (ceCount k : ℝ) ^ (-(c ^ 2)) := h
    _ = 2 * ((ceCount k : ℝ) ^ (1 : ℝ) * (ceCount k : ℝ) ^ (-(c ^ 2))) := by
        rw [Real.rpow_one]; ring
    _ = 2 * (ceCount k : ℝ) ^ (1 - c ^ 2) := by
        rw [← Real.rpow_add (by exact_mod_cast ceCount_pos k), sub_eq_add_neg]

/-- Borel–Cantelli upper bound on `ceMaxCoord k` for any `c > 1`. -/
theorem ae_eventually_ceMaxCoord_le_of_gt {c : ℝ} (hc : 1 < c) :
    ∀ᵐ ω ∂P_ce, ∀ᶠ k in atTop,
      ceMaxCoord k ω ≤ c * Real.sqrt (2 * Real.log (ceCount k : ℝ)) := by
  let E : ℕ → Set Ω_ce := fun k ↦
    {ω : Ω_ce | c * Real.sqrt (2 * Real.log (ceCount k : ℝ)) < ceMaxCoord k ω}
  have hsum_real : Summable (fun k ↦ P_ce.real (E k)) := by
    have hδ : 0 < c ^ 2 - 1 := by nlinarith
    let r : ℝ := (2 : ℝ) ^ (-(c ^ 2 - 1))
    have hr0 : 0 ≤ r := by positivity
    have hr1 : r < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
    refine Summable.of_nonneg_of_le (fun _ ↦ measureReal_nonneg) (fun k ↦ ?_)
      ((summable_geometric_of_lt_one hr0 hr1).mul_left 2)
    refine (ceMaxCoord_rpow_tail_bound k (by linarith)).trans ?_
    have hNk : (2 : ℝ) ^ (k : ℝ) ≤ (ceCount k : ℝ) := by
      have hnat : (2 : ℝ) ^ k ≤ (ceCount k : ℝ) := by
        exact_mod_cast (Nat.pow_le_pow_right (by norm_num) (by omega : k ≤ k + 1)).trans
          (ceCount_ge_two_pow_succ k)
      simpa [Real.rpow_natCast] using hnat
    have hrpow : (ceCount k : ℝ) ^ (1 - c ^ 2) ≤ r ^ k := by
      have h1 : (ceCount k : ℝ) ^ (1 - c ^ 2) ≤ ((2 : ℝ) ^ (k : ℝ)) ^ (1 - c ^ 2) :=
        Real.rpow_le_rpow_of_nonpos (by positivity) hNk (by linarith)
      have h2 : ((2 : ℝ) ^ (k : ℝ)) ^ (1 - c ^ 2) = r ^ k := by
        rw [← Real.rpow_mul (by norm_num), mul_comm, Real.rpow_mul (by norm_num),
          Real.rpow_natCast]
        simp [r, sub_eq_add_neg]
      exact h1.trans_eq h2
    linarith
  have hsum_meas : (∑' k, P_ce (E k)) ≠ ∞ := by
    have h := ENNReal.tsum_coe_ne_top_iff_summable.mpr (hsum_real.toNNReal)
    have heq : (fun k ↦ P_ce (E k)) = fun k ↦ ((P_ce.real (E k)).toNNReal : ℝ≥0∞) := by
      ext k
      change P_ce (E k) = ENNReal.ofReal (P_ce.real (E k))
      rw [Measure.real, ENNReal.ofReal_toReal (measure_ne_top P_ce (E k))]
    rwa [heq]
  filter_upwards [ae_eventually_notMem hsum_meas] with ω hω
  filter_upwards [hω] with k hk
  exact not_lt.mp hk

private lemma measure_ceGoodSet_compl_eq_zero : P_ce (ceGoodSetᶜ) = 0 := by
  change P_ce {ω : Ω_ce | ¬ ω ∈ ceGoodSet} = 0
  rw [← ae_iff]
  filter_upwards [ae_eventually_ceMaxCoord_le_of_gt (by norm_num : (1 : ℝ) < 2)] with ω hω
  rw [mem_ceGoodSet_iff]
  refine summable_of_isBigO_nat (g := fun k ↦ 2 * ceGamma k) (summable_ceGamma.mul_left 2) ?_
  rw [Asymptotics.isBigO_iff]
  refine ⟨1, ?_⟩
  filter_upwards [hω] with k hk
  have hpos : 0 ≤ ceBeta k * ceMaxCoord k ω := mul_nonneg (ceBeta_pos k).le (ceMaxCoord_nonneg k ω)
  have hle : ceBeta k * ceMaxCoord k ω ≤ 2 * ceGamma k := by
    rw [ceBeta_apply]
    have hsqrt_pos : 0 < Real.sqrt (2 * Real.log (ceCount k : ℝ)) :=
      Real.sqrt_pos.mpr (by linarith [log_ceCount_pos k])
    calc ceGamma k / Real.sqrt (2 * Real.log (ceCount k : ℝ)) * ceMaxCoord k ω
        ≤ ceGamma k / Real.sqrt (2 * Real.log (ceCount k : ℝ)) *
            (2 * Real.sqrt (2 * Real.log (ceCount k : ℝ))) :=
          mul_le_mul_of_nonneg_left hk (div_nonneg (ceGamma_pos k).le hsqrt_pos.le)
      _ = 2 * ceGamma k := by field_simp
  rw [Real.norm_of_nonneg hpos, Real.norm_of_nonneg (mul_nonneg zero_le_two (ceGamma_pos k).le),
    one_mul]
  exact hle

/-- Almost-sure convergence of the multi-scale series under `P_ce`. -/
theorem ae_mem_ceGoodSet : ∀ᵐ ω ∂P_ce, ω ∈ ceGoodSet :=
  ae_iff.mpr measure_ceGoodSet_compl_eq_zero

/-- Multi-scale bipolar-wavelet Gaussian process `W_ce(t, ω)` on `[0, 1]`. -/
noncomputable def ceProcess (t : ℝ) (ω : Ω_ce) : ℝ :=
  Set.indicator ceGoodSet
    (fun ω ↦ ω (Sum.inl ()) + ∑' k : ℕ, ceBeta k * ceLevelSum k t ω) ω

/-- Unfolding characterization of `ceProcess`. -/
theorem ceProcess_def :
    ceProcess = fun t ω ↦ Set.indicator ceGoodSet
      (fun ω ↦ ω (Sum.inl ()) + ∑' k : ℕ, ceBeta k * ceLevelSum k t ω) ω := by
  rfl

@[simp] theorem ceProcess_apply (t : ℝ) (ω : Ω_ce) :
    ceProcess t ω = Set.indicator ceGoodSet
      (fun ω ↦ ω (Sum.inl ()) + ∑' k : ℕ, ceBeta k * ceLevelSum k t ω) ω := by
  rfl

/-- Evaluation of `ceProcess` on the convergence set `ceGoodSet`. -/
theorem ceProcess_of_mem {t : ℝ} {ω : Ω_ce} (hω : ω ∈ ceGoodSet) :
    ceProcess t ω = ω (Sum.inl ()) + ∑' k : ℕ, ceBeta k * ceLevelSum k t ω := by
  rw [ceProcess_apply, Set.indicator_of_mem hω]

/-- Evaluation of `ceProcess` outside `ceGoodSet`. -/
theorem ceProcess_of_notMem {t : ℝ} {ω : Ω_ce} (hω : ω ∉ ceGoodSet) :
    ceProcess t ω = 0 := by
  rw [ceProcess_apply, Set.indicator_of_notMem hω]

private lemma ceProcess_continuous (ω : Ω_ce) : Continuous (fun t ↦ ceProcess t ω) := by
  by_cases hω : ω ∈ ceGoodSet
  · have hfun : (fun t ↦ ceProcess t ω) =
        fun t ↦ ω (Sum.inl ()) + ∑' k : ℕ, ceBeta k * ceLevelSum k t ω := by
      ext t; exact ceProcess_of_mem hω
    rw [hfun]
    refine continuous_const.add ?_
    rw [← continuousOn_univ]
    refine continuousOn_tsum (fun k ↦ ?_) ((mem_ceGoodSet_iff ω).mp hω) (fun k t _ ↦ ?_)
    · rw [continuousOn_univ]
      refine continuous_const.mul (continuous_finsetSum Finset.univ fun i _ ↦ ?_)
      exact (continuous_bipolarWavelet.comp
        ((continuous_id.sub continuous_const).div_const _)).mul continuous_const
    · rw [Real.norm_eq_abs, abs_mul, abs_of_pos (ceBeta_pos k)]
      exact mul_le_mul_of_nonneg_left (ceLevelSum_abs_le_ceMaxCoord k t ω) (ceBeta_pos k).le
  · have hfun : (fun t ↦ ceProcess t ω) = fun _ ↦ 0 := by
      ext t; exact ceProcess_of_notMem hω
    rw [hfun]; exact continuous_const

/-- Sample-path continuity of `ceProcess` on `[0, 1]`. -/
theorem ceProcess_continuousOn (ω : Ω_ce) :
    ContinuousOn (fun t ↦ ceProcess t ω) (Set.Icc (0 : ℝ) 1) :=
  (ceProcess_continuous ω).continuousOn

/-- Measurability of `ceLevelSum k t`. -/
theorem measurable_ceLevelSum (k : ℕ) (t : ℝ) : Measurable (ceLevelSum k t) := by
  have hfun : ceLevelSum k t = fun ω ↦ ∑ i : Fin (ceCount k),
      bipolarWavelet ((t - (i : ℝ) * ceSpacing k) / ceWidth k) * ω (Sum.inr ⟨k, i⟩) := by
    ext ω; exact ceLevelSum_apply k t ω
  rw [hfun]
  exact Finset.measurable_sum Finset.univ fun i _ ↦
    (measurable_pi_apply (Sum.inr ⟨k, i⟩ : CEIdx)).const_mul _

/-- Measurability of `ceProcess t`. -/
theorem ceProcess_measurable (t : ℝ) : Measurable (ceProcess t) := by
  let S : ℕ → Ω_ce → ℝ := fun N ω ↦
    Set.indicator ceGoodSet
      (fun ω ↦ ω (Sum.inl ()) + ∑ k ∈ Finset.range N, ceBeta k * ceLevelSum k t ω) ω
  have hS_meas : ∀ N, Measurable (S N) := fun N ↦
    Measurable.indicator
      ((measurable_pi_apply (Sum.inl ())).add
        (Finset.measurable_sum (Finset.range N) fun k _ ↦
          (measurable_ceLevelSum k t).const_mul _))
      measurableSet_ceGoodSet
  refine measurable_of_tendsto_metrizable hS_meas (tendsto_pi_nhds.mpr fun ω ↦ ?_)
  by_cases hω : ω ∈ ceGoodSet
  · have hS_eq : ∀ N, S N ω = ω (Sum.inl ()) + ∑ k ∈ Finset.range N, ceBeta k * ceLevelSum k t ω :=
      fun N ↦ Set.indicator_of_mem hω _
    simp_rw [hS_eq, ceProcess_of_mem hω]
    have hsum : Summable fun k ↦ ceBeta k * ceLevelSum k t ω := by
      refine Summable.of_norm_bounded ((mem_ceGoodSet_iff ω).mp hω) fun k ↦ ?_
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (ceBeta_pos k)]
      exact mul_le_mul_of_nonneg_left (ceLevelSum_abs_le_ceMaxCoord k t ω) (ceBeta_pos k).le
    exact tendsto_const_nhds.add hsum.hasSum.tendsto_sum_nat
  · have hS_eq : ∀ N, S N ω = 0 := fun N ↦ Set.indicator_of_notMem hω _
    simp_rw [hS_eq, ceProcess_of_notMem hω]
    exact tendsto_const_nhds

/-- Explicit positive modulus `cePhi h` for `(rev.1wqu)`. -/
noncomputable def cePhi (h : ℝ) : ℝ :=
  if h ≤ 0 then 1 else ∑' k : ℕ, ceGamma k * min 2 (4 * h / ceWidth k)

/-- Unfolding characterization of `cePhi`. -/
theorem cePhi_def :
    cePhi = fun h ↦ if h ≤ 0 then 1 else ∑' k : ℕ, ceGamma k * min 2 (4 * h / ceWidth k) := by
  rfl

@[simp] theorem cePhi_apply (h : ℝ) :
    cePhi h = if h ≤ 0 then 1 else ∑' k : ℕ, ceGamma k * min 2 (4 * h / ceWidth k) := by
  rfl

/-- Summability of the series defining `cePhi h` for `0 ≤ h`. -/
theorem summable_cePhi_term {h : ℝ} (hh : 0 ≤ h) :
    Summable fun k ↦ ceGamma k * min 2 (4 * h / ceWidth k) := by
  refine Summable.of_nonneg_of_le
    (fun k ↦ mul_nonneg (ceGamma_pos k).le
      (le_min (by norm_num) (div_nonneg (by positivity) (ceWidth_pos k).le)))
    (fun k ↦ mul_le_mul_of_nonneg_left (min_le_left _ _) (ceGamma_pos k).le)
    (summable_ceGamma.mul_right 2)

/-- Positivity of `cePhi h` for every `h : ℝ`. -/
theorem cePhi_pos (h : ℝ) : 0 < cePhi h := by
  rw [cePhi_apply]
  split_ifs with hh
  · norm_num
  · push Not at hh
    have hsum := summable_cePhi_term hh.le
    have hpos0 : 0 < ceGamma 0 * min 2 (4 * h / ceWidth 0) :=
      mul_pos (ceGamma_pos 0) (lt_min (by norm_num) (div_pos (by positivity) (ceWidth_pos 0)))
    have hle : ceGamma 0 * min 2 (4 * h / ceWidth 0) ≤
        ∑' k : ℕ, ceGamma k * min 2 (4 * h / ceWidth k) :=
      hsum.le_tsum 0 fun k _ ↦ mul_nonneg (ceGamma_pos k).le
        (le_min (by norm_num) (div_nonneg (by positivity) (ceWidth_pos k).le))
    exact hpos0.trans_le hle

end Papers.arxiv_2106_00542

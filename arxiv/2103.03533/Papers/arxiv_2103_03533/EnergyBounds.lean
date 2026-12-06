module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dirk Hennig, "Existence and congruence of
   global attractors for damped and forced integrable and nonintegrable discrete nonlinear
   Schrödinger equations", arXiv:2103.03533, https://arxiv.org/abs/2103.03533, DOI:
   https://doi.org/10.1007/s10884-021-10104-3. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv-2103.03533/README.md.
-/

public import PaperLib.Analysis.ODE.BoundedLipschitzFlow
public import Papers.arxiv_2103_03533.Defs

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Cutoff Flows and A Priori Energy / Lyapunov Bounds

Radially truncated vector fields and globally Lipschitz flows on `ℓ²(ℤ; ℂ)`, together with the
energy differential inequality for dfDNLS and the logarithmic Lyapunov growth bound for dfAL.

## Main declarations

- `Papers.«arxiv-2103.03533».cutoffField`, `Papers.«arxiv-2103.03533».cutoffFlow`: radially
  truncated vector field and its globally Lipschitz flow on `LatticeL2`.
- `Papers.«arxiv-2103.03533».hasDerivAt_norm_sq_of_hasDerivAt`: derivative identity
  `d/dt ‖φ(t)‖² = 2 Re ⟪φ'(t), φ(t)⟫_ℂ`.
- `Papers.«arxiv-2103.03533».norm_sq_cutoffFlow_dnls_le`,
  `Papers.«arxiv-2103.03533».norm_sq_dnls_solution_le`: energy decay and global a priori bounds
  for dfDNLS solutions.
- `Papers.«arxiv-2103.03533».mul_norm_sq_le_of_alLyapunov_le`,
  `Papers.«arxiv-2103.03533».alLyapunov_trajectory_le`: logarithmic Lyapunov growth bound for dfAL
  solutions and coercive `ℓ²` radius bound.

## Source correspondence

- `main.tex` (`arXiv:2103.03533`), Section 2 (equations (15)–(21))
  and Section 5 (equation (47)).

## Formalization notes

- None.
-/

namespace Papers.arxiv_2103_03533

open scoped ENNReal NNReal

public section

/-- Radial Lipschitz cutoff function `max 0 (min 1 (R + 1 - ‖x‖))` on `LatticeL2`. -/
@[expose] noncomputable def radialCutoff (R : ℝ) (x : LatticeL2) : ℝ :=
  max 0 (min 1 (R + 1 - ‖x‖))

theorem radialCutoff_nonneg (R : ℝ) (x : LatticeL2) : 0 ≤ radialCutoff R x :=
  le_max_left 0 _

theorem continuous_radialCutoff (R : ℝ) : Continuous (radialCutoff R) := by
  unfold radialCutoff
  fun_prop

theorem radialCutoff_le_one (R : ℝ) (x : LatticeL2) : radialCutoff R x ≤ 1 :=
  max_le zero_le_one (min_le_left 1 _)

theorem radialCutoff_eq_one_of_norm_le {R : ℝ} {x : LatticeL2} (hx : ‖x‖ ≤ R) :
    radialCutoff R x = 1 := by
  simp only [radialCutoff]
  have h1 : 1 ≤ R + 1 - ‖x‖ := by linarith
  rw [min_eq_left h1, max_eq_right zero_le_one]

theorem radialCutoff_eq_zero_of_add_one_le_norm {R : ℝ} {x : LatticeL2} (hx : R + 1 ≤ ‖x‖) :
    radialCutoff R x = 0 := by
  simp only [radialCutoff]
  have h1 : R + 1 - ‖x‖ ≤ 0 := by linarith
  have h2 : min 1 (R + 1 - ‖x‖) ≤ 0 := (min_le_right 1 _).trans h1
  exact max_eq_left h2

theorem abs_radialCutoff_sub_le (R : ℝ) (x y : LatticeL2) :
    |radialCutoff R x - radialCutoff R y| ≤ ‖x - y‖ := by
  have hmin :
      |min 1 (R + 1 - ‖x‖) - min 1 (R + 1 - ‖y‖)| ≤
        |(R + 1 - ‖x‖) - (R + 1 - ‖y‖)| := by
    rcases le_total 1 (R + 1 - ‖x‖) with hx | hx <;>
      rcases le_total 1 (R + 1 - ‖y‖) with hy | hy
    · simp [min_eq_left hx, min_eq_left hy]
    · rw [min_eq_left hx, min_eq_right hy, abs_of_nonneg (by linarith),
        abs_of_nonneg (by linarith)]
      linarith
    · rw [min_eq_right hx, min_eq_left hy, abs_of_nonpos (by linarith),
        abs_of_nonpos (by linarith)]
      linarith
    · simp [min_eq_right hx, min_eq_right hy]
  have hmax :
      |radialCutoff R x - radialCutoff R y| ≤
        |min 1 (R + 1 - ‖x‖) - min 1 (R + 1 - ‖y‖)| := by
    dsimp [radialCutoff]
    rcases le_total 0 (min 1 (R + 1 - ‖x‖)) with hx | hx <;>
      rcases le_total 0 (min 1 (R + 1 - ‖y‖)) with hy | hy
    · simp [max_eq_right hx, max_eq_right hy]
    · rw [max_eq_right hx, max_eq_left hy, abs_of_nonneg (by linarith),
        abs_of_nonneg (by linarith)]
      linarith
    · rw [max_eq_left hx, max_eq_right hy, abs_of_nonpos (by linarith),
        abs_of_nonpos (by linarith)]
      linarith
    · simp [max_eq_left hx, max_eq_left hy]
  have hnorm : |(R + 1 - ‖x‖) - (R + 1 - ‖y‖)| = |‖y‖ - ‖x‖| := by
    congr 1
    ring
  calc
    |radialCutoff R x - radialCutoff R y|
      ≤ |min 1 (R + 1 - ‖x‖) - min 1 (R + 1 - ‖y‖)| := hmax
    _ ≤ |(R + 1 - ‖x‖) - (R + 1 - ‖y‖)| := hmin
    _ = |‖y‖ - ‖x‖| := hnorm
    _ ≤ ‖y - x‖ := abs_norm_sub_norm_le y x
    _ = ‖x - y‖ := norm_sub_rev y x

/-- Radially truncated vector field `(radialCutoff R x : ℂ) • combinedField μ γ δ g x`. -/
@[expose] noncomputable def cutoffField (μ γ δ : ℝ) (g : LatticeL2) (R : ℝ) (x : LatticeL2) :
    LatticeL2 :=
  (radialCutoff R x : ℂ) • combinedField μ γ δ g x

theorem cutoffField_eq_of_norm_le {μ γ δ : ℝ} {g : LatticeL2} {R : ℝ} {x : LatticeL2}
    (hx : ‖x‖ ≤ R) :
    cutoffField μ γ δ g R x = combinedField μ γ δ g x := by
  simp [cutoffField, radialCutoff_eq_one_of_norm_le hx]

theorem cutoffField_bounded (μ γ δ : ℝ) (g : LatticeL2) {R : ℝ} (hR : 0 ≤ R) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ x : LatticeL2, ‖cutoffField μ γ δ g R x‖ ≤ M := by
  have hR1 : 0 ≤ R + 1 := by linarith
  obtain ⟨L, hL⟩ := lipschitzOnWith_combinedField_closedBall μ γ δ g hR1
  let M : ℝ := ‖combinedField μ γ δ g 0‖ + (L : ℝ) * (R + 1)
  have hM : 0 ≤ M := by positivity
  refine ⟨M, hM, fun x ↦ ?_⟩
  rcases le_or_gt ‖x‖ (R + 1) with hx | hx
  · have hcut : ‖(radialCutoff R x : ℂ)‖ ≤ 1 := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (radialCutoff_nonneg R x)]
      exact radialCutoff_le_one R x
    have hx_mem : x ∈ Metric.closedBall (0 : LatticeL2) (R + 1) := by
      simpa [Metric.mem_closedBall, dist_zero_right] using hx
    have h0_mem : (0 : LatticeL2) ∈ Metric.closedBall (0 : LatticeL2) (R + 1) :=
      Metric.mem_closedBall_self hR1
    have hdist := hL.dist_le_mul x hx_mem 0 h0_mem
    rw [dist_eq_norm, dist_zero_right] at hdist
    have hfx : ‖combinedField μ γ δ g x‖ ≤ M := by
      calc
        ‖combinedField μ γ δ g x‖
          ≤ ‖combinedField μ γ δ g 0‖ + ‖combinedField μ γ δ g x - combinedField μ γ δ g 0‖ :=
            norm_le_insert' _ _
        _ ≤ ‖combinedField μ γ δ g 0‖ + (L : ℝ) * ‖x‖ := by linarith
        _ ≤ ‖combinedField μ γ δ g 0‖ + (L : ℝ) * (R + 1) := by gcongr
    calc
      ‖cutoffField μ γ δ g R x‖
        = ‖(radialCutoff R x : ℂ)‖ * ‖combinedField μ γ δ g x‖ := norm_smul _ _
      _ ≤ 1 * M := mul_le_mul hcut hfx (norm_nonneg _) zero_le_one
      _ = M := one_mul M
  · have hzero : radialCutoff R x = 0 := radialCutoff_eq_zero_of_add_one_le_norm hx.le
    simp [cutoffField, hzero, hM]

theorem cutoffField_locallyLipschitz (μ γ δ : ℝ) (g : LatticeL2) {R : ℝ} (hR : 0 ≤ R) :
    ∀ x : LatticeL2, ∃ r > 0, ∃ L : ℝ≥0,
      LipschitzOnWith L (cutoffField μ γ δ g R) (Metric.ball x r) := by
  have hR1 : 0 ≤ R + 1 := by linarith
  obtain ⟨L0, hL0⟩ := lipschitzOnWith_combinedField_closedBall μ γ δ g hR1
  let B : ℝ := ‖combinedField μ γ δ g 0‖ + (L0 : ℝ) * (R + 1)
  have hB : 0 ≤ B := by positivity
  let Ltot : ℝ := B + (L0 : ℝ)
  have hLtot : 0 ≤ Ltot := by positivity
  have hlip_all : LipschitzWith ⟨Ltot, hLtot⟩ (cutoffField μ γ δ g R) := by
    refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
    rw [dist_eq_norm, dist_eq_norm]
    wlog hxy : ‖x‖ ≤ ‖y‖ generalizing x y
    · rw [norm_sub_rev, norm_sub_rev x y]
      exact this y x (le_of_not_ge hxy)
    rcases le_or_gt ‖y‖ (R + 1) with hy | hy
    · have hx : ‖x‖ ≤ R + 1 := hxy.trans hy
      have hx_mem : x ∈ Metric.closedBall (0 : LatticeL2) (R + 1) := by
        simpa [Metric.mem_closedBall, dist_zero_right] using hx
      have hy_mem : y ∈ Metric.closedBall (0 : LatticeL2) (R + 1) := by
        simpa [Metric.mem_closedBall, dist_zero_right] using hy
      have h0_mem : (0 : LatticeL2) ∈ Metric.closedBall (0 : LatticeL2) (R + 1) :=
        Metric.mem_closedBall_self hR1
      have hfx_le : ‖combinedField μ γ δ g x‖ ≤ B := by
        have hd := hL0.dist_le_mul x hx_mem 0 h0_mem
        rw [dist_eq_norm, dist_zero_right] at hd
        calc
          ‖combinedField μ γ δ g x‖
            ≤ ‖combinedField μ γ δ g 0‖ + ‖combinedField μ γ δ g x - combinedField μ γ δ g 0‖ :=
              norm_le_insert' _ _
          _ ≤ ‖combinedField μ γ δ g 0‖ + (L0 : ℝ) * ‖x‖ := by linarith
          _ ≤ ‖combinedField μ γ δ g 0‖ + (L0 : ℝ) * (R + 1) := by gcongr
      have hdiff_f : ‖combinedField μ γ δ g x - combinedField μ γ δ g y‖ ≤ (L0 : ℝ) * ‖x - y‖ := by
        have hd := hL0.dist_le_mul x hx_mem y hy_mem
        simpa only [dist_eq_norm] using hd
      have hcut_y : ‖(radialCutoff R y : ℂ)‖ ≤ 1 := by
        rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (radialCutoff_nonneg R y)]
        exact radialCutoff_le_one R y
      have hsplit :
          cutoffField μ γ δ g R x - cutoffField μ γ δ g R y =
            ((radialCutoff R x - radialCutoff R y : ℝ) : ℂ) • combinedField μ γ δ g x +
              (radialCutoff R y : ℂ) • (combinedField μ γ δ g x - combinedField μ γ δ g y) := by
        dsimp [cutoffField]
        module
      rw [hsplit]
      calc
        ‖((radialCutoff R x - radialCutoff R y : ℝ) : ℂ) • combinedField μ γ δ g x +
            (radialCutoff R y : ℂ) • (combinedField μ γ δ g x - combinedField μ γ δ g y)‖
          ≤ ‖((radialCutoff R x - radialCutoff R y : ℝ) : ℂ) • combinedField μ γ δ g x‖ +
              ‖(radialCutoff R y : ℂ) • (combinedField μ γ δ g x - combinedField μ γ δ g y)‖ :=
            norm_add_le _ _
        _ = |radialCutoff R x - radialCutoff R y| * ‖combinedField μ γ δ g x‖ +
              ‖(radialCutoff R y : ℂ)‖ * ‖combinedField μ γ δ g x - combinedField μ γ δ g y‖ := by
            rw [norm_smul, norm_smul, Complex.norm_real, Real.norm_eq_abs]
        _ ≤ ‖x - y‖ * B + 1 * ((L0 : ℝ) * ‖x - y‖) := by
            gcongr
            exact abs_radialCutoff_sub_le R x y
        _ = Ltot * ‖x - y‖ := by
            dsimp [Ltot]
            ring
    · have hcut_y0 : radialCutoff R y = 0 := radialCutoff_eq_zero_of_add_one_le_norm hy.le
      rcases le_or_gt ‖x‖ (R + 1) with hx | hx
      · have hx_mem : x ∈ Metric.closedBall (0 : LatticeL2) (R + 1) := by
          simpa [Metric.mem_closedBall, dist_zero_right] using hx
        have h0_mem : (0 : LatticeL2) ∈ Metric.closedBall (0 : LatticeL2) (R + 1) :=
          Metric.mem_closedBall_self hR1
        have hfx_le : ‖combinedField μ γ δ g x‖ ≤ B := by
          have hd := hL0.dist_le_mul x hx_mem 0 h0_mem
          rw [dist_eq_norm, dist_zero_right] at hd
          calc
            ‖combinedField μ γ δ g x‖
              ≤ ‖combinedField μ γ δ g 0‖ + ‖combinedField μ γ δ g x - combinedField μ γ δ g 0‖ :=
                norm_le_insert' _ _
            _ ≤ ‖combinedField μ γ δ g 0‖ + (L0 : ℝ) * ‖x‖ := by linarith
            _ ≤ ‖combinedField μ γ δ g 0‖ + (L0 : ℝ) * (R + 1) := by gcongr
        have hy_zero : cutoffField μ γ δ g R y = 0 := by simp [cutoffField, hcut_y0]
        rw [hy_zero, sub_zero]
        calc
          ‖cutoffField μ γ δ g R x‖
            = |radialCutoff R x - radialCutoff R y| * ‖combinedField μ γ δ g x‖ := by
                rw [hcut_y0, sub_zero, abs_of_nonneg (radialCutoff_nonneg R x),
                  cutoffField, norm_smul, Complex.norm_real, Real.norm_eq_abs,
                  abs_of_nonneg (radialCutoff_nonneg R x)]
          _ ≤ ‖x - y‖ * B := by
                gcongr
                exact abs_radialCutoff_sub_le R x y
          _ ≤ Ltot * ‖x - y‖ := by
                dsimp [Ltot]
                nlinarith [norm_nonneg (x - y), show (0 : ℝ) ≤ L0 from L0.coe_nonneg]
      · have hcut_x0 : radialCutoff R x = 0 := radialCutoff_eq_zero_of_add_one_le_norm hx.le
        simp only [cutoffField, hcut_x0, hcut_y0, Complex.ofReal_zero, zero_smul, sub_zero,
          norm_zero]
        exact mul_nonneg hLtot (norm_nonneg _)
  exact fun x ↦ ⟨1, zero_lt_one, ⟨Ltot, hLtot⟩, hlip_all.lipschitzOnWith⟩

/-- Global flow of the radially truncated vector field `cutoffField μ γ δ g R`. -/
noncomputable def cutoffFlow (μ γ δ : ℝ) (g : LatticeL2) {R : ℝ} (hR : 0 ≤ R) :
    LatticeL2 → ℝ → LatticeL2 :=
  ODE.boundedLipschitzFlow (cutoffField μ γ δ g R)
    (cutoffField_locallyLipschitz μ γ δ g hR)
    (cutoffField_bounded μ γ δ g hR)

theorem cutoffFlow_zero (μ γ δ : ℝ) (g : LatticeL2) {R : ℝ} (hR : 0 ≤ R) (x : LatticeL2) :
    cutoffFlow μ γ δ g hR x 0 = x :=
  ODE.boundedLipschitzFlow_zero _ _ _ x

theorem hasDerivAt_cutoffFlow (μ γ δ : ℝ) (g : LatticeL2) {R : ℝ} (hR : 0 ≤ R)
    (x : LatticeL2) (t : ℝ) :
    HasDerivAt (cutoffFlow μ γ δ g hR x)
      (cutoffField μ γ δ g R (cutoffFlow μ γ δ g hR x t)) t :=
  ODE.hasDerivAt_boundedLipschitzFlow _ _ _ x t

theorem eq_cutoffFlow (μ γ δ : ℝ) (g : LatticeL2) {R : ℝ} (hR : 0 ≤ R)
    {φ : ℝ → LatticeL2}
    (hφ : ∀ t, HasDerivAt φ (cutoffField μ γ δ g R (φ t)) t) :
    φ = cutoffFlow μ γ δ g hR (φ 0) :=
  ODE.eq_boundedLipschitzFlow _ _ _ hφ

theorem continuous_cutoffFlow_eval (μ γ δ : ℝ) (g : LatticeL2) {R : ℝ} (hR : 0 ≤ R)
    (t : ℝ) :
    Continuous (fun x ↦ cutoffFlow μ γ δ g hR x t) :=
  (ODE.continuous_boundedLipschitzFlow _ _ _).comp
    (Continuous.prodMk continuous_id continuous_const)

/-- Derivative of `t ↦ ‖φ t‖ ^ 2` along a differentiable curve `φ : ℝ → LatticeL2`. -/
theorem hasDerivAt_norm_sq_of_hasDerivAt {φ φ' : ℝ → LatticeL2} {t : ℝ}
    (hφ : HasDerivAt φ (φ' t) t) :
    HasDerivAt (fun s ↦ ‖φ s‖ ^ 2) (2 * RCLike.re (inner ℂ (φ' t) (φ t))) t := by
  have hinner : HasDerivAt (fun s ↦ inner ℂ (φ s) (φ s))
      (inner ℂ (φ t) (φ' t) + inner ℂ (φ' t) (φ t)) t :=
    hφ.inner ℂ hφ
  have hre : HasDerivAt (fun s ↦ RCLike.re (inner ℂ (φ s) (φ s)))
      (RCLike.re (inner ℂ (φ t) (φ' t) + inner ℂ (φ' t) (φ t))) t :=
    Complex.reCLM.hasFDerivAt.comp_hasDerivAt t hinner
  have heq_fn : (fun s ↦ ‖φ s‖ ^ 2) = (fun s ↦ RCLike.re (inner ℂ (φ s) (φ s))) := by
    ext s
    rw [inner_self_eq_norm_sq_to_K, RCLike.ofReal_eq_complex_ofReal]
    norm_cast
  have heq_d : RCLike.re (inner ℂ (φ t) (φ' t) + inner ℂ (φ' t) (φ t)) =
      2 * RCLike.re (inner ℂ (φ' t) (φ t)) := by
    have hc : RCLike.re (inner ℂ (φ t) (φ' t)) = RCLike.re (inner ℂ (φ' t) (φ t)) := by
      rw [← inner_conj_symm]
      simp only [RCLike.re_to_complex, Complex.conj_re]
    rw [map_add, hc]
    ring
  rw [heq_fn, ← heq_d]
  exact hre

/-- Inner-product dissipation estimate for the dfDNLS vector field `dnlsField γ δ g`. -/
theorem re_inner_dnlsField_le {γ δ : ℝ} (g x : LatticeL2) :
    RCLike.re (inner ℂ (dnlsField γ δ g x) x) ≤ -δ * ‖x‖ ^ 2 + ‖g‖ * ‖x‖ := by
  have hsplit :
      dnlsField γ δ g x =
        -Complex.I • neighborSum x + combinedNonlin 0 γ x - (δ : ℂ) • x - Complex.I • g :=
    rfl
  have hnonlin : RCLike.re (inner ℂ (combinedNonlin 0 γ x) x) = 0 := by
    rw [inner_eq_tsum]
    have hterm : ∀ n : ℤ, RCLike.re (inner ℂ (combinedNonlin 0 γ x n) (x n)) = 0 := by
      intro n
      simp only [combinedNonlin_apply, Complex.ofReal_zero, zero_mul, zero_add]
      have hassoc :
          -Complex.I * ((γ : ℂ) * ((‖x n‖ ^ 2 : ℝ) : ℂ) * x n) =
            (-Complex.I * ((γ : ℂ) * ((‖x n‖ ^ 2 : ℝ) : ℂ))) * x n := by ring
      rw [hassoc, ← smul_eq_mul, inner_smul_left, inner_self_eq_norm_sq_to_K,
        RCLike.ofReal_eq_complex_ofReal]
      norm_cast
      simp only [RCLike.re_to_complex, map_mul, map_neg, Complex.conj_I, Complex.conj_ofReal,
        Complex.mul_re, Complex.mul_im, Complex.neg_re, Complex.neg_im, Complex.I_re,
        Complex.I_im, Complex.ofReal_re, Complex.ofReal_im]
      ring
    have hzero : (fun n : ℤ ↦ RCLike.re (inner ℂ (combinedNonlin 0 γ x n) (x n))) = 0 :=
      funext hterm
    have hre_tsum :
        RCLike.re (∑' n : ℤ, inner ℂ (combinedNonlin 0 γ x n) (x n)) =
          ∑' n : ℤ, RCLike.re (inner ℂ (combinedNonlin 0 γ x n) (x n)) :=
      Complex.reCLM.map_tsum (by
        have h1 : Summable (fun n : ℤ ↦ ‖combinedNonlin 0 γ x n‖ * ‖x n‖) :=
          ((summable_norm_sq (combinedNonlin 0 γ x)).add (summable_norm_sq x)).of_nonneg_of_le
            (fun _ ↦ by positivity)
            (fun n ↦ by nlinarith [sq_nonneg (‖combinedNonlin 0 γ x n‖ - ‖x n‖)])
        exact Summable.of_norm_bounded h1 fun n ↦ norm_inner_le_norm _ _)
    rw [hre_tsum, hzero]
    exact tsum_zero
  have hdamp : RCLike.re (inner ℂ ((δ : ℂ) • x) x) = δ * ‖x‖ ^ 2 := by
    rw [inner_smul_left, inner_self_eq_norm_sq_to_K, RCLike.ofReal_eq_complex_ofReal,
      Complex.conj_ofReal]
    norm_cast
  have hforce : RCLike.re (inner ℂ (Complex.I • g) x) ≥ -‖g‖ * ‖x‖ := by
    have habs : |RCLike.re (inner ℂ (Complex.I • g) x)| ≤ ‖g‖ * ‖x‖ := by
      calc
        |RCLike.re (inner ℂ (Complex.I • g) x)|
          ≤ ‖inner ℂ (Complex.I • g) x‖ := Complex.abs_re_le_norm _
        _ ≤ ‖Complex.I • g‖ * ‖x‖ := norm_inner_le_norm _ _
        _ = ‖g‖ * ‖x‖ := by rw [norm_smul, Complex.norm_I, one_mul]
    linarith [(abs_le.mp habs).1]
  rw [hsplit, inner_sub_left, inner_sub_left, inner_add_left,
    map_sub, map_sub, map_add, re_inner_neg_I_neighborSum_self, hnonlin, hdamp]
  linarith

/-- Energy differential inequality for dfDNLS trajectories (`main.tex` equation (20)). -/
theorem hasDerivAt_norm_sq_dnls_le {γ δ : ℝ} (hδ : 0 < δ) {g : LatticeL2}
    {φ : ℝ → LatticeL2} {c : ℝ → ℝ} {t : ℝ}
    (hc0 : 0 ≤ c t) (hφ : HasDerivAt φ ((c t : ℂ) • dnlsField γ δ g (φ t)) t) :
    ∃ d : ℝ, HasDerivAt (fun s ↦ ‖φ s‖ ^ 2) d t ∧
      d ≤ c t * (-δ * ‖φ t‖ ^ 2 + (1 / δ) * ‖g‖ ^ 2) := by
  refine ⟨2 * RCLike.re (inner ℂ ((c t : ℂ) • dnlsField γ δ g (φ t)) (φ t)),
    hasDerivAt_norm_sq_of_hasDerivAt (φ' := fun s ↦ (c s : ℂ) • dnlsField γ δ g (φ s)) hφ, ?_⟩
  have hre :
      RCLike.re (inner ℂ ((c t : ℂ) • dnlsField γ δ g (φ t)) (φ t)) =
        c t * RCLike.re (inner ℂ (dnlsField γ δ g (φ t)) (φ t)) := by
    rw [inner_smul_left, Complex.conj_ofReal]
    simp only [RCLike.re_to_complex, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero]
  rw [hre]
  have hfield := re_inner_dnlsField_le (γ := γ) (δ := δ) g (φ t)
  have hyoung : 2 * (-δ * ‖φ t‖ ^ 2 + ‖g‖ * ‖φ t‖) ≤ -δ * ‖φ t‖ ^ 2 + (1 / δ) * ‖g‖ ^ 2 := by
    have hsq : 0 ≤ (δ * ‖φ t‖ - ‖g‖) ^ 2 := sq_nonneg _
    have hmul : 2 * ‖g‖ * ‖φ t‖ ≤ δ * ‖φ t‖ ^ 2 + (1 / δ) * ‖g‖ ^ 2 := by
      have h1 : 2 * δ * ‖g‖ * ‖φ t‖ ≤ δ ^ 2 * ‖φ t‖ ^ 2 + ‖g‖ ^ 2 := by nlinarith
      have h2 := div_le_div_of_nonneg_right h1 hδ.le
      calc
        2 * ‖g‖ * ‖φ t‖ = (2 * δ * ‖g‖ * ‖φ t‖) / δ := by field_simp [hδ.ne']
        _ ≤ (δ ^ 2 * ‖φ t‖ ^ 2 + ‖g‖ ^ 2) / δ := h2
        _ = δ * ‖φ t‖ ^ 2 + (1 / δ) * ‖g‖ ^ 2 := by field_simp [hδ.ne']
    linarith
  nlinarith

/-- Uniform a priori norm-squared bound for radially truncated dfDNLS trajectories. -/
theorem norm_sq_cutoffFlow_dnls_le {γ δ R : ℝ} (hδ : 0 < δ) (hR : 0 ≤ R) (g x : LatticeL2)
    {t : ℝ} (ht : 0 ≤ t) :
    ‖cutoffFlow 0 γ δ g hR x t‖ ^ 2 ≤ ‖x‖ ^ 2 + (4 / δ ^ 2) * ‖g‖ ^ 2 := by
  let f : ℝ → LatticeL2 := cutoffFlow 0 γ δ g hR x
  obtain ⟨φ, hφ_eq, hφ0_eq, hφ⟩ :
      ∃ φ : ℝ → LatticeL2, φ = f ∧ φ 0 = x ∧
        ∀ s, HasDerivAt φ ((radialCutoff R (φ s) : ℂ) • dnlsField γ δ g (φ s)) s :=
    ⟨f, rfl, cutoffFlow_zero 0 γ δ g hR x, fun s ↦ hasDerivAt_cutoffFlow 0 γ δ g hR x s⟩
  change ‖f t‖ ^ 2 ≤ ‖x‖ ^ 2 + (4 / δ ^ 2) * ‖g‖ ^ 2
  rw [← hφ_eq]
  let K : ℝ := (1 / δ) * ‖g‖ ^ 2
  let B : ℝ := max (‖x‖ ^ 2) (K / δ)
  have hφ0 : ‖φ 0‖ ^ 2 ≤ B := by
    rw [hφ0_eq]
    exact le_max_left _ _
  have hbar : ‖φ t‖ ^ 2 ≤ B := by
    by_contra hgt_t
    push Not at hgt_t
    let S := {s ∈ Set.Icc 0 t | ‖φ s‖ ^ 2 ≤ B}
    have hS_ne : S.Nonempty := ⟨0, ⟨le_rfl, ht⟩, hφ0⟩
    have hS_closed : IsClosed S :=
      isClosed_Icc.inter (isClosed_le ((continuous_iff_continuousAt.mpr
        fun u ↦ (hφ u).continuousAt).norm.pow 2) continuous_const)
    have hS_comp : IsCompact S := isCompact_Icc.of_isClosed_subset hS_closed (fun _ h ↦ h.1)
    obtain ⟨t₀, ht₀_mem, ht₀_max⟩ := hS_comp.exists_isMaxOn hS_ne continuousOn_id
    have ht₀_lt : t₀ < t := by
      rcases eq_or_lt_of_le ht₀_mem.1.2 with rfl | hlt
      · linarith [ht₀_mem.2]
      · exact hlt
    have hgt_on : ∀ s ∈ Set.Ioc t₀ t, B < ‖φ s‖ ^ 2 := by
      intro s hs
      by_contra hle_s
      push Not at hle_s
      have hs_mem : s ∈ S := ⟨⟨ht₀_mem.1.1.trans hs.1.le, hs.2⟩, hle_s⟩
      exact not_lt_of_ge (ht₀_max hs_mem) hs.1
    have hcont_norm : ContinuousOn (fun s ↦ ‖φ s‖ ^ 2) (Set.Icc t₀ t) :=
      ((continuous_iff_continuousAt.mpr fun u ↦ (hφ u).continuousAt).norm.pow 2).continuousOn
    have hdiff_norm : DifferentiableOn ℝ (fun s ↦ ‖φ s‖ ^ 2) (interior (Set.Icc t₀ t)) := by
      rw [interior_Icc]
      exact fun s _ ↦ (hasDerivAt_norm_sq_dnls_le (c := fun u ↦ radialCutoff R (φ u)) hδ
        (radialCutoff_nonneg R (φ s)) (hφ s)).choose_spec.1.differentiableAt.differentiableWithinAt
    have hnonpos : ∀ s ∈ interior (Set.Icc t₀ t), deriv (fun u ↦ ‖φ u‖ ^ 2) s ≤ 0 := by
      rw [interior_Icc]
      intro s hs
      obtain ⟨d, hd1, hd2⟩ := hasDerivAt_norm_sq_dnls_le (c := fun u ↦ radialCutoff R (φ u)) hδ
        (radialCutoff_nonneg R (φ s)) (hφ s)
      rw [hd1.deriv]
      have hK_le : K / δ < ‖φ s‖ ^ 2 :=
        (le_max_right _ _).trans_lt (hgt_on s ⟨hs.1, hs.2.le⟩)
      have hneg : -δ * ‖φ s‖ ^ 2 + K ≤ 0 := by
        have hlt := (div_lt_iff₀ hδ).mp hK_le
        linarith
      exact hd2.trans (mul_nonpos_of_nonneg_of_nonpos (radialCutoff_nonneg R (φ s)) hneg)
    have hanti := antitoneOn_of_deriv_nonpos (convex_Icc t₀ t) hcont_norm hdiff_norm hnonpos
      (Set.left_mem_Icc.mpr ht₀_lt.le) (Set.right_mem_Icc.mpr ht₀_lt.le) ht₀_lt.le
    linarith [ht₀_mem.2]
  have hK_le : K / δ ≤ (4 / δ ^ 2) * ‖g‖ ^ 2 := by
    dsimp [K]
    have h1_4 : (1 : ℝ) / δ ^ 2 ≤ 4 / δ ^ 2 := by gcongr; norm_num
    calc
      (1 / δ * ‖g‖ ^ 2) / δ = (1 / δ ^ 2) * ‖g‖ ^ 2 := by ring
      _ ≤ (4 / δ ^ 2) * ‖g‖ ^ 2 := mul_le_mul_of_nonneg_right h1_4 (sq_nonneg _)
  have hmax_le : B ≤ ‖x‖ ^ 2 + (4 / δ ^ 2) * ‖g‖ ^ 2 := by
    dsimp [B]
    refine max_le ?_ ?_
    · linarith [show 0 ≤ (4 / δ ^ 2) * ‖g‖ ^ 2 by positivity]
    · linarith [sq_nonneg ‖x‖]
  exact hbar.trans hmax_le

/-- Global a priori norm-squared bound for dfDNLS solutions on `[0, ∞)` (`main.tex` eq. (47)). -/
theorem norm_sq_dnls_solution_le {γ δ : ℝ} (hδ : 0 < δ) {g : LatticeL2}
    {φ : ℝ → LatticeL2} (hφ : ∀ t ≥ 0, HasDerivAt φ (dnlsField γ δ g (φ t)) t)
    {t : ℝ} (ht : 0 ≤ t) :
    ‖φ t‖ ^ 2 ≤
      ‖φ 0‖ ^ 2 * Real.exp (-δ * t) +
        (4 / δ ^ 2) * ‖g‖ ^ 2 * (1 - Real.exp (-δ * t)) := by
  let K : ℝ := (1 / δ) * ‖g‖ ^ 2
  let w : ℝ → ℝ := fun s ↦ Real.exp (δ * s) * (‖φ s‖ ^ 2 - K / δ)
  have hw_deriv : ∀ s ≥ 0, ∃ w' : ℝ, HasDerivAt w w' s ∧ w' ≤ 0 := by
    intro s hs
    obtain ⟨d, hd, hd_le⟩ := hasDerivAt_norm_sq_dnls_le (c := fun _ ↦ (1 : ℝ)) hδ zero_le_one
      (by simpa only [Complex.ofReal_one, one_smul] using hφ s hs)
    have hexp : HasDerivAt (fun u ↦ Real.exp (δ * u)) (Real.exp (δ * s) * δ) s := by
      simpa only [Function.comp_def, id_eq, mul_one] using ((hasDerivAt_id s).const_mul δ).exp
    refine ⟨Real.exp (δ * s) * δ * (‖φ s‖ ^ 2 - K / δ) + Real.exp (δ * s) * d,
      hexp.mul (hd.sub_const (K / δ)), ?_⟩
    have hK_eq : δ * (K / δ) = K := mul_div_cancel₀ K hδ.ne'
    have hpos_exp : 0 ≤ Real.exp (δ * s) := (Real.exp_pos _).le
    have hlin : δ * (‖φ s‖ ^ 2 - K / δ) + d ≤ 0 := by
      dsimp [K] at hK_eq ⊢
      linarith
    calc
      Real.exp (δ * s) * δ * (‖φ s‖ ^ 2 - K / δ) + Real.exp (δ * s) * d
        = Real.exp (δ * s) * (δ * (‖φ s‖ ^ 2 - K / δ) + d) := by ring
      _ ≤ Real.exp (δ * s) * 0 := mul_le_mul_of_nonneg_left hlin hpos_exp
      _ = 0 := mul_zero _
  have hw_anti : w t ≤ w 0 := by
    have hcont : ContinuousOn w (Set.Icc 0 t) := fun s hs ↦
      (hw_deriv s hs.1).choose_spec.1.continuousAt.continuousWithinAt
    have hdiff : DifferentiableOn ℝ w (interior (Set.Icc 0 t)) := by
      rw [interior_Icc]
      exact fun s hs ↦ (hw_deriv s hs.1.le).choose_spec.1.differentiableAt.differentiableWithinAt
    have hnonpos : ∀ s ∈ interior (Set.Icc 0 t), deriv w s ≤ 0 := by
      rw [interior_Icc]
      intro s hs
      obtain ⟨w', hw'1, hw'2⟩ := hw_deriv s hs.1.le
      rw [hw'1.deriv]
      exact hw'2
    exact antitoneOn_of_deriv_nonpos (convex_Icc 0 t) hcont hdiff hnonpos
      (Set.left_mem_Icc.mpr ht) (Set.right_mem_Icc.mpr ht) ht
  dsimp [w] at hw_anti
  simp only [mul_zero, Real.exp_zero, one_mul] at hw_anti
  have hexp_inv : (Real.exp (δ * t))⁻¹ = Real.exp (-δ * t) := by
    rw [← Real.exp_neg]
    ring_nf
  have h1 : ‖φ t‖ ^ 2 - K / δ ≤ (‖φ 0‖ ^ 2 - K / δ) * Real.exp (-δ * t) := by
    have hmul := mul_le_mul_of_nonneg_left hw_anti (inv_nonneg.mpr (Real.exp_pos (δ * t)).le)
    rw [← mul_assoc, inv_mul_cancel₀ (Real.exp_pos (δ * t)).ne', one_mul, hexp_inv,
      mul_comm] at hmul
    exact hmul
  have hK_le : K / δ ≤ (4 / δ ^ 2) * ‖g‖ ^ 2 := by
    dsimp [K]
    have h1_4 : (1 : ℝ) / δ ^ 2 ≤ 4 / δ ^ 2 := by gcongr; norm_num
    calc
      (1 / δ * ‖g‖ ^ 2) / δ = (1 / δ ^ 2) * ‖g‖ ^ 2 := by ring
      _ ≤ (4 / δ ^ 2) * ‖g‖ ^ 2 := mul_le_mul_of_nonneg_right h1_4 (sq_nonneg _)
  have h1m_nonneg : 0 ≤ 1 - Real.exp (-δ * t) := by
    have : Real.exp (-δ * t) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
    linarith
  calc
    ‖φ t‖ ^ 2 ≤ ‖φ 0‖ ^ 2 * Real.exp (-δ * t) + (K / δ) * (1 - Real.exp (-δ * t)) := by linarith
    _ ≤ ‖φ 0‖ ^ 2 * Real.exp (-δ * t) + ((4 / δ ^ 2) * ‖g‖ ^ 2) * (1 - Real.exp (-δ * t)) := by
        gcongr
    _ = ‖φ 0‖ ^ 2 * Real.exp (-δ * t) + (4 / δ ^ 2) * ‖g‖ ^ 2 * (1 - Real.exp (-δ * t)) := by ring

/-- Coercive `ℓ²` bound from `alLyapunov μ x ≤ B`: `μ * ‖x‖ ^ 2 ≤ Real.exp B * B` for `0 < μ`. -/
theorem mul_norm_sq_le_of_alLyapunov_le {μ B : ℝ} (hμ : 0 < μ) {x : LatticeL2}
    (hx : alLyapunov μ x ≤ B) :
    μ * ‖x‖ ^ 2 ≤ Real.exp B * B := by
  have hB : 0 ≤ B := by
    have h0 : 0 ≤ alLyapunov μ x :=
      tsum_nonneg fun n ↦ Real.log_nonneg (by nlinarith [sq_nonneg ‖x n‖])
    exact h0.trans hx
  rw [norm_sq_eq_tsum, ← tsum_mul_left]
  have hterm : ∀ n : ℤ, μ * ‖x n‖ ^ 2 ≤ Real.exp B * Real.log (1 + μ * ‖x n‖ ^ 2) := by
    intro n
    let y : ℝ := μ * ‖x n‖ ^ 2
    have hy : 0 ≤ y := by positivity
    have hpos : 0 < 1 + y := by linarith
    have hlog_le_B : Real.log (1 + y) ≤ B := by
      have hle_sum : Real.log (1 + y) ≤ alLyapunov μ x :=
        (summable_log_one_add_mul hμ.le x).le_tsum n
          fun k _ ↦ Real.log_nonneg (by nlinarith [sq_nonneg ‖x k‖])
      exact hle_sum.trans hx
    have h1y_le : 1 + y ≤ Real.exp B := by
      have hexp := Real.exp_le_exp.mpr hlog_le_B
      rwa [Real.exp_log hpos] at hexp
    have hy_le : y ≤ (1 + y) * Real.log (1 + y) := by
      have hinv := Real.log_le_sub_one_of_pos (inv_pos.mpr hpos)
      rw [Real.log_inv] at hinv
      have hmul := mul_le_mul_of_nonneg_left hinv hpos.le
      have hid : (1 + y) * ((1 + y)⁻¹ - 1) = -y := by
        field_simp [hpos.ne']
        ring
      rw [hid] at hmul
      linarith
    exact hy_le.trans (mul_le_mul_of_nonneg_right h1y_le (Real.log_nonneg (by linarith)))
  have hsum_le :
      (∑' n : ℤ, μ * ‖x n‖ ^ 2) ≤ ∑' n : ℤ, Real.exp B * Real.log (1 + μ * ‖x n‖ ^ 2) :=
    ((summable_norm_sq x).mul_left μ).tsum_le_tsum hterm
      ((summable_log_one_add_mul hμ.le x).mul_left (Real.exp B))
  have hrhs : (∑' n : ℤ, Real.exp B * Real.log (1 + μ * ‖x n‖ ^ 2)) =
      Real.exp B * alLyapunov μ x := tsum_mul_left
  rw [hrhs] at hsum_le
  exact hsum_le.trans (mul_le_mul_of_nonneg_left hx (Real.exp_pos B).le)

private lemma alLyapunov_term_eq {μ δ : ℝ} (hμ : 0 < μ) (g x : LatticeL2) (cs : ℝ) (n : ℤ) :
    (2 * μ * RCLike.re (inner ℂ (((cs : ℂ) • alField μ δ g x) n) (x n))) /
        (1 + μ * ‖x n‖ ^ 2) =
      2 * μ * cs * RCLike.re (inner ℂ (-Complex.I * (x (n + 1) + x (n - 1))) (x n)) +
        (2 * μ * cs * RCLike.re (inner ℂ (-(δ : ℂ) * x n - Complex.I * g n) (x n))) /
          (1 + μ * ‖x n‖ ^ 2) := by
  have hden : 1 + μ * ‖x n‖ ^ 2 ≠ 0 := by positivity
  have hsmul_apply :
      ((cs : ℂ) • alField μ δ g x) n = (cs : ℂ) * alField μ δ g x n := rfl
  rw [hsmul_apply, alField_apply]
  have hal_rew :
      (cs : ℂ) *
          (-Complex.I * (x (n + 1) + x (n - 1)) +
            -Complex.I * ((μ : ℂ) * ((‖x n‖ ^ 2 : ℝ) : ℂ) * (x (n + 1) + x (n - 1))) -
            (δ : ℂ) * x n - Complex.I * g n) =
        (cs : ℂ) • (((1 + μ * ‖x n‖ ^ 2 : ℝ) : ℂ) •
          (-Complex.I * (x (n + 1) + x (n - 1))) +
          (-(δ : ℂ) * x n - Complex.I * g n)) := by
    simp only [smul_eq_mul]
    push_cast
    ring
  rw [hal_rew, inner_smul_left, inner_add_left,
    inner_smul_left, Complex.conj_ofReal, Complex.conj_ofReal]
  simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
    Complex.add_re, RCLike.re_to_complex]
  field_simp [hden]

/-- Growth bound for `alLyapunov μ (ψ t)` along any dfAL or truncated dfAL trajectory
(`0 ≤ c s ≤ 1`). -/
theorem alLyapunov_trajectory_le {μ δ : ℝ} (hμ : 0 < μ) (hδ : 0 < δ) {g : LatticeL2}
    {ψ : ℝ → LatticeL2} {c : ℝ → ℝ}
    (hc_cont : Continuous c) (hc0 : ∀ s, 0 ≤ c s) (hc1 : ∀ s, c s ≤ 1)
    (hψ : ∀ s, HasDerivAt ψ ((c s : ℂ) • alField μ δ g (ψ s)) s)
    {t : ℝ} (ht : 0 ≤ t) :
    alLyapunov μ (ψ t) ≤ alLyapunov μ (ψ 0) + (2 * μ / δ) * ‖g‖ ^ 2 * t := by
  have hcont_ψ : Continuous ψ := continuous_iff_continuousAt.mpr fun s ↦ (hψ s).continuousAt
  obtain ⟨R, hR⟩ :=
    (isCompact_Icc.image_of_continuousOn hcont_ψ.continuousOn).isBounded.subset_closedBall
      (0 : LatticeL2)
  have hR_nonneg : 0 ≤ max R 0 := le_max_right R 0
  let R₀ := max R 0
  have hψ_bdd : ∀ s ∈ Set.Icc 0 t, ‖ψ s‖ ≤ R₀ := by
    intro s hs
    have hmem := hR ⟨s, hs, rfl⟩
    simp only [Metric.mem_closedBall, dist_zero_right] at hmem
    exact hmem.trans (le_max_left R 0)
  let S : ℕ → ℝ → ℝ := fun N s ↦
    ∑ n ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), Real.log (1 + μ * ‖ψ s n‖ ^ 2)
  have hS_bound : ∀ N : ℕ,
      S N t - S N 0 ≤
        (2 * μ / δ) * ‖g‖ ^ 2 * t +
          ∫ s in (0 : ℝ)..t, 2 * μ * R₀ * (‖ψ s ((N : ℤ) + 1)‖ + ‖ψ s (-(N : ℤ) - 1)‖) := by
    intro N
    let F : Finset ℤ := Finset.Icc (-(N : ℤ)) (N : ℤ)
    let term : ℤ → ℝ → ℝ := fun n s ↦ Real.log (1 + μ * ‖ψ s n‖ ^ 2)
    let term' : ℤ → ℝ → ℝ := fun n s ↦
      (2 * μ * RCLike.re (inner ℂ (((c s : ℂ) • alField μ δ g (ψ s)) n) (ψ s n))) /
        (1 + μ * ‖ψ s n‖ ^ 2)
    have hterm_deriv : ∀ n s, HasDerivAt (term n) (term' n s) s := by
      intro n s
      let ev : LatticeL2 →L[ℂ] ℂ := lp.evalCLM ℂ (fun _ : ℤ ↦ ℂ) 2 n
      have hcoord : HasDerivAt (fun u ↦ ψ u n) (((c s : ℂ) • alField μ δ g (ψ s)) n) s :=
        ((ev.restrictScalars ℝ).hasFDerivAt (x := ψ s)).comp_hasDerivAt s (hψ s)
      have hnsq : HasDerivAt (fun u ↦ ‖ψ u n‖ ^ 2)
          (2 * RCLike.re (inner ℂ (((c s : ℂ) • alField μ δ g (ψ s)) n) (ψ s n))) s := by
        have hinner := hcoord.inner ℂ hcoord
        have hre := Complex.reCLM.hasFDerivAt.comp_hasDerivAt s hinner
        have heq_fn : (fun u ↦ ‖ψ u n‖ ^ 2) = (fun u ↦ RCLike.re (inner ℂ (ψ u n) (ψ u n))) := by
          ext u
          rw [inner_self_eq_norm_sq_to_K, RCLike.ofReal_eq_complex_ofReal]
          norm_cast
        have heq_d :
            RCLike.re (inner ℂ (ψ s n) (((c s : ℂ) • alField μ δ g (ψ s)) n) +
                inner ℂ (((c s : ℂ) • alField μ δ g (ψ s)) n) (ψ s n)) =
              2 * RCLike.re (inner ℂ (((c s : ℂ) • alField μ δ g (ψ s)) n) (ψ s n)) := by
          have hc :
              RCLike.re (inner ℂ (ψ s n) (((c s : ℂ) • alField μ δ g (ψ s)) n)) =
                RCLike.re (inner ℂ (((c s : ℂ) • alField μ δ g (ψ s)) n) (ψ s n)) := by
            rw [← inner_conj_symm]
            simp only [RCLike.re_to_complex, Complex.conj_re]
          rw [map_add, hc]
          ring
        rw [heq_fn, ← heq_d]
        exact hre
      have harg : HasDerivAt (fun u ↦ 1 + μ * ‖ψ u n‖ ^ 2)
          (μ * (2 * RCLike.re (inner ℂ (((c s : ℂ) • alField μ δ g (ψ s)) n) (ψ s n)))) s :=
        (hnsq.const_mul μ).const_add 1
      have hpos : 1 + μ * ‖ψ s n‖ ^ 2 ≠ 0 := by positivity
      have hlog := (Real.hasDerivAt_log hpos).comp s harg
      refine hlog.congr_deriv ?_
      dsimp [term']
      ring
    have hS_deriv : ∀ s, HasDerivAt (S N) (∑ n ∈ F, term' n s) s := by
      intro s
      have hsum := HasDerivAt.sum (u := F) fun n _ ↦ hterm_deriv n s
      have hfn : (∑ n ∈ F, term n) = S N := by
        ext u
        simp [S, F, term]
      rwa [hfn] at hsum
    have hS_deriv_le : ∀ s ∈ Set.Icc 0 t,
        ∑ n ∈ F, term' n s ≤
          (2 * μ / δ) * ‖g‖ ^ 2 +
            2 * μ * R₀ * (‖ψ s ((N : ℤ) + 1)‖ + ‖ψ s (-(N : ℤ) - 1)‖) := by
      intro s hs
      have hcs0 : 0 ≤ c s := hc0 s
      have hcs1 : c s ≤ 1 := hc1 s
      have hψs_R : ‖ψ s‖ ≤ R₀ := hψ_bdd s hs
      let bnd : ℤ → ℝ := fun n ↦
        2 * μ * c s * RCLike.re (inner ℂ (-Complex.I * (ψ s (n + 1) + ψ s (n - 1))) (ψ s n))
      let rem : ℤ → ℝ := fun n ↦
        (2 * μ * c s * RCLike.re (inner ℂ (-(δ : ℂ) * ψ s n - Complex.I * g n) (ψ s n))) /
          (1 + μ * ‖ψ s n‖ ^ 2)
      have hterm_eq : ∀ n : ℤ, term' n s = bnd n + rem n := fun n ↦
        alLyapunov_term_eq hμ g (ψ s) (c s) n
      rw [Finset.sum_congr rfl (fun n _ ↦ hterm_eq n), Finset.sum_add_distrib]
      have hskew : ∀ m : ℤ,
          RCLike.re (inner ℂ (-Complex.I * ψ s (m + 1)) (ψ s m)) +
            RCLike.re (inner ℂ (-Complex.I * ψ s m) (ψ s (m + 1))) = 0 := by
        intro m
        rw [RCLike.inner_apply, RCLike.inner_apply]
        simp only [RCLike.re_to_complex, map_mul, map_neg, Complex.conj_I, Complex.mul_re,
          Complex.mul_im, Complex.neg_re, Complex.neg_im, Complex.I_re, Complex.I_im,
          Complex.conj_re, Complex.conj_im]
        ring
      have hbnd_sum :
          ∑ n ∈ F, bnd n =
            2 * μ * c s *
              (RCLike.re (inner ℂ (-Complex.I * ψ s ((N : ℤ) + 1)) (ψ s (N : ℤ))) +
                RCLike.re (inner ℂ (-Complex.I * ψ s (-(N : ℤ) - 1)) (ψ s (-(N : ℤ))))) := by
        rw [← Finset.mul_sum]
        congr 1
        have hsplit_bnd : ∀ n : ℤ,
            RCLike.re (inner ℂ (-Complex.I * (ψ s (n + 1) + ψ s (n - 1))) (ψ s n)) =
              RCLike.re (inner ℂ (-Complex.I * ψ s (n + 1)) (ψ s n)) -
                RCLike.re (inner ℂ (-Complex.I * ψ s n) (ψ s (n - 1))) := by
          intro n
          have h1 :
              -Complex.I * (ψ s (n + 1) + ψ s (n - 1)) =
                -Complex.I * ψ s (n + 1) + -Complex.I * ψ s (n - 1) := by ring
          rw [h1, inner_add_left, map_add]
          have h2 := hskew (n - 1)
          have hidx : n - 1 + 1 = n := sub_add_cancel n 1
          rw [hidx] at h2
          linarith
        rw [Finset.sum_congr rfl (fun n _ ↦ hsplit_bnd n)]
        let a : ℤ → ℝ := fun k ↦ RCLike.re (inner ℂ (-Complex.I * ψ s k) (ψ s (k - 1)))
        have htele : ∀ M : ℕ,
            ∑ n ∈ Finset.Icc (-(M : ℤ)) (M : ℤ), (a (n + 1) - a n) =
              a ((M : ℤ) + 1) - a (-(M : ℤ)) := by
          intro M
          induction M with
          | zero => simp
          | succ M ih =>
            have h1 : Finset.Icc (-((M + 1 : ℕ) : ℤ)) ((M + 1 : ℕ) : ℤ) =
                insert (-((M + 1 : ℕ) : ℤ))
                  (insert ((M + 1 : ℕ) : ℤ) (Finset.Icc (-(M : ℤ)) (M : ℤ))) := by
              ext k
              simp only [Finset.mem_Icc, Finset.mem_insert]
              omega
            have hmem1 : ((M + 1 : ℕ) : ℤ) ∉ Finset.Icc (-(M : ℤ)) (M : ℤ) := by
              simp only [Finset.mem_Icc]
              omega
            have hmem2 : -((M + 1 : ℕ) : ℤ) ∉
                insert ((M + 1 : ℕ) : ℤ) (Finset.Icc (-(M : ℤ)) (M : ℤ)) := by
              simp only [Finset.mem_insert, Finset.mem_Icc]
              omega
            rw [h1, Finset.sum_insert hmem2, Finset.sum_insert hmem1, ih]
            have hidx_l : -((M + 1 : ℕ) : ℤ) + 1 = -(M : ℤ) := by omega
            have hidx_r : ((M + 1 : ℕ) : ℤ) = (M : ℤ) + 1 := by omega
            rw [hidx_l, hidx_r]
            ring
        have hsum_eq :
            ∑ n ∈ F,
                (RCLike.re (inner ℂ (-Complex.I * ψ s (n + 1)) (ψ s n)) -
                  RCLike.re (inner ℂ (-Complex.I * ψ s n) (ψ s (n - 1)))) =
              RCLike.re (inner ℂ (-Complex.I * ψ s ((N : ℤ) + 1)) (ψ s (N : ℤ))) -
                RCLike.re (inner ℂ (-Complex.I * ψ s (-(N : ℤ))) (ψ s (-(N : ℤ) - 1))) := by
          have h := htele N
          dsimp [a, F] at h
          have hidx_n : ∀ n : ℤ, n + 1 - 1 = n := fun n ↦ add_sub_cancel_right n 1
          simp_rw [hidx_n] at h
          exact h
        have hskew_neg := hskew (-(N : ℤ) - 1)
        have hidx3 : -(N : ℤ) - 1 + 1 = -(N : ℤ) := sub_add_cancel _ _
        rw [hidx3] at hskew_neg
        linarith
      have hbnd_le :
          ∑ n ∈ F, bnd n ≤ 2 * μ * R₀ * (‖ψ s ((N : ℤ) + 1)‖ + ‖ψ s (-(N : ℤ) - 1)‖) := by
        rw [hbnd_sum]
        have h1 : RCLike.re (inner ℂ (-Complex.I * ψ s ((N : ℤ) + 1)) (ψ s (N : ℤ))) ≤
            R₀ * ‖ψ s ((N : ℤ) + 1)‖ := by
          calc
            RCLike.re (inner ℂ (-Complex.I * ψ s ((N : ℤ) + 1)) (ψ s (N : ℤ)))
              ≤ |RCLike.re (inner ℂ (-Complex.I * ψ s ((N : ℤ) + 1)) (ψ s (N : ℤ)))| :=
                le_abs_self _
            _ ≤ ‖inner ℂ (-Complex.I * ψ s ((N : ℤ) + 1)) (ψ s (N : ℤ))‖ :=
                Complex.abs_re_le_norm _
            _ ≤ ‖-Complex.I * ψ s ((N : ℤ) + 1)‖ * ‖ψ s (N : ℤ)‖ := norm_inner_le_norm _ _
            _ = ‖ψ s ((N : ℤ) + 1)‖ * ‖ψ s (N : ℤ)‖ := by
                rw [norm_mul, norm_neg, Complex.norm_I, one_mul]
            _ ≤ ‖ψ s ((N : ℤ) + 1)‖ * R₀ :=
                mul_le_mul_of_nonneg_left ((norm_apply_le (ψ s) _).trans hψs_R) (norm_nonneg _)
            _ = R₀ * ‖ψ s ((N : ℤ) + 1)‖ := mul_comm _ _
        have h2 : RCLike.re (inner ℂ (-Complex.I * ψ s (-(N : ℤ) - 1)) (ψ s (-(N : ℤ)))) ≤
            R₀ * ‖ψ s (-(N : ℤ) - 1)‖ := by
          calc
            RCLike.re (inner ℂ (-Complex.I * ψ s (-(N : ℤ) - 1)) (ψ s (-(N : ℤ))))
              ≤ |RCLike.re (inner ℂ (-Complex.I * ψ s (-(N : ℤ) - 1)) (ψ s (-(N : ℤ))))| :=
                le_abs_self _
            _ ≤ ‖inner ℂ (-Complex.I * ψ s (-(N : ℤ) - 1)) (ψ s (-(N : ℤ)))‖ :=
                Complex.abs_re_le_norm _
            _ ≤ ‖-Complex.I * ψ s (-(N : ℤ) - 1)‖ * ‖ψ s (-(N : ℤ))‖ := norm_inner_le_norm _ _
            _ = ‖ψ s (-(N : ℤ) - 1)‖ * ‖ψ s (-(N : ℤ))‖ := by
                rw [norm_mul, norm_neg, Complex.norm_I, one_mul]
            _ ≤ ‖ψ s (-(N : ℤ) - 1)‖ * R₀ :=
                mul_le_mul_of_nonneg_left ((norm_apply_le (ψ s) _).trans hψs_R) (norm_nonneg _)
            _ = R₀ * ‖ψ s (-(N : ℤ) - 1)‖ := mul_comm _ _
        have hnonneg_sum : 0 ≤ R₀ * ‖ψ s ((N : ℤ) + 1)‖ + R₀ * ‖ψ s (-(N : ℤ) - 1)‖ := by
          positivity
        calc
          2 * μ * c s *
              (RCLike.re (inner ℂ (-Complex.I * ψ s ((N : ℤ) + 1)) (ψ s (N : ℤ))) +
                RCLike.re (inner ℂ (-Complex.I * ψ s (-(N : ℤ) - 1)) (ψ s (-(N : ℤ)))))
            ≤ 2 * μ * c s * (R₀ * ‖ψ s ((N : ℤ) + 1)‖ + R₀ * ‖ψ s (-(N : ℤ) - 1)‖) := by
              gcongr
          _ ≤ 2 * μ * 1 * (R₀ * ‖ψ s ((N : ℤ) + 1)‖ + R₀ * ‖ψ s (-(N : ℤ) - 1)‖) := by
              gcongr
          _ = 2 * μ * R₀ * (‖ψ s ((N : ℤ) + 1)‖ + ‖ψ s (-(N : ℤ) - 1)‖) := by ring
      have hrem_le : ∑ n ∈ F, rem n ≤ (2 * μ / δ) * ‖g‖ ^ 2 := by
        have hterm_rem : ∀ n : ℤ, rem n ≤ (2 * μ / δ) * ‖g n‖ ^ 2 := by
          intro n
          dsimp [rem]
          have hden1 : 1 ≤ 1 + μ * ‖ψ s n‖ ^ 2 := by nlinarith [sq_nonneg ‖ψ s n‖]
          have hre_num :
              RCLike.re (inner ℂ (-(δ : ℂ) * ψ s n - Complex.I * g n) (ψ s n)) ≤
                -δ * ‖ψ s n‖ ^ 2 + ‖g n‖ * ‖ψ s n‖ := by
            rw [inner_sub_left, map_sub]
            have h1 : RCLike.re (inner ℂ (-(δ : ℂ) * ψ s n) (ψ s n)) = -δ * ‖ψ s n‖ ^ 2 := by
              rw [← smul_eq_mul, inner_smul_left, inner_self_eq_norm_sq_to_K,
                RCLike.ofReal_eq_complex_ofReal]
              norm_cast
              rw [Complex.conj_ofReal, ← Complex.ofReal_mul, RCLike.re_to_complex,
                Complex.ofReal_re]
            have h2 : -RCLike.re (inner ℂ (Complex.I * g n) (ψ s n)) ≤ ‖g n‖ * ‖ψ s n‖ := by
              have habs : |RCLike.re (inner ℂ (Complex.I * g n) (ψ s n))| ≤ ‖g n‖ * ‖ψ s n‖ := by
                calc
                  |RCLike.re (inner ℂ (Complex.I * g n) (ψ s n))|
                    ≤ ‖inner ℂ (Complex.I * g n) (ψ s n)‖ := Complex.abs_re_le_norm _
                  _ ≤ ‖Complex.I * g n‖ * ‖ψ s n‖ := norm_inner_le_norm _ _
                  _ = ‖g n‖ * ‖ψ s n‖ := by rw [norm_mul, Complex.norm_I, one_mul]
              linarith [(abs_le.mp habs).1]
            linarith
          have hyoung : 2 * (-δ * ‖ψ s n‖ ^ 2 + ‖g n‖ * ‖ψ s n‖) ≤ (1 / δ) * ‖g n‖ ^ 2 := by
            have h1 : 2 * δ * ‖g n‖ * ‖ψ s n‖ ≤ δ ^ 2 * ‖ψ s n‖ ^ 2 + ‖g n‖ ^ 2 := by
              nlinarith [sq_nonneg (δ * ‖ψ s n‖ - ‖g n‖)]
            have h2 := div_le_div_of_nonneg_right h1 hδ.le
            have h3 : 2 * ‖g n‖ * ‖ψ s n‖ ≤ δ * ‖ψ s n‖ ^ 2 + (1 / δ) * ‖g n‖ ^ 2 := by
              calc
                2 * ‖g n‖ * ‖ψ s n‖ = (2 * δ * ‖g n‖ * ‖ψ s n‖) / δ := by field_simp [hδ.ne']
                _ ≤ (δ ^ 2 * ‖ψ s n‖ ^ 2 + ‖g n‖ ^ 2) / δ := h2
                _ = δ * ‖ψ s n‖ ^ 2 + (1 / δ) * ‖g n‖ ^ 2 := by field_simp [hδ.ne']
            have hpos_d : 0 ≤ δ * ‖ψ s n‖ ^ 2 := by positivity
            linarith
          have hnum_le :
              2 * μ * c s * RCLike.re (inner ℂ (-(δ : ℂ) * ψ s n - Complex.I * g n) (ψ s n)) ≤
                (2 * μ / δ) * ‖g n‖ ^ 2 := by
            have h2re :
                2 * RCLike.re (inner ℂ (-(δ : ℂ) * ψ s n - Complex.I * g n) (ψ s n)) ≤
                  (1 / δ) * ‖g n‖ ^ 2 := by
              linarith
            calc
              2 * μ * c s * RCLike.re (inner ℂ (-(δ : ℂ) * ψ s n - Complex.I * g n) (ψ s n))
                = μ * c s *
                    (2 * RCLike.re (inner ℂ (-(δ : ℂ) * ψ s n - Complex.I * g n) (ψ s n))) := by
                  ring
              _ ≤ μ * c s * ((1 / δ) * ‖g n‖ ^ 2) := by gcongr
              _ ≤ μ * 1 * ((1 / δ) * ‖g n‖ ^ 2) := by gcongr
              _ = (μ / δ) * ‖g n‖ ^ 2 := by ring
              _ ≤ (2 * μ / δ) * ‖g n‖ ^ 2 := by
                  have : μ / δ ≤ 2 * μ / δ := by
                    apply div_le_div_of_nonneg_right _ hδ.le
                    linarith
                  exact mul_le_mul_of_nonneg_right this (sq_nonneg _)
          calc
            (2 * μ * c s * RCLike.re (inner ℂ (-(δ : ℂ) * ψ s n - Complex.I * g n) (ψ s n))) /
                (1 + μ * ‖ψ s n‖ ^ 2)
              ≤ ((2 * μ / δ) * ‖g n‖ ^ 2) / (1 + μ * ‖ψ s n‖ ^ 2) :=
                div_le_div_of_nonneg_right hnum_le (by positivity)
            _ ≤ ((2 * μ / δ) * ‖g n‖ ^ 2) / 1 :=
                div_le_div_of_nonneg_left (by positivity) zero_lt_one hden1
            _ = (2 * μ / δ) * ‖g n‖ ^ 2 := div_one _
        calc
          ∑ n ∈ F, rem n ≤ ∑ n ∈ F, (2 * μ / δ) * ‖g n‖ ^ 2 :=
            Finset.sum_le_sum fun n _ ↦ hterm_rem n
          _ = (2 * μ / δ) * ∑ n ∈ F, ‖g n‖ ^ 2 := (Finset.mul_sum _ _ _).symm
          _ ≤ (2 * μ / δ) * ∑' n : ℤ, ‖g n‖ ^ 2 := by
              gcongr
              exact (summable_norm_sq g).sum_le_tsum F (fun _ _ ↦ sq_nonneg _)
          _ = (2 * μ / δ) * ‖g‖ ^ 2 := by rw [← norm_sq_eq_tsum]
      linarith
    have hcont_S' : Continuous (fun s ↦ ∑ n ∈ F, term' n s) := by
      have hterm_cont : ∀ n : ℤ, Continuous (term' n) := by
        intro n
        have hcoord_cont : Continuous (fun s ↦ ψ s n) :=
          (lp.evalCLM ℂ (fun _ : ℤ ↦ ℂ) 2 n).continuous.comp hcont_ψ
        have hderiv_cont : Continuous (fun s ↦ ((c s : ℂ) • alField μ δ g (ψ s)) n) := by
          have hal_cont : Continuous (fun s ↦ alField μ δ g (ψ s) n) := by
            simp only [alField_apply]
            have hp : Continuous (fun s ↦ ψ s (n + 1)) :=
              (lp.evalCLM ℂ (fun _ : ℤ ↦ ℂ) 2 (n + 1)).continuous.comp hcont_ψ
            have hm : Continuous (fun s ↦ ψ s (n - 1)) :=
              (lp.evalCLM ℂ (fun _ : ℤ ↦ ℂ) 2 (n - 1)).continuous.comp hcont_ψ
            fun_prop
          have hsmul : ∀ s, ((c s : ℂ) • alField μ δ g (ψ s)) n =
              (c s : ℂ) * alField μ δ g (ψ s) n := fun _ ↦ rfl
          simp_rw [hsmul]
          fun_prop
        dsimp [term']
        have hden_ne : ∀ s, 1 + μ * ‖ψ s n‖ ^ 2 ≠ 0 := fun _ ↦ by positivity
        fun_prop (disch := exact hden_ne)
      fun_prop
    have hint_S :
        ∫ s in (0 : ℝ)..t, ∑ n ∈ F, term' n s = S N t - S N 0 :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ ↦ hS_deriv s)
        (hcont_S'.intervalIntegrable 0 t)
    have hint_rhs : IntervalIntegrable
        (fun s ↦ (2 * μ / δ) * ‖g‖ ^ 2 +
          2 * μ * R₀ * (‖ψ s ((N : ℤ) + 1)‖ + ‖ψ s (-(N : ℤ) - 1)‖))
        MeasureTheory.volume 0 t := by
      refine Continuous.intervalIntegrable ?_ 0 t
      have hp : Continuous (fun s ↦ ψ s ((N : ℤ) + 1)) :=
        (lp.evalCLM ℂ (fun _ : ℤ ↦ ℂ) 2 ((N : ℤ) + 1)).continuous.comp hcont_ψ
      have hm : Continuous (fun s ↦ ψ s (-(N : ℤ) - 1)) :=
        (lp.evalCLM ℂ (fun _ : ℤ ↦ ℂ) 2 (-(N : ℤ) - 1)).continuous.comp hcont_ψ
      fun_prop
    have hint_lhs : IntervalIntegrable (fun s ↦ ∑ n ∈ F, term' n s) MeasureTheory.volume 0 t :=
      hcont_S'.intervalIntegrable 0 t
    have hmono := intervalIntegral.integral_mono_on ht hint_lhs hint_rhs hS_deriv_le
    rw [hint_S, intervalIntegral.integral_add
      (intervalIntegrable_const)
      (Continuous.intervalIntegrable (by
        have hp : Continuous (fun s ↦ ψ s ((N : ℤ) + 1)) :=
          (lp.evalCLM ℂ (fun _ : ℤ ↦ ℂ) 2 ((N : ℤ) + 1)).continuous.comp hcont_ψ
        have hm : Continuous (fun s ↦ ψ s (-(N : ℤ) - 1)) :=
          (lp.evalCLM ℂ (fun _ : ℤ ↦ ℂ) 2 (-(N : ℤ) - 1)).continuous.comp hcont_ψ
        fun_prop) 0 t),
      intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_comm t] at hmono
    exact hmono
  have hS_tendsto : ∀ s, Filter.Tendsto (fun N : ℕ ↦ S N s) Filter.atTop
      (nhds (alLyapunov μ (ψ s))) := by
    intro s
    have hsum := (summable_log_one_add_mul hμ.le (ψ s)).hasSum
    have h_Icc : Filter.Tendsto (fun N : ℕ ↦ Finset.Icc (-(N : ℤ)) (N : ℤ))
        Filter.atTop Filter.atTop := by
      rw [Filter.tendsto_atTop_atTop]
      intro F
      obtain ⟨M, hM⟩ := F.bddAbove
      obtain ⟨m, hm⟩ := F.bddBelow
      refine ⟨max M.natAbs m.natAbs, fun N hN x hx ↦ ?_⟩
      refine Finset.mem_Icc.mpr ⟨?_, ?_⟩
      · have := hm hx
        omega
      · have := hM hx
        omega
    exact hsum.comp h_Icc
  have hbnd_int_tendsto :
      Filter.Tendsto
        (fun N : ℕ ↦ ∫ s in (0 : ℝ)..t, 2 * μ * R₀ * (‖ψ s ((N : ℤ) + 1)‖ + ‖ψ s (-(N : ℤ) - 1)‖))
        Filter.atTop (nhds 0) := by
    have hrew : ∀ N : ℕ,
        (∫ s in (0 : ℝ)..t, 2 * μ * R₀ * (‖ψ s ((N : ℤ) + 1)‖ + ‖ψ s (-(N : ℤ) - 1)‖)) =
          ∫ s in Set.Ioc (0 : ℝ) t,
            2 * μ * R₀ * (‖ψ s ((N : ℤ) + 1)‖ + ‖ψ s (-(N : ℤ) - 1)‖) := fun _ ↦
      intervalIntegral.integral_of_le ht
    simp_rw [hrew]
    have hzero_int : (∫ _ in Set.Ioc (0 : ℝ) t, (0 : ℝ)) = 0 := by simp
    conv_rhs => rw [← hzero_int]
    refine MeasureTheory.tendsto_integral_of_dominated_convergence
      (fun _ ↦ 4 * μ * R₀ ^ 2) ?_ ?_ ?_ ?_
    · intro N
      have hp : Continuous (fun s ↦ ψ s ((N : ℤ) + 1)) :=
        (lp.evalCLM ℂ (fun _ : ℤ ↦ ℂ) 2 ((N : ℤ) + 1)).continuous.comp hcont_ψ
      have hm : Continuous (fun s ↦ ψ s (-(N : ℤ) - 1)) :=
        (lp.evalCLM ℂ (fun _ : ℤ ↦ ℂ) 2 (-(N : ℤ) - 1)).continuous.comp hcont_ψ
      exact (by fun_prop : Continuous fun s ↦
        2 * μ * R₀ * (‖ψ s ((N : ℤ) + 1)‖ + ‖ψ s (-(N : ℤ) - 1)‖)).aestronglyMeasurable
    · exact MeasureTheory.integrableOn_const (by simp)
    · intro N
      filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioc] with s hs
      have hs_Icc : s ∈ Set.Icc 0 t := Set.Ioc_subset_Icc_self hs
      have h1 : ‖ψ s ((N : ℤ) + 1)‖ ≤ R₀ := (norm_apply_le (ψ s) _).trans (hψ_bdd s hs_Icc)
      have h2 : ‖ψ s (-(N : ℤ) - 1)‖ ≤ R₀ := (norm_apply_le (ψ s) _).trans (hψ_bdd s hs_Icc)
      have h2μR : 0 ≤ 2 * μ * R₀ := by positivity
      rw [Real.norm_of_nonneg (by positivity)]
      nlinarith
    · filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioc] with s _
      have hten_sq := (summable_norm_sq (ψ s)).tendsto_cofinite_zero
      have hten : Filter.Tendsto (fun k : ℤ ↦ ‖ψ s k‖) Filter.cofinite (nhds 0) := by
        rw [Metric.tendsto_nhds] at hten_sq ⊢
        intro ε hε
        filter_upwards [hten_sq (ε ^ 2) (sq_pos_of_pos hε)] with k hk
        rw [Real.dist_eq, sub_zero] at hk ⊢
        rw [abs_of_nonneg (sq_nonneg _)] at hk
        rw [abs_of_nonneg (norm_nonneg _)]
        nlinarith [norm_nonneg (ψ s k)]
      have hp_cof : Filter.Tendsto (fun N : ℕ ↦ (N : ℤ) + 1) Filter.atTop Filter.cofinite := by
        rw [Filter.tendsto_iff_forall_eventually_mem]
        intro U hU
        rw [Filter.mem_cofinite] at hU
        obtain ⟨M, hM⟩ := hU.bddAbove
        filter_upwards [Filter.eventually_gt_atTop M.natAbs] with N hN
        by_contra hnot
        have hle := hM hnot
        omega
      have hm_cof : Filter.Tendsto (fun N : ℕ ↦ -(N : ℤ) - 1) Filter.atTop Filter.cofinite := by
        rw [Filter.tendsto_iff_forall_eventually_mem]
        intro U hU
        rw [Filter.mem_cofinite] at hU
        obtain ⟨m, hm⟩ := hU.bddBelow
        filter_upwards [Filter.eventually_gt_atTop m.natAbs] with N hN
        by_contra hnot
        have hge := hm hnot
        omega
      have hlim := ((hten.comp hp_cof).add (hten.comp hm_cof)).const_mul (2 * μ * R₀)
      simpa using hlim
  have hlim_rhs :
      Filter.Tendsto
        (fun N : ℕ ↦ (2 * μ / δ) * ‖g‖ ^ 2 * t +
          ∫ s in (0 : ℝ)..t, 2 * μ * R₀ * (‖ψ s ((N : ℤ) + 1)‖ + ‖ψ s (-(N : ℤ) - 1)‖))
        Filter.atTop (nhds ((2 * μ / δ) * ‖g‖ ^ 2 * t)) := by
    simpa using tendsto_const_nhds.add hbnd_int_tendsto
  have hlim_lhs :
      Filter.Tendsto (fun N : ℕ ↦ S N t - S N 0) Filter.atTop
        (nhds (alLyapunov μ (ψ t) - alLyapunov μ (ψ 0))) :=
    (hS_tendsto t).sub (hS_tendsto 0)
  have hfinal := le_of_tendsto_of_tendsto hlim_lhs hlim_rhs (Filter.Eventually.of_forall hS_bound)
  linarith


end

end Papers.arxiv_2103_03533

/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Adrián Llinares, "Norms of inclusions
   between some spaces of analytic functions", arXiv:2107.11315,
   https://arxiv.org/abs/2107.11315, DOI: https://doi.org/10.1007/s43037-021-00161-7. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Complex.DiskSpace.Bloch
public import PaperLib.Analysis.Complex.DiskSpace.WeightedBergman
public import Mathlib.Topology.UniformSpace.LocallyUniformConvergence
public import Papers.arxiv_2107_11315.WeightedBergman

import PaperLib.Geometry.StrebelDessinModuli.ComplexCompactness
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Topology.Sequences

/-!
# Compactness of $\mathscr{B} \hookrightarrow A_\alpha^p$, Extremals, and Chebyshev's Inequality

Formalizes Section 3 of Llinares (`arXiv:2107.11315`): Eq. (3.1), Lemma 3.1, extremal constants
$C_\alpha(p)$ and $\tilde{C}_\alpha(p)$, attainment of maximizers, strict monotonicity and
right-continuity of $\tilde{C}_\alpha$, $L^p \to L^\infty$ limit and blowup, and Chebyshev's
inequality (Lemma B).

## Source correspondence

* `NormsOfInclusionsBetweenSomeSpacesOfAnalyticFunctions.tex`
  (`arXiv:2107.11315`, Section 3, "The inclusion of $\mathscr{B}$ in $A_\alpha^p$"):
  Eq. (3.1), Lemma 3.1, Eq. (3.2), Eq. (3.4), $\lim_{p \to \infty} \|f\|_{A_\alpha^p} =
  \|f\|_\infty$, and Lemma B.
-/

public section

noncomputable section

open Filter MeasureTheory Metric Set Topology
open scoped ENNReal Real

namespace Papers.arxiv_2107_11315

/-! ### 1. Logarithmic Bloch Growth Bound and $A_\alpha^p$ Integrability -/

section GrowthAndInclusion

private def logGrowthFn (z : ℂ) : ℝ := 1 + (1 / 2 : ℝ) * Real.log ((1 + ‖z‖) / (1 - ‖z‖))

private lemma one_le_logGrowthFn {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) : 1 ≤ logGrowthFn z := by
  have hz1 : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
  have hlog : 0 ≤ Real.log ((1 + ‖z‖) / (1 - ‖z‖)) :=
    Real.log_nonneg ((one_le_div (by linarith)).mpr (by linarith [norm_nonneg z]))
  dsimp only [logGrowthFn]; linarith

private lemma continuousOn_logGrowthFn : ContinuousOn logGrowthFn (ball (0 : ℂ) 1) :=
  continuousOn_const.add (continuousOn_const.mul (ContinuousOn.log
    ((continuousOn_const.add continuous_norm.continuousOn).div
      (continuousOn_const.sub continuous_norm.continuousOn) fun _ hz ↦
        sub_ne_zero.mpr (ne_of_gt (mem_ball_zero_iff.mp hz)))
    fun z hz ↦ (div_pos (by linarith [norm_nonneg z])
      (by linarith [mem_ball_zero_iff.mp hz])).ne'))

/-- Logarithmic Bloch interior growth bound on the open unit disc. -/
theorem bloch_norm_sub_zero_le (f : Complex.DiskBlochSpace) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    ‖f z - f 0‖ ≤ (1 / 2 : ℝ) * Real.log ((1 + ‖z‖) / (1 - ‖z‖)) * f.seminorm :=
  f.norm_sub_zero_le_log_mul_seminorm hz

/-- Integrability of the `p`-th power of the Bloch logarithmic growth bound against
`Complex.normalizedWeightedDiskAreaMeasure α` for all `0 < p` and `-1 < α`. -/
theorem integrable_log_growth_rpow {p α : ℝ} (hp : 0 < p) (hα : -1 < α) :
    Integrable (fun z : ℂ ↦ (1 + (1 / 2 : ℝ) * Real.log ((1 + ‖z‖) / (1 - ‖z‖))) ^ p)
      (Complex.normalizedWeightedDiskAreaMeasure α) := by
  rw [integrable_normalizedWeightedDiskAreaMeasure_iff hα,
    Complex.integrable_weightedDiskAreaMeasure_iff]
  let δ : ℝ := (α + 1) / (2 * p); have hδ : 0 < δ := div_pos (by linarith) (mul_pos two_pos hp)
  let C : ℝ := 1 + (1 / 2 : ℝ) * Real.log 4 + (1 / 2 : ℝ) * δ⁻¹
  have hlog4 : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num); have hC : 0 < C := by positivity
  have hmeas : AEStronglyMeasurable
      (fun z : ℂ ↦ ((1 - ‖z‖ ^ 2) ^ α) • (logGrowthFn z ^ p)) Complex.diskAreaMeasure :=
    Complex.aestronglyMeasurable_diskAreaMeasure_of_continuousOn <| ContinuousOn.smul
      ((continuousOn_const.sub (continuous_norm.continuousOn.pow 2)).rpow_const fun z hz ↦
        Or.inl (show (1 - ‖z‖ ^ 2 : ℝ) ≠ 0 by
          nlinarith [norm_nonneg z, mem_ball_zero_iff.mp hz]))
      (continuousOn_logGrowthFn.rpow_const fun z hz ↦
        Or.inl (lt_of_lt_of_le zero_lt_one (one_le_logGrowthFn hz)).ne')
  let _ : Fact (-1 < (α - 1) / 2) := ⟨by linarith⟩
  refine ((Complex.integrable_one_sub_norm_sq_rpow_diskAreaMeasure ((α - 1) / 2)).const_mul
    (C ^ p)).mono' hmeas (Complex.ae_mem_ball_diskAreaMeasure.mono fun z hz ↦ ?_)
  have hz1 : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
  have hu_pos : 0 < 1 - ‖z‖ ^ 2 := by nlinarith [norm_nonneg z]
  have h1 := Real.log_le_log (div_pos (by linarith [norm_nonneg z]) (by linarith))
    (show (1 + ‖z‖) / (1 - ‖z‖) ≤ 4 * (1 - ‖z‖ ^ 2)⁻¹ by
      rw [← div_eq_mul_inv, div_le_div_iff₀ (by linarith) hu_pos]; nlinarith [norm_nonneg z])
  rw [Real.log_mul (by norm_num) (inv_pos.mpr hu_pos).ne'] at h1
  have h2 : Real.log ((1 - ‖z‖ ^ 2)⁻¹) = δ⁻¹ * Real.log ((1 - ‖z‖ ^ 2) ^ (-δ)) := by
    rw [Real.rpow_neg hu_pos.le, ← Real.inv_rpow hu_pos.le,
      Real.log_rpow (inv_pos.mpr hu_pos), inv_mul_cancel_left₀ hδ.ne']
  have h3 : Real.log ((1 - ‖z‖ ^ 2) ^ (-δ)) ≤ (1 - ‖z‖ ^ 2) ^ (-δ) :=
    (Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hu_pos _)).trans (sub_le_self _ zero_le_one)
  have hu_ge : 1 ≤ (1 - ‖z‖ ^ 2) ^ (-δ) :=
    Real.one_le_rpow_of_pos_of_le_one_of_nonpos hu_pos (by nlinarith [sq_nonneg ‖z‖])
      (neg_nonpos.mpr hδ.le)
  have hL_le : logGrowthFn z ≤ C * (1 - ‖z‖ ^ 2) ^ (-δ) := by
    have ha := mul_le_mul_of_nonneg_left h3 (inv_nonneg.mpr hδ.le)
    have hb := mul_le_mul_of_nonneg_left hu_ge
      (show 0 ≤ 1 + (1 / 2 : ℝ) * Real.log 4 by positivity)
    dsimp only [logGrowthFn, C]; linarith
  have hLp : logGrowthFn z ^ p ≤ C ^ p * (1 - ‖z‖ ^ 2) ^ (-(α + 1) / 2) :=
    (Real.rpow_le_rpow (zero_le_one.trans (one_le_logGrowthFn hz)) hL_le hp.le).trans_eq (by
      rw [Real.mul_rpow hC.le (Real.rpow_nonneg hu_pos.le _), ← Real.rpow_mul hu_pos.le,
        show -δ * p = -(α + 1) / 2 by dsimp only [δ]; field_simp [hp.ne']])
  change ‖((1 - ‖z‖ ^ 2) ^ α) • (logGrowthFn z ^ p)‖ ≤ _
  rw [smul_eq_mul, Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg hu_pos.le α)
    (Real.rpow_nonneg (zero_le_one.trans (one_le_logGrowthFn hz)) p))]
  exact (mul_le_mul_of_nonneg_left hLp (Real.rpow_nonneg hu_pos.le α)).trans_eq (by
    rw [mul_left_comm, ← Real.rpow_add hu_pos, show α + -(α + 1) / 2 = (α - 1) / 2 by ring])

/-- Integrability of `‖f z‖ ^ p` against `Complex.normalizedWeightedDiskAreaMeasure α` for every
`f : Complex.DiskBlochSpace`, `0 < p`, and `-1 < α`. -/
theorem integrable_norm_rpow_of_bloch {p α : ℝ} (hp : 0 < p) (hα : -1 < α)
    (f : Complex.DiskBlochSpace) :
    Integrable (fun z ↦ ‖f z‖ ^ p) (Complex.normalizedWeightedDiskAreaMeasure α) := by
  have hmeas : AEStronglyMeasurable (fun z ↦ ‖f z‖ ^ p)
      (Complex.normalizedWeightedDiskAreaMeasure α) :=
    aestronglyMeasurable_normalizedWeightedDiskAreaMeasure_of_continuousOn
      (f.differentiableOn.continuousOn.norm.rpow_const fun _ _ ↦ Or.inr hp.le)
  refine ((integrable_log_growth_rpow hp hα).const_mul (‖f‖ ^ p)).mono' hmeas
    ((ae_mem_ball_normalizedWeightedDiskAreaMeasure α).mono fun z hz ↦ ?_)
  rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) p)]
  exact (Real.rpow_le_rpow (norm_nonneg _) (f.norm_apply_le_log_mul_norm hz) hp.le).trans_eq (by
    rw [show 1 + (1 / 2 : ℝ) * Real.log ((1 + ‖z‖) / (1 - ‖z‖)) = logGrowthFn z from rfl,
      Real.mul_rpow (zero_le_one.trans (one_le_logGrowthFn hz)) (norm_nonneg f), mul_comm])

/-- Finiteness of `∫⁻ z in ball 0 1, Complex.guardedEnormRpow p (f z) ∂dA_α` for every
`f : Complex.DiskBlochSpace`, `0 < p`, and `-1 < α`. -/
theorem lintegral_guardedEnormRpow_bloch_lt_top {p α : ℝ} (hp : 0 < p) (hα : -1 < α)
    (f : Complex.DiskBlochSpace) :
    ∫⁻ z in ball (0 : ℂ) 1, Complex.guardedEnormRpow p (f z)
      ∂Complex.normalizedWeightedDiskAreaMeasure α < ⊤ :=
  lintegral_guardedEnormRpow_lt_top_of_integrable hp (integrable_norm_rpow_of_bloch hp hα f)

/-- Canonical inclusion of `Complex.DiskBlochSpace` into
`Complex.NormalizedWeightedBergmanSpace p α` for `0 < p` and `-1 < α`. -/
def blochToNormalizedBergman (p α : ℝ) (hp : 0 < p) (hα : -1 < α)
    (f : Complex.DiskBlochSpace) : Complex.NormalizedWeightedBergmanSpace p α :=
  Complex.NormalizedWeightedBergmanSpace.mkOfDifferentiableOn p α f f.differentiableOn
    (lintegral_guardedEnormRpow_bloch_lt_top hp hα f)

/-- Pointwise evaluation of `blochToNormalizedBergman p α hp hα f` as an indicator on
`Metric.ball (0 : ℂ) 1`. -/
theorem blochToNormalizedBergman_def (p α : ℝ) (hp : 0 < p) (hα : -1 < α)
    (f : Complex.DiskBlochSpace) (z : ℂ) :
    blochToNormalizedBergman p α hp hα f z = (ball (0 : ℂ) 1).indicator f z := by
  rw [blochToNormalizedBergman, Complex.NormalizedWeightedBergmanSpace.mkOfDifferentiableOn_def]

/-- On `Metric.ball (0 : ℂ) 1`, `blochToNormalizedBergman p α hp hα f` agrees with `f`. -/
@[simp]
theorem blochToNormalizedBergman_apply_of_mem (p α : ℝ) (hp : 0 < p) (hα : -1 < α)
    (f : Complex.DiskBlochSpace) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    blochToNormalizedBergman p α hp hα f z = f z := by
  rw [blochToNormalizedBergman_def, indicator_of_mem hz]

/-- Outside `Metric.ball (0 : ℂ) 1`, `blochToNormalizedBergman p α hp hα f` vanishes. -/
theorem blochToNormalizedBergman_apply_of_notMem (p α : ℝ) (hp : 0 < p) (hα : -1 < α)
    (f : Complex.DiskBlochSpace) {z : ℂ} (hz : z ∉ ball (0 : ℂ) 1) :
    blochToNormalizedBergman p α hp hα f z = 0 := by
  rw [blochToNormalizedBergman_def, indicator_of_notMem hz]

/-- Pointwise equality `blochToNormalizedBergman p α hp hα f z = f z` for all `z : ℂ`. -/
theorem blochToNormalizedBergman_apply (p α : ℝ) (hp : 0 < p) (hα : -1 < α)
    (f : Complex.DiskBlochSpace) (z : ℂ) :
    blochToNormalizedBergman p α hp hα f z = f z := by
  by_cases hz : z ∈ ball (0 : ℂ) 1
  · exact blochToNormalizedBergman_apply_of_mem p α hp hα f hz
  · rw [blochToNormalizedBergman_apply_of_notMem p α hp hα f hz, f.apply_eq_zero_of_notMem hz]

/-- `blochToNormalizedBergman` maps `0` to `0`. -/
theorem blochToNormalizedBergman_zero (p α : ℝ) (hp : 0 < p) (hα : -1 < α) :
    blochToNormalizedBergman p α hp hα 0 = 0 := by
  ext z hz
  rw [blochToNormalizedBergman_apply_of_mem p α hp hα 0 hz,
    Complex.DiskBlochSpace.zero_apply, Complex.NormalizedWeightedBergmanSpace.zero_apply]

/-- Additivity of `blochToNormalizedBergman`. -/
theorem blochToNormalizedBergman_add (p α : ℝ) (hp : 0 < p) (hα : -1 < α)
    (f g : Complex.DiskBlochSpace) :
    blochToNormalizedBergman p α hp hα (f + g) =
      blochToNormalizedBergman p α hp hα f + blochToNormalizedBergman p α hp hα g := by
  ext z hz
  rw [blochToNormalizedBergman_apply_of_mem p α hp hα (f + g) hz,
    Complex.DiskBlochSpace.add_apply, Complex.NormalizedWeightedBergmanSpace.add_apply,
    blochToNormalizedBergman_apply_of_mem p α hp hα f hz,
    blochToNormalizedBergman_apply_of_mem p α hp hα g hz]

/-- Complex scalar homogeneity of `blochToNormalizedBergman`. -/
theorem blochToNormalizedBergman_smul (p α : ℝ) (hp : 0 < p) (hα : -1 < α)
    (c : ℂ) (f : Complex.DiskBlochSpace) :
    blochToNormalizedBergman p α hp hα (c • f) =
      c • blochToNormalizedBergman p α hp hα f := by
  ext z hz
  rw [blochToNormalizedBergman_apply_of_mem p α hp hα (c • f) hz,
    Complex.DiskBlochSpace.smul_apply, Complex.NormalizedWeightedBergmanSpace.smul_apply,
    blochToNormalizedBergman_apply_of_mem p α hp hα f hz]

/-- Subtractivity of `blochToNormalizedBergman`. -/
theorem blochToNormalizedBergman_sub (p α : ℝ) (hp : 0 < p) (hα : -1 < α)
    (f g : Complex.DiskBlochSpace) :
    blochToNormalizedBergman p α hp hα (f - g) =
      blochToNormalizedBergman p α hp hα f - blochToNormalizedBergman p α hp hα g := by
  ext z hz
  rw [blochToNormalizedBergman_apply_of_mem p α hp hα (f - g) hz,
    Complex.DiskBlochSpace.sub_apply, Complex.NormalizedWeightedBergmanSpace.sub_apply,
    blochToNormalizedBergman_apply_of_mem p α hp hα f hz,
    blochToNormalizedBergman_apply_of_mem p α hp hα g hz]

/-- Scaling of the weighted Bergman norm under `blochToNormalizedBergman` for `c • f`. -/
theorem norm_blochToNormalizedBergman_const_mul {p α : ℝ} (hp : 0 < p) (hα : -1 < α)
    (c : ℂ) (f : Complex.DiskBlochSpace) :
    ‖blochToNormalizedBergman p α hp hα (c • f)‖ =
      ‖c‖ * ‖blochToNormalizedBergman p α hp hα f‖ := by
  rw [blochToNormalizedBergman_smul, Complex.NormalizedWeightedBergmanSpace.norm_smul]

/-- Exact weighted Bergman norm of the constant Bloch function
`c • Complex.DiskBlochSpace.monomial 0`. -/
theorem norm_blochToNormalizedBergman_const {p α : ℝ} (hp : 0 < p) (hα : -1 < α) (c : ℂ) :
    ‖blochToNormalizedBergman p α hp hα (c • Complex.DiskBlochSpace.monomial 0)‖ = ‖c‖ := by
  have heq : blochToNormalizedBergman p α hp hα (c • Complex.DiskBlochSpace.monomial 0) =
      normalizedBergmanConst (p := p) hα c := by
    ext z hz
    rw [blochToNormalizedBergman_apply_of_mem p α hp hα _ hz,
      Complex.DiskBlochSpace.smul_apply, Complex.DiskBlochSpace.monomial_apply_of_mem 0 hz,
      pow_zero, mul_one, normalizedBergmanConst_apply_of_mem hα c hz]
  rw [heq, norm_normalizedBergmanConst hp hα c]

private def logGrowthBound (p α : ℝ) : ℝ :=
  (∫ z, logGrowthFn z ^ p ∂Complex.normalizedWeightedDiskAreaMeasure α) ^ (1 / p)

private lemma logGrowthBound_nonneg (p α : ℝ) : 0 ≤ logGrowthBound p α :=
  Real.rpow_nonneg (integral_nonneg_of_ae
    ((ae_mem_ball_normalizedWeightedDiskAreaMeasure α).mono
      fun _ hz ↦ Real.rpow_nonneg (zero_le_one.trans (one_le_logGrowthFn hz)) p)) _

private lemma norm_blochToNormalizedBergman_le_logGrowthBound_mul_norm {p α : ℝ} (hp : 0 < p)
    (hα : -1 < α) (f : Complex.DiskBlochSpace) :
    ‖blochToNormalizedBergman p α hp hα f‖ ≤ logGrowthBound p α * ‖f‖ := by
  let F := blochToNormalizedBergman p α hp hα f
  have hint_nn : 0 ≤ ∫ z, logGrowthFn z ^ p ∂Complex.normalizedWeightedDiskAreaMeasure α :=
    integral_nonneg_of_ae ((ae_mem_ball_normalizedWeightedDiskAreaMeasure α).mono
      fun _ hz ↦ Real.rpow_nonneg (zero_le_one.trans (one_le_logGrowthFn hz)) p)
  have hle_int : ∫ z, ‖F z‖ ^ p ∂Complex.normalizedWeightedDiskAreaMeasure α ≤
      ‖f‖ ^ p * ∫ z, logGrowthFn z ^ p ∂Complex.normalizedWeightedDiskAreaMeasure α := by
    rw [← integral_const_mul]
    refine integral_mono_ae (integrable_norm_rpow_of_normalizedBergman hp F)
      ((integrable_log_growth_rpow hp hα).const_mul _)
      ((ae_mem_ball_normalizedWeightedDiskAreaMeasure α).mono fun z hz ↦ ?_)
    have hFz : F z = f z := blochToNormalizedBergman_apply_of_mem p α hp hα f hz
    dsimp only
    rw [hFz]
    exact (Real.rpow_le_rpow (norm_nonneg _) (f.norm_apply_le_log_mul_norm hz) hp.le).trans_eq
      (by
        rw [show 1 + (1 / 2 : ℝ) * Real.log ((1 + ‖z‖) / (1 - ‖z‖)) = logGrowthFn z from rfl,
          Real.mul_rpow (zero_le_one.trans (one_le_logGrowthFn hz)) (norm_nonneg f), mul_comm])
  have hpow : ‖F‖ ^ p ≤ ‖f‖ ^ p * ∫ z, logGrowthFn z ^ p
      ∂Complex.normalizedWeightedDiskAreaMeasure α := by
    rwa [norm_normalizedBergman_rpow_eq_integral hp F]
  calc ‖F‖
      = (‖F‖ ^ p) ^ (1 / p) := by
          rw [← Real.rpow_mul F.norm_nonneg, mul_one_div_cancel hp.ne', Real.rpow_one]
    _ ≤ (‖f‖ ^ p * ∫ z, logGrowthFn z ^ p
          ∂Complex.normalizedWeightedDiskAreaMeasure α) ^ (1 / p) :=
        Real.rpow_le_rpow (Real.rpow_nonneg F.norm_nonneg p) hpow (one_div_nonneg.mpr hp.le)
    _ = logGrowthBound p α * ‖f‖ := by
        rw [Real.mul_rpow (Real.rpow_nonneg (norm_nonneg f) p) hint_nn,
          ← Real.rpow_mul (norm_nonneg f), mul_one_div_cancel hp.ne', Real.rpow_one, mul_comm]
        rfl

end GrowthAndInclusion

/-! ### 2. Triangle Inequality in $A_\alpha^p(\mathbb{D})$ ($1 \le p$) -/

section BergmanNormProperties

/-- Minkowski's triangle inequality on `Complex.NormalizedWeightedBergmanSpace p α` when `1 ≤ p`
and `-1 < α`. -/
theorem norm_normalizedBergman_add_le {p α : ℝ} (hp : 1 ≤ p) (hα : -1 < α)
    (f g : Complex.NormalizedWeightedBergmanSpace p α) : ‖f + g‖ ≤ ‖f‖ + ‖g‖ := by
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  have hα1 : 0 < α + 1 := by linarith
  let _ : Fact (1 ≤ p) := ⟨hp⟩
  let _ : Fact (-1 < α) := ⟨hα⟩
  have toMemLp : ∀ h : Complex.NormalizedWeightedBergmanSpace p α,
      MemLp h (ENNReal.ofReal p) (Complex.weightedDiskAreaMeasure α) := fun h ↦ by
    refine (integrable_norm_rpow_iff
      (Complex.aestronglyMeasurable_weightedDiskAreaMeasure_of_continuousOn
        (α := α) h.continuousOn) (ENNReal.ofReal_pos.mpr hp0).ne' ENNReal.ofReal_ne_top).mp ?_
    rw [ENNReal.toReal_ofReal hp0.le]
    exact (integrable_normalizedWeightedDiskAreaMeasure_iff hα).mp
      (integrable_norm_rpow_of_normalizedBergman hp0 h)
  let F : Complex.DiskWeightedBergmanSpace p α :=
    Complex.DiskWeightedBergmanSpace.mkOfDifferentiableOn p α f f.differentiableOn (toMemLp f)
  let G : Complex.DiskWeightedBergmanSpace p α :=
    Complex.DiskWeightedBergmanSpace.mkOfDifferentiableOn p α g g.differentiableOn (toMemLp g)
  have hF : ‖f‖ = (α + 1) ^ (1 / p) * ‖F‖ :=
    norm_normalizedBergman_eq_mul_diskWeightedBergmanNorm f F fun z hz ↦
      (Complex.DiskWeightedBergmanSpace.mkOfDifferentiableOn_apply_of_mem
        p α f f.differentiableOn _ hz).symm
  have hG : ‖g‖ = (α + 1) ^ (1 / p) * ‖G‖ :=
    norm_normalizedBergman_eq_mul_diskWeightedBergmanNorm g G fun z hz ↦
      (Complex.DiskWeightedBergmanSpace.mkOfDifferentiableOn_apply_of_mem
        p α g g.differentiableOn _ hz).symm
  have hFG : ‖f + g‖ = (α + 1) ^ (1 / p) * ‖F + G‖ :=
    norm_normalizedBergman_eq_mul_diskWeightedBergmanNorm (f + g) (F + G) fun z hz ↦ by
      rw [Complex.NormalizedWeightedBergmanSpace.add_apply,
        Complex.DiskWeightedBergmanSpace.add_apply,
        Complex.DiskWeightedBergmanSpace.mkOfDifferentiableOn_apply_of_mem
          p α f f.differentiableOn _ hz,
        Complex.DiskWeightedBergmanSpace.mkOfDifferentiableOn_apply_of_mem
          p α g g.differentiableOn _ hz]
  rw [hFG, hF, hG, ← mul_add]
  exact mul_le_mul_of_nonneg_left (norm_add_le F G) (Real.rpow_nonneg hα1.le _)

end BergmanNormProperties


/-! ### 3. Compactness of $\mathscr{B} \hookrightarrow A_\alpha^p(\mathbb{D})$ (Lemma 3.1) -/

section Compactness

private lemma exists_subseq_tendstoLocallyUniformlyOn_bloch (f : ℕ → Complex.DiskBlochSpace)
    (hf : ∀ n, ‖f n‖ ≤ 1) :
    ∃ (σ : ℕ → ℕ) (g : Complex.DiskBlochSpace), StrictMono σ ∧ ‖g‖ ≤ 1 ∧
      TendstoLocallyUniformlyOn (fun k z ↦ f (σ k) z) g atTop (ball (0 : ℂ) 1) := by
  let rad : ℕ → ℝ := fun m ↦ 1 - 1 / (m + 2 : ℝ)
  have hrad_lt1 : ∀ m, rad m < 1 := fun m ↦ by
    dsimp only [rad]; linarith [show (0 : ℝ) < 1 / (m + 2 : ℝ) by positivity]
  have hstep : ∀ (m : ℕ) (σ : {s : ℕ → ℕ // StrictMono s}),
      ∃ τ : ℕ → ℕ, StrictMono τ ∧ ∃ gm : ℂ → ℂ,
        TendstoLocallyUniformlyOn (fun n z ↦ f (σ.1 (τ n)) z) gm atTop (ball (0 : ℂ) (rad m)) :=
    fun m σ ↦ by
      have hrad_pos : 0 < rad m := by
        have h : 1 / (m + 2 : ℝ) ≤ 1 / 2 := by
          rw [one_div_le_one_div (by positivity) two_pos]; linarith
        dsimp only [rad]; linarith
      let M : ℝ := 1 + (1 / 2 : ℝ) * Real.log ((1 + rad m) / (1 - rad m))
      have hM : 0 ≤ M := by
        have hlog : 0 ≤ Real.log ((1 + rad m) / (1 - rad m)) :=
          Real.log_nonneg ((one_le_div (sub_pos.mpr (hrad_lt1 m))).mpr (by linarith [hrad_pos]))
        dsimp only [M]; linarith
      obtain ⟨τ, gm, hτ, _, hconv⟩ := TauCeti.RiemannSurface.montel_tendstoLocallyUniformlyOn
        isOpen_ball hM
        (fun n ↦ (f (σ.1 n)).differentiableOn.mono (ball_subset_ball (hrad_lt1 m).le))
        (fun n z hz ↦ ((f (σ.1 n)).norm_apply_le_of_mem_closedBall (hrad_lt1 m)
          (ball_subset_closedBall hz)).trans (mul_le_of_le_one_right hM (hf _)))
      exact ⟨τ, hτ, gm, hconv⟩
  let nextChain : (m : ℕ) → (σ : {s : ℕ → ℕ // StrictMono s}) →
      {s : ℕ → ℕ // StrictMono s ∧ (∃ ρ, StrictMono ρ ∧ s = σ.1 ∘ ρ) ∧
        ∃ gm : ℂ → ℂ, TendstoLocallyUniformlyOn (fun n z ↦ f (s n) z) gm atTop
          (ball (0 : ℂ) (rad m))} := fun m σ ↦
    let h := hstep m σ
    ⟨σ.1 ∘ h.choose, σ.2.comp h.choose_spec.1, ⟨h.choose, h.choose_spec.1, rfl⟩, h.choose_spec.2⟩
  let chain : ℕ → {s : ℕ → ℕ // StrictMono s} :=
    Nat.rec ⟨id, strictMono_id⟩ fun m cur ↦ ⟨(nextChain m cur).1, (nextChain m cur).2.1⟩
  have hchain_sub : ∀ m, ∃ ρ, StrictMono ρ ∧ (chain (m + 1)).1 = (chain m).1 ∘ ρ :=
    fun m ↦ (nextChain m (chain m)).2.2.1
  have hchain_le : ∀ m k, ∃ ρ, StrictMono ρ ∧ (chain (m + k)).1 = (chain m).1 ∘ ρ := fun m k ↦ by
    induction k with
    | zero => exact ⟨id, strictMono_id, rfl⟩
    | succ k ih =>
      obtain ⟨ρ₁, hρ₁, h1⟩ := ih; obtain ⟨ρ₂, hρ₂, h2⟩ := hchain_sub (m + k)
      exact ⟨ρ₁ ∘ ρ₂, hρ₁.comp hρ₂, by change (chain (m + k + 1)).1 = _; rw [h2, h1]; rfl⟩
  let diag : ℕ → ℕ := fun n ↦ (chain (n + 1)).1 n
  have hdiag_mono : StrictMono diag := strictMono_nat_of_lt_succ fun n ↦ by
    obtain ⟨ρ, hρ, hstep_eq⟩ := hchain_sub (n + 1)
    calc diag n = (chain (n + 1)).1 n := rfl
      _ < (chain (n + 1)).1 (ρ (n + 1)) :=
          (chain (n + 1)).2 (lt_of_lt_of_le (Nat.lt_succ_self n) (hρ.id_le (n + 1)))
      _ = diag (n + 1) := by dsimp only [diag]; rw [hstep_eq]; rfl
  let g₀ : ℂ → ℂ := fun z ↦ limUnder atTop (fun k ↦ f (diag k) z)
  have hball_conv : ∀ m, TendstoLocallyUniformlyOn (fun k z ↦ f (diag k) z) g₀ atTop
      (ball (0 : ℂ) (rad m)) := fun m ↦ by
    obtain ⟨gm, hgm⟩ := (nextChain m (chain m)).2.2.2
    let η : ℕ → ℕ := fun k ↦ (hchain_le (m + 1) k).choose (m + k)
    have hη : ∀ k, diag (m + k) = (chain (m + 1)).1 (η k) := fun k ↦ by
      have hspec := congrFun (hchain_le (m + 1) k).choose_spec.2 (m + k)
      dsimp only [diag, η]; rwa [show m + k + 1 = m + 1 + k by omega]
    have hη_mono : StrictMono η := fun a b hab ↦ by
      by_contra hle
      have h1 : diag (m + a) < diag (m + b) := hdiag_mono (by omega)
      rw [hη a, hη b] at h1
      exact not_lt.mpr ((chain (m + 1)).2.monotone (not_lt.mp hle)) h1
    have hsub : TendstoLocallyUniformlyOn (fun k z ↦ f (diag k) z) gm atTop
        (ball (0 : ℂ) (rad m)) :=
      (tendstoLocallyUniformlyOn_iff_forall_isCompact isOpen_ball).mpr fun K hKsub hK ↦ by
        have hK_unif :=
          (tendstoLocallyUniformlyOn_iff_forall_isCompact isOpen_ball).mp hgm K hKsub hK
        rw [Metric.tendstoUniformlyOn_iff] at hK_unif ⊢
        intro ε hε; obtain ⟨N, hN⟩ := eventually_atTop.mp (hK_unif ε hε)
        refine eventually_atTop.mpr ⟨m + N, fun n hn z hz ↦ ?_⟩
        rw [← Nat.add_sub_cancel' (by omega : m ≤ n), hη (n - m)]
        exact hN (η (n - m)) ((by omega : N ≤ n - m).trans (hη_mono.id_le (n - m))) z hz
    exact hsub.congr_right fun z hz ↦ (hsub.tendsto_at hz).limUnder_eq.symm
  have hloc : TendstoLocallyUniformlyOn (fun k z ↦ f (diag k) z) g₀ atTop (ball (0 : ℂ) 1) := by
    rw [tendstoLocallyUniformlyOn_iff_forall_isCompact isOpen_ball]
    intro K hKsub hK
    rcases K.eq_empty_or_nonempty with rfl | hKne
    · simp [TendstoUniformlyOn]
    · obtain ⟨z₀, hz₀, hmax⟩ := hK.exists_isMaxOn hKne continuous_norm.continuousOn
      obtain ⟨m, hm⟩ := exists_nat_one_div_lt (sub_pos.mpr (mem_ball_zero_iff.mp (hKsub hz₀)))
      have hK_rad : K ⊆ ball (0 : ℂ) (rad m) := fun z hz ↦ by
        have hle1 : ‖z‖ ≤ ‖z₀‖ := hmax hz
        have hle2 : 1 / (m + 2 : ℝ) ≤ 1 / (m + 1 : ℝ) := by
          rw [one_div_le_one_div (by positivity) (by positivity)]; linarith
        rw [mem_ball_zero_iff]; dsimp only [rad]; linarith
      exact (tendstoLocallyUniformlyOn_iff_forall_isCompact isOpen_ball).mp
        (hball_conv m) K hK_rad hK
  have hg₀_diff : DifferentiableOn ℂ g₀ (ball (0 : ℂ) 1) :=
    hloc.differentiableOn (Eventually.of_forall fun k ↦ (f (diag k)).differentiableOn) isOpen_ball
  have hpt : ∀ z ∈ ball (0 : ℂ) 1, ‖g₀ 0‖ + (1 - ‖z‖ ^ 2) * ‖deriv g₀ z‖ ≤ 1 := fun z hz ↦
    le_of_tendsto (((hloc.tendsto_at (mem_ball_self zero_lt_one)).norm).add
      ((((hloc.deriv (Eventually.of_forall fun k ↦ (f (diag k)).differentiableOn)
        isOpen_ball).tendsto_at hz).norm).const_mul (1 - ‖z‖ ^ 2)))
      (Eventually.of_forall fun k ↦ by
        dsimp only [Function.comp_def]
        have hk := hf (diag k); rw [(f (diag k)).norm_eq_norm_zero_add_seminorm] at hk
        linarith [(f (diag k)).one_sub_sq_mul_norm_deriv_le_seminorm hz])
  let g := Complex.DiskBlochSpace.mkOfDifferentiableOn g₀ hg₀_diff
    (Complex.satisfiesBlochBound_iff.mpr
      ⟨1, fun z hz ↦ by linarith [hpt z hz, norm_nonneg (g₀ 0)]⟩)
  exact ⟨diag, g, hdiag_mono, g.norm_le_iff.mpr fun z hz ↦ by
    rw [Complex.DiskBlochSpace.mkOfDifferentiableOn_of_mem _ _ _ (mem_ball_self zero_lt_one),
      Complex.DiskBlochSpace.deriv_mkOfDifferentiableOn_of_mem _ _ _ hz]
    linarith [hpt z hz],
    hloc.congr_right fun z hz ↦
      (Complex.DiskBlochSpace.mkOfDifferentiableOn_of_mem _ _ _ hz).symm⟩

private lemma tendsto_bergmanNorm_of_tendstoLocallyUniformlyOn {α q Q : ℝ} (hα : -1 < α)
    (hq : 0 < q) {f : ℕ → Complex.DiskBlochSpace} (hf : ∀ k, ‖f k‖ ≤ 1)
    {g : Complex.DiskBlochSpace} (hloc : TendstoLocallyUniformlyOn (fun k z ↦ f k z) g atTop
      (ball (0 : ℂ) 1)) {p : ℕ → ℝ} (hp_pos : ∀ k, 0 < p k) (hp_le : ∀ k, p k ≤ Q)
    (hp_tend : Tendsto p atTop (𝓝 q)) :
    Tendsto (fun k ↦ ‖blochToNormalizedBergman (p k) α (hp_pos k) hα (f k)‖) atTop
      (𝓝 ‖blochToNormalizedBergman q α hq hα g‖) := by
  have hQ : 0 < Q := lt_of_lt_of_le (hp_pos 0) (hp_le 0)
  have hnorm_fk : ∀ k, ‖blochToNormalizedBergman (p k) α (hp_pos k) hα (f k)‖ =
      (∫ z, ‖f k z‖ ^ p k ∂Complex.normalizedWeightedDiskAreaMeasure α) ^ (1 / p k) :=
    fun k ↦ by
      let F := blochToNormalizedBergman (p k) α (hp_pos k) hα (f k)
      have heq_int : ∫ z, ‖F z‖ ^ p k ∂Complex.normalizedWeightedDiskAreaMeasure α =
          ∫ z, ‖f k z‖ ^ p k ∂Complex.normalizedWeightedDiskAreaMeasure α :=
        integral_congr_ae ((ae_mem_ball_normalizedWeightedDiskAreaMeasure α).mono fun z hz ↦ by
          dsimp only; rw [blochToNormalizedBergman_apply_of_mem _ _ _ _ _ hz])
      calc ‖F‖
          = (‖F‖ ^ p k) ^ (1 / p k) := by
              rw [← Real.rpow_mul F.norm_nonneg, mul_one_div_cancel (hp_pos k).ne', Real.rpow_one]
        _ = (∫ z, ‖f k z‖ ^ p k ∂Complex.normalizedWeightedDiskAreaMeasure α) ^ (1 / p k) := by
              rw [norm_normalizedBergman_rpow_eq_integral (hp_pos k) F, heq_int]
  have hnorm_g : ‖blochToNormalizedBergman q α hq hα g‖ =
      (∫ z, ‖g z‖ ^ q ∂Complex.normalizedWeightedDiskAreaMeasure α) ^ (1 / q) := by
    let G := blochToNormalizedBergman q α hq hα g
    have heq_int : ∫ z, ‖G z‖ ^ q ∂Complex.normalizedWeightedDiskAreaMeasure α =
        ∫ z, ‖g z‖ ^ q ∂Complex.normalizedWeightedDiskAreaMeasure α :=
      integral_congr_ae ((ae_mem_ball_normalizedWeightedDiskAreaMeasure α).mono fun z hz ↦ by
        dsimp only; rw [blochToNormalizedBergman_apply_of_mem _ _ _ _ _ hz])
    calc ‖G‖
        = (‖G‖ ^ q) ^ (1 / q) := by
            rw [← Real.rpow_mul G.norm_nonneg, mul_one_div_cancel hq.ne', Real.rpow_one]
      _ = (∫ z, ‖g z‖ ^ q ∂Complex.normalizedWeightedDiskAreaMeasure α) ^ (1 / q) := by
            rw [norm_normalizedBergman_rpow_eq_integral hq G, heq_int]
  simp_rw [hnorm_fk, hnorm_g]
  refine (tendsto_integral_of_dominated_convergence (fun z ↦ logGrowthFn z ^ Q)
    (fun k ↦ aestronglyMeasurable_normalizedWeightedDiskAreaMeasure_of_continuousOn
      ((f k).differentiableOn.continuousOn.norm.rpow_const
        fun _ _ ↦ Or.inr (hp_pos k).le))
    (integrable_log_growth_rpow hQ hα)
    (fun k ↦ (ae_mem_ball_normalizedWeightedDiskAreaMeasure α).mono fun z hz ↦ by
      rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
      have hf_le : ‖f k z‖ ≤ logGrowthFn z := ((f k).norm_apply_le_log_mul_norm hz).trans
        (mul_le_of_le_one_right (zero_le_one.trans (one_le_logGrowthFn hz)) (hf k))
      exact (Real.rpow_le_rpow (norm_nonneg _) hf_le (hp_pos k).le).trans
        (Real.rpow_le_rpow_of_exponent_le (one_le_logGrowthFn hz) (hp_le k)))
    ((ae_mem_ball_normalizedWeightedDiskAreaMeasure α).mono fun z hz ↦
      ((hloc.tendsto_at hz).norm).rpow hp_tend (Or.inr hq))).rpow
    (tendsto_const_nhds.div hp_tend hq.ne') (Or.inr (one_div_pos.mpr hq))

/-- Sequential compactness of the closed unit ball of `Complex.DiskBlochSpace` inside
$A_\alpha^p(\mathbb{D})$ for all `0 < p` and `-1 < α`. -/
theorem exists_subseq_tendsto_bergmanNorm_of_norm_le_one {p α : ℝ} (hp : 0 < p) (hα : -1 < α)
    (f : ℕ → Complex.DiskBlochSpace) (hf : ∀ n, ‖f n‖ ≤ 1) :
    ∃ (σ : ℕ → ℕ) (g : Complex.DiskBlochSpace), StrictMono σ ∧ ‖g‖ ≤ 1 ∧
      TendstoLocallyUniformlyOn (fun k z ↦ f (σ k) z) g atTop (ball (0 : ℂ) 1) ∧
      Filter.Tendsto
        (fun k ↦ ‖blochToNormalizedBergman p α hp hα (f (σ k) - g)‖) atTop (𝓝 0) ∧
      Filter.Tendsto
        (fun k ↦ ‖blochToNormalizedBergman p α hp hα (f (σ k))‖) atTop
        (𝓝 ‖blochToNormalizedBergman p α hp hα g‖) := by
  obtain ⟨σ, g, hσ, hg, hloc⟩ := exists_subseq_tendstoLocallyUniformlyOn_bloch f hf
  refine ⟨σ, g, hσ, hg, hloc, ?_,
    tendsto_bergmanNorm_of_tendstoLocallyUniformlyOn hα hp (fun k ↦ hf (σ k)) hloc
      (fun _ ↦ hp) (fun _ ↦ le_rfl) tendsto_const_nhds⟩
  have hint_tend : Tendsto
      (fun k ↦ ∫ z, ‖f (σ k) z - g z‖ ^ p ∂Complex.normalizedWeightedDiskAreaMeasure α)
      atTop (𝓝 0) := by
    have hint0 : ∫ _z : ℂ, (0 : ℝ) ∂Complex.normalizedWeightedDiskAreaMeasure α = 0 := by simp
    rw [← hint0]
    refine tendsto_integral_of_dominated_convergence (fun z ↦ 2 ^ p * logGrowthFn z ^ p)
      (fun k ↦ aestronglyMeasurable_normalizedWeightedDiskAreaMeasure_of_continuousOn
        (((f (σ k)).differentiableOn.continuousOn.sub
          g.differentiableOn.continuousOn).norm.rpow_const fun _ _ ↦ Or.inr hp.le))
      ((integrable_log_growth_rpow hp hα).const_mul _)
      (fun k ↦ (ae_mem_ball_normalizedWeightedDiskAreaMeasure α).mono fun z hz ↦ by
        rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) p)]
        have h1 : ‖f (σ k) z‖ ≤ logGrowthFn z := ((f (σ k)).norm_apply_le_log_mul_norm hz).trans
          (mul_le_of_le_one_right (zero_le_one.trans (one_le_logGrowthFn hz)) (hf _))
        have h2 : ‖g z‖ ≤ logGrowthFn z := (g.norm_apply_le_log_mul_norm hz).trans
          (mul_le_of_le_one_right (zero_le_one.trans (one_le_logGrowthFn hz)) hg)
        exact (Real.rpow_le_rpow (norm_nonneg _)
          ((norm_sub_le _ _).trans (by linarith)) hp.le).trans_eq
          (Real.mul_rpow zero_le_two (zero_le_one.trans (one_le_logGrowthFn hz))))
      ((ae_mem_ball_normalizedWeightedDiskAreaMeasure α).mono fun z hz ↦ by
        have h0 : Tendsto (fun k ↦ ‖f (σ k) z - g z‖) atTop (𝓝 0) := by
          simpa using ((hloc.tendsto_at hz).sub_const (g z)).norm
        simpa [Real.zero_rpow hp.ne'] using h0.rpow_const (Or.inr hp.le))
  have hnorm_eq : ∀ k, ‖blochToNormalizedBergman p α hp hα (f (σ k) - g)‖ =
      (∫ z, ‖f (σ k) z - g z‖ ^ p ∂Complex.normalizedWeightedDiskAreaMeasure α) ^ (1 / p) :=
    fun k ↦ by
      let D := blochToNormalizedBergman p α hp hα (f (σ k) - g)
      have heq_int : ∫ z, ‖D z‖ ^ p ∂Complex.normalizedWeightedDiskAreaMeasure α =
          ∫ z, ‖f (σ k) z - g z‖ ^ p ∂Complex.normalizedWeightedDiskAreaMeasure α :=
        integral_congr_ae ((ae_mem_ball_normalizedWeightedDiskAreaMeasure α).mono fun z hz ↦ by
          dsimp only
          rw [blochToNormalizedBergman_apply_of_mem _ _ _ _ _ hz,
            Complex.DiskBlochSpace.sub_apply])
      calc ‖D‖
          = (‖D‖ ^ p) ^ (1 / p) := by
              rw [← Real.rpow_mul D.norm_nonneg, mul_one_div_cancel hp.ne', Real.rpow_one]
        _ = (∫ z, ‖f (σ k) z - g z‖ ^ p
              ∂Complex.normalizedWeightedDiskAreaMeasure α) ^ (1 / p) := by
              rw [norm_normalizedBergman_rpow_eq_integral hp D, heq_int]
  simp_rw [hnorm_eq]
  simpa only [Real.zero_rpow (one_div_ne_zero hp.ne')] using
    hint_tend.rpow_const (Or.inr (one_div_pos.mpr hp).le)

section CompactOperator

variable (p α : ℝ) [Fact (1 ≤ p)] [Fact (-1 < α)]

private lemma p_pos_of_fact : 0 < p := zero_lt_one.trans_le (Fact.out : 1 ≤ p)

private def toWeightedBergman (f : Complex.DiskBlochSpace) :
    Complex.DiskWeightedBergmanSpace p α :=
  Complex.DiskWeightedBergmanSpace.mkOfDifferentiableOn p α f f.differentiableOn
    ((integrable_norm_rpow_iff
      (Complex.aestronglyMeasurable_weightedDiskAreaMeasure_of_continuousOn
        (α := α) f.differentiableOn.continuousOn)
      (ENNReal.ofReal_pos.mpr (p_pos_of_fact p)).ne' ENNReal.ofReal_ne_top).mp (by
        rw [ENNReal.toReal_ofReal (p_pos_of_fact p).le]
        exact (integrable_normalizedWeightedDiskAreaMeasure_iff Fact.out).mp
          (integrable_norm_rpow_of_bloch (p_pos_of_fact p) Fact.out f)))

/-- Continuous linear inclusion $\mathscr{B} \hookrightarrow A_\alpha^p(\mathbb{D})$
for `1 ≤ p` and `-1 < α`. -/
def blochToWeightedBergmanCLM :
    Complex.DiskBlochSpace →L[ℂ] Complex.DiskWeightedBergmanSpace p α :=
  LinearMap.mkContinuous
    { toFun := toWeightedBergman p α
      map_add' := fun f g ↦ Complex.DiskWeightedBergmanSpace.ext fun z hz ↦ by
        simp [toWeightedBergman, Complex.DiskWeightedBergmanSpace.add_apply,
          Complex.DiskWeightedBergmanSpace.mkOfDifferentiableOn_apply_of_mem _ _ _ _ _ hz]
      map_smul' := fun c f ↦ Complex.DiskWeightedBergmanSpace.ext fun z hz ↦ by
        simp [toWeightedBergman, Complex.DiskWeightedBergmanSpace.smul_apply,
          Complex.DiskWeightedBergmanSpace.mkOfDifferentiableOn_apply_of_mem _ _ _ _ _ hz] }
    ((α + 1) ^ (-(1 / p)) * logGrowthBound p α)
    (fun f ↦ by
      have hp0 := p_pos_of_fact p
      have hα : -1 < α := Fact.out
      have hα1 : 0 < α + 1 := by linarith
      have hnorm := norm_normalizedBergman_eq_mul_diskWeightedBergmanNorm
        (blochToNormalizedBergman p α hp0 hα f) (toWeightedBergman p α f) fun z hz ↦ by
          rw [blochToNormalizedBergman_apply_of_mem p α hp0 hα f hz, toWeightedBergman,
            Complex.DiskWeightedBergmanSpace.mkOfDifferentiableOn_apply_of_mem _ _ _ _ _ hz]
      have hcancel : (α + 1) ^ (-(1 / p)) * ((α + 1) ^ (1 / p) * ‖toWeightedBergman p α f‖) =
          ‖toWeightedBergman p α f‖ := by
        rw [← mul_assoc, ← Real.rpow_add hα1, neg_add_cancel, Real.rpow_zero, one_mul]
      dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
      rw [← hcancel, ← hnorm, mul_assoc]
      exact mul_le_mul_of_nonneg_left
        (norm_blochToNormalizedBergman_le_logGrowthBound_mul_norm hp0 hα f)
        (Real.rpow_nonneg hα1.le _))

/-- Pointwise evaluation of `blochToWeightedBergmanCLM p α f` as an indicator on `ball 0 1`. -/
theorem blochToWeightedBergmanCLM_def (f : Complex.DiskBlochSpace) (z : ℂ) :
    blochToWeightedBergmanCLM p α f z = (ball (0 : ℂ) 1).indicator f z := by
  rw [blochToWeightedBergmanCLM]; change toWeightedBergman p α f z = _; rw [toWeightedBergman]
  exact Complex.DiskWeightedBergmanSpace.mkOfDifferentiableOn_def p α _ _ _ z

/-- On `Metric.ball (0 : ℂ) 1`, `blochToWeightedBergmanCLM p α f` agrees with `f`. -/
@[simp]
theorem blochToWeightedBergmanCLM_apply_of_mem (f : Complex.DiskBlochSpace) {z : ℂ}
    (hz : z ∈ ball (0 : ℂ) 1) : blochToWeightedBergmanCLM p α f z = f z := by
  rw [blochToWeightedBergmanCLM_def, indicator_of_mem hz]

/-- Outside `Metric.ball (0 : ℂ) 1`, `blochToWeightedBergmanCLM p α f` vanishes. -/
theorem blochToWeightedBergmanCLM_apply_of_notMem (f : Complex.DiskBlochSpace) {z : ℂ}
    (hz : z ∉ ball (0 : ℂ) 1) : blochToWeightedBergmanCLM p α f z = 0 := by
  rw [blochToWeightedBergmanCLM_def, indicator_of_notMem hz]

/-- The inclusion operator `blochToWeightedBergmanCLM p α` is compact. -/
theorem isCompact_closure_blochToWeightedBergmanCLM_closedBall :
    IsCompact (closure ((blochToWeightedBergmanCLM p α) '' closedBall 0 1)) := by
  rw [isCompact_iff_isSeqCompact]; intro u hu
  have hex : ∀ n : ℕ, ∃ f : Complex.DiskBlochSpace,
      ‖f‖ ≤ 1 ∧ dist (u n) (blochToWeightedBergmanCLM p α f) < 1 / (n + 1 : ℝ) := fun n ↦ by
    obtain ⟨_, ⟨f, hf, rfl⟩, hd⟩ :=
      Metric.mem_closure_iff.mp (hu n) (1 / (n + 1 : ℝ)) (by positivity)
    exact ⟨f, mem_closedBall_zero_iff.mp hf, hd⟩
  choose f hf hdist using hex
  have hp0 := p_pos_of_fact p; have hα : -1 < α := Fact.out; have hα1 : 0 < α + 1 := by linarith
  obtain ⟨σ, g, hσ, hg, _, hberg, _⟩ :=
    exists_subseq_tendsto_bergmanNorm_of_norm_le_one (p := p) (α := α) hp0 hα f hf
  refine ⟨blochToWeightedBergmanCLM p α g,
    subset_closure ⟨g, mem_closedBall_zero_iff.mpr hg, rfl⟩, σ, hσ, ?_⟩
  have h_img_tend : Tendsto (fun k ↦ dist (blochToWeightedBergmanCLM p α (f (σ k)))
      (blochToWeightedBergmanCLM p α g)) atTop (𝓝 0) := by
    have heq : ∀ k, dist (blochToWeightedBergmanCLM p α (f (σ k)))
        (blochToWeightedBergmanCLM p α g) =
        (α + 1) ^ (-(1 / p)) * ‖blochToNormalizedBergman p α hp0 hα (f (σ k) - g)‖ :=
      fun k ↦ by
        rw [dist_eq_norm, ← map_sub]
        have hnorm := norm_normalizedBergman_eq_mul_diskWeightedBergmanNorm
          (blochToNormalizedBergman p α hp0 hα (f (σ k) - g))
          (blochToWeightedBergmanCLM p α (f (σ k) - g)) fun z hz ↦ by
            rw [blochToNormalizedBergman_apply_of_mem p α hp0 hα _ hz,
              blochToWeightedBergmanCLM_apply_of_mem _ _ _ hz]
        have hcancel : (α + 1) ^ (-(1 / p)) * ((α + 1) ^ (1 / p) *
            ‖blochToWeightedBergmanCLM p α (f (σ k) - g)‖) =
            ‖blochToWeightedBergmanCLM p α (f (σ k) - g)‖ := by
          rw [← mul_assoc, ← Real.rpow_add hα1, neg_add_cancel, Real.rpow_zero, one_mul]
        rw [← hnorm] at hcancel
        exact hcancel.symm
    simp_rw [heq]; simpa only [mul_zero] using hberg.const_mul ((α + 1) ^ (-(1 / p)))
  have h_inv_tend : Tendsto (fun k ↦ (1 : ℝ) / ((σ k : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat.comp hσ.tendsto_atTop
  rw [Metric.tendsto_nhds]; intro ε hε
  filter_upwards [Metric.tendsto_nhds.mp h_img_tend (ε / 2) (half_pos hε),
    Metric.tendsto_nhds.mp h_inv_tend (ε / 2) (half_pos hε)] with k hk1 hk2
  rw [Real.dist_eq, sub_zero, abs_of_nonneg dist_nonneg] at hk1
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hk2
  change dist (u (σ k)) (blochToWeightedBergmanCLM p α g) < ε
  exact (dist_triangle _ (blochToWeightedBergmanCLM p α (f (σ k))) _).trans_lt
    (by linarith [hdist (σ k)])

end CompactOperator

end Compactness

/-! ### 4. Inclusion Constants $C_\alpha(p)$ and $\tilde{C}_\alpha(p)$ -/

section InclusionConstants

/-- Operator norm of $\mathscr{B} \hookrightarrow A_\alpha^p(\mathbb{D})$, guarded to `0`
outside `0 < p ∧ -1 < α`. -/
def blochBergmanNorm (α p : ℝ) : ℝ :=
  if h : 0 < p ∧ -1 < α then
    sSup ((fun f : Complex.DiskBlochSpace ↦
      ‖blochToNormalizedBergman p α h.1 h.2 f‖) '' closedBall 0 1)
  else 0

/-- Definitional expansion of `blochBergmanNorm`. -/
theorem blochBergmanNorm_def (α p : ℝ) :
    blochBergmanNorm α p =
      if h : 0 < p ∧ -1 < α then
        sSup ((fun f : Complex.DiskBlochSpace ↦
          ‖blochToNormalizedBergman p α h.1 h.2 f‖) '' closedBall 0 1)
      else 0 := by
  rw [blochBergmanNorm]

/-- On `0 < p` and `-1 < α`, `blochBergmanNorm α p` equals the supremum of
`‖blochToNormalizedBergman p α hp hα f‖` over the closed unit ball of `Complex.DiskBlochSpace`. -/
theorem blochBergmanNorm_eq_sSup {p α : ℝ} (hp : 0 < p) (hα : -1 < α) :
    blochBergmanNorm α p =
      sSup ((fun f : Complex.DiskBlochSpace ↦
        ‖blochToNormalizedBergman p α hp hα f‖) '' closedBall 0 1) := by
  rw [blochBergmanNorm_def, dite_eq_left (⟨hp, hα⟩ : 0 < p ∧ -1 < α)]

/-- Restricted inclusion norm $\tilde{C}_\alpha(p)$ over Bloch functions vanishing at `0`,
guarded to `0` outside `0 < p ∧ -1 < α`. -/
def blochBergmanNormZero (α p : ℝ) : ℝ :=
  if h : 0 < p ∧ -1 < α then
    sSup ((fun f : Complex.DiskBlochSpace ↦
      ‖blochToNormalizedBergman p α h.1 h.2 f‖) ''
      {f : Complex.DiskBlochSpace | ‖f‖ ≤ 1 ∧ f 0 = 0})
  else 0

/-- Definitional expansion of `blochBergmanNormZero`. -/
theorem blochBergmanNormZero_def (α p : ℝ) :
    blochBergmanNormZero α p =
      if h : 0 < p ∧ -1 < α then
        sSup ((fun f : Complex.DiskBlochSpace ↦
          ‖blochToNormalizedBergman p α h.1 h.2 f‖) ''
          {f : Complex.DiskBlochSpace | ‖f‖ ≤ 1 ∧ f 0 = 0})
      else 0 := by
  rw [blochBergmanNormZero]

/-- On `0 < p` and `-1 < α`, `blochBergmanNormZero α p` equals the supremum of
`‖blochToNormalizedBergman p α hp hα f‖` over normalized Bloch functions vanishing at `0`. -/
theorem blochBergmanNormZero_eq_sSup {p α : ℝ} (hp : 0 < p) (hα : -1 < α) :
    blochBergmanNormZero α p =
      sSup ((fun f : Complex.DiskBlochSpace ↦
        ‖blochToNormalizedBergman p α hp hα f‖) ''
        {f : Complex.DiskBlochSpace | ‖f‖ ≤ 1 ∧ f 0 = 0}) := by
  rw [blochBergmanNormZero_def, dite_eq_left (⟨hp, hα⟩ : 0 < p ∧ -1 < α)]

private lemma bddAbove_blochBergmanImage {p α : ℝ} (hp : 0 < p) (hα : -1 < α) :
    BddAbove ((fun f : Complex.DiskBlochSpace ↦
      ‖blochToNormalizedBergman p α hp hα f‖) '' closedBall 0 1) :=
  ⟨logGrowthBound p α, by
    rintro _ ⟨f, hf, rfl⟩
    exact (norm_blochToNormalizedBergman_le_logGrowthBound_mul_norm hp hα f).trans
      (mul_le_of_le_one_right (logGrowthBound_nonneg p α) (mem_closedBall_zero_iff.mp hf))⟩

private lemma bddAbove_blochBergmanZeroImage {p α : ℝ} (hp : 0 < p) (hα : -1 < α) :
    BddAbove ((fun f : Complex.DiskBlochSpace ↦
      ‖blochToNormalizedBergman p α hp hα f‖) ''
      {f : Complex.DiskBlochSpace | ‖f‖ ≤ 1 ∧ f 0 = 0}) :=
  (bddAbove_blochBergmanImage hp hα).mono (image_mono fun _ hf ↦ mem_closedBall_zero_iff.mpr hf.1)

private lemma exists_extremal_on_bloch_set {p α : ℝ} (hp : 0 < p) (hα : -1 < α)
    {S₀ : Set Complex.DiskBlochSpace} (hS₀ : (0 : Complex.DiskBlochSpace) ∈ S₀)
    (hS₁ : ∀ f ∈ S₀, ‖f‖ ≤ 1)
    (hS_lim : ∀ (f : ℕ → Complex.DiskBlochSpace) (g : Complex.DiskBlochSpace),
      (∀ n, f n ∈ S₀) → ‖g‖ ≤ 1 →
      TendstoLocallyUniformlyOn (fun k z ↦ f k z) g atTop (ball (0 : ℂ) 1) → g ∈ S₀) :
    ∃ f ∈ S₀, ‖blochToNormalizedBergman p α hp hα f‖ =
      sSup ((fun g : Complex.DiskBlochSpace ↦ ‖blochToNormalizedBergman p α hp hα g‖) '' S₀) := by
  let S := (fun g : Complex.DiskBlochSpace ↦ ‖blochToNormalizedBergman p α hp hα g‖) '' S₀
  have hS_ne : S.Nonempty := ⟨‖blochToNormalizedBergman p α hp hα 0‖, 0, hS₀, rfl⟩
  have hS_bdd : BddAbove S := (bddAbove_blochBergmanImage hp hα).mono
    (image_mono fun f hf ↦ mem_closedBall_zero_iff.mpr (hS₁ f hf))
  have hex : ∀ n : ℕ, ∃ f ∈ S₀,
      sSup S - ((n : ℝ) + 1)⁻¹ < ‖blochToNormalizedBergman p α hp hα f‖ := fun n ↦ by
    obtain ⟨_, ⟨f, hf, rfl⟩, hy⟩ := exists_lt_of_lt_csSup hS_ne
      (sub_lt_self (sSup S) (by positivity : (0 : ℝ) < ((n : ℝ) + 1)⁻¹))
    exact ⟨f, hf, hy⟩
  choose f hf hlt using hex
  obtain ⟨σ, g, hσ, hg, hloc, _, hnorm⟩ :=
    exists_subseq_tendsto_bergmanNorm_of_norm_le_one (p := p) (α := α) hp hα f
      fun n ↦ hS₁ _ (hf n)
  have h_inv : Tendsto (fun k ↦ ((σ k : ℝ) + 1)⁻¹) atTop (𝓝 0) := by
    simpa only [one_div, Function.comp_def] using
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp hσ.tendsto_atTop
  have hlow : Tendsto (fun k ↦ sSup S - ((σ k : ℝ) + 1)⁻¹) atTop (𝓝 (sSup S)) := by
    simpa only [sub_zero] using (tendsto_const_nhds (x := sSup S)).sub h_inv
  exact ⟨g, hS_lim (fun k ↦ f (σ k)) g (fun k ↦ hf (σ k)) hg hloc, tendsto_nhds_unique hnorm
    (tendsto_of_tendsto_of_tendsto_of_le_of_le hlow tendsto_const_nhds
      (fun k ↦ (hlt (σ k)).le) (fun k ↦ le_csSup hS_bdd ⟨f (σ k), hf (σ k), rfl⟩))⟩

/-- Attainment of the supremum `blochBergmanNorm α p` for `0 < p` and `-1 < α`. -/
theorem exists_extremal_blochBergmanNorm {p α : ℝ} (hp : 0 < p) (hα : -1 < α) :
    ∃ f : Complex.DiskBlochSpace,
      ‖f‖ ≤ 1 ∧ ‖blochToNormalizedBergman p α hp hα f‖ = blochBergmanNorm α p := by
  rw [blochBergmanNorm_eq_sSup hp hα]
  obtain ⟨f, hf, heq⟩ := exists_extremal_on_bloch_set hp hα (mem_closedBall_self zero_le_one)
    (fun _ hf ↦ mem_closedBall_zero_iff.mp hf) (fun _ _ _ hg _ ↦ mem_closedBall_zero_iff.mpr hg)
  exact ⟨f, mem_closedBall_zero_iff.mp hf, heq⟩

/-- Attainment of the supremum `blochBergmanNormZero α p` for `0 < p` and `-1 < α`. -/
theorem exists_extremal_blochBergmanNormZero {p α : ℝ} (hp : 0 < p) (hα : -1 < α) :
    ∃ f : Complex.DiskBlochSpace, ‖f‖ ≤ 1 ∧ f 0 = 0 ∧
      ‖blochToNormalizedBergman p α hp hα f‖ = blochBergmanNormZero α p := by
  rw [blochBergmanNormZero_eq_sSup hp hα]
  obtain ⟨f, hf, heq⟩ := exists_extremal_on_bloch_set hp hα
    (S₀ := {f : Complex.DiskBlochSpace | ‖f‖ ≤ 1 ∧ f 0 = 0})
    ⟨by simp, Complex.DiskBlochSpace.zero_apply 0⟩ (fun _ hf ↦ hf.1)
    fun fn g hfn hg hloc ↦ ⟨hg, by
      have h0 := hloc.tendsto_at (mem_ball_self zero_lt_one)
      simp_rw [fun k ↦ (hfn k).2] at h0
      exact tendsto_nhds_unique h0 tendsto_const_nhds⟩
  exact ⟨f, hf.1, hf.2, heq⟩

private lemma scale_bergmanNorm_le {p α : ℝ} (hp : 0 < p) (hα : -1 < α)
    (f : Complex.DiskBlochSpace) {M : ℝ} (hbound : ∀ u : Complex.DiskBlochSpace,
      ‖u‖ ≤ 1 → (f 0 = 0 → u 0 = 0) → ‖blochToNormalizedBergman p α hp hα u‖ ≤ M) :
    ‖blochToNormalizedBergman p α hp hα f‖ ≤ M * ‖f‖ := by
  by_cases hf : f = 0
  · subst hf
    rw [blochToNormalizedBergman_zero, Complex.NormalizedWeightedBergmanSpace.norm_zero,
      norm_zero, mul_zero]
  · have hfnorm : 0 < ‖f‖ := norm_pos_iff.mpr hf
    let u : Complex.DiskBlochSpace := ((‖f‖⁻¹ : ℝ) : ℂ) • f
    have hle := hbound u (by
      rw [norm_smul, Complex.norm_of_nonneg (inv_nonneg.mpr hfnorm.le),
        inv_mul_cancel₀ hfnorm.ne'])
      (fun h0 ↦ by rw [Complex.DiskBlochSpace.smul_apply, h0, mul_zero])
    rw [norm_blochToNormalizedBergman_const_mul hp hα ((‖f‖⁻¹ : ℝ) : ℂ) f,
      Complex.norm_of_nonneg (inv_nonneg.mpr hfnorm.le), inv_mul_le_iff₀ hfnorm, mul_comm] at hle
    exact hle

/-- Operator-norm bound `‖f‖_{A_\alpha^p} ≤ C_\alpha(p) * ‖f‖_{\mathscr{B}}`. -/
theorem bergmanNorm_le_blochBergmanNorm_mul {p α : ℝ} (hp : 0 < p) (hα : -1 < α)
    (f : Complex.DiskBlochSpace) :
    ‖blochToNormalizedBergman p α hp hα f‖ ≤ blochBergmanNorm α p * ‖f‖ :=
  scale_bergmanNorm_le hp hα f fun u hu _ ↦ by
    rw [blochBergmanNorm_eq_sSup hp hα]
    exact le_csSup (bddAbove_blochBergmanImage hp hα) ⟨u, mem_closedBall_zero_iff.mpr hu, rfl⟩

/-- Restricted operator-norm bound `‖f‖_{A_\alpha^p} ≤ \tilde{C}_\alpha(p) * ‖f‖_{\mathscr{B}}`
whenever `f 0 = 0`. -/
theorem bergmanNorm_le_blochBergmanNormZero_mul {p α : ℝ} (hp : 0 < p) (hα : -1 < α)
    (f : Complex.DiskBlochSpace) (hf0 : f 0 = 0) :
    ‖blochToNormalizedBergman p α hp hα f‖ ≤ blochBergmanNormZero α p * ‖f‖ :=
  scale_bergmanNorm_le hp hα f fun u hu hu0 ↦ by
    rw [blochBergmanNormZero_eq_sSup hp hα]
    exact le_csSup (bddAbove_blochBergmanZeroImage hp hα) ⟨u, ⟨hu, hu0 hf0⟩, rfl⟩

/-- Upper-bound characterization of `blochBergmanNorm α p`. -/
theorem blochBergmanNorm_le_iff {p α M : ℝ} (hp : 0 < p) (hα : -1 < α) :
    blochBergmanNorm α p ≤ M ↔
      ∀ f : Complex.DiskBlochSpace, ‖f‖ ≤ 1 → ‖blochToNormalizedBergman p α hp hα f‖ ≤ M := by
  rw [blochBergmanNorm_eq_sSup hp hα]
  exact ⟨fun hle f hf ↦ (le_csSup (bddAbove_blochBergmanImage hp hα)
    ⟨f, mem_closedBall_zero_iff.mpr hf, rfl⟩).trans hle,
    fun h ↦ csSup_le ⟨‖blochToNormalizedBergman p α hp hα 0‖, 0, mem_closedBall_self zero_le_one,
      rfl⟩ (by rintro _ ⟨f, hf, rfl⟩; exact h f (mem_closedBall_zero_iff.mp hf))⟩

/-- Upper-bound characterization of `blochBergmanNormZero α p`. -/
theorem blochBergmanNormZero_le_iff {p α M : ℝ} (hp : 0 < p) (hα : -1 < α) :
    blochBergmanNormZero α p ≤ M ↔
      ∀ f : Complex.DiskBlochSpace, ‖f‖ ≤ 1 → f 0 = 0 →
        ‖blochToNormalizedBergman p α hp hα f‖ ≤ M := by
  rw [blochBergmanNormZero_eq_sSup hp hα]
  exact ⟨fun hle f hf hf0 ↦ (le_csSup (bddAbove_blochBergmanZeroImage hp hα)
    ⟨f, ⟨hf, hf0⟩, rfl⟩).trans hle,
    fun h ↦ csSup_le ⟨‖blochToNormalizedBergman p α hp hα 0‖, 0,
      ⟨by simp, Complex.DiskBlochSpace.zero_apply 0⟩, rfl⟩
      (by rintro _ ⟨f, hf, rfl⟩; exact h f hf.1 hf.2)⟩

/-- `1 ≤ blochBergmanNorm α p` for all `0 < p` and `-1 < α` (tested on the constant `1`). -/
theorem one_le_blochBergmanNorm {p α : ℝ} (hp : 0 < p) (hα : -1 < α) :
    1 ≤ blochBergmanNorm α p := by
  let c₁ := Complex.DiskBlochSpace.monomial 0
  have hbn : ‖blochToNormalizedBergman p α hp hα c₁‖ = 1 := by
    rw [← one_smul ℂ c₁, norm_blochToNormalizedBergman_const hp hα 1, norm_one]
  rw [blochBergmanNorm_eq_sSup hp hα]
  exact hbn.symm.trans_le (le_csSup (bddAbove_blochBergmanImage hp hα)
    ⟨c₁, mem_closedBall_zero_iff.mpr Complex.DiskBlochSpace.norm_monomial_zero.le, rfl⟩)

/-- `0 < blochBergmanNormZero α p` for all `0 < p` and `-1 < α` (tested on `z ↦ z`). -/
theorem blochBergmanNormZero_pos {p α : ℝ} (hp : 0 < p) (hα : -1 < α) :
    0 < blochBergmanNormZero α p := by
  let z₁ := Complex.DiskBlochSpace.monomial 1
  have hpos : 0 < ‖blochToNormalizedBergman p α hp hα z₁‖ :=
    lt_of_le_of_ne (Complex.NormalizedWeightedBergmanSpace.norm_nonneg _) (Ne.symm fun h0 ↦ by
      have hz_eq := (Complex.NormalizedWeightedBergmanSpace.norm_eq_zero hp hα).mp h0
      have hhalf := congrArg (fun g : Complex.NormalizedWeightedBergmanSpace p α ↦
        g ((1 / 2 : ℝ) : ℂ)) hz_eq
      rw [blochToNormalizedBergman_apply_of_mem p α hp hα z₁
          (by rw [mem_ball_zero_iff, Complex.norm_real]; norm_num),
        Complex.NormalizedWeightedBergmanSpace.zero_apply,
        Complex.DiskBlochSpace.monomial_apply_of_mem 1
          (by rw [mem_ball_zero_iff, Complex.norm_real]; norm_num), pow_one] at hhalf
      norm_num at hhalf)
  rw [blochBergmanNormZero_eq_sSup hp hα]
  exact hpos.trans_le (le_csSup (bddAbove_blochBergmanZeroImage hp hα)
    ⟨z₁, ⟨Complex.DiskBlochSpace.norm_monomial_one.le, by
      rw [Complex.DiskBlochSpace.monomial_apply_of_mem 1 (mem_ball_self zero_lt_one), pow_one]⟩,
      rfl⟩)

/-- `blochBergmanNormZero α p ≤ blochBergmanNorm α p` for `0 < p` and `-1 < α`. -/
theorem blochBergmanNormZero_le_blochBergmanNorm {p α : ℝ} (hp : 0 < p) (hα : -1 < α) :
    blochBergmanNormZero α p ≤ blochBergmanNorm α p := by
  rw [blochBergmanNormZero_eq_sSup hp hα, blochBergmanNorm_eq_sSup hp hα]
  exact csSup_le ⟨‖blochToNormalizedBergman p α hp hα 0‖, 0,
      ⟨by simp, Complex.DiskBlochSpace.zero_apply 0⟩, rfl⟩
    (by rintro _ ⟨f, hf, rfl⟩
        exact le_csSup (bddAbove_blochBergmanImage hp hα)
          ⟨f, mem_closedBall_zero_iff.mpr hf.1, rfl⟩)

/-- Monotonicity of `blochBergmanNorm α` in the exponent `p > 0`. -/
theorem blochBergmanNorm_mono {p₁ p₂ α : ℝ} (hp₁ : 0 < p₁) (hp₁₂ : p₁ ≤ p₂) (hα : -1 < α) :
    blochBergmanNorm α p₁ ≤ blochBergmanNorm α p₂ := by
  have hp₂ : 0 < p₂ := hp₁.trans_le hp₁₂
  rw [blochBergmanNorm_eq_sSup hp₁ hα, blochBergmanNorm_eq_sSup hp₂ hα]
  exact csSup_le
    ⟨‖blochToNormalizedBergman p₁ α hp₁ hα 0‖, 0, mem_closedBall_self zero_le_one, rfl⟩
    (by rintro _ ⟨f, hf, rfl⟩
        refine (norm_le_norm_of_le_exponent hp₁ hp₁₂ hα
          (blochToNormalizedBergman p₁ α hp₁ hα f)
          (blochToNormalizedBergman p₂ α hp₂ hα f) fun z hz ↦ ?_).trans
          (le_csSup (bddAbove_blochBergmanImage hp₂ hα) ⟨f, hf, rfl⟩)
        rw [blochToNormalizedBergman_apply_of_mem p₁ α hp₁ hα f hz,
          blochToNormalizedBergman_apply_of_mem p₂ α hp₂ hα f hz])

/-- Strict monotonicity of `blochBergmanNormZero α` on `(0, ∞)` for `-1 < α`. -/
theorem blochBergmanNormZero_strictMono {α : ℝ} (hα : -1 < α) :
    StrictMonoOn (blochBergmanNormZero α) (Ioi 0) := by
  intro p₁ hp₁ p₂ hp₂ hp₁₂
  let _ : Fact (-1 < α) := ⟨hα⟩
  obtain ⟨f, hf, hf0, hfeq⟩ := exists_extremal_blochBergmanNormZero hp₁ hα
  let F₁ := blochToNormalizedBergman p₁ α hp₁ hα f
  let F₂ := blochToNormalizedBergman p₂ α hp₂ hα f
  have hpos : 0 < ‖F₁‖ := hfeq ▸ blochBergmanNormZero_pos hp₁ hα
  set q : ℝ := p₂ / p₁
  have hq1 : 1 < q := (one_lt_div hp₁).mpr hp₁₂
  let g : ℂ → ℝ := fun z ↦ ‖F₁ z‖ ^ p₁
  have hF₂_int : Integrable (fun z ↦ g z ^ q) (Complex.normalizedWeightedDiskAreaMeasure α) :=
    (integrable_norm_rpow_of_normalizedBergman hp₂ F₂).congr
      ((ae_mem_ball_normalizedWeightedDiskAreaMeasure α).mono fun z hz ↦ by
        dsimp only [g]
        rw [blochToNormalizedBergman_apply_of_mem p₂ α hp₂ hα f hz,
          blochToNormalizedBergman_apply_of_mem p₁ α hp₁ hα f hz,
          ← Real.rpow_mul (norm_nonneg _), mul_div_cancel₀ p₂ hp₁.ne'])
  have hstrict := (strictConvexOn_rpow hq1).ae_eq_const_or_map_average_lt
    (continuousOn_id.rpow_const fun _ _ ↦ Or.inr (zero_lt_one.trans hq1).le) isClosed_Ici
    (Eventually.of_forall fun z ↦ Real.rpow_nonneg (norm_nonneg _) p₁)
    (integrable_norm_rpow_of_normalizedBergman hp₁ F₁) hF₂_int
  have hlt_pow : (∫ z, g z ∂Complex.normalizedWeightedDiskAreaMeasure α) ^ q <
      ∫ z, g z ^ q ∂Complex.normalizedWeightedDiskAreaMeasure α := by
    rcases hstrict with hae | hlt
    · exfalso
      have heq_ball := Measure.eqOn_open_of_ae_eq
        (ae_ball_of_ae_normalizedWeightedDiskAreaMeasure hα hae) isOpen_ball
        (F₁.differentiableOn.continuousOn.norm.rpow_const fun _ _ ↦ Or.inr hp₁.le)
        continuousOn_const
      have h0 : g 0 = average (Complex.normalizedWeightedDiskAreaMeasure α) g :=
        heq_ball (mem_ball_self zero_lt_one)
      rw [average_eq_integral, show g 0 = 0 by
        dsimp only [g, F₁]
        rw [blochToNormalizedBergman_apply_of_mem p₁ α hp₁ hα f (mem_ball_self zero_lt_one),
          hf0, norm_zero, Real.zero_rpow hp₁.ne']] at h0
      have hpow0 : ‖F₁‖ ^ p₁ = 0 := by
        rw [norm_normalizedBergman_rpow_eq_integral hp₁ F₁, ← h0]
      exact hpos.ne' ((Real.rpow_eq_zero F₁.norm_nonneg hp₁.ne').mp hpow0)
    · simp only [average_eq_integral] at hlt; exact hlt
  have hlt_norm : ‖F₁‖ < ‖F₂‖ := by
    have h1 :
        ‖F₁‖ = ((∫ z, g z ∂Complex.normalizedWeightedDiskAreaMeasure α) ^ q) ^ (1 / p₂) := by
      rw [← Real.rpow_mul (integral_nonneg fun z ↦ Real.rpow_nonneg (norm_nonneg _) p₁),
        show q * (1 / p₂) = 1 / p₁ by dsimp only [q]; field_simp [hp₁.ne', hp₂.ne'],
        ← norm_normalizedBergman_rpow_eq_integral hp₁ F₁, ← Real.rpow_mul F₁.norm_nonneg,
        mul_one_div_cancel hp₁.ne', Real.rpow_one]
    have h2 : ∫ z, g z ^ q ∂Complex.normalizedWeightedDiskAreaMeasure α = ‖F₂‖ ^ p₂ := by
      rw [norm_normalizedBergman_rpow_eq_integral hp₂ F₂]
      refine integral_congr_ae
        ((ae_mem_ball_normalizedWeightedDiskAreaMeasure α).mono fun z hz ↦ ?_)
      dsimp only [g]
      rw [blochToNormalizedBergman_apply_of_mem p₁ α hp₁ hα f hz,
        blochToNormalizedBergman_apply_of_mem p₂ α hp₂ hα f hz,
        ← Real.rpow_mul (norm_nonneg _), mul_div_cancel₀ p₂ hp₁.ne']
    have hF₂_eq : ‖F₂‖ = (‖F₂‖ ^ p₂) ^ (1 / p₂) := by
      rw [← Real.rpow_mul F₂.norm_nonneg, mul_one_div_cancel hp₂.ne', Real.rpow_one]
    rw [h1, hF₂_eq, ← h2]
    exact Real.rpow_lt_rpow (Real.rpow_nonneg (integral_nonneg fun _ ↦
      Real.rpow_nonneg (norm_nonneg _) p₁) q) hlt_pow (one_div_pos.mpr hp₂)
  rw [blochBergmanNormZero_eq_sSup hp₂ hα]
  exact hfeq.symm.trans_lt (hlt_norm.trans_le (le_csSup (bddAbove_blochBergmanZeroImage hp₂ hα)
    ⟨f, ⟨hf, hf0⟩, rfl⟩))

/-- `blochBergmanNorm α p = max 1 (blochBergmanNormZero α p)` for all `1 ≤ p` and `-1 < α`. -/
theorem blochBergmanNorm_eq_max_one_blochBergmanNormZero {p α : ℝ} (hp : 1 ≤ p) (hα : -1 < α) :
    blochBergmanNorm α p = max 1 (blochBergmanNormZero α p) := by
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  let _ : Fact (-1 < α) := ⟨hα⟩
  refine le_antisymm ?_ (max_le (one_le_blochBergmanNorm hp0 hα)
    (blochBergmanNormZero_le_blochBergmanNorm hp0 hα))
  refine (blochBergmanNorm_le_iff hp0 hα).mpr fun f hf ↦ ?_
  let c₀ : Complex.DiskBlochSpace := (f 0) • Complex.DiskBlochSpace.monomial 0
  let g : Complex.DiskBlochSpace := f - c₀
  have hg_eq : ∀ z ∈ ball (0 : ℂ) 1, g z = f z - f 0 := fun z hz ↦ by
    dsimp only [g, c₀]; rw [Complex.DiskBlochSpace.sub_apply, Complex.DiskBlochSpace.smul_apply,
      Complex.DiskBlochSpace.monomial_apply_of_mem 0 hz, pow_zero, mul_one]
  have hg0 : g 0 = 0 := by rw [hg_eq 0 (mem_ball_self zero_lt_one), sub_self]
  have hg_deriv : ∀ z ∈ ball (0 : ℂ) 1, deriv g z = deriv f z := fun z hz ↦ by
    have hev : g =ᶠ[𝓝 z] fun w ↦ f w - f 0 := eventually_of_mem (isOpen_ball.mem_nhds hz) hg_eq
    rw [hev.deriv_eq, deriv_sub_const]
  have hg_norm : ‖g‖ = f.seminorm := by
    rw [g.norm_eq_norm_zero_add_seminorm, hg0, norm_zero, zero_add]
    exact le_antisymm
      (g.seminorm_le_iff.mpr fun z hz ↦ by
        rw [hg_deriv z hz]; exact f.one_sub_sq_mul_norm_deriv_le_seminorm hz)
      (f.seminorm_le_iff.mpr fun z hz ↦ by
        rw [← hg_deriv z hz]; exact g.one_sub_sq_mul_norm_deriv_le_seminorm hz)
  have hsplit : f = c₀ + g := (add_sub_cancel c₀ f).symm
  calc ‖blochToNormalizedBergman p α hp0 hα f‖
      = ‖blochToNormalizedBergman p α hp0 hα c₀ + blochToNormalizedBergman p α hp0 hα g‖ := by
          conv_lhs => rw [hsplit, blochToNormalizedBergman_add]
    _ ≤ ‖blochToNormalizedBergman p α hp0 hα c₀‖ + ‖blochToNormalizedBergman p α hp0 hα g‖ :=
        norm_normalizedBergman_add_le hp hα _ _
    _ ≤ ‖f 0‖ + blochBergmanNormZero α p * ‖g‖ := by
        rw [norm_blochToNormalizedBergman_const hp0 hα (f 0)]
        gcongr; exact bergmanNorm_le_blochBergmanNormZero_mul hp0 hα g hg0
    _ ≤ max 1 (blochBergmanNormZero α p) * ‖f 0‖ +
          max 1 (blochBergmanNormZero α p) * f.seminorm := by
        rw [hg_norm]
        exact add_le_add (le_mul_of_one_le_left (norm_nonneg _) (le_max_left _ _))
          (mul_le_mul_of_nonneg_right (le_max_right _ _) f.seminorm_nonneg)
    _ ≤ max 1 (blochBergmanNormZero α p) := by
        rw [← mul_add, ← f.norm_eq_norm_zero_add_seminorm]
        exact mul_le_of_le_one_right (le_max_of_le_left zero_le_one) hf

/-- Right-continuity of `blochBergmanNormZero α` on `(0, ∞)` via Montel and dominated
convergence. -/
theorem tendsto_blochBergmanNormZero_nhdsGT {α q : ℝ} (hα : -1 < α) (hq : 0 < q) :
    Filter.Tendsto (blochBergmanNormZero α) (nhdsWithin q (Ioi q))
      (𝓝 (blochBergmanNormZero α q)) := by
  have hmono : MonotoneOn (blochBergmanNormZero α) (Ioi 0) :=
    (blochBergmanNormZero_strictMono hα).monotoneOn
  rw [Metric.tendsto_nhdsWithin_nhds]; intro ε hε; by_contra! hbad
  let p : ℕ → ℝ := fun n ↦ q + ((n : ℝ) + 1)⁻¹
  have hp_pos : ∀ n, 0 < p n := fun n ↦ by dsimp only [p]; positivity
  have hseq : ∀ n : ℕ, blochBergmanNormZero α q + ε ≤ blochBergmanNormZero α (p n) := fun n ↦ by
    obtain ⟨x, hx_mem, hx_lt, hx_dist⟩ := hbad ((n : ℝ) + 1)⁻¹ (by positivity)
    have hxq : q < x := hx_mem
    have hxn : x < p n := by
      rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hxq)] at hx_lt; dsimp only [p]; linarith
    have hle1 := hmono hq (hq.trans hxq) hxq.le
    have hle2 := hmono (hq.trans hxq) (hp_pos n) hxn.le
    rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hle1)] at hx_dist; linarith
  choose f hf hf0 hfeq using fun n ↦ exists_extremal_blochBergmanNormZero (hp_pos n) hα
  obtain ⟨σ, g, hσ, hg, hloc⟩ := exists_subseq_tendstoLocallyUniformlyOn_bloch f hf
  have hg0 : g 0 = 0 := by
    have h0 := hloc.tendsto_at (mem_ball_self zero_lt_one)
    simp_rw [hf0] at h0; exact tendsto_nhds_unique h0 tendsto_const_nhds
  have h_inv : Tendsto (fun k ↦ ((σ k : ℝ) + 1)⁻¹) atTop (𝓝 0) := by
    simpa only [one_div, Function.comp_def] using
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp hσ.tendsto_atTop
  have hp_tend : Tendsto (fun k ↦ p (σ k)) atTop (𝓝 q) := by
    simpa only [p, add_zero] using (tendsto_const_nhds (x := q)).add h_inv
  have hnorm_tend := tendsto_bergmanNorm_of_tendstoLocallyUniformlyOn (Q := q + 1) hα hq
    (fun k ↦ hf (σ k)) hloc (fun k ↦ hp_pos (σ k))
    (fun k ↦ by have : ((σ k : ℝ) + 1)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith); linarith)
    hp_tend
  have hlow : blochBergmanNormZero α q + ε ≤ ‖blochToNormalizedBergman q α hq hα g‖ :=
    le_of_tendsto_of_tendsto' tendsto_const_nhds hnorm_tend
      fun k ↦ (hseq (σ k)).trans_eq (hfeq (σ k)).symm
  have hup : ‖blochToNormalizedBergman q α hq hα g‖ ≤ blochBergmanNormZero α q := by
    rw [blochBergmanNormZero_eq_sSup hq hα]
    exact le_csSup (bddAbove_blochBergmanZeroImage hq hα) ⟨g, ⟨hg, hg0⟩, rfl⟩
  linarith

end InclusionConstants

/-! ### 5. $L^p \to L^\infty$ Limit, Blowup, and Chebyshev's Inequality (Lemma B) -/

section AsymptoticsAndChebyshev

/-- Canonical `Complex.NormalizedWeightedBergmanSpace p α` element induced by a bounded
holomorphic function on `Metric.ball (0 : ℂ) 1` for `0 < p` and `-1 < α`. -/
def normalizedBergmanOfBdd {p α : ℝ} (hp : 0 < p) (hα : -1 < α) {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (ball (0 : ℂ) 1))
    (hbdd : BddAbove ((fun z ↦ ‖f z‖) '' ball (0 : ℂ) 1)) :
    Complex.NormalizedWeightedBergmanSpace p α :=
  Complex.NormalizedWeightedBergmanSpace.mkOfDifferentiableOn p α f hf (by
    let _ : Fact (-1 < α) := ⟨hα⟩
    set M : ℝ := sSup ((fun z ↦ ‖f z‖) '' ball (0 : ℂ) 1)
    have hint : Integrable (fun z ↦ ‖f z‖ ^ p) (Complex.normalizedWeightedDiskAreaMeasure α) := by
      refine (integrable_const (M ^ p)).mono'
        (aestronglyMeasurable_normalizedWeightedDiskAreaMeasure_of_continuousOn
          (hf.continuousOn.norm.rpow_const fun _ _ ↦ Or.inr hp.le))
        ((ae_mem_ball_normalizedWeightedDiskAreaMeasure α).mono fun z hz ↦ ?_)
      rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) p)]
      exact Real.rpow_le_rpow (norm_nonneg _) (le_csSup hbdd ⟨z, hz, rfl⟩) hp.le
    exact lintegral_guardedEnormRpow_lt_top_of_integrable hp hint)

/-- Pointwise evaluation of `normalizedBergmanOfBdd hp hα hf hbdd` as an indicator on
`Metric.ball (0 : ℂ) 1`. -/
theorem normalizedBergmanOfBdd_def {p α : ℝ} (hp : 0 < p) (hα : -1 < α) {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (ball (0 : ℂ) 1))
    (hbdd : BddAbove ((fun z ↦ ‖f z‖) '' ball (0 : ℂ) 1)) (z : ℂ) :
    normalizedBergmanOfBdd hp hα hf hbdd z = (ball (0 : ℂ) 1).indicator f z := by
  rw [normalizedBergmanOfBdd, Complex.NormalizedWeightedBergmanSpace.mkOfDifferentiableOn_def]

/-- On `Metric.ball (0 : ℂ) 1`, `normalizedBergmanOfBdd hp hα hf hbdd` agrees with `f`. -/
@[simp]
theorem normalizedBergmanOfBdd_apply_of_mem {p α : ℝ} (hp : 0 < p) (hα : -1 < α) {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (ball (0 : ℂ) 1))
    (hbdd : BddAbove ((fun z ↦ ‖f z‖) '' ball (0 : ℂ) 1)) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    normalizedBergmanOfBdd hp hα hf hbdd z = f z := by
  rw [normalizedBergmanOfBdd_def, indicator_of_mem hz]

private lemma eventually_le_normalizedBergman_of_lt_norm {α : ℝ} (hα : -1 < α) {f : ℂ → ℂ}
    (hf_cont : ContinuousOn f (ball (0 : ℂ) 1))
    (F : ∀ p : ℝ, 0 < p → Complex.NormalizedWeightedBergmanSpace p α)
    (hF : ∀ p (hp : 0 < p), ∀ z ∈ ball (0 : ℂ) 1, F p hp z = f z)
    {L₀ L : ℝ} (hL₀ : 0 ≤ L₀) (hLL₀ : L < L₀) (hex : ∃ z₀ ∈ ball (0 : ℂ) 1, L₀ < ‖f z₀‖) :
    ∀ᶠ p : ℝ in atTop, L ≤ if hp : 0 < p then ‖F p hp‖ else 0 := by
  obtain ⟨z₀, hz₀, hz₀_gt⟩ := hex
  obtain ⟨δ₁, hδ₁, hsub₁⟩ := Metric.isOpen_iff.mp isOpen_ball z₀ hz₀
  obtain ⟨δ₂, hδ₂, hcont₂⟩ := Metric.eventually_nhds_iff.mp
    (((hf_cont.continuousAt (isOpen_ball.mem_nhds hz₀)).norm).eventually (Ioi_mem_nhds hz₀_gt))
  let δ := min δ₁ δ₂
  let μδ := (Complex.normalizedWeightedDiskAreaMeasure α).real (ball z₀ δ)
  have hsub : ball z₀ δ ⊆ ball (0 : ℂ) 1 := (ball_subset_ball (min_le_left _ _)).trans hsub₁
  have hμ_pos : 0 < μδ := normalizedWeightedDiskAreaMeasure_ball_pos hα (lt_min hδ₁ hδ₂) hsub
  have hμ_tend : Tendsto (fun p : ℝ ↦ L₀ * μδ ^ p⁻¹) atTop (𝓝 L₀) := by
    simpa using (tendsto_const_nhds.rpow tendsto_inv_atTop_zero (Or.inl hμ_pos.ne')).const_mul L₀
  filter_upwards [eventually_gt_atTop (0 : ℝ),
    hμ_tend.eventually (Ioi_mem_nhds hLL₀)] with p hp hμ_gt
  rw [dite_eq_left hp]
  have hint := integrable_norm_rpow_of_normalizedBergman hp (F p hp)
  have hpow : (L₀ * μδ ^ (1 / p)) ^ p ≤ ‖F p hp‖ ^ p := by
    let _ : Fact (-1 < α) := ⟨hα⟩
    rw [Real.mul_rpow hL₀ (Real.rpow_nonneg hμ_pos.le _), ← Real.rpow_mul hμ_pos.le,
      one_div_mul_cancel hp.ne', Real.rpow_one,
      norm_normalizedBergman_rpow_eq_integral hp (F p hp)]
    calc L₀ ^ p * μδ
        = ∫ _z in ball z₀ δ, L₀ ^ p ∂Complex.normalizedWeightedDiskAreaMeasure α := by
          rw [setIntegral_const, smul_eq_mul, mul_comm]
      _ ≤ ∫ z in ball z₀ δ, ‖F p hp z‖ ^ p ∂Complex.normalizedWeightedDiskAreaMeasure α :=
          setIntegral_mono_on (integrableOn_const (measure_ne_top _ _)) hint.integrableOn
            measurableSet_ball fun z hz ↦ by
              rw [hF p hp z (hsub hz)]
              exact Real.rpow_le_rpow hL₀
                (hcont₂ ((mem_ball.mp hz).trans_le (min_le_right _ _))).le hp.le
      _ ≤ ∫ z, ‖F p hp z‖ ^ p ∂Complex.normalizedWeightedDiskAreaMeasure α :=
          setIntegral_le_integral hint (Eventually.of_forall fun _ ↦
            Real.rpow_nonneg (norm_nonneg _) p)
  have hlow := (Real.rpow_le_rpow_iff (mul_nonneg hL₀ (Real.rpow_nonneg hμ_pos.le _))
    (F p hp).norm_nonneg hp).mp hpow
  rw [one_div] at hlow; exact hμ_gt.le.trans hlow

/-- For any bounded holomorphic function `f` on `ball 0 1`,
`‖normalizedBergmanOfBdd hp hα hf hbdd‖ → ‖f‖_∞` as `p → ∞`. -/
theorem tendsto_bergmanNorm_atTop_of_bddAbove {α : ℝ} (hα : -1 < α) {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (ball (0 : ℂ) 1))
    (hbdd : BddAbove ((fun z ↦ ‖f z‖) '' ball (0 : ℂ) 1)) :
    Tendsto (fun p : ℝ ↦ if hp : 0 < p then ‖normalizedBergmanOfBdd hp hα hf hbdd‖ else 0)
      atTop (𝓝 (sSup ((fun z ↦ ‖f z‖) '' ball (0 : ℂ) 1))) := by
  let _ : Fact (-1 < α) := ⟨hα⟩
  let S := (fun z ↦ ‖f z‖) '' ball (0 : ℂ) 1
  set M := sSup S
  have hM_nn : 0 ≤ M :=
    (norm_nonneg (f 0)).trans (le_csSup hbdd ⟨0, mem_ball_self zero_lt_one, rfl⟩)
  have h_le : ∀ (p : ℝ) (hp : 0 < p), ‖normalizedBergmanOfBdd hp hα hf hbdd‖ ≤ M :=
    fun p hp ↦ norm_normalizedBergman_le_of_forall_norm_le hp hα _ hM_nn fun z hz ↦ by
      rw [normalizedBergmanOfBdd_apply_of_mem hp hα hf hbdd hz]
      exact le_csSup hbdd ⟨z, hz, rfl⟩
  rw [Metric.tendsto_atTop]; intro ε hε
  rcases hM_nn.eq_or_lt with hM0 | hMpos
  · exact ⟨1, fun p hp ↦ by
      have hp0 : 0 < p := zero_lt_one.trans_le hp
      rw [dite_eq_left hp0]
      have h0 := le_antisymm ((h_le p hp0).trans_eq hM0.symm)
        (Complex.NormalizedWeightedBergmanSpace.norm_nonneg _)
      simpa [← hM0, h0] using hε⟩
  · set L₀ := max 0 (M - ε / 4)
    have hL₀M : L₀ < M := max_lt hMpos (sub_lt_self M (div_pos hε (by norm_num)))
    obtain ⟨_, ⟨z₀, hz₀, rfl⟩, hz₀_gt⟩ :=
      exists_lt_of_lt_csSup (⟨‖f 0‖, 0, mem_ball_self zero_lt_one, rfl⟩ : S.Nonempty) hL₀M
    obtain ⟨N, hN⟩ := eventually_atTop.mp ((eventually_le_normalizedBergman_of_lt_norm hα
      hf.continuousOn (fun p hp ↦ normalizedBergmanOfBdd hp hα hf hbdd)
      (fun p hp z hz ↦ normalizedBergmanOfBdd_apply_of_mem hp hα hf hbdd hz)
      (le_max_left _ _) (show M - ε / 2 < L₀ by linarith [le_max_right (0 : ℝ) (M - ε / 4)])
      ⟨z₀, hz₀, hz₀_gt⟩).and (eventually_gt_atTop (0 : ℝ)))
    refine ⟨N, fun p hp ↦ ?_⟩
    have hp0 : 0 < p := (hN p hp).2
    have hlow := (hN p hp).1
    rw [dite_eq_left hp0] at hlow ⊢
    rw [Real.dist_eq, abs_lt]
    exact ⟨by linarith, by linarith [h_le p hp0]⟩

/-- For any unbounded function `f ∈ ⋂_{p > 0} A_\alpha^p(\mathbb{D})`, its $A_\alpha^p$ norm
tends to `∞` as `p → ∞`. -/
theorem tendsto_bergmanNorm_atTop_of_not_bddAbove {α : ℝ} (hα : -1 < α) {f : ℂ → ℂ}
    (hf_diff : DifferentiableOn ℂ f (ball (0 : ℂ) 1))
    (hf : ∀ p : ℝ, 0 < p →
      ∫⁻ z in ball (0 : ℂ) 1, Complex.guardedEnormRpow p (f z)
        ∂Complex.normalizedWeightedDiskAreaMeasure α < ⊤)
    (hunb : ¬ BddAbove ((fun z ↦ ‖f z‖) '' ball (0 : ℂ) 1)) :
    Tendsto (fun p : ℝ ↦
      if hp : 0 < p then
        ‖Complex.NormalizedWeightedBergmanSpace.mkOfDifferentiableOn p α f hf_diff (hf p hp)‖
      else 0) atTop atTop := by
  rw [tendsto_atTop_atTop]; intro M; set L₀ := max M 0 + 1
  have hex : ∃ z₀ ∈ ball (0 : ℂ) 1, L₀ < ‖f z₀‖ := by
    by_contra! hle; exact hunb ⟨L₀, by rintro _ ⟨z, hz, rfl⟩; exact hle z hz⟩
  exact eventually_atTop.mp (eventually_le_normalizedBergman_of_lt_norm hα hf_diff.continuousOn
    (fun p hp ↦
      Complex.NormalizedWeightedBergmanSpace.mkOfDifferentiableOn p α f hf_diff (hf p hp))
    (fun p hp z hz ↦
      Complex.NormalizedWeightedBergmanSpace.mkOfDifferentiableOn_apply_of_mem
        p α f hf_diff (hf p hp) hz)
    (by positivity) (show M < L₀ by dsimp only [L₀]; linarith [le_max_left M 0]) hex)

/-- Blowup of `\tilde{C}_\alpha(p)` as `p → ∞` (witnessed by `negLogOneSub`). -/
theorem tendsto_blochBergmanNormZero_atTop {α : ℝ} (hα : -1 < α) :
    Tendsto (blochBergmanNormZero α) atTop atTop := by
  let f₀ := Complex.DiskBlochSpace.negLogOneSub
  have hf₀_ne : f₀ ≠ 0 := fun h ↦ by
    have hval := congrArg (fun f : Complex.DiskBlochSpace ↦ f ((1 / 2 : ℝ) : ℂ)) h
    rw [Complex.DiskBlochSpace.negLogOneSub_apply_of_mem
      (by rw [mem_ball_zero_iff, Complex.norm_real]; norm_num),
      Complex.DiskBlochSpace.zero_apply] at hval
    have hre := congrArg Complex.re hval
    have h12 : (1 : ℂ) - ((1 / 2 : ℝ) : ℂ) = (((1 / 2 : ℝ) : ℝ) : ℂ) := by push_cast; ring
    rw [Complex.neg_re, h12, ← Complex.ofReal_log (by norm_num), Complex.ofReal_re,
      Complex.zero_re, neg_eq_zero] at hre
    linarith [Real.log_neg (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1)]
  have hf₀_pos : 0 < ‖f₀‖ := norm_pos_iff.mpr hf₀_ne
  let u : Complex.DiskBlochSpace := ((‖f₀‖⁻¹ : ℝ) : ℂ) • f₀
  have hu : ‖u‖ ≤ 1 := by
    rw [norm_smul, Complex.norm_of_nonneg (inv_nonneg.mpr hf₀_pos.le),
      inv_mul_cancel₀ hf₀_pos.ne']
  have hu0 : u 0 = 0 := by
    dsimp only [u, f₀]; rw [Complex.DiskBlochSpace.smul_apply,
      Complex.DiskBlochSpace.negLogOneSub_apply_of_mem (mem_ball_self zero_lt_one)]; simp
  have hunb : ¬ BddAbove ((fun z ↦ ‖u z‖) '' ball (0 : ℂ) 1) := by
    rintro ⟨M, hM⟩
    refine Complex.DiskBlochSpace.not_bddAbove_norm_negLogOneSub ⟨‖f₀‖ * M, ?_⟩
    rintro _ ⟨z, hz, rfl⟩
    have hle := hM ⟨z, hz, rfl⟩; dsimp only [u] at hle
    rw [Complex.DiskBlochSpace.smul_apply, norm_mul,
      Complex.norm_of_nonneg (inv_nonneg.mpr hf₀_pos.le), inv_mul_le_iff₀ hf₀_pos] at hle
    exact hle
  refine tendsto_atTop_mono' atTop ?_ (tendsto_bergmanNorm_atTop_of_not_bddAbove hα
    u.differentiableOn (fun p hp ↦ lintegral_guardedEnormRpow_bloch_lt_top hp hα u) hunb)
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with p hp
  rw [dite_eq_left hp, blochBergmanNormZero_eq_sSup hp hα]
  exact le_csSup (bddAbove_blochBergmanZeroImage hp hα) ⟨u, ⟨hu, hu0⟩, rfl⟩

/-- Blowup of `C_\alpha(p)` as `p → ∞`. -/
theorem tendsto_blochBergmanNorm_atTop {α : ℝ} (hα : -1 < α) :
    Tendsto (blochBergmanNorm α) atTop atTop :=
  tendsto_atTop_mono' atTop
    ((eventually_gt_atTop (0 : ℝ)).mono fun _ hp ↦ blochBergmanNormZero_le_blochBergmanNorm hp hα)
    (tendsto_blochBergmanNormZero_atTop hα)

/-- Chebyshev's integral inequality: for a probability measure `σ` concentrated on `Set.Ioo a b`
and monotone increasing functions `f, g` on `Set.Ioo a b` with `f`, `g`, `f * g` integrable,
`(∫ x in Ioo a b, f x ∂σ) * (∫ x in Ioo a b, g x ∂σ) ≤ ∫ x in Ioo a b, f x * g x ∂σ`. -/
theorem chebyshev_integral_ineq {a b : ℝ} {σ : Measure ℝ} [IsProbabilityMeasure σ]
    (hsupp : ∀ᵐ x ∂σ, x ∈ Ioo a b) {f g : ℝ → ℝ}
    (hf_mono : MonotoneOn f (Ioo a b)) (hg_mono : MonotoneOn g (Ioo a b))
    (hf : Integrable f σ) (hg : Integrable g σ) (hfg : Integrable (fun x ↦ f x * g x) σ) :
    (∫ x in Ioo a b, f x ∂σ) * (∫ x in Ioo a b, g x ∂σ) ≤
      ∫ x in Ioo a b, f x * g x ∂σ := by
  have hset : ∀ {h : ℝ → ℝ}, ∫ x in Ioo a b, h x ∂σ = ∫ x, h x ∂σ := fun {h} ↦ by
    rw [← integral_indicator measurableSet_Ioo]
    exact integral_congr_ae (hsupp.mono fun x hx ↦ indicator_of_mem hx h)
  rw [hset, hset, hset]
  have h_nn : ∀ᵐ p ∂(σ.prod σ), 0 ≤ (f p.1 - f p.2) * (g p.1 - g p.2) := by
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae hsupp,
      Measure.quasiMeasurePreserving_snd.ae hsupp] with p hp1 hp2
    rcases le_total p.1 p.2 with h12 | h21
    · exact mul_nonneg_of_nonpos_of_nonpos
        (sub_nonpos.mpr (hf_mono hp1 hp2 h12)) (sub_nonpos.mpr (hg_mono hp1 hp2 h12))
    · exact mul_nonneg
        (sub_nonneg.mpr (hf_mono hp2 hp1 h21)) (sub_nonneg.mpr (hg_mono hp2 hp1 h21))
  let F₁ : ℝ × ℝ → ℝ := fun p ↦ (fun x ↦ f x * g x) p.1 * (fun _ ↦ (1 : ℝ)) p.2
  let F₂ : ℝ × ℝ → ℝ := fun p ↦ f p.1 * g p.2
  let F₃ : ℝ × ℝ → ℝ := fun p ↦ g p.1 * f p.2
  let F₄ : ℝ × ℝ → ℝ := fun p ↦ (fun _ ↦ (1 : ℝ)) p.1 * (fun y ↦ f y * g y) p.2
  have hi1 : Integrable F₁ (σ.prod σ) := hfg.mul_prod (integrable_const (1 : ℝ))
  have hi2 : Integrable F₂ (σ.prod σ) := hf.mul_prod hg
  have hi3 : Integrable F₃ (σ.prod σ) := hg.mul_prod hf
  have hi4 : Integrable F₄ (σ.prod σ) := (integrable_const (1 : ℝ)).mul_prod hfg
  have hI1 : ∫ p, F₁ p ∂(σ.prod σ) = ∫ x, f x * g x ∂σ := by
    rw [show ∫ p, F₁ p ∂(σ.prod σ) = (∫ x, f x * g x ∂σ) * ∫ _y, (1 : ℝ) ∂σ from
        integral_prod_mul (fun x ↦ f x * g x) (fun _ ↦ (1 : ℝ)),
      integral_const, smul_eq_mul, Measure.real, measure_univ, ENNReal.toReal_one, one_mul,
      mul_one]
  have hI4 : ∫ p, F₄ p ∂(σ.prod σ) = ∫ x, f x * g x ∂σ := by
    rw [show ∫ p, F₄ p ∂(σ.prod σ) = (∫ _x, (1 : ℝ) ∂σ) * ∫ y, f y * g y ∂σ from
        integral_prod_mul (fun _ ↦ (1 : ℝ)) (fun y ↦ f y * g y),
      integral_const, smul_eq_mul, Measure.real, measure_univ, ENNReal.toReal_one, one_mul,
      one_mul]
  have heq : (fun p : ℝ × ℝ ↦ (f p.1 - f p.2) * (g p.1 - g p.2)) =
      fun p : ℝ × ℝ ↦ (F₁ p - F₂ p) - (F₃ p - F₄ p) := by
    funext p; dsimp only [F₁, F₂, F₃, F₄]; ring
  have hdiff : ∫ p : ℝ × ℝ, (f p.1 - f p.2) * (g p.1 - g p.2) ∂(σ.prod σ) =
      2 * ∫ x, f x * g x ∂σ - 2 * ((∫ x, f x ∂σ) * ∫ x, g x ∂σ) := by
    rw [heq, integral_sub (f := fun p ↦ F₁ p - F₂ p) (g := fun p ↦ F₃ p - F₄ p)
        (hi1.sub hi2) (hi3.sub hi4), integral_sub hi1 hi2, integral_sub hi3 hi4,
      hI1, hI4,
      show ∫ p, F₂ p ∂(σ.prod σ) = (∫ x, f x ∂σ) * ∫ x, g x ∂σ from integral_prod_mul f g,
      show ∫ p, F₃ p ∂(σ.prod σ) = (∫ x, g x ∂σ) * ∫ x, f x ∂σ from integral_prod_mul g f]
    ring
  linarith [integral_nonneg_of_ae h_nn]

end AsymptoticsAndChebyshev

end Papers.arxiv_2107_11315

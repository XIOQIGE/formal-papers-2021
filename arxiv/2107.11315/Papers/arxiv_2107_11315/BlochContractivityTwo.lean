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
public import Papers.arxiv_2107_11315.WeightedBergman
public import Papers.arxiv_2107_11315.BlochCompactness
public import Papers.arxiv_2107_11315.BlochContractivity

import PaperLib.Analysis.Complex.DiskSpace.WeightedHardyStein
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Hilbert-Space Contractivity via Hardy--Stein and Extended Threshold (Theorem 3.4, Corollary 3.5)

Formalizes Theorem 3.4 and Corollary 3.5 of Section 3 of Adrián Llinares
(`arXiv:2107.11315`, compiled source lines 460--517) on `blochToNormalizedBergman` and
`Real.eulerBeta` under standard Lean axioms:

1. **Hilbert-space contractivity (Theorem 3.4)**:
   for $\alpha \ge 0$, $\|f\|_{A_\alpha^2}^2 \le |f(0)|^2 + \rho_{\mathscr{B}}(f)^2 / (\alpha + 1)$
   via the Hardy--Stein identity, whence `‖blochToNormalizedBergman 2 α two_pos _ f‖ ≤ ‖f‖` for all
   $f \in \mathscr{B}$ with equality if and only if $f$ is constant on $\mathbb{D}$, and
   $C_\alpha(2) = 1$.
2. **Extended contractivity threshold (Corollary 3.5)**:
   for $\alpha \ge 0$, there exists $p_\alpha > 2 \max \{1, B(\tfrac{1}{2}, \alpha + 1)^{-1}\}$
   (using `Real.eulerBeta`) such that $C_\alpha(p) = 1$ (equivalently
   `‖blochToNormalizedBergman p α _ _ f‖ ≤ ‖f‖`) for all $p \in (0, p_\alpha]$.

## Source correspondence

* `NormsOfInclusionsBetweenSomeSpacesOfAnalyticFunctions.tex`
  (`arXiv:2107.11315`, lines 460--517):
  - Theorem 3.4: `bergmanNorm_two_sq_le`, `bergmanNorm_two_le_norm`,
    `bergmanNorm_two_eq_norm_iff`, `blochBergmanNorm_two_eq_one`.
  - Corollary 3.5: `exists_contractivity_exponent_gt`.
-/

public section

noncomputable section

open Filter MeasureTheory Metric Set Topology
open scoped ENNReal Real ComplexConjugate

namespace Papers.arxiv_2107_11315

/-! ### 1. Hilbert-Space Contractivity via Hardy--Stein (Theorem 3.4) -/

section Contractive2

private lemma integrableOn_ball_diskAreaMeasure_of_continuousOn {E : Type*} [NormedAddCommGroup E]
    {r : ℝ} (hr1 : r < 1) {φ : ℂ → E} (hcont : ContinuousOn φ (closedBall (0 : ℂ) r)) :
    IntegrableOn φ (ball (0 : ℂ) r) Complex.diskAreaMeasure := by
  have hv : IntegrableOn φ (ball (0 : ℂ) r) volume :=
    (hcont.integrableOn_compact (isCompact_closedBall 0 r)).mono_set ball_subset_closedBall
  have hr_v : IntegrableOn φ (ball (0 : ℂ) r) (volume.restrict (ball (0 : ℂ) 1)) := by
    dsimp only [IntegrableOn]
    rw [Measure.restrict_restrict measurableSet_ball,
      inter_eq_self_of_subset_left (ball_subset_ball hr1.le)]
    exact hv
  dsimp only [IntegrableOn]
  rw [Complex.diskAreaMeasure_def, Measure.restrict_smul]
  exact hr_v.smul_measure ENNReal.ofReal_ne_top

private lemma integrableOn_norm_deriv_sq_ball (f : Complex.DiskBlochSpace)
    {r : ℝ} (hr1 : r < 1) :
    IntegrableOn (fun z : ℂ ↦ ‖deriv f z‖ ^ 2) (ball (0 : ℂ) r) Complex.diskAreaMeasure :=
  integrableOn_ball_diskAreaMeasure_of_continuousOn hr1
    ((f.analyticOnNhd.deriv.continuousOn.norm.pow 2).mono (closedBall_subset_ball hr1))

private lemma integrableOn_seminorm_sq_mul_one_sub_sq_neg_two_ball (f : Complex.DiskBlochSpace)
    {r : ℝ} (hr1 : r < 1) :
    IntegrableOn (fun z : ℂ ↦ f.seminorm ^ 2 * (1 - ‖z‖ ^ 2) ^ (-2 : ℝ))
      (ball (0 : ℂ) r) Complex.diskAreaMeasure :=
  integrableOn_ball_diskAreaMeasure_of_continuousOn hr1
    (continuousOn_const.mul ((continuous_const.sub (continuous_norm.pow 2)).continuousOn.rpow_const
      fun z hz ↦ Or.inl (show (1 - ‖z‖ ^ 2 : ℝ) ≠ 0 by
        nlinarith [norm_nonneg z, mem_closedBall_zero_iff.mp hz, hr1])))

private lemma norm_deriv_sq_le_seminorm_sq_mul (f : Complex.DiskBlochSpace)
    {r : ℝ} (hr1 : r < 1) {z : ℂ} (hz : z ∈ ball (0 : ℂ) r) :
    ‖deriv f z‖ ^ 2 ≤ f.seminorm ^ 2 * (1 - ‖z‖ ^ 2) ^ (-2 : ℝ) := by
  have hz1 : z ∈ ball (0 : ℂ) 1 := ball_subset_ball hr1.le hz
  have h1z : 0 < 1 - ‖z‖ ^ 2 := by nlinarith [norm_nonneg z, mem_ball_zero_iff.mp hz1]
  have hsq : (1 - ‖z‖ ^ 2) ^ 2 * ‖deriv f z‖ ^ 2 ≤ f.seminorm ^ 2 := by
    nlinarith [mul_nonneg h1z.le (norm_nonneg (deriv f z)),
      f.one_sub_sq_mul_norm_deriv_le_seminorm hz1]
  rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg h1z.le, Real.rpow_natCast,
    ← div_eq_mul_inv, le_div_iff₀' (pow_pos h1z 2)]
  exact hsq

private lemma integral_ball_one_sub_norm_sq_neg_two {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    ∫ z in ball (0 : ℂ) r, (1 - ‖z‖ ^ 2) ^ (-2 : ℝ) ∂Complex.diskAreaMeasure =
      r ^ 2 / (1 - r ^ 2) := by
  have hcont : ContinuousOn (fun z : ℂ ↦ (1 - ‖z‖ ^ 2) ^ (-2 : ℝ)) (closedBall (0 : ℂ) r) :=
    (continuous_const.sub (continuous_norm.pow 2)).continuousOn.rpow_const fun z hz ↦
      Or.inl (show (1 - ‖z‖ ^ 2 : ℝ) ≠ 0 by
        nlinarith [norm_nonneg z, mem_closedBall_zero_iff.mp hz, hr1])
  have hint : IntegrableOn (fun z : ℂ ↦ (1 - ‖z‖ ^ 2) ^ (-2 : ℝ)) (ball (0 : ℂ) r) volume :=
    (hcont.integrableOn_compact (isCompact_closedBall 0 r)).mono_set ball_subset_closedBall
  rw [Complex.setIntegral_ball_diskAreaMeasure_eq_circleAverage hr1.le hint]
  simp_rw [smul_eq_mul]
  have hcongr :
      ∫ t in Ioo (0 : ℝ) r, 2 * t * Real.circleAverage (fun z ↦ (1 - ‖z‖ ^ 2) ^ (-2 : ℝ)) 0 t =
        ∫ t in Ioo (0 : ℝ) r, 2 * t * (1 - t ^ 2) ^ (-2 : ℝ) := by
    refine setIntegral_congr_fun measurableSet_Ioo fun t ht ↦ ?_
    have havg : Real.circleAverage (fun z ↦ (1 - ‖z‖ ^ 2) ^ (-2 : ℝ)) 0 t =
        (1 - t ^ 2) ^ (-2 : ℝ) := by
      have hcs : Real.circleAverage (fun z ↦ (1 - ‖z‖ ^ 2) ^ (-2 : ℝ)) 0 t =
          Real.circleAverage (fun _ : ℂ ↦ (1 - t ^ 2) ^ (-2 : ℝ)) 0 t :=
        Real.circleAverage_congr_sphere fun w hw ↦ by
          have hwn : ‖w‖ = t := by simpa [mem_sphere_zero_iff_norm, abs_of_pos ht.1] using hw
          rw [hwn]
      rw [hcs, Real.circleAverage_const]
    rw [havg]
  rw [hcongr, ← MeasureTheory.integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le hr0.le]
  have hderiv : ∀ t ∈ uIcc (0 : ℝ) r,
      HasDerivAt (fun x : ℝ ↦ (1 - x ^ 2)⁻¹) (2 * t * (1 - t ^ 2) ^ (-2 : ℝ)) t := fun t ht ↦ by
    rw [uIcc_of_le hr0.le] at ht
    have h1t : 0 < 1 - t ^ 2 := by nlinarith [ht.1, ht.2, hr1]
    have hd := ((hasDerivAt_pow 2 t).const_sub (1 : ℝ)).inv h1t.ne'
    refine hd.congr_deriv ?_
    rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg h1t.le, Real.rpow_natCast]
    ring
  have hcont_g : ContinuousOn (fun t : ℝ ↦ 2 * t * (1 - t ^ 2) ^ (-2 : ℝ)) (Icc (0 : ℝ) r) :=
    (continuous_const.mul continuous_id).continuousOn.mul
      ((continuous_const.sub (continuous_pow 2)).continuousOn.rpow_const fun t ht ↦
        Or.inl (show (1 - t ^ 2 : ℝ) ≠ 0 by nlinarith [ht.1, ht.2, hr1]))
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    (hcont_g.intervalIntegrable_of_Icc hr0.le)]
  have h1r : 0 < 1 - r ^ 2 := by nlinarith [hr0, hr1]
  field_simp [h1r.ne']
  ring

private lemma integral_ball_deriv_sq_le (f : Complex.DiskBlochSpace) {r : ℝ} (hr0 : 0 < r)
    (hr1 : r < 1) :
    ∫ z in ball (0 : ℂ) r, ‖deriv f z‖ ^ 2 ∂Complex.diskAreaMeasure ≤
      f.seminorm ^ 2 * (r ^ 2 / (1 - r ^ 2)) := by
  have hmono := setIntegral_mono_on (integrableOn_norm_deriv_sq_ball f hr1)
    (integrableOn_seminorm_sq_mul_one_sub_sq_neg_two_ball f hr1) measurableSet_ball
    fun z hz ↦ norm_deriv_sq_le_seminorm_sq_mul f hr1 hz
  rwa [integral_const_mul, integral_ball_one_sub_norm_sq_neg_two hr0 hr1] at hmono

private lemma hardyStein_two_eq {α : ℝ} (hα : 0 ≤ α) (f : Complex.DiskBlochSpace) :
    let I : ℝ → ℝ := fun r ↦ ∫ z in ball (0 : ℂ) r, ‖deriv f z‖ ^ 2 ∂Complex.diskAreaMeasure
    IntegrableOn (fun r : ℝ ↦ 2 * ((1 - r ^ 2) ^ (α + 1) / r) * I r) (Ioo (0 : ℝ) 1) volume ∧
      ‖blochToNormalizedBergman 2 α two_pos (by linarith) f‖ ^ 2 =
        ‖f 0‖ ^ 2 + ∫ r in Ioo (0 : ℝ) 1, 2 * ((1 - r ^ 2) ^ (α + 1) / r) * I r := by
  have hα' : -1 < α := by linarith
  have hα1 : 0 < α + 1 := by linarith
  let _ : Fact (-1 < α) := ⟨hα'⟩
  let I : ℝ → ℝ := fun r ↦ ∫ z in ball (0 : ℂ) r, ‖deriv f z‖ ^ 2 ∂Complex.diskAreaMeasure
  have hI_bound : ∀ r ∈ Ioo (0 : ℝ) 1, 0 ≤ I r ∧ I r ≤ f.seminorm ^ 2 * (r ^ 2 / (1 - r ^ 2)) :=
    fun r hr ↦ ⟨setIntegral_nonneg measurableSet_ball fun _ _ ↦ sq_nonneg _,
      integral_ball_deriv_sq_le f hr.1 hr.2⟩
  let g : ℂ → ℝ := by classical exact Set.piecewise (ball (0 : ℂ) 1) (fun z ↦ ‖deriv f z‖ ^ 2) 0
  have hg_meas : Measurable g := by
    classical
    exact (f.analyticOnNhd.deriv.continuousOn.norm.pow 2).measurable_piecewise
      continuousOn_const isOpen_ball.measurableSet
  have hg_eq : ∀ z ∈ ball (0 : ℂ) 1, g z = ‖deriv f z‖ ^ 2 := fun z hz ↦ by
    classical
    dsimp only [g]; rw [Set.piecewise_eq_of_mem _ _ _ hz]
  let K : ℝ → ℂ → ℝ≥0∞ := fun r z ↦ if ‖z‖ < r then ENNReal.ofReal (g z) else 0
  have hK_meas : Measurable (Function.uncurry K) :=
    Measurable.ite
      (measurableSet_lt (continuous_norm.comp continuous_snd).measurable measurable_fst)
      (hg_meas.comp measurable_snd).ennreal_ofReal measurable_const
  have : IsFiniteMeasure (volume.restrict (Ioo (0 : ℝ) 1)) :=
    ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioo]; exact ENNReal.ofReal_lt_top⟩
  have hK_int_meas : Measurable (fun r : ℝ ↦ ∫⁻ z, K r z ∂Complex.diskAreaMeasure) :=
    hK_meas.lintegral_prod_right
  have hI_lint : ∀ r ∈ Ioo (0 : ℝ) 1,
      ∫⁻ z, K r z ∂Complex.diskAreaMeasure = ENNReal.ofReal (I r) := fun r hr ↦ by
    have hcongr : (fun z ↦ K r z) =
        (ball (0 : ℂ) r).indicator (fun z ↦ ENNReal.ofReal (‖deriv f z‖ ^ 2)) := by
      funext z
      by_cases hz : z ∈ ball (0 : ℂ) r
      · have hz1 : z ∈ ball (0 : ℂ) 1 := ball_subset_ball hr.2.le hz
        simp only [K, mem_ball_zero_iff.mp hz, ↓reduceIte, indicator_of_mem hz, hg_eq z hz1]
      · have hnot : ¬‖z‖ < r := by simpa [mem_ball_zero_iff] using hz
        simp only [K, hnot, ↓reduceIte, indicator_of_notMem hz]
    rw [hcongr, lintegral_indicator measurableSet_ball,
      ← MeasureTheory.ofReal_integral_eq_lintegral_ofReal (integrableOn_norm_deriv_sq_ball f hr.2)
        (Eventually.of_forall fun _ ↦ sq_nonneg _)]
  have hint_maj : IntegrableOn (fun r : ℝ ↦ f.seminorm ^ 2 * (2 * r * (1 - r ^ 2) ^ α))
      (Ioo (0 : ℝ) 1) volume := by
    have hcont : ContinuousOn (fun r : ℝ ↦ f.seminorm ^ 2 * (2 * r * (1 - r ^ 2) ^ α))
        (Icc (0 : ℝ) 1) :=
      continuousOn_const.mul ((continuous_const.mul continuous_id).continuousOn.mul
        ((continuous_const.sub (continuous_pow 2)).continuousOn.rpow_const fun _ _ ↦ Or.inr hα))
    exact hcont.integrableOn_Icc.mono_set Ioo_subset_Icc_self
  have hI_outer_meas : AEStronglyMeasurable
      (fun r : ℝ ↦ 2 * ((1 - r ^ 2) ^ (α + 1) / r) * I r) (volume.restrict (Ioo (0 : ℝ) 1)) := by
    let I₀ : ℝ → ℝ := fun r ↦ (∫⁻ z, K r z ∂Complex.diskAreaMeasure).toReal
    have hm1 : Measurable (fun r : ℝ ↦ 2 * ((1 - r ^ 2) ^ (α + 1) / r) * I₀ r) :=
      (measurable_const.mul (((continuous_const.sub (continuous_pow 2)).measurable.pow_const
        (α + 1)).div measurable_id)).mul hK_int_meas.ennreal_toReal
    refine hm1.aestronglyMeasurable.congr ((ae_restrict_mem measurableSet_Ioo).mono fun r hr ↦ ?_)
    dsimp only [I₀]
    rw [hI_lint r hr, ENNReal.toReal_ofReal (hI_bound r hr).1]
  have hI_outer_int : IntegrableOn
      (fun r : ℝ ↦ 2 * ((1 - r ^ 2) ^ (α + 1) / r) * I r) (Ioo (0 : ℝ) 1) volume := by
    refine hint_maj.mono' hI_outer_meas ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
    have h1r_pos : 0 < 1 - r ^ 2 := by nlinarith [hr.1, hr.2]
    have hcoef_nn : 0 ≤ 2 * ((1 - r ^ 2) ^ (α + 1) / r) :=
      mul_nonneg zero_le_two (div_nonneg (Real.rpow_nonneg h1r_pos.le _) hr.1.le)
    rw [Real.norm_of_nonneg (mul_nonneg hcoef_nn (hI_bound r hr).1)]
    calc 2 * ((1 - r ^ 2) ^ (α + 1) / r) * I r
        ≤ 2 * ((1 - r ^ 2) ^ (α + 1) / r) * (f.seminorm ^ 2 * (r ^ 2 / (1 - r ^ 2))) :=
          mul_le_mul_of_nonneg_left (hI_bound r hr).2 hcoef_nn
      _ = f.seminorm ^ 2 * (2 * r * (1 - r ^ 2) ^ α) := by
          rw [Real.rpow_add_one h1r_pos.ne']
          field_simp [hr.1.ne', h1r_pos.ne']
  have hhs := Complex.lintegral_weightedDiskAreaMeasure_eq_hardySteinKernel f.differentiableOn
    (by norm_num : (1 : ℝ) ≤ 2) hα'
  have hhs_scaled := congrArg (ENNReal.ofReal (α + 1) * ·) hhs
  have hlhs_eq :
      ENNReal.ofReal (α + 1) * ∫⁻ z, ‖f z‖ₑ ^ (2 : ℝ) ∂Complex.weightedDiskAreaMeasure α =
        ENNReal.ofReal (‖blochToNormalizedBergman 2 α two_pos hα' f‖ ^ 2) := by
    have hsm : ENNReal.ofReal (α + 1) * ∫⁻ z, ‖f z‖ₑ ^ (2 : ℝ) ∂Complex.weightedDiskAreaMeasure α =
        ∫⁻ z, ‖f z‖ₑ ^ (2 : ℝ) ∂Complex.normalizedWeightedDiskAreaMeasure α := by
      rw [normalizedWeightedDiskAreaMeasure_eq_smul hα', lintegral_smul_measure, smul_eq_mul]
    have hint_eq :
        ∫ z, ‖blochToNormalizedBergman 2 α two_pos hα' f z‖ ^ (2 : ℝ)
            ∂Complex.normalizedWeightedDiskAreaMeasure α =
          ∫ z, ‖f z‖ ^ (2 : ℝ) ∂Complex.normalizedWeightedDiskAreaMeasure α :=
      integral_congr_ae ((ae_mem_ball_normalizedWeightedDiskAreaMeasure α).mono fun z hz ↦ by
        dsimp only
        rw [blochToNormalizedBergman_apply_of_mem 2 α two_pos hα' f hz])
    rw [hsm, ← Real.rpow_two (‖blochToNormalizedBergman 2 α two_pos hα' f‖),
      norm_normalizedBergman_rpow_eq_integral two_pos
        (blochToNormalizedBergman 2 α two_pos hα' f),
      hint_eq,
      MeasureTheory.ofReal_integral_eq_lintegral_ofReal
        (integrable_norm_rpow_of_bloch two_pos hα' f)
        (Eventually.of_forall fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _)]
    refine lintegral_congr_ae (Eventually.of_forall fun z ↦ ?_)
    dsimp only
    rw [← ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) two_pos.le,
      ← Real.eNorm_of_nonneg (norm_nonneg (f z)), eNorm_norm]
  have h0_eq : ENNReal.ofReal (α + 1) * (ENNReal.ofReal (1 / (α + 1)) * ‖f 0‖ₑ ^ (2 : ℝ)) =
      ENNReal.ofReal (‖f 0‖ ^ 2) := by
    rw [← mul_assoc, ← ENNReal.ofReal_mul hα1.le, mul_one_div_cancel hα1.ne', ENNReal.ofReal_one,
      one_mul, ← eNorm_norm (f 0), Real.eNorm_of_nonneg (norm_nonneg _),
      ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) two_pos.le, Real.rpow_two]
  have hker_ae : ∀ᵐ z ∂Complex.diskAreaMeasure, z ∈ ball (0 : ℂ) 1 ∧ z ≠ 0 := by
    have hsing : Complex.diskAreaMeasure ({0} : Set ℂ) = 0 := by
      rw [Complex.diskAreaMeasure_def, smul_apply, smul_eq_mul,
        Measure.restrict_apply (measurableSet_singleton 0),
        measure_mono_null inter_subset_left (measure_singleton 0), mul_zero]
    exact Complex.ae_mem_ball_diskAreaMeasure.and (ae_iff.mpr (by simpa using hsing))
  let Φ : ℂ × ℝ → ℝ≥0∞ :=
    fun p ↦ ENNReal.ofReal ((1 - p.2 ^ 2) ^ (α + 1) / p.2) * K p.2 p.1
  have hΦ_meas : Measurable Φ :=
    (((continuous_const.sub (continuous_pow 2)).measurable.pow_const (α + 1)).div
      measurable_id |>.comp measurable_snd).ennreal_ofReal.mul
      (hK_meas.comp (measurable_snd.prodMk measurable_fst))
  have hrhs_z_eq :
      ENNReal.ofReal (α + 1) * (ENNReal.ofReal (2 ^ 2 / 2) *
        ∫⁻ z, ENNReal.ofReal (‖f z‖ ^ ((2 : ℝ) - 2) * ‖deriv f z‖ ^ 2 *
          Complex.hardySteinKernel α ‖z‖) ∂Complex.diskAreaMeasure) =
      ENNReal.ofReal (2 : ℝ) *
        ∫⁻ z, (∫⁻ r in Ioo (0 : ℝ) 1, Φ (z, r)) ∂Complex.diskAreaMeasure := by
    rw [← mul_assoc, ← ENNReal.ofReal_mul hα1.le,
      show (α + 1) * ((2 : ℝ) ^ 2 / 2) = 2 * (α + 1) by ring,
      ENNReal.ofReal_mul zero_le_two, mul_assoc]
    congr 1
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_congr_ae (hker_ae.mono fun z ⟨hz1, hz0⟩ ↦ ?_)
    have hzn_pos : 0 < ‖z‖ := norm_pos_iff.mpr hz0
    have hzn_lt : ‖z‖ < 1 := mem_ball_zero_iff.mp hz1
    have hsub2 : (2 : ℝ) - 2 = 0 := by ring
    dsimp only
    rw [hsub2, Real.rpow_zero, one_mul, ← ENNReal.ofReal_mul hα1.le,
      show (α + 1) * (‖deriv f z‖ ^ 2 * Complex.hardySteinKernel α ‖z‖) =
        ‖deriv f z‖ ^ 2 * ((α + 1) * Complex.hardySteinKernel α ‖z‖) by ring,
      ENNReal.ofReal_mul (sq_nonneg _), Complex.hardySteinKernel_eq_div_integral hα' hzn_pos hzn_lt,
      ← mul_assoc, mul_inv_cancel₀ hα1.ne', one_mul]
    have hcont_w : ContinuousOn (fun r : ℝ ↦ (1 - r ^ 2) ^ (α + 1) / r) (Icc ‖z‖ 1) :=
      ((continuous_const.sub (continuous_pow 2)).continuousOn.rpow_const
        fun _ _ ↦ Or.inr hα1.le).div continuousOn_id fun r hr ↦ (hzn_pos.trans_le hr.1).ne'
    have hint_w : IntegrableOn (fun r : ℝ ↦ (1 - r ^ 2) ^ (α + 1) / r) (Ioo ‖z‖ 1) volume :=
      hcont_w.integrableOn_Icc.mono_set Ioo_subset_Icc_self
    have hw_nn : ∀ r ∈ Ioo ‖z‖ 1, 0 ≤ (1 - r ^ 2) ^ (α + 1) / r := fun r hr ↦
      div_nonneg (Real.rpow_nonneg (by nlinarith [hzn_pos, hr.1, hr.2]) _) (hzn_pos.trans hr.1).le
    rw [MeasureTheory.ofReal_integral_eq_lintegral_ofReal hint_w
      ((ae_restrict_mem measurableSet_Ioo).mono hw_nn)]
    have hcongr_r :
        ∫⁻ r in Ioo ‖z‖ 1, ENNReal.ofReal ((1 - r ^ 2) ^ (α + 1) / r) =
          ∫⁻ r in Ioo (0 : ℝ) 1,
            if ‖z‖ < r then ENNReal.ofReal ((1 - r ^ 2) ^ (α + 1) / r) else 0 := by
      rw [← lintegral_indicator measurableSet_Ioo, ← lintegral_indicator measurableSet_Ioo]
      refine lintegral_congr_ae (Eventually.of_forall fun r ↦ ?_)
      by_cases hr1 : r < 1
      · by_cases hzr : ‖z‖ < r
        · simp [indicator_of_mem, hzr, hr1, hzn_pos.trans hzr]
        · simp [Set.indicator_apply, hzr]
      · simp [indicator_of_notMem, hr1]
    rw [hcongr_r, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine setLIntegral_congr_fun measurableSet_Ioo fun r _ ↦ ?_
    by_cases hzr : ‖z‖ < r
    · simp [Φ, K, hzr, hg_eq z hz1, mul_comm]
    · simp [Φ, K, hzr]
  have hswap : ∫⁻ z, (∫⁻ r in Ioo (0 : ℝ) 1, Φ (z, r)) ∂Complex.diskAreaMeasure =
      ∫⁻ r in Ioo (0 : ℝ) 1, (∫⁻ z, Φ (z, r) ∂Complex.diskAreaMeasure) :=
    MeasureTheory.lintegral_lintegral_swap hΦ_meas.aemeasurable
  have hrhs_swap_eq :
      ENNReal.ofReal (2 : ℝ) * ∫⁻ r in Ioo (0 : ℝ) 1, (∫⁻ z, Φ (z, r) ∂Complex.diskAreaMeasure) =
        ENNReal.ofReal (∫ r in Ioo (0 : ℝ) 1, 2 * ((1 - r ^ 2) ^ (α + 1) / r) * I r) := by
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    have hcongr_outer :
        ∫⁻ r in Ioo (0 : ℝ) 1,
            ENNReal.ofReal (2 : ℝ) * ∫⁻ z, Φ (z, r) ∂Complex.diskAreaMeasure =
          ∫⁻ r in Ioo (0 : ℝ) 1, ENNReal.ofReal (2 * ((1 - r ^ 2) ^ (α + 1) / r) * I r) := by
      refine setLIntegral_congr_fun measurableSet_Ioo fun r hr ↦ ?_
      have h1r_pos : 0 < 1 - r ^ 2 := by nlinarith [hr.1, hr.2]
      have hw_nn : 0 ≤ (1 - r ^ 2) ^ (α + 1) / r :=
        div_nonneg (Real.rpow_nonneg h1r_pos.le _) hr.1.le
      dsimp only [Φ]
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, hI_lint r hr,
        ← ENNReal.ofReal_mul hw_nn, ← ENNReal.ofReal_mul zero_le_two]
      congr 1; ring
    rw [hcongr_outer, MeasureTheory.ofReal_integral_eq_lintegral_ofReal hI_outer_int
      ((ae_restrict_mem measurableSet_Ioo).mono fun r hr ↦
        mul_nonneg (mul_nonneg zero_le_two (div_nonneg (Real.rpow_nonneg
          (by nlinarith [hr.1, hr.2]) _) hr.1.le)) (hI_bound r hr).1)]
  have heq_ofReal : ENNReal.ofReal (‖blochToNormalizedBergman 2 α two_pos hα' f‖ ^ 2) =
      ENNReal.ofReal (‖f 0‖ ^ 2 +
        ∫ r in Ioo (0 : ℝ) 1, 2 * ((1 - r ^ 2) ^ (α + 1) / r) * I r) := by
    rw [← hlhs_eq, hhs_scaled, mul_add, h0_eq, hrhs_z_eq, hswap, hrhs_swap_eq,
      ← ENNReal.ofReal_add (sq_nonneg _) (setIntegral_nonneg measurableSet_Ioo fun r hr ↦
        mul_nonneg (mul_nonneg zero_le_two (div_nonneg (Real.rpow_nonneg
          (by nlinarith [hr.1, hr.2]) _) hr.1.le)) (hI_bound r hr).1)]
  have htoReal := congrArg ENNReal.toReal heq_ofReal
  have hnn_rhs : 0 ≤ ‖f 0‖ ^ 2 + ∫ r in Ioo (0 : ℝ) 1, 2 * ((1 - r ^ 2) ^ (α + 1) / r) * I r :=
    add_nonneg (sq_nonneg _) (setIntegral_nonneg measurableSet_Ioo fun r hr ↦
      mul_nonneg (mul_nonneg zero_le_two (div_nonneg (Real.rpow_nonneg
        (by nlinarith [hr.1, hr.2]) _) hr.1.le)) (hI_bound r hr).1)
  rw [ENNReal.toReal_ofReal (sq_nonneg _), ENNReal.toReal_ofReal hnn_rhs] at htoReal
  exact ⟨hI_outer_int, htoReal⟩

/-- Quadratic Hardy--Stein estimate for the Bloch-to-$A_\alpha^2$ inclusion: for `0 ≤ α` and every
`f : Complex.DiskBlochSpace`,
`‖blochToNormalizedBergman 2 α two_pos _ f‖ ^ 2 ≤ ‖f 0‖ ^ 2 + f.seminorm ^ 2 / (α + 1)`. -/
theorem bergmanNorm_two_sq_le {α : ℝ} (hα : 0 ≤ α) (f : Complex.DiskBlochSpace) :
    ‖blochToNormalizedBergman 2 α two_pos (by linarith) f‖ ^ 2 ≤
      ‖f 0‖ ^ 2 + f.seminorm ^ 2 / (α + 1) := by
  have hα' : -1 < α := by linarith
  obtain ⟨hI_int, hhs⟩ := hardyStein_two_eq hα f
  have hmaj_int : IntegrableOn (fun r : ℝ ↦ f.seminorm ^ 2 * (2 * r * (1 - r ^ 2) ^ α))
      (Ioo (0 : ℝ) 1) volume :=
    (ContinuousOn.integrableOn_Icc (continuousOn_const.mul ((continuous_const.mul
      continuous_id).continuousOn.mul ((continuous_const.sub (continuous_pow 2)).continuousOn
        |>.rpow_const fun _ _ ↦ Or.inr hα)))).mono_set Ioo_subset_Icc_self
  have hle_int :
      ∫ r in Ioo (0 : ℝ) 1, 2 * ((1 - r ^ 2) ^ (α + 1) / r) *
          (∫ z in ball (0 : ℂ) r, ‖deriv f z‖ ^ 2 ∂Complex.diskAreaMeasure) ≤
        ∫ r in Ioo (0 : ℝ) 1, f.seminorm ^ 2 * (2 * r * (1 - r ^ 2) ^ α) := by
    refine setIntegral_mono_on hI_int hmaj_int measurableSet_Ioo fun r hr ↦ ?_
    have h1r_pos : 0 < 1 - r ^ 2 := by nlinarith [hr.1, hr.2]
    have hcoef_nn : 0 ≤ 2 * ((1 - r ^ 2) ^ (α + 1) / r) :=
      mul_nonneg zero_le_two (div_nonneg (Real.rpow_nonneg h1r_pos.le _) hr.1.le)
    calc 2 * ((1 - r ^ 2) ^ (α + 1) / r) *
            ∫ z in ball (0 : ℂ) r, ‖deriv f z‖ ^ 2 ∂Complex.diskAreaMeasure
        ≤ 2 * ((1 - r ^ 2) ^ (α + 1) / r) * (f.seminorm ^ 2 * (r ^ 2 / (1 - r ^ 2))) :=
          mul_le_mul_of_nonneg_left (integral_ball_deriv_sq_le f hr.1 hr.2) hcoef_nn
      _ = f.seminorm ^ 2 * (2 * r * (1 - r ^ 2) ^ α) := by
          rw [Real.rpow_add_one h1r_pos.ne']
          field_simp [hr.1.ne', h1r_pos.ne']
  rw [integral_const_mul, radial_weight_unit_integral hα', ← div_eq_mul_inv] at hle_int
  linarith

/-- Contractivity of the Bloch-to-$A_\alpha^2$ inclusion: for `0 ≤ α` and every
`f : Complex.DiskBlochSpace`, `‖blochToNormalizedBergman 2 α two_pos _ f‖ ≤ ‖f‖`. -/
theorem bergmanNorm_two_le_norm {α : ℝ} (hα : 0 ≤ α) (f : Complex.DiskBlochSpace) :
    ‖blochToNormalizedBergman 2 α two_pos (by linarith) f‖ ≤ ‖f‖ := by
  have hsq : ‖blochToNormalizedBergman 2 α two_pos (by linarith) f‖ ^ 2 ≤ ‖f‖ ^ 2 := by
    have h1 := bergmanNorm_two_sq_le hα f
    have hdiv : f.seminorm ^ 2 / (α + 1) ≤ f.seminorm ^ 2 :=
      div_le_self (sq_nonneg _) (by linarith)
    have h2 : ‖f 0‖ ^ 2 + f.seminorm ^ 2 ≤ ‖f‖ ^ 2 := by
      rw [f.norm_eq_norm_zero_add_seminorm]
      nlinarith [norm_nonneg (f 0), f.seminorm_nonneg]
    linarith
  nlinarith [(blochToNormalizedBergman 2 α two_pos (by linarith) f).norm_nonneg,
    norm_nonneg f, hsq]

private lemma eqOn_one_sub_sq_mul_norm_deriv_of_ball_eq {f : Complex.DiskBlochSpace}
    {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1)
    (hIr : ∫ z in ball (0 : ℂ) r, ‖deriv f z‖ ^ 2 ∂Complex.diskAreaMeasure =
      f.seminorm ^ 2 * (r ^ 2 / (1 - r ^ 2))) :
    ∀ z ∈ ball (0 : ℂ) r, (1 - ‖z‖ ^ 2) * ‖deriv f z‖ = f.seminorm := by
  have hint_d := integrableOn_norm_deriv_sq_ball f hr1
  have hint_rhs := integrableOn_seminorm_sq_mul_one_sub_sq_neg_two_ball f hr1
  have hcont_d : ContinuousOn (fun z : ℂ ↦ ‖deriv f z‖ ^ 2) (ball (0 : ℂ) r) :=
    (f.analyticOnNhd.deriv.continuousOn.norm.pow 2).mono (ball_subset_ball hr1.le)
  have hcont_rhs : ContinuousOn (fun z : ℂ ↦ f.seminorm ^ 2 * (1 - ‖z‖ ^ 2) ^ (-2 : ℝ))
      (ball (0 : ℂ) r) :=
    continuousOn_const.mul ((continuous_const.sub (continuous_norm.pow 2)).continuousOn.rpow_const
      fun z hz ↦ Or.inl (show (1 - ‖z‖ ^ 2 : ℝ) ≠ 0 by
        nlinarith [norm_nonneg z, mem_ball_zero_iff.mp hz, hr1]))
  have hball_zero :
      ∫ z in ball (0 : ℂ) r, (f.seminorm ^ 2 * (1 - ‖z‖ ^ 2) ^ (-2 : ℝ) - ‖deriv f z‖ ^ 2)
        ∂Complex.diskAreaMeasure = 0 := by
    rw [integral_sub hint_rhs hint_d, integral_const_mul,
      integral_ball_one_sub_norm_sq_neg_two hr0 hr1, hIr, sub_self]
  have hae_ball : (fun z : ℂ ↦ f.seminorm ^ 2 * (1 - ‖z‖ ^ 2) ^ (-2 : ℝ) - ‖deriv f z‖ ^ 2)
      =ᵐ[Complex.diskAreaMeasure.restrict (ball (0 : ℂ) r)] 0 :=
    (setIntegral_eq_zero_iff_of_nonneg_ae
      ((ae_restrict_mem measurableSet_ball).mono fun z hz ↦ by
        change 0 ≤ f.seminorm ^ 2 * (1 - ‖z‖ ^ 2) ^ (-2 : ℝ) - ‖deriv f z‖ ^ 2
        exact sub_nonneg.mpr (norm_deriv_sq_le_seminorm_sq_mul f hr1 hz))
      (hint_rhs.sub hint_d)).mp hball_zero
  have hae_vol : (fun z : ℂ ↦ f.seminorm ^ 2 * (1 - ‖z‖ ^ 2) ^ (-2 : ℝ) - ‖deriv f z‖ ^ 2)
      =ᵐ[volume.restrict (ball (0 : ℂ) r)] 0 := by
    rw [Filter.EventuallyEq, ae_iff, Complex.diskAreaMeasure_def] at hae_ball
    rw [Measure.restrict_smul, smul_apply, smul_eq_mul,
      Measure.restrict_restrict measurableSet_ball,
      inter_eq_self_of_subset_left (ball_subset_ball hr1.le), mul_eq_zero,
      or_iff_right (ENNReal.ofReal_pos.mpr (inv_pos.mpr Real.pi_pos)).ne'] at hae_ball
    exact ae_iff.mpr hae_ball
  intro z hz
  have h0 := Measure.eqOn_open_of_ae_eq hae_vol isOpen_ball
    (hcont_rhs.sub hcont_d) continuousOn_const hz
  dsimp only [Pi.zero_apply] at h0
  have hz1 : z ∈ ball (0 : ℂ) 1 := ball_subset_ball hr1.le hz
  have h1z : 0 < 1 - ‖z‖ ^ 2 := by nlinarith [norm_nonneg z, mem_ball_zero_iff.mp hz1]
  have hsq : ((1 - ‖z‖ ^ 2) * ‖deriv f z‖) ^ 2 = f.seminorm ^ 2 := by
    have hinv : f.seminorm ^ 2 * (1 - ‖z‖ ^ 2) ^ (-2 : ℝ) = ‖deriv f z‖ ^ 2 := by linarith
    rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg h1z.le,
      Real.rpow_natCast, ← div_eq_mul_inv, div_eq_iff (pow_pos h1z 2).ne'] at hinv
    nlinarith
  have hnn1 : 0 ≤ (1 - ‖z‖ ^ 2) * ‖deriv f z‖ := mul_nonneg h1z.le (norm_nonneg _)
  nlinarith [f.seminorm_nonneg, hnn1, hsq]

/-- Equality characterization for the Bloch-to-$A_\alpha^2$ inclusion: for `0 ≤ α`,
`‖blochToNormalizedBergman 2 α two_pos _ f‖ = ‖f‖` holds if and only if `f` is constant on
`Metric.ball (0 : ℂ) 1`. -/
theorem bergmanNorm_two_eq_norm_iff {α : ℝ} (hα : 0 ≤ α) (f : Complex.DiskBlochSpace) :
    ‖blochToNormalizedBergman 2 α two_pos (by linarith) f‖ = ‖f‖ ↔
      ∃ c : ℂ, ∀ z ∈ ball (0 : ℂ) 1, f z = c := by
  have hα' : -1 < α := by linarith
  refine ⟨fun heq ↦ ?_, fun ⟨c, hc⟩ ↦ ?_⟩
  · have hsem0 : f.seminorm = 0 := by
      by_contra hne
      have hsem_pos : 0 < f.seminorm := lt_of_le_of_ne f.seminorm_nonneg (Ne.symm hne)
      have hsq : ‖blochToNormalizedBergman 2 α two_pos hα' f‖ ^ 2 = ‖f‖ ^ 2 := by rw [heq]
      have hbound := bergmanNorm_two_sq_le hα f
      rw [hsq, f.norm_eq_norm_zero_add_seminorm] at hbound
      by_cases hf0 : ‖f 0‖ = 0
      · rw [hf0, zero_add, zero_pow two_ne_zero, zero_add] at hbound
        rcases hα.eq_or_lt with rfl | hα_pos
        · obtain ⟨hI_int, hhs⟩ := hardyStein_two_eq le_rfl f
          let I : ℝ → ℝ :=
            fun r ↦ ∫ z in ball (0 : ℂ) r, ‖deriv f z‖ ^ 2 ∂Complex.diskAreaMeasure
          let J : ℝ → ℝ := fun r ↦ f.seminorm ^ 2 * (r ^ 2 / (1 - r ^ 2))
          have hJ_int : IntegrableOn (fun r : ℝ ↦ 2 * ((1 - r ^ 2) ^ (0 + 1 : ℝ) / r) * J r)
              (Ioo (0 : ℝ) 1) volume := by
            have hmaj : IntegrableOn (fun r : ℝ ↦ f.seminorm ^ 2 * (2 * r))
                (Ioo (0 : ℝ) 1) volume :=
              (ContinuousOn.integrableOn_Icc (continuousOn_const.mul
                (continuous_const.mul continuous_id).continuousOn)).mono_set Ioo_subset_Icc_self
            refine hmaj.congr_fun (fun r hr ↦ ?_) measurableSet_Ioo
            have h1r_pos : 0 < 1 - r ^ 2 := by nlinarith [hr.1, hr.2]
            dsimp only [J]; rw [zero_add, Real.rpow_one]; field_simp [hr.1.ne', h1r_pos.ne']
          have hJ_val : ∫ r in Ioo (0 : ℝ) 1, 2 * ((1 - r ^ 2) ^ (0 + 1 : ℝ) / r) * J r =
              f.seminorm ^ 2 := by
            have hcongr :
                ∫ r in Ioo (0 : ℝ) 1, 2 * ((1 - r ^ 2) ^ (0 + 1 : ℝ) / r) * J r =
                  ∫ r in Ioo (0 : ℝ) 1, f.seminorm ^ 2 * (2 * r * (1 - r ^ 2) ^ (0 : ℝ)) := by
              refine setIntegral_congr_fun measurableSet_Ioo fun r hr ↦ ?_
              have h1r_pos : 0 < 1 - r ^ 2 := by nlinarith [hr.1, hr.2]
              dsimp only [J]
              rw [zero_add, Real.rpow_one, Real.rpow_zero]
              field_simp [hr.1.ne', h1r_pos.ne']
            rw [hcongr, integral_const_mul, radial_weight_unit_integral (by norm_num)]
            simp
          have hI_val : ∫ r in Ioo (0 : ℝ) 1, 2 * ((1 - r ^ 2) ^ (0 + 1 : ℝ) / r) * I r =
              f.seminorm ^ 2 := by
            rw [heq, f.norm_eq_norm_zero_add_seminorm, hf0, zero_add] at hhs
            rw [zero_pow two_ne_zero, zero_add] at hhs
            linarith
          have hdiff_int : IntegrableOn
              (fun r : ℝ ↦ 2 * ((1 - r ^ 2) ^ (0 + 1 : ℝ) / r) * (J r - I r))
              (Ioo (0 : ℝ) 1) volume :=
            (hJ_int.sub hI_int).congr_fun (fun r _ ↦ by dsimp only [Pi.sub_apply]; ring)
              measurableSet_Ioo
          have hdiff_zero :
              ∫ r in Ioo (0 : ℝ) 1, 2 * ((1 - r ^ 2) ^ (0 + 1 : ℝ) / r) * (J r - I r) = 0 := by
            have heq_sub :
                (fun r : ℝ ↦ 2 * ((1 - r ^ 2) ^ (0 + 1 : ℝ) / r) * (J r - I r)) =
                  fun r ↦ 2 * ((1 - r ^ 2) ^ (0 + 1 : ℝ) / r) * J r -
                    2 * ((1 - r ^ 2) ^ (0 + 1 : ℝ) / r) * I r := by
              funext r; ring
            rw [heq_sub, integral_sub hJ_int hI_int, hJ_val, hI_val, sub_self]
          have hae_diff : (fun r : ℝ ↦ 2 * ((1 - r ^ 2) ^ (0 + 1 : ℝ) / r) * (J r - I r)) =ᵐ[
              volume.restrict (Ioo (0 : ℝ) 1)] 0 :=
            (setIntegral_eq_zero_iff_of_nonneg_ae
              ((ae_restrict_mem measurableSet_Ioo).mono fun r hr ↦
                mul_nonneg (mul_nonneg zero_le_two (div_nonneg (Real.rpow_nonneg
                  (by nlinarith [hr.1, hr.2]) _) hr.1.le))
                  (sub_nonneg.mpr (integral_ball_deriv_sq_le f hr.1 hr.2)))
              hdiff_int).mp hdiff_zero
          have hae_sub := ae_restrict_of_ae_restrict_of_subset
            (Ioo_subset_Ioo_left (by norm_num : (0 : ℝ) ≤ 1 / 2)) hae_diff
          have hne_bot : (ae (volume.restrict (Ioo (1 / 2 : ℝ) 1))).NeBot := by
            rw [ae_neBot]; intro hbot
            have := DFunLike.congr_fun hbot univ
            rw [Measure.restrict_apply_univ, Real.volume_Ioo] at this
            norm_num at this
          obtain ⟨r, hr_zero, hr_mem⟩ := (hae_sub.and (ae_restrict_mem measurableSet_Ioo)).exists
          have hr0 : 0 < r := (by norm_num : (0 : ℝ) < 1 / 2).trans hr_mem.1
          have h1r : 0 < 1 - r ^ 2 := by nlinarith [hr0, hr_mem.2]
          have hcoef_pos : 0 < 2 * ((1 - r ^ 2) ^ (0 + 1 : ℝ) / r) := by positivity
          have h0_eq : 2 * ((1 - r ^ 2) ^ (0 + 1 : ℝ) / r) * (J r - I r) = 0 := hr_zero
          have hIr_eq : I r = J r := by
            have hsub0 : J r - I r = 0 := mul_left_cancel₀ hcoef_pos.ne' (by simpa using h0_eq)
            linarith
          exact hne (seminorm_eq_zero_of_one_sub_sq_mul_norm_deriv_eqOn hr_mem.1 hr_mem.2.le
            (eqOn_one_sub_sq_mul_norm_deriv_of_ball_eq hr0 hr_mem.2 hIr_eq))
        · have hdiv : f.seminorm ^ 2 / (α + 1) < f.seminorm ^ 2 :=
            div_lt_self (sq_pos_of_pos hsem_pos) (by linarith)
          linarith
      · have hf0_pos : 0 < ‖f 0‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hf0)
        have hdiv : f.seminorm ^ 2 / (α + 1) ≤ f.seminorm ^ 2 :=
          div_le_self (sq_nonneg _) (by linarith)
        nlinarith [mul_pos hf0_pos hsem_pos]
    exact eq_const_on_ball_of_seminorm_eq_zero hsem0
  · have hsem0 : f.seminorm = 0 := seminorm_eq_zero_of_const_on_ball hc
    have hf0 : f 0 = c := hc 0 (mem_ball_self zero_lt_one)
    have hnorm : ‖f‖ = ‖c‖ := by rw [f.norm_eq_norm_zero_add_seminorm, hsem0, hf0, add_zero]
    have hberg : ‖blochToNormalizedBergman 2 α two_pos hα' f‖ = ‖c‖ := by
      have hconst : blochToNormalizedBergman 2 α two_pos hα' f =
          normalizedBergmanConst (p := 2) hα' c :=
        Complex.NormalizedWeightedBergmanSpace.ext fun z hz ↦ by
          rw [blochToNormalizedBergman_apply_of_mem 2 α two_pos hα' f hz,
            normalizedBergmanConst_apply_of_mem hα' c hz, hc z hz]
      rw [hconst, norm_normalizedBergmanConst two_pos hα' c]
    rw [hnorm, hberg]

/-- Exact Bloch-to-$A_\alpha^2$ inclusion norm: for `0 ≤ α`, `blochBergmanNorm α 2 = 1`. -/
theorem blochBergmanNorm_two_eq_one {α : ℝ} (hα : 0 ≤ α) : blochBergmanNorm α 2 = 1 := by
  have hα' : -1 < α := by linarith
  refine le_antisymm ?_ (one_le_blochBergmanNorm two_pos hα')
  rw [blochBergmanNorm_le_iff two_pos hα']
  intro f hf
  exact (bergmanNorm_two_le_norm hα f).trans hf

end Contractive2

/-! ### 2. Extended Contractivity Threshold (Corollary 3.5) -/

section ExtendedContractivity

/-- Extended contractivity threshold for the Bloch-to-weighted-Bergman inclusion: for every
`0 ≤ α`, there exists `p₀ > 2 * max 1 (Real.eulerBeta (1 / 2) (α + 1))⁻¹` such that
`‖blochToNormalizedBergman p α hp.1 _ f‖ ≤ ‖f‖` for every `f : Complex.DiskBlochSpace` and every
`p ∈ Set.Ioc 0 p₀` (and hence `blochBergmanNorm α p = 1` on `Set.Ioc 0 p₀`). -/
theorem exists_contractivity_exponent_gt {α : ℝ} (hα : 0 ≤ α) :
    ∃ p₀ : ℝ, 2 * max 1 (Real.eulerBeta (1 / 2) (α + 1))⁻¹ < p₀ ∧
      (∀ p (hp : p ∈ Ioc (0 : ℝ) p₀), ∀ f : Complex.DiskBlochSpace,
        ‖blochToNormalizedBergman p α hp.1 (by linarith) f‖ ≤ ‖f‖) ∧
      ∀ p ∈ Ioc (0 : ℝ) p₀, blochBergmanNorm α p = 1 := by
  have hα' : -1 < α := by linarith
  have hα1 : 0 < α + 1 := by linarith
  have hB : 0 < Real.eulerBeta (1 / 2) (α + 1) := Real.eulerBeta_pos (by norm_num) hα1
  set q : ℝ := 2 * max 1 (Real.eulerBeta (1 / 2) (α + 1))⁻¹
  have hq_eq : q = max 2 (2 / Real.eulerBeta (1 / 2) (α + 1)) := by
    dsimp only [q]
    rw [mul_max_of_nonneg _ _ zero_le_two, mul_one, ← div_eq_mul_inv]
  have hq_pos : 0 < q := by rw [hq_eq]; positivity
  have hq_ge1 : 1 ≤ q := by rw [hq_eq]; exact le_max_of_le_left (by norm_num)
  obtain ⟨f, hf_norm, hf0, hf_eq⟩ := exists_extremal_blochBergmanNormZero hq_pos hα'
  have hC_pos : 0 < blochBergmanNormZero α q := blochBergmanNormZero_pos hq_pos hα'
  have hnot_const : ¬ ∃ c : ℂ, ∀ z ∈ ball (0 : ℂ) 1, f z = c := by
    rintro ⟨c, hc⟩
    have hc0 : c = 0 := by rw [← hc 0 (mem_ball_self zero_lt_one), hf0]
    have h0 : ‖blochToNormalizedBergman q α hq_pos hα' f‖ = 0 := by
      have hconst : blochToNormalizedBergman q α hq_pos hα' f =
          normalizedBergmanConst (p := q) hα' 0 :=
        Complex.NormalizedWeightedBergmanSpace.ext fun z hz ↦ by
          rw [blochToNormalizedBergman_apply_of_mem q α hq_pos hα' f hz,
            normalizedBergmanConst_apply_of_mem hα' 0 hz, hc z hz, hc0]
      rw [hconst, norm_normalizedBergmanConst hq_pos hα' 0, norm_zero]
    linarith [hC_pos, hf_eq]
  have hC_lt : blochBergmanNormZero α q < 1 := by
    have hf_lt : ‖blochToNormalizedBergman q α hq_pos hα' f‖ < ‖f‖ := by
      rcases le_total (2 : ℝ) (2 / Real.eulerBeta (1 / 2) (α + 1)) with hle | hge
      · have hqB : q = 2 / Real.eulerBeta (1 / 2) (α + 1) := by rw [hq_eq, max_eq_right hle]
        exact lt_of_le_of_ne
          (bergmanNorm_le_norm_of_le_two_div_eulerBeta hα hq_pos hqB.le f)
          (fun heq ↦ hnot_const ((bergmanNorm_eq_norm_iff_of_le_two_div_eulerBeta
            hα hq_pos hqB.le f).mp heq))
      · have hq2 : q = 2 := by rw [hq_eq, max_eq_left hge]
        have hq2_eq : ‖blochToNormalizedBergman q α hq_pos hα' f‖ =
            ‖blochToNormalizedBergman 2 α two_pos hα' f‖ :=
          le_antisymm
            (norm_le_norm_of_le_exponent hq_pos hq2.le hα' _ _ fun z hz ↦ by simp [hz])
            (norm_le_norm_of_le_exponent two_pos hq2.ge hα' _ _ fun z hz ↦ by simp [hz])
        rw [hq2_eq]
        exact lt_of_le_of_ne (bergmanNorm_two_le_norm hα f)
          (fun heq ↦ hnot_const ((bergmanNorm_two_eq_norm_iff hα f).mp heq))
    exact hf_eq ▸ hf_lt.trans_le hf_norm
  have hev : ∀ᶠ p in 𝓝[>] q, blochBergmanNormZero α p < 1 :=
    (tendsto_blochBergmanNormZero_nhdsGT hα' hq_pos).eventually (Iio_mem_nhds hC_lt)
  obtain ⟨δ, hδ, hδ_lt⟩ := Metric.mem_nhdsWithin_iff.mp hev
  let p₀ : ℝ := q + δ / 2
  have hqp₀ : q < p₀ := by dsimp only [p₀]; linarith
  have hp₀_ge1 : 1 ≤ p₀ := hq_ge1.trans hqp₀.le
  have hp₀_pos : 0 < p₀ := zero_lt_one.trans_le hp₀_ge1
  have hp₀_mem : p₀ ∈ ball q δ := by
    rw [mem_ball, Real.dist_eq, show p₀ - q = δ / 2 by dsimp only [p₀]; ring,
      abs_of_pos (half_pos hδ)]
    linarith
  have hp₀_C0 : blochBergmanNormZero α p₀ < 1 := hδ_lt ⟨hp₀_mem, hqp₀⟩
  have hp₀_C : blochBergmanNorm α p₀ = 1 := by
    rw [blochBergmanNorm_eq_max_one_blochBergmanNormZero hp₀_ge1 hα', max_eq_left hp₀_C0.le]
  refine ⟨p₀, hqp₀, fun p ⟨hp_pos, hp_le⟩ f ↦ ?_, fun p ⟨hp_pos, hp_le⟩ ↦ ?_⟩
  · calc ‖blochToNormalizedBergman p α hp_pos hα' f‖
        ≤ ‖blochToNormalizedBergman p₀ α hp₀_pos hα' f‖ :=
          norm_le_norm_of_le_exponent hp_pos hp_le hα'
            (blochToNormalizedBergman p α hp_pos hα' f)
            (blochToNormalizedBergman p₀ α hp₀_pos hα' f) (fun z hz ↦ by simp [hz])
      _ ≤ blochBergmanNorm α p₀ * ‖f‖ := bergmanNorm_le_blochBergmanNorm_mul hp₀_pos hα' f
      _ = ‖f‖ := by rw [hp₀_C, one_mul]
  · exact le_antisymm
      ((blochBergmanNorm_mono hp_pos hp_le hα').trans_eq hp₀_C)
      (one_le_blochBergmanNorm hp_pos hα')

end ExtendedContractivity

end Papers.arxiv_2107_11315

module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matthias Chung, Justin Krueger, Honghu Liu,
   "Least-Squares Finite Element Method for Ordinary Differential Equations", arXiv:2109.15133,
   https://arxiv.org/abs/2109.15133. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import Papers.arxiv_2109_15133.Formulation

import PaperLib.Probability.SPDE.StochasticWave.Gronwall
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.InnerProductSpace.Calculus
import TauCeti.MeasureTheory.Function.L2Space
import TauCeti.MeasureTheory.Function.Lp.Norm
import TauCeti.MeasureTheory.Integral.Bochner.CauchySchwarz

/-!
# Directional Variations, Coercivity, and Linear Projection for the ODE LSFEM

This module formalizes the first- and second-order directional variations of the least-squares
objective functional, the second-variation lower bound, Grönwall coercivity around strong
solutions, and the linear (`F = 0`) exact solution and orthogonal projection characterization for
the least-squares finite element method (`lsfem`) applied to first-order ODE systems on `[0, T]`.

## Main declarations

* First- and second-order directional derivatives and lower bound: `firstOrderVariation`,
  `hasDerivAt_lsfemObjective_line_at`, `hasDerivAt_lsfemObjective_line`,
  `firstOrderVariation_eq_zero_of_isLocalLsfemMinimizer`,
  `firstOrderVariation_eq_zero_of_isLsfemMinimizer`,
  `firstOrderVariation_eq_zero_of_isStrongSolution`, `secondOrderVariation`,
  `hasDerivAt_firstOrderVariation_line_at`, `hasDerivAt_firstOrderVariation_line`,
  `secondDeriv_lsfemObjective_line_at`, `secondDeriv_lsfemObjective_line`,
  `secondOrderVariation_ge_of_bounds`, `secondOrderVariation_ge`.
* Grönwall coercivity around a strong solution: `exists_pos_lsfemObjective_lt_imp_mem_ball`.
* Linear `F = 0` problem and orthogonal projection characterization: `linearExactSol`,
  `isStrongSolution_linearExactSol`, `isStrongSolution_zero_iff`,
  `lsfemObjective_zero_eq_half_norm_sub_sq`, `firstOrderVariation_zero_eq_inner`,
  `isLsfemMinimizer_zero_iff_eq_starProjection`, `existsUnique_isLsfemMinimizer_zero`.

## Source correspondence

`lsfem_arXiv.tex` (`arXiv:2109.15133v1`):
* Appendix A (`\label{Sect_conv_thm_proof}`, lines 922–930, 973–976, 1089–1106): first-order
  directional derivative and optimality conditions, second-order directional
  derivative, and second-derivative lower bound.
* Section 3 & Appendix B (`\label{Sect_Linear_case_estimation}`, lines 411–423, 1132–1142): linear
  `F = 0` exact solution, least-squares formulation, optimality condition,
  and orthogonal projection characterization.

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter MeasureTheory Metric Set TopologicalSpace intervalIntegral FiniteElement
  FiniteElement.IntervalEnergySpace
open scoped ENNReal InnerProductSpace NNReal Topology

namespace Papers.arxiv_2109_15133

section PrivateHelpers

private lemma isFiniteMeasure_Ioo (T : ℝ) : IsFiniteMeasure (volume.restrict (Ioo (0 : ℝ) T)) :=
  isFiniteMeasure_restrict.2 measure_Ioo_lt_top.ne

private lemma integral_norm_mul_norm_le_mul_norm {d : ℕ} {T : ℝ} (φ ψ : StateL2 d T) :
    ∫ t in Ioo (0 : ℝ) T, ‖φ t‖ * ‖ψ t‖ ≤ ‖φ‖ * ‖ψ‖ := by
  have hcs := TauCeti.sq_integral_mul_le_integral_sq_mul_integral_sq
    (μ := volume.restrict (Ioo (0 : ℝ) T)) (Lp.memLp φ).norm (Lp.memLp ψ).norm
  rw [Lp.integral_norm_sq_eq_norm_sq, Lp.integral_norm_sq_eq_norm_sq, ← mul_pow] at hcs
  have hprod_nn : 0 ≤ ‖φ‖ * ‖ψ‖ := mul_nonneg (norm_nonneg φ) (norm_nonneg ψ)
  by_contra hlt
  push Not at hlt
  have hsq_lt : (‖φ‖ * ‖ψ‖) ^ 2 < (∫ t in Ioo (0 : ℝ) T, ‖φ t‖ * ‖ψ t‖) ^ 2 := by
    nlinarith
  linarith

end PrivateHelpers

/-! ### 1. First- and Second-Order Directional Derivatives and Second-Variation Lower Bound -/

section Variations

variable {d : ℕ} {T : ℝ} [Fact ((0 : ℝ) < T)]

/-- First-order directional derivative `d/dτ J(u + τ v; F, f, g)|_{τ = 0}` of the least-squares
objective functional. -/
def firstOrderVariation (F : State d → State d) (f : StateL2 d T) (g : State d)
    (u v : EnergySpace d T) : ℝ :=
  (∫ t in Ioo (0 : ℝ) T,
      ⟪residualL2 F f u t, weakDerivL v t - fderiv ℝ F (evalExt u t) (evalExt v t)⟫_ℝ) +
    ⟪evalLeftL u - g, evalLeftL v⟫_ℝ

/-- Unfolding identity for `firstOrderVariation`. -/
theorem firstOrderVariation_def (F : State d → State d) (f : StateL2 d T) (g : State d)
    (u v : EnergySpace d T) :
    firstOrderVariation F f g u v =
      (∫ t in Ioo (0 : ℝ) T,
          ⟪residualL2 F f u t, weakDerivL v t - fderiv ℝ F (evalExt u t) (evalExt v t)⟫_ℝ) +
        ⟪evalLeftL u - g, evalLeftL v⟫_ℝ := by rfl

/-- Second-order directional derivative `d²/dτ² J(u + τ v; F, f, g)|_{τ = 0}` of the least-squares
objective functional. -/
def secondOrderVariation (F : State d → State d) (f : StateL2 d T)
    (u v : EnergySpace d T) : ℝ :=
  (∫ t in Ioo (0 : ℝ) T,
      (⟪-(fderiv ℝ (fderiv ℝ F) (evalExt u t) (evalExt v t) (evalExt v t)),
          residualL2 F f u t⟫_ℝ +
        ‖weakDerivL v t - fderiv ℝ F (evalExt u t) (evalExt v t)‖ ^ 2)) +
    ‖evalLeftL v‖ ^ 2

/-- Unfolding identity for `secondOrderVariation`. -/
theorem secondOrderVariation_def (F : State d → State d) (f : StateL2 d T)
    (u v : EnergySpace d T) :
    secondOrderVariation F f u v =
      (∫ t in Ioo (0 : ℝ) T,
          (⟪-(fderiv ℝ (fderiv ℝ F) (evalExt u t) (evalExt v t) (evalExt v t)),
              residualL2 F f u t⟫_ℝ +
            ‖weakDerivL v t - fderiv ℝ F (evalExt u t) (evalExt v t)‖ ^ 2)) +
        ‖evalLeftL v‖ ^ 2 := by rfl

private lemma residualL2_line_ae_eq {F : State d → State d} (hF : Continuous F) (f : StateL2 d T)
    (u v : EnergySpace d T) (τ : ℝ) :
    (residualL2 F f (u + τ • v) : ℝ → State d) =ᵐ[volume.restrict (Ioo (0 : ℝ) T)]
      fun t ↦ (weakDerivL u t + τ • weakDerivL v t) - F (evalExt u t + τ • evalExt v t) - f t := by
  filter_upwards [residualL2_ae_eq hF f (u + τ • v),
    Lp.coeFn_add (weakDerivL u) (τ • weakDerivL v),
    Lp.coeFn_smul τ (weakDerivL v)] with t hres hadd hsmul
  rw [hres, map_add, map_smul, hadd, Pi.add_apply, hsmul, Pi.smul_apply, evalExt_add, evalExt_smul]

private lemma line_ball_bound (u v : EnergySpace d T) (τ₀ : ℝ) :
    ∃ R > 0, ∀ τ ∈ Metric.ball τ₀ 1, ∀ t : ℝ,
      evalExt u t + τ • evalExt v t ∈ Metric.closedBall (0 : State d) R := by
  let R : ℝ := embContConst d T * ‖u‖ + (|τ₀| + 1) * (embContConst d T * ‖v‖) + 1
  have hR : 0 < R := by
    have := embContConst_nonneg (d := d) (T := T)
    positivity
  refine ⟨R, hR, fun τ hτ t ↦ ?_⟩
  have hτ_le : |τ| ≤ |τ₀| + 1 := by
    have h1 : |τ - τ₀| < 1 := by simpa only [Metric.mem_ball, Real.dist_eq] using hτ
    linarith [abs_sub_abs_le_abs_sub τ τ₀]
  rw [Metric.mem_closedBall, dist_zero_right]
  calc ‖evalExt u t + τ • evalExt v t‖
      ≤ ‖evalExt u t‖ + ‖τ • evalExt v t‖ := norm_add_le _ _
    _ = ‖evalExt u t‖ + |τ| * ‖evalExt v t‖ := by rw [norm_smul, Real.norm_eq_abs]
    _ ≤ embContConst d T * ‖u‖ + (|τ₀| + 1) * (embContConst d T * ‖v‖) := by
        gcongr
        · exact norm_evalExt_le_embContConst u t
        · exact norm_evalExt_le_embContConst v t
    _ ≤ R := by linarith

private lemma hasDerivAt_affine_vec {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (x w : E) (τ : ℝ) :
    HasDerivAt (fun s : ℝ ↦ x + s • w) w τ := by
  have h := (hasDerivAt_const τ x).add ((hasDerivAt_id τ).smul_const w)
  rw [one_smul, zero_add] at h
  exact h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ ↦ rfl)

private lemma hasDerivAt_line_residual {F : State d → State d} (hF : ContDiff ℝ 1 F)
    (u' v' f0 x w : State d) (τ : ℝ) :
    HasDerivAt (fun s : ℝ ↦ (u' + s • v') - F (x + s • w) - f0)
      (v' - fderiv ℝ F (x + τ • w) w) τ := by
  have h1 : HasDerivAt (fun s : ℝ ↦ u' + s • v') v' τ := hasDerivAt_affine_vec u' v' τ
  have h2 : HasDerivAt (fun s : ℝ ↦ x + s • w) w τ := hasDerivAt_affine_vec x w τ
  have hF_d : HasFDerivAt F (fderiv ℝ F (x + τ • w)) (x + τ • w) :=
    (hF.differentiable one_ne_zero (x + τ • w)).hasFDerivAt
  exact (h1.sub (hF_d.comp_hasDerivAt τ h2)).sub_const f0

private lemma hasDerivAt_line_residual_deriv {F : State d → State d} (hF : ContDiff ℝ 2 F)
    (v' x w : State d) (τ : ℝ) :
    HasDerivAt (fun s : ℝ ↦ v' - fderiv ℝ F (x + s • w) w)
      (-(fderiv ℝ (fderiv ℝ F) (x + τ • w) w w)) τ := by
  have h2 : HasDerivAt (fun s : ℝ ↦ x + s • w) w τ := hasDerivAt_affine_vec x w τ
  have hDF : ContDiff ℝ 1 (fderiv ℝ F) := hF.fderiv_right (by norm_num)
  have hDF_d : HasFDerivAt (fderiv ℝ F) (fderiv ℝ (fderiv ℝ F) (x + τ • w)) (x + τ • w) :=
    (hDF.differentiable one_ne_zero (x + τ • w)).hasFDerivAt
  have hcomp : HasDerivAt (fun s : ℝ ↦ fderiv ℝ F (x + s • w))
      (fderiv ℝ (fderiv ℝ F) (x + τ • w) w) τ := hDF_d.comp_hasDerivAt τ h2
  have hev : HasDerivAt (fun s : ℝ ↦ fderiv ℝ F (x + s • w) w)
      (fderiv ℝ (fderiv ℝ F) (x + τ • w) w w) τ :=
    (ContinuousLinearMap.apply ℝ (State d) w).hasFDerivAt.comp_hasDerivAt τ hcomp
  have hsub := (hasDerivAt_const τ v').sub hev
  rw [zero_sub] at hsub
  exact hsub.congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ ↦ rfl)

/-- Directional derivative of `τ ↦ lsfemObjective F f g (u + τ • v)` at an arbitrary point `τ : ℝ`
when `F` is `C¹`. -/
theorem hasDerivAt_lsfemObjective_line_at {F : State d → State d} (hF : ContDiff ℝ 1 F)
    (f : StateL2 d T) (g : State d) (u v : EnergySpace d T) (τ₀ : ℝ) :
    HasDerivAt (fun s : ℝ ↦ lsfemObjective F f g (u + s • v))
      (firstOrderVariation F f g (u + τ₀ • v) v) τ₀ := by
  have : IsFiniteMeasure (volume.restrict (Ioo (0 : ℝ) T)) := isFiniteMeasure_Ioo T
  let μ : Measure ℝ := volume.restrict (Ioo (0 : ℝ) T)
  let r : ℝ → ℝ → State d := fun s t ↦
    (weakDerivL u t + s • weakDerivL v t) - F (evalExt u t + s • evalExt v t) - f t
  let r' : ℝ → ℝ → State d := fun s t ↦
    weakDerivL v t - fderiv ℝ F (evalExt u t + s • evalExt v t) (evalExt v t)
  have hobj_eq : ∀ s : ℝ, lsfemObjective F f g (u + s • v) =
      (∫ t, (1 / 2 : ℝ) * ‖r s t‖ ^ 2 ∂μ) + (1 / 2 : ℝ) * ‖evalLeftL (u + s • v) - g‖ ^ 2 := by
    intro s
    rw [lsfemObjective_def, ← Lp.integral_norm_sq_eq_norm_sq, ← MeasureTheory.integral_const_mul]
    congr 1
    exact integral_congr_ae ((residualL2_line_ae_eq hF.continuous f u v s).mono fun t ht ↦ by
      dsimp only [r]; rw [ht])
  have hline_cont : ∀ s : ℝ, Continuous fun t ↦ evalExt u t + s • evalExt v t := fun s ↦
    (continuous_evalExt u).add ((continuous_const (y := s)).smul (continuous_evalExt v))
  have hr_memLp : ∀ s : ℝ, MemLp (r s) 2 μ := fun s ↦ by
    have hFc : MemLp (fun t ↦ F (evalExt u t + s • evalExt v t)) 2 μ :=
      memLp_two_Ioo_of_continuousOn_Icc (hF.continuous.comp (hline_cont s)).continuousOn
    exact (((Lp.memLp (weakDerivL u)).add ((Lp.memLp (weakDerivL v)).const_smul s)).sub hFc).sub
      (Lp.memLp f)
  have hr'_memLp : ∀ s : ℝ, MemLp (r' s) 2 μ := fun s ↦ by
    have hDFc : Continuous fun t ↦ fderiv ℝ F (evalExt u t + s • evalExt v t) (evalExt v t) :=
      (hF.continuous_fderiv_apply one_ne_zero).comp ((hline_cont s).prodMk (continuous_evalExt v))
    exact (Lp.memLp (weakDerivL v)).sub (memLp_two_Ioo_of_continuousOn_Icc hDFc.continuousOn)
  obtain ⟨R, _, hR⟩ := line_ball_bound u v τ₀
  obtain ⟨C₀, hC₀⟩ := (isCompact_closedBall (0 : State d) R).exists_bound_of_continuousOn
    hF.continuous.continuousOn
  obtain ⟨C₁, hC₁⟩ := (isCompact_closedBall (0 : State d) R).exists_bound_of_continuousOn
    (hF.continuous_fderiv one_ne_zero).continuousOn
  have hC₀_nn : 0 ≤ C₀ := (norm_nonneg _).trans (hC₀ _ (hR τ₀ (Metric.mem_ball_self zero_lt_one) 0))
  have hC₁_nn : 0 ≤ C₁ := (norm_nonneg _).trans (hC₁ _ (hR τ₀ (Metric.mem_ball_self zero_lt_one) 0))
  let Cᵥ : ℝ := embContConst d T * ‖v‖
  let b1 : ℝ → ℝ := fun t ↦
    ‖weakDerivL u t‖ + (|τ₀| + 1) * ‖weakDerivL v t‖ + C₀ + ‖f t‖
  let b2 : ℝ → ℝ := fun t ↦ ‖weakDerivL v t‖ + C₁ * Cᵥ
  have hb1_mem : MemLp b1 2 μ :=
    (((Lp.memLp (weakDerivL u)).norm.add ((Lp.memLp (weakDerivL v)).norm.const_mul (|τ₀| + 1))).add
      (memLp_const C₀)).add (Lp.memLp f).norm
  have hb2_mem : MemLp b2 2 μ := (Lp.memLp (weakDerivL v)).norm.add (memLp_const (C₁ * Cᵥ))
  have hbound_int : Integrable (fun t ↦ b1 t * b2 t) μ := hb1_mem.integrable_mul hb2_mem
  have hderiv_int : HasDerivAt (fun s : ℝ ↦ ∫ t, (1 / 2 : ℝ) * ‖r s t‖ ^ 2 ∂μ)
      (∫ t, ⟪r τ₀ t, r' τ₀ t⟫_ℝ ∂μ) τ₀ := by
    refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (F := fun s t ↦ (1 / 2 : ℝ) * ‖r s t‖ ^ 2)
      (F' := fun s t ↦ ⟪r s t, r' s t⟫_ℝ) (Metric.ball_mem_nhds τ₀ zero_lt_one)
      (Filter.Eventually.of_forall fun s ↦
        ((hr_memLp s).aestronglyMeasurable.norm.pow 2).const_mul (1 / 2 : ℝ))
      (((hr_memLp τ₀).integrable_norm_pow two_ne_zero).const_mul (1 / 2 : ℝ))
      ((hr_memLp τ₀).aestronglyMeasurable.inner (𝕜 := ℝ) (hr'_memLp τ₀).aestronglyMeasurable)
      (Filter.Eventually.of_forall fun t s hs ↦ ?_) hbound_int
      (Filter.Eventually.of_forall fun t s _ ↦ ?_)).2
    · have hs_le : |s| ≤ |τ₀| + 1 := by
        have h1 : |s - τ₀| < 1 := by simpa only [Metric.mem_ball, Real.dist_eq] using hs
        linarith [abs_sub_abs_le_abs_sub s τ₀]
      have hr_le : ‖r s t‖ ≤ b1 t := by
        dsimp only [r, b1]
        have hF_le : ‖F (evalExt u t + s • evalExt v t)‖ ≤ C₀ := hC₀ _ (hR s hs t)
        have hsub1 := norm_sub_le (weakDerivL u t + s • weakDerivL v t)
          (F (evalExt u t + s • evalExt v t))
        calc ‖weakDerivL u t + s • weakDerivL v t - F (evalExt u t + s • evalExt v t) - f t‖
            ≤ ‖weakDerivL u t + s • weakDerivL v t -
                F (evalExt u t + s • evalExt v t)‖ + ‖f t‖ := norm_sub_le _ _
          _ ≤ ‖weakDerivL u t + s • weakDerivL v t‖ + ‖F (evalExt u t + s • evalExt v t)‖ +
                ‖f t‖ := by linarith
          _ ≤ ‖weakDerivL u t‖ + |s| * ‖weakDerivL v t‖ + C₀ + ‖f t‖ := by
              have hadd := norm_add_le (weakDerivL u t) (s • weakDerivL v t)
              rw [norm_smul, Real.norm_eq_abs] at hadd; linarith
          _ ≤ ‖weakDerivL u t‖ + (|τ₀| + 1) * ‖weakDerivL v t‖ + C₀ + ‖f t‖ := by gcongr
      have hr'_le : ‖r' s t‖ ≤ b2 t := by
        dsimp only [r', b2]
        have hDF_le : ‖fderiv ℝ F (evalExt u t + s • evalExt v t)‖ ≤ C₁ := hC₁ _ (hR s hs t)
        have hEv_le : ‖evalExt v t‖ ≤ Cᵥ := norm_evalExt_le_embContConst v t
        calc ‖weakDerivL v t - fderiv ℝ F (evalExt u t + s • evalExt v t) (evalExt v t)‖
            ≤ ‖weakDerivL v t‖ +
                ‖fderiv ℝ F (evalExt u t + s • evalExt v t) (evalExt v t)‖ := norm_sub_le _ _
          _ ≤ ‖weakDerivL v t‖ +
                ‖fderiv ℝ F (evalExt u t + s • evalExt v t)‖ * ‖evalExt v t‖ := by
              linarith [ContinuousLinearMap.le_opNorm (fderiv ℝ F (evalExt u t + s • evalExt v t))
                (evalExt v t)]
          _ ≤ ‖weakDerivL v t‖ + C₁ * Cᵥ := by
              have := mul_le_mul hDF_le hEv_le (norm_nonneg _) hC₁_nn; linarith
      calc ‖⟪r s t, r' s t⟫_ℝ‖ ≤ ‖r s t‖ * ‖r' s t‖ := norm_inner_le_norm _ _
        _ ≤ b1 t * b2 t := mul_le_mul hr_le hr'_le (norm_nonneg _) ((norm_nonneg _).trans hr_le)
    · have hrr := hasDerivAt_line_residual hF (weakDerivL u t) (weakDerivL v t) (f t)
        (evalExt u t) (evalExt v t) s
      have hsq : HasDerivAt (fun x : ℝ ↦ (1 / 2 : ℝ) * ⟪r x t, r x t⟫_ℝ) ⟪r s t, r' s t⟫_ℝ s := by
        convert (hrr.inner ℝ hrr).const_mul (1 / 2 : ℝ) using 1
        rw [real_inner_comm (r' s t) (r s t)]; ring
      simpa only [real_inner_self_eq_norm_sq] using hsq
  have hderiv_bnd : HasDerivAt (fun s : ℝ ↦ (1 / 2 : ℝ) * ‖evalLeftL (u + s • v) - g‖ ^ 2)
      ⟪evalLeftL (u + τ₀ • v) - g, evalLeftL v⟫_ℝ τ₀ := by
    have hlin : HasDerivAt (fun s : ℝ ↦ evalLeftL (u + s • v) - g) (evalLeftL v) τ₀ := by
      have h1 : HasDerivAt (fun s : ℝ ↦ (evalLeftL u - g) + s • evalLeftL v) (evalLeftL v) τ₀ :=
        hasDerivAt_affine_vec (evalLeftL u - g) (evalLeftL v) τ₀
      refine h1.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s ↦ ?_)
      dsimp only
      rw [map_add, map_smul]; abel
    have hsq := (hlin.inner ℝ hlin).const_mul (1 / 2 : ℝ)
    convert hsq using 1
    · ext s; rw [real_inner_self_eq_norm_sq]
    · rw [real_inner_comm (evalLeftL v)]; ring
  have hint_congr : ∫ t, ⟪r τ₀ t, r' τ₀ t⟫_ℝ ∂μ =
      ∫ t in Ioo (0 : ℝ) T,
        ⟪residualL2 F f (u + τ₀ • v) t,
          weakDerivL v t - fderiv ℝ F (evalExt (u + τ₀ • v) t) (evalExt v t)⟫_ℝ := by
    refine integral_congr_ae
      ((residualL2_line_ae_eq hF.continuous f u v τ₀).symm.mono fun t ht ↦ ?_)
    dsimp only [r, r'] at ht ⊢
    rw [ht, evalExt_add, evalExt_smul]
  have hsum := hderiv_int.add hderiv_bnd
  rw [hint_congr, ← firstOrderVariation_def] at hsum
  refine hsum.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s ↦ (hobj_eq s))

/-- Directional derivative of `τ ↦ lsfemObjective F f g (u + τ • v)` at `τ = 0` when `F` is `C¹`. -/
theorem hasDerivAt_lsfemObjective_line {F : State d → State d} (hF : ContDiff ℝ 1 F)
    (f : StateL2 d T) (g : State d) (u v : EnergySpace d T) :
    HasDerivAt (fun τ : ℝ ↦ lsfemObjective F f g (u + τ • v))
      (firstOrderVariation F f g u v) 0 := by
  simpa only [zero_smul, add_zero] using hasDerivAt_lsfemObjective_line_at hF f g u v 0

/-- First-order necessary optimality condition for any local minimizer on a subspace `S`. -/
theorem firstOrderVariation_eq_zero_of_isLocalLsfemMinimizer {F : State d → State d}
    (hF : ContDiff ℝ 1 F) {f : StateL2 d T} {g : State d}
    {S : Submodule ℝ (EnergySpace d T)} {u : EnergySpace d T}
    (hu : IsLocalLsfemMinimizer F f g S u) :
    ∀ v ∈ S, firstOrderVariation F f g u v = 0 := by
  intro v hv
  obtain ⟨huS, O, hO, hmin⟩ := (isLocalLsfemMinimizer_def F f g S u).mp hu
  have hcont : Continuous fun τ : ℝ ↦ u + τ • v :=
    continuous_const.add (continuous_id.smul continuous_const)
  have hnhds : (fun τ : ℝ ↦ u + τ • v) ⁻¹' O ∈ 𝓝 (0 : ℝ) := by
    have h0 : u + (0 : ℝ) • v = u := by simp
    exact hcont.continuousAt.preimage_mem_nhds (h0.symm ▸ hO)
  have hloc : IsLocalMin (fun τ : ℝ ↦ lsfemObjective F f g (u + τ • v)) 0 := by
    filter_upwards [hnhds] with τ hτ
    simpa only [zero_smul, add_zero] using hmin (u + τ • v) (S.add_mem huS (S.smul_mem τ hv)) hτ
  exact hloc.hasDerivAt_eq_zero (hasDerivAt_lsfemObjective_line hF f g u v)

/-- First-order necessary optimality condition for any global minimizer on a subspace `S`. -/
theorem firstOrderVariation_eq_zero_of_isLsfemMinimizer {F : State d → State d}
    (hF : ContDiff ℝ 1 F) {f : StateL2 d T} {g : State d}
    {S : Submodule ℝ (EnergySpace d T)} {u : EnergySpace d T}
    (hu : IsLsfemMinimizer F f g S u) :
    ∀ v ∈ S, firstOrderVariation F f g u v = 0 :=
  firstOrderVariation_eq_zero_of_isLocalLsfemMinimizer hF hu.isLocalLsfemMinimizer

/-- Every strong solution satisfies the first-order optimality condition for all test functions. -/
theorem firstOrderVariation_eq_zero_of_isStrongSolution {F : State d → State d}
    (hF : ContDiff ℝ 1 F) {f : StateL2 d T} {g : State d} {u : EnergySpace d T}
    (hu : IsStrongSolution F f g u) (v : EnergySpace d T) :
    firstOrderVariation F f g u v = 0 :=
  firstOrderVariation_eq_zero_of_isLsfemMinimizer hF
    (isLsfemMinimizer_top_of_isStrongSolution hu) v trivial

/-- Directional derivative of `τ ↦ firstOrderVariation F f g (u + τ • v) v` at any `τ₀ : ℝ`
when `F` is `C²`. -/
theorem hasDerivAt_firstOrderVariation_line_at {F : State d → State d} (hF : ContDiff ℝ 2 F)
    (f : StateL2 d T) (g : State d) (u v : EnergySpace d T) (τ₀ : ℝ) :
    HasDerivAt (fun τ : ℝ ↦ firstOrderVariation F f g (u + τ • v) v)
      (secondOrderVariation F f (u + τ₀ • v) v) τ₀ := by
  have : IsFiniteMeasure (volume.restrict (Ioo (0 : ℝ) T)) := isFiniteMeasure_Ioo T
  have hF1 : ContDiff ℝ 1 F := hF.of_le (by norm_num)
  have hDF : ContDiff ℝ 1 (fderiv ℝ F) := hF.fderiv_right (by norm_num)
  let μ : Measure ℝ := volume.restrict (Ioo (0 : ℝ) T)
  let r : ℝ → ℝ → State d := fun s t ↦
    (weakDerivL u t + s • weakDerivL v t) - F (evalExt u t + s • evalExt v t) - f t
  let r' : ℝ → ℝ → State d := fun s t ↦
    weakDerivL v t - fderiv ℝ F (evalExt u t + s • evalExt v t) (evalExt v t)
  let r'' : ℝ → ℝ → State d := fun s t ↦
    -(fderiv ℝ (fderiv ℝ F) (evalExt u t + s • evalExt v t) (evalExt v t) (evalExt v t))
  have hfov_eq : ∀ s : ℝ, firstOrderVariation F f g (u + s • v) v =
      (∫ t, ⟪r s t, r' s t⟫_ℝ ∂μ) + ⟪evalLeftL (u + s • v) - g, evalLeftL v⟫_ℝ := fun s ↦ by
    rw [firstOrderVariation_def]
    congr 1
    refine integral_congr_ae ((residualL2_line_ae_eq hF1.continuous f u v s).mono fun t ht ↦ ?_)
    dsimp only [r, r']
    rw [ht, evalExt_add, evalExt_smul]
  have hline_cont : ∀ s : ℝ, Continuous fun t ↦ evalExt u t + s • evalExt v t := fun s ↦
    (continuous_evalExt u).add ((continuous_const (y := s)).smul (continuous_evalExt v))
  have hr_memLp : ∀ s : ℝ, MemLp (r s) 2 μ := fun s ↦ by
    have hFc : Continuous fun t ↦ F (evalExt u t + s • evalExt v t) :=
      hF1.continuous.comp (hline_cont s)
    exact (((Lp.memLp (weakDerivL u)).add ((Lp.memLp (weakDerivL v)).const_smul s)).sub
      (memLp_two_Ioo_of_continuousOn_Icc hFc.continuousOn)).sub (Lp.memLp f)
  have hr'_memLp : ∀ s : ℝ, MemLp (r' s) 2 μ := fun s ↦ by
    have hDFc : Continuous fun t ↦ fderiv ℝ F (evalExt u t + s • evalExt v t) (evalExt v t) :=
      (hF1.continuous_fderiv_apply one_ne_zero).comp ((hline_cont s).prodMk (continuous_evalExt v))
    exact (Lp.memLp (weakDerivL v)).sub (memLp_two_Ioo_of_continuousOn_Icc hDFc.continuousOn)
  have hr''_cont : ∀ s : ℝ, Continuous (r'' s) := fun s ↦ by
    have h1 : Continuous fun t ↦
        fderiv ℝ (fderiv ℝ F) (evalExt u t + s • evalExt v t) (evalExt v t) :=
      (hDF.continuous_fderiv_apply one_ne_zero).comp ((hline_cont s).prodMk (continuous_evalExt v))
    exact (h1.clm_apply (continuous_evalExt v)).neg
  obtain ⟨R, _, hR⟩ := line_ball_bound u v τ₀
  obtain ⟨C₀, hC₀⟩ := (isCompact_closedBall (0 : State d) R).exists_bound_of_continuousOn
    hF1.continuous.continuousOn
  obtain ⟨C₁, hC₁⟩ := (isCompact_closedBall (0 : State d) R).exists_bound_of_continuousOn
    hDF.continuous.continuousOn
  obtain ⟨C₂, hC₂⟩ := (isCompact_closedBall (0 : State d) R).exists_bound_of_continuousOn
    (hDF.continuous_fderiv one_ne_zero).continuousOn
  have hC₁_nn : 0 ≤ C₁ := (norm_nonneg _).trans (hC₁ _ (hR τ₀ (Metric.mem_ball_self zero_lt_one) 0))
  have hC₂_nn : 0 ≤ C₂ := (norm_nonneg _).trans (hC₂ _ (hR τ₀ (Metric.mem_ball_self zero_lt_one) 0))
  let Cᵥ : ℝ := embContConst d T * ‖v‖
  have hCᵥ_nn : 0 ≤ Cᵥ := mul_nonneg embContConst_nonneg (norm_nonneg v)
  let b1 : ℝ → ℝ := fun t ↦
    ‖weakDerivL u t‖ + (|τ₀| + 1) * ‖weakDerivL v t‖ + C₀ + ‖f t‖
  let b2 : ℝ → ℝ := fun t ↦ ‖weakDerivL v t‖ + C₁ * Cᵥ
  have hb1_mem : MemLp b1 2 μ :=
    (((Lp.memLp (weakDerivL u)).norm.add ((Lp.memLp (weakDerivL v)).norm.const_mul (|τ₀| + 1))).add
      (memLp_const C₀)).add (Lp.memLp f).norm
  have hb2_mem : MemLp b2 2 μ := (Lp.memLp (weakDerivL v)).norm.add (memLp_const (C₁ * Cᵥ))
  let bound : ℝ → ℝ := fun t ↦ (C₂ * Cᵥ ^ 2) * b1 t + b2 t ^ 2
  have hb2_sq_int : Integrable (fun t ↦ b2 t ^ 2) μ := by
    have hmul : Integrable (fun t ↦ b2 t * b2 t) μ := hb2_mem.integrable_mul hb2_mem
    exact hmul.congr (Filter.Eventually.of_forall fun t ↦ (sq (b2 t)).symm)
  have hbound_int : Integrable bound μ :=
    ((hb1_mem.integrable one_le_two).const_mul _).add hb2_sq_int
  have hderiv_int : HasDerivAt (fun s : ℝ ↦ ∫ t, ⟪r s t, r' s t⟫_ℝ ∂μ)
      (∫ t, (⟪r'' τ₀ t, r τ₀ t⟫_ℝ + ‖r' τ₀ t‖ ^ 2) ∂μ) τ₀ := by
    have haesm_F' : AEStronglyMeasurable (fun t ↦ ⟪r'' τ₀ t, r τ₀ t⟫_ℝ + ‖r' τ₀ t‖ ^ 2) μ := by
      have h1 : AEStronglyMeasurable (fun t ↦ ⟪r'' τ₀ t, r τ₀ t⟫_ℝ) μ :=
        (hr''_cont τ₀).aestronglyMeasurable.inner (𝕜 := ℝ) (hr_memLp τ₀).aestronglyMeasurable
      have h2 : AEStronglyMeasurable (fun t ↦ ‖r' τ₀ t‖ ^ 2) μ :=
        (hr'_memLp τ₀).aestronglyMeasurable.norm.pow 2
      exact h1.add h2
    refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (F := fun s t ↦ ⟪r s t, r' s t⟫_ℝ)
      (F' := fun s t ↦ ⟪r'' s t, r s t⟫_ℝ + ‖r' s t‖ ^ 2)
      (Metric.ball_mem_nhds τ₀ zero_lt_one)
      (Filter.Eventually.of_forall fun s ↦
        (hr_memLp s).aestronglyMeasurable.inner (𝕜 := ℝ) (hr'_memLp s).aestronglyMeasurable)
      ((hr_memLp τ₀).integrable_inner (𝕜 := ℝ) (hr'_memLp τ₀))
      haesm_F'
      (Filter.Eventually.of_forall fun t s hs ↦ ?_) hbound_int
      (Filter.Eventually.of_forall fun t s _ ↦ ?_)).2
    · have hs_le : |s| ≤ |τ₀| + 1 := by
        have h1 : |s - τ₀| < 1 := by simpa only [Metric.mem_ball, Real.dist_eq] using hs
        linarith [abs_sub_abs_le_abs_sub s τ₀]
      have hr_le : ‖r s t‖ ≤ b1 t := by
        dsimp only [r, b1]
        have hF_le : ‖F (evalExt u t + s • evalExt v t)‖ ≤ C₀ := hC₀ _ (hR s hs t)
        have hsub1 := norm_sub_le (weakDerivL u t + s • weakDerivL v t)
          (F (evalExt u t + s • evalExt v t))
        calc ‖weakDerivL u t + s • weakDerivL v t - F (evalExt u t + s • evalExt v t) - f t‖
            ≤ ‖weakDerivL u t + s • weakDerivL v t -
                F (evalExt u t + s • evalExt v t)‖ + ‖f t‖ := norm_sub_le _ _
          _ ≤ ‖weakDerivL u t + s • weakDerivL v t‖ + ‖F (evalExt u t + s • evalExt v t)‖ +
                ‖f t‖ := by linarith
          _ ≤ ‖weakDerivL u t‖ + |s| * ‖weakDerivL v t‖ + C₀ + ‖f t‖ := by
              have hadd := norm_add_le (weakDerivL u t) (s • weakDerivL v t)
              rw [norm_smul, Real.norm_eq_abs] at hadd; linarith
          _ ≤ ‖weakDerivL u t‖ + (|τ₀| + 1) * ‖weakDerivL v t‖ + C₀ + ‖f t‖ := by gcongr
      have hr'_le : ‖r' s t‖ ≤ b2 t := by
        dsimp only [r', b2]
        have hDF_le : ‖fderiv ℝ F (evalExt u t + s • evalExt v t)‖ ≤ C₁ := hC₁ _ (hR s hs t)
        have hEv_le : ‖evalExt v t‖ ≤ Cᵥ := norm_evalExt_le_embContConst v t
        calc ‖weakDerivL v t - fderiv ℝ F (evalExt u t + s • evalExt v t) (evalExt v t)‖
            ≤ ‖weakDerivL v t‖ +
                ‖fderiv ℝ F (evalExt u t + s • evalExt v t) (evalExt v t)‖ := norm_sub_le _ _
          _ ≤ ‖weakDerivL v t‖ +
                ‖fderiv ℝ F (evalExt u t + s • evalExt v t)‖ * ‖evalExt v t‖ := by
              linarith [ContinuousLinearMap.le_opNorm (fderiv ℝ F (evalExt u t + s • evalExt v t))
                (evalExt v t)]
          _ ≤ ‖weakDerivL v t‖ + C₁ * Cᵥ := by
              have := mul_le_mul hDF_le hEv_le (norm_nonneg _) hC₁_nn; linarith
      have hr''_le : ‖r'' s t‖ ≤ C₂ * Cᵥ ^ 2 := by
        dsimp only [r'']
        rw [norm_neg]
        have hD2_le : ‖fderiv ℝ (fderiv ℝ F) (evalExt u t + s • evalExt v t)‖ ≤ C₂ :=
          hC₂ _ (hR s hs t)
        have hEv_le : ‖evalExt v t‖ ≤ Cᵥ := norm_evalExt_le_embContConst v t
        calc ‖fderiv ℝ (fderiv ℝ F) (evalExt u t + s • evalExt v t) (evalExt v t) (evalExt v t)‖
            ≤ ‖fderiv ℝ (fderiv ℝ F) (evalExt u t + s • evalExt v t) (evalExt v t)‖ *
                ‖evalExt v t‖ := ContinuousLinearMap.le_opNorm _ _
          _ ≤ (‖fderiv ℝ (fderiv ℝ F) (evalExt u t + s • evalExt v t)‖ * ‖evalExt v t‖) *
                ‖evalExt v t‖ := mul_le_mul_of_nonneg_right (ContinuousLinearMap.le_opNorm _ _)
                (norm_nonneg _)
          _ ≤ (C₂ * Cᵥ) * Cᵥ :=
              mul_le_mul (mul_le_mul hD2_le hEv_le (norm_nonneg _) hC₂_nn) hEv_le (norm_nonneg _)
                (mul_nonneg hC₂_nn hCᵥ_nn)
          _ = C₂ * Cᵥ ^ 2 := by ring
      have hterm1 : ‖⟪r'' s t, r s t⟫_ℝ‖ ≤ (C₂ * Cᵥ ^ 2) * b1 t :=
        (norm_inner_le_norm _ _).trans (mul_le_mul hr''_le hr_le (norm_nonneg _) (by positivity))
      have hterm2 : ‖‖r' s t‖ ^ 2‖ ≤ b2 t ^ 2 := by
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        exact pow_le_pow_left₀ (norm_nonneg _) hr'_le 2
      exact (norm_add_le _ _).trans (add_le_add hterm1 hterm2)
    · have h1 := hasDerivAt_line_residual hF1 (weakDerivL u t) (weakDerivL v t) (f t)
        (evalExt u t) (evalExt v t) s
      have h2 := hasDerivAt_line_residual_deriv hF (weakDerivL v t) (evalExt u t) (evalExt v t) s
      convert h1.inner ℝ h2 using 1
      rw [real_inner_comm (r s t) (r'' s t), real_inner_self_eq_norm_sq, add_comm]
  have hderiv_bnd : HasDerivAt (fun s : ℝ ↦ ⟪evalLeftL (u + s • v) - g, evalLeftL v⟫_ℝ)
      (‖evalLeftL v‖ ^ 2) τ₀ := by
    have hlin : HasDerivAt (fun s : ℝ ↦ ⟪evalLeftL u - g, evalLeftL v⟫_ℝ + s * ‖evalLeftL v‖ ^ 2)
        (‖evalLeftL v‖ ^ 2) τ₀ := by
      have h := (hasDerivAt_const τ₀ ⟪evalLeftL u - g, evalLeftL v⟫_ℝ).add
        ((hasDerivAt_id τ₀).mul_const (‖evalLeftL v‖ ^ 2))
      rw [one_mul, zero_add] at h
      exact h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ ↦ rfl)
    refine hlin.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s ↦ ?_)
    dsimp only
    rw [map_add, map_smul, show evalLeftL u + s • evalLeftL v - g =
      (evalLeftL u - g) + s • evalLeftL v by abel, inner_add_left, real_inner_smul_left,
      real_inner_self_eq_norm_sq]
  have hint_congr : ∫ t, (⟪r'' τ₀ t, r τ₀ t⟫_ℝ + ‖r' τ₀ t‖ ^ 2) ∂μ =
      ∫ t in Ioo (0 : ℝ) T,
        (⟪-(fderiv ℝ (fderiv ℝ F) (evalExt (u + τ₀ • v) t) (evalExt v t) (evalExt v t)),
            residualL2 F f (u + τ₀ • v) t⟫_ℝ +
          ‖weakDerivL v t - fderiv ℝ F (evalExt (u + τ₀ • v) t) (evalExt v t)‖ ^ 2) := by
    refine integral_congr_ae
      ((residualL2_line_ae_eq hF1.continuous f u v τ₀).symm.mono fun t ht ↦ ?_)
    dsimp only [r, r', r''] at ht ⊢
    rw [ht, evalExt_add, evalExt_smul]
  have hsum := hderiv_int.add hderiv_bnd
  rw [hint_congr, ← secondOrderVariation_def] at hsum
  exact hsum.congr_of_eventuallyEq (Filter.Eventually.of_forall hfov_eq)

/-- Directional derivative of `τ ↦ firstOrderVariation F f g (u + τ • v) v` at `τ = 0` when `F`
is `C²`. -/
theorem hasDerivAt_firstOrderVariation_line {F : State d → State d} (hF : ContDiff ℝ 2 F)
    (f : StateL2 d T) (g : State d) (u v : EnergySpace d T) :
    HasDerivAt (fun τ : ℝ ↦ firstOrderVariation F f g (u + τ • v) v)
      (secondOrderVariation F f u v) 0 := by
  simpa only [zero_smul, add_zero] using hasDerivAt_firstOrderVariation_line_at hF f g u v 0

/-- Second derivative along lines
`d²/dτ² J(u + τ v)|_{τ = τ₀} = secondOrderVariation F f (u + τ₀ v) v`. -/
theorem secondDeriv_lsfemObjective_line_at {F : State d → State d} (hF : ContDiff ℝ 2 F)
    (f : StateL2 d T) (g : State d) (u v : EnergySpace d T) (τ₀ : ℝ) :
    deriv (deriv (fun τ : ℝ ↦ lsfemObjective F f g (u + τ • v))) τ₀ =
      secondOrderVariation F f (u + τ₀ • v) v := by
  have hF1 : ContDiff ℝ 1 F := hF.of_le (by norm_num)
  have h1 : deriv (fun τ : ℝ ↦ lsfemObjective F f g (u + τ • v)) =
      fun τ : ℝ ↦ firstOrderVariation F f g (u + τ • v) v := by
    ext τ
    exact (hasDerivAt_lsfemObjective_line_at hF1 f g u v τ).deriv
  rw [h1]
  exact (hasDerivAt_firstOrderVariation_line_at hF f g u v τ₀).deriv

/-- Second derivative along lines at `τ = 0`. -/
theorem secondDeriv_lsfemObjective_line {F : State d → State d} (hF : ContDiff ℝ 2 F)
    (f : StateL2 d T) (g : State d) (u v : EnergySpace d T) :
    deriv (deriv (fun τ : ℝ ↦ lsfemObjective F f g (u + τ • v))) 0 =
      secondOrderVariation F f u v := by
  simpa only [zero_smul, add_zero] using secondDeriv_lsfemObjective_line_at hF f g u v 0

/-- Explicit lower bound for `secondOrderVariation` given uniform bounds `M₁, M₂` on `DF(u(t))`
and `D²F(u(t))` over `[0, T]`. -/
theorem secondOrderVariation_ge_of_bounds {F : State d → State d} (hF : ContDiff ℝ 2 F)
    (f : StateL2 d T) (u v : EnergySpace d T) {M₁ M₂ : ℝ}
    (hM₁ : ∀ t : Icc (0 : ℝ) T, ‖fderiv ℝ F (evalAtL t u)‖ ≤ M₁)
    (hM₂ : ∀ t : Icc (0 : ℝ) T, ‖fderiv ℝ (fderiv ℝ F) (evalAtL t u)‖ ≤ M₂) :
    ‖v‖ ^ 2 * (1 - 2 * embL2Const d T * M₁ -
        embContConst d T * embL2Const d T * M₂ * ‖residualL2 F f u‖) ≤
      secondOrderVariation F f u v := by
  have : IsFiniteMeasure (volume.restrict (Ioo (0 : ℝ) T)) := isFiniteMeasure_Ioo T
  have hF1 : ContDiff ℝ 1 F := hF.of_le (by norm_num)
  have hDF : ContDiff ℝ 1 (fderiv ℝ F) := hF.fderiv_right (by norm_num)
  have hM₁_nn : 0 ≤ M₁ := (norm_nonneg _).trans (hM₁ (leftEndpoint 0 T))
  have hM₂_nn : 0 ≤ M₂ := (norm_nonneg _).trans (hM₂ (leftEndpoint 0 T))
  let μ : Measure ℝ := volume.restrict (Ioo (0 : ℝ) T)
  let A : ℝ → State d := fun t ↦
    -(fderiv ℝ (fderiv ℝ F) (evalExt u t) (evalExt v t) (evalExt v t))
  let B : ℝ → State d := fun t ↦ fderiv ℝ F (evalExt u t) (evalExt v t)
  have hA_cont : Continuous A := by
    have h1 : Continuous fun t ↦ fderiv ℝ (fderiv ℝ F) (evalExt u t) (evalExt v t) :=
      (hDF.continuous_fderiv_apply one_ne_zero).comp
        ((continuous_evalExt u).prodMk (continuous_evalExt v))
    exact (h1.clm_apply (continuous_evalExt v)).neg
  have hB_cont : Continuous B :=
    (hF1.continuous_fderiv_apply one_ne_zero).comp
      ((continuous_evalExt u).prodMk (continuous_evalExt v))
  have hA_mem : MemLp A 2 μ := memLp_two_Ioo_of_continuousOn_Icc hA_cont.continuousOn
  have hB_mem : MemLp B 2 μ := memLp_two_Ioo_of_continuousOn_Icc hB_cont.continuousOn
  have hdiff_mem : MemLp (fun t ↦ weakDerivL v t - B t) 2 μ :=
    (Lp.memLp (weakDerivL v)).sub hB_mem
  have hint_A : Integrable (fun t ↦ ⟪A t, residualL2 F f u t⟫_ℝ) μ :=
    hA_mem.integrable_inner (𝕜 := ℝ) (Lp.memLp (residualL2 F f u))
  have hint_sq : Integrable (fun t ↦ ‖weakDerivL v t - B t‖ ^ 2) μ :=
    hdiff_mem.integrable_norm_pow two_ne_zero
  -- Part 1: lower bound on ∫ ⟪A t, residualL2 F f u t⟫
  have hI1_bound :
      -(embContConst d T * embL2Const d T * M₂ * ‖residualL2 F f u‖ * ‖v‖ ^ 2) ≤
        ∫ t, ⟪A t, residualL2 F f u t⟫_ℝ ∂μ := by
    have hpt : (fun t ↦ -(M₂ * (embContConst d T * ‖v‖) *
          (‖toL2L v t‖ * ‖residualL2 F f u t‖))) ≤ᵐ[μ]
        fun t ↦ ⟪A t, residualL2 F f u t⟫_ℝ := by
      filter_upwards [ae_restrict_mem measurableSet_Ioo, toL2L_ae_eq_evalExt v] with t ht hvt
      have htIcc : t ∈ Icc (0 : ℝ) T := Ioo_subset_Icc_self ht
      have hA_norm : ‖A t‖ ≤ M₂ * (embContConst d T * ‖v‖) * ‖toL2L v t‖ := by
        dsimp only [A]
        rw [norm_neg, hvt]
        have hD2 : ‖fderiv ℝ (fderiv ℝ F) (evalExt u t)‖ ≤ M₂ := by
          rw [evalExt_of_mem u htIcc]; exact hM₂ ⟨t, htIcc⟩
        calc ‖fderiv ℝ (fderiv ℝ F) (evalExt u t) (evalExt v t) (evalExt v t)‖
            ≤ ‖fderiv ℝ (fderiv ℝ F) (evalExt u t) (evalExt v t)‖ * ‖evalExt v t‖ :=
              ContinuousLinearMap.le_opNorm _ _
          _ ≤ (‖fderiv ℝ (fderiv ℝ F) (evalExt u t)‖ * ‖evalExt v t‖) * ‖evalExt v t‖ :=
              mul_le_mul_of_nonneg_right (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _)
          _ ≤ (M₂ * (embContConst d T * ‖v‖)) * ‖evalExt v t‖ :=
              mul_le_mul_of_nonneg_right
                (mul_le_mul hD2 (norm_evalExt_le_embContConst v t) (norm_nonneg _) hM₂_nn)
                (norm_nonneg _)
      have hcs : -(‖A t‖ * ‖residualL2 F f u t‖) ≤ ⟪A t, residualL2 F f u t⟫_ℝ := by
        have := abs_real_inner_le_norm (A t) (residualL2 F f u t)
        linarith [(abs_le.mp this).1]
      have hmul := mul_le_mul_of_nonneg_right hA_norm (norm_nonneg (residualL2 F f u t))
      linarith
    have hint_low : Integrable (fun t ↦ ‖toL2L v t‖ * ‖residualL2 F f u t‖) μ :=
      (Lp.memLp (toL2L v)).norm.integrable_mul (Lp.memLp (residualL2 F f u)).norm
    have hint_neg : Integrable
        (fun t ↦ -(M₂ * (embContConst d T * ‖v‖) * (‖toL2L v t‖ * ‖residualL2 F f u t‖))) μ :=
      (hint_low.const_mul _).neg
    have hint_le := integral_mono_ae hint_neg hint_A hpt
    rw [MeasureTheory.integral_neg, MeasureTheory.integral_const_mul] at hint_le
    have hcs_L2 : ∫ t, ‖toL2L v t‖ * ‖residualL2 F f u t‖ ∂μ ≤
        embL2Const d T * ‖v‖ * ‖residualL2 F f u‖ :=
      (integral_norm_mul_norm_le_mul_norm (toL2L v) (residualL2 F f u)).trans
        (mul_le_mul_of_nonneg_right (norm_toL2L_le_embL2Const v) (norm_nonneg _))
    have hc_nn : 0 ≤ M₂ * (embContConst d T * ‖v‖) :=
      mul_nonneg hM₂_nn (mul_nonneg embContConst_nonneg (norm_nonneg v))
    have hmul2 := mul_le_mul_of_nonneg_left hcs_L2 hc_nn
    nlinarith
  -- Part 2: lower bound on ∫ ‖weakDerivL v t - B t‖ ^ 2
  have hI2_bound :
      ‖weakDerivL v‖ ^ 2 - 2 * embL2Const d T * M₁ * ‖v‖ ^ 2 ≤
        ∫ t, ‖weakDerivL v t - B t‖ ^ 2 ∂μ := by
    have hpt : (fun t ↦ ‖weakDerivL v t‖ ^ 2 - 2 * M₁ * (‖weakDerivL v t‖ * ‖toL2L v t‖)) ≤ᵐ[μ]
        fun t ↦ ‖weakDerivL v t - B t‖ ^ 2 := by
      filter_upwards [ae_restrict_mem measurableSet_Ioo, toL2L_ae_eq_evalExt v] with t ht hvt
      have htIcc : t ∈ Icc (0 : ℝ) T := Ioo_subset_Icc_self ht
      have hB_norm : ‖B t‖ ≤ M₁ * ‖toL2L v t‖ := by
        dsimp only [B]
        rw [hvt]
        have hD1 : ‖fderiv ℝ F (evalExt u t)‖ ≤ M₁ := by
          rw [evalExt_of_mem u htIcc]; exact hM₁ ⟨t, htIcc⟩
        exact (ContinuousLinearMap.le_opNorm _ _).trans
          (mul_le_mul_of_nonneg_right hD1 (norm_nonneg _))
      have hexp : ‖weakDerivL v t - B t‖ ^ 2 =
          ‖weakDerivL v t‖ ^ 2 - 2 * ⟪weakDerivL v t, B t⟫_ℝ + ‖B t‖ ^ 2 :=
        norm_sub_sq_real (weakDerivL v t) (B t)
      have hinner : ⟪weakDerivL v t, B t⟫_ℝ ≤ ‖weakDerivL v t‖ * ‖B t‖ :=
        real_inner_le_norm _ _
      have hmul := mul_le_mul_of_nonneg_left hB_norm (norm_nonneg (weakDerivL v t))
      nlinarith [sq_nonneg ‖B t‖]
    have hint_n : Integrable (fun t ↦ ‖weakDerivL v t‖ ^ 2) μ :=
      (Lp.memLp (weakDerivL v)).integrable_norm_pow two_ne_zero
    have hint_m : Integrable (fun t ↦ ‖weakDerivL v t‖ * ‖toL2L v t‖) μ :=
      (Lp.memLp (weakDerivL v)).norm.integrable_mul (Lp.memLp (toL2L v)).norm
    have hint_sub : Integrable
        (fun t ↦ ‖weakDerivL v t‖ ^ 2 - 2 * M₁ * (‖weakDerivL v t‖ * ‖toL2L v t‖)) μ :=
      hint_n.sub (hint_m.const_mul (2 * M₁))
    have hint_le := integral_mono_ae hint_sub hint_sq hpt
    rw [MeasureTheory.integral_sub hint_n (hint_m.const_mul (2 * M₁)),
      MeasureTheory.integral_const_mul, Lp.integral_norm_sq_eq_norm_sq] at hint_le
    have hcs_L2 : ∫ t, ‖weakDerivL v t‖ * ‖toL2L v t‖ ∂μ ≤ embL2Const d T * ‖v‖ ^ 2 := by
      calc ∫ t, ‖weakDerivL v t‖ * ‖toL2L v t‖ ∂μ
          ≤ ‖weakDerivL v‖ * ‖toL2L v‖ :=
            integral_norm_mul_norm_le_mul_norm (weakDerivL v) (toL2L v)
        _ ≤ ‖v‖ * (embL2Const d T * ‖v‖) :=
            mul_le_mul (norm_weakDerivL_le v) (norm_toL2L_le_embL2Const v) (norm_nonneg _)
              (norm_nonneg _)
        _ = embL2Const d T * ‖v‖ ^ 2 := by ring
    have hmul2 := mul_le_mul_of_nonneg_left hcs_L2 (show 0 ≤ 2 * M₁ by linarith)
    linarith
  rw [secondOrderVariation_def, MeasureTheory.integral_add hint_A hint_sq]
  have hnorm_v := norm_sq_eq v
  nlinarith

/-- Second-order variation lower bound (`\eqref{Eq_2nd_derivative_est_J}`) using the exact suprema
of `‖fderiv ℝ F (evalAtL t u)‖` and `‖fderiv ℝ (fderiv ℝ F) (evalAtL t u)‖` over `t ∈ [0, T]`. -/
theorem secondOrderVariation_ge {F : State d → State d} (hF : ContDiff ℝ 2 F)
    (f : StateL2 d T) (u v : EnergySpace d T) :
    ‖v‖ ^ 2 * (1 - 2 * embL2Const d T *
          sSup ((fun t : Icc (0 : ℝ) T ↦ ‖fderiv ℝ F (evalAtL t u)‖) '' Set.univ) -
        embContConst d T * embL2Const d T *
          sSup ((fun t : Icc (0 : ℝ) T ↦ ‖fderiv ℝ (fderiv ℝ F) (evalAtL t u)‖) '' Set.univ) *
          ‖residualL2 F f u‖) ≤
      secondOrderVariation F f u v := by
  have hDF : ContDiff ℝ 1 (fderiv ℝ F) := hF.fderiv_right (by norm_num)
  have hev_cont : Continuous fun t : Icc (0 : ℝ) T ↦ evalAtL t u := by
    have heq : (fun t : Icc (0 : ℝ) T ↦ evalAtL t u) = toContinuousMapL u :=
      funext fun t ↦ evalAtL_eq_toContinuousMapL_apply t u
    rw [heq]; exact (toContinuousMapL u).continuous
  have hcont1 : Continuous fun t : Icc (0 : ℝ) T ↦ ‖fderiv ℝ F (evalAtL t u)‖ :=
    (hDF.continuous.comp hev_cont).norm
  have hcont2 : Continuous fun t : Icc (0 : ℝ) T ↦ ‖fderiv ℝ (fderiv ℝ F) (evalAtL t u)‖ :=
    ((hDF.continuous_fderiv one_ne_zero).comp hev_cont).norm
  have hbdd1 : BddAbove ((fun t : Icc (0 : ℝ) T ↦ ‖fderiv ℝ F (evalAtL t u)‖) '' Set.univ) :=
    (isCompact_univ.image hcont1).bddAbove
  have hbdd2 : BddAbove
      ((fun t : Icc (0 : ℝ) T ↦ ‖fderiv ℝ (fderiv ℝ F) (evalAtL t u)‖) '' Set.univ) :=
    (isCompact_univ.image hcont2).bddAbove
  exact secondOrderVariation_ge_of_bounds hF f u v
    (fun t ↦ le_csSup hbdd1 ⟨t, Set.mem_univ t, rfl⟩)
    (fun t ↦ le_csSup hbdd2 ⟨t, Set.mem_univ t, rfl⟩)

end Variations

/-! ### 2. Grönwall Coercivity Around a Strong Solution -/

section GronwallCoercivity

variable {d : ℕ} {T : ℝ} [Fact ((0 : ℝ) < T)]

private lemma norm_intervalIntegral_stateL2_le (w : StateL2 d T) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) T) :
    ‖∫ s in (0 : ℝ)..t, w s‖ ≤ embContConst d T * ‖w‖ := by
  let u : EnergySpace d T := volterraPrimitiveLIE (WithLp.toLp 2 (w, (0 : State d)))
  have hu_norm : ‖u‖ = ‖w‖ := by
    have hsq : ‖u‖ ^ 2 = ‖w‖ ^ 2 := by
      rw [norm_sq_eq, weakDerivL_volterraPrimitiveLIE, evalLeftL_volterraPrimitiveLIE]
      change ‖w‖ ^ 2 + ‖(0 : State d)‖ ^ 2 = ‖w‖ ^ 2
      simp
    nlinarith [norm_nonneg u, norm_nonneg w]
  have hev : evalAtL ⟨t, ht⟩ u = ∫ s in (0 : ℝ)..t, w s := by
    rw [evalAtL_volterraPrimitiveLIE]; exact zero_add _
  simpa only [hev, hu_norm] using norm_evalAtL_le_embContConst ⟨t, ht⟩ u

/-- **Grönwall coercivity around a strong solution**: for `F ∈ C¹(ℝ^d, ℝ^d)`, any strong solution
`yStar` of `y' = F(y) + f`, `y(0) = g`, and any radius `α > 0`, there exists `η > 0` such that
every `y : EnergySpace d T` with `lsfemObjective F f g y < η` lies in `Metric.ball yStar α`. -/
theorem exists_pos_lsfemObjective_lt_imp_mem_ball {F : State d → State d} (hF : ContDiff ℝ 1 F)
    {f : StateL2 d T} {g : State d} {yStar : EnergySpace d T} (hy : IsStrongSolution F f g yStar)
    {α : ℝ} (hα : 0 < α) :
    ∃ η > 0, ∀ y : EnergySpace d T, lsfemObjective F f g y < η → y ∈ Metric.ball yStar α := by
  have hT : (0 : ℝ) < T := Fact.out
  let R : ℝ := embContConst d T * ‖yStar‖ + 1
  let K : Set (State d) := Metric.closedBall 0 R
  obtain ⟨L0, hL0⟩ := (isCompact_closedBall (0 : State d) R).exists_bound_of_continuousOn
    (hF.continuous_fderiv one_ne_zero).continuousOn
  let L : ℝ := max L0 0
  have hL_nn : 0 ≤ L := le_max_right _ _
  have hLip : ∀ x ∈ K, ∀ z ∈ K, ‖F x - F z‖ ≤ L * ‖x - z‖ := fun x hx z hz ↦
    (convex_closedBall (0 : State d) R).norm_image_sub_le_of_norm_fderiv_le
      (fun w _ ↦ hF.differentiable one_ne_zero w)
      (fun w hw ↦ (hL0 w hw).trans (le_max_left _ _)) hz hx
  let A0 : ℝ := 1 + embContConst d T
  have hA0_pos : 0 < A0 := by linarith [embContConst_nonneg (d := d) (T := T)]
  let C : ℝ := 2 + A0 * Real.exp (L * T) * (1 + Real.sqrt T * L)
  have hC_pos : 0 < C := by positivity
  let δ : ℝ := min (1 / 2) α / (2 * C)
  have hδ_pos : 0 < δ := by positivity
  refine ⟨δ ^ 2 / 2, by positivity, fun y hJ ↦ ?_⟩
  have hobj_lt : (1 / 2 : ℝ) * ‖residualL2 F f y‖ ^ 2 + (1 / 2 : ℝ) * ‖evalLeftL y - g‖ ^ 2 <
      δ ^ 2 / 2 := by
    rwa [lsfemObjective_def] at hJ
  have hr_le : ‖residualL2 F f y‖ ≤ δ := by
    nlinarith [sq_nonneg ‖evalLeftL y - g‖, norm_nonneg (residualL2 F f y)]
  have he0_le : ‖evalLeftL y - g‖ ≤ δ := by
    nlinarith [sq_nonneg ‖residualL2 F f y‖, norm_nonneg (evalLeftL y - g)]
  let φ : ℝ → ℝ := fun t ↦ ‖evalExt y t - evalExt yStar t‖
  have hφ_cont : Continuous φ := ((continuous_evalExt y).sub (continuous_evalExt yStar)).norm
  -- Step 1: Gronwall bound on any subinterval `[0, τ] ⊆ [0, T]` where `φ ≤ 1`.
  have hgron_sub : ∀ τ ∈ Icc (0 : ℝ) T, (∀ s ∈ Icc (0 : ℝ) τ, φ s ≤ 1) →
      ∀ t ∈ Icc (0 : ℝ) τ, φ t ≤ (A0 * δ) * Real.exp (L * T) := by
    intro τ hτ hle1
    have hstep : ∀ t ∈ Icc (0 : ℝ) τ, φ t ≤ A0 * δ + L * ∫ s in (0 : ℝ)..t, φ s := by
      intro t ht
      have htT : t ∈ Icc (0 : ℝ) T := ⟨ht.1, ht.2.trans hτ.2⟩
      have hdiff_eq : evalExt y t - evalExt yStar t =
          (evalLeftL y - g) + ∫ s in (0 : ℝ)..t, (weakDerivL y s - weakDerivL yStar s) := by
        have hiy : IntervalIntegrable (weakDerivL y) volume 0 t := by
          simpa only [coe_leftEndpoint] using
            intervalIntegrable_weakDerivL y (leftEndpoint 0 T) ⟨t, htT⟩
        have hiyS : IntervalIntegrable (weakDerivL yStar) volume 0 t := by
          simpa only [coe_leftEndpoint] using
            intervalIntegrable_weakDerivL yStar (leftEndpoint 0 T) ⟨t, htT⟩
        rw [evalExt_eq_evalLeftL_add_integral y htT, evalExt_eq_evalLeftL_add_integral yStar htT,
          (isStrongSolution_def F f g yStar).mp hy |>.1, intervalIntegral.integral_sub hiy hiyS]
        abel
      have hwd_ae :
          (fun s ↦ weakDerivL y s - weakDerivL yStar s) =ᵐ[volume.restrict (Ioo (0 : ℝ) T)]
          fun s ↦ residualL2 F f y s + (F (evalExt y s) - F (evalExt yStar s)) := by
        filter_upwards [residualL2_ae_eq hF.continuous f y,
          ((isStrongSolution_iff_ae hF.continuous f g yStar).mp hy).2] with s hres hys
        rw [hres, hys]; abel
      have hint_split : ∫ s in (0 : ℝ)..t, (weakDerivL y s - weakDerivL yStar s) =
          (∫ s in (0 : ℝ)..t, residualL2 F f y s) +
            ∫ s in (0 : ℝ)..t, (F (evalExt y s) - F (evalExt yStar s)) := by
        have hF_int : IntervalIntegrable
            (fun s ↦ F (evalExt y s) - F (evalExt yStar s)) volume 0 t :=
          ((hF.continuous.comp (continuous_evalExt y)).sub
            (hF.continuous.comp (continuous_evalExt yStar))).intervalIntegrable 0 t
        have hr_int : IntervalIntegrable (residualL2 F f y) volume 0 t := by
          have : IsFiniteMeasure (volume.restrict (Ioo (0 : ℝ) T)) := isFiniteMeasure_Ioo T
          have h1 : IntervalIntegrable (residualL2 F f y) volume 0 T :=
            (intervalIntegrable_iff_integrableOn_Ioo_of_le hT.le).2
              ((Lp.memLp (residualL2 F f y)).integrable one_le_two)
          exact h1.mono_set
            (by rw [uIcc_of_le ht.1, uIcc_of_le hT.le]; exact Icc_subset_Icc_right htT.2)
        rw [← intervalIntegral.integral_add hr_int hF_int,
          intervalIntegral.integral_of_le ht.1, intervalIntegral.integral_of_le ht.1,
          integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
        exact integral_congr_ae (ae_restrict_of_ae_restrict_of_subset (Ioo_subset_Ioo_right htT.2)
          hwd_ae)
      have hLip_int : ‖∫ s in (0 : ℝ)..t, (F (evalExt y s) - F (evalExt yStar s))‖ ≤
          L * ∫ s in (0 : ℝ)..t, φ s := by
        rw [← intervalIntegral.integral_const_mul]
        refine (intervalIntegral.norm_integral_le_integral_norm ht.1).trans ?_
        refine intervalIntegral.integral_mono_on ht.1
          (((hF.continuous.comp (continuous_evalExt y)).sub
            (hF.continuous.comp (continuous_evalExt yStar))).norm.intervalIntegrable 0 t)
          ((continuous_const.mul hφ_cont).intervalIntegrable 0 t) fun s hs ↦ ?_
        have hsτ : s ∈ Icc (0 : ℝ) τ := ⟨hs.1, hs.2.trans ht.2⟩
        have hysK : evalExt yStar s ∈ K := by
          rw [Metric.mem_closedBall, dist_zero_right]
          exact (norm_evalExt_le_embContConst yStar s).trans (by linarith)
        have hyK : evalExt y s ∈ K := by
          rw [Metric.mem_closedBall, dist_zero_right]
          calc ‖evalExt y s‖ = ‖(evalExt y s - evalExt yStar s) + evalExt yStar s‖ := by abel_nf
            _ ≤ φ s + ‖evalExt yStar s‖ := norm_add_le _ _
            _ ≤ 1 + embContConst d T * ‖yStar‖ := add_le_add (hle1 s hsτ)
                (norm_evalExt_le_embContConst yStar s)
            _ = R := by ring
        exact hLip _ hyK _ hysK
      have hr_int_le : ‖∫ s in (0 : ℝ)..t, residualL2 F f y s‖ ≤ embContConst d T * δ :=
        (norm_intervalIntegral_stateL2_le (residualL2 F f y) htT).trans
          (mul_le_mul_of_nonneg_left hr_le embContConst_nonneg)
      calc φ t = ‖(evalLeftL y - g) + ((∫ s in (0 : ℝ)..t, residualL2 F f y s) +
              ∫ s in (0 : ℝ)..t, (F (evalExt y s) - F (evalExt yStar s)))‖ := by
            dsimp only [φ]; rw [hdiff_eq, hint_split]
        _ ≤ ‖evalLeftL y - g‖ + (‖∫ s in (0 : ℝ)..t, residualL2 F f y s‖ +
              ‖∫ s in (0 : ℝ)..t, (F (evalExt y s) - F (evalExt yStar s))‖) :=
            (norm_add_le _ _).trans (add_le_add_right (norm_add_le _ _) _)
        _ ≤ δ + (embContConst d T * δ + L * ∫ s in (0 : ℝ)..t, φ s) := by linarith
        _ = A0 * δ + L * ∫ s in (0 : ℝ)..t, φ s := by dsimp only [A0]; ring
    intro t ht
    have hg := PaperLib.ProbabilityTheory.le_mul_exp_of_integrable_integral_gronwall
      (hφ_cont.intervalIntegrable 0 τ) hL_nn hstep t ht
    refine hg.trans (mul_le_mul_of_nonneg_left ?_ (mul_nonneg hA0_pos.le hδ_pos.le))
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (ht.2.trans hτ.2) hL_nn)
  -- Step 2: Barrier argument showing `φ t ≤ 1` for all `t ∈ [0, T]`.
  have hM_lt_half : A0 * δ * Real.exp (L * T) < 1 / 2 := by
    have hA_le_C : A0 * Real.exp (L * T) ≤ C := by
      dsimp only [C]
      have h1 : 0 ≤ Real.sqrt T * L := by positivity
      have h2 : 0 ≤ A0 * Real.exp (L * T) := by positivity
      nlinarith
    have hδ_le : δ ≤ (1 / 2) / (2 * C) :=
      div_le_div_of_nonneg_right (min_le_left _ _) (by positivity)
    calc A0 * δ * Real.exp (L * T) = (A0 * Real.exp (L * T)) * δ := by ring
      _ ≤ C * ((1 / 2) / (2 * C)) := mul_le_mul hA_le_C hδ_le hδ_pos.le hC_pos.le
      _ = 1 / 4 := by field_simp [hC_pos.ne']; ring
      _ < 1 / 2 := by norm_num
  have hle1_all : ∀ t ∈ Icc (0 : ℝ) T, φ t ≤ 1 := by
    by_contra hnot
    push Not at hnot
    let S : Set ℝ := Icc (0 : ℝ) T ∩ φ ⁻¹' Ici 1
    have hS_ne : S.Nonempty := by
      obtain ⟨t, ht, hgt⟩ := hnot
      exact ⟨t, ht, hgt.le⟩
    have hS_compact : IsCompact S := isCompact_Icc.inter_right (isClosed_Ici.preimage hφ_cont)
    obtain ⟨τ, ⟨hτIcc, hτ_ge1⟩, hτ_least⟩ := hS_compact.exists_isLeast hS_ne
    have hτ_ge1' : 1 ≤ φ τ := hτ_ge1
    have hφ0 : φ 0 < 1 := by
      have h0 : φ 0 = ‖evalLeftL y - g‖ := by
        dsimp only [φ]
        rw [evalExt_at_zero, evalExt_at_zero, ((isStrongSolution_def F f g yStar).mp hy).1]
      have hexp : 1 ≤ Real.exp (L * T) := Real.one_le_exp (mul_nonneg hL_nn hT.le)
      have hA1 : 1 ≤ A0 := by linarith [embContConst_nonneg (d := d) (T := T)]
      have hδ_le_M : δ ≤ A0 * δ * Real.exp (L * T) := by
        have h1 : δ ≤ A0 * δ := le_mul_of_one_le_left hδ_pos.le hA1
        exact h1.trans (le_mul_of_one_le_right (by positivity) hexp)
      linarith
    have hτ_pos : 0 < τ :=
      lt_of_le_of_ne hτIcc.1 (fun h ↦ by subst h; linarith)
    have hlt1_lt : ∀ s ∈ Ico (0 : ℝ) τ, φ s < 1 := fun s hs ↦ by
      by_contra hge
      push Not at hge
      have hsS : s ∈ S := ⟨⟨hs.1, hs.2.le.trans hτIcc.2⟩, hge⟩
      linarith [hτ_least hsS, hs.2]
    have hφτ_le1 : φ τ ≤ 1 := by
      have hmem : Ico (0 : ℝ) τ ∈ 𝓝[<] τ := Ico_mem_nhdsLT hτ_pos
      exact le_of_tendsto (hφ_cont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
        (Filter.mem_of_superset hmem fun s hs ↦ (hlt1_lt s hs).le)
    have hle1_τ : ∀ s ∈ Icc (0 : ℝ) τ, φ s ≤ 1 := fun s hs ↦ by
      rcases eq_or_lt_of_le hs.2 with rfl | hlt
      · exact hφτ_le1
      · exact (hlt1_lt s ⟨hs.1, hlt⟩).le
    have hbad := hgron_sub τ hτIcc hle1_τ τ ⟨hτIcc.1, le_rfl⟩
    linarith
  -- Step 3: Conclude `‖y - yStar‖ < α`.
  have hφ_all : ∀ t ∈ Icc (0 : ℝ) T, φ t ≤ A0 * δ * Real.exp (L * T) :=
    hgron_sub T ⟨hT.le, le_rfl⟩ hle1_all
  have hcomp_le : ‖composeL2 F y - composeL2 F yStar‖ ≤
      Real.sqrt T * L * (A0 * δ * Real.exp (L * T)) := by
    have hsq : ‖composeL2 F y - composeL2 F yStar‖ ^ 2 ≤
        T * (L * (A0 * δ * Real.exp (L * T))) ^ 2 := by
      rw [← Lp.integral_norm_sq_eq_norm_sq]
      have hae : (fun t ↦ ‖(composeL2 F y - composeL2 F yStar) t‖ ^ 2) =ᵐ[
          volume.restrict (Ioo (0 : ℝ) T)]
          fun t ↦ ‖F (evalExt y t) - F (evalExt yStar t)‖ ^ 2 := by
        filter_upwards [Lp.coeFn_sub (composeL2 F y) (composeL2 F yStar),
          composeL2_ae_eq hF.continuous y, composeL2_ae_eq hF.continuous yStar] with t hsub hy1 hy2
        rw [hsub, Pi.sub_apply, hy1, hy2]
      rw [integral_congr_ae hae]
      have hint1 : IntegrableOn (fun t ↦ ‖F (evalExt y t) - F (evalExt yStar t)‖ ^ 2)
          (Ioo (0 : ℝ) T) :=
        (((hF.continuous.comp (continuous_evalExt y)).sub
          (hF.continuous.comp (continuous_evalExt yStar))).norm.pow 2
          |>.continuousOn.integrableOn_compact isCompact_Icc).mono_set Ioo_subset_Icc_self
      calc ∫ t in Ioo (0 : ℝ) T, ‖F (evalExt y t) - F (evalExt yStar t)‖ ^ 2
          ≤ ∫ _ in Ioo (0 : ℝ) T, (L * (A0 * δ * Real.exp (L * T))) ^ 2 := by
            refine setIntegral_mono_on hint1 (integrableOn_const measure_Ioo_lt_top.ne)
              measurableSet_Ioo fun t ht ↦ ?_
            have htIcc : t ∈ Icc (0 : ℝ) T := Ioo_subset_Icc_self ht
            have hysK : evalExt yStar t ∈ K := by
              rw [Metric.mem_closedBall, dist_zero_right]
              exact (norm_evalExt_le_embContConst yStar t).trans (by linarith)
            have hyK : evalExt y t ∈ K := by
              rw [Metric.mem_closedBall, dist_zero_right]
              calc ‖evalExt y t‖ = ‖(evalExt y t - evalExt yStar t) + evalExt yStar t‖ := by
                    abel_nf
                _ ≤ φ t + ‖evalExt yStar t‖ := norm_add_le _ _
                _ ≤ 1 + embContConst d T * ‖yStar‖ := add_le_add (hle1_all t htIcc)
                    (norm_evalExt_le_embContConst yStar t)
                _ = R := by ring
            have h1 : ‖F (evalExt y t) - F (evalExt yStar t)‖ ≤
                L * (A0 * δ * Real.exp (L * T)) :=
              (hLip _ hyK _ hysK).trans (mul_le_mul_of_nonneg_left (hφ_all t htIcc) hL_nn)
            exact pow_le_pow_left₀ (norm_nonneg _) h1 2
        _ = T * (L * (A0 * δ * Real.exp (L * T))) ^ 2 := by
            rw [setIntegral_const, Real.volume_real_Ioo_of_le hT.le, sub_zero, smul_eq_mul]
    have hrhs_nn : 0 ≤ Real.sqrt T * L * (A0 * δ * Real.exp (L * T)) := by positivity
    have hsq' : (Real.sqrt T * L * (A0 * δ * Real.exp (L * T))) ^ 2 =
        T * (L * (A0 * δ * Real.exp (L * T))) ^ 2 := by
      rw [mul_pow, mul_pow, Real.sq_sqrt hT.le]; ring
    nlinarith [norm_nonneg (composeL2 F y - composeL2 F yStar)]
  have hwd_le : ‖weakDerivL (y - yStar)‖ ≤ δ + Real.sqrt T * L * (A0 * δ * Real.exp (L * T)) := by
    have heq : weakDerivL (y - yStar) = residualL2 F f y + (composeL2 F y - composeL2 F yStar) := by
      rw [map_sub, residualL2_def, ((isStrongSolution_def F f g yStar).mp hy).2]; abel
    rw [heq]
    exact (norm_add_le _ _).trans (add_le_add hr_le hcomp_le)
  have hnorm_le : ‖y - yStar‖ ≤ ‖weakDerivL (y - yStar)‖ + ‖evalLeftL (y - yStar)‖ := by
    have hsq := norm_sq_eq (y - yStar)
    nlinarith [norm_nonneg (y - yStar), norm_nonneg (weakDerivL (y - yStar)),
      norm_nonneg (evalLeftL (y - yStar))]
  have hev_eq : evalLeftL (y - yStar) = evalLeftL y - g := by
    rw [map_sub, ((isStrongSolution_def F f g yStar).mp hy).1]
  rw [Metric.mem_ball, dist_eq_norm]
  have htotal : ‖y - yStar‖ ≤ C * δ := by
    have h1 : ‖y - yStar‖ ≤ 2 * δ + Real.sqrt T * L * (A0 * δ * Real.exp (L * T)) := by
      rw [hev_eq] at hnorm_le; linarith
    have h2 : 0 ≤ A0 * δ * Real.exp (L * T) := by positivity
    have h3 : C * δ = 2 * δ + A0 * δ * Real.exp (L * T) +
        Real.sqrt T * L * (A0 * δ * Real.exp (L * T)) := by dsimp only [C]; ring
    linarith
  have hCδ : C * δ ≤ α / 2 := by
    have hδ_le : δ ≤ α / (2 * C) := div_le_div_of_nonneg_right (min_le_right _ _) (by positivity)
    calc C * δ ≤ C * (α / (2 * C)) := mul_le_mul_of_nonneg_left hδ_le hC_pos.le
      _ = α / 2 := by field_simp [hC_pos.ne']
  linarith

end GronwallCoercivity

/-! ### 3. Linear `F = 0` Problem and Orthogonal Projection Characterization -/

section LinearCase

variable {d : ℕ} {T : ℝ} [Fact ((0 : ℝ) < T)]

/-- Exact solution `\widetilde{y}_*(t) = g + ∫_0^t f(s) ds` of the linear (`F = 0`) IVP
`y' = f`, `y(0) = g` in `EnergySpace d T`. -/
def linearExactSol (f : StateL2 d T) (g : State d) : EnergySpace d T :=
  volterraPrimitiveLIE (WithLp.toLp 2 (f, g))

/-- Unfolding identity for `linearExactSol`. -/
theorem linearExactSol_def (f : StateL2 d T) (g : State d) :
    linearExactSol f g = volterraPrimitiveLIE (WithLp.toLp 2 (f, g)) := by rfl

@[simp]
theorem weakDerivL_linearExactSol (f : StateL2 d T) (g : State d) :
    weakDerivL (linearExactSol f g) = f := by
  rw [linearExactSol_def, weakDerivL_volterraPrimitiveLIE]; rfl

@[simp]
theorem evalLeftL_linearExactSol (f : StateL2 d T) (g : State d) :
    evalLeftL (linearExactSol f g) = g := by
  rw [linearExactSol_def, evalLeftL_volterraPrimitiveLIE]; rfl

@[simp]
theorem evalAtL_linearExactSol (f : StateL2 d T) (g : State d) (t : Icc (0 : ℝ) T) :
    evalAtL t (linearExactSol f g) = g + ∫ s in (0 : ℝ)..(t : ℝ), f s := by
  rw [linearExactSol_def, evalAtL_volterraPrimitiveLIE]; rfl

/-- `linearExactSol f g` is a strong solution of the `F = 0` IVP. -/
theorem isStrongSolution_linearExactSol (f : StateL2 d T) (g : State d) :
    IsStrongSolution 0 f g (linearExactSol f g) := by
  rw [isStrongSolution_def, evalLeftL_linearExactSol, weakDerivL_linearExactSol,
    composeL2_zero_field, zero_add]
  exact ⟨rfl, rfl⟩

/-- `linearExactSol f g` is the unique strong solution of the `F = 0` IVP. -/
theorem isStrongSolution_zero_iff (f : StateL2 d T) (g : State d) (y : EnergySpace d T) :
    IsStrongSolution 0 f g y ↔ y = linearExactSol f g := by
  constructor
  · intro hy
    rw [isStrongSolution_def, composeL2_zero_field, zero_add] at hy
    rw [← volterraPrimitiveLIE_energyJet y, hy.1, hy.2, linearExactSol_def]
  · rintro rfl
    exact isStrongSolution_linearExactSol f g

/-- Exact quadratic identity `J(y; 0, f, g) = (1 / 2) * ‖y - linearExactSol f g‖ ^ 2`. -/
theorem lsfemObjective_zero_eq_half_norm_sub_sq (f : StateL2 d T) (g : State d)
    (y : EnergySpace d T) :
    lsfemObjective 0 f g y = (1 / 2 : ℝ) * ‖y - linearExactSol f g‖ ^ 2 := by
  rw [lsfemObjective_def, residualL2_zero_field, norm_sq_eq, map_sub, map_sub,
    weakDerivL_linearExactSol, evalLeftL_linearExactSol]
  ring

/-- First-order variation for `F = 0` equals the energy inner product
`⟪u - linearExactSol f g, v⟫_ℝ`. -/
theorem firstOrderVariation_zero_eq_inner (f : StateL2 d T) (g : State d)
    (u v : EnergySpace d T) :
    firstOrderVariation 0 f g u v = ⟪u - linearExactSol f g, v⟫_ℝ := by
  rw [firstOrderVariation_def, residualL2_zero_field, inner_eq_integral_add, map_sub, map_sub,
    weakDerivL_linearExactSol, evalLeftL_linearExactSol]
  congr 1
  have hfz : ∀ x : State d, fderiv ℝ (0 : State d → State d) x = 0 := fun x ↦ by
    change fderiv ℝ (fun _ : State d ↦ (0 : State d)) x = 0
    exact fderiv_const_apply (0 : State d)
  refine integral_congr_ae (Filter.Eventually.of_forall fun t ↦ ?_)
  dsimp only
  rw [hfz, zero_apply, sub_zero]

/-- Orthogonal projection characterization for `F = 0`: on any closed (`CompleteSpace`) subspace
`V ⊆ EnergySpace d T`, the unique least-squares minimizer is
`V.starProjection (linearExactSol f g)`. -/
theorem isLsfemMinimizer_zero_iff_eq_starProjection (f : StateL2 d T) (g : State d)
    (V : Submodule ℝ (EnergySpace d T)) [CompleteSpace V] (y : EnergySpace d T) :
    IsLsfemMinimizer 0 f g V y ↔
      y = (V.starProjection (linearExactSol f g) : EnergySpace d T) := by
  let y0 : EnergySpace d T := linearExactSol f g
  let p : EnergySpace d T := V.starProjection y0
  have hpV : p ∈ V := V.starProjection_apply_mem y0
  have hpyth : ∀ v ∈ V, ‖v - y0‖ ^ 2 = ‖v - p‖ ^ 2 + ‖p - y0‖ ^ 2 := fun v hv ↦ by
    have horth : ⟪v - p, p - y0⟫_ℝ = 0 := by
      have hmem : y0 - p ∈ Vᗮ := V.sub_starProjection_mem_orthogonal y0
      have h1 : ⟪v - p, y0 - p⟫_ℝ = 0 := hmem (v - p) (V.sub_mem hv hpV)
      simpa only [← neg_sub y0 p, inner_neg_right, neg_eq_zero] using h1
    have hsplit : v - y0 = (v - p) + (p - y0) := by abel
    rw [hsplit, norm_add_sq_real, horth]; ring
  constructor
  · intro hy
    have hle := ((isLsfemMinimizer_def 0 f g V y).mp hy).2 p hpV
    rw [lsfemObjective_zero_eq_half_norm_sub_sq, lsfemObjective_zero_eq_half_norm_sub_sq] at hle
    have hsq : ‖y - p‖ ^ 2 ≤ 0 := by linarith [hpyth y ((isLsfemMinimizer_def 0 f g V y).mp hy).1]
    exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hsq (sq_nonneg _))))
  · rintro rfl
    rw [isLsfemMinimizer_def]
    refine ⟨hpV, fun v hv ↦ ?_⟩
    rw [lsfemObjective_zero_eq_half_norm_sub_sq, lsfemObjective_zero_eq_half_norm_sub_sq]
    linarith [hpyth v hv, sq_nonneg ‖v - p‖]

/-- Existence and uniqueness of the `F = 0` least-squares minimizer on any closed subspace `V`. -/
theorem existsUnique_isLsfemMinimizer_zero (f : StateL2 d T) (g : State d)
    (V : Submodule ℝ (EnergySpace d T)) [CompleteSpace V] :
    ∃! y : EnergySpace d T, IsLsfemMinimizer 0 f g V y := by
  refine ⟨(V.starProjection (linearExactSol f g) : EnergySpace d T),
    (isLsfemMinimizer_zero_iff_eq_starProjection f g V _).mpr rfl, fun y hy ↦ ?_⟩
  exact (isLsfemMinimizer_zero_iff_eq_starProjection f g V y).mp hy

end LinearCase

end Papers.arxiv_2109_15133

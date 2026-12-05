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

public import PaperLib.Analysis.BoundedVariation.Polygonal.Basic
public import PaperLib.NumericalAnalysis.FiniteElement.IntervalEnergy.Basic
public import PaperLib.NumericalAnalysis.FiniteElement.IntervalEnergy.PiecewiseLinear
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Invertible
public import Papers.arxiv_2109_15133.AuxiliaryEstimates
public import Papers.arxiv_2109_15133.ErrorEstimates
public import Papers.arxiv_2109_15133.Formulation
public import Papers.arxiv_2109_15133.OperatorForm
public import Papers.arxiv_2109_15133.OperatorSmoothness
public import Papers.arxiv_2109_15133.Variations

import PaperLib.NumericalAnalysis.FiniteElement.NonsingularApprox
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Normed.Operator.Compact.Basic
import Mathlib.Topology.ContinuousMap.Compact
import TauCeti.MeasureTheory.Function.Lp.Norm
import TauCeti.MeasureTheory.Integral.Bochner.CauchySchwarz

/-!
# Convergence of LSFEM Solutions and Unconditional Optimal `L²` Error Estimates

This module completes the proof of Theorem `\label{Thm_convergence}` (Section 2.2 and Appendix A)
and combines it with Section 3 (`ErrorEstimates.lean`) to establish the unconditional optimal
`O(h²)` `L²` error estimate Theorem `\label{Thm_errest}` for piecewise linear (`P₁`) least-squares
finite element approximations of first-order nonlinear ODE systems on `[0, T]`, all proved under
standard Lean axioms.

## Main declarations

* Condition `(C1)` nonsingularity estimates: `norm_evalLeftL_opT_fderiv_opG_sq_le`,
  `norm_weakDerivL_opT_fderiv_opG_sq_le`, `norm_opT_fderiv_opG_sq_le`,
  `norm_opT_comp_fderiv_opG_lt_one`, `isInvertible_id_add_opT_comp_fderiv_opG`.
* Conditions `(C4)` and `(C5)` operator convergence: `tendsto_opT_sub_opTh_apply`,
  `tendsto_opNorm_opT_sub_opTh_comp_embZY`.
* Step 2 second-variation coercivity and strict convexity on a ball:
  `tendsto_toContinuousMapL_of_tendsto`, `tendsto_sup_norm_fderiv_evalAtL`,
  `tendsto_norm_residualL2_zero`, `exists_pos_secondOrderVariation_ge_on_ball`,
  `lsfemObjective_add_quadratic_le_of_firstOrderVariation_eq_zero`.
* Main convergence theorem: `lsfem_convergence_of_subspaces`,
  `lsfem_convergence_p1_mesh`, `tendsto_lsfem_p1_of_tendsto_mesh`.
* Unconditional combined optimal `L²` error estimate:
  `optimal_lsfem_error_estimate_combined`, `optimal_lsfem_error_estimate_of_ac_combined`.

## Source correspondence

`lsfem_arXiv.tex` (`arXiv:2109.15133v1`):
* Section 2.2 (`\label{Sect_theory_conv}`, lines 326–348): subspace projection hypothesis and
  Theorem `\label{Thm_convergence}`.
* Section 3 (`\label{Sect_theory_err_estimates}`, lines 358–408): Assumptions `(A1)` and `(A2)`
  and unconditional Theorem `\label{Thm_errest}`.
* Appendix A (`\label{Sect_conv_thm_proof}`, lines 1001–1128): nonsingular condition, Conditions
  `(C1)`–`(C5)`, and Step 2 second-order
  optimality verification.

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

private lemma bddAbove_norm_fderiv_evalAtL {d : ℕ} {T : ℝ} [Fact ((0 : ℝ) < T)]
    {F : State d → State d} (hF : ContDiff ℝ 1 F) (u : EnergySpace d T) :
    BddAbove ((fun t : Icc (0 : ℝ) T ↦ ‖fderiv ℝ F (evalAtL t u)‖) '' Set.univ) := by
  have hev : Continuous fun t : Icc (0 : ℝ) T ↦ evalAtL t u := by
    have heq : (fun t : Icc (0 : ℝ) T ↦ evalAtL t u) = toContinuousMapL u :=
      funext fun t ↦ evalAtL_eq_toContinuousMapL_apply t u
    rw [heq]
    exact (toContinuousMapL u).continuous
  exact (isCompact_univ.image ((hF.continuous_fderiv one_ne_zero).comp hev).norm).bddAbove

private lemma norm_fderiv_evalAtL_le_sSup {d : ℕ} {T : ℝ} [Fact ((0 : ℝ) < T)]
    {F : State d → State d} (hF : ContDiff ℝ 1 F) (u : EnergySpace d T) (t : Icc (0 : ℝ) T) :
    ‖fderiv ℝ F (evalAtL t u)‖ ≤
      sSup ((fun s : Icc (0 : ℝ) T ↦ ‖fderiv ℝ F (evalAtL s u)‖) '' Set.univ) :=
  le_csSup (bddAbove_norm_fderiv_evalAtL hF u) ⟨t, Set.mem_univ t, rfl⟩

private lemma sSup_norm_fderiv_evalAtL_nonneg {d : ℕ} {T : ℝ} [Fact ((0 : ℝ) < T)]
    {F : State d → State d} (hF : ContDiff ℝ 1 F) (u : EnergySpace d T) :
    0 ≤ sSup ((fun s : Icc (0 : ℝ) T ↦ ‖fderiv ℝ F (evalAtL s u)‖) '' Set.univ) :=
  (norm_nonneg _).trans (norm_fderiv_evalAtL_le_sSup hF u (leftEndpoint 0 T))

private lemma sq_norm_integral_Ioo_le {d : ℕ} {T : ℝ}
    {q : StateL2 d T} {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ T) :
    ‖∫ s in a..b, q s‖ ^ 2 ≤ (b - a) * ∫ s in Ioo (0 : ℝ) T, ‖q s‖ ^ 2 := by
  have : IsFiniteMeasure (volume.restrict (Ioo (0 : ℝ) T)) := isFiniteMeasure_Ioo T
  have hsub : Ioo a b ⊆ Ioo (0 : ℝ) T := Ioo_subset_Ioo ha hb
  have hq_mem : MemLp q 2 (volume.restrict (Ioo a b)) := (Lp.memLp q).mono_measure
    (Measure.restrict_mono hsub le_rfl)
  have hcs := TauCeti.sq_integral_mul_le_integral_sq_mul_integral_sq
    (μ := volume.restrict (Ioo a b)) (f := fun _ ↦ (1 : ℝ)) (g := fun s ↦ ‖q s‖)
    (memLp_const (1 : ℝ)) hq_mem.norm
  have h1 : ∫ _ in Ioo a b, (1 : ℝ) ^ 2 = b - a := by
    rw [setIntegral_const, Real.volume_real_Ioo_of_le hab, smul_eq_mul]; norm_num
  simp only [one_mul, h1] at hcs
  have hnorm : ‖∫ s in a..b, q s‖ ≤ ∫ s in Ioo a b, ‖q s‖ := by
    rw [intervalIntegral.integral_of_le hab, integral_Ioc_eq_integral_Ioo]
    exact MeasureTheory.norm_integral_le_integral_norm _
  have hmono : ∫ s in Ioo a b, ‖q s‖ ^ 2 ≤ ∫ s in Ioo (0 : ℝ) T, ‖q s‖ ^ 2 :=
    setIntegral_mono_set ((Lp.memLp q).integrable_norm_pow two_ne_zero)
      (Filter.Eventually.of_forall fun _ ↦ sq_nonneg _)
      (Filter.Eventually.of_forall hsub)
  calc ‖∫ s in a..b, q s‖ ^ 2
      ≤ (∫ s in Ioo a b, ‖q s‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hnorm 2
    _ ≤ (b - a) * ∫ s in Ioo a b, ‖q s‖ ^ 2 := hcs
    _ ≤ (b - a) * ∫ s in Ioo (0 : ℝ) T, ‖q s‖ ^ 2 :=
        mul_le_mul_of_nonneg_left hmono (sub_nonneg.mpr hab)

end PrivateHelpers

/-! ### 1. Condition `(C1)` Nonsingularity Estimates -/

section ConditionC1

variable {d : ℕ} {T : ℝ} [Fact ((0 : ℝ) < T)]

private lemma norm_sq_adjLinResid_le {F : State d → State d} (hF : ContDiff ℝ 1 F)
    {yStar : EnergySpace d T} {M₀ : ℝ}
    (hM₀ : ∀ t : Icc (0 : ℝ) T, ‖fderiv ℝ F (evalAtL t yStar)‖ ≤ M₀) (v : EnergySpace d T) :
    ‖mulContOpL2 d T (adjJacobianCont F hF yStar) (linResidCLM F hF yStar v)‖ ^ 2 ≤
      2 * M₀ ^ 2 * (‖weakDerivL v‖ ^ 2 + M₀ ^ 2 * ‖toL2L v‖ ^ 2) := by
  let μ : Measure ℝ := volume.restrict (Ioo (0 : ℝ) T)
  let q : StateL2 d T :=
    mulContOpL2 d T (adjJacobianCont F hF yStar) (linResidCLM F hF yStar v)
  rw [← Lp.integral_norm_sq_eq_norm_sq]
  have hae : (fun t ↦ ‖q t‖ ^ 2) ≤ᵐ[μ]
      fun t ↦ 2 * M₀ ^ 2 * (‖weakDerivL v t‖ ^ 2 + M₀ ^ 2 * ‖toL2L v t‖ ^ 2) := by
    filter_upwards [mulContOpL2_ae_eq (adjJacobianCont F hF yStar) (linResidCLM F hF yStar v),
      Lp.coeFn_sub (weakDerivL v) (jacL2CLM F hF yStar v),
      jacL2CLM_ae_eq hF yStar v, toL2L_ae_eq_evalExt v, ae_restrict_mem measurableSet_Ioo]
      with t hq hsub hjac hv htIoo
    have htIcc : t ∈ Icc (0 : ℝ) T := Ioo_subset_Icc_self htIoo
    have hDF_le : ‖fderiv ℝ F (evalExt yStar t)‖ ≤ M₀ := by
      rw [evalExt_of_mem yStar htIcc]; exact hM₀ ⟨t, htIcc⟩
    have hadj_le : ‖(adjJacobianCont F hF yStar) ⟨t, htIcc⟩‖ ≤ M₀ := by
      rw [adjJacobianCont_apply, LinearIsometryEquiv.norm_map, ← evalAtL_eq_toContinuousMapL_apply]
      exact hM₀ ⟨t, htIcc⟩
    have hq_t :
        q t = (adjJacobianCont F hF yStar)
          (Set.projIcc (0 : ℝ) T (Fact.out : (0 : ℝ) < T).le t)
          (weakDerivL v t - fderiv ℝ F (evalExt yStar t) (evalExt v t)) := by
      rw [hq, linResidCLM_apply, hsub, Pi.sub_apply, hjac]
    rw [hq_t, Set.projIcc_of_mem (Fact.out : (0 : ℝ) < T).le htIcc]
    have h1 : ‖(adjJacobianCont F hF yStar) ⟨t, htIcc⟩
        (weakDerivL v t - fderiv ℝ F (evalExt yStar t) (evalExt v t))‖ ≤
        M₀ * ‖weakDerivL v t - fderiv ℝ F (evalExt yStar t) (evalExt v t)‖ :=
      (ContinuousLinearMap.le_opNorm _ _).trans
        (mul_le_mul_of_nonneg_right hadj_le (norm_nonneg _))
    have h2 : ‖weakDerivL v t - fderiv ℝ F (evalExt yStar t) (evalExt v t)‖ ≤
        ‖weakDerivL v t‖ + M₀ * ‖toL2L v t‖ := by
      calc ‖weakDerivL v t - fderiv ℝ F (evalExt yStar t) (evalExt v t)‖
          ≤ ‖weakDerivL v t‖ + ‖fderiv ℝ F (evalExt yStar t) (evalExt v t)‖ := norm_sub_le _ _
        _ ≤ ‖weakDerivL v t‖ + M₀ * ‖evalExt v t‖ := by
            gcongr
            exact (ContinuousLinearMap.le_opNorm _ _).trans
              (mul_le_mul_of_nonneg_right hDF_le (norm_nonneg _))
        _ = ‖weakDerivL v t‖ + M₀ * ‖toL2L v t‖ := by rw [hv]
    have hsq1 := pow_le_pow_left₀ (norm_nonneg _) h1 2
    have hsq2 := pow_le_pow_left₀ (norm_nonneg _) h2 2
    have hab : (‖weakDerivL v t‖ + M₀ * ‖toL2L v t‖) ^ 2 ≤
        2 * (‖weakDerivL v t‖ ^ 2 + M₀ ^ 2 * ‖toL2L v t‖ ^ 2) := by
      nlinarith [sq_nonneg (‖weakDerivL v t‖ - M₀ * ‖toL2L v t‖)]
    calc ‖(adjJacobianCont F hF yStar) ⟨t, htIcc⟩
            (weakDerivL v t - fderiv ℝ F (evalExt yStar t) (evalExt v t))‖ ^ 2
        ≤ (M₀ * ‖weakDerivL v t - fderiv ℝ F (evalExt yStar t) (evalExt v t)‖) ^ 2 := hsq1
      _ = M₀ ^ 2 * ‖weakDerivL v t - fderiv ℝ F (evalExt yStar t) (evalExt v t)‖ ^ 2 := by ring
      _ ≤ M₀ ^ 2 * (2 * (‖weakDerivL v t‖ ^ 2 + M₀ ^ 2 * ‖toL2L v t‖ ^ 2)) :=
          mul_le_mul_of_nonneg_left (hsq2.trans hab) (sq_nonneg _)
      _ = 2 * M₀ ^ 2 * (‖weakDerivL v t‖ ^ 2 + M₀ ^ 2 * ‖toL2L v t‖ ^ 2) := by ring
  have hint_lhs : Integrable (fun t ↦ ‖q t‖ ^ 2) μ :=
    (Lp.memLp q).integrable_norm_pow two_ne_zero
  have hint_v' : Integrable (fun t ↦ ‖weakDerivL v t‖ ^ 2) μ :=
    (Lp.memLp (weakDerivL v)).integrable_norm_pow two_ne_zero
  have hint_v : Integrable (fun t ↦ ‖toL2L v t‖ ^ 2) μ :=
    (Lp.memLp (toL2L v)).integrable_norm_pow two_ne_zero
  have hint_rhs : Integrable
      (fun t ↦ 2 * M₀ ^ 2 * (‖weakDerivL v t‖ ^ 2 + M₀ ^ 2 * ‖toL2L v t‖ ^ 2)) μ :=
    (hint_v'.add (hint_v.const_mul (M₀ ^ 2))).const_mul (2 * M₀ ^ 2)
  calc ∫ t, ‖q t‖ ^ 2 ∂μ
      ≤ ∫ t, 2 * M₀ ^ 2 * (‖weakDerivL v t‖ ^ 2 + M₀ ^ 2 * ‖toL2L v t‖ ^ 2) ∂μ :=
        integral_mono_ae hint_lhs hint_rhs hae
    _ = 2 * M₀ ^ 2 * (‖weakDerivL v‖ ^ 2 + M₀ ^ 2 * ‖toL2L v‖ ^ 2) := by
        rw [MeasureTheory.integral_const_mul, integral_add hint_v' (hint_v.const_mul _),
          MeasureTheory.integral_const_mul, Lp.integral_norm_sq_eq_norm_sq,
          Lp.integral_norm_sq_eq_norm_sq]

/-- First estimate (`\eqref{Eq_est_TGV1}`) for `w = opT (D opG(y_*) v)`:
`‖w(0)‖² ≤ 2 T M (‖v'‖²_{L²} + M ‖v‖²_{L²}) ≤ 2 T M (1 + C̃² M) ‖v‖²`. -/
theorem norm_evalLeftL_opT_fderiv_opG_sq_le {F : State d → State d} (hF : ContDiff ℝ 2 F)
    {f : StateL2 d T} {g : State d} {yStar : EnergySpace d T} (hy : IsStrongSolution F f g yStar)
    {M₀ : ℝ} (hM₀ : ∀ t : Icc (0 : ℝ) T, ‖fderiv ℝ F (evalAtL t yStar)‖ ≤ M₀)
    (v : EnergySpace d T) :
    ‖evalLeftL (opT d T (fderiv ℝ (opG (d := d) (T := T) F f g) yStar v))‖ ^ 2 ≤
      2 * T * M₀ ^ 2 * (1 + embL2Const d T ^ 2 * M₀ ^ 2) * ‖v‖ ^ 2 := by
  have hT : (0 : ℝ) < T := Fact.out
  have hF1 : ContDiff ℝ 1 F := hF.of_le (by norm_num)
  let q : StateL2 d T :=
    mulContOpL2 d T (adjJacobianCont F hF1 yStar) (linResidCLM F hF1 yStar v)
  rw [evalLeftL_opT_fderiv_opG_of_isStrongSolution hF hy v, norm_neg, evalLeftL_tailIntegralCLM]
  have hcs : ‖∫ s in (0 : ℝ)..T, q s‖ ^ 2 ≤ T * ‖q‖ ^ 2 := by
    have h1 := sq_norm_integral_Ioo_le (q := q) le_rfl hT.le le_rfl
    rwa [sub_zero, Lp.integral_norm_sq_eq_norm_sq] at h1
  have hq_sq := norm_sq_adjLinResid_le hF1 hM₀ v
  have hv'_sq : ‖weakDerivL v‖ ^ 2 ≤ ‖v‖ ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) (norm_weakDerivL_le v) 2
  have hv_sq : ‖toL2L v‖ ^ 2 ≤ embL2Const d T ^ 2 * ‖v‖ ^ 2 := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (norm_toL2L_le_embL2Const v) 2
  calc ‖∫ s in (0 : ℝ)..T, q s‖ ^ 2
      ≤ T * ‖q‖ ^ 2 := hcs
    _ ≤ T * (2 * M₀ ^ 2 * (‖weakDerivL v‖ ^ 2 + M₀ ^ 2 * ‖toL2L v‖ ^ 2)) :=
        mul_le_mul_of_nonneg_left hq_sq hT.le
    _ ≤ T * (2 * M₀ ^ 2 * (‖v‖ ^ 2 + M₀ ^ 2 * (embL2Const d T ^ 2 * ‖v‖ ^ 2))) := by
        have hM2 : 0 ≤ M₀ ^ 2 := sq_nonneg M₀
        have h1 : ‖weakDerivL v‖ ^ 2 + M₀ ^ 2 * ‖toL2L v‖ ^ 2 ≤
            ‖v‖ ^ 2 + M₀ ^ 2 * (embL2Const d T ^ 2 * ‖v‖ ^ 2) :=
          add_le_add hv'_sq (mul_le_mul_of_nonneg_left hv_sq hM2)
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h1 (by positivity)) hT.le
    _ = 2 * T * M₀ ^ 2 * (1 + embL2Const d T ^ 2 * M₀ ^ 2) * ‖v‖ ^ 2 := by ring

/-- Second estimate (`\eqref{Eq_est_TGV2}`) for `w = opT (D opG(y_*) v)`:
`‖w'‖²_{L²} ≤ M (2 C̃² + 4 T² + 4 T² C̃² M) ‖v‖²`. -/
theorem norm_weakDerivL_opT_fderiv_opG_sq_le {F : State d → State d} (hF : ContDiff ℝ 2 F)
    {f : StateL2 d T} {g : State d} {yStar : EnergySpace d T} (hy : IsStrongSolution F f g yStar)
    {M₀ : ℝ} (hM₀ : ∀ t : Icc (0 : ℝ) T, ‖fderiv ℝ F (evalAtL t yStar)‖ ≤ M₀)
    (v : EnergySpace d T) :
    ‖weakDerivL (opT d T (fderiv ℝ (opG (d := d) (T := T) F f g) yStar v))‖ ^ 2 ≤
      M₀ ^ 2 * (2 * embL2Const d T ^ 2 + 4 * T ^ 2 +
        4 * T ^ 2 * embL2Const d T ^ 2 * M₀ ^ 2) * ‖v‖ ^ 2 := by
  have hT : (0 : ℝ) < T := Fact.out
  have hF1 : ContDiff ℝ 1 F := hF.of_le (by norm_num)
  let μ : Measure ℝ := volume.restrict (Ioo (0 : ℝ) T)
  let jv : StateL2 d T := jacL2CLM F hF1 yStar v
  let q : StateL2 d T :=
    mulContOpL2 d T (adjJacobianCont F hF1 yStar) (linResidCLM F hF1 yStar v)
  let ψ : StateL2 d T := toL2L (tailIntegralCLM d T q)
  rw [weakDerivL_opT_fderiv_opG_of_isStrongSolution hF hy v]
  have htri : ‖-jv - ψ‖ ^ 2 ≤ 2 * ‖jv‖ ^ 2 + 2 * ‖ψ‖ ^ 2 := by
    have h1 : ‖-jv - ψ‖ ≤ ‖jv‖ + ‖ψ‖ := by
      calc ‖-jv - ψ‖ = ‖-(jv + ψ)‖ := by rw [show -jv - ψ = -(jv + ψ) by abel]
        _ = ‖jv + ψ‖ := norm_neg _
        _ ≤ ‖jv‖ + ‖ψ‖ := norm_add_le _ _
    have hsq := pow_le_pow_left₀ (norm_nonneg _) h1 2
    nlinarith [sq_nonneg (‖jv‖ - ‖ψ‖)]
  have hjv_sq : ‖jv‖ ^ 2 ≤ M₀ ^ 2 * embL2Const d T ^ 2 * ‖v‖ ^ 2 := by
    rw [← Lp.integral_norm_sq_eq_norm_sq]
    have hae : (fun t ↦ ‖jv t‖ ^ 2) ≤ᵐ[μ] fun t ↦ M₀ ^ 2 * ‖toL2L v t‖ ^ 2 := by
      filter_upwards [jacL2CLM_ae_eq hF1 yStar v, toL2L_ae_eq_evalExt v,
        ae_restrict_mem measurableSet_Ioo] with t hj hv htIoo
      have htIcc : t ∈ Icc (0 : ℝ) T := Ioo_subset_Icc_self htIoo
      rw [hj]
      have hDF : ‖fderiv ℝ F (evalExt yStar t)‖ ≤ M₀ := by
        rw [evalExt_of_mem yStar htIcc]; exact hM₀ ⟨t, htIcc⟩
      have hle : ‖fderiv ℝ F (evalExt yStar t) (evalExt v t)‖ ≤ M₀ * ‖toL2L v t‖ := by
        rw [hv]
        exact (ContinuousLinearMap.le_opNorm _ _).trans
          (mul_le_mul_of_nonneg_right hDF (norm_nonneg _))
      have hsq := pow_le_pow_left₀ (norm_nonneg _) hle 2
      simpa only [mul_pow] using hsq
    calc ∫ t, ‖jv t‖ ^ 2 ∂μ
        ≤ ∫ t, M₀ ^ 2 * ‖toL2L v t‖ ^ 2 ∂μ :=
          integral_mono_ae ((Lp.memLp jv).integrable_norm_pow two_ne_zero)
            (((Lp.memLp (toL2L v)).integrable_norm_pow two_ne_zero).const_mul _) hae
      _ = M₀ ^ 2 * ‖toL2L v‖ ^ 2 := by
          rw [MeasureTheory.integral_const_mul, Lp.integral_norm_sq_eq_norm_sq]
      _ ≤ M₀ ^ 2 * (embL2Const d T * ‖v‖) ^ 2 :=
          mul_le_mul_of_nonneg_left
            (pow_le_pow_left₀ (norm_nonneg _) (norm_toL2L_le_embL2Const v) 2) (sq_nonneg _)
      _ = M₀ ^ 2 * embL2Const d T ^ 2 * ‖v‖ ^ 2 := by ring
  have hψ_sq : ‖ψ‖ ^ 2 ≤ T ^ 2 * ‖q‖ ^ 2 := by
    rw [← Lp.integral_norm_sq_eq_norm_sq]
    have hae : (fun t ↦ ‖ψ t‖ ^ 2) ≤ᵐ[μ] fun _ ↦ T * ‖q‖ ^ 2 := by
      filter_upwards [toL2L_tailIntegralCLM_ae_eq q, ae_restrict_mem measurableSet_Ioo]
        with t hψt htIoo
      rw [hψt]
      have h1 := sq_norm_integral_Ioo_le (q := q) htIoo.1.le htIoo.2.le le_rfl
      rw [Lp.integral_norm_sq_eq_norm_sq] at h1
      exact h1.trans (mul_le_mul_of_nonneg_right (by linarith [htIoo.1]) (sq_nonneg _))
    calc ∫ t, ‖ψ t‖ ^ 2 ∂μ
        ≤ ∫ _ in Ioo (0 : ℝ) T, T * ‖q‖ ^ 2 :=
          integral_mono_ae ((Lp.memLp ψ).integrable_norm_pow two_ne_zero)
            (integrableOn_const measure_Ioo_lt_top.ne) hae
      _ = T ^ 2 * ‖q‖ ^ 2 := by
          rw [setIntegral_const, Real.volume_real_Ioo_of_le hT.le, sub_zero, smul_eq_mul]; ring
  have hq_sq := norm_sq_adjLinResid_le hF1 hM₀ v
  have hv'_sq : ‖weakDerivL v‖ ^ 2 ≤ ‖v‖ ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) (norm_weakDerivL_le v) 2
  have hv_sq : ‖toL2L v‖ ^ 2 ≤ embL2Const d T ^ 2 * ‖v‖ ^ 2 := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (norm_toL2L_le_embL2Const v) 2
  have hq_le : ‖q‖ ^ 2 ≤ 2 * M₀ ^ 2 * (1 + embL2Const d T ^ 2 * M₀ ^ 2) * ‖v‖ ^ 2 := by
    have hM2 : 0 ≤ M₀ ^ 2 := sq_nonneg M₀
    calc ‖q‖ ^ 2 ≤ 2 * M₀ ^ 2 * (‖weakDerivL v‖ ^ 2 + M₀ ^ 2 * ‖toL2L v‖ ^ 2) := hq_sq
      _ ≤ 2 * M₀ ^ 2 * (‖v‖ ^ 2 + M₀ ^ 2 * (embL2Const d T ^ 2 * ‖v‖ ^ 2)) :=
          mul_le_mul_of_nonneg_left
            (add_le_add hv'_sq (mul_le_mul_of_nonneg_left hv_sq hM2)) (by positivity)
      _ = 2 * M₀ ^ 2 * (1 + embL2Const d T ^ 2 * M₀ ^ 2) * ‖v‖ ^ 2 := by ring
  have hψ_le : ‖ψ‖ ^ 2 ≤ T ^ 2 * (2 * M₀ ^ 2 * (1 + embL2Const d T ^ 2 * M₀ ^ 2) * ‖v‖ ^ 2) :=
    hψ_sq.trans (mul_le_mul_of_nonneg_left hq_le (sq_nonneg T))
  calc ‖-jv - ψ‖ ^ 2
      ≤ 2 * ‖jv‖ ^ 2 + 2 * ‖ψ‖ ^ 2 := htri
    _ ≤ 2 * (M₀ ^ 2 * embL2Const d T ^ 2 * ‖v‖ ^ 2) +
          2 * (T ^ 2 * (2 * M₀ ^ 2 * (1 + embL2Const d T ^ 2 * M₀ ^ 2) * ‖v‖ ^ 2)) :=
        add_le_add (mul_le_mul_of_nonneg_left hjv_sq zero_le_two)
          (mul_le_mul_of_nonneg_left hψ_le zero_le_two)
    _ = M₀ ^ 2 * (2 * embL2Const d T ^ 2 + 4 * T ^ 2 +
          4 * T ^ 2 * embL2Const d T ^ 2 * M₀ ^ 2) * ‖v‖ ^ 2 := by ring

/-- Combined energy-norm bound (Appendix A, line 1058) for `w = opT (D opG(y_*) v)`:
`‖w‖² ≤ 2 M (2 T² + T + C̃² + T C̃² (1 + 2 T) M) ‖v‖²`. -/
theorem norm_opT_fderiv_opG_sq_le {F : State d → State d} (hF : ContDiff ℝ 2 F)
    {f : StateL2 d T} {g : State d} {yStar : EnergySpace d T} (hy : IsStrongSolution F f g yStar)
    {M₀ : ℝ} (hM₀ : ∀ t : Icc (0 : ℝ) T, ‖fderiv ℝ F (evalAtL t yStar)‖ ≤ M₀)
    (v : EnergySpace d T) :
    ‖opT d T (fderiv ℝ (opG (d := d) (T := T) F f g) yStar v)‖ ^ 2 ≤
      2 * M₀ ^ 2 * (2 * T ^ 2 + T + embL2Const d T ^ 2 +
        T * embL2Const d T ^ 2 * (1 + 2 * T) * M₀ ^ 2) * ‖v‖ ^ 2 := by
  rw [norm_sq_eq]
  have h1 := norm_evalLeftL_opT_fderiv_opG_sq_le hF hy hM₀ v
  have h2 := norm_weakDerivL_opT_fderiv_opG_sq_le hF hy hM₀ v
  linarith

/-- Quadratic smallness inequality (`\eqref{eq_M_cond}`): for `0 ≤ M < smallnessThresholdSq d T`,
`2 M (2 T² + T + C̃² + T C̃² (1 + 2 T) M) < 1`. -/
private theorem smallness_quadratic_lt_one (d : ℕ) (T : ℝ) [Fact ((0 : ℝ) < T)] {M : ℝ}
    (hM_nn : 0 ≤ M) (hM_lt : M < smallnessThresholdSq d T) :
    2 * M * (2 * T ^ 2 + T + embL2Const d T ^ 2 +
      T * embL2Const d T ^ 2 * (1 + 2 * T) * M) < 1 := by
  have hT : (0 : ℝ) < T := Fact.out
  let A : ℝ := 2 * T ^ 2 + T + embL2Const d T ^ 2
  let B : ℝ := 2 * T * embL2Const d T ^ 2 * (1 + 2 * T)
  have hA_pos : 0 < A := by dsimp only [A]; positivity
  have hB_nn : 0 ≤ B := by dsimp only [B]; positivity
  let r : ℝ := smallnessThresholdSq d T
  have hr_pos : 0 < r := smallnessThresholdSq_pos d T
  have hden_pos : 0 < A + Real.sqrt (A ^ 2 + B) := by
    have := Real.sqrt_nonneg (A ^ 2 + B); linarith
  have hden_mul : (A + Real.sqrt (A ^ 2 + B)) * r = 1 := by
    dsimp only [r, A, B]
    rw [smallnessThresholdSq_def]
    exact mul_one_div_cancel hden_pos.ne'
  have hsqrt_eq : Real.sqrt (A ^ 2 + B) * r = 1 - A * r := by linarith
  have hquad_r : B * r ^ 2 + 2 * A * r = 1 := by
    have hsq : (Real.sqrt (A ^ 2 + B) * r) ^ 2 = (1 - A * r) ^ 2 := by rw [hsqrt_eq]
    rw [mul_pow, Real.sq_sqrt (by positivity)] at hsq
    linarith
  have hM_sq_le : M ^ 2 ≤ r ^ 2 := pow_le_pow_left₀ hM_nn hM_lt.le 2
  have hBM : B * M ^ 2 ≤ B * r ^ 2 := mul_le_mul_of_nonneg_left hM_sq_le hB_nn
  have hAM : 2 * A * M < 2 * A * r := mul_lt_mul_of_pos_left hM_lt (by linarith)
  have hrew : 2 * M * (2 * T ^ 2 + T + embL2Const d T ^ 2 +
      T * embL2Const d T ^ 2 * (1 + 2 * T) * M) = B * M ^ 2 + 2 * A * M := by
    dsimp only [A, B]; ring
  linarith

/-- Contraction bound (`\eqref{Eq_cond_C1_equiv}`): under the smallness condition
`\eqref{eq_M_cond_recall}` on `‖DF(y_*(t))‖`, the operator norm
`‖(opT d T).comp (fderiv ℝ (opG F f g) yStar)‖` is strictly less than `1`. -/
theorem norm_opT_comp_fderiv_opG_lt_one {F : State d → State d} (hF : ContDiff ℝ 2 F)
    {f : StateL2 d T} {g : State d} {yStar : EnergySpace d T} (hy : IsStrongSolution F f g yStar)
    (hDF : sSup ((fun t : Icc (0 : ℝ) T ↦ ‖fderiv ℝ F (evalAtL t yStar)‖) '' Set.univ) <
      smallnessThreshold d T) :
    ‖(opT d T).comp (fderiv ℝ (opG (d := d) (T := T) F f g) yStar)‖ < 1 := by
  have hF1 : ContDiff ℝ 1 F := hF.of_le (by norm_num)
  let M₀ : ℝ := sSup ((fun t : Icc (0 : ℝ) T ↦ ‖fderiv ℝ F (evalAtL t yStar)‖) '' Set.univ)
  have hM₀_nn : 0 ≤ M₀ := sSup_norm_fderiv_evalAtL_nonneg hF1 yStar
  have hM_sq_lt : M₀ ^ 2 < smallnessThresholdSq d T := by
    have h1 := pow_lt_pow_left₀ hDF hM₀_nn two_ne_zero
    rwa [smallnessThreshold_def, Real.sq_sqrt (smallnessThresholdSq_pos d T).le] at h1
  let κsq : ℝ := 2 * M₀ ^ 2 * (2 * T ^ 2 + T + embL2Const d T ^ 2 +
    T * embL2Const d T ^ 2 * (1 + 2 * T) * M₀ ^ 2)
  have hκsq_nn : 0 ≤ κsq := by
    have hT : (0 : ℝ) < T := Fact.out
    have hc : 0 ≤ embL2Const d T := embL2Const_nonneg
    dsimp only [κsq]
    positivity
  have hκsq_lt : κsq < 1 := smallness_quadratic_lt_one d T (sq_nonneg M₀) hM_sq_lt
  have hκ_lt : Real.sqrt κsq < 1 := by
    rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt hκsq_nn hκsq_lt
  have hop_le : ‖(opT d T).comp (fderiv ℝ (opG (d := d) (T := T) F f g) yStar)‖ ≤
      Real.sqrt κsq := by
    refine ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _) fun v ↦ ?_
    rw [ContinuousLinearMap.comp_apply]
    have hsq := norm_opT_fderiv_opG_sq_le hF hy (norm_fderiv_evalAtL_le_sSup hF1 yStar) v
    have hrew : (Real.sqrt κsq * ‖v‖) ^ 2 = κsq * ‖v‖ ^ 2 := by
      rw [mul_pow, Real.sq_sqrt hκsq_nn]
    nlinarith [norm_nonneg (opT d T (fderiv ℝ (opG (d := d) (T := T) F f g) yStar v)),
      mul_nonneg (Real.sqrt_nonneg κsq) (norm_nonneg v)]
  exact hop_le.trans_lt hκ_lt

/-- **Condition `(C1)` (`\eqref{Eq_nonsingular_assumption}`).** Under the smallness assumption
`\eqref{eq_M_cond_recall}`, `yStar` is a nonsingular solution of `u + opT (opG u) = 0`:
`id + (opT d T).comp (fderiv ℝ (opG F f g) yStar)` is invertible as a continuous linear map. -/
theorem isInvertible_id_add_opT_comp_fderiv_opG {F : State d → State d} (hF : ContDiff ℝ 2 F)
    {f : StateL2 d T} {g : State d} {yStar : EnergySpace d T} (hy : IsStrongSolution F f g yStar)
    (hDF : sSup ((fun t : Icc (0 : ℝ) T ↦ ‖fderiv ℝ F (evalAtL t yStar)‖) '' Set.univ) <
      smallnessThreshold d T) :
    (ContinuousLinearMap.id ℝ (EnergySpace d T) +
      (opT d T).comp (fderiv ℝ (opG (d := d) (T := T) F f g) yStar)).IsInvertible := by
  let L := (opT d T).comp (fderiv ℝ (opG (d := d) (T := T) F f g) yStar)
  have hL : ‖L‖ < 1 := norm_opT_comp_fderiv_opG_lt_one hF hy hDF
  have hcond :
      ‖(ContinuousLinearMap.id ℝ (EnergySpace d T) + L) -
          (ContinuousLinearEquiv.refl ℝ (EnergySpace d T)).toContinuousLinearMap‖ *
        ‖(ContinuousLinearEquiv.refl ℝ (EnergySpace d T)).symm.toContinuousLinearMap‖ < 1 := by
    have hsub : (ContinuousLinearMap.id ℝ (EnergySpace d T) + L) -
        (ContinuousLinearEquiv.refl ℝ (EnergySpace d T)).toContinuousLinearMap = L := by
      ext v; simp
    rw [hsub]
    have hid : ‖(ContinuousLinearEquiv.refl ℝ (EnergySpace d T)).symm.toContinuousLinearMap‖ ≤ 1 :=
      ContinuousLinearMap.norm_id_le
    calc ‖L‖ * ‖(ContinuousLinearEquiv.refl ℝ (EnergySpace d T)).symm.toContinuousLinearMap‖
        ≤ ‖L‖ * 1 := mul_le_mul_of_nonneg_left hid (norm_nonneg L)
      _ = ‖L‖ := mul_one _
      _ < 1 := hL
  let e : EnergySpace d T ≃L[ℝ] EnergySpace d T :=
    FiniteElement.neumannPerturbEquiv (ContinuousLinearEquiv.refl ℝ (EnergySpace d T))
      (ContinuousLinearMap.id ℝ (EnergySpace d T) + L) hcond
  have he : e.toContinuousLinearMap = ContinuousLinearMap.id ℝ (EnergySpace d T) + L :=
    FiniteElement.neumannPerturbEquiv_toContinuousLinearMap _ _ hcond
  rw [← he]
  exact ContinuousLinearMap.IsInvertible.of_inverse (g := e.symm.toContinuousLinearMap)
    (by ext v; simp) (by ext v; simp)

end ConditionC1

/-! ### 2. Conditions `(C4)` and `(C5)` Operator Convergence -/

section ConditionsC4C5

variable {d : ℕ} {T : ℝ} [Fact ((0 : ℝ) < T)]

/-- **Condition `(C4)` (Appendix A, line 1028).** Strong convergence `\eqref{Eq_Pih_conv}` of the
orthogonal projections onto `Vh i` implies pointwise convergence `(opT - opTh (Vh i)) y → 0`
for every `y ∈ OpY d T`. -/
theorem tendsto_opT_sub_opTh_apply {ι : Type*} {l : Filter ι}
    (Vh : ι → Submodule ℝ (EnergySpace d T)) [∀ i, CompleteSpace (Vh i)]
    (hPih : ∀ v : EnergySpace d T,
      Tendsto (fun i ↦ v - ((Vh i).starProjection v : EnergySpace d T)) l (𝓝 0))
    (y : OpY d T) :
    Tendsto (fun i ↦ (opT d T - opTh (d := d) (T := T) (Vh i)) y) l (𝓝 0) := by
  have heq : (fun i ↦ (opT d T - opTh (d := d) (T := T) (Vh i)) y) =
      fun i ↦ opT d T y - ((Vh i).starProjection (opT d T y) : EnergySpace d T) := by
    funext i
    simp only [sub_apply, opTh_apply]
  rw [heq]
  exact hPih (opT d T y)

/-- **Condition `(C5)` (Appendix A, line 1029).** Strong projection convergence
`\eqref{Eq_Pih_conv}` together with compactness of `embZY d T` yields operator-norm convergence
`‖(opT - opTh (Vh i)).comp (embZY d T)‖ → 0`. -/
theorem tendsto_opNorm_opT_sub_opTh_comp_embZY {ι : Type*} {l : Filter ι}
    (Vh : ι → Submodule ℝ (EnergySpace d T)) [∀ i, CompleteSpace (Vh i)]
    (hPih : ∀ v : EnergySpace d T,
      Tendsto (fun i ↦ v - ((Vh i).starProjection v : EnergySpace d T)) l (𝓝 0)) :
    Tendsto (fun i ↦ ‖(opT d T - opTh (d := d) (T := T) (Vh i)).comp (embZY d T)‖) l (𝓝 0) := by
  refine FiniteElement.tendsto_opNorm_comp_of_isCompactOperator isCompactOperator_embZY
    ⟨2, Filter.Eventually.of_forall fun i ↦ ?_⟩ (tendsto_opT_sub_opTh_apply Vh hPih)
  calc ‖opT d T - opTh (d := d) (T := T) (Vh i)‖
      ≤ ‖opT d T‖ + ‖opTh (d := d) (T := T) (Vh i)‖ := norm_sub_le _ _
    _ ≤ 1 + 1 := add_le_add norm_opT_le_one (norm_opTh_le_one (Vh i))
    _ = 2 := by norm_num

end ConditionsC4C5

/-! ### 3. Step 2: Second-Variation Continuity, Coercivity, and Strict Convexity on a Ball -/

section SecondOrderOptimality

variable {d : ℕ} {T : ℝ} [Fact ((0 : ℝ) < T)]

/-- Uniform convergence on `[0, T]` from energy-norm convergence (`\eqref{Eq_conv_in_Linfty}`). -/
theorem tendsto_toContinuousMapL_of_tendsto {ι : Type*} {l : Filter ι}
    {yh : ι → EnergySpace d T} {yStar : EnergySpace d T}
    (hconv : Tendsto yh l (𝓝 yStar)) :
    Tendsto (fun i ↦ toContinuousMapL (yh i)) l (𝓝 (toContinuousMapL yStar)) :=
  (toContinuousMapL.continuous.tendsto yStar).comp hconv

/-- Convergence of `\sup_{t ∈ [0, T]} ‖DF(y_h(t))‖` (`\eqref{Eq_conv_DF}`) along any sequence
converging to `yStar` in `EnergySpace d T`. -/
theorem tendsto_sup_norm_fderiv_evalAtL {ι : Type*} {l : Filter ι}
    {F : State d → State d} (hF : ContDiff ℝ 1 F)
    {yh : ι → EnergySpace d T} {yStar : EnergySpace d T}
    (hconv : Tendsto yh l (𝓝 yStar)) :
    Tendsto
      (fun i ↦ sSup ((fun t : Icc (0 : ℝ) T ↦ ‖fderiv ℝ F (evalAtL t (yh i))‖) '' Set.univ))
      l
      (𝓝 (sSup ((fun t : Icc (0 : ℝ) T ↦ ‖fderiv ℝ F (evalAtL t yStar)‖) '' Set.univ))) := by
  let R : ℝ := embContConst d T * (‖yStar‖ + 1) + 1
  have huc : UniformContinuousOn (fun z : State d ↦ ‖fderiv ℝ F z‖)
      (Metric.closedBall (0 : State d) R) :=
    (isCompact_closedBall (0 : State d) R).uniformContinuousOn_of_continuous
      (hF.continuous_fderiv one_ne_zero).norm.continuousOn
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨δ, hδ, hδ_unif⟩ := Metric.uniformContinuousOn_iff.mp huc (ε / 2) (half_pos hε)
  let r : ℝ := min 1 (δ / (embContConst d T + 1))
  have hr_pos : 0 < r := by
    have := embContConst_nonneg (d := d) (T := T)
    exact lt_min zero_lt_one (div_pos hδ (by linarith))
  filter_upwards [Metric.tendsto_nhds.mp hconv r hr_pos] with i hi
  have hnorm_lt : ‖yh i - yStar‖ < r := by simpa only [dist_eq_norm] using hi
  have hnorm_lt1 : ‖yh i - yStar‖ < 1 := hnorm_lt.trans_le (min_le_left _ _)
  have hpt : ∀ t : Icc (0 : ℝ) T,
      |‖fderiv ℝ F (evalAtL t (yh i))‖ - ‖fderiv ℝ F (evalAtL t yStar)‖| < ε / 2 := by
    intro t
    have hysK : evalAtL t yStar ∈ Metric.closedBall (0 : State d) R := by
      rw [Metric.mem_closedBall, dist_zero_right]
      have h1 := norm_evalAtL_le_embContConst t yStar
      have hc := embContConst_nonneg (d := d) (T := T)
      dsimp only [R]; nlinarith
    have hyhK : evalAtL t (yh i) ∈ Metric.closedBall (0 : State d) R := by
      rw [Metric.mem_closedBall, dist_zero_right]
      have h1 : ‖yh i‖ ≤ ‖yStar‖ + 1 := by
        calc ‖yh i‖ = ‖(yh i - yStar) + yStar‖ := by abel_nf
          _ ≤ ‖yh i - yStar‖ + ‖yStar‖ := norm_add_le _ _
          _ ≤ 1 + ‖yStar‖ := by linarith
          _ = ‖yStar‖ + 1 := by ring
      have h2 := (norm_evalAtL_le_embContConst t (yh i)).trans
        (mul_le_mul_of_nonneg_left h1 embContConst_nonneg)
      dsimp only [R]; linarith
    have hdist_lt : dist (evalAtL t (yh i)) (evalAtL t yStar) < δ := by
      rw [dist_eq_norm, ← map_sub]
      have h1 := norm_evalAtL_le_embContConst t (yh i - yStar)
      have h2 : ‖yh i - yStar‖ < δ / (embContConst d T + 1) := hnorm_lt.trans_le (min_le_right _ _)
      have hc := embContConst_nonneg (d := d) (T := T)
      calc ‖evalAtL t (yh i - yStar)‖
          ≤ embContConst d T * ‖yh i - yStar‖ := h1
        _ ≤ embContConst d T * (δ / (embContConst d T + 1)) :=
            mul_le_mul_of_nonneg_left h2.le hc
        _ < (embContConst d T + 1) * (δ / (embContConst d T + 1)) :=
            mul_lt_mul_of_pos_right (by linarith) (div_pos hδ (by linarith))
        _ = δ := mul_div_cancel₀ δ (by linarith)
    simpa only [Real.dist_eq] using hδ_unif _ hyhK _ hysK hdist_lt
  set S₁ := sSup ((fun t : Icc (0 : ℝ) T ↦ ‖fderiv ℝ F (evalAtL t (yh i))‖) '' Set.univ)
  set S₂ := sSup ((fun t : Icc (0 : ℝ) T ↦ ‖fderiv ℝ F (evalAtL t yStar)‖) '' Set.univ)
  have hne : ((fun t : Icc (0 : ℝ) T ↦ ‖fderiv ℝ F (evalAtL t (yh i))‖) '' Set.univ).Nonempty :=
    ⟨_, leftEndpoint 0 T, Set.mem_univ _, rfl⟩
  have hne2 : ((fun t : Icc (0 : ℝ) T ↦ ‖fderiv ℝ F (evalAtL t yStar)‖) '' Set.univ).Nonempty :=
    ⟨_, leftEndpoint 0 T, Set.mem_univ _, rfl⟩
  have h12 : S₁ ≤ S₂ + ε / 2 := by
    refine csSup_le hne ?_
    rintro _ ⟨t, _, rfl⟩
    have ht1 := (abs_lt.mp (hpt t)).2
    have ht2 := norm_fderiv_evalAtL_le_sSup hF yStar t
    linarith
  have h21 : S₂ ≤ S₁ + ε / 2 := by
    refine csSup_le hne2 ?_
    rintro _ ⟨t, _, rfl⟩
    have ht1 := (abs_lt.mp (hpt t)).1
    have ht2 := norm_fderiv_evalAtL_le_sSup hF (yh i) t
    linarith
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith

/-- Residual convergence `‖residualL2 F f (yh i)‖ → 0` (`\eqref{Eq_conv_VF}`). -/
theorem tendsto_norm_residualL2_zero {ι : Type*} {l : Filter ι}
    {F : State d → State d} (hF : Continuous F) {f : StateL2 d T} {g : State d}
    {yh : ι → EnergySpace d T} {yStar : EnergySpace d T}
    (hy : IsStrongSolution F f g yStar) (hconv : Tendsto yh l (𝓝 yStar)) :
    Tendsto (fun i ↦ ‖residualL2 F f (yh i)‖) l (𝓝 0) := by
  have hres0 : residualL2 F f yStar = 0 := ((isStrongSolution_iff_residualL2 F f g yStar).mp hy).2
  have h := ((continuous_residualL2 hF f).norm.tendsto yStar).comp hconv
  simpa only [Function.comp_def, hres0, norm_zero] using h

/-- Uniform second-variation coercivity on a ball around `yStar` under `\eqref{Eq_DF_cond2}`:
when `2 * embL2Const d T * sup_t ‖DF(y_*(t))‖ < 1`, there exist `ρ > 0` and `c > 0` such that
`c * ‖v‖² ≤ secondOrderVariation F f u v` for all `u ∈ Metric.ball yStar ρ` and all `v`. -/
theorem exists_pos_secondOrderVariation_ge_on_ball {F : State d → State d} (hF : ContDiff ℝ 2 F)
    {f : StateL2 d T} {g : State d} {yStar : EnergySpace d T} (hy : IsStrongSolution F f g yStar)
    (hDF2 : 2 * embL2Const d T *
      sSup ((fun t : Icc (0 : ℝ) T ↦ ‖fderiv ℝ F (evalAtL t yStar)‖) '' Set.univ) < 1) :
    ∃ ρ > 0, ∃ c > 0, ∀ u ∈ Metric.ball yStar ρ, ∀ v : EnergySpace d T,
      c * ‖v‖ ^ 2 ≤ secondOrderVariation F f u v := by
  have hF1 : ContDiff ℝ 1 F := hF.of_le (by norm_num)
  let S0 : ℝ := sSup ((fun t : Icc (0 : ℝ) T ↦ ‖fderiv ℝ F (evalAtL t yStar)‖) '' Set.univ)
  let γ : ℝ := 1 - 2 * embL2Const d T * S0
  have hγ_pos : 0 < γ := sub_pos.mpr hDF2
  let R : ℝ := embContConst d T * (‖yStar‖ + 1) + 1
  obtain ⟨M₂0, hM₂0⟩ := (isCompact_closedBall (0 : State d) R).exists_bound_of_continuousOn
    ((hF.fderiv_right (by norm_num)).continuous_fderiv one_ne_zero).continuousOn
  let M₂ : ℝ := max M₂0 0
  have hM₂_nn : 0 ≤ M₂ := le_max_right _ _
  have hDF_tend :
      Tendsto (fun u : EnergySpace d T ↦
        sSup ((fun t : Icc (0 : ℝ) T ↦ ‖fderiv ℝ F (evalAtL t u)‖) '' Set.univ))
        (𝓝 yStar) (𝓝 S0) :=
    tendsto_sup_norm_fderiv_evalAtL hF1 tendsto_id
  have hres_tend : Tendsto (fun u : EnergySpace d T ↦ ‖residualL2 F f u‖) (𝓝 yStar) (𝓝 0) :=
    tendsto_norm_residualL2_zero hF.continuous hy tendsto_id
  have hcoeff_tend :
      Tendsto (fun u : EnergySpace d T ↦
        1 - 2 * embL2Const d T *
          sSup ((fun t : Icc (0 : ℝ) T ↦ ‖fderiv ℝ F (evalAtL t u)‖) '' Set.univ) -
        embContConst d T * embL2Const d T * M₂ * ‖residualL2 F f u‖)
        (𝓝 yStar) (𝓝 γ) := by
    have h1 := (tendsto_const_nhds (x := (1 : ℝ))).sub (hDF_tend.const_mul (2 * embL2Const d T))
    have h2 := hres_tend.const_mul (embContConst d T * embL2Const d T * M₂)
    simpa only [mul_zero, sub_zero] using h1.sub h2
  have hev : ∀ᶠ u in 𝓝 yStar,
      γ / 2 < 1 - 2 * embL2Const d T *
        sSup ((fun t : Icc (0 : ℝ) T ↦ ‖fderiv ℝ F (evalAtL t u)‖) '' Set.univ) -
      embContConst d T * embL2Const d T * M₂ * ‖residualL2 F f u‖ :=
    hcoeff_tend.eventually (Ioi_mem_nhds (by linarith))
  obtain ⟨ρ₀, hρ₀_pos, hρ₀⟩ := Metric.eventually_nhds_iff.mp hev
  let ρ : ℝ := min 1 ρ₀
  have hρ_pos : 0 < ρ := lt_min zero_lt_one hρ₀_pos
  refine ⟨ρ, hρ_pos, γ / 2, half_pos hγ_pos, fun u hu v ↦ ?_⟩
  have hu_dist : dist u yStar < ρ := Metric.mem_ball.mp hu
  have hu_lt1 : ‖u - yStar‖ < 1 := by
    rw [← dist_eq_norm]; exact hu_dist.trans_le (min_le_left _ _)
  have hu_ρ₀ : dist u yStar < ρ₀ := hu_dist.trans_le (min_le_right _ _)
  have hD2_u : ∀ t : Icc (0 : ℝ) T, ‖fderiv ℝ (fderiv ℝ F) (evalAtL t u)‖ ≤ M₂ := by
    intro t
    have huK : evalAtL t u ∈ Metric.closedBall (0 : State d) R := by
      rw [Metric.mem_closedBall, dist_zero_right]
      have h1 : ‖u‖ ≤ ‖yStar‖ + 1 := by
        calc ‖u‖ = ‖(u - yStar) + yStar‖ := by abel_nf
          _ ≤ ‖u - yStar‖ + ‖yStar‖ := norm_add_le _ _
          _ ≤ 1 + ‖yStar‖ := by linarith
          _ = ‖yStar‖ + 1 := by ring
      have h2 := (norm_evalAtL_le_embContConst t u).trans
        (mul_le_mul_of_nonneg_left h1 embContConst_nonneg)
      dsimp only [R]; linarith
    exact (hM₂0 _ huK).trans (le_max_left _ _)
  have hge := secondOrderVariation_ge_of_bounds hF f u v
    (norm_fderiv_evalAtL_le_sSup hF1 u) hD2_u
  have hcoeff_ge : γ / 2 ≤
      1 - 2 * embL2Const d T *
        sSup ((fun t : Icc (0 : ℝ) T ↦ ‖fderiv ℝ F (evalAtL t u)‖) '' Set.univ) -
      embContConst d T * embL2Const d T * M₂ * ‖residualL2 F f u‖ := (hρ₀ hu_ρ₀).le
  calc (γ / 2) * ‖v‖ ^ 2
      = ‖v‖ ^ 2 * (γ / 2) := by ring
    _ ≤ ‖v‖ ^ 2 * (1 - 2 * embL2Const d T *
          sSup ((fun t : Icc (0 : ℝ) T ↦ ‖fderiv ℝ F (evalAtL t u)‖) '' Set.univ) -
        embContConst d T * embL2Const d T * M₂ * ‖residualL2 F f u‖) :=
        mul_le_mul_of_nonneg_left hcoeff_ge (sq_nonneg _)
    _ ≤ secondOrderVariation F f u v := hge

/-- Quadratic growth of `lsfemObjective F f g` from a stationary point inside a ball on which
`secondOrderVariation F f u v ≥ c * ‖v‖²`: for all `w ∈ Metric.ball yStar ρ` with
`firstOrderVariation F f g u (w - u) = 0`, `J(u) + (c / 2) ‖w - u‖² ≤ J(w)`. -/
theorem lsfemObjective_add_quadratic_le_of_firstOrderVariation_eq_zero {F : State d → State d}
    (hF : ContDiff ℝ 2 F) (f : StateL2 d T) (g : State d) {yStar u w : EnergySpace d T}
    {ρ c : ℝ} (hu : u ∈ Metric.ball yStar ρ) (hw : w ∈ Metric.ball yStar ρ)
    (hcoerc : ∀ z ∈ Metric.ball yStar ρ, ∀ v : EnergySpace d T,
      c * ‖v‖ ^ 2 ≤ secondOrderVariation F f z v)
    (hstat : firstOrderVariation F f g u (w - u) = 0) :
    lsfemObjective F f g u + (c / 2) * ‖w - u‖ ^ 2 ≤ lsfemObjective F f g w := by
  let v : EnergySpace d T := w - u
  let φ : ℝ → ℝ := fun τ ↦ lsfemObjective F f g (u + τ • v)
  let ψ : ℝ → ℝ := fun τ ↦ firstOrderVariation F f g (u + τ • v) v
  let h : ℝ → ℝ := fun τ ↦ φ τ - φ 0 - (c / 2) * ‖v‖ ^ 2 * τ ^ 2
  let h' : ℝ → ℝ := fun τ ↦ ψ τ - c * ‖v‖ ^ 2 * τ
  have hseg : ∀ τ ∈ Icc (0 : ℝ) 1, u + τ • v ∈ Metric.ball yStar ρ := fun τ hτ ↦ by
    have hcomb : u + τ • v = (1 - τ) • u + τ • w := by
      dsimp only [v]; rw [sub_smul, one_smul, smul_sub]; abel
    rw [hcomb]
    exact (convex_ball yStar ρ) hu hw (sub_nonneg.mpr hτ.2) hτ.1 (by ring)
  have hh'_deriv : ∀ τ ∈ Icc (0 : ℝ) 1,
      HasDerivAt h' (secondOrderVariation F f (u + τ • v) v - c * ‖v‖ ^ 2) τ := fun τ _ ↦ by
    have h1 := hasDerivAt_firstOrderVariation_line_at hF f g u v τ
    have h2 : HasDerivAt (fun s : ℝ ↦ c * ‖v‖ ^ 2 * s) (c * ‖v‖ ^ 2) τ := by
      simpa only [mul_one] using (hasDerivAt_id' τ).const_mul (c * ‖v‖ ^ 2)
    exact h1.sub h2
  have hh'_mono : MonotoneOn h' (Icc (0 : ℝ) 1) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 1)
      (fun τ hτ ↦ (hh'_deriv τ hτ).continuousAt.continuousWithinAt)
      (fun τ hτ ↦ (hh'_deriv τ (interior_subset hτ)).differentiableAt.differentiableWithinAt)
      fun τ hτ ↦ ?_
    have hτIcc : τ ∈ Icc (0 : ℝ) 1 := interior_subset hτ
    rw [(hh'_deriv τ hτIcc).deriv]
    exact sub_nonneg.mpr (hcoerc (u + τ • v) (hseg τ hτIcc) v)
  have hh'_0 : h' 0 = 0 := by
    dsimp only [h', ψ]
    rw [zero_smul, add_zero, hstat, mul_zero, sub_zero]
  have hh'_nn : ∀ τ ∈ Icc (0 : ℝ) 1, 0 ≤ h' τ := fun τ hτ ↦ by
    rw [← hh'_0]
    exact hh'_mono ⟨le_rfl, zero_le_one⟩ hτ hτ.1
  have hh_deriv : ∀ τ ∈ Icc (0 : ℝ) 1, HasDerivAt h (h' τ) τ := fun τ _ ↦ by
    have h1 := (hasDerivAt_lsfemObjective_line_at (hF.of_le (by norm_num)) f g u v τ).sub_const
      (φ 0)
    have h2 : HasDerivAt (fun s : ℝ ↦ (c / 2) * ‖v‖ ^ 2 * s ^ 2) (c * ‖v‖ ^ 2 * τ) τ := by
      have hp : HasDerivAt (fun s : ℝ ↦ s ^ 2) (2 * τ) τ := by
        have hp0 := hasDerivAt_pow 2 τ
        rwa [show ((2 : ℕ) : ℝ) * τ ^ (2 - 1) = 2 * τ by
          rw [show (2 - 1 : ℕ) = 1 from rfl, pow_one, Nat.cast_ofNat]] at hp0
      have hmul := hp.const_mul ((c / 2) * ‖v‖ ^ 2)
      have hrew : (c / 2) * ‖v‖ ^ 2 * (2 * τ) = c * ‖v‖ ^ 2 * τ := by ring
      rwa [hrew] at hmul
    exact h1.sub h2
  have hh_mono : MonotoneOn h (Icc (0 : ℝ) 1) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 1)
      (fun τ hτ ↦ (hh_deriv τ hτ).continuousAt.continuousWithinAt)
      (fun τ hτ ↦ (hh_deriv τ (interior_subset hτ)).differentiableAt.differentiableWithinAt)
      fun τ hτ ↦ ?_
    have hτIcc : τ ∈ Icc (0 : ℝ) 1 := interior_subset hτ
    rw [(hh_deriv τ hτIcc).deriv]
    exact hh'_nn τ hτIcc
  have hh_le : h 0 ≤ h 1 := hh_mono ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩ zero_le_one
  have h0_eq : h 0 = 0 := by simp [h]
  have h1_eq : h 1 = lsfemObjective F f g w - lsfemObjective F f g u - (c / 2) * ‖v‖ ^ 2 := by
    dsimp only [h, φ, v]
    rw [one_smul, add_sub_cancel, zero_smul, add_zero, one_pow, mul_one]
  linarith

end SecondOrderOptimality

/-! ### 4. Main Convergence Theorem -/

section ConvergenceTheorem

variable {d : ℕ} {T : ℝ} [Fact ((0 : ℝ) < T)]

/-- **Theorem `\label{Thm_convergence}` (`\eqref{Eq_conv_Sect2}`, general subspace family).**
Assume `F ∈ C³(ℝ^d, ℝ^d)`, `yStar` is a strong solution of the IVP satisfying the Jacobian
smallness condition `\eqref{eq_M_cond_recall}`, `O` is any open neighborhood of `yStar` in
`EnergySpace d T`, and `Vh` is a family of closed subspaces satisfying `\eqref{Eq_Pih_conv}`.
Then eventually along `l`:
1. The least-squares finite element problem `\eqref{Eq_opt_FEM}` admits a unique global minimizer
   `yh` on `Vh i` (and hence a unique global minimizer in `O`);
2. This minimizer lies in `O` and satisfies the quasi-optimal energy bound
   `‖yh - yStar‖ ≤ C * ‖yStar - (Vh i).starProjection yStar‖`;
3. Any family `yh` of minimizers of `\eqref{Eq_opt_FEM}` converges in `EnergySpace d T` to `yStar`;
4. There exists an open neighborhood `U ⊆ O` of `yStar` in which `yh` is also the unique local
   minimizer on `Vh i`. -/
theorem lsfem_convergence_of_subspaces [NeZero d] {ι : Type*} {l : Filter ι}
    {F : State d → State d} (hF : ContDiff ℝ 3 F) {f : StateL2 d T} {g : State d}
    {yStar : EnergySpace d T} (hy : IsStrongSolution F f g yStar)
    (hDF : sSup ((fun t : Icc (0 : ℝ) T ↦ ‖fderiv ℝ F (evalAtL t yStar)‖) '' Set.univ) <
      smallnessThreshold d T)
    {O : Set (EnergySpace d T)} (hO_open : IsOpen O) (hyO : yStar ∈ O)
    (Vh : ι → Submodule ℝ (EnergySpace d T)) [∀ i, CompleteSpace (Vh i)]
    (hPih : ∀ v : EnergySpace d T,
      Tendsto (fun i ↦ v - ((Vh i).starProjection v : EnergySpace d T)) l (𝓝 0)) :
    ∃ C > 0,
      (∀ᶠ i in l, ∃! yh : EnergySpace d T, IsLsfemMinimizer F f g (Vh i) yh) ∧
      (∀ᶠ i in l, ∃! yh : EnergySpace d T, yh ∈ O ∧ IsLsfemMinimizer F f g (Vh i) yh) ∧
      (∀ᶠ i in l, ∀ yh : EnergySpace d T, IsLsfemMinimizer F f g (Vh i) yh →
        yh ∈ O ∧
          ‖yh - yStar‖ ≤ C * ‖yStar - ((Vh i).starProjection yStar : EnergySpace d T)‖) ∧
      (∀ yh : ι → EnergySpace d T,
        (∀ᶠ i in l, IsLsfemMinimizer F f g (Vh i) (yh i)) →
        Tendsto yh l (𝓝 yStar)) ∧
      (∃ U : Set (EnergySpace d T), IsOpen U ∧ yStar ∈ U ∧ U ⊆ O ∧
        ∀ᶠ i in l, ∃! yh : EnergySpace d T, yh ∈ U ∧ IsLocalLsfemMinimizer F f g (Vh i) yh) := by
  have hF2 : ContDiff ℝ 2 F := hF.of_le (by norm_num)
  have hF1 : ContDiff ℝ 1 F := hF.of_le (by norm_num)
  -- Step 1: Apply the Brezzi–Rappaz–Raviart / Girault–Raviart nonsingular approximation theorem.
  have hsol : yStar + opT d T (opG (d := d) (T := T) F f g yStar) = 0 :=
    opT_opG_eq_zero_of_isStrongSolution hF1 hy
  have hC1 := isInvertible_id_add_opT_comp_fderiv_opG hF2 hy hDF
  have hC2_diff : ContDiff ℝ 2 (opG (d := d) (T := T) F f g) := contDiff_two_opG hF f g
  have hC2_bdd := isBounded_fderiv2_opG_image hF f g
  have hC3_comp : IsCompactOperator (embZY d T) := isCompactOperator_embZY
  have hC3_fac := exists_fderiv_opG_comp_embZY hF2 f g yStar
  have hC4_bdd : ∃ M_T : ℝ, ∀ᶠ i in l, ‖opTh (d := d) (T := T) (Vh i)‖ ≤ M_T :=
    ⟨1, Filter.Eventually.of_forall fun i ↦ norm_opTh_le_one (Vh i)⟩
  have hC4_pt := tendsto_opT_sub_opTh_apply Vh hPih
  obtain ⟨α₀, hα₀_pos, C, hC_pos, hGR_uniq, hGR_err, _⟩ :=
    FiniteElement.existsUnique_approx_zero_of_contDiff_compact
      hsol hC1 hC2_diff hC2_bdd hC3_comp hC3_fac hC4_bdd hC4_pt
  -- Step 2: Uniform second-variation coercivity on `Metric.ball yStar ρ` (`\eqref{Eq_DF_cond2}`).
  have hDF2 : 2 * embL2Const d T *
      sSup ((fun t : Icc (0 : ℝ) T ↦ ‖fderiv ℝ F (evalAtL t yStar)‖) '' Set.univ) < 1 := by
    have hlt := hDF.trans (smallnessThreshold_lt_inv_two_embL2Const d T)
    have hc_pos : 0 < 2 * embL2Const d T := by
      have := embL2Const_pos (d := d) (T := T); positivity
    calc 2 * embL2Const d T *
          sSup ((fun t : Icc (0 : ℝ) T ↦ ‖fderiv ℝ F (evalAtL t yStar)‖) '' Set.univ)
        < 2 * embL2Const d T * (1 / (2 * embL2Const d T)) :=
          mul_lt_mul_of_pos_left hlt hc_pos
      _ = 1 := mul_one_div_cancel hc_pos.ne'
  obtain ⟨ρ, hρ_pos, c, hc_pos, hcoerc⟩ :=
    exists_pos_secondOrderVariation_ge_on_ball hF2 hy hDF2
  let U : Set (EnergySpace d T) := O ∩ Metric.ball yStar ρ
  have hU_open : IsOpen U := hO_open.inter Metric.isOpen_ball
  have hyU : yStar ∈ U := ⟨hyO, Metric.mem_ball_self hρ_pos⟩
  have hUO : U ⊆ O := Set.inter_subset_left
  -- Choose `r₀` fitting strictly inside `O`, `Metric.ball yStar ρ`, and `closedBall yStar α₀`.
  obtain ⟨rO, hrO_pos, hrO_sub⟩ := Metric.isOpen_iff.mp hO_open yStar hyO
  let r₀ : ℝ := min α₀ (min (ρ / 2) (rO / 2))
  have hr₀_pos : 0 < r₀ := lt_min hα₀_pos (lt_min (half_pos hρ_pos) (half_pos hrO_pos))
  have hr₀_mem : r₀ ∈ Set.Ioc 0 α₀ := ⟨hr₀_pos, min_le_left _ _⟩
  have hcb_sub_ballρ : Metric.closedBall yStar r₀ ⊆ Metric.ball yStar ρ := fun u hu ↦ by
    have h1 : dist u yStar ≤ r₀ := Metric.mem_closedBall.mp hu
    have h2 : r₀ ≤ ρ / 2 := (min_le_right _ _).trans (min_le_left _ _)
    exact Metric.mem_ball.mpr (by linarith)
  have hcb_sub_O : Metric.closedBall yStar r₀ ⊆ O := fun u hu ↦ by
    have h1 : dist u yStar ≤ r₀ := Metric.mem_closedBall.mp hu
    have h2 : r₀ ≤ rO / 2 := (min_le_right _ _).trans (min_le_right _ _)
    exact hrO_sub (Metric.mem_ball.mpr (by linarith))
  have hcb_sub_α₀ : Metric.closedBall yStar r₀ ⊆ Metric.closedBall yStar α₀ :=
    Metric.closedBall_subset_closedBall (min_le_left _ _)
  -- Grönwall coercivity: small objective forces membership in `Metric.ball yStar (min ρ r₀)`.
  obtain ⟨η, hη_pos, hgron⟩ :=
    exists_pos_lsfemObjective_lt_imp_mem_ball hF1 hy (lt_min hρ_pos hr₀_pos)
  -- Continuity of `lsfemObjective` at `yStar` yields `δ > 0` with `J(u) < η` on `ball yStar δ`.
  have hJ0 : lsfemObjective F f g yStar = 0 :=
    (lsfemObjective_eq_zero_iff_isStrongSolution F f g yStar).mpr hy
  have hJ_cont := (continuous_lsfemObjective hF.continuous f g).tendsto yStar
  rw [hJ0] at hJ_cont
  obtain ⟨δ, hδ_pos, hδ_ball⟩ :=
    Metric.eventually_nhds_iff.mp (hJ_cont.eventually (Iio_mem_nhds hη_pos))
  -- Exact rewrite `‖(opT - opTh (Vh i)) (opG yStar)‖ = ‖yStar - (Vh i).starProjection yStar‖`.
  have hdefect_eq : ∀ i, ‖(opT d T - opTh (d := d) (T := T) (Vh i))
      (opG (d := d) (T := T) F f g yStar)‖ =
      ‖yStar - ((Vh i).starProjection yStar : EnergySpace d T)‖ := fun i ↦ by
    have hTy : opT d T (opG (d := d) (T := T) F f g yStar) = -yStar :=
      eq_neg_of_add_eq_zero_right hsol
    rw [sub_apply, opTh_apply, hTy, map_neg,
      show -yStar - -((Vh i).starProjection yStar : EnergySpace d T) =
        -(yStar - ((Vh i).starProjection yStar : EnergySpace d T)) by abel,
      norm_neg]
  -- Projection defect tends to `0`, so eventually `C * ‖yStar - Π_h yStar‖ < δ`.
  have hproj_small : ∀ᶠ i in l,
      C * ‖yStar - ((Vh i).starProjection yStar : EnergySpace d T)‖ < δ := by
    have h0 : Tendsto (fun i ↦ C * ‖yStar - ((Vh i).starProjection yStar : EnergySpace d T)‖)
        l (𝓝 0) := by
      simpa only [norm_zero, mul_zero] using ((hPih yStar).norm).const_mul C
    exact h0.eventually (Iio_mem_nhds hδ_pos)
  -- Core eventual event combining Step 1 existence/uniqueness, error bound, and small defect.
  have hcore : ∀ᶠ i in l,
      ∃ u : EnergySpace d T,
        IsLsfemMinimizer F f g (Vh i) u ∧
        (∀ y : EnergySpace d T, IsLsfemMinimizer F f g (Vh i) y → y = u) ∧
        (∀ y : EnergySpace d T, y ∈ U → IsLocalLsfemMinimizer F f g (Vh i) y → y = u) ∧
        u ∈ O ∧
        u ∈ U ∧
        ‖u - yStar‖ ≤ C * ‖yStar - ((Vh i).starProjection yStar : EnergySpace d T)‖ := by
    filter_upwards [hGR_uniq r₀ hr₀_mem, hGR_err, hproj_small] with i hEx hErr hSmall
    obtain ⟨u, ⟨hu_cb, hu_eq⟩, _⟩ := hEx
    have hu_mem : u ∈ Vh i := by
      have : u = -opTh (d := d) (T := T) (Vh i) (opG (d := d) (T := T) F f g u) :=
        eq_neg_of_add_eq_zero_left hu_eq
      rw [this]
      exact (Vh i).neg_mem (opTh_mem (Vh i) _)
    have hu_stat : ∀ v ∈ Vh i, firstOrderVariation F f g u v = 0 :=
      (opTh_opG_eq_zero_iff_firstOrderVariation hF1 f g (Vh i) hu_mem).mp hu_eq
    have hu_err : ‖u - yStar‖ ≤ C * ‖yStar - ((Vh i).starProjection yStar : EnergySpace d T)‖ := by
      rw [← hdefect_eq i]
      exact hErr u (hcb_sub_α₀ hu_cb) hu_eq
    have hu_J_lt : lsfemObjective F f g u < η := by
      apply hδ_ball
      rw [dist_eq_norm]
      exact hu_err.trans_lt hSmall
    have hu_ballρ : u ∈ Metric.ball yStar ρ := hcb_sub_ballρ hu_cb
    have huO : u ∈ O := hcb_sub_O hu_cb
    have huU : u ∈ U := ⟨huO, hu_ballρ⟩
    -- Show `u` is a global minimizer on `Vh i` and unique among all global minimizers on `Vh i`.
    have hu_min : IsLsfemMinimizer F f g (Vh i) u := by
      rw [isLsfemMinimizer_def]
      refine ⟨hu_mem, fun w hw ↦ ?_⟩
      by_cases hwJ : lsfemObjective F f g w < η
      · have hw_ballρ : w ∈ Metric.ball yStar ρ :=
          Metric.ball_subset_ball (min_le_left _ _) (hgron w hwJ)
        have hq := lsfemObjective_add_quadratic_le_of_firstOrderVariation_eq_zero
          hF2 f g hu_ballρ hw_ballρ hcoerc (hu_stat (w - u) ((Vh i).sub_mem hw hu_mem))
        have hnn : 0 ≤ (c / 2) * ‖w - u‖ ^ 2 := by positivity
        linarith
      · push Not at hwJ
        exact hu_J_lt.le.trans hwJ
    have hu_uniq : ∀ y : EnergySpace d T, IsLsfemMinimizer F f g (Vh i) y → y = u := by
      intro y hy_min
      have hy_mem : y ∈ Vh i := ((isLsfemMinimizer_def F f g (Vh i) y).mp hy_min).1
      have hy_le : lsfemObjective F f g y ≤ lsfemObjective F f g u :=
        ((isLsfemMinimizer_def F f g (Vh i) y).mp hy_min).2 u hu_mem
      have hy_J_lt : lsfemObjective F f g y < η := hy_le.trans_lt hu_J_lt
      have hy_ballρ : y ∈ Metric.ball yStar ρ :=
        Metric.ball_subset_ball (min_le_left _ _) (hgron y hy_J_lt)
      have hq := lsfemObjective_add_quadratic_le_of_firstOrderVariation_eq_zero
        hF2 f g hu_ballρ hy_ballρ hcoerc (hu_stat (y - u) ((Vh i).sub_mem hy_mem hu_mem))
      have hsq_le : (c / 2) * ‖y - u‖ ^ 2 ≤ 0 := by linarith
      have hnorm0 : ‖y - u‖ ^ 2 = 0 := by
        have h1 : ‖y - u‖ ^ 2 ≤ 0 := by nlinarith [hc_pos]
        exact le_antisymm h1 (sq_nonneg _)
      exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hnorm0))
    have hu_loc_uniq :
        ∀ y : EnergySpace d T, y ∈ U → IsLocalLsfemMinimizer F f g (Vh i) y → y = u := by
      intro y hyU_mem hy_loc
      have hy_mem : y ∈ Vh i := ((isLocalLsfemMinimizer_def F f g (Vh i) y).mp hy_loc).1
      have hy_ballρ : y ∈ Metric.ball yStar ρ := hyU_mem.2
      have hstat_yu : firstOrderVariation F f g u (y - u) = 0 :=
        hu_stat (y - u) ((Vh i).sub_mem hy_mem hu_mem)
      have hstat_uy : firstOrderVariation F f g y (u - y) = 0 :=
        firstOrderVariation_eq_zero_of_isLocalLsfemMinimizer hF1 hy_loc (u - y)
          ((Vh i).sub_mem hu_mem hy_mem)
      have hq1 := lsfemObjective_add_quadratic_le_of_firstOrderVariation_eq_zero
        hF2 f g hu_ballρ hy_ballρ hcoerc hstat_yu
      have hq2 := lsfemObjective_add_quadratic_le_of_firstOrderVariation_eq_zero
        hF2 f g hy_ballρ hu_ballρ hcoerc hstat_uy
      have hnn : 0 ≤ (c / 2) * ‖u - y‖ ^ 2 := by positivity
      have hsq_le : (c / 2) * ‖y - u‖ ^ 2 ≤ 0 := by linarith
      have hnorm0 : ‖y - u‖ ^ 2 = 0 := by
        have h1 : ‖y - u‖ ^ 2 ≤ 0 := by nlinarith [hc_pos]
        exact le_antisymm h1 (sq_nonneg _)
      exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hnorm0))
    exact ⟨u, hu_min, hu_uniq, hu_loc_uniq, huO, huU, hu_err⟩
  refine ⟨C, hC_pos, ?_, ?_, ?_, ?_, ?_⟩
  · exact hcore.mono fun i ⟨u, hu_min, hu_uniq, _, _, _, _⟩ ↦ ⟨u, hu_min, hu_uniq⟩
  · exact hcore.mono fun i ⟨u, hu_min, hu_uniq, _, huO, _, _⟩ ↦
      ⟨u, ⟨huO, hu_min⟩, fun y hy ↦ hu_uniq y hy.2⟩
  · exact hcore.mono fun i ⟨u, _, hu_uniq, _, huO, _, hu_err⟩ y hy_min ↦ by
      rcases hu_uniq y hy_min with rfl
      exact ⟨huO, hu_err⟩
  · intro yh hyh_min
    have hnorm_bound : ∀ᶠ i in l,
        ‖yh i - yStar‖ ≤ C * ‖yStar - ((Vh i).starProjection yStar : EnergySpace d T)‖ := by
      filter_upwards [hcore, hyh_min] with i ⟨u, _, hu_uniq, _, _, _, hu_err⟩ hy_min
      rw [hu_uniq (yh i) hy_min]
      exact hu_err
    have h0 : Tendsto (fun i ↦ C * ‖yStar - ((Vh i).starProjection yStar : EnergySpace d T)‖)
        l (𝓝 0) := by
      simpa only [norm_zero, mul_zero] using ((hPih yStar).norm).const_mul C
    rw [tendsto_iff_norm_sub_tendsto_zero]
    exact squeeze_zero' (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _) hnorm_bound h0
  · refine ⟨U, hU_open, hyU, hUO, hcore.mono fun i ⟨u, hu_min, _, hu_loc_uniq, _, huU, _⟩ ↦
      ⟨u, ⟨huU, hu_min.isLocalLsfemMinimizer⟩, fun y hy ↦ hu_loc_uniq y hy.1 hy.2⟩⟩

/-- **Theorem `\label{Thm_convergence}` specialized to all `P₁` finite element subdivisions.**
Under `F ∈ C³`, strong solution `yStar`, Jacobian smallness `\eqref{eq_M_cond_recall}`, and any
open neighborhood `O` of `yStar`, there exist `hBar > 0` and `C > 0` such that for every strict
subdivision `P : IntervalSubdivision 0 T` with `P.mesh < hBar`, the `P₁`-`lsfem` problem has a
unique global minimizer `yh`, this minimizer lies in `O` with
`‖yh - yStar‖ ≤ C * ‖yStar - (p1Submodule P hP).starProjection yStar‖`, and there is an open
neighborhood `U ⊆ O` of `yStar` in which `yh` is also the unique local minimizer. -/
theorem lsfem_convergence_p1_mesh [NeZero d] {F : State d → State d} (hF : ContDiff ℝ 3 F)
    {f : StateL2 d T} {g : State d} {yStar : EnergySpace d T} (hy : IsStrongSolution F f g yStar)
    (hDF : sSup ((fun t : Icc (0 : ℝ) T ↦ ‖fderiv ℝ F (evalAtL t yStar)‖) '' Set.univ) <
      smallnessThreshold d T)
    {O : Set (EnergySpace d T)} (hO_open : IsOpen O) (hyO : yStar ∈ O) :
    ∃ hBar > 0, ∃ C > 0,
      (∀ (P : IntervalSubdivision 0 T) (hP : StrictMono P.pts), P.mesh < hBar →
        (∃! yh : EnergySpace d T, IsLsfemMinimizer F f g (p1Submodule P hP) yh) ∧
        (∃! yh : EnergySpace d T, yh ∈ O ∧ IsLsfemMinimizer F f g (p1Submodule P hP) yh) ∧
        ∀ yh : EnergySpace d T, IsLsfemMinimizer F f g (p1Submodule P hP) yh →
          yh ∈ O ∧
            ‖yh - yStar‖ ≤
              C * ‖yStar - ((p1Submodule P hP).starProjection yStar : EnergySpace d T)‖) ∧
      (∃ U : Set (EnergySpace d T), IsOpen U ∧ yStar ∈ U ∧ U ⊆ O ∧
        ∀ (P : IntervalSubdivision 0 T) (hP : StrictMono P.pts), P.mesh < hBar →
          ∃! yh : EnergySpace d T, yh ∈ U ∧ IsLocalLsfemMinimizer F f g (p1Submodule P hP) yh) := by
  let Subdiv := { P : IntervalSubdivision 0 T // StrictMono P.pts }
  let lMesh : Filter Subdiv := Filter.comap (fun P : Subdiv ↦ P.1.mesh) (𝓝 (0 : ℝ))
  have hPih : ∀ v : EnergySpace d T,
      Tendsto (fun P : Subdiv ↦
        v - ((p1Submodule P.1 P.2).starProjection v : EnergySpace d T)) lMesh (𝓝 0) := fun v ↦
    tendsto_sub_starProjection_p1Submodule (fun P : Subdiv ↦ P.1) (fun P : Subdiv ↦ P.2)
      tendsto_comap v
  obtain ⟨C, hC_pos, h1, h2, h3, _, U, hU_open, hyU, hUO, h4⟩ :=
    lsfem_convergence_of_subspaces hF hy hDF hO_open hyO
      (fun P : Subdiv ↦ p1Submodule P.1 P.2) hPih
  have hall : ∀ᶠ P : Subdiv in lMesh,
      ((∃! yh : EnergySpace d T, IsLsfemMinimizer F f g (p1Submodule P.1 P.2) yh) ∧
       (∃! yh : EnergySpace d T, yh ∈ O ∧ IsLsfemMinimizer F f g (p1Submodule P.1 P.2) yh) ∧
       ∀ yh : EnergySpace d T, IsLsfemMinimizer F f g (p1Submodule P.1 P.2) yh →
         yh ∈ O ∧
           ‖yh - yStar‖ ≤
             C * ‖yStar - ((p1Submodule P.1 P.2).starProjection yStar : EnergySpace d T)‖) ∧
      (∃! yh : EnergySpace d T, yh ∈ U ∧ IsLocalLsfemMinimizer F f g (p1Submodule P.1 P.2) yh) := by
    filter_upwards [h1, h2, h3, h4] with P hp1 hp2 hp3 hp4
    exact ⟨⟨hp1, hp2, hp3⟩, hp4⟩
  rw [Filter.eventually_comap] at hall
  obtain ⟨s, hs_nhds, hs_prop⟩ := hall.exists_mem
  obtain ⟨hBar, hhBar_pos, hhBar_sub⟩ := Metric.mem_nhds_iff.mp hs_nhds
  have hboth : ∀ (P : IntervalSubdivision 0 T) (hP : StrictMono P.pts), P.mesh < hBar →
      ((∃! yh : EnergySpace d T, IsLsfemMinimizer F f g (p1Submodule P hP) yh) ∧
       (∃! yh : EnergySpace d T, yh ∈ O ∧ IsLsfemMinimizer F f g (p1Submodule P hP) yh) ∧
       ∀ yh : EnergySpace d T, IsLsfemMinimizer F f g (p1Submodule P hP) yh →
         yh ∈ O ∧
           ‖yh - yStar‖ ≤
             C * ‖yStar - ((p1Submodule P hP).starProjection yStar : EnergySpace d T)‖) ∧
      (∃! yh : EnergySpace d T, yh ∈ U ∧ IsLocalLsfemMinimizer F f g (p1Submodule P hP) yh) := by
    intro P hP hmesh
    have hmem : P.mesh ∈ s := by
      apply hhBar_sub
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg P.mesh_nonneg]
      exact hmesh
    exact hs_prop P.mesh hmem ⟨P, hP⟩ rfl
  refine ⟨hBar, hhBar_pos, C, hC_pos, fun P hP hmesh ↦ (hboth P hP hmesh).1,
    ⟨U, hU_open, hyU, hUO, fun P hP hmesh ↦ (hboth P hP hmesh).2⟩⟩

/-- Convergence in `EnergySpace d T` (`\eqref{Eq_conv_Sect2}`) of any family of `P₁`-`lsfem`
minimizers along subdivisions with mesh size tending to zero. -/
theorem tendsto_lsfem_p1_of_tendsto_mesh [NeZero d] {ι : Type*} {l : Filter ι}
    {F : State d → State d} (hF : ContDiff ℝ 3 F) {f : StateL2 d T} {g : State d}
    {yStar : EnergySpace d T} (hy : IsStrongSolution F f g yStar)
    (hDF : sSup ((fun t : Icc (0 : ℝ) T ↦ ‖fderiv ℝ F (evalAtL t yStar)‖) '' Set.univ) <
      smallnessThreshold d T)
    (P : ι → IntervalSubdivision 0 T) (hP : ∀ i, StrictMono (P i).pts)
    (hmesh : Tendsto (fun i ↦ (P i).mesh) l (𝓝 0))
    (yh : ι → EnergySpace d T)
    (hyh : ∀ᶠ i in l, IsLsfemMinimizer F f g (p1Submodule (P i) (hP i)) (yh i)) :
    Tendsto yh l (𝓝 yStar) := by
  have hPih : ∀ v : EnergySpace d T,
      Tendsto (fun i ↦ v - ((p1Submodule (P i) (hP i)).starProjection v : EnergySpace d T))
        l (𝓝 0) :=
    tendsto_sub_starProjection_p1Submodule P hP hmesh
  obtain ⟨_, _, _, _, _, hconv, _⟩ :=
    lsfem_convergence_of_subspaces hF hy hDF isOpen_univ (Set.mem_univ yStar)
      (fun i ↦ p1Submodule (P i) (hP i)) hPih
  exact hconv yh hyh

end ConvergenceTheorem

/-! ### 5. Unconditional Combined Optimal `L²` Error Estimate -/

section CombinedErrorEstimate

variable {d : ℕ} {T : ℝ} [Fact ((0 : ℝ) < T)]

/-- **Theorem `\label{Thm_errest}` (`\eqref{Eq_errest_goal}`, unconditional combined `H¹` form).**
Combining Theorem `\label{Thm_convergence}` with `optimal_lsfem_error_estimate_of_ball`, under
`F ∈ C³`, `f = toL2L fH1`, strong solution `yStar`, Jacobian smallness `\eqref{eq_M_cond_recall}`,
radius `r > 0`, and Assumption `(A2)` bounds `\eqref{Eq1_in_A2}` and `\eqref{Eq2_in_A2}` on
`tubeSet yStar r`, there exist `hBar > 0` and `C > 0` such that for every strict subdivision
`P : IntervalSubdivision 0 T` with `P.mesh < hBar`, the `P₁`-`lsfem` problem has a unique global
minimizer `yh`, this minimizer satisfies `yh ∈ Metric.ball yStar r`, and
`‖toL2L yh - toL2L yStar‖ ≤ C * P.mesh ^ 2`. -/
theorem optimal_lsfem_error_estimate_combined [NeZero d] {F : State d → State d}
    (hF : ContDiff ℝ 3 F) (fH1 : EnergySpace d T) (g : State d) {yStar : EnergySpace d T}
    (hyStar : IsStrongSolution F (toL2L fH1) g yStar)
    (hDF_traj : sSup ((fun t : Icc (0 : ℝ) T ↦ ‖fderiv ℝ F (evalAtL t yStar)‖) '' Set.univ) <
      smallnessThreshold d T)
    {r : ℝ} (hr : 0 < r) {L : ℝ≥0} (hLip : LipschitzOnWith L F (tubeSet yStar r))
    (hLip_small : (L : ℝ) * T / Real.sqrt 2 < 1)
    (hDF_small : supFDerivOn F (tubeSet yStar r) < 1 / embL2Const d T) :
    ∃ hBar > 0, ∃ C > 0, ∀ (P : IntervalSubdivision 0 T) (hP : StrictMono P.pts),
      P.mesh < hBar →
        (∃! yh : EnergySpace d T, IsLsfemMinimizer F (toL2L fH1) g (p1Submodule P hP) yh) ∧
        ∀ yh : EnergySpace d T, IsLsfemMinimizer F (toL2L fH1) g (p1Submodule P hP) yh →
          yh ∈ Metric.ball yStar r ∧ ‖toL2L yh - toL2L yStar‖ ≤ C * P.mesh ^ 2 := by
  obtain ⟨hBar, hhBar_pos, _, _, hconv, _⟩ :=
    lsfem_convergence_p1_mesh hF hyStar hDF_traj Metric.isOpen_ball (Metric.mem_ball_self hr)
  obtain ⟨C, hC_pos, herr⟩ :=
    optimal_lsfem_error_estimate_of_ball hF fH1 g hyStar hr hLip hLip_small hDF_small
  refine ⟨hBar, hhBar_pos, C, hC_pos, fun P hP hmesh ↦ ?_⟩
  obtain ⟨huniq, _, hmem_bound⟩ := hconv P hP hmesh
  refine ⟨huniq, fun yh hyh ↦ ?_⟩
  have hyh_ball : yh ∈ Metric.ball yStar r := (hmem_bound yh hyh).1
  exact ⟨hyh_ball, herr P hP yh hyh.isLocalLsfemMinimizer hyh_ball⟩

/-- **Theorem `\label{Thm_errest}` (`\eqref{Eq_errest_goal}`, unconditional Assumptions `(A1)` and
`(A2)` AC forcing form).**
Given `fFun : [0, T] → ℝ^d` absolutely continuous with `deriv fFun ∈ L²(0, T; ℝ^d)`, `F ∈ C³`,
strong solution `yStar`, Jacobian smallness `\eqref{eq_M_cond_recall}`, `r > 0`, and Assumption
`(A2)` bounds `\eqref{Eq1_in_A2}` and `\eqref{Eq2_in_A2}` on `tubeSet yStar r`, there exist
`hBar > 0` and `C > 0` such that for every strict subdivision `P : IntervalSubdivision 0 T` with
`P.mesh < hBar`, the `P₁`-`lsfem` problem has a unique global minimizer `yh`, this minimizer lies
in `Metric.ball yStar r`, and `‖toL2L yh - toL2L yStar‖ ≤ C * P.mesh ^ 2`. -/
theorem optimal_lsfem_error_estimate_of_ac_combined [NeZero d] {F : State d → State d}
    (hF : ContDiff ℝ 3 F) {fFun : ℝ → State d}
    (hf : AbsolutelyContinuousOnInterval fFun 0 T)
    (hderiv : MemLp (deriv fFun) 2 (volume.restrict (Ioo (0 : ℝ) T))) (g : State d)
    (yStar : EnergySpace d T) :
    let hf_mem := memLp_two_Ioo_of_continuousOn_Icc (hf.continuousOn.mono Icc_subset_uIcc)
    let fLp : StateL2 d T := hf_mem.toLp fFun
    IsStrongSolution F fLp g yStar →
      sSup ((fun t : Icc (0 : ℝ) T ↦ ‖fderiv ℝ F (evalAtL t yStar)‖) '' Set.univ) <
        smallnessThreshold d T →
      ∀ {r : ℝ}, 0 < r → ∀ {L : ℝ≥0},
        LipschitzOnWith L F (tubeSet yStar r) → (L : ℝ) * T / Real.sqrt 2 < 1 →
        supFDerivOn F (tubeSet yStar r) < 1 / embL2Const d T →
        ∃ hBar > 0, ∃ C > 0, ∀ (P : IntervalSubdivision 0 T) (hP : StrictMono P.pts),
          P.mesh < hBar →
            (∃! yh : EnergySpace d T, IsLsfemMinimizer F fLp g (p1Submodule P hP) yh) ∧
            ∀ yh : EnergySpace d T, IsLsfemMinimizer F fLp g (p1Submodule P hP) yh →
              yh ∈ Metric.ball yStar r ∧ ‖toL2L yh - toL2L yStar‖ ≤ C * P.mesh ^ 2 := by
  dsimp only
  intro hyStar hDF_traj r hr L hLip hLip_small hDF_small
  let fH1 : EnergySpace d T := ofAbsolutelyContinuous hf hderiv
  have hf_eq : toL2L fH1 =
      (memLp_two_Ioo_of_continuousOn_Icc (hf.continuousOn.mono Icc_subset_uIcc)).toLp fFun :=
    toL2L_ofAbsolutelyContinuous hf hderiv
  rw [← hf_eq] at hyStar ⊢
  exact optimal_lsfem_error_estimate_combined hF fH1 g hyStar hDF_traj hr hLip hLip_small hDF_small

end CombinedErrorEstimate

end Papers.arxiv_2109_15133

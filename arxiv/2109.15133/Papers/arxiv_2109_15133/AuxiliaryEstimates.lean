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
public import Papers.arxiv_2109_15133.Formulation
public import Papers.arxiv_2109_15133.Variations

import Mathlib.Analysis.Calculus.ContDiff.Operations
import TauCeti.MeasureTheory.Function.L2Space
import TauCeti.MeasureTheory.Function.Lp.Norm
import TauCeti.MeasureTheory.Integral.Bochner.CauchySchwarz

/-!
# Auxiliary Linearized Problems, Tube Constants, and Geometric Orthogonality

This module formalizes the Section 3 preliminaries of Chung–Krueger–Liu (`arXiv:2109.15133v1`),
including the smallness threshold constants from the nonsingularity condition, the trajectory
tube `tubeSet`, derivative suprema over bounded sets, the linear `F = 0` error estimate, the
piecewise linear interpolation and projection error bounds, the auxiliary linearized ODE system
`auxSol` and its `H²` regularity, the Jacobian Volterra operator `gammaOp` (`gammaCLM`), and the
geometric orthogonality identity reformulating the discrete first-order optimality condition.

## Main declarations

* Smallness constants and trajectory tube: `smallnessThresholdSq`, `smallnessThreshold`,
  `smallnessThresholdSq_pos`, `smallnessThreshold_pos`,
  `smallnessThreshold_lt_inv_two_embL2Const`, `tubeSet`, `mem_tubeSet_iff`,
  `evalAtL_mem_tubeSet_self`, `evalAtL_mem_tubeSet_of_mem_ball`, `evalExt_mem_tubeSet_of_mem_ball`,
  `isBounded_tubeSet`, `nonempty_tubeSet`, `supFDerivOn`, `supFDeriv2On`,
  `bddAbove_norm_fderiv_image_tubeSet`, `bddAbove_norm_fderiv2_image_tubeSet`.
* Linear `F = 0` and piecewise linear projection estimates: `linear_lsfem_error_estimate_of_h1`,
  `linear_lsfem_error_estimate_of_ac`, `norm_sub_starProjection_le_norm_weakDerivL_sub_p1Interp`,
  `projection_linearFE_estimates`.
* Auxiliary linearized systems: `auxSol`, `auxLsfemSol`, `weakDerivL_auxSol`, `evalLeftL_auxSol`,
  `evalAtL_auxSol`, `auxSol_eq_self_of_isStrongSolution`, `isLsfemMinimizer_auxLsfemSol`,
  `auxSol_mem_intervalH2Submodule`, `secondWeakDeriv_auxSol_ae_eq`,
  `norm_toL2L_auxSol_sub_auxLsfemSol_le`.
* Jacobian Volterra operator and geometric orthogonality: `gammaOp`, `gammaCLM`,
  `evalLeftL_gammaOp`, `weakDerivL_gammaOp_ae_eq`, `evalAtL_gammaOp`, `norm_gammaOp_le`,
  `inner_sub_auxSol_sub_gammaOp_eq_firstOrderVariation`,
  `geometric_orthogonality_of_isLocalLsfemMinimizer`,
  `geometric_orthogonality_of_isLsfemMinimizer`, `geometric_orthogonality_rearranged`.

## Source correspondence

`lsfem_arXiv.tex` (`arXiv:2109.15133v1`):
* Section 3 & Appendix A/B (`\label{Sect_theory_err_estimates}`, lines 368–522, 1065–1068,
  1132–1146): smallness
  thresholds, trajectory tube, Lemma `\label{Lem_errest_F=0}`, Lemma
  `\label{Lem_projection_linearFE}` and `\label{Eq_projection_vs_interpolation}`, auxiliary
  systems, Jacobian Volterra operator, and
  Lemma `\label{Lem_geometric_property}`.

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

private lemma norm_sub_starProjection_le_of_mem {d : ℕ} {T : ℝ} [Fact ((0 : ℝ) < T)]
    (V : Submodule ℝ (EnergySpace d T)) [CompleteSpace V] (u : EnergySpace d T)
    {v : EnergySpace d T} (hv : v ∈ V) :
    ‖u - (V.starProjection u : EnergySpace d T)‖ ≤ ‖u - v‖ := by
  have horth : ⟪u - V.starProjection u, V.starProjection u - v⟫_ℝ = 0 :=
    Submodule.starProjection_inner_eq_zero u _
      (V.sub_mem (V.starProjection_apply_mem u) hv)
  have hsq : ‖u - v‖ ^ 2 =
      ‖u - (V.starProjection u : EnergySpace d T)‖ ^ 2 +
        ‖(V.starProjection u : EnergySpace d T) - v‖ ^ 2 := by
    have hsplit : u - v = (u - V.starProjection u) + (V.starProjection u - v) := by abel
    rw [hsplit, norm_add_sq_real, horth]; ring
  nlinarith [norm_nonneg (u - (V.starProjection u : EnergySpace d T)), norm_nonneg (u - v),
    sq_nonneg ‖(V.starProjection u : EnergySpace d T) - v‖]

end PrivateHelpers

/-! ### 1. Smallness Threshold Constants, Trajectory Tube, and Derivative Suprema -/

section SmallnessAndTube

/-- Squared smallness threshold from the nonsingularity bound (`\eqref{eq_M_cond}`). -/
def smallnessThresholdSq (d : ℕ) (T : ℝ) [Fact ((0 : ℝ) < T)] : ℝ :=
  1 / (2 * T ^ 2 + T + embL2Const d T ^ 2 +
    Real.sqrt ((2 * T ^ 2 + T + embL2Const d T ^ 2) ^ 2 +
      2 * T * embL2Const d T ^ 2 * (1 + 2 * T)))

/-- Unfolding identity for `smallnessThresholdSq`. -/
theorem smallnessThresholdSq_def (d : ℕ) (T : ℝ) [Fact ((0 : ℝ) < T)] :
    smallnessThresholdSq d T =
      1 / (2 * T ^ 2 + T + embL2Const d T ^ 2 +
        Real.sqrt ((2 * T ^ 2 + T + embL2Const d T ^ 2) ^ 2 +
          2 * T * embL2Const d T ^ 2 * (1 + 2 * T))) := by rfl

/-- Smallness threshold on `‖DF(y_*(t))‖` (`\eqref{eq_M_cond_recall}`). -/
def smallnessThreshold (d : ℕ) (T : ℝ) [Fact ((0 : ℝ) < T)] : ℝ :=
  Real.sqrt (smallnessThresholdSq d T)

/-- Unfolding identity for `smallnessThreshold`. -/
theorem smallnessThreshold_def (d : ℕ) (T : ℝ) [Fact ((0 : ℝ) < T)] :
    smallnessThreshold d T = Real.sqrt (smallnessThresholdSq d T) := by rfl

/-- Positivity of `smallnessThresholdSq d T`. -/
theorem smallnessThresholdSq_pos (d : ℕ) (T : ℝ) [Fact ((0 : ℝ) < T)] :
    0 < smallnessThresholdSq d T := by
  have hT : (0 : ℝ) < T := Fact.out
  have h1 : 0 < 2 * T ^ 2 + T + embL2Const d T ^ 2 := by positivity
  have h2 : 0 ≤ Real.sqrt ((2 * T ^ 2 + T + embL2Const d T ^ 2) ^ 2 +
      2 * T * embL2Const d T ^ 2 * (1 + 2 * T)) := Real.sqrt_nonneg _
  rw [smallnessThresholdSq_def]
  exact div_pos one_pos (by linarith)

/-- Positivity of `smallnessThreshold d T`. -/
theorem smallnessThreshold_pos (d : ℕ) (T : ℝ) [Fact ((0 : ℝ) < T)] :
    0 < smallnessThreshold d T := by
  rw [smallnessThreshold_def]
  exact Real.sqrt_pos.mpr (smallnessThresholdSq_pos d T)

/-- Comparison `smallnessThreshold d T < 1 / (2 * embL2Const d T)` whenever `d ≠ 0`. -/
theorem smallnessThreshold_lt_inv_two_embL2Const (d : ℕ) (T : ℝ) [Fact ((0 : ℝ) < T)]
    [NeZero d] :
    smallnessThreshold d T < 1 / (2 * embL2Const d T) := by
  have hT : (0 : ℝ) < T := Fact.out
  have hc_pos : 0 < embL2Const d T := embL2Const_pos
  let c : ℝ := embL2Const d T
  let A : ℝ := 2 * T ^ 2 + T + c ^ 2
  let B : ℝ := 2 * T * c ^ 2 * (1 + 2 * T)
  have hc_sq_le : c ^ 2 ≤ T + T ^ 2 / 2 := by
    have h1 := pow_le_pow_left₀ (embL2Const_nonneg (d := d) (T := T))
      (embL2Const_le (d := d) (T := T)) 2
    rwa [Real.sq_sqrt (by positivity)] at h1
  have hA_gt : 2 * c ^ 2 < A := by
    dsimp only [A]
    have hT2 : 0 < 3 / 2 * T ^ 2 := by positivity
    linarith
  have hB_pos : 0 < B := by dsimp only [B]; positivity
  have hA_pos : 0 < A := by dsimp only [A]; positivity
  have hsqrt_gt : A < Real.sqrt (A ^ 2 + B) := by
    have hlt : A ^ 2 < A ^ 2 + B := by linarith
    calc A = Real.sqrt (A ^ 2) := (Real.sqrt_sq hA_pos.le).symm
      _ < Real.sqrt (A ^ 2 + B) := Real.sqrt_lt_sqrt (sq_nonneg A) hlt
  have hden_gt : 4 * c ^ 2 < A + Real.sqrt (A ^ 2 + B) := by linarith
  have hsq_lt : smallnessThresholdSq d T < (1 / (2 * c)) ^ 2 := by
    rw [smallnessThresholdSq_def]
    have heq : (1 / (2 * c)) ^ 2 = 1 / (4 * c ^ 2) := by ring
    rw [heq]
    exact one_div_lt_one_div_of_lt (by positivity) hden_gt
  rw [smallnessThreshold_def, ← Real.sqrt_sq (by positivity : 0 ≤ 1 / (2 * c))]
  exact Real.sqrt_lt_sqrt (smallnessThresholdSq_pos d T).le hsq_lt

section TubeAndSuprema

variable {d : ℕ} {T : ℝ} [Fact ((0 : ℝ) < T)]

/-- Trajectory tube `\mathfrak{B} ⊂ ℝ^d` of radius `embContConst d T * r` around `yStar`. -/
def tubeSet (yStar : EnergySpace d T) (r : ℝ) : Set (State d) :=
  ⋃ t : Icc (0 : ℝ) T, Metric.ball (evalAtL t yStar) (embContConst d T * r)

/-- Unfolding identity for `tubeSet`. -/
theorem tubeSet_def (yStar : EnergySpace d T) (r : ℝ) :
    tubeSet yStar r =
      ⋃ t : Icc (0 : ℝ) T, Metric.ball (evalAtL t yStar) (embContConst d T * r) := by
  rfl

/-- Membership characterization for `tubeSet yStar r`. -/
@[simp]
theorem mem_tubeSet_iff {yStar : EnergySpace d T} {r : ℝ} {p : State d} :
    p ∈ tubeSet yStar r ↔ ∃ t : Icc (0 : ℝ) T, ‖p - evalAtL t yStar‖ < embContConst d T * r := by
  simp only [tubeSet_def, Set.mem_iUnion, Metric.mem_ball, dist_eq_norm]

/-- Every point on the center trajectory `yStar` belongs to `tubeSet yStar r` when `d ≠ 0` and
`0 < r`. -/
theorem evalAtL_mem_tubeSet_self [NeZero d] (yStar : EnergySpace d T) {r : ℝ} (hr : 0 < r)
    (t : Icc (0 : ℝ) T) :
    evalAtL t yStar ∈ tubeSet yStar r := by
  rw [mem_tubeSet_iff]
  refine ⟨t, ?_⟩
  rw [sub_self, norm_zero]
  exact mul_pos embContConst_pos hr

/-- Every trajectory `y ∈ Metric.ball yStar r` stays inside `tubeSet yStar r` pointwise on `[0,
T]`. -/
theorem evalAtL_mem_tubeSet_of_mem_ball [NeZero d] {yStar y : EnergySpace d T} {r : ℝ}
    (hy : y ∈ Metric.ball yStar r) (t : Icc (0 : ℝ) T) :
    evalAtL t y ∈ tubeSet yStar r := by
  rw [mem_tubeSet_iff]
  refine ⟨t, ?_⟩
  have hy_norm : ‖y - yStar‖ < r := by simpa only [Metric.mem_ball, dist_eq_norm] using hy
  calc ‖evalAtL t y - evalAtL t yStar‖
      = ‖evalAtL t (y - yStar)‖ := by rw [map_sub]
    _ ≤ embContConst d T * ‖y - yStar‖ := norm_evalAtL_le_embContConst t (y - yStar)
    _ < embContConst d T * r := mul_lt_mul_of_pos_left hy_norm embContConst_pos

/-- Clamped-time version of `evalAtL_mem_tubeSet_of_mem_ball`: `evalExt y t ∈ tubeSet yStar r` for
all `t : ℝ`. -/
theorem evalExt_mem_tubeSet_of_mem_ball [NeZero d] {yStar y : EnergySpace d T} {r : ℝ}
    (hy : y ∈ Metric.ball yStar r) (t : ℝ) :
    evalExt y t ∈ tubeSet yStar r := by
  rw [evalExt_def]
  exact evalAtL_mem_tubeSet_of_mem_ball hy _

/-- Boundedness of `tubeSet yStar r` in `State d`. -/
theorem isBounded_tubeSet (yStar : EnergySpace d T) (r : ℝ) :
    Bornology.IsBounded (tubeSet yStar r) := by
  let R : ℝ := max (embContConst d T * r) 0 + embContConst d T * ‖yStar‖
  refine (Metric.isBounded_closedBall (x := (0 : State d)) (r := R)).subset fun p hp ↦ ?_
  obtain ⟨t, ht⟩ := mem_tubeSet_iff.mp hp
  change dist p (0 : State d) ≤ R
  rw [dist_zero_right]
  calc ‖p‖ = ‖(p - evalAtL t yStar) + evalAtL t yStar‖ := by abel_nf
    _ ≤ ‖p - evalAtL t yStar‖ + ‖evalAtL t yStar‖ := norm_add_le _ _
    _ ≤ max (embContConst d T * r) 0 + embContConst d T * ‖yStar‖ :=
        add_le_add (ht.le.trans (le_max_left _ _)) (norm_evalAtL_le_embContConst t yStar)

/-- Nonemptiness of `tubeSet yStar r` whenever `d ≠ 0` and `0 < r`. -/
theorem nonempty_tubeSet [NeZero d] (yStar : EnergySpace d T) {r : ℝ} (hr : 0 < r) :
    (tubeSet yStar r).Nonempty :=
  ⟨evalAtL (leftEndpoint 0 T) yStar, evalAtL_mem_tubeSet_self yStar hr (leftEndpoint 0 T)⟩

/-- Supremum `\sup_{z ∈ B} ‖DF(z)‖_{op}` over `B ⊆ State d`. -/
def supFDerivOn (F : State d → State d) (B : Set (State d)) : ℝ :=
  sSup ((fun z ↦ ‖fderiv ℝ F z‖) '' B)

/-- Unfolding identity for `supFDerivOn`. -/
theorem supFDerivOn_def (F : State d → State d) (B : Set (State d)) :
    supFDerivOn F B = sSup ((fun z ↦ ‖fderiv ℝ F z‖) '' B) := by rfl

/-- Supremum `\sup_{z ∈ B} ‖D²F(z)‖` over `B ⊆ State d`. -/
def supFDeriv2On (F : State d → State d) (B : Set (State d)) : ℝ :=
  sSup ((fun z ↦ ‖fderiv ℝ (fderiv ℝ F) z‖) '' B)

/-- Unfolding identity for `supFDeriv2On`. -/
theorem supFDeriv2On_def (F : State d → State d) (B : Set (State d)) :
    supFDeriv2On F B = sSup ((fun z ↦ ‖fderiv ℝ (fderiv ℝ F) z‖) '' B) := by rfl

/-- Boundedness above of `{‖DF(z)‖ : z ∈ tubeSet yStar r}` for `C¹` vector fields `F`. -/
theorem bddAbove_norm_fderiv_image_tubeSet {F : State d → State d} (hF : ContDiff ℝ 1 F)
    (yStar : EnergySpace d T) (r : ℝ) :
    BddAbove ((fun z ↦ ‖fderiv ℝ F z‖) '' tubeSet yStar r) := by
  obtain ⟨R, hR⟩ := (isBounded_tubeSet yStar r).subset_closedBall (0 : State d)
  obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : State d) R).exists_bound_of_continuousOn
    (hF.continuous_fderiv one_ne_zero).continuousOn
  refine ⟨C, ?_⟩
  rintro _ ⟨z, hz, rfl⟩
  simpa only [Real.norm_eq_abs, abs_norm] using hC z (hR hz)

/-- Boundedness above of `{‖D²F(z)‖ : z ∈ tubeSet yStar r}` for `C²` vector fields `F`. -/
theorem bddAbove_norm_fderiv2_image_tubeSet {F : State d → State d} (hF : ContDiff ℝ 2 F)
    (yStar : EnergySpace d T) (r : ℝ) :
    BddAbove ((fun z ↦ ‖fderiv ℝ (fderiv ℝ F) z‖) '' tubeSet yStar r) := by
  obtain ⟨R, hR⟩ := (isBounded_tubeSet yStar r).subset_closedBall (0 : State d)
  have hDF : ContDiff ℝ 1 (fderiv ℝ F) := hF.fderiv_right (by norm_num)
  obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : State d) R).exists_bound_of_continuousOn
    (hDF.continuous_fderiv one_ne_zero).continuousOn
  refine ⟨C, ?_⟩
  rintro _ ⟨z, hz, rfl⟩
  simpa only [Real.norm_eq_abs, abs_norm] using hC z (hR hz)

/-- Pointwise Jacobian norm bound `‖fderiv ℝ F z‖ ≤ supFDerivOn F B`. -/
theorem norm_fderiv_le_supFDerivOn {F : State d → State d} {B : Set (State d)}
    (hbdd : BddAbove ((fun z ↦ ‖fderiv ℝ F z‖) '' B)) {z : State d} (hz : z ∈ B) :
    ‖fderiv ℝ F z‖ ≤ supFDerivOn F B :=
  le_csSup hbdd ⟨z, hz, rfl⟩

/-- Pointwise Hessian norm bound `‖fderiv ℝ (fderiv ℝ F) z‖ ≤ supFDeriv2On F B`. -/
theorem norm_fderiv2_le_supFDeriv2On {F : State d → State d} {B : Set (State d)}
    (hbdd : BddAbove ((fun z ↦ ‖fderiv ℝ (fderiv ℝ F) z‖) '' B)) {z : State d} (hz : z ∈ B) :
    ‖fderiv ℝ (fderiv ℝ F) z‖ ≤ supFDeriv2On F B :=
  le_csSup hbdd ⟨z, hz, rfl⟩

/-- Jacobian norm bound on `tubeSet yStar r` for `C¹` vector fields `F`. -/
theorem norm_fderiv_le_supFDerivOn_tubeSet {F : State d → State d} (hF : ContDiff ℝ 1 F)
    {yStar : EnergySpace d T} {r : ℝ} {z : State d} (hz : z ∈ tubeSet yStar r) :
    ‖fderiv ℝ F z‖ ≤ supFDerivOn F (tubeSet yStar r) :=
  norm_fderiv_le_supFDerivOn (bddAbove_norm_fderiv_image_tubeSet hF yStar r) hz

/-- Hessian norm bound on `tubeSet yStar r` for `C²` vector fields `F`. -/
theorem norm_fderiv2_le_supFDeriv2On_tubeSet {F : State d → State d} (hF : ContDiff ℝ 2 F)
    {yStar : EnergySpace d T} {r : ℝ} {z : State d} (hz : z ∈ tubeSet yStar r) :
    ‖fderiv ℝ (fderiv ℝ F) z‖ ≤ supFDeriv2On F (tubeSet yStar r) :=
  norm_fderiv2_le_supFDeriv2On (bddAbove_norm_fderiv2_image_tubeSet hF yStar r) hz

/-- Nonnegativity of `supFDerivOn F B`. -/
theorem supFDerivOn_nonneg (F : State d → State d) (B : Set (State d)) :
    0 ≤ supFDerivOn F B := by
  rw [supFDerivOn_def]
  exact Real.sSup_nonneg (fun _ ⟨_, _, h⟩ ↦ h ▸ norm_nonneg _)

/-- Nonnegativity of `supFDeriv2On F B`. -/
theorem supFDeriv2On_nonneg (F : State d → State d) (B : Set (State d)) :
    0 ≤ supFDeriv2On F B := by
  rw [supFDeriv2On_def]
  exact Real.sSup_nonneg (fun _ ⟨_, _, h⟩ ↦ h ▸ norm_nonneg _)

end TubeAndSuprema

end SmallnessAndTube

/-! ### 2. Linear `F = 0` Error Estimate and Piecewise Linear Projection Estimates -/

section LinearAndProjectionEstimates

variable {d : ℕ} {T : ℝ} [Fact ((0 : ℝ) < T)]

/-- Identification `toL2L (ofAbsolutelyContinuous hf hderiv) = hf_mem.toLp fFun` on `(0, T)`. -/
theorem toL2L_ofAbsolutelyContinuous {fFun : ℝ → State d}
    (hf : AbsolutelyContinuousOnInterval fFun 0 T)
    (hderiv : MemLp (deriv fFun) 2 (volume.restrict (Ioo (0 : ℝ) T))) :
    toL2L (ofAbsolutelyContinuous hf hderiv) =
      (memLp_two_Ioo_of_continuousOn_Icc (hf.continuousOn.mono Icc_subset_uIcc)).toLp fFun := by
  have hT : (0 : ℝ) < T := Fact.out
  let hf_mem := memLp_two_Ioo_of_continuousOn_Icc (hf.continuousOn.mono Icc_subset_uIcc)
  apply Lp.ext
  filter_upwards [toL2L_ae_eq_toContinuousMapL (ofAbsolutelyContinuous hf hderiv),
    hf_mem.coeFn_toLp, ae_restrict_mem measurableSet_Ioo] with t ht1 ht2 ht_mem
  rw [ht1, ht2, toContinuousMapL_ofAbsolutelyContinuous]
  dsimp only [ContinuousMap.coe_mk]
  rw [Set.domRestrict_apply, projIcc_of_mem hT.le (Ioo_subset_Icc_self ht_mem)]

/-- Direct `H¹` version of Lemma `\label{Lem_errest_F=0}` with explicit constant `1`: for
`f : EnergySpace d T`, the linear exact solution `yTilde = linearExactSol (toL2L f) g` belongs to
`H²(0, T; ℝ^d)`, its unique `P₁`-`lsfem` minimizer is `(p1Submodule P hP).starProjection yTilde`,
and the `L²` error is bounded by `1 * P.mesh ^ 2 * ‖secondWeakDeriv yTilde‖`. -/
theorem linear_lsfem_error_estimate_of_h1 (f : EnergySpace d T) (g : State d) :
    let yTilde := linearExactSol (toL2L f) g
    yTilde ∈ intervalH2Submodule (State d) 0 T ∧
      secondWeakDeriv yTilde = weakDerivL f ∧
      ∀ (P : IntervalSubdivision 0 T) (hP : StrictMono P.pts),
        (IsLsfemMinimizer 0 (toL2L f) g (p1Submodule P hP)
            ((p1Submodule P hP).starProjection yTilde : EnergySpace d T) ∧
          ∀ y : EnergySpace d T, IsLsfemMinimizer 0 (toL2L f) g (p1Submodule P hP) y →
            y = ((p1Submodule P hP).starProjection yTilde : EnergySpace d T)) ∧
        ‖toL2L yTilde -
            toL2L ((p1Submodule P hP).starProjection yTilde : EnergySpace d T)‖ ≤
          1 * P.mesh ^ 2 * ‖secondWeakDeriv yTilde‖ := by
  dsimp only
  have hH2 := volterraPrimitive_toL2L_mem_intervalH2Submodule f g
  rw [← linearExactSol_def] at hH2
  refine ⟨hH2.1, hH2.2, fun P hP ↦ ⟨⟨?_, fun y hy ↦ ?_⟩, ?_⟩⟩
  · exact (isLsfemMinimizer_zero_iff_eq_starProjection (toL2L f) g (p1Submodule P hP) _).mpr rfl
  · exact (isLsfemMinimizer_zero_iff_eq_starProjection (toL2L f) g (p1Submodule P hP) y).mp hy
  · rw [one_mul]
    exact norm_toL2L_sub_starProjection_p1Submodule_le P hP hH2.1

/-- **Lemma `\label{Lem_errest_F=0}`.** For an absolutely continuous forcing `fFun : [0, T] → ℝ^d`
with `deriv fFun ∈ L²(0, T; ℝ^d)`, the linear (`F = 0`) exact solution `yTilde` belongs to
`H²(0, T; ℝ^d)`, its unique `P₁`-`lsfem` minimizer on any strict subdivision `P` is the orthogonal
projection `(p1Submodule P hP).starProjection yTilde`, and the `L²` error satisfies
`‖toL2L yTilde - toL2L (Π_h yTilde)‖ ≤ C * P.mesh ^ 2 * ‖secondWeakDeriv yTilde‖`. -/
theorem linear_lsfem_error_estimate_of_ac {fFun : ℝ → State d}
    (hf : AbsolutelyContinuousOnInterval fFun 0 T)
    (hderiv : MemLp (deriv fFun) 2 (volume.restrict (Ioo (0 : ℝ) T))) (g : State d) :
    let hf_mem := memLp_two_Ioo_of_continuousOn_Icc (hf.continuousOn.mono Icc_subset_uIcc)
    let fLp : StateL2 d T := hf_mem.toLp fFun
    let yTilde : EnergySpace d T := linearExactSol fLp g
    yTilde ∈ intervalH2Submodule (State d) 0 T ∧
      (∀ (P : IntervalSubdivision 0 T) (hP : StrictMono P.pts),
        IsLsfemMinimizer 0 fLp g (p1Submodule P hP)
            ((p1Submodule P hP).starProjection yTilde : EnergySpace d T) ∧
          ∀ y : EnergySpace d T, IsLsfemMinimizer 0 fLp g (p1Submodule P hP) y →
            y = ((p1Submodule P hP).starProjection yTilde : EnergySpace d T)) ∧
      ∃ C > 0, ∀ (P : IntervalSubdivision 0 T) (hP : StrictMono P.pts),
        ‖toL2L yTilde - toL2L ((p1Submodule P hP).starProjection yTilde : EnergySpace d T)‖ ≤
          C * P.mesh ^ 2 * ‖secondWeakDeriv yTilde‖ := by
  dsimp only
  let fH1 : EnergySpace d T := ofAbsolutelyContinuous hf hderiv
  have hf_eq : toL2L fH1 =
      (memLp_two_Ioo_of_continuousOn_Icc (hf.continuousOn.mono Icc_subset_uIcc)).toLp fFun :=
    toL2L_ofAbsolutelyContinuous hf hderiv
  have h1 := linear_lsfem_error_estimate_of_h1 fH1 g
  rw [hf_eq] at h1
  refine ⟨h1.1, fun P hP ↦ (h1.2.2 P hP).1, 1, zero_lt_one, fun P hP ↦ (h1.2.2 P hP).2⟩

/-- Projection vs. interpolation energy bound (`\eqref{Eq_projection_vs_interpolation}`):
`‖u - Π_h u‖_X ≤ ‖u' - (I_h u)'‖_{L²}`. -/
theorem norm_sub_starProjection_le_norm_weakDerivL_sub_p1Interp (P : IntervalSubdivision 0 T)
    (hP : StrictMono P.pts) (u : EnergySpace d T) :
    ‖u - ((p1Submodule P hP).starProjection u : EnergySpace d T)‖ ≤
      ‖weakDerivL u - weakDerivL (p1Interp P hP u)‖ := by
  calc ‖u - ((p1Submodule P hP).starProjection u : EnergySpace d T)‖
      ≤ ‖u - p1Interp P hP u‖ :=
        norm_sub_starProjection_le_of_mem (p1Submodule P hP) u (p1Interp_mem_p1Submodule P hP u)
    _ = ‖weakDerivL u - weakDerivL (p1Interp P hP u)‖ := norm_sub_p1Interp_eq P hP u

/-- **Lemma `\label{Lem_projection_linearFE}`.** Optimal `P₁` interpolation and orthogonal
projection error bounds in `L²` and `X` for every `u ∈ H²(0, T; ℝ^d)`. -/
theorem projection_linearFE_estimates :
    ∃ C > 0, ∀ (P : IntervalSubdivision 0 T) (hP : StrictMono P.pts) (u : EnergySpace d T),
      u ∈ intervalH2Submodule (State d) 0 T →
      ‖toL2L u - toL2L (p1Interp P hP u)‖ ≤ C * P.mesh ^ 2 * ‖secondWeakDeriv u‖ ∧
        ‖weakDerivL u - weakDerivL (p1Interp P hP u)‖ ≤ C * P.mesh * ‖secondWeakDeriv u‖ ∧
        ‖u - ((p1Submodule P hP).starProjection u : EnergySpace d T)‖ ≤
          C * P.mesh * ‖secondWeakDeriv u‖ := by
  refine ⟨1, zero_lt_one, fun P hP u hu ↦ ⟨?_, ?_, ?_⟩⟩
  · simpa only [one_mul] using norm_toL2L_sub_p1Interp_le P hP hu
  · simpa only [one_mul] using norm_weakDerivL_sub_p1Interp_le P hP hu
  · simpa only [one_mul] using norm_sub_starProjection_p1Submodule_le P hP hu

end LinearAndProjectionEstimates

/-! ### 3. Auxiliary Linearized Systems and `H²` Regularity -/

section AuxiliaryLinearizedSystems

variable {d : ℕ} {T : ℝ} [Fact ((0 : ℝ) < T)]

/-- Exact solution `w_*[y]` of the auxiliary linearized IVP `w' = F(y) + f`, `w(0) = g`
(`\eqref{Eq_nonlinear_modified}`, `\eqref{Eq_nonlinear_modified2}`). -/
def auxSol (F : State d → State d) (f : StateL2 d T) (g : State d) (y : EnergySpace d T) :
    EnergySpace d T :=
  linearExactSol (composeL2 F y + f) g

/-- Unfolding identity for `auxSol`. -/
theorem auxSol_def (F : State d → State d) (f : StateL2 d T) (g : State d)
    (y : EnergySpace d T) :
    auxSol F f g y = linearExactSol (composeL2 F y + f) g := by rfl

/-- Discrete `P₁`-`lsfem` approximation `w^h_*[y] = Π_V (w_*[y])` of the auxiliary linearized
system on a closed subspace `V`. -/
def auxLsfemSol (F : State d → State d) (f : StateL2 d T) (g : State d)
    (V : Submodule ℝ (EnergySpace d T)) [CompleteSpace V] (y : EnergySpace d T) :
    EnergySpace d T :=
  V.starProjection (auxSol F f g y)

/-- Unfolding identity for `auxLsfemSol`. -/
theorem auxLsfemSol_def (F : State d → State d) (f : StateL2 d T) (g : State d)
    (V : Submodule ℝ (EnergySpace d T)) [CompleteSpace V] (y : EnergySpace d T) :
    auxLsfemSol F f g V y = V.starProjection (auxSol F f g y) := by rfl

/-- Subspace membership `auxLsfemSol F f g V y ∈ V`. -/
theorem auxLsfemSol_mem (F : State d → State d) (f : StateL2 d T) (g : State d)
    (V : Submodule ℝ (EnergySpace d T)) [CompleteSpace V] (y : EnergySpace d T) :
    auxLsfemSol F f g V y ∈ V :=
  V.starProjection_apply_mem (auxSol F f g y)

@[simp]
theorem weakDerivL_auxSol (F : State d → State d) (f : StateL2 d T) (g : State d)
    (y : EnergySpace d T) :
    weakDerivL (auxSol F f g y) = composeL2 F y + f := by
  rw [auxSol_def, weakDerivL_linearExactSol]

@[simp]
theorem evalLeftL_auxSol (F : State d → State d) (f : StateL2 d T) (g : State d)
    (y : EnergySpace d T) :
    evalLeftL (auxSol F f g y) = g := by
  rw [auxSol_def, evalLeftL_linearExactSol]

@[simp]
theorem evalAtL_auxSol (F : State d → State d) (f : StateL2 d T) (g : State d)
    (y : EnergySpace d T) (t : Icc (0 : ℝ) T) :
    evalAtL t (auxSol F f g y) = g + ∫ s in (0 : ℝ)..(t : ℝ), (composeL2 F y + f) s := by
  rw [auxSol_def, evalAtL_linearExactSol]

/-- Pointwise integral formula for `evalAtL t (auxSol F f g y)` when `F` is continuous. -/
theorem evalAtL_auxSol_eq_of_continuous {F : State d → State d} (hF : Continuous F)
    (f : StateL2 d T) (g : State d) (y : EnergySpace d T) (t : Icc (0 : ℝ) T) :
    evalAtL t (auxSol F f g y) = g + ∫ s in (0 : ℝ)..(t : ℝ), (F (evalExt y s) + f s) := by
  rw [evalAtL_auxSol]
  congr 1
  have hrhs_ae : ((composeL2 F y + f : StateL2 d T) : ℝ → State d) =ᵐ[
      volume.restrict (Ioo (0 : ℝ) T)] fun s ↦ F (evalExt y s) + f s := by
    filter_upwards [Lp.coeFn_add (composeL2 F y) f, composeL2_ae_eq hF y] with s hadd hc
    rw [hadd, Pi.add_apply, hc]
  rw [intervalIntegral.integral_of_le t.2.1, intervalIntegral.integral_of_le t.2.1,
    integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
  exact integral_congr_ae
    (ae_restrict_of_ae_restrict_of_subset (Ioo_subset_Ioo_right t.2.2) hrhs_ae)

/-- Fixed-point identity `w_*[y_*] = y_*` for any strong solution `y_*`. -/
theorem auxSol_eq_self_of_isStrongSolution {F : State d → State d} {f : StateL2 d T}
    {g : State d} {yStar : EnergySpace d T} (hy : IsStrongSolution F f g yStar) :
    auxSol F f g yStar = yStar := by
  obtain ⟨hinit, hwd⟩ := (isStrongSolution_def F f g yStar).mp hy
  rw [auxSol_def, linearExactSol_def, ← hinit, ← hwd, volterraPrimitiveLIE_energyJet]

/-- `auxLsfemSol F f g V y` minimizes the auxiliary linear least-squares problem over `V`. -/
theorem isLsfemMinimizer_auxLsfemSol (F : State d → State d) (f : StateL2 d T) (g : State d)
    (V : Submodule ℝ (EnergySpace d T)) [CompleteSpace V] (y : EnergySpace d T) :
    IsLsfemMinimizer 0 (composeL2 F y + f) g V (auxLsfemSol F f g V y) :=
  (isLsfemMinimizer_zero_iff_eq_starProjection (composeL2 F y + f) g V _).mpr rfl

/-- Uniqueness characterization of `auxLsfemSol F f g V y`. -/
theorem isLsfemMinimizer_aux_iff_eq_auxLsfemSol (F : State d → State d) (f : StateL2 d T)
    (g : State d) (V : Submodule ℝ (EnergySpace d T)) [CompleteSpace V] (y w : EnergySpace d T) :
    IsLsfemMinimizer 0 (composeL2 F y + f) g V w ↔ w = auxLsfemSol F f g V y :=
  isLsfemMinimizer_zero_iff_eq_starProjection (composeL2 F y + f) g V w

private lemma toL2L_compContDiff_eq_composeL2 {F : State d → State d} (hF : ContDiff ℝ 1 F)
    (y : EnergySpace d T) :
    toL2L (compContDiff y hF) = composeL2 F y := by
  have hT : (0 : ℝ) < T := Fact.out
  apply Lp.ext
  filter_upwards [toL2L_ae_eq_toContinuousMapL (compContDiff y hF),
    composeL2_ae_eq hF.continuous y] with t h1 h2
  rw [h1, h2, toContinuousMapL_compContDiff_apply, evalExt_def,
    evalAtL_eq_toContinuousMapL_apply]

/-- `H²` regularity of `auxSol F (toL2L fH1) g y` when `F` is `C¹` and `fH1 ∈ EnergySpace d T`. -/
theorem auxSol_mem_intervalH2Submodule {F : State d → State d} (hF : ContDiff ℝ 1 F)
    (fH1 : EnergySpace d T) (g : State d) (y : EnergySpace d T) :
    auxSol F (toL2L fH1) g y ∈ intervalH2Submodule (State d) 0 T := by
  have hcomp : toL2L (compContDiff y hF + fH1) = composeL2 F y + toL2L fH1 := by
    rw [map_add, toL2L_compContDiff_eq_composeL2 hF y]
  have heq : auxSol F (toL2L fH1) g y =
      volterraPrimitiveLIE (WithLp.toLp 2 (toL2L (compContDiff y hF + fH1), g)) := by
    rw [auxSol_def, linearExactSol_def, hcomp]
  rw [heq]
  exact (volterraPrimitive_toL2L_mem_intervalH2Submodule (compContDiff y hF + fH1) g).1

/-- Almost-everywhere formula for `secondWeakDeriv (auxSol F (toL2L fH1) g y)`. -/
theorem secondWeakDeriv_auxSol_ae_eq {F : State d → State d} (hF : ContDiff ℝ 1 F)
    (fH1 : EnergySpace d T) (g : State d) (y : EnergySpace d T) :
    (secondWeakDeriv (auxSol F (toL2L fH1) g y) : ℝ → State d) =ᵐ[
        volume.restrict (Ioo (0 : ℝ) T)]
      fun t ↦ fderiv ℝ F (evalExt y t) (weakDerivL y t) + weakDerivL fH1 t := by
  have hcomp : toL2L (compContDiff y hF + fH1) = composeL2 F y + toL2L fH1 := by
    rw [map_add, toL2L_compContDiff_eq_composeL2 hF y]
  have heq : auxSol F (toL2L fH1) g y =
      volterraPrimitiveLIE (WithLp.toLp 2 (toL2L (compContDiff y hF + fH1), g)) := by
    rw [auxSol_def, linearExactSol_def, hcomp]
  have hsec : secondWeakDeriv (auxSol F (toL2L fH1) g y) =
      weakDerivL (compContDiff y hF) + weakDerivL fH1 := by
    rw [heq, (volterraPrimitive_toL2L_mem_intervalH2Submodule (compContDiff y hF + fH1) g).2,
      map_add]
  rw [hsec]
  filter_upwards [Lp.coeFn_add (weakDerivL (compContDiff y hF)) (weakDerivL fH1),
    weakDerivL_compContDiff_ae_eq y hF] with t hadd hc
  rw [hadd, Pi.add_apply, hc, evalExt_def, evalAtL_eq_toContinuousMapL_apply]

/-- Optimal `O(h²)` `L²` error estimate between `auxSol` and `auxLsfemSol`
(`\eqref{Eq_nonlinear_modified_errest}`). -/
theorem norm_toL2L_auxSol_sub_auxLsfemSol_le {F : State d → State d} (hF : ContDiff ℝ 1 F)
    (fH1 : EnergySpace d T) (g : State d) (y : EnergySpace d T) (P : IntervalSubdivision 0 T)
    (hP : StrictMono P.pts) :
    ‖toL2L (auxSol F (toL2L fH1) g y) -
        toL2L (auxLsfemSol F (toL2L fH1) g (p1Submodule P hP) y)‖ ≤
      P.mesh ^ 2 * ‖secondWeakDeriv (auxSol F (toL2L fH1) g y)‖ := by
  rw [auxLsfemSol_def]
  exact norm_toL2L_sub_starProjection_p1Submodule_le P hP
    (auxSol_mem_intervalH2Submodule hF fH1 g y)

end AuxiliaryLinearizedSystems

/-! ### 4. Jacobian Volterra Operator `gammaOp` and Geometric Orthogonality -/

section GammaOperatorAndGeometricIdentity

variable {d : ℕ} {T : ℝ} [Fact ((0 : ℝ) < T)]

/-- Integrability of `t ↦ fderiv ℝ F (evalExt y t) (evalExt v t)` in `L²(0, T; ℝ^d)` when
`F` is `C¹`. -/
theorem memLp_fderiv_evalExt {F : State d → State d} (hF : ContDiff ℝ 1 F)
    (y v : EnergySpace d T) :
    MemLp (fun t ↦ fderiv ℝ F (evalExt y t) (evalExt v t)) 2
      (volume.restrict (Ioo (0 : ℝ) T)) := by
  have hc : Continuous fun t ↦ fderiv ℝ F (evalExt y t) (evalExt v t) :=
    (hF.continuous_fderiv_apply one_ne_zero).comp
      ((continuous_evalExt y).prodMk (continuous_evalExt v))
  exact memLp_two_Ioo_of_continuousOn_Icc hc.continuousOn

/-- Jacobian Volterra operator `\Gamma(t; v) = ∫_0^t DF(y(s)) v(s) ds` (`\eqref{Eq_Gamma}`)
in `EnergySpace d T`, defined unconditionally without proof arguments. -/
def gammaOp (F : State d → State d) (y v : EnergySpace d T) : EnergySpace d T := by
  classical
  exact if h : MemLp (fun t ↦ fderiv ℝ F (evalExt y t) (evalExt v t)) 2
      (volume.restrict (Ioo (0 : ℝ) T)) then
    volterraPrimitiveLIE (WithLp.toLp 2 (h.toLp _, 0))
  else 0

/-- Unfolding identity for `gammaOp`. -/
theorem gammaOp_def (F : State d → State d) (y v : EnergySpace d T) :
    gammaOp F y v = by
      classical
      exact if h : MemLp (fun t ↦ fderiv ℝ F (evalExt y t) (evalExt v t)) 2
          (volume.restrict (Ioo (0 : ℝ) T)) then
        volterraPrimitiveLIE (WithLp.toLp 2 (h.toLp _, 0))
      else 0 := by rfl

/-- Explicit `volterraPrimitiveLIE` representation of `gammaOp F y v` under `MemLp`. -/
theorem gammaOp_eq_volterraPrimitive {F : State d → State d} {y v : EnergySpace d T}
    (h : MemLp (fun t ↦ fderiv ℝ F (evalExt y t) (evalExt v t)) 2
      (volume.restrict (Ioo (0 : ℝ) T))) :
    gammaOp F y v = volterraPrimitiveLIE (WithLp.toLp 2 (h.toLp _, 0)) := by
  classical simp only [gammaOp_def, h, ↓reduceDIte]

@[simp]
theorem evalLeftL_gammaOp (F : State d → State d) (y v : EnergySpace d T) :
    evalLeftL (gammaOp F y v) = 0 := by
  classical
  rw [gammaOp_def]
  split_ifs with h
  · rw [evalLeftL_volterraPrimitiveLIE]; rfl
  · rw [map_zero]

/-- `weakDerivL (gammaOp F y v)` equals `h.toLp _` under `MemLp`. -/
theorem weakDerivL_gammaOp_eq_toLp {F : State d → State d} {y v : EnergySpace d T}
    (h : MemLp (fun t ↦ fderiv ℝ F (evalExt y t) (evalExt v t)) 2
      (volume.restrict (Ioo (0 : ℝ) T))) :
    weakDerivL (gammaOp F y v) =
      h.toLp (fun t ↦ fderiv ℝ F (evalExt y t) (evalExt v t)) := by
  rw [gammaOp_eq_volterraPrimitive h, weakDerivL_volterraPrimitiveLIE]; rfl

/-- Almost-everywhere evaluation of `weakDerivL (gammaOp F y v)` for `C¹` vector fields `F`. -/
theorem weakDerivL_gammaOp_ae_eq {F : State d → State d} (hF : ContDiff ℝ 1 F)
    (y v : EnergySpace d T) :
    (weakDerivL (gammaOp F y v) : ℝ → State d) =ᵐ[volume.restrict (Ioo (0 : ℝ) T)]
      fun t ↦ fderiv ℝ F (evalExt y t) (evalExt v t) := by
  have h := memLp_fderiv_evalExt hF y v
  rw [weakDerivL_gammaOp_eq_toLp h]
  exact h.coeFn_toLp

/-- Pointwise integral formula `\Gamma(t; v) = ∫_0^t DF(y(s)) v(s) ds` (`\eqref{Eq_Gamma}`). -/
theorem evalAtL_gammaOp {F : State d → State d} (hF : ContDiff ℝ 1 F) (y v : EnergySpace d T)
    (t : Icc (0 : ℝ) T) :
    evalAtL t (gammaOp F y v) =
      ∫ s in (0 : ℝ)..(t : ℝ), fderiv ℝ F (evalExt y s) (evalExt v s) := by
  rw [evalAtL_eq_evalLeftL_add_integral, evalLeftL_gammaOp, zero_add]
  rw [intervalIntegral.integral_of_le t.2.1, intervalIntegral.integral_of_le t.2.1,
    integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
  exact integral_congr_ae
    (ae_restrict_of_ae_restrict_of_subset (Ioo_subset_Ioo_right t.2.2)
      (weakDerivL_gammaOp_ae_eq hF y v))

/-- Additivity of `gammaOp F y` in `v` when `F` is `C¹`. -/
theorem gammaOp_add {F : State d → State d} (hF : ContDiff ℝ 1 F) (y v₁ v₂ : EnergySpace d T) :
    gammaOp F y (v₁ + v₂) = gammaOp F y v₁ + gammaOp F y v₂ := by
  apply (energyJetLIE (H := State d) (a := (0 : ℝ)) (b := T)).injective
  apply WithLp.ofLp_injective
  rw [energyJetLIE_apply, map_add, energyJetLIE_apply, energyJetLIE_apply]
  ext1
  · change weakDerivL (gammaOp F y (v₁ + v₂)) = weakDerivL (gammaOp F y v₁) +
      weakDerivL (gammaOp F y v₂)
    apply Lp.ext
    filter_upwards [weakDerivL_gammaOp_ae_eq hF y (v₁ + v₂),
      Lp.coeFn_add (weakDerivL (gammaOp F y v₁)) (weakDerivL (gammaOp F y v₂)),
      weakDerivL_gammaOp_ae_eq hF y v₁, weakDerivL_gammaOp_ae_eq hF y v₂] with t h1 hadd h2 h3
    rw [h1, hadd, Pi.add_apply, h2, h3, evalExt_add, map_add]
  · change evalLeftL (gammaOp F y (v₁ + v₂)) = evalLeftL (gammaOp F y v₁) +
      evalLeftL (gammaOp F y v₂)
    simp only [evalLeftL_gammaOp, add_zero]

/-- Real scalar homogeneity of `gammaOp F y` in `v` when `F` is `C¹`. -/
theorem gammaOp_smul {F : State d → State d} (hF : ContDiff ℝ 1 F) (y : EnergySpace d T) (c : ℝ)
    (v : EnergySpace d T) :
    gammaOp F y (c • v) = c • gammaOp F y v := by
  apply (energyJetLIE (H := State d) (a := (0 : ℝ)) (b := T)).injective
  apply WithLp.ofLp_injective
  rw [energyJetLIE_apply, map_smul, energyJetLIE_apply]
  ext1
  · change weakDerivL (gammaOp F y (c • v)) = c • weakDerivL (gammaOp F y v)
    apply Lp.ext
    filter_upwards [weakDerivL_gammaOp_ae_eq hF y (c • v),
      Lp.coeFn_smul c (weakDerivL (gammaOp F y v)),
      weakDerivL_gammaOp_ae_eq hF y v] with t h1 hsmul h2
    rw [h1, hsmul, Pi.smul_apply, h2, evalExt_smul, map_smul]
  · change evalLeftL (gammaOp F y (c • v)) = c • evalLeftL (gammaOp F y v)
    simp only [evalLeftL_gammaOp, smul_zero]

/-- Energy-norm bound for `gammaOp F y v` given a uniform bound on `‖DF(y(t))‖` over `[0, T]`. -/
theorem norm_gammaOp_le_of_bound {F : State d → State d} (hF : ContDiff ℝ 1 F)
    {y : EnergySpace d T} {M : ℝ} (hM : ∀ t : Icc (0 : ℝ) T, ‖fderiv ℝ F (evalAtL t y)‖ ≤ M)
    (v : EnergySpace d T) :
    ‖gammaOp F y v‖ ≤ M * embL2Const d T * ‖v‖ := by
  have : IsFiniteMeasure (volume.restrict (Ioo (0 : ℝ) T)) := isFiniteMeasure_Ioo T
  have hM_nn : 0 ≤ M := (norm_nonneg _).trans (hM (leftEndpoint 0 T))
  have hrhs_nn : 0 ≤ M * embL2Const d T * ‖v‖ :=
    mul_nonneg (mul_nonneg hM_nn embL2Const_nonneg) (norm_nonneg v)
  have hsq : ‖gammaOp F y v‖ ^ 2 ≤ (M * embL2Const d T * ‖v‖) ^ 2 := by
    rw [norm_sq_eq, evalLeftL_gammaOp, norm_zero, zero_pow two_ne_zero, add_zero,
      ← Lp.integral_norm_sq_eq_norm_sq]
    have hae : (fun t ↦ ‖weakDerivL (gammaOp F y v) t‖ ^ 2) =ᵐ[
        volume.restrict (Ioo (0 : ℝ) T)]
        fun t ↦ ‖fderiv ℝ F (evalExt y t) (evalExt v t)‖ ^ 2 :=
      (weakDerivL_gammaOp_ae_eq hF y v).mono fun t ht ↦ by dsimp only; rw [ht]
    rw [MeasureTheory.integral_congr_ae hae]
    have hpt : (fun t ↦ ‖fderiv ℝ F (evalExt y t) (evalExt v t)‖ ^ 2) ≤ᵐ[
        volume.restrict (Ioo (0 : ℝ) T)] fun t ↦ M ^ 2 * ‖toL2L v t‖ ^ 2 := by
      filter_upwards [ae_restrict_mem measurableSet_Ioo, toL2L_ae_eq_evalExt v] with t ht hvt
      have htIcc : t ∈ Icc (0 : ℝ) T := Ioo_subset_Icc_self ht
      have hDF : ‖fderiv ℝ F (evalExt y t)‖ ≤ M := by
        rw [evalExt_of_mem y htIcc]; exact hM ⟨t, htIcc⟩
      have hle : ‖fderiv ℝ F (evalExt y t) (evalExt v t)‖ ≤ M * ‖toL2L v t‖ := by
        rw [hvt]
        exact (ContinuousLinearMap.le_opNorm _ _).trans
          (mul_le_mul_of_nonneg_right hDF (norm_nonneg _))
      rw [← mul_pow]
      exact pow_le_pow_left₀ (norm_nonneg _) hle 2
    have hint1 : Integrable (fun t ↦ ‖fderiv ℝ F (evalExt y t) (evalExt v t)‖ ^ 2)
        (volume.restrict (Ioo (0 : ℝ) T)) :=
      (memLp_fderiv_evalExt hF y v).integrable_norm_pow two_ne_zero
    have hint2 : Integrable (fun t ↦ M ^ 2 * ‖toL2L v t‖ ^ 2)
        (volume.restrict (Ioo (0 : ℝ) T)) :=
      ((Lp.memLp (toL2L v)).integrable_norm_pow two_ne_zero).const_mul (M ^ 2)
    calc ∫ t in Ioo (0 : ℝ) T, ‖fderiv ℝ F (evalExt y t) (evalExt v t)‖ ^ 2
        ≤ ∫ t in Ioo (0 : ℝ) T, M ^ 2 * ‖toL2L v t‖ ^ 2 :=
          MeasureTheory.integral_mono_ae hint1 hint2 hpt
      _ = M ^ 2 * ‖toL2L v‖ ^ 2 := by
          rw [MeasureTheory.integral_const_mul, Lp.integral_norm_sq_eq_norm_sq]
      _ ≤ M ^ 2 * (embL2Const d T * ‖v‖) ^ 2 := by
          gcongr; exact norm_toL2L_le_embL2Const v
      _ = (M * embL2Const d T * ‖v‖) ^ 2 := by ring
  nlinarith [norm_nonneg (gammaOp F y v)]

/-- Tube-supremum bound `‖gammaOp F y v‖ ≤ supFDerivOn F (tubeSet yStar r) * embL2Const d T * ‖v‖`
when `y ∈ Metric.ball yStar r` and `d ≠ 0`. -/
theorem norm_gammaOp_le [NeZero d] {F : State d → State d} (hF : ContDiff ℝ 1 F)
    {yStar y : EnergySpace d T} {r : ℝ} (hy : y ∈ Metric.ball yStar r) (v : EnergySpace d T) :
    ‖gammaOp F y v‖ ≤ supFDerivOn F (tubeSet yStar r) * embL2Const d T * ‖v‖ :=
  norm_gammaOp_le_of_bound hF
    (fun t ↦ norm_fderiv_le_supFDerivOn_tubeSet hF (evalAtL_mem_tubeSet_of_mem_ball hy t)) v

private def gammaCLMAux (F : State d → State d) (hF : ContDiff ℝ 1 F) (y : EnergySpace d T) :
    EnergySpace d T →L[ℝ] EnergySpace d T :=
  let M : ℝ := sSup ((fun t : Icc (0 : ℝ) T ↦ ‖fderiv ℝ F (evalAtL t y)‖) '' Set.univ)
  LinearMap.mkContinuous
    { toFun := gammaOp F y
      map_add' := gammaOp_add hF y
      map_smul' := gammaOp_smul hF y }
    (M * embL2Const d T)
    (fun v ↦ by
      have hcont : Continuous fun t : Icc (0 : ℝ) T ↦ ‖fderiv ℝ F (evalAtL t y)‖ := by
        have heq : (fun t : Icc (0 : ℝ) T ↦ evalAtL t y) = toContinuousMapL y :=
          funext fun t ↦ evalAtL_eq_toContinuousMapL_apply t y
        exact ((hF.continuous_fderiv one_ne_zero).comp (heq ▸ (toContinuousMapL y).continuous)).norm
      have hbdd : BddAbove ((fun t : Icc (0 : ℝ) T ↦ ‖fderiv ℝ F (evalAtL t y)‖) '' Set.univ) :=
        (isCompact_univ.image hcont).bddAbove
      exact norm_gammaOp_le_of_bound hF (fun t ↦ le_csSup hbdd ⟨t, Set.mem_univ t, rfl⟩) v)

/-- Continuous linear map `v ↦ gammaOp F y v` on `EnergySpace d T` for `C¹` vector fields `F`. -/
def gammaCLM (F : State d → State d) (hF : ContDiff ℝ 1 F) (y : EnergySpace d T) :
    EnergySpace d T →L[ℝ] EnergySpace d T :=
  gammaCLMAux F hF y

/-- Pointwise evaluation identity `gammaCLM F hF y v = gammaOp F y v`. -/
@[simp]
theorem gammaCLM_apply (F : State d → State d) (hF : ContDiff ℝ 1 F) (y v : EnergySpace d T) :
    gammaCLM F hF y v = gammaOp F y v := by rfl

/-- Operator-norm bound `‖gammaCLM F hF y‖ ≤ supFDerivOn F (tubeSet yStar r) * embL2Const d T`
when `y ∈ Metric.ball yStar r` and `d ≠ 0`. -/
theorem norm_gammaCLM_le [NeZero d] {F : State d → State d} (hF : ContDiff ℝ 1 F)
    {yStar y : EnergySpace d T} {r : ℝ} (hy : y ∈ Metric.ball yStar r) :
    ‖gammaCLM F hF y‖ ≤ supFDerivOn F (tubeSet yStar r) * embL2Const d T :=
  ContinuousLinearMap.opNorm_le_bound _
    (mul_nonneg (supFDerivOn_nonneg F (tubeSet yStar r)) embL2Const_nonneg)
    (fun v ↦ by rw [gammaCLM_apply]; exact norm_gammaOp_le hF hy v)

/-- Identity rewriting `firstOrderVariation F f g y v` via the auxiliary system `auxSol` and
Jacobian Volterra operator `gammaOp`:
`⟪y - auxSol F f g y, v - gammaOp F y v⟫_ℝ = firstOrderVariation F f g y v`. -/
theorem inner_sub_auxSol_sub_gammaOp_eq_firstOrderVariation {F : State d → State d}
    (hF : ContDiff ℝ 1 F) (f : StateL2 d T) (g : State d) (y v : EnergySpace d T) :
    ⟪y - auxSol F f g y, v - gammaOp F y v⟫_ℝ = firstOrderVariation F f g y v := by
  rw [inner_eq_integral_add, firstOrderVariation_def]
  have hleft : ⟪evalLeftL (y - auxSol F f g y), evalLeftL (v - gammaOp F y v)⟫_ℝ =
      ⟪evalLeftL y - g, evalLeftL v⟫_ℝ := by
    rw [map_sub, map_sub, evalLeftL_auxSol, evalLeftL_gammaOp, sub_zero]
  rw [hleft]
  congr 1
  refine integral_congr_ae ?_
  filter_upwards [Lp.coeFn_sub (weakDerivL y) (weakDerivL (auxSol F f g y)),
    Lp.coeFn_sub (weakDerivL v) (weakDerivL (gammaOp F y v)),
    weakDerivL_gammaOp_ae_eq hF y v] with t hsub1 hsub2 hgam
  change ⟪weakDerivL (y - auxSol F f g y) t, weakDerivL (v - gammaOp F y v) t⟫_ℝ =
    ⟪residualL2 F f y t, weakDerivL v t - fderiv ℝ F (evalExt y t) (evalExt v t)⟫_ℝ
  have hwd_eq : weakDerivL (y - auxSol F f g y) = residualL2 F f y := by
    rw [map_sub, weakDerivL_auxSol, residualL2_def, sub_sub]
  rw [hwd_eq, map_sub, hsub2, Pi.sub_apply, hgam]

/-- **Lemma `\label{Lem_geometric_property}` (`\eqref{Eq_EL_identity}`, local minimizer form).**
Any local `lsfem` minimizer `yh ∈ V` satisfies
`⟪yh - auxSol F f g yh, vh - gammaOp F yh vh⟫_ℝ = 0` for all `vh ∈ V`. -/
theorem geometric_orthogonality_of_isLocalLsfemMinimizer {F : State d → State d}
    (hF : ContDiff ℝ 1 F) {f : StateL2 d T} {g : State d}
    {V : Submodule ℝ (EnergySpace d T)} {yh : EnergySpace d T}
    (hyh : IsLocalLsfemMinimizer F f g V yh) :
    ∀ vh ∈ V, ⟪yh - auxSol F f g yh, vh - gammaOp F yh vh⟫_ℝ = 0 := fun vh hvh ↦ by
  rw [inner_sub_auxSol_sub_gammaOp_eq_firstOrderVariation hF]
  exact firstOrderVariation_eq_zero_of_isLocalLsfemMinimizer hF hyh vh hvh

/-- **Lemma `\label{Lem_geometric_property}` (`\eqref{Eq_EL_identity}`, global minimizer form).**
Any global `lsfem` minimizer `yh ∈ V` satisfies
`⟪yh - auxSol F f g yh, vh - gammaOp F yh vh⟫_ℝ = 0` for all `vh ∈ V`. -/
theorem geometric_orthogonality_of_isLsfemMinimizer {F : State d → State d}
    (hF : ContDiff ℝ 1 F) {f : StateL2 d T} {g : State d}
    {V : Submodule ℝ (EnergySpace d T)} {yh : EnergySpace d T}
    (hyh : IsLsfemMinimizer F f g V yh) :
    ∀ vh ∈ V, ⟪yh - auxSol F f g yh, vh - gammaOp F yh vh⟫_ℝ = 0 :=
  geometric_orthogonality_of_isLocalLsfemMinimizer hF hyh.isLocalLsfemMinimizer

/-- Rearranged geometric orthogonality identity (`\eqref{Eq_EL_identity_rearranged}`):
`⟪γ, vh - Π_V Γ(·; vh)⟫_X = ⟪Π_V^⊥ γ, Π_V^⊥ Γ(·; vh)⟫_X` for all `vh ∈ V`. -/
theorem geometric_orthogonality_rearranged {F : State d → State d} (hF : ContDiff ℝ 1 F)
    {f : StateL2 d T} {g : State d} {V : Submodule ℝ (EnergySpace d T)} [CompleteSpace V]
    {yh : EnergySpace d T} (hyh : IsLocalLsfemMinimizer F f g V yh) :
    ∀ vh ∈ V,
      ⟪yh - auxSol F f g yh, vh - (V.starProjection (gammaOp F yh vh) : EnergySpace d T)⟫_ℝ =
        ⟪(yh - auxSol F f g yh) -
            (V.starProjection (yh - auxSol F f g yh) : EnergySpace d T),
          gammaOp F yh vh - (V.starProjection (gammaOp F yh vh) : EnergySpace d T)⟫_ℝ := by
  intro vh hvh
  let γ : EnergySpace d T := yh - auxSol F f g yh
  let Γ : EnergySpace d T := gammaOp F yh vh
  have horth_vh : ⟪γ, vh - Γ⟫_ℝ = 0 :=
    geometric_orthogonality_of_isLocalLsfemMinimizer hF hyh vh hvh
  have horth_proj : ⟪(V.starProjection γ : EnergySpace d T),
      Γ - (V.starProjection Γ : EnergySpace d T)⟫_ℝ = 0 := by
    exact V.sub_starProjection_mem_orthogonal Γ _ (V.starProjection_apply_mem γ)
  have h1 : vh - (V.starProjection Γ : EnergySpace d T) =
      (vh - Γ) + (Γ - (V.starProjection Γ : EnergySpace d T)) := by abel
  have h2 : γ = (V.starProjection γ : EnergySpace d T) +
      (γ - (V.starProjection γ : EnergySpace d T)) := by abel
  calc ⟪γ, vh - (V.starProjection Γ : EnergySpace d T)⟫_ℝ
      = ⟪γ, vh - Γ⟫_ℝ + ⟪γ, Γ - (V.starProjection Γ : EnergySpace d T)⟫_ℝ := by
        rw [h1, inner_add_right]
    _ = ⟪γ, Γ - (V.starProjection Γ : EnergySpace d T)⟫_ℝ := by rw [horth_vh, zero_add]
    _ = ⟪(V.starProjection γ : EnergySpace d T), Γ - (V.starProjection Γ : EnergySpace d T)⟫_ℝ +
          ⟪γ - (V.starProjection γ : EnergySpace d T),
            Γ - (V.starProjection Γ : EnergySpace d T)⟫_ℝ := by
        conv_lhs => rw [h2, inner_add_left]
    _ = ⟪γ - (V.starProjection γ : EnergySpace d T),
          Γ - (V.starProjection Γ : EnergySpace d T)⟫_ℝ := by
        rw [horth_proj, zero_add]

end GammaOperatorAndGeometricIdentity

end Papers.arxiv_2109_15133

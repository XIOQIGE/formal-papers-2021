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

public import PaperLib.NumericalAnalysis.FiniteElement.IntervalEnergy.Basic
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.Normed.Operator.Compact.Basic
public import Papers.arxiv_2109_15133.Formulation
public import Papers.arxiv_2109_15133.Variations

import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps
import TauCeti.MeasureTheory.Function.L2Space
import TauCeti.MeasureTheory.Function.Lp.Norm
import TauCeti.MeasureTheory.Integral.Bochner.CauchySchwarz

/-!
# Abstract Operator Reformulation of the ODE LSFEM First-Order Optimality Conditions

This module formalizes the abstract fixed-point and operator reformulation of the continuous and
finite-element first-order optimality conditions for the least-squares finite element method
(`lsfem`) applied to first-order nonlinear ODE systems on `[0, T]`, together with the compact
embedding `OpZ d T →L[ℝ] OpY d T`, the continuous and discrete linear solution operators `opT` and
`opTh`, the backward tail-integral operator `tailIntegralCLM`, the nonlinear operator `opG`, and
the bilinear form `QForm`, all proved under standard Lean axioms.

## Main declarations

* Product spaces and compact embedding: `OpY`, `OpZ`, `embZY`, `embZY_apply`, `norm_embZY_le`,
  `embZY_injective`, `isCompactOperator_embZY`.
* Linear solution operators: `opT`, `opT_apply`, `norm_opT_apply`, `norm_opT_le_one`,
  `weakDerivL_opT`, `evalLeftL_opT`, `evalAtL_opT`, `evalRightL_opT`, `inner_opT_left`,
  `eq_opT_iff`, `opTh`, `opTh_eq_starProjection_comp_opT`, `opTh_apply`, `opTh_mem`,
  `norm_opTh_le_one`, `inner_opTh_left_of_mem`, `eq_opTh_iff`.
* Continuous-to-`L²` action, backward tail integral, and nonlinear operator: `contToL2CLM`,
  `mulContOpL2`, `tailIntegralCLM`, `weakDerivL_tailIntegralCLM`, `evalLeftL_tailIntegralCLM`,
  `evalRightL_tailIntegralCLM`, `evalAtL_tailIntegralCLM`, `integral_inner_eq_tailIntegral`,
  `adjJacobianCont`, `adjJacobianResid`, `adjJacobianResid_eq_mulContOpL2`, `opGF`, `opGg`,
  `opG`, `opGF_ae_eq`, `opGg_eq`.
* Bilinear form and operator reformulation: `QForm`, `firstOrderVariation_eq_inner_sub_QForm`,
  `QForm_add_opG_eq_zero`, `firstOrderVariation_eq_inner_add_opT_opG`,
  `opT_opG_eq_zero_iff_firstOrderVariation`, `opT_opG_eq_zero_of_isStrongSolution`,
  `opTh_opG_eq_zero_iff_firstOrderVariation`,
  `starProjection_opT_opG_eq_zero_iff_firstOrderVariation`,
  `opTh_opG_eq_zero_of_isLocalLsfemMinimizer`,
  `starProjection_opT_opG_eq_zero_of_isLocalLsfemMinimizer`,
  `opTh_opG_eq_zero_of_isLsfemMinimizer`,
  `starProjection_opT_opG_eq_zero_of_isLsfemMinimizer`.

## Source correspondence

`lsfem_arXiv.tex` (`arXiv:2109.15133v1`):
* Appendix A (`\label{Sect_conv_thm_proof}`, lines 879–999, 1023, 1075): linear solution operator
  `\mathcal{T}` and Riesz characterization,
  nonlinear operator `\mathcal{G}`, bilinear form
  `Q`, rewritten optimality condition, integration-by-parts identity, discrete solution operator
  `\mathcal{T}^h`, projection identity `\mathcal{T}^h = \Pi_h \mathcal{T}`, operator
  reformulation Lemma `\label{Lem:operator_form}`,
  and the compact embedding `Z ↪ Y` (lines 1023, 1075).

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

private lemma intervalIntegrable_stateL2 {d : ℕ} {T : ℝ} [Fact ((0 : ℝ) < T)] (q : StateL2 d T)
    {s t : ℝ} (hs : s ∈ Icc (0 : ℝ) T) (ht : t ∈ Icc (0 : ℝ) T) :
    IntervalIntegrable q volume s t := by
  have : IsFiniteMeasure (volume.restrict (Ioo (0 : ℝ) T)) := isFiniteMeasure_Ioo T
  have hT : (0 : ℝ) < T := Fact.out
  have h0T : IntervalIntegrable q volume 0 T :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le hT.le).2 ((Lp.memLp q).integrable one_le_two)
  exact h0T.mono_set (by rw [uIcc_of_le hT.le]; exact Set.uIcc_subset_Icc hs ht)

private lemma norm_integral_Ioo_stateL2_le {d : ℕ} {T : ℝ} [Fact ((0 : ℝ) < T)] (q : StateL2 d T) :
    ‖∫ s in Ioo (0 : ℝ) T, q s‖ ≤ Real.sqrt T * ‖q‖ := by
  have : IsFiniteMeasure (volume.restrict (Ioo (0 : ℝ) T)) := isFiniteMeasure_Ioo T
  have hT : (0 : ℝ) < T := Fact.out
  have hcs := TauCeti.sq_integral_mul_le_integral_sq_mul_integral_sq
    (μ := volume.restrict (Ioo (0 : ℝ) T)) (memLp_const (1 : ℝ)) (Lp.memLp q).norm
  have h1 : ∫ _ in Ioo (0 : ℝ) T, (1 : ℝ) ^ 2 = T := by
    rw [setIntegral_const, Real.volume_real_Ioo_of_le hT.le, sub_zero, smul_eq_mul]; norm_num
  simp only [one_mul, h1, Lp.integral_norm_sq_eq_norm_sq] at hcs
  have hsq : (Real.sqrt T * ‖q‖) ^ 2 = T * ‖q‖ ^ 2 := by rw [mul_pow, Real.sq_sqrt hT.le]
  have hint : ∫ x in Ioo (0 : ℝ) T, ‖q x‖ ≤ Real.sqrt T * ‖q‖ := by
    have hrhs_nn : 0 ≤ Real.sqrt T * ‖q‖ := mul_nonneg (Real.sqrt_nonneg T) (norm_nonneg q)
    exact (Real.le_sqrt_of_sq_le (hcs.trans_eq hsq.symm)).trans_eq (Real.sqrt_sq hrhs_nn)
  exact (MeasureTheory.norm_integral_le_integral_norm _).trans hint

end PrivateHelpers

/-! ### 1. Product Spaces `OpY`, `OpZ` and Compact Embedding -/

section ProductSpaces

variable {d : ℕ} {T : ℝ} [Fact ((0 : ℝ) < T)]

/-- Target Hilbert space `Y = L²(0, T; ℝ^d) × ℝ^d` equipped with the `ℓ²` product norm. -/
abbrev OpY (d : ℕ) (T : ℝ) := WithLp 2 (StateL2 d T × State d)

/-- Regularity Hilbert space `Z = H¹(0, T; ℝ^d) × ℝ^d` equipped with the `ℓ²` product norm. -/
abbrev OpZ (d : ℕ) (T : ℝ) := WithLp 2 (EnergySpace d T × State d)

/-- Canonical continuous linear embedding `Z →L[ℝ] Y` mapping `(u, c) ↦ (toL2L u, c)`. -/
def embZY (d : ℕ) (T : ℝ) [Fact ((0 : ℝ) < T)] : OpZ d T →L[ℝ] OpY d T :=
  (WithLp.prodContinuousLinearEquiv 2 ℝ (StateL2 d T) (State d)).symm.toContinuousLinearMap.comp
    (((toL2L (H := State d) (a := (0 : ℝ)) (b := T)).prodMap
      (ContinuousLinearMap.id ℝ (State d))).comp
      (WithLp.prodContinuousLinearEquiv 2 ℝ (EnergySpace d T) (State d)).toContinuousLinearMap)

/-- Unfolding identity for `embZY`. -/
theorem embZY_def :
    embZY d T =
      (WithLp.prodContinuousLinearEquiv 2 ℝ (StateL2 d T) (State d)).symm.toContinuousLinearMap.comp
        (((toL2L (H := State d) (a := (0 : ℝ)) (b := T)).prodMap
          (ContinuousLinearMap.id ℝ (State d))).comp
          (WithLp.prodContinuousLinearEquiv 2 ℝ (EnergySpace d T) (State d)).toContinuousLinearMap)
    := by rfl

/-- Pointwise evaluation of `embZY`. -/
@[simp]
theorem embZY_apply (z : OpZ d T) : embZY d T z = WithLp.toLp 2 (toL2L z.fst, z.snd) := by rfl

/-- First coordinate of `embZY d T z`. -/
theorem embZY_fst (z : OpZ d T) : (embZY d T z).fst = toL2L z.fst := by rfl

/-- Second coordinate of `embZY d T z`. -/
theorem embZY_snd (z : OpZ d T) : (embZY d T z).snd = z.snd := by rfl

/-- Injectivity of `embZY d T : OpZ d T →L[ℝ] OpY d T`. -/
theorem embZY_injective : Function.Injective (embZY d T) := fun z₁ z₂ h ↦ by
  apply WithLp.ofLp_injective
  ext1
  · change z₁.fst = z₂.fst
    exact toL2L_injective (by simpa only [embZY_fst] using congrArg WithLp.fst h)
  · change z₁.snd = z₂.snd
    simpa only [embZY_snd] using congrArg WithLp.snd h

/-- Operator norm bound `‖embZY d T‖ ≤ max (embL2Const d T) 1`. -/
theorem norm_embZY_le : ‖embZY d T‖ ≤ max (embL2Const d T) 1 := by
  have hC_nn : 0 ≤ max (embL2Const d T) 1 := le_trans zero_le_one (le_max_right _ _)
  refine ContinuousLinearMap.opNorm_le_bound _ hC_nn fun z ↦ ?_
  have h1 : ‖toL2L z.fst‖ ≤ max (embL2Const d T) 1 * ‖z.fst‖ :=
    (norm_toL2L_le_embL2Const z.fst).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))
  have h2 : ‖z.snd‖ ≤ max (embL2Const d T) 1 * ‖z.snd‖ :=
    le_mul_of_one_le_left (norm_nonneg _) (le_max_right _ _)
  have hsq : ‖embZY d T z‖ ^ 2 ≤ (max (embL2Const d T) 1 * ‖z‖) ^ 2 := by
    rw [WithLp.prod_norm_sq_eq_of_L2 (embZY d T z), embZY_fst, embZY_snd, mul_pow,
      WithLp.prod_norm_sq_eq_of_L2 z, mul_add]
    have hsq1 : ‖toL2L z.fst‖ ^ 2 ≤ max (embL2Const d T) 1 ^ 2 * ‖z.fst‖ ^ 2 := by
      rw [← mul_pow]; exact pow_le_pow_left₀ (norm_nonneg _) h1 2
    have hsq2 : ‖z.snd‖ ^ 2 ≤ max (embL2Const d T) 1 ^ 2 * ‖z.snd‖ ^ 2 := by
      rw [← mul_pow]; exact pow_le_pow_left₀ (norm_nonneg _) h2 2
    linarith
  nlinarith [norm_nonneg (embZY d T z), mul_nonneg hC_nn (norm_nonneg z)]

/-- Compactness of `embZY d T : OpZ d T →L[ℝ] OpY d T`, following from Rellich–Kondrachov
compactness of `toL2L` and finite-dimensionality of `State d`. -/
theorem isCompactOperator_embZY : IsCompactOperator (embZY d T) := by
  let eY : StateL2 d T × State d →L[ℝ] OpY d T :=
    (WithLp.prodContinuousLinearEquiv 2 ℝ (StateL2 d T) (State d)).symm.toContinuousLinearMap
  let inlY : StateL2 d T →L[ℝ] OpY d T :=
    eY.comp (ContinuousLinearMap.inl ℝ (StateL2 d T) (State d))
  let inrY : State d →L[ℝ] OpY d T :=
    eY.comp (ContinuousLinearMap.inr ℝ (StateL2 d T) (State d))
  have h1 : IsCompactOperator (inlY ∘ (toL2L (H := State d) (a := (0 : ℝ)) (b := T) ∘
      WithLp.fstL 2 ℝ (EnergySpace d T) (State d))) :=
    ((isCompactOperator_toL2L (H := State d) (a := (0 : ℝ)) (b := T)).comp_clm
      (WithLp.fstL 2 ℝ (EnergySpace d T) (State d))).clm_comp inlY
  have h2 : IsCompactOperator (inrY ∘ WithLp.sndL 2 ℝ (EnergySpace d T) (State d)) :=
    (isCompactOperator_of_locallyCompactSpace_dom
      (WithLp.sndL 2 ℝ (EnergySpace d T) (State d))).clm_comp inrY
  have heq : (embZY d T : OpZ d T → OpY d T) =
      (inlY ∘ (toL2L (H := State d) (a := (0 : ℝ)) (b := T) ∘
        WithLp.fstL 2 ℝ (EnergySpace d T) (State d))) +
      (inrY ∘ WithLp.sndL 2 ℝ (EnergySpace d T) (State d)) := by
    ext1 z; apply WithLp.ofLp_injective; ext1 <;> simp [inlY, inrY, eY]
  rw [heq]; exact h1.add h2

end ProductSpaces

/-! ### 2. Linear Solution Operators `opT`, `opTh`, and Projection Identity -/

section LinearOperators

variable {d : ℕ} {T : ℝ} [Fact ((0 : ℝ) < T)]

/-- Continuous linear solution operator `T : OpY d T →L[ℝ] EnergySpace d T` for the `F = 0` IVP,
mapping `(f, g)` to `t ↦ g + ∫ s in 0..t, f s`. -/
def opT (d : ℕ) (T : ℝ) [Fact ((0 : ℝ) < T)] : OpY d T →L[ℝ] EnergySpace d T :=
  volterraPrimitiveCLM (H := State d) (a := (0 : ℝ)) (b := T)

/-- Unfolding identity for `opT`. -/
theorem opT_def :
    opT d T = volterraPrimitiveCLM (H := State d) (a := (0 : ℝ)) (b := T) := by rfl

/-- Evaluation of `opT d T` via `volterraPrimitiveLIE`. -/
@[simp]
theorem opT_apply (y : OpY d T) : opT d T y = volterraPrimitiveLIE y := by
  rw [opT_def, volterraPrimitiveCLM_apply]

/-- `opT d T` is a linear isometry: `‖opT d T y‖ = ‖y‖`. -/
theorem norm_opT_apply (y : OpY d T) : ‖opT d T y‖ = ‖y‖ := by
  rw [opT_apply]; exact volterraPrimitiveLIE.norm_map y

/-- Operator norm bound `‖opT d T‖ ≤ 1`. -/
theorem norm_opT_le_one : ‖opT d T‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun y ↦ by rw [norm_opT_apply, one_mul]

/-- Weak derivative of `opT d T y` equals `y.fst`. -/
theorem weakDerivL_opT (y : OpY d T) : weakDerivL (opT d T y) = y.fst := by
  rw [opT_apply, weakDerivL_volterraPrimitiveLIE]

/-- Left boundary value of `opT d T y` equals `y.snd`. -/
theorem evalLeftL_opT (y : OpY d T) : evalLeftL (opT d T y) = y.snd := by
  rw [opT_apply, evalLeftL_volterraPrimitiveLIE]

/-- Pointwise trace formula for `opT d T y`. -/
theorem evalAtL_opT (t : Icc (0 : ℝ) T) (y : OpY d T) :
    evalAtL t (opT d T y) = y.snd + ∫ s in (0 : ℝ)..(t : ℝ), y.fst s := by
  rw [opT_apply, evalAtL_volterraPrimitiveLIE]

/-- Right boundary value of `opT d T y`. -/
theorem evalRightL_opT (y : OpY d T) :
    evalRightL (opT d T y) = y.snd + ∫ s in (0 : ℝ)..T, y.fst s := by
  rw [opT_apply, evalRightL_volterraPrimitiveLIE]

/-- Agreement of `opT d T` with `linearExactSol` on paired data. -/
theorem opT_toLp_eq_linearExactSol (f : StateL2 d T) (g : State d) :
    opT d T (WithLp.toLp 2 (f, g)) = linearExactSol f g := by
  rw [opT_apply, linearExactSol_def]

/-- Riesz representation identity for `opT d T`. -/
theorem inner_opT_left (y : OpY d T) (v : EnergySpace d T) :
    ⟪opT d T y, v⟫_ℝ =
      (∫ t in Ioo (0 : ℝ) T, ⟪y.fst t, weakDerivL v t⟫_ℝ) + ⟪y.snd, evalLeftL v⟫_ℝ := by
  rw [inner_eq_integral_add, weakDerivL_opT, evalLeftL_opT]

/-- Uniqueness characterization of `opT d T y` via energy inner products against all test
functions in `EnergySpace d T`. -/
theorem eq_opT_iff (ℓ : EnergySpace d T) (y : OpY d T) :
    ℓ = opT d T y ↔
      ∀ v : EnergySpace d T,
        ⟪ℓ, v⟫_ℝ =
          (∫ t in Ioo (0 : ℝ) T, ⟪y.fst t, weakDerivL v t⟫_ℝ) + ⟪y.snd, evalLeftL v⟫_ℝ := by
  constructor
  · rintro rfl v; exact inner_opT_left y v
  · intro h
    have h0 : ⟪ℓ - opT d T y, ℓ - opT d T y⟫_ℝ = 0 := by
      rw [inner_sub_left, h (ℓ - opT d T y), inner_opT_left, sub_self]
    exact sub_eq_zero.mp (inner_self_eq_zero.mp h0)

/-- Discrete linear solution operator `T^h : OpY d T →L[ℝ] EnergySpace d T` associated with a
closed subspace `V ⊆ EnergySpace d T`, defined by orthogonal projection of `opT d T` onto `V`. -/
def opTh (V : Submodule ℝ (EnergySpace d T)) [CompleteSpace V] :
    OpY d T →L[ℝ] EnergySpace d T :=
  V.subtypeL.comp (V.orthogonalProjectionOnto.comp (opT d T))

/-- Unfolding identity for `opTh`. -/
theorem opTh_def (V : Submodule ℝ (EnergySpace d T)) [CompleteSpace V] :
    opTh V = V.subtypeL.comp (V.orthogonalProjectionOnto.comp (opT d T)) := by rfl

/-- Projection identity `opTh V = V.starProjection ∘L opT d T`. -/
theorem opTh_eq_starProjection_comp_opT (V : Submodule ℝ (EnergySpace d T)) [CompleteSpace V] :
    opTh V = V.starProjection.comp (opT d T) := by
  ext1 y
  rw [opTh_def]
  simp only [ContinuousLinearMap.comp_apply, Submodule.coe_subtypeL, Submodule.coe_subtype,
    Submodule.starProjection_apply]

/-- Pointwise evaluation `opTh V y = V.starProjection (opT d T y)`. -/
@[simp]
theorem opTh_apply (V : Submodule ℝ (EnergySpace d T)) [CompleteSpace V] (y : OpY d T) :
    opTh V y = V.starProjection (opT d T y) := by
  rw [opTh_eq_starProjection_comp_opT]; rfl

/-- Range membership `opTh V y ∈ V`. -/
theorem opTh_mem (V : Submodule ℝ (EnergySpace d T)) [CompleteSpace V] (y : OpY d T) :
    opTh V y ∈ V := by
  rw [opTh_apply]; exact V.starProjection_apply_mem (opT d T y)

/-- Operator norm bound `‖opTh V‖ ≤ 1`. -/
theorem norm_opTh_le_one (V : Submodule ℝ (EnergySpace d T)) [CompleteSpace V] : ‖opTh V‖ ≤ 1 := by
  rw [opTh_eq_starProjection_comp_opT]
  calc ‖V.starProjection.comp (opT d T)‖
      ≤ ‖V.starProjection‖ * ‖opT d T‖ := ContinuousLinearMap.opNorm_comp_le _ _
    _ ≤ 1 * 1 := mul_le_mul V.starProjection_norm_le norm_opT_le_one (norm_nonneg _) zero_le_one
    _ = 1 := one_mul 1

/-- Energy inner product identity for `opTh V y` against test functions `v ∈ V`. -/
theorem inner_opTh_left_of_mem (V : Submodule ℝ (EnergySpace d T)) [CompleteSpace V]
    (y : OpY d T) {v : EnergySpace d T} (hv : v ∈ V) :
    ⟪opTh V y, v⟫_ℝ =
      (∫ t in Ioo (0 : ℝ) T, ⟪y.fst t, weakDerivL v t⟫_ℝ) + ⟪y.snd, evalLeftL v⟫_ℝ := by
  have horth : ⟪opT d T y - opTh V y, v⟫_ℝ = 0 := by
    rw [opTh_apply, real_inner_comm]
    exact V.sub_starProjection_mem_orthogonal (opT d T y) v hv
  have heq : ⟪opTh V y, v⟫_ℝ = ⟪opT d T y, v⟫_ℝ := by rw [inner_sub_left] at horth; linarith
  rw [heq, inner_opT_left]

/-- Galerkin characterization of `opTh V y` among elements `u ∈ V`. -/
theorem eq_opTh_iff (V : Submodule ℝ (EnergySpace d T)) [CompleteSpace V]
    {u : EnergySpace d T} (hu : u ∈ V) (y : OpY d T) :
    u = opTh V y ↔
      ∀ v ∈ V,
        ⟪u, v⟫_ℝ =
          (∫ t in Ioo (0 : ℝ) T, ⟪y.fst t, weakDerivL v t⟫_ℝ) + ⟪y.snd, evalLeftL v⟫_ℝ := by
  constructor
  · rintro rfl v hv; exact inner_opTh_left_of_mem V y hv
  · intro h
    have hmem : u - opTh V y ∈ V := V.sub_mem hu (opTh_mem V y)
    have h0 : ⟪u - opTh V y, u - opTh V y⟫_ℝ = 0 := by
      rw [inner_sub_left, h (u - opTh V y) hmem, inner_opTh_left_of_mem V y hmem, sub_self]
    exact sub_eq_zero.mp (inner_self_eq_zero.mp h0)

end LinearOperators

/-! ### 3. Continuous-to-`L²` Action, Backward Tail Integral, and Nonlinear Operator `opG` -/

section NonlinearOperator

variable {d : ℕ} {T : ℝ} [Fact ((0 : ℝ) < T)]

private lemma memLp_cont_projIcc (φ : C(Icc (0 : ℝ) T, State d)) :
    MemLp (fun t ↦ φ (Set.projIcc (0 : ℝ) T (Fact.out : (0 : ℝ) < T).le t)) 2
      (volume.restrict (Ioo (0 : ℝ) T)) :=
  memLp_two_Ioo_of_continuousOn_Icc (φ.continuous.comp continuous_projIcc).continuousOn

private lemma norm_contToL2_toLp_le (φ : C(Icc (0 : ℝ) T, State d)) :
    ‖(memLp_cont_projIcc φ).toLp _‖ ≤ Real.sqrt T * ‖φ‖ := by
  have hT : (0 : ℝ) < T := Fact.out
  have hsq : ‖(memLp_cont_projIcc φ).toLp _‖ ^ 2 ≤ (Real.sqrt T * ‖φ‖) ^ 2 := by
    rw [← Lp.integral_norm_sq_eq_norm_sq, mul_pow, Real.sq_sqrt hT.le]
    have hae : (fun t ↦ ‖((memLp_cont_projIcc φ).toLp _) t‖ ^ 2) =ᵐ[
        volume.restrict (Ioo (0 : ℝ) T)]
        fun t ↦ ‖φ (Set.projIcc (0 : ℝ) T hT.le t)‖ ^ 2 := by
      filter_upwards [(memLp_cont_projIcc φ).coeFn_toLp] with t ht
      rw [ht]
    rw [MeasureTheory.integral_congr_ae hae]
    have hint : IntegrableOn (fun t ↦ ‖φ (Set.projIcc (0 : ℝ) T hT.le t)‖ ^ 2) (Ioo (0 : ℝ) T) :=
      (((φ.continuous.comp continuous_projIcc).norm.pow 2).continuousOn.integrableOn_compact
        isCompact_Icc).mono_set Ioo_subset_Icc_self
    calc ∫ t in Ioo (0 : ℝ) T, ‖φ (Set.projIcc (0 : ℝ) T hT.le t)‖ ^ 2
        ≤ ∫ _ in Ioo (0 : ℝ) T, ‖φ‖ ^ 2 :=
          setIntegral_mono_on hint (integrableOn_const measure_Ioo_lt_top.ne) measurableSet_Ioo
            fun t _ ↦ pow_le_pow_left₀ (norm_nonneg _) (ContinuousMap.norm_coe_le_norm φ _) 2
      _ = T * ‖φ‖ ^ 2 := by
          rw [setIntegral_const, Real.volume_real_Ioo_of_le hT.le, sub_zero, smul_eq_mul]
  nlinarith [norm_nonneg ((memLp_cont_projIcc φ).toLp _),
    mul_nonneg (Real.sqrt_nonneg T) (norm_nonneg φ)]

/-- Continuous linear inclusion `C(Icc 0 T, State d) →L[ℝ] StateL2 d T`. -/
def contToL2CLM (d : ℕ) (T : ℝ) [Fact ((0 : ℝ) < T)] :
    C(Icc (0 : ℝ) T, State d) →L[ℝ] StateL2 d T :=
  LinearMap.mkContinuous
    { toFun := fun φ ↦ (memLp_cont_projIcc φ).toLp _
      map_add' := fun φ ψ ↦ by
        apply Lp.ext
        filter_upwards [(memLp_cont_projIcc (φ + ψ)).coeFn_toLp,
          Lp.coeFn_add ((memLp_cont_projIcc φ).toLp _) ((memLp_cont_projIcc ψ).toLp _),
          (memLp_cont_projIcc φ).coeFn_toLp, (memLp_cont_projIcc ψ).coeFn_toLp] with t h1 h2 h3 h4
        rw [h1, h2, Pi.add_apply, h3, h4]; rfl
      map_smul' := fun c φ ↦ by
        apply Lp.ext
        filter_upwards [(memLp_cont_projIcc (c • φ)).coeFn_toLp,
          Lp.coeFn_smul c ((memLp_cont_projIcc φ).toLp _),
          (memLp_cont_projIcc φ).coeFn_toLp] with t h1 h2 h3
        rw [h1, RingHom.id_apply, h2, Pi.smul_apply, h3]; rfl }
    (Real.sqrt T) norm_contToL2_toLp_le

/-- Almost-everywhere evaluation of `contToL2CLM d T φ` on `(0, T)`. -/
theorem contToL2CLM_ae_eq (φ : C(Icc (0 : ℝ) T, State d)) :
    (contToL2CLM d T φ : ℝ → State d) =ᵐ[volume.restrict (Ioo (0 : ℝ) T)]
      fun t ↦ φ (Set.projIcc (0 : ℝ) T (Fact.out : (0 : ℝ) < T).le t) := by
  exact (memLp_cont_projIcc φ).coeFn_toLp

/-- Pointwise norm bound `‖contToL2CLM d T φ‖ ≤ √T * ‖φ‖`. -/
theorem norm_contToL2CLM_apply_le (φ : C(Icc (0 : ℝ) T, State d)) :
    ‖contToL2CLM d T φ‖ ≤ Real.sqrt T * ‖φ‖ := by
  exact norm_contToL2_toLp_le φ

/-- Operator norm bound `‖contToL2CLM d T‖ ≤ √T`. -/
theorem norm_contToL2CLM_le : ‖contToL2CLM d T‖ ≤ Real.sqrt T :=
  ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg T) norm_contToL2CLM_apply_le

/-- Compatibility of `contToL2CLM` with `toContinuousMapL` and `toL2L`. -/
theorem contToL2CLM_toContinuousMapL (u : EnergySpace d T) :
    contToL2CLM d T (toContinuousMapL u) = toL2L u := by
  apply Lp.ext
  filter_upwards [contToL2CLM_ae_eq (toContinuousMapL u), toL2L_ae_eq_toContinuousMapL u]
    with t h1 h2
  rw [h1, h2]

private lemma memLp_mulContOp (A : C(Icc (0 : ℝ) T, State d →L[ℝ] State d)) (w : StateL2 d T) :
    MemLp (fun t ↦ A (Set.projIcc (0 : ℝ) T (Fact.out : (0 : ℝ) < T).le t) (w t)) 2
      (volume.restrict (Ioo (0 : ℝ) T)) := by
  have hmeas : AEStronglyMeasurable
      (fun t ↦ A (Set.projIcc (0 : ℝ) T (Fact.out : (0 : ℝ) < T).le t) (w t))
      (volume.restrict (Ioo (0 : ℝ) T)) :=
    (isBoundedBilinearMap_apply (𝕜 := ℝ) (E := State d) (F := State d)).continuous
      |>.comp_aestronglyMeasurable
        ((A.continuous.comp continuous_projIcc).aestronglyMeasurable.prodMk
          (Lp.aestronglyMeasurable w))
  refine ((Lp.memLp w).norm.const_mul ‖A‖).mono' hmeas (Filter.Eventually.of_forall fun t ↦ ?_)
  exact (ContinuousLinearMap.le_opNorm _ _).trans
    (mul_le_mul_of_nonneg_right (ContinuousMap.norm_coe_le_norm A _) (norm_nonneg _))

private lemma norm_mulContOp_toLp_le (A : C(Icc (0 : ℝ) T, State d →L[ℝ] State d))
    (w : StateL2 d T) : ‖(memLp_mulContOp A w).toLp _‖ ≤ ‖A‖ * ‖w‖ := by
  have hsq : ‖(memLp_mulContOp A w).toLp _‖ ^ 2 ≤ (‖A‖ * ‖w‖) ^ 2 := by
    rw [← Lp.integral_norm_sq_eq_norm_sq, mul_pow, ← Lp.integral_norm_sq_eq_norm_sq w,
      ← MeasureTheory.integral_const_mul]
    have hae : (fun t ↦ ‖((memLp_mulContOp A w).toLp _) t‖ ^ 2) =ᵐ[
        volume.restrict (Ioo (0 : ℝ) T)]
        fun t ↦ ‖A (Set.projIcc (0 : ℝ) T (Fact.out : (0 : ℝ) < T).le t) (w t)‖ ^ 2 := by
      filter_upwards [(memLp_mulContOp A w).coeFn_toLp] with t ht
      rw [ht]
    rw [MeasureTheory.integral_congr_ae hae]
    refine MeasureTheory.integral_mono_ae
      ((memLp_mulContOp A w).integrable_norm_pow two_ne_zero)
      (((Lp.memLp w).integrable_norm_pow two_ne_zero).const_mul (‖A‖ ^ 2))
      (Filter.Eventually.of_forall fun t ↦ ?_)
    have hpt : ‖A (Set.projIcc (0 : ℝ) T (Fact.out : (0 : ℝ) < T).le t) (w t)‖ ≤ ‖A‖ * ‖w t‖ :=
      (ContinuousLinearMap.le_opNorm _ _).trans
        (mul_le_mul_of_nonneg_right (ContinuousMap.norm_coe_le_norm A _) (norm_nonneg _))
    dsimp only
    rw [← mul_pow]; exact pow_le_pow_left₀ (norm_nonneg _) hpt 2
  nlinarith [norm_nonneg ((memLp_mulContOp A w).toLp _),
    mul_nonneg (norm_nonneg A) (norm_nonneg w)]

private def mulContOpL2Aux (A : C(Icc (0 : ℝ) T, State d →L[ℝ] State d)) :
    StateL2 d T →L[ℝ] StateL2 d T :=
  LinearMap.mkContinuous
    { toFun := fun w ↦ (memLp_mulContOp A w).toLp _
      map_add' := fun w₁ w₂ ↦ by
        apply Lp.ext
        filter_upwards [(memLp_mulContOp A (w₁ + w₂)).coeFn_toLp,
          Lp.coeFn_add ((memLp_mulContOp A w₁).toLp _) ((memLp_mulContOp A w₂).toLp _),
          (memLp_mulContOp A w₁).coeFn_toLp, (memLp_mulContOp A w₂).coeFn_toLp,
          Lp.coeFn_add w₁ w₂] with t h1 h2 h3 h4 h5
        rw [h1, h2, Pi.add_apply, h3, h4, h5, Pi.add_apply, map_add]
      map_smul' := fun c w ↦ by
        apply Lp.ext
        filter_upwards [(memLp_mulContOp A (c • w)).coeFn_toLp,
          Lp.coeFn_smul c ((memLp_mulContOp A w).toLp _),
          (memLp_mulContOp A w).coeFn_toLp, Lp.coeFn_smul c w] with t h1 h2 h3 h4
        rw [h1, RingHom.id_apply, h2, Pi.smul_apply, h3, h4, Pi.smul_apply, map_smul] }
    ‖A‖ (norm_mulContOp_toLp_le A)

private lemma mulContOpL2Aux_ae_eq (A : C(Icc (0 : ℝ) T, State d →L[ℝ] State d))
    (w : StateL2 d T) :
    (mulContOpL2Aux A w : ℝ → State d) =ᵐ[volume.restrict (Ioo (0 : ℝ) T)]
      fun t ↦ A (Set.projIcc (0 : ℝ) T (Fact.out : (0 : ℝ) < T).le t) (w t) :=
  (memLp_mulContOp A w).coeFn_toLp

/-- Continuous bilinear multiplication of continuous operator-valued maps
`A : C(Icc 0 T, State d →L[ℝ] State d)` on `w : StateL2 d T`. -/
def mulContOpL2 (d : ℕ) (T : ℝ) [Fact ((0 : ℝ) < T)] :
    C(Icc (0 : ℝ) T, State d →L[ℝ] State d) →L[ℝ] StateL2 d T →L[ℝ] StateL2 d T :=
  LinearMap.mkContinuous
    { toFun := mulContOpL2Aux
      map_add' := fun A B ↦ by
        ext1 w; apply Lp.ext
        filter_upwards [mulContOpL2Aux_ae_eq (A + B) w,
          Lp.coeFn_add (mulContOpL2Aux A w) (mulContOpL2Aux B w),
          mulContOpL2Aux_ae_eq A w, mulContOpL2Aux_ae_eq B w] with t h1 h2 h3 h4
        change (mulContOpL2Aux (A + B) w : ℝ → State d) t =
          ((mulContOpL2Aux A w + mulContOpL2Aux B w : StateL2 d T) : ℝ → State d) t
        rw [h1, h2, Pi.add_apply, h3, h4]; rfl
      map_smul' := fun c A ↦ by
        ext1 w; apply Lp.ext
        filter_upwards [mulContOpL2Aux_ae_eq (c • A) w,
          Lp.coeFn_smul c (mulContOpL2Aux A w), mulContOpL2Aux_ae_eq A w] with t h1 h2 h3
        change (mulContOpL2Aux (c • A) w : ℝ → State d) t =
          ((c • mulContOpL2Aux A w : StateL2 d T) : ℝ → State d) t
        rw [h1, h2, Pi.smul_apply, h3]; rfl }
    1
    (fun A ↦ by
      rw [one_mul]
      exact ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg A) (norm_mulContOp_toLp_le A))

/-- Almost-everywhere evaluation of `mulContOpL2 d T A w` on `(0, T)`. -/
theorem mulContOpL2_ae_eq (A : C(Icc (0 : ℝ) T, State d →L[ℝ] State d)) (w : StateL2 d T) :
    (mulContOpL2 d T A w : ℝ → State d) =ᵐ[volume.restrict (Ioo (0 : ℝ) T)]
      fun t ↦ A (Set.projIcc (0 : ℝ) T (Fact.out : (0 : ℝ) < T).le t) (w t) := by
  exact mulContOpL2Aux_ae_eq A w

/-- Bilinear norm bound `‖mulContOpL2 d T A w‖ ≤ ‖A‖ * ‖w‖`. -/
theorem norm_mulContOpL2_apply_le (A : C(Icc (0 : ℝ) T, State d →L[ℝ] State d)) (w : StateL2 d T) :
    ‖mulContOpL2 d T A w‖ ≤ ‖A‖ * ‖w‖ := by
  exact norm_mulContOp_toLp_le A w

/-- Operator norm bound `‖mulContOpL2 d T‖ ≤ 1`. -/
theorem norm_mulContOpL2_le : ‖mulContOpL2 d T‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun A ↦ by
    rw [one_mul]
    exact ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg A) (norm_mulContOpL2_apply_le A)

private def totalIntegralCLM (d : ℕ) (T : ℝ) [Fact ((0 : ℝ) < T)] :
    StateL2 d T →L[ℝ] State d :=
  let eY : StateL2 d T × State d →L[ℝ] OpY d T :=
    (WithLp.prodContinuousLinearEquiv 2 ℝ (StateL2 d T) (State d)).symm.toContinuousLinearMap
  (evalRightL (H := State d) (a := (0 : ℝ)) (b := T)).comp
    ((opT d T).comp (eY.comp (ContinuousLinearMap.inl ℝ (StateL2 d T) (State d))))

private lemma totalIntegralCLM_apply (q : StateL2 d T) :
    totalIntegralCLM d T q = ∫ s in (0 : ℝ)..T, q s := by
  change evalRightL (opT d T (WithLp.toLp 2 (q, (0 : State d)))) = ∫ s in (0 : ℝ)..T, q s
  rw [evalRightL_opT]; exact zero_add _

/-- Backward tail-integral operator `StateL2 d T →L[ℝ] EnergySpace d T` mapping `q` to the unique
element of `EnergySpace d T` with weak derivative `-q` and left trace `∫ s in 0..T, q s`. -/
def tailIntegralCLM (d : ℕ) (T : ℝ) [Fact ((0 : ℝ) < T)] :
    StateL2 d T →L[ℝ] EnergySpace d T :=
  let eY : StateL2 d T × State d →L[ℝ] OpY d T :=
    (WithLp.prodContinuousLinearEquiv 2 ℝ (StateL2 d T) (State d)).symm.toContinuousLinearMap
  (opT d T).comp (eY.comp ((-(ContinuousLinearMap.id ℝ (StateL2 d T))).prod (totalIntegralCLM d T)))

/-- Pointwise evaluation of `tailIntegralCLM d T` via `volterraPrimitiveLIE`. -/
theorem tailIntegralCLM_apply (q : StateL2 d T) :
    tailIntegralCLM d T q = volterraPrimitiveLIE (WithLp.toLp 2 (-q, ∫ s in (0 : ℝ)..T, q s)) := by
  change opT d T (WithLp.toLp 2 (-q, totalIntegralCLM d T q)) = _
  rw [opT_apply, totalIntegralCLM_apply]

/-- Weak derivative of `tailIntegralCLM d T q` equals `-q`. -/
@[simp]
theorem weakDerivL_tailIntegralCLM (q : StateL2 d T) :
    weakDerivL (tailIntegralCLM d T q) = -q := by
  rw [tailIntegralCLM_apply, weakDerivL_volterraPrimitiveLIE]; rfl

/-- Left boundary trace of `tailIntegralCLM d T q` equals `∫ s in 0..T, q s`. -/
@[simp]
theorem evalLeftL_tailIntegralCLM (q : StateL2 d T) :
    evalLeftL (tailIntegralCLM d T q) = ∫ s in (0 : ℝ)..T, q s := by
  rw [tailIntegralCLM_apply, evalLeftL_volterraPrimitiveLIE]; rfl

/-- Pointwise trace of `tailIntegralCLM d T q` at `t ∈ [0, T]` equals `∫ s in t..T, q s`. -/
@[simp]
theorem evalAtL_tailIntegralCLM (t : Icc (0 : ℝ) T) (q : StateL2 d T) :
    evalAtL t (tailIntegralCLM d T q) = ∫ s in (t : ℝ)..T, q s := by
  have hT : (0 : ℝ) < T := Fact.out
  rw [tailIntegralCLM_apply, evalAtL_volterraPrimitiveLIE]
  change (∫ s in (0 : ℝ)..T, q s) + ∫ s in (0 : ℝ)..(t : ℝ), (-q : StateL2 d T) s =
    ∫ s in (t : ℝ)..T, q s
  have hneg : ∫ s in (0 : ℝ)..(t : ℝ), (-q : StateL2 d T) s = -∫ s in (0 : ℝ)..(t : ℝ), q s := by
    rw [intervalIntegral.integral_of_le t.2.1, intervalIntegral.integral_of_le t.2.1,
      integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo, ← MeasureTheory.integral_neg]
    exact integral_congr_ae
      ((ae_restrict_of_ae_restrict_of_subset (Ioo_subset_Ioo_right t.2.2) (Lp.coeFn_neg q)).mono
        fun s hs ↦ hs)
  have hsplit := intervalIntegral.integral_add_adjacent_intervals
    (intervalIntegrable_stateL2 q (left_mem_Icc.mpr hT.le) t.2)
    (intervalIntegrable_stateL2 q t.2 (right_mem_Icc.mpr hT.le))
  rw [hneg, ← hsplit]; abel

/-- Right boundary trace of `tailIntegralCLM d T q` vanishes identically. -/
@[simp]
theorem evalRightL_tailIntegralCLM (q : StateL2 d T) :
    evalRightL (tailIntegralCLM d T q) = 0 := by
  rw [← evalAtL_rightEndpoint, evalAtL_tailIntegralCLM, coe_rightEndpoint,
    intervalIntegral.integral_same]

/-- Almost-everywhere formula for `toL2L (tailIntegralCLM d T q)` on `(0, T)`. -/
theorem toL2L_tailIntegralCLM_ae_eq (q : StateL2 d T) :
    (toL2L (tailIntegralCLM d T q) : ℝ → State d) =ᵐ[volume.restrict (Ioo (0 : ℝ) T)]
      fun t ↦ ∫ s in t..T, q s := by
  filter_upwards [toL2L_ae_eq_evalExt (tailIntegralCLM d T q),
    ae_restrict_mem measurableSet_Ioo] with t ht htIoo
  rw [ht, evalExt_of_mem _ (Ioo_subset_Icc_self htIoo), evalAtL_tailIntegralCLM]

/-- Operator norm bound `‖tailIntegralCLM d T‖ ≤ √(1 + T)`. -/
theorem norm_tailIntegralCLM_le : ‖tailIntegralCLM d T‖ ≤ Real.sqrt (1 + T) := by
  have hT : (0 : ℝ) < T := Fact.out
  refine ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg (1 + T)) fun q ↦ ?_
  have hint_le : ‖∫ s in (0 : ℝ)..T, q s‖ ≤ Real.sqrt T * ‖q‖ := by
    rw [intervalIntegral.integral_of_le hT.le, integral_Ioc_eq_integral_Ioo]
    exact norm_integral_Ioo_stateL2_le q
  have hsq : ‖tailIntegralCLM d T q‖ ^ 2 ≤ (Real.sqrt (1 + T) * ‖q‖) ^ 2 := by
    rw [norm_sq_eq, weakDerivL_tailIntegralCLM, evalLeftL_tailIntegralCLM, norm_neg, mul_pow,
      Real.sq_sqrt (by linarith)]
    have hsq_int : ‖∫ s in (0 : ℝ)..T, q s‖ ^ 2 ≤ T * ‖q‖ ^ 2 :=
      (pow_le_pow_left₀ (norm_nonneg _) hint_le 2).trans_eq (by rw [mul_pow, Real.sq_sqrt hT.le])
    linarith
  nlinarith [norm_nonneg (tailIntegralCLM d T q),
    mul_nonneg (Real.sqrt_nonneg (1 + T)) (norm_nonneg q)]

/-- Integration-by-parts identity pairing `q ∈ L²(0, T; ℝ^d)` against `v ∈ EnergySpace d T` via
`tailIntegralCLM d T q`. -/
theorem integral_inner_eq_tailIntegral (q : StateL2 d T) (v : EnergySpace d T) :
    (∫ t in Ioo (0 : ℝ) T, ⟪q t, toL2L v t⟫_ℝ) =
      ⟪evalLeftL (tailIntegralCLM d T q), evalLeftL v⟫_ℝ +
        ∫ t in Ioo (0 : ℝ) T, ⟪toL2L (tailIntegralCLM d T q) t, weakDerivL v t⟫_ℝ := by
  have hT : (0 : ℝ) < T := Fact.out
  have hibp := integral_inner_weakDerivL_eq_sub (tailIntegralCLM d T q) v
  rw [weakDerivL_tailIntegralCLM, evalRightL_tailIntegralCLM, inner_zero_left, zero_sub,
    intervalIntegral.integral_of_le hT.le, intervalIntegral.integral_of_le hT.le,
    integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo] at hibp
  have hneg : ∫ t in Ioo (0 : ℝ) T, ⟪(-q : StateL2 d T) t, toL2L v t⟫_ℝ =
      -∫ t in Ioo (0 : ℝ) T, ⟪q t, toL2L v t⟫_ℝ := by
    rw [← MeasureTheory.integral_neg]
    refine integral_congr_ae ((Lp.coeFn_neg q).mono fun t ht ↦ ?_)
    dsimp only; rw [ht, Pi.neg_apply, inner_neg_left]
  rw [hneg] at hibp; linarith

/-- Continuous adjoint Jacobian `t ↦ (DF(u(t)))†` on `[0, T]` for `C¹` vector fields `F`. -/
def adjJacobianCont (F : State d → State d) (hF : ContDiff ℝ 1 F) (u : EnergySpace d T) :
    C(Icc (0 : ℝ) T, State d →L[ℝ] State d) :=
  ⟨fun t ↦ ContinuousLinearMap.adjoint (fderiv ℝ F (toContinuousMapL u t)),
    ContinuousLinearMap.adjoint.continuous.comp
      ((hF.continuous_fderiv one_ne_zero).comp (toContinuousMapL u).continuous)⟩

/-- Unfolding identity for `adjJacobianCont`. -/
theorem adjJacobianCont_def (F : State d → State d) (hF : ContDiff ℝ 1 F) (u : EnergySpace d T) :
    adjJacobianCont F hF u =
      ⟨fun t ↦ ContinuousLinearMap.adjoint (fderiv ℝ F (toContinuousMapL u t)),
        ContinuousLinearMap.adjoint.continuous.comp
          ((hF.continuous_fderiv one_ne_zero).comp (toContinuousMapL u).continuous)⟩ := by rfl

/-- Pointwise evaluation of `adjJacobianCont`. -/
@[simp]
theorem adjJacobianCont_apply (F : State d → State d) (hF : ContDiff ℝ 1 F)
    (u : EnergySpace d T) (t : Icc (0 : ℝ) T) :
    adjJacobianCont F hF u t =
      ContinuousLinearMap.adjoint (fderiv ℝ F (toContinuousMapL u t)) := by rfl

/-- Adjoint-Jacobian-weighted residual `(DF(u))† (u' - F(u) - f)` in `L²(0, T; ℝ^d)`, defined
unconditionally without a differentiability proof argument and returning `0` when the integrand is
not in `L²(0, T; ℝ^d)`. -/
def adjJacobianResid (F : State d → State d) (f : StateL2 d T)
    (u : EnergySpace d T) : StateL2 d T := by
  classical
  exact if h : MemLp
      (fun t ↦ ContinuousLinearMap.adjoint (fderiv ℝ F (evalExt u t)) (residualL2 F f u t))
      2 (volume.restrict (Ioo (0 : ℝ) T)) then
    h.toLp (fun t ↦ ContinuousLinearMap.adjoint (fderiv ℝ F (evalExt u t)) (residualL2 F f u t))
  else 0

/-- Unfolding identity for `adjJacobianResid` when the integrand lies in `L²`. -/
theorem adjJacobianResid_eq_toLp {F : State d → State d} {f : StateL2 d T} {u : EnergySpace d T}
    (h : MemLp
      (fun t ↦ ContinuousLinearMap.adjoint (fderiv ℝ F (evalExt u t)) (residualL2 F f u t))
      2 (volume.restrict (Ioo (0 : ℝ) T))) :
    adjJacobianResid F f u =
      h.toLp (fun t ↦ ContinuousLinearMap.adjoint (fderiv ℝ F (evalExt u t))
        (residualL2 F f u t)) := by
  classical simp only [adjJacobianResid, h, ↓reduceDIte]

/-- Square-integrability of `t ↦ (DF(u(t)))† (residualL2 F f u t)` for `C¹` vector fields `F`. -/
theorem memLp_adjJacobianResid {F : State d → State d} (hF : ContDiff ℝ 1 F) (f : StateL2 d T)
    (u : EnergySpace d T) :
    MemLp (fun t ↦ ContinuousLinearMap.adjoint (fderiv ℝ F (evalExt u t)) (residualL2 F f u t))
      2 (volume.restrict (Ioo (0 : ℝ) T)) := by
  have heq : (fun t ↦ ContinuousLinearMap.adjoint (fderiv ℝ F (evalExt u t))
        (residualL2 F f u t)) =
      fun t ↦ adjJacobianCont F hF u (Set.projIcc (0 : ℝ) T (Fact.out : (0 : ℝ) < T).le t)
        (residualL2 F f u t) := by
    ext t; rw [adjJacobianCont_apply, evalExt_def, evalAtL_eq_toContinuousMapL_apply]
  rw [heq]; exact memLp_mulContOp (adjJacobianCont F hF u) (residualL2 F f u)

/-- Factorization of `adjJacobianResid` via `mulContOpL2` for `C¹` vector fields `F`. -/
theorem adjJacobianResid_eq_mulContOpL2 {F : State d → State d} (hF : ContDiff ℝ 1 F)
    (f : StateL2 d T) (u : EnergySpace d T) :
    adjJacobianResid F f u = mulContOpL2 d T (adjJacobianCont F hF u) (residualL2 F f u) := by
  have h := memLp_adjJacobianResid hF f u
  rw [adjJacobianResid_eq_toLp h]
  apply Lp.ext
  filter_upwards [h.coeFn_toLp,
    mulContOpL2_ae_eq (adjJacobianCont F hF u) (residualL2 F f u)] with t h1 h2
  rw [h1, h2, adjJacobianCont_apply, evalExt_def, evalAtL_eq_toContinuousMapL_apply]

/-- Almost-everywhere evaluation of `adjJacobianResid F f u` on `(0, T)`. -/
theorem adjJacobianResid_ae_eq {F : State d → State d} (hF : ContDiff ℝ 1 F) (f : StateL2 d T)
    (u : EnergySpace d T) :
    (adjJacobianResid F f u : ℝ → State d) =ᵐ[volume.restrict (Ioo (0 : ℝ) T)]
      fun t ↦ ContinuousLinearMap.adjoint (fderiv ℝ F (evalExt u t)) (residualL2 F f u t) := by
  have h := memLp_adjJacobianResid hF f u
  rw [adjJacobianResid_eq_toLp h]; exact h.coeFn_toLp

/-- First component `\widetilde{f}(u)` of the nonlinear operator `opG F f g`. -/
def opGF (F : State d → State d) (f : StateL2 d T) (u : EnergySpace d T) : StateL2 d T :=
  -composeL2 F u - f - toL2L (tailIntegralCLM d T (adjJacobianResid F f u))

/-- Unfolding identity for `opGF`. -/
theorem opGF_def (F : State d → State d) (f : StateL2 d T) (u : EnergySpace d T) :
    opGF F f u = -composeL2 F u - f - toL2L (tailIntegralCLM d T (adjJacobianResid F f u)) := by
  rfl

/-- Second component `\widetilde{g}(u)` of the nonlinear operator `opG F f g`. -/
def opGg (F : State d → State d) (f : StateL2 d T) (g : State d) (u : EnergySpace d T) :
    State d :=
  -g - evalLeftL (tailIntegralCLM d T (adjJacobianResid F f u))

/-- Unfolding identity for `opGg`. -/
theorem opGg_def (F : State d → State d) (f : StateL2 d T) (g : State d) (u : EnergySpace d T) :
    opGg F f g u = -g - evalLeftL (tailIntegralCLM d T (adjJacobianResid F f u)) := by rfl

/-- Nonlinear operator `G(u) = (\widetilde{f}(u), \widetilde{g}(u))` mapping `EnergySpace d T` into
`OpY d T`. -/
def opG (F : State d → State d) (f : StateL2 d T) (g : State d) (u : EnergySpace d T) : OpY d T :=
  WithLp.toLp 2 (opGF F f u, opGg F f g u)

/-- Unfolding identity for `opG`. -/
theorem opG_def (F : State d → State d) (f : StateL2 d T) (g : State d) (u : EnergySpace d T) :
    opG F f g u = WithLp.toLp 2 (opGF F f u, opGg F f g u) := by rfl

/-- First coordinate of `opG F f g u`. -/
@[simp]
theorem opG_fst (F : State d → State d) (f : StateL2 d T) (g : State d) (u : EnergySpace d T) :
    (opG F f g u).fst = opGF F f u := by rfl

/-- Second coordinate of `opG F f g u`. -/
@[simp]
theorem opG_snd (F : State d → State d) (f : StateL2 d T) (g : State d) (u : EnergySpace d T) :
    (opG F f g u).snd = opGg F f g u := by rfl

/-- Smooth-factorization representation of `opGF` for `C¹` vector fields `F`. -/
theorem opGF_eq_of_contDiff {F : State d → State d} (hF : ContDiff ℝ 1 F) (f : StateL2 d T)
    (u : EnergySpace d T) :
    opGF F f u = -composeL2 F u - f -
      toL2L (tailIntegralCLM d T
        (mulContOpL2 d T (adjJacobianCont F hF u) (residualL2 F f u))) := by
  rw [opGF_def, adjJacobianResid_eq_mulContOpL2 hF]

/-- Smooth-factorization representation of `opGg` for `C¹` vector fields `F`. -/
theorem opGg_eq_of_contDiff {F : State d → State d} (hF : ContDiff ℝ 1 F) (f : StateL2 d T)
    (g : State d) (u : EnergySpace d T) :
    opGg F f g u = -g -
      evalLeftL (tailIntegralCLM d T
        (mulContOpL2 d T (adjJacobianCont F hF u) (residualL2 F f u))) := by
  rw [opGg_def, adjJacobianResid_eq_mulContOpL2 hF]

private lemma adjJacobianResid_ae_eq_expanded {F : State d → State d} (hF : ContDiff ℝ 1 F)
    (f : StateL2 d T) (u : EnergySpace d T) :
    (adjJacobianResid F f u : ℝ → State d) =ᵐ[volume.restrict (Ioo (0 : ℝ) T)]
      fun s ↦ ContinuousLinearMap.adjoint (fderiv ℝ F (evalExt u s))
        (weakDerivL u s - F (evalExt u s) - f s) := by
  filter_upwards [adjJacobianResid_ae_eq hF f u, residualL2_ae_eq hF.continuous f u] with s h1 h2
  rw [h1, h2]

/-- Pointwise almost-everywhere formula for `opGF F f u` on `(0, T)`. -/
theorem opGF_ae_eq {F : State d → State d} (hF : ContDiff ℝ 1 F) (f : StateL2 d T)
    (u : EnergySpace d T) :
    (opGF F f u : ℝ → State d) =ᵐ[volume.restrict (Ioo (0 : ℝ) T)]
      fun t ↦ -F (evalExt u t) - f t -
        ∫ s in t..T, ContinuousLinearMap.adjoint (fderiv ℝ F (evalExt u s))
          (weakDerivL u s - F (evalExt u s) - f s) := by
  rw [opGF_def]
  let ψ := tailIntegralCLM d T (adjJacobianResid F f u)
  filter_upwards [Lp.coeFn_sub (-composeL2 F u - f) (toL2L ψ), Lp.coeFn_sub (-composeL2 F u) f,
    Lp.coeFn_neg (composeL2 F u), composeL2_ae_eq hF.continuous u,
    toL2L_tailIntegralCLM_ae_eq (adjJacobianResid F f u),
    ae_restrict_mem measurableSet_Ioo] with t hsub1 hsub2 hneg hcomp htail htIoo
  rw [hsub1, Pi.sub_apply, hsub2, Pi.sub_apply, hneg, Pi.neg_apply, hcomp, htail]
  congr 1
  rw [intervalIntegral.integral_of_le htIoo.2.le, intervalIntegral.integral_of_le htIoo.2.le,
    integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
  exact integral_congr_ae
    (ae_restrict_of_ae_restrict_of_subset (Ioo_subset_Ioo_left htIoo.1.le)
      (adjJacobianResid_ae_eq_expanded hF f u))

/-- Explicit integral formula for `opGg F f g u`. -/
theorem opGg_eq {F : State d → State d} (hF : ContDiff ℝ 1 F) (f : StateL2 d T) (g : State d)
    (u : EnergySpace d T) :
    opGg F f g u =
      -g - ∫ s in (0 : ℝ)..T, ContinuousLinearMap.adjoint (fderiv ℝ F (evalExt u s))
        (weakDerivL u s - F (evalExt u s) - f s) := by
  have hT : (0 : ℝ) < T := Fact.out
  rw [opGg_def, evalLeftL_tailIntegralCLM]
  congr 1
  rw [intervalIntegral.integral_of_le hT.le, intervalIntegral.integral_of_le hT.le,
    integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
  exact integral_congr_ae (adjJacobianResid_ae_eq_expanded hF f u)

end NonlinearOperator

/-! ### 4. Bilinear Form `QForm` and Operator Reformulation -/

section OperatorReformulation

variable {d : ℕ} {T : ℝ} [Fact ((0 : ℝ) < T)]

/-- Auxiliary functional `Q(u, v; f, g)` splitting `firstOrderVariation F f g u v` as
`⟪u, v⟫_ℝ - QForm F f g u v`. -/
def QForm (F : State d → State d) (f : StateL2 d T) (g : State d)
    (u v : EnergySpace d T) : ℝ :=
  (∫ t in Ioo (0 : ℝ) T, ⟪residualL2 F f u t, fderiv ℝ F (evalExt u t) (evalExt v t)⟫_ℝ) +
    (∫ t in Ioo (0 : ℝ) T, ⟪(composeL2 F u + f) t, weakDerivL v t⟫_ℝ) +
    ⟪g, evalLeftL v⟫_ℝ

/-- Unfolding identity for `QForm`. -/
theorem QForm_def (F : State d → State d) (f : StateL2 d T) (g : State d)
    (u v : EnergySpace d T) :
    QForm F f g u v =
      (∫ t in Ioo (0 : ℝ) T, ⟪residualL2 F f u t, fderiv ℝ F (evalExt u t) (evalExt v t)⟫_ℝ) +
        (∫ t in Ioo (0 : ℝ) T, ⟪(composeL2 F u + f) t, weakDerivL v t⟫_ℝ) +
        ⟪g, evalLeftL v⟫_ℝ := by rfl

/-- Rewritten first-order variation identity
`firstOrderVariation F f g u v = ⟪u, v⟫_ℝ - QForm F f g u v`. -/
theorem firstOrderVariation_eq_inner_sub_QForm {F : State d → State d} (hF : ContDiff ℝ 1 F)
    (f : StateL2 d T) (g : State d) (u v : EnergySpace d T) :
    firstOrderVariation F f g u v = ⟪u, v⟫_ℝ - QForm F f g u v := by
  let μ : Measure ℝ := volume.restrict (Ioo (0 : ℝ) T)
  have hDFv_mem : MemLp (fun t ↦ fderiv ℝ F (evalExt u t) (evalExt v t)) 2 μ :=
    memLp_two_Ioo_of_continuousOn_Icc
      ((hF.continuous_fderiv_apply one_ne_zero).comp
        ((continuous_evalExt u).prodMk (continuous_evalExt v))).continuousOn
  have hint_res_DF : Integrable
      (fun t ↦ ⟪residualL2 F f u t, fderiv ℝ F (evalExt u t) (evalExt v t)⟫_ℝ) μ :=
    (Lp.memLp (residualL2 F f u)).integrable_inner (𝕜 := ℝ) hDFv_mem
  have hint_res_v' : Integrable (fun t ↦ ⟪residualL2 F f u t, weakDerivL v t⟫_ℝ) μ :=
    (Lp.memLp (residualL2 F f u)).integrable_inner (𝕜 := ℝ) (Lp.memLp (weakDerivL v))
  have hint_u'_v' : Integrable (fun t ↦ ⟪weakDerivL u t, weakDerivL v t⟫_ℝ) μ :=
    (Lp.memLp (weakDerivL u)).integrable_inner (𝕜 := ℝ) (Lp.memLp (weakDerivL v))
  have hint_Ff_v' : Integrable (fun t ↦ ⟪(composeL2 F u + f) t, weakDerivL v t⟫_ℝ) μ :=
    (Lp.memLp (composeL2 F u + f)).integrable_inner (𝕜 := ℝ) (Lp.memLp (weakDerivL v))
  have hsplit1 :
      ∫ t in Ioo (0 : ℝ) T,
        ⟪residualL2 F f u t, weakDerivL v t - fderiv ℝ F (evalExt u t) (evalExt v t)⟫_ℝ =
      (∫ t in Ioo (0 : ℝ) T, ⟪residualL2 F f u t, weakDerivL v t⟫_ℝ) -
        ∫ t in Ioo (0 : ℝ) T, ⟪residualL2 F f u t, fderiv ℝ F (evalExt u t) (evalExt v t)⟫_ℝ := by
    rw [← MeasureTheory.integral_sub hint_res_v' hint_res_DF]
    exact integral_congr_ae (Filter.Eventually.of_forall fun t ↦ inner_sub_right _ _ _)
  have hres_eq : residualL2 F f u = weakDerivL u - (composeL2 F u + f) := by
    rw [residualL2_def, sub_sub]
  have hsplit2 :
      ∫ t in Ioo (0 : ℝ) T, ⟪residualL2 F f u t, weakDerivL v t⟫_ℝ =
      (∫ t in Ioo (0 : ℝ) T, ⟪weakDerivL u t, weakDerivL v t⟫_ℝ) -
        ∫ t in Ioo (0 : ℝ) T, ⟪(composeL2 F u + f) t, weakDerivL v t⟫_ℝ := by
    rw [← MeasureTheory.integral_sub hint_u'_v' hint_Ff_v', hres_eq]
    refine integral_congr_ae ((Lp.coeFn_sub (weakDerivL u) (composeL2 F u + f)).mono fun t ht ↦ ?_)
    dsimp only; rw [ht, Pi.sub_apply, inner_sub_left]
  rw [firstOrderVariation_def, hsplit1, hsplit2, QForm_def, inner_eq_integral_add, inner_sub_left]
  ring

/-- Cancellation identity pairing `QForm` with `opG`. -/
theorem QForm_add_opG_eq_zero {F : State d → State d} (hF : ContDiff ℝ 1 F)
    (f : StateL2 d T) (g : State d) (u v : EnergySpace d T) :
    QForm F f g u v +
      (∫ t in Ioo (0 : ℝ) T, ⟪(opG F f g u).fst t, weakDerivL v t⟫_ℝ) +
      ⟪(opG F f g u).snd, evalLeftL v⟫_ℝ = 0 := by
  let μ : Measure ℝ := volume.restrict (Ioo (0 : ℝ) T)
  let q : StateL2 d T := adjJacobianResid F f u
  let ψ : EnergySpace d T := tailIntegralCLM d T q
  have hterm1 :
      ∫ t in Ioo (0 : ℝ) T, ⟪residualL2 F f u t, fderiv ℝ F (evalExt u t) (evalExt v t)⟫_ℝ =
      ⟪evalLeftL ψ, evalLeftL v⟫_ℝ +
        ∫ t in Ioo (0 : ℝ) T, ⟪toL2L ψ t, weakDerivL v t⟫_ℝ := by
    rw [← integral_inner_eq_tailIntegral q v]
    refine integral_congr_ae ?_
    filter_upwards [adjJacobianResid_ae_eq hF f u, toL2L_ae_eq_evalExt v] with t hq hv
    rw [hq, hv, ContinuousLinearMap.adjoint_inner_left]
  have hopGF_eq : opGF F f u = -(composeL2 F u + f) - toL2L ψ := by rw [opGF_def]; abel
  have hint_Ff_neg : Integrable (fun t ↦ -⟪(composeL2 F u + f) t, weakDerivL v t⟫_ℝ) μ :=
    ((Lp.memLp (composeL2 F u + f)).integrable_inner (𝕜 := ℝ) (Lp.memLp (weakDerivL v))).neg
  have hint_ψ : Integrable (fun t ↦ ⟪toL2L ψ t, weakDerivL v t⟫_ℝ) μ :=
    (Lp.memLp (toL2L ψ)).integrable_inner (𝕜 := ℝ) (Lp.memLp (weakDerivL v))
  have hterm2 :
      ∫ t in Ioo (0 : ℝ) T, ⟪(opG F f g u).fst t, weakDerivL v t⟫_ℝ =
      -(∫ t in Ioo (0 : ℝ) T, ⟪(composeL2 F u + f) t, weakDerivL v t⟫_ℝ) -
        ∫ t in Ioo (0 : ℝ) T, ⟪toL2L ψ t, weakDerivL v t⟫_ℝ := by
    rw [opG_fst, hopGF_eq, ← MeasureTheory.integral_neg,
      ← MeasureTheory.integral_sub hint_Ff_neg hint_ψ]
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_sub (-(composeL2 F u + f)) (toL2L ψ),
      Lp.coeFn_neg (composeL2 F u + f)] with t hsub hneg
    rw [hsub, Pi.sub_apply, hneg, Pi.neg_apply, inner_sub_left, inner_neg_left]
  have hterm3 :
      ⟪(opG F f g u).snd, evalLeftL v⟫_ℝ = -⟪g, evalLeftL v⟫_ℝ - ⟪evalLeftL ψ, evalLeftL v⟫_ℝ := by
    rw [opG_snd, opGg_def, inner_sub_left, inner_neg_left]
  rw [QForm_def, hterm1, hterm2, hterm3]; ring

/-- Operator representation of the first-order variation:
`firstOrderVariation F f g u v = ⟪u + opT d T (opG F f g u), v⟫_ℝ`. -/
theorem firstOrderVariation_eq_inner_add_opT_opG {F : State d → State d} (hF : ContDiff ℝ 1 F)
    (f : StateL2 d T) (g : State d) (u v : EnergySpace d T) :
    firstOrderVariation F f g u v = ⟪u + opT d T (opG F f g u), v⟫_ℝ := by
  rw [firstOrderVariation_eq_inner_sub_QForm hF, inner_add_left, inner_opT_left]
  linarith [QForm_add_opG_eq_zero hF f g u v]

/-- Operator representation of the first-order variation on a closed subspace `V` using `opTh V`. -/
theorem firstOrderVariation_eq_inner_add_opTh_opG {F : State d → State d} (hF : ContDiff ℝ 1 F)
    (f : StateL2 d T) (g : State d) (V : Submodule ℝ (EnergySpace d T)) [CompleteSpace V]
    (u : EnergySpace d T) {v : EnergySpace d T} (hv : v ∈ V) :
    firstOrderVariation F f g u v = ⟪u + opTh V (opG F f g u), v⟫_ℝ := by
  rw [firstOrderVariation_eq_inner_add_opT_opG hF, inner_add_left, inner_add_left,
    inner_opT_left, inner_opTh_left_of_mem V _ hv]

/-- Equivalence between `u + opT d T (opG F f g u) = 0` and vanishing of `firstOrderVariation`
against all test functions in `EnergySpace d T`. -/
theorem opT_opG_eq_zero_iff_firstOrderVariation {F : State d → State d} (hF : ContDiff ℝ 1 F)
    (f : StateL2 d T) (g : State d) (u : EnergySpace d T) :
    u + opT d T (opG F f g u) = 0 ↔
      ∀ v : EnergySpace d T, firstOrderVariation F f g u v = 0 := by
  constructor
  · intro h v; rw [firstOrderVariation_eq_inner_add_opT_opG hF, h, inner_zero_left]
  · intro h
    have h0 := h (u + opT d T (opG F f g u))
    rw [firstOrderVariation_eq_inner_add_opT_opG hF, inner_self_eq_zero] at h0; exact h0

/-- Every strong solution of the IVP satisfies `u + opT d T (opG F f g u) = 0`. -/
theorem opT_opG_eq_zero_of_isStrongSolution {F : State d → State d} (hF : ContDiff ℝ 1 F)
    {f : StateL2 d T} {g : State d} {u : EnergySpace d T} (hu : IsStrongSolution F f g u) :
    u + opT d T (opG F f g u) = 0 :=
  (opT_opG_eq_zero_iff_firstOrderVariation hF f g u).mpr
    (firstOrderVariation_eq_zero_of_isStrongSolution hF hu)

/-- Equivalence between `u + opTh V (opG F f g u) = 0` and vanishing of `firstOrderVariation` on a
closed subspace `V`, for `u ∈ V`. -/
theorem opTh_opG_eq_zero_iff_firstOrderVariation {F : State d → State d} (hF : ContDiff ℝ 1 F)
    (f : StateL2 d T) (g : State d) (V : Submodule ℝ (EnergySpace d T)) [CompleteSpace V]
    {u : EnergySpace d T} (hu : u ∈ V) :
    u + opTh V (opG F f g u) = 0 ↔ ∀ v ∈ V, firstOrderVariation F f g u v = 0 := by
  constructor
  · intro h v hv; rw [firstOrderVariation_eq_inner_add_opTh_opG hF f g V u hv, h, inner_zero_left]
  · intro h
    have hmem : u + opTh V (opG F f g u) ∈ V := V.add_mem hu (opTh_mem V (opG F f g u))
    have h0 := h (u + opTh V (opG F f g u)) hmem
    rw [firstOrderVariation_eq_inner_add_opTh_opG hF f g V u hmem, inner_self_eq_zero] at h0
    exact h0

/-- Projection form of the discrete operator equivalence on a closed subspace `V`, for `u ∈ V`. -/
theorem starProjection_opT_opG_eq_zero_iff_firstOrderVariation {F : State d → State d}
    (hF : ContDiff ℝ 1 F) (f : StateL2 d T) (g : State d) (V : Submodule ℝ (EnergySpace d T))
    [CompleteSpace V] {u : EnergySpace d T} (hu : u ∈ V) :
    u + V.starProjection (opT d T (opG F f g u)) = 0 ↔
      ∀ v ∈ V, firstOrderVariation F f g u v = 0 := by
  simpa only [opTh_apply] using opTh_opG_eq_zero_iff_firstOrderVariation hF f g V hu

/-- Every local least-squares minimizer on a closed subspace `V` satisfies
`u + opTh V (opG F f g u) = 0`. -/
theorem opTh_opG_eq_zero_of_isLocalLsfemMinimizer {F : State d → State d} (hF : ContDiff ℝ 1 F)
    {f : StateL2 d T} {g : State d} {V : Submodule ℝ (EnergySpace d T)} [CompleteSpace V]
    {u : EnergySpace d T} (hu : IsLocalLsfemMinimizer F f g V u) :
    u + opTh V (opG F f g u) = 0 :=
  (opTh_opG_eq_zero_iff_firstOrderVariation hF f g V
    ((isLocalLsfemMinimizer_def F f g V u).mp hu).1).mpr
    (firstOrderVariation_eq_zero_of_isLocalLsfemMinimizer hF hu)

/-- Every local least-squares minimizer on a closed subspace `V` satisfies
`u + V.starProjection (opT d T (opG F f g u)) = 0`. -/
theorem starProjection_opT_opG_eq_zero_of_isLocalLsfemMinimizer {F : State d → State d}
    (hF : ContDiff ℝ 1 F) {f : StateL2 d T} {g : State d} {V : Submodule ℝ (EnergySpace d T)}
    [CompleteSpace V] {u : EnergySpace d T} (hu : IsLocalLsfemMinimizer F f g V u) :
    u + V.starProjection (opT d T (opG F f g u)) = 0 := by
  simpa only [opTh_apply] using opTh_opG_eq_zero_of_isLocalLsfemMinimizer hF hu

/-- Every global least-squares minimizer on a closed subspace `V` satisfies
`u + opTh V (opG F f g u) = 0`. -/
theorem opTh_opG_eq_zero_of_isLsfemMinimizer {F : State d → State d} (hF : ContDiff ℝ 1 F)
    {f : StateL2 d T} {g : State d} {V : Submodule ℝ (EnergySpace d T)} [CompleteSpace V]
    {u : EnergySpace d T} (hu : IsLsfemMinimizer F f g V u) :
    u + opTh V (opG F f g u) = 0 :=
  opTh_opG_eq_zero_of_isLocalLsfemMinimizer hF hu.isLocalLsfemMinimizer

/-- Every global least-squares minimizer on a closed subspace `V` satisfies
`u + V.starProjection (opT d T (opG F f g u)) = 0`. -/
theorem starProjection_opT_opG_eq_zero_of_isLsfemMinimizer {F : State d → State d}
    (hF : ContDiff ℝ 1 F) {f : StateL2 d T} {g : State d} {V : Submodule ℝ (EnergySpace d T)}
    [CompleteSpace V] {u : EnergySpace d T} (hu : IsLsfemMinimizer F f g V u) :
    u + V.starProjection (opT d T (opG F f g u)) = 0 :=
  starProjection_opT_opG_eq_zero_of_isLocalLsfemMinimizer hF hu.isLocalLsfemMinimizer

end OperatorReformulation

end Papers.arxiv_2109_15133

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vicente F. Candela, "On the Adimensional
   Scale Invariant Steffensen (ASIS) Method", arXiv:2106.07603 (arXiv:2106.07603v1),
   https://arxiv.org/abs/2106.07603. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Normed.Operator.LinearIsometry
public import Papers.arxiv_2106_07603.BanachOperators
public import Papers.arxiv_2106_07603.ScalarExamples

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Equiv
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Normed.Operator.NormedSpace
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Banach-Space Adimensional Form and Convergence of the ASIS Method

Formalization under standard Lean axioms of the Banach-space adimensional transformation,
optimal majorant error bounds for Steffensen's method on adimensional operators, and semilocal
convergence, scale/isomorphism equivariance, scalar reduction, root uniqueness, and adimensional
convergence orders of the Adimensional Scale Invariant Steffensen (ASIS) method from Sections 5.2
and 5.3 of Vicente F. Candela, *On the Adimensional Scale Invariant Steffensen (ASIS) Method*
(`arXiv:2106.07603`).

## Main declarations

- Banach adimensional form: `adimCoord`, `adimUncoord`, `adimInit`, `adimForm`,
  `adimUncoord_adimCoord`, `adimCoord_adimUncoord`, `adimUncoord_adimInit`, `adimForm_adimCoord`,
  `adimForm_eq_zero_iff`, `norm_adimForm_adimInit`, `fderiv_adimForm`, `fderiv_adimForm_adimInit`,
  `isInvertibleCLM_fderiv_adimForm_iff`, `clmInv_fderiv_adimUncoord`,
  `norm_fderiv_fderiv_adimForm_le`, `adimForm_properties`.
- Banach Steffensen method & optimal bounds: `banachSteffensenStep`, `banachSteffensenIter`,
  `banachSteffensenStep_equiv`, `banachSteffensenIter_equiv`,
  `banachSteffensenStep_eq_scalarSteffensenStep`, `banachSteffensenIter_adimQuad_zero`,
  `steffensen_adim_bounds`, `steffensen_adim_convergence`, `steffensen_adim_bounds_optimal`,
  `steffensen_adim_literal_e_counterexample`, `hasQOrderAtLeast_steffSeqD_two`,
  `hasQOrderAtLeast_steffSeqD_half_one`.
- Banach ASIS method, equivariance & scalar bridge: `asisDualIter`, `asisIter`,
  `asisIter_zero_of_invertible`, `adimInit_equiv`, `adimForm_equiv`, `asisDualIter_equiv`,
  `asisIter_equiv`, `asisDualIter_real_eq`, `asisIter_eq_scalarAsisIter`,
  `asisIter_succ_eq_primal_step`, `asisIter_affine_eq_root`.
- Semilocal ASIS convergence, uniqueness & orders: `asis_bounds`, `asis_convergence`,
  `asis_unique_root_and_eq_newton_limit`, `hasAQOrderAtLeast_asisIter_two`,
  `hasAROrderAtLeast_asisIter_two`, `hasAQOrderAtLeast_asisIter_one_of_eq_half`,
  `hasAROrderAtLeast_asisIter_one_of_eq_half`, `asis_primal_formula_counterexample`.

## Source correspondence

- `dimitstefarx.tex`: Definition 6 and Equations `(16)`--`(18)`
  (`§5.2`, lines 635--649); Remark on one-step linear/affine convergence (`§5.2`, line 655);
  `\label{G}`, optimality on $q_a$, and AQ/AR order discussion (`§5.1`--`§5.3`, lines 604,
  668--736); `\label{prin}` and divided-difference invertibility remark (`§5.3`, lines 740--758).

## Formalization Notes

1. `§5.3` (`\label{G}`, line 681): item `(e)` writes $\|y_{n+1} - y_0\| \le r_n$ in place of
   $\|y_n - y_0\| \le r_n$ (equivalently $\|y_{n+1} - y_0\| \le r_{n+1}$). At $n = 0$, $r_0 = 0$,
   whereas on $G = q_a$ with $y_0 = 0$ ($0 \le a \le 1/2$), $\|y_1 - y_0\| = (1 - a / 2)^{-1} > 0$
   (`steffensen_adim_literal_e_counterexample`; sharp bounds proved in `steffensen_adim_bounds` and
   `steffensen_adim_bounds_optimal`).
2. `§5.3` (line 672 and `\label{prin}`, line 742): inverting `(16)`
   $y = -(F'(x_0) / \|F(x_0)\|) x$ yields `adimUncoord` $x_n = -\|F(x_0)\| F'(x_0)^{-1} y_n$.
   Line 672 omits the minus sign ($\|F(x_0)\| F'(x_0)^{-1} y_n$), and line 742 additionally
   replaces $\|F(x_0)\|$ by its upper bound $\eta / B$ ($(\eta / B) F'(x_0)^{-1} y_n$); on
   $F(x) = x + 1$, $x_0 = 0$, $B = 1$, $\eta = 2$, $K_2 = 1/8$, both un-repaired formulas fail to
   produce a root of $F$ (`asis_primal_formula_counterexample`; repaired in `asis_convergence`).
-/

@[expose] public section

open Filter Set MeasureTheory
open scoped Topology BigOperators

namespace Papers.arxiv_2106_07603

private lemma clmInv_conj_equiv {E E' V V' : Type*}
    [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    [SeminormedAddCommGroup E'] [NormedSpace ℝ E']
    [SeminormedAddCommGroup V] [NormedSpace ℝ V]
    [SeminormedAddCommGroup V'] [NormedSpace ℝ V']
    (T_E : E ≃L[ℝ] E') (T_V : V ≃L[ℝ] V') (A : E →L[ℝ] V) :
    clmInv ((T_V : V →L[ℝ] V').comp (A.comp (T_E.symm : E' →L[ℝ] E))) =
      (T_E : E →L[ℝ] E').comp ((clmInv A).comp (T_V.symm : V' →L[ℝ] V)) := by
  by_cases hA : IsInvertibleCLM A
  · rw [clmInv_comp_of_isInvertibleCLM (isInvertibleCLM_coe_equiv T_V)
        (hA.comp (isInvertibleCLM_coe_equiv T_E.symm)),
      clmInv_comp_of_isInvertibleCLM hA (isInvertibleCLM_coe_equiv T_E.symm),
      clmInv_coe_equiv, clmInv_coe_equiv, ContinuousLinearEquiv.symm_symm,
      ContinuousLinearMap.comp_assoc]
  · have hn : ¬ IsInvertibleCLM ((T_V : V →L[ℝ] V').comp (A.comp (T_E.symm : E' →L[ℝ] E))) :=
      fun h ↦ hA <| by
        have h1 :=
          ((isInvertibleCLM_coe_equiv T_V.symm).comp h).comp (isInvertibleCLM_coe_equiv T_E)
        have heq : ((T_V.symm : V' →L[ℝ] V).comp
            ((T_V : V →L[ℝ] V').comp (A.comp (T_E.symm : E' →L[ℝ] E)))).comp
            (T_E : E →L[ℝ] E') = A := by ext z; simp
        rwa [heq] at h1
    rw [clmInv_of_not_isInvertibleCLM hn, clmInv_of_not_isInvertibleCLM hA]; ext v'; simp

/-! ### 1. Banach-Space Adimensional Form and Derivative Bounds -/

section AdimensionalFormBanach

variable {E V : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- Adimensional coordinate map `x ↦ -(‖F x₀‖⁻¹ • fderiv ℝ F x₀ x)` from `E` into `V`. -/
noncomputable def adimCoord (F : E → V) (x₀ x : E) : V := -(‖F x₀‖⁻¹ • fderiv ℝ F x₀ x)
theorem adimCoord_def (F : E → V) (x₀ x : E) :
    adimCoord F x₀ x = -(‖F x₀‖⁻¹ • fderiv ℝ F x₀ x) := rfl
@[grind =] theorem adimCoord_apply (F : E → V) (x₀ x : E) :
    adimCoord F x₀ x = -(‖F x₀‖⁻¹ • fderiv ℝ F x₀ x) := rfl

/-- Inverse adimensional coordinate map `y ↦ -(‖F x₀‖ • clmInv (fderiv ℝ F x₀) y)`. -/
noncomputable def adimUncoord (F : E → V) (x₀ : E) (y : V) : E :=
  -(‖F x₀‖ • clmInv (fderiv ℝ F x₀) y)
theorem adimUncoord_def (F : E → V) (x₀ : E) (y : V) :
    adimUncoord F x₀ y = -(‖F x₀‖ • clmInv (fderiv ℝ F x₀) y) := rfl
@[grind =] theorem adimUncoord_apply (F : E → V) (x₀ : E) (y : V) :
    adimUncoord F x₀ y = -(‖F x₀‖ • clmInv (fderiv ℝ F x₀) y) := rfl

/-- Adimensional initial point `y₀ = adimCoord F x₀ x₀` in `V`. -/
noncomputable def adimInit (F : E → V) (x₀ : E) : V := adimCoord F x₀ x₀
theorem adimInit_def (F : E → V) (x₀ : E) : adimInit F x₀ = adimCoord F x₀ x₀ := rfl
@[grind =] theorem adimInit_apply (F : E → V) (x₀ : E) :
    adimInit F x₀ = -(‖F x₀‖⁻¹ • fderiv ℝ F x₀ x₀) := rfl

/-- Banach-space adimensional form `G(y) = ‖F x₀‖⁻¹ • F (adimUncoord F x₀ y)` on `V → V`. -/
noncomputable def adimForm (F : E → V) (x₀ : E) (y : V) : V := ‖F x₀‖⁻¹ • F (adimUncoord F x₀ y)
theorem adimForm_def (F : E → V) (x₀ : E) (y : V) :
    adimForm F x₀ y = ‖F x₀‖⁻¹ • F (adimUncoord F x₀ y) := rfl
@[grind =] theorem adimForm_apply (F : E → V) (x₀ : E) (y : V) :
    adimForm F x₀ y = ‖F x₀‖⁻¹ • F (adimUncoord F x₀ y) := rfl

private noncomputable def adimCoordCLM (F : E → V) (x₀ : E) : E →L[ℝ] V :=
  -(‖F x₀‖⁻¹ • fderiv ℝ F x₀)
private noncomputable def adimUncoordCLM (F : E → V) (x₀ : E) : V →L[ℝ] E :=
  -(‖F x₀‖ • clmInv (fderiv ℝ F x₀))

private lemma norm_adimUncoordCLM_le {F : E → V} {x₀ : E} {B η : ℝ}
    (hB : 0 < B) (hF₀_le : ‖F x₀‖ ≤ η / B) (hB₀ : ‖clmInv (fderiv ℝ F x₀)‖ ≤ B) :
    ‖adimUncoordCLM F x₀‖ ≤ η := by
  have hη_nn : 0 ≤ η := by
    have h0 := (le_div_iff₀ hB).mp ((norm_nonneg (F x₀)).trans hF₀_le)
    linarith
  rw [adimUncoordCLM, norm_neg, norm_smul, Real.norm_of_nonneg (norm_nonneg _)]
  exact (mul_le_mul hF₀_le hB₀ (norm_nonneg _) (div_nonneg hη_nn hB.le)).trans_eq
    (div_mul_cancel₀ η hB.ne')

@[simp, grind =] theorem adimCoord_zero (F : E → V) (x₀ : E) : adimCoord F x₀ 0 = 0 := by
  simp [adimCoord_apply]
@[simp, grind =] theorem adimUncoord_zero (F : E → V) (x₀ : E) : adimUncoord F x₀ 0 = 0 := by
  simp [adimUncoord_apply]

theorem adimUncoord_add (F : E → V) (x₀ : E) (y₁ y₂ : V) :
    adimUncoord F x₀ (y₁ + y₂) = adimUncoord F x₀ y₁ + adimUncoord F x₀ y₂ :=
  (adimUncoordCLM F x₀).map_add y₁ y₂

theorem adimUncoord_sub (F : E → V) (x₀ : E) (y₁ y₂ : V) :
    adimUncoord F x₀ (y₁ - y₂) = adimUncoord F x₀ y₁ - adimUncoord F x₀ y₂ :=
  (adimUncoordCLM F x₀).map_sub y₁ y₂

theorem adimUncoord_smul (F : E → V) (x₀ : E) (c : ℝ) (y : V) :
    adimUncoord F x₀ (c • y) = c • adimUncoord F x₀ y :=
  (adimUncoordCLM F x₀).map_smul c y

/-- Continuity of the linear un-coordinate map `adimUncoord F x₀`. -/
theorem continuous_adimUncoord (F : E → V) (x₀ : E) : Continuous (adimUncoord F x₀) :=
  (adimUncoordCLM F x₀).continuous

/-- Lipschitz bound `‖adimUncoord F x₀ y₁ - adimUncoord F x₀ y₂‖ ≤ ‖y₁ - y₂‖ * η`. -/
theorem norm_adimUncoord_sub_le {F : E → V} {x₀ : E} {B η : ℝ}
    (hB : 0 < B) (hF₀_le : ‖F x₀‖ ≤ η / B) (hB₀ : ‖clmInv (fderiv ℝ F x₀)‖ ≤ B) (y₁ y₂ : V) :
    ‖adimUncoord F x₀ y₁ - adimUncoord F x₀ y₂‖ ≤ ‖y₁ - y₂‖ * η := by
  rw [← adimUncoord_sub]
  exact ((adimUncoordCLM F x₀).le_opNorm (y₁ - y₂)).trans
    ((mul_le_mul_of_nonneg_right (norm_adimUncoordCLM_le hB hF₀_le hB₀) (norm_nonneg _)).trans_eq
      (mul_comm _ _))

/-- Left-inverse identity `adimUncoord F x₀ (adimCoord F x₀ x) = x`. -/
theorem adimUncoord_adimCoord {F : E → V} {x₀ : E}
    (hF₀ : F x₀ ≠ 0) (hinv : IsInvertibleCLM (fderiv ℝ F x₀)) (x : E) :
    adimUncoord F x₀ (adimCoord F x₀ x) = x := by
  have hn : ‖F x₀‖ ≠ 0 := norm_ne_zero_iff.mpr hF₀
  rw [adimCoord_apply, adimUncoord_apply, map_neg, map_smul, clmInv_apply_apply hinv,
    smul_neg, neg_neg, smul_smul, mul_inv_cancel₀ hn, one_smul]

/-- Right-inverse identity `adimCoord F x₀ (adimUncoord F x₀ y) = y`. -/
theorem adimCoord_adimUncoord {F : E → V} {x₀ : E}
    (hF₀ : F x₀ ≠ 0) (hinv : IsInvertibleCLM (fderiv ℝ F x₀)) (y : V) :
    adimCoord F x₀ (adimUncoord F x₀ y) = y := by
  have hn : ‖F x₀‖ ≠ 0 := norm_ne_zero_iff.mpr hF₀
  rw [adimUncoord_apply, adimCoord_apply, map_neg, map_smul, apply_clmInv_apply hinv,
    smul_neg, neg_neg, smul_smul, inv_mul_cancel₀ hn, one_smul]

/-- Mapping `adimInit F x₀` back via `adimUncoord F x₀` recovers `x₀`. -/
theorem adimUncoord_adimInit {F : E → V} {x₀ : E}
    (hF₀ : F x₀ ≠ 0) (hinv : IsInvertibleCLM (fderiv ℝ F x₀)) :
    adimUncoord F x₀ (adimInit F x₀) = x₀ := by
  rw [adimInit_def, adimUncoord_adimCoord hF₀ hinv]

/-- Evaluating `adimForm F x₀` at `adimCoord F x₀ x` gives `‖F x₀‖⁻¹ • F x`. -/
theorem adimForm_adimCoord {F : E → V} {x₀ : E}
    (hF₀ : F x₀ ≠ 0) (hinv : IsInvertibleCLM (fderiv ℝ F x₀)) (x : E) :
    adimForm F x₀ (adimCoord F x₀ x) = ‖F x₀‖⁻¹ • F x := by
  rw [adimForm_apply, adimUncoord_adimCoord hF₀ hinv]

/-- Evaluating `adimForm F x₀` at `adimInit F x₀` gives the unit-norm vector `‖F x₀‖⁻¹ • F x₀`. -/
theorem adimForm_adimInit {F : E → V} {x₀ : E}
    (hF₀ : F x₀ ≠ 0) (hinv : IsInvertibleCLM (fderiv ℝ F x₀)) :
    adimForm F x₀ (adimInit F x₀) = ‖F x₀‖⁻¹ • F x₀ := by
  rw [adimInit_def, adimForm_adimCoord hF₀ hinv]

/-- Zero-locus correspondence `adimForm F x₀ y = 0 ↔ F (adimUncoord F x₀ y) = 0` when `F x₀ ≠ 0`. -/
theorem adimForm_eq_zero_iff {F : E → V} {x₀ : E} (hF₀ : F x₀ ≠ 0) {y : V} :
    adimForm F x₀ y = 0 ↔ F (adimUncoord F x₀ y) = 0 := by
  rw [adimForm_apply, smul_eq_zero_iff_right (inv_ne_zero (norm_ne_zero_iff.mpr hF₀))]

/-- Initial residual normalization `‖adimForm F x₀ (adimInit F x₀)‖ = 1`. -/
theorem norm_adimForm_adimInit {F : E → V} {x₀ : E}
    (hF₀ : F x₀ ≠ 0) (hinv : IsInvertibleCLM (fderiv ℝ F x₀)) :
    ‖adimForm F x₀ (adimInit F x₀)‖ = 1 := by
  rw [adimForm_adimInit hF₀ hinv, norm_smul, Real.norm_eq_abs, abs_inv, abs_norm,
    inv_mul_cancel₀ (norm_ne_zero_iff.mpr hF₀)]

/-- `HasFDerivAt` formula for `adimForm F x₀` at `y` when `F x₀ ≠ 0` and `F` is differentiable at
`adimUncoord F x₀ y`. -/
theorem hasFDerivAt_adimForm {F : E → V} {x₀ : E} {y : V}
    (hF₀ : F x₀ ≠ 0) (hd : DifferentiableAt ℝ F (adimUncoord F x₀ y)) :
    HasFDerivAt (adimForm F x₀)
      (-(fderiv ℝ F (adimUncoord F x₀ y)).comp (clmInv (fderiv ℝ F x₀))) y := by
  have hn : ‖F x₀‖ ≠ 0 := norm_ne_zero_iff.mpr hF₀
  have hcomp : HasFDerivAt (adimForm F x₀)
      (‖F x₀‖⁻¹ • ((fderiv ℝ F (adimUncoord F x₀ y)).comp (adimUncoordCLM F x₀))) y :=
    (hd.hasFDerivAt.comp y (adimUncoordCLM F x₀).hasFDerivAt).const_smul ‖F x₀‖⁻¹
  convert hcomp using 1
  ext v
  simp only [adimUncoordCLM, neg_apply, smul_apply, ContinuousLinearMap.comp_apply,
    map_neg, map_smul]
  rw [smul_neg, smul_smul, inv_mul_cancel₀ hn, one_smul]

/-- First Fréchet derivative formula
`fderiv ℝ (adimForm F x₀) y = -(fderiv ℝ F (adimUncoord F x₀ y)).comp (clmInv (fderiv ℝ F x₀))`
when `F x₀ ≠ 0` and `F` is differentiable at `adimUncoord F x₀ y`. -/
theorem fderiv_adimForm {F : E → V} {x₀ : E} {y : V}
    (hF₀ : F x₀ ≠ 0) (hd : DifferentiableAt ℝ F (adimUncoord F x₀ y)) :
    fderiv ℝ (adimForm F x₀) y =
      -(fderiv ℝ F (adimUncoord F x₀ y)).comp (clmInv (fderiv ℝ F x₀)) :=
  (hasFDerivAt_adimForm hF₀ hd).fderiv

/-- Unconditional Fréchet derivative formula for `adimForm F x₀` at every `y : V` when `F x₀ ≠ 0`
and `fderiv ℝ F x₀` is invertible. -/
theorem fderiv_adimForm_of_isInvertibleCLM {F : E → V} {x₀ : E}
    (hF₀ : F x₀ ≠ 0) (hinv : IsInvertibleCLM (fderiv ℝ F x₀)) (y : V) :
    fderiv ℝ (adimForm F x₀) y =
      -(fderiv ℝ F (adimUncoord F x₀ y)).comp (clmInv (fderiv ℝ F x₀)) := by
  by_cases hd : DifferentiableAt ℝ F (adimUncoord F x₀ y)
  · exact fderiv_adimForm hF₀ hd
  · have hndG : ¬ DifferentiableAt ℝ (adimForm F x₀) y := fun hdG ↦ hd <| by
      have hn : ‖F x₀‖ ≠ 0 := norm_ne_zero_iff.mpr hF₀
      have hFeq : F = fun x : E ↦ ‖F x₀‖ • adimForm F x₀ (adimCoordCLM F x₀ x) := by
        ext x
        change F x = ‖F x₀‖ • adimForm F x₀ (adimCoord F x₀ x)
        rw [adimForm_adimCoord hF₀ hinv, smul_smul, mul_inv_cancel₀ hn, one_smul]
      have hdG' : DifferentiableAt ℝ (adimForm F x₀) (adimCoordCLM F x₀ (adimUncoord F x₀ y)) := by
        rwa [show adimCoordCLM F x₀ (adimUncoord F x₀ y) = y from adimCoord_adimUncoord hF₀ hinv y]
      have hdf_comp : DifferentiableAt ℝ
          (fun x : E ↦ ‖F x₀‖ • adimForm F x₀ (adimCoordCLM F x₀ x)) (adimUncoord F x₀ y) :=
        (hdG'.comp _ (adimCoordCLM F x₀).differentiableAt).const_smul ‖F x₀‖
      rwa [← hFeq] at hdf_comp
    rw [fderiv_zero_of_not_differentiableAt hndG, fderiv_zero_of_not_differentiableAt hd]
    ext v; simp

/-- Initial derivative normalization `fderiv ℝ (adimForm F x₀) (adimInit F x₀) = -id`. -/
theorem fderiv_adimForm_adimInit {F : E → V} {x₀ : E}
    (hF₀ : F x₀ ≠ 0) (hinv : IsInvertibleCLM (fderiv ℝ F x₀)) :
    fderiv ℝ (adimForm F x₀) (adimInit F x₀) = -ContinuousLinearMap.id ℝ V := by
  rw [fderiv_adimForm_of_isInvertibleCLM hF₀ hinv, adimUncoord_adimInit hF₀ hinv, comp_clmInv hinv]

/-- Invertibility equivalence between `fderiv ℝ (adimForm F x₀) y` and
`fderiv ℝ F (adimUncoord F x₀ y)` when `F x₀ ≠ 0` and `fderiv ℝ F x₀` is invertible. -/
theorem isInvertibleCLM_fderiv_adimForm_iff {F : E → V} {x₀ : E}
    (hF₀ : F x₀ ≠ 0) (hinv : IsInvertibleCLM (fderiv ℝ F x₀)) (y : V) :
    IsInvertibleCLM (fderiv ℝ (adimForm F x₀) y) ↔
      IsInvertibleCLM (fderiv ℝ F (adimUncoord F x₀ y)) := by
  rw [fderiv_adimForm_of_isInvertibleCLM hF₀ hinv y, isInvertibleCLM_neg_iff]
  refine ⟨fun hc ↦ ?_, fun hFy ↦ hFy.comp hinv.clmInv⟩
  have h1 := hc.comp hinv
  rwa [ContinuousLinearMap.comp_assoc, clmInv_comp hinv, ContinuousLinearMap.comp_id] at h1

/-- Inverse derivative relation
`clmInv (fderiv ℝ F (adimUncoord F x₀ y)) = -(clmInv (fderiv ℝ F x₀)).comp (clmInv (G' y))`
for `G = adimForm F x₀` when `F x₀ ≠ 0` and `fderiv ℝ F x₀` is invertible. -/
theorem clmInv_fderiv_adimUncoord {F : E → V} {x₀ : E}
    (hF₀ : F x₀ ≠ 0) (hinv : IsInvertibleCLM (fderiv ℝ F x₀)) (y : V) :
    clmInv (fderiv ℝ F (adimUncoord F x₀ y)) =
      -(clmInv (fderiv ℝ F x₀)).comp (clmInv (fderiv ℝ (adimForm F x₀) y)) := by
  let A := fderiv ℝ F (adimUncoord F x₀ y)
  by_cases hA : IsInvertibleCLM A
  · rw [fderiv_adimForm_of_isInvertibleCLM hF₀ hinv y, clmInv_neg,
      clmInv_comp_of_isInvertibleCLM hA hinv.clmInv, clmInv_clmInv hinv]
    ext v; simp [A, clmInv_apply_apply hinv]
  · have hnG : ¬ IsInvertibleCLM (fderiv ℝ (adimForm F x₀) y) :=
      fun hG ↦ hA ((isInvertibleCLM_fderiv_adimForm_iff hF₀ hinv y).mp hG)
    rw [clmInv_of_not_isInvertibleCLM hA, clmInv_of_not_isInvertibleCLM hnG]; ext v; simp

private noncomputable def negCompRightCLM (B₀ : V →L[ℝ] E) : (E →L[ℝ] V) →L[ℝ] (V →L[ℝ] V) :=
  LinearMap.mkContinuous
    { toFun := fun T ↦ -(T.comp B₀)
      map_add' := fun T₁ T₂ ↦ by ext v; simp [add_comm]
      map_smul' := fun c T ↦ by ext v; simp }
    ‖B₀‖
    (fun T ↦ by
      change ‖-(T.comp B₀)‖ ≤ ‖B₀‖ * ‖T‖
      rw [norm_neg, mul_comm]; exact ContinuousLinearMap.opNorm_comp_le T B₀)

private lemma norm_negCompRightCLM_le (B₀ : V →L[ℝ] E) : ‖negCompRightCLM B₀‖ ≤ ‖B₀‖ :=
  LinearMap.mkContinuous_norm_le _ (norm_nonneg B₀) _

/-- Global differentiability of `adimForm F x₀` when `F` is differentiable. -/
theorem differentiable_adimForm {F : E → V} (hF : Differentiable ℝ F) (x₀ : E) :
    Differentiable ℝ (adimForm F x₀) :=
  (hF.comp (adimUncoordCLM F x₀).differentiable).const_smul ‖F x₀‖⁻¹

/-- Continuity of `fderiv ℝ (adimForm F x₀)` when `F` is differentiable with continuous derivative
and `F x₀ ≠ 0`. -/
theorem continuous_fderiv_adimForm {F : E → V} {x₀ : E}
    (hF : Differentiable ℝ F) (hF' : Continuous (fderiv ℝ F)) (hF₀ : F x₀ ≠ 0) :
    Continuous (fderiv ℝ (adimForm F x₀)) := by
  have heq : fderiv ℝ (adimForm F x₀) =
      fun y ↦ negCompRightCLM (clmInv (fderiv ℝ F x₀)) (fderiv ℝ F (adimUncoordCLM F x₀ y)) :=
    funext fun y ↦ fderiv_adimForm hF₀ (hF _)
  rw [heq]
  exact (negCompRightCLM _).continuous.comp (hF'.comp (adimUncoordCLM F x₀).continuous)

/-- Twice differentiability of `adimForm F x₀` when `F` and `fderiv ℝ F` are differentiable and
`F x₀ ≠ 0`. -/
theorem differentiable_fderiv_adimForm {F : E → V} {x₀ : E}
    (hF : Differentiable ℝ F) (hF' : Differentiable ℝ (fderiv ℝ F)) (hF₀ : F x₀ ≠ 0) :
    Differentiable ℝ (fderiv ℝ (adimForm F x₀)) := by
  have heq : fderiv ℝ (adimForm F x₀) =
      fun y ↦ negCompRightCLM (clmInv (fderiv ℝ F x₀)) (fderiv ℝ F (adimUncoordCLM F x₀ y)) :=
    funext fun y ↦ fderiv_adimForm hF₀ (hF _)
  rw [heq]
  exact (negCompRightCLM _).differentiable.comp (hF'.comp (adimUncoordCLM F x₀).differentiable)

/-- Second Fréchet derivative bound
`‖fderiv ℝ (fderiv ℝ (adimForm F x₀)) ξ‖ ≤ K₂ * B * η` for all `ξ : V`. -/
theorem norm_fderiv_fderiv_adimForm_le {F : E → V} {x₀ : E} {K₂ B η : ℝ}
    (hF : Differentiable ℝ F) (hF' : Differentiable ℝ (fderiv ℝ F))
    (hF₀ : F x₀ ≠ 0) (hB : 0 < B)
    (hF₀_le : ‖F x₀‖ ≤ η / B) (hB₀ : ‖clmInv (fderiv ℝ F x₀)‖ ≤ B)
    (hK₂_nn : 0 ≤ K₂) (hF'' : ∀ x : E, ‖fderiv ℝ (fderiv ℝ F) x‖ ≤ K₂) (ξ : V) :
    ‖fderiv ℝ (fderiv ℝ (adimForm F x₀)) ξ‖ ≤ K₂ * B * η := by
  let R := negCompRightCLM (clmInv (fderiv ℝ F x₀))
  let L := adimUncoordCLM F x₀
  have heq : fderiv ℝ (adimForm F x₀) = fun y ↦ R (fderiv ℝ F (L y)) :=
    funext fun y ↦ fderiv_adimForm hF₀ (hF _)
  have hderiv2 : HasFDerivAt (fderiv ℝ (adimForm F x₀))
      (R.comp ((fderiv ℝ (fderiv ℝ F) (L ξ)).comp L)) ξ := by
    rw [heq]
    exact R.hasFDerivAt.comp ξ ((hF' (L ξ)).hasFDerivAt.comp ξ L.hasFDerivAt)
  rw [hderiv2.fderiv]
  have hR_le : ‖R‖ ≤ B := (norm_negCompRightCLM_le _).trans hB₀
  have hL_le : ‖L‖ ≤ η := norm_adimUncoordCLM_le hB hF₀_le hB₀
  calc ‖R.comp ((fderiv ℝ (fderiv ℝ F) (L ξ)).comp L)‖
      ≤ ‖R‖ * ‖(fderiv ℝ (fderiv ℝ F) (L ξ)).comp L‖ := ContinuousLinearMap.opNorm_comp_le _ _
    _ ≤ ‖R‖ * (‖fderiv ℝ (fderiv ℝ F) (L ξ)‖ * ‖L‖) :=
        mul_le_mul_of_nonneg_left (ContinuousLinearMap.opNorm_comp_le _ _) (norm_nonneg _)
    _ ≤ B * (K₂ * η) :=
        mul_le_mul hR_le (mul_le_mul (hF'' (L ξ)) hL_le (norm_nonneg _) hK₂_nn)
          (mul_nonneg (norm_nonneg _) (norm_nonneg _)) hB.le
    _ = K₂ * B * η := by ring

/-- Complete package of adimensional regularity, initial normalization, and second-derivative bound
for `adimForm F x₀` under Kantorovich hypotheses on `F`. -/
theorem adimForm_properties {F : E → V} {x₀ : E} {K₂ B η : ℝ}
    (hF : Differentiable ℝ F) (hF' : Differentiable ℝ (fderiv ℝ F))
    (hF₀ : F x₀ ≠ 0) (hinv : IsInvertibleCLM (fderiv ℝ F x₀))
    (hB : 0 < B) (hF₀_le : ‖F x₀‖ ≤ η / B) (hB₀ : ‖clmInv (fderiv ℝ F x₀)‖ ≤ B)
    (hK₂_nn : 0 ≤ K₂) (hF'' : ∀ x : E, ‖fderiv ℝ (fderiv ℝ F) x‖ ≤ K₂) :
    Differentiable ℝ (adimForm F x₀) ∧
      Differentiable ℝ (fderiv ℝ (adimForm F x₀)) ∧
      ‖adimForm F x₀ (adimInit F x₀)‖ = 1 ∧
      fderiv ℝ (adimForm F x₀) (adimInit F x₀) = -ContinuousLinearMap.id ℝ V ∧
      (∀ ξ : V, ‖fderiv ℝ (fderiv ℝ (adimForm F x₀)) ξ‖ ≤ K₂ * B * η) :=
  ⟨differentiable_adimForm hF x₀, differentiable_fderiv_adimForm hF hF' hF₀,
    norm_adimForm_adimInit hF₀ hinv, fderiv_adimForm_adimInit hF₀ hinv,
    norm_fderiv_fderiv_adimForm_le hF hF' hF₀ hB hF₀_le hB₀ hK₂_nn hF''⟩

end AdimensionalFormBanach

/-! ### 2. Banach Steffensen Method and Optimal Adimensional Error Bounds -/

section BanachSteffensenBasic

variable {V V' : Type*}
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup V'] [NormedSpace ℝ V']

/-- Single Banach-space Steffensen step
`y - clmInv (integralDividedDiff G y (y + G y)) (G y)` on an endomorphism `G : V → V`. -/
noncomputable def banachSteffensenStep (G : V → V) (y : V) : V :=
  y - clmInv (integralDividedDiff G y (y + G y)) (G y)
theorem banachSteffensenStep_def (G : V → V) (y : V) :
    banachSteffensenStep G y = y - clmInv (integralDividedDiff G y (y + G y)) (G y) := rfl
@[simp, grind =] theorem banachSteffensenStep_apply (G : V → V) (y : V) :
    banachSteffensenStep G y = y - clmInv (integralDividedDiff G y (y + G y)) (G y) := rfl

/-- Sequence of Banach-space Steffensen iterates `(banachSteffensenStep G)^[n] y₀`. -/
noncomputable def banachSteffensenIter (G : V → V) (y₀ : V) : ℕ → V :=
  fun n ↦ (banachSteffensenStep G)^[n] y₀
theorem banachSteffensenIter_def (G : V → V) (y₀ : V) :
    banachSteffensenIter G y₀ = fun n ↦ (banachSteffensenStep G)^[n] y₀ := rfl
@[grind =] theorem banachSteffensenIter_apply (G : V → V) (y₀ : V) (n : ℕ) :
    banachSteffensenIter G y₀ n = (banachSteffensenStep G)^[n] y₀ := rfl
@[simp, grind =] theorem banachSteffensenIter_zero (G : V → V) (y₀ : V) :
    banachSteffensenIter G y₀ 0 = y₀ := rfl
@[simp, grind =] theorem banachSteffensenIter_succ (G : V → V) (y₀ : V) (n : ℕ) :
    banachSteffensenIter G y₀ (n + 1) =
      banachSteffensenStep G (banachSteffensenIter G y₀ n) :=
  Function.iterate_succ_apply' (banachSteffensenStep G) n y₀

/-- Equivariance of `banachSteffensenStep` under conjugation by any continuous linear equivalence
`M : V ≃L[ℝ] V'` between complete spaces when `fderiv ℝ G` is continuous. -/
theorem banachSteffensenStep_equiv [CompleteSpace V] [CompleteSpace V']
    (M : V ≃L[ℝ] V') {G : V → V} (hG' : Continuous (fderiv ℝ G)) (y : V) :
    banachSteffensenStep (fun y' ↦ M (G (M.symm y'))) (M y) =
      M (banachSteffensenStep G y) := by
  let GM : V' → V' := fun y' ↦ M (G (M.symm y'))
  have hfderiv : ∀ z' : V',
      fderiv ℝ GM z' =
        (M : V →L[ℝ] V').comp ((fderiv ℝ G (M.symm z')).comp (M.symm : V' →L[ℝ] V)) := fun z' ↦ by
    change fderiv ℝ (M ∘ (G ∘ M.symm)) z' = _
    rw [M.comp_fderiv, M.symm.comp_right_fderiv]
  have hGM' : Continuous (fderiv ℝ GM) := by
    rw [funext hfderiv]
    let Post : (V →L[ℝ] V) →L[ℝ] (V' →L[ℝ] V') :=
      LinearMap.mkContinuous
        { toFun := fun T ↦ (M : V →L[ℝ] V').comp (T.comp (M.symm : V' →L[ℝ] V))
          map_add' := fun T₁ T₂ ↦ by ext v'; simp
          map_smul' := fun c T ↦ by ext v'; simp }
        (‖(M : V →L[ℝ] V')‖ * ‖(M.symm : V' →L[ℝ] V)‖)
        (fun T ↦ by
          calc ‖(M : V →L[ℝ] V').comp (T.comp (M.symm : V' →L[ℝ] V))‖
              ≤ ‖(M : V →L[ℝ] V')‖ * ‖T.comp (M.symm : V' →L[ℝ] V)‖ :=
                ContinuousLinearMap.opNorm_comp_le _ _
            _ ≤ ‖(M : V →L[ℝ] V')‖ * (‖T‖ * ‖(M.symm : V' →L[ℝ] V)‖) :=
                mul_le_mul_of_nonneg_left (ContinuousLinearMap.opNorm_comp_le _ _) (norm_nonneg _)
            _ = ‖(M : V →L[ℝ] V')‖ * ‖(M.symm : V' →L[ℝ] V)‖ * ‖T‖ := by ring)
    exact Post.continuous.comp (hG'.comp M.symm.continuous)
  have hnode : M y + GM (M y) = M (y + G y) := by simp [GM, map_add]
  have hH : integralDividedDiff GM (M y) (M (y + G y)) =
      (M : V →L[ℝ] V').comp
        ((integralDividedDiff G y (y + G y)).comp (M.symm : V' →L[ℝ] V)) := by
    ext v'
    rw [integralDividedDiff_apply hGM' (M y) (M (y + G y)) v']
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe]
    rw [integralDividedDiff_apply hG' y (y + G y) (M.symm v')]
    change ∫ θ in (0 : ℝ)..1, (fderiv ℝ GM (M y + θ • (M (y + G y) - M y))) v' =
      (M : V →L[ℝ] V') (∫ θ in (0 : ℝ)..1, (fderiv ℝ G (y + θ • (y + G y - y))) (M.symm v'))
    rw [← (M : V →L[ℝ] V').intervalIntegral_comp_comm]
    · refine intervalIntegral.integral_congr fun θ _ ↦ ?_
      rw [show M y + θ • (M (y + G y) - M y) = M (y + θ • ((y + G y) - y)) by
        rw [← map_sub, ← map_smul, ← map_add], hfderiv]
      simp
    · exact (((ContinuousLinearMap.apply ℝ V (M.symm v')).continuous.comp hG').comp
        (continuous_const.add (continuous_id.smul continuous_const))).intervalIntegrable 0 1
  change M y - clmInv (integralDividedDiff GM (M y) (M y + GM (M y))) (GM (M y)) =
    M (y - clmInv (integralDividedDiff G y (y + G y)) (G y))
  rw [hnode, hH, clmInv_conj_equiv M M (integralDividedDiff G y (y + G y))]
  simp [GM, map_sub]

/-- Equivariance of all iterates `banachSteffensenIter` under conjugation by `M : V ≃L[ℝ] V'`. -/
theorem banachSteffensenIter_equiv [CompleteSpace V] [CompleteSpace V']
    (M : V ≃L[ℝ] V') {G : V → V} (hG' : Continuous (fderiv ℝ G)) (y₀ : V) (n : ℕ) :
    banachSteffensenIter (fun y' ↦ M (G (M.symm y'))) (M y₀) n =
      M (banachSteffensenIter G y₀ n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [banachSteffensenIter_succ, ih, banachSteffensenStep_equiv M hG',
      ← banachSteffensenIter_succ]

/-- Scalar bridge on `ℝ`: when `g : ℝ → ℝ` is differentiable with continuous derivative,
`banachSteffensenStep g y` coincides with `scalarSteffensenStep g y`. -/
theorem banachSteffensenStep_eq_scalarSteffensenStep {g : ℝ → ℝ}
    (hg : Differentiable ℝ g) (hg' : Continuous (deriv g)) (y : ℝ) :
    banachSteffensenStep g y = scalarSteffensenStep g y := by
  have hH : integralDividedDiff g y (y + g y) =
      scalarDividedDiff g y (y + g y) • ContinuousLinearMap.id ℝ ℝ := by
    ext; simp [integralDividedDiff_real_apply hg hg']
  rw [banachSteffensenStep_apply, scalarSteffensenStep_apply, hH, clmInv_smul_id_real,
    scalarDividedDiff_comm g (y + g y) y]
  simp

/-- Scalar bridge for iterates on `ℝ`:
`banachSteffensenIter g y₀ n = scalarSteffensenIter g y₀ n`. -/
theorem banachSteffensenIter_eq_scalarSteffensenIter {g : ℝ → ℝ}
    (hg : Differentiable ℝ g) (hg' : Continuous (deriv g)) (y₀ : ℝ) (n : ℕ) :
    banachSteffensenIter g y₀ n = scalarSteffensenIter g y₀ n := by
  rw [banachSteffensenIter_apply, scalarSteffensenIter_apply,
    funext (banachSteffensenStep_eq_scalarSteffensenStep hg hg')]

private lemma integralDividedDiff_adimQuad_eq_smul_id (a s : ℝ) :
    integralDividedDiff (adimQuad a) s (s + adimQuad a s) =
      quadSteffDivDiff a s • ContinuousLinearMap.id ℝ ℝ := by
  have hcont : Continuous (deriv (adimQuad a)) := by
    rw [funext (deriv_adimQuad a)]; exact (continuous_id.const_mul a).sub continuous_const
  ext
  rw [integralDividedDiff_real_apply (differentiable_adimQuad a) hcont]
  simp only [smul_apply, ContinuousLinearMap.id_apply, smul_eq_mul, mul_one]
  by_cases hq : adimQuad a s = 0
  · rw [hq, add_zero, scalarDividedDiff_self, quadSteffDivDiff_def, hq, mul_zero, add_zero]
  · have hne : s ≠ s + adimQuad a s := fun h ↦ hq (by linarith)
    rw [scalarDividedDiff_of_ne _ hne, show s + adimQuad a s - s = adimQuad a s by ring,
      quadSteffDivDiff_eq_div hq]

/-- Scalar bridge on `adimQuad a`: `banachSteffensenStep (adimQuad a) s = quadSteffStep a s`. -/
theorem banachSteffensenStep_adimQuad (a s : ℝ) :
    banachSteffensenStep (adimQuad a) s = quadSteffStep a s := by
  rw [banachSteffensenStep_apply, quadSteffStep_def, integralDividedDiff_adimQuad_eq_smul_id,
    clmInv_smul_id_real]; simp

/-- Scalar bridge on `adimQuad a` from `0`:
`banachSteffensenIter (adimQuad a) 0 n = quadSteffIter a n`. -/
theorem banachSteffensenIter_adimQuad_zero (a : ℝ) (n : ℕ) :
    banachSteffensenIter (adimQuad a) 0 n = quadSteffIter a n := by
  rw [banachSteffensenIter_apply, quadSteffIter_def, funext (banachSteffensenStep_adimQuad a)]

end BanachSteffensenBasic

section SteffensenAdimBounds

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]

private lemma steffensen_adim_step_bd {G : V → V} {y₀ : V} {a : ℝ}
    (hG' : Differentiable ℝ (fderiv ℝ G)) (ha₀ : 0 ≤ a) (ha₁ : a ≤ 1 / 2)
    (hG'' : ∀ ξ : V, ‖fderiv ℝ (fderiv ℝ G) ξ‖ ≤ a) {n : ℕ}
    (hinvA : IsInvertibleCLM (fderiv ℝ G (banachSteffensenIter G y₀ n)))
    (hA : ‖clmInv (fderiv ℝ G (banachSteffensenIter G y₀ n))‖ ≤ steffSeqA a n)
    (hC : ‖G (banachSteffensenIter G y₀ n)‖ ≤ steffSeqC a n) :
    let yn := banachSteffensenIter G y₀ n
    IsInvertibleCLM (integralDividedDiff G yn (yn + G yn)) ∧
      ‖clmInv (integralDividedDiff G yn (yn + G yn))‖ ≤ steffSeqB a n ∧
      ‖banachSteffensenIter G y₀ (n + 1) - yn‖ ≤ steffSeqD a n := by
  let yn := banachSteffensenIter G y₀ n
  let H := integralDividedDiff G yn (yn + G yn)
  have hH_sub : ‖H - fderiv ℝ G yn‖ ≤ (a / 2) * ‖G yn‖ := by
    have h1 := norm_integralDividedDiff_sub_fderiv_le hG' ha₀ hG'' yn (yn + G yn)
    rwa [show yn - (yn + G yn) = -G yn by abel, norm_neg] at h1
  have hprod_B :
      ‖clmInv (fderiv ℝ G yn)‖ * ‖H - fderiv ℝ G yn‖ ≤
        (a / 2) * steffSeqA a n * steffSeqC a n := by
    calc ‖clmInv (fderiv ℝ G yn)‖ * ‖H - fderiv ℝ G yn‖
        ≤ steffSeqA a n * ((a / 2) * steffSeqC a n) :=
          mul_le_mul hA (hH_sub.trans (mul_le_mul_of_nonneg_left hC (by positivity)))
            (norm_nonneg _) (steffSeqA_pos ha₀ ha₁ n).le
      _ = (a / 2) * steffSeqA a n * steffSeqC a n := by ring
  have hlt_B : (a / 2) * steffSeqA a n * steffSeqC a n < 1 :=
    half_mul_steffSeqA_mul_steffSeqC_lt_one ha₀ ha₁ n
  obtain ⟨hinvH, hB_raw⟩ :=
    isInvertibleCLM_and_norm_clmInv_le_of_norm_sub_lt hinvA (hprod_B.trans_lt hlt_B)
  have hB : ‖clmInv H‖ ≤ steffSeqB a n := by
    calc ‖clmInv H‖
        ≤ ‖clmInv (fderiv ℝ G yn)‖ / (1 - ‖clmInv (fderiv ℝ G yn)‖ * ‖H - fderiv ℝ G yn‖) :=
          hB_raw
      _ ≤ steffSeqA a n / (1 - (a / 2) * steffSeqA a n * steffSeqC a n) :=
          div_le_div₀ (steffSeqA_pos ha₀ ha₁ n).le hA (sub_pos.mpr hlt_B) (by linarith)
      _ = steffSeqB a n := (steffSeqB_def a n).symm
  have hD : ‖banachSteffensenIter G y₀ (n + 1) - yn‖ ≤ steffSeqD a n := by
    have hΔ_eq : banachSteffensenIter G y₀ (n + 1) - yn = -clmInv H (G yn) := by
      rw [banachSteffensenIter_succ, banachSteffensenStep_apply]; abel
    rw [hΔ_eq, norm_neg, steffSeqD_def]
    exact (ContinuousLinearMap.le_opNorm _ _).trans
      (mul_le_mul hB hC (norm_nonneg _) (steffSeqB_pos ha₀ ha₁ n).le)
  exact ⟨hinvH, hB, hD⟩

private lemma steffensen_adim_core {G : V → V} {y₀ : V} {a : ℝ}
    (hG : Differentiable ℝ G) (hG' : Differentiable ℝ (fderiv ℝ G))
    (ha₀ : 0 ≤ a) (ha₁ : a ≤ 1 / 2)
    (hG'' : ∀ ξ : V, ‖fderiv ℝ (fderiv ℝ G) ξ‖ ≤ a)
    (hGy₀ : ‖G y₀‖ ≤ 1)
    (hfderiv₀ : fderiv ℝ G y₀ = -ContinuousLinearMap.id ℝ V) (n : ℕ) :
    let y := banachSteffensenIter G y₀
    IsInvertibleCLM (fderiv ℝ G (y n)) ∧
      ‖clmInv (fderiv ℝ G (y n))‖ ≤ steffSeqA a n ∧
      ‖G (y n)‖ ≤ steffSeqC a n ∧
      ‖y n - y₀‖ ≤ steffSeqR a n := by
  induction n with
  | zero =>
    have hinv0 : IsInvertibleCLM (fderiv ℝ G y₀) := by
      rw [hfderiv₀]; exact isInvertibleCLM_neg isInvertibleCLM_id
    have hnorm0 : ‖clmInv (fderiv ℝ G y₀)‖ ≤ steffSeqA a 0 := by
      rw [hfderiv₀, clmInv_neg, clmInv_id, norm_neg, steffSeqA_zero]
      exact ContinuousLinearMap.norm_id_le
    exact ⟨by simpa using hinv0, by simpa using hnorm0, by simpa using hGy₀, by simp⟩
  | succ n ih =>
    rcases ih with ⟨hinvA, hA, hC, hR⟩
    obtain ⟨hinvH, _, hD⟩ := steffensen_adim_step_bd hG' ha₀ ha₁ hG'' hinvA hA hC
    let yn := banachSteffensenIter G y₀ n
    let yn1 := banachSteffensenIter G y₀ (n + 1)
    let H := integralDividedDiff G yn (yn + G yn)
    let Δ := yn1 - yn
    have hΔ_eq : Δ = -clmInv H (G yn) := by
      change banachSteffensenIter G y₀ (n + 1) - yn = -clmInv H (G yn)
      rw [banachSteffensenIter_succ, banachSteffensenStep_apply]; abel
    have hR1 : ‖yn1 - y₀‖ ≤ steffSeqR a (n + 1) := by
      have htri : ‖yn1 - y₀‖ ≤ ‖Δ‖ + ‖yn - y₀‖ := by
        simpa [Δ, sub_add_sub_cancel] using norm_add_le (yn1 - yn) (yn - y₀)
      rw [steffSeqR_succ]; linarith
    have hlipA : ‖fderiv ℝ G yn1 - fderiv ℝ G yn‖ ≤ a * ‖Δ‖ :=
      norm_fderiv_sub_le_of_norm_fderiv_le hG' hG'' yn yn1
    have hprod_A :
        ‖clmInv (fderiv ℝ G yn)‖ * ‖fderiv ℝ G yn1 - fderiv ℝ G yn‖ ≤
          a * steffSeqA a n * steffSeqD a n := by
      calc ‖clmInv (fderiv ℝ G yn)‖ * ‖fderiv ℝ G yn1 - fderiv ℝ G yn‖
          ≤ steffSeqA a n * (a * steffSeqD a n) :=
            mul_le_mul hA (hlipA.trans (mul_le_mul_of_nonneg_left hD ha₀))
              (norm_nonneg _) (steffSeqA_pos ha₀ ha₁ n).le
        _ = a * steffSeqA a n * steffSeqD a n := by ring
    have hlt_A : a * steffSeqA a n * steffSeqD a n < 1 :=
      mul_steffSeqA_mul_steffSeqD_lt_one ha₀ ha₁ n
    obtain ⟨hinvA1, hA1_raw⟩ :=
      isInvertibleCLM_and_norm_clmInv_le_of_norm_sub_lt hinvA (hprod_A.trans_lt hlt_A)
    have hA1 : ‖clmInv (fderiv ℝ G yn1)‖ ≤ steffSeqA a (n + 1) := by
      calc ‖clmInv (fderiv ℝ G yn1)‖
          ≤ ‖clmInv (fderiv ℝ G yn)‖ /
              (1 - ‖clmInv (fderiv ℝ G yn)‖ * ‖fderiv ℝ G yn1 - fderiv ℝ G yn‖) := hA1_raw
        _ ≤ steffSeqA a n / (1 - a * steffSeqA a n * steffSeqD a n) :=
            div_le_div₀ (steffSeqA_pos ha₀ ha₁ n).le hA (sub_pos.mpr hlt_A) (by linarith)
        _ = steffSeqA a (n + 1) := (steffSeqA_succ a n).symm
    let H₁ := integralDividedDiff G yn yn1
    have hHΔ : H Δ = -G yn := by rw [hΔ_eq, map_neg, apply_clmInv_apply hinvH]
    have hH₁Δ : H₁ Δ = G yn1 - G yn := by
      have hdiv := isDividedDiff_iff.mp
        (isDividedDiff_integralDividedDiff hG hG'.continuous yn1 yn)
      rwa [integralDividedDiff_symm G yn1 yn] at hdiv
    have hGyn1_eq : G yn1 = (H₁ - H) Δ := by rw [sub_apply, hH₁Δ, hHΔ]; abel
    have hH₁_sub_H : ‖H₁ - H‖ ≤ (a / 2) * ‖Δ - G yn‖ := by
      have h1 := norm_integralDividedDiff_sub_le hG' ha₀ hG'' yn yn1 yn (yn + G yn)
      rwa [sub_self, norm_zero, zero_add,
        show yn1 - (yn + G yn) = Δ - G yn by dsimp [Δ]; abel] at h1
    have hΔ_sub_G : Δ - G yn = (H - integralDividedDiff G y₀ y₀) Δ := by
      rw [sub_apply, hHΔ, integralDividedDiff_self, hfderiv₀, neg_apply,
        ContinuousLinearMap.id_apply]
      abel
    have hH_sub_0 :
        ‖H - integralDividedDiff G y₀ y₀‖ ≤ a * (steffSeqR a n + steffSeqC a n / 2) := by
      have h1 := norm_integralDividedDiff_sub_le hG' ha₀ hG'' yn (yn + G yn) y₀ y₀
      have htri : ‖yn + G yn - y₀‖ ≤ ‖yn - y₀‖ + ‖G yn‖ := by
        simpa [add_sub_right_comm] using norm_add_le (yn - y₀) (G yn)
      calc ‖H - integralDividedDiff G y₀ y₀‖
          ≤ (a / 2) * (‖yn - y₀‖ + ‖yn + G yn - y₀‖) := h1
        _ ≤ (a / 2) * (steffSeqR a n + (steffSeqR a n + steffSeqC a n)) :=
            mul_le_mul_of_nonneg_left (by linarith) (by positivity)
        _ = a * (steffSeqR a n + steffSeqC a n / 2) := by ring
    have hΔG_norm : ‖Δ - G yn‖ ≤ a * (steffSeqR a n + steffSeqC a n / 2) * ‖Δ‖ := by
      rw [hΔ_sub_G]
      exact (ContinuousLinearMap.le_opNorm _ _).trans
        (mul_le_mul_of_nonneg_right hH_sub_0 (norm_nonneg _))
    have hC1 : ‖G yn1‖ ≤ steffSeqC a (n + 1) := by
      have hRC_nn : 0 ≤ steffSeqR a n + steffSeqC a n / 2 := by
        linarith [steffSeqR_nonneg ha₀ ha₁ n, steffSeqC_nonneg ha₀ ha₁ n]
      calc ‖G yn1‖
          = ‖(H₁ - H) Δ‖ := congrArg norm hGyn1_eq
        _ ≤ ‖H₁ - H‖ * ‖Δ‖ := ContinuousLinearMap.le_opNorm _ _
        _ ≤ ((a / 2) * ‖Δ - G yn‖) * ‖Δ‖ :=
            mul_le_mul_of_nonneg_right hH₁_sub_H (norm_nonneg _)
        _ ≤ ((a / 2) * (a * (steffSeqR a n + steffSeqC a n / 2) * ‖Δ‖)) * ‖Δ‖ :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hΔG_norm (by positivity)) (norm_nonneg _)
        _ = (a ^ 2 / 2) * ‖Δ‖ ^ 2 * (steffSeqR a n + steffSeqC a n / 2) := by ring
        _ ≤ (a ^ 2 / 2) * steffSeqD a n ^ 2 * (steffSeqR a n + steffSeqC a n / 2) :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hD 2) (by positivity))
              hRC_nn
        _ = steffSeqC a (n + 1) := (steffSeqC_succ a n).symm
    exact ⟨hinvA1, hA1, hC1, hR1⟩

/-- **Optimal five-sequence error bounds for Steffensen's method on an adimensional Banach
operator**: if `G : V → V` is twice Fréchet differentiable with `‖fderiv ℝ (fderiv ℝ G) ξ‖ ≤ a`
(`0 ≤ a ≤ 1 / 2`), `‖G y₀‖ ≤ 1`, and `fderiv ℝ G y₀ = -id`, then all iterates
`y := banachSteffensenIter G y₀` have invertible derivatives and integral divided differences and
satisfy the scalar majorant bounds `steffSeqA`--`steffSeqR`. -/
theorem steffensen_adim_bounds {G : V → V} {y₀ : V} {a : ℝ}
    (hG : Differentiable ℝ G) (hG' : Differentiable ℝ (fderiv ℝ G))
    (ha₀ : 0 ≤ a) (ha₁ : a ≤ 1 / 2)
    (hG'' : ∀ ξ : V, ‖fderiv ℝ (fderiv ℝ G) ξ‖ ≤ a)
    (hGy₀ : ‖G y₀‖ ≤ 1)
    (hfderiv₀ : fderiv ℝ G y₀ = -ContinuousLinearMap.id ℝ V) (n : ℕ) :
    let y := banachSteffensenIter G y₀
    IsInvertibleCLM (fderiv ℝ G (y n)) ∧
      ‖clmInv (fderiv ℝ G (y n))‖ ≤ steffSeqA a n ∧
      IsInvertibleCLM (integralDividedDiff G (y n) (y n + G (y n))) ∧
      ‖clmInv (integralDividedDiff G (y n) (y n + G (y n)))‖ ≤ steffSeqB a n ∧
      ‖G (y n)‖ ≤ steffSeqC a n ∧
      ‖y (n + 1) - y n‖ ≤ steffSeqD a n ∧
      ‖y n - y₀‖ ≤ steffSeqR a n ∧
      ‖y (n + 1) - y₀‖ ≤ steffSeqR a (n + 1) := by
  rcases steffensen_adim_core hG hG' ha₀ ha₁ hG'' hGy₀ hfderiv₀ n with ⟨hinvA, hA, hC, hR⟩
  rcases steffensen_adim_core hG hG' ha₀ ha₁ hG'' hGy₀ hfderiv₀ (n + 1) with ⟨_, _, _, hR1⟩
  obtain ⟨hinvH, hB, hD⟩ := steffensen_adim_step_bd hG' ha₀ ha₁ hG'' hinvA hA hC
  exact ⟨hinvA, hA, hinvH, hB, hC, hD, hR, hR1⟩

/-- **Semilocal convergence of Steffensen's method on an adimensional Banach operator**:
under `0 ≤ a ≤ 1 / 2`, `banachSteffensenIter G y₀` converges to a root `yStar` of `G` with the
optimal a priori error bound `‖yStar - y n‖ ≤ sStar a - quadSteffIter a n`. -/
theorem steffensen_adim_convergence {G : V → V} {y₀ : V} {a : ℝ}
    (hG : Differentiable ℝ G) (hG' : Differentiable ℝ (fderiv ℝ G))
    (ha₀ : 0 ≤ a) (ha₁ : a ≤ 1 / 2)
    (hG'' : ∀ ξ : V, ‖fderiv ℝ (fderiv ℝ G) ξ‖ ≤ a)
    (hGy₀ : ‖G y₀‖ ≤ 1)
    (hfderiv₀ : fderiv ℝ G y₀ = -ContinuousLinearMap.id ℝ V) :
    ∃ yStar : V,
      Tendsto (banachSteffensenIter G y₀) atTop (𝓝 yStar) ∧
      G yStar = 0 ∧
      (∀ n : ℕ, ‖yStar - banachSteffensenIter G y₀ n‖ ≤ sStar a - quadSteffIter a n) := by
  have hb := steffensen_adim_bounds hG hG' ha₀ ha₁ hG'' hGy₀ hfderiv₀
  have hmaj : IsMajorizingSeq (banachSteffensenIter G y₀) (quadSteffIter a) := fun n ↦
    (hb n).2.2.2.2.2.1.trans_eq (quadSteffIter_succ_sub ha₀ ha₁ n).symm
  obtain ⟨yStar, hyStar, herr⟩ := hmaj.tendsto_of_tendsto (tendsto_quadSteffIter ha₀ ha₁)
  have hGy_tend1 : Tendsto (fun n ↦ G (banachSteffensenIter G y₀ n)) atTop (𝓝 (G yStar)) :=
    (hG.continuous.tendsto yStar).comp hyStar
  have hGy_tend0 : Tendsto (fun n ↦ G (banachSteffensenIter G y₀ n)) atTop (𝓝 0) :=
    tendsto_zero_iff_norm_tendsto_zero.mpr <|
      squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ (hb n).2.2.2.2.1) (tendsto_steffSeqC ha₀ ha₁)
  refine ⟨yStar, hyStar, tendsto_nhds_unique hGy_tend1 hGy_tend0, fun n ↦ ?_⟩
  rw [norm_sub_rev]; exact herr n

end SteffensenAdimBounds

section SteffensenOptimalityAndOrders

/-- Q-order at least `2` for `steffSeqD a` when `0 < a < 1 / 2`. -/
theorem hasQOrderAtLeast_steffSeqD_two {a : ℝ} (ha₀ : 0 < a) (ha₁ : a < 1 / 2) :
    HasQOrderAtLeast (steffSeqD a) 0 2 := by
  obtain ⟨K, hK_pos, hK_bound⟩ := exists_pos_steffSeqD_succ_le_sq ha₀ ha₁
  rw [hasQOrderAtLeast_iff]
  refine ⟨by norm_num, (hasSum_steffSeqD ha₀.le ha₁.le).summable.tendsto_atTop_zero,
    K, hK_pos, by norm_num, Eventually.of_forall fun n ↦ ?_⟩
  rw [sub_zero, sub_zero, Real.norm_of_nonneg (steffSeqD_nonneg ha₀.le ha₁.le (n + 1)),
    Real.norm_of_nonneg (steffSeqD_nonneg ha₀.le ha₁.le n), Real.rpow_two]
  exact hK_bound n

/-- Q-order at least `1` (with Q-factor `1 / 2 < 1`) for `steffSeqD (1 / 2)` at `a = 1 / 2`. -/
theorem hasQOrderAtLeast_steffSeqD_half_one :
    HasQOrderAtLeast (steffSeqD (1 / 2)) 0 1 := by
  rw [hasQOrderAtLeast_iff]
  refine ⟨le_rfl, (hasSum_steffSeqD (by norm_num) le_rfl).summable.tendsto_atTop_zero,
    1 / 2, by norm_num, fun _ ↦ by norm_num, Eventually.of_forall fun n ↦ ?_⟩
  rw [sub_zero, sub_zero, Real.norm_of_nonneg (steffSeqD_half_pos (n + 1)).le,
    Real.norm_of_nonneg (steffSeqD_half_pos n).le, Real.rpow_one]
  exact steffSeqD_half_succ_le n

private lemma adimQuad_fderiv_properties (a : ℝ) :
    (∀ x : ℝ, fderiv ℝ (adimQuad a) x = deriv (adimQuad a) x • ContinuousLinearMap.id ℝ ℝ) ∧
      Differentiable ℝ (fderiv ℝ (adimQuad a)) ∧
      fderiv ℝ (adimQuad a) 0 = -ContinuousLinearMap.id ℝ ℝ ∧
      (∀ ξ : ℝ, ‖fderiv ℝ (fderiv ℝ (adimQuad a)) ξ‖ = |a|) := by
  have hf' : ∀ x : ℝ,
      fderiv ℝ (adimQuad a) x = deriv (adimQuad a) x • ContinuousLinearMap.id ℝ ℝ := fun x ↦ by
    ext; simp
  have hf'_eq : fderiv ℝ (adimQuad a) = fun x : ℝ ↦ (a * x - 1) • ContinuousLinearMap.id ℝ ℝ := by
    ext x : 1; rw [hf', deriv_adimQuad]
  have hdiff' : Differentiable ℝ (fderiv ℝ (adimQuad a)) := by
    rw [hf'_eq]
    exact (((differentiable_id.const_mul a).sub_const 1).smul_const (ContinuousLinearMap.id ℝ ℝ))
  refine ⟨hf', hdiff', by rw [hf', deriv_adimQuad_zero, neg_one_smul], fun ξ ↦ ?_⟩
  have hd1 : HasDerivAt (fun x : ℝ ↦ a * x - 1) a ξ := by
    simpa using ((hasDerivAt_id ξ).const_mul a).sub_const 1
  rw [hf'_eq, ← toSpanSingleton_deriv, (hd1.smul_const (ContinuousLinearMap.id ℝ ℝ)).deriv,
    ContinuousLinearMap.norm_toSpanSingleton, norm_smul, ContinuousLinearMap.norm_id, mul_one,
    Real.norm_eq_abs]

/-- **Exact optimality of all five adimensional Steffensen bounds on `adimQuad a`**:
for every `0 ≤ a ≤ 1 / 2` and `n : ℕ`, `G = adimQuad a` initialized at `y₀ = 0` on `V = ℝ`
satisfies all hypotheses of `steffensen_adim_bounds` and attains **exact equality** in all five
bounds `(a)`--`(e)`. -/
theorem steffensen_adim_bounds_optimal {a : ℝ} (ha₀ : 0 ≤ a) (ha₁ : a ≤ 1 / 2) :
    Differentiable ℝ (adimQuad a) ∧
      Differentiable ℝ (fderiv ℝ (adimQuad a)) ∧
      (∀ ξ : ℝ, ‖fderiv ℝ (fderiv ℝ (adimQuad a)) ξ‖ ≤ a) ∧
      ‖adimQuad a 0‖ = 1 ∧
      fderiv ℝ (adimQuad a) 0 = -ContinuousLinearMap.id ℝ ℝ ∧
      (∀ n : ℕ,
        let y := banachSteffensenIter (adimQuad a) 0
        y n = quadSteffIter a n ∧
          ‖clmInv (fderiv ℝ (adimQuad a) (y n))‖ = steffSeqA a n ∧
          ‖clmInv (integralDividedDiff (adimQuad a) (y n) (y n + adimQuad a (y n)))‖ =
            steffSeqB a n ∧
          ‖adimQuad a (y n)‖ = steffSeqC a n ∧
          ‖y (n + 1) - y n‖ = steffSeqD a n ∧
          ‖y n - 0‖ = steffSeqR a n ∧
          ‖y (n + 1) - 0‖ = steffSeqR a (n + 1)) := by
  rcases adimQuad_fderiv_properties a with ⟨hf', hdiff', hf'0, hnorm2⟩
  refine ⟨differentiable_adimQuad a, hdiff', fun ξ ↦ by rw [hnorm2, abs_of_nonneg ha₀],
    by rw [adimQuad_zero, norm_one], hf'0, fun n ↦ ?_⟩
  have hy := banachSteffensenIter_adimQuad_zero a
  refine ⟨hy n, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hy n, hf', clmInv_smul_id_real, norm_smul, ContinuousLinearMap.norm_id, mul_one,
      Real.norm_eq_abs, abs_inv_deriv_adimQuad_quadSteffIter ha₀ ha₁ n]
  · rw [hy n, integralDividedDiff_adimQuad_eq_smul_id, clmInv_smul_id_real, norm_smul,
      ContinuousLinearMap.norm_id, mul_one, Real.norm_eq_abs,
      abs_inv_quadSteffDivDiff_quadSteffIter ha₀ ha₁ n]
  · rw [hy n, Real.norm_eq_abs, abs_adimQuad_quadSteffIter ha₀ ha₁ n]
  · rw [hy (n + 1), hy n, Real.norm_eq_abs, abs_quadSteffIter_succ_sub ha₀ ha₁ n]
  · rw [hy n, sub_zero, Real.norm_of_nonneg (quadSteffIter_nonneg ha₀ ha₁ n),
      quadSteffIter_eq_steffSeqR ha₀ ha₁ n]
  · rw [hy (n + 1), sub_zero, Real.norm_of_nonneg (quadSteffIter_nonneg ha₀ ha₁ (n + 1)),
      quadSteffIter_eq_steffSeqR ha₀ ha₁ (n + 1)]

/-- **Counterexample to the un-shifted index `‖y_{n+1} - y₀‖ ≤ r_n` at `n = 0`**:
for every `0 ≤ a ≤ 1 / 2`, `G = adimQuad a` and `y₀ = 0` satisfy every hypothesis of the
adimensional Steffensen bound theorem, yet `steffSeqR a 0 = 0 < (1 - a / 2)⁻¹ = ‖y₁ - y₀‖`. -/
theorem steffensen_adim_literal_e_counterexample {a : ℝ} (ha₀ : 0 ≤ a) (ha₁ : a ≤ 1 / 2) :
    Differentiable ℝ (adimQuad a) ∧
      Differentiable ℝ (fderiv ℝ (adimQuad a)) ∧
      (∀ ξ : ℝ, ‖fderiv ℝ (fderiv ℝ (adimQuad a)) ξ‖ ≤ a) ∧
      ‖adimQuad a 0‖ ≤ 1 ∧
      fderiv ℝ (adimQuad a) 0 = -ContinuousLinearMap.id ℝ ℝ ∧
      ‖banachSteffensenIter (adimQuad a) 0 1 - 0‖ = (1 - a / 2)⁻¹ ∧
      steffSeqR a 0 < ‖banachSteffensenIter (adimQuad a) 0 1 - 0‖ := by
  rcases steffensen_adim_bounds_optimal ha₀ ha₁ with ⟨hG, hG', hG'', hG0, hf'0, hopt⟩
  have h1 : ‖banachSteffensenIter (adimQuad a) 0 1 - 0‖ = (1 - a / 2)⁻¹ := by
    have hd0 := (hopt 0).2.2.2.2.1
    rwa [banachSteffensenIter_zero, steffSeqD_zero] at hd0
  refine ⟨hG, hG', hG'', hG0.le, hf'0, h1, ?_⟩
  rw [steffSeqR_zero, h1]
  exact inv_pos.mpr (by linarith)

end SteffensenOptimalityAndOrders

/-! ### 3. Banach ASIS Method, Scale/Isomorphism Equivariance, Scalar Bridge, and Primal Step -/

section BanachASISMethod

variable {E E' V V' : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup E'] [NormedSpace ℝ E']
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup V'] [NormedSpace ℝ V']

/-- Dual adimensional iterate sequence `y_n` of the Banach ASIS method. -/
noncomputable def asisDualIter (F : E → V) (x₀ : E) : ℕ → V :=
  banachSteffensenIter (adimForm F x₀) (adimInit F x₀)
theorem asisDualIter_def (F : E → V) (x₀ : E) :
    asisDualIter F x₀ = banachSteffensenIter (adimForm F x₀) (adimInit F x₀) := rfl
@[grind =] theorem asisDualIter_apply (F : E → V) (x₀ : E) (n : ℕ) :
    asisDualIter F x₀ n = banachSteffensenIter (adimForm F x₀) (adimInit F x₀) n := rfl
@[simp, grind =] theorem asisDualIter_zero (F : E → V) (x₀ : E) :
    asisDualIter F x₀ 0 = adimInit F x₀ := rfl
@[simp, grind =] theorem asisDualIter_succ (F : E → V) (x₀ : E) (n : ℕ) :
    asisDualIter F x₀ (n + 1) = banachSteffensenStep (adimForm F x₀) (asisDualIter F x₀ n) :=
  banachSteffensenIter_succ (adimForm F x₀) (adimInit F x₀) n

/-- Primal iterate sequence `x_n = adimUncoord F x₀ (asisDualIter F x₀ n)` of Banach ASIS in `E`. -/
noncomputable def asisIter (F : E → V) (x₀ : E) : ℕ → E :=
  fun n ↦ adimUncoord F x₀ (asisDualIter F x₀ n)
theorem asisIter_def (F : E → V) (x₀ : E) :
    asisIter F x₀ = fun n ↦ adimUncoord F x₀ (asisDualIter F x₀ n) := rfl
@[grind =] theorem asisIter_apply (F : E → V) (x₀ : E) (n : ℕ) :
    asisIter F x₀ n = adimUncoord F x₀ (asisDualIter F x₀ n) := rfl
theorem asisIter_zero (F : E → V) (x₀ : E) :
    asisIter F x₀ 0 = adimUncoord F x₀ (adimInit F x₀) := rfl

/-- When `F x₀ ≠ 0` and `fderiv ℝ F x₀` is invertible, the initial primal ASIS iterate is `x₀`. -/
@[simp]
theorem asisIter_zero_of_invertible {F : E → V} {x₀ : E}
    (hF₀ : F x₀ ≠ 0) (hinv : IsInvertibleCLM (fderiv ℝ F x₀)) :
    asisIter F x₀ 0 = x₀ := by
  rw [asisIter_zero, adimUncoord_adimInit hF₀ hinv]

/-- Residual identity `adimForm F x₀ (asisDualIter F x₀ n) = ‖F x₀‖⁻¹ • F (asisIter F x₀ n)`. -/
theorem adimForm_asisDualIter (F : E → V) (x₀ : E) (n : ℕ) :
    adimForm F x₀ (asisDualIter F x₀ n) = ‖F x₀‖⁻¹ • F (asisIter F x₀ n) := rfl

private lemma fderiv_rescaled_banach (T_E : E ≃L[ℝ] E') (U_V : V ≃ₗᵢ[ℝ] V') {k : ℝ} (hk : k ≠ 0)
    (F : E → V) (x₀ : E) :
    fderiv ℝ (fun x' ↦ k • U_V (F (T_E.symm x'))) (T_E x₀) =
      k • ((U_V.toContinuousLinearEquiv : V →L[ℝ] V').comp
        ((fderiv ℝ F x₀).comp (T_E.symm : E' →L[ℝ] E))) := by
  let M_V : V ≃L[ℝ] V' := (Units.mk0 k hk) • U_V.toContinuousLinearEquiv
  have hfun : (fun x' ↦ k • U_V (F (T_E.symm x'))) = M_V ∘ (F ∘ T_E.symm) := by
    ext x'; simp [M_V]
  rw [hfun, M_V.comp_fderiv, T_E.symm.comp_right_fderiv, T_E.symm_apply_apply]
  ext x'; simp [M_V]

/-- Equivariance of `adimCoord` under arbitrary domain continuous linear equivalence
`T_E : E ≃L[ℝ] E'`, codomain linear isometry `U_V : V ≃ₗᵢ[ℝ] V'`, and positive scale `0 < k`. -/
theorem adimCoord_equiv (T_E : E ≃L[ℝ] E') (U_V : V ≃ₗᵢ[ℝ] V') {k : ℝ} (hk : 0 < k)
    (F : E → V) (x₀ x : E) :
    adimCoord (fun x' ↦ k • U_V (F (T_E.symm x'))) (T_E x₀) (T_E x) =
      U_V (adimCoord F x₀ x) := by
  have hsc : (k * ‖F x₀‖)⁻¹ * k = ‖F x₀‖⁻¹ := by field_simp [hk.ne']
  rw [adimCoord_apply, adimCoord_apply, fderiv_rescaled_banach T_E U_V hk.ne']
  simp only [T_E.symm_apply_apply, norm_smul, Real.norm_of_nonneg hk.le, U_V.norm_map,
    smul_apply, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
    LinearIsometryEquiv.coe_toContinuousLinearEquiv]
  rw [smul_smul, hsc, ← map_smul, ← map_neg]

/-- Equivariance of `adimInit` under `T_E : E ≃L[ℝ] E'`, `U_V : V ≃ₗᵢ[ℝ] V'`, and `0 < k`. -/
theorem adimInit_equiv (T_E : E ≃L[ℝ] E') (U_V : V ≃ₗᵢ[ℝ] V') {k : ℝ} (hk : 0 < k)
    (F : E → V) (x₀ : E) :
    adimInit (fun x' ↦ k • U_V (F (T_E.symm x'))) (T_E x₀) = U_V (adimInit F x₀) :=
  adimCoord_equiv T_E U_V hk F x₀ x₀

/-- Equivariance of `adimUncoord` under `T_E : E ≃L[ℝ] E'`, `U_V : V ≃ₗᵢ[ℝ] V'`, and `0 < k`. -/
theorem adimUncoord_equiv (T_E : E ≃L[ℝ] E') (U_V : V ≃ₗᵢ[ℝ] V') {k : ℝ} (hk : 0 < k)
    (F : E → V) (x₀ : E) (y' : V') :
    adimUncoord (fun x' ↦ k • U_V (F (T_E.symm x'))) (T_E x₀) y' =
      T_E (adimUncoord F x₀ (U_V.symm y')) := by
  let M : V ≃L[ℝ] V' := U_V.toContinuousLinearEquiv
  have hMsym : (M.symm : V' →L[ℝ] V) y' = U_V.symm y' := rfl
  have hsc : (k * ‖F x₀‖) * k⁻¹ = ‖F x₀‖ := by field_simp [hk.ne']
  rw [adimUncoord_apply, adimUncoord_apply, fderiv_rescaled_banach T_E U_V hk.ne', clmInv_smul,
    clmInv_conj_equiv T_E M (fderiv ℝ F x₀)]
  simp only [T_E.symm_apply_apply, norm_smul, Real.norm_of_nonneg hk.le, U_V.norm_map,
    smul_apply, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe, hMsym]
  rw [smul_smul, hsc, ← map_smul, ← map_neg]

/-- Conjugation equivariance of `adimForm` under `T_E : E ≃L[ℝ] E'`, `U_V : V ≃ₗᵢ[ℝ] V'`, and
`0 < k`. -/
theorem adimForm_equiv (T_E : E ≃L[ℝ] E') (U_V : V ≃ₗᵢ[ℝ] V') {k : ℝ} (hk : 0 < k)
    (F : E → V) (x₀ : E) (y' : V') :
    adimForm (fun x' ↦ k • U_V (F (T_E.symm x'))) (T_E x₀) y' =
      U_V (adimForm F x₀ (U_V.symm y')) := by
  have hsc : (k * ‖F x₀‖)⁻¹ * k = ‖F x₀‖⁻¹ := by field_simp [hk.ne']
  rw [adimForm_apply, adimForm_apply, adimUncoord_equiv T_E U_V hk]
  simp only [T_E.symm_apply_apply, norm_smul, Real.norm_of_nonneg hk.le, U_V.norm_map]
  rw [smul_smul, hsc, ← map_smul]

/-- **Banach scale and domain-isomorphism equivariance of dual ASIS iterates**:
for any `T_E : E ≃L[ℝ] E'`, `U_V : V ≃ₗᵢ[ℝ] V'`, and `0 < k`,
`asisDualIter (fun x' ↦ k • U_V (F (T_E.symm x'))) (T_E x₀) n = U_V (asisDualIter F x₀ n)`. -/
theorem asisDualIter_equiv [CompleteSpace V] [CompleteSpace V']
    (T_E : E ≃L[ℝ] E') (U_V : V ≃ₗᵢ[ℝ] V') {k : ℝ} (hk : 0 < k)
    {F : E → V} {x₀ : E} (hF : Differentiable ℝ F) (hF' : Continuous (fderiv ℝ F))
    (hF₀ : F x₀ ≠ 0) (n : ℕ) :
    asisDualIter (fun x' ↦ k • U_V (F (T_E.symm x'))) (T_E x₀) n =
      U_V (asisDualIter F x₀ n) := by
  let M : V ≃L[ℝ] V' := U_V.toContinuousLinearEquiv
  rw [asisDualIter_apply, asisDualIter_apply,
    show adimForm (fun x' ↦ k • U_V (F (T_E.symm x'))) (T_E x₀) =
      fun y' ↦ M (adimForm F x₀ (M.symm y')) from funext (adimForm_equiv T_E U_V hk F x₀),
    show adimInit (fun x' ↦ k • U_V (F (T_E.symm x'))) (T_E x₀) = M (adimInit F x₀) from
      adimInit_equiv T_E U_V hk F x₀,
    banachSteffensenIter_equiv M (continuous_fderiv_adimForm hF hF' hF₀)]
  rfl

/-- **Banach scale and domain-isomorphism equivariance of primal ASIS iterates**:
for any `T_E : E ≃L[ℝ] E'`, `U_V : V ≃ₗᵢ[ℝ] V'`, and `0 < k`,
`asisIter (fun x' ↦ k • U_V (F (T_E.symm x'))) (T_E x₀) n = T_E (asisIter F x₀ n)`. -/
theorem asisIter_equiv [CompleteSpace V] [CompleteSpace V']
    (T_E : E ≃L[ℝ] E') (U_V : V ≃ₗᵢ[ℝ] V') {k : ℝ} (hk : 0 < k)
    {F : E → V} {x₀ : E} (hF : Differentiable ℝ F) (hF' : Continuous (fderiv ℝ F))
    (hF₀ : F x₀ ≠ 0) (n : ℕ) :
    asisIter (fun x' ↦ k • U_V (F (T_E.symm x'))) (T_E x₀) n =
      T_E (asisIter F x₀ n) := by
  rw [asisIter_apply, asisIter_apply, asisDualIter_equiv T_E U_V hk hF hF' hF₀ n,
    adimUncoord_equiv T_E U_V hk, LinearIsometryEquiv.symm_apply_apply]

end BanachASISMethod

section ScalarBridgeAndPrimalForm

private lemma scalarSteffensenStep_affine_sign {G g : ℝ → ℝ} {y₀ σ : ℝ}
    (hσ : σ ≠ 0) (hG : ∀ u : ℝ, G (y₀ + σ * u) = σ * g u) (s : ℝ) :
    scalarSteffensenStep G (y₀ + σ * s) = y₀ + σ * scalarSteffensenStep g s := by
  rw [scalarSteffensenStep_apply, scalarSteffensenStep_apply, hG s]
  by_cases hgs : g s = 0
  · simp [hgs]
  · have hne_s : s + g s ≠ s := fun h ↦ hgs (by linarith)
    have hnode : y₀ + σ * s + σ * g s = y₀ + σ * (s + g s) := by ring
    have hne_y : y₀ + σ * (s + g s) ≠ y₀ + σ * s := fun h ↦
      hne_s (mul_left_cancel₀ hσ (by linarith))
    rw [hnode, scalarDividedDiff_of_ne G hne_y, scalarDividedDiff_of_ne g hne_s,
      hG s, hG (s + g s),
      show σ * g s - σ * g (s + g s) = σ * (g s - g (s + g s)) by ring,
      show y₀ + σ * s - (y₀ + σ * (s + g s)) = σ * (s - (s + g s)) by ring,
      mul_div_mul_left _ _ hσ]
    ring

/-- Scalar dual bridge on `ℝ`: for differentiable `f : ℝ → ℝ` with continuous derivative,
`f x₀ ≠ 0`, and `deriv f x₀ ≠ 0`,
`asisDualIter f x₀ n = adimInit f x₀ + (f x₀ / |f x₀|) * scalarAsisDualIter f x₀ n`. -/
theorem asisDualIter_real_eq {f : ℝ → ℝ} {x₀ : ℝ}
    (hf : Differentiable ℝ f) (hf' : Continuous (deriv f))
    (hf₀ : f x₀ ≠ 0) (hdf₀ : deriv f x₀ ≠ 0) (n : ℕ) :
    asisDualIter f x₀ n = adimInit f x₀ + (f x₀ / |f x₀|) * scalarAsisDualIter f x₀ n := by
  let σ := f x₀ / |f x₀|
  have habs_ne : |f x₀| ≠ 0 := abs_ne_zero.mpr hf₀
  have hσ_ne : σ ≠ 0 := div_ne_zero hf₀ habs_ne
  have hσ_mul : σ * |f x₀| = f x₀ := div_mul_cancel₀ (f x₀) habs_ne
  have hinv₀ : IsInvertibleCLM (fderiv ℝ f x₀) := isInvertibleCLM_fderiv_real hdf₀
  have huncoord : ∀ u : ℝ,
      adimUncoord f x₀ (adimInit f x₀ + σ * u) = x₀ - (f x₀ / deriv f x₀) * u := fun u ↦ by
    rw [adimUncoord_add, adimUncoord_adimInit hf₀ hinv₀, adimUncoord_apply,
      clmInv_fderiv_real_apply, Real.norm_eq_abs, smul_eq_mul]
    calc x₀ + -(|f x₀| * (σ * u / deriv f x₀))
        = x₀ - ((σ * |f x₀|) / deriv f x₀) * u := by ring
      _ = x₀ - (f x₀ / deriv f x₀) * u := by rw [hσ_mul]
  have hG_rel : ∀ u : ℝ,
      adimForm f x₀ (adimInit f x₀ + σ * u) = σ * scalarAdimForm f x₀ u := fun u ↦ by
    rw [adimForm_apply, huncoord u, scalarAdimForm_apply, Real.norm_eq_abs, smul_eq_mul]
    dsimp [σ]
    field_simp [habs_ne, hf₀]
  have hG_diff : Differentiable ℝ (adimForm f x₀) := differentiable_adimForm hf x₀
  have c_uncoord : ∀ z : ℝ, adimUncoord f x₀ z = (-(|f x₀| / deriv f x₀)) * z := fun z ↦ by
    rw [adimUncoord_apply, clmInv_fderiv_real_apply, Real.norm_eq_abs, smul_eq_mul]
    ring
  have hG'_eq : deriv (adimForm f x₀) =
      fun y : ℝ ↦ |f x₀|⁻¹ *
        (deriv f ((-(|f x₀| / deriv f x₀)) * y) * (-(|f x₀| / deriv f x₀))) := by
    ext y
    have hinner : HasDerivAt (fun z : ℝ ↦ (-(|f x₀| / deriv f x₀)) * z)
        (-(|f x₀| / deriv f x₀)) y := by
      simpa using (hasDerivAt_id y).const_mul (-(|f x₀| / deriv f x₀))
    have hGeval : adimForm f x₀ = fun z : ℝ ↦ |f x₀|⁻¹ * f ((-(|f x₀| / deriv f x₀)) * z) := by
      ext z; rw [adimForm_apply, c_uncoord, Real.norm_eq_abs, smul_eq_mul]
    rw [hGeval]
    exact (((hf _).hasDerivAt.comp y hinner).const_mul |f x₀|⁻¹).deriv
  have hG'_cont : Continuous (deriv (adimForm f x₀)) := by
    rw [hG'_eq]
    exact continuous_const.mul
      ((hf'.comp (continuous_const.mul continuous_id)).mul continuous_const)
  induction n with
  | zero => simp
  | succ n ih =>
    rw [asisDualIter_succ, ih, banachSteffensenStep_eq_scalarSteffensenStep hG_diff hG'_cont,
      scalarSteffensenStep_affine_sign hσ_ne hG_rel, ← scalarAsisDualIter_succ]

/-- **Exact scalar bridge between Banach ASIS and scalar ASIS**:
on `E = V = ℝ`, for differentiable `f : ℝ → ℝ` with continuous derivative, `f x₀ ≠ 0`, and
`deriv f x₀ ≠ 0`, `asisIter f x₀ n = scalarAsisIter f x₀ n` for every `n : ℕ`. -/
theorem asisIter_eq_scalarAsisIter {f : ℝ → ℝ} {x₀ : ℝ}
    (hf : Differentiable ℝ f) (hf' : Continuous (deriv f))
    (hf₀ : f x₀ ≠ 0) (hdf₀ : deriv f x₀ ≠ 0) (n : ℕ) :
    asisIter f x₀ n = scalarAsisIter f x₀ n := by
  have habs_ne : |f x₀| ≠ 0 := abs_ne_zero.mpr hf₀
  have hinv₀ : IsInvertibleCLM (fderiv ℝ f x₀) := isInvertibleCLM_fderiv_real hdf₀
  rw [asisIter_apply, asisDualIter_real_eq hf hf' hf₀ hdf₀ n, adimUncoord_add,
    adimUncoord_adimInit hf₀ hinv₀, adimUncoord_apply, clmInv_fderiv_real_apply,
    Real.norm_eq_abs, smul_eq_mul, scalarAsisIter_apply]
  field_simp [habs_ne, hdf₀]; ring

section PrimalCharacterization

variable {E V : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- Integral divided difference of `adimForm F x₀` expressed via the primal integral divided
difference of `F` along `adimUncoord F x₀`. -/
theorem integralDividedDiff_adimForm {F : E → V} {x₀ : E}
    (hF : Differentiable ℝ F) (hF' : Continuous (fderiv ℝ F)) (hF₀ : F x₀ ≠ 0) (u v : V) :
    integralDividedDiff (adimForm F x₀) u v =
      -(integralDividedDiff F (adimUncoord F x₀ u) (adimUncoord F x₀ v)).comp
        (clmInv (fderiv ℝ F x₀)) := by
  ext w
  rw [integralDividedDiff_apply (continuous_fderiv_adimForm hF hF' hF₀) u v w]
  simp only [neg_apply, ContinuousLinearMap.comp_apply]
  rw [integralDividedDiff_apply hF' (adimUncoord F x₀ u) (adimUncoord F x₀ v)
      (clmInv (fderiv ℝ F x₀) w), ← intervalIntegral.integral_neg]
  refine intervalIntegral.integral_congr fun θ _ ↦ ?_
  rw [fderiv_adimForm hF₀ (hF _), adimUncoord_add, adimUncoord_smul, adimUncoord_sub]
  simp

/-- **Primal frozen-Jacobian Steffensen characterization of Banach ASIS**:
when `F` is differentiable with continuous derivative, `F x₀ ≠ 0`, and `fderiv ℝ F x₀` is
invertible, each primal ASIS step takes the dimensionally consistent form
`x_{n+1} = x_n - clmInv (integralDividedDiff F x_n (x_n - clmInv (fderiv ℝ F x₀) (F x_n))) (F x_n)`
directly in `E`. -/
theorem asisIter_succ_eq_primal_step {F : E → V} {x₀ : E}
    (hF : Differentiable ℝ F) (hF' : Continuous (fderiv ℝ F))
    (hF₀ : F x₀ ≠ 0) (hinv₀ : IsInvertibleCLM (fderiv ℝ F x₀)) (n : ℕ) :
    let xn := asisIter F x₀ n
    let zn := xn - clmInv (fderiv ℝ F x₀) (F xn)
    asisIter F x₀ (n + 1) = xn - clmInv (integralDividedDiff F xn zn) (F xn) := by
  intro xn zn
  have hn : ‖F x₀‖ ≠ 0 := norm_ne_zero_iff.mpr hF₀
  let yn := asisDualIter F x₀ n
  have hnode : adimUncoord F x₀ (yn + adimForm F x₀ yn) = zn := by
    rw [adimUncoord_add]
    change xn + adimUncoord F x₀ (‖F x₀‖⁻¹ • F xn) = zn
    rw [adimUncoord_smul, adimUncoord_apply, smul_neg, smul_smul, inv_mul_cancel₀ hn, one_smul]
    dsimp [zn]; abel
  let HF := integralDividedDiff F xn zn
  have hHG : integralDividedDiff (adimForm F x₀) yn (yn + adimForm F x₀ yn) =
      -(HF.comp (clmInv (fderiv ℝ F x₀))) := by
    rw [integralDividedDiff_adimForm hF hF' hF₀, hnode]; rfl
  have hclm : clmInv (-(HF.comp (clmInv (fderiv ℝ F x₀)))) =
      -((fderiv ℝ F x₀).comp (clmInv HF)) := by
    rw [clmInv_neg]
    congr 1
    by_cases hHF : IsInvertibleCLM HF
    · rw [clmInv_comp_of_isInvertibleCLM hHF hinv₀.clmInv, clmInv_clmInv hinv₀]
    · have hncomp : ¬ IsInvertibleCLM (HF.comp (clmInv (fderiv ℝ F x₀))) := fun hc ↦ hHF <| by
        have h1 := hc.comp hinv₀
        rwa [ContinuousLinearMap.comp_assoc, clmInv_comp hinv₀,
          ContinuousLinearMap.comp_id] at h1
      rw [clmInv_of_not_isInvertibleCLM hncomp, clmInv_of_not_isInvertibleCLM hHF]
      ext w; simp
  rw [asisIter_apply, asisDualIter_succ, banachSteffensenStep_apply, hHG, hclm,
    adimForm_asisDualIter, adimUncoord_sub]
  change xn - adimUncoord F x₀ ((-((fderiv ℝ F x₀).comp (clmInv HF))) (‖F x₀‖⁻¹ • F xn)) =
    xn - clmInv HF (F xn)
  rw [adimUncoord_apply]
  simp [clmInv_apply_apply hinv₀, smul_smul, mul_inv_cancel₀ hn]

/-- **One-step exact convergence of Banach ASIS on invertible affine operators**:
for any invertible `A : E →L[ℝ] V`, `b : V`, and `x₀ : E` with `A x₀ + b ≠ 0` (in a complete
codomain `V`), `asisIter (fun x ↦ A x + b) x₀ n = -clmInv A b` for every `n ≥ 1`. -/
theorem asisIter_affine_eq_root [CompleteSpace V] {A : E →L[ℝ] V} (b : V) {x₀ : E}
    (hA : IsInvertibleCLM A) (hF₀ : A x₀ + b ≠ 0) :
    let F : E → V := fun x ↦ A x + b
    F (-clmInv A b) = 0 ∧
      asisDualIter F x₀ 1 = adimInit F x₀ + adimForm F x₀ (adimInit F x₀) ∧
      (∀ n : ℕ, 1 ≤ n → asisIter F x₀ n = -clmInv A b) := by
  intro F
  have hFx₀ : F x₀ ≠ 0 := hF₀
  have hfderiv : ∀ x : E, fderiv ℝ F x = A := fun x ↦
    ((A.hasFDerivAt (x := x)).add_const b).fderiv
  have hF_diff : Differentiable ℝ F := A.differentiable.add_const b
  have hF'_cont : Continuous (fderiv ℝ F) := by rw [funext hfderiv]; exact continuous_const
  have hinv₀ : IsInvertibleCLM (fderiv ℝ F x₀) := by rw [hfderiv]; exact hA
  have hroot : F (-clmInv A b) = 0 := by
    change A (-clmInv A b) + b = 0
    rw [map_neg, apply_clmInv_apply hA, neg_add_cancel]
  have hHF : ∀ u v : E, integralDividedDiff F u v = A := fun u v ↦ by
    simp [integralDividedDiff_def, hfderiv, intervalIntegral.integral_const]
  have hG_fderiv : ∀ y : V, fderiv ℝ (adimForm F x₀) y = -ContinuousLinearMap.id ℝ V := fun y ↦ by
    rw [fderiv_adimForm hFx₀ (hF_diff _), hfderiv, hfderiv, comp_clmInv hA]
  have hHG : ∀ u v : V,
      integralDividedDiff (adimForm F x₀) u v = -ContinuousLinearMap.id ℝ V := fun u v ↦ by
    simp [integralDividedDiff_def, hG_fderiv, intervalIntegral.integral_const]
  have hdual1 : asisDualIter F x₀ 1 = adimInit F x₀ + adimForm F x₀ (adimInit F x₀) := by
    rw [asisDualIter_succ, asisDualIter_zero, banachSteffensenStep_apply, hHG,
      clmInv_neg, clmInv_id]
    simp [sub_neg_eq_add]
  have hstep_primal : ∀ n : ℕ, asisIter F x₀ (n + 1) = -clmInv A b := fun n ↦ by
    have hs := asisIter_succ_eq_primal_step hF_diff hF'_cont hFx₀ hinv₀ n
    dsimp only at hs
    rw [hs, hHF]
    change asisIter F x₀ n - clmInv A (A (asisIter F x₀ n) + b) = -clmInv A b
    rw [map_add, clmInv_apply_apply hA]; abel
  refine ⟨hroot, hdual1, fun n hn ↦ ?_⟩
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
  rw [Nat.add_comm 1 k]; exact hstep_primal k

end PrimalCharacterization

end ScalarBridgeAndPrimalForm

/-! ### 4. Semilocal Convergence, Root Uniqueness, Adimensional Orders, and Primal Counterexample -/

section ASISMainConvergence

variable {E V : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]

/-- Step-by-step dual and primal majorant bounds for the Banach ASIS method under Kantorovich
hypotheses `K₂ * B * η ≤ 1 / 2`, including invertibility of the adimensional divided differences
`integralDividedDiff (adimForm F x₀) (y n) (y n + adimForm F x₀ (y n))`. -/
theorem asis_bounds {F : E → V} {x₀ : E} {K₂ B η : ℝ}
    (hF : Differentiable ℝ F) (hF' : Differentiable ℝ (fderiv ℝ F))
    (hF₀ : F x₀ ≠ 0) (hinv₀ : IsInvertibleCLM (fderiv ℝ F x₀))
    (hK₂ : 0 < K₂) (hB : 0 < B) (hη : 0 < η)
    (hF₀_le : ‖F x₀‖ ≤ η / B) (hB₀ : ‖clmInv (fderiv ℝ F x₀)‖ ≤ B)
    (hF'' : ∀ x : E, ‖fderiv ℝ (fderiv ℝ F) x‖ ≤ K₂)
    (ha₁ : K₂ * B * η ≤ 1 / 2) (n : ℕ) :
    let a := K₂ * B * η
    let y := asisDualIter F x₀
    let x := asisIter F x₀
    IsInvertibleCLM (integralDividedDiff (adimForm F x₀) (y n) (y n + adimForm F x₀ (y n))) ∧
      ‖clmInv (integralDividedDiff (adimForm F x₀) (y n) (y n + adimForm F x₀ (y n)))‖ ≤
        steffSeqB a n ∧
      IsInvertibleCLM (fderiv ℝ F (x n)) ∧
      ‖clmInv (fderiv ℝ F (x n))‖ ≤ steffSeqA a n * B ∧
      ‖F (x n)‖ ≤ steffSeqC a n * (η / B) ∧
      ‖x (n + 1) - x n‖ ≤ steffSeqD a n * η ∧
      ‖x n - x₀‖ ≤ steffSeqR a n * η := by
  let a := K₂ * B * η
  have ha₀ : 0 < a := mul_pos (mul_pos hK₂ hB) hη
  rcases adimForm_properties hF hF' hF₀ hinv₀ hB hF₀_le hB₀ hK₂.le hF'' with
    ⟨hG, hG', hGy₀, hfderiv₀, hG''⟩
  rcases steffensen_adim_bounds hG hG' ha₀.le ha₁ hG'' hGy₀.le hfderiv₀ n with
    ⟨hinvG, hAG, hinvHG, hBG, hCG, hDG, hRG, _⟩
  let yn := asisDualIter F x₀ n
  let xn := asisIter F x₀ n
  have hinvF : IsInvertibleCLM (fderiv ℝ F xn) :=
    (isInvertibleCLM_fderiv_adimForm_iff hF₀ hinv₀ yn).mp hinvG
  have hAF : ‖clmInv (fderiv ℝ F xn)‖ ≤ steffSeqA a n * B := by
    change ‖clmInv (fderiv ℝ F (adimUncoord F x₀ yn))‖ ≤ steffSeqA a n * B
    rw [clmInv_fderiv_adimUncoord hF₀ hinv₀ yn, norm_neg]
    exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
      ((mul_le_mul hB₀ hAG (norm_nonneg _) hB.le).trans_eq (mul_comm _ _))
  have hCF : ‖F xn‖ ≤ steffSeqC a n * (η / B) := by
    have hn : ‖F x₀‖ ≠ 0 := norm_ne_zero_iff.mpr hF₀
    have hFeq : F xn = ‖F x₀‖ • adimForm F x₀ yn := by
      rw [adimForm_asisDualIter, smul_smul, mul_inv_cancel₀ hn, one_smul]
    rw [hFeq, norm_smul, Real.norm_of_nonneg (norm_nonneg _), mul_comm (steffSeqC a n)]
    exact mul_le_mul hF₀_le hCG (norm_nonneg _) (div_pos hη hB).le
  have hDF : ‖asisIter F x₀ (n + 1) - xn‖ ≤ steffSeqD a n * η :=
    (norm_adimUncoord_sub_le hB hF₀_le hB₀ _ _).trans
      (mul_le_mul_of_nonneg_right hDG hη.le)
  have hRF : ‖xn - x₀‖ ≤ steffSeqR a n * η := by
    have hx0 : adimUncoord F x₀ yn - x₀ = adimUncoord F x₀ yn - adimUncoord F x₀ (adimInit F x₀) :=
      congrArg (adimUncoord F x₀ yn - ·) (adimUncoord_adimInit hF₀ hinv₀).symm
    change ‖adimUncoord F x₀ yn - x₀‖ ≤ steffSeqR a n * η
    rw [hx0]
    exact (norm_adimUncoord_sub_le hB hF₀_le hB₀ _ _).trans
      (mul_le_mul_of_nonneg_right hRG hη.le)
  exact ⟨hinvHG, hBG, hinvF, hAF, hCF, hDF, hRF⟩

/-- **Semilocal convergence of the ASIS method in Banach spaces**:
let `F : E → V` be twice Fréchet differentiable with `F x₀ ≠ 0`, `fderiv ℝ F x₀` invertible,
`0 < K₂`, `0 < B`, `0 < η`, `‖F x₀‖ ≤ η / B`, `‖clmInv (fderiv ℝ F x₀)‖ ≤ B`,
`∀ x, ‖fderiv ℝ (fderiv ℝ F) x‖ ≤ K₂`, and `K₂ * B * η ≤ 1 / 2`. Then the dual ASIS iterates
converge to a root `yStar` of `adimForm F x₀`, the primal iterates `asisIter F x₀` converge to the
root `xStar = adimUncoord F x₀ yStar` of `F`, and the sharp step, error, and inverse-derivative
bounds hold for every `n : ℕ`. -/
theorem asis_convergence {F : E → V} {x₀ : E} {K₂ B η : ℝ}
    (hF : Differentiable ℝ F) (hF' : Differentiable ℝ (fderiv ℝ F))
    (hF₀ : F x₀ ≠ 0) (hinv₀ : IsInvertibleCLM (fderiv ℝ F x₀))
    (hK₂ : 0 < K₂) (hB : 0 < B) (hη : 0 < η)
    (hF₀_le : ‖F x₀‖ ≤ η / B) (hB₀ : ‖clmInv (fderiv ℝ F x₀)‖ ≤ B)
    (hF'' : ∀ x : E, ‖fderiv ℝ (fderiv ℝ F) x‖ ≤ K₂)
    (ha₁ : K₂ * B * η ≤ 1 / 2) :
    ∃ (yStar : V) (xStar : E),
      (Tendsto (asisDualIter F x₀) atTop (𝓝 yStar) ∧ adimForm F x₀ yStar = 0) ∧
      (xStar = adimUncoord F x₀ yStar ∧ Tendsto (asisIter F x₀) atTop (𝓝 xStar) ∧ F xStar = 0) ∧
      (∀ n : ℕ, ‖asisIter F x₀ (n + 1) - asisIter F x₀ n‖ ≤ steffSeqD (K₂ * B * η) n * η) ∧
      (∀ n : ℕ, ‖xStar - asisIter F x₀ n‖ ≤
        (sStar (K₂ * B * η) - quadSteffIter (K₂ * B * η) n) * η) ∧
      (∀ n : ℕ, IsInvertibleCLM (fderiv ℝ F (asisIter F x₀ n)) ∧
        ‖clmInv (fderiv ℝ F (asisIter F x₀ n))‖ ≤ steffSeqA (K₂ * B * η) n * B) := by
  let a := K₂ * B * η
  have ha₀ : 0 < a := mul_pos (mul_pos hK₂ hB) hη
  rcases adimForm_properties hF hF' hF₀ hinv₀ hB hF₀_le hB₀ hK₂.le hF'' with
    ⟨hG, hG', hGy₀, hfderiv₀, hG''⟩
  obtain ⟨yStar, hy_tend, hGyStar, hy_err⟩ :=
    steffensen_adim_convergence hG hG' ha₀.le ha₁ hG'' hGy₀.le hfderiv₀
  let xStar : E := adimUncoord F x₀ yStar
  have hx_tend : Tendsto (asisIter F x₀) atTop (𝓝 xStar) :=
    ((continuous_adimUncoord F x₀).tendsto yStar).comp hy_tend
  have hb := asis_bounds hF hF' hF₀ hinv₀ hK₂ hB hη hF₀_le hB₀ hF'' ha₁
  refine ⟨yStar, xStar, ⟨hy_tend, hGyStar⟩,
    ⟨rfl, hx_tend, (adimForm_eq_zero_iff hF₀).mp hGyStar⟩,
    fun n ↦ (hb n).2.2.2.2.2.1,
    fun n ↦ (norm_adimUncoord_sub_le hB hF₀_le hB₀ _ _).trans
      (mul_le_mul_of_nonneg_right (hy_err n) hη.le),
    fun n ↦ ⟨(hb n).2.2.1, (hb n).2.2.2.1⟩⟩

/-- **Coincidence of ASIS and Newton limits and error-bound dominance in Banach spaces**:
when `E` and `V` are Banach spaces under the hypotheses of `asis_convergence`, both `asisIter F x₀`
and `banachNewtonIter F x₀` converge to the **same** root `xStar ∈ closedBall x₀ (sStar a * η)` of
`F` (unique in `ball x₀ (sStarStar a * η)`), and the ASIS a priori error bound is tighter than or
equal to Newton's error bound at every step `n : ℕ`. -/
theorem asis_unique_root_and_eq_newton_limit [CompleteSpace E] {F : E → V} {x₀ : E} {K₂ B η : ℝ}
    (hF : Differentiable ℝ F) (hF' : Differentiable ℝ (fderiv ℝ F))
    (hF₀ : F x₀ ≠ 0) (hinv₀ : IsInvertibleCLM (fderiv ℝ F x₀))
    (hK₂ : 0 < K₂) (hB : 0 < B) (hη : 0 < η)
    (hF₀_le : ‖F x₀‖ ≤ η / B) (hB₀ : ‖clmInv (fderiv ℝ F x₀)‖ ≤ B)
    (hF'' : ∀ x : E, ‖fderiv ℝ (fderiv ℝ F) x‖ ≤ K₂)
    (ha₁ : K₂ * B * η ≤ 1 / 2) :
    let a := K₂ * B * η
    (∀ n : ℕ, (sStar a - quadSteffIter a n) * η ≤ (sStar a - newtonSeqS a n) * η) ∧
      ∃ xStar : E,
        Tendsto (asisIter F x₀) atTop (𝓝 xStar) ∧
        Tendsto (banachNewtonIter F x₀) atTop (𝓝 xStar) ∧
        F xStar = 0 ∧
        ‖xStar - x₀‖ ≤ sStar a * η ∧
        (∀ y ∈ Metric.ball x₀ (sStarStar a * η), F y = 0 → y = xStar) := by
  let a := K₂ * B * η
  have ha₀ : 0 < a := mul_pos (mul_pos hK₂ hB) hη
  have hη₀ : ‖clmInv (fderiv ℝ F x₀) (F x₀)‖ ≤ η :=
    (ContinuousLinearMap.le_opNorm _ _).trans
      ((mul_le_mul hB₀ hF₀_le (norm_nonneg _) hB.le).trans_eq (mul_div_cancel₀ η hB.ne'))
  have hdom : ∀ n : ℕ, (sStar a - quadSteffIter a n) * η ≤ (sStar a - newtonSeqS a n) * η :=
    fun n ↦ by
      rw [← quadNewtonIter_eq_newtonSeqS ha₀.le ha₁ n]
      exact mul_le_mul_of_nonneg_right
        (sub_le_sub_left (quadNewtonIter_le_quadSteffIter ha₀.le ha₁ n) (sStar a)) hη.le
  obtain ⟨_, xStarA, _, ⟨_, hxA_tend, hxA_root⟩, _, hxA_err, _⟩ :=
    asis_convergence hF hF' hF₀ hinv₀ hK₂ hB hη hF₀_le hB₀ hF'' ha₁
  obtain ⟨xStarN, hxN_tend, _, _, _⟩ :=
    newton_kantorovich_global hF hF' hinv₀ hK₂ hB hη ha₁ hF'' hB₀ hη₀
  have hxA_dist : ‖xStarA - x₀‖ ≤ sStar a * η := by
    have h0 := hxA_err 0
    rwa [asisIter_zero_of_invertible hF₀ hinv₀, quadSteffIter_zero, sub_zero] at h0
  have heq : xStarA = xStarN := by
    rcases lt_or_eq_of_le ha₁ with hlt | heq_half
    · have hball : xStarA ∈ Metric.ball x₀ (sStarStar a * η) := by
        rw [Metric.mem_ball, dist_eq_norm]
        exact hxA_dist.trans_lt
          (mul_lt_mul_of_pos_right ((sStar_lt_sStarStar_iff ha₀ ha₁).mpr hlt) hη)
      exact newton_kantorovich_unique_ball hF hF' hinv₀ hK₂ hB hη ha₁ hF'' hB₀ hη₀
        hxN_tend hball hxA_root
    · have hclosed : xStarA ∈ Metric.closedBall x₀ (sStarStar a * η) := by
        rw [Metric.mem_closedBall, dist_eq_norm]
        exact hxA_dist.trans (mul_le_mul_of_nonneg_right (sStar_le_sStarStar ha₀ ha₁) hη.le)
      exact newton_kantorovich_unique_closedBall_of_eq_half hF hF' hinv₀ hK₂ hB hη heq_half
        hF'' hB₀ hη₀ hxN_tend hclosed hxA_root
  refine ⟨hdom, xStarA, hxA_tend, heq ▸ hxN_tend, hxA_root, hxA_dist, fun y hy hy_root ↦ ?_⟩
  rw [heq]
  exact newton_kantorovich_unique_ball hF hF' hinv₀ hK₂ hB hη ha₁ hF'' hB₀ hη₀
    hxN_tend hy hy_root

/-- **Second adimensional Q-order of Banach ASIS for simple roots (`K₂ * B * η < 1 / 2`)**. -/
theorem hasAQOrderAtLeast_asisIter_two {F : E → V} {x₀ : E} {K₂ B η : ℝ}
    (hF : Differentiable ℝ F) (hF' : Differentiable ℝ (fderiv ℝ F))
    (hF₀ : F x₀ ≠ 0) (hinv₀ : IsInvertibleCLM (fderiv ℝ F x₀))
    (hK₂ : 0 < K₂) (hB : 0 < B) (hη : 0 < η)
    (hF₀_le : ‖F x₀‖ ≤ η / B) (hB₀ : ‖clmInv (fderiv ℝ F x₀)‖ ≤ B)
    (hF'' : ∀ x : E, ‖fderiv ℝ (fderiv ℝ F) x‖ ≤ K₂)
    (ha₁ : K₂ * B * η < 1 / 2) :
    HasAQOrderAtLeast (asisIter F x₀) 2 := by
  have ha₀ : 0 < K₂ * B * η := mul_pos (mul_pos hK₂ hB) hη
  rw [hasAQOrderAtLeast_iff]
  exact ⟨steffSeqD (K₂ * B * η), η, hη, steffSeqD_nonneg ha₀.le ha₁.le,
    hasQOrderAtLeast_steffSeqD_two ha₀ ha₁, fun n ↦
      (asis_bounds hF hF' hF₀ hinv₀ hK₂ hB hη hF₀_le hB₀ hF'' ha₁.le n).2.2.2.2.2.1⟩

/-- **Second adimensional R-order of Banach ASIS for simple roots (`K₂ * B * η < 1 / 2`)**. -/
theorem hasAROrderAtLeast_asisIter_two {F : E → V} {x₀ : E} {K₂ B η : ℝ}
    (hF : Differentiable ℝ F) (hF' : Differentiable ℝ (fderiv ℝ F))
    (hF₀ : F x₀ ≠ 0) (hinv₀ : IsInvertibleCLM (fderiv ℝ F x₀))
    (hK₂ : 0 < K₂) (hB : 0 < B) (hη : 0 < η)
    (hF₀_le : ‖F x₀‖ ≤ η / B) (hB₀ : ‖clmInv (fderiv ℝ F x₀)‖ ≤ B)
    (hF'' : ∀ x : E, ‖fderiv ℝ (fderiv ℝ F) x‖ ≤ K₂)
    (ha₁ : K₂ * B * η < 1 / 2) :
    HasAROrderAtLeast (asisIter F x₀) 2 :=
  (hasAQOrderAtLeast_asisIter_two hF hF' hF₀ hinv₀ hK₂ hB hη hF₀_le hB₀ hF'' ha₁).hasAROrderAtLeast

/-- **First adimensional Q-order of Banach ASIS at the double-root boundary
`K₂ * B * η = 1 / 2`**. -/
theorem hasAQOrderAtLeast_asisIter_one_of_eq_half {F : E → V} {x₀ : E} {K₂ B η : ℝ}
    (hF : Differentiable ℝ F) (hF' : Differentiable ℝ (fderiv ℝ F))
    (hF₀ : F x₀ ≠ 0) (hinv₀ : IsInvertibleCLM (fderiv ℝ F x₀))
    (hK₂ : 0 < K₂) (hB : 0 < B) (hη : 0 < η)
    (hF₀_le : ‖F x₀‖ ≤ η / B) (hB₀ : ‖clmInv (fderiv ℝ F x₀)‖ ≤ B)
    (hF'' : ∀ x : E, ‖fderiv ℝ (fderiv ℝ F) x‖ ≤ K₂)
    (ha_eq : K₂ * B * η = 1 / 2) :
    HasAQOrderAtLeast (asisIter F x₀) 1 := by
  rw [hasAQOrderAtLeast_iff]
  refine ⟨steffSeqD (1 / 2), η, hη, steffSeqD_nonneg (by norm_num) le_rfl,
    hasQOrderAtLeast_steffSeqD_half_one, fun n ↦ ?_⟩
  have hb := (asis_bounds hF hF' hF₀ hinv₀ hK₂ hB hη hF₀_le hB₀ hF'' ha_eq.le n).2.2.2.2.2.1
  rwa [ha_eq] at hb

/-- **First adimensional R-order of Banach ASIS at the double-root boundary
`K₂ * B * η = 1 / 2`**. -/
theorem hasAROrderAtLeast_asisIter_one_of_eq_half {F : E → V} {x₀ : E} {K₂ B η : ℝ}
    (hF : Differentiable ℝ F) (hF' : Differentiable ℝ (fderiv ℝ F))
    (hF₀ : F x₀ ≠ 0) (hinv₀ : IsInvertibleCLM (fderiv ℝ F x₀))
    (hK₂ : 0 < K₂) (hB : 0 < B) (hη : 0 < η)
    (hF₀_le : ‖F x₀‖ ≤ η / B) (hB₀ : ‖clmInv (fderiv ℝ F x₀)‖ ≤ B)
    (hF'' : ∀ x : E, ‖fderiv ℝ (fderiv ℝ F) x‖ ≤ K₂)
    (ha_eq : K₂ * B * η = 1 / 2) :
    HasAROrderAtLeast (asisIter F x₀) 1 :=
  (hasAQOrderAtLeast_asisIter_one_of_eq_half
    hF hF' hF₀ hinv₀ hK₂ hB hη hF₀_le hB₀ hF'' ha_eq).hasAROrderAtLeast

/-- **Counterexample to the un-negated and `(η / B)`-scaled primal formulas**:
on `E = V = ℝ`, the affine function `F x = x + 1` with `x₀ = 0`, `B = 1`, `η = 2`, `K₂ = 1 / 8`
(`K₂ * B * η = 1 / 4 ≤ 1 / 2`) satisfies every hypothesis of `asis_convergence`, has dual root
`asisDualIter F 0 1 = 1` (`adimForm F 0 1 = 0`), and repaired primal iterate `asisIter F 0 1 = -1`
with `F (-1) = 0`, whereas `(η / B) • clmInv (fderiv ℝ F 0) 1 = 2` (`F 2 = 3 ≠ 0`) and
`‖F 0‖ • clmInv (fderiv ℝ F 0) 1 = 1` (`F 1 = 2 ≠ 0`) both fail to be roots of `F`. -/
theorem asis_primal_formula_counterexample :
    let F : ℝ → ℝ := fun x ↦ x + 1
    let x₀ : ℝ := 0
    let B : ℝ := 1
    let η : ℝ := 2
    let K₂ : ℝ := 1 / 8
    Differentiable ℝ F ∧
      Differentiable ℝ (fderiv ℝ F) ∧
      F x₀ ≠ 0 ∧
      IsInvertibleCLM (fderiv ℝ F x₀) ∧
      0 < K₂ ∧ 0 < B ∧ 0 < η ∧
      ‖F x₀‖ ≤ η / B ∧
      ‖clmInv (fderiv ℝ F x₀)‖ ≤ B ∧
      (∀ x : ℝ, ‖fderiv ℝ (fderiv ℝ F) x‖ ≤ K₂) ∧
      K₂ * B * η ≤ 1 / 2 ∧
      asisDualIter F x₀ 1 = 1 ∧
      adimForm F x₀ 1 = 0 ∧
      asisIter F x₀ 1 = -1 ∧
      F (asisIter F x₀ 1) = 0 ∧
      (η / B) • clmInv (fderiv ℝ F x₀) (asisDualIter F x₀ 1) = 2 ∧
      F ((η / B) • clmInv (fderiv ℝ F x₀) (asisDualIter F x₀ 1)) ≠ 0 ∧
      ‖F x₀‖ • clmInv (fderiv ℝ F x₀) (asisDualIter F x₀ 1) = 1 ∧
      F (‖F x₀‖ • clmInv (fderiv ℝ F x₀) (asisDualIter F x₀ 1)) ≠ 0 := by
  intro F x₀ B η K₂
  have hfderiv : ∀ x : ℝ, fderiv ℝ F x = ContinuousLinearMap.id ℝ ℝ := fun x ↦
    ((hasFDerivAt_id x).add_const (1 : ℝ)).fderiv
  have hfderiv_eq : fderiv ℝ F = fun _ : ℝ ↦ ContinuousLinearMap.id ℝ ℝ := funext hfderiv
  have hF0 : F x₀ = 1 := by dsimp [F, x₀]; norm_num
  have haff := asisIter_affine_eq_root (A := ContinuousLinearMap.id ℝ ℝ) (1 : ℝ) (x₀ := (0 : ℝ))
    isInvertibleCLM_id (by simp)
  dsimp only at haff
  have hinit0 : adimInit F x₀ = 0 := by rw [adimInit_apply, hfderiv]; dsimp [x₀]; simp
  have hadim0 : adimForm F x₀ 0 = 1 := by rw [adimForm_apply, adimUncoord_zero, hF0]; norm_num
  have hdual1 : asisDualIter F x₀ 1 = 1 := by
    have hd := haff.2.1
    change asisDualIter F x₀ 1 = adimInit F x₀ + adimForm F x₀ (adimInit F x₀) at hd
    rw [hd, hinit0, zero_add, hadim0]
  have hprimal1 : asisIter F x₀ 1 = -1 := by
    have hp := haff.2.2 1 le_rfl
    change asisIter F x₀ 1 = -clmInv (ContinuousLinearMap.id ℝ ℝ) 1 at hp
    rw [hp, clmInv_id]; simp
  have hadim1 : adimForm F x₀ 1 = 0 := by
    rw [adimForm_apply, adimUncoord_apply, hfderiv, clmInv_id, hF0]; dsimp [F]; norm_num
  refine ⟨differentiable_id.add_const 1,
    by rw [hfderiv_eq]; exact differentiable_const _,
    by rw [hF0]; norm_num,
    by rw [hfderiv]; exact isInvertibleCLM_id,
    by norm_num, by norm_num, by norm_num,
    by rw [hF0]; dsimp [η, B]; norm_num,
    by rw [hfderiv, clmInv_id, ContinuousLinearMap.norm_id],
    fun x ↦ by rw [hfderiv_eq, fderiv_const_apply, norm_zero]; dsimp [K₂]; norm_num,
    by dsimp [K₂, B, η]; norm_num,
    hdual1, hadim1, hprimal1,
    by rw [hprimal1]; dsimp [F]; norm_num,
    by rw [hdual1, hfderiv, clmInv_id]; dsimp [η, B]; norm_num,
    by rw [hdual1, hfderiv, clmInv_id]; dsimp [F, η, B]; norm_num,
    by rw [hdual1, hfderiv, clmInv_id, hF0]; norm_num,
    by rw [hdual1, hfderiv, clmInv_id, hF0]; dsimp [F]; norm_num⟩

end ASISMainConvergence

end Papers.arxiv_2106_07603

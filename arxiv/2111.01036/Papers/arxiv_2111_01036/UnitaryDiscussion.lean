module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bernd Hofmann, Peter Mathé, "The degree of
   ill-posedness of composite linear ill-posed problems with focus on the impact of the
   non-compact Hausdorff moment operator", arXiv:2111.01036, https://arxiv.org/abs/2111.01036,
   DOI: https://doi.org/10.1553/etna_vol57s1. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2111_01036.Operators
public import TauCeti.Analysis.OperatorIdeal.ApproximationNumber.Basic

import Mathlib.Analysis.InnerProductSpace.Adjoint
import TauCeti.Analysis.OperatorIdeal.ApproximationNumber.MinMax

/-!
# Unitary Equivalence and Singular-Value Invariance

This module formalizes Section 6 (`\label{sec:discussion}`, lines 1039–1098) of Hofmann and Mathé
(`arXiv:2111.01036`), establishing singular-value invariance under left composition with linear
isometries and unitary adjoints in the spectral-theorem discussion.

## Main declarations

- `Papers.«arxiv-2111.01036».singularValue_isometry_comp_eq`: invariance of singular values under
  left composition with an arbitrary linear isometry between Hilbert spaces.
- `Papers.«arxiv-2111.01036».singularValue_isometry_comp_integrationOp_eq`: specialization
  $\sigma_n(V \circ J) = \sigma_n(J)$ for a linear isometry $V : L^2(0, 1) \to L^2(0, 1)$.
- `Papers.«arxiv-2111.01036».singularValue_adjoint_isometry_comp_le`: upper bound
  $\sigma_n(U^* \circ M_f \circ V \circ J) \le \sigma_n(M_f \circ V \circ J)$ for any linear
  isometries $U : \ell^2 \to L^2(0, 1)$ and $V : L^2(0, 1) \to L^2(0, 1)$.
- `Papers.«arxiv-2111.01036».singularValue_adjoint_isometry_comp_eq_of_range_subset`: equality
  $\sigma_n(U^* \circ M_f \circ V \circ J) = \sigma_n(M_f \circ V \circ J)$ whenever the range of
  $M_f \circ V \circ J$ lies in the range of $U$.
- `Papers.«arxiv-2111.01036».singularValue_adjoint_isometry_comp_eq`: full unitary-equivalence
  identity $\sigma_n(U^* \circ M_f \circ V \circ J) = \sigma_n(M_f \circ V \circ J)$ when $U$ is a
  surjective linear isometry.

## Source correspondence

- `HM-arxiv.tex`, Section 6 (`\label{sec:discussion}`,
  lines 1039–1098).

## Formalization notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2111_01036

open scoped InnerProductSpace NNReal

section UnitaryEquivalenceDiscussion

private lemma adjoint_comp_isometry_eq_id {H₁ H₂ : Type*}
    [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁] [CompleteSpace H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂] [CompleteSpace H₂]
    (V : H₁ →ₗᵢ[ℝ] H₂) :
    (ContinuousLinearMap.adjoint V.toContinuousLinearMap).comp V.toContinuousLinearMap =
      ContinuousLinearMap.id ℝ H₁ := by
  ext x
  refine ext_inner_right ℝ fun y ↦ ?_
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply,
    ContinuousLinearMap.adjoint_inner_left, LinearIsometry.coe_toContinuousLinearMap,
    V.inner_map_map]

/-- Left composition with a linear isometry preserves all singular values. -/
theorem singularValue_isometry_comp_eq {X Y Z : Type*}
    [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]
    [NormedAddCommGroup Z] [InnerProductSpace ℝ Z] [CompleteSpace Z]
    (V : Y →ₗᵢ[ℝ] Z) (T : X →L[ℝ] Y) (n : ℕ) :
    (V.toContinuousLinearMap.comp T).singularValue n = T.singularValue n := by
  refine le_antisymm ?_ ?_
  · calc (V.toContinuousLinearMap.comp T).singularValue n
        ≤ ‖V.toContinuousLinearMap‖₊ * T.singularValue n :=
          V.toContinuousLinearMap.singularValue_comp_le_left T n
      _ ≤ 1 * T.singularValue n :=
          mul_le_mul_of_nonneg_right (NNReal.coe_le_coe.1 V.norm_toContinuousLinearMap_le)
            zero_le
      _ = T.singularValue n := one_mul _
  · have hT : T = (ContinuousLinearMap.adjoint V.toContinuousLinearMap).comp
        (V.toContinuousLinearMap.comp T) := by
      rw [← ContinuousLinearMap.comp_assoc, adjoint_comp_isometry_eq_id,
        ContinuousLinearMap.id_comp]
    have hadj_norm : ‖ContinuousLinearMap.adjoint V.toContinuousLinearMap‖₊ ≤ 1 := by
      rw [← NNReal.coe_le_coe, coe_nnNorm,
        LinearIsometryEquiv.norm_map ContinuousLinearMap.adjoint V.toContinuousLinearMap]
      exact V.norm_toContinuousLinearMap_le
    calc T.singularValue n
        = ((ContinuousLinearMap.adjoint V.toContinuousLinearMap).comp
            (V.toContinuousLinearMap.comp T)).singularValue n := by rw [← hT]
      _ ≤ ‖ContinuousLinearMap.adjoint V.toContinuousLinearMap‖₊ *
            (V.toContinuousLinearMap.comp T).singularValue n :=
          (ContinuousLinearMap.adjoint V.toContinuousLinearMap).singularValue_comp_le_left _ n
      _ ≤ 1 * (V.toContinuousLinearMap.comp T).singularValue n :=
          mul_le_mul_of_nonneg_right hadj_norm zero_le
      _ = (V.toContinuousLinearMap.comp T).singularValue n := one_mul _

/-- **Section 6 (`\label{sec:discussion}`)**: composing the Volterra integration operator $J$ on
the left with any linear isometry $V : L^2(0, 1) \to L^2(0, 1)$ leaves all singular values
unchanged: $\sigma_n(V \circ J) = \sigma_n(J)$. -/
theorem singularValue_isometry_comp_integrationOp_eq (V : L2Unit →ₗᵢ[ℝ] L2Unit) (n : ℕ) :
    (V.toContinuousLinearMap.comp integrationOp).singularValue n =
      integrationOp.singularValue n :=
  singularValue_isometry_comp_eq V integrationOp n

/-- **Section 6 (`\label{sec:discussion}`), upper bound**: for any linear isometries
$U : \ell^2 \to L^2(0, 1)$, $V : L^2(0, 1) \to L^2(0, 1)$, and any bounded operator
$M_f : L^2(0, 1) \to L^2(0, 1)$,
$\sigma_n(U^* \circ M_f \circ V \circ J) \le \sigma_n(M_f \circ V \circ J)$. -/
theorem singularValue_adjoint_isometry_comp_le
    (U : SeqL2 →ₗᵢ[ℝ] L2Unit) (V : L2Unit →ₗᵢ[ℝ] L2Unit)
    (M_f : L2Unit →L[ℝ] L2Unit) (n : ℕ) :
    ((ContinuousLinearMap.adjoint U.toContinuousLinearMap).comp
      (M_f.comp (V.toContinuousLinearMap.comp integrationOp))).singularValue n ≤
      (M_f.comp (V.toContinuousLinearMap.comp integrationOp)).singularValue n := by
  have hadj_norm : ‖ContinuousLinearMap.adjoint U.toContinuousLinearMap‖₊ ≤ 1 := by
    rw [← NNReal.coe_le_coe, coe_nnNorm,
      LinearIsometryEquiv.norm_map ContinuousLinearMap.adjoint U.toContinuousLinearMap]
    exact U.norm_toContinuousLinearMap_le
  calc ((ContinuousLinearMap.adjoint U.toContinuousLinearMap).comp
          (M_f.comp (V.toContinuousLinearMap.comp integrationOp))).singularValue n
      ≤ ‖ContinuousLinearMap.adjoint U.toContinuousLinearMap‖₊ *
          (M_f.comp (V.toContinuousLinearMap.comp integrationOp)).singularValue n :=
        (ContinuousLinearMap.adjoint U.toContinuousLinearMap).singularValue_comp_le_left _ n
    _ ≤ 1 * (M_f.comp (V.toContinuousLinearMap.comp integrationOp)).singularValue n :=
        mul_le_mul_of_nonneg_right hadj_norm zero_le
    _ = (M_f.comp (V.toContinuousLinearMap.comp integrationOp)).singularValue n := one_mul _

/-- **Section 6 (`\label{sec:discussion}`), range-contained equality**: whenever the range of
$M_f \circ V \circ J$ lies inside the range of the isometry $U : \ell^2 \to L^2(0, 1)$,
$\sigma_n(U^* \circ M_f \circ V \circ J) = \sigma_n(M_f \circ V \circ J)$. -/
theorem singularValue_adjoint_isometry_comp_eq_of_range_subset
    (U : SeqL2 →ₗᵢ[ℝ] L2Unit) (V : L2Unit →ₗᵢ[ℝ] L2Unit)
    (M_f : L2Unit →L[ℝ] L2Unit)
    (hU : ∀ x : L2Unit, M_f (V (integrationOp x)) ∈ Set.range U) (n : ℕ) :
    ((ContinuousLinearMap.adjoint U.toContinuousLinearMap).comp
      (M_f.comp (V.toContinuousLinearMap.comp integrationOp))).singularValue n =
      (M_f.comp (V.toContinuousLinearMap.comp integrationOp)).singularValue n := by
  refine le_antisymm (singularValue_adjoint_isometry_comp_le U V M_f n) ?_
  set T : L2Unit →L[ℝ] L2Unit := M_f.comp (V.toContinuousLinearMap.comp integrationOp)
  have hUT : U.toContinuousLinearMap.comp
      ((ContinuousLinearMap.adjoint U.toContinuousLinearMap).comp T) = T := by
    ext x
    obtain ⟨y, hy⟩ := hU x
    have hTx : T x = U y := by
      simpa [T, ContinuousLinearMap.comp_apply] using hy.symm
    have hadj_y : (ContinuousLinearMap.adjoint U.toContinuousLinearMap) (U y) = y := by
      have h := congrArg (fun f : SeqL2 →L[ℝ] SeqL2 ↦ f y) (adjoint_comp_isometry_eq_id U)
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at h
      exact h
    simp only [ContinuousLinearMap.comp_apply, LinearIsometry.coe_toContinuousLinearMap, hTx,
      hadj_y]
    rfl
  calc T.singularValue n
      = (U.toContinuousLinearMap.comp
          ((ContinuousLinearMap.adjoint U.toContinuousLinearMap).comp T)).singularValue n := by
        rw [hUT]
    _ ≤ ‖U.toContinuousLinearMap‖₊ *
          ((ContinuousLinearMap.adjoint U.toContinuousLinearMap).comp T).singularValue n :=
        U.toContinuousLinearMap.singularValue_comp_le_left _ n
    _ ≤ 1 * ((ContinuousLinearMap.adjoint U.toContinuousLinearMap).comp T).singularValue n :=
        mul_le_mul_of_nonneg_right (NNReal.coe_le_coe.1 U.norm_toContinuousLinearMap_le)
          zero_le
    _ = ((ContinuousLinearMap.adjoint U.toContinuousLinearMap).comp T).singularValue n := one_mul _

/-- **Section 6 (`\label{sec:discussion}`, lines 1074–1079)**: for any unitary equivalence
(surjective linear isometry) $U : \ell^2 \to L^2(0, 1)$, any linear isometry
$V : L^2(0, 1) \to L^2(0, 1)$, and any bounded operator $M_f : L^2(0, 1) \to L^2(0, 1)$,
$\sigma_n(U^* \circ M_f \circ V \circ J) = \sigma_n(M_f \circ V \circ J)$. -/
theorem singularValue_adjoint_isometry_comp_eq
    (U : SeqL2 →ₗᵢ[ℝ] L2Unit) (hU : Function.Surjective U)
    (V : L2Unit →ₗᵢ[ℝ] L2Unit) (M_f : L2Unit →L[ℝ] L2Unit) (n : ℕ) :
    ((ContinuousLinearMap.adjoint U.toContinuousLinearMap).comp
      (M_f.comp (V.toContinuousLinearMap.comp integrationOp))).singularValue n =
      (M_f.comp (V.toContinuousLinearMap.comp integrationOp)).singularValue n :=
  singularValue_adjoint_isometry_comp_eq_of_range_subset U V M_f
    (fun x ↦ hU (M_f (V (integrationOp x)))) n

end UnitaryEquivalenceDiscussion

end Papers.arxiv_2111_01036

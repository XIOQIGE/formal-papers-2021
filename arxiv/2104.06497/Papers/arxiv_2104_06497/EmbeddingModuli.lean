module
/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from:
Dongyang Chen, Tomasz Kania, and Yingbin Ruan,
"Quantifying shrinking and boundedly complete bases",
arXiv:2104.06497 (v1), https://arxiv.org/abs/2104.06497.
Original paper copyright (c) 2021 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in
Lean 4; no endorsement by the original authors is implied.
See README.md.
-/

public import PaperLib.Analysis.Noncompactness.Separability
public import PaperLib.Analysis.Noncompactness.Weak
public import Mathlib.Topology.ContinuousMap.ZeroAtInfty

import TauCeti.Analysis.Normed.Module.Dual.Basic
import TauCeti.Topology.ContinuousMap.ZeroAtInfty.Discrete

/-!
# Measures of Weak Noncompactness, Non-Separability, and Embedding Moduli

This module formalizes Sections 2.4 and 2.5 (`\section{Preliminaries}`) of Chen, Kania, and Ruan,
*Quantifying shrinking and boundedly complete bases* (`arXiv:2104.06497v1`), under standard Lean
axioms:

1. **Measures of weak noncompactness and non-separability (Section 2.4)**: recalls the
   quantitative Eberlein–Šmulian bounds (`\label{9}`), unit-ball duality invariance (`\label{15}`),
   subspace inequalities (`\label{14}`), and unit-ball `{0, 1}` dichotomy and dual comparison for
   non-separability (`\label{2.1.1}`).
2. **Embedding moduli `α_Y(X)` and `β_Y(X)` (Section 2.5)**: defines `isoEmbedMeasure` and
   `complEmbedMeasure`, establishes their basic bounds, isometric invariance, closed-subspace and
   operator characterizations, the dual chain `β_Y(X) ≤ β_{Y*}(X*) ≤ α_{Y*}(X*)`
   (`\label{i1:2.1.2}`), and quantitative Sobczyk equality `α_{c_0}(X) = β_{c_0}(X)`
   (`\label{i2:2.1.2}`).

## Main declarations

* Section 2.4 recalls: `weakClusterNoncompactness_le_weakNoncompactness`,
  `weakNoncompactness_le_two_mul_weakClusterNoncompactness`,
  `weakClusterNoncompactness_closedBall_strongDual_eq`,
  `weakNoncompactness_closedBall_strongDual_eq`, `weakNoncompactness_image_subtype_le`,
  `weakNoncompactness_le_two_mul_image_subtype`, `weakClusterNoncompactness_image_subtype_le`,
  `weakClusterNoncompactness_le_two_mul_image_subtype`,
  `nonseparability_closedBall_zero_one_eq_zero_or_one`, `nonseparability_closedBall_le_strongDual`.
* Embedding moduli: `isoEmbedMeasure`, `complEmbedMeasure`, `isoEmbedMeasure_def`,
  `complEmbedMeasure_def`, `isoEmbedMeasure_nonneg`, `complEmbedMeasure_nonneg`,
  `isoEmbedMeasure_le_one`, `complEmbedMeasure_le_one`, `isoEmbedMeasure_congr_left`,
  `isoEmbedMeasure_congr_right`, `isClosed_submodule_of_continuousLinearEquiv`,
  `isoEmbedMeasure_eq_sSup_isClosed`, `isoEmbedMeasure_eq_zero_iff_forall_isEmpty`,
  `isoEmbedMeasure_eq_zero_iff_forall_isClosed_isEmpty`, `forall_isClosed_isEmpty_equiv_iff`,
  `le_isoEmbedMeasure_of_op_bounds`, `exists_op_bounds_of_lt_isoEmbedMeasure`,
  `complEmbedMeasure_le_isoEmbedMeasure`, `complEmbedMeasure_le_strongDual`,
  `complEmbedMeasure_strongDual_le_isoEmbedMeasure`, `complEmbedMeasure_le_strongDual_chain`,
  `nontrivial_lp_one_real`, `nontrivial_c0_real`,
  `isoEmbedMeasure_zeroAtInfty_eq_complEmbedMeasure`.
-/

public section

noncomputable section

namespace Papers.arxiv_2104_06497

open Filter Function Metric Set Topology
open scoped ENNReal NNReal lp ZeroAtInfty

/-! ### Section 2.4: Measures of Weak Noncompactness and Non-Separability -/

section NoncompactnessRecall

/-- Sequential weak-star cluster-point weak noncompactness is at most weak noncompactness. -/
theorem weakClusterNoncompactness_le_weakNoncompactness
    {𝕜 X : Type*} [RCLike 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X]
    {A : Set X} (hA : Bornology.IsBounded A) :
    NormedSpace.weakClusterNoncompactness 𝕜 X A ≤ NormedSpace.weakNoncompactness 𝕜 X A :=
  NormedSpace.weakClusterNoncompactness_le_weakNoncompactness hA

/-- Quantitative Eberlein–Šmulian upper bound `wk_X(A) ≤ 2 · wck_X(A)` for bounded `A`. -/
theorem weakNoncompactness_le_two_mul_weakClusterNoncompactness
    {𝕜 X : Type*} [RCLike 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X]
    {A : Set X} (hA : Bornology.IsBounded A) :
    NormedSpace.weakNoncompactness 𝕜 X A ≤ 2 * NormedSpace.weakClusterNoncompactness 𝕜 X A :=
  NormedSpace.weakNoncompactness_le_two_mul_weakClusterNoncompactness hA

/-- Duality invariance `wck_{X*}(B_{X*}) = wck_X(B_X)` on closed unit balls. -/
theorem weakClusterNoncompactness_closedBall_strongDual_eq
    {𝕜 X : Type*} [RCLike 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X] [CompleteSpace X] :
    NormedSpace.weakClusterNoncompactness 𝕜 (StrongDual 𝕜 X) (Metric.closedBall 0 1) =
      NormedSpace.weakClusterNoncompactness 𝕜 X (Metric.closedBall 0 1) :=
  NormedSpace.weakClusterNoncompactness_closedBall_strongDual_eq 𝕜 X

/-- Duality invariance `wk_{X*}(B_{X*}) = wk_X(B_X)` on closed unit balls. -/
theorem weakNoncompactness_closedBall_strongDual_eq
    {𝕜 X : Type*} [RCLike 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X] [CompleteSpace X] :
    NormedSpace.weakNoncompactness 𝕜 (StrongDual 𝕜 X) (Metric.closedBall 0 1) =
      NormedSpace.weakNoncompactness 𝕜 X (Metric.closedBall 0 1) :=
  NormedSpace.weakNoncompactness_closedBall_strongDual_eq 𝕜 X

/-- Subspace monotonicity `wk_X(A) ≤ wk_Y(A)` for a bounded subset `A` of a submodule `Y ≤ X`. -/
theorem weakNoncompactness_image_subtype_le
    {𝕜 X : Type*} [RCLike 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X]
    {Y : Submodule 𝕜 X} {A : Set Y} (hA : Bornology.IsBounded A) :
    NormedSpace.weakNoncompactness 𝕜 X (((↑) : Y → X) '' A) ≤
      NormedSpace.weakNoncompactness 𝕜 Y A :=
  NormedSpace.weakNoncompactness_image_subtype_le hA

/-- Subspace factor-of-two bound `wk_Y(A) ≤ 2 · wk_X(A)` for a bounded subset `A` of `Y ≤ X`. -/
theorem weakNoncompactness_le_two_mul_image_subtype
    {𝕜 X : Type*} [RCLike 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X]
    {Y : Submodule 𝕜 X} {A : Set Y} (hA : Bornology.IsBounded A) :
    NormedSpace.weakNoncompactness 𝕜 Y A ≤
      2 * NormedSpace.weakNoncompactness 𝕜 X (((↑) : Y → X) '' A) :=
  NormedSpace.weakNoncompactness_le_two_mul_image_subtype hA

/-- Subspace monotonicity `wck_X(A) ≤ wck_Y(A)` for a bounded subset `A` of `Y ≤ X`. -/
theorem weakClusterNoncompactness_image_subtype_le
    {𝕜 X : Type*} [RCLike 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X]
    {Y : Submodule 𝕜 X} {A : Set Y} (hA : Bornology.IsBounded A) :
    NormedSpace.weakClusterNoncompactness 𝕜 X (((↑) : Y → X) '' A) ≤
      NormedSpace.weakClusterNoncompactness 𝕜 Y A :=
  NormedSpace.weakClusterNoncompactness_image_subtype_le hA

/-- Subspace factor-of-two bound `wck_Y(A) ≤ 2 · wck_X(A)` for a bounded subset `A` of `Y ≤ X`. -/
theorem weakClusterNoncompactness_le_two_mul_image_subtype
    {𝕜 X : Type*} [RCLike 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X]
    {Y : Submodule 𝕜 X} {A : Set Y} (hA : Bornology.IsBounded A) :
    NormedSpace.weakClusterNoncompactness 𝕜 Y A ≤
      2 * NormedSpace.weakClusterNoncompactness 𝕜 X (((↑) : Y → X) '' A) :=
  NormedSpace.weakClusterNoncompactness_le_two_mul_image_subtype hA

/-- Unit-ball `{0, 1}` dichotomy for the measure of non-separability in a real seminormed
space. -/
theorem nonseparability_closedBall_zero_one_eq_zero_or_one
    {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E] :
    Metric.nonseparability (Metric.closedBall (0 : E) 1) = 0 ∨
      Metric.nonseparability (Metric.closedBall (0 : E) 1) = 1 :=
  Metric.nonseparability_closedBall_zero_one_eq_zero_or_one

/-- Dual unit-ball comparison `β_sep(B_E) ≤ β_sep(B_{E*})` over `ℝ` or `ℂ`. -/
theorem nonseparability_closedBall_le_strongDual
    {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E] :
    Metric.nonseparability (Metric.closedBall (0 : E) 1) ≤
      Metric.nonseparability (Metric.closedBall (0 : StrongDual 𝕜 E) 1) :=
  Metric.nonseparability_closedBall_le_strongDual

end NoncompactnessRecall

/-! ### Section 2.5: Isomorphic and Complemented Embedding Moduli `α_Y(X)` and `β_Y(X)` -/

section General

variable {𝕜 Y X : Type*} [NontriviallyNormedField 𝕜]
  [NormedAddCommGroup Y] [NormedSpace 𝕜 Y] [NormedAddCommGroup X] [NormedSpace 𝕜 X]

variable (𝕜 Y X) in
/-- Chen's isomorphic-embedding modulus `α_Y(X)`: the supremum of `‖e⁻¹‖⁻¹` over all subspaces
`M ≤ X` and continuous linear equivalences `e : Y ≃L[𝕜] M` with `‖M.subtypeL ∘ e‖ ≤ 1` (`0` when no
such isomorphism exists). -/
@[expose] def isoEmbedMeasure : ℝ :=
  sSup { r : ℝ | ∃ (M : Submodule 𝕜 X) (e : Y ≃L[𝕜] M),
    ‖M.subtypeL.comp (e : Y →L[𝕜] M)‖ ≤ 1 ∧ r = (‖(e.symm : M →L[𝕜] Y)‖)⁻¹ }

variable (𝕜 Y X) in
/-- Chen's complemented-embedding modulus `β_Y(X)`: the supremum of `(‖A‖ * ‖B‖)⁻¹` over all
continuous linear operators `A : X →L[𝕜] Y` and `B : Y →L[𝕜] X` with `A ∘ B = id_Y` (`0` when no
such factorization exists). -/
@[expose] def complEmbedMeasure : ℝ :=
  sSup { r : ℝ | ∃ (A : X →L[𝕜] Y) (B : Y →L[𝕜] X),
    A.comp B = ContinuousLinearMap.id 𝕜 Y ∧ r = (‖A‖ * ‖B‖)⁻¹ }

variable (𝕜 Y X) in
/-- Definitional unfolding of `isoEmbedMeasure`. -/
theorem isoEmbedMeasure_def : isoEmbedMeasure 𝕜 Y X =
    sSup { r : ℝ | ∃ (M : Submodule 𝕜 X) (e : Y ≃L[𝕜] M),
      ‖M.subtypeL.comp (e : Y →L[𝕜] M)‖ ≤ 1 ∧ r = (‖(e.symm : M →L[𝕜] Y)‖)⁻¹ } := rfl

variable (𝕜 Y X) in
/-- Definitional unfolding of `complEmbedMeasure`. -/
theorem complEmbedMeasure_def : complEmbedMeasure 𝕜 Y X =
    sSup { r : ℝ | ∃ (A : X →L[𝕜] Y) (B : Y →L[𝕜] X),
      A.comp B = ContinuousLinearMap.id 𝕜 Y ∧ r = (‖A‖ * ‖B‖)⁻¹ } := rfl

/-- Nonnegativity of `isoEmbedMeasure`. -/
theorem isoEmbedMeasure_nonneg : 0 ≤ isoEmbedMeasure 𝕜 Y X :=
  Real.sSup_nonneg fun _ ⟨_, _, _, hr⟩ ↦ hr ▸ inv_nonneg.mpr (norm_nonneg _)

/-- Nonnegativity of `complEmbedMeasure`. -/
theorem complEmbedMeasure_nonneg : 0 ≤ complEmbedMeasure 𝕜 Y X :=
  Real.sSup_nonneg fun _ ⟨_, _, _, hr⟩ ↦
    hr ▸ inv_nonneg.mpr (mul_nonneg (norm_nonneg _) (norm_nonneg _))

private lemma symm_norm_pos_of_nontrivial [Nontrivial Y] {M : Submodule 𝕜 X} (e : Y ≃L[𝕜] M) :
    0 < ‖(e.symm : M →L[𝕜] Y)‖ := by
  obtain ⟨y₀, hy₀⟩ := exists_ne (0 : Y)
  refine norm_pos_iff.mpr fun hzero ↦ hy₀ ?_
  have h0 : (e.symm : M →L[𝕜] Y) (e y₀) = 0 := by simp [hzero]
  simpa only [ContinuousLinearEquiv.coe_coe, e.symm_apply_apply] using h0

private lemma one_le_mul_norm_of_comp_eq_id [Nontrivial Y]
    {A : X →L[𝕜] Y} {B : Y →L[𝕜] X} (hAB : A.comp B = ContinuousLinearMap.id 𝕜 Y) :
    1 ≤ ‖A‖ * ‖B‖ := by
  calc (1 : ℝ) = ‖ContinuousLinearMap.id 𝕜 Y‖ := (ContinuousLinearMap.norm_id).symm
    _ = ‖A.comp B‖ := by rw [hAB]
    _ ≤ ‖A‖ * ‖B‖ := A.opNorm_comp_le B

private lemma isoEmbedSet_le_one {r : ℝ}
    (hr : r ∈ { r : ℝ | ∃ (M : Submodule 𝕜 X) (e : Y ≃L[𝕜] M),
      ‖M.subtypeL.comp (e : Y →L[𝕜] M)‖ ≤ 1 ∧ r = (‖(e.symm : M →L[𝕜] Y)‖)⁻¹ }) : r ≤ 1 := by
  rcases hr with ⟨M, e, he1, rfl⟩
  rcases subsingleton_or_nontrivial Y with _ | _
  · have hM : Subsingleton M := e.toEquiv.symm.subsingleton
    have h0 : (e.symm : M →L[𝕜] Y) = 0 := Subsingleton.elim _ _; simp [h0]
  · obtain ⟨y, hy⟩ := exists_ne (0 : Y)
    have hey_le : ‖e y‖ ≤ ‖y‖ := by
      have h := (M.subtypeL.comp (e : Y →L[𝕜] M)).le_of_opNorm_le he1 y
      simpa only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
        Submodule.subtypeL_apply, Submodule.norm_coe, one_mul] using h
    have h1 : 1 ≤ ‖(e.symm : M →L[𝕜] Y)‖ := by
      have h := (e.symm : M →L[𝕜] Y).le_opNorm (e y)
      rw [ContinuousLinearEquiv.coe_coe, e.symm_apply_apply] at h
      exact (le_mul_iff_one_le_left (norm_pos_iff.mpr hy)).mp
        (h.trans (mul_le_mul_of_nonneg_left hey_le (norm_nonneg _)))
    exact inv_le_one_of_one_le₀ h1

private lemma complEmbedSet_le_one {r : ℝ}
    (hr : r ∈ { r : ℝ | ∃ (A : X →L[𝕜] Y) (B : Y →L[𝕜] X),
      A.comp B = ContinuousLinearMap.id 𝕜 Y ∧ r = (‖A‖ * ‖B‖)⁻¹ }) : r ≤ 1 := by
  rcases hr with ⟨A, B, hAB, rfl⟩
  rcases subsingleton_or_nontrivial Y with _ | _
  · have hA : A = 0 := Subsingleton.elim _ _; simp [hA]
  · exact inv_le_one_of_one_le₀ (one_le_mul_norm_of_comp_eq_id hAB)

/-- Upper bound `α_Y(X) ≤ 1` for `isoEmbedMeasure`. -/
theorem isoEmbedMeasure_le_one : isoEmbedMeasure 𝕜 Y X ≤ 1 :=
  Real.sSup_le (fun _ hr ↦ isoEmbedSet_le_one hr) zero_le_one

/-- Upper bound `β_Y(X) ≤ 1` for `complEmbedMeasure`. -/
theorem complEmbedMeasure_le_one : complEmbedMeasure 𝕜 Y X ≤ 1 :=
  Real.sSup_le (fun _ hr ↦ complEmbedSet_le_one hr) zero_le_one

private lemma isoEmbedMeasure_le_of_linearIsometryEquiv_left {Y₁ Y₂ : Type*}
    [NormedAddCommGroup Y₁] [NormedSpace 𝕜 Y₁] [NormedAddCommGroup Y₂] [NormedSpace 𝕜 Y₂]
    (φ : Y₁ ≃ₗᵢ[𝕜] Y₂) : isoEmbedMeasure 𝕜 Y₁ X ≤ isoEmbedMeasure 𝕜 Y₂ X := by
  refine Real.sSup_le (fun r ⟨M, e, he1, hr⟩ ↦ ?_) isoEmbedMeasure_nonneg
  let e' : Y₂ ≃L[𝕜] M := φ.symm.toContinuousLinearEquiv.trans e
  have he'1 : ‖M.subtypeL.comp (e' : Y₂ →L[𝕜] M)‖ ≤ 1 := by
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v ↦ ?_
    change ‖(M.subtypeL.comp (e : Y₁ →L[𝕜] M)) (φ.symm v)‖ ≤ 1 * ‖v‖
    rw [← φ.symm.norm_map v]
    exact (M.subtypeL.comp (e : Y₁ →L[𝕜] M)).le_of_opNorm_le he1 (φ.symm v)
  have hsymm : ‖(e'.symm : M →L[𝕜] Y₂)‖ = ‖(e.symm : M →L[𝕜] Y₁)‖ :=
    le_antisymm
      (ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun m ↦
        (φ.norm_map (e.symm m)).trans_le ((e.symm : M →L[𝕜] Y₁).le_opNorm m))
      (ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun m ↦
        (φ.norm_map (e.symm m)).symm.trans_le ((e'.symm : M →L[𝕜] Y₂).le_opNorm m))
  exact le_csSup ⟨1, fun _ h ↦ isoEmbedSet_le_one h⟩ ⟨M, e', he'1, hr.trans (by rw [hsymm])⟩

/-- Isometric invariance of `isoEmbedMeasure` in the left argument `Y`. -/
theorem isoEmbedMeasure_congr_left {Y₁ Y₂ : Type*}
    [NormedAddCommGroup Y₁] [NormedSpace 𝕜 Y₁] [NormedAddCommGroup Y₂] [NormedSpace 𝕜 Y₂]
    (eY : Y₁ ≃ₗᵢ[𝕜] Y₂) : isoEmbedMeasure 𝕜 Y₁ X = isoEmbedMeasure 𝕜 Y₂ X :=
  le_antisymm (isoEmbedMeasure_le_of_linearIsometryEquiv_left eY)
    (isoEmbedMeasure_le_of_linearIsometryEquiv_left eY.symm)

private lemma isoEmbedMeasure_le_of_linearIsometryEquiv_right {X₁ X₂ : Type*}
    [NormedAddCommGroup X₁] [NormedSpace 𝕜 X₁] [NormedAddCommGroup X₂] [NormedSpace 𝕜 X₂]
    (φ : X₁ ≃ₗᵢ[𝕜] X₂) : isoEmbedMeasure 𝕜 Y X₁ ≤ isoEmbedMeasure 𝕜 Y X₂ := by
  refine Real.sSup_le (fun r ⟨M, e, he1, hr⟩ ↦ ?_) isoEmbedMeasure_nonneg
  let M' : Submodule 𝕜 X₂ := M.map φ.toLinearEquiv.toLinearMap
  let φM : M ≃ₗᵢ[𝕜] M' :=
    { M.equivMapOfInjective φ.toLinearEquiv.toLinearMap φ.injective with
      norm_map' := fun m ↦ φ.norm_map (m : X₁) }
  let e' : Y ≃L[𝕜] M' := e.trans φM.toContinuousLinearEquiv
  have he'1 : ‖M'.subtypeL.comp (e' : Y →L[𝕜] M')‖ ≤ 1 := by
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun y ↦ ?_
    have hnorm : ‖(M'.subtypeL.comp (e' : Y →L[𝕜] M')) y‖ =
        ‖(M.subtypeL.comp (e : Y →L[𝕜] M)) y‖ := φ.norm_map (e y : X₁)
    exact hnorm.trans_le ((M.subtypeL.comp (e : Y →L[𝕜] M)).le_of_opNorm_le he1 y)
  have hsymm : ‖(e'.symm : M' →L[𝕜] Y)‖ = ‖(e.symm : M →L[𝕜] Y)‖ :=
    le_antisymm
      (ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun m' ↦ by
        change ‖(e.symm : M →L[𝕜] Y) (φM.symm m')‖ ≤ _
        rw [← φM.symm.norm_map m']; exact (e.symm : M →L[𝕜] Y).le_opNorm (φM.symm m'))
      (ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun m ↦ by
        have hm : (e.symm : M →L[𝕜] Y) m = (e'.symm : M' →L[𝕜] Y) (φM m) := by
          change e.symm m = e.symm (φM.symm (φM m)); rw [φM.symm_apply_apply]
        rw [hm, ← φM.norm_map m]; exact (e'.symm : M' →L[𝕜] Y).le_opNorm (φM m))
  exact le_csSup ⟨1, fun _ h ↦ isoEmbedSet_le_one h⟩ ⟨M', e', he'1, hr.trans (by rw [hsymm])⟩

/-- Isometric invariance of `isoEmbedMeasure` in the ambient argument `X`. -/
theorem isoEmbedMeasure_congr_right {X₁ X₂ : Type*}
    [NormedAddCommGroup X₁] [NormedSpace 𝕜 X₁] [NormedAddCommGroup X₂] [NormedSpace 𝕜 X₂]
    (eX : X₁ ≃ₗᵢ[𝕜] X₂) : isoEmbedMeasure 𝕜 Y X₁ = isoEmbedMeasure 𝕜 Y X₂ :=
  le_antisymm (isoEmbedMeasure_le_of_linearIsometryEquiv_right eX)
    (isoEmbedMeasure_le_of_linearIsometryEquiv_right eX.symm)

/-- Any submodule `M ≤ X` continuously linearly isomorphic to a Banach space `Y` is closed in
`X`. -/
theorem isClosed_submodule_of_continuousLinearEquiv [CompleteSpace Y]
    {M : Submodule 𝕜 X} (e : Y ≃L[𝕜] M) : IsClosed (M : Set X) := by
  have hanti : AntilipschitzWith ‖(e.symm : M →L[𝕜] Y)‖₊ (M.subtypeL.comp (e : Y →L[𝕜] M)) := by
    refine ContinuousLinearMap.antilipschitz_of_bound _ fun y ↦ ?_
    have h := (e.symm : M →L[𝕜] Y).le_opNorm (e y)
    rw [ContinuousLinearEquiv.coe_coe, e.symm_apply_apply] at h
    simpa only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
      Submodule.subtypeL_apply, Submodule.norm_coe, coe_nnNorm] using h
  have hrange : Set.range (M.subtypeL.comp (e : Y →L[𝕜] M)) = (M : Set X) := by
    ext x; simp only [Set.mem_range, ContinuousLinearMap.comp_apply, Submodule.subtypeL_apply]
    exact ⟨fun ⟨y, hy⟩ ↦ hy ▸ (e y).2, fun hx ↦ ⟨e.symm ⟨x, hx⟩, by simp⟩⟩
  rw [← hrange]
  exact (hanti.isUniformInducing
    (M.subtypeL.comp (e : Y →L[𝕜] M)).uniformContinuous).isComplete_range.isClosed

/-- When `Y` is a Banach space, `isoEmbedMeasure 𝕜 Y X` equals the supremum restricted to closed
subspaces of `X`. -/
theorem isoEmbedMeasure_eq_sSup_isClosed [CompleteSpace Y] :
    isoEmbedMeasure 𝕜 Y X =
      sSup { r : ℝ | ∃ (M : Submodule 𝕜 X), IsClosed (M : Set X) ∧
        ∃ e : Y ≃L[𝕜] M, ‖M.subtypeL.comp (e : Y →L[𝕜] M)‖ ≤ 1 ∧
          r = (‖(e.symm : M →L[𝕜] Y)‖)⁻¹ } := by
  rw [isoEmbedMeasure_def]; congr 1; ext r
  exact ⟨fun ⟨M, e, he1, hr⟩ ↦ ⟨M, isClosed_submodule_of_continuousLinearEquiv e, e, he1, hr⟩,
    fun ⟨M, _, e, he1, hr⟩ ↦ ⟨M, e, he1, hr⟩⟩

/-- For nontrivial `Y`, `isoEmbedMeasure 𝕜 Y X = 0` iff no subspace of `X` is continuously
linearly isomorphic to `Y`. -/
theorem isoEmbedMeasure_eq_zero_iff_forall_isEmpty [Nontrivial Y] :
    isoEmbedMeasure 𝕜 Y X = 0 ↔ ∀ M : Submodule 𝕜 X, IsEmpty (Y ≃L[𝕜] M) := by
  constructor
  · intro h0 M; refine ⟨fun e₀ ↦ ?_⟩
    obtain ⟨a, ha⟩ := NormedField.exists_lt_norm 𝕜 ‖(e₀ : Y →L[𝕜] M)‖
    have ha_pos : 0 < ‖a‖ := (norm_nonneg _).trans_lt ha
    let e : Y ≃L[𝕜] M :=
      (ContinuousLinearEquiv.smulLeft (Units.mk0 a (norm_pos_iff.mp ha_pos))⁻¹).trans e₀
    have he1 : ‖M.subtypeL.comp (e : Y →L[𝕜] M)‖ ≤ 1 := by
      refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun y ↦ ?_
      rw [one_mul, ContinuousLinearMap.comp_apply, Submodule.subtypeL_apply, Submodule.norm_coe]
      change ‖e₀ (a⁻¹ • y)‖ ≤ ‖y‖; rw [map_smul, norm_smul, norm_inv]
      calc ‖a‖⁻¹ * ‖e₀ y‖ ≤ ‖a‖⁻¹ * (‖(e₀ : Y →L[𝕜] M)‖ * ‖y‖) :=
            mul_le_mul_of_nonneg_left ((e₀ : Y →L[𝕜] M).le_opNorm y) (inv_nonneg.mpr ha_pos.le)
        _ = (‖a‖⁻¹ * ‖(e₀ : Y →L[𝕜] M)‖) * ‖y‖ := by ring
        _ ≤ 1 * ‖y‖ := mul_le_mul_of_nonneg_right ((inv_mul_le_one₀ ha_pos).mpr ha.le)
            (norm_nonneg y)
        _ = ‖y‖ := one_mul _
    have hpos : 0 < (‖(e.symm : M →L[𝕜] Y)‖)⁻¹ := inv_pos.mpr (symm_norm_pos_of_nontrivial e)
    have hle : (‖(e.symm : M →L[𝕜] Y)‖)⁻¹ ≤ isoEmbedMeasure 𝕜 Y X :=
      le_csSup ⟨1, fun _ h ↦ isoEmbedSet_le_one h⟩ ⟨M, e, he1, rfl⟩
    linarith
  · intro hemp
    have hempty : { r : ℝ | ∃ (M : Submodule 𝕜 X) (e : Y ≃L[𝕜] M),
        ‖M.subtypeL.comp (e : Y →L[𝕜] M)‖ ≤ 1 ∧ r = (‖(e.symm : M →L[𝕜] Y)‖)⁻¹ } = ∅ := by
      ext r; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_exists]
      exact fun M e _ ↦ (hemp M).false e
    rw [isoEmbedMeasure_def, hempty, Real.sSup_empty]

/-- For a nontrivial Banach space `Y`, `isoEmbedMeasure 𝕜 Y X = 0` iff no closed subspace of `X`
is continuously linearly isomorphic to `Y`. -/
theorem isoEmbedMeasure_eq_zero_iff_forall_isClosed_isEmpty [CompleteSpace Y] [Nontrivial Y] :
    isoEmbedMeasure 𝕜 Y X = 0 ↔
      ∀ M : Submodule 𝕜 X, IsClosed (M : Set X) → IsEmpty (M ≃L[𝕜] Y) := by
  constructor
  · intro h0 M _
    exact ⟨fun e ↦ ((isoEmbedMeasure_eq_zero_iff_forall_isEmpty.mp h0) M).false e.symm⟩
  · intro hall
    have hempty : { r : ℝ | ∃ M : Submodule 𝕜 X, IsClosed (M : Set X) ∧
        ∃ e : Y ≃L[𝕜] M, ‖M.subtypeL.comp (e : Y →L[𝕜] M)‖ ≤ 1 ∧
          r = (‖(e.symm : M →L[𝕜] Y)‖)⁻¹ } = ∅ := by
      ext r; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_exists, not_and]
      exact fun M hM e _ ↦ False.elim ((hall M hM).false e.symm)
    rw [isoEmbedMeasure_eq_sSup_isClosed, hempty, Real.sSup_empty]

private lemma forall_isClosed_isEmpty_of_continuousLinearEquiv {X₁ X₂ : Type*}
    [NormedAddCommGroup X₁] [NormedSpace 𝕜 X₁] [NormedAddCommGroup X₂] [NormedSpace 𝕜 X₂]
    (e : X₁ ≃L[𝕜] X₂)
    (h : ∀ N : Submodule 𝕜 X₂, IsClosed (N : Set X₂) → IsEmpty (N ≃L[𝕜] Y)) :
    ∀ M : Submodule 𝕜 X₁, IsClosed (M : Set X₁) → IsEmpty (M ≃L[𝕜] Y) := by
  intro M hM
  let N : Submodule 𝕜 X₂ := M.map e.toLinearEquiv.toLinearMap
  have hN_closed : IsClosed (N : Set X₂) := e.toHomeomorph.isClosed_image.mpr hM
  let f : M →L[𝕜] N := (e.toContinuousLinearMap.comp M.subtypeL).codRestrict N fun m ↦ ⟨m, m.2, rfl⟩
  let g : N →L[𝕜] M := (e.symm.toContinuousLinearMap.comp N.subtypeL).codRestrict M fun n ↦ by
    rcases n with ⟨_, m, hm, rfl⟩; change e.symm (e m) ∈ M; rw [e.symm_apply_apply]; exact hm
  let eM : M ≃L[𝕜] N := ContinuousLinearEquiv.equivOfInverse f g
    (fun m ↦ by ext; exact e.symm_apply_apply (m : X₁))
    (fun n ↦ by ext; exact e.apply_symm_apply (n : X₂))
  exact ⟨fun φ ↦ (h N hN_closed).false (eM.symm.trans φ)⟩

/-- Invariance of the absence of closed subspaces isomorphic to `Y` under a continuous linear
equivalence `e : X₁ ≃L[𝕜] X₂`. -/
theorem forall_isClosed_isEmpty_equiv_iff {X₁ X₂ : Type*}
    [NormedAddCommGroup X₁] [NormedSpace 𝕜 X₁] [NormedAddCommGroup X₂] [NormedSpace 𝕜 X₂]
    (e : X₁ ≃L[𝕜] X₂) :
    (∀ M : Submodule 𝕜 X₁, IsClosed (M : Set X₁) → IsEmpty (M ≃L[𝕜] Y)) ↔
      (∀ N : Submodule 𝕜 X₂, IsClosed (N : Set X₂) → IsEmpty (N ≃L[𝕜] Y)) :=
  ⟨forall_isClosed_isEmpty_of_continuousLinearEquiv e.symm,
    forall_isClosed_isEmpty_of_continuousLinearEquiv e⟩

private def equivRangeOfOpBounds (T : Y →L[𝕜] X) {c : ℝ} (hc : 0 < c)
    (hlow : ∀ y : Y, c * ‖y‖ ≤ ‖T y‖) : Y ≃L[𝕜] LinearMap.range T.toLinearMap := by
  let M : Submodule 𝕜 X := LinearMap.range T.toLinearMap
  have hT_inj : Function.Injective T.toLinearMap := by
    intro y₁ y₂ (h12 : T y₁ = T y₂)
    have hsub : T (y₁ - y₂) = 0 := by rw [map_sub, sub_eq_zero.mpr h12]
    have h0 : c * ‖y₁ - y₂‖ ≤ 0 := by simpa only [hsub, norm_zero] using hlow (y₁ - y₂)
    exact sub_eq_zero.mp (norm_le_zero_iff.mp (nonpos_of_mul_nonpos_right h0 hc))
  let e_lin : Y ≃ₗ[𝕜] M := LinearEquiv.ofInjective T.toLinearMap hT_inj
  let f : Y →L[𝕜] M := T.codRestrict M fun y ↦ ⟨y, rfl⟩
  let g : M →L[𝕜] Y := e_lin.symm.toLinearMap.mkContinuous c⁻¹ fun m ↦ by
    have hm : T (e_lin.symm m) = (m : X) := congrArg Subtype.val (e_lin.apply_symm_apply m)
    have h1 := hlow (e_lin.symm m); rw [hm] at h1; rw [LinearEquiv.coe_coe]
    exact (le_inv_mul_iff₀ hc).mpr h1
  exact ContinuousLinearEquiv.equivOfInverse f g e_lin.left_inv e_lin.right_inv

private lemma norm_symm_equivRangeOfOpBounds_le (T : Y →L[𝕜] X) {c : ℝ} (hc : 0 < c)
    (hlow : ∀ y : Y, c * ‖y‖ ≤ ‖T y‖) :
    ‖((equivRangeOfOpBounds T hc hlow).symm : LinearMap.range T.toLinearMap →L[𝕜] Y)‖ ≤ c⁻¹ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (inv_nonneg.mpr hc.le) fun m ↦ ?_
  set e := equivRangeOfOpBounds T hc hlow
  have hm : T (e.symm m) = (m : X) := congrArg Subtype.val (e.apply_symm_apply m)
  have h1 := hlow (e.symm m); rw [hm] at h1; rw [ContinuousLinearEquiv.coe_coe]
  exact (le_inv_mul_iff₀ hc).mpr h1

/-- **Operator Lower-Bound Criterion for `α_Y(X)`**: if `T : Y →L[𝕜] X` satisfies `‖T‖ ≤ 1` and
`∀ y, c * ‖y‖ ≤ ‖T y‖` with `0 < c` on nontrivial `Y`, then `c ≤ isoEmbedMeasure 𝕜 Y X`. -/
theorem le_isoEmbedMeasure_of_op_bounds [Nontrivial Y] (T : Y →L[𝕜] X) (hT1 : ‖T‖ ≤ 1)
    {c : ℝ} (hc : 0 < c) (hlow : ∀ y : Y, c * ‖y‖ ≤ ‖T y‖) :
    c ≤ isoEmbedMeasure 𝕜 Y X := by
  let M : Submodule 𝕜 X := LinearMap.range T.toLinearMap
  let e : Y ≃L[𝕜] M := equivRangeOfOpBounds T hc hlow
  have he1 : ‖M.subtypeL.comp (e : Y →L[𝕜] M)‖ ≤ 1 := by
    have hcomp : M.subtypeL.comp (e : Y →L[𝕜] M) = T := by ext y; rfl
    rwa [hcomp]
  have hcinv : c ≤ (‖(e.symm : M →L[𝕜] Y)‖)⁻¹ := by
    rw [← inv_inv c]
    exact inv_anti₀ (symm_norm_pos_of_nontrivial e) (norm_symm_equivRangeOfOpBounds_le T hc hlow)
  exact hcinv.trans (le_csSup ⟨1, fun _ h ↦ isoEmbedSet_le_one h⟩ ⟨M, e, he1, rfl⟩)

/-- **Operator Witness for `c < α_Y(X)`**: if `0 < c < isoEmbedMeasure 𝕜 Y X` and `Y` is
nontrivial, then there exists `T : Y →L[𝕜] X` with `‖T‖ ≤ 1` and `∀ y, c * ‖y‖ ≤ ‖T y‖`. -/
theorem exists_op_bounds_of_lt_isoEmbedMeasure [Nontrivial Y] {c : ℝ} (hc0 : 0 < c)
    (hlt : c < isoEmbedMeasure 𝕜 Y X) :
    ∃ T : Y →L[𝕜] X, ‖T‖ ≤ 1 ∧ ∀ y : Y, c * ‖y‖ ≤ ‖T y‖ := by
  set S : Set ℝ := { r : ℝ | ∃ (M : Submodule 𝕜 X) (e : Y ≃L[𝕜] M),
    ‖M.subtypeL.comp (e : Y →L[𝕜] M)‖ ≤ 1 ∧ r = (‖(e.symm : M →L[𝕜] Y)‖)⁻¹ }
  have hSne : S.Nonempty := by
    by_contra hemp; have hlt' : c < sSup S := hlt
    rw [Set.not_nonempty_iff_eq_empty.mp hemp, Real.sSup_empty] at hlt'; linarith
  obtain ⟨r, ⟨M, e, he1, rfl⟩, hcr⟩ :=
    (lt_csSup_iff ⟨1, fun _ h ↦ isoEmbedSet_le_one h⟩ hSne).mp hlt
  have hmul_le : c * ‖(e.symm : M →L[𝕜] Y)‖ ≤ 1 :=
    ((lt_div_iff₀ (symm_norm_pos_of_nontrivial e)).mp (by simpa only [one_div] using hcr)).le
  refine ⟨M.subtypeL.comp (e : Y →L[𝕜] M), he1, fun y ↦ ?_⟩
  have hy : ‖y‖ ≤ ‖(e.symm : M →L[𝕜] Y)‖ * ‖(M.subtypeL.comp (e : Y →L[𝕜] M)) y‖ := by
    have h := (e.symm : M →L[𝕜] Y).le_opNorm (e y)
    rw [ContinuousLinearEquiv.coe_coe, e.symm_apply_apply] at h
    simpa only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
      Submodule.subtypeL_apply, Submodule.norm_coe] using h
  calc c * ‖y‖ ≤ c * (‖(e.symm : M →L[𝕜] Y)‖ * ‖(M.subtypeL.comp (e : Y →L[𝕜] M)) y‖) :=
        mul_le_mul_of_nonneg_left hy hc0.le
    _ = (c * ‖(e.symm : M →L[𝕜] Y)‖) * ‖(M.subtypeL.comp (e : Y →L[𝕜] M)) y‖ := by ring
    _ ≤ 1 * ‖(M.subtypeL.comp (e : Y →L[𝕜] M)) y‖ :=
        mul_le_mul_of_nonneg_right hmul_le (norm_nonneg _)
    _ = ‖(M.subtypeL.comp (e : Y →L[𝕜] M)) y‖ := one_mul _

end General

section RCLike

variable {𝕜 Y X : Type*} [RCLike 𝕜]
  [NormedAddCommGroup Y] [NormedSpace 𝕜 Y] [NormedAddCommGroup X] [NormedSpace 𝕜 X]

/-- Over `ℝ` or `ℂ`, `β_Y(X) ≤ α_Y(X)`. -/
theorem complEmbedMeasure_le_isoEmbedMeasure :
    complEmbedMeasure 𝕜 Y X ≤ isoEmbedMeasure 𝕜 Y X := by
  refine Real.sSup_le (fun r hr ↦ ?_) isoEmbedMeasure_nonneg
  rcases hr with ⟨A, B, hAB, rfl⟩
  rcases subsingleton_or_nontrivial Y with _ | _
  · have hA : A = 0 := Subsingleton.elim _ _; simp [hA, isoEmbedMeasure_nonneg]
  · have hid : 1 ≤ ‖A‖ * ‖B‖ := one_le_mul_norm_of_comp_eq_id hAB
    have hB_pos : 0 < ‖B‖ := by
      by_contra hle; have hB0 := le_antisymm (not_lt.mp hle) (norm_nonneg B)
      linarith [mul_zero ‖A‖, hB0 ▸ hid]
    have hA_pos : 0 < ‖A‖ := by
      by_contra hle; have hA0 := le_antisymm (not_lt.mp hle) (norm_nonneg A)
      linarith [zero_mul ‖B‖, hA0 ▸ hid]
    let B' : Y →L[𝕜] X := ((‖B‖ : 𝕜))⁻¹ • B
    have hB'1 : ‖B'‖ ≤ 1 := by
      rw [norm_smul, norm_inv, RCLike.norm_ofReal, abs_of_pos hB_pos, inv_mul_cancel₀ hB_pos.ne']
    have hlow (y : Y) : (‖A‖ * ‖B‖)⁻¹ * ‖y‖ ≤ ‖B' y‖ := by
      have hy : ‖y‖ = ‖A (B y)‖ := by
        have h := DFunLike.congr_fun hAB y
        simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at h; rw [h]
      have hBy : B y = (‖B‖ : 𝕜) • B' y := by
        dsimp only [B']
        rw [smul_apply, smul_smul, mul_inv_cancel₀ (RCLike.ofReal_ne_zero.mpr hB_pos.ne'), one_smul]
      have h1 : ‖y‖ ≤ ‖A‖ * ‖B‖ * ‖B' y‖ := by
        rw [hy, hBy, map_smul, norm_smul, RCLike.norm_ofReal, abs_of_pos hB_pos]
        exact (mul_le_mul_of_nonneg_left (A.le_opNorm (B' y)) hB_pos.le).trans_eq (by ring)
      exact (inv_mul_le_iff₀ (mul_pos hA_pos hB_pos)).mpr h1
    exact le_isoEmbedMeasure_of_op_bounds B' hB'1 (inv_pos.mpr (mul_pos hA_pos hB_pos)) hlow

end RCLike

section RealDuality

variable {Y X : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- Adjoint duality monotonicity `β_Y(X) ≤ β_{Y*}(X*)` for real normed spaces. -/
theorem complEmbedMeasure_le_strongDual :
    complEmbedMeasure ℝ Y X ≤ complEmbedMeasure ℝ (StrongDual ℝ Y) (StrongDual ℝ X) := by
  refine Real.sSup_le (fun r hr ↦ ?_) complEmbedMeasure_nonneg
  rcases hr with ⟨A, B, hAB, rfl⟩
  rcases subsingleton_or_nontrivial Y with _ | _
  · have hA : A = 0 := Subsingleton.elim _ _; simp [hA, complEmbedMeasure_nonneg]
  · obtain ⟨y₀, hy₀⟩ := exists_ne (0 : Y)
    obtain ⟨g₀, hg₀_norm, -⟩ := exists_dual_vector ℝ y₀ (norm_ne_zero_iff.mpr hy₀)
    have : Nontrivial (StrongDual ℝ Y) := ⟨⟨g₀, 0, fun h ↦ by simp [h] at hg₀_norm⟩⟩
    let A' : StrongDual ℝ X →L[ℝ] StrongDual ℝ Y := ContinuousLinearMap.precomp ℝ B
    let B' : StrongDual ℝ Y →L[ℝ] StrongDual ℝ X := ContinuousLinearMap.precomp ℝ A
    have hA'B' : A'.comp B' = ContinuousLinearMap.id ℝ (StrongDual ℝ Y) := by
      ext g y; have hy := DFunLike.congr_fun hAB y
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at hy
      simp [A', B', hy]
    have hA'_le : ‖A'‖ ≤ ‖B‖ := ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg B) fun f ↦
      (f.opNorm_comp_le B).trans_eq (mul_comm _ _)
    have hB'_le : ‖B'‖ ≤ ‖A‖ := ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg A) fun g ↦
      (g.opNorm_comp_le A).trans_eq (mul_comm _ _)
    have hprod_le : ‖A'‖ * ‖B'‖ ≤ ‖A‖ * ‖B‖ :=
      (mul_le_mul hA'_le hB'_le (norm_nonneg _) (norm_nonneg _)).trans_eq (mul_comm _ _)
    exact (inv_anti₀ (zero_lt_one.trans_le (one_le_mul_norm_of_comp_eq_id hA'B')) hprod_le).trans
      (le_csSup ⟨1, fun _ h ↦ complEmbedSet_le_one h⟩ ⟨A', B', hA'B', rfl⟩)

/-- Dual comparison `β_{Y*}(X*) ≤ α_{Y*}(X*)` on strong duals of real normed spaces. -/
theorem complEmbedMeasure_strongDual_le_isoEmbedMeasure :
    complEmbedMeasure ℝ (StrongDual ℝ Y) (StrongDual ℝ X) ≤
      isoEmbedMeasure ℝ (StrongDual ℝ Y) (StrongDual ℝ X) :=
  complEmbedMeasure_le_isoEmbedMeasure

/-- Combined dual embedding chain `β_Y(X) ≤ β_{Y*}(X*) ∧ β_{Y*}(X*) ≤ α_{Y*}(X*)`. -/
theorem complEmbedMeasure_le_strongDual_chain :
    complEmbedMeasure ℝ Y X ≤ complEmbedMeasure ℝ (StrongDual ℝ Y) (StrongDual ℝ X) ∧
      complEmbedMeasure ℝ (StrongDual ℝ Y) (StrongDual ℝ X) ≤
        isoEmbedMeasure ℝ (StrongDual ℝ Y) (StrongDual ℝ X) :=
  ⟨complEmbedMeasure_le_strongDual, complEmbedMeasure_strongDual_le_isoEmbedMeasure⟩

end RealDuality

section SeparableZeroAtInfty

/-- The real sequence space `ℓ_1` (`lp (fun _ : ℕ ↦ ℝ) 1`) is nontrivial. -/
theorem nontrivial_lp_one_real : Nontrivial (lp (fun _ : ℕ ↦ ℝ) 1) :=
  ⟨⟨lp.single 1 0 (1 : ℝ), 0, fun h ↦ by
    have := congrArg (fun u : lp (fun _ : ℕ ↦ ℝ) 1 ↦ u 0) h; simp at this⟩⟩

/-- The real sequence space `c_0` (`C₀(ℕ, ℝ)`) is nontrivial. -/
theorem nontrivial_c0_real : Nontrivial C₀(ℕ, ℝ) :=
  ⟨⟨ZeroAtInftyContinuousMap.single 0 (1 : ℝ), 0, by simp⟩⟩

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [TopologicalSpace.SeparableSpace X]

/-- **Quantitative Sobczyk Equality (`α_{c_0}(X) = β_{c_0}(X)`)**: for any separable real normed
space `X`, the isomorphic and complemented embedding moduli of `C₀(ℕ, ℝ)` into `X` coincide. -/
theorem isoEmbedMeasure_zeroAtInfty_eq_complEmbedMeasure :
    isoEmbedMeasure ℝ C₀(ℕ, ℝ) X = complEmbedMeasure ℝ C₀(ℕ, ℝ) X := by
  refine le_antisymm ?_ complEmbedMeasure_le_isoEmbedMeasure
  refine le_of_forall_pos_lt_add fun ε hε ↦ ?_
  by_cases hpos : isoEmbedMeasure ℝ C₀(ℕ, ℝ) X < ε
  · linarith [complEmbedMeasure_nonneg (𝕜 := ℝ) (Y := C₀(ℕ, ℝ)) (X := X)]
  push Not at hpos
  set c : ℝ := isoEmbedMeasure ℝ C₀(ℕ, ℝ) X - ε / 2
  have hc0 : 0 < c := by dsimp only [c]; linarith
  have hlt : c < isoEmbedMeasure ℝ C₀(ℕ, ℝ) X := by dsimp only [c]; linarith
  have : Nontrivial C₀(ℕ, ℝ) := nontrivial_c0_real
  obtain ⟨T, hT1, hlow⟩ := exists_op_bounds_of_lt_isoEmbedMeasure hc0 hlt
  let M : Submodule ℝ X := LinearMap.range T.toLinearMap
  let e : C₀(ℕ, ℝ) ≃L[ℝ] M := equivRangeOfOpBounds T hc0 hlow
  let invM : M →L[ℝ] C₀(ℕ, ℝ) := (e.symm : M →L[ℝ] C₀(ℕ, ℝ))
  have hinvM_norm : ‖invM‖ ≤ c⁻¹ := norm_symm_equivRangeOfOpBounds_le T hc0 hlow
  let φ : ℕ → StrongDual ℝ M := fun n ↦ (ZeroAtInftyContinuousMap.evalCLM ℝ n).comp invM
  have hφ_norm (n : ℕ) : ‖φ n‖ ≤ c⁻¹ := by
    refine ContinuousLinearMap.opNorm_le_bound _ (inv_nonneg.mpr hc0.le) fun m ↦ ?_
    calc ‖φ n m‖ = ‖invM m n‖ := by
          dsimp only [φ]
          rw [ContinuousLinearMap.comp_apply, ZeroAtInftyContinuousMap.evalCLM_apply]
      _ ≤ ‖invM m‖ := ZeroAtInftyContinuousMap.norm_coe_le_norm (invM m) n
      _ ≤ ‖invM‖ * ‖m‖ := invM.le_opNorm m
      _ ≤ c⁻¹ * ‖m‖ := mul_le_mul_of_nonneg_right hinvM_norm (norm_nonneg m)
  choose f hf_ext hf_norm using fun n ↦ exists_extension_norm_eq M (φ n)
  have hf_le (n : ℕ) : ‖f n‖ ≤ c⁻¹ := (hf_norm n).le.trans (hφ_norm n)
  have hf_T (n : ℕ) (z : C₀(ℕ, ℝ)) : f n (T z) = z n := by
    have hm : (⟨T z, ⟨z, rfl⟩⟩ : M) = e z := rfl
    simpa [φ, invM, hm] using hf_ext n ⟨T z, ⟨z, rfl⟩⟩
  have hmem_ball (n : ℕ) :
      StrongDual.toWeakDual (f n) ∈ WeakDual.toStrongDual ⁻¹' Metric.closedBall 0 c⁻¹ := by
    simpa only [Set.mem_preimage, Metric.mem_closedBall, dist_zero_right,
      StrongDual.toStrongDual_toWeakDual] using hf_le n
  obtain ⟨f_lim, -, k, hk_mono, hk_tend⟩ :=
    (WeakDual.isSeqCompact_closedBall ℝ X (0 : StrongDual ℝ X) c⁻¹) hmem_ball
  let g : ℕ → StrongDual ℝ X := fun n ↦ (2 : ℝ)⁻¹ • (f (k (2 * n)) - f (k (2 * n + 1)))
  have hg_norm (n : ℕ) : ‖g n‖ ≤ c⁻¹ := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 2⁻¹)]
    have hsub := (norm_sub_le (f (k (2 * n))) (f (k (2 * n + 1)))).trans
      (add_le_add (hf_le (k (2 * n))) (hf_le (k (2 * n + 1))))
    linarith
  have hg_null (x : X) : Tendsto (fun n ↦ g n x) cofinite (𝓝 0) := by
    rw [Nat.cofinite_eq_atTop]
    have hev : Tendsto (fun n ↦ f (k n) x) atTop (𝓝 (f_lim x)) :=
      ((WeakDual.eval_continuous x).tendsto f_lim).comp hk_tend
    have h_even : StrictMono (fun n : ℕ ↦ 2 * n) := fun a b hab ↦ by dsimp only; omega
    have h_odd : StrictMono (fun n : ℕ ↦ 2 * n + 1) := fun a b hab ↦ by dsimp only; omega
    simpa [g, sub_self] using
      ((hev.comp h_even.tendsto_atTop).sub (hev.comp h_odd.tendsto_atTop)).const_smul (2 : ℝ)⁻¹
  let A_lin : X →ₗ[ℝ] C₀(ℕ, ℝ) :=
    { toFun := fun x ↦ ZeroAtInftyContinuousMap.mkOfDiscrete (fun n ↦ g n x) (hg_null x)
      map_add' := fun x y ↦ by ext n; simp
      map_smul' := fun r x ↦ by ext n; simp }
  let A : X →L[ℝ] C₀(ℕ, ℝ) := A_lin.mkContinuous c⁻¹ fun x ↦
    (ZeroAtInftyContinuousMap.norm_le (mul_nonneg (inv_nonneg.mpr hc0.le) (norm_nonneg x))).2
      fun n ↦ by
        simp only [A_lin, LinearMap.coe_mk, AddHom.coe_mk,
          ZeroAtInftyContinuousMap.coe_mkOfDiscrete]
        exact ((g n).le_opNorm x).trans (mul_le_mul_of_nonneg_right (hg_norm n) (norm_nonneg x))
  have hA_norm : ‖A‖ ≤ c⁻¹ := A_lin.mkContinuous_norm_le (inv_nonneg.mpr hc0.le) _
  classical
  let dFun : C₀(ℕ, ℝ) → ℕ → ℝ := fun z m ↦
    if h : m ∈ Set.range k then
      if (Classical.choose h) % 2 = 0 then z ((Classical.choose h) / 2)
      else -z ((Classical.choose h) / 2)
    else 0
  have hdFun_k (z : C₀(ℕ, ℝ)) (j : ℕ) :
      dFun z (k j) = if j % 2 = 0 then z (j / 2) else -z (j / 2) := by
    have hj : k j ∈ Set.range k := ⟨j, rfl⟩
    simp only [dFun, hj, ↓reduceDIte, hk_mono.injective (Classical.choose_spec hj)]
  have hdFun_null (z : C₀(ℕ, ℝ)) : Tendsto (dFun z) cofinite (𝓝 0) := by
    rw [Nat.cofinite_eq_atTop, Metric.tendsto_atTop]
    intro δ hδ
    have hz : Tendsto (⇑z) atTop (𝓝 0) := by
      simpa only [Nat.cofinite_eq_atTop] using z.tendsto_cofinite
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hz δ hδ
    refine ⟨k (2 * N), fun m hm ↦ ?_⟩
    by_cases h : m ∈ Set.range k
    · set j : ℕ := Classical.choose h
      have hkj : k j = m := Classical.choose_spec h
      have hjN : 2 * N ≤ j := hk_mono.le_iff_le.mp (hkj ▸ hm)
      have hz_lt : dist (z (j / 2)) 0 < δ := hN (j / 2) (by omega)
      rw [← hkj, hdFun_k]; by_cases hmod : j % 2 = 0 <;> simpa [hmod, Real.dist_eq] using hz_lt
    · simp only [dFun, h, ↓reduceDIte, dist_self, hδ]
  let D_lin : C₀(ℕ, ℝ) →ₗ[ℝ] C₀(ℕ, ℝ) :=
    { toFun := fun z ↦ ZeroAtInftyContinuousMap.mkOfDiscrete (dFun z) (hdFun_null z)
      map_add' := fun z₁ z₂ ↦ by
        ext m; simp only [add_apply, ZeroAtInftyContinuousMap.coe_mkOfDiscrete]
        by_cases h : m ∈ Set.range k
        · simp only [dFun, h, ↓reduceDIte, add_apply]
          by_cases hmod : (Classical.choose h) % 2 = 0
          · simp [hmod]
          · simp [hmod]; ring
        · simp only [dFun, h, ↓reduceDIte, add_zero]
      map_smul' := fun r z ↦ by
        ext m; simp only [RingHom.id_apply, smul_apply,
          ZeroAtInftyContinuousMap.coe_mkOfDiscrete, smul_eq_mul]
        by_cases h : m ∈ Set.range k
        · simp only [dFun, h, ↓reduceDIte, smul_apply, smul_eq_mul]
          by_cases hmod : (Classical.choose h) % 2 = 0 <;> simp [hmod, mul_neg]
        · simp only [dFun, h, ↓reduceDIte, mul_zero] }
  let D : C₀(ℕ, ℝ) →L[ℝ] C₀(ℕ, ℝ) := D_lin.mkContinuous 1 fun z ↦
    (ZeroAtInftyContinuousMap.norm_le (by positivity)).2 fun m ↦ by
      rw [one_mul]; simp only [D_lin, LinearMap.coe_mk, AddHom.coe_mk,
        ZeroAtInftyContinuousMap.coe_mkOfDiscrete]
      by_cases h : m ∈ Set.range k
      · simp only [dFun, h, ↓reduceDIte]
        by_cases hmod : (Classical.choose h) % 2 = 0 <;>
          simpa [hmod] using ZeroAtInftyContinuousMap.norm_coe_le_norm z ((Classical.choose h) / 2)
      · simp only [dFun, h, ↓reduceDIte, norm_zero, norm_nonneg]
  let B : C₀(ℕ, ℝ) →L[ℝ] X := T.comp D
  have hB_norm : ‖B‖ ≤ 1 :=
    (T.opNorm_comp_le D).trans
      ((mul_le_mul hT1 (D_lin.mkContinuous_norm_le zero_le_one _)
        (norm_nonneg _) zero_le_one).trans_eq
        (one_mul 1))
  have hAB : A.comp B = ContinuousLinearMap.id ℝ C₀(ℕ, ℝ) := by
    ext z n
    simp only [A, B, A_lin, ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply,
      LinearMap.mkContinuous_apply, LinearMap.coe_mk, AddHom.coe_mk,
      ZeroAtInftyContinuousMap.coe_mkOfDiscrete]
    have hDz (m : ℕ) : (D z) m = dFun z m := by
      simp only [D, D_lin, LinearMap.mkContinuous_apply, LinearMap.coe_mk, AddHom.coe_mk,
        ZeroAtInftyContinuousMap.coe_mkOfDiscrete]
    have heven : (D z) (k (2 * n)) = z n := by rw [hDz, hdFun_k]; simp [Nat.mul_mod_right]
    have hodd : (D z) (k (2 * n + 1)) = -z n := by
      rw [hDz, hdFun_k]
      have h2 : (2 * n + 1) / 2 = n := by omega
      simp [h2]
    simp only [g, smul_apply, sub_apply, hf_T, heven, hodd, smul_eq_mul]; ring
  have hprod_le : ‖A‖ * ‖B‖ ≤ c⁻¹ :=
    (mul_le_mul hA_norm hB_norm (norm_nonneg _) (inv_nonneg.mpr hc0.le)).trans_eq (mul_one _)
  have hc_le : c ≤ complEmbedMeasure ℝ C₀(ℕ, ℝ) X := by
    have hinv : c ≤ (‖A‖ * ‖B‖)⁻¹ := by
      rw [← inv_inv c]
      exact inv_anti₀ (zero_lt_one.trans_le (one_le_mul_norm_of_comp_eq_id hAB)) hprod_le
    exact hinv.trans (le_csSup ⟨1, fun _ h ↦ complEmbedSet_le_one h⟩ ⟨A, B, hAB, rfl⟩)
  dsimp only [c] at hc_le; linarith

end SeparableZeroAtInfty

end Papers.arxiv_2104_06497

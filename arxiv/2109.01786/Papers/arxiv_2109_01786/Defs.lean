module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A.Ya. Helemskii, T. Oikhberg, "Free and
   projective generalized multinormed spaces", arXiv:2109.01786 (v1),
   https://arxiv.org/abs/2109.01786v1, DOI: https://doi.org/10.1016/j.jmaa.2022.126660. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Normed.Module.Seminorm.Basic
public import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps
public import Mathlib.Analysis.RCLike.Basic
public import Mathlib.LinearAlgebra.TensorProduct.Basic

import Mathlib.Analysis.Normed.Module.HahnBanach

/-!
# Generalized Multinormed Spaces (`L`-spaces), `L`-Bounded Operators, and Projectivity

This module formalizes the core definitions and Section 1 results of Helemskii and Oikhberg
(*Free and projective generalized multinormed spaces*, arXiv:2109.01786v1).

## Main declarations

- `Papers.arxiv_2109_01786.LSpace`: an `L`-space structure on a `𝕜`-module `E` over a normed
  base space `L`, i.e., a definite seminorm (norm) `tensorNorm` on `L ⊗[𝕜] E` satisfying the
  `B(L)`-module contractibility property `tensorNorm (a · u) ≤ ‖a‖ * tensorNorm u`.
- `Papers.arxiv_2109_01786.LSpace.norm`, `Papers.arxiv_2109_01786.LSpace.tensorNorm_tmul`:
  the induced norm on `E` (when `[RCLike 𝕜]` and `[Nontrivial L]`) making `tensorNorm` a
  cross-norm.
- `Papers.arxiv_2109_01786.LSpace.subspace`: induced `L`-space structure on a submodule `F ≤ E`.
- `Papers.arxiv_2109_01786.IsLBounded`, `Papers.arxiv_2109_01786.lbNorm`,
  `Papers.arxiv_2109_01786.IsLContractive`, `Papers.arxiv_2109_01786.IsLIsometric`,
  `Papers.arxiv_2109_01786.IsLCoisometric`, `Papers.arxiv_2109_01786.IsLStrictlyCoisometric`:
  `L`-bounded, `L`-contractive, `L`-isometric, `L`-coisometric, and `L`-strictly coisometric
  linear operators.
- `Papers.arxiv_2109_01786.IsMetricallyProjective`,
  `Papers.arxiv_2109_01786.IsExtremelyProjective`: metric and extreme projectivity and their
  unit-ball characterizations.
- `Papers.arxiv_2109_01786.IsRetraction`, `Papers.arxiv_2109_01786.IsNearRetraction`,
  `Papers.arxiv_2109_01786.IsRetract`, `Papers.arxiv_2109_01786.IsNearRetract`,
  `Papers.arxiv_2109_01786.IsLDirectSummand`,
  `Papers.arxiv_2109_01786.IsAlmostLDirectSummand`: retracts, near-retracts, (`almost`)
  `L`-direct summands, and stability of projectivity.

## Source correspondence

- `\label{d:L norm}`: `LSpace`.
- `\label{r:normed}`: `LSpace.norm`, `LSpace.norm_eq_tensorNorm`, `LSpace.tensorNorm_tmul`,
  `LSpace.toNormedAddCommGroup`, `LSpace.toNormedSpace`.
- Section 1 subspace & `\label{d:L space}`: `LSpace.subspace`, `lTensorMap`, `IsLBounded`,
  `lbNorm`, `IsLContractive`, `IsLIsometric`, `IsLCoisometric`, `IsLStrictlyCoisometric`.
- `\label{d:projectivity}` & `\label{p:characterization of projectivity}`:
  `IsMetricallyProjective`, `IsExtremelyProjective`, `isMetricallyProjective_iff`,
  `isExtremelyProjective_iff`.
- `\label{d:retraction}`, `\label{p:retract of projective}`, and Remark 1.8:
  `IsRetraction`, `IsNearRetraction`, `IsRetract`, `IsNearRetract`, `IsLDirectSummand`,
  `IsAlmostLDirectSummand`, `isRetract_iff_isLDirectSummand`,
  `isAlmostLDirectSummand_iff`, `IsNearRetract.isAlmostLDirectSummand`,
  `IsRetract.isMetricallyProjective`, `IsNearRetract.isExtremelyProjective`,
  `IsAlmostLDirectSummand.isExtremelyProjective`.

## Formalization Notes

None in this section.
-/

public section

noncomputable section

open scoped TensorProduct

namespace Papers.arxiv_2109_01786

section LSpaceDef

variable (𝕜 : Type*) (L : Type*) (E : Type*)
  [NontriviallyNormedField 𝕜] [NormedAddCommGroup L] [NormedSpace 𝕜 L]
  [AddCommGroup E] [Module 𝕜 E]

/-- An **`L`-space structure** on a `𝕜`-vector space `E` over a normed base space `L`: a norm on
`L ⊗[𝕜] E` (encoded as a positive-definite `Seminorm 𝕜`) making `L ⊗[𝕜] E` a contractive left
`B(L)`-module under `a · (ξ ⊗ x) = a ξ ⊗ x`. -/
@[ext]
structure LSpace where
  /-- The `L`-norm on `L ⊗[𝕜] E`. -/
  tensorNorm : Seminorm 𝕜 (L ⊗[𝕜] E)
  /-- Positive-definiteness of `tensorNorm`: only `0` has `tensorNorm 0`. -/
  eq_zero_of_tensorNorm_eq_zero : ∀ {u : L ⊗[𝕜] E}, tensorNorm u = 0 → u = 0
  /-- Contractibility property: `tensorNorm (a · u) ≤ ‖a‖ * tensorNorm u` for all `a : L →L[𝕜] L`.
  -/
  tensorNorm_rTensor_le : ∀ (a : L →L[𝕜] L) (u : L ⊗[𝕜] E),
    tensorNorm (LinearMap.rTensor E a.toLinearMap u) ≤ ‖a‖ * tensorNorm u

end LSpaceDef

namespace LSpace

section BasicAPI

variable {𝕜 L E : Type*}
  [NontriviallyNormedField 𝕜] [NormedAddCommGroup L] [NormedSpace 𝕜 L]
  [AddCommGroup E] [Module 𝕜 E] (S : LSpace 𝕜 L E)

/-- Nonnegativity of `S.tensorNorm`. -/
theorem tensorNorm_nonneg (u : L ⊗[𝕜] E) : 0 ≤ S.tensorNorm u :=
  apply_nonneg S.tensorNorm u

/-- Vanishing of `S.tensorNorm u` is equivalent to `u = 0`. -/
@[simp]
theorem tensorNorm_eq_zero_iff {u : L ⊗[𝕜] E} : S.tensorNorm u = 0 ↔ u = 0 :=
  ⟨S.eq_zero_of_tensorNorm_eq_zero, fun h ↦ by subst h; exact map_zero S.tensorNorm⟩

/-- Positivity of `S.tensorNorm u` for nonzero tensors `u`. -/
theorem tensorNorm_pos {u : L ⊗[𝕜] E} (hu : u ≠ 0) : 0 < S.tensorNorm u :=
  lt_of_le_of_ne (S.tensorNorm_nonneg u) (Ne.symm (mt S.tensorNorm_eq_zero_iff.mp hu))

/-- Scaling property of `S.tensorNorm`. -/
@[simp]
theorem tensorNorm_smul (c : 𝕜) (u : L ⊗[𝕜] E) : S.tensorNorm (c • u) = ‖c‖ * S.tensorNorm u :=
  map_smul_eq_mul S.tensorNorm c u

/-- Triangle inequality for `S.tensorNorm`. -/
theorem tensorNorm_add_le (u v : L ⊗[𝕜] E) :
    S.tensorNorm (u + v) ≤ S.tensorNorm u + S.tensorNorm v :=
  map_add_le_add S.tensorNorm u v

/-- Symmetry of `S.tensorNorm` under negation. -/
theorem tensorNorm_neg (u : L ⊗[𝕜] E) : S.tensorNorm (-u) = S.tensorNorm u :=
  map_neg_eq_map S.tensorNorm u

/-- Closed unit ball of `L ⊗[𝕜] E` with respect to `S.tensorNorm`. -/
def closedUnitBall : Set (L ⊗[𝕜] E) :=
  {u | S.tensorNorm u ≤ 1}

/-- Definitional equality for `S.closedUnitBall`. -/
theorem closedUnitBall_def : S.closedUnitBall = {u | S.tensorNorm u ≤ 1} := by
  unfold closedUnitBall; rfl

/-- Membership in `S.closedUnitBall`. -/
@[simp, grind =]
theorem mem_closedUnitBall_iff {u : L ⊗[𝕜] E} : u ∈ S.closedUnitBall ↔ S.tensorNorm u ≤ 1 := by
  rw [closedUnitBall_def]; rfl

/-- Open unit ball of `L ⊗[𝕜] E` with respect to `S.tensorNorm`. -/
def openUnitBall : Set (L ⊗[𝕜] E) :=
  {u | S.tensorNorm u < 1}

/-- Definitional equality for `S.openUnitBall`. -/
theorem openUnitBall_def : S.openUnitBall = {u | S.tensorNorm u < 1} := by
  unfold openUnitBall; rfl

/-- Membership in `S.openUnitBall`. -/
@[simp, grind =]
theorem mem_openUnitBall_iff {u : L ⊗[𝕜] E} : u ∈ S.openUnitBall ↔ S.tensorNorm u < 1 := by
  rw [openUnitBall_def]; rfl

/-- Zero lies in `S.closedUnitBall`. -/
theorem zero_mem_closedUnitBall : (0 : L ⊗[𝕜] E) ∈ S.closedUnitBall := by
  simp

/-- Zero lies in `S.openUnitBall`. -/
theorem zero_mem_openUnitBall : (0 : L ⊗[𝕜] E) ∈ S.openUnitBall := by
  simp

private lemma lTensor_subtype_injective (F : Submodule 𝕜 E) :
    Function.Injective (LinearMap.lTensor L F.subtype) := by
  obtain ⟨G, hFG⟩ := F.exists_isCompl
  let r : E →ₗ[𝕜] F := F.projectionOnto G hFG
  have hr : r.comp F.subtype = LinearMap.id := by
    ext x
    exact congrArg Subtype.val (Submodule.projectionOnto_apply_left hFG x)
  intro u v huv
  have h := congrArg (LinearMap.lTensor L r) huv
  simpa only [← LinearMap.comp_apply, ← LinearMap.lTensor_comp, hr, LinearMap.lTensor_id,
    LinearMap.id_apply] using h

/-- Every `L`-space structure on `E` induces an `L`-space structure on any submodule `F ≤ E` via
the canonical embedding `L ⊗[𝕜] F →ₗ[𝕜] L ⊗[𝕜] E`. -/
def subspace (F : Submodule 𝕜 E) : LSpace 𝕜 L F where
  tensorNorm := S.tensorNorm.comp (LinearMap.lTensor L F.subtype)
  eq_zero_of_tensorNorm_eq_zero {u} hu := by
    have h0 : LinearMap.lTensor L F.subtype u = 0 :=
      S.eq_zero_of_tensorNorm_eq_zero hu
    exact lTensor_subtype_injective (𝕜 := 𝕜) (L := L) F
      (h0.trans (map_zero (LinearMap.lTensor L F.subtype)).symm)
  tensorNorm_rTensor_le a u := by
    change S.tensorNorm (LinearMap.lTensor L F.subtype (LinearMap.rTensor F a.toLinearMap u)) ≤
      ‖a‖ * S.tensorNorm (LinearMap.lTensor L F.subtype u)
    have hcomm :
        LinearMap.lTensor L F.subtype (LinearMap.rTensor F a.toLinearMap u) =
          LinearMap.rTensor E a.toLinearMap (LinearMap.lTensor L F.subtype u) := by
      induction u using TensorProduct.inductionOn with
      | tmul ξ y => rfl
      | add u₁ u₂ h₁ h₂ => simp only [map_add, h₁, h₂]
    rw [hcomm]
    exact S.tensorNorm_rTensor_le a (LinearMap.lTensor L F.subtype u)

/-- The `tensorNorm` of `S.subspace F` evaluates `S.tensorNorm` on the embedded tensor. -/
@[simp]
theorem subspace_tensorNorm (F : Submodule 𝕜 E) (u : L ⊗[𝕜] F) :
    (S.subspace F).tensorNorm u = S.tensorNorm (LinearMap.lTensor L F.subtype u) := by
  unfold subspace; rfl

end BasicAPI

section UnitVec

variable {𝕜 : Type*} [RCLike 𝕜] (L : Type*)
  [NormedAddCommGroup L] [NormedSpace 𝕜 L] [Nontrivial L]

include 𝕜 in
private theorem exists_unit_vector : ∃ ξ : L, ‖ξ‖ = 1 := by
  obtain ⟨x, hx⟩ := exists_ne (0 : L)
  have hxnorm : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr hx
  refine ⟨(‖x‖⁻¹ : 𝕜) • x, ?_⟩
  rw [norm_smul, norm_inv, RCLike.norm_ofReal, abs_of_pos (norm_pos_iff.mpr hx),
    inv_mul_cancel₀ hxnorm]

include 𝕜 in
private noncomputable def unitVec : L :=
  (exists_unit_vector (𝕜 := 𝕜) L).choose

include 𝕜 in
private theorem norm_unitVec : ‖unitVec (𝕜 := 𝕜) L‖ = 1 :=
  (exists_unit_vector (𝕜 := 𝕜) L).choose_spec

end UnitVec

section InducedNorm

variable {𝕜 L E : Type*}
  [RCLike 𝕜] [NormedAddCommGroup L] [NormedSpace 𝕜 L] [Nontrivial L]
  [AddCommGroup E] [Module 𝕜 E] (S : LSpace 𝕜 L E)

omit [Nontrivial L] in
private theorem exists_norm_one_map {ξ η : L} (hξ : ‖ξ‖ = 1) (hη : ‖η‖ = 1) :
    ∃ a : L →L[𝕜] L, ‖a‖ ≤ 1 ∧ a ξ = η := by
  have hξ0 : ‖ξ‖ ≠ 0 := by rw [hξ]; exact one_ne_zero
  obtain ⟨f, hf_norm, hfξ⟩ := exists_dual_vector 𝕜 ξ hξ0
  rw [hξ, RCLike.ofReal_one] at hfξ
  let a : L →L[𝕜] L := f.smulRight η
  refine ⟨a, ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun z ↦ ?_, ?_⟩
  · calc ‖a z‖ = ‖f z • η‖ := rfl
      _ = ‖f z‖ * ‖η‖ := norm_smul _ _
      _ ≤ (‖f‖ * ‖z‖) * ‖η‖ := mul_le_mul_of_nonneg_right (f.le_opNorm z) (norm_nonneg η)
      _ = 1 * ‖z‖ := by rw [hf_norm, hη, one_mul, mul_one]
  · simp [a, hfξ]

/-- The induced norm on an `L`-space `E` (when `[RCLike 𝕜]` and `[Nontrivial L]`), defined by
`‖x‖ = S.tensorNorm (ξ ⊗ₜ x)` for any unit vector `ξ ∈ L`. -/
def norm (x : E) : ℝ :=
  S.tensorNorm (unitVec (𝕜 := 𝕜) L ⊗ₜ[𝕜] x)

/-- `S.norm x` agrees with `S.tensorNorm (ξ ⊗ₜ x)` for every unit vector `ξ ∈ L`. -/
theorem norm_eq_tensorNorm {ξ : L} (hξ : ‖ξ‖ = 1) (x : E) :
    S.norm x = S.tensorNorm (ξ ⊗ₜ[𝕜] x) := by
  unfold norm
  obtain ⟨a, ha, ha_eq⟩ := exists_norm_one_map (𝕜 := 𝕜) hξ (norm_unitVec (𝕜 := 𝕜) (L := L))
  obtain ⟨b, hb, hb_eq⟩ := exists_norm_one_map (𝕜 := 𝕜) (norm_unitVec (𝕜 := 𝕜) (L := L)) hξ
  refine le_antisymm ?_ ?_
  · calc S.tensorNorm (unitVec (𝕜 := 𝕜) L ⊗ₜ[𝕜] x)
        = S.tensorNorm (LinearMap.rTensor E a.toLinearMap (ξ ⊗ₜ[𝕜] x)) := by
          simp [LinearMap.rTensor_tmul, ha_eq]
      _ ≤ ‖a‖ * S.tensorNorm (ξ ⊗ₜ[𝕜] x) := S.tensorNorm_rTensor_le a _
      _ ≤ 1 * S.tensorNorm (ξ ⊗ₜ[𝕜] x) :=
          mul_le_mul_of_nonneg_right ha (S.tensorNorm_nonneg _)
      _ = S.tensorNorm (ξ ⊗ₜ[𝕜] x) := one_mul _
  · calc S.tensorNorm (ξ ⊗ₜ[𝕜] x)
        = S.tensorNorm (LinearMap.rTensor E b.toLinearMap (unitVec (𝕜 := 𝕜) L ⊗ₜ[𝕜] x)) := by
          simp [LinearMap.rTensor_tmul, hb_eq]
      _ ≤ ‖b‖ * S.tensorNorm (unitVec (𝕜 := 𝕜) L ⊗ₜ[𝕜] x) := S.tensorNorm_rTensor_le b _
      _ ≤ 1 * S.tensorNorm (unitVec (𝕜 := 𝕜) L ⊗ₜ[𝕜] x) :=
          mul_le_mul_of_nonneg_right hb (S.tensorNorm_nonneg _)
      _ = S.tensorNorm (unitVec (𝕜 := 𝕜) L ⊗ₜ[𝕜] x) := one_mul _

/-- **Cross-norm property**: `S.tensorNorm (ξ ⊗ₜ x) = ‖ξ‖ * S.norm x` for all `ξ ∈ L` and `x ∈ E`.
-/
@[simp]
theorem tensorNorm_tmul (ξ : L) (x : E) : S.tensorNorm (ξ ⊗ₜ[𝕜] x) = ‖ξ‖ * S.norm x := by
  by_cases hξ : ξ = 0
  · subst hξ; simp
  · have hnorm : ‖ξ‖ ≠ 0 := norm_ne_zero_iff.mpr hξ
    have hunit : ‖(‖ξ‖⁻¹ : 𝕜) • ξ‖ = 1 := by
      rw [norm_smul, norm_inv, RCLike.norm_ofReal, abs_of_pos (norm_pos_iff.mpr hξ),
        inv_mul_cancel₀ hnorm]
    have hstep : ξ ⊗ₜ[𝕜] x = (‖ξ‖ : 𝕜) • (((‖ξ‖⁻¹ : 𝕜) • ξ) ⊗ₜ[𝕜] x) := by
      rw [← TensorProduct.smul_tmul', smul_smul]
      have hmul : (‖ξ‖ : 𝕜) * (‖ξ‖⁻¹ : 𝕜) = 1 := by
        norm_cast
        exact mul_inv_cancel₀ hnorm
      rw [hmul, one_smul]
    rw [hstep, S.tensorNorm_smul, RCLike.norm_ofReal, abs_of_nonneg (norm_nonneg ξ),
      ← S.norm_eq_tensorNorm hunit x]

/-- Nonnegativity of `S.norm`. -/
@[simp]
theorem norm_nonneg (x : E) : 0 ≤ S.norm x :=
  S.tensorNorm_nonneg _

/-- Value of `S.norm` at `0`. -/
@[simp]
theorem norm_zero : S.norm 0 = 0 := by
  unfold norm; simp

/-- `S.norm x = 0` iff `x = 0`. -/
@[simp]
theorem norm_eq_zero_iff {x : E} : S.norm x = 0 ↔ x = 0 := by
  constructor
  · intro hx
    have h0 : S.tensorNorm (unitVec (𝕜 := 𝕜) L ⊗ₜ[𝕜] x) = 0 := hx
    have ht0 : unitVec (𝕜 := 𝕜) L ⊗ₜ[𝕜] x = 0 := S.eq_zero_of_tensorNorm_eq_zero h0
    have hunit_norm_ne : ‖unitVec (𝕜 := 𝕜) L‖ ≠ 0 := by
      rw [norm_unitVec (𝕜 := 𝕜) (L := L)]; exact one_ne_zero
    obtain ⟨f, -, hf⟩ := exists_dual_vector 𝕜 (unitVec (𝕜 := 𝕜) L) hunit_norm_ne
    rw [norm_unitVec (𝕜 := 𝕜) (L := L), RCLike.ofReal_one] at hf
    have hfx := congrArg (fun u ↦ TensorProduct.lid 𝕜 E (LinearMap.rTensor E f.toLinearMap u)) ht0
    simp only [LinearMap.rTensor_tmul, ContinuousLinearMap.coe_coe, hf,
      TensorProduct.lid_tmul, one_smul, map_zero] at hfx
    exact hfx
  · intro hx; subst hx; simp

/-- Scaling property of `S.norm`. -/
@[simp]
theorem norm_smul (c : 𝕜) (x : E) : S.norm (c • x) = ‖c‖ * S.norm x := by
  unfold norm
  simp only [TensorProduct.tmul_smul, S.tensorNorm_smul]

/-- Triangle inequality for `S.norm`. -/
theorem norm_add_le (x y : E) : S.norm (x + y) ≤ S.norm x + S.norm y := by
  unfold norm
  simp only [TensorProduct.tmul_add]
  exact S.tensorNorm_add_le _ _

/-- `S.norm` defines a `NormedAddCommGroup` on `E` (as a `def`, avoiding diamond instances). -/
@[instance_reducible]
def toNormedAddCommGroup : NormedAddCommGroup E :=
  AddGroupNorm.toNormedAddCommGroup
    { toFun := S.norm
      map_zero' := S.norm_zero
      add_le' := S.norm_add_le
      neg' := fun x ↦ by
        have h : (-1 : 𝕜) • x = -x := neg_one_smul 𝕜 x
        rw [← h, S.norm_smul]
        simp
      eq_zero_of_map_eq_zero' := fun _ h ↦ S.norm_eq_zero_iff.mp h }

/-- The norm of `S.toNormedAddCommGroup` equals `S.norm`. -/
@[simp]
theorem toNormedAddCommGroup_norm (x : E) :
    @Norm.norm E S.toNormedAddCommGroup.toNorm x = S.norm x := by
  unfold toNormedAddCommGroup; rfl

/-- `S.norm` makes `E` a `NormedSpace 𝕜 E` compatible with `S.toNormedAddCommGroup`. -/
@[instance_reducible]
def toNormedSpace : @NormedSpace 𝕜 E _ S.toNormedAddCommGroup.toSeminormedAddCommGroup :=
  @NormedSpace.mk 𝕜 E _ S.toNormedAddCommGroup.toSeminormedAddCommGroup _ fun c x ↦ by
    change S.norm (c • x) ≤ ‖c‖ * S.norm x
    exact (S.norm_smul c x).le

end InducedNorm

end LSpace

section LTensorMap

variable {𝕜 : Type*} (L : Type*) {G E F : Type*}
  [CommRing 𝕜] [AddCommGroup L] [Module 𝕜 L]
  [AddCommGroup G] [Module 𝕜 G] [AddCommGroup E] [Module 𝕜 E] [AddCommGroup F] [Module 𝕜 F]

/-- Abbreviation for `φ_∞ = id_L ⊗ φ : L ⊗[𝕜] G →ₗ[𝕜] L ⊗[𝕜] E`. -/
def lTensorMap (φ : G →ₗ[𝕜] E) : L ⊗[𝕜] G →ₗ[𝕜] L ⊗[𝕜] E :=
  LinearMap.lTensor L φ

/-- Definitional equality for `lTensorMap`. -/
theorem lTensorMap_def (φ : G →ₗ[𝕜] E) : lTensorMap L φ = LinearMap.lTensor L φ := by
  unfold lTensorMap; rfl

/-- Evaluation of `lTensorMap` on elementary tensors. -/
@[simp, grind =]
theorem lTensorMap_tmul (φ : G →ₗ[𝕜] E) (ξ : L) (x : G) :
    lTensorMap L φ (ξ ⊗ₜ[𝕜] x) = ξ ⊗ₜ[𝕜] φ x := by
  unfold lTensorMap; rfl

/-- `lTensorMap` preserves composition. -/
@[simp]
theorem lTensorMap_comp (ψ : E →ₗ[𝕜] F) (φ : G →ₗ[𝕜] E) :
    lTensorMap L (ψ.comp φ) = (lTensorMap L ψ).comp (lTensorMap L φ) := by
  rw [lTensorMap_def, lTensorMap_def, lTensorMap_def]
  exact LinearMap.lTensor_comp L ψ φ

/-- `lTensorMap` sends the identity to the identity. -/
@[simp]
theorem lTensorMap_id : lTensorMap L (LinearMap.id : G →ₗ[𝕜] G) = LinearMap.id := by
  rw [lTensorMap_def]
  exact LinearMap.lTensor_id L G

/-- `lTensorMap` preserves addition. -/
@[simp]
theorem lTensorMap_add (φ ψ : G →ₗ[𝕜] E) (u : L ⊗[𝕜] G) :
    lTensorMap L (φ + ψ) u = lTensorMap L φ u + lTensorMap L ψ u := by
  rw [lTensorMap_def, lTensorMap_def, lTensorMap_def, LinearMap.lTensor_add, LinearMap.add_apply]

/-- `lTensorMap` preserves scalar multiplication. -/
@[simp]
theorem lTensorMap_smul (c : 𝕜) (φ : G →ₗ[𝕜] E) (u : L ⊗[𝕜] G) :
    lTensorMap L (c • φ) u = c • lTensorMap L φ u := by
  rw [lTensorMap_def, lTensorMap_def, LinearMap.lTensor_smul, LinearMap.smul_apply]

/-- `lTensorMap` sends zero to zero. -/
@[simp]
theorem lTensorMap_zero : lTensorMap L (0 : G →ₗ[𝕜] E) = 0 := by
  rw [lTensorMap_def]
  exact LinearMap.lTensor_zero L

/-- `lTensorMap` commutes with `rTensor` on `L`. -/
theorem lTensorMap_rTensor (φ : G →ₗ[𝕜] E) (a : L →ₗ[𝕜] L) (u : L ⊗[𝕜] G) :
    lTensorMap L φ (LinearMap.rTensor G a u) = LinearMap.rTensor E a (lTensorMap L φ u) := by
  induction u using TensorProduct.inductionOn with
  | tmul ξ x => simp
  | add u₁ u₂ h₁ h₂ => simp only [map_add, h₁, h₂]

end LTensorMap

section Operators

variable {𝕜 L G E F : Type*}
  [RCLike 𝕜] [NormedAddCommGroup L] [NormedSpace 𝕜 L]
  [AddCommGroup G] [Module 𝕜 G] [AddCommGroup E] [Module 𝕜 E] [AddCommGroup F] [Module 𝕜 F]

/-- An operator `φ : G →ₗ[𝕜] E` between `L`-spaces is **`L`-bounded** if `φ_∞ = id_L ⊗ φ` is
bounded with respect to the `L`-norms on `G` and `E`. -/
def IsLBounded (S₁ : LSpace 𝕜 L G) (S₂ : LSpace 𝕜 L E) (φ : G →ₗ[𝕜] E) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ u : L ⊗[𝕜] G, S₂.tensorNorm (lTensorMap L φ u) ≤ C * S₁.tensorNorm u

/-- Definitional characterization of `IsLBounded`. -/
theorem isLBounded_def (S₁ : LSpace 𝕜 L G) (S₂ : LSpace 𝕜 L E) (φ : G →ₗ[𝕜] E) :
    IsLBounded S₁ S₂ φ =
      (∃ C : ℝ, 0 ≤ C ∧
        ∀ u : L ⊗[𝕜] G, S₂.tensorNorm (lTensorMap L φ u) ≤ C * S₁.tensorNorm u) := by
  unfold IsLBounded; rfl

/-- The **`L`-bounded operator norm** `‖φ‖_{Lb}` of `φ : G →ₗ[𝕜] E`, defined as the operator norm
of `φ_∞`. Guarded by `IsLBounded S₁ S₂ φ` whenever nonzero bounds are invoked. -/
def lbNorm (S₁ : LSpace 𝕜 L G) (S₂ : LSpace 𝕜 L E) (φ : G →ₗ[𝕜] E) : ℝ :=
  sInf {C : ℝ | 0 ≤ C ∧ ∀ u : L ⊗[𝕜] G, S₂.tensorNorm (lTensorMap L φ u) ≤ C * S₁.tensorNorm u}

/-- Definitional equality for `lbNorm`. -/
theorem lbNorm_def (S₁ : LSpace 𝕜 L G) (S₂ : LSpace 𝕜 L E) (φ : G →ₗ[𝕜] E) :
    lbNorm S₁ S₂ φ =
      sInf {C : ℝ | 0 ≤ C ∧
        ∀ u : L ⊗[𝕜] G, S₂.tensorNorm (lTensorMap L φ u) ≤ C * S₁.tensorNorm u} := by
  unfold lbNorm; rfl

/-- Nonnegativity of `lbNorm`. -/
@[simp]
theorem lbNorm_nonneg (S₁ : LSpace 𝕜 L G) (S₂ : LSpace 𝕜 L E) (φ : G →ₗ[𝕜] E) :
    0 ≤ lbNorm S₁ S₂ φ := by
  rw [lbNorm_def]
  exact Real.sInf_nonneg fun _ hC ↦ hC.1

/-- Upper bound property for `lbNorm`: `lbNorm S₁ S₂ φ ≤ C` whenever `0 ≤ C` bounds `φ_∞`. -/
theorem lbNorm_le {S₁ : LSpace 𝕜 L G} {S₂ : LSpace 𝕜 L E} {φ : G →ₗ[𝕜] E}
    {C : ℝ} (hC0 : 0 ≤ C)
    (hC : ∀ u : L ⊗[𝕜] G, S₂.tensorNorm (lTensorMap L φ u) ≤ C * S₁.tensorNorm u) :
    lbNorm S₁ S₂ φ ≤ C := by
  rw [lbNorm_def]
  exact csInf_le ⟨0, fun _ hx ↦ hx.1⟩ ⟨hC0, hC⟩

/-- Fundamental norm estimate for `L`-bounded operators:
`S₂.tensorNorm (φ_∞ u) ≤ ‖φ‖_{Lb} * S₁.tensorNorm u`. -/
theorem tensorNorm_lTensor_le {S₁ : LSpace 𝕜 L G} {S₂ : LSpace 𝕜 L E} {φ : G →ₗ[𝕜] E}
    (hφ : IsLBounded S₁ S₂ φ) (u : L ⊗[𝕜] G) :
    S₂.tensorNorm (lTensorMap L φ u) ≤ lbNorm S₁ S₂ φ * S₁.tensorNorm u := by
  rw [isLBounded_def] at hφ
  rw [lbNorm_def]
  by_cases hu : u = 0
  · subst hu; simp
  · have hu_pos : 0 < S₁.tensorNorm u := S₁.tensorNorm_pos hu
    rw [← div_le_iff₀ hu_pos]
    refine le_csInf hφ fun C hC ↦ ?_
    exact (div_le_iff₀ hu_pos).mpr (hC.2 u)

/-- `lbNorm S₁ S₂ φ < C` iff there exists `C' < C` with `0 ≤ C'` bounding `φ_∞`. -/
theorem lbNorm_lt_iff {S₁ : LSpace 𝕜 L G} {S₂ : LSpace 𝕜 L E} {φ : G →ₗ[𝕜] E}
    (hφ : IsLBounded S₁ S₂ φ) {C : ℝ} :
    lbNorm S₁ S₂ φ < C ↔
      ∃ C' : ℝ, 0 ≤ C' ∧ C' < C ∧
        ∀ u : L ⊗[𝕜] G, S₂.tensorNorm (lTensorMap L φ u) ≤ C' * S₁.tensorNorm u := by
  rw [isLBounded_def] at hφ
  rw [lbNorm_def]
  have hbdd : BddBelow {C : ℝ | 0 ≤ C ∧
      ∀ u : L ⊗[𝕜] G, S₂.tensorNorm (lTensorMap L φ u) ≤ C * S₁.tensorNorm u} :=
    ⟨0, fun _ h ↦ h.1⟩
  constructor
  · intro hlt
    rcases (csInf_lt_iff hbdd hφ).mp hlt with ⟨C', ⟨hC'0, hC'⟩, hC'_lt⟩
    exact ⟨C', hC'0, hC'_lt, hC'⟩
  · rintro ⟨C', hC'0, hC'lt, hC'⟩
    exact lt_of_le_of_lt (csInf_le hbdd ⟨hC'0, hC'⟩) hC'lt

/-- Zero operator is `L`-bounded with `lbNorm 0 = 0`. -/
@[simp]
theorem isLBounded_zero (S₁ : LSpace 𝕜 L G) (S₂ : LSpace 𝕜 L E) :
    IsLBounded S₁ S₂ (0 : G →ₗ[𝕜] E) := by
  rw [isLBounded_def]
  exact ⟨0, le_rfl, fun u ↦ by simp⟩

/-- `lbNorm` of the zero operator is `0`. -/
@[simp]
theorem lbNorm_zero (S₁ : LSpace 𝕜 L G) (S₂ : LSpace 𝕜 L E) :
    lbNorm S₁ S₂ (0 : G →ₗ[𝕜] E) = 0 :=
  le_antisymm (lbNorm_le le_rfl fun u ↦ by simp) (lbNorm_nonneg _ _ _)

/-- The identity operator on an `L`-space is `L`-bounded. -/
@[simp]
theorem isLBounded_id (S : LSpace 𝕜 L E) : IsLBounded S S (LinearMap.id : E →ₗ[𝕜] E) := by
  rw [isLBounded_def]
  exact ⟨1, zero_le_one, fun u ↦ by simp⟩

/-- `lbNorm` of the identity operator is at most `1`. -/
theorem lbNorm_id_le (S : LSpace 𝕜 L E) : lbNorm S S (LinearMap.id : E →ₗ[𝕜] E) ≤ 1 :=
  lbNorm_le zero_le_one fun u ↦ by simp

/-- Composition of `L`-bounded operators is `L`-bounded. -/
theorem IsLBounded.comp {S₁ : LSpace 𝕜 L G} {S₂ : LSpace 𝕜 L E} {S₃ : LSpace 𝕜 L F}
    {ψ : E →ₗ[𝕜] F} {φ : G →ₗ[𝕜] E} (hψ : IsLBounded S₂ S₃ ψ) (hφ : IsLBounded S₁ S₂ φ) :
    IsLBounded S₁ S₃ (ψ.comp φ) := by
  rw [isLBounded_def] at hψ hφ ⊢
  obtain ⟨C₂, hC₂, h₂⟩ := hψ
  obtain ⟨C₁, hC₁, h₁⟩ := hφ
  refine ⟨C₂ * C₁, mul_nonneg hC₂ hC₁, fun u ↦ ?_⟩
  rw [lTensorMap_comp, LinearMap.comp_apply]
  calc S₃.tensorNorm (lTensorMap L ψ (lTensorMap L φ u))
      ≤ C₂ * S₂.tensorNorm (lTensorMap L φ u) := h₂ _
    _ ≤ C₂ * (C₁ * S₁.tensorNorm u) := mul_le_mul_of_nonneg_left (h₁ u) hC₂
    _ = C₂ * C₁ * S₁.tensorNorm u := (mul_assoc _ _ _).symm

/-- Submultiplicativity of `lbNorm`. -/
theorem lbNorm_comp_le {S₁ : LSpace 𝕜 L G} {S₂ : LSpace 𝕜 L E} {S₃ : LSpace 𝕜 L F}
    {ψ : E →ₗ[𝕜] F} {φ : G →ₗ[𝕜] E} (hψ : IsLBounded S₂ S₃ ψ) (hφ : IsLBounded S₁ S₂ φ) :
    lbNorm S₁ S₃ (ψ.comp φ) ≤ lbNorm S₂ S₃ ψ * lbNorm S₁ S₂ φ := by
  refine lbNorm_le (mul_nonneg (lbNorm_nonneg _ _ _) (lbNorm_nonneg _ _ _)) fun u ↦ ?_
  rw [lTensorMap_comp, LinearMap.comp_apply, mul_assoc]
  exact (tensorNorm_lTensor_le hψ _).trans
    (mul_le_mul_of_nonneg_left (tensorNorm_lTensor_le hφ u) (lbNorm_nonneg _ _ _))

/-- Scalar multiplication preserves `IsLBounded`. -/
theorem IsLBounded.smul {S₁ : LSpace 𝕜 L G} {S₂ : LSpace 𝕜 L E} {φ : G →ₗ[𝕜] E}
    (c : 𝕜) (hφ : IsLBounded S₁ S₂ φ) : IsLBounded S₁ S₂ (c • φ) := by
  rw [isLBounded_def] at hφ ⊢
  obtain ⟨C, hC, h⟩ := hφ
  refine ⟨‖c‖ * C, mul_nonneg (norm_nonneg c) hC, fun u ↦ ?_⟩
  rw [lTensorMap_smul, S₂.tensorNorm_smul]
  calc ‖c‖ * S₂.tensorNorm (lTensorMap L φ u)
      ≤ ‖c‖ * (C * S₁.tensorNorm u) := mul_le_mul_of_nonneg_left (h u) (norm_nonneg c)
    _ = ‖c‖ * C * S₁.tensorNorm u := (mul_assoc _ _ _).symm

/-- `lbNorm (c • φ) = ‖c‖ * lbNorm φ` for `L`-bounded `φ`. -/
@[simp]
theorem lbNorm_smul {S₁ : LSpace 𝕜 L G} {S₂ : LSpace 𝕜 L E} {φ : G →ₗ[𝕜] E}
    (c : 𝕜) (hφ : IsLBounded S₁ S₂ φ) :
    lbNorm S₁ S₂ (c • φ) = ‖c‖ * lbNorm S₁ S₂ φ := by
  by_cases hc : c = 0
  · subst hc; simp
  · have hc_pos : 0 < ‖c‖ := norm_pos_iff.mpr hc
    refine le_antisymm ?_ ?_
    · refine lbNorm_le (mul_nonneg hc_pos.le (lbNorm_nonneg _ _ _)) fun u ↦ ?_
      rw [lTensorMap_smul, S₂.tensorNorm_smul, mul_assoc]
      exact mul_le_mul_of_nonneg_left (tensorNorm_lTensor_le hφ u) hc_pos.le
    · have hle : lbNorm S₁ S₂ φ ≤ ‖c‖⁻¹ * lbNorm S₁ S₂ (c • φ) := by
        refine lbNorm_le (mul_nonneg (inv_nonneg.mpr hc_pos.le) (lbNorm_nonneg _ _ _)) fun u ↦ ?_
        have hlt : lTensorMap L φ u = c⁻¹ • lTensorMap L (c • φ) u := by
          rw [lTensorMap_smul, smul_smul, inv_mul_cancel₀ hc, one_smul]
        rw [hlt, S₂.tensorNorm_smul, norm_inv, mul_assoc]
        exact mul_le_mul_of_nonneg_left (tensorNorm_lTensor_le (hφ.smul c) u)
          (inv_nonneg.mpr hc_pos.le)
      calc ‖c‖ * lbNorm S₁ S₂ φ
          ≤ ‖c‖ * (‖c‖⁻¹ * lbNorm S₁ S₂ (c • φ)) := mul_le_mul_of_nonneg_left hle hc_pos.le
        _ = lbNorm S₁ S₂ (c • φ) := by rw [← mul_assoc, mul_inv_cancel₀ hc_pos.ne', one_mul]

/-- Addition of `L`-bounded operators is `L`-bounded. -/
theorem IsLBounded.add {S₁ : LSpace 𝕜 L G} {S₂ : LSpace 𝕜 L E} {φ ψ : G →ₗ[𝕜] E}
    (hφ : IsLBounded S₁ S₂ φ) (hψ : IsLBounded S₁ S₂ ψ) : IsLBounded S₁ S₂ (φ + ψ) := by
  rw [isLBounded_def] at hφ hψ ⊢
  obtain ⟨C₁, hC₁, h₁⟩ := hφ
  obtain ⟨C₂, hC₂, h₂⟩ := hψ
  refine ⟨C₁ + C₂, add_nonneg hC₁ hC₂, fun u ↦ ?_⟩
  rw [lTensorMap_add, add_mul]
  exact (S₂.tensorNorm_add_le _ _).trans (add_le_add (h₁ u) (h₂ u))

/-- Triangle inequality for `lbNorm`. -/
theorem lbNorm_add_le {S₁ : LSpace 𝕜 L G} {S₂ : LSpace 𝕜 L E} {φ ψ : G →ₗ[𝕜] E}
    (hφ : IsLBounded S₁ S₂ φ) (hψ : IsLBounded S₁ S₂ ψ) :
    lbNorm S₁ S₂ (φ + ψ) ≤ lbNorm S₁ S₂ φ + lbNorm S₁ S₂ ψ := by
  refine lbNorm_le (add_nonneg (lbNorm_nonneg _ _ _) (lbNorm_nonneg _ _ _)) fun u ↦ ?_
  rw [lTensorMap_add, add_mul]
  exact (S₂.tensorNorm_add_le _ _).trans
    (add_le_add (tensorNorm_lTensor_le hφ u) (tensorNorm_lTensor_le hψ u))

/-- Pointwise induced-norm bound for an `L`-bounded operator. -/
theorem IsLBounded.norm_apply_le [Nontrivial L]
    {S₁ : LSpace 𝕜 L G} {S₂ : LSpace 𝕜 L E} {φ : G →ₗ[𝕜] E}
    (hφ : IsLBounded S₁ S₂ φ) (x : G) : S₂.norm (φ x) ≤ lbNorm S₁ S₂ φ * S₁.norm x := by
  obtain ⟨ξ, hξ⟩ := LSpace.exists_unit_vector (𝕜 := 𝕜) L
  calc S₂.norm (φ x) = S₂.tensorNorm (ξ ⊗ₜ[𝕜] φ x) := S₂.norm_eq_tensorNorm hξ (φ x)
    _ = S₂.tensorNorm (lTensorMap L φ (ξ ⊗ₜ[𝕜] x)) := by simp
    _ ≤ lbNorm S₁ S₂ φ * S₁.tensorNorm (ξ ⊗ₜ[𝕜] x) := tensorNorm_lTensor_le hφ _
    _ = lbNorm S₁ S₂ φ * S₁.norm x := by rw [← S₁.norm_eq_tensorNorm hξ x]

/-- When `lbNorm S₁ S₂ φ = 0` and `[RCLike 𝕜]`, `[Nontrivial L]`, we have `φ = 0`. -/
theorem eq_zero_of_lbNorm_eq_zero [Nontrivial L]
    {S₁ : LSpace 𝕜 L G} {S₂ : LSpace 𝕜 L E} {φ : G →ₗ[𝕜] E}
    (hφ : IsLBounded S₁ S₂ φ) (h0 : lbNorm S₁ S₂ φ = 0) : φ = 0 := by
  ext x
  have hle := hφ.norm_apply_le x
  rw [h0, zero_mul] at hle
  exact S₂.norm_eq_zero_iff.mp (le_antisymm hle (S₂.norm_nonneg _))

/-- An operator `φ : G →ₗ[𝕜] E` is **`L`-contractive** if `‖φ‖_{Lb} ≤ 1`, i.e., `φ_∞` is a
contraction. -/
def IsLContractive (S₁ : LSpace 𝕜 L G) (S₂ : LSpace 𝕜 L E) (φ : G →ₗ[𝕜] E) : Prop :=
  ∀ u : L ⊗[𝕜] G, S₂.tensorNorm (lTensorMap L φ u) ≤ S₁.tensorNorm u

/-- Definitional equality for `IsLContractive`. -/
theorem isLContractive_def (S₁ : LSpace 𝕜 L G) (S₂ : LSpace 𝕜 L E) (φ : G →ₗ[𝕜] E) :
    IsLContractive S₁ S₂ φ =
      (∀ u : L ⊗[𝕜] G, S₂.tensorNorm (lTensorMap L φ u) ≤ S₁.tensorNorm u) := by
  unfold IsLContractive; rfl

/-- `IsLContractive` is equivalent to `IsLBounded ∧ lbNorm ≤ 1`. -/
theorem isLContractive_iff (S₁ : LSpace 𝕜 L G) (S₂ : LSpace 𝕜 L E) (φ : G →ₗ[𝕜] E) :
    IsLContractive S₁ S₂ φ ↔ IsLBounded S₁ S₂ φ ∧ lbNorm S₁ S₂ φ ≤ 1 := by
  rw [isLContractive_def, isLBounded_def]
  constructor
  · intro h
    have hb : ∃ C : ℝ, 0 ≤ C ∧
        ∀ u : L ⊗[𝕜] G, S₂.tensorNorm (lTensorMap L φ u) ≤ C * S₁.tensorNorm u :=
      ⟨1, zero_le_one, fun u ↦ by simpa using h u⟩
    exact ⟨hb, lbNorm_le zero_le_one fun u ↦ by simpa using h u⟩
  · rintro ⟨hb, hle⟩ u
    calc S₂.tensorNorm (lTensorMap L φ u)
        ≤ lbNorm S₁ S₂ φ * S₁.tensorNorm u := tensorNorm_lTensor_le hb u
      _ ≤ 1 * S₁.tensorNorm u := mul_le_mul_of_nonneg_right hle (S₁.tensorNorm_nonneg u)
      _ = S₁.tensorNorm u := one_mul _

/-- An `L`-contractive operator is `L`-bounded. -/
theorem IsLContractive.isLBounded {S₁ : LSpace 𝕜 L G} {S₂ : LSpace 𝕜 L E} {φ : G →ₗ[𝕜] E}
    (h : IsLContractive S₁ S₂ φ) : IsLBounded S₁ S₂ φ :=
  ((isLContractive_iff S₁ S₂ φ).mp h).1

/-- An `L`-contractive operator has `lbNorm ≤ 1`. -/
theorem IsLContractive.lbNorm_le_one {S₁ : LSpace 𝕜 L G} {S₂ : LSpace 𝕜 L E} {φ : G →ₗ[𝕜] E}
    (h : IsLContractive S₁ S₂ φ) : lbNorm S₁ S₂ φ ≤ 1 :=
  ((isLContractive_iff S₁ S₂ φ).mp h).2

/-- Pointwise induced-norm contraction for an `L`-contractive operator. -/
theorem IsLContractive.norm_apply_le [Nontrivial L]
    {S₁ : LSpace 𝕜 L G} {S₂ : LSpace 𝕜 L E} {φ : G →ₗ[𝕜] E}
    (h : IsLContractive S₁ S₂ φ) (x : G) : S₂.norm (φ x) ≤ S₁.norm x :=
  (h.isLBounded.norm_apply_le x).trans
    ((mul_le_mul_of_nonneg_right h.lbNorm_le_one (S₁.norm_nonneg x)).trans (one_mul _).le)

/-- Zero is `L`-contractive. -/
@[simp]
theorem isLContractive_zero (S₁ : LSpace 𝕜 L G) (S₂ : LSpace 𝕜 L E) :
    IsLContractive S₁ S₂ (0 : G →ₗ[𝕜] E) := by
  rw [isLContractive_def]
  exact fun u ↦ by simp

/-- The identity is `L`-contractive. -/
@[simp]
theorem isLContractive_id (S : LSpace 𝕜 L E) :
    IsLContractive S S (LinearMap.id : E →ₗ[𝕜] E) := by
  rw [isLContractive_def]
  exact fun u ↦ by simp

/-- Composition of `L`-contractive operators is `L`-contractive. -/
theorem IsLContractive.comp {S₁ : LSpace 𝕜 L G} {S₂ : LSpace 𝕜 L E} {S₃ : LSpace 𝕜 L F}
    {ψ : E →ₗ[𝕜] F} {φ : G →ₗ[𝕜] E}
    (hψ : IsLContractive S₂ S₃ ψ) (hφ : IsLContractive S₁ S₂ φ) :
    IsLContractive S₁ S₃ (ψ.comp φ) := by
  rw [isLContractive_def] at hψ hφ ⊢
  intro u
  rw [lTensorMap_comp, LinearMap.comp_apply]
  exact (hψ _).trans (hφ u)

/-- An operator `φ : G →ₗ[𝕜] E` is **`L`-isometric** if `φ_∞` preserves `tensorNorm`. -/
def IsLIsometric (S₁ : LSpace 𝕜 L G) (S₂ : LSpace 𝕜 L E) (φ : G →ₗ[𝕜] E) : Prop :=
  ∀ u : L ⊗[𝕜] G, S₂.tensorNorm (lTensorMap L φ u) = S₁.tensorNorm u

/-- Definitional equality for `IsLIsometric`. -/
theorem isLIsometric_def (S₁ : LSpace 𝕜 L G) (S₂ : LSpace 𝕜 L E) (φ : G →ₗ[𝕜] E) :
    IsLIsometric S₁ S₂ φ =
      (∀ u : L ⊗[𝕜] G, S₂.tensorNorm (lTensorMap L φ u) = S₁.tensorNorm u) := by
  unfold IsLIsometric; rfl

/-- Submodule inclusion `F.subtype` is `L`-isometric from `S.subspace F` to `S`. -/
theorem subspace_subtype_isLIsometric (S : LSpace 𝕜 L E) (F : Submodule 𝕜 E) :
    IsLIsometric (S.subspace F) S F.subtype := by
  rw [isLIsometric_def]
  exact fun u ↦ by rw [lTensorMap_def, S.subspace_tensorNorm]

/-- An `L`-isometric operator is `L`-contractive. -/
theorem IsLIsometric.isLContractive {S₁ : LSpace 𝕜 L G} {S₂ : LSpace 𝕜 L E} {φ : G →ₗ[𝕜] E}
    (h : IsLIsometric S₁ S₂ φ) : IsLContractive S₁ S₂ φ := by
  rw [isLIsometric_def] at h
  rw [isLContractive_def]
  exact fun u ↦ (h u).le

/-- Composition of `L`-isometric operators is `L`-isometric. -/
theorem IsLIsometric.comp {S₁ : LSpace 𝕜 L G} {S₂ : LSpace 𝕜 L E} {S₃ : LSpace 𝕜 L F}
    {ψ : E →ₗ[𝕜] F} {φ : G →ₗ[𝕜] E}
    (hψ : IsLIsometric S₂ S₃ ψ) (hφ : IsLIsometric S₁ S₂ φ) :
    IsLIsometric S₁ S₃ (ψ.comp φ) := by
  rw [isLIsometric_def] at hψ hφ ⊢
  intro u
  rw [lTensorMap_comp, LinearMap.comp_apply, hψ, hφ]

/-- An `L`-isometric operator preserves the induced norm on `G`. -/
theorem IsLIsometric.norm_apply [Nontrivial L]
    {S₁ : LSpace 𝕜 L G} {S₂ : LSpace 𝕜 L E} {φ : G →ₗ[𝕜] E}
    (h : IsLIsometric S₁ S₂ φ) (x : G) : S₂.norm (φ x) = S₁.norm x := by
  obtain ⟨ξ, hξ⟩ := LSpace.exists_unit_vector (𝕜 := 𝕜) L
  rw [isLIsometric_def] at h
  calc S₂.norm (φ x) = S₂.tensorNorm (ξ ⊗ₜ[𝕜] φ x) := S₂.norm_eq_tensorNorm hξ (φ x)
    _ = S₂.tensorNorm (lTensorMap L φ (ξ ⊗ₜ[𝕜] x)) := by simp
    _ = S₁.tensorNorm (ξ ⊗ₜ[𝕜] x) := h (ξ ⊗ₜ[𝕜] x)
    _ = S₁.norm x := (S₁.norm_eq_tensorNorm hξ x).symm

/-- An `L`-isometric operator is injective when `[Nontrivial L]`. -/
theorem IsLIsometric.injective [Nontrivial L]
    {S₁ : LSpace 𝕜 L G} {S₂ : LSpace 𝕜 L E} {φ : G →ₗ[𝕜] E}
    (h : IsLIsometric S₁ S₂ φ) : Function.Injective φ :=
  (injective_iff_map_eq_zero φ).mpr fun x hx ↦
    S₁.norm_eq_zero_iff.mp (by rw [← h.norm_apply x, hx, S₂.norm_zero])

/-- An `L`-isometric linear equivalence `e : G ≃ₗ[𝕜] E` has `L`-isometric inverse. -/
theorem IsLIsometric.symm {S₁ : LSpace 𝕜 L G} {S₂ : LSpace 𝕜 L E} {e : G ≃ₗ[𝕜] E}
    (h : IsLIsometric S₁ S₂ e.toLinearMap) : IsLIsometric S₂ S₁ e.symm.toLinearMap := by
  rw [isLIsometric_def] at h ⊢
  intro v
  have hcomp : lTensorMap L e.toLinearMap (lTensorMap L e.symm.toLinearMap v) = v := by
    rw [← LinearMap.comp_apply, ← lTensorMap_comp]
    have he : e.toLinearMap.comp e.symm.toLinearMap = LinearMap.id := by ext x; simp
    rw [he, lTensorMap_id, LinearMap.id_apply]
  rw [← h (lTensorMap L e.symm.toLinearMap v), hcomp]

/-- An operator `τ : G →ₗ[𝕜] E` is **`L`-strictly coisometric** if `τ_∞` maps the closed unit
ball of `L ⊗[𝕜] G` onto the closed unit ball of `L ⊗[𝕜] E`. -/
def IsLStrictlyCoisometric (S₁ : LSpace 𝕜 L G) (S₂ : LSpace 𝕜 L E) (τ : G →ₗ[𝕜] E) : Prop :=
  (lTensorMap L τ) '' S₁.closedUnitBall = S₂.closedUnitBall

/-- Definitional equality for `IsLStrictlyCoisometric`. -/
theorem isLStrictlyCoisometric_def (S₁ : LSpace 𝕜 L G) (S₂ : LSpace 𝕜 L E) (τ : G →ₗ[𝕜] E) :
    IsLStrictlyCoisometric S₁ S₂ τ =
      ((lTensorMap L τ) '' S₁.closedUnitBall = S₂.closedUnitBall) := by
  unfold IsLStrictlyCoisometric; rfl

/-- Equivalence characterizing `IsLStrictlyCoisometric`: `τ` is `L`-contractive and every `v` in
`S₂.closedUnitBall` has a preimage `u` in `S₁.closedUnitBall`. -/
theorem isLStrictlyCoisometric_iff {S₁ : LSpace 𝕜 L G} {S₂ : LSpace 𝕜 L E} {τ : G →ₗ[𝕜] E} :
    IsLStrictlyCoisometric S₁ S₂ τ ↔
      IsLContractive S₁ S₂ τ ∧
        ∀ v : L ⊗[𝕜] E, S₂.tensorNorm v ≤ 1 →
          ∃ u : L ⊗[𝕜] G, S₁.tensorNorm u ≤ 1 ∧ lTensorMap L τ u = v := by
  rw [isLStrictlyCoisometric_def, isLContractive_def]
  constructor
  · intro h
    have himg : ∀ u : L ⊗[𝕜] G, S₁.tensorNorm u ≤ 1 → S₂.tensorNorm (lTensorMap L τ u) ≤ 1 := by
      intro u hu
      have hmem : lTensorMap L τ u ∈ (lTensorMap L τ) '' S₁.closedUnitBall :=
        ⟨u, (S₁.mem_closedUnitBall_iff).mpr hu, rfl⟩
      rw [h] at hmem
      exact (S₂.mem_closedUnitBall_iff).mp hmem
    refine ⟨fun u ↦ ?_, fun v hv ↦ ?_⟩
    · by_cases hu : u = 0
      · subst hu; simp
      · have hpos : 0 < S₁.tensorNorm u := S₁.tensorNorm_pos hu
        let c : 𝕜 := (((S₁.tensorNorm u)⁻¹ : ℝ) : 𝕜)
        have hcnorm : ‖c‖ = (S₁.tensorNorm u)⁻¹ := by
          rw [RCLike.norm_ofReal, abs_of_pos (inv_pos.mpr hpos)]
        have hcu : S₁.tensorNorm (c • u) ≤ 1 := by
          rw [S₁.tensorNorm_smul, hcnorm, inv_mul_cancel₀ hpos.ne']
        have hle := himg (c • u) hcu
        rw [map_smul, S₂.tensorNorm_smul, hcnorm] at hle
        exact (inv_mul_le_one₀ hpos).mp hle
    · have hvmem : v ∈ S₂.closedUnitBall := (S₂.mem_closedUnitBall_iff).mpr hv
      rw [← h] at hvmem
      obtain ⟨u, hu, huv⟩ := hvmem
      exact ⟨u, (S₁.mem_closedUnitBall_iff).mp hu, huv⟩
  · rintro ⟨hcontr, hsurj⟩
    ext v
    constructor
    · rintro ⟨u, hu, rfl⟩
      exact (S₂.mem_closedUnitBall_iff).mpr
        ((hcontr u).trans ((S₁.mem_closedUnitBall_iff).mp hu))
    · intro hv
      obtain ⟨u, hu, huv⟩ := hsurj v ((S₂.mem_closedUnitBall_iff).mp hv)
      exact ⟨u, (S₁.mem_closedUnitBall_iff).mpr hu, huv⟩

/-- An operator `τ : G →ₗ[𝕜] E` is **`L`-coisometric** if `τ_∞` maps the open unit ball of
`L ⊗[𝕜] G` onto the open unit ball of `L ⊗[𝕜] E`. -/
def IsLCoisometric (S₁ : LSpace 𝕜 L G) (S₂ : LSpace 𝕜 L E) (τ : G →ₗ[𝕜] E) : Prop :=
  (lTensorMap L τ) '' S₁.openUnitBall = S₂.openUnitBall

/-- Definitional equality for `IsLCoisometric`. -/
theorem isLCoisometric_def (S₁ : LSpace 𝕜 L G) (S₂ : LSpace 𝕜 L E) (τ : G →ₗ[𝕜] E) :
    IsLCoisometric S₁ S₂ τ = ((lTensorMap L τ) '' S₁.openUnitBall = S₂.openUnitBall) := by
  unfold IsLCoisometric; rfl

/-- Equivalence characterizing `IsLCoisometric`: `τ` is `L`-contractive and every `v` in
`S₂.openUnitBall` has a preimage `u` in `S₁.openUnitBall`. -/
theorem isLCoisometric_iff {S₁ : LSpace 𝕜 L G} {S₂ : LSpace 𝕜 L E} {τ : G →ₗ[𝕜] E} :
    IsLCoisometric S₁ S₂ τ ↔
      IsLContractive S₁ S₂ τ ∧
        ∀ v : L ⊗[𝕜] E, S₂.tensorNorm v < 1 →
          ∃ u : L ⊗[𝕜] G, S₁.tensorNorm u < 1 ∧ lTensorMap L τ u = v := by
  rw [isLCoisometric_def, isLContractive_def]
  constructor
  · intro h
    have himg : ∀ u : L ⊗[𝕜] G, S₁.tensorNorm u < 1 → S₂.tensorNorm (lTensorMap L τ u) < 1 := by
      intro u hu
      have hmem : lTensorMap L τ u ∈ (lTensorMap L τ) '' S₁.openUnitBall :=
        ⟨u, (S₁.mem_openUnitBall_iff).mpr hu, rfl⟩
      rw [h] at hmem
      exact (S₂.mem_openUnitBall_iff).mp hmem
    refine ⟨fun u ↦ ?_, fun v hv ↦ ?_⟩
    · by_cases hu : u = 0
      · subst hu; simp
      · have hpos : 0 < S₁.tensorNorm u := S₁.tensorNorm_pos hu
        refine le_of_forall_pos_lt_add fun ε hε ↦ ?_
        have hden : 0 < S₁.tensorNorm u + ε := add_pos hpos hε
        let c : 𝕜 := (((S₁.tensorNorm u + ε)⁻¹ : ℝ) : 𝕜)
        have hcnorm : ‖c‖ = (S₁.tensorNorm u + ε)⁻¹ := by
          rw [RCLike.norm_ofReal, abs_of_pos (inv_pos.mpr hden)]
        have hcu : S₁.tensorNorm (c • u) < 1 := by
          rw [S₁.tensorNorm_smul, hcnorm, inv_mul_lt_iff₀ hden, mul_one]
          linarith
        have hlt := himg (c • u) hcu
        rw [map_smul, S₂.tensorNorm_smul, hcnorm, inv_mul_lt_iff₀ hden, mul_one] at hlt
        exact hlt
    · have hvmem : v ∈ S₂.openUnitBall := (S₂.mem_openUnitBall_iff).mpr hv
      rw [← h] at hvmem
      obtain ⟨u, hu, huv⟩ := hvmem
      exact ⟨u, (S₁.mem_openUnitBall_iff).mp hu, huv⟩
  · rintro ⟨hcontr, hsurj⟩
    ext v
    constructor
    · rintro ⟨u, hu, rfl⟩
      exact (S₂.mem_openUnitBall_iff).mpr
        ((hcontr u).trans_lt ((S₁.mem_openUnitBall_iff).mp hu))
    · intro hv
      obtain ⟨u, hu, huv⟩ := hsurj v ((S₂.mem_openUnitBall_iff).mp hv)
      exact ⟨u, (S₁.mem_openUnitBall_iff).mpr hu, huv⟩

/-- Every `L`-strictly coisometric operator is `L`-coisometric. -/
theorem IsLStrictlyCoisometric.isLCoisometric {S₁ : LSpace 𝕜 L G} {S₂ : LSpace 𝕜 L E}
    {τ : G →ₗ[𝕜] E} (h : IsLStrictlyCoisometric S₁ S₂ τ) : IsLCoisometric S₁ S₂ τ := by
  rw [isLStrictlyCoisometric_iff] at h
  rw [isLCoisometric_iff]
  refine ⟨h.1, fun v hv ↦ ?_⟩
  by_cases hv0 : v = 0
  · subst hv0; exact ⟨0, by simp, map_zero _⟩
  · have hpos : 0 < S₂.tensorNorm v := S₂.tensorNorm_pos hv0
    let c : 𝕜 := (((S₂.tensorNorm v)⁻¹ : ℝ) : 𝕜)
    have hcnorm : ‖c‖ = (S₂.tensorNorm v)⁻¹ := by
      rw [RCLike.norm_ofReal, abs_of_pos (inv_pos.mpr hpos)]
    have hcv : S₂.tensorNorm (c • v) ≤ 1 := by
      rw [S₂.tensorNorm_smul, hcnorm, inv_mul_cancel₀ hpos.ne']
    obtain ⟨u, hu, huv⟩ := h.2 (c • v) hcv
    let d : 𝕜 := (S₂.tensorNorm v : 𝕜)
    have hdnorm : ‖d‖ = S₂.tensorNorm v := by
      rw [RCLike.norm_ofReal, abs_of_pos hpos]
    refine ⟨d • u, ?_, ?_⟩
    · rw [S₁.tensorNorm_smul, hdnorm]
      calc S₂.tensorNorm v * S₁.tensorNorm u ≤ S₂.tensorNorm v * 1 :=
            mul_le_mul_of_nonneg_left hu hpos.le
        _ < 1 := by simpa using hv
    · rw [map_smul, huv, smul_smul]
      have hdc : d * c = 1 := by
        dsimp [d, c]
        norm_cast
        exact mul_inv_cancel₀ hpos.ne'
      rw [hdc, one_smul]

end Operators

section ProjectivityAndRetracts

universe u𝕜 uL uP uP₀ v w

/-- An `L`-space `P` is **metrically projective** (at target universes `v, w`) if for every
`L`-spaces `G : Type v` and `E : Type w`, every `L`-strictly coisometric `τ : G → E`, and every
`L`-bounded `φ : P → E`, there exists a lifting `ψ : P → G` with `τ ∘ ψ = φ` and
`‖ψ‖_{Lb} = ‖φ‖_{Lb}`. -/
def IsMetricallyProjective {𝕜 : Type u𝕜} {L : Type uL} {P : Type uP}
    [RCLike 𝕜] [NormedAddCommGroup L] [NormedSpace 𝕜 L] [AddCommGroup P] [Module 𝕜 P]
    (S_P : LSpace 𝕜 L P) : Prop :=
  ∀ {G : Type v} {E : Type w} [AddCommGroup G] [Module 𝕜 G] [AddCommGroup E] [Module 𝕜 E]
    (S_G : LSpace 𝕜 L G) (S_E : LSpace 𝕜 L E) (τ : G →ₗ[𝕜] E) (φ : P →ₗ[𝕜] E),
    IsLStrictlyCoisometric S_G S_E τ → IsLBounded S_P S_E φ →
      ∃ ψ : P →ₗ[𝕜] G, IsLBounded S_P S_G ψ ∧ τ.comp ψ = φ ∧
        lbNorm S_P S_G ψ = lbNorm S_P S_E φ

/-- An `L`-space `P` is **extremely projective** (at target universes `v, w`) if for every
`L`-spaces `G : Type v` and `E : Type w`, every `L`-coisometric `τ : G → E`, every `L`-bounded
`φ : P → E`, and every `ε > 0`, there exists a lifting `ψ : P → G` with `τ ∘ ψ = φ` and
`‖ψ‖_{Lb} < ‖φ‖_{Lb} + ε`. -/
def IsExtremelyProjective {𝕜 : Type u𝕜} {L : Type uL} {P : Type uP}
    [RCLike 𝕜] [NormedAddCommGroup L] [NormedSpace 𝕜 L] [AddCommGroup P] [Module 𝕜 P]
    (S_P : LSpace 𝕜 L P) : Prop :=
  ∀ {G : Type v} {E : Type w} [AddCommGroup G] [Module 𝕜 G] [AddCommGroup E] [Module 𝕜 E]
    (S_G : LSpace 𝕜 L G) (S_E : LSpace 𝕜 L E) (τ : G →ₗ[𝕜] E) (φ : P →ₗ[𝕜] E)
    {ε : ℝ}, 0 < ε → IsLCoisometric S_G S_E τ → IsLBounded S_P S_E φ →
      ∃ ψ : P →ₗ[𝕜] G, IsLBounded S_P S_G ψ ∧ τ.comp ψ = φ ∧
        lbNorm S_P S_G ψ < lbNorm S_P S_E φ + ε

variable {𝕜 : Type u𝕜} {L : Type uL}
  [RCLike 𝕜] [NormedAddCommGroup L] [NormedSpace 𝕜 L]

/-- Metric projectivity is equivalent to lifting every `L`-contractive map across every
`L`-strictly coisometric map by an `L`-contractive map. -/
theorem isMetricallyProjective_iff {P : Type uP} [AddCommGroup P] [Module 𝕜 P]
    (S_P : LSpace 𝕜 L P) :
    IsMetricallyProjective.{u𝕜, uL, uP, v, w} S_P ↔
      ∀ {G : Type v} {E : Type w} [AddCommGroup G] [Module 𝕜 G] [AddCommGroup E] [Module 𝕜 E]
        (S_G : LSpace 𝕜 L G) (S_E : LSpace 𝕜 L E) (τ : G →ₗ[𝕜] E) (φ : P →ₗ[𝕜] E),
        IsLStrictlyCoisometric S_G S_E τ → IsLContractive S_P S_E φ →
          ∃ ψ : P →ₗ[𝕜] G, IsLContractive S_P S_G ψ ∧ τ.comp ψ = φ := by
  constructor
  · intro hmp G E _ _ _ _ S_G S_E τ φ hτ hφ
    obtain ⟨ψ, hψb, hψ_comp, hψ_norm⟩ := hmp S_G S_E τ φ hτ hφ.isLBounded
    refine ⟨ψ, (isLContractive_iff S_P S_G ψ).mpr ⟨hψb, ?_⟩, hψ_comp⟩
    rw [hψ_norm]
    exact hφ.lbNorm_le_one
  · intro h G E _ _ _ _ S_G S_E τ φ hτ hφ
    have hτc : IsLContractive S_G S_E τ := ((isLStrictlyCoisometric_iff).mp hτ).1
    by_cases h0 : lbNorm S_P S_E φ = 0
    · by_cases hL : Nontrivial L
      · have hφ0 : φ = 0 := eq_zero_of_lbNorm_eq_zero hφ h0
        refine ⟨0, isLBounded_zero S_P S_G, by simp [hφ0], by simp [h0]⟩
      · rw [not_nontrivial_iff_subsingleton] at hL
        have hφc : IsLContractive S_P S_E φ := by
          rw [isLContractive_def]
          intro u; have hu : u = 0 := Subsingleton.elim _ _; subst hu; simp
        obtain ⟨ψ, hψc, hψ_comp⟩ := h S_G S_E τ φ hτ hφc
        refine ⟨ψ, hψc.isLBounded, hψ_comp, ?_⟩
        rw [h0]
        refine le_antisymm (lbNorm_le le_rfl fun u ↦ ?_) (lbNorm_nonneg _ _ _)
        have hu : u = 0 := Subsingleton.elim _ _; subst hu; simp
    · have hpos : 0 < lbNorm S_P S_E φ :=
        lt_of_le_of_ne (lbNorm_nonneg _ _ _) (Ne.symm h0)
      let c : 𝕜 := (((lbNorm S_P S_E φ)⁻¹ : ℝ) : 𝕜)
      have hcnorm : ‖c‖ = (lbNorm S_P S_E φ)⁻¹ := by
        rw [RCLike.norm_ofReal, abs_of_pos (inv_pos.mpr hpos)]
      have hφc : IsLContractive S_P S_E (c • φ) := by
        rw [isLContractive_iff]
        refine ⟨hφ.smul c, ?_⟩
        rw [lbNorm_smul c hφ, hcnorm, inv_mul_cancel₀ hpos.ne']
      obtain ⟨ψ₀, hψ₀c, hψ₀_comp⟩ := h S_G S_E τ (c • φ) hτ hφc
      let d : 𝕜 := (lbNorm S_P S_E φ : 𝕜)
      have hdnorm : ‖d‖ = lbNorm S_P S_E φ := by
        rw [RCLike.norm_ofReal, abs_of_pos hpos]
      have hdc : d * c = 1 := by dsimp [d, c]; norm_cast; exact mul_inv_cancel₀ hpos.ne'
      let ψ : P →ₗ[𝕜] G := d • ψ₀
      have hψb : IsLBounded S_P S_G ψ := hψ₀c.isLBounded.smul d
      have hψ_comp : τ.comp ψ = φ := by
        ext x
        simp only [ψ, LinearMap.comp_apply, LinearMap.smul_apply, map_smul]
        have hx := LinearMap.congr_fun hψ₀_comp x
        simp only [LinearMap.comp_apply, LinearMap.smul_apply] at hx
        rw [hx, smul_smul, hdc, one_smul]
      have hle1 : lbNorm S_P S_G ψ ≤ lbNorm S_P S_E φ := by
        rw [lbNorm_smul d hψ₀c.isLBounded, hdnorm]
        exact mul_le_of_le_one_right hpos.le hψ₀c.lbNorm_le_one
      have hle2 : lbNorm S_P S_E φ ≤ lbNorm S_P S_G ψ := by
        rw [← hψ_comp]
        calc lbNorm S_P S_E (τ.comp ψ)
            ≤ lbNorm S_G S_E τ * lbNorm S_P S_G ψ := lbNorm_comp_le hτc.isLBounded hψb
          _ ≤ 1 * lbNorm S_P S_G ψ :=
              mul_le_mul_of_nonneg_right hτc.lbNorm_le_one (lbNorm_nonneg _ _ _)
          _ = lbNorm S_P S_G ψ := one_mul _
      exact ⟨ψ, hψb, hψ_comp, le_antisymm hle1 hle2⟩

/-- Extreme projectivity is equivalent to lifting every `L`-bounded `φ` with `‖φ‖_{Lb} < 1` across
every `L`-coisometric map by an `L`-contractive map. -/
theorem isExtremelyProjective_iff {P : Type uP} [AddCommGroup P] [Module 𝕜 P]
    (S_P : LSpace 𝕜 L P) :
    IsExtremelyProjective.{u𝕜, uL, uP, v, w} S_P ↔
      ∀ {G : Type v} {E : Type w} [AddCommGroup G] [Module 𝕜 G] [AddCommGroup E] [Module 𝕜 E]
        (S_G : LSpace 𝕜 L G) (S_E : LSpace 𝕜 L E) (τ : G →ₗ[𝕜] E) (φ : P →ₗ[𝕜] E),
        IsLCoisometric S_G S_E τ → IsLBounded S_P S_E φ → lbNorm S_P S_E φ < 1 →
          ∃ ψ : P →ₗ[𝕜] G, IsLContractive S_P S_G ψ ∧ τ.comp ψ = φ := by
  constructor
  · intro hep G E _ _ _ _ S_G S_E τ φ hτ hφb hφlt
    obtain ⟨ψ, hψb, hψ_comp, hψ_norm⟩ := hep S_G S_E τ φ (sub_pos.mpr hφlt) hτ hφb
    refine ⟨ψ, (isLContractive_iff S_P S_G ψ).mpr ⟨hψb, ?_⟩, hψ_comp⟩
    linarith [hψ_norm]
  · intro h G E _ _ _ _ S_G S_E τ φ ε hε hτ hφb
    by_cases h0 : lbNorm S_P S_E φ = 0
    · by_cases hL : Nontrivial L
      · have hφ0 : φ = 0 := eq_zero_of_lbNorm_eq_zero hφb h0
        refine ⟨0, isLBounded_zero S_P S_G, by simp [hφ0], by simp [h0, hε]⟩
      · rw [not_nontrivial_iff_subsingleton] at hL
        obtain ⟨ψ, hψc, hψ_comp⟩ := h S_G S_E τ φ hτ hφb (by rw [h0]; exact one_pos)
        have hψ0 : lbNorm S_P S_G ψ = 0 := le_antisymm (lbNorm_le le_rfl fun u ↦ by
          have hu : u = 0 := Subsingleton.elim _ _; subst hu; simp) (lbNorm_nonneg _ _ _)
        refine ⟨ψ, hψc.isLBounded, hψ_comp, ?_⟩
        rw [hψ0, h0, zero_add]
        exact hε
    · let θ : ℝ := lbNorm S_P S_E φ + ε / 2
      have hθ_pos : 0 < θ := by dsimp [θ]; linarith [lbNorm_nonneg S_P S_E φ]
      let c : 𝕜 := ((θ⁻¹ : ℝ) : 𝕜)
      have hcnorm : ‖c‖ = θ⁻¹ := by
        rw [RCLike.norm_ofReal, abs_of_pos (inv_pos.mpr hθ_pos)]
      have hφ_scaled_lt : lbNorm S_P S_E (c • φ) < 1 := by
        rw [lbNorm_smul c hφb, hcnorm, inv_mul_lt_iff₀ hθ_pos, mul_one]
        dsimp [θ]; linarith
      obtain ⟨ψ₀, hψ₀c, hψ₀_comp⟩ := h S_G S_E τ (c • φ) hτ (hφb.smul c) hφ_scaled_lt
      let d : 𝕜 := (θ : 𝕜)
      have hdnorm : ‖d‖ = θ := by rw [RCLike.norm_ofReal, abs_of_pos hθ_pos]
      have hdc : d * c = 1 := by dsimp [d, c]; norm_cast; exact mul_inv_cancel₀ hθ_pos.ne'
      let ψ : P →ₗ[𝕜] G := d • ψ₀
      refine ⟨ψ, hψ₀c.isLBounded.smul d, ?_, ?_⟩
      · ext x
        simp only [ψ, LinearMap.comp_apply, LinearMap.smul_apply, map_smul]
        have hx := LinearMap.congr_fun hψ₀_comp x
        simp only [LinearMap.comp_apply, LinearMap.smul_apply] at hx
        rw [hx, smul_smul, hdc, one_smul]
      · rw [lbNorm_smul d hψ₀c.isLBounded, hdnorm]
        calc θ * lbNorm S_P S_G ψ₀ ≤ θ * 1 := mul_le_mul_of_nonneg_left hψ₀c.lbNorm_le_one hθ_pos.le
          _ = lbNorm S_P S_E φ + ε / 2 := mul_one _
          _ < lbNorm S_P S_E φ + ε := by linarith

variable {G E : Type*} [AddCommGroup G] [Module 𝕜 G] [AddCommGroup E] [Module 𝕜 E]

/-- An `L`-contractive operator `σ : G → E` is a **retraction** if it admits an `L`-contractive
right inverse. -/
def IsRetraction (S_G : LSpace 𝕜 L G) (S_E : LSpace 𝕜 L E) (σ : G →ₗ[𝕜] E) : Prop :=
  IsLContractive S_G S_E σ ∧ ∃ ρ : E →ₗ[𝕜] G, IsLContractive S_E S_G ρ ∧ σ.comp ρ = LinearMap.id

/-- Definitional equality for `IsRetraction`. -/
theorem isRetraction_def (S_G : LSpace 𝕜 L G) (S_E : LSpace 𝕜 L E) (σ : G →ₗ[𝕜] E) :
    IsRetraction S_G S_E σ =
      (IsLContractive S_G S_E σ ∧
        ∃ ρ : E →ₗ[𝕜] G, IsLContractive S_E S_G ρ ∧ σ.comp ρ = LinearMap.id) := by
  unfold IsRetraction; rfl

/-- An `L`-contractive operator `σ : G → E` is a **near-retraction** if for every `ε > 0` it
admits a right inverse `ρ` with `‖ρ‖_{Lb} < 1 + ε`. -/
def IsNearRetraction (S_G : LSpace 𝕜 L G) (S_E : LSpace 𝕜 L E) (σ : G →ₗ[𝕜] E) : Prop :=
  IsLContractive S_G S_E σ ∧
    ∀ ε > 0, ∃ ρ : E →ₗ[𝕜] G, IsLBounded S_E S_G ρ ∧ lbNorm S_E S_G ρ < 1 + ε ∧
      σ.comp ρ = LinearMap.id

/-- Definitional equality for `IsNearRetraction`. -/
theorem isNearRetraction_def (S_G : LSpace 𝕜 L G) (S_E : LSpace 𝕜 L E) (σ : G →ₗ[𝕜] E) :
    IsNearRetraction S_G S_E σ =
      (IsLContractive S_G S_E σ ∧
        ∀ ε > 0, ∃ ρ : E →ₗ[𝕜] G, IsLBounded S_E S_G ρ ∧ lbNorm S_E S_G ρ < 1 + ε ∧
          σ.comp ρ = LinearMap.id) := by
  unfold IsNearRetraction; rfl

/-- `E` is a **retract** of `G` if there exists a retraction `σ : G → E`. -/
def IsRetract (S_E : LSpace 𝕜 L E) (S_G : LSpace 𝕜 L G) : Prop :=
  ∃ σ : G →ₗ[𝕜] E, IsRetraction S_G S_E σ

/-- Definitional equality for `IsRetract`. -/
theorem isRetract_def (S_E : LSpace 𝕜 L E) (S_G : LSpace 𝕜 L G) :
    IsRetract S_E S_G = (∃ σ : G →ₗ[𝕜] E, IsRetraction S_G S_E σ) := by
  unfold IsRetract; rfl

/-- `E` is a **near-retract** of `G` if there exists a near-retraction `σ : G → E`. -/
def IsNearRetract (S_E : LSpace 𝕜 L E) (S_G : LSpace 𝕜 L G) : Prop :=
  ∃ σ : G →ₗ[𝕜] E, IsNearRetraction S_G S_E σ

/-- Definitional equality for `IsNearRetract`. -/
theorem isNearRetract_def (S_E : LSpace 𝕜 L E) (S_G : LSpace 𝕜 L G) :
    IsNearRetract S_E S_G = (∃ σ : G →ₗ[𝕜] E, IsNearRetraction S_G S_E σ) := by
  unfold IsNearRetract; rfl

/-- `E` is an **`L`-direct summand** of `G` if it is `L`-isometrically isomorphic to a
contractively `L`-complemented subspace `F ≤ G`. -/
def IsLDirectSummand (S_E : LSpace 𝕜 L E) (S_G : LSpace 𝕜 L G) : Prop :=
  ∃ (F : Submodule 𝕜 G) (e : E ≃ₗ[𝕜] F) (Q : G →ₗ[𝕜] F),
    IsLIsometric S_E (S_G.subspace F) e.toLinearMap ∧
    IsLContractive S_G (S_G.subspace F) Q ∧ ∀ y : F, Q y = y

/-- Definitional equality for `IsLDirectSummand`. -/
theorem isLDirectSummand_def (S_E : LSpace 𝕜 L E) (S_G : LSpace 𝕜 L G) :
    IsLDirectSummand S_E S_G =
      (∃ (F : Submodule 𝕜 G) (e : E ≃ₗ[𝕜] F) (Q : G →ₗ[𝕜] F),
        IsLIsometric S_E (S_G.subspace F) e.toLinearMap ∧
        IsLContractive S_G (S_G.subspace F) Q ∧ ∀ y : F, Q y = y) := by
  unfold IsLDirectSummand; rfl

/-- `E` is an **almost `L`-direct summand** of `G` if for every `ε > 0` there is a subspace
`F ≤ G`, a projection `Q : G → F` with `‖Q‖_{Lb} < 1 + ε`, and an isomorphism `I : E ≃ F` with
`‖I‖_{Lb}, ‖I⁻¹‖_{Lb} < 1 + ε`. -/
def IsAlmostLDirectSummand (S_E : LSpace 𝕜 L E) (S_G : LSpace 𝕜 L G) : Prop :=
  ∀ ε > 0, ∃ (F : Submodule 𝕜 G) (Q : G →ₗ[𝕜] F) (I : E ≃ₗ[𝕜] F),
    IsLBounded S_G (S_G.subspace F) Q ∧ lbNorm S_G (S_G.subspace F) Q < 1 + ε ∧
    (∀ y : F, Q y = y) ∧
    IsLBounded S_E (S_G.subspace F) I.toLinearMap ∧
    IsLBounded (S_G.subspace F) S_E I.symm.toLinearMap ∧
    lbNorm S_E (S_G.subspace F) I.toLinearMap < 1 + ε ∧
    lbNorm (S_G.subspace F) S_E I.symm.toLinearMap < 1 + ε

/-- Definitional equality for `IsAlmostLDirectSummand`. -/
theorem isAlmostLDirectSummand_def (S_E : LSpace 𝕜 L E) (S_G : LSpace 𝕜 L G) :
    IsAlmostLDirectSummand S_E S_G =
      (∀ ε > 0, ∃ (F : Submodule 𝕜 G) (Q : G →ₗ[𝕜] F) (I : E ≃ₗ[𝕜] F),
        IsLBounded S_G (S_G.subspace F) Q ∧ lbNorm S_G (S_G.subspace F) Q < 1 + ε ∧
        (∀ y : F, Q y = y) ∧
        IsLBounded S_E (S_G.subspace F) I.toLinearMap ∧
        IsLBounded (S_G.subspace F) S_E I.symm.toLinearMap ∧
        lbNorm S_E (S_G.subspace F) I.toLinearMap < 1 + ε ∧
        lbNorm (S_G.subspace F) S_E I.symm.toLinearMap < 1 + ε) := by
  unfold IsAlmostLDirectSummand; rfl

private lemma exists_almostSummand_of_rightInv {S_E : LSpace 𝕜 L E} {S_G : LSpace 𝕜 L G}
    {ε : ℝ} (hε : 0 < ε) {σ : G →ₗ[𝕜] E} {ρ : E →ₗ[𝕜] G}
    (hσc : IsLContractive S_G S_E σ) (hρb : IsLBounded S_E S_G ρ)
    (hρnorm : lbNorm S_E S_G ρ < 1 + ε) (hcomp : σ.comp ρ = LinearMap.id) :
    ∃ (F : Submodule 𝕜 G) (Q : G →ₗ[𝕜] F) (I : E ≃ₗ[𝕜] F),
      IsLBounded S_G (S_G.subspace F) Q ∧ lbNorm S_G (S_G.subspace F) Q < 1 + ε ∧
      (∀ y : F, Q y = y) ∧
      IsLBounded S_E (S_G.subspace F) I.toLinearMap ∧
      IsLBounded (S_G.subspace F) S_E I.symm.toLinearMap ∧
      lbNorm S_E (S_G.subspace F) I.toLinearMap < 1 + ε ∧
      lbNorm (S_G.subspace F) S_E I.symm.toLinearMap < 1 + ε := by
  let F : Submodule 𝕜 G := LinearMap.range ρ
  have hinj : Function.Injective ρ := fun x y hxy ↦
    (LinearMap.congr_fun hcomp x).symm.trans
      ((congrArg σ hxy).trans (LinearMap.congr_fun hcomp y))
  let I : E ≃ₗ[𝕜] F := LinearEquiv.ofInjective ρ hinj
  let Q : G →ₗ[𝕜] F := LinearMap.codRestrict F (ρ.comp σ) fun x ↦ ⟨σ x, rfl⟩
  have hI_sub : F.subtype.comp I.toLinearMap = ρ := by ext x; rfl
  have hQ_sub : F.subtype.comp Q = ρ.comp σ := by ext x; rfl
  have hIinv_eq : I.symm.toLinearMap = σ.comp F.subtype := by
    apply LinearMap.ext
    rintro ⟨y, x, rfl⟩
    have hx : (⟨ρ x, x, rfl⟩ : F) = I x := rfl
    have hcomp_x : σ (ρ x) = x := LinearMap.congr_fun hcomp x
    change I.symm ⟨ρ x, x, rfl⟩ = σ (ρ x)
    rw [hx, I.symm_apply_apply, hcomp_x]
  rw [isLBounded_def] at hρb
  obtain ⟨C, hC, hρC⟩ := hρb
  have hρb' : IsLBounded S_E S_G ρ := (isLBounded_def S_E S_G ρ).mpr ⟨C, hC, hρC⟩
  have hIb : IsLBounded S_E (S_G.subspace F) I.toLinearMap := by
    rw [isLBounded_def]
    refine ⟨C, hC, fun u ↦ ?_⟩
    rw [S_G.subspace_tensorNorm, ← lTensorMap_def, ← LinearMap.comp_apply, ← lTensorMap_comp,
      hI_sub]
    exact hρC u
  have hInorm : lbNorm S_E (S_G.subspace F) I.toLinearMap < 1 + ε := by
    refine lt_of_le_of_lt (lbNorm_le (lbNorm_nonneg S_E S_G ρ) fun u ↦ ?_) hρnorm
    rw [S_G.subspace_tensorNorm, ← lTensorMap_def, ← LinearMap.comp_apply, ← lTensorMap_comp,
      hI_sub]
    exact tensorNorm_lTensor_le hρb' u
  have hIinv_contr : IsLContractive (S_G.subspace F) S_E I.symm.toLinearMap := by
    rw [isLContractive_def, hIinv_eq]
    intro u
    rw [lTensorMap_comp, LinearMap.comp_apply, S_G.subspace_tensorNorm]
    rw [isLContractive_def] at hσc
    simpa [lTensorMap_def] using hσc (lTensorMap L F.subtype u)
  have hQb : IsLBounded S_G (S_G.subspace F) Q := by
    rw [isLBounded_def]
    refine ⟨C, hC, fun u ↦ ?_⟩
    rw [S_G.subspace_tensorNorm, ← lTensorMap_def, ← LinearMap.comp_apply, ← lTensorMap_comp,
      hQ_sub, lTensorMap_comp, LinearMap.comp_apply]
    rw [isLContractive_def] at hσc
    exact (hρC _).trans (mul_le_mul_of_nonneg_left (hσc u) hC)
  have hQnorm : lbNorm S_G (S_G.subspace F) Q < 1 + ε := by
    refine lt_of_le_of_lt (lbNorm_le (lbNorm_nonneg S_E S_G ρ) fun u ↦ ?_) hρnorm
    rw [S_G.subspace_tensorNorm, ← lTensorMap_def, ← LinearMap.comp_apply, ← lTensorMap_comp,
      hQ_sub, lTensorMap_comp, LinearMap.comp_apply]
    rw [isLContractive_def] at hσc
    exact (tensorNorm_lTensor_le hρb' _).trans
      (mul_le_mul_of_nonneg_left (hσc u) (lbNorm_nonneg S_E S_G ρ))
  refine ⟨F, Q, I, hQb, hQnorm, ?_, hIb, hIinv_contr.isLBounded, hInorm,
    lt_of_le_of_lt hIinv_contr.lbNorm_le_one (by linarith)⟩
  rintro ⟨y, x, rfl⟩
  apply Subtype.ext
  have hcomp_x : σ (ρ x) = x := LinearMap.congr_fun hcomp x
  change ρ (σ (ρ x)) = ρ x
  rw [hcomp_x]

/-- `E` is a retract of `G` iff `E` is an `L`-direct summand of `G` (Section 1, post-Def 1.6). -/
theorem isRetract_iff_isLDirectSummand {S_E : LSpace 𝕜 L E} {S_G : LSpace 𝕜 L G} :
    IsRetract S_E S_G ↔ IsLDirectSummand S_E S_G := by
  constructor
  · rintro ⟨σ, hσc, ρ, hρc, hcomp⟩
    let F : Submodule 𝕜 G := LinearMap.range ρ
    have hinj : Function.Injective ρ := fun x y hxy ↦
      (LinearMap.congr_fun hcomp x).symm.trans
        ((congrArg σ hxy).trans (LinearMap.congr_fun hcomp y))
    let e : E ≃ₗ[𝕜] F := LinearEquiv.ofInjective ρ hinj
    let Q : G →ₗ[𝕜] F := LinearMap.codRestrict F (ρ.comp σ) fun x ↦ ⟨σ x, rfl⟩
    have he_sub : F.subtype.comp e.toLinearMap = ρ := by ext x; rfl
    have hq_sub : F.subtype.comp Q = ρ.comp σ := by ext x; rfl
    refine ⟨F, e, Q, ?_, ?_, ?_⟩
    · rw [isLIsometric_def]
      intro u
      rw [S_G.subspace_tensorNorm, ← lTensorMap_def, ← LinearMap.comp_apply, ← lTensorMap_comp,
        he_sub]
      rw [isLContractive_def] at hσc hρc
      refine le_antisymm (hρc u) ?_
      have hsr : u = lTensorMap L σ (lTensorMap L ρ u) := by
        rw [← LinearMap.comp_apply, ← lTensorMap_comp, hcomp, lTensorMap_id, LinearMap.id_apply]
      conv_lhs => rw [hsr]
      exact hσc (lTensorMap L ρ u)
    · rw [isLContractive_def]
      intro u
      rw [S_G.subspace_tensorNorm, ← lTensorMap_def, ← LinearMap.comp_apply, ← lTensorMap_comp,
        hq_sub, lTensorMap_comp, LinearMap.comp_apply]
      rw [isLContractive_def] at hσc hρc
      exact (hρc _).trans (hσc u)
    · rintro ⟨y, hy⟩
      obtain ⟨x, rfl⟩ := hy
      apply Subtype.ext
      have hcomp_x : σ (ρ x) = x := LinearMap.congr_fun hcomp x
      change ρ (σ (ρ x)) = ρ x
      rw [hcomp_x]
  · rintro ⟨F, e, Q, he, hQ, hQfix⟩
    let σ : G →ₗ[𝕜] E := e.symm.toLinearMap.comp Q
    let ρ : E →ₗ[𝕜] G := F.subtype.comp e.toLinearMap
    refine ⟨σ, ?_, ρ, ?_, ?_⟩
    · rw [isLContractive_def]
      intro u
      rw [lTensorMap_comp, LinearMap.comp_apply]
      have hes := he.symm
      rw [isLIsometric_def] at hes
      rw [isLContractive_def] at hQ
      exact (hes (lTensorMap L Q u)).le.trans (hQ u)
    · rw [isLContractive_def]
      intro u
      rw [lTensorMap_comp, LinearMap.comp_apply, lTensorMap_def, ← S_G.subspace_tensorNorm]
      rw [isLIsometric_def] at he
      exact (he u).le
    · ext x
      have hx : Q (e x : G) = e x := hQfix (e x)
      change e.symm (Q (e x : G)) = x
      rw [hx, e.symm_apply_apply]

/-- Every near-retract of `G` is an almost `L`-direct summand of `G`. -/
theorem IsNearRetract.isAlmostLDirectSummand {S_E : LSpace 𝕜 L E} {S_G : LSpace 𝕜 L G}
    (h : IsNearRetract S_E S_G) : IsAlmostLDirectSummand S_E S_G := by
  intro ε hε
  obtain ⟨σ, hσc, hnear⟩ := h
  obtain ⟨ρ, hρb, hρnorm, hcomp⟩ := hnear ε hε
  exact exists_almostSummand_of_rightInv hε hσc hρb hρnorm hcomp

/-- Alternative characterization of almost `L`-direct summands (Section 1, post-Def 1.6): `E` is
an almost `L`-direct summand of `G` iff for every `ε > 0` there is an `L`-contractive operator
`G → E` admitting a right inverse `ρ` with `‖ρ‖_{Lb} < 1 + ε`. -/
theorem isAlmostLDirectSummand_iff {S_E : LSpace 𝕜 L E} {S_G : LSpace 𝕜 L G} :
    IsAlmostLDirectSummand S_E S_G ↔
      ∀ ε > 0, ∃ (σ : G →ₗ[𝕜] E) (ρ : E →ₗ[𝕜] G),
        IsLContractive S_G S_E σ ∧ IsLBounded S_E S_G ρ ∧
          lbNorm S_E S_G ρ < 1 + ε ∧ σ.comp ρ = LinearMap.id := by
  constructor
  · intro halm ε hε
    let t : ℝ := min 1 (ε / 8)
    have ht0 : 0 < t := lt_min zero_lt_one (by linarith)
    have ht1 : t ≤ 1 := min_le_left _ _
    have ht2 : t ≤ ε / 8 := min_le_right _ _
    have hδ_cube : (1 + t) ^ 3 < 1 + ε := by
      have hmul : t * (3 + 3 * t + t ^ 2) ≤ t * 7 := by
        nlinarith [sq_nonneg t]
      calc (1 + t) ^ 3 = 1 + t * (3 + 3 * t + t ^ 2) := by ring
        _ ≤ 1 + t * 7 := by linarith
        _ ≤ 1 + (ε / 8) * 7 := by linarith
        _ < 1 + ε := by linarith
    obtain ⟨F, Q, I, hQb, hQnorm, hQfix, hIb, hIinvb, hInorm, hIinvnorm⟩ := halm t ht0
    let C : ℝ := (1 + t) ^ 2
    have hCpos : 0 < C := by positivity
    let c : 𝕜 := ((C⁻¹ : ℝ) : 𝕜)
    have hcnorm : ‖c‖ = C⁻¹ := by rw [RCLike.norm_ofReal, abs_of_pos (inv_pos.mpr hCpos)]
    let d : 𝕜 := (C : 𝕜)
    have hdnorm : ‖d‖ = C := by rw [RCLike.norm_ofReal, abs_of_pos hCpos]
    have hdc : d * c = 1 := by dsimp [d, c]; norm_cast; exact mul_inv_cancel₀ hCpos.ne'
    let σ : G →ₗ[𝕜] E := c • (I.symm.toLinearMap.comp Q)
    let ρ : E →ₗ[𝕜] G := d • (F.subtype.comp I.toLinearMap)
    have hFsub : IsLBounded (S_G.subspace F) S_G F.subtype := by
      rw [isLBounded_def]; exact ⟨1, zero_le_one, fun u ↦ by simp [lTensorMap_def]⟩
    have hFIb : IsLBounded S_E S_G (F.subtype.comp I.toLinearMap) := hFsub.comp hIb
    refine ⟨σ, ρ, ?_, hFIb.smul d, ?_, ?_⟩
    · rw [isLContractive_iff]
      have hIQb : IsLBounded S_G S_E (I.symm.toLinearMap.comp Q) := hIinvb.comp hQb
      refine ⟨hIQb.smul c, ?_⟩
      rw [lbNorm_smul c hIQb, hcnorm, inv_mul_le_one₀ hCpos]
      calc lbNorm S_G S_E (I.symm.toLinearMap.comp Q)
          ≤ lbNorm (S_G.subspace F) S_E I.symm.toLinearMap * lbNorm S_G (S_G.subspace F) Q :=
            lbNorm_comp_le hIinvb hQb
        _ ≤ (1 + t) * (1 + t) :=
            mul_le_mul hIinvnorm.le hQnorm.le (lbNorm_nonneg _ _ _) (by linarith)
        _ = C := by ring
    · rw [lbNorm_smul d hFIb, hdnorm]
      have hFInorm : lbNorm S_E S_G (F.subtype.comp I.toLinearMap) ≤
          lbNorm S_E (S_G.subspace F) I.toLinearMap := by
        refine lbNorm_le (lbNorm_nonneg _ _ _) fun u ↦ ?_
        rw [lTensorMap_comp, LinearMap.comp_apply, lTensorMap_def, ← S_G.subspace_tensorNorm]
        exact tensorNorm_lTensor_le hIb u
      calc C * lbNorm S_E S_G (F.subtype.comp I.toLinearMap)
          ≤ C * lbNorm S_E (S_G.subspace F) I.toLinearMap :=
            mul_le_mul_of_nonneg_left hFInorm hCpos.le
        _ ≤ C * (1 + t) := mul_le_mul_of_nonneg_left hInorm.le hCpos.le
        _ = (1 + t) ^ 3 := by simp only [C]; ring
        _ < 1 + ε := hδ_cube
    · ext x
      have hx : Q (I x : G) = I x := hQfix (I x)
      simp only [σ, ρ, LinearMap.comp_apply, LinearMap.smul_apply, map_smul, LinearMap.id_apply,
        smul_smul, hdc, one_smul]
      change I.symm (Q (I x : G)) = x
      rw [hx, I.symm_apply_apply]
  · intro h ε hε
    obtain ⟨σ, ρ, hσc, hρb, hρnorm, hcomp⟩ := h ε hε
    exact exists_almostSummand_of_rightInv hε hσc hρb hρnorm hcomp

/-- A retract of a metrically projective `L`-space is metrically projective. -/
theorem IsRetract.isMetricallyProjective {P : Type uP} {P₀ : Type uP₀}
    [AddCommGroup P] [Module 𝕜 P] [AddCommGroup P₀] [Module 𝕜 P₀]
    {S_P : LSpace 𝕜 L P} {S_P0 : LSpace 𝕜 L P₀}
    (hret : IsRetract S_P S_P0) (hp0 : IsMetricallyProjective.{u𝕜, uL, uP₀, v, w} S_P0) :
    IsMetricallyProjective.{u𝕜, uL, uP, v, w} S_P := by
  rw [isMetricallyProjective_iff]
  obtain ⟨σ, hσc, ρ, hρc, hcomp⟩ := hret
  intro G E _ _ _ _ S_G S_E τ φ hτ hφc
  have hφσ : IsLContractive S_P0 S_E (φ.comp σ) := hφc.comp hσc
  obtain ⟨ψ₀, hψ₀c, hψ₀_comp⟩ :=
    (isMetricallyProjective_iff S_P0).mp hp0 S_G S_E τ (φ.comp σ) hτ hφσ
  refine ⟨ψ₀.comp ρ, hψ₀c.comp hρc, ?_⟩
  rw [← LinearMap.comp_assoc, hψ₀_comp, LinearMap.comp_assoc, hcomp, LinearMap.comp_id]

private lemma isExtremelyProjective_of_approx_rightInv {P : Type uP} {P₀ : Type uP₀}
    [AddCommGroup P] [Module 𝕜 P] [AddCommGroup P₀] [Module 𝕜 P₀]
    {S_P : LSpace 𝕜 L P} {S_P0 : LSpace 𝕜 L P₀}
    (happrox : ∀ ε > 0, ∃ (σ : P₀ →ₗ[𝕜] P) (ρ : P →ₗ[𝕜] P₀),
      IsLContractive S_P0 S_P σ ∧ IsLBounded S_P S_P0 ρ ∧
        lbNorm S_P S_P0 ρ < 1 + ε ∧ σ.comp ρ = LinearMap.id)
    (hp0 : IsExtremelyProjective.{u𝕜, uL, uP₀, v, w} S_P0) :
    IsExtremelyProjective.{u𝕜, uL, uP, v, w} S_P := by
  rw [isExtremelyProjective_iff]
  intro G E _ _ _ _ S_G S_E τ φ hτ hφb hφlt
  let lam : ℝ := (lbNorm S_P S_E φ + 1) / 2
  have hlam_gt : lbNorm S_P S_E φ < lam := by dsimp [lam]; linarith
  have hlam_lt : lam < 1 := by dsimp [lam]; linarith
  have hlam_pos : 0 < lam := by dsimp [lam]; linarith [lbNorm_nonneg S_P S_E φ]
  have hε_pos : 0 < 1 / lam - 1 := by rw [sub_pos, one_lt_div hlam_pos]; exact hlam_lt
  obtain ⟨σ, ρ, hσc, hρb, hρnorm, hcomp⟩ := happrox (1 / lam - 1) hε_pos
  have hρ_lt : lbNorm S_P S_P0 ρ < 1 / lam := by linarith
  have hφσb : IsLBounded S_P0 S_E (φ.comp σ) := hφb.comp hσc.isLBounded
  have hφσ_lt : lbNorm S_P0 S_E (φ.comp σ) < lam := by
    calc lbNorm S_P0 S_E (φ.comp σ)
        ≤ lbNorm S_P S_E φ * lbNorm S_P0 S_P σ := lbNorm_comp_le hφb hσc.isLBounded
      _ ≤ lbNorm S_P S_E φ * 1 :=
          mul_le_mul_of_nonneg_left hσc.lbNorm_le_one (lbNorm_nonneg _ _ _)
      _ = lbNorm S_P S_E φ := mul_one _
      _ < lam := hlam_gt
  obtain ⟨ψ₀, hψ₀b, hψ₀_comp, hψ₀_lt⟩ :=
    hp0 S_G S_E τ (φ.comp σ) (sub_pos.mpr hφσ_lt) hτ hφσb
  have hψ₀_lam : lbNorm S_P0 S_G ψ₀ < lam := by linarith
  refine ⟨ψ₀.comp ρ, (isLContractive_iff _ _ _).mpr ⟨hψ₀b.comp hρb, ?_⟩, ?_⟩
  · calc lbNorm S_P S_G (ψ₀.comp ρ)
        ≤ lbNorm S_P0 S_G ψ₀ * lbNorm S_P S_P0 ρ := lbNorm_comp_le hψ₀b hρb
      _ ≤ lam * (1 / lam) :=
          mul_le_mul hψ₀_lam.le hρ_lt.le (lbNorm_nonneg _ _ _) hlam_pos.le
      _ = 1 := mul_one_div_cancel hlam_pos.ne'
  · rw [← LinearMap.comp_assoc, hψ₀_comp, LinearMap.comp_assoc, hcomp, LinearMap.comp_id]

/-- A near-retract of an extremely projective `L`-space is extremely projective. -/
theorem IsNearRetract.isExtremelyProjective {P : Type uP} {P₀ : Type uP₀}
    [AddCommGroup P] [Module 𝕜 P] [AddCommGroup P₀] [Module 𝕜 P₀]
    {S_P : LSpace 𝕜 L P} {S_P0 : LSpace 𝕜 L P₀}
    (hnear : IsNearRetract S_P S_P0) (hp0 : IsExtremelyProjective.{u𝕜, uL, uP₀, v, w} S_P0) :
    IsExtremelyProjective.{u𝕜, uL, uP, v, w} S_P := by
  obtain ⟨σ, hσc, hinv⟩ := hnear
  exact isExtremelyProjective_of_approx_rightInv
    (fun ε hε ↦ let ⟨ρ, hρb, hρn, hc⟩ := hinv ε hε; ⟨σ, ρ, hσc, hρb, hρn, hc⟩) hp0

/-- Any almost `L`-direct summand of an extremely projective `L`-space is extremely projective. -/
theorem IsAlmostLDirectSummand.isExtremelyProjective {P : Type uP} {P₀ : Type uP₀}
    [AddCommGroup P] [Module 𝕜 P] [AddCommGroup P₀] [Module 𝕜 P₀]
    {S_P : LSpace 𝕜 L P} {S_P0 : LSpace 𝕜 L P₀}
    (halm : IsAlmostLDirectSummand S_P S_P0)
    (hp0 : IsExtremelyProjective.{u𝕜, uL, uP₀, v, w} S_P0) :
    IsExtremelyProjective.{u𝕜, uL, uP, v, w} S_P :=
  isExtremelyProjective_of_approx_rightInv (isAlmostLDirectSummand_iff.mp halm) hp0

end ProjectivityAndRetracts

end Papers.arxiv_2109_01786

end

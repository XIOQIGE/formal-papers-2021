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

public import PaperLib.Analysis.NormedSpace.L1DirectSum.Defs
public import PaperLib.Analysis.NormedSpace.L1DirectSum.Theory
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.MeasureTheory.Function.LpSpace.Indicator
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Papers.arxiv_2109_01786.Defs
public import TauCeti.Analysis.Normed.Module.TensorProduct.InjectiveSeminorm

import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.MeasureTheory.Function.SimpleFuncDenseLp
import TauCeti.Analysis.Normed.Module.TensorProduct.Isometry
import TauCeti.Analysis.Normed.Module.TensorProduct.Map

/-!
# Minimal `L`-Spaces, $\ell^1$-Direct Sums of `L`-Spaces, and Bochner `L_1(\mu; G)` `L`-Spaces

This module constructs the three fundamental `L`-space constructions used throughout Sections 2–3
of Helemskii and Oikhberg (*Free and projective generalized multinormed spaces*,
arXiv:2109.01786v1):

1. **Minimal `L`-spaces** (`minLSpace 𝕜 L X`): the injective tensor seminorm
   `TensorProduct.injectiveSeminorm 𝕜 L X` on `L ⊗[𝕜] X`, together with its induced-norm agreement
   and `L`-boundedness/contractivity/isometry criteria for operators into `minLSpace`.
2. **$\ell^1$-direct sums of `L`-spaces** (`l1DirectSumLSpace S`): the algebraic $\ell^1$-direct
   sum `L1DirectSum 𝕜 X` equipped with the norm `∑' i, (S i).tensorNorm u_i` on
   `L ⊗[𝕜] L1DirectSum 𝕜 X`, together with `L`-isometry of coordinate inclusions, universal
   coproduct properties in `L`-contractive and `L`-bounded operators, Equation (2.4)
   (`comp_coprodLM`), and Equation (2.5) (`lbNorm_coprodLM_eq_ciSup`).
3. **Bochner $L_1(\mu; G)$ `L`-spaces** (`bochnerL1LSpace 𝕜 μ G`): the `L`-space structure on a
   normed space `G` over `L = Lp 𝕜 1 μ` induced by the embedding `Lp 𝕜 1 μ ⊗[𝕜] G → Lp G 1 μ`,
   used in Remark `r:coisometries`.

## Main declarations

- `Papers.arxiv_2109_01786.minLSpace`: minimal `L`-space structure `MIN(X)`.
- `Papers.arxiv_2109_01786.l1DirectSumLSpace`: `⊕_1`-sum of a family of `L`-spaces on
  `L1DirectSum 𝕜 X`.
- `Papers.arxiv_2109_01786.bochnerMap`,
  `Papers.arxiv_2109_01786.bochnerL1LSpace`: Bochner `L_1(μ; G)` `L`-space structure.

## Source correspondence

- Section 2 (`minLSpace` / `MIN`): `minLSpace`, `minLSpace_tensorNorm`, `minLSpace_norm`,
  `isLBounded_minLSpace_of_norm_le`, `isLContractive_minLSpace_minLSpace`,
  `isLIsometric_minLSpace_minLSpace`.
- Section 2 (`l1DirectSumLSpace` and Eqs. (2.4)–(2.5)): `l1DirectSumLSpace`,
  `single_isLIsometric`, `isLBounded_coprodLM`, `isLContractive_coprodLM`,
  `isLContractive_coprodLM_iff`, `comp_coprodLM`, `lbNorm_coprodLM_eq_ciSup`.
- Section 3 (`\label{r:coisometries}` $L_1(G)$ structure): `bochnerL1LSpace`,
  `bochnerL1LSpace_norm`, `bochnerL1LSpace_norm_sum_indicatorConst`,
  `bochnerL1LSpace_tensorNorm_eq_integral`, `isLBounded_bochnerL1LSpace`.

## Formalization Notes

None in this section.
-/

public section

noncomputable section

open MeasureTheory
open scoped BigOperators DirectSum ENNReal TensorProduct

namespace Papers.arxiv_2109_01786

open NormedSpace (L1DirectSum)

private theorem exists_unit_vector_local (𝕜 L : Type*) [RCLike 𝕜] [NormedAddCommGroup L]
    [NormedSpace 𝕜 L] [Nontrivial L] : ∃ ξ : L, ‖ξ‖ = 1 := by
  obtain ⟨x, hx⟩ := exists_ne (0 : L)
  have hxnorm : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr hx
  refine ⟨(‖x‖⁻¹ : 𝕜) • x, ?_⟩
  rw [norm_smul, norm_inv, RCLike.norm_ofReal, abs_of_pos (norm_pos_iff.mpr hx),
    inv_mul_cancel₀ hxnorm]

section MinLSpace

variable (𝕜 L X : Type*) [RCLike 𝕜] [NormedAddCommGroup L] [NormedSpace 𝕜 L]
  [NormedAddCommGroup X] [NormedSpace 𝕜 X]

private theorem rTensor_eq_tensorProduct_map (a : L →L[𝕜] L) (u : L ⊗[𝕜] X) :
    LinearMap.rTensor X a.toLinearMap u =
      TensorProduct.map a.toLinearMap (LinearMap.id : X →ₗ[𝕜] X) u := by
  induction u using TensorProduct.inductionOn with
  | tmul ξ x => rfl
  | add u₁ u₂ h₁ h₂ => simp only [map_add, h₁, h₂]

/-- The **minimal `L`-space structure** `MIN(X)` on a normed `𝕜`-vector space `X`, equipping
`L ⊗[𝕜] X` with the injective tensor norm `TensorProduct.injectiveSeminorm 𝕜 L X`. -/
def minLSpace : LSpace 𝕜 L X where
  tensorNorm := TensorProduct.injectiveSeminorm 𝕜 L X
  eq_zero_of_tensorNorm_eq_zero {u} hu := TensorProduct.injectiveSeminorm_eq_zero_iff.mp hu
  tensorNorm_rTensor_le a u := by
    rw [rTensor_eq_tensorProduct_map]
    change TensorProduct.injectiveSeminorm 𝕜 L X
        (TensorProduct.map a.toLinearMap (ContinuousLinearMap.id 𝕜 X).toLinearMap u) ≤
      ‖a‖ * TensorProduct.injectiveSeminorm 𝕜 L X u
    refine (TensorProduct.injectiveSeminorm_map_le a (ContinuousLinearMap.id 𝕜 X) u).trans ?_
    have hid : ‖ContinuousLinearMap.id 𝕜 X‖ ≤ 1 :=
      ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ by simp
    have hnn : 0 ≤ TensorProduct.injectiveSeminorm 𝕜 L X u := apply_nonneg _ _
    calc ‖a‖ * ‖ContinuousLinearMap.id 𝕜 X‖ * TensorProduct.injectiveSeminorm 𝕜 L X u
        ≤ ‖a‖ * 1 * TensorProduct.injectiveSeminorm 𝕜 L X u :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hid (norm_nonneg a)) hnn
      _ = ‖a‖ * TensorProduct.injectiveSeminorm 𝕜 L X u := by rw [mul_one]

/-- The `tensorNorm` of `minLSpace 𝕜 L X` is `TensorProduct.injectiveSeminorm 𝕜 L X`. -/
@[simp]
theorem minLSpace_tensorNorm :
    (minLSpace 𝕜 L X).tensorNorm = TensorProduct.injectiveSeminorm 𝕜 L X := by
  unfold minLSpace; rfl

/-- When `[Nontrivial L]`, the induced `LSpace.norm` on `minLSpace 𝕜 L X` agrees with `‖·‖`. -/
@[simp]
theorem minLSpace_norm [Nontrivial L] (x : X) : (minLSpace 𝕜 L X).norm x = ‖x‖ := by
  obtain ⟨ξ, hξ⟩ := exists_unit_vector_local 𝕜 L
  rw [(minLSpace 𝕜 L X).norm_eq_tensorNorm hξ x, minLSpace_tensorNorm,
    TensorProduct.injectiveSeminorm_tmul, hξ, one_mul]

variable {𝕜 L X}

private theorem contractStrongDual_lTensorMap_apply {G : Type*} [AddCommGroup G] [Module 𝕜 G]
    (φ : G →ₗ[𝕜] X) (u : L ⊗[𝕜] G) (f : StrongDual 𝕜 L) :
    TensorProduct.contractStrongDual 𝕜 L X (lTensorMap L φ u) f =
      φ (TensorProduct.lid 𝕜 G ((f : L →ₗ[𝕜] 𝕜).rTensor G u)) := by
  induction u using TensorProduct.inductionOn with
  | tmul ξ x =>
      simp only [lTensorMap_tmul, TensorProduct.contractStrongDual_tmul,
        LinearMap.rTensor_tmul, ContinuousLinearMap.coe_coe, TensorProduct.lid_tmul, map_smul]
  | add u₁ u₂ h₁ h₂ =>
      simp only [map_add, add_apply]
      rw [h₁, h₂]

private theorem rTensor_smulRight_eq_tmul_lid {G : Type*} [AddCommGroup G] [Module 𝕜 G]
    (f : StrongDual 𝕜 L) (η : L) (u : L ⊗[𝕜] G) :
    LinearMap.rTensor G (f.smulRight η).toLinearMap u =
      η ⊗ₜ[𝕜] TensorProduct.lid 𝕜 G ((f : L →ₗ[𝕜] 𝕜).rTensor G u) := by
  induction u using TensorProduct.inductionOn with
  | tmul ξ x =>
      simp only [LinearMap.rTensor_tmul, ContinuousLinearMap.coe_coe,
        ContinuousLinearMap.smulRight_apply, TensorProduct.smul_tmul, TensorProduct.lid_tmul]
  | add u₁ u₂ h₁ h₂ => simp only [map_add, TensorProduct.tmul_add, h₁, h₂]

/-- Universal norm bound into a minimal `L`-space: if `φ : G →ₗ[𝕜] X` satisfies
`‖φ x‖ ≤ C * S_G.norm x` for all `x` (when `[Nontrivial L]`), then `φ` is `L`-bounded into
`minLSpace 𝕜 L X` with `lbNorm ≤ C`. -/
theorem tensorNorm_lTensor_minLSpace_le [Nontrivial L] {G : Type*} [AddCommGroup G] [Module 𝕜 G]
    (S_G : LSpace 𝕜 L G) (φ : G →ₗ[𝕜] X) {C : ℝ} (hC0 : 0 ≤ C)
    (hφ : ∀ x : G, ‖φ x‖ ≤ C * S_G.norm x) (u : L ⊗[𝕜] G) :
    (minLSpace 𝕜 L X).tensorNorm (lTensorMap L φ u) ≤ C * S_G.tensorNorm u := by
  rw [minLSpace_tensorNorm]
  rw [TensorProduct.injectiveSeminorm_le_iff_forall_norm_le_one
    (mul_nonneg hC0 (S_G.tensorNorm_nonneg u))]
  intro f g hf hg
  obtain ⟨η, hη⟩ := exists_unit_vector_local 𝕜 L
  let z : G := TensorProduct.lid 𝕜 G ((f : L →ₗ[𝕜] 𝕜).rTensor G u)
  rw [contractStrongDual_lTensorMap_apply]
  let a : L →L[𝕜] L := f.smulRight η
  have ha : ‖a‖ ≤ 1 := by
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun ξ ↦ ?_
    change ‖f ξ • η‖ ≤ 1 * ‖ξ‖
    rw [norm_smul, hη, mul_one, one_mul]
    exact (f.le_opNorm ξ).trans (mul_le_of_le_one_left (norm_nonneg ξ) hf)
  calc ‖g (φ z)‖ ≤ ‖g‖ * ‖φ z‖ := g.le_opNorm (φ z)
    _ ≤ 1 * (C * S_G.norm z) := mul_le_mul hg (hφ z) (norm_nonneg _) zero_le_one
    _ = C * S_G.norm z := one_mul _
    _ = C * S_G.tensorNorm (η ⊗ₜ[𝕜] z) := by rw [S_G.norm_eq_tensorNorm hη z]
    _ = C * S_G.tensorNorm (LinearMap.rTensor G a.toLinearMap u) := by
          rw [rTensor_smulRight_eq_tmul_lid]
    _ ≤ C * (‖a‖ * S_G.tensorNorm u) :=
          mul_le_mul_of_nonneg_left (S_G.tensorNorm_rTensor_le a u) hC0
    _ ≤ C * (1 * S_G.tensorNorm u) := by gcongr
    _ = C * S_G.tensorNorm u := by rw [one_mul]

/-- If `φ : G →ₗ[𝕜] X` is `C`-bounded from `S_G.norm` to `‖·‖` (with `[Nontrivial L]`), then `φ`
is `L`-bounded from `S_G` to `minLSpace 𝕜 L X`. -/
theorem isLBounded_minLSpace_of_norm_le [Nontrivial L] {G : Type*} [AddCommGroup G] [Module 𝕜 G]
    {S_G : LSpace 𝕜 L G} {φ : G →ₗ[𝕜] X} {C : ℝ} (hC0 : 0 ≤ C)
    (hφ : ∀ x : G, ‖φ x‖ ≤ C * S_G.norm x) :
    IsLBounded S_G (minLSpace 𝕜 L X) φ :=
  (isLBounded_def S_G (minLSpace 𝕜 L X) φ).mpr
    ⟨C, hC0, tensorNorm_lTensor_minLSpace_le S_G φ hC0 hφ⟩

/-- Bound on `lbNorm S_G (minLSpace 𝕜 L X) φ` from the pointwise norm bound
`‖φ x‖ ≤ C * S_G.norm x`. -/
theorem lbNorm_minLSpace_le [Nontrivial L] {G : Type*} [AddCommGroup G] [Module 𝕜 G]
    {S_G : LSpace 𝕜 L G} {φ : G →ₗ[𝕜] X} {C : ℝ} (hC0 : 0 ≤ C)
    (hφ : ∀ x : G, ‖φ x‖ ≤ C * S_G.norm x) :
    lbNorm S_G (minLSpace 𝕜 L X) φ ≤ C :=
  lbNorm_le hC0 (tensorNorm_lTensor_minLSpace_le S_G φ hC0 hφ)

/-- Contractive variant: if `∀ x, ‖φ x‖ ≤ S_G.norm x` (with `[Nontrivial L]`), then `φ` is
`L`-contractive into `minLSpace 𝕜 L X`. -/
theorem isLContractive_minLSpace_of_norm_le [Nontrivial L] {G : Type*} [AddCommGroup G]
    [Module 𝕜 G] {S_G : LSpace 𝕜 L G} {φ : G →ₗ[𝕜] X}
    (hφ : ∀ x : G, ‖φ x‖ ≤ S_G.norm x) :
    IsLContractive S_G (minLSpace 𝕜 L X) φ := by
  rw [isLContractive_def]
  intro u
  simpa only [one_mul] using tensorNorm_lTensor_minLSpace_le S_G φ zero_le_one
    (fun x ↦ by simpa only [one_mul] using hφ x) u

/-- Any continuous linear map `φ : G →L[𝕜] X` between normed spaces is `L`-bounded between
`minLSpace 𝕜 L G` and `minLSpace 𝕜 L X` with `lbNorm ≤ ‖φ‖`. -/
theorem isLBounded_minLSpace_minLSpace {G : Type*} [NormedAddCommGroup G] [NormedSpace 𝕜 G]
    (φ : G →L[𝕜] X) :
    IsLBounded (minLSpace 𝕜 L G) (minLSpace 𝕜 L X) φ.toLinearMap := by
  rw [isLBounded_def]
  refine ⟨‖φ‖, norm_nonneg φ, fun u ↦ ?_⟩
  rw [minLSpace_tensorNorm, minLSpace_tensorNorm]
  have hid : (lTensorMap L φ.toLinearMap u) =
      TensorProduct.map (ContinuousLinearMap.id 𝕜 L).toLinearMap φ.toLinearMap u := by
    induction u using TensorProduct.inductionOn with
    | tmul ξ x => simp
    | add u₁ u₂ h₁ h₂ => simp only [map_add, h₁, h₂]
  rw [hid]
  refine (TensorProduct.injectiveSeminorm_map_le (ContinuousLinearMap.id 𝕜 L) φ u).trans ?_
  have h1 : ‖ContinuousLinearMap.id 𝕜 L‖ ≤ 1 :=
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun ξ ↦ by simp
  have hnn : 0 ≤ TensorProduct.injectiveSeminorm 𝕜 L G u := apply_nonneg _ _
  calc ‖ContinuousLinearMap.id 𝕜 L‖ * ‖φ‖ * TensorProduct.injectiveSeminorm 𝕜 L G u
      ≤ 1 * ‖φ‖ * TensorProduct.injectiveSeminorm 𝕜 L G u :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h1 (norm_nonneg φ)) hnn
    _ = ‖φ‖ * TensorProduct.injectiveSeminorm 𝕜 L G u := by rw [one_mul]

/-- `lbNorm` between minimal `L`-spaces is bounded above by the operator norm `‖φ‖`. -/
theorem lbNorm_minLSpace_minLSpace_le {G : Type*} [NormedAddCommGroup G] [NormedSpace 𝕜 G]
    (φ : G →L[𝕜] X) :
    lbNorm (minLSpace 𝕜 L G) (minLSpace 𝕜 L X) φ.toLinearMap ≤ ‖φ‖ := by
  refine lbNorm_le (norm_nonneg φ) fun u ↦ ?_
  rw [minLSpace_tensorNorm, minLSpace_tensorNorm]
  have hid : (lTensorMap L φ.toLinearMap u) =
      TensorProduct.map (ContinuousLinearMap.id 𝕜 L).toLinearMap φ.toLinearMap u := by
    induction u using TensorProduct.inductionOn with
    | tmul ξ x => simp
    | add u₁ u₂ h₁ h₂ => simp only [map_add, h₁, h₂]
  rw [hid]
  refine (TensorProduct.injectiveSeminorm_map_le (ContinuousLinearMap.id 𝕜 L) φ u).trans ?_
  have h1 : ‖ContinuousLinearMap.id 𝕜 L‖ ≤ 1 :=
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun ξ ↦ by simp
  have hnn : 0 ≤ TensorProduct.injectiveSeminorm 𝕜 L G u := apply_nonneg _ _
  calc ‖ContinuousLinearMap.id 𝕜 L‖ * ‖φ‖ * TensorProduct.injectiveSeminorm 𝕜 L G u
      ≤ 1 * ‖φ‖ * TensorProduct.injectiveSeminorm 𝕜 L G u :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h1 (norm_nonneg φ)) hnn
    _ = ‖φ‖ * TensorProduct.injectiveSeminorm 𝕜 L G u := by rw [one_mul]

/-- When `[Nontrivial L]`, `lbNorm (minLSpace 𝕜 L G) (minLSpace 𝕜 L X) φ.toLinearMap = ‖φ‖`. -/
theorem lbNorm_minLSpace_minLSpace_eq [Nontrivial L] {G : Type*} [NormedAddCommGroup G]
    [NormedSpace 𝕜 G] (φ : G →L[𝕜] X) :
    lbNorm (minLSpace 𝕜 L G) (minLSpace 𝕜 L X) φ.toLinearMap = ‖φ‖ := by
  refine le_antisymm (lbNorm_minLSpace_minLSpace_le φ) ?_
  refine ContinuousLinearMap.opNorm_le_bound _ (lbNorm_nonneg _ _ _) fun x ↦ ?_
  have h := (isLBounded_minLSpace_minLSpace (L := L) φ).norm_apply_le x
  simpa only [minLSpace_norm, LinearMap.coe_toAddHom, ContinuousLinearMap.coe_coe] using h

/-- Contractive operators `‖φ‖ ≤ 1` are `L`-contractive between minimal `L`-spaces. -/
theorem isLContractive_minLSpace_minLSpace {G : Type*} [NormedAddCommGroup G] [NormedSpace 𝕜 G]
    {φ : G →L[𝕜] X} (hφ : ‖φ‖ ≤ 1) :
    IsLContractive (minLSpace 𝕜 L G) (minLSpace 𝕜 L X) φ.toLinearMap :=
  (isLContractive_iff _ _ _).mpr
    ⟨isLBounded_minLSpace_minLSpace φ, (lbNorm_minLSpace_minLSpace_le φ).trans hφ⟩

/-- Linear isometries `G →ₗᵢ[𝕜] X` are `L`-isometric between minimal `L`-spaces. -/
theorem isLIsometric_minLSpace_minLSpace {G : Type*} [NormedAddCommGroup G] [NormedSpace 𝕜 G]
    (φ : G →ₗᵢ[𝕜] X) :
    IsLIsometric (minLSpace 𝕜 L G) (minLSpace 𝕜 L X) φ.toLinearMap := by
  rw [isLIsometric_def]
  intro u
  rw [minLSpace_tensorNorm, minLSpace_tensorNorm]
  have hid : lTensorMap L φ.toLinearMap u =
      TensorProduct.map (LinearIsometry.id : L →ₗᵢ[𝕜] L).toLinearMap φ.toLinearMap u := by
    induction u using TensorProduct.inductionOn with
    | tmul ξ x => simp
    | add u₁ u₂ h₁ h₂ => simp only [map_add, h₁, h₂]
  rw [hid]
  exact TensorProduct.injectiveSeminorm_map_linearIsometry LinearIsometry.id φ u

end MinLSpace

section L1DirectSumLSpace

variable {𝕜 L : Type*} [RCLike 𝕜] [NormedAddCommGroup L] [NormedSpace 𝕜 L]

private structure TensorFiber {E : Type*} [AddCommGroup E] [Module 𝕜 E] (S : LSpace 𝕜 L E) where
  toTensor : L ⊗[𝕜] E

private instance {E : Type*} [AddCommGroup E] [Module 𝕜 E] (S : LSpace 𝕜 L E) :
    AddCommGroup (TensorFiber S) where
  zero := ⟨0⟩
  add u v := ⟨u.toTensor + v.toTensor⟩
  neg u := ⟨-u.toTensor⟩
  sub u v := ⟨u.toTensor - v.toTensor⟩
  nsmul n u := ⟨n • u.toTensor⟩
  zsmul n u := ⟨n • u.toTensor⟩
  add_assoc _ _ _ := congrArg TensorFiber.mk (add_assoc _ _ _)
  zero_add _ := congrArg TensorFiber.mk (zero_add _)
  add_zero _ := congrArg TensorFiber.mk (add_zero _)
  nsmul_zero _ := congrArg TensorFiber.mk (zero_smul ℕ _)
  nsmul_succ _ _ := congrArg TensorFiber.mk (succ_nsmul _ _)
  zsmul_zero' _ := congrArg TensorFiber.mk (zero_smul ℤ _)
  zsmul_succ' _ _ := congrArg TensorFiber.mk (SubNegMonoid.zsmul_succ' _ _)
  zsmul_neg' _ _ := congrArg TensorFiber.mk (SubNegMonoid.zsmul_neg' _ _)
  neg_add_cancel _ := congrArg TensorFiber.mk (neg_add_cancel _)
  add_comm _ _ := congrArg TensorFiber.mk (add_comm _ _)
  sub_eq_add_neg _ _ := congrArg TensorFiber.mk (sub_eq_add_neg _ _)

private instance {E : Type*} [AddCommGroup E] [Module 𝕜 E] (S : LSpace 𝕜 L E) :
    Module 𝕜 (TensorFiber S) where
  smul c u := ⟨c • u.toTensor⟩
  one_smul _ := congrArg TensorFiber.mk (one_smul 𝕜 _)
  mul_smul _ _ _ := congrArg TensorFiber.mk (mul_smul _ _ _)
  smul_zero _ := congrArg TensorFiber.mk (smul_zero _)
  smul_add _ _ _ := congrArg TensorFiber.mk (smul_add _ _ _)
  add_smul _ _ _ := congrArg TensorFiber.mk (add_smul _ _ _)
  zero_smul _ := congrArg TensorFiber.mk (zero_smul 𝕜 _)

private instance {E : Type*} [AddCommGroup E] [Module 𝕜 E] (S : LSpace 𝕜 L E) :
    NormedAddCommGroup (TensorFiber S) :=
  AddGroupNorm.toNormedAddCommGroup
    { toFun := fun u ↦ S.tensorNorm u.toTensor
      map_zero' := map_zero S.tensorNorm
      add_le' := fun _ _ ↦ S.tensorNorm_add_le _ _
      neg' := fun _ ↦ S.tensorNorm_neg _
      eq_zero_of_map_eq_zero' := fun u hu ↦ by
        cases u; congr 1; exact S.eq_zero_of_tensorNorm_eq_zero hu }

private instance {E : Type*} [AddCommGroup E] [Module 𝕜 E] (S : LSpace 𝕜 L E) :
    NormedSpace 𝕜 (TensorFiber S) where
  norm_smul_le c u := (S.tensorNorm_smul c u.toTensor).le

private def TensorFiber.linearEquiv {E : Type*} [AddCommGroup E] [Module 𝕜 E] (S : LSpace 𝕜 L E) :
    (L ⊗[𝕜] E) ≃ₗ[𝕜] TensorFiber S where
  toFun := TensorFiber.mk
  invFun := TensorFiber.toTensor
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private theorem TensorFiber.norm_mk {E : Type*} [AddCommGroup E] [Module 𝕜 E] (S : LSpace 𝕜 L E)
    (u : L ⊗[𝕜] E) :
    ‖(⟨u⟩ : TensorFiber S)‖ = S.tensorNorm u :=
  rfl

variable {ι : Type*} {X : ι → Type*}
  [∀ i, NormedAddCommGroup (X i)] [∀ i, NormedSpace 𝕜 (X i)]

private def l1TensorDistribution (S : ∀ i, LSpace 𝕜 L (X i)) :
    (L ⊗[𝕜] L1DirectSum 𝕜 X) ≃ₗ[𝕜] L1DirectSum 𝕜 (fun i ↦ TensorFiber (S i)) :=
  L1DirectSum.tensorRightEquiv 𝕜 L X (fun i ↦ TensorFiber.linearEquiv (S i))

/-- The **$\oplus_1$-sum `L`-space structure** `l1DirectSumLSpace S` on `L1DirectSum 𝕜 X` for a
family of `L`-space structures `(S : ∀ i, LSpace 𝕜 L (X i))`. Under the algebraic identification
`L ⊗[𝕜] L1DirectSum 𝕜 X ≃ ⨁ i, (L ⊗[𝕜] X i)`, its `tensorNorm` is `∑' i, (S i).tensorNorm u_i`.
-/
def l1DirectSumLSpace (S : ∀ i, LSpace 𝕜 L (X i)) :
    LSpace 𝕜 L (L1DirectSum 𝕜 X) where
  tensorNorm := (normSeminorm 𝕜 (L1DirectSum 𝕜 (fun i ↦ TensorFiber (S i)))).comp
    (l1TensorDistribution S).toLinearMap
  eq_zero_of_tensorNorm_eq_zero {u} hu := by
    have h0 : l1TensorDistribution S u = 0 := norm_eq_zero.mp hu
    exact (l1TensorDistribution S).injective (h0.trans (map_zero _).symm)
  tensorNorm_rTensor_le a u := by
    classical
    change ‖l1TensorDistribution S (LinearMap.rTensor (L1DirectSum 𝕜 X) a.toLinearMap u)‖ ≤
      ‖a‖ * ‖l1TensorDistribution S u‖
    let v := l1TensorDistribution S u
    let w := l1TensorDistribution S (LinearMap.rTensor (L1DirectSum 𝕜 X) a.toLinearMap u)
    let s : Finset ι := v.finite_support.toFinset
    have hv : ∀ i, v i ≠ 0 → i ∈ s := fun i hi ↦ v.finite_support.mem_toFinset.2 hi
    have hw : ∀ i, w i ≠ 0 → i ∈ s := fun i hi ↦ by
      by_contra hnot
      have hvi : v i = 0 := not_not.mp fun h ↦ hnot (hv i h)
      have hvi0 : (v i).toTensor = 0 := congrArg TensorFiber.toTensor hvi
      have hwi : w i =
          (⟨LinearMap.rTensor (X i) a.toLinearMap (v i).toTensor⟩ : TensorFiber (S i)) := by
        simpa [w, v, l1TensorDistribution, TensorFiber.linearEquiv] using
          L1DirectSum.tensorRightEquiv_rTensor (𝕜 := 𝕜) (E := L) (F := L) (X := X)
            (fun j ↦ TensorFiber.linearEquiv (S j)) (fun j ↦ TensorFiber.linearEquiv (S j))
            a.toLinearMap u i
      rw [hvi0, map_zero] at hwi
      exact hi hwi
    rw [L1DirectSum.norm_eq_sum_of_support_subset w hw,
      L1DirectSum.norm_eq_sum_of_support_subset v hv, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have hwi : w i =
        (⟨LinearMap.rTensor (X i) a.toLinearMap (v i).toTensor⟩ : TensorFiber (S i)) := by
      simpa [w, v, l1TensorDistribution, TensorFiber.linearEquiv] using
        L1DirectSum.tensorRightEquiv_rTensor (𝕜 := 𝕜) (E := L) (F := L) (X := X)
          (fun j ↦ TensorFiber.linearEquiv (S j)) (fun j ↦ TensorFiber.linearEquiv (S j))
          a.toLinearMap u i
    rw [hwi, TensorFiber.norm_mk]
    exact (S i).tensorNorm_rTensor_le a (v i).toTensor

/-- Coordinatewise `HasSum` formula for `(l1DirectSumLSpace S).tensorNorm u`. -/
theorem l1DirectSumLSpace_hasSum_tensorNorm (S : ∀ i, LSpace 𝕜 L (X i))
    (u : L ⊗[𝕜] L1DirectSum 𝕜 X) :
    HasSum (fun i ↦ (S i).tensorNorm (L1DirectSum.tensorRightDirectSumEquiv 𝕜 L X u i))
      ((l1DirectSumLSpace S).tensorNorm u) := by
  have h : (l1DirectSumLSpace S).tensorNorm u = ‖l1TensorDistribution S u‖ := rfl
  rw [h]
  refine (L1DirectSum.hasSum_norm (l1TensorDistribution S u)).congr_fun fun i ↦ ?_
  rfl

/-- The `tensorNorm` of `l1DirectSumLSpace S` is `∑' i, (S i).tensorNorm (u_i)`. -/
theorem l1DirectSumLSpace_tensorNorm_eq_tsum (S : ∀ i, LSpace 𝕜 L (X i))
    (u : L ⊗[𝕜] L1DirectSum 𝕜 X) :
    (l1DirectSumLSpace S).tensorNorm u =
      ∑' i, (S i).tensorNorm (L1DirectSum.tensorRightDirectSumEquiv 𝕜 L X u i) :=
  (l1DirectSumLSpace_hasSum_tensorNorm S u).tsum_eq.symm

/-- On a finite index type `[Fintype ι]`, `(l1DirectSumLSpace S).tensorNorm u` equals the finite
sum `∑ i, (S i).tensorNorm (u_i)`. -/
theorem l1DirectSumLSpace_tensorNorm_fintype [Fintype ι] (S : ∀ i, LSpace 𝕜 L (X i))
    (u : L ⊗[𝕜] L1DirectSum 𝕜 X) :
    (l1DirectSumLSpace S).tensorNorm u =
      ∑ i : ι, (S i).tensorNorm (L1DirectSum.tensorRightDirectSumEquiv 𝕜 L X u i) := by
  have h : (l1DirectSumLSpace S).tensorNorm u = ‖l1TensorDistribution S u‖ := rfl
  rw [h, L1DirectSum.norm_eq_sum_fintype]
  rfl

/-- Finite-sum formula for `(l1DirectSumLSpace S).tensorNorm` on any `s` containing the support
of `u`. -/
theorem l1DirectSumLSpace_tensorNorm_eq_sum_of_support_subset (S : ∀ i, LSpace 𝕜 L (X i))
    (u : L ⊗[𝕜] L1DirectSum 𝕜 X) {s : Finset ι}
    (hs : ∀ i, L1DirectSum.tensorRightDirectSumEquiv 𝕜 L X u i ≠ 0 → i ∈ s) :
    (l1DirectSumLSpace S).tensorNorm u =
      ∑ i ∈ s, (S i).tensorNorm (L1DirectSum.tensorRightDirectSumEquiv 𝕜 L X u i) := by
  have h : (l1DirectSumLSpace S).tensorNorm u = ‖l1TensorDistribution S u‖ := rfl
  rw [h]
  refine L1DirectSum.norm_eq_sum_of_support_subset _ fun i hi ↦ hs i ?_
  intro h0
  apply hi
  change (⟨L1DirectSum.tensorRightDirectSumEquiv 𝕜 L X u i⟩ : TensorFiber (S i)) = 0
  rw [h0]
  rfl

/-- `(l1DirectSumLSpace S).tensorNorm` evaluated at `(LinearMap.lTensor L (single i)) u` equals
`(S i).tensorNorm u`. -/
@[simp]
theorem l1DirectSumLSpace_tensorNorm_lTensor_single (S : ∀ i, LSpace 𝕜 L (X i))
    (i : ι) (u : L ⊗[𝕜] X i) :
    (l1DirectSumLSpace S).tensorNorm
        (lTensorMap L (L1DirectSum.single (𝕜 := 𝕜) i).toLinearMap u) =
      (S i).tensorNorm u := by
  have h : (l1DirectSumLSpace S).tensorNorm
      (lTensorMap L (L1DirectSum.single (𝕜 := 𝕜) i).toLinearMap u) =
      ‖l1TensorDistribution S
        (LinearMap.lTensor L (L1DirectSum.single (𝕜 := 𝕜) i).toLinearMap u)‖ := by
    rw [lTensorMap_def]; rfl
  rw [h, l1TensorDistribution, L1DirectSum.tensorRightEquiv_lTensor_single,
    L1DirectSum.norm_single, TensorFiber.linearEquiv]
  rfl

/-- Every coordinate inclusion `L1DirectSum.single i` is `L`-isometric into
`l1DirectSumLSpace S`. -/
theorem single_isLIsometric (S : ∀ i, LSpace 𝕜 L (X i)) (i : ι) :
    IsLIsometric (S i) (l1DirectSumLSpace S) (L1DirectSum.single (𝕜 := 𝕜) i).toLinearMap := by
  rw [isLIsometric_def]
  exact l1DirectSumLSpace_tensorNorm_lTensor_single S i

/-- If every summand `S i` satisfies `(S i).norm x = ‖x‖`, then `(l1DirectSumLSpace S).norm`
agrees with the $\ell^1$-sum norm `‖·‖` on `L1DirectSum 𝕜 X`. -/
theorem l1DirectSumLSpace_norm [Nontrivial L] (S : ∀ i, LSpace 𝕜 L (X i))
    (hnorm : ∀ i (x : X i), (S i).norm x = ‖x‖) (x : L1DirectSum 𝕜 X) :
    (l1DirectSumLSpace S).norm x = ‖x‖ := by
  classical
  obtain ⟨ξ, hξ⟩ := exists_unit_vector_local 𝕜 L
  rw [(l1DirectSumLSpace S).norm_eq_tensorNorm hξ x]
  let s : Finset ι := x.finite_support.toFinset
  have hs : ∀ i, L1DirectSum.tensorRightDirectSumEquiv 𝕜 L X (ξ ⊗ₜ[𝕜] x) i ≠ 0 → i ∈ s := by
    intro i hi
    rw [L1DirectSum.tensorRightDirectSumEquiv_tmul] at hi
    exact x.finite_support.mem_toFinset.2 fun hx0 ↦ hi (by rw [hx0, TensorProduct.tmul_zero])
  rw [l1DirectSumLSpace_tensorNorm_eq_sum_of_support_subset S (ξ ⊗ₜ[𝕜] x) hs,
    L1DirectSum.norm_eq_sum_of_support_subset x (fun i hi ↦ x.finite_support.mem_toFinset.2 hi)]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [L1DirectSum.tensorRightDirectSumEquiv_tmul, (S i).tensorNorm_tmul, hξ, one_mul, hnorm]

/-- Every coordinate projection `L1DirectSum.proj 𝕜 X i` is `L`-contractive from
`l1DirectSumLSpace S` to `S i`. -/
theorem proj_isLContractive (S : ∀ i, LSpace 𝕜 L (X i)) (i : ι) :
    IsLContractive (l1DirectSumLSpace S) (S i) (L1DirectSum.proj 𝕜 X i).toLinearMap := by
  classical
  rw [isLContractive_def]
  intro u
  have heq : lTensorMap L (L1DirectSum.proj 𝕜 X i).toLinearMap u =
      L1DirectSum.tensorRightDirectSumEquiv 𝕜 L X u i := by
    induction u using TensorProduct.inductionOn with
    | tmul ξ x => simp [lTensorMap_tmul]
    | add u₁ u₂ h₁ h₂ => simp only [map_add, DirectSum.add_apply, h₁, h₂]
  rw [heq]
  have hle : (S i).tensorNorm (L1DirectSum.tensorRightDirectSumEquiv 𝕜 L X u i) ≤
      ∑ j ∈ ({i} : Finset ι), ‖l1TensorDistribution S u j‖ := by
    rw [Finset.sum_singleton]
    exact le_of_eq (TensorFiber.norm_mk (S i) _).symm
  exact hle.trans (L1DirectSum.sum_norm_apply_le_norm (l1TensorDistribution S u) {i})

/-- Every finite-block projection `L1DirectSum.projFinset 𝕜 X s` is `L`-contractive on
`l1DirectSumLSpace S`. -/
theorem projFinset_isLContractive (S : ∀ i, LSpace 𝕜 L (X i)) (s : Finset ι) :
    IsLContractive (l1DirectSumLSpace S) (l1DirectSumLSpace S)
      (L1DirectSum.projFinset 𝕜 X s).toLinearMap := by
  classical
  rw [isLContractive_def]
  intro u
  let v := l1TensorDistribution S u
  let w := l1TensorDistribution S (lTensorMap L (L1DirectSum.projFinset 𝕜 X s).toLinearMap u)
  have hwi (i : ι) :
      L1DirectSum.tensorRightDirectSumEquiv 𝕜 L X
          (lTensorMap L (L1DirectSum.projFinset 𝕜 X s).toLinearMap u) i =
        if i ∈ s then L1DirectSum.tensorRightDirectSumEquiv 𝕜 L X u i else 0 := by
    induction u using TensorProduct.inductionOn with
    | tmul ξ x =>
        rw [lTensorMap_tmul, L1DirectSum.tensorRightDirectSumEquiv_tmul,
          L1DirectSum.tensorRightDirectSumEquiv_tmul]
        change ξ ⊗ₜ[𝕜] (L1DirectSum.projFinset 𝕜 X s x i) =
          if i ∈ s then ξ ⊗ₜ[𝕜] (x i) else 0
        rw [L1DirectSum.projFinset_apply]
        split_ifs <;> simp
    | add u₁ u₂ h₁ h₂ =>
        simp only [map_add, DirectSum.add_apply, h₁, h₂]
        split_ifs <;> simp
  let t : Finset ι := v.finite_support.toFinset
  have hv : ∀ i, v i ≠ 0 → i ∈ t := fun i hi ↦ v.finite_support.mem_toFinset.2 hi
  have hw : ∀ i, w i ≠ 0 → i ∈ t := fun i hi ↦ by
    by_contra hnot
    have hvi : v i = 0 := not_not.mp fun h ↦ hnot (hv i h)
    have hvi0 : L1DirectSum.tensorRightDirectSumEquiv 𝕜 L X u i = 0 :=
      congrArg TensorFiber.toTensor hvi
    apply hi
    change (⟨L1DirectSum.tensorRightDirectSumEquiv 𝕜 L X
      (lTensorMap L (L1DirectSum.projFinset 𝕜 X s).toLinearMap u) i⟩ : TensorFiber (S i)) = 0
    rw [hwi i]
    split_ifs
    · rw [hvi0]; rfl
    · rfl
  change ‖w‖ ≤ ‖v‖
  rw [L1DirectSum.norm_eq_sum_of_support_subset w hw,
    L1DirectSum.norm_eq_sum_of_support_subset v hv]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  change (S i).tensorNorm (L1DirectSum.tensorRightDirectSumEquiv 𝕜 L X
      (lTensorMap L (L1DirectSum.projFinset 𝕜 X s).toLinearMap u) i) ≤
    (S i).tensorNorm (L1DirectSum.tensorRightDirectSumEquiv 𝕜 L X u i)
  rw [hwi i]
  split_ifs
  · exact le_rfl
  · simp [(S i).tensorNorm_nonneg]

section CoprodL

variable {E F : Type*} [AddCommGroup E] [Module 𝕜 E] [AddCommGroup F] [Module 𝕜 F]

/-- Equation (2.4) (`\label{eq:oplus operators}`): left composition distributes over
`L1DirectSum.coprodLM`. -/
theorem comp_coprodLM (ψ : E →ₗ[𝕜] F) (φ : ∀ i, X i →ₗ[𝕜] E) :
    ψ.comp (L1DirectSum.coprodLM φ) = L1DirectSum.coprodLM (fun i ↦ ψ.comp (φ i)) := by
  refine L1DirectSum.linearMap_ext fun i v ↦ ?_
  rw [LinearMap.comp_apply, L1DirectSum.coprodLM_single, L1DirectSum.coprodLM_single,
    LinearMap.comp_apply]

private theorem lTensorMap_coprodLM_eq_sum (S : ∀ i, LSpace 𝕜 L (X i)) (φ : ∀ i, X i →ₗ[𝕜] E)
    (u : L ⊗[𝕜] L1DirectSum 𝕜 X) {s : Finset ι}
    (hs : ∀ i, L1DirectSum.tensorRightDirectSumEquiv 𝕜 L X u i ≠ 0 → i ∈ s) :
    lTensorMap L (L1DirectSum.coprodLM φ) u =
      ∑ i ∈ s, lTensorMap L (φ i) (L1DirectSum.tensorRightDirectSumEquiv 𝕜 L X u i) := by
  rw [lTensorMap_def, L1DirectSum.tensorRightEquiv_lTensor_coprodLM
    (e := fun i ↦ TensorFiber.linearEquiv (S i))]
  simp_rw [lTensorMap_def]
  exact L1DirectSum.coprodLM_eq_sum_of_support_subset
    (fun i ↦ (LinearMap.lTensor L (φ i)).comp (TensorFiber.linearEquiv (S i)).symm.toLinearMap)
    (l1TensorDistribution S u) fun i hi ↦ hs i fun h0 ↦ hi <| by
      change (⟨L1DirectSum.tensorRightDirectSumEquiv 𝕜 L X u i⟩ : TensorFiber (S i)) = 0
      rw [h0]; rfl

private theorem tensorNorm_sum_le (S_E : LSpace 𝕜 L E) {κ : Type*} (s : Finset κ)
    (f : κ → L ⊗[𝕜] E) :
    S_E.tensorNorm (∑ i ∈ s, f i) ≤ ∑ i ∈ s, S_E.tensorNorm (f i) := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert i s hi ih =>
      rw [Finset.sum_insert hi, Finset.sum_insert hi]
      exact (S_E.tensorNorm_add_le _ _).trans (add_le_add le_rfl ih)

/-- Tensor-norm bound for `L1DirectSum.coprodLM φ` whenever all `φ i` satisfy a uniform bound
`C`. -/
theorem tensorNorm_lTensor_coprodLM_le (S : ∀ i, LSpace 𝕜 L (X i)) (S_E : LSpace 𝕜 L E)
    (φ : ∀ i, X i →ₗ[𝕜] E) {C : ℝ}
    (hφ : ∀ i u, S_E.tensorNorm (lTensorMap L (φ i) u) ≤ C * (S i).tensorNorm u)
    (u : L ⊗[𝕜] L1DirectSum 𝕜 X) :
    S_E.tensorNorm (lTensorMap L (L1DirectSum.coprodLM φ) u) ≤
      C * (l1DirectSumLSpace S).tensorNorm u := by
  classical
  let s : Finset ι := (l1TensorDistribution S u).finite_support.toFinset
  have hs : ∀ i, L1DirectSum.tensorRightDirectSumEquiv 𝕜 L X u i ≠ 0 → i ∈ s := fun i hi ↦ by
    refine (l1TensorDistribution S u).finite_support.mem_toFinset.2 fun h0 ↦ hi ?_
    exact congrArg TensorFiber.toTensor h0
  rw [lTensorMap_coprodLM_eq_sum S φ u hs,
    l1DirectSumLSpace_tensorNorm_eq_sum_of_support_subset S u hs, Finset.mul_sum]
  exact (tensorNorm_sum_le S_E s _).trans (Finset.sum_le_sum fun i _ ↦ hφ i _)

/-- `L1DirectSum.coprodLM φ` is `L`-bounded whenever every `φ i` is `L`-bounded with a uniform
bound on `lbNorm (S i) S_E (φ i)`. -/
theorem isLBounded_coprodLM (S : ∀ i, LSpace 𝕜 L (X i)) (S_E : LSpace 𝕜 L E)
    (φ : ∀ i, X i →ₗ[𝕜] E) (hφb : ∀ i, IsLBounded (S i) S_E (φ i))
    (hbdd : BddAbove (Set.range fun i ↦ lbNorm (S i) S_E (φ i))) :
    IsLBounded (l1DirectSumLSpace S) S_E (L1DirectSum.coprodLM φ) := by
  rw [isLBounded_def]
  rcases isEmpty_or_nonempty ι with hι | hι
  · refine ⟨0, le_rfl, fun u ↦ ?_⟩
    have hs : ∀ i : ι, L1DirectSum.tensorRightDirectSumEquiv 𝕜 L X u i ≠ 0 → i ∈ (∅ : Finset ι) :=
      fun i _ ↦ (IsEmpty.false i).elim
    rw [lTensorMap_coprodLM_eq_sum S φ u hs, Finset.sum_empty, map_zero, zero_mul]
  · let C := ⨆ i, lbNorm (S i) S_E (φ i)
    have hC0 : 0 ≤ C := le_ciSup_of_le hbdd (Classical.arbitrary ι) (lbNorm_nonneg _ _ _)
    refine ⟨C, hC0, tensorNorm_lTensor_coprodLM_le S S_E φ fun i u ↦ ?_⟩
    exact (tensorNorm_lTensor_le (hφb i) u).trans
      (mul_le_mul_of_nonneg_right (le_ciSup hbdd i) ((S i).tensorNorm_nonneg u))

/-- Upper bound `lbNorm (l1DirectSumLSpace S) S_E (L1DirectSum.coprodLM φ) ≤ C` when each
`lbNorm (S i) S_E (φ i) ≤ C`. -/
theorem lbNorm_coprodLM_le (S : ∀ i, LSpace 𝕜 L (X i)) (S_E : LSpace 𝕜 L E)
    (φ : ∀ i, X i →ₗ[𝕜] E) (hφb : ∀ i, IsLBounded (S i) S_E (φ i))
    {C : ℝ} (hC0 : 0 ≤ C) (hC : ∀ i, lbNorm (S i) S_E (φ i) ≤ C) :
    lbNorm (l1DirectSumLSpace S) S_E (L1DirectSum.coprodLM φ) ≤ C := by
  refine lbNorm_le hC0 (tensorNorm_lTensor_coprodLM_le S S_E φ fun i u ↦ ?_)
  exact (tensorNorm_lTensor_le (hφb i) u).trans
    (mul_le_mul_of_nonneg_right (hC i) ((S i).tensorNorm_nonneg u))

/-- Equation (2.5) (`\label{eq:oplus norms}`): on a nonempty index type `ι`,
`‖⊕_i φ_i‖_{Lb} = sup_i ‖φ_i‖_{Lb}`. -/
theorem lbNorm_coprodLM_eq_ciSup [Nonempty ι] (S : ∀ i, LSpace 𝕜 L (X i)) (S_E : LSpace 𝕜 L E)
    (φ : ∀ i, X i →ₗ[𝕜] E) (hφb : ∀ i, IsLBounded (S i) S_E (φ i))
    (hbdd : BddAbove (Set.range fun i ↦ lbNorm (S i) S_E (φ i))) :
    lbNorm (l1DirectSumLSpace S) S_E (L1DirectSum.coprodLM φ) = ⨆ i, lbNorm (S i) S_E (φ i) := by
  have hb := isLBounded_coprodLM S S_E φ hφb hbdd
  refine le_antisymm ?_ (ciSup_le fun i ↦ ?_)
  · refine lbNorm_coprodLM_le S S_E φ hφb
      (le_ciSup_of_le hbdd (Classical.arbitrary ι) (lbNorm_nonneg _ _ _)) fun i ↦ le_ciSup hbdd i
  · have hcomp : φ i = (L1DirectSum.coprodLM φ).comp (L1DirectSum.single (𝕜 := 𝕜) i).toLinearMap :=
      (L1DirectSum.coprodLM_comp_single φ i).symm
    rw [hcomp]
    calc lbNorm (S i) S_E
          ((L1DirectSum.coprodLM φ).comp (L1DirectSum.single (𝕜 := 𝕜) i).toLinearMap)
        ≤ lbNorm (l1DirectSumLSpace S) S_E (L1DirectSum.coprodLM φ) *
            lbNorm (S i) (l1DirectSumLSpace S) (L1DirectSum.single (𝕜 := 𝕜) i).toLinearMap :=
          lbNorm_comp_le hb (single_isLIsometric S i).isLContractive.isLBounded
      _ ≤ lbNorm (l1DirectSumLSpace S) S_E (L1DirectSum.coprodLM φ) * 1 :=
          mul_le_mul_of_nonneg_left (single_isLIsometric S i).isLContractive.lbNorm_le_one
            (lbNorm_nonneg _ _ _)
      _ = lbNorm (l1DirectSumLSpace S) S_E (L1DirectSum.coprodLM φ) := mul_one _

/-- If every `φ i` is `L`-contractive, then `L1DirectSum.coprodLM φ` is `L`-contractive. -/
theorem isLContractive_coprodLM (S : ∀ i, LSpace 𝕜 L (X i)) (S_E : LSpace 𝕜 L E)
    (φ : ∀ i, X i →ₗ[𝕜] E) (hφ : ∀ i, IsLContractive (S i) S_E (φ i)) :
    IsLContractive (l1DirectSumLSpace S) S_E (L1DirectSum.coprodLM φ) := by
  rw [isLContractive_def]
  intro u
  simpa only [one_mul] using tensorNorm_lTensor_coprodLM_le S S_E φ (C := 1)
    (fun i v ↦ by simpa only [one_mul] using (isLContractive_def (S i) S_E (φ i)).mp (hφ i) v) u

/-- `L1DirectSum.coprodLM φ` is `L`-contractive iff every component `φ i` is `L`-contractive. -/
theorem isLContractive_coprodLM_iff (S : ∀ i, LSpace 𝕜 L (X i)) (S_E : LSpace 𝕜 L E)
    (φ : ∀ i, X i →ₗ[𝕜] E) :
    IsLContractive (l1DirectSumLSpace S) S_E (L1DirectSum.coprodLM φ) ↔
      ∀ i, IsLContractive (S i) S_E (φ i) := by
  refine ⟨fun h i ↦ ?_, isLContractive_coprodLM S S_E φ⟩
  have hcomp : φ i = (L1DirectSum.coprodLM φ).comp (L1DirectSum.single (𝕜 := 𝕜) i).toLinearMap :=
    (L1DirectSum.coprodLM_comp_single φ i).symm
  rw [hcomp]
  exact h.comp (single_isLIsometric S i).isLContractive

/-- Categorical coproduct bijection in `LNor_1` between families of `L`-contractive operators
`φ i : X i → E` and `L`-contractive operators `L1DirectSum 𝕜 X → E`. -/
def coprodLContractionEquiv (S : ∀ i, LSpace 𝕜 L (X i)) (S_E : LSpace 𝕜 L E) :
    {φ : ∀ i, X i →ₗ[𝕜] E // ∀ i, IsLContractive (S i) S_E (φ i)} ≃
      {Φ : L1DirectSum 𝕜 X →ₗ[𝕜] E // IsLContractive (l1DirectSumLSpace S) S_E Φ} where
  toFun φ := ⟨L1DirectSum.coprodLM φ.1, isLContractive_coprodLM S S_E φ.1 φ.2⟩
  invFun Φ := ⟨fun i ↦ Φ.1.comp (L1DirectSum.single (𝕜 := 𝕜) i).toLinearMap,
    fun i ↦ Φ.2.comp (single_isLIsometric S i).isLContractive⟩
  left_inv φ := Subtype.ext <| funext fun i ↦ L1DirectSum.coprodLM_comp_single φ.1 i
  right_inv Φ := Subtype.ext <| L1DirectSum.linearMap_ext fun i v ↦ by
    simp [L1DirectSum.coprodLM_single]

/-- Evaluating `coprodLContractionEquiv` on `single i v` recovers `φ i v`. -/
@[simp]
theorem coprodLContractionEquiv_apply (S : ∀ i, LSpace 𝕜 L (X i)) (S_E : LSpace 𝕜 L E)
    (φ : {φ : ∀ i, X i →ₗ[𝕜] E // ∀ i, IsLContractive (S i) S_E (φ i)}) (i : ι) (v : X i) :
    (coprodLContractionEquiv S S_E φ).1 (L1DirectSum.single (𝕜 := 𝕜) i v) = φ.1 i v :=
  L1DirectSum.coprodLM_single φ.1 i v

/-- Evaluating `(coprodLContractionEquiv S S_E).symm Φ i` recovers `Φ ∘ single i`. -/
@[simp]
theorem coprodLContractionEquiv_symm_apply (S : ∀ i, LSpace 𝕜 L (X i)) (S_E : LSpace 𝕜 L E)
    (Φ : {Φ : L1DirectSum 𝕜 X →ₗ[𝕜] E // IsLContractive (l1DirectSumLSpace S) S_E Φ}) (i : ι) :
    ((coprodLContractionEquiv S S_E).symm Φ).1 i =
      Φ.1.comp (L1DirectSum.single (𝕜 := 𝕜) i).toLinearMap := by
  unfold coprodLContractionEquiv; rfl

end CoprodL

end L1DirectSumLSpace

section BochnerL1

variable (𝕜 : Type*) [RCLike 𝕜] {α : Type*} [MeasurableSpace α] (μ : Measure α)
  (G : Type*) [NormedAddCommGroup G] [NormedSpace 𝕜 G]

private def lsmulFlip : G →L[𝕜] 𝕜 →L[𝕜] G :=
  LinearMap.mkContinuous₂
    { toFun := fun x ↦
        { toFun := fun c ↦ c • x
          map_add' := fun c d ↦ add_smul c d x
          map_smul' := fun c d ↦ smul_assoc c d x }
      map_add' := fun x y ↦ by ext; exact smul_add _ x y
      map_smul' := fun c x ↦ by ext; exact smul_comm _ c x }
    1 fun x c ↦ by
      change ‖c • x‖ ≤ 1 * ‖x‖ * ‖c‖
      rw [one_mul, norm_smul, mul_comm]

private theorem lsmulFlip_apply (x : G) (c : 𝕜) : lsmulFlip 𝕜 G x c = c • x :=
  rfl

/-- Canonical `𝕜`-linear map `Lp 𝕜 1 μ ⊗[𝕜] G →ₗ[𝕜] Lp G 1 μ` sending `f ⊗ₜ x` to the
Bochner-integrable function `ω ↦ f ω • x`. -/
def bochnerMap : Lp 𝕜 1 μ ⊗[𝕜] G →ₗ[𝕜] Lp G 1 μ :=
  let _ : Fact ((1 : ℝ≥0∞) ≤ 1) := ⟨le_rfl⟩
  TensorProduct.lift
    { toFun := fun f ↦
        { toFun := fun x ↦ ContinuousLinearMap.compLpL₂ (𝕜 := 𝕜) (p := 1) μ (lsmulFlip 𝕜 G) x f
          map_add' := fun x y ↦ by simp only [map_add, add_apply]
          map_smul' := fun c x ↦ by simp only [map_smul, smul_apply, RingHom.id_apply] }
      map_add' := fun f g ↦ by ext x; simp [map_add]
      map_smul' := fun c f ↦ by ext x; simp [map_smul] }

variable {𝕜 μ G}

/-- Almost-everywhere evaluation of `bochnerMap 𝕜 μ G (f ⊗ₜ[𝕜] x)`. -/
theorem coeFn_bochnerMap_tmul (f : Lp 𝕜 1 μ) (x : G) :
    ⇑(bochnerMap 𝕜 μ G (f ⊗ₜ[𝕜] x)) =ᵐ[μ] fun ω ↦ f ω • x := by
  let _ : Fact ((1 : ℝ≥0∞) ≤ 1) := ⟨le_rfl⟩
  have hdef : bochnerMap 𝕜 μ G (f ⊗ₜ[𝕜] x) =
      ContinuousLinearMap.compLpL₂ (𝕜 := 𝕜) (p := 1) μ (lsmulFlip 𝕜 G) x f := by
    unfold bochnerMap; rfl
  rw [hdef, ContinuousLinearMap.compLpL₂_apply_apply]
  refine (ContinuousLinearMap.coeFn_compLpL (lsmulFlip 𝕜 G x) f).trans ?_
  exact ae_of_all μ fun ω ↦ lsmulFlip_apply 𝕜 G x (f ω)

/-- Almost-everywhere evaluation of `bochnerMap 𝕜 μ G (∑ k ∈ s, f k ⊗ₜ x k)`. -/
theorem coeFn_bochnerMap_sum {ι : Type*} (s : Finset ι) (f : ι → Lp 𝕜 1 μ) (x : ι → G) :
    ⇑(bochnerMap 𝕜 μ G (∑ k ∈ s, f k ⊗ₜ[𝕜] x k)) =ᵐ[μ] fun ω ↦ ∑ k ∈ s, f k ω • x k := by
  classical
  induction s using Finset.induction with
  | empty =>
      simp only [Finset.sum_empty, map_zero]
      exact Lp.coeFn_zero G 1 μ
  | insert k s hk ih =>
      rw [Finset.sum_insert hk, map_add]
      filter_upwards [Lp.coeFn_add (bochnerMap 𝕜 μ G (f k ⊗ₜ[𝕜] x k))
        (bochnerMap 𝕜 μ G (∑ j ∈ s, f j ⊗ₜ[𝕜] x j)), coeFn_bochnerMap_tmul (f k) (x k), ih] with
        ω hadd hkω hsω
      rw [hadd, Pi.add_apply, hkω, hsω, Finset.sum_insert hk]

private theorem norm_bochnerMap_tmul (f : Lp 𝕜 1 μ) (x : G) :
    ‖bochnerMap 𝕜 μ G (f ⊗ₜ[𝕜] x)‖ = ‖f‖ * ‖x‖ := by
  rw [Lp.norm_def, Lp.norm_def]
  have heq : eLpNorm (⇑(bochnerMap 𝕜 μ G (f ⊗ₜ[𝕜] x))) 1 μ =
      eLpNorm (fun ω ↦ f ω • x) 1 μ :=
    eLpNorm_congr_ae (coeFn_bochnerMap_tmul f x)
  have hsm : AEStronglyMeasurable (fun ω ↦ f ω • x) μ :=
    (Lp.aestronglyMeasurable f).smul_const x
  rw [heq, eLpNorm_one_eq_lintegral_eNorm hsm,
    eLpNorm_one_eq_lintegral_eNorm (Lp.aestronglyMeasurable f)]
  have hfn : (fun ω ↦ ‖f ω • x‖ₑ) = fun ω ↦ ‖f ω‖ₑ * ‖x‖ₑ := by
    ext ω
    rw [eNorm_smul]
  rw [hfn, lintegral_mul_const'' _ (Lp.aestronglyMeasurable f).eNorm, ENNReal.toReal_mul,
    toReal_eNorm, mul_comm]

private theorem bochnerMap_rTensor_tmul (a : Lp 𝕜 1 μ →L[𝕜] Lp 𝕜 1 μ)
    (f : Lp 𝕜 1 μ) (x : G) :
    bochnerMap 𝕜 μ G (LinearMap.rTensor G a.toLinearMap (f ⊗ₜ[𝕜] x)) =
      bochnerMap 𝕜 μ G (a f ⊗ₜ[𝕜] x) :=
  rfl

private theorem postcomp_bochnerMap_tmul {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    (φ : G →L[𝕜] E) (f : Lp 𝕜 1 μ) (x : G) :
    let _ : Fact ((1 : ℝ≥0∞) ≤ 1) := ⟨le_rfl⟩
    φ.compLpL 1 μ (bochnerMap 𝕜 μ G (f ⊗ₜ[𝕜] x)) = bochnerMap 𝕜 μ E (f ⊗ₜ[𝕜] φ x) := by
  let _ : Fact ((1 : ℝ≥0∞) ≤ 1) := ⟨le_rfl⟩
  refine Lp.ext ?_
  filter_upwards [φ.coeFn_compLpL (bochnerMap 𝕜 μ G (f ⊗ₜ[𝕜] x)),
    coeFn_bochnerMap_tmul f x, coeFn_bochnerMap_tmul f (φ x)] with ω h1 h2 h3
  rw [h1, h2, map_smul, h3]

private theorem postcomp_bochnerMap {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    (φ : G →L[𝕜] E) (u : Lp 𝕜 1 μ ⊗[𝕜] G) :
    let _ : Fact ((1 : ℝ≥0∞) ≤ 1) := ⟨le_rfl⟩
    φ.compLpL 1 μ (bochnerMap 𝕜 μ G u) =
      bochnerMap 𝕜 μ E (lTensorMap (Lp 𝕜 1 μ) φ.toLinearMap u) := by
  induction u using TensorProduct.inductionOn with
  | tmul f x =>
      rw [lTensorMap_tmul]
      exact postcomp_bochnerMap_tmul φ f x
  | add u₁ u₂ h₁ h₂ => simp only [map_add, h₁, h₂]

private theorem exists_fin_sum_tmul (u : Lp 𝕜 1 μ ⊗[𝕜] G) :
    ∃ (n : ℕ) (f : Fin n → Lp 𝕜 1 μ) (x : Fin n → G), u = ∑ k : Fin n, f k ⊗ₜ[𝕜] x k := by
  induction u using TensorProduct.inductionOn with
  | tmul f x =>
      exact ⟨1, fun _ ↦ f, fun _ ↦ x, by simp⟩
  | add u₁ u₂ h₁ h₂ =>
      obtain ⟨n₁, f₁, x₁, rfl⟩ := h₁
      obtain ⟨n₂, f₂, x₂, rfl⟩ := h₂
      refine ⟨n₁ + n₂, Fin.append f₁ f₂, Fin.append x₁ x₂, ?_⟩
      simp [Fin.sum_univ_add, Fin.append_left, Fin.append_right]

private theorem bochnerMap_injective : Function.Injective (bochnerMap 𝕜 μ G) := by
  rw [injective_iff_map_eq_zero]
  intro u hu
  obtain ⟨n, f, x, rfl⟩ := exists_fin_sum_tmul u
  let G₀ : Submodule 𝕜 G := Submodule.span 𝕜 (Set.range x)
  have : FiniteDimensional 𝕜 G₀ :=
    FiniteDimensional.span_of_finite 𝕜 (Set.finite_range x)
  let b := Module.finBasis 𝕜 G₀
  let d := Module.finrank 𝕜 G₀
  let y : Fin n → G₀ := fun k ↦ ⟨x k, Submodule.subset_span ⟨k, rfl⟩⟩
  let g : Fin d → Lp 𝕜 1 μ := fun j ↦ ∑ k : Fin n, b.coord j (y k) • f k
  have hu_eq : (∑ k : Fin n, f k ⊗ₜ[𝕜] x k) = ∑ j : Fin d, g j ⊗ₜ[𝕜] (b j : G) := by
    calc (∑ k : Fin n, f k ⊗ₜ[𝕜] x k)
        = ∑ k : Fin n, f k ⊗ₜ[𝕜] (∑ j : Fin d, b.coord j (y k) • (b j : G)) := by
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          congr 1
          have hrepr := congrArg Subtype.val (b.sum_repr (y k))
          simpa only [Submodule.coe_sum, Submodule.coe_smul, b.coord_apply] using
            hrepr.symm
      _ = ∑ k : Fin n, ∑ j : Fin d, (b.coord j (y k) • f k) ⊗ₜ[𝕜] (b j : G) := by
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          simp only [TensorProduct.tmul_sum, TensorProduct.tmul_smul, TensorProduct.smul_tmul']
      _ = ∑ j : Fin d, (∑ k : Fin n, b.coord j (y k) • f k) ⊗ₜ[𝕜] (b j : G) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          simp only [TensorProduct.sum_tmul]
  rw [hu_eq] at hu ⊢
  suffices ∀ j : Fin d, g j = 0 by
    refine Finset.sum_eq_zero fun j _ ↦ by rw [this j, TensorProduct.zero_tmul]
  intro j
  let φ₀ : G₀ →L[𝕜] 𝕜 := ⟨b.coord j, LinearMap.continuous_of_finiteDimensional _⟩
  obtain ⟨Λ, hΛext, _⟩ := exists_extension_norm_eq G₀ φ₀
  let _ : Fact ((1 : ℝ≥0∞) ≤ 1) := ⟨le_rfl⟩
  have hcomp0 : Λ.compLpL 1 μ (bochnerMap 𝕜 μ G (∑ i : Fin d, g i ⊗ₜ[𝕜] (b i : G))) = 0 := by
    rw [hu, map_zero]
  have hcomp_eval :
      Λ.compLpL 1 μ (bochnerMap 𝕜 μ G (∑ i : Fin d, g i ⊗ₜ[𝕜] (b i : G))) = g j := by
    rw [map_sum, map_sum]
    calc (∑ i : Fin d, Λ.compLpL 1 μ (bochnerMap 𝕜 μ G (g i ⊗ₜ[𝕜] (b i : G))))
        = ∑ i : Fin d, bochnerMap 𝕜 μ 𝕜 (g i ⊗ₜ[𝕜] Λ (b i : G)) := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          exact postcomp_bochnerMap_tmul Λ (g i) (b i : G)
      _ = ∑ i : Fin d, (if i = j then g i else 0) := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          have hval : Λ (b i : G) = if i = j then 1 else 0 := by
            have h1 := hΛext (b i)
            change Λ (b i : G) = b.coord j (b i) at h1
            rw [h1, b.coord_apply, b.repr_self]
            split_ifs with hij
            · subst hij; simp
            · simp [hij]
          rw [hval]
          split_ifs
          · refine Lp.ext ?_
            filter_upwards [coeFn_bochnerMap_tmul (g i) (1 : 𝕜)] with ω hω
            simpa using hω
          · simp [TensorProduct.tmul_zero]
      _ = g j := by simp
  rw [← hcomp_eval, hcomp0]

private def indLp {E : Type*} [NormedAddCommGroup E] (μ : Measure α) (s : Set α) (c : E) :
    Lp E 1 μ := by
  classical
  exact if h : MeasurableSet s ∧ μ s ≠ ∞ then indicatorConstLp 1 h.1 h.2 c else 0

private theorem indLp_eq {E : Type*} [NormedAddCommGroup E] (μ : Measure α) {s : Set α}
    (hs : MeasurableSet s) (hμ : μ s ≠ ∞) (c : E) :
    indLp μ s c = indicatorConstLp 1 hs hμ c := by
  classical
  rw [indLp]
  split_ifs with h
  · rfl
  · exact (h ⟨hs, hμ⟩).elim

private theorem coeFn_sum_indLp {ι E : Type*} [NormedAddCommGroup E] (V : Finset ι)
    (A : ι → Set α) (hA : ∀ v ∈ V, MeasurableSet (A v)) (hμ : ∀ v ∈ V, μ (A v) ≠ ∞)
    (y : ι → E) :
    ⇑(∑ v ∈ V, indLp μ (A v) (y v)) =ᵐ[μ] fun ω ↦ ∑ v ∈ V, (A v).indicator (fun _ ↦ y v) ω := by
  classical
  induction V using Finset.induction with
  | empty =>
      simp only [Finset.sum_empty]
      exact Lp.coeFn_zero E 1 μ
  | insert v V hv ih =>
      have hAv : MeasurableSet (A v) := hA v (Finset.mem_insert_self v V)
      have hμv : μ (A v) ≠ ∞ := hμ v (Finset.mem_insert_self v V)
      have hAV : ∀ w ∈ V, MeasurableSet (A w) := fun w hw ↦ hA w (Finset.mem_insert_of_mem hw)
      have hμV : ∀ w ∈ V, μ (A w) ≠ ∞ := fun w hw ↦ hμ w (Finset.mem_insert_of_mem hw)
      rw [Finset.sum_insert hv, indLp_eq μ hAv hμv (y v)]
      filter_upwards [Lp.coeFn_add (indicatorConstLp 1 hAv hμv (y v))
        (∑ w ∈ V, indLp μ (A w) (y w)),
        (indicatorConstLp_coeFn : ⇑(indicatorConstLp 1 hAv hμv (y v)) =ᵐ[μ] _),
        ih hAV hμV] with ω hadd hind hV
      rw [hadd, Pi.add_apply, hind, hV, Finset.sum_insert hv]

private theorem norm_sum_indLp {ι E : Type*} [NormedAddCommGroup E] (V : Finset ι)
    (A : ι → Set α) (hA : ∀ v ∈ V, MeasurableSet (A v)) (hμ : ∀ v ∈ V, μ (A v) ≠ ∞)
    (hdisj : Pairwise fun v w ↦ Disjoint (A v) (A w)) (y : ι → E) :
    ‖∑ v ∈ V, indLp μ (A v) (y v)‖ = ∑ v ∈ V, (μ (A v)).toReal * ‖y v‖ := by
  classical
  rw [Lp.norm_def]
  have hsm : AEStronglyMeasurable (fun ω ↦ ∑ v ∈ V, (A v).indicator (fun _ ↦ y v) ω) μ :=
    (Finset.stronglyMeasurable_fun_sum V fun v hv ↦
      stronglyMeasurable_const.indicator (hA v hv)).aestronglyMeasurable
  rw [eLpNorm_congr_ae (coeFn_sum_indLp V A hA hμ y), eLpNorm_one_eq_lintegral_eNorm hsm]
  have hdisj_enorm : (fun ω ↦ ‖∑ v ∈ V, (A v).indicator (fun _ ↦ y v) ω‖ₑ) =
      fun ω ↦ ∑ v ∈ V, (A v).indicator (fun _ ↦ ‖y v‖ₑ) ω := by
    ext ω
    by_cases hex : ∃ v ∈ V, ω ∈ A v
    · obtain ⟨v₀, hv₀, hωv₀⟩ := hex
      have hzero : ∀ v ∈ V, v ≠ v₀ → ω ∉ A v := fun v _ hne hωv ↦
        (hdisj hne).le_bot ⟨hωv, hωv₀⟩
      rw [Finset.sum_eq_single v₀ (fun v hv hne ↦ Set.indicator_of_notMem (hzero v hv hne) _)
        (fun h ↦ (h hv₀).elim),
        Finset.sum_eq_single v₀ (fun v hv hne ↦ Set.indicator_of_notMem (hzero v hv hne) _)
        (fun h ↦ (h hv₀).elim),
        Set.indicator_of_mem hωv₀, Set.indicator_of_mem hωv₀]
    · push Not at hex
      rw [Finset.sum_eq_zero (fun v hv ↦ Set.indicator_of_notMem (hex v hv) _),
        Finset.sum_eq_zero (fun v hv ↦ Set.indicator_of_notMem (hex v hv) _), eNorm_zero]
  rw [hdisj_enorm, lintegral_finsetSum _ fun v hv ↦
      Measurable.indicator measurable_const (hA v hv)]
  have hterm : ∀ v ∈ V, (∫⁻ ω, (A v).indicator (fun _ ↦ ‖y v‖ₑ) ω ∂μ) = ‖y v‖ₑ * μ (A v) :=
    fun v hv ↦ by
      rw [lintegral_indicator (hA v hv), setLIntegral_const]
  rw [Finset.sum_congr rfl hterm, ENNReal.toReal_sum fun v hv ↦
    ENNReal.mul_ne_top eNorm_ne_top (hμ v hv)]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  rw [ENNReal.toReal_mul, toReal_eNorm, mul_comm]

private theorem bochnerMap_rTensor_simple_le {n : ℕ} (s : Fin n → SimpleFunc α 𝕜)
    (hs : ∀ k, MemLp (s k) 1 μ) (x : Fin n → G) (a : Lp 𝕜 1 μ →L[𝕜] Lp 𝕜 1 μ) :
    ‖bochnerMap 𝕜 μ G (LinearMap.rTensor G a.toLinearMap
        (∑ k : Fin n, (SimpleFunc.toLp (s k) (hs k) : Lp 𝕜 1 μ) ⊗ₜ[𝕜] x k))‖ ≤
      ‖a‖ * ‖bochnerMap 𝕜 μ G
        (∑ k : Fin n, (SimpleFunc.toLp (s k) (hs k) : Lp 𝕜 1 μ) ⊗ₜ[𝕜] x k)‖ := by
  classical
  let S : α → (Fin n → 𝕜) := fun ω k ↦ s k ω
  let R : Set (Fin n → 𝕜) := Set.pi Set.univ fun k ↦ ((s k).range : Set 𝕜)
  have hR_fin : R.Finite := Set.Finite.pi fun k ↦ (s k).range.finite_toSet
  let V : Finset (Fin n → 𝕜) := hR_fin.toFinset.erase 0
  let A : (Fin n → 𝕜) → Set α := fun v ↦ ⋂ k : Fin n, (s k) ⁻¹' {v k}
  have hA : ∀ v ∈ V, MeasurableSet (A v) := fun v _ ↦
    MeasurableSet.iInter fun k ↦ (s k).measurableSet_preimage {v k}
  have hμ : ∀ v ∈ V, μ (A v) ≠ ∞ := fun v hv ↦ by
    have hv0 : v ≠ 0 := (Finset.mem_erase.mp hv).1
    obtain ⟨k, hk⟩ := Function.ne_iff.mp hv0
    have hsub : A v ⊆ (s k) ⁻¹' {v k} := Set.iInter_subset _ k
    have hlt : μ ((s k) ⁻¹' {v k}) < ∞ :=
      SimpleFunc.measure_preimage_lt_top_of_memLp one_ne_zero ENNReal.one_ne_top (s k) (hs k)
        (v k) hk
    exact (lt_of_le_of_lt (measure_mono hsub) hlt).ne
  have hdisj : Pairwise fun v w ↦ Disjoint (A v) (A w) := by
    intro v w hvw
    rw [Set.disjoint_left]
    intro ω hωv hωw
    apply hvw
    ext k
    have hv1 : s k ω = v k := by simpa [A] using Set.mem_iInter.mp hωv k
    have hw1 : s k ω = w k := by simpa [A] using Set.mem_iInter.mp hωw k
    exact hv1.symm.trans hw1
  have hsf_eq (k : Fin n) :
      (SimpleFunc.toLp (s k) (hs k) : Lp 𝕜 1 μ) = ∑ v ∈ V, indLp μ (A v) (v k) := by
    rw [Lp.simpleFunc.toLp_eq_toLp]
    refine Lp.ext ?_
    filter_upwards [(hs k).coeFn_toLp, coeFn_sum_indLp V A hA hμ (fun v ↦ v k)] with ω h1 h2
    rw [h1, h2]
    by_cases hS0 : S ω = 0
    · have hsk0 : s k ω = 0 := congrFun hS0 k
      rw [hsk0]
      symm
      refine Finset.sum_eq_zero fun v hv ↦ Set.indicator_of_notMem (fun hωv ↦ ?_) _
      apply (Finset.mem_erase.mp hv).1
      ext j
      have hj : s j ω = v j := by simpa [A] using Set.mem_iInter.mp hωv j
      exact hj.symm.trans (congrFun hS0 j)
    · have hSmem : S ω ∈ V := by
        refine Finset.mem_erase.mpr ⟨hS0, hR_fin.mem_toFinset.mpr fun j _ ↦ ?_⟩
        exact SimpleFunc.mem_range_self (s j) ω
      have hωS : ω ∈ A (S ω) := Set.mem_iInter.mpr fun j ↦ rfl
      symm
      calc ∑ v ∈ V, (A v).indicator (fun _ ↦ v k) ω
          = (A (S ω)).indicator (fun _ ↦ S ω k) ω := by
            refine Finset.sum_eq_single (S ω) (fun v _ hne ↦ Set.indicator_of_notMem
              (fun hωv ↦ hne (Set.disjoint_left.mp (hdisj hne) hωv hωS |>.elim)) _)
              (fun h ↦ (h hSmem).elim)
        _ = s k ω := Set.indicator_of_mem hωS _
  let y : (Fin n → 𝕜) → G := fun v ↦ ∑ k : Fin n, v k • x k
  have hu_eq :
      (∑ k : Fin n, (SimpleFunc.toLp (s k) (hs k) : Lp 𝕜 1 μ) ⊗ₜ[𝕜] x k) =
        ∑ v ∈ V, indLp μ (A v) (1 : 𝕜) ⊗ₜ[𝕜] y v := by
    calc (∑ k : Fin n, (SimpleFunc.toLp (s k) (hs k) : Lp 𝕜 1 μ) ⊗ₜ[𝕜] x k)
        = ∑ k : Fin n, (∑ v ∈ V, indLp μ (A v) (v k)) ⊗ₜ[𝕜] x k := by
          refine Finset.sum_congr rfl fun k _ ↦ by rw [hsf_eq k]
      _ = ∑ k : Fin n, ∑ v ∈ V, (v k • indLp μ (A v) (1 : 𝕜)) ⊗ₜ[𝕜] x k := by
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [TensorProduct.sum_tmul]
          refine Finset.sum_congr rfl fun v hv ↦ ?_
          have hsmul : indLp μ (A v) (v k) = v k • indLp μ (A v) (1 : 𝕜) := by
            rw [indLp_eq μ (hA v hv) (hμ v hv) (v k), indLp_eq μ (hA v hv) (hμ v hv) (1 : 𝕜)]
            refine Lp.ext ?_
            filter_upwards [(indicatorConstLp_coeFn : ⇑(indicatorConstLp 1 (hA v hv) (hμ v hv)
                (v k)) =ᵐ[μ] _),
              Lp.coeFn_smul (v k) (indicatorConstLp 1 (hA v hv) (hμ v hv) (1 : 𝕜)),
              (indicatorConstLp_coeFn : ⇑(indicatorConstLp 1 (hA v hv) (hμ v hv)
                (1 : 𝕜)) =ᵐ[μ] _)] with ω h1 h2 h3
            rw [h1, h2, Pi.smul_apply, h3]
            by_cases hω : ω ∈ A v
            · simp [Set.indicator_of_mem hω]
            · simp [Set.indicator_of_notMem hω]
          rw [hsmul]
      _ = ∑ v ∈ V, ∑ k : Fin n, indLp μ (A v) (1 : 𝕜) ⊗ₜ[𝕜] (v k • x k) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun v _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
          rw [TensorProduct.smul_tmul]
      _ = ∑ v ∈ V, indLp μ (A v) (1 : 𝕜) ⊗ₜ[𝕜] y v := by
          refine Finset.sum_congr rfl fun v _ ↦ ?_
          rw [← TensorProduct.tmul_sum]
  have hboch_eq :
      bochnerMap 𝕜 μ G (∑ v ∈ V, indLp μ (A v) (1 : 𝕜) ⊗ₜ[𝕜] y v) =
        ∑ v ∈ V, indLp μ (A v) (y v) := by
    rw [map_sum]
    refine Finset.sum_congr rfl fun v hv ↦ ?_
    rw [indLp_eq μ (hA v hv) (hμ v hv) (1 : 𝕜), indLp_eq μ (hA v hv) (hμ v hv) (y v)]
    refine Lp.ext ?_
    filter_upwards [coeFn_bochnerMap_tmul (indicatorConstLp 1 (hA v hv) (hμ v hv) (1 : 𝕜)) (y v),
      (indicatorConstLp_coeFn : ⇑(indicatorConstLp 1 (hA v hv) (hμ v hv) (1 : 𝕜)) =ᵐ[μ] _),
      (indicatorConstLp_coeFn : ⇑(indicatorConstLp 1 (hA v hv) (hμ v hv) (y v)) =ᵐ[μ] _)] with
      ω h1 h2 h3
    rw [h1, h2, h3]
    by_cases hω : ω ∈ A v
    · simp [Set.indicator_of_mem hω]
    · simp [Set.indicator_of_notMem hω]
  rw [hu_eq, hboch_eq, norm_sum_indLp V A hA hμ hdisj y]
  rw [map_sum, map_sum]
  refine (norm_sum_le V _).trans ?_
  calc ∑ v ∈ V, ‖bochnerMap 𝕜 μ G (LinearMap.rTensor G a.toLinearMap
        (indLp μ (A v) (1 : 𝕜) ⊗ₜ[𝕜] y v))‖
      = ∑ v ∈ V, ‖a (indLp μ (A v) (1 : 𝕜))‖ * ‖y v‖ := by
        refine Finset.sum_congr rfl fun v _ ↦ ?_
        rw [bochnerMap_rTensor_tmul, norm_bochnerMap_tmul]
    _ ≤ ∑ v ∈ V, (‖a‖ * ‖indLp μ (A v) (1 : 𝕜)‖) * ‖y v‖ := by
        refine Finset.sum_le_sum fun v _ ↦ ?_
        exact mul_le_mul_of_nonneg_right (a.le_opNorm _) (norm_nonneg (y v))
    _ = ‖a‖ * ∑ v ∈ V, (μ (A v)).toReal * ‖y v‖ := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun v hv ↦ ?_
        rw [indLp_eq μ (hA v hv) (hμ v hv) (1 : 𝕜),
          norm_indicatorConstLp one_ne_zero ENNReal.one_ne_top]
        simp only [norm_one, one_mul, ENNReal.toReal_one, div_self one_ne_zero, Real.rpow_one,
          Measure.real_def]
        ring

private theorem norm_bochnerMap_rTensor_le (a : Lp 𝕜 1 μ →L[𝕜] Lp 𝕜 1 μ)
    (u : Lp 𝕜 1 μ ⊗[𝕜] G) :
    ‖bochnerMap 𝕜 μ G (LinearMap.rTensor G a.toLinearMap u)‖ ≤
      ‖a‖ * ‖bochnerMap 𝕜 μ G u‖ := by
  obtain ⟨n, f, x, rfl⟩ := exists_fin_sum_tmul u
  by_cases hn : n = 0
  · subst hn; simp
  refine le_of_forall_pos_lt_add fun ε hε ↦ ?_
  let M : ℝ := (‖a‖ + 1) * (∑ k : Fin n, ‖x k‖ + 1)
  have hM : 0 < M := by
    have ha1 : 0 < ‖a‖ + 1 := by linarith [norm_nonneg a]
    have hx1 : 0 < ∑ k : Fin n, ‖x k‖ + 1 := by
      linarith [Finset.sum_nonneg (s := Finset.univ) fun k : Fin n ↦ fun _ ↦ norm_nonneg (x k)]
    exact mul_pos ha1 hx1
  let δ : ℝ := ε / (2 * M)
  have hδ : 0 < δ := by positivity
  have happrox : ∀ k : Fin n, ∃ sf : Lp.simpleFunc 𝕜 1 μ, ‖f k - (sf : Lp 𝕜 1 μ)‖ < δ := by
    intro k
    have hd := (Lp.simpleFunc.denseRange (E := 𝕜) (μ := μ) ENNReal.one_ne_top)
    rcases Metric.mem_closure_iff.mp (hd.closure_range ▸ Set.mem_univ (f k)) δ hδ with
      ⟨_, ⟨sf, rfl⟩, hdist⟩
    rw [dist_eq_norm] at hdist
    exact ⟨sf, hdist⟩
  choose sf hsf using happrox
  let s : Fin n → SimpleFunc α 𝕜 := fun k ↦ Lp.simpleFunc.toSimpleFunc (sf k)
  have hs : ∀ k, MemLp (s k) 1 μ := fun k ↦ Lp.simpleFunc.memLp (sf k)
  have hsf_eq (k : Fin n) : (SimpleFunc.toLp (s k) (hs k) : Lp 𝕜 1 μ) = sf k := by
    rw [Lp.simpleFunc.toLp_toSimpleFunc]
  let u₀ : Lp 𝕜 1 μ ⊗[𝕜] G :=
    ∑ k : Fin n, (SimpleFunc.toLp (s k) (hs k) : Lp 𝕜 1 μ) ⊗ₜ[𝕜] x k
  have hu₀_eq : u₀ = ∑ k : Fin n, (sf k : Lp 𝕜 1 μ) ⊗ₜ[𝕜] x k :=
    Finset.sum_congr rfl fun k _ ↦ by rw [hsf_eq k]
  let diff : Lp 𝕜 1 μ ⊗[𝕜] G :=
    (∑ k : Fin n, f k ⊗ₜ[𝕜] x k) - u₀
  have hdiff_eq : diff = ∑ k : Fin n, (f k - (sf k : Lp 𝕜 1 μ)) ⊗ₜ[𝕜] x k := by
    dsimp [diff]
    rw [hu₀_eq, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [TensorProduct.sub_tmul]
  have hdiff_norm : ‖bochnerMap 𝕜 μ G diff‖ ≤ δ * (∑ k : Fin n, ‖x k‖) := by
    rw [hdiff_eq, map_sum]
    refine (norm_sum_le _ _).trans ?_
    calc ∑ k : Fin n, ‖bochnerMap 𝕜 μ G ((f k - (sf k : Lp 𝕜 1 μ)) ⊗ₜ[𝕜] x k)‖
        = ∑ k : Fin n, ‖f k - (sf k : Lp 𝕜 1 μ)‖ * ‖x k‖ := by
          refine Finset.sum_congr rfl fun k _ ↦ norm_bochnerMap_tmul _ _
      _ ≤ ∑ k : Fin n, δ * ‖x k‖ :=
          Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_right (hsf k).le (norm_nonneg _)
      _ = δ * ∑ k : Fin n, ‖x k‖ := (Finset.mul_sum _ _ _).symm
  have hdiff_a_norm :
      ‖bochnerMap 𝕜 μ G (LinearMap.rTensor G a.toLinearMap diff)‖ ≤
        ‖a‖ * δ * (∑ k : Fin n, ‖x k‖) := by
    rw [hdiff_eq, map_sum, map_sum]
    refine (norm_sum_le _ _).trans ?_
    calc ∑ k : Fin n, ‖bochnerMap 𝕜 μ G (LinearMap.rTensor G a.toLinearMap
            ((f k - (sf k : Lp 𝕜 1 μ)) ⊗ₜ[𝕜] x k))‖
        = ∑ k : Fin n, ‖a (f k - (sf k : Lp 𝕜 1 μ))‖ * ‖x k‖ := by
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [bochnerMap_rTensor_tmul, norm_bochnerMap_tmul]
      _ ≤ ∑ k : Fin n, (‖a‖ * δ) * ‖x k‖ := by
          refine Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
          exact (a.le_opNorm _).trans (mul_le_mul_of_nonneg_left (hsf k).le (norm_nonneg a))
      _ = ‖a‖ * δ * ∑ k : Fin n, ‖x k‖ := (Finset.mul_sum _ _ _).symm
  have hmain := bochnerMap_rTensor_simple_le s hs x a
  have hsum_eq : (∑ k : Fin n, f k ⊗ₜ[𝕜] x k) = u₀ + diff := (add_sub_cancel u₀ _).symm
  have h1 : ‖bochnerMap 𝕜 μ G (LinearMap.rTensor G a.toLinearMap (∑ k : Fin n, f k ⊗ₜ[𝕜] x k))‖ ≤
      ‖bochnerMap 𝕜 μ G (LinearMap.rTensor G a.toLinearMap u₀)‖ +
        ‖bochnerMap 𝕜 μ G (LinearMap.rTensor G a.toLinearMap diff)‖ := by
    rw [hsum_eq, map_add, map_add]
    exact norm_add_le _ _
  have h2 : ‖bochnerMap 𝕜 μ G u₀‖ ≤
      ‖bochnerMap 𝕜 μ G (∑ k : Fin n, f k ⊗ₜ[𝕜] x k)‖ + ‖bochnerMap 𝕜 μ G diff‖ := by
    have hu0_eq : u₀ = (∑ k : Fin n, f k ⊗ₜ[𝕜] x k) - diff := by dsimp [diff]; abel
    rw [hu0_eq, map_sub]
    exact norm_sub_le _ _
  have htail : ‖a‖ * ‖bochnerMap 𝕜 μ G diff‖ +
      ‖bochnerMap 𝕜 μ G (LinearMap.rTensor G a.toLinearMap diff)‖ < ε := by
    have hsum_nn : 0 ≤ ∑ k : Fin n, ‖x k‖ :=
      Finset.sum_nonneg (s := Finset.univ) fun k _ ↦ norm_nonneg (x k)
    have hbd1_lt : ‖a‖ * ‖bochnerMap 𝕜 μ G diff‖ < (‖a‖ + 1) * (∑ k : Fin n, ‖x k‖ + 1) * δ := by
      have ha_lt : ‖a‖ < ‖a‖ + 1 := lt_add_one _
      have hsx : ∑ k : Fin n, ‖x k‖ < ∑ k : Fin n, ‖x k‖ + 1 := lt_add_one _
      have hl : ‖a‖ * (∑ k : Fin n, ‖x k‖) < (‖a‖ + 1) * (∑ k : Fin n, ‖x k‖ + 1) := by
        nlinarith [norm_nonneg a]
      calc ‖a‖ * ‖bochnerMap 𝕜 μ G diff‖
          ≤ ‖a‖ * (δ * ∑ k : Fin n, ‖x k‖) :=
            mul_le_mul_of_nonneg_left hdiff_norm (norm_nonneg a)
        _ = (‖a‖ * ∑ k : Fin n, ‖x k‖) * δ := by ring
        _ < ((‖a‖ + 1) * (∑ k : Fin n, ‖x k‖ + 1)) * δ := mul_lt_mul_of_pos_right hl hδ
    have hbd2 : ‖bochnerMap 𝕜 μ G (LinearMap.rTensor G a.toLinearMap diff)‖ ≤
        (‖a‖ + 1) * (∑ k : Fin n, ‖x k‖ + 1) * δ := by
      calc ‖bochnerMap 𝕜 μ G (LinearMap.rTensor G a.toLinearMap diff)‖
          ≤ ‖a‖ * δ * ∑ k : Fin n, ‖x k‖ := hdiff_a_norm
        _ ≤ (‖a‖ + 1) * (∑ k : Fin n, ‖x k‖ + 1) * δ := by
            nlinarith [norm_nonneg a]
    have hMδ : M * δ = ε / 2 := by dsimp [δ]; field_simp [hM.ne']
    have hMδ' : (‖a‖ + 1) * (∑ k : Fin n, ‖x k‖ + 1) * δ = ε / 2 := hMδ
    linarith [hbd1_lt, hbd2, hMδ']
  have hmul := mul_le_mul_of_nonneg_left h2 (norm_nonneg a)
  linarith [h1, hmain, hmul, htail]

variable (𝕜 μ G)

/-- The **Bochner $L_1(\mu; G)$ `L`-space structure** on a normed `𝕜`-vector space `G` over the
base space `L = Lp 𝕜 1 μ`, whose `tensorNorm` is the `Lp G 1 μ`-norm of `bochnerMap 𝕜 μ G u`. -/
def bochnerL1LSpace : LSpace 𝕜 (Lp 𝕜 1 μ) G where
  tensorNorm := (normSeminorm 𝕜 (Lp G 1 μ)).comp (bochnerMap 𝕜 μ G)
  eq_zero_of_tensorNorm_eq_zero hu := bochnerMap_injective (norm_eq_zero.mp hu)
  tensorNorm_rTensor_le := norm_bochnerMap_rTensor_le

/-- The `tensorNorm` of `bochnerL1LSpace 𝕜 μ G` is `‖bochnerMap 𝕜 μ G u‖`. -/
@[simp]
theorem bochnerL1LSpace_tensorNorm (u : Lp 𝕜 1 μ ⊗[𝕜] G) :
    (bochnerL1LSpace 𝕜 μ G).tensorNorm u = ‖bochnerMap 𝕜 μ G u‖ := by
  unfold bochnerL1LSpace; rfl

/-- When `[Nontrivial (Lp 𝕜 1 μ)]`, the induced `LSpace.norm` on `bochnerL1LSpace 𝕜 μ G` equals
`‖·‖`. -/
@[simp]
theorem bochnerL1LSpace_norm [Nontrivial (Lp 𝕜 1 μ)] (x : G) :
    (bochnerL1LSpace 𝕜 μ G).norm x = ‖x‖ := by
  obtain ⟨ξ, hξ⟩ := exists_unit_vector_local 𝕜 (Lp 𝕜 1 μ)
  rw [(bochnerL1LSpace 𝕜 μ G).norm_eq_tensorNorm hξ x, bochnerL1LSpace_tensorNorm,
    norm_bochnerMap_tmul, hξ, one_mul]

variable {𝕜 μ G}

/-- Integral formula for `(bochnerL1LSpace 𝕜 μ G).tensorNorm` on a finite sum of elementary
tensors. -/
theorem bochnerL1LSpace_tensorNorm_eq_integral {ι : Type*} (s : Finset ι)
    (f : ι → Lp 𝕜 1 μ) (x : ι → G) :
    (bochnerL1LSpace 𝕜 μ G).tensorNorm (∑ k ∈ s, f k ⊗ₜ[𝕜] x k) =
      ∫ ω, ‖∑ k ∈ s, f k ω • x k‖ ∂μ := by
  rw [bochnerL1LSpace_tensorNorm]
  let u := bochnerMap 𝕜 μ G (∑ k ∈ s, f k ⊗ₜ[𝕜] x k)
  have hint : Integrable (fun ω ↦ ∑ k ∈ s, f k ω • x k) μ :=
    (memLp_one_iff_integrable.mp (Lp.memLp u)).congr (coeFn_bochnerMap_sum s f x)
  have heq : eLpNorm (⇑u) 1 μ = ∫⁻ ω, ‖∑ k ∈ s, f k ω • x k‖ₑ ∂μ := by
    rw [eLpNorm_congr_ae (coeFn_bochnerMap_sum s f x),
      eLpNorm_one_eq_lintegral_eNorm hint.aestronglyMeasurable]
  rw [Lp.norm_def, heq]
  exact (integral_norm_eq_lintegral_eNorm hint.aestronglyMeasurable).symm

/-- Exact norm formula for disjoint simple-function tensors in `bochnerL1LSpace 𝕜 μ G`:
`‖∑ k ∈ s, indicatorConstLp 1 (hA k) (hμ k) 1 ⊗ₜ x_k‖ = ∑ k ∈ s, μ.real (A k) * ‖x_k‖`. -/
theorem bochnerL1LSpace_norm_sum_indicatorConst {ι : Type*} (s : Finset ι)
    (A : ι → Set α) (hA : ∀ k, MeasurableSet (A k)) (hμ : ∀ k, μ (A k) ≠ ∞)
    (hdisj : Pairwise fun j k ↦ Disjoint (A j) (A k)) (x : ι → G) :
    (bochnerL1LSpace 𝕜 μ G).tensorNorm
        (∑ k ∈ s, indicatorConstLp 1 (hA k) (hμ k) (1 : 𝕜) ⊗ₜ[𝕜] x k) =
      ∑ k ∈ s, μ.real (A k) * ‖x k‖ := by
  rw [bochnerL1LSpace_tensorNorm, map_sum]
  have hsum : (∑ k ∈ s, bochnerMap 𝕜 μ G (indicatorConstLp 1 (hA k) (hμ k) (1 : 𝕜) ⊗ₜ[𝕜] x k)) =
      ∑ k ∈ s, indLp μ (A k) (x k) := by
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [indLp_eq μ (hA k) (hμ k) (x k)]
    refine Lp.ext ?_
    filter_upwards [coeFn_bochnerMap_tmul (indicatorConstLp 1 (hA k) (hμ k) (1 : 𝕜)) (x k),
      (indicatorConstLp_coeFn : ⇑(indicatorConstLp 1 (hA k) (hμ k) (1 : 𝕜)) =ᵐ[μ] _),
      (indicatorConstLp_coeFn : ⇑(indicatorConstLp 1 (hA k) (hμ k) (x k)) =ᵐ[μ] _)] with
      ω h1 h2 h3
    rw [h1, h2, h3]
    by_cases hω : ω ∈ A k
    · simp [Set.indicator_of_mem hω]
    · simp [Set.indicator_of_notMem hω]
  rw [hsum, norm_sum_indLp s A (fun k _ ↦ hA k) (fun k _ ↦ hμ k) hdisj x]
  rfl

/-- Any continuous linear map `φ : G →L[𝕜] E` is `L`-bounded between Bochner `L_1` spaces with
`lbNorm ≤ ‖φ‖`. -/
theorem isLBounded_bochnerL1LSpace {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    (φ : G →L[𝕜] E) :
    IsLBounded (bochnerL1LSpace 𝕜 μ G) (bochnerL1LSpace 𝕜 μ E) φ.toLinearMap := by
  let _ : Fact ((1 : ℝ≥0∞) ≤ 1) := ⟨le_rfl⟩
  rw [isLBounded_def]
  refine ⟨‖φ‖, norm_nonneg φ, fun u ↦ ?_⟩
  rw [bochnerL1LSpace_tensorNorm, bochnerL1LSpace_tensorNorm, ← postcomp_bochnerMap]
  exact ((φ.compLpL 1 μ).le_opNorm _).trans
    (mul_le_mul_of_nonneg_right (ContinuousLinearMap.norm_compLpL_le (μ := μ) (p := 1) φ)
      (norm_nonneg _))

/-- `lbNorm` between Bochner `L_1` spaces is at most `‖φ‖`. -/
theorem lbNorm_bochnerL1LSpace_le {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    (φ : G →L[𝕜] E) :
    lbNorm (bochnerL1LSpace 𝕜 μ G) (bochnerL1LSpace 𝕜 μ E) φ.toLinearMap ≤ ‖φ‖ := by
  let _ : Fact ((1 : ℝ≥0∞) ≤ 1) := ⟨le_rfl⟩
  refine lbNorm_le (norm_nonneg φ) fun u ↦ ?_
  rw [bochnerL1LSpace_tensorNorm, bochnerL1LSpace_tensorNorm, ← postcomp_bochnerMap]
  exact ((φ.compLpL 1 μ).le_opNorm _).trans
    (mul_le_mul_of_nonneg_right (ContinuousLinearMap.norm_compLpL_le (μ := μ) (p := 1) φ)
      (norm_nonneg _))

/-- Any contraction `‖φ‖ ≤ 1` is `L`-contractive between Bochner `L_1` spaces. -/
theorem isLContractive_bochnerL1LSpace {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    {φ : G →L[𝕜] E} (hφ : ‖φ‖ ≤ 1) :
    IsLContractive (bochnerL1LSpace 𝕜 μ G) (bochnerL1LSpace 𝕜 μ E) φ.toLinearMap :=
  (isLContractive_iff _ _ _).mpr
    ⟨isLBounded_bochnerL1LSpace φ, (lbNorm_bochnerL1LSpace_le φ).trans hφ⟩

end BochnerL1

end Papers.arxiv_2109_01786

end

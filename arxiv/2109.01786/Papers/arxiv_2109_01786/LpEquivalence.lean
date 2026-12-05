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

public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Papers.arxiv_2109_01786.Defs
public import Papers.arxiv_2109_01786.L1SumAndMin
public import Papers.arxiv_2109_01786.LpPartitions

import Mathlib.Analysis.Normed.Operator.Extend
import Mathlib.MeasureTheory.Function.LpSpace.Complete
import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Extend
import TauCeti.Analysis.Normed.Module.TensorProduct.Isometry

/-!
# Equivalence of `L_p(X)`-Spaces and `L_p^0(X)`-Spaces

This module formalizes the Section 1 equivalence between `L_p(X)`-spaces and `L_p^0(X)`-spaces of
Helemskii and Oikhberg (*Free and projective generalized multinormed spaces*, `arXiv:2109.01786v1`)
for any `σ`-finite measure `μ` and any `1 ≤ p ≤ ∞`:
1. Continuous linear extension `extendLpOp` of bounded operators on `L_p^0(X)` to `L_p(X)` with
   equality of operator norms (`opNorm_extendLpOp`).
2. Mutual inverse bijections `lpToLp0LSpace` and `lp0ToLpLSpace` (`lpLSpaceEquiv`) between
   `LSpace 𝕜 (Lp 𝕜 p μ) E` and `LSpace 𝕜 (LpSimple 𝕜 p μ) E`.
3. Preservation of `IsLBounded`, `lbNorm`, `IsLContractive`, `IsLIsometric`, `minLSpace`, and
   `l1DirectSumLSpace` across the equivalence.

## Source correspondence

- Section 1 (`L_p(X) ↔ L_p^0(X)`): `extendLpOp`, `lpToLp0LSpace`, `lp0ToLpLSpace`,
  `lpToLp0_lp0ToLp`, `lp0ToLp_lpToLp0`, `lpLSpaceEquiv`.
- Section 1 & Section 2 (operator and construction compatibility): `isLBounded_lpToLp0_iff`,
  `lbNorm_lpToLp0`, `isLContractive_lpToLp0_iff`, `isLIsometric_lpToLp0_iff`,
  `lpToLp0_minLSpace`, `lp0ToLp_minLSpace`, `lpToLp0_l1DirectSumLSpace`,
  `lp0ToLp_l1DirectSumLSpace`.

## Formalization notes

None in this section.
-/

public section

noncomputable section

open MeasureTheory
open scoped BigOperators ENNReal NNReal TensorProduct

namespace Papers.arxiv_2109_01786

open NormedSpace (L1DirectSum)

section LpEquivalence

variable {𝕜 : Type*} [RCLike 𝕜] {α : Type*} [MeasurableSpace α]
  {p : ℝ≥0∞} [Fact (1 ≤ p)] {μ : Measure α}

/-- Unique continuous linear extension of `a : LpSimple 𝕜 p μ →L[𝕜] LpSimple 𝕜 p μ` to
`Lp 𝕜 p μ →L[𝕜] Lp 𝕜 p μ`. -/
def extendLpOp (a : LpSimple 𝕜 p μ →L[𝕜] LpSimple 𝕜 p μ) : Lp 𝕜 p μ →L[𝕜] Lp 𝕜 p μ :=
  ((LpSimpleSubmodule 𝕜 p μ).subtypeL.comp a).extend (LpSimpleSubmodule 𝕜 p μ).subtypeL

private theorem subtypeL_isUniformInducing :
    IsUniformInducing (LpSimpleSubmodule 𝕜 p μ).subtypeL :=
  isUniformEmbedding_subtype_val.isUniformInducing

/-- `extendLpOp a` agrees with `a` on `LpSimple 𝕜 p μ`. -/
@[simp]
theorem extendLpOp_coe (a : LpSimple 𝕜 p μ →L[𝕜] LpSimple 𝕜 p μ) (ξ : LpSimple 𝕜 p μ) :
    extendLpOp a (ξ : Lp 𝕜 p μ) = a ξ := by
  unfold extendLpOp
  exact ContinuousLinearMap.extend_eq _ (denseRange_lpSimple_subtypeL 𝕜 p μ)
    subtypeL_isUniformInducing ξ

/-- `extendLpOp` is unique among continuous linear extensions of `a`. -/
theorem extendLpOp_unique (a : LpSimple 𝕜 p μ →L[𝕜] LpSimple 𝕜 p μ)
    (b : Lp 𝕜 p μ →L[𝕜] Lp 𝕜 p μ)
    (hb : b.comp (LpSimpleSubmodule 𝕜 p μ).subtypeL = (LpSimpleSubmodule 𝕜 p μ).subtypeL.comp a) :
    extendLpOp a = b := by
  unfold extendLpOp
  exact ContinuousLinearMap.extend_unique _ (denseRange_lpSimple_subtypeL 𝕜 p μ)
    subtypeL_isUniformInducing b hb

/-- `extendLpOp` preserves the operator norm: `‖extendLpOp a‖ = ‖a‖`. -/
@[simp]
theorem opNorm_extendLpOp (a : LpSimple 𝕜 p μ →L[𝕜] LpSimple 𝕜 p μ) :
    ‖extendLpOp a‖ = ‖a‖ := by
  refine le_antisymm ?_ ?_
  · have hle : ‖extendLpOp a‖ ≤
        ((1 : ℝ≥0) : ℝ) * ‖(LpSimpleSubmodule 𝕜 p μ).subtypeL.comp a‖ := by
      unfold extendLpOp
      exact ContinuousLinearMap.opNorm_extend_le (N := 1) _
        (denseRange_lpSimple_subtypeL 𝕜 p μ) fun x ↦ by simp
    have hcomp : ‖(LpSimpleSubmodule 𝕜 p μ).subtypeL.comp a‖ ≤ ‖a‖ :=
      ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg a) fun x ↦ a.le_opNorm x
    rw [NNReal.coe_one, one_mul] at hle
    exact hle.trans hcomp
  · refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun x ↦ ?_
    change ‖((a x : LpSimple 𝕜 p μ) : Lp 𝕜 p μ)‖ ≤ ‖extendLpOp a‖ * ‖(x : Lp 𝕜 p μ)‖
    rw [← extendLpOp_coe a x]; exact (extendLpOp a).le_opNorm _

variable {E : Type*} [AddCommGroup E] [Module 𝕜 E]

omit [Fact (1 ≤ p)] in
private theorem rTensor_subtype_injective :
    Function.Injective (LinearMap.rTensor E (LpSimpleSubmodule 𝕜 p μ).subtype) := by
  obtain ⟨G, hG⟩ := (LpSimpleSubmodule 𝕜 p μ).exists_isCompl
  let r : Lp 𝕜 p μ →ₗ[𝕜] LpSimple 𝕜 p μ := (LpSimpleSubmodule 𝕜 p μ).projectionOnto G hG
  have hr : r.comp (LpSimpleSubmodule 𝕜 p μ).subtype = LinearMap.id := by
    ext1 x; exact Submodule.projectionOnto_apply_left hG x
  intro u v huv
  have h := congrArg (LinearMap.rTensor E r) huv
  simpa only [← LinearMap.comp_apply, ← LinearMap.rTensor_comp, hr, LinearMap.rTensor_id,
    LinearMap.id_apply] using h

private theorem rTensor_extendLpOp_eq (a : LpSimple 𝕜 p μ →L[𝕜] LpSimple 𝕜 p μ)
    (u : LpSimple 𝕜 p μ ⊗[𝕜] E) :
    LinearMap.rTensor E (LpSimpleSubmodule 𝕜 p μ).subtype (LinearMap.rTensor E a.toLinearMap u) =
      LinearMap.rTensor E (extendLpOp a).toLinearMap
        (LinearMap.rTensor E (LpSimpleSubmodule 𝕜 p μ).subtype u) := by
  induction u using TensorProduct.inductionOn with
  | tmul ξ x =>
      simp only [LinearMap.rTensor_tmul, ContinuousLinearMap.coe_coe, Submodule.coe_subtype,
        extendLpOp_coe]
  | add u₁ u₂ h₁ h₂ => simp only [map_add, h₁, h₂]

/-- Restrict an `L_p(X)`-space structure `S` on `E` to an `L_p^0(X)`-space structure
`lpToLp0LSpace S`. -/
def lpToLp0LSpace (S : LSpace 𝕜 (Lp 𝕜 p μ) E) : LSpace 𝕜 (LpSimple 𝕜 p μ) E where
  tensorNorm := S.tensorNorm.comp (LinearMap.rTensor E (LpSimpleSubmodule 𝕜 p μ).subtype)
  eq_zero_of_tensorNorm_eq_zero {u} hu :=
    rTensor_subtype_injective ((S.eq_zero_of_tensorNorm_eq_zero hu).trans (map_zero _).symm)
  tensorNorm_rTensor_le a u := by
    change S.tensorNorm (LinearMap.rTensor E (LpSimpleSubmodule 𝕜 p μ).subtype
        (LinearMap.rTensor E a.toLinearMap u)) ≤
      ‖a‖ * S.tensorNorm (LinearMap.rTensor E (LpSimpleSubmodule 𝕜 p μ).subtype u)
    rw [rTensor_extendLpOp_eq, ← opNorm_extendLpOp a]
    exact S.tensorNorm_rTensor_le (extendLpOp a) _

/-- Evaluation of `(lpToLp0LSpace S).tensorNorm`. -/
@[simp]
theorem lpToLp0LSpace_tensorNorm (S : LSpace 𝕜 (Lp 𝕜 p μ) E) (u : LpSimple 𝕜 p μ ⊗[𝕜] E) :
    (lpToLp0LSpace S).tensorNorm u =
      S.tensorNorm (LinearMap.rTensor E (LpSimpleSubmodule 𝕜 p μ).subtype u) := by
  unfold lpToLp0LSpace; rfl

private theorem exists_unit_vector_lp {L : Type*} [NormedAddCommGroup L] [NormedSpace 𝕜 L]
    [Nontrivial L] : ∃ ξ : L, ‖ξ‖ = 1 := by
  obtain ⟨x, hx⟩ := exists_ne (0 : L)
  have hxnorm : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr hx
  refine ⟨(‖x‖⁻¹ : 𝕜) • x, ?_⟩
  rw [norm_smul, norm_inv, RCLike.norm_ofReal, abs_of_pos (norm_pos_iff.mpr hx),
    inv_mul_cancel₀ hxnorm]

/-- `lpToLp0LSpace S` induces the same norm on `E` as `S`. -/
@[simp]
theorem lpToLp0LSpace_norm [Nontrivial (Lp 𝕜 p μ)] [Nontrivial (LpSimple 𝕜 p μ)]
    (S : LSpace 𝕜 (Lp 𝕜 p μ) E) (x : E) :
    (lpToLp0LSpace S).norm x = S.norm x := by
  obtain ⟨ξ, hξ⟩ := exists_unit_vector_lp (𝕜 := 𝕜) (L := LpSimple 𝕜 p μ)
  have hξ_lp : ‖(ξ : Lp 𝕜 p μ)‖ = 1 := hξ
  rw [(lpToLp0LSpace S).norm_eq_tensorNorm hξ x, lpToLp0LSpace_tensorNorm,
    LinearMap.rTensor_tmul, Submodule.coe_subtype, ← S.norm_eq_tensorNorm hξ_lp x]

private theorem exists_fin_sum_tmul_lp {L₀ : Type*} [AddCommGroup L₀] [Module 𝕜 L₀]
    (u : L₀ ⊗[𝕜] E) :
    ∃ (n : ℕ) (ξ : Fin n → L₀) (x : Fin n → E), u = ∑ k : Fin n, ξ k ⊗ₜ[𝕜] x k := by
  induction u using TensorProduct.inductionOn with
  | tmul ξ x => exact ⟨1, fun _ ↦ ξ, fun _ ↦ x, by simp⟩
  | add u₁ u₂ h₁ h₂ =>
      obtain ⟨n₁, ξ₁, x₁, rfl⟩ := h₁; obtain ⟨n₂, ξ₂, x₂, rfl⟩ := h₂
      refine ⟨n₁ + n₂, Fin.append ξ₁ ξ₂, Fin.append x₁ x₂, ?_⟩
      simp [Fin.sum_univ_add, Fin.append_left, Fin.append_right]

private theorem tensorNorm_sum_le_lp {L₀ : Type*} [NormedAddCommGroup L₀] [NormedSpace 𝕜 L₀]
    (S : LSpace 𝕜 L₀ E) {n : ℕ} (f : Fin n → L₀ ⊗[𝕜] E) :
    S.tensorNorm (∑ k : Fin n, f k) ≤ ∑ k : Fin n, S.tensorNorm (f k) := by
  induction (Finset.univ : Finset (Fin n)) using Finset.induction with
  | empty => simp
  | insert k s hk ih =>
      rw [Finset.sum_insert hk, Finset.sum_insert hk]
      exact (S.tensorNorm_add_le _ _).trans (add_le_add le_rfl ih)

private theorem bddAbove_lp0ToLp [SigmaFinite μ] (S₀ : LSpace 𝕜 (LpSimple 𝕜 p μ) E)
    (u : Lp 𝕜 p μ ⊗[𝕜] E) :
    BddAbove (Set.range fun ν : FiniteMeasPartition μ p ↦
      S₀.tensorNorm (LinearMap.rTensor E (QνToSimple 𝕜 p μ ν).toLinearMap u)) := by
  by_cases hnt : Nontrivial (LpSimple 𝕜 p μ)
  · obtain ⟨n, ξ, x, rfl⟩ := exists_fin_sum_tmul_lp u
    refine ⟨∑ k : Fin n, ‖ξ k‖ * S₀.norm (x k), ?_⟩
    rintro _ ⟨ν, rfl⟩; dsimp only; rw [map_sum]
    refine (tensorNorm_sum_le_lp S₀ _).trans (Finset.sum_le_sum fun k _ ↦ ?_)
    rw [LinearMap.rTensor_tmul, ContinuousLinearMap.coe_coe, S₀.tensorNorm_tmul]
    exact mul_le_mul_of_nonneg_right (((QνToSimple 𝕜 p μ ν).le_opNorm (ξ k)).trans
      (mul_le_of_le_one_left (norm_nonneg _) (opNorm_QνToSimple_le ν))) (S₀.norm_nonneg _)
  · have : Subsingleton (Lp 𝕜 p μ) := by
      rw [← not_nontrivial_iff_subsingleton, ← nontrivial_lpSimple_iff]; exact hnt
    have hu0 : u = 0 := Subsingleton.elim u 0
    subst hu0; refine ⟨0, ?_⟩; rintro _ ⟨ν, rfl⟩; simp

private theorem eq_zero_of_lp0ToLp_eq_zero [SigmaFinite μ] (S₀ : LSpace 𝕜 (LpSimple 𝕜 p μ) E)
    {u : Lp 𝕜 p μ ⊗[𝕜] E}
    (hu : (⨆ ν : FiniteMeasPartition μ p,
      S₀.tensorNorm (LinearMap.rTensor E (QνToSimple 𝕜 p μ ν).toLinearMap u)) = 0) :
    u = 0 := by
  have hbdd := bddAbove_lp0ToLp S₀ u
  have hν0 : ∀ ν : FiniteMeasPartition μ p,
      LinearMap.rTensor E (Qν 𝕜 p μ ν).toLinearMap u = 0 := by
    intro ν
    have heq0 : S₀.tensorNorm (LinearMap.rTensor E (QνToSimple 𝕜 p μ ν).toLinearMap u) = 0 :=
      le_antisymm (hu ▸ le_ciSup hbdd ν) (S₀.tensorNorm_nonneg _)
    have hsub_comp :
        (LpSimpleSubmodule 𝕜 p μ).subtype.comp (QνToSimple 𝕜 p μ ν).toLinearMap =
          (Qν 𝕜 p μ ν).toLinearMap := by ext1 x; exact coe_QνToSimple ν x
    have h1 := congrArg (LinearMap.rTensor E (LpSimpleSubmodule 𝕜 p μ).subtype)
      (S₀.eq_zero_of_tensorNorm_eq_zero heq0)
    rw [← LinearMap.comp_apply, ← LinearMap.rTensor_comp, hsub_comp, map_zero] at h1
    exact h1
  obtain ⟨n, ξ, x, rfl⟩ := exists_fin_sum_tmul_lp u
  let E₀ : Submodule 𝕜 E := Submodule.span 𝕜 (Set.range x)
  have : FiniteDimensional 𝕜 E₀ := FiniteDimensional.span_of_finite 𝕜 (Set.finite_range x)
  let b := Module.finBasis 𝕜 E₀
  let d := Module.finrank 𝕜 E₀
  let y : Fin n → E₀ := fun k ↦ ⟨x k, Submodule.subset_span ⟨k, rfl⟩⟩
  let g : Fin d → Lp 𝕜 p μ := fun j ↦ ∑ k : Fin n, b.coord j (y k) • ξ k
  have hu_eq : (∑ k : Fin n, ξ k ⊗ₜ[𝕜] x k) = ∑ j : Fin d, g j ⊗ₜ[𝕜] (b j : E) := by
    calc (∑ k : Fin n, ξ k ⊗ₜ[𝕜] x k)
        = ∑ k : Fin n, ξ k ⊗ₜ[𝕜] (∑ j : Fin d, b.coord j (y k) • (b j : E)) := by
          refine Finset.sum_congr rfl fun k _ ↦ ?_; congr 1
          simpa only [Submodule.coe_sum, Submodule.coe_smul, b.coord_apply] using
            (congrArg Subtype.val (b.sum_repr (y k))).symm
      _ = ∑ k : Fin n, ∑ j : Fin d, (b.coord j (y k) • ξ k) ⊗ₜ[𝕜] (b j : E) := by
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          simp only [TensorProduct.tmul_sum, TensorProduct.tmul_smul, TensorProduct.smul_tmul']
      _ = ∑ j : Fin d, (∑ k : Fin n, b.coord j (y k) • ξ k) ⊗ₜ[𝕜] (b j : E) := by
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun j _ ↦ by simp only [TensorProduct.sum_tmul]
  rw [hu_eq] at hν0 ⊢
  suffices ∀ j : Fin d, g j = 0 from
    Finset.sum_eq_zero fun j _ ↦ by rw [this j, TensorProduct.zero_tmul]
  intro j
  obtain ⟨G, hG⟩ := E₀.exists_isCompl
  let Λ : E →ₗ[𝕜] 𝕜 := b.coord j ∘ₗ E₀.projectionOnto G hG
  have hQ_g : ∀ ν : FiniteMeasPartition μ p, Qν 𝕜 p μ ν (g j) = 0 := by
    intro ν
    have h0 := congrArg (fun t ↦ TensorProduct.rid 𝕜 (Lp 𝕜 p μ)
        (LinearMap.lTensor (Lp 𝕜 p μ) Λ t)) (hν0 ν)
    rw [map_zero, map_zero] at h0
    have hlhs : TensorProduct.rid 𝕜 (Lp 𝕜 p μ) (LinearMap.lTensor (Lp 𝕜 p μ) Λ
        (LinearMap.rTensor E (Qν 𝕜 p μ ν).toLinearMap
          (∑ i : Fin d, g i ⊗ₜ[𝕜] (b i : E)))) = Qν 𝕜 p μ ν (g j) := by
      rw [map_sum, map_sum, map_sum]
      calc (∑ i : Fin d, TensorProduct.rid 𝕜 (Lp 𝕜 p μ) (LinearMap.lTensor (Lp 𝕜 p μ) Λ
            (LinearMap.rTensor E (Qν 𝕜 p μ ν).toLinearMap (g i ⊗ₜ[𝕜] (b i : E)))))
          = ∑ i : Fin d, Λ (b i : E) • Qν 𝕜 p μ ν (g i) :=
            Finset.sum_congr rfl fun i _ ↦ by simp
        _ = ∑ i : Fin d, (if i = j then Qν 𝕜 p μ ν (g i) else 0) := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            have hΛi : Λ (b i : E) = if i = j then 1 else 0 := by
              dsimp [Λ]
              rw [Submodule.projectionOnto_apply_left hG (b i), b.coord_apply, b.repr_self]
              split_ifs with hij <;> simp [hij]
            rw [hΛi]; split_ifs <;> simp
        _ = Qν 𝕜 p μ ν (g j) := by simp
    exact hlhs.symm.trans h0
  refine norm_le_zero_iff.mp (le_of_forall_pos_le_add fun ε hε ↦ ?_)
  obtain ⟨ν, hν⟩ := exists_partition_norm_Qν_sub_lt (fun _ : Fin 1 ↦ g j) hε
  have h1 := hν 0; rw [hQ_g ν, zero_sub, norm_neg] at h1; linarith

private theorem lp0ToLp_rTensor_le [SigmaFinite μ] (S₀ : LSpace 𝕜 (LpSimple 𝕜 p μ) E)
    (a : Lp 𝕜 p μ →L[𝕜] Lp 𝕜 p μ) (u : Lp 𝕜 p μ ⊗[𝕜] E) :
    (⨆ ν : FiniteMeasPartition μ p,
        S₀.tensorNorm (LinearMap.rTensor E (QνToSimple 𝕜 p μ ν).toLinearMap
          (LinearMap.rTensor E a.toLinearMap u))) ≤
      ‖a‖ * (⨆ ν : FiniteMeasPartition μ p,
        S₀.tensorNorm (LinearMap.rTensor E (QνToSimple 𝕜 p μ ν).toLinearMap u)) := by
  by_cases hnt : Nontrivial (LpSimple 𝕜 p μ)
  · obtain ⟨n, ξ, x, rfl⟩ := exists_fin_sum_tmul_lp u
    refine le_of_forall_pos_lt_add fun ε hε ↦ ?_
    let M : ℝ := (‖a‖ + 1) * (∑ k : Fin n, S₀.norm (x k) + 1)
    have hM_pos : 0 < M := mul_pos (by linarith [norm_nonneg a])
      (by linarith [Finset.sum_nonneg (s := Finset.univ) fun k : Fin n ↦ fun _ ↦
        S₀.norm_nonneg (x k)])
    obtain ⟨ν₀, hν₀⟩ := exists_partition_norm_Qν_sub_lt ξ (div_pos hε hM_pos)
    have hle_ν : ∀ ν : FiniteMeasPartition μ p,
        S₀.tensorNorm (LinearMap.rTensor E (QνToSimple 𝕜 p μ ν).toLinearMap
          (LinearMap.rTensor E a.toLinearMap (∑ k : Fin n, ξ k ⊗ₜ[𝕜] x k))) ≤
        ‖a‖ * (⨆ ν' : FiniteMeasPartition μ p,
          S₀.tensorNorm (LinearMap.rTensor E (QνToSimple 𝕜 p μ ν').toLinearMap
            (∑ k : Fin n, ξ k ⊗ₜ[𝕜] x k))) +
          ‖a‖ * (∑ k : Fin n, S₀.norm (x k)) * (ε / M) := by
      intro ν
      let a' : LpSimple 𝕜 p μ →L[𝕜] LpSimple 𝕜 p μ :=
        (QνToSimple 𝕜 p μ ν).comp (a.comp (LpSimpleSubmodule 𝕜 p μ).subtypeL)
      have ha'_norm : ‖a'‖ ≤ ‖a‖ := ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg a) fun η ↦
        ((QνToSimple 𝕜 p μ ν).le_opNorm _).trans
          ((mul_le_mul (opNorm_QνToSimple_le ν) (a.le_opNorm _) (norm_nonneg _)
            zero_le_one).trans (by rw [one_mul]; exact le_rfl))
      let t₁ : LpSimple 𝕜 p μ ⊗[𝕜] E := LinearMap.rTensor E a'.toLinearMap
        (LinearMap.rTensor E (QνToSimple 𝕜 p μ ν₀).toLinearMap (∑ k : Fin n, ξ k ⊗ₜ[𝕜] x k))
      let t₂ : LpSimple 𝕜 p μ ⊗[𝕜] E :=
        ∑ k : Fin n, QνToSimple 𝕜 p μ ν (a (ξ k - Qν 𝕜 p μ ν₀ (ξ k))) ⊗ₜ[𝕜] x k
      have hdecomp : LinearMap.rTensor E (QνToSimple 𝕜 p μ ν).toLinearMap
          (LinearMap.rTensor E a.toLinearMap (∑ k : Fin n, ξ k ⊗ₜ[𝕜] x k)) = t₁ + t₂ := by
        dsimp [t₁, t₂]; rw [map_sum, map_sum, map_sum, map_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        simp only [LinearMap.rTensor_tmul, ContinuousLinearMap.coe_coe, a',
          ContinuousLinearMap.comp_apply, Submodule.subtypeL_apply, coe_QνToSimple,
          ← TensorProduct.add_tmul, ← map_add, add_sub_cancel]
      have ht₁ : S₀.tensorNorm t₁ ≤ ‖a‖ * (⨆ ν' : FiniteMeasPartition μ p,
          S₀.tensorNorm (LinearMap.rTensor E (QνToSimple 𝕜 p μ ν').toLinearMap
            (∑ k : Fin n, ξ k ⊗ₜ[𝕜] x k))) :=
        (S₀.tensorNorm_rTensor_le a' _).trans
          ((mul_le_mul_of_nonneg_right ha'_norm (S₀.tensorNorm_nonneg _)).trans
            (mul_le_mul_of_nonneg_left (le_ciSup (bddAbove_lp0ToLp S₀ _) ν₀) (norm_nonneg a)))
      have ht₂ : S₀.tensorNorm t₂ ≤ ‖a‖ * (∑ k : Fin n, S₀.norm (x k)) * (ε / M) := by
        refine (tensorNorm_sum_le_lp S₀ _).trans ?_
        calc ∑ k : Fin n, S₀.tensorNorm
                (QνToSimple 𝕜 p μ ν (a (ξ k - Qν 𝕜 p μ ν₀ (ξ k))) ⊗ₜ[𝕜] x k)
            = ∑ k : Fin n, ‖QνToSimple 𝕜 p μ ν (a (ξ k - Qν 𝕜 p μ ν₀ (ξ k)))‖ * S₀.norm (x k) :=
              Finset.sum_congr rfl fun k _ ↦ S₀.tensorNorm_tmul _ _
          _ ≤ ∑ k : Fin n, (‖a‖ * (ε / M)) * S₀.norm (x k) := by
              refine Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_right ?_ (S₀.norm_nonneg _)
              calc ‖QνToSimple 𝕜 p μ ν (a (ξ k - Qν 𝕜 p μ ν₀ (ξ k)))‖
                  ≤ 1 * (‖a‖ * ‖ξ k - Qν 𝕜 p μ ν₀ (ξ k)‖) :=
                    ((QνToSimple 𝕜 p μ ν).le_opNorm _).trans (mul_le_mul (opNorm_QνToSimple_le ν)
                      (a.le_opNorm _) (norm_nonneg _) zero_le_one)
                _ = ‖a‖ * ‖Qν 𝕜 p μ ν₀ (ξ k) - ξ k‖ := by rw [one_mul, norm_sub_rev]
                _ ≤ ‖a‖ * (ε / M) := mul_le_mul_of_nonneg_left (hν₀ k).le (norm_nonneg a)
          _ = ‖a‖ * (∑ k : Fin n, S₀.norm (x k)) * (ε / M) := by rw [← Finset.mul_sum]; ring
      rw [hdecomp]; exact (S₀.tensorNorm_add_le t₁ t₂).trans (add_le_add ht₁ ht₂)
    have htail : ‖a‖ * (∑ k : Fin n, S₀.norm (x k)) * (ε / M) < ε := by
      have h1 : ‖a‖ * (∑ k : Fin n, S₀.norm (x k)) < M := by
        dsimp [M]; have := Finset.sum_nonneg (s := Finset.univ) fun k : Fin n ↦ fun _ ↦
          S₀.norm_nonneg (x k)
        nlinarith [norm_nonneg a]
      exact (mul_lt_mul_of_pos_right h1 (div_pos hε hM_pos)).trans_eq (mul_div_cancel₀ ε hM_pos.ne')
    exact (ciSup_le hle_ν).trans_lt (by linarith)
  · have : Subsingleton (Lp 𝕜 p μ) := by
      rw [← not_nontrivial_iff_subsingleton, ← nontrivial_lpSimple_iff]; exact hnt
    have hu0 : u = 0 := Subsingleton.elim u 0; subst hu0; simp

/-- Extend an `L_p^0(X)`-space structure `S₀` on `E` to an `L_p(X)`-space structure
`lp0ToLpLSpace S₀` via `‖u‖ = sup_ν ‖Q^ν · u‖₀`. -/
def lp0ToLpLSpace [SigmaFinite μ] (S₀ : LSpace 𝕜 (LpSimple 𝕜 p μ) E) :
    LSpace 𝕜 (Lp 𝕜 p μ) E where
  tensorNorm :=
    { toFun := fun u ↦ ⨆ ν : FiniteMeasPartition μ p,
        S₀.tensorNorm (LinearMap.rTensor E (QνToSimple 𝕜 p μ ν).toLinearMap u)
      map_zero' := by simp
      add_le' := fun u v ↦ ciSup_le fun ν ↦ by
        rw [map_add]
        exact (S₀.tensorNorm_add_le _ _).trans
          (add_le_add (le_ciSup (bddAbove_lp0ToLp S₀ u) ν) (le_ciSup (bddAbove_lp0ToLp S₀ v) ν))
      neg' := fun u ↦ congrArg iSup (funext fun ν ↦ by rw [map_neg, S₀.tensorNorm_neg])
      smul' := fun c u ↦ by
        by_cases hc : c = 0
        · subst hc; simp
        · have hc_pos : 0 < ‖c‖ := norm_pos_iff.mpr hc
          refine le_antisymm (ciSup_le fun ν ↦ ?_) ?_
          · rw [map_smul, S₀.tensorNorm_smul]
            exact mul_le_mul_of_nonneg_left (le_ciSup (bddAbove_lp0ToLp S₀ u) ν) hc_pos.le
          · rw [← le_div_iff₀' hc_pos]
            refine ciSup_le fun ν ↦ ?_
            rw [le_div_iff₀' hc_pos, ← S₀.tensorNorm_smul, ← map_smul]
            exact le_ciSup (bddAbove_lp0ToLp S₀ (c • u)) ν }
  eq_zero_of_tensorNorm_eq_zero := eq_zero_of_lp0ToLp_eq_zero S₀
  tensorNorm_rTensor_le := lp0ToLp_rTensor_le S₀

/-- Supremum formula for `(lp0ToLpLSpace S₀).tensorNorm u`. -/
theorem lp0ToLpLSpace_tensorNorm_eq_iSup [SigmaFinite μ] (S₀ : LSpace 𝕜 (LpSimple 𝕜 p μ) E)
    (u : Lp 𝕜 p μ ⊗[𝕜] E) :
    (lp0ToLpLSpace S₀).tensorNorm u =
      ⨆ ν : FiniteMeasPartition μ p,
        S₀.tensorNorm (LinearMap.rTensor E (QνToSimple 𝕜 p μ ν).toLinearMap u) := by
  unfold lp0ToLpLSpace; rfl

/-- `lpToLp0LSpace (lp0ToLpLSpace S₀) = S₀`. -/
@[simp]
theorem lpToLp0_lp0ToLp [SigmaFinite μ] (S₀ : LSpace 𝕜 (LpSimple 𝕜 p μ) E) :
    lpToLp0LSpace (lp0ToLpLSpace S₀) = S₀ := by
  ext u
  rw [lpToLp0LSpace_tensorNorm, lp0ToLpLSpace_tensorNorm_eq_iSup]
  have hcomp_eq : ∀ ν : FiniteMeasPartition μ p,
      (QνToSimple 𝕜 p μ ν).toLinearMap.comp (LpSimpleSubmodule 𝕜 p μ).subtype =
        (QνSimple 𝕜 p μ ν).toLinearMap := fun ν ↦ by ext1 x; exact (QνSimple_apply ν x).symm
  refine le_antisymm ?_ ?_
  · refine ciSup_le fun ν ↦ ?_
    rw [← LinearMap.comp_apply, ← LinearMap.rTensor_comp, hcomp_eq ν]
    exact (S₀.tensorNorm_rTensor_le (QνSimple 𝕜 p μ ν) u).trans
      (mul_le_of_le_one_left (S₀.tensorNorm_nonneg u) (opNorm_QνSimple_le ν))
  · obtain ⟨n, η, x, rfl⟩ := exists_fin_sum_tmul_lp u
    obtain ⟨ν₀, hν₀⟩ := lpSimple_isProperlyPresented η
    have hfix : LinearMap.rTensor E (QνToSimple 𝕜 p μ ν₀).toLinearMap
        (LinearMap.rTensor E (LpSimpleSubmodule 𝕜 p μ).subtype
          (∑ k : Fin n, η k ⊗ₜ[𝕜] x k)) = ∑ k : Fin n, η k ⊗ₜ[𝕜] x k := by
      rw [← LinearMap.comp_apply, ← LinearMap.rTensor_comp, hcomp_eq ν₀, map_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [LinearMap.rTensor_tmul, ContinuousLinearMap.coe_coe, QνSimple_apply_of_mem ν₀ (hν₀ k)]
    simpa only [hfix] using le_ciSup
      (bddAbove_lp0ToLp S₀ (LinearMap.rTensor E (LpSimpleSubmodule 𝕜 p μ).subtype
        (∑ k : Fin n, η k ⊗ₜ[𝕜] x k))) ν₀

/-- `lp0ToLpLSpace (lpToLp0LSpace S) = S`. -/
@[simp]
theorem lp0ToLp_lpToLp0 [SigmaFinite μ] (S : LSpace 𝕜 (Lp 𝕜 p μ) E) :
    lp0ToLpLSpace (lpToLp0LSpace S) = S := by
  ext u
  rw [lp0ToLpLSpace_tensorNorm_eq_iSup]
  have hcomp_eq : ∀ ν : FiniteMeasPartition μ p,
      (LpSimpleSubmodule 𝕜 p μ).subtype.comp (QνToSimple 𝕜 p μ ν).toLinearMap =
        (Qν 𝕜 p μ ν).toLinearMap := fun ν ↦ by ext1 x; exact coe_QνToSimple ν x
  refine le_antisymm ?_ ?_
  · refine ciSup_le fun ν ↦ ?_
    rw [lpToLp0LSpace_tensorNorm, ← LinearMap.comp_apply, ← LinearMap.rTensor_comp, hcomp_eq ν]
    exact (S.tensorNorm_rTensor_le (Qν 𝕜 p μ ν) u).trans
      (mul_le_of_le_one_left (S.tensorNorm_nonneg u) (opNorm_Qν_le ν))
  · by_cases hnt : Nontrivial (Lp 𝕜 p μ)
    · obtain ⟨n, ξ, x, rfl⟩ := exists_fin_sum_tmul_lp u
      refine le_of_forall_pos_lt_add fun ε hε ↦ ?_
      let M : ℝ := ∑ k : Fin n, S.norm (x k) + 1
      have hM : 0 < M := by
        linarith [Finset.sum_nonneg (s := Finset.univ) fun k : Fin n ↦ fun _ ↦ S.norm_nonneg (x k)]
      obtain ⟨ν₀, hν₀⟩ := exists_partition_norm_Qν_sub_lt ξ (div_pos hε hM)
      let u₀ : Lp 𝕜 p μ ⊗[𝕜] E :=
        LinearMap.rTensor E (Qν 𝕜 p μ ν₀).toLinearMap (∑ k : Fin n, ξ k ⊗ₜ[𝕜] x k)
      have hdiff : S.tensorNorm ((∑ k : Fin n, ξ k ⊗ₜ[𝕜] x k) - u₀) ≤
          (∑ k : Fin n, S.norm (x k)) * (ε / M) := by
        have hde : (∑ k : Fin n, ξ k ⊗ₜ[𝕜] x k) - u₀ =
            ∑ k : Fin n, (ξ k - Qν 𝕜 p μ ν₀ (ξ k)) ⊗ₜ[𝕜] x k := by
          dsimp [u₀]; rw [map_sum, ← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [LinearMap.rTensor_tmul, ContinuousLinearMap.coe_coe, TensorProduct.sub_tmul]
        rw [hde]
        refine (tensorNorm_sum_le_lp S _).trans ?_
        calc ∑ k : Fin n, S.tensorNorm ((ξ k - Qν 𝕜 p μ ν₀ (ξ k)) ⊗ₜ[𝕜] x k)
            = ∑ k : Fin n, ‖ξ k - Qν 𝕜 p μ ν₀ (ξ k)‖ * S.norm (x k) :=
              Finset.sum_congr rfl fun k _ ↦ S.tensorNorm_tmul _ _
          _ ≤ ∑ k : Fin n, (ε / M) * S.norm (x k) := Finset.sum_le_sum fun k _ ↦
              mul_le_mul_of_nonneg_right (by rw [norm_sub_rev]; exact (hν₀ k).le) (S.norm_nonneg _)
          _ = (∑ k : Fin n, S.norm (x k)) * (ε / M) := by rw [← Finset.mul_sum, mul_comm]
      have htail : (∑ k : Fin n, S.norm (x k)) * (ε / M) < ε :=
        (mul_lt_mul_of_pos_right (lt_add_one _) (div_pos hε hM)).trans_eq (mul_div_cancel₀ ε hM.ne')
      have hν₀_eq : (lpToLp0LSpace S).tensorNorm
          (LinearMap.rTensor E (QνToSimple 𝕜 p μ ν₀).toLinearMap (∑ k : Fin n, ξ k ⊗ₜ[𝕜] x k)) =
          S.tensorNorm u₀ := by
        rw [lpToLp0LSpace_tensorNorm, ← LinearMap.comp_apply, ← LinearMap.rTensor_comp,
          hcomp_eq ν₀]
      have htri : S.tensorNorm (∑ k : Fin n, ξ k ⊗ₜ[𝕜] x k) ≤
          S.tensorNorm u₀ + S.tensorNorm ((∑ k : Fin n, ξ k ⊗ₜ[𝕜] x k) - u₀) := by
        simpa only [add_sub_cancel] using
          S.tensorNorm_add_le u₀ ((∑ k : Fin n, ξ k ⊗ₜ[𝕜] x k) - u₀)
      have hsup := le_ciSup
        (bddAbove_lp0ToLp (lpToLp0LSpace S) (∑ k : Fin n, ξ k ⊗ₜ[𝕜] x k)) ν₀
      rw [hν₀_eq] at hsup; linarith
    · rw [not_nontrivial_iff_subsingleton] at hnt
      have hu0 : u = 0 := Subsingleton.elim u 0; subst hu0; simp

/-- `lp0ToLpLSpace S₀` induces the same norm on `E` as `S₀`. -/
@[simp]
theorem lp0ToLpLSpace_norm [SigmaFinite μ] [Nontrivial (Lp 𝕜 p μ)] [Nontrivial (LpSimple 𝕜 p μ)]
    (S₀ : LSpace 𝕜 (LpSimple 𝕜 p μ) E) (x : E) :
    (lp0ToLpLSpace S₀).norm x = S₀.norm x := by
  have heq := lpToLp0LSpace_norm (lp0ToLpLSpace S₀) x
  rw [lpToLp0_lp0ToLp] at heq; exact heq.symm

variable (𝕜 p μ E) in
/-- Bijective correspondence between `L_p(X)`-space structures and `L_p^0(X)`-space structures
on `E`. -/
def lpLSpaceEquiv [SigmaFinite μ] :
    LSpace 𝕜 (Lp 𝕜 p μ) E ≃ LSpace 𝕜 (LpSimple 𝕜 p μ) E where
  toFun := lpToLp0LSpace
  invFun := lp0ToLpLSpace
  left_inv := lp0ToLp_lpToLp0
  right_inv := lpToLp0_lp0ToLp

section OperatorEquivalence

variable {G : Type*} [AddCommGroup G] [Module 𝕜 G]

omit [Fact (1 ≤ p)] in
private theorem lTensorMap_rTensor_subtype (φ : G →ₗ[𝕜] E) (u : LpSimple 𝕜 p μ ⊗[𝕜] G) :
    lTensorMap (Lp 𝕜 p μ) φ (LinearMap.rTensor G (LpSimpleSubmodule 𝕜 p μ).subtype u) =
      LinearMap.rTensor E (LpSimpleSubmodule 𝕜 p μ).subtype
        (lTensorMap (LpSimple 𝕜 p μ) φ u) := by
  induction u using TensorProduct.inductionOn with
  | tmul ξ x => simp
  | add u₁ u₂ h₁ h₂ => simp only [map_add, h₁, h₂]

private theorem lTensorMap_rTensor_QνToSimple [SigmaFinite μ] (ν : FiniteMeasPartition μ p)
    (φ : G →ₗ[𝕜] E) (u : Lp 𝕜 p μ ⊗[𝕜] G) :
    lTensorMap (LpSimple 𝕜 p μ) φ (LinearMap.rTensor G (QνToSimple 𝕜 p μ ν).toLinearMap u) =
      LinearMap.rTensor E (QνToSimple 𝕜 p μ ν).toLinearMap (lTensorMap (Lp 𝕜 p μ) φ u) := by
  induction u using TensorProduct.inductionOn with
  | tmul ξ x => simp
  | add u₁ u₂ h₁ h₂ => simp only [map_add, h₁, h₂]

private theorem tensorNorm_lTensor_le_iff [SigmaFinite μ]
    (S₁ : LSpace 𝕜 (Lp 𝕜 p μ) G) (S₂ : LSpace 𝕜 (Lp 𝕜 p μ) E) (φ : G →ₗ[𝕜] E)
    {C : ℝ} (hC0 : 0 ≤ C) :
    (∀ u₀ : LpSimple 𝕜 p μ ⊗[𝕜] G,
        (lpToLp0LSpace S₂).tensorNorm (lTensorMap (LpSimple 𝕜 p μ) φ u₀) ≤
          C * (lpToLp0LSpace S₁).tensorNorm u₀) ↔
      (∀ u : Lp 𝕜 p μ ⊗[𝕜] G,
        S₂.tensorNorm (lTensorMap (Lp 𝕜 p μ) φ u) ≤ C * S₁.tensorNorm u) := by
  constructor
  · intro h u
    rw [← lp0ToLp_lpToLp0 S₁, ← lp0ToLp_lpToLp0 S₂, lp0ToLpLSpace_tensorNorm_eq_iSup,
      lp0ToLpLSpace_tensorNorm_eq_iSup]
    refine ciSup_le fun ν ↦ ?_
    rw [← lTensorMap_rTensor_QνToSimple]
    exact (h _).trans (mul_le_mul_of_nonneg_left (le_ciSup (bddAbove_lp0ToLp _ u) ν) hC0)
  · intro h u₀
    rw [lpToLp0LSpace_tensorNorm, lpToLp0LSpace_tensorNorm, ← lTensorMap_rTensor_subtype]
    exact h _

/-- `IsLBounded` is preserved under restricting from `L_p(X)` to `L_p^0(X)`. -/
theorem isLBounded_lpToLp0_iff [SigmaFinite μ]
    (S₁ : LSpace 𝕜 (Lp 𝕜 p μ) G) (S₂ : LSpace 𝕜 (Lp 𝕜 p μ) E) (φ : G →ₗ[𝕜] E) :
    IsLBounded (lpToLp0LSpace S₁) (lpToLp0LSpace S₂) φ ↔ IsLBounded S₁ S₂ φ := by
  rw [isLBounded_def, isLBounded_def]
  exact exists_congr fun C ↦ and_congr_right fun hC0 ↦ tensorNorm_lTensor_le_iff S₁ S₂ φ hC0

/-- `lbNorm` is preserved under restricting from `L_p(X)` to `L_p^0(X)`. -/
theorem lbNorm_lpToLp0 [SigmaFinite μ]
    (S₁ : LSpace 𝕜 (Lp 𝕜 p μ) G) (S₂ : LSpace 𝕜 (Lp 𝕜 p μ) E) (φ : G →ₗ[𝕜] E) :
    lbNorm (lpToLp0LSpace S₁) (lpToLp0LSpace S₂) φ = lbNorm S₁ S₂ φ := by
  rw [lbNorm_def, lbNorm_def]; congr 1; ext C
  exact and_congr_right fun hC0 ↦ tensorNorm_lTensor_le_iff S₁ S₂ φ hC0

/-- `IsLContractive` is preserved under restricting from `L_p(X)` to `L_p^0(X)`. -/
theorem isLContractive_lpToLp0_iff [SigmaFinite μ]
    (S₁ : LSpace 𝕜 (Lp 𝕜 p μ) G) (S₂ : LSpace 𝕜 (Lp 𝕜 p μ) E) (φ : G →ₗ[𝕜] E) :
    IsLContractive (lpToLp0LSpace S₁) (lpToLp0LSpace S₂) φ ↔ IsLContractive S₁ S₂ φ := by
  rw [isLContractive_def, isLContractive_def]
  simpa only [one_mul] using tensorNorm_lTensor_le_iff S₁ S₂ φ zero_le_one

/-- `IsLIsometric` is preserved under restricting from `L_p(X)` to `L_p^0(X)`. -/
theorem isLIsometric_lpToLp0_iff [SigmaFinite μ]
    (S₁ : LSpace 𝕜 (Lp 𝕜 p μ) G) (S₂ : LSpace 𝕜 (Lp 𝕜 p μ) E) (φ : G →ₗ[𝕜] E) :
    IsLIsometric (lpToLp0LSpace S₁) (lpToLp0LSpace S₂) φ ↔ IsLIsometric S₁ S₂ φ := by
  rw [isLIsometric_def, isLIsometric_def]
  constructor
  · intro h u
    rw [← lp0ToLp_lpToLp0 S₁, ← lp0ToLp_lpToLp0 S₂, lp0ToLpLSpace_tensorNorm_eq_iSup,
      lp0ToLpLSpace_tensorNorm_eq_iSup]
    refine congrArg iSup (funext fun ν ↦ ?_)
    rw [← lTensorMap_rTensor_QνToSimple]; exact h _
  · intro h u₀
    rw [lpToLp0LSpace_tensorNorm, lpToLp0LSpace_tensorNorm, ← lTensorMap_rTensor_subtype]; exact h _

/-- `IsLBounded` is preserved under extending from `L_p^0(X)` to `L_p(X)`. -/
theorem isLBounded_lp0ToLp_iff [SigmaFinite μ]
    (S₁ : LSpace 𝕜 (LpSimple 𝕜 p μ) G) (S₂ : LSpace 𝕜 (LpSimple 𝕜 p μ) E) (φ : G →ₗ[𝕜] E) :
    IsLBounded (lp0ToLpLSpace S₁) (lp0ToLpLSpace S₂) φ ↔ IsLBounded S₁ S₂ φ := by
  simpa only [lpToLp0_lp0ToLp] using
    (isLBounded_lpToLp0_iff (lp0ToLpLSpace S₁) (lp0ToLpLSpace S₂) φ).symm

/-- `lbNorm` is preserved under extending from `L_p^0(X)` to `L_p(X)`. -/
theorem lbNorm_lp0ToLp [SigmaFinite μ]
    (S₁ : LSpace 𝕜 (LpSimple 𝕜 p μ) G) (S₂ : LSpace 𝕜 (LpSimple 𝕜 p μ) E) (φ : G →ₗ[𝕜] E) :
    lbNorm (lp0ToLpLSpace S₁) (lp0ToLpLSpace S₂) φ = lbNorm S₁ S₂ φ := by
  simpa only [lpToLp0_lp0ToLp] using
    (lbNorm_lpToLp0 (lp0ToLpLSpace S₁) (lp0ToLpLSpace S₂) φ).symm

/-- `IsLContractive` is preserved under extending from `L_p^0(X)` to `L_p(X)`. -/
theorem isLContractive_lp0ToLp_iff [SigmaFinite μ]
    (S₁ : LSpace 𝕜 (LpSimple 𝕜 p μ) G) (S₂ : LSpace 𝕜 (LpSimple 𝕜 p μ) E) (φ : G →ₗ[𝕜] E) :
    IsLContractive (lp0ToLpLSpace S₁) (lp0ToLpLSpace S₂) φ ↔ IsLContractive S₁ S₂ φ := by
  simpa only [lpToLp0_lp0ToLp] using
    (isLContractive_lpToLp0_iff (lp0ToLpLSpace S₁) (lp0ToLpLSpace S₂) φ).symm

/-- `IsLIsometric` is preserved under extending from `L_p^0(X)` to `L_p(X)`. -/
theorem isLIsometric_lp0ToLp_iff [SigmaFinite μ]
    (S₁ : LSpace 𝕜 (LpSimple 𝕜 p μ) G) (S₂ : LSpace 𝕜 (LpSimple 𝕜 p μ) E) (φ : G →ₗ[𝕜] E) :
    IsLIsometric (lp0ToLpLSpace S₁) (lp0ToLpLSpace S₂) φ ↔ IsLIsometric S₁ S₂ φ := by
  simpa only [lpToLp0_lp0ToLp] using
    (isLIsometric_lpToLp0_iff (lp0ToLpLSpace S₁) (lp0ToLpLSpace S₂) φ).symm

end OperatorEquivalence

section StructurePreservation

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace 𝕜 X]

/-- Restricting `minLSpace 𝕜 (Lp 𝕜 p μ) X` to `LpSimple 𝕜 p μ` recovers
`minLSpace 𝕜 (LpSimple 𝕜 p μ) X`. -/
@[simp]
theorem lpToLp0_minLSpace :
    lpToLp0LSpace (minLSpace 𝕜 (Lp 𝕜 p μ) X) = minLSpace 𝕜 (LpSimple 𝕜 p μ) X := by
  ext u
  rw [lpToLp0LSpace_tensorNorm, minLSpace_tensorNorm, minLSpace_tensorNorm]
  have heq : LinearMap.rTensor X (LpSimpleSubmodule 𝕜 p μ).subtype u =
      TensorProduct.map (LpSimpleSubmodule 𝕜 p μ).subtypeₗᵢ.toLinearMap
        (LinearIsometry.id : X →ₗᵢ[𝕜] X).toLinearMap u := by
    induction u using TensorProduct.inductionOn with
    | tmul ξ x => rfl
    | add u₁ u₂ h₁ h₂ => simp only [map_add, h₁, h₂]
  rw [heq]
  exact TensorProduct.injectiveSeminorm_map_linearIsometry
    (LpSimpleSubmodule 𝕜 p μ).subtypeₗᵢ LinearIsometry.id u

/-- Extending `minLSpace 𝕜 (LpSimple 𝕜 p μ) X` to `Lp 𝕜 p μ` recovers
`minLSpace 𝕜 (Lp 𝕜 p μ) X`. -/
@[simp]
theorem lp0ToLp_minLSpace [SigmaFinite μ] :
    lp0ToLpLSpace (minLSpace 𝕜 (LpSimple 𝕜 p μ) X) = minLSpace 𝕜 (Lp 𝕜 p μ) X := by
  calc lp0ToLpLSpace (minLSpace 𝕜 (LpSimple 𝕜 p μ) X)
      = lp0ToLpLSpace (lpToLp0LSpace (minLSpace 𝕜 (Lp 𝕜 p μ) X)) := by rw [lpToLp0_minLSpace]
    _ = minLSpace 𝕜 (Lp 𝕜 p μ) X := lp0ToLp_lpToLp0 _

variable {ι : Type*} {Y : ι → Type*}
  [∀ i, NormedAddCommGroup (Y i)] [∀ i, NormedSpace 𝕜 (Y i)]

/-- Restricting `l1DirectSumLSpace S` to `LpSimple 𝕜 p μ` commutes with `l1DirectSumLSpace`. -/
@[simp]
theorem lpToLp0_l1DirectSumLSpace (S : ∀ i, LSpace 𝕜 (Lp 𝕜 p μ) (Y i)) :
    lpToLp0LSpace (l1DirectSumLSpace S) = l1DirectSumLSpace (fun i ↦ lpToLp0LSpace (S i)) := by
  ext u
  rw [lpToLp0LSpace_tensorNorm, l1DirectSumLSpace_tensorNorm_eq_tsum,
    l1DirectSumLSpace_tensorNorm_eq_tsum]
  refine tsum_congr fun i ↦ ?_
  rw [L1DirectSum.tensorRightDirectSumEquiv_rTensor, lpToLp0LSpace_tensorNorm]

/-- Extending `l1DirectSumLSpace S₀` to `Lp 𝕜 p μ` commutes with `l1DirectSumLSpace`. -/
@[simp]
theorem lp0ToLp_l1DirectSumLSpace [SigmaFinite μ] (S₀ : ∀ i, LSpace 𝕜 (LpSimple 𝕜 p μ) (Y i)) :
    lp0ToLpLSpace (l1DirectSumLSpace S₀) = l1DirectSumLSpace (fun i ↦ lp0ToLpLSpace (S₀ i)) := by
  have h : lpToLp0LSpace (l1DirectSumLSpace (fun i ↦ lp0ToLpLSpace (S₀ i))) =
      l1DirectSumLSpace S₀ := by
    rw [lpToLp0_l1DirectSumLSpace]; congr 1; funext i; exact lpToLp0_lp0ToLp (S₀ i)
  rw [← h, lp0ToLp_lpToLp0]

end StructurePreservation

end LpEquivalence

end Papers.arxiv_2109_01786

end

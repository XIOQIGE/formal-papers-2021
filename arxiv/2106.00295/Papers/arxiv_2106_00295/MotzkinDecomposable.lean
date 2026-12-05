module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Haoran Zhu, "On the Polyhedrality of the
   Chvatal-Gomory Closure", arXiv:2106.00295v1, https://arxiv.org/abs/2106.00295. Original paper
   copyright (c) 2021 Haoran Zhu, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original author is
   implied. See README.md.
-/

public import Mathlib.Data.List.TFAE
public import Papers.arxiv_2106_00295.ClosedConvexCG
public import Papers.arxiv_2106_00295.KeyFaceLemma

import PaperLib.Optimization.IntegerProgramming.IntegerHull.Meyer
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Chvátal–Gomory Closure of Motzkin-Decomposable Sets

Main sufficiency and equivalence theorems for the polyhedrality and finite generation of the
Chvátal–Gomory closure of Motzkin-decomposable sets, together with the integer-hull equivalence
via Meyer's theorem and Dey–Morán necessity, formalized in Lean with standard axioms for
`arXiv:2106.00295v1`.

## Main declarations

- `exists_finset_cgHalfspace_subset_of_isMotzkinDecomposable`: every Motzkin-decomposable set `K`
  with rational polyhedral recession cone admits a finite subset `F ⊆ Fin n → ℤ` such that
  `(⋂ f ∈ F, cgHalfspace K f) ⊆ K`.
- `isCGFinitelyGenerated_of_isMotzkinDecomposable_of_isRationalPolyhedralCone`,
  `isRationalPolyhedron_cgClosure_of_isMotzkinDecomposable_of_isRationalPolyhedralCone`:
  finite generation and rational polyhedrality of `cgClosure K` under rational polyhedral
  recession cone.
- `isRationalPolyhedralCone_recessionCone_of_isRationalPolyhedron_cgClosure`: converse necessity
  for nonempty `cgClosure K`.
- `isCGFinitelyGenerated_tfae_of_isMotzkinDecomposable`: three-way equivalence (`TFAE`) among
  finite generation of `cgClosure K`, rational polyhedrality of `cgClosure K`, and rational
  polyhedrality of `Set.recessionCone ℝ K` for Motzkin-decomposable `K` with nonempty `cgClosure K`.
- `isRationalPolyhedron_cgClosure_iff_isConvexPolyhedron_integerHullEuc`,
  `isCGFinitelyGenerated_iff_isConvexPolyhedron_integerHullEuc`: for a Motzkin-decomposable set `K`
  with an interior integer point, `cgClosure K` is a rational polyhedron (and finitely generated)
  if and only if `integerHullEuc K` is a convex polyhedron.
- `posShiftedQuadrant`: non-degenerate unbounded planar Motzkin-decomposable witness with interior
  integer point `(1, 1)` and strict inclusion `cgClosure posShiftedQuadrant ⊂ posShiftedQuadrant`.

## Source correspondence

Corresponds to `CGclosure_arxiv.tex` (`arXiv:2106.00295v1`):
- `` (Section 4.1, lines 735–739, proof lines 869–881) —
  `exists_finset_cgHalfspace_subset_of_isMotzkinDecomposable`.
- `` (Section 1.1, lines 180–188, proof Section 4.2 lines 905–908) —
  `isCGFinitelyGenerated_tfae_of_isMotzkinDecomposable`.
- `` (Section 1.1, lines 193–196, proof Section 4.2 lines 919–922) —
  `isRationalPolyhedron_cgClosure_iff_isConvexPolyhedron_integerHullEuc`,
  `isCGFinitelyGenerated_iff_isConvexPolyhedron_integerHullEuc`.

## Formalization Notes

In `arXiv:2106.00295v1` (``, lines 180–188), implications
`(1) → (3)` and `(2) → (3)` use `` and therefore require
`(cgClosure K).Nonempty`
(see `ExamplesAndErrata.lean` for `motzkinEmptyCG`, where `cgClosure motzkinEmptyCG = ∅` is
finitely generated yet `Set.recessionCone ℝ motzkinEmptyCG` is not rational polyhedral). Corollary 1
(`cor: main`) holds unconditionally as stated because `(interior K ∩ intPointsEuc n).Nonempty`
forces `(cgClosure K).Nonempty`. See `README.md#formalization-notes`.
-/

public section

noncomputable section

open Affine Filter Set Topology
open scoped InnerProductSpace Matrix Pointwise

namespace Papers.arxiv_2106_00295

/-! ### 1. Closest-point separation and Motzkin face properties -/

private lemma exists_unit_dir_separating_of_notMem {n : ℕ}
    {K : Set (EuclideanSpace ℝ (Fin n))} (hclosed : IsClosed K) (hconv : Convex ℝ K)
    {x₀ x : EuclideanSpace ℝ (Fin n)} (hx₀ : x₀ ∈ K) (hx_aff : x ∈ affineSpan ℝ K)
    (hx_not : x ∉ K) :
    ∃ π ∈ (affineSpan ℝ K).direction,
      ‖π‖ = 1 ∧
      (∀ r ∈ (Set.recessionCone ℝ K : Set (EuclideanSpace ℝ (Fin n))), ⟪π, r⟫_ℝ ≤ 0) ∧
      supportFun K π < (⟪π, x⟫_ℝ : EReal) := by
  let R : ℝ := ‖x - x₀‖
  let S : Set (EuclideanSpace ℝ (Fin n)) := K ∩ Metric.closedBall x R
  have hS_ne : S.Nonempty := ⟨x₀, hx₀, by
    rw [Metric.mem_closedBall, dist_eq_norm, norm_sub_rev]⟩
  have hS_comp : IsCompact S := (isCompact_closedBall x R).inter_left hclosed
  have hcont : ContinuousOn (fun y : EuclideanSpace ℝ (Fin n) ↦ ‖y - x‖ ^ 2) S :=
    ((continuous_id.sub continuous_const).norm.pow 2).continuousOn
  obtain ⟨z, hzS, hz_min⟩ := hS_comp.exists_isMinOn hS_ne hcont
  have hzK : z ∈ K := hzS.1
  have hz_all : ∀ y ∈ K, ‖z - x‖ ^ 2 ≤ ‖y - x‖ ^ 2 := fun y hyK ↦ by
    by_cases hy_ball : y ∈ Metric.closedBall x R
    · exact hz_min ⟨hyK, hy_ball⟩
    · have hz_le_R : ‖z - x‖ ≤ R := by
        simpa [Metric.mem_closedBall, dist_eq_norm] using hzS.2
      have hR_lt_y : R < ‖y - x‖ := by
        simpa [Metric.mem_closedBall, dist_eq_norm] using hy_ball
      exact pow_le_pow_left₀ (norm_nonneg _) (hz_le_R.trans hR_lt_y.le) 2
  let v : EuclideanSpace ℝ (Fin n) := x - z
  have hv_ne : v ≠ 0 := fun h0 ↦ hx_not ((sub_eq_zero.mp h0).symm ▸ hzK)
  have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv_ne
  have hv_dir : v ∈ (affineSpan ℝ K).direction := by
    simpa only [v, vsub_eq_sub] using
      AffineSubspace.vsub_mem_direction hx_aff (mem_affineSpan ℝ hzK)
  have hv_le_K : ∀ y ∈ K, ⟪v, y - z⟫_ℝ ≤ 0 := fun y hyK ↦ by
    by_contra hpos; push Not at hpos
    let denom : ℝ := ‖y - z‖ ^ 2 + 1
    have hdenom_pos : 0 < denom := by positivity
    let t : ℝ := min 1 (⟪v, y - z⟫_ℝ / denom)
    have ht_pos : 0 < t := lt_min zero_lt_one (div_pos hpos hdenom_pos)
    have ht_le_one : t ≤ 1 := min_le_left _ _
    have ht_le_ratio : t ≤ ⟪v, y - z⟫_ℝ / denom := min_le_right _ _
    have hcomb_mem : z + t • (y - z) ∈ K := by
      have hcomb : (1 - t) • z + t • y = z + t • (y - z) := by
        rw [sub_smul, one_smul, smul_sub]; abel
      rw [← hcomb]
      exact hconv hzK hyK (sub_nonneg.mpr ht_le_one) ht_pos.le (sub_add_cancel 1 t)
    have hsq_le : ‖z - x‖ ^ 2 ≤ ‖(z + t • (y - z)) - x‖ ^ 2 := hz_all _ hcomb_mem
    have hrew : (z + t • (y - z)) - x = (-v) + t • (y - z) := by dsimp only [v]; abel
    have hnorm_v : ‖z - x‖ ^ 2 = ‖-v‖ ^ 2 := by dsimp only [v]; rw [neg_sub]
    rw [hnorm_v, hrew, norm_add_sq_real, inner_neg_left, real_inner_smul_right,
      norm_smul, Real.norm_of_nonneg ht_pos.le, mul_pow] at hsq_le
    have hmul_pos : 2 * t * ⟪v, y - z⟫_ℝ ≤ t ^ 2 * ‖y - z‖ ^ 2 := by linarith
    have hcancel : 2 * ⟪v, y - z⟫_ℝ ≤ t * ‖y - z‖ ^ 2 := by
      have h1 : t * (2 * ⟪v, y - z⟫_ℝ) ≤ t * (t * ‖y - z‖ ^ 2) := by linarith
      exact le_of_mul_le_mul_left h1 ht_pos
    have ht_prod : t * ‖y - z‖ ^ 2 ≤ ⟪v, y - z⟫_ℝ * (‖y - z‖ ^ 2 / denom) := by
      have h := mul_le_mul_of_nonneg_right ht_le_ratio (sq_nonneg ‖y - z‖)
      linarith [show (⟪v, y - z⟫_ℝ / denom) * ‖y - z‖ ^ 2 =
        ⟪v, y - z⟫_ℝ * (‖y - z‖ ^ 2 / denom) by ring]
    have hratio_lt : ‖y - z‖ ^ 2 / denom < 1 :=
      (div_lt_one hdenom_pos).mpr (by dsimp only [denom]; linarith)
    have hlt_inner : t * ‖y - z‖ ^ 2 < ⟪v, y - z⟫_ℝ :=
      ht_prod.trans_lt (by nlinarith)
    linarith
  let π : EuclideanSpace ℝ (Fin n) := ‖v‖⁻¹ • v
  have hπ_dir : π ∈ (affineSpan ℝ K).direction := (affineSpan ℝ K).direction.smul_mem _ hv_dir
  have hπ_norm : ‖π‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hv_pos.le), inv_mul_cancel₀ hv_pos.ne']
  have hπ_le : ∀ y ∈ K, ⟪π, y⟫_ℝ ≤ ⟪π, z⟫_ℝ := fun y hyK ↦ by
    have h := mul_le_mul_of_nonneg_left (hv_le_K y hyK) (inv_nonneg.mpr hv_pos.le)
    rw [← real_inner_smul_left, inner_sub_right] at h
    linarith
  have hπ_rec : ∀ r ∈ (Set.recessionCone ℝ K : Set (EuclideanSpace ℝ (Fin n))), ⟪π, r⟫_ℝ ≤ 0 :=
    fun r hr ↦ by
    have hz_r : z + (1 : ℝ) • r ∈ K := Set.mem_recessionCone.mp hr z hzK 1 zero_le_one
    have h := hπ_le _ hz_r
    rw [one_smul, inner_add_right] at h
    linarith
  have hsup_le : supportFun K π ≤ (⟪π, z⟫_ℝ : EReal) :=
    supportFun_le_iff.mpr fun y hyK ↦ EReal.coe_le_coe_iff.mpr (hπ_le y hyK)
  have hlt_x : ⟪π, z⟫_ℝ < ⟪π, x⟫_ℝ := by
    have hdiff : ⟪π, x⟫_ℝ - ⟪π, z⟫_ℝ = ‖v‖ := by
      rw [← inner_sub_right]
      change ⟪‖v‖⁻¹ • v, v⟫_ℝ = ‖v‖
      rw [real_inner_smul_left, real_inner_self_eq_norm_sq, sq, ← mul_assoc,
        inv_mul_cancel₀ hv_pos.ne', one_mul]
    linarith
  exact ⟨π, hπ_dir, hπ_norm, hπ_rec, hsup_le.trans_lt (EReal.coe_lt_coe_iff.mpr hlt_x)⟩

private lemma piFace_supporting_and_motzkin {n : ℕ}
    {K : Set (EuclideanSpace ℝ (Fin n))} (hK : IsMotzkinDecomposable K)
    (hrec : IsRationalPolyhedralCone (Set.recessionCone ℝ K)) (hne : K.Nonempty)
    {π : EuclideanSpace ℝ (Fin n)} (hπ_norm : ‖π‖ = 1)
    (hπ_rec : ∀ r ∈ (Set.recessionCone ℝ K : Set (EuclideanSpace ℝ (Fin n))), ⟪π, r⟫_ℝ ≤ 0) :
    IsSupportingFace K π ∧
      IsMotzkinDecomposable (piFace K π) ∧
      IsRationalPolyhedralCone (Set.recessionCone ℝ (piFace K π)) ∧
      π ∉ (affineSpan ℝ (piFace K π)).direction := by
  have hK_closed : IsClosed K := hK.isClosed
  have hK_conv : Convex ℝ K := hK.convex
  obtain ⟨C, D, hC_comp, hC_conv, hD_closed, hK_CD⟩ := hK
  obtain ⟨x₀, hx₀⟩ := hne
  obtain ⟨c₀, hc₀, _, _, _⟩ := Set.mem_add.mp (hK_CD ▸ hx₀)
  have hC_ne : C.Nonempty := ⟨c₀, hc₀⟩
  have hD_eq : (D : Set (EuclideanSpace ℝ (Fin n))) = Set.recessionCone ℝ K := by
    rw [hK_CD, recessionCone_compact_add_closedCone hC_comp hC_ne hD_closed]
  obtain ⟨R, hR_rat, hR_hull⟩ := hrec
  have hK_eq : K = C + (PointedCone.hull ℝ (R : Set (EuclideanSpace ℝ (Fin n))) :
      Set (EuclideanSpace ℝ (Fin n))) := by
    rw [hK_CD, hD_eq, congrArg SetLike.coe hR_hull.symm]
  have hcont : ContinuousOn (fun y : EuclideanSpace ℝ (Fin n) ↦ ⟪π, y⟫_ℝ) C :=
    (continuous_const.inner continuous_id).continuousOn
  obtain ⟨c_star, hc_star, hc_max⟩ := hC_comp.exists_isMaxOn hC_ne hcont
  let μ₀ : ℝ := ⟪π, c_star⟫_ℝ
  have hc_star_K : c_star ∈ K :=
    hK_CD ▸ Set.mem_add.mpr ⟨c_star, hc_star, 0, D.zero_mem, add_zero _⟩
  have hsup_eq : supportFun K π = (μ₀ : EReal) := by
    refine le_antisymm (supportFun_le_iff.mpr fun x hxK ↦ ?_) ?_
    · obtain ⟨y, hyC, d, hdD, rfl⟩ := Set.mem_add.mp (hK_CD ▸ hxK)
      have hy_le : ⟪π, y⟫_ℝ ≤ μ₀ := hc_max hyC
      have hd_le : ⟪π, d⟫_ℝ ≤ 0 := hπ_rec d (hD_eq ▸ hdD)
      exact EReal.coe_le_coe_iff.mpr (by rw [inner_add_right]; linarith)
    · simpa [μ₀] using le_supportFun hc_star_K
  have hF_ne : (piFace K π).Nonempty := ⟨c_star, hc_star_K, hsup_eq.symm⟩
  have hπ_ne : π ≠ 0 := fun h0 ↦ by rw [h0, norm_zero] at hπ_norm; norm_num at hπ_norm
  have hface : IsSupportingFace K π := ⟨hπ_ne, hsup_eq ▸ EReal.coe_lt_top μ₀, hF_ne⟩
  let R₀ : Finset (EuclideanSpace ℝ (Fin n)) := R.filter fun r ↦ ⟪π, r⟫_ℝ = 0
  have hF_eq : piFace K π = (piFace K π ∩ C) +
      (PointedCone.hull ℝ (R₀ : Set (EuclideanSpace ℝ (Fin n))) :
        Set (EuclideanSpace ℝ (Fin n))) := by
    have hm := piFace_motzkin_eq hK_eq hF_ne
    simpa only [R₀, Finset.coe_filter, Finset.mem_coe] using hm
  let D_π : PointedCone ℝ (EuclideanSpace ℝ (Fin n)) :=
    PointedCone.hull ℝ (R₀ : Set (EuclideanSpace ℝ (Fin n)))
  have hDπ_closed : IsClosed (D_π : Set (EuclideanSpace ℝ (Fin n))) :=
    IsPolyhedralCone.isClosed (Submodule.fg_span R₀.finite_toSet)
  have hCπ_comp : IsCompact (piFace K π ∩ C) :=
    hC_comp.inter_left (isClosed_piFace hK_closed π)
  have hCπ_conv : Convex ℝ (piFace K π ∩ C) := (convex_piFace hK_conv π).inter hC_conv
  have hF_motz : IsMotzkinDecomposable (piFace K π) :=
    ⟨piFace K π ∩ C, D_π, hCπ_comp, hCπ_conv, hDπ_closed, hF_eq⟩
  have hCπ_ne : (piFace K π ∩ C).Nonempty := ⟨c_star, ⟨hc_star_K, hsup_eq.symm⟩, hc_star⟩
  have hrec_F : Set.recessionCone ℝ (piFace K π) = D_π := by
    apply SetLike.ext'
    rw [hF_eq, recessionCone_compact_add_closedCone hCπ_comp hCπ_ne hDπ_closed]
  have hF_rat_rec : IsRationalPolyhedralCone (Set.recessionCone ℝ (piFace K π)) :=
    ⟨R₀, (Finset.coe_subset.mpr (Finset.filter_subset _ R)).trans hR_rat, hrec_F.symm⟩
  have hπ_not_dir : π ∉ (affineSpan ℝ (piFace K π)).direction := by
    intro hmem
    have hle_ker : (affineSpan ℝ (piFace K π)).direction ≤ (innerSL ℝ π).ker := by
      rw [direction_affineSpan, vectorSpan_def, Submodule.span_le]
      rintro _ ⟨x, hxF, y, hyF, rfl⟩
      dsimp only
      rw [SetLike.mem_coe, LinearMap.mem_ker, ContinuousLinearMap.coe_coe, innerSL_apply_apply,
        vsub_eq_sub, inner_sub_right]
      have hx_eq : ⟪π, x⟫_ℝ = μ₀ := EReal.coe_eq_coe_iff.mp (hsup_eq ▸ hxF.2)
      have hy_eq : ⟪π, y⟫_ℝ = μ₀ := EReal.coe_eq_coe_iff.mp (hsup_eq ▸ hyF.2)
      linarith
    have hzero : ⟪π, π⟫_ℝ = 0 := hle_ker hmem
    rw [real_inner_self_eq_norm_sq, hπ_norm, one_pow] at hzero
    norm_num at hzero
  exact ⟨hface, hF_motz, hF_rat_rec, hπ_not_dir⟩

/-! ### 2. Inductive proof of finite CG representation (`prop: rational_recession_cone_thin`) -/

private lemma exists_finset_cgHalfspace_subset_aux {n : ℕ} :
    ∀ (d : ℕ) (K : Set (EuclideanSpace ℝ (Fin n))),
      Module.finrank ℝ (affineSpan ℝ K).direction ≤ d →
      IsMotzkinDecomposable K →
      IsRationalPolyhedralCone (Set.recessionCone ℝ K) →
      ∃ F : Finset (Fin n → ℤ), (⋂ f ∈ F, cgHalfspace K f) ⊆ K := by
  intro d
  induction d with
  | zero =>
    intro K hdim hK hrec
    rcases K.eq_empty_or_nonempty with rfl | hKne
    · refine ⟨{0}, fun x hx ↦ ?_⟩
      have h0 : x ∈ cgHalfspace ∅ (0 : Fin n → ℤ) :=
        Set.mem_iInter₂.mp hx 0 (Finset.mem_singleton_self 0)
      rw [cgHalfspace_def, Set.mem_ofPred_eq, intVec_zero, supportFun_empty, erealFloor_bot,
        inner_zero_left] at h0
      exact False.elim ((EReal.bot_lt_coe 0).not_ge h0)
    · obtain ⟨x₀, hx₀⟩ := hKne
      obtain ⟨F_aff, hF_aff⟩ := exists_finset_cgHalfspace_subset_affineSpan hK hrec ⟨x₀, hx₀⟩
      have hW_bot : (affineSpan ℝ K).direction = ⊥ :=
        Submodule.finrank_eq_zero.mp (Nat.eq_zero_of_le_zero hdim)
      refine ⟨F_aff, fun x hx ↦ ?_⟩
      have hx_aff : x ∈ affineSpan ℝ K := hF_aff hx
      have hsub : x -ᵥ x₀ ∈ (affineSpan ℝ K).direction :=
        AffineSubspace.vsub_mem_direction hx_aff (mem_affineSpan ℝ hx₀)
      rw [hW_bot, Submodule.mem_bot, vsub_eq_sub, sub_eq_zero] at hsub
      exact hsub ▸ hx₀
  | succ k ih =>
    intro K hdim hK hrec
    rcases K.eq_empty_or_nonempty with rfl | hKne
    · refine ⟨{0}, fun x hx ↦ ?_⟩
      have h0 : x ∈ cgHalfspace ∅ (0 : Fin n → ℤ) :=
        Set.mem_iInter₂.mp hx 0 (Finset.mem_singleton_self 0)
      rw [cgHalfspace_def, Set.mem_ofPred_eq, intVec_zero, supportFun_empty, erealFloor_bot,
        inner_zero_left] at h0
      exact False.elim ((EReal.bot_lt_coe 0).not_ge h0)
    · obtain ⟨x₀, hx₀⟩ := hKne
      obtain ⟨F_aff, hF_aff⟩ := exists_finset_cgHalfspace_subset_affineSpan hK hrec ⟨x₀, hx₀⟩
      let W : Submodule ℝ (EuclideanSpace ℝ (Fin n)) := (affineSpan ℝ K).direction
      by_cases hW_bot : W = ⊥
      · refine ⟨F_aff, fun x hx ↦ ?_⟩
        have hx_aff : x ∈ affineSpan ℝ K := hF_aff hx
        have hsub : x -ᵥ x₀ ∈ W :=
          AffineSubspace.vsub_mem_direction hx_aff (mem_affineSpan ℝ hx₀)
        rw [hW_bot, Submodule.mem_bot, vsub_eq_sub, sub_eq_zero] at hsub
        exact hsub ▸ hx₀
      · classical
        let piSet : Set (EuclideanSpace ℝ (Fin n)) :=
          Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ∩ (W : Set (EuclideanSpace ℝ (Fin n))) ∩
            ⋂ r ∈ (Set.recessionCone ℝ K : Set (EuclideanSpace ℝ (Fin n))),
              {π : EuclideanSpace ℝ (Fin n) | ⟪π, r⟫_ℝ ≤ 0}
        have hpi_comp : IsCompact piSet := by
          have h1 : IsCompact (Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ∩ (W : Set _)) :=
            (isCompact_sphere 0 1).inter_right W.isClosed_of_finiteDimensional
          have h2 : IsClosed
              (⋂ r ∈ (Set.recessionCone ℝ K : Set (EuclideanSpace ℝ (Fin n))),
                {π : EuclideanSpace ℝ (Fin n) | ⟪π, r⟫_ℝ ≤ 0}) :=
            isClosed_biInter fun _ _ ↦
              isClosed_le (continuous_id.inner continuous_const) continuous_const
          exact h1.inter_right h2
        have hface_nhds : ∀ π : piSet,
            ∃ (F_π : Finset (Fin n → ℤ)) (ε_π : ℝ), 0 < ε_π ∧
              ∀ π' : EuclideanSpace ℝ (Fin n), ‖π' - π.1‖ < ε_π →
                ∀ x ∈ ⋂ f ∈ F_π, cgHalfspace K f,
                  (⟪π', x⟫_ℝ : EReal) ≤ supportFun K π' := by
          intro π
          have hπ_norm : ‖π.1‖ = 1 := by
            simpa [Metric.mem_sphere, dist_zero_right] using π.2.1.1
          have hπ_rec : ∀ r ∈ (Set.recessionCone ℝ K : Set (EuclideanSpace ℝ (Fin n))),
              ⟪π.1, r⟫_ℝ ≤ 0 := fun r hr ↦ Set.mem_iInter₂.mp π.2.2 r hr
          obtain ⟨hface, hF_motz, hF_rat_rec, hπ_not_dir⟩ :=
            piFace_supporting_and_motzkin hK hrec ⟨x₀, hx₀⟩ hπ_norm hπ_rec
          have hWF_lt : (affineSpan ℝ (piFace K π.1)).direction < W := by
            refine lt_of_le_of_ne
              (AffineSubspace.direction_le (affineSpan_mono ℝ (piFace_subset K π.1)))
              fun heq ↦ hπ_not_dir ?_
            rw [heq]; exact π.2.1.2
          have hfinrank_lt : Module.finrank ℝ (affineSpan ℝ (piFace K π.1)).direction <
              Module.finrank ℝ W := Submodule.finrank_strictMono hWF_lt
          have hF_subset : ∃ F_sub : Finset (Fin n → ℤ),
              (⋂ f ∈ F_sub, cgHalfspace (piFace K π.1) f) ⊆ piFace K π.1 :=
            ih (piFace K π.1) (Nat.le_of_lt_succ (lt_of_lt_of_le hfinrank_lt hdim))
              hF_motz hF_rat_rec
          have hF_fg : IsCGFinitelyGenerated (piFace K π.1) :=
            isCGFinitelyGenerated_iff_exists_finset_subset.mpr hF_subset
          obtain ⟨F_π, ε_π, hε_pos, _, hpt, _⟩ :=
            exists_cg_polyhedron_pointwise_valid_nhds_of_piFace hK hrec hface hF_fg
          exact ⟨F_π, ε_π, hε_pos, hpt⟩
        choose F_π ε_π hε_pos hpt_valid using hface_nhds
        let rad : EuclideanSpace ℝ (Fin n) → ℝ :=
          fun π ↦ if h : π ∈ piSet then ε_π ⟨π, h⟩ else 1
        let cuts : EuclideanSpace ℝ (Fin n) → Finset (Fin n → ℤ) :=
          fun π ↦ if h : π ∈ piSet then F_π ⟨π, h⟩ else ∅
        have hopen : ∀ π ∈ piSet, IsOpen (Metric.ball π (rad π)) := fun _ _ ↦ Metric.isOpen_ball
        have hcover : piSet ⊆ ⋃ π ∈ piSet, Metric.ball π (rad π) := fun π hπ ↦
          Set.mem_biUnion hπ (Metric.mem_ball_self (by simpa [rad, hπ] using hε_pos ⟨π, hπ⟩))
        obtain ⟨S, hS_sub, hS_fin, hS_cover⟩ := hpi_comp.elim_finite_subcover_image hopen hcover
        let S_fin : Finset (EuclideanSpace ℝ (Fin n)) := hS_fin.toFinset
        refine ⟨F_aff ∪ S_fin.biUnion cuts, fun x hx ↦ ?_⟩
        have hx_aff : x ∈ affineSpan ℝ K := hF_aff <| Set.mem_iInter₂.mpr fun f hf ↦
          Set.mem_iInter₂.mp hx f (Finset.mem_union_left _ hf)
        by_contra hx_notK
        obtain ⟨π', hπ'_dir, hπ'_norm, hπ'_rec, hsup_lt⟩ :=
          exists_unit_dir_separating_of_notMem hK.isClosed hK.convex hx₀ hx_aff hx_notK
        have hπ'_mem : π' ∈ piSet :=
          ⟨⟨by simpa [Metric.mem_sphere, dist_zero_right] using hπ'_norm, hπ'_dir⟩,
            Set.mem_iInter₂.mpr hπ'_rec⟩
        obtain ⟨π, hπS, hπ'_ball⟩ := Set.mem_iUnion₂.mp (hS_cover hπ'_mem)
        have hπ_mem : π ∈ piSet := hS_sub hπS
        have hπ_Sfin : π ∈ S_fin := hS_fin.mem_toFinset.mpr hπS
        have hdist : ‖π' - π‖ < ε_π ⟨π, hπ_mem⟩ := by
          have h := Metric.mem_ball.mp hπ'_ball
          rwa [dist_eq_norm, show rad π = ε_π ⟨π, hπ_mem⟩ by simp [rad, hπ_mem]] at h
        have hx_cuts : x ∈ ⋂ f ∈ F_π ⟨π, hπ_mem⟩, cgHalfspace K f := by
          refine Set.mem_iInter₂.mpr fun f hf ↦ Set.mem_iInter₂.mp hx f ?_
          refine Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨π, hπ_Sfin, ?_⟩)
          dsimp only [cuts]
          split_ifs
          exact hf
        exact not_le_of_gt hsup_lt (hpt_valid ⟨π, hπ_mem⟩ π' hdist x hx_cuts)

/-- **Proposition (`prop: rational_recession_cone_thin`)**: if `K` is a Motzkin-decomposable set
in `EuclideanSpace ℝ (Fin n)` with rational polyhedral recession cone, then there exists a finite
subset `F ⊆ Fin n → ℤ` such that `(⋂ f ∈ F, cgHalfspace K f) ⊆ K`. -/
theorem exists_finset_cgHalfspace_subset_of_isMotzkinDecomposable {n : ℕ}
    {K : Set (EuclideanSpace ℝ (Fin n))} (hK : IsMotzkinDecomposable K)
    (hrec : IsRationalPolyhedralCone (Set.recessionCone ℝ K)) :
    ∃ F : Finset (Fin n → ℤ), (⋂ f ∈ F, cgHalfspace K f) ⊆ K :=
  exists_finset_cgHalfspace_subset_aux
    (Module.finrank ℝ (affineSpan ℝ K).direction) K le_rfl hK hrec

/-! ### 3. Main Motzkin-decomposable equivalence (`theo: motzkin_equiv`) -/

/-- If `K` is Motzkin-decomposable and its recession cone is a rational polyhedral cone, then its
Chvátal–Gomory closure `cgClosure K` is finitely generated. -/
theorem isCGFinitelyGenerated_of_isMotzkinDecomposable_of_isRationalPolyhedralCone {n : ℕ}
    {K : Set (EuclideanSpace ℝ (Fin n))} (hK : IsMotzkinDecomposable K)
    (hrec : IsRationalPolyhedralCone (Set.recessionCone ℝ K)) :
    IsCGFinitelyGenerated K :=
  isCGFinitelyGenerated_iff_exists_finset_subset.mpr
    (exists_finset_cgHalfspace_subset_of_isMotzkinDecomposable hK hrec)

/-- If `K` is Motzkin-decomposable and its recession cone is a rational polyhedral cone, then its
Chvátal–Gomory closure `cgClosure K` is a rational polyhedron. -/
theorem isRationalPolyhedron_cgClosure_of_isMotzkinDecomposable_of_isRationalPolyhedralCone
    {n : ℕ} {K : Set (EuclideanSpace ℝ (Fin n))} (hK : IsMotzkinDecomposable K)
    (hrec : IsRationalPolyhedralCone (Set.recessionCone ℝ K)) :
    IsRationalPolyhedron (cgClosure K) :=
  (isCGFinitelyGenerated_of_isMotzkinDecomposable_of_isRationalPolyhedralCone hK
    hrec).isRationalPolyhedron

/-- If `K` is Motzkin-decomposable, `cgClosure K` is nonempty, and `cgClosure K` is a rational
polyhedron, then `Set.recessionCone ℝ K` is a rational polyhedral cone. -/
theorem isRationalPolyhedralCone_recessionCone_of_isRationalPolyhedron_cgClosure {n : ℕ}
    {K : Set (EuclideanSpace ℝ (Fin n))} (hK : IsMotzkinDecomposable K)
    (hne : (cgClosure K).Nonempty) (hpoly : IsRationalPolyhedron (cgClosure K)) :
    IsRationalPolyhedralCone (Set.recessionCone ℝ K) := by
  obtain ⟨_, R, _, _, hR_int, _, hrec_cg⟩ :=
    exists_finset_conv_add_cone_of_isRationalPolyhedron_euc hpoly hne
  refine ⟨R, hR_int.trans (intPointsEuc_subset_ratPointsEuc n), SetLike.ext' ?_⟩
  rw [← recessionCone_cgClosure_eq hK.isClosed hK.convex hne]
  exact hrec_cg.symm

/-- **Main Motzkin-decomposable equivalence (`theo: motzkin_equiv`)**: for a Motzkin-decomposable
set `K ⊆ EuclideanSpace ℝ (Fin n)` with nonempty `cgClosure K`, the following are equivalent:
1. `cgClosure K` is finitely generated (`IsCGFinitelyGenerated K`);
2. `cgClosure K` is a rational polyhedron (`IsRationalPolyhedron (cgClosure K)`);
3. `Set.recessionCone ℝ K` is a rational polyhedral cone (`IsRationalPolyhedralCone ...`). -/
theorem isCGFinitelyGenerated_tfae_of_isMotzkinDecomposable {n : ℕ}
    {K : Set (EuclideanSpace ℝ (Fin n))} (hK : IsMotzkinDecomposable K)
    (hne : (cgClosure K).Nonempty) :
    [IsCGFinitelyGenerated K,
      IsRationalPolyhedron (cgClosure K),
      IsRationalPolyhedralCone (Set.recessionCone ℝ K)].TFAE := by
  tfae_have 1 → 2 := fun h ↦ h.isRationalPolyhedron
  tfae_have 2 → 3 := fun h ↦
    isRationalPolyhedralCone_recessionCone_of_isRationalPolyhedron_cgClosure hK hne h
  tfae_have 3 → 1 := fun h ↦
    isCGFinitelyGenerated_of_isMotzkinDecomposable_of_isRationalPolyhedralCone hK h
  tfae_finish

/-- Equivalence `(1) ↔ (2)` in Theorem `theo: motzkin_equiv` for Motzkin-decomposable sets with
nonempty `cgClosure K`. -/
theorem isCGFinitelyGenerated_iff_isRationalPolyhedron_cgClosure_of_isMotzkinDecomposable
    {n : ℕ} {K : Set (EuclideanSpace ℝ (Fin n))} (hK : IsMotzkinDecomposable K)
    (hne : (cgClosure K).Nonempty) :
    IsCGFinitelyGenerated K ↔ IsRationalPolyhedron (cgClosure K) :=
  (isCGFinitelyGenerated_tfae_of_isMotzkinDecomposable hK hne).out 1 2

/-- Equivalence `(1) ↔ (3)` in Theorem `theo: motzkin_equiv` for Motzkin-decomposable sets with
nonempty `cgClosure K`. -/
theorem isCGFinitelyGenerated_iff_isRationalPolyhedralCone_recessionCone_of_isMotzkinDecomposable
    {n : ℕ} {K : Set (EuclideanSpace ℝ (Fin n))} (hK : IsMotzkinDecomposable K)
    (hne : (cgClosure K).Nonempty) :
    IsCGFinitelyGenerated K ↔ IsRationalPolyhedralCone (Set.recessionCone ℝ K) :=
  (isCGFinitelyGenerated_tfae_of_isMotzkinDecomposable hK hne).out 1 3

/-- Equivalence `(2) ↔ (3)` in Theorem `theo: motzkin_equiv` for Motzkin-decomposable sets with
nonempty `cgClosure K`. -/
theorem isRationalPolyhedron_cgClosure_iff_isRationalPolyhedralCone_recessionCone_of_isMotzkinDecomp
    {n : ℕ} {K : Set (EuclideanSpace ℝ (Fin n))} (hK : IsMotzkinDecomposable K)
    (hne : (cgClosure K).Nonempty) :
    IsRationalPolyhedron (cgClosure K) ↔ IsRationalPolyhedralCone (Set.recessionCone ℝ K) :=
  (isCGFinitelyGenerated_tfae_of_isMotzkinDecomposable hK hne).out 2 3

/-! ### 4. Meyer's theorem bridge and integer-hull corollary (`cor: main`) -/

/-- **Meyer's theorem in `EuclideanSpace ℝ (Fin n)`**: the integer hull of any rational polyhedron
is a rational polyhedron. -/
theorem isRationalPolyhedron_integerHullEuc_of_isRationalPolyhedron {n : ℕ}
    {P : Set (EuclideanSpace ℝ (Fin n))} (hP : IsRationalPolyhedron P) :
    IsRationalPolyhedron (integerHullEuc P) := by
  rw [isRationalPolyhedron_def, ofLp_image_integerHullEuc]
  exact _root_.isRationalPolyhedron_integerHull hP

/-- The integer hull of `cgClosure K` coincides with the integer hull of `K`. -/
theorem integerHullEuc_cgClosure_eq {n : ℕ} (K : Set (EuclideanSpace ℝ (Fin n))) :
    integerHullEuc (cgClosure K) = integerHullEuc K := by
  rw [integerHullEuc_def, integerHullEuc_def, cgClosure_inter_intPointsEuc]

private lemma nonempty_cgClosure_of_interior_inter_intPointsEuc {n : ℕ}
    {K : Set (EuclideanSpace ℝ (Fin n))} (hint : (interior K ∩ intPointsEuc n).Nonempty) :
    (cgClosure K).Nonempty := by
  obtain ⟨z, hz_int, hz_Z⟩ := hint
  have hz_mem : z ∈ cgClosure K ∩ intPointsEuc n := by
    rw [cgClosure_inter_intPointsEuc]; exact ⟨interior_subset hz_int, hz_Z⟩
  exact ⟨z, hz_mem.1⟩

/-- **Integer-hull polyhedrality equivalence (`cor: main`)**: if `K` is a Motzkin-decomposable set
in `EuclideanSpace ℝ (Fin n)` containing an integer lattice point in its interior, then
`cgClosure K` is a rational polyhedron if and only if `integerHullEuc K` is a convex polyhedron. -/
theorem isRationalPolyhedron_cgClosure_iff_isConvexPolyhedron_integerHullEuc {n : ℕ}
    {K : Set (EuclideanSpace ℝ (Fin n))} (hK : IsMotzkinDecomposable K)
    (hint : (interior K ∩ intPointsEuc n).Nonempty) :
    IsRationalPolyhedron (cgClosure K) ↔ TauCeti.IsConvexPolyhedron (integerHullEuc K) := by
  constructor
  · intro hpoly_cg
    have hpoly_ih : IsRationalPolyhedron (integerHullEuc K) := by
      rw [← integerHullEuc_cgClosure_eq K]
      exact isRationalPolyhedron_integerHullEuc_of_isRationalPolyhedron hpoly_cg
    exact hpoly_ih.isConvexPolyhedron
  · intro hpoly_ih
    have hrec : IsRationalPolyhedralCone (Set.recessionCone ℝ K) :=
      isRationalPolyhedralCone_recessionCone_of_isConvexPolyhedron_integerHull
        hK.isClosed hK.convex hint hpoly_ih
    exact isRationalPolyhedron_cgClosure_of_isMotzkinDecomposable_of_isRationalPolyhedralCone
      hK hrec

/-- Stronger version of `cor: main`: `cgClosure K` is a rational polyhedron if and only if
`integerHullEuc K` is a rational polyhedron. -/
theorem isRationalPolyhedron_cgClosure_iff_isRationalPolyhedron_integerHullEuc {n : ℕ}
    {K : Set (EuclideanSpace ℝ (Fin n))} (hK : IsMotzkinDecomposable K)
    (hint : (interior K ∩ intPointsEuc n).Nonempty) :
    IsRationalPolyhedron (cgClosure K) ↔ IsRationalPolyhedron (integerHullEuc K) :=
  ⟨fun h ↦ integerHullEuc_cgClosure_eq K ▸
      isRationalPolyhedron_integerHullEuc_of_isRationalPolyhedron h,
    fun h ↦ (isRationalPolyhedron_cgClosure_iff_isConvexPolyhedron_integerHullEuc hK hint).mpr
      h.isConvexPolyhedron⟩

/-- Finite-generation version of `cor: main`: under `IsMotzkinDecomposable K` and
`(interior K ∩ intPointsEuc n).Nonempty`, `cgClosure K` is finitely generated if and only if
`integerHullEuc K` is a convex polyhedron. -/
theorem isCGFinitelyGenerated_iff_isConvexPolyhedron_integerHullEuc {n : ℕ}
    {K : Set (EuclideanSpace ℝ (Fin n))} (hK : IsMotzkinDecomposable K)
    (hint : (interior K ∩ intPointsEuc n).Nonempty) :
    IsCGFinitelyGenerated K ↔ TauCeti.IsConvexPolyhedron (integerHullEuc K) := by
  rw [isCGFinitelyGenerated_iff_isRationalPolyhedron_cgClosure_of_isMotzkinDecomposable hK
    (nonempty_cgClosure_of_interior_inter_intPointsEuc hint)]
  exact isRationalPolyhedron_cgClosure_iff_isConvexPolyhedron_integerHullEuc hK hint

/-! ### 5. Non-degenerate intended-domain witness for main theorems -/

/-- Shifted planar orthant $\{x \in \mathbb{R}^2 \mid \tfrac{1}{2} \le x_0,\ \tfrac{1}{2} \le x_1\}$
jointly inhabiting the hypotheses and conclusions of Theorem `theo: motzkin_equiv` and Corollary
`cor: main` with strict inclusion `cgClosure posShiftedQuadrant ⊂ posShiftedQuadrant`. -/
def posShiftedQuadrant : Set (EuclideanSpace ℝ (Fin 2)) :=
  {x | 1 / 2 ≤ x.ofLp 0 ∧ 1 / 2 ≤ x.ofLp 1}

/-- Definitional unfolding of `posShiftedQuadrant`. -/
lemma posShiftedQuadrant_def :
    posShiftedQuadrant = {x | 1 / 2 ≤ x.ofLp 0 ∧ 1 / 2 ≤ x.ofLp 1} := by rfl

/-- Coordinate membership characterization for `posShiftedQuadrant`. -/
@[simp, grind =] lemma mem_posShiftedQuadrant_iff {x : EuclideanSpace ℝ (Fin 2)} :
    x ∈ posShiftedQuadrant ↔ 1 / 2 ≤ x.ofLp 0 ∧ 1 / 2 ≤ x.ofLp 1 := by rfl

/-- `posShiftedQuadrant` is Motzkin-decomposable. -/
theorem isMotzkinDecomposable_posShiftedQuadrant : IsMotzkinDecomposable posShiftedQuadrant := by
  let p₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1 / 2, 1 / 2]
  let e₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
  let e₁ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 1]
  let D : PointedCone ℝ (EuclideanSpace ℝ (Fin 2)) := PointedCone.hull ℝ ({e₀, e₁} : Set _)
  refine ⟨{p₀}, D, isCompact_singleton, convex_singleton p₀,
    IsPolyhedralCone.isClosed (Submodule.fg_span ({e₀, e₁} : Set _).toFinite), ?_⟩
  ext x; constructor
  · rintro ⟨hx0, hx1⟩
    let d : EuclideanSpace ℝ (Fin 2) := (x.ofLp 0 - 1 / 2) • e₀ + (x.ofLp 1 - 1 / 2) • e₁
    have hd_mem : d ∈ D := D.add_mem
      (PointedCone.smul_mem D (sub_nonneg.mpr hx0) (PointedCone.subset_hull (Or.inl rfl)))
      (PointedCone.smul_mem D (sub_nonneg.mpr hx1) (PointedCone.subset_hull (Or.inr rfl)))
    refine Set.mem_add.mpr ⟨p₀, rfl, d, hd_mem, ?_⟩
    ext i; fin_cases i <;> simp [p₀, d, e₀, e₁]
  · rintro ⟨_, rfl, d, hd, rfl⟩
    have hd_nn : 0 ≤ d.ofLp 0 ∧ 0 ≤ d.ofLp 1 := by
      change d ∈ PointedCone.hull ℝ ({e₀, e₁} : Set (EuclideanSpace ℝ (Fin 2))) at hd
      induction hd using Submodule.span_induction with
      | mem x hx => rcases hx with rfl | rfl <;> simp [e₀, e₁]
      | zero => simp
      | add x y _ _ hx hy =>
        exact ⟨by simpa using add_nonneg hx.1 hy.1, by simpa using add_nonneg hx.2 hy.2⟩
      | smul c x _ hx =>
        exact ⟨by rw [← Nonneg.coe_smul, PiLp.smul_apply, smul_eq_mul]; exact mul_nonneg c.2 hx.1,
          by rw [← Nonneg.coe_smul, PiLp.smul_apply, smul_eq_mul]; exact mul_nonneg c.2 hx.2⟩
    simp only [mem_posShiftedQuadrant_iff, PiLp.add_apply, p₀, Matrix.cons_val_zero,
      Matrix.cons_val_one]
    exact ⟨by linarith [hd_nn.1], by linarith [hd_nn.2]⟩

/-- The integer lattice point `(1, 1)` lies in the interior of `posShiftedQuadrant`. -/
theorem one_one_mem_interior_posShiftedQuadrant_inter_intPointsEuc :
    intVec ![1, 1] ∈ interior posShiftedQuadrant ∩ intPointsEuc 2 := by
  refine ⟨?_, intVec_mem_intPointsEuc _⟩
  have hc0 : Continuous (fun x : EuclideanSpace ℝ (Fin 2) ↦ x.ofLp 0) :=
    (continuous_apply 0).comp (PiLp.continuous_ofLp 2 _)
  have hc1 : Continuous (fun x : EuclideanSpace ℝ (Fin 2) ↦ x.ofLp 1) :=
    (continuous_apply 1).comp (PiLp.continuous_ofLp 2 _)
  let U : Set (EuclideanSpace ℝ (Fin 2)) := {x | 1 / 2 < x.ofLp 0 ∧ 1 / 2 < x.ofLp 1}
  rw [mem_interior]
  refine ⟨U, fun _ hx ↦ ⟨hx.1.le, hx.2.le⟩,
    (isOpen_lt continuous_const hc0).inter (isOpen_lt continuous_const hc1), ?_⟩
  simp only [U, Set.mem_ofPred_eq, intVec_ofLp, Matrix.cons_val_zero, Matrix.cons_val_one,
    Int.cast_one]
  norm_num

/-- `(1/2, 1/2)` lies in `posShiftedQuadrant` but outside `cgClosure posShiftedQuadrant`. -/
theorem posShiftedQuadrant_ne_cgClosure : posShiftedQuadrant ≠ cgClosure posShiftedQuadrant := by
  intro hEq
  let p₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1 / 2, 1 / 2]
  have hp₀_mem : p₀ ∈ posShiftedQuadrant := by simp [p₀]
  have hsup : supportFun posShiftedQuadrant (intVec ![-1, 0]) ≤ ((-1 / 2 : ℝ) : EReal) := by
    rw [supportFun_le_iff]; intro x hx
    rw [inner_intVec_left, Fin.sum_univ_two, EReal.coe_le_coe_iff]
    simp only [Fin.isValue, Matrix.cons_val_zero, Int.cast_neg, Int.cast_one, Matrix.cons_val_one,
      Int.cast_zero, zero_mul, add_zero]
    linarith [hx.1]
  have hfl :
      erealFloor (supportFun posShiftedQuadrant (intVec ![-1, 0])) ≤ ((-1 : ℝ) : EReal) := by
    have hf : ⌊(-1 / 2 : ℝ)⌋ = -1 := Int.floor_eq_iff.mpr ⟨by norm_num, by norm_num⟩
    simpa [erealFloor_coe, hf] using erealFloor_mono hsup
  rw [hEq] at hp₀_mem
  have hcg := (Set.mem_iInter.mp hp₀_mem.2 ![-1, 0]).trans hfl
  rw [EReal.coe_le_coe_iff, inner_intVec_left, Fin.sum_univ_two] at hcg
  simp only [p₀, Fin.isValue, Matrix.cons_val_zero, Int.cast_neg, Int.cast_one, Matrix.cons_val_one,
    Int.cast_zero, zero_mul, add_zero] at hcg
  norm_num at hcg

/-- The recession cone of `posShiftedQuadrant` is a rational polyhedral cone. -/
theorem isRationalPolyhedralCone_recessionCone_posShiftedQuadrant :
    IsRationalPolyhedralCone (Set.recessionCone ℝ posShiftedQuadrant) := by
  refine ⟨{intVec ![1, 0], intVec ![0, 1]}, ?_, SetLike.ext' ?_⟩
  · intro r hr
    rw [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hr
    rcases hr with rfl | rfl <;> exact intPointsEuc_subset_ratPointsEuc 2 ⟨_, rfl⟩
  · ext r
    constructor
    · intro hr
      have hr_nn : 0 ≤ r.ofLp 0 ∧ 0 ≤ r.ofLp 1 := by
        rw [SetLike.mem_coe] at hr
        induction hr using Submodule.span_induction with
        | mem x hx =>
          rw [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl <;> simp
        | zero => simp
        | add a b _ _ ha hb =>
          exact ⟨by simpa using add_nonneg ha.1 hb.1, by simpa using add_nonneg ha.2 hb.2⟩
        | smul c a _ ha =>
          exact ⟨by rw [← Nonneg.coe_smul, PiLp.smul_apply, smul_eq_mul]; exact mul_nonneg c.2 ha.1,
            by rw [← Nonneg.coe_smul, PiLp.smul_apply, smul_eq_mul]; exact mul_nonneg c.2 ha.2⟩
      rw [SetLike.mem_coe, Set.mem_recessionCone]
      intro x hx t ht
      rw [mem_posShiftedQuadrant_iff] at hx ⊢
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      exact ⟨by nlinarith [hx.1, hr_nn.1], by nlinarith [hx.2, hr_nn.2]⟩
    · intro hr
      rw [SetLike.mem_coe, Set.mem_recessionCone] at hr
      have hp₀ : WithLp.toLp 2 ![1 / 2, 1 / 2] ∈ posShiftedQuadrant := by simp
      have hm := hr _ hp₀ 1 zero_le_one
      rw [one_smul, mem_posShiftedQuadrant_iff] at hm
      simp only [Fin.isValue, PiLp.add_apply, Matrix.cons_val_zero, Matrix.cons_val_one] at hm
      have h1 : 0 ≤ r.ofLp 0 := by linarith [hm.1]
      have h2 : 0 ≤ r.ofLp 1 := by linarith [hm.2]
      have hr_eq : r = r.ofLp 0 • intVec ![1, 0] + r.ofLp 1 • intVec ![0, 1] := by
        ext i; fin_cases i <;> simp
      rw [SetLike.mem_coe, hr_eq]
      exact Submodule.add_mem _
        (PointedCone.smul_mem _ h1 (PointedCone.subset_hull (Finset.mem_coe.mpr (by simp))))
        (PointedCone.smul_mem _ h2 (PointedCone.subset_hull (Finset.mem_coe.mpr (by simp))))

/-- Joint intended-domain witness verifying that `posShiftedQuadrant` inhabits all hypotheses and
conclusions of `theo: motzkin_equiv` and `cor: main` simultaneously. -/
theorem posShiftedQuadrant_main_theorems_witness :
    IsMotzkinDecomposable posShiftedQuadrant ∧
      (cgClosure posShiftedQuadrant).Nonempty ∧
      (interior posShiftedQuadrant ∩ intPointsEuc 2).Nonempty ∧
      IsRationalPolyhedralCone (Set.recessionCone ℝ posShiftedQuadrant) ∧
      IsCGFinitelyGenerated posShiftedQuadrant ∧
      IsRationalPolyhedron (cgClosure posShiftedQuadrant) ∧
      TauCeti.IsConvexPolyhedron (integerHullEuc posShiftedQuadrant) := by
  have hK := isMotzkinDecomposable_posShiftedQuadrant
  have hint : (interior posShiftedQuadrant ∩ intPointsEuc 2).Nonempty :=
    ⟨intVec ![1, 1], one_one_mem_interior_posShiftedQuadrant_inter_intPointsEuc⟩
  have hne := nonempty_cgClosure_of_interior_inter_intPointsEuc hint
  have hrec := isRationalPolyhedralCone_recessionCone_posShiftedQuadrant
  have hfg := isCGFinitelyGenerated_of_isMotzkinDecomposable_of_isRationalPolyhedralCone hK hrec
  have hpoly_cg := ((isCGFinitelyGenerated_tfae_of_isMotzkinDecomposable hK hne).out 1 2).mp hfg
  have hpoly_ih :=
    (isRationalPolyhedron_cgClosure_iff_isConvexPolyhedron_integerHullEuc hK hint).mp hpoly_cg
  exact ⟨hK, hne, hint, hrec, hfg, hpoly_cg, hpoly_ih⟩

end Papers.arxiv_2106_00295

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Heinz H. Bauschke, Manish Krishan Lal,
   Xianfu Wang, "The projection onto the cross", arXiv:2108.04382 (v2),
   https://arxiv.org/abs/2108.04382. Original paper copyright (c) 2021-2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2108_04382.Auxiliary
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.SetTheory.Cardinal.Basic

import Mathlib.Analysis.InnerProductSpace.Orthonormal
import Mathlib.Analysis.InnerProductSpace.Projection.Reflection
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.SetTheory.Cardinal.Arithmetic

/-!
# The Projection onto the Cross: Main Result and Benchmarks

This module formalizes Section 4 of Bauschke, Lal, and Wang, *The projection onto the cross*
(`arXiv:2108.04382v2`), together with a concrete infinite-dimensional benchmark on `ℓ²(ℕ, ℝ)`,
under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2108_04382.nearestPts_cross_of_inner_eq_zero`,
  `Papers.arxiv_2108_04382.infDist_cross_of_inner_eq_zero`,
  `Papers.arxiv_2108_04382.half_infDist_sq_cross_of_inner_eq_zero`.
- `Papers.arxiv_2108_04382.quarter_norm_sq_sub_le_crossObj_starProjection`,
  `Papers.arxiv_2108_04382.crossLambdaMinus_notMem_pair`,
  `Papers.arxiv_2108_04382.crossLambdaPlus_notMem_pair`,
  `Papers.arxiv_2108_04382.crossCand_crossLambdaMinus_mem_cross`,
  `Papers.arxiv_2108_04382.nearestPts_cross_of_inner_ne_zero_of_ne`,
  `Papers.arxiv_2108_04382.half_infDist_sq_cross_of_inner_ne_zero_of_ne`,
  `Papers.arxiv_2108_04382.half_infDist_sq_cross_eq_quarter_of_inner_ne_zero_of_ne`.
- `Papers.arxiv_2108_04382.crossObj_starProjection_of_eq_or_eq_neg`,
  `Papers.arxiv_2108_04382.nearestPts_cross_eq_iUnion_starProjection_of_eq_or_eq_neg`,
  `Papers.arxiv_2108_04382.nearestPts_cross_eq_sphere_union_of_eq_or_eq_neg`,
  `Papers.arxiv_2108_04382.half_infDist_sq_cross_of_eq_or_eq_neg`.
- `Papers.arxiv_2108_04382.isProximinal_cross`,
  `Papers.arxiv_2108_04382.cross_projection_trichotomy`.
- `Papers.arxiv_2108_04382.zero_fst_mem_nearestPts_cross_of_eq_or_eq_neg`,
  `Papers.arxiv_2108_04382.zero_snd_mem_nearestPts_cross_of_eq_or_eq_neg`,
  `Papers.arxiv_2108_04382.crossCand_zero`,
  `Papers.arxiv_2108_04382.crossSphereParam`,
  `Papers.arxiv_2108_04382.injOn_crossSphereParam_posHemisphere`,
  `Papers.arxiv_2108_04382.zero_fst_notMem_image_crossSphereParam_posHemisphere`,
  `Papers.arxiv_2108_04382.nearestPts_cross_eq_disjoint_posHemisphere`,
  `Papers.arxiv_2108_04382.cardinal_mk_nearestPts_cross_eq_sphere`,
  `Papers.arxiv_2108_04382.nearestPts_cross_euclideanSpace_eq_sphericalCoords_union`.
- `Papers.arxiv_2108_04382.cross_real_eq`, `Papers.arxiv_2108_04382.cross_real_eq_union`,
  `Papers.arxiv_2108_04382.nearestPts_cross_real_of_abs_lt`,
  `Papers.arxiv_2108_04382.nearestPts_cross_real_of_abs_gt`,
  `Papers.arxiv_2108_04382.nearestPts_cross_real_of_abs_eq`,
  `Papers.arxiv_2108_04382.cross_real_trichotomy`.
- `Papers.arxiv_2108_04382.not_finiteDimensional_l2_nat`,
  `Papers.arxiv_2108_04382.isProximinal_cross_l2_nat`,
  `Papers.arxiv_2108_04382.l2_nat_cross_branch_one`,
  `Papers.arxiv_2108_04382.l2_nat_cross_branch_two`,
  `Papers.arxiv_2108_04382.l2_nat_cross_branch_three`.

## Source correspondence

- Section 4 (`p:trivial`): `nearestPts_cross_of_inner_eq_zero`,
  `infDist_cross_of_inner_eq_zero`, `half_infDist_sq_cross_of_inner_eq_zero`.
- Section 4 (`p:single`, `e:yay1`, `e:yay2`, `e:holy`):
  `quarter_norm_sq_sub_le_crossObj_starProjection`, `crossLambdaMinus_notMem_pair`,
  `crossLambdaPlus_notMem_pair`, `crossCand_crossLambdaMinus_mem_cross`,
  `nearestPts_cross_of_inner_ne_zero_of_ne`, `half_infDist_sq_cross_of_inner_ne_zero_of_ne`,
  `half_infDist_sq_cross_eq_quarter_of_inner_ne_zero_of_ne`.
- Section 4 (`p:multi`, `e:210807b`, `e:210807c`):
  `crossObj_starProjection_of_eq_or_eq_neg`,
  `nearestPts_cross_eq_iUnion_starProjection_of_eq_or_eq_neg`,
  `nearestPts_cross_eq_sphere_union_of_eq_or_eq_neg`,
  `half_infDist_sq_cross_of_eq_or_eq_neg`.
- Section 4 (`t:main`, `t:main1`, `t:main2`, `t:main3`):
  `isProximinal_cross`, `not_subsingleton_nearestPts_cross_of_inner_ne_zero_of_eq_or_eq_neg`,
  `exists_ne_mem_nearestPts_cross_of_inner_ne_zero_of_eq_or_eq_neg`,
  `cross_projection_trichotomy`.
- Section 4 (Remark on selections, `ℝⁿ` spherical coordinates, `λ = 0`, and tight open-hemisphere
  parametrization):
  `zero_fst_mem_nearestPts_cross_of_eq_or_eq_neg`,
  `zero_snd_mem_nearestPts_cross_of_eq_or_eq_neg`,
  `nearestPts_cross_euclideanSpace_eq_sphericalCoords_union`, `crossCand_zero`, `crossSphereParam`,
  `crossSphereParam_def`, `crossSphereParam_fst`, `crossSphereParam_snd`,
  `injOn_crossSphereParam_posHemisphere`, `zero_fst_notMem_image_crossSphereParam_posHemisphere`,
  `nearestPts_cross_eq_disjoint_posHemisphere`, `cardinal_mk_nearestPts_cross_eq_sphere`.
- Section 4 (`ex:cross`, `fig`): `cross_real_eq`, `cross_real_eq_union`,
  `nearestPts_cross_real_of_abs_lt`, `nearestPts_cross_real_of_abs_gt`,
  `nearestPts_cross_real_of_abs_eq`, `cross_real_trichotomy`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter Function Metric Set
open scoped Cardinal RealInnerProductSpace Topology

namespace Papers.arxiv_2108_04382

section TrivialCase

variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]

/-- When `⟪x₀, y₀⟫ = 0`, the point `(x₀, y₀)` belongs to `cross X`, so its nearest-point set in
`cross X` is the singleton `{(x₀, y₀)}`. -/
theorem nearestPts_cross_of_inner_eq_zero {x₀ y₀ : X} (hxy : ⟪x₀, y₀⟫ = 0) :
    VariationalAnalysis.nearestPts (cross X) (WithLp.toLp 2 (x₀, y₀)) =
      {WithLp.toLp 2 (x₀, y₀)} :=
  VariationalAnalysis.nearestPts_eq_singleton_of_mem (toLp_mem_cross_iff.2 hxy)

/-- When `⟪x₀, y₀⟫ = 0`, the distance from `(x₀, y₀)` to `cross X` is `0`. -/
theorem infDist_cross_of_inner_eq_zero {x₀ y₀ : X} (hxy : ⟪x₀, y₀⟫ = 0) :
    Metric.infDist (WithLp.toLp 2 (x₀, y₀)) (cross X) = 0 :=
  Metric.infDist_zero_of_mem (toLp_mem_cross_iff.2 hxy)

/-- When `⟪x₀, y₀⟫ = 0`, one half of the squared distance from `(x₀, y₀)` to `cross X` is `0`. -/
theorem half_infDist_sq_cross_of_inner_eq_zero {x₀ y₀ : X} (hxy : ⟪x₀, y₀⟫ = 0) :
    (1 / 2 : ℝ) * Metric.infDist (WithLp.toLp 2 (x₀, y₀)) (cross X) ^ 2 = 0 := by
  rw [infDist_cross_of_inner_eq_zero hxy]
  norm_num

end TrivialCase

section SingleCase

variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]

/-- Key reflection lower bound for every closed linear subspace `U` of a real Hilbert space:
`(‖x₀‖ ^ 2 + ‖y₀‖ ^ 2 - ‖x₀ + y₀‖ * ‖x₀ - y₀‖) / 4 ≤ crossObj x₀ y₀ (P_U x₀, P_{Uᗮ} y₀)`. -/
theorem quarter_norm_sq_sub_le_crossObj_starProjection [CompleteSpace X]
    (U : ClosedSubmodule ℝ X) (x₀ y₀ : X) :
    (‖x₀‖ ^ 2 + ‖y₀‖ ^ 2 - ‖x₀ + y₀‖ * ‖x₀ - y₀‖) / 4 ≤
      crossObj x₀ y₀
        (WithLp.toLp 2 (U.toSubmodule.starProjection x₀, U.toSubmoduleᗮ.starProjection y₀)) := by
  let K : Submodule ℝ X := U.toSubmodule
  have hK : K.HasOrthogonalProjection := inferInstanceAs (U.HasOrthogonalProjection)
  let R : X ≃ₗᵢ[ℝ] X := K.reflection
  have hR_split : ∀ v : X, R v = K.starProjection v - Kᗮ.starProjection v := fun v ↦ by
    change K.reflection v = K.starProjection v - Kᗮ.starProjection v
    rw [K.reflection_apply]
    nth_rw 2 [← K.starProjection_add_starProjection_orthogonal v]
    rw [two_smul]
    abel
  have hcs : ⟪x₀ + y₀, R (x₀ - y₀)⟫ ≤ ‖x₀ + y₀‖ * ‖x₀ - y₀‖ := by
    calc
      ⟪x₀ + y₀, R (x₀ - y₀)⟫ ≤ ‖x₀ + y₀‖ * ‖R (x₀ - y₀)‖ := real_inner_le_norm _ _
      _ = ‖x₀ + y₀‖ * ‖x₀ - y₀‖ := by rw [R.norm_map]
  have horth : ∀ a b : X, ⟪K.starProjection a, Kᗮ.starProjection b⟫ = 0 := fun a b ↦
    (K.mem_orthogonal _).1 (Kᗮ.starProjection_apply_mem b) _ (K.starProjection_apply_mem a)
  have horth' : ∀ a b : X, ⟪Kᗮ.starProjection a, K.starProjection b⟫ = 0 := fun a b ↦ by
    rw [real_inner_comm]
    exact horth b a
  have hdecomp_add : x₀ + y₀ =
      (K.starProjection x₀ + K.starProjection y₀) +
        (Kᗮ.starProjection x₀ + Kᗮ.starProjection y₀) := by
    have hx := (K.starProjection_add_starProjection_orthogonal x₀).symm
    have hy := (K.starProjection_add_starProjection_orthogonal y₀).symm
    calc
      x₀ + y₀ = (K.starProjection x₀ + Kᗮ.starProjection x₀) +
          (K.starProjection y₀ + Kᗮ.starProjection y₀) := by rw [← hx, ← hy]
      _ = (K.starProjection x₀ + K.starProjection y₀) +
          (Kᗮ.starProjection x₀ + Kᗮ.starProjection y₀) := by abel
  have hdecomp_R : R (x₀ - y₀) =
      (K.starProjection x₀ - K.starProjection y₀) +
        (Kᗮ.starProjection y₀ - Kᗮ.starProjection x₀) := by
    rw [hR_split, map_sub, map_sub]
    abel
  have hinner_eq : ⟪x₀ + y₀, R (x₀ - y₀)⟫ =
      ‖K.starProjection x₀‖ ^ 2 - ‖K.starProjection y₀‖ ^ 2 +
        ‖Kᗮ.starProjection y₀‖ ^ 2 - ‖Kᗮ.starProjection x₀‖ ^ 2 := by
    rw [hdecomp_add, hdecomp_R, inner_add_left, inner_add_right, inner_add_right]
    have h1 : ⟪K.starProjection x₀ + K.starProjection y₀,
        K.starProjection x₀ - K.starProjection y₀⟫ =
        ‖K.starProjection x₀‖ ^ 2 - ‖K.starProjection y₀‖ ^ 2 := by
      rw [inner_add_left, inner_sub_right, inner_sub_right, real_inner_self_eq_norm_sq,
        real_inner_self_eq_norm_sq, real_inner_comm (K.starProjection y₀)]
      ring
    have h2 : ⟪K.starProjection x₀ + K.starProjection y₀,
        Kᗮ.starProjection y₀ - Kᗮ.starProjection x₀⟫ = 0 := by
      rw [inner_add_left, inner_sub_right, inner_sub_right, horth, horth, horth, horth]
      ring
    have h3 : ⟪Kᗮ.starProjection x₀ + Kᗮ.starProjection y₀,
        K.starProjection x₀ - K.starProjection y₀⟫ = 0 := by
      rw [inner_add_left, inner_sub_right, inner_sub_right, horth', horth', horth', horth']
      ring
    have h4 : ⟪Kᗮ.starProjection x₀ + Kᗮ.starProjection y₀,
        Kᗮ.starProjection y₀ - Kᗮ.starProjection x₀⟫ =
        ‖Kᗮ.starProjection y₀‖ ^ 2 - ‖Kᗮ.starProjection x₀‖ ^ 2 := by
      rw [inner_add_left, inner_sub_right, inner_sub_right, real_inner_self_eq_norm_sq,
        real_inner_self_eq_norm_sq, real_inner_comm (Kᗮ.starProjection y₀)]
      ring
    rw [h1, h2, h3, h4]
    ring
  have hpyth_x : ‖x₀‖ ^ 2 = ‖K.starProjection x₀‖ ^ 2 + ‖Kᗮ.starProjection x₀‖ ^ 2 :=
    K.norm_sq_eq_add_norm_sq_starProjection x₀
  have hpyth_y : ‖y₀‖ ^ 2 = ‖K.starProjection y₀‖ ^ 2 + ‖Kᗮ.starProjection y₀‖ ^ 2 :=
    K.norm_sq_eq_add_norm_sq_starProjection y₀
  have hineq : ‖x₀‖ ^ 2 + ‖y₀‖ ^ 2 - ‖x₀ + y₀‖ * ‖x₀ - y₀‖ ≤
      2 * ‖Kᗮ.starProjection x₀‖ ^ 2 + 2 * ‖K.starProjection y₀‖ ^ 2 := by
    linarith
  have hobj : crossObj x₀ y₀
      (WithLp.toLp 2 (K.starProjection x₀, Kᗮ.starProjection y₀)) =
      (1 / 2 : ℝ) * ‖Kᗮ.starProjection x₀‖ ^ 2 + (1 / 2 : ℝ) * ‖K.starProjection y₀‖ ^ 2 := by
    rw [crossObj_toLp]
    have hx_sub : ‖K.starProjection x₀ - x₀‖ = ‖Kᗮ.starProjection x₀‖ := by
      rw [norm_sub_rev, K.starProjection_orthogonal_val]
    have hy_sub : ‖Kᗮ.starProjection y₀ - y₀‖ = ‖K.starProjection y₀‖ := by
      rw [norm_sub_rev, K.starProjection_orthogonal_val, sub_sub_cancel]
    rw [hx_sub, hy_sub]
  change (‖x₀‖ ^ 2 + ‖y₀‖ ^ 2 - ‖x₀ + y₀‖ * ‖x₀ - y₀‖) / 4 ≤
    crossObj x₀ y₀ (WithLp.toLp 2 (K.starProjection x₀, Kᗮ.starProjection y₀))
  rw [hobj]
  linarith

/-- When `⟪x₀, y₀⟫ ≠ 0` and `x₀ ≠ ±y₀`, the smaller quadratic root `crossLambdaMinus x₀ y₀`
does not lie in `{-1, 1}`. -/
theorem crossLambdaMinus_notMem_pair {x₀ y₀ : X} (hxy : ⟪x₀, y₀⟫ ≠ 0) (hne_pos : x₀ ≠ y₀)
    (hne_neg : x₀ ≠ -y₀) : crossLambdaMinus x₀ y₀ ∉ ({-1, 1} : Set ℝ) := by
  have hprod := crossLambdaPlus_mul_crossLambdaMinus hxy
  have hne := (crossLambdaPlus_ne_crossLambdaMinus_iff hxy).2 ⟨hne_pos, hne_neg⟩
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
  refine ⟨fun hm ↦ hne ?_, fun hp ↦ hne ?_⟩
  · rw [hm, mul_neg_one, neg_eq_iff_eq_neg] at hprod
    exact hprod.trans hm.symm
  · rw [hp, mul_one] at hprod
    exact hprod.trans hp.symm

/-- When `⟪x₀, y₀⟫ ≠ 0` and `x₀ ≠ ±y₀`, the larger quadratic root `crossLambdaPlus x₀ y₀`
does not lie in `{-1, 1}`. -/
theorem crossLambdaPlus_notMem_pair {x₀ y₀ : X} (hxy : ⟪x₀, y₀⟫ ≠ 0) (hne_pos : x₀ ≠ y₀)
    (hne_neg : x₀ ≠ -y₀) : crossLambdaPlus x₀ y₀ ∉ ({-1, 1} : Set ℝ) := by
  have hprod := crossLambdaPlus_mul_crossLambdaMinus hxy
  have hne := (crossLambdaPlus_ne_crossLambdaMinus_iff hxy).2 ⟨hne_pos, hne_neg⟩
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
  refine ⟨fun hm ↦ hne ?_, fun hp ↦ hne ?_⟩
  · rw [hm, neg_one_mul, neg_eq_iff_eq_neg] at hprod
    exact hm.trans hprod.symm
  · rw [hp, one_mul] at hprod
    exact hp.trans hprod.symm

/-- When `⟪x₀, y₀⟫ ≠ 0` and `x₀ ≠ ±y₀`, the candidate `crossCand x₀ y₀ (crossLambdaMinus x₀ y₀)`
belongs to `cross X`. -/
theorem crossCand_crossLambdaMinus_mem_cross {x₀ y₀ : X} (hxy : ⟪x₀, y₀⟫ ≠ 0)
    (hne_pos : x₀ ≠ y₀) (hne_neg : x₀ ≠ -y₀) :
    crossCand x₀ y₀ (crossLambdaMinus x₀ y₀) ∈ cross X := by
  rw [crossCand_mem_cross_iff (crossLambdaMinus_notMem_pair hxy hne_pos hne_neg)]
  have hq := (quad_eq_zero_iff_eq_crossLambda hxy (crossLambdaMinus x₀ y₀)).2 (Or.inr rfl)
  linarith

private theorem crossCand_crossLambdaPlus_mem_cross {x₀ y₀ : X} (hxy : ⟪x₀, y₀⟫ ≠ 0)
    (hne_pos : x₀ ≠ y₀) (hne_neg : x₀ ≠ -y₀) :
    crossCand x₀ y₀ (crossLambdaPlus x₀ y₀) ∈ cross X := by
  rw [crossCand_mem_cross_iff (crossLambdaPlus_notMem_pair hxy hne_pos hne_neg)]
  have hq := (quad_eq_zero_iff_eq_crossLambda hxy (crossLambdaPlus x₀ y₀)).2 (Or.inl rfl)
  linarith

/-- When `⟪x₀, y₀⟫ ≠ 0` and `x₀ ≠ ±y₀`, the nearest-point projection onto `cross X` in a real
Hilbert space is the singleton `{crossCand x₀ y₀ (crossLambdaMinus x₀ y₀)}`. -/
theorem nearestPts_cross_of_inner_ne_zero_of_ne [CompleteSpace X] {x₀ y₀ : X}
    (hxy : ⟪x₀, y₀⟫ ≠ 0) (hne_pos : x₀ ≠ y₀) (hne_neg : x₀ ≠ -y₀) :
    VariationalAnalysis.nearestPts (cross X) (WithLp.toLp 2 (x₀, y₀)) =
      {crossCand x₀ y₀ (crossLambdaMinus x₀ y₀)} := by
  set lamMinus : ℝ := crossLambdaMinus x₀ y₀
  have hlamMinus_not : lamMinus ∉ ({-1, 1} : Set ℝ) :=
    crossLambdaMinus_notMem_pair hxy hne_pos hne_neg
  have hpStar_mem : crossCand x₀ y₀ lamMinus ∈ cross X :=
    crossCand_crossLambdaMinus_mem_cross hxy hne_pos hne_neg
  have hpStar_val : crossObj x₀ y₀ (crossCand x₀ y₀ lamMinus) =
      (‖x₀‖ ^ 2 + ‖y₀‖ ^ 2 - ‖x₀ + y₀‖ * ‖x₀ - y₀‖) / 4 := by
    rw [crossObj_crossCand_of_mem_cross hlamMinus_not hpStar_mem]
    dsimp only [lamMinus]
    rw [crossLambdaMinus_def]
    field_simp
    ring
  have hpStar_near :
      crossCand x₀ y₀ lamMinus ∈
        VariationalAnalysis.nearestPts (cross X) (WithLp.toLp 2 (x₀, y₀)) := by
    rw [mem_nearestPts_cross_iff_isMinOn]
    refine ⟨toLp_mem_cross_iff.1 hpStar_mem, fun q hq ↦ ?_⟩
    change q ∈ cross X at hq
    rw [cross_eq_iUnion_closedSubmodule, Set.mem_iUnion] at hq
    rcases hq with ⟨U, hqU⟩
    have hdist : dist (WithLp.toLp 2 (x₀, y₀))
        (WithLp.toLp 2 (U.toSubmodule.starProjection x₀, U.toSubmoduleᗮ.starProjection y₀)) ≤
        dist (WithLp.toLp 2 (x₀, y₀)) q :=
      dist_starProjection_le_of_mem_orthoSubspaceProd U x₀ y₀ hqU
    have hobj_le :
        crossObj x₀ y₀ (WithLp.toLp 2
            (U.toSubmodule.starProjection x₀, U.toSubmoduleᗮ.starProjection y₀)) ≤
          crossObj x₀ y₀ q := by
      rw [crossObj_eq_half_dist_sq, crossObj_eq_half_dist_sq]
      have hsq : dist (WithLp.toLp 2 (x₀, y₀))
          (WithLp.toLp 2 (U.toSubmodule.starProjection x₀, U.toSubmoduleᗮ.starProjection y₀)) ^ 2 ≤
          dist (WithLp.toLp 2 (x₀, y₀)) q ^ 2 := by gcongr
      linarith
    exact le_trans (hpStar_val ▸ quarter_norm_sq_sub_le_crossObj_starProjection U x₀ y₀) hobj_le
  ext p
  simp only [Set.mem_singleton_iff]
  refine ⟨fun hp ↦ ?_, fun hpeq ↦ hpeq ▸ hpStar_near⟩
  rcases p with ⟨x, y⟩
  obtain ⟨lam, ⟨hlam_not, -, -, hx, hy⟩, -⟩ :=
    existsUnique_multiplier_and_formula_of_mem_nearestPts_cross hxy hne_pos hne_neg hp
  have hcand_eq : WithLp.toLp 2 (x, y) = crossCand x₀ y₀ lam := by
    apply WithLp.ofLp_injective 2
    ext <;> simp [crossCand_def, hx, hy]
  have hcand_mem : crossCand x₀ y₀ lam ∈ cross X := hcand_eq ▸ hp.1
  have hquad : ⟪x₀, y₀⟫ * lam ^ 2 - (‖x₀‖ ^ 2 + ‖y₀‖ ^ 2) * lam + ⟪x₀, y₀⟫ = 0 := by
    have hlin := (crossCand_mem_cross_iff hlam_not).1 hcand_mem
    linarith
  rcases (quad_eq_zero_iff_eq_crossLambda hxy lam).1 hquad with rfl | rfl
  · exfalso
    have hlamPlus_not : crossLambdaPlus x₀ y₀ ∉ ({-1, 1} : Set ℝ) :=
      crossLambdaPlus_notMem_pair hxy hne_pos hne_neg
    have hplus_mem : crossCand x₀ y₀ (crossLambdaPlus x₀ y₀) ∈ cross X :=
      crossCand_crossLambdaPlus_mem_cross hxy hne_pos hne_neg
    have hobj_min : crossObj x₀ y₀ (crossCand x₀ y₀ (crossLambdaPlus x₀ y₀)) ≤
        crossObj x₀ y₀ (crossCand x₀ y₀ lamMinus) := by
      have hpStar_zero :
          crossCand x₀ y₀ lamMinus ∈ {q : WithLp 2 (X × X) | crossConstraint X q = 0} := by
        rw [setOf_crossConstraint_eq_zero]
        exact hpStar_mem
      have h1 := (mem_nearestPts_cross_iff_isMinOn.1 (hcand_eq ▸ hp)).2 hpStar_zero
      exact h1
    rw [crossObj_crossCand_of_mem_cross hlamPlus_not hplus_mem,
      crossObj_crossCand_of_mem_cross hlamMinus_not hpStar_mem] at hobj_min
    have hlt := (crossLambdaMinus_mul_inner_lt_crossLambdaPlus_mul_inner_iff hxy).2
      ⟨hne_pos, hne_neg⟩
    dsimp only [lamMinus] at hobj_min
    linarith
  · exact hcand_eq

/-- When `⟪x₀, y₀⟫ ≠ 0` and `x₀ ≠ ±y₀`, `(1 / 2) * infDist (x₀, y₀) (cross X) ^ 2` equals
`(1 / 2) * crossLambdaMinus x₀ y₀ * ⟪x₀, y₀⟫`. -/
theorem half_infDist_sq_cross_of_inner_ne_zero_of_ne [CompleteSpace X] {x₀ y₀ : X}
    (hxy : ⟪x₀, y₀⟫ ≠ 0) (hne_pos : x₀ ≠ y₀) (hne_neg : x₀ ≠ -y₀) :
    (1 / 2 : ℝ) * Metric.infDist (WithLp.toLp 2 (x₀, y₀)) (cross X) ^ 2 =
      (1 / 2 : ℝ) * crossLambdaMinus x₀ y₀ * ⟪x₀, y₀⟫ := by
  have hp : crossCand x₀ y₀ (crossLambdaMinus x₀ y₀) ∈
      VariationalAnalysis.nearestPts (cross X) (WithLp.toLp 2 (x₀, y₀)) := by
    rw [nearestPts_cross_of_inner_ne_zero_of_ne hxy hne_pos hne_neg]
    exact Set.mem_singleton _
  rw [← crossObj_eq_half_infDist_sq_of_mem_nearestPts hp]
  exact crossObj_crossCand_of_mem_cross (crossLambdaMinus_notMem_pair hxy hne_pos hne_neg)
    (crossCand_crossLambdaMinus_mem_cross hxy hne_pos hne_neg)

/-- When `⟪x₀, y₀⟫ ≠ 0` and `x₀ ≠ ±y₀`, `(1 / 2) * infDist (x₀, y₀) (cross X) ^ 2` equals
`(‖x₀‖ ^ 2 + ‖y₀‖ ^ 2 - ‖x₀ + y₀‖ * ‖x₀ - y₀‖) / 4`. -/
theorem half_infDist_sq_cross_eq_quarter_of_inner_ne_zero_of_ne [CompleteSpace X] {x₀ y₀ : X}
    (hxy : ⟪x₀, y₀⟫ ≠ 0) (hne_pos : x₀ ≠ y₀) (hne_neg : x₀ ≠ -y₀) :
    (1 / 2 : ℝ) * Metric.infDist (WithLp.toLp 2 (x₀, y₀)) (cross X) ^ 2 =
      (‖x₀‖ ^ 2 + ‖y₀‖ ^ 2 - ‖x₀ + y₀‖ * ‖x₀ - y₀‖) / 4 := by
  rw [half_infDist_sq_cross_of_inner_ne_zero_of_ne hxy hne_pos hne_neg, crossLambdaMinus_def]
  field_simp
  ring

end SingleCase

section MultiCase

variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]

/-- When `x₀ = y₀` or `x₀ = -y₀`, the objective value of `(P_U x₀, P_{Uᗮ} y₀)` is independent of
the closed linear subspace `U` and equals `(1 / 4) * (‖x₀‖ ^ 2 + ‖y₀‖ ^ 2)`. -/
theorem crossObj_starProjection_of_eq_or_eq_neg [CompleteSpace X] (U : ClosedSubmodule ℝ X)
    {x₀ y₀ : X} (h : x₀ = y₀ ∨ x₀ = -y₀) :
    crossObj x₀ y₀
        (WithLp.toLp 2 (U.toSubmodule.starProjection x₀, U.toSubmoduleᗮ.starProjection y₀)) =
      (1 / 4 : ℝ) * (‖x₀‖ ^ 2 + ‖y₀‖ ^ 2) := by
  let K : Submodule ℝ X := U.toSubmodule
  have hK : K.HasOrthogonalProjection := inferInstanceAs (U.HasOrthogonalProjection)
  have hx_sub : ‖K.starProjection x₀ - x₀‖ = ‖Kᗮ.starProjection x₀‖ := by
    rw [norm_sub_rev, K.starProjection_orthogonal_val]
  have hy_sub : ‖Kᗮ.starProjection y₀ - y₀‖ = ‖K.starProjection y₀‖ := by
    rw [norm_sub_rev, K.starProjection_orthogonal_val, sub_sub_cancel]
  have hproj_y : ‖K.starProjection y₀‖ = ‖K.starProjection x₀‖ := by
    rcases h with rfl | rfl
    · rfl
    · rw [map_neg, norm_neg]
  have hy_norm : ‖y₀‖ = ‖x₀‖ := by
    rcases h with rfl | rfl
    · rfl
    · rw [norm_neg]
  have hpyth : ‖K.starProjection x₀‖ ^ 2 + ‖Kᗮ.starProjection x₀‖ ^ 2 = ‖x₀‖ ^ 2 :=
    (K.norm_sq_eq_add_norm_sq_starProjection x₀).symm
  change crossObj x₀ y₀ (WithLp.toLp 2 (K.starProjection x₀, Kᗮ.starProjection y₀)) =
    (1 / 4 : ℝ) * (‖x₀‖ ^ 2 + ‖y₀‖ ^ 2)
  rw [crossObj_toLp, hx_sub, hy_sub, hproj_y, hy_norm]
  linarith

/-- When `x₀ = y₀` or `x₀ = -y₀`, the nearest-point set to `(x₀, y₀)` in `cross X` is the union
of `{(P_U x₀, P_{Uᗮ} y₀)}` over all closed linear subspaces `U` of `X`. -/
theorem nearestPts_cross_eq_iUnion_starProjection_of_eq_or_eq_neg [CompleteSpace X] {x₀ y₀ : X}
    (h : x₀ = y₀ ∨ x₀ = -y₀) :
    VariationalAnalysis.nearestPts (cross X) (WithLp.toLp 2 (x₀, y₀)) =
      ⋃ U : ClosedSubmodule ℝ X,
        {WithLp.toLp 2 (U.toSubmodule.starProjection x₀, U.toSubmoduleᗮ.starProjection y₀)} := by
  refine Set.Subset.antisymm ?_ ?_
  · simpa using nearestPts_cross_subset_iUnion_starProjection (WithLp.toLp 2 (x₀, y₀))
  · intro p hp
    rw [Set.mem_iUnion] at hp
    rcases hp with ⟨U, hpU⟩
    rw [Set.mem_singleton_iff] at hpU
    subst hpU
    rw [mem_nearestPts_cross_iff_isMinOn]
    have hp_cross :
        WithLp.toLp 2 (U.toSubmodule.starProjection x₀, U.toSubmoduleᗮ.starProjection y₀) ∈
          cross X := by
      rw [cross_eq_iUnion_closedSubmodule]
      exact Set.mem_iUnion.2 ⟨U, U.toSubmodule.starProjection_apply_mem x₀,
        U.toSubmoduleᗮ.starProjection_apply_mem y₀⟩
    refine ⟨toLp_mem_cross_iff.1 hp_cross, fun q hq ↦ ?_⟩
    change q ∈ cross X at hq
    rw [cross_eq_iUnion_closedSubmodule, Set.mem_iUnion] at hq
    rcases hq with ⟨V, hqV⟩
    have hdist := dist_starProjection_le_of_mem_orthoSubspaceProd V x₀ y₀ hqV
    have hobj_le :
        crossObj x₀ y₀ (WithLp.toLp 2
            (V.toSubmodule.starProjection x₀, V.toSubmoduleᗮ.starProjection y₀)) ≤
          crossObj x₀ y₀ q := by
      rw [crossObj_eq_half_dist_sq, crossObj_eq_half_dist_sq]
      have hsq : dist (WithLp.toLp 2 (x₀, y₀))
          (WithLp.toLp 2 (V.toSubmodule.starProjection x₀, V.toSubmoduleᗮ.starProjection y₀)) ^ 2 ≤
          dist (WithLp.toLp 2 (x₀, y₀)) q ^ 2 := by gcongr
      linarith
    rw [crossObj_starProjection_of_eq_or_eq_neg U h,
      ← crossObj_starProjection_of_eq_or_eq_neg V h]
    exact hobj_le

/-- When `x₀ = y₀` or `x₀ = -y₀`, the nearest-point set to `(x₀, y₀)` in `cross X` equals
`{(0, y₀)} ∪ {(0, y₀) + (⟪u, x₀⟫ • u, -⟪u, y₀⟫ • u) | u ∈ sphere 0 1}`. -/
theorem nearestPts_cross_eq_sphere_union_of_eq_or_eq_neg [CompleteSpace X] {x₀ y₀ : X}
    (h : x₀ = y₀ ∨ x₀ = -y₀) :
    VariationalAnalysis.nearestPts (cross X) (WithLp.toLp 2 (x₀, y₀)) =
      {WithLp.toLp 2 (0, y₀)} ∪
        {p | ∃ u ∈ Metric.sphere (0 : X) 1,
          p = WithLp.toLp 2 (0, y₀) + WithLp.toLp 2 (⟪u, x₀⟫ • u, -⟪u, y₀⟫ • u)} := by
  ext p
  rw [Set.mem_union, Set.mem_singleton_iff, Set.mem_ofPred_eq]
  constructor
  · intro hp
    rcases p with ⟨x, y⟩
    have hxy : ⟪x, y⟫ = 0 := toLp_mem_cross_iff.1 hp.1
    let U₀ : Submodule ℝ X := ℝ ∙ x
    have hU₀_fin : FiniteDimensional ℝ U₀ :=
      FiniteDimensional.span_of_finite ℝ (Set.finite_singleton x)
    let U : ClosedSubmodule ℝ X := ⟨U₀, Submodule.isClosed_of_finiteDimensional U₀⟩
    have hmemU : WithLp.toLp 2 (x, y) ∈ orthoSubspaceProd U.toSubmodule := by
      refine ⟨Submodule.subset_span (Set.mem_singleton x), ?_⟩
      rw [Submodule.mem_orthogonal]
      intro v hv
      rw [Submodule.mem_span_singleton] at hv
      rcases hv with ⟨c, rfl⟩
      rw [inner_smul_left, hxy, mul_zero]
    have hsub : orthoSubspaceProd U.toSubmodule ⊆ cross X := by
      rw [cross_eq_iUnion_closedSubmodule]
      exact Set.subset_iUnion (fun V : ClosedSubmodule ℝ X ↦ orthoSubspaceProd V.toSubmodule) U
    have hp_U : WithLp.toLp 2 (x, y) ∈
        VariationalAnalysis.nearestPts (orthoSubspaceProd U.toSubmodule)
          (WithLp.toLp 2 (x₀, y₀)) :=
      ⟨hmemU, fun q hq ↦ hp.2 q (hsub hq)⟩
    rw [nearestPts_orthoSubspaceProd, Set.mem_singleton_iff] at hp_U
    by_cases hx0 : x = 0
    · left
      have hPx0 : U.toSubmodule.starProjection x₀ = 0 :=
        Submodule.eq_starProjection_of_mem_of_inner_eq_zero U.toSubmodule.zero_mem fun w hw ↦ by
          simp only [U, U₀, hx0, Submodule.span_zero_singleton, Submodule.mem_bot] at hw
          simp [hw]
      have hPy0 : U.toSubmodule.starProjection y₀ = 0 :=
        Submodule.eq_starProjection_of_mem_of_inner_eq_zero U.toSubmodule.zero_mem fun w hw ↦ by
          simp only [U, U₀, hx0, Submodule.span_zero_singleton, Submodule.mem_bot] at hw
          simp [hw]
      have hPy : U.toSubmoduleᗮ.starProjection y₀ = y₀ := by
        rw [U.toSubmodule.starProjection_orthogonal_val, hPy0, sub_zero]
      rw [hp_U, hPx0, hPy]
    · right
      obtain ⟨u, hu_norm, hu_eq⟩ : ∃ u : X, ‖u‖ = 1 ∧ u = (‖x‖⁻¹) • x :=
        ⟨(‖x‖⁻¹) • x, by
          rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.2 (norm_nonneg x)),
            inv_mul_cancel₀ (norm_ne_zero_iff.2 hx0)], rfl⟩
      have hu_sphere : u ∈ Metric.sphere (0 : X) 1 := by
        simpa [Metric.mem_sphere, dist_zero_right] using hu_norm
      have hU_span : U.toSubmodule = ℝ ∙ u := by
        dsimp only [U, U₀]
        rw [hu_eq]
        exact (Submodule.span_singleton_smul_eq
          (IsUnit.mk0 _ (inv_ne_zero (norm_ne_zero_iff.2 hx0))) x).symm
      have hproj_span : ∀ v : X, U.toSubmodule.starProjection v = ⟪u, v⟫ • u := fun v ↦ by
        refine Submodule.eq_starProjection_of_mem_of_inner_eq_zero ?_ fun w hw ↦ ?_
        · rw [hU_span]
          exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton u))
        · rw [hU_span, Submodule.mem_span_singleton] at hw
          rcases hw with ⟨c, rfl⟩
          rw [inner_sub_left, real_inner_smul_right, real_inner_smul_right,
            real_inner_smul_left, real_inner_self_eq_norm_sq, hu_norm, one_pow, mul_one,
            real_inner_comm u v]
          ring
      have hPx : U.toSubmodule.starProjection x₀ = ⟪u, x₀⟫ • u := hproj_span x₀
      have hPy : U.toSubmoduleᗮ.starProjection y₀ = y₀ - ⟪u, y₀⟫ • u := by
        rw [U.toSubmodule.starProjection_orthogonal_val, hproj_span y₀]
      refine ⟨u, hu_sphere, ?_⟩
      rw [hp_U, hPx, hPy]
      apply WithLp.ofLp_injective 2
      ext
      · simp
      · simp [sub_eq_add_neg]
  · rintro (rfl | ⟨u, hu_sphere, rfl⟩)
    · rw [nearestPts_cross_eq_iUnion_starProjection_of_eq_or_eq_neg h]
      change _ ∈ ⋃ U : ClosedSubmodule ℝ X, _
      rw [Set.mem_iUnion]
      refine ⟨⊥, ?_⟩
      simp only [ClosedSubmodule.toSubmodule_bot, Submodule.starProjection_bot,
        zero_apply, Submodule.bot_orthogonal_eq_top,
        Submodule.starProjection_top, ContinuousLinearMap.id_apply, Set.mem_singleton_iff]
    · rw [nearestPts_cross_eq_iUnion_starProjection_of_eq_or_eq_neg h]
      change _ ∈ ⋃ U : ClosedSubmodule ℝ X, _
      rw [Set.mem_iUnion]
      have hu_norm : ‖u‖ = 1 := by
        simpa [Metric.mem_sphere, dist_zero_right] using hu_sphere
      let U₀ : Submodule ℝ X := ℝ ∙ u
      have hU₀_fin : FiniteDimensional ℝ U₀ :=
        FiniteDimensional.span_of_finite ℝ (Set.finite_singleton u)
      let U : ClosedSubmodule ℝ X := ⟨U₀, Submodule.isClosed_of_finiteDimensional U₀⟩
      refine ⟨U, ?_⟩
      have hPx : U.toSubmodule.starProjection x₀ = ⟪u, x₀⟫ • u :=
        Submodule.starProjection_unit_singleton ℝ hu_norm x₀
      have hPy : U.toSubmoduleᗮ.starProjection y₀ = y₀ - ⟪u, y₀⟫ • u := by
        rw [U.toSubmodule.starProjection_orthogonal_val]
        congr 1
        exact Submodule.starProjection_unit_singleton ℝ hu_norm y₀
      rw [Set.mem_singleton_iff, hPx, hPy]
      apply WithLp.ofLp_injective 2
      ext
      · simp
      · simp [sub_eq_add_neg]

/-- When `x₀ = y₀` or `x₀ = -y₀`, `(1 / 2) * infDist (x₀, y₀) (cross X) ^ 2` equals
`(1 / 4) * (‖x₀‖ ^ 2 + ‖y₀‖ ^ 2)`. -/
theorem half_infDist_sq_cross_of_eq_or_eq_neg [CompleteSpace X] {x₀ y₀ : X}
    (h : x₀ = y₀ ∨ x₀ = -y₀) :
    (1 / 2 : ℝ) * Metric.infDist (WithLp.toLp 2 (x₀, y₀)) (cross X) ^ 2 =
      (1 / 4 : ℝ) * (‖x₀‖ ^ 2 + ‖y₀‖ ^ 2) := by
  have hp : WithLp.toLp 2 ((0 : X), y₀) ∈
      VariationalAnalysis.nearestPts (cross X) (WithLp.toLp 2 (x₀, y₀)) := by
    rw [nearestPts_cross_eq_sphere_union_of_eq_or_eq_neg h]
    exact Or.inl rfl
  rw [← crossObj_eq_half_infDist_sq_of_mem_nearestPts hp, crossObj_toLp]
  have hy_norm : ‖y₀‖ = ‖x₀‖ := by
    rcases h with rfl | rfl
    · rfl
    · rw [norm_neg]
  simp only [zero_sub, norm_neg, sub_self, norm_zero, ne_eq, OfNat.ofNat_ne_zero,
    not_false_eq_true, zero_pow, mul_zero, add_zero, hy_norm]
  ring

end MultiCase

section MainTheoremAndRemarks

section

variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]

/-- When `x₀ = y₀` or `x₀ = -y₀`, `(0, y₀)` is a nearest point to `(x₀, y₀)` in `cross X`. -/
theorem zero_fst_mem_nearestPts_cross_of_eq_or_eq_neg [CompleteSpace X] {x₀ y₀ : X}
    (h : x₀ = y₀ ∨ x₀ = -y₀) :
    WithLp.toLp 2 ((0 : X), y₀) ∈
      VariationalAnalysis.nearestPts (cross X) (WithLp.toLp 2 (x₀, y₀)) := by
  rw [nearestPts_cross_eq_sphere_union_of_eq_or_eq_neg h]
  exact Or.inl rfl

/-- When `x₀ = y₀` or `x₀ = -y₀`, `(x₀, 0)` is a nearest point to `(x₀, y₀)` in `cross X`. -/
theorem zero_snd_mem_nearestPts_cross_of_eq_or_eq_neg [CompleteSpace X] {x₀ y₀ : X}
    (h : x₀ = y₀ ∨ x₀ = -y₀) :
    WithLp.toLp 2 (x₀, (0 : X)) ∈
      VariationalAnalysis.nearestPts (cross X) (WithLp.toLp 2 (x₀, y₀)) := by
  rw [nearestPts_cross_eq_iUnion_starProjection_of_eq_or_eq_neg h, Set.mem_iUnion]
  refine ⟨⊤, ?_⟩
  simp only [ClosedSubmodule.toSubmodule_top, Submodule.starProjection_top,
    ContinuousLinearMap.id_apply, Submodule.top_orthogonal_eq_bot, Submodule.starProjection_bot,
    zero_apply, Set.mem_singleton_iff]

/-- When `⟪x₀, y₀⟫ ≠ 0` and `x₀ = ±y₀`, the nearest-point set to `(x₀, y₀)` in `cross X` is not
a subsingleton (contains at least two distinct points). -/
theorem not_subsingleton_nearestPts_cross_of_inner_ne_zero_of_eq_or_eq_neg [CompleteSpace X]
    {x₀ y₀ : X} (hxy : ⟪x₀, y₀⟫ ≠ 0) (hpm : x₀ = y₀ ∨ x₀ = -y₀) :
    ¬ (VariationalAnalysis.nearestPts (cross X) (WithLp.toLp 2 (x₀, y₀))).Subsingleton := by
  intro hsub
  have h1 := zero_fst_mem_nearestPts_cross_of_eq_or_eq_neg hpm
  have h2 := zero_snd_mem_nearestPts_cross_of_eq_or_eq_neg hpm
  have heq := congrArg (fun q : WithLp 2 (X × X) ↦ q.fst) (hsub h1 h2)
  simp only [WithLp.toLp_fst] at heq
  exact (ne_zero_and_ne_zero_of_inner_ne_zero hxy).1 heq.symm

/-- When `⟪x₀, y₀⟫ ≠ 0` and `x₀ = ±y₀`, there exist two distinct nearest points to `(x₀, y₀)` in
`cross X`. -/
theorem exists_ne_mem_nearestPts_cross_of_inner_ne_zero_of_eq_or_eq_neg [CompleteSpace X]
    {x₀ y₀ : X} (hxy : ⟪x₀, y₀⟫ ≠ 0) (hpm : x₀ = y₀ ∨ x₀ = -y₀) :
    ∃ p q, p ∈ VariationalAnalysis.nearestPts (cross X) (WithLp.toLp 2 (x₀, y₀)) ∧
      q ∈ VariationalAnalysis.nearestPts (cross X) (WithLp.toLp 2 (x₀, y₀)) ∧ p ≠ q := by
  refine ⟨WithLp.toLp 2 ((0 : X), y₀), WithLp.toLp 2 (x₀, (0 : X)),
    zero_fst_mem_nearestPts_cross_of_eq_or_eq_neg hpm,
    zero_snd_mem_nearestPts_cross_of_eq_or_eq_neg hpm, fun heq ↦ ?_⟩
  have hfst := congrArg (fun p : WithLp 2 (X × X) ↦ p.fst) heq
  simp only [WithLp.toLp_fst] at hfst
  exact (ne_zero_and_ne_zero_of_inner_ne_zero hxy).1 hfst.symm

/-- On every real Hilbert space `X` (including infinite-dimensional spaces), the cross `cross X` is
proximinal. -/
theorem isProximinal_cross [CompleteSpace X] : IsProximinal (cross X) := by
  intro p₀
  rcases p₀ with ⟨x₀, y₀⟩
  by_cases hxy : ⟪x₀, y₀⟫ = 0
  · exact ⟨WithLp.toLp 2 (x₀, y₀), by rw [nearestPts_cross_of_inner_eq_zero hxy]; exact rfl⟩
  · by_cases hpm : x₀ = y₀ ∨ x₀ = -y₀
    · exact ⟨WithLp.toLp 2 (0, y₀), zero_fst_mem_nearestPts_cross_of_eq_or_eq_neg hpm⟩
    · push Not at hpm
      exact ⟨crossCand x₀ y₀ (crossLambdaMinus x₀ y₀), by
        rw [nearestPts_cross_of_inner_ne_zero_of_ne hxy hpm.1 hpm.2]; exact rfl⟩

/-- Complete three-branch trichotomy for the metric projection onto `cross X` in any real Hilbert
space `X`: for every `(x₀, y₀) ∈ X × X`, exactly one of the orthogonal case (`⟪x₀, y₀⟫ = 0`), the
non-diagonal non-orthogonal singleton case (`⟪x₀, y₀⟫ ≠ 0 ∧ x₀ ≠ ±y₀`), or the diagonal
non-orthogonal multi-valued case (`⟪x₀, y₀⟫ ≠ 0 ∧ x₀ = ±y₀`) holds. -/
theorem cross_projection_trichotomy [CompleteSpace X] (x₀ y₀ : X) :
    let c₁ : Prop :=
      ⟪x₀, y₀⟫ = 0 ∧
        (1 / 2 : ℝ) * Metric.infDist (WithLp.toLp 2 (x₀, y₀)) (cross X) ^ 2 = 0 ∧
        VariationalAnalysis.nearestPts (cross X) (WithLp.toLp 2 (x₀, y₀)) =
          {WithLp.toLp 2 (x₀, y₀)}
    let c₂ : Prop :=
      ⟪x₀, y₀⟫ ≠ 0 ∧ x₀ ≠ y₀ ∧ x₀ ≠ -y₀ ∧
        crossLambdaMinus x₀ y₀ ∉ ({-1, 1} : Set ℝ) ∧
        VariationalAnalysis.nearestPts (cross X) (WithLp.toLp 2 (x₀, y₀)) =
          {crossCand x₀ y₀ (crossLambdaMinus x₀ y₀)} ∧
        (1 / 2 : ℝ) * Metric.infDist (WithLp.toLp 2 (x₀, y₀)) (cross X) ^ 2 =
          (1 / 2 : ℝ) * crossLambdaMinus x₀ y₀ * ⟪x₀, y₀⟫ ∧
        (1 / 2 : ℝ) * Metric.infDist (WithLp.toLp 2 (x₀, y₀)) (cross X) ^ 2 =
          (‖x₀‖ ^ 2 + ‖y₀‖ ^ 2 - ‖x₀ + y₀‖ * ‖x₀ - y₀‖) / 4
    let c₃ : Prop :=
      ⟪x₀, y₀⟫ ≠ 0 ∧ (x₀ = y₀ ∨ x₀ = -y₀) ∧
        (1 / 2 : ℝ) * Metric.infDist (WithLp.toLp 2 (x₀, y₀)) (cross X) ^ 2 =
          (1 / 4 : ℝ) * (‖x₀‖ ^ 2 + ‖y₀‖ ^ 2) ∧
        VariationalAnalysis.nearestPts (cross X) (WithLp.toLp 2 (x₀, y₀)) =
          {WithLp.toLp 2 (0, y₀)} ∪
            {p | ∃ u ∈ Metric.sphere (0 : X) 1,
              p = WithLp.toLp 2 (0, y₀) + WithLp.toLp 2 (⟪u, x₀⟫ • u, -⟪u, y₀⟫ • u)} ∧
        ¬ (VariationalAnalysis.nearestPts (cross X) (WithLp.toLp 2 (x₀, y₀))).Subsingleton
    (c₁ ∧ ¬ c₂ ∧ ¬ c₃) ∨ (¬ c₁ ∧ c₂ ∧ ¬ c₃) ∨ (¬ c₁ ∧ ¬ c₂ ∧ c₃) := by
  dsimp only
  by_cases hxy : ⟪x₀, y₀⟫ = 0
  · refine Or.inl ⟨⟨hxy, half_infDist_sq_cross_of_inner_eq_zero hxy,
      nearestPts_cross_of_inner_eq_zero hxy⟩, ?_, ?_⟩
    · intro h2
      exact h2.1 hxy
    · intro h3
      exact h3.1 hxy
  · by_cases hpm : x₀ = y₀ ∨ x₀ = -y₀
    · refine Or.inr (Or.inr ⟨?_, ?_, hxy, hpm, half_infDist_sq_cross_of_eq_or_eq_neg hpm,
        nearestPts_cross_eq_sphere_union_of_eq_or_eq_neg hpm,
        not_subsingleton_nearestPts_cross_of_inner_ne_zero_of_eq_or_eq_neg hxy hpm⟩)
      · intro h1
        exact hxy h1.1
      · intro h2
        rcases hpm with rfl | rfl
        · exact h2.2.1 rfl
        · exact h2.2.2.1 rfl
    · push Not at hpm
      refine Or.inr (Or.inl ⟨?_, ⟨hxy, hpm.1, hpm.2,
        crossLambdaMinus_notMem_pair hxy hpm.1 hpm.2,
        nearestPts_cross_of_inner_ne_zero_of_ne hxy hpm.1 hpm.2,
        half_infDist_sq_cross_of_inner_ne_zero_of_ne hxy hpm.1 hpm.2,
        half_infDist_sq_cross_eq_quarter_of_inner_ne_zero_of_ne hxy hpm.1 hpm.2⟩, ?_⟩)
      · intro h1
        exact hxy h1.1
      · intro h3
        rcases h3.2.1 with h | h
        · exact hpm.1 h
        · exact hpm.2 h

end

/-- Evaluating the candidate formula `crossCand x₀ y₀ lam` at `lam = 0` recovers `(x₀, y₀)`. -/
theorem crossCand_zero {X : Type*} [AddCommGroup X] [Module ℝ X] (x₀ y₀ : X) :
    crossCand x₀ y₀ 0 = WithLp.toLp 2 (x₀, y₀) := by
  apply WithLp.ofLp_injective 2
  ext <;> simp [crossCand_def]

section SphereParametrization

variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]

/-- Tight open-hemisphere parametrization map
`u ↦ (0, y₀) + (⟪u, x₀⟫ • u, -⟪u, y₀⟫ • u)` for the projection onto `cross X` in the diagonal
multi-valued case. -/
def crossSphereParam (x₀ y₀ u : X) : WithLp 2 (X × X) :=
  WithLp.toLp 2 (0, y₀) + WithLp.toLp 2 (⟪u, x₀⟫ • u, -⟪u, y₀⟫ • u)

/-- Definitional unfolding of `crossSphereParam`. -/
theorem crossSphereParam_def (x₀ y₀ u : X) :
    crossSphereParam x₀ y₀ u =
      WithLp.toLp 2 (0, y₀) + WithLp.toLp 2 (⟪u, x₀⟫ • u, -⟪u, y₀⟫ • u) := rfl

/-- First coordinate of `crossSphereParam`. -/
@[simp, grind =]
theorem crossSphereParam_fst (x₀ y₀ u : X) :
    (crossSphereParam x₀ y₀ u).fst = ⟪u, x₀⟫ • u := by
  simp [crossSphereParam]

/-- Second coordinate of `crossSphereParam`. -/
@[simp, grind =]
theorem crossSphereParam_snd (x₀ y₀ u : X) :
    (crossSphereParam x₀ y₀ u).snd = y₀ - ⟪u, y₀⟫ • u := by
  simp [crossSphereParam, sub_eq_add_neg]

/-- `crossSphereParam x₀ y₀` is injective on the open unit hemisphere
`{u ∈ sphere (0 : X) 1 | 0 < ⟪u, x₀⟫}`. -/
theorem injOn_crossSphereParam_posHemisphere (x₀ y₀ : X) :
    Set.InjOn (crossSphereParam x₀ y₀) {u ∈ Metric.sphere (0 : X) 1 | 0 < ⟪u, x₀⟫} := by
  rintro u ⟨hu_s, hu_pos⟩ v ⟨hv_s, hv_pos⟩ huv
  have hfst := congrArg (fun p : WithLp 2 (X × X) ↦ p.fst) huv
  simp only [crossSphereParam_fst] at hfst
  have hu_norm : ‖u‖ = 1 := by simpa [Metric.mem_sphere, dist_zero_right] using hu_s
  have hv_norm : ‖v‖ = 1 := by simpa [Metric.mem_sphere, dist_zero_right] using hv_s
  have hnorm := congrArg norm hfst
  rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, hu_norm, hv_norm, mul_one, mul_one,
    abs_of_pos hu_pos, abs_of_pos hv_pos] at hnorm
  rw [hnorm] at hfst
  exact smul_right_injective X hv_pos.ne' hfst

/-- The point `(0, y₀)` is disjoint from the image of the open hemisphere
`{u ∈ sphere (0 : X) 1 | 0 < ⟪u, x₀⟫}` under `crossSphereParam x₀ y₀`. -/
theorem zero_fst_notMem_image_crossSphereParam_posHemisphere (x₀ y₀ : X) :
    WithLp.toLp 2 ((0 : X), y₀) ∉
      crossSphereParam x₀ y₀ '' {u ∈ Metric.sphere (0 : X) 1 | 0 < ⟪u, x₀⟫} := by
  rintro ⟨u, ⟨hu_s, hu_pos⟩, huv⟩
  have hfst := congrArg (fun p : WithLp 2 (X × X) ↦ p.fst) huv
  simp only [crossSphereParam_fst, WithLp.toLp_fst] at hfst
  have hu0 : u = 0 := (smul_eq_zero.1 hfst).resolve_left hu_pos.ne'
  have hu_norm : ‖u‖ = 1 := by simpa [Metric.mem_sphere, dist_zero_right] using hu_s
  rw [hu0, norm_zero] at hu_norm
  norm_num at hu_norm

/-- Disjointness of `{(0, y₀)}` and the open-hemisphere image under `crossSphereParam x₀ y₀`. -/
theorem disjoint_zero_fst_image_crossSphereParam_posHemisphere (x₀ y₀ : X) :
    Disjoint {WithLp.toLp 2 ((0 : X), y₀)}
      (crossSphereParam x₀ y₀ '' {u ∈ Metric.sphere (0 : X) 1 | 0 < ⟪u, x₀⟫}) :=
  Set.disjoint_singleton_left.2 (zero_fst_notMem_image_crossSphereParam_posHemisphere x₀ y₀)

/-- Tight union decomposition of `nearestPts (cross X) (x₀, y₀)` when `x₀ = ±y₀` into
`{(0, y₀)}` and the injective image of the open hemisphere `{u ∈ sphere 0 1 | 0 < ⟪u, x₀⟫}`. -/
theorem nearestPts_cross_eq_disjoint_posHemisphere [CompleteSpace X] {x₀ y₀ : X}
    (hpm : x₀ = y₀ ∨ x₀ = -y₀) :
    VariationalAnalysis.nearestPts (cross X) (WithLp.toLp 2 (x₀, y₀)) =
      {WithLp.toLp 2 ((0 : X), y₀)} ∪
        crossSphereParam x₀ y₀ '' {u ∈ Metric.sphere (0 : X) 1 | 0 < ⟪u, x₀⟫} := by
  rw [nearestPts_cross_eq_sphere_union_of_eq_or_eq_neg hpm]
  ext p
  simp only [Set.mem_union, Set.mem_singleton_iff, Set.mem_ofPred_eq, Set.mem_image,
    crossSphereParam_def]
  constructor
  · rintro (rfl | ⟨u, hu_s, rfl⟩)
    · exact Or.inl rfl
    · rcases lt_trichotomy ⟪u, x₀⟫ 0 with hlt | heq | hgt
      · right
        refine ⟨-u, ⟨by simpa [Metric.mem_sphere, dist_zero_right] using hu_s, ?_⟩, ?_⟩
        · rw [inner_neg_left]
          linarith
        · apply WithLp.ofLp_injective 2
          ext <;> simp [inner_neg_left]
      · left
        have hy_zero : ⟪u, y₀⟫ = 0 := by
          rcases hpm with rfl | rfl
          · exact heq
          · rw [inner_neg_right, neg_eq_zero] at heq
            exact heq
        apply WithLp.ofLp_injective 2
        ext <;> simp [heq, hy_zero]
      · right
        exact ⟨u, ⟨hu_s, hgt⟩, rfl⟩
  · rintro (rfl | ⟨u, ⟨hu_s, _⟩, rfl⟩)
    · exact Or.inl rfl
    · exact Or.inr ⟨u, hu_s, rfl⟩

private theorem infinite_posHemisphere_of_ortho {x₀ u₀ v₀ : X} (hx₀ : 0 < ‖x₀‖)
    (hu₀ : ‖u₀‖ = 1) (hv₀ : ‖v₀‖ = 1) (hu₀_inner : ⟪u₀, x₀⟫ = ‖x₀‖) (hv₀_x₀ : ⟪v₀, x₀⟫ = 0)
    (hu₀_v₀ : ⟪u₀, v₀⟫ = 0) :
    Infinite {u ∈ Metric.sphere (0 : X) 1 | 0 < ⟪u, x₀⟫} := by
  have hu₀_self : ⟪u₀, u₀⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hu₀, one_pow]
  have hv₀_self : ⟪v₀, v₀⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hv₀, one_pow]
  let H : Set X := {u ∈ Metric.sphere (0 : X) 1 | 0 < ⟪u, x₀⟫}
  let emb : Set.Ioo (0 : ℝ) 1 → H := fun t ↦
    ⟨(1 / Real.sqrt (1 + (t : ℝ) ^ 2)) • (u₀ + (t : ℝ) • v₀), by
      have hden_pos : 0 < 1 + (t : ℝ) ^ 2 := by positivity
      have hsqrt_pos : 0 < Real.sqrt (1 + (t : ℝ) ^ 2) := Real.sqrt_pos.2 hden_pos
      have hsum_sq : ‖u₀ + (t : ℝ) • v₀‖ ^ 2 = 1 + (t : ℝ) ^ 2 := by
        rw [norm_add_sq_real, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, hu₀, hv₀,
          real_inner_smul_right, hu₀_v₀]
        ring
      have hsum_norm : ‖u₀ + (t : ℝ) • v₀‖ = Real.sqrt (1 + (t : ℝ) ^ 2) := by
        rw [← hsum_sq, Real.sqrt_sq (norm_nonneg _)]
      refine ⟨?_, ?_⟩
      · rw [Metric.mem_sphere, dist_zero_right, norm_smul, Real.norm_eq_abs,
          abs_of_pos (one_div_pos.2 hsqrt_pos), hsum_norm, one_div_mul_cancel hsqrt_pos.ne']
      · rw [real_inner_smul_left, inner_add_left, real_inner_smul_left, hu₀_inner, hv₀_x₀,
          mul_zero, add_zero]
        exact mul_pos (one_div_pos.2 hsqrt_pos) hx₀⟩
  have hemb_inj : Function.Injective emb := by
    intro t₁ t₂ heq
    have hvec : (emb t₁ : X) = (emb t₂ : X) := congrArg Subtype.val heq
    have heval : ∀ t : Set.Ioo (0 : ℝ) 1,
        ⟪(emb t : X), v₀⟫ / ⟪(emb t : X), u₀⟫ = (t : ℝ) := fun t ↦ by
      have hden_pos : 0 < 1 + (t : ℝ) ^ 2 := by positivity
      have hsqrt_ne : Real.sqrt (1 + (t : ℝ) ^ 2) ≠ 0 := (Real.sqrt_pos.2 hden_pos).ne'
      have hi_u : ⟪(emb t : X), u₀⟫ = 1 / Real.sqrt (1 + (t : ℝ) ^ 2) := by
        change ⟪(1 / Real.sqrt (1 + (t : ℝ) ^ 2)) • (u₀ + (t : ℝ) • v₀), u₀⟫ = _
        rw [real_inner_smul_left, inner_add_left, real_inner_smul_left, hu₀_self,
          real_inner_comm u₀ v₀, hu₀_v₀, mul_zero, add_zero, mul_one]
      have hi_v : ⟪(emb t : X), v₀⟫ = (t : ℝ) / Real.sqrt (1 + (t : ℝ) ^ 2) := by
        change ⟪(1 / Real.sqrt (1 + (t : ℝ) ^ 2)) • (u₀ + (t : ℝ) • v₀), v₀⟫ = _
        rw [real_inner_smul_left, inner_add_left, real_inner_smul_left, hu₀_v₀, hv₀_self,
          zero_add, mul_one, one_div_mul_eq_div]
      rw [hi_v, hi_u]
      field_simp
    apply Subtype.ext
    rw [← heval t₁, ← heval t₂, hvec]
  have hIoo_inf : Infinite (Set.Ioo (0 : ℝ) 1) := by
    refine Infinite.of_injective (fun n : ℕ ↦
      ⟨1 / ((n : ℝ) + 2), by positivity, by
        rw [div_lt_one (by positivity : (0 : ℝ) < (n : ℝ) + 2)]
        linarith⟩) fun m n hmn ↦ ?_
    have hval := congrArg Subtype.val hmn
    have hadd : (m : ℝ) + 2 = (n : ℝ) + 2 := by
      simpa [one_div, inv_inj] using hval
    exact Nat.cast_injective (by linarith : (m : ℝ) = n)
  exact Infinite.of_injective emb hemb_inj

private theorem cardinal_mk_sphere_le_posHemisphere_of_infinite {x₀ u₀ : X} (hx₀ : 0 < ‖x₀‖)
    (hu₀ : ‖u₀‖ = 1) (hu₀_inner : ⟪u₀, x₀⟫ = ‖x₀‖)
    (hu₀_ortho : ∀ w : X, ⟪w, x₀⟫ = 0 → ⟪u₀, w⟫ = 0)
    (hinf : Infinite {u ∈ Metric.sphere (0 : X) 1 | 0 < ⟪u, x₀⟫}) :
    #(Metric.sphere (0 : X) 1) ≤ #{u ∈ Metric.sphere (0 : X) 1 | 0 < ⟪u, x₀⟫} := by
  let H : Set X := {u ∈ Metric.sphere (0 : X) 1 | 0 < ⟪u, x₀⟫}
  let Hneg : Set X := {u ∈ Metric.sphere (0 : X) 1 | ⟪u, x₀⟫ < 0}
  let Hzero : Set X := {u ∈ Metric.sphere (0 : X) 1 | ⟪u, x₀⟫ = 0}
  have haleph : ℵ₀ ≤ #H := Cardinal.aleph0_le_mk H
  have hS_sub : Metric.sphere (0 : X) 1 ⊆ H ∪ (Hneg ∪ Hzero) := fun u hu ↦ by
    rcases lt_trichotomy ⟪u, x₀⟫ 0 with hlt | heq | hgt
    · exact Or.inr (Or.inl ⟨hu, hlt⟩)
    · exact Or.inr (Or.inr ⟨hu, heq⟩)
    · exact Or.inl ⟨hu, hgt⟩
  have hneg_le : #Hneg ≤ #H := by
    refine Cardinal.mk_le_of_injective (f := fun u : Hneg ↦
      (⟨-u.1, by simpa [Metric.mem_sphere, dist_zero_right] using u.2.1,
        by rw [inner_neg_left]; linarith [u.2.2]⟩ : H)) fun u v huv ↦ ?_
    exact Subtype.ext (neg_injective (congrArg Subtype.val huv))
  have hzero_le : #Hzero ≤ #H := by
    obtain ⟨s, hs_pos, hs_sq⟩ : ∃ s : ℝ, 0 < s ∧ s ^ 2 = 1 / 2 :=
      ⟨Real.sqrt (1 / 2), Real.sqrt_pos.2 (by norm_num), Real.sq_sqrt (by norm_num)⟩
    refine Cardinal.mk_le_of_injective (f := fun w : Hzero ↦
      (⟨s • u₀ + s • w.1, by
        have hw_norm : ‖w.1‖ = 1 := by simpa [Metric.mem_sphere, dist_zero_right] using w.2.1
        have hw_u₀ : ⟪u₀, w.1⟫ = 0 := hu₀_ortho w.1 w.2.2
        have hsq : ‖s • u₀ + s • w.1‖ ^ 2 = 1 := by
          rw [norm_add_sq_real, norm_smul, norm_smul, Real.norm_eq_abs, abs_of_pos hs_pos,
            hu₀, hw_norm, mul_one, real_inner_smul_left, real_inner_smul_right,
            hw_u₀, mul_zero, mul_zero, mul_zero, add_zero, hs_sq]
          norm_num
        have hnorm : ‖s • u₀ + s • w.1‖ = 1 := by
          rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, hsq, one_pow]
        simpa [Metric.mem_sphere, dist_zero_right] using hnorm, by
        rw [inner_add_left, real_inner_smul_left, real_inner_smul_left, hu₀_inner, w.2.2,
          mul_zero, add_zero]
        exact mul_pos hs_pos hx₀⟩ : H)) fun w₁ w₂ hw ↦ ?_
    have hvec : s • u₀ + s • w₁.1 = s • u₀ + s • w₂.1 := congrArg Subtype.val hw
    have hsmul : s • w₁.1 = s • w₂.1 := add_left_cancel hvec
    exact Subtype.ext (smul_right_injective X hs_pos.ne' hsmul)
  calc
    #(Metric.sphere (0 : X) 1) ≤ #(H ∪ (Hneg ∪ Hzero) : Set X) :=
      Cardinal.mk_le_mk_of_subset hS_sub
    _ ≤ #H + #(Hneg ∪ Hzero : Set X) := Cardinal.mk_union_le _ _
    _ ≤ #H + (#Hneg + #Hzero) := by gcongr; exact Cardinal.mk_union_le _ _
    _ ≤ #H + (#H + #H) := by gcongr
    _ = #H := by rw [Cardinal.add_eq_self haleph, Cardinal.add_eq_self haleph]

/-- When `⟪x₀, y₀⟫ ≠ 0` and `x₀ = ±y₀`, the nearest-point set `nearestPts (cross X) (x₀, y₀)` has
the exact same cardinality as the unit sphere `Metric.sphere (0 : X) 1`. -/
theorem cardinal_mk_nearestPts_cross_eq_sphere [CompleteSpace X] {x₀ y₀ : X}
    (hxy : ⟪x₀, y₀⟫ ≠ 0) (hpm : x₀ = y₀ ∨ x₀ = -y₀) :
    Cardinal.mk (VariationalAnalysis.nearestPts (cross X) (WithLp.toLp 2 (x₀, y₀))) =
      Cardinal.mk (Metric.sphere (0 : X) 1) := by
  classical
  let H : Set X := {u ∈ Metric.sphere (0 : X) 1 | 0 < ⟪u, x₀⟫}
  have hdecomp := nearestPts_cross_eq_disjoint_posHemisphere hpm
  have hdisj := disjoint_zero_fst_image_crossSphereParam_posHemisphere x₀ y₀
  have hinj := injOn_crossSphereParam_posHemisphere x₀ y₀
  have hcard_near :
      #(VariationalAnalysis.nearestPts (cross X) (WithLp.toLp 2 (x₀, y₀))) = 1 + #H := by
    rw [hdecomp, Cardinal.mk_union_of_disjoint hdisj, Cardinal.mk_singleton,
      Cardinal.mk_image_eq_of_injOn _ H hinj]
  rw [hcard_near]
  have hx₀ : x₀ ≠ 0 := (ne_zero_and_ne_zero_of_inner_ne_zero hxy).1
  have hx₀_norm_pos : 0 < ‖x₀‖ := norm_pos_iff.2 hx₀
  let u₀ : X := (‖x₀‖⁻¹) • x₀
  have hu₀_norm : ‖u₀‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.2 hx₀_norm_pos.le),
      inv_mul_cancel₀ hx₀_norm_pos.ne']
  have hu₀_sphere : u₀ ∈ Metric.sphere (0 : X) 1 := by
    simpa [Metric.mem_sphere, dist_zero_right] using hu₀_norm
  have hu₀_inner : ⟪u₀, x₀⟫ = ‖x₀‖ := by
    rw [real_inner_smul_left, real_inner_self_eq_norm_sq, sq, ← mul_assoc,
      inv_mul_cancel₀ hx₀_norm_pos.ne', one_mul]
  have hu₀_mem_H : u₀ ∈ H := ⟨hu₀_sphere, hu₀_inner ▸ hx₀_norm_pos⟩
  by_cases h1d : ∀ z : X, ⟪z, x₀⟫ = 0 → z = 0
  · have hH_eq : H = {u₀} := by
      ext u
      simp only [H, Set.mem_sep_iff, Set.mem_singleton_iff]
      refine ⟨fun ⟨hu_s, hu_pos⟩ ↦ ?_, ?_⟩
      · let z : X := u - ⟪u, u₀⟫ • u₀
        have hz_orth : ⟪z, u₀⟫ = 0 := by
          have hu₀_self : ⟪u₀, u₀⟫ = 1 := by
            rw [real_inner_self_eq_norm_sq, hu₀_norm, one_pow]
          dsimp only [z]
          rw [inner_sub_left, real_inner_smul_left, hu₀_self, mul_one, sub_self]
        have hz_x₀ : ⟪z, x₀⟫ = 0 := by
          have hx₀_eq : x₀ = ‖x₀‖ • u₀ := by
            dsimp only [u₀]
            rw [smul_smul, mul_inv_cancel₀ hx₀_norm_pos.ne', one_smul]
          rw [hx₀_eq, real_inner_smul_right, hz_orth, mul_zero]
        have hz0 : z = 0 := h1d z hz_x₀
        have hu_eq : u = ⟪u, u₀⟫ • u₀ := sub_eq_zero.1 hz0
        have hu_norm : ‖u‖ = 1 := by simpa [Metric.mem_sphere, dist_zero_right] using hu_s
        have habs : |⟪u, u₀⟫| = 1 := by
          have hn := congrArg norm hu_eq
          rwa [norm_smul, Real.norm_eq_abs, hu₀_norm, mul_one, hu_norm, eq_comm] at hn
        rcases abs_eq zero_le_one |>.1 habs with hc | hc
        · rw [hu_eq, hc, one_smul]
        · exfalso
          rw [hu_eq, hc, neg_one_smul, inner_neg_left, hu₀_inner] at hu_pos
          linarith
      · rintro rfl
        exact hu₀_mem_H
    have hS_eq : Metric.sphere (0 : X) 1 = {u₀, -u₀} := by
      ext u
      simp only [Metric.mem_sphere, dist_zero_right, Set.mem_insert_iff, Set.mem_singleton_iff]
      refine ⟨fun hu_norm ↦ ?_, ?_⟩
      · let z : X := u - ⟪u, u₀⟫ • u₀
        have hz_orth : ⟪z, u₀⟫ = 0 := by
          have hu₀_self : ⟪u₀, u₀⟫ = 1 := by
            rw [real_inner_self_eq_norm_sq, hu₀_norm, one_pow]
          dsimp only [z]
          rw [inner_sub_left, real_inner_smul_left, hu₀_self, mul_one, sub_self]
        have hz_x₀ : ⟪z, x₀⟫ = 0 := by
          have hx₀_eq : x₀ = ‖x₀‖ • u₀ := by
            dsimp only [u₀]
            rw [smul_smul, mul_inv_cancel₀ hx₀_norm_pos.ne', one_smul]
          rw [hx₀_eq, real_inner_smul_right, hz_orth, mul_zero]
        have hu_eq : u = ⟪u, u₀⟫ • u₀ := sub_eq_zero.1 (h1d z hz_x₀)
        have habs : |⟪u, u₀⟫| = 1 := by
          have hn := congrArg norm hu_eq
          rwa [norm_smul, Real.norm_eq_abs, hu₀_norm, mul_one, hu_norm, eq_comm] at hn
        rcases abs_eq zero_le_one |>.1 habs with hc | hc
        · exact Or.inl (hu_eq.trans (by rw [hc, one_smul]))
        · exact Or.inr (hu_eq.trans (by rw [hc, neg_one_smul]))
      · rintro (rfl | rfl)
        · exact hu₀_norm
        · simpa [norm_neg] using hu₀_norm
    have hu₀_ne_neg : u₀ ≠ -u₀ := by
      intro hneg
      have h2 : (2 : ℝ) • u₀ = 0 := by
        rw [two_smul]
        nth_rw 2 [hneg]
        exact add_neg_cancel u₀
      have hn := congrArg norm h2
      rw [norm_smul, Real.norm_eq_abs, hu₀_norm, norm_zero] at hn
      norm_num at hn
    rw [hH_eq, hS_eq, Cardinal.mk_singleton, Cardinal.mk_insert (by simp [hu₀_ne_neg]),
      Cardinal.mk_singleton]
  · push Not at h1d
    rcases h1d with ⟨z, hz_orth, hz_ne⟩
    have hz_norm_pos : 0 < ‖z‖ := norm_pos_iff.2 hz_ne
    let v₀ : X := (‖z‖⁻¹) • z
    have hv₀_norm : ‖v₀‖ = 1 := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.2 hz_norm_pos.le),
        inv_mul_cancel₀ hz_norm_pos.ne']
    have hv₀_x₀ : ⟪v₀, x₀⟫ = 0 := by
      dsimp only [v₀]
      rw [real_inner_smul_left, hz_orth, mul_zero]
    have hv₀_u₀ : ⟪u₀, v₀⟫ = 0 := by
      dsimp only [u₀, v₀]
      rw [real_inner_smul_left, real_inner_smul_right, real_inner_comm z x₀, hz_orth, mul_zero,
        mul_zero]
    have hH_inf : Infinite H :=
      infinite_posHemisphere_of_ortho hx₀_norm_pos hu₀_norm hv₀_norm hu₀_inner hv₀_x₀ hv₀_u₀
    have haleph : ℵ₀ ≤ #H := Cardinal.aleph0_le_mk H
    have hadd_one : 1 + #H = #H := by
      rw [add_comm]
      exact Cardinal.add_one_eq haleph
    rw [hadd_one]
    refine le_antisymm (Cardinal.mk_le_mk_of_subset fun u hu ↦ hu.1) ?_
    have hu₀_ortho : ∀ w : X, ⟪w, x₀⟫ = 0 → ⟪u₀, w⟫ = 0 := fun w hw ↦ by
      dsimp only [u₀]
      rw [real_inner_smul_left, real_inner_comm w x₀, hw, mul_zero]
    exact cardinal_mk_sphere_le_posHemisphere_of_infinite hx₀_norm_pos hu₀_norm hu₀_inner
      hu₀_ortho hH_inf

end SphereParametrization

/-- In `EuclideanSpace ℝ (Fin n)` with `2 ≤ n`, when `x₀ = y₀ ∨ x₀ = -y₀`, the complete
nearest-point projection `nearestPts (cross (EuclideanSpace ℝ (Fin n))) (x₀, y₀)` is parametrized
over `IsValidSphericalAngles n θ` via `sphericalCoords n 1 θ`. -/
theorem nearestPts_cross_euclideanSpace_eq_sphericalCoords_union {n : ℕ} (hn : 2 ≤ n)
    {x₀ y₀ : EuclideanSpace ℝ (Fin n)} (hpm : x₀ = y₀ ∨ x₀ = -y₀) :
    VariationalAnalysis.nearestPts (cross (EuclideanSpace ℝ (Fin n))) (WithLp.toLp 2 (x₀, y₀)) =
      {WithLp.toLp 2 (0, y₀)} ∪
        {p | ∃ θ : Fin (n - 1) → ℝ, IsValidSphericalAngles n θ ∧
          p = crossSphereParam x₀ y₀ (sphericalCoords n 1 θ)} := by
  rw [nearestPts_cross_eq_sphere_union_of_eq_or_eq_neg hpm]
  congr 1
  ext p
  simp only [Set.mem_ofPred_eq, crossSphereParam_def]
  constructor
  · rintro ⟨u, hu, rfl⟩
    obtain ⟨θ, hθ, rfl⟩ := surjective_sphericalCoords_sphere hn zero_lt_one hu
    exact ⟨θ, hθ, rfl⟩
  · rintro ⟨θ, _, rfl⟩
    exact ⟨sphericalCoords n 1 θ, sphericalCoords_mem_sphere hn zero_le_one θ, rfl⟩

end MainTheoremAndRemarks

section RealExample

/-- On `X = ℝ`, `cross ℝ` equals `{p : WithLp 2 (ℝ × ℝ) | p.fst * p.snd = 0}`. -/
theorem cross_real_eq :
    cross ℝ = {p : WithLp 2 (ℝ × ℝ) | p.fst * p.snd = 0} := by
  ext p
  simp [mem_cross_iff, mul_comm]

/-- On `X = ℝ`, `cross ℝ` equals the union of coordinate axes
`{p : WithLp 2 (ℝ × ℝ) | p.fst = 0 ∨ p.snd = 0}`. -/
theorem cross_real_eq_union :
    cross ℝ = {p : WithLp 2 (ℝ × ℝ) | p.fst = 0 ∨ p.snd = 0} := by
  rw [cross_real_eq]
  ext p
  simp [mul_eq_zero]

/-- In `ℝ`, if `|x₀| < |y₀|`, then the nearest-point projection of `(x₀, y₀)` onto `cross ℝ` is
`{(0, y₀)}`. -/
theorem nearestPts_cross_real_of_abs_lt {x₀ y₀ : ℝ} (h : |x₀| < |y₀|) :
    VariationalAnalysis.nearestPts (cross ℝ) (WithLp.toLp 2 (x₀, y₀)) =
      {WithLp.toLp 2 (0, y₀)} := by
  by_cases hx0 : x₀ = 0
  · subst hx0
    exact nearestPts_cross_of_inner_eq_zero (by simp)
  · have hy0 : y₀ ≠ 0 := by
      intro hy
      rw [hy, abs_zero] at h
      exact (abs_nonneg x₀).not_gt h
    have hxy : ⟪x₀, y₀⟫ ≠ 0 := by
      rw [RCLike.inner_apply, conj_trivial]
      exact mul_ne_zero hy0 hx0
    have hne_pos : x₀ ≠ y₀ := fun heq ↦ by rw [heq] at h; exact lt_irrefl _ h
    have hne_neg : x₀ ≠ -y₀ := fun heq ↦ by rw [heq, abs_neg] at h; exact lt_irrefl _ h
    rw [nearestPts_cross_of_inner_ne_zero_of_ne hxy hne_pos hne_neg]
    have hsq_lt : x₀ ^ 2 < y₀ ^ 2 := by
      simpa [sq_abs] using sq_lt_sq' (by linarith [abs_nonneg x₀]) h
    have hprod_eq : ‖x₀ + y₀‖ * ‖x₀ - y₀‖ = y₀ ^ 2 - x₀ ^ 2 := by
      rw [Real.norm_eq_abs, Real.norm_eq_abs, ← abs_mul,
        show (x₀ + y₀) * (x₀ - y₀) = -(y₀ ^ 2 - x₀ ^ 2) by ring, abs_neg,
        abs_of_pos (sub_pos.2 hsq_lt)]
    have hlam : crossLambdaMinus x₀ y₀ = x₀ / y₀ := by
      rw [crossLambdaMinus_def, hprod_eq, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs,
        RCLike.inner_apply, conj_trivial]
      field_simp
      ring
    have hcand : crossCand x₀ y₀ (crossLambdaMinus x₀ y₀) = WithLp.toLp 2 (0, y₀) := by
      rw [hlam, crossCand_def]
      apply WithLp.ofLp_injective 2
      have hden : 1 - (x₀ / y₀) ^ 2 ≠ 0 := by
        have : (x₀ / y₀) ^ 2 < 1 := by
          rw [div_pow, div_lt_one (sq_pos_of_ne_zero hy0)]
          exact hsq_lt
        linarith
      ext
      · simp only [smul_eq_mul]
        have hzx : x₀ - x₀ / y₀ * y₀ = 0 := by
          rw [div_mul_cancel₀ _ hy0, sub_self]
        rw [hzx, mul_zero]
      · simp only [smul_eq_mul]
        field_simp
    rw [hcand]

/-- In `ℝ`, if `|y₀| < |x₀|`, then the nearest-point projection of `(x₀, y₀)` onto `cross ℝ` is
`{(x₀, 0)}`. -/
theorem nearestPts_cross_real_of_abs_gt {x₀ y₀ : ℝ} (h : |y₀| < |x₀|) :
    VariationalAnalysis.nearestPts (cross ℝ) (WithLp.toLp 2 (x₀, y₀)) =
      {WithLp.toLp 2 (x₀, 0)} := by
  by_cases hy0 : y₀ = 0
  · subst hy0
    exact nearestPts_cross_of_inner_eq_zero (by simp)
  · have hx0 : x₀ ≠ 0 := by
      intro hx
      rw [hx, abs_zero] at h
      exact (abs_nonneg y₀).not_gt h
    have hxy : ⟪x₀, y₀⟫ ≠ 0 := by
      rw [RCLike.inner_apply, conj_trivial]
      exact mul_ne_zero hy0 hx0
    have hne_pos : x₀ ≠ y₀ := fun heq ↦ by rw [heq] at h; exact lt_irrefl _ h
    have hne_neg : x₀ ≠ -y₀ := fun heq ↦ by rw [heq, abs_neg] at h; exact lt_irrefl _ h
    rw [nearestPts_cross_of_inner_ne_zero_of_ne hxy hne_pos hne_neg]
    have hsq_lt : y₀ ^ 2 < x₀ ^ 2 := by
      simpa [sq_abs] using sq_lt_sq' (by linarith [abs_nonneg y₀]) h
    have hprod_eq : ‖x₀ + y₀‖ * ‖x₀ - y₀‖ = x₀ ^ 2 - y₀ ^ 2 := by
      rw [Real.norm_eq_abs, Real.norm_eq_abs, ← abs_mul,
        show (x₀ + y₀) * (x₀ - y₀) = x₀ ^ 2 - y₀ ^ 2 by ring,
        abs_of_pos (sub_pos.2 hsq_lt)]
    have hlam : crossLambdaMinus x₀ y₀ = y₀ / x₀ := by
      rw [crossLambdaMinus_def, hprod_eq, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs,
        RCLike.inner_apply, conj_trivial]
      field_simp
      ring
    have hcand : crossCand x₀ y₀ (crossLambdaMinus x₀ y₀) = WithLp.toLp 2 (x₀, 0) := by
      rw [hlam, crossCand_def]
      apply WithLp.ofLp_injective 2
      have hden : 1 - (y₀ / x₀) ^ 2 ≠ 0 := by
        have : (y₀ / x₀) ^ 2 < 1 := by
          rw [div_pow, div_lt_one (sq_pos_of_ne_zero hx0)]
          exact hsq_lt
        linarith
      ext
      · simp only [smul_eq_mul]
        field_simp
      · simp only [smul_eq_mul]
        have hzy : y₀ - y₀ / x₀ * x₀ = 0 := by
          rw [div_mul_cancel₀ _ hx0, sub_self]
        rw [hzy, mul_zero]
    rw [hcand]

/-- In `ℝ`, if `|x₀| = |y₀|`, then the nearest-point projection of `(x₀, y₀)` onto `cross ℝ` is
`{(x₀, 0), (0, y₀)}`. -/
theorem nearestPts_cross_real_of_abs_eq {x₀ y₀ : ℝ} (h : |x₀| = |y₀|) :
    VariationalAnalysis.nearestPts (cross ℝ) (WithLp.toLp 2 (x₀, y₀)) =
      {WithLp.toLp 2 (x₀, 0), WithLp.toLp 2 (0, y₀)} := by
  have hpm : x₀ = y₀ ∨ x₀ = -y₀ := abs_eq_abs.1 h
  rw [nearestPts_cross_eq_sphere_union_of_eq_or_eq_neg hpm]
  ext p
  simp only [Set.mem_union, Set.mem_singleton_iff, Set.mem_ofPred_eq, Set.mem_insert_iff]
  constructor
  · rintro (rfl | ⟨u, hu_s, rfl⟩)
    · exact Or.inr rfl
    · left
      have hu_sq : u * u = 1 := by
        have hu_abs : |u| = 1 := by simpa [Metric.mem_sphere, dist_zero_right, Real.norm_eq_abs]
          using hu_s
        nlinarith [sq_abs u, hu_abs]
      apply WithLp.ofLp_injective 2
      ext <;> simp [smul_eq_mul, RCLike.inner_apply, mul_comm u, mul_assoc, hu_sq]
  · rintro (rfl | rfl)
    · right
      refine ⟨1, by simp, ?_⟩
      apply WithLp.ofLp_injective 2
      ext <;> simp
    · exact Or.inl rfl

/-- Complete region trichotomy for the metric projection onto `cross ℝ`: for every `(x₀, y₀) ∈ ℝ²`,
exactly one of `|x₀| < |y₀|`, `|y₀| < |x₀|`, or `|x₀| = |y₀|` holds, with the corresponding
nearest-point sets `{(0, y₀)}`, `{(x₀, 0)}`, and `{(x₀, 0), (0, y₀)}`. -/
theorem cross_real_trichotomy (x₀ y₀ : ℝ) :
    let r₁ : Prop :=
      |x₀| < |y₀| ∧
        VariationalAnalysis.nearestPts (cross ℝ) (WithLp.toLp 2 (x₀, y₀)) =
          {WithLp.toLp 2 (0, y₀)}
    let r₂ : Prop :=
      |y₀| < |x₀| ∧
        VariationalAnalysis.nearestPts (cross ℝ) (WithLp.toLp 2 (x₀, y₀)) =
          {WithLp.toLp 2 (x₀, 0)}
    let r₃ : Prop :=
      |x₀| = |y₀| ∧ (x₀ = y₀ ∨ x₀ = -y₀) ∧
        VariationalAnalysis.nearestPts (cross ℝ) (WithLp.toLp 2 (x₀, y₀)) =
          {WithLp.toLp 2 (x₀, 0), WithLp.toLp 2 (0, y₀)}
    (r₁ ∧ ¬ r₂ ∧ ¬ r₃) ∨ (¬ r₁ ∧ r₂ ∧ ¬ r₃) ∨ (¬ r₁ ∧ ¬ r₂ ∧ r₃) := by
  dsimp only
  rcases lt_trichotomy |x₀| |y₀| with hlt | heq | hgt
  · refine Or.inl ⟨⟨hlt, nearestPts_cross_real_of_abs_lt hlt⟩, ?_, ?_⟩
    · intro h2
      exact lt_asymm hlt h2.1
    · intro h3
      exact hlt.ne h3.1
  · refine Or.inr (Or.inr ⟨?_, ?_, heq, abs_eq_abs.1 heq, nearestPts_cross_real_of_abs_eq heq⟩)
    · intro h1
      exact h1.1.ne heq
    · intro h2
      exact h2.1.ne heq.symm
  · refine Or.inr (Or.inl ⟨?_, ⟨hgt, nearestPts_cross_real_of_abs_gt hgt⟩, ?_⟩)
    · intro h1
      exact lt_asymm hgt h1.1
    · intro h3
      exact hgt.ne' h3.1

end RealExample

section InfiniteDimensionalBenchmark

/-- The Hilbert sequence space `ℓ²(ℕ, ℝ) = lp (fun _ : ℕ ↦ ℝ) 2` is not finite-dimensional. -/
theorem not_finiteDimensional_l2_nat : ¬ FiniteDimensional ℝ (lp (fun _ : ℕ ↦ ℝ) 2) := by
  intro hfin
  let d : ℕ := Module.finrank ℝ (lp (fun _ : ℕ ↦ ℝ) 2)
  let e : Fin (d + 1) → lp (fun _ : ℕ ↦ ℝ) 2 := fun k ↦ lp.single 2 k.1 (1 : ℝ)
  have he : Orthonormal ℝ e := by
    rw [orthonormal_iff_ite]
    intro i j
    rw [lp.inner_single_left, lp.coeFn_single]
    split_ifs with hij
    · subst hij
      rw [Pi.single_eq_same]
      simp
    · rw [Pi.single_eq_of_ne (Fin.val_ne_of_ne hij), inner_zero_right]
  have hcard : Fintype.card (Fin (d + 1)) ≤ Module.finrank ℝ (lp (fun _ : ℕ ↦ ℝ) 2) :=
    he.linearIndependent.fintype_card_le_finrank
  rw [Fintype.card_fin] at hcard
  omega

/-- The cross in the infinite-dimensional real Hilbert space `ℓ²(ℕ, ℝ)` is proximinal. -/
theorem isProximinal_cross_l2_nat : IsProximinal (cross (lp (fun _ : ℕ ↦ ℝ) 2)) :=
  isProximinal_cross

/-- Benchmark in `ℓ²(ℕ, ℝ)` for the orthogonal branch: standard basis vectors `(e₀, e₁)` satisfy
`⟪e₀, e₁⟫ = 0` and `nearestPts (cross ℓ²) (e₀, e₁) = {(e₀, e₁)}`. -/
theorem l2_nat_cross_branch_one :
    let e₀ : lp (fun _ : ℕ ↦ ℝ) 2 := lp.single 2 0 (1 : ℝ)
    let e₁ : lp (fun _ : ℕ ↦ ℝ) 2 := lp.single 2 1 (1 : ℝ)
    ⟪e₀, e₁⟫ = 0 ∧
      VariationalAnalysis.nearestPts (cross (lp (fun _ : ℕ ↦ ℝ) 2)) (WithLp.toLp 2 (e₀, e₁)) =
        {WithLp.toLp 2 (e₀, e₁)} := by
  dsimp only
  set e₀ : lp (fun _ : ℕ ↦ ℝ) 2 := lp.single 2 0 (1 : ℝ)
  set e₁ : lp (fun _ : ℕ ↦ ℝ) 2 := lp.single 2 1 (1 : ℝ)
  have hinner : ⟪e₀, e₁⟫ = 0 := by
    dsimp only [e₀, e₁]
    rw [lp.inner_single_left, lp.coeFn_single, Pi.single_eq_of_ne (by decide : (0 : ℕ) ≠ 1),
      inner_zero_right]
  exact ⟨hinner, nearestPts_cross_of_inner_eq_zero hinner⟩

/-- Benchmark in `ℓ²(ℕ, ℝ)` for the non-diagonal singleton branch: `(2 • e₀ + e₁, e₀ + 3 • e₁)`
satisfies `⟪x₀, y₀⟫ = 5 ≠ 0`, `x₀ ≠ y₀`, `x₀ ≠ -y₀`, and
`nearestPts (cross ℓ²) (x₀, y₀) = {crossCand x₀ y₀ (crossLambdaMinus x₀ y₀)}`. -/
theorem l2_nat_cross_branch_two :
    let e₀ : lp (fun _ : ℕ ↦ ℝ) 2 := lp.single 2 0 (1 : ℝ)
    let e₁ : lp (fun _ : ℕ ↦ ℝ) 2 := lp.single 2 1 (1 : ℝ)
    let x₀ : lp (fun _ : ℕ ↦ ℝ) 2 := (2 : ℝ) • e₀ + e₁
    let y₀ : lp (fun _ : ℕ ↦ ℝ) 2 := e₀ + (3 : ℝ) • e₁
    ⟪x₀, y₀⟫ = 5 ∧ x₀ ≠ y₀ ∧ x₀ ≠ -y₀ ∧
      VariationalAnalysis.nearestPts (cross (lp (fun _ : ℕ ↦ ℝ) 2)) (WithLp.toLp 2 (x₀, y₀)) =
        {crossCand x₀ y₀ (crossLambdaMinus x₀ y₀)} := by
  dsimp only
  set e₀ : lp (fun _ : ℕ ↦ ℝ) 2 := lp.single 2 0 (1 : ℝ)
  set e₁ : lp (fun _ : ℕ ↦ ℝ) 2 := lp.single 2 1 (1 : ℝ)
  set x₀ : lp (fun _ : ℕ ↦ ℝ) 2 := (2 : ℝ) • e₀ + e₁
  set y₀ : lp (fun _ : ℕ ↦ ℝ) 2 := e₀ + (3 : ℝ) • e₁
  have h00 : ⟪e₀, e₀⟫ = 1 := by
    dsimp only [e₀]
    rw [lp.inner_single_left, lp.coeFn_single, Pi.single_eq_same]
    simp
  have h11 : ⟪e₁, e₁⟫ = 1 := by
    dsimp only [e₁]
    rw [lp.inner_single_left, lp.coeFn_single, Pi.single_eq_same]
    simp
  have h01 : ⟪e₀, e₁⟫ = 0 := by
    dsimp only [e₀, e₁]
    rw [lp.inner_single_left, lp.coeFn_single, Pi.single_eq_of_ne (by decide : (0 : ℕ) ≠ 1),
      inner_zero_right]
  have h10 : ⟪e₁, e₀⟫ = 0 := by
    rw [real_inner_comm]
    exact h01
  have hinner : ⟪x₀, y₀⟫ = 5 := by
    dsimp only [x₀, y₀]
    rw [inner_add_left, inner_add_right, inner_add_right, real_inner_smul_left,
      real_inner_smul_left, real_inner_smul_right, real_inner_smul_right, h00, h01, h10, h11]
    norm_num
  have hxy : ⟪x₀, y₀⟫ ≠ 0 := by
    rw [hinner]
    norm_num
  have hx0_eval : x₀ 0 = 2 := by
    rw [show x₀ 0 = (2 : ℝ) * e₀ 0 + e₁ 0 from rfl]
    simp [e₀, e₁]
  have hy0_eval : y₀ 0 = 1 := by
    rw [show y₀ 0 = e₀ 0 + (3 : ℝ) * e₁ 0 from rfl]
    simp [e₀, e₁]
  have hne_pos : x₀ ≠ y₀ := by
    intro h
    have h0 := congrArg (fun f : lp (fun _ : ℕ ↦ ℝ) 2 ↦ f 0) h
    linarith [hx0_eval, hy0_eval]
  have hne_neg : x₀ ≠ -y₀ := by
    intro h
    have h0 := congrArg (fun f : lp (fun _ : ℕ ↦ ℝ) 2 ↦ f 0) h
    have hneg_eval : (-y₀) 0 = -1 := by
      simp [hy0_eval]
    linarith [hx0_eval, hneg_eval]
  exact ⟨hinner, hne_pos, hne_neg,
    nearestPts_cross_of_inner_ne_zero_of_ne hxy hne_pos hne_neg⟩

/-- Benchmark in `ℓ²(ℕ, ℝ)` for the diagonal multi-valued branch: `(e₀, e₀)` satisfies
`⟪e₀, e₀⟫ = 1`, `nearestPts (cross ℓ²) (e₀, e₀)` is not a subsingleton, and its cardinality
equals the cardinality of the unit sphere in `ℓ²(ℕ, ℝ)`. -/
theorem l2_nat_cross_branch_three :
    let e₀ : lp (fun _ : ℕ ↦ ℝ) 2 := lp.single 2 0 (1 : ℝ)
    ⟪e₀, e₀⟫ = 1 ∧
      ¬ (VariationalAnalysis.nearestPts (cross (lp (fun _ : ℕ ↦ ℝ) 2))
          (WithLp.toLp 2 (e₀, e₀))).Subsingleton ∧
      Cardinal.mk (VariationalAnalysis.nearestPts (cross (lp (fun _ : ℕ ↦ ℝ) 2))
          (WithLp.toLp 2 (e₀, e₀))) =
        Cardinal.mk (Metric.sphere (0 : lp (fun _ : ℕ ↦ ℝ) 2) 1) := by
  dsimp only
  set e₀ : lp (fun _ : ℕ ↦ ℝ) 2 := lp.single 2 0 (1 : ℝ)
  have h00 : ⟪e₀, e₀⟫ = 1 := by
    dsimp only [e₀]
    rw [lp.inner_single_left, lp.coeFn_single, Pi.single_eq_same]
    simp
  have hxy : ⟪e₀, e₀⟫ ≠ 0 := by
    rw [h00]
    norm_num
  exact ⟨h00,
    not_subsingleton_nearestPts_cross_of_inner_ne_zero_of_eq_or_eq_neg hxy (Or.inl rfl),
    cardinal_mk_nearestPts_cross_eq_sphere hxy (Or.inl rfl)⟩

end InfiniteDimensionalBenchmark

end Papers.arxiv_2108_04382

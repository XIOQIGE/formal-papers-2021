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

public import Papers.arxiv_2108_04382.Introduction
public import Mathlib.LinearAlgebra.Dimension.Basic
public import Mathlib.Topology.Algebra.Module.ClosedSubmodule

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.LinearAlgebra.Dimension.Constructions

/-!
# The Projection onto the Cross: Auxiliary Results

This module formalizes Section 3 of Bauschke, Lal, and Wang, *The projection onto the cross*
(`arXiv:2108.04382v2`), under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2108_04382.orthoSubspaceProd`,
  `Papers.arxiv_2108_04382.cross_eq_iUnion_closedSubmodule`,
  `Papers.arxiv_2108_04382.cross_eq_biUnion_isClosed`,
  `Papers.arxiv_2108_04382.cross_eq_biUnion_rank_le_one`,
  `Papers.arxiv_2108_04382.nearestPts_orthoSubspaceProd`,
  `Papers.arxiv_2108_04382.nearestPts_cross_subset_iUnion_starProjection`,
  `Papers.arxiv_2108_04382.nearestPts_cross_real_one_zero_strict_ssubset`.
- `Papers.arxiv_2108_04382.crossObj`, `Papers.arxiv_2108_04382.crossConstraint`,
  `Papers.arxiv_2108_04382.contDiff_crossObj`,
  `Papers.arxiv_2108_04382.contDiff_crossConstraint`,
  `Papers.arxiv_2108_04382.gradient_crossObj`,
  `Papers.arxiv_2108_04382.gradient_crossConstraint`,
  `Papers.arxiv_2108_04382.mem_nearestPts_cross_iff_isMinOn`.
- `Papers.arxiv_2108_04382.zero_notMem_nearestPts_cross_of_inner_ne_zero`,
  `Papers.arxiv_2108_04382.zero_mem_nearestPts_cross_iff`,
  `Papers.arxiv_2108_04382.preimage_zero_nearestPts_cross`,
  `Papers.arxiv_2108_04382.gradient_crossConstraint_ne_zero_of_mem_nearestPts`,
  `Papers.arxiv_2108_04382.existsUnique_multiplier_of_mem_nearestPts_cross`.
- `Papers.arxiv_2108_04382.multiplier_ne_one_of_ne`,
  `Papers.arxiv_2108_04382.multiplier_ne_neg_one_of_ne_neg`,
  `Papers.arxiv_2108_04382.crossCand`,
  `Papers.arxiv_2108_04382.eq_of_linear_system_of_notMem`,
  `Papers.arxiv_2108_04382.existsUnique_multiplier_and_formula_of_mem_nearestPts_cross`,
  `Papers.arxiv_2108_04382.crossCand_linear_system`,
  `Papers.arxiv_2108_04382.crossObj_crossCand`,
  `Papers.arxiv_2108_04382.crossCand_mem_cross_iff`,
  `Papers.arxiv_2108_04382.crossObj_crossCand_of_mem_cross`.
- `Papers.arxiv_2108_04382.crossLambdaPlus`, `Papers.arxiv_2108_04382.crossLambdaMinus`,
  `Papers.arxiv_2108_04382.sqrt_discriminant_eq_norm_add_mul_norm_sub`,
  `Papers.arxiv_2108_04382.quad_eq_zero_iff_eq_crossLambda`,
  `Papers.arxiv_2108_04382.crossLambdaPlus_mul_crossLambdaMinus`,
  `Papers.arxiv_2108_04382.crossLambdaPlus_ne_crossLambdaMinus_iff`,
  `Papers.arxiv_2108_04382.crossLambdaMinus_mul_inner_pos`,
  `Papers.arxiv_2108_04382.crossLambdaMinus_mul_inner_le_crossLambdaPlus_mul_inner`,
  `Papers.arxiv_2108_04382.crossLambdaMinus_mul_inner_lt_crossLambdaPlus_mul_inner_iff`.

## Source correspondence

- Section 3 (`l:Calt`, `e:201102a`, `e:201102b`, `e:reduc`): `orthoSubspaceProd`,
  `cross_eq_iUnion_closedSubmodule`, `cross_eq_biUnion_isClosed`,
  `cross_eq_biUnion_rank_le_one`, `nearestPts_orthoSubspaceProd`,
  `nearestPts_cross_subset_iUnion_starProjection`.
- Section 3, strict-inclusion example: `nearestPts_cross_real_one_zero_strict_ssubset`.
- Section 3 (`e:210805b`, `eq:obj`, `e:gradients`, `problem`):
  `ne_zero_and_ne_zero_of_inner_ne_zero`, `crossObj`, `crossConstraint`,
  `contDiff_crossObj`, `contDiff_crossConstraint`, `hasGradientAt_crossObj`,
  `gradient_crossObj`, `hasGradientAt_crossConstraint`, `gradient_crossConstraint`,
  `mem_nearestPts_cross_iff_isMinOn`, `crossObj_eq_half_infDist_sq_of_mem_nearestPts`.
- Section 3 (`p:201101a`, `c:201101a`, `t:201101a`):
  `zero_notMem_nearestPts_cross_of_inner_ne_zero`, `zero_mem_nearestPts_cross_iff`,
  `preimage_zero_nearestPts_cross`, `gradient_crossConstraint_ne_zero_of_mem_nearestPts`,
  `existsUnique_multiplier_of_mem_nearestPts_cross`.
- Section 3 (`p:201101b`, `p:201101c`, `c:201101e`, `p:201101d`):
  `multiplier_ne_one_of_ne`, `multiplier_ne_neg_one_of_ne_neg`, `crossCand`,
  `eq_of_linear_system_of_notMem`,
  `existsUnique_multiplier_and_formula_of_mem_nearestPts_cross`,
  `crossCand_linear_system`, `crossObj_crossCand`, `crossCand_mem_cross_iff`,
  `crossObj_crossCand_of_mem_cross`.
- Section 3 (`p:quad`, `e:quadsol`): `crossLambdaPlus`, `crossLambdaMinus`,
  `sqrt_discriminant_eq_norm_add_mul_norm_sub`, `quad_eq_zero_iff_eq_crossLambda`,
  `crossLambdaPlus_mul_crossLambdaMinus`, `crossLambdaPlus_ne_crossLambdaMinus_iff`,
  `crossLambdaMinus_mul_inner_pos`,
  `crossLambdaMinus_mul_inner_le_crossLambdaPlus_mul_inner`,
  `crossLambdaMinus_mul_inner_lt_crossLambdaPlus_mul_inner_iff`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter Function Metric Set
open scoped RealInnerProductSpace Topology

namespace Papers.arxiv_2108_04382

section SubspaceDecomposition

variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]

/-- The product subspace `U × Uᗮ` embedded in `WithLp 2 (X × X)`. -/
def orthoSubspaceProd (U : Submodule ℝ X) : Set (WithLp 2 (X × X)) :=
  {p | (WithLp.ofLp p).1 ∈ U ∧ (WithLp.ofLp p).2 ∈ Uᗮ}

/-- Definitional unfolding of `orthoSubspaceProd`. -/
theorem orthoSubspaceProd_def (U : Submodule ℝ X) :
    orthoSubspaceProd U = {p | (WithLp.ofLp p).1 ∈ U ∧ (WithLp.ofLp p).2 ∈ Uᗮ} := rfl

/-- Membership characterization of `orthoSubspaceProd`. -/
@[simp, grind =]
theorem mem_orthoSubspaceProd_iff {U : Submodule ℝ X} {p : WithLp 2 (X × X)} :
    p ∈ orthoSubspaceProd U ↔ (WithLp.ofLp p).1 ∈ U ∧ (WithLp.ofLp p).2 ∈ Uᗮ := Iff.rfl

/-- Membership characterization of `orthoSubspaceProd` on `WithLp.toLp 2 (x, y)`. -/
theorem toLp_mem_orthoSubspaceProd_iff {U : Submodule ℝ X} {x y : X} :
    WithLp.toLp 2 (x, y) ∈ orthoSubspaceProd U ↔ x ∈ U ∧ y ∈ Uᗮ := Iff.rfl

/-- Decomposition of `cross X` as the union of `U × Uᗮ` over all closed linear subspaces `U`
of `X`. -/
theorem cross_eq_iUnion_closedSubmodule :
    cross X = ⋃ U : ClosedSubmodule ℝ X, orthoSubspaceProd U.toSubmodule := by
  ext p
  rcases p with ⟨x, y⟩
  simp only [mem_cross_iff, Set.mem_iUnion, mem_orthoSubspaceProd_iff]
  constructor
  · intro hxy
    let U₀ : Submodule ℝ X := ℝ ∙ x
    have hU₀_fin : FiniteDimensional ℝ U₀ :=
      FiniteDimensional.span_of_finite ℝ (Set.finite_singleton x)
    have hU₀_cl : IsClosed (U₀ : Set X) := Submodule.isClosed_of_finiteDimensional U₀
    let U : ClosedSubmodule ℝ X := ⟨U₀, hU₀_cl⟩
    refine ⟨U, Submodule.subset_span (Set.mem_singleton x), ?_⟩
    rw [Submodule.mem_orthogonal]
    intro u hu
    rw [Submodule.mem_span_singleton] at hu
    rcases hu with ⟨c, rfl⟩
    rw [inner_smul_left, hxy, mul_zero]
  · rintro ⟨U, hx, hy⟩
    exact (Submodule.mem_orthogonal U.toSubmodule y).1 hy x hx

/-- Decomposition of `cross X` as the union of `U × Uᗮ` over all closed submodules `U` of `X`. -/
theorem cross_eq_biUnion_isClosed :
    cross X = ⋃ (U : Submodule ℝ X) (_ : IsClosed (U : Set X)), orthoSubspaceProd U := by
  rw [cross_eq_iUnion_closedSubmodule]
  ext p
  simp only [Set.mem_iUnion]
  exact ⟨fun ⟨U, hU⟩ ↦ ⟨U.toSubmodule, U.isClosed, hU⟩,
    fun ⟨U, hcl, hU⟩ ↦ ⟨⟨U, hcl⟩, hU⟩⟩

/-- Decomposition of `cross X` as the union of `U × Uᗮ` over all submodules `U` of `X` of rank
at most `1`. -/
theorem cross_eq_biUnion_rank_le_one :
    cross X = ⋃ (U : Submodule ℝ X) (_ : Module.rank ℝ U ≤ 1), orthoSubspaceProd U := by
  ext p
  rcases p with ⟨x, y⟩
  simp only [mem_cross_iff, Set.mem_iUnion, mem_orthoSubspaceProd_iff]
  constructor
  · intro hxy
    refine ⟨ℝ ∙ x, ?_, Submodule.subset_span (Set.mem_singleton x), ?_⟩
    · exact (rank_span_le ({x} : Set X)).trans (by simp)
    · rw [Submodule.mem_orthogonal]
      intro u hu
      rw [Submodule.mem_span_singleton] at hu
      rcases hu with ⟨c, rfl⟩
      rw [inner_smul_left, hxy, mul_zero]
  · rintro ⟨U, -, hx, hy⟩
    exact (Submodule.mem_orthogonal U y).1 hy x hx

/-- For a closed submodule `U` of a real Hilbert space `X`, the nearest point to `(x₀, y₀)` in
`U × Uᗮ` is the unique pair `(P_U x₀, P_{Uᗮ} y₀)`. -/
theorem nearestPts_orthoSubspaceProd [CompleteSpace X] (U : ClosedSubmodule ℝ X) (x₀ y₀ : X) :
    VariationalAnalysis.nearestPts (orthoSubspaceProd U.toSubmodule) (WithLp.toLp 2 (x₀, y₀)) =
      {WithLp.toLp 2 (U.toSubmodule.starProjection x₀, U.toSubmoduleᗮ.starProjection y₀)} := by
  let pStar : WithLp 2 (X × X) :=
    WithLp.toLp 2 (U.toSubmodule.starProjection x₀, U.toSubmoduleᗮ.starProjection y₀)
  have hpStar_mem : pStar ∈ orthoSubspaceProd U.toSubmodule :=
    ⟨U.toSubmodule.starProjection_apply_mem x₀, U.toSubmoduleᗮ.starProjection_apply_mem y₀⟩
  have hmin : ∀ q ∈ orthoSubspaceProd U.toSubmodule,
      dist (WithLp.toLp 2 (x₀, y₀)) pStar ≤ dist (WithLp.toLp 2 (x₀, y₀)) q := by
    intro q hq
    rcases q with ⟨x, y⟩
    rw [mem_orthoSubspaceProd_iff] at hq
    have hx_le : ‖x₀ - U.toSubmodule.starProjection x₀‖ ≤ ‖x₀ - x‖ := by
      rw [U.toSubmodule.starProjection_minimal x₀]
      exact ciInf_le ⟨0, Set.forall_mem_range.2 fun _ ↦ norm_nonneg _⟩
        (⟨x, hq.1⟩ : U.toSubmodule)
    have hy_le : ‖y₀ - U.toSubmoduleᗮ.starProjection y₀‖ ≤ ‖y₀ - y‖ := by
      rw [U.toSubmoduleᗮ.starProjection_minimal y₀]
      exact ciInf_le ⟨0, Set.forall_mem_range.2 fun _ ↦ norm_nonneg _⟩
        (⟨y, hq.2⟩ : U.toSubmoduleᗮ)
    rw [← sq_le_sq₀ dist_nonneg dist_nonneg, dist_eq_norm, dist_eq_norm]
    have hsq₁ : ‖WithLp.toLp 2 (x₀, y₀) - pStar‖ ^ 2 =
        ‖x₀ - U.toSubmodule.starProjection x₀‖ ^ 2 +
          ‖y₀ - U.toSubmoduleᗮ.starProjection y₀‖ ^ 2 := by
      simpa [pStar] using
        WithLp.prod_norm_sq_eq_of_L2 (WithLp.toLp 2 (x₀, y₀) - pStar)
    have hsq₂ : ‖WithLp.toLp 2 (x₀, y₀) - WithLp.toLp 2 (x, y)‖ ^ 2 =
        ‖x₀ - x‖ ^ 2 + ‖y₀ - y‖ ^ 2 := by
      simpa using
        WithLp.prod_norm_sq_eq_of_L2
          (WithLp.toLp 2 (x₀, y₀) - WithLp.toLp 2 (x, y))
    rw [hsq₁, hsq₂]
    gcongr
  have hpStar_nearest :
      pStar ∈ VariationalAnalysis.nearestPts (orthoSubspaceProd U.toSubmodule)
        (WithLp.toLp 2 (x₀, y₀)) :=
    ⟨hpStar_mem, hmin⟩
  ext q
  simp only [Set.mem_singleton_iff]
  constructor
  · intro hq
    have hdist : dist (WithLp.toLp 2 (x₀, y₀)) q = dist (WithLp.toLp 2 (x₀, y₀)) pStar :=
      VariationalAnalysis.dist_eq_of_mem_nearestPts hq hpStar_nearest
    have hq_mem : q ∈ orthoSubspaceProd U.toSubmodule := hq.1
    rcases q with ⟨x, y⟩
    rw [mem_orthoSubspaceProd_iff] at hq_mem
    have hsq : ‖x₀ - x‖ ^ 2 + ‖y₀ - y‖ ^ 2 =
        ‖x₀ - U.toSubmodule.starProjection x₀‖ ^ 2 +
          ‖y₀ - U.toSubmoduleᗮ.starProjection y₀‖ ^ 2 := by
      have hsq' := congrArg (· ^ 2) hdist
      rw [dist_eq_norm, dist_eq_norm] at hsq'
      have h1 : ‖WithLp.toLp 2 (x₀, y₀) - WithLp.toLp 2 (x, y)‖ ^ 2 =
          ‖x₀ - x‖ ^ 2 + ‖y₀ - y‖ ^ 2 := by
        simpa using WithLp.prod_norm_sq_eq_of_L2
          (WithLp.toLp 2 (x₀, y₀) - WithLp.toLp 2 (x, y))
      have h2 : ‖WithLp.toLp 2 (x₀, y₀) - pStar‖ ^ 2 =
          ‖x₀ - U.toSubmodule.starProjection x₀‖ ^ 2 +
            ‖y₀ - U.toSubmoduleᗮ.starProjection y₀‖ ^ 2 := by
        simpa [pStar] using WithLp.prod_norm_sq_eq_of_L2 (WithLp.toLp 2 (x₀, y₀) - pStar)
      rwa [h1, h2] at hsq'
    have hx_le : ‖x₀ - U.toSubmodule.starProjection x₀‖ ≤ ‖x₀ - x‖ := by
      rw [U.toSubmodule.starProjection_minimal x₀]
      exact ciInf_le ⟨0, Set.forall_mem_range.2 fun _ ↦ norm_nonneg _⟩
        (⟨x, hq_mem.1⟩ : U.toSubmodule)
    have hy_le : ‖y₀ - U.toSubmoduleᗮ.starProjection y₀‖ ≤ ‖y₀ - y‖ := by
      rw [U.toSubmoduleᗮ.starProjection_minimal y₀]
      exact ciInf_le ⟨0, Set.forall_mem_range.2 fun _ ↦ norm_nonneg _⟩
        (⟨y, hq_mem.2⟩ : U.toSubmoduleᗮ)
    have hx_sq : ‖x₀ - U.toSubmodule.starProjection x₀‖ ^ 2 ≤ ‖x₀ - x‖ ^ 2 := by gcongr
    have hy_sq : ‖y₀ - U.toSubmoduleᗮ.starProjection y₀‖ ^ 2 ≤ ‖y₀ - y‖ ^ 2 := by gcongr
    have hx_eq_sq : ‖x₀ - x‖ ^ 2 = ‖x₀ - U.toSubmodule.starProjection x₀‖ ^ 2 := by linarith
    have hy_eq_sq : ‖y₀ - y‖ ^ 2 = ‖y₀ - U.toSubmoduleᗮ.starProjection y₀‖ ^ 2 := by linarith
    have hx_inner : ⟪x₀ - U.toSubmodule.starProjection x₀,
        U.toSubmodule.starProjection x₀ - x⟫ = 0 :=
      U.toSubmodule.starProjection_inner_eq_zero x₀ _
        (U.toSubmodule.sub_mem (U.toSubmodule.starProjection_apply_mem x₀) hq_mem.1)
    have hy_inner : ⟪y₀ - U.toSubmoduleᗮ.starProjection y₀,
        U.toSubmoduleᗮ.starProjection y₀ - y⟫ = 0 :=
      U.toSubmoduleᗮ.starProjection_inner_eq_zero y₀ _
        (U.toSubmoduleᗮ.sub_mem (U.toSubmoduleᗮ.starProjection_apply_mem y₀) hq_mem.2)
    have hpx : x = U.toSubmodule.starProjection x₀ := by
      have hdecomp : x₀ - x = (x₀ - U.toSubmodule.starProjection x₀) +
          (U.toSubmodule.starProjection x₀ - x) := by abel
      have hpyth := norm_add_sq_eq_norm_sq_add_norm_sq_real hx_inner
      simp_rw [← sq] at hpyth
      rw [← hdecomp, hx_eq_sq] at hpyth
      have hn0 : ‖U.toSubmodule.starProjection x₀ - x‖ ^ 2 = 0 := by linarith
      exact (sub_eq_zero.1 (norm_eq_zero.1 (sq_eq_zero_iff.1 hn0))).symm
    have hpy : y = U.toSubmoduleᗮ.starProjection y₀ := by
      have hdecomp : y₀ - y = (y₀ - U.toSubmoduleᗮ.starProjection y₀) +
          (U.toSubmoduleᗮ.starProjection y₀ - y) := by abel
      have hpyth := norm_add_sq_eq_norm_sq_add_norm_sq_real hy_inner
      simp_rw [← sq] at hpyth
      rw [← hdecomp, hy_eq_sq] at hpyth
      have hn0 : ‖U.toSubmoduleᗮ.starProjection y₀ - y‖ ^ 2 = 0 := by linarith
      exact (sub_eq_zero.1 (norm_eq_zero.1 (sq_eq_zero_iff.1 hn0))).symm
    apply WithLp.ofLp_injective 2
    ext <;> simp [hpx, hpy]
  · rintro rfl
    exact hpStar_nearest

/-- Distance optimality of `(P_U x₀, P_{Uᗮ} y₀)` on `U × Uᗮ`. -/
theorem dist_starProjection_le_of_mem_orthoSubspaceProd [CompleteSpace X]
    (U : ClosedSubmodule ℝ X) (x₀ y₀ : X) {q : WithLp 2 (X × X)}
    (hq : q ∈ orthoSubspaceProd U.toSubmodule) :
    dist (WithLp.toLp 2 (x₀, y₀))
        (WithLp.toLp 2 (U.toSubmodule.starProjection x₀, U.toSubmoduleᗮ.starProjection y₀)) ≤
      dist (WithLp.toLp 2 (x₀, y₀)) q := by
  have hmem :
      WithLp.toLp 2 (U.toSubmodule.starProjection x₀, U.toSubmoduleᗮ.starProjection y₀) ∈
        VariationalAnalysis.nearestPts (orthoSubspaceProd U.toSubmodule)
          (WithLp.toLp 2 (x₀, y₀)) := by
    rw [nearestPts_orthoSubspaceProd]
    exact Set.mem_singleton _
  exact hmem.2 q hq

/-- Reduction of `nearestPts (cross X) p₀` to a subset of the union of orthogonal projections
`{(P_U x₀, P_{Uᗮ} y₀)}` over all closed linear subspaces `U` of `X`. -/
theorem nearestPts_cross_subset_iUnion_starProjection [CompleteSpace X]
    (p₀ : WithLp 2 (X × X)) :
    VariationalAnalysis.nearestPts (cross X) p₀ ⊆
      ⋃ U : ClosedSubmodule ℝ X,
        {WithLp.toLp 2 (U.toSubmodule.starProjection (WithLp.ofLp p₀).1,
          U.toSubmoduleᗮ.starProjection (WithLp.ofLp p₀).2)} := by
  intro p hp
  have hp_cross : p ∈ cross X := hp.1
  rw [cross_eq_iUnion_closedSubmodule, Set.mem_iUnion] at hp_cross
  rcases hp_cross with ⟨U, hpU⟩
  have hsub : orthoSubspaceProd U.toSubmodule ⊆ cross X := by
    rw [cross_eq_iUnion_closedSubmodule]
    exact Set.subset_iUnion (fun V : ClosedSubmodule ℝ X ↦ orthoSubspaceProd V.toSubmodule) U
  have hp_nearest_U :
      p ∈ VariationalAnalysis.nearestPts (orthoSubspaceProd U.toSubmodule)
        (WithLp.toLp 2 ((WithLp.ofLp p₀).1, (WithLp.ofLp p₀).2)) := by
    refine ⟨hpU, fun q hq ↦ hp.2 q (hsub hq)⟩
  rw [nearestPts_orthoSubspaceProd] at hp_nearest_U
  exact Set.mem_iUnion.2 ⟨U, hp_nearest_U⟩

/-- Witness showing that the subspace-projection reduction inclusion can be strict: for `X = ℝ`,
`p₀ = (1, 0)`, and `U = {0}`, `(P_U 1, P_{Uᗮ} 0) = (0, 0) ∉ P_C(1, 0) = {(1, 0)}`. -/
theorem nearestPts_cross_real_one_zero_strict_ssubset :
    let p₀ : WithLp 2 (ℝ × ℝ) := WithLp.toLp 2 ((1 : ℝ), (0 : ℝ))
    let U : ClosedSubmodule ℝ ℝ := ⊥
    p₀ ∈ cross ℝ ∧
      VariationalAnalysis.nearestPts (cross ℝ) p₀ = {p₀} ∧
      U.toSubmoduleᗮ = ⊤ ∧
      WithLp.toLp 2 (U.toSubmodule.starProjection (1 : ℝ),
        U.toSubmoduleᗮ.starProjection (0 : ℝ)) = 0 ∧
      (0 : WithLp 2 (ℝ × ℝ)) ∉ VariationalAnalysis.nearestPts (cross ℝ) p₀ ∧
      VariationalAnalysis.nearestPts (cross ℝ) p₀ ⊂
        ⋃ V : ClosedSubmodule ℝ ℝ,
          {WithLp.toLp 2 (V.toSubmodule.starProjection (1 : ℝ),
            V.toSubmoduleᗮ.starProjection (0 : ℝ))} := by
  dsimp only
  set p₀ : WithLp 2 (ℝ × ℝ) := WithLp.toLp 2 ((1 : ℝ), (0 : ℝ))
  set U : ClosedSubmodule ℝ ℝ := ⊥
  have hp₀_cross : p₀ ∈ cross ℝ := by simp [p₀]
  have hp₀_near : VariationalAnalysis.nearestPts (cross ℝ) p₀ = {p₀} :=
    VariationalAnalysis.nearestPts_eq_singleton_of_mem hp₀_cross
  have hU_perp : U.toSubmoduleᗮ = ⊤ := by simp [U]
  have hproj_zero :
      WithLp.toLp 2 (U.toSubmodule.starProjection (1 : ℝ),
        U.toSubmoduleᗮ.starProjection (0 : ℝ)) = 0 := by
    apply WithLp.ofLp_injective 2
    ext <;> simp [U]
  have hzero_notMem : (0 : WithLp 2 (ℝ × ℝ)) ∉ VariationalAnalysis.nearestPts (cross ℝ) p₀ := by
    rw [hp₀_near, Set.mem_singleton_iff]
    intro h0
    have h1 := congrArg (fun q : WithLp 2 (ℝ × ℝ) ↦ (WithLp.ofLp q).1) h0
    simp [p₀] at h1
  refine ⟨hp₀_cross, hp₀_near, hU_perp, hproj_zero, hzero_notMem, ?_⟩
  rw [Set.ssubset_iff_of_subset (nearestPts_cross_subset_iUnion_starProjection p₀)]
  refine ⟨0, Set.mem_iUnion.2 ⟨U, ?_⟩, hzero_notMem⟩
  rw [Set.mem_singleton_iff, ← hproj_zero]

end SubspaceDecomposition

section OptimizationFormulation

/-- The quadratic objective function `f(x, y) = (1 / 2) * ‖x - x₀‖² + (1 / 2) * ‖y - y₀‖²` on
`WithLp 2 (X × X)`. -/
noncomputable def crossObj {X : Type*} [SeminormedAddCommGroup X] (x₀ y₀ : X)
    (p : WithLp 2 (X × X)) : ℝ :=
  (1 / 2 : ℝ) * ‖(WithLp.ofLp p).1 - x₀‖ ^ 2 + (1 / 2 : ℝ) * ‖(WithLp.ofLp p).2 - y₀‖ ^ 2

/-- Definitional unfolding of `crossObj`. -/
theorem crossObj_def {X : Type*} [SeminormedAddCommGroup X] (x₀ y₀ : X) (p : WithLp 2 (X × X)) :
    crossObj x₀ y₀ p =
      (1 / 2 : ℝ) * ‖(WithLp.ofLp p).1 - x₀‖ ^ 2 +
        (1 / 2 : ℝ) * ‖(WithLp.ofLp p).2 - y₀‖ ^ 2 := rfl

/-- Evaluation formula for `crossObj`. -/
@[simp, grind =]
theorem crossObj_apply {X : Type*} [SeminormedAddCommGroup X] (x₀ y₀ : X) (p : WithLp 2 (X × X)) :
    crossObj x₀ y₀ p =
      (1 / 2 : ℝ) * ‖(WithLp.ofLp p).1 - x₀‖ ^ 2 +
        (1 / 2 : ℝ) * ‖(WithLp.ofLp p).2 - y₀‖ ^ 2 := rfl

/-- Evaluation of `crossObj` on `WithLp.toLp 2 (x, y)`. -/
theorem crossObj_toLp {X : Type*} [SeminormedAddCommGroup X] (x₀ y₀ x y : X) :
    crossObj x₀ y₀ (WithLp.toLp 2 (x, y)) =
      (1 / 2 : ℝ) * ‖x - x₀‖ ^ 2 + (1 / 2 : ℝ) * ‖y - y₀‖ ^ 2 := rfl

/-- Relation `crossObj x₀ y₀ p = (1 / 2) * dist (x₀, y₀) p ^ 2`. -/
theorem crossObj_eq_half_dist_sq {X : Type*} [SeminormedAddCommGroup X] (x₀ y₀ : X)
    (p : WithLp 2 (X × X)) :
    crossObj x₀ y₀ p = (1 / 2 : ℝ) * dist (WithLp.toLp 2 (x₀, y₀)) p ^ 2 := by
  rw [dist_comm, dist_eq_norm, WithLp.prod_norm_sq_eq_of_L2]
  change crossObj x₀ y₀ p =
    (1 / 2 : ℝ) * (‖(WithLp.ofLp p).1 - x₀‖ ^ 2 + ‖(WithLp.ofLp p).2 - y₀‖ ^ 2)
  rw [crossObj_apply]
  ring

/-- The bilinear constraint function `h(x, y) = ⟪x, y⟫` on `WithLp 2 (X × X)`. -/
def crossConstraint (X : Type*) [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    (p : WithLp 2 (X × X)) : ℝ :=
  ⟪(WithLp.ofLp p).1, (WithLp.ofLp p).2⟫

variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]

/-- If `⟪x₀, y₀⟫ ≠ 0`, then both `x₀ ≠ 0` and `y₀ ≠ 0`. -/
theorem ne_zero_and_ne_zero_of_inner_ne_zero {x₀ y₀ : X} (h : ⟪x₀, y₀⟫ ≠ 0) :
    x₀ ≠ 0 ∧ y₀ ≠ 0 :=
  ⟨fun hx ↦ h (by simp [hx]), fun hy ↦ h (by simp [hy])⟩

/-- Definitional unfolding of `crossConstraint`. -/
theorem crossConstraint_def (p : WithLp 2 (X × X)) :
    crossConstraint X p = ⟪(WithLp.ofLp p).1, (WithLp.ofLp p).2⟫ := rfl

/-- Evaluation formula for `crossConstraint`. -/
@[simp, grind =]
theorem crossConstraint_apply (p : WithLp 2 (X × X)) :
    crossConstraint X p = ⟪(WithLp.ofLp p).1, (WithLp.ofLp p).2⟫ := rfl

/-- Evaluation of `crossConstraint` on `WithLp.toLp 2 (x, y)`. -/
theorem crossConstraint_toLp (x y : X) :
    crossConstraint X (WithLp.toLp 2 (x, y)) = ⟪x, y⟫ := rfl

/-- The zero level set of `crossConstraint X` equals `cross X`. -/
theorem setOf_crossConstraint_eq_zero :
    {p : WithLp 2 (X × X) | crossConstraint X p = 0} = cross X := rfl

private theorem contDiff_ofLp_fst :
    ContDiff ℝ 1 (fun p : WithLp 2 (X × X) ↦ (WithLp.ofLp p).1) :=
  (ContinuousLinearMap.fst ℝ X X).contDiff.comp
    (WithLp.prodContinuousLinearEquiv 2 ℝ X X).contDiff

private theorem contDiff_ofLp_snd :
    ContDiff ℝ 1 (fun p : WithLp 2 (X × X) ↦ (WithLp.ofLp p).2) :=
  (ContinuousLinearMap.snd ℝ X X).contDiff.comp
    (WithLp.prodContinuousLinearEquiv 2 ℝ X X).contDiff

/-- The objective `crossObj x₀ y₀` is continuously Fréchet differentiable (`C^1`). -/
theorem contDiff_crossObj (x₀ y₀ : X) : ContDiff ℝ 1 (crossObj x₀ y₀) := by
  have h1 : ContDiff ℝ 1 (fun p : WithLp 2 (X × X) ↦ ‖(WithLp.ofLp p).1 - x₀‖ ^ 2) :=
    (contDiff_ofLp_fst.sub contDiff_const).norm_sq ℝ
  have h2 : ContDiff ℝ 1 (fun p : WithLp 2 (X × X) ↦ ‖(WithLp.ofLp p).2 - y₀‖ ^ 2) :=
    (contDiff_ofLp_snd.sub contDiff_const).norm_sq ℝ
  exact (contDiff_const.mul h1).add (contDiff_const.mul h2)

/-- The constraint `crossConstraint X` is continuously Fréchet differentiable (`C^1`). -/
theorem contDiff_crossConstraint : ContDiff ℝ 1 (crossConstraint X) :=
  contDiff_ofLp_fst.inner ℝ contDiff_ofLp_snd

private theorem hasFDerivAt_ofLp_fst (p : WithLp 2 (X × X)) :
    HasFDerivAt (fun q : WithLp 2 (X × X) ↦ (WithLp.ofLp q).1)
      ((ContinuousLinearMap.fst ℝ X X).comp
        (WithLp.prodContinuousLinearEquiv 2 ℝ X X).toContinuousLinearMap) p :=
  ((ContinuousLinearMap.fst ℝ X X).comp
    (WithLp.prodContinuousLinearEquiv 2 ℝ X X).toContinuousLinearMap).hasFDerivAt

private theorem hasFDerivAt_ofLp_snd (p : WithLp 2 (X × X)) :
    HasFDerivAt (fun q : WithLp 2 (X × X) ↦ (WithLp.ofLp q).2)
      ((ContinuousLinearMap.snd ℝ X X).comp
        (WithLp.prodContinuousLinearEquiv 2 ℝ X X).toContinuousLinearMap) p :=
  ((ContinuousLinearMap.snd ℝ X X).comp
    (WithLp.prodContinuousLinearEquiv 2 ℝ X X).toContinuousLinearMap).hasFDerivAt

section GradientFormula

variable [CompleteSpace X]

/-- `crossObj x₀ y₀` has gradient `(x - x₀, y - y₀)` at `p = (x, y)`. -/
theorem hasGradientAt_crossObj (x₀ y₀ : X) (p : WithLp 2 (X × X)) :
    HasGradientAt (crossObj x₀ y₀)
      (WithLp.toLp 2 ((WithLp.ofLp p).1 - x₀, (WithLp.ofLp p).2 - y₀)) p := by
  rw [hasGradientAt_iff_hasFDerivAt]
  have h1 : HasFDerivAt (fun q : WithLp 2 (X × X) ↦ (WithLp.ofLp q).1 - x₀)
      ((ContinuousLinearMap.fst ℝ X X).comp
        (WithLp.prodContinuousLinearEquiv 2 ℝ X X).toContinuousLinearMap) p :=
    (hasFDerivAt_ofLp_fst p).sub_const x₀
  have h2 : HasFDerivAt (fun q : WithLp 2 (X × X) ↦ (WithLp.ofLp q).2 - y₀)
      ((ContinuousLinearMap.snd ℝ X X).comp
        (WithLp.prodContinuousLinearEquiv 2 ℝ X X).toContinuousLinearMap) p :=
    (hasFDerivAt_ofLp_snd p).sub_const y₀
  have hsum := (h1.norm_sq.const_mul (1 / 2 : ℝ)).add (h2.norm_sq.const_mul (1 / 2 : ℝ))
  refine hsum.congr_fderiv ?_
  ext q
  simp only [add_apply, smul_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
    ContinuousLinearEquiv.coe_coe, WithLp.prodContinuousLinearEquiv_apply,
    InnerProductSpace.toDual_apply_apply, WithLp.prod_inner_apply, smul_eq_mul]
  rw [two_smul, two_smul]
  change (1 / 2 : ℝ) * (⟪(WithLp.ofLp p).1 - x₀, (WithLp.ofLp q).1⟫ +
        ⟪(WithLp.ofLp p).1 - x₀, (WithLp.ofLp q).1⟫) +
      (1 / 2 : ℝ) * (⟪(WithLp.ofLp p).2 - y₀, (WithLp.ofLp q).2⟫ +
        ⟪(WithLp.ofLp p).2 - y₀, (WithLp.ofLp q).2⟫) =
    ⟪(WithLp.ofLp p).1 - x₀, (WithLp.ofLp q).1⟫ + ⟪(WithLp.ofLp p).2 - y₀, (WithLp.ofLp q).2⟫
  ring

/-- The gradient of `crossObj x₀ y₀` at `p` is `WithLp.toLp 2 (p.1 - x₀, p.2 - y₀)`. -/
theorem gradient_crossObj (x₀ y₀ : X) (p : WithLp 2 (X × X)) :
    gradient (crossObj x₀ y₀) p =
      WithLp.toLp 2 ((WithLp.ofLp p).1 - x₀, (WithLp.ofLp p).2 - y₀) :=
  (hasGradientAt_crossObj x₀ y₀ p).gradient

/-- The gradient of `crossObj x₀ y₀` at `WithLp.toLp 2 (x, y)` is
`WithLp.toLp 2 (x - x₀, y - y₀)`. -/
theorem gradient_crossObj_toLp (x₀ y₀ x y : X) :
    gradient (crossObj x₀ y₀) (WithLp.toLp 2 (x, y)) =
      WithLp.toLp 2 (x - x₀, y - y₀) :=
  gradient_crossObj x₀ y₀ (WithLp.toLp 2 (x, y))

/-- `crossConstraint X` has gradient `(y, x)` at `p = (x, y)`. -/
theorem hasGradientAt_crossConstraint (p : WithLp 2 (X × X)) :
    HasGradientAt (crossConstraint X)
      (WithLp.toLp 2 ((WithLp.ofLp p).2, (WithLp.ofLp p).1)) p := by
  rw [hasGradientAt_iff_hasFDerivAt]
  have h := (hasFDerivAt_ofLp_fst p).inner ℝ (hasFDerivAt_ofLp_snd p)
  refine h.congr_fderiv ?_
  ext q
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
    ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
    ContinuousLinearEquiv.coe_coe, WithLp.prodContinuousLinearEquiv_apply,
    fderivInnerCLM_apply, InnerProductSpace.toDual_apply_apply,
    WithLp.prod_inner_apply]
  rw [real_inner_comm (WithLp.ofLp q).1 (WithLp.ofLp p).2, add_comm]

/-- The gradient of `crossConstraint X` at `p` is `WithLp.toLp 2 (p.2, p.1)`. -/
theorem gradient_crossConstraint (p : WithLp 2 (X × X)) :
    gradient (crossConstraint X) p =
      WithLp.toLp 2 ((WithLp.ofLp p).2, (WithLp.ofLp p).1) :=
  (hasGradientAt_crossConstraint p).gradient

/-- The gradient of `crossConstraint X` at `WithLp.toLp 2 (x, y)` is `WithLp.toLp 2 (y, x)`. -/
theorem gradient_crossConstraint_toLp (x y : X) :
    gradient (crossConstraint X) (WithLp.toLp 2 (x, y)) = WithLp.toLp 2 (y, x) :=
  gradient_crossConstraint (WithLp.toLp 2 (x, y))

end GradientFormula

/-- Equivalence between nearest points onto `cross X` from `(x₀, y₀)` and constrained global
minimizers of `crossObj x₀ y₀` subject to `crossConstraint X q = 0`. -/
theorem mem_nearestPts_cross_iff_isMinOn {x₀ y₀ : X} {p : WithLp 2 (X × X)} :
    p ∈ VariationalAnalysis.nearestPts (cross X) (WithLp.toLp 2 (x₀, y₀)) ↔
      crossConstraint X p = 0 ∧ IsMinOn (crossObj x₀ y₀) {q | crossConstraint X q = 0} p := by
  rw [VariationalAnalysis.mem_nearestPts_iff, mem_cross_iff, setOf_crossConstraint_eq_zero]
  refine and_congr Iff.rfl ⟨fun hmin q hq ↦ ?_, fun hmin q hq ↦ ?_⟩
  · change crossObj x₀ y₀ p ≤ crossObj x₀ y₀ q
    rw [crossObj_eq_half_dist_sq, crossObj_eq_half_dist_sq]
    have hd : dist (WithLp.toLp 2 (x₀, y₀)) p ≤ dist (WithLp.toLp 2 (x₀, y₀)) q := hmin q hq
    have hsq : dist (WithLp.toLp 2 (x₀, y₀)) p ^ 2 ≤ dist (WithLp.toLp 2 (x₀, y₀)) q ^ 2 := by
      gcongr
    linarith
  · have hobj : crossObj x₀ y₀ p ≤ crossObj x₀ y₀ q := hmin hq
    rw [crossObj_eq_half_dist_sq, crossObj_eq_half_dist_sq] at hobj
    have hsq : dist (WithLp.toLp 2 (x₀, y₀)) p ^ 2 ≤ dist (WithLp.toLp 2 (x₀, y₀)) q ^ 2 := by
      linarith
    exact (sq_le_sq₀ dist_nonneg dist_nonneg).1 hsq

/-- Any nearest point `p ∈ nearestPts (cross X) (x₀, y₀)` realizes the optimal value
`crossObj x₀ y₀ p = (1 / 2) * infDist (x₀, y₀) (cross X) ^ 2`. -/
theorem crossObj_eq_half_infDist_sq_of_mem_nearestPts {x₀ y₀ : X} {p : WithLp 2 (X × X)}
    (hp : p ∈ VariationalAnalysis.nearestPts (cross X) (WithLp.toLp 2 (x₀, y₀))) :
    crossObj x₀ y₀ p = (1 / 2 : ℝ) * Metric.infDist (WithLp.toLp 2 (x₀, y₀)) (cross X) ^ 2 := by
  rw [crossObj_eq_half_dist_sq,
    (VariationalAnalysis.mem_nearestPts_iff_dist_eq_infDist.1 hp).2]

end OptimizationFormulation

section LagrangeAndCandidates

/-- The candidate solution `(1 / (1 - lam ^ 2)) • (x₀ - lam • y₀, y₀ - lam • x₀)` in
`WithLp 2 (X × X)` for `lam ∉ {-1, 1}`. -/
noncomputable def crossCand {X : Type*} [AddCommGroup X] [Module ℝ X] (x₀ y₀ : X)
    (lam : ℝ) : WithLp 2 (X × X) :=
  WithLp.toLp 2 ((1 / (1 - lam ^ 2)) • (x₀ - lam • y₀), (1 / (1 - lam ^ 2)) • (y₀ - lam • x₀))

/-- Definitional unfolding of `crossCand`. -/
theorem crossCand_def {X : Type*} [AddCommGroup X] [Module ℝ X] (x₀ y₀ : X) (lam : ℝ) :
    crossCand x₀ y₀ lam =
      WithLp.toLp 2
        ((1 / (1 - lam ^ 2)) • (x₀ - lam • y₀), (1 / (1 - lam ^ 2)) • (y₀ - lam • x₀)) := rfl

/-- First coordinate of `crossCand`. -/
@[simp, grind =]
theorem crossCand_fst {X : Type*} [AddCommGroup X] [Module ℝ X] (x₀ y₀ : X) (lam : ℝ) :
    (crossCand x₀ y₀ lam).fst = (1 / (1 - lam ^ 2)) • (x₀ - lam • y₀) := rfl

/-- Second coordinate of `crossCand`. -/
@[simp, grind =]
theorem crossCand_snd {X : Type*} [AddCommGroup X] [Module ℝ X] (x₀ y₀ : X) (lam : ℝ) :
    (crossCand x₀ y₀ lam).snd = (1 / (1 - lam ^ 2)) • (y₀ - lam • x₀) := rfl

variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]

/-- When `⟪x₀, y₀⟫ ≠ 0`, the origin `(0, 0)` is never a nearest point to `(x₀, y₀)` in
`cross X`. -/
theorem zero_notMem_nearestPts_cross_of_inner_ne_zero {x₀ y₀ : X} (hxy : ⟪x₀, y₀⟫ ≠ 0) :
    (0 : WithLp 2 (X × X)) ∉
      VariationalAnalysis.nearestPts (cross X) (WithLp.toLp 2 (x₀, y₀)) := by
  intro hzero
  have hmin := (mem_nearestPts_cross_iff_isMinOn.1 hzero).2
  have hmem : WithLp.toLp 2 (x₀, (0 : X)) ∈ {q | crossConstraint X q = 0} := by simp
  have hle : crossObj x₀ y₀ (0 : WithLp 2 (X × X)) ≤
      crossObj x₀ y₀ (WithLp.toLp 2 (x₀, (0 : X))) := hmin hmem
  have hx₀ : x₀ ≠ 0 := (ne_zero_and_ne_zero_of_inner_ne_zero hxy).1
  have hnorm_pos : 0 < ‖x₀‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.2 hx₀)
  have h0_val : crossObj x₀ y₀ (0 : WithLp 2 (X × X)) =
      (1 / 2 : ℝ) * ‖x₀‖ ^ 2 + (1 / 2 : ℝ) * ‖y₀‖ ^ 2 := by
    simp [crossObj_apply]
  have hx₀_val : crossObj x₀ y₀ (WithLp.toLp 2 (x₀, (0 : X))) = (1 / 2 : ℝ) * ‖y₀‖ ^ 2 := by
    simp
  linarith

/-- `(0, 0)` is a nearest point in `cross X` to `p₀` if and only if `p₀ = 0`. -/
theorem zero_mem_nearestPts_cross_iff {p₀ : WithLp 2 (X × X)} :
    (0 : WithLp 2 (X × X)) ∈ VariationalAnalysis.nearestPts (cross X) p₀ ↔ p₀ = 0 := by
  refine ⟨fun hzero ↦ ?_, fun h0 ↦ ?_⟩
  · rcases p₀ with ⟨x₀, y₀⟩
    by_contra hne
    have hxy : ⟪x₀, y₀⟫ = 0 := by
      by_contra hne_inner
      exact zero_notMem_nearestPts_cross_of_inner_ne_zero hne_inner hzero
    have hmem : WithLp.toLp 2 (x₀, y₀) ∈ cross X := toLp_mem_cross_iff.2 hxy
    rw [VariationalAnalysis.nearestPts_eq_singleton_of_mem hmem, Set.mem_singleton_iff] at hzero
    exact hne hzero.symm
  · subst h0
    exact VariationalAnalysis.self_mem_nearestPts zero_mem_cross

/-- The preimage of `(0, 0)` under `nearestPts (cross X)` is `{(0, 0)}`. -/
theorem preimage_zero_nearestPts_cross :
    {p₀ : WithLp 2 (X × X) | (0 : WithLp 2 (X × X)) ∈ VariationalAnalysis.nearestPts (cross X) p₀} =
      {0} := by
  ext p₀
  exact zero_mem_nearestPts_cross_iff

/-- When `⟪x₀, y₀⟫ ≠ 0`, every solution `p` to the cross projection problem has nonvanishing
constraint gradient `gradient (crossConstraint X) p ≠ 0`. -/
theorem gradient_crossConstraint_ne_zero_of_mem_nearestPts [CompleteSpace X] {x₀ y₀ : X}
    (hxy : ⟪x₀, y₀⟫ ≠ 0) {p : WithLp 2 (X × X)}
    (hp : p ∈ VariationalAnalysis.nearestPts (cross X) (WithLp.toLp 2 (x₀, y₀))) :
    gradient (crossConstraint X) p ≠ 0 := by
  intro hgrad
  rw [gradient_crossConstraint] at hgrad
  have h1 := congrArg (fun q : WithLp 2 (X × X) ↦ (WithLp.ofLp q).1) hgrad
  have h2 := congrArg (fun q : WithLp 2 (X × X) ↦ (WithLp.ofLp q).2) hgrad
  simp only [WithLp.ofLp_zero, Prod.fst_zero, Prod.snd_zero] at h1 h2
  have hp0 : p = 0 := WithLp.ofLp_injective 2 (Prod.ext h2 h1)
  rw [hp0] at hp
  exact zero_notMem_nearestPts_cross_of_inner_ne_zero hxy hp

/-- Lagrange multiplier optimality condition for nearest points in `cross X` when
`⟪x₀, y₀⟫ ≠ 0`. -/
theorem existsUnique_multiplier_of_mem_nearestPts_cross [CompleteSpace X] {x₀ y₀ x y : X}
    (hxy : ⟪x₀, y₀⟫ ≠ 0)
    (hp : WithLp.toLp 2 (x, y) ∈
      VariationalAnalysis.nearestPts (cross X) (WithLp.toLp 2 (x₀, y₀))) :
    ∃! lam : ℝ, x + lam • y = x₀ ∧ y + lam • x = y₀ := by
  have hprob := mem_nearestPts_cross_iff_isMinOn.1 hp
  have hgrad := gradient_crossConstraint_ne_zero_of_mem_nearestPts hxy hp
  have hmult := existsUnique_lagrange_multiplier_of_isLocalMinOn
    (contDiff_crossObj x₀ y₀) contDiff_crossConstraint hprob.1 hprob.2.isLocalMinOn hgrad
  obtain ⟨lam, hlam, huniq⟩ := hmult
  have hiff : ∀ mu : ℝ,
      gradient (crossObj x₀ y₀) (WithLp.toLp 2 (x, y)) +
          mu • gradient (crossConstraint X) (WithLp.toLp 2 (x, y)) = 0 ↔
        x + mu • y = x₀ ∧ y + mu • x = y₀ := fun mu ↦ by
    rw [gradient_crossObj_toLp, gradient_crossConstraint_toLp]
    constructor
    · intro h
      have h1 := congrArg (fun q : WithLp 2 (X × X) ↦ (WithLp.ofLp q).1) h
      have h2 := congrArg (fun q : WithLp 2 (X × X) ↦ (WithLp.ofLp q).2) h
      simp only [WithLp.ofLp_add, WithLp.ofLp_smul, WithLp.ofLp_zero,
        Prod.fst_add, Prod.smul_fst, Prod.fst_zero, Prod.snd_add, Prod.smul_snd,
        Prod.snd_zero] at h1 h2
      exact ⟨by rw [← sub_eq_zero]; convert h1 using 1; abel,
        by rw [← sub_eq_zero]; convert h2 using 1; abel⟩
    · rintro ⟨hx, hy⟩
      apply WithLp.ofLp_injective 2
      ext
      · simp only [WithLp.ofLp_add, WithLp.ofLp_smul, WithLp.ofLp_zero,
          Prod.fst_add, Prod.smul_fst, Prod.fst_zero]
        rw [← hx]
        abel
      · simp only [WithLp.ofLp_add, WithLp.ofLp_smul, WithLp.ofLp_zero,
          Prod.snd_add, Prod.smul_snd, Prod.snd_zero]
        rw [← hy]
        abel
  exact ⟨lam, (hiff lam).1 hlam, fun mu hmu ↦ huniq mu ((hiff mu).2 hmu)⟩

/-- If `x + lam • y = x₀`, `y + lam • x = y₀`, and `x₀ ≠ y₀`, then `lam ≠ 1`. -/
theorem multiplier_ne_one_of_ne {x₀ y₀ x y : X} {lam : ℝ}
    (h1 : x + lam • y = x₀) (h2 : y + lam • x = y₀) (hne : x₀ ≠ y₀) : lam ≠ 1 := by
  rintro rfl
  apply hne
  calc
    x₀ = x + (1 : ℝ) • y := h1.symm
    _ = y + (1 : ℝ) • x := by rw [one_smul, one_smul, add_comm]
    _ = y₀ := h2

/-- If `x + lam • y = x₀`, `y + lam • x = y₀`, and `x₀ ≠ -y₀`, then `lam ≠ -1`. -/
theorem multiplier_ne_neg_one_of_ne_neg {x₀ y₀ x y : X} {lam : ℝ}
    (h1 : x + lam • y = x₀) (h2 : y + lam • x = y₀) (hne : x₀ ≠ -y₀) : lam ≠ -1 := by
  rintro rfl
  apply hne
  calc
    x₀ = x + (-1 : ℝ) • y := h1.symm
    _ = -(y + (-1 : ℝ) • x) := by rw [neg_one_smul, neg_one_smul]; abel
    _ = -y₀ := by rw [h2]

/-- Solution of the 2x2 block system `x + lam • y = x₀`, `y + lam • x = y₀` for
`lam ∉ {-1, 1}`. -/
theorem eq_of_linear_system_of_notMem {x₀ y₀ x y : X} {lam : ℝ}
    (hlam : lam ∉ ({-1, 1} : Set ℝ)) (h1 : x + lam • y = x₀) (h2 : y + lam • x = y₀) :
    x = (1 / (1 - lam ^ 2)) • (x₀ - lam • y₀) ∧
      y = (1 / (1 - lam ^ 2)) • (y₀ - lam • x₀) := by
  have hblock : blockOpEquiv X lam hlam (WithLp.toLp 2 (x, y)) = WithLp.toLp 2 (x₀, y₀) := by
    rw [blockOpEquiv_apply, blockOp_toLp]
    apply WithLp.ofLp_injective 2
    ext
    · exact h1
    · simpa only [add_comm] using h2
  have hsol := congrArg (blockOpEquiv X lam hlam).symm hblock
  rw [ContinuousLinearEquiv.symm_apply_apply, blockOpEquiv_symm_apply, blockOp_toLp] at hsol
  have hfst := congrArg (fun q : WithLp 2 (X × X) ↦ (WithLp.ofLp q).1) hsol
  have hsnd := congrArg (fun q : WithLp 2 (X × X) ↦ (WithLp.ofLp q).2) hsol
  simp only [WithLp.ofLp_smul, Prod.smul_fst, Prod.smul_snd, neg_smul,
    ← sub_eq_add_neg] at hfst hsnd
  refine ⟨hfst, ?_⟩
  rw [add_comm, ← sub_eq_add_neg] at hsnd
  exact hsnd

/-- Combined Lagrange multiplier existence, uniqueness, non-singularity `lam ∉ {-1, 1}`, and
explicit formula for nearest points when `⟪x₀, y₀⟫ ≠ 0` and `x₀ ≠ ±y₀`. -/
theorem existsUnique_multiplier_and_formula_of_mem_nearestPts_cross [CompleteSpace X]
    {x₀ y₀ x y : X} (hxy : ⟪x₀, y₀⟫ ≠ 0) (hne_pos : x₀ ≠ y₀) (hne_neg : x₀ ≠ -y₀)
    (hp : WithLp.toLp 2 (x, y) ∈
      VariationalAnalysis.nearestPts (cross X) (WithLp.toLp 2 (x₀, y₀))) :
    ∃! lam : ℝ, lam ∉ ({-1, 1} : Set ℝ) ∧ x + lam • y = x₀ ∧ y + lam • x = y₀ ∧
      x = (1 / (1 - lam ^ 2)) • (x₀ - lam • y₀) ∧
      y = (1 / (1 - lam ^ 2)) • (y₀ - lam • x₀) := by
  obtain ⟨lam, hlam, huniq⟩ := existsUnique_multiplier_of_mem_nearestPts_cross hxy hp
  have hne1 : lam ≠ 1 := multiplier_ne_one_of_ne hlam.1 hlam.2 hne_pos
  have hne_neg1 : lam ≠ -1 := multiplier_ne_neg_one_of_ne_neg hlam.1 hlam.2 hne_neg
  have hnot : lam ∉ ({-1, 1} : Set ℝ) := by simp [hne_neg1, hne1]
  obtain ⟨hx, hy⟩ := eq_of_linear_system_of_notMem hnot hlam.1 hlam.2
  refine ⟨lam, ⟨hnot, hlam.1, hlam.2, hx, hy⟩, ?_⟩
  rintro mu ⟨-, hmu1, hmu2, -⟩
  exact huniq mu ⟨hmu1, hmu2⟩

private theorem one_sub_sq_ne_zero_of_notMem {lam : ℝ} (hlam : lam ∉ ({-1, 1} : Set ℝ)) :
    1 - lam ^ 2 ≠ 0 := by
  intro h0
  rcases sq_eq_one_iff.1 (sub_eq_zero.1 h0).symm with rfl | rfl <;> simp at hlam

/-- The candidate `crossCand x₀ y₀ lam` satisfies the linear system when `lam ∉ {-1, 1}`. -/
theorem crossCand_linear_system {x₀ y₀ : X} {lam : ℝ} (hlam : lam ∉ ({-1, 1} : Set ℝ)) :
    (WithLp.ofLp (crossCand x₀ y₀ lam)).1 + lam • (WithLp.ofLp (crossCand x₀ y₀ lam)).2 = x₀ ∧
      (WithLp.ofLp (crossCand x₀ y₀ lam)).2 +
        lam • (WithLp.ofLp (crossCand x₀ y₀ lam)).1 = y₀ := by
  have hne : 1 - lam ^ 2 ≠ 0 := one_sub_sq_ne_zero_of_notMem hlam
  simp only [WithLp.ofLp_fst, WithLp.ofLp_snd, crossCand_fst, crossCand_snd]
  constructor
  · calc
      (1 / (1 - lam ^ 2)) • (x₀ - lam • y₀) +
          lam • ((1 / (1 - lam ^ 2)) • (y₀ - lam • x₀))
          = (1 / (1 - lam ^ 2)) • ((1 - lam ^ 2) • x₀) := by
        rw [smul_sub, smul_sub, smul_smul, smul_smul, smul_sub, sub_smul, one_smul, smul_smul]
        module
      _ = x₀ := by rw [smul_smul, one_div_mul_cancel hne, one_smul]
  · calc
      (1 / (1 - lam ^ 2)) • (y₀ - lam • x₀) +
          lam • ((1 / (1 - lam ^ 2)) • (x₀ - lam • y₀))
          = (1 / (1 - lam ^ 2)) • ((1 - lam ^ 2) • y₀) := by
        rw [smul_sub, smul_sub, smul_smul, smul_smul, smul_sub, sub_smul, one_smul, smul_smul]
        module
      _ = y₀ := by rw [smul_smul, one_div_mul_cancel hne, one_smul]

/-- Formula for `crossObj x₀ y₀ (crossCand x₀ y₀ lam)` when `lam ∉ {-1, 1}`. -/
theorem crossObj_crossCand {x₀ y₀ : X} {lam : ℝ} (hlam : lam ∉ ({-1, 1} : Set ℝ)) :
    crossObj x₀ y₀ (crossCand x₀ y₀ lam) =
      (lam ^ 2 / (2 * (1 - lam ^ 2) ^ 2)) *
        ((1 + lam ^ 2) * (‖x₀‖ ^ 2 + ‖y₀‖ ^ 2) - 4 * lam * ⟪x₀, y₀⟫) := by
  have hne : 1 - lam ^ 2 ≠ 0 := one_sub_sq_ne_zero_of_notMem hlam
  have hdiff1 : (1 / (1 - lam ^ 2)) • (x₀ - lam • y₀) - x₀ =
      (lam / (1 - lam ^ 2)) • (lam • x₀ - y₀) := by
    calc
      (1 / (1 - lam ^ 2)) • (x₀ - lam • y₀) - x₀
          = (1 / (1 - lam ^ 2)) • (x₀ - lam • y₀ - (1 - lam ^ 2) • x₀) := by
        rw [smul_sub, smul_sub, smul_smul (1 / (1 - lam ^ 2)) (1 - lam ^ 2) x₀,
          one_div_mul_cancel hne, one_smul]
        module
      _ = (1 / (1 - lam ^ 2)) • (lam • (lam • x₀ - y₀)) := by
        congr 1
        rw [sub_smul, one_smul, smul_sub, smul_smul]
        module
      _ = (lam / (1 - lam ^ 2)) • (lam • x₀ - y₀) := by
        rw [smul_smul]
        ring_nf
  have hdiff2 : (1 / (1 - lam ^ 2)) • (y₀ - lam • x₀) - y₀ =
      (lam / (1 - lam ^ 2)) • (lam • y₀ - x₀) := by
    calc
      (1 / (1 - lam ^ 2)) • (y₀ - lam • x₀) - y₀
          = (1 / (1 - lam ^ 2)) • (y₀ - lam • x₀ - (1 - lam ^ 2) • y₀) := by
        rw [smul_sub, smul_sub, smul_smul (1 / (1 - lam ^ 2)) (1 - lam ^ 2) y₀,
          one_div_mul_cancel hne, one_smul]
        module
      _ = (1 / (1 - lam ^ 2)) • (lam • (lam • y₀ - x₀)) := by
        congr 1
        rw [sub_smul, one_smul, smul_sub, smul_smul]
        module
      _ = (lam / (1 - lam ^ 2)) • (lam • y₀ - x₀) := by
        rw [smul_smul]
        ring_nf
  have hnorm1 : ‖lam • x₀ - y₀‖ ^ 2 =
      lam ^ 2 * ‖x₀‖ ^ 2 - 2 * lam * ⟪x₀, y₀⟫ + ‖y₀‖ ^ 2 := by
    rw [norm_sub_sq_real, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
      real_inner_smul_left]
    ring
  have hnorm2 : ‖lam • y₀ - x₀‖ ^ 2 =
      lam ^ 2 * ‖y₀‖ ^ 2 - 2 * lam * ⟪x₀, y₀⟫ + ‖x₀‖ ^ 2 := by
    rw [norm_sub_sq_real, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
      real_inner_smul_left, real_inner_comm y₀ x₀]
    ring
  rw [crossObj_apply, WithLp.ofLp_fst, WithLp.ofLp_snd, crossCand_fst, crossCand_snd, hdiff1,
    hdiff2, norm_smul, norm_smul, Real.norm_eq_abs, mul_pow, mul_pow, sq_abs,
    hnorm1, hnorm2]
  field_simp
  ring

/-- Inner-product characterization of `crossCand x₀ y₀ lam ∈ cross X` when `lam ∉ {-1, 1}`. -/
theorem inner_crossCand_eq_zero_iff {x₀ y₀ : X} {lam : ℝ} (hlam : lam ∉ ({-1, 1} : Set ℝ)) :
    ⟪(WithLp.ofLp (crossCand x₀ y₀ lam)).1, (WithLp.ofLp (crossCand x₀ y₀ lam)).2⟫ = 0 ↔
      (1 + lam ^ 2) * ⟪x₀, y₀⟫ = lam * (‖x₀‖ ^ 2 + ‖y₀‖ ^ 2) := by
  have hne : 1 - lam ^ 2 ≠ 0 := one_sub_sq_ne_zero_of_notMem hlam
  have hinv_ne : (1 / (1 - lam ^ 2)) ^ 2 ≠ 0 := pow_ne_zero 2 (one_div_ne_zero hne)
  rw [WithLp.ofLp_fst, WithLp.ofLp_snd, crossCand_fst, crossCand_snd, real_inner_smul_left,
    real_inner_smul_right]
  have hmul : (1 / (1 - lam ^ 2)) * ((1 / (1 - lam ^ 2)) * ⟪x₀ - lam • y₀, y₀ - lam • x₀⟫) =
      (1 / (1 - lam ^ 2)) ^ 2 * ⟪x₀ - lam • y₀, y₀ - lam • x₀⟫ := by ring
  rw [hmul, mul_eq_zero, or_iff_right hinv_ne]
  have hexp : ⟪x₀ - lam • y₀, y₀ - lam • x₀⟫ =
      (1 + lam ^ 2) * ⟪x₀, y₀⟫ - lam * (‖x₀‖ ^ 2 + ‖y₀‖ ^ 2) := by
    rw [inner_sub_left, inner_sub_right, inner_sub_right,
      real_inner_smul_left, real_inner_smul_right, real_inner_smul_left,
      real_inner_smul_right, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq,
      real_inner_comm y₀ x₀]
    ring
  rw [hexp, sub_eq_zero]

/-- Characterization of `crossCand x₀ y₀ lam ∈ cross X` when `lam ∉ {-1, 1}`. -/
theorem crossCand_mem_cross_iff {x₀ y₀ : X} {lam : ℝ} (hlam : lam ∉ ({-1, 1} : Set ℝ)) :
    crossCand x₀ y₀ lam ∈ cross X ↔
      (1 + lam ^ 2) * ⟪x₀, y₀⟫ = lam * (‖x₀‖ ^ 2 + ‖y₀‖ ^ 2) :=
  (mem_cross_iff).trans (inner_crossCand_eq_zero_iff hlam)

/-- Value of `crossObj x₀ y₀ (crossCand x₀ y₀ lam)` when `crossCand x₀ y₀ lam ∈ cross X`. -/
theorem crossObj_crossCand_of_mem_cross {x₀ y₀ : X} {lam : ℝ}
    (hlam : lam ∉ ({-1, 1} : Set ℝ)) (hc : crossCand x₀ y₀ lam ∈ cross X) :
    crossObj x₀ y₀ (crossCand x₀ y₀ lam) = (1 / 2 : ℝ) * lam * ⟪x₀, y₀⟫ := by
  have hne : 1 - lam ^ 2 ≠ 0 := one_sub_sq_ne_zero_of_notMem hlam
  have hpos : 1 + lam ^ 2 ≠ 0 := by positivity
  have hquad := (crossCand_mem_cross_iff hlam).1 hc
  have hlam_inner : lam * ⟪x₀, y₀⟫ = (lam ^ 2 / (1 + lam ^ 2)) * (‖x₀‖ ^ 2 + ‖y₀‖ ^ 2) := by
    field_simp
    calc
      lam * ⟪x₀, y₀⟫ * (1 + lam ^ 2) = lam * ((1 + lam ^ 2) * ⟪x₀, y₀⟫) := by ring
      _ = lam * (lam * (‖x₀‖ ^ 2 + ‖y₀‖ ^ 2)) := by rw [hquad]
      _ = lam ^ 2 * (‖x₀‖ ^ 2 + ‖y₀‖ ^ 2) := by ring
  rw [crossObj_crossCand hlam]
  have hid : (1 + lam ^ 2) * (‖x₀‖ ^ 2 + ‖y₀‖ ^ 2) - 4 * lam * ⟪x₀, y₀⟫ =
      ((‖x₀‖ ^ 2 + ‖y₀‖ ^ 2) / (1 + lam ^ 2)) * (1 - lam ^ 2) ^ 2 := by
    rw [show 4 * lam * ⟪x₀, y₀⟫ = 4 * (lam * ⟪x₀, y₀⟫) by ring, hlam_inner]
    field_simp
    ring
  rw [hid]
  field_simp
  calc
    lam ^ 2 * (‖x₀‖ ^ 2 + ‖y₀‖ ^ 2) = (1 + lam ^ 2) * (lam * ⟪x₀, y₀⟫) := by
      rw [hlam_inner]
      field_simp
    _ = lam * (1 + lam ^ 2) * ⟪x₀, y₀⟫ := by ring

end LagrangeAndCandidates

section QuadraticRoots

variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]

/-- The larger quadratic root `λ₊` of `⟪x₀, y₀⟫ * λ^2 - (‖x₀‖^2 + ‖y₀‖^2) * λ + ⟪x₀, y₀⟫ = 0`. -/
noncomputable def crossLambdaPlus (x₀ y₀ : X) : ℝ :=
  (‖x₀‖ ^ 2 + ‖y₀‖ ^ 2 + ‖x₀ + y₀‖ * ‖x₀ - y₀‖) / (2 * ⟪x₀, y₀⟫)

/-- The smaller quadratic root `λ₋` of `⟪x₀, y₀⟫ * λ^2 - (‖x₀‖^2 + ‖y₀‖^2) * λ + ⟪x₀, y₀⟫ = 0`. -/
noncomputable def crossLambdaMinus (x₀ y₀ : X) : ℝ :=
  (‖x₀‖ ^ 2 + ‖y₀‖ ^ 2 - ‖x₀ + y₀‖ * ‖x₀ - y₀‖) / (2 * ⟪x₀, y₀⟫)

/-- Definitional unfolding of `crossLambdaPlus`. -/
theorem crossLambdaPlus_def (x₀ y₀ : X) :
    crossLambdaPlus x₀ y₀ =
      (‖x₀‖ ^ 2 + ‖y₀‖ ^ 2 + ‖x₀ + y₀‖ * ‖x₀ - y₀‖) / (2 * ⟪x₀, y₀⟫) := rfl

/-- Definitional unfolding of `crossLambdaMinus`. -/
theorem crossLambdaMinus_def (x₀ y₀ : X) :
    crossLambdaMinus x₀ y₀ =
      (‖x₀‖ ^ 2 + ‖y₀‖ ^ 2 - ‖x₀ + y₀‖ * ‖x₀ - y₀‖) / (2 * ⟪x₀, y₀⟫) := rfl

/-- Identity equating the square root of the discriminant of the multiplier quadratic to
`‖x₀ + y₀‖ * ‖x₀ - y₀‖`. -/
theorem sqrt_discriminant_eq_norm_add_mul_norm_sub (x₀ y₀ : X) :
    Real.sqrt ((‖x₀‖ ^ 2 + ‖y₀‖ ^ 2) ^ 2 - 4 * ⟪x₀, y₀⟫ ^ 2) = ‖x₀ + y₀‖ * ‖x₀ - y₀‖ := by
  have hsq : (‖x₀‖ ^ 2 + ‖y₀‖ ^ 2) ^ 2 - 4 * ⟪x₀, y₀⟫ ^ 2 = (‖x₀ + y₀‖ * ‖x₀ - y₀‖) ^ 2 := by
    have hp : ‖x₀ + y₀‖ ^ 2 = ‖x₀‖ ^ 2 + 2 * ⟪x₀, y₀⟫ + ‖y₀‖ ^ 2 := norm_add_sq_real x₀ y₀
    have hm : ‖x₀ - y₀‖ ^ 2 = ‖x₀‖ ^ 2 - 2 * ⟪x₀, y₀⟫ + ‖y₀‖ ^ 2 := norm_sub_sq_real x₀ y₀
    rw [mul_pow, hp, hm]
    ring
  rw [hsq, Real.sqrt_sq (by positivity)]

/-- Radical form of `crossLambdaPlus`. -/
theorem crossLambdaPlus_eq_sqrt (x₀ y₀ : X) :
    crossLambdaPlus x₀ y₀ =
      (‖x₀‖ ^ 2 + ‖y₀‖ ^ 2 +
        Real.sqrt ((‖x₀‖ ^ 2 + ‖y₀‖ ^ 2) ^ 2 - 4 * ⟪x₀, y₀⟫ ^ 2)) / (2 * ⟪x₀, y₀⟫) := by
  rw [crossLambdaPlus_def, sqrt_discriminant_eq_norm_add_mul_norm_sub]

/-- Radical form of `crossLambdaMinus`. -/
theorem crossLambdaMinus_eq_sqrt (x₀ y₀ : X) :
    crossLambdaMinus x₀ y₀ =
      (‖x₀‖ ^ 2 + ‖y₀‖ ^ 2 -
        Real.sqrt ((‖x₀‖ ^ 2 + ‖y₀‖ ^ 2) ^ 2 - 4 * ⟪x₀, y₀⟫ ^ 2)) / (2 * ⟪x₀, y₀⟫) := by
  rw [crossLambdaMinus_def, sqrt_discriminant_eq_norm_add_mul_norm_sub]

private theorem norm_add_mul_norm_sub_sq (x₀ y₀ : X) :
    (‖x₀ + y₀‖ * ‖x₀ - y₀‖) ^ 2 = (‖x₀‖ ^ 2 + ‖y₀‖ ^ 2) ^ 2 - 4 * ⟪x₀, y₀⟫ ^ 2 := by
  have hp : ‖x₀ + y₀‖ ^ 2 = ‖x₀‖ ^ 2 + 2 * ⟪x₀, y₀⟫ + ‖y₀‖ ^ 2 := norm_add_sq_real x₀ y₀
  have hm : ‖x₀ - y₀‖ ^ 2 = ‖x₀‖ ^ 2 - 2 * ⟪x₀, y₀⟫ + ‖y₀‖ ^ 2 := norm_sub_sq_real x₀ y₀
  rw [mul_pow, hp, hm]
  ring

/-- When `⟪x₀, y₀⟫ ≠ 0`, `lam` solves the quadratic equation
`⟪x₀, y₀⟫ * lam^2 - (‖x₀‖^2 + ‖y₀‖^2) * lam + ⟪x₀, y₀⟫ = 0` if and only if
`lam = crossLambdaPlus x₀ y₀` or `lam = crossLambdaMinus x₀ y₀`. -/
theorem quad_eq_zero_iff_eq_crossLambda {x₀ y₀ : X} (hxy : ⟪x₀, y₀⟫ ≠ 0) (lam : ℝ) :
    ⟪x₀, y₀⟫ * lam ^ 2 - (‖x₀‖ ^ 2 + ‖y₀‖ ^ 2) * lam + ⟪x₀, y₀⟫ = 0 ↔
      lam = crossLambdaPlus x₀ y₀ ∨ lam = crossLambdaMinus x₀ y₀ := by
  have h2ne : (2 * ⟪x₀, y₀⟫) ≠ 0 := mul_ne_zero two_ne_zero hxy
  have hdisc := norm_add_mul_norm_sub_sq x₀ y₀
  have hmul : ∀ mu : ℝ,
      4 * ⟪x₀, y₀⟫ * (⟪x₀, y₀⟫ * mu ^ 2 - (‖x₀‖ ^ 2 + ‖y₀‖ ^ 2) * mu + ⟪x₀, y₀⟫) =
        (2 * ⟪x₀, y₀⟫ * mu - (‖x₀‖ ^ 2 + ‖y₀‖ ^ 2) - ‖x₀ + y₀‖ * ‖x₀ - y₀‖) *
          (2 * ⟪x₀, y₀⟫ * mu - (‖x₀‖ ^ 2 + ‖y₀‖ ^ 2) + ‖x₀ + y₀‖ * ‖x₀ - y₀‖) := fun mu ↦ by
    calc
      4 * ⟪x₀, y₀⟫ * (⟪x₀, y₀⟫ * mu ^ 2 - (‖x₀‖ ^ 2 + ‖y₀‖ ^ 2) * mu + ⟪x₀, y₀⟫)
          = (2 * ⟪x₀, y₀⟫ * mu - (‖x₀‖ ^ 2 + ‖y₀‖ ^ 2)) ^ 2 -
              ((‖x₀‖ ^ 2 + ‖y₀‖ ^ 2) ^ 2 - 4 * ⟪x₀, y₀⟫ ^ 2) := by ring
      _ = (2 * ⟪x₀, y₀⟫ * mu - (‖x₀‖ ^ 2 + ‖y₀‖ ^ 2)) ^ 2 -
              (‖x₀ + y₀‖ * ‖x₀ - y₀‖) ^ 2 := by rw [← hdisc]
      _ = (2 * ⟪x₀, y₀⟫ * mu - (‖x₀‖ ^ 2 + ‖y₀‖ ^ 2) - ‖x₀ + y₀‖ * ‖x₀ - y₀‖) *
              (2 * ⟪x₀, y₀⟫ * mu - (‖x₀‖ ^ 2 + ‖y₀‖ ^ 2) + ‖x₀ + y₀‖ * ‖x₀ - y₀‖) := by ring
  have h4ne : (4 * ⟪x₀, y₀⟫) ≠ 0 := mul_ne_zero (by norm_num) hxy
  constructor
  · intro hq
    have hprod :
        (2 * ⟪x₀, y₀⟫ * lam - (‖x₀‖ ^ 2 + ‖y₀‖ ^ 2) - ‖x₀ + y₀‖ * ‖x₀ - y₀‖) *
          (2 * ⟪x₀, y₀⟫ * lam - (‖x₀‖ ^ 2 + ‖y₀‖ ^ 2) + ‖x₀ + y₀‖ * ‖x₀ - y₀‖) = 0 := by
      rw [← hmul lam, hq, mul_zero]
    rcases mul_eq_zero.1 hprod with h1 | h2
    · left
      rw [crossLambdaPlus_def]
      field_simp
      linarith
    · right
      rw [crossLambdaMinus_def]
      field_simp
      linarith
  · rintro (rfl | rfl)
    · have hdiv :
          4 * ⟪x₀, y₀⟫ *
              (⟪x₀, y₀⟫ * (crossLambdaPlus x₀ y₀) ^ 2 -
                (‖x₀‖ ^ 2 + ‖y₀‖ ^ 2) * (crossLambdaPlus x₀ y₀) + ⟪x₀, y₀⟫) = 0 := by
        rw [hmul (crossLambdaPlus x₀ y₀), crossLambdaPlus_def]
        have hlin :
            2 * ⟪x₀, y₀⟫ *
                ((‖x₀‖ ^ 2 + ‖y₀‖ ^ 2 + ‖x₀ + y₀‖ * ‖x₀ - y₀‖) / (2 * ⟪x₀, y₀⟫)) -
              (‖x₀‖ ^ 2 + ‖y₀‖ ^ 2) - ‖x₀ + y₀‖ * ‖x₀ - y₀‖ = 0 := by
          field_simp
          ring
        rw [hlin, zero_mul]
      exact (mul_eq_zero.1 hdiv).resolve_left h4ne
    · have hdiv :
          4 * ⟪x₀, y₀⟫ *
              (⟪x₀, y₀⟫ * (crossLambdaMinus x₀ y₀) ^ 2 -
                (‖x₀‖ ^ 2 + ‖y₀‖ ^ 2) * (crossLambdaMinus x₀ y₀) + ⟪x₀, y₀⟫) = 0 := by
        rw [hmul (crossLambdaMinus x₀ y₀), crossLambdaMinus_def]
        have hlin :
            2 * ⟪x₀, y₀⟫ *
                ((‖x₀‖ ^ 2 + ‖y₀‖ ^ 2 - ‖x₀ + y₀‖ * ‖x₀ - y₀‖) / (2 * ⟪x₀, y₀⟫)) -
              (‖x₀‖ ^ 2 + ‖y₀‖ ^ 2) + ‖x₀ + y₀‖ * ‖x₀ - y₀‖ = 0 := by
          field_simp
          ring
        rw [hlin, mul_zero]
      exact (mul_eq_zero.1 hdiv).resolve_left h4ne

/-- Vieta's product identity `crossLambdaPlus x₀ y₀ * crossLambdaMinus x₀ y₀ = 1` when
`⟪x₀, y₀⟫ ≠ 0`. -/
theorem crossLambdaPlus_mul_crossLambdaMinus {x₀ y₀ : X} (hxy : ⟪x₀, y₀⟫ ≠ 0) :
    crossLambdaPlus x₀ y₀ * crossLambdaMinus x₀ y₀ = 1 := by
  have hdisc := norm_add_mul_norm_sub_sq x₀ y₀
  rw [crossLambdaPlus_def, crossLambdaMinus_def]
  field_simp
  linear_combination -hdisc

/-- `crossLambdaPlus x₀ y₀ ≠ crossLambdaMinus x₀ y₀` if and only if `x₀ ≠ y₀` and `x₀ ≠ -y₀`
(when `⟪x₀, y₀⟫ ≠ 0`). -/
theorem crossLambdaPlus_ne_crossLambdaMinus_iff {x₀ y₀ : X} (hxy : ⟪x₀, y₀⟫ ≠ 0) :
    crossLambdaPlus x₀ y₀ ≠ crossLambdaMinus x₀ y₀ ↔ x₀ ≠ y₀ ∧ x₀ ≠ -y₀ := by
  have hdiff : crossLambdaPlus x₀ y₀ - crossLambdaMinus x₀ y₀ =
      (‖x₀ + y₀‖ * ‖x₀ - y₀‖) / ⟪x₀, y₀⟫ := by
    rw [crossLambdaPlus_def, crossLambdaMinus_def]
    field_simp
    ring
  rw [ne_eq, ← sub_eq_zero, hdiff, div_eq_zero_iff, not_or]
  refine ⟨fun ⟨hprod, _⟩ ↦ ?_, fun hne ↦ ⟨?_, hxy⟩⟩
  · have h1 : ‖x₀ + y₀‖ ≠ 0 := fun h ↦ hprod (by rw [h, zero_mul])
    have h2 : ‖x₀ - y₀‖ ≠ 0 := fun h ↦ hprod (by rw [h, mul_zero])
    exact ⟨fun heq ↦ h2 (by simp [heq]), fun heq ↦ h1 (by simp [heq])⟩
  · refine mul_ne_zero ?_ ?_
    · rw [norm_ne_zero_iff]
      intro hadd
      exact hne.2 (eq_neg_of_add_eq_zero_left hadd)
    · rw [norm_ne_zero_iff]
      intro hsub
      exact hne.1 (sub_eq_zero.1 hsub)

/-- Ordering `crossLambdaMinus x₀ y₀ * ⟪x₀, y₀⟫ ≤ crossLambdaPlus x₀ y₀ * ⟪x₀, y₀⟫` when
`⟪x₀, y₀⟫ ≠ 0`. -/
theorem crossLambdaMinus_mul_inner_le_crossLambdaPlus_mul_inner {x₀ y₀ : X}
    (hxy : ⟪x₀, y₀⟫ ≠ 0) :
    crossLambdaMinus x₀ y₀ * ⟪x₀, y₀⟫ ≤ crossLambdaPlus x₀ y₀ * ⟪x₀, y₀⟫ := by
  rw [crossLambdaMinus_def, crossLambdaPlus_def]
  have h1 :
      ((‖x₀‖ ^ 2 + ‖y₀‖ ^ 2 - ‖x₀ + y₀‖ * ‖x₀ - y₀‖) / (2 * ⟪x₀, y₀⟫)) * ⟪x₀, y₀⟫ =
        (‖x₀‖ ^ 2 + ‖y₀‖ ^ 2 - ‖x₀ + y₀‖ * ‖x₀ - y₀‖) / 2 := by
    field_simp
  have h2 :
      ((‖x₀‖ ^ 2 + ‖y₀‖ ^ 2 + ‖x₀ + y₀‖ * ‖x₀ - y₀‖) / (2 * ⟪x₀, y₀⟫)) * ⟪x₀, y₀⟫ =
        (‖x₀‖ ^ 2 + ‖y₀‖ ^ 2 + ‖x₀ + y₀‖ * ‖x₀ - y₀‖) / 2 := by
    field_simp
  rw [h1, h2]
  have hnn : 0 ≤ ‖x₀ + y₀‖ * ‖x₀ - y₀‖ := by positivity
  linarith

/-- Strict ordering
`crossLambdaMinus x₀ y₀ * ⟪x₀, y₀⟫ < crossLambdaPlus x₀ y₀ * ⟪x₀, y₀⟫` if and only if
`x₀ ≠ y₀` and `x₀ ≠ -y₀` (when `⟪x₀, y₀⟫ ≠ 0`). -/
theorem crossLambdaMinus_mul_inner_lt_crossLambdaPlus_mul_inner_iff {x₀ y₀ : X}
    (hxy : ⟪x₀, y₀⟫ ≠ 0) :
    crossLambdaMinus x₀ y₀ * ⟪x₀, y₀⟫ < crossLambdaPlus x₀ y₀ * ⟪x₀, y₀⟫ ↔
      x₀ ≠ y₀ ∧ x₀ ≠ -y₀ := by
  rw [lt_iff_le_and_ne, and_iff_right
    (crossLambdaMinus_mul_inner_le_crossLambdaPlus_mul_inner hxy), ne_eq,
    mul_left_inj' hxy, eq_comm, ← ne_eq, crossLambdaPlus_ne_crossLambdaMinus_iff hxy]

/-- Positivity `0 < crossLambdaMinus x₀ y₀ * ⟪x₀, y₀⟫` when `⟪x₀, y₀⟫ ≠ 0`. -/
theorem crossLambdaMinus_mul_inner_pos {x₀ y₀ : X} (hxy : ⟪x₀, y₀⟫ ≠ 0) :
    0 < crossLambdaMinus x₀ y₀ * ⟪x₀, y₀⟫ := by
  have hplus : 0 < crossLambdaPlus x₀ y₀ * ⟪x₀, y₀⟫ := by
    rw [crossLambdaPlus_def]
    have h1 :
        ((‖x₀‖ ^ 2 + ‖y₀‖ ^ 2 + ‖x₀ + y₀‖ * ‖x₀ - y₀‖) / (2 * ⟪x₀, y₀⟫)) * ⟪x₀, y₀⟫ =
          (‖x₀‖ ^ 2 + ‖y₀‖ ^ 2 + ‖x₀ + y₀‖ * ‖x₀ - y₀‖) / 2 := by
      field_simp
    rw [h1]
    have hx₀ : x₀ ≠ 0 := (ne_zero_and_ne_zero_of_inner_ne_zero hxy).1
    have hpos_x : 0 < ‖x₀‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.2 hx₀)
    have hnn_y : 0 ≤ ‖y₀‖ ^ 2 := sq_nonneg _
    have hnn_prod : 0 ≤ ‖x₀ + y₀‖ * ‖x₀ - y₀‖ := by positivity
    linarith
  have hprod :
      (crossLambdaPlus x₀ y₀ * ⟪x₀, y₀⟫) * (crossLambdaMinus x₀ y₀ * ⟪x₀, y₀⟫) =
        ⟪x₀, y₀⟫ ^ 2 := by
    calc
      (crossLambdaPlus x₀ y₀ * ⟪x₀, y₀⟫) * (crossLambdaMinus x₀ y₀ * ⟪x₀, y₀⟫)
          = (crossLambdaPlus x₀ y₀ * crossLambdaMinus x₀ y₀) * ⟪x₀, y₀⟫ ^ 2 := by ring
      _ = ⟪x₀, y₀⟫ ^ 2 := by rw [crossLambdaPlus_mul_crossLambdaMinus hxy, one_mul]
  have hsq_pos : 0 < ⟪x₀, y₀⟫ ^ 2 := sq_pos_of_ne_zero hxy
  exact pos_of_mul_pos_right (hprod ▸ hsq_pos) hplus.le

end QuadraticRoots

end Papers.arxiv_2108_04382

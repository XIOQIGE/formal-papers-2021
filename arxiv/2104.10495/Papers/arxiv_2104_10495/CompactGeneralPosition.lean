module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Olga Frolkina, "Most Cantor sets in
   $\mathbb R^N$ are in general position with respect to all projections", arXiv:2104.10495,
   https://arxiv.org/abs/2104.10495, DOI: https://doi.org/10.4064/ba221106-7-11. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Topology.Hyperspace.CantorSubsets
public import Papers.arxiv_2104_10495.Defs
public import Papers.arxiv_2104_10495.GramRelations

import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
import Mathlib.Topology.Baire.CompleteMetrizable

/-!
# Residual General Position of Nonempty Compacta Under Orthogonal Projections

This module formalizes hyperspace genericity of affine general position, the Gram-relation
compactum loci $\mathcal{M}_{k; s; i_1, \dots, i_s}$ and $\mathcal{P}$, the equivalence between
$\mathcal{P}$ and general position with respect to orthogonal projections (Necessity (i)–(iv) and
Sufficiency), and the main compactum genericity theorem from Olga Frolkina, *Most Cantor sets in
$\mathbb{R}^N$ are in general position with respect to all projections* (`arXiv:2104.10495v2`,
Section 3):

1. **Affine general position in `NonemptyCompacts`** (Proposition 3.7): nonempty compact subsets in
   affine general position form a $G_\delta$ and residual subset over any real inner product space,
   and a dense subset when the space is complete, specialized to `EuclideanSpace ℝ (Fin N)` and
   `lp (fun _ : ℕ ↦ ℝ) 2`.
2. **Hyperspace loci $\mathcal{M}_{k; s; i_1, \dots, i_s}$ and $\mathcal{P}$**: closed nowhere-dense
   Gram-relation avoidance loci `Papers.arxiv_2104_10495.AdmissibleArray.compactLocus` and their
   countable intersection `Papers.arxiv_2104_10495.compactGeneralPositionLocus` in
   `NonemptyCompacts E`.
3. **Characterization of $\mathcal{P}$ via orthogonal projections**: Necessity (i)–(iv) and
   Sufficiency proving equivalence between relational independence for all admissible arrays and
   general position with respect to nonzero proper finite-dimensional subspaces.
4. **Genericity of projection general position in `NonemptyCompacts`** (Theorem 3.4):
   nonempty compacta in general position with respect to projections form a dense $G_\delta$
   (residual) subset of `NonemptyCompacts E`, specialized to `EuclideanSpace ℝ (Fin N)` and
   `lp (fun _ : ℕ ↦ ℝ) 2`.

## Main declarations (all in `namespace Papers.arxiv_2104_10495`)

- **Affine general position (`NonemptyCompacts`)**:
  `isGδ_nonemptyCompacts_isInAffineGeneralPosition`,
  `mem_residual_nonemptyCompacts_isInAffineGeneralPosition`,
  `dense_nonemptyCompacts_isInAffineGeneralPosition`,
  `isGδ_nonemptyCompacts_isInAffineGeneralPosition_euclideanSpace`,
  `dense_nonemptyCompacts_isInAffineGeneralPosition_euclideanSpace`,
  `isGδ_nonemptyCompacts_inGeneralPosition_euclideanSpace`,
  `dense_nonemptyCompacts_inGeneralPosition_euclideanSpace`,
  `dense_and_isGδ_nonemptyCompacts_isInAffineGeneralPosition_euclideanSpace`,
  `dense_and_isGδ_nonemptyCompacts_inGeneralPosition_euclideanSpace`,
  `dense_and_isGδ_nonemptyCompacts_isInAffineGeneralPosition_lp`.
- **Hyperspace loci and projection equivalence**:
  `AdmissibleArray.compactLocus`, `AdmissibleArray.compactLocus_def`,
  `AdmissibleArray.mem_compactLocus_iff`, `AdmissibleArray.isGδ_compactLocus`,
  `AdmissibleArray.dense_compactLocus`, `AdmissibleArray.mem_residual_compactLocus`,
  `compactGeneralPositionLocus`, `compactGeneralPositionLocus_def`,
  `mem_compactGeneralPositionLocus_iff`,
  `mem_compactGeneralPositionLocus_iff_isIndependentFor`,
  `isGδ_compactGeneralPositionLocus`, `mem_residual_compactGeneralPositionLocus`,
  `dense_compactGeneralPositionLocus`,
  `isIndependentFor_relationSet_iff_isInGeneralPositionFinDimProjections`,
  `isIndependentFor_relationSet_iff_isInGeneralPositionAllProjections`,
  `mem_compactGeneralPositionLocus_iff_isInGeneralPositionFinDimProjections`,
  `mem_compactGeneralPositionLocus_iff_isInGeneralPositionAllProjections`,
  `mem_compactGeneralPositionLocus_euclideanSpace_iff`,
  `mem_compactGeneralPositionLocus_lp_iff`.
- **Projection general position (`NonemptyCompacts`)**:
  `isGδ_nonemptyCompacts_isInGeneralPositionFinDimProjections`,
  `mem_residual_nonemptyCompacts_isInGeneralPositionFinDimProjections`,
  `dense_nonemptyCompacts_isInGeneralPositionFinDimProjections`,
  `mem_residual_nonemptyCompacts_isCantorSet_and_isInGeneralPositionFinDimProjections`,
  `dense_nonemptyCompacts_isCantorSet_and_isInGeneralPositionFinDimProjections`,
  `isGδ_nonemptyCompacts_isInGeneralPositionAllProjections`,
  `mem_residual_nonemptyCompacts_isInGeneralPositionAllProjections`,
  `dense_nonemptyCompacts_isInGeneralPositionAllProjections`,
  `isGδ_nonemptyCompacts_isInGeneralPositionAllProjections_euclideanSpace`,
  `dense_nonemptyCompacts_isInGeneralPositionAllProjections_euclideanSpace`,
  `mem_residual_nonemptyCompacts_isInGeneralPositionAllProjections_euclideanSpace`,
  `dense_and_isGδ_nonemptyCompacts_isInGeneralPositionAllProjections_euclideanSpace`,
  `isGδ_nonemptyCompacts_isInGeneralPositionFinDimProjections_lp`,
  `dense_nonemptyCompacts_isInGeneralPositionFinDimProjections_lp`,
  `mem_residual_nonemptyCompacts_isInGeneralPositionFinDimProjections_lp`,
  `dense_and_isGδ_nonemptyCompacts_isInGeneralPositionFinDimProjections_lp`.

## Source correspondence

- `main.tex`:
  - Theorem 3.4 (`main.tex:365–374`):
    `dense_and_isGδ_nonemptyCompacts_isInGeneralPositionAllProjections_euclideanSpace`,
    `dense_and_isGδ_nonemptyCompacts_isInGeneralPositionFinDimProjections_lp`,
    `dense_nonemptyCompacts_isInGeneralPositionFinDimProjections`,
    `isGδ_nonemptyCompacts_isInGeneralPositionFinDimProjections`.
  - Proposition 3.7 (`main.tex:435–471`):
    `dense_and_isGδ_nonemptyCompacts_isInAffineGeneralPosition_euclideanSpace`,
    `dense_and_isGδ_nonemptyCompacts_inGeneralPosition_euclideanSpace`,
    `dense_and_isGδ_nonemptyCompacts_isInAffineGeneralPosition_lp`,
    `dense_nonemptyCompacts_isInAffineGeneralPosition`,
    `isGδ_nonemptyCompacts_isInAffineGeneralPosition`.
  - Section 3.3 (`main.tex:570–824`):
    `AdmissibleArray.compactLocus`, `compactGeneralPositionLocus`,
    `isIndependentFor_relationSet_iff_isInGeneralPositionFinDimProjections`,
    `mem_compactGeneralPositionLocus_iff_isInGeneralPositionFinDimProjections`.

## Formalization Notes

- Sufficiency (`main.tex:817–819`) uses the fiber-weighted sum
  $\sum_{A \in M} ((|F(A)| - 1)/|F(A)|) \ge \sum_{j=1}^s (i_j - 1) \ge k + 1$; grouping blocks by
  distinct non-degenerate fibers yields the equivalent fiber-indexed sum
  $\sum_{F} (|F| - 1) \ge \sum_{j=1}^s (i_j - 1) \ge k + 1$, matching Necessity (iv) and
  `Papers/arxiv_2104_10495/Defs.lean`.
-/

public section

namespace Papers.arxiv_2104_10495

open AffineSubspace Filter Function Set Submodule TopologicalSpace
open scoped Pointwise

/-! ### 1. Hyperspace Genericity of Affine General Position -/

section AffineHelpers

private abbrev affineAdmissibleArray (E : Type*) [AddCommGroup E] [Module ℝ E]
    (p : {d : ℕ // 2 ≤ d ∧ (d : Cardinal) ≤ Module.rank ℝ E}) : AdmissibleArray E :=
  ⟨p.1 - 1, 1, ![p.1 + 1], isAdmissibleArray_sub_one_singleton p.2.1 p.2.2⟩

private def singletonBlockEquiv (q : ℕ) : Fin q ≃ BlockTupleIdx (![q] : Fin 1 → ℕ) where
  toFun r := ⟨0, r⟩
  invFun idx := ⟨idx.2.val, by
    have hj := idx.1; have hr := idx.2.isLt; fin_cases hj; simpa using hr⟩
  left_inv _ := rfl
  right_inv idx := by rcases idx with ⟨j, r⟩; fin_cases j; rfl

private lemma span_blockDiffVec_singleton_eq_vectorSpan {E : Type*} [AddCommGroup E] [Module ℝ E]
    {q : ℕ} (hq : 1 ≤ q) {hi : ∀ j : Fin 1, 2 ≤ (![q] : Fin 1 → ℕ) j}
    (B : BlockTupleIdx (![q] : Fin 1 → ℕ) → E) :
    Submodule.span ℝ (Set.range (blockDiffVec hi B)) =
      vectorSpan ℝ (Set.range (B ∘ singletonBlockEquiv q)) := by
  have hrange : Set.range (blockDiffVec hi B) = pointDiffSet (B ∘ singletonBlockEquiv q) := by
    rw [range_blockDiffVec_eq_iUnion_pointDiffSet]
    ext v; simp only [Set.mem_iUnion]
    exact ⟨fun ⟨j, hv⟩ ↦ by fin_cases j; exact hv, fun hv ↦ ⟨0, hv⟩⟩
  rw [hrange, span_pointDiffSet_eq_vectorSpan hq]

private lemma isInAffineGeneralPosition_iff_forall_isIndependentTuple
    {E : Type*} [AddCommGroup E] [Module ℝ E] (M : Set E) :
    IsInAffineGeneralPosition M ↔
      ∀ p : {d : ℕ // 2 ≤ d ∧ (d : Cardinal) ≤ Module.rank ℝ E},
        Descriptive.IsIndependentTuple (affineAdmissibleArray E p).relationSet M := by
  rw [isInAffineGeneralPosition_iff]
  constructor
  · intro hM p
    rw [Descriptive.isIndependentTuple_iff]
    intro B hB_sub hB_inj hB_rel
    let A : Fin (p.1 + 1) → E := B ∘ singletonBlockEquiv (p.1 + 1)
    have hA_aff : AffineIndependent ℝ A := hM p.1 p.2.2 A
      (fun _ ↦ hB_sub (Set.mem_range_self _)) (hB_inj.comp (singletonBlockEquiv _).injective)
    have hle : Module.finrank ℝ (vectorSpan ℝ (Set.range A)) ≤ p.1 - 1 := by
      have hmem := AdmissibleArray.mem_relationSet_iff.mp hB_rel
      rwa [span_blockDiffVec_singleton_eq_vectorSpan (Nat.le_add_left 1 p.1)] at hmem
    exact (finrank_vectorSpan_le_iff_not_affineIndependent ℝ A
      (by have := p.2.1; rw [Fintype.card_fin]; omega)).mp hle hA_aff
  · intro hInd d hd_rank A hA_mem hA_inj
    rcases Nat.lt_trichotomy d 1 with hd0 | rfl | hd2
    · obtain rfl : d = 0 := by omega
      have : Subsingleton (Fin (0 + 1)) := inferInstanceAs (Subsingleton (Fin 1))
      exact affineIndependent_of_subsingleton ℝ A
    · rw [affineIndependent_iff_linearIndependent_vsub ℝ A 0]
      have : Unique {i : Fin 2 // i ≠ 0} := ⟨⟨⟨1, by decide⟩⟩, fun ⟨i, hi⟩ ↦ Subtype.ext
        (by fin_cases i <;> [exact absurd rfl hi; rfl])⟩
      rw [linearIndependent_unique_iff]
      exact sub_ne_zero.mpr (hA_inj.ne (default : {i : Fin 2 // i ≠ 0}).2)
    · by_contra hnot
      let p : {d : ℕ // 2 ≤ d ∧ (d : Cardinal) ≤ Module.rank ℝ E} := ⟨d, hd2, hd_rank⟩
      let B : BlockTupleIdx (affineAdmissibleArray E p).i → E :=
        A ∘ (singletonBlockEquiv (d + 1)).symm
      have hle : Module.finrank ℝ (vectorSpan ℝ (Set.range A)) ≤ d - 1 :=
        (finrank_vectorSpan_le_iff_not_affineIndependent ℝ A
          (by rw [Fintype.card_fin]; omega)).mpr hnot
      have hcomp : B ∘ singletonBlockEquiv (d + 1) = A := by ext r; simp [B]
      have hB_rel : B ∈ (affineAdmissibleArray E p).relationSet := by
        rw [AdmissibleArray.mem_relationSet_iff,
          span_blockDiffVec_singleton_eq_vectorSpan (Nat.le_add_left 1 d), hcomp]
        exact hle
      exact (Descriptive.isIndependentTuple_iff.mp (hInd p)) B
        (by rintro _ ⟨_, rfl⟩; exact hA_mem _)
        (hA_inj.comp (singletonBlockEquiv (d + 1)).symm.injective) hB_rel

end AffineHelpers

section AffineInnerProduct

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private lemma nonemptyCompacts_isInAffineGeneralPosition_eq_iInter :
    {K : NonemptyCompacts E | IsInAffineGeneralPosition (K : Set E)} =
      ⋂ p : {d : ℕ // 2 ≤ d ∧ (d : Cardinal) ≤ Module.rank ℝ E},
        {K : NonemptyCompacts E |
          Descriptive.IsIndependentTuple (affineAdmissibleArray E p).relationSet (K : Set E)} := by
  ext K; simp only [Set.mem_iInter, Set.mem_ofPred_eq]
  exact isInAffineGeneralPosition_iff_forall_isIndependentTuple (K : Set E)

/-- Over any real inner product space `E`, nonempty compact subsets in affine general position form
a $G_\delta$ subset of `NonemptyCompacts E`. -/
theorem isGδ_nonemptyCompacts_isInAffineGeneralPosition :
    IsGδ {K : NonemptyCompacts E | IsInAffineGeneralPosition (K : Set E)} := by
  rw [nonemptyCompacts_isInAffineGeneralPosition_eq_iInter]
  exact IsGδ.iInter fun p ↦
    NonemptyCompacts.isGδ_setOf_isIndependentTuple_of_isClosed
      (affineAdmissibleArray E p).isClosed_relationSet

/-- Over any real inner product space `E`, nonempty compact subsets in affine general position form
a residual subset of `NonemptyCompacts E`. -/
theorem mem_residual_nonemptyCompacts_isInAffineGeneralPosition :
    {K : NonemptyCompacts E | IsInAffineGeneralPosition (K : Set E)} ∈
      residual (NonemptyCompacts E) := by
  rw [nonemptyCompacts_isInAffineGeneralPosition_eq_iInter]
  exact countable_iInter_mem.mpr fun p ↦
    NonemptyCompacts.mem_residual_setOf_isIndependentTuple_of_isNowhereDense
      (affineAdmissibleArray E p).isClosed_relationSet
      (affineAdmissibleArray E p).isNowhereDense_relationSet

end AffineInnerProduct

section AffineComplete

/-- Over any complete real inner product space `E`, nonempty compact subsets in affine general
position form a dense subset of `NonemptyCompacts E`. -/
theorem dense_nonemptyCompacts_isInAffineGeneralPosition
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E] :
    Dense {K : NonemptyCompacts E | IsInAffineGeneralPosition (K : Set E)} :=
  dense_of_mem_residual mem_residual_nonemptyCompacts_isInAffineGeneralPosition

/-- For any `N : ℕ`, nonempty compact subsets of `EuclideanSpace ℝ (Fin N)` in affine general
position form a $G_\delta$ subset. -/
theorem isGδ_nonemptyCompacts_isInAffineGeneralPosition_euclideanSpace {N : ℕ} :
    IsGδ {K : NonemptyCompacts (EuclideanSpace ℝ (Fin N)) |
      IsInAffineGeneralPosition (K : Set (EuclideanSpace ℝ (Fin N)))} :=
  isGδ_nonemptyCompacts_isInAffineGeneralPosition

/-- For any `N : ℕ`, nonempty compact subsets of `EuclideanSpace ℝ (Fin N)` in affine general
position form a dense subset. -/
theorem dense_nonemptyCompacts_isInAffineGeneralPosition_euclideanSpace {N : ℕ} :
    Dense {K : NonemptyCompacts (EuclideanSpace ℝ (Fin N)) |
      IsInAffineGeneralPosition (K : Set (EuclideanSpace ℝ (Fin N)))} :=
  dense_nonemptyCompacts_isInAffineGeneralPosition

/-- For any `N : ℕ`, nonempty compact subsets `K` of `EuclideanSpace ℝ (Fin N)` satisfying
`EuclideanSpace.InGeneralPosition ((↑) : ↥(K : Set _) → _)` form a $G_\delta$ subset. -/
theorem isGδ_nonemptyCompacts_inGeneralPosition_euclideanSpace {N : ℕ} :
    IsGδ {K : NonemptyCompacts (EuclideanSpace ℝ (Fin N)) |
      EuclideanSpace.InGeneralPosition
        ((↑) : ↥(K : Set (EuclideanSpace ℝ (Fin N))) → EuclideanSpace ℝ (Fin N))} := by
  simp_rw [← isInAffineGeneralPosition_euclideanSpace_iff_inGeneralPosition]
  exact isGδ_nonemptyCompacts_isInAffineGeneralPosition

/-- For any `N : ℕ`, nonempty compact subsets `K` of `EuclideanSpace ℝ (Fin N)` satisfying
`EuclideanSpace.InGeneralPosition ((↑) : ↥(K : Set _) → _)` form a dense subset. -/
theorem dense_nonemptyCompacts_inGeneralPosition_euclideanSpace {N : ℕ} :
    Dense {K : NonemptyCompacts (EuclideanSpace ℝ (Fin N)) |
      EuclideanSpace.InGeneralPosition
        ((↑) : ↥(K : Set (EuclideanSpace ℝ (Fin N))) → EuclideanSpace ℝ (Fin N))} := by
  simp_rw [← isInAffineGeneralPosition_euclideanSpace_iff_inGeneralPosition]
  exact dense_nonemptyCompacts_isInAffineGeneralPosition

/-- For any integer `N ≥ 2`, nonempty compact subsets of `EuclideanSpace ℝ (Fin N)` in affine
general position form a dense $G_\delta$ subset of `NonemptyCompacts (EuclideanSpace ℝ (Fin N))`. -/
theorem dense_and_isGδ_nonemptyCompacts_isInAffineGeneralPosition_euclideanSpace
    {N : ℕ} (hN : 2 ≤ N) :
    Dense {K : NonemptyCompacts (EuclideanSpace ℝ (Fin N)) |
      IsInAffineGeneralPosition (K : Set (EuclideanSpace ℝ (Fin N)))} ∧
    IsGδ {K : NonemptyCompacts (EuclideanSpace ℝ (Fin N)) |
      IsInAffineGeneralPosition (K : Set (EuclideanSpace ℝ (Fin N)))} := by
  have : PerfectSpace (EuclideanSpace ℝ (Fin N)) :=
    perfectSpace_euclideanSpace_of_one_le (Nat.one_le_of_lt hN)
  have hd := NonemptyCompacts.dense_setOf_isCantorSet_and_isIndependentFor
    (X := EuclideanSpace ℝ (Fin N))
    (R := fun p : {d : ℕ // 2 ≤ d ∧
        (d : Cardinal) ≤ Module.rank ℝ (EuclideanSpace ℝ (Fin N))} ↦
      (affineAdmissibleArray (EuclideanSpace ℝ (Fin N)) p).relationSet)
    (fun _ ↦ inferInstance) fun p ↦
      (affineAdmissibleArray (EuclideanSpace ℝ (Fin N)) p).isNowhereDense_relationSet.isMeagre
  refine ⟨Dense.mono (fun K hK ↦ ?_) hd, isGδ_nonemptyCompacts_isInAffineGeneralPosition⟩
  exact (isInAffineGeneralPosition_iff_forall_isIndependentTuple _).mpr
    (Descriptive.isIndependentFor_iff_forall_isIndependentTuple.mp hK.2)

/-- For any integer `N ≥ 2`, nonempty compact subsets `K` of `EuclideanSpace ℝ (Fin N)` satisfying
`EuclideanSpace.InGeneralPosition ((↑) : ↥(K : Set _) → _)` form a dense $G_\delta$ subset. -/
theorem dense_and_isGδ_nonemptyCompacts_inGeneralPosition_euclideanSpace
    {N : ℕ} (hN : 2 ≤ N) :
    Dense {K : NonemptyCompacts (EuclideanSpace ℝ (Fin N)) |
      EuclideanSpace.InGeneralPosition
        ((↑) : ↥(K : Set (EuclideanSpace ℝ (Fin N))) → EuclideanSpace ℝ (Fin N))} ∧
    IsGδ {K : NonemptyCompacts (EuclideanSpace ℝ (Fin N)) |
      EuclideanSpace.InGeneralPosition
        ((↑) : ↥(K : Set (EuclideanSpace ℝ (Fin N))) → EuclideanSpace ℝ (Fin N))} := by
  simp_rw [← isInAffineGeneralPosition_euclideanSpace_iff_inGeneralPosition]
  exact dense_and_isGδ_nonemptyCompacts_isInAffineGeneralPosition_euclideanSpace hN

/-- Nonempty compact subsets of `lp (fun _ : ℕ ↦ ℝ) 2` in affine general position form a dense
$G_\delta$ subset of `NonemptyCompacts (lp (fun _ : ℕ ↦ ℝ) 2)`. -/
theorem dense_and_isGδ_nonemptyCompacts_isInAffineGeneralPosition_lp :
    Dense {K : NonemptyCompacts (lp (fun _ : ℕ ↦ ℝ) 2) |
      IsInAffineGeneralPosition (K : Set (lp (fun _ : ℕ ↦ ℝ) 2))} ∧
    IsGδ {K : NonemptyCompacts (lp (fun _ : ℕ ↦ ℝ) 2) |
      IsInAffineGeneralPosition (K : Set (lp (fun _ : ℕ ↦ ℝ) 2))} :=
  ⟨dense_nonemptyCompacts_isInAffineGeneralPosition,
    isGδ_nonemptyCompacts_isInAffineGeneralPosition⟩

end AffineComplete

/-! ### 2. Hyperspace Loci $\mathcal{M}_{k; s; i_1, \dots, i_s}$ and $\mathcal{P}$ -/

namespace AdmissibleArray

section CompactLocus

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The hyperspace locus $\mathcal{M}_{k; s; i_1, \dots, i_s}$ of nonempty compact subsets avoiding
`arr.relationSet` on injective tuples. -/
@[expose] def compactLocus (arr : AdmissibleArray E) : Set (NonemptyCompacts E) :=
  {K : NonemptyCompacts E | Descriptive.IsIndependentTuple arr.relationSet (K : Set E)}

/-- Definitional unfolding of `AdmissibleArray.compactLocus`. -/
lemma compactLocus_def (arr : AdmissibleArray E) :
    arr.compactLocus =
      {K : NonemptyCompacts E | Descriptive.IsIndependentTuple arr.relationSet (K : Set E)} := rfl

/-- Membership characterization for `AdmissibleArray.compactLocus`. -/
@[simp, grind =]
theorem mem_compactLocus_iff {arr : AdmissibleArray E} {K : NonemptyCompacts E} :
    K ∈ arr.compactLocus ↔ Descriptive.IsIndependentTuple arr.relationSet (K : Set E) := Iff.rfl

/-- For every admissible array `arr`, `arr.compactLocus` is $G_\delta$ in `NonemptyCompacts E`. -/
theorem isGδ_compactLocus (arr : AdmissibleArray E) : IsGδ arr.compactLocus :=
  NonemptyCompacts.isGδ_setOf_isIndependentTuple_of_isClosed arr.isClosed_relationSet

/-- For every admissible array `arr`, `arr.compactLocus` is dense in `NonemptyCompacts E`. -/
theorem dense_compactLocus (arr : AdmissibleArray E) : Dense arr.compactLocus :=
  NonemptyCompacts.dense_setOf_isIndependentTuple_of_isNowhereDense
    arr.isClosed_relationSet arr.isNowhereDense_relationSet

/-- For every admissible array `arr`, `arr.compactLocus` is residual in `NonemptyCompacts E`. -/
theorem mem_residual_compactLocus (arr : AdmissibleArray E) :
    arr.compactLocus ∈ residual (NonemptyCompacts E) :=
  NonemptyCompacts.mem_residual_setOf_isIndependentTuple_of_isNowhereDense
    arr.isClosed_relationSet arr.isNowhereDense_relationSet

end CompactLocus

end AdmissibleArray

section GlobalCompactLocus

variable (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The global compactum locus $\mathcal{P} = \bigcap \mathcal{M}_{k; s; i_1, \dots, i_s}$ in
`NonemptyCompacts E`, intersecting `arr.compactLocus` over all admissible arrays `arr`. -/
@[expose] def compactGeneralPositionLocus : Set (NonemptyCompacts E) :=
  ⋂ arr : AdmissibleArray E, arr.compactLocus

/-- Definitional unfolding of `compactGeneralPositionLocus`. -/
lemma compactGeneralPositionLocus_def :
    compactGeneralPositionLocus E = ⋂ arr : AdmissibleArray E, arr.compactLocus := rfl

end GlobalCompactLocus

section GlobalCompactLocusAPI

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Membership characterization for `compactGeneralPositionLocus`. -/
@[simp, grind =]
theorem mem_compactGeneralPositionLocus_iff {K : NonemptyCompacts E} :
    K ∈ compactGeneralPositionLocus E ↔ ∀ arr : AdmissibleArray E, K ∈ arr.compactLocus :=
  Set.mem_iInter

/-- A nonempty compactum `K` lies in `compactGeneralPositionLocus E` if and only if `(K : Set E)`
is relationally independent for `AdmissibleArray.relationSet`. -/
theorem mem_compactGeneralPositionLocus_iff_isIndependentFor {K : NonemptyCompacts E} :
    K ∈ compactGeneralPositionLocus E ↔
      Descriptive.IsIndependentFor AdmissibleArray.relationSet (K : Set E) := by
  rw [mem_compactGeneralPositionLocus_iff,
    Descriptive.isIndependentFor_iff_forall_isIndependentTuple]
  simp only [AdmissibleArray.mem_compactLocus_iff]

/-- Over any real inner product space `E`, `compactGeneralPositionLocus E` is $G_\delta$. -/
theorem isGδ_compactGeneralPositionLocus : IsGδ (compactGeneralPositionLocus E) :=
  IsGδ.iInter fun arr ↦ arr.isGδ_compactLocus

/-- Over any real inner product space `E`, `compactGeneralPositionLocus E` is residual. -/
theorem mem_residual_compactGeneralPositionLocus :
    compactGeneralPositionLocus E ∈ residual (NonemptyCompacts E) := by
  rw [compactGeneralPositionLocus_def]
  exact countable_iInter_mem.mpr fun arr ↦ arr.mem_residual_compactLocus

end GlobalCompactLocusAPI

/-- Over any complete real inner product space `E`, `compactGeneralPositionLocus E` is dense. -/
theorem dense_compactGeneralPositionLocus
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E] :
    Dense (compactGeneralPositionLocus E) :=
  dense_of_mem_residual mem_residual_compactGeneralPositionLocus

/-! ### 3. Equivalence Between $\mathcal{P}$ and General Position Under Projections -/

section ProjectionCharacterization

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private lemma finrank_pos_and_lt_rank_of_ne_bot_ne_top {H : Submodule ℝ E}
    (hbot : H ≠ ⊥) (htop : H ≠ ⊤) [FiniteDimensional ℝ H] :
    0 < Module.finrank ℝ H ∧ (Module.finrank ℝ H : Cardinal) < Module.rank ℝ E := by
  have : Nontrivial H := Submodule.nontrivial_iff_ne_bot.mpr hbot
  have hle : (Module.finrank ℝ H : Cardinal) ≤ Module.rank ℝ E :=
    (Module.finrank_eq_rank ℝ H).trans_le H.rank_le
  refine ⟨Module.finrank_pos, lt_of_le_of_ne hle fun heq ↦ htop ?_⟩
  have hlt_aleph0 : Module.rank ℝ E < Cardinal.aleph0 := heq ▸ Cardinal.natCast_lt_aleph0
  have : FiniteDimensional ℝ E := Module.rank_lt_aleph0_iff.mp hlt_aleph0
  exact Submodule.eq_top_of_finrank_eq <| Nat.cast_injective (R := Cardinal) <|
    heq.trans (Module.finrank_eq_rank ℝ E).symm

private lemma sub_mem_of_mem_nondegenerateProjectionFibers {H : Submodule ℝ E}
    [H.HasOrthogonalProjection] {M F : Set E} (hF : F ∈ nondegenerateProjectionFibers H M)
    {x y : E} (hx : x ∈ F) (hy : y ∈ F) : x ∈ M ∧ x - y ∈ H := by
  obtain ⟨⟨A₀, -, rfl⟩, -⟩ := (mem_nondegenerateProjectionFibers_iff H).mp hF
  obtain ⟨hxM, hxH⟩ := (mem_projectionFiber_iff_sub_mem H).mp hx
  obtain ⟨-, hyH⟩ := (mem_projectionFiber_iff_sub_mem H).mp hy
  exact ⟨hxM, by simpa [sub_sub_sub_cancel_right] using H.sub_mem hxH hyH⟩

private lemma mem_relationSet_of_block_fibers {M : Set E} {H : Submodule ℝ E}
    [FiniteDimensional ℝ H] {arr : AdmissibleArray E} (hk : Module.finrank ℝ H ≤ arr.k)
    {F : Fin arr.s → Set E} (hF : ∀ j, F j ∈ nondegenerateProjectionFibers H M)
    {A : BlockTupleIdx arr.i → E} (hA : ∀ idx, A idx ∈ F idx.1) :
    Set.range A ⊆ M ∧ A ∈ arr.relationSet := by
  refine ⟨fun _ ⟨idx, h⟩ ↦ h ▸ (sub_mem_of_mem_nondegenerateProjectionFibers (hF idx.1)
    (hA idx) (hA idx)).1, ?_⟩
  rw [arr.relationSet_def]
  refine mem_gramRelationSet_of_range_subset_submodule H hk fun d ↦ ?_
  rw [blockDiffVec_apply]
  exact (sub_mem_of_mem_nondegenerateProjectionFibers (hF d.1)
    (hA ⟨d.1, ⟨d.2.val + 1, by have := arr.two_le_i d.1; omega⟩⟩)
    (hA ⟨d.1, ⟨0, by have := arr.two_le_i d.1; omega⟩⟩)).2

private lemma finite_nondegenerateProjectionFibers_of_isIndependentFor {M : Set E}
    (hInd : Descriptive.IsIndependentFor AdmissibleArray.relationSet M)
    {H : Submodule ℝ E} (hbot : H ≠ ⊥) (htop : H ≠ ⊤) [FiniteDimensional ℝ H] :
    (nondegenerateProjectionFibers H M).Finite := by
  obtain ⟨hκ_pos, hκ_lt⟩ := finrank_pos_and_lt_rank_of_ne_bot_ne_top hbot htop
  let κ := Module.finrank ℝ H
  by_contra hInf
  rw [Set.not_finite] at hInf
  let embNat := hInf.natEmbedding
  let F_fam : Fin (κ + 1) → ↥(nondegenerateProjectionFibers H M) := fun j ↦ embNat j.val
  have hF_inj : Function.Injective F_fam := fun j₁ j₂ hj ↦ Fin.ext (embNat.injective hj)
  choose x₀ hx₀ x₁ hx₁ hne using fun j : Fin (κ + 1) ↦
    ((mem_nondegenerateProjectionFibers_iff H).mp (F_fam j).2).2
  let arr : AdmissibleArray E :=
    ⟨κ, κ + 1, fun _ ↦ 2, isAdmissibleArray_of_card_blocks hκ_pos hκ_lt (fun _ ↦ le_rfl)⟩
  let A : BlockTupleIdx arr.i → E := fun idx ↦ if idx.2.val = 0 then x₀ idx.1 else x₁ idx.1
  have hA_mem_F : ∀ idx : BlockTupleIdx arr.i, A idx ∈ (F_fam idx.1).1 := fun idx ↦ by
    dsimp [A]; split_ifs <;> [exact hx₀ idx.1; exact hx₁ idx.1]
  obtain ⟨hA_range, hA_rel⟩ := mem_relationSet_of_block_fibers (H := H) (arr := arr)
    (F := fun j ↦ (F_fam j).1) le_rfl (fun j ↦ (F_fam j).2) hA_mem_F
  have hA_inj : Function.Injective A := by
    rintro ⟨j₁, r₁⟩ ⟨j₂, r₂⟩ heq
    obtain rfl : j₁ = j₂ := by
      by_contra hj_ne
      have hdisj := pairwiseDisjoint_nondegenerateProjectionFibers H M (F_fam j₁).2 (F_fam j₂).2
        fun hval ↦ hj_ne (hF_inj (Subtype.ext hval))
      exact Set.disjoint_left.mp hdisj (hA_mem_F ⟨j₁, r₁⟩) (heq ▸ hA_mem_F ⟨j₂, r₂⟩)
    obtain rfl : r₁ = r₂ := by
      fin_cases r₁ <;> fin_cases r₂
      · rfl
      · exact absurd (by simpa [A] using heq) (hne j₁)
      · exact absurd (by simpa [A] using heq.symm) (hne j₁)
      · rfl
    rfl
  exact (Descriptive.isIndependentFor_iff.mp hInd) arr A hA_range hA_inj hA_rel

private lemma finite_and_ncard_le_of_isIndependentFor {M : Set E}
    (hInd : Descriptive.IsIndependentFor AdmissibleArray.relationSet M)
    {H : Submodule ℝ E} (hbot : H ≠ ⊥) (htop : H ≠ ⊤) [FiniteDimensional ℝ H]
    {F : Set E} (hF : F ∈ nondegenerateProjectionFibers H M) :
    F.Finite ∧ F.ncard ≤ Module.finrank ℝ H + 1 := by
  obtain ⟨hκ_pos, hκ_lt⟩ := finrank_pos_and_lt_rank_of_ne_bot_ne_top hbot htop
  let κ := Module.finrank ℝ H
  have hno_inj : ∀ f : Fin (κ + 2) → E, Set.range f ⊆ F → ¬ Function.Injective f := by
    intro f hf_sub hf_inj
    let arr : AdmissibleArray E := ⟨κ, 1, ![κ + 2], isAdmissibleArray_singleton hκ_pos hκ_lt⟩
    let A : BlockTupleIdx arr.i → E := fun idx ↦ f ⟨idx.2.val, by
      have hj := idx.1; have hr := idx.2.isLt; fin_cases hj; simpa [arr] using hr⟩
    obtain ⟨hA_range, hA_rel⟩ := mem_relationSet_of_block_fibers (H := H) (arr := arr)
      (F := fun _ ↦ F) le_rfl (fun _ ↦ hF) (fun _ ↦ hf_sub (Set.mem_range_self _))
    have hA_inj : Function.Injective A := by
      rintro ⟨j₁, r₁⟩ ⟨j₂, r₂⟩ heq; fin_cases j₁; fin_cases j₂
      exact Sigma.ext rfl (heq_of_eq (Fin.ext (Fin.mk.inj (hf_inj heq))))
    exact (Descriptive.isIndependentFor_iff.mp hInd) arr A hA_range hA_inj hA_rel
  have hF_fin : F.Finite := by
    by_contra hFinf; rw [Set.not_finite] at hFinf
    let emb := hFinf.natEmbedding
    exact hno_inj (fun r ↦ (emb r.val).1) (by rintro _ ⟨r, rfl⟩; exact (emb r.val).2)
      fun r₁ r₂ hr ↦ Fin.ext (emb.injective (Subtype.ext hr))
  refine ⟨hF_fin, ?_⟩
  by_contra hgt
  let _ : Fintype ↥F := hF_fin.fintype
  have hcard : κ + 2 ≤ Fintype.card ↥F := by rw [Set.fintypeCard_eq_ncard]; omega
  let e := (Fintype.equivFin ↥F).symm
  exact hno_inj (fun r ↦ (e ⟨r.val, lt_of_lt_of_le r.isLt hcard⟩).1)
    (by rintro _ ⟨_, rfl⟩; exact (e _).2)
    fun r₁ r₂ hr ↦ Fin.ext (Fin.mk.inj (e.injective (Subtype.ext hr)))

private lemma affineIndependent_of_isIndependentFor {M : Set E}
    (hInd : Descriptive.IsIndependentFor AdmissibleArray.relationSet M)
    {H : Submodule ℝ E} (hbot : H ≠ ⊥) (htop : H ≠ ⊤) [FiniteDimensional ℝ H]
    {F : Set E} (hF : F ∈ nondegenerateProjectionFibers H M) :
    AffineIndependent ℝ ((↑) : F → E) := by
  obtain ⟨hF_fin, -⟩ := finite_and_ncard_le_of_isIndependentFor hInd hbot htop hF
  have hF_nt : F.Nontrivial := ((mem_nondegenerateProjectionFibers_iff H).mp hF).2
  have h2_le : 2 ≤ F.ncard := Set.one_lt_ncard_iff_nontrivial_and_finite.mpr ⟨hF_nt, hF_fin⟩
  by_contra hnot
  let H' : Submodule ℝ E := vectorSpan ℝ F
  have hH'_le : H' ≤ H := by
    rw [show H' = Submodule.span ℝ (F -ᵥ F) from vectorSpan_def ℝ F, Submodule.span_le]
    rintro _ ⟨x, hx, y, hy, rfl⟩
    exact (sub_mem_of_mem_nondegenerateProjectionFibers hF hx hy).2
  have : FiniteDimensional ℝ H' := Submodule.finiteDimensional_of_le hH'_le
  have hH'_bot : H' ≠ ⊥ := by
    obtain ⟨x, hx, y, hy, hxy⟩ := hF_nt
    intro hbot'
    have hmem : x - y ∈ H' := vsub_mem_vectorSpan ℝ hx hy
    rw [hbot', Submodule.mem_bot] at hmem
    exact sub_ne_zero.mpr hxy hmem
  have hH'_top : H' ≠ ⊤ := fun htop' ↦ htop (top_unique (htop' ▸ hH'_le))
  obtain ⟨A₀, hA₀F⟩ := hF_nt.nonempty
  let F' : Set E := projectionFiber H' M A₀
  have hFF' : F ⊆ F' := fun x hx ↦ (mem_projectionFiber_iff_sub_mem H').mpr
    ⟨(sub_mem_of_mem_nondegenerateProjectionFibers hF hx hx).1, vsub_mem_vectorSpan ℝ hx hA₀F⟩
  have hF'_mem : F' ∈ nondegenerateProjectionFibers H' M :=
    (mem_nondegenerateProjectionFibers_iff H').mpr
      ⟨⟨A₀, (sub_mem_of_mem_nondegenerateProjectionFibers hF hA₀F hA₀F).1, rfl⟩, hF_nt.mono hFF'⟩
  obtain ⟨hF'_fin, hF'_le⟩ :=
    finite_and_ncard_le_of_isIndependentFor hInd hH'_bot hH'_top hF'_mem
  have hncard_le : F.ncard ≤ Module.finrank ℝ H' + 1 :=
    (Set.ncard_le_ncard hFF' hF'_fin).trans hF'_le
  let _ : Fintype ↥F := hF_fin.fintype
  have hcard : Fintype.card ↥F = (F.ncard - 2) + 1 + 1 := by rw [Set.fintypeCard_eq_ncard]; omega
  have hfin_le : Module.finrank ℝ H' ≤ F.ncard - 2 := by
    have h := (finrank_vectorSpan_le_iff_not_affineIndependent ℝ ((↑) : F → E) hcard).mpr hnot
    rwa [Subtype.range_coe] at h
  omega

private lemma finsum_ncard_sub_one_le_of_isIndependentFor {M : Set E}
    (hInd : Descriptive.IsIndependentFor AdmissibleArray.relationSet M)
    {H : Submodule ℝ E} (hbot : H ≠ ⊥) (htop : H ≠ ⊤) [FiniteDimensional ℝ H] :
    ∑ᶠ F ∈ nondegenerateProjectionFibers H M, (F.ncard - 1) ≤ Module.finrank ℝ H := by
  obtain ⟨hκ_pos, hκ_lt⟩ := finrank_pos_and_lt_rank_of_ne_bot_ne_top hbot htop
  let κ := Module.finrank ℝ H
  have hFib_fin := finite_nondegenerateProjectionFibers_of_isIndependentFor hInd hbot htop (H := H)
  let S : Finset (Set E) := hFib_fin.toFinset
  rw [finsum_mem_eq_finite_toFinset_sum _ hFib_fin]
  by_contra hnot
  change ¬ ∑ F ∈ S, (F.ncard - 1) ≤ κ at hnot
  have hsum_ge : κ + 1 ≤ ∑ F ∈ S, (F.ncard - 1) := by omega
  let s : ℕ := S.card
  let eS : Fin s ≃ ↥S := S.equivFin.symm
  have hs_pos : 1 ≤ s := by
    by_contra hs0
    have hs_eq : S = ∅ := Finset.card_eq_zero.mp (by dsimp [s] at hs0; omega)
    rw [hs_eq, Finset.sum_empty] at hsum_ge; omega
  have hF_mem : ∀ j : Fin s, (eS j).1 ∈ nondegenerateProjectionFibers H M :=
    fun j ↦ hFib_fin.mem_toFinset.mp (eS j).2
  have hF_fin : ∀ j : Fin s, (eS j).1.Finite :=
    fun j ↦ (finite_and_ncard_le_of_isIndependentFor hInd hbot htop (hF_mem j)).1
  let φ : Fin s → ℕ := fun j ↦ (eS j).1.ncard
  have hφ_two : ∀ j : Fin s, 2 ≤ φ j := fun j ↦
    Set.one_lt_ncard_iff_nontrivial_and_finite.mpr
      ⟨((mem_nondegenerateProjectionFibers_iff H).mp (hF_mem j)).2, hF_fin j⟩
  have hφ_sum : κ + 1 ≤ ∑ j : Fin s, (φ j - 1) := by
    have heq : (∑ j : Fin s, (φ j - 1)) = ∑ x : ↥S, (x.1.ncard - 1) :=
      Fintype.sum_equiv eS (fun j ↦ φ j - 1) (fun x ↦ x.1.ncard - 1) fun _ ↦ rfl
    rwa [heq, Finset.sum_coe_sort S (fun F ↦ F.ncard - 1)]
  let arr : AdmissibleArray E := ⟨κ, s, φ, ⟨hκ_pos, hκ_lt, hs_pos, hφ_two, hφ_sum⟩⟩
  have hequiv : ∀ j : Fin s, Nonempty (Fin (φ j) ≃ ↥(eS j).1) := fun j ↦ by
    let _ : Fintype ↥(eS j).1 := (hF_fin j).fintype
    exact ⟨((Fintype.equivFin ↥(eS j).1).trans
      (finCongr (Set.fintypeCard_eq_ncard (eS j).1))).symm⟩
  let ptEquiv : ∀ j : Fin s, Fin (φ j) ≃ ↥(eS j).1 := fun j ↦ Classical.choice (hequiv j)
  let A : BlockTupleIdx arr.i → E := fun idx ↦ (ptEquiv idx.1 idx.2).1
  have hA_mem_F : ∀ idx : BlockTupleIdx arr.i, A idx ∈ (eS idx.1).1 :=
    fun idx ↦ (ptEquiv idx.1 idx.2).2
  obtain ⟨hA_range, hA_rel⟩ := mem_relationSet_of_block_fibers (H := H) (arr := arr)
    (F := fun j ↦ (eS j).1) le_rfl hF_mem hA_mem_F
  have hA_inj : Function.Injective A := by
    rintro ⟨j₁, r₁⟩ ⟨j₂, r₂⟩ heq
    obtain rfl : j₁ = j₂ := by
      by_contra hj_ne
      have hdisj := pairwiseDisjoint_nondegenerateProjectionFibers H M (hF_mem j₁) (hF_mem j₂)
        fun hval ↦ hj_ne (eS.injective (Subtype.ext hval))
      exact Set.disjoint_left.mp hdisj (hA_mem_F ⟨j₁, r₁⟩) (heq ▸ hA_mem_F ⟨j₂, r₂⟩)
    obtain rfl : r₁ = r₂ := (ptEquiv j₁).injective (Subtype.ext heq)
    rfl
  exact (Descriptive.isIndependentFor_iff.mp hInd) arr A hA_range hA_inj hA_rel

private lemma isIndependentFor_of_isInGeneralPositionFinDimProjections {M : Set E}
    (hGP : IsInGeneralPositionFinDimProjections M) :
    Descriptive.IsIndependentFor AdmissibleArray.relationSet M := by
  rw [Descriptive.isIndependentFor_iff]
  intro arr A hA_range hA_inj hA_rel
  let H : Submodule ℝ E := Submodule.span ℝ (Set.range (blockDiffVec arr.two_le_i A))
  have : FiniteDimensional ℝ H := finiteDimensional_span_blockDiffVec arr.two_le_i A
  have hH_finrank : Module.finrank ℝ H ≤ arr.k := AdmissibleArray.mem_relationSet_iff.mp hA_rel
  have hH_bot : H ≠ ⊥ := by
    let j₀ : Fin arr.s := ⟨0, arr.one_le_s⟩
    have hj₀ := arr.two_le_i j₀
    let d₀ : BlockDiffIdx arr.i := ⟨j₀, ⟨0, by omega⟩⟩
    intro hbot
    have hmem : blockDiffVec arr.two_le_i A d₀ ∈ H :=
      Submodule.subset_span (Set.mem_range_self d₀)
    rw [hbot, Submodule.mem_bot, blockDiffVec_apply] at hmem
    have hidx_ne : (⟨j₀, ⟨1, by omega⟩⟩ : BlockTupleIdx arr.i) ≠ ⟨j₀, ⟨0, by omega⟩⟩ :=
      fun h ↦ by simpa using congr_arg (fun x : BlockTupleIdx arr.i ↦ x.2.val) h
    exact sub_ne_zero.mpr (hA_inj.ne hidx_ne) hmem
  have hH_top : H ≠ ⊤ := fun htop ↦ not_lt_of_ge (Nat.cast_le.mpr hH_finrank) <| by
    have hrank_eq : Module.rank ℝ E = (Module.finrank ℝ H : Cardinal) := by
      calc Module.rank ℝ E = Module.rank ℝ (⊤ : Submodule ℝ E) := (rank_top ℝ E).symm
        _ = Module.rank ℝ H := by rw [htop]
        _ = (Module.finrank ℝ H : Cardinal) := (Module.finrank_eq_rank ℝ H).symm
    exact hrank_eq ▸ arr.k_lt_rank
  have hH_GP : IsInGeneralPositionWrt H M :=
    (isInGeneralPositionFinDimProjections_iff M).mp hGP H hH_bot hH_top
  let baseIdx : ∀ j : Fin arr.s, BlockTupleIdx arr.i :=
    fun j ↦ ⟨j, ⟨0, by have := arr.two_le_i j; omega⟩⟩
  let fib : Fin arr.s → Set E := fun j ↦ projectionFiber H M (A (baseIdx j))
  have hmem_fib : ∀ (j : Fin arr.s) (r : Fin (arr.i j)), A ⟨j, r⟩ ∈ fib j := fun j r ↦
    (mem_projectionFiber_iff_sub_mem H (M := M) (A := A (baseIdx j)) (B := A ⟨j, r⟩)).mpr
      ⟨hA_range (Set.mem_range_self (f := A) ⟨j, r⟩),
        block_sub_mem_span_blockDiffVec arr.two_le_i A j r⟩
  have hfib_nd : ∀ j : Fin arr.s, fib j ∈ nondegenerateProjectionFibers H M := by
    intro j
    have hj := arr.two_le_i j
    rw [mem_nondegenerateProjectionFibers_iff]
    refine ⟨⟨A (baseIdx j), hA_range (Set.mem_range_self _), rfl⟩,
      ⟨A ⟨j, ⟨0, by omega⟩⟩, hmem_fib j _, A ⟨j, ⟨1, by omega⟩⟩, hmem_fib j _, ?_⟩⟩
    exact hA_inj.ne fun h ↦ by simpa using congr_arg (fun x : BlockTupleIdx arr.i ↦ x.2.val) h
  classical
  let T : Finset (Set E) := Finset.univ.image fib
  have hFib_fin := hH_GP.finite_nondegenerateProjectionFibers
  have hT_sub : T ⊆ hFib_fin.toFinset := fun F hF ↦ by
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp hF; exact hFib_fin.mem_toFinset.mpr (hfib_nd j)
  have hT_sum_le : ∑ F ∈ T, (F.ncard - 1) ≤ arr.k := by
    calc ∑ F ∈ T, (F.ncard - 1)
        ≤ ∑ F ∈ hFib_fin.toFinset, (F.ncard - 1) := Finset.sum_le_sum_of_subset hT_sub
      _ = ∑ᶠ F ∈ nondegenerateProjectionFibers H M, (F.ncard - 1) :=
          (finsum_mem_eq_finite_toFinset_sum _ hFib_fin).symm
      _ ≤ Module.finrank ℝ H := hH_GP.finsum_ncard_sub_one_le
      _ ≤ arr.k := hH_finrank
  have hblock_le : ∀ F ∈ T,
      ∑ j ∈ Finset.univ.filter (fun j ↦ fib j = F), (arr.i j - 1) ≤ F.ncard - 1 := by
    intro F hFT
    obtain ⟨j₀, -, hj₀F⟩ := Finset.mem_image.mp hFT
    let B : Finset (Fin arr.s) := Finset.univ.filter (fun j ↦ fib j = F)
    have hB_pos : 1 ≤ B.card :=
      Finset.card_pos.mpr ⟨j₀, Finset.mem_filter.mpr ⟨Finset.mem_univ j₀, hj₀F⟩⟩
    let Idx : Finset (BlockTupleIdx arr.i) := B.sigma fun _ ↦ Finset.univ
    have himg_sub : (↑(Idx.image A) : Set E) ⊆ F := fun x hx ↦ by
      obtain ⟨idx, hidx, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hx)
      exact (Finset.mem_filter.mp (Finset.mem_sigma.mp hidx).1).2 ▸ hmem_fib idx.1 idx.2
    have hF_fin : F.Finite :=
      hH_GP.finite_of_mem_nondegenerateProjectionFibers (hj₀F ▸ hfib_nd j₀)
    have hsum_i_le : ∑ j ∈ B, arr.i j ≤ F.ncard := by
      calc ∑ j ∈ B, arr.i j = Idx.card := by simp [Idx, Finset.card_sigma]
        _ = (Idx.image A).card := (Finset.card_image_of_injective Idx hA_inj).symm
        _ = (↑(Idx.image A) : Set E).ncard := (Set.ncard_coe_finset _).symm
        _ ≤ F.ncard := Set.ncard_le_ncard himg_sub hF_fin
    have hadd : (∑ j ∈ B, (arr.i j - 1)) + B.card = ∑ j ∈ B, arr.i j := by
      rw [Finset.card_eq_sum_ones, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun j _ ↦ by have := arr.two_le_i j; omega
    change ∑ j ∈ B, (arr.i j - 1) ≤ F.ncard - 1
    omega
  have hsum_ge : arr.k + 1 ≤ ∑ F ∈ T, (F.ncard - 1) := by
    calc arr.k + 1 ≤ ∑ j : Fin arr.s, (arr.i j - 1) := arr.k_add_one_le_sum
      _ = ∑ F ∈ T, ∑ j ∈ Finset.univ.filter (fun j ↦ fib j = F), (arr.i j - 1) :=
          (Finset.sum_fiberwise_of_maps_to
            (fun j _ ↦ Finset.mem_image_of_mem fib (Finset.mem_univ j)) _).symm
      _ ≤ ∑ F ∈ T, (F.ncard - 1) := Finset.sum_le_sum hblock_le
  omega

/-- Over any real inner product space `E`, a subset `M : Set E` is relationally independent for
all admissible Gram-determinant relation sets if and only if `M` is in general position with
respect to all nonzero proper finite-dimensional subspaces of `E`. -/
theorem isIndependentFor_relationSet_iff_isInGeneralPositionFinDimProjections (M : Set E) :
    Descriptive.IsIndependentFor AdmissibleArray.relationSet M ↔
      IsInGeneralPositionFinDimProjections M := by
  refine ⟨fun hInd ↦ ?_, isIndependentFor_of_isInGeneralPositionFinDimProjections⟩
  rw [isInGeneralPositionFinDimProjections_iff]
  intro H hbot htop _
  rw [isInGeneralPositionWrt_iff]
  exact ⟨inferInstance,
    finite_nondegenerateProjectionFibers_of_isIndependentFor hInd hbot htop,
    fun F hF ↦ ⟨(finite_and_ncard_le_of_isIndependentFor hInd hbot htop hF).1,
      (finite_and_ncard_le_of_isIndependentFor hInd hbot htop hF).2,
      affineIndependent_of_isIndependentFor hInd hbot htop hF⟩,
    finsum_ncard_sub_one_le_of_isIndependentFor hInd hbot htop⟩

end ProjectionCharacterization

/-- Over any finite-dimensional real inner product space `E`, `M` is relationally independent for
`AdmissibleArray.relationSet` if and only if `M` is in general position with respect to all
nonzero proper subspaces of `E`. -/
theorem isIndependentFor_relationSet_iff_isInGeneralPositionAllProjections
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (M : Set E) :
    Descriptive.IsIndependentFor AdmissibleArray.relationSet M ↔
      IsInGeneralPositionAllProjections M :=
  (isIndependentFor_relationSet_iff_isInGeneralPositionFinDimProjections M).trans
    (isInGeneralPositionFinDimProjections_iff_all M)

section LocusCharacterization

/-- A nonempty compactum `K : NonemptyCompacts E` lies in `compactGeneralPositionLocus E` iff
`(K : Set E)` is in general position with respect to all nonzero proper finite-dimensional
subspaces of `E`. -/
theorem mem_compactGeneralPositionLocus_iff_isInGeneralPositionFinDimProjections
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {K : NonemptyCompacts E} :
    K ∈ compactGeneralPositionLocus E ↔ IsInGeneralPositionFinDimProjections (K : Set E) :=
  mem_compactGeneralPositionLocus_iff_isIndependentFor.trans
    (isIndependentFor_relationSet_iff_isInGeneralPositionFinDimProjections (K : Set E))

/-- Over a finite-dimensional real inner product space `E`, `K ∈ compactGeneralPositionLocus E`
holds iff `(K : Set E)` is in general position with respect to all nonzero proper subspaces. -/
theorem mem_compactGeneralPositionLocus_iff_isInGeneralPositionAllProjections
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {K : NonemptyCompacts E} :
    K ∈ compactGeneralPositionLocus E ↔ IsInGeneralPositionAllProjections (K : Set E) :=
  mem_compactGeneralPositionLocus_iff_isIndependentFor.trans
    (isIndependentFor_relationSet_iff_isInGeneralPositionAllProjections (K : Set E))

/-- On `EuclideanSpace ℝ (Fin N)`, `K ∈ compactGeneralPositionLocus (EuclideanSpace ℝ (Fin N))`
holds iff `(K : Set (EuclideanSpace ℝ (Fin N)))` is in general position with respect to all
projections. -/
theorem mem_compactGeneralPositionLocus_euclideanSpace_iff {N : ℕ}
    {K : NonemptyCompacts (EuclideanSpace ℝ (Fin N))} :
    K ∈ compactGeneralPositionLocus (EuclideanSpace ℝ (Fin N)) ↔
      IsInGeneralPositionAllProjections (K : Set (EuclideanSpace ℝ (Fin N))) :=
  mem_compactGeneralPositionLocus_iff_isInGeneralPositionAllProjections

/-- On `lp (fun _ : ℕ ↦ ℝ) 2`, `K ∈ compactGeneralPositionLocus (lp (fun _ : ℕ ↦ ℝ) 2)` holds iff
`(K : Set (lp (fun _ : ℕ ↦ ℝ) 2))` is in general position with respect to all projections with
finite-dimensional kernels. -/
theorem mem_compactGeneralPositionLocus_lp_iff
    {K : NonemptyCompacts (lp (fun _ : ℕ ↦ ℝ) 2)} :
    K ∈ compactGeneralPositionLocus (lp (fun _ : ℕ ↦ ℝ) 2) ↔
      IsInGeneralPositionFinDimProjections (K : Set (lp (fun _ : ℕ ↦ ℝ) 2)) :=
  mem_compactGeneralPositionLocus_iff_isInGeneralPositionFinDimProjections

end LocusCharacterization

/-! ### 4. Main Compactum Genericity Theorems -/

section InnerProductGenericity

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Over any real inner product space `E`, nonempty compact subsets in general position with
respect to all nonzero proper finite-dimensional subspaces form a $G_\delta$ subset. -/
theorem isGδ_nonemptyCompacts_isInGeneralPositionFinDimProjections :
    IsGδ {K : NonemptyCompacts E | IsInGeneralPositionFinDimProjections (K : Set E)} := by
  simp_rw [← mem_compactGeneralPositionLocus_iff_isInGeneralPositionFinDimProjections]
  exact isGδ_compactGeneralPositionLocus

/-- Over any real inner product space `E`, nonempty compact subsets in general position with
respect to all nonzero proper finite-dimensional subspaces form a residual subset. -/
theorem mem_residual_nonemptyCompacts_isInGeneralPositionFinDimProjections :
    {K : NonemptyCompacts E | IsInGeneralPositionFinDimProjections (K : Set E)} ∈
      residual (NonemptyCompacts E) := by
  simp_rw [← mem_compactGeneralPositionLocus_iff_isInGeneralPositionFinDimProjections]
  exact mem_residual_compactGeneralPositionLocus

end InnerProductGenericity

section CompleteGenericity

/-- Over any complete real inner product space `E`, nonempty compact subsets in general position
with respect to all nonzero proper finite-dimensional subspaces form a dense subset. -/
theorem dense_nonemptyCompacts_isInGeneralPositionFinDimProjections
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E] :
    Dense {K : NonemptyCompacts E | IsInGeneralPositionFinDimProjections (K : Set E)} :=
  dense_of_mem_residual mem_residual_nonemptyCompacts_isInGeneralPositionFinDimProjections

/-- Over any complete real inner product space `E` without isolated points, Cantor subsets in
general position with respect to all nonzero proper finite-dimensional subspaces form a residual
subset of `NonemptyCompacts E`. -/
theorem mem_residual_nonemptyCompacts_isCantorSet_and_isInGeneralPositionFinDimProjections
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E] [PerfectSpace E] :
    {K : NonemptyCompacts E | Descriptive.IsCantorSet (K : Set E) ∧
      IsInGeneralPositionFinDimProjections (K : Set E)} ∈ residual (NonemptyCompacts E) :=
  Filter.inter_mem NonemptyCompacts.mem_residual_setOf_isCantorSet
    mem_residual_nonemptyCompacts_isInGeneralPositionFinDimProjections

/-- Over any complete real inner product space `E` without isolated points, Cantor subsets in
general position with respect to all nonzero proper finite-dimensional subspaces form a dense
subset of `NonemptyCompacts E`. -/
theorem dense_nonemptyCompacts_isCantorSet_and_isInGeneralPositionFinDimProjections
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E] [PerfectSpace E] :
    Dense {K : NonemptyCompacts E | Descriptive.IsCantorSet (K : Set E) ∧
      IsInGeneralPositionFinDimProjections (K : Set E)} :=
  dense_of_mem_residual
    mem_residual_nonemptyCompacts_isCantorSet_and_isInGeneralPositionFinDimProjections

end CompleteGenericity

section FiniteDimensionalGenericity

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- Over any finite-dimensional real inner product space `E`, nonempty compact subsets in general
position with respect to all nonzero proper subspaces form a $G_\delta$ subset. -/
theorem isGδ_nonemptyCompacts_isInGeneralPositionAllProjections :
    IsGδ {K : NonemptyCompacts E | IsInGeneralPositionAllProjections (K : Set E)} := by
  simp_rw [← mem_compactGeneralPositionLocus_iff_isInGeneralPositionAllProjections]
  exact isGδ_compactGeneralPositionLocus

/-- Over any finite-dimensional real inner product space `E`, nonempty compact subsets in general
position with respect to all nonzero proper subspaces form a residual subset. -/
theorem mem_residual_nonemptyCompacts_isInGeneralPositionAllProjections :
    {K : NonemptyCompacts E | IsInGeneralPositionAllProjections (K : Set E)} ∈
      residual (NonemptyCompacts E) := by
  simp_rw [← mem_compactGeneralPositionLocus_iff_isInGeneralPositionAllProjections]
  exact mem_residual_compactGeneralPositionLocus

/-- Over any finite-dimensional real inner product space `E`, nonempty compact subsets in general
position with respect to all nonzero proper subspaces form a dense subset. -/
theorem dense_nonemptyCompacts_isInGeneralPositionAllProjections :
    Dense {K : NonemptyCompacts E | IsInGeneralPositionAllProjections (K : Set E)} :=
  dense_of_mem_residual mem_residual_nonemptyCompacts_isInGeneralPositionAllProjections

end FiniteDimensionalGenericity

section EuclideanAndLp

/-- For any `N : ℕ`, nonempty compact subsets of `EuclideanSpace ℝ (Fin N)` in general position
with respect to all projections form a $G_\delta$ subset. -/
theorem isGδ_nonemptyCompacts_isInGeneralPositionAllProjections_euclideanSpace {N : ℕ} :
    IsGδ {K : NonemptyCompacts (EuclideanSpace ℝ (Fin N)) |
      IsInGeneralPositionAllProjections (K : Set (EuclideanSpace ℝ (Fin N)))} :=
  isGδ_nonemptyCompacts_isInGeneralPositionAllProjections

/-- For any `N : ℕ`, nonempty compact subsets of `EuclideanSpace ℝ (Fin N)` in general position
with respect to all projections form a dense subset. -/
theorem dense_nonemptyCompacts_isInGeneralPositionAllProjections_euclideanSpace {N : ℕ} :
    Dense {K : NonemptyCompacts (EuclideanSpace ℝ (Fin N)) |
      IsInGeneralPositionAllProjections (K : Set (EuclideanSpace ℝ (Fin N)))} :=
  dense_nonemptyCompacts_isInGeneralPositionAllProjections

/-- For any `N : ℕ`, nonempty compact subsets of `EuclideanSpace ℝ (Fin N)` in general position
with respect to all projections form a residual subset. -/
theorem mem_residual_nonemptyCompacts_isInGeneralPositionAllProjections_euclideanSpace {N : ℕ} :
    {K : NonemptyCompacts (EuclideanSpace ℝ (Fin N)) |
      IsInGeneralPositionAllProjections (K : Set (EuclideanSpace ℝ (Fin N)))} ∈
      residual (NonemptyCompacts (EuclideanSpace ℝ (Fin N))) :=
  mem_residual_nonemptyCompacts_isInGeneralPositionAllProjections

/-- For each integer `N ≥ 2`, the nonempty compact subsets of `EuclideanSpace ℝ (Fin N)` that are
in general position with respect to all projections form a dense $G_\delta$ subset of
`NonemptyCompacts (EuclideanSpace ℝ (Fin N))`. -/
theorem dense_and_isGδ_nonemptyCompacts_isInGeneralPositionAllProjections_euclideanSpace
    {N : ℕ} (hN : 2 ≤ N) :
    Dense {K : NonemptyCompacts (EuclideanSpace ℝ (Fin N)) |
      IsInGeneralPositionAllProjections (K : Set (EuclideanSpace ℝ (Fin N)))} ∧
    IsGδ {K : NonemptyCompacts (EuclideanSpace ℝ (Fin N)) |
      IsInGeneralPositionAllProjections (K : Set (EuclideanSpace ℝ (Fin N)))} := by
  have : PerfectSpace (EuclideanSpace ℝ (Fin N)) :=
    perfectSpace_euclideanSpace_of_one_le (Nat.one_le_of_lt hN)
  refine ⟨?_, isGδ_nonemptyCompacts_isInGeneralPositionAllProjections⟩
  refine (dense_nonemptyCompacts_isCantorSet_and_isInGeneralPositionFinDimProjections
    (E := EuclideanSpace ℝ (Fin N))).mono ?_
  rintro K ⟨-, hK⟩
  exact (isInGeneralPositionFinDimProjections_iff_all _).mp hK

/-- Nonempty compact subsets of `lp (fun _ : ℕ ↦ ℝ) 2` in general position with respect to all
projections with finite-dimensional kernels form a $G_\delta$ subset. -/
theorem isGδ_nonemptyCompacts_isInGeneralPositionFinDimProjections_lp :
    IsGδ {K : NonemptyCompacts (lp (fun _ : ℕ ↦ ℝ) 2) |
      IsInGeneralPositionFinDimProjections (K : Set (lp (fun _ : ℕ ↦ ℝ) 2))} :=
  isGδ_nonemptyCompacts_isInGeneralPositionFinDimProjections

/-- Nonempty compact subsets of `lp (fun _ : ℕ ↦ ℝ) 2` in general position with respect to all
projections with finite-dimensional kernels form a dense subset. -/
theorem dense_nonemptyCompacts_isInGeneralPositionFinDimProjections_lp :
    Dense {K : NonemptyCompacts (lp (fun _ : ℕ ↦ ℝ) 2) |
      IsInGeneralPositionFinDimProjections (K : Set (lp (fun _ : ℕ ↦ ℝ) 2))} :=
  dense_nonemptyCompacts_isInGeneralPositionFinDimProjections

/-- Nonempty compact subsets of `lp (fun _ : ℕ ↦ ℝ) 2` in general position with respect to all
projections with finite-dimensional kernels form a residual subset. -/
theorem mem_residual_nonemptyCompacts_isInGeneralPositionFinDimProjections_lp :
    {K : NonemptyCompacts (lp (fun _ : ℕ ↦ ℝ) 2) |
      IsInGeneralPositionFinDimProjections (K : Set (lp (fun _ : ℕ ↦ ℝ) 2))} ∈
      residual (NonemptyCompacts (lp (fun _ : ℕ ↦ ℝ) 2)) :=
  mem_residual_nonemptyCompacts_isInGeneralPositionFinDimProjections

/-- Nonempty compact subsets of `lp (fun _ : ℕ ↦ ℝ) 2` that are in general position with respect to
all projections with finite-dimensional kernels form a dense $G_\delta$ subset of
`NonemptyCompacts (lp (fun _ : ℕ ↦ ℝ) 2)`. -/
theorem dense_and_isGδ_nonemptyCompacts_isInGeneralPositionFinDimProjections_lp :
    Dense {K : NonemptyCompacts (lp (fun _ : ℕ ↦ ℝ) 2) |
      IsInGeneralPositionFinDimProjections (K : Set (lp (fun _ : ℕ ↦ ℝ) 2))} ∧
    IsGδ {K : NonemptyCompacts (lp (fun _ : ℕ ↦ ℝ) 2) |
      IsInGeneralPositionFinDimProjections (K : Set (lp (fun _ : ℕ ↦ ℝ) 2))} :=
  ⟨dense_nonemptyCompacts_isInGeneralPositionFinDimProjections,
    isGδ_nonemptyCompacts_isInGeneralPositionFinDimProjections⟩

end EuclideanAndLp

end Papers.arxiv_2104_10495

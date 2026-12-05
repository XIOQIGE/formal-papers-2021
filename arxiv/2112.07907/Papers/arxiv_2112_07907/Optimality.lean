module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Andreas F. Holmsen, "On a transversal theorem of Montejano and Karasev" (published as "Some New
Results on Geometric Transversals", Discrete & Computational Geometry, 2023), arXiv:2112.07907,
https://arxiv.org/abs/2112.07907, DOI https://doi.org/10.1007/s00454-023-00573-2. Original
paper copyright (c) 2021-2023 Andreas F. Holmsen, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5,
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original author is
implied. See README.md. -/

public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.AffineSpace.Independent
public import Papers.arxiv_2112_07907.Defs

import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
import Mathlib.LinearAlgebra.Dimension.Free

/-!
# Optimality of Dimension: Orthogonal Projection-Fiber Construction

This module formalizes Section 2 of Andreas F. Holmsen, *On a transversal theorem of Montejano
and Karasev* (published as *Some New Results on Geometric Transversals*, `arXiv:2112.07907`),
constructing families of pairwise disjoint convex sets (affine flats) in $\mathbb{R}^{n+m}$
where $m = \sum_{i=1}^n k_i$ that satisfy the colorful intersection property while no color
family $F_i$ admits a $k_i$-dimensional affine transversal. This shows that the ambient dimension
$n + m - 1$ in the colorful transversal theorem cannot be increased to $n + m$.

## Main declarations

- `Papers.arxiv_2112_07907.projFiberFamily`, `Papers.arxiv_2112_07907.projFiberSubspace`:
  orthogonal projection fibers and their underlying affine subspaces for pairwise orthogonal
  submodules `W : Fin n → Submodule ℝ E` and affinely independent point families
  `x : ∀ i, Fin (k i + 2) → E` spanning `W i`, with `projFiberFamily_def`,
  `mem_projFiberFamily_iff`, `coe_projFiberSubspace`, `direction_projFiberSubspace`,
  `finrank_direction_projFiberSubspace`, `convex_projFiberFamily`,
  `pairwise_disjoint_projFiberFamily`, `mem_iInter_projFiberFamily_iff`,
  `existsUnique_mem_iInter_projFiberFamily`, `hasColorfulIntersection_projFiberFamily`, and
  `not_hasAffineTransversal_projFiberFamily`.
- `Papers.arxiv_2112_07907.optimalityBlockEquiv`, `Papers.arxiv_2112_07907.optimalitySubmodule`,
  `Papers.arxiv_2112_07907.optimalityPoints`, `Papers.arxiv_2112_07907.optimalityFiberFamily`,
  `Papers.arxiv_2112_07907.optimalityFiberSubspace`: concrete realization in
  `EuclideanSpace ℝ (Fin (n + ∑ r, k r))`, with pairwise distinctness of all
  `2 * n + ∑ r, k r` base points (`optimalityPoints_injective`), pairwise distinctness of all
  member flats (`optimalityFiberFamily_injective`), exact fiber dimension
  `(n + ∑ r, k r) - (k i + 1)`, colorful intersection, and nonexistence of `k i`-transversals.
- Headline optimality theorems in Euclidean spaces and arbitrary finite-dimensional real vector
  spaces of dimension `n + ∑ i, k i`:
  `Papers.arxiv_2112_07907.exists_hasColorfulIntersection_not_hasAffineTransversal_euclidean`,
`Papers.arxiv_2112_07907.exists_hasColorfulIntersectionSet_not_hasAffineTransversalSet_euclidean`,
  `Papers.arxiv_2112_07907.exists_hasColorfulIntersection_not_hasAffineTransversal_finrank`,
  `Papers.arxiv_2112_07907.exists_hasColorfulIntersectionSet_not_hasAffineTransversalSet_finrank`.

## Source correspondence

Source: `main.tex`, Section 2
(`\section{Optimality of dimension in Theorem \ref{main}}`, lines 144--151):

- Lines 146--149 (projection-fiber families): `Papers.arxiv_2112_07907.projFiberFamily`,
  `Papers.arxiv_2112_07907.projFiberSubspace`, `Papers.arxiv_2112_07907.optimalityBlockEquiv`,
  `Papers.arxiv_2112_07907.optimalitySubmodule`, `Papers.arxiv_2112_07907.optimalityPoints`,
  `Papers.arxiv_2112_07907.optimalityFiberFamily`.
- Line 150 (fiber dimension and unique rainbow intersection):
  `Papers.arxiv_2112_07907.finrank_direction_projFiberSubspace`,
  `Papers.arxiv_2112_07907.existsUnique_mem_iInter_projFiberFamily`,
  `Papers.arxiv_2112_07907.hasColorfulIntersection_projFiberFamily`.
- Line 151 (no `k i`-transversal):
  `Papers.arxiv_2112_07907.not_hasAffineTransversal_projFiberFamily` and the headline
  `Papers.arxiv_2112_07907.exists_hasColorfulIntersection*_not_hasAffineTransversal*` theorems.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2112_07907

/-! ### General orthogonal projection-fiber mechanism -/

/-- The orthogonal projection fiber
`{y : E | (W i).starProjection y = (W i).starProjection (x i j)}` associated with a submodule
family `W : Fin n → Submodule ℝ E` and point families `x : ∀ i, Fin (k i + 2) → E`. -/
noncomputable def projFiberFamily {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {n : ℕ} {k : Fin n → ℕ} (W : Fin n → Submodule ℝ E)
    (x : ∀ i, Fin (k i + 2) → E) (i : Fin n) (j : Fin (k i + 2)) : Set E :=
  {y : E | (W i).starProjection y = (W i).starProjection (x i j)}

/-- Definitional unfolding of `projFiberFamily`. -/
theorem projFiberFamily_def {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {n : ℕ} {k : Fin n → ℕ} (W : Fin n → Submodule ℝ E)
    (x : ∀ i, Fin (k i + 2) → E) (i : Fin n) (j : Fin (k i + 2)) :
    projFiberFamily W x i j =
      {y : E | (W i).starProjection y = (W i).starProjection (x i j)} :=
  rfl

/-- Characterization of membership in `projFiberFamily`. -/
@[simp, grind =]
theorem mem_projFiberFamily_iff {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {n : ℕ} {k : Fin n → ℕ} {W : Fin n → Submodule ℝ E}
    {x : ∀ i, Fin (k i + 2) → E} {i : Fin n} {j : Fin (k i + 2)} {y : E} :
    y ∈ projFiberFamily W x i j ↔ (W i).starProjection y = (W i).starProjection (x i j) :=
  Iff.rfl

/-- The affine subspace with point `x i j` and direction `(W i)ᗮ`, whose carrier is
`projFiberFamily W x i j`. -/
noncomputable def projFiberSubspace {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {n : ℕ} {k : Fin n → ℕ} (W : Fin n → Submodule ℝ E)
    (x : ∀ i, Fin (k i + 2) → E) (i : Fin n) (j : Fin (k i + 2)) : AffineSubspace ℝ E :=
  AffineSubspace.mk' (x i j) (W i)ᗮ

/-- The carrier of `projFiberSubspace W x i j` equals `projFiberFamily W x i j`. -/
@[simp]
theorem coe_projFiberSubspace {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {n : ℕ} {k : Fin n → ℕ} (W : Fin n → Submodule ℝ E)
    (x : ∀ i, Fin (k i + 2) → E) (i : Fin n) (j : Fin (k i + 2)) :
    (projFiberSubspace W x i j : Set E) = projFiberFamily W x i j := by
  ext y
  change y -ᵥ x i j ∈ (W i)ᗮ ↔ (W i).starProjection y = (W i).starProjection (x i j)
  rw [vsub_eq_sub, ← Submodule.ker_starProjection (W i), LinearMap.mem_ker,
    ContinuousLinearMap.coe_coe, map_sub, sub_eq_zero]

/-- The direction of `projFiberSubspace W x i j` is `(W i)ᗮ`. -/
@[simp]
theorem direction_projFiberSubspace {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {n : ℕ} {k : Fin n → ℕ} (W : Fin n → Submodule ℝ E)
    (x : ∀ i, Fin (k i + 2) → E) (i : Fin n) (j : Fin (k i + 2)) :
    (projFiberSubspace W x i j).direction = (W i)ᗮ :=
  AffineSubspace.direction_mk' (x i j) (W i)ᗮ

/-- If `x i` is affinely independent and its `vectorSpan` equals `W i`, then the direction of
`projFiberSubspace W x i j` has `Module.finrank` equal to
`Module.finrank ℝ E - (k i + 1)`. -/
theorem finrank_direction_projFiberSubspace {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {n : ℕ} {k : Fin n → ℕ}
    {W : Fin n → Submodule ℝ E} {x : ∀ i, Fin (k i + 2) → E} {i : Fin n}
    (hx_ind : AffineIndependent ℝ (x i))
    (hx_span : vectorSpan ℝ (Set.range (x i)) = W i) (j : Fin (k i + 2)) :
    Module.finrank ℝ (projFiberSubspace W x i j).direction =
      Module.finrank ℝ E - (k i + 1) := by
  have hW_dim : Module.finrank ℝ (W i) = k i + 1 := by
    rw [← hx_span]
    exact hx_ind.finrank_vectorSpan (Fintype.card_fin (k i + 2))
  have hsum := (W i).finrank_add_finrank_orthogonal
  rw [direction_projFiberSubspace]
  omega

/-- Every member of `projFiberFamily` is convex. -/
theorem convex_projFiberFamily {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {n : ℕ} {k : Fin n → ℕ} (W : Fin n → Submodule ℝ E)
    (x : ∀ i, Fin (k i + 2) → E) (i : Fin n) (j : Fin (k i + 2)) :
    Convex ℝ (projFiberFamily W x i j) := by
  rw [← coe_projFiberSubspace]
  exact (projFiberSubspace W x i j).convex

/-- Distinct fibers in the `i`-th color family `projFiberFamily W x i` are disjoint whenever
`x i` is affinely independent and spans `W i`. -/
theorem pairwise_disjoint_projFiberFamily {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {n : ℕ} {k : Fin n → ℕ}
    {W : Fin n → Submodule ℝ E} {x : ∀ i, Fin (k i + 2) → E} {i : Fin n}
    (hx_ind : AffineIndependent ℝ (x i))
    (hx_span : vectorSpan ℝ (Set.range (x i)) = W i)
    {j₁ j₂ : Fin (k i + 2)} (hj : j₁ ≠ j₂) :
    Disjoint (projFiberFamily W x i j₁) (projFiberFamily W x i j₂) := by
  rw [Set.disjoint_left]
  intro y hy₁ hy₂
  rw [mem_projFiberFamily_iff] at hy₁ hy₂
  have hdiff : x i j₁ - x i j₂ ∈ W i := by
    rw [← hx_span]
    exact vsub_mem_vectorSpan ℝ (Set.mem_range_self j₁) (Set.mem_range_self j₂)
  have hproj : (W i).starProjection (x i j₁ - x i j₂) = 0 := by
    rw [map_sub, ← hy₁, ← hy₂, sub_self]
  rw [Submodule.starProjection_eq_self_iff.mpr hdiff, sub_eq_zero] at hproj
  exact hj (hx_ind.injective hproj)

/-- If `W` is pairwise orthogonal and `⨆ i, W i = ⊤`, then a point belongs to the rainbow
intersection `⋂ i, projFiberFamily W x i (choice i)` if and only if it equals
`∑ i, (W i).starProjection (x i (choice i))`. -/
theorem mem_iInter_projFiberFamily_iff {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {n : ℕ} {k : Fin n → ℕ}
    {W : Fin n → Submodule ℝ E} (hW_ortho : Pairwise fun i j ↦ W i ≤ (W j)ᗮ)
    (hW_top : ⨆ i, W i = ⊤) (x : ∀ i, Fin (k i + 2) → E)
    (choice : ∀ i, Fin (k i + 2)) (z : E) :
    z ∈ ⋂ i, projFiberFamily W x i (choice i) ↔
      z = ∑ i, (W i).starProjection (x i (choice i)) := by
  classical
  have hOF : OrthogonalFamily ℝ (fun i ↦ W i) fun i ↦ (W i).subtypeₗᵢ :=
    OrthogonalFamily.of_pairwise hW_ortho
  constructor
  · intro hz
    have hsum : (∑ i, (W i).starProjection z) = z :=
      hOF.sum_projection_of_mem_iSup z (by rw [hW_top]; trivial)
    rw [← hsum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    exact mem_projFiberFamily_iff.mp (Set.mem_iInter.mp hz i)
  · rintro rfl
    refine Set.mem_iInter.mpr fun i ↦ mem_projFiberFamily_iff.mpr ?_
    rw [map_sum]
    refine (Finset.sum_eq_single_of_mem i (Finset.mem_univ i) fun r _ hri ↦ ?_).trans ?_
    · have hmem : (W r).starProjection (x r (choice r)) ∈ (W i)ᗮ :=
        hW_ortho hri (Submodule.starProjection_apply_mem (W r) _)
      rw [← Submodule.ker_starProjection (W i)] at hmem
      exact hmem
    · exact Submodule.starProjection_eq_self_iff.mpr (Submodule.starProjection_apply_mem (W i) _)

/-- If `W` is pairwise orthogonal and `⨆ i, W i = ⊤`, then every rainbow selection from
`projFiberFamily W x` intersects in a unique point. -/
theorem existsUnique_mem_iInter_projFiberFamily {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {n : ℕ} {k : Fin n → ℕ}
    {W : Fin n → Submodule ℝ E} (hW_ortho : Pairwise fun i j ↦ W i ≤ (W j)ᗮ)
    (hW_top : ⨆ i, W i = ⊤) (x : ∀ i, Fin (k i + 2) → E)
    (choice : ∀ i, Fin (k i + 2)) :
    ∃! z : E, z ∈ ⋂ i, projFiberFamily W x i (choice i) := by
  refine ⟨∑ i, (W i).starProjection (x i (choice i)), ?_, ?_⟩
  · exact (mem_iInter_projFiberFamily_iff hW_ortho hW_top x choice _).mpr rfl
  · intro z hz
    exact (mem_iInter_projFiberFamily_iff hW_ortho hW_top x choice z).mp hz

/-- If `W` is pairwise orthogonal and `⨆ i, W i = ⊤`, then `projFiberFamily W x` satisfies
`HasColorfulIntersection`. -/
theorem hasColorfulIntersection_projFiberFamily {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {n : ℕ} {k : Fin n → ℕ}
    {W : Fin n → Submodule ℝ E} (hW_ortho : Pairwise fun i j ↦ W i ≤ (W j)ᗮ)
    (hW_top : ⨆ i, W i = ⊤) (x : ∀ i, Fin (k i + 2) → E) :
    HasColorfulIntersection (projFiberFamily W x) := by
  rw [hasColorfulIntersection_iff]
  intro choice
  obtain ⟨z, hz, _⟩ := existsUnique_mem_iInter_projFiberFamily hW_ortho hW_top x choice
  exact ⟨z, hz⟩

/-- If `x i` is affinely independent with `vectorSpan ℝ (Set.range (x i)) = W i`, then
`projFiberFamily W x i` admits no `k i`-dimensional affine transversal. -/
theorem not_hasAffineTransversal_projFiberFamily {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {n : ℕ} {k : Fin n → ℕ}
    {W : Fin n → Submodule ℝ E} {x : ∀ i, Fin (k i + 2) → E} {i : Fin n}
    (hx_ind : AffineIndependent ℝ (x i))
    (hx_span : vectorSpan ℝ (Set.range (x i)) = W i) :
    ¬ HasAffineTransversal (k i) (projFiberFamily W x i) := by
  intro hT
  obtain ⟨γ, _, hdim, hinter⟩ := hasAffineTransversal_iff_finrank.mp hT
  let y : Fin (k i + 2) → E := fun j ↦ (hinter j).some
  have hyγ : ∀ j, y j ∈ γ := fun j ↦ Set.mem_of_mem_inter_left (hinter j).some_mem
  have hyF : ∀ j, y j ∈ projFiberFamily W x i j :=
    fun j ↦ Set.mem_of_mem_inter_right (hinter j).some_mem
  let π : E →ₗ[ℝ] E := (W i).starProjection.toLinearMap
  have hmem_map : ∀ j, x i j -ᵥ x i 0 ∈ γ.direction.map π := by
    intro j
    refine ⟨y j -ᵥ y 0, AffineSubspace.vsub_mem_direction (hyγ j) (hyγ 0), ?_⟩
    have hdiff_in : x i j - x i 0 ∈ W i := by
      rw [← hx_span]
      exact vsub_mem_vectorSpan ℝ (Set.mem_range_self j) (Set.mem_range_self 0)
    have hyj := mem_projFiberFamily_iff.mp (hyF j)
    have hy0 := mem_projFiberFamily_iff.mp (hyF 0)
    calc
      π (y j -ᵥ y 0) = (W i).starProjection (y j - y 0) := rfl
      _ = (W i).starProjection (y j) - (W i).starProjection (y 0) := map_sub _ _ _
      _ = (W i).starProjection (x i j) - (W i).starProjection (x i 0) := by rw [hyj, hy0]
      _ = (W i).starProjection (x i j - x i 0) := (map_sub _ _ _).symm
      _ = x i j -ᵥ x i 0 := Submodule.starProjection_eq_self_iff.mpr hdiff_in
  have hle : vectorSpan ℝ (Set.range (x i)) ≤ γ.direction.map π := by
    rw [vectorSpan_range_eq_span_range_vsub_right ℝ (x i) 0, Submodule.span_le]
    exact Set.range_subset_iff.mpr hmem_map
  have hfin_x : Module.finrank ℝ (vectorSpan ℝ (Set.range (x i))) = k i + 1 :=
    hx_ind.finrank_vectorSpan (Fintype.card_fin (k i + 2))
  have hfin_le : Module.finrank ℝ (vectorSpan ℝ (Set.range (x i))) ≤
      Module.finrank ℝ γ.direction :=
    (Submodule.finrank_mono hle).trans (Submodule.finrank_map_le π γ.direction)
  omega

/-! ### Concrete realization in `EuclideanSpace` -/

/-- Canonical equivalence indexing the `n + ∑ i, k i` coordinate directions by `n` blocks of
dimensions `k i + 1`. -/
noncomputable def optimalityBlockEquiv {n : ℕ} (k : Fin n → ℕ) :
    (Σ i : Fin n, Fin (k i + 1)) ≃ Fin (n + ∑ i, k i) :=
  Fintype.equivFinOfCardEq <| by
    simp [Fintype.card_sigma, Finset.sum_add_distrib, add_comm]

/-- The `i`-th coordinate block submodule of `EuclideanSpace ℝ (Fin (n + ∑ r, k r))`, spanned by the
`k i + 1` standard basis vectors indexed by `optimalityBlockEquiv k ⟨i, s⟩`. -/
noncomputable def optimalitySubmodule {n : ℕ} (k : Fin n → ℕ) (i : Fin n) :
    Submodule ℝ (EuclideanSpace ℝ (Fin (n + ∑ r, k r))) :=
  Submodule.span ℝ
    (Set.range fun s : Fin (k i + 1) ↦
      EuclideanSpace.single (optimalityBlockEquiv k ⟨i, s⟩) 1)

/-- The block submodules `optimalitySubmodule k` are pairwise orthogonal. -/
theorem pairwise_orthogonal_optimalitySubmodule {n : ℕ} (k : Fin n → ℕ) :
    Pairwise fun i j ↦ optimalitySubmodule k i ≤ (optimalitySubmodule k j)ᗮ := by
  intro i j hij
  rw [← Submodule.isOrtho_iff_le]
  refine Submodule.isOrtho_span.mpr ?_
  rintro _ ⟨s, rfl⟩ _ ⟨t, rfl⟩
  rw [EuclideanSpace.inner_single_left, map_one, one_mul, PiLp.single_apply]
  have hne : optimalityBlockEquiv k ⟨j, t⟩ ≠ optimalityBlockEquiv k ⟨i, s⟩ := by
    intro heq
    have hpair := (optimalityBlockEquiv k).injective heq
    exact hij (congrArg Sigma.fst hpair).symm
  rw [ite_eq_right_iff]
  intro heq
  exact absurd heq.symm hne

/-- The block submodules `optimalitySubmodule k` span the entire Euclidean space. -/
theorem iSup_optimalitySubmodule_eq_top {n : ℕ} (k : Fin n → ℕ) :
    ⨆ i, optimalitySubmodule k i = ⊤ := by
  rw [eq_top_iff]
  intro v _
  have hv : v = ∑ p : Fin (n + ∑ r, k r),
      v p • EuclideanSpace.single p (1 : ℝ) := by
    ext q
    rw [WithLp.ofLp_sum, Finset.sum_apply]
    simp [PiLp.single_apply]
  rw [hv]
  refine Submodule.sum_mem _ fun p _ ↦ Submodule.smul_mem _ _ ?_
  let q := (optimalityBlockEquiv k).symm p
  refine le_iSup (optimalitySubmodule k) q.1 ?_
  refine Submodule.subset_span ⟨q.2, ?_⟩
  simp [q]

/-- Explicit points `x_{i, j}` in `EuclideanSpace ℝ (Fin (n + ∑ r, k r))`: in block `i`, `0` at
`j = 0` and the `(i, s)`-th standard basis vector at `j = s.succ`; on coordinates in blocks
`r ≠ i`, constant `(i.1 + 2 : ℝ)`. -/
noncomputable def optimalityPoints {n : ℕ} (k : Fin n → ℕ) (i : Fin n) (j : Fin (k i + 2)) :
    EuclideanSpace ℝ (Fin (n + ∑ r, k r)) :=
  (WithLp.toLp 2 fun p ↦
      if ((optimalityBlockEquiv k).symm p).1 = i then 0 else (i.1 + 2 : ℝ)) +
    if hj : j = 0 then 0 else EuclideanSpace.single (optimalityBlockEquiv k ⟨i, j.pred hj⟩) 1

private theorem optimalityPoints_apply_of_ne {n : ℕ} (k : Fin n → ℕ) {i : Fin n}
    (j : Fin (k i + 2)) {p : Fin (n + ∑ r, k r)}
    (hp : ((optimalityBlockEquiv k).symm p).1 ≠ i) :
    optimalityPoints k i j p = (i.1 + 2 : ℝ) := by
  dsimp only [optimalityPoints]
  rw [PiLp.add_apply, PiLp.toLp_apply, ite_eq_right hp]
  split_ifs with hj
  · simp
  · have hne : p ≠ optimalityBlockEquiv k ⟨i, j.pred hj⟩ := by
      intro heq
      apply hp
      rw [heq, Equiv.symm_apply_apply]
    simp [hne]

private theorem optimalityPoints_apply_self_le_one {n : ℕ} (k : Fin n → ℕ) (i : Fin n)
    (j : Fin (k i + 2)) (s : Fin (k i + 1)) :
    optimalityPoints k i j (optimalityBlockEquiv k ⟨i, s⟩) ≤ 1 := by
  dsimp only [optimalityPoints]
  rw [PiLp.add_apply, PiLp.toLp_apply, Equiv.symm_apply_apply, ite_eq_left rfl, zero_add]
  split_ifs with hj
  · simp
  · simp only [PiLp.single_apply]
    split_ifs <;> norm_num

private theorem optimalityPoints_vsub_zero {n : ℕ} (k : Fin n → ℕ) (i : Fin n)
    (j : Fin (k i + 2)) :
    optimalityPoints k i j -ᵥ optimalityPoints k i 0 =
      if hj : j = 0 then 0 else
        EuclideanSpace.single (optimalityBlockEquiv k ⟨i, j.pred hj⟩) 1 := by
  dsimp only [optimalityPoints]
  rw [dite_eq_left rfl, add_zero, vsub_eq_sub, add_sub_cancel_left]

/-- Each point family `optimalityPoints k i` is affinely independent. -/
theorem affineIndependent_optimalityPoints {n : ℕ} (k : Fin n → ℕ) (i : Fin n) :
    AffineIndependent ℝ (optimalityPoints k i) := by
  rw [affineIndependent_iff_linearIndependent_vsub ℝ (optimalityPoints k i) 0]
  let idx : {j : Fin (k i + 2) // j ≠ 0} → Fin (n + ∑ r, k r) :=
    fun s ↦ optimalityBlockEquiv k ⟨i, s.1.pred s.2⟩
  have hidx_inj : Function.Injective idx := by
    intro s₁ s₂ heq
    have h1 := (optimalityBlockEquiv k).injective heq
    have h2 : s₁.1.pred s₁.2 = s₂.1.pred s₂.2 :=
      eq_of_heq (Sigma.mk.inj_iff.mp h1).2
    have h3 : s₁.1 = s₂.1 := by
      have hsucc := congrArg Fin.succ h2
      simpa [Fin.succ_pred] using hsucc
    exact Subtype.ext h3
  have hli :=
    (EuclideanSpace.orthonormal_single (𝕜 := ℝ)
      (ι := Fin (n + ∑ r, k r))).linearIndependent.comp idx hidx_inj
  have heq : (fun s : {j : Fin (k i + 2) // j ≠ 0} ↦
      optimalityPoints k i s.1 -ᵥ optimalityPoints k i 0) =
      (fun i_1 : Fin (n + ∑ r, k r) ↦ EuclideanSpace.single i_1 (1 : ℝ)) ∘ idx := by
    funext s
    rw [optimalityPoints_vsub_zero, dite_eq_right s.2]
    rfl
  rw [heq]
  exact hli

/-- The `vectorSpan` of `optimalityPoints k i` equals `optimalitySubmodule k i`. -/
theorem vectorSpan_optimalityPoints {n : ℕ} (k : Fin n → ℕ) (i : Fin n) :
    vectorSpan ℝ (Set.range (optimalityPoints k i)) = optimalitySubmodule k i := by
  rw [vectorSpan_range_eq_span_range_vsub_right ℝ (optimalityPoints k i) 0]
  refine le_antisymm ?_ ?_
  · rw [Submodule.span_le]
    rintro _ ⟨j, rfl⟩
    dsimp only
    rw [optimalityPoints_vsub_zero]
    split_ifs with hj
    · exact Submodule.zero_mem _
    · exact Submodule.subset_span ⟨j.pred hj, rfl⟩
  · rw [optimalitySubmodule, Submodule.span_le]
    rintro _ ⟨s, rfl⟩
    refine Submodule.subset_span ⟨s.succ, ?_⟩
    dsimp only
    rw [optimalityPoints_vsub_zero, dite_eq_right (Fin.succ_ne_zero s), Fin.pred_succ]

/-- All `2 * n + ∑ r, k r` points `Sigma.uncurry (optimalityPoints k)` are pairwise
distinct. -/
theorem optimalityPoints_injective {n : ℕ} (k : Fin n → ℕ) :
    Function.Injective (Sigma.uncurry (optimalityPoints k)) := by
  rintro ⟨i₁, j₁⟩ ⟨i₂, j₂⟩ heq
  by_cases hi : i₁ = i₂
  · subst hi
    have hj : j₁ = j₂ := (affineIndependent_optimalityPoints k i₁).injective heq
    subst hj
    rfl
  · exfalso
    let p : Fin (n + ∑ r, k r) := optimalityBlockEquiv k ⟨i₁, 0⟩
    have hp_ne : ((optimalityBlockEquiv k).symm p).1 ≠ i₂ := by
      simpa [p] using hi
    have h1 : optimalityPoints k i₁ j₁ p ≤ 1 :=
      optimalityPoints_apply_self_le_one k i₁ j₁ 0
    have h2 : optimalityPoints k i₂ j₂ p = (i₂.1 + 2 : ℝ) :=
      optimalityPoints_apply_of_ne k j₂ hp_ne
    have hval := congrArg (fun x : EuclideanSpace ℝ (Fin (n + ∑ r, k r)) ↦ x p) heq
    dsimp only [Sigma.uncurry] at hval
    rw [h2] at hval
    have hge : (2 : ℝ) ≤ (i₂.1 + 2 : ℝ) := by
      have h0 : (0 : ℝ) ≤ (i₂.1 : ℝ) := Nat.cast_nonneg _
      linarith
    linarith

/-- Total cardinality of the base-point index type is `2 * n + ∑ r, k r`. -/
theorem card_sigma_optimalityPoints {n : ℕ} (k : Fin n → ℕ) :
    Fintype.card (Σ i : Fin n, Fin (k i + 2)) = 2 * n + ∑ r, k r := by
  simp [Fintype.card_sigma, Finset.sum_add_distrib]
  ring

/-- Concrete projection-fiber families `F_i` in `EuclideanSpace ℝ (Fin (n + ∑ r, k r))`. -/
noncomputable def optimalityFiberFamily {n : ℕ} (k : Fin n → ℕ) (i : Fin n)
    (j : Fin (k i + 2)) : Set (EuclideanSpace ℝ (Fin (n + ∑ r, k r))) :=
  projFiberFamily (optimalitySubmodule k) (optimalityPoints k) i j

/-- The affine subspace underlying `optimalityFiberFamily k i j`. -/
noncomputable def optimalityFiberSubspace {n : ℕ} (k : Fin n → ℕ) (i : Fin n)
    (j : Fin (k i + 2)) : AffineSubspace ℝ (EuclideanSpace ℝ (Fin (n + ∑ r, k r))) :=
  projFiberSubspace (optimalitySubmodule k) (optimalityPoints k) i j

/-- Coercing `optimalityFiberSubspace k i j` to a set yields
`optimalityFiberFamily k i j`. -/
@[simp]
theorem coe_optimalityFiberSubspace {n : ℕ} (k : Fin n → ℕ) (i : Fin n) (j : Fin (k i + 2)) :
    (optimalityFiberSubspace k i j : Set (EuclideanSpace ℝ (Fin (n + ∑ r, k r)))) =
      optimalityFiberFamily k i j :=
  coe_projFiberSubspace (optimalitySubmodule k) (optimalityPoints k) i j

/-- Each flat in `optimalityFiberSubspace k i` has direction dimension
`(n + ∑ r, k r) - (k i + 1)`. -/
theorem finrank_direction_optimalityFiberSubspace {n : ℕ} (k : Fin n → ℕ) (i : Fin n)
    (j : Fin (k i + 2)) :
    Module.finrank ℝ (optimalityFiberSubspace k i j).direction =
      (n + ∑ r, k r) - (k i + 1) := by
  have hdim := finrank_direction_projFiberSubspace (affineIndependent_optimalityPoints k i)
    (vectorSpan_optimalityPoints k i) j
  rw [optimalityFiberSubspace, hdim, finrank_euclideanSpace_fin]

/-- Every member of `optimalityFiberFamily k` is convex. -/
theorem convex_optimalityFiberFamily {n : ℕ} (k : Fin n → ℕ) (i : Fin n) (j : Fin (k i + 2)) :
    Convex ℝ (optimalityFiberFamily k i j) :=
  convex_projFiberFamily (optimalitySubmodule k) (optimalityPoints k) i j

/-- Distinct members within each color `optimalityFiberFamily k i` are disjoint. -/
theorem pairwise_disjoint_optimalityFiberFamily {n : ℕ} (k : Fin n → ℕ) (i : Fin n)
    {j₁ j₂ : Fin (k i + 2)} (hj : j₁ ≠ j₂) :
    Disjoint (optimalityFiberFamily k i j₁) (optimalityFiberFamily k i j₂) :=
  pairwise_disjoint_projFiberFamily (affineIndependent_optimalityPoints k i)
    (vectorSpan_optimalityPoints k i) hj

/-- Every rainbow selection from `optimalityFiberFamily k` intersects in a unique point. -/
theorem existsUnique_mem_iInter_optimalityFiberFamily {n : ℕ} (k : Fin n → ℕ)
    (choice : ∀ i, Fin (k i + 2)) :
    ∃! z : EuclideanSpace ℝ (Fin (n + ∑ r, k r)),
      z ∈ ⋂ i, optimalityFiberFamily k i (choice i) :=
  existsUnique_mem_iInter_projFiberFamily (pairwise_orthogonal_optimalitySubmodule k)
    (iSup_optimalitySubmodule_eq_top k) (optimalityPoints k) choice

/-- `optimalityFiberFamily k` satisfies `HasColorfulIntersection`. -/
theorem hasColorfulIntersection_optimalityFiberFamily {n : ℕ} (k : Fin n → ℕ) :
    HasColorfulIntersection (optimalityFiberFamily k) :=
  hasColorfulIntersection_projFiberFamily (pairwise_orthogonal_optimalitySubmodule k)
    (iSup_optimalitySubmodule_eq_top k) (optimalityPoints k)

/-- No color family `optimalityFiberFamily k i` admits a `k i`-dimensional affine
transversal. -/
theorem not_hasAffineTransversal_optimalityFiberFamily {n : ℕ} (k : Fin n → ℕ) (i : Fin n) :
    ¬ HasAffineTransversal (k i) (optimalityFiberFamily k i) :=
  not_hasAffineTransversal_projFiberFamily (affineIndependent_optimalityPoints k i)
    (vectorSpan_optimalityPoints k i)

/-- All member flats across `optimalityFiberFamily k` (within each color for all `n`, and
across distinct colors when `n ≥ 2`) are pairwise distinct. -/
theorem optimalityFiberFamily_injective {n : ℕ} (k : Fin n → ℕ) :
    Function.Injective (Sigma.uncurry (optimalityFiberFamily k)) := by
  rintro ⟨i₁, j₁⟩ ⟨i₂, j₂⟩ heq
  dsimp only [Sigma.uncurry] at heq
  by_cases hi : i₁ = i₂
  · subst hi
    by_contra hne
    have hne' : j₁ ≠ j₂ := fun hj ↦ hne (congrArg (Sigma.mk i₁) hj)
    have hdisj := pairwise_disjoint_optimalityFiberFamily k i₁ hne'
    have hmem : optimalityPoints k i₁ j₁ ∈ optimalityFiberFamily k i₁ j₁ := by
      simp [optimalityFiberFamily]
    have hmem2 : optimalityPoints k i₁ j₁ ∈ optimalityFiberFamily k i₁ j₂ := by
      simpa [heq] using hmem
    exact Set.disjoint_left.mp hdisj hmem hmem2
  · exfalso
    let choice : ∀ r, Fin (k r + 2) := fun r ↦
      if hr1 : r = i₁ then hr1 ▸ j₁
      else if hr2 : r = i₂ then hr2 ▸ j₂
      else 0
    obtain ⟨z, hz, _⟩ := existsUnique_mem_iInter_optimalityFiberFamily k choice
    have hz1 : z ∈ optimalityFiberFamily k i₁ j₁ := by
      have hzi := Set.mem_iInter.mp hz i₁
      simpa [choice] using hzi
    have hz2 : z ∈ optimalityFiberFamily k i₂ j₂ := by
      have hzi := Set.mem_iInter.mp hz i₂
      simpa [choice, hi, eq_comm] using hzi
    let v : EuclideanSpace ℝ (Fin (n + ∑ r, k r)) :=
      EuclideanSpace.single (optimalityBlockEquiv k ⟨i₂, 0⟩) 1
    have hv_in : v ∈ optimalitySubmodule k i₂ := Submodule.subset_span ⟨0, rfl⟩
    have hv_ortho : v ∈ (optimalitySubmodule k i₁)ᗮ :=
      pairwise_orthogonal_optimalitySubmodule k (Ne.symm hi) hv_in
    have hz'_mem1 : z + v ∈ optimalityFiberFamily k i₁ j₁ := by
      rw [optimalityFiberFamily, mem_projFiberFamily_iff, map_add]
      have hv0 : (optimalitySubmodule k i₁).starProjection v = 0 := by
        rw [← Submodule.ker_starProjection (optimalitySubmodule k i₁)] at hv_ortho
        exact hv_ortho
      rw [hv0, add_zero]
      exact mem_projFiberFamily_iff.mp hz1
    have hz'_mem2 : z + v ∈ optimalityFiberFamily k i₂ j₂ := by
      rw [← heq]
      exact hz'_mem1
    rw [optimalityFiberFamily, mem_projFiberFamily_iff, map_add,
      Submodule.starProjection_eq_self_iff.mpr hv_in] at hz'_mem2
    have hzv := mem_projFiberFamily_iff.mp hz2
    have hv0 : v = 0 := by
      have hadd : (optimalitySubmodule k i₂).starProjection z + v =
          (optimalitySubmodule k i₂).starProjection z := by
        simpa [hzv] using hz'_mem2
      exact add_eq_left.mp hadd
    have h0 := congrArg (fun x : EuclideanSpace ℝ (Fin (n + ∑ r, k r)) ↦
      x (optimalityBlockEquiv k ⟨i₂, 0⟩)) hv0
    simp [v] at h0

/-! ### Headline optimality theorems -/

/-- Optimality of dimension `n + ∑ i, k i - 1` in `EuclideanSpace ℝ (Fin (n + ∑ i, k i))`
(indexed version): for every `n : ℕ` and `k : Fin n → ℕ`, there exist `n` families of `k i + 2`
pairwise disjoint convex sets in `EuclideanSpace ℝ (Fin (n + ∑ i, k i))` satisfying
`HasColorfulIntersection` such that no family `F i` admits a `k i`-dimensional affine
transversal. -/
theorem exists_hasColorfulIntersection_not_hasAffineTransversal_euclidean
    (n : ℕ) (k : Fin n → ℕ) :
    ∃ F : ∀ i, Fin (k i + 2) → Set (EuclideanSpace ℝ (Fin (n + ∑ i, k i))),
      (∀ i j, Convex ℝ (F i j)) ∧
      (∀ i j₁ j₂, j₁ ≠ j₂ → Disjoint (F i j₁) (F i j₂)) ∧
      HasColorfulIntersection F ∧
      (∀ i, ¬ HasAffineTransversal (k i) (F i)) :=
  ⟨optimalityFiberFamily k, convex_optimalityFiberFamily k,
    fun i _ _ hj ↦ pairwise_disjoint_optimalityFiberFamily k i hj,
    hasColorfulIntersection_optimalityFiberFamily k,
    not_hasAffineTransversal_optimalityFiberFamily k⟩

/-- Optimality of dimension `n + ∑ i, k i - 1` in `EuclideanSpace ℝ (Fin (n + ∑ i, k i))`
(`Finset` set-family version): for every `n : ℕ` and `k : Fin n → ℕ`, there exist `n` finite
families `F : Fin n → Finset (Set (EuclideanSpace ℝ (Fin (n + ∑ i, k i))))` of cardinalities
`(F i).card = k i + 2` consisting of pairwise disjoint convex sets, satisfying
`HasColorfulIntersectionSet`, such that no `F i` admits a `k i`-dimensional affine
transversal. -/
theorem exists_hasColorfulIntersectionSet_not_hasAffineTransversalSet_euclidean
    (n : ℕ) (k : Fin n → ℕ) :
    ∃ F : Fin n → Finset (Set (EuclideanSpace ℝ (Fin (n + ∑ i, k i)))),
      (∀ i, (F i).card = k i + 2) ∧
      (∀ i, ∀ S ∈ F i, Convex ℝ S) ∧
      (∀ i, ∀ S₁ ∈ F i, ∀ S₂ ∈ F i, S₁ ≠ S₂ → Disjoint S₁ S₂) ∧
      HasColorfulIntersectionSet
        (fun i ↦ (F i : Set (Set (EuclideanSpace ℝ (Fin (n + ∑ i, k i)))))) ∧
      (∀ i, ¬ HasAffineTransversalSet (k i)
        (F i : Set (Set (EuclideanSpace ℝ (Fin (n + ∑ i, k i)))))) := by
  let F : Fin n → Finset (Set (EuclideanSpace ℝ (Fin (n + ∑ i, k i)))) :=
    fun i ↦ Finset.univ.image (optimalityFiberFamily k i)
  have hinj : ∀ i, Function.Injective (optimalityFiberFamily k i) :=
    fun i j₁ j₂ h ↦ by
      have h' := optimalityFiberFamily_injective k (a₁ := ⟨i, j₁⟩) (a₂ := ⟨i, j₂⟩) h
      exact (Sigma.mk.inj_iff.mp h').2 |> eq_of_heq
  have hrange : ∀ i, (F i : Set (Set (EuclideanSpace ℝ (Fin (n + ∑ i, k i))))) =
      Set.range (optimalityFiberFamily k i) := fun i ↦ by
    simp [F]
  refine ⟨F, fun i ↦ ?_, fun i S hS ↦ ?_, fun i S₁ hS₁ S₂ hS₂ hne ↦ ?_, ?_, fun i ↦ ?_⟩
  · rw [Finset.card_image_of_injective _ (hinj i), Finset.card_fin]
  · obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hS
    exact convex_optimalityFiberFamily k i j
  · obtain ⟨j₁, _, rfl⟩ := Finset.mem_image.mp hS₁
    obtain ⟨j₂, _, rfl⟩ := Finset.mem_image.mp hS₂
    exact pairwise_disjoint_optimalityFiberFamily k i (fun hj ↦ hne (hj ▸ rfl))
  · simpa only [hrange] using
      hasColorfulIntersection_iff_set.mp (hasColorfulIntersection_optimalityFiberFamily k)
  · simpa only [hrange i, ← hasAffineTransversal_iff_set] using
      not_hasAffineTransversal_optimalityFiberFamily k i

/-- Optimality of dimension in any finite-dimensional real vector space `E` of dimension
`n + ∑ i, k i` (indexed version). -/
theorem exists_hasColorfulIntersection_not_hasAffineTransversal_finrank
    {E : Type*} [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E]
    (n : ℕ) (k : Fin n → ℕ) (hdim : Module.finrank ℝ E = n + ∑ i, k i) :
    ∃ F : ∀ i, Fin (k i + 2) → Set E,
      (∀ i j, Convex ℝ (F i j)) ∧
      (∀ i j₁ j₂, j₁ ≠ j₂ → Disjoint (F i j₁) (F i j₂)) ∧
      HasColorfulIntersection F ∧
      (∀ i, ¬ HasAffineTransversal (k i) (F i)) := by
  obtain ⟨F₀, hconv, hdisj, hCI, hnoT⟩ :=
    exists_hasColorfulIntersection_not_hasAffineTransversal_euclidean n k
  let e : EuclideanSpace ℝ (Fin (n + ∑ i, k i)) ≃ₗ[ℝ] E :=
    LinearEquiv.ofFinrankEq _ _ (by simp [hdim])
  refine ⟨fun i j ↦ e '' F₀ i j, fun i j ↦ (hconv i j).linear_image e.toLinearMap,
    fun i j₁ j₂ hj ↦ Set.disjoint_image_of_injective e.injective (hdisj i j₁ j₂ hj),
    hCI.linearEquiv e, fun i hT ↦ hnoT i ?_⟩
  have hT' := hT.linearEquiv e.symm
  simpa [Set.image_image] using hT'

/-- Optimality of dimension in any finite-dimensional real vector space `E` of dimension
`n + ∑ i, k i` (`Finset` set-family version). -/
theorem exists_hasColorfulIntersectionSet_not_hasAffineTransversalSet_finrank
    {E : Type*} [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E]
    (n : ℕ) (k : Fin n → ℕ) (hdim : Module.finrank ℝ E = n + ∑ i, k i) :
    ∃ F : Fin n → Finset (Set E),
      (∀ i, (F i).card = k i + 2) ∧
      (∀ i, ∀ S ∈ F i, Convex ℝ S) ∧
      (∀ i, ∀ S₁ ∈ F i, ∀ S₂ ∈ F i, S₁ ≠ S₂ → Disjoint S₁ S₂) ∧
      HasColorfulIntersectionSet (fun i ↦ (F i : Set (Set E))) ∧
      (∀ i, ¬ HasAffineTransversalSet (k i) (F i : Set (Set E))) := by
  classical
  obtain ⟨F₀, hcard, hconv, hdisj, hCI, hnoT⟩ :=
    exists_hasColorfulIntersectionSet_not_hasAffineTransversalSet_euclidean n k
  let e : EuclideanSpace ℝ (Fin (n + ∑ i, k i)) ≃ₗ[ℝ] E :=
    LinearEquiv.ofFinrankEq _ _ (by simp [hdim])
  let img : Set (EuclideanSpace ℝ (Fin (n + ∑ i, k i))) → Set E := fun S ↦ e '' S
  have himg_inj : Function.Injective img := Set.image_injective.mpr e.injective
  let F : Fin n → Finset (Set E) := fun i ↦ (F₀ i).image img
  have hF_coe : ∀ i, (F i : Set (Set E)) = img '' (F₀ i : Set _) := fun i ↦ by
    simp [F, Finset.coe_image]
  refine ⟨F, fun i ↦ ?_, fun i S hS ↦ ?_, fun i S₁ hS₁ S₂ hS₂ hne ↦ ?_, ?_, fun i hT ↦ ?_⟩
  · rw [Finset.card_image_of_injective _ himg_inj, hcard i]
  · obtain ⟨S₀, hS₀, rfl⟩ := Finset.mem_image.mp hS
    exact (hconv i S₀ hS₀).linear_image e.toLinearMap
  · obtain ⟨S₁', hS₁', rfl⟩ := Finset.mem_image.mp hS₁
    obtain ⟨S₂', hS₂', rfl⟩ := Finset.mem_image.mp hS₂
    exact Set.disjoint_image_of_injective e.injective
      (hdisj i S₁' hS₁' S₂' hS₂' (fun h ↦ hne (congrArg img h)))
  · simpa only [hF_coe] using hCI.linearEquiv e
  · have hT' := hT.linearEquiv e.symm
    rw [hF_coe i, Set.image_image] at hT'
    have hcomp : (fun S ↦ e.symm '' (e '' S)) = id := by
      ext S x
      simp
    simp only [img, hcomp, Set.image_id] at hT'
    exact hnoT i hT'

end Papers.arxiv_2112_07907

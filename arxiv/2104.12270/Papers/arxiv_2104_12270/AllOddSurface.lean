module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christian Millichap, Fabian Salinas,
   "Embedding Grid Graphs on Surfaces", arXiv:2104.12270, https://arxiv.org/abs/2104.12270, DOI:
   https://doi.org/10.1007/s00373-022-02488-w. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2104_12270.CubeComplex
public import PaperLib.Combinatorics.Grid.AllOddCube

/-!
# All-Odd Three-Dimensional Grid Surfaces and Proposition 2

Formalizes Subsection 3.1 (`subsec:allodd`, Proposition `prop:3dalloddgenus` and the `(2, 2, 2)`
failure discussion) inside `namespace Papers.arxiv_2104_12270`, bridging the geometric cube
complex `surfaceS α` and boundary 1-skeleton `surfaceBoundaryOneSkeleton α` from `CubeComplex`
with the combinatorial quadrilateral embedding and genus formula from `AllOddCube`.

## Main Declarations

- `Papers.arxiv_2104_12270.isPositiveGridParam_of_allOdd`: every odd-parameter tuple satisfies
  `IsPositiveGridParam`.
- `Papers.arxiv_2104_12270.gridSkeletonY_eq_surfaceBoundaryOneSkeleton`: when all three parameters
  are odd, `gridSkeletonY α = surfaceBoundaryOneSkeleton α`.
- `Papers.arxiv_2104_12270.allOdd_gridSkeletonY_surface_bridge`: geometric realization of the
  Euclidean 1-skeleton `gridSkeletonY α` inside `surfaceS α` and edge-segment covering.
- `Papers.arxiv_2104_12270.prop_3dalloddgenus`: Proposition 2 of the paper (`gridGraph α`
  admits a quadrilateral embedding and attains the girth-4 Euler genus bound).
- `Papers.arxiv_2104_12270.prop_3dalloddgenus_with_surface_skeleton`: Proposition 2 paired with
  the cube-complex boundary 1-skeleton equality and surface inclusion.
- `Papers.arxiv_2104_12270.surfaceBoundaryOneSkeleton_two_two_two_ssubset_gridSkeletonY` and
  `Papers.arxiv_2104_12270.allOdd_construction_fails_even_two_two_two`: strict-inclusion and
  missing-midpoint witnesses showing why the all-odd construction fails for `(2, 2, 2)`.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

namespace Papers.arxiv_2104_12270

section AllOddBridge

/-- Any grid parameter tuple whose entries are all odd satisfies `IsPositiveGridParam`. -/
theorem isPositiveGridParam_of_allOdd {k : ℕ} {α : Fin k → ℕ}
    (hodd : ∀ i : Fin k, α i % 2 = 1) : IsPositiveGridParam α :=
  (isPositiveGridParam_iff α).mpr fun i ↦ by
    have hi := hodd i
    omega

/-- When all three grid parameters are odd, `gridSkeletonY α` coincides with the boundary
1-skeleton `surfaceBoundaryOneSkeleton α` of `surfaceS α`. -/
theorem gridSkeletonY_eq_surfaceBoundaryOneSkeleton (α : Fin 3 → ℕ)
    (hodd : ∀ i : Fin 3, α i % 2 = 1) :
    gridSkeletonY α = surfaceBoundaryOneSkeleton α := by
  rw [gridSkeletonY_eq_cubeUnionWOneSkeleton hodd,
    surfaceBoundaryOneSkeleton_eq_cubeUnionWOneSkeleton]

/-- When all three grid parameters are odd, every vertex of `Combinatorics.Grid.gridGraph α` maps
into `surfaceBoundaryOneSkeleton α`. -/
theorem gridVertexToEuclidean_mem_surfaceBoundaryOneSkeleton {α : Fin 3 → ℕ}
    (hodd : ∀ i : Fin 3, α i % 2 = 1) (v : ∀ i : Fin 3, Fin (α i + 1)) :
    gridVertexToEuclidean α v ∈ surfaceBoundaryOneSkeleton α := by
  rw [← gridSkeletonY_eq_surfaceBoundaryOneSkeleton α hodd]
  exact gridVertexToEuclidean_mem_gridSkeletonY α v

/-- When all three grid parameters are odd, every edge segment of `Combinatorics.Grid.gridGraph α`
lies in `surfaceBoundaryOneSkeleton α`. -/
theorem segment_gridVertexToEuclidean_subset_surfaceBoundaryOneSkeleton {α : Fin 3 → ℕ}
    (hodd : ∀ i : Fin 3, α i % 2 = 1) {u v : ∀ i : Fin 3, Fin (α i + 1)}
    (hadj : (Combinatorics.Grid.gridGraph α).Adj u v) :
    segment ℝ (gridVertexToEuclidean α u) (gridVertexToEuclidean α v) ⊆
      surfaceBoundaryOneSkeleton α := by
  rw [← gridSkeletonY_eq_surfaceBoundaryOneSkeleton α hodd]
  exact segment_gridVertexToEuclidean_subset_gridSkeletonY hadj

/-- Geometric-to-combinatorial bridge for all-odd 3-dimensional grid parameters: `gridSkeletonY α`
matches both `cubeUnionWOneSkeleton α` and `surfaceBoundaryOneSkeleton α`, lies on `surfaceS α`,
and every point of `gridSkeletonY α` lies on an edge segment of `Combinatorics.Grid.gridGraph α`. -/
theorem allOdd_gridSkeletonY_surface_bridge (α : Fin 3 → ℕ) (hodd : ∀ i : Fin 3, α i % 2 = 1) :
    gridSkeletonY α = cubeUnionWOneSkeleton α ∧
      gridSkeletonY α = surfaceBoundaryOneSkeleton α ∧
      gridSkeletonY α ⊆ surfaceS α ∧
      ∀ x ∈ gridSkeletonY α, ∃ u v, (Combinatorics.Grid.gridGraph α).Adj u v ∧
        x ∈ segment ℝ (gridVertexToEuclidean α u) (gridVertexToEuclidean α v) :=
  ⟨gridSkeletonY_eq_cubeUnionWOneSkeleton hodd,
    gridSkeletonY_eq_surfaceBoundaryOneSkeleton α hodd,
    gridSkeletonY_subset_surfaceS hodd,
    fun _ hx ↦ exists_adj_mem_segment_of_mem_gridSkeletonY (isPositiveGridParam_of_allOdd hodd) hx⟩

/-- Every all-odd 3-dimensional grid graph admits a strong orientable quadrilateral embedding and
attains the girth-4 Euler genus formula (Proposition 2 of the paper). -/
theorem prop_3dalloddgenus (α : Fin 3 → ℕ) (hodd : ∀ i : Fin 3, α i % 2 = 1) :
    (Combinatorics.Grid.gridGraph α).AdmitsQuadrilateralEmbedding ∧
      ((Combinatorics.Grid.gridGraph α).graphGenus : ℚ) =
        1 + ((Combinatorics.Grid.gridGraph α).edgeFinset.card : ℚ) / 4 -
          (Fintype.card (∀ i : Fin 3, Fin (α i + 1)) : ℚ) / 2 :=
  ⟨Combinatorics.Grid.admitsQuadrilateralEmbedding_gridGraph_three_odd α hodd,
    Combinatorics.Grid.graphGenus_gridGraph_three_odd α hodd⟩

/-- Combined geometric surface-skeleton and combinatorial quadrilateral-genus statement for
all-odd 3-dimensional grid graphs (Proposition 2 together with its `CubeComplex` realization). -/
theorem prop_3dalloddgenus_with_surface_skeleton (α : Fin 3 → ℕ)
    (hodd : ∀ i : Fin 3, α i % 2 = 1) :
    gridSkeletonY α = surfaceBoundaryOneSkeleton α ∧
      gridSkeletonY α ⊆ surfaceS α ∧
      (Combinatorics.Grid.gridGraph α).AdmitsQuadrilateralEmbedding ∧
      ((Combinatorics.Grid.gridGraph α).graphGenus : ℚ) =
        1 + ((Combinatorics.Grid.gridGraph α).edgeFinset.card : ℚ) / 4 -
          (Fintype.card (∀ i : Fin 3, Fin (α i + 1)) : ℚ) / 2 :=
  ⟨gridSkeletonY_eq_surfaceBoundaryOneSkeleton α hodd,
    gridSkeletonY_subset_surfaceS hodd,
    (prop_3dalloddgenus α hodd).1,
    (prop_3dalloddgenus α hodd).2⟩

end AllOddBridge

section TwoTwoTwoFailure

/-- For `(2, 2, 2)`, the surface boundary 1-skeleton `surfaceBoundaryOneSkeleton ![2, 2, 2]` is a
strict subset of `gridSkeletonY ![2, 2, 2]`. -/
theorem surfaceBoundaryOneSkeleton_two_two_two_ssubset_gridSkeletonY :
    surfaceBoundaryOneSkeleton ![2, 2, 2] ⊂ gridSkeletonY ![2, 2, 2] := by
  rw [surfaceBoundaryOneSkeleton_eq_cubeUnionWOneSkeleton]
  exact cubeUnionWOneSkeleton_two_two_two_ssubset_gridSkeletonY

/-- Geometric failure of the all-odd cube-complex construction on `(2, 2, 2)`: both
`cubeUnionWOneSkeleton ![2, 2, 2]` and `surfaceBoundaryOneSkeleton ![2, 2, 2]` are proper subsets
of `gridSkeletonY ![2, 2, 2]`, witnessed by `!₂[2, 2, 1 / 2]` outside `cubeUnionW ![2, 2, 2]`. -/
theorem allOdd_construction_fails_even_two_two_two :
    cubeUnionWOneSkeleton ![2, 2, 2] ⊂ gridSkeletonY ![2, 2, 2] ∧
      !₂[2, 2, (1 / 2 : ℝ)] ∈ gridSkeletonY ![2, 2, 2] \ cubeUnionW ![2, 2, 2] ∧
      surfaceBoundaryOneSkeleton ![2, 2, 2] ⊂ gridSkeletonY ![2, 2, 2] :=
  ⟨cubeUnionWOneSkeleton_two_two_two_ssubset_gridSkeletonY,
    mem_gridSkeletonY_two_two_two_witness,
    surfaceBoundaryOneSkeleton_two_two_two_ssubset_gridSkeletonY⟩

end TwoTwoTwoFailure

end Papers.arxiv_2104_12270

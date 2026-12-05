/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yi Huang, Ziyang Meng, "Distributed
   algorithms for the least square solution of linear equations", arXiv:2105.09298,
   https://arxiv.org/abs/2105.09298. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.ODE.SemistableLinear
public import PaperLib.NumericalAnalysis.LinearAlgebra.LeastSquares
public import Mathlib.Combinatorics.SimpleGraph.LapMatrix
public import Mathlib.LinearAlgebra.Matrix.Kronecker

import Mathlib.Analysis.Matrix.Order
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Shared Least-Squares, Graph Laplacian, and Matrix Block Helpers

Shared preliminaries for the formalization of Huang and Meng,
*Distributed algorithms for the least square solution of linear equations* (`arXiv:2105.09298`):

1. **Least-squares characterization (Lemma 1)**: bridges coordinate Euclidean minimization
   `IsLeastSquaresVector` to `Matrix.IsLeastSquaresSol`, normal equations `Aᵀ *ᵥ (A *ᵥ x - b) = 0`,
   existence of least-squares solutions, and exact-solution detection.
2. **Connected undirected graph Laplacian and Kronecker helpers**: positive semidefiniteness,
   kernel and image characterizations (`G.lapMatrix ℝ *ᵥ x = 0 ↔ ∀ i j, x i = x j`,
   `∑ i, v i = 0 → ∃ z, G.lapMatrix ℝ *ᵥ z = v`), zero column-sum identity, Kronecker extension
   `L_G ⊗ₖ 1`, block-diagonal positive semidefiniteness, and row selection matrices
   `rowSelectMatrix`.

## Main declarations

* `Papers.arxiv_2105_09298.IsLeastSquaresVector`,
  `Papers.arxiv_2105_09298.lemma1_isLeastSquaresVector_iff_normal_eq`,
  `Papers.arxiv_2105_09298.exists_isLeastSquaresVector`,
  `Papers.arxiv_2105_09298.isLeastSquaresVector_exact_iff_exists`.
* `Papers.arxiv_2105_09298.lapMatrix_posSemidef_real`,
  `Papers.arxiv_2105_09298.lapMatrix_mulVec_eq_zero_iff_const`,
  `Papers.arxiv_2105_09298.sum_lapMatrix_mulVec_eq_zero`,
  `Papers.arxiv_2105_09298.exists_lapMatrix_mulVec_eq_of_sum_eq_zero`,
  `Papers.arxiv_2105_09298.kronecker_lapMatrix_one_posSemidef`,
  `Papers.arxiv_2105_09298.kronecker_lapMatrix_one_mulVec_apply`,
  `Papers.arxiv_2105_09298.kronecker_lapMatrix_one_mulVec_eq_zero_iff`,
  `Papers.arxiv_2105_09298.sum_kronecker_lapMatrix_one_mulVec_eq_zero`,
  `Papers.arxiv_2105_09298.exists_kronecker_lapMatrix_one_mulVec_eq_of_sum_eq_zero`,
  `Papers.arxiv_2105_09298.blockDiagonal'_posSemidef`,
  `Papers.arxiv_2105_09298.rowSelectMatrix`,
  `Papers.arxiv_2105_09298.sum_transpose_rowSelectMatrix_mulVec`.

## Source correspondence

- `distributed_solver_TAC_v4.tex:288-299` (Problem `\eqref{1}`--`\eqref{2}` and Lemma 1):
  `IsLeastSquaresVector`, `lemma1_isLeastSquaresVector_iff_normal_eq`,
  `exists_isLeastSquaresVector`.
- `distributed_solver_TAC_v4.tex:319-375, 464-595` (Graph Laplacians, Kronecker products, and
  identity row partitions $E_{ij}$): `lapMatrix_posSemidef_real`,
  `lapMatrix_mulVec_eq_zero_iff_const`, `sum_lapMatrix_mulVec_eq_zero`,
  `exists_lapMatrix_mulVec_eq_of_sum_eq_zero`, `kronecker_lapMatrix_one_posSemidef`,
  `kronecker_lapMatrix_one_mulVec_eq_zero_iff`,
  `exists_kronecker_lapMatrix_one_mulVec_eq_of_sum_eq_zero`, `rowSelectMatrix`.

## Formalization Notes

None in this module.
-/

namespace Papers.arxiv_2105_09298

public section

open Matrix SimpleGraph
open scoped Kronecker

/-! ### Lemma 1: Least-Squares Minimizers and Normal Equations -/

section LeastSquares

/-- Coordinate characterization of a least-squares solution `x* ∈ ℝⁿ` for `A x = b`:
`‖A x* - b‖² ≤ ‖A y - b‖²` for every `y ∈ ℝⁿ`. -/
def IsLeastSquaresVector {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (b : Fin m → ℝ) (x : Fin n → ℝ) : Prop :=
  ∀ y : Fin n → ℝ, ∑ i : Fin m, ((A *ᵥ x) i - b i) ^ 2 ≤ ∑ i : Fin m, ((A *ᵥ y) i - b i) ^ 2

/-- Definitional unfolding of `IsLeastSquaresVector`. -/
theorem isLeastSquaresVector_def {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (b : Fin m → ℝ) (x : Fin n → ℝ) :
    IsLeastSquaresVector A b x =
      (∀ y : Fin n → ℝ,
        ∑ i : Fin m, ((A *ᵥ x) i - b i) ^ 2 ≤ ∑ i : Fin m, ((A *ᵥ y) i - b i) ^ 2) := by
  rfl

/-- Characterization of `IsLeastSquaresVector`. -/
@[simp, grind =]
theorem isLeastSquaresVector_iff {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    {b : Fin m → ℝ} {x : Fin n → ℝ} :
    IsLeastSquaresVector A b x ↔
      ∀ y : Fin n → ℝ,
        ∑ i : Fin m, ((A *ᵥ x) i - b i) ^ 2 ≤ ∑ i : Fin m, ((A *ᵥ y) i - b i) ^ 2 := by
  rfl

private lemma euclideanSpace_norm_sq_sub {k : ℕ} (u v : EuclideanSpace ℝ (Fin k)) :
    ‖u - v‖ ^ 2 = ∑ i : Fin k, (u i - v i) ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp [Real.norm_eq_abs, sq_abs]

private lemma toEuclideanLin_toLp_apply {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (v : EuclideanSpace ℝ (Fin n)) (i : Fin m) :
    A.toEuclideanLin v i = (A *ᵥ v.ofLp) i := by
  simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply]

/-- `IsLeastSquaresVector A b x` holds if and only if `x` (embedded in `EuclideanSpace ℝ (Fin n)`)
satisfies `Matrix.IsLeastSquaresSol`. -/
theorem isLeastSquaresVector_iff_isLeastSquaresSol {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (b : Fin m → ℝ) (x : Fin n → ℝ) :
    IsLeastSquaresVector A b x ↔
      A.IsLeastSquaresSol (WithLp.toLp 2 b) (WithLp.toLp 2 x) := by
  rw [isLeastSquaresVector_iff, Matrix.isLeastSquaresSol_iff]
  constructor
  · intro h y
    have hsq := h y.ofLp
    have hnorm :
        ‖A.toEuclideanLin (WithLp.toLp 2 x) - WithLp.toLp 2 b‖ ^ 2 ≤
          ‖A.toEuclideanLin y - WithLp.toLp 2 b‖ ^ 2 := by
      simpa only [euclideanSpace_norm_sq_sub, toEuclideanLin_toLp_apply, WithLp.ofLp_toLp]
        using hsq
    exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1 hnorm
  · intro h y
    have hnorm := h (WithLp.toLp 2 y)
    have hsq :
        ‖A.toEuclideanLin (WithLp.toLp 2 x) - WithLp.toLp 2 b‖ ^ 2 ≤
          ‖A.toEuclideanLin (WithLp.toLp 2 y) - WithLp.toLp 2 b‖ ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hnorm 2
    simpa only [euclideanSpace_norm_sq_sub, toEuclideanLin_toLp_apply, WithLp.ofLp_toLp] using hsq

/-- **Lemma 1 (`distributed_solver_TAC_v4.tex:297-299`).** A vector `x* ∈ ℝⁿ` is a least-squares
solution of `A x = b` if and only if `Aᵀ *ᵥ (A *ᵥ x* - b) = 0`. -/
theorem lemma1_isLeastSquaresVector_iff_normal_eq {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (b : Fin m → ℝ) (x : Fin n → ℝ) :
    IsLeastSquaresVector A b x ↔ Aᵀ *ᵥ (A *ᵥ x - b) = 0 := by
  rw [isLeastSquaresVector_iff_isLeastSquaresSol, Matrix.isLeastSquaresSol_iff_normal_mulVec]
  simp only [conjTranspose_eq_transpose_of_trivial, Matrix.mulVec_mulVec, Matrix.mulVec_sub,
    sub_eq_zero]

/-- Every linear system `A x = b` over `ℝ` admits at least one least-squares solution. -/
theorem exists_isLeastSquaresVector {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ) :
    ∃ x : Fin n → ℝ, IsLeastSquaresVector A b x := by
  let bE : EuclideanSpace ℝ (Fin m) := WithLp.toLp 2 b
  let xE : EuclideanSpace ℝ (Fin n) := A.pinv.toEuclideanLin bE
  refine ⟨xE.ofLp, ?_⟩
  rw [isLeastSquaresVector_iff_isLeastSquaresSol]
  simpa [bE, xE] using Matrix.isLeastSquaresSol_pinv A bE

/-- A least-squares solution `x*` is an exact solution (`A *ᵥ x* = b`) if and only if `A x = b`
admitting at least one exact solution holds. -/
theorem isLeastSquaresVector_exact_iff_exists {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    {b : Fin m → ℝ} {x : Fin n → ℝ} (hx : IsLeastSquaresVector A b x) :
    A *ᵥ x = b ↔ ∃ y : Fin n → ℝ, A *ᵥ y = b := by
  constructor
  · intro hAx
    exact ⟨x, hAx⟩
  · rintro ⟨y, hy⟩
    have hle := hx y
    have hy0 : ∑ i : Fin m, ((A *ᵥ y) i - b i) ^ 2 = 0 := by
      simp [hy]
    rw [hy0] at hle
    have hx0 : ∑ i : Fin m, ((A *ᵥ x) i - b i) ^ 2 = 0 :=
      le_antisymm hle (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    rw [Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ sq_nonneg _)] at hx0
    ext i
    exact sub_eq_zero.1 (sq_eq_zero_iff.1 (hx0 i (Finset.mem_univ i)))

/-- If `LinearMap.ker A.mulVecLin = ⊥`, any two least-squares solutions of `A x = b` coincide. -/
theorem isLeastSquaresVector_unique_of_ker_eq_bot {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    (hker : LinearMap.ker A.mulVecLin = ⊥) {b : Fin m → ℝ} {x₁ x₂ : Fin n → ℝ}
    (hx₁ : IsLeastSquaresVector A b x₁) (hx₂ : IsLeastSquaresVector A b x₂) :
    x₁ = x₂ := by
  have hn₁ := (lemma1_isLeastSquaresVector_iff_normal_eq A b x₁).1 hx₁
  have hn₂ := (lemma1_isLeastSquaresVector_iff_normal_eq A b x₂).1 hx₂
  have hdiff_normal : Aᵀ *ᵥ (A *ᵥ (x₁ - x₂)) = 0 := by
    rw [Matrix.mulVec_sub]
    have hsub : Aᵀ *ᵥ (A *ᵥ x₁ - b) - Aᵀ *ᵥ (A *ᵥ x₂ - b) = 0 := by rw [hn₁, hn₂, sub_self]
    rw [← Matrix.mulVec_sub] at hsub
    simpa [sub_sub_sub_cancel_right] using hsub
  have hdot0 : (x₁ - x₂) ⬝ᵥ (Aᵀ *ᵥ (A *ᵥ (x₁ - x₂))) = 0 := by
    rw [hdiff_normal, dotProduct_zero]
  have hnorm0 : (A *ᵥ (x₁ - x₂)) ⬝ᵥ (A *ᵥ (x₁ - x₂)) = 0 := by
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose] at hdot0
    exact hdot0
  have hAx : A *ᵥ (x₁ - x₂) = 0 := by
    rw [← star_trivial (A *ᵥ (x₁ - x₂))] at hnorm0
    exact dotProduct_star_self_eq_zero.1 hnorm0
  have hmem : x₁ - x₂ ∈ LinearMap.ker A.mulVecLin := LinearMap.mem_ker.2 hAx
  rw [hker, Submodule.mem_bot] at hmem
  exact sub_eq_zero.1 hmem

end LeastSquares

/-! ### Double-Layered Network Connectivity (Assumption 2), Graph Laplacians, and Block Helpers -/

section GraphLaplacianHelpers

/-- **Assumption 2 (`distributed_solver_TAC_v4.tex:466-468`).** In the double-layered multi-agent
network, the outer cluster graph `G_outer` and every inner cluster graph `G_inner i` are
undirected and connected. -/
def HetAssumption2 {c : ℕ} {c_sub : Fin c → ℕ} (G_outer : SimpleGraph (Fin c))
    (G_inner : ∀ i : Fin c, SimpleGraph (Fin (c_sub i))) : Prop :=
  G_outer.Connected ∧ ∀ i : Fin c, (G_inner i).Connected

/-- Definitional unfolding of `HetAssumption2`. -/
theorem hetAssumption2_def {c : ℕ} {c_sub : Fin c → ℕ} (G_outer : SimpleGraph (Fin c))
    (G_inner : ∀ i : Fin c, SimpleGraph (Fin (c_sub i))) :
    HetAssumption2 G_outer G_inner =
      (G_outer.Connected ∧ ∀ i : Fin c, (G_inner i).Connected) := by rfl

/-- Characterization of `HetAssumption2`. -/
@[simp, grind =]
theorem hetAssumption2_iff {c : ℕ} {c_sub : Fin c → ℕ}
    {G_outer : SimpleGraph (Fin c)} {G_inner : ∀ i : Fin c, SimpleGraph (Fin (c_sub i))} :
    HetAssumption2 G_outer G_inner ↔ G_outer.Connected ∧ ∀ i : Fin c, (G_inner i).Connected :=
  Iff.rfl

/-- The real Laplacian matrix `G.lapMatrix ℝ` of any finite simple graph is positive
semidefinite. -/
theorem lapMatrix_posSemidef_real {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] : (G.lapMatrix ℝ).PosSemidef :=
  SimpleGraph.posSemidef_lapMatrix ℝ G

/-- For a connected undirected simple graph `G`, `G.lapMatrix ℝ *ᵥ x = 0` holds if and only if
`x` is constant across all vertices. -/
theorem lapMatrix_mulVec_eq_zero_iff_const {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.Connected) {x : V → ℝ} :
    G.lapMatrix ℝ *ᵥ x = 0 ↔ ∀ i j : V, x i = x j := by
  rw [SimpleGraph.lapMatrix_mulVec_eq_zero_iff_forall_reachable]
  exact ⟨fun h i j ↦ h i j (hG.preconnected i j), fun h i j _ ↦ h i j⟩

/-- The sum of all entries of `G.lapMatrix ℝ *ᵥ x` vanishes for every vector `x`. -/
theorem sum_lapMatrix_mulVec_eq_zero {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (x : V → ℝ) :
    ∑ i : V, (G.lapMatrix ℝ *ᵥ x) i = 0 := by
  have h1 : (1 : V → ℝ) ⬝ᵥ (G.lapMatrix ℝ *ᵥ x) = 0 := by
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, (G.isSymm_lapMatrix ℝ).eq,
      G.lapMatrix_mulVec_one_eq_zero ℝ, zero_dotProduct]
  simpa [dotProduct] using h1

/-- For a connected simple graph `G`, any vector `v : V → ℝ` with zero entry sum lies in the
image of `G.lapMatrix ℝ`. -/
theorem exists_lapMatrix_mulVec_eq_of_sum_eq_zero {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.Connected) {v : V → ℝ}
    (hv : ∑ i : V, v i = 0) :
    ∃ z : V → ℝ, G.lapMatrix ℝ *ᵥ z = v := by
  let L : (V → ℝ) →ₗ[ℝ] (V → ℝ) := (G.lapMatrix ℝ).mulVecLin
  let f : (V → ℝ) →ₗ[ℝ] ℝ :=
    { toFun := fun w ↦ ∑ i : V, w i
      map_add' := fun w₁ w₂ ↦ by simp [Finset.sum_add_distrib]
      map_smul' := fun c w ↦ by simp [Finset.mul_sum] }
  let S : Submodule ℝ (V → ℝ) := LinearMap.ker f
  have hrange_le : LinearMap.range L ≤ S := by
    rintro _ ⟨z, rfl⟩
    rw [LinearMap.mem_ker]
    exact sum_lapMatrix_mulVec_eq_zero G z
  have : Nonempty V := hG.nonempty
  let v₀ : V := Classical.arbitrary V
  have hker_le : LinearMap.ker L ≤ Submodule.span ℝ {(1 : V → ℝ)} := by
    intro w hw
    rw [Submodule.mem_span_singleton]
    refine ⟨w v₀, ?_⟩
    have hconst := (lapMatrix_mulVec_eq_zero_iff_const hG).1 (LinearMap.mem_ker.1 hw)
    ext i
    simp [hconst v₀ i]
  have h1ne : (1 : V → ℝ) ≠ 0 := fun h ↦ by simpa using congrFun h v₀
  have hker_dim : Module.finrank ℝ (LinearMap.ker L) ≤ 1 :=
    (Submodule.finrank_mono hker_le).trans (by rw [finrank_span_singleton h1ne])
  have hf_top : LinearMap.range f = ⊤ := by
    rw [eq_top_iff]
    intro r _
    rw [LinearMap.mem_range]
    refine ⟨((r / (Fintype.card V : ℝ)) • (1 : V → ℝ)), ?_⟩
    have hcard : (Fintype.card V : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_pos.ne'
    simp [f, Finset.sum_const, nsmul_eq_mul, hcard]
  have hS_dim : Module.finrank ℝ S + 1 = Fintype.card V := by
    have h1 := LinearMap.finrank_range_add_finrank_ker f
    rw [hf_top, finrank_top, Module.finrank_pi, Module.finrank_self, add_comm] at h1
    simpa [S] using h1
  have hL_dim : Module.finrank ℝ (LinearMap.range L) + Module.finrank ℝ (LinearMap.ker L) =
      Fintype.card V := by
    have h1 := LinearMap.finrank_range_add_finrank_ker L
    simpa [Module.finrank_pi, Module.finrank_self] using h1
  have hfin_le : Module.finrank ℝ S ≤ Module.finrank ℝ (LinearMap.range L) := by omega
  have hrange_eq : LinearMap.range L = S :=
    Submodule.eq_of_le_of_finrank_le hrange_le hfin_le
  have hvS : v ∈ LinearMap.range L := by
    rw [hrange_eq, LinearMap.mem_ker]
    exact hv
  exact hvS

/-- The Kronecker product `G.lapMatrix ℝ ⊗ₖ (1 : Matrix α α ℝ)` is positive semidefinite. -/
theorem kronecker_lapMatrix_one_posSemidef {V α : Type*} [Fintype V] [DecidableEq V]
    [Finite α] [DecidableEq α] (G : SimpleGraph V) [DecidableRel G.Adj] :
    (G.lapMatrix ℝ ⊗ₖ (1 : Matrix α α ℝ)).PosSemidef := by
  let _ := Fintype.ofFinite α
  exact (lapMatrix_posSemidef_real G).kronecker Matrix.PosSemidef.one

/-- Evaluation of `(L ⊗ₖ (1 : Matrix α α ℝ)) *ᵥ x` at coordinate `(i, k)`. -/
@[simp]
theorem kronecker_lapMatrix_one_mulVec_apply {V α : Type*} [Fintype V] [Fintype α] [DecidableEq α]
    (L : Matrix V V ℝ) (x : V × α → ℝ) (i : V) (k : α) :
    ((L ⊗ₖ (1 : Matrix α α ℝ)) *ᵥ x) (i, k) = ∑ j : V, L i j * x (j, k) := by
  rw [Matrix.mulVec, dotProduct, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp [Matrix.kroneckerMap_apply, Matrix.one_apply]

/-- For a connected simple graph `G`, `(G.lapMatrix ℝ ⊗ₖ 1) *ᵥ x = 0` holds if and only if
`x (i, k) = x (j, k)` for all `i, j : V` and `k : α`. -/
theorem kronecker_lapMatrix_one_mulVec_eq_zero_iff {V α : Type*} [Fintype V] [DecidableEq V]
    [Fintype α] [DecidableEq α] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : G.Connected) (x : V × α → ℝ) :
    (G.lapMatrix ℝ ⊗ₖ (1 : Matrix α α ℝ)) *ᵥ x = 0 ↔ ∀ i j : V, ∀ k : α, x (i, k) = x (j, k) := by
  constructor
  · intro hx i j k
    have hslice : G.lapMatrix ℝ *ᵥ (fun v ↦ x (v, k)) = 0 := by
      ext v
      have hv := congrFun hx (v, k)
      rw [kronecker_lapMatrix_one_mulVec_apply] at hv
      simpa [Matrix.mulVec, dotProduct] using hv
    exact (lapMatrix_mulVec_eq_zero_iff_const hG).1 hslice i j
  · intro hconst
    ext ⟨i, k⟩
    rw [kronecker_lapMatrix_one_mulVec_apply, Pi.zero_apply]
    have hslice : G.lapMatrix ℝ *ᵥ (fun v ↦ x (v, k)) = 0 :=
      (lapMatrix_mulVec_eq_zero_iff_const hG).2 fun u v ↦ hconst u v k
    simpa [Matrix.mulVec, dotProduct] using congrFun hslice i

/-- Summing `(G.lapMatrix ℝ ⊗ₖ 1) *ᵥ x` over the graph vertex index `V` yields `0` in every
coordinate `k : α`. -/
theorem sum_kronecker_lapMatrix_one_mulVec_eq_zero {V α : Type*} [Fintype V] [DecidableEq V]
    [Fintype α] [DecidableEq α] (G : SimpleGraph V) [DecidableRel G.Adj]
    (x : V × α → ℝ) (k : α) :
    ∑ i : V, ((G.lapMatrix ℝ ⊗ₖ (1 : Matrix α α ℝ)) *ᵥ x) (i, k) = 0 := by
  simp_rw [kronecker_lapMatrix_one_mulVec_apply]
  simpa [Matrix.mulVec, dotProduct] using sum_lapMatrix_mulVec_eq_zero G (fun j ↦ x (j, k))

/-- For a connected simple graph `G`, any vector `v : V × α → ℝ` whose slices satisfy
`∑ i : V, v (i, k) = 0` for every `k : α` lies in the image of `G.lapMatrix ℝ ⊗ₖ 1`. -/
theorem exists_kronecker_lapMatrix_one_mulVec_eq_of_sum_eq_zero {V α : Type*} [Fintype V]
    [DecidableEq V] [Fintype α] [DecidableEq α] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : G.Connected) {v : V × α → ℝ} (hv : ∀ k : α, ∑ i : V, v (i, k) = 0) :
    ∃ z : V × α → ℝ, (G.lapMatrix ℝ ⊗ₖ (1 : Matrix α α ℝ)) *ᵥ z = v := by
  choose z hz using fun k : α ↦ exists_lapMatrix_mulVec_eq_of_sum_eq_zero hG (hv k)
  refine ⟨fun ⟨i, k⟩ ↦ z k i, ?_⟩
  ext ⟨i, k⟩
  rw [kronecker_lapMatrix_one_mulVec_apply]
  simpa [Matrix.mulVec, dotProduct] using congrFun (hz k) i

/-- A block-diagonal matrix `Matrix.blockDiagonal' M` is positive semidefinite whenever every
diagonal block `M i` is positive semidefinite. -/
theorem blockDiagonal'_posSemidef {ι : Type*} {κ : ι → Type*} [Finite ι] [DecidableEq ι]
    [∀ i, Finite (κ i)] {M : ∀ i, Matrix (κ i) (κ i) ℝ}
    (hM : ∀ i, (M i).PosSemidef) :
    (Matrix.blockDiagonal' M).PosSemidef := by
  classical
  let _ := Fintype.ofFinite ι
  let _ (i : ι) := Fintype.ofFinite (κ i)
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun x ↦ ?_
  · rw [Matrix.isHermitian_iff_isSymm]
    ext ⟨i, a⟩ ⟨j, b⟩
    by_cases hij : i = j
    · subst hij
      simpa [Matrix.blockDiagonal'_apply] using ((hM i).isHermitian.apply b a).symm
    · simp [Matrix.blockDiagonal'_apply, hij, Ne.symm hij]
  · have hquad :
        star x ⬝ᵥ (Matrix.blockDiagonal' M *ᵥ x) =
          ∑ i : ι, star (fun a ↦ x ⟨i, a⟩) ⬝ᵥ (M i *ᵥ fun a ↦ x ⟨i, a⟩) := by
      simp [dotProduct, Matrix.mulVec, Matrix.blockDiagonal'_apply, Fintype.sum_sigma,
        Finset.mul_sum]
    rw [hquad]
    exact Finset.sum_nonneg fun i _ ↦ (hM i).dotProduct_mulVec_nonneg (fun a ↦ x ⟨i, a⟩)

end GraphLaplacianHelpers

/-! ### Row-Partition Identity Selection Matrices `E_{ij}` -/

section RowSelectMatrix

/-- The row-selection matrix `E : Matrix (Fin p) (Fin q) ℝ` associated with an index map
`r : Fin p → Fin q`, having `1` at `(i, r i)` and `0` elsewhere (`E_{ij}` in
`distributed_solver_TAC_v4.tex:494, 574`). -/
def rowSelectMatrix {p q : ℕ} (r : Fin p → Fin q) : Matrix (Fin p) (Fin q) ℝ :=
  Matrix.of fun i j ↦ if r i = j then 1 else 0

/-- Definitional unfolding of `rowSelectMatrix`. -/
theorem rowSelectMatrix_def {p q : ℕ} (r : Fin p → Fin q) :
    rowSelectMatrix r = Matrix.of fun i j ↦ if r i = j then (1 : ℝ) else 0 := by rfl

/-- Entrywise evaluation of `rowSelectMatrix`. -/
@[simp, grind =]
theorem rowSelectMatrix_apply {p q : ℕ} (r : Fin p → Fin q) (i : Fin p) (j : Fin q) :
    rowSelectMatrix r i j = if r i = j then 1 else 0 := by rfl

/-- Left-multiplication by `rowSelectMatrix r` restricts a vector `v : Fin q → ℝ` along `r`. -/
@[simp]
theorem rowSelectMatrix_mulVec_apply {p q : ℕ} (r : Fin p → Fin q) (v : Fin q → ℝ) (i : Fin p) :
    (rowSelectMatrix r *ᵥ v) i = v (r i) := by
  simp [Matrix.mulVec, dotProduct]

/-- For any equivalence `e : (Σ j : α, Fin (d j)) ≃ Fin q`, the row-selection matrices
`E j = rowSelectMatrix (fun r ↦ e ⟨j, r⟩)` assemble into the transpose map from stacked blocks
back to `Fin q`. -/
theorem sum_transpose_rowSelectMatrix_mulVec {α : Type*} [Fintype α]
    {q : ℕ} {d : α → ℕ} (e : (Σ j : α, Fin (d j)) ≃ Fin q)
    (w : ∀ j : α, Fin (d j) → ℝ) (k : Fin q) :
    (∑ j : α, ((rowSelectMatrix (fun r ↦ e ⟨j, r⟩))ᵀ *ᵥ w j) k) =
      w (e.symm k).1 (e.symm k).2 := by
  classical
  simp only [Matrix.mulVec_transpose, Matrix.vecMul, dotProduct, rowSelectMatrix_apply]
  have hterm (j : α) :
      (∑ i : Fin (d j), w j i * (if e ⟨j, i⟩ = k then (1 : ℝ) else 0)) =
        if hj : (e.symm k).1 = j then w j (hj ▸ (e.symm k).2) else 0 := by
    by_cases hj : (e.symm k).1 = j
    · have heq :
          Finset.sum Finset.univ (fun i : Fin (d j) ↦
              w j i * (if e ⟨j, i⟩ = k then (1 : ℝ) else 0)) =
            w j (hj ▸ (e.symm k).2) := by
        rw [Finset.sum_eq_single (hj ▸ (e.symm k).2)]
        · have he_eq : e ⟨j, hj ▸ (e.symm k).2⟩ = k := by
            cases hj
            exact e.apply_symm_apply k
          simp [he_eq]
        · intro i _ hi
          have hne : e ⟨j, i⟩ ≠ k := by
            intro hk
            have hk' : e.symm k = ⟨j, i⟩ := e.symm_apply_eq.2 hk.symm
            cases hj
            have : i = (e.symm k).2 := by
              simpa using (Sigma.ext_iff.1 hk'.symm).2
            exact hi this
          simp [hne]
        · simp
      simpa [hj] using heq
    · simp only [hj, ↓reduceDIte]
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      have hne : e ⟨j, i⟩ ≠ k := by
        intro hk
        have hk' := e.symm_apply_eq.2 hk.symm
        exact hj (congrArg Sigma.fst hk')
      simp [hne]
  simp_rw [hterm]
  rw [Finset.sum_eq_single (e.symm k).1]
  · simp
  · intro j _ hj
    simp [Ne.symm hj]
  · simp

/-- Identity partition reconstruction: for `e : (Σ j : α, Fin (d j)) ≃ Fin q`, summing
`(E j)ᵀ *ᵥ (E j *ᵥ v)` recovers `v`. -/
theorem sum_transpose_rowSelectMatrix_mulVec_self {α : Type*} [Fintype α]
    {q : ℕ} {d : α → ℕ} (e : (Σ j : α, Fin (d j)) ≃ Fin q) (v : Fin q → ℝ) :
    (∑ j : α, (rowSelectMatrix (fun r ↦ e ⟨j, r⟩))ᵀ *ᵥ
      (rowSelectMatrix (fun r ↦ e ⟨j, r⟩) *ᵥ v)) = v := by
  ext k
  rw [Finset.sum_apply, sum_transpose_rowSelectMatrix_mulVec e
    (fun j ↦ rowSelectMatrix (fun r ↦ e ⟨j, r⟩) *ᵥ v) k, rowSelectMatrix_mulVec_apply]
  change v (e (e.symm k)) = v k
  rw [e.apply_symm_apply]

/-- For an injective row-selection map `r : Fin p → Fin q`,
`rowSelectMatrix r * (rowSelectMatrix r)ᵀ = 1`. -/
theorem rowSelectMatrix_mul_transpose_self {p q : ℕ} {r : Fin p → Fin q}
    (hr : Function.Injective r) :
    rowSelectMatrix r * (rowSelectMatrix r)ᵀ = 1 := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.transpose_apply, rowSelectMatrix_apply, Matrix.one_apply]
  rw [Finset.sum_eq_single (r i)]
  · by_cases hij : i = j
    · subst hij; simp
    · have hne : r j ≠ r i := fun h ↦ hij (hr h).symm
      simp [hij, hne]
  · intro k _ hk
    simp [Ne.symm hk]
  · simp

/-- Matrix-level identity partition `\sum_j E_j^T E_j = I_q` (`col(E_{i1}, ..., E_{i c_i}) = I`,
`distributed_solver_TAC_v4.tex:494, 574`). -/
theorem sum_transpose_mul_rowSelectMatrix {α : Type*} [Fintype α]
    {q : ℕ} {d : α → ℕ} (e : (Σ j : α, Fin (d j)) ≃ Fin q) :
    (∑ j : α, (rowSelectMatrix (fun r ↦ e ⟨j, r⟩))ᵀ *
      rowSelectMatrix (fun r ↦ e ⟨j, r⟩)) = 1 := by
  ext a b
  rw [Matrix.sum_apply]
  have hcol :
      (∑ j : α, ((rowSelectMatrix (fun r ↦ e ⟨j, r⟩))ᵀ *
        rowSelectMatrix (fun r ↦ e ⟨j, r⟩)) a b) =
      (∑ j : α, (rowSelectMatrix (fun r ↦ e ⟨j, r⟩))ᵀ *ᵥ
        (rowSelectMatrix (fun r ↦ e ⟨j, r⟩) *ᵥ Pi.single b 1)) a := by
    rw [Finset.sum_apply]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp [Matrix.mul_apply, Matrix.mulVec, dotProduct, Pi.single_apply]
  rw [hcol, sum_transpose_rowSelectMatrix_mulVec_self e (Pi.single b (1 : ℝ)), Pi.single_apply,
    Matrix.one_apply, eq_comm]

end RowSelectMatrix

end

end Papers.arxiv_2105_09298

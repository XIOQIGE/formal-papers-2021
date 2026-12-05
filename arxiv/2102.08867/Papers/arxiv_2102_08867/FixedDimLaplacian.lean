module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mehmet Emin Aktas, Esra Akbas, "Hypergraph
   Laplacians in Diffusion Framework", arXiv:2102.08867 (v1), https://arxiv.org/abs/2102.08867.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Matrix.Basic
public import TauCeti.AlgebraicTopology.SimplicialComplex.Cell

/-!
# Fixed-Dimension Hypergraph Laplacians on Simplicial Complexes

Formalization of Section 2 (graph and simplicial Hodge Laplacians) and Section 3.1
(`def:inc`, `def:lapkk`, `def:lapk`, and the combinatorial neighbor-count interpretation) of
Mehmet Emin Aktas and Esra Akbas, *Hypergraph Laplacians in Diffusion Framework*
(`arXiv:2102.08867v1`).

## Main declarations

- `Papers.«arxiv-2102.08867».graphDegreeMatrix`,
  `Papers.«arxiv-2102.08867».graphAdjacencyMatrix`,
  `Papers.«arxiv-2102.08867».graphLaplacian`: weighted graph degree, adjacency, and Laplacian
  matrices `L = D - A`.
- `Papers.«arxiv-2102.08867».unitWeight`, `Papers.«arxiv-2102.08867».weightMatrix`,
  `Papers.«arxiv-2102.08867».weightInvMatrix`: unit simplicial weight and diagonal simplex weight
  matrices `W_k` and `W_k⁻¹`.
- `Papers.«arxiv-2102.08867».incidenceMatrix`: cross-dimensional incidence matrix `D_{p,r}`
  between `p`-simplices and `r`-simplices (`\label{def:inc}`).
- `Papers.«arxiv-2102.08867».simplicialUpLaplacian`,
  `Papers.«arxiv-2102.08867».simplicialDownLaplacian`: Horak–Jost weighted up and down simplicial
  Laplacians.
- `Papers.«arxiv-2102.08867».fixedDimPairLaplacian`: Laplacian `\mathcal{L}_{k,l}` between
  `k`-simplices through `l`-simplices (`\label{def:lapkk}`).
- `Papers.«arxiv-2102.08867».fixedDimLaplacian`: fixed-dimension hypergraph Laplacian
  `\mathcal{L}_k` between `k`-simplices through all simplices of dimension `≤ n`
  (`\label{def:lapk}`), together with weighted self-adjointness, unweighted symmetry, and
  diagonal/off-diagonal neighbor-count formulas.

## Source correspondence

- `template.tex` (`arXiv:2102.08867v1`):
  - Section 2.2.1 (`template.tex:106-111`): `graphDegreeMatrix`, `graphAdjacencyMatrix`,
    `graphLaplacian`, `graphLaplacian_transpose`, `graphLaplacian_row_sum_zero`.
  - Section 2.2.2 (`template.tex:144-157`): `unitWeight`, `weightMatrix`, `weightInvMatrix`,
    `simplicialUpLaplacian`, `simplicialDownLaplacian`.
  - Definition 1 (`\label{def:inc}`, `template.tex:168-176`): `incidenceMatrix`,
    `incidenceMatrix_apply`, `incidenceMatrix_eq_one_iff`, `incidenceMatrix_eq_zero_iff`,
    `incidenceMatrix_eq_zero_of_gt`.
  - Definition 2 (`\label{def:lapkk}`, `template.tex:180-188`): `fixedDimPairLaplacian`,
    `fixedDimPairLaplacian_of_lt`, `fixedDimPairLaplacian_of_gt`, `fixedDimPairLaplacian_self`,
    `fixedDimPairLaplacian_succ_right`, `fixedDimPairLaplacian_succ_left`,
    `fixedDimPairLaplacian_unit_of_lt`, `fixedDimPairLaplacian_unit_of_gt`,
    `weightMatrix_mul_fixedDimPairLaplacian_transpose`, `fixedDimPairLaplacian_unit_transpose`.
  - Definition 3 (`\label{def:lapk}`, `template.tex:190-196`) and combinatorial interpretation
    (`template.tex:252`): `fixedDimLaplacian`, `weightMatrix_mul_fixedDimLaplacian_transpose`,
    `fixedDimLaplacian_unit_transpose`, `fixedDimLaplacian_unit_apply_eq_sum_card`,
    `fixedDimLaplacian_unit_diag_eq_sum_card`.

## Formalization notes

- In Definition 2 (`\label{def:lapkk}`, `template.tex:183-186`), the printed formulas swap the
  weight matrices `W_k` and `W_l` (`W_l⁻¹ D_{k,l}^T W_k D_{k,l}` for `k < l` and
  `D_{l,k} W_k⁻¹ D_{l,k}^T W_l` for `k > l`), causing a matrix-dimension mismatch whenever
  `n_k ≠ n_l`. We formalize the dimensionally consistent weighted generalization of Section 2.2.2,
  `W_k⁻¹ D_{k,l}^T W_l D_{k,l}` (`k < l`) and `D_{l,k} W_l⁻¹ D_{l,k}^T W_k` (`k > l`), which agrees
  with the printed formulas in the unweighted case `W_k = I` and specializes to the Horak–Jost up
  and down Laplacians when `l = k ± 1`.
-/

public section

noncomputable section

open scoped Matrix

namespace Papers.arxiv_2102_08867

/-! ### 1. Graph Laplacian preliminaries -/

section GraphLaplacian

variable {V : Type*}

/-- Weighted degree diagonal matrix `D(i, i) = ∑ j, w i j` of a weighted graph on `V`. -/
def graphDegreeMatrix [DecidableEq V] [Fintype V] (w : V → V → ℝ) : Matrix V V ℝ :=
  Matrix.diagonal fun i ↦ ∑ j : V, w i j

/-- Definitional characterization of `graphDegreeMatrix`. -/
theorem graphDegreeMatrix_def [DecidableEq V] [Fintype V] (w : V → V → ℝ) :
    graphDegreeMatrix w = Matrix.diagonal fun i ↦ ∑ j : V, w i j := by rfl

/-- Evaluation of `graphDegreeMatrix` at `(i, j)`. -/
@[simp]
theorem graphDegreeMatrix_apply [DecidableEq V] [Fintype V] (w : V → V → ℝ) (i j : V) :
    graphDegreeMatrix w i j = if i = j then ∑ k : V, w i k else 0 := by
  simp [graphDegreeMatrix, Matrix.diagonal_apply]

/-- Weighted adjacency matrix `A(i, j) = w i j` of a weighted graph on `V`. -/
def graphAdjacencyMatrix (w : V → V → ℝ) : Matrix V V ℝ :=
  Matrix.of w

/-- Definitional characterization of `graphAdjacencyMatrix`. -/
theorem graphAdjacencyMatrix_def (w : V → V → ℝ) :
    graphAdjacencyMatrix w = Matrix.of w := by rfl

/-- Evaluation of `graphAdjacencyMatrix` at `(i, j)`. -/
@[simp]
theorem graphAdjacencyMatrix_apply (w : V → V → ℝ) (i j : V) :
    graphAdjacencyMatrix w i j = w i j := by rfl

/-- Graph Laplacian `L = D - A` of a weighted graph on `V`. -/
def graphLaplacian [DecidableEq V] [Fintype V] (w : V → V → ℝ) : Matrix V V ℝ :=
  graphDegreeMatrix w - graphAdjacencyMatrix w

/-- Definitional characterization of `graphLaplacian`. -/
theorem graphLaplacian_def [DecidableEq V] [Fintype V] (w : V → V → ℝ) :
    graphLaplacian w = graphDegreeMatrix w - graphAdjacencyMatrix w := by rfl

/-- Entrywise formula for `graphLaplacian`. -/
@[simp]
theorem graphLaplacian_apply [DecidableEq V] [Fintype V] (w : V → V → ℝ) (i j : V) :
    graphLaplacian w i j = (if i = j then ∑ k : V, w i k else 0) - w i j := by
  simp [graphLaplacian]

/-- Diagonal entries of `graphLaplacian` when `w i i = 0`. -/
theorem graphLaplacian_diag_of_zero_self [DecidableEq V] [Fintype V] {w : V → V → ℝ}
    (hdiag : ∀ i : V, w i i = 0) (i : V) :
    graphLaplacian w i i = ∑ k : V, w i k := by
  simp [hdiag i]

/-- Off-diagonal entries of `graphLaplacian`. -/
theorem graphLaplacian_offDiag [DecidableEq V] [Fintype V] (w : V → V → ℝ) {i j : V}
    (hij : i ≠ j) :
    graphLaplacian w i j = -w i j := by
  simp [hij]

/-- The graph Laplacian of a symmetric weight function is symmetric. -/
theorem graphLaplacian_transpose [DecidableEq V] [Fintype V] {w : V → V → ℝ}
    (hsym : ∀ i j : V, w i j = w j i) :
    (graphLaplacian w)ᵀ = graphLaplacian w := by
  ext i j
  by_cases hij : i = j
  · subst hij
    simp
  · simp [hij, Ne.symm hij, hsym j i]

/-- Every row of `graphLaplacian` sums to zero. -/
theorem graphLaplacian_row_sum_zero [DecidableEq V] [Fintype V] (w : V → V → ℝ) (i : V) :
    ∑ j : V, graphLaplacian w i j = 0 := by
  simp [Finset.sum_sub_distrib]

end GraphLaplacian

/-! ### 2. Simplex weight matrices and cross-dimensional incidence matrices -/

section SimplicialLaplacian

variable {ι : Type*}

/-- The unit simplicial weight assigning `1` to every simplex in every dimension. -/
def unitWeight (K : AbstractSimplicialComplex ι) (k : ℕ) (_σ : K.RealizationCell k) : ℝ :=
  1

/-- Definitional characterization of `unitWeight`. -/
theorem unitWeight_def (K : AbstractSimplicialComplex ι) :
    unitWeight K = fun _ _ ↦ 1 := by rfl

/-- Evaluation of `unitWeight` at any simplex is `1`. -/
@[simp]
theorem unitWeight_apply (K : AbstractSimplicialComplex ι) (k : ℕ) (σ : K.RealizationCell k) :
    unitWeight K k σ = 1 := by rfl

/-- Diagonal weight matrix `W_k` on `k`-simplices of `K` with diagonal entries `w k σ`. -/
def weightMatrix [DecidableEq ι] (K : AbstractSimplicialComplex ι)
    (w : ∀ k : ℕ, K.RealizationCell k → ℝ) (k : ℕ) :
    Matrix (K.RealizationCell k) (K.RealizationCell k) ℝ :=
  Matrix.diagonal (w k)

/-- Definitional characterization of `weightMatrix`. -/
theorem weightMatrix_def [DecidableEq ι] (K : AbstractSimplicialComplex ι)
    (w : ∀ k : ℕ, K.RealizationCell k → ℝ) (k : ℕ) :
    weightMatrix K w k = Matrix.diagonal (w k) := by rfl

/-- Evaluation of `weightMatrix` at `(σ, τ)`. -/
@[simp]
theorem weightMatrix_apply [DecidableEq ι] (K : AbstractSimplicialComplex ι)
    (w : ∀ k : ℕ, K.RealizationCell k → ℝ) (k : ℕ) (σ τ : K.RealizationCell k) :
    weightMatrix K w k σ τ = if σ = τ then w k σ else 0 := by
  simp [weightMatrix, Matrix.diagonal_apply]

/-- For unit weights, `weightMatrix` is the identity matrix. -/
@[simp]
theorem weightMatrix_unit [DecidableEq ι] (K : AbstractSimplicialComplex ι) (k : ℕ) :
    weightMatrix K (unitWeight K) k = 1 := by
  ext σ τ
  by_cases h : σ = τ <;> simp [h, Matrix.one_apply]

/-- Inverse diagonal weight matrix `W_k⁻¹` on `k`-simplices with diagonal entries `(w k σ)⁻¹`. -/
def weightInvMatrix [DecidableEq ι] (K : AbstractSimplicialComplex ι)
    (w : ∀ k : ℕ, K.RealizationCell k → ℝ) (k : ℕ) :
    Matrix (K.RealizationCell k) (K.RealizationCell k) ℝ :=
  Matrix.diagonal fun σ ↦ (w k σ)⁻¹

/-- Definitional characterization of `weightInvMatrix`. -/
theorem weightInvMatrix_def [DecidableEq ι] (K : AbstractSimplicialComplex ι)
    (w : ∀ k : ℕ, K.RealizationCell k → ℝ) (k : ℕ) :
    weightInvMatrix K w k = Matrix.diagonal fun σ ↦ (w k σ)⁻¹ := by rfl

/-- Evaluation of `weightInvMatrix` at `(σ, τ)`. -/
@[simp]
theorem weightInvMatrix_apply [DecidableEq ι] (K : AbstractSimplicialComplex ι)
    (w : ∀ k : ℕ, K.RealizationCell k → ℝ) (k : ℕ) (σ τ : K.RealizationCell k) :
    weightInvMatrix K w k σ τ = if σ = τ then (w k σ)⁻¹ else 0 := by
  simp [weightInvMatrix, Matrix.diagonal_apply]

/-- For unit weights, `weightInvMatrix` is the identity matrix. -/
@[simp]
theorem weightInvMatrix_unit [DecidableEq ι] (K : AbstractSimplicialComplex ι) (k : ℕ) :
    weightInvMatrix K (unitWeight K) k = 1 := by
  ext σ τ
  by_cases h : σ = τ <;> simp [h, Matrix.one_apply]

/-- For positive simplicial weights, `W_k * W_k⁻¹ = 1`. -/
theorem weightMatrix_mul_weightInvMatrix [DecidableEq ι] {K : AbstractSimplicialComplex ι}
    {w : ∀ k : ℕ, K.RealizationCell k → ℝ} (hw : ∀ k σ, 0 < w k σ)
    (k : ℕ) [Fintype (K.RealizationCell k)] :
    weightMatrix K w k * weightInvMatrix K w k = 1 := by
  ext σ τ
  by_cases h : σ = τ
  · subst h
    simp [Matrix.mul_apply, mul_inv_cancel₀ (hw k σ).ne']
  · simp [Matrix.mul_apply, h]

/-- For positive simplicial weights, `W_k⁻¹ * W_k = 1`. -/
theorem weightInvMatrix_mul_weightMatrix [DecidableEq ι] {K : AbstractSimplicialComplex ι}
    {w : ∀ k : ℕ, K.RealizationCell k → ℝ} (hw : ∀ k σ, 0 < w k σ)
    (k : ℕ) [Fintype (K.RealizationCell k)] :
    weightInvMatrix K w k * weightMatrix K w k = 1 := by
  ext σ τ
  by_cases h : σ = τ
  · subst h
    simp [Matrix.mul_apply, inv_mul_cancel₀ (hw k σ).ne']
  · simp [Matrix.mul_apply, h]

/-- Cross-dimensional incidence matrix `D_{p,r}` between `p`-simplices and `r`-simplices
(`Definition 1`, `\label{def:inc}`): entry `(τ, σ)` is `1` if `σ` is a face of `τ` and `0`
otherwise. -/
def incidenceMatrix [DecidableEq ι] (K : AbstractSimplicialComplex ι) (p r : ℕ) :
    Matrix (K.RealizationCell r) (K.RealizationCell p) ℝ :=
  Matrix.of fun τ σ ↦ if σ.1.1 ⊆ τ.1.1 then 1 else 0

/-- Definitional characterization of `incidenceMatrix`. -/
theorem incidenceMatrix_def [DecidableEq ι] (K : AbstractSimplicialComplex ι) (p r : ℕ) :
    incidenceMatrix K p r = Matrix.of fun τ σ ↦ if σ.1.1 ⊆ τ.1.1 then 1 else 0 := by rfl

/-- Evaluation of `incidenceMatrix K p r` at `(τ, σ)`. -/
@[simp]
theorem incidenceMatrix_apply [DecidableEq ι] (K : AbstractSimplicialComplex ι) (p r : ℕ)
    (τ : K.RealizationCell r) (σ : K.RealizationCell p) :
    incidenceMatrix K p r τ σ = if σ.1.1 ⊆ τ.1.1 then 1 else 0 := by rfl

/-- `incidenceMatrix K p r τ σ = 1` if and only if `σ` is a face of `τ`. -/
theorem incidenceMatrix_eq_one_iff [DecidableEq ι] (K : AbstractSimplicialComplex ι) (p r : ℕ)
    (τ : K.RealizationCell r) (σ : K.RealizationCell p) :
    incidenceMatrix K p r τ σ = 1 ↔ σ.1.1 ⊆ τ.1.1 := by
  simp

/-- `incidenceMatrix K p r τ σ = 0` if and only if `σ` is not a face of `τ`. -/
theorem incidenceMatrix_eq_zero_iff [DecidableEq ι] (K : AbstractSimplicialComplex ι) (p r : ℕ)
    (τ : K.RealizationCell r) (σ : K.RealizationCell p) :
    incidenceMatrix K p r τ σ = 0 ↔ ¬ σ.1.1 ⊆ τ.1.1 := by
  simp

/-- When `r < p`, no `p`-simplex can be a subset of an `r`-simplex, so `D_{p,r} = 0`. -/
theorem incidenceMatrix_eq_zero_of_gt [DecidableEq ι] (K : AbstractSimplicialComplex ι)
    {p r : ℕ} (h : r < p) :
    incidenceMatrix K p r = 0 := by
  ext τ σ
  have hnot : ¬ σ.1.1 ⊆ τ.1.1 := by
    intro hsub
    have hcard := Finset.card_le_card hsub
    omega
  simp [hnot]

/-- Horak–Jost weighted up simplicial Laplacian `\mathcal{L}_i^{\mathrm{up}} =
W_i⁻¹ D_i^T W_{i+1} D_i` (`template.tex:154`). -/
def simplicialUpLaplacian [DecidableEq ι] (K : AbstractSimplicialComplex ι)
    (w : ∀ k : ℕ, K.RealizationCell k → ℝ) (i : ℕ)
    [Fintype (K.RealizationCell i)] [Fintype (K.RealizationCell (i + 1))] :
    Matrix (K.RealizationCell i) (K.RealizationCell i) ℝ :=
  weightInvMatrix K w i * (incidenceMatrix K i (i + 1))ᵀ *
    weightMatrix K w (i + 1) * incidenceMatrix K i (i + 1)

/-- Definitional characterization of `simplicialUpLaplacian`. -/
theorem simplicialUpLaplacian_def [DecidableEq ι] (K : AbstractSimplicialComplex ι)
    (w : ∀ k : ℕ, K.RealizationCell k → ℝ) (i : ℕ)
    [Fintype (K.RealizationCell i)] [Fintype (K.RealizationCell (i + 1))] :
    simplicialUpLaplacian K w i =
      weightInvMatrix K w i * (incidenceMatrix K i (i + 1))ᵀ *
        weightMatrix K w (i + 1) * incidenceMatrix K i (i + 1) := by rfl

/-- Horak–Jost weighted down simplicial Laplacian `\mathcal{L}_i^{\mathrm{down}} =
D_{i-1} W_{i-1}⁻¹ D_{i-1}^T W_i` (`template.tex:156`), indexed by `p = i - 1`. -/
def simplicialDownLaplacian [DecidableEq ι] (K : AbstractSimplicialComplex ι)
    (w : ∀ k : ℕ, K.RealizationCell k → ℝ) (p : ℕ)
    [Fintype (K.RealizationCell p)] [Fintype (K.RealizationCell (p + 1))] :
    Matrix (K.RealizationCell (p + 1)) (K.RealizationCell (p + 1)) ℝ :=
  incidenceMatrix K p (p + 1) * weightInvMatrix K w p *
    (incidenceMatrix K p (p + 1))ᵀ * weightMatrix K w (p + 1)

/-- Definitional characterization of `simplicialDownLaplacian`. -/
theorem simplicialDownLaplacian_def [DecidableEq ι] (K : AbstractSimplicialComplex ι)
    (w : ∀ k : ℕ, K.RealizationCell k → ℝ) (p : ℕ)
    [Fintype (K.RealizationCell p)] [Fintype (K.RealizationCell (p + 1))] :
    simplicialDownLaplacian K w p =
      incidenceMatrix K p (p + 1) * weightInvMatrix K w p *
        (incidenceMatrix K p (p + 1))ᵀ * weightMatrix K w (p + 1) := by rfl

/-! ### 3. Fixed-dimension hypergraph Laplacians (`\label{def:lapkk}`, `\label{def:lapk}`) -/

/-- Laplacian `\mathcal{L}_{k,l}` between `k`-simplices through `l`-simplices (`Definition 2`,
`\label{def:lapkk}`), using the dimensionally consistent weight ordering
`W_k⁻¹ D_{k,l}^T W_l D_{k,l}` for `k < l` and `D_{l,k} W_l⁻¹ D_{l,k}^T W_k` for `l < k` (and `0`
for `k = l`). -/
def fixedDimPairLaplacian [DecidableEq ι] (K : AbstractSimplicialComplex ι)
    (w : ∀ k : ℕ, K.RealizationCell k → ℝ) (k l : ℕ)
    [Fintype (K.RealizationCell k)] [Fintype (K.RealizationCell l)] :
    Matrix (K.RealizationCell k) (K.RealizationCell k) ℝ :=
  if k < l then
    weightInvMatrix K w k * (incidenceMatrix K k l)ᵀ *
      weightMatrix K w l * incidenceMatrix K k l
  else if l < k then
    incidenceMatrix K l k * weightInvMatrix K w l *
      (incidenceMatrix K l k)ᵀ * weightMatrix K w k
  else
    0

/-- Definitional characterization of `fixedDimPairLaplacian`. -/
theorem fixedDimPairLaplacian_def [DecidableEq ι] (K : AbstractSimplicialComplex ι)
    (w : ∀ k : ℕ, K.RealizationCell k → ℝ) (k l : ℕ)
    [Fintype (K.RealizationCell k)] [Fintype (K.RealizationCell l)] :
    fixedDimPairLaplacian K w k l =
      if k < l then
        weightInvMatrix K w k * (incidenceMatrix K k l)ᵀ *
          weightMatrix K w l * incidenceMatrix K k l
      else if l < k then
        incidenceMatrix K l k * weightInvMatrix K w l *
          (incidenceMatrix K l k)ᵀ * weightMatrix K w k
      else
        0 := by rfl

/-- When `k < l`, `\mathcal{L}_{k,l} = W_k⁻¹ D_{k,l}^T W_l D_{k,l}`. -/
theorem fixedDimPairLaplacian_of_lt [DecidableEq ι] (K : AbstractSimplicialComplex ι)
    (w : ∀ k : ℕ, K.RealizationCell k → ℝ) {k l : ℕ} (h : k < l)
    [Fintype (K.RealizationCell k)] [Fintype (K.RealizationCell l)] :
    fixedDimPairLaplacian K w k l =
      weightInvMatrix K w k * (incidenceMatrix K k l)ᵀ *
        weightMatrix K w l * incidenceMatrix K k l := by
  simp [fixedDimPairLaplacian, h]

/-- When `l < k`, `\mathcal{L}_{k,l} = D_{l,k} W_l⁻¹ D_{l,k}^T W_k`. -/
theorem fixedDimPairLaplacian_of_gt [DecidableEq ι] (K : AbstractSimplicialComplex ι)
    (w : ∀ k : ℕ, K.RealizationCell k → ℝ) {k l : ℕ} (h : l < k)
    [Fintype (K.RealizationCell k)] [Fintype (K.RealizationCell l)] :
    fixedDimPairLaplacian K w k l =
      incidenceMatrix K l k * weightInvMatrix K w l *
        (incidenceMatrix K l k)ᵀ * weightMatrix K w k := by
  have hnot : ¬ k < l := Nat.not_lt_of_gt h
  simp [fixedDimPairLaplacian, hnot, h]

/-- When `l = k`, `\mathcal{L}_{k,k} = 0`. -/
@[simp]
theorem fixedDimPairLaplacian_self [DecidableEq ι] (K : AbstractSimplicialComplex ι)
    (w : ∀ k : ℕ, K.RealizationCell k → ℝ) (k : ℕ) [Fintype (K.RealizationCell k)] :
    fixedDimPairLaplacian K w k k = 0 := by
  simp [fixedDimPairLaplacian]

/-- For `l = k + 1`, `\mathcal{L}_{k,k+1}` coincides with the Horak–Jost up simplicial
Laplacian `\mathcal{L}_k^{\mathrm{up}}`. -/
theorem fixedDimPairLaplacian_succ_right [DecidableEq ι] (K : AbstractSimplicialComplex ι)
    (w : ∀ k : ℕ, K.RealizationCell k → ℝ) (k : ℕ)
    [Fintype (K.RealizationCell k)] [Fintype (K.RealizationCell (k + 1))] :
    fixedDimPairLaplacian K w k (k + 1) = simplicialUpLaplacian K w k :=
  fixedDimPairLaplacian_of_lt K w (Nat.lt_succ_self k)

/-- For `k = l + 1`, `\mathcal{L}_{l+1,l}` coincides with the Horak–Jost down simplicial
Laplacian `\mathcal{L}_{l+1}^{\mathrm{down}}`. -/
theorem fixedDimPairLaplacian_succ_left [DecidableEq ι] (K : AbstractSimplicialComplex ι)
    (w : ∀ k : ℕ, K.RealizationCell k → ℝ) (l : ℕ)
    [Fintype (K.RealizationCell l)] [Fintype (K.RealizationCell (l + 1))] :
    fixedDimPairLaplacian K w (l + 1) l = simplicialDownLaplacian K w l :=
  fixedDimPairLaplacian_of_gt K w (Nat.lt_succ_self l)

/-- In the unweighted case `w = unitWeight K`, `\mathcal{L}_{k,l} = D_{k,l}^T D_{k,l}`
for `k < l`. -/
theorem fixedDimPairLaplacian_unit_of_lt [DecidableEq ι] (K : AbstractSimplicialComplex ι)
    {k l : ℕ} (h : k < l) [Fintype (K.RealizationCell k)] [Fintype (K.RealizationCell l)] :
    fixedDimPairLaplacian K (unitWeight K) k l =
      (incidenceMatrix K k l)ᵀ * incidenceMatrix K k l := by
  rw [fixedDimPairLaplacian_of_lt K _ h]
  simp

/-- In the unweighted case `w = unitWeight K`, `\mathcal{L}_{k,l} = D_{l,k} D_{l,k}^T`
for `l < k`. -/
theorem fixedDimPairLaplacian_unit_of_gt [DecidableEq ι] (K : AbstractSimplicialComplex ι)
    {k l : ℕ} (h : l < k) [Fintype (K.RealizationCell k)] [Fintype (K.RealizationCell l)] :
    fixedDimPairLaplacian K (unitWeight K) k l =
      incidenceMatrix K l k * (incidenceMatrix K l k)ᵀ := by
  rw [fixedDimPairLaplacian_of_gt K _ h]
  simp

/-- The unweighted pair Laplacian `\mathcal{L}_{k,l}` is symmetric. -/
theorem fixedDimPairLaplacian_unit_transpose [DecidableEq ι] (K : AbstractSimplicialComplex ι)
    (k l : ℕ) [Fintype (K.RealizationCell k)] [Fintype (K.RealizationCell l)] :
    (fixedDimPairLaplacian K (unitWeight K) k l)ᵀ =
      fixedDimPairLaplacian K (unitWeight K) k l := by
  by_cases hlt : k < l
  · rw [fixedDimPairLaplacian_unit_of_lt K hlt, Matrix.transpose_mul, Matrix.transpose_transpose]
  · by_cases hgt : l < k
    · rw [fixedDimPairLaplacian_unit_of_gt K hgt, Matrix.transpose_mul, Matrix.transpose_transpose]
    · simp [fixedDimPairLaplacian, hlt, hgt]

/-- For any positive weight function `w`, `W_k \mathcal{L}_{k,l}` is symmetric. -/
theorem weightMatrix_mul_fixedDimPairLaplacian_transpose [DecidableEq ι]
    {K : AbstractSimplicialComplex ι}
    {w : ∀ k : ℕ, K.RealizationCell k → ℝ} (hw : ∀ k σ, 0 < w k σ)
    (k l : ℕ) [Fintype (K.RealizationCell k)] [Fintype (K.RealizationCell l)] :
    (weightMatrix K w k * fixedDimPairLaplacian K w k l)ᵀ =
      weightMatrix K w k * fixedDimPairLaplacian K w k l := by
  by_cases hlt : k < l
  · rw [fixedDimPairLaplacian_of_lt K w hlt]
    have hmul : weightMatrix K w k *
        (weightInvMatrix K w k * (incidenceMatrix K k l)ᵀ *
          weightMatrix K w l * incidenceMatrix K k l) =
        (incidenceMatrix K k l)ᵀ * weightMatrix K w l * incidenceMatrix K k l := by
      simp [← Matrix.mul_assoc, weightMatrix_mul_weightInvMatrix hw k]
    rw [hmul, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose]
    have hW : (weightMatrix K w l)ᵀ = weightMatrix K w l := by
      simp [weightMatrix, Matrix.diagonal_transpose]
    rw [hW, Matrix.mul_assoc]
  · by_cases hgt : l < k
    · rw [fixedDimPairLaplacian_of_gt K w hgt]
      simp only [Matrix.transpose_mul, Matrix.transpose_transpose]
      have hWk : (weightMatrix K w k)ᵀ = weightMatrix K w k := by
        simp [weightMatrix, Matrix.diagonal_transpose]
      have hWl : (weightInvMatrix K w l)ᵀ = weightInvMatrix K w l := by
        simp [weightInvMatrix, Matrix.diagonal_transpose]
      rw [hWk, hWl]
      simp only [Matrix.mul_assoc]
    · simp [fixedDimPairLaplacian, hlt, hgt]

/-- Entrywise formula for the unweighted pair Laplacian `\mathcal{L}_{k,l}` (`k ≠ l`):
`(σ₁, σ₂)` counts the `l`-simplices `τ` incident to both `σ₁` and `σ₂`. -/
theorem fixedDimPairLaplacian_unit_apply_of_ne [DecidableEq ι]
    (K : AbstractSimplicialComplex ι) {k l : ℕ} (hne : k ≠ l)
    [Fintype (K.RealizationCell k)] [Fintype (K.RealizationCell l)]
    (σ₁ σ₂ : K.RealizationCell k) :
    fixedDimPairLaplacian K (unitWeight K) k l σ₁ σ₂ =
      ((Finset.univ.filter fun τ : K.RealizationCell l ↦
        (σ₁.1.1 ⊆ τ.1.1 ∨ τ.1.1 ⊆ σ₁.1.1) ∧
          (σ₂.1.1 ⊆ τ.1.1 ∨ τ.1.1 ⊆ σ₂.1.1)).card : ℝ) := by
  rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
  · rw [fixedDimPairLaplacian_unit_of_lt K hlt, Matrix.mul_apply, Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_congr rfl fun τ _ ↦ ?_
    have hnot₁ : ¬ τ.1.1 ⊆ σ₁.1.1 := by
      intro hsub
      have := Finset.card_le_card hsub
      omega
    have hnot₂ : ¬ τ.1.1 ⊆ σ₂.1.1 := by
      intro hsub
      have := Finset.card_le_card hsub
      omega
    by_cases h₁ : σ₁.1.1 ⊆ τ.1.1 <;> by_cases h₂ : σ₂.1.1 ⊆ τ.1.1 <;>
      simp [h₁, h₂, hnot₁, hnot₂]
  · rw [fixedDimPairLaplacian_unit_of_gt K hgt, Matrix.mul_apply, Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_congr rfl fun τ _ ↦ ?_
    have hnot₁ : ¬ σ₁.1.1 ⊆ τ.1.1 := by
      intro hsub
      have := Finset.card_le_card hsub
      omega
    have hnot₂ : ¬ σ₂.1.1 ⊆ τ.1.1 := by
      intro hsub
      have := Finset.card_le_card hsub
      omega
    by_cases h₁ : τ.1.1 ⊆ σ₁.1.1 <;> by_cases h₂ : τ.1.1 ⊆ σ₂.1.1 <;>
      simp [h₁, h₂, hnot₁, hnot₂]

/-- Fixed-dimension hypergraph Laplacian `\mathcal{L}_k = \sum_{l \neq k} \mathcal{L}_{k,l}`
between `k`-simplices through all other simplices of dimension `≤ n` (`Definition 3`,
`\label{def:lapk}`). -/
def fixedDimLaplacian [DecidableEq ι] (K : AbstractSimplicialComplex ι)
    (w : ∀ k : ℕ, K.RealizationCell k → ℝ) (n k : ℕ) [∀ l, Fintype (K.RealizationCell l)] :
    Matrix (K.RealizationCell k) (K.RealizationCell k) ℝ :=
  ∑ l ∈ (Finset.range (n + 1)).erase k, fixedDimPairLaplacian K w k l

/-- Definitional characterization of `fixedDimLaplacian`. -/
theorem fixedDimLaplacian_def [DecidableEq ι] (K : AbstractSimplicialComplex ι)
    (w : ∀ k : ℕ, K.RealizationCell k → ℝ) (n k : ℕ) [∀ l, Fintype (K.RealizationCell l)] :
    fixedDimLaplacian K w n k =
      ∑ l ∈ (Finset.range (n + 1)).erase k, fixedDimPairLaplacian K w k l := by rfl

/-- The unweighted fixed-dimension hypergraph Laplacian `\mathcal{L}_k` is symmetric. -/
theorem fixedDimLaplacian_unit_transpose [DecidableEq ι] (K : AbstractSimplicialComplex ι)
    (n k : ℕ) [∀ l, Fintype (K.RealizationCell l)] :
    (fixedDimLaplacian K (unitWeight K) n k)ᵀ =
      fixedDimLaplacian K (unitWeight K) n k := by
  simp only [fixedDimLaplacian, Matrix.transpose_sum]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  exact fixedDimPairLaplacian_unit_transpose K k l

/-- For any positive weight function `w`, `W_k \mathcal{L}_k` is symmetric. -/
theorem weightMatrix_mul_fixedDimLaplacian_transpose [DecidableEq ι]
    {K : AbstractSimplicialComplex ι}
    {w : ∀ k : ℕ, K.RealizationCell k → ℝ} (hw : ∀ k σ, 0 < w k σ)
    (n k : ℕ) [∀ l, Fintype (K.RealizationCell l)] :
    (weightMatrix K w k * fixedDimLaplacian K w n k)ᵀ =
      weightMatrix K w k * fixedDimLaplacian K w n k := by
  simp only [fixedDimLaplacian, Matrix.mul_sum, Matrix.transpose_sum]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  exact weightMatrix_mul_fixedDimPairLaplacian_transpose hw k l

/-- Entrywise combinatorial formula for the unweighted fixed-dimension Laplacian
`\mathcal{L}_k(σ₁, σ₂)` (`template.tex:252`): it equals the total number of simplices `τ` of
dimension `l ∈ {0, ..., n} \ {k}` incident to both `σ₁` and `σ₂`. -/
theorem fixedDimLaplacian_unit_apply_eq_sum_card [DecidableEq ι]
    (K : AbstractSimplicialComplex ι) (n k : ℕ) [∀ l, Fintype (K.RealizationCell l)]
    (σ₁ σ₂ : K.RealizationCell k) :
    fixedDimLaplacian K (unitWeight K) n k σ₁ σ₂ =
      ∑ l ∈ (Finset.range (n + 1)).erase k,
        ((Finset.univ.filter fun τ : K.RealizationCell l ↦
          (σ₁.1.1 ⊆ τ.1.1 ∨ τ.1.1 ⊆ σ₁.1.1) ∧
            (σ₂.1.1 ⊆ τ.1.1 ∨ τ.1.1 ⊆ σ₂.1.1)).card : ℝ) := by
  simp only [fixedDimLaplacian, Matrix.sum_apply]
  refine Finset.sum_congr rfl fun l hl ↦ ?_
  have hne : k ≠ l := (Finset.ne_of_mem_erase hl).symm
  exact fixedDimPairLaplacian_unit_apply_of_ne K hne σ₁ σ₂

/-- Diagonal entry formula (`template.tex:252`): `\mathcal{L}_k(σ, σ)` in the unweighted case is
the total number of neighboring simplices `τ` of `σ` of dimension `l ∈ {0, ..., n} \ {k}`. -/
theorem fixedDimLaplacian_unit_diag_eq_sum_card [DecidableEq ι]
    (K : AbstractSimplicialComplex ι) (n k : ℕ) [∀ l, Fintype (K.RealizationCell l)]
    (σ : K.RealizationCell k) :
    fixedDimLaplacian K (unitWeight K) n k σ σ =
      ∑ l ∈ (Finset.range (n + 1)).erase k,
        ((Finset.univ.filter fun τ : K.RealizationCell l ↦
          σ.1.1 ⊆ τ.1.1 ∨ τ.1.1 ⊆ σ.1.1).card : ℝ) := by
  rw [fixedDimLaplacian_unit_apply_eq_sum_card]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  simp

end SimplicialLaplacian

end Papers.arxiv_2102_08867

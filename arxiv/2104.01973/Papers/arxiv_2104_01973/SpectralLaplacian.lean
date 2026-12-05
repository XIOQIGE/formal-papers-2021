module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Timoteo Carletti, Duccio Fanelli,
   "Dynamical systems on hypergraphs", arXiv:2104.01973 (v1), https://arxiv.org/abs/2104.01973.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2104_01973.HypergraphOperators
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic

/-!
# Spectral Properties of Higher-Order Laplacians

This module formalizes the symmetry, negative semidefiniteness, eigenvalue bounds, and
similarity relations for the combinatorial higher-order Laplacian $\mathbf{L}^H$, the symmetric
normalized higher-order Laplacian $\mathcal{L}^{\mathit{sym}}$, and the consensus higher-order
Laplacian $\mathcal{L}$ from Sections 2.1 and 3 of Timoteo Carletti and Duccio Fanelli,
*Dynamical systems on hypergraphs* (`arXiv:2104.01973v1`).

## Main declarations

- `Papers.arxiv_2104_01973.isSymm_combHyperLaplacian`,
  `Papers.arxiv_2104_01973.isHermitian_combHyperLaplacian`: symmetry and Hermitian property of
  $\mathbf{L}^H = \mathbf{D} - \mathbf{d}$.
- `Papers.arxiv_2104_01973.combHyperLaplacian_mulVec_one`: row-sum annihilation
  $\mathbf{L}^H \mathbf{1} = 0$.
- `Papers.arxiv_2104_01973.combHyperLaplacian_quadraticForm`: quadratic form identity
  $\langle \mathbf{x}, \mathbf{L}^H \mathbf{x} \rangle =
  -\frac{1}{2} \sum_{i,j} D_{ij} (x_i - x_j)^2$.
- `Papers.arxiv_2104_01973.combHyperLaplacian_quadraticForm_nonpos`,
  `Papers.arxiv_2104_01973.posSemidef_neg_combHyperLaplacian`,
  `Papers.arxiv_2104_01973.combHyperLaplacian_eigenvalues_nonpos`: negative semidefiniteness of
  $\mathbf{L}^H$ and nonpositivity of its eigenvalues.
- `Papers.arxiv_2104_01973.symConsensusLaplacian`: symmetric normalized higher-order Laplacian
  $\mathcal{L}^{\mathit{sym}}_{ij} = D_{ij} / \sqrt{d_i d_j} - \delta_{ij}$.
- `Papers.arxiv_2104_01973.symConsensusLaplacian_eq_conj_combHyperLaplacian`: congruence identity
  $\mathcal{L}^{\mathit{sym}} = \mathbf{d}^{-1/2} \mathbf{L}^H \mathbf{d}^{-1/2}$.
- `Papers.arxiv_2104_01973.symConsensusLaplacian_quadraticForm_nonpos`,
  `Papers.arxiv_2104_01973.posSemidef_neg_symConsensusLaplacian`,
  `Papers.arxiv_2104_01973.posSemidef_symConsensusLaplacian_add_two_one`,
  `Papers.arxiv_2104_01973.symConsensusLaplacian_eigenvalues_mem_Icc`: spectral confinement
  $-2 \le \Lambda^{(\alpha)} \le 0$ for $\mathcal{L}^{\mathit{sym}}$.
- `Papers.arxiv_2104_01973.consensusHyperLaplacian_eq_sim_symConsensusLaplacian`,
  `Papers.arxiv_2104_01973.consensusHyperLaplacian_mulVec_of_symConsensusLaplacian`,
  `Papers.arxiv_2104_01973.consensusInducedBasis`,
  `Papers.arxiv_2104_01973.consensusHyperLaplacian_charpoly_eq_sym`: similarity
  $\mathcal{L} = \mathbf{d}^{-1/2} \mathcal{L}^{\mathit{sym}} \mathbf{d}^{1/2}$, eigenbasis
  transfer, and characteristic polynomial equality.

## Source correspondence

- `CarlettiFanelli.tex:213-227` (`\eqref{eq:consLapHG}` and Footnote 2): definition of
  $\mathcal{L}$, $\mathcal{L}^{\mathit{sym}} = \mathbf{d}^{-1/2}\mathbf{L}^H\mathbf{d}^{-1/2}$,
  similarity $\mathcal{L} = \mathbf{d}^{-1}\mathbf{L}^H =
  \mathbf{d}^{-1/2}\mathcal{L}^{\mathit{sym}}\mathbf{d}^{1/2}$, uniform zero mode, and the
  spectral bounds $-2 \le \Lambda^{(\alpha)} \le 0$.
- `CarlettiFanelli.tex:381-388` (`\eqref{eq:Laphg}`): combinatorial higher-order Laplacian
  $\mathbf{L}^H = \mathbf{D} - \mathbf{d}$.
-/

public section

namespace Papers.arxiv_2104_01973

open Matrix BigOperators

section CombinatorialLaplacian

variable {V : Type*} (H : Hypergraph V)

private lemma weightedAdjMatrix_nonneg_of_ne [Fintype H.edgeSet] (φ : ℕ → ℝ)
    (hφ : ∀ α : H.edgeSet, 0 ≤ φ (α : Set V).ncard) {i j : H.vertexSet} (hij : i ≠ j) :
    0 ≤ weightedAdjMatrix H φ i j := by
  rw [weightedAdjMatrix_apply_of_ne H φ hij, rawWeightedAdjMatrix_apply]
  refine Finset.sum_nonneg fun α _ ↦ ?_
  exact mul_nonneg (mul_nonneg (incidenceMatrix_nonneg H i α) (hφ α))
    (incidenceMatrix_nonneg H j α)

/-- Symmetry of the combinatorial higher-order Laplacian $\mathbf{L}^H = \mathbf{D} - \mathbf{d}$
(`CarlettiFanelli.tex:225-227`, `\eqref{eq:Laphg}`). -/
theorem isSymm_combHyperLaplacian [Fintype H.vertexSet] [Fintype H.edgeSet] (φ : ℕ → ℝ) :
    (combHyperLaplacian H φ).IsSymm := by
  classical
  ext i j
  simp only [Matrix.transpose_apply, combHyperLaplacian_apply]
  have hD : weightedAdjMatrix H φ j i = weightedAdjMatrix H φ i j :=
    congrFun (congrFun (isSymm_weightedAdjMatrix H φ) i) j
  by_cases hij : i = j
  · subst hij; rfl
  · have hji : j ≠ i := Ne.symm hij
    simp only [hij, hji, ↓reduceIte, sub_zero, hD]

/-- The real symmetric combinatorial higher-order Laplacian $\mathbf{L}^H$ is Hermitian. -/
theorem isHermitian_combHyperLaplacian [Fintype H.vertexSet] [Fintype H.edgeSet] (φ : ℕ → ℝ) :
    (combHyperLaplacian H φ).IsHermitian :=
  Matrix.isHermitian_iff_isSymm.mpr (isSymm_combHyperLaplacian H φ)

/-- Every row of $\mathbf{L}^H = \mathbf{D} - \mathbf{d}$ sums to zero, so the uniform vector
$\mathbf{1}$ lies in $\ker(\mathbf{L}^H)$ (`CarlettiFanelli.tex:227`, `\eqref{eq:Laphg}`). -/
theorem combHyperLaplacian_mulVec_one [Fintype H.vertexSet] [Fintype H.edgeSet] (φ : ℕ → ℝ) :
    combHyperLaplacian H φ *ᵥ (fun _ ↦ 1) = 0 := by
  classical
  ext i
  simp only [Pi.zero_apply, Matrix.mulVec, dotProduct, combHyperLaplacian_apply, mul_one,
    Finset.sum_sub_distrib, ← nodeWeightedDegree_def, Finset.sum_ite_eq, Finset.mem_univ,
    ↓reduceIte, sub_self]

/-- Quadratic form identity for the combinatorial higher-order Laplacian:
$$\langle \mathbf{x}, \mathbf{L}^H \mathbf{x} \rangle =
-\frac{1}{2} \sum_{i, j} D_{ij} (x_i - x_j)^2.$$ -/
theorem combHyperLaplacian_quadraticForm [Fintype H.vertexSet] [Fintype H.edgeSet]
    (φ : ℕ → ℝ) (x : H.vertexSet → ℝ) :
    dotProduct x (combHyperLaplacian H φ *ᵥ x) =
      -(1 / 2 : ℝ) * ∑ i : H.vertexSet, ∑ j : H.vertexSet,
        weightedAdjMatrix H φ i j * (x i - x j) ^ 2 := by
  classical
  have hsym : ∀ i j : H.vertexSet, weightedAdjMatrix H φ j i = weightedAdjMatrix H φ i j :=
    fun i j ↦ congrFun (congrFun (isSymm_weightedAdjMatrix H φ) i) j
  have hdiag :
      ∑ i : H.vertexSet, ∑ j : H.vertexSet, weightedAdjMatrix H φ i j * x j ^ 2 =
        ∑ i : H.vertexSet, ∑ j : H.vertexSet, weightedAdjMatrix H φ i j * x i ^ 2 := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
    rw [hsym i j]
  have hexpand :
      ∑ i : H.vertexSet, ∑ j : H.vertexSet, weightedAdjMatrix H φ i j * (x i - x j) ^ 2 =
        (∑ i : H.vertexSet, ∑ j : H.vertexSet, weightedAdjMatrix H φ i j * x i ^ 2) -
          2 * (∑ i : H.vertexSet, ∑ j : H.vertexSet, weightedAdjMatrix H φ i j * x i * x j) +
          (∑ i : H.vertexSet, ∑ j : H.vertexSet, weightedAdjMatrix H φ i j * x j ^ 2) := by
    simp only [sub_sq, mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib]
    congr 1
    congr 1
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hexpand, hdiag]
  simp only [dotProduct, Matrix.mulVec, combHyperLaplacian_apply]
  have hlhs :
      ∑ i : H.vertexSet, x i *
          ∑ j : H.vertexSet,
            (weightedAdjMatrix H φ i j -
              if i = j then nodeWeightedDegree H φ i else 0) * x j =
        (∑ i : H.vertexSet, ∑ j : H.vertexSet, weightedAdjMatrix H φ i j * x i * x j) -
          (∑ i : H.vertexSet, ∑ j : H.vertexSet, weightedAdjMatrix H φ i j * x i ^ 2) := by
    simp only [sub_mul, Finset.sum_sub_distrib, mul_sub]
    congr 1
    · refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ by ring
    · refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp only [ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte,
        nodeWeightedDegree_def, Finset.sum_mul]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hlhs]
  ring

/-- Negative semidefiniteness of the quadratic form $\langle \mathbf{x}, \mathbf{L}^H \mathbf{x}
\rangle \le 0$ whenever the hyperedge size weights $\varphi(|E_\alpha|)$ are nonnegative
(`CarlettiFanelli.tex:227`, Footnote 2). -/
theorem combHyperLaplacian_quadraticForm_nonpos [Fintype H.vertexSet] [Fintype H.edgeSet]
    (φ : ℕ → ℝ) (hφ : ∀ α : H.edgeSet, 0 ≤ φ (α : Set V).ncard) (x : H.vertexSet → ℝ) :
    dotProduct x (combHyperLaplacian H φ *ᵥ x) ≤ 0 := by
  rw [combHyperLaplacian_quadraticForm]
  have hsum :
      0 ≤ ∑ i : H.vertexSet, ∑ j : H.vertexSet, weightedAdjMatrix H φ i j * (x i - x j) ^ 2 := by
    refine Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ ?_
    by_cases hij : i = j
    · subst hij; simp
    · exact mul_nonneg (weightedAdjMatrix_nonneg_of_ne H φ hφ hij) (sq_nonneg _)
  linarith

/-- The negated combinatorial higher-order Laplacian $-\mathbf{L}^H$ is positive semidefinite
(`CarlettiFanelli.tex:227`, Footnote 2). -/
theorem posSemidef_neg_combHyperLaplacian [Fintype H.vertexSet] [Fintype H.edgeSet]
    (φ : ℕ → ℝ) (hφ : ∀ α : H.edgeSet, 0 ≤ φ (α : Set V).ncard) :
    (-combHyperLaplacian H φ).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg (isHermitian_combHyperLaplacian H φ).neg ?_
  intro x
  simp only [star_trivial, Matrix.neg_mulVec, dotProduct_neg, Left.nonneg_neg_iff]
  exact combHyperLaplacian_quadraticForm_nonpos H φ hφ x

/-- Every eigenvalue of the combinatorial higher-order Laplacian $\mathbf{L}^H$ is nonpositive
(`CarlettiFanelli.tex:227`, Footnote 2). -/
theorem combHyperLaplacian_eigenvalues_nonpos [Fintype H.vertexSet] [Fintype H.edgeSet]
    [DecidableEq H.vertexSet] (φ : ℕ → ℝ)
    (hφ : ∀ α : H.edgeSet, 0 ≤ φ (α : Set V).ncard)
    (hL : (combHyperLaplacian H φ).IsHermitian) (α : H.vertexSet) :
    hL.eigenvalues α ≤ 0 := by
  rw [hL.eigenvalues_eq α]
  simp only [RCLike.re_to_real, star_trivial]
  exact combHyperLaplacian_quadraticForm_nonpos H φ hφ _

end CombinatorialLaplacian

section SymmetricLaplacian

variable {V : Type*} (H : Hypergraph V)

/-- Symmetric normalized higher-order Laplacian
$\mathcal{L}^{\mathit{sym}}_{ij} = D_{ij} / \sqrt{d_i d_j} - \delta_{ij}$
(`CarlettiFanelli.tex:225`, Footnote 2). -/
@[expose] noncomputable def symConsensusLaplacian [Fintype H.vertexSet] [Fintype H.edgeSet]
    (φ : ℕ → ℝ) : Matrix H.vertexSet H.vertexSet ℝ :=
  fun i j ↦ by
    classical
    exact weightedAdjMatrix H φ i j /
        Real.sqrt (nodeWeightedDegree H φ i * nodeWeightedDegree H φ j) -
      if i = j then 1 else 0

@[simp]
lemma symConsensusLaplacian_apply [Fintype H.vertexSet] [Fintype H.edgeSet]
    (φ : ℕ → ℝ) (i j : H.vertexSet) :
    symConsensusLaplacian H φ i j =
      weightedAdjMatrix H φ i j /
          Real.sqrt (nodeWeightedDegree H φ i * nodeWeightedDegree H φ j) -
        (by classical exact if i = j then 1 else 0) := rfl

/-- Symmetry of the symmetric normalized higher-order Laplacian $\mathcal{L}^{\mathit{sym}}$
(`CarlettiFanelli.tex:226`, Footnote 2). -/
theorem isSymm_symConsensusLaplacian [Fintype H.vertexSet] [Fintype H.edgeSet] (φ : ℕ → ℝ) :
    (symConsensusLaplacian H φ).IsSymm := by
  classical
  ext i j
  simp only [Matrix.transpose_apply, symConsensusLaplacian_apply]
  have hD : weightedAdjMatrix H φ j i = weightedAdjMatrix H φ i j :=
    congrFun (congrFun (isSymm_weightedAdjMatrix H φ) i) j
  have hmul :
      nodeWeightedDegree H φ j * nodeWeightedDegree H φ i =
        nodeWeightedDegree H φ i * nodeWeightedDegree H φ j :=
    mul_comm _ _
  have hite : (if j = i then (1 : ℝ) else 0) = if i = j then 1 else 0 := by
    by_cases hij : i = j
    · subst hij; rfl
    · simp only [hij, Ne.symm hij, ↓reduceIte]
  rw [hD, hmul, hite]

/-- The real symmetric normalized higher-order Laplacian $\mathcal{L}^{\mathit{sym}}$ is
Hermitian. -/
theorem isHermitian_symConsensusLaplacian [Fintype H.vertexSet] [Fintype H.edgeSet] (φ : ℕ → ℝ) :
    (symConsensusLaplacian H φ).IsHermitian :=
  Matrix.isHermitian_iff_isSymm.mpr (isSymm_symConsensusLaplacian H φ)

/-- Congruence relation $\mathcal{L}^{\mathit{sym}} = \mathbf{d}^{-1/2} \mathbf{L}^H
\mathbf{d}^{-1/2}$ (`CarlettiFanelli.tex:225`, Footnote 2). -/
theorem symConsensusLaplacian_eq_conj_combHyperLaplacian
    [Fintype H.vertexSet] [Fintype H.edgeSet] [DecidableEq H.vertexSet] (φ : ℕ → ℝ)
    (hd : ∀ i : H.vertexSet, 0 < nodeWeightedDegree H φ i) :
    symConsensusLaplacian H φ =
      diagonal (fun i ↦ (Real.sqrt (nodeWeightedDegree H φ i))⁻¹) *
        combHyperLaplacian H φ *
        diagonal (fun i ↦ (Real.sqrt (nodeWeightedDegree H φ i))⁻¹) := by
  classical
  ext i j
  simp only [symConsensusLaplacian_apply, combHyperLaplacian_apply, Matrix.mul_diagonal,
    Matrix.diagonal_mul]
  have hdi : 0 < nodeWeightedDegree H φ i := hd i
  have hdj : 0 < nodeWeightedDegree H φ j := hd j
  rw [Real.sqrt_mul (le_of_lt hdi)]
  by_cases hij : i = j
  · subst hij
    have hne : Real.sqrt (nodeWeightedDegree H φ i) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hdi)
    simp only [↓reduceIte]
    field_simp [hne, ne_of_gt hdi]
    rw [Real.sq_sqrt (le_of_lt hdi)]
  · simp only [hij, ↓reduceIte, sub_zero]
    ring

/-- Negative semidefiniteness of the quadratic form $\langle \mathbf{x},
\mathcal{L}^{\mathit{sym}} \mathbf{x} \rangle = \langle \mathbf{d}^{-1/2}\mathbf{x},
\mathbf{L}^H \mathbf{d}^{-1/2}\mathbf{x} \rangle \le 0$ (`CarlettiFanelli.tex:227`,
Footnote 2). -/
theorem symConsensusLaplacian_quadraticForm_nonpos
    [Fintype H.vertexSet] [Fintype H.edgeSet] (φ : ℕ → ℝ)
    (hφ : ∀ α : H.edgeSet, 0 ≤ φ (α : Set V).ncard)
    (hd : ∀ i : H.vertexSet, 0 < nodeWeightedDegree H φ i)
    (x : H.vertexSet → ℝ) :
    dotProduct x (symConsensusLaplacian H φ *ᵥ x) ≤ 0 := by
  classical
  let w : H.vertexSet → ℝ := fun i ↦ (Real.sqrt (nodeWeightedDegree H φ i))⁻¹
  have hconj :
      dotProduct x (symConsensusLaplacian H φ *ᵥ x) =
        dotProduct (diagonal w *ᵥ x) (combHyperLaplacian H φ *ᵥ (diagonal w *ᵥ x)) := by
    rw [symConsensusLaplacian_eq_conj_combHyperLaplacian H φ hd, ← Matrix.mulVec_mulVec,
      ← Matrix.mulVec_mulVec]
    simp only [dotProduct, Matrix.mulVec_diagonal]
    refine Finset.sum_congr rfl fun i _ ↦ by ring
  rw [hconj]
  exact combHyperLaplacian_quadraticForm_nonpos H φ hφ (diagonal w *ᵥ x)

/-- The negated symmetric normalized higher-order Laplacian $-\mathcal{L}^{\mathit{sym}}$ is
positive semidefinite (`CarlettiFanelli.tex:226-227`, Footnote 2). -/
theorem posSemidef_neg_symConsensusLaplacian
    [Fintype H.vertexSet] [Fintype H.edgeSet] (φ : ℕ → ℝ)
    (hφ : ∀ α : H.edgeSet, 0 ≤ φ (α : Set V).ncard)
    (hd : ∀ i : H.vertexSet, 0 < nodeWeightedDegree H φ i) :
    (-symConsensusLaplacian H φ).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
    (isHermitian_symConsensusLaplacian H φ).neg ?_
  intro x
  simp only [star_trivial, Matrix.neg_mulVec, dotProduct_neg, Left.nonneg_neg_iff]
  exact symConsensusLaplacian_quadraticForm_nonpos H φ hφ hd x

/-- Signless quadratic form identity for $\mathcal{L}^{\mathit{sym}} + 2\mathbf{I}$:
$$\langle \mathbf{x}, (\mathcal{L}^{\mathit{sym}} + 2\mathbf{I})\mathbf{x} \rangle =
\frac{1}{2} \sum_{i, j} D_{ij} \left(\frac{x_i}{\sqrt{d_i}} + \frac{x_j}{\sqrt{d_j}}\right)^2,$$
establishing the lower spectral bound $-2 \le \Lambda^{(\alpha)}$ (`CarlettiFanelli.tex:227`,
Footnote 2). -/
theorem symConsensusLaplacian_add_two_one_quadraticForm
    [Fintype H.vertexSet] [Fintype H.edgeSet] [DecidableEq H.vertexSet] (φ : ℕ → ℝ)
    (hd : ∀ i : H.vertexSet, 0 < nodeWeightedDegree H φ i)
    (x : H.vertexSet → ℝ) :
    dotProduct x ((symConsensusLaplacian H φ + (2 : ℝ) • 1) *ᵥ x) =
      (1 / 2 : ℝ) * ∑ i : H.vertexSet, ∑ j : H.vertexSet,
        weightedAdjMatrix H φ i j *
          (x i / Real.sqrt (nodeWeightedDegree H φ i) +
            x j / Real.sqrt (nodeWeightedDegree H φ j)) ^ 2 := by
  classical
  let y : H.vertexSet → ℝ := fun i ↦ x i / Real.sqrt (nodeWeightedDegree H φ i)
  have hsym : ∀ i j : H.vertexSet, weightedAdjMatrix H φ j i = weightedAdjMatrix H φ i j :=
    fun i j ↦ congrFun (congrFun (isSymm_weightedAdjMatrix H φ) i) j
  have hxy : ∀ i : H.vertexSet, nodeWeightedDegree H φ i * y i ^ 2 = x i ^ 2 := by
    intro i
    have hdi : 0 < nodeWeightedDegree H φ i := hd i
    have hsq : Real.sqrt (nodeWeightedDegree H φ i) ^ 2 = nodeWeightedDegree H φ i :=
      Real.sq_sqrt (le_of_lt hdi)
    dsimp [y]
    rw [div_pow, hsq]
    field_simp [ne_of_gt hdi]
  have hdiag :
      ∑ i : H.vertexSet, ∑ j : H.vertexSet, weightedAdjMatrix H φ i j * y j ^ 2 =
        ∑ i : H.vertexSet, ∑ j : H.vertexSet, weightedAdjMatrix H φ i j * y i ^ 2 := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
    rw [hsym i j]
  have hexpand :
      ∑ i : H.vertexSet, ∑ j : H.vertexSet, weightedAdjMatrix H φ i j * (y i + y j) ^ 2 =
        (∑ i : H.vertexSet, ∑ j : H.vertexSet, weightedAdjMatrix H φ i j * y i ^ 2) +
          2 * (∑ i : H.vertexSet, ∑ j : H.vertexSet, weightedAdjMatrix H φ i j * y i * y j) +
          (∑ i : H.vertexSet, ∑ j : H.vertexSet, weightedAdjMatrix H φ i j * y j ^ 2) := by
    simp only [add_sq, mul_add, Finset.sum_add_distrib]
    congr 1
    congr 1
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ by ring
  have hlhs :
      dotProduct x ((symConsensusLaplacian H φ + (2 : ℝ) • 1) *ᵥ x) =
        (∑ i : H.vertexSet, ∑ j : H.vertexSet, weightedAdjMatrix H φ i j * y i * y j) +
          (∑ i : H.vertexSet, ∑ j : H.vertexSet, weightedAdjMatrix H φ i j * y i ^ 2) := by
    rw [Matrix.add_mulVec, dotProduct_add, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul,
      smul_eq_mul]
    simp only [dotProduct, Matrix.mulVec, symConsensusLaplacian_apply, sub_mul,
      Finset.sum_sub_distrib, mul_sub]
    have h1 :
        ∑ i : H.vertexSet, x i *
            ∑ j : H.vertexSet,
              weightedAdjMatrix H φ i j /
                Real.sqrt (nodeWeightedDegree H φ i * nodeWeightedDegree H φ j) * x j =
          ∑ i : H.vertexSet, ∑ j : H.vertexSet, weightedAdjMatrix H φ i j * y i * y j := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Real.sqrt_mul (le_of_lt (hd i))]
      dsimp [y]
      ring
    simp only [ite_mul, zero_mul, one_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    have h3 :
        ∑ i : H.vertexSet, ∑ j : H.vertexSet, weightedAdjMatrix H φ i j * y i ^ 2 =
          ∑ i : H.vertexSet, x i ^ 2 := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← Finset.sum_mul, ← nodeWeightedDegree_def, hxy i]
    have h4 : ∑ i : H.vertexSet, x i * x i = ∑ i : H.vertexSet, x i ^ 2 := by
      refine Finset.sum_congr rfl fun i _ ↦ by ring
    rw [h1, h3, h4]
    ring
  change dotProduct x ((symConsensusLaplacian H φ + (2 : ℝ) • 1) *ᵥ x) =
    (1 / 2 : ℝ) * ∑ i : H.vertexSet, ∑ j : H.vertexSet,
      weightedAdjMatrix H φ i j * (y i + y j) ^ 2
  rw [hlhs, hexpand, hdiag]
  ring

/-- Positive semidefiniteness of $\mathcal{L}^{\mathit{sym}} + 2\mathbf{I}$ when all entries of
$\mathbf{D}$ are nonnegative (`CarlettiFanelli.tex:227`, Footnote 2). -/
theorem posSemidef_symConsensusLaplacian_add_two_one
    [Fintype H.vertexSet] [Fintype H.edgeSet] [DecidableEq H.vertexSet] (φ : ℕ → ℝ)
    (h1 : 0 ≤ φ 1) (hφ : ∀ α : H.edgeSet, 0 ≤ φ (α : Set V).ncard)
    (hd : ∀ i : H.vertexSet, 0 < nodeWeightedDegree H φ i) :
    (symConsensusLaplacian H φ + (2 : ℝ) • 1).PosSemidef := by
  have hherm : (symConsensusLaplacian H φ + (2 : ℝ) • 1).IsHermitian :=
    (isHermitian_symConsensusLaplacian H φ).add
      ((Matrix.isHermitian_one).smul (isSelfAdjoint_iff.mpr rfl))
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hherm ?_
  intro x
  simp only [star_trivial]
  rw [symConsensusLaplacian_add_two_one_quadraticForm H φ hd x]
  refine mul_nonneg (by norm_num) ?_
  refine Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ ?_
  exact mul_nonneg (weightedAdjMatrix_nonneg H φ h1 hφ i j) (sq_nonneg _)

/-- Every eigenvalue $\Lambda^{(\alpha)}$ of the symmetric normalized higher-order Laplacian
$\mathcal{L}^{\mathit{sym}}$ lies in the closed interval $[-2, 0]$ (`CarlettiFanelli.tex:227`,
Footnote 2). -/
theorem symConsensusLaplacian_eigenvalues_mem_Icc
    [Fintype H.vertexSet] [Fintype H.edgeSet] [DecidableEq H.vertexSet] (φ : ℕ → ℝ)
    (h1 : 0 ≤ φ 1) (hφ : ∀ α : H.edgeSet, 0 ≤ φ (α : Set V).ncard)
    (hd : ∀ i : H.vertexSet, 0 < nodeWeightedDegree H φ i)
    (hS : (symConsensusLaplacian H φ).IsHermitian) (α : H.vertexSet) :
    -2 ≤ hS.eigenvalues α ∧ hS.eigenvalues α ≤ 0 := by
  refine ⟨?_, ?_⟩
  · have hpsd := posSemidef_symConsensusLaplacian_add_two_one H φ h1 hφ hd
    have hnonneg :
        0 ≤ dotProduct (⇑(hS.eigenvectorBasis α))
          ((symConsensusLaplacian H φ + (2 : ℝ) • 1) *ᵥ ⇑(hS.eigenvectorBasis α)) := by
      simpa using hpsd.dotProduct_mulVec_nonneg (⇑(hS.eigenvectorBasis α))
    have hunit :
        dotProduct (⇑(hS.eigenvectorBasis α)) (⇑(hS.eigenvectorBasis α)) = 1 := by
      have hnorm : ‖hS.eigenvectorBasis α‖ = 1 := (hS.eigenvectorBasis.orthonormal).1 α
      have hinner : inner ℝ (hS.eigenvectorBasis α) (hS.eigenvectorBasis α) = 1 := by
        rw [real_inner_self_eq_norm_sq, hnorm, one_pow]
      rw [EuclideanSpace.inner_eq_star_dotProduct] at hinner
      simpa using hinner
    have heig :
        dotProduct (⇑(hS.eigenvectorBasis α))
          (symConsensusLaplacian H φ *ᵥ ⇑(hS.eigenvectorBasis α)) = hS.eigenvalues α := by
      rw [hS.eigenvalues_eq α]
      simp
    rw [Matrix.add_mulVec, dotProduct_add, heig, Matrix.smul_mulVec, Matrix.one_mulVec,
      dotProduct_smul, smul_eq_mul, hunit] at hnonneg
    linarith
  · rw [hS.eigenvalues_eq α]
    simp only [RCLike.re_to_real, star_trivial]
    exact symConsensusLaplacian_quadraticForm_nonpos H φ hφ hd _

end SymmetricLaplacian

section ConsensusSimilarity

variable {V : Type*} (H : Hypergraph V)

/-- Every row of the consensus higher-order Laplacian $\mathcal{L}_{ij} = D_{ij}/d_i - \delta_{ij}$
sums to zero when $d_i \neq 0$, so $\mathbf{1}$ is a zero eigenvector of $\mathcal{L}$
(`CarlettiFanelli.tex:227`). -/
theorem consensusHyperLaplacian_mulVec_one [Fintype H.vertexSet] [Fintype H.edgeSet]
    (φ : ℕ → ℝ) (hd : ∀ i : H.vertexSet, nodeWeightedDegree H φ i ≠ 0) :
    consensusHyperLaplacian H φ *ᵥ (fun _ ↦ 1) = 0 := by
  classical
  ext i
  simp only [Pi.zero_apply, Matrix.mulVec, dotProduct, consensusHyperLaplacian_apply, mul_one,
    Finset.sum_sub_distrib, ← Finset.sum_div, ← nodeWeightedDegree_def, Finset.sum_ite_eq,
    Finset.mem_univ, ↓reduceIte, div_self (hd i), sub_self]

/-- Factorisation $\mathcal{L} = \mathbf{d}^{-1} \mathbf{L}^H$ (`CarlettiFanelli.tex:227`,
Footnote 2). -/
theorem consensusHyperLaplacian_eq_inv_mul_combHyperLaplacian
    [Fintype H.vertexSet] [Fintype H.edgeSet] [DecidableEq H.vertexSet] (φ : ℕ → ℝ)
    (hd : ∀ i : H.vertexSet, nodeWeightedDegree H φ i ≠ 0) :
    consensusHyperLaplacian H φ =
      diagonal (fun i ↦ (nodeWeightedDegree H φ i)⁻¹) * combHyperLaplacian H φ := by
  classical
  ext i j
  simp only [consensusHyperLaplacian_apply, combHyperLaplacian_apply, Matrix.diagonal_mul]
  by_cases hij : i = j
  · subst hij
    have hne := hd i
    simp only [↓reduceIte]
    field_simp [hne]
  · simp only [hij, ↓reduceIte, sub_zero]
    ring

/-- Similarity relation $\mathcal{L} = \mathbf{d}^{-1/2} \mathcal{L}^{\mathit{sym}}
\mathbf{d}^{1/2}$ (`CarlettiFanelli.tex:227`, Footnote 2). -/
theorem consensusHyperLaplacian_eq_sim_symConsensusLaplacian
    [Fintype H.vertexSet] [Fintype H.edgeSet] [DecidableEq H.vertexSet] (φ : ℕ → ℝ)
    (hd : ∀ i : H.vertexSet, 0 < nodeWeightedDegree H φ i) :
    consensusHyperLaplacian H φ =
      diagonal (fun i ↦ (Real.sqrt (nodeWeightedDegree H φ i))⁻¹) *
        symConsensusLaplacian H φ *
        diagonal (fun i ↦ Real.sqrt (nodeWeightedDegree H φ i)) := by
  classical
  ext i j
  simp only [consensusHyperLaplacian_apply, symConsensusLaplacian_apply, Matrix.mul_diagonal,
    Matrix.diagonal_mul]
  have hdi : 0 < nodeWeightedDegree H φ i := hd i
  have hdj : 0 < nodeWeightedDegree H φ j := hd j
  rw [Real.sqrt_mul (le_of_lt hdi)]
  by_cases hij : i = j
  · subst hij
    have hsq : Real.sqrt (nodeWeightedDegree H φ i) * Real.sqrt (nodeWeightedDegree H φ i) =
        nodeWeightedDegree H φ i :=
      Real.mul_self_sqrt (le_of_lt hdi)
    have hne : Real.sqrt (nodeWeightedDegree H φ i) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hdi)
    simp only [↓reduceIte, hsq]
    field_simp [hne, ne_of_gt hdi]
  · simp only [hij, ↓reduceIte, sub_zero]
    have hnej : Real.sqrt (nodeWeightedDegree H φ j) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hdj)
    have hsq : Real.sqrt (nodeWeightedDegree H φ i) * Real.sqrt (nodeWeightedDegree H φ i) =
        nodeWeightedDegree H φ i :=
      Real.mul_self_sqrt (le_of_lt hdi)
    calc
      weightedAdjMatrix H φ i j / nodeWeightedDegree H φ i =
          weightedAdjMatrix H φ i j /
            (Real.sqrt (nodeWeightedDegree H φ i) * Real.sqrt (nodeWeightedDegree H φ i)) := by
        rw [hsq]
      _ = (Real.sqrt (nodeWeightedDegree H φ i))⁻¹ *
            (weightedAdjMatrix H φ i j /
              (Real.sqrt (nodeWeightedDegree H φ i) * Real.sqrt (nodeWeightedDegree H φ j))) *
            Real.sqrt (nodeWeightedDegree H φ j) := by
        field_simp [hnej]

/-- Eigenpair transfer from $\mathcal{L}^{\mathit{sym}}$ to $\mathcal{L}$: if
$\mathcal{L}^{\mathit{sym}} \mathbf{v} = \Lambda \mathbf{v}$, then
$\mathbf{w} = \mathbf{d}^{-1/2} \mathbf{v}$ satisfies $\mathcal{L} \mathbf{w} = \Lambda \mathbf{w}$
(`CarlettiFanelli.tex:227`, Footnote 2). -/
theorem consensusHyperLaplacian_mulVec_of_symConsensusLaplacian
    [Fintype H.vertexSet] [Fintype H.edgeSet] (φ : ℕ → ℝ)
    (hd : ∀ i : H.vertexSet, 0 < nodeWeightedDegree H φ i)
    {v : H.vertexSet → ℝ} {Λ : ℝ}
    (hv : symConsensusLaplacian H φ *ᵥ v = Λ • v) :
    consensusHyperLaplacian H φ *ᵥ
        (fun i ↦ (Real.sqrt (nodeWeightedDegree H φ i))⁻¹ * v i) =
      Λ • (fun i ↦ (Real.sqrt (nodeWeightedDegree H φ i))⁻¹ * v i) := by
  classical
  rw [consensusHyperLaplacian_eq_sim_symConsensusLaplacian H φ hd]
  ext i
  have hdiag_cancel :
      (diagonal (fun k ↦ Real.sqrt (nodeWeightedDegree H φ k)) *ᵥ
        fun k ↦ (Real.sqrt (nodeWeightedDegree H φ k))⁻¹ * v k) = v := by
    ext k
    have hnek : Real.sqrt (nodeWeightedDegree H φ k) ≠ 0 :=
      ne_of_gt (Real.sqrt_pos.mpr (hd k))
    simp [Matrix.mulVec_diagonal, mul_inv_cancel_left₀ hnek]
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hdiag_cancel, hv]
  simp [Matrix.mulVec_diagonal, mul_left_comm]

/-- Induced eigenbasis $\{\phi^{(\alpha)}\}_{\alpha}$ of the consensus higher-order Laplacian
$\mathcal{L}$ obtained by rescaling the orthonormal eigenbasis of $\mathcal{L}^{\mathit{sym}}$
by $\mathbf{d}^{-1/2}$ (`CarlettiFanelli.tex:227, 239`, Footnote 2). -/
@[expose] noncomputable def consensusInducedBasis
    [Fintype H.vertexSet] [Fintype H.edgeSet] [DecidableEq H.vertexSet] (φ : ℕ → ℝ)
    (hd : ∀ i : H.vertexSet, 0 < nodeWeightedDegree H φ i)
    (hS : (symConsensusLaplacian H φ).IsHermitian) :
    Module.Basis H.vertexSet ℝ (H.vertexSet → ℝ) :=
  hS.eigenvectorBasis.toBasis.map
    ((EuclideanSpace.equiv H.vertexSet ℝ).toLinearEquiv.trans
      { toFun := fun x i ↦ (Real.sqrt (nodeWeightedDegree H φ i))⁻¹ * x i
        invFun := fun y i ↦ Real.sqrt (nodeWeightedDegree H φ i) * y i
        left_inv := fun x ↦ by
          ext i
          have hne : Real.sqrt (nodeWeightedDegree H φ i) ≠ 0 :=
            ne_of_gt (Real.sqrt_pos.mpr (hd i))
          simp [mul_inv_cancel_left₀ hne]
        right_inv := fun y ↦ by
          ext i
          have hne : Real.sqrt (nodeWeightedDegree H φ i) ≠ 0 :=
            ne_of_gt (Real.sqrt_pos.mpr (hd i))
          simp [inv_mul_cancel_left₀ hne]
        map_add' := fun x y ↦ by
          ext i
          simp [mul_add]
        map_smul' := fun c x ↦ by
          ext i
          simp [mul_left_comm] })

@[simp]
lemma consensusInducedBasis_apply
    [Fintype H.vertexSet] [Fintype H.edgeSet] [DecidableEq H.vertexSet] (φ : ℕ → ℝ)
    (hd : ∀ i : H.vertexSet, 0 < nodeWeightedDegree H φ i)
    (hS : (symConsensusLaplacian H φ).IsHermitian) (α i : H.vertexSet) :
    consensusInducedBasis H φ hd hS α i =
      (Real.sqrt (nodeWeightedDegree H φ i))⁻¹ * hS.eigenvectorBasis α i := rfl

/-- Each basis vector $\phi^{(\alpha)}$ of `consensusInducedBasis` is an eigenvector of
$\mathcal{L}$ with eigenvalue $\Lambda^{(\alpha)} \in [-2, 0]$ (`CarlettiFanelli.tex:227, 239`,
Footnote 2). -/
theorem consensusHyperLaplacian_mulVec_consensusInducedBasis
    [Fintype H.vertexSet] [Fintype H.edgeSet] [DecidableEq H.vertexSet] (φ : ℕ → ℝ)
    (hd : ∀ i : H.vertexSet, 0 < nodeWeightedDegree H φ i)
    (hS : (symConsensusLaplacian H φ).IsHermitian) (α : H.vertexSet) :
    consensusHyperLaplacian H φ *ᵥ consensusInducedBasis H φ hd hS α =
      hS.eigenvalues α • consensusInducedBasis H φ hd hS α :=
  consensusHyperLaplacian_mulVec_of_symConsensusLaplacian H φ hd
    (hS.mulVec_eigenvectorBasis α)

/-- Characteristic polynomial equality between the similar matrices $\mathcal{L}$ and
$\mathcal{L}^{\mathit{sym}}$ (`CarlettiFanelli.tex:227`, Footnote 2). -/
theorem consensusHyperLaplacian_charpoly_eq_sym
    [Fintype H.vertexSet] [Fintype H.edgeSet] [DecidableEq H.vertexSet] (φ : ℕ → ℝ)
    (hd : ∀ i : H.vertexSet, 0 < nodeWeightedDegree H φ i) (μ : ℝ) :
    (μ • (1 : Matrix H.vertexSet H.vertexSet ℝ) - consensusHyperLaplacian H φ).det =
      (μ • (1 : Matrix H.vertexSet H.vertexSet ℝ) - symConsensusLaplacian H φ).det := by
  have hchar :
      (consensusHyperLaplacian H φ).charpoly = (symConsensusLaplacian H φ).charpoly := by
    rw [consensusHyperLaplacian_eq_sim_symConsensusLaplacian H φ hd, Matrix.charpoly_mul_comm,
      ← Matrix.mul_assoc]
    have hdiag :
        diagonal (fun i ↦ Real.sqrt (nodeWeightedDegree H φ i)) *
          diagonal (fun i ↦ (Real.sqrt (nodeWeightedDegree H φ i))⁻¹) = 1 := by
      ext i j
      by_cases hij : i = j
      · subst hij
        have hne : Real.sqrt (nodeWeightedDegree H φ i) ≠ 0 :=
          ne_of_gt (Real.sqrt_pos.mpr (hd i))
        simp [mul_inv_cancel₀ hne]
      · simp [hij]
    rw [hdiag, Matrix.one_mul]
  have heval := congrArg (Polynomial.eval μ) hchar
  rw [Matrix.eval_charpoly, Matrix.eval_charpoly] at heval
  have hscalar :
      Matrix.scalar H.vertexSet μ = μ • (1 : Matrix H.vertexSet H.vertexSet ℝ) := by
    ext i j
    by_cases hij : i = j
    · subst hij; simp
    · simp [hij]
  rwa [hscalar] at heval

end ConsensusSimilarity

end Papers.arxiv_2104_01973

end

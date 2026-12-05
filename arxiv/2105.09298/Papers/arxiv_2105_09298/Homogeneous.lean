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

public import Papers.arxiv_2105_09298.BlockSpectrum
public import Mathlib.Analysis.Calculus.Deriv.Add

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Normed.Algebra.MatrixExponential

/-!
# Homogeneous Distributed Least-Squares Algorithm (Section III, Theorem 1)

Formalization of Section III and Appendix B of Huang and Meng,
*Distributed algorithms for the least square solution of linear equations* (`arXiv:2105.09298`):

1. **Algorithm dynamics (`\eqref{6}`)**: `HomogAssumption1`, `homogRowSum`, `homogOutput`, and
   `IsHomogSol`.
2. **Compact block form (`\eqref{7}`–`\eqref{11}`)**: `homogHatA`, `homogHatL_R`, `homogHatL_c`,
   `homogPermMatrix`, `homogTildeL_c`, `homogSystemMatrix`, `homogState`,
   `isHomogSol_iff_compactODE`, and `exists_homogSol_of_init`.
3. **Convergence (`Theorem 1`)**: `homogSystemMatrix_isSemistableNondefectiveZero`,
   `exists_homog_equilibrium`, and `thm1_homogeneous_convergence`.

## Source correspondence

- `distributed_solver_TAC_v4.tex:304-348` (`\eqref{3}`–`\eqref{6}`, Assumption 1):
  `HomogAssumption1`, `homogRowSum`, `homogOutput`, `IsHomogSol`.
- `distributed_solver_TAC_v4.tex:355-387` (`\eqref{7}`–`\eqref{11}`):
  `homogHatA`, `homogHatL_R`, `homogHatL_c`, `homogPermMatrix`, `homogTildeL_c`,
  `homogSystemMatrix`, `homogState`, `isHomogSol_iff_compactODE`, `exists_homogSol_of_init`.
- `distributed_solver_TAC_v4.tex:401-405, 732-734` (Theorem 1 and Appendix B):
  `homogSystemMatrix_isSemistableNondefectiveZero`, `exists_homog_equilibrium`,
  `thm1_homogeneous_convergence`.

## Formalization Notes

- In `\eqref{11}` (`distributed_solver_TAC_v4.tex:386`), the `(3,3)` block of the system matrix is
  printed as `-\hat{A}\tilde{L}_c` instead of `-\tilde{L}_c` from `\eqref{10}`.
- Appendix B (`distributed_solver_TAC_v4.tex:732-734`) reduces Theorem 1 to Case 1 of Section IV
  (`c = n`, `c_i = m`), although Case 1 assumes identical row/column graphs across blocks; proving
  Theorem 1 directly via Lemma 2 establishes it for arbitrary connected row/column graphs.
-/

namespace Papers.arxiv_2105_09298

public section

open Filter Matrix SimpleGraph
open scoped Topology

/-! ### Assumption 1 and Distributed Dynamics (`\eqref{3}`–`\eqref{6}`) -/

section Dynamics

/-- **Assumption 1 (`distributed_solver_TAC_v4.tex:321-323`).** Every row communication graph
`G_R i` and every column communication graph `G_c j` is undirected and connected. -/
def HomogAssumption1 {m n : ℕ} (G_R : Fin m → SimpleGraph (Fin n))
    (G_c : Fin n → SimpleGraph (Fin m)) : Prop :=
  (∀ i : Fin m, (G_R i).Connected) ∧ ∀ j : Fin n, (G_c j).Connected

/-- Definitional unfolding of `HomogAssumption1`. -/
theorem homogAssumption1_def {m n : ℕ} (G_R : Fin m → SimpleGraph (Fin n))
    (G_c : Fin n → SimpleGraph (Fin m)) :
    HomogAssumption1 G_R G_c =
      ((∀ i : Fin m, (G_R i).Connected) ∧ ∀ j : Fin n, (G_c j).Connected) := by rfl

/-- Characterization of `HomogAssumption1`. -/
@[simp, grind =]
theorem homogAssumption1_iff {m n : ℕ} {G_R : Fin m → SimpleGraph (Fin n)}
    {G_c : Fin n → SimpleGraph (Fin m)} :
    HomogAssumption1 G_R G_c ↔
      (∀ i : Fin m, (G_R i).Connected) ∧ ∀ j : Fin n, (G_c j).Connected := by rfl

/-- Row sum `b_i = ∑_{j=1}^n b_{ij}` of the right-hand side partition (`\eqref{3}`). -/
def homogRowSum {m n : ℕ} (bPart : Fin m → Fin n → ℝ) : Fin m → ℝ :=
  fun i ↦ ∑ j : Fin n, bPart i j

/-- Definitional unfolding of `homogRowSum`. -/
theorem homogRowSum_def {m n : ℕ} (bPart : Fin m → Fin n → ℝ) :
    homogRowSum bPart = fun i ↦ ∑ j : Fin n, bPart i j := by rfl

/-- Coordinate evaluation of `homogRowSum`. -/
@[simp, grind =]
theorem homogRowSum_apply {m n : ℕ} (bPart : Fin m → Fin n → ℝ) (i : Fin m) :
    homogRowSum bPart i = ∑ j : Fin n, bPart i j := by rfl

/-- Auxiliary output `y_{ij}(t) = ξ_{ij}(t) + A_{ij} x_{ij}(t) - b_{ij}` (`\eqref{6}`). -/
def homogOutput {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (bPart : Fin m → Fin n → ℝ)
    (x ξ : ℝ → Fin m → Fin n → ℝ) : ℝ → Fin m → Fin n → ℝ :=
  fun t i j ↦ ξ t i j + A i j * x t i j - bPart i j

/-- Definitional unfolding of `homogOutput`. -/
theorem homogOutput_def {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (bPart : Fin m → Fin n → ℝ)
    (x ξ : ℝ → Fin m → Fin n → ℝ) :
    homogOutput A bPart x ξ = fun t i j ↦ ξ t i j + A i j * x t i j - bPart i j := by rfl

/-- Coordinate evaluation of `homogOutput`. -/
@[simp, grind =]
theorem homogOutput_apply {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (bPart : Fin m → Fin n → ℝ)
    (x ξ : ℝ → Fin m → Fin n → ℝ) (t : ℝ) (i : Fin m) (j : Fin n) :
    homogOutput A bPart x ξ t i j = ξ t i j + A i j * x t i j - bPart i j := by rfl

/-- Global solution predicate for the homogeneous distributed algorithm (`\eqref{6}`). -/
def IsHomogSol {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (bPart : Fin m → Fin n → ℝ)
    (G_R : Fin m → SimpleGraph (Fin n)) [∀ i, DecidableRel (G_R i).Adj]
    (G_c : Fin n → SimpleGraph (Fin m)) [∀ j, DecidableRel (G_c j).Adj]
    (x ξ z : ℝ → Fin m → Fin n → ℝ) : Prop :=
  let y := homogOutput A bPart x ξ
  ∀ t : ℝ, ∀ i : Fin m, ∀ j : Fin n,
    HasDerivAt (fun s ↦ x s i j)
      (-(A i j * y t i j - ∑ k ∈ (G_c j).neighborFinset i, (z t i j - z t k j)) -
        ∑ k ∈ (G_c j).neighborFinset i, (x t i j - x t k j)) t ∧
    HasDerivAt (fun s ↦ ξ s i j)
      (-∑ k ∈ (G_R i).neighborFinset j, (y t i j - y t i k)) t ∧
    HasDerivAt (fun s ↦ z s i j)
      (A i j * y t i j - ∑ k ∈ (G_c j).neighborFinset i, (z t i j - z t k j)) t

/-- Definitional unfolding of `IsHomogSol`. -/
theorem isHomogSol_def {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (bPart : Fin m → Fin n → ℝ)
    (G_R : Fin m → SimpleGraph (Fin n)) [∀ i, DecidableRel (G_R i).Adj]
    (G_c : Fin n → SimpleGraph (Fin m)) [∀ j, DecidableRel (G_c j).Adj]
    (x ξ z : ℝ → Fin m → Fin n → ℝ) :
    IsHomogSol A bPart G_R G_c x ξ z =
      (∀ t : ℝ, ∀ i : Fin m, ∀ j : Fin n,
        HasDerivAt (fun s ↦ x s i j)
          (-(A i j * homogOutput A bPart x ξ t i j -
            ∑ k ∈ (G_c j).neighborFinset i, (z t i j - z t k j)) -
            ∑ k ∈ (G_c j).neighborFinset i, (x t i j - x t k j)) t ∧
        HasDerivAt (fun s ↦ ξ s i j)
          (-∑ k ∈ (G_R i).neighborFinset j,
            (homogOutput A bPart x ξ t i j - homogOutput A bPart x ξ t i k)) t ∧
        HasDerivAt (fun s ↦ z s i j)
          (A i j * homogOutput A bPart x ξ t i j -
            ∑ k ∈ (G_c j).neighborFinset i, (z t i j - z t k j)) t) := by rfl

/-- Characterization of `IsHomogSol`. -/
@[simp, grind =]
theorem isHomogSol_iff {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ} {bPart : Fin m → Fin n → ℝ}
    {G_R : Fin m → SimpleGraph (Fin n)} [∀ i, DecidableRel (G_R i).Adj]
    {G_c : Fin n → SimpleGraph (Fin m)} [∀ j, DecidableRel (G_c j).Adj]
    {x ξ z : ℝ → Fin m → Fin n → ℝ} :
    IsHomogSol A bPart G_R G_c x ξ z ↔
      ∀ t : ℝ, ∀ i : Fin m, ∀ j : Fin n,
        HasDerivAt (fun s ↦ x s i j)
          (-(A i j * homogOutput A bPart x ξ t i j -
            ∑ k ∈ (G_c j).neighborFinset i, (z t i j - z t k j)) -
            ∑ k ∈ (G_c j).neighborFinset i, (x t i j - x t k j)) t ∧
        HasDerivAt (fun s ↦ ξ s i j)
          (-∑ k ∈ (G_R i).neighborFinset j,
            (homogOutput A bPart x ξ t i j - homogOutput A bPart x ξ t i k)) t ∧
        HasDerivAt (fun s ↦ z s i j)
          (A i j * homogOutput A bPart x ξ t i j -
            ∑ k ∈ (G_c j).neighborFinset i, (z t i j - z t k j)) t := by rfl

end Dynamics

/-! ### Compact Matrix Formulation (`\eqref{7}`–`\eqref{11}`) -/

section CompactMatrices

/-- Diagonal coefficient matrix `\hat{A} = \mathrm{diag}(A_{ij})` in `\eqref{10}`. -/
def homogHatA {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    Matrix (Fin m × Fin n) (Fin m × Fin n) ℝ :=
  Matrix.diagonal fun p ↦ A p.1 p.2

/-- Definitional unfolding of `homogHatA`. -/
theorem homogHatA_def {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    homogHatA A = Matrix.diagonal fun p ↦ A p.1 p.2 := by rfl

/-- Matrix-vector action of `homogHatA A`. -/
@[simp]
theorem homogHatA_mulVec_apply {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (v : Fin m × Fin n → ℝ) (i : Fin m) (j : Fin n) :
    (homogHatA A *ᵥ v) (i, j) = A i j * v (i, j) := by
  rw [homogHatA_def, Matrix.mulVec_diagonal]

/-- Block-diagonal row Laplacian `\hat{L}_R = \mathrm{diag}(L_{\mathcal{G}_1^R}, \dots)`
in `\eqref{10}`. -/
def homogHatL_R {m n : ℕ} (G_R : Fin m → SimpleGraph (Fin n)) [∀ i, DecidableRel (G_R i).Adj] :
    Matrix (Fin m × Fin n) (Fin m × Fin n) ℝ :=
  Matrix.reindex (Equiv.sigmaEquivProd (Fin m) (Fin n)) (Equiv.sigmaEquivProd (Fin m) (Fin n))
    (Matrix.blockDiagonal' fun i ↦ (G_R i).lapMatrix ℝ)

/-- Definitional unfolding of `homogHatL_R`. -/
theorem homogHatL_R_def {m n : ℕ} (G_R : Fin m → SimpleGraph (Fin n))
    [∀ i, DecidableRel (G_R i).Adj] :
    homogHatL_R G_R =
      Matrix.reindex (Equiv.sigmaEquivProd (Fin m) (Fin n))
        (Equiv.sigmaEquivProd (Fin m) (Fin n))
        (Matrix.blockDiagonal' fun i ↦ (G_R i).lapMatrix ℝ) := by rfl

/-- Matrix-vector action of `homogHatL_R G_R`. -/
@[simp]
theorem homogHatL_R_mulVec_apply {m n : ℕ} (G_R : Fin m → SimpleGraph (Fin n))
    [∀ i, DecidableRel (G_R i).Adj] (v : Fin m × Fin n → ℝ) (i : Fin m) (j : Fin n) :
    (homogHatL_R G_R *ᵥ v) (i, j) =
      ∑ k ∈ (G_R i).neighborFinset j, (v (i, j) - v (i, k)) := by
  rw [homogHatL_R_def, Matrix.reindex_apply, Matrix.submatrix_mulVec_equiv]
  simp only [Function.comp_apply, Equiv.symm_symm, Equiv.sigmaEquivProd_symm_apply]
  rw [Matrix.mulVec, dotProduct, Fintype.sum_sigma, Finset.sum_eq_single i]
  · change (∑ b : Fin n,
        Matrix.blockDiagonal' (fun r ↦ (G_R r).lapMatrix ℝ) ⟨i, j⟩ ⟨i, b⟩ *
          (v ∘ ⇑(Equiv.sigmaEquivProd (Fin m) (Fin n))) ⟨i, b⟩) = _
    have hrow :
        (∑ b : Fin n,
            Matrix.blockDiagonal' (fun r ↦ (G_R r).lapMatrix ℝ) ⟨i, j⟩ ⟨i, b⟩ *
              (v ∘ ⇑(Equiv.sigmaEquivProd (Fin m) (Fin n))) ⟨i, b⟩) =
          ((G_R i).lapMatrix ℝ *ᵥ fun b ↦ v (i, b)) j := by
      simp [Matrix.blockDiagonal'_apply, Matrix.mulVec, dotProduct]
    rw [hrow, SimpleGraph.lapMatrix_mulVec_apply']
  · intro r _ hr
    exact Finset.sum_eq_zero fun b _ ↦ by simp [Matrix.blockDiagonal'_apply, hr.symm]
  · simp

/-- Block-diagonal column Laplacian `\hat{L}_c = \mathrm{diag}(L_{\mathcal{G}_1^c}, \dots)`
in `\eqref{9a}`. -/
def homogHatL_c {m n : ℕ} (G_c : Fin n → SimpleGraph (Fin m)) [∀ j, DecidableRel (G_c j).Adj] :
    Matrix (Fin n × Fin m) (Fin n × Fin m) ℝ :=
  Matrix.reindex (Equiv.sigmaEquivProd (Fin n) (Fin m)) (Equiv.sigmaEquivProd (Fin n) (Fin m))
    (Matrix.blockDiagonal' fun j ↦ (G_c j).lapMatrix ℝ)

/-- Definitional unfolding of `homogHatL_c`. -/
theorem homogHatL_c_def {m n : ℕ} (G_c : Fin n → SimpleGraph (Fin m))
    [∀ j, DecidableRel (G_c j).Adj] :
    homogHatL_c G_c =
      Matrix.reindex (Equiv.sigmaEquivProd (Fin n) (Fin m))
        (Equiv.sigmaEquivProd (Fin n) (Fin m))
        (Matrix.blockDiagonal' fun j ↦ (G_c j).lapMatrix ℝ) := by rfl

/-- Matrix-vector action of `homogHatL_c G_c`. -/
@[simp]
theorem homogHatL_c_mulVec_apply {m n : ℕ} (G_c : Fin n → SimpleGraph (Fin m))
    [∀ j, DecidableRel (G_c j).Adj] (v : Fin n × Fin m → ℝ) (j : Fin n) (i : Fin m) :
    (homogHatL_c G_c *ᵥ v) (j, i) =
      ∑ k ∈ (G_c j).neighborFinset i, (v (j, i) - v (j, k)) := by
  rw [homogHatL_c_def, Matrix.reindex_apply, Matrix.submatrix_mulVec_equiv]
  simp only [Function.comp_apply, Equiv.symm_symm, Equiv.sigmaEquivProd_symm_apply]
  rw [Matrix.mulVec, dotProduct, Fintype.sum_sigma, Finset.sum_eq_single j]
  · change (∑ b : Fin m,
        Matrix.blockDiagonal' (fun r ↦ (G_c r).lapMatrix ℝ) ⟨j, i⟩ ⟨j, b⟩ *
          (v ∘ ⇑(Equiv.sigmaEquivProd (Fin n) (Fin m))) ⟨j, b⟩) = _
    have hcol :
        (∑ b : Fin m,
            Matrix.blockDiagonal' (fun r ↦ (G_c r).lapMatrix ℝ) ⟨j, i⟩ ⟨j, b⟩ *
              (v ∘ ⇑(Equiv.sigmaEquivProd (Fin n) (Fin m))) ⟨j, b⟩) =
          ((G_c j).lapMatrix ℝ *ᵥ fun b ↦ v (j, b)) i := by
      simp [Matrix.blockDiagonal'_apply, Matrix.mulVec, dotProduct]
    rw [hcol, SimpleGraph.lapMatrix_mulVec_apply']
  · intro r _ hr
    exact Finset.sum_eq_zero fun b _ ↦ by simp [Matrix.blockDiagonal'_apply, hr.symm]
  · simp

/-- Row-to-column permutation matrix `P` from `\eqref{9}`, mapping `(i, j)`-indexed vectors to
`(j, i)`-indexed vectors. -/
def homogPermMatrix (m n : ℕ) : Matrix (Fin n × Fin m) (Fin m × Fin n) ℝ :=
  Matrix.of fun p q ↦ if p = q.swap then 1 else 0

/-- Definitional unfolding of `homogPermMatrix`. -/
theorem homogPermMatrix_def (m n : ℕ) :
    homogPermMatrix m n = Matrix.of fun p q ↦ if p = q.swap then (1 : ℝ) else 0 := by rfl

/-- Entrywise evaluation of `homogPermMatrix`. -/
@[simp, grind =]
theorem homogPermMatrix_apply (m n : ℕ) (p : Fin n × Fin m) (q : Fin m × Fin n) :
    homogPermMatrix m n p q = if p = q.swap then 1 else 0 := by rfl

/-- Matrix-vector action of `homogPermMatrix m n`. -/
@[simp]
theorem homogPermMatrix_mulVec_apply (m n : ℕ) (v : Fin m × Fin n → ℝ) (j : Fin n) (i : Fin m) :
    (homogPermMatrix m n *ᵥ v) (j, i) = v (i, j) := by
  simp only [Matrix.mulVec, dotProduct, homogPermMatrix_apply]
  rw [Finset.sum_eq_single (i, j)]
  · simp
  · intro q _ hq
    have hne : (j, i) ≠ q.swap := fun h ↦ hq (by rw [← Prod.swap_swap q, ← h]; rfl)
    simp [hne]
  · simp

/-- Matrix-vector action of `(homogPermMatrix m n)ᵀ`. -/
@[simp]
theorem homogPermMatrix_transpose_mulVec_apply (m n : ℕ) (v : Fin n × Fin m → ℝ)
    (i : Fin m) (j : Fin n) :
    ((homogPermMatrix m n)ᵀ *ᵥ v) (i, j) = v (j, i) := by
  simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, homogPermMatrix_apply]
  rw [Finset.sum_eq_single (j, i)]
  · simp
  · intro q _ hq; simp [hq]
  · simp

/-- Orthogonality of `homogPermMatrix`: `Pᵀ * P = 1` (`\eqref{9}`). -/
@[simp]
theorem homogPermMatrix_transpose_mul (m n : ℕ) :
    (homogPermMatrix m n)ᵀ * homogPermMatrix m n = 1 := by
  ext p q
  simp only [Matrix.mul_apply, Matrix.transpose_apply, homogPermMatrix_apply, Matrix.one_apply]
  rw [Finset.sum_eq_single p.swap]
  · by_cases hpq : p = q
    · subst hpq; simp
    · have hne : p.swap ≠ q.swap := fun h ↦ hpq (Prod.swap_injective h)
      simp [hpq, hne]
  · intro r _ hr; simp [hr]
  · simp

/-- Reversed orthogonality of `homogPermMatrix`: `P * Pᵀ = 1`. -/
@[simp]
theorem homogPermMatrix_mul_transpose (m n : ℕ) :
    homogPermMatrix m n * (homogPermMatrix m n)ᵀ = 1 := by
  ext p q
  simp only [Matrix.mul_apply, Matrix.transpose_apply, homogPermMatrix_apply, Matrix.one_apply]
  rw [Finset.sum_eq_single p.swap]
  · by_cases hpq : p = q
    · subst hpq; simp
    · simp [hpq, eq_comm]
  · intro r _ hr
    have hne : p ≠ r.swap := fun h ↦ hr (by simp [h])
    simp [hne]
  · simp

/-- Permuted column Laplacian `\tilde{L}_c = Pᵀ \hat{L}_c P` (`\eqref{10}`). -/
def homogTildeL_c {m n : ℕ} (G_c : Fin n → SimpleGraph (Fin m))
    [∀ j, DecidableRel (G_c j).Adj] :
    Matrix (Fin m × Fin n) (Fin m × Fin n) ℝ :=
  (homogPermMatrix m n)ᵀ * homogHatL_c G_c * homogPermMatrix m n

/-- Definitional unfolding of `homogTildeL_c`. -/
theorem homogTildeL_c_def {m n : ℕ} (G_c : Fin n → SimpleGraph (Fin m))
    [∀ j, DecidableRel (G_c j).Adj] :
    homogTildeL_c G_c = (homogPermMatrix m n)ᵀ * homogHatL_c G_c * homogPermMatrix m n := by rfl

/-- Matrix-vector action of `homogTildeL_c G_c`. -/
@[simp]
theorem homogTildeL_c_mulVec_apply {m n : ℕ} (G_c : Fin n → SimpleGraph (Fin m))
    [∀ j, DecidableRel (G_c j).Adj] (v : Fin m × Fin n → ℝ) (i : Fin m) (j : Fin n) :
    (homogTildeL_c G_c *ᵥ v) (i, j) =
      ∑ k ∈ (G_c j).neighborFinset i, (v (i, j) - v (k, j)) := by
  rw [homogTildeL_c_def, Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
    homogPermMatrix_transpose_mulVec_apply, homogHatL_c_mulVec_apply]
  exact Finset.sum_congr rfl fun k _ ↦ by simp [homogPermMatrix_mulVec_apply]

/-- Permutation intertwining identity `P (\tilde{L}_c v) = \hat{L}_c (P v)` (`\eqref{9a}`). -/
theorem homogPermMatrix_mulVec_tildeL_c {m n : ℕ} (G_c : Fin n → SimpleGraph (Fin m))
    [∀ j, DecidableRel (G_c j).Adj] (v : Fin m × Fin n → ℝ) :
    homogPermMatrix m n *ᵥ (homogTildeL_c G_c *ᵥ v) =
      homogHatL_c G_c *ᵥ (homogPermMatrix m n *ᵥ v) := by
  rw [homogTildeL_c_def, Matrix.mul_assoc, Matrix.mulVec_mulVec, ← Matrix.mul_assoc,
    homogPermMatrix_mul_transpose, Matrix.one_mul, ← Matrix.mulVec_mulVec]

/-- Compact 3×3 block system matrix of `\eqref{10}` (and repaired `\eqref{11}`). -/
def homogSystemMatrix {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (G_R : Fin m → SimpleGraph (Fin n)) [∀ i, DecidableRel (G_R i).Adj]
    (G_c : Fin n → SimpleGraph (Fin m)) [∀ j, DecidableRel (G_c j).Adj] :
    Matrix ((Fin m × Fin n) ⊕ ((Fin m × Fin n) ⊕ (Fin m × Fin n)))
      ((Fin m × Fin n) ⊕ ((Fin m × Fin n) ⊕ (Fin m × Fin n))) ℝ :=
  blockStabilizerMatrix (homogTildeL_c G_c) (homogHatL_R G_R) (homogHatA A)

/-- Definitional unfolding of `homogSystemMatrix`. -/
theorem homogSystemMatrix_def {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (G_R : Fin m → SimpleGraph (Fin n)) [∀ i, DecidableRel (G_R i).Adj]
    (G_c : Fin n → SimpleGraph (Fin m)) [∀ j, DecidableRel (G_c j).Adj] :
    homogSystemMatrix A G_R G_c =
      blockStabilizerMatrix (homogTildeL_c G_c) (homogHatL_R G_R) (homogHatA A) := by rfl

/-- Packed 3-block state vector `(xHat, yHat, zHat)` for the compact ODE `\eqref{10}`. -/
def homogState {m n : ℕ} (x y z : Fin m → Fin n → ℝ) :
    (Fin m × Fin n) ⊕ ((Fin m × Fin n) ⊕ (Fin m × Fin n)) → ℝ
  | Sum.inl p => x p.1 p.2
  | Sum.inr (Sum.inl p) => y p.1 p.2
  | Sum.inr (Sum.inr p) => z p.1 p.2

/-- First block evaluation of `homogState`. -/
@[simp, grind =]
theorem homogState_inl {m n : ℕ} (x y z : Fin m → Fin n → ℝ) (p : Fin m × Fin n) :
    homogState x y z (Sum.inl p) = x p.1 p.2 := by rfl

/-- Second block evaluation of `homogState`. -/
@[simp, grind =]
theorem homogState_inr_inl {m n : ℕ} (x y z : Fin m → Fin n → ℝ) (p : Fin m × Fin n) :
    homogState x y z (Sum.inr (Sum.inl p)) = y p.1 p.2 := by rfl

/-- Third block evaluation of `homogState`. -/
@[simp, grind =]
theorem homogState_inr_inr {m n : ℕ} (x y z : Fin m → Fin n → ℝ) (p : Fin m × Fin n) :
    homogState x y z (Sum.inr (Sum.inr p)) = z p.1 p.2 := by rfl

private lemma homogSystemMatrix_mulVec_inl {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (G_R : Fin m → SimpleGraph (Fin n)) [∀ i, DecidableRel (G_R i).Adj]
    (G_c : Fin n → SimpleGraph (Fin m)) [∀ j, DecidableRel (G_c j).Adj]
    (x y z : Fin m → Fin n → ℝ) (i : Fin m) (j : Fin n) :
    (homogSystemMatrix A G_R G_c *ᵥ homogState x y z) (Sum.inl (i, j)) =
      -(A i j * y i j - ∑ k ∈ (G_c j).neighborFinset i, (z i j - z k j)) -
        ∑ k ∈ (G_c j).neighborFinset i, (x i j - x k j) := by
  rw [homogSystemMatrix_def, blockStabilizerMatrix_mulVec_inl]
  simp only [Pi.add_apply, Pi.sub_apply, Matrix.neg_mulVec, Pi.neg_apply]
  change -(homogTildeL_c G_c *ᵥ fun p ↦ x p.1 p.2) (i, j) -
      (homogHatA A *ᵥ fun p ↦ y p.1 p.2) (i, j) +
      (homogTildeL_c G_c *ᵥ fun p ↦ z p.1 p.2) (i, j) = _
  rw [homogTildeL_c_mulVec_apply, homogHatA_mulVec_apply, homogTildeL_c_mulVec_apply]
  ring

private lemma homogSystemMatrix_mulVec_inr_inl {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (G_R : Fin m → SimpleGraph (Fin n)) [∀ i, DecidableRel (G_R i).Adj]
    (G_c : Fin n → SimpleGraph (Fin m)) [∀ j, DecidableRel (G_c j).Adj]
    (x y z : Fin m → Fin n → ℝ) (i : Fin m) (j : Fin n) :
    (homogSystemMatrix A G_R G_c *ᵥ homogState x y z) (Sum.inr (Sum.inl (i, j))) =
      -∑ k ∈ (G_R i).neighborFinset j, (y i j - y i k) +
        A i j * (-(A i j * y i j - ∑ k ∈ (G_c j).neighborFinset i, (z i j - z k j)) -
          ∑ k ∈ (G_c j).neighborFinset i, (x i j - x k j)) := by
  rw [homogSystemMatrix_def, blockStabilizerMatrix_mulVec_inr_inl]
  simp only [Pi.add_apply, Pi.sub_apply, Matrix.neg_mulVec, Pi.neg_apply]
  have hdiagT : (homogHatA A)ᵀ = homogHatA A := by rw [homogHatA_def, Matrix.diagonal_transpose]
  rw [hdiagT]
  change -((homogHatA A * homogTildeL_c G_c) *ᵥ fun p ↦ x p.1 p.2) (i, j) -
      ((homogHatA A * homogHatA A + homogHatL_R G_R) *ᵥ fun p ↦ y p.1 p.2) (i, j) +
      ((homogHatA A * homogTildeL_c G_c) *ᵥ fun p ↦ z p.1 p.2) (i, j) = _
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.add_mulVec,
    ← Matrix.mulVec_mulVec, Pi.add_apply, homogHatA_mulVec_apply, homogHatA_mulVec_apply,
    homogHatA_mulVec_apply, homogHatA_mulVec_apply, homogTildeL_c_mulVec_apply,
    homogTildeL_c_mulVec_apply, homogHatL_R_mulVec_apply]
  ring

private lemma homogSystemMatrix_mulVec_inr_inr {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (G_R : Fin m → SimpleGraph (Fin n)) [∀ i, DecidableRel (G_R i).Adj]
    (G_c : Fin n → SimpleGraph (Fin m)) [∀ j, DecidableRel (G_c j).Adj]
    (x y z : Fin m → Fin n → ℝ) (i : Fin m) (j : Fin n) :
    (homogSystemMatrix A G_R G_c *ᵥ homogState x y z) (Sum.inr (Sum.inr (i, j))) =
      A i j * y i j - ∑ k ∈ (G_c j).neighborFinset i, (z i j - z k j) := by
  rw [homogSystemMatrix_def, blockStabilizerMatrix_mulVec_inr_inr]
  simp only [Pi.sub_apply]
  change (homogHatA A *ᵥ fun p ↦ y p.1 p.2) (i, j) -
      (homogTildeL_c G_c *ᵥ fun p ↦ z p.1 p.2) (i, j) = _
  rw [homogHatA_mulVec_apply, homogTildeL_c_mulVec_apply]

/-- Equivalence between componentwise distributed dynamics `\eqref{6}` and the compact linear
ODE `\eqref{10}` (`\dot{U} = M U`, `U = (\hat{x}, \hat{y}, \hat{z})`). -/
theorem isHomogSol_iff_compactODE {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (bPart : Fin m → Fin n → ℝ)
    (G_R : Fin m → SimpleGraph (Fin n)) [∀ i, DecidableRel (G_R i).Adj]
    (G_c : Fin n → SimpleGraph (Fin m)) [∀ j, DecidableRel (G_c j).Adj]
    (x ξ z : ℝ → Fin m → Fin n → ℝ) :
    IsHomogSol A bPart G_R G_c x ξ z ↔
      ∀ t : ℝ,
        HasDerivAt (fun s ↦ homogState (x s) (homogOutput A bPart x ξ s) (z s))
          (homogSystemMatrix A G_R G_c *ᵥ
            homogState (x t) (homogOutput A bPart x ξ t) (z t)) t := by
  constructor
  · intro hsol t
    rw [hasDerivAt_pi]
    rintro (⟨i, j⟩ | (⟨i, j⟩ | ⟨i, j⟩))
    · obtain ⟨hx, _, _⟩ := hsol t i j
      simpa [homogState_inl, homogSystemMatrix_mulVec_inl] using hx
    · obtain ⟨hx, hξ, _⟩ := hsol t i j
      have hy : HasDerivAt (fun s ↦ homogOutput A bPart x ξ s i j)
          (-∑ k ∈ (G_R i).neighborFinset j,
              (homogOutput A bPart x ξ t i j - homogOutput A bPart x ξ t i k) +
            A i j * (-(A i j * homogOutput A bPart x ξ t i j -
              ∑ k ∈ (G_c j).neighborFinset i, (z t i j - z t k j)) -
              ∑ k ∈ (G_c j).neighborFinset i, (x t i j - x t k j))) t := by
        simpa [homogOutput_apply] using (hξ.add (hx.const_mul (A i j))).sub_const (bPart i j)
      simpa [homogState_inr_inl, homogSystemMatrix_mulVec_inr_inl] using hy
    · obtain ⟨_, _, hz⟩ := hsol t i j
      simpa [homogState_inr_inr, homogSystemMatrix_mulVec_inr_inr] using hz
  · intro hU t i j
    have hcomp := (hasDerivAt_pi.1 (hU t))
    have hx : HasDerivAt (fun s ↦ x s i j)
        (-(A i j * homogOutput A bPart x ξ t i j -
          ∑ k ∈ (G_c j).neighborFinset i, (z t i j - z t k j)) -
          ∑ k ∈ (G_c j).neighborFinset i, (x t i j - x t k j)) t := by
      simpa [homogState_inl, homogSystemMatrix_mulVec_inl] using hcomp (Sum.inl (i, j))
    have hy : HasDerivAt (fun s ↦ homogOutput A bPart x ξ s i j)
        (-∑ k ∈ (G_R i).neighborFinset j,
            (homogOutput A bPart x ξ t i j - homogOutput A bPart x ξ t i k) +
          A i j * (-(A i j * homogOutput A bPart x ξ t i j -
            ∑ k ∈ (G_c j).neighborFinset i, (z t i j - z t k j)) -
            ∑ k ∈ (G_c j).neighborFinset i, (x t i j - x t k j))) t := by
      simpa [homogState_inr_inl, homogSystemMatrix_mulVec_inr_inl] using
        hcomp (Sum.inr (Sum.inl (i, j)))
    have hξ : HasDerivAt (fun s ↦ ξ s i j)
        (-∑ k ∈ (G_R i).neighborFinset j,
          (homogOutput A bPart x ξ t i j - homogOutput A bPart x ξ t i k)) t := by
      have heq : (fun s ↦ ξ s i j) =
          fun s ↦ homogOutput A bPart x ξ s i j + bPart i j - A i j * x s i j := by
        funext s; simp [homogOutput_apply]
      rw [heq]
      convert (hy.add_const (bPart i j)).sub (hx.const_mul (A i j)) using 1
      ring
    have hz : HasDerivAt (fun s ↦ z s i j)
        (A i j * homogOutput A bPart x ξ t i j -
          ∑ k ∈ (G_c j).neighborFinset i, (z t i j - z t k j)) t := by
      simpa [homogState_inr_inr, homogSystemMatrix_mulVec_inr_inr] using
        hcomp (Sum.inr (Sum.inr (i, j)))
    exact ⟨hx, hξ, hz⟩

/-- Every initial condition `(x₀, z₀)` with `ξ₀ = 0` yields a global solution `(x, ξ, z)` of
`\eqref{6}` via the matrix exponential flow of `homogSystemMatrix`. -/
theorem exists_homogSol_of_init {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (bPart : Fin m → Fin n → ℝ)
    (G_R : Fin m → SimpleGraph (Fin n)) [∀ i, DecidableRel (G_R i).Adj]
    (G_c : Fin n → SimpleGraph (Fin m)) [∀ j, DecidableRel (G_c j).Adj]
    (x₀ z₀ : Fin m → Fin n → ℝ) :
    ∃ x ξ z : ℝ → Fin m → Fin n → ℝ,
      IsHomogSol A bPart G_R G_c x ξ z ∧
        x 0 = x₀ ∧ z 0 = z₀ ∧ (∀ i : Fin m, ∀ j : Fin n, ξ 0 i j = 0) := by
  let y₀ : Fin m → Fin n → ℝ := fun i j ↦ A i j * x₀ i j - bPart i j
  let u₀ := homogState x₀ y₀ z₀
  let M := homogSystemMatrix A G_R G_c
  let u : ℝ → (Fin m × Fin n) ⊕ ((Fin m × Fin n) ⊕ (Fin m × Fin n)) → ℝ :=
    fun t ↦ NormedSpace.exp (t • M) *ᵥ u₀
  let x : ℝ → Fin m → Fin n → ℝ := fun t i j ↦ u t (Sum.inl (i, j))
  let y : ℝ → Fin m → Fin n → ℝ := fun t i j ↦ u t (Sum.inr (Sum.inl (i, j)))
  let z : ℝ → Fin m → Fin n → ℝ := fun t i j ↦ u t (Sum.inr (Sum.inr (i, j)))
  let ξ : ℝ → Fin m → Fin n → ℝ := fun t i j ↦ y t i j - A i j * x t i j + bPart i j
  refine ⟨x, ξ, z, ?_, ?_, ?_, ?_⟩
  · rw [isHomogSol_iff_compactODE]
    have hst : (fun s ↦ homogState (x s) (homogOutput A bPart x ξ s) (z s)) = u := by
      funext s p
      rcases p with ⟨i, j⟩ | (⟨i, j⟩ | ⟨i, j⟩)
      · rfl
      · change y s i j - A i j * x s i j + bPart i j + A i j * x s i j - bPart i j =
          u s (Sum.inr (Sum.inl (i, j)))
        dsimp [y]; ring
      · rfl
    rw [hst]
    intro t
    refine (Matrix.hasDerivAt_exp_smul_mulVec M u₀ t).congr_deriv ?_
    have hfun : u t = homogState (x t) (homogOutput A bPart x ξ t) (z t) :=
      congrFun hst.symm t
    rw [← hfun]
  · ext i j; simp [x, u, u₀, homogState_inl]
  · ext i j; simp [z, u, u₀, homogState_inr_inr]
  · intro i j; simp [ξ, y, x, u, u₀, y₀, homogState_inl, homogState_inr_inl]

end CompactMatrices

/-! ### Spectral Stability, Equilibrium Existence, and Theorem 1 -/

section Convergence

private lemma homogHatL_R_posSemidef {m n : ℕ} (G_R : Fin m → SimpleGraph (Fin n))
    [∀ i, DecidableRel (G_R i).Adj] : (homogHatL_R G_R).PosSemidef := by
  rw [homogHatL_R_def, Matrix.reindex_apply]
  exact (blockDiagonal'_posSemidef fun i ↦ lapMatrix_posSemidef_real (G_R i)).submatrix _

private lemma homogHatL_c_posSemidef {m n : ℕ} (G_c : Fin n → SimpleGraph (Fin m))
    [∀ j, DecidableRel (G_c j).Adj] : (homogHatL_c G_c).PosSemidef := by
  rw [homogHatL_c_def, Matrix.reindex_apply]
  exact (blockDiagonal'_posSemidef fun j ↦ lapMatrix_posSemidef_real (G_c j)).submatrix _

private lemma homogTildeL_c_posSemidef {m n : ℕ} (G_c : Fin n → SimpleGraph (Fin m))
    [∀ j, DecidableRel (G_c j).Adj] : (homogTildeL_c G_c).PosSemidef := by
  rw [homogTildeL_c_def]
  simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
    (homogHatL_c_posSemidef G_c).mul_mul_conjTranspose_same (homogPermMatrix m n)ᵀ

/-- **Semistability of the homogeneous system matrix (`\eqref{10}`).** By Lemma 2, every nonzero
eigenvalue of `homogSystemMatrix A G_R G_c` has strictly negative real part and `0` is
non-defective. -/
theorem homogSystemMatrix_isSemistableNondefectiveZero {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (G_R : Fin m → SimpleGraph (Fin n)) [∀ i, DecidableRel (G_R i).Adj]
    (G_c : Fin n → SimpleGraph (Fin m)) [∀ j, DecidableRel (G_c j).Adj] :
    (homogSystemMatrix A G_R G_c).IsSemistableNondefectiveZero := by
  rw [homogSystemMatrix_def]
  exact lemma2_blockStabilizerMatrix_isSemistableNondefectiveZero (homogHatA A)
    (homogTildeL_c_posSemidef G_c) (homogHatL_R_posSemidef G_R)

/-- **Existence of an equilibrium (`Theorem 1` proof helper).** Under Assumption 1 and
`∑ j, bPart i j = b i`, there exists `(x̃*, ỹ*, z̃*)` in `ker (homogSystemMatrix A G_R G_c)` whose
first block achieves column consensus `xStar` and whose recovered `ξ*` sums to zero on every row.
-/
theorem exists_homog_equilibrium {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (bPart : Fin m → Fin n → ℝ) (b : Fin m → ℝ)
    (G_R : Fin m → SimpleGraph (Fin n)) [∀ i, DecidableRel (G_R i).Adj]
    (G_c : Fin n → SimpleGraph (Fin m)) [∀ j, DecidableRel (G_c j).Adj]
    (hAssump : HomogAssumption1 G_R G_c) (hb : ∀ i : Fin m, ∑ j : Fin n, bPart i j = b i) :
    ∃ xStar : Fin n → ℝ, ∃ yEq zEq : Fin m → Fin n → ℝ,
      IsLeastSquaresVector A b xStar ∧
      (∀ i : Fin m, ∑ j : Fin n, (yEq i j - A i j * xStar j + bPart i j) = 0) ∧
      homogSystemMatrix A G_R G_c *ᵥ
        homogState (fun _ j ↦ xStar j) yEq zEq = 0 := by
  obtain ⟨hGR, hGc⟩ := hAssump
  obtain ⟨xStar, hxStar⟩ := exists_isLeastSquaresVector A b
  have hnorm : Aᵀ *ᵥ (A *ᵥ xStar - b) = 0 :=
    (lemma1_isLeastSquaresVector_iff_normal_eq A b xStar).1 hxStar
  let r : Fin m → ℝ := fun i ↦ (A *ᵥ xStar - b) i / (n : ℝ)
  let yEq : Fin m → Fin n → ℝ := fun i _ ↦ r i
  have hcol_sum (j : Fin n) : ∑ i : Fin m, A i j * r i = 0 := by
    have hj := congrFun hnorm j
    simp only [Matrix.mulVec_transpose, Matrix.vecMul, dotProduct, Pi.zero_apply] at hj
    have hr_mul : ∀ i : Fin m, A i j * r i = ((A *ᵥ xStar - b) i * A i j) / (n : ℝ) :=
      fun i ↦ by dsimp [r]; ring
    simp_rw [hr_mul, ← Finset.sum_div, hj, zero_div]
  have hz_ex : ∀ j : Fin n, ∃ zcol : Fin m → ℝ,
      (G_c j).lapMatrix ℝ *ᵥ zcol = fun i ↦ A i j * r i :=
    fun j ↦ exists_lapMatrix_mulVec_eq_of_sum_eq_zero (hGc j) (hcol_sum j)
  choose zcol hzcol using hz_ex
  let zEq : Fin m → Fin n → ℝ := fun i j ↦ zcol j i
  refine ⟨xStar, yEq, zEq, hxStar, ?_, ?_⟩
  · intro i
    have hn : (n : ℝ) ≠ 0 := by
      have hpos : 0 < n := by simpa using Fintype.card_pos_iff.mpr (hGR i).nonempty
      exact Nat.cast_ne_zero.mpr hpos.ne'
    have hAx : ∑ j : Fin n, A i j * xStar j = (A *ᵥ xStar) i := by
      simp [Matrix.mulVec, dotProduct]
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, yEq, r, hAx, hb i]
    field_simp [hn]
    simp [Pi.sub_apply]
  · ext p
    rcases p with ⟨i, j⟩ | (⟨i, j⟩ | ⟨i, j⟩)
    · rw [homogSystemMatrix_mulVec_inl]
      have hLcz : ∑ k ∈ (G_c j).neighborFinset i, (zEq i j - zEq k j) = A i j * r i := by
        simpa [zEq, SimpleGraph.lapMatrix_mulVec_apply'] using congrFun (hzcol j) i
      simp [yEq, hLcz]
    · rw [homogSystemMatrix_mulVec_inr_inl]
      have hLcz : ∑ k ∈ (G_c j).neighborFinset i, (zEq i j - zEq k j) = A i j * r i := by
        simpa [zEq, SimpleGraph.lapMatrix_mulVec_apply'] using congrFun (hzcol j) i
      simp [yEq, hLcz]
    · rw [homogSystemMatrix_mulVec_inr_inr]
      have hLcz : ∑ k ∈ (G_c j).neighborFinset i, (zEq i j - zEq k j) = A i j * r i := by
        simpa [zEq, SimpleGraph.lapMatrix_mulVec_apply'] using congrFun (hzcol j) i
      simp [yEq, hLcz]

private lemma sum_homog_xi_eq_zero {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (bPart : Fin m → Fin n → ℝ)
    (G_R : Fin m → SimpleGraph (Fin n)) [∀ i, DecidableRel (G_R i).Adj]
    (G_c : Fin n → SimpleGraph (Fin m)) [∀ j, DecidableRel (G_c j).Adj]
    {x ξ z : ℝ → Fin m → Fin n → ℝ} (hsol : IsHomogSol A bPart G_R G_c x ξ z)
    (hξ0 : ∀ i : Fin m, ∀ j : Fin n, ξ 0 i j = 0) (t : ℝ) (i : Fin m) :
    ∑ j : Fin n, ξ t i j = 0 := by
  have hderiv : ∀ s : ℝ, HasDerivAt (fun τ ↦ ∑ j : Fin n, ξ τ i j) 0 s := fun s ↦ by
    have hsum := HasDerivAt.fun_sum (u := Finset.univ) fun j _ ↦ (hsol s i j).2.1
    refine hsum.congr_deriv ?_
    have hlap :
        (∑ j : Fin n, -∑ k ∈ (G_R i).neighborFinset j,
            (homogOutput A bPart x ξ s i j - homogOutput A bPart x ξ s i k)) =
          -∑ j : Fin n, ((G_R i).lapMatrix ℝ *ᵥ fun k ↦ homogOutput A bPart x ξ s i k) j := by
      rw [Finset.sum_neg_distrib]
      exact congrArg Neg.neg (Finset.sum_congr rfl fun j _ ↦
        by rw [SimpleGraph.lapMatrix_mulVec_apply'])
    rw [hlap, sum_lapMatrix_mulVec_eq_zero, neg_zero]
  rw [is_const_of_deriv_eq_zero (fun s ↦ (hderiv s).differentiableAt)
    (fun s ↦ (hderiv s).deriv) t 0]
  exact Finset.sum_eq_zero fun j _ ↦ hξ0 i j

/-- **Theorem 1 (`distributed_solver_TAC_v4.tex:402-404`, Appendix B `732-734`).**
Under Assumption 1 and `ξ_{ij}(0) = 0`, any trajectory `(x, ξ, z)` of `\eqref{6}` satisfies:
1. All agent states `x_{ij}(t)` converge exponentially to a column-consensus vector
   `(i, j) ↦ xStar j`, with `xStar` a least-squares solution of `A x = b`;
2. `xStar` is an exact solution (`A *ᵥ xStar = b`) if and only if `y_{ij}(t) → 0` as `t → +∞`. -/
theorem thm1_homogeneous_convergence {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (bPart : Fin m → Fin n → ℝ) (b : Fin m → ℝ)
    (G_R : Fin m → SimpleGraph (Fin n)) [∀ i, DecidableRel (G_R i).Adj]
    (G_c : Fin n → SimpleGraph (Fin m)) [∀ j, DecidableRel (G_c j).Adj]
    (hAssump : HomogAssumption1 G_R G_c) (hb : ∀ i : Fin m, ∑ j : Fin n, bPart i j = b i)
    {x ξ z : ℝ → Fin m → Fin n → ℝ} (hsol : IsHomogSol A bPart G_R G_c x ξ z)
    (hξ0 : ∀ i : Fin m, ∀ j : Fin n, ξ 0 i j = 0) :
    ∃ xStar : Fin n → ℝ,
      IsLeastSquaresVector A b xStar ∧
      Tendsto x atTop (𝓝 (fun _ j ↦ xStar j)) ∧
      (∃ K α : ℝ, 0 < K ∧ 0 < α ∧
        ∀ t : ℝ, 0 ≤ t →
          ‖x t - (fun _ j ↦ xStar j)‖ ≤
            K * Real.exp (-α * t) *
              ‖homogState (x 0) (homogOutput A bPart x ξ 0) (z 0)‖ ∧
          ∀ i : Fin m, ∀ j : Fin n,
            |x t i j - xStar j| ≤
              K * Real.exp (-α * t) *
                ‖homogState (x 0) (homogOutput A bPart x ξ 0) (z 0)‖) ∧
      (A *ᵥ xStar = b ↔ Tendsto (homogOutput A bPart x ξ) atTop (𝓝 0)) := by
  let y := homogOutput A bPart x ξ
  let U : ℝ → (Fin m × Fin n) ⊕ ((Fin m × Fin n) ⊕ (Fin m × Fin n)) → ℝ :=
    fun t ↦ homogState (x t) (y t) (z t)
  have hU_ode : ∀ s : ℝ, HasDerivAt U (homogSystemMatrix A G_R G_c *ᵥ U s) s :=
    (isHomogSol_iff_compactODE A bPart G_R G_c x ξ z).1 hsol
  obtain ⟨K₀, α, P, hK₀, hα, _, hAP, _, _, hdec⟩ :=
    (homogSystemMatrix_isSemistableNondefectiveZero A G_R G_c).exists_exp_decay_to_ker
  let uStar := P *ᵥ U 0
  have huStar_ker : homogSystemMatrix A G_R G_c *ᵥ uStar = 0 := by
    rw [Matrix.mulVec_mulVec, hAP, Matrix.zero_mulVec]
  have hU_decay : ∀ t : ℝ, 0 ≤ t →
      ‖U t - uStar‖ ≤ K₀ * Real.exp (-α * t) * ‖U 0 - uStar‖ := hdec U hU_ode
  have hU_tendsto : Tendsto U atTop (𝓝 uStar) := by
    rw [tendsto_sub_nhds_zero_iff.symm, tendsto_zero_iff_norm_tendsto_zero]
    have hbound : Tendsto (fun t : ℝ ↦ K₀ * Real.exp (-α * t) * ‖U 0 - uStar‖) atTop (𝓝 0) := by
      have hneg : Tendsto (fun t : ℝ ↦ -α * t) atTop atBot := by
        have h1 : Tendsto (fun t : ℝ ↦ α * t) atTop atTop :=
          Filter.Tendsto.const_mul_atTop hα tendsto_id
        have h2 : Tendsto (fun t : ℝ ↦ -(α * t)) atTop atBot :=
          Filter.tendsto_neg_atTop_atBot.comp h1
        simpa [neg_mul] using h2
      simpa using ((Real.tendsto_exp_atBot.comp hneg).const_mul K₀).mul_const ‖U 0 - uStar‖
    exact squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _)
      (eventually_ge_atTop 0 |>.mono fun t ht ↦ hU_decay t ht) hbound
  let xLim : Fin m → Fin n → ℝ := fun i j ↦ uStar (Sum.inl (i, j))
  let yLim : Fin m → Fin n → ℝ := fun i j ↦ uStar (Sum.inr (Sum.inl (i, j)))
  let zLim : Fin m → Fin n → ℝ := fun i j ↦ uStar (Sum.inr (Sum.inr (i, j)))
  have huStar_eq : homogState xLim yLim zLim = uStar := by
    ext p; rcases p with ⟨i, j⟩ | (⟨i, j⟩ | ⟨i, j⟩) <;> rfl
  have hker_row1 (i : Fin m) (j : Fin n) :
      -(A i j * yLim i j - ∑ k ∈ (G_c j).neighborFinset i, (zLim i j - zLim k j)) -
        ∑ k ∈ (G_c j).neighborFinset i, (xLim i j - xLim k j) = 0 := by
    have h1 := congrFun huStar_ker (Sum.inl (i, j))
    rwa [← huStar_eq, homogSystemMatrix_mulVec_inl] at h1
  have hker_row2 (i : Fin m) (j : Fin n) :
      -∑ k ∈ (G_R i).neighborFinset j, (yLim i j - yLim i k) +
        A i j * (-(A i j * yLim i j -
          ∑ k ∈ (G_c j).neighborFinset i, (zLim i j - zLim k j)) -
          ∑ k ∈ (G_c j).neighborFinset i, (xLim i j - xLim k j)) = 0 := by
    have h2 := congrFun huStar_ker (Sum.inr (Sum.inl (i, j)))
    rwa [← huStar_eq, homogSystemMatrix_mulVec_inr_inl] at h2
  have hker_row3 (i : Fin m) (j : Fin n) :
      A i j * yLim i j - ∑ k ∈ (G_c j).neighborFinset i, (zLim i j - zLim k j) = 0 := by
    have h3 := congrFun huStar_ker (Sum.inr (Sum.inr (i, j)))
    rwa [← huStar_eq, homogSystemMatrix_mulVec_inr_inr] at h3
  have hx_col_eq : ∀ j : Fin n, ∀ i k : Fin m, xLim i j = xLim k j := fun j i k ↦ by
    have hslice : (G_c j).lapMatrix ℝ *ᵥ (fun r ↦ xLim r j) = 0 := by
      ext r
      rw [SimpleGraph.lapMatrix_mulVec_apply', Pi.zero_apply]
      linarith [hker_row1 r j, hker_row3 r j]
    exact (lapMatrix_mulVec_eq_zero_iff_const (hAssump.2 j)).1 hslice i k
  have hy_row_eq : ∀ i : Fin m, ∀ j k : Fin n, yLim i j = yLim i k := fun i j k ↦ by
    have hslice : (G_R i).lapMatrix ℝ *ᵥ (fun c ↦ yLim i c) = 0 := by
      ext c
      rw [SimpleGraph.lapMatrix_mulVec_apply', Pi.zero_apply]
      have hmul : A i c * (-(A i c * yLim i c -
          ∑ r ∈ (G_c c).neighborFinset i, (zLim i c - zLim r c)) -
          ∑ r ∈ (G_c c).neighborFinset i, (xLim i c - xLim r c)) = 0 := by
        rw [hker_row1 i c, mul_zero]
      linarith [hker_row2 i c, hmul]
    exact (lapMatrix_mulVec_eq_zero_iff_const (hAssump.1 i)).1 hslice j k
  let xStar : Fin n → ℝ := fun j ↦ if hm : 0 < m then xLim ⟨0, hm⟩ j else 0
  have hxLim_eq (i : Fin m) (j : Fin n) : xLim i j = xStar j := by
    have hm : 0 < m := Fin.pos i
    dsimp [xStar]
    rw [dite_eq_left hm]
    exact hx_col_eq j i ⟨0, hm⟩
  have hx_tendsto : Tendsto x atTop (𝓝 (fun _ j ↦ xStar j)) := by
    rw [tendsto_pi_nhds]; intro i; rw [tendsto_pi_nhds]; intro j
    simpa [U, homogState_inl, xLim, hxLim_eq i j] using
      (tendsto_pi_nhds.1 hU_tendsto) (Sum.inl (i, j))
  have hy_tendsto : Tendsto y atTop (𝓝 yLim) := by
    rw [tendsto_pi_nhds]; intro i; rw [tendsto_pi_nhds]; intro j
    simpa [U, homogState_inr_inl, yLim] using
      (tendsto_pi_nhds.1 hU_tendsto) (Sum.inr (Sum.inl (i, j)))
  have hyLim_eq (i : Fin m) (j : Fin n) : (n : ℝ) * yLim i j = (A *ᵥ xStar - b) i := by
    have hsum_t (t : ℝ) : ∑ k : Fin n, y t i k = ∑ k : Fin n, (A i k * x t i k - bPart i k) := by
      have hxi0 := sum_homog_xi_eq_zero A bPart G_R G_c hsol hξ0 t i
      have hsplit : ∑ k : Fin n, y t i k =
          (∑ k : Fin n, ξ t i k) + ∑ k : Fin n, (A i k * x t i k - bPart i k) := by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun k _ ↦ by simp [y, homogOutput_apply]; ring
      rw [hsplit, hxi0, zero_add]
    have hlim_lhs : Tendsto (fun t ↦ ∑ k : Fin n, (A i k * x t i k - bPart i k)) atTop
        (𝓝 (∑ k : Fin n, yLim i k)) :=
      (tendsto_finsetSum Finset.univ fun k _ ↦
        (tendsto_pi_nhds.1 ((tendsto_pi_nhds.1 hy_tendsto) i)) k).congr hsum_t
    have hlim_rhs : Tendsto (fun t ↦ ∑ k : Fin n, (A i k * x t i k - bPart i k)) atTop
        (𝓝 (∑ k : Fin n, (A i k * xStar k - bPart i k))) :=
      tendsto_finsetSum Finset.univ fun k _ ↦
        ((tendsto_pi_nhds.1 ((tendsto_pi_nhds.1 hx_tendsto) i)) k).const_mul (A i k)
          |>.sub tendsto_const_nhds
    have heq := tendsto_nhds_unique hlim_lhs hlim_rhs
    have hconst_sum : ∑ k : Fin n, yLim i k = (n : ℝ) * yLim i j := by
      calc ∑ k : Fin n, yLim i k = ∑ _k : Fin n, yLim i j :=
              Finset.sum_congr rfl fun k _ ↦ hy_row_eq i k j
        _ = (n : ℝ) * yLim i j := by simp [nsmul_eq_mul]
    have hrhs_sum : ∑ k : Fin n, (A i k * xStar k - bPart i k) = (A *ᵥ xStar - b) i := by
      rw [Finset.sum_sub_distrib, hb i]; simp [Matrix.mulVec, dotProduct, Pi.sub_apply]
    linarith
  have hxStar_ls : IsLeastSquaresVector A b xStar := by
    rw [lemma1_isLeastSquaresVector_iff_normal_eq]
    ext j
    by_cases hm0 : m = 0
    · subst hm0; simp [Matrix.mulVec, dotProduct]
    · have hm : 0 < m := Nat.pos_of_ne_zero hm0
      have hsum_col : (Aᵀ *ᵥ (A *ᵥ xStar - b)) j = 0 := by
        calc
          (Aᵀ *ᵥ (A *ᵥ xStar - b)) j
            = ∑ i : Fin m, A i j * ((n : ℝ) * yLim i j) := by
                simp only [Matrix.mulVec_transpose, Matrix.vecMul, dotProduct]
                refine Finset.sum_congr rfl fun i _ ↦ ?_
                rw [hyLim_eq i j]
                ring
          _ = (n : ℝ) * ∑ i : Fin m, A i j * yLim i j := by
                rw [Finset.mul_sum]
                exact Finset.sum_congr rfl fun i _ ↦ by ring
          _ = (n : ℝ) * ∑ i : Fin m, ((G_c j).lapMatrix ℝ *ᵥ fun r ↦ zLim r j) i := by
                refine congrArg ((n : ℝ) * ·) (Finset.sum_congr rfl fun i _ ↦ ?_)
                rw [SimpleGraph.lapMatrix_mulVec_apply']
                exact sub_eq_zero.1 (hker_row3 i j)
          _ = 0 := by rw [sum_lapMatrix_mulVec_eq_zero, mul_zero]
      exact hsum_col
  have hdecay_x :
      ∃ K α' : ℝ, 0 < K ∧ 0 < α' ∧
        ∀ t : ℝ, 0 ≤ t →
          ‖x t - (fun _ j ↦ xStar j)‖ ≤
            K * Real.exp (-α' * t) * ‖homogState (x 0) (y 0) (z 0)‖ ∧
          ∀ i : Fin m, ∀ j : Fin n,
            |x t i j - xStar j| ≤
              K * Real.exp (-α' * t) * ‖homogState (x 0) (y 0) (z 0)‖ := by
    let C : ℝ := 1 + ‖LinearMap.toContinuousLinearMap P.mulVecLin‖
    have hC_pos : 0 < C := by
      have : 0 ≤ ‖LinearMap.toContinuousLinearMap P.mulVecLin‖ := norm_nonneg _
      linarith
    have hnorm_le : ‖U 0 - uStar‖ ≤ C * ‖U 0‖ := by
      calc ‖U 0 - uStar‖ ≤ ‖U 0‖ + ‖P *ᵥ U 0‖ := norm_sub_le (U 0) (P *ᵥ U 0)
        _ ≤ ‖U 0‖ + ‖LinearMap.toContinuousLinearMap P.mulVecLin‖ * ‖U 0‖ := by
              gcongr
              exact ContinuousLinearMap.le_opNorm
                (LinearMap.toContinuousLinearMap P.mulVecLin) (U 0)
        _ = C * ‖U 0‖ := by simp [C]; ring
    refine ⟨K₀ * C, α, mul_pos hK₀ hC_pos, hα, fun t ht ↦ ?_⟩
    have hentry (i : Fin m) (j : Fin n) :
        |x t i j - xStar j| ≤ K₀ * C * Real.exp (-α * t) * ‖U 0‖ := by
      have hcoord : (U t - uStar) (Sum.inl (i, j)) = x t i j - xStar j := by
        simp [U, homogState_inl, xLim, hxLim_eq i j]
      have hcomp : |x t i j - xStar j| ≤ ‖U t - uStar‖ := by
        rw [← hcoord, ← Real.norm_eq_abs]
        exact norm_le_pi_norm (U t - uStar) (Sum.inl (i, j))
      calc |x t i j - xStar j| ≤ ‖U t - uStar‖ := hcomp
        _ ≤ K₀ * Real.exp (-α * t) * ‖U 0 - uStar‖ := hU_decay t ht
        _ ≤ K₀ * Real.exp (-α * t) * (C * ‖U 0‖) := by gcongr
        _ = K₀ * C * Real.exp (-α * t) * ‖U 0‖ := by ring
    refine ⟨?_, hentry⟩
    rw [pi_norm_le_iff_of_nonneg (by positivity)]
    intro i
    rw [pi_norm_le_iff_of_nonneg (by positivity)]
    intro j
    simpa [Real.norm_eq_abs] using hentry i j
  have hexact : A *ᵥ xStar = b ↔ Tendsto y atTop (𝓝 0) := by
    constructor
    · intro hAx
      have hy0 : yLim = 0 := by
        ext i j
        have hpos : 0 < n := by simpa using Fintype.card_pos_iff.mpr (hAssump.1 i).nonempty
        have hn : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hpos.ne'
        have hmul : (n : ℝ) * yLim i j = 0 := by rw [hyLim_eq i j, hAx, sub_self, Pi.zero_apply]
        exact (mul_eq_zero.1 hmul).resolve_left hn
      simpa [hy0] using hy_tendsto
    · intro hy0
      have hyLim0 : yLim = 0 := tendsto_nhds_unique hy_tendsto hy0
      ext i
      have hpos : 0 < n := by simpa using Fintype.card_pos_iff.mpr (hAssump.1 i).nonempty
      have h := (hyLim_eq i ⟨0, hpos⟩).symm
      rw [hyLim0, Pi.zero_apply, Pi.zero_apply, mul_zero] at h
      exact sub_eq_zero.1 h
  exact ⟨xStar, hxStar_ls, hx_tendsto, hdecay_x, hexact⟩

end Convergence

end

end Papers.arxiv_2105_09298

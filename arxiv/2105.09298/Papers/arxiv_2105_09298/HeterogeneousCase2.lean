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

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.Analysis.Normed.Group.Constructions

/-!
# Heterogeneous Partition Case 2 Distributed Least-Squares Solver

Section IV.B (Case 2, `distributed_solver_TAC_v4.tex:524-605`) and Appendices D--E (`781-856`)
of Huang and Meng, *Distributed algorithms for the least square solution of linear equations*
(`arXiv:2105.09298`): row-then-column partition (`\eqref{a1}`--`\eqref{a2}`), distributed
algorithm (`\eqref{a5}`--`\eqref{a7}`), Lemma 3 (`lemma3_hetCase2_spectrum`), and Theorem 3
(`thm3_hetCase2_convergence`). Display `\eqref{a8}` (`distributed_solver_TAC_v4.tex:594`) prints
`Γ \hat{A}` in the `(3,2)` block; `hetCase2SystemMatrix` uses `Γ \hat{A}ᵀ` matching `\eqref{a7}`
and `\eqref{B1.3}`.
-/

namespace Papers.arxiv_2105_09298

public section

open Filter Matrix SimpleGraph
open scoped Kronecker Topology

/-! ### Heterogeneous Case 2 Block Partition Assembly (`\eqref{a1}`--`\eqref{a2}`) -/

section Partition
variable {m n c : ℕ} {c_sub m_blk : Fin c → ℕ} {n_sub : ∀ i : Fin c, Fin (c_sub i) → ℕ}
section ColSelectSec
variable (colEquiv : ∀ i : Fin c, (Σ j : Fin (c_sub i), Fin (n_sub i j)) ≃ Fin n)

/-- Column-block row-selection matrix `E_{ij} ∈ ℝ^{n_{ij} × n}` for cluster `i`, agent `j`. -/
def hetCase2ColSelect (i : Fin c) (j : Fin (c_sub i)) : Matrix (Fin (n_sub i j)) (Fin n) ℝ :=
  rowSelectMatrix fun s ↦ colEquiv i ⟨j, s⟩

theorem hetCase2ColSelect_def (i : Fin c) (j : Fin (c_sub i)) :
    hetCase2ColSelect colEquiv i j = rowSelectMatrix fun s ↦ colEquiv i ⟨j, s⟩ := by rfl
@[simp] theorem hetCase2ColSelect_apply (i : Fin c) (j : Fin (c_sub i)) (s : Fin (n_sub i j))
    (k : Fin n) : hetCase2ColSelect colEquiv i j s k = if colEquiv i ⟨j, s⟩ = k then 1 else 0 := by
  rw [hetCase2ColSelect_def, rowSelectMatrix_apply]
@[simp] theorem hetCase2ColSelect_mulVec_apply (i : Fin c) (j : Fin (c_sub i)) (v : Fin n → ℝ)
    (s : Fin (n_sub i j)) : (hetCase2ColSelect colEquiv i j *ᵥ v) s = v (colEquiv i ⟨j, s⟩) := by
  rw [hetCase2ColSelect_def, rowSelectMatrix_mulVec_apply]
end ColSelectSec
section MatrixDefs
variable (A_blk : ∀ i : Fin c, ∀ j : Fin (c_sub i), Matrix (Fin (m_blk i)) (Fin (n_sub i j)) ℝ)
  (rowEquiv : (Σ i : Fin c, Fin (m_blk i)) ≃ Fin m)
  (colEquiv : ∀ i : Fin c, (Σ j : Fin (c_sub i), Fin (n_sub i j)) ≃ Fin n)

/-- Cluster row-block matrix `A_i = [A_{i1}, …, A_{i c_i}] ∈ ℝ^{m_i × n}`. -/
def hetCase2ClusterA
    (colEquiv : ∀ i : Fin c, (Σ j : Fin (c_sub i), Fin (n_sub i j)) ≃ Fin n) (i : Fin c) :
    Matrix (Fin (m_blk i)) (Fin n) ℝ :=
  Matrix.of fun r s ↦ A_blk i ((colEquiv i).symm s).1 r ((colEquiv i).symm s).2

theorem hetCase2ClusterA_def
    (colEquiv : ∀ i : Fin c, (Σ j : Fin (c_sub i), Fin (n_sub i j)) ≃ Fin n) (i : Fin c) :
    hetCase2ClusterA A_blk colEquiv i =
      Matrix.of fun r s ↦ A_blk i ((colEquiv i).symm s).1 r ((colEquiv i).symm s).2 := by rfl
@[simp, grind =] theorem hetCase2ClusterA_apply
    (colEquiv : ∀ i : Fin c, (Σ j : Fin (c_sub i), Fin (n_sub i j)) ≃ Fin n)
    (i : Fin c) (r : Fin (m_blk i)) (s : Fin n) : hetCase2ClusterA A_blk colEquiv i r s =
    A_blk i ((colEquiv i).symm s).1 r ((colEquiv i).symm s).2 := by rfl

/-- Global coefficient matrix `A = col(A₁, …, A_c) ∈ ℝ^{m × n}`. -/
def hetCase2GlobalA : Matrix (Fin m) (Fin n) ℝ :=
  Matrix.of fun p s ↦ hetCase2ClusterA A_blk colEquiv (rowEquiv.symm p).1 (rowEquiv.symm p).2 s
theorem hetCase2GlobalA_def : hetCase2GlobalA A_blk rowEquiv colEquiv = Matrix.of fun p s ↦
    hetCase2ClusterA A_blk colEquiv (rowEquiv.symm p).1 (rowEquiv.symm p).2 s := by rfl
@[simp, grind =] theorem hetCase2GlobalA_apply (p : Fin m) (s : Fin n) :
    hetCase2GlobalA A_blk rowEquiv colEquiv p s =
      hetCase2ClusterA A_blk colEquiv (rowEquiv.symm p).1 (rowEquiv.symm p).2 s := by rfl
end MatrixDefs
section BDefs
variable (b_blk : ∀ i : Fin c, Fin (c_sub i) → Fin (m_blk i) → ℝ)

/-- Cluster right-hand side vector `b_i = ∑_j b_{ij} ∈ ℝ^{m_i}`. -/
def hetCase2ClusterB (i : Fin c) : Fin (m_blk i) → ℝ := ∑ j : Fin (c_sub i), b_blk i j
theorem hetCase2ClusterB_def (i : Fin c) :
    hetCase2ClusterB b_blk i = ∑ j : Fin (c_sub i), b_blk i j := by rfl
@[simp, grind =] theorem hetCase2ClusterB_apply (i : Fin c) (r : Fin (m_blk i)) :
    hetCase2ClusterB b_blk i r = ∑ j : Fin (c_sub i), b_blk i j r := by simp [hetCase2ClusterB_def]

/-- Global right-hand side vector `b = col(b₁, …, b_c) ∈ ℝ^m`. -/
def hetCase2GlobalB (rowEquiv : (Σ i : Fin c, Fin (m_blk i)) ≃ Fin m) : Fin m → ℝ :=
  fun p ↦ hetCase2ClusterB b_blk (rowEquiv.symm p).1 (rowEquiv.symm p).2
theorem hetCase2GlobalB_def (rowEquiv : (Σ i : Fin c, Fin (m_blk i)) ≃ Fin m) :
    hetCase2GlobalB b_blk rowEquiv =
      fun p ↦ hetCase2ClusterB b_blk (rowEquiv.symm p).1 (rowEquiv.symm p).2 := by rfl
@[simp, grind =] theorem hetCase2GlobalB_apply (rowEquiv : (Σ i : Fin c, Fin (m_blk i)) ≃ Fin m)
    (p : Fin m) : hetCase2GlobalB b_blk rowEquiv p =
    hetCase2ClusterB b_blk (rowEquiv.symm p).1 (rowEquiv.symm p).2 := by rfl
end BDefs
section BarAndGlobal
variable
  (A_blk : ∀ i : Fin c, ∀ j : Fin (c_sub i), Matrix (Fin (m_blk i)) (Fin (n_sub i j)) ℝ)
  (colEquiv : ∀ i : Fin c, (Σ j : Fin (c_sub i), Fin (n_sub i j)) ≃ Fin n)

/-- Block-diagonal cluster matrix `\bar{A}_i = diag(A_{i1}, …, A_{i c_i})`. -/
def hetCase2BarA (i : Fin c) : Matrix (Fin (c_sub i) × Fin (m_blk i)) (Fin n) ℝ :=
  Matrix.of fun ⟨j, r⟩ s ↦ (A_blk i j * hetCase2ColSelect colEquiv i j) r s
theorem hetCase2BarA_def (i : Fin c) : hetCase2BarA A_blk colEquiv i =
    Matrix.of fun ⟨j, r⟩ s ↦ (A_blk i j * hetCase2ColSelect colEquiv i j) r s := by rfl
@[simp] theorem hetCase2BarA_apply (i : Fin c) (j : Fin (c_sub i)) (r : Fin (m_blk i))
    (s : Fin n) : hetCase2BarA A_blk colEquiv i (j, r) s =
    (A_blk i j * hetCase2ColSelect colEquiv i j) r s := by rfl

theorem hetCase2ClusterA_mulVec (i : Fin c) (v : Fin n → ℝ) :
    hetCase2ClusterA A_blk colEquiv i *ᵥ v =
      ∑ j : Fin (c_sub i), A_blk i j *ᵥ (hetCase2ColSelect colEquiv i j *ᵥ v) := by
  ext r; rw [Matrix.mulVec, dotProduct, Finset.sum_apply]
  rw [show (∑ s : Fin n, hetCase2ClusterA A_blk colEquiv i r s * v s) =
      ∑ p : (Σ j : Fin (c_sub i), Fin (n_sub i j)), A_blk i p.1 r p.2 * v (colEquiv i p) from
    Fintype.sum_equiv (colEquiv i).symm _ _ fun s ↦ by simp, Fintype.sum_sigma]
  exact Finset.sum_congr rfl fun j _ ↦ by simp [Matrix.mulVec, dotProduct]

private lemma hetCase2GlobalA_mulVec_apply (rowEquiv : (Σ i : Fin c, Fin (m_blk i)) ≃ Fin m)
    (v : Fin n → ℝ) (p : Fin m) : (hetCase2GlobalA A_blk rowEquiv colEquiv *ᵥ v) p =
    (hetCase2ClusterA A_blk colEquiv (rowEquiv.symm p).1 *ᵥ v) (rowEquiv.symm p).2 := by
  simp [Matrix.mulVec, dotProduct]

theorem hetCase2GlobalA_mulVec_eq_globalB_iff
    (b_blk : ∀ i : Fin c, Fin (c_sub i) → Fin (m_blk i) → ℝ)
    (rowEquiv : (Σ i : Fin c, Fin (m_blk i)) ≃ Fin m)
    (colEquiv : ∀ i : Fin c, (Σ j : Fin (c_sub i), Fin (n_sub i j)) ≃ Fin n) (x : Fin n → ℝ) :
    hetCase2GlobalA A_blk rowEquiv colEquiv *ᵥ x = hetCase2GlobalB b_blk rowEquiv ↔
      ∀ i : Fin c, hetCase2ClusterA A_blk colEquiv i *ᵥ x = hetCase2ClusterB b_blk i := by
  refine ⟨fun h i ↦ ?_, fun h ↦ ?_⟩
  · ext r; have hr := congrFun h (rowEquiv ⟨i, r⟩)
    rwa [hetCase2GlobalA_mulVec_apply, hetCase2GlobalB_apply, Equiv.symm_apply_apply] at hr
  · ext p; rw [hetCase2GlobalA_mulVec_apply, hetCase2GlobalB_apply, h (rowEquiv.symm p).1]
theorem hetCase2GlobalA_transpose_mulVec_sub
    (b_blk : ∀ i : Fin c, Fin (c_sub i) → Fin (m_blk i) → ℝ)
    (rowEquiv : (Σ i : Fin c, Fin (m_blk i)) ≃ Fin m)
    (colEquiv : ∀ i : Fin c, (Σ j : Fin (c_sub i), Fin (n_sub i j)) ≃ Fin n) (x : Fin n → ℝ) :
    (hetCase2GlobalA A_blk rowEquiv colEquiv)ᵀ *ᵥ
        (hetCase2GlobalA A_blk rowEquiv colEquiv *ᵥ x - hetCase2GlobalB b_blk rowEquiv) =
      ∑ i : Fin c, (hetCase2ClusterA A_blk colEquiv i)ᵀ *ᵥ
        (hetCase2ClusterA A_blk colEquiv i *ᵥ x - hetCase2ClusterB b_blk i) := by
  ext s; rw [Matrix.mulVec, dotProduct, Finset.sum_apply]
  rw [show (∑ p : Fin m, (hetCase2GlobalA A_blk rowEquiv colEquiv)ᵀ s p *
        (hetCase2GlobalA A_blk rowEquiv colEquiv *ᵥ x - hetCase2GlobalB b_blk rowEquiv) p) =
      ∑ q : (Σ i : Fin c, Fin (m_blk i)), hetCase2ClusterA A_blk colEquiv q.1 q.2 s *
        (hetCase2ClusterA A_blk colEquiv q.1 *ᵥ x - hetCase2ClusterB b_blk q.1) q.2 from
    Fintype.sum_equiv rowEquiv.symm _ _ fun p ↦ by simp [hetCase2GlobalA_mulVec_apply],
    Fintype.sum_sigma]
  exact Finset.sum_congr rfl fun i _ ↦ by simp [Matrix.mulVec, dotProduct]
@[simp] theorem hetCase2BarA_mulVec_apply (i : Fin c) (v : Fin n → ℝ) (j : Fin (c_sub i))
    (r : Fin (m_blk i)) : (hetCase2BarA A_blk colEquiv i *ᵥ v) (j, r) =
    (A_blk i j *ᵥ (hetCase2ColSelect colEquiv i j *ᵥ v)) r := by
  rw [Matrix.mulVec_mulVec]; simp only [Matrix.mulVec, dotProduct, hetCase2BarA_apply]
theorem hetCase2BarA_transpose_mulVec (i : Fin c) (w : Fin (c_sub i) × Fin (m_blk i) → ℝ) :
    (hetCase2BarA A_blk colEquiv i)ᵀ *ᵥ w = ∑ j : Fin (c_sub i),
      (hetCase2ColSelect colEquiv i j)ᵀ *ᵥ ((A_blk i j)ᵀ *ᵥ fun r ↦ w (j, r)) := by
  ext s; rw [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Finset.sum_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_; rw [Matrix.mulVec_mulVec, ← Matrix.transpose_mul]
  simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, hetCase2BarA_apply]
theorem hetCase2BarA_transpose_mulVec_apply (i : Fin c)
    (w : Fin (c_sub i) × Fin (m_blk i) → ℝ) (s : Fin n) :
    ((hetCase2BarA A_blk colEquiv i)ᵀ *ᵥ w) s =
      ((A_blk i ((colEquiv i).symm s).1)ᵀ *ᵥ fun r ↦ w (((colEquiv i).symm s).1, r))
        ((colEquiv i).symm s).2 := by
  rw [hetCase2BarA_transpose_mulVec, Finset.sum_apply]
  exact sum_transpose_rowSelectMatrix_mulVec (colEquiv i)
    (fun j ↦ (A_blk i j)ᵀ *ᵥ fun r ↦ w (j, r)) s
private lemma hetCase2BarA_transpose_mulVec_colEquiv (i : Fin c)
    (w : Fin (c_sub i) × Fin (m_blk i) → ℝ) (j : Fin (c_sub i)) (p : Fin (n_sub i j)) :
    ((hetCase2BarA A_blk colEquiv i)ᵀ *ᵥ w) (colEquiv i ⟨j, p⟩) =
      ((A_blk i j)ᵀ *ᵥ fun r ↦ w (j, r)) p := by
  rw [hetCase2BarA_transpose_mulVec_apply]
  have h : (colEquiv i).symm (colEquiv i ⟨j, p⟩) = ⟨j, p⟩ := (colEquiv i).symm_apply_apply ⟨j, p⟩
  generalize (colEquiv i).symm (colEquiv i ⟨j, p⟩) = q at h ⊢; subst h; rfl
theorem hetCase2BarA_transpose_mulVec_const (i : Fin c) (u : Fin (m_blk i) → ℝ) :
    (hetCase2BarA A_blk colEquiv i)ᵀ *ᵥ (fun p : Fin (c_sub i) × Fin (m_blk i) ↦ u p.2) =
      (hetCase2ClusterA A_blk colEquiv i)ᵀ *ᵥ u := by
  ext s; rw [hetCase2BarA_transpose_mulVec_apply]; simp [Matrix.mulVec, dotProduct]
end BarAndGlobal
end Partition

/-! ### Distributed Algorithm (`\eqref{a5}`) and Compact Representation (`\eqref{a7}`) -/
section Algorithm
variable {c n : ℕ} {c_sub m_blk : Fin c → ℕ} {n_sub : ∀ i : Fin c, Fin (c_sub i) → ℕ}
section ClusterVec
variable (colEquiv : ∀ i : Fin c, (Σ j : Fin (c_sub i), Fin (n_sub i j)) ≃ Fin n)
  (v : ∀ i : Fin c, ∀ j : Fin (c_sub i), Fin (n_sub i j) → ℝ)

/-- Stacked cluster vector `\bar{v}_i = col(v_{i1}, …, v_{i c_i}) ∈ ℝ^n`. -/
def hetCase2ClusterVec (i : Fin c) : Fin n → ℝ :=
  fun s ↦ v i ((colEquiv i).symm s).1 ((colEquiv i).symm s).2
theorem hetCase2ClusterVec_def (i : Fin c) : hetCase2ClusterVec colEquiv v i =
    fun s ↦ v i ((colEquiv i).symm s).1 ((colEquiv i).symm s).2 := by rfl
@[simp] theorem hetCase2ClusterVec_apply (i : Fin c) (s : Fin n) :
    hetCase2ClusterVec colEquiv v i s =
      v i ((colEquiv i).symm s).1 ((colEquiv i).symm s).2 := by rfl
theorem hetCase2ClusterVec_colEquiv (i : Fin c) (j : Fin (c_sub i)) (p : Fin (n_sub i j)) :
    hetCase2ClusterVec colEquiv v i (colEquiv i ⟨j, p⟩) = v i j p := by
  rw [hetCase2ClusterVec_apply]
  have h : (colEquiv i).symm (colEquiv i ⟨j, p⟩) = ⟨j, p⟩ := (colEquiv i).symm_apply_apply ⟨j, p⟩
  generalize (colEquiv i).symm (colEquiv i ⟨j, p⟩) = q at h ⊢; subst h; rfl
@[simp] theorem hetCase2ColSelect_mulVec_clusterVec (i : Fin c) (j : Fin (c_sub i)) :
    hetCase2ColSelect colEquiv i j *ᵥ hetCase2ClusterVec colEquiv v i = v i j := by
  ext s; rw [hetCase2ColSelect_mulVec_apply, hetCase2ClusterVec_colEquiv]
end ClusterVec

/-- Outer-layer Kronecker Laplacian `\hat{L}_{\mathbb{G}} = L_{\mathbb{G}} \otimes I_n`. -/
def hetCase2HatLG (c n : ℕ) (G_outer : SimpleGraph (Fin c)) [DecidableRel G_outer.Adj] :
    Matrix (Fin c × Fin n) (Fin c × Fin n) ℝ :=
  G_outer.lapMatrix ℝ ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℝ)
theorem hetCase2HatLG_def (c n : ℕ) (G_outer : SimpleGraph (Fin c)) [DecidableRel G_outer.Adj] :
    hetCase2HatLG c n G_outer = G_outer.lapMatrix ℝ ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℝ) := by rfl

/-- Inner-layer block-diagonal Laplacian `\hat{L} = diag(\bar{L}_{\mathbb{G}_1}, …)`. -/
def hetCase2HatL (c_sub m_blk : Fin c → ℕ)
    (G_inner : ∀ i : Fin c, SimpleGraph (Fin (c_sub i))) [∀ i, DecidableRel (G_inner i).Adj] :
    Matrix (Σ i : Fin c, Fin (c_sub i) × Fin (m_blk i))
      (Σ i : Fin c, Fin (c_sub i) × Fin (m_blk i)) ℝ :=
  Matrix.blockDiagonal' fun i ↦
    (G_inner i).lapMatrix ℝ ⊗ₖ (1 : Matrix (Fin (m_blk i)) (Fin (m_blk i)) ℝ)
theorem hetCase2HatL_def (c_sub m_blk : Fin c → ℕ)
    (G_inner : ∀ i : Fin c, SimpleGraph (Fin (c_sub i))) [∀ i, DecidableRel (G_inner i).Adj] :
    hetCase2HatL c_sub m_blk G_inner = Matrix.blockDiagonal' fun i ↦
      (G_inner i).lapMatrix ℝ ⊗ₖ (1 : Matrix (Fin (m_blk i)) (Fin (m_blk i)) ℝ) := by rfl

/-- Cluster-size weight matrix `Γ = diag(c₁ I_n, …, c_c I_n)`. -/
def hetCase2Gamma (n : ℕ) (c_sub : Fin c → ℕ) : Matrix (Fin c × Fin n) (Fin c × Fin n) ℝ :=
  Matrix.diagonal fun ⟨i, _⟩ ↦ (c_sub i : ℝ)
theorem hetCase2Gamma_def (n : ℕ) (c_sub : Fin c → ℕ) :
    hetCase2Gamma n c_sub = Matrix.diagonal fun ⟨i, _⟩ ↦ (c_sub i : ℝ) := by rfl

/-- Auxiliary weight matrix `Ξ = diag(c₁ I_{c₁ m₁}, …, c_c I_{c_c m_c})` (Appendix D). -/
def hetCase2Xi (c_sub m_blk : Fin c → ℕ) :
    Matrix (Σ i : Fin c, Fin (c_sub i) × Fin (m_blk i))
      (Σ i : Fin c, Fin (c_sub i) × Fin (m_blk i)) ℝ :=
  Matrix.diagonal fun ⟨i, _⟩ ↦ (c_sub i : ℝ)
theorem hetCase2Xi_def (c_sub m_blk : Fin c → ℕ) :
    hetCase2Xi c_sub m_blk = Matrix.diagonal fun ⟨i, _⟩ ↦ (c_sub i : ℝ) := by rfl
section CompactMatDefs
variable (colEquiv : ∀ i : Fin c, (Σ j : Fin (c_sub i), Fin (n_sub i j)) ≃ Fin n)
  (A_blk : ∀ i : Fin c, ∀ j : Fin (c_sub i), Matrix (Fin (m_blk i)) (Fin (n_sub i j)) ℝ)

/-- Block-diagonal stacked matrix `\hat{A} = diag(\bar{A}_1, …, \bar{A}_c)`. -/
def hetCase2HatA : Matrix (Σ i : Fin c, Fin (c_sub i) × Fin (m_blk i)) (Fin c × Fin n) ℝ :=
  Matrix.of fun ⟨i, j, r⟩ ⟨i', s⟩ ↦ if i = i' then hetCase2BarA A_blk colEquiv i (j, r) s else 0
theorem hetCase2HatA_def : hetCase2HatA colEquiv A_blk = Matrix.of fun ⟨i, j, r⟩ ⟨i', s⟩ ↦
    if i = i' then hetCase2BarA A_blk colEquiv i (j, r) s else 0 := by rfl
@[simp] theorem hetCase2HatA_apply (i : Fin c) (j : Fin (c_sub i)) (r : Fin (m_blk i))
    (i' : Fin c) (s : Fin n) : hetCase2HatA colEquiv A_blk ⟨i, j, r⟩ (i', s) =
    if i = i' then hetCase2BarA A_blk colEquiv i (j, r) s else 0 := by rfl

/-- Compact system matrix for `\eqref{a7}` (using consistent `(3,2)` block `Γ \hat{A}ᵀ`). -/
def hetCase2SystemMatrix (G_outer : SimpleGraph (Fin c)) [DecidableRel G_outer.Adj]
    (G_inner : ∀ i : Fin c, SimpleGraph (Fin (c_sub i))) [∀ i, DecidableRel (G_inner i).Adj] :
    Matrix
      ((Fin c × Fin n) ⊕ ((Σ i : Fin c, Fin (c_sub i) × Fin (m_blk i)) ⊕ (Fin c × Fin n)))
      ((Fin c × Fin n) ⊕ ((Σ i : Fin c, Fin (c_sub i) × Fin (m_blk i)) ⊕ (Fin c × Fin n)))
      ℝ :=
  weightedBlockStabilizerMatrix (hetCase2HatLG c n G_outer)
    (hetCase2HatL c_sub m_blk G_inner) (hetCase2HatA colEquiv A_blk)ᵀ (hetCase2Gamma n c_sub)
theorem hetCase2SystemMatrix_def (G_outer : SimpleGraph (Fin c)) [DecidableRel G_outer.Adj]
    (G_inner : ∀ i : Fin c, SimpleGraph (Fin (c_sub i))) [∀ i, DecidableRel (G_inner i).Adj] :
    hetCase2SystemMatrix colEquiv A_blk G_outer G_inner =
      weightedBlockStabilizerMatrix (hetCase2HatLG c n G_outer)
        (hetCase2HatL c_sub m_blk G_inner) (hetCase2HatA colEquiv A_blk)ᵀ
        (hetCase2Gamma n c_sub) := by rfl
end CompactMatDefs
section OutputAndState
variable
  (A_blk : ∀ i : Fin c, ∀ j : Fin (c_sub i), Matrix (Fin (m_blk i)) (Fin (n_sub i j)) ℝ)
  (b_blk : ∀ i : Fin c, Fin (c_sub i) → Fin (m_blk i) → ℝ)
  (x : ℝ → ∀ i : Fin c, ∀ j : Fin (c_sub i), Fin (n_sub i j) → ℝ)
  (ξ : ℝ → ∀ i : Fin c, Fin (c_sub i) → Fin (m_blk i) → ℝ)

/-- Agent output `y_{ij}(t) = \xi_{ij}(t) + A_{ij} x_{ij}(t) - b_{ij}` in `\eqref{a5}`. -/
def hetCase2Output (t : ℝ) (i : Fin c) (j : Fin (c_sub i)) : Fin (m_blk i) → ℝ :=
  ξ t i j + A_blk i j *ᵥ x t i j - b_blk i j
theorem hetCase2Output_def (t : ℝ) (i : Fin c) (j : Fin (c_sub i)) :
    hetCase2Output A_blk b_blk x ξ t i j = ξ t i j + A_blk i j *ᵥ x t i j - b_blk i j := by rfl
@[simp, grind =] theorem hetCase2Output_apply (t : ℝ) (i : Fin c) (j : Fin (c_sub i))
    (r : Fin (m_blk i)) :
    hetCase2Output A_blk b_blk x ξ t i j r =
      ξ t i j r + (A_blk i j *ᵥ x t i j) r - b_blk i j r := by simp [hetCase2Output_def]

/-- Stacked global output trajectory `\hat{y}(t) = col(\bar{y}_1(t), …, \bar{y}_c(t))`. -/
def hetCase2HatY (t : ℝ) : (Σ i : Fin c, Fin (c_sub i) × Fin (m_blk i)) → ℝ :=
  fun ⟨i, j, r⟩ ↦ hetCase2Output A_blk b_blk x ξ t i j r
theorem hetCase2HatY_def (t : ℝ) : hetCase2HatY A_blk b_blk x ξ t =
    fun ⟨i, j, r⟩ ↦ hetCase2Output A_blk b_blk x ξ t i j r := by rfl
@[simp, grind =] theorem hetCase2HatY_apply (t : ℝ) (i : Fin c) (j : Fin (c_sub i))
    (r : Fin (m_blk i)) :
    hetCase2HatY A_blk b_blk x ξ t ⟨i, j, r⟩ = hetCase2Output A_blk b_blk x ξ t i j r := by rfl
end OutputAndState
section SolAndState
variable (colEquiv : ∀ i : Fin c, (Σ j : Fin (c_sub i), Fin (n_sub i j)) ≃ Fin n)
  (A_blk : ∀ i : Fin c, ∀ j : Fin (c_sub i), Matrix (Fin (m_blk i)) (Fin (n_sub i j)) ℝ)
  (b_blk : ∀ i : Fin c, Fin (c_sub i) → Fin (m_blk i) → ℝ)
  (G_outer : SimpleGraph (Fin c)) [DecidableRel G_outer.Adj]
  (G_inner : ∀ i : Fin c, SimpleGraph (Fin (c_sub i))) [∀ i, DecidableRel (G_inner i).Adj]
  (x : ℝ → ∀ i : Fin c, ∀ j : Fin (c_sub i), Fin (n_sub i j) → ℝ)
  (ξ : ℝ → ∀ i : Fin c, Fin (c_sub i) → Fin (m_blk i) → ℝ)
  (z : ℝ → ∀ i : Fin c, ∀ j : Fin (c_sub i), Fin (n_sub i j) → ℝ)

/-- Solution predicate for the heterogeneous Case 2 distributed algorithm `\eqref{a5}`. -/
def IsHetCase2Sol : Prop :=
  let y := hetCase2Output A_blk b_blk x ξ
  let xBar := fun t ↦ hetCase2ClusterVec colEquiv (x t)
  let zBar := fun t ↦ hetCase2ClusterVec colEquiv (z t)
  let E := hetCase2ColSelect colEquiv
  ∀ (t : ℝ) (i : Fin c) (j : Fin (c_sub i)),
    HasDerivAt (fun s ↦ x s i j)
      (-((c_sub i : ℝ) • ((A_blk i j)ᵀ *ᵥ y t i j) -
          ∑ k ∈ G_outer.neighborFinset i, (z t i j - E i j *ᵥ zBar t k)) -
        ∑ k ∈ G_outer.neighborFinset i, (x t i j - E i j *ᵥ xBar t k)) t ∧
    HasDerivAt (fun s ↦ ξ s i j)
      (-(∑ k ∈ (G_inner i).neighborFinset j, (y t i j - y t i k))) t ∧
    HasDerivAt (fun s ↦ z s i j)
      ((c_sub i : ℝ) • ((A_blk i j)ᵀ *ᵥ y t i j) -
        ∑ k ∈ G_outer.neighborFinset i, (z t i j - E i j *ᵥ zBar t k)) t
theorem isHetCase2Sol_def : IsHetCase2Sol colEquiv A_blk b_blk G_outer G_inner x ξ z =
    (∀ (t : ℝ) (i : Fin c) (j : Fin (c_sub i)),
      HasDerivAt (fun s ↦ x s i j)
        (-((c_sub i : ℝ) • ((A_blk i j)ᵀ *ᵥ hetCase2Output A_blk b_blk x ξ t i j) -
            ∑ k ∈ G_outer.neighborFinset i, (z t i j -
              hetCase2ColSelect colEquiv i j *ᵥ hetCase2ClusterVec colEquiv (z t) k)) -
          ∑ k ∈ G_outer.neighborFinset i, (x t i j -
            hetCase2ColSelect colEquiv i j *ᵥ hetCase2ClusterVec colEquiv (x t) k)) t ∧
      HasDerivAt (fun s ↦ ξ s i j) (-(∑ k ∈ (G_inner i).neighborFinset j,
        (hetCase2Output A_blk b_blk x ξ t i j - hetCase2Output A_blk b_blk x ξ t i k))) t ∧
      HasDerivAt (fun s ↦ z s i j)
        ((c_sub i : ℝ) • ((A_blk i j)ᵀ *ᵥ hetCase2Output A_blk b_blk x ξ t i j) -
          ∑ k ∈ G_outer.neighborFinset i, (z t i j -
            hetCase2ColSelect colEquiv i j *ᵥ hetCase2ClusterVec colEquiv (z t) k)) t) := by rfl

/-- Characterization of `IsHetCase2Sol`. -/
@[simp, grind =]
theorem isHetCase2Sol_iff : IsHetCase2Sol colEquiv A_blk b_blk G_outer G_inner x ξ z ↔
    ∀ (t : ℝ) (i : Fin c) (j : Fin (c_sub i)),
      HasDerivAt (fun s ↦ x s i j)
        (-((c_sub i : ℝ) • ((A_blk i j)ᵀ *ᵥ hetCase2Output A_blk b_blk x ξ t i j) -
            ∑ k ∈ G_outer.neighborFinset i, (z t i j -
              hetCase2ColSelect colEquiv i j *ᵥ hetCase2ClusterVec colEquiv (z t) k)) -
          ∑ k ∈ G_outer.neighborFinset i, (x t i j -
            hetCase2ColSelect colEquiv i j *ᵥ hetCase2ClusterVec colEquiv (x t) k)) t ∧
      HasDerivAt (fun s ↦ ξ s i j) (-(∑ k ∈ (G_inner i).neighborFinset j,
        (hetCase2Output A_blk b_blk x ξ t i j - hetCase2Output A_blk b_blk x ξ t i k))) t ∧
      HasDerivAt (fun s ↦ z s i j)
        ((c_sub i : ℝ) • ((A_blk i j)ᵀ *ᵥ hetCase2Output A_blk b_blk x ξ t i j) -
          ∑ k ∈ G_outer.neighborFinset i, (z t i j -
            hetCase2ColSelect colEquiv i j *ᵥ hetCase2ClusterVec colEquiv (z t) k)) t := by rfl

/-- Combined compact state vector `(\hat{x}(t), \hat{y}(t), \hat{z}(t))` for `\eqref{a7}`. -/
def hetCase2State (t : ℝ) :
    (Fin c × Fin n) ⊕ ((Σ i : Fin c, Fin (c_sub i) × Fin (m_blk i)) ⊕ (Fin c × Fin n)) → ℝ
  | Sum.inl ⟨i, s⟩ => hetCase2ClusterVec colEquiv (x t) i s
  | Sum.inr (Sum.inl q) => hetCase2HatY A_blk b_blk x ξ t q
  | Sum.inr (Sum.inr ⟨i, s⟩) => hetCase2ClusterVec colEquiv (z t) i s
@[simp, grind =] theorem hetCase2State_apply_inl (t : ℝ) (i : Fin c) (s : Fin n) :
    hetCase2State colEquiv A_blk b_blk x ξ z t (Sum.inl (i, s)) =
      hetCase2ClusterVec colEquiv (x t) i s := by rfl
@[simp, grind =] theorem hetCase2State_apply_inr_inl (t : ℝ)
    (q : Σ i : Fin c, Fin (c_sub i) × Fin (m_blk i)) :
    hetCase2State colEquiv A_blk b_blk x ξ z t (Sum.inr (Sum.inl q)) =
      hetCase2HatY A_blk b_blk x ξ t q := by rfl
@[simp, grind =] theorem hetCase2State_apply_inr_inr (t : ℝ) (i : Fin c) (s : Fin n) :
    hetCase2State colEquiv A_blk b_blk x ξ z t (Sum.inr (Sum.inr (i, s))) =
      hetCase2ClusterVec colEquiv (z t) i s := by rfl
end SolAndState
end Algorithm

/-! ### Compact Matrix Actions, Equivalence (`\eqref{a5}` ↔ `\eqref{a7}`), and Existence -/
section CompactEquivalence
variable {c n : ℕ} {c_sub m_blk : Fin c → ℕ} {n_sub : ∀ i : Fin c, Fin (c_sub i) → ℕ}
private lemma hetCase2HatLG_mulVec_apply (G_outer : SimpleGraph (Fin c)) [DecidableRel G_outer.Adj]
    (v : Fin c × Fin n → ℝ) (i : Fin c) (s : Fin n) : (hetCase2HatLG c n G_outer *ᵥ v) (i, s) =
    ∑ k ∈ G_outer.neighborFinset i, (v (i, s) - v (k, s)) := by
  rw [hetCase2HatLG_def, kronecker_lapMatrix_one_mulVec_apply]
  simpa [Matrix.mulVec, dotProduct] using
    SimpleGraph.lapMatrix_mulVec_apply' G_outer i (fun k ↦ v (k, s))
private lemma hetCase2HatL_mulVec_apply (G_inner : ∀ i : Fin c, SimpleGraph (Fin (c_sub i)))
    [∀ i, DecidableRel (G_inner i).Adj] (w : (Σ i : Fin c, Fin (c_sub i) × Fin (m_blk i)) → ℝ)
    (i : Fin c) (j : Fin (c_sub i)) (r : Fin (m_blk i)) :
    (hetCase2HatL c_sub m_blk G_inner *ᵥ w) ⟨i, j, r⟩ =
      ∑ k ∈ (G_inner i).neighborFinset j, (w ⟨i, j, r⟩ - w ⟨i, k, r⟩) := by
  rw [show (hetCase2HatL c_sub m_blk G_inner *ᵥ w) ⟨i, j, r⟩ =
      (((G_inner i).lapMatrix ℝ ⊗ₖ (1 : Matrix (Fin (m_blk i)) (Fin (m_blk i)) ℝ)) *ᵥ
        fun p ↦ w ⟨i, p⟩) (j, r) by
    rw [hetCase2HatL_def, Matrix.mulVec, dotProduct, Fintype.sum_sigma, Finset.sum_eq_single i]
    · simp [Matrix.blockDiagonal'_apply, Matrix.mulVec, dotProduct]
    · exact fun i' _ hi' ↦ Finset.sum_eq_zero fun _ _ ↦ by
        simp [Matrix.blockDiagonal'_apply, Ne.symm hi']
    · simp, kronecker_lapMatrix_one_mulVec_apply]
  simpa [Matrix.mulVec, dotProduct] using
    SimpleGraph.lapMatrix_mulVec_apply' (G_inner i) j (fun k ↦ w ⟨i, k, r⟩)
private lemma hetCase2Gamma_mulVec_apply (v : Fin c × Fin n → ℝ) (i : Fin c) (s : Fin n) :
    (hetCase2Gamma n c_sub *ᵥ v) (i, s) = (c_sub i : ℝ) * v (i, s) := by
  simp [hetCase2Gamma_def, Matrix.mulVec_diagonal]
private lemma hetCase2HatA_mulVec_apply
    (colEquiv : ∀ i : Fin c, (Σ j : Fin (c_sub i), Fin (n_sub i j)) ≃ Fin n)
    (A_blk : ∀ i : Fin c, ∀ j : Fin (c_sub i), Matrix (Fin (m_blk i)) (Fin (n_sub i j)) ℝ)
    (v : Fin c × Fin n → ℝ) (i : Fin c) (j : Fin (c_sub i)) (r : Fin (m_blk i)) :
    (hetCase2HatA colEquiv A_blk *ᵥ v) ⟨i, j, r⟩ =
      (hetCase2BarA A_blk colEquiv i *ᵥ (fun s ↦ v (i, s))) (j, r) := by
  rw [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Finset.sum_eq_single i]
  · simp [Matrix.mulVec, dotProduct]
  · exact fun i' _ hi' ↦ Finset.sum_eq_zero fun _ _ ↦ by simp [Ne.symm hi']
  · simp
private lemma hetCase2HatA_transpose_mulVec_apply
    (colEquiv : ∀ i : Fin c, (Σ j : Fin (c_sub i), Fin (n_sub i j)) ≃ Fin n)
    (A_blk : ∀ i : Fin c, ∀ j : Fin (c_sub i), Matrix (Fin (m_blk i)) (Fin (n_sub i j)) ℝ)
    (w : (Σ i : Fin c, Fin (c_sub i) × Fin (m_blk i)) → ℝ) (i : Fin c) (s : Fin n) :
    ((hetCase2HatA colEquiv A_blk)ᵀ *ᵥ w) (i, s) =
      ((hetCase2BarA A_blk colEquiv i)ᵀ *ᵥ (fun p ↦ w ⟨i, p⟩)) s := by
  rw [Matrix.mulVec, dotProduct, Fintype.sum_sigma, Finset.sum_eq_single i]
  · simp [Matrix.mulVec, dotProduct, Fintype.sum_prod_type]
  · exact fun i' _ hi' ↦ Finset.sum_eq_zero fun ⟨_, _⟩ _ ↦ by simp [hi']
  · simp
section BlockActions
variable (colEquiv : ∀ i : Fin c, (Σ j : Fin (c_sub i), Fin (n_sub i j)) ≃ Fin n)
  (A_blk : ∀ i : Fin c, ∀ j : Fin (c_sub i), Matrix (Fin (m_blk i)) (Fin (n_sub i j)) ℝ)
  (b_blk : ∀ i : Fin c, Fin (c_sub i) → Fin (m_blk i) → ℝ)
  (G_outer : SimpleGraph (Fin c)) [DecidableRel G_outer.Adj]
  (G_inner : ∀ i : Fin c, SimpleGraph (Fin (c_sub i))) [∀ i, DecidableRel (G_inner i).Adj]
  (x : ℝ → ∀ i : Fin c, ∀ j : Fin (c_sub i), Fin (n_sub i j) → ℝ)
  (ξ : ℝ → ∀ i : Fin c, Fin (c_sub i) → Fin (m_blk i) → ℝ)
  (z : ℝ → ∀ i : Fin c, ∀ j : Fin (c_sub i), Fin (n_sub i j) → ℝ)
private lemma hetCase2SystemMatrix_mulVec_inl (t : ℝ) (i : Fin c) (j : Fin (c_sub i))
    (p : Fin (n_sub i j)) :
    (hetCase2SystemMatrix colEquiv A_blk G_outer G_inner *ᵥ
        hetCase2State colEquiv A_blk b_blk x ξ z t) (Sum.inl (i, colEquiv i ⟨j, p⟩)) =
      (-((c_sub i : ℝ) • ((A_blk i j)ᵀ *ᵥ hetCase2Output A_blk b_blk x ξ t i j) -
          ∑ k ∈ G_outer.neighborFinset i, (z t i j -
            hetCase2ColSelect colEquiv i j *ᵥ hetCase2ClusterVec colEquiv (z t) k)) -
        ∑ k ∈ G_outer.neighborFinset i, (x t i j -
          hetCase2ColSelect colEquiv i j *ᵥ hetCase2ClusterVec colEquiv (x t) k)) p := by
  rw [hetCase2SystemMatrix_def, weightedBlockStabilizerMatrix_mulVec_inl]
  simp only [Pi.add_apply, Pi.sub_apply, Matrix.neg_mulVec, Pi.neg_apply, ← Matrix.mulVec_mulVec]
  rw [hetCase2HatLG_mulVec_apply, hetCase2HatLG_mulVec_apply, hetCase2Gamma_mulVec_apply,
    hetCase2HatA_transpose_mulVec_apply, hetCase2BarA_transpose_mulVec_colEquiv]
  simp only [Function.comp_apply, hetCase2State_apply_inl, hetCase2State_apply_inr_inl,
    hetCase2State_apply_inr_inr, hetCase2HatY_apply]
  rw [hetCase2ClusterVec_colEquiv, hetCase2ClusterVec_colEquiv]
  simp only [hetCase2ClusterVec_apply, hetCase2ColSelect_mulVec_apply, Finset.sum_apply,
    Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring
private lemma hetCase2SystemMatrix_mulVec_inr_inr (t : ℝ) (i : Fin c) (j : Fin (c_sub i))
    (p : Fin (n_sub i j)) :
    (hetCase2SystemMatrix colEquiv A_blk G_outer G_inner *ᵥ
        hetCase2State colEquiv A_blk b_blk x ξ z t) (Sum.inr (Sum.inr (i, colEquiv i ⟨j, p⟩))) =
      ((c_sub i : ℝ) • ((A_blk i j)ᵀ *ᵥ hetCase2Output A_blk b_blk x ξ t i j) -
        ∑ k ∈ G_outer.neighborFinset i, (z t i j -
          hetCase2ColSelect colEquiv i j *ᵥ hetCase2ClusterVec colEquiv (z t) k)) p := by
  rw [hetCase2SystemMatrix_def, weightedBlockStabilizerMatrix_mulVec_inr_inr]
  simp only [Pi.sub_apply, ← Matrix.mulVec_mulVec]
  rw [hetCase2HatLG_mulVec_apply, hetCase2Gamma_mulVec_apply,
    hetCase2HatA_transpose_mulVec_apply, hetCase2BarA_transpose_mulVec_colEquiv]
  simp only [Function.comp_apply, hetCase2State_apply_inr_inl, hetCase2State_apply_inr_inr,
    hetCase2HatY_apply]
  rw [hetCase2ClusterVec_colEquiv]
  simp only [hetCase2ClusterVec_apply, hetCase2ColSelect_mulVec_apply, Finset.sum_apply,
    Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
private lemma hetCase2SystemMatrix_mulVec_inr_inl (t : ℝ) (i : Fin c) (j : Fin (c_sub i))
    (r : Fin (m_blk i)) :
    (hetCase2SystemMatrix colEquiv A_blk G_outer G_inner *ᵥ
        hetCase2State colEquiv A_blk b_blk x ξ z t) (Sum.inr (Sum.inl ⟨i, j, r⟩)) =
      -(∑ k ∈ (G_inner i).neighborFinset j,
          (hetCase2Output A_blk b_blk x ξ t i j r - hetCase2Output A_blk b_blk x ξ t i k r)) +
        (A_blk i j *ᵥ fun p ↦
          (hetCase2SystemMatrix colEquiv A_blk G_outer G_inner *ᵥ
            hetCase2State colEquiv A_blk b_blk x ξ z t) (Sum.inl (i, colEquiv i ⟨j, p⟩))) r := by
  let Q := hetCase2SystemMatrix colEquiv A_blk G_outer G_inner
  let u := hetCase2State colEquiv A_blk b_blk x ξ z t
  let L₁ := hetCase2HatLG c n G_outer; let L₂ := hetCase2HatL c_sub m_blk G_inner
  let Y := (hetCase2HatA colEquiv A_blk)ᵀ; let Γ := hetCase2Gamma n c_sub
  have hrow1 : (-L₁ *ᵥ (u ∘ Sum.inl) - (Γ * Y) *ᵥ (u ∘ Sum.inr ∘ Sum.inl) +
      L₁ *ᵥ (u ∘ Sum.inr ∘ Sum.inr)) = fun q ↦ (Q *ᵥ u) (Sum.inl q) :=
    funext fun q ↦ (weightedBlockStabilizerMatrix_mulVec_inl L₁ L₂ Y Γ u q).symm
  have hrow2 : (Q *ᵥ u) (Sum.inr (Sum.inl ⟨i, j, r⟩)) =
      (-(L₂ *ᵥ (u ∘ Sum.inr ∘ Sum.inl)) + Yᵀ *ᵥ (-L₁ *ᵥ (u ∘ Sum.inl) -
        (Γ * Y) *ᵥ (u ∘ Sum.inr ∘ Sum.inl) + L₁ *ᵥ (u ∘ Sum.inr ∘ Sum.inr))) ⟨i, j, r⟩ := by
    dsimp only [Q, L₁, L₂, Y, Γ]
    rw [hetCase2SystemMatrix_def, weightedBlockStabilizerMatrix_mulVec_inr_inl]
    rw [show -(Yᵀ * L₁) *ᵥ (u ∘ Sum.inl) - (Yᵀ * (Γ * Y) + L₂) *ᵥ (u ∘ Sum.inr ∘ Sum.inl) +
        (Yᵀ * L₁) *ᵥ (u ∘ Sum.inr ∘ Sum.inr) = -(L₂ *ᵥ (u ∘ Sum.inr ∘ Sum.inl)) +
          Yᵀ *ᵥ (-L₁ *ᵥ (u ∘ Sum.inl) - (Γ * Y) *ᵥ (u ∘ Sum.inr ∘ Sum.inl) +
            L₁ *ᵥ (u ∘ Sum.inr ∘ Sum.inr)) by
      ext q; simp only [Matrix.neg_mulVec, Matrix.add_mulVec, Matrix.mulVec_add,
        Matrix.mulVec_sub, Matrix.mulVec_neg, Matrix.mulVec_mulVec, Pi.add_apply, Pi.sub_apply,
        Pi.neg_apply]; ring]
  rw [hrow2, hrow1]; simp only [Pi.add_apply, Pi.neg_apply, Y, Matrix.transpose_transpose]
  rw [hetCase2HatL_mulVec_apply, hetCase2HatA_mulVec_apply, hetCase2BarA_mulVec_apply,
    show hetCase2ColSelect colEquiv i j *ᵥ (fun s ↦ (Q *ᵥ u) (Sum.inl (i, s))) =
      fun p ↦ (Q *ᵥ u) (Sum.inl (i, colEquiv i ⟨j, p⟩)) from
    funext fun p ↦ hetCase2ColSelect_mulVec_apply colEquiv i j _ p]; rfl

/-- Equivalence between the agentwise Case 2 algorithm `\eqref{a5}` and the compact linear ODE
`d/dt state(t) = hetCase2SystemMatrix *ᵥ state(t)` (`\eqref{a7}`). -/
theorem isHetCase2Sol_iff_compactODE :
    IsHetCase2Sol colEquiv A_blk b_blk G_outer G_inner x ξ z ↔
      ∀ t : ℝ, HasDerivAt (hetCase2State colEquiv A_blk b_blk x ξ z)
        (hetCase2SystemMatrix colEquiv A_blk G_outer G_inner *ᵥ
          hetCase2State colEquiv A_blk b_blk x ξ z t) t := by
  let Q := hetCase2SystemMatrix colEquiv A_blk G_outer G_inner
  let st := hetCase2State colEquiv A_blk b_blk x ξ z
  refine ⟨fun hsol t ↦ hasDerivAt_pi.2 fun q ↦ ?_, fun hode t i j ↦ ?_⟩
  · rcases q with ⟨i, s⟩ | (⟨i, j, r⟩ | ⟨i, s⟩)
    · obtain ⟨j, p, hjp⟩ : ∃ j p, colEquiv i ⟨j, p⟩ = s :=
        ⟨((colEquiv i).symm s).1, ((colEquiv i).symm s).2, (colEquiv i).apply_symm_apply s⟩
      subst hjp; simp only [hetCase2State_apply_inl, hetCase2ClusterVec_colEquiv]
      rw [hetCase2SystemMatrix_mulVec_inl]; exact (hasDerivAt_pi.1 (hsol t i j).1) p
    · have hAx1 : HasDerivAt (fun τ ↦ A_blk i j *ᵥ x τ i j)
          (A_blk i j *ᵥ fun p ↦ (Q *ᵥ st t) (Sum.inl (i, colEquiv i ⟨j, p⟩))) t :=
        ((LinearMap.toContinuousLinearMap (A_blk i j).mulVecLin).hasFDerivAt.comp_hasDerivAt
          t (hsol t i j).1).congr_deriv <| congrArg (A_blk i j *ᵥ ·) <| funext fun p ↦
            (hetCase2SystemMatrix_mulVec_inl colEquiv A_blk b_blk G_outer G_inner x ξ z t i j
              p).symm
      rw [show (fun τ ↦ st τ (Sum.inr (Sum.inl ⟨i, j, r⟩))) =
          fun τ ↦ ξ τ i j r + (A_blk i j *ᵥ x τ i j) r - b_blk i j r from by ext τ; simp [st],
        hetCase2SystemMatrix_mulVec_inr_inl]
      refine ((((hasDerivAt_pi.1 (hsol t i j).2.1) r).add ((hasDerivAt_pi.1 hAx1) r)).sub_const
        (b_blk i j r)).congr_deriv ?_
      simp only [Pi.neg_apply, Finset.sum_apply, Pi.sub_apply]; ring
    · obtain ⟨j, p, hjp⟩ : ∃ j p, colEquiv i ⟨j, p⟩ = s :=
        ⟨((colEquiv i).symm s).1, ((colEquiv i).symm s).2, (colEquiv i).apply_symm_apply s⟩
      subst hjp; simp only [hetCase2State_apply_inr_inr, hetCase2ClusterVec_colEquiv]
      rw [hetCase2SystemMatrix_mulVec_inr_inr]; exact (hasDerivAt_pi.1 (hsol t i j).2.2) p
  · have hcoord := hasDerivAt_pi.1 (hode t)
    have hx : HasDerivAt (fun τ ↦ x τ i j)
        (fun p ↦ (Q *ᵥ st t) (Sum.inl (i, colEquiv i ⟨j, p⟩))) t := hasDerivAt_pi.2 fun p ↦ by
      simpa only [hetCase2State_apply_inl, hetCase2ClusterVec_colEquiv] using
        hcoord (Sum.inl (i, colEquiv i ⟨j, p⟩))
    refine ⟨hx.congr_deriv (funext fun p ↦
      hetCase2SystemMatrix_mulVec_inl colEquiv A_blk b_blk G_outer G_inner x ξ z t i j p),
      hasDerivAt_pi.2 fun r ↦ ?_, hasDerivAt_pi.2 fun p ↦ ?_⟩
    · have hAx : HasDerivAt (fun τ ↦ (A_blk i j *ᵥ x τ i j) r)
          ((A_blk i j *ᵥ fun p ↦ (Q *ᵥ st t) (Sum.inl (i, colEquiv i ⟨j, p⟩))) r) t :=
        hasDerivAt_pi.1 ((LinearMap.toContinuousLinearMap
          (A_blk i j).mulVecLin).hasFDerivAt.comp_hasDerivAt t hx) r
      have hy := hcoord (Sum.inr (Sum.inl ⟨i, j, r⟩))
      rw [hetCase2SystemMatrix_mulVec_inr_inl] at hy
      rw [show (fun τ ↦ ξ τ i j r) = fun τ ↦ st τ (Sum.inr (Sum.inl ⟨i, j, r⟩)) -
          (A_blk i j *ᵥ x τ i j) r + b_blk i j r from funext fun τ ↦ by simp [st]; ring]
      refine ((hy.sub hAx).add_const (b_blk i j r)).congr_deriv ?_
      dsimp only [Q, st]; simp only [Pi.neg_apply, Finset.sum_apply, Pi.sub_apply]; ring
    · have h1 := hcoord (Sum.inr (Sum.inr (i, colEquiv i ⟨j, p⟩)))
      rw [hetCase2SystemMatrix_mulVec_inr_inr] at h1
      simpa only [hetCase2State_apply_inr_inr, hetCase2ClusterVec_colEquiv] using h1
end BlockActions

/-- Global existence of solutions to the heterogeneous Case 2 algorithm `\eqref{a5}` for any
initial condition `(x₀, ξ₀, z₀)`. -/
theorem exists_hetCase2Sol_of_init
    (colEquiv : ∀ i : Fin c, (Σ j : Fin (c_sub i), Fin (n_sub i j)) ≃ Fin n)
    (A_blk : ∀ i : Fin c, ∀ j : Fin (c_sub i), Matrix (Fin (m_blk i)) (Fin (n_sub i j)) ℝ)
    (b_blk : ∀ i : Fin c, Fin (c_sub i) → Fin (m_blk i) → ℝ)
    (G_outer : SimpleGraph (Fin c)) [DecidableRel G_outer.Adj]
    (G_inner : ∀ i : Fin c, SimpleGraph (Fin (c_sub i))) [∀ i, DecidableRel (G_inner i).Adj]
    (x₀ : ∀ i : Fin c, ∀ j : Fin (c_sub i), Fin (n_sub i j) → ℝ)
    (ξ₀ : ∀ i : Fin c, Fin (c_sub i) → Fin (m_blk i) → ℝ)
    (z₀ : ∀ i : Fin c, ∀ j : Fin (c_sub i), Fin (n_sub i j) → ℝ) :
    ∃ x ξ z, IsHetCase2Sol colEquiv A_blk b_blk G_outer G_inner x ξ z ∧
      x 0 = x₀ ∧ ξ 0 = ξ₀ ∧ z 0 = z₀ := by
  let Q := hetCase2SystemMatrix colEquiv A_blk G_outer G_inner
  let u₀ : (Fin c × Fin n) ⊕ ((Σ i : Fin c, Fin (c_sub i) × Fin (m_blk i)) ⊕ (Fin c × Fin n)) → ℝ
    | Sum.inl ⟨i, s⟩ => hetCase2ClusterVec colEquiv x₀ i s
    | Sum.inr (Sum.inl ⟨i, j, r⟩) => ξ₀ i j r + (A_blk i j *ᵥ x₀ i j) r - b_blk i j r
    | Sum.inr (Sum.inr ⟨i, s⟩) => hetCase2ClusterVec colEquiv z₀ i s
  let u : ℝ → _ := fun t ↦ NormedSpace.exp (t • Q) *ᵥ u₀
  let x : ℝ → ∀ i : Fin c, ∀ j : Fin (c_sub i), Fin (n_sub i j) → ℝ :=
    fun t i j p ↦ u t (Sum.inl (i, colEquiv i ⟨j, p⟩))
  let z : ℝ → ∀ i : Fin c, ∀ j : Fin (c_sub i), Fin (n_sub i j) → ℝ :=
    fun t i j p ↦ u t (Sum.inr (Sum.inr (i, colEquiv i ⟨j, p⟩)))
  let ξ : ℝ → ∀ i : Fin c, Fin (c_sub i) → Fin (m_blk i) → ℝ :=
    fun t i j r ↦ u t (Sum.inr (Sum.inl ⟨i, j, r⟩)) - (A_blk i j *ᵥ x t i j) r + b_blk i j r
  have hu_eq : hetCase2State colEquiv A_blk b_blk x ξ z = u := by
    ext t q; rcases q with ⟨i, s⟩ | (⟨i, j, r⟩ | ⟨i, s⟩)
    · simp only [hetCase2State_apply_inl, hetCase2ClusterVec_apply, x, Sigma.eta,
        Equiv.apply_symm_apply]
    · simp only [hetCase2State_apply_inr_inl, hetCase2HatY_apply, hetCase2Output_apply, ξ]; ring
    · simp only [hetCase2State_apply_inr_inr, hetCase2ClusterVec_apply, z, Sigma.eta,
        Equiv.apply_symm_apply]
  have hx0 : x 0 = x₀ := by
    ext i j p; dsimp only [x, u]; simp only [zero_smul, NormedSpace.exp_zero, one_mulVec, u₀]
    exact hetCase2ClusterVec_colEquiv colEquiv x₀ i j p
  refine ⟨x, ξ, z, ?_, hx0, ?_, ?_⟩
  · rw [isHetCase2Sol_iff_compactODE, hu_eq]; exact Matrix.hasDerivAt_exp_smul_mulVec Q u₀
  · ext i j r; dsimp only [ξ, u]
    simp only [zero_smul, NormedSpace.exp_zero, one_mulVec, u₀, hx0]; ring
  · ext i j p; dsimp only [z, u]; simp only [zero_smul, NormedSpace.exp_zero, one_mulVec, u₀]
    exact hetCase2ClusterVec_colEquiv colEquiv z₀ i j p
end CompactEquivalence

/-! ### Lemma 3 and Theorem 3: Spectral Stability and Convergence (`\eqref{a3}`--`\eqref{a4}`) -/
section ConvergenceAnalysis
variable {m n c : ℕ} {c_sub m_blk : Fin c → ℕ} {n_sub : ∀ i : Fin c, Fin (c_sub i) → ℕ}
private lemma hetCase2Xi_posDef : (hetCase2Xi c_sub m_blk).PosDef := by
  rw [hetCase2Xi_def]; exact Matrix.PosDef.diagonal fun ⟨_, j, _⟩ ↦ Nat.cast_pos.mpr j.pos
private lemma hetCase2Xi_mul_hetCase2HatL_posSemidef
    (G_inner : ∀ i : Fin c, SimpleGraph (Fin (c_sub i))) [∀ i, DecidableRel (G_inner i).Adj] :
    (hetCase2Xi c_sub m_blk * hetCase2HatL c_sub m_blk G_inner).PosSemidef := by
  rw [show hetCase2Xi c_sub m_blk * hetCase2HatL c_sub m_blk G_inner = Matrix.blockDiagonal'
      fun i ↦ (c_sub i : ℝ) •
        ((G_inner i).lapMatrix ℝ ⊗ₖ (1 : Matrix (Fin (m_blk i)) (Fin (m_blk i)) ℝ)) by
    ext ⟨i, _⟩ ⟨i', _⟩; rw [hetCase2Xi_def, hetCase2HatL_def, Matrix.diagonal_mul]
    by_cases h : i = i' <;> simp [Matrix.blockDiagonal'_apply, h]]
  exact blockDiagonal'_posSemidef fun i ↦
    (kronecker_lapMatrix_one_posSemidef (G_inner i)).smul (Nat.cast_nonneg (c_sub i))
private lemma hetCase2Gamma_mul_hetCase2HatA_transpose
    (colEquiv : ∀ i : Fin c, (Σ j : Fin (c_sub i), Fin (n_sub i j)) ≃ Fin n)
    (A_blk : ∀ i : Fin c, ∀ j : Fin (c_sub i), Matrix (Fin (m_blk i)) (Fin (n_sub i j)) ℝ) :
    (hetCase2Gamma n c_sub * (hetCase2HatA colEquiv A_blk)ᵀ)ᵀ =
      hetCase2Xi c_sub m_blk * ((hetCase2HatA colEquiv A_blk)ᵀ)ᵀ := by
  ext ⟨i, _, _⟩ ⟨i', _⟩
  rw [Matrix.transpose_apply, Matrix.transpose_transpose, hetCase2Gamma_def, hetCase2Xi_def,
    Matrix.diagonal_mul, Matrix.diagonal_mul]; by_cases h : i = i' <;> simp [h]

/-- **Lemma 3 (`distributed_solver_TAC_v4.tex:597-599`, Appendix D).** Every nonzero complex
eigenvalue of `hetCase2SystemMatrix` has strictly negative real part and `0` is non-defective. -/
theorem lemma3_hetCase2_spectrum
    (colEquiv : ∀ i : Fin c, (Σ j : Fin (c_sub i), Fin (n_sub i j)) ≃ Fin n)
    (A_blk : ∀ i : Fin c, ∀ j : Fin (c_sub i), Matrix (Fin (m_blk i)) (Fin (n_sub i j)) ℝ)
    (G_outer : SimpleGraph (Fin c)) [DecidableRel G_outer.Adj]
    (G_inner : ∀ i : Fin c, SimpleGraph (Fin (c_sub i))) [∀ i, DecidableRel (G_inner i).Adj] :
    (hetCase2SystemMatrix colEquiv A_blk G_outer G_inner).IsSemistableNondefectiveZero := by
  rw [hetCase2SystemMatrix_def]
  exact weightedBlockStabilizerMatrix_isSemistableNondefectiveZero
    (by rw [hetCase2HatLG_def]; exact kronecker_lapMatrix_one_posSemidef G_outer)
    hetCase2Xi_posDef (hetCase2Xi_mul_hetCase2HatL_posSemidef G_inner)
    (hetCase2Gamma_mul_hetCase2HatA_transpose colEquiv A_blk)
private lemma tendsto_finset_sum_nhds {ι β : Type*} [AddCommMonoid β] [TopologicalSpace β]
    [ContinuousAdd β] (s : Finset ι) {f : ι → ℝ → β} {a : ι → β}
    (hf : ∀ i ∈ s, Tendsto (f i) atTop (𝓝 (a i))) :
    Tendsto (fun t ↦ ∑ i ∈ s, f i t) atTop (𝓝 (∑ i ∈ s, a i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [tendsto_const_nhds]
  | insert i s hi ih => simpa [Finset.sum_insert hi] using
    (hf i (Finset.mem_insert_self i s)).add (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))
private lemma sum_xi_eq_zero_of_isHetCase2Sol
    {colEquiv : ∀ i : Fin c, (Σ j : Fin (c_sub i), Fin (n_sub i j)) ≃ Fin n}
    {A_blk : ∀ i : Fin c, ∀ j : Fin (c_sub i), Matrix (Fin (m_blk i)) (Fin (n_sub i j)) ℝ}
    {b_blk : ∀ i : Fin c, Fin (c_sub i) → Fin (m_blk i) → ℝ}
    {G_outer : SimpleGraph (Fin c)} [DecidableRel G_outer.Adj]
    {G_inner : ∀ i : Fin c, SimpleGraph (Fin (c_sub i))} [∀ i, DecidableRel (G_inner i).Adj]
    {x : ℝ → ∀ i : Fin c, ∀ j : Fin (c_sub i), Fin (n_sub i j) → ℝ}
    {ξ : ℝ → ∀ i : Fin c, Fin (c_sub i) → Fin (m_blk i) → ℝ}
    {z : ℝ → ∀ i : Fin c, ∀ j : Fin (c_sub i), Fin (n_sub i j) → ℝ}
    (hsol : IsHetCase2Sol colEquiv A_blk b_blk G_outer G_inner x ξ z)
    (hξ0 : ∀ i j, ξ 0 i j = 0) (i : Fin c) (t : ℝ) : ∑ j : Fin (c_sub i), ξ t i j = 0 := by
  ext r; rw [Finset.sum_apply, Pi.zero_apply]
  let f : ℝ → ℝ := fun τ ↦ ∑ j : Fin (c_sub i), ξ τ i j r
  have hf : ∀ τ : ℝ, HasDerivAt f 0 τ := fun τ ↦ by
    have hsum : HasDerivAt f (∑ j : Fin (c_sub i), -(∑ k ∈ (G_inner i).neighborFinset j,
        (hetCase2Output A_blk b_blk x ξ τ i j r - hetCase2Output A_blk b_blk x ξ τ i k r))) τ :=
      HasDerivAt.fun_sum fun j _ ↦ (hasDerivAt_pi.1 (hsol τ i j).2.1 r).congr_deriv <| by
        simp only [Pi.neg_apply, Finset.sum_apply, Pi.sub_apply]
    refine hsum.congr_deriv ?_; rw [Finset.sum_neg_distrib, neg_eq_zero]
    rw [show (∑ j : Fin (c_sub i), ∑ k ∈ (G_inner i).neighborFinset j,
          (hetCase2Output A_blk b_blk x ξ τ i j r - hetCase2Output A_blk b_blk x ξ τ i k r)) =
        ∑ j : Fin (c_sub i), ((G_inner i).lapMatrix ℝ *ᵥ
          fun u ↦ hetCase2Output A_blk b_blk x ξ τ i u r) j from
      Finset.sum_congr rfl fun j _ ↦ (SimpleGraph.lapMatrix_mulVec_apply' (G_inner i) j
        (fun u ↦ hetCase2Output A_blk b_blk x ξ τ i u r)).symm]
    exact sum_lapMatrix_mulVec_eq_zero (G_inner i) _
  change f t = 0
  rw [is_const_of_deriv_eq_zero (fun τ ↦ (hf τ).differentiableAt) (fun τ ↦ (hf τ).deriv) t 0]
  simp [f, hξ0]

/-- **Theorem 3 (`distributed_solver_TAC_v4.tex:602-604`, Appendix E).**
Under Assumption 2 (`HetAssumption2 G_outer G_inner`) and initial condition `ξ 0 i j = 0`, every
solution of `\eqref{a5}` converges exponentially to consensus `\bar{x}^*_1 = … = \bar{x}^*_c = x^*`
(`x_{ij}(t) → E_{ij} x^*`) where `x^*` is a least-squares solution of `A x = b`
(`\eqref{a3}`--`\eqref{a4}`), and `A x^* = b` holds if and only if `\hat{y}(t) → 0`. -/
theorem thm3_hetCase2_convergence (rowEquiv : (Σ i : Fin c, Fin (m_blk i)) ≃ Fin m)
    (colEquiv : ∀ i : Fin c, (Σ j : Fin (c_sub i), Fin (n_sub i j)) ≃ Fin n)
    (A_blk : ∀ i : Fin c, ∀ j : Fin (c_sub i), Matrix (Fin (m_blk i)) (Fin (n_sub i j)) ℝ)
    (b_blk : ∀ i : Fin c, Fin (c_sub i) → Fin (m_blk i) → ℝ)
    (G_outer : SimpleGraph (Fin c)) [DecidableRel G_outer.Adj]
    (G_inner : ∀ i : Fin c, SimpleGraph (Fin (c_sub i))) [∀ i, DecidableRel (G_inner i).Adj]
    (hAssump : HetAssumption2 G_outer G_inner)
    {x : ℝ → ∀ i : Fin c, ∀ j : Fin (c_sub i), Fin (n_sub i j) → ℝ}
    {ξ : ℝ → ∀ i : Fin c, Fin (c_sub i) → Fin (m_blk i) → ℝ}
    {z : ℝ → ∀ i : Fin c, ∀ j : Fin (c_sub i), Fin (n_sub i j) → ℝ}
    (hsol : IsHetCase2Sol colEquiv A_blk b_blk G_outer G_inner x ξ z)
    (hξ0 : ∀ i j, ξ 0 i j = 0) :
    ∃ xStar : Fin n → ℝ,
      IsLeastSquaresVector (hetCase2GlobalA A_blk rowEquiv colEquiv)
        (hetCase2GlobalB b_blk rowEquiv) xStar ∧
      (∃ K α : ℝ, 0 < K ∧ 0 < α ∧ ∀ t : ℝ, 0 ≤ t →
        (∀ i : Fin c, ‖hetCase2ClusterVec colEquiv (x t) i - xStar‖ ≤ K * Real.exp (-α * t)) ∧
        (∀ i : Fin c, ∀ j : Fin (c_sub i),
          ‖x t i j - hetCase2ColSelect colEquiv i j *ᵥ xStar‖ ≤ K * Real.exp (-α * t))) ∧
      (∀ i : Fin c, Tendsto (fun t ↦ hetCase2ClusterVec colEquiv (x t) i) atTop (𝓝 xStar)) ∧
      (∀ i : Fin c, ∀ j : Fin (c_sub i),
        Tendsto (fun t ↦ x t i j) atTop (𝓝 (hetCase2ColSelect colEquiv i j *ᵥ xStar))) ∧
      (hetCase2GlobalA A_blk rowEquiv colEquiv *ᵥ xStar = hetCase2GlobalB b_blk rowEquiv ↔
        Tendsto (hetCase2HatY A_blk b_blk x ξ) atTop (𝓝 0)) := by
  obtain ⟨hG_outer, hG_inner⟩ := hetAssumption2_iff.1 hAssump
  let Q := hetCase2SystemMatrix colEquiv A_blk G_outer G_inner
  let st := hetCase2State colEquiv A_blk b_blk x ξ z
  have hspec := lemma3_hetCase2_spectrum colEquiv A_blk G_outer G_inner
  have hode := (isHetCase2Sol_iff_compactODE colEquiv A_blk b_blk G_outer G_inner x ξ z).1 hsol
  obtain ⟨stStar, hker, ⟨K₀, α, hK₀, hα, hdecay⟩, htend⟩ := hspec.tendsto_atTop_ker hode
  let xHatStar : Fin c × Fin n → ℝ := stStar ∘ Sum.inl
  let yHatStar : (Σ i : Fin c, Fin (c_sub i) × Fin (m_blk i)) → ℝ := stStar ∘ Sum.inr ∘ Sum.inl
  let zHatStar : Fin c × Fin n → ℝ := stStar ∘ Sum.inr ∘ Sum.inr
  let L₁ := hetCase2HatLG c n G_outer; let L₂ := hetCase2HatL c_sub m_blk G_inner
  let Y := (hetCase2HatA colEquiv A_blk)ᵀ; let Γ := hetCase2Gamma n c_sub
  have hker1 : -L₁ *ᵥ xHatStar - (Γ * Y) *ᵥ yHatStar + L₁ *ᵥ zHatStar = 0 := by
    ext p; simpa [Q, L₁, Y, Γ, hetCase2SystemMatrix_def, weightedBlockStabilizerMatrix_mulVec_inl,
      xHatStar, yHatStar, zHatStar] using congrFun hker (Sum.inl p)
  have hker2 : -(Yᵀ * L₁) *ᵥ xHatStar - (Yᵀ * (Γ * Y) + L₂) *ᵥ yHatStar +
      (Yᵀ * L₁) *ᵥ zHatStar = 0 := by
    ext q; simpa [Q, L₁, L₂, Y, Γ, hetCase2SystemMatrix_def,
      weightedBlockStabilizerMatrix_mulVec_inr_inl, xHatStar, yHatStar, zHatStar] using
      congrFun hker (Sum.inr (Sum.inl q))
  have hker3 : (Γ * Y) *ᵥ yHatStar - L₁ *ᵥ zHatStar = 0 := by
    ext p; simpa [Q, L₁, Y, Γ, hetCase2SystemMatrix_def,
      weightedBlockStabilizerMatrix_mulVec_inr_inr, yHatStar, zHatStar] using
      congrFun hker (Sum.inr (Sum.inr p))
  have hL1x : L₁ *ᵥ xHatStar = 0 := by
    have hsum := congrArg₂ (· + ·) hker1 hker3; simp only [Matrix.neg_mulVec] at hsum
    exact neg_eq_zero.1 (by linear_combination hsum : -(L₁ *ᵥ xHatStar) = 0)
  have hL2y : L₂ *ᵥ yHatStar = 0 := by
    have hdiff := congrArg₂ (· - ·) hker2 (by rw [hker1, Matrix.mulVec_zero] :
      Yᵀ *ᵥ (-L₁ *ᵥ xHatStar - (Γ * Y) *ᵥ yHatStar + L₁ *ᵥ zHatStar) = 0)
    simp only [Matrix.neg_mulVec, Matrix.add_mulVec, Matrix.mulVec_add, Matrix.mulVec_sub,
      Matrix.mulVec_neg, Matrix.mulVec_mulVec, sub_zero] at hdiff
    exact neg_eq_zero.1 (by linear_combination hdiff : -(L₂ *ᵥ yHatStar) = 0)
  have hΓYy : (Γ * Y) *ᵥ yHatStar = L₁ *ᵥ zHatStar := sub_eq_zero.1 hker3
  have hx_const : ∀ i k : Fin c, ∀ s : Fin n, xHatStar (i, s) = xHatStar (k, s) :=
    (kronecker_lapMatrix_one_mulVec_eq_zero_iff hG_outer xHatStar).1 hL1x
  have : Nonempty (Fin c) := hG_outer.nonempty; let i₀ := Classical.arbitrary (Fin c)
  let xStar : Fin n → ℝ := fun s ↦ xHatStar (i₀, s)
  have htend_xHat : ∀ i : Fin c, Tendsto (fun t ↦ hetCase2ClusterVec colEquiv (x t) i)
      atTop (𝓝 xStar) := fun i ↦ tendsto_pi_nhds.2 fun s ↦ by
    have hc := (tendsto_pi_nhds.1 htend) (Sum.inl (i, s))
    rwa [show stStar (Sum.inl (i, s)) = xStar s from hx_const i i₀ s] at hc
  have htend_xij : ∀ i : Fin c, ∀ j : Fin (c_sub i),
      Tendsto (fun t ↦ x t i j) atTop (𝓝 (hetCase2ColSelect colEquiv i j *ᵥ xStar)) :=
    fun i j ↦ tendsto_pi_nhds.2 fun p ↦ by
      have hc := (tendsto_pi_nhds.1 htend) (Sum.inl (i, colEquiv i ⟨j, p⟩))
      rw [show stStar (Sum.inl (i, colEquiv i ⟨j, p⟩)) = xStar (colEquiv i ⟨j, p⟩) from
        hx_const i i₀ _, ← hetCase2ColSelect_mulVec_apply colEquiv i j xStar p] at hc
      simpa only [st, hetCase2State_apply_inl, hetCase2ClusterVec_colEquiv] using hc
  have htend_yHat : Tendsto (hetCase2HatY A_blk b_blk x ξ) atTop (𝓝 yHatStar) :=
    tendsto_pi_nhds.2 fun q ↦ (tendsto_pi_nhds.1 htend) (Sum.inr (Sum.inl q))
  have hy_const : ∀ i : Fin c, ∀ j k : Fin (c_sub i), ∀ r : Fin (m_blk i),
      yHatStar ⟨i, j, r⟩ = yHatStar ⟨i, k, r⟩ := fun i j k r ↦
    (kronecker_lapMatrix_one_mulVec_eq_zero_iff (hG_inner i) (fun p ↦ yHatStar ⟨i, p⟩)).1 (by
      ext ⟨u, v⟩; have hc := congrFun hL2y ⟨i, u, v⟩; rw [Pi.zero_apply] at hc
      dsimp only [L₂] at hc; rw [hetCase2HatL_mulVec_apply] at hc
      rw [kronecker_lapMatrix_one_mulVec_apply]
      have hl := SimpleGraph.lapMatrix_mulVec_apply' (G_inner i) u (fun k ↦ yHatStar ⟨i, k, v⟩)
      simp only [Matrix.mulVec, dotProduct] at hl; exact hl.trans hc) j k r
  have hy_sum : ∀ i : Fin c, (∑ j : Fin (c_sub i), fun r ↦ yHatStar ⟨i, j, r⟩) =
      hetCase2ClusterA A_blk colEquiv i *ᵥ xStar - hetCase2ClusterB b_blk i := fun i ↦ by
    have h_t : ∀ t : ℝ, (∑ j : Fin (c_sub i), hetCase2Output A_blk b_blk x ξ t i j) =
        (∑ j : Fin (c_sub i), A_blk i j *ᵥ x t i j) - hetCase2ClusterB b_blk i := fun t ↦ by
      have hxi0 := sum_xi_eq_zero_of_isHetCase2Sol hsol hξ0 i t
      simp [hetCase2Output_def, sub_eq_add_neg, Finset.sum_add_distrib, hxi0, hetCase2ClusterB_def]
    have ht1 : Tendsto (fun t ↦ ∑ j : Fin (c_sub i), hetCase2Output A_blk b_blk x ξ t i j)
        atTop (𝓝 (∑ j : Fin (c_sub i), fun r ↦ yHatStar ⟨i, j, r⟩)) :=
      tendsto_finset_sum_nhds Finset.univ fun j _ ↦ tendsto_pi_nhds.2 fun r ↦
        (tendsto_pi_nhds.1 htend_yHat) ⟨i, j, r⟩
    have ht2 : Tendsto (fun t ↦ (∑ j : Fin (c_sub i), A_blk i j *ᵥ x t i j) -
        hetCase2ClusterB b_blk i) atTop (𝓝 ((∑ j : Fin (c_sub i),
          A_blk i j *ᵥ (hetCase2ColSelect colEquiv i j *ᵥ xStar)) - hetCase2ClusterB b_blk i)) :=
      (tendsto_finset_sum_nhds Finset.univ fun j _ ↦
        ((LinearMap.toContinuousLinearMap (A_blk i j).mulVecLin).continuous.tendsto _).comp
          (htend_xij i j)).sub_const _
    rw [tendsto_nhds_unique ht1 (by simpa only [h_t] using ht2), hetCase2ClusterA_mulVec]
  have hy_formula : ∀ (i : Fin c) (j : Fin (c_sub i)),
      (c_sub i : ℝ) • (fun r ↦ yHatStar ⟨i, j, r⟩) =
        hetCase2ClusterA A_blk colEquiv i *ᵥ xStar - hetCase2ClusterB b_blk i := fun i j ↦ by
    rw [← show (∑ k : Fin (c_sub i), fun r ↦ yHatStar ⟨i, k, r⟩) =
        (c_sub i : ℝ) • (fun r ↦ yHatStar ⟨i, j, r⟩) by
      ext r; rw [Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
        Finset.sum_congr rfl fun k _ ↦ hy_const i k j r, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul], hy_sum i]
  have hls : IsLeastSquaresVector (hetCase2GlobalA A_blk rowEquiv colEquiv)
      (hetCase2GlobalB b_blk rowEquiv) xStar := by
    rw [lemma1_isLeastSquaresVector_iff_normal_eq, hetCase2GlobalA_transpose_mulVec_sub]
    ext s; rw [Finset.sum_apply, Pi.zero_apply]
    simp_rw [show ∀ i : Fin c, ((hetCase2ClusterA A_blk colEquiv i)ᵀ *ᵥ
        (hetCase2ClusterA A_blk colEquiv i *ᵥ xStar - hetCase2ClusterB b_blk i)) s =
        ((Γ * Y) *ᵥ yHatStar) (i, s) from fun i ↦ by
      have : Nonempty (Fin (c_sub i)) := (hG_inner i).nonempty
      let j₀ := Classical.arbitrary (Fin (c_sub i))
      rw [(hy_formula i j₀).symm, Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul,
        ← Matrix.mulVec_mulVec, hetCase2Gamma_mulVec_apply]
      congr 1; change ((hetCase2ClusterA A_blk colEquiv i)ᵀ *ᵥ fun r ↦ yHatStar ⟨i, j₀, r⟩) s =
        ((hetCase2HatA colEquiv A_blk)ᵀ *ᵥ yHatStar) (i, s)
      rw [hetCase2HatA_transpose_mulVec_apply,
        show (fun p : Fin (c_sub i) × Fin (m_blk i) ↦ yHatStar ⟨i, p⟩) =
          fun p ↦ (fun r ↦ yHatStar ⟨i, j₀, r⟩) p.2 from funext fun ⟨j, r⟩ ↦ hy_const i j j₀ r,
        hetCase2BarA_transpose_mulVec_const A_blk colEquiv i (fun r ↦ yHatStar ⟨i, j₀, r⟩)],
      hΓYy]
    exact sum_kronecker_lapMatrix_one_mulVec_eq_zero G_outer zHatStar s
  let K : ℝ := max (K₀ * ‖st 0 - stStar‖) 1
  have hK : 0 < K := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hexp : ∀ t : ℝ, 0 ≤ t →
      (∀ i : Fin c, ‖hetCase2ClusterVec colEquiv (x t) i - xStar‖ ≤ K * Real.exp (-α * t)) ∧
      (∀ i : Fin c, ∀ j : Fin (c_sub i),
        ‖x t i j - hetCase2ColSelect colEquiv i j *ᵥ xStar‖ ≤ K * Real.exp (-α * t)) :=
    fun t ht ↦ by
      have hbound : ‖st t - stStar‖ ≤ K * Real.exp (-α * t) := by
        have hdec := hdecay t ht
        rw [show K₀ * Real.exp (-α * t) * ‖st 0 - stStar‖ =
          (K₀ * ‖st 0 - stStar‖) * Real.exp (-α * t) by ring] at hdec
        exact hdec.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le)
      have hKexp : 0 ≤ K * Real.exp (-α * t) := mul_nonneg hK.le (Real.exp_pos _).le
      refine ⟨fun i ↦ (pi_norm_le_iff_of_nonneg hKexp).2 fun s ↦ ?_,
        fun i j ↦ (pi_norm_le_iff_of_nonneg hKexp).2 fun p ↦ ?_⟩
      · rw [Pi.sub_apply, ← show stStar (Sum.inl (i, s)) = xStar s from hx_const i i₀ s]
        exact (norm_le_pi_norm (st t - stStar) (Sum.inl (i, s))).trans hbound
      · rw [Pi.sub_apply, hetCase2ColSelect_mulVec_apply,
          ← show stStar (Sum.inl (i, colEquiv i ⟨j, p⟩)) = xStar (colEquiv i ⟨j, p⟩) from
            hx_const i i₀ _]
        simpa only [st, Pi.sub_apply, hetCase2State_apply_inl, hetCase2ClusterVec_colEquiv] using
          (norm_le_pi_norm (st t - stStar) (Sum.inl (i, colEquiv i ⟨j, p⟩))).trans hbound
  have hexact : hetCase2GlobalA A_blk rowEquiv colEquiv *ᵥ xStar = hetCase2GlobalB b_blk rowEquiv ↔
      Tendsto (hetCase2HatY A_blk b_blk x ξ) atTop (𝓝 0) := by
    refine ⟨fun hAx ↦ ?_, fun ht0 ↦ ?_⟩
    · have hcl := (hetCase2GlobalA_mulVec_eq_globalB_iff A_blk b_blk rowEquiv colEquiv xStar).1 hAx
      have hy0 : yHatStar = 0 := by
        ext ⟨i, j, r⟩; have hyf := congrFun (hy_formula i j) r
        rw [hcl i, sub_self, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hyf
        exact (mul_eq_zero.1 hyf).resolve_left (Nat.cast_ne_zero.mpr (Fin.pos j).ne')
      simpa [hy0] using htend_yHat
    · have hy0 : yHatStar = 0 := tendsto_nhds_unique htend_yHat ht0
      rw [hetCase2GlobalA_mulVec_eq_globalB_iff]; intro i
      have : Nonempty (Fin (c_sub i)) := (hG_inner i).nonempty
      let j₀ := Classical.arbitrary (Fin (c_sub i)); have hyf := hy_formula i j₀
      rw [show (fun r ↦ yHatStar ⟨i, j₀, r⟩) = 0 from funext fun r ↦ congrFun hy0 ⟨i, j₀, r⟩,
        smul_zero] at hyf; exact sub_eq_zero.1 hyf.symm
  exact ⟨xStar, hls, ⟨K, α, hK, hα, hexp⟩, htend_xHat, htend_xij, hexact⟩
end ConvergenceAnalysis
end
end Papers.arxiv_2105_09298

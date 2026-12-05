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
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Heterogeneous Partition Case 1: Distributed Least-Squares Solver (Theorem 2)

Formalization of Section IV.A (`distributed_solver_TAC_v4.tex:442-522`) and Appendix C
(`735-779`) of Huang and Meng, *Distributed algorithms for the least square solution of linear
equations* (`arXiv:2105.09298`).

## Formalization Notes

- `distributed_solver_TAC_v4.tex:504`: `\hat{L}_{\mathbb{G}} = L_{\mathbb{G}} \otimes I_n`
  should be `L_{\mathbb{G}} \otimes I_m` (`hetCase1HatLG`) since `\hat{y} \in \mathbb{R}^{cm}`.
- `distributed_solver_TAC_v4.tex:513-516` (`\eqref{b8}`): swaps `\hat{L}` and
  `\hat{L}_{\mathbb{G}}` relative to `\eqref{b7}` (`hetCase1SystemMatrix`).
- `distributed_solver_TAC_v4.tex:744, 746`: `A_i \tilde{y}_i^* = 0` and
  `(1_{c_i}^T \otimes I_{m_i})` stand for `A_i^T \tilde{y}_i^* = 0` and
  `(1_{c_i}^T \otimes I_{n_i})`.
-/

namespace Papers.arxiv_2105_09298

public section

open Filter Matrix SimpleGraph
open scoped Kronecker Topology

private lemma sigma_proj_eq {α : Type*} {β : α → Type*} {γ : Type*} (f : ∀ a, β a → γ)
    {p q : Σ a, β a} (h : p = q) : f p.1 p.2 = f q.1 q.2 := by subst h; rfl

/-! ### Block Partition Assembly (`\eqref{b1}`--`\eqref{b2}`) -/

section BlockPartition

variable {m n c : ℕ} {c_sub n_blk : Fin c → ℕ} {m_sub : ∀ i, Fin (c_sub i) → ℕ}
  (A_blk : ∀ i j, Matrix (Fin (m_sub i j)) (Fin (n_blk i)) ℝ)
  (b_blk : ∀ i j, Fin (m_sub i j) → ℝ)
  (colEquiv : (Σ i : Fin c, Fin (n_blk i)) ≃ Fin n)
  (rowEquiv : ∀ i : Fin c, (Σ j : Fin (c_sub i), Fin (m_sub i j)) ≃ Fin m)

/-- Cluster matrix `A_i = col(A_{i1}, ..., A_{i c_i}) ∈ ℝ^{m × n_i}`. -/
def hetCase1ClusterA (i : Fin c) : Matrix (Fin m) (Fin (n_blk i)) ℝ :=
  Matrix.of fun r col ↦ let p := (rowEquiv i).symm r; A_blk i p.1 p.2 col
/-- Definitional unfolding of `hetCase1ClusterA`. -/
theorem hetCase1ClusterA_def (i : Fin c) : hetCase1ClusterA A_blk rowEquiv i =
    Matrix.of fun r col ↦ let p := (rowEquiv i).symm r; A_blk i p.1 p.2 col := by rfl
/-- Entrywise evaluation of `hetCase1ClusterA`. -/
@[simp, grind =] theorem hetCase1ClusterA_apply (i : Fin c) (r : Fin m)
    (col : Fin (n_blk i)) : hetCase1ClusterA A_blk rowEquiv i r col =
      A_blk i ((rowEquiv i).symm r).1 ((rowEquiv i).symm r).2 col := by rfl

/-- Global matrix `A = [A_1, ..., A_c] ∈ ℝ^{m × n}`. -/
def hetCase1GlobalA : Matrix (Fin m) (Fin n) ℝ :=
  Matrix.of fun r col ↦ let p := colEquiv.symm col; hetCase1ClusterA A_blk rowEquiv p.1 r p.2
/-- Definitional unfolding of `hetCase1GlobalA`. -/
theorem hetCase1GlobalA_def : hetCase1GlobalA A_blk colEquiv rowEquiv = Matrix.of fun r col ↦
    let p := colEquiv.symm col; hetCase1ClusterA A_blk rowEquiv p.1 r p.2 := by rfl
/-- Entrywise evaluation of `hetCase1GlobalA`. -/
@[simp, grind =] theorem hetCase1GlobalA_apply (r : Fin m) (col : Fin n) :
    hetCase1GlobalA A_blk colEquiv rowEquiv r col =
      hetCase1ClusterA A_blk rowEquiv (colEquiv.symm col).1 r (colEquiv.symm col).2 := by rfl

/-- Cluster right-hand side `b_i = col(b_{i1}, ..., b_{i c_i}) ∈ ℝ^m`. -/
def hetCase1ClusterB (i : Fin c) : Fin m → ℝ :=
  fun r ↦ let p := (rowEquiv i).symm r; b_blk i p.1 p.2
/-- Definitional unfolding of `hetCase1ClusterB`. -/
theorem hetCase1ClusterB_def (i : Fin c) : hetCase1ClusterB b_blk rowEquiv i =
    fun r ↦ let p := (rowEquiv i).symm r; b_blk i p.1 p.2 := by rfl
/-- Entrywise evaluation of `hetCase1ClusterB`. -/
@[simp, grind =] theorem hetCase1ClusterB_apply (i : Fin c) (r : Fin m) :
    hetCase1ClusterB b_blk rowEquiv i r =
      b_blk i ((rowEquiv i).symm r).1 ((rowEquiv i).symm r).2 := by rfl

/-- Global right-hand side `b = ∑ i, b_i ∈ ℝ^m`. -/
def hetCase1GlobalB : Fin m → ℝ := ∑ i : Fin c, hetCase1ClusterB b_blk rowEquiv i
/-- Definitional unfolding of `hetCase1GlobalB`. -/
theorem hetCase1GlobalB_def :
    hetCase1GlobalB b_blk rowEquiv = ∑ i : Fin c, hetCase1ClusterB b_blk rowEquiv i := by rfl
/-- Entrywise evaluation of `hetCase1GlobalB`. -/
@[simp, grind =] theorem hetCase1GlobalB_apply (r : Fin m) :
    hetCase1GlobalB b_blk rowEquiv r = ∑ i : Fin c, hetCase1ClusterB b_blk rowEquiv i r := by
  simp [hetCase1GlobalB_def, Finset.sum_apply]

/-- Row-selection matrix `E_{ij} ∈ ℝ^{m_{ij} × m}` partitioning `I_m` for cluster `i`. -/
def hetCase1RowSelect (i : Fin c) (j : Fin (c_sub i)) : Matrix (Fin (m_sub i j)) (Fin m) ℝ :=
  rowSelectMatrix (fun r ↦ rowEquiv i ⟨j, r⟩)
/-- Definitional unfolding of `hetCase1RowSelect`. -/
theorem hetCase1RowSelect_def (i : Fin c) (j : Fin (c_sub i)) :
    hetCase1RowSelect rowEquiv i j = rowSelectMatrix (fun r ↦ rowEquiv i ⟨j, r⟩) := by rfl
/-- Entrywise evaluation of `hetCase1RowSelect`. -/
@[simp, grind =] theorem hetCase1RowSelect_apply (i : Fin c) (j : Fin (c_sub i))
    (s : Fin (m_sub i j)) (r : Fin m) :
    hetCase1RowSelect rowEquiv i j s r = if rowEquiv i ⟨j, s⟩ = r then 1 else 0 := by
  rw [hetCase1RowSelect_def, rowSelectMatrix_apply]
/-- Left-multiplying `v : Fin m → ℝ` by `E_{ij}` restricts along `rowEquiv i`. -/
@[simp] theorem hetCase1RowSelect_mulVec_apply (i : Fin c) (j : Fin (c_sub i)) (v : Fin m → ℝ)
    (s : Fin (m_sub i j)) : (hetCase1RowSelect rowEquiv i j *ᵥ v) s = v (rowEquiv i ⟨j, s⟩) := by
  rw [hetCase1RowSelect_def, rowSelectMatrix_mulVec_apply]

/-- Block-diagonal cluster matrix `\bar{A}_i = diag(A_{i1}, ..., A_{i c_i})`. -/
def hetCase1BarA (i : Fin c) : Matrix (Fin m) (Fin (c_sub i) × Fin (n_blk i)) ℝ := Matrix.of
  fun r jc ↦ let p := (rowEquiv i).symm r; if p.1 = jc.1 then A_blk i p.1 p.2 jc.2 else 0
/-- Definitional unfolding of `hetCase1BarA`. -/
theorem hetCase1BarA_def (i : Fin c) : hetCase1BarA A_blk rowEquiv i = Matrix.of fun r jc ↦
    let p := (rowEquiv i).symm r; if p.1 = jc.1 then A_blk i p.1 p.2 jc.2 else 0 := by rfl
/-- Entrywise evaluation of `hetCase1BarA`. -/
@[simp, grind =] theorem hetCase1BarA_apply (i : Fin c) (r : Fin m)
    (jc : Fin (c_sub i) × Fin (n_blk i)) : hetCase1BarA A_blk rowEquiv i r jc = if
      ((rowEquiv i).symm r).1 = jc.1 then A_blk i ((rowEquiv i).symm r).1
      ((rowEquiv i).symm r).2 jc.2 else 0 := by rfl

private lemma hetCase1GlobalA_mulVec (x : Fin n → ℝ) : hetCase1GlobalA A_blk colEquiv rowEquiv *ᵥ
    x = ∑ i : Fin c, hetCase1ClusterA A_blk rowEquiv i *ᵥ fun k ↦ x (colEquiv ⟨i, k⟩) := by
  ext r; rw [Matrix.mulVec, dotProduct, Finset.sum_apply, Fintype.sum_equiv colEquiv.symm _
    (fun p ↦ hetCase1ClusterA A_blk rowEquiv p.1 r p.2 * x (colEquiv p)) (fun _ ↦ by simp),
    Fintype.sum_sigma]; exact Finset.sum_congr rfl fun _ _ ↦ by simp [Matrix.mulVec, dotProduct]

private lemma hetCase1GlobalA_transpose_mulVec_eq_zero_iff (y : Fin m → ℝ) :
    (hetCase1GlobalA A_blk colEquiv rowEquiv)ᵀ *ᵥ y = 0 ↔
      ∀ i : Fin c, (hetCase1ClusterA A_blk rowEquiv i)ᵀ *ᵥ y = 0 := by
  refine ⟨fun hy i ↦ funext fun k ↦ ?_, fun hy ↦ funext fun c' ↦ ?_⟩
  · have hc := congrFun hy (colEquiv ⟨i, k⟩)
    simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, hetCase1GlobalA_apply,
      Pi.zero_apply] at hc ⊢
    rw [← hc]; exact Finset.sum_congr rfl fun r _ ↦ congrArg (· * y r)
      (sigma_proj_eq (fun i' k' ↦ hetCase1ClusterA A_blk rowEquiv i' r k')
        (colEquiv.symm_apply_apply ⟨i, k⟩)).symm
  · simpa [Matrix.mulVec, dotProduct] using
      congrFun (hy (colEquiv.symm c').1) (colEquiv.symm c').2

private lemma hetCase1BarA_mulVec_apply (i : Fin c) (w : Fin (c_sub i) × Fin (n_blk i) → ℝ)
    (r : Fin m) : (hetCase1BarA A_blk rowEquiv i *ᵥ w) r = (A_blk i ((rowEquiv i).symm r).1 *ᵥ
      fun k ↦ w (((rowEquiv i).symm r).1, k)) ((rowEquiv i).symm r).2 := by
  rw [Matrix.mulVec, dotProduct, Fintype.sum_prod_type]
  exact (Finset.sum_eq_single ((rowEquiv i).symm r).1 (fun _ _ h ↦ Finset.sum_eq_zero fun
    _ _ ↦ by simp [h.symm]) (by simp)).trans (by simp [Matrix.mulVec, dotProduct])

private lemma sum_hetCase1BarA_transpose_mulVec (i : Fin c) (v : Fin m → ℝ) (k : Fin (n_blk i)) :
    (∑ j : Fin (c_sub i), ((hetCase1BarA A_blk rowEquiv i)ᵀ *ᵥ v) (j, k)) =
      ((hetCase1ClusterA A_blk rowEquiv i)ᵀ *ᵥ v) k := by
  have h1 (j : Fin (c_sub i)) : ((hetCase1BarA A_blk rowEquiv i)ᵀ *ᵥ v) (j, k) =
      ∑ s : Fin (m_sub i j), A_blk i j s k * v (rowEquiv i ⟨j, s⟩) := by
    rw [Matrix.mulVec, dotProduct, Fintype.sum_equiv (rowEquiv i).symm _ (fun p ↦
      (if p.1 = j then A_blk i p.1 p.2 k else 0) * v (rowEquiv i p)) (fun _ ↦ by simp),
      Fintype.sum_sigma]
    exact (Finset.sum_eq_single j (fun _ _ h ↦ Finset.sum_eq_zero fun _ _ ↦ by simp [h])
      (by simp)).trans (by simp)
  simp_rw [h1]; symm; rw [Matrix.mulVec, dotProduct, Fintype.sum_equiv (rowEquiv i).symm _
    (fun p ↦ A_blk i p.1 p.2 k * v (rowEquiv i p)) (fun _ ↦ by simp), Fintype.sum_sigma]

end BlockPartition

/-! ### Assumption 2 and Distributed Algorithm (`\eqref{b5}`--`\eqref{b7}`) -/

section Algorithm

section StateDefs

variable {m c : ℕ} {c_sub n_blk : Fin c → ℕ} {m_sub : ∀ i, Fin (c_sub i) → ℕ}
  (A_blk : ∀ i j, Matrix (Fin (m_sub i j)) (Fin (n_blk i)) ℝ)
  (b_blk : ∀ i j, Fin (m_sub i j) → ℝ)
  (rowEquiv : ∀ i : Fin c, (Σ j : Fin (c_sub i), Fin (m_sub i j)) ≃ Fin m)
  (x : ℝ → ∀ i : Fin c, Fin (c_sub i) → Fin (n_blk i) → ℝ)
  (ξ : ℝ → ∀ (i : Fin c) (j : Fin (c_sub i)), Fin (m_sub i j) → ℝ)
  (z : ℝ → ∀ i : Fin c, Fin (c_sub i) → Fin (n_blk i) → ℝ)

/-- Agent output `y_{ij}(t) = \xi_{ij}(t) + A_{ij} x_{ij}(t) - b_{ij}` in `\eqref{b5}`. -/
def hetCase1Output (t : ℝ) (i : Fin c) (j : Fin (c_sub i)) : Fin (m_sub i j) → ℝ :=
  ξ t i j + A_blk i j *ᵥ x t i j - b_blk i j
/-- Definitional unfolding of `hetCase1Output`. -/
theorem hetCase1Output_def (t : ℝ) (i : Fin c) (j : Fin (c_sub i)) :
    hetCase1Output A_blk b_blk x ξ t i j = ξ t i j + A_blk i j *ᵥ x t i j - b_blk i j := by rfl
/-- Entrywise evaluation of `hetCase1Output`. -/
@[simp, grind =] theorem hetCase1Output_apply (t : ℝ) (i : Fin c) (j : Fin (c_sub i))
    (s : Fin (m_sub i j)) : hetCase1Output A_blk b_blk x ξ t i j s =
      ξ t i j s + (A_blk i j *ᵥ x t i j) s - b_blk i j s := by rfl

/-- Cluster stacked output `\bar{y}_i(t) = col(y_{i1}(t), ..., y_{i c_i}(t)) ∈ ℝ^m`. -/
def hetCase1BarY (t : ℝ) (i : Fin c) : Fin m → ℝ :=
  fun r ↦ let p := (rowEquiv i).symm r; hetCase1Output A_blk b_blk x ξ t i p.1 p.2
/-- Definitional unfolding of `hetCase1BarY`. -/
theorem hetCase1BarY_def (t : ℝ) (i : Fin c) : hetCase1BarY A_blk b_blk rowEquiv x ξ t i =
    fun r ↦ let p := (rowEquiv i).symm r; hetCase1Output A_blk b_blk x ξ t i p.1 p.2 := by rfl
/-- Entrywise evaluation of `hetCase1BarY`. -/
@[simp, grind =] theorem hetCase1BarY_apply (t : ℝ) (i : Fin c) (r : Fin m) :
    hetCase1BarY A_blk b_blk rowEquiv x ξ t i r =
      hetCase1Output A_blk b_blk x ξ t i ((rowEquiv i).symm r).1 ((rowEquiv i).symm r).2 := by rfl

/-- Stacked state `\hat{x}(t)` on `Σ i : Fin c, Fin (c_sub i) × Fin (n_blk i)`. -/
def hetCase1HatX : ℝ → (Σ i : Fin c, Fin (c_sub i) × Fin (n_blk i)) → ℝ :=
  fun t p ↦ x t p.1 p.2.1 p.2.2
/-- Definitional unfolding of `hetCase1HatX`. -/
theorem hetCase1HatX_def : hetCase1HatX x = fun t p ↦ x t p.1 p.2.1 p.2.2 := by rfl
/-- Entrywise evaluation of `hetCase1HatX`. -/
@[simp, grind =] theorem hetCase1HatX_apply (t : ℝ)
    (p : Σ i : Fin c, Fin (c_sub i) × Fin (n_blk i)) :
    hetCase1HatX x t p = x t p.1 p.2.1 p.2.2 := by rfl

/-- Stacked output `\hat{y}(t) = col(\bar{y}_1(t), ..., \bar{y}_c(t))` on `Fin c × Fin m`. -/
def hetCase1HatY : ℝ → Fin c × Fin m → ℝ :=
  fun t p ↦ hetCase1BarY A_blk b_blk rowEquiv x ξ t p.1 p.2
/-- Definitional unfolding of `hetCase1HatY`. -/
theorem hetCase1HatY_def : hetCase1HatY A_blk b_blk rowEquiv x ξ =
    fun t p ↦ hetCase1BarY A_blk b_blk rowEquiv x ξ t p.1 p.2 := by rfl
/-- Entrywise evaluation of `hetCase1HatY`. -/
@[simp, grind =] theorem hetCase1HatY_apply (t : ℝ) (p : Fin c × Fin m) :
    hetCase1HatY A_blk b_blk rowEquiv x ξ t p =
      hetCase1BarY A_blk b_blk rowEquiv x ξ t p.1 p.2 := by rfl

/-- Stacked dual state `\hat{z}(t)` on `Σ i : Fin c, Fin (c_sub i) × Fin (n_blk i)`. -/
def hetCase1HatZ : ℝ → (Σ i : Fin c, Fin (c_sub i) × Fin (n_blk i)) → ℝ :=
  fun t p ↦ z t p.1 p.2.1 p.2.2
/-- Definitional unfolding of `hetCase1HatZ`. -/
theorem hetCase1HatZ_def : hetCase1HatZ z = fun t p ↦ z t p.1 p.2.1 p.2.2 := by rfl
/-- Entrywise evaluation of `hetCase1HatZ`. -/
@[simp, grind =] theorem hetCase1HatZ_apply (t : ℝ)
    (p : Σ i : Fin c, Fin (c_sub i) × Fin (n_blk i)) :
    hetCase1HatZ z t p = z t p.1 p.2.1 p.2.2 := by rfl

/-- Compact state vector `(\hat{x}(t), \hat{y}(t), \hat{z}(t))` for `\eqref{b7}`. -/
def hetCase1State : ℝ → (Σ i : Fin c, Fin (c_sub i) × Fin (n_blk i)) ⊕
    ((Fin c × Fin m) ⊕ (Σ i : Fin c, Fin (c_sub i) × Fin (n_blk i))) → ℝ := fun t ↦
  Sum.elim (hetCase1HatX x t)
    (Sum.elim (hetCase1HatY A_blk b_blk rowEquiv x ξ t) (hetCase1HatZ z t))
/-- Definitional unfolding of `hetCase1State`. -/
theorem hetCase1State_def : hetCase1State A_blk b_blk rowEquiv x ξ z = fun t ↦
    Sum.elim (hetCase1HatX x t)
      (Sum.elim (hetCase1HatY A_blk b_blk rowEquiv x ξ t) (hetCase1HatZ z t)) := by rfl
/-- Left-block evaluation of `hetCase1State`. -/
@[simp, grind =] theorem hetCase1State_inl (t : ℝ)
    (p : Σ i : Fin c, Fin (c_sub i) × Fin (n_blk i)) :
    hetCase1State A_blk b_blk rowEquiv x ξ z t (Sum.inl p) = hetCase1HatX x t p := by rfl
/-- Middle-block evaluation of `hetCase1State`. -/
@[simp, grind =] theorem hetCase1State_inr_inl (t : ℝ) (q : Fin c × Fin m) :
    hetCase1State A_blk b_blk rowEquiv x ξ z t (Sum.inr (Sum.inl q)) =
      hetCase1HatY A_blk b_blk rowEquiv x ξ t q := by rfl
/-- Right-block evaluation of `hetCase1State`. -/
@[simp, grind =] theorem hetCase1State_inr_inr (t : ℝ)
    (p : Σ i : Fin c, Fin (c_sub i) × Fin (n_blk i)) :
    hetCase1State A_blk b_blk rowEquiv x ξ z t (Sum.inr (Sum.inr p)) = hetCase1HatZ z t p := by rfl

end StateDefs

variable {m c : ℕ} {c_sub n_blk : Fin c → ℕ} {m_sub : ∀ i, Fin (c_sub i) → ℕ}

/-- Distributed algorithm `\eqref{b5}` (`distributed_solver_TAC_v4.tex:485-493`). -/
def IsHetCase1Sol (G_outer : SimpleGraph (Fin c)) [DecidableRel G_outer.Adj]
    (G_inner : ∀ i : Fin c, SimpleGraph (Fin (c_sub i))) [∀ i, DecidableRel (G_inner i).Adj]
    (A_blk : ∀ i j, Matrix (Fin (m_sub i j)) (Fin (n_blk i)) ℝ)
    (b_blk : ∀ i j, Fin (m_sub i j) → ℝ)
    (rowEquiv : ∀ i : Fin c, (Σ j : Fin (c_sub i), Fin (m_sub i j)) ≃ Fin m)
    (x : ℝ → ∀ i : Fin c, Fin (c_sub i) → Fin (n_blk i) → ℝ)
    (ξ : ℝ → ∀ (i : Fin c) (j : Fin (c_sub i)), Fin (m_sub i j) → ℝ)
    (z : ℝ → ∀ i : Fin c, Fin (c_sub i) → Fin (n_blk i) → ℝ) : Prop :=
  ∀ (t : ℝ) (i : Fin c) (j : Fin (c_sub i)),
    HasDerivAt (fun s ↦ x s i j) (-((A_blk i j)ᵀ *ᵥ hetCase1Output A_blk b_blk x ξ t i j -
      ∑ k ∈ (G_inner i).neighborFinset j, (z t i j - z t i k)) -
      ∑ k ∈ (G_inner i).neighborFinset j, (x t i j - x t i k)) t ∧
    HasDerivAt (fun s ↦ ξ s i j) (-∑ k ∈ G_outer.neighborFinset i,
      (hetCase1Output A_blk b_blk x ξ t i j -
        hetCase1RowSelect rowEquiv i j *ᵥ hetCase1BarY A_blk b_blk rowEquiv x ξ t k)) t ∧
    HasDerivAt (fun s ↦ z s i j) ((A_blk i j)ᵀ *ᵥ hetCase1Output A_blk b_blk x ξ t i j -
      ∑ k ∈ (G_inner i).neighborFinset j, (z t i j - z t i k)) t
/-- Definitional unfolding of `IsHetCase1Sol`. -/
theorem isHetCase1Sol_def (G_outer : SimpleGraph (Fin c)) [DecidableRel G_outer.Adj]
    (G_inner : ∀ i : Fin c, SimpleGraph (Fin (c_sub i))) [∀ i, DecidableRel (G_inner i).Adj]
    (A_blk : ∀ i j, Matrix (Fin (m_sub i j)) (Fin (n_blk i)) ℝ)
    (b_blk : ∀ i j, Fin (m_sub i j) → ℝ)
    (rowEquiv : ∀ i : Fin c, (Σ j : Fin (c_sub i), Fin (m_sub i j)) ≃ Fin m)
    (x : ℝ → ∀ i : Fin c, Fin (c_sub i) → Fin (n_blk i) → ℝ)
    (ξ : ℝ → ∀ (i : Fin c) (j : Fin (c_sub i)), Fin (m_sub i j) → ℝ)
    (z : ℝ → ∀ i : Fin c, Fin (c_sub i) → Fin (n_blk i) → ℝ) :
    IsHetCase1Sol G_outer G_inner A_blk b_blk rowEquiv x ξ z = (∀ t i j,
      HasDerivAt (fun s ↦ x s i j) (-((A_blk i j)ᵀ *ᵥ hetCase1Output A_blk b_blk x ξ t i j -
        ∑ k ∈ (G_inner i).neighborFinset j, (z t i j - z t i k)) -
        ∑ k ∈ (G_inner i).neighborFinset j, (x t i j - x t i k)) t ∧
      HasDerivAt (fun s ↦ ξ s i j) (-∑ k ∈ G_outer.neighborFinset i,
        (hetCase1Output A_blk b_blk x ξ t i j -
          hetCase1RowSelect rowEquiv i j *ᵥ hetCase1BarY A_blk b_blk rowEquiv x ξ t k)) t ∧
      HasDerivAt (fun s ↦ z s i j) ((A_blk i j)ᵀ *ᵥ hetCase1Output A_blk b_blk x ξ t i j -
        ∑ k ∈ (G_inner i).neighborFinset j, (z t i j - z t i k)) t) := by rfl

/-- Characterization of `IsHetCase1Sol`. -/
@[simp, grind =]
theorem isHetCase1Sol_iff {G_outer : SimpleGraph (Fin c)} [DecidableRel G_outer.Adj]
    {G_inner : ∀ i : Fin c, SimpleGraph (Fin (c_sub i))} [∀ i, DecidableRel (G_inner i).Adj]
    {A_blk : ∀ i j, Matrix (Fin (m_sub i j)) (Fin (n_blk i)) ℝ}
    {b_blk : ∀ i j, Fin (m_sub i j) → ℝ}
    {rowEquiv : ∀ i : Fin c, (Σ j : Fin (c_sub i), Fin (m_sub i j)) ≃ Fin m}
    {x : ℝ → ∀ i : Fin c, Fin (c_sub i) → Fin (n_blk i) → ℝ}
    {ξ : ℝ → ∀ (i : Fin c) (j : Fin (c_sub i)), Fin (m_sub i j) → ℝ}
    {z : ℝ → ∀ i : Fin c, Fin (c_sub i) → Fin (n_blk i) → ℝ} :
    IsHetCase1Sol G_outer G_inner A_blk b_blk rowEquiv x ξ z ↔
      ∀ t i j,
        HasDerivAt (fun s ↦ x s i j) (-((A_blk i j)ᵀ *ᵥ hetCase1Output A_blk b_blk x ξ t i j -
          ∑ k ∈ (G_inner i).neighborFinset j, (z t i j - z t i k)) -
          ∑ k ∈ (G_inner i).neighborFinset j, (x t i j - x t i k)) t ∧
        HasDerivAt (fun s ↦ ξ s i j) (-∑ k ∈ G_outer.neighborFinset i,
          (hetCase1Output A_blk b_blk x ξ t i j -
            hetCase1RowSelect rowEquiv i j *ᵥ hetCase1BarY A_blk b_blk rowEquiv x ξ t k)) t ∧
        HasDerivAt (fun s ↦ z s i j) ((A_blk i j)ᵀ *ᵥ hetCase1Output A_blk b_blk x ξ t i j -
          ∑ k ∈ (G_inner i).neighborFinset j, (z t i j - z t i k)) t := by rfl

/-- Block-diagonal inner Laplacian `\hat{L} = diag(L_{\mathbb{G}_1} \otimes I_{n_1}, ...,
L_{\mathbb{G}_c} \otimes I_{n_c})`. -/
def hetCase1HatL (G_inner : ∀ i : Fin c, SimpleGraph (Fin (c_sub i)))
    [∀ i, DecidableRel (G_inner i).Adj] : Matrix (Σ i : Fin c, Fin (c_sub i) × Fin (n_blk i))
      (Σ i : Fin c, Fin (c_sub i) × Fin (n_blk i)) ℝ := Matrix.blockDiagonal' fun i ↦
  (G_inner i).lapMatrix ℝ ⊗ₖ (1 : Matrix (Fin (n_blk i)) (Fin (n_blk i)) ℝ)
/-- Definitional unfolding of `hetCase1HatL`. -/
theorem hetCase1HatL_def (G_inner : ∀ i : Fin c, SimpleGraph (Fin (c_sub i)))
    [∀ i, DecidableRel (G_inner i).Adj] : hetCase1HatL G_inner = Matrix.blockDiagonal' fun i ↦
    (G_inner i).lapMatrix ℝ ⊗ₖ (1 : Matrix (Fin (n_blk i)) (Fin (n_blk i)) ℝ) := by rfl

/-- Outer cluster Laplacian `\hat{L}_{\mathbb{G}} = L_{\mathbb{G}} \otimes I_m`. -/
def hetCase1HatLG (G_outer : SimpleGraph (Fin c)) [DecidableRel G_outer.Adj] :
    Matrix (Fin c × Fin m) (Fin c × Fin m) ℝ :=
  G_outer.lapMatrix ℝ ⊗ₖ (1 : Matrix (Fin m) (Fin m) ℝ)
/-- Definitional unfolding of `hetCase1HatLG`. -/
theorem hetCase1HatLG_def (G_outer : SimpleGraph (Fin c)) [DecidableRel G_outer.Adj] :
    hetCase1HatLG G_outer = G_outer.lapMatrix ℝ ⊗ₖ (1 : Matrix (Fin m) (Fin m) ℝ) := by rfl

/-- Global block-diagonal measurement matrix `\hat{A} = diag(\bar{A}_1, ..., \bar{A}_c)`. -/
def hetCase1HatA (A_blk : ∀ i j, Matrix (Fin (m_sub i j)) (Fin (n_blk i)) ℝ)
    (rowEquiv : ∀ i : Fin c, (Σ j : Fin (c_sub i), Fin (m_sub i j)) ≃ Fin m) :
    Matrix (Fin c × Fin m) (Σ i : Fin c, Fin (c_sub i) × Fin (n_blk i)) ℝ :=
  (Matrix.blockDiagonal' fun i ↦ hetCase1BarA A_blk rowEquiv i).submatrix
    (fun p : Fin c × Fin m ↦ ⟨p.1, p.2⟩) id
/-- Definitional unfolding of `hetCase1HatA`. -/
theorem hetCase1HatA_def (A_blk : ∀ i j, Matrix (Fin (m_sub i j)) (Fin (n_blk i)) ℝ)
    (rowEquiv : ∀ i : Fin c, (Σ j : Fin (c_sub i), Fin (m_sub i j)) ≃ Fin m) :
    hetCase1HatA A_blk rowEquiv = (Matrix.blockDiagonal' fun i ↦
      hetCase1BarA A_blk rowEquiv i).submatrix (fun p : Fin c × Fin m ↦ ⟨p.1, p.2⟩) id := by rfl

/-- Compact ODE system matrix `Q` for `\eqref{b7}` (`distributed_solver_TAC_v4.tex:504-510`). -/
def hetCase1SystemMatrix (G_outer : SimpleGraph (Fin c)) [DecidableRel G_outer.Adj]
    (G_inner : ∀ i : Fin c, SimpleGraph (Fin (c_sub i))) [∀ i, DecidableRel (G_inner i).Adj]
    (A_blk : ∀ i j, Matrix (Fin (m_sub i j)) (Fin (n_blk i)) ℝ)
    (rowEquiv : ∀ i : Fin c, (Σ j : Fin (c_sub i), Fin (m_sub i j)) ≃ Fin m) :
    Matrix ((Σ i : Fin c, Fin (c_sub i) × Fin (n_blk i)) ⊕
        ((Fin c × Fin m) ⊕ (Σ i : Fin c, Fin (c_sub i) × Fin (n_blk i))))
      ((Σ i : Fin c, Fin (c_sub i) × Fin (n_blk i)) ⊕
        ((Fin c × Fin m) ⊕ (Σ i : Fin c, Fin (c_sub i) × Fin (n_blk i)))) ℝ :=
  blockStabilizerMatrix (hetCase1HatL G_inner) (hetCase1HatLG G_outer)
    (hetCase1HatA A_blk rowEquiv)ᵀ
/-- Definitional unfolding of `hetCase1SystemMatrix`. -/
theorem hetCase1SystemMatrix_def (G_outer : SimpleGraph (Fin c)) [DecidableRel G_outer.Adj]
    (G_inner : ∀ i : Fin c, SimpleGraph (Fin (c_sub i))) [∀ i, DecidableRel (G_inner i).Adj]
    (A_blk : ∀ i j, Matrix (Fin (m_sub i j)) (Fin (n_blk i)) ℝ)
    (rowEquiv : ∀ i : Fin c, (Σ j : Fin (c_sub i), Fin (m_sub i j)) ≃ Fin m) :
    hetCase1SystemMatrix G_outer G_inner A_blk rowEquiv = blockStabilizerMatrix
      (hetCase1HatL G_inner) (hetCase1HatLG G_outer) (hetCase1HatA A_blk rowEquiv)ᵀ := by rfl

section Helpers

variable (A_blk : ∀ i j, Matrix (Fin (m_sub i j)) (Fin (n_blk i)) ℝ)
  (b_blk : ∀ i j, Fin (m_sub i j) → ℝ)
  (rowEquiv : ∀ i : Fin c, (Σ j : Fin (c_sub i), Fin (m_sub i j)) ≃ Fin m)

private lemma hetCase1BarY_apply_equiv (x : ℝ → ∀ i : Fin c, Fin (c_sub i) → Fin (n_blk i) → ℝ)
    (ξ : ℝ → ∀ i j, Fin (m_sub i j) → ℝ) (t : ℝ) (i : Fin c) (j : Fin (c_sub i))
    (s : Fin (m_sub i j)) : hetCase1BarY A_blk b_blk rowEquiv x ξ t i (rowEquiv i ⟨j, s⟩) =
      hetCase1Output A_blk b_blk x ξ t i j s :=
  sigma_proj_eq (hetCase1Output A_blk b_blk x ξ t i) ((rowEquiv i).symm_apply_apply ⟨j, s⟩)

private lemma hetCase1HatL_mulVec_block (G_inner : ∀ i : Fin c, SimpleGraph (Fin (c_sub i)))
    [∀ i, DecidableRel (G_inner i).Adj] (w : (Σ i : Fin c, Fin (c_sub i) × Fin (n_blk i)) → ℝ)
    (i : Fin c) (jk : Fin (c_sub i) × Fin (n_blk i)) :
    (hetCase1HatL G_inner *ᵥ w) ⟨i, jk⟩ = (((G_inner i).lapMatrix ℝ ⊗ₖ
      (1 : Matrix (Fin (n_blk i)) (Fin (n_blk i)) ℝ)) *ᵥ fun a ↦ w ⟨i, a⟩) jk := by
  rw [hetCase1HatL_def, Matrix.mulVec, dotProduct, Fintype.sum_sigma]
  refine (Finset.sum_eq_single i (fun _ _ h ↦ Finset.sum_eq_zero fun _ _ ↦ by
    simp [Matrix.blockDiagonal'_apply, h.symm]) (by simp)).trans ?_
  exact Finset.sum_congr rfl fun _ _ ↦ by simp [Matrix.blockDiagonal'_apply]

private lemma hetCase1HatL_mulVec_apply (G_inner : ∀ i : Fin c, SimpleGraph (Fin (c_sub i)))
    [∀ i, DecidableRel (G_inner i).Adj] (w : (Σ i : Fin c, Fin (c_sub i) × Fin (n_blk i)) → ℝ)
    (i : Fin c) (j : Fin (c_sub i)) (k : Fin (n_blk i)) : (hetCase1HatL G_inner *ᵥ w)
    ⟨i, (j, k)⟩ = ∑ j' ∈ (G_inner i).neighborFinset j, (w ⟨i, (j, k)⟩ - w ⟨i, (j', k)⟩) := by
  rw [hetCase1HatL_mulVec_block, kronecker_lapMatrix_one_mulVec_apply]
  simpa [Matrix.mulVec, dotProduct] using
    SimpleGraph.lapMatrix_mulVec_apply' (R := ℝ) (G_inner i) j (fun j' ↦ w ⟨i, (j', k)⟩)

private lemma hetCase1HatLG_mulVec_apply (G_outer : SimpleGraph (Fin c)) [DecidableRel G_outer.Adj]
    (v : Fin c × Fin m → ℝ) (i : Fin c) (r : Fin m) : (hetCase1HatLG G_outer *ᵥ v) (i, r) =
    ∑ k ∈ G_outer.neighborFinset i, (v (i, r) - v (k, r)) := by
  rw [hetCase1HatLG_def, kronecker_lapMatrix_one_mulVec_apply]
  simpa [Matrix.mulVec, dotProduct] using
    SimpleGraph.lapMatrix_mulVec_apply' (R := ℝ) G_outer i (fun k ↦ v (k, r))

private lemma hetCase1HatA_mulVec_apply (w : (Σ i : Fin c, Fin (c_sub i) × Fin (n_blk i)) → ℝ)
    (i : Fin c) (r : Fin m) : (hetCase1HatA A_blk rowEquiv *ᵥ w) (i, r) =
    (hetCase1BarA A_blk rowEquiv i *ᵥ fun jc ↦ w ⟨i, jc⟩) r := by
  rw [hetCase1HatA_def, Matrix.mulVec, dotProduct, Fintype.sum_sigma]
  refine (Finset.sum_eq_single i (fun _ _ h ↦ Finset.sum_eq_zero fun _ _ ↦ by
    simp [Matrix.blockDiagonal'_apply, h.symm]) (by simp)).trans ?_
  exact Finset.sum_congr rfl fun _ _ ↦ by simp [Matrix.blockDiagonal'_apply]

private lemma hetCase1HatA_mulVec_hatX_apply
    (x : ℝ → ∀ i : Fin c, Fin (c_sub i) → Fin (n_blk i) → ℝ) (t : ℝ) (i : Fin c) (r : Fin m) :
    (hetCase1HatA A_blk rowEquiv *ᵥ hetCase1HatX x t) (i, r) = ∑ k : Fin (n_blk i),
      A_blk i ((rowEquiv i).symm r).1 ((rowEquiv i).symm r).2 k *
        x t i ((rowEquiv i).symm r).1 k := by
  rw [hetCase1HatA_mulVec_apply, hetCase1BarA_mulVec_apply, Matrix.mulVec, dotProduct]; rfl

private lemma hetCase1HatA_transpose_mulVec_apply (v : Fin c × Fin m → ℝ) (i : Fin c)
    (jc : Fin (c_sub i) × Fin (n_blk i)) : ((hetCase1HatA A_blk rowEquiv)ᵀ *ᵥ v) ⟨i, jc⟩ =
    ((hetCase1BarA A_blk rowEquiv i)ᵀ *ᵥ fun r ↦ v (i, r)) jc := by
  rw [hetCase1HatA_def, Matrix.mulVec, dotProduct, Fintype.sum_prod_type]
  refine (Finset.sum_eq_single i (fun _ _ h ↦ Finset.sum_eq_zero fun _ _ ↦ by
    simp [Matrix.blockDiagonal'_apply, h]) (by simp)).trans ?_
  exact Finset.sum_congr rfl fun _ _ ↦ by simp [Matrix.blockDiagonal'_apply]

private lemma hetCase1HatA_transpose_mulVec_entry (v : Fin c × Fin m → ℝ) (i : Fin c)
    (j : Fin (c_sub i)) (k : Fin (n_blk i)) : ((hetCase1HatA A_blk rowEquiv)ᵀ *ᵥ v) ⟨i, (j, k)⟩ =
    ((A_blk i j)ᵀ *ᵥ (hetCase1RowSelect rowEquiv i j *ᵥ fun r ↦ v (i, r))) k := by
  rw [hetCase1HatA_transpose_mulVec_apply, Matrix.mulVec, dotProduct, Fintype.sum_equiv
      (rowEquiv i).symm _ (fun p ↦ (if p.1 = j then A_blk i p.1 p.2 k else 0) *
      v (i, rowEquiv i p)) (fun _ ↦ by simp), Fintype.sum_sigma]
  exact (Finset.sum_eq_single j (fun _ _ h ↦ Finset.sum_eq_zero fun _ _ ↦ by simp [h])
    (by simp)).trans (by simp [Matrix.mulVec, dotProduct])

end Helpers

section SystemMulVec

variable (G_outer : SimpleGraph (Fin c)) [DecidableRel G_outer.Adj]
  (G_inner : ∀ i : Fin c, SimpleGraph (Fin (c_sub i))) [∀ i, DecidableRel (G_inner i).Adj]
  (A_blk : ∀ i j, Matrix (Fin (m_sub i j)) (Fin (n_blk i)) ℝ)
  (b_blk : ∀ i j, Fin (m_sub i j) → ℝ)
  (rowEquiv : ∀ i : Fin c, (Σ j : Fin (c_sub i), Fin (m_sub i j)) ≃ Fin m)
  (x : ℝ → ∀ i : Fin c, Fin (c_sub i) → Fin (n_blk i) → ℝ)
  (ξ : ℝ → ∀ (i : Fin c) (j : Fin (c_sub i)), Fin (m_sub i j) → ℝ)
  (z : ℝ → ∀ i : Fin c, Fin (c_sub i) → Fin (n_blk i) → ℝ)

private lemma hetCase1RowSelect_mulVec_hatY (t : ℝ) (i : Fin c) (j : Fin (c_sub i)) :
    hetCase1RowSelect rowEquiv i j *ᵥ (fun r ↦ hetCase1HatY A_blk b_blk rowEquiv x ξ t (i, r)) =
      hetCase1Output A_blk b_blk x ξ t i j := by
  ext s; rw [hetCase1RowSelect_mulVec_apply, hetCase1HatY_apply, hetCase1BarY_apply_equiv]

private lemma hetCase1State_comp_inl (t : ℝ) :
    hetCase1State A_blk b_blk rowEquiv x ξ z t ∘ Sum.inl = hetCase1HatX x t := by rfl
private lemma hetCase1State_comp_inr_inl (t : ℝ) : hetCase1State A_blk b_blk rowEquiv x ξ z t ∘
    Sum.inr ∘ Sum.inl = hetCase1HatY A_blk b_blk rowEquiv x ξ t := by rfl
private lemma hetCase1State_comp_inr_inr (t : ℝ) :
    hetCase1State A_blk b_blk rowEquiv x ξ z t ∘ Sum.inr ∘ Sum.inr = hetCase1HatZ z t := by rfl

private lemma hetCase1SystemMatrix_mulVec_inl_entry (t : ℝ) (i : Fin c) (j : Fin (c_sub i))
    (k : Fin (n_blk i)) : (hetCase1SystemMatrix G_outer G_inner A_blk rowEquiv *ᵥ
      hetCase1State A_blk b_blk rowEquiv x ξ z t) (Sum.inl ⟨i, (j, k)⟩) =
    (-((A_blk i j)ᵀ *ᵥ hetCase1Output A_blk b_blk x ξ t i j -
        ∑ k' ∈ (G_inner i).neighborFinset j, (z t i j - z t i k')) -
      ∑ k' ∈ (G_inner i).neighborFinset j, (x t i j - x t i k')) k := by
  rw [hetCase1SystemMatrix_def, blockStabilizerMatrix_mulVec_inl]
  simp only [hetCase1State_comp_inl, hetCase1State_comp_inr_inl, hetCase1State_comp_inr_inr,
    Pi.add_apply, Pi.sub_apply, Matrix.neg_mulVec, Pi.neg_apply, hetCase1HatL_mulVec_apply,
    hetCase1HatA_transpose_mulVec_entry, hetCase1RowSelect_mulVec_hatY, hetCase1HatX_apply,
    hetCase1HatZ_apply, Finset.sum_apply]; ring

private lemma hetCase1SystemMatrix_mulVec_inr_inr_entry (t : ℝ) (i : Fin c) (j : Fin (c_sub i))
    (k : Fin (n_blk i)) : (hetCase1SystemMatrix G_outer G_inner A_blk rowEquiv *ᵥ
      hetCase1State A_blk b_blk rowEquiv x ξ z t) (Sum.inr (Sum.inr ⟨i, (j, k)⟩)) =
    ((A_blk i j)ᵀ *ᵥ hetCase1Output A_blk b_blk x ξ t i j -
      ∑ k' ∈ (G_inner i).neighborFinset j, (z t i j - z t i k')) k := by
  rw [hetCase1SystemMatrix_def, blockStabilizerMatrix_mulVec_inr_inr]
  simp only [hetCase1State_comp_inr_inl, hetCase1State_comp_inr_inr, Pi.sub_apply]
  rw [hetCase1HatA_transpose_mulVec_entry, hetCase1HatL_mulVec_apply, hetCase1RowSelect_mulVec_hatY]
  simp [hetCase1HatZ_apply]

private lemma hetCase1SystemMatrix_mulVec_inr_inl_entry (t : ℝ) (i : Fin c) (r : Fin m) :
    (hetCase1SystemMatrix G_outer G_inner A_blk rowEquiv *ᵥ
        hetCase1State A_blk b_blk rowEquiv x ξ z t) (Sum.inr (Sum.inl (i, r))) =
      -(hetCase1HatLG G_outer *ᵥ hetCase1HatY A_blk b_blk rowEquiv x ξ t) (i, r) +
        ∑ k : Fin (n_blk i), A_blk i ((rowEquiv i).symm r).1 ((rowEquiv i).symm r).2 k *
          (hetCase1SystemMatrix G_outer G_inner A_blk rowEquiv *ᵥ
            hetCase1State A_blk b_blk rowEquiv x ξ z t)
            (Sum.inl ⟨i, (((rowEquiv i).symm r).1, k)⟩) := by
  let Q := hetCase1SystemMatrix G_outer G_inner A_blk rowEquiv
  let u := hetCase1State A_blk b_blk rowEquiv x ξ z
  have htop : (hetCase1HatA A_blk rowEquiv *ᵥ (-hetCase1HatL G_inner *ᵥ hetCase1HatX x t -
      (hetCase1HatA A_blk rowEquiv)ᵀ *ᵥ hetCase1HatY A_blk b_blk rowEquiv x ξ t +
      hetCase1HatL G_inner *ᵥ hetCase1HatZ z t)) (i, r) =
      ∑ k : Fin (n_blk i), A_blk i ((rowEquiv i).symm r).1 ((rowEquiv i).symm r).2 k *
        (Q *ᵥ u t) (Sum.inl ⟨i, (((rowEquiv i).symm r).1, k)⟩) := by
    rw [hetCase1HatA_mulVec_apply, hetCase1BarA_mulVec_apply, Matrix.mulVec, dotProduct]
    exact Finset.sum_congr rfl fun _ _ ↦ by
      dsimp only [Q]; rw [hetCase1SystemMatrix_def, blockStabilizerMatrix_mulVec_inl]; rfl
  rw [← htop, hetCase1SystemMatrix_def, blockStabilizerMatrix_mulVec_inr_inl,
    Matrix.transpose_transpose]
  simp only [hetCase1State_comp_inl, hetCase1State_comp_inr_inl, hetCase1State_comp_inr_inr,
    Matrix.add_mulVec, Matrix.neg_mulVec, ← Matrix.mulVec_mulVec, Matrix.mulVec_add,
    Matrix.mulVec_sub, Matrix.mulVec_neg, Pi.add_apply, Pi.sub_apply, Pi.neg_apply]; ring

/-- Equivalence between the agent-level distributed algorithm `\eqref{b5}` and the compact
linear ODE `\eqref{b7}` (`u' = Q u`). -/
theorem isHetCase1Sol_iff_compactODE :
    IsHetCase1Sol G_outer G_inner A_blk b_blk rowEquiv x ξ z ↔
      ∀ t : ℝ, HasDerivAt (hetCase1State A_blk b_blk rowEquiv x ξ z)
        (hetCase1SystemMatrix G_outer G_inner A_blk rowEquiv *ᵥ
          hetCase1State A_blk b_blk rowEquiv x ξ z t) t := by
  let Q := hetCase1SystemMatrix G_outer G_inner A_blk rowEquiv
  let u := hetCase1State A_blk b_blk rowEquiv x ξ z
  have hAx (t : ℝ) (i : Fin c) (j : Fin (c_sub i)) (l : Fin (m_sub i j))
      (hx : ∀ k, HasDerivAt (fun s ↦ x s i j k) ((Q *ᵥ u t) (Sum.inl ⟨i, (j, k)⟩)) t) :
      HasDerivAt (fun s ↦ (A_blk i j *ᵥ x s i j) l)
        (∑ k : Fin (n_blk i), A_blk i j l k * (Q *ᵥ u t) (Sum.inl ⟨i, (j, k)⟩)) t := by
    simp_rw [Matrix.mulVec, dotProduct]; exact HasDerivAt.fun_sum fun k _ ↦ (hx k).const_mul _
  have hdot (t i j l) : (∑ k : Fin (n_blk i), A_blk i ((rowEquiv i).symm (rowEquiv i ⟨j, l⟩)).1
      ((rowEquiv i).symm (rowEquiv i ⟨j, l⟩)).2 k *
      (Q *ᵥ u t) (Sum.inl ⟨i, (((rowEquiv i).symm (rowEquiv i ⟨j, l⟩)).1, k)⟩)) =
      ∑ k : Fin (n_blk i), A_blk i j l k * (Q *ᵥ u t) (Sum.inl ⟨i, (j, k)⟩) :=
    sigma_proj_eq (fun j' l' ↦ ∑ k, A_blk i j' l' k * (Q *ᵥ u t) (Sum.inl ⟨i, (j', k)⟩))
      ((rowEquiv i).symm_apply_apply ⟨j, l⟩)
  have hLG (t i j l) : (-∑ k ∈ G_outer.neighborFinset i, (hetCase1Output A_blk b_blk x ξ t i j -
      hetCase1RowSelect rowEquiv i j *ᵥ hetCase1BarY A_blk b_blk rowEquiv x ξ t k)) l =
      -(hetCase1HatLG G_outer *ᵥ hetCase1HatY A_blk b_blk rowEquiv x ξ t)
        (i, rowEquiv i ⟨j, l⟩) := by
    simp only [Finset.sum_apply, Pi.neg_apply, Pi.sub_apply, hetCase1RowSelect_mulVec_apply,
      hetCase1HatY_apply, hetCase1BarY_apply_equiv, hetCase1HatLG_mulVec_apply]
  refine ⟨fun hSol t ↦ hasDerivAt_pi.2 ?_, fun hODE t i j ↦ ⟨hasDerivAt_pi.2 fun k ↦ ?_,
    hasDerivAt_pi.2 fun l ↦ ?_, hasDerivAt_pi.2 fun k ↦ ?_⟩⟩
  · rintro (⟨i, ⟨j, k⟩⟩ | (⟨i, r⟩ | ⟨i, ⟨j, k⟩⟩))
    · simpa [u, Q, hetCase1SystemMatrix_mulVec_inl_entry] using (hasDerivAt_pi.1 (hSol t i j).1) k
    · obtain ⟨⟨j, l⟩, rfl⟩ := (rowEquiv i).surjective r
      have hd := (((hasDerivAt_pi.1 (hSol t i j).2.1) l).fun_add (hAx t i j l fun k ↦ by
        simpa [Q, u, hetCase1SystemMatrix_mulVec_inl_entry] using
          (hasDerivAt_pi.1 (hSol t i j).1) k)).fun_sub (hasDerivAt_const t (b_blk i j l))
      rw [← show (fun s ↦ u s (Sum.inr (Sum.inl (i, rowEquiv i ⟨j, l⟩)))) =
          fun s ↦ ξ s i j l + (A_blk i j *ᵥ x s i j) l - b_blk i j l from
        funext fun s ↦ hetCase1BarY_apply_equiv A_blk b_blk rowEquiv x ξ s i j l, sub_zero,
        hLG] at hd
      change HasDerivAt (fun s ↦ u s (Sum.inr (Sum.inl (i, rowEquiv i ⟨j, l⟩))))
        ((Q *ᵥ u t) (Sum.inr (Sum.inl (i, rowEquiv i ⟨j, l⟩)))) t
      rwa [hetCase1SystemMatrix_mulVec_inr_inl_entry, hdot]
    · simpa [u, Q, hetCase1SystemMatrix_mulVec_inr_inr_entry] using
        (hasDerivAt_pi.1 (hSol t i j).2.2) k
  · simpa [u, Q, hetCase1SystemMatrix_mulVec_inl_entry] using
      (hasDerivAt_pi.1 (hODE t)) (Sum.inl ⟨i, (j, k)⟩)
  · have hd := (((hasDerivAt_pi.1 (hODE t)) (Sum.inr (Sum.inl (i, rowEquiv i ⟨j, l⟩)))).fun_sub
      (hAx t i j l fun k ↦ (hasDerivAt_pi.1 (hODE t)) (Sum.inl ⟨i, (j, k)⟩))).fun_add
      (hasDerivAt_const t (b_blk i j l))
    rw [show (fun s ↦ u s (Sum.inr (Sum.inl (i, rowEquiv i ⟨j, l⟩))) -
        (A_blk i j *ᵥ x s i j) l + b_blk i j l) = fun s ↦ ξ s i j l from funext fun s ↦ by
      change hetCase1BarY A_blk b_blk rowEquiv x ξ s i (rowEquiv i ⟨j, l⟩) - _ + _ = _
      rw [hetCase1BarY_apply_equiv, hetCase1Output_apply]; ring,
      hetCase1SystemMatrix_mulVec_inr_inl_entry, hdot, ← hLG, add_sub_cancel_right, add_zero]
      at hd
    exact hd
  · simpa [u, Q, hetCase1SystemMatrix_mulVec_inr_inr_entry] using
      (hasDerivAt_pi.1 (hODE t)) (Sum.inr (Sum.inr ⟨i, (j, k)⟩))

end SystemMulVec

/-- Global existence of a trajectory solving `\eqref{b5}` for arbitrary initial data
`(x₀, ξ₀, z₀)`. -/
theorem exists_hetCase1Sol_of_init (G_outer : SimpleGraph (Fin c)) [DecidableRel G_outer.Adj]
    (G_inner : ∀ i : Fin c, SimpleGraph (Fin (c_sub i))) [∀ i, DecidableRel (G_inner i).Adj]
    (A_blk : ∀ i j, Matrix (Fin (m_sub i j)) (Fin (n_blk i)) ℝ)
    (b_blk : ∀ i j, Fin (m_sub i j) → ℝ)
    (rowEquiv : ∀ i : Fin c, (Σ j : Fin (c_sub i), Fin (m_sub i j)) ≃ Fin m)
    (x₀ : ∀ i : Fin c, Fin (c_sub i) → Fin (n_blk i) → ℝ)
    (ξ₀ : ∀ (i : Fin c) (j : Fin (c_sub i)), Fin (m_sub i j) → ℝ)
    (z₀ : ∀ i : Fin c, Fin (c_sub i) → Fin (n_blk i) → ℝ) :
    ∃ x ξ z, IsHetCase1Sol G_outer G_inner A_blk b_blk rowEquiv x ξ z ∧
      x 0 = x₀ ∧ ξ 0 = ξ₀ ∧ z 0 = z₀ := by
  let Q := hetCase1SystemMatrix G_outer G_inner A_blk rowEquiv
  let u₀ := hetCase1State A_blk b_blk rowEquiv (fun _ ↦ x₀) (fun _ ↦ ξ₀) (fun _ ↦ z₀) 0
  let u : ℝ → _ := fun t ↦ NormedSpace.exp (t • Q) *ᵥ u₀
  let x t i j k := u t (Sum.inl ⟨i, (j, k)⟩)
  let z t i j k := u t (Sum.inr (Sum.inr ⟨i, (j, k)⟩))
  let ξ t i j s :=
    u t (Sum.inr (Sum.inl (i, rowEquiv i ⟨j, s⟩))) - (A_blk i j *ᵥ x t i j) s + b_blk i j s
  have hu_state : hetCase1State A_blk b_blk rowEquiv x ξ z = u := by
    ext t (p | (⟨i, r⟩ | p)) <;> [rfl; skip; rfl]
    obtain ⟨⟨j, l⟩, rfl⟩ := (rowEquiv i).surjective r
    change hetCase1BarY A_blk b_blk rowEquiv x ξ t i (rowEquiv i ⟨j, l⟩) = _
    rw [hetCase1BarY_apply_equiv, hetCase1Output_apply]; dsimp [ξ]; ring
  refine ⟨x, ξ, z, (isHetCase1Sol_iff_compactODE ..).2 fun t ↦ ?_, ?_, ?_, ?_⟩
  · rw [hu_state]; exact Matrix.hasDerivAt_exp_smul_mulVec Q u₀ t
  · ext i j k; simp [x, u, u₀]
  · ext i j s; have hx0 : x 0 i j = x₀ i j := by ext k; simp [x, u, u₀]
    dsimp only [ξ]
    rw [show u 0 (Sum.inr (Sum.inl (i, rowEquiv i ⟨j, s⟩))) =
        ξ₀ i j s + (A_blk i j *ᵥ x₀ i j) s - b_blk i j s from by
      simpa [u, u₀] using hetCase1BarY_apply_equiv A_blk b_blk rowEquiv
        (fun _ ↦ x₀) (fun _ ↦ ξ₀) 0 i j s, hx0]; ring
  · ext i j k; simp [z, u, u₀]

end Algorithm

/-! ### Spectral Stability and Theorem 2 (Appendix C) -/

section Convergence

variable {m n c : ℕ} {c_sub n_blk : Fin c → ℕ} {m_sub : ∀ i, Fin (c_sub i) → ℕ}

/-- **Semistability and non-defectiveness of zero for `hetCase1SystemMatrix`** via Lemma 2. -/
theorem hetCase1SystemMatrix_isSemistableNondefectiveZero (G_outer : SimpleGraph (Fin c))
    [DecidableRel G_outer.Adj] (G_inner : ∀ i : Fin c, SimpleGraph (Fin (c_sub i)))
    [∀ i, DecidableRel (G_inner i).Adj]
    (A_blk : ∀ i j, Matrix (Fin (m_sub i j)) (Fin (n_blk i)) ℝ)
    (rowEquiv : ∀ i : Fin c, (Σ j : Fin (c_sub i), Fin (m_sub i j)) ≃ Fin m) :
    (hetCase1SystemMatrix G_outer G_inner A_blk rowEquiv).IsSemistableNondefectiveZero := by
  rw [hetCase1SystemMatrix_def, hetCase1HatL_def, hetCase1HatLG_def]
  exact lemma2_blockStabilizerMatrix_isSemistableNondefectiveZero _
    (blockDiagonal'_posSemidef fun i ↦ kronecker_lapMatrix_one_posSemidef (G_inner i))
    (kronecker_lapMatrix_one_posSemidef G_outer)

private lemma hetCase1SystemMatrix_mulVec_eq_zero_iff (G_outer : SimpleGraph (Fin c))
    [DecidableRel G_outer.Adj] (G_inner : ∀ i : Fin c, SimpleGraph (Fin (c_sub i)))
    [∀ i, DecidableRel (G_inner i).Adj]
    (A_blk : ∀ i j, Matrix (Fin (m_sub i j)) (Fin (n_blk i)) ℝ)
    (rowEquiv : ∀ i : Fin c, (Σ j : Fin (c_sub i), Fin (m_sub i j)) ≃ Fin m)
    (u : (Σ i : Fin c, Fin (c_sub i) × Fin (n_blk i)) ⊕
      ((Fin c × Fin m) ⊕ (Σ i : Fin c, Fin (c_sub i) × Fin (n_blk i))) → ℝ) :
    hetCase1SystemMatrix G_outer G_inner A_blk rowEquiv *ᵥ u = 0 ↔
      hetCase1HatL G_inner *ᵥ (u ∘ Sum.inl) = 0 ∧
      hetCase1HatLG G_outer *ᵥ (u ∘ Sum.inr ∘ Sum.inl) = 0 ∧
      (hetCase1HatA A_blk rowEquiv)ᵀ *ᵥ (u ∘ Sum.inr ∘ Sum.inl) -
        hetCase1HatL G_inner *ᵥ (u ∘ Sum.inr ∘ Sum.inr) = 0 := by
  let hatL := hetCase1HatL (n_blk := n_blk) G_inner; let hatLG := hetCase1HatLG (m := m) G_outer
  let hatA := hetCase1HatA A_blk rowEquiv
  let Q := hetCase1SystemMatrix G_outer G_inner A_blk rowEquiv
  let x := u ∘ Sum.inl; let y := u ∘ Sum.inr ∘ Sum.inl; let z := u ∘ Sum.inr ∘ Sum.inr
  have e1 (p) : (Q *ᵥ u) (Sum.inl p) = -(hatL *ᵥ x) p - (hatAᵀ *ᵥ y - hatL *ᵥ z) p := by
    simp only [Q, hetCase1SystemMatrix_def, blockStabilizerMatrix_mulVec_inl, hatL, hatA, x, y, z,
      Matrix.neg_mulVec, Pi.add_apply, Pi.sub_apply, Pi.neg_apply]; ring
  have e2 (q) : (Q *ᵥ u) (Sum.inr (Sum.inl q)) =
      -(hatA *ᵥ (hatL *ᵥ x)) q - (hatA *ᵥ (hatAᵀ *ᵥ y - hatL *ᵥ z)) q - (hatLG *ᵥ y) q := by
    simp only [Q, hetCase1SystemMatrix_def, blockStabilizerMatrix_mulVec_inr_inl,
      Matrix.transpose_transpose, hatL, hatLG, hatA, x, y, z, Matrix.add_mulVec,
      Matrix.neg_mulVec, ← Matrix.mulVec_mulVec, Matrix.mulVec_sub, Pi.add_apply, Pi.sub_apply,
      Pi.neg_apply]; ring
  have e3 (p) : (Q *ᵥ u) (Sum.inr (Sum.inr p)) = (hatAᵀ *ᵥ y - hatL *ᵥ z) p := by
    simp [Q, hetCase1SystemMatrix_def, blockStabilizerMatrix_mulVec_inr_inr, hatL, hatA, y, z]
  refine ⟨fun hu ↦ ?_, fun ⟨hx0, hy0, h3⟩ ↦ funext fun s ↦ ?_⟩
  · have h3 : hatAᵀ *ᵥ y - hatL *ᵥ z = 0 := funext fun p ↦ by
      simpa using (e3 p).symm.trans (congrFun hu _)
    have hx0 : hatL *ᵥ x = 0 := funext fun p ↦ by
      have h := (e1 p).symm.trans (congrFun hu (Sum.inl p)); rw [h3] at h; simpa using h
    refine ⟨hx0, funext fun q ↦ ?_, h3⟩
    have h := (e2 q).symm.trans (congrFun hu (Sum.inr (Sum.inl q)))
    rw [hx0, h3] at h; simpa using h
  · rcases s with p | (q | p) <;> [exact (e1 p).trans (by rw [hx0, h3]; simp);
      exact (e2 q).trans (by rw [hx0, hy0, h3]; simp); exact (e3 p).trans (by rw [h3]; rfl)]

/-- **Equilibrium construction (`\eqref{C1}`--`\eqref{C5}` in Appendix C).** Any least-squares
solution `η` of `A x = b` lifts under `HetAssumption2` to an equilibrium `uEq ∈ ker(Q)` with
`x`-consensus `(η_1, ..., η_c)` and `y`-consensus `(1/c)(A η - b)`. -/
theorem hetCase1SystemMatrix_equilibrium_of_isLeastSquaresVector {G_outer : SimpleGraph (Fin c)}
    [DecidableRel G_outer.Adj] {G_inner : ∀ i : Fin c, SimpleGraph (Fin (c_sub i))}
    [∀ i, DecidableRel (G_inner i).Adj]
    (A_blk : ∀ i j, Matrix (Fin (m_sub i j)) (Fin (n_blk i)) ℝ)
    (b_blk : ∀ i j, Fin (m_sub i j) → ℝ)
    (colEquiv : (Σ i : Fin c, Fin (n_blk i)) ≃ Fin n)
    (rowEquiv : ∀ i : Fin c, (Σ j : Fin (c_sub i), Fin (m_sub i j)) ≃ Fin m)
    (hAssump : HetAssumption2 G_outer G_inner) {η : Fin n → ℝ}
    (hη : IsLeastSquaresVector (hetCase1GlobalA A_blk colEquiv rowEquiv)
      (hetCase1GlobalB b_blk rowEquiv) η) :
    ∃ uEq, hetCase1SystemMatrix G_outer G_inner A_blk rowEquiv *ᵥ uEq = 0 ∧
      (∀ (i : Fin c) (j : Fin (c_sub i)) (k : Fin (n_blk i)),
        uEq (Sum.inl ⟨i, (j, k)⟩) = η (colEquiv ⟨i, k⟩)) ∧
      (∀ (i : Fin c) (r : Fin m), uEq (Sum.inr (Sum.inl (i, r))) = ((1 / (c : ℝ)) •
        (hetCase1GlobalA A_blk colEquiv rowEquiv *ᵥ η - hetCase1GlobalB b_blk rowEquiv)) r) := by
  obtain ⟨hG_outer, hG_inner⟩ := hetAssumption2_iff.1 hAssump
  let A := hetCase1GlobalA A_blk colEquiv rowEquiv; let b := hetCase1GlobalB b_blk rowEquiv
  have hC1 : ∀ i : Fin c, (hetCase1ClusterA A_blk rowEquiv i)ᵀ *ᵥ (A *ᵥ η - b) = 0 :=
    (hetCase1GlobalA_transpose_mulVec_eq_zero_iff A_blk colEquiv rowEquiv (A *ᵥ η - b)).1
      ((lemma1_isLeastSquaresVector_iff_normal_eq A b η).1 hη)
  let yTildeBar : Fin m → ℝ := (1 / (c : ℝ)) • (A *ᵥ η - b)
  have hC3 (i : Fin c) (k : Fin (n_blk i)) :
      ∑ j : Fin (c_sub i), ((hetCase1BarA A_blk rowEquiv i)ᵀ *ᵥ yTildeBar) (j, k) = 0 := by
    rw [sum_hetCase1BarA_transpose_mulVec]; simp [yTildeBar, Matrix.mulVec_smul, hC1 i]
  choose zBlk hzBlk using fun i : Fin c ↦
    exists_kronecker_lapMatrix_one_mulVec_eq_of_sum_eq_zero (hG_inner i) (hC3 i)
  let uEq : (Σ i : Fin c, Fin (c_sub i) × Fin (n_blk i)) ⊕
      ((Fin c × Fin m) ⊕ (Σ i : Fin c, Fin (c_sub i) × Fin (n_blk i))) → ℝ := Sum.elim
    (fun p ↦ η (colEquiv ⟨p.1, p.2.2⟩)) (Sum.elim (fun q ↦ yTildeBar q.2) (fun p ↦ zBlk p.1 p.2))
  refine ⟨uEq, (hetCase1SystemMatrix_mulVec_eq_zero_iff G_outer G_inner A_blk rowEquiv uEq).2
    ⟨?_, ?_, ?_⟩, fun _ _ _ ↦ rfl, fun _ _ ↦ rfl⟩
  · ext ⟨i, jk⟩; simpa [hetCase1HatL_mulVec_block] using congrFun
      ((kronecker_lapMatrix_one_mulVec_eq_zero_iff (hG_inner i) _).2 fun _ _ _ ↦ rfl) jk
  · rw [hetCase1HatLG_def, kronecker_lapMatrix_one_mulVec_eq_zero_iff hG_outer]
    exact fun _ _ _ ↦ rfl
  · ext ⟨i, jk⟩; simpa [uEq, hetCase1HatA_transpose_mulVec_apply, hetCase1HatL_mulVec_block,
      sub_eq_zero] using (congrFun (hzBlk i) jk).symm

private lemma tendsto_finset_sum_real {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℝ} {a : ι → ℝ}
    (hf : ∀ i ∈ s, Tendsto (f i) atTop (𝓝 (a i))) :
    Tendsto (fun t ↦ ∑ i ∈ s, f i t) atTop (𝓝 (∑ i ∈ s, a i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert _ _ hx ih =>
    simpa [hx] using (hf _ (by simp)).add (ih fun _ hi ↦ hf _ (by simp [hi]))

private lemma hetCase1_conservation {G_outer : SimpleGraph (Fin c)} [DecidableRel G_outer.Adj]
    {G_inner : ∀ i : Fin c, SimpleGraph (Fin (c_sub i))} [∀ i, DecidableRel (G_inner i).Adj]
    (A_blk : ∀ i j, Matrix (Fin (m_sub i j)) (Fin (n_blk i)) ℝ)
    (b_blk : ∀ i j, Fin (m_sub i j) → ℝ)
    (rowEquiv : ∀ i : Fin c, (Σ j : Fin (c_sub i), Fin (m_sub i j)) ≃ Fin m)
    {x : ℝ → ∀ i : Fin c, Fin (c_sub i) → Fin (n_blk i) → ℝ}
    {ξ : ℝ → ∀ (i : Fin c) (j : Fin (c_sub i)), Fin (m_sub i j) → ℝ}
    {z : ℝ → ∀ i : Fin c, Fin (c_sub i) → Fin (n_blk i) → ℝ}
    (hSol : IsHetCase1Sol G_outer G_inner A_blk b_blk rowEquiv x ξ z)
    (hξ0 : ∀ i j, ξ 0 i j = 0) (t : ℝ) (r : Fin m) :
    ∑ i : Fin c, hetCase1HatY A_blk b_blk rowEquiv x ξ t (i, r) =
      (∑ i : Fin c, (hetCase1HatA A_blk rowEquiv *ᵥ hetCase1HatX x t) (i, r)) -
        hetCase1GlobalB b_blk rowEquiv r := by
  have hODE := (isHetCase1Sol_iff_compactODE ..).1 hSol
  let F : ℝ → ℝ := fun s ↦ ∑ i : Fin c, (hetCase1HatY A_blk b_blk rowEquiv x ξ s (i, r) -
    (hetCase1HatA A_blk rowEquiv *ᵥ hetCase1HatX x s) (i, r))
  have hF_deriv (s : ℝ) : HasDerivAt F 0 s := by
    have hs := HasDerivAt.fun_sum (u := (Finset.univ : Finset (Fin c))) fun i _ ↦ by
      have hd := ((hasDerivAt_pi.1 (hODE s)) (Sum.inr (Sum.inl (i, r)))).fun_sub (by
        simp_rw [hetCase1HatA_mulVec_hatX_apply]; exact HasDerivAt.fun_sum fun k _ ↦
          ((hasDerivAt_pi.1 (hODE s))
            (Sum.inl ⟨i, (((rowEquiv i).symm r).1, k)⟩)).const_mul _ :
        HasDerivAt (fun τ ↦ (hetCase1HatA A_blk rowEquiv *ᵥ hetCase1HatX x τ) (i, r)) _ s)
      rwa [hetCase1SystemMatrix_mulVec_inr_inl_entry, add_sub_cancel_right] at hd
    rwa [show (∑ i : Fin c, -(hetCase1HatLG G_outer *ᵥ hetCase1HatY A_blk b_blk rowEquiv x ξ s)
      (i, r)) = 0 by rw [Finset.sum_neg_distrib, hetCase1HatLG_def,
        sum_kronecker_lapMatrix_one_mulVec_eq_zero G_outer _ r, neg_zero]] at hs
  have hF0 : F 0 = -hetCase1GlobalB b_blk rowEquiv r := by
    simp only [F, hetCase1GlobalB_apply, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by
      rw [hetCase1HatY_apply, hetCase1BarY_apply, hetCase1Output_apply,
        hetCase1HatA_mulVec_hatX_apply, hξ0 i _, Pi.zero_apply, zero_add,
        hetCase1ClusterB_apply, Matrix.mulVec, dotProduct]; ring
  have hFt := (is_const_of_deriv_eq_zero (fun s ↦ (hF_deriv s).differentiableAt)
    (fun s ↦ (hF_deriv s).deriv) t 0).trans hF0
  simp only [F, Finset.sum_sub_distrib] at hFt; linarith

/-- **Theorem 2 (`distributed_solver_TAC_v4.tex:520-522`, Appendix C).** Under `HetAssumption2`
and zero initialization `∀ i j, ξ 0 i j = 0`, every solution of `\eqref{b5}` drives all
agents' states `x(t, i, j)` exponentially to cluster consensus values `xStar_blk i` forming a
least-squares solution `xStar` of `A x = b`, which is an exact solution if and only if
`\hat{y}(t) → 0`. -/
theorem thm2_hetCase1_convergence {G_outer : SimpleGraph (Fin c)} [DecidableRel G_outer.Adj]
    {G_inner : ∀ i : Fin c, SimpleGraph (Fin (c_sub i))} [∀ i, DecidableRel (G_inner i).Adj]
    (A_blk : ∀ i j, Matrix (Fin (m_sub i j)) (Fin (n_blk i)) ℝ)
    (b_blk : ∀ i j, Fin (m_sub i j) → ℝ)
    (colEquiv : (Σ i : Fin c, Fin (n_blk i)) ≃ Fin n)
    (rowEquiv : ∀ i : Fin c, (Σ j : Fin (c_sub i), Fin (m_sub i j)) ≃ Fin m)
    {x : ℝ → ∀ i : Fin c, Fin (c_sub i) → Fin (n_blk i) → ℝ}
    {ξ : ℝ → ∀ (i : Fin c) (j : Fin (c_sub i)), Fin (m_sub i j) → ℝ}
    {z : ℝ → ∀ i : Fin c, Fin (c_sub i) → Fin (n_blk i) → ℝ}
    (hAssump : HetAssumption2 G_outer G_inner)
    (hSol : IsHetCase1Sol G_outer G_inner A_blk b_blk rowEquiv x ξ z)
    (hξ0 : ∀ i j, ξ 0 i j = 0) :
    ∃ xStar_blk : ∀ i : Fin c, Fin (n_blk i) → ℝ,
      let xStar : Fin n → ℝ := fun col ↦ xStar_blk (colEquiv.symm col).1 (colEquiv.symm col).2
      (∃ K α : ℝ, 0 < K ∧ 0 < α ∧ ∀ t : ℝ, 0 ≤ t → ∀ (i : Fin c) (j : Fin (c_sub i)),
        ‖x t i j - xStar_blk i‖ ≤ K * Real.exp (-α * t)) ∧
      (∀ (i : Fin c) (j : Fin (c_sub i)), Tendsto (fun t ↦ x t i j) atTop (𝓝 (xStar_blk i))) ∧
      IsLeastSquaresVector (hetCase1GlobalA A_blk colEquiv rowEquiv)
        (hetCase1GlobalB b_blk rowEquiv) xStar ∧
      ((hetCase1GlobalA A_blk colEquiv rowEquiv *ᵥ xStar = hetCase1GlobalB b_blk rowEquiv) ↔
        Tendsto (hetCase1HatY A_blk b_blk rowEquiv x ξ) atTop (𝓝 0)) := by
  obtain ⟨hG_outer, hG_inner⟩ := hetAssumption2_iff.1 hAssump
  let u := hetCase1State A_blk b_blk rowEquiv x ξ z
  obtain ⟨uStar, huStar_ker, ⟨K₀, α, _, hα, hdecay⟩, htend⟩ :=
    (hetCase1SystemMatrix_isSemistableNondefectiveZero G_outer G_inner A_blk
      rowEquiv).tendsto_atTop_ker ((isHetCase1Sol_iff_compactODE ..).1 hSol)
  obtain ⟨hxHat_ker, hyHat_ker, hu3⟩ := (hetCase1SystemMatrix_mulVec_eq_zero_iff ..).1 huStar_ker
  let xHatStar := uStar ∘ Sum.inl; let yHatStar := uStar ∘ Sum.inr ∘ Sum.inl
  let i₀ := hG_outer.nonempty.some; let j₀ i := (hG_inner i).nonempty.some
  let xStar_blk i k := xHatStar ⟨i, (j₀ i, k)⟩; let yStarCommon r := yHatStar (i₀, r)
  let xStar col := xStar_blk (colEquiv.symm col).1 (colEquiv.symm col).2
  have hxStar_eq (i j) : (fun k ↦ xHatStar ⟨i, (j, k)⟩) = xStar_blk i := funext fun k ↦
    (kronecker_lapMatrix_one_mulVec_eq_zero_iff (hG_inner i) _).1 (funext fun jk ↦ by
      rw [← hetCase1HatL_mulVec_block]; exact congrFun hxHat_ker ⟨i, jk⟩) j (j₀ i) k
  have hyStar_eq (i : Fin c) : (fun r ↦ yHatStar (i, r)) = yStarCommon := funext fun r ↦
    (kronecker_lapMatrix_one_mulVec_eq_zero_iff hG_outer yHatStar).1 hyHat_ker i i₀ r
  have htend_x (i j) : Tendsto (fun t ↦ x t i j) atTop (𝓝 (xStar_blk i)) :=
    tendsto_pi_nhds.2 fun k ↦ by
      simpa [show uStar (Sum.inl ⟨i, (j, k)⟩) = xStar_blk i k from congrFun (hxStar_eq i j) k]
        using (tendsto_pi_nhds.1 htend) (Sum.inl ⟨i, (j, k)⟩)
  have hc_ne : (c : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Fin.pos i₀).ne'
  have hyStar_formula (r : Fin m) : (c : ℝ) * yStarCommon r =
      (hetCase1GlobalA A_blk colEquiv rowEquiv *ᵥ xStar - hetCase1GlobalB b_blk rowEquiv) r := by
    have hLHS : Tendsto (fun t ↦ (∑ i, (hetCase1HatA A_blk rowEquiv *ᵥ hetCase1HatX x t)
        (i, r)) - hetCase1GlobalB b_blk rowEquiv r) atTop (𝓝 ((c : ℝ) * yStarCommon r)) := by
      have hy (i : Fin c) : Tendsto (hetCase1HatY A_blk b_blk rowEquiv x ξ · (i, r)) atTop
          (𝓝 (yStarCommon r)) := by
        simpa [show uStar (Sum.inr (Sum.inl (i, r))) = yStarCommon r from congrFun (hyStar_eq i) r]
          using (tendsto_pi_nhds.1 htend) (Sum.inr (Sum.inl (i, r)))
      simp_rw [← hetCase1_conservation A_blk b_blk rowEquiv hSol hξ0 _ r]
      simpa [Finset.sum_const, nsmul_eq_mul] using
        tendsto_finset_sum_real Finset.univ fun i _ ↦ hy i
    have hRHS : Tendsto (fun t ↦ (∑ i, (hetCase1HatA A_blk rowEquiv *ᵥ hetCase1HatX x t)
        (i, r)) - hetCase1GlobalB b_blk rowEquiv r) atTop (𝓝 ((hetCase1GlobalA A_blk
        colEquiv rowEquiv *ᵥ xStar - hetCase1GlobalB b_blk rowEquiv) r)) := by
      rw [Pi.sub_apply, hetCase1GlobalA_mulVec, Finset.sum_apply]
      refine (tendsto_finset_sum_real Finset.univ fun i _ ↦ ?_).sub tendsto_const_nhds
      rw [show (fun k ↦ xStar (colEquiv ⟨i, k⟩)) = xStar_blk i from funext fun k ↦
        sigma_proj_eq xStar_blk (colEquiv.symm_apply_apply ⟨i, k⟩)]
      simp_rw [hetCase1HatA_mulVec_hatX_apply]
      simpa [Matrix.mulVec, dotProduct] using tendsto_finset_sum_real Finset.univ fun k _ ↦
        tendsto_const_nhds.mul ((tendsto_pi_nhds.1 (htend_x i ((rowEquiv i).symm r).1)) k)
    exact tendsto_nhds_unique hLHS hRHS
  have hres : hetCase1GlobalA A_blk colEquiv rowEquiv *ᵥ xStar - hetCase1GlobalB b_blk rowEquiv =
      (c : ℝ) • yStarCommon := funext fun r ↦ (hyStar_formula r).symm
  have hLS : IsLeastSquaresVector (hetCase1GlobalA A_blk colEquiv rowEquiv)
      (hetCase1GlobalB b_blk rowEquiv) xStar := by
    rw [lemma1_isLeastSquaresVector_iff_normal_eq, hetCase1GlobalA_transpose_mulVec_eq_zero_iff]
    intro i; ext k; have hsum_A : ((hetCase1ClusterA A_blk rowEquiv i)ᵀ *ᵥ yStarCommon) k = 0 := by
      rw [← sum_hetCase1BarA_transpose_mulVec, show (∑ j : Fin (c_sub i),
          ((hetCase1BarA A_blk rowEquiv i)ᵀ *ᵥ yStarCommon) (j, k)) = ∑ j : Fin (c_sub i),
          (hetCase1HatL G_inner *ᵥ (uStar ∘ Sum.inr ∘ Sum.inr)) ⟨i, (j, k)⟩ from
        Finset.sum_congr rfl fun j _ ↦ by
          rw [← hyStar_eq i, ← hetCase1HatA_transpose_mulVec_apply]
          exact sub_eq_zero.1 (congrFun hu3 ⟨i, (j, k)⟩)]
      simp_rw [hetCase1HatL_mulVec_block]; exact sum_kronecker_lapMatrix_one_mulVec_eq_zero _ _ k
    rw [hres, Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul, hsum_A, mul_zero, Pi.zero_apply]
  refine ⟨xStar_blk, ?_, htend_x, hLS, ?_⟩
  · refine ⟨max (K₀ * ‖u 0 - uStar‖) 1, α, by positivity, hα, fun t ht i j ↦
      (pi_norm_le_iff_of_nonneg (by positivity)).2 fun k ↦ (le_trans ?_ ((hdecay t ht).trans
        (by rw [mul_right_comm]; gcongr; exact le_max_left _ _)))⟩
    change ‖u t (Sum.inl ⟨i, (j, k)⟩) - xStar_blk i k‖ ≤ ‖u t - uStar‖
    rw [← congrFun (hxStar_eq i j) k]; exact norm_le_pi_norm (u t - uStar) _
  · have htY : Tendsto (hetCase1HatY A_blk b_blk rowEquiv x ξ) atTop (𝓝 yHatStar) :=
      tendsto_pi_nhds.2 fun ⟨i, r⟩ ↦ (tendsto_pi_nhds.1 htend) (Sum.inr (Sum.inl (i, r)))
    refine ⟨fun hex ↦ ?_, fun ht0 ↦ ?_⟩
    · change hetCase1GlobalA A_blk colEquiv rowEquiv *ᵥ xStar = _ at hex
      simpa [show yHatStar = 0 from funext fun ⟨i, r⟩ ↦ by
        have h := hyStar_formula r; rw [hex, sub_self, Pi.zero_apply, mul_eq_zero] at h
        rw [congrFun (hyStar_eq i) r]; exact h.resolve_left hc_ne] using htY
    · ext r; have hm := (hyStar_formula r).symm
      rw [show yStarCommon r = 0 from congrFun (tendsto_nhds_unique htY ht0) (i₀, r),
        mul_zero] at hm; exact sub_eq_zero.1 (by simpa [Pi.sub_apply] using hm)

end Convergence

end

end Papers.arxiv_2105_09298

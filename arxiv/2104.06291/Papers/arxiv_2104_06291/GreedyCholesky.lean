module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Akil Narayan, Liang Yan, Tao Zhou, "Optimal
   design for kernel interpolation: applications to uncertainty quantification",
   arXiv:2104.06291, https://arxiv.org/abs/2104.06291. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.Matrix.BlockCholesky
public import Papers.arxiv_2104_06291.GradientHermite

import Mathlib.LinearAlgebra.Matrix.SchurComplement

/-!
# Greedy Center Selection via Schur Complements and Incremental Cholesky Updates

This module formalizes Section 3.2 (`\label{sec:methodology}`, lines 251–311) of Akil Narayan,
Liang Yan, and Tao Zhou, *Optimal design for kernel interpolation: applications to uncertainty
quantification* (`arXiv:2104.06291`), establishing the block permutation, Schur complement
determinant objective, Cholesky whitening, incremental Cholesky inverse update,
positive-definiteness preservation, and discrete candidate greedy maximization:

1. **Point-split permutation $\mathbf{P}_{N+1}$**:
   index equivalence `hermitePointSplitEquiv` separating the first $N$ centers from the candidate
   center $z_{\mathrm{new}}$, rectangular permutation matrix `hermitePermutationMatrix`, square
   flattened permutation matrix `hermitePermutationMatrixFlat`, orthogonality
   $\mathbf{P}_{N+1}^{-1} = \mathbf{P}_{N+1}^T$, and conjugation identity
   $\mathbf{P}_{N+1} \mathbf{B}_{N+1} \mathbf{P}_{N+1}^T$.
2. **Block decomposition of $\mathbf{B}(z_1, \dots, z_N, z_{\mathrm{new}})$**:
   cross-covariance block $\mathbf{W}(z_{\mathrm{new}})$ (`hermiteCrossBlock`), self-covariance
   block $\mathbf{B}(z_{\mathrm{new}})$ (`hermiteSelfBlock`), evaluation at zero displacement, and
   the $2 \times 2$ block identity `hermiteDesignMatrix_snoc_reindex_eq_fromBlocks`.
3. **Schur complement determinant identity & greedy objective**:
   `hermiteGreedyObjective`, `hermiteDesignMatrix_snoc_det_eq_mul_greedyObjective`, and
   `hermiteDesignMatrix_snoc_det_le_iff_greedyObjective_le`.
4. **Cholesky rewriting (`\eqref{eq:z-optimization}`)**:
   rewriting $\mathbf{W}^T \mathbf{B}_N^{-1} \mathbf{W} = \mathbf{V}^T \mathbf{V}$ with
   $\mathbf{V} = \mathbf{L}_N^{-1} \mathbf{W}$ for arbitrary invertible Cholesky factors and for
   the canonical `TauCeti.cholesky` factor `hermiteCholeskyFactor`.
5. **Incremental block Cholesky & inverse Cholesky update (`\eqref{eq:schur-complement}`,
   `\eqref{eq:L-update}`)**:
   explicit lower block-triangular Cholesky factor `blockCholeskyHermiteSnoc`, Schur complement
   Cholesky factor `schurCholeskyHermiteSnoc`, reconstruction
   `blockCholesky_hermiteDesignMatrix_snoc_mul_transpose`, and inverse update
   `blockCholesky_hermiteDesignMatrix_snoc_inv`.
6. **Positive-definiteness preservation & discrete candidate greedy selection**:
   Schur complement positive-definiteness characterization `posDef_hermiteDesignMatrix_snoc_iff`
   and finite candidate maximization `exists_greedy_candidate_maximizer` /
   `exists_greedy_candidate_det_maximizer`.

## Main declarations

* `hermitePointSplitEquiv`, `hermitePointSplitEquiv_apply_castSucc`,
  `hermitePointSplitEquiv_apply_last`, `hermitePointSplitEquiv_symm_inl`,
  `hermitePointSplitEquiv_symm_inr`, `hermitePermutationMatrix`,
  `hermitePermutationMatrix_mul_transpose`, `hermitePermutationMatrix_transpose_mul`,
  `hermitePermutationMatrix_conj_eq_reindex`, `hermitePermutationMatrixFlat`,
  `hermitePermutationMatrixFlat_inv_eq_transpose`.
* `hermiteCrossBlock`, `hermiteSelfBlock`, `hermiteSelfBlock_zero_zero`,
  `hermiteSelfBlock_zero_succ`, `hermiteSelfBlock_succ_zero`, `hermiteSelfBlock_succ_succ`,
  `hermiteSelfBlock_zero_succ_of_contDiff`, `hermiteSelfBlock_succ_zero_of_contDiff`,
  `hermiteDesignMatrix_snoc_reindex_eq_fromBlocks`.
* `hermiteGreedyObjective`, `hermiteDesignMatrix_snoc_det_eq_mul_greedyObjective`,
  `hermiteDesignMatrix_snoc_det_le_iff_greedyObjective_le`,
  `hermiteDesignMatrix_snoc_det_lt_iff_greedyObjective_lt`.
* `hermiteCrossBlock_transpose_mul_inv_mul_eq_transpose_mul`,
  `hermiteGreedyObjective_eq_det_sub_transpose_mul`, `hermiteCholeskyFactor`,
  `hermiteCholeskyFactor_mul_transpose`, `hermiteCholeskyFactor_isUnit`,
  `hermiteCholeskyFactor_inv_mul_transpose_inv`, `hermiteGreedyObjective_eq_det_sub_cholesky`.
* `blockCholeskyHermiteSnoc`, `schurCholeskyHermiteSnoc`,
  `blockCholeskyHermiteSnoc_eq_fromBlocks`, `schurCholeskyHermiteSnoc_mul_transpose`,
  `blockCholesky_hermiteDesignMatrix_snoc_mul_transpose`,
  `blockCholesky_hermiteDesignMatrix_snoc_inv`, `blockCholesky_hermiteDesignMatrix_snoc_mul_inv`,
  `blockCholesky_hermiteDesignMatrix_snoc_inv_mul`.
* `posDef_hermiteDesignMatrix_snoc_iff`, `hermiteGreedyObjective_pos_of_posDef`,
  `exists_greedy_candidate_maximizer`, `exists_greedy_candidate_det_maximizer`.

## Source correspondence

`main-arxiv.tex` (`arXiv:2104.06291`, Section 3.2
`\label{sec:methodology}`):
* Lines 270–274 ($\mathbf{P}_{N+1}$ and block form of $\mathbf{B}(z_1, \dots, z_N, z)$):
  `hermitePointSplitEquiv`, `hermitePermutationMatrix`, `hermitePermutationMatrixFlat`,
  `hermiteCrossBlock`, `hermiteSelfBlock`, `hermiteDesignMatrix_snoc_reindex_eq_fromBlocks`.
* Lines 277–285 (Schur complement determinant identity and objective $F(z)$):
  `hermiteGreedyObjective`, `hermiteDesignMatrix_snoc_det_eq_mul_greedyObjective`,
  `hermiteDesignMatrix_snoc_det_le_iff_greedyObjective_le`.
* Lines 288–293 (`\eqref{eq:z-optimization}`, Cholesky rewriting $\mathbf{V} = \mathbf{L}_N^{-1}
  \mathbf{W}(z)$): `hermiteCrossBlock_transpose_mul_inv_mul_eq_transpose_mul`,
  `hermiteGreedyObjective_eq_det_sub_transpose_mul`, `hermiteCholeskyFactor`,
  `hermiteGreedyObjective_eq_det_sub_cholesky`.
* Lines 296–307 (`\eqref{eq:schur-complement}` and `\eqref{eq:L-update}`, incremental block
  Cholesky factor $\mathbf{L}_{N+1}$ and inverse $\mathbf{L}_{N+1}^{-1}$):
  `blockCholeskyHermiteSnoc`, `schurCholeskyHermiteSnoc`,
  `blockCholeskyHermiteSnoc_eq_fromBlocks`, `schurCholeskyHermiteSnoc_mul_transpose`,
  `blockCholesky_hermiteDesignMatrix_snoc_mul_transpose`,
  `blockCholesky_hermiteDesignMatrix_snoc_inv`.
* Line 310 (discrete candidate greedy selection): `posDef_hermiteDesignMatrix_snoc_iff`,
  `exists_greedy_candidate_maximizer`, `exists_greedy_candidate_det_maximizer`.

## Formalization Notes

None.
-/

@[expose] public section

open Matrix Finset
open scoped Topology InnerProductSpace

namespace Papers.arxiv_2104_06291

/-! ### 1. Point-Split Permutation $\mathbf{P}_{N+1}$ -/

section PointSplitPermutation

/-- Index equivalence splitting the $(d + 1)(N + 1)$ derivative-major entries of
$\mathbf{B}(z_1, \dots, z_N, z_{\mathrm{new}})$ into the leading $(d + 1)N$ entries for
$(z_1, \dots, z_N)$ and the trailing $d + 1$ entries for $z_{\mathrm{new}}$ (line 270 of
`arXiv:2104.06291`). -/
def hermitePointSplitEquiv (d N : ℕ) :
    (Fin (d + 1) × Fin (N + 1)) ≃ (Fin (d + 1) × Fin N) ⊕ Fin (d + 1) where
  toFun p := Fin.lastCases (Sum.inr p.1) (fun j' ↦ Sum.inl (p.1, j')) p.2
  invFun := Sum.elim (fun p ↦ (p.1, Fin.castSucc p.2)) (fun m ↦ (m, Fin.last N))
  left_inv p := by
    rcases p with ⟨m, j⟩
    refine Fin.lastCases ?_ ?_ j
    · simp
    · intro j'
      simp
  right_inv x := by
    rcases x with ⟨m, j'⟩ | m
    · simp
    · simp

/-- Action of `hermitePointSplitEquiv` on an existing center index `(m, Fin.castSucc j)`. -/
@[simp]
theorem hermitePointSplitEquiv_apply_castSucc (d N : ℕ) (m : Fin (d + 1)) (j : Fin N) :
    hermitePointSplitEquiv d N (m, Fin.castSucc j) = Sum.inl (m, j) := by
  simp [hermitePointSplitEquiv]

/-- Action of `hermitePointSplitEquiv` on the newly appended center index `(m, Fin.last N)`. -/
@[simp]
theorem hermitePointSplitEquiv_apply_last (d N : ℕ) (m : Fin (d + 1)) :
    hermitePointSplitEquiv d N (m, Fin.last N) = Sum.inr m := by
  simp [hermitePointSplitEquiv]

/-- Inverse of `hermitePointSplitEquiv` on the left summand `Sum.inl p`. -/
@[simp]
theorem hermitePointSplitEquiv_symm_inl (d N : ℕ) (p : Fin (d + 1) × Fin N) :
    (hermitePointSplitEquiv d N).symm (Sum.inl p) = (p.1, Fin.castSucc p.2) :=
  rfl

/-- Inverse of `hermitePointSplitEquiv` on the right summand `Sum.inr m`. -/
@[simp]
theorem hermitePointSplitEquiv_symm_inr (d N : ℕ) (m : Fin (d + 1)) :
    (hermitePointSplitEquiv d N).symm (Sum.inr m) = (m, Fin.last N) :=
  rfl

/-- Block-splitting permutation matrix $\mathbf{P}_{N+1}$ mapping `(Fin (d + 1) × Fin (N + 1))`
entries to `(Fin (d + 1) × Fin N) ⊕ Fin (d + 1)` (line 270 of `arXiv:2104.06291`). -/
def hermitePermutationMatrix (d N : ℕ) :
    Matrix ((Fin (d + 1) × Fin N) ⊕ Fin (d + 1)) (Fin (d + 1) × Fin (N + 1)) ℝ :=
  Matrix.of fun p q ↦ if hermitePointSplitEquiv d N q = p then 1 else 0

/-- Definitional entry formula for `hermitePermutationMatrix`. -/
theorem hermitePermutationMatrix_apply (d N : ℕ)
    (p : (Fin (d + 1) × Fin N) ⊕ Fin (d + 1)) (q : Fin (d + 1) × Fin (N + 1)) :
    hermitePermutationMatrix d N p q =
      if hermitePointSplitEquiv d N q = p then 1 else 0 :=
  rfl

/-- Right orthogonality $\mathbf{P}_{N+1} \mathbf{P}_{N+1}^T = \mathbf{I}$ of the block-splitting
permutation matrix. -/
theorem hermitePermutationMatrix_mul_transpose (d N : ℕ) :
    hermitePermutationMatrix d N * (hermitePermutationMatrix d N)ᵀ = 1 := by
  ext p₁ p₂
  rw [Matrix.mul_apply, Fintype.sum_eq_single ((hermitePointSplitEquiv d N).symm p₁)]
  · simp [hermitePermutationMatrix_apply, Matrix.one_apply]
  · intro q hq
    have hne : hermitePointSplitEquiv d N q ≠ p₁ := by
      intro h
      exact hq ((hermitePointSplitEquiv d N).eq_symm_apply.mpr h)
    simp [hermitePermutationMatrix_apply, hne]

/-- Left orthogonality $\mathbf{P}_{N+1}^T \mathbf{P}_{N+1} = \mathbf{I}$ of the block-splitting
permutation matrix. -/
theorem hermitePermutationMatrix_transpose_mul (d N : ℕ) :
    (hermitePermutationMatrix d N)ᵀ * hermitePermutationMatrix d N = 1 := by
  ext q₁ q₂
  rw [Matrix.mul_apply, Fintype.sum_eq_single (hermitePointSplitEquiv d N q₁)]
  · simp [hermitePermutationMatrix_apply, Matrix.one_apply,
      (hermitePointSplitEquiv d N).injective.eq_iff, eq_comm]
  · intro p hp
    simp [hermitePermutationMatrix_apply, Ne.symm hp]

/-- Conjugating any `(Fin (d + 1) × Fin (N + 1))` matrix $\mathbf{M}$ by $\mathbf{P}_{N+1}$
coincides with reindexing $\mathbf{M}$ along `hermitePointSplitEquiv d N` (line 272 of
`arXiv:2104.06291`). -/
theorem hermitePermutationMatrix_conj_eq_reindex (d N : ℕ)
    (M : Matrix (Fin (d + 1) × Fin (N + 1)) (Fin (d + 1) × Fin (N + 1)) ℝ) :
    hermitePermutationMatrix d N * M * (hermitePermutationMatrix d N)ᵀ =
      M.reindex (hermitePointSplitEquiv d N) (hermitePointSplitEquiv d N) := by
  ext p₁ p₂
  rw [Matrix.mul_apply, Fintype.sum_eq_single ((hermitePointSplitEquiv d N).symm p₂)]
  · rw [Matrix.mul_apply, Fintype.sum_eq_single ((hermitePointSplitEquiv d N).symm p₁)]
    · simp [hermitePermutationMatrix_apply]
    · intro q hq
      have hne : hermitePointSplitEquiv d N q ≠ p₁ := by
        intro h
        exact hq ((hermitePointSplitEquiv d N).eq_symm_apply.mpr h)
      simp [hermitePermutationMatrix_apply, hne]
  · intro q hq
    have hne : hermitePointSplitEquiv d N q ≠ p₂ := by
      intro h
      exact hq ((hermitePointSplitEquiv d N).eq_symm_apply.mpr h)
    simp [hermitePermutationMatrix_apply, hne]

/-- Square $(d + 1)(N + 1) \times (d + 1)(N + 1)$ flattened permutation matrix
$\mathbf{P}_{N+1} \in \mathbb{R}^{(N+1)(d+1) \times (N+1)(d+1)}$ (line 270 of
`arXiv:2104.06291`). -/
def hermitePermutationMatrixFlat (d N : ℕ) :
    Matrix (Fin ((d + 1) * (N + 1))) (Fin ((d + 1) * (N + 1))) ℝ :=
  (hermitePermutationMatrix d N).reindex
    ((finProdFinEquiv.sumCongr (Equiv.refl (Fin (d + 1)))).trans
      (finSumFinEquiv.trans (finCongr (Nat.mul_succ (d + 1) N).symm)))
    finProdFinEquiv

/-- Right orthogonality $\mathbf{P}_{N+1} \mathbf{P}_{N+1}^T = \mathbf{I}$ for the square
flattened permutation matrix. -/
theorem hermitePermutationMatrixFlat_mul_transpose (d N : ℕ) :
    hermitePermutationMatrixFlat d N * (hermitePermutationMatrixFlat d N)ᵀ = 1 := by
  let eRow := (finProdFinEquiv.sumCongr (Equiv.refl (Fin (d + 1)))).trans
    (finSumFinEquiv.trans (finCongr (Nat.mul_succ (d + 1) N).symm))
  change (hermitePermutationMatrix d N).reindex eRow finProdFinEquiv *
      ((hermitePermutationMatrix d N).reindex eRow finProdFinEquiv)ᵀ = 1
  rw [Matrix.transpose_reindex, Matrix.reindex_apply, Matrix.reindex_apply,
    Matrix.submatrix_mul_equiv _ _ _ finProdFinEquiv.symm,
    hermitePermutationMatrix_mul_transpose, Matrix.submatrix_one_equiv]

/-- Left orthogonality $\mathbf{P}_{N+1}^T \mathbf{P}_{N+1} = \mathbf{I}$ for the square
flattened permutation matrix. -/
theorem hermitePermutationMatrixFlat_transpose_mul (d N : ℕ) :
    (hermitePermutationMatrixFlat d N)ᵀ * hermitePermutationMatrixFlat d N = 1 := by
  let eRow := (finProdFinEquiv.sumCongr (Equiv.refl (Fin (d + 1)))).trans
    (finSumFinEquiv.trans (finCongr (Nat.mul_succ (d + 1) N).symm))
  change ((hermitePermutationMatrix d N).reindex eRow finProdFinEquiv)ᵀ *
      (hermitePermutationMatrix d N).reindex eRow finProdFinEquiv = 1
  rw [Matrix.transpose_reindex, Matrix.reindex_apply, Matrix.reindex_apply,
    Matrix.submatrix_mul_equiv _ _ _ eRow.symm,
    hermitePermutationMatrix_transpose_mul, Matrix.submatrix_one_equiv]

/-- Inversion identity $\mathbf{P}_{N+1}^{-1} = \mathbf{P}_{N+1}^T$ for the square flattened
permutation matrix (line 272 of `arXiv:2104.06291`). -/
theorem hermitePermutationMatrixFlat_inv_eq_transpose (d N : ℕ) :
    (hermitePermutationMatrixFlat d N)⁻¹ = (hermitePermutationMatrixFlat d N)ᵀ :=
  Matrix.inv_eq_right_inv (hermitePermutationMatrixFlat_mul_transpose d N)

end PointSplitPermutation

/-! ### 2. Block Decomposition of $\mathbf{B}(z_1, \dots, z_N, z_{\mathrm{new}})$ -/

section BlockDecomposition

/-- Off-diagonal $(d + 1)N \times (d + 1)$ cross-covariance block $\mathbf{W}(z_{\mathrm{new}})$
coupling existing centers $(z_1, \dots, z_N)$ with the candidate center $z_{\mathrm{new}}$
(line 272 of `arXiv:2104.06291`). -/
noncomputable def hermiteCrossBlock {d N : ℕ} (Φ : ℝ → ℝ) (ε : ℝ)
    (z : Fin N → EuclideanSpace ℝ (Fin d)) (zNew : EuclideanSpace ℝ (Fin d)) :
    Matrix (Fin (d + 1) × Fin N) (Fin (d + 1)) ℝ :=
  Matrix.of fun p m ↦
    hermiteBlockEntry Φ ε (Fin.snoc z zNew) p.1 m (Fin.castSucc p.2) (Fin.last N)

/-- Definitional entry formula for `hermiteCrossBlock`. -/
theorem hermiteCrossBlock_apply {d N : ℕ} (Φ : ℝ → ℝ) (ε : ℝ)
    (z : Fin N → EuclideanSpace ℝ (Fin d)) (zNew : EuclideanSpace ℝ (Fin d))
    (p : Fin (d + 1) × Fin N) (m : Fin (d + 1)) :
    hermiteCrossBlock Φ ε z zNew p m =
      hermiteBlockEntry Φ ε (Fin.snoc z zNew) p.1 m (Fin.castSucc p.2) (Fin.last N) :=
  rfl

/-- Diagonal $(d + 1) \times (d + 1)$ self-covariance block $\mathbf{B}(z_{\mathrm{new}})$
associated with a single candidate center $z_{\mathrm{new}}$ (line 272 of `arXiv:2104.06291`). -/
noncomputable def hermiteSelfBlock {d : ℕ} (Φ : ℝ → ℝ) (ε : ℝ)
    (zNew : EuclideanSpace ℝ (Fin d)) : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ :=
  Matrix.of fun m n ↦ hermiteBlockEntry Φ ε ![zNew] m n 0 0

/-- Definitional entry formula for `hermiteSelfBlock`. -/
theorem hermiteSelfBlock_apply {d : ℕ} (Φ : ℝ → ℝ) (ε : ℝ)
    (zNew : EuclideanSpace ℝ (Fin d)) (m n : Fin (d + 1)) :
    hermiteSelfBlock Φ ε zNew m n = hermiteBlockEntry Φ ε ![zNew] m n 0 0 :=
  rfl

/-- Entry $(0, 0)$ of `hermiteSelfBlock` evaluates to $\Phi(0)$. -/
@[simp]
theorem hermiteSelfBlock_zero_zero {d : ℕ} (Φ : ℝ → ℝ) (ε : ℝ)
    (zNew : EuclideanSpace ℝ (Fin d)) :
    hermiteSelfBlock Φ ε zNew 0 0 = Φ 0 := by
  simp [hermiteSelfBlock_apply, radialProfileEval_def]

/-- Entry $(0, n + 1)$ of `hermiteSelfBlock` evaluates to $-\Phi'_n(0)$. -/
@[simp]
theorem hermiteSelfBlock_zero_succ {d : ℕ} (Φ : ℝ → ℝ) (ε : ℝ)
    (zNew : EuclideanSpace ℝ (Fin d)) (n : Fin d) :
    hermiteSelfBlock Φ ε zNew 0 n.succ = -radialPartial₁ Φ ε n 0 := by
  simp [hermiteSelfBlock_apply]

/-- Entry $(m + 1, 0)$ of `hermiteSelfBlock` evaluates to $\Phi'_m(0)$. -/
@[simp]
theorem hermiteSelfBlock_succ_zero {d : ℕ} (Φ : ℝ → ℝ) (ε : ℝ)
    (zNew : EuclideanSpace ℝ (Fin d)) (m : Fin d) :
    hermiteSelfBlock Φ ε zNew m.succ 0 = radialPartial₁ Φ ε m 0 := by
  simp [hermiteSelfBlock_apply]

/-- Entry $(m + 1, n + 1)$ of `hermiteSelfBlock` evaluates to $-\Phi''_{m,n}(0)$. -/
@[simp]
theorem hermiteSelfBlock_succ_succ {d : ℕ} (Φ : ℝ → ℝ) (ε : ℝ)
    (zNew : EuclideanSpace ℝ (Fin d)) (m n : Fin d) :
    hermiteSelfBlock Φ ε zNew m.succ n.succ = -radialPartial₂ Φ ε m n 0 := by
  simp [hermiteSelfBlock_apply]

/-- For a $C^2$ radial profile, oddness of $\Phi'_n$ forces entry $(0, n + 1)$ of
`hermiteSelfBlock` to vanish. -/
theorem hermiteSelfBlock_zero_succ_of_contDiff {d : ℕ} {Φ : ℝ → ℝ} {ε : ℝ}
    (hΦ : ContDiff ℝ 2 (radialProfileEval (d := d) Φ ε))
    (zNew : EuclideanSpace ℝ (Fin d)) (n : Fin d) :
    hermiteSelfBlock Φ ε zNew 0 n.succ = 0 := by
  have hodd := radialPartial₁_neg hΦ n (0 : EuclideanSpace ℝ (Fin d))
  rw [neg_zero] at hodd
  rw [hermiteSelfBlock_zero_succ]
  linarith

/-- For a $C^2$ radial profile, oddness of $\Phi'_m$ forces entry $(m + 1, 0)$ of
`hermiteSelfBlock` to vanish. -/
theorem hermiteSelfBlock_succ_zero_of_contDiff {d : ℕ} {Φ : ℝ → ℝ} {ε : ℝ}
    (hΦ : ContDiff ℝ 2 (radialProfileEval (d := d) Φ ε))
    (zNew : EuclideanSpace ℝ (Fin d)) (m : Fin d) :
    hermiteSelfBlock Φ ε zNew m.succ 0 = 0 := by
  have hodd := radialPartial₁_neg hΦ m (0 : EuclideanSpace ℝ (Fin d))
  rw [neg_zero] at hodd
  rw [hermiteSelfBlock_succ_zero]
  linarith

/-- **$2 \times 2$ block decomposition of $\mathbf{B}(z_1, \dots, z_N, z_{\mathrm{new}})$**
(lines 272–274 of `arXiv:2104.06291`): reindexing the $(N + 1)$-point Hermite design matrix by
`hermitePointSplitEquiv` yields `fromBlocks B_N W Wᵀ B(z_new)`. -/
theorem hermiteDesignMatrix_snoc_reindex_eq_fromBlocks {d N : ℕ} {Φ : ℝ → ℝ} {ε : ℝ}
    (hΦ : ContDiff ℝ 2 (radialProfileEval (d := d) Φ ε))
    (z : Fin N → EuclideanSpace ℝ (Fin d)) (zNew : EuclideanSpace ℝ (Fin d)) :
    (hermiteDesignMatrix Φ ε (Fin.snoc z zNew)).reindex
        (hermitePointSplitEquiv d N) (hermitePointSplitEquiv d N) =
      Matrix.fromBlocks
        (hermiteDesignMatrix Φ ε z)
        (hermiteCrossBlock Φ ε z zNew)
        (hermiteCrossBlock Φ ε z zNew)ᵀ
        (hermiteSelfBlock Φ ε zNew) := by
  ext (p | m) (q | n)
  · simp only [Matrix.reindex_apply, Matrix.submatrix_apply, hermitePointSplitEquiv_symm_inl,
      Matrix.fromBlocks_apply₁₁, hermiteDesignMatrix_apply]
    refine Fin.cases ?_ ?_ p.1 <;> refine Fin.cases ?_ ?_ q.1
    · simp
    · intro n'
      simp
    · intro m'
      simp
    · intro m' n'
      simp
  · simp only [Matrix.reindex_apply, Matrix.submatrix_apply, hermitePointSplitEquiv_symm_inl,
      hermitePointSplitEquiv_symm_inr, Matrix.fromBlocks_apply₁₂, hermiteDesignMatrix_apply,
      hermiteCrossBlock_apply]
  · simp only [Matrix.reindex_apply, Matrix.submatrix_apply, hermitePointSplitEquiv_symm_inr,
      hermitePointSplitEquiv_symm_inl, Matrix.fromBlocks_apply₂₁, Matrix.transpose_apply,
      hermiteCrossBlock_apply]
    exact (hermiteDesignMatrix_isSymm hΦ (Fin.snoc z zNew)).apply
      (q.1, Fin.castSucc q.2) (m, Fin.last N)
  · simp only [Matrix.reindex_apply, Matrix.submatrix_apply, hermitePointSplitEquiv_symm_inr,
      Matrix.fromBlocks_apply₂₂, hermiteDesignMatrix_apply, hermiteSelfBlock_apply]
    refine Fin.cases ?_ ?_ m <;> refine Fin.cases ?_ ?_ n
    · simp
    · intro n'
      simp
    · intro m'
      simp
    · intro m' n'
      simp

end BlockDecomposition

/-! ### 3. Schur Complement Determinant Identity & Greedy Objective -/

section SchurDeterminantObjective

/-- Greedy Schur complement determinant objective
$$F(z_{\mathrm{new}}) := \det\bigl(\mathbf{B}(z_{\mathrm{new}}) -
\mathbf{W}(z_{\mathrm{new}})^T \mathbf{B}_N^{-1} \mathbf{W}(z_{\mathrm{new}})\bigr)$$
from line 284 of `arXiv:2104.06291`. -/
noncomputable def hermiteGreedyObjective {d N : ℕ} (Φ : ℝ → ℝ) (ε : ℝ)
    (z : Fin N → EuclideanSpace ℝ (Fin d)) (zNew : EuclideanSpace ℝ (Fin d)) : ℝ :=
  (hermiteSelfBlock Φ ε zNew -
    (hermiteCrossBlock Φ ε z zNew)ᵀ * (hermiteDesignMatrix Φ ε z)⁻¹ *
      hermiteCrossBlock Φ ε z zNew).det

/-- Definitional unfolding of `hermiteGreedyObjective`. -/
theorem hermiteGreedyObjective_def {d N : ℕ} (Φ : ℝ → ℝ) (ε : ℝ)
    (z : Fin N → EuclideanSpace ℝ (Fin d)) (zNew : EuclideanSpace ℝ (Fin d)) :
    hermiteGreedyObjective Φ ε z zNew =
      (hermiteSelfBlock Φ ε zNew -
        (hermiteCrossBlock Φ ε z zNew)ᵀ * (hermiteDesignMatrix Φ ε z)⁻¹ *
          hermiteCrossBlock Φ ε z zNew).det :=
  rfl

/-- **Schur complement determinant identity** (lines 277–279 of `arXiv:2104.06291`):
whenever $\mathbf{B}_N = \mathbf{B}(z_1, \dots, z_N)$ is positive definite,
$\det \mathbf{B}(z_1, \dots, z_N, z_{\mathrm{new}}) = \det \mathbf{B}_N \cdot
F(z_{\mathrm{new}})$. -/
theorem hermiteDesignMatrix_snoc_det_eq_mul_greedyObjective {d N : ℕ} {Φ : ℝ → ℝ} {ε : ℝ}
    (hΦ : ContDiff ℝ 2 (radialProfileEval (d := d) Φ ε))
    {z : Fin N → EuclideanSpace ℝ (Fin d)} (hBN : (hermiteDesignMatrix Φ ε z).PosDef)
    (zNew : EuclideanSpace ℝ (Fin d)) :
    (hermiteDesignMatrix Φ ε (Fin.snoc z zNew)).det =
      (hermiteDesignMatrix Φ ε z).det * hermiteGreedyObjective Φ ε z zNew := by
  let _ : Invertible (hermiteDesignMatrix Φ ε z) := hBN.isUnit.invertible
  calc
    (hermiteDesignMatrix Φ ε (Fin.snoc z zNew)).det
        = ((hermiteDesignMatrix Φ ε (Fin.snoc z zNew)).reindex
            (hermitePointSplitEquiv d N) (hermitePointSplitEquiv d N)).det :=
          (Matrix.det_reindex_self (hermitePointSplitEquiv d N) _).symm
    _ = (Matrix.fromBlocks
          (hermiteDesignMatrix Φ ε z)
          (hermiteCrossBlock Φ ε z zNew)
          (hermiteCrossBlock Φ ε z zNew)ᵀ
          (hermiteSelfBlock Φ ε zNew)).det := by
          rw [hermiteDesignMatrix_snoc_reindex_eq_fromBlocks hΦ z zNew]
    _ = (hermiteDesignMatrix Φ ε z).det * hermiteGreedyObjective Φ ε z zNew := by
          rw [Matrix.det_fromBlocks₁₁, invOf_eq_nonsing_inv, hermiteGreedyObjective_def]

/-- **Equivalence of determinant comparison and greedy objective comparison** (line 283 of
`arXiv:2104.06291`): when $\mathbf{B}_N$ is positive definite,
$\det \mathbf{B}(z_1, \dots, z_N, z_1') \le \det \mathbf{B}(z_1, \dots, z_N, z_2')$ if and
only if $F(z_1') \le F(z_2')$. -/
theorem hermiteDesignMatrix_snoc_det_le_iff_greedyObjective_le {d N : ℕ} {Φ : ℝ → ℝ} {ε : ℝ}
    (hΦ : ContDiff ℝ 2 (radialProfileEval (d := d) Φ ε))
    {z : Fin N → EuclideanSpace ℝ (Fin d)} (hBN : (hermiteDesignMatrix Φ ε z).PosDef)
    (z₁ z₂ : EuclideanSpace ℝ (Fin d)) :
    (hermiteDesignMatrix Φ ε (Fin.snoc z z₁)).det ≤
        (hermiteDesignMatrix Φ ε (Fin.snoc z z₂)).det ↔
      hermiteGreedyObjective Φ ε z z₁ ≤ hermiteGreedyObjective Φ ε z z₂ := by
  rw [hermiteDesignMatrix_snoc_det_eq_mul_greedyObjective hΦ hBN z₁,
    hermiteDesignMatrix_snoc_det_eq_mul_greedyObjective hΦ hBN z₂,
    mul_le_mul_iff_right₀ hBN.det_pos]

/-- Strict inequality equivalence between $\det \mathbf{B}(z_1, \dots, z_N, z_{\mathrm{new}})$
and the greedy Schur complement objective $F(z_{\mathrm{new}})$. -/
theorem hermiteDesignMatrix_snoc_det_lt_iff_greedyObjective_lt {d N : ℕ} {Φ : ℝ → ℝ} {ε : ℝ}
    (hΦ : ContDiff ℝ 2 (radialProfileEval (d := d) Φ ε))
    {z : Fin N → EuclideanSpace ℝ (Fin d)} (hBN : (hermiteDesignMatrix Φ ε z).PosDef)
    (z₁ z₂ : EuclideanSpace ℝ (Fin d)) :
    (hermiteDesignMatrix Φ ε (Fin.snoc z z₁)).det <
        (hermiteDesignMatrix Φ ε (Fin.snoc z z₂)).det ↔
      hermiteGreedyObjective Φ ε z z₁ < hermiteGreedyObjective Φ ε z z₂ := by
  rw [hermiteDesignMatrix_snoc_det_eq_mul_greedyObjective hΦ hBN z₁,
    hermiteDesignMatrix_snoc_det_eq_mul_greedyObjective hΦ hBN z₂,
    mul_lt_mul_iff_right₀ hBN.det_pos]

end SchurDeterminantObjective

/-! ### 4. Cholesky Rewriting (`\eqref{eq:z-optimization}`) -/

section CholeskyRewriting

/-- Given any invertible factorization $\mathbf{L}_N \mathbf{L}_N^T = \mathbf{B}_N$, the
quadratic term $\mathbf{W}^T \mathbf{B}_N^{-1} \mathbf{W}$ rewrites as $\mathbf{V}^T \mathbf{V}$
where $\mathbf{V} = \mathbf{L}_N^{-1} \mathbf{W}$ (line 292 of `arXiv:2104.06291`). -/
theorem hermiteCrossBlock_transpose_mul_inv_mul_eq_transpose_mul {d N : ℕ} (Φ : ℝ → ℝ) (ε : ℝ)
    (z : Fin N → EuclideanSpace ℝ (Fin d)) (zNew : EuclideanSpace ℝ (Fin d))
    {L_N : Matrix (Fin (d + 1) × Fin N) (Fin (d + 1) × Fin N) ℝ}
    (hLN_unit : IsUnit L_N) (hBN_fac : L_N * L_Nᵀ = hermiteDesignMatrix Φ ε z) :
    let V := L_N⁻¹ * hermiteCrossBlock Φ ε z zNew
    (hermiteCrossBlock Φ ε z zNew)ᵀ * (hermiteDesignMatrix Φ ε z)⁻¹ *
        hermiteCrossBlock Φ ε z zNew =
      Vᵀ * V := by
  intro V
  have hdet : IsUnit L_N.det := (Matrix.isUnit_iff_isUnit_det L_N).mp hLN_unit
  have hmul : L_N * L_N⁻¹ = 1 := Matrix.mul_nonsing_inv L_N hdet
  have hinv : L_N⁻¹ * L_N = 1 := Matrix.nonsing_inv_mul L_N hdet
  have hLT : L_Nᵀ * (L_N⁻¹)ᵀ = 1 := by
    rw [← Matrix.transpose_mul, hinv, Matrix.transpose_one]
  have hBN_inv : (hermiteDesignMatrix Φ ε z)⁻¹ = (L_N⁻¹)ᵀ * L_N⁻¹ := by
    rw [← hBN_fac]
    refine Matrix.inv_eq_right_inv ?_
    calc
      (L_N * L_Nᵀ) * ((L_N⁻¹)ᵀ * L_N⁻¹)
          = L_N * (L_Nᵀ * (L_N⁻¹)ᵀ) * L_N⁻¹ := by simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hLT, Matrix.mul_one, hmul]
  rw [hBN_inv]
  dsimp only [V]
  rw [Matrix.transpose_mul]
  simp only [Matrix.mul_assoc]

/-- Cholesky rewriting of the greedy objective (`\eqref{eq:z-optimization}`, line 292 of
`arXiv:2104.06291`):
$F(z_{\mathrm{new}}) = \det\bigl(\mathbf{B}(z_{\mathrm{new}}) - \mathbf{V}^T \mathbf{V}\bigr)$
with $\mathbf{V} = \mathbf{L}_N^{-1} \mathbf{W}(z_{\mathrm{new}})$. -/
theorem hermiteGreedyObjective_eq_det_sub_transpose_mul {d N : ℕ} (Φ : ℝ → ℝ) (ε : ℝ)
    (z : Fin N → EuclideanSpace ℝ (Fin d)) (zNew : EuclideanSpace ℝ (Fin d))
    {L_N : Matrix (Fin (d + 1) × Fin N) (Fin (d + 1) × Fin N) ℝ}
    (hLN_unit : IsUnit L_N) (hBN_fac : L_N * L_Nᵀ = hermiteDesignMatrix Φ ε z) :
    let V := L_N⁻¹ * hermiteCrossBlock Φ ε z zNew
    hermiteGreedyObjective Φ ε z zNew =
      (hermiteSelfBlock Φ ε zNew - Vᵀ * V).det := by
  intro V
  rw [hermiteGreedyObjective_def,
    hermiteCrossBlock_transpose_mul_inv_mul_eq_transpose_mul Φ ε z zNew hLN_unit hBN_fac]

/-- Canonical lower-triangular Cholesky factor $\mathbf{L}_N$ of $\mathbf{B}_N$ obtained by
transporting `TauCeti.cholesky` along `finProdFinEquiv`. -/
noncomputable def hermiteCholeskyFactor {d N : ℕ} {Φ : ℝ → ℝ} {ε : ℝ}
    {z : Fin N → EuclideanSpace ℝ (Fin d)} (hBN : (hermiteDesignMatrix Φ ε z).PosDef) :
    Matrix (Fin (d + 1) × Fin N) (Fin (d + 1) × Fin N) ℝ :=
  (TauCeti.cholesky
    ⟨⟨(hermiteDesignMatrix Φ ε z).reindex finProdFinEquiv finProdFinEquiv,
      isHermitian_iff_isSelfAdjoint.mp
        (hBN.submatrix finProdFinEquiv.symm.injective).isHermitian⟩,
      hBN.submatrix finProdFinEquiv.symm.injective⟩).1.reindex
    finProdFinEquiv.symm finProdFinEquiv.symm

/-- Cholesky reconstruction $\mathbf{L}_N \mathbf{L}_N^T = \mathbf{B}_N$ for
`hermiteCholeskyFactor`. -/
theorem hermiteCholeskyFactor_mul_transpose {d N : ℕ} {Φ : ℝ → ℝ} {ε : ℝ}
    {z : Fin N → EuclideanSpace ℝ (Fin d)} (hBN : (hermiteDesignMatrix Φ ε z).PosDef) :
    hermiteCholeskyFactor hBN * (hermiteCholeskyFactor hBN)ᵀ = hermiteDesignMatrix Φ ε z := by
  ext p q
  have hmul := (hBN.submatrix finProdFinEquiv.symm.injective).cholesky_mul_transpose
  have hpq := congrFun (congrFun hmul (finProdFinEquiv p)) (finProdFinEquiv q)
  simp only [hermiteCholeskyFactor, Matrix.reindex_apply, Matrix.submatrix_apply,
    Equiv.symm_symm, Equiv.symm_apply_apply, Matrix.mul_apply, Matrix.transpose_apply] at hpq ⊢
  exact ((finProdFinEquiv (m := d + 1) (n := N)).sum_comp
    (fun r ↦ (TauCeti.cholesky
      ⟨⟨(hermiteDesignMatrix Φ ε z).reindex finProdFinEquiv finProdFinEquiv,
        isHermitian_iff_isSelfAdjoint.mp
          (hBN.submatrix finProdFinEquiv.symm.injective).isHermitian⟩,
        hBN.submatrix finProdFinEquiv.symm.injective⟩).1 (finProdFinEquiv p) r *
      (TauCeti.cholesky
        ⟨⟨(hermiteDesignMatrix Φ ε z).reindex finProdFinEquiv finProdFinEquiv,
          isHermitian_iff_isSelfAdjoint.mp
            (hBN.submatrix finProdFinEquiv.symm.injective).isHermitian⟩,
          hBN.submatrix finProdFinEquiv.symm.injective⟩).1 (finProdFinEquiv q) r)).trans
    hpq

/-- Invertibility of the canonical Cholesky factor `hermiteCholeskyFactor hBN`. -/
theorem hermiteCholeskyFactor_isUnit {d N : ℕ} {Φ : ℝ → ℝ} {ε : ℝ}
    {z : Fin N → EuclideanSpace ℝ (Fin d)} (hBN : (hermiteDesignMatrix Φ ε z).PosDef) :
    IsUnit (hermiteCholeskyFactor hBN) := by
  have hBN' : ((hermiteDesignMatrix Φ ε z).reindex finProdFinEquiv finProdFinEquiv).PosDef :=
    hBN.submatrix finProdFinEquiv.symm.injective
  have hunit' : IsUnit
      (TauCeti.cholesky ⟨⟨(hermiteDesignMatrix Φ ε z).reindex finProdFinEquiv finProdFinEquiv,
        isHermitian_iff_isSelfAdjoint.mp hBN'.isHermitian⟩, hBN'⟩).1 :=
    hBN'.cholesky_isPosDiagLowerTriangular.isUnit
  rw [Matrix.isUnit_iff_isUnit_det] at hunit' ⊢
  dsimp only [hermiteCholeskyFactor]
  rw [Matrix.det_reindex_self]
  exact hunit'

/-- Inverse Cholesky factorization $\mathbf{B}_N^{-1} = (\mathbf{L}_N^{-1})^T \mathbf{L}_N^{-1}$
for `hermiteCholeskyFactor hBN`. -/
theorem hermiteCholeskyFactor_inv_mul_transpose_inv {d N : ℕ} {Φ : ℝ → ℝ} {ε : ℝ}
    {z : Fin N → EuclideanSpace ℝ (Fin d)} (hBN : (hermiteDesignMatrix Φ ε z).PosDef) :
    (hermiteDesignMatrix Φ ε z)⁻¹ =
      ((hermiteCholeskyFactor hBN)⁻¹)ᵀ * (hermiteCholeskyFactor hBN)⁻¹ := by
  have hdet : IsUnit (hermiteCholeskyFactor hBN).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp (hermiteCholeskyFactor_isUnit hBN)
  have hmul : hermiteCholeskyFactor hBN * (hermiteCholeskyFactor hBN)⁻¹ = 1 :=
    Matrix.mul_nonsing_inv _ hdet
  have hinv : (hermiteCholeskyFactor hBN)⁻¹ * hermiteCholeskyFactor hBN = 1 :=
    Matrix.nonsing_inv_mul _ hdet
  have hLT : (hermiteCholeskyFactor hBN)ᵀ * ((hermiteCholeskyFactor hBN)⁻¹)ᵀ = 1 := by
    rw [← Matrix.transpose_mul, hinv, Matrix.transpose_one]
  have hgram : hermiteCholeskyFactor hBN * (hermiteCholeskyFactor hBN)ᵀ =
      hermiteDesignMatrix Φ ε z := hermiteCholeskyFactor_mul_transpose hBN
  calc
    (hermiteDesignMatrix Φ ε z)⁻¹
        = (hermiteCholeskyFactor hBN * (hermiteCholeskyFactor hBN)ᵀ)⁻¹ := by rw [hgram]
    _ = ((hermiteCholeskyFactor hBN)⁻¹)ᵀ * (hermiteCholeskyFactor hBN)⁻¹ := by
          refine Matrix.inv_eq_right_inv ?_
          calc
            (hermiteCholeskyFactor hBN * (hermiteCholeskyFactor hBN)ᵀ) *
                (((hermiteCholeskyFactor hBN)⁻¹)ᵀ * (hermiteCholeskyFactor hBN)⁻¹)
                = hermiteCholeskyFactor hBN *
                    ((hermiteCholeskyFactor hBN)ᵀ * ((hermiteCholeskyFactor hBN)⁻¹)ᵀ) *
                    (hermiteCholeskyFactor hBN)⁻¹ := by simp only [Matrix.mul_assoc]
            _ = 1 := by rw [hLT, Matrix.mul_one, hmul]

/-- Canonical Cholesky rewriting of the greedy objective using `hermiteCholeskyFactor hBN`
(`\eqref{eq:z-optimization}`, line 292 of `arXiv:2104.06291`). -/
theorem hermiteGreedyObjective_eq_det_sub_cholesky {d N : ℕ} {Φ : ℝ → ℝ} {ε : ℝ}
    {z : Fin N → EuclideanSpace ℝ (Fin d)} (hBN : (hermiteDesignMatrix Φ ε z).PosDef)
    (zNew : EuclideanSpace ℝ (Fin d)) :
    let V := (hermiteCholeskyFactor hBN)⁻¹ * hermiteCrossBlock Φ ε z zNew
    hermiteGreedyObjective Φ ε z zNew =
      (hermiteSelfBlock Φ ε zNew - Vᵀ * V).det :=
  hermiteGreedyObjective_eq_det_sub_transpose_mul Φ ε z zNew
    (hermiteCholeskyFactor_isUnit hBN) (hermiteCholeskyFactor_mul_transpose hBN)

end CholeskyRewriting

/-! ### 5. Incremental Block Cholesky & Inverse Cholesky Update -/

section IncrementalCholeskyUpdate

/-- Flattening equivalence identifying `(Fin (d + 1) × Fin N) ⊕ Fin (d + 1)` with
`Fin ((d + 1) * N) ⊕ Fin (d + 1)` along `finProdFinEquiv`. -/
def hermiteSplitSumEquiv (d N : ℕ) :
    ((Fin (d + 1) × Fin N) ⊕ Fin (d + 1)) ≃ (Fin ((d + 1) * N) ⊕ Fin (d + 1)) :=
  (finProdFinEquiv (m := d + 1) (n := N)).sumCongr (Equiv.refl (Fin (d + 1)))

@[simp]
private theorem hermiteSplitSumEquiv_inl (d N : ℕ) (p : Fin (d + 1) × Fin N) :
    (hermiteSplitSumEquiv d N)
        (Sum.inl p : (Fin (d + 1) × Fin N) ⊕ Fin (d + 1)) =
      (Sum.inl (finProdFinEquiv p) : Fin ((d + 1) * N) ⊕ Fin (d + 1)) :=
  rfl

@[simp]
private theorem hermiteSplitSumEquiv_inr (d N : ℕ) (m : Fin (d + 1)) :
    (hermiteSplitSumEquiv d N)
        (Sum.inr m : (Fin (d + 1) × Fin N) ⊕ Fin (d + 1)) =
      (Sum.inr m : Fin ((d + 1) * N) ⊕ Fin (d + 1)) :=
  rfl

@[simp]
private theorem hermiteSplitSumEquiv_symm_inl (d N : ℕ) (i : Fin ((d + 1) * N)) :
    (hermiteSplitSumEquiv d N).symm
        (Sum.inl i : Fin ((d + 1) * N) ⊕ Fin (d + 1)) =
      (Sum.inl (finProdFinEquiv.symm i) : (Fin (d + 1) × Fin N) ⊕ Fin (d + 1)) :=
  rfl

@[simp]
private theorem hermiteSplitSumEquiv_symm_inr (d N : ℕ) (m : Fin (d + 1)) :
    (hermiteSplitSumEquiv d N).symm
        (Sum.inr m : Fin ((d + 1) * N) ⊕ Fin (d + 1)) =
      (Sum.inr m : (Fin (d + 1) × Fin N) ⊕ Fin (d + 1)) :=
  rfl

/-- Incremental $2 \times 2$ block Cholesky factor $\mathbf{L}_{N+1}$ of the point-split matrix
$\mathbf{P}_{N+1} \mathbf{B}_{N+1} \mathbf{P}_{N+1}^T$, constructed via `Matrix.blockCholesky`
(lines 296–298 of `arXiv:2104.06291`). -/
noncomputable def blockCholeskyHermiteSnoc {d N : ℕ} {Φ : ℝ → ℝ} {ε : ℝ}
    {z : Fin N → EuclideanSpace ℝ (Fin d)} {zNew : EuclideanSpace ℝ (Fin d)}
    (hBNext : ((hermiteDesignMatrix Φ ε (Fin.snoc z zNew)).reindex
      (hermitePointSplitEquiv d N) (hermitePointSplitEquiv d N)).PosDef) :
    Matrix ((Fin (d + 1) × Fin N) ⊕ Fin (d + 1)) ((Fin (d + 1) × Fin N) ⊕ Fin (d + 1)) ℝ :=
  (@Matrix.blockCholesky ((d + 1) * N) (d + 1)
    (((hermiteDesignMatrix Φ ε (Fin.snoc z zNew)).reindex
      (hermitePointSplitEquiv d N) (hermitePointSplitEquiv d N)).reindex
      (hermiteSplitSumEquiv d N) (hermiteSplitSumEquiv d N))
    (hBNext.submatrix (hermiteSplitSumEquiv d N).symm.injective)).reindex
    (hermiteSplitSumEquiv d N).symm (hermiteSplitSumEquiv d N).symm

/-- Incremental $(d + 1) \times (d + 1)$ Schur-complement Cholesky factor
$\widetilde{\mathbf{L}}(z_{\mathrm{new}})$ (lines 299–302 of `arXiv:2104.06291`). -/
noncomputable def schurCholeskyHermiteSnoc {d N : ℕ} {Φ : ℝ → ℝ} {ε : ℝ}
    {z : Fin N → EuclideanSpace ℝ (Fin d)} {zNew : EuclideanSpace ℝ (Fin d)}
    (hBNext : ((hermiteDesignMatrix Φ ε (Fin.snoc z zNew)).reindex
      (hermitePointSplitEquiv d N) (hermitePointSplitEquiv d N)).PosDef) :
    Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ :=
  (blockCholeskyHermiteSnoc hBNext).toBlocks₂₂

/-- Extracting $\mathbf{B}_N.\mathrm{PosDef}$ from positive definiteness of the permuted
$(N + 1)$-center design matrix. -/
theorem posDef_hermiteDesignMatrix_of_snoc_reindex {d N : ℕ} {Φ : ℝ → ℝ} {ε : ℝ}
    (hΦ : ContDiff ℝ 2 (radialProfileEval (d := d) Φ ε))
    {z : Fin N → EuclideanSpace ℝ (Fin d)} {zNew : EuclideanSpace ℝ (Fin d)}
    (hBNext : ((hermiteDesignMatrix Φ ε (Fin.snoc z zNew)).reindex
      (hermitePointSplitEquiv d N) (hermitePointSplitEquiv d N)).PosDef) :
    (hermiteDesignMatrix Φ ε z).PosDef := by
  have h11 : (((hermiteDesignMatrix Φ ε (Fin.snoc z zNew)).reindex
      (hermitePointSplitEquiv d N) (hermitePointSplitEquiv d N)).toBlocks₁₁).PosDef :=
    hBNext.submatrix Sum.inl_injective
  rw [hermiteDesignMatrix_snoc_reindex_eq_fromBlocks hΦ z zNew,
    Matrix.toBlocks_fromBlocks₁₁] at h11
  exact h11

/-- **Block structure of $\mathbf{L}_{N+1}$** (line 297 of `arXiv:2104.06291`):
$$\mathbf{L}_{N+1} = \begin{pmatrix} \mathbf{L}_N & \mathbf{0} \\ \mathbf{V}^T &
\widetilde{\mathbf{L}} \end{pmatrix}, \qquad
\mathbf{V} = \mathbf{L}_N^{-1} \mathbf{W}(z_{\mathrm{new}}).$$ -/
theorem blockCholeskyHermiteSnoc_eq_fromBlocks {d N : ℕ} {Φ : ℝ → ℝ} {ε : ℝ}
    (hΦ : ContDiff ℝ 2 (radialProfileEval (d := d) Φ ε))
    {z : Fin N → EuclideanSpace ℝ (Fin d)} {zNew : EuclideanSpace ℝ (Fin d)}
    (hBNext : ((hermiteDesignMatrix Φ ε (Fin.snoc z zNew)).reindex
      (hermitePointSplitEquiv d N) (hermitePointSplitEquiv d N)).PosDef) :
    let hBN := posDef_hermiteDesignMatrix_of_snoc_reindex hΦ hBNext
    let L_N := hermiteCholeskyFactor hBN
    let V := L_N⁻¹ * hermiteCrossBlock Φ ε z zNew
    let L_tilde := schurCholeskyHermiteSnoc hBNext
    blockCholeskyHermiteSnoc hBNext = Matrix.fromBlocks L_N 0 Vᵀ L_tilde := by
  intro hBN L_N V L_tilde
  let eSum := hermiteSplitSumEquiv d N
  let hS := hBNext.submatrix eSum.symm.injective
  have hS_blk :
      (((hermiteDesignMatrix Φ ε (Fin.snoc z zNew)).reindex
        (hermitePointSplitEquiv d N) (hermitePointSplitEquiv d N)).reindex eSum eSum) =
      (Matrix.fromBlocks
        (hermiteDesignMatrix Φ ε z)
        (hermiteCrossBlock Φ ε z zNew)
        (hermiteCrossBlock Φ ε z zNew)ᵀ
        (hermiteSelfBlock Φ ε zNew)).reindex eSum eSum := by
    simp [hermiteDesignMatrix_snoc_reindex_eq_fromBlocks hΦ z zNew]
  have hS₁₁_eq :
      (((hermiteDesignMatrix Φ ε (Fin.snoc z zNew)).reindex
        (hermitePointSplitEquiv d N) (hermitePointSplitEquiv d N)).reindex eSum eSum).toBlocks₁₁ =
      (hermiteDesignMatrix Φ ε z).reindex finProdFinEquiv finProdFinEquiv := by
    rw [hS_blk]; ext i j; rfl
  have hS₁₂_eq :
      (((hermiteDesignMatrix Φ ε (Fin.snoc z zNew)).reindex
        (hermitePointSplitEquiv d N) (hermitePointSplitEquiv d N)).reindex eSum eSum).toBlocks₁₂ =
      (hermiteCrossBlock Φ ε z zNew).reindex finProdFinEquiv (Equiv.refl (Fin (d + 1))) := by
    rw [hS_blk]; ext i j; rfl
  have h11 : (blockCholeskyHermiteSnoc hBNext).toBlocks₁₁ = L_N := by
    have htau : (Matrix.blockCholesky hS).toBlocks₁₁ =
        (TauCeti.cholesky
          ⟨⟨(hermiteDesignMatrix Φ ε z).reindex finProdFinEquiv finProdFinEquiv,
            isHermitian_iff_isSelfAdjoint.mp
              (hBN.submatrix finProdFinEquiv.symm.injective).isHermitian⟩,
            hBN.submatrix finProdFinEquiv.symm.injective⟩).1 := by
      rw [Matrix.toBlocks₁₁_blockCholesky]
      exact congrArg Subtype.val (TauCeti.cholesky_congr hS₁₁_eq)
    ext p q
    simp only [blockCholeskyHermiteSnoc, Matrix.toBlocks₁₁, Matrix.reindex_apply,
      Matrix.submatrix_apply, Equiv.symm_symm, hermiteSplitSumEquiv_inl]
    exact congrFun (congrFun htau (finProdFinEquiv p)) (finProdFinEquiv q)
  have h12 : (blockCholeskyHermiteSnoc hBNext).toBlocks₁₂ = 0 := by
    ext p j
    simp only [blockCholeskyHermiteSnoc, Matrix.toBlocks₁₂, Matrix.reindex_apply,
      Matrix.submatrix_apply, Equiv.symm_symm, hermiteSplitSumEquiv_inl, hermiteSplitSumEquiv_inr,
      Matrix.zero_apply]
    exact congrFun (congrFun (Matrix.toBlocks₁₂_blockCholesky hS) (finProdFinEquiv p)) j
  have h21 : (blockCholeskyHermiteSnoc hBNext).toBlocks₂₁ = Vᵀ := by
    have hL₁₁_inv : (Matrix.blockCholesky hS).toBlocks₁₁⁻¹ =
        L_N⁻¹.reindex finProdFinEquiv finProdFinEquiv := by
      have hL₁₁ : (Matrix.blockCholesky hS).toBlocks₁₁ =
          L_N.reindex finProdFinEquiv finProdFinEquiv := by
        rw [← h11]
        ext i j
        simp only [blockCholeskyHermiteSnoc, Matrix.toBlocks₁₁, Matrix.reindex_apply,
          Matrix.submatrix_apply, Matrix.of_apply, Equiv.symm_symm, hermiteSplitSumEquiv_inl,
          finProdFinEquiv.apply_symm_apply]
      rw [hL₁₁, Matrix.inv_reindex]
    have hinner : (Matrix.blockCholesky hS).toBlocks₁₁⁻¹ *
        (((hermiteDesignMatrix Φ ε (Fin.snoc z zNew)).reindex
          (hermitePointSplitEquiv d N) (hermitePointSplitEquiv d N)).reindex eSum eSum).toBlocks₁₂ =
        V.reindex finProdFinEquiv (Equiv.refl (Fin (d + 1))) := by
      rw [hL₁₁_inv, hS₁₂_eq]
      ext i j
      simp only [V, Matrix.reindex_apply, Matrix.mul_apply, Equiv.refl_symm, Equiv.refl_apply,
        Matrix.submatrix_apply]
      exact (finProdFinEquiv (m := d + 1) (n := N)).symm.sum_comp
        (fun p ↦ L_N⁻¹ (finProdFinEquiv.symm i) p * hermiteCrossBlock Φ ε z zNew p j)
    have hbc21 : (Matrix.blockCholesky hS).toBlocks₂₁ =
        ((Matrix.blockCholesky hS).toBlocks₁₁⁻¹ *
          (((hermiteDesignMatrix Φ ε (Fin.snoc z zNew)).reindex
            (hermitePointSplitEquiv d N) (hermitePointSplitEquiv d N)).reindex
            eSum eSum).toBlocks₁₂)ᵀ := by
      conv_lhs => rw [Matrix.blockCholesky_eq_fromBlocks hS, Matrix.toBlocks_fromBlocks₂₁]
      rfl
    ext m p
    have hp := congrFun (congrFun hbc21 m) (finProdFinEquiv p)
    rw [hinner] at hp
    simpa [blockCholeskyHermiteSnoc, Matrix.toBlocks₂₁, V] using hp
  have h22 : (blockCholeskyHermiteSnoc hBNext).toBlocks₂₂ = L_tilde := rfl
  conv_lhs => rw [← Matrix.fromBlocks_toBlocks (blockCholeskyHermiteSnoc hBNext)]
  rw [h11, h12, h21, h22]

/-- **Schur complement Cholesky identity** (`\eqref{eq:schur-complement}`, lines 300–302 of
`arXiv:2104.06291`):
$$\widetilde{\mathbf{L}} \widetilde{\mathbf{L}}^T = \mathbf{B}(z_{\mathrm{new}}) -
\mathbf{V}^T \mathbf{V}, \qquad
\mathbf{V} = \mathbf{L}_N^{-1} \mathbf{W}(z_{\mathrm{new}}).$$ -/
theorem schurCholeskyHermiteSnoc_mul_transpose {d N : ℕ} {Φ : ℝ → ℝ} {ε : ℝ}
    (hΦ : ContDiff ℝ 2 (radialProfileEval (d := d) Φ ε))
    {z : Fin N → EuclideanSpace ℝ (Fin d)} {zNew : EuclideanSpace ℝ (Fin d)}
    (hBNext : ((hermiteDesignMatrix Φ ε (Fin.snoc z zNew)).reindex
      (hermitePointSplitEquiv d N) (hermitePointSplitEquiv d N)).PosDef) :
    let hBN := posDef_hermiteDesignMatrix_of_snoc_reindex hΦ hBNext
    let L_N := hermiteCholeskyFactor hBN
    let V := L_N⁻¹ * hermiteCrossBlock Φ ε z zNew
    let L_tilde := schurCholeskyHermiteSnoc hBNext
    L_tilde * L_tildeᵀ = hermiteSelfBlock Φ ε zNew - Vᵀ * V := by
  intro hBN L_N V L_tilde
  let eSum := hermiteSplitSumEquiv d N
  let hS := hBNext.submatrix eSum.symm.injective
  have hL_tilde_eq : L_tilde = (Matrix.blockCholesky hS).toBlocks₂₂ := by
    ext i j
    simp [L_tilde, schurCholeskyHermiteSnoc, blockCholeskyHermiteSnoc, Matrix.toBlocks₂₂]
  have hschur :
      (((hermiteDesignMatrix Φ ε (Fin.snoc z zNew)).reindex
          (hermitePointSplitEquiv d N) (hermitePointSplitEquiv d N)).reindex eSum eSum).toBlocks₂₂ -
        (((hermiteDesignMatrix Φ ε (Fin.snoc z zNew)).reindex
          (hermitePointSplitEquiv d N) (hermitePointSplitEquiv d N)).reindex eSum eSum).toBlocks₂₁ *
        (((hermiteDesignMatrix Φ ε (Fin.snoc z zNew)).reindex
          (hermitePointSplitEquiv d N) (hermitePointSplitEquiv d N)).reindex
          eSum eSum).toBlocks₁₁⁻¹ *
        (((hermiteDesignMatrix Φ ε (Fin.snoc z zNew)).reindex
          (hermitePointSplitEquiv d N) (hermitePointSplitEquiv d N)).reindex eSum eSum).toBlocks₁₂ =
      L_tilde * L_tildeᵀ := by
    rw [hL_tilde_eq]
    exact Matrix.schurComplement_eq_blockCholesky_botRight hS
  have hS_blk :
      (((hermiteDesignMatrix Φ ε (Fin.snoc z zNew)).reindex
        (hermitePointSplitEquiv d N) (hermitePointSplitEquiv d N)).reindex eSum eSum) =
      (Matrix.fromBlocks
        (hermiteDesignMatrix Φ ε z)
        (hermiteCrossBlock Φ ε z zNew)
        (hermiteCrossBlock Φ ε z zNew)ᵀ
        (hermiteSelfBlock Φ ε zNew)).reindex eSum eSum := by
    simp [hermiteDesignMatrix_snoc_reindex_eq_fromBlocks hΦ z zNew]
  have hS₁₁_eq :
      (((hermiteDesignMatrix Φ ε (Fin.snoc z zNew)).reindex
        (hermitePointSplitEquiv d N) (hermitePointSplitEquiv d N)).reindex eSum eSum).toBlocks₁₁ =
      (hermiteDesignMatrix Φ ε z).reindex finProdFinEquiv finProdFinEquiv := by
    rw [hS_blk]; ext i j; rfl
  have hS₂₁_eq :
      (((hermiteDesignMatrix Φ ε (Fin.snoc z zNew)).reindex
        (hermitePointSplitEquiv d N) (hermitePointSplitEquiv d N)).reindex eSum eSum).toBlocks₂₁ =
      (hermiteCrossBlock Φ ε z zNew)ᵀ.reindex (Equiv.refl (Fin (d + 1))) finProdFinEquiv := by
    rw [hS_blk]; ext i j; rfl
  have hS₁₂_eq :
      (((hermiteDesignMatrix Φ ε (Fin.snoc z zNew)).reindex
        (hermitePointSplitEquiv d N) (hermitePointSplitEquiv d N)).reindex eSum eSum).toBlocks₁₂ =
      (hermiteCrossBlock Φ ε z zNew).reindex finProdFinEquiv (Equiv.refl (Fin (d + 1))) := by
    rw [hS_blk]; ext i j; rfl
  have hS₂₂_eq :
      (((hermiteDesignMatrix Φ ε (Fin.snoc z zNew)).reindex
        (hermitePointSplitEquiv d N) (hermitePointSplitEquiv d N)).reindex eSum eSum).toBlocks₂₂ =
      hermiteSelfBlock Φ ε zNew := by
    rw [hS_blk]; ext i j; rfl
  have hquad :
      (((hermiteDesignMatrix Φ ε (Fin.snoc z zNew)).reindex
          (hermitePointSplitEquiv d N) (hermitePointSplitEquiv d N)).reindex eSum eSum).toBlocks₂₁ *
        (((hermiteDesignMatrix Φ ε (Fin.snoc z zNew)).reindex
          (hermitePointSplitEquiv d N) (hermitePointSplitEquiv d N)).reindex
          eSum eSum).toBlocks₁₁⁻¹ *
        (((hermiteDesignMatrix Φ ε (Fin.snoc z zNew)).reindex
          (hermitePointSplitEquiv d N) (hermitePointSplitEquiv d N)).reindex eSum eSum).toBlocks₁₂ =
      (hermiteCrossBlock Φ ε z zNew)ᵀ * (hermiteDesignMatrix Φ ε z)⁻¹ *
        hermiteCrossBlock Φ ε z zNew := by
    rw [hS₂₁_eq, hS₁₁_eq, hS₁₂_eq, Matrix.inv_reindex]
    ext i j
    simp only [Matrix.reindex_apply, Matrix.mul_apply, Equiv.refl_symm, Equiv.refl_apply,
      Matrix.submatrix_apply]
    refine ((finProdFinEquiv (m := d + 1) (n := N)).symm.sum_comp
      (fun k ↦ (∑ p : Fin ((d + 1) * N),
        (hermiteCrossBlock Φ ε z zNew)ᵀ i (finProdFinEquiv.symm p) *
          (hermiteDesignMatrix Φ ε z)⁻¹ (finProdFinEquiv.symm p) k) *
        hermiteCrossBlock Φ ε z zNew k j)).trans ?_
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    congr 1
    exact (finProdFinEquiv (m := d + 1) (n := N)).symm.sum_comp
      (fun p ↦ (hermiteCrossBlock Φ ε z zNew)ᵀ i p * (hermiteDesignMatrix Φ ε z)⁻¹ p k)
  rw [← hschur, hS₂₂_eq, hquad,
    hermiteCrossBlock_transpose_mul_inv_mul_eq_transpose_mul Φ ε z zNew
      (hermiteCholeskyFactor_isUnit hBN) (hermiteCholeskyFactor_mul_transpose hBN)]

/-- **Incremental Cholesky factorization identity** (line 296 of `arXiv:2104.06291`):
$$\mathbf{L}_{N+1} \mathbf{L}_{N+1}^T =
\mathbf{P}_{N+1} \mathbf{B}(z_1, \dots, z_N, z_{\mathrm{new}}) \mathbf{P}_{N+1}^T.$$ -/
theorem blockCholesky_hermiteDesignMatrix_snoc_mul_transpose {d N : ℕ} {Φ : ℝ → ℝ} {ε : ℝ}
    {z : Fin N → EuclideanSpace ℝ (Fin d)} {zNew : EuclideanSpace ℝ (Fin d)}
    (hBNext : ((hermiteDesignMatrix Φ ε (Fin.snoc z zNew)).reindex
      (hermitePointSplitEquiv d N) (hermitePointSplitEquiv d N)).PosDef) :
    blockCholeskyHermiteSnoc hBNext * (blockCholeskyHermiteSnoc hBNext)ᵀ =
      hermitePermutationMatrix d N * hermiteDesignMatrix Φ ε (Fin.snoc z zNew) *
        (hermitePermutationMatrix d N)ᵀ := by
  ext x y
  let eSum := hermiteSplitSumEquiv d N
  let hS := hBNext.submatrix eSum.symm.injective
  have hxy := congrFun (congrFun (Matrix.blockCholesky_mul_transpose hS) (eSum x)) (eSum y)
  rw [hermitePermutationMatrix_conj_eq_reindex]
  simp only [blockCholeskyHermiteSnoc, Matrix.reindex_apply, Matrix.submatrix_apply,
    Equiv.symm_symm, Equiv.symm_apply_apply, Matrix.mul_apply, Matrix.transpose_apply] at hxy ⊢
  exact (eSum.sum_comp
    (fun k ↦ Matrix.blockCholesky hS (eSum x) k * Matrix.blockCholesky hS (eSum y) k)).trans
    hxy

/-- Invertibility of the incremental block Cholesky factor `blockCholeskyHermiteSnoc hBNext`. -/
theorem isUnit_blockCholeskyHermiteSnoc {d N : ℕ} {Φ : ℝ → ℝ} {ε : ℝ}
    {z : Fin N → EuclideanSpace ℝ (Fin d)} {zNew : EuclideanSpace ℝ (Fin d)}
    (hBNext : ((hermiteDesignMatrix Φ ε (Fin.snoc z zNew)).reindex
      (hermitePointSplitEquiv d N) (hermitePointSplitEquiv d N)).PosDef) :
    IsUnit (blockCholeskyHermiteSnoc hBNext) := by
  have hunit := @Matrix.isUnit_blockCholesky ((d + 1) * N) (d + 1)
    (((hermiteDesignMatrix Φ ε (Fin.snoc z zNew)).reindex
      (hermitePointSplitEquiv d N) (hermitePointSplitEquiv d N)).reindex
      (hermiteSplitSumEquiv d N) (hermiteSplitSumEquiv d N))
    (hBNext.submatrix (hermiteSplitSumEquiv d N).symm.injective)
  rw [Matrix.isUnit_iff_isUnit_det] at hunit ⊢
  dsimp only [blockCholeskyHermiteSnoc]
  rw [Matrix.det_reindex_self]
  exact hunit

/-- **Incremental inverse Cholesky update** (`\eqref{eq:L-update}`, lines 304–307 of
`arXiv:2104.06291`):
$$\mathbf{L}_{N+1}^{-1} = \begin{pmatrix} \mathbf{L}_N^{-1} & \mathbf{0} \\
-\widetilde{\mathbf{L}}^{-1} \mathbf{V}^T \mathbf{L}_N^{-1} & \widetilde{\mathbf{L}}^{-1}
\end{pmatrix}.$$ -/
theorem blockCholesky_hermiteDesignMatrix_snoc_inv {d N : ℕ} {Φ : ℝ → ℝ} {ε : ℝ}
    (hΦ : ContDiff ℝ 2 (radialProfileEval (d := d) Φ ε))
    {z : Fin N → EuclideanSpace ℝ (Fin d)} {zNew : EuclideanSpace ℝ (Fin d)}
    (hBNext : ((hermiteDesignMatrix Φ ε (Fin.snoc z zNew)).reindex
      (hermitePointSplitEquiv d N) (hermitePointSplitEquiv d N)).PosDef) :
    let hBN := posDef_hermiteDesignMatrix_of_snoc_reindex hΦ hBNext
    let L_N := hermiteCholeskyFactor hBN
    let V := L_N⁻¹ * hermiteCrossBlock Φ ε z zNew
    let L_tilde := schurCholeskyHermiteSnoc hBNext
    (blockCholeskyHermiteSnoc hBNext)⁻¹ =
      Matrix.fromBlocks L_N⁻¹ 0 (-(L_tilde⁻¹ * Vᵀ * L_N⁻¹)) L_tilde⁻¹ := by
  intro hBN L_N V L_tilde
  let eSum := hermiteSplitSumEquiv d N
  let hS := hBNext.submatrix eSum.symm.injective
  have hfac := blockCholeskyHermiteSnoc_eq_fromBlocks hΦ hBNext
  dsimp only at hfac
  have hL₁₁_unit : IsUnit L_N := hermiteCholeskyFactor_isUnit hBN
  have hL₂₂_unit : IsUnit L_tilde := by
    have h22 : L_tilde = (Matrix.blockCholesky hS).toBlocks₂₂ := by
      ext i j
      simp [L_tilde, schurCholeskyHermiteSnoc, blockCholeskyHermiteSnoc, Matrix.toBlocks₂₂]
    rw [h22]
    exact (Matrix.PosDef.cholesky_isPosDiagLowerTriangular _).isUnit
  rw [hfac]
  exact Matrix.inv_fromBlocks_zero₁₂_of_isUnit_iff _ _ _ (iff_of_true hL₁₁_unit hL₂₂_unit)

/-- Right-inverse identity $\mathbf{L}_{N+1} \mathbf{L}_{N+1}^{-1} = \mathbf{I}$ for the
incremental block Cholesky factor. -/
theorem blockCholesky_hermiteDesignMatrix_snoc_mul_inv {d N : ℕ} {Φ : ℝ → ℝ} {ε : ℝ}
    {z : Fin N → EuclideanSpace ℝ (Fin d)} {zNew : EuclideanSpace ℝ (Fin d)}
    (hBNext : ((hermiteDesignMatrix Φ ε (Fin.snoc z zNew)).reindex
      (hermitePointSplitEquiv d N) (hermitePointSplitEquiv d N)).PosDef) :
    blockCholeskyHermiteSnoc hBNext * (blockCholeskyHermiteSnoc hBNext)⁻¹ = 1 :=
  Matrix.mul_nonsing_inv _
    ((Matrix.isUnit_iff_isUnit_det _).mp (isUnit_blockCholeskyHermiteSnoc hBNext))

/-- Left-inverse identity $\mathbf{L}_{N+1}^{-1} \mathbf{L}_{N+1} = \mathbf{I}$ for the
incremental block Cholesky factor. -/
theorem blockCholesky_hermiteDesignMatrix_snoc_inv_mul {d N : ℕ} {Φ : ℝ → ℝ} {ε : ℝ}
    {z : Fin N → EuclideanSpace ℝ (Fin d)} {zNew : EuclideanSpace ℝ (Fin d)}
    (hBNext : ((hermiteDesignMatrix Φ ε (Fin.snoc z zNew)).reindex
      (hermitePointSplitEquiv d N) (hermitePointSplitEquiv d N)).PosDef) :
    (blockCholeskyHermiteSnoc hBNext)⁻¹ * blockCholeskyHermiteSnoc hBNext = 1 :=
  Matrix.nonsing_inv_mul _
    ((Matrix.isUnit_iff_isUnit_det _).mp (isUnit_blockCholeskyHermiteSnoc hBNext))

end IncrementalCholeskyUpdate

/-! ### 6. Positive-Definiteness Preservation & Discrete Candidate Greedy Selection -/

section DiscreteGreedySelection

/-- **Positive-definiteness preservation along a greedy center step**: given
$\mathbf{B}_N.\mathrm{PosDef}$, the augmented Hermite design matrix
$\mathbf{B}(z_1, \dots, z_N, z_{\mathrm{new}})$ is positive definite if and only if the
$(d + 1) \times (d + 1)$ Schur complement $\mathbf{B}(z_{\mathrm{new}}) -
\mathbf{W}(z_{\mathrm{new}})^T \mathbf{B}_N^{-1} \mathbf{W}(z_{\mathrm{new}})$ is positive
definite. -/
theorem posDef_hermiteDesignMatrix_snoc_iff {d N : ℕ} {Φ : ℝ → ℝ} {ε : ℝ}
    (hΦ : ContDiff ℝ 2 (radialProfileEval (d := d) Φ ε))
    {z : Fin N → EuclideanSpace ℝ (Fin d)} (hBN : (hermiteDesignMatrix Φ ε z).PosDef)
    (zNew : EuclideanSpace ℝ (Fin d)) :
    (hermiteDesignMatrix Φ ε (Fin.snoc z zNew)).PosDef ↔
      (hermiteSelfBlock Φ ε zNew -
        (hermiteCrossBlock Φ ε z zNew)ᵀ * (hermiteDesignMatrix Φ ε z)⁻¹ *
          hermiteCrossBlock Φ ε z zNew).PosDef := by
  have hreindex : (hermiteDesignMatrix Φ ε (Fin.snoc z zNew)).PosDef ↔
      ((hermiteDesignMatrix Φ ε (Fin.snoc z zNew)).reindex
        (hermitePointSplitEquiv d N) (hermitePointSplitEquiv d N)).PosDef := by
    refine ⟨fun h ↦ h.submatrix (hermitePointSplitEquiv d N).symm.injective, fun h ↦ ?_⟩
    have hback : hermiteDesignMatrix Φ ε (Fin.snoc z zNew) =
        ((hermiteDesignMatrix Φ ε (Fin.snoc z zNew)).reindex
          (hermitePointSplitEquiv d N) (hermitePointSplitEquiv d N)).reindex
          (hermitePointSplitEquiv d N).symm (hermitePointSplitEquiv d N).symm := by
      ext p q
      simp
    rw [hback]
    exact h.submatrix (hermitePointSplitEquiv d N).injective
  rw [hreindex, hermiteDesignMatrix_snoc_reindex_eq_fromBlocks hΦ z zNew,
    ← Matrix.conjTranspose_eq_transpose_of_trivial (hermiteCrossBlock Φ ε z zNew),
    Matrix.posDef_fromBlocks_iff, and_iff_right hBN]

/-- Positivity of the greedy Schur complement objective $F(z_{\mathrm{new}}) > 0$ whenever
$\mathbf{B}(z_1, \dots, z_N, z_{\mathrm{new}})$ is positive definite. -/
theorem hermiteGreedyObjective_pos_of_posDef {d N : ℕ} {Φ : ℝ → ℝ} {ε : ℝ}
    (hΦ : ContDiff ℝ 2 (radialProfileEval (d := d) Φ ε))
    {z : Fin N → EuclideanSpace ℝ (Fin d)} (hBN : (hermiteDesignMatrix Φ ε z).PosDef)
    {zNew : EuclideanSpace ℝ (Fin d)}
    (hBNext : (hermiteDesignMatrix Φ ε (Fin.snoc z zNew)).PosDef) :
    0 < hermiteGreedyObjective Φ ε z zNew :=
  ((posDef_hermiteDesignMatrix_snoc_iff hΦ hBN zNew).mp hBNext).det_pos

/-- **Existence of a discrete candidate greedy maximizer** (line 310 of `arXiv:2104.06291`):
for any nonempty finite candidate set $C \subset \mathbb{R}^d$, there exists
$z_{\mathrm{next}} \in C$ maximizing the Schur complement objective
$F(z) = \det(\mathbf{B}(z) - \mathbf{W}(z)^T \mathbf{B}_N^{-1} \mathbf{W}(z))$ over $C$. -/
theorem exists_greedy_candidate_maximizer {d N : ℕ} (Φ : ℝ → ℝ) (ε : ℝ)
    (z : Fin N → EuclideanSpace ℝ (Fin d))
    {C : Finset (EuclideanSpace ℝ (Fin d))} (hC : C.Nonempty) :
    ∃ zNext ∈ C, ∀ w ∈ C,
      hermiteGreedyObjective Φ ε z w ≤ hermiteGreedyObjective Φ ε z zNext :=
  Finset.exists_max_image C (hermiteGreedyObjective Φ ε z) hC

/-- **Existence of a discrete candidate determinant maximizer** (lines 283 and 310 of
`arXiv:2104.06291`): when $\mathbf{B}_N$ is positive definite, any maximizer of
`hermiteGreedyObjective Φ ε z` on a nonempty finite candidate set $C$ simultaneously maximizes
$\det \mathbf{B}(z_1, \dots, z_N, w)$ over $w \in C$. -/
theorem exists_greedy_candidate_det_maximizer {d N : ℕ} {Φ : ℝ → ℝ} {ε : ℝ}
    (hΦ : ContDiff ℝ 2 (radialProfileEval (d := d) Φ ε))
    {z : Fin N → EuclideanSpace ℝ (Fin d)} (hBN : (hermiteDesignMatrix Φ ε z).PosDef)
    {C : Finset (EuclideanSpace ℝ (Fin d))} (hC : C.Nonempty) :
    ∃ zNext ∈ C, ∀ w ∈ C,
      (hermiteDesignMatrix Φ ε (Fin.snoc z w)).det ≤
        (hermiteDesignMatrix Φ ε (Fin.snoc z zNext)).det := by
  obtain ⟨zNext, hzNext, hmax⟩ := exists_greedy_candidate_maximizer Φ ε z hC
  refine ⟨zNext, hzNext, fun w hw ↦ ?_⟩
  exact (hermiteDesignMatrix_snoc_det_le_iff_greedyObjective_le hΦ hBN w zNext).mpr (hmax w hw)

end DiscreteGreedySelection

/-! ### 7. Concrete Non-Vacuity Witness ($d = 1, N = 2$ Gaussian RBF) -/

section GreedyWitness

/-- Concrete $d = 1, N = 2$ non-vacuity witness on `gaussian1DNodes`: the self-covariance block
of the $1\mathrm{D}$ unit-scale Gaussian RBF at any candidate node $z_{\mathrm{new}}$ equals
$\mathrm{diag}(1, 2)$, and the Schur determinant factorization holds with positive base
determinant. -/
theorem gaussian1D_greedy_step_witness (zNew : EuclideanSpace ℝ (Fin 1)) :
    hermiteSelfBlock gaussianRBF 1 zNew = diagonal ![1, 2] ∧
      0 < (hermiteDesignMatrix gaussianRBF 1 gaussian1DNodes).det ∧
      (hermiteDesignMatrix gaussianRBF 1 (Fin.snoc gaussian1DNodes zNew)).det =
        (hermiteDesignMatrix gaussianRBF 1 gaussian1DNodes).det *
          hermiteGreedyObjective gaussianRBF 1 gaussian1DNodes zNew := by
  have hself : hermiteSelfBlock gaussianRBF 1 zNew = diagonal ![1, 2] := by
    ext i j
    fin_cases i <;> fin_cases j
    · simp [hermiteSelfBlock_zero_zero, gaussianRBF_def]
    · change hermiteSelfBlock gaussianRBF 1 zNew 0 (Fin.succ 0) = diagonal ![1, 2] 0 (Fin.succ 0)
      rw [hermiteSelfBlock_zero_succ, gaussian1D_radialPartial₁]
      simp
    · change hermiteSelfBlock gaussianRBF 1 zNew (Fin.succ 0) 0 = diagonal ![1, 2] (Fin.succ 0) 0
      rw [hermiteSelfBlock_succ_zero, gaussian1D_radialPartial₁]
      simp
    · change hermiteSelfBlock gaussianRBF 1 zNew (Fin.succ 0) (Fin.succ 0) =
        diagonal ![1, 2] (Fin.succ 0) (Fin.succ 0)
      rw [hermiteSelfBlock_succ_succ, gaussian1D_radialPartial₂]
      simp
  exact ⟨hself, gaussian1DHermiteMatrix_posDef.det_pos,
    hermiteDesignMatrix_snoc_det_eq_mul_greedyObjective
      contDiff_gaussian1D_radialProfileEval gaussian1DHermiteMatrix_posDef zNew⟩

end GreedyWitness

end Papers.arxiv_2104_06291

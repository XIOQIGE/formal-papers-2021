module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Akil Narayan, Liang Yan, Tao Zhou, "Optimal
   design for kernel interpolation: applications to uncertainty quantification",
   arXiv:2104.06291v1, https://arxiv.org/abs/2104.06291v1. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2104_06291.GreedyCholesky

import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Permuted Block Cholesky Recursion, Counterexample, and Point-Major Closure

This module complements `Papers.arxiv_2104_06291.GreedyCholesky` for Section 3.2
(Eqs. (9)–(11)) of Akil Narayan, Liang Yan, and Tao Zhou, *Optimal
design for kernel interpolation: applications to uncertainty quantification* (`arXiv:2104.06291v1`):

1. **Lower-triangularity of canonical Cholesky factors**:
   `hermiteCholeskyFactor_reindex_isPosDiagLowerTriangular` and
   `blockCholeskyHermiteSnoc_reindex_isPosDiagLowerTriangular` certify that the reindexed
   Cholesky factors constructed in `GreedyCholesky` satisfy `Matrix.IsPosDiagLowerTriangular`.
2. **Permutation-consistency counterexample for Section 3.2 (Eqs. (9)–(11)) of `main-arxiv.tex`**:
   the source writes $\mathbf{P}_N \mathbf{B}_N \mathbf{P}_N^T = \mathbf{L}_N \mathbf{L}_N^T$
   while setting $\mathbf{V} := \mathbf{L}_N^{-1} \mathbf{W}(z)$ without applying $\mathbf{P}_N$
   to $\mathbf{W}(z)$. On the $d = 1, N = 2$ Gaussian RBF witness `gaussian1DNodes` at
   $z_{\mathrm{new}} = z_0 = 0$:
   * `hermitePermutationMatrixFlat_two_conj_ne_self_witness` proves
     $(\mathbf{P}_2 \mathbf{B}_2 \mathbf{P}_2^T)_{1,1} = 2 \neq 1 = (\mathbf{B}_2)_{1,1}$;
   * `permutedCholesky_unpermutedV_ne_greedyObjective_witness` proves that for *every* invertible
     factor $\mathbf{L}_2$ of $\mathbf{P}_2 \mathbf{B}_2 \mathbf{P}_2^T$, the unpermuted
     $\mathbf{V}_{\mathrm{unperm}} = \mathbf{L}_2^{-1} \mathbf{W}(0)$ yields
     $\det(\mathbf{B}(0) - \mathbf{V}_{\mathrm{unperm}}^T \mathbf{V}_{\mathrm{unperm}}) =
     -e^{-2} < 0$, whereas the true greedy objective is $F(0) = 0$.
3. **Repaired permuted Cholesky recursion & cumulative point-major closure**:
   for any orthogonal $\mathbf{Q}$ and invertible $\mathbf{L}_N$ with
   $\mathbf{L}_N \mathbf{L}_N^T = \mathbf{Q} \mathbf{B}_N \mathbf{Q}^T$, defining
   $\mathbf{V}_{\mathrm{perm}} := \mathbf{L}_N^{-1} (\mathbf{Q} \mathbf{W}(z))$ restores
   $\mathbf{V}_{\mathrm{perm}}^T \mathbf{V}_{\mathrm{perm}} = \mathbf{W}^T \mathbf{B}_N^{-1}
   \mathbf{W}$, $F(z) = \det(\mathbf{B}(z) - \mathbf{V}_{\mathrm{perm}}^T
   \mathbf{V}_{\mathrm{perm}})$, the block Cholesky update for
   $\mathrm{diag}(\mathbf{Q}, \mathbf{I}) \mathbf{P}_{N+1} \mathbf{B}_{N+1} \mathbf{P}_{N+1}^T
   \mathrm{diag}(\mathbf{Q}, \mathbf{I})^T$, and the block inverse update. Under the cumulative
   point-major reindexing `hermitePointMajorEquiv`, the design matrix
   `hermiteDesignMatrixPointMajor` splits natively as `fromBlocks` without additional
   re-permutation at each step $N \to N + 1$.

## Main declarations

* `hermiteCholeskyFactor_reindex_isPosDiagLowerTriangular`,
  `blockCholeskyHermiteSnoc_reindex_isPosDiagLowerTriangular`.
* `hermitePermutationMatrixFlat_two_conj_ne_self_witness`,
  `permutedCholesky_unpermutedV_ne_greedyObjective_witness`.
* `hermiteCrossBlock_permuted_transpose_mul_eq`,
  `hermiteGreedyObjective_eq_det_sub_permuted_cholesky`,
  `permutedBlockCholesky_mul_transpose`, `permutedBlockCholesky_inv`.
* `hermitePointMajorEquiv`, `hermitePointMajorEquiv_apply`, `hermitePointMajorEquiv_symm_apply`,
  `hermiteDesignMatrixPointMajor`, `hermiteDesignMatrixPointMajor_def`,
  `hermiteDesignMatrixPointMajor_apply`, `hermitePointMajorSplitEquiv`,
  `hermitePointMajorSplitEquiv_apply_castSucc`, `hermitePointMajorSplitEquiv_apply_last`,
  `hermitePointMajorSplitEquiv_symm_inl`, `hermitePointMajorSplitEquiv_symm_inr`,
  `hermiteDesignMatrixPointMajor_snoc_reindex_eq_fromBlocks`.

## Source correspondence

`main-arxiv.tex` (`arXiv:2104.06291v1`, Section 3.2, Eqs. (9)–(11)):
* Eqs. (9)–(11) (counterexample to unpermuted $\mathbf{V} = \mathbf{L}_N^{-1} \mathbf{W}$ when
  $\mathbf{L}_N \mathbf{L}_N^T = \mathbf{P}_N \mathbf{B}_N \mathbf{P}_N^T$):
  `hermitePermutationMatrixFlat_two_conj_ne_self_witness`,
  `permutedCholesky_unpermutedV_ne_greedyObjective_witness`.
* Eqs. (9)–(11) (repaired permuted Cholesky recursion and cumulative point-major closure):
  `hermiteCrossBlock_permuted_transpose_mul_eq`,
  `hermiteGreedyObjective_eq_det_sub_permuted_cholesky`,
  `permutedBlockCholesky_mul_transpose`, `permutedBlockCholesky_inv`,
  `hermitePointMajorEquiv`, `hermiteDesignMatrixPointMajor`,
  `hermitePointMajorSplitEquiv`, `hermiteDesignMatrixPointMajor_snoc_reindex_eq_fromBlocks`.

## Formalization notes

Documents and resolves the permutation inconsistency in Section 3.2 (Eqs. (9)–(11)) of
`arXiv:2104.06291v1`; see `README.md#formalization-notes`.
-/

public section

open Matrix Finset
open scoped Topology InnerProductSpace

namespace Papers.arxiv_2104_06291

/-! ### 1. Lower-Triangularity of Canonical Cholesky Factors -/

section CanonicalLowerTriangular

/-- Reindexing `hermiteCholeskyFactor hBN` along `finProdFinEquiv` yields a positive-diagonal
lower-triangular matrix. -/
theorem hermiteCholeskyFactor_reindex_isPosDiagLowerTriangular {d N : ℕ} {Φ : ℝ → ℝ} {ε : ℝ}
    {z : Fin N → EuclideanSpace ℝ (Fin d)} (hBN : (hermiteDesignMatrix Φ ε z).PosDef) :
    ((hermiteCholeskyFactor hBN).reindex finProdFinEquiv
      finProdFinEquiv).IsPosDiagLowerTriangular := by
  have hBN' : ((hermiteDesignMatrix Φ ε z).reindex finProdFinEquiv finProdFinEquiv).PosDef :=
    hBN.submatrix finProdFinEquiv.symm.injective
  have heq :
      (hermiteCholeskyFactor hBN).reindex finProdFinEquiv finProdFinEquiv =
        (TauCeti.cholesky
          ⟨⟨(hermiteDesignMatrix Φ ε z).reindex finProdFinEquiv finProdFinEquiv,
            isHermitian_iff_isSelfAdjoint.mp hBN'.isHermitian⟩, hBN'⟩).1 := by
    ext i j
    simp only [hermiteCholeskyFactor, Matrix.reindex_apply, Matrix.submatrix_apply,
      Equiv.symm_symm, Equiv.apply_symm_apply]
  rw [heq]
  exact hBN'.cholesky_isPosDiagLowerTriangular

/-- Reindexing `blockCholeskyHermiteSnoc hBNext` along `hermiteSplitSumEquiv` and
`finSumFinEquiv` yields a positive-diagonal lower-triangular matrix. -/
theorem blockCholeskyHermiteSnoc_reindex_isPosDiagLowerTriangular {d N : ℕ} {Φ : ℝ → ℝ} {ε : ℝ}
    {z : Fin N → EuclideanSpace ℝ (Fin d)} {zNew : EuclideanSpace ℝ (Fin d)}
    (hBNext : ((hermiteDesignMatrix Φ ε (Fin.snoc z zNew)).reindex
      (hermitePointSplitEquiv d N) (hermitePointSplitEquiv d N)).PosDef) :
    (((blockCholeskyHermiteSnoc hBNext).reindex (hermiteSplitSumEquiv d N)
      (hermiteSplitSumEquiv d N)).reindex
      finSumFinEquiv finSumFinEquiv).IsPosDiagLowerTriangular := by
  let eSum := hermiteSplitSumEquiv d N
  let hS := hBNext.submatrix eSum.symm.injective
  have heq :
      (blockCholeskyHermiteSnoc hBNext).reindex eSum eSum = Matrix.blockCholesky hS := by
    ext x y
    simp [blockCholeskyHermiteSnoc, eSum]
  rw [heq]
  exact Matrix.blockCholesky_reindex_finSumFinEquiv_isPosDiagLowerTriangular hS

end CanonicalLowerTriangular

/-! ### 2. Permutation-Consistency Counterexample to Unpermuted Cholesky Whitening -/

section PermutedCholeskyCounterexample

private theorem exp_neg_one_lt_two_fifths' : Real.exp (-1) < 2 / 5 := by
  have hsum : (∑ i ∈ Finset.range 4, (1 : ℝ) ^ i / Nat.factorial i) ≤ Real.exp 1 :=
    Real.sum_le_exp_of_nonneg (by norm_num) 4
  have hexp1 : (8 : ℝ) / 3 ≤ Real.exp 1 := by
    norm_num [Finset.sum_range_succ, Nat.factorial] at hsum
    linarith
  rw [Real.exp_neg, inv_lt_comm₀ (Real.exp_pos 1) (by norm_num)]
  norm_num
  linarith

private theorem hermiteBlockEntry_gaussian1D_eval {N : ℕ}
    (z : Fin N → EuclideanSpace ℝ (Fin 1)) (m n : Fin 2) (i j : Fin N) :
    hermiteBlockEntry gaussianRBF 1 z m n i j =
      match m.1, n.1 with
      | 0, 0 => Real.exp (-((z i 0 - z j 0) ^ 2))
      | 0, _ => 2 * (z i 0 - z j 0) * Real.exp (-((z i 0 - z j 0) ^ 2))
      | _, 0 => -2 * (z i 0 - z j 0) * Real.exp (-((z i 0 - z j 0) ^ 2))
      | _, _ => (2 - 4 * (z i 0 - z j 0) ^ 2) * Real.exp (-((z i 0 - z j 0) ^ 2)) := by
  refine Fin.cases ?_ ?_ m <;> refine Fin.cases ?_ ?_ n
  · rw [hermiteBlockEntry_zero_zero, gaussian1D_radialProfileEval, PiLp.sub_apply]
    rfl
  · intro n'
    obtain rfl : n' = 0 := Subsingleton.elim _ _
    rw [hermiteBlockEntry_zero_succ, gaussian1D_radialPartial₁, PiLp.sub_apply]
    change _ = 2 * ((z i).ofLp 0 - (z j).ofLp 0) * Real.exp (-((z i).ofLp 0 - (z j).ofLp 0) ^ 2)
    ring
  · intro m'
    obtain rfl : m' = 0 := Subsingleton.elim _ _
    rw [hermiteBlockEntry_succ_zero, gaussian1D_radialPartial₁, PiLp.sub_apply]
    rfl
  · intro m' n'
    obtain rfl : m' = 0 := Subsingleton.elim _ _
    obtain rfl : n' = 0 := Subsingleton.elim _ _
    rw [hermiteBlockEntry_succ_succ, gaussian1D_radialPartial₂, PiLp.sub_apply]
    change _ = (2 - 4 * ((z i).ofLp 0 - (z j).ofLp 0) ^ 2) *
      Real.exp (-((z i).ofLp 0 - (z j).ofLp 0) ^ 2)
    ring

private theorem gaussian1D_B2_eq :
    let e := Real.exp (-1)
    hermiteDesignMatrixFlat gaussianRBF 1 gaussian1DNodes =
      !![1, e, 0, -2 * e;
         e, 1, 2 * e, 0;
         0, 2 * e, 2, -2 * e;
         -2 * e, 0, -2 * e, 2] := by
  intro e
  have hz0 : (gaussian1DNodes 0).ofLp 0 = 0 := by simp [gaussian1DNodes]
  have hz1 : (gaussian1DNodes 1).ofLp 0 = 1 := by simp [gaussian1DNodes]
  ext i j
  rw [hermiteDesignMatrixFlat_def, Matrix.reindex_apply, Matrix.submatrix_apply,
    hermiteDesignMatrix_apply, finProdFinEquiv_symm_apply, finProdFinEquiv_symm_apply,
    hermiteBlockEntry_gaussian1D_eval]
  fin_cases i <;> fin_cases j <;>
    (simp only [Fin.divNat, Fin.modNat, Fin.val_mk, Nat.reduceDiv, Nat.reduceMod,
      Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_fin_one, Fin.isValue];
     norm_num [hz0, hz1, e])

private theorem gaussian1D_P2_eq :
    hermitePermutationMatrixFlat 1 1 =
      !![(1 : ℝ), 0, 0, 0;
         0, 0, 1, 0;
         0, 1, 0, 0;
         0, 0, 0, 1] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    (simp only [hermitePermutationMatrixFlat, hermitePermutationMatrix_apply,
      hermitePointSplitEquiv, finProdFinEquiv, finSumFinEquiv, Matrix.reindex_apply,
      Matrix.submatrix_apply, Matrix.of_apply, Equiv.symm_trans_apply,
      Equiv.sumCongr_symm, Equiv.sumCongr_apply, Equiv.refl_symm,
      finCongr_symm, finCongr_apply, Equiv.coe_fn_mk, Equiv.coe_fn_symm_mk,
      Matrix.cons_val', Matrix.cons_val_fin_one];
     split_ifs <;> rfl)

private theorem gaussian1D_W_zero_eq :
    let e := Real.exp (-1)
    (hermiteCrossBlock gaussianRBF 1 gaussian1DNodes (0 : EuclideanSpace ℝ (Fin 1))).reindex
        finProdFinEquiv (Equiv.refl (Fin 2)) =
      !![1, 0;
         e, 2 * e;
         0, 2;
         -2 * e, -2 * e] := by
  intro e
  have hz0 : (gaussian1DNodes 0).ofLp 0 = 0 := by simp [gaussian1DNodes]
  have hz1 : (gaussian1DNodes 1).ofLp 0 = 1 := by simp [gaussian1DNodes]
  ext i j
  rw [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.refl_symm, Equiv.refl_apply,
    hermiteCrossBlock_apply, finProdFinEquiv_symm_apply, hermiteBlockEntry_gaussian1D_eval]
  fin_cases i <;> fin_cases j <;>
    (simp only [Fin.divNat, Fin.modNat, Fin.val_mk, Nat.reduceDiv, Nat.reduceMod,
      Fin.snoc_castSucc, Fin.snoc_last, PiLp.zero_apply,
      Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_fin_one, Fin.isValue];
     norm_num [hz0, hz1, e])

private theorem gaussian1D_selfBlock_zero_eq :
    hermiteSelfBlock gaussianRBF 1 (0 : EuclideanSpace ℝ (Fin 1)) = !![(1 : ℝ), 0; 0, 2] := by
  have hdiag := (gaussian1D_greedy_step_witness (0 : EuclideanSpace ℝ (Fin 1))).1
  rw [hdiag]
  ext i j
  fin_cases i <;> fin_cases j <;> simp

/-- Explicit $d = 1, N = 2$ witness showing that conjugating the Hermite design matrix
$\mathbf{B}_2$ by the flattened split permutation $\mathbf{P}_2$ does not leave $\mathbf{B}_2$
invariant: $(\mathbf{P}_2 \mathbf{B}_2 \mathbf{P}_2^T)_{1,1} = 2$ whereas
$(\mathbf{B}_2)_{1,1} = 1$. -/
theorem hermitePermutationMatrixFlat_two_conj_ne_self_witness :
    let B2 := hermiteDesignMatrixFlat gaussianRBF 1 gaussian1DNodes
    let P2 := hermitePermutationMatrixFlat 1 1
    (P2 * B2 * P2ᵀ) 1 1 = 2 ∧ B2 1 1 = 1 ∧ P2 * B2 * P2ᵀ ≠ B2 := by
  intro B2 P2
  have hB2 : B2 = !![1, Real.exp (-1), 0, -2 * Real.exp (-1);
      Real.exp (-1), 1, 2 * Real.exp (-1), 0;
      0, 2 * Real.exp (-1), 2, -2 * Real.exp (-1);
      -2 * Real.exp (-1), 0, -2 * Real.exp (-1), 2] := gaussian1D_B2_eq
  have hP2 : P2 = !![(1 : ℝ), 0, 0, 0; 0, 0, 1, 0; 0, 1, 0, 0; 0, 0, 0, 1] := gaussian1D_P2_eq
  have h1 : (P2 * B2 * P2ᵀ) 1 1 = 2 := by
    rw [hP2, hB2]
    simp [Matrix.mul_apply, Fin.sum_univ_four]
  have h2 : B2 1 1 = 1 := by
    rw [hB2]
    simp
  refine ⟨h1, h2, fun heq ↦ ?_⟩
  have h11 := congrFun (congrFun heq 1) 1
  rw [h1, h2] at h11
  norm_num at h11

private theorem unpermuted_gram_eq {n k : ℕ} {B P L : Matrix (Fin n) (Fin n) ℝ}
    {W : Matrix (Fin n) (Fin k) ℝ}
    (hB : IsUnit B) (hPP : P * Pᵀ = 1) (hP'P : Pᵀ * P = 1)
    (hL : IsUnit L) (hfac : L * Lᵀ = P * B * Pᵀ) :
    (L⁻¹ * W)ᵀ * (L⁻¹ * W) = (Pᵀ * W)ᵀ * B⁻¹ * (Pᵀ * W) := by
  have hLdet : IsUnit L.det := (Matrix.isUnit_iff_isUnit_det L).mp hL
  have hBdet : IsUnit B.det := (Matrix.isUnit_iff_isUnit_det B).mp hB
  have hLmul : L * L⁻¹ = 1 := Matrix.mul_nonsing_inv L hLdet
  have hLinv : L⁻¹ * L = 1 := Matrix.nonsing_inv_mul L hLdet
  have hLT : Lᵀ * (L⁻¹)ᵀ = 1 := by
    rw [← Matrix.transpose_mul, hLinv, Matrix.transpose_one]
  have hBmul : B * B⁻¹ = 1 := Matrix.mul_nonsing_inv B hBdet
  have hLinv_gram : (L * Lᵀ)⁻¹ = (L⁻¹)ᵀ * L⁻¹ := by
    refine Matrix.inv_eq_right_inv ?_
    calc
      (L * Lᵀ) * ((L⁻¹)ᵀ * L⁻¹) = L * (Lᵀ * (L⁻¹)ᵀ) * L⁻¹ := by simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hLT, Matrix.mul_one, hLmul]
  have hPBP_inv : (P * B * Pᵀ)⁻¹ = P * B⁻¹ * Pᵀ := by
    refine Matrix.inv_eq_right_inv ?_
    calc
      (P * B * Pᵀ) * (P * B⁻¹ * Pᵀ)
          = P * B * (Pᵀ * P) * B⁻¹ * Pᵀ := by simp only [Matrix.mul_assoc]
      _ = P * (B * B⁻¹) * Pᵀ := by rw [hP'P, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hBmul, Matrix.mul_one, hPP]
  have hkey : (L⁻¹)ᵀ * L⁻¹ = P * B⁻¹ * Pᵀ := by
    rw [← hLinv_gram, hfac, hPBP_inv]
  calc
    (L⁻¹ * W)ᵀ * (L⁻¹ * W) = Wᵀ * ((L⁻¹)ᵀ * L⁻¹) * W := by
      rw [Matrix.transpose_mul]; simp only [Matrix.mul_assoc]
    _ = Wᵀ * (P * B⁻¹ * Pᵀ) * W := by rw [hkey]
    _ = (Pᵀ * W)ᵀ * B⁻¹ * (Pᵀ * W) := by
      rw [Matrix.transpose_mul, Matrix.transpose_transpose]; simp only [Matrix.mul_assoc]

/-- Concrete $d = 1, N = 2$ counterexample to using an unpermuted right-hand side
$\mathbf{V}_{\mathrm{unperm}} = \mathbf{L}_2^{-1} \mathbf{W}(z_{\mathrm{new}})$ when
$\mathbf{L}_2 \mathbf{L}_2^T = \mathbf{P}_2 \mathbf{B}_2 \mathbf{P}_2^T$: at
$z_{\mathrm{new}} = z_0 = 0$, the true greedy objective vanishes ($F(0) = 0$), whereas
$\det(\mathbf{B}(0) - \mathbf{V}_{\mathrm{unperm}}^T \mathbf{V}_{\mathrm{unperm}}) =
-e^{-2} \neq 0$ for every invertible factor $\mathbf{L}_2$ of
$\mathbf{P}_2 \mathbf{B}_2 \mathbf{P}_2^T$. -/
theorem permutedCholesky_unpermutedV_ne_greedyObjective_witness :
    let z := gaussian1DNodes
    let zNew : EuclideanSpace ℝ (Fin 1) := 0
    let B2 := hermiteDesignMatrixFlat gaussianRBF 1 z
    let P2 := hermitePermutationMatrixFlat 1 1
    let W := (hermiteCrossBlock gaussianRBF 1 z zNew).reindex
      finProdFinEquiv (Equiv.refl (Fin 2))
    ∀ (L2 : Matrix (Fin 4) (Fin 4) ℝ),
      IsUnit L2 → L2 * L2ᵀ = P2 * B2 * P2ᵀ →
      let V_unperm := L2⁻¹ * W
      hermiteGreedyObjective gaussianRBF 1 z zNew = 0 ∧
        (hermiteSelfBlock gaussianRBF 1 zNew - V_unpermᵀ * V_unperm).det = -Real.exp (-2) ∧
        (hermiteSelfBlock gaussianRBF 1 zNew - V_unpermᵀ * V_unperm).det ≠
          hermiteGreedyObjective gaussianRBF 1 z zNew := by
  intro z zNew B2 P2 W L2 hL2 hfac V_unperm
  have hF0 : hermiteGreedyObjective gaussianRBF 1 z zNew = 0 := by
    have hdet0 : (hermiteDesignMatrix gaussianRBF 1 (Fin.snoc z zNew)).det = 0 := by
      refine Matrix.det_zero_of_row_eq (i := (0, Fin.castSucc 0)) (j := (0, Fin.last 2))
        (by decide) ?_
      ext ⟨n, k⟩
      have hz0 : (Fin.snoc z zNew : Fin 3 → EuclideanSpace ℝ (Fin 1)) (Fin.castSucc 0) =
          (Fin.snoc z zNew : Fin 3 → EuclideanSpace ℝ (Fin 1)) (Fin.last 2) := by
        simp [z, zNew, gaussian1DNodes]
      refine Fin.cases ?_ ?_ n
      · simp only [hermiteDesignMatrix_apply, hermiteBlockEntry_zero_zero, hz0]
      · intro n'
        simp only [hermiteDesignMatrix_apply, hermiteBlockEntry_zero_succ, hz0]
    have hstep := (gaussian1D_greedy_step_witness zNew).2.2
    have hpos := (gaussian1D_greedy_step_witness zNew).2.1
    rw [hdet0] at hstep
    exact (mul_eq_zero.mp hstep.symm).resolve_left hpos.ne'
  have hB2_pos : B2.PosDef :=
    gaussian1DHermiteMatrix_posDef.submatrix finProdFinEquiv.symm.injective
  have hB2_unit : IsUnit B2 := hB2_pos.isUnit
  have hB2_det : IsUnit B2.det := (Matrix.isUnit_iff_isUnit_det B2).mp hB2_unit
  have hgram : V_unpermᵀ * V_unperm = (P2ᵀ * W)ᵀ * B2⁻¹ * (P2ᵀ * W) :=
    unpermuted_gram_eq hB2_unit
      (hermitePermutationMatrixFlat_mul_transpose 1 1)
      (hermitePermutationMatrixFlat_transpose_mul 1 1)
      hL2 hfac
  set e : ℝ := Real.exp (-1)
  have he_pos : 0 < e := Real.exp_pos (-1)
  have he_lt : e < 2 / 5 := exp_neg_one_lt_two_fifths'
  set D : ℝ := 2 * (e ^ 4 - 6 * e ^ 2 + 1)
  have hD_ne : D ≠ 0 := by
    have hD_pos : 0 < D := by nlinarith only [he_pos, he_lt, sq_nonneg e]
    exact hD_pos.ne'
  have hB2_eq : (B2 : Matrix (Fin 4) (Fin 4) ℝ) = !![1, e, 0, -2 * e;
      e, 1, 2 * e, 0;
      0, 2 * e, 2, -2 * e;
      -2 * e, 0, -2 * e, 2] := gaussian1D_B2_eq
  have hP2_eq : (P2 : Matrix (Fin 4) (Fin 4) ℝ) =
      !![(1 : ℝ), 0, 0, 0; 0, 0, 1, 0; 0, 1, 0, 0; 0, 0, 0, 1] := gaussian1D_P2_eq
  have hW_eq : (W : Matrix (Fin 4) (Fin 2) ℝ) =
      !![1, 0; e, 2 * e; 0, 2; -2 * e, -2 * e] := gaussian1D_W_zero_eq
  have hself_eq : hermiteSelfBlock gaussianRBF 1 zNew = !![(1 : ℝ), 0; 0, 2] :=
    gaussian1D_selfBlock_zero_eq
  let PtW : Matrix (Fin 4) (Fin 2) ℝ := !![1, 0; 0, 2; e, 2 * e; -2 * e, -2 * e]
  have hPtW_eq : (P2ᵀ * W : Matrix (Fin 4) (Fin 2) ℝ) = PtW := by
    rw [hP2_eq, hW_eq]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [PtW, Matrix.mul_apply, Fin.sum_univ_four]
  let Y : Matrix (Fin 4) (Fin 2) ℝ :=
    !![2 * (2 * e ^ 4 + 2 * e ^ 3 - 5 * e ^ 2 + 1), 4 * e * (e ^ 3 + e ^ 2 - e - 1);
       2 * e * (e ^ 3 + 3 * e ^ 2 - e - 1), 4 * (e ^ 4 + 2 * e ^ 3 - 4 * e ^ 2 + 1);
       e * (-2 * e ^ 3 - 3 * e ^ 2 + 2 * e + 1), 2 * e * (-e ^ 3 - e ^ 2 - e - 1);
       e ^ 2 * (e ^ 2 + 4 * e + 1), 2 * e * (e ^ 3 + 3 * e ^ 2 - 3 * e - 1)]
  have hBY : (B2 : Matrix (Fin 4) (Fin 4) ℝ) * Y = D • PtW := by
    rw [hB2_eq]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [PtW, Y, D, Matrix.mul_apply, Fin.sum_univ_four] <;> ring
  have hinv_eq : (B2 : Matrix (Fin 4) (Fin 4) ℝ)⁻¹ * PtW = D⁻¹ • Y := by
    calc
      (B2 : Matrix (Fin 4) (Fin 4) ℝ)⁻¹ * PtW
          = D⁻¹ • ((B2 : Matrix (Fin 4) (Fin 4) ℝ)⁻¹ * (D • PtW)) := by
            rw [Matrix.mul_smul, smul_smul, inv_mul_cancel₀ hD_ne, one_smul]
      _ = D⁻¹ • ((B2 : Matrix (Fin 4) (Fin 4) ℝ)⁻¹ * ((B2 : Matrix (Fin 4) (Fin 4) ℝ) * Y)) := by
            rw [hBY]
      _ = D⁻¹ • Y := by
            rw [← Matrix.mul_assoc, Matrix.nonsing_inv_mul B2 hB2_det, Matrix.one_mul]
  let M : Matrix (Fin 2) (Fin 2) ℝ := D • !![(1 : ℝ), 0; 0, 2] - PtWᵀ * Y
  have hS_eq : hermiteSelfBlock gaussianRBF 1 zNew - V_unpermᵀ * V_unperm = D⁻¹ • M := by
    rw [hgram, Matrix.mul_assoc, hPtW_eq, hinv_eq, hself_eq, Matrix.mul_smul, smul_sub, smul_smul,
      inv_mul_cancel₀ hD_ne, one_smul]
  have hM_det : M.det = -e ^ 2 * D ^ 2 := by
    rw [Matrix.det_fin_two]
    simp only [M, PtW, Y, D, Matrix.sub_apply, Matrix.smul_apply, Matrix.mul_apply,
      Matrix.transpose_apply, Fin.sum_univ_four, Matrix.of_apply, Matrix.cons_val',
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val,
      Matrix.tail_cons, Matrix.vecHead, Matrix.cons_val_fin_one, Fin.isValue, smul_eq_mul]
    ring
  have hdet_val :
      (hermiteSelfBlock gaussianRBF 1 zNew - V_unpermᵀ * V_unperm).det = -Real.exp (-2) := by
    rw [hS_eq, Matrix.det_smul, Fintype.card_fin, hM_det]
    have hexp2 : e ^ 2 = Real.exp (-2) := by
      rw [sq, ← Real.exp_add]
      norm_num
    rw [← hexp2]
    change D⁻¹ ^ 2 * (-e ^ 2 * D ^ 2) = -e ^ 2
    field_simp [hD_ne]
  refine ⟨hF0, hdet_val, ?_⟩
  rw [hF0, hdet_val]
  exact neg_ne_zero.mpr (Real.exp_pos (-2)).ne'

end PermutedCholeskyCounterexample

/-! ### 3. Repaired Permuted Block Cholesky Recursion & Point-Major Closure -/

section PermutedCholeskyRepair

/-- **Permuted Cholesky quadratic identity**: for any orthogonal matrix $\mathbf{Q}$ and any
invertible factor $\mathbf{L}_N$ satisfying $\mathbf{L}_N \mathbf{L}_N^T = \mathbf{Q}
\mathbf{B}_N \mathbf{Q}^T$, defining $\mathbf{V}_{\mathrm{perm}} := \mathbf{L}_N^{-1}
(\mathbf{Q} \mathbf{W}(z_{\mathrm{new}}))$ satisfies
$\mathbf{V}_{\mathrm{perm}}^T \mathbf{V}_{\mathrm{perm}} = \mathbf{W}(z_{\mathrm{new}})^T
\mathbf{B}_N^{-1} \mathbf{W}(z_{\mathrm{new}})$. -/
theorem hermiteCrossBlock_permuted_transpose_mul_eq {d N : ℕ} (Φ : ℝ → ℝ) (ε : ℝ)
    (z : Fin N → EuclideanSpace ℝ (Fin d)) (zNew : EuclideanSpace ℝ (Fin d))
    {Q L_N : Matrix (Fin (d + 1) × Fin N) (Fin (d + 1) × Fin N) ℝ}
    (hQQ : Q * Qᵀ = 1) (hQ'Q : Qᵀ * Q = 1)
    (hLN_unit : IsUnit L_N) (hfac : L_N * L_Nᵀ = Q * hermiteDesignMatrix Φ ε z * Qᵀ) :
    let V_perm := L_N⁻¹ * (Q * hermiteCrossBlock Φ ε z zNew)
    V_permᵀ * V_perm =
      (hermiteCrossBlock Φ ε z zNew)ᵀ * (hermiteDesignMatrix Φ ε z)⁻¹ *
        hermiteCrossBlock Φ ε z zNew := by
  intro V_perm
  have hdet : IsUnit L_N.det := (Matrix.isUnit_iff_isUnit_det L_N).mp hLN_unit
  have hmul : L_N * L_N⁻¹ = 1 := Matrix.mul_nonsing_inv L_N hdet
  have hinv : L_N⁻¹ * L_N = 1 := Matrix.nonsing_inv_mul L_N hdet
  have hLT : L_Nᵀ * (L_N⁻¹)ᵀ = 1 := by
    rw [← Matrix.transpose_mul, hinv, Matrix.transpose_one]
  have hB : hermiteDesignMatrix Φ ε z = Qᵀ * (L_N * L_Nᵀ) * Q := by
    rw [hfac]
    calc
      hermiteDesignMatrix Φ ε z = 1 * hermiteDesignMatrix Φ ε z * 1 := by
        rw [Matrix.one_mul, Matrix.mul_one]
      _ = (Qᵀ * Q) * hermiteDesignMatrix Φ ε z * (Qᵀ * Q) := by rw [hQ'Q]
      _ = Qᵀ * (Q * hermiteDesignMatrix Φ ε z * Qᵀ) * Q := by simp only [Matrix.mul_assoc]
  have hB_inv : (hermiteDesignMatrix Φ ε z)⁻¹ = Qᵀ * (L_N⁻¹)ᵀ * L_N⁻¹ * Q := by
    rw [hB]
    refine Matrix.inv_eq_right_inv ?_
    calc
      (Qᵀ * (L_N * L_Nᵀ) * Q) * (Qᵀ * (L_N⁻¹)ᵀ * L_N⁻¹ * Q)
          = Qᵀ * L_N * L_Nᵀ * (Q * Qᵀ) * (L_N⁻¹)ᵀ * L_N⁻¹ * Q := by
            simp only [Matrix.mul_assoc]
      _ = Qᵀ * L_N * (L_Nᵀ * (L_N⁻¹)ᵀ) * L_N⁻¹ * Q := by
            rw [hQQ, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = Qᵀ * (L_N * L_N⁻¹) * Q := by
            rw [hLT, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hmul, Matrix.mul_one, hQ'Q]
  rw [hB_inv]
  dsimp only [V_perm]
  rw [Matrix.transpose_mul, Matrix.transpose_mul]
  simp only [Matrix.mul_assoc]

/-- **Permuted Cholesky greedy objective formula**: when $\mathbf{Q}$ is orthogonal and
$\mathbf{L}_N \mathbf{L}_N^T = \mathbf{Q} \mathbf{B}_N \mathbf{Q}^T$ with $\mathbf{L}_N$
invertible, $F(z_{\mathrm{new}}) = \det(\mathbf{B}(z_{\mathrm{new}}) -
\mathbf{V}_{\mathrm{perm}}^T \mathbf{V}_{\mathrm{perm}})$ for
$\mathbf{V}_{\mathrm{perm}} = \mathbf{L}_N^{-1} (\mathbf{Q} \mathbf{W}(z_{\mathrm{new}}))$. -/
theorem hermiteGreedyObjective_eq_det_sub_permuted_cholesky {d N : ℕ} (Φ : ℝ → ℝ) (ε : ℝ)
    (z : Fin N → EuclideanSpace ℝ (Fin d)) (zNew : EuclideanSpace ℝ (Fin d))
    {Q L_N : Matrix (Fin (d + 1) × Fin N) (Fin (d + 1) × Fin N) ℝ}
    (hQQ : Q * Qᵀ = 1) (hQ'Q : Qᵀ * Q = 1)
    (hLN_unit : IsUnit L_N) (hfac : L_N * L_Nᵀ = Q * hermiteDesignMatrix Φ ε z * Qᵀ) :
    let V_perm := L_N⁻¹ * (Q * hermiteCrossBlock Φ ε z zNew)
    hermiteGreedyObjective Φ ε z zNew =
      (hermiteSelfBlock Φ ε zNew - V_permᵀ * V_perm).det := by
  intro V_perm
  rw [hermiteGreedyObjective_def,
    ← hermiteCrossBlock_permuted_transpose_mul_eq Φ ε z zNew hQQ hQ'Q hLN_unit hfac]

/-- **Permuted incremental block Cholesky factorization**: extending $\mathbf{L}_N$ by
$\mathbf{V}_{\mathrm{perm}} = \mathbf{L}_N^{-1} (\mathbf{Q} \mathbf{W}(z_{\mathrm{new}}))$ and
a Schur factor $\widetilde{\mathbf{L}}$ yields a Cholesky factorization of
$\mathrm{diag}(\mathbf{Q}, \mathbf{I}) \mathbf{P}_{N+1} \mathbf{B}_{N+1} \mathbf{P}_{N+1}^T
\mathrm{diag}(\mathbf{Q}, \mathbf{I})^T$. -/
theorem permutedBlockCholesky_mul_transpose {d N : ℕ} {Φ : ℝ → ℝ} {ε : ℝ}
    (hΦ : ContDiff ℝ 2 (radialProfileEval (d := d) Φ ε))
    (z : Fin N → EuclideanSpace ℝ (Fin d)) (zNew : EuclideanSpace ℝ (Fin d))
    {Q L_N : Matrix (Fin (d + 1) × Fin N) (Fin (d + 1) × Fin N) ℝ}
    (hLN_unit : IsUnit L_N) (hfac : L_N * L_Nᵀ = Q * hermiteDesignMatrix Φ ε z * Qᵀ)
    {L_tilde : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ}
    (hSchur : L_tilde * L_tildeᵀ =
      hermiteSelfBlock Φ ε zNew -
        (L_N⁻¹ * (Q * hermiteCrossBlock Φ ε z zNew))ᵀ *
          (L_N⁻¹ * (Q * hermiteCrossBlock Φ ε z zNew))) :
    let V_perm := L_N⁻¹ * (Q * hermiteCrossBlock Φ ε z zNew)
    let L_next := Matrix.fromBlocks L_N 0 V_permᵀ L_tilde
    let Q_next := Matrix.fromBlocks Q 0 0 (1 : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ)
    L_next * L_nextᵀ =
      Q_next *
        (hermitePermutationMatrix d N * hermiteDesignMatrix Φ ε (Fin.snoc z zNew) *
          (hermitePermutationMatrix d N)ᵀ) *
        Q_nextᵀ := by
  intro V_perm L_next Q_next
  have hdet : IsUnit L_N.det := (Matrix.isUnit_iff_isUnit_det L_N).mp hLN_unit
  have hmul : L_N * L_N⁻¹ = 1 := Matrix.mul_nonsing_inv L_N hdet
  have hLV : L_N * V_perm = Q * hermiteCrossBlock Φ ε z zNew := by
    dsimp only [V_perm]
    rw [← Matrix.mul_assoc, hmul, Matrix.one_mul]
  have hVTLT : V_permᵀ * L_Nᵀ = (hermiteCrossBlock Φ ε z zNew)ᵀ * Qᵀ := by
    rw [← Matrix.transpose_mul, hLV, Matrix.transpose_mul]
  rw [hermitePermutationMatrix_conj_eq_reindex,
    hermiteDesignMatrix_snoc_reindex_eq_fromBlocks hΦ z zNew]
  dsimp only [L_next, Q_next]
  rw [Matrix.fromBlocks_transpose, Matrix.fromBlocks_transpose,
    Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]
  simp only [Matrix.transpose_zero, Matrix.transpose_transpose, Matrix.transpose_one,
    Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add, Matrix.one_mul, Matrix.mul_one]
  rw [hfac, hLV, hVTLT, hSchur, add_sub_cancel]

/-- **Permuted incremental inverse Cholesky update**: block inverse of the lower block-triangular
factor `fromBlocks L_N 0 V_permᵀ L_tilde` whenever `L_N` and `L_tilde` are invertible. -/
theorem permutedBlockCholesky_inv {d N : ℕ}
    {L_N : Matrix (Fin (d + 1) × Fin N) (Fin (d + 1) × Fin N) ℝ}
    (V_perm : Matrix (Fin (d + 1) × Fin N) (Fin (d + 1)) ℝ)
    {L_tilde : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ}
    (hLN_unit : IsUnit L_N) (hL_tilde_unit : IsUnit L_tilde) :
    (Matrix.fromBlocks L_N 0 V_permᵀ L_tilde)⁻¹ =
      Matrix.fromBlocks L_N⁻¹ 0 (-(L_tilde⁻¹ * V_permᵀ * L_N⁻¹)) L_tilde⁻¹ :=
  Matrix.inv_fromBlocks_zero₁₂_of_isUnit_iff _ _ _ (iff_of_true hLN_unit hL_tilde_unit)

end PermutedCholeskyRepair

/-! ### 4. Cumulative Point-Major Ordering and Inductive Closure -/

section PointMajorClosure

/-- Equivalence switching from derivative-major indexing `(Fin (d + 1) × Fin N)` to
point-major indexing `(Fin N × Fin (d + 1))`. -/
@[expose] def hermitePointMajorEquiv (d N : ℕ) :
    (Fin (d + 1) × Fin N) ≃ (Fin N × Fin (d + 1)) :=
  Equiv.prodComm (Fin (d + 1)) (Fin N)

/-- Action of `hermitePointMajorEquiv` on a derivative-major index pair `(m, i)`. -/
@[simp]
theorem hermitePointMajorEquiv_apply (d N : ℕ) (p : Fin (d + 1) × Fin N) :
    hermitePointMajorEquiv d N p = (p.2, p.1) := rfl

/-- Inverse action of `hermitePointMajorEquiv` on a point-major index pair `(i, m)`. -/
@[simp]
theorem hermitePointMajorEquiv_symm_apply (d N : ℕ) (q : Fin N × Fin (d + 1)) :
    (hermitePointMajorEquiv d N).symm q = (q.2, q.1) := rfl

/-- The gradient-enhanced Hermite design matrix reindexed into point-major order
`(Fin N × Fin (d + 1))`. -/
@[expose] noncomputable def hermiteDesignMatrixPointMajor {d N : ℕ} (Φ : ℝ → ℝ) (ε : ℝ)
    (z : Fin N → EuclideanSpace ℝ (Fin d)) :
    Matrix (Fin N × Fin (d + 1)) (Fin N × Fin (d + 1)) ℝ :=
  (hermiteDesignMatrix Φ ε z).reindex
    (hermitePointMajorEquiv d N) (hermitePointMajorEquiv d N)

/-- Definitional unfolding of `hermiteDesignMatrixPointMajor`. -/
theorem hermiteDesignMatrixPointMajor_def {d N : ℕ} (Φ : ℝ → ℝ) (ε : ℝ)
    (z : Fin N → EuclideanSpace ℝ (Fin d)) :
    hermiteDesignMatrixPointMajor Φ ε z =
      (hermiteDesignMatrix Φ ε z).reindex
        (hermitePointMajorEquiv d N) (hermitePointMajorEquiv d N) := rfl

/-- Entry evaluation of `hermiteDesignMatrixPointMajor`. -/
@[simp]
theorem hermiteDesignMatrixPointMajor_apply {d N : ℕ} (Φ : ℝ → ℝ) (ε : ℝ)
    (z : Fin N → EuclideanSpace ℝ (Fin d)) (p q : Fin N × Fin (d + 1)) :
    hermiteDesignMatrixPointMajor Φ ε z p q =
      hermiteDesignMatrix Φ ε z (p.2, p.1) (q.2, q.1) := rfl

/-- Natural split equivalence separating the first $N$ points from the $(N + 1)$-st point in
point-major order `(Fin (N + 1) × Fin (d + 1)) ≃ (Fin N × Fin (d + 1)) ⊕ Fin (d + 1)`. -/
@[expose] def hermitePointMajorSplitEquiv (d N : ℕ) :
    (Fin (N + 1) × Fin (d + 1)) ≃ (Fin N × Fin (d + 1)) ⊕ Fin (d + 1) where
  toFun p := Fin.lastCases (Sum.inr p.2) (fun j' ↦ Sum.inl (j', p.2)) p.1
  invFun := Sum.elim (fun p ↦ (Fin.castSucc p.1, p.2)) (fun m ↦ (Fin.last N, m))
  left_inv p := by
    rcases p with ⟨j, m⟩
    refine Fin.lastCases (by simp) (fun j' ↦ by simp) j
  right_inv x := by
    rcases x with ⟨j', m⟩ | m <;> simp

/-- Action of `hermitePointMajorSplitEquiv` on an existing center `(Fin.castSucc j, m)`. -/
@[simp]
theorem hermitePointMajorSplitEquiv_apply_castSucc (d N : ℕ) (j : Fin N) (m : Fin (d + 1)) :
    hermitePointMajorSplitEquiv d N (Fin.castSucc j, m) = Sum.inl (j, m) := by
  simp [hermitePointMajorSplitEquiv]

/-- Action of `hermitePointMajorSplitEquiv` on the newly appended center `(Fin.last N, m)`. -/
@[simp]
theorem hermitePointMajorSplitEquiv_apply_last (d N : ℕ) (m : Fin (d + 1)) :
    hermitePointMajorSplitEquiv d N (Fin.last N, m) = Sum.inr m := by
  simp [hermitePointMajorSplitEquiv]

/-- Inverse of `hermitePointMajorSplitEquiv` on the left summand `Sum.inl p`. -/
@[simp]
theorem hermitePointMajorSplitEquiv_symm_inl (d N : ℕ) (p : Fin N × Fin (d + 1)) :
    (hermitePointMajorSplitEquiv d N).symm (Sum.inl p) = (Fin.castSucc p.1, p.2) := rfl

/-- Inverse of `hermitePointMajorSplitEquiv` on the right summand `Sum.inr m`. -/
@[simp]
theorem hermitePointMajorSplitEquiv_symm_inr (d N : ℕ) (m : Fin (d + 1)) :
    (hermitePointMajorSplitEquiv d N).symm (Sum.inr m) = (Fin.last N, m) := rfl

/-- **Inductive block closure in point-major order**: appending a new center $z_{\mathrm{new}}$ to
the point-major design matrix `hermiteDesignMatrixPointMajor Φ ε z` splits directly into
`fromBlocks (hermiteDesignMatrixPointMajor Φ ε z) W_pm W_pmᵀ (hermiteSelfBlock Φ ε zNew)` along
`hermitePointMajorSplitEquiv`, closing the incremental block Cholesky recursion across every step
$N \to N + 1$ without re-permuting the leading block. -/
theorem hermiteDesignMatrixPointMajor_snoc_reindex_eq_fromBlocks {d N : ℕ} {Φ : ℝ → ℝ} {ε : ℝ}
    (hΦ : ContDiff ℝ 2 (radialProfileEval (d := d) Φ ε))
    (z : Fin N → EuclideanSpace ℝ (Fin d)) (zNew : EuclideanSpace ℝ (Fin d)) :
    let W_pm :=
      (hermiteCrossBlock Φ ε z zNew).reindex
        (hermitePointMajorEquiv d N) (Equiv.refl (Fin (d + 1)))
    (hermiteDesignMatrixPointMajor Φ ε (Fin.snoc z zNew)).reindex
        (hermitePointMajorSplitEquiv d N) (hermitePointMajorSplitEquiv d N) =
      Matrix.fromBlocks
        (hermiteDesignMatrixPointMajor Φ ε z)
        W_pm
        W_pmᵀ
        (hermiteSelfBlock Φ ε zNew) := by
  intro W_pm
  have hsplit := hermiteDesignMatrix_snoc_reindex_eq_fromBlocks hΦ z zNew
  ext (p | m) (q | n)
  · have h := congrFun (congrFun hsplit (Sum.inl (p.2, p.1))) (Sum.inl (q.2, q.1))
    simpa [Matrix.reindex_apply, Matrix.submatrix_apply,
      hermiteDesignMatrixPointMajor_apply] using h
  · have h := congrFun (congrFun hsplit (Sum.inl (p.2, p.1))) (Sum.inr n)
    simpa [W_pm, Matrix.reindex_apply, Matrix.submatrix_apply,
      hermiteDesignMatrixPointMajor_apply] using h
  · have h := congrFun (congrFun hsplit (Sum.inr m)) (Sum.inl (q.2, q.1))
    simpa [W_pm, Matrix.reindex_apply, Matrix.submatrix_apply,
      hermiteDesignMatrixPointMajor_apply] using h
  · have h := congrFun (congrFun hsplit (Sum.inr m)) (Sum.inr n)
    simpa [Matrix.reindex_apply, Matrix.submatrix_apply,
      hermiteDesignMatrixPointMajor_apply] using h

end PointMajorClosure

end Papers.arxiv_2104_06291

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Weiwei Xu, Yingzhou Lee, "New discovery of
   a conversion of generalized singular values", arXiv:2106.04367 (v1),
   https://arxiv.org/abs/2106.04367. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2106_04367.Defs

import PaperLib.Analysis.Matrix.UnitarySVD
import Mathlib.Data.Fin.Tuple.Sort
import TauCeti.Analysis.InnerProductSpace.SingularValues
import TauCeti.Analysis.Matrix.SingularValues
import TauCeti.LinearAlgebra.Matrix.UnitaryGroup.Basic

/-!
# Conversion of Generalized Singular Values via Stacked-Matrix SVD

This module formalizes the existence of the stacked-matrix SVD, the normalized-factor equations
(2) and (3) using the canonical Hermitian positive-definite inverse square root
`Matrix.IsHermitian.invSqrt`, and the main generalized singular value conversion theorem
(Theorem 3.1) from Weiwei Xu and Yingzhou Lee, *New discovery of a conversion of generalized
singular values* (`arXiv:2106.04367v1`).

## Main declarations

* `Papers.arxiv_2106_04367.exists_stackedSVD`: every full-column-rank pair `(A, B)` over an
  `RCLike` scalar field `𝕜` admits a stacked-matrix SVD (`StackedSVD A B`).
* `Papers.arxiv_2106_04367.StackedSVD.A_eq`,
  `Papers.arxiv_2106_04367.StackedSVD.B_eq`,
  `Papers.arxiv_2106_04367.StackedSVD.conjTranspose_mul_add_eq`,
  `Papers.arxiv_2106_04367.StackedSVD.invSqrt_eq`: block factorizations of `A`, `B`,
  `Aᴴ * A + Bᴴ * B`, and `(Aᴴ * A + Bᴴ * B)⁻¹/² = hAB.posDef_conjTranspose_mul_add.1.invSqrt`.
* `Papers.arxiv_2106_04367.StackedSVD.mul_invSqrt_left`,
  `Papers.arxiv_2106_04367.StackedSVD.mul_invSqrt_right`: Equations (2) and (3)
  (`A * (Aᴴ * A + Bᴴ * B)⁻¹/² = L₁ᴴ * Kᴴ` and `B * (Aᴴ * A + Bᴴ * B)⁻¹/² = L₂ᴴ * Kᴴ`).
* `Papers.arxiv_2106_04367.gsvAlpha_eq_gamma_of_le`,
  `Papers.arxiv_2106_04367.gsvAlpha_eq_gamma_of_lt`,
  `Papers.arxiv_2106_04367.gsvAlpha_eq_zero_of_ge`,
  `Papers.arxiv_2106_04367.gsvBeta_eq_theta_of_le`,
  `Papers.arxiv_2106_04367.gsvBeta_eq_zero_of_lt`,
  `Papers.arxiv_2106_04367.gsvBeta_eq_theta_of_add`,
  `Papers.arxiv_2106_04367.gsv_conversion`,
  `Papers.arxiv_2106_04367.gmp_gsv_conversion`,
  `Papers.arxiv_2106_04367.rmp_gsv_conversion`: Theorem 3.1 converting the generalized
  singular values `(αᵢ, βᵢ)` of `(A, B)` into the singular values `γᵢ` of `L₁` and `θᵢ` of `L₂`
  across all dimension regimes (`n ≤ m`, `m ≤ n`, `n ≤ p`, `p ≤ n`).

## Source correspondence

Corresponds to Section 3 (`Conversion of GSVs of GMP by singular values`) of
`template.tex` (`arXiv:2106.04367v1`):
* Equations (2) and (3) (``, ``, `template.tex:84-106`):
  `StackedSVD.mul_invSqrt_left`, `StackedSVD.mul_invSqrt_right`,
  `StackedSVD.singularValues_mul_invSqrt_left`,
  `StackedSVD.singularValues_mul_invSqrt_right`.
* Theorem 3.1 (`template.tex:66-73, 107-113`): `gsv_conversion`, `gmp_gsv_conversion`,
  `rmp_gsv_conversion`.

## Formalization Notes

See `Papers/arxiv_2106_04367/Defs.lean` and `README.md#formalization-notes` regarding the
unit-normalization convention `\alpha^2 + \beta^2 = 1` in Definition 2.2 (`template.tex:37`).
-/

public section

namespace Papers.arxiv_2106_04367

open scoped Matrix ComplexOrder

/-! ### 1. Existence of the Stacked-Matrix SVD (Equation (1)) -/

section Existence

variable {𝕜 : Type*} [RCLike 𝕜] {m p n : ℕ}

private lemma permMatrix_mul_diagonal_mul_conjTranspose_permMatrix {n : ℕ}
    (π : Equiv.Perm (Fin n)) (d : Fin n → 𝕜) :
    (π⁻¹.permMatrix 𝕜) * Matrix.diagonal (fun i ↦ d (π i)) * (π⁻¹.permMatrix 𝕜)ᴴ =
      Matrix.diagonal d := by
  rw [Matrix.conjTranspose_permMatrix, inv_inv]
  ext i j
  simp only [Matrix.mul_apply, Equiv.Perm.permMatrix, Matrix.diagonal]
  rw [Finset.sum_eq_single (π.symm i)]
  · simp [eq_comm]
  · intro x _ hx
    simp [hx.symm]
  · intro h
    exact (h (Finset.mem_univ _)).elim

/-- Every full-column-rank pair `(A, B)` over an `RCLike` scalar field `𝕜` admits a
stacked-matrix singular value decomposition `StackedSVD A B` (`template.tex:45-63`). -/
theorem exists_stackedSVD {A : Matrix (Fin m) (Fin n) 𝕜} {B : Matrix (Fin p) (Fin n) 𝕜}
    (hAB : IsFullColumnRankPair A B) : Nonempty (StackedSVD A B) := by
  have hn_le : n ≤ m + p := hAB.le_add_rows
  let eCol : Fin n ⊕ Fin (m + p - n) ≃ Fin (m + p) :=
    finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le hn_le))
  let eRow : Fin n ⊕ Fin (m + p - n) ≃ Fin m ⊕ Fin p :=
    eCol.trans finSumFinEquiv.symm
  let M : Matrix (Fin n ⊕ Fin (m + p - n)) (Fin n) 𝕜 :=
    (Matrix.fromRows A B).submatrix eRow id
  obtain ⟨W₀, V₀, σ₀, hσ₀_nonneg, hM_svd⟩ := Matrix.exists_unitary_tall_svd M
  let π : Equiv.Perm (Fin n) := Tuple.sortDesc σ₀
  let υ : Fin n → ℝ := σ₀ ∘ π
  have hυ_anti : Antitone υ := Tuple.antitone_sortDesc σ₀
  let P : Matrix.unitaryGroup (Fin n) 𝕜 := Matrix.permutationUnitary π
  have hP_coe : (P : Matrix (Fin n) (Fin n) 𝕜) = π⁻¹.permMatrix 𝕜 :=
    Matrix.coe_permutationUnitary π
  let W_perm_mat : Matrix (Fin n ⊕ Fin (m + p - n)) (Fin n ⊕ Fin (m + p - n)) 𝕜 :=
    Matrix.fromBlocks (P : Matrix (Fin n) (Fin n) 𝕜) 0 0 1
  have hW_perm_mem : W_perm_mat ∈ Matrix.unitaryGroup (Fin n ⊕ Fin (m + p - n)) 𝕜 := by
    rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose]
    simp only [W_perm_mat, Matrix.fromBlocks_conjTranspose, Matrix.conjTranspose_zero,
      Matrix.conjTranspose_one, Matrix.fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul,
      add_zero, zero_add, Matrix.mul_one, ← Matrix.fromBlocks_one]
    congr 1
    simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff.mp P.property
  let W₁ : Matrix.unitaryGroup (Fin n ⊕ Fin (m + p - n)) 𝕜 :=
    W₀ * ⟨W_perm_mat, hW_perm_mem⟩
  let K : Matrix.unitaryGroup (Fin n) 𝕜 := V₀ * P
  have hM_sorted :
      M = (W₁ : Matrix _ _ 𝕜) *
        Matrix.fromRows (Matrix.diagonal fun i ↦ (υ i : 𝕜))
          (0 : Matrix (Fin (m + p - n)) (Fin n) 𝕜) *
        (K : Matrix (Fin n) (Fin n) 𝕜)ᴴ := by
    have hdiag_perm :
        Matrix.diagonal (fun i ↦ (σ₀ i : 𝕜)) =
          (P : Matrix (Fin n) (Fin n) 𝕜) * Matrix.diagonal (fun i ↦ (υ i : 𝕜)) *
            (P : Matrix (Fin n) (Fin n) 𝕜)ᴴ := by
      rw [hP_coe]
      exact (permMatrix_mul_diagonal_mul_conjTranspose_permMatrix π
        (fun i ↦ (σ₀ i : 𝕜))).symm
    have hblock_mul :
        W_perm_mat *
            Matrix.fromRows (Matrix.diagonal fun i ↦ (υ i : 𝕜))
              (0 : Matrix (Fin (m + p - n)) (Fin n) 𝕜) *
            (P : Matrix (Fin n) (Fin n) 𝕜)ᴴ =
          Matrix.fromRows (Matrix.diagonal fun i ↦ (σ₀ i : 𝕜))
            (0 : Matrix (Fin (m + p - n)) (Fin n) 𝕜) := by
      simp only [W_perm_mat, Matrix.fromBlocks_mul_fromRows, Matrix.zero_mul, Matrix.one_mul,
        add_zero, Matrix.fromRows_mul, hdiag_perm, Matrix.mul_assoc]
    calc M
        = (W₀ : Matrix _ _ 𝕜) *
            Matrix.fromRows (Matrix.diagonal fun i ↦ (σ₀ i : 𝕜))
              (0 : Matrix (Fin (m + p - n)) (Fin n) 𝕜) *
            (V₀ : Matrix (Fin n) (Fin n) 𝕜)ᴴ := hM_svd
      _ = (W₀ : Matrix _ _ 𝕜) *
            (W_perm_mat *
              Matrix.fromRows (Matrix.diagonal fun i ↦ (υ i : 𝕜))
                (0 : Matrix (Fin (m + p - n)) (Fin n) 𝕜) *
              (P : Matrix (Fin n) (Fin n) 𝕜)ᴴ) *
            (V₀ : Matrix (Fin n) (Fin n) 𝕜)ᴴ := by rw [hblock_mul]
      _ = (W₁ : Matrix _ _ 𝕜) *
            Matrix.fromRows (Matrix.diagonal fun i ↦ (υ i : 𝕜))
              (0 : Matrix (Fin (m + p - n)) (Fin n) 𝕜) *
            (K : Matrix (Fin n) (Fin n) 𝕜)ᴴ := by
          simp only [W₁, K, Submonoid.coe_mul, Matrix.conjTranspose_mul, Matrix.mul_assoc]
  have hυ_pos : ∀ i, 0 < υ i := by
    intro i
    refine lt_of_le_of_ne (hσ₀_nonneg (π i)) ?_
    intro hzero
    have hW₁_left :
        (W₁ : Matrix (Fin n ⊕ Fin (m + p - n)) (Fin n ⊕ Fin (m + p - n)) 𝕜)ᴴ *
          (W₁ : Matrix (Fin n ⊕ Fin (m + p - n)) (Fin n ⊕ Fin (m + p - n)) 𝕜) = 1 :=
      Matrix.mem_unitaryGroup_iff'.mp W₁.property
    have hM_gram := Matrix.conjTranspose_mul_self_of_tall_svd hW₁_left hM_sorted
    have hM_gram_eq : Mᴴ * M = Aᴴ * A + Bᴴ * B := by
      have hsub : Mᴴ * M = (Matrix.fromRows A B)ᴴ * Matrix.fromRows A B := by
        ext a b
        simp only [M, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.submatrix_apply, id_eq]
        exact eRow.sum_comp
          (fun r ↦ star (Matrix.fromRows A B r a) * Matrix.fromRows A B r b)
      rw [hsub, Matrix.conjTranspose_fromRows_eq_fromCols_conjTranspose,
        Matrix.fromCols_mul_fromRows]
    rw [hM_gram_eq] at hM_gram
    have hpos : (Aᴴ * A + Bᴴ * B).PosDef := hAB.posDef_conjTranspose_mul_add
    let v : Fin n → 𝕜 := (K : Matrix (Fin n) (Fin n) 𝕜) *ᵥ Pi.single i (1 : 𝕜)
    have hK_left : (K : Matrix (Fin n) (Fin n) 𝕜)ᴴ * (K : Matrix (Fin n) (Fin n) 𝕜) = 1 :=
      Matrix.mem_unitaryGroup_iff'.mp K.property
    have hv_ne : v ≠ 0 := by
      intro hv0
      have h1 : (Pi.single i (1 : 𝕜) : Fin n → 𝕜) = 0 := by
        calc (Pi.single i (1 : 𝕜) : Fin n → 𝕜)
            = ((K : Matrix (Fin n) (Fin n) 𝕜)ᴴ * (K : Matrix (Fin n) (Fin n) 𝕜)) *ᵥ
                (Pi.single i (1 : 𝕜) : Fin n → 𝕜) := by rw [hK_left, Matrix.one_mulVec]
          _ = (K : Matrix (Fin n) (Fin n) 𝕜)ᴴ *ᵥ v := by rw [Matrix.mulVec_mulVec]
          _ = 0 := by rw [hv0, Matrix.mulVec_zero]
      have hi1 := congrFun h1 i
      simp at hi1
    have hlt := (Matrix.posDef_iff_dotProduct_mulVec.mp hpos).2 hv_ne
    have hmul0 : (Aᴴ * A + Bᴴ * B) *ᵥ v = 0 := by
      calc (Aᴴ * A + Bᴴ * B) *ᵥ v
          = ((K : Matrix (Fin n) (Fin n) 𝕜) *
              Matrix.diagonal (fun j ↦ ((υ j ^ 2 : ℝ) : 𝕜)) *
              ((K : Matrix (Fin n) (Fin n) 𝕜)ᴴ * (K : Matrix (Fin n) (Fin n) 𝕜))) *ᵥ
              (Pi.single i (1 : 𝕜) : Fin n → 𝕜) := by
            simp only [hM_gram, v, Matrix.mulVec_mulVec, Matrix.mul_assoc]
        _ = (K : Matrix (Fin n) (Fin n) 𝕜) *ᵥ
              (Matrix.diagonal (fun j ↦ ((υ j ^ 2 : ℝ) : 𝕜)) *ᵥ Pi.single i (1 : 𝕜)) := by
            rw [hK_left, Matrix.mul_one, ← Matrix.mulVec_mulVec]
        _ = 0 := by
            have hdiag0 :
                Matrix.diagonal (fun j ↦ ((υ j ^ 2 : ℝ) : 𝕜)) *ᵥ Pi.single i (1 : 𝕜) = 0 := by
              ext j
              simp only [Matrix.mulVec_diagonal, Pi.single_apply, mul_ite, mul_one, mul_zero]
              split_ifs with hji
              · subst hji
                simp [← hzero]
              · rfl
            rw [hdiag0, Matrix.mulVec_zero]
    rw [hmul0, dotProduct_zero] at hlt
    exact lt_irrefl _ hlt
  let L : Matrix.unitaryGroup (Fin (m + p)) 𝕜 :=
    ⟨(W₁ : Matrix _ _ 𝕜).submatrix eCol.symm eCol.symm,
      Matrix.submatrix_equiv_mem_unitary.mpr W₁.property⟩
  have hL_sub :
      (L : Matrix (Fin (m + p)) (Fin (m + p)) 𝕜).submatrix finSumFinEquiv eCol =
        (W₁ : Matrix _ _ 𝕜).submatrix eRow.symm id := by
    ext r c
    simp only [L, Matrix.submatrix_apply, id_eq, eRow, Equiv.symm_trans_apply,
      Equiv.symm_symm, Equiv.symm_apply_apply]
  have h_eq_mul :
      Matrix.fromRows A B =
        ((L : Matrix (Fin (m + p)) (Fin (m + p)) 𝕜).submatrix finSumFinEquiv eCol) *
          Matrix.fromRows
            (Matrix.diagonal fun i ↦ (υ i : 𝕜))
            (0 : Matrix (Fin (m + p - n)) (Fin n) 𝕜) *
          (K : Matrix (Fin n) (Fin n) 𝕜)ᴴ := by
    rw [hL_sub]
    ext r c
    have hrc := congrArg (fun N : Matrix _ _ 𝕜 ↦ N (eRow.symm r) c) hM_sorted
    have hM_rc : M (eRow.symm r) c = Matrix.fromRows A B r c := by
      simp [M, Matrix.submatrix_apply]
    rw [hM_rc] at hrc
    simpa only [Matrix.mul_assoc, Matrix.mul_apply, Matrix.submatrix_apply, id_eq] using hrc
  exact ⟨⟨hn_le, L, K, υ, hυ_pos, hυ_anti, h_eq_mul⟩⟩

end Existence

/-! ### 2. Normalized Factors `A (Aᴴ A + Bᴴ B)⁻¹/²` and `B (Aᴴ A + Bᴴ B)⁻¹/²` (Equations (2)–(3)) -/

section NormalizedFactors

variable {𝕜 : Type*} [RCLike 𝕜] {m p n : ℕ}

/-- Block factorization `A = L₁ᴴ * diag(υ) * Kᴴ` extracted from `D : StackedSVD A B`. -/
theorem StackedSVD.A_eq {A : Matrix (Fin m) (Fin n) 𝕜} {B : Matrix (Fin p) (Fin n) 𝕜}
    (D : StackedSVD A B) :
    A = D.L₁ᴴ * Matrix.diagonal (fun i ↦ (D.υ i : 𝕜)) *
      (D.K : Matrix (Fin n) (Fin n) 𝕜)ᴴ := by
  have heq := D.eq_mul
  simp only [D.L_submatrix_eq_fromBlocks, Matrix.fromBlocks_mul_fromRows, Matrix.mul_zero,
    add_zero, Matrix.fromRows_mul, Matrix.fromRows_ext_iff] at heq
  exact heq.1

/-- Block factorization `B = L₂ᴴ * diag(υ) * Kᴴ` extracted from `D : StackedSVD A B`. -/
theorem StackedSVD.B_eq {A : Matrix (Fin m) (Fin n) 𝕜} {B : Matrix (Fin p) (Fin n) 𝕜}
    (D : StackedSVD A B) :
    B = D.L₂ᴴ * Matrix.diagonal (fun i ↦ (D.υ i : 𝕜)) *
      (D.K : Matrix (Fin n) (Fin n) 𝕜)ᴴ := by
  have heq := D.eq_mul
  simp only [D.L_submatrix_eq_fromBlocks, Matrix.fromBlocks_mul_fromRows, Matrix.mul_zero,
    add_zero, Matrix.fromRows_mul, Matrix.fromRows_ext_iff] at heq
  exact heq.2

/-- Unitary diagonalization `Aᴴ * A + Bᴴ * B = K * diag(υ²) * Kᴴ` from `D : StackedSVD A B`
(`template.tex:85-92`). -/
theorem StackedSVD.conjTranspose_mul_add_eq {A : Matrix (Fin m) (Fin n) 𝕜}
    {B : Matrix (Fin p) (Fin n) 𝕜} (D : StackedSVD A B) :
    Aᴴ * A + Bᴴ * B =
      (D.K : Matrix (Fin n) (Fin n) 𝕜) *
        Matrix.diagonal (fun i ↦ ((D.υ i ^ 2 : ℝ) : 𝕜)) *
        (D.K : Matrix (Fin n) (Fin n) 𝕜)ᴴ := by
  let eCol : Fin n ⊕ Fin (m + p - n) ≃ Fin (m + p) :=
    finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le D.hn_le))
  let W : Matrix (Fin m ⊕ Fin p) (Fin n ⊕ Fin (m + p - n)) 𝕜 :=
    (D.L : Matrix (Fin (m + p)) (Fin (m + p)) 𝕜).submatrix finSumFinEquiv eCol
  have hW_left : Wᴴ * W = 1 := by
    ext a b
    have hL_left : (D.L : Matrix (Fin (m + p)) (Fin (m + p)) 𝕜)ᴴ *
        (D.L : Matrix (Fin (m + p)) (Fin (m + p)) 𝕜) = 1 :=
      Matrix.mem_unitaryGroup_iff'.mp D.L.property
    have hab := congrArg
      (fun M : Matrix (Fin (m + p)) (Fin (m + p)) 𝕜 ↦ M (eCol a) (eCol b)) hL_left
    simp only [W, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.submatrix_apply,
      Matrix.one_apply, eCol.injective.eq_iff] at hab ⊢
    rw [← hab]
    exact finSumFinEquiv.sum_comp
      (fun r : Fin (m + p) ↦
        star ((D.L : Matrix (Fin (m + p)) (Fin (m + p)) 𝕜) r (eCol a)) *
          (D.L : Matrix (Fin (m + p)) (Fin (m + p)) 𝕜) r (eCol b))
  exact Matrix.fromRows_gram_eq_of_tall_svd hW_left D.eq_mul

/-- Explicit formula `(Aᴴ * A + Bᴴ * B)⁻¹/² = K * diag(υ⁻¹) * Kᴴ` from `D : StackedSVD A B`. -/
theorem StackedSVD.invSqrt_eq {A : Matrix (Fin m) (Fin n) 𝕜}
    {B : Matrix (Fin p) (Fin n) 𝕜} (hAB : IsFullColumnRankPair A B) (D : StackedSVD A B) :
    hAB.posDef_conjTranspose_mul_add.1.invSqrt =
      (D.K : Matrix (Fin n) (Fin n) 𝕜) *
        Matrix.diagonal (fun i ↦ ((D.υ i)⁻¹ : 𝕜)) *
        (D.K : Matrix (Fin n) (Fin n) 𝕜)ᴴ := by
  have hspec : Aᴴ * A + Bᴴ * B =
      (D.K : Matrix (Fin n) (Fin n) 𝕜) *
        Matrix.diagonal (fun i ↦ ((D.υ i ^ 2 : ℝ) : 𝕜)) *
        star (D.K : Matrix (Fin n) (Fin n) 𝕜) := by
    rw [Matrix.star_eq_conjTranspose]
    exact D.conjTranspose_mul_add_eq
  rw [hAB.posDef_conjTranspose_mul_add.invSqrt_eq_unitary_conj_diagonal D.K
    (fun i ↦ D.υ i ^ 2) (fun i ↦ sq_pos_of_pos (D.υ_pos i)) hspec,
    Matrix.star_eq_conjTranspose]
  congr 3
  ext i
  rw [Real.sqrt_sq (D.υ_pos i).le]

/-- **Equation (2)** (``, `template.tex:84-93`):
`A * (Aᴴ * A + Bᴴ * B)⁻¹/² = L₁ᴴ * Kᴴ`. -/
theorem StackedSVD.mul_invSqrt_left {A : Matrix (Fin m) (Fin n) 𝕜}
    {B : Matrix (Fin p) (Fin n) 𝕜} (hAB : IsFullColumnRankPair A B) (D : StackedSVD A B) :
    A * hAB.posDef_conjTranspose_mul_add.1.invSqrt =
      D.L₁ᴴ * (D.K : Matrix (Fin n) (Fin n) 𝕜)ᴴ := by
  have hK_left : (D.K : Matrix (Fin n) (Fin n) 𝕜)ᴴ * (D.K : Matrix (Fin n) (Fin n) 𝕜) = 1 :=
    Matrix.mem_unitaryGroup_iff'.mp D.K.property
  calc A * hAB.posDef_conjTranspose_mul_add.1.invSqrt
      = (D.L₁ᴴ * Matrix.diagonal (fun i ↦ (D.υ i : 𝕜)) *
          (D.K : Matrix (Fin n) (Fin n) 𝕜)ᴴ) *
        ((D.K : Matrix (Fin n) (Fin n) 𝕜) * Matrix.diagonal (fun i ↦ ((D.υ i)⁻¹ : 𝕜)) *
          (D.K : Matrix (Fin n) (Fin n) 𝕜)ᴴ) := by
          rw [D.invSqrt_eq hAB]
          congr 1
          exact D.A_eq
    _ = D.L₁ᴴ *
          (Matrix.diagonal (fun i ↦ (D.υ i : 𝕜)) *
            ((D.K : Matrix (Fin n) (Fin n) 𝕜)ᴴ * (D.K : Matrix (Fin n) (Fin n) 𝕜)) *
            Matrix.diagonal (fun i ↦ ((D.υ i)⁻¹ : 𝕜))) *
          (D.K : Matrix (Fin n) (Fin n) 𝕜)ᴴ := by
        simp only [Matrix.mul_assoc]
    _ = D.L₁ᴴ * (D.K : Matrix (Fin n) (Fin n) 𝕜)ᴴ := by
        rw [hK_left, Matrix.mul_one, Matrix.diagonal_mul_diagonal]
        have hdiag1 :
            Matrix.diagonal (fun i : Fin n ↦ (D.υ i : 𝕜) * ((D.υ i)⁻¹ : 𝕜)) = 1 := by
          rw [← Matrix.diagonal_one]
          congr 1
          ext i
          rw [← RCLike.ofReal_inv, ← RCLike.ofReal_mul,
            mul_inv_cancel₀ (D.υ_pos i).ne', RCLike.ofReal_one]
        rw [hdiag1, Matrix.mul_one]

/-- **Equation (3)** (``, `template.tex:94-103`):
`B * (Aᴴ * A + Bᴴ * B)⁻¹/² = L₂ᴴ * Kᴴ`. -/
theorem StackedSVD.mul_invSqrt_right {A : Matrix (Fin m) (Fin n) 𝕜}
    {B : Matrix (Fin p) (Fin n) 𝕜} (hAB : IsFullColumnRankPair A B) (D : StackedSVD A B) :
    B * hAB.posDef_conjTranspose_mul_add.1.invSqrt =
      D.L₂ᴴ * (D.K : Matrix (Fin n) (Fin n) 𝕜)ᴴ := by
  have hK_left : (D.K : Matrix (Fin n) (Fin n) 𝕜)ᴴ * (D.K : Matrix (Fin n) (Fin n) 𝕜) = 1 :=
    Matrix.mem_unitaryGroup_iff'.mp D.K.property
  calc B * hAB.posDef_conjTranspose_mul_add.1.invSqrt
      = (D.L₂ᴴ * Matrix.diagonal (fun i ↦ (D.υ i : 𝕜)) *
          (D.K : Matrix (Fin n) (Fin n) 𝕜)ᴴ) *
        ((D.K : Matrix (Fin n) (Fin n) 𝕜) * Matrix.diagonal (fun i ↦ ((D.υ i)⁻¹ : 𝕜)) *
          (D.K : Matrix (Fin n) (Fin n) 𝕜)ᴴ) := by
          rw [D.invSqrt_eq hAB]
          congr 1
          exact D.B_eq
    _ = D.L₂ᴴ *
          (Matrix.diagonal (fun i ↦ (D.υ i : 𝕜)) *
            ((D.K : Matrix (Fin n) (Fin n) 𝕜)ᴴ * (D.K : Matrix (Fin n) (Fin n) 𝕜)) *
            Matrix.diagonal (fun i ↦ ((D.υ i)⁻¹ : 𝕜))) *
          (D.K : Matrix (Fin n) (Fin n) 𝕜)ᴴ := by
        simp only [Matrix.mul_assoc]
    _ = D.L₂ᴴ * (D.K : Matrix (Fin n) (Fin n) 𝕜)ᴴ := by
        rw [hK_left, Matrix.mul_one, Matrix.diagonal_mul_diagonal]
        have hdiag1 :
            Matrix.diagonal (fun i : Fin n ↦ (D.υ i : 𝕜) * ((D.υ i)⁻¹ : 𝕜)) = 1 := by
          rw [← Matrix.diagonal_one]
          congr 1
          ext i
          rw [← RCLike.ofReal_inv, ← RCLike.ofReal_mul,
            mul_inv_cancel₀ (D.υ_pos i).ne', RCLike.ofReal_one]
        rw [hdiag1, Matrix.mul_one]

/-- The singular values of `A * (Aᴴ * A + Bᴴ * B)⁻¹/²` equal the singular values of `L₁`
(`template.tex:104-105`). -/
theorem StackedSVD.singularValues_mul_invSqrt_left {A : Matrix (Fin m) (Fin n) 𝕜}
    {B : Matrix (Fin p) (Fin n) 𝕜} (hAB : IsFullColumnRankPair A B) (D : StackedSVD A B) :
    (Matrix.toEuclideanLin
      (A * hAB.posDef_conjTranspose_mul_add.1.invSqrt)).singularValues =
      (Matrix.toEuclideanLin D.L₁).singularValues := by
  rw [D.mul_invSqrt_left hAB]
  change (Matrix.toEuclideanLin (D.L₁ᴴ * ((star D.K : Matrix.unitaryGroup (Fin n) 𝕜) :
    Matrix (Fin n) (Fin n) 𝕜))).singularValues = _
  rw [Matrix.singularValues_toEuclideanLin_mul_unitary,
    Matrix.toEuclideanLin_conjTranspose_eq_adjoint, LinearMap.singularValues_adjoint]

/-- The singular values of `B * (Aᴴ * A + Bᴴ * B)⁻¹/²` equal the singular values of `L₂`
(`template.tex:106`). -/
theorem StackedSVD.singularValues_mul_invSqrt_right {A : Matrix (Fin m) (Fin n) 𝕜}
    {B : Matrix (Fin p) (Fin n) 𝕜} (hAB : IsFullColumnRankPair A B) (D : StackedSVD A B) :
    (Matrix.toEuclideanLin
      (B * hAB.posDef_conjTranspose_mul_add.1.invSqrt)).singularValues =
      (Matrix.toEuclideanLin D.L₂).singularValues := by
  rw [D.mul_invSqrt_right hAB]
  change (Matrix.toEuclideanLin (D.L₂ᴴ * ((star D.K : Matrix.unitaryGroup (Fin n) 𝕜) :
    Matrix (Fin n) (Fin n) 𝕜))).singularValues = _
  rw [Matrix.singularValues_toEuclideanLin_mul_unitary,
    Matrix.toEuclideanLin_conjTranspose_eq_adjoint, LinearMap.singularValues_adjoint]

/-- All singular values at index `k ≥ min r c` of an `r × c` matrix vanish. -/
private theorem singularValues_toEuclideanLin_eq_zero_of_min_le {r c k : ℕ}
    (X : Matrix (Fin r) (Fin c) 𝕜) (hk : min r c ≤ k) :
    (Matrix.toEuclideanLin X).singularValues k = 0 := by
  rcases le_total r c with hrc | hcr
  · have hrk : r ≤ k := by omega
    rw [← LinearMap.singularValues_adjoint, ← Matrix.toEuclideanLin_conjTranspose_eq_adjoint]
    have hfin : Module.finrank 𝕜 (EuclideanSpace 𝕜 (Fin r)) ≤ k := by simpa using hrk
    exact LinearMap.singularValues_of_finrank_le (T := Matrix.toEuclideanLin Xᴴ) hfin
  · have hck : c ≤ k := by omega
    have hfin : Module.finrank 𝕜 (EuclideanSpace 𝕜 (Fin c)) ≤ k := by simpa using hck
    exact LinearMap.singularValues_of_finrank_le (T := Matrix.toEuclideanLin X) hfin

end NormalizedFactors

/-! ### 3. Main Conversion Theorem (Theorem 3.1) -/

section MainTheorem

variable {𝕜 : Type*} [RCLike 𝕜] {m p n : ℕ}

/-- **Theorem 3.1 (Case `n ≤ m`)**: `\alpha_i = \gamma_i` for `i = 0, \dots, n - 1`
(`template.tex:68-69`). -/
theorem gsvAlpha_eq_gamma_of_le {A : Matrix (Fin m) (Fin n) 𝕜} {B : Matrix (Fin p) (Fin n) 𝕜}
    (hAB : IsFullColumnRankPair A B) (D : StackedSVD A B) (hnm : n ≤ m) (i : Fin n) :
    gsvAlpha hAB i = D.gamma ⟨i.1, Nat.lt_min.2 ⟨Nat.lt_of_lt_of_le i.2 hnm, i.2⟩⟩ := by
  rw [gsvAlpha_def, D.singularValues_mul_invSqrt_left hAB, StackedSVD.gamma_def]

/-- **Theorem 3.1 (Case `m ≤ n`, leading indices `i < m`)**: `\alpha_i = \gamma_i` for
`i = 0, \dots, m - 1` (`template.tex:69-70`). -/
theorem gsvAlpha_eq_gamma_of_lt {A : Matrix (Fin m) (Fin n) 𝕜} {B : Matrix (Fin p) (Fin n) 𝕜}
    (hAB : IsFullColumnRankPair A B) (D : StackedSVD A B) (i : Fin n) (hi : i.1 < m) :
    gsvAlpha hAB i = D.gamma ⟨i.1, Nat.lt_min.2 ⟨hi, i.2⟩⟩ := by
  rw [gsvAlpha_def, D.singularValues_mul_invSqrt_left hAB, StackedSVD.gamma_def]

/-- **Theorem 3.1 (Case `m ≤ n`, trailing indices `m ≤ i`)**: `\alpha_i = 0` for
`i = m, \dots, n - 1` (`template.tex:70`). -/
theorem gsvAlpha_eq_zero_of_ge {A : Matrix (Fin m) (Fin n) 𝕜} {B : Matrix (Fin p) (Fin n) 𝕜}
    (hAB : IsFullColumnRankPair A B) (D : StackedSVD A B) (i : Fin n) (hi : m ≤ i.1) :
    gsvAlpha hAB i = 0 := by
  rw [gsvAlpha_def, D.singularValues_mul_invSqrt_left hAB]
  exact singularValues_toEuclideanLin_eq_zero_of_min_le D.L₁ (by omega)

/-- **Theorem 3.1 (Case `n ≤ p`)**: `\beta_i = \theta_i` for `i = 0, \dots, n - 1`
(`template.tex:71-72`). -/
theorem gsvBeta_eq_theta_of_le {A : Matrix (Fin m) (Fin n) 𝕜} {B : Matrix (Fin p) (Fin n) 𝕜}
    (hAB : IsFullColumnRankPair A B) (D : StackedSVD A B) (hnp : n ≤ p) (i : Fin n) :
    gsvBeta hAB i = D.theta ⟨i.1, Nat.lt_min.2 ⟨Nat.lt_of_lt_of_le i.2 hnp, i.2⟩⟩ := by
  rw [gsvBeta_def, D.singularValues_mul_invSqrt_right hAB, StackedSVD.theta_def]
  have hmin : min p n = n := Nat.min_eq_right hnp
  congr 1
  dsimp only
  omega

/-- **Theorem 3.1 (Case `p ≤ n`, leading indices `i < n - p`)**: `\beta_i = 0` for
`i = 0, \dots, n - p - 1` (`template.tex:73`). -/
theorem gsvBeta_eq_zero_of_lt {A : Matrix (Fin m) (Fin n) 𝕜} {B : Matrix (Fin p) (Fin n) 𝕜}
    (hAB : IsFullColumnRankPair A B) (D : StackedSVD A B) (hpn : p ≤ n) (i : Fin n)
    (hi : i.1 < n - p) :
    gsvBeta hAB i = 0 := by
  rw [gsvBeta_def, D.singularValues_mul_invSqrt_right hAB]
  exact singularValues_toEuclideanLin_eq_zero_of_min_le D.L₂ (by omega)

/-- **Theorem 3.1 (Case `p ≤ n`, shifted indices `n - p + j`)**: `\beta_{n - p + j} = \theta_j`
for `j = 0, \dots, p - 1` (`template.tex:72-73`). -/
theorem gsvBeta_eq_theta_of_add {A : Matrix (Fin m) (Fin n) 𝕜} {B : Matrix (Fin p) (Fin n) 𝕜}
    (hAB : IsFullColumnRankPair A B) (D : StackedSVD A B) (hpn : p ≤ n) (j : Fin p) :
    gsvBeta hAB ⟨n - p + j.1, by omega⟩ =
      D.theta ⟨j.1, Nat.lt_min.2 ⟨j.2, lt_of_lt_of_le j.2 hpn⟩⟩ := by
  rw [gsvBeta_def, D.singularValues_mul_invSqrt_right hAB, StackedSVD.theta_def]
  have hmin : min p n = p := Nat.min_eq_left hpn
  congr 1
  dsimp only
  omega

/-- **Theorem 3.1 (`template.tex:66-73`)** for any full-column-rank pair `(A, B)` over an
`RCLike` scalar field `𝕜` and any stacked-matrix SVD `D : StackedSVD A B`. -/
theorem gsv_conversion {A : Matrix (Fin m) (Fin n) 𝕜} {B : Matrix (Fin p) (Fin n) 𝕜}
    (hAB : IsFullColumnRankPair A B) (D : StackedSVD A B) :
    (∀ hnm : n ≤ m, ∀ i : Fin n,
      gsvAlpha hAB i = D.gamma ⟨i.1, Nat.lt_min.2 ⟨Nat.lt_of_lt_of_le i.2 hnm, i.2⟩⟩) ∧
    (m ≤ n →
      (∀ (i : Fin n) (hi : i.1 < m), gsvAlpha hAB i = D.gamma ⟨i.1, Nat.lt_min.2 ⟨hi, i.2⟩⟩) ∧
      (∀ (i : Fin n), m ≤ i.1 → gsvAlpha hAB i = 0)) ∧
    (∀ hnp : n ≤ p, ∀ i : Fin n,
      gsvBeta hAB i = D.theta ⟨i.1, Nat.lt_min.2 ⟨Nat.lt_of_lt_of_le i.2 hnp, i.2⟩⟩) ∧
    (∀ hpn : p ≤ n,
      (∀ (i : Fin n), i.1 < n - p → gsvBeta hAB i = 0) ∧
      (∀ (j : Fin p), gsvBeta hAB ⟨n - p + j.1, by omega⟩ =
        D.theta ⟨j.1, Nat.lt_min.2 ⟨j.2, lt_of_lt_of_le j.2 hpn⟩⟩)) :=
  ⟨fun hnm i ↦ gsvAlpha_eq_gamma_of_le hAB D hnm i,
   fun _ ↦ ⟨fun i hi ↦ gsvAlpha_eq_gamma_of_lt hAB D i hi,
     fun i hi ↦ gsvAlpha_eq_zero_of_ge hAB D i hi⟩,
   fun hnp i ↦ gsvBeta_eq_theta_of_le hAB D hnp i,
   fun hpn ↦ ⟨fun i hi ↦ gsvBeta_eq_zero_of_lt hAB D hpn i hi,
     fun j ↦ gsvBeta_eq_theta_of_add hAB D hpn j⟩⟩

/-- **Theorem 3.1 (`template.tex:66-73`)** specialized to `(m, p, n)`-Grassmann matrix pairs
(GMPs over `ℂ`). -/
theorem gmp_gsv_conversion {A : Matrix (Fin m) (Fin n) ℂ} {B : Matrix (Fin p) (Fin n) ℂ}
    (hAB : IsGrassmanMatrixPair A B) (D : StackedSVD A B) :
    let hAB' : IsFullColumnRankPair A B :=
      (isFullColumnRankPair_iff A B).mpr ((isGrassmanMatrixPair_iff A B).mp hAB)
    (∀ hnm : n ≤ m, ∀ i : Fin n,
      gsvAlpha hAB' i = D.gamma ⟨i.1, Nat.lt_min.2 ⟨Nat.lt_of_lt_of_le i.2 hnm, i.2⟩⟩) ∧
    (m ≤ n →
      (∀ (i : Fin n) (hi : i.1 < m), gsvAlpha hAB' i = D.gamma ⟨i.1, Nat.lt_min.2 ⟨hi, i.2⟩⟩) ∧
      (∀ (i : Fin n), m ≤ i.1 → gsvAlpha hAB' i = 0)) ∧
    (∀ hnp : n ≤ p, ∀ i : Fin n,
      gsvBeta hAB' i = D.theta ⟨i.1, Nat.lt_min.2 ⟨Nat.lt_of_lt_of_le i.2 hnp, i.2⟩⟩) ∧
    (∀ hpn : p ≤ n,
      (∀ (i : Fin n), i.1 < n - p → gsvBeta hAB' i = 0) ∧
      (∀ (j : Fin p), gsvBeta hAB' ⟨n - p + j.1, by omega⟩ =
        D.theta ⟨j.1, Nat.lt_min.2 ⟨j.2, lt_of_lt_of_le j.2 hpn⟩⟩)) :=
  gsv_conversion _ D

/-- **Theorem 3.1 (`template.tex:66-73`)** specialized to `(m, p, n)`-real matrix pairs
(RMPs over `ℝ`). -/
theorem rmp_gsv_conversion {A : Matrix (Fin m) (Fin n) ℝ} {B : Matrix (Fin p) (Fin n) ℝ}
    (hAB : IsRealMatrixPair A B) (D : StackedSVD A B) :
    let hAB' : IsFullColumnRankPair A B :=
      (isFullColumnRankPair_iff A B).mpr ((isRealMatrixPair_iff A B).mp hAB)
    (∀ hnm : n ≤ m, ∀ i : Fin n,
      gsvAlpha hAB' i = D.gamma ⟨i.1, Nat.lt_min.2 ⟨Nat.lt_of_lt_of_le i.2 hnm, i.2⟩⟩) ∧
    (m ≤ n →
      (∀ (i : Fin n) (hi : i.1 < m), gsvAlpha hAB' i = D.gamma ⟨i.1, Nat.lt_min.2 ⟨hi, i.2⟩⟩) ∧
      (∀ (i : Fin n), m ≤ i.1 → gsvAlpha hAB' i = 0)) ∧
    (∀ hnp : n ≤ p, ∀ i : Fin n,
      gsvBeta hAB' i = D.theta ⟨i.1, Nat.lt_min.2 ⟨Nat.lt_of_lt_of_le i.2 hnp, i.2⟩⟩) ∧
    (∀ hpn : p ≤ n,
      (∀ (i : Fin n), i.1 < n - p → gsvBeta hAB' i = 0) ∧
      (∀ (j : Fin p), gsvBeta hAB' ⟨n - p + j.1, by omega⟩ =
        D.theta ⟨j.1, Nat.lt_min.2 ⟨j.2, lt_of_lt_of_le j.2 hpn⟩⟩)) :=
  gsv_conversion _ D

end MainTheorem

end Papers.arxiv_2106_04367

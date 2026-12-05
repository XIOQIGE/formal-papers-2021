module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Perfect Y. Gidisu, Michiel E. Hochstenbach,
   "A Generalized CUR decomposition for matrix pairs", arXiv:2107.03126,
   https://arxiv.org/abs/2107.03126, DOI: https://doi.org/10.1137/21m1432119. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.VanLoanGsvd
public import PaperLib.KnotTheory.TristramLevine.Nullity

import Mathlib.LinearAlgebra.Matrix.Permutation
import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# Generalized Singular Value Decomposition and Truncated GSVD

Formalization of Section 2 (``, lines 249–304) of Perfect Y. Gidisu and
Michiel E. Hochstenbach, *A Generalized CUR decomposition for matrix pairs* (`arXiv:2107.03126`),
inside `namespace Papers.arxiv_2107_03126`.

## Main declarations

* `Papers.arxiv_2107_03126.gcur_exists_fullVanLoanGSVD`,
  `Papers.arxiv_2107_03126.gcur_exists_fullVanLoanGSVD_of_rank_stackRows`,
  `Papers.arxiv_2107_03126.gcur_exists_vanLoanGSVD`,
  `Papers.arxiv_2107_03126.gcur_exists_vanLoanGSVD_of_rank_stackRows`,
  `Papers.arxiv_2107_03126.gcur_fullVanLoanGSVD_diag_and_bounds`,
  `Papers.arxiv_2107_03126.gcur_gsvd_diag_and_bounds`: existence of full and reduced Van Loan
  GSVDs, diagonalization identities, bounds in `[0, 1]`, Pythagorean normalization, ordering, and
  nonincreasing ratio ordering under full column rank of `B`.
* `Papers.arxiv_2107_03126.gcur_factorization_Y`,
  `Papers.arxiv_2107_03126.gcur_gram_congruence`,
  `Papers.arxiv_2107_03126.gcur_gram_inertia`: dual factorization `Y = (X⁻¹)ᵀ`, Gram congruence
  factorizations, and Sylvester inertia / nullity / zero-eigenvalue multiplicity preservation for
  `Aᵀ * A` and `Bᵀ * B`.
* `Papers.arxiv_2107_03126.gcur_similarity_right_inv_left`,
  `Papers.arxiv_2107_03126.gcur_similarity_left_inv_right`,
  `Papers.arxiv_2107_03126.gcur_similarity_inv_right_mul_left`,
  `Papers.arxiv_2107_03126.gcur_eigenvector_Y_left_inv_right`,
  `Papers.arxiv_2107_03126.gcur_eigenvector_Y_right_inv_left`,
  `Papers.arxiv_2107_03126.gcur_eigenvector_X_inv_right_mul_left`,
  `Papers.arxiv_2107_03126.gcur_Y_col_ne_zero`,
  `Papers.arxiv_2107_03126.gcur_X_col_ne_zero`: similarity diagonalizations and eigenvector
  identities for the columns of `Y` and `X`.
* `Papers.arxiv_2107_03126.gcur_trunc_residual`: truncated GSVD residual formulas and prefix/tail
  orthonormal partition identities.
* `Papers.arxiv_2107_03126.gcur_pp1_singular_bounds`,
  `Papers.arxiv_2107_03126.gcur_pp1_gamma_bounds`,
  `Papers.arxiv_2107_03126.gcur_pp1_trunc_norm_bounds`,
  `Papers.arxiv_2107_03126.gcur_singularValue_sigmaMat`,
  `Papers.arxiv_2107_03126.gcur_pp1_singular_bounds_B`,
  `Papers.arxiv_2107_03126.gcur_pp1_trunc_norm_bounds_B`: singular-value sandwiches, ratio bounds
  for `γᵢ`, singular-value identification for `σ`, and truncated GSVD spectral error bounds for
  both `A` and `B`.

## Source correspondence

Corresponds to `gcur.tex` (`arXiv:2107.03126`), Section
`` (lines 249–304):
* `\eqref{gsvd}` (lines 250–260):
  `Papers.arxiv_2107_03126.gcur_exists_fullVanLoanGSVD`,
  `Papers.arxiv_2107_03126.gcur_exists_fullVanLoanGSVD_of_rank_stackRows`,
  `Papers.arxiv_2107_03126.gcur_exists_vanLoanGSVD`,
  `Papers.arxiv_2107_03126.gcur_exists_vanLoanGSVD_of_rank_stackRows`,
  `Papers.arxiv_2107_03126.gcur_fullVanLoanGSVD_diag_and_bounds`,
  `Papers.arxiv_2107_03126.gcur_gsvd_diag_and_bounds`.
* `\eqref{eq:mgsvd}` and congruence/inertia (lines 261–267):
  `Papers.arxiv_2107_03126.gcur_factorization_Y`,
  `Papers.arxiv_2107_03126.gcur_gram_congruence`,
  `Papers.arxiv_2107_03126.gcur_gram_inertia`.
* `\eqref{eqn:matrix_Y}` and eigenvector property (lines 268–276):
  `Papers.arxiv_2107_03126.gcur_similarity_right_inv_left`,
  `Papers.arxiv_2107_03126.gcur_similarity_left_inv_right`,
  `Papers.arxiv_2107_03126.gcur_similarity_inv_right_mul_left`,
  `Papers.arxiv_2107_03126.gcur_eigenvector_Y_left_inv_right`,
  `Papers.arxiv_2107_03126.gcur_eigenvector_Y_right_inv_left`,
  `Papers.arxiv_2107_03126.gcur_eigenvector_X_inv_right_mul_left`,
  `Papers.arxiv_2107_03126.gcur_Y_col_ne_zero`,
  `Papers.arxiv_2107_03126.gcur_X_col_ne_zero`.
* `\eqref{eq:tgsvd}`, `\eqref{eq:pgsvd}` (lines 278–288):
  `Papers.arxiv_2107_03126.gcur_trunc_residual`.
* Proposition 2.1 (``, lines 291–302):
  `Papers.arxiv_2107_03126.gcur_pp1_singular_bounds`,
  `Papers.arxiv_2107_03126.gcur_pp1_gamma_bounds`,
  `Papers.arxiv_2107_03126.gcur_pp1_trunc_norm_bounds`,
  `Papers.arxiv_2107_03126.gcur_singularValue_sigmaMat`,
  `Papers.arxiv_2107_03126.gcur_pp1_singular_bounds_B`,
  `Papers.arxiv_2107_03126.gcur_pp1_trunc_norm_bounds_B`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2107_03126

open Matrix
open scoped Finset

/-! ### Private Helpers -/

section Helpers

private lemma rank_stackRows_eq_of_rank_right {m d n : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ) {B : Matrix (Fin d) (Fin n) ℝ} (hB : B.rank = n) :
    (stackRows A B).rank = n := by
  have hB_eq : B = (stackRows A B).submatrix (Fin.natAdd m) id := by
    ext i j
    simp [stackRows_apply]
  have hle_stack : B.rank ≤ (stackRows A B).rank := by
    conv_lhs => rw [hB_eq]
    exact Matrix.rank_submatrix_le (stackRows A B) (Fin.natAdd m) id
  exact le_antisymm (rank_stackRows_le_right A B) (by omega)

private lemma inv_diagonal_of_ne_zero {n : ℕ} {w : Fin n → ℝ} (hw : ∀ i, w i ≠ 0) :
    (Matrix.diagonal w)⁻¹ = Matrix.diagonal fun i ↦ (w i)⁻¹ :=
  Matrix.inv_eq_right_inv <| by
    rw [Matrix.diagonal_mul_diagonal]
    convert Matrix.diagonal_one
    exact mul_inv_cancel₀ (hw _)

private lemma diag_sq_mul_inv_diag_sq {n : ℕ} (a b : Fin n → ℝ) (hb : ∀ i, b i ≠ 0) :
    Matrix.diagonal (fun i ↦ a i ^ 2) * (Matrix.diagonal (fun i ↦ b i ^ 2))⁻¹ =
      Matrix.diagonal (fun i ↦ a i ^ 2 / b i ^ 2) := by
  rw [inv_diagonal_of_ne_zero (fun i ↦ pow_ne_zero 2 (hb i)), Matrix.diagonal_mul_diagonal]
  simp only [div_eq_mul_inv]

private lemma gram_inertia_of_congr {n : ℕ} {G Dsq Y : Matrix (Fin n) (Fin n) ℝ}
    {w : Fin n → ℝ} (hG_eq : G = Y * Dsq * Yᵀ)
    (hD_eq : Dsq = Matrix.diagonal (fun i ↦ w i ^ 2)) (hY : IsUnit Y) (hG : G.IsHermitian)
    (hD : Dsq.IsHermitian) :
    hG.posInertia = hD.posInertia ∧
      hG.negInertia = hD.negInertia ∧
      G.nullity = Dsq.nullity ∧
      #{i : Fin n | hG.eigenvalues i = 0} = #{i : Fin n | w i = 0} := by
  have hY_det : IsUnit Y.det := (Matrix.isUnit_iff_isUnit_det Y).mp hY
  have hYt_det : IsUnit Yᵀ.det := by
    rw [Matrix.det_transpose]
    exact hY_det
  have hcongr_eq : G = Y * Dsq * Yᴴ := by
    rwa [Matrix.conjTranspose_eq_transpose_of_trivial]
  have keyPos : ∀ {M₁ M₂ : Matrix (Fin n) (Fin n) ℝ} (h₁ : M₁.IsHermitian)
      (h₂ : M₂.IsHermitian), M₁ = M₂ → h₁.posInertia = h₂.posInertia := by
    rintro M₁ M₂ h₁ h₂ rfl
    rfl
  have keyNeg : ∀ {M₁ M₂ : Matrix (Fin n) (Fin n) ℝ} (h₁ : M₁.IsHermitian)
      (h₂ : M₂.IsHermitian), M₁ = M₂ → h₁.negInertia = h₂.negInertia := by
    rintro M₁ M₂ h₁ h₂ rfl
    rfl
  have hpos : hG.posInertia = hD.posInertia := by
    rw [keyPos hG (Matrix.isHermitian_mul_mul_conjTranspose Y hD) hcongr_eq]
    exact Matrix.IsHermitian.posInertia_congr hY_det hD
  have hneg : hG.negInertia = hD.negInertia := by
    rw [keyNeg hG (Matrix.isHermitian_mul_mul_conjTranspose Y hD) hcongr_eq]
    exact Matrix.IsHermitian.negInertia_congr hY_det hD
  have hnull : G.nullity = Dsq.nullity := by
    rw [hG_eq]
    exact Matrix.nullity_congr hY_det hYt_det Dsq
  have heig : #{i : Fin n | hG.eigenvalues i = 0} = #{i : Fin n | w i = 0} := by
    classical
    rw [Matrix.IsHermitian.card_eigenvalues_eq_zero hG, hnull, hD_eq, Matrix.nullity_diagonal]
    congr 1
    ext i
    simp
  exact ⟨hpos, hneg, hnull, heig⟩

private lemma mul_diag_inv_mulVec_col {n : ℕ} {P : Matrix (Fin n) (Fin n) ℝ} (hP : IsUnit P)
    (w : Fin n → ℝ) (i : Fin n) :
    (P * Matrix.diagonal w * P⁻¹) *ᵥ (P.col i) = w i • P.col i := by
  have hP_det : IsUnit P.det := (Matrix.isUnit_iff_isUnit_det P).mp hP
  rw [← Matrix.mulVec_single_one P i, Matrix.mulVec_mulVec, Matrix.mul_assoc, Matrix.mul_assoc,
    Matrix.nonsing_inv_mul P hP_det, Matrix.mul_one, ← Matrix.mulVec_mulVec,
    Matrix.diagonal_mulVec_single, mul_one, Matrix.mulVec_single, op_smul_eq_smul,
    Matrix.mulVec_single_one]

private lemma col_ne_zero_of_isUnit {n : ℕ} {P : Matrix (Fin n) (Fin n) ℝ} (hP : IsUnit P)
    (i : Fin n) : P.col i ≠ 0 := by
  intro hcol
  have hinj : Function.Injective P.mulVec := Matrix.mulVec_injective_iff_isUnit.mpr hP
  have h0 : P *ᵥ Pi.single i (1 : ℝ) = P *ᵥ 0 := by
    rw [Matrix.mulVec_single_one, hcol, Matrix.mulVec_zero]
  have hsingle := congrFun (hinj h0) i
  simp at hsingle

private lemma prefixCols_transpose_mul_tailCols {p n k : ℕ} (hk : k ≤ n)
    {Q : Matrix (Fin p) (Fin n) ℝ} (hQ : Q.IsOrthonormalCols) :
    (leadingCols hk Q)ᵀ * tailCols hk Q = 0 := by
  ext i j
  have hQgram := congrFun (congrFun (Matrix.isOrthonormalCols_iff.mp hQ) (Fin.castLE hk i))
    ⟨k + j.1, by omega⟩
  have hne : Fin.castLE hk i ≠ ⟨k + j.1, by omega⟩ := fun h ↦ by
    have hv := congrArg Fin.val h
    dsimp at hv
    omega
  rw [Matrix.one_apply_ne hne] at hQgram
  simpa only [Matrix.mul_apply, Matrix.transpose_apply, leadingCols_apply, tailCols_apply,
    Matrix.zero_apply] using hQgram

private lemma isOrthonormalCols_revPermMatrix (n : ℕ) :
    (Fin.revPerm.permMatrix ℝ : Matrix (Fin n) (Fin n) ℝ).IsOrthonormalCols := by
  rw [Matrix.isOrthonormalCols_iff, Matrix.transpose_permMatrix, ← Matrix.permMatrix_mul,
    mul_inv_cancel, Matrix.permMatrix_one]

private lemma revPermMatrix_mul_diagonal_rev_mul_transpose {n : ℕ} (d : Fin n → ℝ) :
    (Fin.revPerm.permMatrix ℝ) * Matrix.diagonal (d ∘ Fin.rev) *
        (Fin.revPerm.permMatrix ℝ)ᵀ =
      Matrix.diagonal d := by
  rw [Matrix.transpose_permMatrix, show Fin.revPerm⁻¹ = Fin.revPerm from rfl]
  change Fin.revPerm.toPEquiv.toMatrix * Matrix.diagonal (d ∘ Fin.rev) *
    Fin.revPerm.toPEquiv.toMatrix = Matrix.diagonal d
  rw [PEquiv.toMatrix_toPEquiv_mul, PEquiv.mul_toMatrix_toPEquiv, Matrix.submatrix_submatrix]
  ext i j
  by_cases hij : i = j
  · subst hij
    simp [Fin.revPerm_apply, Fin.rev_rev]
  · have hne : Fin.rev i ≠ Fin.rev j := fun h ↦ hij (Fin.rev_injective h)
    simp [Fin.revPerm_apply, hij, hne]

private lemma singularValue_diagonal_of_monotone {n : ℕ} {d : Fin n → ℝ} (hd : ∀ i, 0 ≤ d i)
    (hmono : Monotone d) (i : Fin n) :
    (Matrix.diagonal d).singularValue i = d (Fin.rev i) := by
  have hP := isOrthonormalCols_revPermMatrix n
  have hanti : Antitone (d ∘ Fin.rev) := fun a b hab ↦ hmono (Fin.rev_le_rev.mpr hab)
  rw [← revPermMatrix_mul_diagonal_rev_mul_transpose d, Matrix.mul_assoc, hP.singularValue_mul_left,
    hP.singularValue_mul_transpose_right]
  exact singularValue_diagonal_of_antitone (fun j ↦ hd (Fin.rev j)) hanti i

end Helpers

/-! ### 1. Existence, Diagonalization, and Generalized Singular Value Bounds -/

section ExistenceAndDiag

/-- Existence of a full Van Loan GSVD when `n ≤ d` and `B` has full column rank `n`. -/
theorem gcur_exists_fullVanLoanGSVD {m d n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    {B : Matrix (Fin d) (Fin n) ℝ} (hnd : n ≤ d) (hB : B.rank = n) :
    ∃ D : FullVanLoanGSVD m d n, D.IsFullGSVD A B :=
  exists_fullVanLoanGSVD hnd (rank_stackRows_eq_of_rank_right A hB)

/-- Existence of a full Van Loan GSVD when `n ≤ d` and `(stackRows A B).rank = n`. -/
theorem gcur_exists_fullVanLoanGSVD_of_rank_stackRows {m d n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    {B : Matrix (Fin d) (Fin n) ℝ} (hnd : n ≤ d) (hrank : (stackRows A B).rank = n) :
    ∃ D : FullVanLoanGSVD m d n, D.IsFullGSVD A B :=
  exists_fullVanLoanGSVD hnd hrank

/-- Existence of a reduced Van Loan GSVD when `n ≤ m`, `n ≤ d`, and `B` has full column rank
`n`. -/
theorem gcur_exists_vanLoanGSVD {m d n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    {B : Matrix (Fin d) (Fin n) ℝ} (hnm : n ≤ m) (hnd : n ≤ d) (hB : B.rank = n) :
    ∃ D : VanLoanGSVD m d n, D.IsGSVD A B :=
  exists_vanLoanGSVD_of_rank_eq hnm hnd hB

/-- Existence of a reduced Van Loan GSVD when `n ≤ m`, `n ≤ d`, and `(stackRows A B).rank = n`. -/
theorem gcur_exists_vanLoanGSVD_of_rank_stackRows {m d n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    {B : Matrix (Fin d) (Fin n) ℝ} (hnm : n ≤ m) (hnd : n ≤ d)
    (hrank : (stackRows A B).rank = n) :
    ∃ D : VanLoanGSVD m d n, D.IsGSVD A B :=
  exists_vanLoanGSVD hnm hnd hrank

/-- Diagonalization equations, `[0, 1]` bounds, Pythagorean identity, monotonicity, and ratio
ordering for a full Van Loan GSVD `D.IsFullGSVD A B`. -/
theorem gcur_fullVanLoanGSVD_diag_and_bounds {m d n : ℕ} {D : FullVanLoanGSVD m d n}
    {A : Matrix (Fin m) (Fin n) ℝ} {B : Matrix (Fin d) (Fin n) ℝ} (h : D.IsFullGSVD A B) :
    D.Uᵀ * A * D.X = D.gammaRect ∧
      D.Vᵀ * B * D.X = D.sigmaRect ∧
      (∀ i, 0 ≤ D.γ i ∧ D.γ i ≤ 1) ∧
      (∀ i, 0 ≤ D.σ i ∧ D.σ i ≤ 1) ∧
      (∀ i, D.γ i ^ 2 + D.σ i ^ 2 = 1) ∧
      Antitone D.γ ∧
      Monotone D.σ ∧
      (B.rank = n → (∀ i, 0 < D.σ i) ∧ Antitone (fun i ↦ D.γ i / D.σ i)) := by
  rcases (FullVanLoanGSVD.isFullGSVD_iff D A B).mp h with
    ⟨hU, hV, hX, hγ_b, hσ_b, hgs, hγ_anti, hσ_mono, hA, hB_eq⟩
  have hX_det : IsUnit D.X.det := (Matrix.isUnit_iff_isUnit_det D.X).mp hX
  have hYX : D.Yᵀ * D.X = 1 := by
    rw [FullVanLoanGSVD.transpose_Y, Matrix.nonsing_inv_mul D.X hX_det]
  have hUAX : D.Uᵀ * A * D.X = D.gammaRect := by
    rw [hA]
    calc D.Uᵀ * (D.U * D.gammaRect * D.Yᵀ) * D.X
        = (D.Uᵀ * D.U) * D.gammaRect * (D.Yᵀ * D.X) := by simp only [Matrix.mul_assoc]
      _ = D.gammaRect := by rw [hU, hYX, Matrix.one_mul, Matrix.mul_one]
  have hVBX : D.Vᵀ * B * D.X = D.sigmaRect := by
    rw [hB_eq]
    calc D.Vᵀ * (D.V * D.sigmaRect * D.Yᵀ) * D.X
        = (D.Vᵀ * D.V) * D.sigmaRect * (D.Yᵀ * D.X) := by simp only [Matrix.mul_assoc]
      _ = D.sigmaRect := by rw [hV, hYX, Matrix.one_mul, Matrix.mul_one]
  refine ⟨hUAX, hVBX, hγ_b, hσ_b, hgs, hγ_anti, hσ_mono, fun hBrank ↦ ?_⟩
  have hσ_pos : ∀ i, 0 < D.σ i := fun i ↦ by
    refine lt_of_le_of_ne (hσ_b i).1 fun h0 ↦ ?_
    have hinjB : Function.Injective B.mulVec :=
      (Matrix.rank_eq_card_iff_mulVec_injective B).mp
        (by simpa only [Fintype.card_fin] using hBrank)
    have hrect_zero : D.sigmaRect *ᵥ Pi.single i (1 : ℝ) = 0 := by
      ext r
      rw [Matrix.mulVec_single_one, Matrix.col_apply, FullVanLoanGSVD.sigmaRect_apply]
      split_ifs <;> simp [← h0]
    have hB_vec : B *ᵥ (D.X *ᵥ Pi.single i (1 : ℝ)) = 0 := by
      rw [Matrix.mulVec_mulVec, hB_eq, Matrix.mul_assoc (D.V * D.sigmaRect), hYX, Matrix.mul_one,
        ← Matrix.mulVec_mulVec, hrect_zero, Matrix.mulVec_zero]
    have hX_vec : D.X *ᵥ Pi.single i (1 : ℝ) = 0 :=
      hinjB (hB_vec.trans (Matrix.mulVec_zero B).symm)
    have hsingle := (Matrix.mulVec_injective_iff_isUnit.mpr hX)
      (hX_vec.trans (Matrix.mulVec_zero D.X).symm)
    have h1 := congrFun hsingle i
    simp at h1
  exact ⟨hσ_pos, fun a b hab ↦
    div_le_div₀ (hγ_b a).1 (hγ_anti hab) (hσ_pos a) (hσ_mono hab)⟩

/-- Diagonalization equations, `[0, 1]` bounds, Pythagorean identity, monotonicity, and ratio
ordering for a reduced Van Loan GSVD `D.IsGSVD A B`. -/
theorem gcur_gsvd_diag_and_bounds {m d n : ℕ} {D : VanLoanGSVD m d n}
    {A : Matrix (Fin m) (Fin n) ℝ} {B : Matrix (Fin d) (Fin n) ℝ} (h : D.IsGSVD A B) :
    D.Uᵀ * A * D.X = D.gammaMat ∧
      D.Vᵀ * B * D.X = D.sigmaMat ∧
      (∀ i, 0 ≤ D.γ i ∧ D.γ i ≤ 1) ∧
      (∀ i, 0 ≤ D.σ i ∧ D.σ i ≤ 1) ∧
      (∀ i, D.γ i ^ 2 + D.σ i ^ 2 = 1) ∧
      Antitone D.γ ∧
      Monotone D.σ ∧
      (B.rank = n → (∀ i, 0 < D.σ i) ∧ Antitone (fun i ↦ D.γ i / D.σ i)) := by
  refine ⟨h.transpose_U_mul_mul_X, h.transpose_V_mul_mul_X, h.2.2.2.1, h.2.2.2.2.1,
    h.2.2.2.2.2.1, h.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.1, fun hBrank ↦ ?_⟩
  have hσ_pos : ∀ i, 0 < D.σ i := h.rank_right_eq_iff_forall_sigma_pos.mp hBrank
  exact ⟨hσ_pos, fun a b hab ↦
    div_le_div₀ (h.2.2.2.1 a).1 (h.2.2.2.2.2.2.1 hab) (hσ_pos a) (h.2.2.2.2.2.2.2.1 hab)⟩

end ExistenceAndDiag

/-! ### 2. Dual Factor `Y = (X⁻¹)ᵀ`, Congruence, Inertia, Similarity, and Eigenvectors -/

section DualAndSimilarity

/-- Dual GSVD factorization in terms of `D.Y = (D.X⁻¹)ᵀ`, together with `D.X = (D.Yᵀ)⁻¹`. -/
theorem gcur_factorization_Y {m d n : ℕ} {D : VanLoanGSVD m d n}
    {A : Matrix (Fin m) (Fin n) ℝ} {B : Matrix (Fin d) (Fin n) ℝ} (h : D.IsGSVD A B) :
    A = D.U * D.gammaMat * D.Yᵀ ∧
      B = D.V * D.sigmaMat * D.Yᵀ ∧
      D.Y = (D.X⁻¹)ᵀ ∧
      D.X = (D.Yᵀ)⁻¹ :=
  ⟨h.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2, VanLoanGSVD.Y_def D,
    (Matrix.inv_eq_right_inv h.transpose_Y_mul_X).symm⟩

/-- Gram congruence factorizations `Aᵀ * A = D.Y * (D.gammaMatᵀ * D.gammaMat) * D.Yᵀ` and
`Bᵀ * B = D.Y * (D.sigmaMatᵀ * D.sigmaMat) * D.Yᵀ`. -/
theorem gcur_gram_congruence {m d n : ℕ} {D : VanLoanGSVD m d n}
    {A : Matrix (Fin m) (Fin n) ℝ} {B : Matrix (Fin d) (Fin n) ℝ} (h : D.IsGSVD A B) :
    Aᵀ * A = D.Y * (D.gammaMatᵀ * D.gammaMat) * D.Yᵀ ∧
      Bᵀ * B = D.Y * (D.sigmaMatᵀ * D.sigmaMat) * D.Yᵀ :=
  ⟨h.transpose_mul_self_eq_Y_gamma, h.transpose_mul_self_eq_Y_sigma⟩

/-- Sylvester inertia, nullity, and zero-eigenvalue multiplicity preservation between `Aᵀ * A`
and `D.gammaMatᵀ * D.gammaMat`, and between `Bᵀ * B` and `D.sigmaMatᵀ * D.sigmaMat`. -/
theorem gcur_gram_inertia {m d n : ℕ} {D : VanLoanGSVD m d n}
    {A : Matrix (Fin m) (Fin n) ℝ} {B : Matrix (Fin d) (Fin n) ℝ} (h : D.IsGSVD A B) :
    let hAA : (Aᵀ * A).IsHermitian :=
      Matrix.conjTranspose_eq_transpose_of_trivial A ▸ Matrix.isHermitian_conjTranspose_mul_self A
    let hG : (D.gammaMatᵀ * D.gammaMat).IsHermitian :=
      Matrix.conjTranspose_eq_transpose_of_trivial D.gammaMat ▸
        Matrix.isHermitian_conjTranspose_mul_self D.gammaMat
    let hBB : (Bᵀ * B).IsHermitian :=
      Matrix.conjTranspose_eq_transpose_of_trivial B ▸ Matrix.isHermitian_conjTranspose_mul_self B
    let hS : (D.sigmaMatᵀ * D.sigmaMat).IsHermitian :=
      Matrix.conjTranspose_eq_transpose_of_trivial D.sigmaMat ▸
        Matrix.isHermitian_conjTranspose_mul_self D.sigmaMat
    (hAA.posInertia = hG.posInertia ∧
      hAA.negInertia = hG.negInertia ∧
      (Aᵀ * A).nullity = (D.gammaMatᵀ * D.gammaMat).nullity ∧
      #{i : Fin n | hAA.eigenvalues i = 0} = #{i : Fin n | D.γ i = 0}) ∧
    (hBB.posInertia = hS.posInertia ∧
      hBB.negInertia = hS.negInertia ∧
      (Bᵀ * B).nullity = (D.sigmaMatᵀ * D.sigmaMat).nullity ∧
      #{i : Fin n | hBB.eigenvalues i = 0} = #{i : Fin n | D.σ i = 0}) := by
  have hG_diag : D.gammaMatᵀ * D.gammaMat = Matrix.diagonal (fun i ↦ D.γ i ^ 2) := by
    rw [VanLoanGSVD.transpose_gammaMat, VanLoanGSVD.gammaMat_def, Matrix.diagonal_mul_diagonal]
    simp only [sq]
  have hS_diag : D.sigmaMatᵀ * D.sigmaMat = Matrix.diagonal (fun i ↦ D.σ i ^ 2) := by
    rw [VanLoanGSVD.transpose_sigmaMat, VanLoanGSVD.sigmaMat_def, Matrix.diagonal_mul_diagonal]
    simp only [sq]
  exact ⟨gram_inertia_of_congr h.transpose_mul_self_eq_Y_gamma hG_diag h.isUnit_Y _ _,
    gram_inertia_of_congr h.transpose_mul_self_eq_Y_sigma hS_diag h.isUnit_Y _ _⟩

/-- Similarity transformation for `(Bᵀ * B) * (Aᵀ * A)⁻¹` via `D.Y` when `A.rank = n`. -/
theorem gcur_similarity_right_inv_left {m d n : ℕ} {D : VanLoanGSVD m d n}
    {A : Matrix (Fin m) (Fin n) ℝ} {B : Matrix (Fin d) (Fin n) ℝ}
    (h : D.IsGSVD A B) (hA : A.rank = n) :
    (Bᵀ * B) * (Aᵀ * A)⁻¹ =
      D.Y * (D.sigmaMatᵀ * D.sigmaMat) * (D.gammaMatᵀ * D.gammaMat)⁻¹ * D.Y⁻¹ ∧
      D.Y * (D.sigmaMatᵀ * D.sigmaMat) * (D.gammaMatᵀ * D.gammaMat)⁻¹ * D.Y⁻¹ =
        D.Y * Matrix.diagonal (fun i ↦ D.σ i ^ 2 / D.γ i ^ 2) * D.Y⁻¹ := by
  have hγ_pos : ∀ i, 0 < D.γ i := h.rank_left_eq_iff_forall_gamma_pos.mp hA
  have hmid : D.Y * (D.sigmaMatᵀ * D.sigmaMat) * (D.gammaMatᵀ * D.gammaMat)⁻¹ * D.Y⁻¹ =
      D.Y * Matrix.diagonal (fun i ↦ D.σ i ^ 2 / D.γ i ^ 2) * D.Y⁻¹ := by
    rw [VanLoanGSVD.transpose_sigmaMat, VanLoanGSVD.sigmaMat_def, VanLoanGSVD.transpose_gammaMat,
      VanLoanGSVD.gammaMat_def, Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
    simp only [← sq]
    rw [Matrix.mul_assoc D.Y, diag_sq_mul_inv_diag_sq D.σ D.γ fun i ↦ (hγ_pos i).ne']
  exact ⟨(h.transpose_mul_self_right_mul_inv_left hA).trans hmid.symm, hmid⟩

/-- Similarity transformation for `(Aᵀ * A) * (Bᵀ * B)⁻¹` via `D.Y` when `B.rank = n`. -/
theorem gcur_similarity_left_inv_right {m d n : ℕ} {D : VanLoanGSVD m d n}
    {A : Matrix (Fin m) (Fin n) ℝ} {B : Matrix (Fin d) (Fin n) ℝ}
    (h : D.IsGSVD A B) (hB : B.rank = n) :
    (Aᵀ * A) * (Bᵀ * B)⁻¹ =
      D.Y * (D.gammaMatᵀ * D.gammaMat) * (D.sigmaMatᵀ * D.sigmaMat)⁻¹ * D.Y⁻¹ ∧
      D.Y * (D.gammaMatᵀ * D.gammaMat) * (D.sigmaMatᵀ * D.sigmaMat)⁻¹ * D.Y⁻¹ =
        D.Y * Matrix.diagonal (fun i ↦ D.γ i ^ 2 / D.σ i ^ 2) * D.Y⁻¹ := by
  have hσ_pos : ∀ i, 0 < D.σ i := h.rank_right_eq_iff_forall_sigma_pos.mp hB
  have hmid : D.Y * (D.gammaMatᵀ * D.gammaMat) * (D.sigmaMatᵀ * D.sigmaMat)⁻¹ * D.Y⁻¹ =
      D.Y * Matrix.diagonal (fun i ↦ D.γ i ^ 2 / D.σ i ^ 2) * D.Y⁻¹ := by
    rw [VanLoanGSVD.transpose_gammaMat, VanLoanGSVD.gammaMat_def, VanLoanGSVD.transpose_sigmaMat,
      VanLoanGSVD.sigmaMat_def, Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
    simp only [← sq]
    rw [Matrix.mul_assoc D.Y, diag_sq_mul_inv_diag_sq D.γ D.σ fun i ↦ (hσ_pos i).ne']
  exact ⟨(h.transpose_mul_self_left_mul_inv_right hB).trans hmid.symm, hmid⟩

/-- Similarity transformation for `(Bᵀ * B)⁻¹ * (Aᵀ * A)` via `D.X = (D.Yᵀ)⁻¹` when
`B.rank = n`. -/
theorem gcur_similarity_inv_right_mul_left {m d n : ℕ} {D : VanLoanGSVD m d n}
    {A : Matrix (Fin m) (Fin n) ℝ} {B : Matrix (Fin d) (Fin n) ℝ}
    (h : D.IsGSVD A B) (hB : B.rank = n) :
    (Bᵀ * B)⁻¹ * (Aᵀ * A) =
      D.X * Matrix.diagonal (fun i ↦ D.γ i ^ 2 / D.σ i ^ 2) * D.X⁻¹ := by
  have hsymA : (Aᵀ * A)ᵀ = Aᵀ * A := by
    rw [Matrix.transpose_mul, Matrix.transpose_transpose]
  have hsymB : (Bᵀ * B)ᵀ = Bᵀ * B := by
    rw [Matrix.transpose_mul, Matrix.transpose_transpose]
  have ht : (Bᵀ * B)⁻¹ * (Aᵀ * A) = ((Aᵀ * A) * (Bᵀ * B)⁻¹)ᵀ := by
    rw [Matrix.transpose_mul, Matrix.transpose_nonsing_inv, hsymB, hsymA]
  rw [ht, h.transpose_mul_self_left_mul_inv_right hB, Matrix.transpose_mul, Matrix.transpose_mul,
    Matrix.transpose_nonsing_inv, Matrix.diagonal_transpose, Matrix.inv_eq_right_inv
      h.transpose_Y_mul_X, VanLoanGSVD.transpose_Y, Matrix.mul_assoc]

/-- Each column `D.Y.col i` is an eigenvector of `(Aᵀ * A) * (Bᵀ * B)⁻¹` with eigenvalue
`D.γ i ^ 2 / D.σ i ^ 2` when `B.rank = n`. -/
theorem gcur_eigenvector_Y_left_inv_right {m d n : ℕ} {D : VanLoanGSVD m d n}
    {A : Matrix (Fin m) (Fin n) ℝ} {B : Matrix (Fin d) (Fin n) ℝ}
    (h : D.IsGSVD A B) (hB : B.rank = n) (i : Fin n) :
    ((Aᵀ * A) * (Bᵀ * B)⁻¹) *ᵥ (D.Y.col i) = (D.γ i ^ 2 / D.σ i ^ 2) • (D.Y.col i) := by
  rw [h.transpose_mul_self_left_mul_inv_right hB]
  exact mul_diag_inv_mulVec_col h.isUnit_Y (fun j ↦ D.γ j ^ 2 / D.σ j ^ 2) i

/-- Each column `D.Y.col i` is an eigenvector of `(Bᵀ * B) * (Aᵀ * A)⁻¹` with eigenvalue
`D.σ i ^ 2 / D.γ i ^ 2` when `A.rank = n`. -/
theorem gcur_eigenvector_Y_right_inv_left {m d n : ℕ} {D : VanLoanGSVD m d n}
    {A : Matrix (Fin m) (Fin n) ℝ} {B : Matrix (Fin d) (Fin n) ℝ}
    (h : D.IsGSVD A B) (hA : A.rank = n) (i : Fin n) :
    ((Bᵀ * B) * (Aᵀ * A)⁻¹) *ᵥ (D.Y.col i) = (D.σ i ^ 2 / D.γ i ^ 2) • (D.Y.col i) := by
  rw [h.transpose_mul_self_right_mul_inv_left hA]
  exact mul_diag_inv_mulVec_col h.isUnit_Y (fun j ↦ D.σ j ^ 2 / D.γ j ^ 2) i

/-- Each column `D.X.col i` is an eigenvector of `(Bᵀ * B)⁻¹ * (Aᵀ * A)` with eigenvalue
`D.γ i ^ 2 / D.σ i ^ 2` when `B.rank = n`. -/
theorem gcur_eigenvector_X_inv_right_mul_left {m d n : ℕ} {D : VanLoanGSVD m d n}
    {A : Matrix (Fin m) (Fin n) ℝ} {B : Matrix (Fin d) (Fin n) ℝ}
    (h : D.IsGSVD A B) (hB : B.rank = n) (i : Fin n) :
    ((Bᵀ * B)⁻¹ * (Aᵀ * A)) *ᵥ (D.X.col i) = (D.γ i ^ 2 / D.σ i ^ 2) • (D.X.col i) := by
  rw [gcur_similarity_inv_right_mul_left h hB]
  exact mul_diag_inv_mulVec_col h.2.2.1 (fun j ↦ D.γ j ^ 2 / D.σ j ^ 2) i

/-- Every column `D.Y.col i` is nonzero. -/
theorem gcur_Y_col_ne_zero {m d n : ℕ} {D : VanLoanGSVD m d n}
    {A : Matrix (Fin m) (Fin n) ℝ} {B : Matrix (Fin d) (Fin n) ℝ}
    (h : D.IsGSVD A B) (i : Fin n) : D.Y.col i ≠ 0 :=
  col_ne_zero_of_isUnit h.isUnit_Y i

/-- Every column `D.X.col i` is nonzero. -/
theorem gcur_X_col_ne_zero {m d n : ℕ} {D : VanLoanGSVD m d n}
    {A : Matrix (Fin m) (Fin n) ℝ} {B : Matrix (Fin d) (Fin n) ℝ}
    (h : D.IsGSVD A B) (i : Fin n) : D.X.col i ≠ 0 :=
  col_ne_zero_of_isUnit h.2.2.1 i

end DualAndSimilarity

/-! ### 3. Truncated GSVD and Partition Orthogonality -/

section TruncatedPartition

/-- Residual factorizations of the `k`-term truncated GSVD approximations `D.truncApproxA hk` and
`D.truncApproxB hk`, together with prefix/tail orthogonality and orthonormal-column properties of
the partitioned factors `U` and `V` for `k ≤ n`. -/
theorem gcur_trunc_residual {m d n k : ℕ} {D : VanLoanGSVD m d n}
    {A : Matrix (Fin m) (Fin n) ℝ} {B : Matrix (Fin d) (Fin n) ℝ}
    (h : D.IsGSVD A B) (hk : k ≤ n) :
    A - D.truncApproxA hk = tailCols hk D.U * D.gammaTail hk * (tailCols hk D.Y)ᵀ ∧
      B - D.truncApproxB hk = tailCols hk D.V * D.sigmaTail hk * (tailCols hk D.Y)ᵀ ∧
      (leadingCols hk D.U)ᵀ * tailCols hk D.U = 0 ∧
      (leadingCols hk D.V)ᵀ * tailCols hk D.V = 0 ∧
      (leadingCols hk D.U).IsOrthonormalCols ∧
      (tailCols hk D.U).IsOrthonormalCols ∧
      (leadingCols hk D.V).IsOrthonormalCols ∧
      (tailCols hk D.V).IsOrthonormalCols :=
  ⟨h.sub_truncApproxA_eq hk, h.sub_truncApproxB_eq hk,
    prefixCols_transpose_mul_tailCols hk h.1, prefixCols_transpose_mul_tailCols hk h.2.1,
    h.1.leadingCols hk, h.1.tailCols hk, h.2.1.leadingCols hk, h.2.1.tailCols hk⟩

end TruncatedPartition

/-! ### 4. Singular-Value and Truncated-Norm Bounds -/

section PropOneBounds

/-- Singular-value sandwich for `A` in terms of `D.γ i` and the extreme singular values of
`D.Y`. -/
theorem gcur_pp1_singular_bounds {m d n : ℕ} {D : VanLoanGSVD m d n}
    {A : Matrix (Fin m) (Fin n) ℝ} {B : Matrix (Fin d) (Fin n) ℝ}
    (h : D.IsGSVD A B) (i : Fin n) :
    D.γ i * D.Y.minSingularValue ≤ A.singularValue i ∧
      A.singularValue i = (D.U * D.gammaMat * D.Yᵀ).singularValue i ∧
      (D.U * D.gammaMat * D.Yᵀ).singularValue i ≤ D.gammaMat.singularValue i * spectralNorm D.Y ∧
      D.gammaMat.singularValue i * spectralNorm D.Y = D.γ i * spectralNorm D.Y := by
  have hγ_sv : D.gammaMat.singularValue i = D.γ i := by
    rw [VanLoanGSVD.gammaMat_def]
    exact singularValue_diagonal_of_antitone (fun j ↦ (h.2.2.2.1 j).1) h.2.2.2.2.2.2.1 i
  have hA_eq : A.singularValue i = (D.U * D.gammaMat * D.Yᵀ).singularValue i :=
    congrArg (fun M ↦ M.singularValue i) h.2.2.2.2.2.2.2.2.1
  have hupper : (D.U * D.gammaMat * D.Yᵀ).singularValue i ≤
      D.gammaMat.singularValue i * spectralNorm D.Y := by
    rw [Matrix.mul_assoc, h.1.singularValue_mul_left, ← spectralNorm_transpose D.Y]
    exact singularValue_mul_le_mul_spectralNorm D.gammaMat D.Yᵀ i
  exact ⟨h.gamma_mul_minSingularValue_Y_le_singularValue i, hA_eq, hupper,
    by rw [hγ_sv]⟩

/-- Two-sided bounds for `D.γ i` in terms of `A.singularValue i`, `spectralNorm D.Y`, and
`spectralNorm D.Y⁻¹`, together with `D.Uᵀ * A * D.Y⁻¹ᵀ = D.gammaMat`. -/
theorem gcur_pp1_gamma_bounds {m d n : ℕ} {D : VanLoanGSVD m d n}
    {A : Matrix (Fin m) (Fin n) ℝ} {B : Matrix (Fin d) (Fin n) ℝ}
    (h : D.IsGSVD A B) (i : Fin n) :
    A.singularValue i / spectralNorm D.Y ≤ D.γ i ∧
      D.γ i = D.gammaMat.singularValue i ∧
      D.gammaMat.singularValue i = (D.Uᵀ * A * D.Y⁻¹ᵀ).singularValue i ∧
      (D.Uᵀ * A * D.Y⁻¹ᵀ).singularValue i ≤ A.singularValue i * spectralNorm D.Y⁻¹ ∧
      D.Uᵀ * A * D.Y⁻¹ᵀ = D.gammaMat := by
  have hdiag : D.Uᵀ * A * D.Y⁻¹ᵀ = D.gammaMat := by
    rw [Matrix.transpose_nonsing_inv D.Y, Matrix.inv_eq_right_inv h.transpose_Y_mul_X]
    exact h.transpose_U_mul_mul_X
  have hγ_sv : D.γ i = D.gammaMat.singularValue i := by
    rw [VanLoanGSVD.gammaMat_def]
    exact (singularValue_diagonal_of_antitone (fun j ↦ (h.2.2.2.1 j).1) h.2.2.2.2.2.2.1 i).symm
  have hsv_eq : D.gammaMat.singularValue i = (D.Uᵀ * A * D.Y⁻¹ᵀ).singularValue i :=
    congrArg (fun M ↦ M.singularValue i) hdiag.symm
  have hupper : (D.Uᵀ * A * D.Y⁻¹ᵀ).singularValue i ≤ A.singularValue i * spectralNorm D.Y⁻¹ := by
    rw [← hsv_eq, ← hγ_sv]
    exact h.gamma_le_singularValue_mul_spectralNorm_Y_inv i
  exact ⟨h.singularValue_div_spectralNorm_Y_le_gamma i, hγ_sv, hsv_eq, hupper, hdiag⟩

/-- Two-sided spectral-norm error bounds for the `k`-term truncated GSVD approximation of `A` when
`k < n`. -/
theorem gcur_pp1_trunc_norm_bounds {m d n k : ℕ} {D : VanLoanGSVD m d n}
    {A : Matrix (Fin m) (Fin n) ℝ} {B : Matrix (Fin d) (Fin n) ℝ}
    (h : D.IsGSVD A B) (hk : k < n) :
    D.γ ⟨k, hk⟩ * (tailCols hk.le D.Y).minSingularValue ≤
        spectralNorm (A - D.truncApproxA hk.le) ∧
      spectralNorm (A - D.truncApproxA hk.le) ≤
        D.γ ⟨k, hk⟩ * spectralNorm (tailCols hk.le D.Y) :=
  ⟨h.gamma_mul_minSingularValue_tailColsY_le_spectralNorm_sub hk,
    h.spectralNorm_sub_le_gamma_mul_spectralNorm_tailColsY hk⟩

/-- Identification of the `j`-th singular value of `D.sigmaMat` as `D.σ (Fin.rev j)`. -/
theorem gcur_singularValue_sigmaMat {m d n : ℕ} {D : VanLoanGSVD m d n}
    {A : Matrix (Fin m) (Fin n) ℝ} {B : Matrix (Fin d) (Fin n) ℝ}
    (h : D.IsGSVD A B) (j : Fin n) :
    D.sigmaMat.singularValue j = D.σ (Fin.rev j) := by
  rw [VanLoanGSVD.sigmaMat_def]
  exact singularValue_diagonal_of_monotone (fun l ↦ (h.2.2.2.2.1 l).1) h.2.2.2.2.2.2.2.1 j

/-- Singular-value sandwich for `B` at the reversed index `n - 1 - i.1` in terms of `D.σ i` and
the extreme singular values of `D.Y`. -/
theorem gcur_pp1_singular_bounds_B {m d n : ℕ} {D : VanLoanGSVD m d n}
    {A : Matrix (Fin m) (Fin n) ℝ} {B : Matrix (Fin d) (Fin n) ℝ}
    (h : D.IsGSVD A B) (i : Fin n) :
    D.σ i * D.Y.minSingularValue ≤ B.singularValue (n - 1 - i.1) ∧
      B.singularValue (n - 1 - i.1) = (D.V * D.sigmaMat * D.Yᵀ).singularValue (n - 1 - i.1) ∧
      (D.V * D.sigmaMat * D.Yᵀ).singularValue (n - 1 - i.1) ≤
        D.sigmaMat.singularValue (n - 1 - i.1) * spectralNorm D.Y ∧
      D.sigmaMat.singularValue (n - 1 - i.1) * spectralNorm D.Y = D.σ i * spectralNorm D.Y := by
  have hrev_val : (Fin.rev i : ℕ) = n - 1 - i.1 := by
    rw [Fin.val_rev]
    omega
  have hσ_sv : D.sigmaMat.singularValue (n - 1 - i.1) = D.σ i := by
    rw [← hrev_val, gcur_singularValue_sigmaMat h (Fin.rev i), Fin.rev_rev]
  have hB_eq : B.singularValue (n - 1 - i.1) =
      (D.V * D.sigmaMat * D.Yᵀ).singularValue (n - 1 - i.1) :=
    congrArg (fun M ↦ M.singularValue (n - 1 - i.1)) h.2.2.2.2.2.2.2.2.2
  have hlow : D.σ i * D.Y.minSingularValue ≤ B.singularValue (n - 1 - i.1) := by
    rw [hB_eq, Matrix.mul_assoc, h.2.1.singularValue_mul_left, ← hσ_sv]
    simpa only [Matrix.transpose_transpose] using
      mul_transpose_minSingularValue_le_singularValue_mul D.sigmaMat D.Yᵀ (n - 1 - i.1)
  have hupper : (D.V * D.sigmaMat * D.Yᵀ).singularValue (n - 1 - i.1) ≤
      D.sigmaMat.singularValue (n - 1 - i.1) * spectralNorm D.Y := by
    rw [Matrix.mul_assoc, h.2.1.singularValue_mul_left, ← spectralNorm_transpose D.Y]
    exact singularValue_mul_le_mul_spectralNorm D.sigmaMat D.Yᵀ (n - 1 - i.1)
  exact ⟨hlow, hB_eq, hupper, by rw [hσ_sv]⟩

/-- Two-sided spectral-norm error bounds for the `k`-term truncated GSVD approximation of `B` when
`k < n`. -/
theorem gcur_pp1_trunc_norm_bounds_B {m d n k : ℕ} {D : VanLoanGSVD m d n}
    {A : Matrix (Fin m) (Fin n) ℝ} {B : Matrix (Fin d) (Fin n) ℝ}
    (h : D.IsGSVD A B) (hk : k < n) :
    D.σ ⟨k, hk⟩ * (tailCols hk.le D.Y).minSingularValue ≤
        spectralNorm (B - D.truncApproxB hk.le) ∧
      spectralNorm (B - D.truncApproxB hk.le) ≤
        D.σ ⟨n - 1, Nat.sub_lt (Nat.zero_lt_of_lt hk) Nat.one_pos⟩ *
          spectralNorm (tailCols hk.le D.Y) := by
  let w : Fin (n - k) → ℝ := fun j ↦ D.σ ⟨k + j.1, by omega⟩
  have hw_nonneg : ∀ j, 0 ≤ w j := fun j ↦ (h.2.2.2.2.1 _).1
  have hw_mono : Monotone w := fun a b hab ↦
    h.2.2.2.2.2.2.2.1 (Fin.mk_le_mk.mpr (Nat.add_le_add_left (Fin.le_def.mp hab) k))
  have htail_eq : D.sigmaTail hk.le = Matrix.diagonal w := by
    rw [VanLoanGSVD.sigmaTail_def]
  have hsub : spectralNorm (B - D.truncApproxB hk.le) =
      spectralNorm (D.sigmaTail hk.le * (tailCols hk.le D.Y)ᵀ) := by
    rw [h.sub_truncApproxB_eq hk.le, Matrix.mul_assoc, (h.2.1.tailCols hk.le).spectralNorm_mul_left]
  have hne : NeZero (n - k) := ⟨by omega⟩
  have hlow_sv : (D.sigmaTail hk.le).singularValue (n - k - 1) = D.σ ⟨k, hk⟩ := by
    have hidx_eq : ((⟨n - k - 1, by omega⟩ : Fin (n - k)) : ℕ) = n - k - 1 := rfl
    rw [htail_eq, ← hidx_eq, singularValue_diagonal_of_monotone hw_nonneg hw_mono]
    have hrev0 : Fin.rev (⟨n - k - 1, by omega⟩ : Fin (n - k)) = 0 :=
      Fin.ext (by simp [Fin.val_rev]; omega)
    rw [hrev0]
    exact congrArg D.σ (Fin.ext (by simp))
  have hlow : D.σ ⟨k, hk⟩ * (tailCols hk.le D.Y).minSingularValue ≤
      spectralNorm (B - D.truncApproxB hk.le) := by
    rw [hsub, ← singularValue_zero_eq_spectralNorm]
    calc D.σ ⟨k, hk⟩ * (tailCols hk.le D.Y).minSingularValue
        = (D.sigmaTail hk.le).singularValue (n - k - 1) *
            ((tailCols hk.le D.Y)ᵀ)ᵀ.minSingularValue := by
          rw [hlow_sv, Matrix.transpose_transpose]
      _ ≤ (D.sigmaTail hk.le * (tailCols hk.le D.Y)ᵀ).singularValue (n - k - 1) :=
          mul_transpose_minSingularValue_le_singularValue_mul (D.sigmaTail hk.le)
            (tailCols hk.le D.Y)ᵀ (n - k - 1)
      _ ≤ (D.sigmaTail hk.le * (tailCols hk.le D.Y)ᵀ).singularValue 0 :=
          singularValue_antitone _ (Nat.zero_le _)
  have htail_norm : spectralNorm (D.sigmaTail hk.le) =
      D.σ ⟨n - 1, Nat.sub_lt (Nat.zero_lt_of_lt hk) Nat.one_pos⟩ := by
    rw [← singularValue_zero_eq_spectralNorm, htail_eq,
      show (0 : ℕ) = ((0 : Fin (n - k)) : ℕ) from rfl,
      singularValue_diagonal_of_monotone hw_nonneg hw_mono]
    exact congrArg D.σ (Fin.ext (by simp; omega))
  have hupper : spectralNorm (B - D.truncApproxB hk.le) ≤
      D.σ ⟨n - 1, Nat.sub_lt (Nat.zero_lt_of_lt hk) Nat.one_pos⟩ *
        spectralNorm (tailCols hk.le D.Y) := by
    rw [hsub, ← htail_norm, ← spectralNorm_transpose (tailCols hk.le D.Y)]
    exact spectralNorm_mul_le (D.sigmaTail hk.le) (tailCols hk.le D.Y)ᵀ
  exact ⟨hlow, hupper⟩

end PropOneBounds

end Papers.arxiv_2107_03126

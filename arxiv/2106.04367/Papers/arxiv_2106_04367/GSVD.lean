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

import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.Matrix.Order
import TauCeti.Analysis.InnerProductSpace.SingularValues
import TauCeti.Analysis.Matrix.SingularValues
import TauCeti.LinearAlgebra.Matrix.UnitaryGroup.Basic

/-!
# Generalized Singular Value Decomposition, Pythagorean Identity, and Polar-Factor Identities

This module formalizes the Gram identities for the rectangular diagonal factors `\Sigma_A` and
`\Sigma_B`, the Pythagorean unit-normalization `\alpha_i^2 + \beta_i^2 = 1`, the polar-factor
reduction of any generalized singular value decomposition (`GSVD`), and existence of `GSVD`
with canonical polar-factor witness for Weiwei Xu and Yingzhou Lee, *New discovery of a conversion
of generalized singular values* (`arXiv:2106.04367v1`).

## Main declarations

* `Papers.arxiv_2106_04367.singularValues_toEuclideanLin_eq_zero_of_min_le`,
  `Papers.arxiv_2106_04367.singularValues_eq_of_conjTranspose_mul_self_unitary_diagonal`:
  vanishing of singular values beyond `min r c` and identification of singular values from a
  unitary diagonalization of `Mᴴ * M`.
* `Papers.arxiv_2106_04367.conjTranspose_gsvSigmaA_mul_self`,
  `Papers.arxiv_2106_04367.conjTranspose_gsvSigmaB_mul_self`: Gram identities
  `\Sigma_Aᴴ * \Sigma_A = diag(\alpha_j^2)` and `\Sigma_Bᴴ * \Sigma_B = diag(\beta_j^2)`.
* `Papers.arxiv_2106_04367.gsvAlpha_sq_add_gsvBeta_sq`,
  `Papers.arxiv_2106_04367.gsvAlpha_le_one`,
  `Papers.arxiv_2106_04367.gsvBeta_le_one`: Pythagorean identity `\alpha_i^2 + \beta_i^2 = 1`
  and `[0, 1]` bounds.
* `Papers.arxiv_2106_04367.GSVD.gram_eq`, `Papers.arxiv_2106_04367.GSVD.posDef_R_gram`,
  `Papers.arxiv_2106_04367.GSVD.isFullColumnRankPair`,
  `Papers.arxiv_2106_04367.GSVD.polarFactor_mem_unitaryGroup`,
  `Papers.arxiv_2106_04367.GSVD.mul_invSqrt_left`,
  `Papers.arxiv_2106_04367.GSVD.mul_invSqrt_right`,
  `Papers.arxiv_2106_04367.GSVD.singularValues_mul_invSqrt_left`,
  `Papers.arxiv_2106_04367.GSVD.singularValues_mul_invSqrt_right`,
  `Papers.arxiv_2106_04367.GSVD.alpha_eq_gsvAlpha`,
  `Papers.arxiv_2106_04367.GSVD.beta_eq_gsvBeta`: Step-1 proof of Theorem 3.1
  (`template.tex:74-83`) for an arbitrary `G : GSVD A B`.
* `Papers.arxiv_2106_04367.exists_gsvd`,
  `Papers.arxiv_2106_04367.exists_gsvd_polar_factorization`: existence of `GSVD A B` and the
  unitary polar-factor witness for every full-column-rank pair `(A, B)`.
-/

public section

open scoped Matrix ComplexOrder InnerProductSpace

namespace Papers.arxiv_2106_04367

section Helpers

private lemma permMatrix_mul_diagonal_mul_conjTranspose_permMatrix_rev {𝕜 : Type*} [RCLike 𝕜]
    {n : ℕ} (π : Equiv.Perm (Fin n)) (d : Fin n → 𝕜) :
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

private lemma exists_unitary_gsvSigmaA_svd {𝕜 : Type*} [RCLike 𝕜] {r c : ℕ}
    (M : Matrix (Fin r) (Fin c) 𝕜) :
    ∃ (U : Matrix.unitaryGroup (Fin r) 𝕜) (V : Matrix.unitaryGroup (Fin c) 𝕜),
      M = (U : Matrix (Fin r) (Fin r) 𝕜) *
        gsvSigmaA r c (fun j : Fin c ↦ (Matrix.toEuclideanLin M).singularValues j) *
        (V : Matrix (Fin c) (Fin c) 𝕜)ᴴ := by
  let ec := EuclideanSpace.basisFun (Fin c) 𝕜
  let er := EuclideanSpace.basisFun (Fin r) 𝕜
  obtain ⟨U₀, V₀, hM⟩ :=
    (Matrix.toEuclideanLin M).exists_linearIsometryEquiv_eq_comp_toLin_comp ec er
  have hcU : (U₀ : EuclideanSpace 𝕜 (Fin r) →ₗ[𝕜] EuclideanSpace 𝕜 (Fin r)) =
      U₀.toLinearEquiv.toLinearMap := by ext x; rfl
  have hcV : (V₀ : EuclideanSpace 𝕜 (Fin c) →ₗ[𝕜] EuclideanSpace 𝕜 (Fin c)) =
      V₀.toLinearEquiv.toLinearMap := by ext x; rfl
  rw [hcU, hcV] at hM
  let U : Matrix.unitaryGroup (Fin r) 𝕜 :=
    ⟨U₀.toMatrix er.toBasis er.toBasis, U₀.toMatrix_mem_unitaryGroup er er⟩
  let V₁ : Matrix.unitaryGroup (Fin c) 𝕜 :=
    ⟨V₀.toMatrix ec.toBasis ec.toBasis, V₀.toMatrix_mem_unitaryGroup ec ec⟩
  refine ⟨U, star V₁, ?_⟩
  have hVstar : ((star V₁ : Matrix.unitaryGroup (Fin c) 𝕜) : Matrix (Fin c) (Fin c) 𝕜)ᴴ =
      (V₁ : Matrix (Fin c) (Fin c) 𝕜) := by
    change ((V₁ : Matrix (Fin c) (Fin c) 𝕜)ᴴ)ᴴ = (V₁ : Matrix (Fin c) (Fin c) 𝕜)
    exact Matrix.conjTranspose_conjTranspose _
  rw [hVstar]
  have hmat := congrArg (LinearMap.toMatrix ec.toBasis er.toBasis) hM
  simpa only [ec, er, U, V₁, gsvSigmaA_def, Matrix.toEuclideanLin_eq_toLin_orthonormal,
    LinearMap.toMatrix_comp ec.toBasis ec.toBasis er.toBasis,
    LinearMap.toMatrix_comp ec.toBasis er.toBasis er.toBasis,
    LinearMap.toMatrix_toLin, Matrix.mul_assoc] using hmat

end Helpers

/-! ### 1. Singular Values and Rectangular GSVD Gram Identities -/

section SingularValueGram

/-- Singular values of an `r × c` matrix vanish for indices `k ≥ min r c`. -/
theorem singularValues_toEuclideanLin_eq_zero_of_min_le {𝕜 : Type*} [RCLike 𝕜] {r c k : ℕ}
    (X : Matrix (Fin r) (Fin c) 𝕜) (hk : min r c ≤ k) :
    (Matrix.toEuclideanLin X).singularValues k = 0 := by
  rcases min_le_iff.mp hk with hr | hc
  · exact LinearMap.singularValues_of_finrank_le_right (Matrix.toEuclideanLin X) (by simpa using hr)
  · exact LinearMap.singularValues_of_finrank_le (Matrix.toEuclideanLin X) (by simpa using hc)

/-- Gram identity `(gsvSigmaA r c d)ᴴ * gsvSigmaA r c d = diagonal (d_j^2)` when `d` vanishes for
indices `j ≥ r`. -/
theorem conjTranspose_gsvSigmaA_mul_self {𝕜 : Type*} [RCLike 𝕜] {r c : ℕ} (d : Fin c → ℝ)
    (hd0 : ∀ j : Fin c, r ≤ j.1 → d j = 0) :
    (gsvSigmaA (𝕜 := 𝕜) r c d)ᴴ * gsvSigmaA (𝕜 := 𝕜) r c d =
      Matrix.diagonal fun j : Fin c ↦ ((d j ^ 2 : ℝ) : 𝕜) := by
  ext a b
  rw [Matrix.mul_apply, Matrix.diagonal_apply]
  by_cases hab : a = b
  · subst hab
    simp only [↓reduceIte]
    by_cases har : a.1 < r
    · rw [Finset.sum_eq_single ⟨a.1, har⟩]
      · simp only [Matrix.conjTranspose_apply, gsvSigmaA_apply, ↓reduceIte,
          RCLike.star_def, RCLike.conj_ofReal, ← RCLike.ofReal_mul, sq]
      · intro i _ hi
        have hne : i.1 ≠ a.1 := fun h ↦ hi (Fin.ext h)
        simp [gsvSigmaA_apply, hne]
      · intro h; exact absurd (Finset.mem_univ _) h
    · rw [hd0 a (by omega)]
      simp only [sq, mul_zero, RCLike.ofReal_zero]
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      have hne : i.1 ≠ a.1 := fun h ↦ har (h ▸ i.2)
      simp [gsvSigmaA_apply, hne]
  · simp only [hab, ↓reduceIte]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    by_cases hia : i.1 = a.1
    · have hib : i.1 ≠ b.1 := fun h ↦ hab (Fin.ext (hia.symm.trans h))
      simp [gsvSigmaA_apply, hib]
    · simp [gsvSigmaA_apply, hia]

/-- Gram identity `(gsvSigmaB p n β)ᴴ * gsvSigmaB p n β = diagonal (β_j^2)` when `β` vanishes for
indices `j < n - p`. -/
theorem conjTranspose_gsvSigmaB_mul_self {𝕜 : Type*} [RCLike 𝕜] {p n : ℕ} (β : Fin n → ℝ)
    (hβ0 : ∀ j : Fin n, j.1 < n - p → β j = 0) :
    (gsvSigmaB (𝕜 := 𝕜) p n β)ᴴ * gsvSigmaB (𝕜 := 𝕜) p n β =
      Matrix.diagonal fun j : Fin n ↦ ((β j ^ 2 : ℝ) : 𝕜) := by
  ext a b
  rw [Matrix.mul_apply, Matrix.diagonal_apply]
  by_cases hab : a = b
  · subst hab
    simp only [↓reduceIte]
    by_cases hlt : a.1 < n - p
    · rw [hβ0 a hlt]
      simp only [sq, mul_zero, RCLike.ofReal_zero]
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      have hne : i.1 + (n - p) ≠ a.1 := by omega
      simp [gsvSigmaB_apply, hne]
    · let i₀ : Fin p := ⟨a.1 - (n - p), by omega⟩
      rw [Finset.sum_eq_single i₀]
      · have hi₀ : i₀.1 + (n - p) = a.1 := by dsimp [i₀]; omega
        simp only [Matrix.conjTranspose_apply, gsvSigmaB_apply, hi₀, ↓reduceIte,
          RCLike.star_def, RCLike.conj_ofReal, ← RCLike.ofReal_mul, sq]
      · intro i _ hi
        have hne : i.1 + (n - p) ≠ a.1 := fun h ↦ hi (Fin.ext (by dsimp [i₀]; omega))
        simp [gsvSigmaB_apply, hne]
      · intro h; exact absurd (Finset.mem_univ _) h
  · simp only [hab, ↓reduceIte]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    by_cases hia : i.1 + (n - p) = a.1
    · have hib : i.1 + (n - p) ≠ b.1 := fun h ↦ hab (Fin.ext (hia.symm.trans h))
      simp [gsvSigmaB_apply, hib]
    · simp [gsvSigmaB_apply, hia]

private lemma conjTranspose_mul_self_svd {𝕜 : Type*} [RCLike 𝕜] {r c : ℕ}
    (M : Matrix (Fin r) (Fin c) 𝕜) :
    ∃ (U : Matrix.unitaryGroup (Fin r) 𝕜) (V : Matrix.unitaryGroup (Fin c) 𝕜),
      M = (U : Matrix (Fin r) (Fin r) 𝕜) *
        gsvSigmaA r c (fun j : Fin c ↦ (Matrix.toEuclideanLin M).singularValues j) *
        (V : Matrix (Fin c) (Fin c) 𝕜)ᴴ ∧
      Mᴴ * M = (V : Matrix (Fin c) (Fin c) 𝕜) *
        Matrix.diagonal
          (fun j : Fin c ↦ (((Matrix.toEuclideanLin M).singularValues j ^ 2 : ℝ) : 𝕜)) *
        (V : Matrix (Fin c) (Fin c) 𝕜)ᴴ := by
  obtain ⟨U, V, hM_svd⟩ := exists_unitary_gsvSigmaA_svd M
  refine ⟨U, V, hM_svd, ?_⟩
  have hU_left : (U : Matrix (Fin r) (Fin r) 𝕜)ᴴ * (U : Matrix (Fin r) (Fin r) 𝕜) = 1 :=
    Matrix.mem_unitaryGroup_iff'.mp U.property
  have hdiag :
      (gsvSigmaA (𝕜 := 𝕜) r c (fun j : Fin c ↦ (Matrix.toEuclideanLin M).singularValues j))ᴴ *
        gsvSigmaA (𝕜 := 𝕜) r c (fun j : Fin c ↦ (Matrix.toEuclideanLin M).singularValues j) =
      Matrix.diagonal (fun j : Fin c ↦
        (((Matrix.toEuclideanLin M).singularValues j ^ 2 : ℝ) : 𝕜)) := by
    refine conjTranspose_gsvSigmaA_mul_self (𝕜 := 𝕜) _ fun j hj ↦ ?_
    exact singularValues_toEuclideanLin_eq_zero_of_min_le M (by omega)
  calc Mᴴ * M
      = (V : Matrix (Fin c) (Fin c) 𝕜) *
          ((gsvSigmaA (𝕜 := 𝕜) r c
              (fun j : Fin c ↦ (Matrix.toEuclideanLin M).singularValues j))ᴴ *
            ((U : Matrix (Fin r) (Fin r) 𝕜)ᴴ * (U : Matrix (Fin r) (Fin r) 𝕜)) *
            gsvSigmaA (𝕜 := 𝕜) r c
              (fun j : Fin c ↦ (Matrix.toEuclideanLin M).singularValues j)) *
          (V : Matrix (Fin c) (Fin c) 𝕜)ᴴ := by
        conv_lhs => rw [hM_svd]
        simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
    _ = (V : Matrix (Fin c) (Fin c) 𝕜) *
          Matrix.diagonal (fun j : Fin c ↦
            (((Matrix.toEuclideanLin M).singularValues j ^ 2 : ℝ) : 𝕜)) *
          (V : Matrix (Fin c) (Fin c) 𝕜)ᴴ := by
        rw [hU_left, Matrix.mul_one, hdiag]

/-- Recover the `k`-th singular value of `M` from a unitary diagonalization
`Mᴴ * M = W * diagonal (d_j^2) * Wᴴ` with `d ≥ 0` antitone. -/
theorem singularValues_eq_of_conjTranspose_mul_self_unitary_diagonal {𝕜 : Type*} [RCLike 𝕜]
    {r c : ℕ} (M : Matrix (Fin r) (Fin c) 𝕜) (d : Fin c → ℝ) (hd_nonneg : ∀ j, 0 ≤ d j)
    (hd_anti : Antitone d) (W : Matrix.unitaryGroup (Fin c) 𝕜)
    (hgram : Mᴴ * M = (W : Matrix (Fin c) (Fin c) 𝕜) *
      Matrix.diagonal (fun j : Fin c ↦ ((d j ^ 2 : ℝ) : 𝕜)) *
      (W : Matrix (Fin c) (Fin c) 𝕜)ᴴ) (k : Fin c) :
    (Matrix.toEuclideanLin M).singularValues k = d k := by
  obtain ⟨_, V, _, hgram_svd⟩ := conjTranspose_mul_self_svd M
  have hd_sq_anti : Antitone (fun j : Fin c ↦ d j ^ 2) := fun a b hab ↦ by
    apply sq_le_sq.mpr
    rw [abs_of_nonneg (hd_nonneg a), abs_of_nonneg (hd_nonneg b)]
    exact hd_anti hab
  have hσ_sq_anti : Antitone (fun j : Fin c ↦ (Matrix.toEuclideanLin M).singularValues j ^ 2) :=
    fun a b hab ↦ by
      apply sq_le_sq.mpr
      rw [abs_of_nonneg (LinearMap.singularValues_nonneg _ _),
        abs_of_nonneg (LinearMap.singularValues_nonneg _ _)]
      exact LinearMap.singularValues_antitone _ hab
  have h1 := Matrix.singularValues_toEuclideanLin_of_unitary_mul_diagonal_mul_unitary
    (Mᴴ * M) (fun j ↦ d j ^ 2) (fun _ ↦ sq_nonneg _) hd_sq_anti W (star W) hgram k
  have h2 := Matrix.singularValues_toEuclideanLin_of_unitary_mul_diagonal_mul_unitary
    (Mᴴ * M) (fun j ↦ (Matrix.toEuclideanLin M).singularValues j ^ 2)
    (fun _ ↦ sq_nonneg _) hσ_sq_anti V (star V) hgram_svd k
  have hsq : (Matrix.toEuclideanLin M).singularValues k ^ 2 = d k ^ 2 := h2.symm.trans h1
  nlinarith [LinearMap.singularValues_nonneg (Matrix.toEuclideanLin M) k, hd_nonneg k]

end SingularValueGram

/-! ### 2. Pythagorean Normalization `\alpha_i^2 + \beta_i^2 = 1` -/

section Pythagorean

variable {𝕜 : Type*} [RCLike 𝕜] {m p n : ℕ}

private lemma invSqrt_gram_sum {A : Matrix (Fin m) (Fin n) 𝕜} {B : Matrix (Fin p) (Fin n) 𝕜}
    (hAB : IsFullColumnRankPair A B) :
    let Hinv := hAB.posDef_conjTranspose_mul_add.1.invSqrt
    (A * Hinv)ᴴ * (A * Hinv) + (B * Hinv)ᴴ * (B * Hinv) = 1 := by
  intro Hinv
  calc (A * Hinv)ᴴ * (A * Hinv) + (B * Hinv)ᴴ * (B * Hinv)
      = Hinvᴴ * (Aᴴ * A + Bᴴ * B) * Hinv := by
        simp only [Matrix.conjTranspose_mul, Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc]
    _ = Hinv * (Aᴴ * A + Bᴴ * B) * Hinv := by
        rw [hAB.posDef_conjTranspose_mul_add.1.isHermitian_invSqrt.eq]
    _ = 1 := hAB.posDef_conjTranspose_mul_add.invSqrt_conj_self

private lemma unitary_sub_conj_diagonal
    (VA : Matrix.unitaryGroup (Fin n) 𝕜) (d : Fin n → ℝ) :
    (1 : Matrix (Fin n) (Fin n) 𝕜) -
        (VA : Matrix (Fin n) (Fin n) 𝕜) * Matrix.diagonal (fun j : Fin n ↦ (d j : 𝕜)) *
          (VA : Matrix (Fin n) (Fin n) 𝕜)ᴴ =
      (VA : Matrix (Fin n) (Fin n) 𝕜) * Matrix.diagonal (fun j : Fin n ↦ ((1 - d j : ℝ) : 𝕜)) *
        (VA : Matrix (Fin n) (Fin n) 𝕜)ᴴ := by
  have hVA_right : (VA : Matrix (Fin n) (Fin n) 𝕜) * (VA : Matrix (Fin n) (Fin n) 𝕜)ᴴ = 1 :=
    Matrix.mem_unitaryGroup_iff.mp VA.property
  calc (1 : Matrix (Fin n) (Fin n) 𝕜) -
          (VA : Matrix (Fin n) (Fin n) 𝕜) * Matrix.diagonal (fun j : Fin n ↦ (d j : 𝕜)) *
            (VA : Matrix (Fin n) (Fin n) 𝕜)ᴴ
      = (VA : Matrix (Fin n) (Fin n) 𝕜) * (1 : Matrix (Fin n) (Fin n) 𝕜) *
          (VA : Matrix (Fin n) (Fin n) 𝕜)ᴴ -
        (VA : Matrix (Fin n) (Fin n) 𝕜) * Matrix.diagonal (fun j : Fin n ↦ (d j : 𝕜)) *
          (VA : Matrix (Fin n) (Fin n) 𝕜)ᴴ := by
        rw [Matrix.mul_one, hVA_right]
    _ = (VA : Matrix (Fin n) (Fin n) 𝕜) *
          Matrix.diagonal (fun j : Fin n ↦ ((1 - d j : ℝ) : 𝕜)) *
          (VA : Matrix (Fin n) (Fin n) 𝕜)ᴴ := by
        simp only [Matrix.mul_assoc, ← Matrix.mul_sub]
        congr 1
        rw [← Matrix.sub_mul]
        congr 1
        ext j k
        simp only [Matrix.sub_apply, Matrix.one_apply, Matrix.diagonal_apply]
        split_ifs with hjk
        · subst hjk
          simp [RCLike.ofReal_sub]
        · simp

private lemma exists_unitary_of_gram_add_eq_one {A : Matrix (Fin m) (Fin n) 𝕜}
    {B : Matrix (Fin p) (Fin n) 𝕜} (Hinv : Matrix (Fin n) (Fin n) 𝕜) (α : Fin n → ℝ)
    (hα : ∀ j : Fin n, (Matrix.toEuclideanLin (A * Hinv)).singularValues j = α j)
    (hsum : (A * Hinv)ᴴ * (A * Hinv) + (B * Hinv)ᴴ * (B * Hinv) = 1) :
    ∃ (UA : Matrix.unitaryGroup (Fin m) 𝕜) (VA : Matrix.unitaryGroup (Fin n) 𝕜),
      A * Hinv = (UA : Matrix (Fin m) (Fin m) 𝕜) * gsvSigmaA m n α *
        (VA : Matrix (Fin n) (Fin n) 𝕜)ᴴ ∧
      (B * Hinv)ᴴ * (B * Hinv) = (VA : Matrix (Fin n) (Fin n) 𝕜) *
        Matrix.diagonal (fun j : Fin n ↦ ((1 - α j ^ 2 : ℝ) : 𝕜)) *
        (VA : Matrix (Fin n) (Fin n) 𝕜)ᴴ := by
  have hα_fun : (fun j : Fin n ↦ (Matrix.toEuclideanLin (A * Hinv)).singularValues j) = α :=
    funext hα
  obtain ⟨UA, VA, hMA_svd, hMA_gram⟩ := conjTranspose_mul_self_svd (A * Hinv)
  have hMA_svd' : A * Hinv = (UA : Matrix (Fin m) (Fin m) 𝕜) * gsvSigmaA m n α *
      (VA : Matrix (Fin n) (Fin n) 𝕜)ᴴ := hα_fun ▸ hMA_svd
  have hMA_gram' : (A * Hinv)ᴴ * (A * Hinv) = (VA : Matrix (Fin n) (Fin n) 𝕜) *
      Matrix.diagonal (fun j : Fin n ↦ ((α j ^ 2 : ℝ) : 𝕜)) *
      (VA : Matrix (Fin n) (Fin n) 𝕜)ᴴ := hα_fun ▸ hMA_gram
  have hMB_eq : (B * Hinv)ᴴ * (B * Hinv) = 1 - (A * Hinv)ᴴ * (A * Hinv) := by
    have hsub := congrArg (· - (A * Hinv)ᴴ * (A * Hinv)) hsum
    rwa [add_sub_cancel_left] at hsub
  refine ⟨UA, VA, hMA_svd', ?_⟩
  rw [hMB_eq, hMA_gram']
  exact unitary_sub_conj_diagonal VA (fun j : Fin n ↦ α j ^ 2)

private lemma exists_unitary_normalized_gram {A : Matrix (Fin m) (Fin n) 𝕜}
    {B : Matrix (Fin p) (Fin n) 𝕜} (hAB : IsFullColumnRankPair A B) :
    let Hinv := hAB.posDef_conjTranspose_mul_add.1.invSqrt
    ∃ (UA : Matrix.unitaryGroup (Fin m) 𝕜) (VA : Matrix.unitaryGroup (Fin n) 𝕜),
      A * Hinv = (UA : Matrix (Fin m) (Fin m) 𝕜) * gsvSigmaA m n (gsvAlpha hAB) *
        (VA : Matrix (Fin n) (Fin n) 𝕜)ᴴ ∧
      (B * Hinv)ᴴ * (B * Hinv) = (VA : Matrix (Fin n) (Fin n) 𝕜) *
        Matrix.diagonal (fun j : Fin n ↦ ((1 - gsvAlpha hAB j ^ 2 : ℝ) : 𝕜)) *
        (VA : Matrix (Fin n) (Fin n) 𝕜)ᴴ :=
  exists_unitary_of_gram_add_eq_one
    hAB.posDef_conjTranspose_mul_add.1.invSqrt (gsvAlpha hAB)
    (fun j ↦ (gsvAlpha_def hAB j).symm) (invSqrt_gram_sum hAB)

private lemma one_sub_gsvAlpha_sq_nonneg {A : Matrix (Fin m) (Fin n) 𝕜}
    {B : Matrix (Fin p) (Fin n) 𝕜} (hAB : IsFullColumnRankPair A B) (j : Fin n) :
    0 ≤ 1 - gsvAlpha hAB j ^ 2 := by
  obtain ⟨_, VA, _, hMB_gram⟩ := exists_unitary_normalized_gram hAB
  have hVA_left : (VA : Matrix (Fin n) (Fin n) 𝕜)ᴴ * (VA : Matrix (Fin n) (Fin n) 𝕜) = 1 :=
    Matrix.mem_unitaryGroup_iff'.mp VA.property
  let MB := B * hAB.posDef_conjTranspose_mul_add.1.invSqrt
  have hquad := (Matrix.posSemidef_conjTranspose_mul_self MB).dotProduct_mulVec_nonneg
    ((VA : Matrix (Fin n) (Fin n) 𝕜) *ᵥ (Pi.single j (1 : 𝕜) : Fin n → 𝕜))
  change 0 ≤ star ((VA : Matrix (Fin n) (Fin n) 𝕜) *ᵥ (Pi.single j (1 : 𝕜) : Fin n → 𝕜)) ⬝ᵥ
    (((B * hAB.posDef_conjTranspose_mul_add.1.invSqrt)ᴴ *
      (B * hAB.posDef_conjTranspose_mul_add.1.invSqrt)) *ᵥ
      ((VA : Matrix (Fin n) (Fin n) 𝕜) *ᵥ (Pi.single j (1 : 𝕜) : Fin n → 𝕜))) at hquad
  rw [hMB_gram, Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
    Matrix.dotProduct_mulVec, Matrix.star_mulVec, Matrix.vecMul_vecMul, hVA_left,
    Matrix.vecMul_one, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mul_assoc, hVA_left,
    Matrix.mul_one] at hquad
  have hval :
      star (Pi.single j (1 : 𝕜) : Fin n → 𝕜) ⬝ᵥ
        (Matrix.diagonal (fun k ↦ ((1 - gsvAlpha hAB k ^ 2 : ℝ) : 𝕜)) *ᵥ
          (Pi.single j (1 : 𝕜) : Fin n → 𝕜)) =
      ((1 - gsvAlpha hAB j ^ 2 : ℝ) : 𝕜) := by
    simp [dotProduct, Matrix.mulVec_diagonal, Pi.single_apply]
  rw [hval, RCLike.ofReal_nonneg] at hquad
  exact hquad

/-- Pythagorean normalization `gsvAlpha hAB i ^ 2 + gsvBeta hAB i ^ 2 = 1` (`template.tex:116`). -/
theorem gsvAlpha_sq_add_gsvBeta_sq {A : Matrix (Fin m) (Fin n) 𝕜} {B : Matrix (Fin p) (Fin n) 𝕜}
    (hAB : IsFullColumnRankPair A B) (i : Fin n) :
    gsvAlpha hAB i ^ 2 + gsvBeta hAB i ^ 2 = 1 := by
  obtain ⟨_, VA, _, hMB_gram⟩ := exists_unitary_normalized_gram hAB
  let P_rev : Matrix.unitaryGroup (Fin n) 𝕜 := Matrix.permutationUnitary Fin.revPerm
  let b_rev : Fin n → ℝ := fun j ↦ Real.sqrt (1 - gsvAlpha hAB (Fin.revPerm j) ^ 2)
  have hb_rev_nonneg : ∀ j, 0 ≤ b_rev j := fun _ ↦ Real.sqrt_nonneg _
  have hb_rev_anti : Antitone b_rev := fun a c hac ↦ by
    apply Real.sqrt_le_sqrt
    have ha0 := gsvAlpha_nonneg hAB (Fin.revPerm c)
    have hc0 := gsvAlpha_nonneg hAB (Fin.revPerm a)
    have hac' : gsvAlpha hAB (Fin.revPerm a) ≤ gsvAlpha hAB (Fin.revPerm c) :=
      gsvAlpha_antitone hAB (Fin.rev_le_rev.mpr hac)
    nlinarith
  have hMB_gram_sorted :
      (B * hAB.posDef_conjTranspose_mul_add.1.invSqrt)ᴴ *
          (B * hAB.posDef_conjTranspose_mul_add.1.invSqrt) =
        ((VA * P_rev : Matrix.unitaryGroup (Fin n) 𝕜) : Matrix (Fin n) (Fin n) 𝕜) *
          Matrix.diagonal (fun j : Fin n ↦ ((b_rev j ^ 2 : ℝ) : 𝕜)) *
          ((VA * P_rev : Matrix.unitaryGroup (Fin n) 𝕜) : Matrix (Fin n) (Fin n) 𝕜)ᴴ := by
    have hperm :
        (P_rev : Matrix (Fin n) (Fin n) 𝕜) *
          Matrix.diagonal (fun j : Fin n ↦ ((b_rev j ^ 2 : ℝ) : 𝕜)) *
          (P_rev : Matrix (Fin n) (Fin n) 𝕜)ᴴ =
        Matrix.diagonal (fun j : Fin n ↦ ((1 - gsvAlpha hAB j ^ 2 : ℝ) : 𝕜)) := by
      rw [Matrix.coe_permutationUnitary Fin.revPerm,
        permMatrix_mul_diagonal_mul_conjTranspose_permMatrix_rev Fin.revPerm
          (fun j : Fin n ↦ (((Real.sqrt (1 - gsvAlpha hAB j ^ 2)) ^ 2 : ℝ) : 𝕜))]
      congr 1
      ext j
      simp [Real.sq_sqrt (one_sub_gsvAlpha_sq_nonneg hAB j)]
    calc (B * hAB.posDef_conjTranspose_mul_add.1.invSqrt)ᴴ *
            (B * hAB.posDef_conjTranspose_mul_add.1.invSqrt)
        = (VA : Matrix (Fin n) (Fin n) 𝕜) *
            ((P_rev : Matrix (Fin n) (Fin n) 𝕜) *
              Matrix.diagonal (fun j : Fin n ↦ ((b_rev j ^ 2 : ℝ) : 𝕜)) *
              (P_rev : Matrix (Fin n) (Fin n) 𝕜)ᴴ) *
            (VA : Matrix (Fin n) (Fin n) 𝕜)ᴴ := by rw [hperm, hMB_gram]
      _ = ((VA * P_rev : Matrix.unitaryGroup (Fin n) 𝕜) : Matrix (Fin n) (Fin n) 𝕜) *
            Matrix.diagonal (fun j : Fin n ↦ ((b_rev j ^ 2 : ℝ) : 𝕜)) *
            ((VA * P_rev : Matrix.unitaryGroup (Fin n) 𝕜) : Matrix (Fin n) (Fin n) 𝕜)ᴴ := by
          simp only [Submonoid.coe_mul, Matrix.conjTranspose_mul, Matrix.mul_assoc]
  have hbeta_eq : gsvBeta hAB i = b_rev ⟨n - 1 - i.1, by omega⟩ := by
    rw [gsvBeta_def]
    exact singularValues_eq_of_conjTranspose_mul_self_unitary_diagonal
      _ b_rev hb_rev_nonneg hb_rev_anti (VA * P_rev) hMB_gram_sorted ⟨n - 1 - i.1, by omega⟩
  have hrev_val : (Fin.revPerm ⟨n - 1 - i.1, by omega⟩ : Fin n) = i := by
    ext
    simp [Fin.revPerm]
    omega
  rw [hbeta_eq]
  dsimp only [b_rev]
  rw [hrev_val, Real.sq_sqrt (one_sub_gsvAlpha_sq_nonneg hAB i)]
  ring

/-- Upper bound `gsvAlpha hAB i ≤ 1`. -/
theorem gsvAlpha_le_one {A : Matrix (Fin m) (Fin n) 𝕜} {B : Matrix (Fin p) (Fin n) 𝕜}
    (hAB : IsFullColumnRankPair A B) (i : Fin n) :
    gsvAlpha hAB i ≤ 1 := by
  have hsq : gsvAlpha hAB i ^ 2 ≤ 1 := by
    nlinarith [gsvAlpha_sq_add_gsvBeta_sq hAB i, sq_nonneg (gsvBeta hAB i)]
  nlinarith [gsvAlpha_nonneg hAB i]

/-- Upper bound `gsvBeta hAB i ≤ 1`. -/
theorem gsvBeta_le_one {A : Matrix (Fin m) (Fin n) 𝕜} {B : Matrix (Fin p) (Fin n) 𝕜}
    (hAB : IsFullColumnRankPair A B) (i : Fin n) :
    gsvBeta hAB i ≤ 1 := by
  have hsq : gsvBeta hAB i ^ 2 ≤ 1 := by
    nlinarith [gsvAlpha_sq_add_gsvBeta_sq hAB i, sq_nonneg (gsvAlpha hAB i)]
  nlinarith [gsvBeta_nonneg hAB i]

end Pythagorean

/-! ### 3. Step-1 Polar-Factor Reduction for Any `GSVD` (`template.tex:74-83`) -/

section GSVDStepOne

variable {𝕜 : Type*} [RCLike 𝕜] {m p n : ℕ}
variable {A : Matrix (Fin m) (Fin n) 𝕜} {B : Matrix (Fin p) (Fin n) 𝕜}

/-- For any `G : GSVD A B`, the Gram sum `Aᴴ * A + Bᴴ * B` equals `G.Rᴴ * G.R`. -/
theorem GSVD.gram_eq (G : GSVD A B) : Aᴴ * A + Bᴴ * B = G.Rᴴ * G.R := by
  have hU_left : (G.U : Matrix (Fin m) (Fin m) 𝕜)ᴴ * (G.U : Matrix (Fin m) (Fin m) 𝕜) = 1 :=
    Matrix.mem_unitaryGroup_iff'.mp G.U.property
  have hV_left : (G.V : Matrix (Fin p) (Fin p) 𝕜)ᴴ * (G.V : Matrix (Fin p) (Fin p) 𝕜) = 1 :=
    Matrix.mem_unitaryGroup_iff'.mp G.V.property
  have hAA : Aᴴ * A = G.Rᴴ * Matrix.diagonal (fun j : Fin n ↦ ((G.α j ^ 2 : ℝ) : 𝕜)) * G.R := by
    calc Aᴴ * A
        = G.Rᴴ * ((gsvSigmaA (𝕜 := 𝕜) m n G.α)ᴴ *
            ((G.U : Matrix (Fin m) (Fin m) 𝕜)ᴴ * (G.U : Matrix (Fin m) (Fin m) 𝕜)) *
            gsvSigmaA (𝕜 := 𝕜) m n G.α) * G.R := by
          conv_lhs => rw [G.A_eq]
          simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
      _ = G.Rᴴ * Matrix.diagonal (fun j : Fin n ↦ ((G.α j ^ 2 : ℝ) : 𝕜)) * G.R := by
          rw [hU_left, Matrix.mul_one, conjTranspose_gsvSigmaA_mul_self G.α G.α_eq_zero_of_ge]
  have hBB : Bᴴ * B = G.Rᴴ * Matrix.diagonal (fun j : Fin n ↦ ((G.β j ^ 2 : ℝ) : 𝕜)) * G.R := by
    calc Bᴴ * B
        = G.Rᴴ * ((gsvSigmaB (𝕜 := 𝕜) p n G.β)ᴴ *
            ((G.V : Matrix (Fin p) (Fin p) 𝕜)ᴴ * (G.V : Matrix (Fin p) (Fin p) 𝕜)) *
            gsvSigmaB (𝕜 := 𝕜) p n G.β) * G.R := by
          conv_lhs => rw [G.B_eq]
          simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
      _ = G.Rᴴ * Matrix.diagonal (fun j : Fin n ↦ ((G.β j ^ 2 : ℝ) : 𝕜)) * G.R := by
          rw [hV_left, Matrix.mul_one, conjTranspose_gsvSigmaB_mul_self G.β G.β_eq_zero_of_lt]
  have hdiag_sum :
      Matrix.diagonal (fun j : Fin n ↦ ((G.α j ^ 2 : ℝ) : 𝕜)) +
        Matrix.diagonal (fun j : Fin n ↦ ((G.β j ^ 2 : ℝ) : 𝕜)) =
          (1 : Matrix (Fin n) (Fin n) 𝕜) := by
    ext j k
    simp only [Matrix.add_apply, Matrix.diagonal_apply, Matrix.one_apply]
    split_ifs with hjk
    · subst hjk
      rw [← RCLike.ofReal_add, G.sq_add_sq j, RCLike.ofReal_one]
    · simp
  calc Aᴴ * A + Bᴴ * B
      = G.Rᴴ * (Matrix.diagonal (fun j : Fin n ↦ ((G.α j ^ 2 : ℝ) : 𝕜)) +
          Matrix.diagonal (fun j : Fin n ↦ ((G.β j ^ 2 : ℝ) : 𝕜))) * G.R := by
        rw [hAA, hBB]
        simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc]
    _ = G.Rᴴ * G.R := by rw [hdiag_sum, Matrix.mul_one]

/-- Positive definiteness of `G.Rᴴ * G.R` from invertibility of `G.R`. -/
theorem GSVD.posDef_R_gram (G : GSVD A B) : (G.Rᴴ * G.R).PosDef := by
  have hRh : IsUnit G.Rᴴ := by
    rw [← Matrix.star_eq_conjTranspose]
    exact G.R_isUnit.star
  exact (Matrix.posSemidef_conjTranspose_mul_self G.R).posDef_iff_isUnit.mpr (hRh.mul G.R_isUnit)

/-- Any pair `(A, B)` admitting a `GSVD` has full column rank `n`. -/
theorem GSVD.isFullColumnRankPair (G : GSVD A B) : IsFullColumnRankPair A B := by
  rw [isFullColumnRankPair_iff_posDef_conjTranspose_mul_add, G.gram_eq]
  exact G.posDef_R_gram

/-- The polar factor `G.R * (G.Rᴴ * G.R)⁻¹/²` is unitary (`template.tex:81`). -/
theorem GSVD.polarFactor_mem_unitaryGroup (G : GSVD A B) :
    G.R * G.posDef_R_gram.1.invSqrt ∈ Matrix.unitaryGroup (Fin n) 𝕜 := by
  rw [Matrix.mem_unitaryGroup_iff']
  calc (G.R * G.posDef_R_gram.1.invSqrt)ᴴ * (G.R * G.posDef_R_gram.1.invSqrt)
      = G.posDef_R_gram.1.invSqrtᴴ * (G.Rᴴ * G.R) * G.posDef_R_gram.1.invSqrt := by
        simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
    _ = G.posDef_R_gram.1.invSqrt * (G.Rᴴ * G.R) * G.posDef_R_gram.1.invSqrt := by
        rw [G.posDef_R_gram.1.isHermitian_invSqrt.eq]
    _ = 1 := G.posDef_R_gram.invSqrt_conj_self

private lemma GSVD.invSqrt_gram_eq (G : GSVD A B) :
    G.isFullColumnRankPair.posDef_conjTranspose_mul_add.1.invSqrt = G.posDef_R_gram.1.invSqrt :=
  (G.posDef_R_gram.invSqrt_eq_of_sq_eq_inv
    G.isFullColumnRankPair.posDef_conjTranspose_mul_add.invSqrt_posDef
    (by rw [G.isFullColumnRankPair.posDef_conjTranspose_mul_add.invSqrt_sq_eq_inv,
      G.gram_eq])).symm

/-- First polar-factor identity `A * (Aᴴ * A + Bᴴ * B)⁻¹/² = U * \Sigma_A * (R * (Rᴴ * R)⁻¹/²)`
(`template.tex:75-77`). -/
theorem GSVD.mul_invSqrt_left (G : GSVD A B) :
    A * G.isFullColumnRankPair.posDef_conjTranspose_mul_add.1.invSqrt =
      (G.U : Matrix (Fin m) (Fin m) 𝕜) * gsvSigmaA m n G.α *
        (G.R * G.posDef_R_gram.1.invSqrt) := by
  rw [G.invSqrt_gram_eq]
  exact (congrArg (· * G.posDef_R_gram.1.invSqrt) G.A_eq).trans (Matrix.mul_assoc _ _ _)

/-- Second polar-factor identity `B * (Aᴴ * A + Bᴴ * B)⁻¹/² = V * \Sigma_B * (R * (Rᴴ * R)⁻¹/²)`
(`template.tex:78-80`). -/
theorem GSVD.mul_invSqrt_right (G : GSVD A B) :
    B * G.isFullColumnRankPair.posDef_conjTranspose_mul_add.1.invSqrt =
      (G.V : Matrix (Fin p) (Fin p) 𝕜) * gsvSigmaB p n G.β *
        (G.R * G.posDef_R_gram.1.invSqrt) := by
  rw [G.invSqrt_gram_eq]
  exact (congrArg (· * G.posDef_R_gram.1.invSqrt) G.B_eq).trans (Matrix.mul_assoc _ _ _)

/-- Unitary invariance of singular values on the left GSVD factor (`template.tex:81-82`). -/
theorem GSVD.singularValues_mul_invSqrt_left (G : GSVD A B) :
    (Matrix.toEuclideanLin
        (A * G.isFullColumnRankPair.posDef_conjTranspose_mul_add.1.invSqrt)).singularValues =
      (Matrix.toEuclideanLin (gsvSigmaA (𝕜 := 𝕜) m n G.α)).singularValues := by
  let W : Matrix.unitaryGroup (Fin n) 𝕜 :=
    ⟨G.R * G.posDef_R_gram.1.invSqrt, G.polarFactor_mem_unitaryGroup⟩
  rw [G.mul_invSqrt_left]
  calc (Matrix.toEuclideanLin
          ((G.U : Matrix (Fin m) (Fin m) 𝕜) * gsvSigmaA (𝕜 := 𝕜) m n G.α *
            (W : Matrix (Fin n) (Fin n) 𝕜))).singularValues
      = (Matrix.toEuclideanLin
          ((G.U : Matrix (Fin m) (Fin m) 𝕜) * gsvSigmaA (𝕜 := 𝕜) m n G.α)).singularValues :=
        Matrix.singularValues_toEuclideanLin_mul_unitary _ W
    _ = (Matrix.toEuclideanLin (gsvSigmaA (𝕜 := 𝕜) m n G.α)).singularValues :=
        Matrix.singularValues_toEuclideanLin_unitary_mul _ G.U

/-- Unitary invariance of singular values on the right GSVD factor (`template.tex:82-83`). -/
theorem GSVD.singularValues_mul_invSqrt_right (G : GSVD A B) :
    (Matrix.toEuclideanLin
        (B * G.isFullColumnRankPair.posDef_conjTranspose_mul_add.1.invSqrt)).singularValues =
      (Matrix.toEuclideanLin (gsvSigmaB (𝕜 := 𝕜) p n G.β)).singularValues := by
  let W : Matrix.unitaryGroup (Fin n) 𝕜 :=
    ⟨G.R * G.posDef_R_gram.1.invSqrt, G.polarFactor_mem_unitaryGroup⟩
  rw [G.mul_invSqrt_right]
  calc (Matrix.toEuclideanLin
          ((G.V : Matrix (Fin p) (Fin p) 𝕜) * gsvSigmaB (𝕜 := 𝕜) p n G.β *
            (W : Matrix (Fin n) (Fin n) 𝕜))).singularValues
      = (Matrix.toEuclideanLin
          ((G.V : Matrix (Fin p) (Fin p) 𝕜) * gsvSigmaB (𝕜 := 𝕜) p n G.β)).singularValues :=
        Matrix.singularValues_toEuclideanLin_mul_unitary _ W
    _ = (Matrix.toEuclideanLin (gsvSigmaB (𝕜 := 𝕜) p n G.β)).singularValues :=
        Matrix.singularValues_toEuclideanLin_unitary_mul _ G.V

/-- Uniqueness of `\alpha_i` from any `G : GSVD A B`:
`G.α i = gsvAlpha G.isFullColumnRankPair i`. -/
theorem GSVD.alpha_eq_gsvAlpha (G : GSVD A B) (i : Fin n) :
    G.α i = gsvAlpha G.isFullColumnRankPair i := by
  have hgram :
      (gsvSigmaA (𝕜 := 𝕜) m n G.α)ᴴ * gsvSigmaA (𝕜 := 𝕜) m n G.α =
        ((1 : Matrix.unitaryGroup (Fin n) 𝕜) : Matrix (Fin n) (Fin n) 𝕜) *
          Matrix.diagonal (fun j : Fin n ↦ ((G.α j ^ 2 : ℝ) : 𝕜)) *
          ((1 : Matrix.unitaryGroup (Fin n) 𝕜) : Matrix (Fin n) (Fin n) 𝕜)ᴴ := by
    simp only [OneMemClass.coe_one, Matrix.one_mul, Matrix.conjTranspose_one, Matrix.mul_one]
    exact conjTranspose_gsvSigmaA_mul_self G.α G.α_eq_zero_of_ge
  have hsv := singularValues_eq_of_conjTranspose_mul_self_unitary_diagonal
    (gsvSigmaA (𝕜 := 𝕜) m n G.α) G.α G.α_nonneg G.α_antitone 1 hgram i
  rw [← hsv, gsvAlpha_def]
  exact (DFunLike.congr_fun G.singularValues_mul_invSqrt_left (i : ℕ)).symm

/-- Uniqueness of `\beta_i` from any `G : GSVD A B`:
`G.β i = gsvBeta G.isFullColumnRankPair i`. -/
theorem GSVD.beta_eq_gsvBeta (G : GSVD A B) (i : Fin n) :
    G.β i = gsvBeta G.isFullColumnRankPair i := by
  let P_rev : Matrix.unitaryGroup (Fin n) 𝕜 := Matrix.permutationUnitary Fin.revPerm
  let β_rev : Fin n → ℝ := fun j ↦ G.β (Fin.revPerm j)
  have hβ_rev_nonneg : ∀ j, 0 ≤ β_rev j := fun _ ↦ G.β_nonneg _
  have hβ_rev_anti : Antitone β_rev := fun _ _ hac ↦ G.β_monotone (Fin.rev_le_rev.mpr hac)
  have hgram :
      (gsvSigmaB (𝕜 := 𝕜) p n G.β)ᴴ * gsvSigmaB (𝕜 := 𝕜) p n G.β =
        (P_rev : Matrix (Fin n) (Fin n) 𝕜) *
          Matrix.diagonal (fun j : Fin n ↦ ((β_rev j ^ 2 : ℝ) : 𝕜)) *
          (P_rev : Matrix (Fin n) (Fin n) 𝕜)ᴴ := by
    rw [Matrix.coe_permutationUnitary Fin.revPerm,
      permMatrix_mul_diagonal_mul_conjTranspose_permMatrix_rev Fin.revPerm
        (fun j : Fin n ↦ ((G.β j ^ 2 : ℝ) : 𝕜))]
    exact conjTranspose_gsvSigmaB_mul_self G.β G.β_eq_zero_of_lt
  have hsv := singularValues_eq_of_conjTranspose_mul_self_unitary_diagonal
    (gsvSigmaB (𝕜 := 𝕜) p n G.β) β_rev hβ_rev_nonneg hβ_rev_anti P_rev hgram
    ⟨n - 1 - i.1, by omega⟩
  have hrev_val : (Fin.revPerm ⟨n - 1 - i.1, by omega⟩ : Fin n) = i := by
    ext
    simp [Fin.revPerm]
    omega
  have hβ_i : β_rev ⟨n - 1 - i.1, by omega⟩ = G.β i := by
    dsimp only [β_rev]
    rw [hrev_val]
  rw [← hβ_i, ← hsv, gsvBeta_def]
  exact (DFunLike.congr_fun G.singularValues_mul_invSqrt_right (n - 1 - i.1)).symm

end GSVDStepOne

/-! ### 4. Existence of `GSVD` and Polar-Factor Witness -/

section Existence

variable {𝕜 : Type*} [RCLike 𝕜] {m p n : ℕ}

private lemma exists_left_unitary_of_gram_gsvSigmaB (Y : Matrix (Fin p) (Fin n) 𝕜) (β : Fin n → ℝ)
    (hY_gram : Yᴴ * Y = Matrix.diagonal (fun j : Fin n ↦ ((β j ^ 2 : ℝ) : 𝕜)))
    (hβ_zero_lt : ∀ j : Fin n, j.1 < n - p → β j = 0) :
    ∃ V : Matrix.unitaryGroup (Fin p) 𝕜,
      (V : Matrix (Fin p) (Fin p) 𝕜) * gsvSigmaB p n β = Y := by
  let s : Set (Fin p) := {i | ∃ h : i.1 + (n - p) < n, β ⟨i.1 + (n - p), h⟩ ≠ 0}
  let v : Fin p → EuclideanSpace 𝕜 (Fin p) := fun i ↦
    if h : i.1 + (n - p) < n then
      ((β ⟨i.1 + (n - p), h⟩)⁻¹ : 𝕜) •
        (EuclideanSpace.equiv (Fin p) 𝕜).symm (fun r ↦ Y r ⟨i.1 + (n - p), h⟩)
    else 0
  have hv_ortho : Orthonormal 𝕜 (s.domRestrict v) := by
    rw [orthonormal_iff_ite]
    intro ⟨i₁, hi₁⟩ ⟨i₂, hi₂⟩
    rcases hi₁ with ⟨h₁, hβ₁⟩
    rcases hi₂ with ⟨h₂, hβ₂⟩
    let j₁ : Fin n := ⟨i₁.1 + (n - p), h₁⟩
    let j₂ : Fin n := ⟨i₂.1 + (n - p), h₂⟩
    have hj_eq_iff : j₁ = j₂ ↔ i₁ = i₂ := by
      simp only [j₁, j₂, Fin.ext_iff]
      omega
    simp only [Set.domRestrict_apply, v, h₁, h₂, ↓reduceDIte, inner_smul_left,
      inner_smul_right, RCLike.conj_inv, RCLike.conj_ofReal]
    have hinnerY :
        ⟪(EuclideanSpace.equiv (Fin p) 𝕜).symm (fun r ↦ Y r j₁),
         (EuclideanSpace.equiv (Fin p) 𝕜).symm (fun r ↦ Y r j₂)⟫_𝕜 = (Yᴴ * Y) j₁ j₂ := by
      rw [EuclideanSpace.inner_eq_star_dotProduct, Matrix.mul_apply, dotProduct]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      change Y r j₂ * star (Y r j₁) = (Yᴴ) j₁ r * Y r j₂
      simp only [Matrix.conjTranspose_apply, RCLike.star_def, mul_comm]
    rw [hinnerY, hY_gram, Matrix.diagonal_apply]
    by_cases h12 : (⟨i₁, ⟨h₁, hβ₁⟩⟩ : s) = ⟨i₂, ⟨h₂, hβ₂⟩⟩
    · have hi12 : i₁ = i₂ := congrArg Subtype.val h12
      subst hi12
      simp only [j₁, j₂, ↓reduceIte, sq, ← RCLike.ofReal_inv, ← RCLike.ofReal_mul]
      rw [← RCLike.ofReal_one]
      congr 1
      calc _
          = ((β ⟨i₁.1 + (n - p), h₂⟩)⁻¹ * β ⟨i₁.1 + (n - p), h₂⟩) *
              ((β ⟨i₁.1 + (n - p), h₂⟩)⁻¹ * β ⟨i₁.1 + (n - p), h₂⟩) := by ring
        _ = 1 := by rw [inv_mul_cancel₀ hβ₂, mul_one]
    · have hi12 : i₁ ≠ i₂ := fun h ↦ h12 (Subtype.ext h)
      have hj12 : j₁ ≠ j₂ := fun h ↦ hi12 (hj_eq_iff.mp h)
      simp [h12, hj12]
  have hcard_p : Module.finrank 𝕜 (EuclideanSpace 𝕜 (Fin p)) = Fintype.card (Fin p) := by simp
  obtain ⟨b, hb_ext⟩ := Orthonormal.exists_orthonormalBasis_extension_of_card_eq hcard_p hv_ortho
  let e_p := EuclideanSpace.basisFun (Fin p) 𝕜
  let V : Matrix.unitaryGroup (Fin p) 𝕜 :=
    ⟨e_p.toBasis.toMatrix b.toBasis, e_p.toMatrix_orthonormalBasis_mem_unitary b⟩
  have hY_col_zero : ∀ j : Fin n, β j = 0 → ∀ r : Fin p, Y r j = 0 := by
    intro j hj r
    have hjj := congrArg (fun M : Matrix (Fin n) (Fin n) 𝕜 ↦ M j j) hY_gram
    rw [Matrix.mul_apply, Matrix.diagonal_apply_eq, hj] at hjj
    simp only [sq, mul_zero, RCLike.ofReal_zero] at hjj
    have hsum_nonneg : ∀ a ∈ (Finset.univ : Finset (Fin p)),
        0 ≤ RCLike.re ((Yᴴ) j a * Y a j) := fun a _ ↦ by
      rw [Matrix.conjTranspose_apply, mul_comm, RCLike.star_def, RCLike.mul_conj (Y a j)]
      norm_cast
      exact sq_nonneg _
    have hre := congrArg RCLike.re hjj
    rw [map_sum, map_zero, Finset.sum_eq_zero_iff_of_nonneg hsum_nonneg] at hre
    have hr0 := hre r (Finset.mem_univ r)
    rw [Matrix.conjTranspose_apply, mul_comm, RCLike.star_def, RCLike.mul_conj (Y r j)] at hr0
    norm_cast at hr0
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp hr0)
  refine ⟨V, ?_⟩
  ext r j
  rw [Matrix.mul_apply]
  by_cases hex : ∃ i : Fin p, i.1 + (n - p) = j.1
  · rcases hex with ⟨i, hi⟩
    rw [Finset.sum_eq_single i]
    · simp only [gsvSigmaB_apply, hi, ↓reduceIte]
      have hlt : i.1 + (n - p) < n := hi ▸ j.2
      have hj_eq : (⟨i.1 + (n - p), hlt⟩ : Fin n) = j := Fin.ext hi
      by_cases hβ0 : β j = 0
      · rw [hβ0, RCLike.ofReal_zero, mul_zero, hY_col_zero j hβ0 r]
      · have his : i ∈ s := ⟨hlt, by rwa [hj_eq]⟩
        have hbi : b i = v i := hb_ext i his
        have hVri : (V : Matrix (Fin p) (Fin p) 𝕜) r i = (b i).ofLp r := rfl
        rw [hVri, hbi]
        simp only [v, hlt, ↓reduceDIte, hj_eq, PiLp.smul_apply, smul_eq_mul]
        change ((β j)⁻¹ : 𝕜) * Y r j * (β j : 𝕜) = Y r j
        rw [mul_comm, ← mul_assoc, ← RCLike.ofReal_inv, ← RCLike.ofReal_mul,
          mul_inv_cancel₀ hβ0, RCLike.ofReal_one, one_mul]
    · intro i' _ hi'
      have hne : i'.1 + (n - p) ≠ j.1 := fun h ↦ hi' (Fin.ext (by omega))
      simp [gsvSigmaB_apply, hne]
    · intro h; exact absurd (Finset.mem_univ _) h
  · have hnot : ∀ i : Fin p, ¬ i.1 + (n - p) = j.1 := fun i h ↦ hex ⟨i, h⟩
    have hsum0 : ∑ i : Fin p, (V : Matrix (Fin p) (Fin p) 𝕜) r i *
        gsvSigmaB (𝕜 := 𝕜) p n β i j = 0 :=
      Finset.sum_eq_zero fun i _ ↦ by simp [gsvSigmaB_apply, hnot i]
    rw [hsum0]
    have hj_lt : j.1 < n - p := by
      by_contra hge
      have hpn : p ≤ n := by
        by_contra hlt_np
        exact hnot ⟨j.1, by omega⟩ (by dsimp only; omega)
      exact hnot ⟨j.1 - (n - p), by omega⟩ (by dsimp only; omega)
    exact (hY_col_zero j (hβ_zero_lt j hj_lt) r).symm

/-- Every full-column-rank pair `(A, B)` admits a `GSVD` together with a unitary polar-factor
witness `W = R * (Rᴴ * R)⁻¹/²` (`template.tex:74-83`). -/
theorem exists_gsvd_polar_factorization {A : Matrix (Fin m) (Fin n) 𝕜}
    {B : Matrix (Fin p) (Fin n) 𝕜} (hAB : IsFullColumnRankPair A B) :
    ∃ (G : GSVD A B) (W : Matrix.unitaryGroup (Fin n) 𝕜),
      G.α = gsvAlpha hAB ∧
      G.β = gsvBeta hAB ∧
      G.Rᴴ * G.R = Aᴴ * A + Bᴴ * B ∧
      G.R * G.posDef_R_gram.1.invSqrt = (W : Matrix (Fin n) (Fin n) 𝕜) ∧
      A * hAB.posDef_conjTranspose_mul_add.1.invSqrt =
        (G.U : Matrix (Fin m) (Fin m) 𝕜) * gsvSigmaA m n (gsvAlpha hAB) *
          (G.R * G.posDef_R_gram.1.invSqrt) ∧
      B * hAB.posDef_conjTranspose_mul_add.1.invSqrt =
        (G.V : Matrix (Fin p) (Fin p) 𝕜) * gsvSigmaB p n (gsvBeta hAB) *
          (G.R * G.posDef_R_gram.1.invSqrt) := by
  let hH := hAB.posDef_conjTranspose_mul_add
  let Hinv := hH.1.invSqrt
  let MA := A * Hinv
  let MB := B * Hinv
  obtain ⟨UA, VA, hMA_svd, hMB_gram⟩ := exists_unitary_normalized_gram hAB
  have hVA_right : (VA : Matrix (Fin n) (Fin n) 𝕜) * (VA : Matrix (Fin n) (Fin n) 𝕜)ᴴ = 1 :=
    Matrix.mem_unitaryGroup_iff.mp VA.property
  have hVA_left : (VA : Matrix (Fin n) (Fin n) 𝕜)ᴴ * (VA : Matrix (Fin n) (Fin n) 𝕜) = 1 :=
    Matrix.mem_unitaryGroup_iff'.mp VA.property
  let Y : Matrix (Fin p) (Fin n) 𝕜 := MB * (VA : Matrix (Fin n) (Fin n) 𝕜)
  have hY_gram : Yᴴ * Y = Matrix.diagonal (fun j : Fin n ↦ ((gsvBeta hAB j ^ 2 : ℝ) : 𝕜)) := by
    calc Yᴴ * Y
        = (VA : Matrix (Fin n) (Fin n) 𝕜)ᴴ * (MBᴴ * MB) * (VA : Matrix (Fin n) (Fin n) 𝕜) := by
          simp only [Y, Matrix.conjTranspose_mul, Matrix.mul_assoc]
      _ = ((VA : Matrix (Fin n) (Fin n) 𝕜)ᴴ * (VA : Matrix (Fin n) (Fin n) 𝕜)) *
            Matrix.diagonal (fun j ↦ ((1 - gsvAlpha hAB j ^ 2 : ℝ) : 𝕜)) *
            ((VA : Matrix (Fin n) (Fin n) 𝕜)ᴴ * (VA : Matrix (Fin n) (Fin n) 𝕜)) := by
          rw [hMB_gram]
          simp only [Matrix.mul_assoc]
      _ = Matrix.diagonal (fun j : Fin n ↦ ((gsvBeta hAB j ^ 2 : ℝ) : 𝕜)) := by
          rw [hVA_left, Matrix.one_mul, Matrix.mul_one]
          congr 1
          ext j
          have hsub_r : (1 : ℝ) - gsvAlpha hAB j ^ 2 = gsvBeta hAB j ^ 2 := by
            linarith [gsvAlpha_sq_add_gsvBeta_sq hAB j]
          rw [hsub_r]
  have hβ_zero_lt : ∀ j : Fin n, j.1 < n - p → gsvBeta hAB j = 0 := fun j hj ↦ by
    have hk : min p n ≤ n - 1 - j.1 := by omega
    rw [gsvBeta_def]
    exact singularValues_toEuclideanLin_eq_zero_of_min_le MB hk
  obtain ⟨V, hV_sigma⟩ := exists_left_unitary_of_gram_gsvSigmaB Y (gsvBeta hAB) hY_gram hβ_zero_lt
  have hMB_fac : MB = (V : Matrix (Fin p) (Fin p) 𝕜) * gsvSigmaB p n (gsvBeta hAB) *
      (VA : Matrix (Fin n) (Fin n) 𝕜)ᴴ := by
    calc MB
        = MB * ((VA : Matrix (Fin n) (Fin n) 𝕜) * (VA : Matrix (Fin n) (Fin n) 𝕜)ᴴ) := by
          rw [hVA_right, Matrix.mul_one]
      _ = Y * (VA : Matrix (Fin n) (Fin n) 𝕜)ᴴ := by simp only [Y, Matrix.mul_assoc]
      _ = (V : Matrix (Fin p) (Fin p) 𝕜) * gsvSigmaB p n (gsvBeta hAB) *
            (VA : Matrix (Fin n) (Fin n) 𝕜)ᴴ := by rw [hV_sigma]
  have hHinv_unit : IsUnit Hinv :=
    hH.invSqrt_posDef.posSemidef.posDef_iff_isUnit.mp hH.invSqrt_posDef
  have hHinv_det : IsUnit Hinv.det := (Matrix.isUnit_iff_isUnit_det Hinv).mp hHinv_unit
  let R : Matrix (Fin n) (Fin n) 𝕜 := (VA : Matrix (Fin n) (Fin n) 𝕜)ᴴ * Hinv⁻¹
  have hR_unit : IsUnit R := by
    have hVAh_unit : IsUnit (VA : Matrix (Fin n) (Fin n) 𝕜)ᴴ :=
      ⟨⟨(VA : Matrix (Fin n) (Fin n) 𝕜)ᴴ, VA, hVA_left, hVA_right⟩, rfl⟩
    have hHinv_inv_unit : IsUnit Hinv⁻¹ :=
      ⟨⟨Hinv⁻¹, Hinv, Matrix.nonsing_inv_mul Hinv hHinv_det,
        Matrix.mul_nonsing_inv Hinv hHinv_det⟩, rfl⟩
    exact hVAh_unit.mul hHinv_inv_unit
  have hA_fac : A = (UA : Matrix (Fin m) (Fin m) 𝕜) * gsvSigmaA m n (gsvAlpha hAB) * R := by
    calc A
        = A * (Hinv * Hinv⁻¹) := by
          rw [Matrix.mul_nonsing_inv Hinv hHinv_det, Matrix.mul_one]
      _ = MA * Hinv⁻¹ := by simp only [MA, Matrix.mul_assoc]
      _ = (UA : Matrix (Fin m) (Fin m) 𝕜) * gsvSigmaA m n (gsvAlpha hAB) * R := by
          dsimp only [MA]
          rw [hMA_svd]
          simp only [R, Matrix.mul_assoc]
  have hB_fac : B = (V : Matrix (Fin p) (Fin p) 𝕜) * gsvSigmaB p n (gsvBeta hAB) * R := by
    calc B
        = B * (Hinv * Hinv⁻¹) := by
          rw [Matrix.mul_nonsing_inv Hinv hHinv_det, Matrix.mul_one]
      _ = MB * Hinv⁻¹ := by simp only [MB, Matrix.mul_assoc]
      _ = (V : Matrix (Fin p) (Fin p) 𝕜) * gsvSigmaB p n (gsvBeta hAB) * R := by
          rw [hMB_fac]
          simp only [R, Matrix.mul_assoc]
  let G : GSVD A B :=
    { U := UA
      V := V
      R := R
      R_isUnit := hR_unit
      α := gsvAlpha hAB
      β := gsvBeta hAB
      α_nonneg := gsvAlpha_nonneg hAB
      β_nonneg := gsvBeta_nonneg hAB
      α_antitone := gsvAlpha_antitone hAB
      β_monotone := gsvBeta_monotone hAB
      sq_add_sq := gsvAlpha_sq_add_gsvBeta_sq hAB
      α_eq_zero_of_ge := fun j hj ↦ by
        have hk : min m n ≤ j.1 := by omega
        rw [gsvAlpha_def]
        exact singularValues_toEuclideanLin_eq_zero_of_min_le MA hk
      β_eq_zero_of_lt := hβ_zero_lt
      A_eq := hA_fac
      B_eq := hB_fac }
  have hR_polar :
      G.R * G.posDef_R_gram.1.invSqrt =
        ((star VA : Matrix.unitaryGroup (Fin n) 𝕜) : Matrix (Fin n) (Fin n) 𝕜) := by
    have hinv_eq : G.posDef_R_gram.1.invSqrt = Hinv :=
      G.posDef_R_gram.invSqrt_eq_of_sq_eq_inv hH.invSqrt_posDef
        (by rw [hH.invSqrt_sq_eq_inv, G.gram_eq])
    rw [hinv_eq]
    calc (VA : Matrix (Fin n) (Fin n) 𝕜)ᴴ * Hinv⁻¹ * Hinv
        = (VA : Matrix (Fin n) (Fin n) 𝕜)ᴴ * (Hinv⁻¹ * Hinv) := by simp only [Matrix.mul_assoc]
      _ = ((star VA : Matrix.unitaryGroup (Fin n) 𝕜) : Matrix (Fin n) (Fin n) 𝕜) := by
          rw [Matrix.nonsing_inv_mul Hinv hHinv_det, Matrix.mul_one]
          rfl
  exact ⟨G, star VA, rfl, rfl, G.gram_eq.symm, hR_polar, G.mul_invSqrt_left, G.mul_invSqrt_right⟩

/-- Every full-column-rank pair `(A, B)` over an `RCLike` scalar field `𝕜` admits a generalized
singular value decomposition `GSVD A B` (`template.tex:75-83`). -/
theorem exists_gsvd {A : Matrix (Fin m) (Fin n) 𝕜} {B : Matrix (Fin p) (Fin n) 𝕜}
    (hAB : IsFullColumnRankPair A B) : Nonempty (GSVD A B) := by
  obtain ⟨G, _, _⟩ := exists_gsvd_polar_factorization hAB
  exact ⟨G⟩

end Existence

end Papers.arxiv_2106_04367

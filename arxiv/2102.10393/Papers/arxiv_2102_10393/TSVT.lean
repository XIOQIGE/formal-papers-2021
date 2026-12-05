module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A. H. Bentbib, A. El Hachimi, K. Jbilou, A.
   Ratnani, "On the tensor nuclear norm and the total variation regularization for image and
   video completion", arXiv:2102.10393, https://arxiv.org/abs/2102.10393. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import «Papers».arxiv_2102_10393.«NuclearNorm»

/-!
# Tensor Singular Value Thresholding (T-SVT)

Formalization of Section 2.5 (`\eqref{eq 24}`, Algorithm 3, and Theorem 3 `\label{theo 8}`,
`Tensor-completion.tex:389-404`) of Bentbib, El Hachimi, Jbilou, and Ratnani (`arXiv:2102.10393`):

- **Tensor singular value thresholding (`\eqref{eq 24}`, `Tensor-completion.tex:394`)**:
  `tsvt τ A`, soft-thresholding the Fourier-domain singular values of `A` by `τ`.
- **Well-definedness across T-SVD choices**: `tsvt_eq_of_tsvd`, proving that for `τ > 0` any
  T-SVD `A = U * S * Vᵀ` yields the same thresholded reconstruction `tsvt τ A`.
- **Proximal optimality (Theorem 3, `\label{theo 8}`, `Tensor-completion.tex:399-404`)**:
  `tsvt_proximal_unique_min`, proving that for `τ > 0`, `tsvt τ A` is the unique global minimizer
  of `X ↦ τ * tensorNuclearNorm X + (1 / 2) * tensorFrobNorm (A - X) ^ 2`, together with the
  `1 × 1 × 1` counterexample `tsvt_unscaled_counterexample` to the paper's unscaled objective in
  Theorem 3 (`Tensor-completion.tex:399-404`).

## Main declarations

- `tsvt`, `tsvt_eq_of_tsvd`, `tsvt_proximal_unique_min`, `tsvt_unscaled_counterexample`.

## Formalization Notes

- **Theorem 3 (`\label{theo 8}`, `Tensor-completion.tex:399-404`)**: The paper omits the `1 / 2`
  factor on the squared Frobenius penalty `‖A - X‖_F^2`, writing `τ ‖X‖_* + ‖A - X‖_F^2` instead of
  `τ ‖X‖_* + (1 / 2) ‖A - X‖_F^2` (cf. `\eqref{eq 3.11}` in Section 3, which uses the standard
  `1 / 2` scaling). `tsvt_unscaled_counterexample` gives a `1 × 1 × 1` counterexample to the
  unscaled formula, and `tsvt_proximal_unique_min` proves the repaired theorem.
-/

@[expose] public section

namespace Papers.arxiv_2102_10393

open scoped Matrix ComplexConjugate Kronecker RealInnerProductSpace

/-! ### Tensor Singular Value Thresholding (`\eqref{eq 24}`, Theorem 3 `\label{theo 8}`) -/

section TSVT

variable {n₁ n₂ n₃ : ℕ}

/-- **Definition 4 / Algorithm 3 (Tensor singular value thresholding, `\eqref{eq 24}`)**:
given `A = U * S * Vᵀ` from `exists_tsvd A`, soft-thresholds the Fourier-domain singular values by
`τ` and reconstructs `D_τ(A) = U * ifft(max(Re(Ŝ) - τ, 0)) * Vᵀ`. -/
noncomputable def tsvt [NeZero n₃] (τ : ℝ) (A : Tensor3 n₁ n₂ n₃ ℝ) : Tensor3 n₁ n₂ n₃ ℝ :=
  let htsvd := exists_tsvd A
  let U := Classical.choose htsvd
  let S := Classical.choose (Classical.choose_spec htsvd)
  let V := Classical.choose (Classical.choose_spec (Classical.choose_spec htsvd))
  let SHatTau : Tensor3 n₁ n₂ n₃ ℂ := fun k ↦ Matrix.of fun i j ↦
    if (i : ℕ) = (j : ℕ) then ((max ((tensorDFT S k i j).re - τ) 0 : ℝ) : ℂ) else 0
  tprod U (tprod (realIDFT SHatTau) (tensorTranspose V))

/-- Proximal unique-minimizer property for the soft-thresholded reconstruction constructed from
any T-SVD `A = U * S * Vᵀ`. -/
private lemma tsvt_of_tsvd_proximal_unique_min [NeZero n₃] {τ : ℝ} (hτ : 0 < τ)
    {A : Tensor3 n₁ n₂ n₃ ℝ} {U : Tensor3 n₁ n₁ n₃ ℝ} {S : Tensor3 n₁ n₂ n₃ ℝ}
    {V : Tensor3 n₂ n₂ n₃ ℝ}
    (hU : IsOrthogonalTensor U) (hV : IsOrthogonalTensor V) (hdiag : IsFDiagonal S)
    (hnonneg : ∀ (k : Fin n₃) (d : Fin (min n₁ n₂)),
      0 ≤ (tensorDFT S k ⟨d.1, lt_of_lt_of_le d.2 (min_le_left _ _)⟩
        ⟨d.1, lt_of_lt_of_le d.2 (min_le_right _ _)⟩).re ∧
      (tensorDFT S k ⟨d.1, lt_of_lt_of_le d.2 (min_le_left _ _)⟩
        ⟨d.1, lt_of_lt_of_le d.2 (min_le_right _ _)⟩).im = 0)
    (hA : A = tprod (tprod U S) (tensorTranspose V))
    (X : Tensor3 n₁ n₂ n₃ ℝ) :
    let SHatTau : Tensor3 n₁ n₂ n₃ ℂ := fun k ↦ Matrix.of fun i j ↦
      if (i : ℕ) = (j : ℕ) then ((max ((tensorDFT S k i j).re - τ) 0 : ℝ) : ℂ) else 0
    let XStar := tprod U (tprod (realIDFT SHatTau) (tensorTranspose V))
    τ * tensorNuclearNorm XStar + (1 / 2 : ℝ) * tensorFrobNorm (A - XStar) ^ 2 ≤
      τ * tensorNuclearNorm X + (1 / 2 : ℝ) * tensorFrobNorm (A - X) ^ 2 ∧
    (τ * tensorNuclearNorm XStar + (1 / 2 : ℝ) * tensorFrobNorm (A - XStar) ^ 2 =
      τ * tensorNuclearNorm X + (1 / 2 : ℝ) * tensorFrobNorm (A - X) ^ 2 → X = XStar) := by
  open scoped Matrix.Norms.L2Operator in
  intro SHatTau XStar
  let STau : Tensor3 n₁ n₂ n₃ ℝ := realIDFT SHatTau
  have hXStar_def : XStar = tprod U (tprod STau (tensorTranspose V)) := rfl
  have hsymS := (tensorDFT_conj_symm S).2
  have hre_symS (k : Fin n₃) (i : Fin n₁) (j : Fin n₂) :
      (tensorDFT S (-k) i j).re = (tensorDFT S k i j).re := by
    have h1 := congrFun (congrFun (hsymS k) i) j
    simp only [Matrix.map_apply, RCLike.star_def] at h1
    rw [← h1, Complex.conj_re]
  have hsym_STau : ∀ k : Fin n₃, (SHatTau k).map star = SHatTau (-k) := by
    intro k
    ext i j
    simp only [Matrix.map_apply, SHatTau, Matrix.of_apply]
    split_ifs with h
    · simp only [RCLike.star_def, Complex.conj_ofReal, hre_symS]
    · simp
  have hdft_STau : tensorDFT STau = SHatTau := tensorDFT_realIDFT_of_conj_symm SHatTau hsym_STau
  let SRem : Tensor3 n₁ n₂ n₃ ℝ := S - STau
  have hdft_sub (X₁ X₂ : Tensor3 n₁ n₂ n₃ ℝ) (k : Fin n₃) (i : Fin n₁) (j : Fin n₂) :
      tensorDFT (X₁ - X₂) k i j = tensorDFT X₁ k i j - tensorDFT X₂ k i j := by
    simp only [tensorDFT_apply, Pi.sub_apply, Matrix.sub_apply, Complex.ofReal_sub, mul_sub,
      Finset.sum_sub_distrib]
  have hSRem_diag : IsFDiagonal SRem := by
    intro r i j hij
    have hidft : tensorIDFT (tensorDFT SRem) r i j = 0 := by
      simp only [tensorIDFT_apply]
      refine Finset.sum_eq_zero fun k _ ↦ ?_
      have hS0 : tensorDFT S k i j = 0 := by
        simp only [tensorDFT_apply]
        refine Finset.sum_eq_zero fun s _ ↦ ?_
        have hds : S s i j = 0 := hdiag s i j hij
        simp [hds]
      have hT0 : tensorDFT STau k i j = 0 := by
        rw [hdft_STau]; simp [SHatTau, hij]
      have hR0 : tensorDFT SRem k i j = 0 := by
        dsimp only [SRem]; rw [hdft_sub, hS0, hT0, sub_zero]
      rw [hR0, mul_zero]
    rw [tensorIDFT_tensorDFT] at hidft
    exact Complex.ofReal_eq_zero.mp hidft
  have hS_im0 : ∀ (k : Fin n₃) (i : Fin n₁) (j : Fin n₂), (tensorDFT S k i j).im = 0 := by
    intro k i j
    by_cases hij : (i : ℕ) = (j : ℕ)
    · have hlt : (i : ℕ) < min n₁ n₂ := lt_min i.2 (hij ▸ j.2)
      have hj_eq : (⟨i.1, lt_of_lt_of_le hlt (min_le_right _ _)⟩ : Fin n₂) = j := Fin.ext hij
      have hi_eq : (⟨i.1, lt_of_lt_of_le hlt (min_le_left _ _)⟩ : Fin n₁) = i := Fin.ext rfl
      simpa [hi_eq, hj_eq] using (hnonneg k ⟨i.1, hlt⟩).2
    · have hS0 : tensorDFT S k i j = 0 := by
        simp only [tensorDFT_apply]
        refine Finset.sum_eq_zero fun s _ ↦ ?_
        have hds : S s i j = 0 := hdiag s i j hij
        simp [hds]
      rw [hS0, Complex.zero_im]
  have hSRem_nonneg : ∀ (k : Fin n₃) (d : Fin (min n₁ n₂)),
      0 ≤ (tensorDFT SRem k ⟨d.1, lt_of_lt_of_le d.2 (min_le_left _ _)⟩
        ⟨d.1, lt_of_lt_of_le d.2 (min_le_right _ _)⟩).re ∧
      (tensorDFT SRem k ⟨d.1, lt_of_lt_of_le d.2 (min_le_left _ _)⟩
        ⟨d.1, lt_of_lt_of_le d.2 (min_le_right _ _)⟩).im = 0 := by
    intro k d
    let i : Fin n₁ := ⟨d.1, lt_of_lt_of_le d.2 (min_le_left _ _)⟩
    let j : Fin n₂ := ⟨d.1, lt_of_lt_of_le d.2 (min_le_right _ _)⟩
    dsimp only [SRem]
    rw [hdft_sub, hdft_STau]
    simp only [SHatTau, Matrix.of_apply, ↓reduceIte, Complex.sub_re, Complex.ofReal_re,
      Complex.sub_im, Complex.ofReal_im, sub_zero]
    refine ⟨?_, hS_im0 k i j⟩
    by_cases hgt : (tensorDFT S k i j).re ≤ τ
    · rw [max_eq_right (sub_nonpos.mpr hgt)]; linarith [(hnonneg k d).1]
    · push Not at hgt
      rw [max_eq_left (sub_nonneg.mpr hgt.le)]; linarith
  have hSRem_le : ∀ (k : Fin n₃) (i : Fin n₁) (j : Fin n₂),
      (tensorDFT SRem k i j).re ≤ τ := by
    intro k i j
    dsimp only [SRem]
    rw [hdft_sub, hdft_STau]
    simp only [SHatTau, Matrix.of_apply]
    by_cases hij : (i : ℕ) = (j : ℕ)
    · simp only [hij, ↓reduceIte, Complex.sub_re, Complex.ofReal_re]
      by_cases hgt : (tensorDFT S k i j).re ≤ τ
      · rw [max_eq_right (sub_nonpos.mpr hgt)]; linarith
      · push Not at hgt
        rw [max_eq_left (sub_nonneg.mpr hgt.le)]; linarith
    · have hS0 : tensorDFT S k i j = 0 := by
        simp only [tensorDFT_apply]
        refine Finset.sum_eq_zero fun s _ ↦ ?_
        have hds : S s i j = 0 := hdiag s i j hij
        simp [hds]
      simp only [hij, ↓reduceIte, sub_zero, hS0, Complex.zero_re]
      exact hτ.le
  have hAX_diff : A - XStar = tprod U (tprod SRem (tensorTranspose V)) := by
    rw [hA, hXStar_def, tprod_assoc]
    dsimp only [SRem]
    ext r i j
    simp only [tprod_slice_eq, Pi.sub_apply, Matrix.sub_apply, tensorTranspose_apply,
      Matrix.sum_apply, Matrix.mul_apply, mul_sub, sub_mul, Finset.sum_sub_distrib]
  let G : Matrix (Fin n₃ × Fin n₁) (Fin n₃ × Fin n₂) ℝ := τ⁻¹ • (bcirc A - bcirc XStar)
  have hUtU : (bcirc U)ᵀ * bcirc U = 1 := by
    rw [← bcirc_tensorTranspose, ← bcirc_tprod, hU.2, bcirc_tensorEye]
  have hVtV : (bcirc V)ᵀ * bcirc V = 1 := by
    rw [← bcirc_tensorTranspose, ← bcirc_tprod, hV.2, bcirc_tensorEye]
  have hbdiff : bcirc A - bcirc XStar = bcirc U * bcirc SRem * (bcirc V)ᵀ := by
    have hbsub : bcirc A - bcirc XStar = bcirc (A - XStar) := by
      ext ⟨k, i⟩ ⟨s, j⟩; simp
    rw [hbsub, hAX_diff, bcirc_tprod, bcirc_tprod, bcirc_tensorTranspose, Matrix.mul_assoc]
  have hbXStar : bcirc XStar = bcirc U * bcirc STau * (bcirc V)ᵀ := by
    rw [hXStar_def, bcirc_tprod, bcirc_tprod, bcirc_tensorTranspose, Matrix.mul_assoc]
  have hSTau_diag : IsFDiagonal STau := by
    intro r i j hij
    have hidft : tensorIDFT (tensorDFT STau) r i j = 0 := by
      simp only [tensorIDFT_apply]
      refine Finset.sum_eq_zero fun k _ ↦ ?_
      have hT0 : tensorDFT STau k i j = 0 := by
        rw [hdft_STau]; simp [SHatTau, hij]
      rw [hT0, mul_zero]
    rw [tensorIDFT_tensorDFT] at hidft
    exact Complex.ofReal_eq_zero.mp hidft
  have hSTau_nonneg : ∀ (k : Fin n₃) (d : Fin (min n₁ n₂)),
      0 ≤ (tensorDFT STau k ⟨d.1, lt_of_lt_of_le d.2 (min_le_left _ _)⟩
        ⟨d.1, lt_of_lt_of_le d.2 (min_le_right _ _)⟩).re ∧
      (tensorDFT STau k ⟨d.1, lt_of_lt_of_le d.2 (min_le_left _ _)⟩
        ⟨d.1, lt_of_lt_of_le d.2 (min_le_right _ _)⟩).im = 0 := by
    intro k d
    rw [hdft_STau]
    simp [SHatTau]
  have hSRem_nonneg4 : ∀ (k : Fin n₃) (i : Fin n₁) (j : Fin n₂),
      0 ≤ (tensorDFT SRem k i j).re ∧ (tensorDFT SRem k i j).im = 0 := by
    intro k i j
    dsimp only [SRem]
    rw [hdft_sub, hdft_STau]
    simp only [SHatTau, Matrix.of_apply]
    by_cases hij : (i : ℕ) = (j : ℕ)
    · have hlt : (i : ℕ) < min n₁ n₂ := lt_min i.2 (hij ▸ j.2)
      have hj_eq : (⟨i.1, lt_of_lt_of_le hlt (min_le_right _ _)⟩ : Fin n₂) = j := Fin.ext hij
      have hi_eq : (⟨i.1, lt_of_lt_of_le hlt (min_le_left _ _)⟩ : Fin n₁) = i := Fin.ext rfl
      have hre_ge := (hnonneg k ⟨i.1, hlt⟩).1
      rw [hi_eq, hj_eq] at hre_ge
      simp only [hij, ↓reduceIte, Complex.sub_re, Complex.ofReal_re, Complex.sub_im,
        Complex.ofReal_im, hS_im0 k i j, sub_zero]
      refine ⟨?_, trivial⟩
      by_cases hgt : (tensorDFT S k i j).re ≤ τ
      · rw [max_eq_right (sub_nonpos.mpr hgt)]; linarith
      · push Not at hgt
        rw [max_eq_left (sub_nonneg.mpr hgt.le)]; linarith
    · have hS0 : tensorDFT S k i j = 0 := by
        simp only [tensorDFT_apply]
        refine Finset.sum_eq_zero fun s _ ↦ ?_
        have hds : S s i j = 0 := hdiag s i j hij
        simp [hds]
      simp only [hij, ↓reduceIte, sub_zero, hS0, Complex.zero_re, Complex.zero_im]
      exact ⟨le_rfl, trivial⟩
  have hG_norm : ‖G‖ ≤ 1 := by
    have hSRem_op : ‖bcirc SRem‖ ≤ τ :=
      l2_opNorm_bcirc_fDiagonal_le hSRem_diag hτ.le hSRem_nonneg4 hSRem_le
    have hI1 : (1 : Matrix (Fin n₃ × Fin n₁) (Fin n₃ × Fin n₁) ℝ)ᵀ * 1 = 1 := by simp
    have hI2 : (1 : Matrix (Fin n₃ × Fin n₂) (Fin n₃ × Fin n₂) ℝ)ᵀ * 1 = 1 := by simp
    have hU_le : ‖bcirc U‖ ≤ 1 := by
      simpa using Matrix.l2_opNorm_mul_transpose_le_one_of_transpose_mul_self hUtU hI1
    have hVt_le : ‖(bcirc V)ᵀ‖ ≤ 1 := by
      have hV_le : ‖bcirc V‖ ≤ 1 := by
        simpa using Matrix.l2_opNorm_mul_transpose_le_one_of_transpose_mul_self hVtV hI2
      simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
        (Matrix.l2_opNorm_conjTranspose (bcirc V)).trans_le hV_le
    have hdiff_op : ‖bcirc A - bcirc XStar‖ ≤ τ := by
      rw [hbdiff]
      calc ‖bcirc U * bcirc SRem * (bcirc V)ᵀ‖
          ≤ ‖bcirc U * bcirc SRem‖ * ‖(bcirc V)ᵀ‖ := l2_opNorm_mul_le _ _
        _ ≤ (‖bcirc U‖ * ‖bcirc SRem‖) * ‖(bcirc V)ᵀ‖ :=
            mul_le_mul_of_nonneg_right (l2_opNorm_mul_le _ _) (norm_nonneg _)
        _ ≤ (1 * τ) * 1 := by gcongr
        _ = τ := by ring
    simp only [G, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hτ)]
    calc τ⁻¹ * ‖bcirc A - bcirc XStar‖
        ≤ τ⁻¹ * τ := mul_le_mul_of_nonneg_left hdiff_op (inv_nonneg.mpr hτ.le)
      _ = 1 := inv_mul_cancel₀ hτ.ne'
  have hG_trace : (Gᵀ * bcirc XStar).trace = Matrix.nuclearNorm (bcirc XStar) := by
    have htr_diff : ((bcirc A - bcirc XStar)ᵀ * bcirc XStar).trace =
        ((bcirc SRem)ᵀ * bcirc STau).trace := by
      rw [hbdiff, hbXStar, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose]
      calc (bcirc V * ((bcirc SRem)ᵀ * (bcirc U)ᵀ) * (bcirc U * bcirc STau * (bcirc V)ᵀ)).trace
          = (bcirc V * (bcirc SRem)ᵀ * ((bcirc U)ᵀ * bcirc U) * bcirc STau * (bcirc V)ᵀ).trace := by
              simp only [Matrix.mul_assoc]
        _ = ((bcirc V)ᵀ * (bcirc V * ((bcirc SRem)ᵀ * bcirc STau))).trace := by
              rw [hUtU, Matrix.mul_one, Matrix.trace_mul_comm]
              simp only [Matrix.mul_assoc]
        _ = ((bcirc SRem)ᵀ * bcirc STau).trace := by
              rw [← Matrix.mul_assoc, hVtV, Matrix.one_mul]
    have hinner_rem : ((bcirc SRem)ᵀ * bcirc STau).trace =
        τ * ((bcirc (rectEye n₁ n₂ n₃))ᵀ * bcirc STau).trace := by
      have h1 : ((bcirc SRem)ᵀ * bcirc STau).trace = (n₃ : ℝ) * tensorInner STau SRem := by
        rw [tensorInner_eq_bcirc, mul_inv_cancel_left₀ (Nat.cast_ne_zero.mpr (NeZero.ne n₃))]
      have h2 : ((bcirc (rectEye n₁ n₂ n₃))ᵀ * bcirc STau).trace =
          (n₃ : ℝ) * tensorInner STau (rectEye n₁ n₂ n₃) := by
        rw [tensorInner_eq_bcirc, mul_inv_cancel_left₀ (Nat.cast_ne_zero.mpr (NeZero.ne n₃))]
      rw [h1, h2]
      have hparseval1 := tensorDFT_inner STau SRem
      have hparseval2 := tensorDFT_inner STau (rectEye n₁ n₂ n₃)
      have hsum_eq : (complexTensorInner (tensorDFT STau) (tensorDFT SRem)).re =
          τ * (complexTensorInner (tensorDFT STau) (tensorDFT (rectEye n₁ n₂ n₃))).re := by
        simp only [complexTensorInner, Complex.re_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun i _ ↦
          Finset.sum_congr rfl fun j _ ↦ ?_
        simp only [hdft_STau, SHatTau, Matrix.of_apply, RCLike.star_def]
        by_cases hij : (i : ℕ) = (j : ℕ)
        · have hE_ij : tensorDFT (rectEye n₁ n₂ n₃) k i j = 1 := by
            simp only [tensorDFT_apply, rectEye, Matrix.of_apply]
            rw [Finset.sum_eq_single 0]
            · simp [unnormDftMatrix_apply, hij]
            · intro r _ hr; simp [hr]
            · intro h0; exact absurd (Finset.mem_univ 0) h0
          simp only [hij, ↓reduceIte, hE_ij, mul_one, Complex.conj_ofReal, Complex.re_ofReal_mul,
            Complex.ofReal_re]
          by_cases hgt : (tensorDFT S k i j).re ≤ τ
          · rw [max_eq_right (sub_nonpos.mpr hgt)]; simp
          · push Not at hgt
            rw [max_eq_left (sub_nonneg.mpr hgt.le)]
            have hrem_re : (tensorDFT SRem k i j).re = τ := by
              dsimp only [SRem]
              rw [hdft_sub, hdft_STau]
              simp only [SHatTau, Matrix.of_apply, hij, ↓reduceIte,
                max_eq_left (sub_nonneg.mpr hgt.le), Complex.sub_re, Complex.ofReal_re]
              ring
            rw [hrem_re]; ring
        · simp [hij]
      rw [hparseval1, hparseval2, hsum_eq]; ring
    have hnn_STau : Matrix.nuclearNorm (bcirc XStar) =
        ((bcirc (rectEye n₁ n₂ n₃))ᵀ * bcirc STau).trace := by
      have hnn1 : Matrix.nuclearNorm (bcirc XStar) = Matrix.nuclearNorm (bcirc STau) := by
        rw [hbXStar, Matrix.nuclearNorm_mul_transpose_of_transpose_mul_self hVtV,
          Matrix.nuclearNorm_mul_left_of_transpose_mul_self hUtU]
      rw [hnn1, (nuclearNorm_bcirc_fDiagonal hSTau_diag hSTau_nonneg).2, tensorInner_comm,
        tensorInner_eq_bcirc, mul_inv_cancel_left₀ (Nat.cast_ne_zero.mpr (NeZero.ne n₃))]
    simp only [G, Matrix.transpose_smul, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul]
    rw [htr_diff, hinner_rem, hnn_STau, ← mul_assoc, inv_mul_cancel₀ hτ.ne', one_mul]
  have hsubgrad : G ∈ Matrix.nuclearNormSubdiff (bcirc XStar) :=
    Matrix.mem_nuclearNormSubdiff_iff_opNorm_le_one_and_trace_eq.mpr ⟨hG_norm, hG_trace⟩
  have hsub_ineq := Matrix.mem_nuclearNormSubdiff_iff.mp hsubgrad (bcirc X)
  have hquad_mat :
      (1 / 2 : ℝ) * ((bcirc A - bcirc X)ᵀ * (bcirc A - bcirc X)).trace =
        (1 / 2 : ℝ) * ((bcirc A - bcirc XStar)ᵀ * (bcirc A - bcirc XStar)).trace -
          ((bcirc A - bcirc XStar)ᵀ * (bcirc X - bcirc XStar)).trace +
          (1 / 2 : ℝ) * ((bcirc X - bcirc XStar)ᵀ * (bcirc X - bcirc XStar)).trace := by
    have hdecomp : bcirc A - bcirc X = (bcirc A - bcirc XStar) - (bcirc X - bcirc XStar) := by abel
    have htr_symm : ((bcirc X - bcirc XStar)ᵀ * (bcirc A - bcirc XStar)).trace =
        ((bcirc A - bcirc XStar)ᵀ * (bcirc X - bcirc XStar)).trace := by
      rw [← Matrix.trace_transpose, Matrix.transpose_mul, Matrix.transpose_transpose]
    simp only [hdecomp, Matrix.transpose_sub, Matrix.sub_mul, Matrix.mul_sub, Matrix.trace_sub]
    simp only [Matrix.transpose_sub, Matrix.sub_mul, Matrix.mul_sub, Matrix.trace_sub] at htr_symm
    linarith
  have hobj_diff :
      (τ * tensorNuclearNorm XStar + (1 / 2 : ℝ) * tensorFrobNorm (A - XStar) ^ 2) +
        (1 / 2 : ℝ) * tensorFrobNorm (X - XStar) ^ 2 ≤
      τ * tensorNuclearNorm X + (1 / 2 : ℝ) * tensorFrobNorm (A - X) ^ 2 := by
    have hbAX : bcirc (A - X) = bcirc A - bcirc X := by
      ext ⟨k, i⟩ ⟨s, j⟩; simp
    have hbAXStar : bcirc (A - XStar) = bcirc A - bcirc XStar := by
      ext ⟨k, i⟩ ⟨s, j⟩; simp
    have hbXXStar : bcirc (X - XStar) = bcirc X - bcirc XStar := by
      ext ⟨k, i⟩ ⟨s, j⟩; simp
    rw [tensorNuclearNorm, tensorNuclearNorm, tensorFrobNorm_sq_eq_bcirc,
      tensorFrobNorm_sq_eq_bcirc, tensorFrobNorm_sq_eq_bcirc,
      Matrix.frobeniusBilin_eq_trace_transpose_mul,
      Matrix.frobeniusBilin_eq_trace_transpose_mul, Matrix.frobeniusBilin_eq_trace_transpose_mul,
      hbAX, hbAXStar, hbXXStar]
    have hsub_scaled := mul_le_mul_of_nonneg_left hsub_ineq
      (mul_nonneg hτ.le (inv_nonneg.mpr (Nat.cast_nonneg n₃)))
    have hquad_scaled := congrArg ((n₃ : ℝ)⁻¹ * ·) hquad_mat
    have htau_cancel : τ * (n₃ : ℝ)⁻¹ * τ⁻¹ = (n₃ : ℝ)⁻¹ := by
      calc τ * (n₃ : ℝ)⁻¹ * τ⁻¹ = (τ * τ⁻¹) * (n₃ : ℝ)⁻¹ := by ring
        _ = 1 * (n₃ : ℝ)⁻¹ := by rw [mul_inv_cancel₀ hτ.ne']
        _ = (n₃ : ℝ)⁻¹ := one_mul _
    simp only [G, Matrix.transpose_smul, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul]
      at hsub_scaled
    linear_combination hsub_scaled - hquad_scaled -
      ((bcirc A - bcirc XStar)ᵀ * (bcirc X - bcirc XStar)).trace * htau_cancel
  refine ⟨by linarith [sq_nonneg (tensorFrobNorm (X - XStar))], fun heq ↦ ?_⟩
  have hnorm_sq_le : (1 / 2 : ℝ) * tensorFrobNorm (X - XStar) ^ 2 ≤ 0 := by linarith
  have hnorm0 : tensorFrobNorm (X - XStar) = 0 :=
    sq_eq_zero_iff.mp (le_antisymm (by linarith) (sq_nonneg _))
  exact sub_eq_zero.mp ((tensorFrobNorm_eq_zero_iff (X - XStar)).mp hnorm0)

/-- **Theorem 3 (`\label{theo 8}`, repaired objective, `Tensor-completion.tex:399-404`)**:
For every `τ > 0` and `A : Tensor3 n₁ n₂ n₃ ℝ`, `X* = tsvt τ A` is the unique global minimizer of
`X ↦ τ * tensorNuclearNorm X + (1 / 2) * tensorFrobNorm (A - X) ^ 2`. -/
theorem tsvt_proximal_unique_min [NeZero n₃] {τ : ℝ} (hτ : 0 < τ)
    (A X : Tensor3 n₁ n₂ n₃ ℝ) :
    let XStar := tsvt τ A
    τ * tensorNuclearNorm XStar + (1 / 2 : ℝ) * tensorFrobNorm (A - XStar) ^ 2 ≤
      τ * tensorNuclearNorm X + (1 / 2 : ℝ) * tensorFrobNorm (A - X) ^ 2 ∧
    (τ * tensorNuclearNorm XStar + (1 / 2 : ℝ) * tensorFrobNorm (A - XStar) ^ 2 =
      τ * tensorNuclearNorm X + (1 / 2 : ℝ) * tensorFrobNorm (A - X) ^ 2 → X = XStar) := by
  let htsvd := exists_tsvd A
  have ⟨hU, hV, hdiag, hnonneg, _, hA⟩ :=
    Classical.choose_spec (Classical.choose_spec (Classical.choose_spec htsvd))
  exact tsvt_of_tsvd_proximal_unique_min hτ hU hV hdiag hnonneg hA X

/-- **Well-definedness of T-SVT across T-SVD choices (Definition 4 / Theorem 3 `\label{theo 8}`)**:
for any `τ > 0` and any T-SVD `A = U * S * Vᵀ` (`hU`, `hV`, `hdiag`, `hnonneg`), the
soft-thresholded reconstruction `U * ifft(max(Re(Ŝ) - τ, 0)) * Vᵀ` equals `tsvt τ A`. -/
theorem tsvt_eq_of_tsvd [NeZero n₃] {τ : ℝ} (hτ : 0 < τ)
    {A : Tensor3 n₁ n₂ n₃ ℝ} {U : Tensor3 n₁ n₁ n₃ ℝ} {S : Tensor3 n₁ n₂ n₃ ℝ}
    {V : Tensor3 n₂ n₂ n₃ ℝ}
    (hU : IsOrthogonalTensor U) (hV : IsOrthogonalTensor V) (hdiag : IsFDiagonal S)
    (hnonneg : ∀ (k : Fin n₃) (d : Fin (min n₁ n₂)),
      0 ≤ (tensorDFT S k ⟨d.1, lt_of_lt_of_le d.2 (min_le_left _ _)⟩
        ⟨d.1, lt_of_lt_of_le d.2 (min_le_right _ _)⟩).re ∧
      (tensorDFT S k ⟨d.1, lt_of_lt_of_le d.2 (min_le_left _ _)⟩
        ⟨d.1, lt_of_lt_of_le d.2 (min_le_right _ _)⟩).im = 0)
    (hA : A = tprod (tprod U S) (tensorTranspose V)) :
    let SHatTau : Tensor3 n₁ n₂ n₃ ℂ := fun k ↦ Matrix.of fun i j ↦
      if (i : ℕ) = (j : ℕ) then ((max ((tensorDFT S k i j).re - τ) 0 : ℝ) : ℂ) else 0
    tprod U (tprod (realIDFT SHatTau) (tensorTranspose V)) = tsvt τ A := by
  intro SHatTau
  let XCand := tprod U (tprod (realIDFT SHatTau) (tensorTranspose V))
  have h1 := (tsvt_of_tsvd_proximal_unique_min hτ hU hV hdiag hnonneg hA (tsvt τ A)).1
  have h2 := tsvt_proximal_unique_min hτ A XCand
  exact h2.2 (le_antisymm h2.1 h1)

/-- **Counterexample to the unscaled T-SVT objective in Theorem 3 (`\label{theo 8}`,
`Tensor-completion.tex:399-404`)**:
For `1 × 1 × 1` tensors with `τ = 1`, `A = 2`, `tsvt 1 A = 1` gives unscaled objective
`1 * ‖tsvt 1 A‖_* + ‖A - tsvt 1 A‖_F^2 = 2`, whereas `X = 3 / 2` gives `7 / 4 < 2`. -/
theorem tsvt_unscaled_counterexample :
    let A : Tensor3 1 1 1 ℝ := fun _ ↦ Matrix.of fun _ _ ↦ 2
    let X : Tensor3 1 1 1 ℝ := fun _ ↦ Matrix.of fun _ _ ↦ 3 / 2
    (1 : ℝ) * tensorNuclearNorm X + tensorFrobNorm (A - X) ^ 2 <
      (1 : ℝ) * tensorNuclearNorm (tsvt 1 A) + tensorFrobNorm (A - tsvt 1 A) ^ 2 := by
  intro A X
  have hnn_1x1 (M : Tensor3 1 1 1 ℝ) : tensorNuclearNorm M = |M 0 0 0| := by
    have hb : bcirc M = Matrix.diagonal (fun _ : Fin 1 × Fin 1 ↦ M 0 0 0) := by
      ext ⟨k, i⟩ ⟨s, j⟩
      fin_cases k; fin_cases i; fin_cases s; fin_cases j
      simp
    simp [tensorNuclearNorm, hb, Matrix.nuclearNorm_diagonal]
  have hfrob_1x1 (M : Tensor3 1 1 1 ℝ) : tensorFrobNorm M ^ 2 = M 0 0 0 ^ 2 := by
    simp [tensorFrobNorm_sq]
  have htsvt_val : tsvt 1 A = fun _ ↦ Matrix.of fun _ _ ↦ 1 := by
    let E1 : Tensor3 1 1 1 ℝ := fun _ ↦ Matrix.of fun _ _ ↦ 1
    have hmin := (tsvt_proximal_unique_min (zero_lt_one : (0 : ℝ) < 1) A E1).2
    symm
    refine hmin (le_antisymm (tsvt_proximal_unique_min (zero_lt_one : (0 : ℝ) < 1) A E1).1 ?_)
    have h1_obj : (1 : ℝ) * tensorNuclearNorm E1 +
        (1 / 2 : ℝ) * tensorFrobNorm (A - E1) ^ 2 = 3 / 2 := by
      rw [hnn_1x1, hfrob_1x1]
      simp [A, E1]
      norm_num
    rw [h1_obj, hnn_1x1, hfrob_1x1]
    simp only [Pi.sub_apply, Matrix.sub_apply, A, Matrix.of_apply]
    nlinarith [abs_nonneg (tsvt 1 A 0 0 0), le_abs_self (tsvt 1 A 0 0 0),
      neg_le_abs (tsvt 1 A 0 0 0), sq_nonneg (tsvt 1 A 0 0 0 - 1)]
  rw [htsvt_val, hnn_1x1, hnn_1x1, hfrob_1x1, hfrob_1x1]
  simp [A, X]
  norm_num

end TSVT

end Papers.arxiv_2102_10393

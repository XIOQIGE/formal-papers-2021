module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Evgeny Bobrov, Boris Chinyaev, Viktor Kuznetsov, Hao Lu, Dmitrii Minenkov, Sergey Troshin, Daniil
Yudakov, and Danila Zaev, "Adaptive Regularized Zero-Forcing Beamforming in Massive MIMO with
Multi-Antenna Users", arXiv:2107.00853 (v6), https://arxiv.org/abs/2107.00853. Original paper
copyright (c) 2021-2023 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
README.md. -/

public import Papers.arxiv_2107_00853.AdaptivePrecoding

import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Affine

/-!
# MMSE Receive Detection and Parametric Differentiable RZF Precoding

Formalization of per-user and global block-diagonal Minimum Mean-Squared Error (MMSE) receive
detection (`\eqref{MMSE_1}`, deterministic and stochastic global MSE optimality under inter-user
interference cancellation and right-pseudoinverse zero-forcing precoding `W = H⁺`, uniqueness, and
positive desired-signal inner product) together with parametric differentiable Regularized
Zero-Forcing (`\eqref{Diff RZF}`, Gram invertibility, power-constraint feasibility, and ARZF
initialization coincidence), following Section 2.1.4 (lines 303–350) and Section 2.3.3 (lines
842–846) of Bobrov, Chinyaev, Kuznetsov, Lu, Minenkov, Troshin, Yudakov, and Zaev
(`arXiv:2107.00853v6`).

## Main declarations

- **MMSE detector (`\eqref{MMSE_1}`)**:
  `Papers.arxiv_2107_00853.userMMSEDetector` (`_def`, `_apply`),
  `Papers.arxiv_2107_00853.mmseDetector` (`_def`, `_apply_eq`, `_apply_ne`),
  `Papers.arxiv_2107_00853.extractUserDetector` (`_def`, `_apply`,
  `extractUserDetector_mmseDetector`),
  `Papers.arxiv_2107_00853.posDef_mmseGram`,
  `Papers.arxiv_2107_00853.isUnit_mmseGram`,
  `Papers.arxiv_2107_00853.userMMSEDetector_mul_gram`,
  `Papers.arxiv_2107_00853.mseObjective_sub_userMMSEDetector_eq`,
  `Papers.arxiv_2107_00853.mseObjective_userMMSEDetector_le`,
  `Papers.arxiv_2107_00853.eq_userMMSEDetector_of_mseObjective_le`,
  `Papers.arxiv_2107_00853.userMMSEDetector_signal_pos`.
- **Stochastic MMSE optimality (Section 2.1.4, Lemma 2.4)**:
  `Papers.arxiv_2107_00853.integral_userMimoOutput_sub_sq_eq_mseObjective`,
  `Papers.arxiv_2107_00853.stochastic_mse_mmseDetector_le_of_no_interference`,
  `Papers.arxiv_2107_00853.stochastic_mse_mmseDetector_le_pinv`.
- **Parametric differentiable RZF (`\eqref{Diff RZF}`)**:
  `Papers.arxiv_2107_00853.paramUnnormRZF` (`_def`, `_apply`),
  `Papers.arxiv_2107_00853.paramRZF` (`_def`, `_apply`),
  `Papers.arxiv_2107_00853.posDef_paramRZFGram`,
  `Papers.arxiv_2107_00853.isUnit_paramRZFGram`,
  `Papers.arxiv_2107_00853.paramUnnormRZF_ne_zero_iff`,
  `Papers.arxiv_2107_00853.hasPerAntennaPower_paramRZF`,
  `Papers.arxiv_2107_00853.hasTotalPower_paramRZF`,
  `Papers.arxiv_2107_00853.paramUnnormRZF_init_eq_arzfMatrix`,
  `Papers.arxiv_2107_00853.paramRZF_init_eq_arzfPerAntennaPrecoder`,
  `Papers.arxiv_2107_00853.posDef_conjTranspose_mul_diagInv_mul_add_one`,
  `Papers.arxiv_2107_00853.paramUnnormRZF_eq_inv_mul`,
  `Papers.arxiv_2107_00853.mul_paramUnnormRZF_diag_re_pos`,
  `Papers.arxiv_2107_00853.svd_channel_mulVec_paramRZF_ne_zero`.

## Source correspondence

Corresponds to `interacttfssample_cond.tex`
(`arXiv:2107.00853v6`):
- Section 2.1.4, Known MMSE detection (`\eqref{MMSE_1}` and Lemma 2.4, lines 307–350):
  `userMMSEDetector`, `mmseDetector`, `extractUserDetector`, `posDef_mmseGram`, `isUnit_mmseGram`,
  `userMMSEDetector_mul_gram`, `mseObjective_sub_userMMSEDetector_eq`,
  `mseObjective_userMMSEDetector_le`, `eq_userMMSEDetector_of_mseObjective_le`,
  `userMMSEDetector_signal_pos`, `integral_userMimoOutput_sub_sq_eq_mseObjective`,
  `stochastic_mse_mmseDetector_le_of_no_interference`, and
  `stochastic_mse_mmseDetector_le_pinv`.
- Parametric differentiable RZF (`\eqref{Diff RZF}`, lines 842–846): `paramUnnormRZF`,
  `paramRZF`, `posDef_paramRZFGram`, `isUnit_paramRZFGram`, `paramUnnormRZF_ne_zero_iff`,
  `hasPerAntennaPower_paramRZF`, `hasTotalPower_paramRZF`, `paramUnnormRZF_init_eq_arzfMatrix`,
  `paramRZF_init_eq_arzfPerAntennaPrecoder`, `posDef_conjTranspose_mul_diagInv_mul_add_one`,
  `paramUnnormRZF_eq_inv_mul`, `mul_paramUnnormRZF_diag_re_pos`, and
  `svd_channel_mulVec_paramRZF_ne_zero`.

## Formalization notes

See `Papers/arxiv_2107_00853/README.md` (`## Formalization Notes`, Item 5) regarding per-user
indexing and right-inverse compatibility in Lemma 2.4 (lines 313–350).
-/

@[expose] public section

namespace Papers.arxiv_2107_00853

open scoped ComplexConjugate ComplexOrder InnerProductSpace Matrix Matrix.Norms.Frobenius

/-! ### Minimum Mean-Squared Error (MMSE) Detection -/

section MMSE

/-- Per-user Minimum Mean-Squared Error (MMSE) detection matrix
`G_k^{MMSE}(W_k) = (H_k W_k)ᴴ (H_k W_k (H_k W_k)ᴴ + σ² I)⁻¹` (`\eqref{MMSE_1}`). -/
noncomputable def userMMSEDetector {r l T : ℕ} (Hk : Matrix (Fin r) (Fin T) ℂ)
    (Wk : Matrix (Fin T) (Fin l) ℂ) (σ : ℝ) : Matrix (Fin l) (Fin r) ℂ :=
  (Hk * Wk)ᴴ *
    (Hk * Wk * (Hk * Wk)ᴴ + ((σ ^ 2 : ℝ) : ℂ) • (1 : Matrix (Fin r) (Fin r) ℂ))⁻¹

/-- Definitional equality for `userMMSEDetector`. -/
theorem userMMSEDetector_def {r l T : ℕ} (Hk : Matrix (Fin r) (Fin T) ℂ)
    (Wk : Matrix (Fin T) (Fin l) ℂ) (σ : ℝ) :
    userMMSEDetector Hk Wk σ = (Hk * Wk)ᴴ *
      (Hk * Wk * (Hk * Wk)ᴴ + ((σ ^ 2 : ℝ) : ℂ) • (1 : Matrix (Fin r) (Fin r) ℂ))⁻¹ := rfl

/-- Entrywise evaluation of `userMMSEDetector`. -/
@[simp, grind =]
theorem userMMSEDetector_apply {r l T : ℕ} (Hk : Matrix (Fin r) (Fin T) ℂ)
    (Wk : Matrix (Fin T) (Fin l) ℂ) (σ : ℝ) (i : Fin l) (j : Fin r) :
    userMMSEDetector Hk Wk σ i j = ((Hk * Wk)ᴴ *
      (Hk * Wk * (Hk * Wk)ᴴ + ((σ ^ 2 : ℝ) : ℂ) • (1 : Matrix (Fin r) (Fin r) ℂ))⁻¹) i j := rfl

/-- Global block-diagonal MMSE detection matrix
`G^{MMSE}(W) = bdiag(G₁^{MMSE}(W₁), ..., G_K^{MMSE}(W_K))` (`\eqref{MMSE_1}`). -/
noncomputable def mmseDetector {K T : ℕ} {R L : Fin K → ℕ}
    (H : ∀ k, Matrix (Fin (R k)) (Fin T) ℂ)
    (W : Matrix (Fin T) (Σ k, Fin (L k)) ℂ) (σ : ℝ) :
    Matrix (Σ k, Fin (L k)) (Σ k, Fin (R k)) ℂ :=
  Matrix.blockDiagonal' fun k ↦ userMMSEDetector (H k) (extractUserPrecoder W k) σ

/-- Definitional equality for `mmseDetector`. -/
theorem mmseDetector_def {K T : ℕ} {R L : Fin K → ℕ}
    (H : ∀ k, Matrix (Fin (R k)) (Fin T) ℂ)
    (W : Matrix (Fin T) (Σ k, Fin (L k)) ℂ) (σ : ℝ) :
    mmseDetector H W σ =
      Matrix.blockDiagonal' fun k ↦ userMMSEDetector (H k) (extractUserPrecoder W k) σ := rfl

/-- Intra-user block entry of `mmseDetector`. -/
@[simp, grind =]
theorem mmseDetector_apply_eq {K T : ℕ} {R L : Fin K → ℕ}
    (H : ∀ k, Matrix (Fin (R k)) (Fin T) ℂ) (W : Matrix (Fin T) (Σ k, Fin (L k)) ℂ)
    (σ : ℝ) (k : Fin K) (l : Fin (L k)) (r : Fin (R k)) :
    mmseDetector H W σ ⟨k, l⟩ ⟨k, r⟩ =
      userMMSEDetector (H k) (extractUserPrecoder W k) σ l r :=
  Matrix.blockDiagonal'_apply_eq
    (fun k ↦ userMMSEDetector (H k) (extractUserPrecoder W k) σ) k l r

/-- Off-diagonal user block entry of `mmseDetector` vanishes. -/
@[simp, grind =]
theorem mmseDetector_apply_ne {K T : ℕ} {R L : Fin K → ℕ}
    (H : ∀ k, Matrix (Fin (R k)) (Fin T) ℂ) (W : Matrix (Fin T) (Σ k, Fin (L k)) ℂ)
    (σ : ℝ) {k₁ k₂ : Fin K} (l : Fin (L k₁)) (r : Fin (R k₂)) (hk : k₁ ≠ k₂) :
    mmseDetector H W σ ⟨k₁, l⟩ ⟨k₂, r⟩ = 0 :=
  Matrix.blockDiagonal'_apply_ne
    (fun k ↦ userMMSEDetector (H k) (extractUserPrecoder W k) σ) l r hk

/-- Extract the `k`-th user's detection block `G_k` from a global detection matrix `G`. -/
def extractUserDetector {K : ℕ} {R L : Fin K → ℕ}
    (G : Matrix (Σ k, Fin (L k)) (Σ k, Fin (R k)) ℂ) (k : Fin K) :
    Matrix (Fin (L k)) (Fin (R k)) ℂ := Matrix.of fun l r ↦ G ⟨k, l⟩ ⟨k, r⟩

/-- Definitional equality for `extractUserDetector`. -/
theorem extractUserDetector_def {K : ℕ} {R L : Fin K → ℕ}
    (G : Matrix (Σ k, Fin (L k)) (Σ k, Fin (R k)) ℂ) (k : Fin K) :
    extractUserDetector G k = Matrix.of fun l r ↦ G ⟨k, l⟩ ⟨k, r⟩ := rfl

/-- Entrywise evaluation of `extractUserDetector`. -/
@[simp, grind =]
theorem extractUserDetector_apply {K : ℕ} {R L : Fin K → ℕ}
    (G : Matrix (Σ k, Fin (L k)) (Σ k, Fin (R k)) ℂ) (k : Fin K)
    (l : Fin (L k)) (r : Fin (R k)) : extractUserDetector G k l r = G ⟨k, l⟩ ⟨k, r⟩ := rfl

/-- Extracting user `k`'s detector from `mmseDetector H W σ` yields
`userMMSEDetector (H k) (extractUserPrecoder W k) σ`. -/
@[simp]
theorem extractUserDetector_mmseDetector {K T : ℕ} {R L : Fin K → ℕ}
    (H : ∀ k, Matrix (Fin (R k)) (Fin T) ℂ) (W : Matrix (Fin T) (Σ k, Fin (L k)) ℂ)
    (σ : ℝ) (k : Fin K) : extractUserDetector (mmseDetector H W σ) k =
      userMMSEDetector (H k) (extractUserPrecoder W k) σ := by ext l r; simp

/-- For `σ ≠ 0`, the MMSE Gram matrix `H_k W_k (H_k W_k)ᴴ + σ² I` is Hermitian positive
definite. -/
theorem posDef_mmseGram {r l T : ℕ} (Hk : Matrix (Fin r) (Fin T) ℂ)
    (Wk : Matrix (Fin T) (Fin l) ℂ) {σ : ℝ} (hσ : σ ≠ 0) :
    (Hk * Wk * (Hk * Wk)ᴴ + ((σ ^ 2 : ℝ) : ℂ) • (1 : Matrix (Fin r) (Fin r) ℂ)).PosDef :=
  posDef_mul_conjTranspose_add_smul (Hk * Wk) (sq_pos_of_ne_zero hσ)

/-- For `σ ≠ 0`, the MMSE Gram matrix `H_k W_k (H_k W_k)ᴴ + σ² I` is invertible. -/
theorem isUnit_mmseGram {r l T : ℕ} (Hk : Matrix (Fin r) (Fin T) ℂ)
    (Wk : Matrix (Fin T) (Fin l) ℂ) {σ : ℝ} (hσ : σ ≠ 0) :
    IsUnit (Hk * Wk * (Hk * Wk)ᴴ + ((σ ^ 2 : ℝ) : ℂ) • (1 : Matrix (Fin r) (Fin r) ℂ)) :=
  (posDef_mmseGram Hk Wk hσ).isUnit

/-- Right-multiplying `userMMSEDetector Hk Wk σ` by its Gram matrix recovers `(Hk * Wk)ᴴ`. -/
theorem userMMSEDetector_mul_gram {r l T : ℕ} (Hk : Matrix (Fin r) (Fin T) ℂ)
    (Wk : Matrix (Fin T) (Fin l) ℂ) {σ : ℝ} (hσ : σ ≠ 0) : userMMSEDetector Hk Wk σ *
      (Hk * Wk * (Hk * Wk)ᴴ + ((σ ^ 2 : ℝ) : ℂ) • (1 : Matrix (Fin r) (Fin r) ℂ)) =
      (Hk * Wk)ᴴ := by
  rw [userMMSEDetector_def, Matrix.mul_assoc,
    Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp (isUnit_mmseGram Hk Wk hσ)),
    Matrix.mul_one]

private lemma conjTranspose_userMMSEDetector {r l T : ℕ} (Hk : Matrix (Fin r) (Fin T) ℂ)
    (Wk : Matrix (Fin T) (Fin l) ℂ) {σ : ℝ} (hσ : σ ≠ 0) :
    (userMMSEDetector Hk Wk σ)ᴴ = rzfMatrix (Hk * Wk)ᴴ (σ ^ 2) := by
  have hInv : ((Hk * Wk * (Hk * Wk)ᴴ +
      ((σ ^ 2 : ℝ) : ℂ) • (1 : Matrix (Fin r) (Fin r) ℂ))⁻¹)ᴴ =
      (Hk * Wk * (Hk * Wk)ᴴ + ((σ ^ 2 : ℝ) : ℂ) • (1 : Matrix (Fin r) (Fin r) ℂ))⁻¹ := by
    rw [Matrix.conjTranspose_nonsing_inv, (posDef_mmseGram Hk Wk hσ).isHermitian]
  rw [userMMSEDetector_def, Matrix.conjTranspose_mul, hInv, Matrix.conjTranspose_conjTranspose]
  simpa [Matrix.conjTranspose_conjTranspose] using
    (rzfMatrix_eq_inv_mul (Hk * Wk)ᴴ (sq_pos_of_ne_zero hσ)).symm

private lemma mseObjective_eq_rzfObjective_conjTranspose {r l T : ℕ}
    (Gk : Matrix (Fin l) (Fin r) ℂ) (Hk : Matrix (Fin r) (Fin T) ℂ)
    (Wk : Matrix (Fin T) (Fin l) ℂ) (σ : ℝ) :
    mseObjective Gk Hk Wk σ = rzfObjective (Hk * Wk)ᴴ Gkᴴ (σ ^ 2) := by
  rw [mseObjective_eq_frobenius, rzfObjective_def]
  have h1 : ‖Gk * Hk * Wk - (1 : Matrix (Fin l) (Fin l) ℂ)‖ =
      ‖(Hk * Wk)ᴴ * Gkᴴ - (1 : Matrix (Fin l) (Fin l) ℂ)‖ := by
    rw [← Matrix.frobenius_norm_conjTranspose (Gk * Hk * Wk - (1 : Matrix (Fin l) (Fin l) ℂ))]
    simp only [Matrix.conjTranspose_sub, Matrix.conjTranspose_mul, Matrix.conjTranspose_one,
      Matrix.mul_assoc]
  rw [h1, ← Matrix.frobenius_norm_conjTranspose Gk]

/-- Completing-the-square identity for the per-user MSE objective around
`G* = userMMSEDetector Hk Wk σ`:
`mseObjective Gk Hk Wk σ = mseObjective G* Hk Wk σ + ‖(Gk - G*) Hk Wk‖^2 + σ^2 ‖Gk - G*‖^2`. -/
theorem mseObjective_sub_userMMSEDetector_eq {r l T : ℕ}
    (Gk : Matrix (Fin l) (Fin r) ℂ) (Hk : Matrix (Fin r) (Fin T) ℂ)
    (Wk : Matrix (Fin T) (Fin l) ℂ) {σ : ℝ} (hσ : σ ≠ 0) :
    mseObjective Gk Hk Wk σ = mseObjective (userMMSEDetector Hk Wk σ) Hk Wk σ +
      ‖(Gk - userMMSEDetector Hk Wk σ) * (Hk * Wk)‖ ^ 2 +
      σ ^ 2 * ‖Gk - userMMSEDetector Hk Wk σ‖ ^ 2 := by
  rw [mseObjective_eq_rzfObjective_conjTranspose Gk,
    mseObjective_eq_rzfObjective_conjTranspose (userMMSEDetector Hk Wk σ),
    conjTranspose_userMMSEDetector Hk Wk hσ,
    rzfObjective_sub_eq (Hk * Wk)ᴴ Gkᴴ (sq_pos_of_ne_zero hσ)]
  have h1 : ‖(Hk * Wk)ᴴ * (Gkᴴ - (userMMSEDetector Hk Wk σ)ᴴ)‖ =
      ‖(Gk - userMMSEDetector Hk Wk σ) * (Hk * Wk)‖ := by
    rw [← Matrix.frobenius_norm_conjTranspose ((Gk - userMMSEDetector Hk Wk σ) * (Hk * Wk))]
    simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_sub]
  have h2 : ‖Gkᴴ - (userMMSEDetector Hk Wk σ)ᴴ‖ = ‖Gk - userMMSEDetector Hk Wk σ‖ := by
    rw [← Matrix.frobenius_norm_conjTranspose (Gk - userMMSEDetector Hk Wk σ),
      Matrix.conjTranspose_sub]
  rw [conjTranspose_userMMSEDetector Hk Wk hσ] at h1 h2; rw [h1, h2]

/-- Global optimality of `userMMSEDetector Hk Wk σ`: for `σ ≠ 0`, `userMMSEDetector Hk Wk σ`
minimizes `mseObjective Gk Hk Wk σ` over all `Gk : Matrix (Fin l) (Fin r) ℂ`. -/
theorem mseObjective_userMMSEDetector_le {r l T : ℕ} (Gk : Matrix (Fin l) (Fin r) ℂ)
    (Hk : Matrix (Fin r) (Fin T) ℂ) (Wk : Matrix (Fin T) (Fin l) ℂ) {σ : ℝ} (hσ : σ ≠ 0) :
    mseObjective (userMMSEDetector Hk Wk σ) Hk Wk σ ≤ mseObjective Gk Hk Wk σ := by
  rw [mseObjective_sub_userMMSEDetector_eq Gk Hk Wk hσ]
  linarith [sq_nonneg ‖(Gk - userMMSEDetector Hk Wk σ) * (Hk * Wk)‖,
    mul_nonneg (sq_nonneg σ) (sq_nonneg ‖Gk - userMMSEDetector Hk Wk σ‖)]

/-- Uniqueness of the MMSE detector as global minimizer of `mseObjective` when `σ ≠ 0`. -/
theorem eq_userMMSEDetector_of_mseObjective_le {r l T : ℕ} (Gk : Matrix (Fin l) (Fin r) ℂ)
    (Hk : Matrix (Fin r) (Fin T) ℂ) (Wk : Matrix (Fin T) (Fin l) ℂ) {σ : ℝ} (hσ : σ ≠ 0)
    (hGk : mseObjective Gk Hk Wk σ ≤ mseObjective (userMMSEDetector Hk Wk σ) Hk Wk σ) :
    Gk = userMMSEDetector Hk Wk σ := by
  rw [mseObjective_eq_rzfObjective_conjTranspose Gk,
    mseObjective_eq_rzfObjective_conjTranspose (userMMSEDetector Hk Wk σ),
    conjTranspose_userMMSEDetector Hk Wk hσ] at hGk
  have hEq := eq_rzfMatrix_of_rzfObjective_le (Hk * Wk)ᴴ Gkᴴ (sq_pos_of_ne_zero hσ) hGk
  rw [← conjTranspose_userMMSEDetector Hk Wk hσ] at hEq
  exact Matrix.conjTranspose_injective hEq

/-- For `σ ≠ 0` and any stream `i` with nonvanishing received signal vector
`Hk *ᵥ (fun t ↦ Wk t i) ≠ 0`, the MMSE-filtered desired signal inner product
`userMMSEDetector Hk Wk σ i ⬝ᵥ (Hk *ᵥ fun t ↦ Wk t i)` has strictly positive real part. -/
theorem userMMSEDetector_signal_pos {r l T : ℕ} (Hk : Matrix (Fin r) (Fin T) ℂ)
    (Wk : Matrix (Fin T) (Fin l) ℂ) {σ : ℝ} (hσ : σ ≠ 0) (i : Fin l)
    (hi : Hk *ᵥ (fun t ↦ Wk t i) ≠ 0) :
    (0 : ℝ) < (userMMSEDetector Hk Wk σ i ⬝ᵥ (Hk *ᵥ fun t ↦ Wk t i)).re := by
  set M : Matrix (Fin r) (Fin r) ℂ :=
    Hk * Wk * (Hk * Wk)ᴴ + ((σ ^ 2 : ℝ) : ℂ) • (1 : Matrix (Fin r) (Fin r) ℂ)
  have hM_inv : M⁻¹.PosDef := (posDef_mmseGram Hk Wk hσ).inv
  set v : Fin r → ℂ := Hk *ᵥ fun t ↦ Wk t i
  have hDot_pos : (0 : ℂ) < star v ⬝ᵥ (M⁻¹ *ᵥ v) := hM_inv.dotProduct_mulVec_pos hi
  have hDot_eq : userMMSEDetector Hk Wk σ i ⬝ᵥ v = star v ⬝ᵥ (M⁻¹ *ᵥ v) := by
    simp only [userMMSEDetector_def, dotProduct, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Matrix.mulVec_apply, Matrix.row_apply, Pi.star_apply, v]
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    ring
  rw [hDot_eq]
  exact (RCLike.pos_iff.mp hDot_pos).1

end MMSE

/-! ### Parametric Differentiable Regularized Zero-Forcing (RZF) -/

section ParametricRZF

/-- Unnormalized parametric Regularized Zero-Forcing (RZF) matrix
`Ŵ(V, r) = Vᴴ (V Vᴴ + diag(r))⁻¹` (`\eqref{Diff RZF}`). -/
noncomputable def paramUnnormRZF {T : ℕ} {ιL : Type*} [Fintype ιL] [DecidableEq ιL]
    (V : Matrix ιL (Fin T) ℂ) (r : ιL → ℝ) : Matrix (Fin T) ιL ℂ :=
  Vᴴ * (V * Vᴴ + Matrix.diagonal fun l ↦ (r l : ℂ))⁻¹

/-- Definitional equality for `paramUnnormRZF`. -/
theorem paramUnnormRZF_def {T : ℕ} {ιL : Type*} [Fintype ιL] [DecidableEq ιL]
    (V : Matrix ιL (Fin T) ℂ) (r : ιL → ℝ) :
    paramUnnormRZF V r = Vᴴ * (V * Vᴴ + Matrix.diagonal fun l ↦ (r l : ℂ))⁻¹ := rfl

/-- Entrywise evaluation of `paramUnnormRZF`. -/
@[simp, grind =]
theorem paramUnnormRZF_apply {T : ℕ} {ιL : Type*} [Fintype ιL] [DecidableEq ιL]
    (V : Matrix ιL (Fin T) ℂ) (r : ιL → ℝ) (t : Fin T) (l : ιL) :
    paramUnnormRZF V r t l = (Vᴴ * (V * Vᴴ + Matrix.diagonal fun l ↦ (r l : ℂ))⁻¹) t l := rfl

/-- Per-antenna normalized parametric RZF precoding matrix
`W(V, r) = μ(Ŵ(V, r)) Ŵ(V, r)` (`\eqref{Diff RZF}`). -/
noncomputable def paramRZF {T : ℕ} [NeZero T] {ιL : Type*} [Fintype ιL] [DecidableEq ιL]
    (V : Matrix ιL (Fin T) ℂ) (r : ιL → ℝ) (P : ℝ) : Matrix (Fin T) ιL ℂ :=
  perAntennaNormalize (paramUnnormRZF V r) P

/-- Definitional equality for `paramRZF`. -/
theorem paramRZF_def {T : ℕ} [NeZero T] {ιL : Type*} [Fintype ιL] [DecidableEq ιL]
    (V : Matrix ιL (Fin T) ℂ) (r : ιL → ℝ) (P : ℝ) :
    paramRZF V r P = perAntennaNormalize (paramUnnormRZF V r) P := rfl

/-- Entrywise evaluation of `paramRZF`. -/
@[simp, grind =]
theorem paramRZF_apply {T : ℕ} [NeZero T] {ιL : Type*} [Fintype ιL] [DecidableEq ιL]
    (V : Matrix ιL (Fin T) ℂ) (r : ιL → ℝ) (P : ℝ) (t : Fin T) (l : ιL) :
    paramRZF V r P t l =
      (perAntennaScale (paramUnnormRZF V r) P : ℂ) * paramUnnormRZF V r t l := rfl

/-- When all regularization parameters `r l` are strictly positive, the parametric RZF Gram
matrix `V * Vᴴ + diag(r)` is Hermitian positive definite. -/
theorem posDef_paramRZFGram {T : ℕ} {ιL : Type*} [DecidableEq ιL]
    (V : Matrix ιL (Fin T) ℂ) {r : ιL → ℝ} (hr : ∀ l, 0 < r l) :
    (V * Vᴴ + Matrix.diagonal fun l ↦ (r l : ℂ)).PosDef :=
  Matrix.PosDef.posSemidef_add (Matrix.posSemidef_self_mul_conjTranspose V)
    (Matrix.posDef_diagonal_iff.mpr fun l ↦ Complex.zero_lt_real.mpr (hr l))

/-- When all regularization parameters `r l` are strictly positive, the parametric RZF Gram
matrix `V * Vᴴ + diag(r)` is invertible. -/
theorem isUnit_paramRZFGram {T : ℕ} {ιL : Type*} [Fintype ιL] [DecidableEq ιL]
    (V : Matrix ιL (Fin T) ℂ) {r : ιL → ℝ} (hr : ∀ l, 0 < r l) :
    IsUnit (V * Vᴴ + Matrix.diagonal fun l ↦ (r l : ℂ)) :=
  (posDef_paramRZFGram V hr).isUnit

/-- When `∀ l, 0 < r l`, `paramUnnormRZF V r` is nonzero if and only if `V` is nonzero. -/
theorem paramUnnormRZF_ne_zero_iff {T : ℕ} {ιL : Type*} [Fintype ιL] [DecidableEq ιL]
    (V : Matrix ιL (Fin T) ℂ) {r : ιL → ℝ} (hr : ∀ l, 0 < r l) :
    paramUnnormRZF V r ≠ 0 ↔ V ≠ 0 := by
  constructor
  · intro hW hV; subst hV; exact hW (by simp [paramUnnormRZF_def])
  · intro hV hW
    set A : Matrix ιL ιL ℂ := V * Vᴴ + Matrix.diagonal fun l ↦ (r l : ℂ)
    have hA : IsUnit A.det := (Matrix.isUnit_iff_isUnit_det A).mp (isUnit_paramRZFGram V hr)
    have hVH : Vᴴ = 0 := by
      calc Vᴴ = Vᴴ * (A⁻¹ * A) := by rw [Matrix.nonsing_inv_mul A hA, Matrix.mul_one]
        _ = (Vᴴ * A⁻¹) * A := by rw [Matrix.mul_assoc]
        _ = (0 : Matrix (Fin T) ιL ℂ) * A := by rw [← paramUnnormRZF_def, hW]
        _ = 0 := Matrix.zero_mul A
    exact hV (by rw [← Matrix.conjTranspose_conjTranspose V, hVH, Matrix.conjTranspose_zero])

/-- Parametric RZF satisfies the per-antenna transmit power constraint `HasPerAntennaPower` for
all regularization vectors `r` whenever `0 ≤ P`. -/
theorem hasPerAntennaPower_paramRZF {T : ℕ} [NeZero T] {ιL : Type*} [Fintype ιL] [DecidableEq ιL]
    (V : Matrix ιL (Fin T) ℂ) (r : ιL → ℝ) {P : ℝ} (hP : 0 ≤ P) :
    HasPerAntennaPower (paramRZF V r P) P :=
  hasPerAntennaPower_perAntennaNormalize (paramUnnormRZF V r) hP

/-- Parametric RZF satisfies the total transmit power constraint `HasTotalPower` for all
regularization vectors `r` whenever `0 ≤ P`. -/
theorem hasTotalPower_paramRZF {T : ℕ} [NeZero T] {ιL : Type*} [Fintype ιL] [DecidableEq ιL]
    (V : Matrix ιL (Fin T) ℂ) (r : ιL → ℝ) {P : ℝ} (hP : 0 ≤ P) :
    HasTotalPower (paramRZF V r P) P :=
  (hasPerAntennaPower_paramRZF V r hP).hasTotalPower (NeZero.pos T)

/-- At `r₀ l = ((Fintype.card ιL : ℝ) * σ ^ 2 / P) * (s l ^ 2)⁻¹`, `paramUnnormRZF` coincides
with `arzfMatrix` at baseline regularization `arzfBaselineRegParam (Fintype.card ιL) σ P`. -/
theorem paramUnnormRZF_init_eq_arzfMatrix {T : ℕ} {ιL : Type*} [Fintype ιL] [DecidableEq ιL]
    (V : Matrix ιL (Fin T) ℂ) (s : ιL → ℝ) (σ P : ℝ) :
    paramUnnormRZF V (fun l ↦ ((Fintype.card ιL : ℝ) * σ ^ 2 / P) * (s l ^ 2)⁻¹) =
      arzfMatrix V s (arzfBaselineRegParam (Fintype.card ιL) σ P) := rfl

/-- At `r₀ l = ((Fintype.card ιL : ℝ) * σ ^ 2 / P) * (s l ^ 2)⁻¹`, `paramRZF` coincides with
`arzfPerAntennaPrecoder` at baseline regularization
`arzfBaselineRegParam (Fintype.card ιL) σ P`. -/
theorem paramRZF_init_eq_arzfPerAntennaPrecoder {T : ℕ} [NeZero T] {ιL : Type*} [Fintype ιL]
    [DecidableEq ιL] (V : Matrix ιL (Fin T) ℂ) (s : ιL → ℝ) (σ P : ℝ) :
    paramRZF V (fun l ↦ ((Fintype.card ιL : ℝ) * σ ^ 2 / P) * (s l ^ 2)⁻¹) P =
      arzfPerAntennaPrecoder V s (arzfBaselineRegParam (Fintype.card ιL) σ P) P := rfl

private lemma paramUnnormRZF_eq_arzfMatrix_sqrt_inv {T : ℕ} {ιL : Type*} [Fintype ιL]
    [DecidableEq ιL] (V : Matrix ιL (Fin T) ℂ) {r : ιL → ℝ} (hr : ∀ l, 0 < r l) :
    paramUnnormRZF V r = arzfMatrix V (fun l ↦ Real.sqrt (r l)⁻¹) 1 := by
  have hDiag : (Matrix.diagonal fun l ↦ (r l : ℂ)) =
      arzfRegMatrix (fun l ↦ Real.sqrt (r l)⁻¹) 1 := by
    rw [arzfRegMatrix_def]
    congr 1
    ext l
    rw [Real.sq_sqrt (inv_nonneg.mpr (hr l).le), one_mul, inv_inv]
  rw [paramUnnormRZF_def, arzfMatrix_def, hDiag]

/-- When all regularization parameters `r l` are strictly positive, the dual Gram matrix
`Vᴴ diag(r⁻¹) V + I` is Hermitian positive definite. -/
theorem posDef_conjTranspose_mul_diagInv_mul_add_one {T : ℕ} {ιL : Type*} [Fintype ιL]
    [DecidableEq ιL] (V : Matrix ιL (Fin T) ℂ) {r : ιL → ℝ} (hr : ∀ l, 0 < r l) :
    (Vᴴ * Matrix.diagonal (fun l ↦ (((r l)⁻¹ : ℝ) : ℂ)) * V +
      (1 : Matrix (Fin T) (Fin T) ℂ)).PosDef := by
  set s : ιL → ℝ := fun l ↦ Real.sqrt (r l)⁻¹
  set S : Matrix ιL ιL ℂ := Matrix.diagonal fun l ↦ (s l : ℂ)
  have hSH : Sᴴ = S := conjTranspose_real_diagonal s
  have hS2 : S * S = Matrix.diagonal fun l ↦ (((r l)⁻¹ : ℝ) : ℂ) := by
    rw [Matrix.diagonal_mul_diagonal]
    congr 1
    ext l
    simp only [s, ← Complex.ofReal_mul, Real.mul_self_sqrt (inv_nonneg.mpr (hr l).le)]
  have hEq : Vᴴ * Matrix.diagonal (fun l ↦ (((r l)⁻¹ : ℝ) : ℂ)) * V +
      (1 : Matrix (Fin T) (Fin T) ℂ) =
      (S * V)ᴴ * (S * V)ᴴᴴ + ((1 : ℝ) : ℂ) • (1 : Matrix (Fin T) (Fin T) ℂ) := by
    rw [Matrix.conjTranspose_conjTranspose, Matrix.conjTranspose_mul, hSH, ← hS2]
    simp only [Matrix.mul_assoc, Complex.ofReal_one, one_smul]
  rw [hEq]
  exact posDef_mul_conjTranspose_add_smul (S * V)ᴴ zero_lt_one

/-- Dual-form parametric RZF identity
`Vᴴ (V Vᴴ + diag(r))⁻¹ = (Vᴴ diag(r⁻¹) V + I)⁻¹ Vᴴ diag(r⁻¹)` for `∀ l, 0 < r l`. -/
theorem paramUnnormRZF_eq_inv_mul {T : ℕ} {ιL : Type*} [Fintype ιL] [DecidableEq ιL]
    (V : Matrix ιL (Fin T) ℂ) {r : ιL → ℝ} (hr : ∀ l, 0 < r l) :
    paramUnnormRZF V r =
      (Vᴴ * Matrix.diagonal (fun l ↦ (((r l)⁻¹ : ℝ) : ℂ)) * V +
        (1 : Matrix (Fin T) (Fin T) ℂ))⁻¹ *
        Vᴴ * Matrix.diagonal (fun l ↦ (((r l)⁻¹ : ℝ) : ℂ)) := by
  have hs : ∀ l, Real.sqrt (r l)⁻¹ ≠ 0 := fun l ↦
    (Real.sqrt_pos.mpr (inv_pos.mpr (hr l))).ne'
  have hSq : (fun l : ιL ↦ (((Real.sqrt (r l)⁻¹) ^ 2 : ℝ) : ℂ)) =
      fun l ↦ (((r l)⁻¹ : ℝ) : ℂ) := by
    ext l
    rw [Real.sq_sqrt (inv_nonneg.mpr (hr l).le)]
  rw [paramUnnormRZF_eq_arzfMatrix_sqrt_inv V hr, arzfMatrix_eq_inv_mul V hs zero_lt_one, hSq]
  simp only [Complex.ofReal_one, one_smul]

/-- For `∀ l, 0 < r l` and any stream `l₀` whose row in `V` is nonzero, the diagonal entry
`(V * paramUnnormRZF V r) l₀ l₀` has strictly positive real part. -/
theorem mul_paramUnnormRZF_diag_re_pos {T : ℕ} {ιL : Type*} [Fintype ιL] [DecidableEq ιL]
    (V : Matrix ιL (Fin T) ℂ) {r : ιL → ℝ} (hr : ∀ l, 0 < r l) {l₀ : ιL}
    (hl₀ : (fun t ↦ V l₀ t) ≠ 0) :
    0 < ((V * paramUnnormRZF V r) l₀ l₀).re := by
  set B : Matrix (Fin T) (Fin T) ℂ :=
    Vᴴ * Matrix.diagonal (fun l ↦ (((r l)⁻¹ : ℝ) : ℂ)) * V + 1
  have hB_inv : B⁻¹.PosDef := (posDef_conjTranspose_mul_diagInv_mul_add_one V hr).inv
  set u : Fin T → ℂ := fun t ↦ Vᴴ t l₀
  have hu : u ≠ 0 := by
    intro hu0
    apply hl₀
    ext t
    have ht := congr_fun hu0 t
    simpa [u, Matrix.conjTranspose_apply] using congrArg star ht
  have hDot_pos : 0 < (star u ⬝ᵥ (B⁻¹ *ᵥ u)).re :=
    (RCLike.pos_iff.mp (hB_inv.dotProduct_mulVec_pos hu)).1
  have hB_eq : Vᴴ * Matrix.diagonal (fun l ↦ (((r l)⁻¹ : ℝ) : ℂ)) * V + 1 = B := rfl
  have hEntry : (V * paramUnnormRZF V r) l₀ l₀ =
      (((r l₀)⁻¹ : ℝ) : ℂ) * (star u ⬝ᵥ (B⁻¹ *ᵥ u)) := by
    rw [paramUnnormRZF_eq_inv_mul V hr, hB_eq]
    simp only [Matrix.mul_apply, Matrix.diagonal_apply, mul_ite, mul_zero, Finset.sum_ite_eq',
      Finset.mem_univ, ↓reduceIte, dotProduct, Matrix.mulVec_apply, Matrix.row_apply,
      Pi.star_apply, Matrix.conjTranspose_apply, star_star, u]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    ring
  rw [hEntry, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  exact mul_pos (inv_pos.mpr (hr l₀)) hDot_pos

/-- Under per-user reduced SVD `IsUserReducedSVD`, nonzero active singular values, positive
regularization parameters `∀ kl, 0 < r kl`, and positive power `0 < P`, every stream's received
signal vector `H k *ᵥ (fun t ↦ paramRZF (truncRightSing V hLR) r P t ⟨k, l⟩)` is nonzero. -/
theorem svd_channel_mulVec_paramRZF_ne_zero {K T : ℕ} [NeZero T] {R L : Fin K → ℕ}
    {H : ∀ k, Matrix (Fin (R k)) (Fin T) ℂ}
    {U : ∀ k, Matrix (Fin (R k)) (Fin (R k)) ℂ}
    {s : ∀ k, Fin (R k) → ℝ}
    {V : ∀ k, Matrix (Fin (R k)) (Fin T) ℂ}
    (hLR : ∀ k, L k ≤ R k)
    (hSVD : ∀ k, IsUserReducedSVD (H k) (U k) (s k) (V k))
    (hs : ∀ k (l : Fin (L k)), truncSingVals s hLR k l ≠ 0)
    {r : (Σ k, Fin (L k)) → ℝ} (hr : ∀ kl, 0 < r kl)
    {P : ℝ} (hP : 0 < P) (k : Fin K) (l : Fin (L k)) :
    H k *ᵥ (fun t ↦ paramRZF (truncRightSing V hLR) r P t ⟨k, l⟩) ≠ 0 := by
  set V₀ : Matrix (Σ j, Fin (L j)) (Fin T) ℂ := truncRightSing V hLR
  set kl : Σ j, Fin (L j) := ⟨k, l⟩
  set r₀ : Fin (R k) := Fin.castLE (hLR k) l
  have hRow_ne : (fun t ↦ V₀ kl t) ≠ 0 := by
    intro h0
    have hNorm := (hSVD k).row_normSq_eq_one r₀
    have hZero : ∑ t : Fin T, Complex.normSq (V k r₀ t) = 0 :=
      Finset.sum_eq_zero fun t _ ↦ by
        have ht : V k r₀ t = 0 := congr_fun h0 t
        simp [ht]
    linarith
  have hV₀_ne : V₀ ≠ 0 := fun h0 ↦ hRow_ne (funext fun t ↦ by simp [h0])
  have hW₀_ne : paramUnnormRZF V₀ r ≠ 0 := (paramUnnormRZF_ne_zero_iff V₀ hr).mpr hV₀_ne
  have hMax_pos : 0 < maxAntennaPowerSq (paramUnnormRZF V₀ r) :=
    (maxAntennaPowerSq_pos_iff _).mpr hW₀_ne
  have hPT_pos : 0 < P / (T : ℝ) := div_pos hP (Nat.cast_pos.mpr (NeZero.pos T))
  have hScale_ne : (perAntennaScale (paramUnnormRZF V₀ r) P : ℂ) ≠ 0 := by
    rw [perAntennaScale_def, Complex.ofReal_ne_zero]
    exact div_ne_zero (Real.sqrt_pos.mpr hPT_pos).ne' (Real.sqrt_pos.mpr hMax_pos).ne'
  have hDiag_ne : (V₀ * paramUnnormRZF V₀ r) kl kl ≠ 0 := fun h0 ↦ by
    have hPos := mul_paramUnnormRZF_diag_re_pos V₀ hr hRow_ne
    rw [h0, Complex.zero_re] at hPos
    exact lt_irrefl 0 hPos
  have hSVD_k := (isUserReducedSVD_iff (H k) (U k) (s k) (V k)).mp (hSVD k)
  have hUH : U k * H k = Matrix.diagonal (fun i ↦ (s k i : ℂ)) * V k := by
    rw [hSVD_k.2.2.2.2, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
      mul_conjTranspose_eq_one hSVD_k.1, Matrix.one_mul]
  intro hCol0
  have hProj : ((U k * H k) *ᵥ fun t ↦ paramRZF V₀ r P t kl) r₀ = 0 := by
    rw [← Matrix.mulVec_mulVec, hCol0, Matrix.mulVec_zero, Pi.zero_apply]
  have hEval : ((U k * H k) *ᵥ fun t ↦ paramRZF V₀ r P t kl) r₀ =
      (truncSingVals s hLR k l : ℂ) * (perAntennaScale (paramUnnormRZF V₀ r) P : ℂ) *
        (V₀ * paramUnnormRZF V₀ r) kl kl := by
    rw [hUH]
    simp only [Matrix.mulVec_apply, dotProduct, Matrix.row_apply, Matrix.mul_apply,
      Matrix.diagonal_apply, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte,
      paramRZF_apply, truncSingVals_apply, truncRightSing_apply, V₀, kl, r₀]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    ring
  rw [hEval] at hProj
  have hs_ne : (truncSingVals s hLR k l : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hs k l)
  exact mul_ne_zero (mul_ne_zero hs_ne hScale_ne) hDiag_ne hProj

end ParametricRZF

/-! ### Stochastic MMSE Optimality (Section 2.1.4, Lemma 2.4) -/

section StochasticMMSE

open MeasureTheory TauCeti.Probability

private def userProjMatrix {K : ℕ} (N : Fin K → ℕ) (k : Fin K) :
    Matrix (Fin (N k)) (Σ j : Fin K, Fin (N j)) ℂ :=
  Matrix.of fun i jl ↦ if (⟨k, i⟩ : Σ j : Fin K, Fin (N j)) = jl then 1 else 0

private lemma userProjMatrix_mulVec {K : ℕ} (N : Fin K → ℕ) (k : Fin K)
    (z : (Σ j : Fin K, Fin (N j)) → ℂ) :
    userProjMatrix N k *ᵥ z = fun i ↦ z ⟨k, i⟩ := by
  ext i
  rw [Matrix.mulVec_apply, dotProduct,
    Fintype.sum_eq_single (⟨k, i⟩ : Σ j : Fin K, Fin (N j))
      (fun jl hjl ↦ by simp [userProjMatrix, hjl.symm])]
  simp [userProjMatrix]

private lemma userProjMatrix_mul_smul_one_mul_conjTranspose {K : ℕ} (N : Fin K → ℕ) (k : Fin K)
    (c : ℂ) :
    userProjMatrix N k * (c • (1 : Matrix (Σ j, Fin (N j)) (Σ j, Fin (N j)) ℂ)) *
        (userProjMatrix N k)ᴴ =
      c • (1 : Matrix (Fin (N k)) (Fin (N k)) ℂ) := by
  rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one]
  congr 1
  ext i₁ i₂
  rw [Matrix.mul_apply,
    Fintype.sum_eq_single (⟨k, i₁⟩ : Σ j : Fin K, Fin (N j))
      (fun jl hjl ↦ by simp [userProjMatrix, hjl.symm])]
  by_cases h : i₁ = i₂
  · subst h
    simp [userProjMatrix]
  · simp [userProjMatrix, h, Ne.symm h]

private lemma map_prod_proj_properComplexGaussianMeasure
    {K : ℕ} (L R : Fin K → ℕ) (σ : ℝ) (k : Fin K) :
    Measure.map
        (Prod.map (fun (x : (Σ j, Fin (L j)) → ℂ) (l : Fin (L k)) ↦ x ⟨k, l⟩)
          (fun (n : (Σ j, Fin (R j)) → ℂ) (r : Fin (R k)) ↦ n ⟨k, r⟩))
        ((properComplexGaussianMeasure (0 : (Σ j, Fin (L j)) → ℂ) 1).prod
          (properComplexGaussianMeasure (0 : (Σ j, Fin (R j)) → ℂ)
            (((σ ^ 2 : ℝ) : ℂ) • 1))) =
      (properComplexGaussianMeasure (0 : Fin (L k) → ℂ) 1).prod
        (properComplexGaussianMeasure (0 : Fin (R k) → ℂ) (((σ ^ 2 : ℝ) : ℂ) • 1)) := by
  set πx : ((Σ j, Fin (L j)) → ℂ) → Fin (L k) → ℂ := fun x l ↦ x ⟨k, l⟩
  set πn : ((Σ j, Fin (R j)) → ℂ) → Fin (R k) → ℂ := fun n r ↦ n ⟨k, r⟩
  have hπx : Measurable πx := by fun_prop
  have hπn : Measurable πn := by fun_prop
  have hMapX : (properComplexGaussianMeasure (0 : (Σ j, Fin (L j)) → ℂ) 1).map πx =
      properComplexGaussianMeasure (0 : Fin (L k) → ℂ) 1 := by
    have hπx_eq : (fun x ↦ userProjMatrix L k *ᵥ x + 0) = πx := by
      ext x l
      rw [Pi.add_apply, Pi.zero_apply, add_zero, userProjMatrix_mulVec]
    have hAff := map_affine_properComplexGaussianMeasure
      (0 : (Σ j, Fin (L j)) → ℂ) Matrix.PosSemidef.one (userProjMatrix L k) 0
    have hCov := userProjMatrix_mul_smul_one_mul_conjTranspose L k (1 : ℂ)
    simp only [one_smul] at hCov
    rwa [hπx_eq, Matrix.mulVec_zero, add_zero, hCov] at hAff
  have hMapN :
      (properComplexGaussianMeasure (0 : (Σ j, Fin (R j)) → ℂ)
          (((σ ^ 2 : ℝ) : ℂ) • 1)).map πn =
        properComplexGaussianMeasure (0 : Fin (R k) → ℂ) (((σ ^ 2 : ℝ) : ℂ) • 1) := by
    set C₂ : Matrix (Σ j, Fin (R j)) (Σ j, Fin (R j)) ℂ := ((σ ^ 2 : ℝ) : ℂ) • 1
    have hC₂_eq : C₂ = (σ ^ 2 : ℝ) • (1 : Matrix (Σ j, Fin (R j)) (Σ j, Fin (R j)) ℂ) := by
      ext i j
      simp [C₂, Complex.real_smul]
    have hC₂ : C₂.PosSemidef := by
      rw [hC₂_eq]
      exact Matrix.PosSemidef.one.smul (sq_nonneg σ)
    have hπn_eq : (fun n ↦ userProjMatrix R k *ᵥ n + 0) = πn := by
      ext n r
      rw [Pi.add_apply, Pi.zero_apply, add_zero, userProjMatrix_mulVec]
    have hAff := map_affine_properComplexGaussianMeasure
      (0 : (Σ j, Fin (R j)) → ℂ) hC₂ (userProjMatrix R k) 0
    have hCov := userProjMatrix_mul_smul_one_mul_conjTranspose R k ((σ ^ 2 : ℝ) : ℂ)
    rwa [hπn_eq, Matrix.mulVec_zero, add_zero, hCov] at hAff
  rw [← hMapX, ← hMapN]
  exact (Measure.map_prod_map _ _ hπx hπn).symm

private lemma userMimoOutput_eq_of_no_interference
    {K T : ℕ} {R L : Fin K → ℕ}
    (GBlk : ∀ j : Fin K, Matrix (Fin (L j)) (Fin (R j)) ℂ)
    (HBlk : ∀ j : Fin K, Matrix (Fin (R j)) (Fin T) ℂ)
    (WBlk : ∀ j : Fin K, Matrix (Fin T) (Fin (L j)) ℂ)
    (k : Fin K) (hIUI : ∀ j : Fin K, j ≠ k → HBlk k * WBlk j = 0)
    (x : (Σ j : Fin K, Fin (L j)) → ℂ) (n : (Σ j : Fin K, Fin (R j)) → ℂ) (l : Fin (L k)) :
    mimoOutput (Matrix.blockDiagonal' GBlk) (rowStackChannel HBlk)
        (colStackPrecoder WBlk) x n ⟨k, l⟩ =
      mimoOutput (GBlk k) (HBlk k) (WBlk k) (fun l' ↦ x ⟨k, l'⟩) (fun r ↦ n ⟨k, r⟩) l := by
  rw [mimoOutput_block_apply]
  have hInterf : HBlk k *ᵥ (∑ j : Fin K with j ≠ k, WBlk j *ᵥ fun l' ↦ x ⟨j, l'⟩) = 0 := by
    rw [Matrix.mulVec_sum]
    refine Finset.sum_eq_zero fun j hj ↦ ?_
    rw [Matrix.mulVec_mulVec, hIUI j (Finset.mem_filter.mp hj).2, Matrix.zero_mulVec]
  rw [hInterf, add_zero, mimoOutput_apply]

/-- Under zero inter-user interference at user `k` (`∀ j ≠ k, HBlk k * WBlk j = 0`), the
expected squared output error `𝔼[‖r_k - x_k‖²]` for independent standard proper complex Gaussian
symbols `x ~ 𝒞𝒩(0, I)` and receiver noise `n ~ 𝒞𝒩(0, σ² I)` equals the per-user deterministic
MSE objective `mseObjective (GBlk k) (HBlk k) (WBlk k) σ`. -/
theorem integral_userMimoOutput_sub_sq_eq_mseObjective
    {K T : ℕ} {R L : Fin K → ℕ}
    (GBlk : ∀ j : Fin K, Matrix (Fin (L j)) (Fin (R j)) ℂ)
    (HBlk : ∀ j : Fin K, Matrix (Fin (R j)) (Fin T) ℂ)
    (WBlk : ∀ j : Fin K, Matrix (Fin T) (Fin (L j)) ℂ)
    (σ : ℝ) (k : Fin K) (hIUI : ∀ j : Fin K, j ≠ k → HBlk k * WBlk j = 0) :
    (∫ p : ((Σ j, Fin (L j)) → ℂ) × ((Σ j, Fin (R j)) → ℂ),
        ∑ l : Fin (L k), Complex.normSq
          (mimoOutput (Matrix.blockDiagonal' GBlk) (rowStackChannel HBlk)
            (colStackPrecoder WBlk) p.1 p.2 ⟨k, l⟩ - p.1 ⟨k, l⟩)
        ∂((properComplexGaussianMeasure (0 : (Σ j, Fin (L j)) → ℂ) 1).prod
          (properComplexGaussianMeasure (0 : (Σ j, Fin (R j)) → ℂ)
            (((σ ^ 2 : ℝ) : ℂ) • 1)))) =
      mseObjective (GBlk k) (HBlk k) (WBlk k) σ := by
  let πx : ((Σ j, Fin (L j)) → ℂ) → Fin (L k) → ℂ := fun x l ↦ x ⟨k, l⟩
  let πn : ((Σ j, Fin (R j)) → ℂ) → Fin (R k) → ℂ := fun n r ↦ n ⟨k, r⟩
  let f : (Fin (L k) → ℂ) × (Fin (R k) → ℂ) → ℝ := fun q ↦
    ∑ l : Fin (L k), Complex.normSq (mimoOutput (GBlk k) (HBlk k) (WBlk k) q.1 q.2 l - q.1 l)
  have hf_cont : Continuous f := by
    refine continuous_finsetSum _ fun l _ ↦ Complex.continuous_normSq.comp ?_
    simp only [mimoOutput_apply, Matrix.mulVec_apply, dotProduct, Matrix.row_apply, Pi.add_apply]
    fun_prop
  have hπ_meas : Measurable (Prod.map πx πn) := by fun_prop
  have hPull : ∀ p : ((Σ j, Fin (L j)) → ℂ) × ((Σ j, Fin (R j)) → ℂ),
      (∑ l : Fin (L k), Complex.normSq
        (mimoOutput (Matrix.blockDiagonal' GBlk) (rowStackChannel HBlk)
          (colStackPrecoder WBlk) p.1 p.2 ⟨k, l⟩ - p.1 ⟨k, l⟩)) =
        f (Prod.map πx πn p) := fun p ↦
    Finset.sum_congr rfl fun l _ ↦ by
      rw [userMimoOutput_eq_of_no_interference GBlk HBlk WBlk k hIUI p.1 p.2 l]
      rfl
  simp_rw [hPull]
  rw [← integral_map_of_stronglyMeasurable hπ_meas hf_cont.stronglyMeasurable,
    map_prod_proj_properComplexGaussianMeasure]
  exact integral_mimoOutput_sub_sq_eq_mseObjective (GBlk k) (HBlk k) (WBlk k) σ

/-- Stochastic MMSE optimality under zero inter-user interference at user `k`: for `σ ≠ 0` and
`∀ j ≠ k, HBlk k * extractUserPrecoder W j = 0`, `mmseDetector HBlk W σ` minimizes the expected
per-user squared error `𝔼[‖r_k - x_k‖²]` over all block-diagonal detectors
`Matrix.blockDiagonal' GBlk`. -/
theorem stochastic_mse_mmseDetector_le_of_no_interference
    {K T : ℕ} {R L : Fin K → ℕ}
    (HBlk : ∀ j : Fin K, Matrix (Fin (R j)) (Fin T) ℂ)
    (W : Matrix (Fin T) (Σ j : Fin K, Fin (L j)) ℂ)
    (GBlk : ∀ j : Fin K, Matrix (Fin (L j)) (Fin (R j)) ℂ)
    {σ : ℝ} (hσ : σ ≠ 0) (k : Fin K)
    (hIUI : ∀ j : Fin K, j ≠ k → HBlk k * extractUserPrecoder W j = 0) :
    (∫ p : ((Σ j, Fin (L j)) → ℂ) × ((Σ j, Fin (R j)) → ℂ),
        ∑ l : Fin (L k), Complex.normSq
          (mimoOutput (mmseDetector HBlk W σ) (rowStackChannel HBlk) W p.1 p.2 ⟨k, l⟩ -
            p.1 ⟨k, l⟩)
        ∂((properComplexGaussianMeasure (0 : (Σ j, Fin (L j)) → ℂ) 1).prod
          (properComplexGaussianMeasure (0 : (Σ j, Fin (R j)) → ℂ)
            (((σ ^ 2 : ℝ) : ℂ) • 1)))) ≤
      (∫ p : ((Σ j, Fin (L j)) → ℂ) × ((Σ j, Fin (R j)) → ℂ),
        ∑ l : Fin (L k), Complex.normSq
          (mimoOutput (Matrix.blockDiagonal' GBlk) (rowStackChannel HBlk) W p.1 p.2 ⟨k, l⟩ -
            p.1 ⟨k, l⟩)
        ∂((properComplexGaussianMeasure (0 : (Σ j, Fin (L j)) → ℂ) 1).prod
          (properComplexGaussianMeasure (0 : (Σ j, Fin (R j)) → ℂ)
            (((σ ^ 2 : ℝ) : ℂ) • 1)))) := by
  have hW : W = colStackPrecoder (extractUserPrecoder W) :=
    (colStackPrecoder_extractUserPrecoder W).symm
  have hLHS :
      (∫ p : ((Σ j, Fin (L j)) → ℂ) × ((Σ j, Fin (R j)) → ℂ),
          ∑ l : Fin (L k), Complex.normSq
            (mimoOutput (mmseDetector HBlk W σ) (rowStackChannel HBlk) W p.1 p.2 ⟨k, l⟩ -
              p.1 ⟨k, l⟩)
          ∂((properComplexGaussianMeasure (0 : (Σ j, Fin (L j)) → ℂ) 1).prod
            (properComplexGaussianMeasure (0 : (Σ j, Fin (R j)) → ℂ)
              (((σ ^ 2 : ℝ) : ℂ) • 1)))) =
        mseObjective (userMMSEDetector (HBlk k) (extractUserPrecoder W k) σ)
          (HBlk k) (extractUserPrecoder W k) σ := by
    rw [mmseDetector_def]
    conv_lhs =>
      arg 2; ext p; arg 2; ext l
      rw [hW]
    exact integral_userMimoOutput_sub_sq_eq_mseObjective
      (fun j ↦ userMMSEDetector (HBlk j) (extractUserPrecoder W j) σ)
      HBlk (extractUserPrecoder W) σ k hIUI
  have hRHS :
      (∫ p : ((Σ j, Fin (L j)) → ℂ) × ((Σ j, Fin (R j)) → ℂ),
          ∑ l : Fin (L k), Complex.normSq
            (mimoOutput (Matrix.blockDiagonal' GBlk) (rowStackChannel HBlk) W p.1 p.2 ⟨k, l⟩ -
              p.1 ⟨k, l⟩)
          ∂((properComplexGaussianMeasure (0 : (Σ j, Fin (L j)) → ℂ) 1).prod
            (properComplexGaussianMeasure (0 : (Σ j, Fin (R j)) → ℂ)
              (((σ ^ 2 : ℝ) : ℂ) • 1)))) =
        mseObjective (GBlk k) (HBlk k) (extractUserPrecoder W k) σ := by
    conv_lhs =>
      arg 2; ext p; arg 2; ext l
      rw [hW]
    exact integral_userMimoOutput_sub_sq_eq_mseObjective GBlk HBlk (extractUserPrecoder W) σ k hIUI
  rw [hLHS, hRHS]
  exact mseObjective_userMMSEDetector_le (GBlk k) (HBlk k) (extractUserPrecoder W k) hσ

/-- Stochastic MMSE optimality under right-pseudoinverse precoding `W = H⁺ = Hᴴ (H Hᴴ)⁻¹`: when
`H * Hᴴ` is invertible and `σ ≠ 0`, `W := zfMatrix H` cancels all inter-user interference
(`HBlk k * extractUserPrecoder W j = 0` for `j ≠ k`) and `mmseDetector HBlk W σ` minimizes
the expected per-user squared error `𝔼[‖r_k - x_k‖²]` for every user `k` over all block-diagonal
detectors `Matrix.blockDiagonal' GBlk`. -/
theorem stochastic_mse_mmseDetector_le_pinv
    {K T : ℕ} {R : Fin K → ℕ}
    (HBlk : ∀ j : Fin K, Matrix (Fin (R j)) (Fin T) ℂ)
    (hH : IsUnit (rowStackChannel HBlk * (rowStackChannel HBlk)ᴴ))
    {σ : ℝ} (hσ : σ ≠ 0) :
    let W : Matrix (Fin T) (Σ j : Fin K, Fin (R j)) ℂ := zfMatrix (rowStackChannel HBlk)
    (∀ k j : Fin K, j ≠ k → HBlk k * extractUserPrecoder W j = 0) ∧
      ∀ (k : Fin K) (GBlk : ∀ j : Fin K, Matrix (Fin (R j)) (Fin (R j)) ℂ),
        (∫ p : ((Σ j, Fin (R j)) → ℂ) × ((Σ j, Fin (R j)) → ℂ),
            ∑ r : Fin (R k), Complex.normSq
              (mimoOutput (mmseDetector HBlk W σ) (rowStackChannel HBlk) W p.1 p.2 ⟨k, r⟩ -
                p.1 ⟨k, r⟩)
            ∂((properComplexGaussianMeasure (0 : (Σ j, Fin (R j)) → ℂ) 1).prod
              (properComplexGaussianMeasure (0 : (Σ j, Fin (R j)) → ℂ)
                (((σ ^ 2 : ℝ) : ℂ) • 1)))) ≤
          (∫ p : ((Σ j, Fin (R j)) → ℂ) × ((Σ j, Fin (R j)) → ℂ),
            ∑ r : Fin (R k), Complex.normSq
              (mimoOutput (Matrix.blockDiagonal' GBlk) (rowStackChannel HBlk) W p.1 p.2 ⟨k, r⟩ -
                p.1 ⟨k, r⟩)
            ∂((properComplexGaussianMeasure (0 : (Σ j, Fin (R j)) → ℂ) 1).prod
              (properComplexGaussianMeasure (0 : (Σ j, Fin (R j)) → ℂ)
                (((σ ^ 2 : ℝ) : ℂ) • 1)))) := by
  intro W
  have hHW : rowStackChannel HBlk * W = 1 := mul_zfMatrix_eq_one hH
  have hIUI : ∀ k j : Fin K, j ≠ k → HBlk k * extractUserPrecoder W j = 0 := by
    intro k j hjk
    ext r₁ r₂
    have hEntry : (rowStackChannel HBlk * W) ⟨k, r₁⟩ ⟨j, r₂⟩ = 0 := by
      rw [hHW, Matrix.one_apply_ne (fun h ↦ hjk (Sigma.mk.inj_iff.mp h).1.symm)]
    simpa [Matrix.mul_apply] using hEntry
  exact ⟨hIUI, fun k GBlk ↦
    stochastic_mse_mmseDetector_le_of_no_interference HBlk W GBlk hσ k (hIUI k)⟩

end StochasticMMSE

end Papers.arxiv_2107_00853

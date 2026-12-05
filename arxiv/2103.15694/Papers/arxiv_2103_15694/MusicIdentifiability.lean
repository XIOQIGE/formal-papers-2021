module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Musa Furkan Keskin, Henk Wymeersch, Visa
   Koivunen, "MIMO-OFDM Joint Radar-Communications: Is ICI Friend or Foe?", arXiv:2103.15694
   (v1), https://arxiv.org/abs/2103.15694. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2103_15694.SpatialCovariance
public import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.LinearAlgebra.Vandermonde
import TauCeti.Analysis.Matrix.Eigenvalues.Basic

/-!
# MUSIC Subspace Decomposition and Angle Identifiability

Formalization of the MIMO-OFDM MUSIC subspace decomposition and angular identifiability results
from `arXiv:2103.15694v1` Section III-A (Eq. (19)): positive semidefiniteness and rank of the
signal covariance matrix `R_sig`, positive definiteness of `R_model`, Vandermonde linear
independence of ULA steering vectors, Weyl noise-floor eigenvalue characterization, exact MUSIC
null-space identifiability (`musicDenominator_eq_zero_iff`), target nulling, off-target spectrum
positivity under half-wavelength spacing, and a joint non-vacuity witness with Lemma 1.

## Main declarations

- `Papers.arxiv_2103_15694.posSemidef_modelSignalCovMatrix`,
  `isHermitian_modelSignalCovMatrix`, `posSemidef_modelSpatialCovMatrix`,
  `isHermitian_modelSpatialCovMatrix`, `posDef_modelSpatialCovMatrix`: spectral positivity of
  `R_sig` and `R_model`.
- `Papers.arxiv_2103_15694.musicNoiseEigvecs`, `musicNoiseSubspaceProj`,
  `musicDenominator`, `musicSpectrum`: MUSIC noise subspace and spatial pseudospectrum (Eq. (19)).
- `Papers.arxiv_2103_15694.linearIndependent_ulaSteering_star`,
  `linearIndependent_ulaSteering_star_halfWavelength`, `rank_modelSignalCovMatrix`,
  `eigenvalues₀_modelSpatialCovMatrix_eq`, `eigenvalues₀_modelSpatialCovMatrix_spec`:
  Vandermonde steering independence and eigenvalue separation around `N M σ²`.
- `Papers.arxiv_2103_15694.musicDenominator_eq_zero_iff`, `musicDenominator_eq_zero_of_target`,
  `musicSpectrum_pos_of_nonTarget_halfWavelength`, `musicIdentifiability_nonempty_witness`:
  exact MUSIC identifiability and joint non-vacuity witness.

## Source correspondence

- `arXiv:2103.15694v1`, Section III-A (`\label{eq_spatial_spectrum}`, Eq. (19), `K < N_R` array
  identifiability and half-wavelength ULA aperture).

## Formalization Notes

None in the MUSIC subspace and angular identifiability results formalized in this module.
-/

public section

namespace Papers.arxiv_2103_15694

open Matrix Complex Real
open scoped Matrix MatrixOrder ComplexOrder Matrix.Norms.Elementwise

private lemma star_mul_self_complex (z : ℂ) : star z * z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
  change (starRingEnd ℂ) z * z = _
  rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]

/-! ### Positive Definiteness and Factor Structure of `R_model` -/

private noncomputable def modelSignalWeight {N_T K : ℕ} (N M : ℕ)
    (wavelength spacing σ_x : ℝ) (f_T : Fin N_T → ℂ) (α : Fin K → ℂ) (θ : Fin K → ℝ)
    (k : Fin K) : ℝ :=
  Real.sqrt ((N : ℝ) * (M : ℝ) * σ_x ^ 2 * targetSpatialPower wavelength spacing f_T (α k) (θ k))

private noncomputable def modelSignalFactor {N_T K : ℕ} (N M N_R : ℕ)
    (wavelength spacing σ_x : ℝ) (f_T : Fin N_T → ℂ) (α : Fin K → ℂ) (θ : Fin K → ℝ) :
    Matrix (Fin N_R) (Fin K) ℂ :=
  fun i k ↦ (modelSignalWeight N M wavelength spacing σ_x f_T α θ k : ℂ) *
    star (ulaSteering N_R wavelength spacing (θ k) i)

private lemma modelSignalCovMatrix_eq_factor_mul_conjTranspose {N_T K : ℕ} (N M N_R : ℕ)
    (wavelength spacing σ_x : ℝ) (f_T : Fin N_T → ℂ) (α : Fin K → ℂ) (θ : Fin K → ℝ) :
    modelSignalCovMatrix N M N_R wavelength spacing σ_x f_T α θ =
      modelSignalFactor N M N_R wavelength spacing σ_x f_T α θ *
        (modelSignalFactor N M N_R wavelength spacing σ_x f_T α θ)ᴴ := by
  ext i j
  simp only [modelSignalCovMatrix_def, modelSignalFactor, Matrix.smul_apply, Matrix.sum_apply,
    smul_eq_mul, unconjOuterProd_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, star_mul,
    star_star, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hconj : star (modelSignalWeight N M wavelength spacing σ_x f_T α θ k : ℂ) =
      (modelSignalWeight N M wavelength spacing σ_x f_T α θ k : ℂ) :=
    Complex.conj_ofReal _
  have hsq : (modelSignalWeight N M wavelength spacing σ_x f_T α θ k : ℂ) *
      (modelSignalWeight N M wavelength spacing σ_x f_T α θ k : ℂ) =
      ((N : ℂ) * (M : ℂ) * (σ_x ^ 2 : ℂ)) *
        (targetSpatialPower wavelength spacing f_T (α k) (θ k) : ℂ) := by
    have hnn : 0 ≤ (N : ℝ) * (M : ℝ) * σ_x ^ 2 *
        targetSpatialPower wavelength spacing f_T (α k) (θ k) :=
      mul_nonneg (by positivity) (targetSpatialPower_nonneg _ _ _ _ _)
    rw [← Complex.ofReal_mul, modelSignalWeight, Real.mul_self_sqrt hnn]; push_cast; ring
  rw [hconj]
  calc ((N : ℂ) * (M : ℂ) * (σ_x ^ 2 : ℂ)) *
        ((targetSpatialPower wavelength spacing f_T (α k) (θ k) : ℂ) *
          (star (ulaSteering N_R wavelength spacing (θ k) i) *
            ulaSteering N_R wavelength spacing (θ k) j))
      = (((N : ℂ) * (M : ℂ) * (σ_x ^ 2 : ℂ)) *
          (targetSpatialPower wavelength spacing f_T (α k) (θ k) : ℂ)) *
          (star (ulaSteering N_R wavelength spacing (θ k) i) *
            ulaSteering N_R wavelength spacing (θ k) j) := by ring
    _ = _ := by rw [← hsq]; ring

theorem posSemidef_modelSignalCovMatrix {N_T K : ℕ} (N M N_R : ℕ)
    (wavelength spacing σ_x : ℝ) (f_T : Fin N_T → ℂ) (α : Fin K → ℂ) (θ : Fin K → ℝ) :
    (modelSignalCovMatrix N M N_R wavelength spacing σ_x f_T α θ).PosSemidef := by
  rw [modelSignalCovMatrix_eq_factor_mul_conjTranspose]
  exact Matrix.posSemidef_self_mul_conjTranspose _

theorem isHermitian_modelSignalCovMatrix {N_T K : ℕ} (N M N_R : ℕ)
    (wavelength spacing σ_x : ℝ) (f_T : Fin N_T → ℂ) (α : Fin K → ℂ) (θ : Fin K → ℝ) :
    (modelSignalCovMatrix N M N_R wavelength spacing σ_x f_T α θ).IsHermitian :=
  (posSemidef_modelSignalCovMatrix N M N_R wavelength spacing σ_x f_T α θ).isHermitian

theorem posSemidef_modelSpatialCovMatrix {N_T K : ℕ} (N M N_R : ℕ)
    (wavelength spacing σ_x σ : ℝ) (f_T : Fin N_T → ℂ) (α : Fin K → ℂ) (θ : Fin K → ℝ) :
    (modelSpatialCovMatrix N M N_R wavelength spacing σ_x σ f_T α θ).PosSemidef := by
  rw [modelSpatialCovMatrix_def]
  have hnn : (0 : ℂ) ≤ (((N : ℝ) * (M : ℝ) * σ ^ 2 : ℝ) : ℂ) :=
    zero_le_real.mpr (by positivity)
  simpa [Complex.ofReal_mul, Complex.ofReal_natCast, Complex.ofReal_pow] using
    (posSemidef_modelSignalCovMatrix N M N_R wavelength spacing σ_x f_T α θ).add
      (Matrix.PosSemidef.one.smul hnn)

theorem isHermitian_modelSpatialCovMatrix {N_T K : ℕ} (N M N_R : ℕ)
    (wavelength spacing σ_x σ : ℝ) (f_T : Fin N_T → ℂ) (α : Fin K → ℂ) (θ : Fin K → ℝ) :
    (modelSpatialCovMatrix N M N_R wavelength spacing σ_x σ f_T α θ).IsHermitian :=
  (posSemidef_modelSpatialCovMatrix N M N_R wavelength spacing σ_x σ f_T α θ).isHermitian

theorem posDef_modelSpatialCovMatrix {N_T K N M : ℕ} (N_R : ℕ) (wavelength spacing σ_x : ℝ)
    {σ : ℝ} (hN : 0 < N) (hM : 0 < M) (hσ : σ ≠ 0) (f_T : Fin N_T → ℂ) (α : Fin K → ℂ)
    (θ : Fin K → ℝ) :
    (modelSpatialCovMatrix N M N_R wavelength spacing σ_x σ f_T α θ).PosDef := by
  rw [modelSpatialCovMatrix_def]
  have hpos : (0 : ℂ) < (((N : ℝ) * (M : ℝ) * σ ^ 2 : ℝ) : ℂ) := by
    exact_mod_cast (mul_pos (mul_pos (Nat.cast_pos.mpr hN) (Nat.cast_pos.mpr hM))
      (sq_pos_of_ne_zero hσ) : (0 : ℝ) < (N : ℝ) * (M : ℝ) * σ ^ 2)
  simpa [Complex.ofReal_mul, Complex.ofReal_natCast, Complex.ofReal_pow] using
    (Matrix.PosDef.one.smul hpos).posSemidef_add
      (posSemidef_modelSignalCovMatrix N M N_R wavelength spacing σ_x f_T α θ)

/-! ### MUSIC Noise Subspace, Spectrum, and Spectral Identifiability (Eq. (19)) -/

/-- Noise-subspace eigenvector matrix `U_n ∈ ℂ^{N_R × (N_R - K)}` built from the trailing
`N_R - K` columns of `hR.eigenvectorUnitary` under the antitone eigenvalue ordering. -/
noncomputable def musicNoiseEigvecs {N_R : ℕ} {R : Matrix (Fin N_R) (Fin N_R) ℂ}
    (hR : R.IsHermitian) (K : ℕ) : Matrix (Fin N_R) (Fin (N_R - K)) ℂ :=
  fun (i : Fin N_R) (j : Fin (N_R - K)) ↦
    (hR.eigenvectorUnitary : Matrix (Fin N_R) (Fin N_R) ℂ) i
      (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin N_R)))
        ⟨K + (j : ℕ), by have := j.isLt; rw [Fintype.card_fin]; omega⟩)

lemma musicNoiseEigvecs_def {N_R : ℕ} {R : Matrix (Fin N_R) (Fin N_R) ℂ}
    (hR : R.IsHermitian) (K : ℕ) :
    musicNoiseEigvecs hR K = fun (i : Fin N_R) (j : Fin (N_R - K)) ↦
      (hR.eigenvectorUnitary : Matrix (Fin N_R) (Fin N_R) ℂ) i
        (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin N_R)))
          ⟨K + (j : ℕ), by have := j.isLt; rw [Fintype.card_fin]; omega⟩) := by rfl

/-- Orthogonal noise-subspace projector `U_n U_nᴴ ∈ ℂ^{N_R × N_R}`. -/
noncomputable def musicNoiseSubspaceProj {N_R : ℕ} {R : Matrix (Fin N_R) (Fin N_R) ℂ}
    (hR : R.IsHermitian) (K : ℕ) : Matrix (Fin N_R) (Fin N_R) ℂ :=
  musicNoiseEigvecs hR K * (musicNoiseEigvecs hR K)ᴴ

lemma musicNoiseSubspaceProj_def {N_R : ℕ} {R : Matrix (Fin N_R) (Fin N_R) ℂ}
    (hR : R.IsHermitian) (K : ℕ) :
    musicNoiseSubspaceProj hR K = musicNoiseEigvecs hR K * (musicNoiseEigvecs hR K)ᴴ := by rfl

/-- MUSIC null-spectrum denominator `a_R^T(θ) U_n U_nᴴ a_R^*(θ)`. -/
noncomputable def musicDenominator {N_R : ℕ} (wavelength spacing : ℝ)
    {R : Matrix (Fin N_R) (Fin N_R) ℂ} (hR : R.IsHermitian) (K : ℕ) (θ : ℝ) : ℝ :=
  RCLike.re (ulaSteering N_R wavelength spacing θ ⬝ᵥ
    (musicNoiseSubspaceProj hR K).mulVec (star (ulaSteering N_R wavelength spacing θ)))

lemma musicDenominator_def {N_R : ℕ} (wavelength spacing : ℝ)
    {R : Matrix (Fin N_R) (Fin N_R) ℂ} (hR : R.IsHermitian) (K : ℕ) (θ : ℝ) :
    musicDenominator wavelength spacing hR K θ = RCLike.re
      (ulaSteering N_R wavelength spacing θ ⬝ᵥ
        (musicNoiseSubspaceProj hR K).mulVec
          (star (ulaSteering N_R wavelength spacing θ))) := by rfl

/-- Eq. (19): MUSIC spatial spectrum `f(θ) = 1 / (a_R^T(θ) U_n U_nᴴ a_R^*(θ))`. -/
noncomputable def musicSpectrum {N_R : ℕ} (wavelength spacing : ℝ)
    {R : Matrix (Fin N_R) (Fin N_R) ℂ} (hR : R.IsHermitian) (K : ℕ) (θ : ℝ) : ℝ :=
  1 / musicDenominator wavelength spacing hR K θ

lemma musicSpectrum_def {N_R : ℕ} (wavelength spacing : ℝ)
    {R : Matrix (Fin N_R) (Fin N_R) ℂ} (hR : R.IsHermitian) (K : ℕ) (θ : ℝ) :
    musicSpectrum wavelength spacing hR K θ =
      1 / musicDenominator wavelength spacing hR K θ := by rfl

lemma musicDenominator_nonneg {N_R : ℕ} (wavelength spacing : ℝ)
    {R : Matrix (Fin N_R) (Fin N_R) ℂ} (hR : R.IsHermitian) (K : ℕ) (θ : ℝ) :
    0 ≤ musicDenominator wavelength spacing hR K θ := by
  rw [musicDenominator_def, musicNoiseSubspaceProj_def]
  simpa [star_star] using
    (Matrix.posSemidef_self_mul_conjTranspose (musicNoiseEigvecs hR K)).re_dotProduct_nonneg
      (star (ulaSteering N_R wavelength spacing θ))

/-- Vandermonde linear independence of conjugate ULA steering vectors `a_R^*(θ_k)` when
`K ≤ N_R` and the inter-element phase factors `exp(j 2π (d/λ) sin θ_k)` are pairwise distinct. -/
theorem linearIndependent_ulaSteering_star {N_R K : ℕ} (hK : K ≤ N_R) (wavelength spacing : ℝ)
    {θ : Fin K → ℝ}
    (hinj : Function.Injective fun k : Fin K ↦
      Complex.exp (Complex.I * ((2 * Real.pi / wavelength * spacing * Real.sin (θ k) : ℝ) : ℂ))) :
    LinearIndependent ℂ (fun k : Fin K ↦ star (ulaSteering N_R wavelength spacing (θ k))) := by
  let z : Fin K → ℂ := fun k ↦
    Complex.exp (-Complex.I * ((2 * Real.pi / wavelength * spacing * Real.sin (θ k) : ℝ) : ℂ))
  have hz_inj : Function.Injective z := fun k₁ k₂ h ↦ hinj <| by
    have hs := congr_arg star h; dsimp only [z] at hs
    change (starRingEnd ℂ) _ = (starRingEnd ℂ) _ at hs
    rw [← Complex.exp_conj, ← Complex.exp_conj] at hs
    simpa only [map_mul, map_neg, Complex.conj_I, neg_neg, Complex.conj_ofReal] using hs
  have hvan : ((Matrix.vandermonde z)ᵀ).det ≠ 0 := by
    rw [Matrix.det_transpose]; exact Matrix.det_vandermonde_ne_zero_iff.mpr hz_inj
  rw [Fintype.linearIndependent_iff]; intro c hc
  have hexp : ∀ k r, star (ulaSteering N_R wavelength spacing (θ k) (Fin.castLE hK r)) =
      (z k) ^ (r : ℕ) := fun k r ↦ by
    simp only [z, ulaSteering_apply, ← Complex.exp_nat_mul]
    change (starRingEnd ℂ) (Complex.exp _) = _; rw [← Complex.exp_conj]
    congr 1; simp only [map_mul, Complex.conj_I, Complex.conj_ofReal, Fin.val_castLE]
    push_cast; ring
  have hc_eval : (Matrix.vandermonde z)ᵀ.mulVec c = 0 := by
    ext r
    have hr := congr_fun hc (Fin.castLE hK r)
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.star_apply, Pi.zero_apply] at hr
    simp_rw [hexp] at hr
    rw [Matrix.mulVec, dotProduct]
    simp only [Matrix.transpose_apply, Matrix.vandermonde_apply, Pi.zero_apply]
    rw [← hr]; exact Finset.sum_congr rfl fun k _ ↦ mul_comm _ _
  exact congr_fun (Matrix.mulVec_injective_of_det_ne_zero hvan
    (hc_eval.trans (Matrix.mulVec_zero _).symm))

/-- Half-wavelength (`d = λ / 2`) specialization: distinct target angles in `(-π/2, π/2)` give
linearly independent ULA steering vectors whenever `K ≤ N_R`. -/
theorem linearIndependent_ulaSteering_star_halfWavelength {N_R K : ℕ} (hK : K ≤ N_R)
    {wavelength : ℝ} (hw : wavelength ≠ 0) {θ : Fin K → ℝ} (hinj : Function.Injective θ)
    (hrange : ∀ k : Fin K, θ k ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2)) :
    LinearIndependent ℂ (fun k : Fin K ↦
      star (ulaSteering N_R wavelength (wavelength / 2) (θ k))) := by
  refine linearIndependent_ulaSteering_star hK wavelength (wavelength / 2) fun k₁ k₂ heq ↦ ?_
  have hpi : ∀ a, 2 * Real.pi / wavelength * (wavelength / 2) * Real.sin a = Real.pi * Real.sin a :=
    fun a ↦ by field_simp [hw]
  simp only [hpi] at heq
  obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.mp heq
  have him := congr_arg Complex.im hn
  simp only [Complex.add_im, Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_re,
    Complex.ofReal_im, Complex.intCast_re, Complex.intCast_im, zero_mul, add_zero, one_mul,
    mul_zero, zero_add] at him
  have hre : (2 * (Real.pi : ℂ)).re = 2 * Real.pi := by simp
  rw [hre] at him
  have hsin : Real.sin (θ k₁) - Real.sin (θ k₂) = 2 * (n : ℝ) := by
    nlinarith [Real.pi_pos]
  have hpi_le : -(Real.pi / 2) ≤ Real.pi / 2 := by linarith [Real.pi_pos]
  have hlt1 : ∀ k, |Real.sin (θ k)| < 1 := fun k ↦ by
    rcases hrange k with ⟨hlo, hhi⟩; rw [abs_lt]; constructor
    · simpa [Real.sin_neg, Real.sin_pi_div_two] using
        Real.strictMonoOn_sin ⟨le_rfl, hpi_le⟩ ⟨hlo.le, hhi.le⟩ hlo
    · simpa [Real.sin_pi_div_two] using
        Real.strictMonoOn_sin ⟨hlo.le, hhi.le⟩ ⟨hpi_le, le_rfl⟩ hhi
  have habs : 2 * |(n : ℝ)| < 2 := by
    calc 2 * |(n : ℝ)| = |2 * (n : ℝ)| := by
          rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      _ = |Real.sin (θ k₁) - Real.sin (θ k₂)| := by rw [hsin]
      _ ≤ |Real.sin (θ k₁)| + |Real.sin (θ k₂)| := abs_sub _ _
      _ < 2 := by linarith [hlt1 k₁, hlt1 k₂]
  have hn0 : n = 0 := by
    rcases abs_lt.mp (by exact_mod_cast (by linarith : |(n : ℝ)| < 1) : |n| < 1) with ⟨h1, h2⟩
    omega
  subst hn0; simp only [Int.cast_zero, mul_zero, sub_eq_zero] at hsin
  exact hinj (Real.strictMonoOn_sin.injOn ⟨(hrange k₁).1.le, (hrange k₁).2.le⟩
    ⟨(hrange k₂).1.le, (hrange k₂).2.le⟩ hsin)

/-- Under positive signal power and linearly independent steering vectors, `rank R_sig = K`. -/
theorem rank_modelSignalCovMatrix {N_T K N M : ℕ} (N_R : ℕ) (wavelength spacing σ_x : ℝ)
    (hN : 0 < N) (hM : 0 < M) (hσx : σ_x ≠ 0) (f_T : Fin N_T → ℂ)
    {α : Fin K → ℂ} (hα : ∀ k, α k ≠ 0) (θ : Fin K → ℝ)
    (hf : ∀ k, ulaSteering N_T wavelength spacing (θ k) ⬝ᵥ f_T ≠ 0)
    (hlin : LinearIndependent ℂ (fun k : Fin K ↦ star (ulaSteering N_R wavelength spacing (θ k)))) :
    (modelSignalCovMatrix N M N_R wavelength spacing σ_x f_T α θ).rank = K := by
  rw [modelSignalCovMatrix_eq_factor_mul_conjTranspose, Matrix.rank_self_mul_conjTranspose]
  let A_steer : Matrix (Fin N_R) (Fin K) ℂ :=
    fun i k ↦ star (ulaSteering N_R wavelength spacing (θ k) i)
  let w : Fin K → ℂ := fun k ↦ (modelSignalWeight N M wavelength spacing σ_x f_T α θ k : ℂ)
  have hfac : modelSignalFactor N M N_R wavelength spacing σ_x f_T α θ =
      A_steer * Matrix.diagonal w := by
    ext i k; rw [Matrix.mul_diagonal]; simp [modelSignalFactor, A_steer, w, mul_comm]
  have hdet : (Matrix.diagonal w).det ≠ 0 := by
    rw [Matrix.det_diagonal]; refine Finset.prod_ne_zero_iff.mpr fun k _ ↦ ?_
    have hpos : 0 < (N : ℝ) * (M : ℝ) * σ_x ^ 2 *
        targetSpatialPower wavelength spacing f_T (α k) (θ k) :=
      mul_pos (mul_pos (mul_pos (Nat.cast_pos.mpr hN) (Nat.cast_pos.mpr hM))
        (sq_pos_of_ne_zero hσx)) (targetSpatialPower_pos (hα k) (hf k))
    dsimp only [w, modelSignalWeight]; exact_mod_cast (Real.sqrt_pos.mpr hpos).ne'
  rw [hfac, Matrix.rank_mul_eq_left_of_det_ne_zero (Matrix.diagonal w) A_steer hdet,
    ← Matrix.rank_transpose]
  change Matrix.rank (fun k ↦ star (ulaSteering N_R wavelength spacing (θ k))) = K
  simpa [Fintype.card_fin] using hlin.rank_matrix

private lemma eigenvalues_smul_one {N_R : ℕ} (c : ℝ)
    (hc : ((c : ℂ) • (1 : Matrix (Fin N_R) (Fin N_R) ℂ)).IsHermitian)
    (i : Fin (Fintype.card (Fin N_R))) : hc.eigenvalues₀ i = c := by
  let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin N_R)))
  rw [← hc.eigenvalues_apply_equivOfCardEq i]
  have heig := hc.mulVec_eigenvectorBasis (e i)
  have hmul : ((c : ℂ) • (1 : Matrix (Fin N_R) (Fin N_R) ℂ)).mulVec
      ⇑(hc.eigenvectorBasis (e i)) = (c : ℂ) • ⇑(hc.eigenvectorBasis (e i)) := by
    ext r; simp [Matrix.smul_mulVec]
  rw [hmul, show hc.eigenvalues (e i) • ⇑(hc.eigenvectorBasis (e i)) =
      (hc.eigenvalues (e i) : ℂ) • ⇑(hc.eigenvectorBasis (e i)) from
    funext fun _ ↦ by simp [Complex.real_smul]] at heig
  have hne : (⇑(hc.eigenvectorBasis (e i)) : Fin N_R → ℂ) ≠ 0 := fun h0 ↦ by
    have h1 := hc.eigenvectorBasis.orthonormal.1 (e i)
    have h2 : hc.eigenvectorBasis (e i) = 0 := by ext r; exact congr_fun h0 r
    rw [h2, norm_zero] at h1; norm_num at h1
  exact_mod_cast smul_left_injective ℂ hne heig.symm

/-- Weyl shift for white noise: every eigenvalue of `R_model` equals that of `R_sig` plus
`N M σ²`. -/
theorem eigenvalues₀_modelSpatialCovMatrix_eq {N_T K : ℕ} (N M N_R : ℕ)
    (wavelength spacing σ_x σ : ℝ) (f_T : Fin N_T → ℂ) (α : Fin K → ℂ) (θ : Fin K → ℝ)
    (hR : (modelSpatialCovMatrix N M N_R wavelength spacing σ_x σ f_T α θ).IsHermitian)
    (hRsig : (modelSignalCovMatrix N M N_R wavelength spacing σ_x f_T α θ).IsHermitian)
    (i : Fin (Fintype.card (Fin N_R))) :
    hR.eigenvalues₀ i = hRsig.eigenvalues₀ i + (N : ℝ) * (M : ℝ) * σ ^ 2 := by
  let c : ℝ := (N : ℝ) * (M : ℝ) * σ ^ 2
  have hcard : Fintype.card (Fin N_R) = N_R := Fintype.card_fin N_R
  have hNpos : 0 < N_R := hcard ▸ i.pos
  have hcI : ((c : ℂ) • (1 : Matrix (Fin N_R) (Fin N_R) ℂ)).IsHermitian := by
    ext a b; by_cases h : a = b <;> simp [Matrix.conjTranspose_apply, h, eq_comm]
  have hadd : modelSpatialCovMatrix N M N_R wavelength spacing σ_x σ f_T α θ =
      modelSignalCovMatrix N M N_R wavelength spacing σ_x f_T α θ +
        (c : ℂ) • (1 : Matrix (Fin N_R) (Fin N_R) ℂ) := by
    rw [modelSpatialCovMatrix_def]; simp [c]
  have heq : (hRsig.add hcI).eigenvalues₀ i = hR.eigenvalues₀ i := by
    congr 1; exact hadd.symm
  have hle : hR.eigenvalues₀ i ≤ hRsig.eigenvalues₀ i + c := by
    let j0 : Fin (Fintype.card (Fin N_R)) := ⟨0, hcard.symm ▸ hNpos⟩
    have h1 := hRsig.eigenvalues₀_add_le hcI (i := i) (j := j0) (k := i) (by simp [j0])
    rwa [heq, eigenvalues_smul_one c hcI] at h1
  have hge : hRsig.eigenvalues₀ i + c ≤ hR.eigenvalues₀ i := by
    let jL : Fin (Fintype.card (Fin N_R)) := ⟨N_R - 1, hcard.symm ▸ Nat.sub_lt hNpos one_pos⟩
    have h1 := hRsig.le_eigenvalues₀_add hcI (i := i) (j := jL) (k := i) (by
      have hjL : (jL : ℕ) = N_R - 1 := rfl; omega)
    rwa [heq, eigenvalues_smul_one c hcI] at h1
  exact le_antisymm hle hge

/-- Signal-subspace eigenvalues strictly exceed `N M σ²` and noise-subspace eigenvalues equal
`N M σ²`. -/
theorem eigenvalues₀_modelSpatialCovMatrix_spec {N_T K N M N_R : ℕ}
    (wavelength spacing σ_x σ : ℝ) (hN : 0 < N) (hM : 0 < M) (hσx : σ_x ≠ 0)
    (f_T : Fin N_T → ℂ) {α : Fin K → ℂ} (hα : ∀ k, α k ≠ 0) (θ : Fin K → ℝ)
    (hf : ∀ k, ulaSteering N_T wavelength spacing (θ k) ⬝ᵥ f_T ≠ 0)
    (hlin : LinearIndependent ℂ (fun k : Fin K ↦ star (ulaSteering N_R wavelength spacing (θ k))))
    (hR : (modelSpatialCovMatrix N M N_R wavelength spacing σ_x σ f_T α θ).IsHermitian) :
    (∀ i : Fin (Fintype.card (Fin N_R)), (i : ℕ) < K →
        (N : ℝ) * (M : ℝ) * σ ^ 2 < hR.eigenvalues₀ i) ∧
      (∀ i : Fin (Fintype.card (Fin N_R)), K ≤ (i : ℕ) →
        hR.eigenvalues₀ i = (N : ℝ) * (M : ℝ) * σ ^ 2) := by
  have hpsd := posSemidef_modelSignalCovMatrix N M N_R wavelength spacing σ_x f_T α θ
  have hrank : (modelSignalCovMatrix N M N_R wavelength spacing σ_x f_T α θ).rank = K :=
    rank_modelSignalCovMatrix N_R wavelength spacing σ_x hN hM hσx f_T hα θ hf hlin
  refine ⟨fun i hi ↦ ?_, fun i hi ↦ ?_⟩
  · rw [eigenvalues₀_modelSpatialCovMatrix_eq N M N_R wavelength spacing σ_x σ f_T α θ hR
      hpsd.isHermitian i]
    have hpos : 0 < hpsd.isHermitian.eigenvalues₀ i := by
      refine lt_of_le_of_ne (hpsd.eigenvalues₀_nonneg i) (Ne.symm fun h0 ↦ ?_)
      have hsub : ∀ j, hpsd.isHermitian.eigenvalues₀ j ≠ 0 → (j : ℕ) < (i : ℕ) := fun j hj ↦ by
        by_contra hij
        exact hj (le_antisymm (h0 ▸ hpsd.isHermitian.eigenvalues₀_antitone
          (Fin.le_def.mpr (Nat.le_of_not_lt hij))) (hpsd.eigenvalues₀_nonneg j))
      let g : {j : Fin (Fintype.card (Fin N_R)) // hpsd.isHermitian.eigenvalues₀ j ≠ 0} →
          Fin (i : ℕ) := fun j ↦ ⟨(j.1 : ℕ), hsub j.1 j.2⟩
      have hcard : Fintype.card {j : Fin (Fintype.card (Fin N_R)) //
          hpsd.isHermitian.eigenvalues₀ j ≠ 0} ≤ (i : ℕ) := by
        simpa using Fintype.card_le_of_injective g fun a b hab ↦
          Subtype.ext (Fin.ext (by simpa [g] using congr_arg Fin.val hab))
      have hreq := hpsd.isHermitian.rank_eq_card_non_zero_eigenvalues₀; omega
    linarith
  · rw [eigenvalues₀_modelSpatialCovMatrix_eq N M N_R wavelength spacing σ_x σ f_T α θ hR
      hpsd.isHermitian i, hpsd.eigenvalues₀_eq_zero_of_rank_le hrank.le i hi, zero_add]

private lemma self_mul_conjTranspose_mulVec_eq_zero_iff {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) ℂ) (x : Fin m → ℂ) :
    (A * Aᴴ).mulVec x = 0 ↔ Aᴴ.mulVec x = 0 := by
  constructor
  · intro h
    have h0 : star x ⬝ᵥ ((A * Aᴴ).mulVec x) = 0 := by rw [h, dotProduct_zero]
    have hstar : star x ᵥ* A = star (Aᴴ.mulVec x) := by
      ext j; simp [Matrix.vecMul, Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply, mul_comm]
    rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, hstar] at h0
    ext j
    have hsum : ∑ j : Fin n, ‖Aᴴ.mulVec x j‖ ^ 2 = 0 := by
      have h2 : ((∑ j : Fin n, ‖Aᴴ.mulVec x j‖ ^ 2 : ℝ) : ℂ) = 0 := by
        rw [Complex.ofReal_sum]
        exact (Finset.sum_congr rfl fun i _ ↦ (star_mul_self_complex _).symm).trans
          (by simpa [dotProduct, Pi.star_apply] using h0)
      exact_mod_cast h2
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp
      ((Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _).mp hsum j (Finset.mem_univ j)))
  · intro h; rw [← Matrix.mulVec_mulVec, h, Matrix.mulVec_zero]

private lemma musicNoiseEigvecs_conjTranspose_mul_self {N_R : ℕ}
    {R : Matrix (Fin N_R) (Fin N_R) ℂ} (hR : R.IsHermitian) (K : ℕ) :
    (musicNoiseEigvecs hR K)ᴴ * musicNoiseEigvecs hR K = 1 := by
  let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin N_R)))
  have hU : (hR.eigenvectorUnitary : Matrix (Fin N_R) (Fin N_R) ℂ)ᴴ *
      (hR.eigenvectorUnitary : Matrix (Fin N_R) (Fin N_R) ℂ) = 1 := by
    simpa [Matrix.star_eq_conjTranspose] using
      Matrix.mem_unitaryGroup_iff'.mp hR.eigenvectorUnitary.prop
  ext r s
  have hrs := congr_fun (congr_fun hU
    (e ⟨K + (r : ℕ), by have := r.isLt; rw [Fintype.card_fin]; omega⟩))
    (e ⟨K + (s : ℕ), by have := s.isLt; rw [Fintype.card_fin]; omega⟩)
  simpa [musicNoiseEigvecs, Matrix.mul_apply, Matrix.one_apply, e.apply_eq_iff_eq, Fin.ext_iff]
    using hrs

/-- Exact MUSIC null-space characterization: `a_R^T(θ) U_n U_nᴴ a_R^*(θ) = 0` iff
`a_R^*(θ) ∈ span {a_R^*(θ_k)}`. -/
theorem musicDenominator_eq_zero_iff {N_T K N M N_R : ℕ} (hK : K ≤ N_R)
    (wavelength spacing σ_x σ : ℝ) (hN : 0 < N) (hM : 0 < M) (hσx : σ_x ≠ 0)
    (f_T : Fin N_T → ℂ) {α : Fin K → ℂ} (hα : ∀ k, α k ≠ 0) (θ : Fin K → ℝ)
    (hf : ∀ k, ulaSteering N_T wavelength spacing (θ k) ⬝ᵥ f_T ≠ 0)
    (hlin : LinearIndependent ℂ (fun k : Fin K ↦ star (ulaSteering N_R wavelength spacing (θ k))))
    (hR : (modelSpatialCovMatrix N M N_R wavelength spacing σ_x σ f_T α θ).IsHermitian)
    (θ₀ : ℝ) :
    musicDenominator wavelength spacing hR K θ₀ = 0 ↔
      star (ulaSteering N_R wavelength spacing θ₀) ∈ Submodule.span ℂ
        (Set.range fun k : Fin K ↦ star (ulaSteering N_R wavelength spacing (θ k))) := by
  let S_sig : Submodule ℂ (Fin N_R → ℂ) :=
    Submodule.span ℂ (Set.range fun k : Fin K ↦ star (ulaSteering N_R wavelength spacing (θ k)))
  let U_n := musicNoiseEigvecs hR K
  let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin N_R)))
  have hspec := (eigenvalues₀_modelSpatialCovMatrix_spec wavelength spacing σ_x σ hN hM hσx f_T
    hα θ hf hlin hR).2
  have hle : S_sig ≤ LinearMap.ker (U_nᴴ).mulVecLin := by
    rw [Submodule.span_le]; rintro _ ⟨k, rfl⟩; rw [SetLike.mem_coe, LinearMap.mem_ker]; ext j
    simp only [Matrix.mulVecLin_apply, Pi.zero_apply]
    let idx : Fin (Fintype.card (Fin N_R)) :=
      ⟨K + (j : ℕ), by have := j.isLt; rw [Fintype.card_fin]; omega⟩
    let col_j : Fin N_R → ℂ := ⇑(hR.eigenvectorBasis (e idx))
    have heig : (modelSpatialCovMatrix N M N_R wavelength spacing σ_x σ f_T α θ) *ᵥ col_j =
        ((N : ℝ) * (M : ℝ) * σ ^ 2 : ℝ) • col_j := by
      have h1 := hR.mulVec_eigenvectorBasis (e idx)
      rwa [hR.eigenvalues_apply_equivOfCardEq idx, hspec idx (by simp [idx])] at h1
    have hsig0 : (modelSignalCovMatrix N M N_R wavelength spacing σ_x f_T α θ) *ᵥ col_j = 0 := by
      rw [modelSpatialCovMatrix_def, Matrix.add_mulVec] at heig
      have hsm : (((N : ℂ) * (M : ℂ) * (σ ^ 2 : ℂ)) •
          (1 : Matrix (Fin N_R) (Fin N_R) ℂ)).mulVec col_j =
          ((N : ℝ) * (M : ℝ) * σ ^ 2 : ℝ) • col_j := by
        ext r; simp [Matrix.smul_mulVec, Matrix.one_mulVec, Complex.real_smul]
      rw [hsm] at heig; exact add_right_cancel (heig.trans (zero_add _).symm)
    have hfac0 : (modelSignalFactor N M N_R wavelength spacing σ_x f_T α θ)ᴴ *ᵥ col_j = 0 :=
      (self_mul_conjTranspose_mulVec_eq_zero_iff _ col_j).mp
        (by rw [← modelSignalCovMatrix_eq_factor_mul_conjTranspose]; exact hsig0)
    have hdot : ulaSteering N_R wavelength spacing (θ k) ⬝ᵥ col_j = 0 := by
      have hr := congr_fun hfac0 k
      simp only [Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply, modelSignalFactor,
        star_mul, star_star, Pi.zero_apply] at hr
      have hw0 : (modelSignalWeight N M wavelength spacing σ_x f_T α θ k : ℂ) ≠ 0 := by
        have hpos : 0 < (N : ℝ) * (M : ℝ) * σ_x ^ 2 *
            targetSpatialPower wavelength spacing f_T (α k) (θ k) :=
          mul_pos (mul_pos (mul_pos (Nat.cast_pos.mpr hN) (Nat.cast_pos.mpr hM))
            (sq_pos_of_ne_zero hσx)) (targetSpatialPower_pos (hα k) (hf k))
        dsimp only [modelSignalWeight]; exact_mod_cast (Real.sqrt_pos.mpr hpos).ne'
      have hconj : star (modelSignalWeight N M wavelength spacing σ_x f_T α θ k : ℂ) =
          (modelSignalWeight N M wavelength spacing σ_x f_T α θ k : ℂ) :=
        Complex.conj_ofReal _
      have hr' : (modelSignalWeight N M wavelength spacing σ_x f_T α θ k : ℂ) *
          (ulaSteering N_R wavelength spacing (θ k) ⬝ᵥ col_j) = 0 := by
        rw [← hr, dotProduct, Finset.mul_sum]
        exact Finset.sum_congr rfl fun x _ ↦ by rw [hconj]; ring
      exact (mul_eq_zero.mp hr').resolve_left hw0
    have hU : ((U_nᴴ).mulVec (star (ulaSteering N_R wavelength spacing (θ k)))) j =
        star (ulaSteering N_R wavelength spacing (θ k) ⬝ᵥ col_j) := by
      simp only [U_n, musicNoiseEigvecs, Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply,
        Pi.star_apply, col_j, ← hR.eigenvectorUnitary_apply, star_sum, star_mul]
      exact Finset.sum_congr rfl fun i _ ↦ by ring
    rw [hU, hdot, star_zero]
  have hrange : LinearMap.range (U_nᴴ).mulVecLin = ⊤ := by
    rw [eq_top_iff]; intro w _; refine ⟨U_n *ᵥ w, ?_⟩
    rw [Matrix.mulVecLin_apply, Matrix.mulVec_mulVec,
      musicNoiseEigvecs_conjTranspose_mul_self hR K, Matrix.one_mulVec]
  have hdim_ker : Module.finrank ℂ (LinearMap.ker (U_nᴴ).mulVecLin) = K := by
    have hrk := (U_nᴴ).mulVecLin.finrank_range_add_finrank_ker
    rw [hrange, finrank_top, Module.finrank_fin_fun, Module.finrank_fin_fun] at hrk; omega
  have hdim_eq : S_sig = LinearMap.ker (U_nᴴ).mulVecLin := Submodule.eq_of_le_of_finrank_eq hle
    (by rw [hdim_ker, show Module.finrank ℂ S_sig = K from by
      simpa [S_sig] using finrank_span_eq_card hlin])
  have hker_iff : musicDenominator wavelength spacing hR K θ₀ = 0 ↔
      (U_n * U_nᴴ).mulVec (star (ulaSteering N_R wavelength spacing θ₀)) = 0 := by
    have hpsd := Matrix.posSemidef_self_mul_conjTranspose U_n
    have hre : (musicDenominator wavelength spacing hR K θ₀ : ℂ) =
        ulaSteering N_R wavelength spacing θ₀ ⬝ᵥ
          (U_n * U_nᴴ).mulVec (star (ulaSteering N_R wavelength spacing θ₀)) := by
      rw [musicDenominator_def, musicNoiseSubspaceProj_def]
      have him : (star (star (ulaSteering N_R wavelength spacing θ₀)) ⬝ᵥ
          (U_n * U_nᴴ).mulVec (star (ulaSteering N_R wavelength spacing θ₀))).im = 0 := by
        simpa using hpsd.isHermitian.im_star_dotProduct_mulVec_self
          (star (ulaSteering N_R wavelength spacing θ₀))
      exact Complex.ext rfl (by simpa [star_star] using him.symm)
    constructor
    · intro h0
      exact (hpsd.dotProduct_mulVec_zero_iff).mp (by
        simpa [star_star] using (show ulaSteering N_R wavelength spacing θ₀ ⬝ᵥ
          (U_n * U_nᴴ).mulVec (star (ulaSteering N_R wavelength spacing θ₀)) = 0 by
            rw [← hre, h0, Complex.ofReal_zero]))
    · intro h0; exact_mod_cast (by rw [hre, h0, dotProduct_zero] :
        (musicDenominator wavelength spacing hR K θ₀ : ℂ) = 0)
  rw [hker_iff, self_mul_conjTranspose_mulVec_eq_zero_iff]
  change (star (ulaSteering N_R wavelength spacing θ₀) ∈ LinearMap.ker (U_nᴴ).mulVecLin) ↔
    star (ulaSteering N_R wavelength spacing θ₀) ∈ S_sig
  rw [hdim_eq]

theorem musicDenominator_eq_zero_of_target {N_T K N M N_R : ℕ} (hK : K ≤ N_R)
    (wavelength spacing σ_x σ : ℝ) (hN : 0 < N) (hM : 0 < M) (hσx : σ_x ≠ 0)
    (f_T : Fin N_T → ℂ) {α : Fin K → ℂ} (hα : ∀ k, α k ≠ 0) (θ : Fin K → ℝ)
    (hf : ∀ k, ulaSteering N_T wavelength spacing (θ k) ⬝ᵥ f_T ≠ 0)
    (hlin : LinearIndependent ℂ (fun k : Fin K ↦ star (ulaSteering N_R wavelength spacing (θ k))))
    (hR : (modelSpatialCovMatrix N M N_R wavelength spacing σ_x σ f_T α θ).IsHermitian)
    (k : Fin K) :
    musicDenominator wavelength spacing hR K (θ k) = 0 :=
  (musicDenominator_eq_zero_iff hK wavelength spacing σ_x σ hN hM hσx f_T hα θ hf hlin hR (θ k)).mpr
    (Submodule.subset_span ⟨k, rfl⟩)

theorem musicSpectrum_pos_of_nonTarget_halfWavelength {N_T K N M N_R : ℕ} (hK : K < N_R)
    {wavelength : ℝ} (hw : wavelength ≠ 0) (σ_x σ : ℝ) (hN : 0 < N) (hM : 0 < M) (hσx : σ_x ≠ 0)
    (f_T : Fin N_T → ℂ) {α : Fin K → ℂ} (hα : ∀ k, α k ≠ 0) {θ : Fin K → ℝ}
    (hinj : Function.Injective θ)
    (hrange : ∀ k : Fin K, θ k ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2))
    (hf : ∀ k, ulaSteering N_T wavelength (wavelength / 2) (θ k) ⬝ᵥ f_T ≠ 0)
    (hR : (modelSpatialCovMatrix N M N_R wavelength (wavelength / 2) σ_x σ f_T α θ).IsHermitian)
    {θ₀ : ℝ} (hθ₀_range : θ₀ ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2))
    (hθ₀_new : ∀ k : Fin K, θ₀ ≠ θ k) :
    0 < musicDenominator wavelength (wavelength / 2) hR K θ₀ ∧
      0 < musicSpectrum wavelength (wavelength / 2) hR K θ₀ := by
  have hlin := linearIndependent_ulaSteering_star_halfWavelength (N_R := N_R) hK.le hw hinj hrange
  let θ' : Fin (K + 1) → ℝ := Fin.cons θ₀ θ
  have hinj' : Function.Injective θ' := by
    intro a b hab
    induction a using Fin.cases with
    | zero =>
      induction b using Fin.cases with
      | zero => rfl
      | succ j => exact False.elim (hθ₀_new j (by simpa [θ'] using hab))
    | succ i =>
      induction b using Fin.cases with
      | zero => exact False.elim (hθ₀_new i (by simpa [θ'] using hab.symm))
      | succ j => exact congr_arg Fin.succ (hinj (by simpa [θ'] using hab))
  have hlin' := linearIndependent_ulaSteering_star_halfWavelength (N_R := N_R) hK hw hinj'
    (Fin.cases hθ₀_range hrange)
  have hnot : star (ulaSteering N_R wavelength (wavelength / 2) θ₀) ∉
      Submodule.span ℂ (Set.range fun k : Fin K ↦
        star (ulaSteering N_R wavelength (wavelength / 2) (θ k))) := by
    have hns := hlin'.notMem_span_image (x := (0 : Fin (K + 1))) (s := Set.range Fin.succ)
      (by simp)
    have himg : (fun a ↦ star (ulaSteering N_R wavelength (wavelength / 2) (θ' a))) ''
        Set.range Fin.succ =
        Set.range fun k : Fin K ↦ star (ulaSteering N_R wavelength (wavelength / 2) (θ k)) := by
      ext v; constructor
      · rintro ⟨_, ⟨k, rfl⟩, rfl⟩; exact ⟨k, rfl⟩
      · rintro ⟨k, rfl⟩; exact ⟨k.succ, ⟨k, rfl⟩, rfl⟩
    rwa [himg] at hns
  have hne : musicDenominator wavelength (wavelength / 2) hR K θ₀ ≠ 0 := fun h0 ↦ hnot
    ((musicDenominator_eq_zero_iff hK.le wavelength (wavelength / 2) σ_x σ hN hM hσx f_T hα θ
      hf hlin hR θ₀).mp h0)
  have hpos : 0 < musicDenominator wavelength (wavelength / 2) hR K θ₀ :=
    lt_of_le_of_ne (musicDenominator_nonneg wavelength (wavelength / 2) hR K θ₀) hne.symm
  exact ⟨hpos, by rw [musicSpectrum_def]; exact one_div_pos.mpr hpos⟩

/-- Concrete joint non-vacuity witness (`N = M = N_R = 4, N_T = K = 2`, half-wavelength ULA)
simultaneously satisfying Lemma 1's delay-orthogonality hypothesis and MUSIC target/non-target
identifiability. -/
theorem musicIdentifiability_nonempty_witness (wavelength f_c Δf T T_sym : ℝ)
    (hw : wavelength ≠ 0) (hΔf : Δf ≠ 0) (ν : Fin 2 → ℝ) :
    let f_T : Fin 2 → ℂ := ![1, 0]
    let α : Fin 2 → ℂ := ![1, 1]
    let τ : Fin 2 → ℝ := ![0, 1 / (4 * Δf)]
    let θ : Fin 2 → ℝ := ![0, Real.pi / 6]
    let θ₀ : ℝ := -(Real.pi / 6)
    let hR := isHermitian_modelSpatialCovMatrix 4 4 4 wavelength (wavelength / 2) 1 1 f_T α θ
    (∀ k₁ k₂ : Fin 2, k₁ ≠ k₂ →
      star (delaySteering 4 Δf (τ k₁)) ⬝ᵥ delaySteering 4 Δf (τ k₂) = 0 ∨
      star (dopplerSteering 4 f_c T_sym (ν k₂)) ⬝ᵥ dopplerSteering 4 f_c T_sym (ν k₁) = 0) ∧
    (∫ ω : ScmSampleSpace 4 4 4, spatialCovMatrix (spaceFastTimeSlice wavelength (wavelength / 2)
        f_c Δf T T_sym f_T (scmJointX ω) α τ ν θ (scmJointZbar ω))
        ∂scmJointMeasure 4 4 4 1 1 =
      modelSpatialCovMatrix 4 4 4 wavelength (wavelength / 2) 1 1 f_T α θ) ∧
    (∀ k : Fin 2, musicDenominator wavelength (wavelength / 2) hR 2 (θ k) = 0) ∧
    (0 < musicDenominator wavelength (wavelength / 2) hR 2 θ₀ ∧
      0 < musicSpectrum wavelength (wavelength / 2) hR 2 θ₀) := by
  intro f_T α τ θ θ₀ hR
  have h01 : star (delaySteering 4 Δf (0 : ℝ)) ⬝ᵥ
      delaySteering 4 Δf (1 / (4 * Δf)) = 0 := by
    simp only [dotProduct, Fin.sum_univ_four, Pi.star_apply, delaySteering_apply, Fin.val_zero,
      Fin.val_one, Nat.cast_zero, Nat.cast_one, mul_zero, zero_mul, Complex.ofReal_zero,
      Complex.exp_zero, star_one, one_mul, Fin.isValue]
    have h2v : ((2 : Fin 4) : ℝ) = 2 := by norm_num
    have h3v : ((3 : Fin 4) : ℝ) = 3 := by norm_num
    have he1 : Complex.exp (-Complex.I * ((2 * Real.pi * 1 * Δf * (1 / (4 * Δf)) : ℝ) : ℂ)) =
        -Complex.I := by
      rw [show (-Complex.I : ℂ) * ((2 * Real.pi * 1 * Δf * (1 / (4 * Δf)) : ℝ) : ℂ) =
        -(↑Real.pi / 2 * Complex.I) by push_cast; field_simp [hΔf]; ring,
        Complex.exp_neg, Complex.exp_pi_div_two_mul_I, inv_I]
    have he2 : Complex.exp (-Complex.I * ((2 * Real.pi * 2 * Δf * (1 / (4 * Δf)) : ℝ) : ℂ)) =
        -1 := by
      rw [show (-Complex.I : ℂ) * ((2 * Real.pi * 2 * Δf * (1 / (4 * Δf)) : ℝ) : ℂ) =
        -(↑Real.pi * Complex.I) by push_cast; field_simp [hΔf]; ring,
        Complex.exp_neg, Complex.exp_pi_mul_I]
      norm_num
    have he3 : Complex.exp (-Complex.I * ((2 * Real.pi * 3 * Δf * (1 / (4 * Δf)) : ℝ) : ℂ)) =
        Complex.I := by
      rw [show (-Complex.I : ℂ) * ((2 * Real.pi * 3 * Δf * (1 / (4 * Δf)) : ℝ) : ℂ) =
        -(↑Real.pi * Complex.I + ↑Real.pi / 2 * Complex.I) by
          push_cast; field_simp [hΔf]; ring,
        Complex.exp_neg, Complex.exp_add, Complex.exp_pi_mul_I, Complex.exp_pi_div_two_mul_I]
      norm_num
    rw [h2v, h3v, he1, he2, he3]; ring
  have hsep : ∀ k₁ k₂ : Fin 2, k₁ ≠ k₂ →
      star (delaySteering 4 Δf (τ k₁)) ⬝ᵥ delaySteering 4 Δf (τ k₂) = 0 ∨
      star (dopplerSteering 4 f_c T_sym (ν k₂)) ⬝ᵥ dopplerSteering 4 f_c T_sym (ν k₁) = 0 := by
    intro k₁ k₂ hne
    fin_cases k₁ <;> fin_cases k₂
    · exact False.elim (hne rfl)
    · exact Or.inl h01
    · left
      have hs := congr_arg star h01
      simpa [dotProduct, Fin.sum_univ_four, star_sum, star_mul, star_star, mul_comm, τ] using hs
    · exact False.elim (hne rfl)
  have hα : ∀ k : Fin 2, α k ≠ 0 := fun k ↦ by fin_cases k <;> simp [α]
  have hf : ∀ k : Fin 2,
      ulaSteering 2 wavelength (wavelength / 2) (θ k) ⬝ᵥ f_T ≠ 0 := fun k ↦ by
    simp [dotProduct, Fin.sum_univ_two, f_T]
  have h0 : θ 0 = 0 := rfl
  have h1 : θ 1 = Real.pi / 6 := rfl
  have hinj : Function.Injective θ := fun a b hab ↦ by
    fin_cases a <;> fin_cases b
    · rfl
    · change θ 0 = θ 1 at hab; rw [h0, h1] at hab; linarith [Real.pi_pos]
    · change θ 1 = θ 0 at hab; rw [h1, h0] at hab; linarith [Real.pi_pos]
    · rfl
  have hrange : ∀ k : Fin 2, θ k ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2) := fun k ↦ by
    fin_cases k
    · change θ 0 ∈ _; rw [h0]; exact ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
    · change θ 1 ∈ _; rw [h1]; exact ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  have hlin := linearIndependent_ulaSteering_star_halfWavelength (N_R := 4) (by norm_num) hw
    hinj hrange
  refine ⟨hsep,
    integral_spatialCovMatrix_scmJointMeasure_eq_model_of_separated
      wavelength (wavelength / 2) f_c Δf T T_sym 1 1 f_T α τ ν θ hsep,
    fun k ↦ musicDenominator_eq_zero_of_target (by norm_num) wavelength (wavelength / 2) 1 1
      (by norm_num) (by norm_num) one_ne_zero f_T hα θ hf hlin hR k,
    musicSpectrum_pos_of_nonTarget_halfWavelength (by norm_num) hw 1 1
      (by norm_num) (by norm_num) one_ne_zero f_T hα hinj hrange hf hR
      ⟨by dsimp only [θ₀]; linarith [Real.pi_pos], by dsimp only [θ₀]; linarith [Real.pi_pos]⟩
      fun k ↦ by
        fin_cases k
        · change θ₀ ≠ θ 0; rw [h0]; dsimp only [θ₀]; linarith [Real.pi_pos]
        · change θ₀ ≠ θ 1; rw [h1]; dsimp only [θ₀]; linarith [Real.pi_pos]⟩

end Papers.arxiv_2103_15694

end

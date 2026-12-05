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

public import Papers.arxiv_2103_15694.Defs

/-!
# Deterministic Sample Spatial Covariance Matrix Decomposition

This module formalizes the deterministic algebraic decomposition of the OFDM sample spatial
covariance matrix `R = ∑_m Ȳ_mᴴ Ȳ_m` into direct-target, cross-target ICI, signal-noise cross,
and pure noise covariance terms, together with the Hadamard representation and self-target
diagonal simplification of the cross-target ICI kernel `A_m(ν₁, ν₂)`.

## Main declarations

- `Papers.arxiv_2103_15694.targetSpatialPower`: target spatial beamforming power gain `β_k`.
- `Papers.arxiv_2103_15694.scmCrossKernel`, `scmCrossKernel_eq_hadamard`,
  `scmCrossKernel_self`: cross-target fast-time ICI coupling kernel `A_m(ν₁, ν₂)` and its
  Hadamard and self-target diagonal forms.
- `Papers.arxiv_2103_15694.delaySteering_quadForm_diag_eq_frobNormSq`: reduction of the
  direct-target delay-steering quadratic form to `‖X‖_F²`.
- `Papers.arxiv_2103_15694.scmDirectTerm`, `scmCrossTerm`, `scmNoiseCrossTerm`,
  `scmNoiseTerm`, `spatialCovMatrix_eq_scm_decomp`: exact decomposition of `spatialCovMatrix`.

## Source correspondence

- `arXiv:2103.15694v1`, Supplementary Material Section I, Eqs. (67),
  (69)–(74).

## Formalization Notes

None in the deterministic algebraic decomposition formalized in this module.
-/

public section

namespace Papers.arxiv_2103_15694

open Matrix Complex Real
open scoped Matrix

private lemma star_mul_self_complex (z : ℂ) : star z * z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
  change (starRingEnd ℂ) z * z = _
  rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]

private lemma mul_star_self_complex (z : ℂ) : z * star z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
  rw [mul_comm, star_mul_self_complex]

/-! ### Deterministic Algebraic SCM Decomposition (Eqs. (67), (69)–(74)) -/

/-- Target spatial beamforming power gain `β_k = |α_k|² |a_T(θ_k)ᵀ f_T|²`. -/
noncomputable def targetSpatialPower {N_T : ℕ} (wavelength spacing : ℝ)
    (f_T : Fin N_T → ℂ) (α : ℂ) (θ : ℝ) : ℝ :=
  ‖α‖ ^ 2 * ‖ulaSteering N_T wavelength spacing θ ⬝ᵥ f_T‖ ^ 2

lemma targetSpatialPower_def {N_T : ℕ} (wavelength spacing : ℝ)
    (f_T : Fin N_T → ℂ) (α : ℂ) (θ : ℝ) :
    targetSpatialPower wavelength spacing f_T α θ =
      ‖α‖ ^ 2 * ‖ulaSteering N_T wavelength spacing θ ⬝ᵥ f_T‖ ^ 2 := by rfl

lemma targetSpatialPower_nonneg {N_T : ℕ} (wavelength spacing : ℝ)
    (f_T : Fin N_T → ℂ) (α : ℂ) (θ : ℝ) :
    0 ≤ targetSpatialPower wavelength spacing f_T α θ := by
  rw [targetSpatialPower_def]; positivity

lemma targetSpatialPower_pos {N_T : ℕ} {wavelength spacing : ℝ} {f_T : Fin N_T → ℂ}
    {α : ℂ} {θ : ℝ} (hα : α ≠ 0) (hf : ulaSteering N_T wavelength spacing θ ⬝ᵥ f_T ≠ 0) :
    0 < targetSpatialPower wavelength spacing f_T α θ := by
  rw [targetSpatialPower_def]
  exact mul_pos (sq_pos_of_pos (norm_pos_iff.mpr hα)) (sq_pos_of_pos (norm_pos_iff.mpr hf))

/-- Cross-target fast-time ICI coupling kernel `A_m(ν₁, ν₂)` (Eq. (74)). -/
noncomputable def scmCrossKernel {N : ℕ} (x_m : Fin N → ℂ) (f_c T ν₁ ν₂ : ℝ) :
    Matrix (Fin N) (Fin N) ℂ :=
  (Matrix.diagonal x_m)ᴴ * Matrix.dftMatrix N * iciMatrix N f_c T (ν₂ - ν₁) *
    (Matrix.dftMatrix N)ᴴ * Matrix.diagonal x_m

lemma scmCrossKernel_def {N : ℕ} (x_m : Fin N → ℂ) (f_c T ν₁ ν₂ : ℝ) :
    scmCrossKernel x_m f_c T ν₁ ν₂ =
      (Matrix.diagonal x_m)ᴴ * Matrix.dftMatrix N * iciMatrix N f_c T (ν₂ - ν₁) *
        (Matrix.dftMatrix N)ᴴ * Matrix.diagonal x_m := by rfl

/-- Eq. (74): Hadamard representation `A_m(ν₁, ν₂) = (x_m x_mᴴ)* ⊙ (F_N D(ν₂ - ν₁) F_Nᴴ)`. -/
theorem scmCrossKernel_eq_hadamard {N : ℕ} (x_m : Fin N → ℂ) (f_c T ν₁ ν₂ : ℝ) :
    scmCrossKernel x_m f_c T ν₁ ν₂ =
      outerProd (star x_m) (star x_m) ⊙
        (Matrix.dftMatrix N * iciMatrix N f_c T (ν₂ - ν₁) * (Matrix.dftMatrix N)ᴴ) := by
  rw [scmCrossKernel_def]
  ext r s
  simp only [Matrix.hadamard_apply, outerProd_apply, Pi.star_apply, star_star, Matrix.mul_assoc,
    Matrix.mul_apply, Matrix.diagonal_conjTranspose, Matrix.diagonal_apply, ite_mul, zero_mul,
    mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, Finset.sum_ite_eq']
  ring

/-- Self-target simplification `A_m(ν, ν) = (diag x_m)ᴴ diag x_m`. -/
theorem scmCrossKernel_self {N : ℕ} [NeZero N] (x_m : Fin N → ℂ) (f_c T ν : ℝ) :
    scmCrossKernel x_m f_c T ν ν = (Matrix.diagonal x_m)ᴴ * Matrix.diagonal x_m := by
  rw [scmCrossKernel_def, sub_self, iciMatrix_zero, Matrix.mul_one, Matrix.mul_assoc,
    Matrix.mul_assoc (Matrix.diagonal x_m)ᴴ, ← Matrix.mul_assoc (Matrix.dftMatrix N),
    dftMatrix_mul_conjTranspose_self, Matrix.one_mul]

/-- Eqs. (70), (72): direct-target quadratic form simplifies to `‖X‖_F²`. -/
theorem delaySteering_quadForm_diag_eq_frobNormSq {N M : ℕ} (Δf f_c T_sym τ ν : ℝ)
    (X : Matrix (Fin N) (Fin M) ℂ) :
    star (delaySteering N Δf τ) ⬝ᵥ
        (∑ m : Fin M, ((‖dopplerSteering M f_c T_sym ν m‖ ^ 2 : ℝ) : ℂ) •
            ((Matrix.diagonal fun n : Fin N ↦ X n m)ᴴ *
              Matrix.diagonal fun n : Fin N ↦ X n m)).mulVec (delaySteering N Δf τ) =
      (frobNormSq X : ℂ) := by
  simp only [norm_dopplerSteering_apply, one_pow, Complex.ofReal_one, one_smul,
    Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal]
  rw [Matrix.sum_mulVec, dotProduct_sum]
  simp_rw [dotProduct, Matrix.mulVec_diagonal, Pi.star_apply]
  rw [Finset.sum_comm]
  simp only [frobNormSq_def, Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun n _ ↦ Finset.sum_congr rfl fun m _ ↦ ?_
  calc star (delaySteering N Δf τ n) * (star (X n m) * X n m * delaySteering N Δf τ n)
      = (star (delaySteering N Δf τ n) * delaySteering N Δf τ n) * (star (X n m) * X n m) := by
        ring
    _ = ((‖X n m‖ ^ 2 : ℝ) : ℂ) := by
        rw [star_mul_delaySteering_apply, one_mul, star_mul_self_complex]

/-- Direct-target contribution `R^{direct}` to the sample spatial covariance matrix (Eq. (72)). -/
noncomputable def scmDirectTerm {N M N_T K : ℕ} (N_R : ℕ) (wavelength spacing : ℝ)
    (f_T : Fin N_T → ℂ) (X : Matrix (Fin N) (Fin M) ℂ) (α : Fin K → ℂ)
    (θ : Fin K → ℝ) : Matrix (Fin N_R) (Fin N_R) ℂ :=
  (frobNormSq X : ℂ) • ∑ k : Fin K,
    (targetSpatialPower wavelength spacing f_T (α k) (θ k) : ℂ) •
      unconjOuterProd (star (ulaSteering N_R wavelength spacing (θ k)))
        (ulaSteering N_R wavelength spacing (θ k))

lemma scmDirectTerm_def {N M N_T K : ℕ} (N_R : ℕ) (wavelength spacing : ℝ)
    (f_T : Fin N_T → ℂ) (X : Matrix (Fin N) (Fin M) ℂ) (α : Fin K → ℂ) (θ : Fin K → ℝ) :
    scmDirectTerm N_R wavelength spacing f_T X α θ = (frobNormSq X : ℂ) • ∑ k : Fin K,
      (targetSpatialPower wavelength spacing f_T (α k) (θ k) : ℂ) •
        unconjOuterProd (star (ulaSteering N_R wavelength spacing (θ k)))
          (ulaSteering N_R wavelength spacing (θ k)) := by rfl

/-- Cross-target interference contribution `R^{cross}` to the SCM (Eq. (71)). -/
noncomputable def scmCrossTerm {N M N_T K : ℕ} (N_R : ℕ)
    (wavelength spacing f_c Δf T T_sym : ℝ) (f_T : Fin N_T → ℂ)
    (X : Matrix (Fin N) (Fin M) ℂ) (α : Fin K → ℂ) (τ ν θ : Fin K → ℝ) :
    Matrix (Fin N_R) (Fin N_R) ℂ :=
  ∑ k₁ : Fin K, ∑ k₂ ∈ Finset.univ.erase k₁,
    (star (α k₁) * α k₂ * star (ulaSteering N_T wavelength spacing (θ k₁) ⬝ᵥ f_T) *
      (ulaSteering N_T wavelength spacing (θ k₂) ⬝ᵥ f_T) *
      (star (delaySteering N Δf (τ k₁)) ⬝ᵥ (∑ m : Fin M,
        (dopplerSteering M f_c T_sym (ν k₁) m * star (dopplerSteering M f_c T_sym (ν k₂) m)) •
        scmCrossKernel (fun n : Fin N ↦ X n m) f_c T (ν k₁) (ν k₂)).mulVec
        (delaySteering N Δf (τ k₂)))) •
    unconjOuterProd (star (ulaSteering N_R wavelength spacing (θ k₁)))
      (ulaSteering N_R wavelength spacing (θ k₂))

lemma scmCrossTerm_def {N M N_T K : ℕ} (N_R : ℕ)
    (wavelength spacing f_c Δf T T_sym : ℝ) (f_T : Fin N_T → ℂ)
    (X : Matrix (Fin N) (Fin M) ℂ) (α : Fin K → ℂ) (τ ν θ : Fin K → ℝ) :
    scmCrossTerm N_R wavelength spacing f_c Δf T T_sym f_T X α τ ν θ =
      ∑ k₁ : Fin K, ∑ k₂ ∈ Finset.univ.erase k₁,
        (star (α k₁) * α k₂ * star (ulaSteering N_T wavelength spacing (θ k₁) ⬝ᵥ f_T) *
          (ulaSteering N_T wavelength spacing (θ k₂) ⬝ᵥ f_T) *
          (star (delaySteering N Δf (τ k₁)) ⬝ᵥ (∑ m : Fin M,
            (dopplerSteering M f_c T_sym (ν k₁) m *
              star (dopplerSteering M f_c T_sym (ν k₂) m)) •
            scmCrossKernel (fun n : Fin N ↦ X n m) f_c T (ν k₁) (ν k₂)).mulVec
            (delaySteering N Δf (τ k₂)))) •
        unconjOuterProd (star (ulaSteering N_R wavelength spacing (θ k₁)))
          (ulaSteering N_R wavelength spacing (θ k₂)) := by rfl

/-- Signal-noise cross-correlation term in the expansion of `spatialCovMatrix`. -/
noncomputable def scmNoiseCrossTerm {N M N_T N_R K : ℕ}
    (wavelength spacing f_c Δf T T_sym : ℝ) (f_T : Fin N_T → ℂ)
    (X : Matrix (Fin N) (Fin M) ℂ) (α : Fin K → ℂ) (τ ν θ : Fin K → ℝ)
    (Zbar : Fin M → Matrix (Fin N) (Fin N_R) ℂ) : Matrix (Fin N_R) (Fin N_R) ℂ :=
  ∑ m : Fin M,
    ((spaceFastTimeSlice wavelength spacing f_c Δf T T_sym f_T X α τ ν θ 0 m)ᴴ * Zbar m +
      (Zbar m)ᴴ * spaceFastTimeSlice wavelength spacing f_c Δf T T_sym f_T X α τ ν θ 0 m)

lemma scmNoiseCrossTerm_def {N M N_T N_R K : ℕ}
    (wavelength spacing f_c Δf T T_sym : ℝ) (f_T : Fin N_T → ℂ)
    (X : Matrix (Fin N) (Fin M) ℂ) (α : Fin K → ℂ) (τ ν θ : Fin K → ℝ)
    (Zbar : Fin M → Matrix (Fin N) (Fin N_R) ℂ) :
    scmNoiseCrossTerm wavelength spacing f_c Δf T T_sym f_T X α τ ν θ Zbar = ∑ m : Fin M,
      ((spaceFastTimeSlice wavelength spacing f_c Δf T T_sym f_T X α τ ν θ 0 m)ᴴ * Zbar m +
        (Zbar m)ᴴ *
          spaceFastTimeSlice wavelength spacing f_c Δf T T_sym f_T X α τ ν θ 0 m) := by rfl

/-- Pure noise covariance contribution `∑ m, Z̄_mᴴ Z̄_m` to the SCM. -/
def scmNoiseTerm {N M N_R : ℕ} (Zbar : Fin M → Matrix (Fin N) (Fin N_R) ℂ) :
    Matrix (Fin N_R) (Fin N_R) ℂ := spatialCovMatrix Zbar

lemma scmNoiseTerm_def {N M N_R : ℕ} (Zbar : Fin M → Matrix (Fin N) (Fin N_R) ℂ) :
    scmNoiseTerm Zbar = ∑ m : Fin M, (Zbar m)ᴴ * Zbar m := by
  rw [scmNoiseTerm, spatialCovMatrix_def]

private lemma signalSlice_conjTranspose_mul_eq {N M N_T N_R K : ℕ}
    (wavelength spacing f_c Δf T T_sym : ℝ) (f_T : Fin N_T → ℂ)
    (X : Matrix (Fin N) (Fin M) ℂ) (α : Fin K → ℂ) (τ ν θ : Fin K → ℝ) (m : Fin M) :
    (spaceFastTimeSlice wavelength spacing f_c Δf T T_sym f_T X α τ ν θ 0 m)ᴴ *
        spaceFastTimeSlice wavelength spacing f_c Δf T T_sym f_T X α τ ν θ 0 m =
      ∑ k₁ : Fin K, ∑ k₂ : Fin K,
        (star (α k₁) * α k₂ * star (ulaSteering N_T wavelength spacing (θ k₁) ⬝ᵥ f_T) *
          (ulaSteering N_T wavelength spacing (θ k₂) ⬝ᵥ f_T) *
          (dopplerSteering M f_c T_sym (ν k₁) m * star (dopplerSteering M f_c T_sym (ν k₂) m)) *
          (star (delaySteering N Δf (τ k₁)) ⬝ᵥ
            (scmCrossKernel (fun n ↦ X n m) f_c T (ν k₁) (ν k₂)).mulVec
              (delaySteering N Δf (τ k₂)))) •
        unconjOuterProd (star (ulaSteering N_R wavelength spacing (θ k₁)))
          (ulaSteering N_R wavelength spacing (θ k₂)) := by
  rw [spaceFastTimeSlice_def]
  simp only [Pi.zero_apply, add_zero, Matrix.conjTranspose_sum, Matrix.sum_mul]
  refine Finset.sum_congr rfl fun k₁ _ ↦ ?_; rw [Matrix.mul_sum]
  refine Finset.sum_congr rfl fun k₂ _ ↦ ?_
  rw [Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
    conjTranspose_unconjOuterProd_mul_unconjOuterProd, smul_smul]
  congr 1
  have hker :
      star ((iciMatrix N f_c T (ν k₁) * (Matrix.dftMatrix N)ᴴ *
          Matrix.diagonal fun n : Fin N ↦ X n m).mulVec (delaySteering N Δf (τ k₁))) ⬝ᵥ
        (iciMatrix N f_c T (ν k₂) * (Matrix.dftMatrix N)ᴴ *
          Matrix.diagonal fun n : Fin N ↦ X n m).mulVec (delaySteering N Δf (τ k₂)) =
      star (delaySteering N Δf (τ k₁)) ⬝ᵥ
        (scmCrossKernel (fun n ↦ X n m) f_c T (ν k₁) (ν k₂)).mulVec
          (delaySteering N Δf (τ k₂)) := by
    rw [Matrix.star_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul,
      ← Matrix.dotProduct_mulVec]
    congr 2
    simp only [scmCrossKernel_def, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (iciMatrix N f_c T (ν k₁))ᴴ, conjTranspose_iciMatrix_mul_iciMatrix]
  rw [hker]; simp only [star_mul, star_star]; ring

/-- Eqs. (67), (69)–(72): exact algebraic decomposition of the sample spatial covariance matrix. -/
theorem spatialCovMatrix_eq_scm_decomp {N M N_T N_R K : ℕ}
    (wavelength spacing f_c Δf T T_sym : ℝ) (f_T : Fin N_T → ℂ)
    (X : Matrix (Fin N) (Fin M) ℂ) (α : Fin K → ℂ) (τ ν θ : Fin K → ℝ)
    (Zbar : Fin M → Matrix (Fin N) (Fin N_R) ℂ) :
    spatialCovMatrix
        (spaceFastTimeSlice wavelength spacing f_c Δf T T_sym f_T X α τ ν θ Zbar) =
      scmDirectTerm N_R wavelength spacing f_T X α θ +
        scmCrossTerm N_R wavelength spacing f_c Δf T T_sym f_T X α τ ν θ +
        scmNoiseCrossTerm wavelength spacing f_c Δf T T_sym f_T X α τ ν θ Zbar +
        scmNoiseTerm Zbar := by
  let S : Fin M → Matrix (Fin N) (Fin N_R) ℂ :=
    fun m ↦ spaceFastTimeSlice wavelength spacing f_c Δf T T_sym f_T X α τ ν θ 0 m
  have hdecomp : spatialCovMatrix
      (spaceFastTimeSlice wavelength spacing f_c Δf T T_sym f_T X α τ ν θ Zbar) =
      (∑ m : Fin M, (S m)ᴴ * S m) +
        scmNoiseCrossTerm wavelength spacing f_c Δf T T_sym f_T X α τ ν θ Zbar +
        scmNoiseTerm Zbar := by
    rw [spatialCovMatrix_def, scmNoiseCrossTerm_def, scmNoiseTerm_def]
    simp_rw [show ∀ m, spaceFastTimeSlice wavelength spacing f_c Δf T T_sym f_T X α τ ν θ Zbar m =
      S m + Zbar m from fun m ↦ by simp [S, spaceFastTimeSlice_def]]
    simp_rw [Matrix.conjTranspose_add, Matrix.add_mul, Matrix.mul_add, Finset.sum_add_distrib]
    dsimp only [S]; abel
  rw [hdecomp]; congr 2
  let term : Fin K → Fin K → Matrix (Fin N_R) (Fin N_R) ℂ := fun k₁ k₂ ↦
    (star (α k₁) * α k₂ * star (ulaSteering N_T wavelength spacing (θ k₁) ⬝ᵥ f_T) *
      (ulaSteering N_T wavelength spacing (θ k₂) ⬝ᵥ f_T) *
      (star (delaySteering N Δf (τ k₁)) ⬝ᵥ (∑ m : Fin M, (dopplerSteering M f_c T_sym (ν k₁) m *
          star (dopplerSteering M f_c T_sym (ν k₂) m)) •
        scmCrossKernel (fun n : Fin N ↦ X n m) f_c T (ν k₁) (ν k₂)).mulVec
        (delaySteering N Δf (τ k₂)))) •
    unconjOuterProd (star (ulaSteering N_R wavelength spacing (θ k₁)))
      (ulaSteering N_R wavelength spacing (θ k₂))
  have hS : ∑ m : Fin M, (S m)ᴴ * S m = ∑ k₁ : Fin K, ∑ k₂ : Fin K, term k₁ k₂ := by
    simp_rw [S, signalSlice_conjTranspose_mul_eq]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k₁ _ ↦ ?_; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k₂ _ ↦ ?_; rw [← Finset.sum_smul]; congr 1
    simp only [Matrix.sum_mulVec, dotProduct_sum, Matrix.smul_mulVec, dotProduct_smul,
      smul_eq_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun m _ ↦ by ring
  rw [hS, show (∑ k₁ : Fin K, ∑ k₂ : Fin K, term k₁ k₂) =
      (∑ k : Fin K, term k k) + scmCrossTerm N_R wavelength spacing f_c Δf T T_sym f_T X α τ ν θ
    from by
      rw [scmCrossTerm_def, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun k₁ _ ↦
        (Finset.add_sum_erase Finset.univ (term k₁) (Finset.mem_univ k₁)).symm]
  congr 1; rw [scmDirectTerm_def, Finset.smul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_; simp only [term, smul_smul]; congr 1
  have hpow : star (α k) * α k * star (ulaSteering N_T wavelength spacing (θ k) ⬝ᵥ f_T) *
      (ulaSteering N_T wavelength spacing (θ k) ⬝ᵥ f_T) =
      (targetSpatialPower wavelength spacing f_T (α k) (θ k) : ℂ) := by
    calc _ = (star (α k) * α k) * (star (ulaSteering N_T wavelength spacing (θ k) ⬝ᵥ f_T) *
          (ulaSteering N_T wavelength spacing (θ k) ⬝ᵥ f_T)) := by ring
      _ = _ := by rw [star_mul_self_complex, star_mul_self_complex, targetSpatialPower_def,
          Complex.ofReal_mul]
  have hquad : star (delaySteering N Δf (τ k)) ⬝ᵥ
      (∑ m : Fin M, (dopplerSteering M f_c T_sym (ν k) m *
        star (dopplerSteering M f_c T_sym (ν k) m)) •
        scmCrossKernel (fun n : Fin N ↦ X n m) f_c T (ν k) (ν k)).mulVec
        (delaySteering N Δf (τ k)) = (frobNormSq X : ℂ) := by
    rcases eq_or_ne N 0 with rfl | hN
    · simp [frobNormSq_def, dotProduct]
    · have : NeZero N := ⟨hN⟩
      simp_rw [mul_star_self_complex, scmCrossKernel_self]
      exact delaySteering_quadForm_diag_eq_frobNormSq Δf f_c T_sym (τ k) (ν k) X
  rw [hpow, hquad, mul_comm]

end Papers.arxiv_2103_15694

end

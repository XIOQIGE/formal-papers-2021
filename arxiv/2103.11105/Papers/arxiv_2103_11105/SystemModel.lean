module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Yun Chen, Da Chen, and Tao Jiang, "Beam-Squint Mitigating for Reconfigurable Intelligent Surface
Aided Wideband MmWave Communications", arXiv:2103.11105 (v1), https://arxiv.org/abs/2103.11105.
Original paper copyright (c) 2021 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical definitions,
statements, and proofs translated and formalized in Lean 4; no endorsement by the original
authors is implied. See README.md. -/

public import Papers.arxiv_2103_11105.Defs
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Probability.Independence.Integration
import Mathlib.Tactic
import TauCeti.Probability.Distributions.Exponential.Basic

/-!
# Wideband RIS System and Channel Model Properties

Proves algebraic, geometric, and norm identities for the wideband OFDM RIS system and channel
model defined in `Papers.arxiv_2103_11105.Defs` under standard Lean axioms, corresponding to
Sections II and III.A (`\eqref{2.1}`–`\eqref{3.}`) of `arXiv:2103.11105v1`.
-/

public section

open scoped Matrix ComplexConjugate
open PaperLib

namespace Papers.arxiv_2103_11105

/-! ### 1. OFDM Subcarrier Frequency Grid -/

/-- At zero bandwidth, every subcarrier frequency equals the central carrier frequency. -/
@[simp]
theorem subcarrierFreq_zero_bw (fc : ℝ) (K : ℕ) (k : Fin K) :
    subcarrierFreq fc 0 K k = fc := by
  simp [subcarrierFreq_def]

/-- Symmetric subcarriers `k` and `k.rev` average to the central carrier frequency `fc`. -/
theorem subcarrierFreq_add_rev (fc fs : ℝ) (K : ℕ) (k : Fin K) :
    subcarrierFreq fc fs K k + subcarrierFreq fc fs K k.rev = 2 * fc := by
  rw [subcarrierFreq_def, subcarrierFreq_def, Fin.val_rev, Nat.cast_sub k.2]
  push_cast; ring

/-- The sum of all subcarrier frequencies over `Fin K` equals `K * fc`. -/
theorem sum_subcarrierFreq (fc fs : ℝ) (K : ℕ) :
    ∑ k : Fin K, subcarrierFreq fc fs K k = (K : ℝ) * fc := by
  have hrev : ∑ k : Fin K, subcarrierFreq fc fs K k.rev = ∑ k : Fin K, subcarrierFreq fc fs K k :=
    Fintype.sum_bijective Fin.rev Fin.rev_involutive.bijective _ _ (fun _ ↦ rfl)
  have hpair : ∑ k : Fin K, (subcarrierFreq fc fs K k + subcarrierFreq fc fs K k.rev) =
      (K : ℝ) * (2 * fc) := by simp [subcarrierFreq_add_rev]
  rw [Finset.sum_add_distrib, hrev] at hpair
  linarith

/-- For `0 < K`, the arithmetic mean of all subcarrier frequencies equals `fc`. -/
theorem mean_subcarrierFreq (fc fs : ℝ) {K : ℕ} (hK : 0 < K) :
    (1 / (K : ℝ)) * ∑ k : Fin K, subcarrierFreq fc fs K k = fc := by
  rw [sum_subcarrierFreq]
  have hK0 : (K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hK.ne'
  field_simp

/-- Subcarrier frequencies are strictly increasing in the subcarrier index when `0 < fs`. -/
theorem subcarrierFreq_strictMono (fc : ℝ) {fs : ℝ} (hfs : 0 < fs) (K : ℕ) :
    StrictMono (subcarrierFreq fc fs K) := by
  intro i j hij
  rw [subcarrierFreq_def, subcarrierFreq_def]
  have hstep : 0 < fs / (K : ℝ) := div_pos hfs (Nat.cast_pos.mpr (Nat.zero_lt_of_lt j.2))
  have hijR : (i.1 : ℝ) < (j.1 : ℝ) := Nat.cast_lt.mpr hij
  nlinarith

/-- Every subcarrier frequency lies strictly inside `(fc - fs / 2, fc + fs / 2)` when `0 < fs`. -/
theorem subcarrierFreq_mem_Ioo (fc : ℝ) {fs : ℝ} (hfs : 0 < fs) (K : ℕ) (k : Fin K) :
    subcarrierFreq fc fs K k ∈ Set.Ioo (fc - fs / 2) (fc + fs / 2) := by
  rw [subcarrierFreq_def, Set.mem_Ioo]
  have hKpos : (0 : ℝ) < K := Nat.cast_pos.mpr (Nat.zero_lt_of_lt k.2)
  have hk0 : (0 : ℝ) ≤ k.1 := Nat.cast_nonneg k.1
  have hk1 : (k.1 : ℝ) + 1 ≤ K := by exact_mod_cast k.2
  have hdiv : 0 < fs / (K : ℝ) := div_pos hfs hKpos
  have hK0 : (K : ℝ) ≠ 0 := hKpos.ne'
  constructor
  · have hmul := mul_lt_mul_of_pos_left (by linarith : -((K : ℝ) / 2) < (k.1 : ℝ) - ((K : ℝ) -
    1) / 2) hdiv
    have hsimp : (fs / (K : ℝ)) * -((K : ℝ) / 2) = -(fs / 2) := by field_simp
    linarith
  · have hmul := mul_lt_mul_of_pos_left (by linarith : (k.1 : ℝ) - ((K : ℝ) -
    1) / 2 < (K : ℝ) / 2) hdiv
    have hsimp : (fs / (K : ℝ)) * ((K : ℝ) / 2) = fs / 2 := by field_simp
    linarith

/-- On an odd subcarrier grid `K = 2 * m + 1`, the middle subcarrier `m` equals `fc`. -/
theorem subcarrierFreq_mid_of_odd (fc fs : ℝ) (m : ℕ) :
    subcarrierFreq fc fs (2 * m + 1) ⟨m, by omega⟩ = fc := by
  rw [subcarrierFreq_def]; push_cast; ring

/-! ### 2. Spatial Angles and Propagation Delay -/

/-- Canceling the speed of light `c ≠ 0` identifies `spatialAnglePhysical` with `spatialAngle`. -/
theorem spatialAnglePhysical_eq {c : ℝ} (hc : c ≠ 0) (fc f θ : ℝ) :
    spatialAnglePhysical c fc f θ = spatialAngle fc f θ := by
  rw [spatialAnglePhysical_def, halfWavelength_def, spatialAngle_def]; field_simp

/-- At `fc ≠ 0`, the central-frequency spatial angle reduces to $\frac{1}{2}\sin(\theta)$. -/
theorem spatialAngle_center {fc : ℝ} (hfc : fc ≠ 0) (θ : ℝ) :
    spatialAngle fc fc θ = (1 / 2) * Real.sin θ := by
  rw [spatialAngle_def]; field_simp

/-- The arithmetic mean of subcarrier spatial angles equals the central-subcarrier angle. -/
theorem mean_spatialAngle (fc fs θ : ℝ) {K : ℕ} (hK : 0 < K) :
    (1 / (K : ℝ)) * ∑ k : Fin K, spatialAngle fc (subcarrierFreq fc fs K k) θ =
      spatialAngle fc fc θ := by
  simp only [spatialAngle_def, ← Finset.sum_mul, ← Finset.sum_div]
  rw [sum_subcarrierFreq]
  have hK0 : (K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hK.ne'
  field_simp

/-- The propagation delay phase factor $e^{-j 2\pi \tau f}$ has unit modulus. -/
@[simp]
theorem norm_delayComponent (τ f : ℝ) : ‖delayComponent τ f‖ = 1 := by
  rw [delayComponent_def, ← neg_mul, ← Complex.ofReal_neg, Complex.norm_exp_ofReal_mul_I]

/-- The propagation delay phase factor $e^{-j 2\pi \tau f}$ is nonzero. -/
theorem delayComponent_ne_zero (τ f : ℝ) : delayComponent τ f ≠ 0 := by
  rw [delayComponent_def]; exact Complex.exp_ne_zero _

/-! ### 3. Normalized ULA Array Response Vectors -/

/-- Each entry of $\mathbf{a}_N(\phi)$ has squared modulus $1 / N$. -/
theorem norm_ulaVec_sq (N : ℕ) (φ : ℝ) (n : Fin N) : ‖ulaVec N φ n‖ ^ 2 = (N : ℝ)⁻¹ := by
  rw [ulaVec_apply, norm_mul, Complex.norm_real, Complex.norm_exp_ofReal_mul_I, mul_one,
    Real.norm_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg N)), inv_pow,
    Real.sq_sqrt (Nat.cast_nonneg N)]

/-- The ULA steering vector has unit squared Euclidean norm when $0 < N$. -/
theorem sum_norm_ulaVec_sq {N : ℕ} (hN : 0 < N) (φ : ℝ) : ∑ n : Fin N, ‖ulaVec N φ n‖ ^ 2 = 1 := by
  simp only [norm_ulaVec_sq N, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  exact mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hN.ne')

/-- Matrix inner product identity $\mathbf{a}_N^*(\phi) \mathbf{a}_N(\phi) = \mathbf{I}_1$
for $0 < N$. -/
theorem ulaCol_conjTranspose_mul_self {N : ℕ} (hN : 0 < N) (φ : ℝ) :
    (ulaCol N φ)ᴴ * ulaCol N φ = 1 := by
  ext i j; fin_cases i; fin_cases j
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, ulaCol_apply,
    ulaVec_eq_smul_steeringVector, Pi.smul_apply, smul_eq_mul, Matrix.one_apply_eq]
  have hterm (n : Fin N) :
      star ((((Real.sqrt N)⁻¹ : ℝ) : ℂ) * InformationTheory.steeringVector (-2 * φ) N n) *
        ((((Real.sqrt N)⁻¹ : ℝ) : ℂ) * InformationTheory.steeringVector (-2 * φ) N n) =
      (((N : ℝ)⁻¹ : ℝ) : ℂ) := by
    have hinv : (((Real.sqrt N)⁻¹ : ℝ) : ℂ) * (((Real.sqrt N)⁻¹ : ℝ) : ℂ) =
        (((N : ℝ)⁻¹ : ℝ) : ℂ) := by
      rw [← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt (Nat.cast_nonneg N)]
    have hsqrt_star : star (((Real.sqrt N)⁻¹ : ℝ) : ℂ) = (((Real.sqrt N)⁻¹ : ℝ) : ℂ) := by
      simp
    calc
      star ((((Real.sqrt N)⁻¹ : ℝ) : ℂ) * InformationTheory.steeringVector (-2 * φ) N n) *
          ((((Real.sqrt N)⁻¹ : ℝ) : ℂ) * InformationTheory.steeringVector (-2 * φ) N n)
        = ((((Real.sqrt N)⁻¹ : ℝ) : ℂ) * (((Real.sqrt N)⁻¹ : ℝ) : ℂ)) *
            (star (InformationTheory.steeringVector (-2 * φ) N n) *
              InformationTheory.steeringVector (-2 * φ) N n) := by
          rw [star_mul, hsqrt_star]; ring
      _ = (((N : ℝ)⁻¹ : ℝ) : ℂ) := by
          rw [hinv, InformationTheory.star_mul_steeringVector, mul_one]
  simp only [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    ← Complex.ofReal_natCast, ← Complex.ofReal_mul]
  rw [mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hN.ne'), Complex.ofReal_one]

/-- In `EuclideanSpace ℂ (Fin N)`, the ULA steering vector has unit norm when `0 < N`. -/
theorem norm_toLp_ulaVec {N : ℕ} (hN : 0 < N) (φ : ℝ) : ‖WithLp.toLp 2 (ulaVec N φ)‖ = 1 := by
  have hsq : ‖WithLp.toLp 2 (ulaVec N φ)‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq]; exact sum_norm_ulaVec_sq hN φ
  nlinarith [norm_nonneg (WithLp.toLp 2 (ulaVec N φ))]

/-! ### 4. RIS Phase Shift Matrices and Constant-Modulus Property -/

/-- Each entry of the RIS reflection vector has unit modulus. -/
theorem norm_risPhaseVec {M : ℕ} (φ : Fin M → ℝ) (m : Fin M) : ‖risPhaseVec φ m‖ = 1 :=
  Complex.norm_exp_ofReal_mul_I (φ m)

/-- Adding RIS phase vectors corresponds to multiplying their diagonal phase shift matrices. -/
theorem risPhaseMatrix_add {M : ℕ} (φ₁ φ₂ : Fin M → ℝ) :
    risPhaseMatrix (fun m ↦ φ₁ m + φ₂ m) = risPhaseMatrix φ₂ * risPhaseMatrix φ₁ := by
  rw [show (fun m ↦ φ₁ m + φ₂ m) = φ₂ + φ₁ from funext fun m ↦ add_comm _ _]
  exact InformationTheory.phaseShiftDiag_add φ₂ φ₁

/-- Conjugate transpose of a diagonal RIS phase shift matrix negates every element phase. -/
theorem risPhaseMatrix_conjTranspose {M : ℕ} (φ : Fin M → ℝ) :
    (risPhaseMatrix φ)ᴴ = risPhaseMatrix (fun m ↦ -(φ m)) :=
  InformationTheory.phaseShiftDiag_conjTranspose φ

/-- Every phase-parametrized RIS matrix satisfies the diagonal constant-modulus constraint. -/
theorem isUnitModulusDiag_risPhaseMatrix {M : ℕ} (φ : Fin M → ℝ) :
    IsUnitModulusDiag (risPhaseMatrix φ) :=
  InformationTheory.isUnimodularDiag_phaseShiftDiag φ

/-- The identity RIS matrix satisfies the diagonal constant-modulus constraint. -/
theorem isUnitModulusDiag_one (M : ℕ) : IsUnitModulusDiag (1 : Matrix (Fin M) (Fin M) ℂ) :=
  InformationTheory.isUnimodularDiag_one

/-- The product of two diagonal unit-modulus RIS matrices is diagonal with unit-modulus entries. -/
theorem isUnitModulusDiag_mul {M : ℕ} {Φ₂ Φ₁ : Matrix (Fin M) (Fin M) ℂ}
    (h₂ : IsUnitModulusDiag Φ₂) (h₁ : IsUnitModulusDiag Φ₁) :
    IsUnitModulusDiag (Φ₂ * Φ₁) :=
  h₂.mul h₁

/-- Every diagonal unit-modulus RIS matrix belongs to the complex unitary group $U(M)$. -/
theorem IsUnitModulusDiag.mem_unitaryGroup {M : ℕ} {Φ : Matrix (Fin M) (Fin M) ℂ}
    (hΦ : IsUnitModulusDiag Φ) : Φ ∈ Matrix.unitaryGroup (Fin M) ℂ :=
  Matrix.mem_unitaryGroup_iff.mpr hΦ.mul_conjTranspose

/-- Every phase-parametrized RIS matrix belongs to the complex unitary group $U(M)$. -/
theorem risPhaseMatrix_mem_unitaryGroup {M : ℕ} (φ : Fin M → ℝ) :
    risPhaseMatrix φ ∈ Matrix.unitaryGroup (Fin M) ℂ :=
  (isUnitModulusDiag_risPhaseMatrix φ).mem_unitaryGroup

/-- Every diagonal unit-modulus RIS matrix is realized by a real phase vector via `Complex.arg`. -/
theorem exists_phase_eq_of_isUnitModulusDiag {M : ℕ} {Φ : Matrix (Fin M) (Fin M) ℂ}
    (hΦ : IsUnitModulusDiag Φ) : ∃ φ : Fin M → ℝ, Φ = risPhaseMatrix φ :=
  (InformationTheory.isUnimodularDiag_iff_exists_phaseShiftDiag Φ).mp hΦ

/-- A square complex matrix satisfies `IsUnitModulusDiag Φ` iff it is diagonal and in $U(M)$. -/
theorem isUnitModulusDiag_iff_diagonal_and_mem_unitaryGroup {M : ℕ}
    (Φ : Matrix (Fin M) (Fin M) ℂ) :
    IsUnitModulusDiag Φ ↔
      Φ = Matrix.diagonal (fun m ↦ Φ m m) ∧ Φ ∈ Matrix.unitaryGroup (Fin M) ℂ := by
  refine ⟨fun hΦ ↦ ⟨?_, hΦ.mem_unitaryGroup⟩, fun ⟨hdiag, hunit⟩ ↦
    (InformationTheory.isUnimodularDiag_iff Φ).mpr ⟨?_, ?_⟩⟩
  · ext i j
    by_cases hij : i = j
    · subst hij; simp
    · simp [hij, hΦ.off_diag hij]
  · intro m
    have hrow := congrFun (congrFun (Matrix.mem_unitaryGroup_iff.mp hunit) m) m
    rw [Matrix.mul_apply, Finset.sum_eq_single m] at hrow
    · change Φ m m * (starRingEnd ℂ) (Φ m m) = (1 : Matrix (Fin M) (Fin M) ℂ) m m at hrow
      rw [Matrix.one_apply_eq, Complex.mul_conj, Complex.normSq_eq_norm_sq] at hrow
      have hsq : ‖Φ m m‖ ^ 2 = 1 := by exact_mod_cast hrow
      nlinarith [norm_nonneg (Φ m m)]
    · intro k _ hkm
      have h0 : Φ m k = 0 := by rw [hdiag, Matrix.diagonal_apply_ne _ hkm.symm]
      rw [h0, zero_mul]
    · intro hm; exact False.elim (hm (Finset.mem_univ m))
  · intro i j hij; rw [hdiag, Matrix.diagonal_apply_ne _ hij]

/-! ### 5. BS–RIS and RIS–User Wideband Channels -/

/-- Gram matrix factorization of the BS–RIS LoS channel for $0 < N$. -/
theorem bsRisChannel_mul_conjTranspose (M : ℕ) {N : ℕ} (hN : 0 < N)
    (αBR βBR : ℂ) (φBR ψBR : ℝ) :
    bsRisChannel M N αBR βBR φBR ψBR * (bsRisChannel M N αBR βBR φBR ψBR)ᴴ =
      (((M : ℝ) * (N : ℝ) * ‖αBR‖ ^ 2 * ‖βBR‖ ^ 2 : ℝ) : ℂ) •
        (ulaCol M φBR * (ulaCol M φBR)ᴴ) := by
  rw [bsRisChannel_def, Matrix.conjTranspose_smul, Matrix.conjTranspose_mul,
    Matrix.conjTranspose_conjTranspose, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
  have hassoc : (ulaCol M φBR * (ulaCol N ψBR)ᴴ) * (ulaCol N ψBR * (ulaCol M φBR)ᴴ) =
      ulaCol M φBR * ((ulaCol N ψBR)ᴴ * ulaCol N ψBR) * (ulaCol M φBR)ᴴ := by
    simp only [Matrix.mul_assoc]
  rw [hassoc, ulaCol_conjTranspose_mul_self hN ψBR, Matrix.mul_one]
  congr 1
  have hsqrt : (((Real.sqrt (M * N) : ℝ) : ℂ)) * star (((Real.sqrt (M * N) : ℝ) : ℂ)) =
      (((M : ℝ) * (N : ℝ) : ℝ) : ℂ) := by
    rw [Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul,
      Real.mul_self_sqrt (by positivity)]
  calc
    (((Real.sqrt (M * N) : ℝ) : ℂ) * αBR * βBR) *
        star (((Real.sqrt (M * N) : ℝ) : ℂ) * αBR * βBR)
      = ((((Real.sqrt (M * N) : ℝ) : ℂ)) * star (((Real.sqrt (M * N) : ℝ) : ℂ))) *
          (αBR * star αBR) * (βBR * star βBR) := by
        simp only [star_mul]; ring
    _ = (((M : ℝ) * (N : ℝ) * ‖αBR‖ ^ 2 * ‖βBR‖ ^ 2 : ℝ) : ℂ) := by
        rw [hsqrt]
        simp only [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
        push_cast; ring

/-- A single-path NLoS RIS–user channel (`L = 1`) coincides with the LoS RIS–user channel. -/
theorem nlosUserChannel_one_eq_losUserChannel (M : ℕ) (α β : ℂ) (φ : ℝ) :
    nlosUserChannel M 1 (fun _ ↦ α) (fun _ ↦ β) (fun _ ↦ φ) = losUserChannel M α β φ := by
  rw [nlosUserChannel_def, losUserChannel_def]; simp [smul_smul, mul_assoc]

/-! ### 6. MRT Beamforming and Achievable Sum Rate -/

/-- The squared Euclidean norm of a row vector is nonnegative. -/
theorem rowNormSq_nonneg {N : ℕ} (g : Matrix (Fin 1) (Fin N) ℂ) : 0 ≤ rowNormSq g :=
  Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

/-- `rowNormSq g` equals the squared norm of `g 0` in `EuclideanSpace ℂ (Fin N)`. -/
theorem rowNormSq_eq_norm_toLp_sq {N : ℕ} (g : Matrix (Fin 1) (Fin N) ℂ) :
    rowNormSq g = ‖WithLp.toLp 2 (g 0)‖ ^ 2 := by
  rw [rowNormSq_def, EuclideanSpace.norm_sq_eq]

/-- Entry identity $(g g^*)_{0,0} = \mathrm{rowNormSq}(g)$ for any row vector $g$. -/
theorem mul_conjTranspose_eq_rowNormSq {N : ℕ} (g : Matrix (Fin 1) (Fin N) ℂ) :
    (g * gᴴ) 0 0 = ((rowNormSq g : ℝ) : ℂ) := by
  rw [Matrix.mul_apply, rowNormSq_def, Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  simp only [Matrix.conjTranspose_apply, Complex.star_def, Complex.mul_conj,
    Complex.normSq_eq_norm_sq]

/-- Real part identity `((g * gᴴ) 0 0).re = rowNormSq g`. -/
theorem re_mul_conjTranspose_eq_rowNormSq {N : ℕ} (g : Matrix (Fin 1) (Fin N) ℂ) :
    ((g * gᴴ) 0 0).re = rowNormSq g := by
  rw [mul_conjTranspose_eq_rowNormSq, Complex.ofReal_re]

/-- When `0 ≤ P` and `rowNormSq g ≠ 0`, the MRT beamformer has transmit power `P`. -/
theorem mrtBeamformer_power {N : ℕ} {P : ℝ} (hP : 0 ≤ P) {g : Matrix (Fin 1) (Fin N) ℂ}
    (hg : rowNormSq g ≠ 0) : ∑ n : Fin N, ‖mrtBeamformer P g n 0‖ ^ 2 = P := by
  rw [mrtBeamformer_def]
  have hpos : 0 < rowNormSq g := lt_of_le_of_ne (rowNormSq_nonneg g) hg.symm
  have hscale : 0 ≤ Real.sqrt P / Real.sqrt (rowNormSq g) :=
    div_nonneg (Real.sqrt_nonneg P) (Real.sqrt_pos.mpr hpos).le
  simp only [Matrix.smul_apply, Matrix.conjTranspose_apply, smul_eq_mul, norm_mul,
    Complex.norm_real, norm_star, Real.norm_of_nonneg hscale, mul_pow, ← Finset.mul_sum]
  rw [← rowNormSq_def g, div_pow, Real.sq_sqrt hP, Real.sq_sqrt (rowNormSq_nonneg g)]
  field_simp

/-- MRT beamforming achieves exact effective received signal power $P \|\mathbf{g}_k\|_2^2$. -/
theorem mrtBeamformer_received_power {N : ℕ} {P : ℝ} (hP : 0 ≤ P)
    (g : Matrix (Fin 1) (Fin N) ℂ) : ‖(g * mrtBeamformer P g) 0 0‖ ^ 2 = P * rowNormSq g := by
  rw [mrtBeamformer_def, Matrix.mul_smul, Matrix.smul_apply, smul_eq_mul,
    mul_conjTranspose_eq_rowNormSq, norm_mul, Complex.norm_real, Complex.norm_real,
    mul_pow, Real.norm_eq_abs, sq_abs, Real.norm_of_nonneg (rowNormSq_nonneg g),
    div_pow, Real.sq_sqrt hP, Real.sq_sqrt (rowNormSq_nonneg g)]
  by_cases hg : rowNormSq g = 0
  · simp [hg]
  · field_simp

/-- Noiseless received signal squared modulus under MRT beamforming equals
$P \|\mathbf{h}_{\mathrm{Ru}} \mathbf{\Phi} \mathbf{H}_{\mathrm{BR}}\|_2^2 |s|^2$. -/
theorem receivedSignal_power_mrt {M N : ℕ} {P : ℝ} (hP : 0 ≤ P)
    (hRu : Matrix (Fin 1) (Fin M) ℂ) (Φ : Matrix (Fin M) (Fin M) ℂ)
    (HBR : Matrix (Fin M) (Fin N) ℂ) (s : ℂ) :
    ‖receivedSignal hRu Φ HBR (mrtBeamformer P (hRu * Φ * HBR)) s 0‖ ^ 2 =
      P * rowNormSq (hRu * Φ * HBR) * ‖s‖ ^ 2 := by
  rw [receivedSignal_def, add_zero, norm_mul, mul_pow, mrtBeamformer_received_power hP]

/-- Entrywise identification of `mrtBeamformer P g` with
`ProbabilityTheory.mrtBeamformer (WithLp.toLp 2 (star (g 0)))` scaled by $\sqrt{P}$. -/
theorem mrtBeamformer_eq_sqrt_smul_euclideanMrtBeamformer {N : ℕ} (P : ℝ)
    (g : Matrix (Fin 1) (Fin N) ℂ) (n : Fin N) :
    mrtBeamformer P g n 0 =
      ((Real.sqrt P : ℝ) : ℂ) *
        ProbabilityTheory.mrtBeamformer (WithLp.toLp 2 (star (g 0))) n := by
  have hnorm : ‖WithLp.toLp 2 (star (g 0))‖ = Real.sqrt (rowNormSq g) := by
    have hsq : ‖WithLp.toLp 2 (star (g 0))‖ ^ 2 = rowNormSq g := by
      rw [EuclideanSpace.norm_sq_eq, rowNormSq_def]
      exact Finset.sum_congr rfl fun i _ ↦ by simp
    rw [← hsq, Real.sqrt_sq (norm_nonneg _)]
  rw [mrtBeamformer_def, ProbabilityTheory.mrtBeamformer_def, hnorm]
  simp only [Matrix.smul_apply, Matrix.conjTranspose_apply, smul_eq_mul, PiLp.smul_apply,
    Pi.star_apply, div_eq_mul_inv, Complex.ofReal_mul, mul_assoc]

/-- Subcarrier achievable rate is nonnegative whenever $0 \le P$ and $0 < \sigma_n^2$. -/
theorem subcarrierRate_nonneg {N : ℕ} {P σSq : ℝ} (hP : 0 ≤ P) (hσ : 0 < σSq)
    (g : Matrix (Fin 1) (Fin N) ℂ) : 0 ≤ subcarrierRate P σSq g := by
  rw [subcarrierRate_def]
  apply Real.logb_nonneg (by norm_num)
  linarith [mul_nonneg (div_nonneg hP hσ.le) (rowNormSq_nonneg g)]

/-- Subcarrier achievable rate is monotone in the effective channel squared norm. -/
theorem subcarrierRate_mono {N : ℕ} {P σSq : ℝ} (hP : 0 ≤ P) (hσ : 0 < σSq)
    {g₁ g₂ : Matrix (Fin 1) (Fin N) ℂ} (h : rowNormSq g₁ ≤ rowNormSq g₂) :
    subcarrierRate P σSq g₁ ≤ subcarrierRate P σSq g₂ := by
  rw [subcarrierRate_def, subcarrierRate_def]
  apply Real.logb_le_logb_of_le (by norm_num)
  · linarith [mul_nonneg (div_nonneg hP hσ.le) (rowNormSq_nonneg g₁)]
  · linarith [mul_le_mul_of_nonneg_left h (div_nonneg hP hσ.le)]

/-- Wideband achievable sum rate is nonnegative whenever $0 \le P$ and $0 < \sigma_n^2$. -/
theorem sumRate_nonneg (K M N : ℕ) {P σSq : ℝ} (hP : 0 ≤ P) (hσ : 0 < σSq)
    (hRu : Fin K → Matrix (Fin 1) (Fin M) ℂ) (Φ : Matrix (Fin M) (Fin M) ℂ)
    (HBR : Fin K → Matrix (Fin M) (Fin N) ℂ) : 0 ≤ sumRate K M N P σSq hRu Φ HBR := by
  rw [sumRate_def]
  refine mul_nonneg (by positivity) (Finset.sum_nonneg fun k _ ↦ subcarrierRate_nonneg hP hσ _)

/-- Wideband achievable sum rate is monotone in the per-subcarrier effective channel norms. -/
theorem sumRate_mono (K M N : ℕ) {P σSq : ℝ} (hP : 0 ≤ P) (hσ : 0 < σSq)
    (hRu₁ hRu₂ : Fin K → Matrix (Fin 1) (Fin M) ℂ) (Φ₁ Φ₂ : Matrix (Fin M) (Fin M) ℂ)
    (HBR₁ HBR₂ : Fin K → Matrix (Fin M) (Fin N) ℂ)
    (h : ∀ k : Fin K, rowNormSq (hRu₁ k * Φ₁ * HBR₁ k) ≤ rowNormSq (hRu₂ k * Φ₂ * HBR₂ k)) :
    sumRate K M N P σSq hRu₁ Φ₁ HBR₁ ≤ sumRate K M N P σSq hRu₂ Φ₂ HBR₂ := by
  rw [sumRate_def, sumRate_def]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  exact Finset.sum_le_sum fun k _ ↦ subcarrierRate_mono hP hσ (h k)

/-! ### 7. Stochastic Noise and Received-Signal Second Moments -/

section Stochastic

open MeasureTheory _root_.ProbabilityTheory PaperLib.ProbabilityTheory

/-- Squared modulus of complex scalar Rayleigh noise `n ~ 𝒞𝒩(0, σSq)` is integrable when
`0 < σSq`. -/
theorem noise_normSq_integrable_rayleigh {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {n : Ω → ℂ} {σSq : ℝ} (hn : HasLaw n (complexScalarRayleighLaw σSq) μ) (hσ : 0 < σSq) :
    Integrable (fun ω ↦ ‖n ω‖ ^ 2) μ := by
  have : IsProbabilityMeasure (expMeasure σSq⁻¹) :=
    isProbabilityMeasure_expMeasure (inv_pos.mpr hσ)
  have hexp : Integrable (id : ℝ → ℝ) (expMeasure σSq⁻¹) :=
    (TauCeti.Probability.memLp_id_expMeasure (inv_pos.mpr hσ)).integrable one_le_two
  rw [← map_norm_sq_complexScalarRayleighLaw hσ] at hexp
  have hlaw : Integrable (fun z : ℂ ↦ ‖z‖ ^ 2) (complexScalarRayleighLaw σSq) :=
    (integrable_map_measure continuous_id.aestronglyMeasurable
      (continuous_norm.pow 2).measurable.aemeasurable).mp hexp
  exact hn.integrable_comp hlaw

/-- Complex scalar Rayleigh noise `n ~ 𝒞𝒩(0, σSq)` has second moment `𝔼[‖n‖²] = σSq`. -/
theorem noise_secondMoment_rayleigh {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {n : Ω → ℂ} {σSq : ℝ} (hn : HasLaw n (complexScalarRayleighLaw σSq) μ) (hσ : 0 < σSq) :
    ∫ ω, ‖n ω‖ ^ 2 ∂μ = σSq := by
  have hsq_meas : Measurable (fun z : ℂ ↦ ‖z‖ ^ 2) := (continuous_norm.pow 2).measurable
  calc
    ∫ ω, ‖n ω‖ ^ 2 ∂μ = ∫ z : ℂ, ‖z‖ ^ 2 ∂(Measure.map n μ) :=
      (integral_map hn.aemeasurable hsq_meas.aestronglyMeasurable).symm
    _ = ∫ z : ℂ, ‖z‖ ^ 2 ∂(complexScalarRayleighLaw σSq) := by rw [hn.map_eq]
    _ = ∫ x : ℝ, x ∂((complexScalarRayleighLaw σSq).map (fun z : ℂ ↦ ‖z‖ ^ 2)) :=
      (integral_map hsq_meas.aemeasurable continuous_id.aestronglyMeasurable).symm
    _ = ∫ x : ℝ, x ∂(expMeasure σSq⁻¹) := by rw [map_norm_sq_complexScalarRayleighLaw hσ]
    _ = (σSq⁻¹)⁻¹ := TauCeti.Probability.integral_id_expMeasure (inv_pos.mpr hσ)
    _ = σSq := inv_inv σSq

/-- For independent unit-power zero-mean symbol `s` and complex scalar Rayleigh noise
`n ~ 𝒞𝒩(0, σSq)`, the MRT received signal has second moment `P * ‖g‖₂² + σSq`. -/
theorem receivedSignal_secondMoment_mrt {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {M N : ℕ} {P σSq : ℝ} (hP : 0 ≤ P) (hσ : 0 < σSq)
    (hRu : Matrix (Fin 1) (Fin M) ℂ) (Φ : Matrix (Fin M) (Fin M) ℂ)
    (HBR : Matrix (Fin M) (Fin N) ℂ) {s n : Ω → ℂ}
    (hindep : IndepFun s n μ)
    (hs_meas : AEStronglyMeasurable s μ)
    (hs_sq_int : Integrable (fun ω ↦ ‖s ω‖ ^ 2) μ)
    (hs_mean : ∫ ω, s ω ∂μ = 0)
    (hs_sq_mean : ∫ ω, ‖s ω‖ ^ 2 ∂μ = 1)
    (hn : HasLaw n (complexScalarRayleighLaw σSq) μ) :
    ∫ ω, ‖receivedSignal hRu Φ HBR (mrtBeamformer P (hRu * Φ * HBR)) (s ω) (n ω)‖ ^ 2 ∂μ =
      P * rowNormSq (hRu * Φ * HBR) + σSq := by
  let g := hRu * Φ * HBR
  let c : ℂ := (g * mrtBeamformer P g) 0 0
  have hc_sq : ‖c‖ ^ 2 = P * rowNormSq g := mrtBeamformer_received_power hP g
  have hn_sq_int : Integrable (fun ω ↦ ‖n ω‖ ^ 2) μ := noise_normSq_integrable_rayleigh hn hσ
  have hn_sq_mean : ∫ ω, ‖n ω‖ ^ 2 ∂μ = σSq := noise_secondMoment_rayleigh hn hσ
  have hn_meas : AEStronglyMeasurable n μ := hn.aemeasurable.aestronglyMeasurable
  have hs_lp : MemLp s 2 μ := (memLp_two_iff_integrable_sq_norm hs_meas).mpr hs_sq_int
  have hsn_conj_meas : AEStronglyMeasurable (fun ω ↦ star (n ω)) μ :=
    continuous_star.comp_aestronglyMeasurable hn_meas
  have hn_conj_lp : MemLp (fun ω ↦ star (n ω)) 2 μ := by
    refine (memLp_two_iff_integrable_sq_norm hsn_conj_meas).mpr ?_
    simpa only [norm_star] using hn_sq_int
  have hprod_int : Integrable (fun ω ↦ s ω * star (n ω)) μ :=
    hs_lp.integrable_mul hn_conj_lp
  have hcross_c_int : Integrable (fun ω ↦ c * (s ω * star (n ω))) μ :=
    hprod_int.const_mul c
  have hcross_int : Integrable (fun ω ↦ 2 * (c * (s ω * star (n ω))).re) μ :=
    (hcross_c_int.re).const_mul 2
  have hsig_int : Integrable (fun ω ↦ ‖c‖ ^ 2 * ‖s ω‖ ^ 2) μ := hs_sq_int.const_mul (‖c‖ ^ 2)
  have hsig_noise_int : Integrable (fun ω ↦ ‖c‖ ^ 2 * ‖s ω‖ ^ 2 + ‖n ω‖ ^ 2) μ :=
    hsig_int.add hn_sq_int
  have hindep_conj : IndepFun s (fun ω ↦ star (n ω)) μ :=
    hindep.comp measurable_id continuous_star.measurable
  have hprod_mean : ∫ ω, s ω * star (n ω) ∂μ = 0 := by
    rw [hindep_conj.integral_fun_mul_eq_mul_integral hs_meas hsn_conj_meas, hs_mean, zero_mul]
  have hcross_mean : ∫ ω, 2 * (c * (s ω * star (n ω))).re ∂μ = 0 := by
    rw [integral_const_mul]
    have hre : ∫ ω, (c * (s ω * star (n ω))).re ∂μ = (∫ ω, c * (s ω * star (n ω)) ∂μ).re :=
      integral_re hcross_c_int
    rw [hre, integral_const_mul, hprod_mean, mul_zero, Complex.zero_re, mul_zero]
  have hpt : (fun ω ↦ ‖receivedSignal hRu Φ HBR (mrtBeamformer P g) (s ω) (n ω)‖ ^ 2) =
      (fun ω ↦ ‖c‖ ^ 2 * ‖s ω‖ ^ 2 + ‖n ω‖ ^ 2 + 2 * (c * (s ω * star (n ω))).re) := by
    ext ω
    rw [receivedSignal_def, ← Complex.normSq_eq_norm_sq, Complex.normSq_add,
      Complex.normSq_mul, Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq,
      Complex.normSq_eq_norm_sq, Complex.star_def, mul_assoc]
  rw [hpt, integral_add hsig_noise_int hcross_int, integral_add hsig_int hn_sq_int,
    integral_const_mul, hs_sq_mean, mul_one, hc_sq, hn_sq_mean, hcross_mean, add_zero]

/-- Unconditional non-degenerate joint-hypothesis witness for `receivedSignal_secondMoment_mrt`
on a concrete $M = 2, N = 2, P = 1, \sigma_n^2 = 1$ system with symmetric $\pm 1$ Bernoulli
symbol and independent $\mathcal{CN}(0, 1)$ Rayleigh noise under the product probability measure. -/
theorem receivedSignal_secondMoment_mrt_witness :
    let ν : Measure Bool := (1 / 2 : ENNReal) • Measure.dirac true +
      (1 / 2 : ENNReal) • Measure.dirac false
    let μ : Measure (Bool × ℂ) := ν.prod (complexScalarRayleighLaw 1)
    let hRu : Matrix (Fin 1) (Fin 2) ℂ := Matrix.of ![![1, 1]]
    let Φ : Matrix (Fin 2) (Fin 2) ℂ := 1
    let HBR : Matrix (Fin 2) (Fin 2) ℂ := 1
    let s : Bool × ℂ → ℂ := fun ω ↦ if ω.1 then 1 else -1
    let n : Bool × ℂ → ℂ := Prod.snd
    ∫ ω, ‖receivedSignal hRu Φ HBR (mrtBeamformer 1 (hRu * Φ * HBR)) (s ω) (n ω)‖ ^ 2 ∂μ =
      1 * rowNormSq (hRu * Φ * HBR) + 1 ∧ 0 < 1 * rowNormSq (hRu * Φ * HBR) := by
  intro ν μ hRu Φ HBR s n
  have hν : IsProbabilityMeasure ν := ⟨by simp [ν, ENNReal.inv_two_add_inv_two]⟩
  have hs0 : Integrable (fun b : Bool ↦ if b then (1 : ℂ) else -1) ν := .of_finite
  have hs1 : Integrable (fun b : Bool ↦ ‖if b then (1 : ℂ) else -1‖ ^ 2) ν := .of_finite
  have hs_bool : Measurable (fun b : Bool ↦ if b then (1 : ℂ) else -1) := .of_discrete
  have hs_meas : AEStronglyMeasurable s μ := (hs_bool.comp measurable_fst).aestronglyMeasurable
  have hindep : IndepFun s n μ := indepFun_prod hs_bool measurable_id
  have hs_mean : ∫ ω, s ω ∂μ = 0 := by
    rw [integral_prod _ (hs0.comp_fst _)]
    simp [ν, integral_add_measure, integral_smul_measure, integral_dirac, Integrable.smul_measure]
  have hs_sq_mean : ∫ ω, ‖s ω‖ ^ 2 ∂μ = 1 := by
    rw [integral_prod _ (hs1.comp_fst _)]
    simp [ν, integral_add_measure, integral_smul_measure, integral_dirac, Integrable.smul_measure]
    norm_num
  have hn : HasLaw n (complexScalarRayleighLaw 1) μ :=
    ⟨measurable_snd.aemeasurable, Measure.snd_prod⟩
  refine ⟨receivedSignal_secondMoment_mrt zero_le_one one_pos hRu Φ HBR hindep hs_meas
    (hs1.comp_fst _) hs_mean hs_sq_mean hn, ?_⟩
  simp [hRu, Φ, HBR, rowNormSq_def]

end Stochastic

end Papers.arxiv_2103_11105

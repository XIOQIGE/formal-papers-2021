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
public import TauCeti.Analysis.Matrix.SampleSecondMoment
public import TauCeti.Analysis.Matrix.SingularValues
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.Tactic

/-!
# NLoS Wideband RIS Channel Bounds and MCCM Phase Design

Formalizes Section III.C of `arXiv:2103.11105v1`: BS–RIS Gram factorization and rank-one
outer-product indefiniteness (`risPhaseMatrix_mul_bsRisChannel_sq`,
`not_posSemidef_allOnesMatrix_sub_receivedWaveVec`), Weinstein–Aronszajn determinant identity
(`det_one_add_allOnesMatrix_mul_conjTranspose_eq_ofReal`, `nlosLogDet_eq_logRate`), canonical MCCM
identifications and Jensen/unconditional upper bounds (`mccmMatrix_eq_sampleSecondMoment`,
`mccmMatrix_eq_sampleCovariance`, `nlosLogDet_jensen_le`, `nlosChannelGain_le_l1_sq`,
`nlosChannelGain_le_frobenius`, `nlosSumRate_le_traceUpperBound`), unconstrained optimal
$\mathbf{\Phi}_2$ (`optUnconstrainedDiag_maximizes_mccmLogDet`, `mccmLogDet_le_of_colNormSq_le`,
`mccmLogDet_le_of_unitary`), phase extraction (`mccm_phaseExtract_quadForm_ge`,
`mccm_phaseExtract_logDet_sandwich`, `exists_mccmRisMatrix_guarantee`), and central
$\mathbf{\Phi}_1$ optimality (`centralNlosRxPhase_minimizes_l1`, `centralNlosRxPhase_minimizes_l2`).
-/

public section

open scoped Matrix ComplexConjugate ComplexOrder
open PaperLib

namespace Papers.arxiv_2103_11105

private lemma re_mul_conjTranspose_eq_rowNormSq {N : ℕ} (g : Matrix (Fin 1) (Fin N) ℂ) :
    ((g * gᴴ) 0 0).re = rowNormSq g := by
  rw [Matrix.mul_apply, rowNormSq_def, Complex.re_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by
    simp only [Matrix.conjTranspose_apply, Complex.star_def, Complex.mul_conj,
      Complex.normSq_eq_norm_sq, Complex.ofReal_re]

private lemma scalar_outer_normSq (x : Matrix (Fin 1) (Fin 1) ℂ) :
    (x * xᴴ) 0 0 = ((‖x 0 0‖ ^ 2 : ℝ) : ℂ) ∧ (xᴴ * x) 0 0 = ((‖x 0 0‖ ^ 2 : ℝ) : ℂ) := by
  refine ⟨?_, ?_⟩ <;>
  · rw [Matrix.mul_apply]; simp only [Finset.univ_unique, Fin.default_eq_zero,
      Finset.sum_singleton, Matrix.conjTranspose_apply, Complex.star_def, mul_comm,
      Complex.mul_conj, Complex.normSq_eq_norm_sq]

private lemma isUnitModulusDiag_mem_unitaryGroup {M : ℕ} {Φ : Matrix (Fin M) (Fin M) ℂ}
    (hΦ : IsUnitModulusDiag Φ) : Φ ∈ Matrix.unitaryGroup (Fin M) ℂ :=
  Matrix.mem_unitaryGroup_iff.mpr hΦ.mul_conjTranspose

private lemma diagonal_mul_allOnesCol {M : ℕ} (v : Fin M → ℂ) :
    Matrix.diagonal v * allOnesCol M = Matrix.of (fun m (_ : Fin 1) ↦ v m) := by
  ext m j; fin_cases j; rw [Matrix.diagonal_mul]; simp

private lemma col_conjTranspose_mul_quadForm {M : ℕ} (A : Matrix (Fin M) (Fin M) ℂ)
    (v : Fin M → ℂ) :
    ((Matrix.of (fun m (_ : Fin 1) ↦ v m))ᴴ * A * Matrix.of (fun m (_ : Fin 1) ↦ v m)) 0 0 =
      star v ⬝ᵥ (A *ᵥ v) := by
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply, dotProduct,
    Matrix.mulVec, Finset.sum_mul, Finset.mul_sum]; rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ mul_assoc _ _ _

private lemma inv_mul_sum_logb_two_le {K : ℕ} (hK : 0 < K) {x : Fin K → ℝ} (hx : ∀ k, 0 < x k) :
    (1 / (K : ℝ)) * ∑ k : Fin K, Real.logb 2 (x k) ≤
      Real.logb 2 ((1 / (K : ℝ)) * ∑ k : Fin K, x k) := by
  have hK0 : (K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hK.ne'
  have hw : ∑ _k ∈ (Finset.univ : Finset (Fin K)), ((K : ℝ)⁻¹ : ℝ) = 1 := by
    simp [mul_inv_cancel₀ hK0]
  have hj := strictConcaveOn_log_Ioi.concaveOn.le_map_sum
    (fun _ _ ↦ inv_nonneg.mpr (Nat.cast_nonneg K)) hw (fun k _ ↦ Set.mem_Ioi.mpr (hx k))
  simp only [smul_eq_mul, ← Finset.mul_sum] at hj
  simpa [Real.logb, div_eq_mul_inv, Finset.sum_mul, mul_assoc] using
    mul_le_mul_of_nonneg_right hj (inv_nonneg.mpr (Real.log_nonneg one_le_two))

private lemma centralNlosRxPhase_symm {c fc : ℝ} (hc : c ≠ 0) (hfc : fc ≠ 0) (fs θBR : ℝ)
    {K M : ℕ} (m : Fin M) (k : Fin K) :
    -(2 * Real.pi * (m.1 : ℝ) * spatialAnglePhysical c fc (subcarrierFreq fc fs K k) θBR) +
      -(2 * Real.pi * (m.1 : ℝ) * spatialAnglePhysical c fc (subcarrierFreq fc fs K k.rev) θBR) =
      2 * centralNlosRxPhase θBR m := by
  rw [spatialAnglePhysical_def, spatialAnglePhysical_def, halfWavelength_def,
    centralNlosRxPhase_def]
  have hfreq : subcarrierFreq fc fs K k + subcarrierFreq fc fs K k.rev = 2 * fc := by
    rw [subcarrierFreq_def, subcarrierFreq_def, Fin.val_rev, Nat.cast_sub k.2]; push_cast; ring
  set fk := subcarrierFreq fc fs K k; set fkr := subcarrierFreq fc fs K k.rev
  rw [show -(2 * Real.pi * (m.1 : ℝ) * (fk / c * (c / (2 * fc)) * Real.sin θBR)) +
      -(2 * Real.pi * (m.1 : ℝ) * (fkr / c * (c / (2 * fc)) * Real.sin θBR)) =
      -(2 * Real.pi * (m.1 : ℝ) * ((fk + fkr) / c * (c / (2 * fc)) * Real.sin θBR)) by ring,
    hfreq]; field_simp

private lemma sum_abs_sub_symm_min {K : ℕ} (a : Fin K → ℝ) (μ : ℝ)
    (hsymm : ∀ k : Fin K, a k + a k.rev = 2 * μ) (y : ℝ) :
    ∑ k : Fin K, |a k - μ| ≤ ∑ k : Fin K, |a k - y| := by
  have hrev : ∑ k : Fin K, |a k.rev - y| = ∑ k : Fin K, |a k - y| :=
    Fintype.sum_bijective Fin.rev Fin.rev_involutive.bijective _ _ (fun _ ↦ rfl)
  have hpair : ∀ k : Fin K, 2 * |a k - μ| ≤ |a k - y| + |a k.rev - y| := fun k ↦ by
    have hrevk : a k.rev - y = -(a k - μ) + (μ - y) := by linarith [hsymm k]
    rw [show a k - y = (a k - μ) + (μ - y) by ring, hrevk,
      show 2 * |a k - μ| = |(a k - μ + (μ - y)) + -(-(a k - μ) + (μ - y))| by
        rw [show (a k - μ + (μ - y)) + -(-(a k - μ) + (μ - y)) = (2 : ℝ) * (a k - μ) by ring,
          abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]]
    exact (abs_add_le _ _).trans (by rw [abs_neg])
  have hle : 2 * ∑ k : Fin K, |a k - μ| ≤ ∑ k : Fin K, (|a k - y| + |a k.rev - y|) := by
    rw [Finset.mul_sum]; exact Finset.sum_le_sum fun k _ ↦ hpair k
  rw [Finset.sum_add_distrib, hrev] at hle; linarith

private lemma sum_sq_sub_symm_min {K : ℕ} (a : Fin K → ℝ) (μ : ℝ)
    (hsymm : ∀ k : Fin K, a k + a k.rev = 2 * μ) (y : ℝ) :
    ∑ k : Fin K, (a k - y) ^ 2 = ∑ k : Fin K, (a k - μ) ^ 2 + (K : ℝ) * (y - μ) ^ 2 := by
  have hsum_a : ∑ k : Fin K, a k = (K : ℝ) * μ := by
    have hrev : ∑ k : Fin K, a k.rev = ∑ k : Fin K, a k :=
      Fintype.sum_bijective Fin.rev Fin.rev_involutive.bijective _ _ (fun _ ↦ rfl)
    have hpair : ∑ k : Fin K, (a k + a k.rev) = (K : ℝ) * (2 * μ) := by simp [hsymm]
    rw [Finset.sum_add_distrib, hrev] at hpair; linarith
  simp only [show ∀ k : Fin K, (a k - y) ^ 2 =
      (a k - μ) ^ 2 - 2 * (y - μ) * (a k - μ) + (y - μ) ^ 2 from fun _ ↦ by ring,
    Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hsum_a]; ring

/-! ### 1. All-Ones Matrix, BS–RIS Gram Factorization, and Rate Gram Formula -/

/-- Rank-one outer-product factorization $\mathbf{B}_M = \mathbf{1}_M \mathbf{1}_M^*$. -/
theorem allOnesMatrix_eq_mul_conjTranspose (M : ℕ) :
    allOnesMatrix M = allOnesCol M * (allOnesCol M)ᴴ := by
  rw [allOnesMatrix_def, Matrix.allOnes_eq_vecMulVec]
  ext i j
  simp [Matrix.vecMulVec_apply, Matrix.mul_apply]
/-- Every entry of `receivedWaveVec` has modulus `1`. -/
theorem norm_receivedWaveVec_entry (M : ℕ) (φ₁ : Fin M → ℝ) (φBR : ℝ) (m : Fin M) :
    ‖receivedWaveVec M φ₁ φBR m 0‖ = 1 := by
  rw [receivedWaveVec_apply]; exact Complex.norm_exp_ofReal_mul_I _
/-- Action of a diagonal RIS phase shift matrix on a ULA steering column vector. -/
theorem risPhaseMatrix_mul_ulaCol (M : ℕ) (φ₁ : Fin M → ℝ) (φBR : ℝ) :
    risPhaseMatrix φ₁ * ulaCol M φBR = (((Real.sqrt M)⁻¹ : ℝ) : ℂ) • receivedWaveVec M φ₁ φBR := by
  ext m j; fin_cases j; rw [risPhaseMatrix_def, Matrix.diagonal_mul]
  simp only [ulaCol_apply, ulaVec_apply, risPhaseVec_apply, Matrix.smul_apply, smul_eq_mul,
    receivedWaveVec_apply]
  rw [mul_left_comm, ← Complex.exp_add]; congr 2; push_cast; ring
/-- Exact BS–RIS Gram matrix identity after the first RIS reflection stage. -/
theorem risPhaseMatrix_mul_bsRisChannel_sq {M N : ℕ} (hM : 0 < M) (hN : 0 < N)
    (φ₁ : Fin M → ℝ) (αBR : ℂ) {βBR : ℂ} (hβ : ‖βBR‖ = 1) (φBR ψBR : ℝ) :
    (risPhaseMatrix φ₁ * bsRisChannel M N αBR βBR φBR ψBR) *
        (risPhaseMatrix φ₁ * bsRisChannel M N αBR βBR φBR ψBR)ᴴ =
      (((N : ℝ) * ‖αBR‖ ^ 2 : ℝ) : ℂ) • (receivedWaveVec M φ₁ φBR * (receivedWaveVec M φ₁ φBR)ᴴ)
        := by
  have hswap : ∀ a b c : ℂ, (b * a) * (a * c) = (a * a) * (b * c) := fun _ _ _ ↦ by ring
  have hulaN : (ulaCol N ψBR)ᴴ * ulaCol N ψBR = 1 := by
    ext i j; fin_cases i; fin_cases j
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, ulaCol_apply, Matrix.one_apply_eq]
    have ht (n : Fin N) : star (ulaVec N ψBR n) * ulaVec N ψBR n = (((N : ℝ)⁻¹ : ℝ) : ℂ) := by
      rw [ulaVec_apply, star_mul, Complex.star_def, Complex.conj_ofReal, ← Complex.exp_conj,
        map_mul, Complex.conj_ofReal, Complex.conj_I, mul_neg, hswap, ← Complex.exp_add,
        neg_add_cancel, Complex.exp_zero, mul_one, ← Complex.ofReal_mul, ← mul_inv,
        Real.mul_self_sqrt (Nat.cast_nonneg N)]
    simp only [ht, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      ← Complex.ofReal_natCast, ← Complex.ofReal_mul]
    rw [mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hN.ne'), Complex.ofReal_one]
  have hgram : bsRisChannel M N αBR βBR φBR ψBR * (bsRisChannel M N αBR βBR φBR ψBR)ᴴ =
      (((M : ℝ) * (N : ℝ) * ‖αBR‖ ^ 2 : ℝ) : ℂ) • (ulaCol M φBR * (ulaCol M φBR)ᴴ) := by
    rw [bsRisChannel_def, Matrix.conjTranspose_smul, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_conjTranspose, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
      ← Matrix.mul_assoc, Matrix.mul_assoc (ulaCol M φBR), hulaN, Matrix.mul_one]
    congr 1; simp only [star_mul, Complex.star_def, Complex.conj_ofReal]
    rw [show (((Real.sqrt (M * N) : ℝ) : ℂ) * αBR * βBR) * ((starRingEnd ℂ) βBR *
        ((starRingEnd ℂ) αBR * ((Real.sqrt (M * N) : ℝ) : ℂ))) = (((Real.sqrt (M * N) : ℝ) : ℂ) *
        ((Real.sqrt (M * N) : ℝ) : ℂ)) * (αBR * (starRingEnd ℂ) αBR) *
        (βBR * (starRingEnd ℂ) βBR) by ring, ← Complex.ofReal_mul,
          Real.mul_self_sqrt (by positivity),
      Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.mul_conj, Complex.normSq_eq_norm_sq, hβ]
    push_cast; ring
  rw [Matrix.conjTranspose_mul, ← Matrix.mul_assoc, Matrix.mul_assoc (risPhaseMatrix φ₁), hgram,
    Matrix.mul_smul, Matrix.smul_mul,
    show risPhaseMatrix φ₁ * (ulaCol M φBR * (ulaCol M φBR)ᴴ) * (risPhaseMatrix φ₁)ᴴ =
      (risPhaseMatrix φ₁ * ulaCol M φBR) * (risPhaseMatrix φ₁ * ulaCol M φBR)ᴴ by
      rw [Matrix.conjTranspose_mul]; simp only [Matrix.mul_assoc],
    risPhaseMatrix_mul_ulaCol, Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul,
    smul_smul, smul_smul, mul_assoc]
  congr 1; rw [Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul, ← mul_inv,
    Real.mul_self_sqrt (Nat.cast_nonneg M), ← Complex.ofReal_mul]
  congr 1; have hM0 : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hM.ne'; field_simp
/-- Delay-component specialization of `risPhaseMatrix_mul_bsRisChannel_sq`. -/
theorem risPhaseMatrix_mul_bsRisChannel_delay_sq {M N : ℕ} (hM : 0 < M) (hN : 0 < N)
    (φ₁ : Fin M → ℝ) (αBR : ℂ) (τBR f φBR ψBR : ℝ) :
    (risPhaseMatrix φ₁ * bsRisChannel M N αBR (delayComponent τBR f) φBR ψBR) *
        (risPhaseMatrix φ₁ * bsRisChannel M N αBR (delayComponent τBR f) φBR ψBR)ᴴ =
      (((N : ℝ) * ‖αBR‖ ^ 2 : ℝ) : ℂ) • (receivedWaveVec M φ₁ φBR * (receivedWaveVec M φ₁ φBR)ᴴ)
        :=
  risPhaseMatrix_mul_bsRisChannel_sq hM hN φ₁ αBR (by
    rw [delayComponent_def, ← neg_mul, ← Complex.ofReal_neg]
    exact Complex.norm_exp_ofReal_mul_I _) φBR ψBR
/-- When $\mathbf{\Phi}_1$ cancels the BS–RIS spatial phase, `receivedWaveVec` is $\mathbf{1}_M$. -/
theorem receivedWaveVec_eq_allOnesCol (M : ℕ) (φBR : ℝ) :
    receivedWaveVec M (fun m ↦ -(2 * Real.pi * (m.1 : ℝ) * φBR)) φBR = allOnesCol M := by
  ext m j; fin_cases j; simp [receivedWaveVec_apply]
/-- Gram-matrix expression for `sumRate` matching the first line of `\eqref{4.16}`. -/
theorem sumRate_eq_gram_re (K M N : ℕ) (P σSq : ℝ) (hRu : Fin K → Matrix (Fin 1) (Fin M) ℂ)
    (Φ : Matrix (Fin M) (Fin M) ℂ) (HBR : Fin K → Matrix (Fin M) (Fin N) ℂ) :
    sumRate K M N P σSq hRu Φ HBR = (1 / (K : ℝ)) * ∑ k : Fin K,
      Real.logb 2 (1 + (P / σSq) * ((hRu k * Φ * HBR k * (HBR k)ᴴ * Φᴴ * (hRu k)ᴴ) 0 0).re) := by
  rw [sumRate_def]; congr 1; refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [subcarrierRate_def, ← re_mul_conjTranspose_eq_rowNormSq, Matrix.conjTranspose_mul,
    Matrix.conjTranspose_mul]; simp only [Matrix.mul_assoc]
/-- Rank-one outer-product indefiniteness diagnosis of `\eqref{4.16}` step `(a)`. -/
theorem not_posSemidef_allOnesMatrix_sub_receivedWaveVec {M : ℕ} (φ₁ : Fin M → ℝ) (φBR : ℝ)
    (hnoncol : ‖∑ m : Fin M, receivedWaveVec M φ₁ φBR m 0‖ < M) :
    ¬ (allOnesMatrix M - receivedWaveVec M φ₁ φBR * (receivedWaveVec M φ₁ φBR)ᴴ).PosSemidef := by
  rw [← show Matrix.vecMulVec (fun _ : Fin M ↦ (1 : ℂ)) (star fun _ : Fin M ↦ (1 : ℂ)) -
      Matrix.vecMulVec (fun m ↦ receivedWaveVec M φ₁ φBR m 0)
        (star fun m ↦ receivedWaveVec M φ₁ φBR m 0) =
      allOnesMatrix M - receivedWaveVec M φ₁ φBR * (receivedWaveVec M φ₁ φBR)ᴴ by
    ext i j; simp [Matrix.vecMulVec, Matrix.mul_apply, Matrix.conjTranspose_apply]]
  exact Matrix.not_posSemidef_vecMulVec_sub_of_unit_modulus
    (norm_receivedWaveVec_entry M φ₁ φBR) (fun _ ↦ norm_one) (by simpa [dotProduct] using hnoncol)

/-! ### 2. Weinstein–Aronszajn Determinant Identity -/

/-- General Weinstein–Aronszajn rank-one determinant identity. -/
theorem det_one_add_allOnesMatrix_mul_right (M : ℕ) (c : ℂ) (X : Matrix (Fin M) (Fin M) ℂ) :
    Matrix.det (1 + c • (allOnesMatrix M * X)) =
      1 + c * (((allOnesCol M)ᴴ * X * allOnesCol M) 0 0) := by
  rw [allOnesMatrix_eq_mul_conjTranspose,
    show c • (allOnesCol M * (allOnesCol M)ᴴ * X) = allOnesCol M * (c • ((allOnesCol M)ᴴ * X)) by
      rw [Matrix.mul_smul]; simp only [Matrix.mul_assoc],
    Matrix.det_one_add_mul_comm, Matrix.det_fin_one, Matrix.add_apply, Matrix.one_apply_eq,
    Matrix.smul_mul, Matrix.smul_apply, smul_eq_mul]
/-- Quadratic-form reduction for $\mathbf{h} \mathbf{\Phi}_2 \mathbf{B}_M \mathbf{\Phi}_2^*$. -/
theorem row_mul_allOnesMatrix_mul_conjTranspose (M : ℕ)
    (h : Matrix (Fin 1) (Fin M) ℂ) (Φ₂ : Matrix (Fin M) (Fin M) ℂ) :
    (h * Φ₂ * allOnesMatrix M * Φ₂ᴴ * hᴴ) 0 0 = ((‖(h * Φ₂ * allOnesCol M) 0 0‖ ^ 2 : ℝ) : ℂ) := by
  rw [allOnesMatrix_eq_mul_conjTranspose,
    show h * Φ₂ * (allOnesCol M * (allOnesCol M)ᴴ) * Φ₂ᴴ * hᴴ =
      (h * Φ₂ * allOnesCol M) * (h * Φ₂ * allOnesCol M)ᴴ by
      rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul]; simp only [Matrix.mul_assoc],
    (scalar_outer_normSq _).1]
/-- Complex determinant identity for `\eqref{4.16}` step `(b)` before taking $\log_2$. -/
theorem det_one_add_allOnesMatrix_mul_conjTranspose_eq_ofReal (M : ℕ) (c : ℝ)
    (h : Matrix (Fin 1) (Fin M) ℂ) (Φ₂ : Matrix (Fin M) (Fin M) ℂ) :
    Matrix.det (1 + (c : ℂ) • (allOnesMatrix M * Φ₂ᴴ * hᴴ * h * Φ₂)) =
      ((1 + c * ((h * Φ₂ * allOnesMatrix M * Φ₂ᴴ * hᴴ) 0 0).re : ℝ) : ℂ) := by
  rw [show allOnesMatrix M * Φ₂ᴴ * hᴴ * h * Φ₂ = allOnesMatrix M * (Φ₂ᴴ * hᴴ * h * Φ₂) by
      simp only [Matrix.mul_assoc],
    det_one_add_allOnesMatrix_mul_right,
    show (allOnesCol M)ᴴ * (Φ₂ᴴ * hᴴ * h * Φ₂) * allOnesCol M =
      (h * Φ₂ * allOnesCol M)ᴴ * (h * Φ₂ * allOnesCol M) by
      rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul]; simp only [Matrix.mul_assoc],
    (scalar_outer_normSq _).2, row_mul_allOnesMatrix_mul_conjTranspose, Complex.ofReal_re]
  push_cast; rfl
/-- Exact determinant-to-rate identity for `\eqref{4.16}` step `(b)`. -/
theorem nlosLogDet_eq_logRate (M : ℕ) (c : ℝ) (h : Matrix (Fin 1) (Fin M) ℂ)
    (Φ₂ : Matrix (Fin M) (Fin M) ℂ) :
    Real.logb 2 (Matrix.det (1 + (c : ℂ) • (allOnesMatrix M * Φ₂ᴴ * hᴴ * h * Φ₂))).re =
      Real.logb 2 (1 + c * ((h * Φ₂ * allOnesMatrix M * Φ₂ᴴ * hᴴ) 0 0).re) := by
  rw [det_one_add_allOnesMatrix_mul_conjTranspose_eq_ofReal, Complex.ofReal_re]

/-! ### 3. Mean Channel Covariance Matrix (MCCM) and Jensen Log-Det Bound -/

/-- `mccmMatrix` coincides with TauCeti's empirical second-moment matrix. -/
theorem mccmMatrix_eq_sampleSecondMoment (K M : ℕ) (hRu : Fin K → Matrix (Fin 1) (Fin M) ℂ) :
    mccmMatrix K M hRu = TauCeti.sampleSecondMoment (fun k m ↦ star (hRu k 0 m)) := by
  ext i j; rw [mccmMatrix_def, TauCeti.sampleSecondMoment_apply, TauCeti.finiteMean_eq_inv_smul_sum]
  simp only [Matrix.smul_apply, Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
    Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, star_star, Fintype.card_fin,
    Complex.ofReal_inv, Complex.ofReal_natCast, smul_eq_mul]
/-- `mccmMatrix` coincides with `Matrix.sampleCovariance` of the conjugate channel matrix. -/
theorem mccmMatrix_eq_sampleCovariance (K M : ℕ) (hRu : Fin K → Matrix (Fin 1) (Fin M) ℂ) :
    mccmMatrix K M hRu = Matrix.sampleCovariance (Matrix.of fun m k ↦ star (hRu k 0 m)) := by
  rw [mccmMatrix_eq_sampleSecondMoment, Matrix.sampleCovariance_eq_sampleSecondMoment]; rfl
/-- The mean channel covariance matrix $\mathbf{R}_{\mathrm{MCCM}}$ is Hermitian. -/
theorem isHermitian_mccmMatrix (K M : ℕ) (hRu : Fin K → Matrix (Fin 1) (Fin M) ℂ) :
    (mccmMatrix K M hRu).IsHermitian := by
  rw [mccmMatrix_eq_sampleSecondMoment]; exact TauCeti.isHermitian_sampleSecondMoment _
/-- The mean channel covariance matrix $\mathbf{R}_{\mathrm{MCCM}}$ is positive semidefinite. -/
theorem posSemidef_mccmMatrix (K M : ℕ) (hRu : Fin K → Matrix (Fin 1) (Fin M) ℂ) :
    (mccmMatrix K M hRu).PosSemidef := by
  rw [mccmMatrix_eq_sampleSecondMoment]; exact TauCeti.posSemidef_sampleSecondMoment _
/-- Quadratic form identity for the MCCM. -/
theorem mccmMatrix_quadForm (K M : ℕ) (hRu : Fin K → Matrix (Fin 1) (Fin M) ℂ)
    (w : Matrix (Fin M) (Fin 1) ℂ) :
    (wᴴ * mccmMatrix K M hRu * w) 0 0 =
      (((1 / (K : ℝ)) * ∑ k : Fin K, ‖(hRu k * w) 0 0‖ ^ 2 : ℝ) : ℂ) := by
  rw [mccmMatrix_def, Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_apply, smul_eq_mul,
    Matrix.mul_sum, Matrix.sum_mul]; simp only [Matrix.sum_apply]
  have hterm : ∀ k : Fin K, (wᴴ * ((hRu k)ᴴ * hRu k) * w) 0 0 = ((‖(hRu k * w) 0 0‖ ^ 2 : ℝ) : ℂ) :=
    fun k ↦ by
      rw [show wᴴ * ((hRu k)ᴴ * hRu k) * w = (hRu k * w)ᴴ * (hRu k * w) by
        rw [Matrix.conjTranspose_mul]; simp only [Matrix.mul_assoc], (scalar_outer_normSq _).2]
  simp only [hterm, ← Complex.ofReal_sum, ← Complex.ofReal_mul, one_div]
/-- Real part of the MCCM quadratic form. -/
theorem re_mccmMatrix_quadForm (K M : ℕ) (hRu : Fin K → Matrix (Fin 1) (Fin M) ℂ)
    (w : Matrix (Fin M) (Fin 1) ℂ) :
    ((wᴴ * mccmMatrix K M hRu * w) 0 0).re =
      (1 / (K : ℝ)) * ∑ k : Fin K, ‖(hRu k * w) 0 0‖ ^ 2 := by
  rw [mccmMatrix_quadForm, Complex.ofReal_re]
/-- Unconditional Jensen log-determinant inequality for the MCCM (`\eqref{4.16}` step `(c)`). -/
theorem nlosLogDet_jensen_le {K M : ℕ} (hK : 0 < K) {c : ℝ} (hc : 0 ≤ c)
    (hRu : Fin K → Matrix (Fin 1) (Fin M) ℂ) (Φ₂ : Matrix (Fin M) (Fin M) ℂ) :
    (1 / (K : ℝ)) * ∑ k : Fin K,
        Real.logb 2 (Matrix.det (1 +
          (c : ℂ) • (allOnesMatrix M * Φ₂ᴴ * (hRu k)ᴴ * hRu k * Φ₂))).re ≤
      Real.logb 2 (Matrix.det (1 +
        (c : ℂ) • (allOnesMatrix M * Φ₂ᴴ * mccmMatrix K M hRu * Φ₂))).re := by
  let w : Matrix (Fin M) (Fin 1) ℂ := Φ₂ * allOnesCol M
  let x : Fin K → ℝ := fun k ↦ 1 + c * ‖(hRu k * w) 0 0‖ ^ 2
  have hlhs : ∀ k : Fin K,
      (Matrix.det (1 + (c : ℂ) • (allOnesMatrix M * Φ₂ᴴ * (hRu k)ᴴ * hRu k * Φ₂))).re = x k :=
    fun k ↦ by
      rw [det_one_add_allOnesMatrix_mul_conjTranspose_eq_ofReal, Complex.ofReal_re,
        row_mul_allOnesMatrix_mul_conjTranspose, Complex.ofReal_re]
      simp only [x, w, Matrix.mul_assoc]
  have hrhs : (Matrix.det (1 + (c : ℂ) • (allOnesMatrix M * Φ₂ᴴ * mccmMatrix K M hRu * Φ₂))).re =
      (1 / (K : ℝ)) * ∑ k : Fin K, x k := by
    rw [show allOnesMatrix M * Φ₂ᴴ * mccmMatrix K M hRu * Φ₂ =
        allOnesMatrix M * (Φ₂ᴴ * mccmMatrix K M hRu * Φ₂) by simp only [Matrix.mul_assoc],
      det_one_add_allOnesMatrix_mul_right,
      show (allOnesCol M)ᴴ * (Φ₂ᴴ * mccmMatrix K M hRu * Φ₂) * allOnesCol M =
        wᴴ * mccmMatrix K M hRu * w by
        dsimp [w]; rw [Matrix.conjTranspose_mul]; simp only [Matrix.mul_assoc],
      Complex.add_re, Complex.one_re, Complex.re_ofReal_mul, re_mccmMatrix_quadForm]
    have hK0 : (K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hK.ne'
    simp only [x, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_one, ← Finset.mul_sum, mul_add]; field_simp
  simp only [hlhs, hrhs]; exact inv_mul_sum_logb_two_le hK fun k ↦ by dsimp [x]; positivity

/-! ### 4. Repaired Unconditional Upper Bounds for Step (a) -/

/-- Unconditional $\ell_1$ upper bound for the NLoS effective channel power. -/
theorem nlosChannelGain_le_l1_sq {M N : ℕ} (hM : 0 < M) (hN : 0 < N)
    (hRu : Matrix (Fin 1) (Fin M) ℂ) {Φ₁ Φ₂ : Matrix (Fin M) (Fin M) ℂ}
    (h₁ : IsUnitModulusDiag Φ₁) (h₂ : IsUnitModulusDiag Φ₂) (αBR : ℂ) {βBR : ℂ}
    (hβ : ‖βBR‖ = 1) (φBR ψBR : ℝ) :
    rowNormSq (hRu * (Φ₂ * Φ₁) * bsRisChannel M N αBR βBR φBR ψBR) ≤
      (N : ℝ) * ‖αBR‖ ^ 2 * (∑ m : Fin M, ‖hRu 0 m‖) ^ 2 := by
  obtain ⟨φ₁, rfl⟩ := (InformationTheory.isUnimodularDiag_iff_exists_phaseShiftDiag Φ₁).mp h₁
  obtain ⟨φ₂, rfl⟩ := (InformationTheory.isUnimodularDiag_iff_exists_phaseShiftDiag Φ₂).mp h₂
  rw [← re_mul_conjTranspose_eq_rowNormSq,
    show (hRu * (risPhaseMatrix φ₂ * risPhaseMatrix φ₁) * bsRisChannel M N αBR βBR φBR ψBR) *
        (hRu * (risPhaseMatrix φ₂ * risPhaseMatrix φ₁) * bsRisChannel M N αBR βBR φBR ψBR)ᴴ =
        hRu * risPhaseMatrix φ₂ * ((risPhaseMatrix φ₁ * bsRisChannel M N αBR βBR φBR ψBR) *
          (risPhaseMatrix φ₁ * bsRisChannel M N αBR βBR φBR ψBR)ᴴ) * (risPhaseMatrix φ₂)ᴴ *
          hRuᴴ by
      rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
        Matrix.conjTranspose_mul]; simp only [Matrix.mul_assoc],
    risPhaseMatrix_mul_bsRisChannel_sq hM hN φ₁ αBR hβ φBR ψBR,
    Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_mul, Matrix.smul_apply, smul_eq_mul,
    show hRu * risPhaseMatrix φ₂ * (receivedWaveVec M φ₁ φBR * (receivedWaveVec M φ₁ φBR)ᴴ) *
        (risPhaseMatrix φ₂)ᴴ * hRuᴴ =
        (hRu * risPhaseMatrix φ₂ * receivedWaveVec M φ₁ φBR) *
          (hRu * risPhaseMatrix φ₂ * receivedWaveVec M φ₁ φBR)ᴴ by
      rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul]; simp only [Matrix.mul_assoc],
    Complex.re_ofReal_mul, re_mul_conjTranspose_eq_rowNormSq, rowNormSq_def]
  simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton]
  refine mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) ?_ 2) (by positivity)
  rw [Matrix.mul_apply]
  refine (norm_sum_le _ _).trans_eq (Finset.sum_congr rfl fun m _ ↦ ?_)
  rw [Matrix.mul_apply, Finset.sum_eq_single m (fun k _ hkm ↦ by rw [risPhaseMatrix_apply_ne _ hkm,
    mul_zero]) (fun hm ↦ False.elim (hm (Finset.mem_univ m))), risPhaseMatrix_apply_same, norm_mul,
    norm_mul, Complex.norm_exp_ofReal_mul_I, norm_receivedWaveVec_entry, mul_one, mul_one]
/-- Unconditional Frobenius/Cauchy–Schwarz Loewner bound for the NLoS effective channel power. -/
theorem nlosChannelGain_le_frobenius {M N : ℕ} (hM : 0 < M) (hN : 0 < N)
    (hRu : Matrix (Fin 1) (Fin M) ℂ) {Φ₁ Φ₂ : Matrix (Fin M) (Fin M) ℂ}
    (h₁ : IsUnitModulusDiag Φ₁) (h₂ : IsUnitModulusDiag Φ₂) (αBR : ℂ) {βBR : ℂ}
    (hβ : ‖βBR‖ = 1) (φBR ψBR : ℝ) :
    rowNormSq (hRu * (Φ₂ * Φ₁) * bsRisChannel M N αBR βBR φBR ψBR) ≤
      (M : ℝ) * (N : ℝ) * ‖αBR‖ ^ 2 * rowNormSq hRu := by
  have hcs : (∑ m : Fin M, ‖hRu 0 m‖) ^ 2 ≤ (M : ℝ) * rowNormSq hRu := by
    rw [rowNormSq_def]
    have h0 : 0 ≤ ∑ i : Fin M, ∑ j : Fin M, (‖hRu 0 i‖ - ‖hRu 0 j‖) ^ 2 :=
      Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    simp only [sub_sq, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
      ← Finset.sum_mul, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h0
    nlinarith
  calc rowNormSq (hRu * (Φ₂ * Φ₁) * bsRisChannel M N αBR βBR φBR ψBR)
      ≤ (N : ℝ) * ‖αBR‖ ^ 2 * (∑ m : Fin M, ‖hRu 0 m‖) ^ 2 :=
        nlosChannelGain_le_l1_sq hM hN hRu h₁ h₂ αBR hβ φBR ψBR
    _ ≤ (N : ℝ) * ‖αBR‖ ^ 2 * ((M : ℝ) * rowNormSq hRu) :=
        mul_le_mul_of_nonneg_left hcs (by positivity)
    _ = (M : ℝ) * (N : ℝ) * ‖αBR‖ ^ 2 * rowNormSq hRu := by ring
/-- Unconditional trace-MCCM upper bound on the NLoS wideband achievable sum rate. -/
theorem nlosSumRate_le_traceUpperBound {K M N : ℕ} (hK : 0 < K) (hM : 0 < M) (hN : 0 < N)
    {P σSq : ℝ} (hP : 0 ≤ P) (hσ : 0 < σSq) (hRu : Fin K → Matrix (Fin 1) (Fin M) ℂ)
    {Φ₁ Φ₂ : Matrix (Fin M) (Fin M) ℂ} (h₁ : IsUnitModulusDiag Φ₁) (h₂ : IsUnitModulusDiag Φ₂)
    (αBR : ℂ) (βBR : Fin K → ℂ) (hβ : ∀ k : Fin K, ‖βBR k‖ = 1) (φBR ψBR : Fin K → ℝ) :
    sumRate K M N P σSq hRu (Φ₂ * Φ₁) (fun k ↦ bsRisChannel M N αBR (βBR k) (φBR k) (ψBR k)) ≤
      Real.logb 2 (1 +
        (P * (M : ℝ) * (N : ℝ) * ‖αBR‖ ^ 2 / σSq) * (mccmMatrix K M hRu).trace.re) := by
  let x : Fin K → ℝ := fun k ↦
    1 + (P / σSq) * rowNormSq (hRu k * (Φ₂ * Φ₁) * bsRisChannel M N αBR (βBR k) (φBR k) (ψBR k))
  have hx_pos : ∀ k : Fin K, 0 < x k := fun k ↦ by
    dsimp [x]; have h1 : 0 ≤ (P / σSq) *
        rowNormSq (hRu k * (Φ₂ * Φ₁) * bsRisChannel M N αBR (βBR k) (φBR k) (ψBR k)) :=
      mul_nonneg (div_nonneg hP hσ.le) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _); linarith
  have htr : (mccmMatrix K M hRu).trace.re = (1 / (K : ℝ)) * ∑ k : Fin K, rowNormSq (hRu k) := by
    rw [mccmMatrix_def, Matrix.trace_smul, Matrix.trace_sum, smul_eq_mul, Complex.re_ofReal_mul,
      Complex.re_sum, one_div]; congr 1; refine Finset.sum_congr rfl fun k _ ↦ ?_
    change (∑ n : Fin M, ((hRu k)ᴴ * hRu k) n n).re = rowNormSq (hRu k)
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Finset.univ_unique,
      Fin.default_eq_zero, Finset.sum_singleton, Complex.star_def, mul_comm, Complex.mul_conj,
      Complex.normSq_eq_norm_sq, Complex.re_sum, Complex.ofReal_re, rowNormSq_def]
  have hK0 : (K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hK.ne'
  have hterm : ∀ k : Fin K,
      x k ≤ 1 + (P * (M : ℝ) * (N : ℝ) * ‖αBR‖ ^ 2 / σSq) * rowNormSq (hRu k) := fun k ↦ by
    dsimp [x]
    have hmul := mul_le_mul_of_nonneg_left
      (nlosChannelGain_le_frobenius hM hN (hRu k) h₁ h₂ αBR (hβ k) (φBR k) (ψBR k))
      (div_nonneg hP hσ.le)
    linarith [show (P / σSq) * ((M : ℝ) * (N : ℝ) * ‖αBR‖ ^ 2 * rowNormSq (hRu k)) =
      (P * (M : ℝ) * (N : ℝ) * ‖αBR‖ ^ 2 / σSq) * rowNormSq (hRu k) by ring]
  have hmean_bound : (1 / (K : ℝ)) * ∑ k : Fin K, x k ≤
      1 + (P * (M : ℝ) * (N : ℝ) * ‖αBR‖ ^ 2 / σSq) * (mccmMatrix K M hRu).trace.re := by
    calc (1 / (K : ℝ)) * ∑ k : Fin K, x k
        ≤ (1 / (K : ℝ)) * ∑ k : Fin K,
            (1 + (P * (M : ℝ) * (N : ℝ) * ‖αBR‖ ^ 2 / σSq) * rowNormSq (hRu k)) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ ↦ hterm k) (by positivity)
      _ = 1 + (P * (M : ℝ) * (N : ℝ) * ‖αBR‖ ^ 2 / σSq) * (mccmMatrix K M hRu).trace.re := by
          rw [htr]; simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
            Fintype.card_fin, nsmul_eq_mul, mul_one, ← Finset.mul_sum, mul_add]; field_simp
  have hmean_pos : 0 < (1 / (K : ℝ)) * ∑ k : Fin K, x k :=
    mul_pos (one_div_pos.mpr (Nat.cast_pos.mpr hK))
      (Finset.sum_pos' (fun k _ ↦ (hx_pos k).le) ⟨⟨0, hK⟩, Finset.mem_univ _, hx_pos ⟨0, hK⟩⟩)
  rw [sumRate_def]
  exact (inv_mul_sum_logb_two_le hK hx_pos).trans
    (Real.logb_le_logb_of_le (by norm_num) hmean_pos hmean_bound)

/-! ### 5. SVD Top Singular Vector, Optimal $\mathbf{\Phi}_2$, and Phase Extraction -/

/-- First column $\mathbf{u}_1$ of $U$ in an SVD of a Hermitian PSD matrix is an eigenvector for
$d_0$. -/
theorem posSemidef_svd_first_col_eigenvector {M : ℕ} (hM : 0 < M)
    {A : Matrix (Fin M) (Fin M) ℂ} (hA : A.PosSemidef) (U V : Matrix.unitaryGroup (Fin M) ℂ)
    (d : Fin M → ℝ) (hd : ∀ i, 0 ≤ d i) (hSVD : A = (U : Matrix (Fin M) (Fin M) ℂ) *
      Matrix.diagonal (fun i ↦ (d i : ℂ)) * (V : Matrix (Fin M) (Fin M) ℂ)) :
    A *ᵥ firstSingularVec hM U = (d ⟨0, hM⟩ : ℂ) • firstSingularVec hM U :=
  Matrix.posSemidef_svd_first_col_eigenvector hM hA U V d hd hSVD
/-- `optUnconstrainedVec` has squared norm $M$ and attains the maximum Rayleigh quotient. -/
theorem optUnconstrainedVec_attains_max {M : ℕ} (hM : 0 < M)
    {A : Matrix (Fin M) (Fin M) ℂ} (hA : A.PosSemidef) (U V : Matrix.unitaryGroup (Fin M) ℂ)
    (d : Fin M → ℝ) (hd : ∀ i, 0 ≤ d i) (hSVD : A = (U : Matrix (Fin M) (Fin M) ℂ) *
      Matrix.diagonal (fun i ↦ (d i : ℂ)) * (V : Matrix (Fin M) (Fin M) ℂ)) :
    (∑ m : Fin M, ‖optUnconstrainedVec hM U m‖ ^ 2 = (M : ℝ)) ∧
      ((star (optUnconstrainedVec hM U) ⬝ᵥ (A *ᵥ optUnconstrainedVec hM U)).re =
        (M : ℝ) * d ⟨0, hM⟩) := by
  have hu_norm : ∑ m : Fin M, ‖firstSingularVec hM U m‖ ^ 2 = 1 :=
    Matrix.sum_norm_sq_unitary_col U ⟨0, hM⟩
  have heig := posSemidef_svd_first_col_eigenvector hM hA U V d hd hSVD
  refine ⟨?_, ?_⟩
  · simp only [optUnconstrainedVec_def, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (Real.sqrt_nonneg M), mul_pow, Real.sq_sqrt (Nat.cast_nonneg M),
      ← Finset.mul_sum, hu_norm, mul_one]
  · have hdot : star (firstSingularVec hM U) ⬝ᵥ firstSingularVec hM U = 1 := by
      refine Complex.ext ?_ ?_
      · simpa [dotProduct, Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow,
          Complex.re_sum, Complex.ofReal_re] using hu_norm
      · simp [dotProduct, Complex.conj_mul', ← Complex.ofReal_pow, Complex.im_sum]
    change (star (((Real.sqrt M : ℝ) : ℂ) • firstSingularVec hM U) ⬝ᵥ
      (A *ᵥ (((Real.sqrt M : ℝ) : ℂ) • firstSingularVec hM U))).re = (M : ℝ) * d ⟨0, hM⟩
    rw [Matrix.mulVec_smul, heig, star_smul, smul_dotProduct, dotProduct_smul, dotProduct_smul,
      smul_smul, smul_smul, hdot, smul_eq_mul, mul_one, Complex.star_def, Complex.conj_ofReal,
      ← Complex.ofReal_mul, Real.mul_self_sqrt (Nat.cast_nonneg M), ← Complex.ofReal_mul,
      Complex.ofReal_re]

private lemma det_one_add_allOnesMatrix_mul_re {K M : ℕ} (c : ℝ)
    (hRu : Fin K → Matrix (Fin 1) (Fin M) ℂ) (Φ₂ : Matrix (Fin M) (Fin M) ℂ) :
    (Matrix.det (1 + (c : ℂ) • (allOnesMatrix M * Φ₂ᴴ * mccmMatrix K M hRu * Φ₂))).re =
      1 + c * (star (fun m ↦ (Φ₂ * allOnesCol M) m 0) ⬝ᵥ
        (mccmMatrix K M hRu *ᵥ (fun m ↦ (Φ₂ * allOnesCol M) m 0))).re := by
  have hcol : Φ₂ * allOnesCol M =
      Matrix.of (fun m (_ : Fin 1) ↦ (Φ₂ * allOnesCol M) m 0) := by
    ext m j; fin_cases j; rfl
  rw [show allOnesMatrix M * Φ₂ᴴ * mccmMatrix K M hRu * Φ₂ =
      allOnesMatrix M * (Φ₂ᴴ * mccmMatrix K M hRu * Φ₂) by simp only [Matrix.mul_assoc],
    det_one_add_allOnesMatrix_mul_right,
    show (allOnesCol M)ᴴ * (Φ₂ᴴ * mccmMatrix K M hRu * Φ₂) * allOnesCol M =
      (Φ₂ * allOnesCol M)ᴴ * mccmMatrix K M hRu * (Φ₂ * allOnesCol M) by
      rw [Matrix.conjTranspose_mul]; simp only [Matrix.mul_assoc],
    hcol, col_conjTranspose_mul_quadForm, Complex.add_re, Complex.one_re,
    Complex.re_ofReal_mul]
  rfl

private lemma det_one_add_allOnesMatrix_diag_re {K M : ℕ} (c : ℝ)
    (hRu : Fin K → Matrix (Fin 1) (Fin M) ℂ) (v : Fin M → ℂ) :
    (Matrix.det (1 + (c : ℂ) • (allOnesMatrix M * (Matrix.diagonal v)ᴴ *
        mccmMatrix K M hRu * Matrix.diagonal v))).re =
      1 + c * (star v ⬝ᵥ (mccmMatrix K M hRu *ᵥ v)).re := by
  rw [det_one_add_allOnesMatrix_mul_re, diagonal_mul_allOnesCol]; rfl

/-- Global optimality of `optUnconstrainedDiag` for the MCCM log-determinant objective over all
diagonal $\mathbf{\Phi}_2 = \mathrm{diag}(\mathbf{w})$ with $\|\mathbf{w}\|_2^2 \le M$. -/
theorem optUnconstrainedDiag_maximizes_mccmLogDet {K M : ℕ} (hK : 0 < K) (hM : 0 < M)
    {c : ℝ} (hc : 0 ≤ c) (hRu : Fin K → Matrix (Fin 1) (Fin M) ℂ)
    (U V : Matrix.unitaryGroup (Fin M) ℂ) (d : Fin M → ℝ) (hd : ∀ i, 0 ≤ d i)
    (hanti : Antitone d) (hSVD : mccmMatrix K M hRu = (U : Matrix (Fin M) (Fin M) ℂ) *
      Matrix.diagonal (fun i ↦ (d i : ℂ)) * (V : Matrix (Fin M) (Fin M) ℂ))
    (w : Fin M → ℂ) (hw : ∑ m : Fin M, ‖w m‖ ^ 2 ≤ (M : ℝ)) :
    Real.logb 2 (Matrix.det (1 + (c : ℂ) • (allOnesMatrix M * (Matrix.diagonal w)ᴴ *
          mccmMatrix K M hRu * Matrix.diagonal w))).re ≤
      Real.logb 2 (Matrix.det (1 + (c : ℂ) • (allOnesMatrix M * (optUnconstrainedDiag hM U)ᴴ *
          mccmMatrix K M hRu * optUnconstrainedDiag hM U))).re ∧
      Real.logb 2 (Matrix.det (1 + (c : ℂ) • (allOnesMatrix M * (optUnconstrainedDiag hM U)ᴴ *
          mccmMatrix K M hRu * optUnconstrainedDiag hM U))).re =
        Real.logb 2 (1 + c * (M : ℝ) * d ⟨0, hM⟩) := by
  have hmax := optUnconstrainedVec_attains_max hM (posSemidef_mccmMatrix K M hRu) U V d hd hSVD
  have hrhs_eq :
      Real.logb 2 (Matrix.det (1 + (c : ℂ) • (allOnesMatrix M * (optUnconstrainedDiag hM U)ᴴ *
          mccmMatrix K M hRu * optUnconstrainedDiag hM U))).re =
        Real.logb 2 (1 + c * (M : ℝ) * d ⟨0, hM⟩) := by
    rw [optUnconstrainedDiag_def, det_one_add_allOnesMatrix_diag_re, hmax.2]; ring_nf
  refine ⟨?_, hrhs_eq⟩
  rw [hrhs_eq, det_one_add_allOnesMatrix_diag_re]
  have hquad_nonneg : 0 ≤ (star w ⬝ᵥ (mccmMatrix K M hRu *ᵥ w)).re := by
    rw [← col_conjTranspose_mul_quadForm, re_mccmMatrix_quadForm]
    have hKpos : (0 : ℝ) < K := Nat.cast_pos.mpr hK; positivity
  have hquad_le : (star w ⬝ᵥ (mccmMatrix K M hRu *ᵥ w)).re ≤ (M : ℝ) * d ⟨0, hM⟩ := by
    have h1 := Matrix.posSemidef_quadForm_le_singularValue_zero hM U V d hd hanti hSVD w
    have h2 := mul_le_mul_of_nonneg_left hw (hd ⟨0, hM⟩); linarith
  apply Real.logb_le_logb_of_le (by norm_num) (by positivity); nlinarith
/-- General MCCM log-determinant upper bound $\log_2 \det(\mathbf{I}_M + c \mathbf{B}_M
\mathbf{\Phi}_2^* \mathbf{R}_{\mathrm{MCCM}} \mathbf{\Phi}_2) \le \log_2(1 + c M d_0)$
under the norm constraint $\|\mathbf{\Phi}_2 \mathbf{1}_M\|_2^2 \le M$. -/
theorem mccmLogDet_le_of_colNormSq_le {K M : ℕ} (hK : 0 < K) (hM : 0 < M) {c : ℝ} (hc : 0 ≤ c)
    (hRu : Fin K → Matrix (Fin 1) (Fin M) ℂ)
    (U V : Matrix.unitaryGroup (Fin M) ℂ) (d : Fin M → ℝ) (hd : ∀ i, 0 ≤ d i)
    (hanti : Antitone d)
    (hSVD : mccmMatrix K M hRu = (U : Matrix (Fin M) (Fin M) ℂ) *
      Matrix.diagonal (fun i ↦ (d i : ℂ)) * (V : Matrix (Fin M) (Fin M) ℂ))
    (Φ₂ : Matrix (Fin M) (Fin M) ℂ)
    (hw : ∑ m : Fin M, ‖(Φ₂ * allOnesCol M) m 0‖ ^ 2 ≤ (M : ℝ)) :
    Real.logb 2 (Matrix.det (1 + (c : ℂ) • (allOnesMatrix M * Φ₂ᴴ * mccmMatrix K M hRu * Φ₂))).re ≤
      Real.logb 2 (1 + c * (M : ℝ) * d ⟨0, hM⟩) := by
  let w : Fin M → ℂ := fun m ↦ (Φ₂ * allOnesCol M) m 0
  rw [det_one_add_allOnesMatrix_mul_re]
  have hquad_nonneg : 0 ≤ (star w ⬝ᵥ (mccmMatrix K M hRu *ᵥ w)).re := by
    rw [← col_conjTranspose_mul_quadForm, re_mccmMatrix_quadForm]
    have hKpos : (0 : ℝ) < K := Nat.cast_pos.mpr hK; positivity
  have hquad_le : (star w ⬝ᵥ (mccmMatrix K M hRu *ᵥ w)).re ≤ (M : ℝ) * d ⟨0, hM⟩ := by
    have h1 := Matrix.posSemidef_quadForm_le_singularValue_zero hM U V d hd hanti hSVD w
    have h2 := mul_le_mul_of_nonneg_left hw (hd ⟨0, hM⟩); linarith
  apply Real.logb_le_logb_of_le (by norm_num) (by positivity); nlinarith
/-- Unitary-matrix specialization of `mccmLogDet_le_of_colNormSq_le` for any
$\mathbf{\Phi}_2 \in \mathrm{U}(M)$. -/
theorem mccmLogDet_le_of_unitary {K M : ℕ} (hK : 0 < K) (hM : 0 < M) {c : ℝ} (hc : 0 ≤ c)
    (hRu : Fin K → Matrix (Fin 1) (Fin M) ℂ)
    (U V : Matrix.unitaryGroup (Fin M) ℂ) (d : Fin M → ℝ) (hd : ∀ i, 0 ≤ d i)
    (hanti : Antitone d)
    (hSVD : mccmMatrix K M hRu = (U : Matrix (Fin M) (Fin M) ℂ) *
      Matrix.diagonal (fun i ↦ (d i : ℂ)) * (V : Matrix (Fin M) (Fin M) ℂ))
    (Φ₂ : Matrix.unitaryGroup (Fin M) ℂ) :
    Real.logb 2 (Matrix.det (1 + (c : ℂ) • (allOnesMatrix M *
        (Φ₂ : Matrix (Fin M) (Fin M) ℂ)ᴴ * mccmMatrix K M hRu *
        (Φ₂ : Matrix (Fin M) (Fin M) ℂ)))).re ≤
      Real.logb 2 (1 + c * (M : ℝ) * d ⟨0, hM⟩) := by
  let U₂ : Matrix (Fin M) (Fin M) ℂ := Φ₂
  have hU₂ : U₂ᴴ * U₂ = 1 := Matrix.mem_unitaryGroup_iff'.mp Φ₂.2
  have hcol_sq : (((U₂ * allOnesCol M)ᴴ * (U₂ * allOnesCol M)) 0 0).re = (M : ℝ) := by
    rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc U₂ᴴ, hU₂,
      Matrix.one_mul, Matrix.mul_apply, Complex.re_sum]
    simp
  have hcol_norm : (((U₂ * allOnesCol M)ᴴ * (U₂ * allOnesCol M)) 0 0).re =
      ∑ m : Fin M, ‖(U₂ * allOnesCol M) m 0‖ ^ 2 := by
    rw [Matrix.mul_apply, Complex.re_sum]
    exact Finset.sum_congr rfl fun m _ ↦ by
      simp only [Matrix.conjTranspose_apply, Complex.star_def, mul_comm, Complex.mul_conj,
        Complex.normSq_eq_norm_sq, Complex.ofReal_re]
  exact mccmLogDet_le_of_colNormSq_le hK hM hc hRu U V d hd hanti hSVD U₂
    (le_of_eq (hcol_norm.symm.trans hcol_sq))
/-- Every entry produced by `phaseExtractVec` has unit modulus. -/
theorem norm_phaseExtractVec {M : ℕ} (u : Fin M → ℂ) (m : Fin M) :
    ‖phaseExtractVec u m‖ = 1 := Matrix.norm_phaseExtract u m
/-- Phase-alignment identity: $\overline{u_m} \cdot \mathrm{phaseExtract}(u_m) = |u_m|$. -/
theorem star_mul_phaseExtractVec {M : ℕ} (u : Fin M → ℂ) (m : Fin M) :
    star (u m) * phaseExtractVec u m = ((‖u m‖ : ℝ) : ℂ) := Matrix.star_mul_phaseExtract u m
/-- `phaseExtractMatrix` satisfies the RIS diagonal unit-modulus constraint. -/
theorem isUnitModulusDiag_phaseExtractMatrix {M : ℕ} (u : Fin M → ℂ) :
    IsUnitModulusDiag (phaseExtractMatrix u) :=
  (isUnitModulusDiag_def _).mpr
    ⟨fun _ _ hij ↦ Matrix.diagonal_apply_ne _ hij,
      fun m ↦ by rw [phaseExtractMatrix_def, Matrix.diagonal_apply_eq, norm_phaseExtractVec]⟩
/-- `phaseExtractMatrix` belongs to the complex unitary group $U(M)$. -/
theorem phaseExtractMatrix_mem_unitaryGroup {M : ℕ} (u : Fin M → ℂ) :
    phaseExtractMatrix u ∈ Matrix.unitaryGroup (Fin M) ℂ :=
  isUnitModulusDiag_mem_unitaryGroup (isUnitModulusDiag_phaseExtractMatrix u)
/-- MCCM phase extraction guarantee via `Matrix.posSemidef_svd_phaseExtract_quadForm_ge`. -/
theorem mccm_phaseExtract_quadForm_ge {K M : ℕ} (hM : 0 < M)
    (hRu : Fin K → Matrix (Fin 1) (Fin M) ℂ) (U V : Matrix.unitaryGroup (Fin M) ℂ)
    (d : Fin M → ℝ) (hd : ∀ i, 0 ≤ d i) (hSVD : mccmMatrix K M hRu =
      (U : Matrix (Fin M) (Fin M) ℂ) *
      Matrix.diagonal (fun i ↦ (d i : ℂ)) * (V : Matrix (Fin M) (Fin M) ℂ)) :
    let u₁ := firstSingularVec hM U; let w₂ := phaseExtractMatrix u₁ * allOnesCol M
    d ⟨0, hM⟩ ≤ d ⟨0, hM⟩ * (∑ m : Fin M, ‖u₁ m‖) ^ 2 ∧
      d ⟨0, hM⟩ * (∑ m : Fin M, ‖u₁ m‖) ^ 2 ≤ ((w₂ᴴ * mccmMatrix K M hRu * w₂) 0 0).re := by
  intro u₁ w₂
  have h := Matrix.posSemidef_svd_phaseExtract_quadForm_ge hM (posSemidef_mccmMatrix K M hRu)
    U V d hd hSVD
  have hquad : ((w₂ᴴ * mccmMatrix K M hRu * w₂) 0 0).re =
      (star (Matrix.phaseExtract u₁) ⬝ᵥ (mccmMatrix K M hRu *ᵥ Matrix.phaseExtract u₁)).re := by
    rw [show w₂ = Matrix.of (fun m (_ : Fin 1) ↦ Matrix.phaseExtract u₁ m) from
      diagonal_mul_allOnesCol (Matrix.phaseExtract u₁), col_conjTranspose_mul_quadForm]
  exact ⟨h.1, hquad ▸ h.2⟩
/-- Three-part log-determinant sandwich for SVD phase extraction:
$\log_2(1 + c d_0) \le \log_2(1 + c d_0 \|\mathbf{u}_1\|_1^2) \le
\log_2 \det(\mathbf{I}_M + c \mathbf{B}_M \mathbf{\Phi}_2^* \mathbf{R}_{\mathrm{MCCM}}
\mathbf{\Phi}_2) \le \log_2(1 + c M d_0)$. -/
theorem mccm_phaseExtract_logDet_sandwich {K M : ℕ} (hK : 0 < K) (hM : 0 < M) {c : ℝ} (hc : 0 ≤ c)
    (hRu : Fin K → Matrix (Fin 1) (Fin M) ℂ)
    (U V : Matrix.unitaryGroup (Fin M) ℂ) (d : Fin M → ℝ) (hd : ∀ i, 0 ≤ d i)
    (hanti : Antitone d)
    (hSVD : mccmMatrix K M hRu = (U : Matrix (Fin M) (Fin M) ℂ) *
      Matrix.diagonal (fun i ↦ (d i : ℂ)) * (V : Matrix (Fin M) (Fin M) ℂ)) :
    let u₁ := firstSingularVec hM U
    let Φ₂ := phaseExtractMatrix u₁
    Real.logb 2 (1 + c * d ⟨0, hM⟩) ≤
        Real.logb 2 (1 + c * d ⟨0, hM⟩ * (∑ m : Fin M, ‖u₁ m‖) ^ 2) ∧
      Real.logb 2 (1 + c * d ⟨0, hM⟩ * (∑ m : Fin M, ‖u₁ m‖) ^ 2) ≤
        Real.logb 2 (Matrix.det (1 + (c : ℂ) •
          (allOnesMatrix M * Φ₂ᴴ * mccmMatrix K M hRu * Φ₂))).re ∧
      Real.logb 2 (Matrix.det (1 + (c : ℂ) •
          (allOnesMatrix M * Φ₂ᴴ * mccmMatrix K M hRu * Φ₂))).re ≤
        Real.logb 2 (1 + c * (M : ℝ) * d ⟨0, hM⟩) := by
  intro u₁ Φ₂
  have hquad := mccm_phaseExtract_quadForm_ge hM hRu U V d hd hSVD
  have hd0 : 0 ≤ d ⟨0, hM⟩ := hd ⟨0, hM⟩
  refine ⟨?_, ?_, ?_⟩
  · apply Real.logb_le_logb_of_le (by norm_num) (by positivity)
    nlinarith [hquad.1]
  · have hdet :
        (Matrix.det (1 + (c : ℂ) • (allOnesMatrix M * Φ₂ᴴ * mccmMatrix K M hRu * Φ₂))).re =
          1 + c * (((phaseExtractMatrix u₁ * allOnesCol M)ᴴ * mccmMatrix K M hRu *
            (phaseExtractMatrix u₁ * allOnesCol M)) 0 0).re := by
      rw [show Φ₂ = Matrix.diagonal (phaseExtractVec u₁) from phaseExtractMatrix_def u₁,
        det_one_add_allOnesMatrix_diag_re, ← col_conjTranspose_mul_quadForm,
        ← diagonal_mul_allOnesCol, ← phaseExtractMatrix_def u₁]
    rw [hdet]
    apply Real.logb_le_logb_of_le (by norm_num) (by positivity)
    nlinarith [hquad.2]
  · have hw : ∑ m : Fin M, ‖(Φ₂ * allOnesCol M) m 0‖ ^ 2 ≤ (M : ℝ) := by
      have hcol : ∀ m : Fin M, ‖(Φ₂ * allOnesCol M) m 0‖ = 1 := fun m ↦ by
        rw [show Φ₂ = Matrix.diagonal (phaseExtractVec u₁) from phaseExtractMatrix_def u₁,
          diagonal_mul_allOnesCol, Matrix.of_apply, norm_phaseExtractVec]
      simp [hcol]
    exact mccmLogDet_le_of_colNormSq_le hK hM hc hRu U V d hd hanti hSVD Φ₂ hw
/-- Existence of an SVD of `mccmMatrix` yielding a constant-modulus RIS matrix `mccmRisMatrix`
that achieves the Rayleigh-quotient lower bound $\sigma_0 \|\mathbf{u}_1\|_1^2 \ge \sigma_0$. -/
theorem exists_mccmRisMatrix_guarantee {K M : ℕ} (hM : 0 < M) (θBR : ℝ)
    (hRu : Fin K → Matrix (Fin 1) (Fin M) ℂ) :
    ∃ (U V : Matrix.unitaryGroup (Fin M) ℂ) (d : Fin M → ℝ),
      (∀ i, 0 ≤ d i) ∧ Antitone d ∧ mccmMatrix K M hRu = (U : Matrix (Fin M) (Fin M) ℂ) *
        Matrix.diagonal (fun i ↦ (d i : ℂ)) * (V : Matrix (Fin M) (Fin M) ℂ) ∧
      IsUnitModulusDiag (mccmRisMatrix θBR (firstSingularVec hM U)) ∧
      (let u₁ := firstSingularVec hM U; let w₂ := phaseExtractMatrix u₁ * allOnesCol M
       d ⟨0, hM⟩ ≤ d ⟨0, hM⟩ * (∑ m : Fin M, ‖u₁ m‖) ^ 2 ∧
         d ⟨0, hM⟩ * (∑ m : Fin M, ‖u₁ m‖) ^ 2 ≤ ((w₂ᴴ * mccmMatrix K M hRu * w₂) 0 0).re) := by
  obtain ⟨U, V, hSVD⟩ := Matrix.exists_unitary_mul_diagonal_mul_unitary (mccmMatrix K M hRu)
  let d : Fin M → ℝ := fun i ↦ (Matrix.toEuclideanLin (mccmMatrix K M hRu)).singularValues i
  refine ⟨U, V, d, fun i ↦ LinearMap.singularValues_nonneg _ i,
    fun _ _ hij ↦ LinearMap.singularValues_antitone _ hij, hSVD, ?_,
    mccm_phaseExtract_quadForm_ge hM hRu U V d (fun i ↦ LinearMap.singularValues_nonneg _ i) hSVD⟩
  rw [mccmRisMatrix_def]
  exact (isUnitModulusDiag_phaseExtractMatrix _).mul
    (InformationTheory.isUnimodularDiag_phaseShiftDiag _)
/-- Central-subcarrier BS–RIS receiver phase cancels the physical BS–RIS spatial phase at
$f_{\mathrm{c}}$. -/
theorem centralNlosRxPhase_eq_neg_spatialAnglePhysical {c fc : ℝ} (hc : c ≠ 0) (hfc : fc ≠ 0)
    (θBR : ℝ) {M : ℕ} (m : Fin M) :
    centralNlosRxPhase θBR m = -(2 * Real.pi * (m.1 : ℝ) * spatialAnglePhysical c fc fc θBR) := by
  rw [centralNlosRxPhase_def, spatialAnglePhysical_def, halfWavelength_def]; field_simp
/-- Global $\ell_1$ optimality of `centralNlosRxPhase` across the OFDM subcarrier grid. -/
theorem centralNlosRxPhase_minimizes_l1 {K M : ℕ} (hK : 0 < K)
    {c fc : ℝ} (hc : c ≠ 0) (hfc : fc ≠ 0) (fs θBR : ℝ) (m : Fin M) (φ₁m : ℝ) :
    (1 / (K : ℝ)) * ∑ k : Fin K,
        |-(2 * Real.pi * (m.1 : ℝ) * spatialAnglePhysical c fc (subcarrierFreq fc fs K k) θBR) -
          centralNlosRxPhase θBR m| ≤
      (1 / (K : ℝ)) * ∑ k : Fin K,
        |-(2 * Real.pi * (m.1 : ℝ) * spatialAnglePhysical c fc (subcarrierFreq fc fs K k) θBR) -
          φ₁m| :=
  mul_le_mul_of_nonneg_left (sum_abs_sub_symm_min _ (centralNlosRxPhase θBR m)
    (centralNlosRxPhase_symm hc hfc fs θBR m) φ₁m) (one_div_nonneg.mpr (Nat.cast_pos.mpr hK).le)
/-- Global $\ell_2$ optimality of `centralNlosRxPhase` across the OFDM subcarrier grid. -/
theorem centralNlosRxPhase_minimizes_l2 {K M : ℕ} (hK : 0 < K)
    {c fc : ℝ} (hc : c ≠ 0) (hfc : fc ≠ 0) (fs θBR : ℝ) (m : Fin M) (φ₁m : ℝ) :
    (1 / (K : ℝ)) * ∑ k : Fin K,
        (-(2 * Real.pi * (m.1 : ℝ) * spatialAnglePhysical c fc (subcarrierFreq fc fs K k) θBR) -
          centralNlosRxPhase θBR m) ^ 2 ≤
      (1 / (K : ℝ)) * ∑ k : Fin K,
        (-(2 * Real.pi * (m.1 : ℝ) * spatialAnglePhysical c fc (subcarrierFreq fc fs K k) θBR) -
          φ₁m) ^ 2 := by
  rw [sum_sq_sub_symm_min _ (centralNlosRxPhase θBR m)
    (centralNlosRxPhase_symm hc hfc fs θBR m) φ₁m]
  exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (by positivity))
    (one_div_nonneg.mpr (Nat.cast_pos.mpr hK).le)
/-- The combined MCCM RIS matrix satisfies the diagonal constant-modulus constraint and is
unitary. -/
theorem isUnitModulusDiag_mccmRisMatrix {M : ℕ} (θBR : ℝ) (u₁ : Fin M → ℂ) :
    IsUnitModulusDiag (mccmRisMatrix θBR u₁) ∧
      mccmRisMatrix θBR u₁ ∈ Matrix.unitaryGroup (Fin M) ℂ := by
  have hdiag : IsUnitModulusDiag (mccmRisMatrix θBR u₁) := by
    rw [mccmRisMatrix_def]
    exact (isUnitModulusDiag_phaseExtractMatrix u₁).mul
      (InformationTheory.isUnimodularDiag_phaseShiftDiag _)
  exact ⟨hdiag, isUnitModulusDiag_mem_unitaryGroup hdiag⟩

end Papers.arxiv_2103_11105

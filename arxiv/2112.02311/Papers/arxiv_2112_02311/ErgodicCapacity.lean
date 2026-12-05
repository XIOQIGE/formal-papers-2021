module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anastasios Papazafeiropoulos, "Ergodic
   Capacity of IRS-Assisted MIMO Systems with Correlation and Practical Phase-Shift Modeling",
   arXiv:2112.02311 (v1), https://arxiv.org/abs/2112.02311. Original paper copyright (c) 2021
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.MeasureTheory.Integral.Prod
public import Papers.arxiv_2112_02311.SystemModel
public import TauCeti.Analysis.InnerProductSpace.CourantFischer
public import TauCeti.Analysis.Matrix.Eigenvalues.Basic

import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.Probability.Distributions.Gaussian.Real
import TauCeti.Analysis.Matrix.Spectrum

/-!
# Ergodic Capacity of IRS-Assisted MIMO Systems

Formalization (under standard Lean axioms) of instantaneous mutual information, ergodic capacity,
Hermitian log-determinant properties, algebraic and spectral capacity reductions, and the
one-dimensional unordered eigenvalue integral representation for IRS-assisted MIMO channels with
spatial correlation and practical phase-shift modeling.

## Main declarations

* `Papers.arxiv_2112_02311.instCapacity`, `Papers.arxiv_2112_02311.ergodicCapacity`,
  `Papers.arxiv_2112_02311.normalizedInputCov`, `Papers.arxiv_2112_02311.linkSnr`,
  `Papers.arxiv_2112_02311.trace_normalizedInputCov`,
  `Papers.arxiv_2112_02311.instCapacity_nonneg`,
  `Papers.arxiv_2112_02311.ergodicCapacity_nonneg`,
  `Papers.arxiv_2112_02311.instCapacity_zero_snr`,
  `Papers.arxiv_2112_02311.ergodicCapacity_zero_snr`,
  `Papers.arxiv_2112_02311.instCapacity_zero_rbm`,
  `Papers.arxiv_2112_02311.ergodicCapacity_zero_rbm`.
* `Papers.arxiv_2112_02311.det_one_add_smul_isHermitian_eq_prod`,
  `Papers.arxiv_2112_02311.re_det_one_add_smul_isHermitian`,
  `Papers.arxiv_2112_02311.im_det_one_add_smul_isHermitian`,
  `Papers.arxiv_2112_02311.logb_re_det_one_add_smul_nonneg`,
  `Papers.arxiv_2112_02311.logb_re_det_one_add_smul_eq_sum`,
  `Papers.arxiv_2112_02311.eigenvalues₀_mono_of_le`,
  `Papers.arxiv_2112_02311.logb_det_one_add_smul_mono`,
  `Papers.arxiv_2112_02311.instCapacity_mono_snr`,
  `Papers.arxiv_2112_02311.instCapacity_mono_of_conjTranspose_mul_le`,
  `Papers.arxiv_2112_02311.instCapacity_mono_kappa`,
  `Papers.arxiv_2112_02311.instCapacity_anti_xi`,
  `Papers.arxiv_2112_02311.instCapacity_le_ideal`.
* `Papers.arxiv_2112_02311.instCapacity_eq_expanded`,
  `Papers.arxiv_2112_02311.ergodicCapacity_eq_expanded`,
  `Papers.arxiv_2112_02311.ergodicCapacity_eq_expanded_naive_ne`,
  `Papers.arxiv_2112_02311.instCapacity_eq_expanded_naive_ne`,
  `Papers.arxiv_2112_02311.ergodicCapacity_eq_diagonalized`,
  `Papers.arxiv_2112_02311.ergodicCapacity_eq_diagonalized_of_commute`,
  `Papers.arxiv_2112_02311.ergodicCapacity_ne_diagonalized_unconjugated`.
* `Papers.arxiv_2112_02311.unorderedEigenvalueCapacity`,
  `Papers.arxiv_2112_02311.expectation_logb_det_eq_unorderedEigenvalueCapacity`.

## Source correspondence

Formalizes `CapacityIRS.tex` (`arXiv:2112.02311v1`),
Section III.A eqs. (4)--(8) and eq. (15).

## Formalization Notes

* **Expanded capacity determinant (`CapacityIRS.tex`, Section III.A, eq. (7))**: Eq. (7) prints
  `R₁` instead of `R₁^{1/2}` on the left of `X₁` while
  keeping `R₁^{1/2}` on the right of `X₁ᴴ` (corrected in eq. (8)).
  `ergodicCapacity_eq_expanded_naive_ne` proves that this expectation differs strictly from
  `ergodicCapacity` at `(K, N, M) = (1, 1, 1)` with `R₁ = 4 • 1` (and
  `instCapacity_eq_expanded_naive_ne` shows the pointwise discrepancy at `(1, 2, 1)`), whereas
  `ergodicCapacity_eq_expanded` and `instCapacity_eq_expanded` hold identically with `CFC.sqrt R₁`.
* **Eigenbasis conjugation of `Θ` in diagonalized capacity (`CapacityIRS.tex`, Section III.A,
  eq. (8))**: Diagonalizing `R₁, T₁, R₂, T₂` via their eigenvector unitaries
  conjugates `Θ` to `UT₂ᴴ * Θ * UR₁` (`ergodicCapacity_eq_diagonalized`), reducing to `Θ` itself
  when `UT₂ᴴ * Θ * UR₁ = Θ` (`ergodicCapacity_eq_diagonalized_of_commute`). Without this
  condition, `ergodicCapacity_ne_diagonalized_unconjugated` proves at `(K, N, M) = (1, 2, 1)` with
  unit-diagonal PSD `R₁ = T₂ = [[1, 1], [1, 1]]` and lossless passive `Θ = practicalRBM 1 0 0
  ![0, π] = diag(1, -1)` that the true ergodic capacity is `0`, while the unconjugated diagonalized
  expectation is strictly positive.
-/

public section

noncomputable section

open Complex Filter Finset Function MeasureTheory ProbabilityTheory Real Set
open scoped ComplexOrder ENNReal InnerProductSpace Matrix MatrixOrder NNReal

namespace Papers.arxiv_2112_02311

/-! ### Instantaneous mutual information and ergodic capacity -/

section ErgodicCapacityDefs

/-- Instantaneous mutual information (in bps/Hz) of an IRS-assisted MIMO channel `(H₁, Θ, H₂)`. -/
def instCapacity {K N M : ℕ} (snr : ℝ) (H₁ : Matrix (Fin N) (Fin M) ℂ)
    (Θ : Matrix (Fin N) (Fin N) ℂ) (H₂ : Matrix (Fin K) (Fin N) ℂ)
    (Q : Matrix (Fin M) (Fin M) ℂ) : ℝ :=
  Real.logb 2 ((1 + ((snr / (M : ℝ) : ℝ) : ℂ) •
    (cascadedChannel H₁ Θ H₂ * Q * (cascadedChannel H₁ Θ H₂)ᴴ)).det.re)

/-- Definitional expansion of `instCapacity`. -/
theorem instCapacity_def {K N M : ℕ} (snr : ℝ) (H₁ : Matrix (Fin N) (Fin M) ℂ)
    (Θ : Matrix (Fin N) (Fin N) ℂ) (H₂ : Matrix (Fin K) (Fin N) ℂ)
    (Q : Matrix (Fin M) (Fin M) ℂ) :
    instCapacity snr H₁ Θ H₂ Q = Real.logb 2 ((1 + ((snr / (M : ℝ) : ℝ) : ℂ) •
      (cascadedChannel H₁ Θ H₂ * Q * (cascadedChannel H₁ Θ H₂)ᴴ)).det.re) := (rfl)

/-- Ergodic capacity of an IRS-assisted MIMO system under Kronecker-correlated Rayleigh fading. -/
def ergodicCapacity {K N M : ℕ} (snr : ℝ) (R₁ : Matrix (Fin N) (Fin N) ℂ)
    (T₁ : Matrix (Fin M) (Fin M) ℂ) (R₂ : Matrix (Fin K) (Fin K) ℂ)
    (T₂ : Matrix (Fin N) (Fin N) ℂ) (Θ : Matrix (Fin N) (Fin N) ℂ)
    (Q : Matrix (Fin M) (Fin M) ℂ) : ℝ :=
  ∫ p : Matrix (Fin N) (Fin M) ℂ × Matrix (Fin K) (Fin N) ℂ,
    instCapacity snr (kroneckerChannel R₁ T₁ p.1) Θ (kroneckerChannel R₂ T₂ p.2) Q
    ∂((unitComplexMatrixMeasure N M).prod (unitComplexMatrixMeasure K N))

/-- Definitional expansion of `ergodicCapacity`. -/
theorem ergodicCapacity_def {K N M : ℕ} (snr : ℝ) (R₁ : Matrix (Fin N) (Fin N) ℂ)
    (T₁ : Matrix (Fin M) (Fin M) ℂ) (R₂ : Matrix (Fin K) (Fin K) ℂ)
    (T₂ : Matrix (Fin N) (Fin N) ℂ) (Θ : Matrix (Fin N) (Fin N) ℂ)
    (Q : Matrix (Fin M) (Fin M) ℂ) :
    ergodicCapacity snr R₁ T₁ R₂ T₂ Θ Q =
      ∫ p : Matrix (Fin N) (Fin M) ℂ × Matrix (Fin K) (Fin N) ℂ,
        instCapacity snr (kroneckerChannel R₁ T₁ p.1) Θ (kroneckerChannel R₂ T₂ p.2) Q
        ∂((unitComplexMatrixMeasure N M).prod (unitComplexMatrixMeasure K N)) := (rfl)

/-- Energy-normalized input covariance matrix `Q = (M / E[‖x‖²]) R_{xx}`. -/
def normalizedInputCov {M : ℕ} (Rxx : Matrix (Fin M) (Fin M) ℂ) (exSq : ℝ) :
    Matrix (Fin M) (Fin M) ℂ := (((M : ℝ) / exSq : ℝ) : ℂ) • Rxx

/-- Definitional expansion of `normalizedInputCov`. -/
theorem normalizedInputCov_def {M : ℕ} (Rxx : Matrix (Fin M) (Fin M) ℂ) (exSq : ℝ) :
    normalizedInputCov Rxx exSq = (((M : ℝ) / exSq : ℝ) : ℂ) • Rxx := (rfl)

/-- Average signal-to-noise ratio `SNR = E[‖x‖²] / (σ² / K)`. -/
def linkSnr (K : ℕ) (exSq sigmaSq : ℝ) : ℝ := exSq / (sigmaSq / (K : ℝ))

/-- Definitional expansion of `linkSnr`. -/
theorem linkSnr_def (K : ℕ) (exSq sigmaSq : ℝ) :
    linkSnr K exSq sigmaSq = exSq / (sigmaSq / (K : ℝ)) := (rfl)

/-- When `tr(R_{xx}) = E[‖x‖²]` and `E[‖x‖²] ≠ 0`, the normalized covariance has trace `M`. -/
theorem trace_normalizedInputCov {M : ℕ} (Rxx : Matrix (Fin M) (Fin M) ℂ) {exSq : ℝ}
    (hRxx : Rxx.trace = (exSq : ℂ)) (hex : exSq ≠ 0) :
    (normalizedInputCov Rxx exSq).trace = (M : ℂ) := by
  rw [normalizedInputCov_def, Matrix.trace_smul, smul_eq_mul, hRxx, ← Complex.ofReal_mul,
    div_mul_cancel₀ _ hex, Complex.ofReal_natCast]

/-- Instantaneous mutual information vanishes at `snr = 0`. -/
theorem instCapacity_zero_snr {K N M : ℕ} (H₁ : Matrix (Fin N) (Fin M) ℂ)
    (Θ : Matrix (Fin N) (Fin N) ℂ) (H₂ : Matrix (Fin K) (Fin N) ℂ)
    (Q : Matrix (Fin M) (Fin M) ℂ) :
    instCapacity 0 H₁ Θ H₂ Q = 0 := by simp [instCapacity_def]

/-- Ergodic capacity vanishes at `snr = 0`. -/
theorem ergodicCapacity_zero_snr {K N M : ℕ} (R₁ : Matrix (Fin N) (Fin N) ℂ)
    (T₁ : Matrix (Fin M) (Fin M) ℂ) (R₂ : Matrix (Fin K) (Fin K) ℂ)
    (T₂ : Matrix (Fin N) (Fin N) ℂ) (Θ : Matrix (Fin N) (Fin N) ℂ)
    (Q : Matrix (Fin M) (Fin M) ℂ) :
    ergodicCapacity 0 R₁ T₁ R₂ T₂ Θ Q = 0 := by
  simp [ergodicCapacity_def, instCapacity_zero_snr]

/-- Instantaneous mutual information vanishes in the no-IRS baseline `Θ = 0`. -/
theorem instCapacity_zero_rbm {K N M : ℕ} (snr : ℝ) (H₁ : Matrix (Fin N) (Fin M) ℂ)
    (H₂ : Matrix (Fin K) (Fin N) ℂ) (Q : Matrix (Fin M) (Fin M) ℂ) :
    instCapacity snr H₁ 0 H₂ Q = 0 := by simp [instCapacity_def, cascadedChannel_def]

/-- Ergodic capacity vanishes in the no-IRS baseline `Θ = 0`. -/
theorem ergodicCapacity_zero_rbm {K N M : ℕ} (snr : ℝ) (R₁ : Matrix (Fin N) (Fin N) ℂ)
    (T₁ : Matrix (Fin M) (Fin M) ℂ) (R₂ : Matrix (Fin K) (Fin K) ℂ)
    (T₂ : Matrix (Fin N) (Fin N) ℂ) (Q : Matrix (Fin M) (Fin M) ℂ) :
    ergodicCapacity snr R₁ T₁ R₂ T₂ 0 Q = 0 := by
  simp [ergodicCapacity_def, instCapacity_zero_rbm]

end ErgodicCapacityDefs

/-! ### Hermitian PSD determinant identities and Loewner monotonicity -/

section HermitianLogDet

/-- For Hermitian `A` and real `c`, `det (1 + c • A) = ∏ i, (1 + c * λ_i(A))`. -/
theorem det_one_add_smul_isHermitian_eq_prod {K : ℕ} {A : Matrix (Fin K) (Fin K) ℂ}
    (hA : A.IsHermitian) (c : ℝ) :
    (1 + (c : ℂ) • A).det = ∏ i, ((1 + c * hA.eigenvalues₀ i : ℝ) : ℂ) := by
  have hsub : (1 + (c : ℂ) • A) = (1 - (-(c : ℂ)) • A) := by rw [neg_smul, sub_neg_eq_add]
  rw [hsub, hA.det_one_sub_smul]
  obtain ⟨e, he⟩ : ∃ e : Fin (Fintype.card (Fin K)) ≃ Fin K,
      ∀ i, hA.eigenvalues (e i) = hA.eigenvalues₀ i :=
    ⟨Fintype.equivOfCardEq (Fintype.card_fin _), hA.eigenvalues_apply_equivOfCardEq⟩
  refine (Fintype.prod_equiv e _ _ fun i ↦ ?_).symm
  rw [he i]
  push_cast
  rw [neg_mul, sub_neg_eq_add]
  rfl

/-- The real part of `det (1 + c • A)` for Hermitian `A` and real `c` is `∏ i, (1 + c * λ_i(A))`. -/
theorem re_det_one_add_smul_isHermitian {K : ℕ} {A : Matrix (Fin K) (Fin K) ℂ}
    (hA : A.IsHermitian) (c : ℝ) :
    (1 + (c : ℂ) • A).det.re = ∏ i, (1 + c * hA.eigenvalues₀ i) := by
  rw [det_one_add_smul_isHermitian_eq_prod hA c, ← Complex.ofReal_prod, Complex.ofReal_re]

/-- The imaginary part of `det (1 + c • A)` vanishes for Hermitian `A` and real `c`. -/
theorem im_det_one_add_smul_isHermitian {K : ℕ} {A : Matrix (Fin K) (Fin K) ℂ}
    (hA : A.IsHermitian) (c : ℝ) : (1 + (c : ℂ) • A).det.im = 0 := by
  rw [det_one_add_smul_isHermitian_eq_prod hA c, ← Complex.ofReal_prod, Complex.ofReal_im]

private lemma one_le_re_det_one_add_smul_posSemidef {K : ℕ} {A : Matrix (Fin K) (Fin K) ℂ}
    (hA : A.PosSemidef) {c : ℝ} (hc : 0 ≤ c) : 1 ≤ (1 + (c : ℂ) • A).det.re := by
  rw [re_det_one_add_smul_isHermitian hA.isHermitian c]
  exact Finset.one_le_prod₀ fun i _ ↦ by linarith [mul_nonneg hc (hA.eigenvalues₀_nonneg i)]

/-- For a positive-semidefinite matrix `A` and `0 ≤ c`, `0 ≤ log₂ Re det (1 + c • A)`. -/
theorem logb_re_det_one_add_smul_nonneg {K : ℕ} {A : Matrix (Fin K) (Fin K) ℂ}
    (hA : A.PosSemidef) {c : ℝ} (hc : 0 ≤ c) :
    0 ≤ Real.logb 2 ((1 + (c : ℂ) • A).det.re) :=
  Real.logb_nonneg (by norm_num) (one_le_re_det_one_add_smul_posSemidef hA hc)

/-- For PSD `A` and `0 ≤ c`, `log₂ Re det (1 + c • A) = ∑ i, log₂ (1 + c * λ_i(A))`. -/
theorem logb_re_det_one_add_smul_eq_sum {K : ℕ} {A : Matrix (Fin K) (Fin K) ℂ}
    (hA : A.PosSemidef) {c : ℝ} (hc : 0 ≤ c) :
    Real.logb 2 ((1 + (c : ℂ) • A).det.re) =
      ∑ i, Real.logb 2 (1 + c * hA.isHermitian.eigenvalues₀ i) := by
  rw [re_det_one_add_smul_isHermitian hA.isHermitian c]
  have hne : ∀ i ∈ (Finset.univ : Finset (Fin (Fintype.card (Fin K)))),
      1 + c * hA.isHermitian.eigenvalues₀ i ≠ 0 :=
    fun i _ ↦ by linarith [mul_nonneg hc (hA.eigenvalues₀_nonneg i)]
  simp only [Real.logb]; rw [Real.log_prod hne, Finset.sum_div]

private lemma logb_re_det_one_add_smul_eq_sum_fin {K : ℕ} {A : Matrix (Fin K) (Fin K) ℂ}
    (hA : A.PosSemidef) {c : ℝ} (hc : 0 ≤ c) :
    Real.logb 2 ((1 + (c : ℂ) • A).det.re) =
      ∑ i : Fin K, Real.logb 2
        (1 + c * hA.isHermitian.eigenvalues₀ (Fin.cast (Fintype.card_fin K).symm i)) := by
  rw [logb_re_det_one_add_smul_eq_sum hA hc]
  let e : Fin K ≃ Fin (Fintype.card (Fin K)) :=
    ⟨Fin.cast (Fintype.card_fin K).symm, Fin.cast (Fintype.card_fin K),
      fun _ ↦ Fin.ext rfl, fun _ ↦ Fin.ext rfl⟩
  exact (Fintype.sum_equiv e _ _ fun _ ↦ rfl).symm

/-- Loewner monotonicity of sorted eigenvalues of Hermitian matrices via Courant--Fischer. -/
theorem eigenvalues₀_mono_of_le {K : ℕ} {A B : Matrix (Fin K) (Fin K) ℂ}
    (hA : A.IsHermitian) (hB : B.IsHermitian) (hAB : A ≤ B)
    (k : Fin (Fintype.card (Fin K))) : hA.eigenvalues₀ k ≤ hB.eigenvalues₀ k := by
  simp only [Matrix.IsHermitian.eigenvalues₀]
  refine LinearMap.IsSymmetric.eigenvalue_mono
    (Matrix.isSymmetric_toEuclideanLin_iff.mpr hA)
    (Matrix.isSymmetric_toEuclideanLin_iff.mpr hB) finrank_euclideanSpace (fun x ↦ ?_) k
  have hpos :=
    (Matrix.isPositive_toEuclideanLin_iff.2 (Matrix.le_iff.mp hAB)).re_inner_nonneg_left x
  rwa [map_sub Matrix.toEuclideanLin B A, LinearMap.sub_apply, inner_sub_left, map_sub,
    sub_nonneg] at hpos

/-- Loewner monotonicity of `A ↦ log₂ Re det (1 + c • A)` on PSD matrices for `0 ≤ c`. -/
theorem logb_det_one_add_smul_mono {K : ℕ} {c : ℝ} (hc : 0 ≤ c)
    {A B : Matrix (Fin K) (Fin K) ℂ} (hA : A.PosSemidef) (hB : B.PosSemidef) (hAB : A ≤ B) :
    Real.logb 2 ((1 + (c : ℂ) • A).det.re) ≤ Real.logb 2 ((1 + (c : ℂ) • B).det.re) := by
  rw [logb_re_det_one_add_smul_eq_sum hA hc, logb_re_det_one_add_smul_eq_sum hB hc]
  refine Finset.sum_le_sum fun k _ ↦ ?_
  have hpos : 0 < 1 + c * hA.isHermitian.eigenvalues₀ k :=
    by linarith [mul_nonneg hc (hA.eigenvalues₀_nonneg k)]
  exact Real.logb_le_logb_of_le (by norm_num) hpos
    (by gcongr; exact eigenvalues₀_mono_of_le hA.isHermitian hB.isHermitian hAB k)

/-- Instantaneous mutual information is nonnegative for `0 ≤ snr` and positive-semidefinite `Q`. -/
theorem instCapacity_nonneg {K N M : ℕ} {snr : ℝ} (hsnr : 0 ≤ snr)
    (H₁ : Matrix (Fin N) (Fin M) ℂ) (Θ : Matrix (Fin N) (Fin N) ℂ)
    (H₂ : Matrix (Fin K) (Fin N) ℂ) {Q : Matrix (Fin M) (Fin M) ℂ} (hQ : Q.PosSemidef) :
    0 ≤ instCapacity snr H₁ Θ H₂ Q :=
  logb_re_det_one_add_smul_nonneg
    (posSemidef_cascadedChannel_mul_mul_conjTranspose H₁ Θ H₂ hQ)
    (div_nonneg hsnr (Nat.cast_nonneg M))

/-- Ergodic capacity is nonnegative for `0 ≤ snr` and positive-semidefinite `Q`. -/
theorem ergodicCapacity_nonneg {K N M : ℕ} {snr : ℝ} (hsnr : 0 ≤ snr)
    (R₁ : Matrix (Fin N) (Fin N) ℂ) (T₁ : Matrix (Fin M) (Fin M) ℂ)
    (R₂ : Matrix (Fin K) (Fin K) ℂ) (T₂ : Matrix (Fin N) (Fin N) ℂ)
    (Θ : Matrix (Fin N) (Fin N) ℂ) {Q : Matrix (Fin M) (Fin M) ℂ} (hQ : Q.PosSemidef) :
    0 ≤ ergodicCapacity snr R₁ T₁ R₂ T₂ Θ Q :=
  integral_nonneg fun _ ↦ instCapacity_nonneg hsnr _ Θ _ hQ

private lemma cfc_sqrt_one {N : ℕ} : CFC.sqrt (1 : Matrix (Fin N) (Fin N) ℂ) = 1 :=
  CFC.sqrt_unique (mul_one _) zero_le_one

private lemma cfc_sqrt_herm {N : ℕ} (A : Matrix (Fin N) (Fin N) ℂ) : (CFC.sqrt A)ᴴ = CFC.sqrt A :=
  (Matrix.LE.le.posSemidef (CFC.sqrt_nonneg A)).isHermitian.eq

private lemma det_one_add_smul_mul_comm {p q : ℕ} (c : ℂ)
    (A : Matrix (Fin p) (Fin q) ℂ) (B : Matrix (Fin q) (Fin p) ℂ) :
    (1 + c • (A * B)).det = (1 + c • (B * A)).det := by
  have h1 : 1 + c • (A * B) = 1 - (-c) • (A * B) := by rw [neg_smul, sub_neg_eq_add]
  have h2 : 1 + c • (B * A) = 1 - (-c) • (B * A) := by rw [neg_smul, sub_neg_eq_add]
  rw [h1, h2, ← Matrix.smul_mul, Matrix.det_one_sub_mul_comm, Matrix.mul_smul]

/-- Instantaneous mutual information is monotone increasing in `snr ≥ 0` when `Q` is PSD. -/
theorem instCapacity_mono_snr {K N M : ℕ} {snr₁ snr₂ : ℝ} (hsnr₁ : 0 ≤ snr₁)
    (hsnr : snr₁ ≤ snr₂) (H₁ : Matrix (Fin N) (Fin M) ℂ) (Θ : Matrix (Fin N) (Fin N) ℂ)
    (H₂ : Matrix (Fin K) (Fin N) ℂ) {Q : Matrix (Fin M) (Fin M) ℂ} (hQ : Q.PosSemidef) :
    instCapacity snr₁ H₁ Θ H₂ Q ≤ instCapacity snr₂ H₁ Θ H₂ Q := by
  let A := cascadedChannel H₁ Θ H₂ * Q * (cascadedChannel H₁ Θ H₂)ᴴ
  have hA : A.PosSemidef := posSemidef_cascadedChannel_mul_mul_conjTranspose H₁ Θ H₂ hQ
  have hc₁ : 0 ≤ snr₁ / (M : ℝ) := div_nonneg hsnr₁ (Nat.cast_nonneg M)
  have hc : snr₁ / (M : ℝ) ≤ snr₂ / (M : ℝ) := div_le_div_of_nonneg_right hsnr (Nat.cast_nonneg M)
  have hsmul : ∀ (r : ℝ) (B : Matrix (Fin K) (Fin K) ℂ), (r : ℂ) • B = r • B := fun r B ↦ by
    ext i j; simp [Complex.real_smul]
  rw [instCapacity_def, instCapacity_def, hsmul, hsmul]
  rw [show (snr₁ / (M : ℝ)) • A = (1 : ℂ) • ((snr₁ / (M : ℝ)) • A) by simp,
    show (snr₂ / (M : ℝ)) • A = (1 : ℂ) • ((snr₂ / (M : ℝ)) • A) by simp]
  refine logb_det_one_add_smul_mono zero_le_one (hA.smul hc₁) (hA.smul (hc₁.trans hc)) ?_
  rw [Matrix.le_iff, ← sub_smul]
  exact hA.smul (sub_nonneg.mpr hc)

/-- When `H₂ᴴ * H₂ = 1` and `Q` is PSD, `instCapacity` is monotone in `Θᴴ * Θ`. -/
theorem instCapacity_mono_of_conjTranspose_mul_le {K N M : ℕ} {snr : ℝ} (hsnr : 0 ≤ snr)
    (H₁ : Matrix (Fin N) (Fin M) ℂ) {H₂ : Matrix (Fin K) (Fin N) ℂ} (hH₂ : H₂ᴴ * H₂ = 1)
    {Q : Matrix (Fin M) (Fin M) ℂ} (hQ : Q.PosSemidef)
    {Θ₁ Θ₂ : Matrix (Fin N) (Fin N) ℂ} (hΘ : Θ₁ᴴ * Θ₁ ≤ Θ₂ᴴ * Θ₂) :
    instCapacity snr H₁ Θ₁ H₂ Q ≤ instCapacity snr H₁ Θ₂ H₂ Q := by
  let B := H₁ * CFC.sqrt Q
  have hdet_eq : ∀ Θ : Matrix (Fin N) (Fin N) ℂ,
      (1 + ((snr / (M : ℝ) : ℝ) : ℂ) •
        (cascadedChannel H₁ Θ H₂ * Q * (cascadedChannel H₁ Θ H₂)ᴴ)).det =
      (1 + ((snr / (M : ℝ) : ℝ) : ℂ) • (Bᴴ * (Θᴴ * Θ) * B)).det := fun Θ ↦ by
    have h1 : cascadedChannel H₁ Θ H₂ * Q * (cascadedChannel H₁ Θ H₂)ᴴ =
        H₂ * (Θ * B * Bᴴ * Θᴴ * H₂ᴴ) := by
      simp only [cascadedChannel_def, B, Matrix.conjTranspose_mul, cfc_sqrt_herm]
      conv_lhs => rw [← CFC.sqrt_mul_sqrt_self Q hQ.nonneg]
      simp only [Matrix.mul_assoc]
    rw [h1, det_one_add_smul_mul_comm]
    have h2 : Θ * B * Bᴴ * Θᴴ * H₂ᴴ * H₂ = (Θ * B) * (Bᴴ * Θᴴ) := by
      simp only [Matrix.mul_assoc]; rw [hH₂, Matrix.mul_one]
    rw [h2, det_one_add_smul_mul_comm]; simp only [Matrix.mul_assoc]
  rw [instCapacity_def, instCapacity_def, hdet_eq Θ₁, hdet_eq Θ₂]
  have hle : Bᴴ * (Θ₁ᴴ * Θ₁) * B ≤ Bᴴ * (Θ₂ᴴ * Θ₂) * B := by
    rw [Matrix.le_iff] at hΘ ⊢
    rw [show Bᴴ * (Θ₂ᴴ * Θ₂) * B - Bᴴ * (Θ₁ᴴ * Θ₁) * B = Bᴴ * (Θ₂ᴴ * Θ₂ - Θ₁ᴴ * Θ₁) * B by
      rw [Matrix.mul_sub, Matrix.sub_mul]]
    exact hΘ.conjTranspose_mul_mul_same B
  exact logb_det_one_add_smul_mono (div_nonneg hsnr (Nat.cast_nonneg M))
    ((Matrix.posSemidef_conjTranspose_mul_self Θ₁).conjTranspose_mul_mul_same B)
    ((Matrix.posSemidef_conjTranspose_mul_self Θ₂).conjTranspose_mul_mul_same B) hle

/-- When `H₂ᴴ * H₂ = 1` and `Q` is PSD, `instCapacity` with `practicalRBM` is monotone
increasing in `κ_min` (`0 ≤ κ₁ ≤ κ₂`, `0 ≤ ξ`). -/
theorem instCapacity_mono_kappa {K N M : ℕ} {snr : ℝ} (hsnr : 0 ≤ snr)
    (H₁ : Matrix (Fin N) (Fin M) ℂ) {H₂ : Matrix (Fin K) (Fin N) ℂ} (hH₂ : H₂ᴴ * H₂ = 1)
    {Q : Matrix (Fin M) (Fin M) ℂ} (hQ : Q.PosSemidef)
    {κ₁ κ₂ ξ ϑ : ℝ} (hκ₁ : 0 ≤ κ₁) (hκ : κ₁ ≤ κ₂) (hξ : 0 ≤ ξ) (φ : Fin N → ℝ) :
    instCapacity snr H₁ (practicalRBM κ₁ ξ ϑ φ) H₂ Q ≤
      instCapacity snr H₁ (practicalRBM κ₂ ξ ϑ φ) H₂ Q :=
  instCapacity_mono_of_conjTranspose_mul_le hsnr H₁ hH₂ hQ
    (practicalRBM_conjTranspose_mul_mono_kappa hκ₁ hκ hξ φ)

/-- When `H₂ᴴ * H₂ = 1` and `Q` is PSD, `instCapacity` with `practicalRBM` is monotone
decreasing in `ξ` (`0 ≤ κ_min ≤ 1`, `0 ≤ ξ₁ ≤ ξ₂`). -/
theorem instCapacity_anti_xi {K N M : ℕ} {snr : ℝ} (hsnr : 0 ≤ snr)
    (H₁ : Matrix (Fin N) (Fin M) ℂ) {H₂ : Matrix (Fin K) (Fin N) ℂ} (hH₂ : H₂ᴴ * H₂ = 1)
    {Q : Matrix (Fin M) (Fin M) ℂ} (hQ : Q.PosSemidef)
    {κ_min ξ₁ ξ₂ ϑ : ℝ} (hκ₀ : 0 ≤ κ_min) (hκ₁ : κ_min ≤ 1)
    (hξ₁ : 0 ≤ ξ₁) (hξ : ξ₁ ≤ ξ₂) (φ : Fin N → ℝ) :
    instCapacity snr H₁ (practicalRBM κ_min ξ₂ ϑ φ) H₂ Q ≤
      instCapacity snr H₁ (practicalRBM κ_min ξ₁ ϑ φ) H₂ Q :=
  instCapacity_mono_of_conjTranspose_mul_le hsnr H₁ hH₂ hQ
    (practicalRBM_conjTranspose_mul_anti_xi hκ₀ hκ₁ hξ₁ hξ φ)

/-- When `H₂ᴴ * H₂ = 1` and `Q` is PSD, `instCapacity` with `practicalRBM` is bounded above by
`instCapacity` with the ideal unit-amplitude reflecting beamforming matrix. -/
theorem instCapacity_le_ideal {K N M : ℕ} {snr : ℝ} (hsnr : 0 ≤ snr)
    (H₁ : Matrix (Fin N) (Fin M) ℂ) {H₂ : Matrix (Fin K) (Fin N) ℂ} (hH₂ : H₂ᴴ * H₂ = 1)
    {Q : Matrix (Fin M) (Fin M) ℂ} (hQ : Q.PosSemidef)
    {κ_min ξ ϑ : ℝ} (hκ₀ : 0 ≤ κ_min) (hκ₁ : κ_min ≤ 1) (hξ : 0 ≤ ξ) (φ : Fin N → ℝ) :
    instCapacity snr H₁ (practicalRBM κ_min ξ ϑ φ) H₂ Q ≤
      instCapacity snr H₁ (reflectingBeamformingMatrix (fun _ ↦ 1) φ) H₂ Q := by
  refine instCapacity_mono_of_conjTranspose_mul_le hsnr H₁ hH₂ hQ ?_
  change (practicalRBM κ_min ξ ϑ φ)ᴴ * practicalRBM κ_min ξ ϑ φ ≤
    (reflectingBeamformingMatrix 1 φ)ᴴ * reflectingBeamformingMatrix 1 φ
  rw [reflectingBeamformingMatrix_unitary_of_one φ rfl]
  exact practicalRBM_conjTranspose_mul_le_one hκ₀ hκ₁ hξ φ

end HermitianLogDet

/-! ### Algebraic and spectral reductions -/

section SpectralReductions

/-- Sylvester determinant expansion of instantaneous mutual information for Kronecker-correlated
channels when the receive correlation matrix `R₂` of the second hop is positive semidefinite. -/
theorem instCapacity_eq_expanded {K N M : ℕ} (snr : ℝ)
    (R₁ : Matrix (Fin N) (Fin N) ℂ) (T₁ : Matrix (Fin M) (Fin M) ℂ)
    {R₂ : Matrix (Fin K) (Fin K) ℂ} (hR₂ : R₂.PosSemidef)
    (T₂ : Matrix (Fin N) (Fin N) ℂ) (Θ : Matrix (Fin N) (Fin N) ℂ)
    (Q : Matrix (Fin M) (Fin M) ℂ)
    (X₁ : Matrix (Fin N) (Fin M) ℂ) (X₂ : Matrix (Fin K) (Fin N) ℂ) :
    instCapacity snr (kroneckerChannel R₁ T₁ X₁) Θ (kroneckerChannel R₂ T₂ X₂) Q =
      Real.logb 2
        ((1 + ((snr / (M : ℝ) : ℝ) : ℂ) •
          (R₂ * X₂ * CFC.sqrt T₂ * Θ * CFC.sqrt R₁ * X₁ * CFC.sqrt T₁ * Q *
            CFC.sqrt T₁ * X₁ᴴ * CFC.sqrt R₁ * Θᴴ * CFC.sqrt T₂ * X₂ᴴ)).det.re) := by
  let H₁ := kroneckerChannel R₁ T₁ X₁
  let H₂ := kroneckerChannel R₂ T₂ X₂
  let M₁ := H₁ * Q * H₁ᴴ
  have hM₁ : M₁ = CFC.sqrt R₁ * (X₁ * (CFC.sqrt T₁ * Q * CFC.sqrt T₁) * X₁ᴴ) * CFC.sqrt R₁ :=
    kroneckerChannel_mul_mul_conjTranspose R₁ T₁ X₁ Q
  have hgram : cascadedChannel H₁ Θ H₂ * Q * (cascadedChannel H₁ Θ H₂)ᴴ =
      H₂ * (Θ * M₁ * Θᴴ) * H₂ᴴ := by
    rw [cascadedChannel_def, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul]
    simp only [M₁, Matrix.mul_assoc]
  rw [instCapacity_def, hgram,
    det_one_add_smul_kroneckerChannel_mul_mul_conjTranspose hR₂ T₂ X₂ (Θ * M₁ * Θᴴ) _,
    det_one_add_smul_mul_comm _ _ R₂]
  simp only [hM₁, Matrix.mul_assoc]

/-- Expectation-level Sylvester determinant expansion of `ergodicCapacity` for positive-semidefinite
receive correlation `R₂` (`CFC.sqrt R₁` on both sides of `X₁`). -/
theorem ergodicCapacity_eq_expanded {K N M : ℕ} (snr : ℝ)
    (R₁ : Matrix (Fin N) (Fin N) ℂ) (T₁ : Matrix (Fin M) (Fin M) ℂ)
    {R₂ : Matrix (Fin K) (Fin K) ℂ} (hR₂ : R₂.PosSemidef)
    (T₂ : Matrix (Fin N) (Fin N) ℂ) (Θ : Matrix (Fin N) (Fin N) ℂ)
    (Q : Matrix (Fin M) (Fin M) ℂ) :
    ergodicCapacity snr R₁ T₁ R₂ T₂ Θ Q =
      ∫ p : Matrix (Fin N) (Fin M) ℂ × Matrix (Fin K) (Fin N) ℂ,
        Real.logb 2
          ((1 + ((snr / (M : ℝ) : ℝ) : ℂ) •
            (R₂ * p.2 * CFC.sqrt T₂ * Θ * CFC.sqrt R₁ * p.1 * CFC.sqrt T₁ * Q *
              CFC.sqrt T₁ * p.1ᴴ * CFC.sqrt R₁ * Θᴴ * CFC.sqrt T₂ * p.2ᴴ)).det.re)
        ∂((unitComplexMatrixMeasure N M).prod (unitComplexMatrixMeasure K N)) := by
  rw [ergodicCapacity_def]
  exact integral_congr_ae (Eventually.of_forall fun p ↦
    instCapacity_eq_expanded snr R₁ T₁ hR₂ T₂ Θ Q p.1 p.2)

/-- Pointwise counterexample showing that replacing `CFC.sqrt R₁` by `R₁` before `X₁` in the
expanded determinant formula fails for diagonal positive-definite `R₁ = diag(4, 1)` at
`(1, 2, 1)`. -/
theorem instCapacity_eq_expanded_naive_ne :
    let R₁ : Matrix (Fin 2) (Fin 2) ℂ := Matrix.diagonal ![4, 1]
    let X₁ : Matrix (Fin 2) (Fin 1) ℂ := Matrix.of fun _ _ ↦ 1
    let X₂ : Matrix (Fin 1) (Fin 2) ℂ := Matrix.of fun _ j ↦ if j = 0 then 1 else 0
    let I₁ : Matrix (Fin 1) (Fin 1) ℂ := 1
    let I₂ : Matrix (Fin 2) (Fin 2) ℂ := 1
    R₁.PosSemidef ∧
      instCapacity (K := 1) (N := 2) (M := 1) 1
        (kroneckerChannel R₁ I₁ X₁) I₂ (kroneckerChannel I₁ I₂ X₂) I₁ ≠
      Real.logb 2
        ((1 + ((1 / (1 : ℝ) : ℝ) : ℂ) •
          (I₁ * X₂ * CFC.sqrt I₂ * I₂ * R₁ * X₁ * CFC.sqrt I₁ * I₁ *
            CFC.sqrt I₁ * X₁ᴴ * CFC.sqrt R₁ * I₂ᴴ * CFC.sqrt I₂ * X₂ᴴ)).det.re) := by
  have hR₁ : (Matrix.diagonal ![(4 : ℂ), 1]).PosSemidef :=
    Matrix.posSemidef_diagonal_iff.mpr fun i ↦ by fin_cases i <;> norm_num
  have hsqrtR : CFC.sqrt (Matrix.diagonal ![(4 : ℂ), 1]) = Matrix.diagonal ![2, 1] := by
    refine CFC.sqrt_unique ?_
      (Matrix.posSemidef_diagonal_iff.mpr fun i ↦ by fin_cases i <;> norm_num).nonneg
    rw [Matrix.diagonal_mul_diagonal]; congr 1; funext i; fin_cases i <;> norm_num
  refine ⟨hR₁, ?_⟩
  rw [instCapacity_def, kroneckerChannel_def, kroneckerChannel_def, cascadedChannel_def,
    cfc_sqrt_one, cfc_sqrt_one, hsqrtR]
  intro h
  have hinj := (Real.strictMonoOn_logb (by norm_num : (1 : ℝ) < 2)).injOn ?_ ?_ h
  · simp [Matrix.mul_apply, Fin.sum_univ_two] at hinj
  · simp [Matrix.mul_apply, Fin.sum_univ_two]; norm_num
  · simp [Matrix.mul_apply, Fin.sum_univ_two]; norm_num

private lemma pos_measure_normSq_entry_gt_one {r s : ℕ} (i : Fin r) (j : Fin s) :
    0 < (unitComplexMatrixMeasure r s)
      {X : Matrix (Fin r) (Fin s) ℂ | 1 < Complex.normSq (X i j)} := by
  let ev : Matrix (Fin r) (Fin s) ℂ → ℝ := fun X ↦ Real.sqrt 2 * (X i j).re
  have hev_meas : Measurable ev :=
    (measurable_const_mul _).comp (Complex.continuous_re.measurable.comp
      ((measurable_pi_apply j).comp (measurable_pi_apply i)))
  have hsub : ev ⁻¹' Set.Ioi 2 ⊆ {X | 1 < Complex.normSq (X i j)} := by
    intro X hX; simp only [Set.mem_preimage, Set.mem_Ioi, ev] at hX
    have h1 : 4 < (Real.sqrt 2 * (X i j).re) ^ 2 := by nlinarith
    have h2 : (Real.sqrt 2 * (X i j).re) ^ 2 = 2 * (X i j).re ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by norm_num)]
    rw [h2] at h1
    have h3 : (X i j).re ^ 2 ≤ Complex.normSq (X i j) := by rw [Complex.normSq_apply]; nlinarith
    change (1 : ℝ) < Complex.normSq (X i j); linarith
  have hsc : Measurable (fun X : Matrix (Fin r) (Fin s) ℂ ↦ ((Real.sqrt 2)⁻¹ : ℂ) • X) :=
    measurable_pi_iff.mpr fun a ↦ measurable_pi_iff.mpr fun b ↦
      measurable_const.mul ((measurable_pi_apply b).comp (measurable_pi_apply a))
  have hmp1 : MeasurePreserving (fun X : Matrix (Fin r) (Fin s) ℂ ↦ X i)
      (Measure.pi fun _ : Fin r ↦ stdComplexVecMeasure s) (stdComplexVecMeasure s) :=
    MeasureTheory.measurePreserving_eval (fun _ : Fin r ↦ stdComplexVecMeasure s) i
  have hmp2 : MeasurePreserving (fun v : Fin s → ℂ ↦ v j)
      (stdComplexVecMeasure s) stdComplexGaussian := by
    rw [stdComplexVecMeasure_def]
    exact MeasureTheory.measurePreserving_eval (fun _ : Fin s ↦ stdComplexGaussian) j
  have hmp₀ : MeasurePreserving (fun X : Matrix (Fin r) (Fin s) ℂ ↦ X i j)
      (stdComplexMatrixMeasure r s) stdComplexGaussian := by
    rw [stdComplexMatrixMeasure_def]; exact hmp2.comp hmp1
  have hpair : Measurable (fun p : ℝ × ℝ ↦ (⟨p.1, p.2⟩ : ℂ)) := by
    have h : (fun p : ℝ × ℝ ↦ (⟨p.1, p.2⟩ : ℂ)) =
        fun p ↦ (p.1 : ℂ) + (p.2 : ℂ) * Complex.I := by ext ⟨a, b⟩; simp [Complex.ext_iff]
    rw [h]; fun_prop
  have hlaw : (unitComplexMatrixMeasure r s).map ev = gaussianReal 0 1 := by
    rw [unitComplexMatrixMeasure_def, Measure.map_map hev_meas hsc]
    have hcomp : ev ∘ (fun X : Matrix (Fin r) (Fin s) ℂ ↦ ((Real.sqrt 2)⁻¹ : ℂ) • X) =
        (fun z : ℂ ↦ z.re) ∘ (fun X : Matrix (Fin r) (Fin s) ℂ ↦ X i j) := by
      ext X
      simp only [ev, Function.comp_apply, Matrix.smul_apply, smul_eq_mul,
        ← Complex.ofReal_inv, Complex.re_ofReal_mul]
      rw [← mul_assoc, mul_inv_cancel₀ (Real.sqrt_ne_zero'.mpr (by norm_num)), one_mul]
    rw [hcomp, ← Measure.map_map Complex.continuous_re.measurable hmp₀.measurable, hmp₀.map_eq,
      stdComplexGaussian_def, Measure.map_map Complex.continuous_re.measurable hpair]
    have : Complex.re ∘ (fun p : ℝ × ℝ ↦ (⟨p.1, p.2⟩ : ℂ)) = Prod.fst := rfl
    rw [this, MeasureTheory.measurePreserving_fst.map_eq]
  have hg_pos : 0 < (gaussianReal 0 1) (Set.Ioi 2) := by
    rw [pos_iff_ne_zero]; intro h0
    have hvol := (gaussianReal_absolutelyContinuous' 0 one_ne_zero) h0
    simp [Real.volume_Ioi] at hvol
  calc 0 < (gaussianReal 0 1) (Set.Ioi 2) := hg_pos
    _ = ((unitComplexMatrixMeasure r s).map ev) (Set.Ioi 2) := by rw [hlaw]
    _ = (unitComplexMatrixMeasure r s) (ev ⁻¹' Set.Ioi 2) :=
        Measure.map_apply hev_meas measurableSet_Ioi
    _ ≤ _ := measure_mono hsub

private lemma integrable_entry_normSq {r s : ℕ} (i : Fin r) (j : Fin s) :
    Integrable (fun X : Matrix (Fin r) (Fin s) ℂ ↦ Complex.normSq (X i j))
      (unitComplexMatrixMeasure r s) := by
  have hsc : Measurable (fun X : Matrix (Fin r) (Fin s) ℂ ↦ ((Real.sqrt 2)⁻¹ : ℂ) • X) :=
    measurable_pi_iff.mpr fun a ↦ measurable_pi_iff.mpr fun b ↦
      measurable_const.mul ((measurable_pi_apply b).comp (measurable_pi_apply a))
  have hmp1 : MeasurePreserving (fun X : Matrix (Fin r) (Fin s) ℂ ↦ X i)
      (Measure.pi fun _ : Fin r ↦ stdComplexVecMeasure s) (stdComplexVecMeasure s) :=
    MeasureTheory.measurePreserving_eval (fun _ : Fin r ↦ stdComplexVecMeasure s) i
  have hmp2 : MeasurePreserving (fun v : Fin s → ℂ ↦ v j)
      (stdComplexVecMeasure s) stdComplexGaussian := by
    rw [stdComplexVecMeasure_def]
    exact MeasureTheory.measurePreserving_eval (fun _ : Fin s ↦ stdComplexGaussian) j
  have hmp₀ : MeasurePreserving (fun X : Matrix (Fin r) (Fin s) ℂ ↦ X i j)
      (stdComplexMatrixMeasure r s) stdComplexGaussian := by
    rw [stdComplexMatrixMeasure_def]; exact hmp2.comp hmp1
  have hpair : Measurable (fun p : ℝ × ℝ ↦ (⟨p.1, p.2⟩ : ℂ)) := by
    have h : (fun p : ℝ × ℝ ↦ (⟨p.1, p.2⟩ : ℂ)) =
        fun p ↦ (p.1 : ℂ) + (p.2 : ℂ) * Complex.I := by ext ⟨a, b⟩; simp [Complex.ext_iff]
    rw [h]; fun_prop
  have h_re_sq : Integrable (fun x : ℝ ↦ x ^ 2) (gaussianReal 0 1) :=
    (memLp_id_gaussianReal (μ := 0) (v := 1) 2).integrable_sq
  have h_gauss : Integrable Complex.normSq stdComplexGaussian := by
    rw [stdComplexGaussian_def,
      integrable_map_measure Complex.continuous_normSq.aestronglyMeasurable hpair.aemeasurable]
    have hfun : Complex.normSq ∘ (fun p : ℝ × ℝ ↦ (⟨p.1, p.2⟩ : ℂ)) =
        fun p : ℝ × ℝ ↦ p.1 ^ 2 + p.2 ^ 2 := by
      ext ⟨a, b⟩; simp [Complex.normSq_apply, sq]
    rw [hfun]
    exact (h_re_sq.comp_fst (ν := gaussianReal 0 1)).add (h_re_sq.comp_snd (μ := gaussianReal 0 1))
  have hstd : Integrable (fun X : Matrix (Fin r) (Fin s) ℂ ↦ Complex.normSq (X i j))
      (stdComplexMatrixMeasure r s) :=
    hmp₀.integrable_comp_of_integrable h_gauss
  have hfn_meas : Measurable (fun X : Matrix (Fin r) (Fin s) ℂ ↦ Complex.normSq (X i j)) :=
    Complex.continuous_normSq.measurable.comp
      ((measurable_pi_apply j).comp (measurable_pi_apply i))
  rw [unitComplexMatrixMeasure_def]
  refine (integrable_map_measure hfn_meas.aestronglyMeasurable hsc.aemeasurable).mpr ?_
  have heq : (fun X : Matrix (Fin r) (Fin s) ℂ ↦ Complex.normSq (X i j)) ∘
      (fun X : Matrix (Fin r) (Fin s) ℂ ↦ ((Real.sqrt 2)⁻¹ : ℂ) • X) =
      fun X ↦ (1 / 2 : ℝ) * Complex.normSq (X i j) := by
    ext X
    simp only [Function.comp_apply, Matrix.smul_apply, smul_eq_mul, map_mul, ← Complex.ofReal_inv,
      Complex.normSq_ofReal, one_div]
    rw [← mul_inv, Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  rw [heq]
  exact hstd.const_mul (1 / 2)

private lemma integrable_logb_one_add_mul_normSq {r₁ s₁ r₂ s₂ : ℕ}
    (i₁ : Fin r₁) (j₁ : Fin s₁) (i₂ : Fin r₂) (j₂ : Fin s₂) {c : ℝ} (hc : 0 ≤ c) :
    Integrable (fun p : Matrix (Fin r₁) (Fin s₁) ℂ × Matrix (Fin r₂) (Fin s₂) ℂ ↦
      Real.logb 2 (1 + c * (Complex.normSq (p.1 i₁ j₁) * Complex.normSq (p.2 i₂ j₂))))
      ((unitComplexMatrixMeasure r₁ s₁).prod (unitComplexMatrixMeasure r₂ s₂)) := by
  have hint_prod := (integrable_entry_normSq i₁ j₁).mul_prod (integrable_entry_normSq i₂ j₂)
  have hmeas : Measurable (fun p : Matrix (Fin r₁) (Fin s₁) ℂ × Matrix (Fin r₂) (Fin s₂) ℂ ↦
      Real.logb 2 (1 + c * (Complex.normSq (p.1 i₁ j₁) * Complex.normSq (p.2 i₂ j₂)))) := by
    have hm1 : Measurable (fun p : Matrix (Fin r₁) (Fin s₁) ℂ × Matrix (Fin r₂) (Fin s₂) ℂ ↦
        Complex.normSq (p.1 i₁ j₁)) :=
      Complex.continuous_normSq.measurable.comp
        ((measurable_pi_apply j₁).comp ((measurable_pi_apply i₁).comp measurable_fst))
    have hm2 : Measurable (fun p : Matrix (Fin r₁) (Fin s₁) ℂ × Matrix (Fin r₂) (Fin s₂) ℂ ↦
        Complex.normSq (p.2 i₂ j₂)) :=
      Complex.continuous_normSq.measurable.comp
        ((measurable_pi_apply j₂).comp ((measurable_pi_apply i₂).comp measurable_snd))
    exact (Real.measurable_log.comp
      (measurable_const.add (measurable_const.mul (hm1.mul hm2)))).div_const _
  refine (hint_prod.const_mul (c / Real.log 2)).mono' hmeas.aestronglyMeasurable
    (Eventually.of_forall fun p ↦ ?_)
  have ha : 0 ≤ Complex.normSq (p.1 i₁ j₁) * Complex.normSq (p.2 i₂ j₂) :=
    mul_nonneg (Complex.normSq_nonneg _) (Complex.normSq_nonneg _)
  rw [Real.norm_of_nonneg (Real.logb_nonneg (by norm_num) (by nlinarith)), Real.logb,
    div_mul_eq_mul_div]
  exact div_le_div_of_nonneg_right (by linarith [Real.log_le_sub_one_of_pos (by nlinarith :
    0 < 1 + c * (Complex.normSq (p.1 i₁ j₁) * Complex.normSq (p.2 i₂ j₂)))])
    (Real.log_pos (by norm_num)).le

private lemma integral_logb_one_add_mul_normSq_strictMono {r₁ s₁ r₂ s₂ : ℕ}
    (i₁ : Fin r₁) (j₁ : Fin s₁) (i₂ : Fin r₂) (j₂ : Fin s₂) {c₁ c₂ : ℝ}
    (hc₁ : 0 ≤ c₁) (hlt : c₁ < c₂) :
    (∫ p : Matrix (Fin r₁) (Fin s₁) ℂ × Matrix (Fin r₂) (Fin s₂) ℂ,
      Real.logb 2 (1 + c₁ * (Complex.normSq (p.1 i₁ j₁) * Complex.normSq (p.2 i₂ j₂)))
      ∂((unitComplexMatrixMeasure r₁ s₁).prod (unitComplexMatrixMeasure r₂ s₂))) <
    ∫ p : Matrix (Fin r₁) (Fin s₁) ℂ × Matrix (Fin r₂) (Fin s₂) ℂ,
      Real.logb 2 (1 + c₂ * (Complex.normSq (p.1 i₁ j₁) * Complex.normSq (p.2 i₂ j₂)))
      ∂((unitComplexMatrixMeasure r₁ s₁).prod (unitComplexMatrixMeasure r₂ s₂)) := by
  let μ := (unitComplexMatrixMeasure r₁ s₁).prod (unitComplexMatrixMeasure r₂ s₂)
  let f : Matrix (Fin r₁) (Fin s₁) ℂ × Matrix (Fin r₂) (Fin s₂) ℂ → ℝ :=
    fun p ↦ Real.logb 2 (1 + c₁ * (Complex.normSq (p.1 i₁ j₁) * Complex.normSq (p.2 i₂ j₂)))
  let g : Matrix (Fin r₁) (Fin s₁) ℂ × Matrix (Fin r₂) (Fin s₂) ℂ → ℝ :=
    fun p ↦ Real.logb 2 (1 + c₂ * (Complex.normSq (p.1 i₁ j₁) * Complex.normSq (p.2 i₂ j₂)))
  have hf_int : Integrable f μ := integrable_logb_one_add_mul_normSq i₁ j₁ i₂ j₂ hc₁
  have hg_int : Integrable g μ := integrable_logb_one_add_mul_normSq i₁ j₁ i₂ j₂ (hc₁.trans hlt.le)
  rw [← sub_pos, ← integral_sub hg_int hf_int]
  let E := {X : Matrix (Fin r₁) (Fin s₁) ℂ | 1 < Complex.normSq (X i₁ j₁)} ×ˢ
    {Y : Matrix (Fin r₂) (Fin s₂) ℂ | 1 < Complex.normSq (Y i₂ j₂)}
  have hE_meas : MeasurableSet E :=
    (measurableSet_lt measurable_const (Complex.continuous_normSq.measurable.comp
      ((measurable_pi_apply j₁).comp (measurable_pi_apply i₁)))).prod
      (measurableSet_lt measurable_const (Complex.continuous_normSq.measurable.comp
        ((measurable_pi_apply j₂).comp (measurable_pi_apply i₂))))
  have hE_pos : 0 < μ E := by
    rw [Measure.prod_prod]
    exact ENNReal.mul_pos (pos_measure_normSq_entry_gt_one i₁ j₁).ne'
      (pos_measure_normSq_entry_gt_one i₂ j₂).ne'
  have hdiff_nn : ∀ p, 0 ≤ g p - f p := fun p ↦ by
    have ha : 0 ≤ Complex.normSq (p.1 i₁ j₁) * Complex.normSq (p.2 i₂ j₂) :=
      mul_nonneg (Complex.normSq_nonneg _) (Complex.normSq_nonneg _)
    exact sub_nonneg.mpr (Real.logb_le_logb_of_le (by norm_num) (by nlinarith) (by nlinarith))
  let δ : ℝ := Real.logb 2 ((1 + c₂) / (1 + c₁))
  have hδ_pos : 0 < δ := Real.logb_pos (by norm_num) (by rw [one_lt_div (by linarith)]; linarith)
  have hlow : ∀ p ∈ E, δ ≤ g p - f p := fun p ⟨hp1, hp2⟩ ↦ by
    have ha : 1 < Complex.normSq (p.1 i₁ j₁) * Complex.normSq (p.2 i₂ j₂) := by
      have h1 : 1 < Complex.normSq (p.1 i₁ j₁) := hp1
      have h2 : 1 < Complex.normSq (p.2 i₂ j₂) := hp2
      nlinarith
    set a := Complex.normSq (p.1 i₁ j₁) * Complex.normSq (p.2 i₂ j₂)
    have hdiv : g p - f p = Real.logb 2 ((1 + c₂ * a) / (1 + c₁ * a)) := by
      simp only [g, f, a, Real.logb, ← sub_div,
        ← Real.log_div (by nlinarith : (0 : ℝ) < 1 + c₂ * a).ne'
          (by nlinarith : (0 : ℝ) < 1 + c₁ * a).ne']
    rw [hdiv]
    refine Real.logb_le_logb_of_le (by norm_num) (div_pos (by linarith) (by linarith)) ?_
    rw [div_le_div_iff₀ (by linarith) (by nlinarith)]
    nlinarith
  have hint_ge : δ * μ.real E ≤ ∫ p in E, (g p - f p) ∂μ := by
    calc δ * μ.real E = ∫ _ in E, δ ∂μ := by rw [setIntegral_const, smul_eq_mul, mul_comm]
      _ ≤ ∫ p in E, (g p - f p) ∂μ := setIntegral_mono_on
          (integrableOn_const (hs := measure_ne_top μ E))
          (hg_int.sub hf_int).integrableOn hE_meas hlow
  exact lt_of_lt_of_le (mul_pos hδ_pos (ENNReal.toReal_pos hE_pos.ne' (measure_ne_top μ E)))
    (hint_ge.trans (setIntegral_le_integral (hg_int.sub hf_int) (Eventually.of_forall hdiff_nn)))

/-- Expectation-level counterexample showing that replacing `CFC.sqrt R₁` by `R₁` on the left of
`X₁` strictly changes the ergodic capacity expectation at `(K, N, M) = (1, 1, 1)` with positive
definite `R₁ = 4 • 1` and passive `Θ = 1`. -/
theorem ergodicCapacity_eq_expanded_naive_ne :
    let R₁ : Matrix (Fin 1) (Fin 1) ℂ := (4 : ℂ) • 1
    let I₁ : Matrix (Fin 1) (Fin 1) ℂ := 1
    R₁.PosSemidef ∧
    ergodicCapacity (K := 1) (N := 1) (M := 1) 1 R₁ I₁ I₁ I₁ I₁ I₁ ≠
      ∫ p : Matrix (Fin 1) (Fin 1) ℂ × Matrix (Fin 1) (Fin 1) ℂ,
        Real.logb 2 ((1 + ((1 / ((1 : ℕ) : ℝ) : ℝ) : ℂ) •
          (I₁ * p.2 * CFC.sqrt I₁ * I₁ * R₁ * p.1 * CFC.sqrt I₁ * I₁ *
            CFC.sqrt I₁ * p.1ᴴ * CFC.sqrt R₁ * I₁ᴴ * CFC.sqrt I₁ * p.2ᴴ)).det.re)
        ∂((unitComplexMatrixMeasure 1 1).prod (unitComplexMatrixMeasure 1 1)) := by
  dsimp only
  set R₁ : Matrix (Fin 1) (Fin 1) ℂ := (4 : ℂ) • 1
  have hR₁ : R₁.PosSemidef := by
    have h : R₁ = Matrix.diagonal ![(4 : ℂ)] := by ext i j; fin_cases i; fin_cases j; simp [R₁]
    rw [h, Matrix.posSemidef_diagonal_iff]; intro i; fin_cases i; norm_num
  have hsqrt4 : CFC.sqrt R₁ = (2 : ℂ) • 1 := by
    refine CFC.sqrt_unique ?_ ?_
    · ext i j; fin_cases i; fin_cases j; simp [R₁]; norm_num
    · have h : ((2 : ℂ) • (1 : Matrix (Fin 1) (Fin 1) ℂ)) = Matrix.diagonal ![(2 : ℂ)] := by
        ext i j; fin_cases i; fin_cases j; simp
      rw [h]; exact (Matrix.posSemidef_diagonal_iff.mpr fun i ↦ by fin_cases i; norm_num).nonneg
  refine ⟨hR₁, ?_⟩
  have hf_eq : ∀ p : Matrix (Fin 1) (Fin 1) ℂ × Matrix (Fin 1) (Fin 1) ℂ,
      instCapacity 1 (kroneckerChannel R₁ 1 p.1) 1 (kroneckerChannel 1 1 p.2) 1 =
        Real.logb 2 (1 + 4 * (Complex.normSq (p.1 0 0) * Complex.normSq (p.2 0 0))) := by
    intro p
    rw [instCapacity_def, cascadedChannel_def, kroneckerChannel_def, kroneckerChannel_def,
      hsqrt4, cfc_sqrt_one]
    simp only [Nat.cast_one, div_one, Complex.ofReal_one, one_smul, Matrix.det_fin_one,
      Matrix.add_apply, Matrix.one_apply_eq, Matrix.mul_apply, Fin.sum_univ_one,
      Matrix.conjTranspose_apply, Matrix.smul_apply, smul_eq_mul, one_mul, mul_one]
    congr 1
    have hc : p.2 0 0 * (2 * p.1 0 0) * star (p.2 0 0 * (2 * p.1 0 0)) =
        ((4 * (Complex.normSq (p.1 0 0) * Complex.normSq (p.2 0 0)) : ℝ) : ℂ) := by
      have hst : star (p.2 0 0 * (2 * p.1 0 0)) = 2 * star (p.1 0 0) * star (p.2 0 0) := by
        simp only [star_mul, Complex.star_def, map_ofNat]; ring
      rw [hst]
      calc p.2 0 0 * (2 * p.1 0 0) * (2 * star (p.1 0 0) * star (p.2 0 0))
          = 4 * ((p.1 0 0 * star (p.1 0 0)) * (p.2 0 0 * star (p.2 0 0))) := by ring
        _ = _ := by simp only [Complex.star_def, Complex.mul_conj]; push_cast; ring
    rw [hc, Complex.add_re, Complex.one_re, Complex.ofReal_re]
  have hg_eq : ∀ p : Matrix (Fin 1) (Fin 1) ℂ × Matrix (Fin 1) (Fin 1) ℂ,
      Real.logb 2 ((1 + ((1 / ((1 : ℕ) : ℝ) : ℝ) : ℂ) •
        (1 * p.2 * CFC.sqrt 1 * 1 * R₁ * p.1 * CFC.sqrt 1 * 1 *
          CFC.sqrt 1 * p.1ᴴ * CFC.sqrt R₁ * 1ᴴ * CFC.sqrt 1 * p.2ᴴ)).det.re) =
        Real.logb 2 (1 + 8 * (Complex.normSq (p.1 0 0) * Complex.normSq (p.2 0 0))) := by
    intro p
    rw [hsqrt4, cfc_sqrt_one]
    simp only [R₁, Nat.cast_one, div_one, Complex.ofReal_one, one_smul, Matrix.det_fin_one,
      Matrix.add_apply, Matrix.one_apply_eq, Matrix.mul_apply, Fin.sum_univ_one,
      Matrix.conjTranspose_apply, Matrix.smul_apply, smul_eq_mul, one_mul, mul_one, star_one]
    congr 1
    have hc : p.2 0 0 * 4 * p.1 0 0 * star (p.1 0 0) * 2 * star (p.2 0 0) =
        ((8 * (Complex.normSq (p.1 0 0) * Complex.normSq (p.2 0 0)) : ℝ) : ℂ) := by
      calc p.2 0 0 * 4 * p.1 0 0 * star (p.1 0 0) * 2 * star (p.2 0 0)
          = 8 * ((p.1 0 0 * star (p.1 0 0)) * (p.2 0 0 * star (p.2 0 0))) := by ring
        _ = _ := by simp only [Complex.star_def, Complex.mul_conj]; push_cast; ring
    rw [hc, Complex.add_re, Complex.one_re, Complex.ofReal_re]
  rw [ergodicCapacity_def]
  simp_rw [hf_eq, hg_eq]
  exact ne_of_lt (integral_logb_one_add_mul_normSq_strictMono (0 : Fin 1) 0 (0 : Fin 1) 0
    (by norm_num) (by norm_num))

private lemma cfc_sqrt_eq_eigenvectorUnitary_mul_diagonal {N : ℕ}
    {R : Matrix (Fin N) (Fin N) ℂ} (hR : R.PosSemidef) :
    CFC.sqrt R =
      (hR.isHermitian.eigenvectorUnitary : Matrix (Fin N) (Fin N) ℂ) *
        CFC.sqrt (Matrix.diagonal (Complex.ofReal ∘ hR.isHermitian.eigenvalues)) *
        (hR.isHermitian.eigenvectorUnitary : Matrix (Fin N) (Fin N) ℂ)ᴴ := by
  let U : Matrix (Fin N) (Fin N) ℂ := hR.isHermitian.eigenvectorUnitary
  let d : Fin N → ℝ := hR.isHermitian.eigenvalues
  let Λ : Matrix (Fin N) (Fin N) ℂ := Matrix.diagonal (Complex.ofReal ∘ d)
  let S : Matrix (Fin N) (Fin N) ℂ := Matrix.diagonal fun i ↦ ((Real.sqrt (d i) : ℝ) : ℂ)
  have hS_psd : S.PosSemidef :=
    Matrix.posSemidef_diagonal_iff.mpr fun i ↦ by simp [Real.sqrt_nonneg]
  have hS_sq : S * S = Λ := by
    rw [Matrix.diagonal_mul_diagonal]; congr 1; funext i
    simp only [Function.comp_apply, ← Complex.ofReal_mul]
    rw [Real.mul_self_sqrt (hR.eigenvalues_nonneg i)]
  have hU_mul : Uᴴ * U = 1 := by
    simpa [Matrix.star_eq_conjTranspose] using
      Unitary.star_mul_self_of_mem hR.isHermitian.eigenvectorUnitary.2
  have hUSU_sq : (U * S * Uᴴ) * (U * S * Uᴴ) = R := by
    calc (U * S * Uᴴ) * (U * S * Uᴴ)
        = U * (S * (Uᴴ * U) * S) * Uᴴ := by simp only [Matrix.mul_assoc]
      _ = U * (S * S) * Uᴴ := by rw [hU_mul, Matrix.mul_one]
      _ = U * Λ * Uᴴ := by rw [hS_sq]
      _ = R := by
          have hspec := hR.isHermitian.spectral_theorem
          rw [Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose] at hspec; exact hspec.symm
  rw [CFC.sqrt_unique hS_sq hS_psd.nonneg]
  exact CFC.sqrt_unique hUSU_sq (hS_psd.mul_mul_conjTranspose_same U).nonneg

private lemma det_one_add_smul_unitary_conj {K : ℕ} (c : ℂ)
    {U : Matrix (Fin K) (Fin K) ℂ} (hU : U * Uᴴ = 1) (M : Matrix (Fin K) (Fin K) ℂ) :
    (1 + c • (U * M * Uᴴ)).det = (1 + c • M).det := by
  have hconj : 1 + c • (U * M * Uᴴ) = U * (1 + c • M) * Uᴴ := by
    rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, hU, Matrix.mul_smul, Matrix.smul_mul,
      Matrix.mul_assoc]
  rw [hconj, Matrix.det_mul, Matrix.det_mul, mul_right_comm, ← Matrix.det_mul, hU,
    Matrix.det_one, one_mul]

/-- Pointwise eigenbasis reduction of `instCapacity` under spectral decompositions of
`R₁, T₁, R₂, T₂`. -/
theorem instCapacity_kroneckerChannel_eigenvectorUnitary {K N M : ℕ} (snr : ℝ)
    {R₁ : Matrix (Fin N) (Fin N) ℂ} (hR₁ : R₁.PosSemidef)
    {T₁ : Matrix (Fin M) (Fin M) ℂ} (hT₁ : T₁.PosSemidef)
    {R₂ : Matrix (Fin K) (Fin K) ℂ} (hR₂ : R₂.PosSemidef)
    {T₂ : Matrix (Fin N) (Fin N) ℂ} (hT₂ : T₂.PosSemidef)
    (Θ : Matrix (Fin N) (Fin N) ℂ) (Q : Matrix (Fin M) (Fin M) ℂ)
    (X₁ : Matrix (Fin N) (Fin M) ℂ) (X₂ : Matrix (Fin K) (Fin N) ℂ) :
    let UR₁ : Matrix (Fin N) (Fin N) ℂ := hR₁.isHermitian.eigenvectorUnitary
    let UT₁ : Matrix (Fin M) (Fin M) ℂ := hT₁.isHermitian.eigenvectorUnitary
    let UR₂ : Matrix (Fin K) (Fin K) ℂ := hR₂.isHermitian.eigenvectorUnitary
    let UT₂ : Matrix (Fin N) (Fin N) ℂ := hT₂.isHermitian.eigenvectorUnitary
    instCapacity snr (kroneckerChannel R₁ T₁ X₁) Θ (kroneckerChannel R₂ T₂ X₂) Q =
      instCapacity snr
        (kroneckerChannel (Matrix.diagonal (Complex.ofReal ∘ hR₁.isHermitian.eigenvalues))
          (Matrix.diagonal (Complex.ofReal ∘ hT₁.isHermitian.eigenvalues)) (UR₁ᴴ * X₁ * UT₁))
        (UT₂ᴴ * Θ * UR₁)
        (kroneckerChannel (Matrix.diagonal (Complex.ofReal ∘ hR₂.isHermitian.eigenvalues))
          (Matrix.diagonal (Complex.ofReal ∘ hT₂.isHermitian.eigenvalues)) (UR₂ᴴ * X₂ * UT₂))
        (UT₁ᴴ * Q * UT₁) := by
  dsimp only
  let UR₁ : Matrix (Fin N) (Fin N) ℂ := hR₁.isHermitian.eigenvectorUnitary
  let UT₁ : Matrix (Fin M) (Fin M) ℂ := hT₁.isHermitian.eigenvectorUnitary
  let UR₂ : Matrix (Fin K) (Fin K) ℂ := hR₂.isHermitian.eigenvectorUnitary
  let UT₂ : Matrix (Fin N) (Fin N) ℂ := hT₂.isHermitian.eigenvectorUnitary
  have hUR₂_mul : UR₂ * UR₂ᴴ = 1 := by
    simpa [Matrix.star_eq_conjTranspose] using
      Unitary.mul_star_self_of_mem hR₂.isHermitian.eigenvectorUnitary.2
  have hH₁ : kroneckerChannel R₁ T₁ X₁ =
      UR₁ * kroneckerChannel (Matrix.diagonal (Complex.ofReal ∘ hR₁.isHermitian.eigenvalues))
        (Matrix.diagonal (Complex.ofReal ∘ hT₁.isHermitian.eigenvalues)) (UR₁ᴴ * X₁ * UT₁) *
        UT₁ᴴ := by
    rw [kroneckerChannel_def, kroneckerChannel_def,
      cfc_sqrt_eq_eigenvectorUnitary_mul_diagonal hR₁,
      cfc_sqrt_eq_eigenvectorUnitary_mul_diagonal hT₁]
    simp only [UR₁, UT₁, Matrix.mul_assoc]
  have hH₂ : kroneckerChannel R₂ T₂ X₂ =
      UR₂ * kroneckerChannel (Matrix.diagonal (Complex.ofReal ∘ hR₂.isHermitian.eigenvalues))
        (Matrix.diagonal (Complex.ofReal ∘ hT₂.isHermitian.eigenvalues)) (UR₂ᴴ * X₂ * UT₂) *
        UT₂ᴴ := by
    rw [kroneckerChannel_def, kroneckerChannel_def,
      cfc_sqrt_eq_eigenvectorUnitary_mul_diagonal hR₂,
      cfc_sqrt_eq_eigenvectorUnitary_mul_diagonal hT₂]
    simp only [UR₂, UT₂, Matrix.mul_assoc]
  let H₁' := kroneckerChannel (Matrix.diagonal (Complex.ofReal ∘ hR₁.isHermitian.eigenvalues))
    (Matrix.diagonal (Complex.ofReal ∘ hT₁.isHermitian.eigenvalues)) (UR₁ᴴ * X₁ * UT₁)
  let H₂' := kroneckerChannel (Matrix.diagonal (Complex.ofReal ∘ hR₂.isHermitian.eigenvalues))
    (Matrix.diagonal (Complex.ofReal ∘ hT₂.isHermitian.eigenvalues)) (UR₂ᴴ * X₂ * UT₂)
  have hgram : cascadedChannel (kroneckerChannel R₁ T₁ X₁) Θ (kroneckerChannel R₂ T₂ X₂) * Q *
      (cascadedChannel (kroneckerChannel R₁ T₁ X₁) Θ (kroneckerChannel R₂ T₂ X₂))ᴴ =
      UR₂ * (cascadedChannel H₁' (UT₂ᴴ * Θ * UR₁) H₂' * (UT₁ᴴ * Q * UT₁) *
        (cascadedChannel H₁' (UT₂ᴴ * Θ * UR₁) H₂')ᴴ) * UR₂ᴴ := by
    simp only [cascadedChannel_def, hH₁, hH₂, H₁', H₂', Matrix.conjTranspose_mul,
      Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
  rw [instCapacity_def, instCapacity_def, hgram, det_one_add_smul_unitary_conj _ hUR₂_mul]

private noncomputable def unitaryMulEquiv {p q : ℕ}
    (U : Matrix (Fin p) (Fin p) ℂ) (V : Matrix (Fin q) (Fin q) ℂ)
    (hU₁ : Uᴴ * U = 1) (hU₂ : U * Uᴴ = 1) (hV₁ : Vᴴ * V = 1) (hV₂ : V * Vᴴ = 1) :
    Matrix (Fin p) (Fin q) ℂ ≃ᵐ Matrix (Fin p) (Fin q) ℂ where
  toFun X := U * X * V
  invFun Y := Uᴴ * Y * Vᴴ
  left_inv X := by
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc Uᴴ, hU₁, hV₂, Matrix.one_mul, Matrix.mul_one]
  right_inv Y := by
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc U, hU₂, hV₁, Matrix.one_mul, Matrix.mul_one]
  measurable_toFun := measurable_pi_iff.mpr fun i ↦ measurable_pi_iff.mpr fun j ↦ by
    change Measurable fun X : Matrix (Fin p) (Fin q) ℂ ↦ (U * X * V) i j
    simp only [Matrix.mul_apply]
    exact Finset.measurable_sum _ fun k _ ↦ (Finset.measurable_sum _ fun l _ ↦
      measurable_const.mul (measurable_matrix_entry l k)).mul measurable_const
  measurable_invFun := measurable_pi_iff.mpr fun i ↦ measurable_pi_iff.mpr fun j ↦ by
    change Measurable fun Y : Matrix (Fin p) (Fin q) ℂ ↦ (Uᴴ * Y * Vᴴ) i j
    simp only [Matrix.mul_apply]
    exact Finset.measurable_sum _ fun k _ ↦ (Finset.measurable_sum _ fun l _ ↦
      measurable_const.mul (measurable_matrix_entry l k)).mul measurable_const

private lemma measurePreserving_unitaryMulEquiv {p q : ℕ}
    (U : Matrix (Fin p) (Fin p) ℂ) (V : Matrix (Fin q) (Fin q) ℂ)
    (hU₁ : Uᴴ * U = 1) (hU₂ : U * Uᴴ = 1) (hV₁ : Vᴴ * V = 1) (hV₂ : V * Vᴴ = 1) :
    MeasurePreserving (unitaryMulEquiv U V hU₁ hU₂ hV₁ hV₂)
      (unitComplexMatrixMeasure p q) (unitComplexMatrixMeasure p q) := by
  have hR : MeasurePreserving (fun X : Matrix (Fin p) (Fin q) ℂ ↦ X * V)
      (unitComplexMatrixMeasure p q) (unitComplexMatrixMeasure p q) :=
    ⟨measurable_pi_iff.mpr fun i ↦ measurable_pi_iff.mpr fun j ↦ by
      change Measurable fun X : Matrix (Fin p) (Fin q) ℂ ↦ (X * V) i j
      simp only [Matrix.mul_apply]
      exact Finset.measurable_sum _ fun k _ ↦
        (measurable_matrix_entry i k).mul measurable_const,
      unitComplexMatrixMeasure_map_mul_right hV₁⟩
  have hL : MeasurePreserving (fun X : Matrix (Fin p) (Fin q) ℂ ↦ U * X)
      (unitComplexMatrixMeasure p q) (unitComplexMatrixMeasure p q) :=
    ⟨measurable_pi_iff.mpr fun i ↦ measurable_pi_iff.mpr fun j ↦ by
      change Measurable fun X : Matrix (Fin p) (Fin q) ℂ ↦ (U * X) i j
      simp only [Matrix.mul_apply]
      exact Finset.measurable_sum _ fun k _ ↦
        measurable_const.mul (measurable_matrix_entry k j),
      unitComplexMatrixMeasure_map_mul_left hU₁⟩
  exact hR.comp hL

/-- Spectral diagonalization of `ergodicCapacity`: diagonalizing `R₁, T₁, R₂, T₂` via their
eigenvector unitaries preserves the Gaussian matrix laws and conjugates `Θ` and `Q`. -/
theorem ergodicCapacity_eq_diagonalized {K N M : ℕ} (snr : ℝ)
    {R₁ : Matrix (Fin N) (Fin N) ℂ} (hR₁ : R₁.PosSemidef)
    {T₁ : Matrix (Fin M) (Fin M) ℂ} (hT₁ : T₁.PosSemidef)
    {R₂ : Matrix (Fin K) (Fin K) ℂ} (hR₂ : R₂.PosSemidef)
    {T₂ : Matrix (Fin N) (Fin N) ℂ} (hT₂ : T₂.PosSemidef)
    (Θ : Matrix (Fin N) (Fin N) ℂ) (Q : Matrix (Fin M) (Fin M) ℂ) :
    let UR₁ : Matrix (Fin N) (Fin N) ℂ := hR₁.isHermitian.eigenvectorUnitary
    let UT₁ : Matrix (Fin M) (Fin M) ℂ := hT₁.isHermitian.eigenvectorUnitary
    let UT₂ : Matrix (Fin N) (Fin N) ℂ := hT₂.isHermitian.eigenvectorUnitary
    ergodicCapacity snr R₁ T₁ R₂ T₂ Θ Q =
      ergodicCapacity snr
        (Matrix.diagonal (Complex.ofReal ∘ hR₁.isHermitian.eigenvalues))
        (Matrix.diagonal (Complex.ofReal ∘ hT₁.isHermitian.eigenvalues))
        (Matrix.diagonal (Complex.ofReal ∘ hR₂.isHermitian.eigenvalues))
        (Matrix.diagonal (Complex.ofReal ∘ hT₂.isHermitian.eigenvalues))
        (UT₂ᴴ * Θ * UR₁) (UT₁ᴴ * Q * UT₁) := by
  dsimp only
  let UR₁ : Matrix (Fin N) (Fin N) ℂ := hR₁.isHermitian.eigenvectorUnitary
  let UT₁ : Matrix (Fin M) (Fin M) ℂ := hT₁.isHermitian.eigenvectorUnitary
  let UR₂ : Matrix (Fin K) (Fin K) ℂ := hR₂.isHermitian.eigenvectorUnitary
  let UT₂ : Matrix (Fin N) (Fin N) ℂ := hT₂.isHermitian.eigenvectorUnitary
  have hsm : ∀ {p : ℕ} {U : Matrix (Fin p) (Fin p) ℂ}, U ∈ Matrix.unitaryGroup (Fin p) ℂ →
      Uᴴ * U = 1 ∧ U * Uᴴ = 1 := fun hU ↦
    ⟨by simpa [Matrix.star_eq_conjTranspose] using Unitary.star_mul_self_of_mem hU,
     by simpa [Matrix.star_eq_conjTranspose] using Unitary.mul_star_self_of_mem hU⟩
  obtain ⟨hUR₁_sm, hUR₁_ms⟩ := hsm hR₁.isHermitian.eigenvectorUnitary.2
  obtain ⟨hUT₁_sm, hUT₁_ms⟩ := hsm hT₁.isHermitian.eigenvectorUnitary.2
  obtain ⟨hUR₂_sm, hUR₂_ms⟩ := hsm hR₂.isHermitian.eigenvectorUnitary.2
  obtain ⟨hUT₂_sm, hUT₂_ms⟩ := hsm hT₂.isHermitian.eigenvectorUnitary.2
  let e₁ := unitaryMulEquiv UR₁ᴴ UT₁
    (by simpa using hUR₁_ms) (by simpa using hUR₁_sm) hUT₁_sm hUT₁_ms
  let e₂ := unitaryMulEquiv UR₂ᴴ UT₂
    (by simpa using hUR₂_ms) (by simpa using hUR₂_sm) hUT₂_sm hUT₂_ms
  let mp₁ : MeasurePreserving e₁ (unitComplexMatrixMeasure N M) (unitComplexMatrixMeasure N M) :=
    measurePreserving_unitaryMulEquiv UR₁ᴴ UT₁
      (by simpa using hUR₁_ms) (by simpa using hUR₁_sm) hUT₁_sm hUT₁_ms
  let mp₂ : MeasurePreserving e₂ (unitComplexMatrixMeasure K N) (unitComplexMatrixMeasure K N) :=
    measurePreserving_unitaryMulEquiv UR₂ᴴ UT₂
      (by simpa using hUR₂_ms) (by simpa using hUR₂_sm) hUT₂_sm hUT₂_ms
  rw [ergodicCapacity_def, ergodicCapacity_def]
  conv_rhs => rw [← (mp₁.prod mp₂).integral_comp (e₁.prodCongr e₂).measurableEmbedding]
  exact integral_congr_ae (Eventually.of_forall fun p ↦
    instCapacity_kroneckerChannel_eigenvectorUnitary snr hR₁ hT₁ hR₂ hT₂ Θ Q p.1 p.2)

/-- When `Θ` and `Q` commute with the correlation eigenbases (`UT₂ᴴ * Θ * UR₁ = Θ` and
`UT₁ᴴ * Q * UT₁ = P`), `ergodicCapacity` reduces directly to the diagonalized form. -/
theorem ergodicCapacity_eq_diagonalized_of_commute {K N M : ℕ} (snr : ℝ)
    {R₁ : Matrix (Fin N) (Fin N) ℂ} (hR₁ : R₁.PosSemidef)
    {T₁ : Matrix (Fin M) (Fin M) ℂ} (hT₁ : T₁.PosSemidef)
    {R₂ : Matrix (Fin K) (Fin K) ℂ} (hR₂ : R₂.PosSemidef)
    {T₂ : Matrix (Fin N) (Fin N) ℂ} (hT₂ : T₂.PosSemidef)
    {Θ : Matrix (Fin N) (Fin N) ℂ} {Q P : Matrix (Fin M) (Fin M) ℂ}
    (hΘ : (hT₂.isHermitian.eigenvectorUnitary : Matrix (Fin N) (Fin N) ℂ)ᴴ * Θ *
      (hR₁.isHermitian.eigenvectorUnitary : Matrix (Fin N) (Fin N) ℂ) = Θ)
    (hQ : (hT₁.isHermitian.eigenvectorUnitary : Matrix (Fin M) (Fin M) ℂ)ᴴ * Q *
      (hT₁.isHermitian.eigenvectorUnitary : Matrix (Fin M) (Fin M) ℂ) = P) :
    ergodicCapacity snr R₁ T₁ R₂ T₂ Θ Q =
      ergodicCapacity snr
        (Matrix.diagonal (Complex.ofReal ∘ hR₁.isHermitian.eigenvalues))
        (Matrix.diagonal (Complex.ofReal ∘ hT₁.isHermitian.eigenvalues))
        (Matrix.diagonal (Complex.ofReal ∘ hR₂.isHermitian.eigenvalues))
        (Matrix.diagonal (Complex.ofReal ∘ hT₂.isHermitian.eigenvalues)) Θ P := by
  rw [ergodicCapacity_eq_diagonalized snr hR₁ hT₁ hR₂ hT₂ Θ Q, hΘ, hQ]

private lemma allOnes_two_posSemidef_and_eigenvalues :
    let R : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of fun _ _ ↦ 1
    ∃ hR : R.PosSemidef,
      CFC.sqrt R = ((Real.sqrt 2)⁻¹ : ℂ) • R ∧
      ∃ i₀ : Fin 2, hR.isHermitian.eigenvalues i₀ = 2 ∧
        ∀ j : Fin 2, j ≠ i₀ → hR.isHermitian.eigenvalues j = 0 := by
  dsimp only
  let R : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of fun _ _ ↦ 1
  have hR_eq : R = (Matrix.of fun _ (_ : Fin 1) ↦ (1 : ℂ)) *
      (Matrix.of fun _ (_ : Fin 1) ↦ (1 : ℂ))ᴴ := by
    ext i j; simp [R, Matrix.mul_apply, Matrix.conjTranspose_apply]
  have hR : R.PosSemidef := by
    rw [hR_eq]; exact Matrix.posSemidef_self_mul_conjTranspose _
  have hRR : R * R = (2 : ℂ) • R := by
    ext i j; simp [R, Matrix.mul_apply]
  have hsqrtR : CFC.sqrt R = ((Real.sqrt 2)⁻¹ : ℂ) • R := by
    refine CFC.sqrt_unique ?_ ?_
    · rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, hRR, smul_smul]
      have hsc : ((Real.sqrt 2)⁻¹ : ℂ) * ((Real.sqrt 2)⁻¹ : ℂ) * 2 = 1 := by
        rw [← Complex.ofReal_inv, ← Complex.ofReal_mul, ← mul_inv,
          Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
        norm_num
      rw [hsc, one_smul]
    · have hpsd : (((Real.sqrt 2)⁻¹ : ℝ) • R).PosSemidef := hR.smul (by positivity)
      have heq : (((Real.sqrt 2)⁻¹ : ℂ) • R) = ((Real.sqrt 2)⁻¹ : ℝ) • R := by
        ext i j; simp [Complex.real_smul]
      rw [heq]; exact hpsd.nonneg
  have htr : hR.isHermitian.eigenvalues 0 + hR.isHermitian.eigenvalues 1 = 2 := by
    have h := hR.isHermitian.trace_eq_sum_eigenvalues
    simp only [R, Matrix.trace, Matrix.diag_apply, Matrix.of_apply, Fin.sum_univ_two,
      Complex.coe_algebraMap, ← Complex.ofReal_add] at h
    have h2 : (1 : ℂ) + 1 = ((2 : ℝ) : ℂ) := by norm_num
    rw [h2, Complex.ofReal_inj] at h
    linarith
  have hdet : hR.isHermitian.eigenvalues 0 * hR.isHermitian.eigenvalues 1 = 0 := by
    have h := hR.isHermitian.det_eq_prod_eigenvalues
    have hRdet : R.det = 0 := by simp [R, Matrix.det_fin_two]
    rw [hRdet] at h
    simp only [Fin.prod_univ_two, Complex.coe_algebraMap, ← Complex.ofReal_mul] at h
    have h0 : (0 : ℂ) = ((0 : ℝ) : ℂ) := by norm_num
    rw [h0, Complex.ofReal_inj] at h
    linarith
  refine ⟨hR, hsqrtR, ?_⟩
  rcases mul_eq_zero.mp hdet with h0 | h1
  · refine ⟨1, by linarith, fun j hj ↦ ?_⟩
    fin_cases j
    · exact h0
    · exact absurd rfl hj
  · refine ⟨0, by linarith, fun j hj ↦ ?_⟩
    fin_cases j
    · exact absurd rfl hj
    · exact h1

/-- Counterexample showing that diagonalizing `R₁, T₂` without conjugating `Θ` by their eigenvector
unitaries fails in general: for `(K, N, M) = (1, 2, 1)`, unit-diagonal PSD correlation matrix
`R₁ = T₂ = [[1, 1], [1, 1]]`, and lossless passive `Θ = practicalRBM 1 0 0 ![0, π] = diag(1, -1)`,
the true ergodic capacity is `0`, whereas the unconjugated diagonalized ergodic capacity is
strictly positive. -/
theorem ergodicCapacity_ne_diagonalized_unconjugated :
    let R : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of fun _ _ ↦ 1
    let Θ : Matrix (Fin 2) (Fin 2) ℂ := practicalRBM 1 0 0 ![0, Real.pi]
    ∃ (hR : R.PosSemidef),
      ergodicCapacity (K := 1) (N := 2) (M := 1) 1 R 1 1 R Θ 1 = 0 ∧
      0 < ergodicCapacity (K := 1) (N := 2) (M := 1) 1
        (Matrix.diagonal (Complex.ofReal ∘ hR.isHermitian.eigenvalues)) 1 1
        (Matrix.diagonal (Complex.ofReal ∘ hR.isHermitian.eigenvalues)) Θ 1 ∧
      ergodicCapacity (K := 1) (N := 2) (M := 1) 1 R 1 1 R Θ 1 ≠
        ergodicCapacity (K := 1) (N := 2) (M := 1) 1
          (Matrix.diagonal (Complex.ofReal ∘ hR.isHermitian.eigenvalues)) 1 1
          (Matrix.diagonal (Complex.ofReal ∘ hR.isHermitian.eigenvalues)) Θ 1 := by
  dsimp only
  let R : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of fun _ _ ↦ 1
  let Θ : Matrix (Fin 2) (Fin 2) ℂ := practicalRBM 1 0 0 ![0, Real.pi]
  obtain ⟨hR, hsqrtR, i₀, hi₀, hother⟩ := allOnes_two_posSemidef_and_eigenvalues
  have hΘ_eq : Θ = Matrix.diagonal ![(1 : ℂ), -1] := by
    dsimp only [Θ]
    rw [practicalRBM_def, reflectingBeamformingMatrix_def]
    congr 1; funext i; fin_cases i
    · simp [practicalAmplitude_def]
    · simp [practicalAmplitude_def, Complex.exp_pi_mul_I]
  have hmid0 : CFC.sqrt R * Θ * CFC.sqrt R = 0 := by
    rw [hsqrtR, hΘ_eq, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul]
    have h0 : R * Matrix.diagonal ![(1 : ℂ), -1] * R = 0 := by
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [R, Matrix.mul_apply, Fin.sum_univ_two]
    rw [h0, smul_zero, smul_zero]
  have hlhs : ergodicCapacity (K := 1) (N := 2) (M := 1) 1 R 1 1 R Θ 1 = 0 := by
    rw [ergodicCapacity_def]
    have hzero : ∀ p : Matrix (Fin 2) (Fin 1) ℂ × Matrix (Fin 1) (Fin 2) ℂ,
        instCapacity 1 (kroneckerChannel R 1 p.1) Θ (kroneckerChannel 1 R p.2) 1 = 0 := fun p ↦ by
      have hcas : cascadedChannel (kroneckerChannel R 1 p.1) Θ (kroneckerChannel 1 R p.2) = 0 := by
        simp only [cascadedChannel_def, kroneckerChannel_def, cfc_sqrt_one, Matrix.mul_one,
          Matrix.one_mul]
        calc p.2 * CFC.sqrt R * Θ * (CFC.sqrt R * p.1)
            = p.2 * (CFC.sqrt R * Θ * CFC.sqrt R) * p.1 := by simp only [Matrix.mul_assoc]
          _ = 0 := by rw [hmid0, Matrix.mul_zero, Matrix.zero_mul]
      simp [instCapacity_def, hcas]
    simp_rw [hzero]; simp
  let Λ : Matrix (Fin 2) (Fin 2) ℂ := Matrix.diagonal (Complex.ofReal ∘ hR.isHermitian.eigenvalues)
  have hsqrtΛ : CFC.sqrt Λ =
      Matrix.diagonal fun i ↦ ((Real.sqrt (hR.isHermitian.eigenvalues i) : ℝ) : ℂ) := by
    refine CFC.sqrt_unique ?_
      (Matrix.posSemidef_diagonal_iff.mpr fun i ↦ by simp [Real.sqrt_nonneg]).nonneg
    rw [Matrix.diagonal_mul_diagonal]; congr 1; funext i
    simp only [Function.comp_apply, ← Complex.ofReal_mul,
      Real.mul_self_sqrt (hR.eigenvalues_nonneg i)]
  have hmidΛ : CFC.sqrt Λ * Θ * CFC.sqrt Λ =
      Matrix.diagonal fun i ↦ if i = i₀ then (if i₀ = 0 then (2 : ℂ) else -2) else 0 := by
    rw [hsqrtΛ, hΘ_eq, Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
    congr 1; funext i
    by_cases hi : i = i₀
    · rw [ite_eq_left hi, hi, hi₀]
      have hsq : ((Real.sqrt 2 : ℝ) : ℂ) * ((Real.sqrt 2 : ℝ) : ℂ) = 2 := by
        rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
        norm_num
      fin_cases i₀ <;> simp <;> linear_combination hsq
    · rw [ite_eq_right hi, hother i hi]; simp
  have hcap_eval : ∀ p : Matrix (Fin 2) (Fin 1) ℂ × Matrix (Fin 1) (Fin 2) ℂ,
      instCapacity 1 (kroneckerChannel Λ 1 p.1) Θ (kroneckerChannel 1 Λ p.2) 1 =
        Real.logb 2 (1 + 4 * (Complex.normSq (p.1 i₀ 0) * Complex.normSq (p.2 0 i₀))) := by
    intro p
    have hcas : cascadedChannel (kroneckerChannel Λ 1 p.1) Θ (kroneckerChannel 1 Λ p.2) =
        Matrix.of fun _ _ ↦ (if i₀ = 0 then (2 : ℂ) else -2) * p.2 0 i₀ * p.1 i₀ 0 := by
      simp only [cascadedChannel_def, kroneckerChannel_def, cfc_sqrt_one, Matrix.mul_one,
        Matrix.one_mul]
      have hassoc : p.2 * CFC.sqrt Λ * Θ * (CFC.sqrt Λ * p.1) =
          p.2 * (CFC.sqrt Λ * Θ * CFC.sqrt Λ) * p.1 := by simp only [Matrix.mul_assoc]
      rw [hassoc, hmidΛ]
      ext a b; fin_cases a; fin_cases b
      simp only [Matrix.of_apply, Matrix.mul_apply, Matrix.diagonal_apply]
      rw [Finset.sum_eq_single i₀]
      · rw [Finset.sum_eq_single i₀]
        · simp [mul_comm, mul_left_comm]
        · intro k _ hk; simp [hk]
        · intro h; exact absurd (Finset.mem_univ _) h
      · intro k _ hk
        suffices h0 : ∑ x : Fin 2, p.2 0 x *
            (if x = k then (if x = i₀ then (if i₀ = 0 then (2 : ℂ) else -2) else 0) else 0) = 0 by
          simpa using congrArg (· * p.1 k 0) h0
        exact Finset.sum_eq_zero fun x _ ↦ by
          by_cases hxk : x = k
          · subst hxk; simp [hk]
          · simp [hxk]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [instCapacity_def, hcas]
    simp only [Nat.cast_one, div_one, Complex.ofReal_one, one_smul, Matrix.det_fin_one,
      Matrix.add_apply, Matrix.one_apply_eq, Matrix.mul_apply, Fin.sum_univ_one,
      Matrix.of_apply, Matrix.conjTranspose_apply, mul_one]
    congr 1
    set s : ℂ := if i₀ = 0 then 2 else -2
    have hss : s * star s = 4 := by dsimp only [s]; split_ifs <;> norm_num
    have hmul : s * p.2 0 i₀ * p.1 i₀ 0 * star (s * p.2 0 i₀ * p.1 i₀ 0) =
        ((4 * (Complex.normSq (p.1 i₀ 0) * Complex.normSq (p.2 0 i₀)) : ℝ) : ℂ) := by
      calc s * p.2 0 i₀ * p.1 i₀ 0 * star (s * p.2 0 i₀ * p.1 i₀ 0)
          = (s * star s) * ((p.1 i₀ 0 * star (p.1 i₀ 0)) * (p.2 0 i₀ * star (p.2 0 i₀))) := by
              simp only [star_mul]; ring
        _ = _ := by rw [hss]; simp only [Complex.star_def, Complex.mul_conj]; push_cast; ring
    rw [hmul, Complex.add_re, Complex.one_re, Complex.ofReal_re]
  have hrhs_pos : 0 < ergodicCapacity (K := 1) (N := 2) (M := 1) 1 Λ 1 1 Λ Θ 1 := by
    rw [ergodicCapacity_def]
    simp_rw [hcap_eval]
    have hlt := integral_logb_one_add_mul_normSq_strictMono i₀ (0 : Fin 1) (0 : Fin 1) i₀
      (c₁ := 0) (c₂ := 4) le_rfl (by norm_num)
    simpa using hlt
  exact ⟨hR, hlhs, hrhs_pos, by linarith⟩

end SpectralReductions

/-! ### One-dimensional unordered eigenvalue capacity integral -/

section UnorderedEigenvalueIntegral

/-- One-dimensional unordered eigenvalue capacity integral
`C_hat = s ∫_0^∞ log₂(1 + (SNR / M) λ) f(λ) dλ`. -/
def unorderedEigenvalueCapacity (s : ℕ) (snr : ℝ) (M : ℕ) (f : ℝ → ℝ) : ℝ :=
  (s : ℝ) * ∫ lam in Set.Ioi (0 : ℝ), Real.logb 2 (1 + snr / (M : ℝ) * lam) * f lam

/-- Definitional expansion of `unorderedEigenvalueCapacity`. -/
theorem unorderedEigenvalueCapacity_def (s : ℕ) (snr : ℝ) (M : ℕ) (f : ℝ → ℝ) :
    unorderedEigenvalueCapacity s snr M f =
      (s : ℝ) * ∫ lam in Set.Ioi (0 : ℝ), Real.logb 2 (1 + snr / (M : ℝ) * lam) * f lam := (rfl)

/-- For any random Hermitian positive-semidefinite matrix `A` of rank at most `s` (`s ≤ K`)
whose `s` largest eigenvalues have average marginal density `f` on `(0, ∞)`, the expected
log-determinant equals `unorderedEigenvalueCapacity s snr M f`. -/
theorem expectation_logb_det_eq_unorderedEigenvalueCapacity
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) {K s M : ℕ} (hs : s ≤ K)
    {snr : ℝ} (hsnr : 0 ≤ snr)
    (A : Ω → Matrix (Fin K) (Fin K) ℂ) (hA : ∀ ω, (A ω).PosSemidef)
    (hrank : ∀ ω, (A ω).rank ≤ s)
    (hmeas : ∀ k : Fin s, Measurable fun ω ↦
      (hA ω).isHermitian.eigenvalues₀ ⟨k.val, by rw [Fintype.card_fin]; omega⟩)
    (f : ℝ → ℝ) (hf_nonneg : ∀ lam ∈ Set.Ioi (0 : ℝ), 0 ≤ f lam)
    (hf_int : IntegrableOn (fun lam ↦ Real.logb 2 (1 + snr / (M : ℝ) * lam) * f lam)
      (Set.Ioi 0) volume)
    (havg : (Measure.sum fun k : Fin s ↦
      (μ.map fun ω ↦ (hA ω).isHermitian.eigenvalues₀
        ⟨k.val, by rw [Fintype.card_fin]; omega⟩).restrict (Set.Ioi 0)) =
      (volume.restrict (Set.Ioi 0)).withDensity fun lam ↦ ENNReal.ofReal ((s : ℝ) * f lam)) :
    (∫ ω, Real.logb 2 ((1 + ((snr / (M : ℝ) : ℝ) : ℂ) • A ω).det.re) ∂μ) =
      unorderedEigenvalueCapacity s snr M f := by
  let c : ℝ := snr / (M : ℝ)
  have hc : 0 ≤ c := div_nonneg hsnr (Nat.cast_nonneg M)
  rcases hc.eq_or_lt with hc0 | hc_pos
  · have hzero : ∀ ω, Real.logb 2 ((1 + ((snr / (M : ℝ) : ℝ) : ℂ) • A ω).det.re) = 0 :=
      fun ω ↦ by have hsnr0 : snr / (M : ℝ) = 0 := hc0.symm; simp [hsnr0]
    have hrhs0 : unorderedEigenvalueCapacity s snr M f = 0 := by
      have hsnr0 : snr / (M : ℝ) = 0 := hc0.symm
      simp [unorderedEigenvalueCapacity_def, hsnr0]
    simp_rw [hzero]; simp [hrhs0]
  · let g : ℝ → ℝ := fun lam ↦ Real.logb 2 (1 + c * lam)
    have hg_meas : Measurable g :=
      (Real.measurable_log.div_const (Real.log 2)).comp
        (measurable_const.add (measurable_const.mul measurable_id))
    let lamFn : Fin s → Ω → ℝ := fun k ω ↦
      (hA ω).isHermitian.eigenvalues₀ ⟨k.val, by rw [Fintype.card_fin]; omega⟩
    have hpt : ∀ ω, Real.logb 2 ((1 + ((snr / (M : ℝ) : ℝ) : ℂ) • A ω).det.re) =
        ∑ k : Fin s, (Set.Ioi (0 : ℝ)).indicator g (lamFn k ω) := by
      intro ω
      rw [logb_re_det_one_add_smul_eq_sum (hA ω) hc]
      have htrunc : ∑ i : Fin (Fintype.card (Fin K)),
          Real.logb 2 (1 + c * (hA ω).isHermitian.eigenvalues₀ i) =
          ∑ k : Fin s, Real.logb 2 (1 + c * lamFn k ω) := by
        rw [Finset.sum_fin_eq_sum_range, Finset.sum_fin_eq_sum_range]
        have hsub : Finset.range s ⊆ Finset.range (Fintype.card (Fin K)) :=
          Finset.range_mono (by rw [Fintype.card_fin]; exact hs)
        have hcongr_s : ∑ n ∈ Finset.range s,
            (if h : n < s then Real.logb 2 (1 + c * lamFn ⟨n, h⟩ ω) else 0) =
            ∑ n ∈ Finset.range s,
            (if h : n < Fintype.card (Fin K) then
              Real.logb 2 (1 + c * (hA ω).isHermitian.eigenvalues₀ ⟨n, h⟩) else 0) :=
          Finset.sum_congr rfl fun n hn ↦ by
            have hns : n < s := Finset.mem_range.mp hn
            have hnK : n < Fintype.card (Fin K) :=
              lt_of_lt_of_le hns (by rw [Fintype.card_fin]; exact hs)
            rw [dite_eq_left hns, dite_eq_left hnK]
        rw [hcongr_s]
        symm
        refine Finset.sum_subset hsub fun n hn hns ↦ ?_
        have hnK : n < Fintype.card (Fin K) := Finset.mem_range.mp hn
        have hge : s ≤ n := by rw [Finset.mem_range] at hns; omega
        rw [dite_eq_left hnK]
        simp [(hA ω).eigenvalues₀_eq_zero_of_rank_le (hrank ω) ⟨n, hnK⟩ hge]
      rw [htrunc]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rcases ((hA ω).eigenvalues₀_nonneg
          ⟨k.val, by rw [Fintype.card_fin]; omega⟩).eq_or_lt with h0 | hpos
      · have h0' : lamFn k ω = 0 := h0.symm
        dsimp only [g]; rw [h0', Set.indicator_of_notMem (by simp)]; simp
      · rw [Set.indicator_of_mem hpos]
    have hf_aem : AEMeasurable f (volume.restrict (Set.Ioi 0)) := by
      have heq_f : ∀ᵐ lam ∂(volume.restrict (Set.Ioi 0)), (g lam * f lam) * (g lam)⁻¹ = f lam :=
        (ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun lam hlam ↦ by
          dsimp only [g]
          rw [mul_comm (Real.logb 2 (1 + c * lam)), mul_assoc, mul_inv_cancel₀
            (Real.logb_pos (by norm_num) (by linarith [mul_pos hc_pos hlam])).ne', mul_one])
      exact (hf_int.aestronglyMeasurable.aemeasurable.mul hg_meas.inv.aemeasurable).congr heq_f
    let dens : ℝ → ℝ≥0∞ := fun lam ↦ ENNReal.ofReal ((s : ℝ) * f lam)
    have hdens_aem : AEMeasurable dens (volume.restrict (Set.Ioi 0)) :=
      (hf_aem.const_mul (s : ℝ)).ennreal_ofReal
    have hdens_lt : ∀ᵐ lam ∂(volume.restrict (Set.Ioi 0)), dens lam < ∞ :=
      Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top
    have hcongr : (fun lam ↦ (dens lam).toReal • g lam) =ᵐ[volume.restrict (Set.Ioi 0)]
        (fun lam ↦ (s : ℝ) * (g lam * f lam)) :=
      (ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun lam hlam ↦ by
        dsimp only [dens]
        rw [ENNReal.toReal_ofReal (mul_nonneg (Nat.cast_nonneg s) (hf_nonneg lam hlam)),
          smul_eq_mul]; ring)
    let ν : Fin s → Measure ℝ := fun k ↦ (μ.map (lamFn k)).restrict (Set.Ioi 0)
    have hg_int_sum : Integrable g (Measure.sum ν) := by
      change Integrable g (Measure.sum fun k : Fin s ↦
        (μ.map fun ω ↦ (hA ω).isHermitian.eigenvalues₀
          ⟨k.val, by rw [Fintype.card_fin]; omega⟩).restrict (Set.Ioi 0))
      rw [havg, integrable_withDensity_iff_integrable_smul₀' hdens_aem hdens_lt]
      exact (hf_int.const_mul (s : ℝ)).congr hcongr.symm
    have hsum_eq' : (∫ ω, Real.logb 2 ((1 + ((snr / (M : ℝ) : ℝ) : ℂ) • A ω).det.re) ∂μ) =
        ∫ ω, ∑ k ∈ Finset.univ, ((Set.Ioi (0 : ℝ)).indicator g ∘ lamFn k) ω ∂μ :=
      integral_congr_ae (Eventually.of_forall hpt)
    rw [hsum_eq', integral_finsetSum Finset.univ fun k _ ↦
      ((integrable_indicator_iff measurableSet_Ioi).mpr
        (hg_int_sum.mono_measure (Measure.le_sum ν k))).comp_measurable (hmeas k)]
    have hsum_k : ∑ k : Fin s, ∫ ω, ((Set.Ioi (0 : ℝ)).indicator g ∘ lamFn k) ω ∂μ =
        ∑ k : Fin s, ∫ lam, g lam ∂(ν k) :=
      Finset.sum_congr rfl fun k _ ↦ by
        change (∫ ω, (Set.Ioi (0 : ℝ)).indicator g (lamFn k ω) ∂μ) = _
        rw [← integral_map (hmeas k).aemeasurable
          (hg_meas.indicator measurableSet_Ioi).aestronglyMeasurable,
          integral_indicator measurableSet_Ioi]
    rw [hsum_k, ← tsum_fintype (L := .unconditional _), ← integral_sum_measure hg_int_sum]
    have hsum_eq : Measure.sum ν = (volume.restrict (Set.Ioi 0)).withDensity dens := havg
    rw [hsum_eq, integral_withDensity_eq_integral_toReal_smul₀ hdens_aem hdens_lt,
      integral_congr_ae hcongr, integral_const_mul, unorderedEigenvalueCapacity_def]

end UnorderedEigenvalueIntegral

end Papers.arxiv_2112_02311

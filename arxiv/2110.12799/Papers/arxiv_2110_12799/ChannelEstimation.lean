module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jiancheng An, Qingqing Wu, Chau Yuen,
   "Scalable Channel Estimation and Reflection Optimization for Reconfigurable Intelligent
   Surface-Enhanced OFDM Systems", arXiv:2110.12799 (v1), https://arxiv.org/abs/2110.12799.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.LinearAlgebra.LeastSquares
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Papers.arxiv_2110_12799.SystemModel
public import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Basic

import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Probability.Distributions.Gaussian.Fernique
import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Affine
import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Moments

/-!
# Composite Channel Estimation for RIS-Enhanced OFDM Systems

This module formalizes the uplink frequency-domain pilot transmission model, unconstrained
least-squares (LS) and order-truncated composite channel estimators, noiseless recovery,
Pythagorean mean-squared error (MSE) reduction under tap truncation, and stochastic
unbiasedness and MSE bounds under proper complex Gaussian receiver noise
(`arXiv:2110.12799v1`, Section III-A, Eqs. (3)–(4)).

## Main declarations

* `uplinkReceivedSignal`, `uplinkReceivedSignal_eq_diagonal_mulVec`, `IsNormalizedPilot`,
  `dftPilot`, `isNormalizedPilot_dftPilot`, `dftPilot_ne_zero`: frequency-domain uplink
  received signal model, unit-energy pilot normalization, and normalized DFT pilot sequences.
* `lsChannelEstimate`, `lsChannelEstimate_eq_inv_diagonal`,
  `lsChannelEstimate_isLeastSquaresSol`, `lsChannelEstimate_add`, `lsChannelEstimate_zero`,
  `truncatedChannelEstimate`: unconstrained LS composite channel estimator, its canonical
  `Matrix.IsLeastSquaresSol` characterization, and order-truncated estimator retaining the first
  $L_r \le N$ time-domain taps via `Pi.zeroPadLinearMap`.
* `lsChannelEstimate_noiseless`, `truncatedChannelEstimate_noiseless`,
  `lsChannelEstimate_sub_compositeChannel`, `truncatedChannelEstimate_sub_compositeChannel`,
  `sum_norm_sq_truncatedChannelEstimate_sub`, `sum_norm_sq_truncatedChannelEstimate_sub_le`:
  noiseless exact recovery, linear error decomposition, and Pythagorean MSE reduction under
  order truncation.
* `lsEstimatorMatrix`, `lsChannelEstimate_eq_mulVec`, `hasLaw_lsChannelEstimate_error`,
  `integral_lsChannelEstimate_error_eq_zero`, `integral_lsChannelEstimate_eq`,
  `integral_truncatedChannelEstimate_eq`, `mse_lsChannelEstimate_eq`,
  `mse_truncatedChannelEstimate_eq`, `mse_truncatedChannelEstimate_ge_of_isNormalizedPilot`,
  `mse_truncatedChannelEstimate_dftPilot_eq`: affine complex Gaussian error law, unbiasedness
  of both estimators, closed-form MSE formulas, Cauchy–Schwarz MSE lower bound over normalized
  pilots, and exact optimality of DFT pilot sequences.

## Source correspondence

* `bare_jrnl_comsoc.tex` (`arXiv:2110.12799v1`, Section III-A
  ``):
  - Uplink frequency-domain received signal (Eq. (3)): `uplinkReceivedSignal`,
    `uplinkReceivedSignal_def`, `uplinkReceivedSignal_apply`,
    `uplinkReceivedSignal_eq_diagonal_mulVec`, `IsNormalizedPilot`, `isNormalizedPilot_def`,
    `isNormalizedPilot_iff`, `dftPilot`, `dftPilot_def`, `dftPilot_apply`,
    `isNormalizedPilot_dftPilot`, `dftPilot_ne_zero`.
  - Unconstrained LS and order-truncated channel estimators (Eq. (4) ``):
    `lsChannelEstimate`, `lsChannelEstimate_def`, `lsChannelEstimate_apply`,
    `lsChannelEstimate_eq_inv_diagonal`, `lsChannelEstimate_isLeastSquaresSol`,
    `lsChannelEstimate_add`, `lsChannelEstimate_zero`, `truncatedChannelEstimate`,
    `truncatedChannelEstimate_def`, `truncatedChannelEstimate_apply`,
    `truncatedChannelEstimate_of_lt`, `truncatedChannelEstimate_of_le`,
    `truncatedChannelEstimate_add`, `truncatedChannelEstimate_zero`.
  - Noiseless recovery and tap-truncation error reduction: `lsChannelEstimate_noiseless`,
    `truncatedChannelEstimate_noiseless`, `lsChannelEstimate_sub_compositeChannel`,
    `truncatedChannelEstimate_sub_compositeChannel`,
    `sum_norm_sq_truncatedChannelEstimate_sub`, `sum_norm_sq_truncatedChannelEstimate_sub_le`.
  - Stochastic error law, unbiasedness, and MSE bounds under
    $\mathbf{z}_q \sim \mathcal{CN}(\mathbf{0}, \sigma_z^2 \mathbf{I}_N)$:
    `lsEstimatorMatrix`, `lsEstimatorMatrix_def`, `lsChannelEstimate_eq_mulVec`,
    `hasLaw_lsChannelEstimate_error`, `integral_lsChannelEstimate_error_eq_zero`,
    `integral_lsChannelEstimate_eq`, `integral_truncatedChannelEstimate_eq`,
    `mse_lsChannelEstimate_eq`, `mse_truncatedChannelEstimate_eq`,
    `mse_truncatedChannelEstimate_ge_of_isNormalizedPilot`,
    `mse_truncatedChannelEstimate_dftPilot_eq`.

## Formalization Notes

None.
-/

@[expose] public section

open scoped BigOperators Matrix ComplexOrder
open MeasureTheory ProbabilityTheory

namespace Papers.arxiv_2110_12799

/-! ### Uplink Frequency-Domain Signal Model and Pilot Sequences -/

section UplinkSignalModel

/-- Frequency-domain uplink baseband signal $\mathbf{y}_q = [\mathbf{F}(\mathbf{d} +
\mathbf{R}\boldsymbol{\phi}_q)] \circ \sqrt{P_{\mathrm{UL}}}\mathbf{x} + \mathbf{z}_q \in
\mathbb{C}^N$ received at the AP during a training slot with uplink pilot power $P_{\mathrm{UL}}$,
pilot vector $\mathbf{x}$, direct channel $\mathbf{d}$, cascaded reflected channel matrix
$\mathbf{R}$, RIS reflection vector $\boldsymbol{\phi}$, and frequency-domain noise vector
$\mathbf{z}$. -/
noncomputable def uplinkReceivedSignal {N M : ℕ} (P_UL : ℝ) (x : Fin N → ℂ) (d : Fin N → ℂ)
    (R : Matrix (Fin N) (Fin M) ℂ) (φ : Fin M → ℂ) (z : Fin N → ℂ) : Fin N → ℂ :=
  fun n ↦ ((dftMatrix N).mulVec (compositeChannel d R φ) n) * ((√P_UL : ℂ) * x n) + z n

/-- Definitional function-level formula for `uplinkReceivedSignal`. -/
theorem uplinkReceivedSignal_def {N M : ℕ} (P_UL : ℝ) (x : Fin N → ℂ) (d : Fin N → ℂ)
    (R : Matrix (Fin N) (Fin M) ℂ) (φ : Fin M → ℂ) (z : Fin N → ℂ) :
    uplinkReceivedSignal P_UL x d R φ z = fun n ↦
      ((dftMatrix N).mulVec (compositeChannel d R φ) n) * ((√P_UL : ℂ) * x n) + z n := by
  rfl

/-- Pointwise evaluation of `uplinkReceivedSignal`. -/
@[simp, grind =]
theorem uplinkReceivedSignal_apply {N M : ℕ} (P_UL : ℝ) (x : Fin N → ℂ) (d : Fin N → ℂ)
    (R : Matrix (Fin N) (Fin M) ℂ) (φ : Fin M → ℂ) (z : Fin N → ℂ) (n : Fin N) :
    uplinkReceivedSignal P_UL x d R φ z n =
      ((dftMatrix N).mulVec (compositeChannel d R φ) n) * ((√P_UL : ℂ) * x n) + z n := by
  rfl

/-- Matrix-product representation of the uplink received signal:
$\mathbf{y} = \sqrt{P_{\mathrm{UL}}}\mathbf{X}\mathbf{F}(\mathbf{d} + \mathbf{R}\boldsymbol{\phi})
+ \mathbf{z}$, where $\mathbf{X} = \mathrm{diag}(\mathbf{x})$. -/
theorem uplinkReceivedSignal_eq_diagonal_mulVec {N M : ℕ} (P_UL : ℝ) (x : Fin N → ℂ)
    (d : Fin N → ℂ) (R : Matrix (Fin N) (Fin M) ℂ) (φ : Fin M → ℂ) (z : Fin N → ℂ) :
    uplinkReceivedSignal P_UL x d R φ z =
      ((√P_UL : ℂ) • (Matrix.diagonal x * dftMatrix N).mulVec (compositeChannel d R φ)) +
        z := by
  ext n
  simp only [uplinkReceivedSignal_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    ← Matrix.mulVec_mulVec, Matrix.mulVec_diagonal]
  ring

/-- Unit-energy normalization condition $\|\mathbf{x}\|^2 = \sum_{n=0}^{N-1} |x_n|^2 = 1$ on the
uplink pilot vector $\mathbf{x} \in \mathbb{C}^N$. -/
def IsNormalizedPilot {N : ℕ} (x : Fin N → ℂ) : Prop :=
  ∑ n : Fin N, ‖x n‖ ^ 2 = 1

/-- Definitional characterization of `IsNormalizedPilot`. -/
theorem isNormalizedPilot_def {N : ℕ} (x : Fin N → ℂ) :
    IsNormalizedPilot x ↔ ∑ n : Fin N, ‖x n‖ ^ 2 = 1 := by
  rfl

/-- Norm-squared characterization of `IsNormalizedPilot`. -/
@[simp, grind =]
theorem isNormalizedPilot_iff {N : ℕ} (x : Fin N → ℂ) :
    IsNormalizedPilot x ↔ ∑ n : Fin N, ‖x n‖ ^ 2 = 1 := by
  rfl

/-- Normalized DFT-column pilot sequence $\mathbf{x} = \frac{1}{\sqrt{N}} \mathbf{f}_{n_0} \in
\mathbb{C}^N$ with entries $x_n = \frac{1}{\sqrt{N}} \exp(2\pi i n_0 n / N)$ for $N > 0$. -/
noncomputable def dftPilot {N : ℕ} (n₀ : Fin N) : Fin N → ℂ :=
  fun n ↦ ((√(N : ℝ) : ℂ)⁻¹) * dftVector N n₀ n

/-- Definitional formula for `dftPilot`. -/
theorem dftPilot_def {N : ℕ} (n₀ : Fin N) :
    dftPilot n₀ = fun n ↦ ((√(N : ℝ) : ℂ)⁻¹) * dftVector N n₀ n := by
  rfl

/-- Pointwise evaluation of `dftPilot`. -/
@[simp, grind =]
theorem dftPilot_apply {N : ℕ} (n₀ n : Fin N) :
    dftPilot n₀ n = ((√(N : ℝ) : ℂ)⁻¹) * dftVector N n₀ n := by
  rfl

private lemma norm_dftVector (N : ℕ) (n₀ n : Fin N) : ‖dftVector N n₀ n‖ = 1 := by
  rw [dftVector_apply]
  have hexp : 2 * (Real.pi : ℂ) * Complex.I * ((n₀ : ℂ) * (n : ℂ) / (N : ℂ)) =
      ((2 * Real.pi * ((n₀ : ℝ) * (n : ℝ) / (N : ℝ)) : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  rw [hexp, Complex.norm_exp_ofReal_mul_I]

private lemma norm_dftMatrix (N : ℕ) (n k : Fin N) : ‖dftMatrix N n k‖ = 1 := by
  rw [dftMatrix_apply]
  have hexp : -2 * (Real.pi : ℂ) * Complex.I * ((n : ℂ) * (k : ℂ) / (N : ℂ)) =
      ((-2 * Real.pi * ((n : ℝ) * (k : ℝ) / (N : ℝ)) : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  rw [hexp, Complex.norm_exp_ofReal_mul_I]

private lemma norm_dftPilot {N : ℕ} (n₀ n : Fin N) :
    ‖dftPilot n₀ n‖ = (√(N : ℝ))⁻¹ := by
  rw [dftPilot_apply, norm_mul, norm_dftVector, mul_one, norm_inv, Complex.norm_real,
    Real.norm_of_nonneg (Real.sqrt_nonneg _)]

/-- Any DFT pilot vector `dftPilot n₀` satisfies `IsNormalizedPilot`. -/
theorem isNormalizedPilot_dftPilot {N : ℕ} (n₀ : Fin N) :
    IsNormalizedPilot (dftPilot n₀) := by
  rw [isNormalizedPilot_iff]
  have hterm : ∀ n : Fin N, ‖dftPilot n₀ n‖ ^ 2 = (N : ℝ)⁻¹ := by
    intro n
    rw [norm_dftPilot, inv_pow, Real.sq_sqrt (Nat.cast_nonneg N)]
  simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  exact mul_inv_cancel₀ (Nat.cast_ne_zero.mpr n₀.pos.ne')

/-- Every entry of the DFT pilot vector `dftPilot n₀` is nonzero. -/
theorem dftPilot_ne_zero {N : ℕ} (n₀ n : Fin N) : dftPilot n₀ n ≠ 0 := by
  have hnorm : ‖dftPilot n₀ n‖ ≠ 0 := by
    rw [norm_dftPilot]
    exact inv_ne_zero (Real.sqrt_ne_zero'.mpr (Nat.cast_pos.mpr n₀.pos))
  exact norm_ne_zero_iff.mp hnorm

end UplinkSignalModel

/-! ### Unconstrained Least-Squares and Order-Truncated Channel Estimators -/

section ChannelEstimators

/-- Unconstrained frequency-domain least-squares (LS) composite channel estimate
$\tilde{\mathbf{h}}_q = \frac{1}{N\sqrt{P_{\mathrm{UL}}}}\mathbf{F}^H\mathbf{X}^{-1}\mathbf{y}_q$
for uplink pilot power $P_{\mathrm{UL}}$, pilot vector $\mathbf{x}$, and received signal
$\mathbf{y}$. -/
noncomputable def lsChannelEstimate {N : ℕ} (P_UL : ℝ) (x y : Fin N → ℂ) : Fin N → ℂ :=
  (((N : ℂ) * (√P_UL : ℂ))⁻¹) • ((dftMatrix N)ᴴ.mulVec (fun n ↦ (x n)⁻¹ * y n))

/-- Definitional formula for `lsChannelEstimate`. -/
theorem lsChannelEstimate_def {N : ℕ} (P_UL : ℝ) (x y : Fin N → ℂ) :
    lsChannelEstimate P_UL x y =
      (((N : ℂ) * (√P_UL : ℂ))⁻¹) • ((dftMatrix N)ᴴ.mulVec (fun n ↦ (x n)⁻¹ * y n)) := by
  rfl

/-- Pointwise evaluation of `lsChannelEstimate`. -/
@[simp, grind =]
theorem lsChannelEstimate_apply {N : ℕ} (P_UL : ℝ) (x y : Fin N → ℂ) (k : Fin N) :
    lsChannelEstimate P_UL x y k =
      ((N : ℂ) * (√P_UL : ℂ))⁻¹ * ((dftMatrix N)ᴴ.mulVec (fun n ↦ (x n)⁻¹ * y n)) k := by
  rfl

/-- Matrix-inverse form of the LS channel estimate when all pilot entries $x_n$ are nonzero:
$\tilde{\mathbf{h}} = \frac{1}{N\sqrt{P_{\mathrm{UL}}}}\mathbf{F}^H\mathbf{X}^{-1}\mathbf{y}$
with $\mathbf{X} = \mathrm{diag}(\mathbf{x})$. -/
theorem lsChannelEstimate_eq_inv_diagonal {N : ℕ} (P_UL : ℝ) {x : Fin N → ℂ}
    (hx : ∀ n, x n ≠ 0) (y : Fin N → ℂ) :
    lsChannelEstimate P_UL x y =
      (((N : ℂ) * (√P_UL : ℂ))⁻¹) • ((dftMatrix N)ᴴ.mulVec ((Matrix.diagonal x)⁻¹.mulVec y)) := by
  obtain ⟨u, hu⟩ := Pi.isUnit_iff.mpr fun n ↦ isUnit_iff_ne_zero.mpr (hx n)
  rw [lsChannelEstimate_def, ← hu, Matrix.inv_diagonal, Ring.inverse_unit]
  congr 2
  ext n
  simp [Matrix.mulVec_diagonal]

/-- Euclidean least-squares optimality (`Matrix.IsLeastSquaresSol`) of `lsChannelEstimate` for the
frequency-domain observation operator $\sqrt{P_{\mathrm{UL}}}\,\mathrm{diag}(\mathbf{x})\mathbf{F}$
whenever $N > 0$, $P_{\mathrm{UL}} > 0$, and $x_n \ne 0$ for all $n$. -/
theorem lsChannelEstimate_isLeastSquaresSol {N : ℕ} [NeZero N] {P_UL : ℝ} (hP : 0 < P_UL)
    {x : Fin N → ℂ} (hx : ∀ n, x n ≠ 0) (y : Fin N → ℂ) :
    ((√P_UL : ℂ) • (Matrix.diagonal x * dftMatrix N)).IsLeastSquaresSol
      (WithLp.toLp 2 y) (WithLp.toLp 2 (lsChannelEstimate P_UL x y)) := by
  refine Matrix.isLeastSquaresSol_of_toEuclideanLin_eq ?_
  ext n
  have hsqrt : (√P_UL : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hP).ne'
  have hN : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  have hmul : ((dftMatrix N).mulVec (lsChannelEstimate P_UL x y)) n =
      ((√P_UL : ℂ))⁻¹ * ((x n)⁻¹ * y n) := by
    rw [lsChannelEstimate_def, Matrix.mulVec_smul, Matrix.mulVec_mulVec,
      dftMatrix_mul_conjTranspose_self, Matrix.smul_mulVec, Matrix.one_mulVec,
      Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul, mul_inv]
    calc
      ((N : ℂ)⁻¹ * (√P_UL : ℂ)⁻¹) * ((N : ℂ) * ((x n)⁻¹ * y n))
        = ((N : ℂ)⁻¹ * (N : ℂ)) * ((√P_UL : ℂ)⁻¹ * ((x n)⁻¹ * y n)) := by ring
      _ = (√P_UL : ℂ)⁻¹ * ((x n)⁻¹ * y n) := by rw [inv_mul_cancel₀ hN, one_mul]
  change (((√P_UL : ℂ) • (Matrix.diagonal x * dftMatrix N)).mulVec
      (lsChannelEstimate P_UL x y)) n = y n
  rw [Matrix.smul_mulVec, ← Matrix.mulVec_mulVec, Pi.smul_apply, Matrix.mulVec_diagonal,
    smul_eq_mul, hmul]
  calc
    (√P_UL : ℂ) * (x n * ((√P_UL : ℂ)⁻¹ * ((x n)⁻¹ * y n)))
      = ((√P_UL : ℂ) * (√P_UL : ℂ)⁻¹) * ((x n * (x n)⁻¹) * y n) := by ring
    _ = y n := by rw [mul_inv_cancel₀ hsqrt, mul_inv_cancel₀ (hx n), one_mul, one_mul]

/-- Additivity of the LS channel estimator in the received signal $\mathbf{y}$. -/
theorem lsChannelEstimate_add {N : ℕ} (P_UL : ℝ) (x y₁ y₂ : Fin N → ℂ) :
    lsChannelEstimate P_UL x (y₁ + y₂) =
      lsChannelEstimate P_UL x y₁ + lsChannelEstimate P_UL x y₂ := by
  rw [lsChannelEstimate_def, lsChannelEstimate_def, lsChannelEstimate_def]
  have hvec : (fun n ↦ (x n)⁻¹ * (y₁ + y₂) n) =
      (fun n ↦ (x n)⁻¹ * y₁ n) + (fun n ↦ (x n)⁻¹ * y₂ n) := by
    ext n
    simp [mul_add]
  rw [hvec, Matrix.mulVec_add, smul_add]

/-- The LS channel estimate of a zero received signal vanishes identically. -/
@[simp]
theorem lsChannelEstimate_zero {N : ℕ} (P_UL : ℝ) (x : Fin N → ℂ) :
    lsChannelEstimate P_UL x 0 = 0 := by
  have h0 : (fun n : Fin N ↦ (x n)⁻¹ * (0 : Fin N → ℂ) n) = 0 := by
    ext n
    simp
  rw [lsChannelEstimate_def, h0, Matrix.mulVec_zero, smul_zero]

/-- Order-truncated composite channel estimate
$\hat{\mathbf{h}}_q = [\tilde{h}_{q,0}, \dots, \tilde{h}_{q,L_r - 1}, \mathbf{0}_{1 \times
(N - L_r)}]^T$ retaining the first $L_r \le N$ time-domain taps of $\tilde{\mathbf{h}}$ and
zero-padding the remaining $N - L_r$ taps via `Pi.zeroPadLinearMap`. -/
def truncatedChannelEstimate (L_r N : ℕ) (_hLr : L_r ≤ N) (h_tilde : Fin N → ℂ) : Fin N → ℂ :=
  Pi.zeroPadLinearMap ℂ L_r N (Pi.zeroPadLinearMap ℂ N L_r h_tilde)

/-- Definitional formula for `truncatedChannelEstimate`. -/
theorem truncatedChannelEstimate_def (L_r N : ℕ) (hLr : L_r ≤ N) (h_tilde : Fin N → ℂ) :
    truncatedChannelEstimate L_r N hLr h_tilde =
      Pi.zeroPadLinearMap ℂ L_r N (Pi.zeroPadLinearMap ℂ N L_r h_tilde) := by
  rfl

/-- Pointwise evaluation of `truncatedChannelEstimate`. -/
@[simp, grind =]
theorem truncatedChannelEstimate_apply (L_r N : ℕ) (hLr : L_r ≤ N) (h_tilde : Fin N → ℂ)
    (k : Fin N) :
    truncatedChannelEstimate L_r N hLr h_tilde k =
      if (k : ℕ) < L_r then h_tilde k else 0 := by
  rw [truncatedChannelEstimate_def, Pi.zeroPadLinearMap_apply]
  split_ifs with hk
  · simp [k.isLt]
  · rfl

/-- Within the channel delay spread `(k : ℕ) < L_r`, `truncatedChannelEstimate` agrees with
`h_tilde`. -/
theorem truncatedChannelEstimate_of_lt (L_r N : ℕ) (hLr : L_r ≤ N) (h_tilde : Fin N → ℂ)
    (k : Fin N) (hk : (k : ℕ) < L_r) :
    truncatedChannelEstimate L_r N hLr h_tilde k = h_tilde k := by
  simp [hk]

/-- Beyond the channel delay spread `L_r ≤ (k : ℕ)`, `truncatedChannelEstimate` vanishes. -/
theorem truncatedChannelEstimate_of_le (L_r N : ℕ) (hLr : L_r ≤ N) (h_tilde : Fin N → ℂ)
    (k : Fin N) (hk : L_r ≤ (k : ℕ)) :
    truncatedChannelEstimate L_r N hLr h_tilde k = 0 := by
  have hnot : ¬ (k : ℕ) < L_r := Nat.not_lt.mpr hk
  simp [hnot]

/-- Additivity of `truncatedChannelEstimate`. -/
theorem truncatedChannelEstimate_add (L_r N : ℕ) (hLr : L_r ≤ N) (h₁ h₂ : Fin N → ℂ) :
    truncatedChannelEstimate L_r N hLr (h₁ + h₂) =
      truncatedChannelEstimate L_r N hLr h₁ + truncatedChannelEstimate L_r N hLr h₂ := by
  ext k
  by_cases hk : (k : ℕ) < L_r <;> simp [hk]

/-- Zero preservation of `truncatedChannelEstimate`. -/
@[simp]
theorem truncatedChannelEstimate_zero (L_r N : ℕ) (hLr : L_r ≤ N) :
    truncatedChannelEstimate L_r N hLr 0 = 0 := by
  ext k
  simp

end ChannelEstimators

/-! ### Noiseless Exact Recovery and Pythagorean MSE Reduction -/

section DeterministicRecoveryAndTruncation

/-- Exact noiseless recovery of the composite channel $\mathbf{h} = \mathbf{d} +
\mathbf{R}\boldsymbol{\phi}$ by the frequency-domain LS estimator whenever $N > 0$,
$P_{\mathrm{UL}} > 0$, and $x_n \ne 0$ for all $n$. -/
theorem lsChannelEstimate_noiseless {N M : ℕ} [NeZero N] {P_UL : ℝ} (hP : 0 < P_UL)
    {x : Fin N → ℂ} (hx : ∀ n, x n ≠ 0) (d : Fin N → ℂ)
    (R : Matrix (Fin N) (Fin M) ℂ) (φ : Fin M → ℂ) :
    lsChannelEstimate P_UL x (uplinkReceivedSignal P_UL x d R φ 0) =
      compositeChannel d R φ := by
  have hsqrt : (√P_UL : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hP).ne'
  have hvec : (fun n ↦ (x n)⁻¹ * uplinkReceivedSignal P_UL x d R φ 0 n) =
      (√P_UL : ℂ) • (dftMatrix N).mulVec (compositeChannel d R φ) := by
    ext n
    simp only [uplinkReceivedSignal_apply, Pi.zero_apply, add_zero, Pi.smul_apply, smul_eq_mul]
    calc
      (x n)⁻¹ * (((dftMatrix N).mulVec (compositeChannel d R φ) n) * ((√P_UL : ℂ) * x n))
        = ((x n)⁻¹ * x n) * ((√P_UL : ℂ) * ((dftMatrix N).mulVec (compositeChannel d R φ) n)) := by
            ring
      _ = (√P_UL : ℂ) * ((dftMatrix N).mulVec (compositeChannel d R φ) n) := by
            rw [inv_mul_cancel₀ (hx n), one_mul]
  rw [lsChannelEstimate_def, hvec, Matrix.mulVec_smul, smul_smul]
  have hcoeff : ((N : ℂ) * (√P_UL : ℂ))⁻¹ * (√P_UL : ℂ) = (N : ℂ)⁻¹ := by
    rw [mul_inv, mul_assoc, inv_mul_cancel₀ hsqrt, mul_one]
  rw [hcoeff, inv_dftMatrix_conjTranspose_mulVec]

/-- Any channel vector supported on the first $L_r \le N$ taps is preserved identically by
`truncatedChannelEstimate L_r N hLr`. -/
theorem truncatedChannelEstimate_eq_self {L_r N : ℕ} (hLr : L_r ≤ N) {h : Fin N → ℂ}
    (hh : ∀ k : Fin N, L_r ≤ (k : ℕ) → h k = 0) :
    truncatedChannelEstimate L_r N hLr h = h := by
  ext k
  by_cases hk : (k : ℕ) < L_r
  · exact truncatedChannelEstimate_of_lt L_r N hLr h k hk
  · have hle : L_r ≤ (k : ℕ) := Nat.not_lt.mp hk
    rw [truncatedChannelEstimate_of_le L_r N hLr h k hle, hh k hle]

/-- Exact noiseless recovery of the composite channel $\mathbf{h} = \mathbf{d} +
\mathbf{R}\boldsymbol{\phi}$ by the order-truncated LS estimator of order
$L_r = L_u + L_v - 1$ whenever $L_d \le L_r \le N$, $N > 0$, $P_{\mathrm{UL}} > 0$, and
$x_n \ne 0$ for all $n$. -/
theorem truncatedChannelEstimate_noiseless {L_d L_u L_v N M : ℕ} [NeZero N]
    (hLd : L_d ≤ N) (hLr : L_u + L_v - 1 ≤ N) (hLdr : L_d ≤ L_u + L_v - 1)
    {P_UL : ℝ} (hP : 0 < P_UL) {x : Fin N → ℂ} (hx : ∀ n, x n ≠ 0)
    (d_tilde : Fin L_d → ℂ) (u : Fin M → Fin L_u → ℂ) (v : Fin M → Fin L_v → ℂ)
    (φ : Fin M → ℂ) :
    truncatedChannelEstimate (L_u + L_v - 1) N hLr
      (lsChannelEstimate P_UL x
        (uplinkReceivedSignal P_UL x (directChannel hLd d_tilde)
          (cascadedChannelMatrix hLr u v) φ 0)) =
      compositeChannel (directChannel hLd d_tilde) (cascadedChannelMatrix hLr u v) φ := by
  rw [lsChannelEstimate_noiseless hP hx]
  exact truncatedChannelEstimate_eq_self hLr
    (compositeChannel_eq_zero_of_le hLd hLr hLdr d_tilde u v φ)

/-- Linear error decomposition of the unconstrained LS channel estimator:
$\tilde{\mathbf{h}} - \mathbf{h} = \frac{1}{N\sqrt{P_{\mathrm{UL}}}}\mathbf{F}^H\mathbf{X}^{-1}
\mathbf{z}$. -/
theorem lsChannelEstimate_sub_compositeChannel {N M : ℕ} [NeZero N] {P_UL : ℝ} (hP : 0 < P_UL)
    {x : Fin N → ℂ} (hx : ∀ n, x n ≠ 0) (d : Fin N → ℂ)
    (R : Matrix (Fin N) (Fin M) ℂ) (φ : Fin M → ℂ) (z : Fin N → ℂ) :
    lsChannelEstimate P_UL x (uplinkReceivedSignal P_UL x d R φ z) -
      compositeChannel d R φ = lsChannelEstimate P_UL x z := by
  have hy : uplinkReceivedSignal P_UL x d R φ z =
      uplinkReceivedSignal P_UL x d R φ 0 + z := by
    ext n
    simp [uplinkReceivedSignal_apply]
  rw [hy, lsChannelEstimate_add, lsChannelEstimate_noiseless hP hx, add_sub_cancel_left]

/-- Linear error decomposition of the order-truncated LS channel estimator when the true
composite channel $\mathbf{h} = \mathbf{d} + \mathbf{R}\boldsymbol{\phi}$ has zero taps
beyond $L_r$. -/
theorem truncatedChannelEstimate_sub_compositeChannel {L_r N M : ℕ} [NeZero N]
    (hLr : L_r ≤ N) {P_UL : ℝ} (hP : 0 < P_UL) {x : Fin N → ℂ} (hx : ∀ n, x n ≠ 0)
    (d : Fin N → ℂ) (R : Matrix (Fin N) (Fin M) ℂ) (φ : Fin M → ℂ) (z : Fin N → ℂ)
    (htrue : ∀ k : Fin N, L_r ≤ (k : ℕ) → compositeChannel d R φ k = 0) :
    truncatedChannelEstimate L_r N hLr
        (lsChannelEstimate P_UL x (uplinkReceivedSignal P_UL x d R φ z)) -
      compositeChannel d R φ =
      truncatedChannelEstimate L_r N hLr (lsChannelEstimate P_UL x z) := by
  have hls : lsChannelEstimate P_UL x (uplinkReceivedSignal P_UL x d R φ z) =
      compositeChannel d R φ + lsChannelEstimate P_UL x z :=
    eq_add_of_sub_eq' (lsChannelEstimate_sub_compositeChannel hP hx d R φ z)
  rw [hls, truncatedChannelEstimate_add, truncatedChannelEstimate_eq_self hLr htrue,
    add_sub_cancel_left]

/-- Pythagorean decomposition of the squared channel estimation error under order truncation:
whenever the true channel $\mathbf{h}_{\mathrm{true}}$ vanishes for tap indices $k \ge L_r$,
$\|\tilde{\mathbf{h}} - \mathbf{h}_{\mathrm{true}}\|^2 =
\|\hat{\mathbf{h}} - \mathbf{h}_{\mathrm{true}}\|^2 +
\|\tilde{\mathbf{h}} - \hat{\mathbf{h}}\|^2$. -/
theorem sum_norm_sq_truncatedChannelEstimate_sub (L_r N : ℕ) (hLr : L_r ≤ N)
    (h_tilde h_true : Fin N → ℂ) (htrue : ∀ k : Fin N, L_r ≤ (k : ℕ) → h_true k = 0) :
    ∑ k : Fin N, ‖h_tilde k - h_true k‖ ^ 2 =
      ∑ k : Fin N, ‖truncatedChannelEstimate L_r N hLr h_tilde k - h_true k‖ ^ 2 +
        ∑ k : Fin N, ‖h_tilde k - truncatedChannelEstimate L_r N hLr h_tilde k‖ ^ 2 := by
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  by_cases hk : (k : ℕ) < L_r
  · rw [truncatedChannelEstimate_of_lt L_r N hLr h_tilde k hk, sub_self, norm_zero,
      zero_pow two_ne_zero, add_zero]
  · have hle : L_r ≤ (k : ℕ) := Nat.not_lt.mp hk
    rw [truncatedChannelEstimate_of_le L_r N hLr h_tilde k hle, htrue k hle, sub_zero, sub_zero,
      norm_zero, zero_pow two_ne_zero, zero_add]

/-- Order truncation does not increase the squared channel estimation error whenever the true
channel $\mathbf{h}_{\mathrm{true}}$ vanishes beyond tap index $L_r$:
$\|\hat{\mathbf{h}} - \mathbf{h}_{\mathrm{true}}\|^2 \le
\|\tilde{\mathbf{h}} - \mathbf{h}_{\mathrm{true}}\|^2$. -/
theorem sum_norm_sq_truncatedChannelEstimate_sub_le (L_r N : ℕ) (hLr : L_r ≤ N)
    (h_tilde h_true : Fin N → ℂ) (htrue : ∀ k : Fin N, L_r ≤ (k : ℕ) → h_true k = 0) :
    ∑ k : Fin N, ‖truncatedChannelEstimate L_r N hLr h_tilde k - h_true k‖ ^ 2 ≤
      ∑ k : Fin N, ‖h_tilde k - h_true k‖ ^ 2 := by
  rw [sum_norm_sq_truncatedChannelEstimate_sub L_r N hLr h_tilde h_true htrue]
  exact le_add_of_nonneg_right (Finset.sum_nonneg fun k _ ↦ sq_nonneg _)

end DeterministicRecoveryAndTruncation

/-! ### Stochastic Unbiasedness and MSE Bounds under Proper Complex Gaussian Noise -/

section StochasticErrorAndMSE

/-- Linear LS channel estimator matrix
$\mathbf{W}_{\mathrm{LS}} = \frac{1}{N\sqrt{P_{\mathrm{UL}}}}\mathbf{F}^H\mathbf{X}^{-1} \in
\mathbb{C}^{N \times N}$ mapping the received frequency-domain vector $\mathbf{y}$ to
$\tilde{\mathbf{h}} = \mathbf{W}_{\mathrm{LS}}\mathbf{y}$. -/
noncomputable def lsEstimatorMatrix {N : ℕ} (P_UL : ℝ) (x : Fin N → ℂ) :
    Matrix (Fin N) (Fin N) ℂ :=
  (((N : ℂ) * (√P_UL : ℂ))⁻¹) • ((dftMatrix N)ᴴ * Matrix.diagonal (fun n ↦ (x n)⁻¹))

/-- Definitional formula for `lsEstimatorMatrix`. -/
theorem lsEstimatorMatrix_def {N : ℕ} (P_UL : ℝ) (x : Fin N → ℂ) :
    lsEstimatorMatrix P_UL x =
      (((N : ℂ) * (√P_UL : ℂ))⁻¹) • ((dftMatrix N)ᴴ * Matrix.diagonal (fun n ↦ (x n)⁻¹)) := by
  rfl

/-- Matrix-vector multiplication representation of `lsChannelEstimate`:
$\tilde{\mathbf{h}} = \mathbf{W}_{\mathrm{LS}}\mathbf{y}$. -/
theorem lsChannelEstimate_eq_mulVec {N : ℕ} (P_UL : ℝ) (x y : Fin N → ℂ) :
    lsChannelEstimate P_UL x y = (lsEstimatorMatrix P_UL x).mulVec y := by
  have hdiag : (Matrix.diagonal fun n ↦ (x n)⁻¹).mulVec y = fun n ↦ (x n)⁻¹ * y n := by
    ext n
    rw [Matrix.mulVec_diagonal]
  rw [lsChannelEstimate_def, lsEstimatorMatrix_def, Matrix.smul_mulVec, ← Matrix.mulVec_mulVec,
    hdiag]

private lemma posSemidef_smul_one (N : ℕ) {σzSq : ℝ} (hσ : 0 ≤ σzSq) :
    (σzSq • (1 : Matrix (Fin N) (Fin N) ℂ)).PosSemidef := by
  have hdiag : σzSq • (1 : Matrix (Fin N) (Fin N) ℂ) =
      Matrix.diagonal (fun _ : Fin N ↦ (σzSq : ℂ)) := by
    ext i j
    by_cases hij : i = j <;> simp [hij, Complex.real_smul]
  rw [hdiag]
  exact Matrix.posSemidef_diagonal_iff.mpr fun _ ↦ Complex.zero_le_real.mpr hσ

/-- Under proper complex Gaussian receiver noise $\mathbf{z} \sim \mathcal{CN}(\mathbf{0},
\sigma_z^2 \mathbf{I}_N)$, the unconstrained LS channel estimation error
$\tilde{\mathbf{h}} - \mathbf{h}$ follows a zero-mean proper complex Gaussian distribution
with covariance $\mathbf{W}_{\mathrm{LS}}(\sigma_z^2 \mathbf{I}_N)\mathbf{W}_{\mathrm{LS}}^H$. -/
theorem hasLaw_lsChannelEstimate_error {N M : ℕ} [NeZero N] {P_UL σzSq : ℝ}
    (hP : 0 < P_UL) (hσ : 0 ≤ σzSq) {x : Fin N → ℂ} (hx : ∀ n, x n ≠ 0)
    (d : Fin N → ℂ) (R : Matrix (Fin N) (Fin M) ℂ) (φ : Fin M → ℂ) :
    ProbabilityTheory.HasLaw
      (fun z ↦ lsChannelEstimate P_UL x (uplinkReceivedSignal P_UL x d R φ z) -
        compositeChannel d R φ)
      (TauCeti.Probability.properComplexGaussianMeasure 0
        (lsEstimatorMatrix P_UL x * (σzSq • 1) * (lsEstimatorMatrix P_UL x)ᴴ))
      (TauCeti.Probability.properComplexGaussianMeasure 0 (σzSq • 1)) := by
  have hfun : (fun z ↦ lsChannelEstimate P_UL x (uplinkReceivedSignal P_UL x d R φ z) -
      compositeChannel d R φ) =
      fun z ↦ (lsEstimatorMatrix P_UL x).mulVec z + 0 := by
    funext z
    rw [lsChannelEstimate_sub_compositeChannel hP hx d R φ z, lsChannelEstimate_eq_mulVec,
      add_zero]
  rw [hfun]
  have haff := (ProbabilityTheory.HasLaw.id
    (μ := TauCeti.Probability.properComplexGaussianMeasure (0 : Fin N → ℂ)
      (σzSq • (1 : Matrix (Fin N) (Fin N) ℂ)))).affine_properComplexGaussianMeasure
    (posSemidef_smul_one N hσ) (lsEstimatorMatrix P_UL x) 0
  simpa only [id_eq, Matrix.mulVec_zero, add_zero] using haff

private noncomputable def mulVecRealCLM {N : ℕ} (A : Matrix (Fin N) (Fin N) ℂ) :
    (Fin N → ℂ) →L[ℝ] (Fin N → ℂ) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun z ↦ A.mulVec z
      map_add' := fun z₁ z₂ ↦ Matrix.mulVec_add A z₁ z₂
      map_smul' := fun r z ↦ by
        ext i
        simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, Complex.real_smul,
          RingHom.id_apply, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        ring }

private noncomputable def truncatedLsCLM (L_r N : ℕ) (hLr : L_r ≤ N)
    (P_UL : ℝ) (x : Fin N → ℂ) : (Fin N → ℂ) →L[ℝ] (Fin N → ℂ) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun z ↦ truncatedChannelEstimate L_r N hLr (lsChannelEstimate P_UL x z)
      map_add' := fun z₁ z₂ ↦ by
        rw [lsChannelEstimate_add, truncatedChannelEstimate_add]
      map_smul' := fun r z ↦ by
        ext k
        by_cases hk : (k : ℕ) < L_r
        · simp only [hk, truncatedChannelEstimate_apply, ↓reduceIte, lsChannelEstimate_apply,
            Pi.smul_apply, Complex.real_smul, RingHom.id_apply]
          have hmul : (fun n ↦ (x n)⁻¹ * ((r : ℂ) * z n)) =
              (r : ℂ) • (fun n ↦ (x n)⁻¹ * z n) := by
            ext n
            simp only [Pi.smul_apply, smul_eq_mul]
            ring
          rw [hmul, Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul]
          ring
        · simp [hk] }

private lemma integral_lsChannelEstimate_noise_eq_zero {N : ℕ} (P_UL σzSq : ℝ) (x : Fin N → ℂ) :
    ∫ z, lsChannelEstimate P_UL x z
        ∂TauCeti.Probability.properComplexGaussianMeasure 0 (σzSq • 1) = 0 := by
  have hfn : (fun z ↦ lsChannelEstimate P_UL x z) = mulVecRealCLM (lsEstimatorMatrix P_UL x) := by
    ext z k
    rw [lsChannelEstimate_eq_mulVec]
    rfl
  rw [hfn, (mulVecRealCLM (lsEstimatorMatrix P_UL x)).integral_comp_id_comm
    IsGaussian.integrable_id,
    TauCeti.Probability.integral_id_properComplexGaussianMeasure, map_zero]

/-- Zero-mean property of the unconstrained LS channel estimation error under
$\mathbf{z} \sim \mathcal{CN}(\mathbf{0}, \sigma_z^2 \mathbf{I}_N)$. -/
theorem integral_lsChannelEstimate_error_eq_zero {N M : ℕ} [NeZero N] {P_UL : ℝ} (hP : 0 < P_UL)
    (σzSq : ℝ) {x : Fin N → ℂ} (hx : ∀ n, x n ≠ 0)
    (d : Fin N → ℂ) (R : Matrix (Fin N) (Fin M) ℂ) (φ : Fin M → ℂ) :
    ∫ z, (lsChannelEstimate P_UL x (uplinkReceivedSignal P_UL x d R φ z) -
        compositeChannel d R φ)
        ∂TauCeti.Probability.properComplexGaussianMeasure 0 (σzSq • 1) = 0 := by
  have hfn : (fun z ↦ lsChannelEstimate P_UL x (uplinkReceivedSignal P_UL x d R φ z) -
      compositeChannel d R φ) = fun z ↦ lsChannelEstimate P_UL x z := by
    funext z
    exact lsChannelEstimate_sub_compositeChannel hP hx d R φ z
  rw [hfn]
  exact integral_lsChannelEstimate_noise_eq_zero P_UL σzSq x

/-- Unbiasedness of the unconstrained LS composite channel estimator under
$\mathbf{z} \sim \mathcal{CN}(\mathbf{0}, \sigma_z^2 \mathbf{I}_N)$:
$\mathbb{E}[\tilde{\mathbf{h}}] = \mathbf{d} + \mathbf{R}\boldsymbol{\phi}$. -/
theorem integral_lsChannelEstimate_eq {N M : ℕ} [NeZero N] {P_UL : ℝ} (hP : 0 < P_UL)
    (σzSq : ℝ) {x : Fin N → ℂ} (hx : ∀ n, x n ≠ 0)
    (d : Fin N → ℂ) (R : Matrix (Fin N) (Fin M) ℂ) (φ : Fin M → ℂ) :
    ∫ z, lsChannelEstimate P_UL x (uplinkReceivedSignal P_UL x d R φ z)
        ∂TauCeti.Probability.properComplexGaussianMeasure 0 (σzSq • 1) =
      compositeChannel d R φ := by
  let μ := TauCeti.Probability.properComplexGaussianMeasure (0 : Fin N → ℂ)
    (σzSq • (1 : Matrix (Fin N) (Fin N) ℂ))
  have hfn : (fun z ↦ lsChannelEstimate P_UL x (uplinkReceivedSignal P_UL x d R φ z)) =
      fun z ↦ compositeChannel d R φ + lsChannelEstimate P_UL x z := by
    funext z
    exact eq_add_of_sub_eq' (lsChannelEstimate_sub_compositeChannel hP hx d R φ z)
  have hint : Integrable (fun z ↦ lsChannelEstimate P_UL x z) μ := by
    have hclm : (fun z ↦ lsChannelEstimate P_UL x z) =
        mulVecRealCLM (lsEstimatorMatrix P_UL x) := by
      ext z k
      rw [lsChannelEstimate_eq_mulVec]
      rfl
    rw [hclm]
    exact (mulVecRealCLM (lsEstimatorMatrix P_UL x)).integrable_comp
      IsGaussian.integrable_id
  rw [hfn, integral_add (integrable_const _) hint, integral_const,
    integral_lsChannelEstimate_noise_eq_zero P_UL σzSq x, add_zero]
  simp [μ]

/-- Unbiasedness of the order-truncated LS composite channel estimator under
$\mathbf{z} \sim \mathcal{CN}(\mathbf{0}, \sigma_z^2 \mathbf{I}_N)$ whenever
$L_d \le L_u + L_v - 1 \le N$:
$\mathbb{E}[\hat{\mathbf{h}}] = \mathbf{d} + \mathbf{R}\boldsymbol{\phi}$. -/
theorem integral_truncatedChannelEstimate_eq {L_d L_u L_v N M : ℕ} [NeZero N]
    (hLd : L_d ≤ N) (hLr : L_u + L_v - 1 ≤ N) (hLdr : L_d ≤ L_u + L_v - 1)
    {P_UL : ℝ} (hP : 0 < P_UL) (σzSq : ℝ) {x : Fin N → ℂ} (hx : ∀ n, x n ≠ 0)
    (d_tilde : Fin L_d → ℂ) (u : Fin M → Fin L_u → ℂ) (v : Fin M → Fin L_v → ℂ)
    (φ : Fin M → ℂ) :
    ∫ z, truncatedChannelEstimate (L_u + L_v - 1) N hLr
        (lsChannelEstimate P_UL x
          (uplinkReceivedSignal P_UL x (directChannel hLd d_tilde)
            (cascadedChannelMatrix hLr u v) φ z))
        ∂TauCeti.Probability.properComplexGaussianMeasure 0 (σzSq • 1) =
      compositeChannel (directChannel hLd d_tilde) (cascadedChannelMatrix hLr u v) φ := by
  let L_r := L_u + L_v - 1
  let d := directChannel hLd d_tilde
  let R := cascadedChannelMatrix hLr u v
  let h_true := compositeChannel d R φ
  let μ := TauCeti.Probability.properComplexGaussianMeasure (0 : Fin N → ℂ)
    (σzSq • (1 : Matrix (Fin N) (Fin N) ℂ))
  have hzero : ∀ k : Fin N, L_r ≤ (k : ℕ) → h_true k = 0 :=
    compositeChannel_eq_zero_of_le hLd hLr hLdr d_tilde u v φ
  have hfn : (fun z ↦ truncatedChannelEstimate L_r N hLr
      (lsChannelEstimate P_UL x (uplinkReceivedSignal P_UL x d R φ z))) =
      fun z ↦ h_true + truncatedChannelEstimate L_r N hLr (lsChannelEstimate P_UL x z) := by
    funext z
    exact eq_add_of_sub_eq'
      (truncatedChannelEstimate_sub_compositeChannel hLr hP hx d R φ z hzero)
  have hclm : (fun z ↦ truncatedChannelEstimate L_r N hLr (lsChannelEstimate P_UL x z)) =
      truncatedLsCLM L_r N hLr P_UL x := rfl
  have hint : Integrable
      (fun z ↦ truncatedChannelEstimate L_r N hLr (lsChannelEstimate P_UL x z)) μ := by
    rw [hclm]
    exact (truncatedLsCLM L_r N hLr P_UL x).integrable_comp
      IsGaussian.integrable_id
  have hint0 : ∫ z, truncatedChannelEstimate L_r N hLr (lsChannelEstimate P_UL x z) ∂μ = 0 := by
    rw [hclm, (truncatedLsCLM L_r N hLr P_UL x).integral_comp_id_comm
      IsGaussian.integrable_id,
      TauCeti.Probability.integral_id_properComplexGaussianMeasure, map_zero]
  rw [hfn, integral_add (integrable_const _) hint, integral_const, hint0, add_zero]
  simp [μ, h_true, d, R]

private lemma lsErrorCov_diag_re {N : ℕ} {P_UL : ℝ} (hP : 0 < P_UL)
    (x : Fin N → ℂ) (σzSq : ℝ) (k : Fin N) :
    ((lsEstimatorMatrix P_UL x * (σzSq • (1 : Matrix (Fin N) (Fin N) ℂ)) *
      (lsEstimatorMatrix P_UL x)ᴴ) k k).re =
      σzSq / ((N : ℝ) ^ 2 * P_UL) * ∑ n : Fin N, ‖x n‖⁻¹ ^ 2 := by
  let c : ℂ := ((N : ℂ) * (√P_UL : ℂ))⁻¹
  let D : Matrix (Fin N) (Fin N) ℂ := Matrix.diagonal (fun n ↦ (x n)⁻¹)
  have hc_star : star c = c := by
    simp only [c, star_inv₀, star_mul', RCLike.star_def, Complex.conj_natCast,
      Complex.conj_ofReal]
  have hc_mul : c * (σzSq : ℂ) * c = ((σzSq / ((N : ℝ) ^ 2 * P_UL) : ℝ) : ℂ) := by
    have hsqrt : (√P_UL : ℂ) * (√P_UL : ℂ) = (P_UL : ℂ) := by
      rw [← Complex.ofReal_mul, Real.mul_self_sqrt hP.le]
    push_cast [c]
    rw [div_eq_mul_inv]
    calc
      ((N : ℂ) * (√P_UL : ℂ))⁻¹ * (σzSq : ℂ) * ((N : ℂ) * (√P_UL : ℂ))⁻¹
        = (σzSq : ℂ) * (((N : ℂ) * (N : ℂ)) * ((√P_UL : ℂ) * (√P_UL : ℂ)))⁻¹ := by
            rw [mul_inv, mul_inv]
            ring
      _ = (σzSq : ℂ) * ((N : ℂ) ^ 2 * (P_UL : ℂ))⁻¹ := by
            rw [hsqrt, sq]
  have hD_mul : D * Dᴴ = Matrix.diagonal (fun n ↦ ((‖x n‖⁻¹ ^ 2 : ℝ) : ℂ)) := by
    have hDH : Dᴴ = Matrix.diagonal (fun n ↦ star ((x n)⁻¹)) := by
      ext i j
      by_cases hij : i = j
      · subst hij
        simp [D]
      · simp [D, hij, Ne.symm hij]
    rw [hDH, Matrix.diagonal_mul_diagonal]
    congr 1
    ext n
    rw [star_inv₀, ← mul_inv, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq,
      inv_pow, Complex.ofReal_inv, Complex.ofReal_pow]
  have hsmul1 : σzSq • (1 : Matrix (Fin N) (Fin N) ℂ) =
      (σzSq : ℂ) • (1 : Matrix (Fin N) (Fin N) ℂ) := by
    ext i j
    simp [Complex.real_smul]
  have hcov : lsEstimatorMatrix P_UL x * (σzSq • (1 : Matrix (Fin N) (Fin N) ℂ)) *
      (lsEstimatorMatrix P_UL x)ᴴ =
      ((σzSq / ((N : ℝ) ^ 2 * P_UL) : ℝ) : ℂ) •
        ((dftMatrix N)ᴴ * Matrix.diagonal (fun n ↦ ((‖x n‖⁻¹ ^ 2 : ℝ) : ℂ)) *
          dftMatrix N) := by
    have hL : lsEstimatorMatrix P_UL x = c • ((dftMatrix N)ᴴ * D) := rfl
    have hLH : (lsEstimatorMatrix P_UL x)ᴴ = c • (Dᴴ * dftMatrix N) := by
      rw [hL, Matrix.conjTranspose_smul, hc_star, Matrix.conjTranspose_mul,
        Matrix.conjTranspose_conjTranspose]
    nth_rw 1 [hL]
    rw [hLH, hsmul1]
    simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_one, smul_smul]
    rw [← mul_assoc, hc_mul]
    congr 1
    simp only [Matrix.mul_assoc, ← Matrix.mul_assoc D Dᴴ, hD_mul]
  have hdiag_entry :
      (((dftMatrix N)ᴴ * Matrix.diagonal (fun n ↦ ((‖x n‖⁻¹ ^ 2 : ℝ) : ℂ)) *
        dftMatrix N) k k) = ∑ n : Fin N, ((‖x n‖⁻¹ ^ 2 : ℝ) : ℂ) := by
    rw [Matrix.mul_apply]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    rw [Matrix.mul_diagonal, Matrix.conjTranspose_apply]
    have hunit : star (dftMatrix N n k) * dftMatrix N n k = 1 := by
      simp [Complex.conj_mul', norm_dftMatrix]
    calc
      star (dftMatrix N n k) * ((‖x n‖⁻¹ ^ 2 : ℝ) : ℂ) * dftMatrix N n k
        = (star (dftMatrix N n k) * dftMatrix N n k) * ((‖x n‖⁻¹ ^ 2 : ℝ) : ℂ) := by ring
      _ = ((‖x n‖⁻¹ ^ 2 : ℝ) : ℂ) := by rw [hunit, one_mul]
  rw [hcov, Matrix.smul_apply, hdiag_entry, smul_eq_mul, ← Complex.ofReal_sum,
    ← Complex.ofReal_mul, Complex.ofReal_re]

private lemma integrable_and_integral_norm_sq_lsChannelEstimate_eval
    {N : ℕ} {P_UL σzSq : ℝ} (hP : 0 < P_UL) (hσ : 0 ≤ σzSq)
    (x : Fin N → ℂ) (k : Fin N) :
    Integrable (fun z ↦ ‖lsChannelEstimate P_UL x z k‖ ^ 2)
        (TauCeti.Probability.properComplexGaussianMeasure 0 (σzSq • 1)) ∧
      ∫ z, ‖lsChannelEstimate P_UL x z k‖ ^ 2
          ∂TauCeti.Probability.properComplexGaussianMeasure 0 (σzSq • 1) =
        σzSq / ((N : ℝ) ^ 2 * P_UL) * ∑ n : Fin N, ‖x n‖⁻¹ ^ 2 := by
  let μ := TauCeti.Probability.properComplexGaussianMeasure (0 : Fin N → ℂ)
    (σzSq • (1 : Matrix (Fin N) (Fin N) ℂ))
  let L := lsEstimatorMatrix P_UL x
  let C_err := L * (σzSq • (1 : Matrix (Fin N) (Fin N) ℂ)) * Lᴴ
  have hC : (σzSq • (1 : Matrix (Fin N) (Fin N) ℂ)).PosSemidef := posSemidef_smul_one N hσ
  have hC_err : C_err.PosSemidef := hC.mul_mul_conjTranspose_same L
  have hmap : μ.map (lsChannelEstimate P_UL x) =
      TauCeti.Probability.properComplexGaussianMeasure 0 C_err := by
    have h1 := TauCeti.Probability.map_affine_properComplexGaussianMeasure
      (0 : Fin N → ℂ) hC L 0
    have hfn : (fun z ↦ L.mulVec z + 0) = lsChannelEstimate P_UL x := by
      funext z
      rw [add_zero, lsChannelEstimate_eq_mulVec]
    rw [hfn, Matrix.mulVec_zero, add_zero] at h1
    exact h1
  have haemeas : AEMeasurable (lsChannelEstimate P_UL x) μ := by
    have hclm : lsChannelEstimate P_UL x = mulVecRealCLM L := by
      ext z j
      rw [lsChannelEstimate_eq_mulVec]
      rfl
    rw [hclm]
    exact (mulVecRealCLM L).continuous.aemeasurable
  have hint_map : Integrable (fun w : Fin N → ℂ ↦ ‖w k‖ ^ 2)
      (μ.map (lsChannelEstimate P_UL x)) := by
    rw [hmap]
    simpa only [Pi.zero_apply, sub_zero] using
      TauCeti.Probability.integrable_norm_sq_sub_eval_properComplexGaussianMeasure
        (0 : Fin N → ℂ) C_err k
  have hint : Integrable (fun z ↦ ‖lsChannelEstimate P_UL x z k‖ ^ 2) μ :=
    (integrable_map_measure hint_map.aestronglyMeasurable haemeas).mp hint_map
  refine ⟨hint, ?_⟩
  have hint_eq := integral_map haemeas hint_map.aestronglyMeasurable
  rw [hmap] at hint_eq
  have hmom := TauCeti.Probability.integral_norm_sq_sub_eval_properComplexGaussianMeasure
    (0 : Fin N → ℂ) hC_err k
  simp only [Pi.zero_apply, sub_zero] at hmom
  rw [← hint_eq, hmom]
  exact lsErrorCov_diag_re hP x σzSq k

/-- Closed-form MSE of the unconstrained LS composite channel estimator under
$\mathbf{z} \sim \mathcal{CN}(\mathbf{0}, \sigma_z^2 \mathbf{I}_N)$:
$\mathbb{E}[\|\tilde{\mathbf{h}} - \mathbf{h}\|^2] =
\frac{\sigma_z^2}{N P_{\mathrm{UL}}} \sum_{n=0}^{N-1} |x_n|^{-2}$. -/
theorem mse_lsChannelEstimate_eq {N : ℕ} {P_UL σzSq : ℝ} (hP : 0 < P_UL) (hσ : 0 ≤ σzSq)
    (x : Fin N → ℂ) :
    ∫ z, (∑ k : Fin N, ‖lsChannelEstimate P_UL x z k‖ ^ 2)
        ∂TauCeti.Probability.properComplexGaussianMeasure 0 (σzSq • 1) =
      σzSq / ((N : ℝ) * P_UL) * ∑ n : Fin N, ‖x n‖⁻¹ ^ 2 := by
  have hcoord := fun k : Fin N ↦
    integrable_and_integral_norm_sq_lsChannelEstimate_eval hP hσ x k
  rw [integral_finsetSum Finset.univ fun k _ ↦ (hcoord k).1]
  simp_rw [fun k ↦ (hcoord k).2, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul]
  by_cases hN : N = 0
  · subst hN
    simp
  · have hNr : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN
    field_simp

/-- Closed-form MSE of the order-truncated LS composite channel estimator retaining $L_r \le N$
taps under $\mathbf{z} \sim \mathcal{CN}(\mathbf{0}, \sigma_z^2 \mathbf{I}_N)$:
$\mathbb{E}[\|\hat{\mathbf{h}} - \mathbf{h}\|^2] =
\frac{L_r \sigma_z^2}{N^2 P_{\mathrm{UL}}} \sum_{n=0}^{N-1} |x_n|^{-2}$. -/
theorem mse_truncatedChannelEstimate_eq (L_r N : ℕ) (hLr : L_r ≤ N)
    {P_UL σzSq : ℝ} (hP : 0 < P_UL) (hσ : 0 ≤ σzSq) (x : Fin N → ℂ) :
    ∫ z, (∑ k : Fin N, ‖truncatedChannelEstimate L_r N hLr (lsChannelEstimate P_UL x z) k‖ ^ 2)
        ∂TauCeti.Probability.properComplexGaussianMeasure 0 (σzSq • 1) =
      (L_r : ℝ) * σzSq / ((N : ℝ) ^ 2 * P_UL) * ∑ n : Fin N, ‖x n‖⁻¹ ^ 2 := by
  let μ := TauCeti.Probability.properComplexGaussianMeasure (0 : Fin N → ℂ)
    (σzSq • (1 : Matrix (Fin N) (Fin N) ℂ))
  have hcoord := fun k : Fin N ↦
    integrable_and_integral_norm_sq_lsChannelEstimate_eval hP hσ x k
  have hint_trunc : ∀ k : Fin N,
      Integrable (fun z ↦ ‖truncatedChannelEstimate L_r N hLr (lsChannelEstimate P_UL x z) k‖ ^ 2)
        μ := by
    intro k
    by_cases hk : (k : ℕ) < L_r
    · simpa [hk] using (hcoord k).1
    · have heq : (fun z ↦
          ‖truncatedChannelEstimate L_r N hLr (lsChannelEstimate P_UL x z) k‖ ^ 2) =
          fun _ ↦ (0 : ℝ) := by
        funext z
        simp [hk]
      rw [heq]
      exact integrable_zero (Fin N → ℂ) ℝ μ
  rw [integral_finsetSum Finset.univ fun k _ ↦ hint_trunc k]
  have hval : ∀ k : Fin N,
      (∫ z, ‖truncatedChannelEstimate L_r N hLr (lsChannelEstimate P_UL x z) k‖ ^ 2 ∂μ) =
        if (k : ℕ) < L_r then σzSq / ((N : ℝ) ^ 2 * P_UL) * ∑ n : Fin N, ‖x n‖⁻¹ ^ 2 else 0 := by
    intro k
    by_cases hk : (k : ℕ) < L_r
    · simp only [hk, ↓reduceIte, truncatedChannelEstimate_apply]
      exact (hcoord k).2
    · simp [hk]
  simp_rw [hval]
  let s : Finset (Fin N) := Finset.univ.filter (fun k : Fin N ↦ (k : ℕ) < L_r)
  rw [← Finset.sum_filter]
  have hcard : s.card = L_r := by
    have himg : s = Finset.univ.map (Fin.castLEEmb hLr) := by
      ext k
      simp only [s, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
        Fin.castLEEmb_apply, Fin.ext_iff]
      exact ⟨fun hk ↦ ⟨⟨k, hk⟩, rfl⟩, fun ⟨j, hj⟩ ↦ hj ▸ j.isLt⟩
    rw [himg, Finset.card_map, Finset.card_univ, Fintype.card_fin]
  rw [Finset.sum_const, hcard, nsmul_eq_mul]
  ring

/-- Cauchy–Schwarz MSE lower bound over unit-energy pilots: for any normalized pilot
$\mathbf{x}$ with $x_n \ne 0$ for all $n$, the MSE of the $L_r$-tap truncated LS estimator is at
least $\frac{L_r \sigma_z^2}{P_{\mathrm{UL}}}$. -/
theorem mse_truncatedChannelEstimate_ge_of_isNormalizedPilot (L_r N : ℕ) [NeZero N]
    (hLr : L_r ≤ N) {P_UL σzSq : ℝ} (hP : 0 < P_UL) (hσ : 0 ≤ σzSq)
    {x : Fin N → ℂ} (hx_norm : IsNormalizedPilot x) (hx_ne : ∀ n, x n ≠ 0) :
    (L_r : ℝ) * σzSq / P_UL ≤
      ∫ z, (∑ k : Fin N,
        ‖truncatedChannelEstimate L_r N hLr (lsChannelEstimate P_UL x z) k‖ ^ 2)
        ∂TauCeti.Probability.properComplexGaussianMeasure 0 (σzSq • 1) := by
  rw [mse_truncatedChannelEstimate_eq L_r N hLr hP hσ x]
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin N))
    (fun n ↦ ‖x n‖) (fun n ↦ ‖x n‖⁻¹)
  have hprod : (∑ n : Fin N, ‖x n‖ * ‖x n‖⁻¹) = (N : ℝ) := by
    have h1 : ∀ n : Fin N, ‖x n‖ * ‖x n‖⁻¹ = 1 :=
      fun n ↦ mul_inv_cancel₀ (norm_ne_zero_iff.mpr (hx_ne n))
    simp [h1]
  rw [hprod, (isNormalizedPilot_iff x).mp hx_norm, one_mul] at hcs
  have hcoeff : 0 ≤ (L_r : ℝ) * σzSq / ((N : ℝ) ^ 2 * P_UL) := by positivity
  have hmul := mul_le_mul_of_nonneg_left hcs hcoeff
  have hNr : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  have hsimp : (L_r : ℝ) * σzSq / ((N : ℝ) ^ 2 * P_UL) * (N : ℝ) ^ 2 =
      (L_r : ℝ) * σzSq / P_UL := by
    field_simp
  exact hsimp ▸ hmul

/-- Exact MSE optimality of the normalized DFT pilot sequence `dftPilot n₀`:
$\mathbb{E}[\|\hat{\mathbf{h}} - \mathbf{h}\|^2] = \frac{L_r \sigma_z^2}{P_{\mathrm{UL}}}$. -/
theorem mse_truncatedChannelEstimate_dftPilot_eq (L_r N : ℕ)
    (hLr : L_r ≤ N) {P_UL σzSq : ℝ} (hP : 0 < P_UL) (hσ : 0 ≤ σzSq) (n₀ : Fin N) :
    ∫ z, (∑ k : Fin N,
      ‖truncatedChannelEstimate L_r N hLr
        (lsChannelEstimate P_UL (dftPilot n₀) z) k‖ ^ 2)
      ∂TauCeti.Probability.properComplexGaussianMeasure 0 (σzSq • 1) =
      (L_r : ℝ) * σzSq / P_UL := by
  rw [mse_truncatedChannelEstimate_eq L_r N hLr hP hσ (dftPilot n₀)]
  have hterm : ∀ n : Fin N, ‖dftPilot n₀ n‖⁻¹ ^ 2 = (N : ℝ) := by
    intro n
    rw [norm_dftPilot, inv_inv, Real.sq_sqrt (Nat.cast_nonneg N)]
  simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hNr : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr n₀.pos.ne'
  field_simp

end StochasticErrorAndMSE

end Papers.arxiv_2110_12799

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mattia Zorzi, "Optimal Transport between
   Gaussian random fields", arXiv:2104.13707, https://arxiv.org/abs/2104.13707. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.SchurLoewner
public import PaperLib.Analysis.Matrix.UnitaryPolar
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import TauCeti.Analysis.Matrix.Sqrt

/-!
# Definitions and Spectral Carriers for Optimal Transport between Gaussian Random Fields

This module defines the matrix, continuous-torus, and discrete-torus carriers and operators
used in the formalization of `arXiv:2104.13707` (*Optimal Transport between Gaussian random
fields* by Mattia Zorzi).

## Main declarations

* `Papers.arxiv_2104_13707.matrixNormSq` and `Papers.arxiv_2104_13707.matrixNorm`:
  the Frobenius trace norm $\|A\| = \sqrt{\mathrm{tr}(A^* A)}$.
* `Papers.arxiv_2104_13707.matrixWeightedNormSq` and
  `Papers.arxiv_2104_13707.matrixWeightedNorm`:
  the weighted matrix norm $\|A\|_W = \sqrt{\mathrm{tr}(A^* W A)}$ for $W = W^* > 0$.
* `Papers.arxiv_2104_13707.IsAdmissibleCrossPSD`:
  the block positive-semidefiniteness constraint
  $\begin{bmatrix} \Phi_x & \Phi_{xy} \\ \Phi_{xy}^* & \Phi_y \end{bmatrix} \ge 0$.
* `Papers.arxiv_2104_13707.matrixOtpCost` and
  `Papers.arxiv_2104_13707.matrixWeightedOtpCost`:
  pointwise spectral transport cost $\mathrm{tr}(\Phi_x + \Phi_y - \Phi_{xy} - \Phi_{xy}^*)$ and
  its $\Omega$-weighted counterpart
  $\mathrm{tr}(\Omega(\Phi_x + \Phi_y - \Phi_{xy} - \Phi_{xy}^*))$.
* `Papers.arxiv_2104_13707.matrixHellingerIntegrand` and
  `Papers.arxiv_2104_13707.matrixWeightedHellingerIntegrand`:
  the pointwise Hellinger matrix $\Phi_x + \Phi_y - 2(\Phi_y^{1/2}\Phi_x\Phi_y^{1/2})^{1/2}$ and
  weighted Hellinger matrix
  $\Omega\Phi_x + \Omega\Phi_y - 2(\Phi_y^{1/2}\Omega\Phi_x\Omega\Phi_y^{1/2})^{1/2}$.
* `Papers.arxiv_2104_13707.TorusBox`, `Papers.arxiv_2104_13707.torusIntegral`, and
  `Papers.arxiv_2104_13707.IsBoundedCoercivePSD`:
  the multidimensional frequency domain $\mathbb{T}^d = [0, 2\pi]^d$, normalized Haar integral
  $\mathrm{d}\mu(\vartheta) = (2\pi)^{-d}\prod_{k=1}^d \mathrm{d}\vartheta_k$, and the cone
  $\mathcal{S}_m^+(\mathbb{T}^d)$ of bounded coercive power spectral densities.
* `Papers.arxiv_2104_13707.PeriodicGrid`, `Papers.arxiv_2104_13707.gridVolume`,
  `Papers.arxiv_2104_13707.dftChar`, `Papers.arxiv_2104_13707.periodicPSD`, and
  `Papers.arxiv_2104_13707.circularConv`:
  the periodic index grid $\mathbb{Z}_{\mathbf{N}}^d$, grid cardinality
  $|\mathbf{N}| = \prod_{l=1}^d N_l$, multidimensional discrete Fourier transform, and circular
  discrete convolution.

* `Papers.arxiv_2104_13707.filterWeightMatrix` and
  `Papers.arxiv_2104_13707.spectralFactorDensity`:
  the filter weight $\Omega = H^* H$ (repaired from $H H^*$ in `optMEDF.tex:226, 286`; see
  `README.md#formalization-notes`) and spectral factor density $\Phi = W W^*$.

## Source correspondence

* Notation section (`optMEDF.tex:181`): matrix norms $\|A\|$ and $\|A\|_W$, frequency cube
  $\mathbb{T}^d = [0, 2\pi]^d$, and discrete convolution $\star$.
* Section I (``, `optMEDF.tex:184-237`): Equations (1)–(10), ``,
  ``, ``, ``, and $\mathcal{S}_m^+(\mathbb{T}^d)$.
* Section II (``, `optMEDF.tex:238-292`): Equations (12)–(16), ``,
  ``, ``, ``, and circular
  convolution $\ast$.

## Formalization Notes

See `README.md#formalization-notes` for the matrix-order discrepancy $\Omega = H H^*$ versus
$\Omega = H^* H$ in `optMEDF.tex:226, 286`.
-/

public section

noncomputable section

namespace Papers.arxiv_2104_13707

open MeasureTheory Matrix
open scoped ComplexOrder MatrixOrder

/-! ### 1. Matrix Square Root and Inverse Square Root API -/

section MatrixSqrtBasic

variable {𝕜 m : Type*} [RCLike 𝕜] [Fintype m]

attribute [local instance] Classical.decEq

/-- The continuous-functional-calculus square root `CFC.sqrt A` of any matrix `A` is positive
semidefinite. -/
theorem posSemidef_cfc_sqrt (A : Matrix m m 𝕜) : (CFC.sqrt A).PosSemidef :=
  Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg A)

/-- The continuous-functional-calculus square root `CFC.sqrt A` of any matrix `A` is Hermitian. -/
theorem isHermitian_cfc_sqrt (A : Matrix m m 𝕜) : (CFC.sqrt A).IsHermitian :=
  (posSemidef_cfc_sqrt A).isHermitian

/-- Conjugate transpose of `CFC.sqrt A` equals `CFC.sqrt A`. -/
theorem conjTranspose_cfc_sqrt (A : Matrix m m 𝕜) : (CFC.sqrt A)ᴴ = CFC.sqrt A :=
  (isHermitian_cfc_sqrt A).eq

/-- For a positive-semidefinite matrix `A`, `CFC.sqrt A * CFC.sqrt A = A`. -/
theorem cfc_sqrt_mul_self_of_posSemidef {A : Matrix m m 𝕜} (hA : A.PosSemidef) :
    CFC.sqrt A * CFC.sqrt A = A :=
  CFC.sqrt_mul_sqrt_self A hA.nonneg

/-- For a positive-definite matrix `A`, `CFC.sqrt A * CFC.sqrt A = A`. -/
theorem cfc_sqrt_mul_self_of_posDef {A : Matrix m m 𝕜} (hA : A.PosDef) :
    CFC.sqrt A * CFC.sqrt A = A :=
  cfc_sqrt_mul_self_of_posSemidef hA.posSemidef

/-- For a positive-definite matrix `A`, its square root `CFC.sqrt A` is positive definite. -/
theorem posDef_cfc_sqrt_of_posDef {A : Matrix m m 𝕜} (hA : A.PosDef) :
    (CFC.sqrt A).PosDef :=
  (posSemidef_cfc_sqrt A).posDef_iff_isUnit.mpr (hA.isStrictlyPositive.isUnit_cfcSqrt A)

end MatrixSqrtBasic

section MatrixSqrt

variable {𝕜 m : Type*} [RCLike 𝕜] [Fintype m] [DecidableEq m]

/-- For a positive-definite matrix `A`, its square root `CFC.sqrt A` is invertible (`IsUnit`). -/
theorem isUnit_cfc_sqrt_of_posDef {A : Matrix m m 𝕜} (hA : A.PosDef) :
    IsUnit (CFC.sqrt A) :=
  hA.isStrictlyPositive.isUnit_cfcSqrt A

/-- For a positive-definite matrix `A`, the inverse square root `(CFC.sqrt A)⁻¹` is positive
definite. -/
theorem posDef_inv_cfc_sqrt_of_posDef {A : Matrix m m 𝕜} (hA : A.PosDef) :
    (CFC.sqrt A)⁻¹.PosDef :=
  (posDef_cfc_sqrt_of_posDef hA).inv

/-- For a positive-definite matrix `A`, the inverse square root `(CFC.sqrt A)⁻¹` is Hermitian. -/
theorem isHermitian_inv_cfc_sqrt_of_posDef {A : Matrix m m 𝕜} (hA : A.PosDef) :
    (CFC.sqrt A)⁻¹.IsHermitian :=
  (posDef_inv_cfc_sqrt_of_posDef hA).isHermitian

/-- For a positive-definite matrix `A`, `((CFC.sqrt A)⁻¹)ᴴ = (CFC.sqrt A)⁻¹`. -/
theorem conjTranspose_inv_cfc_sqrt_of_posDef {A : Matrix m m 𝕜} (hA : A.PosDef) :
    ((CFC.sqrt A)⁻¹)ᴴ = (CFC.sqrt A)⁻¹ :=
  (isHermitian_inv_cfc_sqrt_of_posDef hA).eq

/-- Right-inverse property `CFC.sqrt A * (CFC.sqrt A)⁻¹ = 1` for positive-definite `A`. -/
theorem cfc_sqrt_mul_inv_of_posDef {A : Matrix m m 𝕜} (hA : A.PosDef) :
    CFC.sqrt A * (CFC.sqrt A)⁻¹ = 1 :=
  Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp (isUnit_cfc_sqrt_of_posDef hA))

/-- Left-inverse property `(CFC.sqrt A)⁻¹ * CFC.sqrt A = 1` for positive-definite `A`. -/
theorem inv_mul_cfc_sqrt_of_posDef {A : Matrix m m 𝕜} (hA : A.PosDef) :
    (CFC.sqrt A)⁻¹ * CFC.sqrt A = 1 :=
  Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp (isUnit_cfc_sqrt_of_posDef hA))

/-- The square of the inverse square root `(CFC.sqrt A)⁻¹ * (CFC.sqrt A)⁻¹` is `A⁻¹` for
positive-definite `A`. -/
theorem inv_cfc_sqrt_mul_self_of_posDef {A : Matrix m m 𝕜} (hA : A.PosDef) :
    (CFC.sqrt A)⁻¹ * (CFC.sqrt A)⁻¹ = A⁻¹ := by
  rw [← Matrix.mul_inv_rev, cfc_sqrt_mul_self_of_posDef hA]

/-- Cancellation identity `(CFC.sqrt A)⁻¹ * A * (CFC.sqrt A)⁻¹ = 1` for positive-definite `A`. -/
theorem inv_cfc_sqrt_mul_mul_inv_cfc_sqrt_of_posDef {A : Matrix m m 𝕜} (hA : A.PosDef) :
    (CFC.sqrt A)⁻¹ * A * (CFC.sqrt A)⁻¹ = 1 := by
  calc
    (CFC.sqrt A)⁻¹ * A * (CFC.sqrt A)⁻¹
      = (CFC.sqrt A)⁻¹ * (CFC.sqrt A * CFC.sqrt A) * (CFC.sqrt A)⁻¹ := by
        rw [cfc_sqrt_mul_self_of_posDef hA]
    _ = ((CFC.sqrt A)⁻¹ * CFC.sqrt A) * (CFC.sqrt A * (CFC.sqrt A)⁻¹) := by
        simp only [Matrix.mul_assoc]
    _ = 1 := by
        rw [inv_mul_cfc_sqrt_of_posDef hA, cfc_sqrt_mul_inv_of_posDef hA, Matrix.mul_one]

/-- Cancellation identity `CFC.sqrt A * A⁻¹ * CFC.sqrt A = 1` for positive-definite `A`. -/
theorem cfc_sqrt_mul_inv_mul_cfc_sqrt_of_posDef {A : Matrix m m 𝕜} (hA : A.PosDef) :
    CFC.sqrt A * A⁻¹ * CFC.sqrt A = 1 := by
  rw [← inv_cfc_sqrt_mul_self_of_posDef hA, ← Matrix.mul_assoc,
    cfc_sqrt_mul_inv_of_posDef hA, Matrix.one_mul, inv_mul_cfc_sqrt_of_posDef hA]

end MatrixSqrt

/-! ### 2. Frobenius and Weighted Matrix Norms (`optMEDF.tex:181`) -/

section MatrixNorms

variable {𝕜 m : Type*} [RCLike 𝕜] [Fintype m]

/-- Squared Euclidean (Frobenius) matrix norm $\|A\|^2 = \mathrm{Re}\,\mathrm{tr}(A^* A)$. -/
def matrixNormSq (A : Matrix m m 𝕜) : ℝ :=
  RCLike.re (Aᴴ * A).trace

/-- Definitional expansion of `matrixNormSq`. -/
theorem matrixNormSq_def (A : Matrix m m 𝕜) :
    matrixNormSq A = RCLike.re (Aᴴ * A).trace := by rfl

/-- Euclidean (Frobenius) matrix norm $\|A\| = \sqrt{\mathrm{tr}(A^* A)}$. -/
def matrixNorm (A : Matrix m m 𝕜) : ℝ :=
  Real.sqrt (matrixNormSq A)

/-- Definitional expansion of `matrixNorm`. -/
theorem matrixNorm_def (A : Matrix m m 𝕜) :
    matrixNorm A = Real.sqrt (matrixNormSq A) := by rfl

/-- Squared $W$-weighted Euclidean matrix norm $\|A\|_W^2 = \mathrm{Re}\,\mathrm{tr}(A^* W A)$. -/
def matrixWeightedNormSq (W A : Matrix m m 𝕜) : ℝ :=
  RCLike.re (Aᴴ * W * A).trace

/-- Definitional expansion of `matrixWeightedNormSq`. -/
theorem matrixWeightedNormSq_def (W A : Matrix m m 𝕜) :
    matrixWeightedNormSq W A = RCLike.re (Aᴴ * W * A).trace := by rfl

/-- $W$-weighted Euclidean matrix norm $\|A\|_W = \sqrt{\mathrm{tr}(A^* W A)}$. -/
def matrixWeightedNorm (W A : Matrix m m 𝕜) : ℝ :=
  Real.sqrt (matrixWeightedNormSq W A)

/-- Definitional expansion of `matrixWeightedNorm`. -/
theorem matrixWeightedNorm_def (W A : Matrix m m 𝕜) :
    matrixWeightedNorm W A = Real.sqrt (matrixWeightedNormSq W A) := by rfl

/-- The squared norm of the zero matrix is zero. -/
@[simp, grind =]
theorem matrixNormSq_zero : matrixNormSq (0 : Matrix m m 𝕜) = 0 := by
  simp [matrixNormSq_def]

/-- The norm of the zero matrix is zero. -/
@[simp, grind =]
theorem matrixNorm_zero : matrixNorm (0 : Matrix m m 𝕜) = 0 := by
  simp [matrixNorm_def]

/-- The weighted squared norm of the zero matrix is zero. -/
@[simp, grind =]
theorem matrixWeightedNormSq_zero (W : Matrix m m 𝕜) :
    matrixWeightedNormSq W (0 : Matrix m m 𝕜) = 0 := by
  simp [matrixWeightedNormSq_def]

/-- The weighted norm of the zero matrix is zero. -/
@[simp, grind =]
theorem matrixWeightedNorm_zero (W : Matrix m m 𝕜) :
    matrixWeightedNorm W (0 : Matrix m m 𝕜) = 0 := by
  simp [matrixWeightedNorm_def]

/-- With weight `W = 1`, `matrixWeightedNormSq 1 A` coincides with `matrixNormSq A`. -/
@[simp, grind =]
theorem matrixWeightedNormSq_one [DecidableEq m] (A : Matrix m m 𝕜) :
    matrixWeightedNormSq (1 : Matrix m m 𝕜) A = matrixNormSq A := by
  simp [matrixWeightedNormSq_def, matrixNormSq_def]

/-- With weight `W = 1`, `matrixWeightedNorm 1 A` coincides with `matrixNorm A`. -/
@[simp, grind =]
theorem matrixWeightedNorm_one [DecidableEq m] (A : Matrix m m 𝕜) :
    matrixWeightedNorm (1 : Matrix m m 𝕜) A = matrixNorm A := by
  simp [matrixWeightedNorm_def, matrixNorm_def]

/-- By trace cyclicity, `matrixWeightedNormSq W A = RCLike.re (W * (A * Aᴴ)).trace`. -/
theorem matrixWeightedNormSq_eq_trace_mul_conjTranspose (W A : Matrix m m 𝕜) :
    matrixWeightedNormSq W A = RCLike.re (W * (A * Aᴴ)).trace := by
  rw [matrixWeightedNormSq_def, Matrix.mul_assoc, Matrix.trace_mul_comm, Matrix.mul_assoc]

/-- For positive-semidefinite `W`, `matrixWeightedNormSq W A` is nonnegative. -/
theorem matrixWeightedNormSq_nonneg {W : Matrix m m 𝕜} (hW : W.PosSemidef) (A : Matrix m m 𝕜) :
    0 ≤ matrixWeightedNormSq W A := by
  rw [matrixWeightedNormSq_def]
  exact (RCLike.nonneg_iff.mp (hW.conjTranspose_mul_mul_same A).trace_nonneg).1

/-- `matrixWeightedNorm W A` is always nonnegative. -/
theorem matrixWeightedNorm_nonneg (W A : Matrix m m 𝕜) :
    0 ≤ matrixWeightedNorm W A :=
  Real.sqrt_nonneg _

/-- For positive-semidefinite `W`, `(matrixWeightedNorm W A) ^ 2 = matrixWeightedNormSq W A`. -/
theorem matrixWeightedNorm_sq {W : Matrix m m 𝕜} (hW : W.PosSemidef) (A : Matrix m m 𝕜) :
    matrixWeightedNorm W A ^ 2 = matrixWeightedNormSq W A :=
  Real.sq_sqrt (matrixWeightedNormSq_nonneg hW A)

/-- Real scalar homogeneity of `matrixWeightedNormSq`. -/
theorem matrixWeightedNormSq_smul (W : Matrix m m 𝕜) (c : ℝ) (A : Matrix m m 𝕜) :
    matrixWeightedNormSq W (c • A) = c ^ 2 * matrixWeightedNormSq W A := by
  rw [matrixWeightedNormSq_def, Matrix.conjTranspose_smul, star_trivial,
    Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
    Matrix.trace_smul, RCLike.smul_re, sq, matrixWeightedNormSq_def]

/-- Real scalar homogeneity of `matrixWeightedNorm`. -/
theorem matrixWeightedNorm_smul (W : Matrix m m 𝕜) (c : ℝ) (A : Matrix m m 𝕜) :
    matrixWeightedNorm W (c • A) = |c| * matrixWeightedNorm W A := by
  rw [matrixWeightedNorm_def, matrixWeightedNormSq_smul,
    Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq_eq_abs, ← matrixWeightedNorm_def]

end MatrixNorms

/-! ### 3. Pointwise Spectral Transport Objective and Hellinger Integrands -/

section PointwiseSpectralOTP

variable {𝕜 m : Type*} [RCLike 𝕜]

/-- Admissibility of a cross-power-spectral-density matrix `Φxy` with respect to marginal
spectral density matrices `Φx` and `Φy`: the partitioned block matrix
$\begin{bmatrix} \Phi_x & \Phi_{xy} \\ \Phi_{xy}^* & \Phi_y \end{bmatrix}$ is positive
semidefinite. -/
def IsAdmissibleCrossPSD (Φx Φy Φxy : Matrix m m 𝕜) : Prop :=
  (Matrix.fromBlocks Φx Φxy Φxyᴴ Φy).PosSemidef

/-- Definitional expansion of `IsAdmissibleCrossPSD`. -/
theorem isAdmissibleCrossPSD_def (Φx Φy Φxy : Matrix m m 𝕜) :
    IsAdmissibleCrossPSD Φx Φy Φxy = (Matrix.fromBlocks Φx Φxy Φxyᴴ Φy).PosSemidef := by rfl

/-- Characterization of `IsAdmissibleCrossPSD` as block positive-semidefiniteness. -/
@[simp, grind =]
theorem isAdmissibleCrossPSD_iff (Φx Φy Φxy : Matrix m m 𝕜) :
    IsAdmissibleCrossPSD Φx Φy Φxy ↔ (Matrix.fromBlocks Φx Φxy Φxyᴴ Φy).PosSemidef := Iff.rfl

/-- Zero cross-spectral density `Φxy = 0` is admissible whenever `Φx` and `Φy` are positive
semidefinite. -/
theorem isAdmissibleCrossPSD_zero [Finite m] {Φx Φy : Matrix m m 𝕜}
    (hΦx : Φx.PosSemidef) (hΦy : Φy.PosSemidef) :
    IsAdmissibleCrossPSD Φx Φy 0 := by
  cases nonempty_fintype m
  rw [isAdmissibleCrossPSD_iff, Matrix.conjTranspose_zero]
  have hHerm : (Matrix.fromBlocks Φx 0 0 Φy).IsHermitian :=
    Matrix.IsHermitian.fromBlocks hΦx.isHermitian Matrix.conjTranspose_zero hΦy.isHermitian
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hHerm fun z ↦ ?_
  rw [← Sum.elim_comp_inl_inr z, Matrix.star_sumElim_dotProduct_fromBlocks_mulVec]
  simp only [Matrix.zero_mulVec, dotProduct_zero, add_zero]
  exact add_nonneg (hΦx.dotProduct_mulVec_nonneg _) (hΦy.dotProduct_mulVec_nonneg _)

variable [Fintype m]

/-- Schur-complement characterization of `IsAdmissibleCrossPSD`: when `Φy` is positive definite,
$\begin{bmatrix} \Phi_x & \Phi_{xy} \\ \Phi_{xy}^* & \Phi_y \end{bmatrix} \ge 0$ if and only if
$\Phi_x - \Phi_{xy} \Phi_y^{-1} \Phi_{xy}^* \ge 0$. -/
theorem isAdmissibleCrossPSD_iff_schur [DecidableEq m] (Φx : Matrix m m 𝕜)
    {Φy : Matrix m m 𝕜} (hΦy : Φy.PosDef) (Φxy : Matrix m m 𝕜) :
    IsAdmissibleCrossPSD Φx Φy Φxy ↔ (Φx - Φxy * Φy⁻¹ * Φxyᴴ).PosSemidef := by
  rw [isAdmissibleCrossPSD_iff, Matrix.fromBlocks_posSemidef_iff_posDef_schurComplement _ _ hΦy,
    Matrix.schurComplement_def]

/-- Pointwise unweighted optimal transport objective
$\mathrm{Re}\,\mathrm{tr}(\Phi_x + \Phi_y - \Phi_{xy} - \Phi_{xy}^*)$. -/
def matrixOtpCost (Φx Φy Φxy : Matrix m m 𝕜) : ℝ :=
  RCLike.re (Φx + Φy - Φxy - Φxyᴴ).trace

/-- Definitional expansion of `matrixOtpCost`. -/
theorem matrixOtpCost_def (Φx Φy Φxy : Matrix m m 𝕜) :
    matrixOtpCost Φx Φy Φxy = RCLike.re (Φx + Φy - Φxy - Φxyᴴ).trace := by rfl

/-- Pointwise $\Omega$-weighted optimal transport objective
$\mathrm{Re}\,\mathrm{tr}(\Omega(\Phi_x + \Phi_y - \Phi_{xy} - \Phi_{xy}^*))$. -/
def matrixWeightedOtpCost (Ω Φx Φy Φxy : Matrix m m 𝕜) : ℝ :=
  RCLike.re (Ω * (Φx + Φy - Φxy - Φxyᴴ)).trace

/-- Definitional expansion of `matrixWeightedOtpCost`. -/
theorem matrixWeightedOtpCost_def (Ω Φx Φy Φxy : Matrix m m 𝕜) :
    matrixWeightedOtpCost Ω Φx Φy Φxy = RCLike.re (Ω * (Φx + Φy - Φxy - Φxyᴴ)).trace := by rfl

/-- With weight `Ω = 1`, `matrixWeightedOtpCost 1 Φx Φy Φxy` reduces to
`matrixOtpCost Φx Φy Φxy`. -/
@[simp, grind =]
theorem matrixWeightedOtpCost_one [DecidableEq m] (Φx Φy Φxy : Matrix m m 𝕜) :
    matrixWeightedOtpCost 1 Φx Φy Φxy = matrixOtpCost Φx Φy Φxy := by
  simp [matrixWeightedOtpCost_def, matrixOtpCost_def]

/-- Pointwise Hellinger matrix integrand
$\Phi_x + \Phi_y - 2(\Phi_y^{1/2}\Phi_x\Phi_y^{1/2})^{1/2}$. -/
def matrixHellingerIntegrand [DecidableEq m] (Φx Φy : Matrix m m 𝕜) : Matrix m m 𝕜 :=
  Φx + Φy - (2 : 𝕜) • CFC.sqrt (CFC.sqrt Φy * Φx * CFC.sqrt Φy)

/-- Definitional expansion of `matrixHellingerIntegrand`. -/
theorem matrixHellingerIntegrand_def [DecidableEq m] (Φx Φy : Matrix m m 𝕜) :
    matrixHellingerIntegrand Φx Φy =
      Φx + Φy - (2 : 𝕜) • CFC.sqrt (CFC.sqrt Φy * Φx * CFC.sqrt Φy) := by rfl

/-- Pointwise $\Omega$-weighted Hellinger matrix integrand
$\Omega\Phi_x + \Omega\Phi_y - 2(\Phi_y^{1/2}\Omega\Phi_x\Omega\Phi_y^{1/2})^{1/2}$. -/
def matrixWeightedHellingerIntegrand [DecidableEq m] (Ω Φx Φy : Matrix m m 𝕜) : Matrix m m 𝕜 :=
  Ω * Φx + Ω * Φy - (2 : 𝕜) • CFC.sqrt (CFC.sqrt Φy * Ω * Φx * Ω * CFC.sqrt Φy)

/-- Definitional expansion of `matrixWeightedHellingerIntegrand`. -/
theorem matrixWeightedHellingerIntegrand_def [DecidableEq m] (Ω Φx Φy : Matrix m m 𝕜) :
    matrixWeightedHellingerIntegrand Ω Φx Φy =
      Ω * Φx + Ω * Φy - (2 : 𝕜) • CFC.sqrt (CFC.sqrt Φy * Ω * Φx * Ω * CFC.sqrt Φy) := by rfl

/-- With weight `Ω = 1`, `matrixWeightedHellingerIntegrand 1 Φx Φy` reduces to
`matrixHellingerIntegrand Φx Φy`. -/
@[simp, grind =]
theorem matrixWeightedHellingerIntegrand_one [DecidableEq m] (Φx Φy : Matrix m m 𝕜) :
    matrixWeightedHellingerIntegrand 1 Φx Φy = matrixHellingerIntegrand Φx Φy := by
  simp [matrixWeightedHellingerIntegrand_def, matrixHellingerIntegrand_def]

/-- Pointwise squared matrix Hellinger distance
$\mathrm{Re}\,\mathrm{tr}(\Phi_x + \Phi_y - 2(\Phi_y^{1/2}\Phi_x\Phi_y^{1/2})^{1/2})$. -/
def matrixHellingerDistSq [DecidableEq m] (Φx Φy : Matrix m m 𝕜) : ℝ :=
  RCLike.re (matrixHellingerIntegrand Φx Φy).trace

/-- Definitional expansion of `matrixHellingerDistSq`. -/
theorem matrixHellingerDistSq_def [DecidableEq m] (Φx Φy : Matrix m m 𝕜) :
    matrixHellingerDistSq Φx Φy = RCLike.re (matrixHellingerIntegrand Φx Φy).trace := by rfl

/-- Pointwise squared $\Omega$-weighted matrix Hellinger distance
$\mathrm{Re}\,\mathrm{tr}(\Omega\Phi_x + \Omega\Phi_y -
2(\Phi_y^{1/2}\Omega\Phi_x\Omega\Phi_y^{1/2})^{1/2})$. -/
def matrixWeightedHellingerDistSq [DecidableEq m] (Ω Φx Φy : Matrix m m 𝕜) : ℝ :=
  RCLike.re (matrixWeightedHellingerIntegrand Ω Φx Φy).trace

/-- Definitional expansion of `matrixWeightedHellingerDistSq`. -/
theorem matrixWeightedHellingerDistSq_def [DecidableEq m] (Ω Φx Φy : Matrix m m 𝕜) :
    matrixWeightedHellingerDistSq Ω Φx Φy =
      RCLike.re (matrixWeightedHellingerIntegrand Ω Φx Φy).trace := by rfl

/-- With weight `Ω = 1`, `matrixWeightedHellingerDistSq 1 Φx Φy` reduces to
`matrixHellingerDistSq Φx Φy`. -/
@[simp, grind =]
theorem matrixWeightedHellingerDistSq_one [DecidableEq m] (Φx Φy : Matrix m m 𝕜) :
    matrixWeightedHellingerDistSq 1 Φx Φy = matrixHellingerDistSq Φx Φy := by
  simp [matrixWeightedHellingerDistSq_def, matrixHellingerDistSq_def]

/-- True filter weight matrix $\Omega = H^* H$ associated with a left-acting transfer matrix $H$:
filtering a field with PSD $\Phi$ by $H$ produces PSD $H \Phi H^*$ whose trace is
$\mathrm{tr}(H \Phi H^*) = \mathrm{tr}((H^* H)\Phi)$.
(See `README.md#formalization-notes` regarding `optMEDF.tex:226, 286` writing $H H^*$.) -/
def filterWeightMatrix (H : Matrix m m 𝕜) : Matrix m m 𝕜 :=
  Hᴴ * H

/-- Definitional expansion of `filterWeightMatrix`. -/
theorem filterWeightMatrix_def (H : Matrix m m 𝕜) :
    filterWeightMatrix H = Hᴴ * H := by rfl

/-- `filterWeightMatrix H = Hᴴ * H` is always positive semidefinite. -/
theorem posSemidef_filterWeightMatrix (H : Matrix m m 𝕜) :
    (filterWeightMatrix H).PosSemidef :=
  Matrix.posSemidef_conjTranspose_mul_self H

/-- If `H` is invertible (`IsUnit`), then `filterWeightMatrix H = Hᴴ * H` is positive definite. -/
theorem posDef_filterWeightMatrix [DecidableEq m] {H : Matrix m m 𝕜} (hH : IsUnit H) :
    (filterWeightMatrix H).PosDef := by
  refine (posSemidef_filterWeightMatrix H).posDef_iff_isUnit.mpr ?_
  rw [filterWeightMatrix_def, Matrix.isUnit_iff_isUnit_det, Matrix.det_mul,
    Matrix.det_conjTranspose]
  have hdet : IsUnit H.det := (Matrix.isUnit_iff_isUnit_det H).mp hH
  exact hdet.star.mul hdet

/-- Power spectral density $\Phi = W W^*$ induced by a spectral factor matrix $W$
(e.g. Section IV, `optMEDF.tex:314`). -/
def spectralFactorDensity (W : Matrix m m 𝕜) : Matrix m m 𝕜 :=
  W * Wᴴ

/-- Definitional expansion of `spectralFactorDensity`. -/
theorem spectralFactorDensity_def (W : Matrix m m 𝕜) :
    spectralFactorDensity W = W * Wᴴ := by rfl

/-- `spectralFactorDensity W = W * Wᴴ` is always positive semidefinite. -/
theorem posSemidef_spectralFactorDensity (W : Matrix m m 𝕜) :
    (spectralFactorDensity W).PosSemidef :=
  Matrix.posSemidef_self_mul_conjTranspose W

/-- If `W` is invertible (`IsUnit`), then `spectralFactorDensity W = W * Wᴴ` is positive
definite. -/
theorem posDef_spectralFactorDensity [DecidableEq m] {W : Matrix m m 𝕜} (hW : IsUnit W) :
    (spectralFactorDensity W).PosDef := by
  refine (posSemidef_spectralFactorDensity W).posDef_iff_isUnit.mpr ?_
  rw [spectralFactorDensity_def, Matrix.isUnit_iff_isUnit_det, Matrix.det_mul,
    Matrix.det_conjTranspose]
  have hdet : IsUnit W.det := (Matrix.isUnit_iff_isUnit_det W).mp hW
  exact hdet.mul hdet.star

end PointwiseSpectralOTP

/-! ### 4. Continuous Frequency Torus $\mathbb{T}^d$ and $\mathcal{S}_m^+(\mathbb{T}^d)$ -/

section ContinuousTorus

/-- The $d$-dimensional frequency hypercube $\mathbb{T}^d := [0, 2\pi]^d \subseteq \mathbb{R}^d$. -/
def TorusBox (d : ℕ) : Set (Fin d → ℝ) :=
  Set.pi Set.univ (fun _ : Fin d ↦ Set.Icc 0 (2 * Real.pi))

/-- Definitional expansion of `TorusBox`. -/
theorem torusBox_def (d : ℕ) :
    TorusBox d = Set.pi Set.univ (fun _ : Fin d ↦ Set.Icc 0 (2 * Real.pi)) := by rfl

/-- Membership in `TorusBox d` holds if and only if every coordinate lies in $[0, 2\pi]$. -/
@[simp, grind =]
theorem mem_torusBox_iff {d : ℕ} {θ : Fin d → ℝ} :
    θ ∈ TorusBox d ↔ ∀ k : Fin d, 0 ≤ θ k ∧ θ k ≤ 2 * Real.pi := by
  simp [torusBox_def, Pi.le_def, forall_and]

/-- The zero frequency vector belongs to `TorusBox d`. -/
theorem zero_mem_torusBox (d : ℕ) : (0 : Fin d → ℝ) ∈ TorusBox d := by
  rw [mem_torusBox_iff]
  intro _
  exact ⟨le_rfl, by positivity⟩

/-- `TorusBox d` is nonempty. -/
theorem torusBox_nonempty (d : ℕ) : (TorusBox d).Nonempty :=
  ⟨0, zero_mem_torusBox d⟩

/-- `TorusBox d` is compact. -/
theorem isCompact_torusBox (d : ℕ) : IsCompact (TorusBox d) :=
  isCompact_univ_pi (fun _ ↦ isCompact_Icc)

/-- `TorusBox d` is measurable. -/
theorem measurableSet_torusBox (d : ℕ) : MeasurableSet (TorusBox d) :=
  (isCompact_torusBox d).isClosed.measurableSet

/-- The Lebesgue volume of `TorusBox d` is `ENNReal.ofReal ((2 * Real.pi) ^ d)`. -/
theorem volume_torusBox (d : ℕ) :
    volume (TorusBox d) = ENNReal.ofReal ((2 * Real.pi) ^ d) := by
  rw [torusBox_def, MeasureTheory.volume_pi, Measure.pi_pi]
  simp only [Real.volume_Icc, sub_zero, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [ENNReal.ofReal_pow (by positivity)]

/-- `TorusBox d` has finite Lebesgue measure. -/
theorem volume_torusBox_lt_top (d : ℕ) : volume (TorusBox d) < ⊤ := by
  rw [volume_torusBox]
  exact ENNReal.ofReal_lt_top

/-- The real Lebesgue volume `volume.real (TorusBox d)` equals `(2 * Real.pi) ^ d`. -/
theorem volume_real_torusBox (d : ℕ) :
    volume.real (TorusBox d) = (2 * Real.pi) ^ d := by
  rw [Measure.real_def, volume_torusBox, ENNReal.toReal_ofReal (by positivity)]

/-- Normalized Haar integral on $\mathbb{T}^d = [0, 2\pi]^d$ with respect to
$\mathrm{d}\mu(\vartheta) = (2\pi)^{-d} \prod_{k=1}^d \mathrm{d}\vartheta_k$. -/
def torusIntegral (d : ℕ) (f : (Fin d → ℝ) → ℝ) : ℝ :=
  ((2 * Real.pi) ^ d)⁻¹ * ∫ θ in TorusBox d, f θ

/-- Definitional expansion of `torusIntegral`. -/
theorem torusIntegral_def (d : ℕ) (f : (Fin d → ℝ) → ℝ) :
    torusIntegral d f = ((2 * Real.pi) ^ d)⁻¹ * ∫ θ in TorusBox d, f θ := by rfl

/-- The normalized torus integral of a constant `c` on $\mathbb{T}^d$ is `c`. -/
theorem torusIntegral_const (d : ℕ) (c : ℝ) :
    torusIntegral d (fun _ ↦ c) = c := by
  rw [torusIntegral_def, MeasureTheory.setIntegral_const, smul_eq_mul,
    volume_real_torusBox, ← mul_assoc, inv_mul_cancel₀ (by positivity), one_mul]

/-- The normalized torus integral of the zero function is `0`. -/
@[simp, grind =]
theorem torusIntegral_zero (d : ℕ) :
    torusIntegral d (fun _ ↦ 0) = 0 :=
  torusIntegral_const d 0

/-- Monotonicity of `torusIntegral` on integrable functions over `TorusBox d`. -/
theorem torusIntegral_mono {d : ℕ} {f g : (Fin d → ℝ) → ℝ}
    (hf : IntegrableOn f (TorusBox d)) (hg : IntegrableOn g (TorusBox d))
    (hfg : ∀ θ ∈ TorusBox d, f θ ≤ g θ) :
    torusIntegral d f ≤ torusIntegral d g := by
  rw [torusIntegral_def, torusIntegral_def]
  exact mul_le_mul_of_nonneg_left
    (setIntegral_mono_on hf hg (measurableSet_torusBox d) hfg) (by positivity)

/-- Linearity of `torusIntegral` over addition. -/
theorem torusIntegral_add {d : ℕ} {f g : (Fin d → ℝ) → ℝ}
    (hf : IntegrableOn f (TorusBox d)) (hg : IntegrableOn g (TorusBox d)) :
    torusIntegral d (fun θ ↦ f θ + g θ) = torusIntegral d f + torusIntegral d g := by
  rw [torusIntegral_def, MeasureTheory.integral_add hf hg, mul_add,
    ← torusIntegral_def, ← torusIntegral_def]

/-- Linearity of `torusIntegral` over subtraction. -/
theorem torusIntegral_sub {d : ℕ} {f g : (Fin d → ℝ) → ℝ}
    (hf : IntegrableOn f (TorusBox d)) (hg : IntegrableOn g (TorusBox d)) :
    torusIntegral d (fun θ ↦ f θ - g θ) = torusIntegral d f - torusIntegral d g := by
  rw [torusIntegral_def, MeasureTheory.integral_sub hf hg, mul_sub,
    ← torusIntegral_def, ← torusIntegral_def]

/-- Scalar multiplication pulls out of `torusIntegral`. -/
theorem torusIntegral_const_mul {d : ℕ} (c : ℝ) (f : (Fin d → ℝ) → ℝ) :
    torusIntegral d (fun θ ↦ c * f θ) = c * torusIntegral d f := by
  rw [torusIntegral_def, MeasureTheory.integral_const_mul, torusIntegral_def]
  ring

/-- The class $\mathcal{S}_m^+(\mathbb{T}^d)$ of multivariate multidimensional power spectral
densities on $\mathbb{T}^d$ that are entrywise integrable, Hermitian positive definite, and
uniformly bounded and coercive ($c I \le \Phi(\vartheta) \le C I$ for $0 < c \le C$). -/
def IsBoundedCoercivePSD {m : Type*} [DecidableEq m] (d : ℕ)
    (Φ : (Fin d → ℝ) → Matrix m m ℂ) : Prop :=
  (∀ i j : m, IntegrableOn (fun θ ↦ Φ θ i j) (TorusBox d)) ∧
    (∀ θ ∈ TorusBox d, (Φ θ).PosDef) ∧
    ∃ c C : ℝ, 0 < c ∧ c ≤ C ∧
      ∀ θ ∈ TorusBox d,
        (c : ℂ) • (1 : Matrix m m ℂ) ≤ Φ θ ∧ Φ θ ≤ (C : ℂ) • (1 : Matrix m m ℂ)

/-- Definitional expansion of `IsBoundedCoercivePSD`. -/
theorem isBoundedCoercivePSD_def {m : Type*} [DecidableEq m] (d : ℕ)
    (Φ : (Fin d → ℝ) → Matrix m m ℂ) :
    IsBoundedCoercivePSD d Φ =
      ((∀ i j : m, IntegrableOn (fun θ ↦ Φ θ i j) (TorusBox d)) ∧
        (∀ θ ∈ TorusBox d, (Φ θ).PosDef) ∧
        ∃ c C : ℝ, 0 < c ∧ c ≤ C ∧
          ∀ θ ∈ TorusBox d,
            (c : ℂ) • (1 : Matrix m m ℂ) ≤ Φ θ ∧ Φ θ ≤ (C : ℂ) • (1 : Matrix m m ℂ)) := by rfl

/-- Every `Φ` in $\mathcal{S}_m^+(\mathbb{T}^d)$ is pointwise positive definite on `TorusBox d`. -/
theorem IsBoundedCoercivePSD.posDef {m : Type*} [DecidableEq m] {d : ℕ}
    {Φ : (Fin d → ℝ) → Matrix m m ℂ} (hΦ : IsBoundedCoercivePSD d Φ)
    {θ : Fin d → ℝ} (hθ : θ ∈ TorusBox d) : (Φ θ).PosDef :=
  hΦ.2.1 θ hθ

/-- The constant identity spectral density `fun _ ↦ 1` belongs to
$\mathcal{S}_m^+(\mathbb{T}^d)$. -/
theorem isBoundedCoercivePSD_one {m : Type*} [DecidableEq m] (d : ℕ) :
    IsBoundedCoercivePSD d (fun _ : Fin d → ℝ ↦ (1 : Matrix m m ℂ)) := by
  refine ⟨fun i j ↦ integrableOn_const (volume_torusBox_lt_top d).ne,
    fun _ _ ↦ Matrix.PosDef.one, 1, 1, zero_lt_one, le_rfl, fun _ _ ↦ ?_⟩
  simp

/-- Discrete-time multidimensional Fourier transform
$\Phi(e^{j\vartheta}) := \sum_{t \in \mathbb{Z}^d} R_t e^{-j\langle \vartheta, t \rangle}$ of a
matrix sequence $R : \mathbb{Z}^d \to \mathbb{C}^{n \times k}$. -/
def fourierSeriesZd {d : ℕ} {n k : Type*} (R : (Fin d → ℤ) → Matrix n k ℂ)
    (θ : Fin d → ℝ) : Matrix n k ℂ :=
  ∑' t : (Fin d → ℤ),
    Complex.exp (-Complex.I * ∑ l : Fin d, (θ l : ℂ) * (t l : ℂ)) • R t

/-- Definitional expansion of `fourierSeriesZd`. -/
theorem fourierSeriesZd_def {d : ℕ} {n k : Type*} (R : (Fin d → ℤ) → Matrix n k ℂ)
    (θ : Fin d → ℝ) :
    fourierSeriesZd R θ =
      ∑' t : (Fin d → ℤ),
        Complex.exp (-Complex.I * ∑ l : Fin d, (θ l : ℂ) * (t l : ℂ)) • R t := by rfl

/-- Discrete convolution $(h \star v)_t = \sum_{s \in \mathbb{Z}^d} H_s v_{t-s}$ on
$\mathbb{Z}^d$. -/
def discreteConvZd {d : ℕ} {m : Type*} [Fintype m]
    (H : (Fin d → ℤ) → Matrix m m ℂ) (v : (Fin d → ℤ) → (m → ℂ))
    (t : Fin d → ℤ) : m → ℂ :=
  ∑' s : (Fin d → ℤ), (H s).mulVec (v (t - s))

/-- Definitional expansion of `discreteConvZd`. -/
theorem discreteConvZd_def {d : ℕ} {m : Type*} [Fintype m]
    (H : (Fin d → ℤ) → Matrix m m ℂ) (v : (Fin d → ℤ) → (m → ℂ))
    (t : Fin d → ℤ) :
    discreteConvZd H v t = ∑' s : (Fin d → ℤ), (H s).mulVec (v (t - s)) := by rfl

end ContinuousTorus

/-! ### 5. Periodic Random Field Grid $\mathbb{Z}_{\mathbf{N}}^d$ and Discrete $d$-Torus -/

section PeriodicTorus

/-- The finite $d$-dimensional periodic index grid
$\mathbb{Z}_{\mathbf{N}}^d = \prod_{l=1}^d (\mathbb{Z}/N_l\mathbb{Z})$ with period vector
$\mathbf{N} = (N_1, \dots, N_d)$. -/
abbrev PeriodicGrid {d : ℕ} (N : Fin d → ℕ) : Type :=
  ∀ l : Fin d, ZMod (N l)

/-- Total grid cardinality $|\mathbf{N}| := \prod_{l=1}^d N_l$. -/
def gridVolume {d : ℕ} (N : Fin d → ℕ) : ℕ :=
  ∏ l : Fin d, N l

/-- Definitional expansion of `gridVolume`. -/
theorem gridVolume_def {d : ℕ} (N : Fin d → ℕ) :
    gridVolume N = ∏ l : Fin d, N l := by rfl

/-- When each period $N_l$ is positive (`NeZero (N l)`), `gridVolume N` is positive. -/
theorem gridVolume_pos {d : ℕ} (N : Fin d → ℕ) [∀ l : Fin d, NeZero (N l)] :
    0 < gridVolume N :=
  Finset.prod_pos (fun l _ ↦ Nat.pos_of_ne_zero (NeZero.ne (N l)))

/-- The cardinality of `PeriodicGrid N` equals `gridVolume N`. -/
theorem card_periodicGrid {d : ℕ} (N : Fin d → ℕ) [∀ l : Fin d, NeZero (N l)] :
    Fintype.card (PeriodicGrid N) = gridVolume N := by
  simp [PeriodicGrid, gridVolume_def, ZMod.card]

/-- Periodicity of a field $y : \mathbb{Z}^d \to \alpha$ with multi-period
$\mathbf{N} = (N_1, \dots, N_d)$ along each coordinate axis $l \in \{1, \dots, d\}$. -/
def IsPeriodicField {d : ℕ} {α : Type*} (N : Fin d → ℕ) (y : (Fin d → ℤ) → α) : Prop :=
  ∀ (t : Fin d → ℤ) (l : Fin d),
    y (Function.update t l (t l + (N l : ℤ))) = y t

/-- Definitional expansion of `IsPeriodicField`. -/
theorem isPeriodicField_def {d : ℕ} {α : Type*} (N : Fin d → ℕ) (y : (Fin d → ℤ) → α) :
    IsPeriodicField N y =
      (∀ (t : Fin d → ℤ) (l : Fin d),
        y (Function.update t l (t l + (N l : ℤ))) = y t) := by rfl

/-- Canonical quotient projection $\mathbb{Z}^d \to \mathbb{Z}_{\mathbf{N}}^d$ mapping each integer
coordinate $t_l$ to its residue class in $\mathbb{Z}/N_l\mathbb{Z}$. -/
def toPeriodicGrid {d : ℕ} (N : Fin d → ℕ) (t : Fin d → ℤ) : PeriodicGrid N :=
  fun l ↦ (t l : ZMod (N l))

/-- Definitional expansion of `toPeriodicGrid`. -/
theorem toPeriodicGrid_def {d : ℕ} (N : Fin d → ℕ) (t : Fin d → ℤ) :
    toPeriodicGrid N t = fun l ↦ (t l : ZMod (N l)) := by rfl

/-- Coordinate evaluation of `toPeriodicGrid`. -/
@[simp, grind =]
theorem toPeriodicGrid_apply {d : ℕ} (N : Fin d → ℕ) (t : Fin d → ℤ) (l : Fin d) :
    toPeriodicGrid N t l = (t l : ZMod (N l)) := by rfl

/-- Any function on `PeriodicGrid N` lifted via `toPeriodicGrid N` is $\mathbf{N}$-periodic on
$\mathbb{Z}^d$. -/
theorem isPeriodicField_comp_toPeriodicGrid {d : ℕ} {α : Type*} (N : Fin d → ℕ)
    (f : PeriodicGrid N → α) :
    IsPeriodicField N (fun t ↦ f (toPeriodicGrid N t)) := by
  intro t l
  apply congrArg f
  ext i
  rw [toPeriodicGrid_apply, toPeriodicGrid_apply]
  by_cases h : i = l
  · subst h
    rw [Function.update_self, Int.cast_add, Int.cast_natCast, ZMod.natCast_self, add_zero]
  · rw [Function.update_of_ne h]

/-- Multidimensional discrete Fourier character
$\zeta_\ell^{-t} = \prod_{i=1}^d \exp(-j \frac{2\pi}{N_i} \ell_i t_i)$ on
$\mathbb{Z}_{\mathbf{N}}^d$. -/
def dftChar {d : ℕ} (N : Fin d → ℕ) (ℓ t : PeriodicGrid N) : ℂ :=
  ∏ i : Fin d,
    Complex.exp
      (-Complex.I * (2 * Real.pi * ((ℓ i).val : ℝ) * ((t i).val : ℝ) / (N i : ℝ)))

/-- Definitional expansion of `dftChar`. -/
theorem dftChar_def {d : ℕ} (N : Fin d → ℕ) (ℓ t : PeriodicGrid N) :
    dftChar N ℓ t =
      ∏ i : Fin d,
        Complex.exp
          (-Complex.I * (2 * Real.pi * ((ℓ i).val : ℝ) * ((t i).val : ℝ) / (N i : ℝ))) := by rfl

/-- At lag `t = 0`, `dftChar N ℓ 0 = 1`. -/
@[simp, grind =]
theorem dftChar_zero_right {d : ℕ} (N : Fin d → ℕ) [∀ l : Fin d, NeZero (N l)]
    (ℓ : PeriodicGrid N) :
    dftChar N ℓ 0 = 1 := by
  rw [dftChar_def]
  refine Finset.prod_eq_one fun i _ ↦ ?_
  change Complex.exp (-Complex.I * (2 * Real.pi * ((ℓ i).val : ℝ) * ((0 : ZMod (N i)).val : ℝ) /
    (N i : ℝ))) = 1
  simp

/-- At frequency `ℓ = 0`, `dftChar N 0 t = 1`. -/
@[simp, grind =]
theorem dftChar_zero_left {d : ℕ} (N : Fin d → ℕ) [∀ l : Fin d, NeZero (N l)]
    (t : PeriodicGrid N) :
    dftChar N 0 t = 1 := by
  rw [dftChar_def]
  refine Finset.prod_eq_one fun i _ ↦ ?_
  change Complex.exp (-Complex.I * (2 * Real.pi * ((0 : ZMod (N i)).val : ℝ) * ((t i).val : ℝ) /
    (N i : ℝ))) = 1
  simp

/-- Symmetry of `dftChar`: `dftChar N ℓ t = dftChar N t ℓ`. -/
theorem dftChar_comm {d : ℕ} (N : Fin d → ℕ) (ℓ t : PeriodicGrid N) :
    dftChar N ℓ t = dftChar N t ℓ := by
  rw [dftChar_def, dftChar_def]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  congr 2
  ring

/-- Multidimensional discrete Fourier transform (power spectral density)
$\Phi(\zeta_\ell) := \sum_{t \in \mathbb{Z}_{\mathbf{N}}^d} R_t \zeta_\ell^{-t}$ on the discretized
$d$-torus $\mathbb{Z}_{\mathbf{N}}^d$. -/
def periodicPSD {d : ℕ} {n k : Type*} (N : Fin d → ℕ) [∀ l : Fin d, NeZero (N l)]
    (R : PeriodicGrid N → Matrix n k ℂ) (ℓ : PeriodicGrid N) : Matrix n k ℂ :=
  ∑ t : PeriodicGrid N, dftChar N ℓ t • R t

/-- Definitional expansion of `periodicPSD`. -/
theorem periodicPSD_def {d : ℕ} {n k : Type*} (N : Fin d → ℕ) [∀ l : Fin d, NeZero (N l)]
    (R : PeriodicGrid N → Matrix n k ℂ) (ℓ : PeriodicGrid N) :
    periodicPSD N R ℓ = ∑ t : PeriodicGrid N, dftChar N ℓ t • R t := by rfl

/-- Circular discrete convolution
$(h \ast x)_t := \sum_{s \in \mathbb{Z}_{\mathbf{N}}^d} H_{t-s} x_s$ on
$\mathbb{Z}_{\mathbf{N}}^d$. -/
def circularConv {d : ℕ} {m : Type*} [Fintype m] (N : Fin d → ℕ)
    [∀ l : Fin d, NeZero (N l)] (H : PeriodicGrid N → Matrix m m ℂ)
    (x : PeriodicGrid N → (m → ℂ)) (t : PeriodicGrid N) : m → ℂ :=
  ∑ s : PeriodicGrid N, (H (t - s)).mulVec (x s)

/-- Definitional expansion of `circularConv`. -/
theorem circularConv_def {d : ℕ} {m : Type*} [Fintype m] (N : Fin d → ℕ)
    [∀ l : Fin d, NeZero (N l)] (H : PeriodicGrid N → Matrix m m ℂ)
    (x : PeriodicGrid N → (m → ℂ)) (t : PeriodicGrid N) :
    circularConv N H x t = ∑ s : PeriodicGrid N, (H (t - s)).mulVec (x s) := by rfl

/-- Normalized grid average
$\frac{1}{|\mathbf{N}|} \sum_{\ell \in \mathbb{Z}_{\mathbf{N}}^d} f(\ell)$
on the discretized $d$-torus $\mathbb{Z}_{\mathbf{N}}^d$. -/
def periodicAverage {d : ℕ} (N : Fin d → ℕ) [∀ l : Fin d, NeZero (N l)]
    (f : PeriodicGrid N → ℝ) : ℝ :=
  (gridVolume N : ℝ)⁻¹ * ∑ ℓ : PeriodicGrid N, f ℓ

/-- Definitional expansion of `periodicAverage`. -/
theorem periodicAverage_def {d : ℕ} (N : Fin d → ℕ) [∀ l : Fin d, NeZero (N l)]
    (f : PeriodicGrid N → ℝ) :
    periodicAverage N f = (gridVolume N : ℝ)⁻¹ * ∑ ℓ : PeriodicGrid N, f ℓ := by rfl

/-- The normalized grid average of a constant `c` on `PeriodicGrid N` equals `c`. -/
theorem periodicAverage_const {d : ℕ} (N : Fin d → ℕ) [∀ l : Fin d, NeZero (N l)] (c : ℝ) :
    periodicAverage N (fun _ ↦ c) = c := by
  have hpos : (gridVolume N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (gridVolume_pos N).ne'
  rw [periodicAverage_def, Finset.sum_const, Finset.card_univ, card_periodicGrid, nsmul_eq_mul,
    ← mul_assoc, inv_mul_cancel₀ hpos, one_mul]

/-- The normalized grid average of the zero function on `PeriodicGrid N` is `0`. -/
@[simp, grind =]
theorem periodicAverage_zero {d : ℕ} (N : Fin d → ℕ) [∀ l : Fin d, NeZero (N l)] :
    periodicAverage N (fun _ ↦ 0) = 0 :=
  periodicAverage_const N 0

end PeriodicTorus

end Papers.arxiv_2104_13707

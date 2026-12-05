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

public import Papers.arxiv_2104_13707.SpectralMorphing
import PaperLib.Analysis.Matrix.SpectralPseudoinverse
import Mathlib.MeasureTheory.Function.LocallyIntegrable

/-!
# Two-Dimensional Bivariate Example and the General Elliptical Case

This module formalizes Section IV (``, `optMEDF.tex:313-331`) and Section V
(``, `optMEDF.tex:332-336`) of `arXiv:2104.13707` (*Optimal Transport between
Gaussian random fields* by Mattia Zorzi):
1. **Section IV (``)**: the concrete $d = 2, m = 2$ rational spectral factor example
   $W_0(e^{j\vartheta}), W_1(e^{j\vartheta})$, power spectral densities
   $\Phi_0 = W_0 W_0^*, \Phi_1 = W_1 W_1^*$, and constant weight matrix
   $\Omega = \begin{bmatrix} 1 & -0.99 \\ -0.99 & 1 \end{bmatrix}$ (``), proving
   joint positive definiteness, bounded coercivity ($\Omega, \Phi_0, \Phi_1 \in
   \mathcal{S}_2^+(\mathbb{T}^2)$), and integrability across $\mathbb{T}^2$, providing an
   intended-domain non-vacuity witness for Sections I–III and V.
2. **Section V (``)**: extension of the optimal transport characterization from
   Gaussian random fields to general zero-mean elliptical stationary random fields with bounded
   and coercive joint power spectral densities in both the aperiodic and periodic settings.

## Main declarations

* `Papers.arxiv_2104_13707.exampleOmega`,
  `Papers.arxiv_2104_13707.posDef_exampleOmega`, and
  `Papers.arxiv_2104_13707.isBoundedCoercivePSD_exampleOmega`:
  the Section IV weight matrix $\Omega = \begin{bmatrix} 1 & -0.99 \\ -0.99 & 1 \end{bmatrix}$,
  its positive definiteness, and membership in $\mathcal{S}_2^+(\mathbb{T}^2)$.
* `Papers.arxiv_2104_13707.exampleW0`, `Papers.arxiv_2104_13707.exampleW1`,
  `Papers.arxiv_2104_13707.examplePhi0`, `Papers.arxiv_2104_13707.examplePhi1`,
  `Papers.arxiv_2104_13707.posDef_examplePhi0`,
  `Papers.arxiv_2104_13707.posDef_examplePhi1`,
  `Papers.arxiv_2104_13707.isBoundedCoercivePSD_examplePhi0`, and
  `Papers.arxiv_2104_13707.isBoundedCoercivePSD_examplePhi1`:
  the Section IV $d = 2, m = 2$ spectral factors and power spectral densities, their positive
  definiteness, and membership in $\mathcal{S}_2^+(\mathbb{T}^2)$.
* `Papers.arxiv_2104_13707.section_4_example_geodesic_properties` and
  `Papers.arxiv_2104_13707.section_4_example_aperiodic_nonvacuity`:
  joint intended-domain verification of the Section I–V hypotheses and geodesic properties on the
  concrete 2D bivariate example.
* `Papers.arxiv_2104_13707.IsEllipticalAperiodicJointPSD`,
  `Papers.arxiv_2104_13707.IsEllipticalPeriodicJointPSD`,
  `Papers.arxiv_2104_13707.elliptical_aperiodic_weighted_otp_eq_hellinger`,
  `Papers.arxiv_2104_13707.elliptical_aperiodic_otp_eq_hellinger`,
  `Papers.arxiv_2104_13707.elliptical_periodic_weighted_otp_eq_hellinger`, and
  `Papers.arxiv_2104_13707.elliptical_periodic_otp_eq_hellinger`:
  Section V extension to zero-mean elliptical stationary random fields with bounded coercive
  (aperiodic) and strictly positive-definite (periodic) joint power spectral densities.

## Source correspondence

* Section IV (``, `optMEDF.tex:313-331`):
  - Equations (26)–(28) (``, `optMEDF.tex:315-322`): `exampleW0`, `exampleW1`,
    `examplePhi0`, `examplePhi1`, `exampleOmega`, `posDef_exampleOmega`,
    `isBoundedCoercivePSD_exampleOmega`, `posDef_examplePhi0`, `posDef_examplePhi1`,
    `isBoundedCoercivePSD_examplePhi0`, `isBoundedCoercivePSD_examplePhi1`,
    `section_4_example_geodesic_properties`, and `section_4_example_aperiodic_nonvacuity`.
* Section V (``, `optMEDF.tex:332-336`):
  - General elliptical stationary random fields with bounded and coercive joint power spectral
    densities: `IsEllipticalAperiodicJointPSD`, `IsEllipticalPeriodicJointPSD`,
    `elliptical_aperiodic_weighted_otp_eq_hellinger`, `elliptical_aperiodic_otp_eq_hellinger`,
    `elliptical_periodic_weighted_otp_eq_hellinger`, and
    `elliptical_periodic_otp_eq_hellinger`.

## Formalization Notes

None for Sections IV–V (see `README.md#formalization-notes` for Section I–II filter weight
order and minor typographical notes).
-/

public section

noncomputable section

namespace Papers.arxiv_2104_13707

open MeasureTheory Matrix
open scoped ComplexOrder MatrixOrder

/-! ### 1. Section IV: Concrete $d = 2, m = 2$ Example and Non-Vacuity (`optMEDF.tex:313-331`) -/

section TwoDimensionalExample

/-- The constant weight matrix
$\Omega = \begin{bmatrix} 1 & -0.99 \\ -0.99 & 1 \end{bmatrix}$
from the two-dimensional bivariate example. -/
def exampleOmega : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of ![![(1 : ℂ), (-99 / 100 : ℂ)], ![(-99 / 100 : ℂ), (1 : ℂ)]]

/-- Definitional expansion of `exampleOmega`. -/
theorem exampleOmega_def :
    exampleOmega =
      Matrix.of ![![(1 : ℂ), (-99 / 100 : ℂ)], ![(-99 / 100 : ℂ), (1 : ℂ)]] := by rfl

/-- Auxiliary rank-one root matrix $V = \begin{bmatrix} 1 & -1 \\ 0 & 0 \end{bmatrix}$ used to
decompose `exampleOmega` as $\frac{1}{100} I + \frac{99}{100} V^* V$. -/
private def exampleOmegaAux : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of ![![(1 : ℂ), (-1 : ℂ)], ![(0 : ℂ), (0 : ℂ)]]

private theorem exampleOmega_eq_add_conjTranspose_mul_self :
    exampleOmega =
      (1 / 100 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) +
        (99 / 100 : ℝ) • (exampleOmegaAuxᴴ * exampleOmegaAux) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [exampleOmega_def, exampleOmegaAux, Matrix.mul_apply, Fin.sum_univ_two] <;>
    norm_num

/-- Positive definiteness of the constant weight matrix $\Omega$. -/
theorem posDef_exampleOmega : exampleOmega.PosDef := by
  rw [exampleOmega_eq_add_conjTranspose_mul_self]
  have h1 : ((1 / 100 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)).PosDef :=
    Matrix.PosDef.smul Matrix.PosDef.one (by norm_num)
  have h2 : ((99 / 100 : ℝ) • (exampleOmegaAuxᴴ * exampleOmegaAux)).PosSemidef :=
    (Matrix.posSemidef_conjTranspose_mul_self exampleOmegaAux).smul (by norm_num)
  exact h1.add_posSemidef h2

private def exampleOmegaUpperAux : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of ![![(1 : ℂ), (1 : ℂ)], ![(0 : ℂ), (0 : ℂ)]]

/-- Membership of the constant weight matrix $\Omega$ in $\mathcal{S}_2^+(\mathbb{T}^2)$ with
uniform Loewner bounds $\frac{1}{100} I \le \Omega \le 2 I$. -/
theorem isBoundedCoercivePSD_exampleOmega :
    IsBoundedCoercivePSD 2 (fun _ : Fin 2 → ℝ ↦ exampleOmega) := by
  rw [isBoundedCoercivePSD_def]
  refine ⟨fun i j ↦ integrableOn_const (volume_torusBox_lt_top 2).ne,
    fun _ _ ↦ posDef_exampleOmega, 1 / 100, 2, by norm_num, by norm_num, fun _ _ ↦ ⟨?_, ?_⟩⟩
  · refine sub_nonneg.mp (Matrix.nonneg_iff_posSemidef.mpr ?_)
    have hdiff :
        exampleOmega - ((1 / 100 : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) =
          (99 / 100 : ℝ) • (exampleOmegaAuxᴴ * exampleOmegaAux) := by
      rw [exampleOmega_eq_add_conjTranspose_mul_self]
      ext i j; simp [Complex.real_smul]
    rw [hdiff]
    exact (Matrix.posSemidef_conjTranspose_mul_self exampleOmegaAux).smul
      (show (0 : ℝ) ≤ 99 / 100 by norm_num)
  · refine sub_nonneg.mp (Matrix.nonneg_iff_posSemidef.mpr ?_)
    have hdiff :
        ((2 : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) - exampleOmega =
          (1 / 100 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) +
            (99 / 100 : ℝ) • (exampleOmegaUpperAuxᴴ * exampleOmegaUpperAux) := by
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [exampleOmega_def, exampleOmegaUpperAux, Matrix.mul_apply, Fin.sum_univ_two,
          Complex.real_smul] <;>
        norm_num
    rw [hdiff]
    exact (Matrix.PosSemidef.one.smul (show (0 : ℝ) ≤ 1 / 100 by norm_num)).add
      ((Matrix.posSemidef_conjTranspose_mul_self exampleOmegaUpperAux).smul
        (show (0 : ℝ) ≤ 99 / 100 by norm_num))

/-- Radius parameter $\rho = 0.475 = 19/40$ from Section IV (`optMEDF.tex:317`). -/
def exampleRho : ℝ := 19 / 40

/-- Definitional expansion of `exampleRho`. -/
theorem exampleRho_def : exampleRho = 19 / 40 := by rfl

/-- First parameter vector $\alpha_0 = \rho [e^{j\pi/2}, e^{j\pi/2}]^T$ (`optMEDF.tex:317`). -/
def exampleAlpha0 : Fin 2 → ℂ :=
  ![(exampleRho : ℂ) * Complex.exp (Complex.I * (Real.pi / 2)),
    (exampleRho : ℂ) * Complex.exp (Complex.I * (Real.pi / 2))]

/-- Second parameter vector $\alpha_1 = \rho [e^{j3\pi/4}, e^{j\pi/2}]^T$ (`optMEDF.tex:317`). -/
def exampleAlpha1 : Fin 2 → ℂ :=
  ![(exampleRho : ℂ) * Complex.exp (Complex.I * (3 * Real.pi / 4)),
    (exampleRho : ℂ) * Complex.exp (Complex.I * (Real.pi / 2))]

/-- Parameter vector $\beta_0 = \rho [e^{j\pi/3}, e^{j3\pi/4}]^T$ (`optMEDF.tex:317`). -/
def exampleBeta0 : Fin 2 → ℂ :=
  ![(exampleRho : ℂ) * Complex.exp (Complex.I * (Real.pi / 3)),
    (exampleRho : ℂ) * Complex.exp (Complex.I * (3 * Real.pi / 4))]

/-- Parameter vector $\beta_1 = \rho [e^{j\pi/2}, e^{j3\pi/4}]^T$ (`optMEDF.tex:317`). -/
def exampleBeta1 : Fin 2 → ℂ :=
  ![(exampleRho : ℂ) * Complex.exp (Complex.I * (Real.pi / 2)),
    (exampleRho : ℂ) * Complex.exp (Complex.I * (3 * Real.pi / 4))]

/-- Parameter vector $\gamma_0 = \rho [e^{j3\pi/4}, e^{j\pi/3}]^T$ (`optMEDF.tex:317`). -/
def exampleGamma0 : Fin 2 → ℂ :=
  ![(exampleRho : ℂ) * Complex.exp (Complex.I * (3 * Real.pi / 4)),
    (exampleRho : ℂ) * Complex.exp (Complex.I * (Real.pi / 3))]

/-- Parameter vector $\gamma_1 = \rho [e^{j3\pi/4}, e^{j\pi}]^T$ (`optMEDF.tex:317`). -/
def exampleGamma1 : Fin 2 → ℂ :=
  ![(exampleRho : ℂ) * Complex.exp (Complex.I * (3 * Real.pi / 4)),
    (exampleRho : ℂ) * Complex.exp (Complex.I * Real.pi)]

/-- Pairing $\langle c, z^{-1} \rangle = c_1 e^{-j\vartheta_1} + c_2 e^{-j\vartheta_2}$ on
$\mathbb{T}^2$ (`optMEDF.tex:318`). -/
def examplePairingZInv (c : Fin 2 → ℂ) (θ : Fin 2 → ℝ) : ℂ :=
  c 0 * Complex.exp (-Complex.I * (θ 0 : ℂ)) +
    c 1 * Complex.exp (-Complex.I * (θ 1 : ℂ))

/-- Definitional expansion of `examplePairingZInv`. -/
theorem examplePairingZInv_def (c : Fin 2 → ℂ) (θ : Fin 2 → ℝ) :
    examplePairingZInv c θ =
      c 0 * Complex.exp (-Complex.I * (θ 0 : ℂ)) +
        c 1 * Complex.exp (-Complex.I * (θ 1 : ℂ)) := by rfl

/-- Upper-triangular $2 \times 2$ rational spectral factor matrix
$W(\vartheta) = \begin{bmatrix} (1 - \langle \alpha, z^{-1}\rangle)^{-1} &
(1 - \langle \beta, z^{-1}\rangle)^{-1} \\ 0 & (1 - \langle \gamma, z^{-1}\rangle)^{-1}
\end{bmatrix}$ (`optMEDF.tex:315-316`). -/
def exampleSpectralFactor (α β γ : Fin 2 → ℂ) (θ : Fin 2 → ℝ) :
    Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of
    ![![(1 - examplePairingZInv α θ)⁻¹, (1 - examplePairingZInv β θ)⁻¹],
      ![0, (1 - examplePairingZInv γ θ)⁻¹]]

/-- First spectral factor $W_0(e^{j\vartheta})$ (`optMEDF.tex:315`). -/
def exampleW0 (θ : Fin 2 → ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  exampleSpectralFactor exampleAlpha0 exampleBeta0 exampleGamma0 θ

/-- Second spectral factor $W_1(e^{j\vartheta})$ (`optMEDF.tex:316`). -/
def exampleW1 (θ : Fin 2 → ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  exampleSpectralFactor exampleAlpha1 exampleBeta1 exampleGamma1 θ

/-- First power spectral density $\Phi_0(e^{j\vartheta}) = W_0(e^{j\vartheta})
W_0(e^{j\vartheta})^*$ (`optMEDF.tex:314`). -/
def examplePhi0 (θ : Fin 2 → ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  spectralFactorDensity (exampleW0 θ)

/-- Second power spectral density $\Phi_1(e^{j\vartheta}) = W_1(e^{j\vartheta})
W_1(e^{j\vartheta})^*$ (`optMEDF.tex:314`). -/
def examplePhi1 (θ : Fin 2 → ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  spectralFactorDensity (exampleW1 θ)

private theorem norm_exp_I_mul_real (r : ℝ) :
    ‖Complex.exp (Complex.I * (r : ℂ))‖ = 1 := by
  rw [mul_comm, Complex.norm_exp_ofReal_mul_I]

private theorem norm_exp_neg_I_mul_real (r : ℝ) :
    ‖Complex.exp (-Complex.I * (r : ℂ))‖ = 1 := by
  have h : -Complex.I * (r : ℂ) = ((-r : ℝ) : ℂ) * Complex.I := by push_cast; ring
  rw [h, Complex.norm_exp_ofReal_mul_I]

/-- If both coordinates of $c : \mathrm{Fin}\,2 \to \mathbb{C}$ have norm at most
$\rho = 19/40$, then $\|\langle c, z^{-1}\rangle\| \le 19/20 < 1$ and hence
$1 - \langle c, z^{-1}\rangle \ne 0$ for all $\vartheta \in \mathbb{R}^2$. -/
theorem one_sub_examplePairingZInv_ne_zero {c : Fin 2 → ℂ}
    (hc0 : ‖c 0‖ ≤ exampleRho) (hc1 : ‖c 1‖ ≤ exampleRho) (θ : Fin 2 → ℝ) :
    1 - examplePairingZInv c θ ≠ 0 := by
  have hnorm : ‖examplePairingZInv c θ‖ < 1 := by
    rw [examplePairingZInv_def]
    calc
      ‖c 0 * Complex.exp (-Complex.I * (θ 0 : ℂ)) +
          c 1 * Complex.exp (-Complex.I * (θ 1 : ℂ))‖
        ≤ ‖c 0 * Complex.exp (-Complex.I * (θ 0 : ℂ))‖ +
            ‖c 1 * Complex.exp (-Complex.I * (θ 1 : ℂ))‖ := norm_add_le _ _
      _ = ‖c 0‖ + ‖c 1‖ := by
          rw [norm_mul, norm_mul, norm_exp_neg_I_mul_real, norm_exp_neg_I_mul_real,
            mul_one, mul_one]
      _ ≤ exampleRho + exampleRho := add_le_add hc0 hc1
      _ < 1 := by
          rw [exampleRho_def]
          norm_num
  intro hsub
  have heq : examplePairingZInv c θ = 1 := (sub_eq_zero.mp hsub).symm
  rw [heq, norm_one] at hnorm
  exact lt_irrefl 1 hnorm

/-- Whenever $\|\alpha_i\| \le \rho$ and $\|\gamma_i\| \le \rho$, the upper-triangular spectral
factor `exampleSpectralFactor α β γ θ` is invertible (`IsUnit`) for every $\vartheta \in
\mathbb{R}^2$. -/
theorem isUnit_exampleSpectralFactor {α β γ : Fin 2 → ℂ}
    (hα0 : ‖α 0‖ ≤ exampleRho) (hα1 : ‖α 1‖ ≤ exampleRho)
    (hγ0 : ‖γ 0‖ ≤ exampleRho) (hγ1 : ‖γ 1‖ ≤ exampleRho)
    (θ : Fin 2 → ℝ) :
    IsUnit (exampleSpectralFactor α β γ θ) := by
  rw [Matrix.isUnit_iff_isUnit_det]
  have hdet :
      (exampleSpectralFactor α β γ θ).det =
        (1 - examplePairingZInv α θ)⁻¹ * (1 - examplePairingZInv γ θ)⁻¹ := by
    simp [exampleSpectralFactor, Matrix.det_fin_two]
  rw [hdet, isUnit_iff_ne_zero]
  exact mul_ne_zero
    (inv_ne_zero (one_sub_examplePairingZInv_ne_zero hα0 hα1 θ))
    (inv_ne_zero (one_sub_examplePairingZInv_ne_zero hγ0 hγ1 θ))

/-- The Section IV spectral factor $W_0(e^{j\vartheta})$ is invertible at every frequency
$\vartheta \in \mathbb{R}^2$. -/
theorem isUnit_exampleW0 (θ : Fin 2 → ℝ) : IsUnit (exampleW0 θ) := by
  refine isUnit_exampleSpectralFactor ?_ ?_ ?_ ?_ θ <;>
    simp only [exampleAlpha0, exampleGamma0, Matrix.cons_val_zero, Matrix.cons_val_one,
      norm_mul, Complex.norm_real, Real.norm_eq_abs]
  · rw [(by push_cast; rfl :
        Complex.I * (Real.pi / 2 : ℂ) = Complex.I * ((Real.pi / 2 : ℝ) : ℂ)),
      norm_exp_I_mul_real, mul_one, abs_of_pos (by rw [exampleRho_def]; norm_num)]
  · rw [(by push_cast; rfl :
        Complex.I * (Real.pi / 2 : ℂ) = Complex.I * ((Real.pi / 2 : ℝ) : ℂ)),
      norm_exp_I_mul_real, mul_one, abs_of_pos (by rw [exampleRho_def]; norm_num)]
  · rw [(by push_cast; rfl :
        Complex.I * (3 * Real.pi / 4 : ℂ) = Complex.I * ((3 * Real.pi / 4 : ℝ) : ℂ)),
      norm_exp_I_mul_real, mul_one, abs_of_pos (by rw [exampleRho_def]; norm_num)]
  · rw [(by push_cast; rfl :
        Complex.I * (Real.pi / 3 : ℂ) = Complex.I * ((Real.pi / 3 : ℝ) : ℂ)),
      norm_exp_I_mul_real, mul_one, abs_of_pos (by rw [exampleRho_def]; norm_num)]

/-- The Section IV spectral factor $W_1(e^{j\vartheta})$ is invertible at every frequency
$\vartheta \in \mathbb{R}^2$. -/
theorem isUnit_exampleW1 (θ : Fin 2 → ℝ) : IsUnit (exampleW1 θ) := by
  refine isUnit_exampleSpectralFactor ?_ ?_ ?_ ?_ θ <;>
    simp only [exampleAlpha1, exampleGamma1, Matrix.cons_val_zero, Matrix.cons_val_one,
      norm_mul, Complex.norm_real, Real.norm_eq_abs]
  · rw [(by push_cast; rfl :
        Complex.I * (3 * Real.pi / 4 : ℂ) = Complex.I * ((3 * Real.pi / 4 : ℝ) : ℂ)),
      norm_exp_I_mul_real, mul_one, abs_of_pos (by rw [exampleRho_def]; norm_num)]
  · rw [(by push_cast; rfl :
        Complex.I * (Real.pi / 2 : ℂ) = Complex.I * ((Real.pi / 2 : ℝ) : ℂ)),
      norm_exp_I_mul_real, mul_one, abs_of_pos (by rw [exampleRho_def]; norm_num)]
  · rw [(by push_cast; rfl :
        Complex.I * (3 * Real.pi / 4 : ℂ) = Complex.I * ((3 * Real.pi / 4 : ℝ) : ℂ)),
      norm_exp_I_mul_real, mul_one, abs_of_pos (by rw [exampleRho_def]; norm_num)]
  · rw [norm_exp_I_mul_real, mul_one, abs_of_pos (by rw [exampleRho_def]; norm_num)]

/-- **Positive definiteness of $\Phi_0(e^{j\vartheta})$ in Section IV** (`optMEDF.tex:314`):
for every $\vartheta \in \mathbb{R}^2$, `(examplePhi0 θ).PosDef` holds. -/
theorem posDef_examplePhi0 (θ : Fin 2 → ℝ) : (examplePhi0 θ).PosDef :=
  posDef_spectralFactorDensity (isUnit_exampleW0 θ)

/-- **Positive definiteness of $\Phi_1(e^{j\vartheta})$ in Section IV** (`optMEDF.tex:314`):
for every $\vartheta \in \mathbb{R}^2$, `(examplePhi1 θ).PosDef` holds. -/
theorem posDef_examplePhi1 (θ : Fin 2 → ℝ) : (examplePhi1 θ).PosDef :=
  posDef_spectralFactorDensity (isUnit_exampleW1 θ)

private theorem norm_rho_exp (r : ℝ) :
    ‖(exampleRho : ℂ) * Complex.exp (Complex.I * (r : ℂ))‖ ≤ exampleRho := by
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_exp_I_mul_real, mul_one,
    abs_of_pos (by rw [exampleRho_def]; norm_num)]

private theorem norm_exampleAlpha0 (k : Fin 2) : ‖exampleAlpha0 k‖ ≤ exampleRho := by
  fin_cases k
  · simpa [exampleAlpha0] using norm_rho_exp (Real.pi / 2)
  · simpa [exampleAlpha0] using norm_rho_exp (Real.pi / 2)

private theorem norm_exampleBeta0 (k : Fin 2) : ‖exampleBeta0 k‖ ≤ exampleRho := by
  fin_cases k
  · simpa [exampleBeta0] using norm_rho_exp (Real.pi / 3)
  · simpa [exampleBeta0] using norm_rho_exp (3 * Real.pi / 4)

private theorem norm_exampleGamma0 (k : Fin 2) : ‖exampleGamma0 k‖ ≤ exampleRho := by
  fin_cases k
  · simpa [exampleGamma0] using norm_rho_exp (3 * Real.pi / 4)
  · simpa [exampleGamma0] using norm_rho_exp (Real.pi / 3)

private theorem norm_exampleAlpha1 (k : Fin 2) : ‖exampleAlpha1 k‖ ≤ exampleRho := by
  fin_cases k
  · simpa [exampleAlpha1] using norm_rho_exp (3 * Real.pi / 4)
  · simpa [exampleAlpha1] using norm_rho_exp (Real.pi / 2)

private theorem norm_exampleBeta1 (k : Fin 2) : ‖exampleBeta1 k‖ ≤ exampleRho := by
  fin_cases k
  · simpa [exampleBeta1] using norm_rho_exp (Real.pi / 2)
  · simpa [exampleBeta1] using norm_rho_exp (3 * Real.pi / 4)

private theorem norm_exampleGamma1 (k : Fin 2) : ‖exampleGamma1 k‖ ≤ exampleRho := by
  fin_cases k
  · simpa [exampleGamma1] using norm_rho_exp (3 * Real.pi / 4)
  · simpa [exampleGamma1] using norm_rho_exp Real.pi

private theorem norm_one_sub_examplePairingZInv_bounds {c : Fin 2 → ℂ}
    (hc : ∀ k : Fin 2, ‖c k‖ ≤ exampleRho) (θ : Fin 2 → ℝ) :
    (1 / 20 : ℝ) ≤ ‖1 - examplePairingZInv c θ‖ ∧ ‖1 - examplePairingZInv c θ‖ ≤ 2 := by
  have hp : ‖examplePairingZInv c θ‖ ≤ 19 / 20 := by
    rw [examplePairingZInv_def]
    calc
      ‖c 0 * Complex.exp (-Complex.I * (θ 0 : ℂ)) +
          c 1 * Complex.exp (-Complex.I * (θ 1 : ℂ))‖
        ≤ ‖c 0 * Complex.exp (-Complex.I * (θ 0 : ℂ))‖ +
            ‖c 1 * Complex.exp (-Complex.I * (θ 1 : ℂ))‖ := norm_add_le _ _
      _ = ‖c 0‖ + ‖c 1‖ := by
          rw [norm_mul, norm_mul, norm_exp_neg_I_mul_real, norm_exp_neg_I_mul_real,
            mul_one, mul_one]
      _ ≤ exampleRho + exampleRho := add_le_add (hc 0) (hc 1)
      _ = 19 / 20 := by rw [exampleRho_def]; norm_num
  constructor
  · have htri : (1 : ℝ) - ‖examplePairingZInv c θ‖ ≤ ‖1 - examplePairingZInv c θ‖ := by
      have h := norm_sub_norm_le (1 : ℂ) (examplePairingZInv c θ)
      simpa using h
    linarith
  · calc
      ‖1 - examplePairingZInv c θ‖
        ≤ ‖(1 : ℂ)‖ + ‖examplePairingZInv c θ‖ := norm_sub_le _ _
      _ ≤ 1 + 19 / 20 := by simp [hp]
      _ ≤ 2 := by norm_num

private theorem continuous_exampleSpectralFactor_entry {α β γ : Fin 2 → ℂ}
    (hα : ∀ k : Fin 2, ‖α k‖ ≤ exampleRho) (hβ : ∀ k : Fin 2, ‖β k‖ ≤ exampleRho)
    (hγ : ∀ k : Fin 2, ‖γ k‖ ≤ exampleRho) (i j : Fin 2) :
    Continuous (fun θ : Fin 2 → ℝ ↦ exampleSpectralFactor α β γ θ i j) := by
  have hpair : ∀ c : Fin 2 → ℂ, Continuous (fun θ : Fin 2 → ℝ ↦ 1 - examplePairingZInv c θ) := by
    intro c
    simp only [examplePairingZInv_def]
    fun_prop
  fin_cases i <;> fin_cases j
  · exact (hpair α).inv₀ fun θ ↦ one_sub_examplePairingZInv_ne_zero (hα 0) (hα 1) θ
  · exact (hpair β).inv₀ fun θ ↦ one_sub_examplePairingZInv_ne_zero (hβ 0) (hβ 1) θ
  · exact continuous_const
  · exact (hpair γ).inv₀ fun θ ↦ one_sub_examplePairingZInv_ne_zero (hγ 0) (hγ 1) θ

private theorem isBoundedCoercivePSD_exampleSpectralFactor {α β γ : Fin 2 → ℂ}
    (hα : ∀ k : Fin 2, ‖α k‖ ≤ exampleRho) (hβ : ∀ k : Fin 2, ‖β k‖ ≤ exampleRho)
    (hγ : ∀ k : Fin 2, ‖γ k‖ ≤ exampleRho) :
    IsBoundedCoercivePSD 2 (fun θ ↦ spectralFactorDensity (exampleSpectralFactor α β γ θ)) := by
  rw [isBoundedCoercivePSD_def]
  refine ⟨?_, ?_, 1 / 25600, 1600, by norm_num, by norm_num, ?_⟩
  · intro i j
    have hcont : Continuous (fun θ : Fin 2 → ℝ ↦
        spectralFactorDensity (exampleSpectralFactor α β γ θ) i j) := by
      simp only [spectralFactorDensity_def, Matrix.mul_apply, Matrix.conjTranspose_apply,
        Fin.sum_univ_two]
      refine Continuous.add ?_ ?_ <;>
        exact (continuous_exampleSpectralFactor_entry hα hβ hγ _ _).mul
          (continuous_star.comp (continuous_exampleSpectralFactor_entry hα hβ hγ _ _))
    exact hcont.continuousOn.integrableOn_compact (isCompact_torusBox 2)
  · intro θ _
    exact posDef_spectralFactorDensity
      (isUnit_exampleSpectralFactor (hα 0) (hα 1) (hγ 0) (hγ 1) θ)
  · intro θ _
    let W := exampleSpectralFactor α β γ θ
    have hW_entry : ∀ i j : Fin 2, ‖W i j‖ ≤ 20 := by
      intro i j
      have hinv_le : ∀ c : Fin 2 → ℂ, (∀ k, ‖c k‖ ≤ exampleRho) →
          ‖(1 - examplePairingZInv c θ)⁻¹‖ ≤ 20 := by
        intro c hc
        rw [norm_inv]
        have hlo := (norm_one_sub_examplePairingZInv_bounds hc θ).1
        rw [inv_le_comm₀ (by linarith) (by norm_num)]
        linarith
      fin_cases i <;> fin_cases j
      · exact hinv_le α hα
      · exact hinv_le β hβ
      · simp [W, exampleSpectralFactor]
      · exact hinv_le γ hγ
    have hstar_quad : ∀ (A : Matrix (Fin 2) (Fin 2) ℂ) (v : Fin 2 → ℂ),
        star v ⬝ᵥ ((A * Aᴴ) *ᵥ v) = star (Aᴴ *ᵥ v) ⬝ᵥ (Aᴴ *ᵥ v) := by
      intro A v
      simp only [Matrix.mulVec, dotProduct, Matrix.mul_apply, Matrix.conjTranspose_apply,
        Fin.sum_univ_two, Pi.star_apply, star_add, star_mul', star_star]
      ring
    have hdot_re : ∀ u : Fin 2 → ℂ, (star u ⬝ᵥ u).re = ‖u 0‖ ^ 2 + ‖u 1‖ ^ 2 := by
      intro u
      simp only [dotProduct, Fin.sum_univ_two, Pi.star_apply, Complex.star_def,
        Complex.add_re, Complex.mul_re, Complex.conj_re, Complex.conj_im, Complex.normSq_apply,
        ← Complex.normSq_eq_norm_sq]
      ring
    have hdot_im : ∀ u : Fin 2 → ℂ, (star u ⬝ᵥ u).im = 0 := by
      intro u
      simp only [dotProduct, Fin.sum_univ_two, Pi.star_apply, Complex.star_def,
        Complex.add_im, Complex.mul_im, Complex.conj_re, Complex.conj_im]
      ring
    have hquad_bound : ∀ (A : Matrix (Fin 2) (Fin 2) ℂ) (K : ℝ),
        (∀ i j : Fin 2, ‖A i j‖ ≤ K) →
        ∀ v : Fin 2 → ℂ,
          (star v ⬝ᵥ ((A * Aᴴ) *ᵥ v)).re ≤ (4 * K ^ 2) * (star v ⬝ᵥ v).re := by
      intro A K hA v
      rw [hstar_quad A v, hdot_re, hdot_re]
      have hcoord : ∀ k : Fin 2, ‖(Aᴴ *ᵥ v) k‖ ^ 2 ≤ 2 * K ^ 2 * (‖v 0‖ ^ 2 + ‖v 1‖ ^ 2) := by
        intro k
        have h1 : ‖(Aᴴ *ᵥ v) k‖ ≤ K * (‖v 0‖ + ‖v 1‖) := by
          simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.conjTranspose_apply]
          calc
            ‖star (A 0 k) * v 0 + star (A 1 k) * v 1‖
              ≤ ‖star (A 0 k) * v 0‖ + ‖star (A 1 k) * v 1‖ := norm_add_le _ _
            _ = ‖A 0 k‖ * ‖v 0‖ + ‖A 1 k‖ * ‖v 1‖ := by simp
            _ ≤ K * ‖v 0‖ + K * ‖v 1‖ :=
                add_le_add (mul_le_mul_of_nonneg_right (hA 0 k) (norm_nonneg _))
                  (mul_le_mul_of_nonneg_right (hA 1 k) (norm_nonneg _))
            _ = K * (‖v 0‖ + ‖v 1‖) := by ring
        have h2 : ‖(Aᴴ *ᵥ v) k‖ ^ 2 ≤ (K * (‖v 0‖ + ‖v 1‖)) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) h1 2
        have h3 : (‖v 0‖ + ‖v 1‖) ^ 2 ≤ 2 * (‖v 0‖ ^ 2 + ‖v 1‖ ^ 2) := by
          nlinarith [sq_nonneg (‖v 0‖ - ‖v 1‖)]
        nlinarith [sq_nonneg K]
      linarith [hcoord 0, hcoord 1]
    have hupper : spectralFactorDensity W ≤ ((1600 : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
      refine sub_nonneg.mp (Matrix.nonneg_iff_posSemidef.mpr ?_)
      have hsmul_eq :
          ((1600 : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) =
            (1600 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
        ext i j; simp [Complex.real_smul]
      refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun v ↦ ?_
      · rw [hsmul_eq]
        exact (Matrix.PosSemidef.one.smul (show (0 : ℝ) ≤ 1600 by norm_num)).isHermitian.sub
          (posSemidef_spectralFactorDensity W).isHermitian
      · rw [Matrix.sub_mulVec, dotProduct_sub, Matrix.smul_mulVec, dotProduct_smul,
          Matrix.one_mulVec, smul_eq_mul, spectralFactorDensity_def]
        have h1 : (star v ⬝ᵥ ((W * Wᴴ) *ᵥ v)).re ≤ 1600 * (star v ⬝ᵥ v).re := by
          simpa [show (4 * (20 : ℝ) ^ 2) = 1600 by norm_num] using
            hquad_bound W 20 hW_entry v
        rw [Complex.nonneg_iff]
        refine ⟨?_, ?_⟩
        · simp only [Complex.sub_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
            zero_mul, sub_zero]
          exact sub_nonneg.mpr h1
        · have h2im : (star v ⬝ᵥ ((W * Wᴴ) *ᵥ v)).im = 0 := by
            rw [hstar_quad]; exact hdot_im _
          simp only [Complex.sub_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
            zero_mul, add_zero, hdot_im v, h2im, mul_zero, sub_self]
    have hlower :
        ((1 / 25600 : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) ≤ spectralFactorDensity W := by
      let a := 1 - examplePairingZInv α θ
      let b := 1 - examplePairingZInv β θ
      let g := 1 - examplePairingZInv γ θ
      let M : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of ![![a, -(a * g / b)], ![0, g]]
      have ha0 : a ≠ 0 := one_sub_examplePairingZInv_ne_zero (hα 0) (hα 1) θ
      have hb0 : b ≠ 0 := one_sub_examplePairingZInv_ne_zero (hβ 0) (hβ 1) θ
      have hg0 : g ≠ 0 := one_sub_examplePairingZInv_ne_zero (hγ 0) (hγ 1) θ
      have hM_entry : ∀ i j : Fin 2, ‖M i j‖ ≤ 80 := by
        intro i j
        have ha_hi : ‖a‖ ≤ 2 := (norm_one_sub_examplePairingZInv_bounds hα θ).2
        have hb_lo : 1 / 20 ≤ ‖b‖ := (norm_one_sub_examplePairingZInv_bounds hβ θ).1
        have hg_hi : ‖g‖ ≤ 2 := (norm_one_sub_examplePairingZInv_bounds hγ θ).2
        fin_cases i <;> fin_cases j
        · change ‖a‖ ≤ 80; linarith
        · change ‖-(a * g / b)‖ ≤ 80
          rw [norm_neg, norm_div, norm_mul]
          have hnum : ‖a‖ * ‖g‖ ≤ 4 := by
            nlinarith [norm_nonneg a, norm_nonneg g]
          rw [div_le_iff₀ (by linarith)]
          linarith
        · change ‖(0 : ℂ)‖ ≤ 80; simp
        · change ‖g‖ ≤ 80; linarith
      refine sub_nonneg.mp (Matrix.nonneg_iff_posSemidef.mpr ?_)
      have hsmul_eq :
          ((1 / 25600 : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) =
            (1 / 25600 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
        ext i j; simp [Complex.real_smul]
      refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun v ↦ ?_
      · rw [hsmul_eq]
        exact (posSemidef_spectralFactorDensity W).isHermitian.sub
          (Matrix.PosSemidef.one.smul (show (0 : ℝ) ≤ 1 / 25600 by norm_num)).isHermitian
      · rw [Matrix.sub_mulVec, dotProduct_sub, Matrix.smul_mulVec, dotProduct_smul,
          Matrix.one_mulVec, smul_eq_mul, spectralFactorDensity_def]
        have hW_v : (1 / 25600 : ℝ) * (star v ⬝ᵥ v).re ≤ (star v ⬝ᵥ ((W * Wᴴ) *ᵥ v)).re := by
          have hWM : W * M = 1 := by
            ext i j
            fin_cases i <;> fin_cases j <;>
              simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply, ↓reduceIte,
                Fin.mk.injEq, zero_ne_one, one_ne_zero]
            · change a⁻¹ * a + b⁻¹ * 0 = 1
              rw [mul_zero, add_zero, inv_mul_cancel₀ ha0]
            · change a⁻¹ * (-(a * g / b)) + b⁻¹ * g = 0
              field_simp [ha0, hb0]
              ring
            · change 0 * a + g⁻¹ * 0 = 0
              ring
            · change 0 * (-(a * g / b)) + g⁻¹ * g = 1
              rw [zero_mul, zero_add, inv_mul_cancel₀ hg0]
          have hv_eq : Mᴴ *ᵥ (Wᴴ *ᵥ v) = v := by
            rw [Matrix.mulVec_mulVec, ← Matrix.conjTranspose_mul, hWM,
              Matrix.conjTranspose_one, Matrix.one_mulVec]
          have hstep2 := hquad_bound M 80 hM_entry (Wᴴ *ᵥ v)
          rw [hstar_quad M (Wᴴ *ᵥ v), hv_eq, ← hstar_quad W v] at hstep2
          linarith
        rw [Complex.nonneg_iff]
        refine ⟨?_, ?_⟩
        · simp only [Complex.sub_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
            zero_mul, sub_zero]
          exact sub_nonneg.mpr hW_v
        · have h2im : (star v ⬝ᵥ ((W * Wᴴ) *ᵥ v)).im = 0 := by
            rw [hstar_quad]; exact hdot_im _
          simp only [Complex.sub_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
            zero_mul, add_zero, hdot_im v, h2im, mul_zero, sub_self]
    exact ⟨hlower, hupper⟩

/-- **Membership of $\Phi_0$ in $\mathcal{S}_2^+(\mathbb{T}^2)$** (`optMEDF.tex:213, 314`). -/
theorem isBoundedCoercivePSD_examplePhi0 : IsBoundedCoercivePSD 2 examplePhi0 :=
  isBoundedCoercivePSD_exampleSpectralFactor norm_exampleAlpha0 norm_exampleBeta0 norm_exampleGamma0

/-- **Membership of $\Phi_1$ in $\mathcal{S}_2^+(\mathbb{T}^2)$** (`optMEDF.tex:213, 314`). -/
theorem isBoundedCoercivePSD_examplePhi1 : IsBoundedCoercivePSD 2 examplePhi1 :=
  isBoundedCoercivePSD_exampleSpectralFactor norm_exampleAlpha1 norm_exampleBeta1 norm_exampleGamma1

/-- Integrability of the $\Omega$-weighted Hellinger distance integrand on $\mathbb{T}^2$ for the
concrete $d = 2, m = 2$ example. -/
theorem integrableOn_example_weightedHellinger :
    IntegrableOn
      (fun θ ↦ matrixWeightedHellingerDistSq exampleOmega (examplePhi0 θ) (examplePhi1 θ))
      (TorusBox 2) :=
  integrableOn_matrixWeightedHellingerDistSq_of_isBoundedCoercivePSD
    isBoundedCoercivePSD_exampleOmega
    isBoundedCoercivePSD_examplePhi0
    isBoundedCoercivePSD_examplePhi1

/-- Intended-domain joint non-vacuity witness for the $d = 2, m = 2$ example.
At every frequency $\vartheta \in \mathbb{T}^2$, the spectral densities $\Phi_0(\vartheta),
\Phi_1(\vartheta)$ and weight matrix $\Omega$ are jointly positive definite, their all-pass factor
$U_\Omega(\vartheta)$ is unitary, and the spectral geodesic $\Phi_\tau(\vartheta)$ connects
$\Phi_0(\vartheta)$ at $\tau = 0$ to $\Phi_1(\vartheta)$ at $\tau = 1$ while staying positive
definite and satisfying the weighted Euclidean identity. -/
theorem section_4_example_geodesic_properties (θ : Fin 2 → ℝ) :
    exampleOmega.PosDef ∧
      (examplePhi0 θ).PosDef ∧
      (examplePhi1 θ).PosDef ∧
      allPassFactor exampleOmega (examplePhi0 θ) (examplePhi1 θ) ∈
        Matrix.unitaryGroup (Fin 2) ℂ ∧
      spectralGeodesic exampleOmega (examplePhi0 θ) (examplePhi1 θ) 0 = examplePhi0 θ ∧
      spectralGeodesic exampleOmega (examplePhi0 θ) (examplePhi1 θ) 1 = examplePhi1 θ ∧
      (∀ τ ∈ Set.Icc (0 : ℝ) 1,
        (spectralGeodesic exampleOmega (examplePhi0 θ) (examplePhi1 θ) τ).PosDef) ∧
      matrixWeightedHellingerDistSq exampleOmega (examplePhi0 θ) (examplePhi1 θ) =
        matrixWeightedNormSq exampleOmega
          (CFC.sqrt (examplePhi0 θ) -
            CFC.sqrt (examplePhi1 θ) *
              allPassFactor exampleOmega (examplePhi0 θ) (examplePhi1 θ)) :=
  ⟨posDef_exampleOmega,
    posDef_examplePhi0 θ,
    posDef_examplePhi1 θ,
    allPassFactor_mem_unitaryGroup posDef_exampleOmega (posDef_examplePhi0 θ)
      (posDef_examplePhi1 θ),
    spectralGeodesic_zero exampleOmega (posDef_examplePhi0 θ).posSemidef (examplePhi1 θ),
    spectralGeodesic_one posDef_exampleOmega (posDef_examplePhi0 θ) (posDef_examplePhi1 θ),
    fun _ hτ ↦ posDef_spectralGeodesic posDef_exampleOmega (posDef_examplePhi0 θ)
      (posDef_examplePhi1 θ) hτ.1 hτ.2,
    matrixWeightedHellingerDistSq_eq_matrixWeightedNormSq
      posDef_exampleOmega (posDef_examplePhi0 θ) (posDef_examplePhi1 θ)⟩

/-- Joint aperiodic non-vacuity witness on the $d = 2, m = 2$ rational spectral densities:
$\Omega, \Phi_0, \Phi_1 \in \mathcal{S}_2^+(\mathbb{T}^2)$ and the weighted optimal transport
infimum equals `aperiodicWeightedHellingerDistSq 2 (fun _ ↦ exampleOmega) examplePhi0 examplePhi1`.
-/
theorem section_4_example_aperiodic_nonvacuity :
    IsBoundedCoercivePSD 2 (fun _ ↦ exampleOmega) ∧
      IsBoundedCoercivePSD 2 examplePhi0 ∧
      IsBoundedCoercivePSD 2 examplePhi1 ∧
      sInf
        {r : ℝ | ∃ Φxy : (Fin 2 → ℝ) → Matrix (Fin 2) (Fin 2) ℂ,
          IsAdmissibleAperiodicCrossPSD 2 (fun _ ↦ exampleOmega) examplePhi0 examplePhi1 Φxy ∧
            r = aperiodicWeightedOtpCost 2 (fun _ ↦ exampleOmega) examplePhi0 examplePhi1 Φxy} =
        aperiodicWeightedHellingerDistSq 2 (fun _ ↦ exampleOmega) examplePhi0 examplePhi1 :=
  ⟨isBoundedCoercivePSD_exampleOmega,
    isBoundedCoercivePSD_examplePhi0,
    isBoundedCoercivePSD_examplePhi1,
    prop_2_hellinger_weighted isBoundedCoercivePSD_exampleOmega
      isBoundedCoercivePSD_examplePhi0 isBoundedCoercivePSD_examplePhi1⟩

end TwoDimensionalExample

/-! ### 2. Section V: The General Elliptical Case (``, `optMEDF.tex:332-336`) -/

section GeneralEllipticalCase

/-- Admissibility of a bounded and coercive joint power spectral density
$\Phi \in \mathcal{S}_{2m}^+(\mathbb{T}^d)$ of a zero-mean elliptical stationary random field
$[x^T \; y^T]^T$ with prescribed marginal spectral densities $\Phi_x, \Phi_y$. -/
def IsEllipticalAperiodicJointPSD {m : Type*} [DecidableEq m] (d : ℕ)
    (Φx Φy : (Fin d → ℝ) → Matrix m m ℂ)
    (Φ : (Fin d → ℝ) → Matrix (m ⊕ m) (m ⊕ m) ℂ) : Prop :=
  IsBoundedCoercivePSD d Φ ∧
    ∀ θ ∈ TorusBox d, (Φ θ).toBlocks₁₁ = Φx θ ∧ (Φ θ).toBlocks₂₂ = Φy θ

/-- Definitional expansion of `IsEllipticalAperiodicJointPSD`. -/
theorem isEllipticalAperiodicJointPSD_def {m : Type*} [DecidableEq m] (d : ℕ)
    (Φx Φy : (Fin d → ℝ) → Matrix m m ℂ)
    (Φ : (Fin d → ℝ) → Matrix (m ⊕ m) (m ⊕ m) ℂ) :
    IsEllipticalAperiodicJointPSD d Φx Φy Φ =
      (IsBoundedCoercivePSD d Φ ∧
        ∀ θ ∈ TorusBox d, (Φ θ).toBlocks₁₁ = Φx θ ∧ (Φ θ).toBlocks₂₂ = Φy θ) := by rfl

/-- Admissibility of a strictly positive-definite (bounded and coercive) periodic joint power
spectral density $\Phi : \mathbb{Z}_{\mathbf{N}}^d \to
\mathbb{C}^{(m \oplus m) \times (m \oplus m)}$ of a zero-mean periodic elliptical stationary
random field $[x^T \; y^T]^T$ with prescribed marginal spectral densities $\Phi_x, \Phi_y$. -/
def IsEllipticalPeriodicJointPSD {m : Type*} {d : ℕ} (N : Fin d → ℕ)
    (Φx Φy : PeriodicGrid N → Matrix m m ℂ)
    (Φ : PeriodicGrid N → Matrix (m ⊕ m) (m ⊕ m) ℂ) : Prop :=
  ∀ ℓ : PeriodicGrid N,
    (Φ ℓ).PosDef ∧ (Φ ℓ).toBlocks₁₁ = Φx ℓ ∧ (Φ ℓ).toBlocks₂₂ = Φy ℓ

/-- Definitional expansion of `IsEllipticalPeriodicJointPSD`. -/
theorem isEllipticalPeriodicJointPSD_def {m : Type*} {d : ℕ} (N : Fin d → ℕ)
    (Φx Φy : PeriodicGrid N → Matrix m m ℂ)
    (Φ : PeriodicGrid N → Matrix (m ⊕ m) (m ⊕ m) ℂ) :
    IsEllipticalPeriodicJointPSD N Φx Φy Φ =
      (∀ ℓ : PeriodicGrid N,
        (Φ ℓ).PosDef ∧ (Φ ℓ).toBlocks₁₁ = Φx ℓ ∧ (Φ ℓ).toBlocks₂₂ = Φy ℓ) := by rfl

variable {m : Type*} [Fintype m] [DecidableEq m]

omit [Fintype m] [DecidableEq m] in
private theorem posSemidef_fromBlocks_toBlocks₁₂ {Φx Φy : Matrix m m ℂ}
    {M : Matrix (m ⊕ m) (m ⊕ m) ℂ}
    (hM : M.PosSemidef) (h11 : M.toBlocks₁₁ = Φx) (h22 : M.toBlocks₂₂ = Φy) :
    IsAdmissibleCrossPSD Φx Φy M.toBlocks₁₂ := by
  rw [isAdmissibleCrossPSD_iff]
  have h21 : M.toBlocks₂₁ = (M.toBlocks₁₂)ᴴ := by
    have hH := hM.isHermitian
    rw [← Matrix.fromBlocks_toBlocks M, Matrix.isHermitian_fromBlocks_iff] at hH
    exact hH.2.1.symm
  have hfb : Matrix.fromBlocks Φx M.toBlocks₁₂ (M.toBlocks₁₂)ᴴ Φy = M := by
    rw [← h11, ← h22, ← h21, Matrix.fromBlocks_toBlocks]
  rwa [hfb]

private theorem norm_entry_le_of_posSemidef_le_smul_one {n : Type*} [Finite n] [DecidableEq n]
    {M : Matrix n n ℂ} {K : ℝ}
    (hM : M.PosSemidef) (hle : M ≤ (K : ℂ) • (1 : Matrix n n ℂ)) (i j : n) :
    ‖M i j‖ ≤ K := by
  cases nonempty_fintype n
  have hdiag : ∀ k : n, 0 ≤ (M k k).re ∧ (M k k).im = 0 ∧ (M k k).re ≤ K := by
    intro k
    have h0 := Complex.nonneg_iff.mp (hM.diag_nonneg (i := k))
    have hsub : ((K : ℂ) • (1 : Matrix n n ℂ) - M).PosSemidef :=
      Matrix.nonneg_iff_posSemidef.mp (sub_nonneg.mpr hle)
    have h1 := (Complex.nonneg_iff.mp (hsub.diag_nonneg (i := k))).1
    simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one,
      Complex.sub_re, Complex.ofReal_re] at h1
    exact ⟨h0.1, h0.2.symm, by linarith⟩
  have hK : 0 ≤ K := le_trans (hdiag i).1 (hdiag i).2.2
  by_cases hij : i = j
  · subst hij
    have hre := (hdiag i).1
    have him := (hdiag i).2.1
    have hle' := (hdiag i).2.2
    have heq : M i i = ((M i i).re : ℂ) := Complex.ext rfl (by simp [him])
    rw [heq, Complex.norm_real, Real.norm_of_nonneg hre]
    exact hle'
  · by_cases hzero : M i j = 0
    · simpa [hzero] using hK
    · have hnorm_pos : 0 < ‖M i j‖ := norm_pos_iff.mpr hzero
      let u : ℂ := -star (M i j) / (‖M i j‖ : ℂ)
      have hu_norm : ‖u‖ = 1 := by
        dsimp [u]
        rw [norm_div, norm_neg, Complex.norm_conj, Complex.norm_real,
          Real.norm_of_nonneg hnorm_pos.le, div_self hnorm_pos.ne']
      have hsu : star u * u = 1 := by
        have h1 : star u * u = ((‖u‖ : ℝ) : ℂ) ^ 2 := by
          rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
          push_cast; rfl
        rw [h1, hu_norm]; norm_num
      have hMiju : M i j * u = (-(‖M i j‖ : ℝ) : ℂ) := by
        dsimp [u]
        rw [mul_div_assoc', mul_neg, Complex.mul_conj, Complex.normSq_eq_norm_sq, sq]
        have hne : (‖M i j‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hnorm_pos.ne'
        push_cast
        field_simp [hne]
      let v : n → ℂ := Pi.single i (1 : ℂ) + Pi.single j u
      have hquad := (Complex.nonneg_iff.mp
        ((Matrix.posSemidef_iff_dotProduct_mulVec.mp hM).2 v)).1
      have hji : M j i = star (M i j) := by
        have h := congrFun (congrFun hM.isHermitian.eq j) i
        simpa [Matrix.conjTranspose_apply] using h.symm
      have hexp :
          star v ⬝ᵥ M.mulVec v =
            M i i + M i j * u + star (M i j * u) + star u * M j j * u := by
        have hmul : ∀ k : n, M.mulVec v k = M k i + M k j * u := by
          intro k
          simp [v, Matrix.mulVec, dotProduct, mul_add, Finset.sum_add_distrib, Pi.single_apply]
        have hdot :
            star v ⬝ᵥ M.mulVec v =
              (M.mulVec v i) + star u * (M.mulVec v j) := by
          have hsv : star v = Pi.single i (1 : ℂ) + Pi.single j (star u) := by
            ext k
            simp [v, Pi.single_apply]
            split_ifs <;> simp
          rw [hsv]
          simp [dotProduct, add_mul, Finset.sum_add_distrib, Pi.single_apply]
        rw [hdot, hmul i, hmul j, hji]
        simp only [star_mul]
        ring
      rw [hexp] at hquad
      have hre_Miju : (M i j * u).re = -‖M i j‖ := by rw [hMiju]; simp
      have hre_star : (star (M i j * u)).re = -‖M i j‖ := by
        rw [Complex.star_def, Complex.conj_re, hre_Miju]
      have hre_jj : (star u * M j j * u).re = (M j j).re := by
        have : star u * M j j * u = (star u * u) * M j j := by ring
        rw [this, hsu, one_mul]
      simp only [Complex.add_re, hre_Miju, hre_star, hre_jj] at hquad
      linarith [(hdiag i).2.2, (hdiag j).2.2]

omit [Fintype m] [DecidableEq m] in
private theorem posDef_fromBlocks_diag [Finite m] {A D : Matrix m m ℂ}
    (hA : A.PosDef) (hD : D.PosDef) :
    (Matrix.fromBlocks A (0 : Matrix m m ℂ) 0 D).PosDef := by
  cases nonempty_fintype m
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨?_, fun v hv ↦ ?_⟩
  · rw [Matrix.isHermitian_fromBlocks_iff]
    exact ⟨hA.isHermitian, by simp, by simp, hD.isHermitian⟩
  · let x : m → ℂ := v ∘ Sum.inl
    let y : m → ℂ := v ∘ Sum.inr
    have hv_eq : v = Sum.elim x y := by
      ext k; cases k <;> rfl
    rw [hv_eq, Matrix.star_sumElim_dotProduct_fromBlocks_mulVec]
    simp only [Matrix.zero_mulVec, dotProduct_zero, add_zero]
    have hx_nn : 0 ≤ star x ⬝ᵥ A.mulVec x :=
      (Matrix.posSemidef_iff_dotProduct_mulVec.mp hA.posSemidef).2 x
    have hy_nn : 0 ≤ star y ⬝ᵥ D.mulVec y :=
      (Matrix.posSemidef_iff_dotProduct_mulVec.mp hD.posSemidef).2 y
    by_cases hx0 : x = 0
    · have hy0 : y ≠ 0 := by
        intro hy0
        apply hv
        rw [hv_eq, hx0, hy0]
        ext k; cases k <;> rfl
      have hy_pos : 0 < star y ⬝ᵥ D.mulVec y :=
        (Matrix.posDef_iff_dotProduct_mulVec.mp hD).2 hy0
      exact add_pos_of_nonneg_of_pos hx_nn hy_pos
    · have hx_pos : 0 < star x ⬝ᵥ A.mulVec x :=
        (Matrix.posDef_iff_dotProduct_mulVec.mp hA).2 hx0
      exact add_pos_of_pos_of_nonneg hx_pos hy_nn

omit [Fintype m] [DecidableEq m] in
private theorem posSemidef_fromBlocks_diag [Finite m] {A D : Matrix m m ℂ}
    (hA : A.PosSemidef) (hD : D.PosSemidef) :
    (Matrix.fromBlocks A (0 : Matrix m m ℂ) 0 D).PosSemidef := by
  cases nonempty_fintype m
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨?_, fun v ↦ ?_⟩
  · rw [Matrix.isHermitian_fromBlocks_iff]
    exact ⟨hA.isHermitian, by simp, by simp, hD.isHermitian⟩
  · let x : m → ℂ := v ∘ Sum.inl
    let y : m → ℂ := v ∘ Sum.inr
    have hv_eq : v = Sum.elim x y := by ext k; cases k <;> rfl
    rw [hv_eq, Matrix.star_sumElim_dotProduct_fromBlocks_mulVec]
    simp only [Matrix.zero_mulVec, dotProduct_zero, add_zero]
    exact add_nonneg ((Matrix.posSemidef_iff_dotProduct_mulVec.mp hA).2 x)
      ((Matrix.posSemidef_iff_dotProduct_mulVec.mp hD).2 y)

omit [Fintype m] [DecidableEq m] in
private theorem posSemidef_fromBlocks_neg_offdiag [Finite m] {A B D : Matrix m m ℂ}
    (hM : (Matrix.fromBlocks A B Bᴴ D).PosSemidef) :
    (Matrix.fromBlocks A (-B) (-B)ᴴ D).PosSemidef := by
  cases nonempty_fintype m
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨?_, fun v ↦ ?_⟩
  · have hH := hM.isHermitian
    rw [Matrix.isHermitian_fromBlocks_iff] at hH ⊢
    exact ⟨hH.1, by simp, by simp, hH.2.2.2⟩
  · let x : m → ℂ := v ∘ Sum.inl
    let y : m → ℂ := v ∘ Sum.inr
    have hv_eq : v = Sum.elim x y := by ext k; cases k <;> rfl
    have hq := (Matrix.posSemidef_iff_dotProduct_mulVec.mp hM).2 (Sum.elim x (-y))
    rw [Matrix.star_sumElim_dotProduct_fromBlocks_mulVec] at hq
    rw [hv_eq, Matrix.star_sumElim_dotProduct_fromBlocks_mulVec]
    have heq :
        star x ⬝ᵥ A.mulVec x + star x ⬝ᵥ (-B).mulVec y +
            star y ⬝ᵥ (-B)ᴴ.mulVec x + star y ⬝ᵥ D.mulVec y =
          star x ⬝ᵥ A.mulVec x + star x ⬝ᵥ B.mulVec (-y) +
            star (-y) ⬝ᵥ Bᴴ.mulVec x + star (-y) ⬝ᵥ D.mulVec (-y) := by
      simp only [Matrix.neg_mulVec, dotProduct_neg, Matrix.mulVec_neg, Matrix.conjTranspose_neg,
        star_neg, neg_dotProduct, neg_neg]
    rwa [heq]

omit [Fintype m] [DecidableEq m] in
private theorem fromBlocks_smul_eq_convex (A B D : Matrix m m ℂ) (ε : ℝ) :
    Matrix.fromBlocks A (((1 - ε : ℝ) : ℂ) • B) ((((1 - ε : ℝ) : ℂ) • B)ᴴ) D =
      (1 - ε : ℝ) • Matrix.fromBlocks A B Bᴴ D +
        (ε : ℝ) • Matrix.fromBlocks A (0 : Matrix m m ℂ) 0 D := by
  ext i j
  cases i <;> cases j <;>
    simp [Matrix.fromBlocks, Complex.real_smul, Complex.conj_ofReal] <;> ring

omit [Fintype m] [DecidableEq m] in
private theorem posDef_fromBlocks_smul_of_posSemidef [Finite m]
    {Φx Φy B : Matrix m m ℂ} {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1)
    (hΦx : Φx.PosDef) (hΦy : Φy.PosDef)
    (hM : (Matrix.fromBlocks Φx B Bᴴ Φy).PosSemidef) :
    (Matrix.fromBlocks Φx (((1 - ε : ℝ) : ℂ) • B) ((((1 - ε : ℝ) : ℂ) • B)ᴴ) Φy).PosDef := by
  rw [fromBlocks_smul_eq_convex, add_comm]
  exact ((posDef_fromBlocks_diag hΦx hΦy).smul hε0).add_posSemidef
    (hM.smul (show (0 : ℝ) ≤ 1 - ε by linarith))

omit [DecidableEq m] in
private theorem matrixWeightedOtpCost_smul_one_sub
    (Ω Φx Φy B : Matrix m m ℂ) (ε : ℝ) :
    matrixWeightedOtpCost Ω Φx Φy (((1 - ε : ℝ) : ℂ) • B) =
      (1 - ε) * matrixWeightedOtpCost Ω Φx Φy B + ε * (Ω * Φx + Ω * Φy).trace.re := by
  have hconj : ((((1 - ε : ℝ) : ℂ) • B)ᴴ) = ((1 - ε : ℝ) : ℂ) • Bᴴ := by
    rw [Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal]
  rw [matrixWeightedOtpCost_def, matrixWeightedOtpCost_def, hconj, RCLike.re_eq_complex_re]
  have hlin :
      Ω * (Φx + Φy - ((1 - ε : ℝ) : ℂ) • B - ((1 - ε : ℝ) : ℂ) • Bᴴ) =
        (Ω * Φx + Ω * Φy) - ((1 - ε : ℝ) : ℂ) • (Ω * B + Ω * Bᴴ) := by
    simp only [mul_sub, mul_add, Matrix.mul_smul, smul_add]
    abel
  have hlin0 :
      Ω * (Φx + Φy - B - Bᴴ) = (Ω * Φx + Ω * Φy) - (Ω * B + Ω * Bᴴ) := by
    simp only [mul_sub, mul_add]
    abel
  rw [hlin, hlin0, Matrix.trace_sub, Matrix.trace_sub, Matrix.trace_smul, smul_eq_mul,
    Complex.sub_re, Complex.sub_re, Complex.re_ofReal_mul]
  ring

omit [DecidableEq m] in
private theorem aemeasurable_matrix_mul_ell {d : ℕ} {A B : (Fin d → ℝ) → Matrix m m ℂ}
    (hA : AEMeasurable A (volume.restrict (TorusBox d)))
    (hB : AEMeasurable B (volume.restrict (TorusBox d))) :
    AEMeasurable (fun θ ↦ A θ * B θ) (volume.restrict (TorusBox d)) := by
  refine AEMeasurable.of_eval fun i ↦ AEMeasurable.of_eval fun j ↦ ?_
  have heq : (fun θ ↦ (A θ * B θ) i j) = fun θ ↦ ∑ k : m, A θ i k * B θ k j := by
    funext θ; simp [Matrix.mul_apply]
  rw [heq]
  exact Finset.aemeasurable_fun_sum _ fun k _ ↦
    (((measurable_pi_apply k).comp (measurable_pi_apply i)).comp_aemeasurable hA).mul
      (((measurable_pi_apply j).comp (measurable_pi_apply k)).comp_aemeasurable hB)

private theorem aemeasurable_optimalCrossMatrix {d : ℕ}
    {Ω Φx Φy : (Fin d → ℝ) → Matrix m m ℂ}
    (hΩ : IsBoundedCoercivePSD d Ω)
    (hΦx : IsBoundedCoercivePSD d Φx)
    (hΦy : IsBoundedCoercivePSD d Φy) :
    AEMeasurable (fun θ ↦ optimalCrossMatrix (Ω θ) (Φx θ) (Φy θ))
      (volume.restrict (TorusBox d)) := by
  have hmeas_mat : ∀ A : (Fin d → ℝ) → Matrix m m ℂ,
      (∀ i j : m, IntegrableOn (fun θ ↦ A θ i j) (TorusBox d)) →
      AEMeasurable A (volume.restrict (TorusBox d)) := fun A hA ↦
    AEMeasurable.of_eval fun i ↦
      AEMeasurable.of_eval fun j ↦ (hA i j).aestronglyMeasurable.aemeasurable
  have hmeas_Ω := hmeas_mat Ω ((isBoundedCoercivePSD_def d Ω).mp hΩ).1
  have hmeas_Φx := hmeas_mat Φx ((isBoundedCoercivePSD_def d Φx).mp hΦx).1
  have hmeas_Φy := hmeas_mat Φy ((isBoundedCoercivePSD_def d Φy).mp hΦy).1
  have hmeas_sqrtΦy :
      AEMeasurable (fun θ ↦ CFC.sqrt (Φy θ)) (volume.restrict (TorusBox d)) :=
    Matrix.measurable_cfc_sqrt.comp_aemeasurable hmeas_Φy
  have hmeas_pinvΩ :
      AEMeasurable (fun θ ↦ (Ω θ).hermitianPseudoInverse) (volume.restrict (TorusBox d)) :=
    Matrix.measurable_hermitianPseudoInverse.comp_aemeasurable hmeas_Ω
  have hmeas_pinvSqrtΦy :
      AEMeasurable (fun θ ↦ (CFC.sqrt (Φy θ)).hermitianPseudoInverse)
        (volume.restrict (TorusBox d)) :=
    Matrix.measurable_hermitianPseudoInverse.comp_aemeasurable hmeas_sqrtΦy
  have hmeas_sw :
      AEMeasurable (fun θ ↦ weightedSandwich (Ω θ) (Φx θ) (Φy θ))
        (volume.restrict (TorusBox d)) := by
    have h1 := aemeasurable_matrix_mul_ell hmeas_sqrtΦy hmeas_Ω
    have h2 := aemeasurable_matrix_mul_ell h1 hmeas_Φx
    have h3 := aemeasurable_matrix_mul_ell h2 hmeas_Ω
    simpa only [weightedSandwich_def] using aemeasurable_matrix_mul_ell h3 hmeas_sqrtΦy
  have hmeas_sqrtSw :
      AEMeasurable (fun θ ↦ CFC.sqrt (weightedSandwich (Ω θ) (Φx θ) (Φy θ)))
        (volume.restrict (TorusBox d)) :=
    Matrix.measurable_cfc_sqrt.comp_aemeasurable hmeas_sw
  have hmeas_rhs :
      AEMeasurable
        (fun θ ↦ (Ω θ).hermitianPseudoInverse * (CFC.sqrt (Φy θ)).hermitianPseudoInverse *
          CFC.sqrt (weightedSandwich (Ω θ) (Φx θ) (Φy θ)) * CFC.sqrt (Φy θ))
        (volume.restrict (TorusBox d)) :=
    aemeasurable_matrix_mul_ell
      (aemeasurable_matrix_mul_ell
        (aemeasurable_matrix_mul_ell hmeas_pinvΩ hmeas_pinvSqrtΦy) hmeas_sqrtSw)
      hmeas_sqrtΦy
  refine hmeas_rhs.congr ?_
  filter_upwards [ae_restrict_mem (measurableSet_torusBox d)] with θ hθ
  rw [optimalCrossMatrix_def,
    Matrix.hermitianPseudoInverse_of_posDef (hΩ.posDef hθ),
    Matrix.hermitianPseudoInverse_of_posDef (posDef_cfc_sqrt_of_posDef (hΦy.posDef hθ))]

private theorem isEllipticalAperiodicJointPSD_approx {d : ℕ}
    {Ω Φx Φy : (Fin d → ℝ) → Matrix m m ℂ} {ε : ℝ}
    (hε0 : 0 < ε) (hε1 : ε < 1)
    (hΩ : IsBoundedCoercivePSD d Ω)
    (hΦx : IsBoundedCoercivePSD d Φx)
    (hΦy : IsBoundedCoercivePSD d Φy) :
    let B := fun θ ↦ ((1 - ε : ℝ) : ℂ) • optimalCrossMatrix (Ω θ) (Φx θ) (Φy θ)
    IsEllipticalAperiodicJointPSD d Φx Φy
      (fun θ ↦ Matrix.fromBlocks (Φx θ) (B θ) (B θ)ᴴ (Φy θ)) := by
  intro B
  let Φε : (Fin d → ℝ) → Matrix (m ⊕ m) (m ⊕ m) ℂ :=
    fun θ ↦ Matrix.fromBlocks (Φx θ) (B θ) (B θ)ᴴ (Φy θ)
  have hΦx_def := (isBoundedCoercivePSD_def d Φx).mp hΦx
  have hΦy_def := (isBoundedCoercivePSD_def d Φy).mp hΦy
  rcases hΦx_def.2.2 with ⟨cx, Cx, hcx, hlex, hbdx⟩
  rcases hΦy_def.2.2 with ⟨cy, Cy, hcy, hley, hbdy⟩
  let c0 : ℝ := ε * min cx cy
  let C0 : ℝ := 2 * max Cx Cy
  have hc0 : 0 < c0 := mul_pos hε0 (lt_min hcx hcy)
  have hle_c0C0 : c0 ≤ C0 := by
    have h1 : min cx cy ≤ max Cx Cy := le_trans (min_le_left _ _) (le_trans hlex (le_max_left _ _))
    have h2 : 0 ≤ max Cx Cy := le_trans (le_trans hcx.le hlex) (le_max_left _ _)
    dsimp [c0, C0]
    nlinarith
  have hbounds : ∀ θ ∈ TorusBox d,
      (Φε θ).PosDef ∧
      (c0 : ℂ) • (1 : Matrix (m ⊕ m) (m ⊕ m) ℂ) ≤ Φε θ ∧
      Φε θ ≤ (C0 : ℂ) • (1 : Matrix (m ⊕ m) (m ⊕ m) ℂ) := by
    intro θ hθ
    have hM : (Matrix.fromBlocks (Φx θ) (optimalCrossMatrix (Ω θ) (Φx θ) (Φy θ))
        (optimalCrossMatrix (Ω θ) (Φx θ) (Φy θ))ᴴ (Φy θ)).PosSemidef :=
      (isAdmissibleCrossPSD_iff _ _ _).mp
        (isAdmissibleCrossPSD_optimalCrossMatrix (hΩ.posDef hθ) (hΦx.posDef hθ) (hΦy.posDef hθ))
    have hpd : (Φε θ).PosDef :=
      posDef_fromBlocks_smul_of_posSemidef hε0 hε1 (hΦx.posDef hθ) (hΦy.posDef hθ) hM
    have hlo : (c0 : ℂ) • (1 : Matrix (m ⊕ m) (m ⊕ m) ℂ) ≤ Φε θ := by
      refine sub_nonneg.mp (Matrix.nonneg_iff_posSemidef.mpr ?_)
      have hminx : ((min cx cy : ℝ) : ℂ) • (1 : Matrix m m ℂ) ≤ Φx θ := by
        have h1 : ((min cx cy : ℝ) : ℂ) • (1 : Matrix m m ℂ) ≤ ((cx : ℝ) : ℂ) • 1 := by
          refine sub_nonneg.mp (Matrix.nonneg_iff_posSemidef.mpr ?_)
          have heq :
              ((cx : ℝ) : ℂ) • (1 : Matrix m m ℂ) - ((min cx cy : ℝ) : ℂ) • 1 =
                (cx - min cx cy : ℝ) • (1 : Matrix m m ℂ) := by
            ext i j; simp [Complex.real_smul]; ring
          rw [heq]
          exact Matrix.PosSemidef.one.smul (sub_nonneg.mpr (min_le_left _ _))
        exact le_trans h1 (hbdx θ hθ).1
      have hminy : ((min cx cy : ℝ) : ℂ) • (1 : Matrix m m ℂ) ≤ Φy θ := by
        have h1 : ((min cx cy : ℝ) : ℂ) • (1 : Matrix m m ℂ) ≤ ((cy : ℝ) : ℂ) • 1 := by
          refine sub_nonneg.mp (Matrix.nonneg_iff_posSemidef.mpr ?_)
          have heq :
              ((cy : ℝ) : ℂ) • (1 : Matrix m m ℂ) - ((min cx cy : ℝ) : ℂ) • 1 =
                (cy - min cx cy : ℝ) • (1 : Matrix m m ℂ) := by
            ext i j; simp [Complex.real_smul]; ring
          rw [heq]
          exact Matrix.PosSemidef.one.smul (sub_nonneg.mpr (min_le_right _ _))
        exact le_trans h1 (hbdy θ hθ).1
      have hdiff_eq :
          Φε θ - (c0 : ℂ) • (1 : Matrix (m ⊕ m) (m ⊕ m) ℂ) =
            (1 - ε : ℝ) • Matrix.fromBlocks (Φx θ) (optimalCrossMatrix (Ω θ) (Φx θ) (Φy θ))
                (optimalCrossMatrix (Ω θ) (Φx θ) (Φy θ))ᴴ (Φy θ) +
              (ε : ℝ) • Matrix.fromBlocks
                (Φx θ - ((min cx cy : ℝ) : ℂ) • 1) (0 : Matrix m m ℂ) 0
                (Φy θ - ((min cx cy : ℝ) : ℂ) • 1) := by
        dsimp only [Φε, B, c0]
        rw [fromBlocks_smul_eq_convex]
        ext i j
        cases i <;> cases j <;>
          simp [Matrix.fromBlocks, Matrix.one_apply, Complex.real_smul] <;>
          split_ifs <;> ring
      rw [hdiff_eq]
      exact (hM.smul (by linarith)).add
        ((posSemidef_fromBlocks_diag
          (Matrix.nonneg_iff_posSemidef.mp (sub_nonneg.mpr hminx))
          (Matrix.nonneg_iff_posSemidef.mp (sub_nonneg.mpr hminy))).smul hε0.le)
    have hhi : Φε θ ≤ (C0 : ℂ) • (1 : Matrix (m ⊕ m) (m ⊕ m) ℂ) := by
      refine sub_nonneg.mp (Matrix.nonneg_iff_posSemidef.mpr ?_)
      have hmaxx : Φx θ ≤ ((max Cx Cy : ℝ) : ℂ) • (1 : Matrix m m ℂ) := by
        have h1 : ((Cx : ℝ) : ℂ) • (1 : Matrix m m ℂ) ≤ ((max Cx Cy : ℝ) : ℂ) • 1 := by
          refine sub_nonneg.mp (Matrix.nonneg_iff_posSemidef.mpr ?_)
          have heq :
              ((max Cx Cy : ℝ) : ℂ) • (1 : Matrix m m ℂ) - ((Cx : ℝ) : ℂ) • 1 =
                (max Cx Cy - Cx : ℝ) • (1 : Matrix m m ℂ) := by
            ext i j; simp [Complex.real_smul]; ring
          rw [heq]
          exact Matrix.PosSemidef.one.smul (sub_nonneg.mpr (le_max_left _ _))
        exact le_trans (hbdx θ hθ).2 h1
      have hmaxy : Φy θ ≤ ((max Cx Cy : ℝ) : ℂ) • (1 : Matrix m m ℂ) := by
        have h1 : ((Cy : ℝ) : ℂ) • (1 : Matrix m m ℂ) ≤ ((max Cx Cy : ℝ) : ℂ) • 1 := by
          refine sub_nonneg.mp (Matrix.nonneg_iff_posSemidef.mpr ?_)
          have heq :
              ((max Cx Cy : ℝ) : ℂ) • (1 : Matrix m m ℂ) - ((Cy : ℝ) : ℂ) • 1 =
                (max Cx Cy - Cy : ℝ) • (1 : Matrix m m ℂ) := by
            ext i j; simp [Complex.real_smul]; ring
          rw [heq]
          exact Matrix.PosSemidef.one.smul (sub_nonneg.mpr (le_max_right _ _))
        exact le_trans (hbdy θ hθ).2 h1
      have hneg := posSemidef_fromBlocks_neg_offdiag hM
      have hdiff_eq :
          (C0 : ℂ) • (1 : Matrix (m ⊕ m) (m ⊕ m) ℂ) - Φε θ =
            (1 - ε : ℝ) • Matrix.fromBlocks (Φx θ) (-(optimalCrossMatrix (Ω θ) (Φx θ) (Φy θ)))
                (-(optimalCrossMatrix (Ω θ) (Φx θ) (Φy θ)))ᴴ (Φy θ) +
              (ε : ℝ) • Matrix.fromBlocks (Φx θ) (0 : Matrix m m ℂ) 0 (Φy θ) +
              (2 : ℝ) • Matrix.fromBlocks
                (((max Cx Cy : ℝ) : ℂ) • 1 - Φx θ) (0 : Matrix m m ℂ) 0
                (((max Cx Cy : ℝ) : ℂ) • 1 - Φy θ) := by
        dsimp only [Φε, B, C0]
        rw [fromBlocks_smul_eq_convex]
        ext i j
        cases i <;> cases j <;>
          simp [Matrix.fromBlocks, Matrix.one_apply, Complex.real_smul] <;>
          split_ifs <;> ring
      rw [hdiff_eq]
      exact ((hneg.smul (by linarith)).add
        ((posSemidef_fromBlocks_diag (hΦx.posDef hθ).posSemidef
          (hΦy.posDef hθ).posSemidef).smul hε0.le)).add
        ((posSemidef_fromBlocks_diag
          (Matrix.nonneg_iff_posSemidef.mp (sub_nonneg.mpr hmaxx))
          (Matrix.nonneg_iff_posSemidef.mp (sub_nonneg.mpr hmaxy))).smul (by norm_num))
    exact ⟨hpd, hlo, hhi⟩
  rw [isEllipticalAperiodicJointPSD_def, isBoundedCoercivePSD_def]
  refine ⟨⟨?_, fun θ hθ ↦ (hbounds θ hθ).1, c0, C0, hc0, hle_c0C0,
      fun θ hθ ↦ ⟨(hbounds θ hθ).2.1, (hbounds θ hθ).2.2⟩⟩,
    fun _ _ ↦ ⟨rfl, rfl⟩⟩
  have hmeas_opt := aemeasurable_optimalCrossMatrix hΩ hΦx hΦy
  have : IsFiniteMeasure (volume.restrict (TorusBox d)) :=
    ⟨by simpa only [Measure.restrict_apply_univ] using volume_torusBox_lt_top d⟩
  intro a b
  have hmeas_entry : AEStronglyMeasurable (fun θ ↦ Φε θ a b) (volume.restrict (TorusBox d)) := by
    cases a with
    | inl i =>
      cases b with
      | inl j => exact (hΦx_def.1 i j).aestronglyMeasurable
      | inr j =>
        have h1 : AEMeasurable (fun θ ↦ optimalCrossMatrix (Ω θ) (Φx θ) (Φy θ) i j)
            (volume.restrict (TorusBox d)) :=
          (measurable_pi_apply j).comp_aemeasurable
            ((measurable_pi_apply i).comp_aemeasurable hmeas_opt)
        exact (h1.const_mul ((1 - ε : ℝ) : ℂ)).aestronglyMeasurable
    | inr i =>
      cases b with
      | inl j =>
        have h1 : AEMeasurable (fun θ ↦ optimalCrossMatrix (Ω θ) (Φx θ) (Φy θ) j i)
            (volume.restrict (TorusBox d)) :=
          (measurable_pi_apply i).comp_aemeasurable
            ((measurable_pi_apply j).comp_aemeasurable hmeas_opt)
        have h2 : AEMeasurable (fun θ ↦ star (((1 - ε : ℝ) : ℂ) *
            optimalCrossMatrix (Ω θ) (Φx θ) (Φy θ) j i)) (volume.restrict (TorusBox d)) :=
          continuous_star.measurable.comp_aemeasurable (h1.const_mul ((1 - ε : ℝ) : ℂ))
        exact h2.aestronglyMeasurable
      | inr j => exact (hΦy_def.1 i j).aestronglyMeasurable
  refine MeasureTheory.Integrable.of_bound hmeas_entry C0 ?_
  filter_upwards [ae_restrict_mem (measurableSet_torusBox d)] with θ hθ
  exact norm_entry_le_of_posSemidef_le_smul_one
    (hbounds θ hθ).1.posSemidef (hbounds θ hθ).2.2 a b

private theorem integrableOn_trace_re_mul_of_isBoundedCoercivePSD {d : ℕ}
    {A B : (Fin d → ℝ) → Matrix m m ℂ}
    (hA : IsBoundedCoercivePSD d A)
    (hB_meas : ∀ i j : m, IntegrableOn (fun θ ↦ B θ i j) (TorusBox d))
    (hB_bd : ∃ K : ℝ, 0 ≤ K ∧ ∀ θ ∈ TorusBox d, ∀ i j : m, ‖B θ i j‖ ≤ K) :
    IntegrableOn (fun θ ↦ (A θ * B θ).trace.re) (TorusBox d) := by
  have hA_def := (isBoundedCoercivePSD_def d A).mp hA
  rcases hA_def.2.2 with ⟨cA, CA, hcA, hleA, hbdA⟩
  rcases hB_bd with ⟨KB, hKB, hbdB⟩
  have hmeas_A : AEMeasurable A (volume.restrict (TorusBox d)) :=
    AEMeasurable.of_eval fun i ↦ AEMeasurable.of_eval fun j ↦
      (hA_def.1 i j).aestronglyMeasurable.aemeasurable
  have hmeas_B : AEMeasurable B (volume.restrict (TorusBox d)) :=
    AEMeasurable.of_eval fun i ↦ AEMeasurable.of_eval fun j ↦
      (hB_meas i j).aestronglyMeasurable.aemeasurable
  have hmeas_tr :
      AEStronglyMeasurable (fun θ ↦ (A θ * B θ).trace.re) (volume.restrict (TorusBox d)) := by
    have htr : Measurable (fun M : Matrix m m ℂ ↦ M.trace.re) :=
      Complex.continuous_re.measurable.comp <|
        Finset.measurable_sum _ fun i _ ↦ (measurable_pi_apply i).comp (measurable_pi_apply i)
    exact (htr.comp_aemeasurable (aemeasurable_matrix_mul_ell hmeas_A hmeas_B)).aestronglyMeasurable
  have : IsFiniteMeasure (volume.restrict (TorusBox d)) :=
    ⟨by simpa only [Measure.restrict_apply_univ] using volume_torusBox_lt_top d⟩
  have hCA_nn : 0 ≤ CA := le_trans hcA.le hleA
  refine MeasureTheory.Integrable.of_bound hmeas_tr
    ((Fintype.card m : ℝ) * (Fintype.card m : ℝ) * (CA * KB)) ?_
  filter_upwards [ae_restrict_mem (measurableSet_torusBox d)] with θ hθ
  have htr_norm : ‖(A θ * B θ).trace.re‖ ≤ ‖(A θ * B θ).trace‖ := Complex.abs_re_le_norm _
  have hsum_bound : ‖(A θ * B θ).trace‖ ≤
      (Fintype.card m : ℝ) * (Fintype.card m : ℝ) * (CA * KB) := by
    rw [Matrix.trace]
    refine (norm_sum_le _ _).trans ?_
    have hent : ∀ i : m, ‖(A θ * B θ) i i‖ ≤ (Fintype.card m : ℝ) * (CA * KB) := by
      intro i
      rw [Matrix.mul_apply]
      refine (norm_sum_le _ _).trans ?_
      have hterm : ∀ k : m, ‖A θ i k * B θ k i‖ ≤ CA * KB := by
        intro k
        rw [norm_mul]
        exact mul_le_mul
          (norm_entry_le_of_posSemidef_le_smul_one (hA.posDef hθ).posSemidef (hbdA θ hθ).2 i k)
          (hbdB θ hθ k i) (norm_nonneg _) hCA_nn
      calc ∑ k : m, ‖A θ i k * B θ k i‖
          ≤ ∑ _k : m, (CA * KB) := Finset.sum_le_sum fun k _ ↦ hterm k
        _ = (Fintype.card m : ℝ) * (CA * KB) := by simp
    calc ∑ i : m, ‖(A θ * B θ) i i‖
        ≤ ∑ _i : m, ((Fintype.card m : ℝ) * (CA * KB)) := Finset.sum_le_sum fun i _ ↦ hent i
      _ = (Fintype.card m : ℝ) * (Fintype.card m : ℝ) * (CA * KB) := by simp [mul_assoc]
  exact htr_norm.trans hsum_bound

private theorem integrableOn_matrixWeightedOtpCost_of_isEllipticalAperiodicJointPSD {d : ℕ}
    {Ω Φx Φy : (Fin d → ℝ) → Matrix m m ℂ}
    {Φ : (Fin d → ℝ) → Matrix (m ⊕ m) (m ⊕ m) ℂ}
    (hΩ : IsBoundedCoercivePSD d Ω)
    (hΦ : IsEllipticalAperiodicJointPSD d Φx Φy Φ) :
    IntegrableOn
      (fun θ ↦ matrixWeightedOtpCost (Ω θ) (Φx θ) (Φy θ) (Φ θ).toBlocks₁₂) (TorusBox d) := by
  have hΦ_def := (isEllipticalAperiodicJointPSD_def d Φx Φy Φ).mp hΦ
  have hBC := (isBoundedCoercivePSD_def d Φ).mp hΦ_def.1
  rcases hBC.2.2 with ⟨c, C, hc, hle, hbd⟩
  have hC_nn : 0 ≤ C := le_trans hc.le hle
  have hInt11 : IntegrableOn (fun θ ↦ (Ω θ * (Φ θ).toBlocks₁₁).trace.re) (TorusBox d) :=
    integrableOn_trace_re_mul_of_isBoundedCoercivePSD hΩ
      (fun i j ↦ hBC.1 (Sum.inl i) (Sum.inl j))
      ⟨C, hC_nn, fun θ hθ i j ↦
        norm_entry_le_of_posSemidef_le_smul_one (hΦ_def.1.posDef hθ).posSemidef (hbd θ hθ).2
          (Sum.inl i) (Sum.inl j)⟩
  have hInt22 : IntegrableOn (fun θ ↦ (Ω θ * (Φ θ).toBlocks₂₂).trace.re) (TorusBox d) :=
    integrableOn_trace_re_mul_of_isBoundedCoercivePSD hΩ
      (fun i j ↦ hBC.1 (Sum.inr i) (Sum.inr j))
      ⟨C, hC_nn, fun θ hθ i j ↦
        norm_entry_le_of_posSemidef_le_smul_one (hΦ_def.1.posDef hθ).posSemidef (hbd θ hθ).2
          (Sum.inr i) (Sum.inr j)⟩
  have hInt12 : IntegrableOn (fun θ ↦ (Ω θ * (Φ θ).toBlocks₁₂).trace.re) (TorusBox d) :=
    integrableOn_trace_re_mul_of_isBoundedCoercivePSD hΩ
      (fun i j ↦ hBC.1 (Sum.inl i) (Sum.inr j))
      ⟨C, hC_nn, fun θ hθ i j ↦
        norm_entry_le_of_posSemidef_le_smul_one (hΦ_def.1.posDef hθ).posSemidef (hbd θ hθ).2
          (Sum.inl i) (Sum.inr j)⟩
  have hInt21 : IntegrableOn (fun θ ↦ (Ω θ * (Φ θ).toBlocks₂₁).trace.re) (TorusBox d) :=
    integrableOn_trace_re_mul_of_isBoundedCoercivePSD hΩ
      (fun i j ↦ hBC.1 (Sum.inr i) (Sum.inl j))
      ⟨C, hC_nn, fun θ hθ i j ↦
        norm_entry_le_of_posSemidef_le_smul_one (hΦ_def.1.posDef hθ).posSemidef (hbd θ hθ).2
          (Sum.inr i) (Sum.inl j)⟩
  have hcomb :
      IntegrableOn (fun θ ↦ (Ω θ * (Φ θ).toBlocks₁₁).trace.re + (Ω θ * (Φ θ).toBlocks₂₂).trace.re -
          (Ω θ * (Φ θ).toBlocks₁₂).trace.re - (Ω θ * (Φ θ).toBlocks₂₁).trace.re) (TorusBox d) :=
    ((hInt11.add hInt22).sub hInt12).sub hInt21
  refine hcomb.congr_fun (fun θ hθ ↦ ?_) (measurableSet_torusBox d)
  have h21 : (Φ θ).toBlocks₂₁ = ((Φ θ).toBlocks₁₂)ᴴ := by
    have hH := (hΦ_def.1.posDef hθ).isHermitian
    rw [← Matrix.fromBlocks_toBlocks (Φ θ), Matrix.isHermitian_fromBlocks_iff] at hH
    exact hH.2.1.symm
  rcases hΦ_def.2 θ hθ with ⟨h11, h22⟩
  dsimp only
  rw [matrixWeightedOtpCost_def, RCLike.re_eq_complex_re, h11, h22, h21]
  simp only [mul_sub, mul_add, Matrix.trace_sub, Matrix.trace_add, Complex.sub_re, Complex.add_re]

/-- General elliptical optimal transport theorem (aperiodic weighted case):
when the Gaussian class $\mathcal{P}$ is relaxed to zero-mean elliptical stationary random fields
$[x^T \; y^T]^T$ with bounded and coercive joint power spectral densities
$\Phi \in \mathcal{S}_{2m}^+(\mathbb{T}^d)$ matching prescribed marginals
$\Phi_x, \Phi_y \in \mathcal{S}_m^+(\mathbb{T}^d)$, the optimal transport infimum equals the
weighted Hellinger distance `aperiodicWeightedHellingerDistSq d Ω Φx Φy`. -/
theorem elliptical_aperiodic_weighted_otp_eq_hellinger {d : ℕ}
    {Ω Φx Φy : (Fin d → ℝ) → Matrix m m ℂ}
    (hΩ : IsBoundedCoercivePSD d Ω)
    (hΦx : IsBoundedCoercivePSD d Φx)
    (hΦy : IsBoundedCoercivePSD d Φy) :
    sInf
      {r : ℝ | ∃ Φ : (Fin d → ℝ) → Matrix (m ⊕ m) (m ⊕ m) ℂ,
        IsEllipticalAperiodicJointPSD d Φx Φy Φ ∧
          r = aperiodicWeightedOtpCost d Ω Φx Φy (fun θ ↦ (Φ θ).toBlocks₁₂)} =
      aperiodicWeightedHellingerDistSq d Ω Φx Φy := by
  let S : Set ℝ :=
    {r : ℝ | ∃ Φ : (Fin d → ℝ) → Matrix (m ⊕ m) (m ⊕ m) ℂ,
      IsEllipticalAperiodicJointPSD d Φx Φy Φ ∧
        r = aperiodicWeightedOtpCost d Ω Φx Φy (fun θ ↦ (Φ θ).toBlocks₁₂)}
  have hlb : ∀ r ∈ S, aperiodicWeightedHellingerDistSq d Ω Φx Φy ≤ r := by
    rintro r ⟨Φ, hΦ, rfl⟩
    have hΦ_def := (isEllipticalAperiodicJointPSD_def d Φx Φy Φ).mp hΦ
    have hAdm : IsAdmissibleAperiodicCrossPSD d Ω Φx Φy (fun θ ↦ (Φ θ).toBlocks₁₂) := by
      rw [isAdmissibleAperiodicCrossPSD_def]
      refine ⟨fun θ hθ ↦ ?_,
        integrableOn_matrixWeightedOtpCost_of_isEllipticalAperiodicJointPSD hΩ hΦ⟩
      rcases hΦ_def.2 θ hθ with ⟨h11, h22⟩
      exact posSemidef_fromBlocks_toBlocks₁₂ (hΦ_def.1.posDef hθ).posSemidef h11 h22
    exact (isLeast_aperiodicWeightedOtpCost hΩ hΦx hΦy).2 ⟨_, hAdm, rfl⟩
  have hS_ne : S.Nonempty := by
    have hhalf := isEllipticalAperiodicJointPSD_approx (ε := 1 / 2) (by norm_num) (by norm_num)
      hΩ hΦx hΦy
    exact ⟨_, _, hhalf, rfl⟩
  have hge : aperiodicWeightedHellingerDistSq d Ω Φx Φy ≤ sInf S := le_csInf hS_ne hlb
  have hInt_H :
      IntegrableOn (fun θ ↦ matrixWeightedHellingerDistSq (Ω θ) (Φx θ) (Φy θ)) (TorusBox d) :=
    integrableOn_matrixWeightedHellingerDistSq_of_isBoundedCoercivePSD hΩ hΦx hΦy
  have hInt_diag :
      IntegrableOn (fun θ ↦ (Ω θ * Φx θ + Ω θ * Φy θ).trace.re) (TorusBox d) := by
    have hΦx_def := (isBoundedCoercivePSD_def d Φx).mp hΦx
    have hΦy_def := (isBoundedCoercivePSD_def d Φy).mp hΦy
    rcases hΦx_def.2.2 with ⟨cx, Cx, hcx, hlex, hbdx⟩
    rcases hΦy_def.2.2 with ⟨cy, Cy, hcy, hley, hbdy⟩
    have h1 := integrableOn_trace_re_mul_of_isBoundedCoercivePSD hΩ hΦx_def.1
      ⟨Cx, le_trans hcx.le hlex, fun θ hθ i j ↦
        norm_entry_le_of_posSemidef_le_smul_one (hΦx.posDef hθ).posSemidef (hbdx θ hθ).2 i j⟩
    have h2 := integrableOn_trace_re_mul_of_isBoundedCoercivePSD hΩ hΦy_def.1
      ⟨Cy, le_trans hcy.le hley, fun θ hθ i j ↦
        norm_entry_le_of_posSemidef_le_smul_one (hΦy.posDef hθ).posSemidef (hbdy θ hθ).2 i j⟩
    exact (h1.add h2).congr_fun
      (fun θ _ ↦ by simp [Matrix.trace_add, Complex.add_re]) (measurableSet_torusBox d)
  let K : ℝ := torusIntegral d (fun θ ↦ (Ω θ * Φx θ + Ω θ * Φy θ).trace.re) -
    aperiodicWeightedHellingerDistSq d Ω Φx Φy
  have hle : sInf S ≤ aperiodicWeightedHellingerDistSq d Ω Φx Φy := by
    refine le_of_forall_pos_le_add fun δ hδ ↦ ?_
    let ε : ℝ := min (1 / 2) (δ / (|K| + 1))
    have hK_pos : 0 < |K| + 1 := by positivity
    have hε0 : 0 < ε := lt_min (by norm_num) (div_pos hδ hK_pos)
    have hε1 : ε < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
    have hε_le : ε ≤ δ / (|K| + 1) := min_le_right _ _
    let B := fun θ ↦ ((1 - ε : ℝ) : ℂ) • optimalCrossMatrix (Ω θ) (Φx θ) (Φy θ)
    let Φε := fun θ ↦ Matrix.fromBlocks (Φx θ) (B θ) (B θ)ᴴ (Φy θ)
    have hΦε : IsEllipticalAperiodicJointPSD d Φx Φy Φε :=
      isEllipticalAperiodicJointPSD_approx hε0 hε1 hΩ hΦx hΦy
    have hmem : aperiodicWeightedOtpCost d Ω Φx Φy (fun θ ↦ (Φε θ).toBlocks₁₂) ∈ S :=
      ⟨Φε, hΦε, rfl⟩
    have hcost :
        aperiodicWeightedOtpCost d Ω Φx Φy (fun θ ↦ (Φε θ).toBlocks₁₂) =
          aperiodicWeightedHellingerDistSq d Ω Φx Φy + ε * K := by
      have hpoint : ∀ θ ∈ TorusBox d,
          matrixWeightedOtpCost (Ω θ) (Φx θ) (Φy θ) ((Φε θ).toBlocks₁₂) =
            (1 - ε) * matrixWeightedHellingerDistSq (Ω θ) (Φx θ) (Φy θ) +
              ε * (Ω θ * Φx θ + Ω θ * Φy θ).trace.re := by
        intro θ hθ
        change matrixWeightedOtpCost (Ω θ) (Φx θ) (Φy θ) (B θ) = _
        dsimp only [B]
        rw [matrixWeightedOtpCost_smul_one_sub,
          matrixWeightedOtpCost_optimalCrossMatrix (hΩ.posDef hθ) (hΦy.posDef hθ)]
      rw [aperiodicWeightedOtpCost_def, torusIntegral_def,
        setIntegral_congr_fun (measurableSet_torusBox d) hpoint, ← torusIntegral_def,
        torusIntegral_add (hInt_H.const_mul (1 - ε)) (hInt_diag.const_mul ε),
        torusIntegral_const_mul, torusIntegral_const_mul, ← aperiodicWeightedHellingerDistSq_def]
      dsimp only [K]
      ring
    have hbd_εK : ε * K ≤ δ := by
      have h1 : ε * K ≤ ε * (|K| + 1) :=
        mul_le_mul_of_nonneg_left (le_trans (le_abs_self K) (by linarith)) hε0.le
      have h2 : ε * (|K| + 1) ≤ δ := (le_div_iff₀ hK_pos).mp hε_le
      exact h1.trans h2
    have hcsInf : sInf S ≤ aperiodicWeightedOtpCost d Ω Φx Φy (fun θ ↦ (Φε θ).toBlocks₁₂) :=
      csInf_le ⟨aperiodicWeightedHellingerDistSq d Ω Φx Φy, hlb⟩ hmem
    linarith
  exact le_antisymm hle hge

/-- General elliptical optimal transport theorem (aperiodic unweighted case). -/
theorem elliptical_aperiodic_otp_eq_hellinger {d : ℕ}
    {Φx Φy : (Fin d → ℝ) → Matrix m m ℂ}
    (hΦx : IsBoundedCoercivePSD d Φx)
    (hΦy : IsBoundedCoercivePSD d Φy) :
    sInf
      {r : ℝ | ∃ Φ : (Fin d → ℝ) → Matrix (m ⊕ m) (m ⊕ m) ℂ,
        IsEllipticalAperiodicJointPSD d Φx Φy Φ ∧
          r = aperiodicOtpCost d Φx Φy (fun θ ↦ (Φ θ).toBlocks₁₂)} =
      aperiodicHellingerDistSq d Φx Φy := by
  simpa only [aperiodicWeightedOtpCost_one, aperiodicWeightedHellingerDistSq_one] using
    elliptical_aperiodic_weighted_otp_eq_hellinger (isBoundedCoercivePSD_one d) hΦx hΦy

/-- General elliptical optimal transport theorem (periodic weighted case):
when $\mathcal{P}$ is the class of zero-mean periodic elliptical stationary random fields
$[x^T \; y^T]^T$ with strictly positive-definite (bounded and coercive) joint power spectral
densities $\Phi$ matching positive-definite marginals $\Phi_x, \Phi_y$, the optimal transport
infimum equals `periodicWeightedHellingerDistSq N Ω Φx Φy`. -/
theorem elliptical_periodic_weighted_otp_eq_hellinger {d : ℕ}
    (N : Fin d → ℕ) [∀ l : Fin d, NeZero (N l)]
    {Ω Φx Φy : PeriodicGrid N → Matrix m m ℂ}
    (hΩ : ∀ ℓ : PeriodicGrid N, (Ω ℓ).PosDef)
    (hΦx : ∀ ℓ : PeriodicGrid N, (Φx ℓ).PosDef)
    (hΦy : ∀ ℓ : PeriodicGrid N, (Φy ℓ).PosDef) :
    sInf
      {r : ℝ | ∃ Φ : PeriodicGrid N → Matrix (m ⊕ m) (m ⊕ m) ℂ,
        IsEllipticalPeriodicJointPSD N Φx Φy Φ ∧
          r = periodicWeightedOtpCost N Ω Φx Φy (fun ℓ ↦ (Φ ℓ).toBlocks₁₂)} =
      periodicWeightedHellingerDistSq N Ω Φx Φy := by
  let S : Set ℝ :=
    {r : ℝ | ∃ Φ : PeriodicGrid N → Matrix (m ⊕ m) (m ⊕ m) ℂ,
      IsEllipticalPeriodicJointPSD N Φx Φy Φ ∧
        r = periodicWeightedOtpCost N Ω Φx Φy (fun ℓ ↦ (Φ ℓ).toBlocks₁₂)}
  have hlb : ∀ r ∈ S, periodicWeightedHellingerDistSq N Ω Φx Φy ≤ r := by
    rintro r ⟨Φ, hΦ, rfl⟩
    have hAdm : IsAdmissiblePeriodicCrossPSD N Φx Φy (fun ℓ ↦ (Φ ℓ).toBlocks₁₂) := by
      rw [isAdmissiblePeriodicCrossPSD_def]
      intro ℓ
      rcases (isEllipticalPeriodicJointPSD_def N Φx Φy Φ).mp hΦ ℓ with ⟨hpd, h11, h22⟩
      exact posSemidef_fromBlocks_toBlocks₁₂ hpd.posSemidef h11 h22
    exact (isLeast_periodicWeightedOtpCost N hΩ hΦx hΦy).2 ⟨_, hAdm, rfl⟩
  have hS_ne : S.Nonempty :=
    ⟨periodicWeightedOtpCost N Ω Φx Φy (fun _ ↦ 0),
      fun ℓ ↦ Matrix.fromBlocks (Φx ℓ) 0 0 (Φy ℓ),
      fun ℓ ↦ ⟨posDef_fromBlocks_diag (hΦx ℓ) (hΦy ℓ), rfl, rfl⟩, rfl⟩
  have hge : periodicWeightedHellingerDistSq N Ω Φx Φy ≤ sInf S := le_csInf hS_ne hlb
  let K : ℝ := periodicAverage N (fun ℓ ↦ (Ω ℓ * Φx ℓ + Ω ℓ * Φy ℓ).trace.re) -
    periodicWeightedHellingerDistSq N Ω Φx Φy
  have hle : sInf S ≤ periodicWeightedHellingerDistSq N Ω Φx Φy := by
    refine le_of_forall_pos_le_add fun δ hδ ↦ ?_
    let ε : ℝ := min (1 / 2) (δ / (|K| + 1))
    have hK_pos : 0 < |K| + 1 := by positivity
    have hε0 : 0 < ε := lt_min (by norm_num) (div_pos hδ hK_pos)
    have hε1 : ε < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
    have hε_le : ε ≤ δ / (|K| + 1) := min_le_right _ _
    let B := fun ℓ ↦ ((1 - ε : ℝ) : ℂ) • optimalCrossMatrix (Ω ℓ) (Φx ℓ) (Φy ℓ)
    let Φε := fun ℓ ↦ Matrix.fromBlocks (Φx ℓ) (B ℓ) (B ℓ)ᴴ (Φy ℓ)
    have hΦε : IsEllipticalPeriodicJointPSD N Φx Φy Φε := fun ℓ ↦
      ⟨posDef_fromBlocks_smul_of_posSemidef hε0 hε1 (hΦx ℓ) (hΦy ℓ)
        ((isAdmissibleCrossPSD_iff _ _ _).mp
          (isAdmissibleCrossPSD_optimalCrossMatrix (hΩ ℓ) (hΦx ℓ) (hΦy ℓ))), rfl, rfl⟩
    have hmem : periodicWeightedOtpCost N Ω Φx Φy (fun ℓ ↦ (Φε ℓ).toBlocks₁₂) ∈ S :=
      ⟨Φε, hΦε, rfl⟩
    have hcost :
        periodicWeightedOtpCost N Ω Φx Φy (fun ℓ ↦ (Φε ℓ).toBlocks₁₂) =
          periodicWeightedHellingerDistSq N Ω Φx Φy + ε * K := by
      rw [periodicWeightedOtpCost_def, periodicWeightedHellingerDistSq_def]
      dsimp only [K]
      rw [periodicWeightedHellingerDistSq_def, periodicAverage_def, periodicAverage_def,
        periodicAverage_def]
      have hsum :
          ∑ ℓ : PeriodicGrid N, matrixWeightedOtpCost (Ω ℓ) (Φx ℓ) (Φy ℓ) ((Φε ℓ).toBlocks₁₂) =
            (1 - ε) * ∑ ℓ : PeriodicGrid N, matrixWeightedHellingerDistSq (Ω ℓ) (Φx ℓ) (Φy ℓ) +
              ε * ∑ ℓ : PeriodicGrid N, (Ω ℓ * Φx ℓ + Ω ℓ * Φy ℓ).trace.re := by
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
        change matrixWeightedOtpCost (Ω ℓ) (Φx ℓ) (Φy ℓ) (B ℓ) = _
        dsimp only [B]
        rw [matrixWeightedOtpCost_smul_one_sub,
          matrixWeightedOtpCost_optimalCrossMatrix (hΩ ℓ) (hΦy ℓ)]
      rw [hsum]
      ring
    have hbd_εK : ε * K ≤ δ := by
      have h1 : ε * K ≤ ε * (|K| + 1) :=
        mul_le_mul_of_nonneg_left (le_trans (le_abs_self K) (by linarith)) hε0.le
      have h2 : ε * (|K| + 1) ≤ δ := (le_div_iff₀ hK_pos).mp hε_le
      exact h1.trans h2
    have hcsInf : sInf S ≤ periodicWeightedOtpCost N Ω Φx Φy (fun ℓ ↦ (Φε ℓ).toBlocks₁₂) :=
      csInf_le ⟨periodicWeightedHellingerDistSq N Ω Φx Φy, hlb⟩ hmem
    linarith
  exact le_antisymm hle hge

/-- General elliptical optimal transport theorem (periodic unweighted case). -/
theorem elliptical_periodic_otp_eq_hellinger {d : ℕ}
    (N : Fin d → ℕ) [∀ l : Fin d, NeZero (N l)]
    {Φx Φy : PeriodicGrid N → Matrix m m ℂ}
    (hΦx : ∀ ℓ : PeriodicGrid N, (Φx ℓ).PosDef)
    (hΦy : ∀ ℓ : PeriodicGrid N, (Φy ℓ).PosDef) :
    sInf
      {r : ℝ | ∃ Φ : PeriodicGrid N → Matrix (m ⊕ m) (m ⊕ m) ℂ,
        IsEllipticalPeriodicJointPSD N Φx Φy Φ ∧
          r = periodicOtpCost N Φx Φy (fun ℓ ↦ (Φ ℓ).toBlocks₁₂)} =
      periodicHellingerDistSq N Φx Φy := by
  simpa only [periodicWeightedOtpCost_one, periodicWeightedHellingerDistSq_one] using
    elliptical_periodic_weighted_otp_eq_hellinger N (fun _ ↦ Matrix.PosDef.one) hΦx hΦy

end GeneralEllipticalCase

end Papers.arxiv_2104_13707

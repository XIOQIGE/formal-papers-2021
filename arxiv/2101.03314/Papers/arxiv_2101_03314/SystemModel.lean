module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yi Wei, Ming-Min Zhao, Min-Jian Zhao,
   Yunlong Cai, "Channel Estimation for IRS-aided Multiuser Communications with Reduced Error
   Propagation", arXiv:2101.03314 (v1), https://arxiv.org/abs/2101.03314. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Basic
public import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Moments

/-!
# System Model for IRS-Aided Multiuser SIMO Communications

This module formalizes Section II (`\label{SecII}`) of Yi Wei, Ming-Min Zhao, Min-Jian Zhao, and
Yunlong Cai, *"Channel Estimation for IRS-aided Multiuser Communications with Reduced Error
Propagation"* (`arXiv:2101.03314v1`).

We model an uplink multiuser single-input multiple-output (SIMO) system assisted by an intelligent
reflecting surface (IRS), where $K$ single-antenna users communicate with a base station (BS)
equipped with an $M$-antenna uniform linear array (ULA) via an IRS equipped with an
$N_y \times N_z$ uniform planar array (UPA) containing $N = N_y N_z$ passive reflecting elements.

## Main declarations

* `Papers.«arxiv-2101.03314».ulaSteering` and `Papers.«arxiv-2101.03314».upaSteering`: unit-modulus
  array steering responses for the BS ULA and IRS UPA, together with entrywise LoS channel
  models `losDirectChannel`, `losUserIRSChannel`, and `losIRSBSChannel`.
* `Papers.«arxiv-2101.03314».expCorrMatrix` and `Papers.«arxiv-2101.03314».upaCorrMatrix`:
  exponential spatial correlation matrices and their Kronecker product for UPA links, proved
  Hermitian and equal to the identity matrix at zero correlation.
* `Papers.«arxiv-2101.03314».ricianDirectChannel`,
  `Papers.«arxiv-2101.03314».ricianUserIRSChannel`, and
  `Papers.«arxiv-2101.03314».ricianIRSBSChannel`: spatially correlated Rician fading channel
  realizations reducing to pure NLoS Rayleigh realizations when the Rician factor vanishes and
  correlation square-root matrices equal the identity.
* `Papers.«arxiv-2101.03314».properComplexIsoCov`, `Papers.«arxiv-2101.03314».rayleighVecMeasure`,
  and `Papers.«arxiv-2101.03314».awgnMeasure`: proper complex Gaussian probability laws for i.i.d.
  Rayleigh NLoS components and additive white Gaussian noise (AWGN), with second-moment formulas.
* `Papers.«arxiv-2101.03314».IsValidReflectionCoeff`,
  `Papers.«arxiv-2101.03314».IsFullOnReflection`,
  `Papers.«arxiv-2101.03314».IsValidPilotSymbol`,
  `Papers.«arxiv-2101.03314».cascadedReflectedChannel`,
  `Papers.«arxiv-2101.03314».receivedSignalExpanded`, and
  `Papers.«arxiv-2101.03314».receivedSignalCompact`: IRS reflection and pilot constraints, cascaded
  user-IRS-BS reflected channels, equivalence of expanded and compact uplink received signal
  models under equal transmit power, and unknown channel coefficient counts.

## Source correspondence

* Section II (`\label{SecII}`, lines 280–409 of `IRS_chaEst9_2.tex`, `arXiv:2101.03314v1`):
  * `\eqref{eq37}`: `ricianDirectChannel` and `ricianDirectChannel_rayleigh`.
  * `\eqref{eq7}`: `ricianUserIRSChannel`, `ricianIRSBSChannel`, and their Rayleigh specializations
    `ricianUserIRSChannel_rayleigh`, `ricianIRSBSChannel_rayleigh`.
  * `\eqref{eq4}`: `ulaSteering`, `upaSteering` (using 0-based `Fin` indices corresponding to
    1-based antenna/element indices), `losDirectChannel`, `losUserIRSChannel`, and
    `losIRSBSChannel`.
  * `\eqref{eq43}`: `expCorrMatrix`, `expCorrMatrix_isHermitian`, `upaCorrMatrix`, and
    `upaCorrMatrix_isHermitian`.
  * Reflection and pilot constraints: `IsValidReflectionCoeff`, `IsFullOnReflection`, and
    `IsValidPilotSymbol`.
  * `\eqref{eqa1}`, `\eqref{A-11}`, and `\eqref{eq2}`: `cascadedReflectedChannel`,
    `receivedSignalExpanded`, `receivedSignalCompact`, and
    `receivedSignalExpanded_eq_receivedSignalCompact`.
  * Unknown channel parameter counts: `unknownChannelCoeffCount_eq`,
    `reducedChannelCoeffCount_eq`, and `reducedChannelCoeffCount_le_unknown`.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped ComplexOrder Matrix

namespace Papers.arxiv_2101_03314

/-! ### Array Steering Functions and LoS Channel Components -/

/-- Uniform linear array (ULA) steering response at BS antenna index `m` for element spacing `dB`,
carrier wavelength `wavelength`, and angle `angle` in radians. -/
def ulaSteering (M : ℕ) (dB wavelength angle : ℝ) (m : Fin M) : ℂ :=
  Complex.exp (Complex.I * (2 * Real.pi * (m : ℝ) * dB * Real.sin angle / wavelength))

/-- Unfolding lemma for `ulaSteering`. -/
theorem ulaSteering_def (M : ℕ) (dB wavelength angle : ℝ) (m : Fin M) :
    ulaSteering M dB wavelength angle m =
      Complex.exp (Complex.I * (2 * Real.pi * (m : ℝ) * dB * Real.sin angle / wavelength)) :=
  rfl

/-- Every entry of the ULA steering vector has unit modulus. -/
@[simp, grind =]
theorem norm_ulaSteering (M : ℕ) (dB wavelength angle : ℝ) (m : Fin M) :
    ‖ulaSteering M dB wavelength angle m‖ = 1 := by
  rw [ulaSteering_def]
  have hcast :
      (2 : ℂ) * (Real.pi : ℂ) * ((m : ℝ) : ℂ) * (dB : ℂ) * (Real.sin angle : ℂ) /
        (wavelength : ℂ) =
        ((2 * Real.pi * (m : ℝ) * dB * Real.sin angle / wavelength : ℝ) : ℂ) := by
    push_cast
    ring
  rw [hcast, Complex.norm_exp]
  simp

/-- At zero angle, the ULA steering response equals `1`. -/
@[simp]
theorem ulaSteering_zero_angle (M : ℕ) (dB wavelength : ℝ) (m : Fin M) :
    ulaSteering M dB wavelength 0 m = 1 := by
  simp [ulaSteering_def]

/-- At the reference antenna index `0`, the ULA steering response equals `1`. -/
@[simp]
theorem ulaSteering_zero_index (M : ℕ) [NeZero M] (dB wavelength angle : ℝ) :
    ulaSteering M dB wavelength angle 0 = 1 := by
  simp [ulaSteering_def]

/-- Uniform planar array (UPA) steering response at IRS element index `n` for horizontal row
width `Nx`, element spacing `dI`, carrier wavelength `wavelength`, elevation angle `elev`, and
azimuth angle `azim` in radians. -/
def upaSteering (N Nx : ℕ) (dI wavelength elev azim : ℝ) (n : Fin N) : ℂ :=
  Complex.exp (Complex.I * (2 * Real.pi * dI *
    ((((n : ℕ) % Nx : ℕ) : ℝ) * Real.sin elev * Real.cos azim +
      (((n : ℕ) / Nx : ℕ) : ℝ) * Real.sin elev * Real.sin azim) / wavelength))

/-- Unfolding lemma for `upaSteering`. -/
theorem upaSteering_def (N Nx : ℕ) (dI wavelength elev azim : ℝ) (n : Fin N) :
    upaSteering N Nx dI wavelength elev azim n =
      Complex.exp (Complex.I * (2 * Real.pi * dI *
        ((((n : ℕ) % Nx : ℕ) : ℝ) * Real.sin elev * Real.cos azim +
          (((n : ℕ) / Nx : ℕ) : ℝ) * Real.sin elev * Real.sin azim) / wavelength)) :=
  rfl

/-- Every entry of the UPA steering vector has unit modulus. -/
@[simp, grind =]
theorem norm_upaSteering (N Nx : ℕ) (dI wavelength elev azim : ℝ) (n : Fin N) :
    ‖upaSteering N Nx dI wavelength elev azim n‖ = 1 := by
  rw [upaSteering_def]
  have hcast :
      (2 : ℂ) * (Real.pi : ℂ) * (dI : ℂ) *
        (((((n : ℕ) % Nx : ℕ) : ℝ) : ℂ) * (Real.sin elev : ℂ) * (Real.cos azim : ℂ) +
          ((((n : ℕ) / Nx : ℕ) : ℝ) : ℂ) * (Real.sin elev : ℂ) * (Real.sin azim : ℂ)) /
        (wavelength : ℂ) =
        ((2 * Real.pi * dI *
          ((((n : ℕ) % Nx : ℕ) : ℝ) * Real.sin elev * Real.cos azim +
            (((n : ℕ) / Nx : ℕ) : ℝ) * Real.sin elev * Real.sin azim) / wavelength : ℝ) : ℂ) := by
    push_cast
    ring
  rw [hcast, Complex.norm_exp]
  simp

/-- At the reference element index `0`, the UPA steering response equals `1`. -/
@[simp]
theorem upaSteering_zero_index (N Nx : ℕ) [NeZero N] (dI wavelength elev azim : ℝ) :
    upaSteering N Nx dI wavelength elev azim 0 = 1 := by
  simp [upaSteering_def]

/-- Line-of-sight (LoS) direct channel vector from a single-antenna user to the BS ULA with
antenna-wise path losses `l_UB`. -/
def losDirectChannel (M : ℕ) (l_UB : Fin M → ℝ) (dB wavelength angle : ℝ) : Fin M → ℂ :=
  fun m ↦ (Real.sqrt (l_UB m) : ℂ) * ulaSteering M dB wavelength angle m

/-- Unfolding lemma for `losDirectChannel`. -/
theorem losDirectChannel_def (M : ℕ) (l_UB : Fin M → ℝ) (dB wavelength angle : ℝ) :
    losDirectChannel M l_UB dB wavelength angle =
      fun m ↦ (Real.sqrt (l_UB m) : ℂ) * ulaSteering M dB wavelength angle m :=
  rfl

/-- Entrywise evaluation of `losDirectChannel`. -/
@[simp, grind =]
theorem losDirectChannel_apply (M : ℕ) (l_UB : Fin M → ℝ) (dB wavelength angle : ℝ)
    (m : Fin M) :
    losDirectChannel M l_UB dB wavelength angle m =
      (Real.sqrt (l_UB m) : ℂ) * ulaSteering M dB wavelength angle m :=
  rfl

/-- Entrywise modulus of the LoS user-BS direct channel. -/
theorem norm_losDirectChannel (M : ℕ) (l_UB : Fin M → ℝ) (dB wavelength angle : ℝ)
    (m : Fin M) :
    ‖losDirectChannel M l_UB dB wavelength angle m‖ = Real.sqrt (l_UB m) := by
  rw [losDirectChannel_apply, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (Real.sqrt_nonneg _), norm_ulaSteering, mul_one]

/-- Entrywise squared modulus of the LoS user-BS direct channel for nonnegative path losses. -/
theorem norm_sq_losDirectChannel (M : ℕ) (l_UB : Fin M → ℝ) (dB wavelength angle : ℝ)
    (m : Fin M) (hl : 0 ≤ l_UB m) :
    ‖losDirectChannel M l_UB dB wavelength angle m‖ ^ 2 = l_UB m := by
  rw [norm_losDirectChannel, Real.sq_sqrt hl]

/-- Line-of-sight (LoS) user-IRS channel vector with element-wise path losses `l_UI`. -/
def losUserIRSChannel (N Nx : ℕ) (l_UI : Fin N → ℝ) (dI wavelength elev azim : ℝ) : Fin N → ℂ :=
  fun n ↦ (Real.sqrt (l_UI n) : ℂ) * upaSteering N Nx dI wavelength elev azim n

/-- Unfolding lemma for `losUserIRSChannel`. -/
theorem losUserIRSChannel_def (N Nx : ℕ) (l_UI : Fin N → ℝ) (dI wavelength elev azim : ℝ) :
    losUserIRSChannel N Nx l_UI dI wavelength elev azim =
      fun n ↦ (Real.sqrt (l_UI n) : ℂ) * upaSteering N Nx dI wavelength elev azim n :=
  rfl

/-- Entrywise evaluation of `losUserIRSChannel`. -/
@[simp, grind =]
theorem losUserIRSChannel_apply (N Nx : ℕ) (l_UI : Fin N → ℝ) (dI wavelength elev azim : ℝ)
    (n : Fin N) :
    losUserIRSChannel N Nx l_UI dI wavelength elev azim n =
      (Real.sqrt (l_UI n) : ℂ) * upaSteering N Nx dI wavelength elev azim n :=
  rfl

/-- Entrywise modulus of the LoS user-IRS channel. -/
theorem norm_losUserIRSChannel (N Nx : ℕ) (l_UI : Fin N → ℝ) (dI wavelength elev azim : ℝ)
    (n : Fin N) :
    ‖losUserIRSChannel N Nx l_UI dI wavelength elev azim n‖ = Real.sqrt (l_UI n) := by
  rw [losUserIRSChannel_apply, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (Real.sqrt_nonneg _), norm_upaSteering, mul_one]

/-- Entrywise squared modulus of the LoS user-IRS channel for nonnegative path losses. -/
theorem norm_sq_losUserIRSChannel (N Nx : ℕ) (l_UI : Fin N → ℝ) (dI wavelength elev azim : ℝ)
    (n : Fin N) (hl : 0 ≤ l_UI n) :
    ‖losUserIRSChannel N Nx l_UI dI wavelength elev azim n‖ ^ 2 = l_UI n := by
  rw [norm_losUserIRSChannel, Real.sq_sqrt hl]

/-- Line-of-sight (LoS) IRS-to-BS channel matrix with entrywise path losses `l_IB`. -/
def losIRSBSChannel (M N Nx : ℕ) (l_IB : Fin M → Fin N → ℝ)
    (dB dI wavelength aoa elev azim : ℝ) : Matrix (Fin M) (Fin N) ℂ :=
  Matrix.of fun m n ↦
    (Real.sqrt (l_IB m n) : ℂ) * ulaSteering M dB wavelength aoa m *
      upaSteering N Nx dI wavelength elev azim n

/-- Unfolding lemma for `losIRSBSChannel`. -/
theorem losIRSBSChannel_def (M N Nx : ℕ) (l_IB : Fin M → Fin N → ℝ)
    (dB dI wavelength aoa elev azim : ℝ) :
    losIRSBSChannel M N Nx l_IB dB dI wavelength aoa elev azim =
      Matrix.of fun m n ↦
        (Real.sqrt (l_IB m n) : ℂ) * ulaSteering M dB wavelength aoa m *
          upaSteering N Nx dI wavelength elev azim n :=
  rfl

/-- Entrywise evaluation of `losIRSBSChannel`. -/
@[simp, grind =]
theorem losIRSBSChannel_apply (M N Nx : ℕ) (l_IB : Fin M → Fin N → ℝ)
    (dB dI wavelength aoa elev azim : ℝ) (m : Fin M) (n : Fin N) :
    losIRSBSChannel M N Nx l_IB dB dI wavelength aoa elev azim m n =
      (Real.sqrt (l_IB m n) : ℂ) * ulaSteering M dB wavelength aoa m *
        upaSteering N Nx dI wavelength elev azim n :=
  rfl

/-- Entrywise modulus of the LoS IRS-to-BS channel matrix. -/
theorem norm_losIRSBSChannel (M N Nx : ℕ) (l_IB : Fin M → Fin N → ℝ)
    (dB dI wavelength aoa elev azim : ℝ) (m : Fin M) (n : Fin N) :
    ‖losIRSBSChannel M N Nx l_IB dB dI wavelength aoa elev azim m n‖ = Real.sqrt (l_IB m n) := by
  rw [losIRSBSChannel_apply, norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (Real.sqrt_nonneg _), norm_ulaSteering, norm_upaSteering, mul_one, mul_one]

/-- Entrywise squared modulus of the LoS IRS-to-BS channel matrix for nonnegative path losses. -/
theorem norm_sq_losIRSBSChannel (M N Nx : ℕ) (l_IB : Fin M → Fin N → ℝ)
    (dB dI wavelength aoa elev azim : ℝ) (m : Fin M) (n : Fin N) (hl : 0 ≤ l_IB m n) :
    ‖losIRSBSChannel M N Nx l_IB dB dI wavelength aoa elev azim m n‖ ^ 2 = l_IB m n := by
  rw [norm_losIRSBSChannel, Real.sq_sqrt hl]

/-! ### Spatial Correlation Matrices -/

/-- Exponential spatial correlation matrix of order `n` with correlation coefficient `r`. -/
def expCorrMatrix (n : ℕ) (r : ℝ) : Matrix (Fin n) (Fin n) ℂ :=
  Matrix.of fun (i j : Fin n) ↦
    if i ≤ j then ((r ^ ((j : ℕ) - (i : ℕ)) : ℝ) : ℂ)
    else star ((r ^ ((i : ℕ) - (j : ℕ)) : ℝ) : ℂ)

/-- Unfolding lemma for `expCorrMatrix`. -/
theorem expCorrMatrix_def (n : ℕ) (r : ℝ) :
    expCorrMatrix n r = Matrix.of fun (i j : Fin n) ↦
      if i ≤ j then ((r ^ ((j : ℕ) - (i : ℕ)) : ℝ) : ℂ)
      else star ((r ^ ((i : ℕ) - (j : ℕ)) : ℝ) : ℂ) :=
  rfl

/-- Entrywise evaluation of `expCorrMatrix`. -/
@[simp, grind =]
theorem expCorrMatrix_apply (n : ℕ) (r : ℝ) (i j : Fin n) :
    expCorrMatrix n r i j =
      if i ≤ j then ((r ^ ((j : ℕ) - (i : ℕ)) : ℝ) : ℂ)
      else star ((r ^ ((i : ℕ) - (j : ℕ)) : ℝ) : ℂ) :=
  rfl

/-- Every exponential spatial correlation matrix is Hermitian. -/
theorem expCorrMatrix_isHermitian (n : ℕ) (r : ℝ) :
    (expCorrMatrix n r).IsHermitian := by
  ext i j
  simp only [Matrix.conjTranspose_apply, expCorrMatrix_apply]
  rcases lt_trichotomy i j with hij | rfl | hji
  · have h1 : ¬ j ≤ i := not_le.mpr hij
    have h2 : i ≤ j := le_of_lt hij
    simp [h1, h2]
  · simp
  · have h1 : j ≤ i := le_of_lt hji
    have h2 : ¬ i ≤ j := not_le.mpr hji
    simp [h1, h2]

/-- All diagonal entries of `expCorrMatrix` equal `1`. -/
theorem expCorrMatrix_diag (n : ℕ) (r : ℝ) (i : Fin n) :
    expCorrMatrix n r i i = 1 := by
  simp

/-- At zero correlation (`r = 0`), `expCorrMatrix` reduces to the identity matrix. -/
@[simp]
theorem expCorrMatrix_zero (n : ℕ) : expCorrMatrix n 0 = 1 := by
  ext i j
  simp only [expCorrMatrix_apply, Matrix.one_apply]
  rcases lt_trichotomy i j with hij | rfl | hji
  · have h2 : i ≤ j := le_of_lt hij
    have hne : i ≠ j := ne_of_lt hij
    have hpos : (j : ℕ) - (i : ℕ) ≠ 0 := Nat.sub_ne_zero_of_lt hij
    simp [h2, hne, zero_pow hpos]
  · simp
  · have h1 : ¬ i ≤ j := not_le.mpr hji
    have hne : i ≠ j := ne_of_gt hji
    have hpos : (i : ℕ) - (j : ℕ) ≠ 0 := Nat.sub_ne_zero_of_lt hji
    simp [h1, hne, zero_pow hpos]

open scoped Kronecker in
/-- UPA spatial correlation matrix modeled as the Kronecker product of horizontal (`Ny`) and
vertical (`Nz`) exponential spatial correlation matrices. -/
def upaCorrMatrix (Ny Nz : ℕ) (rh rv : ℝ) :
    Matrix (Fin Ny × Fin Nz) (Fin Ny × Fin Nz) ℂ :=
  Matrix.kronecker (expCorrMatrix Ny rh) (expCorrMatrix Nz rv)

open scoped Kronecker in
/-- Unfolding lemma for `upaCorrMatrix`. -/
theorem upaCorrMatrix_def (Ny Nz : ℕ) (rh rv : ℝ) :
    upaCorrMatrix Ny Nz rh rv =
      Matrix.kronecker (expCorrMatrix Ny rh) (expCorrMatrix Nz rv) :=
  rfl

/-- Entrywise evaluation of `upaCorrMatrix`. -/
theorem upaCorrMatrix_apply (Ny Nz : ℕ) (rh rv : ℝ)
    (i₁ : Fin Ny) (i₂ : Fin Nz) (j₁ : Fin Ny) (j₂ : Fin Nz) :
    upaCorrMatrix Ny Nz rh rv (i₁, i₂) (j₁, j₂) =
      expCorrMatrix Ny rh i₁ j₁ * expCorrMatrix Nz rv i₂ j₂ :=
  rfl

/-- Every UPA Kronecker spatial correlation matrix is Hermitian. -/
theorem upaCorrMatrix_isHermitian (Ny Nz : ℕ) (rh rv : ℝ) :
    (upaCorrMatrix Ny Nz rh rv).IsHermitian := by
  open scoped Kronecker in
  rw [upaCorrMatrix_def]
  change (expCorrMatrix Ny rh ⊗ₖ expCorrMatrix Nz rv)ᴴ = _
  rw [Matrix.conjTranspose_kronecker, (expCorrMatrix_isHermitian Ny rh).eq,
    (expCorrMatrix_isHermitian Nz rv).eq]
  rfl

/-- All diagonal entries of `upaCorrMatrix` equal `1`. -/
theorem upaCorrMatrix_diag (Ny Nz : ℕ) (rh rv : ℝ) (i : Fin Ny × Fin Nz) :
    upaCorrMatrix Ny Nz rh rv i i = 1 := by
  rcases i with ⟨i₁, i₂⟩
  rw [upaCorrMatrix_apply, expCorrMatrix_diag, expCorrMatrix_diag, mul_one]

/-- At zero horizontal and vertical correlation (`rh = 0, rv = 0`), `upaCorrMatrix` reduces to
the identity matrix. -/
@[simp]
theorem upaCorrMatrix_zero (Ny Nz : ℕ) : upaCorrMatrix Ny Nz 0 0 = 1 := by
  open scoped Kronecker in
  rw [upaCorrMatrix_def, expCorrMatrix_zero, expCorrMatrix_zero]
  exact Matrix.one_kronecker_one

/-! ### Spatially Correlated Rician Fading Channels and Proper Complex Gaussian Laws -/

/-- Spatially correlated Rician fading user-BS direct channel realization with Rician factor
`β_UB`, LoS vector `z_d_bar`, BS receive correlation square-root matrix `Φ_d_sqrt`, and NLoS
realization `z_d`. -/
def ricianDirectChannel {M : ℕ} (β_UB : ℝ) (z_d_bar : Fin M → ℂ)
    (Φ_d_sqrt : Matrix (Fin M) (Fin M) ℂ) (z_d : Fin M → ℂ) : Fin M → ℂ :=
  (Real.sqrt (β_UB / (1 + β_UB)) : ℂ) • z_d_bar +
    (Real.sqrt (1 / (1 + β_UB)) : ℂ) • (Φ_d_sqrt *ᵥ z_d)

/-- Unfolding lemma for `ricianDirectChannel`. -/
theorem ricianDirectChannel_def {M : ℕ} (β_UB : ℝ) (z_d_bar : Fin M → ℂ)
    (Φ_d_sqrt : Matrix (Fin M) (Fin M) ℂ) (z_d : Fin M → ℂ) :
    ricianDirectChannel β_UB z_d_bar Φ_d_sqrt z_d =
      (Real.sqrt (β_UB / (1 + β_UB)) : ℂ) • z_d_bar +
        (Real.sqrt (1 / (1 + β_UB)) : ℂ) • (Φ_d_sqrt *ᵥ z_d) :=
  rfl

/-- Entrywise evaluation of `ricianDirectChannel`. -/
@[simp, grind =]
theorem ricianDirectChannel_apply {M : ℕ} (β_UB : ℝ) (z_d_bar : Fin M → ℂ)
    (Φ_d_sqrt : Matrix (Fin M) (Fin M) ℂ) (z_d : Fin M → ℂ) (m : Fin M) :
    ricianDirectChannel β_UB z_d_bar Φ_d_sqrt z_d m =
      (Real.sqrt (β_UB / (1 + β_UB)) : ℂ) * z_d_bar m +
        (Real.sqrt (1 / (1 + β_UB)) : ℂ) * (Φ_d_sqrt *ᵥ z_d) m :=
  rfl

/-- When the Rician factor vanishes (`β_UB = 0`) and the correlation square-root matrix is the
identity, `ricianDirectChannel` reduces to the Rayleigh NLoS realization `z_d`. -/
@[simp]
theorem ricianDirectChannel_rayleigh {M : ℕ} (z_d_bar : Fin M → ℂ) (z_d : Fin M → ℂ) :
    ricianDirectChannel 0 z_d_bar 1 z_d = z_d := by
  simp [ricianDirectChannel_def]

/-- Spatially correlated Rician fading user-IRS channel realization with Rician factor `β_UI`,
LoS vector `z_r_bar`, user-IRS correlation square-root matrix `Φ_rk_sqrt`, and NLoS
realization `z_r`. -/
def ricianUserIRSChannel {N : ℕ} (β_UI : ℝ) (z_r_bar : Fin N → ℂ)
    (Φ_rk_sqrt : Matrix (Fin N) (Fin N) ℂ) (z_r : Fin N → ℂ) : Fin N → ℂ :=
  (Real.sqrt (β_UI / (1 + β_UI)) : ℂ) • z_r_bar +
    (Real.sqrt (1 / (1 + β_UI)) : ℂ) • (Φ_rk_sqrt *ᵥ z_r)

/-- Unfolding lemma for `ricianUserIRSChannel`. -/
theorem ricianUserIRSChannel_def {N : ℕ} (β_UI : ℝ) (z_r_bar : Fin N → ℂ)
    (Φ_rk_sqrt : Matrix (Fin N) (Fin N) ℂ) (z_r : Fin N → ℂ) :
    ricianUserIRSChannel β_UI z_r_bar Φ_rk_sqrt z_r =
      (Real.sqrt (β_UI / (1 + β_UI)) : ℂ) • z_r_bar +
        (Real.sqrt (1 / (1 + β_UI)) : ℂ) • (Φ_rk_sqrt *ᵥ z_r) :=
  rfl

/-- Entrywise evaluation of `ricianUserIRSChannel`. -/
@[simp, grind =]
theorem ricianUserIRSChannel_apply {N : ℕ} (β_UI : ℝ) (z_r_bar : Fin N → ℂ)
    (Φ_rk_sqrt : Matrix (Fin N) (Fin N) ℂ) (z_r : Fin N → ℂ) (n : Fin N) :
    ricianUserIRSChannel β_UI z_r_bar Φ_rk_sqrt z_r n =
      (Real.sqrt (β_UI / (1 + β_UI)) : ℂ) * z_r_bar n +
        (Real.sqrt (1 / (1 + β_UI)) : ℂ) * (Φ_rk_sqrt *ᵥ z_r) n :=
  rfl

/-- When the Rician factor vanishes (`β_UI = 0`) and the correlation square-root matrix is the
identity, `ricianUserIRSChannel` reduces to the Rayleigh NLoS realization `z_r`. -/
@[simp]
theorem ricianUserIRSChannel_rayleigh {N : ℕ} (z_r_bar : Fin N → ℂ) (z_r : Fin N → ℂ) :
    ricianUserIRSChannel 0 z_r_bar 1 z_r = z_r := by
  simp [ricianUserIRSChannel_def]

/-- Spatially correlated Rician fading IRS-to-BS channel matrix realization with Rician factor
`β_IB`, LoS matrix `F_bar`, BS receive correlation square-root matrix `Φ_d_sqrt`, NLoS matrix
realization `F`, and IRS transmit correlation square-root matrix `Φ_r_sqrt`. -/
def ricianIRSBSChannel {M N : ℕ} (β_IB : ℝ) (F_bar : Matrix (Fin M) (Fin N) ℂ)
    (Φ_d_sqrt : Matrix (Fin M) (Fin M) ℂ) (F : Matrix (Fin M) (Fin N) ℂ)
    (Φ_r_sqrt : Matrix (Fin N) (Fin N) ℂ) : Matrix (Fin M) (Fin N) ℂ :=
  (Real.sqrt (β_IB / (1 + β_IB)) : ℂ) • F_bar +
    (Real.sqrt (1 / (1 + β_IB)) : ℂ) • (Φ_d_sqrt * F * Φ_r_sqrt)

/-- Unfolding lemma for `ricianIRSBSChannel`. -/
theorem ricianIRSBSChannel_def {M N : ℕ} (β_IB : ℝ) (F_bar : Matrix (Fin M) (Fin N) ℂ)
    (Φ_d_sqrt : Matrix (Fin M) (Fin M) ℂ) (F : Matrix (Fin M) (Fin N) ℂ)
    (Φ_r_sqrt : Matrix (Fin N) (Fin N) ℂ) :
    ricianIRSBSChannel β_IB F_bar Φ_d_sqrt F Φ_r_sqrt =
      (Real.sqrt (β_IB / (1 + β_IB)) : ℂ) • F_bar +
        (Real.sqrt (1 / (1 + β_IB)) : ℂ) • (Φ_d_sqrt * F * Φ_r_sqrt) :=
  rfl

/-- Entrywise evaluation of `ricianIRSBSChannel`. -/
@[simp, grind =]
theorem ricianIRSBSChannel_apply {M N : ℕ} (β_IB : ℝ) (F_bar : Matrix (Fin M) (Fin N) ℂ)
    (Φ_d_sqrt : Matrix (Fin M) (Fin M) ℂ) (F : Matrix (Fin M) (Fin N) ℂ)
    (Φ_r_sqrt : Matrix (Fin N) (Fin N) ℂ) (m : Fin M) (n : Fin N) :
    ricianIRSBSChannel β_IB F_bar Φ_d_sqrt F Φ_r_sqrt m n =
      (Real.sqrt (β_IB / (1 + β_IB)) : ℂ) * F_bar m n +
        (Real.sqrt (1 / (1 + β_IB)) : ℂ) * (Φ_d_sqrt * F * Φ_r_sqrt) m n :=
  rfl

/-- When the Rician factor vanishes (`β_IB = 0`) and both correlation square-root matrices equal
the identity, `ricianIRSBSChannel` reduces to the Rayleigh NLoS matrix realization `F`. -/
@[simp]
theorem ricianIRSBSChannel_rayleigh {M N : ℕ} (F_bar : Matrix (Fin M) (Fin N) ℂ)
    (F : Matrix (Fin M) (Fin N) ℂ) :
    ricianIRSBSChannel 0 F_bar 1 F 1 = F := by
  simp [ricianIRSBSChannel_def]

/-- Isotropic complex covariance matrix `v • I_n` of dimension `n` with per-entry variance `v`. -/
def properComplexIsoCov (n : ℕ) (v : ℝ) : Matrix (Fin n) (Fin n) ℂ :=
  (v : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ)

/-- Unfolding lemma for `properComplexIsoCov`. -/
theorem properComplexIsoCov_def (n : ℕ) (v : ℝ) :
    properComplexIsoCov n v = (v : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ) :=
  rfl

/-- Entrywise evaluation of `properComplexIsoCov`. -/
@[simp, grind =]
theorem properComplexIsoCov_apply (n : ℕ) (v : ℝ) (i j : Fin n) :
    properComplexIsoCov n v i j = if i = j then (v : ℂ) else 0 := by
  by_cases h : i = j <;> simp [properComplexIsoCov_def, h]

/-- At zero variance (`v = 0`), `properComplexIsoCov` is the zero matrix. -/
@[simp]
theorem properComplexIsoCov_zero (n : ℕ) : properComplexIsoCov n 0 = 0 := by
  simp [properComplexIsoCov_def]

/-- Every isotropic real-scaled covariance matrix `properComplexIsoCov n v` is Hermitian. -/
theorem properComplexIsoCov_isHermitian (n : ℕ) (v : ℝ) :
    (properComplexIsoCov n v).IsHermitian := by
  ext i j
  simp only [Matrix.conjTranspose_apply, properComplexIsoCov_apply]
  split_ifs with h1 h2 h2
  · simp
  · exact absurd h1.symm h2
  · exact absurd h2.symm h1
  · simp

/-- For nonnegative variance `0 ≤ v`, `properComplexIsoCov n v` is positive semidefinite. -/
theorem properComplexIsoCov_posSemidef (n : ℕ) {v : ℝ} (hv : 0 ≤ v) :
    (properComplexIsoCov n v).PosSemidef := by
  have hdiag : properComplexIsoCov n v = Matrix.diagonal (fun _ ↦ (v : ℂ)) := by
    ext i j
    simp [properComplexIsoCov_apply, Matrix.diagonal_apply]
  rw [hdiag, Matrix.posSemidef_diagonal_iff]
  intro _
  exact RCLike.nonneg_iff.mpr ⟨hv, rfl⟩

/-- Zero-mean i.i.d. proper complex Gaussian law `CN(0, pathLoss * I_n)` for Rayleigh fading
channel vectors of length `n`. -/
def rayleighVecMeasure (n : ℕ) (pathLoss : ℝ) : Measure (Fin n → ℂ) :=
  TauCeti.Probability.properComplexGaussianMeasure 0 (properComplexIsoCov n pathLoss)

/-- Unfolding lemma for `rayleighVecMeasure`. -/
theorem rayleighVecMeasure_def (n : ℕ) (pathLoss : ℝ) :
    rayleighVecMeasure n pathLoss =
      TauCeti.Probability.properComplexGaussianMeasure 0 (properComplexIsoCov n pathLoss) :=
  rfl

/-- `rayleighVecMeasure` is a probability measure for all parameters. -/
instance isProbabilityMeasure_rayleighVecMeasure (n : ℕ) (pathLoss : ℝ) :
    IsProbabilityMeasure (rayleighVecMeasure n pathLoss) := by
  rw [rayleighVecMeasure_def]
  infer_instance

/-- Zero-mean additive white Gaussian noise (AWGN) law `CN(0, σSq * I_M)` at the `M`-antenna BS. -/
def awgnMeasure (M : ℕ) (σSq : ℝ) : Measure (Fin M → ℂ) :=
  TauCeti.Probability.properComplexGaussianMeasure 0 (properComplexIsoCov M σSq)

/-- Unfolding lemma for `awgnMeasure`. -/
theorem awgnMeasure_def (M : ℕ) (σSq : ℝ) :
    awgnMeasure M σSq =
      TauCeti.Probability.properComplexGaussianMeasure 0 (properComplexIsoCov M σSq) :=
  rfl

/-- `awgnMeasure` is a probability measure for all parameters. -/
instance isProbabilityMeasure_awgnMeasure (M : ℕ) (σSq : ℝ) :
    IsProbabilityMeasure (awgnMeasure M σSq) := by
  rw [awgnMeasure_def]
  infer_instance

/-- Second-order cross-moment `E[z_i * conj(z_j)]` under `rayleighVecMeasure n v` for `0 ≤ v`. -/
theorem integral_mul_conj_rayleighVecMeasure (n : ℕ) {v : ℝ} (hv : 0 ≤ v) (i j : Fin n) :
    ∫ z, z i * star (z j) ∂rayleighVecMeasure n v = if i = j then (v : ℂ) else 0 := by
  rw [rayleighVecMeasure_def]
  simpa [properComplexIsoCov_apply] using
    TauCeti.Probability.integral_mul_conj_sub_properComplexGaussianMeasure
      (0 : Fin n → ℂ) (properComplexIsoCov_posSemidef n hv) i j

/-- Mean squared modulus `E[‖z_i‖^2] = v` of each entry under `rayleighVecMeasure n v` for
`0 ≤ v`. -/
theorem integral_norm_sq_rayleighVecMeasure (n : ℕ) {v : ℝ} (hv : 0 ≤ v) (i : Fin n) :
    ∫ z, ‖z i‖ ^ 2 ∂rayleighVecMeasure n v = v := by
  rw [rayleighVecMeasure_def]
  simpa [properComplexIsoCov_apply] using
    TauCeti.Probability.integral_norm_sq_sub_eval_properComplexGaussianMeasure
      (0 : Fin n → ℂ) (properComplexIsoCov_posSemidef n hv) i

/-- Total expected squared norm `E[∑ i, ‖z_i‖^2] = n * v` under `rayleighVecMeasure n v` for
`0 ≤ v`. -/
theorem integral_sum_norm_sq_rayleighVecMeasure (n : ℕ) {v : ℝ} (hv : 0 ≤ v) :
    ∫ z, ∑ i, ‖z i‖ ^ 2 ∂rayleighVecMeasure n v = (n : ℝ) * v := by
  have hint : ∀ i ∈ (Finset.univ : Finset (Fin n)),
      Integrable (fun z : Fin n → ℂ ↦ ‖z i‖ ^ 2) (rayleighVecMeasure n v) := by
    intro i _
    rw [rayleighVecMeasure_def]
    simpa using TauCeti.Probability.integrable_norm_sq_sub_eval_properComplexGaussianMeasure
      (0 : Fin n → ℂ) (properComplexIsoCov n v) i
  rw [MeasureTheory.integral_finsetSum Finset.univ hint]
  simp [integral_norm_sq_rayleighVecMeasure n hv]

/-- Second-order cross-moment `E[n_i * conj(n_j)]` under `awgnMeasure M σSq` for `0 ≤ σSq`. -/
theorem integral_mul_conj_awgnMeasure (M : ℕ) {σSq : ℝ} (hσ : 0 ≤ σSq) (i j : Fin M) :
    ∫ n, n i * star (n j) ∂awgnMeasure M σSq = if i = j then (σSq : ℂ) else 0 :=
  integral_mul_conj_rayleighVecMeasure M hσ i j

/-- Total expected noise power `E[∑ m, ‖n_m‖^2] = M * σSq` under `awgnMeasure M σSq` for
`0 ≤ σSq`. -/
theorem integral_sum_norm_sq_awgnMeasure (M : ℕ) {σSq : ℝ} (hσ : 0 ≤ σSq) :
    ∫ n, ∑ m, ‖n m‖ ^ 2 ∂awgnMeasure M σSq = (M : ℝ) * σSq :=
  integral_sum_norm_sq_rayleighVecMeasure M hσ

/-! ### IRS Reflection Patterns, Pilot Constraints, Cascaded Channel, and Received Signals -/

/-- Valid IRS reflection coefficient constraint: either unit modulus (element on) or zero
(element off). -/
def IsValidReflectionCoeff (θ : ℂ) : Prop :=
  ‖θ‖ = 1 ∨ θ = 0

/-- Unfolding lemma for `IsValidReflectionCoeff`. -/
theorem isValidReflectionCoeff_def (θ : ℂ) :
    IsValidReflectionCoeff θ ↔ ‖θ‖ = 1 ∨ θ = 0 :=
  Iff.rfl

/-- Characterization of `IsValidReflectionCoeff`. -/
@[simp, grind =]
theorem isValidReflectionCoeff_iff (θ : ℂ) :
    IsValidReflectionCoeff θ ↔ ‖θ‖ = 1 ∨ θ = 0 :=
  Iff.rfl

/-- Zero (switched-off element) is a valid IRS reflection coefficient. -/
theorem isValidReflectionCoeff_zero : IsValidReflectionCoeff 0 :=
  Or.inr rfl

/-- Any unit-modulus complex phase shift is a valid IRS reflection coefficient. -/
theorem isValidReflectionCoeff_of_norm_eq_one {θ : ℂ} (hθ : ‖θ‖ = 1) :
    IsValidReflectionCoeff θ :=
  Or.inl hθ

/-- Every valid IRS reflection coefficient has modulus at most `1`. -/
theorem norm_le_one_of_isValidReflectionCoeff {θ : ℂ} (hθ : IsValidReflectionCoeff θ) :
    ‖θ‖ ≤ 1 := by
  rcases hθ with h1 | rfl
  · exact le_of_eq h1
  · simp

/-- Full-on IRS reflection pattern: every passive reflecting element is switched on with unit
modulus. -/
def IsFullOnReflection {N : ℕ} (θ : Fin N → ℂ) : Prop :=
  ∀ n, ‖θ n‖ = 1

/-- Unfolding lemma for `IsFullOnReflection`. -/
theorem isFullOnReflection_def {N : ℕ} (θ : Fin N → ℂ) :
    IsFullOnReflection θ ↔ ∀ n, ‖θ n‖ = 1 :=
  Iff.rfl

/-- Characterization of `IsFullOnReflection`. -/
@[simp, grind =]
theorem isFullOnReflection_iff {N : ℕ} (θ : Fin N → ℂ) :
    IsFullOnReflection θ ↔ ∀ n, ‖θ n‖ = 1 :=
  Iff.rfl

/-- Every entry of a full-on IRS reflection pattern is a valid reflection coefficient. -/
theorem isValidReflectionCoeff_of_isFullOnReflection {N : ℕ} {θ : Fin N → ℂ}
    (hθ : IsFullOnReflection θ) (n : Fin N) :
    IsValidReflectionCoeff (θ n) :=
  Or.inl (hθ n)

/-- Valid user pilot symbol constraint: either unit modulus (active pilot) or zero (silent). -/
def IsValidPilotSymbol (a : ℂ) : Prop :=
  ‖a‖ = 1 ∨ a = 0

/-- Unfolding lemma for `IsValidPilotSymbol`. -/
theorem isValidPilotSymbol_def (a : ℂ) :
    IsValidPilotSymbol a ↔ ‖a‖ = 1 ∨ a = 0 :=
  Iff.rfl

/-- Characterization of `IsValidPilotSymbol`. -/
@[simp, grind =]
theorem isValidPilotSymbol_iff (a : ℂ) :
    IsValidPilotSymbol a ↔ ‖a‖ = 1 ∨ a = 0 :=
  Iff.rfl

/-- Zero (silent user) is a valid pilot symbol. -/
theorem isValidPilotSymbol_zero : IsValidPilotSymbol 0 :=
  Or.inr rfl

/-- Unit pilot symbol `1` is a valid pilot symbol. -/
theorem isValidPilotSymbol_one : IsValidPilotSymbol 1 :=
  Or.inl norm_one

/-- Any unit-modulus complex pilot symbol is a valid pilot symbol. -/
theorem isValidPilotSymbol_of_norm_eq_one {a : ℂ} (ha : ‖a‖ = 1) :
    IsValidPilotSymbol a :=
  Or.inl ha

/-- Cascaded user-IRS-BS reflected channel matrix `H_k = G * diag(h_{r,k})`. -/
def cascadedReflectedChannel {M N : ℕ} (G : Matrix (Fin M) (Fin N) ℂ) (h_r : Fin N → ℂ) :
    Matrix (Fin M) (Fin N) ℂ :=
  G * Matrix.diagonal h_r

/-- Unfolding lemma for `cascadedReflectedChannel`. -/
theorem cascadedReflectedChannel_def {M N : ℕ} (G : Matrix (Fin M) (Fin N) ℂ)
    (h_r : Fin N → ℂ) :
    cascadedReflectedChannel G h_r = G * Matrix.diagonal h_r :=
  rfl

/-- Entrywise evaluation of `cascadedReflectedChannel`. -/
@[simp, grind =]
theorem cascadedReflectedChannel_apply {M N : ℕ} (G : Matrix (Fin M) (Fin N) ℂ)
    (h_r : Fin N → ℂ) (m : Fin M) (n : Fin N) :
    cascadedReflectedChannel G h_r m n = G m n * h_r n := by
  simp [cascadedReflectedChannel_def, Matrix.mul_diagonal]

/-- The `n`-th column of `cascadedReflectedChannel G h_r` is `h_r n` times the `n`-th column
of `G`. -/
theorem cascadedReflectedChannel_col {M N : ℕ} (G : Matrix (Fin M) (Fin N) ℂ)
    (h_r : Fin N → ℂ) (n : Fin N) :
    (cascadedReflectedChannel G h_r).col n = h_r n • G.col n := by
  ext m
  simp [mul_comm]

/-- Action of the cascaded reflected channel matrix on an IRS reflection vector `θ`. -/
theorem cascadedReflectedChannel_mulVec {M N : ℕ} (G : Matrix (Fin M) (Fin N) ℂ)
    (h_r : Fin N → ℂ) (θ : Fin N → ℂ) :
    cascadedReflectedChannel G h_r *ᵥ θ = fun m ↦ ∑ n, θ n * h_r n * G m n := by
  ext m
  simp only [Matrix.mulVec, dotProduct, cascadedReflectedChannel_apply]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  ring

/-- Expanded BS received signal vector in a single time slot with per-user transmit powers `p`,
direct channels `h_d`, user-IRS channels `h_r`, IRS-BS channel `G`, transmit symbols `s`, IRS
reflection vector `θ`, and BS noise vector `n`. -/
def receivedSignalExpanded {K M N : ℕ} (h_d : Fin K → Fin M → ℂ) (h_r : Fin K → Fin N → ℂ)
    (G : Matrix (Fin M) (Fin N) ℂ) (p : Fin K → ℝ) (s : Fin K → ℂ) (θ : Fin N → ℂ)
    (n : Fin M → ℂ) : Fin M → ℂ :=
  (∑ k : Fin K, ((Real.sqrt (p k) : ℂ) * s k) • h_d k) +
    (∑ k : Fin K, ∑ idx : Fin N,
      (θ idx * h_r k idx * ((Real.sqrt (p k) : ℂ) * s k)) • G.col idx) + n

/-- Unfolding lemma for `receivedSignalExpanded`. -/
theorem receivedSignalExpanded_def {K M N : ℕ} (h_d : Fin K → Fin M → ℂ)
    (h_r : Fin K → Fin N → ℂ) (G : Matrix (Fin M) (Fin N) ℂ) (p : Fin K → ℝ)
    (s : Fin K → ℂ) (θ : Fin N → ℂ) (n : Fin M → ℂ) :
    receivedSignalExpanded h_d h_r G p s θ n =
      (∑ k : Fin K, ((Real.sqrt (p k) : ℂ) * s k) • h_d k) +
        (∑ k : Fin K, ∑ idx : Fin N,
          (θ idx * h_r k idx * ((Real.sqrt (p k) : ℂ) * s k)) • G.col idx) + n :=
  rfl

/-- Entrywise evaluation of `receivedSignalExpanded` at BS antenna `m`. -/
@[simp, grind =]
theorem receivedSignalExpanded_apply {K M N : ℕ} (h_d : Fin K → Fin M → ℂ)
    (h_r : Fin K → Fin N → ℂ) (G : Matrix (Fin M) (Fin N) ℂ) (p : Fin K → ℝ)
    (s : Fin K → ℂ) (θ : Fin N → ℂ) (n : Fin M → ℂ) (m : Fin M) :
    receivedSignalExpanded h_d h_r G p s θ n m =
      (∑ k : Fin K, ((Real.sqrt (p k) : ℂ) * s k) * h_d k m) +
        (∑ k : Fin K, ∑ idx : Fin N,
          (θ idx * h_r k idx * ((Real.sqrt (p k) : ℂ) * s k)) * G m idx) + n m := by
  simp [receivedSignalExpanded_def, Finset.sum_apply]

/-- Compact BS received signal vector in a single time slot using equal user transmit power `p`
and cascaded reflected channel matrices `H`. -/
def receivedSignalCompact {K M N : ℕ} (h_d : Fin K → Fin M → ℂ)
    (H : Fin K → Matrix (Fin M) (Fin N) ℂ) (p : ℝ) (s : Fin K → ℂ) (θ : Fin N → ℂ)
    (n : Fin M → ℂ) : Fin M → ℂ :=
  (∑ k : Fin K, ((Real.sqrt p : ℂ) * s k) • (h_d k + H k *ᵥ θ)) + n

/-- Unfolding lemma for `receivedSignalCompact`. -/
theorem receivedSignalCompact_def {K M N : ℕ} (h_d : Fin K → Fin M → ℂ)
    (H : Fin K → Matrix (Fin M) (Fin N) ℂ) (p : ℝ) (s : Fin K → ℂ) (θ : Fin N → ℂ)
    (n : Fin M → ℂ) :
    receivedSignalCompact h_d H p s θ n =
      (∑ k : Fin K, ((Real.sqrt p : ℂ) * s k) • (h_d k + H k *ᵥ θ)) + n :=
  rfl

/-- Entrywise evaluation of `receivedSignalCompact` at BS antenna `m`. -/
@[simp, grind =]
theorem receivedSignalCompact_apply {K M N : ℕ} (h_d : Fin K → Fin M → ℂ)
    (H : Fin K → Matrix (Fin M) (Fin N) ℂ) (p : ℝ) (s : Fin K → ℂ) (θ : Fin N → ℂ)
    (n : Fin M → ℂ) (m : Fin M) :
    receivedSignalCompact h_d H p s θ n m =
      (∑ k : Fin K, ((Real.sqrt p : ℂ) * s k) * (h_d k m + (H k *ᵥ θ) m)) + n m := by
  simp [receivedSignalCompact_def, mul_add]

/-- When all users share the equal transmit power `p`, the expanded received signal model equals
the compact received signal model formed with `cascadedReflectedChannel`. -/
theorem receivedSignalExpanded_eq_receivedSignalCompact {K M N : ℕ}
    (h_d : Fin K → Fin M → ℂ) (h_r : Fin K → Fin N → ℂ)
    (G : Matrix (Fin M) (Fin N) ℂ) (p_vec : Fin K → ℝ) (p : ℝ)
    (hp : ∀ k, p_vec k = p) (s : Fin K → ℂ) (θ : Fin N → ℂ) (n : Fin M → ℂ) :
    receivedSignalExpanded h_d h_r G p_vec s θ n =
      receivedSignalCompact h_d (fun k ↦ cascadedReflectedChannel G (h_r k)) p s θ n := by
  ext m
  simp only [receivedSignalExpanded_apply, receivedSignalCompact_apply]
  have hmul : ∀ k : Fin K,
      (cascadedReflectedChannel G (h_r k) *ᵥ θ) m = ∑ idx : Fin N, θ idx * h_r k idx * G m idx :=
    fun k ↦ congrFun (cascadedReflectedChannel_mulVec G (h_r k) θ) m
  simp_rw [hmul, hp]
  rw [← Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [mul_add, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun idx _ ↦ ?_
  ring

/-- Total number of unknown scalar channel coefficients across all `K` direct channels in `ℂ^M`
and `K` cascaded reflected channels in `ℂ^(M × N)`. -/
theorem unknownChannelCoeffCount_eq (K M N : ℕ) :
    K * M + K * M * N = K * M * (N + 1) := by
  ring

/-- Reduced number of unknown scalar coefficients when representing the remaining `K - 1`
reflected channels via scaling vectors in `ℂ^N` relative to a single typical user's reflected
channel. -/
theorem reducedChannelCoeffCount_eq (K M N : ℕ) :
    K * M + M * N + (K - 1) * N = (K + N) * M + (K - 1) * N := by
  ring

/-- Subtraction form of the reduced unknown channel coefficient count for `K ≥ 1`. -/
theorem reducedChannelCoeffCount_eq_sub {K : ℕ} (hK : 1 ≤ K) (M N : ℕ) :
    K * M + M * N + (K - 1) * N = (K + N) * M + K * N - N := by
  have hN : N ≤ (K + N) * M + K * N := le_add_of_le_right (Nat.le_mul_of_pos_left N hK)
  zify [hK, hN]
  ring

/-- For `K ≥ 1` users and `M ≥ 1` BS antennas, the reduced parameterization requires at most as
many unknown coefficients as estimating all `K` reflected channels independently. -/
theorem reducedChannelCoeffCount_le_unknown {K M : ℕ} (hK : 1 ≤ K) (hM : 1 ≤ M) (N : ℕ) :
    K * M + M * N + (K - 1) * N ≤ K * M * (N + 1) := by
  zify [hK, hM]
  have hnonneg : 0 ≤ ((K : ℤ) - 1) * ((M : ℤ) - 1) * (N : ℤ) :=
    mul_nonneg (mul_nonneg (by omega) (by omega)) (by positivity)
  linarith

/-- Intended-domain benchmark check for a two-user, three-antenna BS, `2 × 2` IRS system:
the UPA spatial correlation matrix is Hermitian, the isotropic Rayleigh covariance is positive
semidefinite, the full-on reflection pattern satisfies the reflection constraint, and the expanded
and compact received signal models agree. -/
theorem systemModel_benchmark_two_user_upa :
    let h_d : Fin 2 → Fin 3 → ℂ := fun _ ↦ losDirectChannel 3 (fun _ ↦ 1) (1 / 2) 1 0
    let h_r : Fin 2 → Fin 4 → ℂ := fun _ ↦ losUserIRSChannel 4 2 (fun _ ↦ 1) (1 / 2) 1 0 0
    let G : Matrix (Fin 3) (Fin 4) ℂ :=
      losIRSBSChannel 3 4 2 (fun _ _ ↦ 1) (1 / 2) (1 / 2) 1 0 0 0
    let θ : Fin 4 → ℂ := fun _ ↦ 1
    (upaCorrMatrix 2 2 (1 / 2) (1 / 3)).IsHermitian ∧
      (properComplexIsoCov 3 (1 / 4)).PosSemidef ∧
      IsFullOnReflection θ ∧
      receivedSignalExpanded h_d h_r G (fun _ ↦ 2) (fun _ ↦ 1) θ 0 =
        receivedSignalCompact h_d (fun k ↦ cascadedReflectedChannel G (h_r k))
          2 (fun _ ↦ 1) θ 0 := by
  refine ⟨upaCorrMatrix_isHermitian 2 2 (1 / 2) (1 / 3),
    properComplexIsoCov_posSemidef 3 (by norm_num),
    fun _ ↦ norm_one,
    receivedSignalExpanded_eq_receivedSignalCompact _ _ _ _ 2 (fun _ ↦ rfl) _ _ _⟩

end Papers.arxiv_2101_03314

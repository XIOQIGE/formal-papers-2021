module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joydeep Majhi, Subir Ghosh, "Uncertainty
   Relations for the Relativistic Jackiw-Nair Anyon: A First Principles Derivation",
   arXiv:2107.09342 (v2), https://arxiv.org/abs/2107.09342, DOI:
   https://doi.org/10.1209/0295-5075/ad0670. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Topology.UniformSpace.UniformConvergence

/-!
# Electron Commutative Space in 3+1 Dimensions

Formalization of the 3+1-dimensional electron spherical angular integration and rescaled
potential `V_d^{(x,y)}(q)` from Section "Commutative space for electrons" of Joydeep Majhi and
Subir Ghosh, "Uncertainty Relations for the Relativistic Jackiw-Nair Anyon: A First Principles
Derivation" (`arXiv:2107.09342v2`, `EPL_clean.tex:391-437`).

The 3D radial differential operators, integration-by-parts eigenfunction bridge, `p = m d q`
radial dispersion rescaling, and variational proof of `σ₀ < σ_∞` and `σ₀ = 0` live in
`Papers.arxiv_2107_09342.ElectronCommutativeVariational`.

## Main declarations

- `electronEnergy`: relativistic electron dispersion `E = √(m ^ 2 + p ^ 2)`.
- `electronXGradTerm`, `electronYGradTerm`, `electronXCurvTerm`, `electronYCurvTerm`,
  `electronXSpinOrbitTerm`, `electronYSpinOrbitTerm`, `electronXHelicityTerm`,
  `electronYHelicityTerm`: spherical angular integrand terms for `Δx²` and `Δy²`.
- `electronXAngularIntegral_eq`, `electronYAngularIntegral_eq`: exact 2D angular integration over
  `(θ, φ) ∈ [0, π] × [0, 2π]` yielding `(4 * π / 3) * (...)`, with vanishing cross terms.
- `electronEq90_diff`, `electronEq90_witness`: explicit discrepancy check comparing the printed
  `EPL_clean.tex:394` `+ m / E` coefficient against the exact angular integral `- m / E`
  coefficient.
- `electronPotential`, `electronRadialCoeff_div_sq_rescaling`, `electronPotential_rescaling`:
  rescaled potential `V_d^{(x,y)}(q)` from `EPL_clean.tex:417`, its derivation from
  `electronRadialCoeff`, nonnegativity, strict positivity, sharp `3 / 4 * d ^ 2` uniform upper
  bound, uniform `d → 0` limit, pointwise `d → ∞` limit `1 / q ^ 2`, and `q → ∞` decay.

## Source correspondence

- `EPL_clean.tex:391-395` (and Supplemental Material / Ref. `bel`): spherical integrands and
  radial angular-averaged integrands for `Δx²` and `Δy²`.
- `EPL_clean.tex:406-424` (Fig. 5): radial rescaling and `V_d^{(x,y)}(q)`.
- `EPL_clean.tex:426-436`: asymptotic limits `d → 0`, `d → ∞`, and `q → ∞`.

## Formalization notes

1. `EPL_clean.tex:394` prints `1 + m / E + m ^ 2 * p ^ 2 / (4 * E ^ 4)` in the radial
   integrand, whereas exact angular integration of the spinor curvature term produces
   `1 - m / E + m ^ 2 * p ^ 2 / (4 * E ^ 4)` (differing by `2 * m / E > 0` for `m > 0`).
   Note that `EPL_clean.tex:406` subsequently uses the correct `- m / (E * p ^ 2)` sign.
2. `EPL_clean.tex:393` (Eq. 40) explicitly retains `4 * π / (3 * N ^ 2)` (so the normalization
   ratio relative to `N ^ 2 = 4 * π * ∫ p ^ 2 ‖f p‖ ^ 2` is `(4 * π / 3) / (4 * π) = 1 / 3`),
   and only passing to the radial ODE `EPL_clean.tex:406` (Eq. 42) and rescaled Eq. 43
   (`EPL_clean.tex:412`) omits this `1 / 3` factor. The minimum eigenvalue `σ₀ = 0` is invariant
   under this positive scalar factor.
-/

public section

noncomputable section

namespace Papers.arxiv_2107_09342

open scoped Topology

open Filter

/-! ### Relativistic Electron Energy -/

/-- Relativistic free electron energy `E = √(m ^ 2 + p ^ 2)` in `ħ = c = 1` units. -/
def electronEnergy (m p : ℝ) : ℝ := √(m ^ 2 + p ^ 2)

theorem electronEnergy_def : electronEnergy = fun m p ↦ √(m ^ 2 + p ^ 2) := by rfl

@[simp]
theorem electronEnergy_apply (m p : ℝ) : electronEnergy m p = √(m ^ 2 + p ^ 2) := by rfl

/-- The electron energy is nonnegative. -/
theorem electronEnergy_nonneg (m p : ℝ) : 0 ≤ electronEnergy m p := Real.sqrt_nonneg _

/-- The electron energy is strictly positive whenever `m > 0`. -/
theorem electronEnergy_pos {m p : ℝ} (hm : 0 < m) : 0 < electronEnergy m p := by
  rw [electronEnergy_apply]; exact Real.sqrt_pos.mpr (by positivity)

/-- The electron energy is strictly positive whenever `p > 0`. -/
theorem electronEnergy_pos_of_pos_mom {m p : ℝ} (hp : 0 < p) : 0 < electronEnergy m p := by
  rw [electronEnergy_apply]; exact Real.sqrt_pos.mpr (by positivity)

/-- Square of the relativistic electron energy: `E ^ 2 = m ^ 2 + p ^ 2`. -/
theorem electronEnergy_sq (m p : ℝ) : electronEnergy m p ^ 2 = m ^ 2 + p ^ 2 := by
  rw [electronEnergy_apply, Real.sq_sqrt (by positivity)]

/-- For `m ≥ 0`, the mass satisfies `m ≤ electronEnergy m p`. -/
theorem le_electronEnergy {m p : ℝ} (hm : 0 ≤ m) : m ≤ electronEnergy m p := by
  rw [electronEnergy_apply]
  calc m = √(m ^ 2) := (Real.sqrt_sq hm).symm
    _ ≤ √(m ^ 2 + p ^ 2) := Real.sqrt_le_sqrt (le_add_of_nonneg_right (sq_nonneg p))

/-- For `m ≥ 0`, the dimensionless ratio `m / E` is at most `1`. -/
theorem div_electronEnergy_le_one {m p : ℝ} (hm : 0 ≤ m) : m / electronEnergy m p ≤ 1 := by
  by_cases hE : electronEnergy m p = 0
  · rw [hE, div_zero]; exact zero_le_one
  · have hpos : 0 < electronEnergy m p :=
      lt_of_le_of_ne (electronEnergy_nonneg m p) (Ne.symm hE)
    exact (div_le_one hpos).mpr (le_electronEnergy hm)

/-- For `m ≥ 0`, the spin-curvature factor `1 - m / E` is nonnegative. -/
theorem one_sub_div_electronEnergy_nonneg {m p : ℝ} (hm : 0 ≤ m) :
    0 ≤ 1 - m / electronEnergy m p :=
  sub_nonneg.mpr (div_electronEnergy_le_one hm)

/-- Scaling of `electronEnergy` under the dimensionless momentum substitution `p = m * d * q`. -/
theorem electronEnergy_rescaling {m d q : ℝ} (hm : 0 < m) :
    electronEnergy m (m * d * q) = m * √(1 + d ^ 2 * q ^ 2) := by
  rw [electronEnergy_apply]
  have h1 : m ^ 2 + (m * d * q) ^ 2 = m ^ 2 * (1 + d ^ 2 * q ^ 2) := by ring
  rw [h1, Real.sqrt_mul (sq_nonneg m), Real.sqrt_sq hm.le]

/-! ### Spherical Angular Integrands and Exact 2D Integration -/

/-- Radial gradient term in `Δx²` (`EPL_clean.tex:391-395`) for a radial profile
(`∂_θ f = ∂_φ f = 0`). -/
def electronXGradTerm (p : ℝ) (f' : ℝ → ℂ) (θ φ : ℝ) : ℝ :=
  p ^ 2 * (Real.sin θ * Real.cos φ) ^ 2 * ‖f' p‖ ^ 2

theorem electronXGradTerm_def :
    electronXGradTerm = fun p f' θ φ ↦ p ^ 2 * (Real.sin θ * Real.cos φ) ^ 2 * ‖f' p‖ ^ 2 := by
  rfl

@[simp]
theorem electronXGradTerm_apply (p : ℝ) (f' : ℝ → ℂ) (θ φ : ℝ) :
    electronXGradTerm p f' θ φ = p ^ 2 * (Real.sin θ * Real.cos φ) ^ 2 * ‖f' p‖ ^ 2 := by rfl

/-- Radial gradient term in `Δy²` (Supplemental Material / Ref. `bel`) for a radial profile. -/
def electronYGradTerm (p : ℝ) (f' : ℝ → ℂ) (θ φ : ℝ) : ℝ :=
  p ^ 2 * (Real.sin θ * Real.sin φ) ^ 2 * ‖f' p‖ ^ 2

theorem electronYGradTerm_def :
    electronYGradTerm = fun p f' θ φ ↦ p ^ 2 * (Real.sin θ * Real.sin φ) ^ 2 * ‖f' p‖ ^ 2 := by
  rfl

@[simp]
theorem electronYGradTerm_apply (p : ℝ) (f' : ℝ → ℂ) (θ φ : ℝ) :
    electronYGradTerm p f' θ φ = p ^ 2 * (Real.sin θ * Real.sin φ) ^ 2 * ‖f' p‖ ^ 2 := by rfl

/-- Spinor curvature term in `Δx²` (`EPL_clean.tex:391-395`) for a radial profile. -/
def electronXCurvTerm (m p : ℝ) (f : ℝ → ℂ) (θ φ : ℝ) : ℝ :=
  ((1 / 2 : ℝ) * (1 - Real.sin θ ^ 2 * Real.cos φ ^ 2) * (1 - m / electronEnergy m p) +
    m ^ 2 * p ^ 2 / (4 * electronEnergy m p ^ 4) * Real.sin θ ^ 2 * Real.cos φ ^ 2) * ‖f p‖ ^ 2

theorem electronXCurvTerm_def :
    electronXCurvTerm = fun m p f θ φ ↦
      ((1 / 2 : ℝ) * (1 - Real.sin θ ^ 2 * Real.cos φ ^ 2) * (1 - m / electronEnergy m p) +
        m ^ 2 * p ^ 2 / (4 * electronEnergy m p ^ 4) * Real.sin θ ^ 2 * Real.cos φ ^ 2) *
          ‖f p‖ ^ 2 := by rfl

@[simp]
theorem electronXCurvTerm_apply (m p : ℝ) (f : ℝ → ℂ) (θ φ : ℝ) :
    electronXCurvTerm m p f θ φ =
      ((1 / 2 : ℝ) * (1 - Real.sin θ ^ 2 * Real.cos φ ^ 2) * (1 - m / electronEnergy m p) +
        m ^ 2 * p ^ 2 / (4 * electronEnergy m p ^ 4) * Real.sin θ ^ 2 * Real.cos φ ^ 2) *
          ‖f p‖ ^ 2 := by rfl

/-- Spinor curvature term in `Δy²` (Supplemental Material / Ref. `bel`) for a radial profile. -/
def electronYCurvTerm (m p : ℝ) (f : ℝ → ℂ) (θ φ : ℝ) : ℝ :=
  ((1 / 2 : ℝ) * (1 - Real.sin θ ^ 2 * Real.sin φ ^ 2) * (1 - m / electronEnergy m p) +
    m ^ 2 * p ^ 2 / (4 * electronEnergy m p ^ 4) * Real.sin θ ^ 2 * Real.sin φ ^ 2) * ‖f p‖ ^ 2

theorem electronYCurvTerm_def :
    electronYCurvTerm = fun m p f θ φ ↦
      ((1 / 2 : ℝ) * (1 - Real.sin θ ^ 2 * Real.sin φ ^ 2) * (1 - m / electronEnergy m p) +
        m ^ 2 * p ^ 2 / (4 * electronEnergy m p ^ 4) * Real.sin θ ^ 2 * Real.sin φ ^ 2) *
          ‖f p‖ ^ 2 := by rfl

@[simp]
theorem electronYCurvTerm_apply (m p : ℝ) (f : ℝ → ℂ) (θ φ : ℝ) :
    electronYCurvTerm m p f θ φ =
      ((1 / 2 : ℝ) * (1 - Real.sin θ ^ 2 * Real.sin φ ^ 2) * (1 - m / electronEnergy m p) +
        m ^ 2 * p ^ 2 / (4 * electronEnergy m p ^ 4) * Real.sin θ ^ 2 * Real.sin φ ^ 2) *
          ‖f p‖ ^ 2 := by rfl

/-- Spin-orbit cross term in `Δx²` (`EPL_clean.tex:391-395`) for a radial profile `f` with
derivative `f'`. -/
def electronXSpinOrbitTerm (m p s : ℝ) (f f' : ℝ → ℂ) (θ φ : ℝ) : ℝ :=
  ((Complex.I * (s : ℂ) / 2) * ((1 - m / electronEnergy m p : ℝ) : ℂ) * (p : ℂ) *
    ((Real.sin θ * Real.sin φ : ℝ) : ℂ) *
    (star (f p) * ((Real.sin θ * Real.cos φ : ℝ) * f' p) -
      f p * ((Real.sin θ * Real.cos φ : ℝ) * star (f' p)))).re

theorem electronXSpinOrbitTerm_def :
    electronXSpinOrbitTerm = fun m p (s : ℝ) f f' θ φ ↦
      ((Complex.I * (s : ℂ) / 2) * ((1 - m / electronEnergy m p : ℝ) : ℂ) * (p : ℂ) *
        ((Real.sin θ * Real.sin φ : ℝ) : ℂ) *
        (star (f p) * ((Real.sin θ * Real.cos φ : ℝ) * f' p) -
          f p * ((Real.sin θ * Real.cos φ : ℝ) * star (f' p)))).re := by rfl

@[simp]
theorem electronXSpinOrbitTerm_apply (m p s : ℝ) (f f' : ℝ → ℂ) (θ φ : ℝ) :
    electronXSpinOrbitTerm m p s f f' θ φ =
      ((Complex.I * (s : ℂ) / 2) * ((1 - m / electronEnergy m p : ℝ) : ℂ) * (p : ℂ) *
        ((Real.sin θ * Real.sin φ : ℝ) : ℂ) *
        (star (f p) * ((Real.sin θ * Real.cos φ : ℝ) * f' p) -
          f p * ((Real.sin θ * Real.cos φ : ℝ) * star (f' p)))).re := by rfl

/-- Spin-orbit cross term in `Δy²` (Supplemental Material / Ref. `bel`) for a radial profile
`f`. -/
def electronYSpinOrbitTerm (m p s : ℝ) (f f' : ℝ → ℂ) (θ φ : ℝ) : ℝ :=
  (-(Complex.I * (s : ℂ) / 2) * ((1 - m / electronEnergy m p : ℝ) : ℂ) * (p : ℂ) *
    ((Real.sin θ * Real.cos φ : ℝ) : ℂ) *
    (star (f p) * ((Real.sin θ * Real.sin φ : ℝ) * f' p) -
      f p * ((Real.sin θ * Real.sin φ : ℝ) * star (f' p)))).re

theorem electronYSpinOrbitTerm_def :
    electronYSpinOrbitTerm = fun m p (s : ℝ) f f' θ φ ↦
      (-(Complex.I * (s : ℂ) / 2) * ((1 - m / electronEnergy m p : ℝ) : ℂ) * (p : ℂ) *
        ((Real.sin θ * Real.cos φ : ℝ) : ℂ) *
        (star (f p) * ((Real.sin θ * Real.sin φ : ℝ) * f' p) -
          f p * ((Real.sin θ * Real.sin φ : ℝ) * star (f' p)))).re := by rfl

@[simp]
theorem electronYSpinOrbitTerm_apply (m p s : ℝ) (f f' : ℝ → ℂ) (θ φ : ℝ) :
    electronYSpinOrbitTerm m p s f f' θ φ =
      (-(Complex.I * (s : ℂ) / 2) * ((1 - m / electronEnergy m p : ℝ) : ℂ) * (p : ℂ) *
        ((Real.sin θ * Real.cos φ : ℝ) : ℂ) *
        (star (f p) * ((Real.sin θ * Real.sin φ : ℝ) * f' p) -
          f p * ((Real.sin θ * Real.sin φ : ℝ) * star (f' p)))).re := by rfl

/-- Helicity-mixing cross term in `Δx²` (`EPL_clean.tex:391-395`) for radial polarization
profiles. -/
def electronXHelicityTerm (m p : ℝ) (fPlus fPlus' fMinus fMinus' : ℝ → ℂ) (θ φ : ℝ) : ℝ :=
  -((1 / 2 : ℝ) * (1 - m / electronEnergy m p) * p * Real.cos θ) *
    (let z := star (fPlus p) * ((Real.sin θ * Real.cos φ : ℝ) * fMinus' p) -
      fMinus p * ((Real.sin θ * Real.cos φ : ℝ) * star (fPlus' p))
    (z + star z).re)

theorem electronXHelicityTerm_def :
    electronXHelicityTerm =
      fun m p (fPlus fPlus' fMinus fMinus' : ℝ → ℂ) θ φ ↦
        -((1 / 2 : ℝ) * (1 - m / electronEnergy m p) * p * Real.cos θ) *
          (let z := star (fPlus p) * ((Real.sin θ * Real.cos φ : ℝ) * fMinus' p) -
            fMinus p * ((Real.sin θ * Real.cos φ : ℝ) * star (fPlus' p))
          (z + star z).re) := by rfl

@[simp]
theorem electronXHelicityTerm_apply (m p : ℝ)
    (fPlus fPlus' fMinus fMinus' : ℝ → ℂ) (θ φ : ℝ) :
    electronXHelicityTerm m p fPlus fPlus' fMinus fMinus' θ φ =
      -((1 / 2 : ℝ) * (1 - m / electronEnergy m p) * p * Real.cos θ) *
        (let z := star (fPlus p) * ((Real.sin θ * Real.cos φ : ℝ) * fMinus' p) -
          fMinus p * ((Real.sin θ * Real.cos φ : ℝ) * star (fPlus' p))
        (z + star z).re) := by rfl

/-- Helicity-mixing cross term in `Δy²` (Supplemental Material / Ref. `bel`) for radial
polarization profiles. -/
def electronYHelicityTerm (m p : ℝ) (fPlus fPlus' fMinus fMinus' : ℝ → ℂ) (θ φ : ℝ) : ℝ :=
  -((1 / 2 : ℝ) * (1 - m / electronEnergy m p) * p * Real.cos θ) *
    (let z := Complex.I * (star (fPlus p) * ((Real.sin θ * Real.sin φ : ℝ) * fMinus' p) -
      fMinus p * ((Real.sin θ * Real.sin φ : ℝ) * star (fPlus' p)))
    (z + star z).re)

theorem electronYHelicityTerm_def :
    electronYHelicityTerm =
      fun m p (fPlus fPlus' fMinus fMinus' : ℝ → ℂ) θ φ ↦
        -((1 / 2 : ℝ) * (1 - m / electronEnergy m p) * p * Real.cos θ) *
          (let z := Complex.I * (star (fPlus p) * ((Real.sin θ * Real.sin φ : ℝ) * fMinus' p) -
            fMinus p * ((Real.sin θ * Real.sin φ : ℝ) * star (fPlus' p)))
          (z + star z).re) := by rfl

@[simp]
theorem electronYHelicityTerm_apply (m p : ℝ)
    (fPlus fPlus' fMinus fMinus' : ℝ → ℂ) (θ φ : ℝ) :
    electronYHelicityTerm m p fPlus fPlus' fMinus fMinus' θ φ =
      -((1 / 2 : ℝ) * (1 - m / electronEnergy m p) * p * Real.cos θ) *
        (let z := Complex.I * (star (fPlus p) * ((Real.sin θ * Real.sin φ : ℝ) * fMinus' p) -
          fMinus p * ((Real.sin θ * Real.sin φ : ℝ) * star (fPlus' p)))
        (z + star z).re) := by rfl

/-- Exact radial spin-independent coefficient multiplying `‖f p‖ ^ 2` after angular integration. -/
def electronRadialCoeff (m p : ℝ) : ℝ :=
  1 - m / electronEnergy m p + m ^ 2 * p ^ 2 / (4 * electronEnergy m p ^ 4)

theorem electronRadialCoeff_def :
    electronRadialCoeff = fun m p ↦
      1 - m / electronEnergy m p + m ^ 2 * p ^ 2 / (4 * electronEnergy m p ^ 4) := by rfl

@[simp]
theorem electronRadialCoeff_apply (m p : ℝ) :
    electronRadialCoeff m p =
      1 - m / electronEnergy m p + m ^ 2 * p ^ 2 / (4 * electronEnergy m p ^ 4) := by rfl

/-- Printed `EPL_clean.tex:394` radial coefficient containing `+ m / E` instead of `- m / E`. -/
def electronEq90TypoCoeff (m p : ℝ) : ℝ :=
  1 + m / electronEnergy m p + m ^ 2 * p ^ 2 / (4 * electronEnergy m p ^ 4)

theorem electronEq90TypoCoeff_def :
    electronEq90TypoCoeff = fun m p ↦
      1 + m / electronEnergy m p + m ^ 2 * p ^ 2 / (4 * electronEnergy m p ^ 4) := by rfl

@[simp]
theorem electronEq90TypoCoeff_apply (m p : ℝ) :
    electronEq90TypoCoeff m p =
      1 + m / electronEnergy m p + m ^ 2 * p ^ 2 / (4 * electronEnergy m p ^ 4) := by rfl

private lemma integral_cos_sq_two_pi :
    ∫ φ in (0 : ℝ)..(2 * Real.pi), Real.cos φ ^ 2 = Real.pi := by
  rw [integral_cos_sq]; simp [Real.sin_two_pi]

private lemma integral_sin_sq_two_pi :
    ∫ φ in (0 : ℝ)..(2 * Real.pi), Real.sin φ ^ 2 = Real.pi := by
  rw [integral_sin_sq]; simp [Real.sin_two_pi]

private lemma integral_sin_mul_cos_two_pi :
    ∫ φ in (0 : ℝ)..(2 * Real.pi), Real.sin φ * Real.cos φ = 0 := by
  rw [integral_sin_mul_cos₁]; simp [Real.sin_two_pi]

private lemma integral_cos_two_pi :
    ∫ φ in (0 : ℝ)..(2 * Real.pi), Real.cos φ = 0 := by
  rw [integral_cos]; simp [Real.sin_two_pi]

private lemma integral_sin_two_pi :
    ∫ φ in (0 : ℝ)..(2 * Real.pi), Real.sin φ = 0 := by
  rw [integral_sin]; simp [Real.cos_two_pi]

private lemma integral_sin_pi :
    ∫ θ in (0 : ℝ)..Real.pi, Real.sin θ = 2 := by
  rw [integral_sin]; simp [Real.cos_pi]; norm_num

private lemma integral_sin_pow_three_pi :
    ∫ θ in (0 : ℝ)..Real.pi, Real.sin θ ^ 3 = 4 / 3 := by
  rw [integral_sin_pow_three]; simp [Real.cos_pi]; norm_num

/-- Total solid angle `∫ θ in 0..π, ∫ φ in 0..2π, sin θ = 4 * π`. -/
theorem electronSphericalVolume :
    ∫ θ in (0 : ℝ)..Real.pi, ∫ _φ in (0 : ℝ)..(2 * Real.pi), Real.sin θ = 4 * Real.pi := by
  simp only [intervalIntegral.integral_const, sub_zero, smul_eq_mul]
  rw [intervalIntegral.integral_const_mul, integral_sin_pi]; ring

private lemma inner_sin_mul_sin_cos_sq (θ : ℝ) :
    ∫ φ in (0 : ℝ)..(2 * Real.pi), Real.sin θ * (Real.sin θ * Real.cos φ) ^ 2 =
      Real.sin θ ^ 3 * Real.pi := by
  have hfun : (fun φ : ℝ ↦ Real.sin θ * (Real.sin θ * Real.cos φ) ^ 2) =
      fun φ ↦ Real.sin θ ^ 3 * Real.cos φ ^ 2 := by ext φ; ring
  rw [hfun, intervalIntegral.integral_const_mul, integral_cos_sq_two_pi]

private lemma inner_sin_mul_sin_sin_sq (θ : ℝ) :
    ∫ φ in (0 : ℝ)..(2 * Real.pi), Real.sin θ * (Real.sin θ * Real.sin φ) ^ 2 =
      Real.sin θ ^ 3 * Real.pi := by
  have hfun : (fun φ : ℝ ↦ Real.sin θ * (Real.sin θ * Real.sin φ) ^ 2) =
      fun φ ↦ Real.sin θ ^ 3 * Real.sin φ ^ 2 := by ext φ; ring
  rw [hfun, intervalIntegral.integral_const_mul, integral_sin_sq_two_pi]

private lemma inner_sin_mul_curv_x (θ : ℝ) :
    ∫ φ in (0 : ℝ)..(2 * Real.pi),
      Real.sin θ * ((1 / 2 : ℝ) * (1 - Real.sin θ ^ 2 * Real.cos φ ^ 2)) =
        Real.pi * Real.sin θ - (Real.pi / 2) * Real.sin θ ^ 3 := by
  have hfun : (fun φ : ℝ ↦ Real.sin θ * ((1 / 2 : ℝ) * (1 - Real.sin θ ^ 2 * Real.cos φ ^ 2))) =
      fun φ ↦ (1 / 2 : ℝ) * Real.sin θ - (1 / 2 * Real.sin θ ^ 3) * Real.cos φ ^ 2 := by
    ext φ; ring
  rw [hfun, intervalIntegral.integral_sub intervalIntegrable_const
    ((by fun_prop : Continuous fun φ ↦ _).intervalIntegrable _ _)]
  rw [intervalIntegral.integral_const, intervalIntegral.integral_const_mul,
    integral_cos_sq_two_pi]
  simp only [sub_zero, smul_eq_mul]; ring

private lemma inner_sin_mul_curv_y (θ : ℝ) :
    ∫ φ in (0 : ℝ)..(2 * Real.pi),
      Real.sin θ * ((1 / 2 : ℝ) * (1 - Real.sin θ ^ 2 * Real.sin φ ^ 2)) =
        Real.pi * Real.sin θ - (Real.pi / 2) * Real.sin θ ^ 3 := by
  have hfun : (fun φ : ℝ ↦ Real.sin θ * ((1 / 2 : ℝ) * (1 - Real.sin θ ^ 2 * Real.sin φ ^ 2))) =
      fun φ ↦ (1 / 2 : ℝ) * Real.sin θ - (1 / 2 * Real.sin θ ^ 3) * Real.sin φ ^ 2 := by
    ext φ; ring
  rw [hfun, intervalIntegral.integral_sub intervalIntegrable_const
    ((by fun_prop : Continuous fun φ ↦ _).intervalIntegrable _ _)]
  rw [intervalIntegral.integral_const, intervalIntegral.integral_const_mul,
    integral_sin_sq_two_pi]
  simp only [sub_zero, smul_eq_mul]; ring

/-- Angular integral for the `Δx²` gradient factor: `∫ sin θ (sin θ cos φ)² = 4π / 3`. -/
theorem integral_sin_mul_sin_cos_sq :
    ∫ θ in (0 : ℝ)..Real.pi, ∫ φ in (0 : ℝ)..(2 * Real.pi),
      Real.sin θ * (Real.sin θ * Real.cos φ) ^ 2 = 4 * Real.pi / 3 := by
  simp_rw [inner_sin_mul_sin_cos_sq, intervalIntegral.integral_mul_const, integral_sin_pow_three_pi]
  ring

/-- Angular integral for the `Δy²` gradient factor: `∫ sin θ (sin θ sin φ)² = 4π / 3`. -/
theorem integral_sin_mul_sin_sin_sq :
    ∫ θ in (0 : ℝ)..Real.pi, ∫ φ in (0 : ℝ)..(2 * Real.pi),
      Real.sin θ * (Real.sin θ * Real.sin φ) ^ 2 = 4 * Real.pi / 3 := by
  simp_rw [inner_sin_mul_sin_sin_sq, intervalIntegral.integral_mul_const, integral_sin_pow_three_pi]
  ring

/-- Angular integral for `Δx²` curvature: `∫ sin θ * (1/2)*(1 - sin² θ cos² φ) = 4π / 3`. -/
theorem integral_sin_mul_curv_x :
    ∫ θ in (0 : ℝ)..Real.pi, ∫ φ in (0 : ℝ)..(2 * Real.pi),
      Real.sin θ * ((1 / 2 : ℝ) * (1 - Real.sin θ ^ 2 * Real.cos φ ^ 2)) = 4 * Real.pi / 3 := by
  simp_rw [inner_sin_mul_curv_x]
  rw [intervalIntegral.integral_sub ((by fun_prop : Continuous fun θ ↦ _).intervalIntegrable _ _)
    ((by fun_prop : Continuous fun θ ↦ _).intervalIntegrable _ _)]
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    integral_sin_pi, integral_sin_pow_three_pi]; ring

/-- Angular integral for `Δy²` curvature: `∫ sin θ * (1/2)*(1 - sin² θ sin² φ) = 4π / 3`. -/
theorem integral_sin_mul_curv_y :
    ∫ θ in (0 : ℝ)..Real.pi, ∫ φ in (0 : ℝ)..(2 * Real.pi),
      Real.sin θ * ((1 / 2 : ℝ) * (1 - Real.sin θ ^ 2 * Real.sin φ ^ 2)) = 4 * Real.pi / 3 := by
  simp_rw [inner_sin_mul_curv_y]
  rw [intervalIntegral.integral_sub ((by fun_prop : Continuous fun θ ↦ _).intervalIntegrable _ _)
    ((by fun_prop : Continuous fun θ ↦ _).intervalIntegrable _ _)]
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    integral_sin_pi, integral_sin_pow_three_pi]; ring

private lemma inner_electronXSpinOrbitTerm (m p s : ℝ) (f f' : ℝ → ℂ) (θ : ℝ) :
    ∫ φ in (0 : ℝ)..(2 * Real.pi), Real.sin θ * electronXSpinOrbitTerm m p s f f' θ φ = 0 := by
  let K : ℂ := (Complex.I * (s : ℂ) / 2) * ((1 - m / electronEnergy m p : ℝ) : ℂ) * (p : ℂ)
  let C : ℝ := (K * (star (f p) * f' p - f p * star (f' p))).re
  have hfun : (fun φ : ℝ ↦ Real.sin θ * electronXSpinOrbitTerm m p s f f' θ φ) =
      fun φ ↦ (Real.sin θ ^ 3 * C) * (Real.sin φ * Real.cos φ) := by
    ext φ; simp only [electronXSpinOrbitTerm_apply]
    have h1 : K * ((Real.sin θ * Real.sin φ : ℝ) : ℂ) *
        (star (f p) * ((Real.sin θ * Real.cos φ : ℝ) * f' p) -
          f p * ((Real.sin θ * Real.cos φ : ℝ) * star (f' p))) =
        ((Real.sin θ ^ 2 * (Real.sin φ * Real.cos φ) : ℝ) : ℂ) *
          (K * (star (f p) * f' p - f p * star (f' p))) := by push_cast; ring
    change Real.sin θ * (K * ((Real.sin θ * Real.sin φ : ℝ) : ℂ) *
      (star (f p) * ((Real.sin θ * Real.cos φ : ℝ) * f' p) -
        f p * ((Real.sin θ * Real.cos φ : ℝ) * star (f' p)))).re =
      Real.sin θ ^ 3 * C * (Real.sin φ * Real.cos φ)
    rw [h1, Complex.re_ofReal_mul]
    change Real.sin θ * (Real.sin θ ^ 2 * (Real.sin φ * Real.cos φ) * C) =
      Real.sin θ ^ 3 * C * (Real.sin φ * Real.cos φ)
    ring
  rw [hfun, intervalIntegral.integral_const_mul, integral_sin_mul_cos_two_pi, mul_zero]

private lemma inner_electronYSpinOrbitTerm (m p s : ℝ) (f f' : ℝ → ℂ) (θ : ℝ) :
    ∫ φ in (0 : ℝ)..(2 * Real.pi), Real.sin θ * electronYSpinOrbitTerm m p s f f' θ φ = 0 := by
  let K : ℂ := -(Complex.I * (s : ℂ) / 2) * ((1 - m / electronEnergy m p : ℝ) : ℂ) * (p : ℂ)
  let C : ℝ := (K * (star (f p) * f' p - f p * star (f' p))).re
  have hfun : (fun φ : ℝ ↦ Real.sin θ * electronYSpinOrbitTerm m p s f f' θ φ) =
      fun φ ↦ (Real.sin θ ^ 3 * C) * (Real.sin φ * Real.cos φ) := by
    ext φ; simp only [electronYSpinOrbitTerm_apply]
    have h1 : K * ((Real.sin θ * Real.cos φ : ℝ) : ℂ) *
        (star (f p) * ((Real.sin θ * Real.sin φ : ℝ) * f' p) -
          f p * ((Real.sin θ * Real.sin φ : ℝ) * star (f' p))) =
        ((Real.sin θ ^ 2 * (Real.sin φ * Real.cos φ) : ℝ) : ℂ) *
          (K * (star (f p) * f' p - f p * star (f' p))) := by push_cast; ring
    change Real.sin θ * (K * ((Real.sin θ * Real.cos φ : ℝ) : ℂ) *
      (star (f p) * ((Real.sin θ * Real.sin φ : ℝ) * f' p) -
        f p * ((Real.sin θ * Real.sin φ : ℝ) * star (f' p)))).re =
      Real.sin θ ^ 3 * C * (Real.sin φ * Real.cos φ)
    rw [h1, Complex.re_ofReal_mul]
    change Real.sin θ * (Real.sin θ ^ 2 * (Real.sin φ * Real.cos φ) * C) =
      Real.sin θ ^ 3 * C * (Real.sin φ * Real.cos φ)
    ring
  rw [hfun, intervalIntegral.integral_const_mul, integral_sin_mul_cos_two_pi, mul_zero]

private lemma inner_electronXHelicityTerm (m p : ℝ)
    (fPlus fPlus' fMinus fMinus' : ℝ → ℂ) (θ : ℝ) :
    ∫ φ in (0 : ℝ)..(2 * Real.pi),
      Real.sin θ * electronXHelicityTerm m p fPlus fPlus' fMinus fMinus' θ φ = 0 := by
  let w₀ : ℂ := star (fPlus p) * fMinus' p - fMinus p * star (fPlus' p)
  let C : ℝ :=
    -((1 / 2 : ℝ) * (1 - m / electronEnergy m p) * p * Real.cos θ) * (w₀ + star w₀).re
  have hfun : (fun φ : ℝ ↦
      Real.sin θ * electronXHelicityTerm m p fPlus fPlus' fMinus fMinus' θ φ) =
      fun φ ↦ (Real.sin θ ^ 2 * C) * Real.cos φ := by
    ext φ; simp only [electronXHelicityTerm_apply]
    have hz : (star (fPlus p) * ((Real.sin θ * Real.cos φ : ℝ) * fMinus' p) -
        fMinus p * ((Real.sin θ * Real.cos φ : ℝ) * star (fPlus' p))) +
        star (star (fPlus p) * ((Real.sin θ * Real.cos φ : ℝ) * fMinus' p) -
          fMinus p * ((Real.sin θ * Real.cos φ : ℝ) * star (fPlus' p))) =
        ((Real.sin θ * Real.cos φ : ℝ) : ℂ) * (w₀ + star w₀) := by
      simp only [w₀, star_sub, star_mul, Complex.star_def, Complex.conj_ofReal]; push_cast; ring
    rw [hz, Complex.re_ofReal_mul]
    change Real.sin θ * (-((1 / 2 : ℝ) * (1 - m / electronEnergy m p) * p * Real.cos θ) *
      (Real.sin θ * Real.cos φ * (w₀ + star w₀).re)) = Real.sin θ ^ 2 * C * Real.cos φ
    simp only [C]; ring
  rw [hfun, intervalIntegral.integral_const_mul, integral_cos_two_pi, mul_zero]

private lemma inner_electronYHelicityTerm (m p : ℝ)
    (fPlus fPlus' fMinus fMinus' : ℝ → ℂ) (θ : ℝ) :
    ∫ φ in (0 : ℝ)..(2 * Real.pi),
      Real.sin θ * electronYHelicityTerm m p fPlus fPlus' fMinus fMinus' θ φ = 0 := by
  let w₀ : ℂ := Complex.I * (star (fPlus p) * fMinus' p - fMinus p * star (fPlus' p))
  let C : ℝ :=
    -((1 / 2 : ℝ) * (1 - m / electronEnergy m p) * p * Real.cos θ) * (w₀ + star w₀).re
  have hfun : (fun φ : ℝ ↦
      Real.sin θ * electronYHelicityTerm m p fPlus fPlus' fMinus fMinus' θ φ) =
      fun φ ↦ (Real.sin θ ^ 2 * C) * Real.sin φ := by
    ext φ; simp only [electronYHelicityTerm_apply]
    have hz : Complex.I * (star (fPlus p) * ((Real.sin θ * Real.sin φ : ℝ) * fMinus' p) -
        fMinus p * ((Real.sin θ * Real.sin φ : ℝ) * star (fPlus' p))) +
        star (Complex.I * (star (fPlus p) * ((Real.sin θ * Real.sin φ : ℝ) * fMinus' p) -
          fMinus p * ((Real.sin θ * Real.sin φ : ℝ) * star (fPlus' p)))) =
        ((Real.sin θ * Real.sin φ : ℝ) : ℂ) * (w₀ + star w₀) := by
      simp only [w₀, star_sub, star_mul, Complex.star_def, Complex.conj_ofReal, Complex.conj_I]
      push_cast; ring
    rw [hz, Complex.re_ofReal_mul]
    change Real.sin θ * (-((1 / 2 : ℝ) * (1 - m / electronEnergy m p) * p * Real.cos θ) *
      (Real.sin θ * Real.sin φ * (w₀ + star w₀).re)) = Real.sin θ ^ 2 * C * Real.sin φ
    simp only [C]; ring
  rw [hfun, intervalIntegral.integral_const_mul, integral_sin_two_pi, mul_zero]

/-- The spin-orbit cross term in `Δx²` integrates to `0` over `(θ, φ) ∈ [0, π] × [0, 2π]`. -/
theorem integral_electronXSpinOrbitTerm (m p s : ℝ) (f f' : ℝ → ℂ) :
    ∫ θ in (0 : ℝ)..Real.pi, ∫ φ in (0 : ℝ)..(2 * Real.pi),
      Real.sin θ * electronXSpinOrbitTerm m p s f f' θ φ = 0 := by
  simp_rw [inner_electronXSpinOrbitTerm]; exact intervalIntegral.integral_zero

/-- The spin-orbit cross term in `Δy²` integrates to `0` over `(θ, φ) ∈ [0, π] × [0, 2π]`. -/
theorem integral_electronYSpinOrbitTerm (m p s : ℝ) (f f' : ℝ → ℂ) :
    ∫ θ in (0 : ℝ)..Real.pi, ∫ φ in (0 : ℝ)..(2 * Real.pi),
      Real.sin θ * electronYSpinOrbitTerm m p s f f' θ φ = 0 := by
  simp_rw [inner_electronYSpinOrbitTerm]; exact intervalIntegral.integral_zero

/-- The helicity-mixing cross term in `Δx²` integrates to `0` over `(θ, φ) ∈ [0, π] × [0, 2π]`. -/
theorem integral_electronXHelicityTerm (m p : ℝ) (fPlus fPlus' fMinus fMinus' : ℝ → ℂ) :
    ∫ θ in (0 : ℝ)..Real.pi, ∫ φ in (0 : ℝ)..(2 * Real.pi),
      Real.sin θ * electronXHelicityTerm m p fPlus fPlus' fMinus fMinus' θ φ = 0 := by
  simp_rw [inner_electronXHelicityTerm]; exact intervalIntegral.integral_zero

/-- The helicity-mixing cross term in `Δy²` integrates to `0` over `(θ, φ) ∈ [0, π] × [0, 2π]`. -/
theorem integral_electronYHelicityTerm (m p : ℝ) (fPlus fPlus' fMinus fMinus' : ℝ → ℂ) :
    ∫ θ in (0 : ℝ)..Real.pi, ∫ φ in (0 : ℝ)..(2 * Real.pi),
      Real.sin θ * electronYHelicityTerm m p fPlus fPlus' fMinus fMinus' θ φ = 0 := by
  simp_rw [inner_electronYHelicityTerm]; exact intervalIntegral.integral_zero

private lemma inner_electronXCurvTerm (m p : ℝ) (f : ℝ → ℂ) (θ : ℝ) :
    ∫ φ in (0 : ℝ)..(2 * Real.pi), Real.sin θ * electronXCurvTerm m p f θ φ =
      (1 - m / electronEnergy m p) * ‖f p‖ ^ 2 *
          (Real.pi * Real.sin θ - (Real.pi / 2) * Real.sin θ ^ 3) +
        m ^ 2 * p ^ 2 / (4 * electronEnergy m p ^ 4) * ‖f p‖ ^ 2 * (Real.sin θ ^ 3 * Real.pi) := by
  have h1 : (fun φ : ℝ ↦ Real.sin θ * electronXCurvTerm m p f θ φ) =
      fun φ ↦ ((1 - m / electronEnergy m p) * ‖f p‖ ^ 2) *
          (Real.sin θ * ((1 / 2 : ℝ) * (1 - Real.sin θ ^ 2 * Real.cos φ ^ 2))) +
        (m ^ 2 * p ^ 2 / (4 * electronEnergy m p ^ 4) * ‖f p‖ ^ 2) *
          (Real.sin θ * (Real.sin θ * Real.cos φ) ^ 2) := by
    ext φ; simp only [electronXCurvTerm_apply]; ring
  have hA : ∫ φ in (0 : ℝ)..(2 * Real.pi), ((1 - m / electronEnergy m p) * ‖f p‖ ^ 2) *
      (Real.sin θ * ((1 / 2 : ℝ) * (1 - Real.sin θ ^ 2 * Real.cos φ ^ 2))) =
      ((1 - m / electronEnergy m p) * ‖f p‖ ^ 2) * ∫ φ in (0 : ℝ)..(2 * Real.pi),
        Real.sin θ * ((1 / 2 : ℝ) * (1 - Real.sin θ ^ 2 * Real.cos φ ^ 2)) :=
    intervalIntegral.integral_const_mul _ _
  have hB : ∫ φ in (0 : ℝ)..(2 * Real.pi),
      (m ^ 2 * p ^ 2 / (4 * electronEnergy m p ^ 4) * ‖f p‖ ^ 2) *
        (Real.sin θ * (Real.sin θ * Real.cos φ) ^ 2) =
      (m ^ 2 * p ^ 2 / (4 * electronEnergy m p ^ 4) * ‖f p‖ ^ 2) *
        ∫ φ in (0 : ℝ)..(2 * Real.pi), Real.sin θ * (Real.sin θ * Real.cos φ) ^ 2 :=
    intervalIntegral.integral_const_mul _ _
  rw [h1, intervalIntegral.integral_add
      ((by fun_prop : Continuous fun φ ↦ _).intervalIntegrable _ _)
      ((by fun_prop : Continuous fun φ ↦ _).intervalIntegrable _ _)]
  rw [hA, hB, inner_sin_mul_curv_x, inner_sin_mul_sin_cos_sq]

private lemma inner_electronYCurvTerm (m p : ℝ) (f : ℝ → ℂ) (θ : ℝ) :
    ∫ φ in (0 : ℝ)..(2 * Real.pi), Real.sin θ * electronYCurvTerm m p f θ φ =
      (1 - m / electronEnergy m p) * ‖f p‖ ^ 2 *
          (Real.pi * Real.sin θ - (Real.pi / 2) * Real.sin θ ^ 3) +
        m ^ 2 * p ^ 2 / (4 * electronEnergy m p ^ 4) * ‖f p‖ ^ 2 * (Real.sin θ ^ 3 * Real.pi) := by
  have h1 : (fun φ : ℝ ↦ Real.sin θ * electronYCurvTerm m p f θ φ) =
      fun φ ↦ ((1 - m / electronEnergy m p) * ‖f p‖ ^ 2) *
          (Real.sin θ * ((1 / 2 : ℝ) * (1 - Real.sin θ ^ 2 * Real.sin φ ^ 2))) +
        (m ^ 2 * p ^ 2 / (4 * electronEnergy m p ^ 4) * ‖f p‖ ^ 2) *
          (Real.sin θ * (Real.sin θ * Real.sin φ) ^ 2) := by
    ext φ; simp only [electronYCurvTerm_apply]; ring
  have hA : ∫ φ in (0 : ℝ)..(2 * Real.pi), ((1 - m / electronEnergy m p) * ‖f p‖ ^ 2) *
      (Real.sin θ * ((1 / 2 : ℝ) * (1 - Real.sin θ ^ 2 * Real.sin φ ^ 2))) =
      ((1 - m / electronEnergy m p) * ‖f p‖ ^ 2) * ∫ φ in (0 : ℝ)..(2 * Real.pi),
        Real.sin θ * ((1 / 2 : ℝ) * (1 - Real.sin θ ^ 2 * Real.sin φ ^ 2)) :=
    intervalIntegral.integral_const_mul _ _
  have hB : ∫ φ in (0 : ℝ)..(2 * Real.pi),
      (m ^ 2 * p ^ 2 / (4 * electronEnergy m p ^ 4) * ‖f p‖ ^ 2) *
        (Real.sin θ * (Real.sin θ * Real.sin φ) ^ 2) =
      (m ^ 2 * p ^ 2 / (4 * electronEnergy m p ^ 4) * ‖f p‖ ^ 2) *
        ∫ φ in (0 : ℝ)..(2 * Real.pi), Real.sin θ * (Real.sin θ * Real.sin φ) ^ 2 :=
    intervalIntegral.integral_const_mul _ _
  rw [h1, intervalIntegral.integral_add
      ((by fun_prop : Continuous fun φ ↦ _).intervalIntegrable _ _)
      ((by fun_prop : Continuous fun φ ↦ _).intervalIntegrable _ _)]
  rw [hA, hB, inner_sin_mul_curv_y, inner_sin_mul_sin_sin_sq]

private lemma intervalIntegral_add4 {a b : ℝ} {g₁ g₂ g₃ g₄ : ℝ → ℝ}
    (h₁ : Continuous g₁) (h₂ : Continuous g₂) (h₃ : Continuous g₃) (h₄ : Continuous g₄) :
    ∫ x in a..b, (g₁ x + g₂ x + g₃ x + g₄ x) =
      (∫ x in a..b, g₁ x) + (∫ x in a..b, g₂ x) +
        (∫ x in a..b, g₃ x) + (∫ x in a..b, g₄ x) := by
  have ha1 : ∫ x in a..b, ((g₁ x + g₂ x + g₃ x) + g₄ x) =
      (∫ x in a..b, (g₁ x + g₂ x + g₃ x)) + ∫ x in a..b, g₄ x :=
    intervalIntegral.integral_add ((h₁.add h₂).add h₃ |>.intervalIntegrable _ _)
      (h₄.intervalIntegrable _ _)
  have ha2 : ∫ x in a..b, ((g₁ x + g₂ x) + g₃ x) =
      (∫ x in a..b, (g₁ x + g₂ x)) + ∫ x in a..b, g₃ x :=
    intervalIntegral.integral_add (h₁.add h₂ |>.intervalIntegrable _ _)
      (h₃.intervalIntegrable _ _)
  have ha3 : ∫ x in a..b, (g₁ x + g₂ x) = (∫ x in a..b, g₁ x) + ∫ x in a..b, g₂ x :=
    intervalIntegral.integral_add (h₁.intervalIntegrable _ _) (h₂.intervalIntegrable _ _)
  linarith

private lemma integral_curv_common (A B : ℝ) :
    ∫ θ in (0 : ℝ)..Real.pi,
      (A * (Real.pi * Real.sin θ - (Real.pi / 2) * Real.sin θ ^ 3) +
        B * (Real.sin θ ^ 3 * Real.pi)) =
      (4 * Real.pi / 3) * (A + B) := by
  rw [intervalIntegral.integral_add ((by fun_prop : Continuous fun θ ↦ _).intervalIntegrable _ _)
    ((by fun_prop : Continuous fun θ ↦ _).intervalIntegrable _ _)]
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_mul_const]
  rw [intervalIntegral.integral_sub ((by fun_prop : Continuous fun θ ↦ _).intervalIntegrable _ _)
    ((by fun_prop : Continuous fun θ ↦ _).intervalIntegrable _ _)]
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    integral_sin_pi, integral_sin_pow_three_pi]; ring

/-- Exact angular integration of `Δx²` (`EPL_clean.tex:391-395`) for a radial spin-independent
profile. -/
theorem electronXAngularIntegral_eq (m p s : ℝ) (f f' : ℝ → ℂ) :
    ∫ θ in (0 : ℝ)..Real.pi, ∫ φ in (0 : ℝ)..(2 * Real.pi),
      Real.sin θ * (electronXGradTerm p f' θ φ + electronXCurvTerm m p f θ φ +
        electronXSpinOrbitTerm m p s f f' θ φ + electronXHelicityTerm m p f f' f f' θ φ) =
      (4 * Real.pi / 3) * (p ^ 2 * ‖f' p‖ ^ 2 + electronRadialCoeff m p * ‖f p‖ ^ 2) := by
  have hc1 : ∀ θ : ℝ, Continuous fun φ ↦ Real.sin θ * electronXGradTerm p f' θ φ := by
    intro θ; simp only [electronXGradTerm_apply]; fun_prop
  have hc2 : ∀ θ : ℝ, Continuous fun φ ↦ Real.sin θ * electronXCurvTerm m p f θ φ := by
    intro θ; simp only [electronXCurvTerm_apply]; fun_prop
  have hc3 : ∀ θ : ℝ, Continuous fun φ ↦ Real.sin θ * electronXSpinOrbitTerm m p s f f' θ φ := by
    intro θ; simp only [electronXSpinOrbitTerm_apply]; fun_prop
  have hc4 : ∀ θ : ℝ, Continuous fun φ ↦ Real.sin θ * electronXHelicityTerm m p f f' f f' θ φ := by
    intro θ; simp only [electronXHelicityTerm_apply]; fun_prop
  have hφ : ∀ θ : ℝ, ∫ φ in (0 : ℝ)..(2 * Real.pi),
      Real.sin θ * (electronXGradTerm p f' θ φ + electronXCurvTerm m p f θ φ +
        electronXSpinOrbitTerm m p s f f' θ φ + electronXHelicityTerm m p f f' f f' θ φ) =
      (∫ φ in (0 : ℝ)..(2 * Real.pi), Real.sin θ * electronXGradTerm p f' θ φ) +
      (∫ φ in (0 : ℝ)..(2 * Real.pi), Real.sin θ * electronXCurvTerm m p f θ φ) := by
    intro θ
    have hsplit : (fun φ ↦ Real.sin θ * (electronXGradTerm p f' θ φ + electronXCurvTerm m p f θ φ +
        electronXSpinOrbitTerm m p s f f' θ φ + electronXHelicityTerm m p f f' f f' θ φ)) =
        fun φ ↦ Real.sin θ * electronXGradTerm p f' θ φ + Real.sin θ * electronXCurvTerm m p f θ φ +
          Real.sin θ * electronXSpinOrbitTerm m p s f f' θ φ +
          Real.sin θ * electronXHelicityTerm m p f f' f f' θ φ := by ext φ; ring
    rw [hsplit, intervalIntegral_add4 (hc1 θ) (hc2 θ) (hc3 θ) (hc4 θ),
      inner_electronXSpinOrbitTerm, inner_electronXHelicityTerm, add_zero, add_zero]
  simp_rw [hφ]
  have hg_inner : ∀ θ : ℝ, ∫ φ in (0 : ℝ)..(2 * Real.pi), Real.sin θ * electronXGradTerm p f' θ φ =
      (p ^ 2 * ‖f' p‖ ^ 2) * (Real.sin θ ^ 3 * Real.pi) := by
    intro θ
    have hfun : (fun φ ↦ Real.sin θ * electronXGradTerm p f' θ φ) =
        fun φ ↦ (p ^ 2 * ‖f' p‖ ^ 2) * (Real.sin θ * (Real.sin θ * Real.cos φ) ^ 2) := by
      ext φ; simp only [electronXGradTerm_apply]; ring
    rw [hfun, intervalIntegral.integral_const_mul, inner_sin_mul_sin_cos_sq]
  have hc_g : Continuous fun θ ↦ ∫ φ in (0 : ℝ)..(2 * Real.pi),
      Real.sin θ * electronXGradTerm p f' θ φ := by simp_rw [hg_inner]; fun_prop
  have hc_c : Continuous fun θ ↦ ∫ φ in (0 : ℝ)..(2 * Real.pi),
      Real.sin θ * electronXCurvTerm m p f θ φ := by simp_rw [inner_electronXCurvTerm]; fun_prop
  rw [intervalIntegral.integral_add (hc_g.intervalIntegrable _ _) (hc_c.intervalIntegrable _ _)]
  have hg : ∫ θ in (0 : ℝ)..Real.pi, ∫ φ in (0 : ℝ)..(2 * Real.pi),
      Real.sin θ * electronXGradTerm p f' θ φ = (4 * Real.pi / 3) * (p ^ 2 * ‖f' p‖ ^ 2) := by
    simp_rw [hg_inner, intervalIntegral.integral_const_mul, intervalIntegral.integral_mul_const,
      integral_sin_pow_three_pi]; ring
  have hcurv : ∫ θ in (0 : ℝ)..Real.pi, ∫ φ in (0 : ℝ)..(2 * Real.pi),
      Real.sin θ * electronXCurvTerm m p f θ φ =
      (4 * Real.pi / 3) * (electronRadialCoeff m p * ‖f p‖ ^ 2) := by
    simp_rw [inner_electronXCurvTerm]
    rw [integral_curv_common, electronRadialCoeff_apply]; ring
  rw [hg, hcurv]; ring

/-- Exact angular integration of `Δy²` (Supplemental Material / Ref. `bel`) for a radial
profile. -/
theorem electronYAngularIntegral_eq (m p s : ℝ) (f f' : ℝ → ℂ) :
    ∫ θ in (0 : ℝ)..Real.pi, ∫ φ in (0 : ℝ)..(2 * Real.pi),
      Real.sin θ * (electronYGradTerm p f' θ φ + electronYCurvTerm m p f θ φ +
        electronYSpinOrbitTerm m p s f f' θ φ + electronYHelicityTerm m p f f' f f' θ φ) =
      (4 * Real.pi / 3) * (p ^ 2 * ‖f' p‖ ^ 2 + electronRadialCoeff m p * ‖f p‖ ^ 2) := by
  have hc1 : ∀ θ : ℝ, Continuous fun φ ↦ Real.sin θ * electronYGradTerm p f' θ φ := by
    intro θ; simp only [electronYGradTerm_apply]; fun_prop
  have hc2 : ∀ θ : ℝ, Continuous fun φ ↦ Real.sin θ * electronYCurvTerm m p f θ φ := by
    intro θ; simp only [electronYCurvTerm_apply]; fun_prop
  have hc3 : ∀ θ : ℝ, Continuous fun φ ↦ Real.sin θ * electronYSpinOrbitTerm m p s f f' θ φ := by
    intro θ; simp only [electronYSpinOrbitTerm_apply]; fun_prop
  have hc4 : ∀ θ : ℝ, Continuous fun φ ↦ Real.sin θ * electronYHelicityTerm m p f f' f f' θ φ := by
    intro θ; simp only [electronYHelicityTerm_apply]; fun_prop
  have hφ : ∀ θ : ℝ, ∫ φ in (0 : ℝ)..(2 * Real.pi),
      Real.sin θ * (electronYGradTerm p f' θ φ + electronYCurvTerm m p f θ φ +
        electronYSpinOrbitTerm m p s f f' θ φ + electronYHelicityTerm m p f f' f f' θ φ) =
      (∫ φ in (0 : ℝ)..(2 * Real.pi), Real.sin θ * electronYGradTerm p f' θ φ) +
      (∫ φ in (0 : ℝ)..(2 * Real.pi), Real.sin θ * electronYCurvTerm m p f θ φ) := by
    intro θ
    have hsplit : (fun φ ↦ Real.sin θ * (electronYGradTerm p f' θ φ + electronYCurvTerm m p f θ φ +
        electronYSpinOrbitTerm m p s f f' θ φ + electronYHelicityTerm m p f f' f f' θ φ)) =
        fun φ ↦ Real.sin θ * electronYGradTerm p f' θ φ + Real.sin θ * electronYCurvTerm m p f θ φ +
          Real.sin θ * electronYSpinOrbitTerm m p s f f' θ φ +
          Real.sin θ * electronYHelicityTerm m p f f' f f' θ φ := by ext φ; ring
    rw [hsplit, intervalIntegral_add4 (hc1 θ) (hc2 θ) (hc3 θ) (hc4 θ),
      inner_electronYSpinOrbitTerm, inner_electronYHelicityTerm, add_zero, add_zero]
  simp_rw [hφ]
  have hg_inner : ∀ θ : ℝ, ∫ φ in (0 : ℝ)..(2 * Real.pi), Real.sin θ * electronYGradTerm p f' θ φ =
      (p ^ 2 * ‖f' p‖ ^ 2) * (Real.sin θ ^ 3 * Real.pi) := by
    intro θ
    have hfun : (fun φ ↦ Real.sin θ * electronYGradTerm p f' θ φ) =
        fun φ ↦ (p ^ 2 * ‖f' p‖ ^ 2) * (Real.sin θ * (Real.sin θ * Real.sin φ) ^ 2) := by
      ext φ; simp only [electronYGradTerm_apply]; ring
    rw [hfun, intervalIntegral.integral_const_mul, inner_sin_mul_sin_sin_sq]
  have hc_g : Continuous fun θ ↦ ∫ φ in (0 : ℝ)..(2 * Real.pi),
      Real.sin θ * electronYGradTerm p f' θ φ := by simp_rw [hg_inner]; fun_prop
  have hc_c : Continuous fun θ ↦ ∫ φ in (0 : ℝ)..(2 * Real.pi),
      Real.sin θ * electronYCurvTerm m p f θ φ := by simp_rw [inner_electronYCurvTerm]; fun_prop
  rw [intervalIntegral.integral_add (hc_g.intervalIntegrable _ _) (hc_c.intervalIntegrable _ _)]
  have hg : ∫ θ in (0 : ℝ)..Real.pi, ∫ φ in (0 : ℝ)..(2 * Real.pi),
      Real.sin θ * electronYGradTerm p f' θ φ = (4 * Real.pi / 3) * (p ^ 2 * ‖f' p‖ ^ 2) := by
    simp_rw [hg_inner, intervalIntegral.integral_const_mul, intervalIntegral.integral_mul_const,
      integral_sin_pow_three_pi]; ring
  have hcurv : ∫ θ in (0 : ℝ)..Real.pi, ∫ φ in (0 : ℝ)..(2 * Real.pi),
      Real.sin θ * electronYCurvTerm m p f θ φ =
      (4 * Real.pi / 3) * (electronRadialCoeff m p * ‖f p‖ ^ 2) := by
    simp_rw [inner_electronYCurvTerm]
    rw [integral_curv_common, electronRadialCoeff_apply]; ring
  rw [hg, hcurv]; ring

/-- Exact difference between the printed `EPL_clean.tex:394` coefficient and the exact angular
integral. -/
theorem electronEq90_diff (m p : ℝ) :
    electronEq90TypoCoeff m p - electronRadialCoeff m p = 2 * m / electronEnergy m p := by
  simp only [electronEq90TypoCoeff_apply, electronRadialCoeff_apply]; ring

/-- For `m > 0`, the printed `EPL_clean.tex:394` coefficient strictly exceeds the exact angular
coefficient. -/
theorem electronEq90_lt_of_pos {m p : ℝ} (hm : 0 < m) :
    electronRadialCoeff m p < electronEq90TypoCoeff m p := by
  rw [← sub_pos, electronEq90_diff]
  exact div_pos (by positivity) (electronEnergy_pos hm)

/-- Explicit witness at `m = 1, p = 1` for the `EPL_clean.tex:394` `+ m / E` sign discrepancy. -/
theorem electronEq90_witness :
    electronRadialCoeff 1 1 < electronEq90TypoCoeff 1 1 ∧
      electronEq90TypoCoeff 1 1 - electronRadialCoeff 1 1 = √2 := by
  refine ⟨electronEq90_lt_of_pos zero_lt_one, ?_⟩
  rw [electronEq90_diff, electronEnergy_apply]
  norm_num

/-- Normalization ratio `(4 * π / 3) / (4 * π) = 1 / 3` retained in `EPL_clean.tex:393`
(Eq. 40) relative to `N ^ 2 = 4 * π * ∫ p ^ 2 ‖f p‖ ^ 2`, omitted only when passing to the radial
ODE `EPL_clean.tex:406` (Eq. 42) and rescaled Eq. 43 (`EPL_clean.tex:412`). -/
theorem electronAngularNormalizationRatio : (4 * Real.pi / 3) / (4 * Real.pi) = 1 / 3 := by
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  field_simp

/-! ### Rescaled Electron Potential `V_d^{(x,y)}(q)` (`EPL_clean.tex:417`) and Limits -/

/-- Rescaled dimensionless electron potential `V_d^{(x,y)}(q)` from `EPL_clean.tex:417`. -/
def electronPotential (d q : ℝ) : ℝ :=
  1 / q ^ 2 - 1 / (q ^ 2 * √(1 + d ^ 2 * q ^ 2)) + d ^ 2 / (4 * (1 + q ^ 2 * d ^ 2) ^ 2)

theorem electronPotential_def :
    electronPotential = fun d q ↦
      1 / q ^ 2 - 1 / (q ^ 2 * √(1 + d ^ 2 * q ^ 2)) + d ^ 2 / (4 * (1 + q ^ 2 * d ^ 2) ^ 2) := by
  rfl

@[simp]
theorem electronPotential_apply (d q : ℝ) :
    electronPotential d q =
      1 / q ^ 2 - 1 / (q ^ 2 * √(1 + d ^ 2 * q ^ 2)) + d ^ 2 / (4 * (1 + q ^ 2 * d ^ 2) ^ 2) := by
  rfl

/-- At `d = 0`, the potential vanishes identically. -/
theorem electronPotential_zero_left (q : ℝ) : electronPotential 0 q = 0 := by
  simp [electronPotential_apply]

/-- Algebraic rationalization of `V_d^{(x,y)}(q)` removing `1 / q ^ 2` cancellation at `q → 0`. -/
theorem electronPotential_eq_sum (d : ℝ) {q : ℝ} (hq : q ≠ 0) :
    electronPotential d q =
      d ^ 2 / (√(1 + d ^ 2 * q ^ 2) * (1 + √(1 + d ^ 2 * q ^ 2))) +
        d ^ 2 / (4 * (1 + q ^ 2 * d ^ 2) ^ 2) := by
  set s : ℝ := √(1 + d ^ 2 * q ^ 2)
  have hs_ge : 1 ≤ s := by
    calc (1 : ℝ) = √1 := Real.sqrt_one.symm
      _ ≤ √(1 + d ^ 2 * q ^ 2) := Real.sqrt_le_sqrt (by linarith [sq_nonneg (d * q)])
  have hs_pos : 0 < s := by linarith
  have h1s_pos : 0 < 1 + s := by linarith
  have hs_sq : s ^ 2 = 1 + d ^ 2 * q ^ 2 := Real.sq_sqrt (by positivity)
  have hdiff : 1 / q ^ 2 - 1 / (q ^ 2 * s) = d ^ 2 / (s * (1 + s)) := by
    have hq2 : q ^ 2 ≠ 0 := pow_ne_zero 2 hq
    field_simp
    calc (s - 1) * (1 + s) = s ^ 2 - 1 := by ring
      _ = q ^ 2 * d ^ 2 := by rw [hs_sq]; ring
  rw [electronPotential_apply, hdiff]

/-- Rescaling identity deriving `electronPotential d q` (`EPL_clean.tex:417`) directly from
`electronRadialCoeff` (`EPL_clean.tex:394` corrected sign) under `p = m * d * q`. -/
theorem electronRadialCoeff_div_sq_rescaling {m d q : ℝ} (hm : 0 < m) (hd : 0 < d) (hq : 0 < q) :
    (m * d) ^ 2 * (electronRadialCoeff m (m * d * q) / (m * d * q) ^ 2) =
      electronPotential d q := by
  rw [electronRadialCoeff_apply, electronEnergy_rescaling hm, electronPotential_apply]
  have hs : 0 < √(1 + d ^ 2 * q ^ 2) := Real.sqrt_pos.mpr (by positivity)
  have hm0 : m ≠ 0 := hm.ne'
  have hd0 : d ≠ 0 := hd.ne'
  have hq0 : q ≠ 0 := hq.ne'
  have hs0 : √(1 + d ^ 2 * q ^ 2) ≠ 0 := hs.ne'
  have hsq : √(1 + d ^ 2 * q ^ 2) ^ 2 = 1 + d ^ 2 * q ^ 2 := Real.sq_sqrt (by positivity)
  have h3 : √(1 + d ^ 2 * q ^ 2) ^ 3 = (1 + d ^ 2 * q ^ 2) * √(1 + d ^ 2 * q ^ 2) := by
    rw [pow_succ, hsq]
  field_simp
  rw [h3]
  ring_nf
  rw [hsq]
  ring

/-- Rescaling identity deriving `electronPotential d q` (`EPL_clean.tex:417`) from
`EPL_clean.tex:406` via `p = m d q`. -/
theorem electronPotential_rescaling {m d q : ℝ} (hm : 0 < m) (hd : 0 < d) (hq : 0 < q) :
    (m * d) ^ 2 * (1 / (m * d * q) ^ 2 -
        m / (electronEnergy m (m * d * q) * (m * d * q) ^ 2) +
        m ^ 2 / (4 * electronEnergy m (m * d * q) ^ 4)) =
      electronPotential d q := by
  have hm0 : m ≠ 0 := hm.ne'
  have hd0 : d ≠ 0 := hd.ne'
  have hq0 : q ≠ 0 := hq.ne'
  have hE0 : electronEnergy m (m * d * q) ≠ 0 := (electronEnergy_pos hm).ne'
  calc (m * d) ^ 2 * (1 / (m * d * q) ^ 2 -
          m / (electronEnergy m (m * d * q) * (m * d * q) ^ 2) +
          m ^ 2 / (4 * electronEnergy m (m * d * q) ^ 4))
      = (m * d) ^ 2 * (electronRadialCoeff m (m * d * q) / (m * d * q) ^ 2) := by
        rw [electronRadialCoeff_apply]; field_simp
    _ = electronPotential d q := electronRadialCoeff_div_sq_rescaling hm hd hq

/-- Nonnegativity of `V_d^{(x,y)}(q)` for `0 ≤ d` and `0 < q`. -/
theorem electronPotential_nonneg {d q : ℝ} (_hd : 0 ≤ d) (hq : 0 < q) :
    0 ≤ electronPotential d q := by
  rw [electronPotential_eq_sum d hq.ne']
  have hs : 0 < √(1 + d ^ 2 * q ^ 2) := Real.sqrt_pos.mpr (by positivity)
  positivity

/-- Strict positivity of `V_d^{(x,y)}(q)` for `0 < d` and `0 < q`. -/
theorem electronPotential_pos {d q : ℝ} (hd : 0 < d) (hq : 0 < q) :
    0 < electronPotential d q := by
  rw [electronPotential_eq_sum d hq.ne']
  have hs : 0 < √(1 + d ^ 2 * q ^ 2) := Real.sqrt_pos.mpr (by positivity)
  positivity

/-- For all `0 ≤ d` and `0 < q`, `V_d^{(x,y)}(q)` lies below the `d = ∞` curve `1 / q ^ 2`. -/
theorem electronPotential_lt_inv_sq {d q : ℝ} (_hd : 0 ≤ d) (hq : 0 < q) :
    electronPotential d q < 1 / q ^ 2 := by
  rw [← sub_pos, electronPotential_apply]
  set s : ℝ := √(1 + d ^ 2 * q ^ 2)
  have hs_ge : 1 ≤ s := by
    calc (1 : ℝ) = √1 := Real.sqrt_one.symm
      _ ≤ √(1 + d ^ 2 * q ^ 2) := Real.sqrt_le_sqrt (by linarith [sq_nonneg (d * q)])
  have hs_pos : 0 < s := by linarith
  have hs_sq : s ^ 2 = 1 + d ^ 2 * q ^ 2 := Real.sq_sqrt (by positivity)
  have h1qd : 0 < 1 + q ^ 2 * d ^ 2 := by positivity
  have hrew : 1 / q ^ 2 - (1 / q ^ 2 - 1 / (q ^ 2 * s) + d ^ 2 / (4 * (1 + q ^ 2 * d ^ 2) ^ 2)) =
      (4 * s ^ 3 - (s ^ 2 - 1)) / (4 * q ^ 2 * s ^ 4) := by
    have hs4 : s ^ 4 = (1 + q ^ 2 * d ^ 2) ^ 2 := by
      calc s ^ 4 = (s ^ 2) ^ 2 := by ring
        _ = (1 + q ^ 2 * d ^ 2) ^ 2 := by rw [hs_sq]; ring
    rw [hs4]
    have hq0 : q ≠ 0 := hq.ne'
    have hs0 : s ≠ 0 := hs_pos.ne'
    field_simp
    rw [← hs4, hs_sq]; ring
  rw [hrew]
  refine div_pos ?_ (by positivity)
  have : 0 < s ^ 2 * (4 * s - 1) + 1 := by nlinarith
  linarith

/-- Uniform-in-`q` upper bound `V_d^{(x,y)}(q) ≤ 3 / 4 * d ^ 2` for all `0 ≤ d` and `0 < q`. -/
theorem electronPotential_le_three_fourths_sq {d q : ℝ} (_hd : 0 ≤ d) (hq : 0 < q) :
    electronPotential d q ≤ 3 / 4 * d ^ 2 := by
  rw [electronPotential_eq_sum d hq.ne']
  set s : ℝ := √(1 + d ^ 2 * q ^ 2)
  have hs_ge : 1 ≤ s := by
    calc (1 : ℝ) = √1 := Real.sqrt_one.symm
      _ ≤ √(1 + d ^ 2 * q ^ 2) := Real.sqrt_le_sqrt (by linarith [sq_nonneg (d * q)])
  have hterm1 : d ^ 2 / (s * (1 + s)) ≤ d ^ 2 / 2 :=
    div_le_div_of_nonneg_left (sq_nonneg d) zero_lt_two (by nlinarith)
  have h1qd : 1 ≤ 1 + q ^ 2 * d ^ 2 := by linarith [mul_nonneg (sq_nonneg q) (sq_nonneg d)]
  have hterm2 : d ^ 2 / (4 * (1 + q ^ 2 * d ^ 2) ^ 2) ≤ d ^ 2 / 4 :=
    div_le_div_of_nonneg_left (sq_nonneg d) (by norm_num) (by nlinarith)
  linarith

/-- Uniform limit `V_d^{(x,y)}(q) → 0` as `d → 0⁺` across all `q > 0`. -/
theorem tendsto_electronPotential_zero_uniform :
    TendstoUniformlyOn (fun d q ↦ electronPotential d q) (fun _ ↦ 0) (𝓝[≥] (0 : ℝ))
      (Set.Ioi (0 : ℝ)) := by
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  refine Filter.eventually_iff_exists_mem.mpr
    ⟨Set.Ico 0 (√ε), Ico_mem_nhdsGE (Real.sqrt_pos.mpr hε), fun d hd q hq ↦ ?_⟩
  have hd_sq : d ^ 2 < ε := by
    calc d ^ 2 < (√ε) ^ 2 := sq_lt_sq' (by linarith [hd.1, Real.sqrt_pos.mpr hε]) hd.2
      _ = ε := Real.sq_sqrt hε.le
  rw [Real.dist_eq, zero_sub, abs_neg, abs_of_nonneg (electronPotential_nonneg hd.1 hq)]
  linarith [electronPotential_le_three_fourths_sq hd.1 hq]

/-- Pointwise limit `V_d^{(x,y)}(q) → 0` as `d → 0⁺` for fixed `q > 0` (`EPL_clean.tex:430-431`). -/
theorem tendsto_electronPotential_zero {q : ℝ} (hq : 0 < q) :
    Tendsto (fun d ↦ electronPotential d q) (𝓝[≥] (0 : ℝ)) (𝓝 0) :=
  tendsto_electronPotential_zero_uniform.tendsto_at hq

/-- Pointwise limit `V_d^{(x,y)}(q) → 1 / q ^ 2` as `d → ∞` for fixed `q > 0`
(`EPL_clean.tex:432-434`). -/
theorem tendsto_electronPotential_atTop_d {q : ℝ} (hq : 0 < q) :
    Tendsto (fun d ↦ electronPotential d q) atTop (𝓝 (1 / q ^ 2)) := by
  have h1 : Tendsto (fun d : ℝ ↦ 1 + d ^ 2 * q ^ 2) atTop atTop :=
    tendsto_const_nhds.add_atTop
      ((tendsto_pow_atTop (by norm_num)).atTop_mul_const (sq_pos_of_pos hq))
  have hsqrt : Tendsto (fun d : ℝ ↦ √(1 + d ^ 2 * q ^ 2)) atTop atTop :=
    Filter.tendsto_atTop_atTop.mpr fun b ↦
      (Filter.tendsto_atTop_atTop.mp h1 (max b 0 ^ 2)).imp fun d hd a ha ↦
        le_trans (le_max_left b 0) (Real.le_sqrt_of_sq_le (hd a ha))
  have hinv_sqrt : Tendsto (fun d : ℝ ↦ 1 / (q ^ 2 * √(1 + d ^ 2 * q ^ 2))) atTop (𝓝 0) := by
    have hprod : Tendsto (fun d : ℝ ↦ q ^ 2 * √(1 + d ^ 2 * q ^ 2)) atTop atTop :=
      hsqrt.const_mul_atTop (sq_pos_of_pos hq)
    simpa only [one_div, Function.comp_def] using tendsto_inv_atTop_zero.comp hprod
  have hterm2 : Tendsto (fun d : ℝ ↦ d ^ 2 / (4 * (1 + q ^ 2 * d ^ 2) ^ 2)) atTop (𝓝 0) := by
    have hdom : Tendsto (fun d : ℝ ↦ (4 * q ^ 4 * d ^ 2)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp
        ((tendsto_pow_atTop (by norm_num : 2 ≠ 0)).const_mul_atTop (by positivity))
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hdom ?_ ?_
    · filter_upwards with d; positivity
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with d hd
      have h1qd : q ^ 2 * d ^ 2 ≤ 1 + q ^ 2 * d ^ 2 := le_add_of_nonneg_left zero_le_one
      have hden : 4 * q ^ 4 * d ^ 4 ≤ 4 * (1 + q ^ 2 * d ^ 2) ^ 2 := by
        calc 4 * q ^ 4 * d ^ 4 = 4 * (q ^ 2 * d ^ 2) ^ 2 := by ring
          _ ≤ 4 * (1 + q ^ 2 * d ^ 2) ^ 2 := by gcongr
      calc d ^ 2 / (4 * (1 + q ^ 2 * d ^ 2) ^ 2) ≤ d ^ 2 / (4 * q ^ 4 * d ^ 4) := by gcongr
        _ = (4 * q ^ 4 * d ^ 2)⁻¹ := by
            have hd0 : d ≠ 0 := hd.ne'; have hq0 : q ≠ 0 := hq.ne'; field_simp
  have hlim : Tendsto (fun d : ℝ ↦ 1 / q ^ 2 - 1 / (q ^ 2 * √(1 + d ^ 2 * q ^ 2)) +
      d ^ 2 / (4 * (1 + q ^ 2 * d ^ 2) ^ 2)) atTop (𝓝 (1 / q ^ 2 - 0 + 0)) :=
    (tendsto_const_nhds.sub hinv_sqrt).add hterm2
  simpa only [sub_zero, add_zero, electronPotential_apply] using hlim

/-- Large-`q` decay `V_d^{(x,y)}(q) → 0` as `q → ∞` for every `0 ≤ d` (`EPL_clean.tex:426`). -/
theorem tendsto_electronPotential_atTop_q {d : ℝ} (hd : 0 ≤ d) :
    Tendsto (fun q ↦ electronPotential d q) atTop (𝓝 0) := by
  have hdom : Tendsto (fun q : ℝ ↦ 1 / q ^ 2) atTop (𝓝 0) := by
    simpa only [one_div, Function.comp_def] using
      tendsto_inv_atTop_zero.comp (tendsto_pow_atTop (by norm_num : 2 ≠ 0))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hdom ?_ ?_
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with q hq
    exact electronPotential_nonneg hd hq
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with q hq
    exact (electronPotential_lt_inv_sq hd hq).le

end Papers.arxiv_2107_09342

end

end

module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Omar Mustafa, "Effect of nonlocal
   transformations on the linearizability and exact solvability of the nonlinear generalized
   modified Emden type equations", arXiv:2109.12059 (v1), https://arxiv.org/abs/2109.12059, DOI:
   https://doi.org/10.1142/S0219887822501584. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.Complex.Trigonometric
public import Mathlib.Analysis.RCLike.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Definitions for Generalized Modified Emden Type Equations and Nonlocal Linearization

Defines the second-order nonlinear generalized modified Emden type equation (GMEE) residuals,
linear harmonic oscillator (HO) and damped/anti-damped harmonic oscillator (DHO) residuals,
quartic Duffing potential and Lagrangian, Rayleigh dissipative and anti-dissipative force
fields, the Chandrasekar et al. nonlocal exponential-integral transformation, exact closed-form
solutions across under-damped, critically damped, and over-damped regimes, and the
position-dependent mass (PDM) coordinate transformation.

## Main declarations

- `gmeeResidual`, `gmeeParamResidual`, `gmeeHOResidual`, `gmeeDHOResidual`, `meeResidual`:
  real second-order nonlinear GMEE and MEE differential residuals.
- `dhoResidual`, `hoResidual`, `dhoPlusResidual`, `dhoSignedResidual`:
  linear harmonic and damped/anti-damped harmonic oscillator residuals.
- `duffingPotential`, `duffingLagrangian`, `rayleighGeneral`, `rayleighHO`,
  `rayleighDHOPlus`, `rayleighMEE`:
  conservative quartic potential, standard Lagrangian, and Rayleigh dissipation functions.
- `nonlocalTransform`: Chandrasekar et al. nonlocal exponential transformation `q(t) exp(F(t))`.
- `gmeeHOSolComplex`, `gmeeHOSol`, `hoSol`, `gmeeDHOSolComplex`, `gmeeDHOSol`, `dhoPlusSol`,
  `meeSolComplex`, `meeTrigSolComplex`, `meeHypSol`, `dhoMinusSol`, `dhoUnifiedSol`:
  closed-form exact solutions for GMEE, MEE, HO, and DHO.
- `pdmCoordMap`: position-dependent mass coordinate transformation `sqrt(Q(x(t))) * x(t)`.

## Source correspondence

- `GMEE0` (`GMEE-PDM.tex:59-62`), `NLT` (`GMEE-PDM.tex:71-75`), `NL1` (`GMEE-PDM.tex:91-98`)
- `Duffing potential`, `Rayleigh-0`, `L0`, `EL0`, `GMEE01` (`GMEE-PDM.tex:107-133`)
- `HO-eq`, `GMEE1`, `R1`, `GMEE1-sol-0`, `GMEE1-sol`, `HO-sol` (`GMEE-PDM.tex:143-210`)
- `DHO-eq`, `GMEE2`, `R2`, `GMEE2-sol-0`, `GMEE2-sol`, `DHO-sol` (`GMEE-PDM.tex:232-290`)
- `MEE1`, `R3`, `MEE-sol`, `MEE-Gsol`, `DHO-Gsol` (`GMEE-PDM.tex:317-358`)
- `U-DHO-Gsol`, `DHO1-eq`, `U1-DHO-Gsol`, PDM map (`GMEE-PDM.tex:385-422`)

## Formalization notes

- `rayleighHOPaper` and `rayleighDHOPlusPaper` record the printed Rayleigh formulas in
  `GMEE-PDM.tex:161-163` (`R1`) and `GMEE-PDM.tex:263-266` (`R2`), which omit a factor of `q`
  in the linear-in-velocity term; `rayleighHO` and `rayleighDHOPlus` give the corrected forms.
-/

public section

namespace Papers.arxiv_2109_12059

/-! ### Differential Equation Residuals -/

/-- Second-order generalized modified Emden equation (GMEE) residual
`q''(t) + (3 k q(t) + a₁) q'(t) + a₂ q(t) + a₁ k q(t)^2 + k^2 q(t)^3`. -/
noncomputable def gmeeResidual (k a₁ a₂ : ℝ) (q : ℝ → ℝ) (t : ℝ) : ℝ :=
  deriv (deriv q) t + (3 * k * q t + a₁) * deriv q t +
    a₂ * q t + a₁ * k * q t ^ 2 + k ^ 2 * q t ^ 3

theorem gmeeResidual_def (k a₁ a₂ : ℝ) (q : ℝ → ℝ) :
    gmeeResidual k a₁ a₂ q = fun t : ℝ ↦ deriv (deriv q) t + (3 * k * q t + a₁) * deriv q t +
      a₂ * q t + a₁ * k * q t ^ 2 + k ^ 2 * q t ^ 3 := by unfold gmeeResidual; rfl

theorem gmeeResidual_apply (k a₁ a₂ : ℝ) (q : ℝ → ℝ) (t : ℝ) :
    gmeeResidual k a₁ a₂ q t = deriv (deriv q) t + (3 * k * q t + a₁) * deriv q t +
      a₂ * q t + a₁ * k * q t ^ 2 + k ^ 2 * q t ^ 3 := by unfold gmeeResidual; rfl

/-- Parameterized GMEE residual with sign `s` (`s = 1` for `+`, `s = -1` for `-`):
`q'' + (3 α q + s γ₁) q' + (ω^2 + γ₀) q + s α γ₁ q^2 + α^2 q^3`. -/
noncomputable def gmeeParamResidual (s α ω γ₀ γ₁ : ℝ) (q : ℝ → ℝ) (t : ℝ) : ℝ :=
  deriv (deriv q) t + (3 * α * q t + s * γ₁) * deriv q t +
    (ω ^ 2 + γ₀) * q t + s * α * γ₁ * q t ^ 2 + α ^ 2 * q t ^ 3

theorem gmeeParamResidual_def (s α ω γ₀ γ₁ : ℝ) (q : ℝ → ℝ) :
    gmeeParamResidual s α ω γ₀ γ₁ q = fun t : ℝ ↦
      deriv (deriv q) t + (3 * α * q t + s * γ₁) * deriv q t +
        (ω ^ 2 + γ₀) * q t + s * α * γ₁ * q t ^ 2 + α ^ 2 * q t ^ 3 := by
  unfold gmeeParamResidual; rfl

theorem gmeeParamResidual_apply (s α ω γ₀ γ₁ : ℝ) (q : ℝ → ℝ) (t : ℝ) :
    gmeeParamResidual s α ω γ₀ γ₁ q t =
      deriv (deriv q) t + (3 * α * q t + s * γ₁) * deriv q t +
        (ω ^ 2 + γ₀) * q t + s * α * γ₁ * q t ^ 2 + α ^ 2 * q t ^ 3 := by
  unfold gmeeParamResidual; rfl

/-- GMEE residual linearizable into the simple harmonic oscillator (`γ₀ = ζ^2`, `γ₁ = 2 ζ`). -/
noncomputable def gmeeHOResidual (s α ω ζ : ℝ) (q : ℝ → ℝ) (t : ℝ) : ℝ :=
  deriv (deriv q) t + (3 * α * q t + 2 * s * ζ) * deriv q t +
    (ζ ^ 2 + ω ^ 2) * q t + 2 * s * ζ * α * q t ^ 2 + α ^ 2 * q t ^ 3

theorem gmeeHOResidual_def (s α ω ζ : ℝ) (q : ℝ → ℝ) :
    gmeeHOResidual s α ω ζ q = fun t : ℝ ↦
      deriv (deriv q) t + (3 * α * q t + 2 * s * ζ) * deriv q t +
        (ζ ^ 2 + ω ^ 2) * q t + 2 * s * ζ * α * q t ^ 2 + α ^ 2 * q t ^ 3 := by
  unfold gmeeHOResidual; rfl

theorem gmeeHOResidual_apply (s α ω ζ : ℝ) (q : ℝ → ℝ) (t : ℝ) :
    gmeeHOResidual s α ω ζ q t =
      deriv (deriv q) t + (3 * α * q t + 2 * s * ζ) * deriv q t +
        (ζ ^ 2 + ω ^ 2) * q t + 2 * s * ζ * α * q t ^ 2 + α ^ 2 * q t ^ 3 := by
  unfold gmeeHOResidual; rfl

/-- GMEE residual linearizable into the damped harmonic oscillator (`γ₀ = 3 ζ^2`, `γ₁ = 4 ζ`). -/
noncomputable def gmeeDHOResidual (α ω ζ : ℝ) (q : ℝ → ℝ) (t : ℝ) : ℝ :=
  deriv (deriv q) t + (3 * α * q t + 4 * ζ) * deriv q t +
    (3 * ζ ^ 2 + ω ^ 2) * q t + 4 * ζ * α * q t ^ 2 + α ^ 2 * q t ^ 3

theorem gmeeDHOResidual_def (α ω ζ : ℝ) (q : ℝ → ℝ) :
    gmeeDHOResidual α ω ζ q = fun t : ℝ ↦
      deriv (deriv q) t + (3 * α * q t + 4 * ζ) * deriv q t +
        (3 * ζ ^ 2 + ω ^ 2) * q t + 4 * ζ * α * q t ^ 2 + α ^ 2 * q t ^ 3 := by
  unfold gmeeDHOResidual; rfl

theorem gmeeDHOResidual_apply (α ω ζ : ℝ) (q : ℝ → ℝ) (t : ℝ) :
    gmeeDHOResidual α ω ζ q t =
      deriv (deriv q) t + (3 * α * q t + 4 * ζ) * deriv q t +
        (3 * ζ ^ 2 + ω ^ 2) * q t + 4 * ζ * α * q t ^ 2 + α ^ 2 * q t ^ 3 := by
  unfold gmeeDHOResidual; rfl

/-- Modified Emden equation (MEE) residual linearizable into the damped harmonic oscillator:
`q'' + 3 α q q' + (ω^2 - ζ^2) q + α^2 q^3`. -/
noncomputable def meeResidual (α ω ζ : ℝ) (q : ℝ → ℝ) (t : ℝ) : ℝ :=
  deriv (deriv q) t + 3 * α * q t * deriv q t + (ω ^ 2 - ζ ^ 2) * q t + α ^ 2 * q t ^ 3

theorem meeResidual_def (α ω ζ : ℝ) (q : ℝ → ℝ) :
    meeResidual α ω ζ q = fun t : ℝ ↦
      deriv (deriv q) t + 3 * α * q t * deriv q t + (ω ^ 2 - ζ ^ 2) * q t + α ^ 2 * q t ^ 3 := by
  unfold meeResidual; rfl

theorem meeResidual_apply (α ω ζ : ℝ) (q : ℝ → ℝ) (t : ℝ) :
    meeResidual α ω ζ q t =
      deriv (deriv q) t + 3 * α * q t * deriv q t + (ω ^ 2 - ζ ^ 2) * q t + α ^ 2 * q t ^ 3 := by
  unfold meeResidual; rfl

/-- General linear damped/anti-damped harmonic oscillator residual
`U''(t) + μ U'(t) + ω^2 U(t)`. -/
noncomputable def dhoResidual (μ ω : ℝ) (U : ℝ → ℝ) (t : ℝ) : ℝ :=
  deriv (deriv U) t + μ * deriv U t + ω ^ 2 * U t

theorem dhoResidual_def (μ ω : ℝ) (U : ℝ → ℝ) :
    dhoResidual μ ω U = fun t : ℝ ↦ deriv (deriv U) t + μ * deriv U t + ω ^ 2 * U t := by
  unfold dhoResidual; rfl

theorem dhoResidual_apply (μ ω : ℝ) (U : ℝ → ℝ) (t : ℝ) :
    dhoResidual μ ω U t = deriv (deriv U) t + μ * deriv U t + ω ^ 2 * U t := by
  unfold dhoResidual; rfl

/-- Simple harmonic oscillator (HO) residual `U''(t) + ω^2 U(t)`. -/
noncomputable def hoResidual (ω : ℝ) (U : ℝ → ℝ) (t : ℝ) : ℝ :=
  deriv (deriv U) t + ω ^ 2 * U t

theorem hoResidual_def (ω : ℝ) (U : ℝ → ℝ) :
    hoResidual ω U = fun t : ℝ ↦ deriv (deriv U) t + ω ^ 2 * U t := by unfold hoResidual; rfl

theorem hoResidual_apply (ω : ℝ) (U : ℝ → ℝ) (t : ℝ) :
    hoResidual ω U t = deriv (deriv U) t + ω ^ 2 * U t := by unfold hoResidual; rfl

/-- Damped harmonic oscillator (DHO) residual `U''(t) + 2 ζ U'(t) + ω^2 U(t)`. -/
noncomputable def dhoPlusResidual (ζ ω : ℝ) (U : ℝ → ℝ) (t : ℝ) : ℝ :=
  deriv (deriv U) t + 2 * ζ * deriv U t + ω ^ 2 * U t

theorem dhoPlusResidual_def (ζ ω : ℝ) (U : ℝ → ℝ) :
    dhoPlusResidual ζ ω U = fun t : ℝ ↦
      deriv (deriv U) t + 2 * ζ * deriv U t + ω ^ 2 * U t := by unfold dhoPlusResidual; rfl

theorem dhoPlusResidual_apply (ζ ω : ℝ) (U : ℝ → ℝ) (t : ℝ) :
    dhoPlusResidual ζ ω U t = deriv (deriv U) t + 2 * ζ * deriv U t + ω ^ 2 * U t := by
  unfold dhoPlusResidual; rfl

/-- Signed damped/anti-damped harmonic oscillator residual
`U''(t) + 2 s ζ U'(t) + ω^2 U(t)`. -/
noncomputable def dhoSignedResidual (s ζ ω : ℝ) (U : ℝ → ℝ) (t : ℝ) : ℝ :=
  deriv (deriv U) t + 2 * s * ζ * deriv U t + ω ^ 2 * U t

theorem dhoSignedResidual_def (s ζ ω : ℝ) (U : ℝ → ℝ) :
    dhoSignedResidual s ζ ω U = fun t : ℝ ↦
      deriv (deriv U) t + 2 * s * ζ * deriv U t + ω ^ 2 * U t := by unfold dhoSignedResidual; rfl

theorem dhoSignedResidual_apply (s ζ ω : ℝ) (U : ℝ → ℝ) (t : ℝ) :
    dhoSignedResidual s ζ ω U t =
      deriv (deriv U) t + 2 * s * ζ * deriv U t + ω ^ 2 * U t := by unfold dhoSignedResidual; rfl

/-- Complex-valued GMEE residual for complex-parameter exact solution branches. -/
noncomputable def gmeeComplexResidual (k a₁ a₂ : ℂ) (q : ℝ → ℂ) (t : ℝ) : ℂ :=
  deriv (deriv q) t + (3 * k * q t + a₁) * deriv q t +
    a₂ * q t + a₁ * k * q t ^ 2 + k ^ 2 * q t ^ 3

theorem gmeeComplexResidual_def (k a₁ a₂ : ℂ) (q : ℝ → ℂ) :
    gmeeComplexResidual k a₁ a₂ q = fun t : ℝ ↦
      deriv (deriv q) t + (3 * k * q t + a₁) * deriv q t +
        a₂ * q t + a₁ * k * q t ^ 2 + k ^ 2 * q t ^ 3 := by unfold gmeeComplexResidual; rfl

theorem gmeeComplexResidual_apply (k a₁ a₂ : ℂ) (q : ℝ → ℂ) (t : ℝ) :
    gmeeComplexResidual k a₁ a₂ q t =
      deriv (deriv q) t + (3 * k * q t + a₁) * deriv q t +
        a₂ * q t + a₁ * k * q t ^ 2 + k ^ 2 * q t ^ 3 := by unfold gmeeComplexResidual; rfl

/-- Complex-valued `GMEE1` residual linearizable into the simple harmonic oscillator. -/
noncomputable def gmeeHOComplexResidual (s α ω ζ : ℂ) (q : ℝ → ℂ) (t : ℝ) : ℂ :=
  deriv (deriv q) t + (3 * α * q t + 2 * s * ζ) * deriv q t +
    (ζ ^ 2 + ω ^ 2) * q t + 2 * s * ζ * α * q t ^ 2 + α ^ 2 * q t ^ 3

theorem gmeeHOComplexResidual_def (s α ω ζ : ℂ) (q : ℝ → ℂ) :
    gmeeHOComplexResidual s α ω ζ q = fun t : ℝ ↦
      deriv (deriv q) t + (3 * α * q t + 2 * s * ζ) * deriv q t +
        (ζ ^ 2 + ω ^ 2) * q t + 2 * s * ζ * α * q t ^ 2 + α ^ 2 * q t ^ 3 := by
  unfold gmeeHOComplexResidual; rfl

theorem gmeeHOComplexResidual_apply (s α ω ζ : ℂ) (q : ℝ → ℂ) (t : ℝ) :
    gmeeHOComplexResidual s α ω ζ q t =
      deriv (deriv q) t + (3 * α * q t + 2 * s * ζ) * deriv q t +
        (ζ ^ 2 + ω ^ 2) * q t + 2 * s * ζ * α * q t ^ 2 + α ^ 2 * q t ^ 3 := by
  unfold gmeeHOComplexResidual; rfl

/-- Complex-valued `GMEE2` residual linearizable into the damped harmonic oscillator. -/
noncomputable def gmeeDHOComplexResidual (α ω ζ : ℂ) (q : ℝ → ℂ) (t : ℝ) : ℂ :=
  deriv (deriv q) t + (3 * α * q t + 4 * ζ) * deriv q t +
    (3 * ζ ^ 2 + ω ^ 2) * q t + 4 * ζ * α * q t ^ 2 + α ^ 2 * q t ^ 3

theorem gmeeDHOComplexResidual_def (α ω ζ : ℂ) (q : ℝ → ℂ) :
    gmeeDHOComplexResidual α ω ζ q = fun t : ℝ ↦
      deriv (deriv q) t + (3 * α * q t + 4 * ζ) * deriv q t +
        (3 * ζ ^ 2 + ω ^ 2) * q t + 4 * ζ * α * q t ^ 2 + α ^ 2 * q t ^ 3 := by
  unfold gmeeDHOComplexResidual; rfl

theorem gmeeDHOComplexResidual_apply (α ω ζ : ℂ) (q : ℝ → ℂ) (t : ℝ) :
    gmeeDHOComplexResidual α ω ζ q t =
      deriv (deriv q) t + (3 * α * q t + 4 * ζ) * deriv q t +
        (3 * ζ ^ 2 + ω ^ 2) * q t + 4 * ζ * α * q t ^ 2 + α ^ 2 * q t ^ 3 := by
  unfold gmeeDHOComplexResidual; rfl

/-- Complex-valued `MEE1` residual linearizable into the damped harmonic oscillator. -/
noncomputable def meeComplexResidual (α ω ζ : ℂ) (q : ℝ → ℂ) (t : ℝ) : ℂ :=
  deriv (deriv q) t + 3 * α * q t * deriv q t + (ω ^ 2 - ζ ^ 2) * q t + α ^ 2 * q t ^ 3

theorem meeComplexResidual_def (α ω ζ : ℂ) (q : ℝ → ℂ) :
    meeComplexResidual α ω ζ q = fun t : ℝ ↦
      deriv (deriv q) t + 3 * α * q t * deriv q t + (ω ^ 2 - ζ ^ 2) * q t + α ^ 2 * q t ^ 3 := by
  unfold meeComplexResidual; rfl

theorem meeComplexResidual_apply (α ω ζ : ℂ) (q : ℝ → ℂ) (t : ℝ) :
    meeComplexResidual α ω ζ q t =
      deriv (deriv q) t + 3 * α * q t * deriv q t + (ω ^ 2 - ζ ^ 2) * q t + α ^ 2 * q t ^ 3 := by
  unfold meeComplexResidual; rfl

/-! ### Lagrangian, Potential, and Rayleigh Force Fields -/

/-- Quartic anharmonic Duffing potential `V(q) = ω^2 q^2 / 2 + α^2 q^4 / 4`. -/
noncomputable def duffingPotential (ω α q : ℝ) : ℝ :=
  ω ^ 2 * q ^ 2 / 2 + α ^ 2 * q ^ 4 / 4

theorem duffingPotential_def (ω α : ℝ) :
    duffingPotential ω α = fun q : ℝ ↦ ω ^ 2 * q ^ 2 / 2 + α ^ 2 * q ^ 4 / 4 := by
  unfold duffingPotential; rfl

theorem duffingPotential_apply (ω α q : ℝ) :
    duffingPotential ω α q = ω ^ 2 * q ^ 2 / 2 + α ^ 2 * q ^ 4 / 4 := by
  unfold duffingPotential; rfl

/-- Standard unit-mass Duffing Lagrangian `L(v, q, t) = v^2 / 2 - V(q)` in `(q', q, t)`
coordinates. -/
noncomputable def duffingLagrangian (ω α : ℝ) (p : ℝ × ℝ × ℝ) : ℝ :=
  p.1 ^ 2 / 2 - duffingPotential ω α p.2.1

theorem duffingLagrangian_def (ω α : ℝ) :
    duffingLagrangian ω α = fun p : ℝ × ℝ × ℝ ↦ p.1 ^ 2 / 2 - duffingPotential ω α p.2.1 := by
  unfold duffingLagrangian; rfl

theorem duffingLagrangian_apply (ω α : ℝ) (p : ℝ × ℝ × ℝ) :
    duffingLagrangian ω α p = p.1 ^ 2 / 2 - duffingPotential ω α p.2.1 := by
  unfold duffingLagrangian; rfl

/-- General Rayleigh dissipative/anti-dissipative force field
`R(v, q, t) = (3 α q + s γ₁) v^2 / 2 + (γ₀ q + s γ₁ α q^2) v`. -/
noncomputable def rayleighGeneral (s α γ₀ γ₁ : ℝ) (p : ℝ × ℝ × ℝ) : ℝ :=
  (3 * α * p.2.1 + s * γ₁) * p.1 ^ 2 / 2 + (γ₀ * p.2.1 + s * γ₁ * α * p.2.1 ^ 2) * p.1

theorem rayleighGeneral_def (s α γ₀ γ₁ : ℝ) :
    rayleighGeneral s α γ₀ γ₁ = fun p : ℝ × ℝ × ℝ ↦
      (3 * α * p.2.1 + s * γ₁) * p.1 ^ 2 / 2 +
        (γ₀ * p.2.1 + s * γ₁ * α * p.2.1 ^ 2) * p.1 := by unfold rayleighGeneral; rfl

theorem rayleighGeneral_apply (s α γ₀ γ₁ : ℝ) (p : ℝ × ℝ × ℝ) :
    rayleighGeneral s α γ₀ γ₁ p =
      (3 * α * p.2.1 + s * γ₁) * p.1 ^ 2 / 2 +
        (γ₀ * p.2.1 + s * γ₁ * α * p.2.1 ^ 2) * p.1 := by unfold rayleighGeneral; rfl

/-- Corrected Rayleigh force field for `GMEE1` (`γ₀ = ζ^2`, `γ₁ = 2 ζ`):
`(3 α q + 2 s ζ) v^2 / 2 + (ζ^2 q + 2 s ζ α q^2) v`. -/
noncomputable def rayleighHO (s α ζ : ℝ) (p : ℝ × ℝ × ℝ) : ℝ :=
  (3 * α * p.2.1 + 2 * s * ζ) * p.1 ^ 2 / 2 +
    (ζ ^ 2 * p.2.1 + 2 * s * ζ * α * p.2.1 ^ 2) * p.1

theorem rayleighHO_def (s α ζ : ℝ) :
    rayleighHO s α ζ = fun p : ℝ × ℝ × ℝ ↦
      (3 * α * p.2.1 + 2 * s * ζ) * p.1 ^ 2 / 2 +
        (ζ ^ 2 * p.2.1 + 2 * s * ζ * α * p.2.1 ^ 2) * p.1 := by unfold rayleighHO; rfl

theorem rayleighHO_apply (s α ζ : ℝ) (p : ℝ × ℝ × ℝ) :
    rayleighHO s α ζ p =
      (3 * α * p.2.1 + 2 * s * ζ) * p.1 ^ 2 / 2 +
        (ζ ^ 2 * p.2.1 + 2 * s * ζ * α * p.2.1 ^ 2) * p.1 := by unfold rayleighHO; rfl

/-- Printed Rayleigh formula from eq. (13) (`GMEE-PDM.tex:161-163`), missing the factor `q` in
`ζ^2 q v`. -/
noncomputable def rayleighHOPaper (s α ζ : ℝ) (p : ℝ × ℝ × ℝ) : ℝ :=
  (3 * α * p.2.1 + 2 * s * ζ) * p.1 ^ 2 / 2 + (ζ ^ 2 + 2 * s * ζ * α * p.2.1 ^ 2) * p.1

theorem rayleighHOPaper_def (s α ζ : ℝ) :
    rayleighHOPaper s α ζ = fun p : ℝ × ℝ × ℝ ↦
      (3 * α * p.2.1 + 2 * s * ζ) * p.1 ^ 2 / 2 +
        (ζ ^ 2 + 2 * s * ζ * α * p.2.1 ^ 2) * p.1 := by unfold rayleighHOPaper; rfl

theorem rayleighHOPaper_apply (s α ζ : ℝ) (p : ℝ × ℝ × ℝ) :
    rayleighHOPaper s α ζ p =
      (3 * α * p.2.1 + 2 * s * ζ) * p.1 ^ 2 / 2 +
        (ζ ^ 2 + 2 * s * ζ * α * p.2.1 ^ 2) * p.1 := by unfold rayleighHOPaper; rfl

/-- Corrected Rayleigh force field for `GMEE2` (`γ₀ = 3 ζ^2`, `γ₁ = 4 ζ`):
`(3 α q + 4 ζ) v^2 / 2 + (3 ζ^2 q + 4 ζ α q^2) v`. -/
noncomputable def rayleighDHOPlus (α ζ : ℝ) (p : ℝ × ℝ × ℝ) : ℝ :=
  (3 * α * p.2.1 + 4 * ζ) * p.1 ^ 2 / 2 +
    (3 * ζ ^ 2 * p.2.1 + 4 * ζ * α * p.2.1 ^ 2) * p.1

theorem rayleighDHOPlus_def (α ζ : ℝ) :
    rayleighDHOPlus α ζ = fun p : ℝ × ℝ × ℝ ↦
      (3 * α * p.2.1 + 4 * ζ) * p.1 ^ 2 / 2 +
        (3 * ζ ^ 2 * p.2.1 + 4 * ζ * α * p.2.1 ^ 2) * p.1 := by unfold rayleighDHOPlus; rfl

theorem rayleighDHOPlus_apply (α ζ : ℝ) (p : ℝ × ℝ × ℝ) :
    rayleighDHOPlus α ζ p =
      (3 * α * p.2.1 + 4 * ζ) * p.1 ^ 2 / 2 +
        (3 * ζ ^ 2 * p.2.1 + 4 * ζ * α * p.2.1 ^ 2) * p.1 := by unfold rayleighDHOPlus; rfl

/-- Printed Rayleigh formula from eq. (22) (`GMEE-PDM.tex:263-266`), missing the factor `q` in
`3 ζ^2 q v`. -/
noncomputable def rayleighDHOPlusPaper (α ζ : ℝ) (p : ℝ × ℝ × ℝ) : ℝ :=
  (3 * α * p.2.1 + 4 * ζ) * p.1 ^ 2 / 2 + (3 * ζ ^ 2 + 4 * ζ * α * p.2.1 ^ 2) * p.1

theorem rayleighDHOPlusPaper_def (α ζ : ℝ) :
    rayleighDHOPlusPaper α ζ = fun p : ℝ × ℝ × ℝ ↦
      (3 * α * p.2.1 + 4 * ζ) * p.1 ^ 2 / 2 +
        (3 * ζ ^ 2 + 4 * ζ * α * p.2.1 ^ 2) * p.1 := by unfold rayleighDHOPlusPaper; rfl

theorem rayleighDHOPlusPaper_apply (α ζ : ℝ) (p : ℝ × ℝ × ℝ) :
    rayleighDHOPlusPaper α ζ p =
      (3 * α * p.2.1 + 4 * ζ) * p.1 ^ 2 / 2 +
        (3 * ζ ^ 2 + 4 * ζ * α * p.2.1 ^ 2) * p.1 := by unfold rayleighDHOPlusPaper; rfl

/-- Rayleigh force field for `MEE1` (`γ₀ = -ζ^2`, `γ₁ = 0`):
`3 α q v^2 / 2 - ζ^2 q v`. -/
noncomputable def rayleighMEE (α ζ : ℝ) (p : ℝ × ℝ × ℝ) : ℝ :=
  3 * α * p.2.1 * p.1 ^ 2 / 2 - ζ ^ 2 * p.2.1 * p.1

theorem rayleighMEE_def (α ζ : ℝ) :
    rayleighMEE α ζ = fun p : ℝ × ℝ × ℝ ↦
      3 * α * p.2.1 * p.1 ^ 2 / 2 - ζ ^ 2 * p.2.1 * p.1 := by unfold rayleighMEE; rfl

theorem rayleighMEE_apply (α ζ : ℝ) (p : ℝ × ℝ × ℝ) :
    rayleighMEE α ζ p = 3 * α * p.2.1 * p.1 ^ 2 / 2 - ζ ^ 2 * p.2.1 * p.1 := by
  unfold rayleighMEE; rfl

/-! ### Nonlocal Transformation and Closed-Form Solutions -/

/-- Chandrasekar et al. nonlocal transformation `U(t) = q(t) exp(F(t))`, where `F'(t) = f(q(t))`. -/
noncomputable def nonlocalTransform (q F : ℝ → ℝ) (t : ℝ) : ℝ :=
  q t * Real.exp (F t)

theorem nonlocalTransform_def (q F : ℝ → ℝ) :
    nonlocalTransform q F = fun t : ℝ ↦ q t * Real.exp (F t) := by unfold nonlocalTransform; rfl

theorem nonlocalTransform_apply (q F : ℝ → ℝ) (t : ℝ) :
    nonlocalTransform q F t = q t * Real.exp (F t) := by unfold nonlocalTransform; rfl

/-- Complex two-parameter exact solution of `GMEE1` (eq. 16). -/
noncomputable def gmeeHOSolComplex (s α ω ζ C₁ C₂ : ℂ) (t : ℝ) : ℂ :=
  -(s / α) *
    ((C₂ * (ζ - s * Complex.I * ω) * Complex.exp (Complex.I * ω * (t : ℂ)) +
      (ζ + s * Complex.I * ω) * Complex.exp (-Complex.I * ω * (t : ℂ))) /
     (C₁ + (C₂ * Complex.exp (Complex.I * ω * (t : ℂ)) +
       Complex.exp (-Complex.I * ω * (t : ℂ))) * Complex.exp (-s * ζ * (t : ℂ)))) *
    Complex.exp (-s * ζ * (t : ℂ))

theorem gmeeHOSolComplex_def (s α ω ζ C₁ C₂ : ℂ) :
    gmeeHOSolComplex s α ω ζ C₁ C₂ = fun t : ℝ ↦
      -(s / α) *
        ((C₂ * (ζ - s * Complex.I * ω) * Complex.exp (Complex.I * ω * (t : ℂ)) +
          (ζ + s * Complex.I * ω) * Complex.exp (-Complex.I * ω * (t : ℂ))) /
         (C₁ + (C₂ * Complex.exp (Complex.I * ω * (t : ℂ)) +
           Complex.exp (-Complex.I * ω * (t : ℂ))) * Complex.exp (-s * ζ * (t : ℂ)))) *
        Complex.exp (-s * ζ * (t : ℂ)) := by unfold gmeeHOSolComplex; rfl

theorem gmeeHOSolComplex_apply (s α ω ζ C₁ C₂ : ℂ) (t : ℝ) :
    gmeeHOSolComplex s α ω ζ C₁ C₂ t =
      -(s / α) *
        ((C₂ * (ζ - s * Complex.I * ω) * Complex.exp (Complex.I * ω * (t : ℂ)) +
          (ζ + s * Complex.I * ω) * Complex.exp (-Complex.I * ω * (t : ℂ))) /
         (C₁ + (C₂ * Complex.exp (Complex.I * ω * (t : ℂ)) +
           Complex.exp (-Complex.I * ω * (t : ℂ))) * Complex.exp (-s * ζ * (t : ℂ)))) *
        Complex.exp (-s * ζ * (t : ℂ)) := by unfold gmeeHOSolComplex; rfl

/-- Real exact solution of `GMEE1` with `α = 2 ω`, `ζ = ω η` (eq. 17). -/
noncomputable def gmeeHOSol (s A ω η : ℝ) (t : ℝ) : ℝ :=
  A * ((η * Real.cos (ω * t) + s * Real.sin (ω * t)) /
    (1 - 2 * s * A * Real.exp (-s * ω * η * t) * Real.cos (ω * t))) *
    Real.exp (-s * ω * η * t)

theorem gmeeHOSol_def (s A ω η : ℝ) :
    gmeeHOSol s A ω η = fun t : ℝ ↦
      A * ((η * Real.cos (ω * t) + s * Real.sin (ω * t)) /
        (1 - 2 * s * A * Real.exp (-s * ω * η * t) * Real.cos (ω * t))) *
        Real.exp (-s * ω * η * t) := by unfold gmeeHOSol; rfl

theorem gmeeHOSol_apply (s A ω η : ℝ) (t : ℝ) :
    gmeeHOSol s A ω η t =
      A * ((η * Real.cos (ω * t) + s * Real.sin (ω * t)) /
        (1 - 2 * s * A * Real.exp (-s * ω * η * t) * Real.cos (ω * t))) *
        Real.exp (-s * ω * η * t) := by unfold gmeeHOSol; rfl

/-- Exact solution of the simple harmonic oscillator `HO-eq` induced by `gmeeHOSol` (eq. 18). -/
noncomputable def hoSol (s C ω η : ℝ) (t : ℝ) : ℝ :=
  C * (η * Real.cos (ω * t) + s * Real.sin (ω * t))

theorem hoSol_def (s C ω η : ℝ) :
    hoSol s C ω η = fun t : ℝ ↦ C * (η * Real.cos (ω * t) + s * Real.sin (ω * t)) := by
  unfold hoSol; rfl

theorem hoSol_apply (s C ω η : ℝ) (t : ℝ) :
    hoSol s C ω η t = C * (η * Real.cos (ω * t) + s * Real.sin (ω * t)) := by unfold hoSol; rfl

/-- Characteristic frequency parameter `β = ω √(η^2 - 1)` in `ℂ`, satisfying
`β^2 = ω^2 (η^2 - 1)` across under-damped (`η < 1`), critical (`η = 1`), and over-damped
(`η > 1`) regimes. -/
noncomputable def dhoCharRoot (ω η : ℝ) : ℂ :=
  (ω : ℂ) * Complex.sqrt ((η : ℂ) ^ 2 - 1)

theorem dhoCharRoot_def (ω η : ℝ) :
    dhoCharRoot ω η = (ω : ℂ) * Complex.sqrt ((η : ℂ) ^ 2 - 1) := by unfold dhoCharRoot; rfl

theorem dhoCharRoot_apply (ω η : ℝ) :
    dhoCharRoot ω η = (ω : ℂ) * Complex.sqrt ((η : ℂ) ^ 2 - 1) := by unfold dhoCharRoot; rfl

/-- Complex two-parameter exact solution of `GMEE2` (eq. 23). -/
noncomputable def gmeeDHOSolComplex (α ζ β C₁ C₂ : ℂ) (t : ℝ) : ℂ :=
  -(Complex.exp (-2 * ζ * (t : ℂ)) / α) *
    (((2 * ζ + β) * Complex.exp (-β * (t : ℂ)) + C₂ * (2 * ζ - β) * Complex.exp (β * (t : ℂ))) /
     (C₁ + Complex.exp (-2 * ζ * (t : ℂ)) *
       (C₂ * Complex.exp (β * (t : ℂ)) + Complex.exp (-β * (t : ℂ)))))

theorem gmeeDHOSolComplex_def (α ζ β C₁ C₂ : ℂ) :
    gmeeDHOSolComplex α ζ β C₁ C₂ = fun t : ℝ ↦
      -(Complex.exp (-2 * ζ * (t : ℂ)) / α) *
        (((2 * ζ + β) * Complex.exp (-β * (t : ℂ)) +
          C₂ * (2 * ζ - β) * Complex.exp (β * (t : ℂ))) /
         (C₁ + Complex.exp (-2 * ζ * (t : ℂ)) *
           (C₂ * Complex.exp (β * (t : ℂ)) + Complex.exp (-β * (t : ℂ))))) := by
  unfold gmeeDHOSolComplex; rfl

theorem gmeeDHOSolComplex_apply (α ζ β C₁ C₂ : ℂ) (t : ℝ) :
    gmeeDHOSolComplex α ζ β C₁ C₂ t =
      -(Complex.exp (-2 * ζ * (t : ℂ)) / α) *
        (((2 * ζ + β) * Complex.exp (-β * (t : ℂ)) +
          C₂ * (2 * ζ - β) * Complex.exp (β * (t : ℂ))) /
         (C₁ + Complex.exp (-2 * ζ * (t : ℂ)) *
           (C₂ * Complex.exp (β * (t : ℂ)) + Complex.exp (-β * (t : ℂ))))) := by
  unfold gmeeDHOSolComplex; rfl

/-- Complex-form expression for the `GMEE2` solution (eq. 24) before taking the real part. -/
noncomputable def gmeeDHOSolComplexMod (A ω η : ℝ) (t : ℝ) : ℂ :=
  (A : ℂ) *
    ((2 * Complex.cosh (dhoCharRoot ω η * (t : ℂ)) -
      (dhoCharRoot ω η / ((ω : ℂ) * (η : ℂ))) * Complex.sinh (dhoCharRoot ω η * (t : ℂ))) /
     (1 - (A : ℂ) * Complex.exp (-2 * (ω : ℂ) * (η : ℂ) * (t : ℂ)) *
       Complex.cosh (dhoCharRoot ω η * (t : ℂ)))) *
    Complex.exp (-2 * (ω : ℂ) * (η : ℂ) * (t : ℂ))

theorem gmeeDHOSolComplexMod_def (A ω η : ℝ) :
    gmeeDHOSolComplexMod A ω η = fun t : ℝ ↦
      (A : ℂ) *
        ((2 * Complex.cosh (dhoCharRoot ω η * (t : ℂ)) -
          (dhoCharRoot ω η / ((ω : ℂ) * (η : ℂ))) * Complex.sinh (dhoCharRoot ω η * (t : ℂ))) /
         (1 - (A : ℂ) * Complex.exp (-2 * (ω : ℂ) * (η : ℂ) * (t : ℂ)) *
           Complex.cosh (dhoCharRoot ω η * (t : ℂ)))) *
        Complex.exp (-2 * (ω : ℂ) * (η : ℂ) * (t : ℂ)) := by unfold gmeeDHOSolComplexMod; rfl

theorem gmeeDHOSolComplexMod_apply (A ω η : ℝ) (t : ℝ) :
    gmeeDHOSolComplexMod A ω η t =
      (A : ℂ) *
        ((2 * Complex.cosh (dhoCharRoot ω η * (t : ℂ)) -
          (dhoCharRoot ω η / ((ω : ℂ) * (η : ℂ))) * Complex.sinh (dhoCharRoot ω η * (t : ℂ))) /
         (1 - (A : ℂ) * Complex.exp (-2 * (ω : ℂ) * (η : ℂ) * (t : ℂ)) *
           Complex.cosh (dhoCharRoot ω η * (t : ℂ)))) *
        Complex.exp (-2 * (ω : ℂ) * (η : ℂ) * (t : ℂ)) := by unfold gmeeDHOSolComplexMod; rfl

/-- Real exact solution of `GMEE2` with `α = ζ = ω η` across all damping regimes (eq. 24). -/
noncomputable def gmeeDHOSol (A ω η : ℝ) (t : ℝ) : ℝ :=
  (gmeeDHOSolComplexMod A ω η t).re

theorem gmeeDHOSol_def (A ω η : ℝ) :
    gmeeDHOSol A ω η = fun t : ℝ ↦ (gmeeDHOSolComplexMod A ω η t).re := by unfold gmeeDHOSol; rfl

theorem gmeeDHOSol_apply (A ω η : ℝ) (t : ℝ) :
    gmeeDHOSol A ω η t = (gmeeDHOSolComplexMod A ω η t).re := by unfold gmeeDHOSol; rfl

/-- Complex-form expression for the `DHO` solution (eq. 25) induced by `gmeeDHOSol`. -/
noncomputable def dhoPlusSolComplex (A ω η : ℝ) (t : ℝ) : ℂ :=
  (A : ℂ) *
    (2 * Complex.cosh (dhoCharRoot ω η * (t : ℂ)) -
      (dhoCharRoot ω η / ((ω : ℂ) * (η : ℂ))) * Complex.sinh (dhoCharRoot ω η * (t : ℂ))) *
    Complex.exp (-(ω : ℂ) * (η : ℂ) * (t : ℂ))

theorem dhoPlusSolComplex_def (A ω η : ℝ) :
    dhoPlusSolComplex A ω η = fun t : ℝ ↦
      (A : ℂ) *
        (2 * Complex.cosh (dhoCharRoot ω η * (t : ℂ)) -
          (dhoCharRoot ω η / ((ω : ℂ) * (η : ℂ))) * Complex.sinh (dhoCharRoot ω η * (t : ℂ))) *
        Complex.exp (-(ω : ℂ) * (η : ℂ) * (t : ℂ)) := by unfold dhoPlusSolComplex; rfl

theorem dhoPlusSolComplex_apply (A ω η : ℝ) (t : ℝ) :
    dhoPlusSolComplex A ω η t =
      (A : ℂ) *
        (2 * Complex.cosh (dhoCharRoot ω η * (t : ℂ)) -
          (dhoCharRoot ω η / ((ω : ℂ) * (η : ℂ))) * Complex.sinh (dhoCharRoot ω η * (t : ℂ))) *
        Complex.exp (-(ω : ℂ) * (η : ℂ) * (t : ℂ)) := by unfold dhoPlusSolComplex; rfl

/-- Real exact solution of `DHO-eq` induced by `gmeeDHOSol` (eq. 25). -/
noncomputable def dhoPlusSol (A ω η : ℝ) (t : ℝ) : ℝ :=
  (dhoPlusSolComplex A ω η t).re

theorem dhoPlusSol_def (A ω η : ℝ) :
    dhoPlusSol A ω η = fun t : ℝ ↦ (dhoPlusSolComplex A ω η t).re := by unfold dhoPlusSol; rfl

theorem dhoPlusSol_apply (A ω η : ℝ) (t : ℝ) :
    dhoPlusSol A ω η t = (dhoPlusSolComplex A ω η t).re := by unfold dhoPlusSol; rfl

/-- Complex two-parameter exact solution of `MEE1` (eq. 29). -/
noncomputable def meeSolComplex (α βtilde C₁ C₂ : ℂ) (t : ℝ) : ℂ :=
  (βtilde / α) *
    ((C₂ * Complex.cos (βtilde * (t : ℂ)) - Complex.sin (βtilde * (t : ℂ))) /
     (C₁ + C₂ * Complex.sin (βtilde * (t : ℂ)) + Complex.cos (βtilde * (t : ℂ))))

theorem meeSolComplex_def (α βtilde C₁ C₂ : ℂ) :
    meeSolComplex α βtilde C₁ C₂ = fun t : ℝ ↦
      (βtilde / α) *
        ((C₂ * Complex.cos (βtilde * (t : ℂ)) - Complex.sin (βtilde * (t : ℂ))) /
         (C₁ + C₂ * Complex.sin (βtilde * (t : ℂ)) + Complex.cos (βtilde * (t : ℂ)))) := by
  unfold meeSolComplex; rfl

theorem meeSolComplex_apply (α βtilde C₁ C₂ : ℂ) (t : ℝ) :
    meeSolComplex α βtilde C₁ C₂ t =
      (βtilde / α) *
        ((C₂ * Complex.cos (βtilde * (t : ℂ)) - Complex.sin (βtilde * (t : ℂ))) /
         (C₁ + C₂ * Complex.sin (βtilde * (t : ℂ)) + Complex.cos (βtilde * (t : ℂ)))) := by
  unfold meeSolComplex; rfl

/-- Trigonometric parameterization of the `MEE1` general solution (eq. 30, left-hand form). -/
noncomputable def meeTrigSolComplex (α A B βtilde : ℂ) (t : ℝ) : ℂ :=
  (1 / α) *
    ((A * Complex.cos (βtilde * (t : ℂ)) - B * βtilde * Complex.sin (βtilde * (t : ℂ))) /
     (1 + (A / βtilde) * Complex.sin (βtilde * (t : ℂ)) + B * Complex.cos (βtilde * (t : ℂ))))

theorem meeTrigSolComplex_def (α A B βtilde : ℂ) :
    meeTrigSolComplex α A B βtilde = fun t : ℝ ↦
      (1 / α) *
        ((A * Complex.cos (βtilde * (t : ℂ)) - B * βtilde * Complex.sin (βtilde * (t : ℂ))) /
         (1 + (A / βtilde) * Complex.sin (βtilde * (t : ℂ)) +
           B * Complex.cos (βtilde * (t : ℂ)))) := by unfold meeTrigSolComplex; rfl

theorem meeTrigSolComplex_apply (α A B βtilde : ℂ) (t : ℝ) :
    meeTrigSolComplex α A B βtilde t =
      (1 / α) *
        ((A * Complex.cos (βtilde * (t : ℂ)) - B * βtilde * Complex.sin (βtilde * (t : ℂ))) /
         (1 + (A / βtilde) * Complex.sin (βtilde * (t : ℂ)) +
           B * Complex.cos (βtilde * (t : ℂ)))) := by unfold meeTrigSolComplex; rfl

/-- Complex-form hyperbolic expression for the `MEE1` general solution (eq. 30, right-hand form). -/
noncomputable def meeHypSolComplex (α A B ω η : ℝ) (t : ℝ) : ℂ :=
  (1 / (α : ℂ)) *
    (((A : ℂ) * Complex.cosh (dhoCharRoot ω η * (t : ℂ)) +
      (B : ℂ) * dhoCharRoot ω η * Complex.sinh (dhoCharRoot ω η * (t : ℂ))) /
     (1 + ((A : ℂ) / dhoCharRoot ω η) * Complex.sinh (dhoCharRoot ω η * (t : ℂ)) +
       (B : ℂ) * Complex.cosh (dhoCharRoot ω η * (t : ℂ))))

theorem meeHypSolComplex_def (α A B ω η : ℝ) :
    meeHypSolComplex α A B ω η = fun t : ℝ ↦
      (1 / (α : ℂ)) *
        (((A : ℂ) * Complex.cosh (dhoCharRoot ω η * (t : ℂ)) +
          (B : ℂ) * dhoCharRoot ω η * Complex.sinh (dhoCharRoot ω η * (t : ℂ))) /
         (1 + ((A : ℂ) / dhoCharRoot ω η) * Complex.sinh (dhoCharRoot ω η * (t : ℂ)) +
           (B : ℂ) * Complex.cosh (dhoCharRoot ω η * (t : ℂ)))) := by unfold meeHypSolComplex; rfl

theorem meeHypSolComplex_apply (α A B ω η : ℝ) (t : ℝ) :
    meeHypSolComplex α A B ω η t =
      (1 / (α : ℂ)) *
        (((A : ℂ) * Complex.cosh (dhoCharRoot ω η * (t : ℂ)) +
          (B : ℂ) * dhoCharRoot ω η * Complex.sinh (dhoCharRoot ω η * (t : ℂ))) /
         (1 + ((A : ℂ) / dhoCharRoot ω η) * Complex.sinh (dhoCharRoot ω η * (t : ℂ)) +
           (B : ℂ) * Complex.cosh (dhoCharRoot ω η * (t : ℂ)))) := by unfold meeHypSolComplex; rfl

/-- Real exact general solution of `MEE1` across damping regimes (eq. 30). -/
noncomputable def meeHypSol (α A B ω η : ℝ) (t : ℝ) : ℝ :=
  (meeHypSolComplex α A B ω η t).re

theorem meeHypSol_def (α A B ω η : ℝ) :
    meeHypSol α A B ω η = fun t : ℝ ↦ (meeHypSolComplex α A B ω η t).re := by unfold meeHypSol; rfl

theorem meeHypSol_apply (α A B ω η : ℝ) (t : ℝ) :
    meeHypSol α A B ω η t = (meeHypSolComplex α A B ω η t).re := by unfold meeHypSol; rfl

/-- Complex-form expression for the `DHO` solution (eq. 31) induced by `meeHypSol`. -/
noncomputable def dhoMinusSolComplex (α A B ω η : ℝ) (t : ℝ) : ℂ :=
  (1 / (α : ℂ)) *
    ((A : ℂ) * Complex.cosh (dhoCharRoot ω η * (t : ℂ)) +
      (B : ℂ) * dhoCharRoot ω η * Complex.sinh (dhoCharRoot ω η * (t : ℂ))) *
    Complex.exp (-(ω : ℂ) * (η : ℂ) * (t : ℂ))

theorem dhoMinusSolComplex_def (α A B ω η : ℝ) :
    dhoMinusSolComplex α A B ω η = fun t : ℝ ↦
      (1 / (α : ℂ)) *
        ((A : ℂ) * Complex.cosh (dhoCharRoot ω η * (t : ℂ)) +
          (B : ℂ) * dhoCharRoot ω η * Complex.sinh (dhoCharRoot ω η * (t : ℂ))) *
        Complex.exp (-(ω : ℂ) * (η : ℂ) * (t : ℂ)) := by unfold dhoMinusSolComplex; rfl

theorem dhoMinusSolComplex_apply (α A B ω η : ℝ) (t : ℝ) :
    dhoMinusSolComplex α A B ω η t =
      (1 / (α : ℂ)) *
        ((A : ℂ) * Complex.cosh (dhoCharRoot ω η * (t : ℂ)) +
          (B : ℂ) * dhoCharRoot ω η * Complex.sinh (dhoCharRoot ω η * (t : ℂ))) *
        Complex.exp (-(ω : ℂ) * (η : ℂ) * (t : ℂ)) := by unfold dhoMinusSolComplex; rfl

/-- Real exact solution of `DHO-eq` induced by `meeHypSol` (eq. 31). -/
noncomputable def dhoMinusSol (α A B ω η : ℝ) (t : ℝ) : ℝ :=
  (dhoMinusSolComplex α A B ω η t).re

theorem dhoMinusSol_def (α A B ω η : ℝ) :
    dhoMinusSol α A B ω η = fun t : ℝ ↦ (dhoMinusSolComplex α A B ω η t).re := by
  unfold dhoMinusSol; rfl

theorem dhoMinusSol_apply (α A B ω η : ℝ) (t : ℝ) :
    dhoMinusSol α A B ω η t = (dhoMinusSolComplex α A B ω η t).re := by unfold dhoMinusSol; rfl

/-- Complex-form expression for the unified damped/anti-damped harmonic oscillator general
solution (eqs. 32, 36). -/
noncomputable def dhoUnifiedSolComplex (s A B ω η : ℝ) (t : ℝ) : ℂ :=
  ((A : ℂ) * Complex.cosh (dhoCharRoot ω η * (t : ℂ)) +
    (B : ℂ) * dhoCharRoot ω η * Complex.sinh (dhoCharRoot ω η * (t : ℂ))) *
    Complex.exp (-(s : ℂ) * (ω : ℂ) * (η : ℂ) * (t : ℂ))

theorem dhoUnifiedSolComplex_def (s A B ω η : ℝ) :
    dhoUnifiedSolComplex s A B ω η = fun t : ℝ ↦
      ((A : ℂ) * Complex.cosh (dhoCharRoot ω η * (t : ℂ)) +
        (B : ℂ) * dhoCharRoot ω η * Complex.sinh (dhoCharRoot ω η * (t : ℂ))) *
        Complex.exp (-(s : ℂ) * (ω : ℂ) * (η : ℂ) * (t : ℂ)) := by unfold dhoUnifiedSolComplex; rfl

theorem dhoUnifiedSolComplex_apply (s A B ω η : ℝ) (t : ℝ) :
    dhoUnifiedSolComplex s A B ω η t =
      ((A : ℂ) * Complex.cosh (dhoCharRoot ω η * (t : ℂ)) +
        (B : ℂ) * dhoCharRoot ω η * Complex.sinh (dhoCharRoot ω η * (t : ℂ))) *
        Complex.exp (-(s : ℂ) * (ω : ℂ) * (η : ℂ) * (t : ℂ)) := by unfold dhoUnifiedSolComplex; rfl

/-- Real unified general solution of the damped/anti-damped harmonic oscillator
`U'' ± 2 ω η U' + ω^2 U = 0` across under-damped (`η < 1`), critical (`η = 1`), and
over-damped (`η > 1`) regimes (eqs. 32, 36). -/
noncomputable def dhoUnifiedSol (s A B ω η : ℝ) (t : ℝ) : ℝ :=
  (dhoUnifiedSolComplex s A B ω η t).re

theorem dhoUnifiedSol_def (s A B ω η : ℝ) :
    dhoUnifiedSol s A B ω η = fun t : ℝ ↦ (dhoUnifiedSolComplex s A B ω η t).re := by
  unfold dhoUnifiedSol; rfl

theorem dhoUnifiedSol_apply (s A B ω η : ℝ) (t : ℝ) :
    dhoUnifiedSol s A B ω η t = (dhoUnifiedSolComplex s A B ω η t).re := by
  unfold dhoUnifiedSol; rfl

/-- Position-dependent mass (PDM) coordinate transformation `q(t) = √(Q(x(t))) x(t)`
(`GMEE-PDM.tex:422`). -/
noncomputable def pdmCoordMap (Q : ℝ → ℝ) (x : ℝ → ℝ) (t : ℝ) : ℝ :=
  Real.sqrt (Q (x t)) * x t

theorem pdmCoordMap_def (Q : ℝ → ℝ) (x : ℝ → ℝ) :
    pdmCoordMap Q x = fun t : ℝ ↦ Real.sqrt (Q (x t)) * x t := by unfold pdmCoordMap; rfl

theorem pdmCoordMap_apply (Q : ℝ → ℝ) (x : ℝ → ℝ) (t : ℝ) :
    pdmCoordMap Q x t = Real.sqrt (Q (x t)) * x t := by unfold pdmCoordMap; rfl

end Papers.arxiv_2109_12059

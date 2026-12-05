module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Janel Chua, Vaibhav Agrawal, Timothy
   Breitzman, George Gazonas, Kaushik Dayal, "Phase-Field Modeling and Peridynamics for Defect
   Dynamics, and an Augmented Phase-Field Model with Viscous Stresses", arXiv:2111.11648,
   https://arxiv.org/abs/2111.11648, DOI: https://doi.org/10.1016/j.jmps.2021.104716. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2111_11648.ConstitutiveResponse

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Strain-Gradient (Viscosity-Capillarity) Model and Traveling Waves

Formalization of the viscosity-capillarity regularization of dynamic phase-boundary motion in a
one-dimensional trilinear elastic bar (`arXiv:2111.11648`), covering:

1. **Viscosity-capillarity constitutive stress and PDE**: total stress `strainGradientStress` with
   viscous damping `ρ ν u_{xt}` and capillary strain-gradient term `-ρ λ u_{xxx}`, the fourth-order
   momentum balance PDE `IsStrainGradientSolution`, and their differentiation link.
2. **Traveling-wave reduction and first integral**: fourth-order traveling-wave ODE
   `IsStrainGradientTW4`, PDE-to-ODE reduction `strainGradient_tw_iff` for `C^4` profiles
   `u(x, t) = U(x - sdot * t)`, dimensionless second-order strain ODE `IsStrainGradientStrainODE`,
   and first-integral equivalence `isStrainGradientTW4_iff_exists_strainODE`.
3. **Far-field limits and dynamic chord relation**: derivation of the far-field algebraic balance
   `strainGradientStrainODE_farField` and chord condition `strainGradientStrainODE_chord` as
   `x → ±∞`.
4. **Driving force and source sign erratum**: comparison of the literal printed expression
   `strainGradDrivingForceLiteral` with the corrected driving force `strainGradDrivingForce`,
   integral characterization `strainGradDrivingForce_eq_integral`, two-phase closed form
   `strainGradDrivingForce_two_phase`, and Maxwell-equilibrium evaluation on `(5, 1, 1, 2)`.
5. **Least-squares residuals and damping-capillarity ratio**: pointwise residual
   `strainGradientResidual`, continuous $L^2$ residual `strainGradientTotalResidual`, centered
   finite-difference residual `strainGradientDiscreteResidual`, nonnegativity and zero-residual
   characterizations, and dimensionless ratio `strainGradientOmega`.

## Main declarations

* `Papers.arxiv_2111_11648.strainGradientStress`,
  `Papers.arxiv_2111_11648.strainGradientStress_def`,
  `Papers.arxiv_2111_11648.IsStrainGradientSolution`,
  `Papers.arxiv_2111_11648.isStrainGradientSolution_def`,
  `Papers.arxiv_2111_11648.isStrainGradientSolution_iff_deriv_stress`.
* `Papers.arxiv_2111_11648.IsStrainGradientTW4`,
  `Papers.arxiv_2111_11648.isStrainGradientTW4_def`,
  `Papers.arxiv_2111_11648.IsStrainGradientStrainODE`,
  `Papers.arxiv_2111_11648.isStrainGradientStrainODE_def`,
  `Papers.arxiv_2111_11648.strainGradient_tw_iff`,
  `Papers.arxiv_2111_11648.isStrainGradientTW4_iff_exists_strainODE`.
* `Papers.arxiv_2111_11648.strainGradientStrainODE_farField`,
  `Papers.arxiv_2111_11648.strainGradientStrainODE_chord`.
* `Papers.arxiv_2111_11648.strainGradDrivingForceLiteral`,
  `Papers.arxiv_2111_11648.strainGradDrivingForceLiteral_def`,
  `Papers.arxiv_2111_11648.strainGradDrivingForce`,
  `Papers.arxiv_2111_11648.strainGradDrivingForce_def`,
  `Papers.arxiv_2111_11648.strainGradDrivingForce_eq_integral`,
  `Papers.arxiv_2111_11648.strainGradDrivingForce_two_phase`,
  `Papers.arxiv_2111_11648.strainGradient_maxwell_stress_eq`,
  `Papers.arxiv_2111_11648.strainGradDrivingForce_benchmark`,
  `Papers.arxiv_2111_11648.strainGradDrivingForceLiteral_benchmark`,
  `Papers.arxiv_2111_11648.strainGradDrivingForceLiteral_benchmark_ne_zero`.
* `Papers.arxiv_2111_11648.strainGradientResidual`,
  `Papers.arxiv_2111_11648.strainGradientResidual_def`,
  `Papers.arxiv_2111_11648.strainGradientTotalResidual`,
  `Papers.arxiv_2111_11648.strainGradientTotalResidual_def`,
  `Papers.arxiv_2111_11648.strainGradientDiscreteResidual`,
  `Papers.arxiv_2111_11648.strainGradientDiscreteResidual_def`,
  `Papers.arxiv_2111_11648.strainGradientOmega`,
  `Papers.arxiv_2111_11648.strainGradientOmega_def`,
  `Papers.arxiv_2111_11648.strainGradientResidual_eq_zero_iff`,
  `Papers.arxiv_2111_11648.strainGradientTotalResidual_nonneg`,
  `Papers.arxiv_2111_11648.strainGradientTotalResidual_eq_zero_iff`,
  `Papers.arxiv_2111_11648.strainGradientDiscreteResidual_nonneg`,
  `Papers.arxiv_2111_11648.strainGradientDiscreteResidual_eq_zero_iff`,
  `Papers.arxiv_2111_11648.strainGradientOmega_pos`,
  `Papers.arxiv_2111_11648.strainGradientOmega_sq`.

## Source correspondence

In `manuscript.tex`:
- Section `` (``):
  `strainGradientStress`, `IsStrainGradientSolution`.
- Section ``:
  - ``: `IsStrainGradientTW4`, `strainGradient_tw_iff`.
  - ``: `IsStrainGradientStrainODE`,
    `isStrainGradientTW4_iff_exists_strainODE`.
  - ``, ``:
    `strainGradientStrainODE_farField`, `strainGradientStrainODE_chord`.
  - ``: `strainGradDrivingForceLiteral`, `strainGradDrivingForce`,
    `strainGradDrivingForce_two_phase`, and Maxwell-equilibrium benchmarks.
  - ``, ``:
    `strainGradientResidual`, `strainGradientTotalResidual`, `strainGradientDiscreteResidual`,
    and `strainGradientOmega` ($\omega = 2\sqrt{\lambda}/\nu$).

## Formalization Notes

In `manuscript.tex` (``), the driving force
formula prints a `+` sign before the average-stress work term, contrary to
`` and the jump convention $\llbracket g \rrbracket = g^+ - g^-$.
At the benchmark parameters $(E_1, E_2, \varepsilon_{1m}, \varepsilon_{2m}) = (5, 1, 1, 2)$ and
Maxwell equilibrium $\varepsilon^- = \sqrt{10}/5$, $\varepsilon^+ = \sqrt{10}$, the corrected
driving force `strainGradDrivingForce` evaluates to `0`, whereas the literal printed expression
`strainGradDrivingForceLiteral` evaluates to `16` (`≠ 0`).
-/

public section

noncomputable section

open Filter MeasureTheory Set
open scoped BigOperators ContDiff Topology

namespace Papers.arxiv_2111_11648

/-! ### Viscosity-capillarity constitutive stress and PDE -/

/-- Total stress in the viscosity-capillarity (strain-gradient) model:
`σ̂(u_x) + ρ * ν * u_{xt} - ρ * lam * u_{xxx}`. -/
@[expose] def strainGradientStress (E₁ E₂ ε₁m ε₂m ρ ν lam : ℝ)
    (u : ℝ → ℝ → ℝ) (x t : ℝ) : ℝ :=
  stressResponse E₁ E₂ ε₁m ε₂m (deriv (fun y ↦ u y t) x) +
    ρ * ν * deriv (fun y ↦ deriv (fun τ ↦ u y τ) t) x -
    ρ * lam * deriv^[3] (fun y ↦ u y t) x

/-- Definitional formula for `Papers.arxiv_2111_11648.strainGradientStress`. -/
theorem strainGradientStress_def (E₁ E₂ ε₁m ε₂m ρ ν lam : ℝ)
    (u : ℝ → ℝ → ℝ) (x t : ℝ) :
    strainGradientStress E₁ E₂ ε₁m ε₂m ρ ν lam u x t =
      stressResponse E₁ E₂ ε₁m ε₂m (deriv (fun y ↦ u y t) x) +
        ρ * ν * deriv (fun y ↦ deriv (fun τ ↦ u y τ) t) x -
        ρ * lam * deriv^[3] (fun y ↦ u y t) x := rfl

/-- Pointwise momentum balance PDE for the strain-gradient model:
`∂_x (σ̂(u_x)) + ρ * ν * u_{xxt} - ρ * lam * u_{xxxx} = ρ * u_{tt}`. -/
@[expose] def IsStrainGradientSolution (E₁ E₂ ε₁m ε₂m ρ ν lam : ℝ)
    (u : ℝ → ℝ → ℝ) (x t : ℝ) : Prop :=
  deriv (fun y ↦ stressResponse E₁ E₂ ε₁m ε₂m (deriv (fun z ↦ u z t) y)) x +
      ρ * ν * deriv^[2] (fun y ↦ deriv (fun τ ↦ u y τ) t) x -
      ρ * lam * deriv^[4] (fun y ↦ u y t) x =
    ρ * deriv^[2] (fun τ ↦ u x τ) t

/-- Definitional formula for `Papers.arxiv_2111_11648.IsStrainGradientSolution`. -/
theorem isStrainGradientSolution_def (E₁ E₂ ε₁m ε₂m ρ ν lam : ℝ)
    (u : ℝ → ℝ → ℝ) (x t : ℝ) :
    IsStrainGradientSolution E₁ E₂ ε₁m ε₂m ρ ν lam u x t =
      (deriv (fun y ↦ stressResponse E₁ E₂ ε₁m ε₂m (deriv (fun z ↦ u z t) y)) x +
          ρ * ν * deriv^[2] (fun y ↦ deriv (fun τ ↦ u y τ) t) x -
          ρ * lam * deriv^[4] (fun y ↦ u y t) x =
        ρ * deriv^[2] (fun τ ↦ u x τ) t) := rfl

/-- When the elastic, viscous, and capillary stress components are differentiable in space at `x`,
`IsStrainGradientSolution` is equivalent to `∂_x (strainGradientStress ...) = ρ * u_{tt}`. -/
theorem isStrainGradientSolution_iff_deriv_stress {E₁ E₂ ε₁m ε₂m ρ ν lam : ℝ}
    {u : ℝ → ℝ → ℝ} {x t : ℝ}
    (hσ : DifferentiableAt ℝ (fun y ↦ stressResponse E₁ E₂ ε₁m ε₂m (deriv (fun z ↦ u z t) y)) x)
    (hν : DifferentiableAt ℝ (fun y ↦ deriv (fun z ↦ deriv (fun τ ↦ u z τ) t) y) x)
    (hlam : DifferentiableAt ℝ (fun y ↦ deriv^[3] (fun z ↦ u z t) y) x) :
    IsStrainGradientSolution E₁ E₂ ε₁m ε₂m ρ ν lam u x t ↔
      deriv (fun y ↦ strainGradientStress E₁ E₂ ε₁m ε₂m ρ ν lam u y t) x =
        ρ * deriv^[2] (fun τ ↦ u x τ) t := by
  have hsum : HasDerivAt (fun y ↦ strainGradientStress E₁ E₂ ε₁m ε₂m ρ ν lam u y t)
      (deriv (fun y ↦ stressResponse E₁ E₂ ε₁m ε₂m (deriv (fun z ↦ u z t) y)) x +
        ρ * ν * deriv (fun y ↦ deriv (fun z ↦ deriv (fun τ ↦ u z τ) t) y) x -
        ρ * lam * deriv (fun y ↦ deriv^[3] (fun z ↦ u z t) y) x) x := by
    have h1 := hσ.hasDerivAt
    have h2 := hν.hasDerivAt.const_mul (ρ * ν)
    have h3 := hlam.hasDerivAt.const_mul (ρ * lam)
    refine ((h1.add h2).sub h3).congr_of_eventuallyEq (Eventually.of_forall fun y ↦ ?_)
    exact (strainGradientStress_def E₁ E₂ ε₁m ε₂m ρ ν lam u y t).symm
  have hderiv : deriv (fun y ↦ strainGradientStress E₁ E₂ ε₁m ε₂m ρ ν lam u y t) x =
      deriv (fun y ↦ stressResponse E₁ E₂ ε₁m ε₂m (deriv (fun z ↦ u z t) y)) x +
        ρ * ν * deriv^[2] (fun y ↦ deriv (fun τ ↦ u y τ) t) x -
        ρ * lam * deriv^[4] (fun y ↦ u y t) x := by
    rw [hsum.deriv]
    rfl
  rw [isStrainGradientSolution_def, hderiv]

/-! ### Traveling-wave reduction and first integral -/

/-- Fourth-order traveling-wave ODE `(σ̂(U'))' - sdot * ρ * ν * U''' - ρ * lam * U'''' =
sdot ^ 2 * ρ * U''` in the moving coordinate `x̃ = x - sdot * t`. -/
@[expose] def IsStrainGradientTW4 (E₁ E₂ ε₁m ε₂m ρ ν lam sdot : ℝ)
    (U : ℝ → ℝ) (x : ℝ) : Prop :=
  deriv (fun y ↦ stressResponse E₁ E₂ ε₁m ε₂m (deriv U y)) x -
      sdot * ρ * ν * deriv^[3] U x -
      ρ * lam * deriv^[4] U x =
    sdot ^ 2 * ρ * deriv^[2] U x

/-- Definitional formula for `Papers.arxiv_2111_11648.IsStrainGradientTW4`. -/
theorem isStrainGradientTW4_def (E₁ E₂ ε₁m ε₂m ρ ν lam sdot : ℝ)
    (U : ℝ → ℝ) (x : ℝ) :
    IsStrainGradientTW4 E₁ E₂ ε₁m ε₂m ρ ν lam sdot U x =
      (deriv (fun y ↦ stressResponse E₁ E₂ ε₁m ε₂m (deriv U y)) x -
          sdot * ρ * ν * deriv^[3] U x -
          ρ * lam * deriv^[4] U x =
        sdot ^ 2 * ρ * deriv^[2] U x) := rfl

/-- Nondimensionalized second-order strain ODE obtained by integrating the traveling-wave ODE once:
`(1 / E₂) * σ̂(Eprof x) - M₂ * (ν / c₂) * Eprof' x - (lam / c₂ ^ 2) * Eprof'' x =
M₂ ^ 2 * Eprof x + C`. -/
@[expose] def IsStrainGradientStrainODE (E₁ E₂ ε₁m ε₂m c₂ M₂ ν lam C : ℝ)
    (Eprof : ℝ → ℝ) (x : ℝ) : Prop :=
  (1 / E₂) * stressResponse E₁ E₂ ε₁m ε₂m (Eprof x) -
      M₂ * (ν / c₂) * deriv Eprof x -
      (lam / c₂ ^ 2) * deriv (deriv Eprof) x =
    M₂ ^ 2 * Eprof x + C

/-- Definitional formula for `Papers.arxiv_2111_11648.IsStrainGradientStrainODE`. -/
theorem isStrainGradientStrainODE_def (E₁ E₂ ε₁m ε₂m c₂ M₂ ν lam C : ℝ)
    (Eprof : ℝ → ℝ) (x : ℝ) :
    IsStrainGradientStrainODE E₁ E₂ ε₁m ε₂m c₂ M₂ ν lam C Eprof x =
      ((1 / E₂) * stressResponse E₁ E₂ ε₁m ε₂m (Eprof x) -
          M₂ * (ν / c₂) * deriv Eprof x -
          (lam / c₂ ^ 2) * deriv (deriv Eprof) x =
        M₂ ^ 2 * Eprof x + C) := rfl

private lemma iterate_deriv_sub_const :
    ∀ (k : ℕ) (f : ℝ → ℝ) (c x : ℝ),
      deriv^[k] (fun y ↦ f (y - c)) x = deriv^[k] f (x - c)
  | 0, _, _, _ => rfl
  | k + 1, f, c, x => by
    change deriv^[k] (deriv (fun y ↦ f (y - c))) x = deriv^[k] (deriv f) (x - c)
    rw [show deriv (fun y ↦ f (y - c)) = fun y ↦ deriv f (y - c) from
      funext (deriv_comp_sub_const f c)]
    exact iterate_deriv_sub_const k (deriv f) c x

private lemma contDiff_four_deriv_diffs {U : ℝ → ℝ} (hU : ContDiff ℝ 4 U) :
    Differentiable ℝ U ∧ Differentiable ℝ (deriv U) ∧
      Differentiable ℝ (deriv^[2] U) ∧ Differentiable ℝ (deriv^[3] U) := by
  have h0 : Differentiable ℝ U := hU.differentiable (by norm_num)
  have h1c : ContDiff ℝ 3 (deriv^[1] U) := hU.iterate_deriv' 3 1
  have h1 : Differentiable ℝ (deriv U) := h1c.differentiable (by norm_num)
  have h2c : ContDiff ℝ 2 (deriv^[2] U) := hU.iterate_deriv' 2 2
  have h2 : Differentiable ℝ (deriv^[2] U) := h2c.differentiable (by norm_num)
  have h3c : ContDiff ℝ 1 (deriv^[3] U) := hU.iterate_deriv' 1 3
  have h3 : Differentiable ℝ (deriv^[3] U) := h3c.differentiable (by norm_num)
  exact ⟨h0, h1, h2, h3⟩

private lemma deriv_comp_sub_mul {f : ℝ → ℝ} (hf : Differentiable ℝ f) (a b t : ℝ) :
    deriv (fun s ↦ f (a - b * s)) t = -b * deriv f (a - b * t) := by
  have hlin : HasDerivAt (fun s : ℝ ↦ a - b * s) (-b) t := by
    simpa [mul_one] using ((hasDerivAt_id t).const_mul b).const_sub a
  have hd := (hf (a - b * t)).hasDerivAt.comp t hlin
  simpa [Function.comp_def, mul_comm] using hd.deriv

private lemma deriv_const_mul_sub_const {f : ℝ → ℝ} (hf : Differentiable ℝ f) (a c x : ℝ) :
    deriv (fun y ↦ a * f (y - c)) x = a * deriv f (x - c) := by
  have hlin : HasDerivAt (fun y : ℝ ↦ y - c) 1 x := (hasDerivAt_id x).sub_const c
  have hd := ((hf (x - c)).hasDerivAt.comp x hlin).const_mul a
  simpa [Function.comp_def] using hd.deriv

/-- Traveling-wave reduction: for `U ∈ C^4(ℝ)` and `u(x, t) = U(x - sdot * t)`, the
viscosity-capillarity PDE holds at `(x, t)` if and only if the fourth-order traveling-wave ODE
holds at `x - sdot * t`. -/
theorem strainGradient_tw_iff {E₁ E₂ ε₁m ε₂m ρ ν lam sdot : ℝ} {U : ℝ → ℝ}
    (hU : ContDiff ℝ 4 U) (x t : ℝ) :
    IsStrainGradientSolution E₁ E₂ ε₁m ε₂m ρ ν lam (fun y τ ↦ U (y - sdot * τ)) x t ↔
      IsStrainGradientTW4 E₁ E₂ ε₁m ε₂m ρ ν lam sdot U (x - sdot * t) := by
  rcases contDiff_four_deriv_diffs hU with ⟨hU0, hU1, hU2, _⟩
  have hdt : ∀ y τ, deriv (fun s ↦ U (y - sdot * s)) τ = -sdot * deriv U (y - sdot * τ) :=
    fun y τ ↦ deriv_comp_sub_mul hU0 y sdot τ
  have hdx_strain : ∀ y, deriv (fun z ↦ U (z - sdot * t)) y = deriv U (y - sdot * t) :=
    fun y ↦ deriv_comp_sub_const U (sdot * t) y
  have hstress :
      deriv (fun y ↦ stressResponse E₁ E₂ ε₁m ε₂m (deriv (fun z ↦ U (z - sdot * t)) y)) x =
        deriv (fun y ↦ stressResponse E₁ E₂ ε₁m ε₂m (deriv U y)) (x - sdot * t) := by
    simp_rw [hdx_strain]
    exact deriv_comp_sub_const (fun y ↦ stressResponse E₁ E₂ ε₁m ε₂m (deriv U y)) (sdot * t) x
  have hxxt :
      deriv^[2] (fun y ↦ deriv (fun τ ↦ U (y - sdot * τ)) t) x =
        -sdot * deriv^[3] U (x - sdot * t) := by
    have hfun : (fun y ↦ deriv (fun τ ↦ U (y - sdot * τ)) t) =
        fun y ↦ -sdot * deriv U (y - sdot * t) := funext fun y ↦ hdt y t
    rw [hfun]
    change deriv (deriv (fun z ↦ -sdot * deriv U (z - sdot * t))) x =
      -sdot * deriv^[3] U (x - sdot * t)
    rw [show deriv (fun z ↦ -sdot * deriv U (z - sdot * t)) =
      fun y ↦ -sdot * deriv^[2] U (y - sdot * t) from
      funext fun y ↦ deriv_const_mul_sub_const hU1 (-sdot) (sdot * t) y]
    exact deriv_const_mul_sub_const hU2 (-sdot) (sdot * t) x
  have hxxxx : deriv^[4] (fun y ↦ U (y - sdot * t)) x = deriv^[4] U (x - sdot * t) :=
    iterate_deriv_sub_const 4 U (sdot * t) x
  have htt : deriv^[2] (fun τ ↦ U (x - sdot * τ)) t = sdot ^ 2 * deriv^[2] U (x - sdot * t) := by
    change deriv (deriv (fun τ ↦ U (x - sdot * τ))) t = sdot ^ 2 * deriv^[2] U (x - sdot * t)
    rw [show deriv (fun τ ↦ U (x - sdot * τ)) = fun τ ↦ -sdot * deriv U (x - sdot * τ) from
      funext (hdt x)]
    have hlin : HasDerivAt (fun τ : ℝ ↦ x - sdot * τ) (-sdot) t := by
      simpa [mul_one] using ((hasDerivAt_id t).const_mul sdot).const_sub x
    have hd := ((hU1 (x - sdot * t)).hasDerivAt.comp t hlin).const_mul (-sdot)
    have hd' : deriv (fun τ ↦ -sdot * deriv U (x - sdot * τ)) t =
        -sdot * (deriv (deriv U) (x - sdot * t) * -sdot) := by
      simpa [Function.comp_def] using hd.deriv
    rw [hd']
    change -sdot * (deriv^[2] U (x - sdot * t) * -sdot) = sdot ^ 2 * deriv^[2] U (x - sdot * t)
    ring
  rw [isStrainGradientSolution_def, isStrainGradientTW4_def, hstress, hxxt, hxxxx, htt]
  constructor <;> intro h <;> linarith

/-- First-integral equivalence between the fourth-order traveling-wave ODE and the existence of an
integration constant `C` satisfying the second-order strain ODE `IsStrainGradientStrainODE`. -/
theorem isStrainGradientTW4_iff_exists_strainODE
    {E₁ E₂ ε₁m ε₂m ρ ν lam sdot : ℝ} (hρ : 0 < ρ) (hE₂ : 0 < E₂) {U : ℝ → ℝ}
    (hU : ContDiff ℝ 4 U)
    (hσ : Differentiable ℝ (fun y ↦ stressResponse E₁ E₂ ε₁m ε₂m (deriv U y))) :
    (∀ x, IsStrainGradientTW4 E₁ E₂ ε₁m ε₂m ρ ν lam sdot U x) ↔
      ∃ C : ℝ, ∀ x, IsStrainGradientStrainODE E₁ E₂ ε₁m ε₂m
        (sonicSpeed E₂ ρ) (machNumber E₂ ρ sdot) ν lam C (deriv U) x := by
  rcases contDiff_four_deriv_diffs hU with ⟨_, hU1, hU2, hU3⟩
  let F : ℝ → ℝ := fun x ↦
    stressResponse E₁ E₂ ε₁m ε₂m (deriv U x) -
      sdot * ρ * ν * deriv^[2] U x -
      ρ * lam * deriv^[3] U x -
      sdot ^ 2 * ρ * deriv U x
  have hF_diff : Differentiable ℝ F :=
    (((hσ.sub (hU2.const_mul (sdot * ρ * ν))).sub (hU3.const_mul (ρ * lam))).sub
      (hU1.const_mul (sdot ^ 2 * ρ)))
  have hF_deriv : ∀ x, deriv F x =
      deriv (fun y ↦ stressResponse E₁ E₂ ε₁m ε₂m (deriv U y)) x -
        sdot * ρ * ν * deriv^[3] U x -
        ρ * lam * deriv^[4] U x -
        sdot ^ 2 * ρ * deriv^[2] U x := by
    intro x
    have h1 := (hσ x).hasDerivAt
    have h2 := (hU2 x).hasDerivAt.const_mul (sdot * ρ * ν)
    have h3 := (hU3 x).hasDerivAt.const_mul (ρ * lam)
    have h4 := (hU1 x).hasDerivAt.const_mul (sdot ^ 2 * ρ)
    exact ((h1.sub h2).sub h3).sub h4 |>.deriv
  have htw_iff : ∀ x, IsStrainGradientTW4 E₁ E₂ ε₁m ε₂m ρ ν lam sdot U x ↔ deriv F x = 0 := by
    intro x
    rw [isStrainGradientTW4_def, hF_deriv x, sub_eq_zero]
  have hc₂_pos : 0 < sonicSpeed E₂ ρ := sonicSpeed_pos hE₂ hρ
  have hc₂_sq : sonicSpeed E₂ ρ ^ 2 = E₂ / ρ := sonicSpeed_sq hE₂.le hρ
  have hode_iff : ∀ C x,
      IsStrainGradientStrainODE E₁ E₂ ε₁m ε₂m
        (sonicSpeed E₂ ρ) (machNumber E₂ ρ sdot) ν lam C (deriv U) x ↔
      F x = E₂ * C := by
    intro C x
    rw [isStrainGradientStrainODE_def, machNumber_def]
    have halg : (1 / E₂) * stressResponse E₁ E₂ ε₁m ε₂m (deriv U x) -
        (sdot / sonicSpeed E₂ ρ) * (ν / sonicSpeed E₂ ρ) * deriv (deriv U) x -
        (lam / sonicSpeed E₂ ρ ^ 2) * deriv (deriv (deriv U)) x -
        (sdot / sonicSpeed E₂ ρ) ^ 2 * deriv U x =
        (1 / E₂) * F x := by
      dsimp only [F]
      change (1 / E₂) * stressResponse E₁ E₂ ε₁m ε₂m (deriv U x) -
          (sdot / sonicSpeed E₂ ρ) * (ν / sonicSpeed E₂ ρ) * deriv^[2] U x -
          (lam / sonicSpeed E₂ ρ ^ 2) * deriv^[3] U x -
          (sdot / sonicSpeed E₂ ρ) ^ 2 * deriv U x =
        (1 / E₂) * (stressResponse E₁ E₂ ε₁m ε₂m (deriv U x) -
          sdot * ρ * ν * deriv^[2] U x -
          ρ * lam * deriv^[3] U x -
          sdot ^ 2 * ρ * deriv U x)
      have hdiv_sq : (sdot / sonicSpeed E₂ ρ) * (ν / sonicSpeed E₂ ρ) =
          (sdot * ν) / (E₂ / ρ) := by
        rw [← hc₂_sq]
        ring
      rw [hdiv_sq, div_pow, hc₂_sq]
      field_simp [hE₂.ne', hρ.ne']
    constructor <;> intro h
    · have h' : (1 / E₂) * F x = C := by linarith
      calc
        F x = E₂ * ((1 / E₂) * F x) := by field_simp [hE₂.ne']
        _ = E₂ * C := by rw [h']
    · have h' : (1 / E₂) * F x = C := by
        rw [h]
        field_simp [hE₂.ne']
      linarith
  constructor
  · intro htw
    have hderiv0 : ∀ x, deriv F x = 0 := fun x ↦ (htw_iff x).mp (htw x)
    refine ⟨F 0 / E₂, fun x ↦ (hode_iff (F 0 / E₂) x).mpr ?_⟩
    rw [is_const_of_deriv_eq_zero hF_diff hderiv0 x 0]
    field_simp [hE₂.ne']
  · rintro ⟨C, hode⟩ x
    have hconst : F = fun _ ↦ E₂ * C := funext fun y ↦ (hode_iff C y).mp (hode y)
    refine (htw_iff x).mpr ?_
    rw [hconst]
    exact deriv_const x (E₂ * C)

/-! ### Far-field limits and dynamic chord relation -/

private lemma strainGradientStrainODE_limit {E₁ E₂ ε₁m ε₂m c₂ M₂ ν lam C ε : ℝ}
    {Eprof : ℝ → ℝ} {l : Filter ℝ} [l.NeBot] (hε : ε₁m < ε₂m)
    (hode : ∀ x, IsStrainGradientStrainODE E₁ E₂ ε₁m ε₂m c₂ M₂ ν lam C Eprof x)
    (hlim : Tendsto Eprof l (𝓝 ε))
    (hlim1 : Tendsto (deriv Eprof) l (𝓝 0))
    (hlim2 : Tendsto (deriv (deriv Eprof)) l (𝓝 0)) :
    (1 / E₂) * stressResponse E₁ E₂ ε₁m ε₂m ε = M₂ ^ 2 * ε + C := by
  have hσ : Tendsto (fun x ↦ stressResponse E₁ E₂ ε₁m ε₂m (Eprof x)) l
      (𝓝 (stressResponse E₁ E₂ ε₁m ε₂m ε)) :=
    (continuous_stressResponse hε).continuousAt.tendsto.comp hlim
  have hlhs : Tendsto (fun x ↦
      (1 / E₂) * stressResponse E₁ E₂ ε₁m ε₂m (Eprof x) -
        M₂ * (ν / c₂) * deriv Eprof x -
        (lam / c₂ ^ 2) * deriv (deriv Eprof) x) l
      (𝓝 ((1 / E₂) * stressResponse E₁ E₂ ε₁m ε₂m ε -
        M₂ * (ν / c₂) * 0 - (lam / c₂ ^ 2) * 0)) :=
    ((hσ.const_mul (1 / E₂)).sub (hlim1.const_mul (M₂ * (ν / c₂)))).sub
      (hlim2.const_mul (lam / c₂ ^ 2))
  have hrhs : Tendsto (fun x ↦ M₂ ^ 2 * Eprof x + C) l (𝓝 (M₂ ^ 2 * ε + C)) :=
    (hlim.const_mul (M₂ ^ 2)).add tendsto_const_nhds
  have heq : (fun x ↦
      (1 / E₂) * stressResponse E₁ E₂ ε₁m ε₂m (Eprof x) -
        M₂ * (ν / c₂) * deriv Eprof x -
        (lam / c₂ ^ 2) * deriv (deriv Eprof) x) = fun x ↦ M₂ ^ 2 * Eprof x + C :=
    funext fun x ↦ (isStrainGradientStrainODE_def E₁ E₂ ε₁m ε₂m c₂ M₂ ν lam C Eprof x).mp (hode x)
  rw [heq] at hlhs
  have hres := tendsto_nhds_unique hlhs hrhs
  linarith

/-- Far-field algebraic equilibrium equations for a traveling-wave strain profile whose
derivatives decay to `0` at `±∞`. -/
theorem strainGradientStrainODE_farField {E₁ E₂ ε₁m ε₂m c₂ M₂ ν lam C εp εm : ℝ}
    {Eprof : ℝ → ℝ} (hε : ε₁m < ε₂m)
    (hode : ∀ x, IsStrainGradientStrainODE E₁ E₂ ε₁m ε₂m c₂ M₂ ν lam C Eprof x)
    (hp : Tendsto Eprof atTop (𝓝 εp))
    (hp1 : Tendsto (deriv Eprof) atTop (𝓝 0))
    (hp2 : Tendsto (deriv (deriv Eprof)) atTop (𝓝 0))
    (hm : Tendsto Eprof atBot (𝓝 εm))
    (hm1 : Tendsto (deriv Eprof) atBot (𝓝 0))
    (hm2 : Tendsto (deriv (deriv Eprof)) atBot (𝓝 0)) :
    (1 / E₂) * stressResponse E₁ E₂ ε₁m ε₂m εp = M₂ ^ 2 * εp + C ∧
      (1 / E₂) * stressResponse E₁ E₂ ε₁m ε₂m εm = M₂ ^ 2 * εm + C :=
  ⟨strainGradientStrainODE_limit hε hode hp hp1 hp2,
    strainGradientStrainODE_limit hε hode hm hm1 hm2⟩

/-- Strain-gradient chord relation linking far-field states `εm` and `εp` to `E₂ * M₂ ^ 2`. -/
theorem strainGradientStrainODE_chord {E₁ E₂ ε₁m ε₂m c₂ M₂ ν lam C εp εm : ℝ}
    {Eprof : ℝ → ℝ} (hε : ε₁m < ε₂m) (hE₂ : E₂ ≠ 0) (hεpm : εp ≠ εm)
    (hode : ∀ x, IsStrainGradientStrainODE E₁ E₂ ε₁m ε₂m c₂ M₂ ν lam C Eprof x)
    (hp : Tendsto Eprof atTop (𝓝 εp))
    (hp1 : Tendsto (deriv Eprof) atTop (𝓝 0))
    (hp2 : Tendsto (deriv (deriv Eprof)) atTop (𝓝 0))
    (hm : Tendsto Eprof atBot (𝓝 εm))
    (hm1 : Tendsto (deriv Eprof) atBot (𝓝 0))
    (hm2 : Tendsto (deriv (deriv Eprof)) atBot (𝓝 0)) :
    (stressResponse E₁ E₂ ε₁m ε₂m εp - stressResponse E₁ E₂ ε₁m ε₂m εm) / (εp - εm) =
      E₂ * M₂ ^ 2 := by
  obtain ⟨hfp, hfm⟩ := strainGradientStrainODE_farField hε hode hp hp1 hp2 hm hm1 hm2
  have hsub : (1 / E₂) * (stressResponse E₁ E₂ ε₁m ε₂m εp - stressResponse E₁ E₂ ε₁m ε₂m εm) =
      M₂ ^ 2 * (εp - εm) := by
    linarith
  have hmul : stressResponse E₁ E₂ ε₁m ε₂m εp - stressResponse E₁ E₂ ε₁m ε₂m εm =
      E₂ * M₂ ^ 2 * (εp - εm) := by
    calc
      stressResponse E₁ E₂ ε₁m ε₂m εp - stressResponse E₁ E₂ ε₁m ε₂m εm
          = E₂ * ((1 / E₂) * (stressResponse E₁ E₂ ε₁m ε₂m εp -
              stressResponse E₁ E₂ ε₁m ε₂m εm)) := by field_simp [hE₂]
      _ = E₂ * (M₂ ^ 2 * (εp - εm)) := by rw [hsub]
      _ = E₂ * M₂ ^ 2 * (εp - εm) := by ring
  have hdiff : εp - εm ≠ 0 := sub_ne_zero.mpr hεpm
  rw [hmul]
  field_simp [hdiff]

/-! ### Driving force and source sign erratum -/

/-- Literal printed driving force formula from `manuscript.tex` (``),
which uses `+` instead of `-` before the average-stress work term. -/
@[expose] def strainGradDrivingForceLiteral (E₁ E₂ ε₁m ε₂m εm εp : ℝ) : ℝ :=
  strainEnergy E₁ E₂ ε₁m ε₂m εp - strainEnergy E₁ E₂ ε₁m ε₂m εm +
    ((stressResponse E₁ E₂ ε₁m ε₂m εp + stressResponse E₁ E₂ ε₁m ε₂m εm) / 2) * (εp - εm)

/-- Definitional formula for `Papers.arxiv_2111_11648.strainGradDrivingForceLiteral`. -/
theorem strainGradDrivingForceLiteral_def (E₁ E₂ ε₁m ε₂m εm εp : ℝ) :
    strainGradDrivingForceLiteral E₁ E₂ ε₁m ε₂m εm εp =
      strainEnergy E₁ E₂ ε₁m ε₂m εp - strainEnergy E₁ E₂ ε₁m ε₂m εm +
        ((stressResponse E₁ E₂ ε₁m ε₂m εp + stressResponse E₁ E₂ ε₁m ε₂m εm) / 2) *
          (εp - εm) := rfl

/-- Corrected Abeyaratne--Knowles driving force `⟦W(ε)⟧ - ((σ̂(ε⁺) + σ̂(ε⁻)) / 2) * ⟦ε⟧`
matching `` and the jump convention `⟦g⟧ = g⁺ - g⁻`. -/
@[expose] def strainGradDrivingForce (E₁ E₂ ε₁m ε₂m εm εp : ℝ) : ℝ :=
  strainEnergy E₁ E₂ ε₁m ε₂m εp - strainEnergy E₁ E₂ ε₁m ε₂m εm -
    ((stressResponse E₁ E₂ ε₁m ε₂m εp + stressResponse E₁ E₂ ε₁m ε₂m εm) / 2) * (εp - εm)

/-- Definitional formula for `Papers.arxiv_2111_11648.strainGradDrivingForce`. -/
theorem strainGradDrivingForce_def (E₁ E₂ ε₁m ε₂m εm εp : ℝ) :
    strainGradDrivingForce E₁ E₂ ε₁m ε₂m εm εp =
      strainEnergy E₁ E₂ ε₁m ε₂m εp - strainEnergy E₁ E₂ ε₁m ε₂m εm -
        ((stressResponse E₁ E₂ ε₁m ε₂m εp + stressResponse E₁ E₂ ε₁m ε₂m εm) / 2) *
          (εp - εm) := rfl

/-- Equal-area integral representation of the corrected driving force when `ε₁m < ε₂m`. -/
theorem strainGradDrivingForce_eq_integral {E₁ E₂ ε₁m ε₂m : ℝ} (hε : ε₁m < ε₂m) (εm εp : ℝ) :
    strainGradDrivingForce E₁ E₂ ε₁m ε₂m εm εp =
      ∫ t in εm..εp, stressResponse E₁ E₂ ε₁m ε₂m t -
        (stressResponse E₁ E₂ ε₁m ε₂m εp + stressResponse E₁ E₂ ε₁m ε₂m εm) / 2 := by
  have hint1 : IntervalIntegrable (stressResponse E₁ E₂ ε₁m ε₂m) volume εm εp :=
    (continuous_stressResponse hε).intervalIntegrable εm εp
  have hint2 : IntervalIntegrable
      (fun _ : ℝ ↦ (stressResponse E₁ E₂ ε₁m ε₂m εp + stressResponse E₁ E₂ ε₁m ε₂m εm) / 2)
      volume εm εp := intervalIntegrable_const
  have hftc :
      ∫ t in εm..εp, stressResponse E₁ E₂ ε₁m ε₂m t =
        strainEnergy E₁ E₂ ε₁m ε₂m εp - strainEnergy E₁ E₂ ε₁m ε₂m εm :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun x _ ↦ hasDerivAt_strainEnergy hε x) hint1
  rw [intervalIntegral.integral_sub hint1 hint2, hftc, intervalIntegral.integral_const,
    smul_eq_mul, strainGradDrivingForce_def]
  ring

/-- Closed-form driving force across phase 1 (`εm ≤ ε₁m`) and phase 2 (`ε₂m < εp`) when
`ε₁m < ε₂m`: `((E₁ - E₂) * (ε₁m * ε₂m - εm * εp)) / 2`. -/
theorem strainGradDrivingForce_two_phase {E₁ E₂ ε₁m ε₂m εm εp : ℝ}
    (hε : ε₁m < ε₂m) (hm : εm ≤ ε₁m) (hp : ε₂m < εp) :
    strainGradDrivingForce E₁ E₂ ε₁m ε₂m εm εp =
      ((E₁ - E₂) * (ε₁m * ε₂m - εm * εp)) / 2 := by
  rw [strainGradDrivingForce_def, strainEnergy_of_gt hε hp, strainEnergy_of_le hm,
    stressResponse_of_gt hε hp, stressResponse_of_le hm, deltaPsi_eq hε.ne]
  ring

private lemma sqrt10_div5_le_one : Real.sqrt 10 / 5 ≤ 1 := by
  have hle : Real.sqrt 10 ≤ 5 :=
    (Real.sqrt_le_iff).mpr ⟨by norm_num, by norm_num⟩
  linarith

private lemma two_lt_sqrt10 : 2 < Real.sqrt 10 :=
  (Real.lt_sqrt (by norm_num)).mpr (by norm_num)

/-- At the benchmark parameters `(5, 1, 1, 2)` and Maxwell equilibrium strains
`εm = √10 / 5`, `εp = √10`, the phase-1 and phase-2 stresses agree at `√10`. -/
theorem strainGradient_maxwell_stress_eq :
    stressResponse 5 1 1 2 (Real.sqrt 10 / 5) = Real.sqrt 10 ∧
      stressResponse 5 1 1 2 (Real.sqrt 10) = Real.sqrt 10 := by
  rw [stressResponse_of_le sqrt10_div5_le_one,
    stressResponse_of_gt (by norm_num : (1 : ℝ) < 2) two_lt_sqrt10]
  constructor <;> ring

/-- At the benchmark parameters `(5, 1, 1, 2)` and Maxwell equilibrium strains
`εm = √10 / 5`, `εp = √10`, the corrected driving force vanishes. -/
theorem strainGradDrivingForce_benchmark :
    strainGradDrivingForce 5 1 1 2 (Real.sqrt 10 / 5) (Real.sqrt 10) = 0 := by
  rw [strainGradDrivingForce_two_phase (by norm_num) sqrt10_div5_le_one two_lt_sqrt10]
  have hsq : Real.sqrt 10 * Real.sqrt 10 = 10 := Real.mul_self_sqrt (by norm_num)
  calc
    ((5 - 1 : ℝ) * (1 * 2 - (Real.sqrt 10 / 5) * Real.sqrt 10)) / 2
        = (4 * (2 - (Real.sqrt 10 * Real.sqrt 10) / 5)) / 2 := by ring
    _ = 0 := by rw [hsq]; norm_num

/-- At the benchmark parameters `(5, 1, 1, 2)` and Maxwell equilibrium strains
`εm = √10 / 5`, `εp = √10`, the literal formula in `` evaluates
to `16` instead of `0`. -/
theorem strainGradDrivingForceLiteral_benchmark :
    strainGradDrivingForceLiteral 5 1 1 2 (Real.sqrt 10 / 5) (Real.sqrt 10) = 16 := by
  rw [strainGradDrivingForceLiteral_def,
    strainEnergy_of_gt (by norm_num : (1 : ℝ) < 2) two_lt_sqrt10,
    strainEnergy_of_le sqrt10_div5_le_one,
    stressResponse_of_gt (by norm_num : (1 : ℝ) < 2) two_lt_sqrt10,
    stressResponse_of_le sqrt10_div5_le_one,
    deltaPsi_eq (by norm_num : (1 : ℝ) ≠ 2)]
  have hsq : Real.sqrt 10 ^ 2 = 10 := Real.sq_sqrt (by norm_num)
  have hmul : Real.sqrt 10 * Real.sqrt 10 = 10 := Real.mul_self_sqrt (by norm_num)
  calc
    (1 / 2 : ℝ) * 1 * Real.sqrt 10 ^ 2 + (5 - 1) * 1 * 2 / 2 -
        (1 / 2) * 5 * (Real.sqrt 10 / 5) ^ 2 +
        ((1 * Real.sqrt 10 + 5 * (Real.sqrt 10 / 5)) / 2) * (Real.sqrt 10 - Real.sqrt 10 / 5)
        = (1 / 2 : ℝ) * Real.sqrt 10 ^ 2 + 4 - (1 / 10) * Real.sqrt 10 ^ 2 +
            (4 / 5) * (Real.sqrt 10 * Real.sqrt 10) := by ring
    _ = 16 := by rw [hsq, hmul]; norm_num

/-- Counterexample showing the literal formula in `` is nonzero at
Maxwell equilibrium on `(5, 1, 1, 2)`. -/
theorem strainGradDrivingForceLiteral_benchmark_ne_zero :
    strainGradDrivingForceLiteral 5 1 1 2 (Real.sqrt 10 / 5) (Real.sqrt 10) ≠ 0 := by
  rw [strainGradDrivingForceLiteral_benchmark]
  norm_num

/-! ### Residuals and damping-capillarity ratio -/

/-- Pointwise residual `r(x)` of the second-order traveling-wave strain ODE. -/
@[expose] def strainGradientResidual (E₁ E₂ ε₁m ε₂m c₂ M₂ ν lam C : ℝ)
    (Eprof : ℝ → ℝ) (x : ℝ) : ℝ :=
  (1 / E₂) * stressResponse E₁ E₂ ε₁m ε₂m (Eprof x) -
    M₂ * (ν / c₂) * deriv Eprof x -
    (lam / c₂ ^ 2) * deriv (deriv Eprof) x -
    M₂ ^ 2 * Eprof x - C

/-- Definitional formula for `Papers.arxiv_2111_11648.strainGradientResidual`. -/
theorem strainGradientResidual_def (E₁ E₂ ε₁m ε₂m c₂ M₂ ν lam C : ℝ)
    (Eprof : ℝ → ℝ) (x : ℝ) :
    strainGradientResidual E₁ E₂ ε₁m ε₂m c₂ M₂ ν lam C Eprof x =
      (1 / E₂) * stressResponse E₁ E₂ ε₁m ε₂m (Eprof x) -
        M₂ * (ν / c₂) * deriv Eprof x -
        (lam / c₂ ^ 2) * deriv (deriv Eprof) x -
        M₂ ^ 2 * Eprof x - C := rfl

/-- Continuous $L^2$ residual `R = ∫ x, r(x)^2` over `ℝ`. -/
@[expose] def strainGradientTotalResidual (E₁ E₂ ε₁m ε₂m c₂ M₂ ν lam C : ℝ)
    (Eprof : ℝ → ℝ) : ℝ :=
  ∫ x : ℝ, (strainGradientResidual E₁ E₂ ε₁m ε₂m c₂ M₂ ν lam C Eprof x) ^ 2

/-- Definitional formula for `Papers.arxiv_2111_11648.strainGradientTotalResidual`. -/
theorem strainGradientTotalResidual_def (E₁ E₂ ε₁m ε₂m c₂ M₂ ν lam C : ℝ)
    (Eprof : ℝ → ℝ) :
    strainGradientTotalResidual E₁ E₂ ε₁m ε₂m c₂ M₂ ν lam C Eprof =
      ∫ x : ℝ, (strainGradientResidual E₁ E₂ ε₁m ε₂m c₂ M₂ ν lam C Eprof x) ^ 2 := rfl

/-- Centered finite-difference discretization of the $L^2$ residual over `N` intervals of step
`dx` and nodal strain values `Evals 0, ..., Evals N` (representing `ℰ_1, ..., ℰ_{N+1}`). -/
@[expose] def strainGradientDiscreteResidual (E₁ E₂ ε₁m ε₂m c₂ M₂ ν lam C dx : ℝ)
    (N : ℕ) (Evals : ℕ → ℝ) : ℝ :=
  dx * ∑ i ∈ Finset.Ico 1 N,
    ((1 / E₂) * stressResponse E₁ E₂ ε₁m ε₂m (Evals i) -
      M₂ * (ν / c₂) * ((Evals (i + 1) - Evals (i - 1)) / (2 * dx)) -
      (lam / c₂ ^ 2) * ((Evals (i + 1) - 2 * Evals i + Evals (i - 1)) / dx ^ 2) -
      M₂ ^ 2 * Evals i - C) ^ 2

/-- Definitional formula for `Papers.arxiv_2111_11648.strainGradientDiscreteResidual`. -/
theorem strainGradientDiscreteResidual_def (E₁ E₂ ε₁m ε₂m c₂ M₂ ν lam C dx : ℝ)
    (N : ℕ) (Evals : ℕ → ℝ) :
    strainGradientDiscreteResidual E₁ E₂ ε₁m ε₂m c₂ M₂ ν lam C dx N Evals =
      dx * ∑ i ∈ Finset.Ico 1 N,
        ((1 / E₂) * stressResponse E₁ E₂ ε₁m ε₂m (Evals i) -
          M₂ * (ν / c₂) * ((Evals (i + 1) - Evals (i - 1)) / (2 * dx)) -
          (lam / c₂ ^ 2) * ((Evals (i + 1) - 2 * Evals i + Evals (i - 1)) / dx ^ 2) -
          M₂ ^ 2 * Evals i - C) ^ 2 := rfl

/-- Dimensionless capillarity-to-viscosity ratio `ω = 2 * √λ / ν`. -/
@[expose] def strainGradientOmega (lam ν : ℝ) : ℝ := 2 * Real.sqrt lam / ν

/-- Definitional formula for `Papers.arxiv_2111_11648.strainGradientOmega`. -/
theorem strainGradientOmega_def (lam ν : ℝ) :
    strainGradientOmega lam ν = 2 * Real.sqrt lam / ν := rfl

/-- Pointwise residual vanishes at `x` iff `Eprof` satisfies the strain ODE at `x`. -/
theorem strainGradientResidual_eq_zero_iff (E₁ E₂ ε₁m ε₂m c₂ M₂ ν lam C : ℝ)
    (Eprof : ℝ → ℝ) (x : ℝ) :
    strainGradientResidual E₁ E₂ ε₁m ε₂m c₂ M₂ ν lam C Eprof x = 0 ↔
      IsStrainGradientStrainODE E₁ E₂ ε₁m ε₂m c₂ M₂ ν lam C Eprof x := by
  rw [strainGradientResidual_def, isStrainGradientStrainODE_def]
  constructor <;> intro h <;> linarith

/-- The continuous $L^2$ residual is always nonnegative. -/
theorem strainGradientTotalResidual_nonneg (E₁ E₂ ε₁m ε₂m c₂ M₂ ν lam C : ℝ)
    (Eprof : ℝ → ℝ) :
    0 ≤ strainGradientTotalResidual E₁ E₂ ε₁m ε₂m c₂ M₂ ν lam C Eprof := by
  rw [strainGradientTotalResidual_def]
  exact integral_nonneg fun x ↦ sq_nonneg _

/-- For an integrable `C^2` strain profile and `ε₁m < ε₂m`, the continuous $L^2$ residual
vanishes if and only if the strain ODE holds everywhere on `ℝ`. -/
theorem strainGradientTotalResidual_eq_zero_iff {E₁ E₂ ε₁m ε₂m c₂ M₂ ν lam C : ℝ}
    {Eprof : ℝ → ℝ} (hε : ε₁m < ε₂m) (hE : ContDiff ℝ 2 Eprof)
    (hint : Integrable
      (fun x ↦ (strainGradientResidual E₁ E₂ ε₁m ε₂m c₂ M₂ ν lam C Eprof x) ^ 2)) :
    strainGradientTotalResidual E₁ E₂ ε₁m ε₂m c₂ M₂ ν lam C Eprof = 0 ↔
      ∀ x, IsStrainGradientStrainODE E₁ E₂ ε₁m ε₂m c₂ M₂ ν lam C Eprof x := by
  have hcont0 : Continuous Eprof := hE.continuous
  have hcont1 : Continuous (deriv Eprof) := hE.continuous_deriv (by norm_num)
  have hcont2 : Continuous (deriv (deriv Eprof)) :=
    (hE.iterate_deriv' 0 2).continuous
  have hcont_r : Continuous (strainGradientResidual E₁ E₂ ε₁m ε₂m c₂ M₂ ν lam C Eprof) := by
    have hfun : strainGradientResidual E₁ E₂ ε₁m ε₂m c₂ M₂ ν lam C Eprof = fun x ↦
        (1 / E₂) * stressResponse E₁ E₂ ε₁m ε₂m (Eprof x) -
          M₂ * (ν / c₂) * deriv Eprof x -
          (lam / c₂ ^ 2) * deriv (deriv Eprof) x -
          M₂ ^ 2 * Eprof x - C :=
      funext (strainGradientResidual_def E₁ E₂ ε₁m ε₂m c₂ M₂ ν lam C Eprof)
    rw [hfun]
    have hσ : Continuous (fun x ↦ stressResponse E₁ E₂ ε₁m ε₂m (Eprof x)) :=
      (continuous_stressResponse hε).comp hcont0
    exact ((((hσ.const_mul (1 / E₂)).sub (hcont1.const_mul (M₂ * (ν / c₂)))).sub
      (hcont2.const_mul (lam / c₂ ^ 2))).sub (hcont0.const_mul (M₂ ^ 2))).sub continuous_const
  have hcont_sq :
      Continuous (fun x ↦ (strainGradientResidual E₁ E₂ ε₁m ε₂m c₂ M₂ ν lam C Eprof x) ^ 2) :=
    hcont_r.pow 2
  constructor
  · intro hzero x
    by_contra hnot
    have hr0 : strainGradientResidual E₁ E₂ ε₁m ε₂m c₂ M₂ ν lam C Eprof x ≠ 0 :=
      mt (strainGradientResidual_eq_zero_iff E₁ E₂ ε₁m ε₂m c₂ M₂ ν lam C Eprof x).mp hnot
    have hpos : 0 < strainGradientTotalResidual E₁ E₂ ε₁m ε₂m c₂ M₂ ν lam C Eprof := by
      rw [strainGradientTotalResidual_def]
      exact integral_pos_of_integrable_nonneg_ne_zero hcont_sq hint (fun y ↦ sq_nonneg _)
        (pow_ne_zero 2 hr0)
    linarith
  · intro hode
    rw [strainGradientTotalResidual_def]
    have h0 : (fun x ↦ (strainGradientResidual E₁ E₂ ε₁m ε₂m c₂ M₂ ν lam C Eprof x) ^ 2) =
        fun _ ↦ 0 := by
      funext x
      rw [(strainGradientResidual_eq_zero_iff E₁ E₂ ε₁m ε₂m c₂ M₂ ν lam C Eprof x).mpr (hode x)]
      ring
    rw [h0, integral_zero]

/-- The discrete finite-difference residual is nonnegative whenever the step size `dx ≥ 0`. -/
theorem strainGradientDiscreteResidual_nonneg {E₁ E₂ ε₁m ε₂m c₂ M₂ ν lam C dx : ℝ}
    (hdx : 0 ≤ dx) (N : ℕ) (Evals : ℕ → ℝ) :
    0 ≤ strainGradientDiscreteResidual E₁ E₂ ε₁m ε₂m c₂ M₂ ν lam C dx N Evals := by
  rw [strainGradientDiscreteResidual_def]
  exact mul_nonneg hdx (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

/-- For strictly positive step size `0 < dx`, the discrete residual vanishes if and only if the
centered finite-difference residual vanishes at every interior node `i ∈ Finset.Ico 1 N`. -/
theorem strainGradientDiscreteResidual_eq_zero_iff {E₁ E₂ ε₁m ε₂m c₂ M₂ ν lam C dx : ℝ}
    (hdx : 0 < dx) (N : ℕ) (Evals : ℕ → ℝ) :
    strainGradientDiscreteResidual E₁ E₂ ε₁m ε₂m c₂ M₂ ν lam C dx N Evals = 0 ↔
      ∀ i ∈ Finset.Ico 1 N,
        (1 / E₂) * stressResponse E₁ E₂ ε₁m ε₂m (Evals i) -
          M₂ * (ν / c₂) * ((Evals (i + 1) - Evals (i - 1)) / (2 * dx)) -
          (lam / c₂ ^ 2) * ((Evals (i + 1) - 2 * Evals i + Evals (i - 1)) / dx ^ 2) -
          M₂ ^ 2 * Evals i - C = 0 := by
  rw [strainGradientDiscreteResidual_def, mul_eq_zero, or_iff_right hdx.ne']
  exact Finset.sum_sq_eq_zero_iff (Finset.Ico 1 N) _

/-- Positivity of `ω = 2 * √λ / ν` for `0 < lam` and `0 < ν`. -/
theorem strainGradientOmega_pos {lam ν : ℝ} (hlam : 0 < lam) (hν : 0 < ν) :
    0 < strainGradientOmega lam ν := by
  rw [strainGradientOmega_def]
  exact div_pos (mul_pos two_pos (Real.sqrt_pos.mpr hlam)) hν

/-- Squared identity `(2 * √λ / ν) ^ 2 = 4 * λ / ν ^ 2` when `0 ≤ lam` and `ν ≠ 0`. -/
theorem strainGradientOmega_sq {lam ν : ℝ} (hlam : 0 ≤ lam) (hν : ν ≠ 0) :
    strainGradientOmega lam ν ^ 2 = 4 * lam / ν ^ 2 := by
  have hmul : strainGradientOmega lam ν * ν = 2 * Real.sqrt lam := by
    rw [strainGradientOmega_def]
    exact div_mul_cancel₀ _ hν
  have hsq : (strainGradientOmega lam ν * ν) ^ 2 = 4 * lam := by
    rw [hmul, mul_pow, Real.sq_sqrt hlam]
    ring
  calc
    strainGradientOmega lam ν ^ 2
        = (strainGradientOmega lam ν * ν) ^ 2 / ν ^ 2 := by field_simp [hν]
    _ = 4 * lam / ν ^ 2 := by rw [hsq]

end Papers.arxiv_2111_11648

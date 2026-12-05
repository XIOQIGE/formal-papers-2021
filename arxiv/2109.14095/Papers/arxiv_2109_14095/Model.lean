module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Cenk Demir, Shumon Koga, and Miroslav Krstic, "Neuron Growth Control by PDE Backstepping: Axon
Length Regulation by Tubulin Flux Actuation in Soma", arXiv:2109.14095 (v1, 2021-09-28),
https://arxiv.org/abs/2109.14095. Original paper copyright (c) 2021 the authors, licensed under
Creative Commons Attribution 4.0 International (CC BY 4.0)
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
README.md. -/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Data.Matrix.Mul
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Modeling of Axon Growth, Steady-State Profile, and Linearized Reference Error System

Formalization of Section 2 ("Modeling of Axon Growth") of Cenk Demir, Shumon Koga, and Miroslav
Krstic, *Neuron Growth Control by PDE Backstepping: Axon Length Regulation by Tubulin Flux
Actuation in Soma* (`arXiv:2109.14095v1`, `final_CDC_draft.tex`),
including the biological parameter benchmark from Table I.

## Main declarations

- **Parameters & Benchmarks**: `AxonParameters`, `AxonParameters.IsPhysical`, `tableOneParams`,
  `unitAxonParams`.
- **Steady State & Constants**: `AxonParameters.beta`, `AxonParameters.tildeA`,
  `AxonParameters.steadyDisc`, `AxonParameters.lambdaPlus`, `AxonParameters.lambdaMinus`,
  `AxonParameters.coeffKPlus`, `AxonParameters.coeffKMinus`, `AxonParameters.steadyStateConc`,
  `AxonParameters.steadyStateFlux`, `AxonParameters.steadyStateConc_char_eq`,
  `AxonParameters.steadyStateConc_at_lS`, `AxonParameters.steadyStateConcDeriv_at_lS`,
  `AxonParameters.steadyStateConcDeriv_zero`, `AxonParameters.steadyStateConc_ode`,
  `AxonParameters.cone_ode_linearization_at_zero`.
- **Spacetime Domain & Regularity**: `spacetimeDomain`, `IsClassicalAxonFieldOn`,
  `IsClassicalAxonFieldOn.hasDerivWithinAt_space`,
  `IsClassicalAxonFieldOn.hasDerivWithinAt_space_deriv`,
  `IsClassicalAxonFieldOn.hasDerivWithinAt_boundary_comp`,
  `IsClassicalAxonFieldOn.hasDerivWithinAt_left_edge`, `IsClassicalAxonFieldOn.of_global`.
- **Nonlinear & Linearized Systems and $H_1$-Norm**: `IsNonlinearAxonSol`,
  `isNonlinearAxonSol_steadyState`, `IsNonlinearAxonSol.refError_pde_and_bc`,
  `AxonParameters.matA`, `AxonParameters.vecB`, `AxonParameters.vecC`, `IsLinearizedErrorSol`,
  `IsLinearizedErrorSol.hasDerivWithinAt_l`, `h1ErrorNormSq`, `h1ErrorNormSq_nonneg`,
  `dotProduct_self_le_h1ErrorNormSq`, `exists_nontrivial_isLinearizedErrorSol`.

## Source correspondence

- Section 2.1 (``--``, lines 163--194): `AxonParameters`, `IsPhysical`,
  `spacetimeDomain`, `IsClassicalAxonFieldOn`, `IsNonlinearAxonSol`.
- Section 2.2 (``, lines 195--214): `steadyDisc`, `lambdaPlus`, `lambdaMinus`,
  `coeffKPlus`, `coeffKMinus`, `steadyStateConc`, `steadyStateFlux`, `steadyStateConc_char_eq`,
  `steadyStateConc_at_lS`, `steadyStateConcDeriv_at_lS`, `steadyStateConcDeriv_zero`,
  `steadyStateConc_ode`, `isNonlinearAxonSol_steadyState`.
- Section 2.3 (``, ``--``, lines 215--318):
  `IsNonlinearAxonSol.refError_pde_and_bc`, `beta`, `tildeA`, `cone_ode_linearization_at_zero`,
  `matA`, `vecB`, `vecC`, `IsLinearizedErrorSol`, `IsLinearizedErrorSol.hasDerivWithinAt_l`.
- Section 4 & Table I (``, lines 518--520, 772--788): `h1ErrorNormSq`,
  `tableOneParams`, `tableOneParams_isPhysical`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2109_14095

open MeasureTheory Set
open Function (uncurry)
open ContinuousLinearMap (fst snd)
open scoped Matrix

/-! ### Biological Parameters and Concrete Benchmarks -/

/-- Physical and set-point parameters governing the tubulin-driven axonal growth PDE--ODE model
and its desired steady-state length. -/
@[ext]
structure AxonParameters where
  /-- Diffusivity constant $D$ of free tubulin dimers along the axon. -/
  D : ℝ
  /-- Active transport velocity constant $a$ of tubulin proteins. -/
  a : ℝ
  /-- Constant tubulin degradation rate $g$. -/
  g : ℝ
  /-- Growth ratio $l_{\mathrm{c}}$ of the growth cone. -/
  lC : ℝ
  /-- Lumped growth parameter $r_{\mathrm{g}}$ in the axon elongation ODE. -/
  rG : ℝ
  /-- Reaction rate $\tilde{r}_{\mathrm{g}}$ for microtubule assembly. -/
  rTildeG : ℝ
  /-- Equilibrium tubulin concentration $c_\infty$ in the growth cone. -/
  cInf : ℝ
  /-- Desired steady-state axon length $l_{\mathrm{s}}$. -/
  lS : ℝ

namespace AxonParameters

/-- Positivity condition for physical axon parameters ($D, g, l_{\mathrm{c}}, r_{\mathrm{g}},
\tilde{r}_{\mathrm{g}}, c_\infty, l_{\mathrm{s}} > 0$). -/
def IsPhysical (p : AxonParameters) : Prop :=
  0 < p.D ∧ 0 < p.g ∧ 0 < p.lC ∧ 0 < p.rG ∧ 0 < p.rTildeG ∧ 0 < p.cInf ∧ 0 < p.lS

/-- Definitional unfolding of `AxonParameters.IsPhysical`. -/
theorem isPhysical_def (p : AxonParameters) : p.IsPhysical =
    (0 < p.D ∧ 0 < p.g ∧ 0 < p.lC ∧ 0 < p.rG ∧ 0 < p.rTildeG ∧ 0 < p.cInf ∧ 0 < p.lS) := rfl

/-- Equivalence characterization of `AxonParameters.IsPhysical`. -/
@[simp, grind =]
theorem isPhysical_iff (p : AxonParameters) : p.IsPhysical ↔
    0 < p.D ∧ 0 < p.g ∧ 0 < p.lC ∧ 0 < p.rG ∧ 0 < p.rTildeG ∧ 0 < p.cInf ∧ 0 < p.lS := Iff.rfl

end AxonParameters

/-- Biological parameters from Table I (``). -/
def tableOneParams : AxonParameters where
  D := 1e-5; a := 1e-8; g := 5e-7; lC := 4e-6
  rG := 1.783e-5; rTildeG := 0.053; cInf := 0.0119; lS := 12e-6

/-- Definitional unfolding of `tableOneParams`. -/
theorem tableOneParams_def :
    tableOneParams = ⟨1e-5, 1e-8, 5e-7, 4e-6, 1.783e-5, 0.053, 0.0119, 12e-6⟩ := rfl

/-- Positivity of all physical parameters in `tableOneParams`. -/
theorem tableOneParams_isPhysical : tableOneParams.IsPhysical := by
  rw [AxonParameters.isPhysical_iff]; dsimp [tableOneParams]; norm_num

/-- Normalized unit parameter tuple (`D = 1, a = 2, g = 1, lC = 1, rG = 1, rTildeG = 1,
cInf = 1, lS = 2`) for concrete sanity checks and open-loop solution witnesses. -/
def unitAxonParams : AxonParameters where
  D := 1; a := 2; g := 1; lC := 1; rG := 1; rTildeG := 1; cInf := 1; lS := 2

/-- Definitional unfolding of `unitAxonParams`. -/
theorem unitAxonParams_def : unitAxonParams = ⟨1, 2, 1, 1, 1, 1, 1, 2⟩ := rfl

/-- Positivity of all physical parameters in `unitAxonParams`. -/
theorem unitAxonParams_isPhysical : unitAxonParams.IsPhysical := by
  rw [AxonParameters.isPhysical_iff]; dsimp [unitAxonParams]; norm_num

/-! ### Derived Constants and Steady-State Solution -/

namespace AxonParameters

/-- Ratio $\beta := D / l_{\mathrm{c}}$ appearing in the cone ODE input matrix. -/
noncomputable def beta (p : AxonParameters) : ℝ := p.D / p.lC

/-- Definitional unfolding of `AxonParameters.beta`. -/
theorem beta_def (p : AxonParameters) : p.beta = p.D / p.lC := rfl

@[simp] theorem beta_mul_lC (p : AxonParameters) (hlC : p.lC ≠ 0) : p.beta * p.lC = p.D := by
  rw [beta_def, div_mul_cancel₀ _ hlC]

@[simp] theorem lC_mul_beta (p : AxonParameters) (hlC : p.lC ≠ 0) : p.lC * p.beta = p.D := by
  rw [mul_comm, beta_mul_lC p hlC]

/-- Positivity of `p.beta` when `0 < p.D` and `0 < p.lC`. -/
theorem beta_pos (p : AxonParameters) (hD : 0 < p.D) (hlC : 0 < p.lC) : 0 < p.beta :=
  div_pos hD hlC

/-- Linearized cone state entry $\tilde{a} := (a - r_{\mathrm{g}} c_\infty) / l_{\mathrm{c}} -
g - \tilde{r}_{\mathrm{g}}$. -/
noncomputable def tildeA (p : AxonParameters) : ℝ :=
  (p.a - p.rG * p.cInf) / p.lC - p.g - p.rTildeG

/-- Definitional unfolding of `AxonParameters.tildeA`. -/
theorem tildeA_def (p : AxonParameters) :
    p.tildeA = (p.a - p.rG * p.cInf) / p.lC - p.g - p.rTildeG := rfl

@[simp] theorem tildeA_unitAxonParams : unitAxonParams.tildeA = -1 := by
  rw [tildeA_def]; norm_num [unitAxonParams]

@[simp] theorem beta_unitAxonParams : unitAxonParams.beta = 1 := by
  rw [beta_def]; norm_num [unitAxonParams]

/-- Square root discriminant $\sqrt{a^2 + 4 D g}$ of the steady-state characteristic polynomial. -/
noncomputable def steadyDisc (p : AxonParameters) : ℝ := Real.sqrt (p.a ^ 2 + 4 * p.D * p.g)

/-- Definitional unfolding of `AxonParameters.steadyDisc`. -/
theorem steadyDisc_def (p : AxonParameters) :
    p.steadyDisc = Real.sqrt (p.a ^ 2 + 4 * p.D * p.g) := rfl

@[simp] theorem steadyDisc_sq (p : AxonParameters) (hD : 0 ≤ p.D) (hg : 0 ≤ p.g) :
    p.steadyDisc ^ 2 = p.a ^ 2 + 4 * p.D * p.g := by
  rw [steadyDisc_def, Real.sq_sqrt]; nlinarith [sq_nonneg p.a]

/-- Strict positivity of `p.steadyDisc` when `0 < p.D` and `0 < p.g`. -/
theorem steadyDisc_pos (p : AxonParameters) (hD : 0 < p.D) (hg : 0 < p.g) : 0 < p.steadyDisc := by
  rw [steadyDisc_def]; exact Real.sqrt_pos.2 (by nlinarith [sq_nonneg p.a])

/-- Positive characteristic root $\lambda_+ := (a + \sqrt{a^2 + 4 D g}) / (2 D)$. -/
noncomputable def lambdaPlus (p : AxonParameters) : ℝ := (p.a + p.steadyDisc) / (2 * p.D)

/-- Definitional unfolding of `AxonParameters.lambdaPlus`. -/
theorem lambdaPlus_def (p : AxonParameters) :
    p.lambdaPlus = (p.a + p.steadyDisc) / (2 * p.D) := rfl

/-- Negative characteristic root $\lambda_- := (a - \sqrt{a^2 + 4 D g}) / (2 D)$. -/
noncomputable def lambdaMinus (p : AxonParameters) : ℝ := (p.a - p.steadyDisc) / (2 * p.D)

/-- Definitional unfolding of `AxonParameters.lambdaMinus`. -/
theorem lambdaMinus_def (p : AxonParameters) :
    p.lambdaMinus = (p.a - p.steadyDisc) / (2 * p.D) := rfl

@[simp] theorem lambdaPlus_add_lambdaMinus (p : AxonParameters) (hD : p.D ≠ 0) :
    p.lambdaPlus + p.lambdaMinus = p.a / p.D := by
  rw [lambdaPlus_def, lambdaMinus_def]; field_simp; ring

@[simp] theorem lambdaPlus_sub_lambdaMinus (p : AxonParameters) (hD : p.D ≠ 0) :
    p.lambdaPlus - p.lambdaMinus = p.steadyDisc / p.D := by
  rw [lambdaPlus_def, lambdaMinus_def]; field_simp; ring

/-- Characteristic equation $D \lambda_\pm^2 - a \lambda_\pm - g = 0$ satisfied by both roots. -/
theorem steadyStateConc_char_eq (p : AxonParameters) (hD : 0 < p.D) (hg : 0 < p.g) :
    (p.D * p.lambdaPlus ^ 2 - p.a * p.lambdaPlus - p.g = 0) ∧
      (p.D * p.lambdaMinus ^ 2 - p.a * p.lambdaMinus - p.g = 0) := by
  have hDne : p.D ≠ 0 := hD.ne'
  have hsq : p.steadyDisc ^ 2 = p.a ^ 2 + 4 * p.D * p.g := p.steadyDisc_sq hD.le hg.le
  constructor
  · rw [lambdaPlus_def]; field_simp; linear_combination hsq
  · rw [lambdaMinus_def]; field_simp; linear_combination hsq

/-- Steady-state coefficient $K_+ := \frac{1}{2} + \frac{a - 2 g l_{\mathrm{c}}}
{2 \sqrt{a^2 + 4 D g}}$. -/
noncomputable def coeffKPlus (p : AxonParameters) : ℝ :=
  1 / 2 + (p.a - 2 * p.g * p.lC) / (2 * p.steadyDisc)

/-- Definitional unfolding of `AxonParameters.coeffKPlus`. -/
theorem coeffKPlus_def (p : AxonParameters) :
    p.coeffKPlus = 1 / 2 + (p.a - 2 * p.g * p.lC) / (2 * p.steadyDisc) := rfl

/-- Steady-state coefficient $K_- := \frac{1}{2} - \frac{a - 2 g l_{\mathrm{c}}}
{2 \sqrt{a^2 + 4 D g}}$. -/
noncomputable def coeffKMinus (p : AxonParameters) : ℝ :=
  1 / 2 - (p.a - 2 * p.g * p.lC) / (2 * p.steadyDisc)

/-- Definitional unfolding of `AxonParameters.coeffKMinus`. -/
theorem coeffKMinus_def (p : AxonParameters) :
    p.coeffKMinus = 1 / 2 - (p.a - 2 * p.g * p.lC) / (2 * p.steadyDisc) := rfl

@[simp] theorem coeffKPlus_add_coeffKMinus (p : AxonParameters) :
    p.coeffKPlus + p.coeffKMinus = 1 := by rw [coeffKPlus_def, coeffKMinus_def]; ring

/-- Steady-state tubulin concentration profile
$c_{\mathrm{eq}}(x) = c_\infty (K_+ e^{\lambda_+ (x - l_{\mathrm{s}})} +
K_- e^{\lambda_- (x - l_{\mathrm{s}})})$. -/
noncomputable def steadyStateConc (p : AxonParameters) (x : ℝ) : ℝ :=
  p.cInf * (p.coeffKPlus * Real.exp (p.lambdaPlus * (x - p.lS)) +
    p.coeffKMinus * Real.exp (p.lambdaMinus * (x - p.lS)))

/-- Definitional unfolding of `AxonParameters.steadyStateConc`. -/
theorem steadyStateConc_def (p : AxonParameters) (x : ℝ) : p.steadyStateConc x =
    p.cInf * (p.coeffKPlus * Real.exp (p.lambdaPlus * (x - p.lS)) +
      p.coeffKMinus * Real.exp (p.lambdaMinus * (x - p.lS))) := rfl

@[simp] theorem steadyStateConc_at_lS (p : AxonParameters) :
    p.steadyStateConc p.lS = p.cInf := by
  rw [steadyStateConc_def, sub_self, mul_zero, mul_zero, Real.exp_zero, mul_one, mul_one,
    p.coeffKPlus_add_coeffKMinus, mul_one]

/-- Steady-state soma tubulin concentration flux
$q_{\mathrm{s}}^* = -c_\infty (K_+ \lambda_+ e^{-\lambda_+ l_{\mathrm{s}}} +
K_- \lambda_- e^{-\lambda_- l_{\mathrm{s}}})$. -/
noncomputable def steadyStateFlux (p : AxonParameters) : ℝ :=
  -p.cInf * (p.coeffKPlus * p.lambdaPlus * Real.exp (-p.lambdaPlus * p.lS) +
    p.coeffKMinus * p.lambdaMinus * Real.exp (-p.lambdaMinus * p.lS))

/-- Definitional unfolding of `AxonParameters.steadyStateFlux`. -/
theorem steadyStateFlux_def (p : AxonParameters) : p.steadyStateFlux =
    -p.cInf * (p.coeffKPlus * p.lambdaPlus * Real.exp (-p.lambdaPlus * p.lS) +
      p.coeffKMinus * p.lambdaMinus * Real.exp (-p.lambdaMinus * p.lS)) := rfl

/-- Spatial derivative $c_{\mathrm{eq}}'(x)$ of the steady-state tubulin concentration profile. -/
noncomputable def steadyStateConcDeriv (p : AxonParameters) (x : ℝ) : ℝ :=
  p.cInf * (p.coeffKPlus * p.lambdaPlus * Real.exp (p.lambdaPlus * (x - p.lS)) +
    p.coeffKMinus * p.lambdaMinus * Real.exp (p.lambdaMinus * (x - p.lS)))

/-- Definitional unfolding of `AxonParameters.steadyStateConcDeriv`. -/
theorem steadyStateConcDeriv_def (p : AxonParameters) (x : ℝ) : p.steadyStateConcDeriv x =
    p.cInf * (p.coeffKPlus * p.lambdaPlus * Real.exp (p.lambdaPlus * (x - p.lS)) +
      p.coeffKMinus * p.lambdaMinus * Real.exp (p.lambdaMinus * (x - p.lS))) := rfl

/-- Second spatial derivative $c_{\mathrm{eq}}''(x)$ of the steady-state concentration. -/
noncomputable def steadyStateConcSecondDeriv (p : AxonParameters) (x : ℝ) : ℝ :=
  p.cInf * (p.coeffKPlus * p.lambdaPlus ^ 2 * Real.exp (p.lambdaPlus * (x - p.lS)) +
    p.coeffKMinus * p.lambdaMinus ^ 2 * Real.exp (p.lambdaMinus * (x - p.lS)))

/-- Definitional unfolding of `AxonParameters.steadyStateConcSecondDeriv`. -/
theorem steadyStateConcSecondDeriv_def (p : AxonParameters) (x : ℝ) :
    p.steadyStateConcSecondDeriv x = p.cInf *
      (p.coeffKPlus * p.lambdaPlus ^ 2 * Real.exp (p.lambdaPlus * (x - p.lS)) +
        p.coeffKMinus * p.lambdaMinus ^ 2 * Real.exp (p.lambdaMinus * (x - p.lS))) := rfl

private theorem hasDerivAt_exp_affine (lam s x : ℝ) :
    HasDerivAt (fun y ↦ Real.exp (lam * (y - s))) (lam * Real.exp (lam * (x - s))) x := by
  have hlin : HasDerivAt (fun y ↦ lam * (y - s)) lam x := by
    simpa [mul_one] using ((hasDerivAt_id x).sub_const s).const_mul lam
  simpa [mul_comm] using hlin.exp

/-- `p.steadyStateConc` is globally differentiable with derivative `p.steadyStateConcDeriv`. -/
theorem hasDerivAt_steadyStateConc (p : AxonParameters) (x : ℝ) :
    HasDerivAt p.steadyStateConc (p.steadyStateConcDeriv x) x := by
  have h1 := ((hasDerivAt_exp_affine p.lambdaPlus p.lS x).const_mul p.coeffKPlus).add
    ((hasDerivAt_exp_affine p.lambdaMinus p.lS x).const_mul p.coeffKMinus)
  refine (h1.const_mul p.cInf).congr_deriv ?_
  rw [steadyStateConcDeriv_def]; ring

/-- `p.steadyStateConcDeriv` is globally differentiable with derivative
`p.steadyStateConcSecondDeriv`. -/
theorem hasDerivAt_steadyStateConcDeriv (p : AxonParameters) (x : ℝ) :
    HasDerivAt p.steadyStateConcDeriv (p.steadyStateConcSecondDeriv x) x := by
  have h1 := ((hasDerivAt_exp_affine p.lambdaPlus p.lS x).const_mul
    (p.coeffKPlus * p.lambdaPlus)).add
    ((hasDerivAt_exp_affine p.lambdaMinus p.lS x).const_mul (p.coeffKMinus * p.lambdaMinus))
  refine (h1.const_mul p.cInf).congr_deriv ?_
  rw [steadyStateConcSecondDeriv_def]; ring

/-- Boundary slope identity $D c_{\mathrm{eq}}'(l_{\mathrm{s}}) = (a - g l_{\mathrm{c}})
c_\infty$ at the steady-state cone boundary. -/
theorem steadyStateConcDeriv_at_lS (p : AxonParameters) (hD : 0 < p.D) (hg : 0 < p.g) :
    p.D * p.steadyStateConcDeriv p.lS = (p.a - p.g * p.lC) * p.cInf := by
  have hdisc : p.steadyDisc ≠ 0 := (p.steadyDisc_pos hD hg).ne'
  have hDne : p.D ≠ 0 := hD.ne'
  rw [steadyStateConcDeriv_def, sub_self, mul_zero, mul_zero, Real.exp_zero, mul_one, mul_one,
    coeffKPlus_def, coeffKMinus_def, lambdaPlus_def, lambdaMinus_def]
  field_simp; ring

@[simp] theorem steadyStateConcDeriv_zero (p : AxonParameters) :
    p.steadyStateConcDeriv 0 = -p.steadyStateFlux := by
  rw [steadyStateConcDeriv_def, steadyStateFlux_def]
  simp only [zero_sub, mul_neg, neg_mul]; ring

/-- Steady-state concentration ODE $D c_{\mathrm{eq}}''(x) - a c_{\mathrm{eq}}'(x) -
g c_{\mathrm{eq}}(x) = 0$. -/
theorem steadyStateConc_ode (p : AxonParameters) (hD : 0 < p.D) (hg : 0 < p.g) (x : ℝ) :
    p.D * p.steadyStateConcSecondDeriv x - p.a * p.steadyStateConcDeriv x -
      p.g * p.steadyStateConc x = 0 := by
  obtain ⟨hp, hm⟩ := p.steadyStateConc_char_eq hD hg
  rw [steadyStateConcSecondDeriv_def, steadyStateConcDeriv_def, steadyStateConc_def]
  linear_combination p.cInf * p.coeffKPlus * Real.exp (p.lambdaPlus * (x - p.lS)) * hp +
    p.cInf * p.coeffKMinus * Real.exp (p.lambdaMinus * (x - p.lS)) * hm

end AxonParameters

/-! ### Moving-Boundary Spacetime Domain and Classical Regularity -/

/-- Closed moving-boundary spacetime domain
$\Omega_l := \{ (x, t) \in \mathbb{R}^2 \mid t \ge 0,\; 0 \le x \le l(t) \}$. -/
def spacetimeDomain (l : ℝ → ℝ) : Set (ℝ × ℝ) := {q | 0 ≤ q.2 ∧ 0 ≤ q.1 ∧ q.1 ≤ l q.2}

/-- Definitional unfolding of `spacetimeDomain`. -/
theorem spacetimeDomain_def (l : ℝ → ℝ) :
    spacetimeDomain l = {q | 0 ≤ q.2 ∧ 0 ≤ q.1 ∧ q.1 ≤ l q.2} := rfl

/-- Membership characterization for `(x, t)` in `spacetimeDomain l`. -/
theorem spacetimeDomain_iff (l : ℝ → ℝ) (x t : ℝ) :
    (x, t) ∈ spacetimeDomain l ↔ 0 ≤ t ∧ 0 ≤ x ∧ x ≤ l t := Iff.rfl

@[simp, grind =]
theorem mem_spacetimeDomain_iff (l : ℝ → ℝ) (q : ℝ × ℝ) :
    q ∈ spacetimeDomain l ↔ 0 ≤ q.2 ∧ 0 ≤ q.1 ∧ q.1 ≤ l q.2 := Iff.rfl

/-- Classical $C^{2,1}$ regularity predicate on `spacetimeDomain l`: `u`, `ux`, `ut`, `uxx`,
and `uxt` are continuous on `spacetimeDomain l`, `uncurry u` is Fréchet differentiable within
`spacetimeDomain l` with partial derivatives `(ux, ut)`, and `uncurry ux` is Fréchet
differentiable within `spacetimeDomain l` with partial derivatives `(uxx, uxt)`. -/
def IsClassicalAxonFieldOn (l : ℝ → ℝ) (u ux ut uxx uxt : ℝ → ℝ → ℝ) : Prop :=
  ContinuousOn (uncurry u) (spacetimeDomain l) ∧ ContinuousOn (uncurry ux) (spacetimeDomain l) ∧
  ContinuousOn (uncurry ut) (spacetimeDomain l) ∧ ContinuousOn (uncurry uxx) (spacetimeDomain l) ∧
  ContinuousOn (uncurry uxt) (spacetimeDomain l) ∧
  (∀ q ∈ spacetimeDomain l, HasFDerivWithinAt (uncurry u)
    (ux q.1 q.2 • fst ℝ ℝ ℝ + ut q.1 q.2 • snd ℝ ℝ ℝ) (spacetimeDomain l) q) ∧
  (∀ q ∈ spacetimeDomain l, HasFDerivWithinAt (uncurry ux)
    (uxx q.1 q.2 • fst ℝ ℝ ℝ + uxt q.1 q.2 • snd ℝ ℝ ℝ) (spacetimeDomain l) q)

/-- Definitional unfolding of `IsClassicalAxonFieldOn`. -/
theorem isClassicalAxonFieldOn_def (l : ℝ → ℝ) (u ux ut uxx uxt : ℝ → ℝ → ℝ) :
    IsClassicalAxonFieldOn l u ux ut uxx uxt =
      (ContinuousOn (uncurry u) (spacetimeDomain l) ∧
      ContinuousOn (uncurry ux) (spacetimeDomain l) ∧
      ContinuousOn (uncurry ut) (spacetimeDomain l) ∧
      ContinuousOn (uncurry uxx) (spacetimeDomain l) ∧
      ContinuousOn (uncurry uxt) (spacetimeDomain l) ∧
      (∀ q ∈ spacetimeDomain l, HasFDerivWithinAt (uncurry u)
        (ux q.1 q.2 • fst ℝ ℝ ℝ + ut q.1 q.2 • snd ℝ ℝ ℝ) (spacetimeDomain l) q) ∧
      (∀ q ∈ spacetimeDomain l, HasFDerivWithinAt (uncurry ux)
        (uxx q.1 q.2 • fst ℝ ℝ ℝ + uxt q.1 q.2 • snd ℝ ℝ ℝ) (spacetimeDomain l) q)) := rfl

/-- Equivalence characterization of `IsClassicalAxonFieldOn`. -/
theorem isClassicalAxonFieldOn_iff (l : ℝ → ℝ) (u ux ut uxx uxt : ℝ → ℝ → ℝ) :
    IsClassicalAxonFieldOn l u ux ut uxx uxt ↔
      ContinuousOn (uncurry u) (spacetimeDomain l) ∧
      ContinuousOn (uncurry ux) (spacetimeDomain l) ∧
      ContinuousOn (uncurry ut) (spacetimeDomain l) ∧
      ContinuousOn (uncurry uxx) (spacetimeDomain l) ∧
      ContinuousOn (uncurry uxt) (spacetimeDomain l) ∧
      (∀ q ∈ spacetimeDomain l, HasFDerivWithinAt (uncurry u)
        (ux q.1 q.2 • fst ℝ ℝ ℝ + ut q.1 q.2 • snd ℝ ℝ ℝ) (spacetimeDomain l) q) ∧
      (∀ q ∈ spacetimeDomain l, HasFDerivWithinAt (uncurry ux)
        (uxx q.1 q.2 • fst ℝ ℝ ℝ + uxt q.1 q.2 • snd ℝ ℝ ℝ) (spacetimeDomain l) q) := Iff.rfl

namespace IsClassicalAxonFieldOn

/-- Continuity of `uncurry u` on `spacetimeDomain l`. -/
theorem continuousOn_u {l : ℝ → ℝ} {u ux ut uxx uxt : ℝ → ℝ → ℝ}
    (h : IsClassicalAxonFieldOn l u ux ut uxx uxt) :
    ContinuousOn (uncurry u) (spacetimeDomain l) := h.1
/-- Continuity of `uncurry ux` on `spacetimeDomain l`. -/
theorem continuousOn_ux {l : ℝ → ℝ} {u ux ut uxx uxt : ℝ → ℝ → ℝ}
    (h : IsClassicalAxonFieldOn l u ux ut uxx uxt) :
    ContinuousOn (uncurry ux) (spacetimeDomain l) := h.2.1
/-- Continuity of `uncurry ut` on `spacetimeDomain l`. -/
theorem continuousOn_ut {l : ℝ → ℝ} {u ux ut uxx uxt : ℝ → ℝ → ℝ}
    (h : IsClassicalAxonFieldOn l u ux ut uxx uxt) :
    ContinuousOn (uncurry ut) (spacetimeDomain l) := h.2.2.1
/-- Continuity of `uncurry uxx` on `spacetimeDomain l`. -/
theorem continuousOn_uxx {l : ℝ → ℝ} {u ux ut uxx uxt : ℝ → ℝ → ℝ}
    (h : IsClassicalAxonFieldOn l u ux ut uxx uxt) :
    ContinuousOn (uncurry uxx) (spacetimeDomain l) := h.2.2.2.1
/-- Continuity of `uncurry uxt` on `spacetimeDomain l`. -/
theorem continuousOn_uxt {l : ℝ → ℝ} {u ux ut uxx uxt : ℝ → ℝ → ℝ}
    (h : IsClassicalAxonFieldOn l u ux ut uxx uxt) :
    ContinuousOn (uncurry uxt) (spacetimeDomain l) := h.2.2.2.2.1

/-- Fréchet derivative of `uncurry u` within `spacetimeDomain l`. -/
theorem hasFDerivWithinAt_u {l : ℝ → ℝ} {u ux ut uxx uxt : ℝ → ℝ → ℝ}
    (h : IsClassicalAxonFieldOn l u ux ut uxx uxt) {q : ℝ × ℝ} (hq : q ∈ spacetimeDomain l) :
    HasFDerivWithinAt (uncurry u) (ux q.1 q.2 • fst ℝ ℝ ℝ + ut q.1 q.2 • snd ℝ ℝ ℝ)
      (spacetimeDomain l) q := h.2.2.2.2.2.1 q hq

/-- Fréchet derivative of `uncurry ux` within `spacetimeDomain l`. -/
theorem hasFDerivWithinAt_ux {l : ℝ → ℝ} {u ux ut uxx uxt : ℝ → ℝ → ℝ}
    (h : IsClassicalAxonFieldOn l u ux ut uxx uxt) {q : ℝ × ℝ} (hq : q ∈ spacetimeDomain l) :
    HasFDerivWithinAt (uncurry ux) (uxx q.1 q.2 • fst ℝ ℝ ℝ + uxt q.1 q.2 • snd ℝ ℝ ℝ)
      (spacetimeDomain l) q := h.2.2.2.2.2.2 q hq

private theorem hasDerivWithinAt_space_aux {l : ℝ → ℝ} {f fx ft : ℝ → ℝ → ℝ}
    (hf : ∀ q ∈ spacetimeDomain l, HasFDerivWithinAt (uncurry f)
      (fx q.1 q.2 • fst ℝ ℝ ℝ + ft q.1 q.2 • snd ℝ ℝ ℝ) (spacetimeDomain l) q)
    {x t : ℝ} (ht : 0 ≤ t) (hx : x ∈ Set.Icc 0 (l t)) :
    HasDerivWithinAt (fun y ↦ f y t) (fx x t) (Set.Icc 0 (l t)) x := by
  have hmaps : Set.MapsTo (fun y ↦ (y, t)) (Set.Icc 0 (l t)) (spacetimeDomain l) :=
    fun y hy ↦ ⟨ht, hy.1, hy.2⟩
  have hγ : HasDerivWithinAt (fun y ↦ (y, t)) ((1 : ℝ), (0 : ℝ)) (Set.Icc 0 (l t)) x :=
    (hasDerivWithinAt_id x _).prodMk (hasDerivWithinAt_const x _ t)
  refine ((hf (x, t) ⟨ht, hx.1, hx.2⟩).comp_hasDerivWithinAt x hγ hmaps).congr_deriv ?_
  simp [smul_eq_mul]

/-- Spatial slice differentiability of `u(·, t)` on `[0, l(t)]` with derivative `ux(x, t)`. -/
theorem hasDerivWithinAt_space {l : ℝ → ℝ} {u ux ut uxx uxt : ℝ → ℝ → ℝ}
    (h : IsClassicalAxonFieldOn l u ux ut uxx uxt) {x t : ℝ} (ht : 0 ≤ t)
    (hx : x ∈ Set.Icc 0 (l t)) : HasDerivWithinAt (fun y ↦ u y t) (ux x t) (Set.Icc 0 (l t)) x :=
  hasDerivWithinAt_space_aux (fun _ hq ↦ h.hasFDerivWithinAt_u hq) ht hx

/-- Spatial slice differentiability of `ux(·, t)` on `[0, l(t)]` with derivative `uxx(x, t)`. -/
theorem hasDerivWithinAt_space_deriv {l : ℝ → ℝ} {u ux ut uxx uxt : ℝ → ℝ → ℝ}
    (h : IsClassicalAxonFieldOn l u ux ut uxx uxt) {x t : ℝ} (ht : 0 ≤ t)
    (hx : x ∈ Set.Icc 0 (l t)) :
    HasDerivWithinAt (fun y ↦ ux y t) (uxx x t) (Set.Icc 0 (l t)) x :=
  hasDerivWithinAt_space_aux (fun _ hq ↦ h.hasFDerivWithinAt_ux hq) ht hx

/-- Total time derivative of `τ ↦ u(l(τ), τ)` along `x = l(τ)` on `[0, ∞)` when `0 ≤ l(τ)`
near `t` in `[0, ∞)`. -/
theorem hasDerivWithinAt_boundary_comp {l : ℝ → ℝ} {u ux ut uxx uxt : ℝ → ℝ → ℝ}
    (h : IsClassicalAxonFieldOn l u ux ut uxx uxt) {t l' : ℝ} (ht : 0 ≤ t)
    (hl_nonneg : ∀ᶠ τ in nhdsWithin t (Set.Ici 0), 0 ≤ l τ)
    (hl : HasDerivWithinAt l l' (Set.Ici 0) t) :
    HasDerivWithinAt (fun τ ↦ u (l τ) τ) (ut (l t) t + l' * ux (l t) t) (Set.Ici 0) t := by
  let s : Set ℝ := Set.Ici (0 : ℝ) ∩ {τ | 0 ≤ l τ}
  have hs_mem : s ∈ nhdsWithin t (Set.Ici 0) := Filter.inter_mem self_mem_nhdsWithin hl_nonneg
  have hlt : 0 ≤ l t := (mem_of_mem_nhdsWithin ht hs_mem).2
  have hmaps : Set.MapsTo (fun τ ↦ (l τ, τ)) s (spacetimeDomain l) :=
    fun τ hτ ↦ ⟨hτ.1, hτ.2, le_rfl⟩
  have hγ : HasDerivWithinAt (fun τ ↦ (l τ, τ)) (l', (1 : ℝ)) s t :=
    (hl.mono Set.inter_subset_left).prodMk (hasDerivWithinAt_id t s)
  have hcomp := (h.hasFDerivWithinAt_u ⟨ht, hlt, le_rfl⟩).comp_hasDerivWithinAt t hγ hmaps
  refine (hcomp.mono_of_mem_nhdsWithin hs_mem).congr_deriv ?_
  simp only [add_apply, smul_apply, ContinuousLinearMap.coe_fst',
    ContinuousLinearMap.coe_snd', smul_eq_mul]
  ring

/-- Total time derivative of `τ ↦ u(l(τ), τ)` along `x = l(τ)` on `[0, ∞)` assuming `0 < l(t)`. -/
theorem hasDerivWithinAt_boundary_comp_of_pos {l : ℝ → ℝ} {u ux ut uxx uxt : ℝ → ℝ → ℝ}
    (h : IsClassicalAxonFieldOn l u ux ut uxx uxt) {t l' : ℝ} (ht : 0 ≤ t) (hl_pos : 0 < l t)
    (hl : HasDerivWithinAt l l' (Set.Ici 0) t) :
    HasDerivWithinAt (fun τ ↦ u (l τ) τ) (ut (l t) t + l' * ux (l t) t) (Set.Ici 0) t :=
  h.hasDerivWithinAt_boundary_comp ht
    ((hl.continuousWithinAt.eventually (Ioi_mem_nhds hl_pos)).mono fun _ hτ ↦ hτ.le) hl

/-- Left-edge time derivative of `τ ↦ u(0, τ)` on `[0, ∞)` when `0 ≤ l(τ)` near `t` in
`[0, ∞)`. -/
theorem hasDerivWithinAt_left_edge {l : ℝ → ℝ} {u ux ut uxx uxt : ℝ → ℝ → ℝ}
    (h : IsClassicalAxonFieldOn l u ux ut uxx uxt) {t : ℝ} (ht : 0 ≤ t)
    (hl_near : ∀ᶠ τ in nhdsWithin t (Set.Ici 0), 0 ≤ l τ) :
    HasDerivWithinAt (fun τ ↦ u 0 τ) (ut 0 t) (Set.Ici 0) t := by
  let s : Set ℝ := Set.Ici (0 : ℝ) ∩ {τ | 0 ≤ l τ}
  have hs_mem : s ∈ nhdsWithin t (Set.Ici 0) := Filter.inter_mem self_mem_nhdsWithin hl_near
  have hlt : 0 ≤ l t := (mem_of_mem_nhdsWithin ht hs_mem).2
  have hmaps : Set.MapsTo (fun τ ↦ ((0 : ℝ), τ)) s (spacetimeDomain l) :=
    fun τ hτ ↦ ⟨hτ.1, le_rfl, hτ.2⟩
  have hγ : HasDerivWithinAt (fun τ ↦ ((0 : ℝ), τ)) ((0 : ℝ), (1 : ℝ)) s t :=
    (hasDerivWithinAt_const t s (0 : ℝ)).prodMk (hasDerivWithinAt_id t s)
  have hcomp := (h.hasFDerivWithinAt_u ⟨ht, le_rfl, hlt⟩).comp_hasDerivWithinAt t hγ hmaps
  refine (hcomp.mono_of_mem_nhdsWithin hs_mem).congr_deriv ?_
  simp [smul_eq_mul]

/-- Construct `IsClassicalAxonFieldOn l u ux ut uxx uxt` from global continuity of the second
partials and global Fréchet differentiability of `u` and `ux`. -/
theorem of_global {l : ℝ → ℝ} {u ux ut uxx uxt : ℝ → ℝ → ℝ}
    (hut_cont : Continuous (uncurry ut)) (huxx_cont : Continuous (uncurry uxx))
    (huxt_cont : Continuous (uncurry uxt))
    (hu_deriv : ∀ x t : ℝ, HasFDerivAt (uncurry u)
      (ux x t • fst ℝ ℝ ℝ + ut x t • snd ℝ ℝ ℝ) (x, t))
    (hux_deriv : ∀ x t : ℝ, HasFDerivAt (uncurry ux)
      (uxx x t • fst ℝ ℝ ℝ + uxt x t • snd ℝ ℝ ℝ) (x, t)) :
    IsClassicalAxonFieldOn l u ux ut uxx uxt := by
  refine ⟨?_, ?_, hut_cont.continuousOn, huxx_cont.continuousOn, huxt_cont.continuousOn,
    fun q _ ↦ (hu_deriv q.1 q.2).hasFDerivWithinAt,
    fun q _ ↦ (hux_deriv q.1 q.2).hasFDerivWithinAt⟩
  · exact (continuous_iff_continuousAt.2 fun q ↦ (hu_deriv q.1 q.2).continuousAt).continuousOn
  · exact (continuous_iff_continuousAt.2 fun q ↦ (hux_deriv q.1 q.2).continuousAt).continuousOn

/-- Spatial slice integrability of `x ↦ u(x, t)^2` on `[0, l(t)]`. -/
theorem intervalIntegrable_u_sq {l : ℝ → ℝ} {u ux ut uxx uxt : ℝ → ℝ → ℝ}
    (h : IsClassicalAxonFieldOn l u ux ut uxx uxt) {t : ℝ} (ht : 0 ≤ t) (hl : 0 ≤ l t) :
    IntervalIntegrable (fun x ↦ u x t ^ 2) volume 0 (l t) := by
  have hs : ContinuousOn (fun x ↦ uncurry u (x, t)) (Set.Icc 0 (l t)) :=
    h.continuousOn_u.comp (continuous_id.prodMk continuous_const).continuousOn
      fun _ hx ↦ ⟨ht, hx.1, hx.2⟩
  exact (hs.pow 2).intervalIntegrable_of_Icc hl

/-- Spatial slice integrability of `x ↦ ux(x, t)^2` on `[0, l(t)]`. -/
theorem intervalIntegrable_ux_sq {l : ℝ → ℝ} {u ux ut uxx uxt : ℝ → ℝ → ℝ}
    (h : IsClassicalAxonFieldOn l u ux ut uxx uxt) {t : ℝ} (ht : 0 ≤ t) (hl : 0 ≤ l t) :
    IntervalIntegrable (fun x ↦ ux x t ^ 2) volume 0 (l t) := by
  have hs : ContinuousOn (fun x ↦ uncurry ux (x, t)) (Set.Icc 0 (l t)) :=
    h.continuousOn_ux.comp (continuous_id.prodMk continuous_const).continuousOn
      fun _ hx ↦ ⟨ht, hx.1, hx.2⟩
  exact (hs.pow 2).intervalIntegrable_of_Icc hl

end IsClassicalAxonFieldOn

/-! ### Nonlinear Moving-Boundary Axon Growth Plant -/

/-- Classical solution predicate for the nonlinear moving-boundary PDE--ODE axon growth plant
(``--``) with concentration `c`, cone concentration `cC`, length `l`,
and soma flux `qS`. -/
def IsNonlinearAxonSol (p : AxonParameters) (c cx ct cxx cxt : ℝ → ℝ → ℝ)
    (cC l qS : ℝ → ℝ) : Prop :=
  IsClassicalAxonFieldOn l c cx ct cxx cxt ∧ (∀ t ≥ 0, 0 < l t) ∧
  (∀ x t, (x, t) ∈ spacetimeDomain l → ct x t = p.D * cxx x t - p.a * cx x t - p.g * c x t) ∧
  (∀ t ≥ 0, cx 0 t = -qS t) ∧ (∀ t ≥ 0, c (l t) t = cC t) ∧
  (∀ t ≥ 0, ∃ cc' : ℝ, HasDerivWithinAt cC cc' (Set.Ici 0) t ∧
    p.lC * cc' = (p.a - p.g * p.lC) * cC t - p.D * cx (l t) t -
      (p.rG * cC t + p.rTildeG * p.lC) * (cC t - p.cInf)) ∧
  (∀ t ≥ 0, HasDerivWithinAt l (p.rG * (cC t - p.cInf)) (Set.Ici 0) t)

/-- Definitional unfolding of `IsNonlinearAxonSol`. -/
theorem isNonlinearAxonSol_def (p : AxonParameters) (c cx ct cxx cxt : ℝ → ℝ → ℝ)
    (cC l qS : ℝ → ℝ) : IsNonlinearAxonSol p c cx ct cxx cxt cC l qS =
      (IsClassicalAxonFieldOn l c cx ct cxx cxt ∧ (∀ t ≥ 0, 0 < l t) ∧
      (∀ x t, (x, t) ∈ spacetimeDomain l → ct x t = p.D * cxx x t - p.a * cx x t - p.g * c x t) ∧
      (∀ t ≥ 0, cx 0 t = -qS t) ∧ (∀ t ≥ 0, c (l t) t = cC t) ∧
      (∀ t ≥ 0, ∃ cc' : ℝ, HasDerivWithinAt cC cc' (Set.Ici 0) t ∧
        p.lC * cc' = (p.a - p.g * p.lC) * cC t - p.D * cx (l t) t -
          (p.rG * cC t + p.rTildeG * p.lC) * (cC t - p.cInf)) ∧
      (∀ t ≥ 0, HasDerivWithinAt l (p.rG * (cC t - p.cInf)) (Set.Ici 0) t)) := rfl

/-- Equivalence characterization of `IsNonlinearAxonSol`. -/
theorem isNonlinearAxonSol_iff (p : AxonParameters) (c cx ct cxx cxt : ℝ → ℝ → ℝ)
    (cC l qS : ℝ → ℝ) : IsNonlinearAxonSol p c cx ct cxx cxt cC l qS ↔
      IsClassicalAxonFieldOn l c cx ct cxx cxt ∧ (∀ t ≥ 0, 0 < l t) ∧
      (∀ x t, (x, t) ∈ spacetimeDomain l → ct x t = p.D * cxx x t - p.a * cx x t - p.g * c x t) ∧
      (∀ t ≥ 0, cx 0 t = -qS t) ∧ (∀ t ≥ 0, c (l t) t = cC t) ∧
      (∀ t ≥ 0, ∃ cc' : ℝ, HasDerivWithinAt cC cc' (Set.Ici 0) t ∧
        p.lC * cc' = (p.a - p.g * p.lC) * cC t - p.D * cx (l t) t -
          (p.rG * cC t + p.rTildeG * p.lC) * (cC t - p.cInf)) ∧
      (∀ t ≥ 0, HasDerivWithinAt l (p.rG * (cC t - p.cInf)) (Set.Ici 0) t) := Iff.rfl

namespace IsNonlinearAxonSol

/-- Classical regularity of the concentration field `c` in a nonlinear solution. -/
theorem classicalField {p : AxonParameters} {c cx ct cxx cxt : ℝ → ℝ → ℝ} {cC l qS : ℝ → ℝ}
    (h : IsNonlinearAxonSol p c cx ct cxx cxt cC l qS) :
    IsClassicalAxonFieldOn l c cx ct cxx cxt := h.1
/-- Strict positivity of the axon length `l t` for `t ≥ 0`. -/
theorem l_pos {p : AxonParameters} {c cx ct cxx cxt : ℝ → ℝ → ℝ} {cC l qS : ℝ → ℝ}
    (h : IsNonlinearAxonSol p c cx ct cxx cxt cC l qS) {t : ℝ} (ht : 0 ≤ t) :
    0 < l t := h.2.1 t ht
/-- Reaction--advection--diffusion PDE satisfied on `spacetimeDomain l`. -/
theorem pde {p : AxonParameters} {c cx ct cxx cxt : ℝ → ℝ → ℝ} {cC l qS : ℝ → ℝ}
    (h : IsNonlinearAxonSol p c cx ct cxx cxt cC l qS) {x t : ℝ}
    (hxt : (x, t) ∈ spacetimeDomain l) :
    ct x t = p.D * cxx x t - p.a * cx x t - p.g * c x t := h.2.2.1 x t hxt
/-- Left boundary condition `cx 0 t = -qS t` at the soma. -/
theorem bc_left {p : AxonParameters} {c cx ct cxx cxt : ℝ → ℝ → ℝ} {cC l qS : ℝ → ℝ}
    (h : IsNonlinearAxonSol p c cx ct cxx cxt cC l qS) {t : ℝ} (ht : 0 ≤ t) :
    cx 0 t = -qS t := h.2.2.2.1 t ht
/-- Right boundary condition `c (l t) t = cC t` at the growth cone. -/
theorem bc_right {p : AxonParameters} {c cx ct cxx cxt : ℝ → ℝ → ℝ} {cC l qS : ℝ → ℝ}
    (h : IsNonlinearAxonSol p c cx ct cxx cxt cC l qS) {t : ℝ} (ht : 0 ≤ t) :
    c (l t) t = cC t := h.2.2.2.2.1 t ht
/-- Growth-cone concentration ODE. -/
theorem cone_ode {p : AxonParameters} {c cx ct cxx cxt : ℝ → ℝ → ℝ} {cC l qS : ℝ → ℝ}
    (h : IsNonlinearAxonSol p c cx ct cxx cxt cC l qS) {t : ℝ} (ht : 0 ≤ t) :
    ∃ cc' : ℝ, HasDerivWithinAt cC cc' (Set.Ici 0) t ∧
      p.lC * cc' = (p.a - p.g * p.lC) * cC t - p.D * cx (l t) t -
        (p.rG * cC t + p.rTildeG * p.lC) * (cC t - p.cInf) := h.2.2.2.2.2.1 t ht

/-- Explicit derivative of the growth-cone concentration `cC` when `p.lC ≠ 0`. -/
theorem hasDerivWithinAt_cC {p : AxonParameters} {c cx ct cxx cxt : ℝ → ℝ → ℝ}
    {cC l qS : ℝ → ℝ} (h : IsNonlinearAxonSol p c cx ct cxx cxt cC l qS)
    (hlC : p.lC ≠ 0) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivWithinAt cC (((p.a - p.g * p.lC) * cC t - p.D * cx (l t) t -
      (p.rG * cC t + p.rTildeG * p.lC) * (cC t - p.cInf)) / p.lC) (Set.Ici 0) t := by
  obtain ⟨cc', hderiv, hode⟩ := h.cone_ode ht
  have hcc : cc' = ((p.a - p.g * p.lC) * cC t - p.D * cx (l t) t -
      (p.rG * cC t + p.rTildeG * p.lC) * (cC t - p.cInf)) / p.lC := by
    rw [← hode, mul_div_cancel_left₀ _ hlC]
  exact hcc ▸ hderiv

/-- Axon length ODE `HasDerivWithinAt l (p.rG * (cC t - p.cInf)) (Set.Ici 0) t`. -/
theorem length_ode {p : AxonParameters} {c cx ct cxx cxt : ℝ → ℝ → ℝ} {cC l qS : ℝ → ℝ}
    (h : IsNonlinearAxonSol p c cx ct cxx cxt cC l qS) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivWithinAt l (p.rG * (cC t - p.cInf)) (Set.Ici 0) t := h.2.2.2.2.2.2 t ht

end IsNonlinearAxonSol

private theorem clm_sub_eq (a b c d : ℝ) :
    (a - c) • fst ℝ ℝ ℝ + (b - d) • snd ℝ ℝ ℝ =
      (a • fst ℝ ℝ ℝ + b • snd ℝ ℝ ℝ) - (c • fst ℝ ℝ ℝ + d • snd ℝ ℝ ℝ) :=
  ContinuousLinearMap.ext fun _ ↦ by
    simp only [sub_apply, add_apply, smul_apply, ContinuousLinearMap.coe_fst',
      ContinuousLinearMap.coe_snd', smul_eq_mul]
    ring

private theorem hasFDerivAt_fst_of_hasDerivAt {f : ℝ → ℝ} {f' : ℝ} {x t : ℝ}
    (hf : HasDerivAt f f' x) : HasFDerivAt (uncurry fun y (_ : ℝ) ↦ f y)
      (f' • fst ℝ ℝ ℝ + (0 : ℝ) • snd ℝ ℝ ℝ) (x, t) := by
  have hfun : (uncurry fun y (_ : ℝ) ↦ f y) = f ∘ Prod.fst := by ext ⟨a, b⟩; rfl
  have hder : f' • fst ℝ ℝ ℝ + (0 : ℝ) • snd ℝ ℝ ℝ =
      (ContinuousLinearMap.toSpanSingleton ℝ f').comp (fst ℝ ℝ ℝ) :=
    ContinuousLinearMap.ext fun q ↦ by simp [smul_eq_mul, mul_comm]
  rw [hfun, hder]
  exact hf.hasFDerivAt.comp (x, t) (hasFDerivAt_fst (𝕜 := ℝ))

private theorem steadyStateConcSecondDeriv_continuous (p : AxonParameters) :
    Continuous (uncurry fun x (_ : ℝ) ↦ p.steadyStateConcSecondDeriv x) := by
  have hexp : ∀ lam : ℝ, Continuous (fun q : ℝ × ℝ ↦ Real.exp (lam * (q.1 - p.lS))) :=
    fun lam ↦ Real.continuous_exp.comp (continuous_const.mul (continuous_fst.sub continuous_const))
  have hsum : Continuous (fun q : ℝ × ℝ ↦
      p.cInf * (p.coeffKPlus * p.lambdaPlus ^ 2 * Real.exp (p.lambdaPlus * (q.1 - p.lS)) +
        p.coeffKMinus * p.lambdaMinus ^ 2 * Real.exp (p.lambdaMinus * (q.1 - p.lS)))) :=
    continuous_const.mul ((continuous_const.mul (hexp p.lambdaPlus)).add
      (continuous_const.mul (hexp p.lambdaMinus)))
  have hfun : (uncurry fun x (_ : ℝ) ↦ p.steadyStateConcSecondDeriv x) = fun q : ℝ × ℝ ↦
      p.cInf * (p.coeffKPlus * p.lambdaPlus ^ 2 * Real.exp (p.lambdaPlus * (q.1 - p.lS)) +
        p.coeffKMinus * p.lambdaMinus ^ 2 * Real.exp (p.lambdaMinus * (q.1 - p.lS))) := by
    ext ⟨a, b⟩; exact p.steadyStateConcSecondDeriv_def a
  rw [hfun]; exact hsum

/-- The steady-state profile `p.steadyStateConc`, cone concentration `p.cInf`, axon length
`p.lS`, and soma flux `p.steadyStateFlux` satisfy ``--``. -/
theorem isNonlinearAxonSol_steadyState (p : AxonParameters)
    (hD : 0 < p.D) (hg : 0 < p.g) (hlS : 0 < p.lS) :
    IsNonlinearAxonSol p
      (fun x _ ↦ p.steadyStateConc x) (fun x _ ↦ p.steadyStateConcDeriv x) (fun _ _ ↦ 0)
      (fun x _ ↦ p.steadyStateConcSecondDeriv x) (fun _ _ ↦ 0)
      (fun _ ↦ p.cInf) (fun _ ↦ p.lS) (fun _ ↦ p.steadyStateFlux) := by
  refine ⟨?_, fun _ _ ↦ hlS, ?_, ?_, ?_, ?_, ?_⟩
  · exact IsClassicalAxonFieldOn.of_global continuous_const
      (steadyStateConcSecondDeriv_continuous p) continuous_const
      (fun x _ ↦ hasFDerivAt_fst_of_hasDerivAt (p.hasDerivAt_steadyStateConc x))
      (fun x _ ↦ hasFDerivAt_fst_of_hasDerivAt (p.hasDerivAt_steadyStateConcDeriv x))
  · intro x _ _; exact (p.steadyStateConc_ode hD hg x).symm
  · intro _ _; exact p.steadyStateConcDeriv_zero
  · intro _ _; exact p.steadyStateConc_at_lS
  · intro t _; refine ⟨0, hasDerivWithinAt_const t (Set.Ici 0) p.cInf, ?_⟩
    rw [p.steadyStateConcDeriv_at_lS hD hg]; ring
  · intro t _; simpa [sub_self, mul_zero] using hasDerivWithinAt_const t (Set.Ici 0) p.lS

/-! ### Linearized Reference Error System and $H_1$ Error Norm -/

namespace AxonParameters

/-- State matrix $A := \begin{bmatrix} \tilde{a} & 0 \\ r_{\mathrm{g}} & 0 \end{bmatrix}$
from ``. -/
noncomputable def matA (p : AxonParameters) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦
    match i, j with | 0, 0 => p.tildeA | 0, 1 => 0 | 1, 0 => p.rG | 1, 1 => 0

/-- Definitional unfolding of `AxonParameters.matA`. -/
theorem matA_def (p : AxonParameters) : p.matA = Matrix.of fun i j ↦
    match i, j with | 0, 0 => p.tildeA | 0, 1 => 0 | 1, 0 => p.rG | 1, 1 => 0 := rfl

@[simp] theorem matA_zero_zero (p : AxonParameters) : p.matA 0 0 = p.tildeA := rfl
@[simp] theorem matA_zero_one (p : AxonParameters) : p.matA 0 1 = 0 := rfl
@[simp] theorem matA_one_zero (p : AxonParameters) : p.matA 1 0 = p.rG := rfl
@[simp] theorem matA_one_one (p : AxonParameters) : p.matA 1 1 = 0 := rfl

@[simp] theorem matA_mulVec_zero (p : AxonParameters) (v : Fin 2 → ℝ) :
    (p.matA *ᵥ v) 0 = p.tildeA * v 0 := by simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]

@[simp] theorem matA_mulVec_one (p : AxonParameters) (v : Fin 2 → ℝ) :
    (p.matA *ᵥ v) 1 = p.rG * v 0 := by simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]

/-- Input vector $B := [-\beta,\; 0]^\top$ from ``. -/
noncomputable def vecB (p : AxonParameters) : Fin 2 → ℝ :=
  fun i ↦ match i with | 0 => -p.beta | 1 => 0

/-- Definitional unfolding of `AxonParameters.vecB`. -/
theorem vecB_def (p : AxonParameters) :
    p.vecB = fun i ↦ match i with | 0 => -p.beta | 1 => 0 := rfl

@[simp] theorem vecB_zero (p : AxonParameters) : p.vecB 0 = -p.beta := rfl
@[simp] theorem vecB_one (p : AxonParameters) : p.vecB 1 = 0 := rfl

/-- Boundary coupling vector $C := [1,\; -(a - g l_{\mathrm{c}}) c_\infty / D]^\top$
from ``. -/
noncomputable def vecC (p : AxonParameters) : Fin 2 → ℝ :=
  fun i ↦ match i with | 0 => 1 | 1 => -(p.a - p.g * p.lC) * p.cInf / p.D

/-- Definitional unfolding of `AxonParameters.vecC`. -/
theorem vecC_def (p : AxonParameters) : p.vecC =
    fun i ↦ match i with | 0 => 1 | 1 => -(p.a - p.g * p.lC) * p.cInf / p.D := rfl

@[simp] theorem vecC_zero (p : AxonParameters) : p.vecC 0 = 1 := rfl
@[simp] theorem vecC_one (p : AxonParameters) :
    p.vecC 1 = -(p.a - p.g * p.lC) * p.cInf / p.D := rfl

/-- Explicit expansion of `p.vecC ⬝ᵥ v`. -/
theorem vecC_dotProduct (p : AxonParameters) (v : Fin 2 → ℝ) :
    p.vecC ⬝ᵥ v = v 0 - (p.a - p.g * p.lC) * p.cInf / p.D * v 1 := by
  simp only [dotProduct, Fin.sum_univ_two, vecC_zero, one_mul, vecC_one]; ring

/-- Linearization of the growth-cone concentration ODE right-hand side (`\eqref{sys4}`) around
`c_c = c_\infty` (`z_1 = 0`) and `c_x(l(t), t) = c_{\mathrm{eq}}'(l_{\mathrm{s}}) + u_x`: at
`z_1 = 0` it evaluates to `-\beta u_x` and has exact derivative `\tilde{a}` with respect to `z_1`,
matching `matA` and `vecB` in `\eqref{AB-def}`. -/
theorem cone_ode_linearization_at_zero (p : AxonParameters) (hD : 0 < p.D) (hg : 0 < p.g)
    (hlC : p.lC ≠ 0) (ux : ℝ) :
    let rhs : ℝ → ℝ := fun z1 ↦
      ((p.a - p.g * p.lC) * (p.cInf + z1) - p.D * (p.steadyStateConcDeriv p.lS + ux) -
        (p.rG * (p.cInf + z1) + p.rTildeG * p.lC) * z1) / p.lC
    rhs 0 = -p.beta * ux ∧ HasDerivAt rhs p.tildeA 0 := by
  intro rhs
  have hslope := p.steadyStateConcDeriv_at_lS hD hg
  constructor
  · dsimp only [rhs]; rw [p.beta_def]; field_simp [hlC]; linear_combination -hslope
  · have hid : HasDerivAt (fun z1 : ℝ ↦ z1) 1 0 := hasDerivAt_id 0
    have h1 : HasDerivAt (fun z1 : ℝ ↦ (p.a - p.g * p.lC) * (p.cInf + z1))
        (p.a - p.g * p.lC) 0 := by
      simpa [mul_one] using (hid.const_add p.cInf).const_mul (p.a - p.g * p.lC)
    have h2 : HasDerivAt (fun z1 : ℝ ↦ (p.rG * (p.cInf + z1) + p.rTildeG * p.lC) * z1)
        (p.rG * p.cInf + p.rTildeG * p.lC) 0 := by
      have ha : HasDerivAt (fun z1 : ℝ ↦ p.rG * (p.cInf + z1) + p.rTildeG * p.lC) p.rG 0 := by
        simpa [mul_one] using ((hid.const_add p.cInf).const_mul p.rG).add_const (p.rTildeG * p.lC)
      refine (ha.fun_mul hid).congr_deriv (by ring)
    have hnum := (h1.sub_const (p.D * (p.steadyStateConcDeriv p.lS + ux))).sub h2
    refine (hnum.div_const p.lC).congr_deriv ?_
    rw [p.tildeA_def]; field_simp [hlC]; ring

end AxonParameters

/-- Reference-error state shifts from a nonlinear axon solution `(c, cC, l, qS)` preserve
classical regularity, the interior PDE, the left boundary condition, the length coupling
`l(t) = l_s + X_2(t)`, and the length derivative `\dot{l}(t) = r_g X_1(t)`, while the
boundary error `c_c(t) - c_eq(l(t))` linearizes at `z_2 = 0` with slope `p.vecC 1`. -/
theorem IsNonlinearAxonSol.refError_pde_and_bc
    {p : AxonParameters} {c cx ct cxx cxt : ℝ → ℝ → ℝ} {cC l qS : ℝ → ℝ}
    (h : IsNonlinearAxonSol p c cx ct cxx cxt cC l qS) (hD : 0 < p.D) (hg : 0 < p.g) :
    let u : ℝ → ℝ → ℝ := fun x t ↦ c x t - p.steadyStateConc x
    let ux : ℝ → ℝ → ℝ := fun x t ↦ cx x t - p.steadyStateConcDeriv x
    let uxx : ℝ → ℝ → ℝ := fun x t ↦ cxx x t - p.steadyStateConcSecondDeriv x
    let X : ℝ → Fin 2 → ℝ := fun t ↦ ![cC t - p.cInf, l t - p.lS]
    let U : ℝ → ℝ := fun t ↦ -(qS t - p.steadyStateFlux)
    IsClassicalAxonFieldOn l u ux ct uxx cxt ∧
    (∀ x t, (x, t) ∈ spacetimeDomain l →
      ct x t = p.D * uxx x t - p.a * ux x t - p.g * u x t) ∧
    (∀ t ≥ 0, ux 0 t = U t) ∧ (∀ t ≥ 0, l t = p.lS + X t 1) ∧
    (∀ t ≥ 0, HasDerivWithinAt (fun τ ↦ X τ 1) (p.rG * X t 0) (Set.Ici 0) t) ∧
    (∀ z1 : ℝ, HasDerivAt (fun z2 ↦ z1 - (p.steadyStateConc (p.lS + z2) - p.cInf))
      (p.vecC 1) 0) := by
  intro u ux uxx X U
  refine ⟨⟨?_, ?_, h.classicalField.continuousOn_ut, ?_, h.classicalField.continuousOn_uxt,
      ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_⟩
  · have hsc : Continuous (uncurry fun x (_ : ℝ) ↦ p.steadyStateConc x) :=
      continuous_iff_continuousAt.2 fun q ↦
        (hasFDerivAt_fst_of_hasDerivAt (p.hasDerivAt_steadyStateConc q.1)).continuousAt
    exact h.classicalField.continuousOn_u.sub hsc.continuousOn
  · have hscd : Continuous (uncurry fun x (_ : ℝ) ↦ p.steadyStateConcDeriv x) :=
      continuous_iff_continuousAt.2 fun q ↦
        (hasFDerivAt_fst_of_hasDerivAt (p.hasDerivAt_steadyStateConcDeriv q.1)).continuousAt
    exact h.classicalField.continuousOn_ux.sub hscd.continuousOn
  · exact h.classicalField.continuousOn_uxx.sub
      (steadyStateConcSecondDeriv_continuous p).continuousOn
  · intro q hq
    have hfun : uncurry u = uncurry c - uncurry fun y (_ : ℝ) ↦ p.steadyStateConc y := by
      ext ⟨a, b⟩; rfl
    dsimp only [ux]
    rw [hfun, ← sub_zero (ct q.1 q.2), clm_sub_eq]
    exact (h.classicalField.hasFDerivWithinAt_u hq).sub
      (hasFDerivAt_fst_of_hasDerivAt (p.hasDerivAt_steadyStateConc q.1)).hasFDerivWithinAt
  · intro q hq
    have hfun : uncurry ux = uncurry cx - uncurry fun y (_ : ℝ) ↦ p.steadyStateConcDeriv y := by
      ext ⟨a, b⟩; rfl
    dsimp only [uxx]
    rw [hfun, ← sub_zero (cxt q.1 q.2), clm_sub_eq]
    exact (h.classicalField.hasFDerivWithinAt_ux hq).sub
      (hasFDerivAt_fst_of_hasDerivAt (p.hasDerivAt_steadyStateConcDeriv q.1)).hasFDerivWithinAt
  · intro x t hxt
    have hpde := h.pde hxt; have hode := p.steadyStateConc_ode hD hg x
    dsimp only [u, ux, uxx]; linear_combination hpde + hode
  · intro t ht
    rw [show ux 0 t = cx 0 t - p.steadyStateConcDeriv 0 from rfl, h.bc_left ht,
      p.steadyStateConcDeriv_zero]
    dsimp only [U]; ring
  · intro t _; simp [X]
  · intro t ht; simpa [X] using (h.length_ode ht).sub_const p.lS
  · intro z1
    have hlin : HasDerivAt (fun z2 : ℝ ↦ p.lS + z2) 1 0 := (hasDerivAt_id (0 : ℝ)).const_add p.lS
    have hshift : HasDerivAt (fun z2 ↦ p.steadyStateConc (p.lS + z2))
        (p.steadyStateConcDeriv p.lS) 0 := by
      have hc := (p.hasDerivAt_steadyStateConc (p.lS + 0)).comp 0 hlin
      rw [add_zero] at hc; simpa [Function.comp_def, mul_one] using hc
    refine ((hasDerivAt_const (0 : ℝ) z1).sub (hshift.sub_const p.cInf)).congr_deriv ?_
    have hslope := p.steadyStateConcDeriv_at_lS hD hg
    have hDne : p.D ≠ 0 := hD.ne'
    rw [AxonParameters.vecC_one]; field_simp; linear_combination -hslope

/-- Classical solution predicate for the linearized reference error PDE--ODE system
(``--``). -/
def IsLinearizedErrorSol (p : AxonParameters) (u ux ut uxx uxt : ℝ → ℝ → ℝ)
    (X : ℝ → Fin 2 → ℝ) (l U : ℝ → ℝ) : Prop :=
  IsClassicalAxonFieldOn l u ux ut uxx uxt ∧ ContinuousOn X (Set.Ici 0) ∧
  (∀ t ≥ 0, 0 < l t) ∧ (∀ t ≥ 0, l t = p.lS + X t 1) ∧
  (∀ x t, (x, t) ∈ spacetimeDomain l → ut x t = p.D * uxx x t - p.a * ux x t - p.g * u x t) ∧
  (∀ t ≥ 0, ux 0 t = U t) ∧ (∀ t ≥ 0, u (l t) t = p.vecC ⬝ᵥ X t) ∧
  (∀ t ≥ 0, HasDerivWithinAt X (p.matA *ᵥ X t + ux (l t) t • p.vecB) (Set.Ici 0) t)

/-- Definitional unfolding of `IsLinearizedErrorSol`. -/
theorem isLinearizedErrorSol_def (p : AxonParameters) (u ux ut uxx uxt : ℝ → ℝ → ℝ)
    (X : ℝ → Fin 2 → ℝ) (l U : ℝ → ℝ) : IsLinearizedErrorSol p u ux ut uxx uxt X l U =
      (IsClassicalAxonFieldOn l u ux ut uxx uxt ∧ ContinuousOn X (Set.Ici 0) ∧
      (∀ t ≥ 0, 0 < l t) ∧ (∀ t ≥ 0, l t = p.lS + X t 1) ∧
      (∀ x t, (x, t) ∈ spacetimeDomain l → ut x t = p.D * uxx x t - p.a * ux x t - p.g * u x t) ∧
      (∀ t ≥ 0, ux 0 t = U t) ∧ (∀ t ≥ 0, u (l t) t = p.vecC ⬝ᵥ X t) ∧
      (∀ t ≥ 0, HasDerivWithinAt X (p.matA *ᵥ X t + ux (l t) t • p.vecB) (Set.Ici 0) t)) := rfl

/-- Equivalence characterization of `IsLinearizedErrorSol`. -/
theorem isLinearizedErrorSol_iff (p : AxonParameters) (u ux ut uxx uxt : ℝ → ℝ → ℝ)
    (X : ℝ → Fin 2 → ℝ) (l U : ℝ → ℝ) : IsLinearizedErrorSol p u ux ut uxx uxt X l U ↔
      IsClassicalAxonFieldOn l u ux ut uxx uxt ∧ ContinuousOn X (Set.Ici 0) ∧
      (∀ t ≥ 0, 0 < l t) ∧ (∀ t ≥ 0, l t = p.lS + X t 1) ∧
      (∀ x t, (x, t) ∈ spacetimeDomain l → ut x t = p.D * uxx x t - p.a * ux x t - p.g * u x t) ∧
      (∀ t ≥ 0, ux 0 t = U t) ∧ (∀ t ≥ 0, u (l t) t = p.vecC ⬝ᵥ X t) ∧
      (∀ t ≥ 0, HasDerivWithinAt X (p.matA *ᵥ X t + ux (l t) t • p.vecB) (Set.Ici 0) t) :=
  Iff.rfl

namespace IsLinearizedErrorSol

/-- Classical $C^{2,1}$ regularity of `u` in a linearized reference error solution. -/
theorem classicalField {p : AxonParameters} {u ux ut uxx uxt : ℝ → ℝ → ℝ}
    {X : ℝ → Fin 2 → ℝ} {l U : ℝ → ℝ} (h : IsLinearizedErrorSol p u ux ut uxx uxt X l U) :
    IsClassicalAxonFieldOn l u ux ut uxx uxt := h.1
/-- Continuity of the ODE error state `X` on `[0, ∞)`. -/
theorem continuousOn_X {p : AxonParameters} {u ux ut uxx uxt : ℝ → ℝ → ℝ}
    {X : ℝ → Fin 2 → ℝ} {l U : ℝ → ℝ} (h : IsLinearizedErrorSol p u ux ut uxx uxt X l U) :
    ContinuousOn X (Set.Ici 0) := h.2.1
/-- Strict positivity of `l t` for `t ≥ 0`. -/
theorem l_pos {p : AxonParameters} {u ux ut uxx uxt : ℝ → ℝ → ℝ}
    {X : ℝ → Fin 2 → ℝ} {l U : ℝ → ℝ} (h : IsLinearizedErrorSol p u ux ut uxx uxt X l U)
    {t : ℝ} (ht : 0 ≤ t) : 0 < l t := h.2.2.1 t ht
/-- Length deviation identity `l t = p.lS + X t 1` for `t ≥ 0`. -/
theorem l_eq {p : AxonParameters} {u ux ut uxx uxt : ℝ → ℝ → ℝ}
    {X : ℝ → Fin 2 → ℝ} {l U : ℝ → ℝ} (h : IsLinearizedErrorSol p u ux ut uxx uxt X l U)
    {t : ℝ} (ht : 0 ≤ t) : l t = p.lS + X t 1 := h.2.2.2.1 t ht
/-- Linearized PDE satisfied by `u` on `spacetimeDomain l`. -/
theorem pde {p : AxonParameters} {u ux ut uxx uxt : ℝ → ℝ → ℝ}
    {X : ℝ → Fin 2 → ℝ} {l U : ℝ → ℝ} (h : IsLinearizedErrorSol p u ux ut uxx uxt X l U)
    {x t : ℝ} (hxt : (x, t) ∈ spacetimeDomain l) :
    ut x t = p.D * uxx x t - p.a * ux x t - p.g * u x t := h.2.2.2.2.1 x t hxt
/-- Left boundary condition `ux 0 t = U t` at the soma. -/
theorem bc_left {p : AxonParameters} {u ux ut uxx uxt : ℝ → ℝ → ℝ}
    {X : ℝ → Fin 2 → ℝ} {l U : ℝ → ℝ} (h : IsLinearizedErrorSol p u ux ut uxx uxt X l U)
    {t : ℝ} (ht : 0 ≤ t) : ux 0 t = U t := h.2.2.2.2.2.1 t ht
/-- Right boundary condition `u (l t) t = p.vecC ⬝ᵥ X t` at the growth cone. -/
theorem bc_right {p : AxonParameters} {u ux ut uxx uxt : ℝ → ℝ → ℝ}
    {X : ℝ → Fin 2 → ℝ} {l U : ℝ → ℝ} (h : IsLinearizedErrorSol p u ux ut uxx uxt X l U)
    {t : ℝ} (ht : 0 ≤ t) : u (l t) t = p.vecC ⬝ᵥ X t := h.2.2.2.2.2.2.1 t ht
/-- Coupled ODE for `X` on `[0, ∞)`. -/
theorem hasDerivWithinAt_X {p : AxonParameters} {u ux ut uxx uxt : ℝ → ℝ → ℝ}
    {X : ℝ → Fin 2 → ℝ} {l U : ℝ → ℝ} (h : IsLinearizedErrorSol p u ux ut uxx uxt X l U)
    {t : ℝ} (ht : 0 ≤ t) :
    HasDerivWithinAt X (p.matA *ᵥ X t + ux (l t) t • p.vecB) (Set.Ici 0) t :=
  h.2.2.2.2.2.2.2 t ht

/-- Moving-boundary velocity $\dot{l}(t) = r_{\mathrm{g}} X_1(t)$ derived from
`l(t) = l_s + X_2(t)` and `\dot{X}(t) = A X(t) + u_x(l(t), t) B`. -/
theorem hasDerivWithinAt_l {p : AxonParameters} {u ux ut uxx uxt : ℝ → ℝ → ℝ}
    {X : ℝ → Fin 2 → ℝ} {l U : ℝ → ℝ} (h : IsLinearizedErrorSol p u ux ut uxx uxt X l U)
    {t : ℝ} (ht : 0 ≤ t) : HasDerivWithinAt l (p.rG * X t 0) (Set.Ici 0) t := by
  have hX1 := (hasDerivWithinAt_pi.1 (h.hasDerivWithinAt_X ht)) 1
  have hl1 : HasDerivWithinAt (fun τ ↦ p.lS + X τ 1) (p.rG * X t 0) (Set.Ici 0) t := by
    refine ((hasDerivWithinAt_const t (Set.Ici 0) p.lS).add hX1).congr_deriv ?_; simp
  exact hl1.congr (fun τ hτ ↦ h.l_eq hτ) (h.l_eq ht)

end IsLinearizedErrorSol

/-- Spatial $H_1$-norm squared
$Z(t) := \int_0^{l(t)} u(x,t)^2\,dx + \int_0^{l(t)} u_x(x,t)^2\,dx + X(t)^\top X(t)$. -/
noncomputable def h1ErrorNormSq (u ux : ℝ → ℝ → ℝ) (X : ℝ → Fin 2 → ℝ) (l : ℝ → ℝ)
    (t : ℝ) : ℝ :=
  (∫ x in (0 : ℝ)..(l t), u x t ^ 2) + (∫ x in (0 : ℝ)..(l t), ux x t ^ 2) + (X t ⬝ᵥ X t)

/-- Function-level definitional unfolding of `h1ErrorNormSq`. -/
theorem h1ErrorNormSq_def (u ux : ℝ → ℝ → ℝ) (X : ℝ → Fin 2 → ℝ) (l : ℝ → ℝ) :
    h1ErrorNormSq u ux X l = fun t ↦ (∫ x in (0 : ℝ)..(l t), u x t ^ 2) +
      (∫ x in (0 : ℝ)..(l t), ux x t ^ 2) + (X t ⬝ᵥ X t) := rfl

/-- Pointwise evaluation of `h1ErrorNormSq`. -/
theorem h1ErrorNormSq_apply (u ux : ℝ → ℝ → ℝ) (X : ℝ → Fin 2 → ℝ) (l : ℝ → ℝ) (t : ℝ) :
    h1ErrorNormSq u ux X l t = (∫ x in (0 : ℝ)..(l t), u x t ^ 2) +
      (∫ x in (0 : ℝ)..(l t), ux x t ^ 2) + (X t ⬝ᵥ X t) := rfl

/-- Lower bound on `h1ErrorNormSq u ux X l t` by `X t ⬝ᵥ X t` whenever `0 ≤ l t`. -/
theorem dotProduct_self_le_h1ErrorNormSq (u ux : ℝ → ℝ → ℝ) (X : ℝ → Fin 2 → ℝ) (l : ℝ → ℝ)
    {t : ℝ} (hl : 0 ≤ l t) : X t ⬝ᵥ X t ≤ h1ErrorNormSq u ux X l t := by
  have hu : 0 ≤ ∫ x in (0 : ℝ)..(l t), u x t ^ 2 :=
    intervalIntegral.integral_nonneg_of_forall hl fun _ ↦ sq_nonneg _
  have hux : 0 ≤ ∫ x in (0 : ℝ)..(l t), ux x t ^ 2 :=
    intervalIntegral.integral_nonneg_of_forall hl fun _ ↦ sq_nonneg _
  rw [h1ErrorNormSq_apply]; linarith

/-- Nonnegativity of `h1ErrorNormSq u ux X l t` whenever `0 ≤ l t`. -/
theorem h1ErrorNormSq_nonneg (u ux : ℝ → ℝ → ℝ) (X : ℝ → Fin 2 → ℝ) (l : ℝ → ℝ) {t : ℝ}
    (hl : 0 ≤ l t) : 0 ≤ h1ErrorNormSq u ux X l t := by
  have hX : 0 ≤ X t ⬝ᵥ X t := by
    simp only [dotProduct, Fin.sum_univ_two]
    exact add_nonneg (mul_self_nonneg _) (mul_self_nonneg _)
  exact hX.trans (dotProduct_self_le_h1ErrorNormSq u ux X l hl)

/-- Explicit moving-boundary classical solution of `\eqref{ulin-PDE}`--`\eqref{ulin-ODE}` on
`unitAxonParams`: $u(x, t) = -2 e^{-t}$, $X(t) = [-e^{-t},\; e^{-t}]^\top$, $l(t) = 2 + e^{-t}$,
and $U(t) = 0$. -/
theorem isLinearizedErrorSol_unitWitness :
    IsLinearizedErrorSol unitAxonParams
      (fun _ t ↦ -2 * Real.exp (-t)) (fun _ _ ↦ 0) (fun _ t ↦ 2 * Real.exp (-t))
      (fun _ _ ↦ 0) (fun _ _ ↦ 0) (fun t ↦ ![-(Real.exp (-t)), Real.exp (-t)])
      (fun t ↦ 2 + Real.exp (-t)) (fun _ ↦ 0) := by
  let u : ℝ → ℝ → ℝ := fun _ t ↦ -2 * Real.exp (-t)
  let ux : ℝ → ℝ → ℝ := fun _ _ ↦ 0
  let ut : ℝ → ℝ → ℝ := fun _ t ↦ 2 * Real.exp (-t)
  let uxx : ℝ → ℝ → ℝ := fun _ _ ↦ 0
  let uxt : ℝ → ℝ → ℝ := fun _ _ ↦ 0
  let X : ℝ → Fin 2 → ℝ := fun t ↦ ![-(Real.exp (-t)), Real.exp (-t)]
  let l : ℝ → ℝ := fun t ↦ 2 + Real.exp (-t)
  change IsLinearizedErrorSol unitAxonParams u ux ut uxx uxt X l (fun _ ↦ 0)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine IsClassicalAxonFieldOn.of_global ?_ continuous_const continuous_const ?_ ?_
    · exact (continuous_const.mul (Real.continuous_exp.comp continuous_neg)).comp continuous_snd
    · intro x t
      have hexp : HasDerivAt (fun τ ↦ -2 * Real.exp (-τ)) (2 * Real.exp (-t)) t := by
        refine (((hasDerivAt_neg t).exp).const_mul (-2 : ℝ)).congr_deriv ?_; ring
      have hfun : uncurry u = (fun τ ↦ -2 * Real.exp (-τ)) ∘ Prod.snd := by ext ⟨a, b⟩; rfl
      have hder : ux x t • fst ℝ ℝ ℝ + ut x t • snd ℝ ℝ ℝ =
          (ContinuousLinearMap.toSpanSingleton ℝ (2 * Real.exp (-t))).comp (snd ℝ ℝ ℝ) :=
        ContinuousLinearMap.ext fun q ↦ by
          dsimp only [ux, ut]
          simp only [add_apply, smul_apply, ContinuousLinearMap.comp_apply,
            ContinuousLinearMap.toSpanSingleton_apply, ContinuousLinearMap.coe_fst',
            ContinuousLinearMap.coe_snd', smul_eq_mul]
          ring
      rw [hfun, hder]
      exact hexp.hasFDerivAt.comp (x, t) (hasFDerivAt_snd (𝕜 := ℝ))
    · intro x t
      have hfun : uncurry ux = fun _ : ℝ × ℝ ↦ (0 : ℝ) := by ext ⟨a, b⟩; rfl
      have hder : uxx x t • fst ℝ ℝ ℝ + uxt x t • snd ℝ ℝ ℝ = 0 :=
        ContinuousLinearMap.ext fun q ↦ by simp [uxx, uxt]
      rw [hfun, hder]; exact hasFDerivAt_const (0 : ℝ) (x, t)
  · refine Continuous.continuousOn ?_; rw [continuous_pi_iff]; intro i; fin_cases i
    · exact (Real.continuous_exp.comp continuous_neg).neg
    · exact Real.continuous_exp.comp continuous_neg
  · intro t _; dsimp only [l]; positivity
  · intro t _; simp [l, X, unitAxonParams]
  · intro x t _; simp [u, ux, ut, uxx, unitAxonParams]
  · intro _ _; rfl
  · intro t _
    rw [AxonParameters.vecC_dotProduct]
    dsimp only [u, X, unitAxonParams]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    ring
  · intro t _
    have hX : HasDerivAt X
        (unitAxonParams.matA *ᵥ X t + ux (l t) t • unitAxonParams.vecB) t := by
      rw [hasDerivAt_pi]; intro i; fin_cases i
      · refine ((hasDerivAt_neg t).exp.neg).congr_deriv ?_; simp [X, ux]
      · refine ((hasDerivAt_neg t).exp).congr_deriv ?_
        have hrG : unitAxonParams.rG = 1 := rfl; simp [X, hrG]
    exact hX.hasDerivWithinAt

/-- Non-vacuity and moving-boundary witness for `IsLinearizedErrorSol` on `unitAxonParams`:
$u(x, t) = -2 e^{-t}$, $X(t) = [-e^{-t},\; e^{-t}]^\top$, $l(t) = 2 + e^{-t}$, and $U(t) = 0$
form a nontrivial physical moving-boundary open-loop solution with strictly positive initial
$H_1$-norm and nonzero boundary velocity $\dot{l}(t) = -e^{-t}$. -/
theorem exists_nontrivial_isLinearizedErrorSol :
    ∃ (u ux ut uxx uxt : ℝ → ℝ → ℝ) (X : ℝ → Fin 2 → ℝ) (l U : ℝ → ℝ),
      unitAxonParams.IsPhysical ∧ IsLinearizedErrorSol unitAxonParams u ux ut uxx uxt X l U ∧
      0 < h1ErrorNormSq u ux X l 0 ∧
      ∀ t ≥ 0, HasDerivAt l (-(Real.exp (-t))) t ∧ -(Real.exp (-t)) ≠ 0 := by
  let u : ℝ → ℝ → ℝ := fun _ t ↦ -2 * Real.exp (-t)
  let ux : ℝ → ℝ → ℝ := fun _ _ ↦ 0
  let ut : ℝ → ℝ → ℝ := fun _ t ↦ 2 * Real.exp (-t)
  let uxx : ℝ → ℝ → ℝ := fun _ _ ↦ 0
  let uxt : ℝ → ℝ → ℝ := fun _ _ ↦ 0
  let X : ℝ → Fin 2 → ℝ := fun t ↦ ![-(Real.exp (-t)), Real.exp (-t)]
  let l : ℝ → ℝ := fun t ↦ 2 + Real.exp (-t)
  let U : ℝ → ℝ := fun _ ↦ 0
  refine ⟨u, ux, ut, uxx, uxt, X, l, U, unitAxonParams_isPhysical,
    isLinearizedErrorSol_unitWitness, ?_, ?_⟩
  · have hX0 : 0 < X 0 ⬝ᵥ X 0 := by simp [X, dotProduct, Fin.sum_univ_two]
    have hl0 : 0 ≤ l 0 := by dsimp only [l]; positivity
    exact lt_of_lt_of_le hX0 (dotProduct_self_le_h1ErrorNormSq u ux X l hl0)
  · intro t _; refine ⟨?_, neg_ne_zero.2 (Real.exp_pos (-t)).ne'⟩
    refine ((hasDerivAt_const t (2 : ℝ)).add (hasDerivAt_neg t).exp).congr_deriv ?_; ring

end Papers.arxiv_2109_14095

end

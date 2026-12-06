module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ammar Al-Jodah, Marwah Alwan, "Robust Speed
   Control Methodology for Variable Speed Wind Turbines", arXiv:2106.07022 (v1),
   https://arxiv.org/abs/2106.07022. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.Calculus.Deriv.Mul

/-!
# Variable-Speed Wind Turbine Aerodynamic and Drivetrain Modeling

Formalizes the aerodynamic power, tip-speed ratio, power-coefficient model, two-mass to
single-mass gearbox drivetrain reduction, optimal rotor-speed tracking condition, and energy
capture efficiency metric from Section II and Section IV of Ammar Al-Jodah and Marwah Alwan,
*Robust Speed Control Methodology for Variable Speed Wind Turbines* (`arXiv:2106.07022v1`).

## Main declarations

- `Papers.arxiv_2106_07022.tipSpeedRatio`:
  Tip-speed ratio $\lambda = \omega_{\mathrm{rot}} R / v_{\mathrm{wind}}$.
- `Papers.arxiv_2106_07022.SlootwegCpParams` and `Papers.arxiv_2106_07022.powerCoeff`:
  Nonlinear power coefficient $C_p(\lambda, \beta)$ parameterized by $(\mu_1, \dots, \mu_5, x)$.
- `Papers.arxiv_2106_07022.aeroPower` and `Papers.arxiv_2106_07022.aeroTorque`:
  Aerodynamic power and rotor torque relations.
- `Papers.arxiv_2106_07022.TwoMassTurbineParams`,
  `Papers.arxiv_2106_07022.ReducedTurbineParams`,
  `Papers.arxiv_2106_07022.two_mass_to_single_mass_reduction`, and
  `Papers.arxiv_2106_07022.single_mass_lumped_dynamics`:
  Exact reduction of coupled rotor-generator dynamics across a gearbox of ratio $\eta$ to the
  single-mass rotational equation with lumped disturbance $d$.
- `Papers.arxiv_2106_07022.optimalRotorSpeed` and
  `Papers.arxiv_2106_07022.tipSpeedRatio_optimalRotorSpeed`:
  Optimal rotor speed reference
  $\omega_{\mathrm{ref}} = \lambda^{\mathrm{optimal}} v_{\mathrm{wind}} / R$ achieving
  $C_p(\lambda, 0) = C_p(\lambda^{\mathrm{optimal}}, 0)$.
- `Papers.arxiv_2106_07022.energyCaptureEfficiency`:
  Ratio of generated mechanical energy to optimal aerodynamic energy over $[0, t]$.

## Source correspondence

- `conference_101719.tex`, Section II (`Modeling`, lines 51-117, Eqs. (1)-(14)).
- `conference_101719.tex`, Section III (`Control method design`, lines 118-128, Eqs. (15)-(16)).
- `conference_101719.tex`, Section IV (`Results`, lines 253-277, Table I and Eq. (44)).

## Formalization Notes

- In `conference_101719.tex`, Eq. (1) denotes aerodynamic power by $J_{\mathrm{aero}}$ whereas
  Eq. (5) uses $P_{\mathrm{aero}}$.
- In `conference_101719.tex`, Eq. (10) writes $\dot{\omega}_{\mathrm{gen}}$ on the left-hand side
  after substituting $\omega_{\mathrm{gen}} = \eta \omega_{\mathrm{rot}}$ (where
  $\dot{\omega}_{\mathrm{rot}}$ is intended), Eq. (12) writes
  $(k_{\mathrm{rot}} - \eta k_{\mathrm{gen}})$ instead of
  $(k_{\mathrm{rot}} + \eta^2 k_{\mathrm{gen}})$, and line 114 writes
  $J_{\mathrm{gen}} = \eta \tau_{\mathrm{elec}}$ (for
  $\tau_{\mathrm{gen}} = \eta \tau_{\mathrm{elec}}$) and
  $k_t = k_{\mathrm{rot}} + \eta k_{\mathrm{gen}}$ (for
  $k_t = k_{\mathrm{rot}} + \eta^2 k_{\mathrm{gen}}$). Formalized in
  `two_mass_to_single_mass_reduction` with counterexample
  `two_mass_stiffness_erratum_counterexample`.
-/

public section

namespace Papers.arxiv_2106_07022

open MeasureTheory intervalIntegral

noncomputable section

/-- Tip-speed ratio $\lambda = \omega_{\mathrm{rot}} R / v_{\mathrm{wind}}$ of a wind turbine
rotor of radius $R$ rotating at angular speed $\omega_{\mathrm{rot}}$ in wind speed
$v_{\mathrm{wind}}$. -/
def tipSpeedRatio (R vWind ωRot : ℝ) : ℝ :=
  ωRot * R / vWind

theorem tipSpeedRatio_def (R vWind ωRot : ℝ) :
    tipSpeedRatio R vWind ωRot = ωRot * R / vWind := by
  unfold tipSpeedRatio; rfl

/-- Parameters $(\mu_1, \mu_2, \mu_3, \mu_4, \mu_5, x)$ for the empirical wind-turbine power
coefficient curve $C_p(\lambda, \beta)$. -/
@[ext]
structure SlootwegCpParams where
  /-- First numerator gain $\mu_1$. -/
  μ₁ : ℝ
  /-- Linear pitch penalty $\mu_2$. -/
  μ₂ : ℝ
  /-- Power-law pitch penalty $\mu_3$. -/
  μ₃ : ℝ
  /-- Constant offset $\mu_4$. -/
  μ₄ : ℝ
  /-- Exponential decay rate $\mu_5$. -/
  μ₅ : ℝ
  /-- Pitch exponent $x$. -/
  x : ℝ

/-- Standard power-coefficient parameters $(\mu_1, \dots, \mu_5, x)$ specified in Section II. -/
def slootwegStandardParams : SlootwegCpParams where
  μ₁ := 110.23
  μ₂ := 0.4234
  μ₃ := 0.00146
  μ₄ := 9.636
  μ₅ := 18.4
  x := 2.14

theorem slootwegStandardParams_def :
    slootwegStandardParams = ⟨110.23, 0.4234, 0.00146, 9.636, 18.4, 2.14⟩ := by
  unfold slootwegStandardParams; rfl

theorem slootwegStandardParams_μ₁ : slootwegStandardParams.μ₁ = 110.23 := by
  unfold slootwegStandardParams; rfl

theorem slootwegStandardParams_μ₂ : slootwegStandardParams.μ₂ = 0.4234 := by
  unfold slootwegStandardParams; rfl

theorem slootwegStandardParams_μ₃ : slootwegStandardParams.μ₃ = 0.00146 := by
  unfold slootwegStandardParams; rfl

theorem slootwegStandardParams_μ₄ : slootwegStandardParams.μ₄ = 9.636 := by
  unfold slootwegStandardParams; rfl

theorem slootwegStandardParams_μ₅ : slootwegStandardParams.μ₅ = 18.4 := by
  unfold slootwegStandardParams; rfl

theorem slootwegStandardParams_x : slootwegStandardParams.x = 2.14 := by
  unfold slootwegStandardParams; rfl

/-- Auxiliary rational function $\varphi(\lambda, \beta)$ in the power-coefficient model. -/
def slootwegPhi (lam beta : ℝ) : ℝ :=
  (beta ^ 3 + 6e-6 * beta - 3e-3 * lam + 1) /
    (-0.02 * beta ^ 4 + lam * beta ^ 3 - 0.02 * beta + lam)

theorem slootwegPhi_def (lam beta : ℝ) :
    slootwegPhi lam beta =
      (beta ^ 3 + 6e-6 * beta - 3e-3 * lam + 1) /
        (-0.02 * beta ^ 4 + lam * beta ^ 3 - 0.02 * beta + lam) := by
  unfold slootwegPhi; rfl

/-- Nonlinear rotor power coefficient $C_p(\lambda, \beta)$ as a function of tip-speed ratio
$\lambda$ and blade pitch angle $\beta$. -/
def powerCoeff (p : SlootwegCpParams) (lam beta : ℝ) : ℝ :=
  (p.μ₁ * slootwegPhi lam beta - p.μ₂ * beta - p.μ₃ * beta ^ p.x - p.μ₄) *
    Real.exp (-p.μ₅ * slootwegPhi lam beta)

theorem powerCoeff_def (p : SlootwegCpParams) (lam beta : ℝ) :
    powerCoeff p lam beta =
      (p.μ₁ * slootwegPhi lam beta - p.μ₂ * beta - p.μ₃ * beta ^ p.x - p.μ₄) *
        Real.exp (-p.μ₅ * slootwegPhi lam beta) := by
  unfold powerCoeff; rfl

/-- Aerodynamic power
$P_{\mathrm{aero}} = \frac{1}{2} \rho \pi R^2 C_p(\lambda, \beta) v_{\mathrm{wind}}^3$
captured by a rotor of radius $R$ in air of density $\rho$. -/
def aeroPower (ρ R cp vWind : ℝ) : ℝ :=
  (1 / 2) * ρ * Real.pi * R ^ 2 * cp * vWind ^ 3

theorem aeroPower_def (ρ R cp vWind : ℝ) :
    aeroPower ρ R cp vWind = (1 / 2) * ρ * Real.pi * R ^ 2 * cp * vWind ^ 3 := by
  unfold aeroPower; rfl

/-- Aerodynamic rotor torque $\tau_{\mathrm{aero}} = P_{\mathrm{aero}} / \omega_{\mathrm{rot}}$. -/
def aeroTorque (ρ R cp vWind ωRot : ℝ) : ℝ :=
  aeroPower ρ R cp vWind / ωRot

theorem aeroTorque_def (ρ R cp vWind ωRot : ℝ) :
    aeroTorque ρ R cp vWind ωRot = aeroPower ρ R cp vWind / ωRot := by
  unfold aeroTorque; rfl

/-- Expanded expression
$\tau_{\mathrm{aero}} = \frac{1}{2\omega_{\mathrm{rot}}} \rho \pi R^2 C_p v_{\mathrm{wind}}^3$
relating aerodynamic torque directly to rotor speed and wind speed. -/
theorem aeroTorque_eq (ρ R cp vWind ωRot : ℝ) :
    aeroTorque ρ R cp vWind ωRot =
      (1 / (2 * ωRot)) * ρ * Real.pi * R ^ 2 * cp * vWind ^ 3 := by
  unfold aeroTorque aeroPower
  ring

/-- Mechanical parameters of the two-mass rotor-gearbox-generator wind turbine drivetrain. -/
@[ext]
structure TwoMassTurbineParams where
  /-- Rotor moment of inertia $J_{\mathrm{rot}}$. -/
  JRot : ℝ
  /-- Generator moment of inertia $J_{\mathrm{gen}}$. -/
  JGen : ℝ
  /-- Rotor viscous damping coefficient $B_{\mathrm{rot}}$. -/
  BRot : ℝ
  /-- Generator viscous damping coefficient $B_{\mathrm{gen}}$. -/
  BGen : ℝ
  /-- Rotor shaft torsional stiffness $k_{\mathrm{rot}}$. -/
  kRot : ℝ
  /-- Generator shaft torsional stiffness $k_{\mathrm{gen}}$. -/
  kGen : ℝ
  /-- Gearbox speed/torque transmission ratio $\eta$. -/
  η : ℝ

/-- Equivalent single-mass drivetrain parameters $(J_t, B_t, k_t)$ referred to the low-speed
rotor shaft. -/
@[ext]
structure ReducedTurbineParams where
  /-- Total equivalent inertia $J_t$. -/
  Jt : ℝ
  /-- Total equivalent viscous damping $B_t$. -/
  Bt : ℝ
  /-- Total equivalent torsional stiffness $k_t$. -/
  kt : ℝ

/-- Reduction of two-mass drivetrain parameters to equivalent rotor-side parameters across a
gearbox of ratio $\eta$: $J_t = J_{\mathrm{rot}} + \eta^2 J_{\mathrm{gen}}$,
$B_t = B_{\mathrm{rot}} + \eta^2 B_{\mathrm{gen}}$, and
$k_t = k_{\mathrm{rot}} + \eta^2 k_{\mathrm{gen}}$. -/
def TwoMassTurbineParams.reduce (p : TwoMassTurbineParams) : ReducedTurbineParams where
  Jt := p.JRot + p.η ^ 2 * p.JGen
  Bt := p.BRot + p.η ^ 2 * p.BGen
  kt := p.kRot + p.η ^ 2 * p.kGen

theorem TwoMassTurbineParams.reduce_def (p : TwoMassTurbineParams) :
    p.reduce =
      ⟨p.JRot + p.η ^ 2 * p.JGen, p.BRot + p.η ^ 2 * p.BGen, p.kRot + p.η ^ 2 * p.kGen⟩ := by rfl

theorem TwoMassTurbineParams.reduce_Jt (p : TwoMassTurbineParams) :
    p.reduce.Jt = p.JRot + p.η ^ 2 * p.JGen := by rfl

theorem TwoMassTurbineParams.reduce_Bt (p : TwoMassTurbineParams) :
    p.reduce.Bt = p.BRot + p.η ^ 2 * p.BGen := by rfl

theorem TwoMassTurbineParams.reduce_kt (p : TwoMassTurbineParams) :
    p.reduce.kt = p.kRot + p.η ^ 2 * p.kGen := by rfl

/-- Exact reduction of the coupled two-mass rotor and generator differential equations across a
gearbox with ratio $\eta \ne 0$ to the single-mass rotational equation with referred generator
torque $\tau_{\mathrm{gen}} = \eta \tau_{\mathrm{elec}}$. -/
theorem two_mass_to_single_mass_reduction (p : TwoMassTurbineParams)
    (ωRot θRot ωGen θGen : ℝ → ℝ) (t dωRot dωGen τAero τLow τHigh τElec : ℝ)
    (hη : p.η ≠ 0)
    (hRotDeriv : HasDerivAt ωRot dωRot t)
    (hGenDeriv : HasDerivAt ωGen dωGen t)
    (hTorqueRatio : τHigh = τLow / p.η)
    (hSpeedRatio : ∀ τ, ωGen τ = p.η * ωRot τ)
    (hAngleRatio : θGen t = p.η * θRot t)
    (hRotDyn : p.JRot * dωRot = τAero - τLow - p.BRot * ωRot t - p.kRot * θRot t)
    (hGenDyn : p.JGen * dωGen = τHigh - τElec - p.BGen * ωGen t - p.kGen * θGen t) :
    p.reduce.Jt * dωRot =
      τAero - p.η * τElec - p.reduce.Bt * ωRot t - p.reduce.kt * θRot t := by
  have hScaledRot : HasDerivAt (fun τ ↦ p.η * ωRot τ) (p.η * dωRot) t :=
    hRotDeriv.const_mul p.η
  have hGenEq : (fun τ ↦ p.η * ωRot τ) = ωGen :=
    funext fun τ ↦ (hSpeedRatio τ).symm
  have hAccelRatio : dωGen = p.η * dωRot :=
    hGenDeriv.unique (hGenEq ▸ hScaledRot)
  have hTorqueScaled : p.η * τHigh = τLow := by
    rw [hTorqueRatio, mul_div_cancel₀ _ hη]
  have hGenScaled :
      p.η ^ 2 * p.JGen * dωRot =
        τLow - p.η * τElec - p.η ^ 2 * p.BGen * ωRot t - p.η ^ 2 * p.kGen * θRot t := by
    have hMul := congrArg (fun x ↦ p.η * x) hGenDyn
    rw [hAccelRatio, hSpeedRatio t, hAngleRatio] at hMul
    linarith [hTorqueScaled]
  rw [TwoMassTurbineParams.reduce_Jt, TwoMassTurbineParams.reduce_Bt,
    TwoMassTurbineParams.reduce_kt]
  linarith

/-- Counterexample showing that for $\eta = 2$, $k_{\mathrm{rot}} = 1$, $k_{\mathrm{gen}} = 1$, and
$\theta_{\mathrm{rot}} = 1$, the true reduced stiffness term
$(k_{\mathrm{rot}} + \eta^2 k_{\mathrm{gen}})\theta_{\mathrm{rot}} = 5$ differs from both printed
expressions $(k_{\mathrm{rot}} - \eta k_{\mathrm{gen}})\theta_{\mathrm{rot}} = -1$ and
$(k_{\mathrm{rot}} + \eta k_{\mathrm{gen}})\theta_{\mathrm{rot}} = 3$. -/
theorem two_mass_stiffness_erratum_counterexample :
    ∃ (p : TwoMassTurbineParams) (θRot : ℝ),
      0 < p.JRot ∧ 0 < p.JGen ∧ 0 < p.kRot ∧ 0 < p.kGen ∧ 0 < p.η ∧
      p.reduce.kt * θRot ≠ (p.kRot - p.η * p.kGen) * θRot ∧
        p.reduce.kt * θRot ≠ (p.kRot + p.η * p.kGen) * θRot := by
  refine ⟨⟨1, 1, 0, 0, 1, 1, 2⟩, 1, one_pos, one_pos, one_pos, one_pos, by norm_num, ?_, ?_⟩ <;>
    simp [TwoMassTurbineParams.reduce] <;> norm_num

/-- Single-mass rotor rotational dynamics with negligible shaft stiffness ($k_t = 0$) and lumped
external/parametric disturbance $d$:
$\dot{\omega}_{\mathrm{rot}} = \tau_{\mathrm{aero}}/J_t - (B_t/J_t)\omega_{\mathrm{rot}}$
$- \tau_{\mathrm{gen}}/J_t - d/J_t$. -/
theorem single_mass_lumped_dynamics (r : ReducedTurbineParams) (hJt : r.Jt ≠ 0) (hkt : r.kt = 0)
    (dωRot τAero ωRot τGen θRot d : ℝ)
    (hDyn : r.Jt * dωRot = τAero - τGen - r.Bt * ωRot - r.kt * θRot - d) :
    dωRot =
      (1 / r.Jt) * τAero - (r.Bt / r.Jt) * ωRot - (1 / r.Jt) * τGen - (1 / r.Jt) * d := by
  rw [hkt, zero_mul, sub_zero] at hDyn
  calc
    dωRot = (r.Jt * dωRot) / r.Jt := by
      rw [mul_div_cancel_left₀ _ hJt]
    _ = (τAero - τGen - r.Bt * ωRot - d) / r.Jt := by
      rw [hDyn]
    _ = (1 / r.Jt) * τAero - (r.Bt / r.Jt) * ωRot - (1 / r.Jt) * τGen - (1 / r.Jt) * d := by
      ring

/-- Optimal reference rotor angular speed
$\omega_{\mathrm{ref}} = \lambda^{\mathrm{optimal}} v_{\mathrm{wind}} / R$ for maximum aerodynamic
power extraction in Region 2. -/
def optimalRotorSpeed (lamOpt R vWind : ℝ) : ℝ :=
  lamOpt * vWind / R

theorem optimalRotorSpeed_def (lamOpt R vWind : ℝ) :
    optimalRotorSpeed lamOpt R vWind = lamOpt * vWind / R := by
  unfold optimalRotorSpeed; rfl

/-- Tracking $\omega_{\mathrm{rot}} = \omega_{\mathrm{ref}}$ maintains the tip-speed ratio at
$\lambda^{\mathrm{optimal}}$ for any nonzero wind speed $v_{\mathrm{wind}}$ and rotor radius $R$. -/
theorem tipSpeedRatio_optimalRotorSpeed (lamOpt R vWind : ℝ) (hR : R ≠ 0) (hv : vWind ≠ 0) :
    tipSpeedRatio R vWind (optimalRotorSpeed lamOpt R vWind) = lamOpt := by
  unfold tipSpeedRatio optimalRotorSpeed
  field_simp

/-- Zero-pitch power coefficient equality
$C_p(\lambda(\omega_{\mathrm{ref}}), 0) = C_p(\lambda^{\mathrm{optimal}}, 0)$ when the rotor
tracks the optimal reference speed. -/
theorem powerCoeff_at_optimalRotorSpeed (p : SlootwegCpParams) (lamOpt R vWind : ℝ)
    (hR : R ≠ 0) (hv : vWind ≠ 0) :
    powerCoeff p (tipSpeedRatio R vWind (optimalRotorSpeed lamOpt R vWind)) 0 =
      powerCoeff p lamOpt 0 := by
  rw [tipSpeedRatio_optimalRotorSpeed lamOpt R vWind hR hv]

/-- Simulation parameter set from Table I (`tab:param`): air density $\rho = 1.29$,
equivalent inertia $J_t = 1.5$, equivalent damping $B_t = 0$, rotor radius $R = 1.26$,
optimal tip-speed ratio $\lambda^{\mathrm{optimal}} = 6.9$, and $C_p^{\mathrm{optimal}} = 0.48$. -/
structure SimulationParams where
  /-- Air density $\rho$. -/
  ρ : ℝ
  /-- Equivalent inertia $J_t$. -/
  Jt : ℝ
  /-- Equivalent damping $B_t$. -/
  Bt : ℝ
  /-- Rotor radius $R$. -/
  R : ℝ
  /-- Optimal tip-speed ratio $\lambda^{\mathrm{optimal}}$. -/
  lamOpt : ℝ
  /-- Optimal power coefficient $C_p^{\mathrm{optimal}}$. -/
  cpOpt : ℝ

/-- Concrete simulation constants reported in Table I. -/
def tableOneParams : SimulationParams where
  ρ := 1.29
  Jt := 1.5
  Bt := 0
  R := 1.26
  lamOpt := 6.9
  cpOpt := 0.48

theorem tableOneParams_def :
    tableOneParams = ⟨1.29, 1.5, 0, 1.26, 6.9, 0.48⟩ := by
  unfold tableOneParams; rfl

theorem tableOneParams_Jt : tableOneParams.Jt = 1.5 := by
  unfold tableOneParams; rfl

theorem tableOneParams_ρ : tableOneParams.ρ = 1.29 := by
  unfold tableOneParams; rfl

theorem tableOneParams_Bt : tableOneParams.Bt = 0 := by
  unfold tableOneParams; rfl

theorem tableOneParams_R : tableOneParams.R = 1.26 := by
  unfold tableOneParams; rfl

theorem tableOneParams_lamOpt : tableOneParams.lamOpt = 6.9 := by
  unfold tableOneParams; rfl

theorem tableOneParams_cpOpt : tableOneParams.cpOpt = 0.48 := by
  unfold tableOneParams; rfl

/-- Energy capture efficiency
$E(t) = (\int_0^t \tau_{\mathrm{gen}}(\tau)\omega_{\mathrm{gen}}(\tau)\,d\tau) /$
$(\int_0^t P_{\mathrm{aero}}^{\mathrm{optimal}}(\tau)\,d\tau)$
measuring extracted generator energy relative to optimal available wind energy over $[0, t]$. -/
def energyCaptureEfficiency (ρ R cpOpt : ℝ)
    (τGen ωGen vWind : ℝ → ℝ) (t : ℝ) : ℝ :=
  (∫ τ in (0 : ℝ)..t, τGen τ * ωGen τ) /
    (∫ τ in (0 : ℝ)..t, aeroPower ρ R cpOpt (vWind τ))

theorem energyCaptureEfficiency_def (ρ R cpOpt : ℝ) (τGen ωGen vWind : ℝ → ℝ) (t : ℝ) :
    energyCaptureEfficiency ρ R cpOpt τGen ωGen vWind t =
      (∫ τ in (0 : ℝ)..t, τGen τ * ωGen τ) /
        (∫ τ in (0 : ℝ)..t, aeroPower ρ R cpOpt (vWind τ)) := by
  unfold energyCaptureEfficiency; rfl

end

end Papers.arxiv_2106_07022

end

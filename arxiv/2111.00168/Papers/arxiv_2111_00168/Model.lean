module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: H. O. Fatoyinbo, R. G. Brown, D. J. W.
   Simpson, B. van Brunt, "Pattern Formation in a Spatially-Extended Model of Pacemaker Dynamics
   in Smooth Muscle Cells", arXiv:2111.00168 (v1), https://arxiv.org/abs/2111.00168. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.ODE.PlanarEquilibrium
public import TauCeti.Analysis.SpecialFunctions.Hyperbolic

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Nondimensionalised Morris–Lecar Reaction–Diffusion Model for Smooth Muscle Cells

This module formalizes, under standard Lean axioms, the nondimensionalised two-variable
Morris–Lecar reaction–diffusion model for electrically coupled smooth muscle cells with zero
applied current, together with its concrete parameter regimes, channel steady-state and rate
calculus, planar reaction Jacobian, classical reaction–diffusion PDE formulations on bounded
no-flux domains and on the whole real line, initial perturbation functions, and spatial coordinate
rescaling equivalence across positive diffusion coefficients.

## Main declarations

* **Parameters and concrete regimes**:
  * `MorrisLecarParams`, `MorrisLecarParams.IsBiophysical`,
    `MorrisLecarParams.withPsi`, `MorrisLecarParams.withV1`, `MorrisLecarParams.withV3`.
  * `baselineParams`, `fig51aParams`, `fig51eParams`, `fig53aParams`, `fig53fParams`,
    `pulseParams`, `frontParams`, and their `IsBiophysical` proofs.
* **Channel steady-state and rate functions**:
  * `MorrisLecarParams.mInf`, `MorrisLecarParams.nInf`, `MorrisLecarParams.kRate`,
    half-activation evaluations, strict `(0, 1)` bounds, coercivity and reflection symmetry of
    `kRate`, strict monotonicity, asymptotic limits at `±∞`, `C^∞` regularity, and guarded
    `HasDerivAt` formulas.
* **Reaction kinetics, explicit partial derivatives, and Fréchet Jacobian**:
  * `MorrisLecarParams.voltageReaction`, `MorrisLecarParams.gateReaction`,
    `MorrisLecarParams.reactionVec`, `MorrisLecarParams.steadyCurrent`.
  * `MorrisLecarParams.fV`, `MorrisLecarParams.fN`, `MorrisLecarParams.gV`,
    `MorrisLecarParams.gN`, `MorrisLecarParams.reactionJacobian`,
    `MorrisLecarParams.hasFDerivAt_reactionVec`.
  * `MorrisLecarParams.IsSingleCellEquilibrium`, `MorrisLecarParams.IsLinearlyStableEquilibrium`.
* **Classical reaction–diffusion PDE, initial perturbations, and diffusivity scaling**:
  * `IsNoFluxBCOn`, `IsReactionDiffusionSolOn`, `IsWholeLineRDSol`.
  * `perturbedInitialV`, `gaussianPerturbation`, `linearPerturbation`.
  * `spatialScale`, `isNoFluxBCOn_rescale_iff`, `isWholeLineRDSol_rescale_iff`,
    `isReactionDiffusionSolOn_rescale_iff`.

## Source correspondence

- `BMB_II.tex`:
  - `\label{sec:2}`,
    `\label{eq:lambda}`: nondimensionalised reaction–diffusion equations, steady-state channel
    fractions $M_\infty(V)$, $N_\infty(V)$, potassium opening rate $\lambda(V)$, baseline
    parameter values, and no-flux boundary conditions on $[-L, L]$.
  - `\label{sec:4}`, `\label{eq:stabilitycriteria}`: single-cell equilibrium
    linear stability conditions $f_V + g_N < 0$, $f_V g_N - f_N g_V > 0$, and explicit formula
    for $g_N$.
  - `\label{sec:5}`, `\label{fig:SPT_psi}`: perturbed homogeneous
    initial conditions, Gaussian and linear perturbations, parameter sweeps, and linear spatial
    coordinate scaling of $D > 0$.
  - `\label{sec:6}`, `\label{sec:A1}`: general calcium reversal potential $\bar{v}_{\mathrm{Ca}}$
    in $f(V, N)$ (matching `\label{eq:dimless1}` at $\bar{v}_{\mathrm{Ca}} = 1$) and explicit
    partial derivatives $f_V, f_N, g_V, g_N$.

## Formalization Notes

None in this module.
-/

@[expose] public noncomputable section

open Filter Matrix Set Topology

namespace Papers.arxiv_2111_00168

/-! ### 1. Model Parameters and Concrete Biophysical Regimes -/

/-- Nondimensionalised parameters of the smooth muscle cell Morris–Lecar model: leak, potassium,
and calcium conductances `gL`, `gK`, `gCa`; reversal potentials `vL`, `vK`, `vCa`; channel
half-activation and slope parameters `v1`, `v2`, `v3`, `v4`; and potassium gating rate scale
`psi`. -/
@[ext]
structure MorrisLecarParams where
  /-- Nondimensionalised leak conductance. -/
  gL : ℝ
  /-- Nondimensionalised potassium conductance. -/
  gK : ℝ
  /-- Nondimensionalised calcium conductance. -/
  gCa : ℝ
  /-- Nondimensionalised leak reversal potential. -/
  vL : ℝ
  /-- Nondimensionalised potassium reversal potential. -/
  vK : ℝ
  /-- Nondimensionalised calcium reversal potential. -/
  vCa : ℝ
  /-- Potential at which calcium channels are half-activated. -/
  v1 : ℝ
  /-- Reciprocal slope scale for steady-state calcium activation. -/
  v2 : ℝ
  /-- Potential at which potassium channels are half-activated. -/
  v3 : ℝ
  /-- Reciprocal slope scale for steady-state potassium activation. -/
  v4 : ℝ
  /-- Rate constant for potassium channel opening kinetics. -/
  psi : ℝ

namespace MorrisLecarParams

/-- Biophysical positivity condition on `MorrisLecarParams`: strictly positive conductances
`gL`, `gK`, `gCa`, channel slope scales `v2`, `v4`, and potassium rate constant `psi`. -/
def IsBiophysical (p : MorrisLecarParams) : Prop :=
  0 < p.gL ∧ 0 < p.gK ∧ 0 < p.gCa ∧ 0 < p.v2 ∧ 0 < p.v4 ∧ 0 < p.psi

theorem isBiophysical_def (p : MorrisLecarParams) :
    p.IsBiophysical =
      (0 < p.gL ∧ 0 < p.gK ∧ 0 < p.gCa ∧ 0 < p.v2 ∧ 0 < p.v4 ∧ 0 < p.psi) := rfl

@[simp, grind =]
theorem isBiophysical_iff {p : MorrisLecarParams} :
    p.IsBiophysical ↔
      0 < p.gL ∧ 0 < p.gK ∧ 0 < p.gCa ∧ 0 < p.v2 ∧ 0 < p.v4 ∧ 0 < p.psi := Iff.rfl

theorem IsBiophysical.gL_pos {p : MorrisLecarParams} (hp : p.IsBiophysical) : 0 < p.gL := hp.1
theorem IsBiophysical.gK_pos {p : MorrisLecarParams} (hp : p.IsBiophysical) : 0 < p.gK := hp.2.1
theorem IsBiophysical.gCa_pos {p : MorrisLecarParams} (hp : p.IsBiophysical) : 0 < p.gCa :=
  hp.2.2.1
theorem IsBiophysical.v2_pos {p : MorrisLecarParams} (hp : p.IsBiophysical) : 0 < p.v2 :=
  hp.2.2.2.1
theorem IsBiophysical.v4_pos {p : MorrisLecarParams} (hp : p.IsBiophysical) : 0 < p.v4 :=
  hp.2.2.2.2.1
theorem IsBiophysical.psi_pos {p : MorrisLecarParams} (hp : p.IsBiophysical) : 0 < p.psi :=
  hp.2.2.2.2.2

theorem IsBiophysical.v2_ne_zero {p : MorrisLecarParams} (hp : p.IsBiophysical) : p.v2 ≠ 0 :=
  hp.v2_pos.ne'
theorem IsBiophysical.v4_ne_zero {p : MorrisLecarParams} (hp : p.IsBiophysical) : p.v4 ≠ 0 :=
  hp.v4_pos.ne'
theorem IsBiophysical.psi_ne_zero {p : MorrisLecarParams} (hp : p.IsBiophysical) : p.psi ≠ 0 :=
  hp.psi_pos.ne'

/-- Copy of `p` with the potassium rate scale `psi` replaced by `psi'`. -/
def withPsi (p : MorrisLecarParams) (psi' : ℝ) : MorrisLecarParams :=
  { p with psi := psi' }

theorem withPsi_def (p : MorrisLecarParams) (psi' : ℝ) :
    p.withPsi psi' = { p with psi := psi' } := rfl

@[simp] theorem withPsi_gL (p : MorrisLecarParams) (psi' : ℝ) : (p.withPsi psi').gL = p.gL := rfl
@[simp] theorem withPsi_gK (p : MorrisLecarParams) (psi' : ℝ) : (p.withPsi psi').gK = p.gK := rfl
@[simp] theorem withPsi_gCa (p : MorrisLecarParams) (psi' : ℝ) :
    (p.withPsi psi').gCa = p.gCa := rfl
@[simp] theorem withPsi_vL (p : MorrisLecarParams) (psi' : ℝ) : (p.withPsi psi').vL = p.vL := rfl
@[simp] theorem withPsi_vK (p : MorrisLecarParams) (psi' : ℝ) : (p.withPsi psi').vK = p.vK := rfl
@[simp] theorem withPsi_vCa (p : MorrisLecarParams) (psi' : ℝ) :
    (p.withPsi psi').vCa = p.vCa := rfl
@[simp] theorem withPsi_v1 (p : MorrisLecarParams) (psi' : ℝ) : (p.withPsi psi').v1 = p.v1 := rfl
@[simp] theorem withPsi_v2 (p : MorrisLecarParams) (psi' : ℝ) : (p.withPsi psi').v2 = p.v2 := rfl
@[simp] theorem withPsi_v3 (p : MorrisLecarParams) (psi' : ℝ) : (p.withPsi psi').v3 = p.v3 := rfl
@[simp] theorem withPsi_v4 (p : MorrisLecarParams) (psi' : ℝ) : (p.withPsi psi').v4 = p.v4 := rfl
@[simp] theorem withPsi_psi (p : MorrisLecarParams) (psi' : ℝ) : (p.withPsi psi').psi = psi' := rfl

/-- Updating `psi` to a positive value preserves `IsBiophysical`. -/
theorem IsBiophysical.withPsi {p : MorrisLecarParams} (hp : p.IsBiophysical) {psi' : ℝ}
    (hpsi : 0 < psi') : (p.withPsi psi').IsBiophysical :=
  ⟨hp.gL_pos, hp.gK_pos, hp.gCa_pos, hp.v2_pos, hp.v4_pos, hpsi⟩

/-- Copy of `p` with the calcium half-activation potential `v1` replaced by `v1'`. -/
def withV1 (p : MorrisLecarParams) (v1' : ℝ) : MorrisLecarParams :=
  { p with v1 := v1' }

theorem withV1_def (p : MorrisLecarParams) (v1' : ℝ) :
    p.withV1 v1' = { p with v1 := v1' } := rfl

@[simp] theorem withV1_gL (p : MorrisLecarParams) (v1' : ℝ) : (p.withV1 v1').gL = p.gL := rfl
@[simp] theorem withV1_gK (p : MorrisLecarParams) (v1' : ℝ) : (p.withV1 v1').gK = p.gK := rfl
@[simp] theorem withV1_gCa (p : MorrisLecarParams) (v1' : ℝ) : (p.withV1 v1').gCa = p.gCa := rfl
@[simp] theorem withV1_vL (p : MorrisLecarParams) (v1' : ℝ) : (p.withV1 v1').vL = p.vL := rfl
@[simp] theorem withV1_vK (p : MorrisLecarParams) (v1' : ℝ) : (p.withV1 v1').vK = p.vK := rfl
@[simp] theorem withV1_vCa (p : MorrisLecarParams) (v1' : ℝ) : (p.withV1 v1').vCa = p.vCa := rfl
@[simp] theorem withV1_v1 (p : MorrisLecarParams) (v1' : ℝ) : (p.withV1 v1').v1 = v1' := rfl
@[simp] theorem withV1_v2 (p : MorrisLecarParams) (v1' : ℝ) : (p.withV1 v1').v2 = p.v2 := rfl
@[simp] theorem withV1_v3 (p : MorrisLecarParams) (v1' : ℝ) : (p.withV1 v1').v3 = p.v3 := rfl
@[simp] theorem withV1_v4 (p : MorrisLecarParams) (v1' : ℝ) : (p.withV1 v1').v4 = p.v4 := rfl
@[simp] theorem withV1_psi (p : MorrisLecarParams) (v1' : ℝ) : (p.withV1 v1').psi = p.psi := rfl

/-- Updating `v1` preserves `IsBiophysical` unconditionally. -/
theorem IsBiophysical.withV1 {p : MorrisLecarParams} (hp : p.IsBiophysical) (v1' : ℝ) :
    (p.withV1 v1').IsBiophysical :=
  ⟨hp.gL_pos, hp.gK_pos, hp.gCa_pos, hp.v2_pos, hp.v4_pos, hp.psi_pos⟩

/-- Copy of `p` with the potassium half-activation potential `v3` replaced by `v3'`. -/
def withV3 (p : MorrisLecarParams) (v3' : ℝ) : MorrisLecarParams :=
  { p with v3 := v3' }

theorem withV3_def (p : MorrisLecarParams) (v3' : ℝ) :
    p.withV3 v3' = { p with v3 := v3' } := rfl

@[simp] theorem withV3_gL (p : MorrisLecarParams) (v3' : ℝ) : (p.withV3 v3').gL = p.gL := rfl
@[simp] theorem withV3_gK (p : MorrisLecarParams) (v3' : ℝ) : (p.withV3 v3').gK = p.gK := rfl
@[simp] theorem withV3_gCa (p : MorrisLecarParams) (v3' : ℝ) : (p.withV3 v3').gCa = p.gCa := rfl
@[simp] theorem withV3_vL (p : MorrisLecarParams) (v3' : ℝ) : (p.withV3 v3').vL = p.vL := rfl
@[simp] theorem withV3_vK (p : MorrisLecarParams) (v3' : ℝ) : (p.withV3 v3').vK = p.vK := rfl
@[simp] theorem withV3_vCa (p : MorrisLecarParams) (v3' : ℝ) : (p.withV3 v3').vCa = p.vCa := rfl
@[simp] theorem withV3_v1 (p : MorrisLecarParams) (v3' : ℝ) : (p.withV3 v3').v1 = p.v1 := rfl
@[simp] theorem withV3_v2 (p : MorrisLecarParams) (v3' : ℝ) : (p.withV3 v3').v2 = p.v2 := rfl
@[simp] theorem withV3_v3 (p : MorrisLecarParams) (v3' : ℝ) : (p.withV3 v3').v3 = v3' := rfl
@[simp] theorem withV3_v4 (p : MorrisLecarParams) (v3' : ℝ) : (p.withV3 v3').v4 = p.v4 := rfl
@[simp] theorem withV3_psi (p : MorrisLecarParams) (v3' : ℝ) : (p.withV3 v3').psi = p.psi := rfl

/-- Updating `v3` preserves `IsBiophysical` unconditionally. -/
theorem IsBiophysical.withV3 {p : MorrisLecarParams} (hp : p.IsBiophysical) (v3' : ℝ) :
    (p.withV3 v3').IsBiophysical :=
  ⟨hp.gL_pos, hp.gK_pos, hp.gCa_pos, hp.v2_pos, hp.v4_pos, hp.psi_pos⟩

end MorrisLecarParams

/-- Baseline nondimensionalised smooth muscle cell Morris–Lecar parameters:
`gL = 0.25`, `gK = 1`, `gCa = 0.4997`, `vL = -0.875`, `vK = -1.125`, `vCa = 1`,
`v1 = -0.2813`, `v2 = 0.3125`, `v3 = -0.1380`, `v4 = 0.1812`, `psi = 0.1665`. -/
def baselineParams : MorrisLecarParams where
  gL := 25 / 100
  gK := 1
  gCa := 4997 / 10000
  vL := -875 / 1000
  vK := -1125 / 1000
  vCa := 1
  v1 := -2813 / 10000
  v2 := 3125 / 10000
  v3 := -1380 / 10000
  v4 := 1812 / 10000
  psi := 1665 / 10000

@[simp] theorem baselineParams_gL : baselineParams.gL = 25 / 100 := rfl
@[simp] theorem baselineParams_gK : baselineParams.gK = 1 := rfl
@[simp] theorem baselineParams_gCa : baselineParams.gCa = 4997 / 10000 := rfl
@[simp] theorem baselineParams_vL : baselineParams.vL = -875 / 1000 := rfl
@[simp] theorem baselineParams_vK : baselineParams.vK = -1125 / 1000 := rfl
@[simp] theorem baselineParams_vCa : baselineParams.vCa = 1 := rfl
@[simp] theorem baselineParams_v1 : baselineParams.v1 = -2813 / 10000 := rfl
@[simp] theorem baselineParams_v2 : baselineParams.v2 = 3125 / 10000 := rfl
@[simp] theorem baselineParams_v3 : baselineParams.v3 = -1380 / 10000 := rfl
@[simp] theorem baselineParams_v4 : baselineParams.v4 = 1812 / 10000 := rfl
@[simp] theorem baselineParams_psi : baselineParams.psi = 1665 / 10000 := rfl

/-- The baseline Morris–Lecar parameter regime satisfies `IsBiophysical`. -/
theorem isBiophysical_baselineParams : baselineParams.IsBiophysical := by
  simp

/-- Low-`v1` stable upper-branch parameter regime (`v1 = -0.325`). -/
def fig51aParams : MorrisLecarParams := baselineParams.withV1 (-325 / 1000)

theorem fig51aParams_def : fig51aParams = baselineParams.withV1 (-325 / 1000) := rfl

theorem isBiophysical_fig51aParams : fig51aParams.IsBiophysical :=
  isBiophysical_baselineParams.withV1 _

/-- Post-SNIC three-equilibrium parameter regime (`v1 = -0.24`). -/
def fig51eParams : MorrisLecarParams := baselineParams.withV1 (-24 / 100)

theorem fig51eParams_def : fig51eParams = baselineParams.withV1 (-24 / 100) := rfl

theorem isBiophysical_fig51eParams : fig51eParams.IsBiophysical :=
  isBiophysical_baselineParams.withV1 _

/-- Low-`v3` stable equilibrium parameter regime (`v3 = -0.3462`). -/
def fig53aParams : MorrisLecarParams := baselineParams.withV3 (-3462 / 10000)

theorem fig53aParams_def : fig53aParams = baselineParams.withV3 (-3462 / 10000) := rfl

theorem isBiophysical_fig53aParams : fig53aParams.IsBiophysical :=
  isBiophysical_baselineParams.withV3 _

/-- High-`v3` post-Hopf stable equilibrium parameter regime (`v3 = -0.05565`). -/
def fig53fParams : MorrisLecarParams := baselineParams.withV3 (-5565 / 100000)

theorem fig53fParams_def : fig53fParams = baselineParams.withV3 (-5565 / 100000) := rfl

theorem isBiophysical_fig53fParams : fig53fParams.IsBiophysical :=
  isBiophysical_baselineParams.withV3 _

/-- Travelling-pulse parameter regime (`v1 = -0.24`, `psi = 0.1`). -/
def pulseParams : MorrisLecarParams := fig51eParams.withPsi (1 / 10)

theorem pulseParams_def : pulseParams = fig51eParams.withPsi (1 / 10) := rfl

theorem isBiophysical_pulseParams : pulseParams.IsBiophysical :=
  isBiophysical_fig51eParams.withPsi (by norm_num)

/-- Bistable travelling-front parameter regime (`v1 = -0.24`, `psi = 0.5`). -/
def frontParams : MorrisLecarParams := fig51eParams.withPsi (1 / 2)

theorem frontParams_def : frontParams = fig51eParams.withPsi (1 / 2) := rfl

theorem isBiophysical_frontParams : frontParams.IsBiophysical :=
  isBiophysical_fig51eParams.withPsi (by norm_num)

/-! ### 2. Channel Steady-State and Rate Functions -/

namespace MorrisLecarParams

/-- Steady-state open calcium channel fraction
$M_\infty(V) = \frac{1}{2}\bigl(1 + \tanh((V - v_1) / v_2)\bigr)$. -/
def mInf (p : MorrisLecarParams) (V : ℝ) : ℝ :=
  (1 / 2) * (1 + Real.tanh ((V - p.v1) / p.v2))

theorem mInf_def (p : MorrisLecarParams) (V : ℝ) :
    p.mInf V = (1 / 2) * (1 + Real.tanh ((V - p.v1) / p.v2)) := rfl

/-- Steady-state open potassium channel fraction
$N_\infty(V) = \frac{1}{2}\bigl(1 + \tanh((V - v_3) / v_4)\bigr)$. -/
def nInf (p : MorrisLecarParams) (V : ℝ) : ℝ :=
  (1 / 2) * (1 + Real.tanh ((V - p.v3) / p.v4))

theorem nInf_def (p : MorrisLecarParams) (V : ℝ) :
    p.nInf V = (1 / 2) * (1 + Real.tanh ((V - p.v3) / p.v4)) := rfl

/-- Voltage-dependent potassium channel opening rate
$\lambda(V) = \psi \cosh\bigl((V - v_3) / (2 v_4)\bigr)$. -/
def kRate (p : MorrisLecarParams) (V : ℝ) : ℝ :=
  p.psi * Real.cosh ((V - p.v3) / (2 * p.v4))

theorem kRate_def (p : MorrisLecarParams) (V : ℝ) :
    p.kRate V = p.psi * Real.cosh ((V - p.v3) / (2 * p.v4)) := rfl

@[simp] theorem mInf_withPsi (p : MorrisLecarParams) (psi' V : ℝ) :
    (p.withPsi psi').mInf V = p.mInf V := rfl

@[simp] theorem mInf_withV3 (p : MorrisLecarParams) (v3' V : ℝ) :
    (p.withV3 v3').mInf V = p.mInf V := rfl

@[simp] theorem nInf_withPsi (p : MorrisLecarParams) (psi' V : ℝ) :
    (p.withPsi psi').nInf V = p.nInf V := rfl

@[simp] theorem nInf_withV1 (p : MorrisLecarParams) (v1' V : ℝ) :
    (p.withV1 v1').nInf V = p.nInf V := rfl

@[simp] theorem kRate_withV1 (p : MorrisLecarParams) (v1' V : ℝ) :
    (p.withV1 v1').kRate V = p.kRate V := rfl

/-- At the half-activation potential `v1`, the calcium activation fraction equals `1 / 2`. -/
@[simp]
theorem mInf_v1 (p : MorrisLecarParams) : p.mInf p.v1 = 1 / 2 := by
  simp [mInf]

/-- At the half-activation potential `v3`, the potassium activation fraction equals `1 / 2`. -/
@[simp]
theorem nInf_v3 (p : MorrisLecarParams) : p.nInf p.v3 = 1 / 2 := by
  simp [nInf]

/-- At the half-activation potential `v3`, the potassium opening rate equals `psi`. -/
@[simp]
theorem kRate_v3 (p : MorrisLecarParams) : p.kRate p.v3 = p.psi := by
  simp [kRate]

/-- The steady-state calcium channel fraction is strictly positive for all voltages. -/
theorem mInf_pos (p : MorrisLecarParams) (V : ℝ) : 0 < p.mInf V := by
  have h := Real.neg_one_lt_tanh ((V - p.v1) / p.v2)
  rw [mInf_def]
  linarith

/-- The steady-state calcium channel fraction is strictly less than `1` for all voltages. -/
theorem mInf_lt_one (p : MorrisLecarParams) (V : ℝ) : p.mInf V < 1 := by
  have h := Real.tanh_lt_one ((V - p.v1) / p.v2)
  rw [mInf_def]
  linarith

/-- The steady-state calcium channel fraction lies in `Set.Ioo 0 1` for all voltages. -/
theorem mInf_mem_Ioo (p : MorrisLecarParams) (V : ℝ) : p.mInf V ∈ Set.Ioo 0 1 :=
  ⟨p.mInf_pos V, p.mInf_lt_one V⟩

/-- The steady-state potassium channel fraction is strictly positive for all voltages. -/
theorem nInf_pos (p : MorrisLecarParams) (V : ℝ) : 0 < p.nInf V := by
  have h := Real.neg_one_lt_tanh ((V - p.v3) / p.v4)
  rw [nInf_def]
  linarith

/-- The steady-state potassium channel fraction is strictly less than `1` for all voltages. -/
theorem nInf_lt_one (p : MorrisLecarParams) (V : ℝ) : p.nInf V < 1 := by
  have h := Real.tanh_lt_one ((V - p.v3) / p.v4)
  rw [nInf_def]
  linarith

/-- The steady-state potassium channel fraction lies in `Set.Ioo 0 1` for all voltages. -/
theorem nInf_mem_Ioo (p : MorrisLecarParams) (V : ℝ) : p.nInf V ∈ Set.Ioo 0 1 :=
  ⟨p.nInf_pos V, p.nInf_lt_one V⟩

/-- Coercivity lower bound `p.psi ≤ p.kRate V` when `0 ≤ p.psi`. -/
theorem psi_le_kRate {p : MorrisLecarParams} (hpsi : 0 ≤ p.psi) (V : ℝ) :
    p.psi ≤ p.kRate V := by
  rw [kRate_def]
  simpa only [mul_one] using
    mul_le_mul_of_nonneg_left (Real.one_le_cosh ((V - p.v3) / (2 * p.v4))) hpsi

/-- Strict positivity of the potassium opening rate when `0 < p.psi`. -/
theorem kRate_pos {p : MorrisLecarParams} (hpsi : 0 < p.psi) (V : ℝ) : 0 < p.kRate V :=
  mul_pos hpsi (Real.cosh_pos _)

/-- Nonvanishing of the potassium opening rate when `p.psi ≠ 0`. -/
theorem kRate_ne_zero {p : MorrisLecarParams} (hpsi : p.psi ≠ 0) (V : ℝ) : p.kRate V ≠ 0 :=
  mul_ne_zero hpsi (Real.cosh_pos _).ne'

/-- Even reflection symmetry of `kRate` across the half-activation potential `v3`. -/
theorem kRate_symm (p : MorrisLecarParams) (V : ℝ) :
    p.kRate (2 * p.v3 - V) = p.kRate V := by
  rw [kRate_def, kRate_def,
    show (2 * p.v3 - V - p.v3) / (2 * p.v4) = -((V - p.v3) / (2 * p.v4)) by ring, Real.cosh_neg]

/-- Odd-shifted reflection symmetry `mInf (2 * v1 - V) = 1 - mInf V` across `v1`. -/
theorem mInf_symm (p : MorrisLecarParams) (V : ℝ) :
    p.mInf (2 * p.v1 - V) = 1 - p.mInf V := by
  rw [mInf_def, mInf_def,
    show (2 * p.v1 - V - p.v1) / p.v2 = -((V - p.v1) / p.v2) by ring, Real.tanh_neg]
  ring

/-- Odd-shifted reflection symmetry `nInf (2 * v3 - V) = 1 - nInf V` across `v3`. -/
theorem nInf_symm (p : MorrisLecarParams) (V : ℝ) :
    p.nInf (2 * p.v3 - V) = 1 - p.nInf V := by
  rw [nInf_def, nInf_def,
    show (2 * p.v3 - V - p.v3) / p.v4 = -((V - p.v3) / p.v4) by ring, Real.tanh_neg]
  ring

/-- `mInf` is strictly increasing when `0 < p.v2`. -/
theorem strictMono_mInf {p : MorrisLecarParams} (hv2 : 0 < p.v2) : StrictMono p.mInf := by
  intro a b hab
  have h := Real.tanh_strictMono (div_lt_div_of_pos_right (sub_lt_sub_right hab p.v1) hv2)
  rw [mInf_def, mInf_def]
  linarith

/-- `nInf` is strictly increasing when `0 < p.v4`. -/
theorem strictMono_nInf {p : MorrisLecarParams} (hv4 : 0 < p.v4) : StrictMono p.nInf := by
  intro a b hab
  have h := Real.tanh_strictMono (div_lt_div_of_pos_right (sub_lt_sub_right hab p.v3) hv4)
  rw [nInf_def, nInf_def]
  linarith

private lemma tendsto_sub_div_atTop {a b : ℝ} (hb : 0 < b) :
    Tendsto (fun V : ℝ ↦ (V - a) / b) atTop atTop :=
  (tendsto_id.atTop_add tendsto_const_nhds).atTop_div_const hb

private lemma tendsto_sub_div_atBot {a b : ℝ} (hb : 0 < b) :
    Tendsto (fun V : ℝ ↦ (V - a) / b) atBot atBot := by
  have h : (fun V : ℝ ↦ (V - a) / b) = fun V ↦ -((-V + a) / b) := by ext V; ring
  rw [h]
  exact tendsto_neg_atTop_atBot.comp
    ((tendsto_neg_atBot_atTop.atTop_add tendsto_const_nhds).atTop_div_const hb)

/-- As `V → -∞`, `p.mInf V → 0` when `0 < p.v2`. -/
theorem tendsto_mInf_atBot {p : MorrisLecarParams} (hv2 : 0 < p.v2) :
    Tendsto p.mInf atBot (𝓝 0) := by
  have h : Tendsto (fun V : ℝ ↦ (1 / 2 : ℝ) * (1 + Real.tanh ((V - p.v1) / p.v2)))
      atBot (𝓝 ((1 / 2 : ℝ) * (1 + (-1)))) :=
    tendsto_const_nhds.mul (tendsto_const_nhds.add
      (Real.tendsto_tanh_atBot.comp (tendsto_sub_div_atBot (a := p.v1) hv2)))
  rw [funext p.mInf_def, show (0 : ℝ) = (1 / 2 : ℝ) * (1 + (-1)) by norm_num]
  exact h

/-- As `V → +∞`, `p.mInf V → 1` when `0 < p.v2`. -/
theorem tendsto_mInf_atTop {p : MorrisLecarParams} (hv2 : 0 < p.v2) :
    Tendsto p.mInf atTop (𝓝 1) := by
  have h : Tendsto (fun V : ℝ ↦ (1 / 2 : ℝ) * (1 + Real.tanh ((V - p.v1) / p.v2)))
      atTop (𝓝 ((1 / 2 : ℝ) * (1 + 1))) :=
    tendsto_const_nhds.mul (tendsto_const_nhds.add
      (Real.tendsto_tanh_atTop.comp (tendsto_sub_div_atTop (a := p.v1) hv2)))
  have h1 : 𝓝 (1 : ℝ) = 𝓝 ((1 / 2 : ℝ) * (1 + 1)) := by norm_num
  rw [funext p.mInf_def, h1]
  exact h

/-- As `V → -∞`, `p.nInf V → 0` when `0 < p.v4`. -/
theorem tendsto_nInf_atBot {p : MorrisLecarParams} (hv4 : 0 < p.v4) :
    Tendsto p.nInf atBot (𝓝 0) := by
  have h : Tendsto (fun V : ℝ ↦ (1 / 2 : ℝ) * (1 + Real.tanh ((V - p.v3) / p.v4)))
      atBot (𝓝 ((1 / 2 : ℝ) * (1 + (-1)))) :=
    tendsto_const_nhds.mul (tendsto_const_nhds.add
      (Real.tendsto_tanh_atBot.comp (tendsto_sub_div_atBot (a := p.v3) hv4)))
  have h0 : 𝓝 (0 : ℝ) = 𝓝 ((1 / 2 : ℝ) * (1 + (-1))) := by norm_num
  rw [funext p.nInf_def, h0]
  exact h

/-- As `V → +∞`, `p.nInf V → 1` when `0 < p.v4`. -/
theorem tendsto_nInf_atTop {p : MorrisLecarParams} (hv4 : 0 < p.v4) :
    Tendsto p.nInf atTop (𝓝 1) := by
  have h : Tendsto (fun V : ℝ ↦ (1 / 2 : ℝ) * (1 + Real.tanh ((V - p.v3) / p.v4)))
      atTop (𝓝 ((1 / 2 : ℝ) * (1 + 1))) :=
    tendsto_const_nhds.mul (tendsto_const_nhds.add
      (Real.tendsto_tanh_atTop.comp (tendsto_sub_div_atTop (a := p.v3) hv4)))
  have h1 : 𝓝 (1 : ℝ) = 𝓝 ((1 / 2 : ℝ) * (1 + 1)) := by norm_num
  rw [funext p.nInf_def, h1]
  exact h

/-- As `V → +∞`, `p.kRate V → +∞` when `0 < p.psi` and `p.v4 ≠ 0`. -/
theorem tendsto_kRate_atTop {p : MorrisLecarParams} (hpsi : 0 < p.psi) (hv4 : p.v4 ≠ 0) :
    Tendsto p.kRate atTop atTop := by
  have hcosh : Tendsto (fun V : ℝ ↦ Real.cosh ((V - p.v3) / (2 * p.v4))) atTop atTop := by
    rcases lt_or_gt_of_ne hv4 with hlt | hgt
    · have hlin : (fun V : ℝ ↦ Real.cosh ((V - p.v3) / (2 * p.v4))) =
          fun V ↦ Real.cosh (-((V - p.v3) / (-(2 * p.v4)))) := by
        ext V; congr 1; ring
      rw [hlin]
      exact Real.tendsto_cosh_atBot.comp
        (tendsto_neg_atTop_atBot.comp (tendsto_sub_div_atTop (by linarith)))
    · exact Real.tendsto_cosh_atTop.comp (tendsto_sub_div_atTop (by positivity))
  rw [funext p.kRate_def]
  exact hcosh.const_mul_atTop hpsi

/-- As `V → -∞`, `p.kRate V → +∞` when `0 < p.psi` and `p.v4 ≠ 0`. -/
theorem tendsto_kRate_atBot {p : MorrisLecarParams} (hpsi : 0 < p.psi) (hv4 : p.v4 ≠ 0) :
    Tendsto p.kRate atBot atTop := by
  have hsym : p.kRate = fun V ↦ p.kRate (2 * p.v3 - V) := funext fun V ↦ (p.kRate_symm V).symm
  rw [hsym]
  have hlin : Tendsto (fun V : ℝ ↦ 2 * p.v3 - V) atBot atTop := by
    simpa only [sub_eq_add_neg] using
      tendsto_const_nhds.add_atTop tendsto_neg_atBot_atTop
  exact (p.tendsto_kRate_atTop hpsi hv4).comp hlin

/-- Smoothness (`C^∞`) of the steady-state calcium activation function `mInf`. -/
@[fun_prop]
theorem contDiff_mInf (p : MorrisLecarParams) : ContDiff ℝ ⊤ p.mInf := by
  have h : p.mInf = fun V ↦ (1 / 2) * (1 + Real.tanh ((V - p.v1) * p.v2⁻¹)) := by
    ext V; simp [mInf_def, div_eq_mul_inv]
  rw [h]; fun_prop

/-- Smoothness (`C^∞`) of the steady-state potassium activation function `nInf`. -/
@[fun_prop]
theorem contDiff_nInf (p : MorrisLecarParams) : ContDiff ℝ ⊤ p.nInf := by
  have h : p.nInf = fun V ↦ (1 / 2) * (1 + Real.tanh ((V - p.v3) * p.v4⁻¹)) := by
    ext V; simp [nInf_def, div_eq_mul_inv]
  rw [h]; fun_prop

/-- Smoothness (`C^∞`) of the potassium opening rate `kRate`. -/
@[fun_prop]
theorem contDiff_kRate (p : MorrisLecarParams) : ContDiff ℝ ⊤ p.kRate := by
  have h : p.kRate = fun V ↦ p.psi * Real.cosh ((V - p.v3) * (2 * p.v4)⁻¹) := by
    ext V; simp [kRate_def, div_eq_mul_inv]
  rw [h]; fun_prop

private lemma hasDerivAt_sub_div_const (a : ℝ) {b : ℝ} (hb : b ≠ 0) (V : ℝ) :
    HasDerivAt (fun W : ℝ ↦ (W - a) / b) (1 / b) V := by
  have h := (((hasDerivAt_id V).sub_const a).div (hasDerivAt_const V b) hb).congr_of_eventuallyEq
    (Eventually.of_forall fun _ ↦ rfl)
  exact h.congr_deriv (by field_simp; ring)

/-- Guarded derivative of `mInf` when `p.v2 ≠ 0`:
$M_\infty'(V) = \frac{1}{2 v_2}\bigl(1 - \tanh^2((V - v_1) / v_2)\bigr)$. -/
theorem hasDerivAt_mInf {p : MorrisLecarParams} (hv2 : p.v2 ≠ 0) (V : ℝ) :
    HasDerivAt p.mInf ((1 / (2 * p.v2)) * (1 - Real.tanh ((V - p.v1) / p.v2) ^ 2)) V := by
  have ht := (Real.hasDerivAt_tanh ((V - p.v1) / p.v2)).comp V
    (hasDerivAt_sub_div_const p.v1 hv2 V)
  rw [← Real.one_sub_tanh_sq] at ht
  have hm := ((ht.const_add 1).const_mul (1 / 2)).congr_of_eventuallyEq
    (Eventually.of_forall fun W ↦ (p.mInf_def W).symm)
  exact hm.congr_deriv (by ring)

/-- Guarded `deriv` formula for `mInf` when `p.v2 ≠ 0`. -/
theorem deriv_mInf {p : MorrisLecarParams} (hv2 : p.v2 ≠ 0) (V : ℝ) :
    deriv p.mInf V = (1 / (2 * p.v2)) * (1 - Real.tanh ((V - p.v1) / p.v2) ^ 2) :=
  (p.hasDerivAt_mInf hv2 V).deriv

/-- Guarded derivative of `nInf` when `p.v4 ≠ 0`:
$N_\infty'(V) = \frac{1}{2 v_4}\bigl(1 - \tanh^2((V - v_3) / v_4)\bigr)$. -/
theorem hasDerivAt_nInf {p : MorrisLecarParams} (hv4 : p.v4 ≠ 0) (V : ℝ) :
    HasDerivAt p.nInf ((1 / (2 * p.v4)) * (1 - Real.tanh ((V - p.v3) / p.v4) ^ 2)) V := by
  have ht := (Real.hasDerivAt_tanh ((V - p.v3) / p.v4)).comp V
    (hasDerivAt_sub_div_const p.v3 hv4 V)
  rw [← Real.one_sub_tanh_sq] at ht
  have hn := ((ht.const_add 1).const_mul (1 / 2)).congr_of_eventuallyEq
    (Eventually.of_forall fun W ↦ (p.nInf_def W).symm)
  exact hn.congr_deriv (by ring)

/-- Guarded `deriv` formula for `nInf` when `p.v4 ≠ 0`. -/
theorem deriv_nInf {p : MorrisLecarParams} (hv4 : p.v4 ≠ 0) (V : ℝ) :
    deriv p.nInf V = (1 / (2 * p.v4)) * (1 - Real.tanh ((V - p.v3) / p.v4) ^ 2) :=
  (p.hasDerivAt_nInf hv4 V).deriv

/-- Guarded derivative of `kRate` when `p.v4 ≠ 0`:
$\lambda'(V) = \frac{\psi}{2 v_4}\sinh\bigl((V - v_3) / (2 v_4)\bigr)$. -/
theorem hasDerivAt_kRate {p : MorrisLecarParams} (hv4 : p.v4 ≠ 0) (V : ℝ) :
    HasDerivAt p.kRate ((p.psi / (2 * p.v4)) * Real.sinh ((V - p.v3) / (2 * p.v4))) V := by
  have hk := ((hasDerivAt_sub_div_const p.v3 (mul_ne_zero two_ne_zero hv4) V).cosh.const_mul
    p.psi).congr_of_eventuallyEq (Eventually.of_forall fun W ↦ (p.kRate_def W).symm)
  exact hk.congr_deriv (by ring)

/-- Guarded `deriv` formula for `kRate` when `p.v4 ≠ 0`. -/
theorem deriv_kRate {p : MorrisLecarParams} (hv4 : p.v4 ≠ 0) (V : ℝ) :
    deriv p.kRate V = (p.psi / (2 * p.v4)) * Real.sinh ((V - p.v3) / (2 * p.v4)) :=
  (p.hasDerivAt_kRate hv4 V).deriv

/-! ### 3. Reaction Kinetics, Explicit Partial Derivatives, and Fréchet Jacobian -/

/-- Membrane voltage ionic reaction term
$f(V, N) = -g_L(V - v_L) - g_K N (V - v_K) - g_{\mathrm{Ca}} M_\infty(V) (V - v_{\mathrm{Ca}})$. -/
def voltageReaction (p : MorrisLecarParams) (V N : ℝ) : ℝ :=
  -p.gL * (V - p.vL) - p.gK * N * (V - p.vK) - p.gCa * p.mInf V * (V - p.vCa)

theorem voltageReaction_def (p : MorrisLecarParams) (V N : ℝ) :
    p.voltageReaction V N =
      -p.gL * (V - p.vL) - p.gK * N * (V - p.vK) - p.gCa * p.mInf V * (V - p.vCa) := rfl

/-- When `p.vCa = 1`, `voltageReaction` matches the nondimensionalised voltage reaction with unit
calcium reversal potential. -/
theorem voltageReaction_of_vCa_eq_one {p : MorrisLecarParams} (hvCa : p.vCa = 1) (V N : ℝ) :
    p.voltageReaction V N =
      -p.gL * (V - p.vL) - p.gK * N * (V - p.vK) - p.gCa * p.mInf V * (V - 1) := by
  rw [voltageReaction_def, hvCa]

@[simp] theorem voltageReaction_withPsi (p : MorrisLecarParams) (psi' V N : ℝ) :
    (p.withPsi psi').voltageReaction V N = p.voltageReaction V N := rfl

@[simp] theorem voltageReaction_withV3 (p : MorrisLecarParams) (v3' V N : ℝ) :
    (p.withV3 v3').voltageReaction V N = p.voltageReaction V N := rfl

/-- Potassium channel gating reaction term $g(V, N) = \lambda(V)\bigl(N_\infty(V) - N\bigr)$. -/
def gateReaction (p : MorrisLecarParams) (V N : ℝ) : ℝ :=
  p.kRate V * (p.nInf V - N)

theorem gateReaction_def (p : MorrisLecarParams) (V N : ℝ) :
    p.gateReaction V N = p.kRate V * (p.nInf V - N) := rfl

@[simp] theorem gateReaction_nInf (p : MorrisLecarParams) (V : ℝ) :
    p.gateReaction V (p.nInf V) = 0 := by
  simp [gateReaction_def]

@[simp] theorem gateReaction_withV1 (p : MorrisLecarParams) (v1' V N : ℝ) :
    (p.withV1 v1').gateReaction V N = p.gateReaction V N := rfl

theorem gateReaction_eq_zero_iff {p : MorrisLecarParams} (hpsi : p.psi ≠ 0) {V N : ℝ} :
    p.gateReaction V N = 0 ↔ N = p.nInf V := by
  rw [gateReaction_def, mul_eq_zero, or_iff_right (p.kRate_ne_zero hpsi V), sub_eq_zero, eq_comm]

/-- Planar Morris–Lecar reaction vector field `(V, N) ↦ (voltageReaction V N, gateReaction V N)`. -/
def reactionVec (p : MorrisLecarParams) (u : ℝ × ℝ) : ℝ × ℝ :=
  (p.voltageReaction u.1 u.2, p.gateReaction u.1 u.2)

theorem reactionVec_def (p : MorrisLecarParams) (u : ℝ × ℝ) :
    p.reactionVec u = (p.voltageReaction u.1 u.2, p.gateReaction u.1 u.2) := rfl

@[simp, grind =]
theorem reactionVec_apply (p : MorrisLecarParams) (V N : ℝ) :
    p.reactionVec (V, N) = (p.voltageReaction V N, p.gateReaction V N) := rfl

@[simp] theorem reactionVec_fst (p : MorrisLecarParams) (u : ℝ × ℝ) :
    (p.reactionVec u).1 = p.voltageReaction u.1 u.2 := rfl

@[simp] theorem reactionVec_snd (p : MorrisLecarParams) (u : ℝ × ℝ) :
    (p.reactionVec u).2 = p.gateReaction u.1 u.2 := rfl

/-- Explicit partial derivative $\partial f / \partial V$ of `voltageReaction` with respect to
`V`. -/
def fV (p : MorrisLecarParams) (V N : ℝ) : ℝ :=
  -p.gL - p.gK * N -
    (p.gCa / (2 * p.v2)) * (1 - Real.tanh ((V - p.v1) / p.v2) ^ 2) * (V - p.vCa) -
    (p.gCa / 2) * (1 + Real.tanh ((V - p.v1) / p.v2))

theorem fV_def (p : MorrisLecarParams) (V N : ℝ) :
    p.fV V N =
      -p.gL - p.gK * N -
        (p.gCa / (2 * p.v2)) * (1 - Real.tanh ((V - p.v1) / p.v2) ^ 2) * (V - p.vCa) -
        (p.gCa / 2) * (1 + Real.tanh ((V - p.v1) / p.v2)) := rfl

/-- Explicit partial derivative $\partial f / \partial N = -g_K (V - v_K)$ of `voltageReaction`
with respect to `N`. -/
def fN (p : MorrisLecarParams) (V : ℝ) : ℝ :=
  -p.gK * (V - p.vK)

theorem fN_def (p : MorrisLecarParams) (V : ℝ) :
    p.fN V = -p.gK * (V - p.vK) := rfl

/-- Explicit partial derivative $\partial g / \partial V$ of `gateReaction` with respect to `V`. -/
def gV (p : MorrisLecarParams) (V N : ℝ) : ℝ :=
  (p.psi / (2 * p.v4)) *
      (((1 / 2) * (1 + Real.tanh ((V - p.v3) / p.v4)) - N) *
        Real.sinh ((V - p.v3) / (2 * p.v4))) +
    (p.psi / (2 * p.v4)) *
      (Real.cosh ((V - p.v3) / (2 * p.v4)) * (1 - Real.tanh ((V - p.v3) / p.v4) ^ 2))

theorem gV_def (p : MorrisLecarParams) (V N : ℝ) :
    p.gV V N =
      (p.psi / (2 * p.v4)) *
          (((1 / 2) * (1 + Real.tanh ((V - p.v3) / p.v4)) - N) *
            Real.sinh ((V - p.v3) / (2 * p.v4))) +
        (p.psi / (2 * p.v4)) *
          (Real.cosh ((V - p.v3) / (2 * p.v4)) * (1 - Real.tanh ((V - p.v3) / p.v4) ^ 2)) := rfl

/-- Along the potassium nullcline `N = p.nInf V`, the first term of `gV` vanishes. -/
theorem gV_of_eq_nInf {p : MorrisLecarParams} {V N : ℝ} (hN : N = p.nInf V) :
    p.gV V N =
      (p.psi / (2 * p.v4)) *
        (Real.cosh ((V - p.v3) / (2 * p.v4)) * (1 - Real.tanh ((V - p.v3) / p.v4) ^ 2)) := by
  subst hN
  simp [gV_def, nInf_def]

@[simp]
theorem gV_nInf (p : MorrisLecarParams) (V : ℝ) :
    p.gV V (p.nInf V) =
      (p.psi / (2 * p.v4)) *
        (Real.cosh ((V - p.v3) / (2 * p.v4)) * (1 - Real.tanh ((V - p.v3) / p.v4) ^ 2)) :=
  p.gV_of_eq_nInf rfl

/-- Along the potassium nullcline `N = p.nInf V`, `gV` is strictly positive whenever `0 < p.psi`
and `0 < p.v4`. -/
theorem gV_nInf_pos {p : MorrisLecarParams} (hpsi : 0 < p.psi) (hv4 : 0 < p.v4) (V : ℝ) :
    0 < p.gV V (p.nInf V) := by
  rw [gV_nInf, Real.one_sub_tanh_sq]
  positivity

/-- Explicit partial derivative $\partial g / \partial N = -\psi \cosh((V - v_3) / (2 v_4))$ of
`gateReaction` with respect to `N`. -/
def gN (p : MorrisLecarParams) (V : ℝ) : ℝ :=
  -p.psi * Real.cosh ((V - p.v3) / (2 * p.v4))

theorem gN_def (p : MorrisLecarParams) (V : ℝ) :
    p.gN V = -p.psi * Real.cosh ((V - p.v3) / (2 * p.v4)) := rfl

/-- `gN` is the negation of `kRate`. -/
theorem gN_eq_neg_kRate (p : MorrisLecarParams) (V : ℝ) :
    p.gN V = -p.kRate V := by
  rw [gN_def, kRate_def, neg_mul]

/-- `gN V` is strictly negative for all `V` whenever `0 < p.psi`. -/
theorem gN_neg {p : MorrisLecarParams} (hpsi : 0 < p.psi) (V : ℝ) :
    p.gN V < 0 := by
  rw [gN_eq_neg_kRate]
  exact neg_neg_of_pos (p.kRate_pos hpsi V)

/-- Partial derivative of `voltageReaction` in `V` when `p.v2 ≠ 0`. -/
theorem hasDerivAt_voltageReaction_left {p : MorrisLecarParams} (hv2 : p.v2 ≠ 0) (V N : ℝ) :
    HasDerivAt (fun W ↦ p.voltageReaction W N) (p.fV V N) V := by
  have h1 : HasDerivAt (fun W ↦ -p.gL * (W - p.vL)) (-p.gL * 1) V :=
    ((hasDerivAt_id V).sub_const p.vL).const_mul (-p.gL)
  have h2 : HasDerivAt (fun W ↦ p.gK * N * (W - p.vK)) (p.gK * N * 1) V :=
    ((hasDerivAt_id V).sub_const p.vK).const_mul (p.gK * N)
  have h3 := ((p.hasDerivAt_mInf hv2 V).const_mul p.gCa).mul ((hasDerivAt_id V).sub_const p.vCa)
  have hsub := (h1.sub h2).sub h3
  refine (hsub.congr_of_eventuallyEq (Eventually.of_forall fun W ↦ rfl)).congr_deriv ?_
  rw [fV_def, mInf_def, id_eq]
  ring

/-- Partial derivative of `voltageReaction` in `N`. -/
theorem hasDerivAt_voltageReaction_right (p : MorrisLecarParams) (V N : ℝ) :
    HasDerivAt (fun M ↦ p.voltageReaction V M) (p.fN V) N := by
  have hM : HasDerivAt (fun M ↦ p.gK * M * (V - p.vK)) (p.gK * 1 * (V - p.vK)) N :=
    ((hasDerivAt_id N).const_mul p.gK).mul_const (V - p.vK)
  have hsub := ((hasDerivAt_const N (-p.gL * (V - p.vL))).sub hM).sub_const
    (p.gCa * p.mInf V * (V - p.vCa))
  refine (hsub.congr_of_eventuallyEq (Eventually.of_forall fun M ↦ rfl)).congr_deriv ?_
  rw [fN_def]
  ring

/-- Partial derivative of `gateReaction` in `V` when `p.v4 ≠ 0`. -/
theorem hasDerivAt_gateReaction_left {p : MorrisLecarParams} (hv4 : p.v4 ≠ 0) (V N : ℝ) :
    HasDerivAt (fun W ↦ p.gateReaction W N) (p.gV V N) V := by
  have hmul := (p.hasDerivAt_kRate hv4 V).mul ((p.hasDerivAt_nInf hv4 V).sub_const N)
  refine (hmul.congr_of_eventuallyEq (Eventually.of_forall fun W ↦ rfl)).congr_deriv ?_
  rw [gV_def, nInf_def, kRate_def]
  ring

/-- Partial derivative of `gateReaction` in `N`. -/
theorem hasDerivAt_gateReaction_right (p : MorrisLecarParams) (V N : ℝ) :
    HasDerivAt (fun M ↦ p.gateReaction V M) (p.gN V) N := by
  have hmul := ((hasDerivAt_const N (p.nInf V)).sub (hasDerivAt_id N)).const_mul (p.kRate V)
  refine (hmul.congr_of_eventuallyEq (Eventually.of_forall fun M ↦ rfl)).congr_deriv ?_
  rw [gN_def, kRate_def]
  ring

/-- Smoothness (`C^∞`) of the planar Morris–Lecar vector field `reactionVec`. -/
@[fun_prop]
theorem contDiff_reactionVec (p : MorrisLecarParams) : ContDiff ℝ ⊤ p.reactionVec := by
  have hV : ContDiff ℝ ⊤ (fun u : ℝ × ℝ ↦ p.voltageReaction u.1 u.2) := by
    have hm : ContDiff ℝ ⊤ (fun u : ℝ × ℝ ↦ p.mInf u.1) := p.contDiff_mInf.comp contDiff_fst
    change ContDiff ℝ ⊤ (fun u : ℝ × ℝ ↦
      -p.gL * (u.1 - p.vL) - p.gK * u.2 * (u.1 - p.vK) - p.gCa * p.mInf u.1 * (u.1 - p.vCa))
    fun_prop
  have hN : ContDiff ℝ ⊤ (fun u : ℝ × ℝ ↦ p.gateReaction u.1 u.2) := by
    have hk : ContDiff ℝ ⊤ (fun u : ℝ × ℝ ↦ p.kRate u.1) := p.contDiff_kRate.comp contDiff_fst
    have hn : ContDiff ℝ ⊤ (fun u : ℝ × ℝ ↦ p.nInf u.1) := p.contDiff_nInf.comp contDiff_fst
    change ContDiff ℝ ⊤ (fun u : ℝ × ℝ ↦ p.kRate u.1 * (p.nInf u.1 - u.2))
    fun_prop
  exact hV.prodMk hN

/-- Planar `2 × 2` Jacobian matrix of `reactionVec` at `(V, N)`. -/
def reactionJacobian (p : MorrisLecarParams) (V N : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of ![![p.fV V N, p.fN V], ![p.gV V N, p.gN V]]

theorem reactionJacobian_def (p : MorrisLecarParams) (V N : ℝ) :
    p.reactionJacobian V N = Matrix.of ![![p.fV V N, p.fN V], ![p.gV V N, p.gN V]] := rfl

@[simp] theorem reactionJacobian_apply_zero_zero (p : MorrisLecarParams) (V N : ℝ) :
    p.reactionJacobian V N 0 0 = p.fV V N := rfl

@[simp] theorem reactionJacobian_apply_zero_one (p : MorrisLecarParams) (V N : ℝ) :
    p.reactionJacobian V N 0 1 = p.fN V := rfl

@[simp] theorem reactionJacobian_apply_one_zero (p : MorrisLecarParams) (V N : ℝ) :
    p.reactionJacobian V N 1 0 = p.gV V N := rfl

@[simp] theorem reactionJacobian_apply_one_one (p : MorrisLecarParams) (V N : ℝ) :
    p.reactionJacobian V N 1 1 = p.gN V := rfl

@[simp] theorem trace_reactionJacobian (p : MorrisLecarParams) (V N : ℝ) :
    (p.reactionJacobian V N).trace = p.fV V N + p.gN V := by
  simp [Matrix.trace_fin_two]

@[simp] theorem det_reactionJacobian (p : MorrisLecarParams) (V N : ℝ) :
    (p.reactionJacobian V N).det = p.fV V N * p.gN V - p.fN V * p.gV V N := by
  simp [Matrix.det_fin_two]

/-- Fréchet derivative of `reactionVec` at `(V, N)` when `p.v2 ≠ 0` and `p.v4 ≠ 0`. -/
theorem hasFDerivAt_reactionVec {p : MorrisLecarParams} (hv2 : p.v2 ≠ 0) (hv4 : p.v4 ≠ 0)
    (V N : ℝ) :
    HasFDerivAt p.reactionVec (ODE.prodMatrixCLM (p.reactionJacobian V N)) (V, N) := by
  have hfst : HasFDerivAt Prod.fst (ContinuousLinearMap.fst ℝ ℝ ℝ) (V, N) := hasFDerivAt_fst
  have hsnd : HasFDerivAt Prod.snd (ContinuousLinearMap.snd ℝ ℝ ℝ) (V, N) := hasFDerivAt_snd
  have hm := (p.hasDerivAt_mInf hv2 V).comp_hasFDerivAt (V, N) hfst
  have hn := (p.hasDerivAt_nInf hv4 V).comp_hasFDerivAt (V, N) hfst
  have hk := (p.hasDerivAt_kRate hv4 V).comp_hasFDerivAt (V, N) hfst
  have hf1 := (hfst.sub_const p.vL).const_mul (-p.gL)
  have hf2 := (hsnd.const_mul p.gK).mul (hfst.sub_const p.vK)
  have hf3 := (hm.const_mul p.gCa).mul (hfst.sub_const p.vCa)
  have hf := (hf1.sub hf2).sub hf3
  have hg := hk.mul (hn.sub hsnd)
  refine (hf.prodMk hg).congr_fderiv (ContinuousLinearMap.ext fun u ↦ ?_)
  ext
  · simp only [ContinuousLinearMap.prod_apply, sub_apply, add_apply, smul_apply,
      ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', ODE.prodMatrixCLM_apply,
      reactionJacobian_apply_zero_zero, reactionJacobian_apply_zero_one, smul_eq_mul,
      Function.comp_apply, Pi.sub_apply, fV_def, fN_def, mInf_def]
    ring
  · simp only [ContinuousLinearMap.prod_apply, sub_apply, add_apply, smul_apply,
      ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', ODE.prodMatrixCLM_apply,
      reactionJacobian_apply_one_zero, reactionJacobian_apply_one_one, smul_eq_mul,
      Function.comp_apply, Pi.sub_apply, gV_def, gN_def, nInf_def, kRate_def]
    ring

/-- Steady-state ionic reaction function `I_ss(V) = voltageReaction V (nInf V)` obtained by
eliminating `N = nInf V` along the potassium nullcline. -/
def steadyCurrent (p : MorrisLecarParams) (V : ℝ) : ℝ :=
  p.voltageReaction V (p.nInf V)

theorem steadyCurrent_def (p : MorrisLecarParams) (V : ℝ) :
    p.steadyCurrent V = p.voltageReaction V (p.nInf V) := rfl

@[simp] theorem steadyCurrent_withPsi (p : MorrisLecarParams) (psi' V : ℝ) :
    (p.withPsi psi').steadyCurrent V = p.steadyCurrent V := rfl

/-- Smoothness (`C^∞`) of `steadyCurrent`. -/
@[fun_prop]
theorem contDiff_steadyCurrent (p : MorrisLecarParams) : ContDiff ℝ ⊤ p.steadyCurrent := by
  have h : p.steadyCurrent = fun V ↦ (p.reactionVec (V, p.nInf V)).1 := rfl
  rw [h]
  exact contDiff_fst.comp (p.contDiff_reactionVec.comp (contDiff_id.prodMk p.contDiff_nInf))

/-- Derivative of `steadyCurrent` via the chain rule along `(V, nInf V)` when `p.v2 ≠ 0` and
`p.v4 ≠ 0`. -/
theorem hasDerivAt_steadyCurrent {p : MorrisLecarParams} (hv2 : p.v2 ≠ 0) (hv4 : p.v4 ≠ 0)
    (V : ℝ) :
    HasDerivAt p.steadyCurrent
      (p.fV V (p.nInf V) +
        p.fN V * ((1 / (2 * p.v4)) * (1 - Real.tanh ((V - p.v3) / p.v4) ^ 2))) V := by
  have hcurve : HasDerivAt (fun W : ℝ ↦ (W, p.nInf W))
      (1, (1 / (2 * p.v4)) * (1 - Real.tanh ((V - p.v3) / p.v4) ^ 2)) V :=
    (hasDerivAt_id V).prodMk (p.hasDerivAt_nInf hv4 V)
  have hvec := (p.hasFDerivAt_reactionVec hv2 hv4 V (p.nInf V)).comp_hasDerivAt V hcurve
  have hfst := (hasFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ)).comp_hasDerivAt V hvec
  refine (hfst.congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)).congr_deriv ?_
  simp only [ODE.prodMatrixCLM_apply, reactionJacobian_apply_zero_zero,
    reactionJacobian_apply_zero_one, ContinuousLinearMap.coe_fst']
  ring

/-- Along the potassium nullcline `N = p.nInf V`, the determinant of `reactionJacobian` factors as
`-kRate V` times the derivative expression of `steadyCurrent`. -/
theorem det_reactionJacobian_nInf (p : MorrisLecarParams) (V : ℝ) :
    (p.reactionJacobian V (p.nInf V)).det =
      -p.kRate V *
        (p.fV V (p.nInf V) +
          p.fN V * ((1 / (2 * p.v4)) * (1 - Real.tanh ((V - p.v3) / p.v4) ^ 2))) := by
  rw [det_reactionJacobian, gN_eq_neg_kRate, gV_nInf, kRate_def]
  ring

/-- `(V, N)` is an equilibrium of the single-cell (diffusionless) Morris–Lecar system if both
`voltageReaction V N = 0` and `gateReaction V N = 0`. -/
def IsSingleCellEquilibrium (p : MorrisLecarParams) (V N : ℝ) : Prop :=
  p.voltageReaction V N = 0 ∧ p.gateReaction V N = 0

theorem isSingleCellEquilibrium_def (p : MorrisLecarParams) (V N : ℝ) :
    p.IsSingleCellEquilibrium V N =
      (p.voltageReaction V N = 0 ∧ p.gateReaction V N = 0) := rfl

@[simp, grind =]
theorem isSingleCellEquilibrium_iff {p : MorrisLecarParams} {V N : ℝ} :
    p.IsSingleCellEquilibrium V N ↔
      p.voltageReaction V N = 0 ∧ p.gateReaction V N = 0 := Iff.rfl

/-- `(V, N)` is a single-cell equilibrium if and only if `p.reactionVec (V, N) = 0`. -/
theorem isSingleCellEquilibrium_iff_reactionVec_eq_zero {p : MorrisLecarParams} {V N : ℝ} :
    p.IsSingleCellEquilibrium V N ↔ p.reactionVec (V, N) = 0 := by
  rw [isSingleCellEquilibrium_iff, reactionVec_apply, Prod.ext_iff, Prod.fst_zero, Prod.snd_zero]

/-- When `p.psi ≠ 0`, `(V, N)` is a single-cell equilibrium if and only if `steadyCurrent V = 0`
and `N = p.nInf V`. -/
theorem isSingleCellEquilibrium_iff_steadyCurrent_eq_zero {p : MorrisLecarParams}
    (hpsi : p.psi ≠ 0) {V N : ℝ} :
    p.IsSingleCellEquilibrium V N ↔ p.steadyCurrent V = 0 ∧ N = p.nInf V := by
  rw [isSingleCellEquilibrium_iff, p.gateReaction_eq_zero_iff hpsi]
  exact ⟨fun ⟨hf, hN⟩ ↦ ⟨by rwa [steadyCurrent_def, ← hN], hN⟩,
    fun ⟨hf, hN⟩ ↦ ⟨by rwa [hN, ← steadyCurrent_def], hN⟩⟩

/-- `(V, N)` is a linearly stable single-cell equilibrium if it is an equilibrium whose planar
Jacobian satisfies the Hurwitz trace-determinant inequalities `fV + gN < 0` and
`0 < fV * gN - fN * gV`. -/
def IsLinearlyStableEquilibrium (p : MorrisLecarParams) (V N : ℝ) : Prop :=
  p.IsSingleCellEquilibrium V N ∧
    p.fV V N + p.gN V < 0 ∧
    0 < p.fV V N * p.gN V - p.fN V * p.gV V N

theorem isLinearlyStableEquilibrium_def (p : MorrisLecarParams) (V N : ℝ) :
    p.IsLinearlyStableEquilibrium V N =
      (p.IsSingleCellEquilibrium V N ∧
        p.fV V N + p.gN V < 0 ∧
        0 < p.fV V N * p.gN V - p.fN V * p.gV V N) := rfl

@[simp, grind =]
theorem isLinearlyStableEquilibrium_iff {p : MorrisLecarParams} {V N : ℝ} :
    p.IsLinearlyStableEquilibrium V N ↔
      p.IsSingleCellEquilibrium V N ∧
        p.fV V N + p.gN V < 0 ∧
        0 < p.fV V N * p.gN V - p.fN V * p.gV V N := Iff.rfl

theorem isLinearlyStableEquilibrium_iff_trace_det {p : MorrisLecarParams} {V N : ℝ} :
    p.IsLinearlyStableEquilibrium V N ↔
      p.IsSingleCellEquilibrium V N ∧
        (p.reactionJacobian V N).trace < 0 ∧
        0 < (p.reactionJacobian V N).det := by
  simp

theorem IsLinearlyStableEquilibrium.isSingleCellEquilibrium {p : MorrisLecarParams} {V N : ℝ}
    (h : p.IsLinearlyStableEquilibrium V N) : p.IsSingleCellEquilibrium V N := h.1

theorem IsLinearlyStableEquilibrium.trace_neg {p : MorrisLecarParams} {V N : ℝ}
    (h : p.IsLinearlyStableEquilibrium V N) : p.fV V N + p.gN V < 0 := h.2.1

theorem IsLinearlyStableEquilibrium.det_pos {p : MorrisLecarParams} {V N : ℝ}
    (h : p.IsLinearlyStableEquilibrium V N) : 0 < p.fV V N * p.gN V - p.fN V * p.gV V N := h.2.2

end MorrisLecarParams

/-! ### 4. Classical Reaction–Diffusion PDE, Perturbations, and Diffusivity Rescaling -/

/-- Homogeneous Neumann (no-flux) spatial boundary conditions on `[-L, L]` over time set `I`:
`0 < L` and at every `τ ∈ I` the spatial slice `X ↦ V X τ` has zero spatial derivative at both
endpoints `-L` and `L`. -/
def IsNoFluxBCOn (L : ℝ) (I : Set ℝ) (V : ℝ → ℝ → ℝ) : Prop :=
  0 < L ∧ ∀ τ ∈ I, HasDerivAt (fun X ↦ V X τ) 0 (-L) ∧ HasDerivAt (fun X ↦ V X τ) 0 L

theorem isNoFluxBCOn_def (L : ℝ) (I : Set ℝ) (V : ℝ → ℝ → ℝ) :
    IsNoFluxBCOn L I V =
      (0 < L ∧ ∀ τ ∈ I, HasDerivAt (fun X ↦ V X τ) 0 (-L) ∧ HasDerivAt (fun X ↦ V X τ) 0 L) := rfl

@[simp, grind =]
theorem isNoFluxBCOn_iff {L : ℝ} {I : Set ℝ} {V : ℝ → ℝ → ℝ} :
    IsNoFluxBCOn L I V ↔
      0 < L ∧ ∀ τ ∈ I, HasDerivAt (fun X ↦ V X τ) 0 (-L) ∧ HasDerivAt (fun X ↦ V X τ) 0 L :=
  Iff.rfl

/-- Classical solution `(V, N)` of the Morris–Lecar reaction–diffusion PDE on the bounded spatial
domain `[-L, L]` with no-flux boundary conditions over time set `I`, guarded so that spatial
derivatives are everywhere differentiable on `(-L, L)`. -/
def IsReactionDiffusionSolOn (p : MorrisLecarParams) (D L : ℝ) (I : Set ℝ)
    (V N : ℝ → ℝ → ℝ) : Prop :=
  0 ≤ D ∧
    IsNoFluxBCOn L I V ∧
    ContinuousOn (Function.uncurry V) (Set.Icc (-L) L ×ˢ I) ∧
    ContinuousOn (Function.uncurry N) (Set.Icc (-L) L ×ˢ I) ∧
    (∀ τ ∈ I, ∀ Y ∈ Set.Ioo (-L) L, DifferentiableAt ℝ (fun Z ↦ V Z τ) Y) ∧
    ∀ X ∈ Set.Ioo (-L) L, ∀ τ ∈ I, ∃ VXX : ℝ,
      HasDerivAt (fun Y ↦ deriv (fun Z ↦ V Z τ) Y) VXX X ∧
      HasDerivAt (fun s ↦ V X s) (D * VXX + p.voltageReaction (V X τ) (N X τ)) τ ∧
      HasDerivAt (fun s ↦ N X s) (p.gateReaction (V X τ) (N X τ)) τ

theorem isReactionDiffusionSolOn_def (p : MorrisLecarParams) (D L : ℝ) (I : Set ℝ)
    (V N : ℝ → ℝ → ℝ) :
    IsReactionDiffusionSolOn p D L I V N =
      (0 ≤ D ∧
        IsNoFluxBCOn L I V ∧
        ContinuousOn (Function.uncurry V) (Set.Icc (-L) L ×ˢ I) ∧
        ContinuousOn (Function.uncurry N) (Set.Icc (-L) L ×ˢ I) ∧
        (∀ τ ∈ I, ∀ Y ∈ Set.Ioo (-L) L, DifferentiableAt ℝ (fun Z ↦ V Z τ) Y) ∧
        ∀ X ∈ Set.Ioo (-L) L, ∀ τ ∈ I, ∃ VXX : ℝ,
          HasDerivAt (fun Y ↦ deriv (fun Z ↦ V Z τ) Y) VXX X ∧
          HasDerivAt (fun s ↦ V X s) (D * VXX + p.voltageReaction (V X τ) (N X τ)) τ ∧
          HasDerivAt (fun s ↦ N X s) (p.gateReaction (V X τ) (N X τ)) τ) := rfl

@[simp, grind =]
theorem isReactionDiffusionSolOn_iff {p : MorrisLecarParams} {D L : ℝ} {I : Set ℝ}
    {V N : ℝ → ℝ → ℝ} :
    IsReactionDiffusionSolOn p D L I V N ↔
      0 ≤ D ∧
        IsNoFluxBCOn L I V ∧
        ContinuousOn (Function.uncurry V) (Set.Icc (-L) L ×ˢ I) ∧
        ContinuousOn (Function.uncurry N) (Set.Icc (-L) L ×ˢ I) ∧
        (∀ τ ∈ I, ∀ Y ∈ Set.Ioo (-L) L, DifferentiableAt ℝ (fun Z ↦ V Z τ) Y) ∧
        ∀ X ∈ Set.Ioo (-L) L, ∀ τ ∈ I, ∃ VXX : ℝ,
          HasDerivAt (fun Y ↦ deriv (fun Z ↦ V Z τ) Y) VXX X ∧
          HasDerivAt (fun s ↦ V X s) (D * VXX + p.voltageReaction (V X τ) (N X τ)) τ ∧
          HasDerivAt (fun s ↦ N X s) (p.gateReaction (V X τ) (N X τ)) τ := Iff.rfl

/-- Classical solution `(V, N)` of the Morris–Lecar reaction–diffusion PDE on the whole space-time
plane `ℝ × ℝ`, with guarded spatial differentiability everywhere. -/
def IsWholeLineRDSol (p : MorrisLecarParams) (D : ℝ) (V N : ℝ → ℝ → ℝ) : Prop :=
  0 ≤ D ∧
    (∀ X τ, DifferentiableAt ℝ (fun Z ↦ V Z τ) X) ∧
    ∀ X τ, ∃ VXX : ℝ,
      HasDerivAt (fun Y ↦ deriv (fun Z ↦ V Z τ) Y) VXX X ∧
      HasDerivAt (fun s ↦ V X s) (D * VXX + p.voltageReaction (V X τ) (N X τ)) τ ∧
      HasDerivAt (fun s ↦ N X s) (p.gateReaction (V X τ) (N X τ)) τ

theorem isWholeLineRDSol_def (p : MorrisLecarParams) (D : ℝ) (V N : ℝ → ℝ → ℝ) :
    IsWholeLineRDSol p D V N =
      (0 ≤ D ∧
        (∀ X τ, DifferentiableAt ℝ (fun Z ↦ V Z τ) X) ∧
        ∀ X τ, ∃ VXX : ℝ,
          HasDerivAt (fun Y ↦ deriv (fun Z ↦ V Z τ) Y) VXX X ∧
          HasDerivAt (fun s ↦ V X s) (D * VXX + p.voltageReaction (V X τ) (N X τ)) τ ∧
          HasDerivAt (fun s ↦ N X s) (p.gateReaction (V X τ) (N X τ)) τ) := rfl

@[simp, grind =]
theorem isWholeLineRDSol_iff {p : MorrisLecarParams} {D : ℝ} {V N : ℝ → ℝ → ℝ} :
    IsWholeLineRDSol p D V N ↔
      0 ≤ D ∧
        (∀ X τ, DifferentiableAt ℝ (fun Z ↦ V Z τ) X) ∧
        ∀ X τ, ∃ VXX : ℝ,
          HasDerivAt (fun Y ↦ deriv (fun Z ↦ V Z τ) Y) VXX X ∧
          HasDerivAt (fun s ↦ V X s) (D * VXX + p.voltageReaction (V X τ) (N X τ)) τ ∧
          HasDerivAt (fun s ↦ N X s) (p.gateReaction (V X τ) (N X τ)) τ := Iff.rfl

/-- Constructor for `IsWholeLineRDSol` from explicit spatial first and second derivative
witnesses `VX` and `VXX`. -/
theorem IsWholeLineRDSol.of_hasDerivAt {p : MorrisLecarParams} {D : ℝ} {V N VX VXX : ℝ → ℝ → ℝ}
    (hD : 0 ≤ D)
    (hVX : ∀ X τ, HasDerivAt (fun Z ↦ V Z τ) (VX X τ) X)
    (hVXX : ∀ X τ, HasDerivAt (fun Y ↦ VX Y τ) (VXX X τ) X)
    (hVt : ∀ X τ, HasDerivAt (fun s ↦ V X s)
      (D * VXX X τ + p.voltageReaction (V X τ) (N X τ)) τ)
    (hNt : ∀ X τ, HasDerivAt (fun s ↦ N X s) (p.gateReaction (V X τ) (N X τ)) τ) :
    IsWholeLineRDSol p D V N := by
  refine ⟨hD, fun X τ ↦ (hVX X τ).differentiableAt, fun X τ ↦ ⟨VXX X τ, ?_, hVt X τ, hNt X τ⟩⟩
  have heq : (fun Y ↦ deriv (fun Z ↦ V Z τ) Y) = fun Y ↦ VX Y τ :=
    funext fun Y ↦ (hVX Y τ).deriv
  rw [heq]
  exact hVXX X τ

/-- Constructor for `IsReactionDiffusionSolOn` from explicit spatial first and second derivative
witnesses `VX` and `VXX` on `Set.Ioo (-L) L`. -/
theorem IsReactionDiffusionSolOn.of_hasDerivAt {p : MorrisLecarParams} {D L : ℝ} {I : Set ℝ}
    {V N VX VXX : ℝ → ℝ → ℝ} (hD : 0 ≤ D) (hbc : IsNoFluxBCOn L I V)
    (hVcont : ContinuousOn (Function.uncurry V) (Set.Icc (-L) L ×ˢ I))
    (hNcont : ContinuousOn (Function.uncurry N) (Set.Icc (-L) L ×ˢ I))
    (hVX : ∀ τ ∈ I, ∀ Y ∈ Set.Ioo (-L) L, HasDerivAt (fun Z ↦ V Z τ) (VX Y τ) Y)
    (hVXX : ∀ X ∈ Set.Ioo (-L) L, ∀ τ ∈ I, HasDerivAt (fun Y ↦ VX Y τ) (VXX X τ) X)
    (hVt : ∀ X ∈ Set.Ioo (-L) L, ∀ τ ∈ I, HasDerivAt (fun s ↦ V X s)
      (D * VXX X τ + p.voltageReaction (V X τ) (N X τ)) τ)
    (hNt : ∀ X ∈ Set.Ioo (-L) L, ∀ τ ∈ I,
      HasDerivAt (fun s ↦ N X s) (p.gateReaction (V X τ) (N X τ)) τ) :
    IsReactionDiffusionSolOn p D L I V N := by
  refine ⟨hD, hbc, hVcont, hNcont, fun τ hτ Y hY ↦ (hVX τ hτ Y hY).differentiableAt,
    fun X hX τ hτ ↦ ⟨VXX X τ, ?_, hVt X hX τ hτ, hNt X hX τ hτ⟩⟩
  have hev : (fun Y ↦ deriv (fun Z ↦ V Z τ) Y) =ᶠ[𝓝 X] fun Y ↦ VX Y τ := by
    filter_upwards [isOpen_Ioo.mem_nhds hX] with Y hY using (hVX τ hτ Y hY).deriv
  exact (hVXX X hX τ hτ).congr_of_eventuallyEq hev

/-- Every single-cell equilibrium `(Vstar, Nstar)` defines a spatially homogeneous stationary
solution of `IsReactionDiffusionSolOn` for any `0 ≤ D` and `0 < L`. -/
theorem MorrisLecarParams.IsSingleCellEquilibrium.isReactionDiffusionSolOn_const
    {p : MorrisLecarParams} {Vstar Nstar : ℝ} (heq : p.IsSingleCellEquilibrium Vstar Nstar)
    {D L : ℝ} (hD : 0 ≤ D) (hL : 0 < L) (I : Set ℝ) :
    IsReactionDiffusionSolOn p D L I (fun _ _ ↦ Vstar) (fun _ _ ↦ Nstar) := by
  refine ⟨hD, ⟨hL, fun _ _ ↦ ⟨hasDerivAt_const _ _, hasDerivAt_const _ _⟩⟩,
    continuousOn_const, continuousOn_const, fun _ _ _ _ ↦ differentiableAt_const _,
    fun _ _ _ _ ↦ ⟨0, ?_, ?_, ?_⟩⟩
  · simpa [deriv_const'] using hasDerivAt_const _ (0 : ℝ)
  · simpa [heq.1] using hasDerivAt_const _ Vstar
  · simpa [heq.2] using hasDerivAt_const _ Nstar

/-- Every single-cell equilibrium `(Vstar, Nstar)` defines a spatially homogeneous stationary
solution of `IsWholeLineRDSol` for any `0 ≤ D`. -/
theorem MorrisLecarParams.IsSingleCellEquilibrium.isWholeLineRDSol_const
    {p : MorrisLecarParams} {Vstar Nstar : ℝ} (heq : p.IsSingleCellEquilibrium Vstar Nstar)
    {D : ℝ} (hD : 0 ≤ D) :
    IsWholeLineRDSol p D (fun _ _ ↦ Vstar) (fun _ _ ↦ Nstar) :=
  IsWholeLineRDSol.of_hasDerivAt hD
    (fun _ _ ↦ hasDerivAt_const _ Vstar)
    (fun _ _ ↦ hasDerivAt_const _ 0)
    (fun _ _ ↦ by simpa [heq.1] using hasDerivAt_const _ Vstar)
    (fun _ _ ↦ by simpa [heq.2] using hasDerivAt_const _ Nstar)

/-- Perturbed initial membrane voltage $V(X, 0) = V^* + G(X)$ around a homogeneous steady-state
voltage $V^*$. -/
def perturbedInitialV (Vstar : ℝ) (G : ℝ → ℝ) (X : ℝ) : ℝ :=
  Vstar + G X

theorem perturbedInitialV_def (Vstar : ℝ) (G : ℝ → ℝ) (X : ℝ) :
    perturbedInitialV Vstar G X = Vstar + G X := rfl

@[simp, grind =]
theorem perturbedInitialV_apply (Vstar : ℝ) (G : ℝ → ℝ) (X : ℝ) :
    perturbedInitialV Vstar G X = Vstar + G X := rfl

/-- Gaussian initial voltage perturbation $G(X) = A_0 \exp\bigl(-X^2 / (2 \sigma^2)\bigr)$. -/
def gaussianPerturbation (A0 sigma X : ℝ) : ℝ :=
  A0 * Real.exp (-X ^ 2 / (2 * sigma ^ 2))

theorem gaussianPerturbation_def (A0 sigma X : ℝ) :
    gaussianPerturbation A0 sigma X = A0 * Real.exp (-X ^ 2 / (2 * sigma ^ 2)) := rfl

@[simp]
theorem gaussianPerturbation_zero (A0 sigma : ℝ) :
    gaussianPerturbation A0 sigma 0 = A0 := by
  simp [gaussianPerturbation_def]

/-- Even symmetry `gaussianPerturbation A0 sigma (-X) = gaussianPerturbation A0 sigma X`. -/
theorem gaussianPerturbation_neg (A0 sigma X : ℝ) :
    gaussianPerturbation A0 sigma (-X) = gaussianPerturbation A0 sigma X := by
  simp [gaussianPerturbation_def]

/-- Strict positivity of `gaussianPerturbation` when `0 < A0`. -/
theorem gaussianPerturbation_pos {A0 : ℝ} (hA0 : 0 < A0) (sigma X : ℝ) :
    0 < gaussianPerturbation A0 sigma X :=
  mul_pos hA0 (Real.exp_pos _)

/-- Upper bound `gaussianPerturbation A0 sigma X ≤ A0` when `0 ≤ A0`. -/
theorem gaussianPerturbation_le {A0 : ℝ} (hA0 : 0 ≤ A0) (sigma X : ℝ) :
    gaussianPerturbation A0 sigma X ≤ A0 := by
  rw [gaussianPerturbation_def]
  have hle : Real.exp (-X ^ 2 / (2 * sigma ^ 2)) ≤ 1 :=
    Real.exp_le_one_iff.mpr
      (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg X)) (by positivity))
  simpa only [mul_one] using mul_le_mul_of_nonneg_left hle hA0

/-- Smoothness (`C^∞`) of `gaussianPerturbation A0 sigma`. -/
@[fun_prop]
theorem contDiff_gaussianPerturbation (A0 sigma : ℝ) :
    ContDiff ℝ ⊤ (gaussianPerturbation A0 sigma) := by
  have h : gaussianPerturbation A0 sigma =
      fun X ↦ A0 * Real.exp (-X ^ 2 * (2 * sigma ^ 2)⁻¹) := by
    ext X; simp [gaussianPerturbation_def, div_eq_mul_inv]
  rw [h]; fun_prop

/-- Decay `gaussianPerturbation A0 sigma X → 0` as `X → +∞` when `sigma ≠ 0`. -/
theorem tendsto_gaussianPerturbation_atTop (A0 : ℝ) {sigma : ℝ} (hsigma : sigma ≠ 0) :
    Tendsto (gaussianPerturbation A0 sigma) atTop (𝓝 0) := by
  have hden : 0 < 2 * sigma ^ 2 := by positivity
  have hpow : Tendsto (fun X : ℝ ↦ X ^ 2 / (2 * sigma ^ 2)) atTop atTop :=
    (tendsto_pow_atTop (by norm_num : 2 ≠ 0)).atTop_div_const hden
  have hexp : Tendsto (fun X : ℝ ↦ Real.exp (-(X ^ 2 / (2 * sigma ^ 2)))) atTop (𝓝 0) :=
    Real.tendsto_exp_neg_atTop_nhds_zero.comp hpow
  have hrew : gaussianPerturbation A0 sigma =
      fun X ↦ A0 * Real.exp (-(X ^ 2 / (2 * sigma ^ 2))) := by
    ext X; rw [gaussianPerturbation_def, neg_div]
  rw [hrew]
  simpa only [mul_zero] using (tendsto_const_nhds (x := A0)).mul hexp

/-- Decay `gaussianPerturbation A0 sigma X → 0` as `X → -∞` when `sigma ≠ 0`. -/
theorem tendsto_gaussianPerturbation_atBot (A0 : ℝ) {sigma : ℝ} (hsigma : sigma ≠ 0) :
    Tendsto (gaussianPerturbation A0 sigma) atBot (𝓝 0) := by
  have heven : gaussianPerturbation A0 sigma =
      fun X ↦ gaussianPerturbation A0 sigma (-X) :=
    funext fun X ↦ (gaussianPerturbation_neg A0 sigma X).symm
  rw [heven]
  exact (tendsto_gaussianPerturbation_atTop A0 hsigma).comp tendsto_neg_atBot_atTop

/-- Linear initial voltage perturbation $G(X) = \varepsilon X$. -/
def linearPerturbation (eps X : ℝ) : ℝ :=
  eps * X

theorem linearPerturbation_def (eps X : ℝ) :
    linearPerturbation eps X = eps * X := rfl

@[simp]
theorem linearPerturbation_zero (eps : ℝ) :
    linearPerturbation eps 0 = 0 :=
  mul_zero eps

/-- Odd symmetry `linearPerturbation eps (-X) = -linearPerturbation eps X`. -/
theorem linearPerturbation_neg (eps X : ℝ) :
    linearPerturbation eps (-X) = -linearPerturbation eps X :=
  mul_neg eps X

/-- Smoothness (`C^∞`) of `linearPerturbation eps`. -/
@[fun_prop]
theorem contDiff_linearPerturbation (eps : ℝ) :
    ContDiff ℝ ⊤ (linearPerturbation eps) := by
  unfold linearPerturbation; fun_prop

/-- Spatial coordinate scale factor $\sqrt{D_1 / D_2}$ relating reaction–diffusion solutions with
positive diffusion coefficients $D_1$ and $D_2$. -/
def spatialScale (D₁ D₂ : ℝ) : ℝ :=
  Real.sqrt (D₁ / D₂)

theorem spatialScale_def (D₁ D₂ : ℝ) :
    spatialScale D₁ D₂ = Real.sqrt (D₁ / D₂) := rfl

/-- `spatialScale D₁ D₂` is strictly positive for `0 < D₁` and `0 < D₂`. -/
theorem spatialScale_pos {D₁ D₂ : ℝ} (hD₁ : 0 < D₁) (hD₂ : 0 < D₂) :
    0 < spatialScale D₁ D₂ :=
  Real.sqrt_pos.mpr (div_pos hD₁ hD₂)

/-- `spatialScale D₁ D₂ ^ 2 = D₁ / D₂` for `0 ≤ D₁` and `0 ≤ D₂`. -/
theorem spatialScale_sq {D₁ D₂ : ℝ} (hD₁ : 0 ≤ D₁) (hD₂ : 0 ≤ D₂) :
    spatialScale D₁ D₂ ^ 2 = D₁ / D₂ :=
  Real.sq_sqrt (div_nonneg hD₁ hD₂)

/-- Key diffusivity rescaling identity `D₂ * spatialScale D₁ D₂ ^ 2 = D₁` when `0 ≤ D₁` and
`0 < D₂`. -/
theorem mul_spatialScale_sq {D₁ D₂ : ℝ} (hD₁ : 0 ≤ D₁) (hD₂ : 0 < D₂) :
    D₂ * spatialScale D₁ D₂ ^ 2 = D₁ := by
  rw [spatialScale_sq hD₁ hD₂.le, mul_div_cancel₀ D₁ hD₂.ne']

/-- Reciprocal identity `spatialScale D₁ D₂ * spatialScale D₂ D₁ = 1` for `0 < D₁` and `0 < D₂`. -/
theorem spatialScale_mul_symm {D₁ D₂ : ℝ} (hD₁ : 0 < D₁) (hD₂ : 0 < D₂) :
    spatialScale D₁ D₂ * spatialScale D₂ D₁ = 1 := by
  rw [spatialScale_def, spatialScale_def, ← Real.sqrt_mul (div_nonneg hD₁.le hD₂.le),
    div_mul_div_cancel₀ hD₂.ne', div_self hD₁.ne', Real.sqrt_one]

private lemma mul_spatialScale_cancel {D₁ D₂ : ℝ} (hD₁ : 0 < D₁) (hD₂ : 0 < D₂) (x : ℝ) :
    spatialScale D₁ D₂ * (spatialScale D₂ D₁ * x) = x := by
  rw [← mul_assoc, spatialScale_mul_symm hD₁ hD₂, one_mul]

private lemma hasDerivAt_comp_mul_left {g : ℝ → ℝ} {g' : ℝ} (s X : ℝ)
    (hg : HasDerivAt g g' (s * X)) :
    HasDerivAt (fun Z : ℝ ↦ g (s * Z)) (g' * s) X := by
  have hlin : HasDerivAt (fun Z : ℝ ↦ s * Z) s X := by
    simpa only [id_eq, mul_one] using (hasDerivAt_id X).const_mul s
  exact hg.comp X hlin

private lemma isNoFluxBCOn_rescale_of {D₁ D₂ : ℝ} (hD₁ : 0 < D₁) (hD₂ : 0 < D₂)
    {L : ℝ} {I : Set ℝ} {V : ℝ → ℝ → ℝ} (hbc : IsNoFluxBCOn L I V) :
    IsNoFluxBCOn (spatialScale D₂ D₁ * L) I (fun X τ ↦ V (spatialScale D₁ D₂ * X) τ) := by
  refine ⟨mul_pos (spatialScale_pos hD₂ hD₁) hbc.1, fun τ hτ ↦ ?_⟩
  obtain ⟨hneg, hpos⟩ := hbc.2 τ hτ
  have hL_neg : spatialScale D₁ D₂ * -(spatialScale D₂ D₁ * L) = -L := by
    rw [mul_neg, mul_spatialScale_cancel hD₁ hD₂]
  have hL_pos : spatialScale D₁ D₂ * (spatialScale D₂ D₁ * L) = L :=
    mul_spatialScale_cancel hD₁ hD₂ L
  refine ⟨?_, ?_⟩
  · exact (hasDerivAt_comp_mul_left (spatialScale D₁ D₂) (-(spatialScale D₂ D₁ * L))
      (hL_neg.symm ▸ hneg)).congr_deriv (zero_mul _)
  · exact (hasDerivAt_comp_mul_left (spatialScale D₁ D₂) (spatialScale D₂ D₁ * L)
      (hL_pos.symm ▸ hpos)).congr_deriv (zero_mul _)

/-- Equivalence of homogeneous Neumann boundary conditions under spatial coordinate rescaling. -/
theorem isNoFluxBCOn_rescale_iff {D₁ D₂ : ℝ} (hD₁ : 0 < D₁) (hD₂ : 0 < D₂)
    (L : ℝ) (I : Set ℝ) (V : ℝ → ℝ → ℝ) :
    IsNoFluxBCOn (spatialScale D₂ D₁ * L) I (fun X τ ↦ V (spatialScale D₁ D₂ * X) τ) ↔
      IsNoFluxBCOn L I V := by
  refine ⟨fun h ↦ ?_, isNoFluxBCOn_rescale_of hD₁ hD₂⟩
  have h' := isNoFluxBCOn_rescale_of hD₂ hD₁ h
  simpa only [mul_spatialScale_cancel hD₁ hD₂] using h'

private lemma isWholeLineRDSol_rescale_of {p : MorrisLecarParams} {D₁ D₂ : ℝ}
    (hD₁ : 0 < D₁) (hD₂ : 0 < D₂) {V N : ℝ → ℝ → ℝ} (hsol : IsWholeLineRDSol p D₁ V N) :
    IsWholeLineRDSol p D₂
      (fun X τ ↦ V (spatialScale D₁ D₂ * X) τ)
      (fun X τ ↦ N (spatialScale D₁ D₂ * X) τ) := by
  let s := spatialScale D₁ D₂
  have hd1 : ∀ Y τ, HasDerivAt (fun Z ↦ V (s * Z) τ) (deriv (fun W ↦ V W τ) (s * Y) * s) Y :=
    fun Y τ ↦ hasDerivAt_comp_mul_left s Y (hsol.2.1 (s * Y) τ).hasDerivAt
  refine ⟨hD₂.le, fun X τ ↦ (hd1 X τ).differentiableAt, fun X τ ↦ ?_⟩
  obtain ⟨VXX, hVXX, hVt, hNt⟩ := hsol.2.2 (s * X) τ
  refine ⟨s ^ 2 * VXX, ?_, ?_, hNt⟩
  · have heq : (fun Y ↦ deriv (fun Z ↦ V (s * Z) τ) Y) =
        fun Y ↦ deriv (fun W ↦ V W τ) (s * Y) * s :=
      funext fun Y ↦ (hd1 Y τ).deriv
    rw [heq]
    exact ((hasDerivAt_comp_mul_left s X hVXX).mul_const s).congr_deriv (by ring)
  · have hscale : D₂ * (s ^ 2 * VXX) = D₁ * VXX := by
      rw [← mul_assoc, mul_spatialScale_sq hD₁.le hD₂]
    rwa [hscale]

/-- Whole-line reaction–diffusion equivalence under spatial coordinate rescaling
$X \mapsto \sqrt{D_1 / D_2}\,X$, transforming diffusivity $D_1 > 0$ into any $D_2 > 0$. -/
theorem isWholeLineRDSol_rescale_iff (p : MorrisLecarParams) {D₁ D₂ : ℝ}
    (hD₁ : 0 < D₁) (hD₂ : 0 < D₂) (V N : ℝ → ℝ → ℝ) :
    IsWholeLineRDSol p D₂
        (fun X τ ↦ V (spatialScale D₁ D₂ * X) τ)
        (fun X τ ↦ N (spatialScale D₁ D₂ * X) τ) ↔
      IsWholeLineRDSol p D₁ V N := by
  refine ⟨fun h ↦ ?_, isWholeLineRDSol_rescale_of hD₁ hD₂⟩
  have h' := isWholeLineRDSol_rescale_of hD₂ hD₁ h
  simpa only [mul_spatialScale_cancel hD₁ hD₂] using h'

private lemma isReactionDiffusionSolOn_rescale_of {p : MorrisLecarParams} {D₁ D₂ : ℝ}
    (hD₁ : 0 < D₁) (hD₂ : 0 < D₂) {L : ℝ} {I : Set ℝ} {V N : ℝ → ℝ → ℝ}
    (hsol : IsReactionDiffusionSolOn p D₁ L I V N) :
    IsReactionDiffusionSolOn p D₂ (spatialScale D₂ D₁ * L) I
      (fun X τ ↦ V (spatialScale D₁ D₂ * X) τ)
      (fun X τ ↦ N (spatialScale D₁ D₂ * X) τ) := by
  let s := spatialScale D₁ D₂
  let L' := spatialScale D₂ D₁ * L
  have hs : 0 < s := spatialScale_pos hD₁ hD₂
  have hsL' : s * L' = L := mul_spatialScale_cancel hD₁ hD₂ L
  have hmap_Icc : Set.MapsTo (fun q : ℝ × ℝ ↦ (s * q.1, q.2))
      (Set.Icc (-L') L' ×ˢ I) (Set.Icc (-L) L ×ˢ I) := by
    rintro ⟨X, τ⟩ ⟨⟨hX1, hX2⟩, hτ⟩
    refine ⟨⟨?_, ?_⟩, hτ⟩
    · have := mul_le_mul_of_nonneg_left hX1 hs.le
      rwa [mul_neg, hsL'] at this
    · have := mul_le_mul_of_nonneg_left hX2 hs.le
      rwa [hsL'] at this
  have hmap_Ioo : ∀ {Y : ℝ}, Y ∈ Set.Ioo (-L') L' → s * Y ∈ Set.Ioo (-L) L := by
    intro Y ⟨hY1, hY2⟩
    refine ⟨?_, ?_⟩
    · have := mul_lt_mul_of_pos_left hY1 hs
      rwa [mul_neg, hsL'] at this
    · have := mul_lt_mul_of_pos_left hY2 hs
      rwa [hsL'] at this
  have hcont_map : Continuous (fun q : ℝ × ℝ ↦ (s * q.1, q.2)) := by fun_prop
  have hd1 : ∀ {τ : ℝ}, τ ∈ I → ∀ {Y : ℝ}, Y ∈ Set.Ioo (-L') L' →
      HasDerivAt (fun Z ↦ V (s * Z) τ) (deriv (fun W ↦ V W τ) (s * Y) * s) Y := by
    intro τ hτ Y hY
    exact hasDerivAt_comp_mul_left s Y (hsol.2.2.2.2.1 τ hτ (s * Y) (hmap_Ioo hY)).hasDerivAt
  refine ⟨hD₂.le, isNoFluxBCOn_rescale_of hD₁ hD₂ hsol.2.1,
    hsol.2.2.1.comp hcont_map.continuousOn hmap_Icc,
    hsol.2.2.2.1.comp hcont_map.continuousOn hmap_Icc,
    fun τ hτ Y hY ↦ (hd1 hτ hY).differentiableAt,
    fun X hX τ hτ ↦ ?_⟩
  obtain ⟨VXX, hVXX, hVt, hNt⟩ := hsol.2.2.2.2.2 (s * X) (hmap_Ioo hX) τ hτ
  refine ⟨s ^ 2 * VXX, ?_, ?_, hNt⟩
  · have hmem : Set.Ioo (-L') L' ∈ 𝓝 X := isOpen_Ioo.mem_nhds hX
    have hev : (fun Y ↦ deriv (fun Z ↦ V (s * Z) τ) Y) =ᶠ[𝓝 X]
        fun Y ↦ deriv (fun W ↦ V W τ) (s * Y) * s := by
      filter_upwards [hmem] with Y hY using (hd1 hτ hY).deriv
    have h2 : HasDerivAt (fun Y ↦ deriv (fun W ↦ V W τ) (s * Y) * s) (s ^ 2 * VXX) X :=
      ((hasDerivAt_comp_mul_left s X hVXX).mul_const s).congr_deriv (by ring)
    exact h2.congr_of_eventuallyEq hev
  · have hscale : D₂ * (s ^ 2 * VXX) = D₁ * VXX := by
      rw [← mul_assoc, mul_spatialScale_sq hD₁.le hD₂]
    rwa [hscale]

/-- Bounded-domain no-flux reaction–diffusion equivalence under spatial coordinate rescaling
$X \mapsto \sqrt{D_1 / D_2}\,X$, transforming diffusivity $D_1 > 0$ on $[-L, L]$ into any
diffusivity $D_2 > 0$ on $[-\sqrt{D_2 / D_1}\,L, \sqrt{D_2 / D_1}\,L]$. -/
theorem isReactionDiffusionSolOn_rescale_iff (p : MorrisLecarParams) {D₁ D₂ : ℝ}
    (hD₁ : 0 < D₁) (hD₂ : 0 < D₂) (L : ℝ) (I : Set ℝ) (V N : ℝ → ℝ → ℝ) :
    IsReactionDiffusionSolOn p D₂ (spatialScale D₂ D₁ * L) I
        (fun X τ ↦ V (spatialScale D₁ D₂ * X) τ)
        (fun X τ ↦ N (spatialScale D₁ D₂ * X) τ) ↔
      IsReactionDiffusionSolOn p D₁ L I V N := by
  refine ⟨fun h ↦ ?_, isReactionDiffusionSolOn_rescale_of hD₁ hD₂⟩
  have h' := isReactionDiffusionSolOn_rescale_of hD₂ hD₁ h
  simpa only [mul_spatialScale_cancel hD₁ hD₂] using h'

end Papers.arxiv_2111_00168

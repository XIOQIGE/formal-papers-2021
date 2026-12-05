module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sleiman Mhanna, Isam Saedi, Pierluigi
   Mancarella, "Iterative LP-based Methods for the Multiperiod Optimal Electricity and Gas Flow
   Problem", arXiv:2106.13240 (v1), https://arxiv.org/abs/2106.13240, DOI:
   https://doi.org/10.1109/TPWRS.2021.3092760. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Multiperiod Optimal Electricity and Gas Flow (MOEGF) Model

Formalization of the multiperiod optimal electricity and gas flow (MOEGF) mixed-integer nonlinear
programming (MINLP) problem `(1a)`–`(1ab)` (``) from Section II of `arXiv:2106.13240v1`.

## Main declarations

* Physical pipeline and transmission parameters: `piBranchG`, `piBranchB`, `piBranchGRev`,
  `piBranchBRev`, `complexTap`, `weymouthFriction`, `compressibilityFactor`, `weymouthCoeff`,
  `linepackCoeff`.
* Network and operating point carriers: `MoegfNetwork`, `MoegfDispatch`, `moegfObjective`,
  `IsMoegfFeasible` (covering constraints `(1b)`–`(1ab)`).
* Non-pipe element operational characterization: `nonPipe_dir_one_spec`, `nonPipe_dir_zero_spec`,
  `comp_dir_one_eq`, `comp_dir_zero_eq`.
* Non-degenerate intended-domain witness: `sampleNetwork`, `sampleDispatch`,
  `isMoegfFeasible_sampleDispatch`.

## Source correspondence (`arXiv:2106.13240v1`)

* Section II (``), Problem `(1)` (``, `(1a)`–`(1ab)`):
  `MoegfNetwork`, `MoegfDispatch`, `moegfObjective`, `IsMoegfFeasible`, `IsElecFeasible`,
  `IsCouplingFeasible`, `IsGasFeasible`, `IsNonPipeRelaxedFeasible`.
* Strengthened-DC branch parameters `(1g)`–`(1h)` and pipeline parameters (lines 278–289):
  `piBranchG`, `piBranchB`, `piBranchGRev`, `piBranchBRev`, `complexTap`, `weymouthFriction`,
  `compressibilityFactor`, `weymouthCoeff`, `linepackCoeff`.
* Non-pipe element constraints `(1s)`–`(1ab)`: `nonPipe_dir_one_spec`, `nonPipe_dir_zero_spec`,
  `comp_dir_one_eq`, `comp_dir_zero_eq`.

## Formalization Notes

None in this module. (Period `0` ramp and linepack continuity constraints reference explicit
initial states `pGenInit` and `linepackInit`.)
-/

namespace Papers.arxiv_2106_13240

@[expose] public section

open scoped BigOperators

section PhysicalParameters

/-! ### Physical Parameters for Transmission Lines and Gas Pipelines -/

/-- Forward series conductance `g_ij = Re(Y_ij^* / T_ij)` in the `π`-model of branch `ij`. -/
noncomputable def piBranchG (Y T : ℂ) : ℝ := (star Y / T).re

/-- Forward series susceptance `b_ij = Im(Y_ij^* / T_ij)` in the `π`-model of branch `ij`. -/
noncomputable def piBranchB (Y T : ℂ) : ℝ := (star Y / T).im

/-- Reverse series conductance `g_ji = Re(Y_ji^* / T_ji^*)` in the `π`-model of branch `ji`. -/
noncomputable def piBranchGRev (Y T : ℂ) : ℝ := (star Y / star T).re

/-- Reverse series susceptance `b_ji = Im(Y_ji^* / T_ji^*)` in the `π`-model of branch `ji`. -/
noncomputable def piBranchBRev (Y T : ℂ) : ℝ := (star Y / star T).im

/-- Complex tap ratio `T_ij = τ_ij * exp(i * θ_ij^shift)` of a phase-shifting transformer. -/
noncomputable def complexTap (tau thetaShift : ℝ) : ℂ :=
  (tau : ℂ) * Complex.exp (Complex.I * (thetaShift : ℂ))

/-- Weymouth friction factor `f_mn = 4 / (20.621 * D_mn^(1/6))^2`. -/
noncomputable def weymouthFriction (D : ℝ) : ℝ :=
  4 / (20.621 * D ^ ((1 : ℝ) / 6)) ^ 2

/-- Pressure-dependent pipeline gas compressibility factor `Z_mn`. -/
noncomputable def compressibilityFactor (S T pAvgM pAvgN : ℝ) : ℝ :=
  (1 + (49.9511 * (10 : ℝ) ^ (1.785 * S) *
    (pAvgM + pAvgN - pAvgM * pAvgN / (pAvgM + pAvgN))) /
    (3 * (1.8 * T) ^ (3.825 : ℝ) / 2))⁻¹

/-- Pipeline Weymouth constant `Φ_mn = π^2 * D_mn^5 / (16 * ρ^2 * Z_mn * R * T * L_mn * f_mn)`. -/
noncomputable def weymouthCoeff (D rho Z R T L f : ℝ) : ℝ :=
  Real.pi ^ 2 * D ^ 5 / (16 * rho ^ 2 * Z * R * T * L * f)

/-- Pipeline linepack constant `Ψ_mn = π * D_mn^2 * L_mn / (4 * ρ * Z_mn * R * T)`. -/
noncomputable def linepackCoeff (D L rho Z R T : ℝ) : ℝ :=
  Real.pi * D ^ 2 * L / (4 * rho * Z * R * T)

lemma piBranchG_def (Y T : ℂ) : piBranchG Y T = (star Y / T).re := rfl
lemma piBranchB_def (Y T : ℂ) : piBranchB Y T = (star Y / T).im := rfl
lemma piBranchGRev_def (Y T : ℂ) : piBranchGRev Y T = (star Y / star T).re := rfl
lemma piBranchBRev_def (Y T : ℂ) : piBranchBRev Y T = (star Y / star T).im := rfl

lemma weymouthFriction_pos {D : ℝ} (hD : 0 < D) : 0 < weymouthFriction D := by
  unfold weymouthFriction
  have hpow : 0 < D ^ ((1 : ℝ) / 6) := Real.rpow_pos_of_pos hD _
  positivity

lemma avgPressureExpr_pos {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    0 < x + y - x * y / (x + y) := by
  have hxy : 0 < x + y := add_pos hx hy
  have hnum : 0 < x ^ 2 + x * y + y ^ 2 := by positivity
  calc
    0 < (x ^ 2 + x * y + y ^ 2) / (x + y) := div_pos hnum hxy
    _ = x + y - x * y / (x + y) := by field_simp [hxy.ne']; ring

lemma compressibilityFactor_pos {S T pAvgM pAvgN : ℝ}
    (hT : 0 < T) (hm : 0 < pAvgM) (hn : 0 < pAvgN) :
    0 < compressibilityFactor S T pAvgM pAvgN := by
  unfold compressibilityFactor
  have h1 : 0 < (10 : ℝ) ^ (1.785 * S) := Real.rpow_pos_of_pos (by norm_num) _
  have h2 : 0 < (1.8 * T) ^ (3.825 : ℝ) := Real.rpow_pos_of_pos (by positivity) _
  have h3 : 0 < pAvgM + pAvgN - pAvgM * pAvgN / (pAvgM + pAvgN) :=
    avgPressureExpr_pos hm hn
  positivity

lemma compressibilityFactor_lt_one {S T pAvgM pAvgN : ℝ}
    (hT : 0 < T) (hm : 0 < pAvgM) (hn : 0 < pAvgN) :
    compressibilityFactor S T pAvgM pAvgN < 1 := by
  unfold compressibilityFactor
  have h1 : 0 < (10 : ℝ) ^ (1.785 * S) := Real.rpow_pos_of_pos (by norm_num) _
  have h2 : 0 < (1.8 * T) ^ (3.825 : ℝ) := Real.rpow_pos_of_pos (by positivity) _
  have h3 : 0 < pAvgM + pAvgN - pAvgM * pAvgN / (pAvgM + pAvgN) :=
    avgPressureExpr_pos hm hn
  have hterm : 0 < (49.9511 * (10 : ℝ) ^ (1.785 * S) *
      (pAvgM + pAvgN - pAvgM * pAvgN / (pAvgM + pAvgN))) /
      (3 * (1.8 * T) ^ (3.825 : ℝ) / 2) := by positivity
  exact inv_lt_one_of_one_lt₀ (by linarith)

lemma weymouthCoeff_pos {D rho Z R T L f : ℝ}
    (hD : 0 < D) (hrho : 0 < rho) (hZ : 0 < Z) (hR : 0 < R) (hT : 0 < T)
    (hL : 0 < L) (hf : 0 < f) : 0 < weymouthCoeff D rho Z R T L f := by
  unfold weymouthCoeff
  have hpi : 0 < Real.pi := Real.pi_pos
  positivity

lemma linepackCoeff_pos {D L rho Z R T : ℝ}
    (hD : 0 < D) (hL : 0 < L) (hrho : 0 < rho) (hZ : 0 < Z) (hR : 0 < R) (hT : 0 < T) :
    0 < linepackCoeff D L rho Z R T := by
  unfold linepackCoeff
  have hpi : 0 < Real.pi := Real.pi_pos
  positivity

end PhysicalParameters

section MoegfModel

/-! ### MOEGF Network, Dispatch Variables, Objective, and Constraints `(1a)`–`(1ab)` -/

/-- Data defining a multiperiod integrated electricity and gas network over finite bus, branch,
generator, gas-node, pipeline, non-pipe element, and supply index types. -/
structure MoegfNetwork (B L Gg Gng N P C R S : Type*) where
  /-- Number of time periods in the decision horizon `mathcal{T}`. -/
  horizon : ℕ
  /-- Time step `Δt` in hours (`Δτ = 3600 * Δt` seconds). -/
  dt : ℝ
  /-- Sending bus of electrical branch `e`. -/
  fromBus : L → B
  /-- Receiving bus of electrical branch `e`. -/
  toBus : L → B
  /-- Host bus of each generator (gas-powered or non-gas-powered). -/
  genBus : Gg ⊕ Gng → B
  /-- Host gas node of each gas-powered generator. -/
  gpgNode : Gg → N
  /-- Shunt conductance `g_i^sh` at bus `i`. -/
  gShunt : B → ℝ
  /-- Active power demand `p_i^{d,t}` at bus `i` and period `t`. -/
  pDemand : B → Fin horizon → ℝ
  /-- Forward conductance `g_ij` of branch `e`. -/
  gLineFwd : L → ℝ
  /-- Forward susceptance `b_ij` of branch `e`. -/
  bLineFwd : L → ℝ
  /-- Reverse conductance `g_ji` of branch `e`. -/
  gLineRev : L → ℝ
  /-- Reverse susceptance `b_ji` of branch `e`. -/
  bLineRev : L → ℝ
  /-- Thermal active-power limit `overline{p}_ij` of branch `e`. -/
  pLineMax : L → ℝ
  /-- Lower voltage-angle difference limit `underline{θ}_ij` of branch `e`. -/
  thetaMin : L → ℝ
  /-- Upper voltage-angle difference limit `overline{θ}_ij` of branch `e`. -/
  thetaMax : L → ℝ
  /-- Minimum active-power generation `underline{p}_gi`. -/
  pGenMin : Gg ⊕ Gng → ℝ
  /-- Maximum active-power generation `overline{p}_gi`. -/
  pGenMax : Gg ⊕ Gng → ℝ
  /-- Ramp-down rate `p_gi^RD`. -/
  pRampDown : Gg ⊕ Gng → ℝ
  /-- Ramp-up rate `p_gi^RU`. -/
  pRampUp : Gg ⊕ Gng → ℝ
  /-- Initial pre-horizon active-power generation `p_gi^{t_0 - Δt}`. -/
  pGenInit : Gg ⊕ Gng → ℝ
  /-- Constant cost coefficient `c_{0,gi}`. -/
  c0 : Gg ⊕ Gng → ℝ
  /-- Linear cost coefficient `c_{1,gi}`. -/
  c1 : Gg ⊕ Gng → ℝ
  /-- Quadratic cost coefficient `c_{2,gi}`. -/
  c2 : Gg ⊕ Gng → ℝ
  /-- Higher heating value `HHV` of gas. -/
  hhv : ℝ
  /-- Conversion efficiency `η_gi` of gas-powered generator `g`. -/
  etaGpg : Gg → ℝ
  /-- Inlet node of pipeline `e`. -/
  pipeFrom : P → N
  /-- Outlet node of pipeline `e`. -/
  pipeTo : P → N
  /-- From-node of non-pipe element (compressor or pressure regulator) `e`. -/
  elemFrom : C ⊕ R → N
  /-- To-node of non-pipe element (compressor or pressure regulator) `e`. -/
  elemTo : C ⊕ R → N
  /-- Node of gas supply `s`. -/
  supNode : S → N
  /-- Gas production cost `c_{sm}` of gas supply `s`. -/
  supCost : S → ℝ
  /-- Minimum gas supply `underline{φ}_sm^s`. -/
  phiSupMin : S → ℝ
  /-- Maximum gas supply `overline{φ}_sm^s`. -/
  phiSupMax : S → ℝ
  /-- Minimum gas pressure `underline{℘}_m` at node `m`. -/
  wpMin : N → ℝ
  /-- Maximum gas pressure `overline{℘}_m` at node `m`. -/
  wpMax : N → ℝ
  /-- Gas demand `φ_m^{d,t}` at node `m` and period `t`. -/
  phiDemand : N → Fin horizon → ℝ
  /-- Maximum gas flow rate `overline{φ}_mn` of pipeline `e`. -/
  phiPipeMax : P → ℝ
  /-- Maximum gas flow rate `overline{φ}_mn` of non-pipe element `e`. -/
  phiElemMax : C ⊕ R → ℝ
  /-- Weymouth pipeline constant `Φ_mn`. -/
  weymouthPhi : P → ℝ
  /-- Linepack pipeline constant `Ψ_mn`. -/
  linepackPsi : P → ℝ
  /-- Initial pre-horizon pipeline linepack `ℓ_mn^{t_0 - Δt}`. -/
  linepackInit : P → ℝ
  /-- Minimum compression or pressure-drop ratio `underline{γ}_mn`. -/
  gammaMin : C ⊕ R → ℝ
  /-- Maximum compression or pressure-drop ratio `overline{γ}_mn`. -/
  gammaMax : C ⊕ R → ℝ
  /-- Trapped-gas fraction `ν_mn` of compressor `c`. -/
  compTrapCoeff : C → ℝ

/-- Time resolution in seconds `Δτ = 3600 * Δt`. -/
def MoegfNetwork.dtau {B L Gg Gng N P C R S : Type*}
    (net : MoegfNetwork B L Gg Gng N P C R S) : ℝ :=
  3600 * net.dt

lemma MoegfNetwork.dtau_def {B L Gg Gng N P C R S : Type*}
    (net : MoegfNetwork B L Gg Gng N P C R S) :
    net.dtau = 3600 * net.dt := rfl

/-- Operating decision vector for the multiperiod optimal electricity and gas flow problem. -/
structure MoegfDispatch {B L Gg Gng N P C R S : Type*}
    (net : MoegfNetwork B L Gg Gng N P C R S) where
  /-- Active power generation `p_{gi}^t`. -/
  pGen : Gg ⊕ Gng → Fin net.horizon → ℝ
  /-- Forward active power flow `p_{ij}^t` along branch `e`. -/
  pFwd : L → Fin net.horizon → ℝ
  /-- Reverse active power flow `p_{ji}^t` along branch `e`. -/
  pRev : L → Fin net.horizon → ℝ
  /-- Voltage angle `θ_i^t` at bus `i`. -/
  theta : B → Fin net.horizon → ℝ
  /-- Gas pressure `℘_m^t` at node `m`. -/
  wp : N → Fin net.horizon → ℝ
  /-- Average gas pressure `tilde{℘}_{mn}^t` across pipeline `e`. -/
  wpAvg : P → Fin net.horizon → ℝ
  /-- Average gas flow `φ_{mn}^t` across pipeline `e`. -/
  phiPipe : P → Fin net.horizon → ℝ
  /-- Gas inflow rate `φ_{mn}^{in,t}` into pipeline `e`. -/
  phiIn : P → Fin net.horizon → ℝ
  /-- Gas outflow rate `φ_{mn}^{out,t}` out of pipeline `e`. -/
  phiOut : P → Fin net.horizon → ℝ
  /-- Linepack `ℓ_{mn}^t` stored in pipeline `e`. -/
  linepack : P → Fin net.horizon → ℝ
  /-- Gas flow `φ_{mn}^t` across non-pipe element `e`. -/
  phiElem : C ⊕ R → Fin net.horizon → ℝ
  /-- Binary orientation indicator `z_{mn}^t ∈ {0, 1}` of non-pipe element `e`. -/
  zElem : C ⊕ R → Fin net.horizon → ℝ
  /-- Gas trapped `φ_{mn}^{c,t}` in compressor `c` during boosting. -/
  phiCompTrap : C → Fin net.horizon → ℝ
  /-- Forward boosting flow `φ_{mn}^{+,t}` in compressor `c`. -/
  phiCompPlus : C → Fin net.horizon → ℝ
  /-- Reverse non-boosting flow `φ_{mn}^{-,t}` in compressor `c`. -/
  phiCompMinus : C → Fin net.horizon → ℝ
  /-- Gas consumption `φ_{gm}^t` of GPG `g`. -/
  phiGpg : Gg → Fin net.horizon → ℝ
  /-- Gas production `φ_{sm}^t` of gas supply `s`. -/
  phiSup : S → Fin net.horizon → ℝ

section DispatchEvaluations

variable {B L Gg Gng N P C R S : Type*}
variable (net : MoegfNetwork B L Gg Gng N P C R S)

/-- Branch voltage-angle difference `θ_{ij}^t = θ_i^t - θ_j^t`. -/
def branchAngleDiff (x : MoegfDispatch net) (e : L) (t : Fin net.horizon) : ℝ :=
  x.theta (net.fromBus e) t - x.theta (net.toBus e) t

lemma branchAngleDiff_def (x : MoegfDispatch net) (e : L) (t : Fin net.horizon) :
    branchAngleDiff net x e t = x.theta (net.fromBus e) t - x.theta (net.toBus e) t := rfl

/-- Previous-period active generation (`pGenInit` at `t = 0`). -/
def prevPGen (x : MoegfDispatch net) (g : Gg ⊕ Gng) (t : Fin net.horizon) : ℝ :=
  match t with
  | ⟨0, _⟩ => net.pGenInit g
  | ⟨k + 1, hk⟩ => x.pGen g ⟨k, Nat.lt_of_succ_lt hk⟩

/-- Previous-period pipeline linepack (`linepackInit` at `t = 0`). -/
def prevLinepack (x : MoegfDispatch net) (e : P) (t : Fin net.horizon) : ℝ :=
  match t with
  | ⟨0, _⟩ => net.linepackInit e
  | ⟨k + 1, hk⟩ => x.linepack e ⟨k, Nat.lt_of_succ_lt hk⟩

/-- Quadratic cost `f_{gi}(p) = c_2 (p Δt)^2 + c_1 (p Δt) + c_0 Δt`. -/
def genCost (g : Gg ⊕ Gng) (p : ℝ) : ℝ :=
  net.c2 g * (p * net.dt) ^ 2 + net.c1 g * (p * net.dt) + net.c0 g * net.dt

lemma genCost_def (g : Gg ⊕ Gng) (p : ℝ) :
    genCost net g p = net.c2 g * (p * net.dt) ^ 2 + net.c1 g * (p * net.dt) +
      net.c0 g * net.dt := rfl

/-- Linear gas-supply cost `f_{sm}(φ) = c_{sm} φ Δτ`. -/
def gasSupplyCost (s : S) (phi : ℝ) : ℝ :=
  net.supCost s * phi * net.dtau

lemma gasSupplyCost_def (s : S) (phi : ℝ) :
    gasSupplyCost net s phi = net.supCost s * phi * net.dtau := rfl

/-- Total multiperiod generation and gas-supply cost objective of the MOEGF problem. -/
def moegfObjective [Fintype Gg] [Fintype Gng] [Fintype S] (x : MoegfDispatch net) : ℝ :=
  ∑ t : Fin net.horizon,
    ((∑ g : Gg ⊕ Gng, genCost net g (x.pGen g t)) +
      ∑ s : S, gasSupplyCost net s (x.phiSup s t))

lemma moegfObjective_def [Fintype Gg] [Fintype Gng] [Fintype S] (x : MoegfDispatch net) :
    moegfObjective net x = ∑ t : Fin net.horizon,
      ((∑ g : Gg ⊕ Gng, genCost net g (x.pGen g t)) +
        ∑ s : S, gasSupplyCost net s (x.phiSup s t)) := rfl

/-- Strengthened-DC forward active-power residual
`p_ij^t - (0.5 g_ij (θ_ij^t)^2 + b_ij θ_ij^t)`. -/
def elecFwdResidual (x : MoegfDispatch net) (e : L) (t : Fin net.horizon) : ℝ :=
  x.pFwd e t - (0.5 * net.gLineFwd e * (branchAngleDiff net x e t) ^ 2 +
    net.bLineFwd e * branchAngleDiff net x e t)

/-- Strengthened-DC reverse active-power residual
`p_ji^t - (0.5 g_ji (θ_ij^t)^2 - b_ji θ_ij^t)`. -/
def elecRevResidual (x : MoegfDispatch net) (e : L) (t : Fin net.horizon) : ℝ :=
  x.pRev e t - (0.5 * net.gLineRev e * (branchAngleDiff net x e t) ^ 2 -
    net.bLineRev e * branchAngleDiff net x e t)

/-- Weymouth pipe-flow residual `φ_mn^t |φ_mn^t| - Φ_mn ((℘_m^t)^2 - (℘_n^t)^2)`. -/
def pipeFlowResidual (x : MoegfDispatch net) (e : P) (t : Fin net.horizon) : ℝ :=
  x.phiPipe e t * |x.phiPipe e t| -
    net.weymouthPhi e * ((x.wp (net.pipeFrom e) t) ^ 2 - (x.wp (net.pipeTo e) t) ^ 2)

/-- Average-pressure residual
`tilde{℘}_mn^t - (2/3) (℘_m^t + ℘_n^t - ℘_m^t ℘_n^t / (℘_m^t + ℘_n^t))`. -/
noncomputable def avgPressureResidual (x : MoegfDispatch net) (e : P)
    (t : Fin net.horizon) : ℝ :=
  x.wpAvg e t - (2 / 3 : ℝ) * (x.wp (net.pipeFrom e) t + x.wp (net.pipeTo e) t -
    (x.wp (net.pipeFrom e) t * x.wp (net.pipeTo e) t) /
      (x.wp (net.pipeFrom e) t + x.wp (net.pipeTo e) t))

lemma elecFwdResidual_def (x : MoegfDispatch net) (e : L) (t : Fin net.horizon) :
    elecFwdResidual net x e t =
      x.pFwd e t - (0.5 * net.gLineFwd e * (branchAngleDiff net x e t) ^ 2 +
        net.bLineFwd e * branchAngleDiff net x e t) := rfl

lemma elecRevResidual_def (x : MoegfDispatch net) (e : L) (t : Fin net.horizon) :
    elecRevResidual net x e t =
      x.pRev e t - (0.5 * net.gLineRev e * (branchAngleDiff net x e t) ^ 2 -
        net.bLineRev e * branchAngleDiff net x e t) := rfl

lemma pipeFlowResidual_def (x : MoegfDispatch net) (e : P) (t : Fin net.horizon) :
    pipeFlowResidual net x e t =
      x.phiPipe e t * |x.phiPipe e t| -
        net.weymouthPhi e * ((x.wp (net.pipeFrom e) t) ^ 2 - (x.wp (net.pipeTo e) t) ^ 2) := rfl

lemma avgPressureResidual_def (x : MoegfDispatch net) (e : P) (t : Fin net.horizon) :
    avgPressureResidual net x e t =
      x.wpAvg e t - (2 / 3 : ℝ) * (x.wp (net.pipeFrom e) t + x.wp (net.pipeTo e) t -
        (x.wp (net.pipeFrom e) t * x.wp (net.pipeTo e) t) /
          (x.wp (net.pipeFrom e) t + x.wp (net.pipeTo e) t)) := rfl

/-- Electrical network generation, ramping, branch-flow, angle, KCL, and strengthened-DC
power-flow constraints. -/
structure IsElecFeasible [Fintype L] [Fintype Gg] [Fintype Gng]
    [DecidableEq B] (x : MoegfDispatch net) : Prop where
  pGen_min : ∀ g t, net.pGenMin g ≤ x.pGen g t
  pGen_max : ∀ g t, x.pGen g t ≤ net.pGenMax g
  ramp_down : ∀ g t, -(net.pRampDown g * net.dt) ≤ x.pGen g t - prevPGen net x g t
  ramp_up : ∀ g t, x.pGen g t - prevPGen net x g t ≤ net.pRampUp g * net.dt
  pFwd_bounds : ∀ e t, -net.pLineMax e ≤ x.pFwd e t ∧ x.pFwd e t ≤ net.pLineMax e
  pRev_bounds : ∀ e t, -net.pLineMax e ≤ x.pRev e t ∧ x.pRev e t ≤ net.pLineMax e
  angle_min : ∀ e t, net.thetaMin e ≤ branchAngleDiff net x e t
  angle_max : ∀ e t, branchAngleDiff net x e t ≤ net.thetaMax e
  kcl : ∀ i t,
    (∑ g : Gg ⊕ Gng, if net.genBus g = i then x.pGen g t else 0) =
      net.pDemand i t +
        (∑ e : L, if net.fromBus e = i then x.pFwd e t else 0) +
        (∑ e : L, if net.toBus e = i then x.pRev e t else 0) + net.gShunt i
  pFwd_eq : ∀ e t, elecFwdResidual net x e t = 0
  pRev_eq : ∀ e t, elecRevResidual net x e t = 0

/-- Linear electricity-gas coupling constraint for gas-powered generators. -/
def IsCouplingFeasible (x : MoegfDispatch net) : Prop :=
  ∀ g : Gg, ∀ t : Fin net.horizon,
    x.pGen (Sum.inl g) t = x.phiGpg g t * net.hhv * net.etaGpg g

/-- Non-pipe element operational constraints for bidirectional compressors and pressure regulators
(without binary integrality). -/
structure IsNonPipeRelaxedFeasible (x : MoegfDispatch net) : Prop where
  comp_flow_split : ∀ c t,
    x.phiElem (Sum.inl c) t = x.phiCompPlus c t + x.phiCompMinus c t
  comp_gas_trap : ∀ c t,
    x.phiCompTrap c t = net.compTrapCoeff c * x.phiCompPlus c t
  comp_plus_bounds : ∀ c t,
    0 ≤ x.phiCompPlus c t ∧ x.phiCompPlus c t ≤ x.zElem (Sum.inl c) t * net.phiElemMax (Sum.inl c)
  comp_minus_bounds : ∀ c t,
    -(1 - x.zElem (Sum.inl c) t) * net.phiElemMax (Sum.inl c) ≤ x.phiCompMinus c t ∧
      x.phiCompMinus c t ≤ 0
  elem_flow_bounds : ∀ e t,
    -(1 - x.zElem e t) * net.phiElemMax e ≤ x.phiElem e t ∧
      x.phiElem e t ≤ x.zElem e t * net.phiElemMax e
  boost_upper : ∀ e t,
    (net.wpMax (net.elemTo e) - net.wpMin (net.elemFrom e) * net.gammaMax e) *
        (x.zElem e t - 1) + x.wp (net.elemTo e) t ≤
      x.wp (net.elemFrom e) t * net.gammaMax e
  boost_lower : ∀ e t,
    (net.wpMax (net.elemFrom e) * net.gammaMin e - net.wpMin (net.elemTo e)) *
        (x.zElem e t - 1) + x.wp (net.elemFrom e) t * net.gammaMin e ≤
      x.wp (net.elemTo e) t
  noboost_upper : ∀ e t,
    x.wp (net.elemTo e) t - x.wp (net.elemFrom e) t ≤
      x.zElem e t * (net.wpMax (net.elemTo e) - net.wpMin (net.elemFrom e))
  noboost_lower : ∀ e t,
    x.wp (net.elemFrom e) t - x.wp (net.elemTo e) t ≤
      x.zElem e t * (net.wpMax (net.elemFrom e) - net.wpMin (net.elemTo e))

/-- Gas supply, nodal pressure, nodal balance, quasi-dynamic pipeline, and non-pipe operational
constraints. -/
structure IsGasFeasible [Fintype P] [Fintype C] [Fintype R] [Fintype S] [Fintype Gg]
    [DecidableEq N] (x : MoegfDispatch net) : Prop where
  sup_bounds : ∀ s t, net.phiSupMin s ≤ x.phiSup s t ∧ x.phiSup s t ≤ net.phiSupMax s
  wp_bounds : ∀ m t, net.wpMin m ≤ x.wp m t ∧ x.wp m t ≤ net.wpMax m
  nodal_balance : ∀ m t,
    (∑ s : S, if net.supNode s = m then x.phiSup s t else 0) =
      (∑ e : P, if net.pipeFrom e = m then x.phiIn e t else 0) -
        (∑ e : P, if net.pipeTo e = m then x.phiOut e t else 0) +
        (∑ e : C ⊕ R, if net.elemFrom e = m then x.phiElem e t else 0) -
        (∑ e : C ⊕ R, if net.elemTo e = m then x.phiElem e t else 0) +
        (∑ g : Gg, if net.gpgNode g = m then x.phiGpg g t else 0) + net.phiDemand m t
  pipe_weymouth : ∀ e t, pipeFlowResidual net x e t = 0
  pipe_avg_flow : ∀ e t, x.phiPipe e t = 0.5 * (x.phiIn e t + x.phiOut e t)
  pipe_avg_pressure : ∀ e t, avgPressureResidual net x e t = 0
  pipe_linepack : ∀ e t, x.linepack e t = net.linepackPsi e * x.wpAvg e t
  pipe_continuity : ∀ e t,
    x.linepack e t = prevLinepack net x e t + net.dtau * (x.phiIn e t - x.phiOut e t)
  pipe_flow_bounds : ∀ e t,
    -net.phiPipeMax e ≤ x.phiPipe e t ∧ x.phiPipe e t ≤ net.phiPipeMax e ∧
    -net.phiPipeMax e ≤ x.phiIn e t ∧ x.phiIn e t ≤ net.phiPipeMax e ∧
    -net.phiPipeMax e ≤ x.phiOut e t ∧ x.phiOut e t ≤ net.phiPipeMax e
  non_pipe : IsNonPipeRelaxedFeasible net x

/-- Binary integrality constraint `z_{mn}^t ∈ {0, 1}` for all non-pipe elements. -/
def IsNonPipeBinary (x : MoegfDispatch net) : Prop :=
  ∀ e : C ⊕ R, ∀ t : Fin net.horizon, x.zElem e t = 0 ∨ x.zElem e t = 1

/-- Unit-box relaxation `z_{mn}^t ∈ [0, 1]` for all non-pipe elements. -/
def IsNonPipeUnitBox (x : MoegfDispatch net) : Prop :=
  ∀ e : C ⊕ R, ∀ t : Fin net.horizon, 0 ≤ x.zElem e t ∧ x.zElem e t ≤ 1

/-- Full feasibility of a dispatch point `x` for the MOEGF mixed-integer nonlinear program. -/
structure IsMoegfFeasible [Fintype L] [Fintype Gg] [Fintype Gng]
    [Fintype P] [Fintype C] [Fintype R] [Fintype S]
    [DecidableEq B] [DecidableEq N] (x : MoegfDispatch net) : Prop where
  elec : IsElecFeasible net x
  coupling : IsCouplingFeasible net x
  gas : IsGasFeasible net x
  binary : IsNonPipeBinary net x

/-- Continuous relaxation feasibility of `x` (integrality relaxed to `z_{mn}^t ∈ [0, 1]`). -/
structure IsMoegfContinuousFeasible [Fintype L] [Fintype Gg] [Fintype Gng]
    [Fintype P] [Fintype C] [Fintype R] [Fintype S]
    [DecidableEq B] [DecidableEq N] (x : MoegfDispatch net) : Prop where
  elec : IsElecFeasible net x
  coupling : IsCouplingFeasible net x
  gas : IsGasFeasible net x
  box : IsNonPipeUnitBox net x

lemma isMoegfContinuousFeasible_of_isMoegfFeasible [Fintype L] [Fintype Gg] [Fintype Gng]
    [Fintype P] [Fintype C] [Fintype R] [Fintype S] [DecidableEq B] [DecidableEq N]
    {x : MoegfDispatch net} (hx : IsMoegfFeasible net x) :
    IsMoegfContinuousFeasible net x :=
  ⟨hx.elec, hx.coupling, hx.gas, fun e t ↦ by
    rcases hx.binary e t with h0 | h1
    · exact ⟨by linarith, by linarith⟩
    · exact ⟨by linarith, by linarith⟩⟩

end DispatchEvaluations

section NonPipeCharacterization

variable {B L Gg Gng N P C R S : Type*}
variable {net : MoegfNetwork B L Gg Gng N P C R S} {x : MoegfDispatch net}

/-- Operational consequences for a non-pipe element when `z_{mn}^t = 1` (forward boost/drop mode):
flow is nonnegative in `[0, overline{φ}_{mn}]` and pressure ratio satisfies
`underline{γ}_{mn} ℘_m^t ≤ ℘_n^t ≤ overline{γ}_{mn} ℘_m^t`. -/
theorem nonPipe_dir_one_spec (hnp : IsNonPipeRelaxedFeasible net x)
    {e : C ⊕ R} {t : Fin net.horizon} (hz : x.zElem e t = 1) :
    0 ≤ x.phiElem e t ∧ x.phiElem e t ≤ net.phiElemMax e ∧
      x.wp (net.elemFrom e) t * net.gammaMin e ≤ x.wp (net.elemTo e) t ∧
      x.wp (net.elemTo e) t ≤ x.wp (net.elemFrom e) t * net.gammaMax e := by
  have hflow := hnp.elem_flow_bounds e t
  have hbu := hnp.boost_upper e t
  have hbl := hnp.boost_lower e t
  rw [hz] at hflow hbu hbl
  refine ⟨by linarith, by linarith, by linarith, by linarith⟩

/-- Compressor flow splitting when `z_{mn}^t = 1`: `φ_{mn}^{+,t} = φ_{mn}^t`, `φ_{mn}^{-,t} = 0`,
and `φ_{mn}^{c,t} = ν_{mn} φ_{mn}^t`. -/
theorem comp_dir_one_eq (hnp : IsNonPipeRelaxedFeasible net x)
    {c : C} {t : Fin net.horizon} (hz : x.zElem (Sum.inl c) t = 1) :
    x.phiCompMinus c t = 0 ∧ x.phiCompPlus c t = x.phiElem (Sum.inl c) t ∧
      x.phiCompTrap c t = net.compTrapCoeff c * x.phiElem (Sum.inl c) t := by
  have hm := hnp.comp_minus_bounds c t
  have hs := hnp.comp_flow_split c t
  have ht := hnp.comp_gas_trap c t
  rw [hz] at hm
  have hm0 : x.phiCompMinus c t = 0 := by linarith
  have hp : x.phiCompPlus c t = x.phiElem (Sum.inl c) t := by linarith
  refine ⟨hm0, hp, by rw [ht, hp]⟩

/-- Operational consequences for a non-pipe element when `z_{mn}^t = 0` (reverse bypass mode):
flow is nonpositive in `[-overline{φ}_{mn}, 0]` and nodal pressures equalize `℘_m^t = ℘_n^t`. -/
theorem nonPipe_dir_zero_spec (hnp : IsNonPipeRelaxedFeasible net x)
    {e : C ⊕ R} {t : Fin net.horizon} (hz : x.zElem e t = 0) :
    -net.phiElemMax e ≤ x.phiElem e t ∧ x.phiElem e t ≤ 0 ∧
      x.wp (net.elemFrom e) t = x.wp (net.elemTo e) t := by
  have hflow := hnp.elem_flow_bounds e t
  have hnu := hnp.noboost_upper e t
  have hnl := hnp.noboost_lower e t
  rw [hz] at hflow hnu hnl
  exact ⟨by linarith, by linarith, by linarith⟩

/-- Compressor flow splitting when `z_{mn}^t = 0`: `φ_{mn}^{+,t} = 0`, `φ_{mn}^{-,t} = φ_{mn}^t`,
and `φ_{mn}^{c,t} = 0`. -/
theorem comp_dir_zero_eq (hnp : IsNonPipeRelaxedFeasible net x)
    {c : C} {t : Fin net.horizon} (hz : x.zElem (Sum.inl c) t = 0) :
    x.phiCompPlus c t = 0 ∧ x.phiCompMinus c t = x.phiElem (Sum.inl c) t ∧
      x.phiCompTrap c t = 0 := by
  have hp := hnp.comp_plus_bounds c t
  have hs := hnp.comp_flow_split c t
  have ht := hnp.comp_gas_trap c t
  rw [hz] at hp
  have hp0 : x.phiCompPlus c t = 0 := by linarith
  have hm : x.phiCompMinus c t = x.phiElem (Sum.inl c) t := by linarith
  refine ⟨hp0, hm, by rw [ht, hp0, mul_zero]⟩

end NonPipeCharacterization



section SampleNetwork

/-! ### Non-Degenerate Coupled Multiperiod Example -/

/-- Non-degenerate 2-bus, 1-line, 1-GPG, 1-non-GPG, 3-gas-node, 1-pipe, 1-compressor, 1-supply,
2-period coupled electricity-and-gas network with nonzero transmission losses, positive gas flow,
nonzero compressor pressure boost, and dynamic linepack. -/
noncomputable def sampleNetwork :
    MoegfNetwork (Fin 2) (Fin 1) (Fin 1) (Fin 1) (Fin 3) (Fin 1) (Fin 1) Empty (Fin 1) where
  horizon := 2
  dt := 1
  fromBus _ := 0
  toBus _ := 1
  genBus := Sum.elim (fun _ ↦ 0) (fun _ ↦ 1)
  gpgNode _ := 1
  gShunt _ := 0
  pDemand i _ := if i = 0 then 0 else 10
  gLineFwd _ := 2
  bLineFwd _ := 10
  gLineRev _ := 2
  bLineRev _ := 10
  pLineMax _ := 20
  thetaMin _ := -1
  thetaMax _ := 1
  pGenMin _ := 0
  pGenMax _ := 20
  pRampDown _ := 20
  pRampUp _ := 20
  pGenInit := Sum.elim (fun _ ↦ 11) (fun _ ↦ 9)
  c0 _ := 1
  c1 _ := 2
  c2 _ := 0.1
  hhv := 40
  etaGpg _ := 0.5
  pipeFrom _ := 1
  pipeTo _ := 2
  elemFrom _ := 0
  elemTo _ := 1
  supNode _ := 0
  supCost _ := 0.5
  phiSupMin _ := 0
  phiSupMax _ := 20
  wpMin _ := 2
  wpMax _ := 10
  phiDemand m _ := if m = 2 then 4 else 0
  phiPipeMax _ := 10
  phiElemMax _ := 20
  weymouthPhi _ := 1
  linepackPsi _ := 2
  linepackInit _ :=
    2 * ((2 / 3 : ℝ) * (6 + 2 * Real.sqrt 5 - (12 * Real.sqrt 5) / (6 + 2 * Real.sqrt 5)))
  gammaMin _ := 1
  gammaMax _ := 2
  compTrapCoeff _ := 0.04

/-- Feasible 2-period dispatch on `sampleNetwork` with nonzero angle difference `θ_{01} = 1`,
positive pipe flow `φ = 4`, boosted compressor `z = 1` (`wp_0 = 4 → wp_1 = 6 → wp_2 = 2√5`),
and exact Weymouth and average-pressure nonlinearities. -/
noncomputable def sampleDispatch : MoegfDispatch sampleNetwork where
  pGen := Sum.elim (fun _ _ ↦ 11) (fun _ _ ↦ 1)
  pFwd _ _ := 11
  pRev _ _ := -9
  theta i _ := if i = 0 then 1 else 0
  wp m _ := if m = 0 then 4 else if m = 1 then 6 else 2 * Real.sqrt 5
  wpAvg _ _ := (2 / 3 : ℝ) * (6 + 2 * Real.sqrt 5 - (12 * Real.sqrt 5) / (6 + 2 * Real.sqrt 5))
  phiPipe _ _ := 4
  phiIn _ _ := 4
  phiOut _ _ := 4
  linepack _ _ :=
    2 * ((2 / 3 : ℝ) * (6 + 2 * Real.sqrt 5 - (12 * Real.sqrt 5) / (6 + 2 * Real.sqrt 5)))
  phiElem _ _ := 4.55
  zElem _ _ := 1
  phiCompTrap _ _ := 0.182
  phiCompPlus _ _ := 4.55
  phiCompMinus _ _ := 0
  phiGpg _ _ := 0.55
  phiSup _ _ := 4.55

/-- Joint satisfiability of `IsMoegfFeasible` on the non-degenerate coupled network
`sampleNetwork`. -/
theorem isMoegfFeasible_sampleDispatch :
    IsMoegfFeasible sampleNetwork sampleDispatch := by
  have hsq5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hsqrt5_lb : (2 : ℝ) < Real.sqrt 5 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hsqrt5_ub : Real.sqrt 5 < (3 : ℝ) := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 3)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro g t; rcases g with g | g <;> simp [sampleNetwork, sampleDispatch]
    · intro g t; rcases g with g | g <;> simp [sampleNetwork, sampleDispatch]; norm_num
    · intro g t; fin_cases t <;> rcases g with g | g <;>
        simp [prevPGen, sampleNetwork, sampleDispatch]; norm_num
    · intro g t; fin_cases t <;> rcases g with g | g <;>
        simp [prevPGen, sampleNetwork, sampleDispatch]; norm_num
    · intro e t; simp [sampleNetwork, sampleDispatch]; norm_num
    · intro e t; simp [sampleNetwork, sampleDispatch]; norm_num
    · intro e t; simp [branchAngleDiff, sampleNetwork, sampleDispatch]
    · intro e t; simp [branchAngleDiff, sampleNetwork, sampleDispatch]
    · intro i t; fin_cases i <;>
        simp [sampleNetwork, sampleDispatch]; norm_num
    · intro e t
      simp [elecFwdResidual, branchAngleDiff, sampleNetwork, sampleDispatch]; norm_num
    · intro e t
      simp [elecRevResidual, branchAngleDiff, sampleNetwork, sampleDispatch]; norm_num
  · intro g t; simp [sampleNetwork, sampleDispatch]; norm_num
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro s t; simp [sampleNetwork, sampleDispatch]; norm_num
    · intro m t
      fin_cases m
      · simp [sampleNetwork, sampleDispatch]; norm_num
      · simp [sampleNetwork, sampleDispatch]; norm_num
      · change (2 : ℝ) ≤ 2 * Real.sqrt 5 ∧ 2 * Real.sqrt 5 ≤ 10
        exact ⟨by linarith, by linarith⟩
    · intro m t; fin_cases m <;>
        simp [sampleNetwork, sampleDispatch]; norm_num
    · intro e t
      simp only [pipeFlowResidual, sampleNetwork, sampleDispatch]
      norm_num [abs_of_pos (by norm_num : (0 : ℝ) < 4)]
      nlinarith [hsq5]
    · intro e t; simp [sampleNetwork, sampleDispatch]; norm_num
    · intro e t
      simp only [avgPressureResidual, sampleNetwork, sampleDispatch]
      norm_num; ring
    · intro e t; simp [sampleNetwork, sampleDispatch]
    · intro e t; fin_cases t <;> simp [prevLinepack, sampleNetwork, sampleDispatch]
    · intro e t; simp [sampleNetwork, sampleDispatch]; norm_num
    · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro c t; simp [sampleNetwork, sampleDispatch]
      · intro c t; simp [sampleNetwork, sampleDispatch]; norm_num
      · intro c t; simp [sampleNetwork, sampleDispatch]; norm_num
      · intro c t; simp [sampleNetwork, sampleDispatch]
      · intro e t; rcases e with e | e <;> [skip; exact e.elim]
        simp [sampleNetwork, sampleDispatch]; norm_num
      · intro e t; rcases e with e | e <;> [skip; exact e.elim]
        simp [sampleNetwork, sampleDispatch]; norm_num
      · intro e t; rcases e with e | e <;> [skip; exact e.elim]
        simp [sampleNetwork, sampleDispatch]; norm_num
      · intro e t; rcases e with e | e <;> [skip; exact e.elim]
        simp [sampleNetwork, sampleDispatch]; norm_num
      · intro e t; rcases e with e | e <;> [skip; exact e.elim]
        simp [sampleNetwork, sampleDispatch]; norm_num
  · intro e t; simp [sampleDispatch]

/-- Pipe and pressure-bound parameters of `sampleNetwork` for downstream witness lemmas. -/
lemma sampleNetwork_pipe_eval :
    sampleNetwork.horizon = 2 ∧
    (∀ e, sampleNetwork.pipeFrom e = 1) ∧
    (∀ e, sampleNetwork.pipeTo e = 2) ∧
    (∀ m, sampleNetwork.wpMin m = 2) ∧
    (∀ m, sampleNetwork.wpMax m = 10) ∧
    (∀ e, sampleNetwork.phiPipeMax e = 10) ∧
    (∀ e, sampleNetwork.weymouthPhi e = 1) :=
  ⟨rfl, fun _ ↦ rfl, fun _ ↦ rfl, fun _ ↦ rfl, fun _ ↦ rfl, fun _ ↦ rfl, fun _ ↦ rfl⟩

/-- Pipeline flow, average-pressure, and node-0/1 pressure values of `sampleDispatch`. -/
lemma sampleDispatch_pipe_eval :
    (∀ e t, sampleDispatch.phiPipe e t = 4) ∧
    (∀ e t, sampleDispatch.wpAvg e t =
      (2 / 3 : ℝ) * (6 + 2 * Real.sqrt 5 - (12 * Real.sqrt 5) / (6 + 2 * Real.sqrt 5))) ∧
    (∀ t, sampleDispatch.wp 0 t = 4) ∧
    (∀ t, sampleDispatch.wp 1 t = 6) :=
  ⟨fun _ _ ↦ rfl, fun _ _ ↦ rfl, fun _ ↦ rfl, fun _ ↦ rfl⟩

/-- Any dispatch on `sampleNetwork` sharing non-pipe variables and node pressures `0, 1` with
`sampleDispatch` inherits `IsNonPipeRelaxedFeasible`. -/
lemma isNonPipeRelaxedFeasible_sample_of_eq {x : MoegfDispatch sampleNetwork}
    (h1 : x.phiElem = sampleDispatch.phiElem)
    (h2 : x.phiCompPlus = sampleDispatch.phiCompPlus)
    (h3 : x.phiCompMinus = sampleDispatch.phiCompMinus)
    (h4 : x.phiCompTrap = sampleDispatch.phiCompTrap)
    (h5 : x.zElem = sampleDispatch.zElem)
    (hwp0 : ∀ t, x.wp 0 t = sampleDispatch.wp 0 t)
    (hwp1 : ∀ t, x.wp 1 t = sampleDispatch.wp 1 t) :
    IsNonPipeRelaxedFeasible sampleNetwork x := by
  have hnp := isMoegfFeasible_sampleDispatch.gas.non_pipe
  have hef : ∀ e, sampleNetwork.elemFrom e = 0 := fun _ ↦ rfl
  have het : ∀ e, sampleNetwork.elemTo e = 1 := fun _ ↦ rfl
  refine ⟨fun c t ↦ by simpa only [h1, h2, h3] using hnp.comp_flow_split c t,
    fun c t ↦ by simpa only [h4, h2] using hnp.comp_gas_trap c t,
    fun c t ↦ by simpa only [h2, h5] using hnp.comp_plus_bounds c t,
    fun c t ↦ by simpa only [h3, h5] using hnp.comp_minus_bounds c t,
    fun e t ↦ by simpa only [h1, h5] using hnp.elem_flow_bounds e t,
    fun e t ↦ by simpa only [h5, hef, het, hwp0, hwp1] using hnp.boost_upper e t,
    fun e t ↦ by simpa only [h5, hef, het, hwp0, hwp1] using hnp.boost_lower e t,
    fun e t ↦ by simpa only [h5, hef, het, hwp0, hwp1] using hnp.noboost_upper e t,
    fun e t ↦ by simpa only [h5, hef, het, hwp0, hwp1] using hnp.noboost_lower e t⟩

end SampleNetwork

end MoegfModel

end

end Papers.arxiv_2106_13240

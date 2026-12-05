module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shourya Bose, Yu Zhang, "Load Restoration
   in Islanded Microgrids: Formulation and Solution Strategies", arXiv:2111.02054 (v4),
   https://arxiv.org/abs/2111.02054. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Data.Matrix.Mul
public import Mathlib.LinearAlgebra.Matrix.Defs
public import Papers.arxiv_2111_02054.ProblemFormulation
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Total-Differential Sensitivity Analysis and Microgrid CMDP Instantiation

Formalizes Section IV (CMDP state/action/observation variables, transitions, discounted reward,
total-differential sensitivity system, Remark 2 implicit derivative recovery, and Case-2 refutation
of Lemma 3) of Shourya Bose and Yu Zhang, *"Load Restoration in Islanded Microgrids: Formulation
and Solution Strategies"* (`arXiv:2111.02054v4`), under standard Lean axioms.

## Main declarations

- **CMDP Variables & Reward**: `cpoWindow`, `CPOState`, `CPOAction`, `CPOObservation`,
  `stateOfTrajectory`, `actionOfTrajectory`, `observationOfTrajectory`, `nextCPOState`,
  `nextCPOState_agrees_with_stateOfTrajectory`, `microgridCPOReward`,
  `microgridCPOReward_one_eq_objective`, `ActionCoord`, `ActionCoord.InWindow`, `CPOAction.coord`,
  `CPOAction.updateCoord`, `mtPowerPartialDeriv`, `hasDerivAt_action_pMT_coord`,
  `loadRhoPartialDeriv`, `hasDerivAt_action_loadRho_coord`.
- **Total-Differential System**: `TotalDifferential`, `TD1_ActiveBalance`–`TD9_DroopVoltage`,
  `TD4_ApparentPowerLiteral`, `TD9_DroopVoltageLiteral`, `TotalDifferentialSystem`,
  `TotalDifferentialSystemLiteral`, `hasDerivAt_apparentPower_gives_TD4`,
  `hasDerivAt_droopVoltage_gives_TD9`.
- **Counting Deficit, Network Conservation & Lemma 3 Refutation**: `ZeroOtherActionDiffs`,
  `totalDiffVarCount`, `actionVarCount`, `zeroedActionVarCount`, `freeDiffVarCount`,
  `actualTotalDiffEqCount`, `lemma3_actual_eq_vs_var_deficit`, `totalDiff_sum_buses_dP`,
  `totalDiff_sum_buses_dQ`, `lemma3_disproof_zero_target_diff_standby`,
  `lemma3_disproof_load_pickup_zero_diff_standby`, `implicit_total_differential_partial_deriv`,
  `implicit_total_differential_unique_of_leftInverse`.

## Source correspondence (`arXiv:2111.02054v4`, `main.tex`)

- CMDP state/action/observation & reward: Section IV, `main.tex:666–713`.
- Total-differential system: `\label{eq:totalDeriv}` (`main.tex:827–860`).
- Lemma 3 & Appendix D (Remark 2, counting): `\label{lemma:partialDerivative}`
  (`main.tex:864–869`, `1175–1212`).

## Formalization notes

1. **Case-1 discrepancies**: (a) `main.tex:712` prints $\gamma^{t - t'}$ whereas the intended
   discount factor is $\gamma^{t' - t}$ (`microgridCPOReward`); (b) `main.tex:835` prints
   $l_{ij,t} dv_{j,t}$ (`TD4_ApparentPowerLiteral`) rather than $l_{ij,t} dv_{i,t}$
   (`TD4_ApparentPower`, derived in `hasDerivAt_apparentPower_gives_TD4`); (c) `main.tex:853`
   prints $-2 k_Q \Re(ds_{i,t})$ (`TD9_DroopVoltageLiteral`) rather than $-2 k_Q \Im(ds_{i,t})$
   (`TD9_DroopVoltage`, derived in `hasDerivAt_droopVoltage_gives_TD9`).
2. **Case-2 refutation — Lemma 3** (`main.tex:864–869`, `1200–1212`): The actual scalar equation
   count `actualTotalDiffEqCount` exceeds `freeDiffVarCount` whenever
   $|\mathcal{N}^{\mathrm{ESS}}| + 2|\mathcal{N}^{\mathrm{droop}}| \ge 1$
   (`lemma3_actual_eq_vs_var_deficit`). Moreover, by global nodal power conservation
   (`totalDiff_sum_buses_dP`), on every radial network at any zero-flow standby state, every
   solution with `ZeroOtherActionDiffs` forces the target differential $db = 0$ for both MT active
   power (`lemma3_disproof_zero_target_diff_standby`) and load pickup ratio
   (`lemma3_disproof_load_pickup_zero_diff_standby`) under both repaired and literal systems.
-/

public section

namespace Papers.arxiv_2111_02054

open scoped BigOperators Matrix

variable {Bus : Type*}

/-! ### Section 1: Microgrid CMDP State, Action, Observation Variables & Deterministic Transition -/

/-- The CPO look-ahead time window $\{t, \dots, t + H - 1\} = [t, t + H) \cap \mathbb{N}$. -/
@[expose] def cpoWindow (t H : ℕ) : Finset ℕ := Finset.Ico t (t + H)
/-- Unfolding lemma for `cpoWindow`. -/
theorem cpoWindow_def (t H : ℕ) : cpoWindow t H = Finset.Ico t (t + H) := by rfl
/-- Membership in the CPO look-ahead window `cpoWindow t H`. -/
@[simp, grind =] theorem mem_cpoWindow {t H k : ℕ} :
    k ∈ cpoWindow t H ↔ t ≤ k ∧ k < t + H := Finset.mem_Ico
/-- The initial step $t$ belongs to `cpoWindow t H` whenever $1 \le H$. -/
theorem self_mem_cpoWindow (t : ℕ) {H : ℕ} (hH : 1 ≤ H) : t ∈ cpoWindow t H :=
  mem_cpoWindow.mpr ⟨le_rfl, by omega⟩
/-- The look-ahead window `cpoWindow t H` is nonempty whenever $1 \le H$. -/
theorem cpoWindow_nonempty (t : ℕ) {H : ℕ} (hH : 1 ≤ H) : (cpoWindow t H).Nonempty :=
  ⟨t, self_mem_cpoWindow t hH⟩
/-- The cardinality of `cpoWindow t H` is $H$. -/
@[simp] theorem card_cpoWindow (t H : ℕ) : (cpoWindow t H).card = H := by
  rw [cpoWindow_def, Nat.card_Ico, Nat.add_sub_cancel_left]

/-- The CMDP state vector $\mathbf{x}_t$ at time step $t$. -/
structure CPOState (Bus : Type*) where
  /-- Prior-step ESS state of charge $\mathcal{S}_{i,t-1}$. -/
  prevSoC : Bus → ℝ
  /-- Prior-step MT remaining fuel reserve $\zeta_{i,t-1}$. -/
  prevFuel : Bus → ℝ
  /-- Prior-step load pickup ratio $\rho_{i,t-1}$. -/
  prevRho : Bus → ℝ
  /-- Look-ahead active load demand forecasts $\hat{P}^{\mathrm{L}}_{i,k}$. -/
  pLoadWindow : Bus → ℕ → ℝ
  /-- Look-ahead reactive load demand forecasts $\hat{Q}^{\mathrm{L}}_{i,k}$. -/
  qLoadWindow : Bus → ℕ → ℝ
  /-- Look-ahead renewable active power forecasts $\hat{P}^{\mathrm{RES}}_{i,k}$. -/
  pRESWindow : Bus → ℕ → ℝ

/-- The CMDP action vector $\mathbf{u}_t$ collecting RES, MT, load pickup, and ESS controls. -/
structure CPOAction (Bus : Type*) where
  /-- Complex RES power injections $s_{i,k} \in \mathbb{C}$. -/
  sRES : Bus → ℕ → ℂ
  /-- Complex MT power injections $s_{i,k} \in \mathbb{C}$. -/
  sMT : Bus → ℕ → ℂ
  /-- Load pickup ratios $\rho_{i,k} \in \mathbb{R}$. -/
  rhoLoad : Bus → ℕ → ℝ
  /-- ESS charging powers $P^{\mathrm{ch}}_{i,k}$. -/
  pCh : Bus → ℕ → ℝ
  /-- ESS discharging powers $P^{\mathrm{dis}}_{i,k}$. -/
  pDis : Bus → ℕ → ℝ
  /-- ESS reactive power outputs $\Im(s_{i,k})$. -/
  qESS : Bus → ℕ → ℝ

/-- The CMDP observation vector $\mathbf{o}_t = \mathcal{X}_t \setminus \{\mathbf{u}_t\}$. -/
structure CPOObservation (Bus : Type*) where
  /-- Complex load nodal power injections $s_{i,k}$ for load buses. -/
  sLoad : Bus → ℕ → ℂ
  /-- ESS net real power injections $\Re(s_{i,k})$. -/
  pESS : Bus → ℕ → ℝ
  /-- Nodal squared voltage magnitudes $v_{i,k}$. -/
  v : Bus → ℕ → ℝ
  /-- Complex sending-end branch power flows $S_{ij,k}$. -/
  SLine : Bus × Bus → ℕ → ℂ
  /-- Branch squared current magnitudes $l_{ij,k}$. -/
  lLine : Bus × Bus → ℕ → ℝ
  /-- MT remaining fuel reserves $\zeta_{i,k}$. -/
  fuel : Bus → ℕ → ℝ
  /-- ESS states of charge $\mathcal{S}_{i,k}$. -/
  soc : Bus → ℕ → ℝ
  /-- RES active power curtailment ratios $\kappa_{i,k}$. -/
  kappa : Bus → ℕ → ℝ
  /-- System AC frequency $\omega_k$. -/
  omega : ℕ → ℝ

/-- Extraction of the CMDP state $\mathbf{x}_t$ at step $t$ from `params` and trajectory `X`. -/
def stateOfTrajectory (params : SystemParams Bus) (X : DecisionTrajectory Bus)
    (t : ℕ) : CPOState Bus where
  prevSoC i := X.soc i (t - 1); prevFuel i := X.fuel i (t - 1); prevRho i := X.rho i (t - 1)
  pLoadWindow := params.pLoadForecast; qLoadWindow := params.qLoadForecast
  pRESWindow := params.pRESForecast

/-- Extraction of the CMDP control action $\mathbf{u}_t$ from a decision trajectory `X`. -/
def actionOfTrajectory (X : DecisionTrajectory Bus) : CPOAction Bus where
  sRES := X.s; sMT := X.s; rhoLoad := X.rho; pCh := X.pCh; pDis := X.pDis; qESS := X.Q

/-- Extraction of the CMDP observation variables $\mathbf{o}_t$ from a decision trajectory `X`. -/
def observationOfTrajectory (X : DecisionTrajectory Bus) : CPOObservation Bus where
  sLoad := X.s; pESS := X.P; v := X.v; SLine := X.SLine; lLine := X.lLine
  fuel := X.fuel; soc := X.soc; kappa := X.kappa; omega := X.omega

/-- Deterministic next-state transition map computing $\mathbf{x}_{t+1}$ from $\mathbf{x}_t$ and
$\mathbf{u}_t$ at step $t$. -/
noncomputable def nextCPOState (params : SystemParams Bus) (s : CPOState Bus) (a : CPOAction Bus)
    (t : ℕ) : CPOState Bus where
  prevSoC i := s.prevSoC i + params.etaCh i * a.pCh i t * params.deltaT -
    (1 / params.etaDis i) * a.pDis i t * params.deltaT
  prevFuel i := s.prevFuel i - params.tau i * (a.sMT i t).re
  prevRho i := a.rhoLoad i t
  pLoadWindow := params.pLoadForecast; qLoadWindow := params.qLoadForecast
  pRESWindow := params.pRESForecast

/-- Knowledge of $\mathbf{x}_t$ and $\mathbf{u}_t$ at step $t$ deterministically recovers
$\mathbf{x}_{t+1}$ whenever the single-step ESS SoC and MT fuel transition equations hold. -/
theorem nextCPOState_agrees_with_stateOfTrajectory [DecidableEq Bus]
    (G : MicrogridNetwork Bus) (params : SystemParams Bus) (X : DecisionTrajectory Bus) (t : ℕ)
    (hFuelStep : ∀ i ∈ G.mtBuses,
      X.fuel i t = X.fuel i (t - 1) - params.tau i * (X.s i t).re)
    (hSoCStep : ∀ i ∈ G.essBuses,
      X.soc i t = X.soc i (t - 1) + params.etaCh i * X.pCh i t * params.deltaT -
        (1 / params.etaDis i) * X.pDis i t * params.deltaT) :
    let nxt := nextCPOState params (stateOfTrajectory params X t) (actionOfTrajectory X) t
    let st1 := stateOfTrajectory params X (t + 1)
    (∀ i ∈ G.essBuses, nxt.prevSoC i = st1.prevSoC i) ∧
    (∀ i ∈ G.mtBuses, nxt.prevFuel i = st1.prevFuel i) ∧
    nxt.prevRho = st1.prevRho ∧ nxt.pLoadWindow = st1.pLoadWindow ∧
    nxt.qLoadWindow = st1.qLoadWindow ∧ nxt.pRESWindow = st1.pRESWindow := by
  refine ⟨fun i hi => ?_, fun i hi => ?_, rfl, rfl, rfl, rfl⟩
  · simpa [nextCPOState, stateOfTrajectory, actionOfTrajectory] using (hSoCStep i hi).symm
  · simpa [nextCPOState, stateOfTrajectory, actionOfTrajectory] using (hFuelStep i hi).symm

/-! ### Section 2: Discounted Microgrid Look-Ahead Reward & Action Coordinate Derivatives -/

/-- Discounted look-ahead reward over `cpoWindow t H`, using the intended non-increasing discount
weights $\gamma^{k - t}$ (fixing the $\gamma^{t - t'}$ sign typo in the source display). -/
def microgridCPOReward [DecidableEq Bus] (G : MicrogridNetwork Bus) (params : SystemParams Bus)
    (gamma : ℝ) (t H : ℕ) (X : DecisionTrajectory Bus) : ℝ :=
  ∑ k ∈ cpoWindow t H, gamma ^ (k - t) * stepObjective G params X k

/-- Unfolding lemma for `microgridCPOReward`. -/
theorem microgridCPOReward_def [DecidableEq Bus] (G : MicrogridNetwork Bus)
    (params : SystemParams Bus) (gamma : ℝ) (t H : ℕ) (X : DecisionTrajectory Bus) :
    microgridCPOReward G params gamma t H X =
      ∑ k ∈ cpoWindow t H, gamma ^ (k - t) * stepObjective G params X k := by rfl

/-- With $\gamma = 1$, $t = 1$, and $H = T$, `microgridCPOReward` equals `objective`. -/
theorem microgridCPOReward_one_eq_objective [DecidableEq Bus]
    (G : MicrogridNetwork Bus) (params : SystemParams Bus) (X : DecisionTrajectory Bus) :
    microgridCPOReward G params 1 1 params.T X = objective G params X := by
  rw [microgridCPOReward_def, objective_def]
  have hWin : cpoWindow 1 params.T = timeHorizon params.T := by
    ext k; simp only [mem_cpoWindow, mem_timeHorizon]; omega
  rw [hWin]; exact Finset.sum_congr rfl fun _ _ => by simp

/-- Enumeration of scalar action coordinate indices $b \in \mathbf{u}_t$. -/
inductive ActionCoord (Bus : Type*) where
  /-- RES active power coordinate $\Re(s_{i,k})$. -/
  | resP (i : Bus) (k : ℕ)
  /-- RES reactive power coordinate $\Im(s_{i,k})$. -/
  | resQ (i : Bus) (k : ℕ)
  /-- MT active power coordinate $\Re(s_{i,k})$. -/
  | mtP (i : Bus) (k : ℕ)
  /-- MT reactive power coordinate $\Im(s_{i,k})$. -/
  | mtQ (i : Bus) (k : ℕ)
  /-- Load pickup ratio coordinate $\rho_{i,k}$. -/
  | loadRho (i : Bus) (k : ℕ)
  /-- ESS charging power coordinate $P^{\mathrm{ch}}_{i,k}$. -/
  | essPCh (i : Bus) (k : ℕ)
  /-- ESS discharging power coordinate $P^{\mathrm{dis}}_{i,k}$. -/
  | essPDis (i : Bus) (k : ℕ)
  /-- ESS reactive power coordinate $\Im(s_{i,k})$. -/
  | essQ (i : Bus) (k : ℕ)
  deriving DecidableEq

/-- Predicate specifying that an action coordinate belongs to its device bus set and window $W$. -/
@[expose] def ActionCoord.InWindow [DecidableEq Bus] (G : MicrogridNetwork Bus) (W : Finset ℕ) :
    ActionCoord Bus → Prop
  | .resP i k | .resQ i k => i ∈ G.resBuses ∧ k ∈ W
  | .mtP i k | .mtQ i k => i ∈ G.mtBuses ∧ k ∈ W
  | .loadRho i k => i ∈ G.loadBuses ∧ k ∈ W
  | .essPCh i k | .essPDis i k | .essQ i k => i ∈ G.essBuses ∧ k ∈ W

/-- Projection of a `CPOAction` onto a scalar action coordinate. -/
@[expose] def CPOAction.coord (a : CPOAction Bus) : ActionCoord Bus → ℝ
  | .resP i k => (a.sRES i k).re | .resQ i k => (a.sRES i k).im
  | .mtP i k => (a.sMT i k).re | .mtQ i k => (a.sMT i k).im
  | .loadRho i k => a.rhoLoad i k
  | .essPCh i k => a.pCh i k | .essPDis i k => a.pDis i k | .essQ i k => a.qESS i k

/-- Coordinate update replacing the scalar entry at `coord` of an action `a` with `x : ℝ`. -/
def CPOAction.updateCoord [DecidableEq Bus] (a : CPOAction Bus) (coord : ActionCoord Bus)
    (x : ℝ) : CPOAction Bus :=
  match coord with
  | .resP i₀ k₀ =>
      { a with sRES := fun i k => if i = i₀ ∧ k = k₀ then ⟨x, (a.sRES i k).im⟩ else a.sRES i k }
  | .resQ i₀ k₀ =>
      { a with sRES := fun i k => if i = i₀ ∧ k = k₀ then ⟨(a.sRES i k).re, x⟩ else a.sRES i k }
  | .mtP i₀ k₀ =>
      { a with sMT := fun i k => if i = i₀ ∧ k = k₀ then ⟨x, (a.sMT i k).im⟩ else a.sMT i k }
  | .mtQ i₀ k₀ =>
      { a with sMT := fun i k => if i = i₀ ∧ k = k₀ then ⟨(a.sMT i k).re, x⟩ else a.sMT i k }
  | .loadRho i₀ k₀ =>
      { a with rhoLoad := fun i k => if i = i₀ ∧ k = k₀ then x else a.rhoLoad i k }
  | .essPCh i₀ k₀ => { a with pCh := fun i k => if i = i₀ ∧ k = k₀ then x else a.pCh i k }
  | .essPDis i₀ k₀ => { a with pDis := fun i k => if i = i₀ ∧ k = k₀ then x else a.pDis i k }
  | .essQ i₀ k₀ => { a with qESS := fun i k => if i = i₀ ∧ k = k₀ then x else a.qESS i k }

/-- Closed-form partial derivative $\frac{\partial \Re(s_{i,k})}{\partial b}$ of MT real power. -/
def mtPowerPartialDeriv [DecidableEq Bus] (i : Bus) (k : ℕ) (coord : ActionCoord Bus) : ℝ :=
  if coord = ActionCoord.mtP i k then 1 else 0
/-- Unfolding lemma for `mtPowerPartialDeriv`. -/
theorem mtPowerPartialDeriv_def [DecidableEq Bus] (i : Bus) (k : ℕ) (coord : ActionCoord Bus) :
    mtPowerPartialDeriv i k coord = if coord = ActionCoord.mtP i k then 1 else 0 := by rfl
/-- The partial derivative of MT active power with respect to itself is $1$. -/
@[simp] theorem mtPowerPartialDeriv_self [DecidableEq Bus] (i : Bus) (k : ℕ) :
    mtPowerPartialDeriv i k (ActionCoord.mtP i k) = 1 := by simp [mtPowerPartialDeriv]
/-- The partial derivative of MT active power with respect to any other coordinate is $0$. -/
theorem mtPowerPartialDeriv_of_ne [DecidableEq Bus] {i : Bus} {k : ℕ} {coord : ActionCoord Bus}
    (h : coord ≠ ActionCoord.mtP i k) : mtPowerPartialDeriv i k coord = 0 := by
  simp [mtPowerPartialDeriv, h]

/-- Exact derivative verification for microturbine real power along any action coordinate. -/
theorem hasDerivAt_action_pMT_coord [DecidableEq Bus] (a : CPOAction Bus) (i : Bus) (k : ℕ)
    (coord : ActionCoord Bus) (x : ℝ) :
    HasDerivAt (fun z : ℝ => ((a.updateCoord coord z).sMT i k).re)
      (mtPowerPartialDeriv i k coord) x := by
  cases coord with
  | mtP i₀ k₀ =>
    by_cases h : i = i₀ ∧ k = k₀
    · rcases h with ⟨rfl, rfl⟩
      simpa [CPOAction.updateCoord, mtPowerPartialDeriv] using hasDerivAt_id' x
    · have hne : ActionCoord.mtP i₀ k₀ ≠ ActionCoord.mtP i k := fun heq => by
        injection heq with hi hk; exact h ⟨hi.symm, hk.symm⟩
      simpa [CPOAction.updateCoord, h, mtPowerPartialDeriv_of_ne hne] using
        hasDerivAt_const x (a.sMT i k).re
  | mtQ i₀ k₀ =>
    by_cases h : i = i₀ ∧ k = k₀
    · simpa [CPOAction.updateCoord, h, mtPowerPartialDeriv] using
        hasDerivAt_const x (a.sMT i k).re
    · simpa [CPOAction.updateCoord, h, mtPowerPartialDeriv] using
        hasDerivAt_const x (a.sMT i k).re
  | _ => simpa [CPOAction.updateCoord, mtPowerPartialDeriv] using
      hasDerivAt_const x (a.sMT i k).re

/-- Closed-form partial derivative $\frac{\partial \rho_{i,k}}{\partial b}$ of load pickup ratio. -/
def loadRhoPartialDeriv [DecidableEq Bus] (i : Bus) (k : ℕ) (coord : ActionCoord Bus) : ℝ :=
  if coord = ActionCoord.loadRho i k then 1 else 0
/-- Unfolding lemma for `loadRhoPartialDeriv`. -/
theorem loadRhoPartialDeriv_def [DecidableEq Bus] (i : Bus) (k : ℕ) (coord : ActionCoord Bus) :
    loadRhoPartialDeriv i k coord = if coord = ActionCoord.loadRho i k then 1 else 0 := by rfl
/-- The partial derivative of $\rho_{i,k}$ with respect to itself is $1$. -/
@[simp] theorem loadRhoPartialDeriv_self [DecidableEq Bus] (i : Bus) (k : ℕ) :
    loadRhoPartialDeriv i k (ActionCoord.loadRho i k) = 1 := by simp [loadRhoPartialDeriv]
/-- The partial derivative of $\rho_{i,k}$ with respect to any other coordinate is $0$. -/
theorem loadRhoPartialDeriv_of_ne [DecidableEq Bus] {i : Bus} {k : ℕ} {coord : ActionCoord Bus}
    (h : coord ≠ ActionCoord.loadRho i k) : loadRhoPartialDeriv i k coord = 0 := by
  simp [loadRhoPartialDeriv, h]

/-- Exact derivative verification for load pickup ratio along any action coordinate. -/
theorem hasDerivAt_action_loadRho_coord [DecidableEq Bus] (a : CPOAction Bus) (i : Bus) (k : ℕ)
    (coord : ActionCoord Bus) (x : ℝ) :
    HasDerivAt (fun z : ℝ => (a.updateCoord coord z).rhoLoad i k)
      (loadRhoPartialDeriv i k coord) x := by
  cases coord with
  | loadRho i₀ k₀ =>
    by_cases h : i = i₀ ∧ k = k₀
    · rcases h with ⟨rfl, rfl⟩
      simpa [CPOAction.updateCoord, loadRhoPartialDeriv] using hasDerivAt_id' x
    · have hne : ActionCoord.loadRho i₀ k₀ ≠ ActionCoord.loadRho i k := fun heq => by
        injection heq with hi hk; exact h ⟨hi.symm, hk.symm⟩
      simpa [CPOAction.updateCoord, h, loadRhoPartialDeriv_of_ne hne] using
        hasDerivAt_const x (a.rhoLoad i k)
  | _ => simpa [CPOAction.updateCoord, loadRhoPartialDeriv] using
      hasDerivAt_const x (a.rhoLoad i k)

/-! ### Section 3: Homogeneous Linear Total-Differential System (Repaired & Literal) -/

/-- Total differential bundle collecting all scalar differentials of the microgrid state, action,
and observation variables over time. -/
@[ext] structure TotalDifferential (Bus : Type*) where
  /-- Differential $dP_{i,k} = \Re(ds_{i,k})$ of nodal active power injection. -/
  dP : Bus → ℕ → ℝ
  /-- Differential $dQ_{i,k} = \Im(ds_{i,k})$ of nodal reactive power injection. -/
  dQ : Bus → ℕ → ℝ
  /-- Differential $dv_{i,k}$ of squared nodal voltage magnitude. -/
  dv : Bus → ℕ → ℝ
  /-- Differential $dP_{ij,k} = \Re(dS_{ij,k})$ of branch active power flow. -/
  dPLine : Bus × Bus → ℕ → ℝ
  /-- Differential $dQ_{ij,k} = \Im(dS_{ij,k})$ of branch reactive power flow. -/
  dQLine : Bus × Bus → ℕ → ℝ
  /-- Differential $dl_{ij,k}$ of squared branch current magnitude. -/
  dlLine : Bus × Bus → ℕ → ℝ
  /-- Differential $dP^{\mathrm{ch}}_{i,k}$ of ESS charging power. -/
  dPCh : Bus → ℕ → ℝ
  /-- Differential $dP^{\mathrm{dis}}_{i,k}$ of ESS discharging power. -/
  dPDis : Bus → ℕ → ℝ
  /-- Differential $d\mathcal{S}_{i,k}$ of ESS state of charge. -/
  dSoC : Bus → ℕ → ℝ
  /-- Differential $d\zeta_{i,k}$ of MT remaining fuel reserve. -/
  dFuel : Bus → ℕ → ℝ
  /-- Differential $d\rho_{i,k}$ of load pickup ratio. -/
  dRho : Bus → ℕ → ℝ
  /-- Differential $d\kappa_{i,k}$ of RES curtailment ratio. -/
  dKappa : Bus → ℕ → ℝ
  /-- Differential $d\omega_k$ of system AC frequency. -/
  dOmega : ℕ → ℝ

namespace TotalDifferential

/-- The identically zero total differential vector. -/
@[expose] def zero : TotalDifferential Bus where
  dP _ _ := 0; dQ _ _ := 0; dv _ _ := 0; dPLine _ _ := 0; dQLine _ _ := 0
  dlLine _ _ := 0; dPCh _ _ := 0; dPDis _ _ := 0; dSoC _ _ := 0; dFuel _ _ := 0
  dRho _ _ := 0; dKappa _ _ := 0; dOmega _ := 0

/-- Componentwise addition of two total differential vectors. -/
@[expose] def add (d₁ d₂ : TotalDifferential Bus) : TotalDifferential Bus where
  dP i k := d₁.dP i k + d₂.dP i k; dQ i k := d₁.dQ i k + d₂.dQ i k
  dv i k := d₁.dv i k + d₂.dv i k; dPLine e k := d₁.dPLine e k + d₂.dPLine e k
  dQLine e k := d₁.dQLine e k + d₂.dQLine e k; dlLine e k := d₁.dlLine e k + d₂.dlLine e k
  dPCh i k := d₁.dPCh i k + d₂.dPCh i k; dPDis i k := d₁.dPDis i k + d₂.dPDis i k
  dSoC i k := d₁.dSoC i k + d₂.dSoC i k; dFuel i k := d₁.dFuel i k + d₂.dFuel i k
  dRho i k := d₁.dRho i k + d₂.dRho i k; dKappa i k := d₁.dKappa i k + d₂.dKappa i k
  dOmega k := d₁.dOmega k + d₂.dOmega k

/-- Componentwise scalar multiplication of a total differential vector by $c \in \mathbb{R}$. -/
@[expose] def smul (c : ℝ) (d : TotalDifferential Bus) : TotalDifferential Bus where
  dP i k := c * d.dP i k; dQ i k := c * d.dQ i k; dv i k := c * d.dv i k
  dPLine e k := c * d.dPLine e k; dQLine e k := c * d.dQLine e k; dlLine e k := c * d.dlLine e k
  dPCh i k := c * d.dPCh i k; dPDis i k := c * d.dPDis i k
  dSoC i k := c * d.dSoC i k; dFuel i k := c * d.dFuel i k
  dRho i k := c * d.dRho i k; dKappa i k := c * d.dKappa i k; dOmega k := c * d.dOmega k

/-- Evaluation of the action differential $db$ corresponding to an action coordinate. -/
@[expose] def coord (d : TotalDifferential Bus) : ActionCoord Bus → ℝ
  | .resP i k | .mtP i k => d.dP i k
  | .resQ i k | .mtQ i k | .essQ i k => d.dQ i k
  | .loadRho i k => d.dRho i k
  | .essPCh i k => d.dPCh i k
  | .essPDis i k => d.dPDis i k

/-- Action coordinate evaluation on `TotalDifferential.zero` is identically zero. -/
@[simp] theorem coord_zero (c : ActionCoord Bus) : (zero : TotalDifferential Bus).coord c = 0 := by
  cases c <;> rfl
/-- Action coordinate evaluation is additive with respect to `TotalDifferential.add`. -/
@[simp] theorem coord_add (d₁ d₂ : TotalDifferential Bus) (c : ActionCoord Bus) :
    (add d₁ d₂).coord c = d₁.coord c + d₂.coord c := by cases c <;> rfl
/-- Action coordinate evaluation is homogeneous with respect to `TotalDifferential.smul`. -/
@[simp] theorem coord_smul (r : ℝ) (d : TotalDifferential Bus) (c : ActionCoord Bus) :
    (smul r d).coord c = r * d.coord c := by cases c <;> rfl

end TotalDifferential

variable [DecidableEq Bus]

/-- Total differential of the DistFlow nodal active power balance equation over window $W$. -/
@[expose] def TD1_ActiveBalance (G : MicrogridNetwork Bus) (params : SystemParams Bus)
    (W : Finset ℕ) (d : TotalDifferential Bus) : Prop :=
  ∀ k ∈ W, ∀ i ∈ G.buses, d.dP i k = (∑ j ∈ G.outNeighbors i, d.dPLine (i, j) k) -
    ∑ h ∈ G.inNeighbors i, (d.dPLine (h, i) k - params.r (h, i) * d.dlLine (h, i) k)

/-- Total differential of the DistFlow nodal reactive power balance equation over window $W$. -/
@[expose] def TD2_ReactiveBalance (G : MicrogridNetwork Bus) (params : SystemParams Bus)
    (W : Finset ℕ) (d : TotalDifferential Bus) : Prop :=
  ∀ k ∈ W, ∀ i ∈ G.buses, d.dQ i k = (∑ j ∈ G.outNeighbors i, d.dQLine (i, j) k) -
    ∑ h ∈ G.inNeighbors i, (d.dQLine (h, i) k - params.x (h, i) * d.dlLine (h, i) k)

/-- Total differential of the DistFlow branch voltage drop equation over window $W$. -/
@[expose] def TD3_VoltageDrop (G : MicrogridNetwork Bus) (params : SystemParams Bus)
    (W : Finset ℕ) (d : TotalDifferential Bus) : Prop :=
  ∀ k ∈ W, ∀ e ∈ G.lines, d.dv e.2 k =
    d.dv e.1 k - 2 * (params.r e * d.dPLine e k + params.x e * d.dQLine e k) +
      (params.r e ^ 2 + params.x e ^ 2) * d.dlLine e k

/-- Repaired total differential of $l_{ij,k} v_{i,k} = |S_{ij,k}|^2$ with sending-end $dv_{i,k}$. -/
@[expose] def TD4_ApparentPower (G : MicrogridNetwork Bus) (X : DecisionTrajectory Bus)
    (W : Finset ℕ) (d : TotalDifferential Bus) : Prop :=
  ∀ k ∈ W, ∀ e ∈ G.lines, d.dlLine e k * X.v e.1 k + X.lLine e k * d.dv e.1 k =
    2 * (X.pLine e k * d.dPLine e k + X.qLine e k * d.dQLine e k)

/-- Literal total differential of the branch apparent power relation using receiving-end
$dv_{j,k}$. -/
@[expose] def TD4_ApparentPowerLiteral (G : MicrogridNetwork Bus) (X : DecisionTrajectory Bus)
    (W : Finset ℕ) (d : TotalDifferential Bus) : Prop :=
  ∀ k ∈ W, ∀ e ∈ G.lines, d.dlLine e k * X.v e.1 k + X.lLine e k * d.dv e.2 k =
    2 * (X.pLine e k * d.dPLine e k + X.qLine e k * d.dQLine e k)

/-- Total differential of the ESS charge/discharge complementarity relation over window $W$. -/
@[expose] def TD5a_ESSComplementarity (G : MicrogridNetwork Bus) (X : DecisionTrajectory Bus)
    (W : Finset ℕ) (d : TotalDifferential Bus) : Prop :=
  ∀ k ∈ W, ∀ i ∈ G.essBuses, X.pDis i k * d.dPCh i k + d.dPDis i k * X.pCh i k = 0

/-- Total differential of the ESS net real power injection equation over window $W$. -/
@[expose] def TD5_ESSNetInjection (G : MicrogridNetwork Bus) (W : Finset ℕ)
    (d : TotalDifferential Bus) : Prop :=
  ∀ k ∈ W, ∀ i ∈ G.essBuses, d.dP i k = d.dPDis i k - d.dPCh i k

/-- Total differential of the ESS state-of-charge evolution equation over window $W$. -/
@[expose] def TD6_SoCEvolution (G : MicrogridNetwork Bus) (params : SystemParams Bus)
    (W : Finset ℕ) (d : TotalDifferential Bus) : Prop :=
  ∀ k ∈ W, ∀ i ∈ G.essBuses, d.dSoC i (k + 1) =
    d.dSoC i k + (params.etaCh i * params.deltaT) * d.dPCh i k -
      (params.deltaT / params.etaDis i) * d.dPDis i k

/-- Total differential of the microturbine remaining-fuel evolution equation over window $W$. -/
@[expose] def TD7_MTFuelEvolution (G : MicrogridNetwork Bus) (params : SystemParams Bus)
    (W : Finset ℕ) (d : TotalDifferential Bus) : Prop :=
  ∀ k ∈ W, ∀ i ∈ G.mtBuses, d.dFuel i (k + 1) = d.dFuel i k - params.tau i * d.dP i k

/-- Total differential of the constant-power-factor load pickup equations over window $W$. -/
@[expose] def TD8a_LoadPF (G : MicrogridNetwork Bus) (params : SystemParams Bus)
    (W : Finset ℕ) (d : TotalDifferential Bus) : Prop :=
  ∀ k ∈ W, ∀ i ∈ G.loadBuses,
    d.dP i k = -(d.dRho i k * params.pLoadForecast i k) ∧
    d.dQ i k = -(d.dRho i k * params.qLoadForecast i k)

/-- Total differential of the RES curtailment active power equation over window $W$. -/
@[expose] def TD8b_RESCurtailment (G : MicrogridNetwork Bus) (params : SystemParams Bus)
    (W : Finset ℕ) (d : TotalDifferential Bus) : Prop :=
  ∀ k ∈ W, ∀ i ∈ G.resBuses, d.dP i k = -(d.dKappa i k * params.pRESForecast i k)

/-- Total differential of the frequency droop equation over window $W$. -/
@[expose] def TD8_DroopFreq (G : MicrogridNetwork Bus) (params : SystemParams Bus)
    (W : Finset ℕ) (d : TotalDifferential Bus) : Prop :=
  ∀ k ∈ W, ∀ i ∈ G.droopBuses, d.dOmega k = -params.kP * d.dP i k

/-- Repaired total differential of the voltage droop equation using reactive power $dQ_{i,k}$. -/
@[expose] def TD9_DroopVoltage (G : MicrogridNetwork Bus) (params : SystemParams Bus)
    (X : DecisionTrajectory Bus) (W : Finset ℕ) (d : TotalDifferential Bus) : Prop :=
  ∀ k ∈ W, ∀ i ∈ G.droopBuses,
    (Real.sqrt (X.v i k))⁻¹ * d.dv i k = -2 * params.kQ * d.dQ i k

/-- Literal total differential of the voltage droop equation using real power $dP_{i,k}$. -/
@[expose] def TD9_DroopVoltageLiteral (G : MicrogridNetwork Bus) (params : SystemParams Bus)
    (X : DecisionTrajectory Bus) (W : Finset ℕ) (d : TotalDifferential Bus) : Prop :=
  ∀ k ∈ W, ∀ i ∈ G.droopBuses,
    (Real.sqrt (X.v i k))⁻¹ * d.dv i k = -2 * params.kQ * d.dP i k

/-- Homogeneous linear total-differential system with repaired `TD4_ApparentPower` and
`TD9_DroopVoltage`. -/
structure TotalDifferentialSystem (G : MicrogridNetwork Bus) (params : SystemParams Bus)
    (X : DecisionTrajectory Bus) (W : Finset ℕ) (d : TotalDifferential Bus) : Prop where
  /-- Active power balance differential. -/
  td1 : TD1_ActiveBalance G params W d
  /-- Reactive power balance differential. -/
  td2 : TD2_ReactiveBalance G params W d
  /-- Branch voltage drop differential. -/
  td3 : TD3_VoltageDrop G params W d
  /-- Repaired branch apparent power differential. -/
  td4 : TD4_ApparentPower G X W d
  /-- ESS complementarity differential. -/
  td5a : TD5a_ESSComplementarity G X W d
  /-- ESS net active power injection differential. -/
  td5 : TD5_ESSNetInjection G W d
  /-- ESS state-of-charge evolution differential. -/
  td6 : TD6_SoCEvolution G params W d
  /-- MT remaining-fuel evolution differential. -/
  td7 : TD7_MTFuelEvolution G params W d
  /-- Load constant-power-factor differential. -/
  td8a : TD8a_LoadPF G params W d
  /-- RES curtailment differential. -/
  td8b : TD8b_RESCurtailment G params W d
  /-- Frequency droop differential. -/
  td8 : TD8_DroopFreq G params W d
  /-- Repaired voltage droop differential. -/
  td9 : TD9_DroopVoltage G params X W d

/-- Homogeneous linear total-differential system with literal `TD4_ApparentPowerLiteral` and
`TD9_DroopVoltageLiteral`. -/
structure TotalDifferentialSystemLiteral (G : MicrogridNetwork Bus) (params : SystemParams Bus)
    (X : DecisionTrajectory Bus) (W : Finset ℕ) (d : TotalDifferential Bus) : Prop where
  /-- Active power balance differential. -/
  td1 : TD1_ActiveBalance G params W d
  /-- Reactive power balance differential. -/
  td2 : TD2_ReactiveBalance G params W d
  /-- Branch voltage drop differential. -/
  td3 : TD3_VoltageDrop G params W d
  /-- Literal branch apparent power differential. -/
  td4 : TD4_ApparentPowerLiteral G X W d
  /-- ESS complementarity differential. -/
  td5a : TD5a_ESSComplementarity G X W d
  /-- ESS net active power injection differential. -/
  td5 : TD5_ESSNetInjection G W d
  /-- ESS state-of-charge evolution differential. -/
  td6 : TD6_SoCEvolution G params W d
  /-- MT remaining-fuel evolution differential. -/
  td7 : TD7_MTFuelEvolution G params W d
  /-- Load constant-power-factor differential. -/
  td8a : TD8a_LoadPF G params W d
  /-- RES curtailment differential. -/
  td8b : TD8b_RESCurtailment G params W d
  /-- Frequency droop differential. -/
  td8 : TD8_DroopFreq G params W d
  /-- Literal voltage droop differential. -/
  td9 : TD9_DroopVoltageLiteral G params X W d

private theorem sum_sub_mul_add {α : Type*} (s : Finset α) (a₁ a₂ b₁ b₂ w : α → ℝ) :
    (∑ x ∈ s, (a₁ x + a₂ x - w x * (b₁ x + b₂ x))) =
      (∑ x ∈ s, (a₁ x - w x * b₁ x)) + ∑ x ∈ s, (a₂ x - w x * b₂ x) := by
  rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun _ _ => by ring

private theorem sum_sub_mul_smul {α : Type*} (s : Finset α) (c : ℝ) (a b w : α → ℝ) :
    (∑ x ∈ s, (c * a x - w x * (c * b x))) = c * ∑ x ∈ s, (a x - w x * b x) := by
  rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring

private structure TDCommon (G : MicrogridNetwork Bus) (p : SystemParams Bus)
    (X : DecisionTrajectory Bus) (W : Finset ℕ) (d : TotalDifferential Bus) : Prop where
  td1 : TD1_ActiveBalance G p W d
  td2 : TD2_ReactiveBalance G p W d
  td3 : TD3_VoltageDrop G p W d
  td5a : TD5a_ESSComplementarity G X W d
  td5 : TD5_ESSNetInjection G W d
  td6 : TD6_SoCEvolution G p W d
  td7 : TD7_MTFuelEvolution G p W d
  td8a : TD8a_LoadPF G p W d
  td8b : TD8b_RESCurtailment G p W d
  td8 : TD8_DroopFreq G p W d

private theorem tdCommon_zero (G : MicrogridNetwork Bus) (p : SystemParams Bus)
    (X : DecisionTrajectory Bus) (W : Finset ℕ) : TDCommon G p X W .zero := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intro _ _ _ _ <;>
    simp [TotalDifferential.zero]

private theorem tdCommon_add {G : MicrogridNetwork Bus} {p : SystemParams Bus}
    {X : DecisionTrajectory Bus} {W : Finset ℕ} {d₁ d₂ : TotalDifferential Bus}
    (h₁ : TDCommon G p X W d₁) (h₂ : TDCommon G p X W d₂) : TDCommon G p X W (.add d₁ d₂) := by
  refine ⟨fun k hk x hx => ?_, fun k hk x hx => ?_, fun k hk x hx => ?_,
    fun k hk x hx => ?_, fun k hk x hx => ?_, fun k hk x hx => ?_,
    fun k hk x hx => ?_, fun k hk x hx => ?_, fun k hk x hx => ?_, fun k hk x hx => ?_⟩
  · simp only [TotalDifferential.add, Finset.sum_add_distrib, sum_sub_mul_add]
    linarith [h₁.td1 k hk x hx, h₂.td1 k hk x hx]
  · simp only [TotalDifferential.add, Finset.sum_add_distrib, sum_sub_mul_add]
    linarith [h₁.td2 k hk x hx, h₂.td2 k hk x hx]
  · simp only [TotalDifferential.add]; linarith [h₁.td3 k hk x hx, h₂.td3 k hk x hx]
  · simp only [TotalDifferential.add]; linarith [h₁.td5a k hk x hx, h₂.td5a k hk x hx]
  · simp only [TotalDifferential.add]; linarith [h₁.td5 k hk x hx, h₂.td5 k hk x hx]
  · simp only [TotalDifferential.add]; linarith [h₁.td6 k hk x hx, h₂.td6 k hk x hx]
  · simp only [TotalDifferential.add]; linarith [h₁.td7 k hk x hx, h₂.td7 k hk x hx]
  · rcases h₁.td8a k hk x hx with ⟨a1, b1⟩; rcases h₂.td8a k hk x hx with ⟨a2, b2⟩
    exact ⟨by simp only [TotalDifferential.add]; linarith,
      by simp only [TotalDifferential.add]; linarith⟩
  · simp only [TotalDifferential.add]; linarith [h₁.td8b k hk x hx, h₂.td8b k hk x hx]
  · simp only [TotalDifferential.add]; linarith [h₁.td8 k hk x hx, h₂.td8 k hk x hx]

private theorem tdCommon_smul {G : MicrogridNetwork Bus} {p : SystemParams Bus}
    {X : DecisionTrajectory Bus} {W : Finset ℕ} (c : ℝ) {d : TotalDifferential Bus}
    (h : TDCommon G p X W d) : TDCommon G p X W (.smul c d) := by
  refine ⟨fun k hk x hx => ?_, fun k hk x hx => ?_, fun k hk x hx => ?_,
    fun k hk x hx => ?_, fun k hk x hx => ?_, fun k hk x hx => ?_,
    fun k hk x hx => ?_, fun k hk x hx => ?_, fun k hk x hx => ?_, fun k hk x hx => ?_⟩
  · simp only [TotalDifferential.smul, ← Finset.mul_sum, sum_sub_mul_smul]
    rw [h.td1 k hk x hx]; ring
  · simp only [TotalDifferential.smul, ← Finset.mul_sum, sum_sub_mul_smul]
    rw [h.td2 k hk x hx]; ring
  · simp only [TotalDifferential.smul]; rw [h.td3 k hk x hx]; ring
  · simp only [TotalDifferential.smul]; linear_combination c * h.td5a k hk x hx
  · simp only [TotalDifferential.smul]; rw [h.td5 k hk x hx]; ring
  · simp only [TotalDifferential.smul]; rw [h.td6 k hk x hx]; ring
  · simp only [TotalDifferential.smul]; rw [h.td7 k hk x hx]; ring
  · rcases h.td8a k hk x hx with ⟨a1, b1⟩
    exact ⟨by simp only [TotalDifferential.smul]; rw [a1]; ring,
      by simp only [TotalDifferential.smul]; rw [b1]; ring⟩
  · simp only [TotalDifferential.smul]; rw [h.td8b k hk x hx]; ring
  · simp only [TotalDifferential.smul]; rw [h.td8 k hk x hx]; ring

/-- Homogeneity of the repaired total-differential system. -/
theorem totalDifferentialSystem_zero (G : MicrogridNetwork Bus) (params : SystemParams Bus)
    (X : DecisionTrajectory Bus) (W : Finset ℕ) :
    TotalDifferentialSystem G params X W TotalDifferential.zero := by
  have hc := tdCommon_zero G params X W
  exact ⟨hc.td1, hc.td2, hc.td3, fun _ _ _ _ => by simp [TotalDifferential.zero],
    hc.td5a, hc.td5, hc.td6, hc.td7, hc.td8a, hc.td8b, hc.td8,
    fun _ _ _ _ => by simp [TotalDifferential.zero]⟩

/-- Additivity of the repaired total-differential system. -/
theorem totalDifferentialSystem_add {G : MicrogridNetwork Bus} {params : SystemParams Bus}
    {X : DecisionTrajectory Bus} {W : Finset ℕ} {d₁ d₂ : TotalDifferential Bus}
    (hd₁ : TotalDifferentialSystem G params X W d₁)
    (hd₂ : TotalDifferentialSystem G params X W d₂) :
    TotalDifferentialSystem G params X W (TotalDifferential.add d₁ d₂) := by
  have hc := tdCommon_add
    ⟨hd₁.td1, hd₁.td2, hd₁.td3, hd₁.td5a, hd₁.td5, hd₁.td6, hd₁.td7, hd₁.td8a, hd₁.td8b, hd₁.td8⟩
    ⟨hd₂.td1, hd₂.td2, hd₂.td3, hd₂.td5a, hd₂.td5, hd₂.td6, hd₂.td7, hd₂.td8a, hd₂.td8b, hd₂.td8⟩
  refine ⟨hc.td1, hc.td2, hc.td3, fun k hk e he => ?_, hc.td5a, hc.td5, hc.td6, hc.td7,
    hc.td8a, hc.td8b, hc.td8, fun k hk i hi => ?_⟩
  · simp only [TotalDifferential.add]; linarith [hd₁.td4 k hk e he, hd₂.td4 k hk e he]
  · simp only [TotalDifferential.add]; linarith [hd₁.td9 k hk i hi, hd₂.td9 k hk i hi]

/-- Scalar homogeneity of the repaired total-differential system. -/
theorem totalDifferentialSystem_smul {G : MicrogridNetwork Bus} {params : SystemParams Bus}
    {X : DecisionTrajectory Bus} {W : Finset ℕ} (c : ℝ) {d : TotalDifferential Bus}
    (hd : TotalDifferentialSystem G params X W d) :
    TotalDifferentialSystem G params X W (TotalDifferential.smul c d) := by
  have hc := tdCommon_smul c
    ⟨hd.td1, hd.td2, hd.td3, hd.td5a, hd.td5, hd.td6, hd.td7, hd.td8a, hd.td8b, hd.td8⟩
  refine ⟨hc.td1, hc.td2, hc.td3, fun k hk e he => ?_, hc.td5a, hc.td5, hc.td6, hc.td7,
    hc.td8a, hc.td8b, hc.td8, fun k hk i hi => ?_⟩
  · simp only [TotalDifferential.smul]; linear_combination c * hd.td4 k hk e he
  · simp only [TotalDifferential.smul]; linear_combination c * hd.td9 k hk i hi

/-- Homogeneity of the literal total-differential system. -/
theorem totalDifferentialSystemLiteral_zero (G : MicrogridNetwork Bus) (params : SystemParams Bus)
    (X : DecisionTrajectory Bus) (W : Finset ℕ) :
    TotalDifferentialSystemLiteral G params X W TotalDifferential.zero := by
  have hc := tdCommon_zero G params X W
  exact ⟨hc.td1, hc.td2, hc.td3, fun _ _ _ _ => by simp [TotalDifferential.zero],
    hc.td5a, hc.td5, hc.td6, hc.td7, hc.td8a, hc.td8b, hc.td8,
    fun _ _ _ _ => by simp [TotalDifferential.zero]⟩

/-- Additivity of the literal total-differential system. -/
theorem totalDifferentialSystemLiteral_add {G : MicrogridNetwork Bus} {params : SystemParams Bus}
    {X : DecisionTrajectory Bus} {W : Finset ℕ} {d₁ d₂ : TotalDifferential Bus}
    (hd₁ : TotalDifferentialSystemLiteral G params X W d₁)
    (hd₂ : TotalDifferentialSystemLiteral G params X W d₂) :
    TotalDifferentialSystemLiteral G params X W (TotalDifferential.add d₁ d₂) := by
  have hc := tdCommon_add
    ⟨hd₁.td1, hd₁.td2, hd₁.td3, hd₁.td5a, hd₁.td5, hd₁.td6, hd₁.td7, hd₁.td8a, hd₁.td8b, hd₁.td8⟩
    ⟨hd₂.td1, hd₂.td2, hd₂.td3, hd₂.td5a, hd₂.td5, hd₂.td6, hd₂.td7, hd₂.td8a, hd₂.td8b, hd₂.td8⟩
  refine ⟨hc.td1, hc.td2, hc.td3, fun k hk e he => ?_, hc.td5a, hc.td5, hc.td6, hc.td7,
    hc.td8a, hc.td8b, hc.td8, fun k hk i hi => ?_⟩
  · simp only [TotalDifferential.add]; linarith [hd₁.td4 k hk e he, hd₂.td4 k hk e he]
  · simp only [TotalDifferential.add]; linarith [hd₁.td9 k hk i hi, hd₂.td9 k hk i hi]

/-- Scalar homogeneity of the literal total-differential system. -/
theorem totalDifferentialSystemLiteral_smul {G : MicrogridNetwork Bus} {params : SystemParams Bus}
    {X : DecisionTrajectory Bus} {W : Finset ℕ} (c : ℝ) {d : TotalDifferential Bus}
    (hd : TotalDifferentialSystemLiteral G params X W d) :
    TotalDifferentialSystemLiteral G params X W (TotalDifferential.smul c d) := by
  have hc := tdCommon_smul c
    ⟨hd.td1, hd.td2, hd.td3, hd.td5a, hd.td5, hd.td6, hd.td7, hd.td8a, hd.td8b, hd.td8⟩
  refine ⟨hc.td1, hc.td2, hc.td3, fun k hk e he => ?_, hc.td5a, hc.td5, hc.td6, hc.td7,
    hc.td8a, hc.td8b, hc.td8, fun k hk i hi => ?_⟩
  · simp only [TotalDifferential.smul]; linear_combination c * hd.td4 k hk e he
  · simp only [TotalDifferential.smul]; linear_combination c * hd.td9 k hk i hi

/-- Exact derivation of `TD4_ApparentPower` along a differentiable curve satisfying
$l_{ij,k}(s) v_{i,k}(s) = P_{ij,k}(s)^2 + Q_{ij,k}(s)^2$. -/
theorem hasDerivAt_apparentPower_gives_TD4 (G : MicrogridNetwork Bus) (W : Finset ℕ)
    (X : ℝ → DecisionTrajectory Bus) (d : TotalDifferential Bus) (s₀ : ℝ)
    (hApp : ∀ s, ∀ k ∈ W, ∀ e ∈ G.lines,
      (X s).lLine e k * (X s).v e.1 k = (X s).pLine e k ^ 2 + (X s).qLine e k ^ 2)
    (hv : ∀ k ∈ W, ∀ e ∈ G.lines, HasDerivAt (fun s => (X s).v e.1 k) (d.dv e.1 k) s₀)
    (hl : ∀ k ∈ W, ∀ e ∈ G.lines, HasDerivAt (fun s => (X s).lLine e k) (d.dlLine e k) s₀)
    (hp : ∀ k ∈ W, ∀ e ∈ G.lines, HasDerivAt (fun s => (X s).pLine e k) (d.dPLine e k) s₀)
    (hq : ∀ k ∈ W, ∀ e ∈ G.lines, HasDerivAt (fun s => (X s).qLine e k) (d.dQLine e k) s₀) :
    TD4_ApparentPower G (X s₀) W d := fun k hk e he => by
  have hL := (hl k hk e he).mul (hv k hk e he)
  have hR := ((hp k hk e he).mul (hp k hk e he)).add ((hq k hk e he).mul (hq k hk e he))
  have hEq : ((fun s => (X s).lLine e k) * fun s => (X s).v e.1 k) =
      ((fun s => (X s).pLine e k) * fun s => (X s).pLine e k) +
      ((fun s => (X s).qLine e k) * fun s => (X s).qLine e k) :=
    funext fun s => by simp only [Pi.mul_apply, Pi.add_apply, hApp s k hk e he, sq]
  rw [hEq] at hL; linarith [hL.unique hR]

/-- Exact derivation of `TD9_DroopVoltage` along a differentiable curve satisfying the voltage
droop equation $\sqrt{v_{i,k}(s)} = \sqrt{v_i^*} - k_Q (Q_{i,k}(s) - Q_i^*)$ with
$v_{i,k}(s_0) > 0$. -/
theorem hasDerivAt_droopVoltage_gives_TD9 (G : MicrogridNetwork Bus) (params : SystemParams Bus)
    (W : Finset ℕ) (X : ℝ → DecisionTrajectory Bus) (d : TotalDifferential Bus) (s₀ : ℝ)
    (hDroop : ∀ s, ∀ k ∈ W, ∀ i ∈ G.droopBuses,
      Real.sqrt ((X s).v i k) =
        Real.sqrt (params.vStar i) - params.kQ * ((X s).Q i k - params.qStar i))
    (hvPos : ∀ k ∈ W, ∀ i ∈ G.droopBuses, 0 < (X s₀).v i k)
    (hv : ∀ k ∈ W, ∀ i ∈ G.droopBuses, HasDerivAt (fun s => (X s).v i k) (d.dv i k) s₀)
    (hQ : ∀ k ∈ W, ∀ i ∈ G.droopBuses, HasDerivAt (fun s => (X s).Q i k) (d.dQ i k) s₀) :
    TD9_DroopVoltage G params (X s₀) W d := fun k hk i hi => by
  have hL : HasDerivAt (fun s => Real.sqrt ((X s).v i k))
      (d.dv i k / (2 * Real.sqrt ((X s₀).v i k))) s₀ :=
    (hv k hk i hi).sqrt (ne_of_gt (hvPos k hk i hi))
  have hR : HasDerivAt (fun s => Real.sqrt (params.vStar i) -
      params.kQ * ((X s).Q i k - params.qStar i)) (-(params.kQ * d.dQ i k)) s₀ := by
    have h1 := ((hQ k hk i hi).sub_const (params.qStar i)).const_mul params.kQ
    simpa [sub_eq_add_neg] using h1.neg.const_add (Real.sqrt (params.vStar i))
  have hEq : (fun s => Real.sqrt ((X s).v i k)) =
      fun s => Real.sqrt (params.vStar i) - params.kQ * ((X s).Q i k - params.qStar i) :=
    funext fun s => hDroop s k hk i hi
  rw [hEq] at hL
  have hu : d.dv i k / (2 * Real.sqrt ((X s₀).v i k)) = -(params.kQ * d.dQ i k) := hL.unique hR
  have hmul : (Real.sqrt ((X s₀).v i k))⁻¹ * d.dv i k =
      2 * (d.dv i k / (2 * Real.sqrt ((X s₀).v i k))) := by ring
  rw [hmul, hu]; ring

/-! ### Section 4: Counting Deficit, Network Power Conservation & Refutation of Lemma 3 -/

/-- Action-differential pinning condition setting $db' = 0$ for all $b' \in \mathbf{u}_t$ in $W$
with $b' \ne b$. -/
@[expose] def ZeroOtherActionDiffs (G : MicrogridNetwork Bus) (W : Finset ℕ)
    (target : ActionCoord Bus) (d : TotalDifferential Bus) : Prop :=
  ∀ c : ActionCoord Bus, c.InWindow G W → c ≠ target → d.coord c = 0
/-- The zero differential satisfies `ZeroOtherActionDiffs` for any target coordinate. -/
theorem zeroOtherActionDiffs_zero (G : MicrogridNetwork Bus) (W : Finset ℕ)
    (target : ActionCoord Bus) : ZeroOtherActionDiffs G W target TotalDifferential.zero :=
  fun c _ _ => TotalDifferential.coord_zero c
/-- `ZeroOtherActionDiffs` is preserved under addition of differential vectors. -/
theorem zeroOtherActionDiffs_add {G : MicrogridNetwork Bus} {W : Finset ℕ}
    {target : ActionCoord Bus} {d₁ d₂ : TotalDifferential Bus}
    (h₁ : ZeroOtherActionDiffs G W target d₁) (h₂ : ZeroOtherActionDiffs G W target d₂) :
    ZeroOtherActionDiffs G W target (TotalDifferential.add d₁ d₂) := fun c hc hne => by
  rw [TotalDifferential.coord_add, h₁ c hc hne, h₂ c hc hne, add_zero]
/-- `ZeroOtherActionDiffs` is preserved under scalar multiplication of differential vectors. -/
theorem zeroOtherActionDiffs_smul {G : MicrogridNetwork Bus} {W : Finset ℕ}
    {target : ActionCoord Bus} (r : ℝ) {d : TotalDifferential Bus}
    (hd : ZeroOtherActionDiffs G W target d) :
    ZeroOtherActionDiffs G W target (TotalDifferential.smul r d) := fun c hc hne => by
  rw [TotalDifferential.coord_smul, hd c hc hne, mul_zero]

/-- Total scalar differential variable count $N^{\mathrm{vars}}$ over horizon $H$. -/
@[expose] def totalDiffVarCount (G : MicrogridNetwork Bus) (H : ℕ) : ℕ :=
  H * (3 * G.buses.card + 3 * G.lines.card + 3 * G.essBuses.card +
    G.mtBuses.card + G.resBuses.card + G.loadBuses.card + 1)

/-- Total scalar action variable count $N^{\mathrm{action}}$ over horizon $H$. -/
@[expose] def actionVarCount (G : MicrogridNetwork Bus) (H : ℕ) : ℕ :=
  H * (2 * G.mtBuses.card + 2 * G.resBuses.card + 3 * G.essBuses.card + G.loadBuses.card)

/-- Number of action differentials pinned to zero ($N^{\mathrm{action}} - 1$). -/
@[expose] def zeroedActionVarCount (G : MicrogridNetwork Bus) (H : ℕ) : ℕ := actionVarCount G H - 1

/-- Number of free differential variables $N^{\mathrm{vars}} - (N^{\mathrm{action}} - 1)$. -/
@[expose] def freeDiffVarCount (G : MicrogridNetwork Bus) (H : ℕ) : ℕ :=
  totalDiffVarCount G H - zeroedActionVarCount G H

/-- Actual total number of scalar linear equations in the total-differential system over horizon
$H$ (counting real and imaginary parts of nodal balance, voltage drop, apparent power, ESS
complementarity/injection/SoC, MT fuel, load active/reactive PF, RES curtailment, and droop
frequency/voltage). -/
@[expose] def actualTotalDiffEqCount (G : MicrogridNetwork Bus) (H : ℕ) : ℕ :=
  H * (2 * G.buses.card + 2 * G.lines.card + 3 * G.essBuses.card + G.mtBuses.card +
    2 * G.loadBuses.card + G.resBuses.card + 2 * G.droopBuses.card)

/-- Exact equation-vs-variable deficit identity for the total-differential system over any radial
microgrid `G` and horizon $H \ge 1$:
`actualTotalDiffEqCount G H + 1 = freeDiffVarCount G H + H * (|ESS| + 2 |droop|)`.
Whenever $|\mathcal{N}^{\mathrm{ESS}}| + 2|\mathcal{N}^{\mathrm{droop}}| \ge 1$, the system is
never strictly underdetermined (`freeDiffVarCount ≤ actualTotalDiffEqCount`), and whenever
$H (|\mathcal{N}^{\mathrm{ESS}}| + 2|\mathcal{N}^{\mathrm{droop}}|) \ge 2$ (in particular,
whenever there is at least one droop bus or $H \ge 2$ with an ESS bus), the system is strictly
overdetermined (`freeDiffVarCount < actualTotalDiffEqCount`). -/
theorem lemma3_actual_eq_vs_var_deficit (G : MicrogridNetwork Bus) {H : ℕ} (hH : 1 ≤ H) :
    actualTotalDiffEqCount G H + 1 =
      freeDiffVarCount G H + H * (G.essBuses.card + 2 * G.droopBuses.card) ∧
    (1 ≤ G.essBuses.card + 2 * G.droopBuses.card →
      freeDiffVarCount G H ≤ actualTotalDiffEqCount G H) ∧
    (2 ≤ H * (G.essBuses.card + 2 * G.droopBuses.card) →
      freeDiffVarCount G H < actualTotalDiffEqCount G H) := by
  have hPart := G.card_buses_partition
  have hTree := G.card_buses_eq
  have hMT := G.one_le_card_mtBuses
  have hActPos : 1 ≤ actionVarCount G H := by
    unfold actionVarCount
    have h1 : 1 ≤ 2 * G.mtBuses.card + 2 * G.resBuses.card + 3 * G.essBuses.card +
        G.loadBuses.card := by omega
    exact le_trans (by omega : 1 ≤ 1 * 1) (Nat.mul_le_mul hH h1)
  have hLe : zeroedActionVarCount G H ≤ totalDiffVarCount G H := by
    unfold zeroedActionVarCount actionVarCount totalDiffVarCount
    have hInner : 2 * G.mtBuses.card + 2 * G.resBuses.card + 3 * G.essBuses.card +
        G.loadBuses.card ≤ 3 * G.buses.card + 3 * G.lines.card + 3 * G.essBuses.card +
          G.mtBuses.card + G.resBuses.card + G.loadBuses.card + 1 := by omega
    exact le_trans (Nat.sub_le _ _) (Nat.mul_le_mul_left H hInner)
  have hMain : actualTotalDiffEqCount G H + 1 =
      freeDiffVarCount G H + H * (G.essBuses.card + 2 * G.droopBuses.card) := by
    have hDiff : freeDiffVarCount G H + zeroedActionVarCount G H = totalDiffVarCount G H :=
      Nat.sub_add_cancel hLe
    have hAct : zeroedActionVarCount G H + 1 = actionVarCount G H :=
      Nat.sub_add_cancel hActPos
    have hAlg : actualTotalDiffEqCount G H + actionVarCount G H =
        totalDiffVarCount G H + H * (G.essBuses.card + 2 * G.droopBuses.card) := by
      unfold actualTotalDiffEqCount actionVarCount totalDiffVarCount
      have hInner : (2 * G.buses.card + 2 * G.lines.card + 3 * G.essBuses.card + G.mtBuses.card +
          2 * G.loadBuses.card + G.resBuses.card + 2 * G.droopBuses.card) +
          (2 * G.mtBuses.card + 2 * G.resBuses.card + 3 * G.essBuses.card + G.loadBuses.card) =
          (3 * G.buses.card + 3 * G.lines.card + 3 * G.essBuses.card + G.mtBuses.card +
            G.resBuses.card + G.loadBuses.card + 1) +
            (G.essBuses.card + 2 * G.droopBuses.card) := by omega
      calc
        actualTotalDiffEqCount G H + actionVarCount G H
          = H * ((2 * G.buses.card + 2 * G.lines.card + 3 * G.essBuses.card + G.mtBuses.card +
              2 * G.loadBuses.card + G.resBuses.card + 2 * G.droopBuses.card) +
              (2 * G.mtBuses.card + 2 * G.resBuses.card + 3 * G.essBuses.card +
                G.loadBuses.card)) := by
              unfold actualTotalDiffEqCount actionVarCount; ring
        _ = H * ((3 * G.buses.card + 3 * G.lines.card + 3 * G.essBuses.card + G.mtBuses.card +
              G.resBuses.card + G.loadBuses.card + 1) +
              (G.essBuses.card + 2 * G.droopBuses.card)) := by rw [hInner]
        _ = totalDiffVarCount G H + H * (G.essBuses.card + 2 * G.droopBuses.card) := by
              unfold totalDiffVarCount; ring
    omega
  refine ⟨hMain, fun hED => ?_, fun h2 => by omega⟩
  have hProd : 1 ≤ H * (G.essBuses.card + 2 * G.droopBuses.card) :=
    le_trans (by omega : 1 ≤ 1 * 1) (Nat.mul_le_mul hH hED)
  omega

private theorem sum_outNeighbors_eq_sum_lines (G : MicrogridNetwork Bus) (f : Bus × Bus → ℝ) :
    ∑ i ∈ G.buses, ∑ j ∈ G.outNeighbors i, f (i, j) = ∑ e ∈ G.lines, f e := by
  have h1 : ∀ i ∈ G.buses,
      ∑ j ∈ G.outNeighbors i, f (i, j) = ∑ e ∈ G.lines.filter (fun e => e.1 = i), f e := by
    intro i _
    refine Finset.sum_nbij (fun j => (i, j)) ?_ ?_ ?_ ?_
    · intro j hj
      exact Finset.mem_filter.mpr ⟨G.mem_outNeighbors.mp hj, rfl⟩
    · intro j₁ _ j₂ _ h; exact (Prod.mk.inj h).2
    · intro e he
      rcases Finset.mem_filter.mp he with ⟨heL, rfl⟩
      exact ⟨e.2, G.mem_outNeighbors.mpr heL, by ext <;> rfl⟩
    · intro _ _; rfl
  rw [Finset.sum_congr rfl h1]
  rw [← Finset.sum_fiberwise_of_maps_to (fun e he => (G.lines_sub e he).1)]

private theorem sum_inNeighbors_eq_sum_lines (G : MicrogridNetwork Bus) (f : Bus × Bus → ℝ) :
    ∑ i ∈ G.buses, ∑ h ∈ G.inNeighbors i, f (h, i) = ∑ e ∈ G.lines, f e := by
  have h1 : ∀ i ∈ G.buses,
      ∑ h ∈ G.inNeighbors i, f (h, i) = ∑ e ∈ G.lines.filter (fun e => e.2 = i), f e := by
    intro i _
    refine Finset.sum_nbij (fun h => (h, i)) ?_ ?_ ?_ ?_
    · intro h hh
      exact Finset.mem_filter.mpr ⟨G.mem_inNeighbors.mp hh, rfl⟩
    · intro h₁ _ h₂ _ h; exact (Prod.mk.inj h).1
    · intro e he
      rcases Finset.mem_filter.mp he with ⟨heL, rfl⟩
      exact ⟨e.1, G.mem_inNeighbors.mpr heL, by ext <;> rfl⟩
    · intro _ _; rfl
  rw [Finset.sum_congr rfl h1]
  rw [← Finset.sum_fiberwise_of_maps_to (fun e he => (G.lines_sub e he).2)]

/-- Global active power conservation for `TD1_ActiveBalance`: summing $dP_{j,k}$ over all buses
cancels all branch flows and leaves only the line-loss differential $\sum_e r_e \, dl_{e,k}$. -/
theorem totalDiff_sum_buses_dP (G : MicrogridNetwork Bus) (params : SystemParams Bus)
    (W : Finset ℕ) (d : TotalDifferential Bus) (hTD1 : TD1_ActiveBalance G params W d) :
    ∀ k ∈ W, ∑ j ∈ G.buses, d.dP j k = ∑ e ∈ G.lines, params.r e * d.dlLine e k := by
  intro k hk
  have hStep : ∑ j ∈ G.buses, d.dP j k =
      (∑ j ∈ G.buses, ∑ h ∈ G.outNeighbors j, d.dPLine (j, h) k) -
      ∑ j ∈ G.buses, ∑ h ∈ G.inNeighbors j,
        (d.dPLine (h, j) k - params.r (h, j) * d.dlLine (h, j) k) := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun j hj => hTD1 k hk j hj
  rw [hStep, sum_outNeighbors_eq_sum_lines G (fun e => d.dPLine e k),
    sum_inNeighbors_eq_sum_lines G (fun e => d.dPLine e k - params.r e * d.dlLine e k),
    Finset.sum_sub_distrib]
  ring

/-- Global reactive power conservation for `TD2_ReactiveBalance`: summing $dQ_{j,k}$ over all buses
cancels all branch flows and leaves only the reactive-loss differential
$\sum_e x_e \, dl_{e,k}$. -/
theorem totalDiff_sum_buses_dQ (G : MicrogridNetwork Bus) (params : SystemParams Bus)
    (W : Finset ℕ) (d : TotalDifferential Bus) (hTD2 : TD2_ReactiveBalance G params W d) :
    ∀ k ∈ W, ∑ j ∈ G.buses, d.dQ j k = ∑ e ∈ G.lines, params.x e * d.dlLine e k := by
  intro k hk
  have hStep : ∑ j ∈ G.buses, d.dQ j k =
      (∑ j ∈ G.buses, ∑ h ∈ G.outNeighbors j, d.dQLine (j, h) k) -
      ∑ j ∈ G.buses, ∑ h ∈ G.inNeighbors j,
        (d.dQLine (h, j) k - params.x (h, j) * d.dlLine (h, j) k) := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun j hj => hTD2 k hk j hj
  rw [hStep, sum_outNeighbors_eq_sum_lines G (fun e => d.dQLine e k),
    sum_inNeighbors_eq_sum_lines G (fun e => d.dQLine e k - params.x e * d.dlLine e k),
    Finset.sum_sub_distrib]
  ring

private theorem sum_buses_partition (G : MicrogridNetwork Bus) (f : Bus → ℝ) :
    ∑ j ∈ G.buses, f j =
      (∑ j ∈ G.loadBuses, f j) + (∑ j ∈ G.mtBuses, f j) +
      (∑ j ∈ G.resBuses, f j) + ∑ j ∈ G.essBuses, f j := by
  rw [← G.bus_partition, Finset.sum_union, Finset.sum_union, Finset.sum_union]
  · exact G.disjoint_load_mt
  · rw [Finset.disjoint_union_left]; exact ⟨G.disjoint_load_res, G.disjoint_mt_res⟩
  · rw [Finset.disjoint_union_left, Finset.disjoint_union_left]
    exact ⟨⟨G.disjoint_load_ess, G.disjoint_mt_ess⟩, G.disjoint_res_ess⟩

private theorem dlLine_eq_zero_of_standby (G : MicrogridNetwork Bus) (X : DecisionTrajectory Bus)
    (W : Finset ℕ) (d : TotalDifferential Bus)
    (hStandby : ∀ k ∈ W, ∀ e ∈ G.lines, X.SLine e k = 0 ∧ X.lLine e k = 0 ∧ X.v e.1 k ≠ 0)
    (hTD4 : TD4_ApparentPower G X W d ∨ TD4_ApparentPowerLiteral G X W d) :
    ∀ k ∈ W, ∀ e ∈ G.lines, d.dlLine e k = 0 := by
  intro k hk e he
  rcases hStandby k hk e he with ⟨hS, hl, hv⟩
  have hp : X.pLine e k = 0 := by simp [DecisionTrajectory.pLine_apply, hS]
  have hq : X.qLine e k = 0 := by simp [DecisionTrajectory.qLine_apply, hS]
  have hmul : d.dlLine e k * X.v e.1 k = 0 := by
    rcases hTD4 with h4 | h4
    · have := h4 k hk e he; rw [hl, hp, hq] at this; linarith
    · have := h4 k hk e he; rw [hl, hp, hq] at this; linarith
  exact (mul_eq_zero.mp hmul).resolve_right hv

/-- **Case-2 refutation of Lemma 3 (MT active power target)**: on **every** radial
`MicrogridNetwork Bus` (including networks with $|\mathcal{N}^{\mathrm{L}}| >
|\mathcal{N}^{\mathrm{MT}}| + |\mathcal{N}^{\mathrm{RES}}| + |\mathcal{N}^{\mathrm{ESS}}|$), any
`params`, and any zero-flow standby trajectory `X` with nonzero sending-end voltages, both the
repaired `TotalDifferentialSystem` and the literal `TotalDifferentialSystemLiteral` together with
`ZeroOtherActionDiffs G W (.mtP i₀ k₀) d` force `d.coord (.mtP i₀ k₀) = 0`. Consequently no
solution with nonzero denominator $db \ne 0$ exists, rendering the ratio $da / db$ undefined. -/
theorem lemma3_disproof_zero_target_diff_standby (G : MicrogridNetwork Bus)
    (params : SystemParams Bus) (X : DecisionTrajectory Bus) (W : Finset ℕ)
    (hStandby : ∀ k ∈ W, ∀ e ∈ G.lines, X.SLine e k = 0 ∧ X.lLine e k = 0 ∧ X.v e.1 k ≠ 0)
    (i₀ : Bus) (hi₀ : i₀ ∈ G.mtBuses) (k₀ : ℕ) (hk₀ : k₀ ∈ W) :
    (∀ d : TotalDifferential Bus,
      (TotalDifferentialSystem G params X W d ∨ TotalDifferentialSystemLiteral G params X W d) →
      ZeroOtherActionDiffs G W (.mtP i₀ k₀) d → d.coord (.mtP i₀ k₀) = 0) ∧
    (¬ ∃ d : TotalDifferential Bus,
      (TotalDifferentialSystem G params X W d ∨ TotalDifferentialSystemLiteral G params X W d) ∧
      ZeroOtherActionDiffs G W (.mtP i₀ k₀) d ∧ d.coord (.mtP i₀ k₀) ≠ 0) := by
  have hZero : ∀ d : TotalDifferential Bus,
      (TotalDifferentialSystem G params X W d ∨ TotalDifferentialSystemLiteral G params X W d) →
      ZeroOtherActionDiffs G W (.mtP i₀ k₀) d → d.coord (.mtP i₀ k₀) = 0 := by
    intro d hSys hPin
    have hTD1 : TD1_ActiveBalance G params W d := hSys.elim (·.td1) (·.td1)
    have hTD4 : TD4_ApparentPower G X W d ∨ TD4_ApparentPowerLiteral G X W d :=
      hSys.elim (Or.inl ·.td4) (Or.inr ·.td4)
    have hTD5 : TD5_ESSNetInjection G W d := hSys.elim (·.td5) (·.td5)
    have hTD8a : TD8a_LoadPF G params W d := hSys.elim (·.td8a) (·.td8a)
    have hSum := totalDiff_sum_buses_dP G params W d hTD1 k₀ hk₀
    have hdl : ∀ e ∈ G.lines, d.dlLine e k₀ = 0 :=
      dlLine_eq_zero_of_standby G X W d hStandby hTD4 k₀ hk₀
    have hSum0 : ∑ j ∈ G.buses, d.dP j k₀ = 0 := by
      rw [hSum]; exact Finset.sum_eq_zero fun e he => by rw [hdl e he, mul_zero]
    rw [sum_buses_partition G (fun j => d.dP j k₀)] at hSum0
    have hLoad0 : ∑ j ∈ G.loadBuses, d.dP j k₀ = 0 := Finset.sum_eq_zero fun j hj => by
      have hrho : d.dRho j k₀ = 0 :=
        hPin (.loadRho j k₀) ⟨hj, hk₀⟩ (by intro h; cases h)
      rw [(hTD8a k₀ hk₀ j hj).1, hrho, zero_mul, neg_zero]
    have hRES0 : ∑ j ∈ G.resBuses, d.dP j k₀ = 0 := Finset.sum_eq_zero fun j hj =>
      hPin (.resP j k₀) ⟨hj, hk₀⟩ (by intro h; cases h)
    have hESS0 : ∑ j ∈ G.essBuses, d.dP j k₀ = 0 := Finset.sum_eq_zero fun j hj => by
      have hCh : d.dPCh j k₀ = 0 := hPin (.essPCh j k₀) ⟨hj, hk₀⟩ (by intro h; cases h)
      have hDis : d.dPDis j k₀ = 0 := hPin (.essPDis j k₀) ⟨hj, hk₀⟩ (by intro h; cases h)
      rw [hTD5 k₀ hk₀ j hj, hCh, hDis, sub_self]
    have hMT : ∑ j ∈ G.mtBuses, d.dP j k₀ = d.dP i₀ k₀ := by
      refine Finset.sum_eq_single i₀ ?_ (fun h => (h hi₀).elim)
      intro j hj hne
      exact hPin (.mtP j k₀) ⟨hj, hk₀⟩ (fun heq => hne (by injection heq))
    rw [hLoad0, hRES0, hESS0, hMT] at hSum0
    change d.dP i₀ k₀ = 0; linarith
  exact ⟨hZero, fun ⟨d, hS, hP, hNe⟩ => hNe (hZero d hS hP)⟩

/-- **Case-2 refutation of Lemma 3 (load pickup target)**: on **every** radial
`MicrogridNetwork Bus`, any `params` with $\hat{P}^{\mathrm{L}}_{i_0, k_0} \ne 0$, and any
zero-flow standby trajectory `X` with nonzero sending-end voltages, both `TotalDifferentialSystem`
and `TotalDifferentialSystemLiteral` together with `ZeroOtherActionDiffs G W (.loadRho i₀ k₀) d`
force `d.coord (.loadRho i₀ k₀) = 0`, so no solution with $d\rho_{i_0, k_0} \ne 0$ exists. -/
theorem lemma3_disproof_load_pickup_zero_diff_standby (G : MicrogridNetwork Bus)
    (params : SystemParams Bus) (X : DecisionTrajectory Bus) (W : Finset ℕ)
    (hStandby : ∀ k ∈ W, ∀ e ∈ G.lines, X.SLine e k = 0 ∧ X.lLine e k = 0 ∧ X.v e.1 k ≠ 0)
    (i₀ : Bus) (hi₀ : i₀ ∈ G.loadBuses) (k₀ : ℕ) (hk₀ : k₀ ∈ W)
    (hPL : params.pLoadForecast i₀ k₀ ≠ 0) :
    (∀ d : TotalDifferential Bus,
      (TotalDifferentialSystem G params X W d ∨ TotalDifferentialSystemLiteral G params X W d) →
      ZeroOtherActionDiffs G W (.loadRho i₀ k₀) d → d.coord (.loadRho i₀ k₀) = 0) ∧
    (¬ ∃ d : TotalDifferential Bus,
      (TotalDifferentialSystem G params X W d ∨ TotalDifferentialSystemLiteral G params X W d) ∧
      ZeroOtherActionDiffs G W (.loadRho i₀ k₀) d ∧ d.coord (.loadRho i₀ k₀) ≠ 0) := by
  have hZero : ∀ d : TotalDifferential Bus,
      (TotalDifferentialSystem G params X W d ∨ TotalDifferentialSystemLiteral G params X W d) →
      ZeroOtherActionDiffs G W (.loadRho i₀ k₀) d → d.coord (.loadRho i₀ k₀) = 0 := by
    intro d hSys hPin
    have hTD1 : TD1_ActiveBalance G params W d := hSys.elim (·.td1) (·.td1)
    have hTD4 : TD4_ApparentPower G X W d ∨ TD4_ApparentPowerLiteral G X W d :=
      hSys.elim (Or.inl ·.td4) (Or.inr ·.td4)
    have hTD5 : TD5_ESSNetInjection G W d := hSys.elim (·.td5) (·.td5)
    have hTD8a : TD8a_LoadPF G params W d := hSys.elim (·.td8a) (·.td8a)
    have hSum := totalDiff_sum_buses_dP G params W d hTD1 k₀ hk₀
    have hdl : ∀ e ∈ G.lines, d.dlLine e k₀ = 0 :=
      dlLine_eq_zero_of_standby G X W d hStandby hTD4 k₀ hk₀
    have hSum0 : ∑ j ∈ G.buses, d.dP j k₀ = 0 := by
      rw [hSum]; exact Finset.sum_eq_zero fun e he => by rw [hdl e he, mul_zero]
    rw [sum_buses_partition G (fun j => d.dP j k₀)] at hSum0
    have hMT0 : ∑ j ∈ G.mtBuses, d.dP j k₀ = 0 := Finset.sum_eq_zero fun j hj =>
      hPin (.mtP j k₀) ⟨hj, hk₀⟩ (by intro h; cases h)
    have hRES0 : ∑ j ∈ G.resBuses, d.dP j k₀ = 0 := Finset.sum_eq_zero fun j hj =>
      hPin (.resP j k₀) ⟨hj, hk₀⟩ (by intro h; cases h)
    have hESS0 : ∑ j ∈ G.essBuses, d.dP j k₀ = 0 := Finset.sum_eq_zero fun j hj => by
      have hCh : d.dPCh j k₀ = 0 := hPin (.essPCh j k₀) ⟨hj, hk₀⟩ (by intro h; cases h)
      have hDis : d.dPDis j k₀ = 0 := hPin (.essPDis j k₀) ⟨hj, hk₀⟩ (by intro h; cases h)
      rw [hTD5 k₀ hk₀ j hj, hCh, hDis, sub_self]
    have hLoad : ∑ j ∈ G.loadBuses, d.dP j k₀ = d.dP i₀ k₀ := by
      refine Finset.sum_eq_single i₀ ?_ (fun h => (h hi₀).elim)
      intro j hj hne
      have hrho : d.dRho j k₀ = 0 :=
        hPin (.loadRho j k₀) ⟨hj, hk₀⟩ (fun heq => hne (by injection heq))
      rw [(hTD8a k₀ hk₀ j hj).1, hrho, zero_mul, neg_zero]
    rw [hLoad, hMT0, hRES0, hESS0] at hSum0
    have hdP0 : d.dP i₀ k₀ = 0 := by linarith
    have hEq := (hTD8a k₀ hk₀ i₀ hi₀).1
    have hmul : d.dRho i₀ k₀ * params.pLoadForecast i₀ k₀ = 0 := by linarith
    exact (mul_eq_zero.mp hmul).resolve_right hPL
  exact ⟨hZero, fun ⟨d, hS, hP, hNe⟩ => hNe (hZero d hS hP)⟩

/-! ### Section 5: Remark 2 Implicit Total-Differential Partial Derivative Recovery -/

/-- Implicit total-differential partial derivative theorem (Remark 2): if $J_x + J_y D_y = 0$,
$dx_g = 0$ for $g \ne j$, $dx_j \ne 0$, and $dy = D_y\, dx$, then $J_x\, dx + J_y\, dy = 0$ and
$D_y(i, j) = dy_i / dx_j$. -/
theorem implicit_total_differential_partial_deriv {m n p : ℕ}
    (Jx : Matrix (Fin p) (Fin m) ℝ) (Jy : Matrix (Fin p) (Fin n) ℝ)
    (Dy : Matrix (Fin n) (Fin m) ℝ) (hImplicit : Jx + Jy * Dy = 0)
    (j : Fin m) (dx : Fin m → ℝ) (dy : Fin n → ℝ)
    (hZeroOther : ∀ g : Fin m, g ≠ j → dx g = 0) (hNonzero : dx j ≠ 0)
    (hdy : dy = Dy.mulVec dx) :
    Jx.mulVec dx + Jy.mulVec dy = 0 ∧ ∀ i : Fin n, Dy i j = dy i / dx j := by
  refine ⟨by rw [hdy, Matrix.mulVec_mulVec, ← Matrix.add_mulVec, hImplicit, Matrix.zero_mulVec],
    fun i => ?_⟩
  have hEntry : dy i = Dy i j * dx j := by
    rw [hdy, Matrix.mulVec, dotProduct, Finset.sum_eq_single j
      (fun g _ hgj => by rw [hZeroOther g hgj, mul_zero]) (fun hj => (hj (Finset.mem_univ j)).elim)]
  rw [hEntry, mul_div_cancel_right₀ _ hNonzero]

/-- Uniqueness of the total-differential partial derivative ratio when $J_y$ has a left inverse
$K$ ($K J_y = I_n$). -/
theorem implicit_total_differential_unique_of_leftInverse {m n p : ℕ}
    (Jx : Matrix (Fin p) (Fin m) ℝ) (Jy : Matrix (Fin p) (Fin n) ℝ)
    (Dy : Matrix (Fin n) (Fin m) ℝ) (K : Matrix (Fin n) (Fin p) ℝ)
    (hImplicit : Jx + Jy * Dy = 0) (hLeftInv : K * Jy = 1)
    (j : Fin m) (dx : Fin m → ℝ) (dy : Fin n → ℝ)
    (hTD : Jx.mulVec dx + Jy.mulVec dy = 0)
    (hZeroOther : ∀ g : Fin m, g ≠ j → dx g = 0) (hNonzero : dx j ≠ 0) :
    ∀ i : Fin n, Dy i j = dy i / dx j := by
  have hdy : dy = Dy.mulVec dx := by
    have h1 : (Jx + Jy * Dy).mulVec dx = 0 := by rw [hImplicit, Matrix.zero_mulVec]
    rw [Matrix.add_mulVec, ← Matrix.mulVec_mulVec] at h1
    have h2 : Jy.mulVec dy = Jy.mulVec (Dy.mulVec dx) := funext fun r => by
      have hr1 := congr_fun hTD r; have hr2 := congr_fun h1 r
      simp only [Pi.add_apply, Pi.zero_apply] at hr1 hr2; linarith
    have h3 := congr_arg K.mulVec h2
    rwa [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hLeftInv, Matrix.one_mulVec,
      Matrix.one_mulVec] at h3
  exact (implicit_total_differential_partial_deriv Jx Jy Dy hImplicit j dx dy
    hZeroOther hNonzero hdy).2

end Papers.arxiv_2111_02054

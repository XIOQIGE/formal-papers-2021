module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kevin M. Smith and Margaret P. Chapman,
   "On Exponential Utility and Conditional Value-at-Risk as Risk-Averse Performance Criteria",
   arXiv:2108.01771 (v2, 2023), https://arxiv.org/abs/2108.01771.
   Original paper copyright (c) 2021 Kevin M. Smith and Margaret P. Chapman, licensed under
   CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors or copyright holders is implied. See README.md. -/

public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Papers.arxiv_2108_01771.ControlModel

/-!
# Benchmark Control System Models: Thermostatic Regulator and Stormwater System

This module formalizes the two physical benchmark control systems from Section IV of Smith and
Chapman (2021), arXiv:2108.01771, together with the linear-exponential-quadratic-Gaussian (LEQG)
coordinate specialization from Section V-A1 (Figure 9) and the combined sewer overflow (CSO) soft
safety constraint characterization from Section VI (Figure 12):

1. **Thermostatic Regulator (Section IV-A, Table II, and Section V-A1 Figure 9)**:
   A room temperature regulation model $x_{t+1} = a x_t + (1 - a)(b - \eta R P u_t) + w_t$ with time
   delay $a = \exp(-\Delta\tau / (C R))$, soft safety constraint set $K = [20, 21]\,^\circ\text{C}$,
   deviation cost $c(x, u) = c_N(x) = \max\{x - 21, 20 - x\}$ with sharp global lower bound
   $\underline{d} = -1/2$ attained uniquely at $x = 20.5\,^\circ\text{C}$, translated non-negative
   cost $c'(x) = |x - 20.5|$, and LEQG shifted-state coordinate representation
   $\tilde{x}_t = x_t - b$.
2. **Two-Tank Stormwater System (Section IV-B, Table III, and Section VI Figure 12)**:
   A coupled two-tank stormwater detention system with linearized combined sewer outlet regulators
   $q_{\mathrm{lin}, i}$ and $q_{\mathrm{cso}, i}$, passive storm sewer drain $q_{\mathrm{storm}}$,
   bidirectional pump flow rate $q_{\mathrm{pump}}(x, u)$ with continuous start-up ramp phase,
   clipped Euler dynamics, and CSO volume cost
   $c(x, u) = c_N(x) = q_{\mathrm{cso}}(x) \cdot \Delta\tau \cdot 0.01$ in hundreds of cubic feet.
3. **Concrete `ControlSystemModel` Instantiations**:
   Full Borel-measurable `ControlSystemModel` witnesses for both benchmark systems satisfying
   `ControlSystemModel.HasUpperCostBound`.

## Main declarations

* `Papers.arxiv_2108_01771.ThermostaticParams` and
  `Papers.arxiv_2108_01771.defaultThermostaticParams`: physical parameters of the thermostatic
  regulator and the canonical Table II configuration.
* `Papers.arxiv_2108_01771.ThermostaticParams.a`: time-delay factor
  $a = \exp(-\Delta\tau / (C R)) \in (0, 1)$.
* `Papers.arxiv_2108_01771.thermostaticConstraintSet`,
  `Papers.arxiv_2108_01771.thermostaticDynamics`, `Papers.arxiv_2108_01771.thermostaticCost`,
  and `Papers.arxiv_2108_01771.thermostaticCostTranslated`: constraint set $K = [20, 21]$, affine
  temperature dynamics, deviation cost, and non-negative translated cost.
* `Papers.arxiv_2108_01771.ThermostaticParams.thermostaticShiftedState`,
  `Papers.arxiv_2108_01771.ThermostaticParams.thermostaticLEQGA`,
  `Papers.arxiv_2108_01771.ThermostaticParams.thermostaticLEQGB`,
  `Papers.arxiv_2108_01771.ThermostaticParams.thermostaticShiftedState_dynamics`, and
  `Papers.arxiv_2108_01771.thermostaticLEQGCost`: LEQG shifted-state coordinates and quadratic
  cost (Figure 9 caption).
* `Papers.arxiv_2108_01771.thermostaticControlModel` and
  `Papers.arxiv_2108_01771.thermostaticControlModel_hasUpperCostBound`: concrete
  `ControlSystemModel` instantiation for the thermostatic regulator.
* `Papers.arxiv_2108_01771.StormwaterParams` and
  `Papers.arxiv_2108_01771.defaultStormwaterParams`: physical parameters of the two-tank
  stormwater system and the canonical Table III configuration.
* `Papers.arxiv_2108_01771.qLinRegulator` and `Papers.arxiv_2108_01771.qLinRegulator_eq_max`:
  linearized outlet regulator outflow formula and its piecewise-linear rectifier representation.
* `Papers.arxiv_2108_01771.StormwaterParams.qBarCS₁`, `qBarCS₂`, `qBarStorm`, `qLin₁`, `qLin₂`,
  `qCSO₁`, `qCSO₂`, and `qStorm`: outlet capacity bounds and discharge rates.
* `Papers.arxiv_2108_01771.StormwaterParams.qPump`, `qPump_eq_clamp`, `continuous_qPump`, and
  `abs_qPump_le`: bidirectional pump flow rate with continuous start-up ramp and its closed-form
  clamp identity.
* `Papers.arxiv_2108_01771.StormwaterParams.stormwaterFlow₁`, `stormwaterFlow₂`,
  `stormwaterDynamics`, `stormwaterDynamicsUpperClip`, `qCSOTotal`, and `stormwaterCost`: tank
  flow rates, clipped Euler state transition maps, total CSO discharge rate, and CSO volume
  stage/terminal cost.
* `Papers.arxiv_2108_01771.stormwaterControlModel` and
  `Papers.arxiv_2108_01771.stormwaterControlModel_hasUpperCostBound`: concrete two-tank
  `ControlSystemModel` instantiation satisfying `HasUpperCostBound`.

## Source correspondence

* Section IV-A (`main.tex` lines 428–469) & Table II (`main.tex` lines 446–469):
  `ThermostaticParams`, `ThermostaticParams.a`, `defaultThermostaticParams`,
  `thermostaticConstraintSet`, `thermostaticDynamics`, `thermostaticCost`,
  `thermostaticCostTranslated`.
* Section V-A1, Figure 9 caption (`main.tex` line 648):
  `thermostaticShiftedState`, `thermostaticLEQGA`, `thermostaticLEQGB`,
  `thermostaticShiftedState_dynamics`, `thermostaticLEQGCost`.
* Section IV-B (`main.tex` lines 471–562) & Table III (`main.tex` lines 517–554):
  `StormwaterParams`, `defaultStormwaterParams`, `qLinRegulator`, `qBarCS₁`, `qBarCS₂`, `qBarStorm`,
  `qLin₁`, `qLin₂`, `qCSO₁`, `qCSO₂`, `qStorm` (Eq. (18)), `pumpLow₁`, `pumpLow₂`,
  `pumpStartup`, `qPump` (Eq. (19a)), `stormwaterFlow₁`, `stormwaterFlow₂`,
  `stormwaterDynamics`, `stormwaterDynamicsUpperClip`, `qCSOTotal`, `stormwaterCost`
  (Eq. (20)).
* Section VI, Figure 12 caption (`main.tex` line 703):
  `stormwaterConstraintSet`, `stormwaterCost_eq_zero_iff`.
-/

public section

open MeasureTheory ProbabilityTheory
open scoped BigOperators

namespace Papers.arxiv_2108_01771

/-! ## Section IV-A: Thermostatic Regulator Model -/

/-- Physical and discretization parameters for the thermostatic room temperature regulator
(Section IV-A, Table II, `main.tex` lines 446–469). -/
structure ThermostaticParams where
  /-- Temperature shift $b$ ($^\circ\text{C}$, Table II: $32\,^\circ\text{C}$). -/
  b : ℝ
  /-- Thermal capacitance $C$ ($\text{kWh}/^\circ\text{C}$, Table II: $2$). -/
  C : ℝ
  /-- Control efficiency $\eta$ (dimensionless, Table II: $0.7$). -/
  η : ℝ
  /-- Heater power $P$ ($\text{kW}$, Table II: $14\,\text{kW}$). -/
  P : ℝ
  /-- Thermal resistance $R$ ($^\circ\text{C}/\text{kW}$, Table II: $2$). -/
  R : ℝ
  /-- Duration $\Delta\tau$ of each time interval $[t, t+1)$ ($\text{h}$, Table II: $5/60$). -/
  Δτ : ℝ
  /-- Number of discrete time steps $N$ (Table II: $12$). -/
  N : ℕ
  /-- Positivity of thermal capacitance $C > 0$. -/
  hC : 0 < C
  /-- Positivity of thermal resistance $R > 0$. -/
  hR : 0 < R
  /-- Positivity of step duration $\Delta\tau > 0$. -/
  hΔτ : 0 < Δτ

/-- Canonical thermostatic regulator parameters from Table II (`main.tex` lines 454–464):
$b = 32\,^\circ\text{C}$, $C = 2\,\text{kWh}/^\circ\text{C}$, $\eta = 0.7$, $P = 14\,\text{kW}$,
$R = 2\,^\circ\text{C}/\text{kW}$, $\Delta\tau = 5/60\,\text{h}$, $N = 12$. -/
noncomputable def defaultThermostaticParams : ThermostaticParams where
  b := 32
  C := 2
  η := 7 / 10
  P := 14
  R := 2
  Δτ := 5 / 60
  N := 12
  hC := by norm_num
  hR := by norm_num
  hΔτ := by norm_num

/-- Time-delay factor $a := \exp(-\Delta\tau / (C R))$ of the thermostatic regulator
(Section IV-A, Table II, `main.tex` line 454). -/
noncomputable def ThermostaticParams.a (P : ThermostaticParams) : ℝ :=
  Real.exp (-P.Δτ / (P.C * P.R))

theorem ThermostaticParams.a_def (P : ThermostaticParams) :
    P.a = Real.exp (-P.Δτ / (P.C * P.R)) := by rfl

/-- The time-delay factor $a = \exp(-\Delta\tau / (C R))$ is strictly positive. -/
theorem ThermostaticParams.a_pos (P : ThermostaticParams) : 0 < P.a :=
  Real.exp_pos _

/-- The time-delay factor $a = \exp(-\Delta\tau / (C R))$ satisfies $a < 1$ because
$\Delta\tau, C, R > 0$. -/
theorem ThermostaticParams.a_lt_one (P : ThermostaticParams) : P.a < 1 := by
  rw [ThermostaticParams.a_def, Real.exp_lt_one_iff]
  exact div_neg_of_neg_of_pos (neg_neg_of_pos P.hΔτ) (mul_pos P.hC P.hR)

/-- Because $a < 1$, the complementary weight $1 - a$ is strictly positive. -/
theorem ThermostaticParams.one_sub_a_pos (P : ThermostaticParams) : 0 < 1 - P.a :=
  sub_pos.mpr P.a_lt_one

/-- Desired temperature soft safety constraint set $K = [20, 21]\,^\circ\text{C}$
(Section IV-A, `main.tex` lines 439, 458). -/
def thermostaticConstraintSet : Set ℝ :=
  Set.Icc 20 21

@[grind =]
theorem thermostaticConstraintSet_def :
    thermostaticConstraintSet = Set.Icc (20 : ℝ) 21 := by rfl

theorem mem_thermostaticConstraintSet_iff (x : ℝ) :
    x ∈ thermostaticConstraintSet ↔ 20 ≤ x ∧ x ≤ 21 :=
  Iff.rfl

/-- Discrete-time temperature transition dynamics
$f(x, u, w) = a x + (1 - a)(b - \eta R P u) + w$
(Section IV-A, `main.tex` line 430). -/
noncomputable def thermostaticDynamics (P : ThermostaticParams) (x u w : ℝ) : ℝ :=
  P.a * x + (1 - P.a) * (P.b - P.η * P.R * P.P * u) + w

theorem thermostaticDynamics_def (P : ThermostaticParams) (x u w : ℝ) :
    thermostaticDynamics P x u w =
      P.a * x + (1 - P.a) * (P.b - P.η * P.R * P.P * u) + w := by rfl

/-- Joint continuity of the thermostatic regulator dynamics $(x, u, w) \mapsto f(x, u, w)$. -/
theorem continuous_thermostaticDynamics (P : ThermostaticParams) :
    Continuous (fun p : ℝ × ℝ × ℝ ↦ thermostaticDynamics P p.1 p.2.1 p.2.2) := by
  unfold thermostaticDynamics
  fun_prop

/-- Joint Borel measurability of the thermostatic regulator dynamics
$(x, u, w) \mapsto f(x, u, w)$. -/
theorem measurable_thermostaticDynamics (P : ThermostaticParams) :
    Measurable (fun p : ℝ × ℝ × ℝ ↦ thermostaticDynamics P p.1 p.2.1 p.2.2) :=
  (continuous_thermostaticDynamics P).measurable

/-- Stage and terminal temperature deviation cost
$c(x, u) := c_N(x) := \max\{x - 21, 20 - x\}$ relative to $K = [20, 21]\,^\circ\text{C}$
(Section IV-A, `main.tex` line 440). -/
def thermostaticCost (x : ℝ) : ℝ :=
  max (x - 21) (20 - x)

theorem thermostaticCost_def (x : ℝ) :
    thermostaticCost x = max (x - 21) (20 - x) := by rfl

/-- Continuity of the thermostatic deviation cost $x \mapsto \max\{x - 21, 20 - x\}$. -/
theorem continuous_thermostaticCost : Continuous thermostaticCost :=
  (continuous_id.sub continuous_const).max (continuous_const.sub continuous_id)

/-- Borel measurability of the thermostatic deviation cost. -/
theorem measurable_thermostaticCost : Measurable thermostaticCost :=
  continuous_thermostaticCost.measurable

/-- Convexity of the thermostatic deviation cost $x \mapsto \max\{x - 21, 20 - x\}$ on
$\mathbb{R}$. -/
theorem convexOn_thermostaticCost : ConvexOn ℝ Set.univ thermostaticCost := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  simp only [thermostaticCost_def, smul_eq_mul, max_le_iff]
  have h1 : a * (x - 21) + b * (y - 21) ≤
      a * max (x - 21) (20 - x) + b * max (y - 21) (20 - y) :=
    add_le_add (mul_le_mul_of_nonneg_left (le_max_left _ _) ha)
      (mul_le_mul_of_nonneg_left (le_max_left _ _) hb)
  have h2 : a * (20 - x) + b * (20 - y) ≤
      a * max (x - 21) (20 - x) + b * max (y - 21) (20 - y) :=
    add_le_add (mul_le_mul_of_nonneg_left (le_max_right _ _) ha)
      (mul_le_mul_of_nonneg_left (le_max_right _ _) hb)
  constructor <;> linarith

/-- Symmetry of `thermostaticCost` about the midpoint $20.5\,^\circ\text{C}$ of $[20, 21]$. -/
theorem thermostaticCost_symm (x : ℝ) :
    thermostaticCost (41 - x) = thermostaticCost x := by
  simp only [thermostaticCost_def]
  have h1 : 41 - x - 21 = 20 - x := by ring
  have h2 : 20 - (41 - x) = x - 21 := by ring
  rw [h1, h2, max_comm]

/-- Explicit absolute-value representation of the thermostatic deviation cost:
$\max\{x - 21, 20 - x\} = |x - 20.5| - 0.5$. -/
theorem thermostaticCost_eq_abs_sub (x : ℝ) :
    thermostaticCost x = |x - 20.5| - 0.5 := by
  rw [thermostaticCost_def]
  rcases le_total x 20.5 with hx | hx
  · rw [max_eq_right (by linarith), abs_of_nonpos (by linarith)]
    ring
  · rw [max_eq_left (by linarith), abs_of_nonneg (by linarith)]
    ring

/-- Sharp global lower bound $\underline{d} = -1/2$ on the thermostatic deviation cost:
for every $x \in \mathbb{R}$, $-1/2 \le \max\{x - 21, 20 - x\}$. -/
theorem neg_half_le_thermostaticCost (x : ℝ) :
    (-1 / 2 : ℝ) ≤ thermostaticCost x := by
  rw [thermostaticCost_eq_abs_sub]
  linarith [abs_nonneg (x - 20.5)]

/-- The global minimum $-1/2$ of `thermostaticCost` is attained at the midpoint $x = 20.5$. -/
@[grind =]
theorem thermostaticCost_at_midpoint :
    thermostaticCost (20.5 : ℝ) = -1 / 2 := by
  rw [thermostaticCost_eq_abs_sub]
  norm_num

/-- `thermostaticCost x = -1 / 2` if and only if $x = 20.5\,^\circ\text{C}$. -/
theorem thermostaticCost_eq_neg_half_iff (x : ℝ) :
    thermostaticCost x = -1 / 2 ↔ x = 20.5 := by
  rw [thermostaticCost_eq_abs_sub]
  constructor
  · intro h
    have h_abs : |x - 20.5| = 0 := by linarith
    exact sub_eq_zero.mp (abs_eq_zero.mp h_abs)
  · rintro rfl
    norm_num

/-- The thermostatic deviation cost is non-positive if and only if $x$ lies in the soft safety
constraint set $K = [20, 21]\,^\circ\text{C}$
(Section IV-A, `main.tex` lines 426, 439–441). -/
theorem thermostaticCost_le_zero_iff_mem_constraintSet (x : ℝ) :
    thermostaticCost x ≤ 0 ↔ x ∈ thermostaticConstraintSet := by
  rw [thermostaticCost_def, mem_thermostaticConstraintSet_iff, max_le_iff]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨by linarith, by linarith⟩
  · rintro ⟨h1, h2⟩
    exact ⟨by linarith, by linarith⟩

/-- The thermostatic deviation cost is strictly negative if and only if $x \in (20, 21)$,
explaining why cumulative cost $Z$ takes negative values when trajectories remain strictly inside
the desired temperature interval (Section V-A1, `main.tex` lines 440, 613–648). -/
theorem thermostaticCost_lt_zero_iff_mem_Ioo (x : ℝ) :
    thermostaticCost x < 0 ↔ x ∈ Set.Ioo (20 : ℝ) 21 := by
  rw [thermostaticCost_def, Set.mem_Ioo, max_lt_iff]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨by linarith, by linarith⟩
  · rintro ⟨h1, h2⟩
    exact ⟨by linarith, by linarith⟩

/-- Outside the open interval $(20, 21)$, the thermostatic deviation cost is non-negative. -/
theorem thermostaticCost_nonneg_of_not_mem_Ioo {x : ℝ}
    (hx : x ∉ Set.Ioo (20 : ℝ) 21) :
    0 ≤ thermostaticCost x := by
  rcases lt_or_ge (thermostaticCost x) 0 with h_neg | h_nonneg
  · exact False.elim (hx ((thermostaticCost_lt_zero_iff_mem_Ioo x).mp h_neg))
  · exact h_nonneg

/-- Translated non-negative thermostatic cost
$c'(x) := c(x) - \underline{d} = \max\{x - 21, 20 - x\} - (-1/2)$
(Section II-B, line 282; Section III-A, Remark 3, line 467; Section V-A1, line 963). -/
noncomputable def thermostaticCostTranslated (x : ℝ) : ℝ :=
  thermostaticCost x - (-1 / 2)

theorem thermostaticCostTranslated_def (x : ℝ) :
    thermostaticCostTranslated x = thermostaticCost x - (-1 / 2) := by rfl

/-- The translated thermostatic cost equals the distance $|x - 20.5|$ to the midpoint
$20.5\,^\circ\text{C}$ of the desired operating interval $K = [20, 21]\,^\circ\text{C}$. -/
theorem thermostaticCostTranslated_eq_abs (x : ℝ) :
    thermostaticCostTranslated x = |x - 20.5| := by
  rw [thermostaticCostTranslated_def, thermostaticCost_eq_abs_sub]
  ring

/-- The translated thermostatic cost $c'(x) = |x - 20.5|$ is non-negative for all
$x \in \mathbb{R}$. -/
theorem thermostaticCostTranslated_nonneg (x : ℝ) :
    0 ≤ thermostaticCostTranslated x := by
  rw [thermostaticCostTranslated_eq_abs]
  exact abs_nonneg _

/-- Unclamped `thermostaticCost x = max (x - 21) (20 - x)` is unbounded above on `ℝ`, explaining
why Assumption 2's global upper bound requires clamping outside `[xMin, xMax]`
(such as the Table II grid `[18, 23]`). -/
theorem not_bddAbove_thermostaticCost : ¬ BddAbove (Set.range thermostaticCost) := by
  rintro ⟨M, hM⟩
  have h1 : thermostaticCost (M + 22) ≤ M := hM ⟨M + 22, rfl⟩
  rw [thermostaticCost_def] at h1
  linarith [le_max_left (M + 22 - 21) (20 - (M + 22))]

/-! ### LEQG Shifted-State Coordinates and Quadratic Cost (Section V-A1, Figure 9) -/

/-- Shifted state coordinate $\tilde{x}_t := x_t - b$ for the LEQG formulation of the thermostatic
regulator (Section V-A1, Figure 9 caption, `main.tex` line 648). -/
def ThermostaticParams.thermostaticShiftedState (P : ThermostaticParams) (x : ℝ) : ℝ :=
  x - P.b

theorem ThermostaticParams.thermostaticShiftedState_def (P : ThermostaticParams) (x : ℝ) :
    P.thermostaticShiftedState x = x - P.b := by rfl

/-- State transition scalar $A := a$ in the LEQG shifted-state formulation of the thermostatic
regulator (Section V-A1, Figure 9 caption, `main.tex` line 648). -/
noncomputable def ThermostaticParams.thermostaticLEQGA (P : ThermostaticParams) : ℝ :=
  P.a

theorem ThermostaticParams.thermostaticLEQGA_def (P : ThermostaticParams) :
    P.thermostaticLEQGA = P.a := by rfl

/-- Control input scalar $B := (a - 1)\eta R P$ in the LEQG shifted-state formulation of the
thermostatic regulator (Section V-A1, Figure 9 caption, `main.tex` line 648). -/
noncomputable def ThermostaticParams.thermostaticLEQGB (P : ThermostaticParams) : ℝ :=
  (P.a - 1) * P.η * P.R * P.P

theorem ThermostaticParams.thermostaticLEQGB_def (P : ThermostaticParams) :
    P.thermostaticLEQGB = (P.a - 1) * P.η * P.R * P.P := by rfl

/-- Exact equivalence between the affine room temperature dynamics
$x_{t+1} = a x_t + (1 - a)(b - \eta R P u_t) + w_t$ and the linear shifted-state LEQG dynamics
$\tilde{x}_{t+1} = A \tilde{x}_t + B u_t + w_t$ for $\tilde{x}_t = x_t - b$, $A = a$, and
$B = (a - 1)\eta R P$ (Section V-A1, Figure 9 caption, `main.tex` line 648). -/
theorem ThermostaticParams.thermostaticShiftedState_dynamics (P : ThermostaticParams)
    (x u w : ℝ) :
    P.thermostaticShiftedState (thermostaticDynamics P x u w) =
      P.thermostaticLEQGA * P.thermostaticShiftedState x + P.thermostaticLEQGB * u + w := by
  simp only [thermostaticShiftedState_def, thermostaticDynamics_def, thermostaticLEQGA_def,
    thermostaticLEQGB_def]
  ring

export ThermostaticParams (thermostaticShiftedState thermostaticLEQGA thermostaticLEQGB
  thermostaticShiftedState_dynamics)

/-- Quadratic cumulative trajectory cost
$z = \tilde{q} \tilde{x}_N^2 + \sum_{t=0}^{N-1} (\tilde{q} \tilde{x}_t^2 + r u_t^2)$
in the LEQG specialization of the thermostatic regulator
(Section V-A1, Figure 9 caption, `main.tex` line 648). -/
def thermostaticLEQGCost (qTilde r : ℝ) (N : ℕ) (xTilde u : ℕ → ℝ) : ℝ :=
  qTilde * (xTilde N) ^ 2 + ∑ t ∈ Finset.range N, (qTilde * (xTilde t) ^ 2 + r * (u t) ^ 2)

theorem thermostaticLEQGCost_def (qTilde r : ℝ) (N : ℕ) (xTilde u : ℕ → ℝ) :
    thermostaticLEQGCost qTilde r N xTilde u =
      qTilde * (xTilde N) ^ 2 +
        ∑ t ∈ Finset.range N, (qTilde * (xTilde t) ^ 2 + r * (u t) ^ 2) := by rfl

/-- For non-negative weights $\tilde{q} \ge 0$ and $r \ge 0$ (such as $\tilde{q} = 0.01$ and
$r = 1$ in Figure 9), the LEQG quadratic realization cost is non-negative. -/
theorem thermostaticLEQGCost_nonneg {qTilde r : ℝ} (hq : 0 ≤ qTilde) (hr : 0 ≤ r)
    (N : ℕ) (xTilde u : ℕ → ℝ) :
    0 ≤ thermostaticLEQGCost qTilde r N xTilde u := by
  rw [thermostaticLEQGCost_def]
  refine add_nonneg (mul_nonneg hq (sq_nonneg _)) (Finset.sum_nonneg fun t _ ↦ ?_)
  exact add_nonneg (mul_nonneg hq (sq_nonneg _)) (mul_nonneg hr (sq_nonneg _))

/-! ### Concrete `ControlSystemModel` Instantiation for the Thermostatic Regulator -/

/-- Thermostatic deviation cost clamped to a bounded operating temperature interval
$[x_{\min}, x_{\max}]$ (such as the Table II state space domain $[18, 23]\,^\circ\text{C}$,
`main.tex` line 464). -/
def thermostaticClampedCost (xMin xMax x : ℝ) : ℝ :=
  thermostaticCost (max xMin (min xMax x))

theorem thermostaticClampedCost_def (xMin xMax x : ℝ) :
    thermostaticClampedCost xMin xMax x = thermostaticCost (max xMin (min xMax x)) := by rfl

/-- On $[x_{\min}, x_{\max}]$, `thermostaticClampedCost` agrees identically with
`thermostaticCost`. -/
theorem thermostaticClampedCost_eq_of_mem_Icc {xMin xMax x : ℝ}
    (hx : x ∈ Set.Icc xMin xMax) :
    thermostaticClampedCost xMin xMax x = thermostaticCost x := by
  rw [thermostaticClampedCost_def, min_eq_right hx.2, max_eq_right hx.1]

/-- Continuity of `thermostaticClampedCost xMin xMax`. -/
theorem continuous_thermostaticClampedCost (xMin xMax : ℝ) :
    Continuous (thermostaticClampedCost xMin xMax) :=
  continuous_thermostaticCost.comp (continuous_const.max (continuous_const.min continuous_id))

/-- Borel measurability of `thermostaticClampedCost xMin xMax`. -/
theorem measurable_thermostaticClampedCost (xMin xMax : ℝ) :
    Measurable (thermostaticClampedCost xMin xMax) :=
  (continuous_thermostaticClampedCost xMin xMax).measurable

/-- Global lower bound $-1/2 \le \text{thermostaticClampedCost}(x_{\min}, x_{\max}, x)$. -/
theorem neg_half_le_thermostaticClampedCost (xMin xMax x : ℝ) :
    (-1 / 2 : ℝ) ≤ thermostaticClampedCost xMin xMax x :=
  neg_half_le_thermostaticCost _

/-- Upper bound on `thermostaticCost` over any compact interval $[x_{\min}, x_{\max}]$:
$\max\{x - 21, 20 - x\}$ is bounded above by its values at the endpoints
$\max\{c(x_{\min}), c(x_{\max})\}$. -/
theorem thermostaticCost_le_max_endpoints {xMin xMax x : ℝ} (hMin : xMin ≤ x) (hMax : x ≤ xMax) :
    thermostaticCost x ≤ max (thermostaticCost xMin) (thermostaticCost xMax) := by
  simp only [thermostaticCost_def]
  rcases max_choice (x - 21) (20 - x) with h | h
  · rw [h]
    refine le_trans ?_ (le_max_right _ _)
    exact le_trans (by linarith) (le_max_left (xMax - 21) (20 - xMax))
  · rw [h]
    refine le_trans ?_ (le_max_left _ _)
    exact le_trans (by linarith) (le_max_right (xMin - 21) (20 - xMin))

/-- When $x_{\min} \le x_{\max}$, `thermostaticClampedCost` is globally bounded above by
$\max\{c(x_{\min}), c(x_{\max})\}$. -/
theorem thermostaticClampedCost_le_max_endpoints {xMin xMax : ℝ} (h : xMin ≤ xMax) (x : ℝ) :
    thermostaticClampedCost xMin xMax x ≤
      max (thermostaticCost xMin) (thermostaticCost xMax) := by
  rw [thermostaticClampedCost_def]
  refine thermostaticCost_le_max_endpoints (le_max_left xMin (min xMax x)) ?_
  exact max_le h (min_le_left xMax x)

/-- Concrete `ControlSystemModel` instantiation for the thermostatic regulator with i.i.d.
disturbance distribution $\mu_W$ and cost clamped outside $[x_{\min}, x_{\max}]$
(Section IV-A, Table II, `main.tex` lines 428–469). -/
noncomputable def thermostaticControlModel (P : ThermostaticParams) (xMin xMax : ℝ)
    (μ_W : Measure ℝ) [IsProbabilityMeasure μ_W] : ControlSystemModel ℝ ℝ ℝ where
  horizon := P.N
  dynamics := thermostaticDynamics P
  measurable_dynamics := measurable_thermostaticDynamics P
  disturbanceKernel := Kernel.const (ℝ × ℝ) μ_W
  isMarkovKernel := inferInstance
  stageCost := fun x _u ↦ thermostaticClampedCost xMin xMax x
  measurable_stageCost := (measurable_thermostaticClampedCost xMin xMax).comp measurable_fst
  terminalCost := thermostaticClampedCost xMin xMax
  measurable_terminalCost := measurable_thermostaticClampedCost xMin xMax
  costLowerBound := -1 / 2
  le_stageCost := fun x _u ↦ neg_half_le_thermostaticClampedCost xMin xMax x
  le_terminalCost := neg_half_le_thermostaticClampedCost xMin xMax

/-- Whenever $x_{\min} \le x_{\max}$, `thermostaticControlModel` satisfies
`ControlSystemModel.HasUpperCostBound` with $\bar{d} = \max\{c(x_{\min}), c(x_{\max})\}$. -/
theorem thermostaticControlModel_hasUpperCostBound (P : ThermostaticParams)
    {xMin xMax : ℝ} (h : xMin ≤ xMax) (μ_W : Measure ℝ) [IsProbabilityMeasure μ_W] :
    (thermostaticControlModel P xMin xMax μ_W).HasUpperCostBound
      (max (thermostaticCost xMin) (thermostaticCost xMax)) :=
  (ControlSystemModel.hasUpperCostBound_iff _ _).mpr
    ⟨fun x _u ↦ thermostaticClampedCost_le_max_endpoints h x,
      fun x ↦ thermostaticClampedCost_le_max_endpoints h x⟩

/-! ## Section IV-B: Two-Tank Stormwater System Model -/

/-- Physical and discretization parameters for the two-tank stormwater system with automated pump,
passive storm sewer drain, and linearized combined sewer outlet regulators
(Section IV-B, Table III, `main.tex` lines 517–554). -/
structure StormwaterParams where
  /-- Surface area $a_1$ of tank 1 ($\text{ft}^2$, Table III: $30000$). -/
  a₁ : ℝ
  /-- Surface area $a_2$ of tank 2 ($\text{ft}^2$, Table III: $10000$). -/
  a₂ : ℝ
  /-- Outlet discharge coefficient $c_{\mathrm{d}}$ (dimensionless, Table III: $0.61$). -/
  cd : ℝ
  /-- Step duration $\Delta\tau$ of $[t, t+1)$ ($\text{s}$, Table III: $5\,\text{min} = 300$). -/
  Δτ : ℝ
  /-- Pumping start-up threshold half-width $\epsilon$ ($\text{ft}$, Table III: $1/12$). -/
  ε : ℝ
  /-- Gravitational acceleration $\tilde{g}$ ($\text{ft}/\text{s}^2$, Table III: $32.2$). -/
  gTilde : ℝ
  /-- Maximum water level $\overline{k}_1$ of tank 1 ($\text{ft}$, Table III: $5.5$). -/
  kBar₁ : ℝ
  /-- Maximum water level $\overline{k}_2$ of tank 2 ($\text{ft}$, Table III: $7$). -/
  kBar₂ : ℝ
  /-- Discrete time horizon length $N$ (Table III: $48$). -/
  N : ℕ
  /-- Number of combined sewer outlets $\mathrm{N}_{\mathrm{cs}, 1}$ in tank 1 (Table III: $3$). -/
  nCS₁ : ℕ
  /-- Number of combined sewer outlets $\mathrm{N}_{\mathrm{cs}, 2}$ in tank 2 (Table III: $1$). -/
  nCS₂ : ℕ
  /-- Circumference-to-diameter ratio $\tilde{\pi}$ (Table III: $3.14$). -/
  piTilde : ℝ
  /-- Maximum desired pumping rate $\overline{q}_{\mathrm{p}}$ ($\text{cfs}$, Table III: $10$). -/
  qBarP : ℝ
  /-- Tank 1 CS outlet radius $r_{\mathrm{cs}, 1}$ ($\text{ft}$, Table III: $1/4$). -/
  rCS₁ : ℝ
  /-- Tank 2 CS outlet radius $r_{\mathrm{cs}, 2}$ ($\text{ft}$, Table III: $3/8$). -/
  rCS₂ : ℝ
  /-- Storm sewer outlet radius $r_{\mathrm{s}}$ in tank 2 ($\text{ft}$, Table III: $1/3$). -/
  rS : ℝ
  /-- Pumping threshold elevation $z_{\mathrm{p}}$ ($\text{ft}$, Table III: $1$). -/
  zP : ℝ
  /-- Tank 1 CS outlet elevation $z_{\mathrm{cs}, 1}$ ($\text{ft}$, Table III: $3$). -/
  zCS₁ : ℝ
  /-- Tank 2 CS outlet elevation $z_{\mathrm{cs}, 2}$ ($\text{ft}$, Table III: $4$). -/
  zCS₂ : ℝ
  /-- Storm sewer outlet elevation $z_{\mathrm{s}}$ in tank 2 ($\text{ft}$, Table III: $1$). -/
  zS : ℝ
  /-- Positivity of tank 1 surface area $a_1 > 0$. -/
  ha₁ : 0 < a₁
  /-- Positivity of tank 2 surface area $a_2 > 0$. -/
  ha₂ : 0 < a₂
  /-- Positivity of discharge coefficient $c_{\mathrm{d}} > 0$. -/
  hcd : 0 < cd
  /-- Positivity of step duration $\Delta\tau > 0$. -/
  hΔτ : 0 < Δτ
  /-- Positivity of start-up half-width $\epsilon > 0$. -/
  hε : 0 < ε
  /-- Positivity of gravity $\tilde{g} > 0$. -/
  hg : 0 < gTilde
  /-- Positivity of $\tilde{\pi} > 0$. -/
  hpi : 0 < piTilde
  /-- Non-negativity of maximum desired pumping rate $\overline{q}_{\mathrm{p}} \ge 0$. -/
  hqBarP : 0 ≤ qBarP
  /-- Tank 1 CS outlet elevation lies below capacity: $z_{\mathrm{cs}, 1} < \overline{k}_1$. -/
  hzCS₁ : zCS₁ < kBar₁
  /-- Tank 2 CS outlet elevation lies below capacity: $z_{\mathrm{cs}, 2} < \overline{k}_2$. -/
  hzCS₂ : zCS₂ < kBar₂
  /-- Storm sewer outlet elevation lies below capacity: $z_{\mathrm{s}} < \overline{k}_2$. -/
  hzS : zS < kBar₂
  /-- Tank 1 has at least one CS outlet: $\mathrm{N}_{\mathrm{cs}, 1} > 0$. -/
  hnCS₁ : 0 < nCS₁
  /-- Tank 2 has at least one CS outlet: $\mathrm{N}_{\mathrm{cs}, 2} > 0$. -/
  hnCS₂ : 0 < nCS₂
  /-- Positivity of tank 1 CS outlet radius $r_{\mathrm{cs}, 1} > 0$. -/
  hrCS₁ : 0 < rCS₁
  /-- Positivity of tank 2 CS outlet radius $r_{\mathrm{cs}, 2} > 0$. -/
  hrCS₂ : 0 < rCS₂
  /-- Positivity of storm sewer outlet radius $r_{\mathrm{s}} > 0$. -/
  hrS : 0 < rS

/-- Canonical stormwater system parameters from Table III (`main.tex` lines 525–548), with step
duration $\Delta\tau = 5\,\text{min} = 300\,\text{s}$ expressed in seconds to match flow rates in
$\text{cfs}$ ($\text{ft}^3/\text{s}$). -/
noncomputable def defaultStormwaterParams : StormwaterParams where
  a₁ := 30000
  a₂ := 10000
  cd := 61 / 100
  Δτ := 300
  ε := 1 / 12
  gTilde := 322 / 10
  kBar₁ := 11 / 2
  kBar₂ := 7
  N := 48
  nCS₁ := 3
  nCS₂ := 1
  piTilde := 314 / 100
  qBarP := 10
  rCS₁ := 1 / 4
  rCS₂ := 3 / 8
  rS := 1 / 3
  zP := 1
  zCS₁ := 3
  zCS₂ := 4
  zS := 1
  ha₁ := by norm_num
  ha₂ := by norm_num
  hcd := by norm_num
  hΔτ := by norm_num
  hε := by norm_num
  hg := by norm_num
  hpi := by norm_num
  hqBarP := by norm_num
  hzCS₁ := by norm_num
  hzCS₂ := by norm_num
  hzS := by norm_num
  hnCS₁ := by decide
  hnCS₂ := by decide
  hrCS₁ := by norm_num
  hrCS₂ := by norm_num
  hrS := by norm_num

/-! ### Linearized Outlet Regulators and Combined Sewer / Storm Sewer Outflows -/

/-- Maximum combined sewer outflow rate
$\overline{q}_{\mathrm{cs}, 1} := c_{\mathrm{d}} \tilde{\pi} r_{\mathrm{cs}, 1}^2
\sqrt{2 \tilde{g} (\overline{k}_1 - z_{\mathrm{cs}, 1})}$ from a single CS outlet in tank 1
(Section IV-B, `main.tex` line 489). -/
noncomputable def StormwaterParams.qBarCS₁ (P : StormwaterParams) : ℝ :=
  P.cd * P.piTilde * P.rCS₁ ^ 2 * Real.sqrt (2 * P.gTilde * (P.kBar₁ - P.zCS₁))

theorem StormwaterParams.qBarCS₁_def (P : StormwaterParams) :
    P.qBarCS₁ =
      P.cd * P.piTilde * P.rCS₁ ^ 2 * Real.sqrt (2 * P.gTilde * (P.kBar₁ - P.zCS₁)) := by rfl

/-- Strict positivity of tank 1's maximum single-outlet CS flow rate
$\overline{q}_{\mathrm{cs}, 1}$. -/
theorem StormwaterParams.qBarCS₁_pos (P : StormwaterParams) : 0 < P.qBarCS₁ := by
  rw [qBarCS₁_def]
  have h_sub : 0 < P.kBar₁ - P.zCS₁ := sub_pos.mpr P.hzCS₁
  have h_C := P.hcd
  have h_pi := P.hpi
  have h_r := P.hrCS₁
  have h_g := P.hg
  positivity

/-- Maximum combined sewer outflow rate
$\overline{q}_{\mathrm{cs}, 2} := c_{\mathrm{d}} \tilde{\pi} r_{\mathrm{cs}, 2}^2
\sqrt{2 \tilde{g} (\overline{k}_2 - z_{\mathrm{cs}, 2})}$ from a single CS outlet in tank 2
(Section IV-B, `main.tex` line 489). -/
noncomputable def StormwaterParams.qBarCS₂ (P : StormwaterParams) : ℝ :=
  P.cd * P.piTilde * P.rCS₂ ^ 2 * Real.sqrt (2 * P.gTilde * (P.kBar₂ - P.zCS₂))

theorem StormwaterParams.qBarCS₂_def (P : StormwaterParams) :
    P.qBarCS₂ =
      P.cd * P.piTilde * P.rCS₂ ^ 2 * Real.sqrt (2 * P.gTilde * (P.kBar₂ - P.zCS₂)) := by rfl

/-- Strict positivity of tank 2's maximum single-outlet CS flow rate
$\overline{q}_{\mathrm{cs}, 2}$. -/
theorem StormwaterParams.qBarCS₂_pos (P : StormwaterParams) : 0 < P.qBarCS₂ := by
  rw [qBarCS₂_def]
  have h_sub : 0 < P.kBar₂ - P.zCS₂ := sub_pos.mpr P.hzCS₂
  have h_C := P.hcd
  have h_pi := P.hpi
  have h_r := P.hrCS₂
  have h_g := P.hg
  positivity

/-- Maximum storm sewer outflow rate
$\overline{q}_{\mathrm{s}} := c_{\mathrm{d}} \tilde{\pi} r_{\mathrm{s}}^2
\sqrt{2 \tilde{g} (\overline{k}_2 - z_{\mathrm{s}})}$ from tank 2
(Section IV-B, `main.tex` line 513). -/
noncomputable def StormwaterParams.qBarStorm (P : StormwaterParams) : ℝ :=
  P.cd * P.piTilde * P.rS ^ 2 * Real.sqrt (2 * P.gTilde * (P.kBar₂ - P.zS))

theorem StormwaterParams.qBarStorm_def (P : StormwaterParams) :
    P.qBarStorm =
      P.cd * P.piTilde * P.rS ^ 2 * Real.sqrt (2 * P.gTilde * (P.kBar₂ - P.zS)) := by rfl

/-- Strict positivity of tank 2's maximum storm sewer outflow rate $\overline{q}_{\mathrm{s}}$. -/
theorem StormwaterParams.qBarStorm_pos (P : StormwaterParams) : 0 < P.qBarStorm := by
  rw [qBarStorm_def]
  have h_sub : 0 < P.kBar₂ - P.zS := sub_pos.mpr P.hzS
  have h_C := P.hcd
  have h_pi := P.hpi
  have h_r := P.hrS
  have h_g := P.hg
  positivity

/-- Linearized outlet flow regulator profile
$q_{\mathrm{lin}}(x) := \overline{q} - \frac{\overline{q}}{\overline{k} - z_{\mathrm{out}}}
\min\{\overline{k} - x, \overline{k} - z_{\mathrm{out}}\}$
(Section IV-B, Eq. (18) & line 512, `main.tex` lines 487, 512). -/
noncomputable def qLinRegulator (qBar kBar z_out x : ℝ) : ℝ :=
  qBar - (qBar / (kBar - z_out)) * min (kBar - x) (kBar - z_out)

theorem qLinRegulator_def (qBar kBar z_out x : ℝ) :
    qLinRegulator qBar kBar z_out x =
      qBar - (qBar / (kBar - z_out)) * min (kBar - x) (kBar - z_out) := by rfl

/-- Fundamental rectifier representation of the linearized outlet regulator: when
$z_{\mathrm{out}} < \overline{k}$,
$\overline{q} - \frac{\overline{q}}{\overline{k} - z_{\mathrm{out}}}
\min\{\overline{k} - x, \overline{k} - z_{\mathrm{out}}\} =
\frac{\overline{q}}{\overline{k} - z_{\mathrm{out}}} \max\{x - z_{\mathrm{out}}, 0\}$. -/
theorem qLinRegulator_eq_max {qBar kBar z_out : ℝ} (hz : z_out < kBar) (x : ℝ) :
    qLinRegulator qBar kBar z_out x =
      (qBar / (kBar - z_out)) * max (x - z_out) 0 := by
  rw [qLinRegulator_def]
  have h_ne : kBar - z_out ≠ 0 := sub_ne_zero.mpr (ne_of_gt hz)
  have h_min_max : (kBar - z_out) - min (kBar - x) (kBar - z_out) = max (x - z_out) 0 := by
    rcases le_total x z_out with hx | hx
    · rw [min_eq_right (by linarith), max_eq_right (by linarith)]
      ring
    · rw [min_eq_left (by linarith), max_eq_left (by linarith)]
      ring
  calc qBar - (qBar / (kBar - z_out)) * min (kBar - x) (kBar - z_out)
      = (qBar / (kBar - z_out)) * (kBar - z_out) -
          (qBar / (kBar - z_out)) * min (kBar - x) (kBar - z_out) := by
        rw [div_mul_cancel₀ qBar h_ne]
    _ = (qBar / (kBar - z_out)) * ((kBar - z_out) - min (kBar - x) (kBar - z_out)) := by ring
    _ = (qBar / (kBar - z_out)) * max (x - z_out) 0 := by rw [h_min_max]

/-- Continuity of `qLinRegulator qBar kBar z_out`. -/
theorem continuous_qLinRegulator (qBar kBar z_out : ℝ) :
    Continuous (qLinRegulator qBar kBar z_out) := by
  unfold qLinRegulator
  fun_prop

/-- Monotonicity of `qLinRegulator qBar kBar z_out` when $\overline{q} \ge 0$ and
$z_{\mathrm{out}} < \overline{k}$. -/
theorem monotone_qLinRegulator {qBar kBar z_out : ℝ} (hq : 0 ≤ qBar) (hz : z_out < kBar) :
    Monotone (qLinRegulator qBar kBar z_out) := by
  intro x y hxy
  rw [qLinRegulator_eq_max hz x, qLinRegulator_eq_max hz y]
  have h_slope : 0 ≤ qBar / (kBar - z_out) := div_nonneg hq (sub_nonneg.mpr (le_of_lt hz))
  exact mul_le_mul_of_nonneg_left (max_le_max_right 0 (sub_le_sub_right hxy z_out)) h_slope

/-- Non-negativity of `qLinRegulator` when $\overline{q} \ge 0$ and
$z_{\mathrm{out}} < \overline{k}$. -/
theorem qLinRegulator_nonneg {qBar kBar z_out : ℝ} (hq : 0 ≤ qBar) (hz : z_out < kBar) (x : ℝ) :
    0 ≤ qLinRegulator qBar kBar z_out x := by
  rw [qLinRegulator_eq_max hz x]
  exact mul_nonneg (div_nonneg hq (sub_nonneg.mpr (le_of_lt hz))) (le_max_right _ _)

/-- For $\overline{q} > 0$ and $z_{\mathrm{out}} < \overline{k}$, the linearized regulator outflow
vanishes if and only if the water level $x$ is at or below the outlet elevation
$z_{\mathrm{out}}$. -/
theorem qLinRegulator_eq_zero_iff {qBar kBar z_out : ℝ} (hq : 0 < qBar) (hz : z_out < kBar)
    (x : ℝ) :
    qLinRegulator qBar kBar z_out x = 0 ↔ x ≤ z_out := by
  rw [qLinRegulator_eq_max hz x, mul_eq_zero]
  have h_slope : qBar / (kBar - z_out) ≠ 0 :=
    ne_of_gt (div_pos hq (sub_pos.mpr hz))
  simp only [h_slope, false_or]
  constructor
  · intro h
    have h_le : x - z_out ≤ max (x - z_out) 0 := le_max_left _ _
    linarith
  · intro h
    exact max_eq_right (sub_nonpos.mpr h)

/-- When $x \le \overline{k}$, $\overline{q} \ge 0$, and $z_{\mathrm{out}} < \overline{k}$, the
linearized regulator outflow is bounded above by the maximum outlet capacity $\overline{q}$. -/
theorem qLinRegulator_le_qBar {qBar kBar z_out x : ℝ} (hq : 0 ≤ qBar) (hz : z_out < kBar)
    (hx : x ≤ kBar) :
    qLinRegulator qBar kBar z_out x ≤ qBar := by
  have h_at_kBar : qLinRegulator qBar kBar z_out kBar = qBar := by
    rw [qLinRegulator_eq_max hz kBar, max_eq_left (sub_nonneg.mpr (le_of_lt hz)),
      div_mul_cancel₀ qBar (sub_ne_zero.mpr (ne_of_gt hz))]
  exact (monotone_qLinRegulator hq hz hx).trans_eq h_at_kBar

/-- Single-outlet linearized CS regulator outflow $q_{\mathrm{lin}, 1}(x_1)$ in tank 1
(Section IV-B, Eq. (18), `main.tex` line 487). -/
noncomputable def StormwaterParams.qLin₁ (P : StormwaterParams) (x₁ : ℝ) : ℝ :=
  qLinRegulator P.qBarCS₁ P.kBar₁ P.zCS₁ x₁

theorem StormwaterParams.qLin₁_def (P : StormwaterParams) (x₁ : ℝ) :
    P.qLin₁ x₁ = qLinRegulator P.qBarCS₁ P.kBar₁ P.zCS₁ x₁ := by rfl

/-- Single-outlet linearized CS regulator outflow $q_{\mathrm{lin}, 2}(x_2)$ in tank 2
(Section IV-B, Eq. (18), `main.tex` line 487). -/
noncomputable def StormwaterParams.qLin₂ (P : StormwaterParams) (x₂ : ℝ) : ℝ :=
  qLinRegulator P.qBarCS₂ P.kBar₂ P.zCS₂ x₂

theorem StormwaterParams.qLin₂_def (P : StormwaterParams) (x₂ : ℝ) :
    P.qLin₂ x₂ = qLinRegulator P.qBarCS₂ P.kBar₂ P.zCS₂ x₂ := by rfl

/-- Total combined sewer outflow rate
$q_{\mathrm{cso}, 1}(x_1) := q_{\mathrm{lin}, 1}(x_1) \cdot \mathrm{N}_{\mathrm{cs}, 1}$ from tank 1
(Section IV-B, Eq. (18), `main.tex` line 486). -/
noncomputable def StormwaterParams.qCSO₁ (P : StormwaterParams) (x₁ : ℝ) : ℝ :=
  P.qLin₁ x₁ * (P.nCS₁ : ℝ)

theorem StormwaterParams.qCSO₁_def (P : StormwaterParams) (x₁ : ℝ) :
    P.qCSO₁ x₁ = P.qLin₁ x₁ * (P.nCS₁ : ℝ) := by rfl

/-- Total combined sewer outflow rate
$q_{\mathrm{cso}, 2}(x_2) := q_{\mathrm{lin}, 2}(x_2) \cdot \mathrm{N}_{\mathrm{cs}, 2}$ from tank 2
(Section IV-B, Eq. (18), `main.tex` line 486). -/
noncomputable def StormwaterParams.qCSO₂ (P : StormwaterParams) (x₂ : ℝ) : ℝ :=
  P.qLin₂ x₂ * (P.nCS₂ : ℝ)

theorem StormwaterParams.qCSO₂_def (P : StormwaterParams) (x₂ : ℝ) :
    P.qCSO₂ x₂ = P.qLin₂ x₂ * (P.nCS₂ : ℝ) := by rfl

/-- Passive storm sewer outflow rate
$q_{\mathrm{storm}}(x_2) := \overline{q}_{\mathrm{s}} -
\frac{\overline{q}_{\mathrm{s}}}{\overline{k}_2 - z_{\mathrm{s}}}
\min\{\overline{k}_2 - x_2, \overline{k}_2 - z_{\mathrm{s}}\}$ from tank 2
(Section IV-B, `main.tex` line 512). -/
noncomputable def StormwaterParams.qStorm (P : StormwaterParams) (x₂ : ℝ) : ℝ :=
  qLinRegulator P.qBarStorm P.kBar₂ P.zS x₂

theorem StormwaterParams.qStorm_def (P : StormwaterParams) (x₂ : ℝ) :
    P.qStorm x₂ = qLinRegulator P.qBarStorm P.kBar₂ P.zS x₂ := by rfl

/-- Continuity of tank 1 single-outlet linearized CS regulator outflow `P.qLin₁`. -/
theorem StormwaterParams.continuous_qLin₁ (P : StormwaterParams) : Continuous P.qLin₁ :=
  continuous_qLinRegulator P.qBarCS₁ P.kBar₁ P.zCS₁

/-- Continuity of tank 2 single-outlet linearized CS regulator outflow `P.qLin₂`. -/
theorem StormwaterParams.continuous_qLin₂ (P : StormwaterParams) : Continuous P.qLin₂ :=
  continuous_qLinRegulator P.qBarCS₂ P.kBar₂ P.zCS₂

/-- Continuity of tank 1 total combined sewer outflow `P.qCSO₁`. -/
theorem StormwaterParams.continuous_qCSO₁ (P : StormwaterParams) : Continuous P.qCSO₁ :=
  P.continuous_qLin₁.mul continuous_const

/-- Continuity of tank 2 total combined sewer outflow `P.qCSO₂`. -/
theorem StormwaterParams.continuous_qCSO₂ (P : StormwaterParams) : Continuous P.qCSO₂ :=
  P.continuous_qLin₂.mul continuous_const

/-- Continuity of tank 2 storm sewer outflow `P.qStorm`. -/
theorem StormwaterParams.continuous_qStorm (P : StormwaterParams) : Continuous P.qStorm :=
  continuous_qLinRegulator P.qBarStorm P.kBar₂ P.zS

/-- Monotonicity of tank 1 single-outlet linearized CS outflow `P.qLin₁`. -/
theorem StormwaterParams.monotone_qLin₁ (P : StormwaterParams) : Monotone P.qLin₁ :=
  monotone_qLinRegulator (le_of_lt P.qBarCS₁_pos) P.hzCS₁

/-- Monotonicity of tank 2 single-outlet linearized CS outflow `P.qLin₂`. -/
theorem StormwaterParams.monotone_qLin₂ (P : StormwaterParams) : Monotone P.qLin₂ :=
  monotone_qLinRegulator (le_of_lt P.qBarCS₂_pos) P.hzCS₂

/-- Monotonicity of tank 1 total combined sewer outflow `P.qCSO₁`. -/
theorem StormwaterParams.monotone_qCSO₁ (P : StormwaterParams) : Monotone P.qCSO₁ :=
  fun _ _ hxy ↦ mul_le_mul_of_nonneg_right (P.monotone_qLin₁ hxy) (Nat.cast_nonneg _)

/-- Monotonicity of tank 2 total combined sewer outflow `P.qCSO₂`. -/
theorem StormwaterParams.monotone_qCSO₂ (P : StormwaterParams) : Monotone P.qCSO₂ :=
  fun _ _ hxy ↦ mul_le_mul_of_nonneg_right (P.monotone_qLin₂ hxy) (Nat.cast_nonneg _)

/-- Monotonicity of tank 2 storm sewer outflow `P.qStorm`. -/
theorem StormwaterParams.monotone_qStorm (P : StormwaterParams) : Monotone P.qStorm :=
  monotone_qLinRegulator (le_of_lt P.qBarStorm_pos) P.hzS

/-- Non-negativity of tank 1 single-outlet linearized CS outflow `P.qLin₁`. -/
theorem StormwaterParams.qLin₁_nonneg (P : StormwaterParams) (x₁ : ℝ) : 0 ≤ P.qLin₁ x₁ :=
  qLinRegulator_nonneg (le_of_lt P.qBarCS₁_pos) P.hzCS₁ x₁

/-- Non-negativity of tank 2 single-outlet linearized CS outflow `P.qLin₂`. -/
theorem StormwaterParams.qLin₂_nonneg (P : StormwaterParams) (x₂ : ℝ) : 0 ≤ P.qLin₂ x₂ :=
  qLinRegulator_nonneg (le_of_lt P.qBarCS₂_pos) P.hzCS₂ x₂

/-- Non-negativity of tank 1 total combined sewer outflow `P.qCSO₁`. -/
theorem StormwaterParams.qCSO₁_nonneg (P : StormwaterParams) (x₁ : ℝ) : 0 ≤ P.qCSO₁ x₁ :=
  mul_nonneg (P.qLin₁_nonneg x₁) (Nat.cast_nonneg _)

/-- Non-negativity of tank 2 total combined sewer outflow `P.qCSO₂`. -/
theorem StormwaterParams.qCSO₂_nonneg (P : StormwaterParams) (x₂ : ℝ) : 0 ≤ P.qCSO₂ x₂ :=
  mul_nonneg (P.qLin₂_nonneg x₂) (Nat.cast_nonneg _)

/-- Non-negativity of tank 2 storm sewer outflow `P.qStorm`. -/
theorem StormwaterParams.qStorm_nonneg (P : StormwaterParams) (x₂ : ℝ) : 0 ≤ P.qStorm x₂ :=
  qLinRegulator_nonneg (le_of_lt P.qBarStorm_pos) P.hzS x₂

/-- Tank 1 combined sewer discharge vanishes if and only if $x_1 \le z_{\mathrm{cs}, 1}$. -/
theorem StormwaterParams.qCSO₁_eq_zero_iff (P : StormwaterParams) (x₁ : ℝ) :
    P.qCSO₁ x₁ = 0 ↔ x₁ ≤ P.zCS₁ := by
  rw [qCSO₁_def, mul_eq_zero]
  have hN : (P.nCS₁ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt P.hnCS₁)
  simp only [hN, or_false, qLin₁_def]
  exact qLinRegulator_eq_zero_iff P.qBarCS₁_pos P.hzCS₁ x₁

/-- Tank 2 combined sewer discharge vanishes if and only if $x_2 \le z_{\mathrm{cs}, 2}$. -/
theorem StormwaterParams.qCSO₂_eq_zero_iff (P : StormwaterParams) (x₂ : ℝ) :
    P.qCSO₂ x₂ = 0 ↔ x₂ ≤ P.zCS₂ := by
  rw [qCSO₂_def, mul_eq_zero]
  have hN : (P.nCS₂ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt P.hnCS₂)
  simp only [hN, or_false, qLin₂_def]
  exact qLinRegulator_eq_zero_iff P.qBarCS₂_pos P.hzCS₂ x₂

/-- Tank 2 storm sewer discharge vanishes if and only if $x_2 \le z_{\mathrm{s}}$. -/
theorem StormwaterParams.qStorm_eq_zero_iff (P : StormwaterParams) (x₂ : ℝ) :
    P.qStorm x₂ = 0 ↔ x₂ ≤ P.zS :=
  qLinRegulator_eq_zero_iff P.qBarStorm_pos P.hzS x₂

/-- On $x_1 \le \overline{k}_1$, $q_{\mathrm{lin}, 1}(x_1) \le \overline{q}_{\mathrm{cs}, 1}$. -/
theorem StormwaterParams.qLin₁_le_qBarCS₁ (P : StormwaterParams) {x₁ : ℝ}
    (hx₁ : x₁ ≤ P.kBar₁) :
    P.qLin₁ x₁ ≤ P.qBarCS₁ :=
  qLinRegulator_le_qBar (le_of_lt P.qBarCS₁_pos) P.hzCS₁ hx₁

/-- On $x_2 \le \overline{k}_2$, $q_{\mathrm{lin}, 2}(x_2) \le \overline{q}_{\mathrm{cs}, 2}$. -/
theorem StormwaterParams.qLin₂_le_qBarCS₂ (P : StormwaterParams) {x₂ : ℝ}
    (hx₂ : x₂ ≤ P.kBar₂) :
    P.qLin₂ x₂ ≤ P.qBarCS₂ :=
  qLinRegulator_le_qBar (le_of_lt P.qBarCS₂_pos) P.hzCS₂ hx₂

/-- On $x_2 \le \overline{k}_2$, $q_{\mathrm{storm}}(x_2) \le \overline{q}_{\mathrm{s}}$. -/
theorem StormwaterParams.qStorm_le_qBarStorm (P : StormwaterParams) {x₂ : ℝ}
    (hx₂ : x₂ ≤ P.kBar₂) :
    P.qStorm x₂ ≤ P.qBarStorm :=
  qLinRegulator_le_qBar (le_of_lt P.qBarStorm_pos) P.hzS hx₂

/-- On $x_1 \le \overline{k}_1$,
$q_{\mathrm{cso}, 1}(x_1) \le \overline{q}_{\mathrm{cs}, 1} \cdot \mathrm{N}_{\mathrm{cs}, 1}$. -/
theorem StormwaterParams.qCSO₁_le_max (P : StormwaterParams) {x₁ : ℝ} (hx₁ : x₁ ≤ P.kBar₁) :
    P.qCSO₁ x₁ ≤ P.qBarCS₁ * (P.nCS₁ : ℝ) :=
  mul_le_mul_of_nonneg_right (P.qLin₁_le_qBarCS₁ hx₁) (Nat.cast_nonneg _)

/-- On $x_2 \le \overline{k}_2$,
$q_{\mathrm{cso}, 2}(x_2) \le \overline{q}_{\mathrm{cs}, 2} \cdot \mathrm{N}_{\mathrm{cs}, 2}$. -/
theorem StormwaterParams.qCSO₂_le_max (P : StormwaterParams) {x₂ : ℝ} (hx₂ : x₂ ≤ P.kBar₂) :
    P.qCSO₂ x₂ ≤ P.qBarCS₂ * (P.nCS₂ : ℝ) :=
  mul_le_mul_of_nonneg_right (P.qLin₂_le_qBarCS₂ hx₂) (Nat.cast_nonneg _)

/-! ### Pump Flow Rate with Continuous Start-Up Phase (Eq. (19a)) -/

/-- Tank 1 low-water cut-off condition $\mathcal{I}_1(x_1, u) := (x_1 < z_{\mathrm{p}} - \epsilon)
\land (u < 0)$ when pumping from tank 1 to tank 2
(Section IV-B, Eq. (19b), `main.tex` line 506). -/
def StormwaterParams.pumpLow₁ (P : StormwaterParams) (x₁ u : ℝ) : Prop :=
  x₁ < P.zP - P.ε ∧ u < 0

theorem StormwaterParams.pumpLow₁_iff (P : StormwaterParams) (x₁ u : ℝ) :
    P.pumpLow₁ x₁ u ↔ x₁ < P.zP - P.ε ∧ u < 0 := by rfl

/-- Tank 2 low-water cut-off condition $\mathcal{I}_2(x_2, u) := (x_2 < z_{\mathrm{p}} - \epsilon)
\land (u \ge 0)$ when pumping from tank 2 to tank 1
(Section IV-B, Eq. (19b), `main.tex` line 507). -/
def StormwaterParams.pumpLow₂ (P : StormwaterParams) (x₂ u : ℝ) : Prop :=
  x₂ < P.zP - P.ε ∧ 0 ≤ u

theorem StormwaterParams.pumpLow₂_iff (P : StormwaterParams) (x₂ u : ℝ) :
    P.pumpLow₂ x₂ u ↔ x₂ < P.zP - P.ε ∧ 0 ≤ u := by rfl

noncomputable instance StormwaterParams.instDecidablePumpLow₁ (P : StormwaterParams)
    (x₁ u : ℝ) : Decidable (P.pumpLow₁ x₁ u) :=
  inferInstanceAs (Decidable (x₁ < P.zP - P.ε ∧ u < 0))

noncomputable instance StormwaterParams.instDecidablePumpLow₂ (P : StormwaterParams)
    (x₂ u : ℝ) : Decidable (P.pumpLow₂ x₂ u) :=
  inferInstanceAs (Decidable (x₂ < P.zP - P.ε ∧ 0 ≤ u))

/-- Pump start-up phase function
$\ell(x_i, u) :=
\frac{u \cdot \overline{q}_{\mathrm{p}}}{2\epsilon} (x_i + \epsilon - z_{\mathrm{p}})$
(Section IV-B, `main.tex` line 509). -/
noncomputable def StormwaterParams.pumpStartup (P : StormwaterParams) (x_i u : ℝ) : ℝ :=
  (u * P.qBarP / (2 * P.ε)) * (x_i + P.ε - P.zP)

theorem StormwaterParams.pumpStartup_def (P : StormwaterParams) (x_i u : ℝ) :
    P.pumpStartup x_i u = (u * P.qBarP / (2 * P.ε)) * (x_i + P.ε - P.zP) := by rfl

/-- Bidirectional pump flow rate $q_{\mathrm{pump}}(x, u)$ between tank 1 and tank 2
(Section IV-B, Eq. (19a), `main.tex` lines 499–503). -/
noncomputable def StormwaterParams.qPump (P : StormwaterParams) (x : ℝ × ℝ) (u : ℝ) : ℝ :=
  if P.pumpLow₁ x.1 u ∨ P.pumpLow₂ x.2 u then 0
  else if x.1 ∈ Set.Icc (P.zP - P.ε) (P.zP + P.ε) ∧ u < 0 then P.pumpStartup x.1 u
  else if x.2 ∈ Set.Icc (P.zP - P.ε) (P.zP + P.ε) ∧ 0 ≤ u then P.pumpStartup x.2 u
  else u * P.qBarP

/-- Unfolding equation for `StormwaterParams.qPump`. -/
theorem StormwaterParams.qPump_def (P : StormwaterParams) (x : ℝ × ℝ) (u : ℝ) :
    P.qPump x u =
      if P.pumpLow₁ x.1 u ∨ P.pumpLow₂ x.2 u then 0
      else if x.1 ∈ Set.Icc (P.zP - P.ε) (P.zP + P.ε) ∧ u < 0 then P.pumpStartup x.1 u
      else if x.2 ∈ Set.Icc (P.zP - P.ε) (P.zP + P.ε) ∧ 0 ≤ u then P.pumpStartup x.2 u
      else u * P.qBarP := by rfl

/-- Normalized start-up ramp factor
$\mathrm{clamp}_{[0, 1]}\!\big(\frac{x_i + \epsilon - z_{\mathrm{p}}}{2\epsilon}\big) =
\max\big\{0, \min\big\{1, \frac{x_i + \epsilon - z_{\mathrm{p}}}{2\epsilon}\big\}\big\}$. -/
noncomputable def StormwaterParams.pumpRamp (P : StormwaterParams) (x_i : ℝ) : ℝ :=
  max 0 (min 1 ((x_i + P.ε - P.zP) / (2 * P.ε)))

theorem StormwaterParams.pumpRamp_def (P : StormwaterParams) (x_i : ℝ) :
    P.pumpRamp x_i = max 0 (min 1 ((x_i + P.ε - P.zP) / (2 * P.ε))) := by rfl

/-- Continuity of the normalized pump start-up ramp `P.pumpRamp`. -/
theorem StormwaterParams.continuous_pumpRamp (P : StormwaterParams) :
    Continuous P.pumpRamp := by
  simp only [funext P.pumpRamp_def]
  fun_prop

/-- The normalized pump ramp factor takes values in $[0, 1]$. -/
theorem StormwaterParams.pumpRamp_nonneg (P : StormwaterParams) (x_i : ℝ) :
    0 ≤ P.pumpRamp x_i := by
  rw [P.pumpRamp_def]
  exact le_max_left 0 _

/-- The normalized pump ramp factor is bounded above by $1$. -/
theorem StormwaterParams.pumpRamp_le_one (P : StormwaterParams) (x_i : ℝ) :
    P.pumpRamp x_i ≤ 1 := by
  rw [P.pumpRamp_def]
  exact max_le zero_le_one (min_le_left 1 _)

/-- Below the threshold $x_i < z_{\mathrm{p}} - \epsilon$, `P.pumpRamp x_i = 0`. -/
theorem StormwaterParams.pumpRamp_of_lt (P : StormwaterParams) {x_i : ℝ}
    (hx : x_i < P.zP - P.ε) :
    P.pumpRamp x_i = 0 := by
  rw [pumpRamp_def]
  have h2ε : 0 < 2 * P.ε := by linarith [P.hε]
  have h_div : (x_i + P.ε - P.zP) / (2 * P.ε) ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (by linarith) (le_of_lt h2ε)
  rw [min_eq_right (h_div.trans zero_le_one), max_eq_left h_div]

/-- On the start-up interval $x_i \in [z_{\mathrm{p}} - \epsilon, z_{\mathrm{p}} + \epsilon]$,
`P.pumpRamp x_i = (x_i + P.ε - P.zP) / (2 * P.ε)`. -/
theorem StormwaterParams.pumpRamp_of_mem_Icc (P : StormwaterParams) {x_i : ℝ}
    (hx : x_i ∈ Set.Icc (P.zP - P.ε) (P.zP + P.ε)) :
    P.pumpRamp x_i = (x_i + P.ε - P.zP) / (2 * P.ε) := by
  rw [pumpRamp_def]
  have h2ε : 0 < 2 * P.ε := by linarith [P.hε]
  have h_nonneg : 0 ≤ (x_i + P.ε - P.zP) / (2 * P.ε) :=
    div_nonneg (by linarith [hx.1]) (le_of_lt h2ε)
  have h_le_one : (x_i + P.ε - P.zP) / (2 * P.ε) ≤ 1 := by
    rw [div_le_iff₀ h2ε]
    linarith [hx.2]
  rw [min_eq_right h_le_one, max_eq_right h_nonneg]

/-- Above the start-up interval $x_i > z_{\mathrm{p}} + \epsilon$, `P.pumpRamp x_i = 1`. -/
theorem StormwaterParams.pumpRamp_of_gt (P : StormwaterParams) {x_i : ℝ}
    (hx : P.zP + P.ε < x_i) :
    P.pumpRamp x_i = 1 := by
  rw [pumpRamp_def]
  have h2ε : 0 < 2 * P.ε := by linarith [P.hε]
  have h_ge_one : 1 ≤ (x_i + P.ε - P.zP) / (2 * P.ε) := by
    rw [le_div_iff₀ h2ε]
    linarith
  rw [min_eq_left h_ge_one, max_eq_right zero_le_one]

/-- When $u < 0$ (pumping from tank 1 to tank 2), `qPump` equals
$u \cdot \overline{q}_{\mathrm{p}} \cdot
\max\{0, \min\{1, (x_1 + \epsilon - z_{\mathrm{p}})/(2\epsilon)\}\}$. -/
theorem StormwaterParams.qPump_of_neg (P : StormwaterParams) (x : ℝ × ℝ) {u : ℝ}
    (hu : u < 0) :
    P.qPump x u =
      u * P.qBarP * max 0 (min 1 ((x.1 + P.ε - P.zP) / (2 * P.ε))) := by
  rw [← pumpRamp_def, qPump_def]
  have h_not_u_nonneg : ¬(0 ≤ u) := not_le.mpr hu
  have h_not_low2 : ¬P.pumpLow₂ x.2 u := fun h ↦ h_not_u_nonneg h.2
  by_cases h_lt : x.1 < P.zP - P.ε
  · have h_low1 : P.pumpLow₁ x.1 u := ⟨h_lt, hu⟩
    simp only [h_low1, true_or, ↓reduceIte, P.pumpRamp_of_lt h_lt, mul_zero]
  · have h_not_low1 : ¬P.pumpLow₁ x.1 u := fun h ↦ h_lt h.1
    simp only [h_not_low1, h_not_low2, or_self, ↓reduceIte]
    by_cases h_le : x.1 ≤ P.zP + P.ε
    · have h_mem : x.1 ∈ Set.Icc (P.zP - P.ε) (P.zP + P.ε) := ⟨not_lt.mp h_lt, h_le⟩
      simp only [h_mem, hu, and_self, ↓reduceIte, P.pumpRamp_of_mem_Icc h_mem, pumpStartup_def]
      ring
    · have h_not_mem1 : x.1 ∉ Set.Icc (P.zP - P.ε) (P.zP + P.ε) := fun h ↦ h_le h.2
      simp only [h_not_mem1, h_not_u_nonneg, false_and, and_false, ↓reduceIte,
        P.pumpRamp_of_gt (not_le.mp h_le), mul_one]

/-- When $u \ge 0$ (pumping from tank 2 to tank 1), `qPump` equals
$u \cdot \overline{q}_{\mathrm{p}} \cdot
\max\{0, \min\{1, (x_2 + \epsilon - z_{\mathrm{p}})/(2\epsilon)\}\}$. -/
theorem StormwaterParams.qPump_of_nonneg (P : StormwaterParams) (x : ℝ × ℝ) {u : ℝ}
    (hu : 0 ≤ u) :
    P.qPump x u =
      u * P.qBarP * max 0 (min 1 ((x.2 + P.ε - P.zP) / (2 * P.ε))) := by
  rw [← pumpRamp_def, qPump_def]
  have h_not_u_neg : ¬(u < 0) := not_lt.mpr hu
  have h_not_low1 : ¬P.pumpLow₁ x.1 u := fun h ↦ h_not_u_neg h.2
  by_cases h_lt : x.2 < P.zP - P.ε
  · have h_low2 : P.pumpLow₂ x.2 u := ⟨h_lt, hu⟩
    simp only [h_low2, or_true, ↓reduceIte, P.pumpRamp_of_lt h_lt, mul_zero]
  · have h_not_low2 : ¬P.pumpLow₂ x.2 u := fun h ↦ h_lt h.1
    simp only [h_not_low1, h_not_low2, or_self, h_not_u_neg, and_false, ↓reduceIte]
    by_cases h_le : x.2 ≤ P.zP + P.ε
    · have h_mem : x.2 ∈ Set.Icc (P.zP - P.ε) (P.zP + P.ε) := ⟨not_lt.mp h_lt, h_le⟩
      simp only [h_mem, hu, and_self, ↓reduceIte, P.pumpRamp_of_mem_Icc h_mem, pumpStartup_def]
      ring
    · have h_not_mem2 : x.2 ∉ Set.Icc (P.zP - P.ε) (P.zP + P.ε) := fun h ↦ h_le h.2
      simp only [h_not_mem2, false_and, ↓reduceIte,
        P.pumpRamp_of_gt (not_le.mp h_le), mul_one]

/-- Global closed-form clamp representation of the bidirectional pump flow rate
$q_{\mathrm{pump}}(x, u)$ across all $(x, u) \in \mathbb{R}^2 \times \mathbb{R}$
(Section IV-B, Eq. (19a), `main.tex` lines 499–509). -/
theorem StormwaterParams.qPump_eq_clamp (P : StormwaterParams) (x : ℝ × ℝ) (u : ℝ) :
    P.qPump x u =
      min u 0 * P.qBarP * max 0 (min 1 ((x.1 + P.ε - P.zP) / (2 * P.ε))) +
        max u 0 * P.qBarP * max 0 (min 1 ((x.2 + P.ε - P.zP) / (2 * P.ε))) := by
  rcases lt_or_ge u 0 with hu | hu
  · rw [P.qPump_of_neg x hu, min_eq_left (le_of_lt hu), max_eq_right (le_of_lt hu)]
    ring
  · rw [P.qPump_of_nonneg x hu, min_eq_right hu, max_eq_left hu]
    ring

/-- Joint continuity of the pump flow rate $(x, u) \mapsto q_{\mathrm{pump}}(x, u)$ on
$\mathbb{R}^2 \times \mathbb{R}$ (Section IV-B, `main.tex` line 497). -/
theorem StormwaterParams.continuous_qPump (P : StormwaterParams) :
    Continuous (fun p : (ℝ × ℝ) × ℝ ↦ P.qPump p.1 p.2) := by
  have h_eq : (fun p : (ℝ × ℝ) × ℝ ↦ P.qPump p.1 p.2) =
      fun p : (ℝ × ℝ) × ℝ ↦
        min p.2 0 * P.qBarP * P.pumpRamp p.1.1 +
          max p.2 0 * P.qBarP * P.pumpRamp p.1.2 := by
    ext p
    exact P.qPump_eq_clamp p.1 p.2
  rw [h_eq]
  have h1 : Continuous (fun p : (ℝ × ℝ) × ℝ ↦ P.pumpRamp p.1.1) :=
    P.continuous_pumpRamp.comp (continuous_fst.comp continuous_fst)
  have h2 : Continuous (fun p : (ℝ × ℝ) × ℝ ↦ P.pumpRamp p.1.2) :=
    P.continuous_pumpRamp.comp (continuous_snd.comp continuous_fst)
  exact (((continuous_snd.min continuous_const).mul continuous_const).mul h1).add
    (((continuous_snd.max continuous_const).mul continuous_const).mul h2)

/-- Magnitude bound $|q_{\mathrm{pump}}(x, u)| \le |u| \cdot \overline{q}_{\mathrm{p}}$ for all
$x \in \mathbb{R}^2$ and $u \in \mathbb{R}$. -/
theorem StormwaterParams.abs_qPump_le (P : StormwaterParams) (x : ℝ × ℝ) (u : ℝ) :
    |P.qPump x u| ≤ |u| * P.qBarP := by
  rcases lt_or_ge u 0 with hu | hu
  · rw [P.qPump_of_neg x hu, ← pumpRamp_def, abs_mul, abs_mul,
      abs_of_nonneg P.hqBarP, abs_of_nonneg (P.pumpRamp_nonneg x.1)]
    exact mul_le_of_le_one_right (mul_nonneg (abs_nonneg u) P.hqBarP) (P.pumpRamp_le_one x.1)
  · rw [P.qPump_of_nonneg x hu, ← pumpRamp_def, abs_mul, abs_mul,
      abs_of_nonneg P.hqBarP, abs_of_nonneg (P.pumpRamp_nonneg x.2)]
    exact mul_le_of_le_one_right (mul_nonneg (abs_nonneg u) P.hqBarP) (P.pumpRamp_le_one x.2)

/-! ### Tank Flow Rates, Clipped Euler Dynamics, and CSO Volume Cost -/

/-- Net rate of change of water level in tank 1:
$F_1(x, u, w) := (w - q_{\mathrm{cso}, 1}(x_1) + q_{\mathrm{pump}}(x, u)) / a_1$
(Section IV-B, Eq. (17a), `main.tex` line 479). -/
noncomputable def StormwaterParams.stormwaterFlow₁ (P : StormwaterParams)
    (x : ℝ × ℝ) (u w : ℝ) : ℝ :=
  (w - P.qCSO₁ x.1 + P.qPump x u) / P.a₁

theorem StormwaterParams.stormwaterFlow₁_def (P : StormwaterParams)
    (x : ℝ × ℝ) (u w : ℝ) :
    P.stormwaterFlow₁ x u w = (w - P.qCSO₁ x.1 + P.qPump x u) / P.a₁ := by rfl

/-- Net rate of change of water level in tank 2:
$F_2(x, u, w) := (w - q_{\mathrm{cso}, 2}(x_2) - q_{\mathrm{pump}}(x, u) -
q_{\mathrm{storm}}(x_2)) / a_2$
(Section IV-B, Eq. (17b), `main.tex` line 480). -/
noncomputable def StormwaterParams.stormwaterFlow₂ (P : StormwaterParams)
    (x : ℝ × ℝ) (u w : ℝ) : ℝ :=
  (w - P.qCSO₂ x.2 - P.qPump x u - P.qStorm x.2) / P.a₂

theorem StormwaterParams.stormwaterFlow₂_def (P : StormwaterParams)
    (x : ℝ × ℝ) (u w : ℝ) :
    P.stormwaterFlow₂ x u w = (w - P.qCSO₂ x.2 - P.qPump x u - P.qStorm x.2) / P.a₂ := by rfl

/-- Joint continuity of `stormwaterFlow₁`. -/
theorem StormwaterParams.continuous_stormwaterFlow₁ (P : StormwaterParams) :
    Continuous (fun p : (ℝ × ℝ) × ℝ × ℝ ↦ P.stormwaterFlow₁ p.1 p.2.1 p.2.2) := by
  have h_cso : Continuous (fun p : (ℝ × ℝ) × ℝ × ℝ ↦ P.qCSO₁ p.1.1) :=
    P.continuous_qCSO₁.comp (continuous_fst.comp continuous_fst)
  have h_pump : Continuous (fun p : (ℝ × ℝ) × ℝ × ℝ ↦ P.qPump p.1 p.2.1) :=
    P.continuous_qPump.comp (continuous_fst.prodMk (continuous_fst.comp continuous_snd))
  have h_w : Continuous (fun p : (ℝ × ℝ) × ℝ × ℝ ↦ p.2.2) :=
    continuous_snd.comp continuous_snd
  exact ((h_w.sub h_cso).add h_pump).div_const P.a₁

/-- Joint continuity of `stormwaterFlow₂`. -/
theorem StormwaterParams.continuous_stormwaterFlow₂ (P : StormwaterParams) :
    Continuous (fun p : (ℝ × ℝ) × ℝ × ℝ ↦ P.stormwaterFlow₂ p.1 p.2.1 p.2.2) := by
  have h_cso : Continuous (fun p : (ℝ × ℝ) × ℝ × ℝ ↦ P.qCSO₂ p.1.2) :=
    P.continuous_qCSO₂.comp (continuous_snd.comp continuous_fst)
  have h_pump : Continuous (fun p : (ℝ × ℝ) × ℝ × ℝ ↦ P.qPump p.1 p.2.1) :=
    P.continuous_qPump.comp (continuous_fst.prodMk (continuous_fst.comp continuous_snd))
  have h_storm : Continuous (fun p : (ℝ × ℝ) × ℝ × ℝ ↦ P.qStorm p.1.2) :=
    P.continuous_qStorm.comp (continuous_snd.comp continuous_fst)
  have h_w : Continuous (fun p : (ℝ × ℝ) × ℝ × ℝ ↦ p.2.2) :=
    continuous_snd.comp continuous_snd
  exact (((h_w.sub h_cso).sub h_pump).sub h_storm).div_const P.a₂

/-- Two-tank stormwater Euler transition dynamics clipped to the physical tank capacity box
$[0, \overline{k}_1] \times [0, \overline{k}_2]$
(Section IV-B, `main.tex` lines 475–476). -/
noncomputable def StormwaterParams.stormwaterDynamics (P : StormwaterParams)
    (x : ℝ × ℝ) (u w : ℝ) : ℝ × ℝ :=
  (min P.kBar₁ (max 0 (x.1 + P.stormwaterFlow₁ x u w * P.Δτ)),
   min P.kBar₂ (max 0 (x.2 + P.stormwaterFlow₂ x u w * P.Δτ)))

theorem StormwaterParams.stormwaterDynamics_def (P : StormwaterParams)
    (x : ℝ × ℝ) (u w : ℝ) :
    P.stormwaterDynamics x u w =
      (min P.kBar₁ (max 0 (x.1 + P.stormwaterFlow₁ x u w * P.Δτ)),
       min P.kBar₂ (max 0 (x.2 + P.stormwaterFlow₂ x u w * P.Δτ))) := by rfl

/-- Two-tank stormwater Euler transition dynamics with upper-capacity clipping
$x_{t+1, i} = \min\{\overline{k}_i, x_{t, i} + F_i(x_t, u_t, w_t) \Delta\tau\}$
(Section IV-B, `main.tex` lines 475–476). -/
noncomputable def StormwaterParams.stormwaterDynamicsUpperClip (P : StormwaterParams)
    (x : ℝ × ℝ) (u w : ℝ) : ℝ × ℝ :=
  (min P.kBar₁ (x.1 + P.stormwaterFlow₁ x u w * P.Δτ),
   min P.kBar₂ (x.2 + P.stormwaterFlow₂ x u w * P.Δτ))

theorem StormwaterParams.stormwaterDynamicsUpperClip_def (P : StormwaterParams)
    (x : ℝ × ℝ) (u w : ℝ) :
    P.stormwaterDynamicsUpperClip x u w =
      (min P.kBar₁ (x.1 + P.stormwaterFlow₁ x u w * P.Δτ),
       min P.kBar₂ (x.2 + P.stormwaterFlow₂ x u w * P.Δτ)) := by rfl

/-- When the Euler step remains non-negative in both tanks, `stormwaterDynamics` and
`stormwaterDynamicsUpperClip` coincide. -/
theorem StormwaterParams.stormwaterDynamics_eq_upperClip_of_nonneg (P : StormwaterParams)
    (x : ℝ × ℝ) (u w : ℝ)
    (h₁ : 0 ≤ x.1 + P.stormwaterFlow₁ x u w * P.Δτ)
    (h₂ : 0 ≤ x.2 + P.stormwaterFlow₂ x u w * P.Δτ) :
    P.stormwaterDynamics x u w = P.stormwaterDynamicsUpperClip x u w := by
  rw [P.stormwaterDynamics_def, P.stormwaterDynamicsUpperClip_def, max_eq_right h₁,
    max_eq_right h₂]

/-- Joint continuity of `stormwaterDynamics`. -/
theorem StormwaterParams.continuous_stormwaterDynamics (P : StormwaterParams) :
    Continuous (fun p : (ℝ × ℝ) × ℝ × ℝ ↦ P.stormwaterDynamics p.1 p.2.1 p.2.2) := by
  have h_x1 : Continuous (fun p : (ℝ × ℝ) × ℝ × ℝ ↦ p.1.1) :=
    continuous_fst.comp continuous_fst
  have h_x2 : Continuous (fun p : (ℝ × ℝ) × ℝ × ℝ ↦ p.1.2) :=
    continuous_snd.comp continuous_fst
  have h1 : Continuous (fun p : (ℝ × ℝ) × ℝ × ℝ ↦
      max 0 (p.1.1 + P.stormwaterFlow₁ p.1 p.2.1 p.2.2 * P.Δτ)) :=
    continuous_const.max (h_x1.add (P.continuous_stormwaterFlow₁.mul continuous_const))
  have h2 : Continuous (fun p : (ℝ × ℝ) × ℝ × ℝ ↦
      max 0 (p.1.2 + P.stormwaterFlow₂ p.1 p.2.1 p.2.2 * P.Δτ)) :=
    continuous_const.max (h_x2.add (P.continuous_stormwaterFlow₂.mul continuous_const))
  exact (continuous_const.min h1).prodMk (continuous_const.min h2)

/-- Joint Borel measurability of `stormwaterDynamics`. -/
theorem StormwaterParams.measurable_stormwaterDynamics (P : StormwaterParams) :
    Measurable (fun p : (ℝ × ℝ) × ℝ × ℝ ↦ P.stormwaterDynamics p.1 p.2.1 p.2.2) :=
  P.continuous_stormwaterDynamics.measurable

/-- Joint continuity of `stormwaterDynamicsUpperClip`. -/
theorem StormwaterParams.continuous_stormwaterDynamicsUpperClip (P : StormwaterParams) :
    Continuous (fun p : (ℝ × ℝ) × ℝ × ℝ ↦ P.stormwaterDynamicsUpperClip p.1 p.2.1 p.2.2) := by
  have h_x1 : Continuous (fun p : (ℝ × ℝ) × ℝ × ℝ ↦ p.1.1) :=
    continuous_fst.comp continuous_fst
  have h_x2 : Continuous (fun p : (ℝ × ℝ) × ℝ × ℝ ↦ p.1.2) :=
    continuous_snd.comp continuous_fst
  have h1 : Continuous (fun p : (ℝ × ℝ) × ℝ × ℝ ↦
      p.1.1 + P.stormwaterFlow₁ p.1 p.2.1 p.2.2 * P.Δτ) :=
    h_x1.add (P.continuous_stormwaterFlow₁.mul continuous_const)
  have h2 : Continuous (fun p : (ℝ × ℝ) × ℝ × ℝ ↦
      p.1.2 + P.stormwaterFlow₂ p.1 p.2.1 p.2.2 * P.Δτ) :=
    h_x2.add (P.continuous_stormwaterFlow₂.mul continuous_const)
  exact (continuous_const.min h1).prodMk (continuous_const.min h2)

/-- Joint Borel measurability of `stormwaterDynamicsUpperClip`. -/
theorem StormwaterParams.measurable_stormwaterDynamicsUpperClip (P : StormwaterParams) :
    Measurable (fun p : (ℝ × ℝ) × ℝ × ℝ ↦ P.stormwaterDynamicsUpperClip p.1 p.2.1 p.2.2) :=
  P.continuous_stormwaterDynamicsUpperClip.measurable

/-- Whenever $0 \le \overline{k}_1$ and $0 \le \overline{k}_2$, `stormwaterDynamics` maps into the
compact tank capacity box $[0, \overline{k}_1] \times [0, \overline{k}_2]$. -/
theorem StormwaterParams.stormwaterDynamics_mem_box (P : StormwaterParams)
    (hk₁ : 0 ≤ P.kBar₁) (hk₂ : 0 ≤ P.kBar₂) (x : ℝ × ℝ) (u w : ℝ) :
    (P.stormwaterDynamics x u w).1 ∈ Set.Icc 0 P.kBar₁ ∧
      (P.stormwaterDynamics x u w).2 ∈ Set.Icc 0 P.kBar₂ := by
  simp only [stormwaterDynamics_def, Set.mem_Icc]
  refine ⟨⟨le_min hk₁ (le_max_left 0 _), min_le_left P.kBar₁ _⟩,
    ⟨le_min hk₂ (le_max_left 0 _), min_le_left P.kBar₂ _⟩⟩

/-- Total combined sewer discharge rate
$q_{\mathrm{cso}}(x) := q_{\mathrm{cso}, 1}(x_1) + q_{\mathrm{cso}, 2}(x_2)$ ($\text{cfs}$)
(Section IV-B, `main.tex` line 561). -/
noncomputable def StormwaterParams.qCSOTotal (P : StormwaterParams) (x : ℝ × ℝ) : ℝ :=
  P.qCSO₁ x.1 + P.qCSO₂ x.2

theorem StormwaterParams.qCSOTotal_def (P : StormwaterParams) (x : ℝ × ℝ) :
    P.qCSOTotal x = P.qCSO₁ x.1 + P.qCSO₂ x.2 := by rfl

/-- Continuity of total combined sewer discharge rate $q_{\mathrm{cso}}$. -/
theorem StormwaterParams.continuous_qCSOTotal (P : StormwaterParams) :
    Continuous P.qCSOTotal :=
  (P.continuous_qCSO₁.comp continuous_fst).add (P.continuous_qCSO₂.comp continuous_snd)

/-- Non-negativity of total combined sewer discharge rate $q_{\mathrm{cso}}(x) \ge 0$. -/
theorem StormwaterParams.qCSOTotal_nonneg (P : StormwaterParams) (x : ℝ × ℝ) :
    0 ≤ P.qCSOTotal x :=
  add_nonneg (P.qCSO₁_nonneg x.1) (P.qCSO₂_nonneg x.2)

/-- Stage and terminal combined sewer overflow volume cost
$c(x, u) = c_N(x) := q_{\mathrm{cso}}(x) \cdot \Delta\tau \cdot 0.01$
in hundreds of cubic feet (Section IV-B, Eq. (20), `main.tex` line 557). -/
noncomputable def StormwaterParams.stormwaterCost (P : StormwaterParams) (x : ℝ × ℝ) : ℝ :=
  P.qCSOTotal x * P.Δτ * (1 / 100)

theorem StormwaterParams.stormwaterCost_def (P : StormwaterParams) (x : ℝ × ℝ) :
    P.stormwaterCost x = P.qCSOTotal x * P.Δτ * (1 / 100) := by rfl

/-- Continuity of the stormwater CSO volume cost $x \mapsto c(x)$. -/
theorem StormwaterParams.continuous_stormwaterCost (P : StormwaterParams) :
    Continuous P.stormwaterCost :=
  (P.continuous_qCSOTotal.mul continuous_const).mul continuous_const

/-- Borel measurability of the stormwater CSO volume cost $x \mapsto c(x)$. -/
theorem StormwaterParams.measurable_stormwaterCost (P : StormwaterParams) :
    Measurable P.stormwaterCost :=
  P.continuous_stormwaterCost.measurable

/-- The stormwater CSO volume cost is non-negative everywhere on $\mathbb{R}^2$
($\underline{d} = 0$, Section V-B, `main.tex` line 657). -/
theorem StormwaterParams.stormwaterCost_nonneg (P : StormwaterParams) (x : ℝ × ℝ) :
    0 ≤ P.stormwaterCost x :=
  mul_nonneg (mul_nonneg (P.qCSOTotal_nonneg x) (le_of_lt P.hΔτ)) (by norm_num)

/-- Soft safety constraint set $K := \{x \in \mathbb{R}^2 : x_1 \le z_{\mathrm{cs}, 1} \land
x_2 \le z_{\mathrm{cs}, 2}\}$ of water levels that do not cause combined sewer discharge
(Section IV, line 426; Section VI, Fig. 12, `main.tex` line 703). -/
def StormwaterParams.stormwaterConstraintSet (P : StormwaterParams) : Set (ℝ × ℝ) :=
  {x : ℝ × ℝ | x.1 ≤ P.zCS₁ ∧ x.2 ≤ P.zCS₂}

theorem StormwaterParams.mem_stormwaterConstraintSet_iff (P : StormwaterParams) (x : ℝ × ℝ) :
    x ∈ P.stormwaterConstraintSet ↔ x.1 ≤ P.zCS₁ ∧ x.2 ≤ P.zCS₂ := by rfl

/-- The stormwater CSO cost vanishes if and only if both tank water levels are at or below their
combined sewer outlet elevations $x_1 \le z_{\mathrm{cs}, 1}$ and $x_2 \le z_{\mathrm{cs}, 2}$
(Section VI, Figure 12 caption, `main.tex` line 703). -/
theorem StormwaterParams.stormwaterCost_eq_zero_iff (P : StormwaterParams) (x : ℝ × ℝ) :
    P.stormwaterCost x = 0 ↔ x.1 ≤ P.zCS₁ ∧ x.2 ≤ P.zCS₂ := by
  rw [stormwaterCost_def, qCSOTotal_def]
  have hΔτ_ne : P.Δτ ≠ 0 := ne_of_gt P.hΔτ
  have h100_ne : (1 / 100 : ℝ) ≠ 0 := by norm_num
  rw [mul_eq_zero, mul_eq_zero]
  simp only [hΔτ_ne, h100_ne, or_false]
  rw [add_eq_zero_iff_of_nonneg (P.qCSO₁_nonneg x.1) (P.qCSO₂_nonneg x.2),
    P.qCSO₁_eq_zero_iff, P.qCSO₂_eq_zero_iff]

/-- Maximum possible one-step CSO volume cost
$\bar{d} := (\overline{q}_{\mathrm{cs}, 1} \mathrm{N}_{\mathrm{cs}, 1} +
\overline{q}_{\mathrm{cs}, 2} \mathrm{N}_{\mathrm{cs}, 2}) \cdot \Delta\tau \cdot 0.01$
on the tank capacity box $x_1 \le \overline{k}_1, x_2 \le \overline{k}_2$. -/
noncomputable def StormwaterParams.maxStormwaterCost (P : StormwaterParams) : ℝ :=
  (P.qBarCS₁ * (P.nCS₁ : ℝ) + P.qBarCS₂ * (P.nCS₂ : ℝ)) * P.Δτ * (1 / 100)

theorem StormwaterParams.maxStormwaterCost_def (P : StormwaterParams) :
    P.maxStormwaterCost =
      (P.qBarCS₁ * (P.nCS₁ : ℝ) + P.qBarCS₂ * (P.nCS₂ : ℝ)) * P.Δτ * (1 / 100) := by rfl

/-- Whenever $x_1 \le \overline{k}_1$ and $x_2 \le \overline{k}_2$, the stormwater CSO cost is
bounded above by `P.maxStormwaterCost`. -/
theorem StormwaterParams.stormwaterCost_le_max (P : StormwaterParams) {x : ℝ × ℝ}
    (hx₁ : x.1 ≤ P.kBar₁) (hx₂ : x.2 ≤ P.kBar₂) :
    P.stormwaterCost x ≤
      (P.qBarCS₁ * (P.nCS₁ : ℝ) + P.qBarCS₂ * (P.nCS₂ : ℝ)) * P.Δτ * (1 / 100) := by
  rw [stormwaterCost_def, qCSOTotal_def]
  have h_sum : P.qCSO₁ x.1 + P.qCSO₂ x.2 ≤
      P.qBarCS₁ * (P.nCS₁ : ℝ) + P.qBarCS₂ * (P.nCS₂ : ℝ) :=
    add_le_add (P.qCSO₁_le_max hx₁) (P.qCSO₂_le_max hx₂)
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right h_sum (le_of_lt P.hΔτ)) (by norm_num)

export StormwaterParams (qBarCS₁ qBarCS₂ qBarStorm qLin₁ qLin₂ qCSO₁ qCSO₂ qStorm
  pumpLow₁ pumpLow₂ pumpStartup qPump pumpRamp qPump_of_neg qPump_of_nonneg qPump_eq_clamp
  continuous_qPump abs_qPump_le stormwaterFlow₁ stormwaterFlow₂ stormwaterDynamics
  stormwaterDynamicsUpperClip continuous_stormwaterDynamics measurable_stormwaterDynamics
  continuous_stormwaterDynamicsUpperClip measurable_stormwaterDynamicsUpperClip
  qCSOTotal stormwaterCost continuous_stormwaterCost measurable_stormwaterCost
  stormwaterCost_nonneg stormwaterConstraintSet stormwaterCost_eq_zero_iff
  maxStormwaterCost stormwaterCost_le_max)

/-! ### Concrete `ControlSystemModel` Instantiation for the Stormwater System -/

/-- Stormwater CSO volume cost evaluated at tank water levels clamped above by capacity
$(\min\{\overline{k}_1, x_1\}, \min\{\overline{k}_2, x_2\})$. -/
noncomputable def StormwaterParams.stormwaterClampedCost (P : StormwaterParams)
    (x : ℝ × ℝ) : ℝ :=
  P.stormwaterCost (min P.kBar₁ x.1, min P.kBar₂ x.2)

theorem StormwaterParams.stormwaterClampedCost_def (P : StormwaterParams) (x : ℝ × ℝ) :
    P.stormwaterClampedCost x = P.stormwaterCost (min P.kBar₁ x.1, min P.kBar₂ x.2) := by rfl

/-- On $x_1 \le \overline{k}_1$ and $x_2 \le \overline{k}_2$, `stormwaterClampedCost` coincides
with `stormwaterCost`. -/
theorem StormwaterParams.stormwaterClampedCost_eq_of_le (P : StormwaterParams) {x : ℝ × ℝ}
    (hx₁ : x.1 ≤ P.kBar₁) (hx₂ : x.2 ≤ P.kBar₂) :
    P.stormwaterClampedCost x = P.stormwaterCost x := by
  rw [P.stormwaterClampedCost_def, min_eq_right hx₁, min_eq_right hx₂]

/-- Continuity of `stormwaterClampedCost`. -/
theorem StormwaterParams.continuous_stormwaterClampedCost (P : StormwaterParams) :
    Continuous P.stormwaterClampedCost :=
  P.continuous_stormwaterCost.comp
    ((continuous_const.min continuous_fst).prodMk (continuous_const.min continuous_snd))

/-- Borel measurability of `stormwaterClampedCost`. -/
theorem StormwaterParams.measurable_stormwaterClampedCost (P : StormwaterParams) :
    Measurable P.stormwaterClampedCost :=
  P.continuous_stormwaterClampedCost.measurable

/-- Non-negativity of `stormwaterClampedCost`. -/
theorem StormwaterParams.stormwaterClampedCost_nonneg (P : StormwaterParams) (x : ℝ × ℝ) :
    0 ≤ P.stormwaterClampedCost x :=
  P.stormwaterCost_nonneg _

/-- Global upper bound `P.stormwaterClampedCost x ≤ P.maxStormwaterCost` for all
$x \in \mathbb{R}^2$. -/
theorem StormwaterParams.stormwaterClampedCost_le_max (P : StormwaterParams) (x : ℝ × ℝ) :
    P.stormwaterClampedCost x ≤ P.maxStormwaterCost :=
  P.stormwaterCost_le_max (min_le_left P.kBar₁ x.1) (min_le_left P.kBar₂ x.2)

/-- Concrete `ControlSystemModel` instantiation for the two-tank stormwater system with i.i.d.
surface runoff disturbance distribution $\mu_W$
(Section IV-B, Table III, `main.tex` lines 471–562). -/
noncomputable def stormwaterControlModel (P : StormwaterParams)
    (μ_W : Measure ℝ) [IsProbabilityMeasure μ_W] : ControlSystemModel (ℝ × ℝ) ℝ ℝ where
  horizon := P.N
  dynamics := P.stormwaterDynamics
  measurable_dynamics := P.measurable_stormwaterDynamics
  disturbanceKernel := Kernel.const ((ℝ × ℝ) × ℝ) μ_W
  isMarkovKernel := inferInstance
  stageCost := fun x _u ↦ P.stormwaterClampedCost x
  measurable_stageCost := P.measurable_stormwaterClampedCost.comp measurable_fst
  terminalCost := P.stormwaterClampedCost
  measurable_terminalCost := P.measurable_stormwaterClampedCost
  costLowerBound := 0
  le_stageCost := fun x _u ↦ P.stormwaterClampedCost_nonneg x
  le_terminalCost := P.stormwaterClampedCost_nonneg

/-- `stormwaterControlModel` satisfies `ControlSystemModel.HasUpperCostBound` with upper cost bound
$\bar{d} = (\overline{q}_{\mathrm{cs}, 1} \mathrm{N}_{\mathrm{cs}, 1} +
\overline{q}_{\mathrm{cs}, 2} \mathrm{N}_{\mathrm{cs}, 2}) \cdot \Delta\tau \cdot 0.01$. -/
theorem stormwaterControlModel_hasUpperCostBound (P : StormwaterParams)
    (μ_W : Measure ℝ) [IsProbabilityMeasure μ_W] :
    (stormwaterControlModel P μ_W).HasUpperCostBound P.maxStormwaterCost :=
  (ControlSystemModel.hasUpperCostBound_iff _ _).mpr
    ⟨fun x _u ↦ P.stormwaterClampedCost_le_max x, fun x ↦ P.stormwaterClampedCost_le_max x⟩

end Papers.arxiv_2108_01771

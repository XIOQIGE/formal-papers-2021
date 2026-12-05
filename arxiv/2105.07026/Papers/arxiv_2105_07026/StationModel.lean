module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amin Asadi, Sarah Nurre Pinkley, "A
   Monotone Approximate Dynamic Programming Approach for the Stochastic Scheduling, Allocation,
   and Inventory Replenishment Problem: Applications to Drone and Electric Vehicle Battery Swap
   Stations", arXiv:2105.07026, https://arxiv.org/abs/2105.07026, DOI:
   https://doi.org/10.1287/trsc.2021.1108. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Probability.Decision.FiniteHorizonMDP.Basic
public import Mathlib.Algebra.Order.Round

import Mathlib.Tactic.Positivity

/-!
# SAIRP Battery Swap Station State Space, Action Sets, and Transitions

State-action specification and deterministic/grid transition dynamics for Section 3
(`\label{ProblemStatement}`, Equations `(1)`–`(5)`) of Asadi and Nurre Pinkley
(`arXiv:2105.07026v1`): recharging/discharging action decomposition, the `BatterySwapStation`
parameter record, capacity grid `capVal`, state-dependent feasible action sets `feasActions`,
inventory transition `nextCharge`, and discretized capacity transition `nextCap` (`rawNextCap`,
`roundGridIndex`, `roundedGridVal`).

## Main declarations

- `Papers.arxiv_2105_07026.posAction`, `Papers.arxiv_2105_07026.negAction`: recharging and
  discharging action decomposition.
- `Papers.arxiv_2105_07026.BatterySwapStation`: concrete parameter specification for a
  finite-horizon SAIRP battery swap station ($M, \Phi, H, \theta, \varepsilon, \delta^C, \beta,
  K_t, J_t, L_t, D_t$).
- `Papers.arxiv_2105_07026.BatterySwapStation.capVal`,
  `Papers.arxiv_2105_07026.BatterySwapStation.feasReplSet`,
  `Papers.arxiv_2105_07026.BatterySwapStation.feasChargeSet`,
  `Papers.arxiv_2105_07026.BatterySwapStation.feasActions`: capacity state grid
  $S^2 = \{0, \theta, \theta + \varepsilon, \dots, 1\}$ and state-dependent feasible action sets
  $A_{s_t}$.
- `Papers.arxiv_2105_07026.BatterySwapStation.nextCharge`,
  `Papers.arxiv_2105_07026.BatterySwapStation.rawNextCap`,
  `Papers.arxiv_2105_07026.BatterySwapStation.roundGridIndex`,
  `Papers.arxiv_2105_07026.BatterySwapStation.roundedGridVal`,
  `Papers.arxiv_2105_07026.BatterySwapStation.nextCap`: inventory and discretized capacity
  state transitions.

## Source correspondence

- `TS_Manuscript.tex` Section 3 (`\label{ProblemStatement}`, lines 223–340): action decomposition
  (Equations `(1)`–`(2)`), state space $S = S^1 \times S^2$, action sets $A_{s_t}$, and state
  transitions (Equations `(3)`–`(5)`).
-/

@[expose] public section

noncomputable section

open scoped BigOperators ENNReal NNReal

namespace Papers.arxiv_2105_07026

/-! ### Recharging and Discharging Decomposition (Equations 1–2) -/

/-- Recharging action component $a_t^{1+} = \max(a_t^1, 0)$. -/
def posAction (a1 : ℤ) : ℕ :=
  if 0 ≤ a1 then a1.toNat else 0

/-- Definitional unfolding of `posAction`. -/
lemma posAction_def (a1 : ℤ) :
    posAction a1 = if 0 ≤ a1 then a1.toNat else 0 := (rfl)

/-- Discharging action component $a_t^{1-} = |a_t^1|$ if $a_t^1 < 0$ else $0$. -/
def negAction (a1 : ℤ) : ℕ :=
  if a1 < 0 then (-a1).toNat else 0

/-- Definitional unfolding of `negAction`. -/
lemma negAction_def (a1 : ℤ) :
    negAction a1 = if a1 < 0 then (-a1).toNat else 0 := (rfl)

@[simp, grind =]
lemma posAction_zero : posAction 0 = 0 := by simp [posAction]

@[simp, grind =]
lemma negAction_zero : negAction 0 = 0 := by simp [negAction]

lemma posAction_of_nonneg {a1 : ℤ} (h : 0 ≤ a1) : posAction a1 = a1.toNat := by
  simp [posAction, h]

lemma posAction_of_neg {a1 : ℤ} (h : a1 < 0) : posAction a1 = 0 := by
  simp [posAction, not_le.mpr h]

lemma negAction_of_neg {a1 : ℤ} (h : a1 < 0) : negAction a1 = (-a1).toNat := by
  simp [negAction, h]

lemma negAction_of_nonneg {a1 : ℤ} (h : 0 ≤ a1) : negAction a1 = 0 := by
  simp [negAction, not_lt.mpr h]

/-- Fundamental identity $(a_t^{1+} : \mathbb{Z}) - (a_t^{1-} : \mathbb{Z}) = a_t^1$. -/
@[simp, grind =]
lemma posAction_sub_negAction (a1 : ℤ) :
    (posAction a1 : ℤ) - (negAction a1 : ℤ) = a1 := by
  rw [posAction_def, negAction_def]
  split_ifs with h1 h2
  · omega
  · omega
  · omega
  · omega

/-- Recharging and discharging cannot simultaneously be nonzero (`a^{1+} * a^{1-} = 0`). -/
@[simp, grind =]
lemma posAction_mul_negAction (a1 : ℤ) : posAction a1 * negAction a1 = 0 := by
  rw [posAction_def, negAction_def]
  split_ifs <;> omega

lemma posAction_le_natAbs (a1 : ℤ) : posAction a1 ≤ a1.natAbs := by
  rw [posAction_def]
  split_ifs <;> omega

lemma negAction_le_natAbs (a1 : ℤ) : negAction a1 ≤ a1.natAbs := by
  rw [negAction_def]
  split_ifs <;> omega

/-! ### SAIRP Battery Swap Station Structure -/

/-- Mathematical specification of a finite-horizon Stochastic Scheduling, Allocation, and Inventory
Replenishment Problem (SAIRP) instance at a battery swap station. -/
@[ext]
structure BatterySwapStation where
  /-- Total number of batteries $M \ge 1$ at the station. -/
  batteries : ℕ
  /-- Positivity of the station battery count $M > 0$. -/
  batteries_pos : 0 < batteries
  /-- Number of bidirectional plug-ins $\Phi$ at the station. -/
  plugins : ℕ
  /-- Number of 0-based decision epochs $H \ge 1$ ($t \in \{0, \dots, H - 1\}$, with terminal
  epoch $H$; corresponds to $N - 1$ decision stages in 1-based $\{1, \dots, N - 1\}$). -/
  horizon : ℕ
  /-- Positivity of the decision-epoch count $H > 0$. -/
  horizon_pos : 0 < horizon
  /-- Minimum acceptable operational average battery capacity $\theta \in (0, 1)$. -/
  threshold : ℝ
  /-- Strict positivity $\theta > 0$. -/
  threshold_pos : 0 < threshold
  /-- Strict upper bound $\theta < 1$. -/
  threshold_lt_one : threshold < 1
  /-- Number of positive capacity discretization increments $L \ge 1$ between $\theta$ and $1$. -/
  gridSteps : ℕ
  /-- Positivity of the capacity grid count $L > 0$. -/
  gridSteps_pos : 0 < gridSteps
  /-- Discretized average capacity step size $\varepsilon > 0$. -/
  eps : ℝ
  /-- Positivity of $\varepsilon$. -/
  eps_pos : 0 < eps
  /-- Exact endpoint relation $\theta + L \varepsilon = 1$ for $S^2 = \{0, \theta, \dots, 1\}$. -/
  grid_end : threshold + (gridSteps : ℝ) * eps = 1
  /-- Cycle degradation factor $\delta^C \in [0, 1]$. -/
  degradation : ℝ
  /-- Nonnegativity $\delta^C \ge 0$. -/
  degradation_nonneg : 0 ≤ degradation
  /-- Physical bound $\delta^C \le 1$. -/
  degradation_le_one : degradation ≤ 1
  /-- Base swap revenue parameter $\beta \ge 0$. -/
  beta : ℝ
  /-- Nonnegativity $\beta \ge 0$. -/
  beta_nonneg : 0 ≤ beta
  /-- Recharging cost per battery $K_t \ge 0$ at epoch $t$. -/
  chargeCost : ℕ → ℝ
  /-- Nonnegativity $K_t \ge 0$. -/
  chargeCost_nonneg : ∀ t, 0 ≤ chargeCost t
  /-- Discharging revenue per battery $J_t \ge 0$ at epoch $t$. -/
  dischargeRev : ℕ → ℝ
  /-- Nonnegativity $J_t \ge 0$. -/
  dischargeRev_nonneg : ∀ t, 0 ≤ dischargeRev t
  /-- Profitability condition $\beta \ge \max_t J_t$ (`TS_Manuscript.tex:374`). -/
  dischargeRev_le_beta : ∀ t, dischargeRev t ≤ beta
  /-- Battery replacement cost $L_t \ge 0$ at epoch $t$. -/
  replaceCost : ℕ → ℝ
  /-- Nonnegativity $L_t \ge 0$. -/
  replaceCost_nonneg : ∀ t, 0 ≤ replaceCost t
  /-- Stochastic swap demand distribution $D_t$ on $\mathbb{N}$ at epoch $t$. -/
  demand : ℕ → PMF ℕ

namespace BatterySwapStation

variable (st : BatterySwapStation)

/-! ### Capacity Grid $S^2 = \{0, \theta, \theta + \varepsilon, \dots, 1\}$ and State Space -/

/-- Real-valued average capacity corresponding to grid index `j : Fin (st.gridSteps + 2)`, where
`0` is the absorbing capacity $0$ and `k + 1` represents $\theta + k\varepsilon$. -/
def capVal (j : Fin (st.gridSteps + 2)) : ℝ :=
  if j.1 = 0 then 0 else st.threshold + ((j.1 - 1 : ℕ) : ℝ) * st.eps

lemma capVal_def (j : Fin (st.gridSteps + 2)) :
    st.capVal j = if j.1 = 0 then 0 else st.threshold + ((j.1 - 1 : ℕ) : ℝ) * st.eps := (rfl)

@[simp, grind =]
lemma capVal_zero : st.capVal 0 = 0 := by
  simp [capVal]

lemma capVal_succ (k : ℕ) (hk : k + 1 < st.gridSteps + 2) :
    st.capVal ⟨k + 1, hk⟩ = st.threshold + (k : ℝ) * st.eps := by
  simp [capVal]

/-- Top grid index represents full capacity $1$. -/
@[simp, grind =]
lemma capVal_top :
    st.capVal ⟨st.gridSteps + 1, Nat.lt_succ_self _⟩ = 1 := by
  rw [capVal_succ]
  exact st.grid_end

/-- `capVal` is strictly increasing on the discretized capacity grid `Fin (st.gridSteps + 2)`. -/
lemma capVal_strictMono : StrictMono st.capVal := by
  intro i j hij
  rcases i with ⟨i, hi⟩
  rcases j with ⟨j, hj⟩
  have hlt : i < j := hij
  rcases Nat.eq_zero_or_pos i with rfl | hi_pos
  · have hj0 : j ≠ 0 := by omega
    simp only [capVal_def, ↓reduceIte, hj0]
    have hnn : 0 ≤ ((j - 1 : ℕ) : ℝ) * st.eps :=
      mul_nonneg (Nat.cast_nonneg _) st.eps_pos.le
    linarith [st.threshold_pos]
  · have hi0 : i ≠ 0 := hi_pos.ne'
    have hj0 : j ≠ 0 := by omega
    simp only [capVal_def, hi0, hj0, ↓reduceIte]
    have hcast : ((i - 1 : ℕ) : ℝ) < ((j - 1 : ℕ) : ℝ) := Nat.cast_lt.mpr (by omega)
    nlinarith [st.eps_pos]

lemma capVal_mono : Monotone st.capVal :=
  st.capVal_strictMono.monotone

lemma capVal_le_capVal_iff (i j : Fin (st.gridSteps + 2)) :
    st.capVal i ≤ st.capVal j ↔ i ≤ j :=
  st.capVal_strictMono.le_iff_le

lemma threshold_le_capVal_iff (j : Fin (st.gridSteps + 2)) :
    st.threshold ≤ st.capVal j ↔ j ≠ 0 := by
  rcases j with ⟨j, hj⟩
  cases j with
  | zero =>
    constructor
    · intro h
      change st.threshold ≤ st.capVal 0 at h
      rw [capVal_zero] at h
      linarith [st.threshold_pos]
    · intro h; exact False.elim (h rfl)
  | succ k =>
    constructor
    · intro _; simp [Fin.ext_iff]
    · intro _
      rw [capVal_succ]
      linarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) k) st.eps_pos.le]

lemma capVal_nonneg (j : Fin (st.gridSteps + 2)) : 0 ≤ st.capVal j := by
  rcases Fin.eq_or_lt_of_le (Fin.zero_le j) with rfl | hj
  · rw [capVal_zero]
  · exact st.capVal_mono (Fin.zero_le j) |>.trans_eq' st.capVal_zero.symm

lemma capVal_le_one (j : Fin (st.gridSteps + 2)) : st.capVal j ≤ 1 := by
  have hle : j ≤ ⟨st.gridSteps + 1, Nat.lt_succ_self _⟩ := Fin.mk_le_mk.mpr (by omega)
  calc
    st.capVal j ≤ st.capVal ⟨st.gridSteps + 1, Nat.lt_succ_self _⟩ := st.capVal_mono hle
    _ = 1 := st.capVal_top

/-! ### Feasible Action Sets $A_{s_t}$ -/

/-- Feasible battery replacement set $A^2_{s_t} = \{0, \dots, M - s^1_t\}$ at operational
capacity. -/
def feasReplSet (s1 : Fin (st.batteries + 1)) : Finset ℕ :=
  Finset.range (st.batteries - s1.1 + 1)

/-- Feasible recharging/discharging action set
$A^1_{s_t}(a^2_t) = \{\max(-s^1_t, -\Phi), \dots, \min(M - s^1_t - a^2_t, \Phi)\}$. -/
def feasChargeSet (s1 : Fin (st.batteries + 1)) (a2 : ℕ) : Finset ℤ :=
  Finset.Icc (max (-(s1.1 : ℤ)) (-(st.plugins : ℤ)))
    (min (((st.batteries - s1.1 - a2 : ℕ) : ℤ)) (st.plugins : ℤ))

/-- Full state-dependent feasible action set $A_{s_t}$, collapsing to $\{(0, 0)\}$ in the
absorbing capacity state $s^2_t = 0$. -/
def feasActions (s : Fin (st.batteries + 1) × Fin (st.gridSteps + 2)) : Finset (ℤ × ℕ) :=
  if s.2 = 0 then {(0, 0)}
  else (st.feasReplSet s.1).biUnion fun a2 ↦
    (st.feasChargeSet s.1 a2).image fun a1 ↦ (a1, a2)

lemma feasActions_def (s : Fin (st.batteries + 1) × Fin (st.gridSteps + 2)) :
    st.feasActions s = if s.2 = 0 then {(0, 0)}
      else (st.feasReplSet s.1).biUnion fun a2 ↦
        (st.feasChargeSet s.1 a2).image fun a1 ↦ (a1, a2) := (rfl)

@[simp, grind =]
lemma feasActions_absorbing (s1 : Fin (st.batteries + 1)) :
    st.feasActions (s1, 0) = {(0, 0)} := by
  simp [feasActions]

lemma zero_mem_feasActions (s : Fin (st.batteries + 1) × Fin (st.gridSteps + 2)) :
    (0, 0) ∈ st.feasActions s := by
  rw [feasActions_def]
  split_ifs with h
  · simp
  · refine Finset.mem_biUnion.mpr ⟨0, Finset.mem_range.mpr (by omega), ?_⟩
    refine Finset.mem_image.mpr ⟨0, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, rfl⟩

lemma feasActions_nonempty (s : Fin (st.batteries + 1) × Fin (st.gridSteps + 2)) :
    (st.feasActions s).Nonempty :=
  ⟨(0, 0), st.zero_mem_feasActions s⟩

lemma mem_feasActions_pos_iff {s1 : Fin (st.batteries + 1)} {s2 : Fin (st.gridSteps + 2)}
    (hs2 : s2 ≠ 0) {a1 : ℤ} {a2 : ℕ} :
    (a1, a2) ∈ st.feasActions (s1, s2) ↔
      a2 ≤ st.batteries - s1.1 ∧
        max (-(s1.1 : ℤ)) (-(st.plugins : ℤ)) ≤ a1 ∧
        a1 ≤ min (((st.batteries - s1.1 - a2 : ℕ) : ℤ)) (st.plugins : ℤ) := by
  simp only [feasActions_def, hs2, ↓reduceIte, Finset.mem_biUnion]
  constructor
  · rintro ⟨b, hb, hmem⟩
    rw [Finset.mem_image] at hmem
    rcases hmem with ⟨c, hc, hpair⟩
    have hce : c = a1 := (Prod.ext_iff.mp hpair).1
    have hbe : b = a2 := (Prod.ext_iff.mp hpair).2
    subst hce; subst hbe
    rw [feasReplSet, Finset.mem_range] at hb
    rw [feasChargeSet, Finset.mem_Icc] at hc
    exact ⟨by omega, hc.1, hc.2⟩
  · rintro ⟨ha2, hlo, hhi⟩
    refine ⟨a2, Finset.mem_range.mpr (by omega), ?_⟩
    exact Finset.mem_image.mpr ⟨a1, Finset.mem_Icc.mpr ⟨hlo, hhi⟩, rfl⟩

lemma mem_feasActions_bounds {s : Fin (st.batteries + 1) × Fin (st.gridSteps + 2)}
    {a : ℤ × ℕ} (ha : a ∈ st.feasActions s) :
    a.2 ≤ st.batteries - s.1.1 ∧ negAction a.1 ≤ s.1.1 ∧
      posAction a.1 + a.2 ≤ st.batteries - s.1.1 ∧
      posAction a.1 ≤ st.plugins ∧ negAction a.1 ≤ st.plugins := by
  by_cases hs2 : s.2 = 0
  · have heq : s = (s.1, 0) := Prod.ext rfl hs2
    rw [heq, feasActions_absorbing, Finset.mem_singleton] at ha
    subst ha
    simp
  · rcases s with ⟨s1, s2⟩
    rcases a with ⟨a1, a2⟩
    obtain ⟨ha2, hlo, hhi⟩ := (st.mem_feasActions_pos_iff hs2).mp ha
    have h1 : -(s1.1 : ℤ) ≤ a1 := (le_max_left _ _).trans hlo
    have h2 : -(st.plugins : ℤ) ≤ a1 := (le_max_right _ _).trans hlo
    have h3 : a1 ≤ ((st.batteries - s1.1 - a2 : ℕ) : ℤ) := hhi.trans (min_le_left _ _)
    have h4 : a1 ≤ (st.plugins : ℤ) := hhi.trans (min_le_right _ _)
    rw [posAction_def, negAction_def]
    dsimp only
    split_ifs <;> omega

/-! ### State Transitions (Equations 3–5) -/

/-- Charge-inventory transition `f^1`:
$s^1_{t+1} = s^1_t + a^2_t + a^{1+}_t - a^{1-}_t - \min\{D_t, s^1_t - a^{1-}_t\}$, leaving $s^1_t$
unchanged in the absorbing state $s^2_t = 0$. -/
def nextCharge (s : Fin (st.batteries + 1) × Fin (st.gridSteps + 2))
    (a : ℤ × ℕ) (d : ℕ) : Fin (st.batteries + 1) :=
  if s.2 = 0 then s.1
  else
    let a1p := posAction a.1
    let a1m := negAction a.1
    let swapped := min d (s.1.1 - a1m)
    ⟨min st.batteries (s.1.1 + a.2 + a1p - a1m - swapped),
      Nat.lt_succ_of_le (min_le_left _ _)⟩

@[simp, grind =]
lemma nextCharge_absorbing (s1 : Fin (st.batteries + 1)) (a : ℤ × ℕ) (d : ℕ) :
    st.nextCharge (s1, 0) a d = s1 := by
  simp [nextCharge]

lemma nextCharge_val_of_feas {s1 : Fin (st.batteries + 1)} {s2 : Fin (st.gridSteps + 2)}
    (hs2 : s2 ≠ 0) {a : ℤ × ℕ} (ha : a ∈ st.feasActions (s1, s2)) (d : ℕ) :
    (st.nextCharge (s1, s2) a d).1 =
      s1.1 + a.2 + posAction a.1 - negAction a.1 - min d (s1.1 - negAction a.1) := by
  obtain ⟨_, ha1m, ha1p, _, _⟩ := st.mem_feasActions_bounds ha
  dsimp only at ha1m ha1p
  simp only [nextCharge, hs2, ↓reduceIte]
  exact min_eq_right (by omega)

lemma nextCharge_lower_of_feas {s1 : Fin (st.batteries + 1)} {s2 : Fin (st.gridSteps + 2)}
    (hs2 : s2 ≠ 0) {a : ℤ × ℕ} (ha : a ∈ st.feasActions (s1, s2)) (d : ℕ) :
    a.2 + posAction a.1 ≤ (st.nextCharge (s1, s2) a d).1 ∧
      (st.nextCharge (s1, s2) a d).1 ≤ s1.1 + a.2 + posAction a.1 - negAction a.1 := by
  rw [st.nextCharge_val_of_feas hs2 ha d]
  obtain ⟨_, ha1m, _, _, _⟩ := st.mem_feasActions_bounds ha
  dsimp only at ha1m
  omega

/-- Exact unrounded average capacity transition (`\label{eq:4}` inside `round()`). -/
def rawNextCap (s2 : Fin (st.gridSteps + 2)) (a : ℤ × ℕ) : ℝ :=
  let s2Val := st.capVal s2
  let a1p : ℝ := (posAction a.1 : ℝ)
  let a1m : ℝ := (negAction a.1 : ℝ)
  let a2 : ℝ := (a.2 : ℝ)
  ((s2Val - st.degradation) * (a1p + a1m) + a2 +
    s2Val * ((st.batteries : ℝ) - a1p - a1m - a2)) / (st.batteries : ℝ)

lemma rawNextCap_def (s2 : Fin (st.gridSteps + 2)) (a : ℤ × ℕ) :
    st.rawNextCap s2 a =
      ((st.capVal s2 - st.degradation) * ((posAction a.1 : ℝ) + (negAction a.1 : ℝ)) +
        (a.2 : ℝ) + st.capVal s2 * ((st.batteries : ℝ) - (posAction a.1 : ℝ) -
          (negAction a.1 : ℝ) - (a.2 : ℝ))) / (st.batteries : ℝ) := (rfl)

/-- Simplified capacity transition expression:
$\frac{1}{M}\bigl(s^2_t (M - a^2_t) + a^2_t - \delta^C (a^{1+}_t + a^{1-}_t)\bigr)$. -/
lemma rawNextCap_eq_simplified (s2 : Fin (st.gridSteps + 2)) (a : ℤ × ℕ) :
    st.rawNextCap s2 a =
      (st.capVal s2 * ((st.batteries : ℝ) - (a.2 : ℝ)) + (a.2 : ℝ) -
        st.degradation * ((posAction a.1 : ℝ) + (negAction a.1 : ℝ))) /
        (st.batteries : ℝ) := by
  rw [rawNextCap_def]
  ring

/-- `rawNextCap` is at most $1$ for every feasible action. -/
lemma rawNextCap_le_one {s : Fin (st.batteries + 1) × Fin (st.gridSteps + 2)}
    {a : ℤ × ℕ} (ha : a ∈ st.feasActions s) :
    st.rawNextCap s.2 a ≤ 1 := by
  rw [rawNextCap_eq_simplified]
  have ha2 : (a.2 : ℝ) ≤ st.batteries := by
    exact_mod_cast (st.mem_feasActions_bounds ha).1.trans (Nat.sub_le _ _)
  have hs2 : st.capVal s.2 ≤ 1 := st.capVal_le_one s.2
  have hM : (0 : ℝ) < st.batteries := Nat.cast_pos.mpr st.batteries_pos
  have hdeg : 0 ≤ st.degradation * ((posAction a.1 : ℝ) + (negAction a.1 : ℝ)) := by
    have hnn : 0 ≤ (posAction a.1 : ℝ) + (negAction a.1 : ℝ) := by positivity
    exact mul_nonneg st.degradation_nonneg hnn
  have hnum : st.capVal s.2 * ((st.batteries : ℝ) - (a.2 : ℝ)) + (a.2 : ℝ) -
      st.degradation * ((posAction a.1 : ℝ) + (negAction a.1 : ℝ)) ≤ st.batteries := by
    nlinarith [sub_nonneg.mpr ha2, st.capVal_nonneg s.2]
  exact (div_le_one hM).mpr hnum

/-- Nearest integer grid offset relative to $\theta$ in units of $\varepsilon$. -/
def roundGridIndex (x : ℝ) : ℤ :=
  round ((x - st.threshold) / st.eps)

lemma roundGridIndex_def (x : ℝ) :
    st.roundGridIndex x = round ((x - st.threshold) / st.eps) := (rfl)

lemma roundGridIndex_mono : Monotone st.roundGridIndex := by
  intro x y hxy
  rw [roundGridIndex_def, roundGridIndex_def, round_eq, round_eq]
  exact Int.floor_mono (by gcongr; exact st.eps_pos.le)

/-- Real value on the capacity grid returned by $g^2$. -/
def roundedGridVal (s2 : Fin (st.gridSteps + 2)) (a : ℤ × ℕ) : ℝ :=
  st.threshold + (st.roundGridIndex (st.rawNextCap s2 a) : ℝ) * st.eps

lemma roundedGridVal_def (s2 : Fin (st.gridSteps + 2)) (a : ℤ × ℕ) :
    st.roundedGridVal s2 a =
      st.threshold + (st.roundGridIndex (st.rawNextCap s2 a) : ℝ) * st.eps := (rfl)

/-- Discretized capacity transition `f^2` (`\label{eq:4}` and `\label{eq:4a}`): rounds
`rawNextCap` to the $\varepsilon$-grid and sends values below $\theta$ (or starting at $s^2_t = 0$)
to the absorbing state $0$. -/
def nextCap (s2 : Fin (st.gridSteps + 2)) (a : ℤ × ℕ) : Fin (st.gridSteps + 2) :=
  if s2 = 0 then 0
  else
    let idx := st.roundGridIndex (st.rawNextCap s2 a)
    if 0 ≤ idx then ⟨min idx.toNat st.gridSteps + 1, by omega⟩ else 0

lemma nextCap_def (s2 : Fin (st.gridSteps + 2)) (a : ℤ × ℕ) :
    st.nextCap s2 a =
      if s2 = 0 then 0
      else
        let idx := st.roundGridIndex (st.rawNextCap s2 a)
        if 0 ≤ idx then ⟨min idx.toNat st.gridSteps + 1, by omega⟩ else 0 := (rfl)

@[simp, grind =]
lemma nextCap_absorbing (a : ℤ × ℕ) : st.nextCap 0 a = 0 := by
  simp [nextCap]

lemma nextCap_mono_s2 {a : ℤ × ℕ} (ha2 : a.2 ≤ st.batteries) :
    Monotone (fun s2 ↦ st.nextCap s2 a) := by
  intro s2 s2' hs
  by_cases h0 : s2 = 0
  · subst h0; simp
  · have h0' : s2' ≠ 0 := fun h ↦ h0 (Fin.le_zero_iff.mp (h ▸ hs))
    dsimp only
    simp only [nextCap_def, h0, h0', ↓reduceIte]
    have hraw : st.rawNextCap s2 a ≤ st.rawNextCap s2' a := by
      rw [rawNextCap_eq_simplified, rawNextCap_eq_simplified]
      have hM : (0 : ℝ) < st.batteries := Nat.cast_pos.mpr st.batteries_pos
      have hMa2 : 0 ≤ (st.batteries : ℝ) - (a.2 : ℝ) := by
        have : (a.2 : ℝ) ≤ st.batteries := by exact_mod_cast ha2
        linarith
      have hcap : st.capVal s2 ≤ st.capVal s2' := st.capVal_mono hs
      gcongr
    have hidx : st.roundGridIndex (st.rawNextCap s2 a) ≤
        st.roundGridIndex (st.rawNextCap s2' a) := st.roundGridIndex_mono hraw
    split_ifs with h1 h2
    · exact Fin.mk_le_mk.mpr (Nat.succ_le_succ (min_le_min_right _ (by omega)))
    · omega
    · exact Fin.zero_le _
    · exact le_rfl

lemma nextCap_mono_a2 (s2 : Fin (st.gridSteps + 2)) (a1 : ℤ) {a2 a2' : ℕ}
    (ha : a2 ≤ a2') :
    st.nextCap s2 (a1, a2) ≤ st.nextCap s2 (a1, a2') := by
  by_cases h0 : s2 = 0
  · subst h0; simp
  · simp only [nextCap_def, h0, ↓reduceIte]
    have hraw : st.rawNextCap s2 (a1, a2) ≤ st.rawNextCap s2 (a1, a2') := by
      rw [rawNextCap_eq_simplified, rawNextCap_eq_simplified]
      have hM : (0 : ℝ) < st.batteries := Nat.cast_pos.mpr st.batteries_pos
      have hs1 : st.capVal s2 ≤ 1 := st.capVal_le_one s2
      have ha' : (a2 : ℝ) ≤ a2' := by exact_mod_cast ha
      refine div_le_div_of_nonneg_right ?_ hM.le
      nlinarith
    have hidx : st.roundGridIndex (st.rawNextCap s2 (a1, a2)) ≤
        st.roundGridIndex (st.rawNextCap s2 (a1, a2')) := st.roundGridIndex_mono hraw
    split_ifs with h1 h2
    · exact Fin.mk_le_mk.mpr (Nat.succ_le_succ (min_le_min_right _ (by omega)))
    · omega
    · exact Fin.zero_le _
    · exact le_rfl

end BatterySwapStation

end Papers.arxiv_2105_07026

end
end

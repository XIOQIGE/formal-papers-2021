module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jordi Zomer, Nikola Bešinović, Mathijs M.
   de Weerdt, Rob M. P. Goverde, "The Maintenance Scheduling and Location Choice Problem for
   Railway Rolling Stock", arXiv:2103.00454, https://arxiv.org/abs/2103.00454. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.BigM.IntervalIndicator
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Data.Fintype.Basic

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# The Maintenance Location Choice Problem (MLCP)

This module formalizes the mixed-integer linear programming formulation of the Maintenance
Location Choice Problem (MLCP) for railway rolling stock under standard Lean axioms. Given a
fixed rolling stock circulation defining maintenance opportunities (MOs) across units, potential
maintenance locations, and maintenance types, MLCP determines which locations to open during
daytime and nighttime and assigns maintenance activities to MOs while respecting daytime location
budgets, MO duration limits, location availability, and maximum inter-maintenance intervals,
minimizing nighttime maintenance activities plus a small tie-breaking activity penalty.

## Main declarations

- **24-hour clock arithmetic**: `Papers.arxiv_2103_00454.mod24`,
  `Papers.arxiv_2103_00454.mod24_nonneg`, `Papers.arxiv_2103_00454.mod24_lt_24`,
  `Papers.arxiv_2103_00454.mod24_mem_Ico`, `Papers.arxiv_2103_00454.mod24_eq_of_mem_Ico`,
  `Papers.arxiv_2103_00454.mod24_add_24_mul_int`, `Papers.arxiv_2103_00454.mod24_add_24`.
- **MLCP instance, daytime classification, and interval windows**:
  `Papers.arxiv_2103_00454.MLCPInstance`,
  `Papers.arxiv_2103_00454.MLCPInstance.defaultDayStart`,
  `Papers.arxiv_2103_00454.MLCPInstance.defaultNightStart`,
  `Papers.arxiv_2103_00454.MLCPInstance.isDaytimeMO`,
  `Papers.arxiv_2103_00454.MLCPInstance.dayIndicator`,
  `Papers.arxiv_2103_00454.MLCPInstance.isBinary_dayIndicator`,
  `Papers.arxiv_2103_00454.MLCPInstance.dayIndicator_eq_one_iff`,
  `Papers.arxiv_2103_00454.MLCPInstance.dayIndicator_eq_zero_iff`,
  `Papers.arxiv_2103_00454.MLCPInstance.initialWindow`,
  `Papers.arxiv_2103_00454.MLCPInstance.repairedInitialWindow`,
  `Papers.arxiv_2103_00454.MLCPInstance.nextWindow`,
  `Papers.arxiv_2103_00454.MLCPInstance.mem_initialWindow_iff`,
  `Papers.arxiv_2103_00454.MLCPInstance.mem_repairedInitialWindow_iff`,
  `Papers.arxiv_2103_00454.MLCPInstance.mem_nextWindow_iff`,
  `Papers.arxiv_2103_00454.MLCPInstance.repairedInitialWindow_subset_initialWindow`,
  `Papers.arxiv_2103_00454.MLCPInstance.repairedInitialWindow_eq_initialWindow_of_zero`.
- **MLCP decisions, feasibility, and objective**:
  `Papers.arxiv_2103_00454.MLCPSolution`,
  `Papers.arxiv_2103_00454.IsMLCPFeasible`,
  `Papers.arxiv_2103_00454.IsMLCPFeasibleRepaired`,
  `Papers.arxiv_2103_00454.mlcpObjective`,
  `Papers.arxiv_2103_00454.mlcpObjective_eq_weighted_sum`,
  `Papers.arxiv_2103_00454.mlcpObjective_nonneg`,
  `Papers.arxiv_2103_00454.IsMLCPFeasibleRepaired.toIsMLCPFeasible`,
  `Papers.arxiv_2103_00454.isMLCPFeasible_iff_repaired_of_initElapsed_zero`,
  `Papers.arxiv_2103_00454.locOpen_iff`,
  `Papers.arxiv_2103_00454.initCoverage_iff`,
  `Papers.arxiv_2103_00454.succCoverage_iff`,
  `Papers.arxiv_2103_00454.IsMLCPFeasible.assign_eq_zero_of_closed_day`,
  `Papers.arxiv_2103_00454.IsMLCPFeasible.assign_eq_zero_of_closed_night`,
  `Papers.arxiv_2103_00454.IsMLCPFeasible.exists_mem_initialWindow_eq_one`,
  `Papers.arxiv_2103_00454.IsMLCPFeasible.exists_mem_nextWindow_eq_one`,
  `Papers.arxiv_2103_00454.IsMLCPFeasible.card_openDay_le`,
  `Papers.arxiv_2103_00454.IsMLCPFeasible.all_nighttime_feasible_bound`.
- **Statement discrepancy counterexample and non-vacuity witness**:
  `Papers.arxiv_2103_00454.exists_mlcp_initialWindow_erratum`,
  `Papers.arxiv_2103_00454.exists_nontrivial_mlcp_feasible`.

## Source correspondence

Corresponds to `03_MLCP.tex` (``,
`arXiv:2103.00454v1`):

- Daytime indicator $d_{ij}$ via 24-hour modulo (`03_MLCP.tex`, lines 18–24): `mod24`,
  `MLCPInstance.isDaytimeMO`, `MLCPInstance.dayIndicator`, `MLCPInstance.defaultDayStart`,
  `MLCPInstance.defaultNightStart`.
- Daytime open-location budget ``: `IsMLCPFeasible.dayLocBudget`,
  `IsMLCPFeasible.card_openDay_le`.
- MO duration limit ``: `IsMLCPFeasible.moDuration`.
- Location-opening availability ``: `IsMLCPFeasible.locOpen`, `locOpen_iff`,
  `IsMLCPFeasible.assign_eq_zero_of_closed_day`, `IsMLCPFeasible.assign_eq_zero_of_closed_night`.
- Initial and consecutive maintenance interval windows `` and ``:
  `MLCPInstance.initialWindow`, `MLCPInstance.repairedInitialWindow`, `MLCPInstance.nextWindow`,
  `IsMLCPFeasible.initCoverage`, `IsMLCPFeasible.succCoverage`, `initCoverage_iff`,
  `succCoverage_iff`.
- Objective function ``: `mlcpObjective`, `mlcpObjective_nonneg`,
  `IsMLCPFeasible.all_nighttime_feasible_bound`.

## Formalization Notes

In `03_MLCP.tex` (line 43, `arXiv:2103.00454v1`), $b_{ik}$ is defined as the time elapsed since the
last maintenance activity of type $k$ for rolling stock unit $i$ at the start of the planning
horizon ($t = 0$), and the initial maintenance window is written as
$V_{i0k} = \{p \in J_i : s_{ip} \le o_k + b_{ik}\}$. If $b_{ik} > 0$ hours have already elapsed
since the previous maintenance at time $-b_{ik}$, enforcing a maximum inter-maintenance interval of
$o_k$ hours requires the first maintenance activity in the horizon to start at or before
$o_k - b_{ik}$ rather than $o_k + b_{ik}$ (which permits an elapsed gap of $s_{ip} + b_{ik}$ up to
$o_k + 2 b_{ik}$). Both the literal window `MLCPInstance.initialWindow` ($o_k + b_{ik}$) and the
elapsed-time consistent window `MLCPInstance.repairedInitialWindow` ($o_k - b_{ik}$) are
formalized; `repairedInitialWindow_eq_initialWindow_of_zero` and
`isMLCPFeasible_iff_repaired_of_initElapsed_zero` show they coincide in the paper's experimental
regime $b_{ik} = 0$, while `exists_mlcp_initialWindow_erratum` exhibits a concrete instance with
$o_k = 24$, $b_{ik} = 12$, and $s_{ip} = 30$ satisfying `IsMLCPFeasible` (elapsed gap $42 > 24$)
while violating `IsMLCPFeasibleRepaired`.
-/

@[expose] public section

namespace Papers.arxiv_2103_00454

open Optimization

/-! ### 1. Continuous 24-hour clock arithmetic -/

section ClockArithmetic

/-- Remainder of a real timestamp `t` (in hours) modulo `24`, lying in `[0, 24)`. -/
noncomputable def mod24 (t : ℝ) : ℝ :=
  t - 24 * (⌊t / 24⌋ : ℝ)

lemma mod24_def (t : ℝ) : mod24 t = t - 24 * (⌊t / 24⌋ : ℝ) := rfl

/-- `mod24 t` is nonnegative for every `t : ℝ`. -/
theorem mod24_nonneg (t : ℝ) : 0 ≤ mod24 t := by
  have hle : (⌊t / 24⌋ : ℝ) ≤ t / 24 := Int.floor_le (t / 24)
  rw [mod24_def]
  linarith

/-- `mod24 t` is strictly less than `24` for every `t : ℝ`. -/
theorem mod24_lt_24 (t : ℝ) : mod24 t < 24 := by
  have hlt : t / 24 < (⌊t / 24⌋ : ℝ) + 1 := Int.lt_floor_add_one (t / 24)
  rw [mod24_def]
  linarith

/-- `mod24 t` always belongs to the half-open clock interval `[0, 24)`. -/
theorem mod24_mem_Ico (t : ℝ) : mod24 t ∈ Set.Ico (0 : ℝ) 24 :=
  ⟨mod24_nonneg t, mod24_lt_24 t⟩

/-- On `[0, 24)`, `mod24` is the identity. -/
theorem mod24_eq_of_mem_Ico {t : ℝ} (ht : t ∈ Set.Ico (0 : ℝ) 24) : mod24 t = t := by
  rcases ht with ⟨ht0, ht24⟩
  have hfl : ⌊t / 24⌋ = 0 :=
    Int.floor_eq_iff.mpr ⟨by simp [div_nonneg ht0 (by norm_num : (0 : ℝ) ≤ 24)], by simp; linarith⟩
  simp [mod24_def, hfl]

/-- `mod24` is invariant under shifting by any integer multiple of `24` hours. -/
theorem mod24_add_24_mul_int (t : ℝ) (n : ℤ) : mod24 (t + 24 * (n : ℝ)) = mod24 t := by
  have hdiv : (t + 24 * (n : ℝ)) / 24 = t / 24 + (n : ℝ) := by ring
  rw [mod24_def, mod24_def, hdiv, Int.floor_add_intCast]
  push_cast
  ring

/-- `mod24` is periodic with period `24`. -/
@[simp, grind =]
theorem mod24_add_24 (t : ℝ) : mod24 (t + 24) = mod24 t := by
  simpa using mod24_add_24_mul_int t 1

end ClockArithmetic

/-! ### 2. MLCP problem instance, daytime indicators, and interval windows -/

section ProblemInstance

/-- An instance of the Maintenance Location Choice Problem (MLCP) over rolling stock units `I`,
potential maintenance locations `L`, maintenance types `K`, and unit-indexed maintenance
opportunities `J i`. -/
structure MLCPInstance (I L K : Type*) (J : I → Type*) where
  /-- Planning horizon $T > 0$ in hours. -/
  horizon : ℝ
  /-- Location $l_{ij} \in L$ of rolling stock unit $i$ during maintenance opportunity $j$. -/
  loc : ∀ i, J i → L
  /-- Start time $s_{ij} \in \mathbb{R}$ of maintenance opportunity $j$ for unit $i$. -/
  startTime : ∀ i, J i → ℝ
  /-- End time $e_{ij} \in \mathbb{R}$ of maintenance opportunity $j$ for unit $i$. -/
  endTime : ∀ i, J i → ℝ
  /-- Daytime shift start hour $\delta^D \in [0, 24)$. -/
  δD : ℝ
  /-- Nighttime shift start hour $\delta^N \in (\delta^D, 24)$. -/
  δN : ℝ
  /-- Duration $v_k > 0$ (in hours) of maintenance type $k$. -/
  dur : K → ℝ
  /-- Maximum allowed interval $o_k > 0$ (in hours) between consecutive activities of type $k$. -/
  maxInterval : K → ℝ
  /-- Elapsed time $b_{ik}$ since the last maintenance of type $k$ on unit $i$ at $t = 0$. -/
  initElapsed : I → K → ℝ
  /-- Maximum number $L_{\max}^D$ of locations that may be opened during daytime. -/
  maxDayLocs : ℕ
  /-- Tie-breaking penalty weight $\varepsilon > 0$ per performed maintenance activity. -/
  eps : ℝ
  /-- Positivity of the planning horizon $T > 0$. -/
  hHorizonPos : 0 < horizon
  /-- Well-orderedness $s_{ij} \le e_{ij}$ of every maintenance opportunity window. -/
  hWindow : ∀ i j, startTime i j ≤ endTime i j
  /-- Well-formedness $0 \le \delta^D < \delta^N < 24$ of the daily daytime/nighttime split. -/
  hShift : 0 ≤ δD ∧ δD < δN ∧ δN < 24
  /-- Strict positivity $v_k > 0$ of maintenance durations. -/
  hDurPos : ∀ k, 0 < dur k
  /-- Strict positivity $o_k > 0$ of maximum inter-maintenance intervals. -/
  hMaxIntPos : ∀ k, 0 < maxInterval k
  /-- Strict positivity $\varepsilon > 0$ of the activity penalty parameter. -/
  hEpsPos : 0 < eps

namespace MLCPInstance

/-- Default daytime maintenance start hour (`7.00`). -/
def defaultDayStart : ℝ := 7

/-- Default nighttime maintenance start hour (`19.00`). -/
def defaultNightStart : ℝ := 19

/-- The default shift split `(7, 19)` satisfies `0 ≤ δD < δN < 24`. -/
theorem defaultShift_valid :
    0 ≤ defaultDayStart ∧ defaultDayStart < defaultNightStart ∧ defaultNightStart < 24 := by
  norm_num [defaultDayStart, defaultNightStart]

section IndicatorsAndWindows

variable {I L K : Type*} {J : I → Type*} (inst : MLCPInstance I L K J)

/-- Predicate stating that maintenance opportunity `(i, j)` occurs during daytime, i.e.,
`δD ≤ mod24 (endTime i j) < δN`. -/
def isDaytimeMO (i : I) (j : J i) : Prop :=
  inst.δD ≤ mod24 (inst.endTime i j) ∧ mod24 (inst.endTime i j) < inst.δN

lemma isDaytimeMO_def (i : I) (j : J i) :
    inst.isDaytimeMO i j =
      (inst.δD ≤ mod24 (inst.endTime i j) ∧ mod24 (inst.endTime i j) < inst.δN) := rfl

@[simp, grind =]
lemma isDaytimeMO_iff (i : I) (j : J i) :
    inst.isDaytimeMO i j ↔
      inst.δD ≤ mod24 (inst.endTime i j) ∧ mod24 (inst.endTime i j) < inst.δN := Iff.rfl

/-- Binary daytime indicator $d_{ij} \in \{0, 1\}$, equal to `1` if `(i, j)` is a daytime
maintenance opportunity and `0` otherwise. -/
noncomputable def dayIndicator (i : I) (j : J i) : ℝ :=
  @ite ℝ (inst.isDaytimeMO i j) (Classical.propDecidable _) 1 0

lemma dayIndicator_def (i : I) (j : J i) :
    inst.dayIndicator i j =
      @ite ℝ (inst.isDaytimeMO i j) (Classical.propDecidable _) 1 0 := rfl

/-- `dayIndicator` agrees with `Optimization.intervalIndicator` applied to `mod24 (endTime i j)`. -/
theorem dayIndicator_eq_intervalIndicator (i : I) (j : J i) :
    inst.dayIndicator i j = intervalIndicator inst.δD inst.δN (mod24 (inst.endTime i j)) := by
  classical
  rw [dayIndicator_def]
  split_ifs with h
  · exact (intervalIndicator_eq_one_iff _ _ _).mpr h |>.symm
  · rw [isDaytimeMO_iff] at h
    push Not at h
    rw [eq_comm, intervalIndicator_eq_zero_iff]
    rcases lt_or_ge (mod24 (inst.endTime i j)) inst.δD with hlt | hge
    · exact Or.inl hlt
    · exact Or.inr (h hge)

/-- Every daytime indicator $d_{ij}$ is binary (`0` or `1`). -/
theorem isBinary_dayIndicator (i : I) (j : J i) : IsBinary (inst.dayIndicator i j) := by
  rw [inst.dayIndicator_eq_intervalIndicator]
  exact isBinary_intervalIndicator _ _ _

/-- `dayIndicator i j = 1` if and only if `(i, j)` is a daytime maintenance opportunity. -/
@[simp, grind =]
theorem dayIndicator_eq_one_iff (i : I) (j : J i) :
    inst.dayIndicator i j = 1 ↔ inst.isDaytimeMO i j := by
  rw [inst.dayIndicator_eq_intervalIndicator, intervalIndicator_eq_one_iff, isDaytimeMO_iff]

/-- `dayIndicator i j = 0` if and only if `(i, j)` is not a daytime maintenance opportunity. -/
@[simp, grind =]
theorem dayIndicator_eq_zero_iff (i : I) (j : J i) :
    inst.dayIndicator i j = 0 ↔ ¬ inst.isDaytimeMO i j := by
  rw [inst.dayIndicator_eq_intervalIndicator, intervalIndicator_eq_zero_iff, isDaytimeMO_iff]
  constructor
  · rintro (hlt | hge) ⟨h1, h2⟩ <;> linarith
  · intro hnot
    rcases lt_or_ge (mod24 (inst.endTime i j)) inst.δD with hlt | hge
    · exact Or.inl hlt
    · exact Or.inr (not_lt.mp fun hlt ↦ hnot ⟨hge, hlt⟩)

lemma dayIndicator_nonneg (i : I) (j : J i) : 0 ≤ inst.dayIndicator i j :=
  (inst.isBinary_dayIndicator i j).nonneg

lemma one_sub_dayIndicator_nonneg (i : I) (j : J i) : 0 ≤ 1 - inst.dayIndicator i j :=
  (inst.isBinary_dayIndicator i j).one_sub.nonneg

/-- Initial maintenance opportunity window
$V_{i0k} = \{p \in J_i : s_{ip} \le o_k + b_{ik}\}$ using the additive initial-elapsed threshold. -/
noncomputable def initialWindow (i : I) [Fintype (J i)] (k : K) : Finset (J i) :=
  @Finset.filter (J i) (fun p ↦ inst.startTime i p ≤ inst.maxInterval k + inst.initElapsed i k)
    (fun _ ↦ Classical.propDecidable _) Finset.univ

/-- Elapsed-time consistent initial maintenance opportunity window
$V_{i0k}^{\mathrm{rep}} = \{p \in J_i : s_{ip} \le o_k - b_{ik}\}$, enforcing that the elapsed time
$s_{ip} + b_{ik}$ since the last pre-horizon maintenance at $-b_{ik}$ does not exceed $o_k$. -/
noncomputable def repairedInitialWindow (i : I) [Fintype (J i)] (k : K) : Finset (J i) :=
  @Finset.filter (J i) (fun p ↦ inst.startTime i p ≤ inst.maxInterval k - inst.initElapsed i k)
    (fun _ ↦ Classical.propDecidable _) Finset.univ

/-- Successor maintenance opportunity window
$V_{ijk} = \{p \in J_i : e_{ij} < s_{ip} \le e_{ij} + o_k\}$ following MO `(i, j)`. -/
noncomputable def nextWindow (i : I) [Fintype (J i)] (j : J i) (k : K) : Finset (J i) :=
  @Finset.filter (J i)
    (fun p ↦ inst.endTime i j < inst.startTime i p ∧
      inst.startTime i p ≤ inst.endTime i j + inst.maxInterval k)
    (fun _ ↦ Classical.propDecidable _) Finset.univ

@[simp, grind =]
theorem mem_initialWindow_iff {i : I} [Fintype (J i)] {k : K} {p : J i} :
    p ∈ inst.initialWindow i k ↔
      inst.startTime i p ≤ inst.maxInterval k + inst.initElapsed i k := by
  simp [initialWindow]

@[simp, grind =]
theorem mem_repairedInitialWindow_iff {i : I} [Fintype (J i)] {k : K} {p : J i} :
    p ∈ inst.repairedInitialWindow i k ↔
      inst.startTime i p ≤ inst.maxInterval k - inst.initElapsed i k := by
  simp [repairedInitialWindow]

@[simp, grind =]
theorem mem_nextWindow_iff {i : I} [Fintype (J i)] {j p : J i} {k : K} :
    p ∈ inst.nextWindow i j k ↔
      inst.endTime i j < inst.startTime i p ∧
        inst.startTime i p ≤ inst.endTime i j + inst.maxInterval k := by
  simp [nextWindow]

/-- Whenever `0 ≤ initElapsed i k`, the elapsed-time consistent initial window is a subset of the
literal initial window. -/
theorem repairedInitialWindow_subset_initialWindow {i : I} [Fintype (J i)] {k : K}
    (hb : 0 ≤ inst.initElapsed i k) :
    inst.repairedInitialWindow i k ⊆ inst.initialWindow i k := by
  intro p hp
  rw [mem_repairedInitialWindow_iff] at hp
  rw [mem_initialWindow_iff]
  linarith

/-- When unit `i` is as-good-as-new for type `k` at `t = 0` (`initElapsed i k = 0`), the repaired
and literal initial windows coincide. -/
theorem repairedInitialWindow_eq_initialWindow_of_zero {i : I} [Fintype (J i)] {k : K}
    (hb : inst.initElapsed i k = 0) :
    inst.repairedInitialWindow i k = inst.initialWindow i k := by
  ext p
  simp [hb]

end IndicatorsAndWindows

end MLCPInstance

end ProblemInstance

/-! ### 3. MLCP decisions, feasibility predicates, and objective function -/

section FeasibilityAndObjective

/-- Decision variables of the MLCP: binary daytime location-opening indicators $y_l^D$, nighttime
location-opening indicators $y_l^N$, and maintenance activity assignment indicators $x_{ijk}$. -/
@[ext]
structure MLCPSolution (I L K : Type*) (J : I → Type*) where
  /-- Daytime location-opening decision $y_l^D \in \{0, 1\}$ for location $l \in L$. -/
  openDay : L → ℝ
  /-- Nighttime location-opening decision $y_l^N \in \{0, 1\}$ for location $l \in L$. -/
  openNight : L → ℝ
  /-- Assignment decision $x_{ijk} \in \{0, 1\}$ of maintenance type $k$ to MO `(i, j)`. -/
  assign : ∀ i, J i → K → ℝ

variable {I L K : Type*} {J : I → Type*}

/-- Feasibility of an `MLCPSolution` with respect to the MLCP constraints using the additive
initial window $V_{i0k} = \{p \in J_i : s_{ip} \le o_k + b_{ik}\}$. -/
structure IsMLCPFeasible [Fintype L] [Fintype K] [∀ i, Fintype (J i)]
    (inst : MLCPInstance I L K J) (sol : MLCPSolution I L K J) : Prop where
  /-- Binary domain $y_l^D \in \{0, 1\}$ for daytime location openings. -/
  openDayBin : ∀ l, IsBinary (sol.openDay l)
  /-- Binary domain $y_l^N \in \{0, 1\}$ for nighttime location openings. -/
  openNightBin : ∀ l, IsBinary (sol.openNight l)
  /-- Binary domain $x_{ijk} \in \{0, 1\}$ for maintenance activity assignments. -/
  assignBin : ∀ i j k, IsBinary (sol.assign i j k)
  /-- Daytime open-location budget $\sum_{l \in L} y_l^D \le L_{\max}^D$. -/
  dayLocBudget : ∑ l : L, sol.openDay l ≤ (inst.maxDayLocs : ℝ)
  /-- MO duration capacity $\sum_{k \in K} x_{ijk} v_k \le e_{ij} - s_{ij}$. -/
  moDuration : ∀ i j, ∑ k : K, sol.assign i j k * inst.dur k ≤ inst.endTime i j - inst.startTime i j
  /-- Location-opening availability
  $x_{ijk} \le y_{l_{ij}}^D d_{ij} + y_{l_{ij}}^N (1 - d_{ij})$. -/
  locOpen : ∀ i j k,
    sol.assign i j k ≤
      sol.openDay (inst.loc i j) * inst.dayIndicator i j +
        sol.openNight (inst.loc i j) * (1 - inst.dayIndicator i j)
  /-- Initial maintenance interval coverage $1 \le \sum_{p \in V_{i0k}} x_{ipk}$. -/
  initCoverage : ∀ i k, 1 ≤ ∑ p ∈ inst.initialWindow i k, sol.assign i p k
  /-- Consecutive maintenance interval coverage $x_{ijk} \le \sum_{p \in V_{ijk}} x_{ipk}$ whenever
  $e_{ij} + o_k \le T$. -/
  succCoverage : ∀ i j k, inst.endTime i j + inst.maxInterval k ≤ inst.horizon →
    sol.assign i j k ≤ ∑ p ∈ inst.nextWindow i j k, sol.assign i p k

/-- Feasibility of an `MLCPSolution` with respect to the elapsed-time consistent initial window
$V_{i0k}^{\mathrm{rep}} = \{p \in J_i : s_{ip} \le o_k - b_{ik}\}$ and all remaining MLCP
constraints. -/
structure IsMLCPFeasibleRepaired [Fintype L] [Fintype K] [∀ i, Fintype (J i)]
    (inst : MLCPInstance I L K J) (sol : MLCPSolution I L K J) : Prop where
  /-- Binary domain $y_l^D \in \{0, 1\}$ for daytime location openings. -/
  openDayBin : ∀ l, IsBinary (sol.openDay l)
  /-- Binary domain $y_l^N \in \{0, 1\}$ for nighttime location openings. -/
  openNightBin : ∀ l, IsBinary (sol.openNight l)
  /-- Binary domain $x_{ijk} \in \{0, 1\}$ for maintenance activity assignments. -/
  assignBin : ∀ i j k, IsBinary (sol.assign i j k)
  /-- Daytime open-location budget $\sum_{l \in L} y_l^D \le L_{\max}^D$. -/
  dayLocBudget : ∑ l : L, sol.openDay l ≤ (inst.maxDayLocs : ℝ)
  /-- MO duration capacity $\sum_{k \in K} x_{ijk} v_k \le e_{ij} - s_{ij}$. -/
  moDuration : ∀ i j, ∑ k : K, sol.assign i j k * inst.dur k ≤ inst.endTime i j - inst.startTime i j
  /-- Location-opening availability
  $x_{ijk} \le y_{l_{ij}}^D d_{ij} + y_{l_{ij}}^N (1 - d_{ij})$. -/
  locOpen : ∀ i j k,
    sol.assign i j k ≤
      sol.openDay (inst.loc i j) * inst.dayIndicator i j +
        sol.openNight (inst.loc i j) * (1 - inst.dayIndicator i j)
  /-- Repaired initial maintenance interval coverage
  $1 \le \sum_{p \in V_{i0k}^{\mathrm{rep}}} x_{ipk}$. -/
  initCoverage : ∀ i k, 1 ≤ ∑ p ∈ inst.repairedInitialWindow i k, sol.assign i p k
  /-- Consecutive maintenance interval coverage $x_{ijk} \le \sum_{p \in V_{ijk}} x_{ipk}$ whenever
  $e_{ij} + o_k \le T$. -/
  succCoverage : ∀ i j k, inst.endTime i j + inst.maxInterval k ≤ inst.horizon →
    sol.assign i j k ≤ ∑ p ∈ inst.nextWindow i j k, sol.assign i p k

/-- Objective value of the MLCP: total number of nighttime maintenance activities plus $\varepsilon$
times the total number of maintenance activities performed. -/
noncomputable def mlcpObjective [Fintype I] [Fintype K] [∀ i, Fintype (J i)]
    (inst : MLCPInstance I L K J) (sol : MLCPSolution I L K J) : ℝ :=
  (∑ i : I, ∑ j : J i, ∑ k : K, sol.assign i j k * (1 - inst.dayIndicator i j)) +
    inst.eps * ∑ i : I, ∑ j : J i, ∑ k : K, sol.assign i j k

lemma mlcpObjective_def [Fintype I] [Fintype K] [∀ i, Fintype (J i)]
    (inst : MLCPInstance I L K J) (sol : MLCPSolution I L K J) :
    mlcpObjective inst sol =
      (∑ i : I, ∑ j : J i, ∑ k : K, sol.assign i j k * (1 - inst.dayIndicator i j)) +
        inst.eps * ∑ i : I, ∑ j : J i, ∑ k : K, sol.assign i j k := rfl

/-- Single-sum factorization of `mlcpObjective` with per-activity weight
`(1 - d_{ij}) + ε` (`ε` for daytime activities and `1 + ε` for nighttime activities). -/
theorem mlcpObjective_eq_weighted_sum [Fintype I] [Fintype K] [∀ i, Fintype (J i)]
    (inst : MLCPInstance I L K J) (sol : MLCPSolution I L K J) :
    mlcpObjective inst sol =
      ∑ i : I, ∑ j : J i, ∑ k : K,
        sol.assign i j k * ((1 - inst.dayIndicator i j) + inst.eps) := by
  rw [mlcpObjective_def, Finset.mul_sum]
  simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦
    Finset.sum_congr rfl fun k _ ↦ ?_
  ring

/-- For any assignment with binary (or nonnegative) values `0 ≤ assign i j k`, `mlcpObjective` is
nonnegative. -/
theorem mlcpObjective_nonneg [Fintype I] [Fintype K] [∀ i, Fintype (J i)]
    (inst : MLCPInstance I L K J) (sol : MLCPSolution I L K J)
    (hBin : ∀ i j k, IsBinary (sol.assign i j k)) :
    0 ≤ mlcpObjective inst sol := by
  rw [mlcpObjective_eq_weighted_sum]
  refine Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ Finset.sum_nonneg fun k _ ↦ ?_
  exact mul_nonneg (hBin i j k).nonneg
    (add_nonneg (inst.one_sub_dayIndicator_nonneg i j) inst.hEpsPos.le)

/-- Whenever `0 ≤ initElapsed i k` for all `i, k`, repaired MLCP feasibility implies literal MLCP
feasibility. -/
theorem IsMLCPFeasibleRepaired.toIsMLCPFeasible [Fintype L] [Fintype K] [∀ i, Fintype (J i)]
    {inst : MLCPInstance I L K J} {sol : MLCPSolution I L K J}
    (hfeas : IsMLCPFeasibleRepaired inst sol)
    (hb : ∀ i k, 0 ≤ inst.initElapsed i k) :
    IsMLCPFeasible inst sol where
  openDayBin := hfeas.openDayBin
  openNightBin := hfeas.openNightBin
  assignBin := hfeas.assignBin
  dayLocBudget := hfeas.dayLocBudget
  moDuration := hfeas.moDuration
  locOpen := hfeas.locOpen
  initCoverage i k := (hfeas.initCoverage i k).trans <|
    Finset.sum_le_sum_of_subset_of_nonneg
      (inst.repairedInitialWindow_subset_initialWindow (hb i k))
      fun p _ _ ↦ (hfeas.assignBin i p k).nonneg
  succCoverage := hfeas.succCoverage

/-- When all rolling stock units start as-good-as-new (`initElapsed i k = 0`), literal and repaired
MLCP feasibility are equivalent. -/
theorem isMLCPFeasible_iff_repaired_of_initElapsed_zero
    [Fintype L] [Fintype K] [∀ i, Fintype (J i)]
    (inst : MLCPInstance I L K J) (sol : MLCPSolution I L K J)
    (hb : ∀ i k, inst.initElapsed i k = 0) :
    IsMLCPFeasible inst sol ↔ IsMLCPFeasibleRepaired inst sol := by
  have hwin : ∀ i k, inst.repairedInitialWindow i k = inst.initialWindow i k := fun i k ↦
    inst.repairedInitialWindow_eq_initialWindow_of_zero (hb i k)
  constructor
  · intro h
    exact
      { openDayBin := h.openDayBin
        openNightBin := h.openNightBin
        assignBin := h.assignBin
        dayLocBudget := h.dayLocBudget
        moDuration := h.moDuration
        locOpen := h.locOpen
        initCoverage := fun i k ↦ by rw [hwin i k]; exact h.initCoverage i k
        succCoverage := h.succCoverage }
  · intro h
    exact
      { openDayBin := h.openDayBin
        openNightBin := h.openNightBin
        assignBin := h.assignBin
        dayLocBudget := h.dayLocBudget
        moDuration := h.moDuration
        locOpen := h.locOpen
        initCoverage := fun i k ↦ by rw [← hwin i k]; exact h.initCoverage i k
        succCoverage := h.succCoverage }

/-- Helper extracting an element with binary value `1` from a finset sum that is positive. -/
private lemma exists_eq_one_of_pos_sum {α : Type*} {s : Finset α} {f : α → ℝ}
    (hbin : ∀ a ∈ s, IsBinary (f a)) (hpos : 0 < ∑ a ∈ s, f a) :
    ∃ a ∈ s, f a = 1 := by
  by_contra hnone
  push Not at hnone
  have hzero : ∑ a ∈ s, f a = 0 :=
    Finset.sum_eq_zero fun a ha ↦ (hbin a ha).eq_zero_of_ne_one (hnone a ha)
  linarith

/-- Equivalence of the linear location-opening constraint `eq:M11-c3` on binary variables with the
logical location-availability rules (`03_MLCP.tex`, lines 36–39). -/
theorem locOpen_iff (inst : MLCPInstance I L K J) (sol : MLCPSolution I L K J)
    {i : I} {j : J i} {k : K}
    (hDayBin : IsBinary (sol.openDay (inst.loc i j)))
    (hNightBin : IsBinary (sol.openNight (inst.loc i j)))
    (hxBin : IsBinary (sol.assign i j k)) :
    (sol.assign i j k ≤
      sol.openDay (inst.loc i j) * inst.dayIndicator i j +
        sol.openNight (inst.loc i j) * (1 - inst.dayIndicator i j)) ↔
      (inst.isDaytimeMO i j → sol.openDay (inst.loc i j) = 0 → sol.assign i j k = 0) ∧
        (¬ inst.isDaytimeMO i j → sol.openNight (inst.loc i j) = 0 → sol.assign i j k = 0) := by
  constructor
  · intro hle
    refine ⟨fun hday h0 ↦ ?_, fun hnight h0 ↦ ?_⟩
    · have hd : inst.dayIndicator i j = 1 := (inst.dayIndicator_eq_one_iff i j).mpr hday
      rw [hd, h0] at hle
      exact le_antisymm (by linarith) hxBin.nonneg
    · have hd : inst.dayIndicator i j = 0 := (inst.dayIndicator_eq_zero_iff i j).mpr hnight
      rw [hd, h0] at hle
      exact le_antisymm (by linarith) hxBin.nonneg
  · rintro ⟨hdayImp, hnightImp⟩
    by_cases hday : inst.isDaytimeMO i j
    · have hd : inst.dayIndicator i j = 1 := (inst.dayIndicator_eq_one_iff i j).mpr hday
      rw [hd]
      rcases hDayBin with h0 | h1
      · rw [h0, hdayImp hday h0]; norm_num
      · rw [h1]; linarith [hxBin.le_one]
    · have hd : inst.dayIndicator i j = 0 := (inst.dayIndicator_eq_zero_iff i j).mpr hday
      rw [hd]
      rcases hNightBin with h0 | h1
      · rw [h0, hnightImp hday h0]; norm_num
      · rw [h1]; linarith [hxBin.le_one]

/-- Equivalence of the linear initial-window constraint `eq:M11-c1` with existence of an assigned
initial maintenance activity in `initialWindow i k`. -/
theorem initCoverage_iff (inst : MLCPInstance I L K J)
    (sol : MLCPSolution I L K J) (i : I) [Fintype (J i)] (k : K)
    (hxBin : ∀ p : J i, IsBinary (sol.assign i p k)) :
    (1 ≤ ∑ p ∈ inst.initialWindow i k, sol.assign i p k) ↔
      ∃ p ∈ inst.initialWindow i k, sol.assign i p k = 1 := by
  constructor
  · intro hle
    exact exists_eq_one_of_pos_sum (fun p _ ↦ hxBin p) (lt_of_lt_of_le zero_lt_one hle)
  · rintro ⟨p, hp, hp1⟩
    calc (1 : ℝ) = sol.assign i p k := hp1.symm
      _ ≤ ∑ q ∈ inst.initialWindow i k, sol.assign i q k :=
        Finset.single_le_sum (fun q _ ↦ (hxBin q).nonneg) hp

/-- Equivalence of the linear consecutive-window constraint `eq:M11-c2` with existence of a
successor maintenance activity in `nextWindow i j k` whenever `assign i j k = 1` and
`endTime i j + maxInterval k ≤ horizon`. -/
theorem succCoverage_iff (inst : MLCPInstance I L K J)
    (sol : MLCPSolution I L K J) (i : I) [Fintype (J i)] (j : J i) (k : K)
    (hxBin : ∀ p : J i, IsBinary (sol.assign i p k)) :
    (inst.endTime i j + inst.maxInterval k ≤ inst.horizon →
      sol.assign i j k ≤ ∑ p ∈ inst.nextWindow i j k, sol.assign i p k) ↔
      (sol.assign i j k = 1 → inst.endTime i j + inst.maxInterval k ≤ inst.horizon →
        ∃ p ∈ inst.nextWindow i j k, sol.assign i p k = 1) := by
  constructor
  · intro hle hx1 hhor
    have hsum := hle hhor
    rw [hx1] at hsum
    exact exists_eq_one_of_pos_sum (fun p _ ↦ hxBin p) (lt_of_lt_of_le zero_lt_one hsum)
  · intro himp hhor
    rcases hxBin j with h0 | h1
    · rw [h0]
      exact Finset.sum_nonneg fun p _ ↦ (hxBin p).nonneg
    · obtain ⟨p, hp, hp1⟩ := himp h1 hhor
      rw [h1]
      calc (1 : ℝ) = sol.assign i p k := hp1.symm
        _ ≤ ∑ q ∈ inst.nextWindow i j k, sol.assign i q k :=
          Finset.single_le_sum (fun q _ ↦ (hxBin q).nonneg) hp

/-- If `(i, j)` is a daytime MO and its location is closed during daytime (`openDay (loc i j) = 0`),
no maintenance activity can be assigned to `(i, j)`. -/
theorem IsMLCPFeasible.assign_eq_zero_of_closed_day
    [Fintype L] [Fintype K] [∀ i, Fintype (J i)]
    {inst : MLCPInstance I L K J} {sol : MLCPSolution I L K J}
    (hfeas : IsMLCPFeasible inst sol) {i : I} {j : J i}
    (hday : inst.isDaytimeMO i j) (hclosed : sol.openDay (inst.loc i j) = 0) (k : K) :
    sol.assign i j k = 0 :=
  ((locOpen_iff inst sol (hfeas.openDayBin _) (hfeas.openNightBin _)
    (hfeas.assignBin i j k)).mp (hfeas.locOpen i j k)).1 hday hclosed

/-- If `(i, j)` is a nighttime MO (`¬ isDaytimeMO i j`) and its location is closed during nighttime
(`openNight (loc i j) = 0`), no maintenance activity can be assigned to `(i, j)`. -/
theorem IsMLCPFeasible.assign_eq_zero_of_closed_night
    [Fintype L] [Fintype K] [∀ i, Fintype (J i)]
    {inst : MLCPInstance I L K J} {sol : MLCPSolution I L K J}
    (hfeas : IsMLCPFeasible inst sol) {i : I} {j : J i}
    (hnight : ¬ inst.isDaytimeMO i j) (hclosed : sol.openNight (inst.loc i j) = 0) (k : K) :
    sol.assign i j k = 0 :=
  ((locOpen_iff inst sol (hfeas.openDayBin _) (hfeas.openNightBin _)
    (hfeas.assignBin i j k)).mp (hfeas.locOpen i j k)).2 hnight hclosed

/-- Every feasible MLCP solution schedules at least one initial activity `p ∈ initialWindow i k`
with `assign i p k = 1` for each unit `i` and maintenance type `k`. -/
theorem IsMLCPFeasible.exists_mem_initialWindow_eq_one
    [Fintype L] [Fintype K] [∀ i, Fintype (J i)]
    {inst : MLCPInstance I L K J} {sol : MLCPSolution I L K J}
    (hfeas : IsMLCPFeasible inst sol) (i : I) (k : K) :
    ∃ p ∈ inst.initialWindow i k, sol.assign i p k = 1 :=
  (initCoverage_iff inst sol i k (fun p ↦ hfeas.assignBin i p k)).mp (hfeas.initCoverage i k)

/-- In any feasible MLCP solution, if `assign i j k = 1` and
`endTime i j + maxInterval k ≤ horizon`, then there exists a successor MO `p ∈ nextWindow i j k`
with `assign i p k = 1`. -/
theorem IsMLCPFeasible.exists_mem_nextWindow_eq_one
    [Fintype L] [Fintype K] [∀ i, Fintype (J i)]
    {inst : MLCPInstance I L K J} {sol : MLCPSolution I L K J}
    (hfeas : IsMLCPFeasible inst sol) {i : I} {j : J i} {k : K}
    (hx : sol.assign i j k = 1) (hhor : inst.endTime i j + inst.maxInterval k ≤ inst.horizon) :
    ∃ p ∈ inst.nextWindow i j k, sol.assign i p k = 1 :=
  (succCoverage_iff inst sol i j k (fun p ↦ hfeas.assignBin i p k)).mp
    (hfeas.succCoverage i j k) hx hhor

/-- Combinatorial interpretation of the daytime location budget: the cardinality of the set of
locations opened during daytime is at most `inst.maxDayLocs`. -/
theorem IsMLCPFeasible.card_openDay_le
    [Fintype L] [Fintype K] [∀ i, Fintype (J i)]
    {inst : MLCPInstance I L K J} {sol : MLCPSolution I L K J}
    (hfeas : IsMLCPFeasible inst sol) :
    (@Finset.filter L (fun l ↦ sol.openDay l = 1)
      (fun _ ↦ Classical.propDecidable _) Finset.univ).card ≤ inst.maxDayLocs := by
  let s := @Finset.filter L (fun l ↦ sol.openDay l = 1)
    (fun _ ↦ Classical.propDecidable _) Finset.univ
  have hcard : (s.card : ℝ) = ∑ l : L, sol.openDay l := by
    have hsub : ∑ l ∈ s, sol.openDay l = ∑ l : L, sol.openDay l := by
      refine Finset.sum_subset (Finset.filter_subset _ _) fun l _ hnot ↦ ?_
      simp only [s, Finset.mem_filter, Finset.mem_univ, true_and] at hnot
      exact (hfeas.openDayBin l).eq_zero_of_ne_one hnot
    have hones : ∑ l ∈ s, sol.openDay l = (s.card : ℝ) := by
      rw [Finset.sum_congr rfl fun l hl ↦ (Finset.mem_filter.mp hl).2]
      simp [Finset.sum_const, s]
    exact hones.symm.trans hsub
  have hle : (s.card : ℝ) ≤ (inst.maxDayLocs : ℝ) := hcard ▸ hfeas.dayLocBudget
  exact_mod_cast hle

/-- All-nighttime regime: if no locations are opened during daytime (`openDay = 0`), all locations
are opened during nighttime (`openNight = 1`), every assigned activity occurs during a nighttime MO
(`¬ isDaytimeMO i j`), and the MO duration and maintenance interval constraints hold, then the
solution is MLCP-feasible with zero daytime locations opened and objective value `(1 + eps)` times
the total number of assigned activities. -/
theorem IsMLCPFeasible.all_nighttime_feasible_bound
    [Fintype I] [Fintype L] [Fintype K] [∀ i, Fintype (J i)]
    (inst : MLCPInstance I L K J) (assign : ∀ i, J i → K → ℝ)
    (hBin : ∀ i j k, IsBinary (assign i j k))
    (hNightOnly : ∀ i j k, assign i j k = 1 → ¬ inst.isDaytimeMO i j)
    (hDur : ∀ i j, ∑ k : K, assign i j k * inst.dur k ≤ inst.endTime i j - inst.startTime i j)
    (hInit : ∀ i k, 1 ≤ ∑ p ∈ inst.initialWindow i k, assign i p k)
    (hSucc : ∀ i j k, inst.endTime i j + inst.maxInterval k ≤ inst.horizon →
      assign i j k ≤ ∑ p ∈ inst.nextWindow i j k, assign i p k) :
    let sol : MLCPSolution I L K J :=
      { openDay := fun _ ↦ 0
        openNight := fun _ ↦ 1
        assign := assign }
    IsMLCPFeasible inst sol ∧
      mlcpObjective inst sol =
        (1 + inst.eps) * ∑ i : I, ∑ j : J i, ∑ k : K, assign i j k := by
  intro sol
  refine ⟨?_, ?_⟩
  · refine
      { openDayBin := fun _ ↦ isBinary_zero
        openNightBin := fun _ ↦ isBinary_one
        assignBin := hBin
        dayLocBudget := by simp [sol]
        moDuration := hDur
        locOpen := fun i j k ↦ ?_
        initCoverage := hInit
        succCoverage := hSucc }
    rcases hBin i j k with h0 | h1
    · simp [sol, h0, inst.one_sub_dayIndicator_nonneg i j]
    · have hd0 : inst.dayIndicator i j = 0 :=
        (inst.dayIndicator_eq_zero_iff i j).mpr (hNightOnly i j k h1)
      simp [sol, h1, hd0]
  · rw [mlcpObjective_eq_weighted_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rcases hBin i j k with h0 | h1
    · simp [sol, h0]
    · have hd0 : inst.dayIndicator i j = 0 :=
        (inst.dayIndicator_eq_zero_iff i j).mpr (hNightOnly i j k h1)
      simp [sol, h1, hd0]

end FeasibilityAndObjective

/-! ### 4. Initial-window statement discrepancy counterexample and non-vacuity witness -/

section CounterexampleAndWitness

/-- Concrete statement-discrepancy witness separating `IsMLCPFeasible` and
`IsMLCPFeasibleRepaired`: for `maxInterval = 24`, `initElapsed = 12` (previous maintenance at
`t = -12`), `horizon = 48`, and a single nighttime MO on `[30, 31]`, scheduling maintenance at
`t = 30` satisfies `IsMLCPFeasible` (`30 ≤ 24 + 12`), even though `30 - (-12) = 42 > 24` exceeds
`maxInterval` (`¬ IsMLCPFeasibleRepaired`). -/
theorem exists_mlcp_initialWindow_erratum :
    ∃ (inst : MLCPInstance (Fin 1) (Fin 1) (Fin 1) (fun _ ↦ Fin 1))
      (sol : MLCPSolution (Fin 1) (Fin 1) (Fin 1) (fun _ ↦ Fin 1)),
      0 < inst.initElapsed 0 0 ∧
      IsMLCPFeasible inst sol ∧
      ¬ IsMLCPFeasibleRepaired inst sol ∧
      inst.maxInterval 0 < inst.startTime 0 0 + inst.initElapsed 0 0 := by
  let inst : MLCPInstance (Fin 1) (Fin 1) (Fin 1) (fun _ ↦ Fin 1) :=
    { horizon := 48
      loc := fun _ _ ↦ 0
      startTime := fun _ _ ↦ 30
      endTime := fun _ _ ↦ 31
      δD := MLCPInstance.defaultDayStart
      δN := MLCPInstance.defaultNightStart
      dur := fun _ ↦ 1 / 2
      maxInterval := fun _ ↦ 24
      initElapsed := fun _ _ ↦ 12
      maxDayLocs := 1
      eps := 1 / 1000
      hHorizonPos := by norm_num
      hWindow := fun _ _ ↦ by norm_num
      hShift := MLCPInstance.defaultShift_valid
      hDurPos := fun _ ↦ by norm_num
      hMaxIntPos := fun _ ↦ by norm_num
      hEpsPos := by norm_num }
  let sol : MLCPSolution (Fin 1) (Fin 1) (Fin 1) (fun _ ↦ Fin 1) :=
    { openDay := fun _ ↦ 1
      openNight := fun _ ↦ 1
      assign := fun _ _ _ ↦ 1 }
  refine ⟨inst, sol, by norm_num [inst], ?_, ?_, by norm_num [inst]⟩
  · refine
      { openDayBin := fun _ ↦ isBinary_one
        openNightBin := fun _ ↦ isBinary_one
        assignBin := fun _ _ _ ↦ isBinary_one
        dayLocBudget := by simp [sol, inst]
        moDuration := fun i j ↦ by simp [sol, inst]; norm_num
        locOpen := fun i j k ↦ by simp [sol]
        initCoverage := fun i k ↦ ?_
        succCoverage := fun i j k hhor ↦ by simp [inst] at hhor; linarith }
    fin_cases i
    fin_cases k
    have hmem : (0 : Fin 1) ∈ inst.initialWindow 0 0 := by
      rw [MLCPInstance.mem_initialWindow_iff]
      norm_num [inst]
    have hle : sol.assign 0 0 0 ≤ ∑ p ∈ inst.initialWindow 0 0, sol.assign 0 p 0 :=
      Finset.single_le_sum (f := fun p ↦ sol.assign 0 p 0) (fun p _ ↦ by simp [sol]) hmem
    simpa [sol] using hle
  · intro hrep
    have hcov := hrep.initCoverage 0 0
    have hempty : inst.repairedInitialWindow 0 0 = ∅ := by
      ext p
      fin_cases p
      simp [inst]
      norm_num
    rw [hempty, Finset.sum_empty] at hcov
    linarith

/-- Concrete 2-unit, 2-location, 2-maintenance-type (type A: duration `0.5` h, interval `24` h;
type B: duration `1.0` h, interval `48` h) MLCP benchmark instance over the `168`-hour (`7`-day)
planning horizon with `δD = 7`, `δN = 19`, `maxDayLocs = 1`, `eps = 0.001`, `initElapsed = 0`, and
`3` MOs per unit (combining daytime and nighttime MOs across both locations), together with a
feasible solution satisfying both `IsMLCPFeasible` and `IsMLCPFeasibleRepaired` and achieving exact
objective value `4012 / 1000` (`4` nighttime activities out of `12` total activities). -/
theorem exists_nontrivial_mlcp_feasible :
    ∃ (inst : MLCPInstance (Fin 2) (Fin 2) (Fin 2) (fun _ ↦ Fin 3))
      (sol : MLCPSolution (Fin 2) (Fin 2) (Fin 2) (fun _ ↦ Fin 3)),
      inst.horizon = 168 ∧
      inst.maxDayLocs = 1 ∧
      IsMLCPFeasible inst sol ∧
      IsMLCPFeasibleRepaired inst sol ∧
      mlcpObjective inst sol = 4012 / 1000 := by
  -- Unit 0: MO 0 at loc 0 on [22, 122] (endTime = 122 = 2 + 24*5, nighttime),
  --         MO 1 at loc 0 on [130, 134] (endTime = 134 = 14 + 24*5, daytime),
  --         MO 2 at loc 0 on [154, 158] (endTime = 158 = 14 + 24*6, daytime).
  -- Unit 1: MO 0 at loc 1 on [20, 122] (endTime = 122 = 2 + 24*5, nighttime),
  --         MO 1 at loc 0 on [132, 136] (endTime = 136 = 16 + 24*5, daytime),
  --         MO 2 at loc 0 on [156, 160] (endTime = 160 = 16 + 24*6, daytime).
  -- Loc 0 is open day & night; Loc 1 is closed day, open night (respecting maxDayLocs = 1).
  -- Both maintenance types (A: dur = 1/2, interval = 24; B: dur = 1, interval = 48) are performed
  -- at every MO, giving 4 nighttime activities (MO 0 on both units) and 8 daytime activities.
  let startFn : Fin 2 → Fin 3 → ℝ := fun i j ↦
    if i = 0 then
      (if j = 0 then 22 else if j = 1 then 130 else 154)
    else
      (if j = 0 then 20 else if j = 1 then 132 else 156)
  let endFn : Fin 2 → Fin 3 → ℝ := fun i j ↦
    if j = 0 then 122 else startFn i j + 4
  let locFn : Fin 2 → Fin 3 → Fin 2 := fun i j ↦
    if i = 1 ∧ j = 0 then 1 else 0
  let inst : MLCPInstance (Fin 2) (Fin 2) (Fin 2) (fun _ ↦ Fin 3) :=
    { horizon := 168
      loc := locFn
      startTime := startFn
      endTime := endFn
      δD := MLCPInstance.defaultDayStart
      δN := MLCPInstance.defaultNightStart
      dur := fun k ↦ if k = 0 then 1 / 2 else 1
      maxInterval := fun k ↦ if k = 0 then 24 else 48
      initElapsed := fun _ _ ↦ 0
      maxDayLocs := 1
      eps := 1 / 1000
      hHorizonPos := by norm_num
      hWindow := fun i j ↦ by
        fin_cases i <;> fin_cases j <;> simp [startFn, endFn] <;> norm_num
      hShift := MLCPInstance.defaultShift_valid
      hDurPos := fun k ↦ by fin_cases k <;> norm_num
      hMaxIntPos := fun k ↦ by fin_cases k <;> norm_num
      hEpsPos := by norm_num }
  let sol : MLCPSolution (Fin 2) (Fin 2) (Fin 2) (fun _ ↦ Fin 3) :=
    { openDay := fun l ↦ if l = 0 then 1 else 0
      openNight := fun _ ↦ 1
      assign := fun _ _ _ ↦ 1 }
  have hd0 : ∀ i : Fin 2, inst.dayIndicator i 0 = 0 := fun i ↦ by
    rw [MLCPInstance.dayIndicator_eq_zero_iff, MLCPInstance.isDaytimeMO_iff]
    have he : inst.endTime i 0 = 2 + 24 * (5 : ℤ) := by norm_num [inst, endFn]
    have hm : mod24 (inst.endTime i 0) = 2 := by
      rw [he, mod24_add_24_mul_int]
      exact mod24_eq_of_mem_Ico ⟨by norm_num, by norm_num⟩
    rw [hm]
    norm_num [inst, MLCPInstance.defaultDayStart, MLCPInstance.defaultNightStart]
  have hd01 : inst.dayIndicator 0 1 = 1 := by
    rw [MLCPInstance.dayIndicator_eq_one_iff, MLCPInstance.isDaytimeMO_iff]
    have he : inst.endTime 0 1 = 14 + 24 * (5 : ℤ) := by norm_num [inst, endFn, startFn]
    have hm : mod24 (inst.endTime 0 1) = 14 := by
      rw [he, mod24_add_24_mul_int]
      exact mod24_eq_of_mem_Ico ⟨by norm_num, by norm_num⟩
    rw [hm]
    norm_num [inst, MLCPInstance.defaultDayStart, MLCPInstance.defaultNightStart]
  have hd02 : inst.dayIndicator 0 2 = 1 := by
    rw [MLCPInstance.dayIndicator_eq_one_iff, MLCPInstance.isDaytimeMO_iff]
    have he : inst.endTime 0 2 = 14 + 24 * (6 : ℤ) := by norm_num [inst, endFn, startFn]
    have hm : mod24 (inst.endTime 0 2) = 14 := by
      rw [he, mod24_add_24_mul_int]
      exact mod24_eq_of_mem_Ico ⟨by norm_num, by norm_num⟩
    rw [hm]
    norm_num [inst, MLCPInstance.defaultDayStart, MLCPInstance.defaultNightStart]
  have hd11 : inst.dayIndicator 1 1 = 1 := by
    rw [MLCPInstance.dayIndicator_eq_one_iff, MLCPInstance.isDaytimeMO_iff]
    have he : inst.endTime 1 1 = 16 + 24 * (5 : ℤ) := by norm_num [inst, endFn, startFn]
    have hm : mod24 (inst.endTime 1 1) = 16 := by
      rw [he, mod24_add_24_mul_int]
      exact mod24_eq_of_mem_Ico ⟨by norm_num, by norm_num⟩
    rw [hm]
    norm_num [inst, MLCPInstance.defaultDayStart, MLCPInstance.defaultNightStart]
  have hd12 : inst.dayIndicator 1 2 = 1 := by
    rw [MLCPInstance.dayIndicator_eq_one_iff, MLCPInstance.isDaytimeMO_iff]
    have he : inst.endTime 1 2 = 16 + 24 * (6 : ℤ) := by norm_num [inst, endFn, startFn]
    have hm : mod24 (inst.endTime 1 2) = 16 := by
      rw [he, mod24_add_24_mul_int]
      exact mod24_eq_of_mem_Ico ⟨by norm_num, by norm_num⟩
    rw [hm]
    norm_num [inst, MLCPInstance.defaultDayStart, MLCPInstance.defaultNightStart]
  have hfeas : IsMLCPFeasible inst sol := by
    refine
      { openDayBin := fun _ ↦ isBinary_ite _
        openNightBin := fun _ ↦ isBinary_one
        assignBin := fun _ _ _ ↦ isBinary_one
        dayLocBudget := by simp [sol, inst]
        moDuration := fun i j ↦ by
          fin_cases i <;> fin_cases j <;>
            simp [Fin.sum_univ_two, sol, inst, startFn, endFn] <;> norm_num
        locOpen := fun i j k ↦ ?_
        initCoverage := fun i k ↦ ?_
        succCoverage := fun i j k hhor ↦ ?_ }
    · fin_cases i <;> fin_cases j <;> dsimp
      · rw [hd0 0]; simp [sol, inst, locFn]
      · rw [hd01]; simp [sol, inst, locFn]
      · rw [hd02]; simp [sol, inst, locFn]
      · rw [hd0 1]; simp [sol, inst, locFn]
      · rw [hd11]; simp [sol, inst, locFn]
      · rw [hd12]; simp [sol, inst, locFn]
    · have hmem : (0 : Fin 3) ∈ inst.initialWindow i k := by
        rw [MLCPInstance.mem_initialWindow_iff]
        fin_cases i <;> fin_cases k <;> simp [inst, startFn] <;> norm_num
      have hle : sol.assign i 0 k ≤ ∑ p ∈ inst.initialWindow i k, sol.assign i p k :=
        Finset.single_le_sum (f := fun p ↦ sol.assign i p k)
          (fun _ _ ↦ zero_le_one) hmem
      simpa [sol] using hle
    · fin_cases j
      · have hmem : (1 : Fin 3) ∈ inst.nextWindow i 0 k := by
          rw [MLCPInstance.mem_nextWindow_iff]
          fin_cases i <;> fin_cases k <;> simp [inst, startFn, endFn] <;> norm_num
        have hle : sol.assign i 1 k ≤ ∑ p ∈ inst.nextWindow i 0 k, sol.assign i p k :=
          Finset.single_le_sum (f := fun p ↦ sol.assign i p k)
            (fun _ _ ↦ zero_le_one) hmem
        simpa [sol] using hle
      · fin_cases k
        · have hmem : (2 : Fin 3) ∈ inst.nextWindow i 1 0 := by
            rw [MLCPInstance.mem_nextWindow_iff]
            fin_cases i <;> simp [inst, startFn, endFn] <;> norm_num
          have hle : sol.assign i 2 0 ≤ ∑ p ∈ inst.nextWindow i 1 0, sol.assign i p 0 :=
            Finset.single_le_sum (f := fun p ↦ sol.assign i p 0)
              (fun _ _ ↦ zero_le_one) hmem
          simpa [sol] using hle
        · fin_cases i <;> simp [inst, startFn, endFn] at hhor <;> linarith
      · fin_cases i <;> fin_cases k <;> simp [inst, startFn, endFn] at hhor <;> linarith
  have hrep : IsMLCPFeasibleRepaired inst sol :=
    (isMLCPFeasible_iff_repaired_of_initElapsed_zero inst sol (fun _ _ ↦ rfl)).mp hfeas
  have hobj : mlcpObjective inst sol = 4012 / 1000 := by
    rw [mlcpObjective_eq_weighted_sum]
    simp only [Fin.sum_univ_two, Fin.sum_univ_three, hd0 0, hd0 1, hd01, hd02, hd11, hd12]
    simp [sol, inst]
    norm_num
  exact ⟨inst, sol, rfl, rfl, hfeas, hrep, hobj⟩

end CounterexampleAndWitness

end Papers.arxiv_2103_00454

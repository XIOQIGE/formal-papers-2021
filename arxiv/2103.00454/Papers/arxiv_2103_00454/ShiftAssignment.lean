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

public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Fintype.Sigma
public import Papers.arxiv_2103_00454.APP
public import Papers.arxiv_2103_00454.MLCP

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Shift Assignment, Release-Deadline Clamping, and APP Job Extraction

This module formalizes the interface from Maintenance Location Choice Problem (MLCP) solutions to
per-shift Activity Planning Problem (APP) instances under standard Lean axioms. Each day is
partitioned into a daytime shift window and a nighttime shift window at every maintenance location;
each maintenance opportunity (MO) is assigned to a unique `(location, window, refDay)` shift,
nonempty sets of assigned maintenance activities are grouped into uninterrupted maintenance jobs,
and release and deadline times are clamped to the target shift subject to preserving feasibility
within the underlying MO window.

## Main declarations

- **Maintenance shifts**: `Papers.arxiv_2103_00454.ShiftWindow`,
  `Papers.arxiv_2103_00454.MaintenanceShift`,
  `Papers.arxiv_2103_00454.MLCPInstance.shiftStart`,
  `Papers.arxiv_2103_00454.MLCPInstance.shiftEnd`,
  `Papers.arxiv_2103_00454.MLCPInstance.shiftLength`,
  `Papers.arxiv_2103_00454.MLCPInstance.shiftLength_pos`,
  `Papers.arxiv_2103_00454.MLCPInstance.shiftLength_eq_12_of_default`,
  `Papers.arxiv_2103_00454.MLCPInstance.shiftStart_nonneg_of_refDay_nonneg`.
- **MO-to-shift assignment and Figure 1 verification**:
  `Papers.arxiv_2103_00454.MLCPInstance.moRefDay`,
  `Papers.arxiv_2103_00454.MLCPInstance.moShift`,
  `Papers.arxiv_2103_00454.MLCPInstance.endTime_lt_shiftEnd`,
  `Papers.arxiv_2103_00454.MLCPInstance.shiftStart_le_endTime_of_daytime`,
  `Papers.arxiv_2103_00454.MLCPInstance.daytimeMO_contained_of_shiftStart_le`,
  `Papers.arxiv_2103_00454.exists_daytimeMO_not_contained_in_dayShift`,
  `Papers.arxiv_2103_00454.MLCPInstance.moShift_four_mo_example`,
  `Papers.arxiv_2103_00454.exists_four_mo_shift_example`.
- **Release and deadline clamping and right-aligned sub-intervals**:
  `Papers.arxiv_2103_00454.clampedRelease`,
  `Papers.arxiv_2103_00454.clampedDeadline`,
  `Papers.arxiv_2103_00454.clampedRelease_eq_max_min`,
  `Papers.arxiv_2103_00454.clampedDeadline_eq_min_max`,
  `Papers.arxiv_2103_00454.MLCPInstance.moJobRelease`,
  `Papers.arxiv_2103_00454.MLCPInstance.moJobDeadline`,
  `Papers.arxiv_2103_00454.MLCPInstance.moJobDeadline_eq_endTime`,
  `Papers.arxiv_2103_00454.MLCPInstance.startTime_le_moJobRelease`,
  `Papers.arxiv_2103_00454.MLCPInstance.moJobRelease_add_dur_le_moJobDeadline`,
  `Papers.arxiv_2103_00454.MLCPInstance.isInTimeWindow_add_sub_of_le_dur`,
  `Papers.arxiv_2103_00454.MLCPInstance.exists_subinterval_of_le_dur`.
- **Maintenance job descriptors and per-shift APP extraction**:
  `Papers.arxiv_2103_00454.MaintJob`,
  `Papers.arxiv_2103_00454.MLCPInstance.jobDuration`,
  `Papers.arxiv_2103_00454.IsValidJobSet`,
  `Papers.arxiv_2103_00454.MLCPInstance.jobSetAPPInstance`,
  `Papers.arxiv_2103_00454.APPFeasible.mono_jobSet`,
  `Papers.arxiv_2103_00454.APPFeasible.of_jobSet_dominates`,
  `Papers.arxiv_2103_00454.MLCPSolution.assignedActs`,
  `Papers.arxiv_2103_00454.shiftMaintJobs`,
  `Papers.arxiv_2103_00454.mem_shiftMaintJobs_iff`,
  `Papers.arxiv_2103_00454.eq_of_mem_shiftMaintJobs`,
  `Papers.arxiv_2103_00454.isValidJobSet_shiftMaintJobs`,
  `Papers.arxiv_2103_00454.shiftAPPInstance`,
  `Papers.arxiv_2103_00454.appFeasible_shiftAPPInstance_iff_milp_of_daytime`,
  `Papers.arxiv_2103_00454.appMinTeams_shiftAPPInstance_eq_coe_iff_milp_of_daytime`,
  `Papers.arxiv_2103_00454.exists_daytime_shift_app_milp_witness`.

## Source correspondence

Corresponds to `04_APP.tex` (``,
``, `arXiv:2103.00454v1`) and
`05_MSLCP.tex` (``):

- Maintenance shifts (`04_APP.tex`, lines 56–60): `ShiftWindow`, `MaintenanceShift`,
  `MLCPInstance.shiftStart`, `MLCPInstance.shiftEnd`, `MLCPInstance.shiftLength`.
- Assignment of MOs to shifts and Figure 1 (`04_APP.tex`, lines 61–77,
  ``): `MLCPInstance.moRefDay`, `MLCPInstance.moShift`,
  `MLCPInstance.endTime_lt_shiftEnd`, `MLCPInstance.daytimeMO_contained_of_shiftStart_le`,
  `MLCPInstance.moShift_four_mo_example`.
- Release and deadline clamping rules (`04_APP.tex`, lines 80–97): `clampedRelease`,
  `clampedDeadline`, `MLCPInstance.moJobRelease`, `MLCPInstance.moJobDeadline`,
  `MLCPInstance.moJobDeadline_eq_endTime`, `MLCPInstance.exists_subinterval_of_le_dur`.
- Maintenance job tuples `(i, j, K)`, per-shift job sets $Q_\rho(s)$, and daytime moment bound
  `` (`04_APP.tex`, lines 30–33 and 43–46; `05_MSLCP.tex`, lines 43
  and 51): `MaintJob`, `MLCPInstance.jobDuration`, `IsValidJobSet`,
  `MLCPInstance.jobSetAPPInstance`, `MLCPSolution.assignedActs`, `shiftMaintJobs`,
  `shiftAPPInstance`, `appFeasible_shiftAPPInstance_iff_milp_of_daytime`.

## Formalization Notes

1. **Daytime MO start-time containment (`04_APP.tex`, line 63, `arXiv:2103.00454v1`)**: Line 63
   states that if an MO is classified as a daytime MO, then by the definition of daytime MOs the
   entire MO is contained within the daytime time window. In `03_MLCP.tex` (lines 18–23), however,
   the daytime indicator $d_{ij} = 1$ (`MLCPInstance.isDaytimeMO`) constrains only the modulo-24
   end time $\delta^D \le e_{ij} \bmod 24 < \delta^N$ without constraining the start time $s_{ij}$.
   An MO starting before $\delta^D$ and ending in $[\delta^D, \delta^N)$ (such as $[6, 8]$ when
   $\delta^D = 7, \delta^N = 19$) satisfies `isDaytimeMO` even though its start precedes the
   daytime shift start (`exists_daytimeMO_not_contained_in_dayShift`). The upper bound
   `endTime i j < shiftEnd (moShift i j)` holds unconditionally
   (`MLCPInstance.endTime_lt_shiftEnd`), and full containment holds whenever
   `shiftStart (moShift i j) ≤ startTime i j` (`MLCPInstance.daytimeMO_contained_of_shiftStart_le`).
2. **Unclipped nighttime deadline wording (`04_APP.tex`, line 94, `arXiv:2103.00454v1`)**: In the
   second bullet of the deadline rules (`t_q`), the text writes that when a nighttime MO ends
   before the end of the maintenance shift, "the release time of the maintenance job is equal to
   the start of the MO" — a wording slip from line 87 for "the deadline time of the maintenance
   job is equal to the end of the MO", symmetric to line 92 and formalized as the unclipped branch
   `e ≤ S_end` of `clampedDeadline` (`MLCPInstance.moJobDeadline_eq_endTime`).
-/

public section

namespace Papers.arxiv_2103_00454

open Optimization (IsBinary)
open Scheduling (IsInTimeWindow)

/-! ### 1. Maintenance shifts and shift intervals -/

section Shifts

/-- Daily maintenance shift time window (`04_APP.tex`, lines 56–60): daytime (`[δD, δN)`) or
nighttime (`[δN, 24 + δD)`). -/
inductive ShiftWindow where
  /-- Daytime maintenance shift window from `δD` to `δN` on the reference day. -/
  | daytime
  /-- Nighttime maintenance shift window from `δN` on the reference day to `δD` on the next day. -/
  | nighttime
  deriving DecidableEq, Repr

/-- Finite enumeration of the two daily shift windows (`daytime` and `nighttime`). -/
instance instFintypeShiftWindow : Fintype ShiftWindow where
  elems := {.daytime, .nighttime}
  complete w := by cases w <;> simp

@[simp, grind =]
lemma card_shiftWindow : Fintype.card ShiftWindow = 2 := by rfl

/-- A unique maintenance shift (`04_APP.tex`, lines 58–60), characterized by a maintenance location
`loc : L`, a time window `window : ShiftWindow`, and an integer reference day `refDay : ℤ` (the day
on which the shift starts). -/
@[ext]
structure MaintenanceShift (L : Type*) where
  /-- Maintenance location where the shift takes place. -/
  loc : L
  /-- Daily shift window (`daytime` or `nighttime`). -/
  window : ShiftWindow
  /-- Integer reference day on which the shift starts. -/
  refDay : ℤ

/-- Decidable equality on `MaintenanceShift L` whenever `L` has decidable equality. -/
instance instDecidableEqMaintenanceShift {L : Type*} [DecidableEq L] :
    DecidableEq (MaintenanceShift L) :=
  fun s₁ s₂ ↦
    if h : s₁.loc = s₂.loc ∧ s₁.window = s₂.window ∧ s₁.refDay = s₂.refDay then
      isTrue (MaintenanceShift.ext h.1 h.2.1 h.2.2)
    else
      isFalse fun heq ↦ h ⟨heq ▸ rfl, heq ▸ rfl, heq ▸ rfl⟩

namespace MLCPInstance

variable {I L K : Type*} {J : I → Type*} (inst : MLCPInstance I L K J)

/-- Start timestamp (in hours) of maintenance shift `s`: `24 * s.refDay + δD` for a daytime shift
and `24 * s.refDay + δN` for a nighttime shift. -/
def shiftStart (s : MaintenanceShift L) : ℝ :=
  match s.window with
  | .daytime => 24 * (s.refDay : ℝ) + inst.δD
  | .nighttime => 24 * (s.refDay : ℝ) + inst.δN

lemma shiftStart_def (s : MaintenanceShift L) :
    inst.shiftStart s =
      match s.window with
      | .daytime => 24 * (s.refDay : ℝ) + inst.δD
      | .nighttime => 24 * (s.refDay : ℝ) + inst.δN := by rfl

/-- End timestamp (in hours) of maintenance shift `s`: `24 * s.refDay + δN` for a daytime shift and
`24 * (s.refDay + 1 : ℤ) + δD` for a nighttime shift. -/
def shiftEnd (s : MaintenanceShift L) : ℝ :=
  match s.window with
  | .daytime => 24 * (s.refDay : ℝ) + inst.δN
  | .nighttime => 24 * ((s.refDay + 1 : ℤ) : ℝ) + inst.δD

lemma shiftEnd_def (s : MaintenanceShift L) :
    inst.shiftEnd s =
      match s.window with
      | .daytime => 24 * (s.refDay : ℝ) + inst.δN
      | .nighttime => 24 * ((s.refDay + 1 : ℤ) : ℝ) + inst.δD := by rfl

/-- Duration (in hours) `shiftEnd s - shiftStart s` of maintenance shift `s`. -/
def shiftLength (s : MaintenanceShift L) : ℝ :=
  inst.shiftEnd s - inst.shiftStart s

lemma shiftLength_def (s : MaintenanceShift L) :
    inst.shiftLength s = inst.shiftEnd s - inst.shiftStart s := by rfl

@[simp, grind =]
lemma shiftStart_mk_daytime (l : L) (n : ℤ) :
    inst.shiftStart ⟨l, .daytime, n⟩ = 24 * (n : ℝ) + inst.δD := by rfl

@[simp, grind =]
lemma shiftStart_mk_nighttime (l : L) (n : ℤ) :
    inst.shiftStart ⟨l, .nighttime, n⟩ = 24 * (n : ℝ) + inst.δN := by rfl

@[simp, grind =]
lemma shiftEnd_mk_daytime (l : L) (n : ℤ) :
    inst.shiftEnd ⟨l, .daytime, n⟩ = 24 * (n : ℝ) + inst.δN := by rfl

@[simp, grind =]
lemma shiftEnd_mk_nighttime (l : L) (n : ℤ) :
    inst.shiftEnd ⟨l, .nighttime, n⟩ = 24 * ((n + 1 : ℤ) : ℝ) + inst.δD := by rfl

lemma shiftStart_of_daytime {s : MaintenanceShift L} (hw : s.window = .daytime) :
    inst.shiftStart s = 24 * (s.refDay : ℝ) + inst.δD := by
  cases s; simp_all [shiftStart_def]

lemma shiftStart_of_nighttime {s : MaintenanceShift L} (hw : s.window = .nighttime) :
    inst.shiftStart s = 24 * (s.refDay : ℝ) + inst.δN := by
  cases s; simp_all [shiftStart_def]

lemma shiftEnd_of_daytime {s : MaintenanceShift L} (hw : s.window = .daytime) :
    inst.shiftEnd s = 24 * (s.refDay : ℝ) + inst.δN := by
  cases s; simp_all [shiftEnd_def]

lemma shiftEnd_of_nighttime {s : MaintenanceShift L} (hw : s.window = .nighttime) :
    inst.shiftEnd s = 24 * ((s.refDay + 1 : ℤ) : ℝ) + inst.δD := by
  cases s; simp_all [shiftEnd_def]

/-- Every daytime shift has length `δN - δD`. -/
theorem shiftLength_of_daytime {s : MaintenanceShift L} (hw : s.window = .daytime) :
    inst.shiftLength s = inst.δN - inst.δD := by
  rw [shiftLength_def, inst.shiftEnd_of_daytime hw, inst.shiftStart_of_daytime hw]
  ring

/-- Every nighttime shift has length `24 - (δN - δD)`. -/
theorem shiftLength_of_nighttime {s : MaintenanceShift L} (hw : s.window = .nighttime) :
    inst.shiftLength s = 24 - (inst.δN - inst.δD) := by
  rw [shiftLength_def, inst.shiftEnd_of_nighttime hw, inst.shiftStart_of_nighttime hw]
  push_cast
  ring

@[simp, grind =]
lemma shiftLength_mk_daytime (l : L) (n : ℤ) :
    inst.shiftLength ⟨l, .daytime, n⟩ = inst.δN - inst.δD :=
  inst.shiftLength_of_daytime rfl

@[simp, grind =]
lemma shiftLength_mk_nighttime (l : L) (n : ℤ) :
    inst.shiftLength ⟨l, .nighttime, n⟩ = 24 - (inst.δN - inst.δD) :=
  inst.shiftLength_of_nighttime rfl

/-- Every maintenance shift has strictly positive duration (`0 < shiftLength s`). -/
theorem shiftLength_pos (s : MaintenanceShift L) : 0 < inst.shiftLength s := by
  rcases inst.hShift with ⟨hD0, hDN, hN24⟩
  cases hw : s.window
  · rw [inst.shiftLength_of_daytime hw]
    linarith
  · rw [inst.shiftLength_of_nighttime hw]
    linarith

/-- Every maintenance shift starts strictly before it ends. -/
theorem shiftStart_lt_shiftEnd (s : MaintenanceShift L) :
    inst.shiftStart s < inst.shiftEnd s := by
  have hpos := inst.shiftLength_pos s
  rw [shiftLength_def] at hpos
  linarith

/-- Under the default daily split `δD = 7` and `δN = 19` (`04_APP.tex`, line 57), both daytime and
nighttime shifts have duration `12` hours. -/
theorem shiftLength_eq_12_of_default (hD : inst.δD = defaultDayStart)
    (hN : inst.δN = defaultNightStart) (s : MaintenanceShift L) :
    inst.shiftLength s = 12 := by
  have hD7 : defaultDayStart = 7 := rfl
  have hN19 : defaultNightStart = 19 := rfl
  cases hw : s.window
  · rw [inst.shiftLength_of_daytime hw, hD, hN, hD7, hN19]
    norm_num
  · rw [inst.shiftLength_of_nighttime hw, hD, hN, hD7, hN19]
    norm_num

/-- Any maintenance shift starting on a nonnegative reference day (`0 ≤ s.refDay`) has a
nonnegative start timestamp (`0 ≤ shiftStart s`). -/
theorem shiftStart_nonneg_of_refDay_nonneg {s : MaintenanceShift L} (hn : 0 ≤ s.refDay) :
    0 ≤ inst.shiftStart s := by
  have hnR : (0 : ℝ) ≤ (s.refDay : ℝ) := by exact_mod_cast hn
  rcases inst.hShift with ⟨hD0, hDN, _⟩
  cases hw : s.window
  · rw [inst.shiftStart_of_daytime hw]
    linarith
  · rw [inst.shiftStart_of_nighttime hw]
    linarith

end MLCPInstance

end Shifts

/-! ### 2. Assignment of maintenance opportunities to shifts -/

section ShiftAssignment

namespace MLCPInstance

section GeneralMO

variable {I L K : Type*} {J : I → Type*} (inst : MLCPInstance I L K J)

/-- Reference day assigned to maintenance opportunity `(i, j)` (`04_APP.tex`, lines 61–66):
- For a daytime MO (`isDaytimeMO i j`), `⌊endTime i j / 24⌋`.
- For a nighttime MO (`¬ isDaytimeMO i j`), `⌊endTime i j / 24⌋ - 1` when
  `mod24 (endTime i j) < δN`, and `⌊endTime i j / 24⌋` when `δN ≤ mod24 (endTime i j)`. -/
noncomputable def moRefDay (i : I) (j : J i) : ℤ :=
  @ite ℤ (inst.isDaytimeMO i j) (Classical.propDecidable _)
    ⌊inst.endTime i j / 24⌋
    (@ite ℤ (mod24 (inst.endTime i j) < inst.δN) (Classical.propDecidable _)
      (⌊inst.endTime i j / 24⌋ - 1)
      ⌊inst.endTime i j / 24⌋)

lemma moRefDay_def (i : I) (j : J i) :
    inst.moRefDay i j =
      @ite ℤ (inst.isDaytimeMO i j) (Classical.propDecidable _)
        ⌊inst.endTime i j / 24⌋
        (@ite ℤ (mod24 (inst.endTime i j) < inst.δN) (Classical.propDecidable _)
          (⌊inst.endTime i j / 24⌋ - 1)
          ⌊inst.endTime i j / 24⌋) := by rfl

/-- Unique maintenance shift assigned to maintenance opportunity `(i, j)` (`04_APP.tex`,
lines 61–66). -/
noncomputable def moShift (i : I) (j : J i) : MaintenanceShift L where
  loc := inst.loc i j
  window := @ite ShiftWindow (inst.isDaytimeMO i j) (Classical.propDecidable _) .daytime .nighttime
  refDay := inst.moRefDay i j

lemma moShift_def (i : I) (j : J i) :
    inst.moShift i j =
      { loc := inst.loc i j
        window := @ite ShiftWindow (inst.isDaytimeMO i j) (Classical.propDecidable _)
          .daytime .nighttime
        refDay := inst.moRefDay i j } := by rfl

@[simp, grind =]
lemma moShift_loc (i : I) (j : J i) : (inst.moShift i j).loc = inst.loc i j := by rfl

@[simp, grind =]
lemma moShift_refDay (i : I) (j : J i) : (inst.moShift i j).refDay = inst.moRefDay i j := by rfl

@[simp, grind =]
theorem moShift_window_eq_daytime_iff (i : I) (j : J i) :
    (inst.moShift i j).window = .daytime ↔ inst.isDaytimeMO i j := by
  rw [moShift_def]
  split_ifs with h
  · exact ⟨fun _ ↦ h, fun _ ↦ rfl⟩
  · exact ⟨fun hc ↦ (nomatch hc), fun hd ↦ absurd hd h⟩

@[simp, grind =]
theorem moShift_window_eq_nighttime_iff (i : I) (j : J i) :
    (inst.moShift i j).window = .nighttime ↔ ¬ inst.isDaytimeMO i j := by
  rw [moShift_def]
  split_ifs with h
  · exact ⟨fun hc ↦ (nomatch hc), fun hn ↦ absurd h hn⟩
  · exact ⟨fun _ ↦ h, fun _ ↦ rfl⟩

lemma moRefDay_of_daytime {i : I} {j : J i} (hday : inst.isDaytimeMO i j) :
    inst.moRefDay i j = ⌊inst.endTime i j / 24⌋ := by
  rw [moRefDay_def, ite_eq_left hday]

lemma moRefDay_of_nighttime_lt {i : I} {j : J i} (hnight : ¬ inst.isDaytimeMO i j)
    (hlt : mod24 (inst.endTime i j) < inst.δN) :
    inst.moRefDay i j = ⌊inst.endTime i j / 24⌋ - 1 := by
  rw [moRefDay_def, ite_eq_right hnight, ite_eq_left hlt]

lemma moRefDay_of_nighttime_ge {i : I} {j : J i} (hnight : ¬ inst.isDaytimeMO i j)
    (hge : inst.δN ≤ mod24 (inst.endTime i j)) :
    inst.moRefDay i j = ⌊inst.endTime i j / 24⌋ := by
  rw [moRefDay_def, ite_eq_right hnight, ite_eq_right (not_lt.mpr hge)]

/-- Unconditional upper shift-containment bound: every maintenance opportunity `(i, j)` ends
strictly before the end of its assigned maintenance shift `inst.moShift i j`. -/
theorem endTime_lt_shiftEnd (i : I) (j : J i) :
    inst.endTime i j < inst.shiftEnd (inst.moShift i j) := by
  have hdecomp : inst.endTime i j =
      24 * (⌊inst.endTime i j / 24⌋ : ℝ) + mod24 (inst.endTime i j) := by
    rw [mod24_def]; ring
  by_cases hday : inst.isDaytimeMO i j
  · have hw : (inst.moShift i j).window = .daytime :=
      (inst.moShift_window_eq_daytime_iff i j).mpr hday
    rw [inst.shiftEnd_of_daytime hw, moShift_refDay, inst.moRefDay_of_daytime hday]
    have hlt : mod24 (inst.endTime i j) < inst.δN := (inst.isDaytimeMO_iff i j).mp hday |>.2
    linarith
  · have hw : (inst.moShift i j).window = .nighttime :=
      (inst.moShift_window_eq_nighttime_iff i j).mpr hday
    rw [inst.shiftEnd_of_nighttime hw, moShift_refDay]
    by_cases hlt : mod24 (inst.endTime i j) < inst.δN
    · rw [inst.moRefDay_of_nighttime_lt hday hlt]
      have hltD : mod24 (inst.endTime i j) < inst.δD := by
        by_contra hgeD
        exact hday ((inst.isDaytimeMO_iff i j).mpr ⟨not_lt.mp hgeD, hlt⟩)
      push_cast
      linarith
    · rw [inst.moRefDay_of_nighttime_ge hday (not_lt.mp hlt)]
      have hlt24 : mod24 (inst.endTime i j) < 24 := mod24_lt_24 (inst.endTime i j)
      have hD0 : 0 ≤ inst.δD := inst.hShift.1
      push_cast
      linarith

/-- For any daytime MO `(i, j)`, the assigned daytime shift starts at or before `endTime i j`. -/
theorem shiftStart_le_endTime_of_daytime {i : I} {j : J i} (hday : inst.isDaytimeMO i j) :
    inst.shiftStart (inst.moShift i j) ≤ inst.endTime i j := by
  have hdecomp : inst.endTime i j =
      24 * (⌊inst.endTime i j / 24⌋ : ℝ) + mod24 (inst.endTime i j) := by
    rw [mod24_def]; ring
  have hw : (inst.moShift i j).window = .daytime :=
    (inst.moShift_window_eq_daytime_iff i j).mpr hday
  rw [inst.shiftStart_of_daytime hw, moShift_refDay, inst.moRefDay_of_daytime hday]
  have hgeD : inst.δD ≤ mod24 (inst.endTime i j) := (inst.isDaytimeMO_iff i j).mp hday |>.1
  linarith

/-- Repaired daytime shift containment (`04_APP.tex`, line 63): when a daytime MO `(i, j)` starts
at or after `shiftStart (moShift i j)`, its assigned shift is daytime and the entire MO interval
`[startTime i j, endTime i j]` lies inside the daytime shift window
`[24 * ⌊endTime i j / 24⌋ + δD, 24 * ⌊endTime i j / 24⌋ + δN)`. -/
theorem daytimeMO_contained_of_shiftStart_le {i : I} {j : J i}
    (hday : inst.isDaytimeMO i j)
    (hstart : inst.shiftStart (inst.moShift i j) ≤ inst.startTime i j) :
    (inst.moShift i j).window = .daytime ∧
      24 * (⌊inst.endTime i j / 24⌋ : ℝ) + inst.δD ≤ inst.startTime i j ∧
      inst.endTime i j < 24 * (⌊inst.endTime i j / 24⌋ : ℝ) + inst.δN ∧
      Set.Icc (inst.startTime i j) (inst.endTime i j) ⊆
        Set.Ico (inst.shiftStart (inst.moShift i j)) (inst.shiftEnd (inst.moShift i j)) := by
  have hw : (inst.moShift i j).window = .daytime :=
    (inst.moShift_window_eq_daytime_iff i j).mpr hday
  have hS0 : inst.shiftStart (inst.moShift i j) =
      24 * (⌊inst.endTime i j / 24⌋ : ℝ) + inst.δD := by
    rw [inst.shiftStart_of_daytime hw, moShift_refDay, inst.moRefDay_of_daytime hday]
  have hS1 : inst.shiftEnd (inst.moShift i j) =
      24 * (⌊inst.endTime i j / 24⌋ : ℝ) + inst.δN := by
    rw [inst.shiftEnd_of_daytime hw, moShift_refDay, inst.moRefDay_of_daytime hday]
  have hend := inst.endTime_lt_shiftEnd i j
  exact ⟨hw, hS0 ▸ hstart, hS1 ▸ hend, fun t ht ↦ ⟨hstart.trans ht.1, lt_of_le_of_lt ht.2 hend⟩⟩

end GeneralMO

/-- Helper computing `⌊t / 24⌋` and `mod24 t` when `t ∈ [24 * d, 24 * (d + 1))`. -/
private lemma floor_and_mod24_of_day_bounds (t : ℝ) (d : ℤ)
    (hlo : 24 * (d : ℝ) ≤ t) (hhi : t < 24 * (d : ℝ) + 24) :
    ⌊t / 24⌋ = d ∧ mod24 t = t - 24 * (d : ℝ) := by
  have hfl : ⌊t / 24⌋ = d :=
    Int.floor_eq_iff.mpr ⟨by linarith, by linarith⟩
  exact ⟨hfl, by rw [mod24_def, hfl]⟩

/-- Verification of the four-MO shift assignment example of Figure 1 (`fig:capacity_mostoshifts`,
`04_APP.tex`, lines 69–77): on any instance with the standard split `δD = 7` and `δN = 19` and
any reference day `n : ℤ`, four MOs `0, 1, 2, 3` (`A, B, C, D`) ending respectively in `[0, 7)` on
day `n`, `[7, 19)` on day `n`, `[19, 24)` on day `n`, and `[0, 7)` on day `n + 1` are classified as
nighttime, daytime, nighttime, and nighttime MOs and assigned to shifts `(.nighttime, n - 1)`,
`(.daytime, n)`, `(.nighttime, n)`, and `(.nighttime, n)`. -/
theorem moShift_four_mo_example {I L K : Type*}
    (inst : MLCPInstance I L K (fun _ ↦ Fin 4))
    (hD : inst.δD = defaultDayStart) (hN : inst.δN = defaultNightStart)
    (i : I) (n : ℤ)
    (hA : 24 * (n : ℝ) ≤ inst.endTime i 0 ∧ inst.endTime i 0 < 24 * (n : ℝ) + 7)
    (hB : 24 * (n : ℝ) + 7 ≤ inst.endTime i 1 ∧ inst.endTime i 1 < 24 * (n : ℝ) + 19)
    (hC : 24 * (n : ℝ) + 19 ≤ inst.endTime i 2 ∧ inst.endTime i 2 < 24 * (n : ℝ) + 24)
    (hD_mo : 24 * ((n + 1 : ℤ) : ℝ) ≤ inst.endTime i 3 ∧
      inst.endTime i 3 < 24 * ((n + 1 : ℤ) : ℝ) + 7) :
    (¬ inst.isDaytimeMO i 0 ∧ inst.moShift i 0 = ⟨inst.loc i 0, .nighttime, n - 1⟩) ∧
    (inst.isDaytimeMO i 1 ∧ inst.moShift i 1 = ⟨inst.loc i 1, .daytime, n⟩) ∧
    (¬ inst.isDaytimeMO i 2 ∧ inst.moShift i 2 = ⟨inst.loc i 2, .nighttime, n⟩) ∧
    (¬ inst.isDaytimeMO i 3 ∧ inst.moShift i 3 = ⟨inst.loc i 3, .nighttime, n⟩) := by
  have hD7 : inst.δD = 7 := hD
  have hN19 : inst.δN = 19 := hN
  obtain ⟨hfl0, hmod0⟩ := floor_and_mod24_of_day_bounds (inst.endTime i 0) n
    hA.1 (by linarith [hA.2])
  obtain ⟨hfl1, hmod1⟩ := floor_and_mod24_of_day_bounds (inst.endTime i 1) n
    (by linarith [hB.1]) (by linarith [hB.2])
  obtain ⟨hfl2, hmod2⟩ := floor_and_mod24_of_day_bounds (inst.endTime i 2) n
    (by linarith [hC.1]) hC.2
  obtain ⟨hfl3, hmod3⟩ := floor_and_mod24_of_day_bounds (inst.endTime i 3) (n + 1)
    hD_mo.1 (by linarith [hD_mo.2])
  have hnot0 : ¬ inst.isDaytimeMO i 0 := by
    rw [inst.isDaytimeMO_iff, hmod0, hD7]; intro ⟨h1, _⟩; linarith [hA.2]
  have hday1 : inst.isDaytimeMO i 1 := by
    rw [inst.isDaytimeMO_iff, hmod1, hD7, hN19]
    exact ⟨by linarith [hB.1], by linarith [hB.2]⟩
  have hnot2 : ¬ inst.isDaytimeMO i 2 := by
    rw [inst.isDaytimeMO_iff, hmod2, hN19]; intro ⟨_, h2⟩; linarith [hC.1]
  have hnot3 : ¬ inst.isDaytimeMO i 3 := by
    rw [inst.isDaytimeMO_iff, hmod3, hD7]; intro ⟨h1, _⟩; linarith [hD_mo.2]
  refine ⟨⟨hnot0, ?_⟩, ⟨hday1, ?_⟩, ⟨hnot2, ?_⟩, ⟨hnot3, ?_⟩⟩
  · ext
    · rfl
    · exact (inst.moShift_window_eq_nighttime_iff i 0).mpr hnot0
    · rw [moShift_refDay, inst.moRefDay_of_nighttime_lt hnot0 (by linarith [hA.2, hmod0, hN19]),
        hfl0]
  · ext
    · rfl
    · exact (inst.moShift_window_eq_daytime_iff i 1).mpr hday1
    · rw [moShift_refDay, inst.moRefDay_of_daytime hday1, hfl1]
  · ext
    · rfl
    · exact (inst.moShift_window_eq_nighttime_iff i 2).mpr hnot2
    · rw [moShift_refDay, inst.moRefDay_of_nighttime_ge hnot2 (by linarith [hC.1, hmod2, hN19]),
        hfl2]
  · ext
    · rfl
    · exact (inst.moShift_window_eq_nighttime_iff i 3).mpr hnot3
    · rw [moShift_refDay,
        inst.moRefDay_of_nighttime_lt hnot3 (by linarith [hD_mo.2, hmod3, hN19]), hfl3,
        add_sub_cancel_right]

end MLCPInstance

/-- Statement-discrepancy witness for `04_APP.tex`, line 63: there exists a feasible MLCP instance
and solution with `δD = 7`, `δN = 19`, and a single MO `[6, 8]` satisfying both `IsMLCPFeasible`
and `IsMLCPFeasibleRepaired` such that `(0, 0)` is classified as a daytime MO (`isDaytimeMO 0 0`),
yet `startTime 0 0 = 6 < 7 = shiftStart (moShift 0 0)`. -/
theorem exists_daytimeMO_not_contained_in_dayShift :
    ∃ (inst : MLCPInstance (Fin 1) (Fin 1) (Fin 1) (fun _ ↦ Fin 1))
      (sol : MLCPSolution (Fin 1) (Fin 1) (Fin 1) (fun _ ↦ Fin 1)),
      inst.δD = 7 ∧
      inst.δN = 19 ∧
      inst.startTime 0 0 = 6 ∧
      inst.endTime 0 0 = 8 ∧
      IsMLCPFeasible inst sol ∧
      IsMLCPFeasibleRepaired inst sol ∧
      inst.isDaytimeMO 0 0 ∧
      inst.startTime 0 0 < inst.shiftStart (inst.moShift 0 0) := by
  let inst : MLCPInstance (Fin 1) (Fin 1) (Fin 1) (fun _ ↦ Fin 1) :=
    { horizon := 24
      loc := fun _ _ ↦ 0
      startTime := fun _ _ ↦ 6
      endTime := fun _ _ ↦ 8
      δD := MLCPInstance.defaultDayStart
      δN := MLCPInstance.defaultNightStart
      dur := fun _ ↦ 1
      maxInterval := fun _ ↦ 24
      initElapsed := fun _ _ ↦ 0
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
  have hRep : IsMLCPFeasibleRepaired inst sol :=
    { openDayBin := fun _ ↦ Optimization.isBinary_one
      openNightBin := fun _ ↦ Optimization.isBinary_one
      assignBin := fun _ _ _ ↦ Optimization.isBinary_one
      dayLocBudget := by simp [sol, inst]
      moDuration := fun _ _ ↦ by simp [sol, inst]; norm_num
      locOpen := fun _ _ _ ↦ by simp [sol]
      initCoverage := fun i k ↦ by
        fin_cases i; fin_cases k
        have hmem : (0 : Fin 1) ∈ inst.repairedInitialWindow 0 0 := by
          rw [MLCPInstance.mem_repairedInitialWindow_iff]; norm_num [inst]
        simpa [sol] using Finset.single_le_sum (f := fun p ↦ sol.assign 0 p 0)
          (fun _ _ ↦ by simp [sol]) hmem
      succCoverage := fun _ _ _ hhor ↦ by simp [inst] at hhor; linarith }
  have hmod8 : mod24 (8 : ℝ) = 8 := mod24_eq_of_mem_Ico ⟨by norm_num, by norm_num⟩
  have hday : inst.isDaytimeMO 0 0 := by
    rw [MLCPInstance.isDaytimeMO_iff]
    change (7 : ℝ) ≤ mod24 8 ∧ mod24 8 < 19
    rw [hmod8]; norm_num
  have hshiftStart : inst.shiftStart (inst.moShift 0 0) = 7 := by
    have hw : (inst.moShift 0 0).window = .daytime :=
      (inst.moShift_window_eq_daytime_iff 0 0).mpr hday
    rw [inst.shiftStart_of_daytime hw, MLCPInstance.moShift_refDay,
      inst.moRefDay_of_daytime hday]
    have hfl : ⌊(8 : ℝ) / 24⌋ = 0 :=
      Int.floor_eq_iff.mpr ⟨by norm_num, by norm_num⟩
    change 24 * ((⌊(8 : ℝ) / 24⌋ : ℤ) : ℝ) + 7 = 7
    rw [hfl]; norm_num
  exact ⟨inst, sol, rfl, rfl, rfl, rfl, hRep.toIsMLCPFeasible (fun _ _ ↦ le_rfl), hRep, hday,
    by rw [hshiftStart]; norm_num [inst]⟩

/-- Concrete inhabitation witness for `MLCPInstance.moShift_four_mo_example` on reference day `n`:
realizes MOs `A = [24n + 1, 24n + 5]`, `B = [24n + 9, 24n + 15]`, `C = [24n + 17, 24n + 22]`, and
`D = [24n + 22, 24(n + 1) + 4]` (where `C` and `D` partially cross shift boundaries as in
Figure 1) on a valid `MLCPInstance`. -/
theorem exists_four_mo_shift_example (n : ℤ) (hn : 0 ≤ n) :
    ∃ inst : MLCPInstance (Fin 1) (Fin 1) (Fin 1) (fun _ ↦ Fin 4),
      inst.δD = MLCPInstance.defaultDayStart ∧
      inst.δN = MLCPInstance.defaultNightStart ∧
      inst.moShift 0 0 = ⟨0, .nighttime, n - 1⟩ ∧
      inst.moShift 0 1 = ⟨0, .daytime, n⟩ ∧
      inst.moShift 0 2 = ⟨0, .nighttime, n⟩ ∧
      inst.moShift 0 3 = ⟨0, .nighttime, n⟩ := by
  have hnR : (0 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  let sTime : Fin 4 → ℝ := ![24 * (n : ℝ) + 1, 24 * (n : ℝ) + 9, 24 * (n : ℝ) + 17,
    24 * (n : ℝ) + 22]
  let eTime : Fin 4 → ℝ := ![24 * (n : ℝ) + 5, 24 * (n : ℝ) + 15, 24 * (n : ℝ) + 22,
    24 * ((n + 1 : ℤ) : ℝ) + 4]
  let inst : MLCPInstance (Fin 1) (Fin 1) (Fin 1) (fun _ ↦ Fin 4) :=
    { horizon := 24 * ((n + 2 : ℤ) : ℝ)
      loc := fun _ _ ↦ 0
      startTime := fun _ j ↦ sTime j
      endTime := fun _ j ↦ eTime j
      δD := MLCPInstance.defaultDayStart
      δN := MLCPInstance.defaultNightStart
      dur := fun _ ↦ 1
      maxInterval := fun _ ↦ 24
      initElapsed := fun _ _ ↦ 0
      maxDayLocs := 1
      eps := 1 / 1000
      hHorizonPos := by push_cast; linarith
      hWindow := fun _ j ↦ by fin_cases j <;> simp [sTime, eTime] <;> linarith
      hShift := MLCPInstance.defaultShift_valid
      hDurPos := fun _ ↦ by norm_num
      hMaxIntPos := fun _ ↦ by norm_num
      hEpsPos := by norm_num }
  have hEx := inst.moShift_four_mo_example rfl rfl 0 n
    (by simp [inst, eTime]; norm_num)
    (by simp [inst, eTime]; norm_num)
    (by simp [inst, eTime]; norm_num)
    (by simp [inst, eTime]; norm_num)
  exact ⟨inst, rfl, rfl, hEx.1.2, hEx.2.1.2, hEx.2.2.1.2, hEx.2.2.2.2⟩

end ShiftAssignment

/-! ### 3. Release and deadline clamping rules and right-aligned sub-intervals -/

section Clamping

/-- Nighttime release-time clamping rule (`04_APP.tex`, lines 87–89): for an MO `[s, e]` assigned
to a shift starting at `S_start` and a maintenance job of total duration `dur`, keeps `s` when
`S_start ≤ s`, clamps to `S_start` when `dur ≤ e - S_start`, and sets `e - dur` otherwise. -/
noncomputable def clampedRelease (s e S_start dur : ℝ) : ℝ :=
  if S_start ≤ s then s else if dur ≤ e - S_start then S_start else e - dur

lemma clampedRelease_def (s e S_start dur : ℝ) :
    clampedRelease s e S_start dur =
      if S_start ≤ s then s else if dur ≤ e - S_start then S_start else e - dur := by rfl

/-- Symmetric nighttime deadline-time clamping rule (`04_APP.tex`, lines 94–96): for an MO `[s, e]`
assigned to a shift ending at `S_end` and a maintenance job of total duration `dur`, keeps `e` when
`e ≤ S_end`, clamps to `S_end` when `dur ≤ S_end - s`, and sets `s + dur` otherwise. -/
noncomputable def clampedDeadline (s e S_end dur : ℝ) : ℝ :=
  if e ≤ S_end then e else if dur ≤ S_end - s then S_end else s + dur

lemma clampedDeadline_def (s e S_end dur : ℝ) :
    clampedDeadline s e S_end dur =
      if e ≤ S_end then e else if dur ≤ S_end - s then S_end else s + dur := by rfl

/-- When the MO starts at or after `S_start`, `clampedRelease` equals `s`. -/
theorem clampedRelease_eq_of_le {s e S_start dur : ℝ} (h : S_start ≤ s) :
    clampedRelease s e S_start dur = s := by
  rw [clampedRelease_def, ite_eq_left h]

/-- When the MO ends at or before `S_end`, `clampedDeadline` equals `e`. -/
theorem clampedDeadline_eq_of_le {s e S_end dur : ℝ} (h : e ≤ S_end) :
    clampedDeadline s e S_end dur = e := by
  rw [clampedDeadline_def, ite_eq_left h]

/-- Closed-form `max`/`min` expression for `clampedRelease` whenever the job fits in `[s, e]`
(`s + dur ≤ e`). -/
theorem clampedRelease_eq_max_min {s e S_start dur : ℝ} (h : s + dur ≤ e) :
    clampedRelease s e S_start dur = max s (min S_start (e - dur)) := by
  rw [clampedRelease_def]
  split_ifs with h1 h2
  · have hmin : min S_start (e - dur) = S_start := min_eq_left (by linarith)
    rw [hmin, max_eq_left h1]
  · have hmin : min S_start (e - dur) = S_start := min_eq_left (by linarith)
    rw [hmin, max_eq_right (le_of_not_ge h1)]
  · have hmin : min S_start (e - dur) = e - dur := min_eq_right (by linarith)
    rw [hmin, max_eq_right (by linarith)]

/-- Closed-form `min`/`max` expression for `clampedDeadline` whenever the job fits in `[s, e]`
(`s + dur ≤ e`). -/
theorem clampedDeadline_eq_min_max {s e S_end dur : ℝ} (h : s + dur ≤ e) :
    clampedDeadline s e S_end dur = min e (max S_end (s + dur)) := by
  rw [clampedDeadline_def]
  split_ifs with h1 h2
  · have hmax : max S_end (s + dur) = S_end := max_eq_left (by linarith)
    rw [hmax, min_eq_left h1]
  · have hmax : max S_end (s + dur) = S_end := max_eq_left (by linarith)
    rw [hmax, min_eq_right (le_of_not_ge h1)]
  · have hmax : max S_end (s + dur) = s + dur := max_eq_right (by linarith)
    rw [hmax, min_eq_right h]

namespace MLCPInstance

variable {I L K : Type*} {J : I → Type*} (inst : MLCPInstance I L K J)

/-- Release time $r_q$ of a maintenance job of total duration `dur` performed during MO `(i, j)`
(`04_APP.tex`, lines 84–89): equal to `startTime i j` for daytime MOs and clamped via
`clampedRelease` against `shiftStart (moShift i j)` for nighttime MOs. -/
noncomputable def moJobRelease (i : I) (j : J i) (dur : ℝ) : ℝ :=
  @ite ℝ (inst.isDaytimeMO i j) (Classical.propDecidable _)
    (inst.startTime i j)
    (clampedRelease (inst.startTime i j) (inst.endTime i j)
      (inst.shiftStart (inst.moShift i j)) dur)

lemma moJobRelease_def (i : I) (j : J i) (dur : ℝ) :
    inst.moJobRelease i j dur =
      @ite ℝ (inst.isDaytimeMO i j) (Classical.propDecidable _)
        (inst.startTime i j)
        (clampedRelease (inst.startTime i j) (inst.endTime i j)
          (inst.shiftStart (inst.moShift i j)) dur) := by rfl

/-- Deadline time $t_q$ of a maintenance job of total duration `dur` performed during MO `(i, j)`
(`04_APP.tex`, lines 91–96): equal to `endTime i j` for daytime MOs and clamped via
`clampedDeadline` against `shiftEnd (moShift i j)` for nighttime MOs. -/
noncomputable def moJobDeadline (i : I) (j : J i) (dur : ℝ) : ℝ :=
  @ite ℝ (inst.isDaytimeMO i j) (Classical.propDecidable _)
    (inst.endTime i j)
    (clampedDeadline (inst.startTime i j) (inst.endTime i j)
      (inst.shiftEnd (inst.moShift i j)) dur)

lemma moJobDeadline_def (i : I) (j : J i) (dur : ℝ) :
    inst.moJobDeadline i j dur =
      @ite ℝ (inst.isDaytimeMO i j) (Classical.propDecidable _)
        (inst.endTime i j)
        (clampedDeadline (inst.startTime i j) (inst.endTime i j)
          (inst.shiftEnd (inst.moShift i j)) dur) := by rfl

lemma moJobRelease_of_daytime {i : I} {j : J i} (hday : inst.isDaytimeMO i j) (dur : ℝ) :
    inst.moJobRelease i j dur = inst.startTime i j := by
  rw [moJobRelease_def, ite_eq_left hday]

lemma moJobRelease_of_nighttime {i : I} {j : J i} (hnight : ¬ inst.isDaytimeMO i j) (dur : ℝ) :
    inst.moJobRelease i j dur =
      clampedRelease (inst.startTime i j) (inst.endTime i j)
        (inst.shiftStart (inst.moShift i j)) dur := by
  rw [moJobRelease_def, ite_eq_right hnight]

/-- Because `endTime i j < shiftEnd (moShift i j)` holds unconditionally for every MO, the
deadline `moJobDeadline i j dur` always simplifies to `endTime i j` regardless of `dur`. -/
@[simp, grind =]
theorem moJobDeadline_eq_endTime (i : I) (j : J i) (dur : ℝ) :
    inst.moJobDeadline i j dur = inst.endTime i j := by
  rw [moJobDeadline_def]
  split_ifs with hday
  · rfl
  · exact clampedDeadline_eq_of_le (inst.endTime_lt_shiftEnd i j).le

/-- Whenever `startTime i j + dur ≤ endTime i j`, the job release time is at least `startTime i j`.
-/
theorem startTime_le_moJobRelease {i : I} {j : J i} {dur : ℝ}
    (hfit : inst.startTime i j + dur ≤ inst.endTime i j) :
    inst.startTime i j ≤ inst.moJobRelease i j dur := by
  by_cases hday : inst.isDaytimeMO i j
  · rw [inst.moJobRelease_of_daytime hday]
  · rw [inst.moJobRelease_of_nighttime hday, clampedRelease_eq_max_min hfit]
    exact le_max_left _ _

/-- Whenever `startTime i j + dur ≤ endTime i j`, the job fits inside its clamped `[release,
deadline]` window (`moJobRelease i j dur + dur ≤ moJobDeadline i j dur`, `04_APP.tex`, line 32). -/
theorem moJobRelease_add_dur_le_moJobDeadline {i : I} {j : J i} {dur : ℝ}
    (hfit : inst.startTime i j + dur ≤ inst.endTime i j) :
    inst.moJobRelease i j dur + dur ≤ inst.moJobDeadline i j dur := by
  rw [inst.moJobDeadline_eq_endTime]
  by_cases hday : inst.isDaytimeMO i j
  · rwa [inst.moJobRelease_of_daytime hday]
  · rw [inst.moJobRelease_of_nighttime hday, clampedRelease_eq_max_min hfit]
    have hle : max (inst.startTime i j)
        (min (inst.shiftStart (inst.moShift i j)) (inst.endTime i j - dur)) ≤
        inst.endTime i j - dur :=
      max_le (by linarith) (min_le_right _ _)
    linarith

/-- If `0 ≤ startTime i j` and `startTime i j + dur ≤ endTime i j`, then `0 ≤ moJobRelease i j dur`.
-/
theorem moJobRelease_nonneg {i : I} {j : J i} {dur : ℝ}
    (h0 : 0 ≤ inst.startTime i j) (hfit : inst.startTime i j + dur ≤ inst.endTime i j) :
    0 ≤ inst.moJobRelease i j dur :=
  h0.trans (inst.startTime_le_moJobRelease hfit)

/-- Explicit right-aligned sub-interval preservation: if a job of duration `dur₂` starting at `t₂`
is valid in `[moJobRelease i j dur₂, moJobDeadline i j dur₂]` and `dur₁ ≤ dur₂`, then right-aligning
a shorter job of duration `dur₁` to start at `t₂ + (dur₂ - dur₁)` (matching completion time
`t₂ + dur₂`) is valid in `[moJobRelease i j dur₁, moJobDeadline i j dur₁]`. -/
theorem isInTimeWindow_add_sub_of_le_dur {i : I} {j : J i} {dur₁ dur₂ t₂ : ℝ}
    (hdur : dur₁ ≤ dur₂)
    (hwin : IsInTimeWindow (inst.moJobRelease i j dur₂) (inst.moJobDeadline i j dur₂) dur₂ t₂) :
    IsInTimeWindow (inst.moJobRelease i j dur₁) (inst.moJobDeadline i j dur₁) dur₁
        (t₂ + (dur₂ - dur₁)) ∧
      t₂ ≤ t₂ + (dur₂ - dur₁) ∧
      (t₂ + (dur₂ - dur₁)) + dur₁ = t₂ + dur₂ := by
  rw [Scheduling.isInTimeWindow_iff, inst.moJobDeadline_eq_endTime] at hwin
  refine ⟨?_, by linarith, by ring⟩
  rw [Scheduling.isInTimeWindow_iff, inst.moJobDeadline_eq_endTime]
  refine ⟨?_, by linarith [hwin.2]⟩
  by_cases hday : inst.isDaytimeMO i j
  · rw [inst.moJobRelease_of_daytime hday] at hwin ⊢
    linarith [hwin.1]
  · rw [inst.moJobRelease_of_nighttime hday, clampedRelease_def] at hwin ⊢
    split_ifs at hwin with h1 h2
    · rw [ite_eq_left h1]
      linarith [hwin.1]
    · rw [ite_eq_right h1, ite_eq_left (by linarith)]
      linarith [hwin.1]
    · rw [ite_eq_right h1]
      split_ifs with h3 <;> linarith [hwin.1]

/-- Right-aligned sub-interval existence lemma: whenever `dur₁ ≤ dur₂` and `t₂` feasibly schedules
duration `dur₂` within MO `(i, j)`'s clamped window, there exists `t₁ ≥ t₂` with identical
completion time `t₁ + dur₁ = t₂ + dur₂` that feasibly schedules duration `dur₁`. -/
theorem exists_subinterval_of_le_dur {i : I} {j : J i} {dur₁ dur₂ t₂ : ℝ}
    (hdur : dur₁ ≤ dur₂)
    (hwin : IsInTimeWindow (inst.moJobRelease i j dur₂) (inst.moJobDeadline i j dur₂) dur₂ t₂) :
    ∃ t₁ : ℝ,
      IsInTimeWindow (inst.moJobRelease i j dur₁) (inst.moJobDeadline i j dur₁) dur₁ t₁ ∧
        t₂ ≤ t₁ ∧
        t₁ + dur₁ = t₂ + dur₂ :=
  ⟨t₂ + (dur₂ - dur₁), inst.isInTimeWindow_add_sub_of_le_dur hdur hwin⟩

end MLCPInstance

end Clamping

/-! ### 4. Maintenance job descriptors and per-shift APP extraction -/

section JobExtraction

/-- Descriptor of a maintenance job `(i, j, acts)` (`04_APP.tex`, line 30; `05_MSLCP.tex`,
line 51): groups a finite set of maintenance activities `acts : Finset K` performed uninterruptedly
on rolling stock unit `unit : I` during maintenance opportunity `mo : J unit`. -/
@[ext]
structure MaintJob (I K : Type*) (J : I → Type*) where
  /-- Rolling stock unit on which the maintenance job is performed. -/
  unit : I
  /-- Maintenance opportunity of `unit` during which the job takes place. -/
  mo : J unit
  /-- Finite set of maintenance activity types grouped into this job. -/
  acts : Finset K

namespace MaintJob

variable {I K : Type*} {J : I → Type*}

/-- Canonical equivalence between `MaintJob I K J` and `((Σ i : I, J i) × Finset K)`. -/
def equivSigmaProd : MaintJob I K J ≃ (Σ i : I, J i) × Finset K where
  toFun a := (⟨a.unit, a.mo⟩, a.acts)
  invFun p := ⟨p.1.1, p.1.2, p.2⟩
  left_inv a := by cases a; rfl
  right_inv p := by rcases p with ⟨⟨_, _⟩, _⟩; rfl

@[simp, grind =]
lemma equivSigmaProd_apply (a : MaintJob I K J) :
    equivSigmaProd a = (⟨a.unit, a.mo⟩, a.acts) := by rfl

@[simp, grind =]
lemma equivSigmaProd_symm_apply (p : (Σ i : I, J i) × Finset K) :
    equivSigmaProd.symm p = ⟨p.1.1, p.1.2, p.2⟩ := by rfl

/-- Decidable equality on `MaintJob I K J` from decidable equality on `I`, `K`, and each `J i`. -/
instance instDecidableEq [DecidableEq I] [DecidableEq K] [∀ i, DecidableEq (J i)] :
    DecidableEq (MaintJob I K J) :=
  Equiv.decidableEq equivSigmaProd

/-- Finite enumeration of `MaintJob I K J` via `equivSigmaProd` without requiring `DecidableEq`. -/
instance instFintype [Fintype I] [Fintype K] [∀ i, Fintype (J i)] :
    Fintype (MaintJob I K J) :=
  Fintype.ofEquiv ((Σ i : I, J i) × Finset K) equivSigmaProd.symm

end MaintJob

section JobSetAPI

variable {I L K : Type*} {J : I → Type*}

/-- Total uninterrupted duration $\sum_{k \in a.\mathrm{acts}} v_k$ of maintenance job `a`
(`04_APP.tex`, line 30). -/
def MLCPInstance.jobDuration (inst : MLCPInstance I L K J) (a : MaintJob I K J) : ℝ :=
  ∑ k ∈ a.acts, inst.dur k

lemma MLCPInstance.jobDuration_def (inst : MLCPInstance I L K J) (a : MaintJob I K J) :
    inst.jobDuration a = ∑ k ∈ a.acts, inst.dur k := by rfl

@[simp, grind =]
lemma MLCPInstance.jobDuration_mk (inst : MLCPInstance I L K J)
    (i : I) (j : J i) (acts : Finset K) :
    inst.jobDuration ⟨i, j, acts⟩ = ∑ k ∈ acts, inst.dur k := by rfl

/-- Every maintenance job has nonnegative duration. -/
theorem MLCPInstance.jobDuration_nonneg (inst : MLCPInstance I L K J) (a : MaintJob I K J) :
    0 ≤ inst.jobDuration a :=
  Finset.sum_nonneg fun k _ ↦ (inst.hDurPos k).le

/-- A maintenance job has strictly positive duration if and only if its activity set is nonempty. -/
@[simp, grind =]
theorem MLCPInstance.jobDuration_pos_iff (inst : MLCPInstance I L K J) (a : MaintJob I K J) :
    0 < inst.jobDuration a ↔ a.acts.Nonempty := by
  rw [MLCPInstance.jobDuration_def]
  refine ⟨fun hpos ↦ ?_, fun hne ↦ Finset.sum_pos (fun k _ ↦ inst.hDurPos k) hne⟩
  by_contra hemp
  rw [Finset.not_nonempty_iff_eq_empty.mp hemp, Finset.sum_empty] at hpos
  exact lt_irrefl 0 hpos

/-- Subset monotonicity of `jobDuration` with respect to the assigned activity set `acts`. -/
theorem MLCPInstance.jobDuration_mono (inst : MLCPInstance I L K J) {a₁ a₂ : MaintJob I K J}
    (hsub : a₁.acts ⊆ a₂.acts) :
    inst.jobDuration a₁ ≤ inst.jobDuration a₂ :=
  Finset.sum_le_sum_of_subset_of_nonneg hsub fun k _ _ ↦ (inst.hDurPos k).le

/-- Any job `a` with `a.acts.Nonempty` has duration at least $\min_{k \in K} v_k$. -/
theorem MLCPInstance.inf_dur_le_jobDuration [Fintype K] [Nonempty K]
    (inst : MLCPInstance I L K J) {a : MaintJob I K J} (hne : a.acts.Nonempty) :
    Finset.univ.inf' Finset.univ_nonempty inst.dur ≤ inst.jobDuration a := by
  rcases hne with ⟨k₀, hk₀⟩
  exact (Finset.inf'_le inst.dur (Finset.mem_univ k₀)).trans
    (Finset.single_le_sum (fun k _ ↦ (inst.hDurPos k).le) hk₀)

/-- Validity of a finite set of maintenance jobs `A`: every job `a ∈ A` has at least one assigned
activity and fits inside its underlying maintenance opportunity `[startTime, endTime]`. -/
def IsValidJobSet (inst : MLCPInstance I L K J) (A : Finset (MaintJob I K J)) : Prop :=
  ∀ a ∈ A, a.acts.Nonempty ∧ inst.startTime a.unit a.mo + inst.jobDuration a ≤
    inst.endTime a.unit a.mo

lemma isValidJobSet_def (inst : MLCPInstance I L K J) (A : Finset (MaintJob I K J)) :
    IsValidJobSet inst A =
      (∀ a ∈ A, a.acts.Nonempty ∧ inst.startTime a.unit a.mo + inst.jobDuration a ≤
        inst.endTime a.unit a.mo) := by rfl

@[simp, grind =]
lemma isValidJobSet_iff (inst : MLCPInstance I L K J) (A : Finset (MaintJob I K J)) :
    IsValidJobSet inst A ↔
      ∀ a ∈ A, a.acts.Nonempty ∧ inst.startTime a.unit a.mo + inst.jobDuration a ≤
        inst.endTime a.unit a.mo := Iff.rfl

lemma isValidJobSet_empty (inst : MLCPInstance I L K J) : IsValidJobSet inst ∅ := by
  simp

/-- Any subset of a valid maintenance job set is valid. -/
theorem IsValidJobSet.mono {inst : MLCPInstance I L K J} {A₁ A₂ : Finset (MaintJob I K J)}
    (hsub : A₁ ⊆ A₂) (hA₂ : IsValidJobSet inst A₂) :
    IsValidJobSet inst A₁ :=
  fun a ha ↦ hA₂ a (hsub ha)

/-- Canonical `APPInstance A` constructed from a valid finite set of maintenance jobs `A` using
`moJobRelease`, `moJobDeadline`, and `jobDuration` (`04_APP.tex`, lines 30–33 and 80–97). -/
noncomputable def MLCPInstance.jobSetAPPInstance (inst : MLCPInstance I L K J)
    (A : Finset (MaintJob I K J)) (hA : IsValidJobSet inst A) : APPInstance A where
  release a := inst.moJobRelease a.1.unit a.1.mo (inst.jobDuration a.1)
  deadline a := inst.moJobDeadline a.1.unit a.1.mo (inst.jobDuration a.1)
  duration a := inst.jobDuration a.1
  hDurPos a := (inst.jobDuration_pos_iff a.1).mpr (hA a.1 a.2).1
  hWindow a := inst.moJobRelease_add_dur_le_moJobDeadline (hA a.1 a.2).2

@[simp, grind =]
lemma MLCPInstance.jobSetAPPInstance_release (inst : MLCPInstance I L K J)
    (A : Finset (MaintJob I K J)) (hA : IsValidJobSet inst A) (a : A) :
    (inst.jobSetAPPInstance A hA).release a =
      inst.moJobRelease a.1.unit a.1.mo (inst.jobDuration a.1) := by rfl

@[simp, grind =]
lemma MLCPInstance.jobSetAPPInstance_deadline (inst : MLCPInstance I L K J)
    (A : Finset (MaintJob I K J)) (hA : IsValidJobSet inst A) (a : A) :
    (inst.jobSetAPPInstance A hA).deadline a = inst.endTime a.1.unit a.1.mo :=
  inst.moJobDeadline_eq_endTime a.1.unit a.1.mo (inst.jobDuration a.1)

@[simp, grind =]
lemma MLCPInstance.jobSetAPPInstance_duration (inst : MLCPInstance I L K J)
    (A : Finset (MaintJob I K J)) (hA : IsValidJobSet inst A) (a : A) :
    (inst.jobSetAPPInstance A hA).duration a = inst.jobDuration a.1 := by rfl

private lemma moJobRelease_congr_sigma (inst : MLCPInstance I L K J)
    {a b : MaintJob I K J} (hsig : (⟨a.unit, a.mo⟩ : Σ i, J i) = ⟨b.unit, b.mo⟩) (dur : ℝ) :
    inst.moJobRelease a.unit a.mo dur = inst.moJobRelease b.unit b.mo dur ∧
      inst.endTime a.unit a.mo = inst.endTime b.unit b.mo := by
  rcases a with ⟨i₁, j₁, _⟩
  rcases b with ⟨i₂, j₂, _⟩
  dsimp only at hsig ⊢
  cases hsig
  exact ⟨rfl, rfl⟩

/-- Schedule transfer across activity-dominated job sets: if distinct jobs in `A₁` occupy distinct
`(unit, mo)` pairs and every job in `A₁` has a superset-activity counterpart in `A₂` on the same
`(unit, mo)` pair, then any `Nbar`-team APP schedule for `A₂` induces one for `A₁` by right-aligning
each job in `A₁` within its counterpart's execution interval. -/
theorem APPFeasible.of_jobSet_dominates {inst : MLCPInstance I L K J}
    {A₁ A₂ : Finset (MaintJob I K J)}
    (hA₁ : IsValidJobSet inst A₁) (hA₂ : IsValidJobSet inst A₂)
    (hUnique : ∀ a ∈ A₁, ∀ b ∈ A₁,
      (⟨a.unit, a.mo⟩ : Σ i, J i) = ⟨b.unit, b.mo⟩ → a = b)
    (hDom : ∀ a ∈ A₁, ∃ b ∈ A₂,
      (⟨b.unit, b.mo⟩ : Σ i, J i) = ⟨a.unit, a.mo⟩ ∧ a.acts ⊆ b.acts)
    {Nbar : ℕ}
    (hFeas : APPFeasible (inst.jobSetAPPInstance A₂ hA₂) Nbar) :
    APPFeasible (inst.jobSetAPPInstance A₁ hA₁) Nbar := by
  rcases hFeas with ⟨sched₂, hWin₂, hDisj₂⟩
  let pick : A₁ → A₂ := fun q ↦
    ⟨Classical.choose (hDom q.1 q.2), (Classical.choose_spec (hDom q.1 q.2)).1⟩
  have hPickSpec : ∀ q : A₁,
      (⟨(pick q).1.unit, (pick q).1.mo⟩ : Σ i, J i) = ⟨q.1.unit, q.1.mo⟩ ∧
        q.1.acts ⊆ (pick q).1.acts :=
    fun q ↦ (Classical.choose_spec (hDom q.1 q.2)).2
  let sched₁ : APPSchedule A₁ Nbar :=
    { team := fun q ↦ sched₂.team (pick q)
      start := fun q ↦
        sched₂.start (pick q) + (inst.jobDuration (pick q).1 - inst.jobDuration q.1) }
  have hAligned : ∀ q : A₁,
      IsInTimeWindow ((inst.jobSetAPPInstance A₁ hA₁).release q)
          ((inst.jobSetAPPInstance A₁ hA₁).deadline q)
          ((inst.jobSetAPPInstance A₁ hA₁).duration q) (sched₁.start q) ∧
        sched₂.start (pick q) ≤ sched₁.start q ∧
        sched₁.start q + inst.jobDuration q.1 =
          sched₂.start (pick q) + inst.jobDuration (pick q).1 := by
    intro q
    obtain ⟨hSig, hSub⟩ := hPickSpec q
    have hDurLe : inst.jobDuration q.1 ≤ inst.jobDuration (pick q).1 :=
      inst.jobDuration_mono hSub
    obtain ⟨hRelEq, hEndEq⟩ := moJobRelease_congr_sigma inst hSig (inst.jobDuration (pick q).1)
    have hW₂ := hWin₂ (pick q)
    simp only [MLCPInstance.jobSetAPPInstance_release,
      MLCPInstance.jobSetAPPInstance_deadline,
      MLCPInstance.jobSetAPPInstance_duration] at hW₂ ⊢
    rw [hRelEq, hEndEq, ← inst.moJobDeadline_eq_endTime q.1.unit q.1.mo
      (inst.jobDuration (pick q).1)] at hW₂
    have hSubWin := inst.isInTimeWindow_add_sub_of_le_dur hDurLe hW₂
    rw [inst.moJobDeadline_eq_endTime] at hSubWin
    exact hSubWin
  refine ⟨sched₁, fun q ↦ (hAligned q).1, fun q₁ q₂ hne hteam ↦ ?_⟩
  have hPickNe : pick q₁ ≠ pick q₂ := fun heq ↦ hne <| Subtype.ext <|
    hUnique q₁.1 q₁.2 q₂.1 q₂.2 <|
      (hPickSpec q₁).1.symm.trans
        ((congrArg (fun x : A₂ ↦ (⟨x.1.unit, x.1.mo⟩ : Σ i, J i)) heq).trans (hPickSpec q₂).1)
  rcases hDisj₂ (pick q₁) (pick q₂) hPickNe hteam with h12 | h21
  · left
    simp only [MLCPInstance.jobSetAPPInstance_duration] at h12 ⊢
    linarith [(hAligned q₁).2.2, (hAligned q₂).2.1]
  · right
    simp only [MLCPInstance.jobSetAPPInstance_duration] at h21 ⊢
    linarith [(hAligned q₂).2.2, (hAligned q₁).2.1]

/-- Subset monotonicity of `APPFeasible` directly on `Finset (MaintJob I K J)` via
`jobSetAPPInstance`. -/
theorem APPFeasible.mono_jobSet {inst : MLCPInstance I L K J}
    {A₁ A₂ : Finset (MaintJob I K J)} (hsub : A₁ ⊆ A₂)
    (hA₁ : IsValidJobSet inst A₁) (hA₂ : IsValidJobSet inst A₂)
    {Nbar : ℕ} (hFeas : APPFeasible (inst.jobSetAPPInstance A₂ hA₂) Nbar) :
    APPFeasible (inst.jobSetAPPInstance A₁ hA₁) Nbar := by
  rcases hFeas with ⟨sched, hWin, hDisj⟩
  refine ⟨⟨fun q ↦ sched.team ⟨q.1, hsub q.2⟩, fun q ↦ sched.start ⟨q.1, hsub q.2⟩⟩,
    fun q ↦ hWin ⟨q.1, hsub q.2⟩, fun q₁ q₂ hne hteam ↦ ?_⟩
  exact hDisj ⟨q₁.1, hsub q₁.2⟩ ⟨q₂.1, hsub q₂.2⟩
    (fun h ↦ hne (Subtype.ext (Subtype.mk.inj h))) hteam

/-- Subset monotonicity of `appMinTeams` directly on `Finset (MaintJob I K J)` via
`jobSetAPPInstance`. -/
theorem appMinTeams_mono_jobSet {inst : MLCPInstance I L K J}
    {A₁ A₂ : Finset (MaintJob I K J)} (hsub : A₁ ⊆ A₂)
    (hA₁ : IsValidJobSet inst A₁) (hA₂ : IsValidJobSet inst A₂) (Nbar : ℕ) :
    appMinTeams (inst.jobSetAPPInstance A₁ hA₁) Nbar ≤
      appMinTeams (inst.jobSetAPPInstance A₂ hA₂) Nbar := by
  by_cases hFeas : APPFeasible (inst.jobSetAPPInstance A₂ hA₂) Nbar
  · rcases WithTop.ne_top_iff_exists.mp
      ((appMinTeams_lt_top_iff (inst.jobSetAPPInstance A₂ hA₂) Nbar).mpr hFeas).ne with ⟨k, hk⟩
    obtain ⟨hkN, hFeasK⟩ := appFeasible_of_appMinTeams_eq_coe hk.symm
    exact hk ▸ appMinTeams_le_of_feasible hkN (hFeasK.mono_jobSet hsub hA₁ hA₂)
  · exact ((appMinTeams_eq_top_iff (inst.jobSetAPPInstance A₂ hA₂) Nbar).mpr hFeas).symm ▸ le_top

/-- Compatibility between `APPInstance.restrict` on `S : Finset A` and `jobSetAPPInstance` on the
mapped subset `S.map ⟨Subtype.val, Subtype.val_injective⟩`. -/
theorem appFeasible_restrict_iff_jobSetAPPInstance (inst : MLCPInstance I L K J)
    (A : Finset (MaintJob I K J)) (hA : IsValidJobSet inst A) (S : Finset A)
    (hS : IsValidJobSet inst (S.map ⟨Subtype.val, Subtype.val_injective⟩)) (Nbar : ℕ) :
    APPFeasible ((inst.jobSetAPPInstance A hA).restrict S) Nbar ↔
      APPFeasible (inst.jobSetAPPInstance (S.map ⟨Subtype.val, Subtype.val_injective⟩) hS)
        Nbar := by
  let emb : A ↪ MaintJob I K J := ⟨Subtype.val, Subtype.val_injective⟩
  have hMem : ∀ q : S, q.1.1 ∈ S.map emb := fun q ↦ Finset.mem_map.mpr ⟨q.1, q.2, rfl⟩
  have hInv : ∀ p : S.map emb, ∃ q : S, q.1.1 = p.1 := fun p ↦ by
    rcases Finset.mem_map.mp p.2 with ⟨a, haS, haEq⟩
    exact ⟨⟨a, haS⟩, haEq⟩
  constructor
  · rintro ⟨sched, hWin, hDisj⟩
    let toS : S.map emb → S := fun p ↦ Classical.choose (hInv p)
    have hToS : ∀ p : S.map emb, (toS p).1.1 = p.1 := fun p ↦ Classical.choose_spec (hInv p)
    refine ⟨⟨fun p ↦ sched.team (toS p), fun p ↦ sched.start (toS p)⟩, fun p ↦ ?_,
      fun p₁ p₂ hne hteam ↦ ?_⟩
    · have hw := hWin (toS p)
      simp only [APPInstance.restrict_release, APPInstance.restrict_deadline,
        APPInstance.restrict_duration, MLCPInstance.jobSetAPPInstance_release,
        MLCPInstance.jobSetAPPInstance_deadline, MLCPInstance.jobSetAPPInstance_duration] at hw ⊢
      rwa [hToS p] at hw
    · have hToNe : toS p₁ ≠ toS p₂ := fun heq ↦ hne <| Subtype.ext <|
        (hToS p₁).symm.trans ((congrArg (fun q : S ↦ q.1.1) heq).trans (hToS p₂))
      have hd := hDisj (toS p₁) (toS p₂) hToNe hteam
      simp only [APPInstance.restrict_duration, MLCPInstance.jobSetAPPInstance_duration] at hd ⊢
      rwa [hToS p₁, hToS p₂] at hd
  · rintro ⟨sched, hWin, hDisj⟩
    refine ⟨⟨fun q ↦ sched.team ⟨q.1.1, hMem q⟩, fun q ↦ sched.start ⟨q.1.1, hMem q⟩⟩,
      fun q ↦ hWin ⟨q.1.1, hMem q⟩, fun q₁ q₂ hne hteam ↦ ?_⟩
    have hSubNe : (⟨q₁.1.1, hMem q₁⟩ : S.map emb) ≠ ⟨q₂.1.1, hMem q₂⟩ :=
      fun heq ↦ hne (Subtype.ext (Subtype.ext (Subtype.mk.inj heq)))
    exact hDisj _ _ hSubNe hteam

end JobSetAPI

section ShiftJobs

variable {I L K : Type*} {J : I → Type*}

/-- Finite set of maintenance activity types assigned (`assign i j k = 1`) to unit `i` during MO `j`
in `sol`. -/
noncomputable def MLCPSolution.assignedActs [Fintype K]
    (sol : MLCPSolution I L K J) (i : I) (j : J i) : Finset K :=
  @Finset.filter K (fun k ↦ sol.assign i j k = 1) (fun _ ↦ Classical.propDecidable _) Finset.univ

lemma MLCPSolution.assignedActs_def [Fintype K]
    (sol : MLCPSolution I L K J) (i : I) (j : J i) :
    sol.assignedActs i j =
      @Finset.filter K (fun k ↦ sol.assign i j k = 1) (fun _ ↦ Classical.propDecidable _)
        Finset.univ := by rfl

@[simp, grind =]
theorem MLCPSolution.mem_assignedActs_iff [Fintype K]
    (sol : MLCPSolution I L K J) (i : I) (j : J i) (k : K) :
    k ∈ sol.assignedActs i j ↔ sol.assign i j k = 1 := by
  simp [MLCPSolution.assignedActs_def]

/-- When `sol.assign i j` is binary, summing durations over `sol.assignedActs i j` agrees with the
weighted MLCP duration sum `∑ k : K, sol.assign i j k * inst.dur k`. -/
theorem MLCPSolution.sum_assignedActs_dur_eq [Fintype K]
    (inst : MLCPInstance I L K J) (sol : MLCPSolution I L K J) (i : I) (j : J i)
    (hBin : ∀ k, IsBinary (sol.assign i j k)) :
    ∑ k ∈ sol.assignedActs i j, inst.dur k = ∑ k : K, sol.assign i j k * inst.dur k := by
  have hsub : ∑ k ∈ sol.assignedActs i j, sol.assign i j k * inst.dur k =
      ∑ k : K, sol.assign i j k * inst.dur k := by
    refine Finset.sum_subset (Finset.subset_univ _) fun k _ hnot ↦ ?_
    rw [MLCPSolution.mem_assignedActs_iff] at hnot
    rw [(hBin k).eq_zero_of_ne_one hnot, zero_mul]
  rw [← hsub]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  rw [(sol.mem_assignedActs_iff i j k).mp hk, one_mul]

/-- Set of maintenance jobs $Q_\rho(s)$ extracted from an `MLCPSolution` `sol` for maintenance shift
`s` (`04_APP.tex`, line 30; `05_MSLCP.tex`, line 43): contains one job
`⟨i, j, sol.assignedActs i j⟩` for each MO `(i, j)` assigned to shift `s` with at least one assigned
maintenance activity. -/
noncomputable def shiftMaintJobs [Fintype I] [Fintype K] [∀ i, Fintype (J i)]
    (inst : MLCPInstance I L K J) (sol : MLCPSolution I L K J) (s : MaintenanceShift L) :
    Finset (MaintJob I K J) :=
  (@Finset.filter (Σ i : I, J i)
    (fun p ↦ (sol.assignedActs p.1 p.2).Nonempty ∧ inst.moShift p.1 p.2 = s)
    (fun _ ↦ Classical.propDecidable _) Finset.univ).map
    ⟨fun p ↦ ⟨p.1, p.2, sol.assignedActs p.1 p.2⟩,
      fun p₁ p₂ h ↦ by cases p₁; cases p₂; cases h; rfl⟩

lemma shiftMaintJobs_def [Fintype I] [Fintype K] [∀ i, Fintype (J i)]
    (inst : MLCPInstance I L K J) (sol : MLCPSolution I L K J) (s : MaintenanceShift L) :
    shiftMaintJobs inst sol s =
      (@Finset.filter (Σ i : I, J i)
        (fun p ↦ (sol.assignedActs p.1 p.2).Nonempty ∧ inst.moShift p.1 p.2 = s)
        (fun _ ↦ Classical.propDecidable _) Finset.univ).map
        ⟨fun p ↦ ⟨p.1, p.2, sol.assignedActs p.1 p.2⟩,
          fun p₁ p₂ h ↦ by cases p₁; cases p₂; cases h; rfl⟩ := by rfl

/-- Characterization of membership in $Q_\rho(s)$ (`shiftMaintJobs inst sol s`). -/
@[simp, grind =]
theorem mem_shiftMaintJobs_iff [Fintype I] [Fintype K] [∀ i, Fintype (J i)]
    (inst : MLCPInstance I L K J) (sol : MLCPSolution I L K J)
    (s : MaintenanceShift L) (a : MaintJob I K J) :
    a ∈ shiftMaintJobs inst sol s ↔
      a.acts = sol.assignedActs a.unit a.mo ∧
        a.acts.Nonempty ∧
        inst.moShift a.unit a.mo = s := by
  rw [shiftMaintJobs_def, Finset.mem_map]
  constructor
  · rintro ⟨⟨i, j⟩, hp, hEq⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
    cases hEq
    exact ⟨rfl, hp.1, hp.2⟩
  · rintro ⟨hacts, hne, hshift⟩
    refine ⟨⟨a.unit, a.mo⟩, ?_, ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨hacts ▸ hne, hshift⟩
    · cases a
      dsimp only at hacts ⊢
      rw [hacts]
      rfl

/-- Uniqueness of jobs in `shiftMaintJobs inst sol s` per `(unit, mo)` opportunity. -/
theorem eq_of_mem_shiftMaintJobs [Fintype I] [Fintype K] [∀ i, Fintype (J i)]
    {inst : MLCPInstance I L K J} {sol : MLCPSolution I L K J} {s : MaintenanceShift L}
    {a₁ a₂ : MaintJob I K J}
    (ha₁ : a₁ ∈ shiftMaintJobs inst sol s) (ha₂ : a₂ ∈ shiftMaintJobs inst sol s)
    (hu : a₁.unit = a₂.unit) (hm : HEq a₁.mo a₂.mo) :
    a₁ = a₂ := by
  rcases a₁ with ⟨i₁, j₁, acts₁⟩
  rcases a₂ with ⟨i₂, j₂, acts₂⟩
  dsimp only at hu hm
  subst hu
  cases eq_of_heq hm
  have h₁ := (mem_shiftMaintJobs_iff inst sol s _).mp ha₁ |>.1
  have h₂ := (mem_shiftMaintJobs_iff inst sol s _).mp ha₂ |>.1
  dsimp only at h₁ h₂
  rw [h₁, h₂]

/-- Sigma-pair form of `(unit, mo)` uniqueness in `shiftMaintJobs inst sol s`. -/
theorem eq_of_mem_shiftMaintJobs_of_sigma_eq [Fintype I] [Fintype K] [∀ i, Fintype (J i)]
    {inst : MLCPInstance I L K J} {sol : MLCPSolution I L K J} {s : MaintenanceShift L}
    {a₁ a₂ : MaintJob I K J}
    (ha₁ : a₁ ∈ shiftMaintJobs inst sol s) (ha₂ : a₂ ∈ shiftMaintJobs inst sol s)
    (hsig : (⟨a₁.unit, a₁.mo⟩ : Σ i, J i) = ⟨a₂.unit, a₂.mo⟩) :
    a₁ = a₂ := by
  injection hsig with hu hm
  exact eq_of_mem_shiftMaintJobs ha₁ ha₂ hu hm

/-- Every feasible MLCP solution `sol` produces a valid job set `shiftMaintJobs inst sol s` for each
maintenance shift `s` (by the MLCP MO duration constraint `eq:M11-c4`). -/
theorem isValidJobSet_shiftMaintJobs [Fintype I] [Fintype L] [Fintype K] [∀ i, Fintype (J i)]
    (inst : MLCPInstance I L K J) (sol : MLCPSolution I L K J)
    (hfeas : IsMLCPFeasible inst sol) (s : MaintenanceShift L) :
    IsValidJobSet inst (shiftMaintJobs inst sol s) := by
  intro a ha
  obtain ⟨hacts, hne, _⟩ := (mem_shiftMaintJobs_iff inst sol s a).mp ha
  refine ⟨hne, ?_⟩
  have hdur : inst.jobDuration a = ∑ k : K, sol.assign a.unit a.mo k * inst.dur k := by
    rw [MLCPInstance.jobDuration_def, hacts,
      sol.sum_assignedActs_dur_eq inst a.unit a.mo (fun k ↦ hfeas.assignBin a.unit a.mo k)]
  linarith [hfeas.moDuration a.unit a.mo]

/-- Per-shift `APPInstance` over $Q_\rho(s)$ (`shiftMaintJobs inst sol s`) induced by a feasible
MLCP solution (`04_APP.tex`, Section 4.2; `05_MSLCP.tex`, line 43). -/
@[expose]
noncomputable def shiftAPPInstance [Fintype I] [Fintype L] [Fintype K] [∀ i, Fintype (J i)]
    (inst : MLCPInstance I L K J) (sol : MLCPSolution I L K J)
    (hfeas : IsMLCPFeasible inst sol) (s : MaintenanceShift L) :
    APPInstance (shiftMaintJobs inst sol s) :=
  inst.jobSetAPPInstance (shiftMaintJobs inst sol s) (isValidJobSet_shiftMaintJobs inst sol hfeas s)

lemma shiftAPPInstance_def [Fintype I] [Fintype L] [Fintype K] [∀ i, Fintype (J i)]
    (inst : MLCPInstance I L K J) (sol : MLCPSolution I L K J)
    (hfeas : IsMLCPFeasible inst sol) (s : MaintenanceShift L) :
    shiftAPPInstance inst sol hfeas s =
      inst.jobSetAPPInstance (shiftMaintJobs inst sol s)
        (isValidJobSet_shiftMaintJobs inst sol hfeas s) := by rfl

private lemma daytime_shift_job_in_window [Fintype I] [Fintype L] [Fintype K] [∀ i, Fintype (J i)]
    (inst : MLCPInstance I L K J) (sol : MLCPSolution I L K J)
    (hfeas : IsMLCPFeasible inst sol) (s : MaintenanceShift L)
    (hw : s.window = .daytime)
    (hstart : ∀ a ∈ shiftMaintJobs inst sol s, inst.shiftStart s ≤ inst.startTime a.unit a.mo)
    (q : shiftMaintJobs inst sol s) :
    inst.shiftStart s ≤ (shiftAPPInstance inst sol hfeas s).release q ∧
      (shiftAPPInstance inst sol hfeas s).deadline q ≤
        inst.shiftStart s + (inst.δN - inst.δD) := by
  obtain ⟨_, _, hmoS⟩ := (mem_shiftMaintJobs_iff inst sol s q.1).mp q.2
  have hvalid := isValidJobSet_shiftMaintJobs inst sol hfeas s q.1 q.2
  refine ⟨?_, ?_⟩
  · simp only [shiftAPPInstance_def, MLCPInstance.jobSetAPPInstance_release]
    exact (hstart q.1 q.2).trans (inst.startTime_le_moJobRelease hvalid.2)
  · simp only [shiftAPPInstance_def, MLCPInstance.jobSetAPPInstance_deadline]
    have hendLt : inst.endTime q.1.unit q.1.mo < inst.shiftEnd s :=
      lt_of_lt_of_eq (inst.endTime_lt_shiftEnd q.1.unit q.1.mo) (congrArg inst.shiftEnd hmoS)
    have hlen : inst.shiftLength s = inst.δN - inst.δD := inst.shiftLength_of_daytime hw
    rw [MLCPInstance.shiftLength_def] at hlen
    linarith

/-- Daytime shift specialization of Equation (`eq:capacity_optimalM`) (`04_APP.tex`, lines 43–46):
for any daytime shift `s` on a nonnegative reference day (`0 ≤ s.refDay`) whose assigned jobs start
at or after `inst.shiftStart s`, `Mbar ≥ optimalMomentsBound (shiftMaintJobs inst sol s)
(inst.δN - inst.δD) (min_{k ∈ K} v_k)` suffices for exact equivalence between continuous
`APPFeasible` and literal `SatisfiesAPPMILP`. -/
theorem appFeasible_shiftAPPInstance_iff_milp_of_daytime
    [Fintype I] [Fintype L] [Fintype K] [Nonempty K] [∀ i, Fintype (J i)]
    (inst : MLCPInstance I L K J) (sol : MLCPSolution I L K J)
    (hfeas : IsMLCPFeasible inst sol) (s : MaintenanceShift L) (Nbar Mbar : ℕ)
    (hw : s.window = .daytime) (href : 0 ≤ s.refDay)
    (hstart : ∀ a ∈ shiftMaintJobs inst sol s, inst.shiftStart s ≤ inst.startTime a.unit a.mo)
    (hMbar :
      optimalMomentsBound (shiftMaintJobs inst sol s) (inst.δN - inst.δD)
        (Finset.univ.inf' Finset.univ_nonempty inst.dur) ≤ Mbar) :
    APPFeasible (shiftAPPInstance inst sol hfeas s) Nbar ↔
      ∃ milpSol : APPMILPSolution (shiftMaintJobs inst sol s) Nbar Mbar,
        SatisfiesAPPMILP (shiftAPPInstance inst sol hfeas s) milpSol :=
  appFeasible_iff_exists_satisfiesAPPMILP_of_shift (shiftAPPInstance inst sol hfeas s) Nbar Mbar
    (inst.shiftStart_nonneg_of_refDay_nonneg href) (by linarith [inst.hShift.2.1])
    ((Finset.lt_inf'_iff _).mpr fun k _ ↦ inst.hDurPos k)
    (fun q ↦ inst.inf_dur_le_jobDuration ((mem_shiftMaintJobs_iff inst sol s q.1).mp q.2).2.1)
    (daytime_shift_job_in_window inst sol hfeas s hw hstart) hMbar

/-- Daytime shift minimum-objective equivalence for Equation (`eq:capacity_optimalM`): under the
same daytime shift conditions, `appMinTeams (shiftAPPInstance inst sol hfeas s) Nbar = k` coincides
with the minimum objective value of `SatisfiesAPPMILP` at moment count `Mbar`. -/
theorem appMinTeams_shiftAPPInstance_eq_coe_iff_milp_of_daytime
    [Fintype I] [Fintype L] [Fintype K] [Nonempty K] [∀ i, Fintype (J i)]
    (inst : MLCPInstance I L K J) (sol : MLCPSolution I L K J)
    (hfeas : IsMLCPFeasible inst sol) (s : MaintenanceShift L) (Nbar Mbar k : ℕ)
    (hw : s.window = .daytime) (href : 0 ≤ s.refDay)
    (hstart : ∀ a ∈ shiftMaintJobs inst sol s, inst.shiftStart s ≤ inst.startTime a.unit a.mo)
    (hMbar :
      optimalMomentsBound (shiftMaintJobs inst sol s) (inst.δN - inst.δD)
        (Finset.univ.inf' Finset.univ_nonempty inst.dur) ≤ Mbar) :
    appMinTeams (shiftAPPInstance inst sol hfeas s) Nbar = (k : WithTop ℕ) ↔
      (∃ milpSol : APPMILPSolution (shiftMaintJobs inst sol s) Nbar Mbar,
        SatisfiesAPPMILP (shiftAPPInstance inst sol hfeas s) milpSol ∧ milpSol.objective = k) ∧
      ∀ milpSol : APPMILPSolution (shiftMaintJobs inst sol s) Nbar Mbar,
        SatisfiesAPPMILP (shiftAPPInstance inst sol hfeas s) milpSol →
          (k : ℝ) ≤ milpSol.objective :=
  appMinTeams_eq_coe_iff_exists_min_milp_of_shift (shiftAPPInstance inst sol hfeas s) Nbar Mbar k
    (inst.shiftStart_nonneg_of_refDay_nonneg href) (by linarith [inst.hShift.2.1])
    ((Finset.lt_inf'_iff _).mpr fun k _ ↦ inst.hDurPos k)
    (fun q ↦ inst.inf_dur_le_jobDuration ((mem_shiftMaintJobs_iff inst sol s q.1).mp q.2).2.1)
    (daytime_shift_job_in_window inst sol hfeas s hw hstart) hMbar

/-- Concrete 2-unit non-vacuity witness for `shiftMaintJobs`, `shiftAPPInstance`, and
`appFeasible_shiftAPPInstance_iff_milp_of_daytime`: on daytime shift `s = ⟨0, .daytime, 0⟩`
(`[7, 19)`), two rolling stock units each have a `2`-hour maintenance job on `[8, 10]`, yielding
`(shiftMaintJobs inst sol s).card = 2`, `1`-team APP infeasibility, and `2`-team literal MILP
feasibility at `Mbar = optimalMomentsBound (shiftMaintJobs inst sol s) (inst.δN - inst.δD)
(min_{k ∈ K} v_k)`. -/
theorem exists_daytime_shift_app_milp_witness :
    ∃ (inst : MLCPInstance (Fin 2) (Fin 1) (Fin 1) (fun _ ↦ Fin 1))
      (sol : MLCPSolution (Fin 2) (Fin 1) (Fin 1) (fun _ ↦ Fin 1))
      (hfeas : IsMLCPFeasible inst sol),
      let s : MaintenanceShift (Fin 1) := ⟨0, .daytime, 0⟩
      let Mbar := optimalMomentsBound (shiftMaintJobs inst sol s) (inst.δN - inst.δD)
        (Finset.univ.inf' Finset.univ_nonempty inst.dur)
      (shiftMaintJobs inst sol s).card = 2 ∧
      (∀ a ∈ shiftMaintJobs inst sol s, inst.shiftStart s ≤ inst.startTime a.unit a.mo) ∧
      ¬ APPFeasible (shiftAPPInstance inst sol hfeas s) 1 ∧
      ∃ milpSol : APPMILPSolution (shiftMaintJobs inst sol s) 2 Mbar,
        SatisfiesAPPMILP (shiftAPPInstance inst sol hfeas s) milpSol := by
  let inst : MLCPInstance (Fin 2) (Fin 1) (Fin 1) (fun _ ↦ Fin 1) :=
    { horizon := 24
      loc := fun _ _ ↦ 0
      startTime := fun _ _ ↦ 8
      endTime := fun _ _ ↦ 10
      δD := MLCPInstance.defaultDayStart
      δN := MLCPInstance.defaultNightStart
      dur := fun _ ↦ 2
      maxInterval := fun _ ↦ 24
      initElapsed := fun _ _ ↦ 0
      maxDayLocs := 1
      eps := 1 / 1000
      hHorizonPos := by norm_num
      hWindow := fun _ _ ↦ by norm_num
      hShift := MLCPInstance.defaultShift_valid
      hDurPos := fun _ ↦ by norm_num
      hMaxIntPos := fun _ ↦ by norm_num
      hEpsPos := by norm_num }
  let sol : MLCPSolution (Fin 2) (Fin 1) (Fin 1) (fun _ ↦ Fin 1) :=
    { openDay := fun _ ↦ 1
      openNight := fun _ ↦ 1
      assign := fun _ _ _ ↦ 1 }
  have hfeas : IsMLCPFeasible inst sol :=
    { openDayBin := fun _ ↦ Optimization.isBinary_one
      openNightBin := fun _ ↦ Optimization.isBinary_one
      assignBin := fun _ _ _ ↦ Optimization.isBinary_one
      dayLocBudget := by simp [sol, inst]
      moDuration := fun _ _ ↦ by simp [sol, inst]; norm_num
      locOpen := fun _ _ _ ↦ by simp [sol]
      initCoverage := fun i k ↦ by
        fin_cases k
        have hmem : (0 : Fin 1) ∈ inst.initialWindow i 0 := by
          rw [MLCPInstance.mem_initialWindow_iff]; norm_num [inst]
        simpa [sol] using Finset.single_le_sum (f := fun p ↦ sol.assign i p 0)
          (fun _ _ ↦ by simp [sol]) hmem
      succCoverage := fun _ _ _ hhor ↦ by simp [inst] at hhor; linarith }
  let s : MaintenanceShift (Fin 1) := ⟨0, .daytime, 0⟩
  have hmod10 : mod24 (10 : ℝ) = 10 := mod24_eq_of_mem_Ico ⟨by norm_num, by norm_num⟩
  have hday : ∀ i : Fin 2, inst.isDaytimeMO i 0 := fun i ↦ by
    rw [MLCPInstance.isDaytimeMO_iff]
    change (7 : ℝ) ≤ mod24 10 ∧ mod24 10 < 19
    rw [hmod10]; norm_num
  have hmoS : ∀ i : Fin 2, inst.moShift i 0 = s := fun i ↦ by
    ext
    · rfl
    · exact (inst.moShift_window_eq_daytime_iff i 0).mpr (hday i)
    · rw [MLCPInstance.moShift_refDay, inst.moRefDay_of_daytime (hday i)]
      exact Int.floor_eq_iff.mpr ⟨by norm_num [inst], by norm_num [inst]⟩
  have hacts : ∀ i : Fin 2, sol.assignedActs i 0 = {0} := fun i ↦ by
    ext k; fin_cases k; simp [sol]
  let a₀ : MaintJob (Fin 2) (Fin 1) (fun _ ↦ Fin 1) := ⟨0, 0, {0}⟩
  let a₁ : MaintJob (Fin 2) (Fin 1) (fun _ ↦ Fin 1) := ⟨1, 0, {0}⟩
  have hSetEq : shiftMaintJobs inst sol s = {a₀, a₁} := by
    ext ⟨i, j, acts⟩
    obtain rfl : j = 0 := Subsingleton.elim j 0
    rw [mem_shiftMaintJobs_iff]
    dsimp only
    rw [hacts i, hmoS i]
    fin_cases i <;> simp +contextual [a₀, a₁]
  have hCard : (shiftMaintJobs inst sol s).card = 2 := by
    rw [hSetEq, Finset.card_pair (by decide : a₀ ≠ a₁)]
  have hD7 : MLCPInstance.defaultDayStart = 7 := rfl
  have hStart : ∀ a ∈ shiftMaintJobs inst sol s, inst.shiftStart s ≤ inst.startTime a.unit a.mo :=
    fun a _ ↦ by
      simp only [s, MLCPInstance.shiftStart_mk_daytime, inst, hD7]
      norm_num
  have hNot1 : ¬ APPFeasible (shiftAPPInstance inst sol hfeas s) 1 := by
    rintro ⟨sched, hWin, hDisj⟩
    let q₀ : shiftMaintJobs inst sol s := ⟨a₀, hSetEq ▸ by simp⟩
    let q₁ : shiftMaintJobs inst sol s := ⟨a₁, hSetEq ▸ by simp⟩
    have hne : q₀ ≠ q₁ := fun h ↦ by injection Subtype.mk.inj h with h0; exact Fin.zero_ne_one h0
    have hw0 := hWin q₀
    have hw1 := hWin q₁
    simp only [Scheduling.isInTimeWindow_iff, shiftAPPInstance_def,
      MLCPInstance.jobSetAPPInstance_release, MLCPInstance.jobSetAPPInstance_deadline,
      MLCPInstance.jobSetAPPInstance_duration] at hw0 hw1
    dsimp only [q₀, q₁, a₀, a₁] at hw0 hw1
    rw [inst.moJobRelease_of_daytime (hday 0)] at hw0
    rw [inst.moJobRelease_of_daytime (hday 1)] at hw1
    have hd0 : inst.jobDuration ⟨0, 0, {0}⟩ = 2 := by simp [inst]
    have hd1 : inst.jobDuration ⟨1, 0, {0}⟩ = 2 := by simp [inst]
    rcases hDisj q₀ q₁ hne (Subsingleton.elim _ _) with h01 | h10
    · simp only [shiftAPPInstance_def, MLCPInstance.jobSetAPPInstance_duration] at h01
      dsimp only [q₀, a₀] at h01
      linarith [hw0.1, hw1.2, h01, hd0, hd1, (rfl : inst.startTime 0 0 = 8),
        (rfl : inst.endTime 1 0 = 10)]
    · simp only [shiftAPPInstance_def, MLCPInstance.jobSetAPPInstance_duration] at h10
      dsimp only [q₁, a₁] at h10
      linarith [hw1.1, hw0.2, h10, hd0, hd1, (rfl : inst.startTime 1 0 = 8),
        (rfl : inst.endTime 0 0 = 10)]
  have hFeas2 : APPFeasible (shiftAPPInstance inst sol hfeas s) 2 := by
    have hc : Fintype.card (shiftMaintJobs inst sol s) ≤ 2 := by rw [Fintype.card_coe, hCard]
    exact (appFeasible_card (shiftAPPInstance inst sol hfeas s)).mono_teams hc
  have hMilp := (appFeasible_shiftAPPInstance_iff_milp_of_daytime inst sol hfeas s 2 _
    rfl le_rfl hStart le_rfl).mp hFeas2
  exact ⟨inst, sol, hfeas, hCard, hStart, hNot1, hMilp⟩

end ShiftJobs

end JobExtraction

end Papers.arxiv_2103_00454

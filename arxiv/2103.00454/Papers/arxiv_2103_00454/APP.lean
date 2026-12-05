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

public import PaperLib.Optimization.Scheduling.TimeWindow
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Order.Floor.Defs
public import Mathlib.Data.Fintype.Card
public import Mathlib.Order.WithBot

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.List.Sort
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Activity Planning Problem (APP): Continuous Scheduling, Moment Capacity, and MILP Equivalence

Formalizes the Activity Planning Problem (APP) model, moment-count capacity bound, continuous
non-preemptive multi-team schedule feasibility, minimum team-count objective, and mixed-integer
linear programming (MILP) equivalence for railway rolling stock maintenance scheduling under
standard Lean axioms.

## Main declarations

- **Job instances and restriction**: `APPInstance`, `APPInstance.isInTimeWindow_release`,
  `APPInstance.release_lt_deadline`, `APPInstance.window_nonempty`, `APPInstance.restrict`,
  `APPInstance.restrict_release`, `APPInstance.restrict_deadline`,
  `APPInstance.restrict_duration`.
- **Moment capacity bound**: `optimalMomentsBound`, `optimalMomentsBound_def`,
  `optimalMomentsBound_apply`, `optimalMomentsBound_le_card`, `optimalMomentsBound_le_ceil`,
  `card_teamJobs_le_optimalMomentsBound`.
- **Continuous non-preemptive multi-team schedules**: `APPSchedule`, `APPSchedule.endTime`,
  `APPSchedule.teamJobs`, `IsAPPValid`, `isAPPValid_def`, `isAPPValid_iff`, `APPFeasible`,
  `appFeasible_def`, `appFeasible_iff`, `APPFeasible.mono_teams`, `APPFeasible.mono_subset`,
  `APPFeasible.empty`, `not_appFeasible_zero_of_nonempty`, `appFeasible_card`.
- **Minimum team-count objective**: `appMinTeams`, `appMinTeams_def`, `appMinTeams_eq_top_iff`,
  `appMinTeams_lt_top_iff`, `appMinTeams_le_of_feasible`, `appFeasible_of_appMinTeams_eq_coe`,
  `appMinTeams_eq_coe_iff`, `appMinTeams_le_coe_Nbar`, `appMinTeams_mono_subset`,
  `appMinTeams_anti_teams`.
- **Literal and inactive-moment-guarded APP MILP models**: `APPMILPSolution`,
  `APPMILPSolution.objective`, `APPMILPSolution.activeTeams`, `SatisfiesAPPMILP`,
  `satisfiesAPPMILP_def`, `satisfiesAPPMILP_iff`, `SatisfiesAPPMILPRepaired`,
  `satisfiesAPPMILPRepaired_def`, `satisfiesAPPMILPRepaired_iff`,
  `SatisfiesAPPMILP.toRepaired`.
- **MILP-to-schedule soundness and schedule-to-MILP completeness**:
  `SatisfiesAPPMILPRepaired.toSchedule`, `SatisfiesAPPMILPRepaired.isAPPValid_toSchedule`,
  `SatisfiesAPPMILPRepaired.appFeasible`, `SatisfiesAPPMILPRepaired.appFeasible_activeTeams`,
  `SatisfiesAPPMILP.toSchedule`, `SatisfiesAPPMILP.isAPPValid_toSchedule`,
  `SatisfiesAPPMILP.appFeasible`, `SatisfiesAPPMILP.appFeasible_activeTeams`,
  `IsAPPValid.toMILPRepaired`, `IsAPPValid.toMILP_suffix`,
  `appFeasible_iff_exists_satisfiesAPPMILP`, `appFeasible_iff_exists_satisfiesAPPMILPRepaired`,
  `appFeasible_iff_exists_satisfiesAPPMILP_of_shift`,
  `appMinTeams_eq_coe_iff_exists_min_milp`,
  `appMinTeams_eq_coe_iff_exists_min_milp_of_shift`.
- **Inactive-moment discrepancy and non-vacuity witnesses**:
  `exists_app_milp_inactive_moment_counterexample`,
  `exists_nontrivial_app_feasible_and_infeasible`.

## Source correspondence

Corresponds to Section 4 (`04_APP.tex`, lines 28–50 and 102–123) and the minimum team-count
notation $\mathbf{APP}(Q, \overline{N}) \in \mathbb{N} \cup \{\infty\}$ of Section 5.2
(`05_MSLCP.tex`, line 43) of `arXiv:2103.00454v1`:

- `04_APP.tex`, lines 30–33 (`\paragraph{Jobs}`): `APPInstance`, `APPInstance.restrict`.
- `04_APP.tex`, lines 34–40 (`\paragraph{Teams}`, `\paragraph{Scheduling}`): `APPSchedule`,
  `IsAPPValid`, `APPFeasible`, `appFeasible_card`.
- `04_APP.tex`, lines 43–46, Eq. (`eq:capacity_optimalM`): `optimalMomentsBound`,
  `card_teamJobs_le_optimalMomentsBound`, `appFeasible_iff_exists_satisfiesAPPMILP_of_shift`,
  `appMinTeams_eq_coe_iff_exists_min_milp_of_shift`.
- `04_APP.tex`, lines 48–50 (`\paragraph{Objective}`) and `05_MSLCP.tex`, line 43:
  `appMinTeams`, `appMinTeams_eq_top_iff`, `appMinTeams_lt_top_iff`.
- `04_APP.tex`, lines 102–122, Eqs. (`eq:APP-obj`)–(`eq:APP-binary`): `APPMILPSolution`,
  `SatisfiesAPPMILP`, `SatisfiesAPPMILPRepaired`, `SatisfiesAPPMILP.toSchedule`,
  `IsAPPValid.toMILP_suffix`, `appFeasible_iff_exists_satisfiesAPPMILP`,
  `appMinTeams_eq_coe_iff_exists_min_milp`.

## Formalization Notes

1. **Typographical index in binary domain constraint (`04_APP.tex`, line 118, `eq:APP-binary`)**:
   Line 104 defines $y_n \in \{0, 1\}$ indexed by team $n \in N$ (used as $y_n$ in `eq:APP-obj`
   and `eq:APP-5`), whereas `eq:APP-binary` writes $y_{nm} \in \{0, 1\}$. Formalized as `y :
   Fin Nbar → ℝ` with `Optimization.IsBinary (sol.y n)`.
2. **Inactive trailing moment over-constraint (`04_APP.tex`, lines 113–114, `eq:APP-1` and
   `eq:APP-2`)**: When a moment $m + 1$ has no assigned job ($\sum_{q \in Q} z_{n,m+1,q} = 0$),
   `eq:APP-1` forces $s_{n,m+1} = 0$, while `eq:APP-2` requires
   $s_{n,m+1} \geq s_{nm} + \sum_{q \in Q} z_{nmq} v_q$. Whenever team $n$ schedules a job with
   positive completion time at moment $m$ and leaves moment $m + 1$ empty, no real vector $s$
   satisfies both constraints simultaneously (`exists_app_milp_inactive_moment_counterexample`).
   For nonnegative release times ($r_q \geq 0$), placing a team's assigned jobs in the *trailing*
   moments of $\{0, \dots, \overline{M} - 1\}$ keeps all inactive moments at the prefix with
   $s_{nm} = 0$, restoring feasibility equivalence (`IsAPPValid.toMILP_suffix`,
   `appFeasible_iff_exists_satisfiesAPPMILP`); `SatisfiesAPPMILPRepaired` guards `eq:APP-2`
   across active moments unconditionally.
-/

@[expose] public section

namespace Papers.arxiv_2103_00454

open Optimization (IsBinary)
open Scheduling (IsInTimeWindow)

/-! ### 1. Job instances and subset restriction -/

/-- An instance of the Activity Planning Problem (APP) over a job index type `Q`: each job `q : Q`
has a release time `release q`, a deadline `deadline q`, and a strictly positive processing
duration `duration q` fitting within `[release q, deadline q]`. -/
structure APPInstance (Q : Type*) where
  /-- Earliest allowed start time $r_q \in \mathbb{R}$ of job `q`. -/
  release : Q → ℝ
  /-- Latest allowed completion time $t_q \in \mathbb{R}$ of job `q`. -/
  deadline : Q → ℝ
  /-- Uninterrupted processing duration $v_q > 0$ of job `q`. -/
  duration : Q → ℝ
  /-- Every job has strictly positive duration. -/
  hDurPos : ∀ q : Q, 0 < duration q
  /-- Every job fits within its release-to-deadline interval: $r_q + v_q \leq t_q$. -/
  hWindow : ∀ q : Q, release q + duration q ≤ deadline q

namespace APPInstance

variable {Q : Type*}

/-- Every job in an `APPInstance` has a valid start time at its release time `inst.release q`. -/
theorem isInTimeWindow_release (inst : APPInstance Q) (q : Q) :
    IsInTimeWindow (inst.release q) (inst.deadline q) (inst.duration q) (inst.release q) :=
  ⟨le_rfl, inst.hWindow q⟩

/-- Every job's release time is strictly less than its deadline. -/
theorem release_lt_deadline (inst : APPInstance Q) (q : Q) :
    inst.release q < inst.deadline q :=
  lt_of_lt_of_le (lt_add_of_pos_right (inst.release q) (inst.hDurPos q)) (inst.hWindow q)

/-- Every job's feasible start-time interval `[release q, deadline q - duration q]` is nonempty. -/
theorem window_nonempty (inst : APPInstance Q) (q : Q) :
    ∃ t : ℝ, IsInTimeWindow (inst.release q) (inst.deadline q) (inst.duration q) t :=
  ⟨inst.release q, inst.isInTimeWindow_release q⟩

/-- Restrict an `APPInstance Q` to a finite subset of jobs `S : Finset Q` (viewed as the subtype
`S`). -/
def restrict (inst : APPInstance Q) (S : Finset Q) : APPInstance S where
  release q := inst.release q.1
  deadline q := inst.deadline q.1
  duration q := inst.duration q.1
  hDurPos q := inst.hDurPos q.1
  hWindow q := inst.hWindow q.1

@[simp, grind =]
lemma restrict_release (inst : APPInstance Q) (S : Finset Q) (q : S) :
    (inst.restrict S).release q = inst.release q.1 := rfl

@[simp, grind =]
lemma restrict_deadline (inst : APPInstance Q) (S : Finset Q) (q : S) :
    (inst.restrict S).deadline q = inst.deadline q.1 := rfl

@[simp, grind =]
lemma restrict_duration (inst : APPInstance Q) (S : Finset Q) (q : S) :
    (inst.restrict S).duration q = inst.duration q.1 := rfl

end APPInstance

/-! ### 2. Moment-count capacity bound -/

section MomentBound

/-- Upper bound $\overline{M} = \min(\lceil \mathrm{shiftLen} / \mathrm{minActDur} \rceil, |Q|)$
on the number of sequential job-start moments required per maintenance team during a shift of
length `shiftLen` when every job duration is at least `minActDur`. -/
noncomputable def optimalMomentsBound (Q : Type*) [Fintype Q] (shiftLen minActDur : ℝ) : ℕ :=
  min (Nat.ceil (shiftLen / minActDur)) (Fintype.card Q)

lemma optimalMomentsBound_def (Q : Type*) [Fintype Q] (shiftLen minActDur : ℝ) :
    optimalMomentsBound Q shiftLen minActDur =
      min (Nat.ceil (shiftLen / minActDur)) (Fintype.card Q) := rfl

@[simp, grind =]
lemma optimalMomentsBound_apply (Q : Type*) [Fintype Q] (shiftLen minActDur : ℝ) :
    optimalMomentsBound Q shiftLen minActDur =
      min (Nat.ceil (shiftLen / minActDur)) (Fintype.card Q) := rfl

/-- `optimalMomentsBound` never exceeds the total number of jobs `Fintype.card Q`. -/
theorem optimalMomentsBound_le_card (Q : Type*) [Fintype Q] (shiftLen minActDur : ℝ) :
    optimalMomentsBound Q shiftLen minActDur ≤ Fintype.card Q :=
  min_le_right _ _

/-- `optimalMomentsBound` never exceeds `Nat.ceil (shiftLen / minActDur)`. -/
theorem optimalMomentsBound_le_ceil (Q : Type*) [Fintype Q] (shiftLen minActDur : ℝ) :
    optimalMomentsBound Q shiftLen minActDur ≤ Nat.ceil (shiftLen / minActDur) :=
  min_le_left _ _

/-- Telescoping upper bound `(L.map dur).sum ≤ T_end - start a` along a non-overlapping chain
`a :: xs` ending by `T_end`. -/
private lemma chain_sum_le_end_sub_start {Q : Type*} (dur start : Q → ℝ) (T_end : ℝ) :
    ∀ (a : Q) (xs : List Q),
      (∀ q ∈ a :: xs, start q + dur q ≤ T_end) →
      (∀ (i : ℕ) (hi : i + 1 < (a :: xs).length),
        start (a :: xs)[i] + dur (a :: xs)[i] ≤ start (a :: xs)[i + 1]) →
      ((a :: xs).map dur).sum ≤ T_end - start a
  | a, [], hW, _ => by
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
      linarith [hW a (List.mem_singleton.mpr rfl)]
  | a, b :: ys, hW, hC => by
      have h01 : start a + dur a ≤ start b := hC 0 (by simp)
      have hSub := chain_sum_le_end_sub_start dur start T_end b ys
        (fun q hq ↦ hW q (List.mem_cons_of_mem a hq))
        (fun i hi ↦ hC (i + 1) (Nat.succ_lt_succ hi))
      simp only [List.map_cons, List.sum_cons] at hSub ⊢
      linarith

/-- Lower bound `(L.length : ℝ) * minActDur ≤ (L.map dur).sum` when every job has duration at
least `minActDur`. -/
private lemma list_length_mul_le_sum_duration {Q : Type*} (dur : Q → ℝ) {minActDur : ℝ}
    (hDurLower : ∀ q : Q, minActDur ≤ dur q) :
    ∀ L : List Q, (L.length : ℝ) * minActDur ≤ (L.map dur).sum
  | [] => by simp
  | a :: xs => by
      have ih := list_length_mul_le_sum_duration dur hDurLower xs
      simp only [List.length_cons, List.map_cons, List.sum_cons, Nat.cast_add, Nat.cast_one]
      linarith [hDurLower a]

/-- Any set `T` of pairwise non-overlapping jobs assigned to a single maintenance team within a
common shift interval `[S0, S0 + shiftLen]`, where every job has duration at least `minActDur > 0`,
has cardinality at most `optimalMomentsBound Q shiftLen minActDur`. -/
theorem card_teamJobs_le_optimalMomentsBound {Q : Type*} [Fintype Q]
    (inst : APPInstance Q) {shiftLen minActDur S0 : ℝ}
    (hMinPos : 0 < minActDur) (hShiftNonneg : 0 ≤ shiftLen)
    (hDurLower : ∀ q : Q, minActDur ≤ inst.duration q)
    (T : Finset Q) (start : Q → ℝ)
    (hInShift : ∀ q ∈ T, IsInTimeWindow S0 (S0 + shiftLen) (inst.duration q) (start q))
    (hDisj : ∀ q₁ ∈ T, ∀ q₂ ∈ T, q₁ ≠ q₂ →
      start q₁ + inst.duration q₁ ≤ start q₂ ∨ start q₂ + inst.duration q₂ ≤ start q₁) :
    T.card ≤ optimalMomentsBound Q shiftLen minActDur := by
  classical
  refine le_min ?_ (Finset.card_le_univ T)
  let ows : Q → ℝ := start
  let owe : Q → ℝ := fun q ↦ start q + inst.duration q
  let trans : Q → Q → ℝ := fun _ _ ↦ 0
  have hpos : ∀ a ∈ T, ∀ b ∈ T, a ≠ b → 0 < (owe a - ows a) + trans a b := fun a _ _ _ _ ↦ by
    dsimp only [ows, owe, trans]; linarith [inst.hDurPos a]
  have hpair : ∀ a ∈ T, ∀ b ∈ T, a ≠ b →
      Scheduling.IsPairwiseTransitionFeasible ows owe trans a b := fun a ha b hb hne ↦ by
    rcases hDisj a ha b hb hne with hab | hba
    · exact Or.inl (by simp [Scheduling.isCompatibleOrder_iff, ows, owe, trans, hab])
    · exact Or.inr (by simp [Scheduling.isCompatibleOrder_iff, ows, owe, trans, hba])
  obtain ⟨L, hnodup, htoFinset, _, _, hconsec⟩ :=
    Scheduling.exists_sorted_chain_of_pairwiseTransitionFeasible hpos hpair
  have hCardEq : T.card = L.length := by
    rw [← htoFinset, List.toFinset_card_of_nodup hnodup]
  have hSumUpper : (L.map inst.duration).sum ≤ shiftLen := by
    cases L with
    | nil => simp [hShiftNonneg]
    | cons a xs =>
      have haT : a ∈ T := htoFinset ▸ List.mem_toFinset.mpr (List.mem_cons_self ..)
      have haStart : S0 ≤ start a := (hInShift a haT).1
      have hChain := chain_sum_le_end_sub_start inst.duration start (S0 + shiftLen) a xs
        (fun q hq ↦ (hInShift q (htoFinset ▸ List.mem_toFinset.mpr hq)).2)
        (fun i hi ↦ by
          simpa only [Scheduling.isCompatibleOrder_iff, ows, owe, trans, add_zero]
            using hconsec i hi)
      linarith
  have hMulLe : (T.card : ℝ) * minActDur ≤ shiftLen := by
    rw [hCardEq]
    exact (list_length_mul_le_sum_duration inst.duration hDurLower L).trans hSumUpper
  have hCeil : Nat.ceil (T.card : ℝ) ≤ Nat.ceil (shiftLen / minActDur) :=
    Nat.ceil_mono ((le_div_iff₀ hMinPos).mpr hMulLe)
  rwa [Nat.ceil_natCast (R := ℝ)] at hCeil

end MomentBound

/-! ### 3. Continuous non-preemptive multi-team schedule feasibility -/

section ContinuousSchedule

/-- A continuous multi-team schedule for job set `Q` across `Nbar` available maintenance teams:
assigns each job `q` to a single team `team q : Fin Nbar` and a start time `start q : ℝ`. -/
structure APPSchedule (Q : Type*) (Nbar : ℕ) where
  /-- Assigned maintenance team for each job `q`. -/
  team : Q → Fin Nbar
  /-- Scheduled start time for each job `q`. -/
  start : Q → ℝ

namespace APPSchedule

variable {Q : Type*} {Nbar : ℕ}

/-- Completion time `sched.start q + inst.duration q` of job `q` under `sched`. -/
def endTime (inst : APPInstance Q) (sched : APPSchedule Q Nbar) (q : Q) : ℝ :=
  sched.start q + inst.duration q

@[simp, grind =]
lemma endTime_apply (inst : APPInstance Q) (sched : APPSchedule Q Nbar) (q : Q) :
    sched.endTime inst q = sched.start q + inst.duration q := rfl

/-- Finite set of jobs assigned to team `n` by `sched`. -/
noncomputable def teamJobs [Fintype Q] (sched : APPSchedule Q Nbar) (n : Fin Nbar) : Finset Q :=
  @Finset.filter Q (fun q ↦ sched.team q = n) (fun _ ↦ Classical.propDecidable _) Finset.univ

lemma mem_teamJobs_iff [Fintype Q] (sched : APPSchedule Q Nbar) (n : Fin Nbar) (q : Q) :
    q ∈ sched.teamJobs n ↔ sched.team q = n := by
  simp [teamJobs]

end APPSchedule

/-- Validity of a continuous multi-team schedule `sched` for an `APPInstance`: every job executes
within its release-to-deadline time window (`IsInTimeWindow`), and distinct jobs assigned to the
same maintenance team do not overlap in time. -/
def IsAPPValid {Q : Type*} (inst : APPInstance Q) {Nbar : ℕ} (sched : APPSchedule Q Nbar) :
    Prop :=
  (∀ q : Q, IsInTimeWindow (inst.release q) (inst.deadline q) (inst.duration q) (sched.start q)) ∧
    ∀ q₁ q₂ : Q, q₁ ≠ q₂ → sched.team q₁ = sched.team q₂ →
      sched.start q₁ + inst.duration q₁ ≤ sched.start q₂ ∨
        sched.start q₂ + inst.duration q₂ ≤ sched.start q₁

lemma isAPPValid_def {Q : Type*} (inst : APPInstance Q) {Nbar : ℕ} (sched : APPSchedule Q Nbar) :
    IsAPPValid inst sched =
      ((∀ q : Q,
          IsInTimeWindow (inst.release q) (inst.deadline q) (inst.duration q) (sched.start q)) ∧
        ∀ q₁ q₂ : Q, q₁ ≠ q₂ → sched.team q₁ = sched.team q₂ →
          sched.start q₁ + inst.duration q₁ ≤ sched.start q₂ ∨
            sched.start q₂ + inst.duration q₂ ≤ sched.start q₁) := rfl

@[simp, grind =]
lemma isAPPValid_iff {Q : Type*} (inst : APPInstance Q) {Nbar : ℕ} (sched : APPSchedule Q Nbar) :
    IsAPPValid inst sched ↔
      (∀ q : Q,
          IsInTimeWindow (inst.release q) (inst.deadline q) (inst.duration q) (sched.start q)) ∧
        ∀ q₁ q₂ : Q, q₁ ≠ q₂ → sched.team q₁ = sched.team q₂ →
          sched.start q₁ + inst.duration q₁ ≤ sched.start q₂ ∨
            sched.start q₂ + inst.duration q₂ ≤ sched.start q₁ := Iff.rfl

/-- An `APPInstance` is feasible with `Nbar` available maintenance teams if there exists a valid
continuous non-preemptive schedule `APPSchedule Q Nbar`. -/
def APPFeasible {Q : Type*} (inst : APPInstance Q) (Nbar : ℕ) : Prop :=
  ∃ sched : APPSchedule Q Nbar, IsAPPValid inst sched

lemma appFeasible_def {Q : Type*} (inst : APPInstance Q) (Nbar : ℕ) :
    APPFeasible inst Nbar = ∃ sched : APPSchedule Q Nbar, IsAPPValid inst sched := rfl

@[simp, grind =]
lemma appFeasible_iff {Q : Type*} (inst : APPInstance Q) (Nbar : ℕ) :
    APPFeasible inst Nbar ↔ ∃ sched : APPSchedule Q Nbar, IsAPPValid inst sched := Iff.rfl

/-- Adding available maintenance teams preserves APP feasibility. -/
theorem APPFeasible.mono_teams {Q : Type*} {inst : APPInstance Q} {N₁ N₂ : ℕ}
    (hN : N₁ ≤ N₂) (hFeas : APPFeasible inst N₁) : APPFeasible inst N₂ := by
  rcases hFeas with ⟨sched, hWin, hDisj⟩
  refine ⟨⟨fun q ↦ Fin.castLE hN (sched.team q), sched.start⟩, hWin, ?_⟩
  intro q₁ q₂ hne hteam
  exact hDisj q₁ q₂ hne ((Fin.castLE_injective hN) hteam)

/-- Restricting to a subset of jobs `S : Finset Q` preserves APP feasibility for the same team
budget `Nbar`. -/
theorem APPFeasible.mono_subset {Q : Type*} {inst : APPInstance Q} {Nbar : ℕ}
    (S : Finset Q) (hFeas : APPFeasible inst Nbar) : APPFeasible (inst.restrict S) Nbar := by
  rcases hFeas with ⟨sched, hWin, hDisj⟩
  refine ⟨⟨fun q ↦ sched.team q.1, fun q ↦ sched.start q.1⟩, fun q ↦ hWin q.1, ?_⟩
  intro q₁ q₂ hne hteam
  exact hDisj q₁.1 q₂.1 (fun h ↦ hne (Subtype.ext h)) hteam

/-- Any empty job set `Q` is trivially APP-feasible for every team count `Nbar` (including
`Nbar = 0`). -/
theorem APPFeasible.empty {Q : Type*} (inst : APPInstance Q) (Nbar : ℕ) [IsEmpty Q] :
    APPFeasible inst Nbar :=
  ⟨⟨isEmptyElim, isEmptyElim⟩, fun q ↦ isEmptyElim q, fun q₁ ↦ isEmptyElim q₁⟩

/-- With `0` available teams, a nonempty job set `Q` has no valid APP schedule. -/
theorem not_appFeasible_zero_of_nonempty {Q : Type*} (inst : APPInstance Q) [Nonempty Q] :
    ¬ APPFeasible inst 0 := by
  rintro ⟨sched, _⟩
  exact Fin.elim0 (sched.team (Classical.arbitrary Q))

/-- Every finite job instance `Q` is APP-feasible with `Fintype.card Q` teams by assigning each job
to its own dedicated team at its release time. -/
theorem appFeasible_card {Q : Type*} [Fintype Q] (inst : APPInstance Q) :
    APPFeasible inst (Fintype.card Q) := by
  let e : Q ≃ Fin (Fintype.card Q) := Fintype.equivFin Q
  exact ⟨⟨e, inst.release⟩, inst.isInTimeWindow_release,
    fun _ _ hne hteam ↦ absurd (e.injective hteam) hne⟩

end ContinuousSchedule

/-! ### 4. Minimum team-count objective `appMinTeams` -/

section MinTeams

/-- Minimum number of maintenance teams `k ≤ Nbar` required to feasibly schedule `inst`, or `⊤`
(`∞`) when `inst` is infeasible with `Nbar` teams, matching $\mathbf{APP}(Q, \overline{N})$. -/
noncomputable def appMinTeams {Q : Type*} (inst : APPInstance Q) (Nbar : ℕ) :
    WithTop ℕ :=
  @dite (WithTop ℕ) (APPFeasible inst Nbar) (Classical.propDecidable _)
    (fun h ↦ ↑(@Nat.find (fun k ↦ k ≤ Nbar ∧ APPFeasible inst k)
      (fun _ ↦ Classical.propDecidable _) ⟨Nbar, le_rfl, h⟩))
    (fun _ ↦ ⊤)

lemma appMinTeams_def {Q : Type*} (inst : APPInstance Q) (Nbar : ℕ) :
    appMinTeams inst Nbar =
      @dite (WithTop ℕ) (APPFeasible inst Nbar) (Classical.propDecidable _)
        (fun h ↦ ↑(@Nat.find (fun k ↦ k ≤ Nbar ∧ APPFeasible inst k)
          (fun _ ↦ Classical.propDecidable _) ⟨Nbar, le_rfl, h⟩))
        (fun _ ↦ ⊤) := rfl

/-- `appMinTeams inst Nbar = ⊤` if and only if `inst` is infeasible for `Nbar` teams. -/
@[simp, grind =]
theorem appMinTeams_eq_top_iff {Q : Type*} (inst : APPInstance Q) (Nbar : ℕ) :
    appMinTeams inst Nbar = ⊤ ↔ ¬ APPFeasible inst Nbar := by
  rw [appMinTeams_def]
  split_ifs with h
  · exact ⟨fun hTop ↦ absurd hTop WithTop.coe_ne_top, fun hNot ↦ absurd h hNot⟩
  · exact ⟨fun _ ↦ h, fun _ ↦ rfl⟩

/-- `appMinTeams inst Nbar < ⊤` if and only if `inst` is feasible for `Nbar` teams. -/
@[simp, grind =]
theorem appMinTeams_lt_top_iff {Q : Type*} (inst : APPInstance Q) (Nbar : ℕ) :
    appMinTeams inst Nbar < ⊤ ↔ APPFeasible inst Nbar := by
  rw [WithTop.lt_top_iff_ne_top, not_iff_comm, appMinTeams_eq_top_iff]

/-- Any feasible team count `k ≤ Nbar` upper-bounds `appMinTeams inst Nbar`. -/
theorem appMinTeams_le_of_feasible {Q : Type*} {inst : APPInstance Q} {k Nbar : ℕ}
    (hk : k ≤ Nbar) (hFeas : APPFeasible inst k) :
    appMinTeams inst Nbar ≤ (k : WithTop ℕ) := by
  have hN : APPFeasible inst Nbar := hFeas.mono_teams hk
  rw [appMinTeams_def, dite_eq_left hN]
  exact WithTop.coe_le_coe.mpr (@Nat.find_min' (fun m ↦ m ≤ Nbar ∧ APPFeasible inst m)
    (fun _ ↦ Classical.propDecidable _) ⟨Nbar, le_rfl, hN⟩ k ⟨hk, hFeas⟩)

/-- Whenever `inst` is feasible for `Nbar` teams, `appMinTeams inst Nbar ≤ Nbar`. -/
theorem appMinTeams_le_coe_Nbar {Q : Type*} {inst : APPInstance Q} {Nbar : ℕ}
    (hFeas : APPFeasible inst Nbar) :
    appMinTeams inst Nbar ≤ (Nbar : WithTop ℕ) :=
  appMinTeams_le_of_feasible le_rfl hFeas

/-- If `appMinTeams inst Nbar = (k : WithTop ℕ)`, then `k ≤ Nbar` and `APPFeasible inst k`. -/
theorem appFeasible_of_appMinTeams_eq_coe {Q : Type*} {inst : APPInstance Q}
    {Nbar k : ℕ} (hEq : appMinTeams inst Nbar = (k : WithTop ℕ)) :
    k ≤ Nbar ∧ APPFeasible inst k := by
  have hFeasN : APPFeasible inst Nbar := by
    by_contra hNot
    exact WithTop.coe_ne_top (hEq.symm.trans ((appMinTeams_eq_top_iff inst Nbar).mpr hNot))
  rw [appMinTeams_def, dite_eq_left hFeasN] at hEq
  have hkEq := WithTop.coe_inj.mp hEq
  subst hkEq
  exact @Nat.find_spec (fun m ↦ m ≤ Nbar ∧ APPFeasible inst m)
    (fun _ ↦ Classical.propDecidable _) ⟨Nbar, le_rfl, hFeasN⟩

/-- Characterization of `appMinTeams inst Nbar = (k : WithTop ℕ)` as the least feasible team count
within `Nbar`. -/
theorem appMinTeams_eq_coe_iff {Q : Type*} (inst : APPInstance Q) (Nbar k : ℕ) :
    appMinTeams inst Nbar = (k : WithTop ℕ) ↔
      k ≤ Nbar ∧ APPFeasible inst k ∧ ∀ m < k, ¬ APPFeasible inst m := by
  constructor
  · intro hEq
    obtain ⟨hkN, hFeasK⟩ := appFeasible_of_appMinTeams_eq_coe hEq
    refine ⟨hkN, hFeasK, fun m hm hFeasM ↦ ?_⟩
    have hLe := appMinTeams_le_of_feasible (hm.le.trans hkN) hFeasM
    rw [hEq] at hLe
    exact absurd (WithTop.coe_le_coe.mp hLe) (not_le.mpr hm)
  · rintro ⟨hkN, hFeasK, hMin⟩
    have hUpper := appMinTeams_le_of_feasible hkN hFeasK
    have hLtTop := (appMinTeams_lt_top_iff inst Nbar).mpr (hFeasK.mono_teams hkN)
    rcases WithTop.ne_top_iff_exists.mp hLtTop.ne with ⟨m, hmEq⟩
    obtain ⟨_, hFeasM⟩ := appFeasible_of_appMinTeams_eq_coe hmEq.symm
    have hkm : k ≤ m := not_lt.mp fun hlt ↦ hMin m hlt hFeasM
    rw [← hmEq] at hUpper ⊢
    exact WithTop.coe_inj.mpr (le_antisymm (WithTop.coe_le_coe.mp hUpper) hkm)

/-- Subset monotonicity of `appMinTeams`: restricting to a subset of jobs `S : Finset Q` never
increases the minimum number of required teams. -/
theorem appMinTeams_mono_subset {Q : Type*} (inst : APPInstance Q) (S : Finset Q)
    (Nbar : ℕ) :
    appMinTeams (inst.restrict S) Nbar ≤ appMinTeams inst Nbar := by
  by_cases hFeas : APPFeasible inst Nbar
  · rcases WithTop.ne_top_iff_exists.mp ((appMinTeams_lt_top_iff inst Nbar).mpr hFeas).ne with
      ⟨k, hkEq⟩
    obtain ⟨hkN, hFeasK⟩ := appFeasible_of_appMinTeams_eq_coe hkEq.symm
    exact hkEq ▸ appMinTeams_le_of_feasible hkN (hFeasK.mono_subset S)
  · exact ((appMinTeams_eq_top_iff inst Nbar).mpr hFeas).symm ▸ le_top

/-- Increasing the maximum team budget `N₁ ≤ N₂` can only lower `appMinTeams` (turning `⊤` into a
finite team count once the budget becomes large enough). -/
theorem appMinTeams_anti_teams {Q : Type*} (inst : APPInstance Q) {N₁ N₂ : ℕ}
    (hN : N₁ ≤ N₂) :
    appMinTeams inst N₂ ≤ appMinTeams inst N₁ := by
  by_cases hFeas : APPFeasible inst N₁
  · rcases WithTop.ne_top_iff_exists.mp ((appMinTeams_lt_top_iff inst N₁).mpr hFeas).ne with
      ⟨k, hkEq⟩
    obtain ⟨hkN₁, hFeasK⟩ := appFeasible_of_appMinTeams_eq_coe hkEq.symm
    exact hkEq ▸ appMinTeams_le_of_feasible (hkN₁.trans hN) hFeasK
  · exact ((appMinTeams_eq_top_iff inst N₁).mpr hFeas).symm ▸ le_top

end MinTeams

/-! ### 5. Literal and inactive-moment-guarded APP MILP formulations -/

section MILPFormulation

/-- Candidate variable assignment for the APP mixed-integer linear program over job set `Q`,
`Nbar` teams, and `Mbar` moments per team:
- `z n m q`: binary indicator that team `n` processes job `q` at moment `m`,
- `s n m`: start time of moment `m` for team `n`,
- `y n`: binary indicator that team `n` is active. -/
structure APPMILPSolution (Q : Type*) (Nbar Mbar : ℕ) where
  /-- Binary moment-to-job assignment $z_{nmq} \in \{0, 1\}$. -/
  z : Fin Nbar → Fin Mbar → Q → ℝ
  /-- Continuous moment start time $s_{nm} \in \mathbb{R}$. -/
  s : Fin Nbar → Fin Mbar → ℝ
  /-- Binary active-team indicator $y_n \in \{0, 1\}$. -/
  y : Fin Nbar → ℝ

namespace APPMILPSolution

variable {Q : Type*} {Nbar Mbar : ℕ}

/-- APP MILP objective $\sum_{n \in N} y_n$ counting the number of activated maintenance teams. -/
def objective (sol : APPMILPSolution Q Nbar Mbar) : ℝ :=
  ∑ n : Fin Nbar, sol.y n

@[simp, grind =]
lemma objective_apply (sol : APPMILPSolution Q Nbar Mbar) :
    sol.objective = ∑ n : Fin Nbar, sol.y n := rfl

/-- Finite set of active teams `{n | sol.y n = 1}`. -/
noncomputable def activeTeams (sol : APPMILPSolution Q Nbar Mbar) : Finset (Fin Nbar) :=
  @Finset.filter (Fin Nbar) (fun n ↦ sol.y n = 1) (fun _ ↦ Classical.propDecidable _) Finset.univ

lemma mem_activeTeams_iff (sol : APPMILPSolution Q Nbar Mbar) (n : Fin Nbar) :
    n ∈ sol.activeTeams ↔ sol.y n = 1 := by
  simp [activeTeams]

/-- When every `sol.y n` is binary, `sol.objective` equals the cardinality of `sol.activeTeams`. -/
theorem objective_eq_card_activeTeams (sol : APPMILPSolution Q Nbar Mbar)
    (hy : ∀ n : Fin Nbar, IsBinary (sol.y n)) :
    sol.objective = (sol.activeTeams.card : ℝ) := by
  classical
  have hFilterEq : sol.activeTeams = Finset.univ.filter (fun n ↦ sol.y n = 1) := by
    ext n; simp [mem_activeTeams_iff]
  rw [objective_apply, hFilterEq, Finset.card_eq_sum_ones, Nat.cast_sum, Nat.cast_one,
    Finset.sum_filter]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  rcases hy n with h0 | h1
  · simp [h0]
  · simp [h1]

end APPMILPSolution

/-- Literal APP mixed-integer linear programming constraint system over `Nbar` teams and `Mbar`
moments per team:
1. Binary domains `IsBinary (sol.z n m q)` and `IsBinary (sol.y n)`.
2. Moment time-window bounds:
   `∑ q, z n m q * release q ≤ s n m ≤ ∑ q, z n m q * (deadline q - duration q)`.
3. Consecutive moment start-time separation:
   `s n m + ∑ q, z n m q * duration q ≤ s n (m + 1)` for `m + 1 < Mbar`.
4. Exact job assignment: `∑ n, ∑ m, z n m q = 1` for every job `q`.
5. Moment unit capacity: `∑ q, z n m q ≤ 1` for every `(n, m)`.
6. Team activation coupling: `0 ≤ ∑ m, ∑ q, (y n - z n m q)` for every team `n`. -/
def SatisfiesAPPMILP {Q : Type*} [Fintype Q] (inst : APPInstance Q) {Nbar Mbar : ℕ}
    (sol : APPMILPSolution Q Nbar Mbar) : Prop :=
  (∀ n m q, IsBinary (sol.z n m q)) ∧
  (∀ n, IsBinary (sol.y n)) ∧
  (∀ n m, (∑ q : Q, sol.z n m q * inst.release q ≤ sol.s n m) ∧
    (sol.s n m ≤ ∑ q : Q, sol.z n m q * (inst.deadline q - inst.duration q))) ∧
  (∀ (n : Fin Nbar) (m : Fin Mbar) (hm : m.val + 1 < Mbar),
    sol.s n m + ∑ q : Q, sol.z n m q * inst.duration q ≤ sol.s n ⟨m.val + 1, hm⟩) ∧
  (∀ q : Q, ∑ n : Fin Nbar, ∑ m : Fin Mbar, sol.z n m q = 1) ∧
  (∀ n m, ∑ q : Q, sol.z n m q ≤ 1) ∧
  (∀ n : Fin Nbar, 0 ≤ ∑ m : Fin Mbar, ∑ q : Q, (sol.y n - sol.z n m q))

lemma satisfiesAPPMILP_def {Q : Type*} [Fintype Q] (inst : APPInstance Q) {Nbar Mbar : ℕ}
    (sol : APPMILPSolution Q Nbar Mbar) :
    SatisfiesAPPMILP inst sol =
      ((∀ n m q, IsBinary (sol.z n m q)) ∧
      (∀ n, IsBinary (sol.y n)) ∧
      (∀ n m, (∑ q : Q, sol.z n m q * inst.release q ≤ sol.s n m) ∧
        (sol.s n m ≤ ∑ q : Q, sol.z n m q * (inst.deadline q - inst.duration q))) ∧
      (∀ (n : Fin Nbar) (m : Fin Mbar) (hm : m.val + 1 < Mbar),
        sol.s n m + ∑ q : Q, sol.z n m q * inst.duration q ≤ sol.s n ⟨m.val + 1, hm⟩) ∧
      (∀ q : Q, ∑ n : Fin Nbar, ∑ m : Fin Mbar, sol.z n m q = 1) ∧
      (∀ n m, ∑ q : Q, sol.z n m q ≤ 1) ∧
      (∀ n : Fin Nbar, 0 ≤ ∑ m : Fin Mbar, ∑ q : Q, (sol.y n - sol.z n m q))) := rfl

@[simp, grind =]
lemma satisfiesAPPMILP_iff {Q : Type*} [Fintype Q] (inst : APPInstance Q) {Nbar Mbar : ℕ}
    (sol : APPMILPSolution Q Nbar Mbar) :
    SatisfiesAPPMILP inst sol ↔
      (∀ n m q, IsBinary (sol.z n m q)) ∧
      (∀ n, IsBinary (sol.y n)) ∧
      (∀ n m, (∑ q : Q, sol.z n m q * inst.release q ≤ sol.s n m) ∧
        (sol.s n m ≤ ∑ q : Q, sol.z n m q * (inst.deadline q - inst.duration q))) ∧
      (∀ (n : Fin Nbar) (m : Fin Mbar) (hm : m.val + 1 < Mbar),
        sol.s n m + ∑ q : Q, sol.z n m q * inst.duration q ≤ sol.s n ⟨m.val + 1, hm⟩) ∧
      (∀ q : Q, ∑ n : Fin Nbar, ∑ m : Fin Mbar, sol.z n m q = 1) ∧
      (∀ n m, ∑ q : Q, sol.z n m q ≤ 1) ∧
      (∀ n : Fin Nbar, 0 ≤ ∑ m : Fin Mbar, ∑ q : Q, (sol.y n - sol.z n m q)) := Iff.rfl

/-- Inactive-moment-guarded APP MILP constraint system: identical to `SatisfiesAPPMILP` except that
sequential start-time separation is enforced across any ordered pair of *active* moments `m₁ < m₂`
(`∑ q, z n m₁ q = 1` and `∑ q, z n m₂ q = 1`), avoiding the clash with `s n m = 0` at unassigned
moments regardless of whether inactive moments appear at the prefix, middle, or suffix of
`{0, ..., Mbar - 1}`. -/
def SatisfiesAPPMILPRepaired {Q : Type*} [Fintype Q] (inst : APPInstance Q) {Nbar Mbar : ℕ}
    (sol : APPMILPSolution Q Nbar Mbar) : Prop :=
  (∀ n m q, IsBinary (sol.z n m q)) ∧
  (∀ n, IsBinary (sol.y n)) ∧
  (∀ n m, (∑ q : Q, sol.z n m q * inst.release q ≤ sol.s n m) ∧
    (sol.s n m ≤ ∑ q : Q, sol.z n m q * (inst.deadline q - inst.duration q))) ∧
  (∀ (n : Fin Nbar) (m₁ m₂ : Fin Mbar), m₁ < m₂ →
    ∑ q : Q, sol.z n m₁ q = 1 → ∑ q : Q, sol.z n m₂ q = 1 →
      sol.s n m₁ + ∑ q : Q, sol.z n m₁ q * inst.duration q ≤ sol.s n m₂) ∧
  (∀ q : Q, ∑ n : Fin Nbar, ∑ m : Fin Mbar, sol.z n m q = 1) ∧
  (∀ n m, ∑ q : Q, sol.z n m q ≤ 1) ∧
  (∀ n : Fin Nbar, 0 ≤ ∑ m : Fin Mbar, ∑ q : Q, (sol.y n - sol.z n m q))

lemma satisfiesAPPMILPRepaired_def {Q : Type*} [Fintype Q] (inst : APPInstance Q) {Nbar Mbar : ℕ}
    (sol : APPMILPSolution Q Nbar Mbar) :
    SatisfiesAPPMILPRepaired inst sol =
      ((∀ n m q, IsBinary (sol.z n m q)) ∧
      (∀ n, IsBinary (sol.y n)) ∧
      (∀ n m, (∑ q : Q, sol.z n m q * inst.release q ≤ sol.s n m) ∧
        (sol.s n m ≤ ∑ q : Q, sol.z n m q * (inst.deadline q - inst.duration q))) ∧
      (∀ (n : Fin Nbar) (m₁ m₂ : Fin Mbar), m₁ < m₂ →
        ∑ q : Q, sol.z n m₁ q = 1 → ∑ q : Q, sol.z n m₂ q = 1 →
          sol.s n m₁ + ∑ q : Q, sol.z n m₁ q * inst.duration q ≤ sol.s n m₂) ∧
      (∀ q : Q, ∑ n : Fin Nbar, ∑ m : Fin Mbar, sol.z n m q = 1) ∧
      (∀ n m, ∑ q : Q, sol.z n m q ≤ 1) ∧
      (∀ n : Fin Nbar, 0 ≤ ∑ m : Fin Mbar, ∑ q : Q, (sol.y n - sol.z n m q))) := rfl

@[simp, grind =]
lemma satisfiesAPPMILPRepaired_iff {Q : Type*} [Fintype Q] (inst : APPInstance Q) {Nbar Mbar : ℕ}
    (sol : APPMILPSolution Q Nbar Mbar) :
    SatisfiesAPPMILPRepaired inst sol ↔
      (∀ n m q, IsBinary (sol.z n m q)) ∧
      (∀ n, IsBinary (sol.y n)) ∧
      (∀ n m, (∑ q : Q, sol.z n m q * inst.release q ≤ sol.s n m) ∧
        (sol.s n m ≤ ∑ q : Q, sol.z n m q * (inst.deadline q - inst.duration q))) ∧
      (∀ (n : Fin Nbar) (m₁ m₂ : Fin Mbar), m₁ < m₂ →
        ∑ q : Q, sol.z n m₁ q = 1 → ∑ q : Q, sol.z n m₂ q = 1 →
          sol.s n m₁ + ∑ q : Q, sol.z n m₁ q * inst.duration q ≤ sol.s n m₂) ∧
      (∀ q : Q, ∑ n : Fin Nbar, ∑ m : Fin Mbar, sol.z n m q = 1) ∧
      (∀ n m, ∑ q : Q, sol.z n m q ≤ 1) ∧
      (∀ n : Fin Nbar, 0 ≤ ∑ m : Fin Mbar, ∑ q : Q, (sol.y n - sol.z n m q)) := Iff.rfl

/-- Along any solution satisfying consecutive start-time separation with nonnegative job durations,
`sol.s n` increases by at least `∑ q, sol.z n m₁ q * inst.duration q` across any strict moment step
`m₁ < m₂`. -/
private lemma s_step_mono_of_app2 {Q : Type*} [Fintype Q] (inst : APPInstance Q) {Nbar Mbar : ℕ}
    (sol : APPMILPSolution Q Nbar Mbar)
    (hz : ∀ n m q, IsBinary (sol.z n m q))
    (hSep : ∀ (n : Fin Nbar) (m : Fin Mbar) (hm : m.val + 1 < Mbar),
      sol.s n m + ∑ q : Q, sol.z n m q * inst.duration q ≤ sol.s n ⟨m.val + 1, hm⟩)
    (n : Fin Nbar) :
    ∀ {k₁ k₂ : ℕ} (hk : k₁ < k₂) (hk₂ : k₂ < Mbar),
      sol.s n ⟨k₁, hk.trans hk₂⟩ +
        ∑ q : Q, sol.z n ⟨k₁, hk.trans hk₂⟩ q * inst.duration q ≤ sol.s n ⟨k₂, hk₂⟩ := by
  intro k₁ k₂ hk hk₂
  induction k₂ with
  | zero => exact absurd hk (Nat.not_lt_zero k₁)
  | succ j ih =>
    rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hk) with hlt | rfl
    · have hj : j < Mbar := Nat.lt_of_succ_lt hk₂
      have hDurNonneg : 0 ≤ ∑ q : Q, sol.z n ⟨j, hj⟩ q * inst.duration q :=
        Finset.sum_nonneg fun q _ ↦ mul_nonneg (hz n ⟨j, hj⟩ q).nonneg (inst.hDurPos q).le
      linarith [ih hlt hj, hSep n ⟨j, hj⟩ hk₂]
    · exact hSep n ⟨k₁, Nat.lt_of_succ_lt hk₂⟩ hk₂

/-- Every solution of the literal APP MILP (`SatisfiesAPPMILP`) also satisfies the
inactive-moment-guarded APP MILP (`SatisfiesAPPMILPRepaired`). -/
theorem SatisfiesAPPMILP.toRepaired {Q : Type*} [Fintype Q] {inst : APPInstance Q}
    {Nbar Mbar : ℕ} {sol : APPMILPSolution Q Nbar Mbar} (h : SatisfiesAPPMILP inst sol) :
    SatisfiesAPPMILPRepaired inst sol := by
  rcases h with ⟨hz, hy, hWin, hSep, hAssign, hCap, hAct⟩
  exact ⟨hz, hy, hWin, fun n m₁ m₂ hm _ _ ↦ s_step_mono_of_app2 inst sol hz hSep n hm m₂.isLt,
    hAssign, hCap, hAct⟩

/-! ### 6. Equivalence between APP MILP feasibility and continuous multi-team schedules -/

/-- Binary sum-equals-one extraction: if `f : α → ℝ` is binary on `Finset.univ` and
`∑ a, f a = 1`, there exists `a₀` with `f a₀ = 1` and `f a = 0` for `a ≠ a₀`. -/
private lemma exists_unique_eq_one_of_sum_binary {α : Type*} [Fintype α] {f : α → ℝ}
    (hf : ∀ a, IsBinary (f a)) (hsum : ∑ a : α, f a = 1) :
    ∃ a₀ : α, f a₀ = 1 ∧ ∀ a : α, a ≠ a₀ → f a = 0 := by
  classical
  have hEx : ∃ a₀ : α, f a₀ = 1 := by
    by_contra hNone
    push Not at hNone
    have hZero : ∑ a : α, f a = 0 :=
      Finset.sum_eq_zero fun a _ ↦ (hf a).eq_zero_of_ne_one (hNone a)
    linarith
  rcases hEx with ⟨a₀, ha₀⟩
  refine ⟨a₀, ha₀, fun a hne ↦ ?_⟩
  by_contra hne0
  have ha1 : f a = 1 := (hf a).eq_one_of_ne_zero hne0
  have hsumPair : ∑ x ∈ ({a₀, a} : Finset α), f x = 2 := by
    rw [Finset.sum_pair hne.symm, ha₀, ha1]; norm_num
  linarith [Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ ({a₀, a} : Finset α))
    fun x _ _ ↦ (hf x).nonneg]

/-- Binary sum-at-most-one uniqueness: if `f : α → ℝ` is binary and `∑ a, f a ≤ 1`, then
`f a₁ = 1` implies `f a₂ = 0` for `a₂ ≠ a₁`. -/
private lemma eq_zero_of_ne_of_sum_binary_le_one {α : Type*} [Fintype α] {f : α → ℝ}
    (hf : ∀ a, IsBinary (f a)) (hsum : ∑ a : α, f a ≤ 1) {a₁ a₂ : α}
    (ha₁ : f a₁ = 1) (hne : a₂ ≠ a₁) : f a₂ = 0 := by
  classical
  by_contra hne0
  have ha₂ : f a₂ = 1 := (hf a₂).eq_one_of_ne_zero hne0
  have hsumPair : ∑ x ∈ ({a₁, a₂} : Finset α), f x = 2 := by
    rw [Finset.sum_pair hne.symm, ha₁, ha₂]; norm_num
  linarith [Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ ({a₁, a₂} : Finset α))
    fun x _ _ ↦ (hf x).nonneg]

/-- Unique `(team, moment)` extraction for each job `q` under binary `z` and exact job assignment
`∑ n, ∑ m, z n m q = 1`. -/
lemma SatisfiesAPPMILPRepaired.exists_assigned_moment {Q : Type*} [Fintype Q]
    {inst : APPInstance Q} {Nbar Mbar : ℕ} {sol : APPMILPSolution Q Nbar Mbar}
    (h : SatisfiesAPPMILPRepaired inst sol) (q : Q) :
    ∃ p : Fin Nbar × Fin Mbar, sol.z p.1 p.2 q = 1 ∧
      ∀ p' : Fin Nbar × Fin Mbar, p' ≠ p → sol.z p'.1 p'.2 q = 0 := by
  have hProdSum : ∑ p : Fin Nbar × Fin Mbar, sol.z p.1 p.2 q = 1 := by
    rw [Fintype.sum_prod_type]
    exact h.2.2.2.2.1 q
  exact exists_unique_eq_one_of_sum_binary (fun p ↦ h.1 p.1 p.2 q) hProdSum

/-- Extract a continuous multi-team `APPSchedule Q Nbar` from any solution satisfying
`SatisfiesAPPMILPRepaired`. -/
noncomputable def SatisfiesAPPMILPRepaired.toSchedule {Q : Type*} [Fintype Q]
    {inst : APPInstance Q} {Nbar Mbar : ℕ} {sol : APPMILPSolution Q Nbar Mbar}
    (h : SatisfiesAPPMILPRepaired inst sol) : APPSchedule Q Nbar where
  team q := (Classical.choose (h.exists_assigned_moment q)).1
  start q :=
    let p : Fin Nbar × Fin Mbar := Classical.choose (h.exists_assigned_moment q)
    sol.s p.1 p.2

/-- The schedule extracted by `SatisfiesAPPMILPRepaired.toSchedule` is valid (`IsAPPValid`) and
every job's assigned team lies in `sol.activeTeams` (`sol.y (sched.team q) = 1`). -/
theorem SatisfiesAPPMILPRepaired.isAPPValid_toSchedule {Q : Type*} [Fintype Q]
    {inst : APPInstance Q} {Nbar Mbar : ℕ} {sol : APPMILPSolution Q Nbar Mbar}
    (h : SatisfiesAPPMILPRepaired inst sol) :
    IsAPPValid inst h.toSchedule ∧ ∀ q : Q, h.toSchedule.team q ∈ sol.activeTeams := by
  classical
  let pick : Q → Fin Nbar × Fin Mbar := fun q ↦ Classical.choose (h.exists_assigned_moment q)
  have hPickOne : ∀ q : Q, sol.z (pick q).1 (pick q).2 q = 1 := fun q ↦
    (Classical.choose_spec (h.exists_assigned_moment q)).1
  rcases h with ⟨hz, hy, hWin, hSep, _, hCap, hAct⟩
  have hOtherZero : ∀ (q q' : Q), q' ≠ q → sol.z (pick q).1 (pick q).2 q' = 0 := fun q q' hne ↦
    eq_zero_of_ne_of_sum_binary_le_one (fun x ↦ hz (pick q).1 (pick q).2 x)
      (hCap (pick q).1 (pick q).2) (hPickOne q) hne
  have hSumMomentOne : ∀ q : Q, ∑ q' : Q, sol.z (pick q).1 (pick q).2 q' = 1 := fun q ↦ by
    rw [Finset.sum_eq_single q (fun q' _ hne ↦ hOtherZero q q' hne)
      (fun hnot ↦ absurd (Finset.mem_univ q) hnot), hPickOne q]
  have hWeightedSum : ∀ (q : Q) (f : Q → ℝ),
      ∑ q' : Q, sol.z (pick q).1 (pick q).2 q' * f q' = f q := fun q f ↦ by
    rw [Finset.sum_eq_single q (fun q' _ hne ↦ by rw [hOtherZero q q' hne, zero_mul])
      (fun hnot ↦ absurd (Finset.mem_univ q) hnot), hPickOne q, one_mul]
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · intro q
    have hw := hWin (pick q).1 (pick q).2
    rw [hWeightedSum q inst.release,
      hWeightedSum q (fun x ↦ inst.deadline x - inst.duration x)] at hw
    change IsInTimeWindow (inst.release q) (inst.deadline q) (inst.duration q)
      (sol.s (pick q).1 (pick q).2)
    exact ⟨hw.1, by linarith [hw.2]⟩
  · intro q₁ q₂ hne hteam
    change (pick q₁).1 = (pick q₂).1 at hteam
    have hm_ne : (pick q₁).2 ≠ (pick q₂).2 := fun hm_eq ↦ by
      have hz2 : sol.z (pick q₁).1 (pick q₁).2 q₂ = 1 := Prod.ext hteam hm_eq ▸ hPickOne q₂
      linarith [hOtherZero q₁ q₂ hne.symm]
    rcases lt_or_gt_of_ne hm_ne with hlt | hgt
    · left
      have hStep := hSep (pick q₁).1 (pick q₁).2 (pick q₂).2 hlt (hSumMomentOne q₁)
        (hteam ▸ hSumMomentOne q₂)
      rw [hWeightedSum q₁ inst.duration] at hStep
      change sol.s (pick q₁).1 (pick q₁).2 + inst.duration q₁ ≤ sol.s (pick q₂).1 (pick q₂).2
      exact hteam ▸ hStep
    · right
      have hStep := hSep (pick q₂).1 (pick q₂).2 (pick q₁).2 hgt (hSumMomentOne q₂)
        (hteam.symm ▸ hSumMomentOne q₁)
      rw [hWeightedSum q₂ inst.duration] at hStep
      change sol.s (pick q₂).1 (pick q₂).2 + inst.duration q₂ ≤ sol.s (pick q₁).1 (pick q₁).2
      exact hteam.symm ▸ hStep
  · intro q
    rw [APPMILPSolution.mem_activeTeams_iff]
    change sol.y (pick q).1 = 1
    by_contra hy_ne
    have hy0 : sol.y (pick q).1 = 0 := (hy (pick q).1).eq_zero_of_ne_one hy_ne
    have hNegSum : ∑ m : Fin Mbar, ∑ q' : Q, (sol.y (pick q).1 - sol.z (pick q).1 m q') ≤ -1 := by
      have hSub : ∀ m q', sol.y (pick q).1 - sol.z (pick q).1 m q' = -sol.z (pick q).1 m q' :=
        fun m q' ↦ by rw [hy0, zero_sub]
      simp_rw [hSub, Finset.sum_neg_distrib, neg_le_neg_iff]
      have hge : sol.z (pick q).1 (pick q).2 q ≤
          ∑ m : Fin Mbar, ∑ q' : Q, sol.z (pick q).1 m q' :=
        le_trans (Finset.single_le_sum (fun q' _ ↦ (hz (pick q).1 (pick q).2 q').nonneg)
          (Finset.mem_univ q))
          (Finset.single_le_sum
            (fun m _ ↦ Finset.sum_nonneg fun q' _ ↦ (hz (pick q).1 m q').nonneg)
            (Finset.mem_univ (pick q).2))
      linarith [hPickOne q]
    linarith [hAct (pick q).1]

/-- Soundness of `SatisfiesAPPMILPRepaired`: any repaired MILP solution certifies
`APPFeasible inst Nbar`. -/
theorem SatisfiesAPPMILPRepaired.appFeasible {Q : Type*} [Fintype Q] {inst : APPInstance Q}
    {Nbar Mbar : ℕ} {sol : APPMILPSolution Q Nbar Mbar} (h : SatisfiesAPPMILPRepaired inst sol) :
    APPFeasible inst Nbar :=
  ⟨h.toSchedule, h.isAPPValid_toSchedule.1⟩

/-- Active-team soundness of `SatisfiesAPPMILPRepaired`: any repaired MILP solution certifies
`APPFeasible inst sol.activeTeams.card` (hence `appMinTeams inst Nbar ≤ sol.activeTeams.card`). -/
theorem SatisfiesAPPMILPRepaired.appFeasible_activeTeams {Q : Type*} [Fintype Q]
    {inst : APPInstance Q} {Nbar Mbar : ℕ} {sol : APPMILPSolution Q Nbar Mbar}
    (h : SatisfiesAPPMILPRepaired inst sol) :
    APPFeasible inst sol.activeTeams.card := by
  obtain ⟨hValid, hMem⟩ := h.isAPPValid_toSchedule
  let e : sol.activeTeams ≃ Fin sol.activeTeams.card := sol.activeTeams.equivFin
  refine ⟨⟨fun q ↦ e ⟨h.toSchedule.team q, hMem q⟩, h.toSchedule.start⟩, hValid.1, ?_⟩
  intro q₁ q₂ hne hteam
  exact hValid.2 q₁ q₂ hne (congrArg Subtype.val (e.injective hteam))

/-- Extract a continuous multi-team `APPSchedule Q Nbar` from any literal MILP solution
(`SatisfiesAPPMILP`). -/
noncomputable def SatisfiesAPPMILP.toSchedule {Q : Type*} [Fintype Q] {inst : APPInstance Q}
    {Nbar Mbar : ℕ} {sol : APPMILPSolution Q Nbar Mbar} (h : SatisfiesAPPMILP inst sol) :
    APPSchedule Q Nbar :=
  h.toRepaired.toSchedule

/-- Validity and active-team containment for `SatisfiesAPPMILP.toSchedule`. -/
theorem SatisfiesAPPMILP.isAPPValid_toSchedule {Q : Type*} [Fintype Q] {inst : APPInstance Q}
    {Nbar Mbar : ℕ} {sol : APPMILPSolution Q Nbar Mbar} (h : SatisfiesAPPMILP inst sol) :
    IsAPPValid inst h.toSchedule ∧ ∀ q : Q, h.toSchedule.team q ∈ sol.activeTeams :=
  h.toRepaired.isAPPValid_toSchedule

/-- Every literal APP MILP solution certifies `APPFeasible inst Nbar`. -/
theorem SatisfiesAPPMILP.appFeasible {Q : Type*} [Fintype Q] {inst : APPInstance Q}
    {Nbar Mbar : ℕ} {sol : APPMILPSolution Q Nbar Mbar} (h : SatisfiesAPPMILP inst sol) :
    APPFeasible inst Nbar :=
  h.toRepaired.appFeasible

/-- Every literal APP MILP solution certifies `APPFeasible inst sol.activeTeams.card` (matching
the MILP objective `sol.objective = sol.activeTeams.card`). -/
theorem SatisfiesAPPMILP.appFeasible_activeTeams {Q : Type*} [Fintype Q] {inst : APPInstance Q}
    {Nbar Mbar : ℕ} {sol : APPMILPSolution Q Nbar Mbar} (h : SatisfiesAPPMILP inst sol) :
    APPFeasible inst sol.activeTeams.card :=
  h.toRepaired.appFeasible_activeTeams

/-- Sorted chain extraction for each team's jobs in a valid `APPSchedule`. -/
private lemma exists_team_sorted_list {Q : Type*} [Fintype Q] (inst : APPInstance Q) {Nbar : ℕ}
    {sched : APPSchedule Q Nbar} (hValid : IsAPPValid inst sched) (n : Fin Nbar) :
    ∃ L : List Q,
      L.Nodup ∧
      (∀ q : Q, q ∈ L ↔ q ∈ sched.teamJobs n) ∧
      L.length = (sched.teamJobs n).card ∧
      ∀ (i : ℕ) (hi : i + 1 < L.length),
        sched.start L[i] + inst.duration L[i] ≤ sched.start L[i + 1] := by
  classical
  let ows : Q → ℝ := sched.start
  let owe : Q → ℝ := fun q ↦ sched.start q + inst.duration q
  let trans : Q → Q → ℝ := fun _ _ ↦ 0
  have hpos : ∀ a ∈ sched.teamJobs n, ∀ b ∈ sched.teamJobs n, a ≠ b →
      0 < (owe a - ows a) + trans a b := fun a _ _ _ _ ↦ by
    dsimp only [ows, owe, trans]; linarith [inst.hDurPos a]
  have hpair : ∀ a ∈ sched.teamJobs n, ∀ b ∈ sched.teamJobs n, a ≠ b →
      Scheduling.IsPairwiseTransitionFeasible ows owe trans a b := fun a ha b hb hne ↦ by
    have hteam : sched.team a = sched.team b := by
      rw [(sched.mem_teamJobs_iff n a).mp ha, (sched.mem_teamJobs_iff n b).mp hb]
    rcases hValid.2 a b hne hteam with hab | hba
    · exact Or.inl (by simp [Scheduling.isCompatibleOrder_iff, ows, owe, trans, hab])
    · exact Or.inr (by simp [Scheduling.isCompatibleOrder_iff, ows, owe, trans, hba])
  obtain ⟨L, hnodup, htoFinset, _, _, hconsec⟩ :=
    Scheduling.exists_sorted_chain_of_pairwiseTransitionFeasible hpos hpair
  refine ⟨L, hnodup, fun q ↦ ?_, ?_, fun i hi ↦ ?_⟩
  · rw [← htoFinset, List.mem_toFinset]
  · rw [← htoFinset, List.toFinset_card_of_nodup hnodup]
  · simpa only [Scheduling.isCompatibleOrder_iff, ows, owe, trans, add_zero] using hconsec i hi

/-- Transitive separation across arbitrary index steps `a < b` along a sorted team job list `L`. -/
private lemma sorted_list_sep_of_lt {Q : Type*} (inst : APPInstance Q) (start : Q → ℝ)
    {L : List Q}
    (hChain : ∀ (i : ℕ) (hi : i + 1 < L.length), start L[i] + inst.duration L[i] ≤ start L[i + 1]) :
    ∀ {a b : ℕ} (hab : a < b) (hb : b < L.length),
      start (L[a]'(hab.trans hb)) + inst.duration (L[a]'(hab.trans hb)) ≤ start (L[b]'hb) := by
  intro a b hab hb
  induction b with
  | zero => exact absurd hab (Nat.not_lt_zero a)
  | succ k ih =>
    rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hab) with hlt | rfl
    · have hk : k < L.length := Nat.lt_of_succ_lt hb
      linarith [ih hlt hk, hChain k hb, (inst.hDurPos (L[k]'hk)).le]
    · exact hChain a hb

/-- Shared MILP construction from per-team sorted job lists `L n` placed starting at `offset n`
(with `offset n + (L n).length ≤ Mbar`): establishes `SatisfiesAPPMILPRepaired` and
`sol.objective = (Finset.univ.image sched.team).card` for arbitrary real release times. -/
private lemma build_milp_at_offset {Q : Type*} [Fintype Q]
    {inst : APPInstance Q} {Nbar : ℕ} (Mbar : ℕ)
    {sched : APPSchedule Q Nbar} (hValid : IsAPPValid inst sched)
    (L : Fin Nbar → List Q)
    (hSpec : ∀ n : Fin Nbar,
      (L n).Nodup ∧
      (∀ q : Q, q ∈ L n ↔ q ∈ sched.teamJobs n) ∧
      (L n).length = (sched.teamJobs n).card ∧
      ∀ (i : ℕ) (hi : i + 1 < (L n).length),
        sched.start (L n)[i] + inst.duration (L n)[i] ≤ sched.start (L n)[i + 1])
    (offset : Fin Nbar → ℕ)
    (hOffBound : ∀ n : Fin Nbar, offset n + (L n).length ≤ Mbar) :
    let activeMoment := fun (n : Fin Nbar) (m : Fin Mbar) ↦
      offset n ≤ m.val ∧ m.val - offset n < (L n).length
    let sol : APPMILPSolution Q Nbar Mbar :=
      { z := fun n m q ↦
          @dite ℝ (activeMoment n m) (Classical.propDecidable _)
            (fun hm ↦ @ite ℝ ((L n)[m.val - offset n]'hm.2 = q) (Classical.propDecidable _) 1 0)
            (fun _ ↦ 0)
        s := fun n m ↦
          @dite ℝ (activeMoment n m) (Classical.propDecidable _)
            (fun hm ↦ sched.start ((L n)[m.val - offset n]'hm.2))
            (fun _ ↦ 0)
        y := fun n ↦
          @ite ℝ (sched.teamJobs n).Nonempty (Classical.propDecidable _) 1 0 }
    SatisfiesAPPMILPRepaired inst sol ∧
      (∀ (n : Fin Nbar) (m : Fin Mbar) (f : Q → ℝ),
        ∑ q : Q, sol.z n m q * f q =
          @dite ℝ (activeMoment n m) (Classical.propDecidable _)
            (fun hm ↦ f ((L n)[m.val - offset n]'hm.2)) (fun _ ↦ 0)) ∧
      sol.objective = ((Finset.univ.image sched.team).card : ℝ) := by
  classical
  intro activeMoment sol
  have hzBin : ∀ n m q, IsBinary (sol.z n m q) := fun n m q ↦ by
    dsimp only [sol]; split_ifs <;> [exact Or.inr rfl; exact Or.inl rfl; exact Or.inl rfl]
  have hyBin : ∀ n, IsBinary (sol.y n) := fun n ↦ by
    dsimp only [sol]; split_ifs <;> [exact Or.inr rfl; exact Or.inl rfl]
  have hSumZ : ∀ (n : Fin Nbar) (m : Fin Mbar) (f : Q → ℝ),
      ∑ q : Q, sol.z n m q * f q =
        @dite ℝ (activeMoment n m) (Classical.propDecidable _)
          (fun hm ↦ f ((L n)[m.val - offset n]'hm.2)) (fun _ ↦ 0) := fun n m f ↦ by
    dsimp only [sol]
    split_ifs with hm
    · let q₀ : Q := (L n)[m.val - offset n]'hm.2
      rw [Finset.sum_eq_single q₀
        (fun q _ hne ↦ by simp [q₀, hne.symm])
        (fun hnot ↦ absurd (Finset.mem_univ q₀) hnot)]
      simp [q₀]
    · simp
  refine ⟨⟨hzBin, hyBin, ?_, ?_, ?_, ?_, ?_⟩, hSumZ, ?_⟩
  · intro n m
    rw [hSumZ n m inst.release, hSumZ n m (fun q ↦ inst.deadline q - inst.duration q)]
    dsimp only [sol]
    split_ifs with hm
    · have hqWin := hValid.1 ((L n)[m.val - offset n]'hm.2)
      exact ⟨hqWin.1, by linarith [hqWin.2]⟩
    · exact ⟨le_rfl, le_rfl⟩
  · intro n m₁ m₂ hlt hAct₁ hAct₂
    have h1 := hSumZ n m₁ (fun _ ↦ 1)
    have h2 := hSumZ n m₂ (fun _ ↦ 1)
    simp only [mul_one] at h1 h2
    rw [h1] at hAct₁; rw [h2] at hAct₂
    by_cases hm₁ : activeMoment n m₁
    swap
    · rw [dite_eq_right hm₁] at hAct₁; norm_num at hAct₁
    by_cases hm₂ : activeMoment n m₂
    swap
    · rw [dite_eq_right hm₂] at hAct₂; norm_num at hAct₂
    rw [hSumZ n m₁ inst.duration]
    dsimp only [sol]
    rw [dite_eq_left hm₁, dite_eq_left hm₁, dite_eq_left hm₂]
    have hSubLt : m₁.val - offset n < m₂.val - offset n := by
      have h1le := hm₁.1; have h2le := hm₂.1; have hltVal : m₁.val < m₂.val := hlt
      omega
    exact sorted_list_sep_of_lt inst sched.start (hSpec n).2.2.2 hSubLt hm₂.2
  · intro q
    let n₀ : Fin Nbar := sched.team q
    have hqMemL : q ∈ L n₀ := ((hSpec n₀).2.1 q).mpr ((sched.mem_teamJobs_iff n₀ q).mpr rfl)
    obtain ⟨i₀, hi₀, hGet₀⟩ := List.getElem_of_mem hqMemL
    have hm₀Lt : offset n₀ + i₀ < Mbar := by have := hOffBound n₀; omega
    let m₀ : Fin Mbar := ⟨offset n₀ + i₀, hm₀Lt⟩
    have hm₀Act : activeMoment n₀ m₀ :=
      ⟨Nat.le_add_right _ _, by dsimp only [m₀]; rw [Nat.add_sub_cancel_left]; exact hi₀⟩
    rw [Finset.sum_eq_single n₀]
    · rw [Finset.sum_eq_single m₀]
      · dsimp only [sol]
        rw [dite_eq_left hm₀Act]
        have hElemEq : (L n₀)[m₀.val - offset n₀]'hm₀Act.2 = q := by
          have hCongr : (L n₀)[m₀.val - offset n₀]'hm₀Act.2 = (L n₀)[i₀]'hi₀ := by
            congr 1; exact Nat.add_sub_cancel_left _ _
          rw [hCongr, hGet₀]
        exact ite_eq_left hElemEq
      · intro m _ hmNe
        dsimp only [sol]
        split_ifs with hm hEq
        · exfalso
          have hiEq : m.val - offset n₀ = i₀ :=
            (List.Nodup.getElem_inj_iff (hSpec n₀).1).mp (hEq.trans hGet₀.symm)
          apply hmNe; ext; dsimp only [m₀]; have := hm.1; omega
        · rfl
        · rfl
      · exact fun hnot ↦ absurd (Finset.mem_univ m₀) hnot
    · intro n _ hnNe
      refine Finset.sum_eq_zero fun m _ ↦ ?_
      dsimp only [sol]
      split_ifs with hm hEq
      · exfalso
        have hMemLn : q ∈ L n := hEq ▸ List.getElem_mem hm.2
        exact hnNe ((sched.mem_teamJobs_iff n q).mp (((hSpec n).2.1 q).mp hMemLn)).symm
      · rfl
      · rfl
    · exact fun hnot ↦ absurd (Finset.mem_univ n₀) hnot
  · intro n m
    have h1 := hSumZ n m (fun _ ↦ 1)
    simp only [mul_one] at h1
    rw [h1]; split_ifs <;> norm_num
  · intro n
    refine Finset.sum_nonneg fun m _ ↦ Finset.sum_nonneg fun q _ ↦ ?_
    dsimp only [sol]
    by_cases hNonempty : (sched.teamJobs n).Nonempty
    · rw [ite_eq_left hNonempty]; split_ifs <;> norm_num
    · rw [ite_eq_right hNonempty]
      split_ifs with hm hEq
      · exact absurd ⟨q, ((hSpec n).2.1 q).mp (hEq ▸ List.getElem_mem hm.2)⟩ hNonempty
      · norm_num
      · norm_num
  · rw [sol.objective_eq_card_activeTeams hyBin]
    norm_cast
    congr 1
    ext n
    rw [APPMILPSolution.mem_activeTeams_iff, Finset.mem_image]
    dsimp only [sol]
    constructor
    · intro hy1
      by_cases hNonempty : (sched.teamJobs n).Nonempty
      · rcases hNonempty with ⟨q, hq⟩
        exact ⟨q, Finset.mem_univ q, (sched.mem_teamJobs_iff n q).mp hq⟩
      · rw [ite_eq_right hNonempty] at hy1; norm_num at hy1
    · rintro ⟨q, _, hteam⟩
      exact ite_eq_left ⟨q, (sched.mem_teamJobs_iff n q).mpr hteam⟩

/-- Prefix-aligned schedule-to-MILP completeness for `SatisfiesAPPMILPRepaired` (unconditional on
the sign of release times): any valid `sched : APPSchedule Q Nbar` in which every team handles at
most `Mbar` jobs induces a repaired MILP solution whose objective equals the number of non-idle
teams. -/
theorem IsAPPValid.toMILPRepaired {Q : Type*} [Fintype Q]
    {inst : APPInstance Q} {Nbar : ℕ} (Mbar : ℕ)
    {sched : APPSchedule Q Nbar} (hValid : IsAPPValid inst sched)
    (hMoments : ∀ n : Fin Nbar, (sched.teamJobs n).card ≤ Mbar) :
    ∃ sol : APPMILPSolution Q Nbar Mbar,
      SatisfiesAPPMILPRepaired inst sol ∧
      sol.objective = ((Finset.univ.image sched.team).card : ℝ) := by
  let L : Fin Nbar → List Q := fun n ↦ Classical.choose (exists_team_sorted_list inst hValid n)
  have hSpec := fun n ↦ Classical.choose_spec (exists_team_sorted_list inst hValid n)
  have hBound : ∀ n : Fin Nbar, 0 + (L n).length ≤ Mbar := fun n ↦ by
    rw [zero_add, (hSpec n).2.2.1]; exact hMoments n
  have hBuilt := build_milp_at_offset Mbar hValid L hSpec (fun _ ↦ 0) hBound
  exact ⟨_, hBuilt.1, hBuilt.2.2⟩

/-- Suffix-aligned schedule-to-MILP completeness: given nonnegative release times
(`∀ q, 0 ≤ inst.release q`) and any valid `sched : APPSchedule Q Nbar` in which every team handles
at most `Mbar` jobs, placing each team `n`'s sorted jobs in the *trailing* `k_n` moments
`{Mbar - k_n, ..., Mbar - 1}` and setting prefix inactive moments to `s n m = 0` yields a solution
`sol : APPMILPSolution Q Nbar Mbar` satisfying the literal `SatisfiesAPPMILP inst sol` whose
objective `sol.objective` equals the number of non-idle teams `(Finset.univ.image sched.team).card`.
-/
theorem IsAPPValid.toMILP_suffix {Q : Type*} [Fintype Q]
    {inst : APPInstance Q} {Nbar : ℕ} (Mbar : ℕ)
    {sched : APPSchedule Q Nbar} (hValid : IsAPPValid inst sched)
    (hRelNonneg : ∀ q : Q, 0 ≤ inst.release q)
    (hMoments : ∀ n : Fin Nbar, (sched.teamJobs n).card ≤ Mbar) :
    ∃ sol : APPMILPSolution Q Nbar Mbar,
      SatisfiesAPPMILP inst sol ∧
      sol.objective = ((Finset.univ.image sched.team).card : ℝ) := by
  let L : Fin Nbar → List Q := fun n ↦ Classical.choose (exists_team_sorted_list inst hValid n)
  have hSpec := fun n ↦ Classical.choose_spec (exists_team_sorted_list inst hValid n)
  have hLenLe : ∀ n : Fin Nbar, (L n).length ≤ Mbar := fun n ↦ by
    rw [(hSpec n).2.2.1]; exact hMoments n
  let offset : Fin Nbar → ℕ := fun n ↦ Mbar - (L n).length
  have hBound : ∀ n : Fin Nbar, offset n + (L n).length ≤ Mbar := fun n ↦
    (Nat.sub_add_cancel (hLenLe n)).le
  have hBuilt := build_milp_at_offset Mbar hValid L hSpec offset hBound
  rcases hBuilt with ⟨hRep, hSumZ, hObj⟩
  rcases hRep with ⟨hz, hy, hWin, _, hAssign, hCap, hAct⟩
  refine ⟨_, ⟨hz, hy, hWin, ?_, hAssign, hCap, hAct⟩, hObj⟩
  intro n m hm1
  rw [hSumZ n m inst.duration]
  let activeMoment := fun (n : Fin Nbar) (m : Fin Mbar) ↦
    offset n ≤ m.val ∧ m.val - offset n < (L n).length
  let mNext : Fin Mbar := ⟨m.val + 1, hm1⟩
  have hActIff : ∀ m' : Fin Mbar, activeMoment n m' ↔ offset n ≤ m'.val := fun m' ↦ by
    refine ⟨And.left, fun hle ↦ ⟨hle, ?_⟩⟩
    have hmLt := m'.isLt; have hL := hLenLe n; dsimp only [offset] at hle ⊢; omega
  by_cases hm : activeMoment n m
  · have hmNext : activeMoment n mNext :=
      (hActIff mNext).mpr (((hActIff m).mp hm).trans (Nat.le_succ m.val))
    rw [dite_eq_left hm]
    change (@dite ℝ (activeMoment n m) (Classical.propDecidable _)
        (fun h ↦ sched.start ((L n)[m.val - offset n]'h.2)) (fun _ ↦ 0)) +
      inst.duration ((L n)[m.val - offset n]'hm.2) ≤
      @dite ℝ (activeMoment n mNext) (Classical.propDecidable _)
        (fun h ↦ sched.start ((L n)[mNext.val - offset n]'h.2)) (fun _ ↦ 0)
    rw [dite_eq_left hm, dite_eq_left hmNext]
    let idx : ℕ := m.val - offset n
    have hIdxEq : mNext.val - offset n = idx + 1 := by
      have := hm.1; dsimp only [mNext, idx]; omega
    have hIdx1Lt : idx + 1 < (L n).length := hIdxEq ▸ hmNext.2
    have hGetNext : (L n)[mNext.val - offset n]'hmNext.2 = (L n)[idx + 1]'hIdx1Lt := by congr 1
    rw [hGetNext]
    exact (hSpec n).2.2.2 idx hIdx1Lt
  · rw [dite_eq_right hm]
    change (@dite ℝ (activeMoment n m) (Classical.propDecidable _)
        (fun h ↦ sched.start ((L n)[m.val - offset n]'h.2)) (fun _ ↦ 0)) + 0 ≤
      @dite ℝ (activeMoment n mNext) (Classical.propDecidable _)
        (fun h ↦ sched.start ((L n)[mNext.val - offset n]'h.2)) (fun _ ↦ 0)
    rw [dite_eq_right hm, add_zero]
    by_cases hmNext : activeMoment n mNext
    · rw [dite_eq_left hmNext]
      let q₁ : Q := (L n)[mNext.val - offset n]'hmNext.2
      linarith [(hValid.1 q₁).1, hRelNonneg q₁]
    · rw [dite_eq_right hmNext]

/-- Equivalence between continuous APP feasibility (`APPFeasible inst Nbar`) and literal MILP
feasibility (`∃ sol, SatisfiesAPPMILP inst sol`) whenever release times are nonnegative and
`Fintype.card Q ≤ Mbar`. -/
theorem appFeasible_iff_exists_satisfiesAPPMILP {Q : Type*} [Fintype Q]
    (inst : APPInstance Q) (Nbar Mbar : ℕ)
    (hRelNonneg : ∀ q : Q, 0 ≤ inst.release q)
    (hMbar : Fintype.card Q ≤ Mbar) :
    APPFeasible inst Nbar ↔ ∃ sol : APPMILPSolution Q Nbar Mbar, SatisfiesAPPMILP inst sol := by
  refine ⟨fun ⟨sched, hValid⟩ ↦ ?_, fun ⟨sol, hSol⟩ ↦ hSol.appFeasible⟩
  obtain ⟨sol, hSol, _⟩ := hValid.toMILP_suffix Mbar hRelNonneg
    (fun n ↦ (Finset.card_le_univ (sched.teamJobs n)).trans hMbar)
  exact ⟨sol, hSol⟩

/-- Equivalence between continuous APP feasibility (`APPFeasible inst Nbar`) and
inactive-moment-guarded MILP feasibility (`∃ sol, SatisfiesAPPMILPRepaired inst sol`) for arbitrary
real release times whenever `Fintype.card Q ≤ Mbar`. -/
theorem appFeasible_iff_exists_satisfiesAPPMILPRepaired {Q : Type*} [Fintype Q]
    (inst : APPInstance Q) (Nbar Mbar : ℕ) (hMbar : Fintype.card Q ≤ Mbar) :
    APPFeasible inst Nbar ↔
      ∃ sol : APPMILPSolution Q Nbar Mbar, SatisfiesAPPMILPRepaired inst sol := by
  refine ⟨fun ⟨sched, hValid⟩ ↦ ?_, fun ⟨sol, hSol⟩ ↦ hSol.appFeasible⟩
  obtain ⟨sol, hSol, _⟩ := hValid.toMILPRepaired Mbar
    (fun n ↦ (Finset.card_le_univ (sched.teamJobs n)).trans hMbar)
  exact ⟨sol, hSol⟩

/-- Shift-bounded sufficiency of `optimalMomentsBound` (`eq:capacity_optimalM`): when every job's
time window `[release q, deadline q]` lies in a shift `[S0, S0 + shiftLen]` (`0 ≤ S0`,
`0 ≤ shiftLen`) and every job duration is at least `minActDur > 0`, any moment budget
`Mbar ≥ optimalMomentsBound Q shiftLen minActDur` suffices for exact literal MILP feasibility
equivalence. -/
theorem appFeasible_iff_exists_satisfiesAPPMILP_of_shift {Q : Type*} [Fintype Q]
    (inst : APPInstance Q) (Nbar Mbar : ℕ) {S0 shiftLen minActDur : ℝ}
    (hS0 : 0 ≤ S0) (hShiftNonneg : 0 ≤ shiftLen) (hMinPos : 0 < minActDur)
    (hDurLower : ∀ q : Q, minActDur ≤ inst.duration q)
    (hInShift : ∀ q : Q, S0 ≤ inst.release q ∧ inst.deadline q ≤ S0 + shiftLen)
    (hMbar : optimalMomentsBound Q shiftLen minActDur ≤ Mbar) :
    APPFeasible inst Nbar ↔ ∃ sol : APPMILPSolution Q Nbar Mbar, SatisfiesAPPMILP inst sol := by
  refine ⟨fun ⟨sched, hValid⟩ ↦ ?_, fun ⟨sol, hSol⟩ ↦ hSol.appFeasible⟩
  have hRelNonneg : ∀ q : Q, 0 ≤ inst.release q := fun q ↦ hS0.trans (hInShift q).1
  have hTeamBound : ∀ n : Fin Nbar, (sched.teamJobs n).card ≤ Mbar := fun n ↦ by
    refine (card_teamJobs_le_optimalMomentsBound (S0 := S0) inst hMinPos hShiftNonneg hDurLower
      (sched.teamJobs n) sched.start (fun q _ ↦ ?_) (fun q₁ h₁ q₂ h₂ hne ↦ ?_)).trans hMbar
    · exact ⟨(hInShift q).1.trans (hValid.1 q).1, (hValid.1 q).2.trans (hInShift q).2⟩
    · exact hValid.2 q₁ q₂ hne
        (((sched.mem_teamJobs_iff n q₁).mp h₁).trans ((sched.mem_teamJobs_iff n q₂).mp h₂).symm)
  obtain ⟨sol, hSol, _⟩ := hValid.toMILP_suffix Mbar hRelNonneg hTeamBound
  exact ⟨sol, hSol⟩

private lemma appMinTeams_eq_coe_iff_milp_of_momentBound {Q : Type*} [Fintype Q]
    (inst : APPInstance Q) (Nbar Mbar k : ℕ)
    (hRelNonneg : ∀ q : Q, 0 ≤ inst.release q)
    (hBound : ∀ {m : ℕ} (sched : APPSchedule Q m), IsAPPValid inst sched →
      ∀ n : Fin m, (sched.teamJobs n).card ≤ Mbar) :
    appMinTeams inst Nbar = (k : WithTop ℕ) ↔
      (∃ sol : APPMILPSolution Q Nbar Mbar, SatisfiesAPPMILP inst sol ∧ sol.objective = k) ∧
        ∀ sol : APPMILPSolution Q Nbar Mbar, SatisfiesAPPMILP inst sol →
          (k : ℝ) ≤ sol.objective := by
  rw [appMinTeams_eq_coe_iff]
  constructor
  · rintro ⟨hkN, ⟨schedK, hValidK⟩, hMin⟩
    let sched : APPSchedule Q Nbar := ⟨fun q ↦ Fin.castLE hkN (schedK.team q), schedK.start⟩
    have hValid : IsAPPValid inst sched := ⟨hValidK.1, fun q₁ q₂ hne hteam ↦
      hValidK.2 q₁ q₂ hne (Fin.castLE_injective hkN hteam)⟩
    obtain ⟨sol, hSol, hObj⟩ := hValid.toMILP_suffix Mbar hRelNonneg (hBound sched hValid)
    have hCardLe : (Finset.univ.image sched.team).card ≤ k := by
      have hSub : Finset.univ.image sched.team ⊆
          (Finset.univ : Finset (Fin k)).image (Fin.castLE hkN) := by
        intro x hx
        rcases Finset.mem_image.mp hx with ⟨q, _, rfl⟩
        exact Finset.mem_image_of_mem _ (Finset.mem_univ (schedK.team q))
      exact (Finset.card_le_card hSub).trans
        (Finset.card_image_le.trans (by simp))
    have hObjEqAct : sol.objective = (sol.activeTeams.card : ℝ) :=
      sol.objective_eq_card_activeTeams hSol.2.1
    have hActEqImg : sol.activeTeams.card = (Finset.univ.image sched.team).card := by
      exact_mod_cast hObjEqAct.symm.trans hObj
    have hkLeAct : k ≤ sol.activeTeams.card :=
      not_lt.mp fun hlt ↦ hMin sol.activeTeams.card hlt hSol.appFeasible_activeTeams
    have hActEqK : sol.activeTeams.card = k := le_antisymm (hActEqImg.trans_le hCardLe) hkLeAct
    refine ⟨⟨sol, hSol, by rw [hObjEqAct, hActEqK]⟩, fun sol' hSol' ↦ ?_⟩
    rw [sol'.objective_eq_card_activeTeams hSol'.2.1]
    have hkLe' : k ≤ sol'.activeTeams.card :=
      not_lt.mp fun hlt ↦ hMin sol'.activeTeams.card hlt hSol'.appFeasible_activeTeams
    exact_mod_cast hkLe'
  · rintro ⟨⟨sol₀, hSol₀, hObj₀⟩, hLower⟩
    have hObjEq₀ : sol₀.objective = (sol₀.activeTeams.card : ℝ) :=
      sol₀.objective_eq_card_activeTeams hSol₀.2.1
    have hkAct : sol₀.activeTeams.card = k := by exact_mod_cast hObjEq₀.symm.trans hObj₀
    have hkN : k ≤ Nbar := hkAct ▸ (Finset.card_le_univ sol₀.activeTeams).trans (by simp)
    refine ⟨hkN, hkAct ▸ hSol₀.appFeasible_activeTeams, fun m hm ⟨schedM, hValidM⟩ ↦ ?_⟩
    let sched : APPSchedule Q Nbar :=
      ⟨fun q ↦ Fin.castLE (hm.le.trans hkN) (schedM.team q), schedM.start⟩
    have hValid : IsAPPValid inst sched := ⟨hValidM.1, fun q₁ q₂ hne hteam ↦
      hValidM.2 q₁ q₂ hne (Fin.castLE_injective (hm.le.trans hkN) hteam)⟩
    obtain ⟨solM, hSolM, hObjM⟩ := hValid.toMILP_suffix Mbar hRelNonneg (hBound sched hValid)
    have hCardLeM : (Finset.univ.image sched.team).card ≤ m := by
      have hSub : Finset.univ.image sched.team ⊆
          (Finset.univ : Finset (Fin m)).image (Fin.castLE (hm.le.trans hkN)) := by
        intro x hx
        rcases Finset.mem_image.mp hx with ⟨q, _, rfl⟩
        exact Finset.mem_image_of_mem _ (Finset.mem_univ (schedM.team q))
      exact (Finset.card_le_card hSub).trans (Finset.card_image_le.trans (by simp))
    have hLeK : (k : ℝ) ≤ solM.objective := hLower solM hSolM
    rw [hObjM] at hLeK
    have hkLeM : k ≤ m := (Nat.cast_le.mp hLeK).trans hCardLeM
    omega

/-- Exact minimum-objective equivalence (`eq:APP-obj`) between `appMinTeams inst Nbar = k` and the
minimum objective value of `SatisfiesAPPMILP` when `0 ≤ release q` and `Fintype.card Q ≤ Mbar`. -/
theorem appMinTeams_eq_coe_iff_exists_min_milp {Q : Type*} [Fintype Q]
    (inst : APPInstance Q) (Nbar Mbar k : ℕ)
    (hRelNonneg : ∀ q : Q, 0 ≤ inst.release q)
    (hMbar : Fintype.card Q ≤ Mbar) :
    appMinTeams inst Nbar = (k : WithTop ℕ) ↔
      (∃ sol : APPMILPSolution Q Nbar Mbar, SatisfiesAPPMILP inst sol ∧ sol.objective = k) ∧
        ∀ sol : APPMILPSolution Q Nbar Mbar, SatisfiesAPPMILP inst sol →
          (k : ℝ) ≤ sol.objective :=
  appMinTeams_eq_coe_iff_milp_of_momentBound inst Nbar Mbar k hRelNonneg
    (fun sched _ n ↦ (Finset.card_le_univ (sched.teamJobs n)).trans hMbar)

/-- Shift-bounded exact minimum-objective equivalence (`eq:APP-obj` and `eq:capacity_optimalM`):
when every job lies in `[S0, S0 + shiftLen]` (`0 ≤ S0`, `0 ≤ shiftLen`) with duration at least
`minActDur > 0`, `Mbar ≥ optimalMomentsBound Q shiftLen minActDur` suffices for `appMinTeams` to
equal the exact minimum objective value of `SatisfiesAPPMILP`. -/
theorem appMinTeams_eq_coe_iff_exists_min_milp_of_shift {Q : Type*} [Fintype Q]
    (inst : APPInstance Q) (Nbar Mbar k : ℕ) {S0 shiftLen minActDur : ℝ}
    (hS0 : 0 ≤ S0) (hShiftNonneg : 0 ≤ shiftLen) (hMinPos : 0 < minActDur)
    (hDurLower : ∀ q : Q, minActDur ≤ inst.duration q)
    (hInShift : ∀ q : Q, S0 ≤ inst.release q ∧ inst.deadline q ≤ S0 + shiftLen)
    (hMbar : optimalMomentsBound Q shiftLen minActDur ≤ Mbar) :
    appMinTeams inst Nbar = (k : WithTop ℕ) ↔
      (∃ sol : APPMILPSolution Q Nbar Mbar, SatisfiesAPPMILP inst sol ∧ sol.objective = k) ∧
        ∀ sol : APPMILPSolution Q Nbar Mbar, SatisfiesAPPMILP inst sol →
          (k : ℝ) ≤ sol.objective :=
  appMinTeams_eq_coe_iff_milp_of_momentBound inst Nbar Mbar k
    (fun q ↦ hS0.trans (hInShift q).1)
    (fun sched hValid n ↦
      (card_teamJobs_le_optimalMomentsBound (S0 := S0) inst hMinPos hShiftNonneg hDurLower
        (sched.teamJobs n) sched.start
        (fun q _ ↦ ⟨(hInShift q).1.trans (hValid.1 q).1, (hValid.1 q).2.trans (hInShift q).2⟩)
        (fun q₁ h₁ q₂ h₂ hne ↦ hValid.2 q₁ q₂ hne
          (((sched.mem_teamJobs_iff n q₁).mp h₁).trans
            ((sched.mem_teamJobs_iff n q₂).mp h₂).symm))).trans hMbar)

end MILPFormulation

/-! ### 7. Source erratum counterexample and multi-team non-vacuity witness -/

section CounterexampleAndWitnesses

/-- **Inactive trailing moment over-constraint witness**:
Consider a genuine 1-job APP instance (`Q = Fin 1`, `release = 7`, `deadline = 8`, `duration = 1`,
representing a daytime job starting at 07:00), 1 team (`Nbar = 1`), and `Mbar = 2` available
moments. The instance is feasible (`APPFeasible inst 1`), and assigning the job to moment `0`
(`z 0 0 0 = 1`, `z 0 1 0 = 0`, `s 0 0 = 7`, `s 0 1 = 0`, `y 0 = 1`) satisfies
`SatisfiesAPPMILPRepaired`. Yet **no** choice of start-time vector `s' : Fin 1 → Fin 2 → ℝ` makes
`SatisfiesAPPMILP` hold for this moment assignment, because the window bound at unassigned moment
`1` forces `s' 0 1 = 0` whereas unguarded consecutive moment separation from moment `0` to moment
`1` forces `s' 0 1 ≥ s' 0 0 + 1 ≥ 8`. -/
theorem exists_app_milp_inactive_moment_counterexample :
    ∃ (inst : APPInstance (Fin 1)) (sol : APPMILPSolution (Fin 1) 1 2),
      inst.release 0 = 7 ∧
      inst.deadline 0 = 8 ∧
      inst.duration 0 = 1 ∧
      sol.z 0 0 0 = 1 ∧
      sol.z 0 1 0 = 0 ∧
      APPFeasible inst 1 ∧
      SatisfiesAPPMILPRepaired inst sol ∧
      ∀ s' : Fin 1 → Fin 2 → ℝ,
        ¬ SatisfiesAPPMILP inst ⟨sol.z, s', sol.y⟩ := by
  let inst : APPInstance (Fin 1) :=
    { release := fun _ ↦ 7
      deadline := fun _ ↦ 8
      duration := fun _ ↦ 1
      hDurPos := fun _ ↦ by norm_num
      hWindow := fun _ ↦ by norm_num }
  let z : Fin 1 → Fin 2 → Fin 1 → ℝ := fun _ m _ ↦ if m.val = 0 then 1 else 0
  let s : Fin 1 → Fin 2 → ℝ := fun _ m ↦ if m.val = 0 then 7 else 0
  let y : Fin 1 → ℝ := fun _ ↦ 1
  let sol : APPMILPSolution (Fin 1) 1 2 := ⟨z, s, y⟩
  have hRep : SatisfiesAPPMILPRepaired inst sol := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro n m q; fin_cases m <;> simp [sol, z]
    · intro _; exact Or.inr rfl
    · intro n m; fin_cases n; fin_cases m <;> norm_num [sol, z, s, inst]
    · intro n m₁ m₂ hlt _ hAct₂
      fin_cases n; fin_cases m₁ <;> fin_cases m₂
      · exact absurd hlt (lt_irrefl _)
      · simp [sol, z] at hAct₂
      · exact absurd hlt (by decide)
      · exact absurd hlt (lt_irrefl _)
    · intro q; fin_cases q; simp [sol, z]
    · intro n m; fin_cases n; fin_cases m <;> simp [sol, z]
    · intro n; fin_cases n; simp [sol, y, z]
  refine ⟨inst, sol, rfl, rfl, rfl, rfl, rfl, hRep.appFeasible, hRep, ?_⟩
  intro s' ⟨_, _, hWin, hSep, _, _, _⟩
  have hWin0 := hWin 0 0
  have hWin1 := hWin 0 1
  have hSep01 := hSep 0 0 (by decide)
  simp only [Fin.sum_univ_one, sol, z, inst] at hWin0 hWin1 hSep01
  norm_num at hWin0 hWin1 hSep01
  change s' 0 0 + 1 ≤ s' 0 1 at hSep01
  linarith [hWin0.1, hWin1.2, hSep01]

/-- **Multi-team non-vacuity witness**: there exists a 3-job `APPInstance (Fin 3)` with nonnegative
release times that is infeasible for `1` team (`¬ APPFeasible inst 1`, so
`appMinTeams inst 1 = ⊤`), feasible for `2` teams (`APPFeasible inst 2`), has exact minimum team
count `appMinTeams inst 3 = ((2 : ℕ) : WithTop ℕ)`, and admits a literal `SatisfiesAPPMILP`
solution with `Nbar = 2` and `Mbar = 2`. -/
theorem exists_nontrivial_app_feasible_and_infeasible :
    ∃ inst : APPInstance (Fin 3),
      (∀ q, 0 ≤ inst.release q) ∧
      ¬ APPFeasible inst 1 ∧
      APPFeasible inst 2 ∧
      appMinTeams inst 1 = ⊤ ∧
      appMinTeams inst 3 = ((2 : ℕ) : WithTop ℕ) ∧
      ∃ sol : APPMILPSolution (Fin 3) 2 2, SatisfiesAPPMILP inst sol ∧ sol.objective = 2 := by
  classical
  -- Jobs 0 and 1 have tight windows [0, 2] of duration 2 (overlapping on [0, 2]),
  -- Job 2 has tight window [2, 4] of duration 2 (can follow Job 0 on team 0).
  let inst : APPInstance (Fin 3) :=
    { release := fun q ↦ if q.val = 2 then 2 else 0
      deadline := fun q ↦ if q.val = 2 then 4 else 2
      duration := fun _ ↦ 2
      hDurPos := fun _ ↦ by norm_num
      hWindow := fun q ↦ by fin_cases q <;> norm_num }
  have hRelNonneg : ∀ q : Fin 3, 0 ≤ inst.release q := fun q ↦ by
    fin_cases q <;> norm_num [inst]
  have hInfeas1 : ¬ APPFeasible inst 1 := by
    rintro ⟨sched, hWin, hDisj⟩
    have h0 := hWin 0; have h1 := hWin 1
    simp only [Scheduling.isInTimeWindow_iff, inst] at h0 h1
    norm_num at h0 h1
    rcases hDisj 0 1 (by decide) (Subsingleton.elim _ _) with h01 | h10
    · simp only [inst] at h01; linarith [h0.1, h1.2, h01]
    · simp only [inst] at h10; linarith [h1.1, h0.2, h10]
  let sched2 : APPSchedule (Fin 3) 2 :=
    { team := fun q ↦ if q.val = 1 then 1 else 0
      start := fun q ↦ if q.val = 2 then 2 else 0 }
  have hValid2 : IsAPPValid inst sched2 := by
    refine ⟨fun q ↦ by fin_cases q <;> norm_num [Scheduling.isInTimeWindow_iff, inst, sched2],
      fun q₁ q₂ hne hteam ↦ ?_⟩
    fin_cases q₁ <;> fin_cases q₂ <;>
      first
      | exact absurd rfl hne
      | (simp [sched2] at hteam; done)
      | norm_num [inst, sched2]
  have hFeas2 : APPFeasible inst 2 := ⟨sched2, hValid2⟩
  have hMin3 : appMinTeams inst 3 = ((2 : ℕ) : WithTop ℕ) := by
    rw [appMinTeams_eq_coe_iff]
    refine ⟨by decide, hFeas2, fun m hm ↦ ?_⟩
    interval_cases m
    · exact not_appFeasible_zero_of_nonempty inst
    · exact hInfeas1
  have hCardTeam : ∀ n : Fin 2, (sched2.teamJobs n).card ≤ 2 := by
    intro n; fin_cases n
    · change (sched2.teamJobs 0).card ≤ 2
      have hEq : sched2.teamJobs 0 = ({0, 2} : Finset (Fin 3)) := by
        ext q; rw [APPSchedule.mem_teamJobs_iff]; fin_cases q <;> decide
      rw [hEq]; decide
    · change (sched2.teamJobs 1).card ≤ 2
      have hEq : sched2.teamJobs 1 = ({1} : Finset (Fin 3)) := by
        ext q; rw [APPSchedule.mem_teamJobs_iff]; fin_cases q <;> decide
      rw [hEq]; decide
  obtain ⟨sol, hSol, hObj⟩ := hValid2.toMILP_suffix 2 hRelNonneg hCardTeam
  have hImgCard : (Finset.univ.image sched2.team).card = 2 := by
    have hImgEq : Finset.univ.image sched2.team = Finset.univ := by
      ext n
      simp only [Finset.mem_image, Finset.mem_univ, true_and, iff_true]
      fin_cases n
      · exact ⟨0, rfl⟩
      · exact ⟨1, rfl⟩
    rw [hImgEq]; decide
  have hObj2 : sol.objective = 2 := by rw [hObj, hImgCard]; norm_num
  exact ⟨inst, hRelNonneg, hInfeas1, hFeas2, (appMinTeams_eq_top_iff inst 1).mpr hInfeas1, hMin3,
    sol, hSol, hObj2⟩

end CounterexampleAndWitnesses

end Papers.arxiv_2103_00454

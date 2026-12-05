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

public import Papers.arxiv_2103_00454.CutGeneration

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Integrated Maintenance Scheduling and Location Choice Problem (MSLCP) and LBBD Master Loop

Formalizes the integrated Maintenance Scheduling and Location Choice Problem (MSLCP), its
cut-constrained MLCP master problem relaxation, the iterative Logic-Based Benders' Decomposition
(LBBD) algorithm across all four shift-level cut generation procedures (Naive, Basic Heuristic,
Binary Search Heuristic, and Min-Cut), global optimality at natural termination, exponential
finite-iteration convergence, time-limited execution semantics, and an end-to-end two-iteration
illustrative convergence witness under standard Lean axioms.

## Main declarations

- **Integrated MSLCP & daytime scenarios**: `IsMSLCPFeasible`,
  `isMSLCPFeasible_iff_appMinTeams_lt_top`, `IsMSLCPOptimal`, `violatedShifts`,
  `violatedShifts_eq_empty_iff`, `shiftMaintJobs_eq_empty_of_all_nighttime`,
  `isMSLCPFeasible_of_all_nighttime_on_daytimeShifts`.
- **Master relaxation & lower bounds**: `IsMasterFeasible`, `IsMasterOptimal`,
  `exists_isMasterOptimal_of_exists_feasible`, `IsMSLCPFeasible.toIsMasterFeasible`,
  `IsMasterOptimal.le_mslcpObjective`, `IsMasterOptimal.mono_cuts`.
- **LBBD loop, four cut variants & convergence**: `accumulateCuts`, `card_accumulateCuts_eq_iff`,
  `card_lt_accumulateCuts_and_not_isMasterFeasible`, `isMSLCPOptimal_of_card_accumulateCuts_eq`,
  `naiveAccumulateCuts`, `isMSLCPOptimal_of_naive_card_eq`, `basicHeuristicAccumulateCuts`,
  `isMSLCPOptimal_of_basicHeuristic_card_eq`, `binarySearchAccumulateCuts`,
  `isMSLCPOptimal_of_binarySearch_card_eq`, `minCutAccumulateCuts`,
  `isMSLCPOptimal_of_minCut_card_eq`, `assignVec_ne_of_nonterminating_trace`,
  `steps_le_two_pow_of_nonterminating_trace`, `MSLCPResult`, `mslcpIter`,
  `isMSLCPOptimal_of_mslcpIter_eq_optimal`, `lower_bound_of_mslcpIter_eq_suboptimalTimeout`,
  `not_exists_isMSLCPFeasible_of_mslcpIter_eq_infeasible`, `mslcpIter_complete_of_unlimited_time`,
  `mslcpIter_optimal_of_exists_all_nighttime`.
- **Illustrative two-iteration witness**: `illustrativeMLCPInst`, `illustrativeShift`,
  `illustrativeIter1Sol`, `illustrativeIter2Sol`, `illustrativeMSLCP_two_iter_convergence`.

## Source correspondence

Corresponds to `05_MSLCP.tex` (``,
``, ``, ``,
``, lines 4–94) and `06_Results.tex`
(``, ``,
``, lines 19–32, 42–64, 70, 90, 158, 165–184) of
`arXiv:2103.00454v1`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2103_00454

open Optimization (IsBinary IsBinaryVec finite_isBinaryVec ncard_isBinaryVec_le)

/-! ### 1. Integrated MSLCP feasibility, optimality, violated shifts, and all-nighttime regimes -/

section NighttimeEmptyJobs

variable {I L K : Type*} {J : I → Type*} [Fintype I] [Fintype K] [∀ i, Fintype (J i)]

/-- When every assigned activity in `sol` occurs during a nighttime MO (`¬ inst.isDaytimeMO i j`),
every daytime maintenance shift `s` (`s.window = .daytime`) receives zero maintenance jobs. -/
theorem shiftMaintJobs_eq_empty_of_all_nighttime {inst : MLCPInstance I L K J}
    {sol : MLCPSolution I L K J}
    (hNightOnly : ∀ i j k, sol.assign i j k = 1 → ¬ inst.isDaytimeMO i j)
    {s : MaintenanceShift L} (hw : s.window = .daytime) :
    shiftMaintJobs inst sol s = ∅ := by
  rw [Finset.eq_empty_iff_forall_notMem]; intro a ha
  obtain ⟨hActs, ⟨k, hk⟩, hShift⟩ := (mem_shiftMaintJobs_iff inst sol s a).mp ha
  rw [hActs, MLCPSolution.mem_assignedActs_iff] at hk
  have hWin := (inst.moShift_window_eq_nighttime_iff a.unit a.mo).mpr (hNightOnly a.unit a.mo k hk)
  rw [hShift, hw] at hWin; cases hWin

end NighttimeEmptyJobs

section IntegratedMSLCP

variable {I L K : Type*} {J : I → Type*} [Fintype I] [Fintype L] [Fintype K] [∀ i, Fintype (J i)]

section Defs

variable (inst : MLCPInstance I L K J) (S : Finset (MaintenanceShift L)) (Nbar : ℕ)
  (sol : MLCPSolution I L K J)

/-- Integrated feasibility of `sol` for the MSLCP over shift set `S` and team budget `Nbar`. -/
def IsMSLCPFeasible : Prop :=
  ∃ hfeas : IsMLCPFeasible inst sol, ∀ s ∈ S, APPFeasible (shiftAPPInstance inst sol hfeas s) Nbar
lemma isMSLCPFeasible_def : IsMSLCPFeasible inst S Nbar sol = (∃ hfeas : IsMLCPFeasible inst sol,
    ∀ s ∈ S, APPFeasible (shiftAPPInstance inst sol hfeas s) Nbar) := by rfl
@[simp, grind =] lemma isMSLCPFeasible_iff : IsMSLCPFeasible inst S Nbar sol ↔
    ∃ hfeas : IsMLCPFeasible inst sol,
      ∀ s ∈ S, APPFeasible (shiftAPPInstance inst sol hfeas s) Nbar := by rfl

/-- Characterization of `IsMSLCPFeasible` via `appMinTeams (shiftAPPInstance ...) Nbar < ⊤`. -/
theorem isMSLCPFeasible_iff_appMinTeams_lt_top : IsMSLCPFeasible inst S Nbar sol ↔
    ∃ hfeas : IsMLCPFeasible inst sol,
      ∀ s ∈ S, appMinTeams (shiftAPPInstance inst sol hfeas s) Nbar < ⊤ := by
  rw [isMSLCPFeasible_iff]; exact exists_congr fun hfeas ↦ forall₂_congr fun s _ ↦
    (appMinTeams_lt_top_iff (shiftAPPInstance inst sol hfeas s) Nbar).symm

/-- Global optimality for the integrated MSLCP: `sol` is MSLCP-feasible and minimizes
`mlcpObjective inst` over all MSLCP-feasible solutions. -/
def IsMSLCPOptimal : Prop := IsMSLCPFeasible inst S Nbar sol ∧
  ∀ sol', IsMSLCPFeasible inst S Nbar sol' → mlcpObjective inst sol ≤ mlcpObjective inst sol'
lemma isMSLCPOptimal_def : IsMSLCPOptimal inst S Nbar sol = (IsMSLCPFeasible inst S Nbar sol ∧
    ∀ sol', IsMSLCPFeasible inst S Nbar sol' →
      mlcpObjective inst sol ≤ mlcpObjective inst sol') := by rfl
@[simp, grind =] lemma isMSLCPOptimal_iff : IsMSLCPOptimal inst S Nbar sol ↔
    IsMSLCPFeasible inst S Nbar sol ∧ ∀ sol', IsMSLCPFeasible inst S Nbar sol' →
      mlcpObjective inst sol ≤ mlcpObjective inst sol' := by rfl

end Defs

/-- Underlying `IsMLCPFeasible` witness of any `IsMSLCPFeasible` solution. -/
theorem IsMSLCPFeasible.toIsMLCPFeasible {inst : MLCPInstance I L K J}
    {S : Finset (MaintenanceShift L)} {Nbar : ℕ} {sol : MLCPSolution I L K J}
    (h : IsMSLCPFeasible inst S Nbar sol) : IsMLCPFeasible inst sol :=
  ((isMSLCPFeasible_iff inst S Nbar sol).mp h).choose

/-- Per-shift `APPFeasible` projection of `IsMSLCPFeasible` for any `hfeas`. -/
theorem IsMSLCPFeasible.appFeasible {inst : MLCPInstance I L K J}
    {S : Finset (MaintenanceShift L)} {Nbar : ℕ} {sol : MLCPSolution I L K J}
    (h : IsMSLCPFeasible inst S Nbar sol) (hfeas : IsMLCPFeasible inst sol)
    {s : MaintenanceShift L} (hs : s ∈ S) :
    APPFeasible (shiftAPPInstance inst sol hfeas s) Nbar := by
  rcases (isMSLCPFeasible_iff inst S Nbar sol).mp h with ⟨hfeas', hAll⟩
  obtain rfl : hfeas = hfeas' := Subsingleton.elim _ _; exact hAll s hs

/-- Over `S = ∅`, `IsMSLCPFeasible` reduces to `IsMLCPFeasible`. -/
theorem isMSLCPFeasible_empty_iff (inst : MLCPInstance I L K J) (Nbar : ℕ)
    (sol : MLCPSolution I L K J) :
    IsMSLCPFeasible inst ∅ Nbar sol ↔ IsMLCPFeasible inst sol := by simp

/-- Restricting the set of monitored shifts `S₁ ⊆ S₂` preserves `IsMSLCPFeasible`. -/
theorem IsMSLCPFeasible.mono_shifts {inst : MLCPInstance I L K J}
    {S₁ S₂ : Finset (MaintenanceShift L)} {Nbar : ℕ} {sol : MLCPSolution I L K J}
    (hSub : S₁ ⊆ S₂) (h : IsMSLCPFeasible inst S₂ Nbar sol) : IsMSLCPFeasible inst S₁ Nbar sol :=
  (isMSLCPFeasible_iff inst S₁ Nbar sol).mpr
    ⟨h.toIsMLCPFeasible, fun _ hs ↦ h.appFeasible h.toIsMLCPFeasible (hSub hs)⟩

/-- Increasing the per-shift team budget `N₁ ≤ N₂` preserves `IsMSLCPFeasible`. -/
theorem IsMSLCPFeasible.mono_teams {inst : MLCPInstance I L K J}
    {S : Finset (MaintenanceShift L)} {N₁ N₂ : ℕ} {sol : MLCPSolution I L K J}
    (hN : N₁ ≤ N₂) (h : IsMSLCPFeasible inst S N₁ sol) : IsMSLCPFeasible inst S N₂ sol :=
  (isMSLCPFeasible_iff inst S N₂ sol).mpr
    ⟨h.toIsMLCPFeasible, fun _ hs ↦ (h.appFeasible h.toIsMLCPFeasible hs).mono_teams hN⟩

section ViolatedShifts

variable (inst : MLCPInstance I L K J) (sol : MLCPSolution I L K J)
  (hfeas : IsMLCPFeasible inst sol) (S : Finset (MaintenanceShift L)) (Nbar : ℕ)

/-- Subset of monitored shifts `s ∈ S` with `appMinTeams (shiftAPPInstance inst sol hfeas s) Nbar =
⊤`. -/
noncomputable def violatedShifts : Finset (MaintenanceShift L) :=
  @Finset.filter (MaintenanceShift L)
    (fun s ↦ appMinTeams (shiftAPPInstance inst sol hfeas s) Nbar = ⊤)
    (fun _ ↦ Classical.propDecidable _) S
lemma violatedShifts_def : violatedShifts inst sol hfeas S Nbar =
    @Finset.filter (MaintenanceShift L)
      (fun s ↦ appMinTeams (shiftAPPInstance inst sol hfeas s) Nbar = ⊤)
      (fun _ ↦ Classical.propDecidable _) S := by rfl

@[simp, grind =] theorem mem_violatedShifts_iff (s : MaintenanceShift L) :
    s ∈ violatedShifts inst sol hfeas S Nbar ↔
      s ∈ S ∧ appMinTeams (shiftAPPInstance inst sol hfeas s) Nbar = ⊤ := by
  simp [violatedShifts_def]

/-- `violatedShifts` is always a subset of `S`. -/
theorem violatedShifts_subset : violatedShifts inst sol hfeas S Nbar ⊆ S :=
  fun s hs ↦ ((mem_violatedShifts_iff inst sol hfeas S Nbar s).mp hs).1

/-- Membership in `violatedShifts` is equivalent to `s ∈ S` and `Nbar`-team APP infeasibility. -/
theorem mem_violatedShifts_iff_not_appFeasible (s : MaintenanceShift L) :
    s ∈ violatedShifts inst sol hfeas S Nbar ↔
      s ∈ S ∧ ¬ APPFeasible (shiftAPPInstance inst sol hfeas s) Nbar := by
  rw [mem_violatedShifts_iff, appMinTeams_eq_top_iff]

/-- An MLCP-feasible solution `sol` has zero violated shifts on `S` iff `IsMSLCPFeasible`. -/
theorem violatedShifts_eq_empty_iff :
    violatedShifts inst sol hfeas S Nbar = ∅ ↔ IsMSLCPFeasible inst S Nbar sol := by
  rw [Finset.eq_empty_iff_forall_notMem]
  refine ⟨fun hNone ↦ (isMSLCPFeasible_iff inst S Nbar sol).mpr ⟨hfeas, fun s hs ↦ ?_⟩,
    fun hFeas s hsMem ↦ ?_⟩
  · by_contra hInfeas; exact hNone s
      ((mem_violatedShifts_iff_not_appFeasible inst sol hfeas S Nbar s).mpr ⟨hs, hInfeas⟩)
  · obtain ⟨hs, hInfeas⟩ :=
      (mem_violatedShifts_iff_not_appFeasible inst sol hfeas S Nbar s).mp hsMem
    exact hInfeas (hFeas.appFeasible hfeas hs)

/-- `violatedShifts` is nonempty iff `sol` is not MSLCP-feasible. -/
theorem violatedShifts_nonempty_iff :
    (violatedShifts inst sol hfeas S Nbar).Nonempty ↔ ¬ IsMSLCPFeasible inst S Nbar sol := by
  rw [← violatedShifts_eq_empty_iff inst sol hfeas S Nbar, Finset.nonempty_iff_ne_empty]

end ViolatedShifts

/-- All-nighttime feasibility on daytime-capacitated scenarios: if `sol` is MLCP-feasible, every
`s ∈ S` has `s.window = .daytime`, and every assigned activity in `sol` is nighttime, then
`shiftMaintJobs` and `violatedShifts` are empty and `IsMSLCPFeasible` holds for all `Nbar`. -/
theorem isMSLCPFeasible_of_all_nighttime_on_daytimeShifts {inst : MLCPInstance I L K J}
    {sol : MLCPSolution I L K J} (hfeas : IsMLCPFeasible inst sol)
    {S : Finset (MaintenanceShift L)} (hDayShifts : ∀ s ∈ S, s.window = .daytime)
    (hNightOnly : ∀ i j k, sol.assign i j k = 1 → ¬ inst.isDaytimeMO i j) (Nbar : ℕ) :
    (∀ s ∈ S, shiftMaintJobs inst sol s = ∅) ∧
      violatedShifts inst sol hfeas S Nbar = ∅ ∧ IsMSLCPFeasible inst S Nbar sol := by
  have hEmp : ∀ s ∈ S, shiftMaintJobs inst sol s = ∅ := fun s hs ↦
    shiftMaintJobs_eq_empty_of_all_nighttime hNightOnly (hDayShifts s hs)
  have hMSLCP : IsMSLCPFeasible inst S Nbar sol :=
    (isMSLCPFeasible_iff inst S Nbar sol).mpr ⟨hfeas, fun s hs ↦
      have hIsEmp : IsEmpty (shiftMaintJobs inst sol s) :=
        ⟨fun q ↦ Finset.notMem_empty q.1 (hEmp s hs ▸ q.2)⟩
      @APPFeasible.empty _ (shiftAPPInstance inst sol hfeas s) Nbar hIsEmp⟩
  exact ⟨hEmp, (violatedShifts_eq_empty_iff inst sol hfeas S Nbar).mpr hMSLCP, hMSLCP⟩

end IntegratedMSLCP

/-! ### 2. Cut-constrained master problem, finite attainment, and relaxation lower bounds -/

section MasterFeasibility

variable {I L K : Type*} {J : I → Type*} [Fintype L] [Fintype K] [∀ i, Fintype (J i)]

/-- Feasibility of `sol` for the LBBD master problem (`IsMLCPFeasible` + all `A ∈ cuts`). -/
def IsMasterFeasible (inst : MLCPInstance I L K J) (cuts : Finset (BendersCut I K J))
    (sol : MLCPSolution I L K J) : Prop :=
  IsMLCPFeasible inst sol ∧ ∀ A ∈ cuts, satisfiesBendersCut sol A
lemma isMasterFeasible_def (inst : MLCPInstance I L K J) (cuts : Finset (BendersCut I K J))
    (sol : MLCPSolution I L K J) : IsMasterFeasible inst cuts sol =
      (IsMLCPFeasible inst sol ∧ ∀ A ∈ cuts, satisfiesBendersCut sol A) := by rfl
@[simp, grind =] lemma isMasterFeasible_iff (inst : MLCPInstance I L K J)
    (cuts : Finset (BendersCut I K J)) (sol : MLCPSolution I L K J) :
    IsMasterFeasible inst cuts sol ↔
      IsMLCPFeasible inst sol ∧ ∀ A ∈ cuts, satisfiesBendersCut sol A := by rfl

/-- Underlying `IsMLCPFeasible` witness of any `IsMasterFeasible` solution. -/
theorem IsMasterFeasible.toIsMLCPFeasible {inst : MLCPInstance I L K J}
    {cuts : Finset (BendersCut I K J)} {sol : MLCPSolution I L K J}
    (h : IsMasterFeasible inst cuts sol) : IsMLCPFeasible inst sol :=
  ((isMasterFeasible_iff inst cuts sol).mp h).1

/-- Cut-satisfaction projection of `IsMasterFeasible`. -/
theorem IsMasterFeasible.satisfiesCut {inst : MLCPInstance I L K J}
    {cuts : Finset (BendersCut I K J)} {sol : MLCPSolution I L K J}
    (h : IsMasterFeasible inst cuts sol) {A : BendersCut I K J} (hA : A ∈ cuts) :
    satisfiesBendersCut sol A := ((isMasterFeasible_iff inst cuts sol).mp h).2 A hA

/-- With no cuts (`cuts = ∅`), master feasibility coincides with `IsMLCPFeasible`. -/
theorem isMasterFeasible_empty_iff (inst : MLCPInstance I L K J) (sol : MLCPSolution I L K J) :
    IsMasterFeasible inst ∅ sol ↔ IsMLCPFeasible inst sol := by simp

/-- Relaxing the cut family `cuts₁ ⊆ cuts₂` preserves master feasibility. -/
theorem IsMasterFeasible.mono_cuts {inst : MLCPInstance I L K J}
    {cuts₁ cuts₂ : Finset (BendersCut I K J)} {sol : MLCPSolution I L K J}
    (hSub : cuts₁ ⊆ cuts₂) (h : IsMasterFeasible inst cuts₂ sol) :
    IsMasterFeasible inst cuts₁ sol :=
  (isMasterFeasible_iff inst cuts₁ sol).mpr
    ⟨h.toIsMLCPFeasible, fun _ hA ↦ h.satisfiesCut (hSub hA)⟩

end MasterFeasibility

section MasterOptimality

variable {I L K : Type*} {J : I → Type*} [Fintype I] [Fintype L] [Fintype K] [∀ i, Fintype (J i)]

/-- Optimality of `sol` for the cut-constrained MLCP master problem over `cuts`. -/
def IsMasterOptimal (inst : MLCPInstance I L K J) (cuts : Finset (BendersCut I K J))
    (sol : MLCPSolution I L K J) : Prop := IsMasterFeasible inst cuts sol ∧
  ∀ sol', IsMasterFeasible inst cuts sol' → mlcpObjective inst sol ≤ mlcpObjective inst sol'
lemma isMasterOptimal_def (inst : MLCPInstance I L K J) (cuts : Finset (BendersCut I K J))
    (sol : MLCPSolution I L K J) : IsMasterOptimal inst cuts sol =
      (IsMasterFeasible inst cuts sol ∧ ∀ sol', IsMasterFeasible inst cuts sol' →
        mlcpObjective inst sol ≤ mlcpObjective inst sol') := by rfl
@[simp, grind =] lemma isMasterOptimal_iff (inst : MLCPInstance I L K J)
    (cuts : Finset (BendersCut I K J)) (sol : MLCPSolution I L K J) :
    IsMasterOptimal inst cuts sol ↔ IsMasterFeasible inst cuts sol ∧
      ∀ sol', IsMasterFeasible inst cuts sol' →
        mlcpObjective inst sol ≤ mlcpObjective inst sol' := by rfl

/-- Finite attainment of the master optimum whenever `IsMasterFeasible` is satisfiable. -/
theorem exists_isMasterOptimal_of_exists_feasible (inst : MLCPInstance I L K J)
    (cuts : Finset (BendersCut I K J)) (hEx : ∃ sol, IsMasterFeasible inst cuts sol) :
    ∃ ρ, IsMasterOptimal inst cuts ρ := by
  let objVec : ((Σ i : I, J i) × K → ℝ) → ℝ := fun w ↦
    (∑ i : I, ∑ j : J i, ∑ k : K, w (⟨i, j⟩, k) * (1 - inst.dayIndicator i j)) +
      inst.eps * ∑ i : I, ∑ j : J i, ∑ k : K, w (⟨i, j⟩, k)
  have hObjEq : ∀ sol : MLCPSolution I L K J, mlcpObjective inst sol = objVec sol.assignVec :=
    fun sol ↦ by simp only [mlcpObjective_def, objVec, MLCPSolution.assignVec_apply]
  let V : Set ℝ := (mlcpObjective inst) '' {sol | IsMasterFeasible inst cuts sol}
  have hVFin : V.Finite :=
    ((finite_isBinaryVec ((Σ i : I, J i) × K)).image objVec).subset fun _ ⟨sol, hFeas, hEq⟩ ↦
      ⟨sol.assignVec, sol.isBinaryVec_assignVec hFeas.toIsMLCPFeasible.assignBin,
        (hObjEq sol).symm.trans hEq⟩
  rcases hEx with ⟨sol₀, hSol₀⟩
  have hFinNe : hVFin.toFinset.Nonempty :=
    ⟨mlcpObjective inst sol₀, hVFin.mem_toFinset.mpr ⟨sol₀, hSol₀, rfl⟩⟩
  rcases hVFin.mem_toFinset.mp (Finset.min'_mem hVFin.toFinset hFinNe) with ⟨ρ, hρFeas, hρEq⟩
  refine ⟨ρ, (isMasterOptimal_iff inst cuts ρ).mpr ⟨hρFeas, fun sol' hSol' ↦ ?_⟩⟩
  rw [hρEq]; exact Finset.min'_le _ _ (hVFin.mem_toFinset.mpr ⟨sol', hSol', rfl⟩)

/-- Master relaxation property: under sound cuts, `IsMSLCPFeasible` implies `IsMasterFeasible`. -/
theorem IsMSLCPFeasible.toIsMasterFeasible {inst : MLCPInstance I L K J}
    {S : Finset (MaintenanceShift L)} {Nbar : ℕ} {cuts : Finset (BendersCut I K J)}
    {sol : MLCPSolution I L K J} (h : IsMSLCPFeasible inst S Nbar sol)
    (hSound : ∀ A ∈ cuts, IsSoundBendersCut inst S Nbar A) : IsMasterFeasible inst cuts sol :=
  (isMasterFeasible_iff inst cuts sol).mpr ⟨h.toIsMLCPFeasible, fun A hA ↦
    (isSoundBendersCut_iff inst S Nbar A).mp (hSound A hA) sol h.toIsMLCPFeasible
      fun _ hs ↦ h.appFeasible h.toIsMLCPFeasible hs⟩

/-- Valid LBBD lower bound: under sound cuts, any master optimum lower-bounds `mlcpObjective`. -/
theorem IsMasterOptimal.le_mslcpObjective {inst : MLCPInstance I L K J}
    {S : Finset (MaintenanceShift L)} {Nbar : ℕ} {cuts : Finset (BendersCut I K J)}
    {ρ sol' : MLCPSolution I L K J} (hOpt : IsMasterOptimal inst cuts ρ)
    (hSound : ∀ A ∈ cuts, IsSoundBendersCut inst S Nbar A)
    (hFeas' : IsMSLCPFeasible inst S Nbar sol') : mlcpObjective inst ρ ≤ mlcpObjective inst sol' :=
  ((isMasterOptimal_iff inst cuts ρ).mp hOpt).2 sol' (hFeas'.toIsMasterFeasible hSound)

/-- Monotonicity of master objective lower bounds across expanding cut pools `cuts₁ ⊆ cuts₂`. -/
theorem IsMasterOptimal.mono_cuts {inst : MLCPInstance I L K J}
    {cuts₁ cuts₂ : Finset (BendersCut I K J)} {ρ₁ ρ₂ : MLCPSolution I L K J}
    (hSub : cuts₁ ⊆ cuts₂) (hOpt₁ : IsMasterOptimal inst cuts₁ ρ₁)
    (hFeas₂ : IsMasterFeasible inst cuts₂ ρ₂) : mlcpObjective inst ρ₁ ≤ mlcpObjective inst ρ₂ :=
  ((isMasterOptimal_iff inst cuts₁ ρ₁).mp hOpt₁).2 ρ₂ (hFeas₂.mono_cuts hSub)

end MasterOptimality

/-! ### 3. LBBD cut accumulation, stopping criterion, global optimality, and finite convergence -/

section TraceHelpers
private lemma satisfiesBendersCut_congr_assignVec {I L K : Type*} {J : I → Type*}
    {sol₁ sol₂ : MLCPSolution I L K J} (hEq : sol₁.assignVec = sol₂.assignVec)
    (A : BendersCut I K J) : satisfiesBendersCut sol₁ A ↔ satisfiesBendersCut sol₂ A := by
  have hSlack : bendersCutSlack sol₁ A = bendersCutSlack sol₂ A := by
    rw [bendersCutSlack_def, bendersCutSlack_def]
    refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
    have hk := congrFun hEq (⟨a.unit, a.mo⟩, k); simp only [MLCPSolution.assignVec_apply] at hk
    rw [hk]
  rw [satisfiesBendersCut_iff, satisfiesBendersCut_iff, hSlack]

private lemma cuts_mono_of_step {α : Type*} {M : ℕ} {cuts : ℕ → Finset α}
    (hSub : ∀ κ < M, cuts κ ⊆ cuts (κ + 1)) {κ₁ κ₂ : ℕ} (h12 : κ₁ < κ₂) (h2M : κ₂ ≤ M) :
    cuts (κ₁ + 1) ⊆ cuts κ₂ := by
  induction κ₂ with
  | zero => omega
  | succ n ih =>
    rcases Nat.eq_or_lt_of_le (Nat.succ_le_of_lt h12) with hEq | hLt
    · have hEq' : κ₁ + 1 = n + 1 := hEq; rw [hEq']
    · exact (ih (Nat.lt_of_succ_lt_succ hLt) (Nat.le_of_succ_le h2M)).trans
        (hSub n (Nat.lt_of_succ_le h2M))
end TraceHelpers

/-- Return value of the iterative LBBD algorithm for the MSLCP: `.optimal ρ` at natural termination
`|C^*_{κ-1}| = |C^*_κ|`, `.suboptimalTimeout ρ` when the time/fuel budget expires after computing
master optimum `ρ`, or `.infeasible` when the master problem has no feasible solution. -/
inductive MSLCPResult (I L K : Type*) (J : I → Type*) where
  /-- Globally optimal MSLCP solution returned when no violated shifts remain. -/
  | optimal (ρ : MLCPSolution I L K J)
  /-- Best found MLCP-feasible lower-bounding solution returned when the time budget expires. -/
  | suboptimalTimeout (ρ : MLCPSolution I L K J)
  /-- Certificate that no MSLCP-feasible solution exists. -/
  | infeasible

section LBBDAlgorithm

variable {I L K : Type*} {J : I → Type*} [Fintype I] [Fintype L] [Fintype K] [∀ i, Fintype (J i)]
  [DecidableEq (MaintJob I K J)]

section AccumulateDefs

variable {inst : MLCPInstance I L K J} (cuts : Finset (BendersCut I K J))
  (S : Finset (MaintenanceShift L)) (Nbar : ℕ) (ρ : MLCPSolution I L K J)
  (hfeas : IsMLCPFeasible inst ρ)
  (gen : ∀ s ∈ S, appMinTeams (shiftAPPInstance inst ρ hfeas s) Nbar = ⊤ →
    Finset (BendersCut I K J))

/-- Single-iteration shift-loop cut accumulation: adjoins `gen s hs hTop` to `cuts` across every
monitored shift `s ∈ S` where `appMinTeams (shiftAPPInstance inst ρ hfeas s) Nbar = ⊤`. -/
noncomputable def accumulateCuts : Finset (BendersCut I K J) :=
  cuts ∪ S.attach.biUnion fun s ↦
    @dite (Finset (BendersCut I K J)) (appMinTeams (shiftAPPInstance inst ρ hfeas s.1) Nbar = ⊤)
      (Classical.propDecidable _) (fun hTop ↦ gen s.1 s.2 hTop) (fun _ ↦ ∅)
lemma accumulateCuts_def : accumulateCuts cuts S Nbar ρ hfeas gen = cuts ∪ S.attach.biUnion fun s ↦
    @dite (Finset (BendersCut I K J)) (appMinTeams (shiftAPPInstance inst ρ hfeas s.1) Nbar = ⊤)
      (Classical.propDecidable _) (fun hTop ↦ gen s.1 s.2 hTop) (fun _ ↦ ∅) := by rfl

/-- Cut accumulation is monotone (`cuts ⊆ accumulateCuts ...`). -/
theorem subset_accumulateCuts : cuts ⊆ accumulateCuts cuts S Nbar ρ hfeas gen := by
  rw [accumulateCuts_def]; exact Finset.subset_union_left

/-- When no monitored shift violates capacity (`∀ s ∈ S, appMinTeams ... < ⊤`), `accumulateCuts`
leaves `cuts` unchanged. -/
theorem accumulateCuts_eq_self_of_forall_lt_top
    (hAllLt : ∀ s ∈ S, appMinTeams (shiftAPPInstance inst ρ hfeas s) Nbar < ⊤) :
    accumulateCuts cuts S Nbar ρ hfeas gen = cuts := by
  ext A; rw [accumulateCuts_def, Finset.mem_union, Finset.mem_biUnion]
  refine ⟨fun h ↦ h.elim id fun ⟨⟨s, hs⟩, _, hMem⟩ ↦ ?_, Or.inl⟩
  dsimp only at hMem; rw [dite_eq_right (hAllLt s hs).ne] at hMem
  exact absurd hMem (Finset.notMem_empty A)

end AccumulateDefs

section AccumulateTheorems

variable {inst : MLCPInstance I L K J} {cuts : Finset (BendersCut I K J)}
  {S : Finset (MaintenanceShift L)} {Nbar : ℕ} {ρ : MLCPSolution I L K J}
  {hfeas : IsMLCPFeasible inst ρ}
  {gen : ∀ s ∈ S, appMinTeams (shiftAPPInstance inst ρ hfeas s) Nbar = ⊤ →
    Finset (BendersCut I K J)}

/-- Membership characterization for `accumulateCuts`. -/
theorem mem_accumulateCuts_iff {A : BendersCut I K J} :
    A ∈ accumulateCuts cuts S Nbar ρ hfeas gen ↔
      A ∈ cuts ∨ ∃ (s : MaintenanceShift L) (hs : s ∈ S)
        (hTop : appMinTeams (shiftAPPInstance inst ρ hfeas s) Nbar = ⊤), A ∈ gen s hs hTop := by
  rw [accumulateCuts_def, Finset.mem_union, Finset.mem_biUnion]
  refine or_congr_right ⟨?_, fun ⟨s, hs, hTop, hMem⟩ ↦
    ⟨⟨s, hs⟩, Finset.mem_attach _ _, by dsimp only; rwa [dite_eq_left hTop]⟩⟩
  rintro ⟨⟨s, hs⟩, _, hMem⟩; dsimp only at hMem; split_ifs at hMem with hTop
  · exact ⟨s, hs, hTop, hMem⟩
  · exact absurd hMem (Finset.notMem_empty A)

/-- Soundness preservation across `accumulateCuts` when initial and generated cuts are sound. -/
theorem isSoundBendersCut_of_mem_accumulateCuts
    (hCutsSound : ∀ A ∈ cuts, IsSoundBendersCut inst S Nbar A)
    (hGenSound : ∀ s (hs : s ∈ S) hTop, ∀ A ∈ gen s hs hTop, IsSoundBendersCut inst S Nbar A) :
    ∀ A ∈ accumulateCuts cuts S Nbar ρ hfeas gen, IsSoundBendersCut inst S Nbar A := fun A hA ↦
  (mem_accumulateCuts_iff.mp hA).elim (hCutsSound A) fun ⟨s, hs, hTop, hGen⟩ ↦
    hGenSound s hs hTop A hGen

/-- Progress on any capacity violation: `accumulateCuts` strictly increases cut-set cardinality and
renders `ρ` master-infeasible. -/
theorem card_lt_accumulateCuts_and_not_isMasterFeasible (hMaster : IsMasterFeasible inst cuts ρ)
    (hGenNe : ∀ s (hs : s ∈ S) hTop, (gen s hs hTop).Nonempty)
    (hGenCut : ∀ s (hs : s ∈ S) hTop, ∀ A ∈ gen s hs hTop, ¬ satisfiesBendersCut ρ A)
    (hViol : ∃ s ∈ S, appMinTeams (shiftAPPInstance inst ρ hfeas s) Nbar = ⊤) :
    cuts.card < (accumulateCuts cuts S Nbar ρ hfeas gen).card ∧
      ¬ IsMasterFeasible inst (accumulateCuts cuts S Nbar ρ hfeas gen) ρ := by
  rcases hViol with ⟨s, hs, hTop⟩; obtain ⟨A, hA⟩ := hGenNe s hs hTop
  have hNotSat := hGenCut s hs hTop A hA
  have hAMem : A ∈ accumulateCuts cuts S Nbar ρ hfeas gen :=
    mem_accumulateCuts_iff.mpr (Or.inr ⟨s, hs, hTop, hA⟩)
  have hSSub : cuts ⊂ accumulateCuts cuts S Nbar ρ hfeas gen :=
    (Finset.ssubset_iff_of_subset (subset_accumulateCuts cuts S Nbar ρ hfeas gen)).mpr
      ⟨A, hAMem, fun hIn ↦ hNotSat (hMaster.satisfiesCut hIn)⟩
  exact ⟨Finset.card_lt_card hSSub, fun hMaster' ↦ hNotSat (hMaster'.satisfiesCut hAMem)⟩

/-- Exactness of the cardinality stopping criterion `|C^*_{κ-1}| = |C^*_κ|`: holds iff every shift
`s ∈ S` satisfies `appMinTeams (shiftAPPInstance inst ρ hfeas s) Nbar < ⊤`. -/
theorem card_accumulateCuts_eq_iff (hMaster : IsMasterFeasible inst cuts ρ)
    (hGenNe : ∀ s (hs : s ∈ S) hTop, (gen s hs hTop).Nonempty)
    (hGenCut : ∀ s (hs : s ∈ S) hTop, ∀ A ∈ gen s hs hTop, ¬ satisfiesBendersCut ρ A) :
    (accumulateCuts cuts S Nbar ρ hfeas gen).card = cuts.card ↔
      ∀ s ∈ S, appMinTeams (shiftAPPInstance inst ρ hfeas s) Nbar < ⊤ := by
  refine ⟨fun hEq s hs ↦ ?_, fun hAllLt ↦ by
    rw [accumulateCuts_eq_self_of_forall_lt_top cuts S Nbar ρ hfeas gen hAllLt]⟩
  by_contra hNotLt
  have hTop := not_ne_iff.mp (mt WithTop.lt_top_iff_ne_top.mpr hNotLt)
  exact absurd hEq (card_lt_accumulateCuts_and_not_isMasterFeasible hMaster hGenNe hGenCut
    ⟨s, hs, hTop⟩).1.ne'

/-- Global optimality at natural termination of the LBBD loop (`|C^*_{κ-1}| = |C^*_κ|`). -/
theorem isMSLCPOptimal_of_card_accumulateCuts_eq (hOpt : IsMasterOptimal inst cuts ρ)
    (hSound : ∀ A ∈ cuts, IsSoundBendersCut inst S Nbar A)
    (hGenNe : ∀ s (hs : s ∈ S) hTop, (gen s hs hTop).Nonempty)
    (hGenCut : ∀ s (hs : s ∈ S) hTop, ∀ A ∈ gen s hs hTop, ¬ satisfiesBendersCut ρ A)
    (hCardEq : (accumulateCuts cuts S Nbar ρ hfeas gen).card = cuts.card) :
    IsMSLCPOptimal inst S Nbar ρ := by
  have hAllLt := (card_accumulateCuts_eq_iff ((isMasterOptimal_iff inst cuts ρ).mp hOpt).1
    hGenNe hGenCut).mp hCardEq
  exact (isMSLCPOptimal_iff inst S Nbar ρ).mpr
    ⟨(isMSLCPFeasible_iff_appMinTeams_lt_top inst S Nbar ρ).mpr ⟨hfeas, hAllLt⟩,
      fun _ hSol' ↦ hOpt.le_mslcpObjective hSound hSol'⟩

end AccumulateTheorems

/-! #### Concrete specializations to the four Section 5.3 cut generation procedures -/

section ThreeParamVariants

section Defs

variable {inst : MLCPInstance I L K J} (cuts : Finset (BendersCut I K J))
  (S : Finset (MaintenanceShift L)) (Nbar : ℕ) (ρ : MLCPSolution I L K J)
  (hfeas : IsMLCPFeasible inst ρ)

/-- Cut accumulation specialized to the Naive cut generator (`naiveShiftCuts`). -/
noncomputable def naiveAccumulateCuts : Finset (BendersCut I K J) :=
  accumulateCuts cuts S Nbar ρ hfeas fun s _ _ ↦ naiveShiftCuts inst ρ s
lemma naiveAccumulateCuts_def : naiveAccumulateCuts cuts S Nbar ρ hfeas =
    accumulateCuts cuts S Nbar ρ hfeas fun s _ _ ↦ naiveShiftCuts inst ρ s := by rfl

/-- Subset monotonicity of `naiveAccumulateCuts`. -/
theorem subset_naiveAccumulateCuts : cuts ⊆ naiveAccumulateCuts cuts S Nbar ρ hfeas := by
  rw [naiveAccumulateCuts_def]; exact subset_accumulateCuts _ _ _ _ _ _

/-- Cut accumulation specialized to the multi-run Basic Heuristic cut generator
(`basicHeuristicShiftCuts`) over per-shift candidate job orderings `orders`. -/
noncomputable def basicHeuristicAccumulateCuts
    (orders : ∀ s ∈ S, List (List (shiftMaintJobs inst ρ s))) : Finset (BendersCut I K J) :=
  accumulateCuts cuts S Nbar ρ hfeas fun s hs _ ↦
    basicHeuristicShiftCuts inst ρ hfeas s Nbar (orders s hs)
lemma basicHeuristicAccumulateCuts_def (orders : ∀ s ∈ S, List (List (shiftMaintJobs inst ρ s))) :
    basicHeuristicAccumulateCuts cuts S Nbar ρ hfeas orders =
      accumulateCuts cuts S Nbar ρ hfeas fun s hs _ ↦
        basicHeuristicShiftCuts inst ρ hfeas s Nbar (orders s hs) := by rfl

/-- Subset monotonicity of `basicHeuristicAccumulateCuts`. -/
theorem subset_basicHeuristicAccumulateCuts
    (orders : ∀ s ∈ S, List (List (shiftMaintJobs inst ρ s))) :
    cuts ⊆ basicHeuristicAccumulateCuts cuts S Nbar ρ hfeas orders := by
  rw [basicHeuristicAccumulateCuts_def]; exact subset_accumulateCuts _ _ _ _ _ _

/-- Cut accumulation specialized to the Binary Search Heuristic cut generator
(`binarySearchShiftCuts`). -/
noncomputable def binarySearchAccumulateCuts : Finset (BendersCut I K J) :=
  accumulateCuts cuts S Nbar ρ hfeas fun s _ _ ↦ binarySearchShiftCuts inst ρ hfeas s Nbar
lemma binarySearchAccumulateCuts_def : binarySearchAccumulateCuts cuts S Nbar ρ hfeas =
    accumulateCuts cuts S Nbar ρ hfeas fun s _ _ ↦
      binarySearchShiftCuts inst ρ hfeas s Nbar := by rfl

/-- Subset monotonicity of `binarySearchAccumulateCuts`. -/
theorem subset_binarySearchAccumulateCuts :
    cuts ⊆ binarySearchAccumulateCuts cuts S Nbar ρ hfeas := by
  rw [binarySearchAccumulateCuts_def]; exact subset_accumulateCuts _ _ _ _ _ _

end Defs

section Theorems

variable {inst : MLCPInstance I L K J} {cuts : Finset (BendersCut I K J)}
  {S : Finset (MaintenanceShift L)} {Nbar : ℕ} {ρ : MLCPSolution I L K J}
  (hfeas : IsMLCPFeasible inst ρ)

/-- Soundness preservation for `naiveAccumulateCuts`. -/
theorem naiveAccumulateCuts_sound (hSound : ∀ A ∈ cuts, IsSoundBendersCut inst S Nbar A) :
    ∀ A ∈ naiveAccumulateCuts cuts S Nbar ρ hfeas, IsSoundBendersCut inst S Nbar A := by
  rw [naiveAccumulateCuts_def]; exact isSoundBendersCut_of_mem_accumulateCuts hSound
    fun _ hs hTop A hA ↦ ((naiveShiftCuts_sound hfeas hs hTop).2 A hA).2.2.1

/-- Stopping-criterion exactness for `naiveAccumulateCuts`. -/
theorem card_naiveAccumulateCuts_eq_iff (hMaster : IsMasterFeasible inst cuts ρ) :
    (naiveAccumulateCuts cuts S Nbar ρ hfeas).card = cuts.card ↔
      ∀ s ∈ S, appMinTeams (shiftAPPInstance inst ρ hfeas s) Nbar < ⊤ := by
  rw [naiveAccumulateCuts_def]
  exact card_accumulateCuts_eq_iff hMaster (fun _ hs hTop ↦ (naiveShiftCuts_sound hfeas hs hTop).1)
    (fun _ hs hTop A hA ↦ ((naiveShiftCuts_sound hfeas hs hTop).2 A hA).2.2.2)

/-- Strict cut-pool growth and self-cutoff of `naiveAccumulateCuts` on any capacity violation. -/
theorem card_lt_naiveAccumulateCuts_of_exists_eq_top (hMaster : IsMasterFeasible inst cuts ρ)
    (hViol : ∃ s ∈ S, appMinTeams (shiftAPPInstance inst ρ hfeas s) Nbar = ⊤) :
    cuts.card < (naiveAccumulateCuts cuts S Nbar ρ hfeas).card ∧
      ¬ IsMasterFeasible inst (naiveAccumulateCuts cuts S Nbar ρ hfeas) ρ := by
  rw [naiveAccumulateCuts_def]; exact card_lt_accumulateCuts_and_not_isMasterFeasible hMaster
    (fun _ hs hTop ↦ (naiveShiftCuts_sound hfeas hs hTop).1)
    (fun _ hs hTop A hA ↦ ((naiveShiftCuts_sound hfeas hs hTop).2 A hA).2.2.2) hViol

/-- Global MSLCP optimality when `naiveAccumulateCuts` adds zero new cuts. -/
theorem isMSLCPOptimal_of_naive_card_eq (hOpt : IsMasterOptimal inst cuts ρ)
    (hSound : ∀ A ∈ cuts, IsSoundBendersCut inst S Nbar A)
    (hCardEq : (naiveAccumulateCuts cuts S Nbar ρ hfeas).card = cuts.card) :
    IsMSLCPOptimal inst S Nbar ρ := by
  rw [naiveAccumulateCuts_def] at hCardEq; exact isMSLCPOptimal_of_card_accumulateCuts_eq hOpt
    hSound (fun _ hs hTop ↦ (naiveShiftCuts_sound hfeas hs hTop).1)
    (fun _ hs hTop A hA ↦ ((naiveShiftCuts_sound hfeas hs hTop).2 A hA).2.2.2) hCardEq

/-- Soundness preservation for `basicHeuristicAccumulateCuts`. -/
theorem basicHeuristicAccumulateCuts_sound
    {orders : ∀ s ∈ S, List (List (shiftMaintJobs inst ρ s))}
    (hNe : ∀ s (hs : s ∈ S), orders s hs ≠ [])
    (hOrders : ∀ s (hs : s ∈ S), ∀ ord ∈ orders s hs, ord.toFinset = Finset.univ)
    (hSound : ∀ A ∈ cuts, IsSoundBendersCut inst S Nbar A) :
    ∀ A ∈ basicHeuristicAccumulateCuts cuts S Nbar ρ hfeas orders,
      IsSoundBendersCut inst S Nbar A := by
  rw [basicHeuristicAccumulateCuts_def]; exact isSoundBendersCut_of_mem_accumulateCuts hSound
    fun s hs hTop A hA ↦
      ((basicHeuristicShiftCuts_sound hfeas hs (hNe s hs) (hOrders s hs) hTop).2 A hA).2.2.1

/-- Stopping-criterion exactness for `basicHeuristicAccumulateCuts`. -/
theorem card_basicHeuristicAccumulateCuts_eq_iff
    {orders : ∀ s ∈ S, List (List (shiftMaintJobs inst ρ s))}
    (hNe : ∀ s (hs : s ∈ S), orders s hs ≠ [])
    (hOrders : ∀ s (hs : s ∈ S), ∀ ord ∈ orders s hs, ord.toFinset = Finset.univ)
    (hMaster : IsMasterFeasible inst cuts ρ) :
    (basicHeuristicAccumulateCuts cuts S Nbar ρ hfeas orders).card = cuts.card ↔
      ∀ s ∈ S, appMinTeams (shiftAPPInstance inst ρ hfeas s) Nbar < ⊤ := by
  rw [basicHeuristicAccumulateCuts_def]; exact card_accumulateCuts_eq_iff hMaster
    (fun s hs hTop ↦ (basicHeuristicShiftCuts_sound hfeas hs (hNe s hs) (hOrders s hs) hTop).1)
    (fun s hs hTop A hA ↦
      ((basicHeuristicShiftCuts_sound hfeas hs (hNe s hs) (hOrders s hs) hTop).2 A hA).2.2.2)

/-- Strict cut-pool growth and self-cutoff of `basicHeuristicAccumulateCuts` on capacity violation.
-/
theorem card_lt_basicHeuristicAccumulateCuts_of_exists_eq_top
    {orders : ∀ s ∈ S, List (List (shiftMaintJobs inst ρ s))}
    (hNe : ∀ s (hs : s ∈ S), orders s hs ≠ [])
    (hOrders : ∀ s (hs : s ∈ S), ∀ ord ∈ orders s hs, ord.toFinset = Finset.univ)
    (hMaster : IsMasterFeasible inst cuts ρ)
    (hViol : ∃ s ∈ S, appMinTeams (shiftAPPInstance inst ρ hfeas s) Nbar = ⊤) :
    cuts.card < (basicHeuristicAccumulateCuts cuts S Nbar ρ hfeas orders).card ∧
      ¬ IsMasterFeasible inst (basicHeuristicAccumulateCuts cuts S Nbar ρ hfeas orders) ρ := by
  rw [basicHeuristicAccumulateCuts_def]; exact card_lt_accumulateCuts_and_not_isMasterFeasible
    hMaster
    (fun s hs hTop ↦ (basicHeuristicShiftCuts_sound hfeas hs (hNe s hs) (hOrders s hs) hTop).1)
    (fun s hs hTop A hA ↦
      ((basicHeuristicShiftCuts_sound hfeas hs (hNe s hs) (hOrders s hs) hTop).2 A hA).2.2.2) hViol

/-- Global MSLCP optimality when `basicHeuristicAccumulateCuts` adds zero new cuts. -/
theorem isMSLCPOptimal_of_basicHeuristic_card_eq
    {orders : ∀ s ∈ S, List (List (shiftMaintJobs inst ρ s))}
    (hNe : ∀ s (hs : s ∈ S), orders s hs ≠ [])
    (hOrders : ∀ s (hs : s ∈ S), ∀ ord ∈ orders s hs, ord.toFinset = Finset.univ)
    (hOpt : IsMasterOptimal inst cuts ρ) (hSound : ∀ A ∈ cuts, IsSoundBendersCut inst S Nbar A)
    (hCardEq : (basicHeuristicAccumulateCuts cuts S Nbar ρ hfeas orders).card = cuts.card) :
    IsMSLCPOptimal inst S Nbar ρ := by
  rw [basicHeuristicAccumulateCuts_def] at hCardEq
  exact isMSLCPOptimal_of_card_accumulateCuts_eq hOpt hSound
    (fun s hs hTop ↦ (basicHeuristicShiftCuts_sound hfeas hs (hNe s hs) (hOrders s hs) hTop).1)
    (fun s hs hTop A hA ↦
      ((basicHeuristicShiftCuts_sound hfeas hs (hNe s hs) (hOrders s hs) hTop).2 A hA).2.2.2)
    hCardEq

/-- Soundness preservation for `binarySearchAccumulateCuts`. -/
theorem binarySearchAccumulateCuts_sound (hSound : ∀ A ∈ cuts, IsSoundBendersCut inst S Nbar A) :
    ∀ A ∈ binarySearchAccumulateCuts cuts S Nbar ρ hfeas, IsSoundBendersCut inst S Nbar A := by
  rw [binarySearchAccumulateCuts_def]; exact isSoundBendersCut_of_mem_accumulateCuts hSound
    fun _ hs hTop A hA ↦ ((binarySearchShiftCuts_sound hfeas hs hTop).2.2 A hA).2.2.1

/-- Stopping-criterion exactness for `binarySearchAccumulateCuts`. -/
theorem card_binarySearchAccumulateCuts_eq_iff (hMaster : IsMasterFeasible inst cuts ρ) :
    (binarySearchAccumulateCuts cuts S Nbar ρ hfeas).card = cuts.card ↔
      ∀ s ∈ S, appMinTeams (shiftAPPInstance inst ρ hfeas s) Nbar < ⊤ := by
  rw [binarySearchAccumulateCuts_def]; exact card_accumulateCuts_eq_iff hMaster
    (fun _ hs hTop ↦ (binarySearchShiftCuts_sound hfeas hs hTop).1)
    (fun _ hs hTop A hA ↦ ((binarySearchShiftCuts_sound hfeas hs hTop).2.2 A hA).2.2.2)

/-- Strict cut-pool growth and self-cutoff of `binarySearchAccumulateCuts` on capacity violation. -/
theorem card_lt_binarySearchAccumulateCuts_of_exists_eq_top (hMaster : IsMasterFeasible inst cuts ρ)
    (hViol : ∃ s ∈ S, appMinTeams (shiftAPPInstance inst ρ hfeas s) Nbar = ⊤) :
    cuts.card < (binarySearchAccumulateCuts cuts S Nbar ρ hfeas).card ∧
      ¬ IsMasterFeasible inst (binarySearchAccumulateCuts cuts S Nbar ρ hfeas) ρ := by
  rw [binarySearchAccumulateCuts_def]; exact card_lt_accumulateCuts_and_not_isMasterFeasible hMaster
    (fun _ hs hTop ↦ (binarySearchShiftCuts_sound hfeas hs hTop).1)
    (fun _ hs hTop A hA ↦ ((binarySearchShiftCuts_sound hfeas hs hTop).2.2 A hA).2.2.2) hViol

/-- Global MSLCP optimality when `binarySearchAccumulateCuts` adds zero new cuts. -/
theorem isMSLCPOptimal_of_binarySearch_card_eq (hOpt : IsMasterOptimal inst cuts ρ)
    (hSound : ∀ A ∈ cuts, IsSoundBendersCut inst S Nbar A)
    (hCardEq : (binarySearchAccumulateCuts cuts S Nbar ρ hfeas).card = cuts.card) :
    IsMSLCPOptimal inst S Nbar ρ := by
  rw [binarySearchAccumulateCuts_def] at hCardEq
  exact isMSLCPOptimal_of_card_accumulateCuts_eq hOpt hSound
    (fun _ hs hTop ↦ (binarySearchShiftCuts_sound hfeas hs hTop).1)
    (fun _ hs hTop A hA ↦ ((binarySearchShiftCuts_sound hfeas hs hTop).2.2 A hA).2.2.2) hCardEq

end Theorems
end ThreeParamVariants

section MinCutVariant

section MinCutDefs

variable {inst : MLCPInstance I L K J} (cuts : Finset (BendersCut I K J))
  (S : Finset (MaintenanceShift L)) (ρ : MLCPSolution I L K J) (hfeas : IsMLCPFeasible inst ρ)
  (c : ℝ) (hc : 0 < c) (intDur : ∀ s ∈ S, shiftMaintJobs inst ρ s → ℕ)
  (hRel : ∀ s ∈ S, ∀ q : shiftMaintJobs inst ρ s, 0 ≤ (shiftAPPInstance inst ρ hfeas s).release q)
  (hDurEq : ∀ (s : MaintenanceShift L) (hs : s ∈ S) (q : shiftMaintJobs inst ρ s),
    c * (shiftAPPInstance inst ρ hfeas s).duration q = (intDur s hs q : ℝ))

/-- Single-team (`Nbar = 1`) cut accumulation specialized to the Min-Cut generator with fallback
(`minCutWithFallbackShiftCuts`) at positive time-scaling factor `c > 0`. -/
noncomputable def minCutAccumulateCuts : Finset (BendersCut I K J) :=
  accumulateCuts cuts S 1 ρ hfeas fun s hs _ ↦
    minCutWithFallbackShiftCuts inst ρ hfeas s c hc (intDur s hs) (hRel s hs) (hDurEq s hs)
lemma minCutAccumulateCuts_def : minCutAccumulateCuts cuts S ρ hfeas c hc intDur hRel hDurEq =
    accumulateCuts cuts S 1 ρ hfeas fun s hs _ ↦
      minCutWithFallbackShiftCuts inst ρ hfeas s c hc (intDur s hs) (hRel s hs)
        (hDurEq s hs) := by rfl

/-- Subset monotonicity of `minCutAccumulateCuts`. -/
theorem subset_minCutAccumulateCuts :
    cuts ⊆ minCutAccumulateCuts cuts S ρ hfeas c hc intDur hRel hDurEq := by
  rw [minCutAccumulateCuts_def]; exact subset_accumulateCuts _ _ _ _ _ _

end MinCutDefs

section MinCutTheorems

variable {inst : MLCPInstance I L K J} {cuts : Finset (BendersCut I K J)}
  {S : Finset (MaintenanceShift L)} {ρ : MLCPSolution I L K J} (hfeas : IsMLCPFeasible inst ρ)
  {c : ℝ} (hc : 0 < c) {intDur : ∀ s ∈ S, shiftMaintJobs inst ρ s → ℕ}
  {hRel : ∀ s ∈ S, ∀ q : shiftMaintJobs inst ρ s, 0 ≤ (shiftAPPInstance inst ρ hfeas s).release q}
  {hDurEq : ∀ (s : MaintenanceShift L) (hs : s ∈ S) (q : shiftMaintJobs inst ρ s),
    c * (shiftAPPInstance inst ρ hfeas s).duration q = (intDur s hs q : ℝ)}

/-- Soundness preservation for `minCutAccumulateCuts`. -/
theorem minCutAccumulateCuts_sound (hSound : ∀ A ∈ cuts, IsSoundBendersCut inst S 1 A) :
    ∀ A ∈ minCutAccumulateCuts cuts S ρ hfeas c hc intDur hRel hDurEq,
      IsSoundBendersCut inst S 1 A := by
  rw [minCutAccumulateCuts_def]; exact isSoundBendersCut_of_mem_accumulateCuts hSound
    fun s hs hTop A hA ↦ ((minCutWithFallbackShiftCuts_sound hfeas hc (intDur := intDur s hs)
      (hRel := hRel s hs) (hDurEq := hDurEq s hs) hs hTop).2.2 A hA).2.2.1

/-- Stopping-criterion exactness for `minCutAccumulateCuts`. -/
theorem card_minCutAccumulateCuts_eq_iff (hMaster : IsMasterFeasible inst cuts ρ) :
    (minCutAccumulateCuts cuts S ρ hfeas c hc intDur hRel hDurEq).card = cuts.card ↔
      ∀ s ∈ S, appMinTeams (shiftAPPInstance inst ρ hfeas s) 1 < ⊤ := by
  rw [minCutAccumulateCuts_def]; exact card_accumulateCuts_eq_iff hMaster
    (fun s hs hTop ↦ (minCutWithFallbackShiftCuts_sound hfeas hc (intDur := intDur s hs)
      (hRel := hRel s hs) (hDurEq := hDurEq s hs) hs hTop).1)
    (fun s hs hTop A hA ↦ ((minCutWithFallbackShiftCuts_sound hfeas hc (intDur := intDur s hs)
      (hRel := hRel s hs) (hDurEq := hDurEq s hs) hs hTop).2.2 A hA).2.2.2)

/-- Strict cut-pool growth and self-cutoff of `minCutAccumulateCuts` on 1-team capacity violation.
-/
theorem card_lt_minCutAccumulateCuts_of_exists_eq_top (hMaster : IsMasterFeasible inst cuts ρ)
    (hViol : ∃ s ∈ S, appMinTeams (shiftAPPInstance inst ρ hfeas s) 1 = ⊤) :
    cuts.card < (minCutAccumulateCuts cuts S ρ hfeas c hc intDur hRel hDurEq).card ∧
      ¬ IsMasterFeasible inst
        (minCutAccumulateCuts cuts S ρ hfeas c hc intDur hRel hDurEq) ρ := by
  rw [minCutAccumulateCuts_def]; exact card_lt_accumulateCuts_and_not_isMasterFeasible hMaster
    (fun s hs hTop ↦ (minCutWithFallbackShiftCuts_sound hfeas hc (intDur := intDur s hs)
      (hRel := hRel s hs) (hDurEq := hDurEq s hs) hs hTop).1)
    (fun s hs hTop A hA ↦ ((minCutWithFallbackShiftCuts_sound hfeas hc (intDur := intDur s hs)
      (hRel := hRel s hs) (hDurEq := hDurEq s hs) hs hTop).2.2 A hA).2.2.2) hViol

/-- Global single-team MSLCP optimality when `minCutAccumulateCuts` adds zero new cuts. -/
theorem isMSLCPOptimal_of_minCut_card_eq (hOpt : IsMasterOptimal inst cuts ρ)
    (hSound : ∀ A ∈ cuts, IsSoundBendersCut inst S 1 A)
    (hCardEq : (minCutAccumulateCuts cuts S ρ hfeas c hc intDur hRel hDurEq).card = cuts.card) :
    IsMSLCPOptimal inst S 1 ρ := by
  rw [minCutAccumulateCuts_def] at hCardEq; exact isMSLCPOptimal_of_card_accumulateCuts_eq hOpt
    hSound (fun s hs hTop ↦ (minCutWithFallbackShiftCuts_sound hfeas hc (intDur := intDur s hs)
      (hRel := hRel s hs) (hDurEq := hDurEq s hs) hs hTop).1)
    (fun s hs hTop A hA ↦ ((minCutWithFallbackShiftCuts_sound hfeas hc (intDur := intDur s hs)
      (hRel := hRel s hs) (hDurEq := hDurEq s hs) hs hTop).2.2 A hA).2.2.2) hCardEq

end MinCutTheorems
end MinCutVariant

/-! #### Pairwise-distinct binary assignments, finite-iteration bound, and `mslcpIter` -/

/-- Along any sequence of `M` non-terminating LBBD iterations `(cuts κ, ρ κ)` (`κ < M`) where `ρ κ`
is master-feasible for `cuts κ` and `cuts (κ + 1) = accumulateCuts (cuts κ) S Nbar (ρ κ) ...`, all
binary assignment vectors `(ρ κ).assignVec` (`κ < M`) are pairwise distinct. -/
theorem assignVec_ne_of_nonterminating_trace {inst : MLCPInstance I L K J}
    {S : Finset (MaintenanceShift L)} {Nbar M : ℕ}
    {cuts : ℕ → Finset (BendersCut I K J)} {ρ : ℕ → MLCPSolution I L K J}
    (hMaster : ∀ κ < M, IsMasterFeasible inst (cuts κ) (ρ κ))
    (gen : ∀ (κ : ℕ) (hκ : κ < M) (s : MaintenanceShift L), s ∈ S →
      appMinTeams (shiftAPPInstance inst (ρ κ) (hMaster κ hκ).toIsMLCPFeasible s) Nbar = ⊤ →
      Finset (BendersCut I K J))
    (hStep : ∀ (κ : ℕ) (hκ : κ < M), cuts (κ + 1) =
      accumulateCuts (cuts κ) S Nbar (ρ κ) (hMaster κ hκ).toIsMLCPFeasible (gen κ hκ))
    (hViol : ∀ (κ : ℕ) (hκ : κ < M), ∃ s ∈ S,
      appMinTeams (shiftAPPInstance inst (ρ κ) (hMaster κ hκ).toIsMLCPFeasible s) Nbar = ⊤)
    (hGenNe : ∀ (κ : ℕ) (hκ : κ < M) s (hs : s ∈ S) hTop, (gen κ hκ s hs hTop).Nonempty)
    (hGenCut : ∀ (κ : ℕ) (hκ : κ < M) s (hs : s ∈ S) hTop,
      ∀ A ∈ gen κ hκ s hs hTop, ¬ satisfiesBendersCut (ρ κ) A)
    {κ₁ κ₂ : ℕ} (h12 : κ₁ < κ₂) (h2M : κ₂ < M) : (ρ κ₁).assignVec ≠ (ρ κ₂).assignVec := by
  have h1M : κ₁ < M := h12.trans h2M
  rcases hViol κ₁ h1M with ⟨s, hs, hTop⟩; obtain ⟨A, hA⟩ := hGenNe κ₁ h1M s hs hTop
  have hInNext : A ∈ cuts (κ₁ + 1) := by
    rw [hStep κ₁ h1M, mem_accumulateCuts_iff]; exact Or.inr ⟨s, hs, hTop, hA⟩
  have hSubAll : ∀ κ < M, cuts κ ⊆ cuts (κ + 1) := fun κ hκ ↦ by
    rw [hStep κ hκ]; exact subset_accumulateCuts _ _ _ _ _ _
  have hSat₂ := (hMaster κ₂ h2M).satisfiesCut (cuts_mono_of_step hSubAll h12 h2M.le hInNext)
  exact fun hVecEq ↦
    hGenCut κ₁ h1M s hs hTop A hA ((satisfiesBendersCut_congr_assignVec hVecEq A).mpr hSat₂)

/-- Exponential finite-iteration bound: any sequence of `M` non-terminating LBBD iterations has
length at most `2 ^ Fintype.card ((Σ i : I, J i) × K)`. -/
theorem steps_le_two_pow_of_nonterminating_trace {inst : MLCPInstance I L K J}
    {S : Finset (MaintenanceShift L)} {Nbar M : ℕ}
    {cuts : ℕ → Finset (BendersCut I K J)} {ρ : ℕ → MLCPSolution I L K J}
    (hMaster : ∀ κ < M, IsMasterFeasible inst (cuts κ) (ρ κ))
    (gen : ∀ (κ : ℕ) (hκ : κ < M) (s : MaintenanceShift L), s ∈ S →
      appMinTeams (shiftAPPInstance inst (ρ κ) (hMaster κ hκ).toIsMLCPFeasible s) Nbar = ⊤ →
      Finset (BendersCut I K J))
    (hStep : ∀ (κ : ℕ) (hκ : κ < M), cuts (κ + 1) =
      accumulateCuts (cuts κ) S Nbar (ρ κ) (hMaster κ hκ).toIsMLCPFeasible (gen κ hκ))
    (hViol : ∀ (κ : ℕ) (hκ : κ < M), ∃ s ∈ S,
      appMinTeams (shiftAPPInstance inst (ρ κ) (hMaster κ hκ).toIsMLCPFeasible s) Nbar = ⊤)
    (hGenNe : ∀ (κ : ℕ) (hκ : κ < M) s (hs : s ∈ S) hTop, (gen κ hκ s hs hTop).Nonempty)
    (hGenCut : ∀ (κ : ℕ) (hκ : κ < M) s (hs : s ∈ S) hTop,
      ∀ A ∈ gen κ hκ s hs hTop, ¬ satisfiesBendersCut (ρ κ) A) :
    M ≤ 2 ^ Fintype.card ((Σ i : I, J i) × K) := by
  let B : Set ((Σ i : I, J i) × K → ℝ) := {w | IsBinaryVec w}
  have hMaps : Set.MapsTo (fun κ ↦ (ρ κ).assignVec) (Finset.range M : Set ℕ) B := fun κ hκ ↦
    (ρ κ).isBinaryVec_assignVec (hMaster κ (Finset.mem_range.mp hκ)).toIsMLCPFeasible.assignBin
  have hInj : Set.InjOn (fun κ ↦ (ρ κ).assignVec) (Finset.range M : Set ℕ) := by
    intro κ₁ h₁ κ₂ h₂ hEq; rcases lt_trichotomy κ₁ κ₂ with hLt | rfl | hGt
    · exact absurd hEq (assignVec_ne_of_nonterminating_trace hMaster gen hStep hViol hGenNe
        hGenCut hLt (Finset.mem_range.mp h₂))
    · rfl
    · exact absurd hEq.symm (assignVec_ne_of_nonterminating_trace hMaster gen hStep hViol hGenNe
        hGenCut hGt (Finset.mem_range.mp h₁))
  have hCardLe := Set.ncard_le_ncard_of_injOn _ hMaps hInj (finite_isBinaryVec ((Σ i : I, J i) × K))
  rw [Set.ncard_coe_finset, Finset.card_range] at hCardLe
  exact hCardLe.trans (ncard_isBinaryVec_le ((Σ i : I, J i) × K))

/-- Executable iterative Logic-Based Benders' Decomposition master loop (`alg:CMSLCP`) starting at
iteration `κ` with cut pool `cuts`, budget `fuel`, elapsed-time oracle `elapsed`, and `timeLimit`.
-/
noncomputable def mslcpIter (inst : MLCPInstance I L K J)
    (S : Finset (MaintenanceShift L)) (Nbar : ℕ)
    (gen : ∀ (ρ : MLCPSolution I L K J) (hfeas : IsMLCPFeasible inst ρ)
      (s : MaintenanceShift L), s ∈ S →
      appMinTeams (shiftAPPInstance inst ρ hfeas s) Nbar = ⊤ → Finset (BendersCut I K J))
    (elapsed : ℕ → ℝ) (timeLimit : ℝ) : ℕ → Finset (BendersCut I K J) → ℕ → MSLCPResult I L K J
  | fuel, cuts, κ =>
    @dite (MSLCPResult I L K J) (∃ sol, IsMasterFeasible inst cuts sol) (Classical.propDecidable _)
      (fun hEx ↦
        let ρ := Classical.choose (exists_isMasterOptimal_of_exists_feasible inst cuts hEx)
        let hOpt := Classical.choose_spec (exists_isMasterOptimal_of_exists_feasible inst cuts hEx)
        let hfeas := ((isMasterOptimal_iff inst cuts ρ).mp hOpt).1.toIsMLCPFeasible
        let cuts' := accumulateCuts cuts S Nbar ρ hfeas (gen ρ hfeas)
        if cuts'.card = cuts.card then .optimal ρ
        else match fuel with
          | 0 => .suboptimalTimeout ρ
          | fuel' + 1 => @ite (MSLCPResult I L K J) (elapsed κ < timeLimit)
              (Classical.propDecidable _)
              (mslcpIter inst S Nbar gen elapsed timeLimit fuel' cuts' (κ + 1))
              (.suboptimalTimeout ρ))
      (fun _ ↦ .infeasible)

section MSLCPIterTheorems

variable {inst : MLCPInstance I L K J} {S : Finset (MaintenanceShift L)} {Nbar : ℕ}
  {gen : ∀ (ρ : MLCPSolution I L K J) (hfeas : IsMLCPFeasible inst ρ)
    (s : MaintenanceShift L), s ∈ S →
    appMinTeams (shiftAPPInstance inst ρ hfeas s) Nbar = ⊤ → Finset (BendersCut I K J)}
  {elapsed : ℕ → ℝ} {timeLimit : ℝ}

private lemma mslcpIter_sound_aux
    (hGenSound : ∀ ρ' hfeas s (hs : s ∈ S) hTop,
      ∀ A ∈ gen ρ' hfeas s hs hTop, IsSoundBendersCut inst S Nbar A)
    (fuel : ℕ) {cuts : Finset (BendersCut I K J)} (κ : ℕ)
    (hSound : ∀ A ∈ cuts, IsSoundBendersCut inst S Nbar A) :
    match mslcpIter inst S Nbar gen elapsed timeLimit fuel cuts κ with
    | .optimal ρ =>
        (∀ ρ' hfeas s (hs : s ∈ S) hTop, (gen ρ' hfeas s hs hTop).Nonempty) →
        (∀ ρ' hfeas s (hs : s ∈ S) hTop,
          ∀ A ∈ gen ρ' hfeas s hs hTop, ¬ satisfiesBendersCut ρ' A) → IsMSLCPOptimal inst S Nbar ρ
    | .suboptimalTimeout ρ => IsMLCPFeasible inst ρ ∧
        ∀ solStar, IsMSLCPFeasible inst S Nbar solStar →
          mlcpObjective inst ρ ≤ mlcpObjective inst solStar
    | .infeasible => ¬ ∃ sol, IsMSLCPFeasible inst S Nbar sol := by
  induction fuel using Nat.strongRecOn generalizing cuts κ with
  | ind n ih =>
    rw [mslcpIter]; by_cases hEx : ∃ sol, IsMasterFeasible inst cuts sol
    · rw [dite_eq_left hEx]
      let ρ := Classical.choose (exists_isMasterOptimal_of_exists_feasible inst cuts hEx)
      let hOpt := Classical.choose_spec (exists_isMasterOptimal_of_exists_feasible inst cuts hEx)
      let hfeas := ((isMasterOptimal_iff inst cuts ρ).mp hOpt).1.toIsMLCPFeasible
      let cuts' := accumulateCuts cuts S Nbar ρ hfeas (gen ρ hfeas)
      cases n with
      | zero =>
        change match if cuts'.card = cuts.card then MSLCPResult.optimal ρ
            else MSLCPResult.suboptimalTimeout ρ with
          | .optimal r => _ | .suboptimalTimeout r => _ | .infeasible => _
        by_cases hCard : cuts'.card = cuts.card
        · rw [ite_eq_left hCard]; exact fun hGenNe hGenCut ↦
            isMSLCPOptimal_of_card_accumulateCuts_eq hOpt hSound (hGenNe ρ hfeas)
              (hGenCut ρ hfeas) hCard
        · rw [ite_eq_right hCard]; exact ⟨hfeas, fun _ hS ↦ hOpt.le_mslcpObjective hSound hS⟩
      | succ fuel' =>
        change match if cuts'.card = cuts.card then MSLCPResult.optimal ρ
            else @ite _ (elapsed κ < timeLimit) (Classical.propDecidable _)
              (mslcpIter inst S Nbar gen elapsed timeLimit fuel' cuts' (κ + 1))
              (.suboptimalTimeout ρ) with
          | .optimal r => _ | .suboptimalTimeout r => _ | .infeasible => _
        by_cases hCard : cuts'.card = cuts.card
        · rw [ite_eq_left hCard]; exact fun hGenNe hGenCut ↦
            isMSLCPOptimal_of_card_accumulateCuts_eq hOpt hSound (hGenNe ρ hfeas)
              (hGenCut ρ hfeas) hCard
        · rw [ite_eq_right hCard]; by_cases hTime : elapsed κ < timeLimit
          · rw [ite_eq_left hTime]; exact ih fuel' (Nat.lt_succ_self _) (κ + 1)
              (isSoundBendersCut_of_mem_accumulateCuts hSound (hGenSound ρ hfeas))
          · rw [ite_eq_right hTime]; exact ⟨hfeas, fun _ hS ↦ hOpt.le_mslcpObjective hSound hS⟩
    · rw [dite_eq_right hEx]; rintro ⟨sol, hSol⟩; exact hEx ⟨sol, hSol.toIsMasterFeasible hSound⟩

/-- Soundness of `.optimal ρ` returned by `mslcpIter`: certifies `IsMSLCPOptimal inst S Nbar ρ`. -/
theorem isMSLCPOptimal_of_mslcpIter_eq_optimal {fuel κ : ℕ}
    {cuts : Finset (BendersCut I K J)} {ρ : MLCPSolution I L K J}
    (hSound : ∀ A ∈ cuts, IsSoundBendersCut inst S Nbar A)
    (hGenNe : ∀ ρ' hfeas s (hs : s ∈ S) hTop, (gen ρ' hfeas s hs hTop).Nonempty)
    (hGenSound : ∀ ρ' hfeas s (hs : s ∈ S) hTop,
      ∀ A ∈ gen ρ' hfeas s hs hTop, IsSoundBendersCut inst S Nbar A)
    (hGenCut : ∀ ρ' hfeas s (hs : s ∈ S) hTop,
      ∀ A ∈ gen ρ' hfeas s hs hTop, ¬ satisfiesBendersCut ρ' A)
    (hRes : mslcpIter inst S Nbar gen elapsed timeLimit fuel cuts κ = .optimal ρ) :
    IsMSLCPOptimal inst S Nbar ρ := by
  have hAux := mslcpIter_sound_aux (elapsed := elapsed) (timeLimit := timeLimit)
    hGenSound fuel κ hSound
  rw [hRes] at hAux; exact hAux hGenNe hGenCut

/-- Soundness of `.suboptimalTimeout ρ`: `ρ` is MLCP-feasible and lower-bounds `mlcpObjective`. -/
theorem lower_bound_of_mslcpIter_eq_suboptimalTimeout {fuel κ : ℕ}
    {cuts : Finset (BendersCut I K J)} {ρ : MLCPSolution I L K J}
    (hSound : ∀ A ∈ cuts, IsSoundBendersCut inst S Nbar A)
    (hGenSound : ∀ ρ' hfeas s (hs : s ∈ S) hTop,
      ∀ A ∈ gen ρ' hfeas s hs hTop, IsSoundBendersCut inst S Nbar A)
    (hRes : mslcpIter inst S Nbar gen elapsed timeLimit fuel cuts κ = .suboptimalTimeout ρ) :
    IsMLCPFeasible inst ρ ∧ ∀ solStar, IsMSLCPFeasible inst S Nbar solStar →
      mlcpObjective inst ρ ≤ mlcpObjective inst solStar := by
  have hAux := mslcpIter_sound_aux (elapsed := elapsed) (timeLimit := timeLimit)
    hGenSound fuel κ hSound
  rwa [hRes] at hAux

/-- Soundness of `.infeasible` returned by `mslcpIter`: no MSLCP-feasible solution exists. -/
theorem not_exists_isMSLCPFeasible_of_mslcpIter_eq_infeasible {fuel κ : ℕ}
    {cuts : Finset (BendersCut I K J)} (hSound : ∀ A ∈ cuts, IsSoundBendersCut inst S Nbar A)
    (hGenSound : ∀ ρ' hfeas s (hs : s ∈ S) hTop,
      ∀ A ∈ gen ρ' hfeas s hs hTop, IsSoundBendersCut inst S Nbar A)
    (hRes : mslcpIter inst S Nbar gen elapsed timeLimit fuel cuts κ = .infeasible) :
    ¬ ∃ sol, IsMSLCPFeasible inst S Nbar sol := by
  have hAux := mslcpIter_sound_aux (elapsed := elapsed) (timeLimit := timeLimit)
    hGenSound fuel κ hSound
  rwa [hRes] at hAux

/-- Complete decision property of `mslcpIter` under unlimited time (`∀ t, elapsed t < timeLimit`)
and `fuel ≥ 2 ^ Fintype.card ((Σ i : I, J i) × K)`: `mslcpIter` never times out and decides MSLCP
completely. -/
theorem mslcpIter_complete_of_unlimited_time {fuel κ : ℕ} {cuts : Finset (BendersCut I K J)}
    (hTime : ∀ t, elapsed t < timeLimit) (hFuel : 2 ^ Fintype.card ((Σ i : I, J i) × K) ≤ fuel)
    (hSound : ∀ A ∈ cuts, IsSoundBendersCut inst S Nbar A)
    (hGenNe : ∀ ρ' hfeas s (hs : s ∈ S) hTop, (gen ρ' hfeas s hs hTop).Nonempty)
    (hGenSound : ∀ ρ' hfeas s (hs : s ∈ S) hTop,
      ∀ A ∈ gen ρ' hfeas s hs hTop, IsSoundBendersCut inst S Nbar A)
    (hGenCut : ∀ ρ' hfeas s (hs : s ∈ S) hTop,
      ∀ A ∈ gen ρ' hfeas s hs hTop, ¬ satisfiesBendersCut ρ' A) :
    (∃ ρ, mslcpIter inst S Nbar gen elapsed timeLimit fuel cuts κ = .optimal ρ ∧
        IsMSLCPOptimal inst S Nbar ρ) ∨
      (mslcpIter inst S Nbar gen elapsed timeLimit fuel cuts κ = .infeasible ∧
        ¬ ∃ sol, IsMSLCPFeasible inst S Nbar sol) := by
  let cand : Finset (BendersCut I K J) → Set ((Σ i : I, J i) × K → ℝ) := fun C ↦
    {w | IsBinaryVec w ∧ ∀ A ∈ C, 1 ≤ ∑ a ∈ A, ∑ k ∈ a.acts, (1 - w (⟨a.unit, a.mo⟩, k))}
  have hCandFin : ∀ C, (cand C).Finite := fun C ↦
    (finite_isBinaryVec ((Σ i : I, J i) × K)).subset fun _ hw ↦ hw.1
  have hMemCand : ∀ {C : Finset (BendersCut I K J)} {sol : MLCPSolution I L K J},
      (∀ i j k, IsBinary (sol.assign i j k)) →
      (sol.assignVec ∈ cand C ↔ ∀ A ∈ C, satisfiesBendersCut sol A) := fun hBin ↦ by
    simp only [cand, Set.mem_ofPred_eq, MLCPSolution.isBinaryVec_assignVec hBin, true_and,
      satisfiesBendersCut_iff, bendersCutSlack_def, MLCPSolution.assignVec_apply]
  have hNoTimeout : ∀ (F t : ℕ) (C : Finset (BendersCut I K J)), (cand C).ncard ≤ F →
      ∀ ρ_out, mslcpIter inst S Nbar gen elapsed timeLimit F C t ≠ .suboptimalTimeout ρ_out := by
    intro F; induction F with
    | zero =>
      intro t C hLe ρ_out
      have hEmp := (Set.ncard_eq_zero (hCandFin C)).mp (Nat.eq_zero_of_le_zero hLe)
      have hNoFeas : ¬ ∃ sol, IsMasterFeasible inst C sol := fun ⟨sol, hSol⟩ ↦ by
        have hMem := (hMemCand hSol.toIsMLCPFeasible.assignBin).mpr fun _ hA ↦ hSol.satisfiesCut hA
        rw [hEmp] at hMem; exact hMem
      rw [mslcpIter, dite_eq_right hNoFeas]; intro hEq; cases hEq
    | succ F' ih =>
      intro t C hLe ρ_out; rw [mslcpIter]; by_cases hEx : ∃ sol, IsMasterFeasible inst C sol
      · rw [dite_eq_left hEx]
        let ρ := Classical.choose (exists_isMasterOptimal_of_exists_feasible inst C hEx)
        let hOpt := Classical.choose_spec (exists_isMasterOptimal_of_exists_feasible inst C hEx)
        let hMaster := ((isMasterOptimal_iff inst C ρ).mp hOpt).1
        let hfeas := hMaster.toIsMLCPFeasible
        let C' := accumulateCuts C S Nbar ρ hfeas (gen ρ hfeas)
        change (if C'.card = C.card then MSLCPResult.optimal ρ
          else @ite _ (elapsed t < timeLimit) (Classical.propDecidable _)
            (mslcpIter inst S Nbar gen elapsed timeLimit F' C' (t + 1))
            (.suboptimalTimeout ρ)) ≠ .suboptimalTimeout ρ_out
        by_cases hCard : C'.card = C.card
        · rw [ite_eq_left hCard]; intro hEq; cases hEq
        · rw [ite_eq_right hCard, ite_eq_left (hTime t)]
          have hViol : ∃ s ∈ S, appMinTeams (shiftAPPInstance inst ρ hfeas s) Nbar = ⊤ := by
            by_contra hNoViol; push Not at hNoViol
            exact hCard ((card_accumulateCuts_eq_iff hMaster (hGenNe ρ hfeas)
              (hGenCut ρ hfeas)).mpr fun s hs ↦ WithTop.lt_top_iff_ne_top.mpr (hNoViol s hs))
          have hNotMaster' := (card_lt_accumulateCuts_and_not_isMasterFeasible hMaster
            (hGenNe ρ hfeas) (hGenCut ρ hfeas) hViol).2
          have hSub : cand C' ⊆ cand C := fun w hw ↦
            ⟨hw.1, fun A hA ↦ hw.2 A (subset_accumulateCuts _ _ _ _ _ _ hA)⟩
          have hIn := (hMemCand hfeas.assignBin).mpr fun _ hA ↦ hMaster.satisfiesCut hA
          have hNotIn : ρ.assignVec ∉ cand C' := fun hMem ↦
            hNotMaster' ((isMasterFeasible_iff inst C' ρ).mpr
              ⟨hfeas, (hMemCand hfeas.assignBin).mp hMem⟩)
          have hNcardLt := Set.ncard_lt_ncard (Set.ssubset_iff_subset_ne.mpr
            ⟨hSub, fun hEq ↦ hNotIn (hEq ▸ hIn)⟩) (hCandFin C)
          exact ih (t + 1) C' (by omega) ρ_out
      · rw [dite_eq_right hEx]; intro hEq; cases hEq
  have hInitLe : (cand cuts).ncard ≤ fuel :=
    ((Set.ncard_le_ncard (show cand cuts ⊆ {w | IsBinaryVec w} from fun _ hw ↦ hw.1)
      (finite_isBinaryVec ((Σ i : I, J i) × K))).trans
      (ncard_isBinaryVec_le ((Σ i : I, J i) × K))).trans hFuel
  cases hRes : mslcpIter inst S Nbar gen elapsed timeLimit fuel cuts κ with
  | optimal ρ => exact Or.inl ⟨ρ, rfl,
      isMSLCPOptimal_of_mslcpIter_eq_optimal hSound hGenNe hGenSound hGenCut hRes⟩
  | suboptimalTimeout ρ => exact absurd hRes (hNoTimeout fuel κ cuts hInitLe ρ)
  | infeasible => exact Or.inr ⟨rfl,
      not_exists_isMSLCPFeasible_of_mslcpIter_eq_infeasible hSound hGenSound hRes⟩

/-- Under daytime-only monitored shifts (`∀ s ∈ S, s.window = .daytime`), any all-nighttime
MLCP-feasible schedule guarantees that `mslcpIter` with unlimited time and sufficient fuel converges
to a globally optimal MSLCP schedule `ρ` with zero violated shifts. -/
theorem mslcpIter_optimal_of_exists_all_nighttime {fuel κ : ℕ} {cuts : Finset (BendersCut I K J)}
    (hDayShifts : ∀ s ∈ S, s.window = .daytime)
    (hNightSol : ∃ sol, IsMLCPFeasible inst sol ∧
      ∀ i j k, sol.assign i j k = 1 → ¬ inst.isDaytimeMO i j)
    (hTime : ∀ t, elapsed t < timeLimit) (hFuel : 2 ^ Fintype.card ((Σ i : I, J i) × K) ≤ fuel)
    (hSound : ∀ A ∈ cuts, IsSoundBendersCut inst S Nbar A)
    (hGenNe : ∀ ρ' hfeas s (hs : s ∈ S) hTop, (gen ρ' hfeas s hs hTop).Nonempty)
    (hGenSound : ∀ ρ' hfeas s (hs : s ∈ S) hTop,
      ∀ A ∈ gen ρ' hfeas s hs hTop, IsSoundBendersCut inst S Nbar A)
    (hGenCut : ∀ ρ' hfeas s (hs : s ∈ S) hTop,
      ∀ A ∈ gen ρ' hfeas s hs hTop, ¬ satisfiesBendersCut ρ' A) :
    ∃ (ρ : MLCPSolution I L K J) (hfeas : IsMLCPFeasible inst ρ),
      mslcpIter inst S Nbar gen elapsed timeLimit fuel cuts κ = .optimal ρ ∧
      IsMSLCPOptimal inst S Nbar ρ ∧ violatedShifts inst ρ hfeas S Nbar = ∅ := by
  rcases hNightSol with ⟨sol₀, hfeas₀, hNight₀⟩
  have hExFeas : ∃ sol, IsMSLCPFeasible inst S Nbar sol :=
    ⟨sol₀, (isMSLCPFeasible_of_all_nighttime_on_daytimeShifts hfeas₀ hDayShifts hNight₀ Nbar).2.2⟩
  rcases mslcpIter_complete_of_unlimited_time hTime hFuel hSound hGenNe hGenSound hGenCut with
    ⟨ρ, hEq, hOpt⟩ | ⟨_, hNo⟩
  · have hMSLCP := ((isMSLCPOptimal_iff inst S Nbar ρ).mp hOpt).1
    exact ⟨ρ, hMSLCP.toIsMLCPFeasible, hEq, hOpt,
      (violatedShifts_eq_empty_iff inst ρ hMSLCP.toIsMLCPFeasible S Nbar).mpr hMSLCP⟩
  · exact absurd hExFeas hNo

end MSLCPIterTheorems
end LBBDAlgorithm

/-! ### 4. End-to-end two-iteration MSLCP illustrative schedule witness -/

section IllustrativeTwoIterationWitness

/-- Two-unit, single-location, single-type, two-MO-per-unit `MLCPInstance` illustrating two-step
daytime capacity resolution: MO `0` `[8, 10]` (daytime), MO `1` `[20, 22]` (nighttime), duration
`3 / 2` h (`90` min), interval `24` h, horizon `24` h, and `eps = 1 / 1000`. -/
noncomputable def illustrativeMLCPInst :
    MLCPInstance (Fin 2) (Fin 1) (Fin 1) (fun _ ↦ Fin 2) where
  horizon := 24; loc _ _ := 0
  startTime _ j := if j = 0 then 8 else 20; endTime _ j := if j = 0 then 10 else 22
  δD := MLCPInstance.defaultDayStart; δN := MLCPInstance.defaultNightStart
  dur _ := 3 / 2; maxInterval _ := 24; initElapsed _ _ := 0; maxDayLocs := 1; eps := 1 / 1000
  hHorizonPos := by norm_num
  hWindow _ j := by fin_cases j <;> norm_num
  hShift := MLCPInstance.defaultShift_valid
  hDurPos _ := by norm_num
  hMaxIntPos _ := by norm_num
  hEpsPos := by norm_num

/-- Monitored daytime shift `⟨0, .daytime, 0⟩` (`[7, 19)` on day `0`) for `illustrativeMLCPInst`. -/
def illustrativeShift : MaintenanceShift (Fin 1) := ⟨0, .daytime, 0⟩
lemma illustrativeShift_def : illustrativeShift = ⟨0, .daytime, 0⟩ := by rfl

/-- Iteration-1 uncapacitated MLCP master optimum: both units assigned to daytime MO `0`. -/
def illustrativeIter1Sol : MLCPSolution (Fin 2) (Fin 1) (Fin 1) (fun _ ↦ Fin 2) where
  openDay _ := 1; openNight _ := 1; assign _ j _ := if j = 0 then 1 else 0

/-- Iteration-2 capacity-resolved MSLCP global optimum: unit `0` on daytime MO `0`, unit `1` shifted
to nighttime MO `1`. -/
def illustrativeIter2Sol : MLCPSolution (Fin 2) (Fin 1) (Fin 1) (fun _ ↦ Fin 2) where
  openDay _ := 1; openNight _ := 1
  assign i j _ := if (i = 0 ∧ j = 0) ∨ (i = 1 ∧ j = 1) then 1 else 0

private lemma illustrative_mo0_daytime (i : Fin 2) :
    illustrativeMLCPInst.isDaytimeMO i 0 ∧ illustrativeMLCPInst.dayIndicator i 0 = 1 ∧
      illustrativeMLCPInst.moShift i 0 = illustrativeShift := by
  have hday : illustrativeMLCPInst.isDaytimeMO i 0 := by
    rw [MLCPInstance.isDaytimeMO_iff]; change (7 : ℝ) ≤ mod24 10 ∧ mod24 10 < 19
    rw [mod24_eq_of_mem_Ico ⟨by norm_num, by norm_num⟩]; norm_num
  refine ⟨hday, (illustrativeMLCPInst.dayIndicator_eq_one_iff i 0).mpr hday, ?_⟩
  rw [illustrativeShift_def]; refine MaintenanceShift.ext (illustrativeMLCPInst.moShift_loc i 0)
    ((illustrativeMLCPInst.moShift_window_eq_daytime_iff i 0).mpr hday) ?_
  rw [MLCPInstance.moShift_refDay, illustrativeMLCPInst.moRefDay_of_daytime hday]
  exact Int.floor_eq_iff.mpr ⟨by norm_num [illustrativeMLCPInst],
    by norm_num [illustrativeMLCPInst]⟩

private lemma illustrative_mo1_nighttime (i : Fin 2) :
    ¬ illustrativeMLCPInst.isDaytimeMO i 1 ∧ illustrativeMLCPInst.dayIndicator i 1 = 0 ∧
      illustrativeMLCPInst.moShift i 1 = ⟨0, .nighttime, 0⟩ := by
  have hmod22 : mod24 (22 : ℝ) = 22 := mod24_eq_of_mem_Ico ⟨by norm_num, by norm_num⟩
  have hnight : ¬ illustrativeMLCPInst.isDaytimeMO i 1 := by
    rw [MLCPInstance.isDaytimeMO_iff]; change ¬ ((7 : ℝ) ≤ mod24 22 ∧ mod24 22 < 19)
    rw [hmod22]; norm_num
  refine ⟨hnight, (illustrativeMLCPInst.dayIndicator_eq_zero_iff i 1).mpr hnight,
    MaintenanceShift.ext (illustrativeMLCPInst.moShift_loc i 1)
      ((illustrativeMLCPInst.moShift_window_eq_nighttime_iff i 1).mpr hnight) ?_⟩
  rw [MLCPInstance.moShift_refDay, illustrativeMLCPInst.moRefDay_of_nighttime_ge hnight
    (by change (19 : ℝ) ≤ mod24 22; rw [hmod22]; norm_num)]
  exact Int.floor_eq_iff.mpr ⟨by norm_num [illustrativeMLCPInst],
    by norm_num [illustrativeMLCPInst]⟩

private lemma illustrative_mk_feasible (pick : Fin 2 → Fin 2) :
    let sol : MLCPSolution (Fin 2) (Fin 1) (Fin 1) (fun _ ↦ Fin 2) :=
      { openDay := fun _ ↦ 1, openNight := fun _ ↦ 1,
        assign := fun i j _ ↦ if j = pick i then 1 else 0 }
    IsMLCPFeasible illustrativeMLCPInst sol := by
  intro sol
  refine ⟨fun _ ↦ Optimization.isBinary_one, fun _ ↦ Optimization.isBinary_one,
    fun _ _ _ ↦ by
      dsimp only [sol]; split_ifs; exacts [Optimization.isBinary_one, Optimization.isBinary_zero],
    by simp [sol, illustrativeMLCPInst],
    fun i j ↦ by
      rw [Fin.sum_univ_one]; dsimp only [sol, illustrativeMLCPInst]
      fin_cases j <;> split_ifs <;> norm_num,
    fun i j _ ↦ by
      dsimp only [sol]; split_ifs; · linarith
      · linarith [illustrativeMLCPInst.dayIndicator_nonneg i j,
          illustrativeMLCPInst.one_sub_dayIndicator_nonneg i j],
    fun i k ↦ by
      obtain rfl : k = 0 := Subsingleton.elim k 0
      have hmem : pick i ∈ illustrativeMLCPInst.initialWindow i 0 := by
        rw [MLCPInstance.mem_initialWindow_iff]; cases h : pick i using Fin.cases with
        | zero => norm_num [illustrativeMLCPInst]
        | succ m => obtain rfl : m = 0 := Subsingleton.elim m 0; norm_num [illustrativeMLCPInst]
      simpa [sol] using Finset.single_le_sum (f := fun p ↦ sol.assign i p 0)
        (fun p _ ↦ by dsimp only [sol]; split_ifs <;> norm_num) hmem,
    fun _ j _ hhor ↦ by fin_cases j <;> simp [illustrativeMLCPInst] at hhor <;> linarith⟩

private lemma illustrative_objective_formula
    (sol : MLCPSolution (Fin 2) (Fin 1) (Fin 1) (fun _ ↦ Fin 2)) :
    mlcpObjective illustrativeMLCPInst sol = (1 / 1000) * (sol.assign 0 0 0 + sol.assign 1 0 0) +
      (1001 / 1000) * (sol.assign 0 1 0 + sol.assign 1 1 0) := by
  rw [mlcpObjective_eq_weighted_sum, Fin.sum_univ_two]
  simp only [Fin.sum_univ_two, Fin.sum_univ_one, (illustrative_mo0_daytime 0).2.1,
    (illustrative_mo0_daytime 1).2.1, (illustrative_mo1_nighttime 0).2.1,
    (illustrative_mo1_nighttime 1).2.1]
  change sol.assign 0 0 0 * (1 - 1 + 1 / 1000) + sol.assign 0 1 0 * (1 - 0 + 1 / 1000) +
    (sol.assign 1 0 0 * (1 - 1 + 1 / 1000) + sol.assign 1 1 0 * (1 - 0 + 1 / 1000)) = _; ring

private lemma illustrative_unit_cost_ge
    {sol : MLCPSolution (Fin 2) (Fin 1) (Fin 1) (fun _ ↦ Fin 2)}
    (hfeas : IsMLCPFeasible illustrativeMLCPInst sol) (i : Fin 2) :
    (1 / 1000 : ℝ) ≤ (1 / 1000) * sol.assign i 0 0 + (1001 / 1000) * sol.assign i 1 0 ∧
      (sol.assign i 0 0 = 0 →
        (1001 / 1000 : ℝ) ≤ (1 / 1000) * sol.assign i 0 0 + (1001 / 1000) * sol.assign i 1 0) := by
  have hsum : 1 ≤ sol.assign i 0 0 + sol.assign i 1 0 := by
    have hle := (hfeas.initCoverage i 0).trans (Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.subset_univ _) fun p _ _ ↦ (hfeas.assignBin i p 0).nonneg)
    rwa [Fin.sum_univ_two] at hle
  rcases hfeas.assignBin i 0 0 with _ | _ <;> rcases hfeas.assignBin i 1 0 with _ | _ <;>
    exact ⟨by linarith, fun _ ↦ by linarith⟩

private lemma illustrative_shiftMaintJobs_pick (pick : Fin 2 → Fin 2) :
    let sol : MLCPSolution (Fin 2) (Fin 1) (Fin 1) (fun _ ↦ Fin 2) :=
      { openDay := fun _ ↦ 1, openNight := fun _ ↦ 1,
        assign := fun i j _ ↦ if j = pick i then 1 else 0 }
    ∀ a : MaintJob (Fin 2) (Fin 1) (fun _ ↦ Fin 2),
      a ∈ shiftMaintJobs illustrativeMLCPInst sol illustrativeShift ↔
        pick a.unit = 0 ∧ a.mo = 0 ∧ a.acts = {0} := by
  intro sol ⟨i, j, acts⟩; rw [mem_shiftMaintJobs_iff]; dsimp only
  cases j using Fin.cases with
  | zero =>
    rw [(illustrative_mo0_daytime i).2.2]; by_cases hp : pick i = 0
    · have hacts : sol.assignedActs i 0 = {0} := by
        ext k; obtain rfl : k = 0 := Subsingleton.elim k 0; simp [sol, hp]
      rw [hacts]; simp +contextual [hp]
    · have hacts : sol.assignedActs i 0 = ∅ := by
        ext k; obtain rfl : k = 0 := Subsingleton.elim k 0; simp [sol, Ne.symm hp]
      rw [hacts]; simp [hp]
  | succ m =>
    obtain rfl : m = 0 := Subsingleton.elim m 0
    change (acts = sol.assignedActs i 1 ∧ acts.Nonempty ∧
      illustrativeMLCPInst.moShift i 1 = illustrativeShift) ↔ _
    rw [(illustrative_mo1_nighttime i).2.2]
    have hne : (⟨0, .nighttime, 0⟩ : MaintenanceShift (Fin 1)) ≠ illustrativeShift := by
      rw [illustrativeShift_def]; decide
    simp [hne]

private lemma illustrative_release_and_dur
    {sol : MLCPSolution (Fin 2) (Fin 1) (Fin 1) (fun _ ↦ Fin 2)}
    (hfeas : IsMLCPFeasible illustrativeMLCPInst sol)
    {s : MaintenanceShift (Fin 1)} (hs : s ∈ ({illustrativeShift} : Finset _))
    (q : shiftMaintJobs illustrativeMLCPInst sol s) :
    0 ≤ (shiftAPPInstance illustrativeMLCPInst sol hfeas s).release q ∧
      60 * (shiftAPPInstance illustrativeMLCPInst sol hfeas s).duration q = ((90 : ℕ) : ℝ) := by
  obtain rfl := Finset.mem_singleton.mp hs
  obtain ⟨_, hne, hmoS⟩ :=
    (mem_shiftMaintJobs_iff illustrativeMLCPInst sol illustrativeShift q.1).mp q.2
  have hmo0 : q.1.mo = 0 := by
    cases h : q.1.mo using Fin.cases with
    | zero => rfl
    | succ m =>
      obtain rfl : m = 0 := Subsingleton.elim m 0; have h1 : Fin.succ (0 : Fin 1) = 1 := rfl
      rw [h, h1, (illustrative_mo1_nighttime q.1.unit).2.2, illustrativeShift_def] at hmoS
      exact absurd hmoS (by decide)
  have hacts0 : q.1.acts = {0} := by
    rcases hne with ⟨k, hk⟩; obtain rfl : k = 0 := Subsingleton.elim k 0
    ext x; obtain rfl : x = 0 := Subsingleton.elim x 0; simpa using hk
  refine ⟨by
    simp only [shiftAPPInstance_def, MLCPInstance.jobSetAPPInstance_release]
    rw [hmo0, illustrativeMLCPInst.moJobRelease_of_daytime (illustrative_mo0_daytime q.1.unit).1]
    norm_num [illustrativeMLCPInst], by
    simp only [shiftAPPInstance_def, MLCPInstance.jobSetAPPInstance_duration,
      MLCPInstance.jobDuration_def, hacts0]; norm_num [illustrativeMLCPInst]⟩

private lemma illustrative_not_subset_singleton_of_sound (u : Fin 2)
    {A : BendersCut (Fin 2) (Fin 1) (fun _ ↦ Fin 2)}
    (hSound : IsSoundBendersCut illustrativeMLCPInst {illustrativeShift} 1 A) :
    ¬ A ⊆ {⟨u, 0, {0}⟩} := by
  let pick : Fin 2 → Fin 2 := fun i ↦ if i = u then 0 else 1
  let sol : MLCPSolution (Fin 2) (Fin 1) (Fin 1) (fun _ ↦ Fin 2) :=
    { openDay := fun _ ↦ 1, openNight := fun _ ↦ 1,
      assign := fun i j _ ↦ if j = pick i then 1 else 0 }
  have hfeas := illustrative_mk_feasible pick
  have hJobs : shiftMaintJobs illustrativeMLCPInst sol illustrativeShift = {⟨u, 0, {0}⟩} := by
    ext ⟨i, j, acts⟩; rw [illustrative_shiftMaintJobs_pick pick]
    fin_cases u <;> fin_cases i <;> fin_cases j <;> simp [pick]
  have hAPP : ∀ s ∈ ({illustrativeShift} : Finset _),
      APPFeasible (shiftAPPInstance illustrativeMLCPInst sol hfeas s) 1 := by
    intro s hs; rw [Finset.mem_singleton.mp hs]
    have hc : Fintype.card (shiftMaintJobs illustrativeMLCPInst sol illustrativeShift) ≤ 1 := by
      rw [Fintype.card_coe, hJobs, Finset.card_singleton]
    exact (appFeasible_card _).mono_teams hc
  exact fun hSub ↦ not_satisfiesBendersCut_of_subset_shiftMaintJobs (inst := illustrativeMLCPInst)
    (sol := sol) (s := illustrativeShift) (hJobs.symm ▸ hSub)
    ((isSoundBendersCut_iff _ _ _ A).mp hSound sol hfeas hAPP)

private lemma illustrative_unique_cut_family
    {C : Finset (BendersCut (Fin 2) (Fin 1) (fun _ ↦ Fin 2))} (hNe : C.Nonempty)
    (hSpec : ∀ A ∈ C, A ⊆ {⟨0, 0, {0}⟩, ⟨1, 0, {0}⟩} ∧
      IsSoundBendersCut illustrativeMLCPInst {illustrativeShift} 1 A) :
    C = {{⟨0, 0, {0}⟩, ⟨1, 0, {0}⟩}} := by
  have hAllEq : ∀ A ∈ C, A = {⟨0, 0, {0}⟩, ⟨1, 0, {0}⟩} := by
    intro A hA; obtain ⟨hSub, hSound⟩ := hSpec A hA
    have ha₁ : (⟨1, 0, {0}⟩ : MaintJob (Fin 2) (Fin 1) (fun _ ↦ Fin 2)) ∈ A := by
      by_contra hNot; refine illustrative_not_subset_singleton_of_sound 0 hSound fun x hx ↦ ?_
      rcases Finset.mem_insert.mp (hSub hx) with rfl | hx₁
      · exact Finset.mem_singleton_self _
      · obtain rfl := Finset.mem_singleton.mp hx₁; exact absurd hx hNot
    have ha₀ : (⟨0, 0, {0}⟩ : MaintJob (Fin 2) (Fin 1) (fun _ ↦ Fin 2)) ∈ A := by
      by_contra hNot; refine illustrative_not_subset_singleton_of_sound 1 hSound fun x hx ↦ ?_
      rcases Finset.mem_insert.mp (hSub hx) with rfl | hx₁
      · exact absurd hx hNot
      · exact hx₁
    refine Finset.Subset.antisymm hSub fun x hx ↦ ?_
    rcases Finset.mem_insert.mp hx with rfl | hx₁
    · exact ha₀
    · obtain rfl := Finset.mem_singleton.mp hx₁; exact ha₁
  rcases hNe with ⟨A₀, hA₀⟩
  ext A; rw [Finset.mem_singleton]; exact ⟨hAllEq A, fun hEq ↦ hEq ▸ (hAllEq A₀ hA₀ ▸ hA₀)⟩

/-- Complete two-iteration MSLCP convergence theorem on `illustrativeMLCPInst` (`Nbar = 1`,
`S = {illustrativeShift}`): iteration 1 (`cuts₀ = ∅`) finds master optimum `illustrativeIter1Sol`
(`mlcpObjective = 2 / 1000`), detects 1-team capacity violation (`appMinTeams = ⊤`, `¬ RAPPFeasible`
at `c = 60`), and generates `cuts₁ = {{⟨0, 0, {0}⟩, ⟨1, 0, {0}⟩}}` under `minCutAccumulateCuts`,
`naiveAccumulateCuts`, and `binarySearchAccumulateCuts`; iteration 2 (`cuts₁`) finds master optimum
`illustrativeIter2Sol` (`mlcpObjective = 1002 / 1000`), adds zero new cuts, and certifies
`IsMSLCPOptimal`. -/
theorem illustrativeMSLCP_two_iter_convergence :
    let S : Finset (MaintenanceShift (Fin 1)) := {illustrativeShift}
    let hc60 : (0 : ℝ) < 60 := by norm_num
    let cuts₁ : Finset (BendersCut (Fin 2) (Fin 1) (fun _ ↦ Fin 2)) := {{⟨0, 0, {0}⟩, ⟨1, 0, {0}⟩}}
    ∃ (hfeas₁ : IsMLCPFeasible illustrativeMLCPInst illustrativeIter1Sol)
      (hfeas₂ : IsMLCPFeasible illustrativeMLCPInst illustrativeIter2Sol)
      (hRel₁ : ∀ s ∈ S, ∀ q : shiftMaintJobs illustrativeMLCPInst illustrativeIter1Sol s,
        0 ≤ (shiftAPPInstance illustrativeMLCPInst illustrativeIter1Sol hfeas₁ s).release q)
      (hDur₁ : ∀ (s : MaintenanceShift (Fin 1)) (_ : s ∈ S)
        (q : shiftMaintJobs illustrativeMLCPInst illustrativeIter1Sol s),
        60 * (shiftAPPInstance illustrativeMLCPInst illustrativeIter1Sol hfeas₁ s).duration q =
          ((90 : ℕ) : ℝ))
      (hRel₂ : ∀ s ∈ S, ∀ q : shiftMaintJobs illustrativeMLCPInst illustrativeIter2Sol s,
        0 ≤ (shiftAPPInstance illustrativeMLCPInst illustrativeIter2Sol hfeas₂ s).release q)
      (hDur₂ : ∀ (s : MaintenanceShift (Fin 1)) (_ : s ∈ S)
        (q : shiftMaintJobs illustrativeMLCPInst illustrativeIter2Sol s),
        60 * (shiftAPPInstance illustrativeMLCPInst illustrativeIter2Sol hfeas₂ s).duration q =
          ((90 : ℕ) : ℝ)),
      IsMasterOptimal illustrativeMLCPInst ∅ illustrativeIter1Sol ∧
      mlcpObjective illustrativeMLCPInst illustrativeIter1Sol = 2 / 1000 ∧
      ¬ RAPPFeasible (shiftScaledRAPPInstance illustrativeMLCPInst illustrativeIter1Sol hfeas₁
        illustrativeShift 60 hc60 (fun _ ↦ 90)
        (hRel₁ illustrativeShift (Finset.mem_singleton_self _))
        (hDur₁ illustrativeShift (Finset.mem_singleton_self _))) ∧
      appMinTeams (shiftAPPInstance illustrativeMLCPInst illustrativeIter1Sol hfeas₁
        illustrativeShift) 1 = ⊤ ∧
      minCutAccumulateCuts ∅ S illustrativeIter1Sol hfeas₁ 60 hc60 (fun _ _ _ ↦ 90) hRel₁ hDur₁ =
        cuts₁ ∧
      naiveAccumulateCuts ∅ S 1 illustrativeIter1Sol hfeas₁ = cuts₁ ∧
      binarySearchAccumulateCuts ∅ S 1 illustrativeIter1Sol hfeas₁ = cuts₁ ∧
      (∅ : Finset (BendersCut (Fin 2) (Fin 1) (fun _ ↦ Fin 2))).card < cuts₁.card ∧
      IsMasterOptimal illustrativeMLCPInst cuts₁ illustrativeIter2Sol ∧
      mlcpObjective illustrativeMLCPInst illustrativeIter2Sol = 1002 / 1000 ∧
      mlcpObjective illustrativeMLCPInst illustrativeIter1Sol <
        mlcpObjective illustrativeMLCPInst illustrativeIter2Sol ∧
      (minCutAccumulateCuts cuts₁ S illustrativeIter2Sol hfeas₂ 60 hc60 (fun _ _ _ ↦ 90) hRel₂
        hDur₂).card = cuts₁.card ∧
      IsMSLCPOptimal illustrativeMLCPInst S 1 illustrativeIter2Sol := by
  intro S hc60 cuts₁
  have hEq1 : illustrativeIter1Sol =
      { openDay := fun _ ↦ 1, openNight := fun _ ↦ 1,
        assign := fun i j _ ↦ if j = (fun _ ↦ 0) i then 1 else 0 } := rfl
  have hEq2 : illustrativeIter2Sol =
      { openDay := fun _ ↦ 1, openNight := fun _ ↦ 1,
        assign := fun i j _ ↦ if j = (![0, 1] : Fin 2 → Fin 2) i then 1 else 0 } := by
    refine MLCPSolution.ext (funext fun _ ↦ rfl) (funext fun _ ↦ rfl)
      (funext fun i ↦ funext fun j ↦ funext fun _ ↦ ?_)
    fin_cases i <;> fin_cases j <;> simp [illustrativeIter2Sol]
  have hfeas₁ := hEq1 ▸ illustrative_mk_feasible (fun _ ↦ 0)
  have hfeas₂ := hEq2 ▸ illustrative_mk_feasible ![0, 1]
  let hs₀ : illustrativeShift ∈ S := Finset.mem_singleton_self _
  let hRel₁ := fun s (hs : s ∈ S) q ↦ (illustrative_release_and_dur hfeas₁ hs q).1
  let hDur₁ := fun s (hs : s ∈ S) q ↦ (illustrative_release_and_dur hfeas₁ hs q).2
  let hRel₂ := fun s (hs : s ∈ S) q ↦ (illustrative_release_and_dur hfeas₂ hs q).1
  let hDur₂ := fun s (hs : s ∈ S) q ↦ (illustrative_release_and_dur hfeas₂ hs q).2
  refine ⟨hfeas₁, hfeas₂, hRel₁, hDur₁, hRel₂, hDur₂, ?_⟩
  let a₀ : MaintJob (Fin 2) (Fin 1) (fun _ ↦ Fin 2) := ⟨0, 0, {0}⟩
  let a₁ : MaintJob (Fin 2) (Fin 1) (fun _ ↦ Fin 2) := ⟨1, 0, {0}⟩
  have hObj₁ : mlcpObjective illustrativeMLCPInst illustrativeIter1Sol = 2 / 1000 := by
    rw [illustrative_objective_formula]; norm_num [illustrativeIter1Sol]
  have hObj₂ : mlcpObjective illustrativeMLCPInst illustrativeIter2Sol = 1002 / 1000 := by
    rw [illustrative_objective_formula]; norm_num [illustrativeIter2Sol]
  have hOpt₁ : IsMasterOptimal illustrativeMLCPInst ∅ illustrativeIter1Sol := by
    rw [isMasterOptimal_iff]; refine ⟨(isMasterFeasible_empty_iff _ _).mpr hfeas₁, fun s' hS' ↦ ?_⟩
    have hF' := (isMasterFeasible_empty_iff _ _).mp hS'; rw [hObj₁, illustrative_objective_formula]
    linarith [(illustrative_unit_cost_ge hF' 0).1, (illustrative_unit_cost_ge hF' 1).1]
  have hJobs₁ : shiftMaintJobs illustrativeMLCPInst illustrativeIter1Sol illustrativeShift =
      {a₀, a₁} := by
    rw [hEq1]; ext ⟨i, j, acts⟩; rw [illustrative_shiftMaintJobs_pick (fun _ ↦ 0)]
    fin_cases i <;> fin_cases j <;> simp [a₀, a₁]
  have hCard₁ : (shiftMaintJobs illustrativeMLCPInst illustrativeIter1Sol illustrativeShift).card =
      2 := by rw [hJobs₁, Finset.card_pair]; intro h; injection h with h0; omega
  let rapp₁ := shiftScaledRAPPInstance illustrativeMLCPInst illustrativeIter1Sol hfeas₁
    illustrativeShift 60 hc60 (fun _ ↦ 90) (hRel₁ illustrativeShift hs₀)
    (hDur₁ illustrativeShift hs₀)
  have hNotRapp₁ : ¬ RAPPFeasible rapp₁ := by
    refine (not_rappFeasible_of_card_biUnion_lt (S := Finset.univ) ?_).2
    have hInstSub : (Finset.univ :
        Finset (shiftMaintJobs illustrativeMLCPInst illustrativeIter1Sol illustrativeShift)).biUnion
          rapp₁.jobInstants ⊆ Finset.Icc 480 600 := by
      intro x hx; rcases Finset.mem_biUnion.mp hx with ⟨q, _, hxq⟩
      have hmo0 : q.1.mo = 0 := by
        have hq : q.1 ∈ ({a₀, a₁} : Finset _) := by rw [← hJobs₁]; exact q.2
        rcases Finset.mem_insert.mp hq with hE | hE; · rw [hE]
        · rw [Finset.mem_singleton.mp hE]
      simp only [rapp₁, shiftScaledRAPPInstance_def, APPInstance.toRAPPInstance_jobInstants,
        APPInstance.scalePos_release, APPInstance.scalePos_deadline, shiftAPPInstance_def,
        MLCPInstance.jobSetAPPInstance_release, MLCPInstance.jobSetAPPInstance_deadline,
        windowInstants_def] at hxq
      rw [hmo0, illustrativeMLCPInst.moJobRelease_of_daytime
        (illustrative_mo0_daytime q.1.unit).1] at hxq
      have hfl : ⌊(60 : ℝ) * 8⌋₊ = 480 := by norm_num
      have hcl : ⌈(60 : ℝ) * 10⌉₊ = 600 := by norm_num
      rwa [show illustrativeMLCPInst.startTime q.1.unit 0 = 8 from rfl,
        show illustrativeMLCPInst.endTime q.1.unit 0 = 10 from rfl, hfl, hcl] at hxq
    have hCardLe := (Finset.card_le_card hInstSub).trans (by simp : (Finset.Icc 480 600).card ≤ 121)
    have hSum : ∑ q ∈ (Finset.univ :
        Finset (shiftMaintJobs illustrativeMLCPInst illustrativeIter1Sol illustrativeShift)),
          rapp₁.intDur q = 180 := by
      simp only [rapp₁, shiftScaledRAPPInstance_def, APPInstance.toRAPPInstance_intDur]
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_coe, hCard₁]; rfl
    omega
  have hTop₁ : appMinTeams
      (shiftAPPInstance illustrativeMLCPInst illustrativeIter1Sol hfeas₁ illustrativeShift) 1 =
      ⊤ := by
    rw [← appMinTeams_scalePos
      (shiftAPPInstance illustrativeMLCPInst illustrativeIter1Sol hfeas₁ illustrativeShift)
      60 hc60 1]
    exact appMinTeams_one_eq_top_of_not_rappFeasible
      (by dsimp only [rapp₁] at hNotRapp₁; rwa [shiftScaledRAPPInstance_def] at hNotRapp₁)
  have hAccEq : ∀ (gen : ∀ s ∈ S, appMinTeams
        (shiftAPPInstance illustrativeMLCPInst illustrativeIter1Sol hfeas₁ s) 1 = ⊤ →
        Finset (BendersCut (Fin 2) (Fin 1) (fun _ ↦ Fin 2))),
      (gen illustrativeShift hs₀ hTop₁).Nonempty →
      (∀ A ∈ gen illustrativeShift hs₀ hTop₁,
        A ⊆ shiftMaintJobs illustrativeMLCPInst illustrativeIter1Sol illustrativeShift ∧
          IsSoundBendersCut illustrativeMLCPInst S 1 A) →
      accumulateCuts ∅ S 1 illustrativeIter1Sol hfeas₁ gen = cuts₁ := by
    intro gen hNe hSp; have hEqGen : accumulateCuts ∅ S 1 illustrativeIter1Sol hfeas₁ gen =
        gen illustrativeShift hs₀ hTop₁ := by
      ext A; rw [mem_accumulateCuts_iff]; simp only [Finset.notMem_empty, false_or]
      exact ⟨fun ⟨s, hs, _, hM⟩ ↦ by obtain rfl := Finset.mem_singleton.mp hs; exact hM,
        fun hM ↦ ⟨illustrativeShift, hs₀, hTop₁, hM⟩⟩
    rw [hEqGen]; exact illustrative_unique_cut_family hNe fun A hA ↦
      ⟨hJobs₁ ▸ (hSp A hA).1, (hSp A hA).2⟩
  have hMinCut₁ : minCutAccumulateCuts ∅ S illustrativeIter1Sol hfeas₁ 60 hc60
      (fun _ _ _ ↦ 90) hRel₁ hDur₁ = cuts₁ := by
    rw [minCutAccumulateCuts_def]
    refine hAccEq _ (minCutWithFallbackShiftCuts_sound hfeas₁ hc60 (intDur := fun _ ↦ 90)
      (hRel := hRel₁ illustrativeShift hs₀) (hDurEq := hDur₁ illustrativeShift hs₀) hs₀ hTop₁).1
      fun A hA ↦ ?_
    have hS := (minCutWithFallbackShiftCuts_sound hfeas₁ hc60 (intDur := fun _ ↦ 90)
      (hRel := hRel₁ illustrativeShift hs₀) (hDurEq := hDur₁ illustrativeShift hs₀) hs₀ hTop₁).2.2
      A hA
    exact ⟨hS.2.1, hS.2.2.1⟩
  have hNaive₁ : naiveAccumulateCuts ∅ S 1 illustrativeIter1Sol hfeas₁ = cuts₁ := by
    rw [naiveAccumulateCuts_def]; exact hAccEq _ (naiveShiftCuts_sound hfeas₁ hs₀ hTop₁).1
      fun A hA ↦ ⟨((naiveShiftCuts_sound hfeas₁ hs₀ hTop₁).2 A hA).2.1,
        ((naiveShiftCuts_sound hfeas₁ hs₀ hTop₁).2 A hA).2.2.1⟩
  have hBin₁ : binarySearchAccumulateCuts ∅ S 1 illustrativeIter1Sol hfeas₁ = cuts₁ := by
    rw [binarySearchAccumulateCuts_def]
    exact hAccEq _ (binarySearchShiftCuts_sound hfeas₁ hs₀ hTop₁).1 fun A hA ↦
      ⟨((binarySearchShiftCuts_sound hfeas₁ hs₀ hTop₁).2.2 A hA).2.1,
        ((binarySearchShiftCuts_sound hfeas₁ hs₀ hTop₁).2.2 A hA).2.2.1⟩
  have hSound₁ : ∀ A ∈ cuts₁, IsSoundBendersCut illustrativeMLCPInst S 1 A := by
    rw [← hNaive₁]; exact naiveAccumulateCuts_sound hfeas₁ (by simp)
  have hSat₂ : satisfiesBendersCut illustrativeIter2Sol {a₀, a₁} :=
    (satisfiesBendersCut_iff_exists_zero hfeas₂.assignBin _).mpr
      ⟨a₁, by simp, 0, by simp [a₁], by simp [illustrativeIter2Sol, a₁]⟩
  have hMaster₂ : IsMasterFeasible illustrativeMLCPInst cuts₁ illustrativeIter2Sol :=
    (isMasterFeasible_iff _ _ _).mpr
      ⟨hfeas₂, fun A hA ↦ by rw [Finset.mem_singleton.mp hA]; exact hSat₂⟩
  have hOpt₂ : IsMasterOptimal illustrativeMLCPInst cuts₁ illustrativeIter2Sol := by
    rw [isMasterOptimal_iff]; refine ⟨hMaster₂, fun sol' hSol' ↦ ?_⟩
    have hCut' := hSol'.satisfiesCut (Finset.mem_singleton_self {a₀, a₁})
    rcases (satisfiesBendersCut_iff_exists_zero hSol'.toIsMLCPFeasible.assignBin _).mp hCut' with
      ⟨a, ha, k, _, hZero⟩
    fin_cases k; rw [hObj₂, illustrative_objective_formula]
    rcases Finset.mem_insert.mp ha with rfl | ha₁
    · linarith [(illustrative_unit_cost_ge hSol'.toIsMLCPFeasible 0).2 hZero,
        (illustrative_unit_cost_ge hSol'.toIsMLCPFeasible 1).1]
    · obtain rfl := Finset.mem_singleton.mp ha₁
      linarith [(illustrative_unit_cost_ge hSol'.toIsMLCPFeasible 0).1,
        (illustrative_unit_cost_ge hSol'.toIsMLCPFeasible 1).2 hZero]
  have hJobs₂ : shiftMaintJobs illustrativeMLCPInst illustrativeIter2Sol illustrativeShift =
      {a₀} := by
    rw [hEq2]; ext ⟨i, j, acts⟩; rw [illustrative_shiftMaintJobs_pick ![0, 1]]
    fin_cases i <;> fin_cases j <;> simp [a₀]
  have hLtTop₂ : ∀ s ∈ S, appMinTeams
      (shiftAPPInstance illustrativeMLCPInst illustrativeIter2Sol hfeas₂ s) 1 < ⊤ := by
    intro s hs; obtain rfl := Finset.mem_singleton.mp hs; rw [appMinTeams_lt_top_iff]
    have hc : Fintype.card
        (shiftMaintJobs illustrativeMLCPInst illustrativeIter2Sol illustrativeShift) ≤ 1 := by
      rw [Fintype.card_coe, hJobs₂, Finset.card_singleton]
    exact (appFeasible_card _).mono_teams hc
  have hCardEq₂ : (minCutAccumulateCuts cuts₁ S illustrativeIter2Sol hfeas₂ 60 hc60
      (fun _ _ _ ↦ 90) hRel₂ hDur₂).card = cuts₁.card :=
    (card_minCutAccumulateCuts_eq_iff hfeas₂ hc60 hMaster₂).mpr hLtTop₂
  exact ⟨hOpt₁, hObj₁, hNotRapp₁, hTop₁, hMinCut₁, hNaive₁, hBin₁, by simp [cuts₁], hOpt₂, hObj₂,
    by linarith [hObj₁, hObj₂], hCardEq₂,
    isMSLCPOptimal_of_minCut_card_eq hfeas₂ hc60 hOpt₂ hSound₁ hCardEq₂⟩
end IllustrativeTwoIterationWitness

end Papers.arxiv_2103_00454

module

/- Source paper attribution (adapted work):
   Adapted from: Nagisa Sugishita, Andreas Grothey, Ken McKinnon,
   "Incremental cutting-plane method and its application",
   arXiv:2110.12533 (v1), https://arxiv.org/abs/2110.12533.
   Copyright (c) 2021 Nagisa Sugishita, Andreas Grothey, Ken McKinnon,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/,
   legalcode: https://creativecommons.org/licenses/by/4.0/legalcode),
   provided without warranties (Section 5).
   Modifications: AI-generated Lean 4 formalization adapted from the preprint;
   no endorsement by the original authors is implied.
-/

public import PaperLib.Optimization.Minimax.CompactDanskinSubdiff

import Mathlib.Tactic.FinCases

/-!
# Unit Commitment Formulation and Lagrangian Relaxation Dual

Formalization of the unit commitment (UC) mixed-integer linear programming model from Appendix A
and its Lagrangian relaxation dual referenced in Section 3 of Sugishita, Grothey, and McKinnon
(`arXiv:2110.12533v1`).

## Main declarations

All declarations live in `Papers.arxiv_2110_12533.UnitCommitment`:

- `backwardWindow`, `windowSum`, `IsMinUpWindow`, `IsMinDownWindow`, `IsStartShutExclusive`,
  `IsStartShutConsistent`, `GeneratorSpec`, `UcProblem`, `UcGenPlan`, `IsGenFeasible`,
  `IsGenFeasible.isStartShutConsistent`, `IsLoadBalanced`, `IsReserveFeasible`, `IsUcFeasible`,
  `ucGenCost`, `ucTotalCost`, `ucTotalCost_eq_sum_time`.
- `UcGenVec`, `ucGenPlanEquivProd`, `ucGenFeasibleVec`, `isClosed_ucGenFeasibleVec`,
  `isCompact_ucGenFeasibleVec`, `zeroPlan`, `zeroPlan_isGenFeasible`,
  `nonempty_ucGenFeasibleVec_of_initOn_zero`.
- `dualOrthant`, `nonempty_dualOrthant`, `isClosed_dualOrthant`, `convex_dualOrthant`,
  `ucGenLagrangianCost`, `ucNegDualComponent`, `ucDemandDualComponent`, `ucSubgradBound`,
  `convexOn_ucNegDualComponent`, `continuous_ucNegDualComponent`,
  `ucNegDualComponent_subdifferential_norm_le`, `convexOn_ucDemandDualComponent`,
  `continuous_ucDemandDualComponent`, `ucDemandDualComponent_subdifferential_norm_le`,
  `convexOn_neg_ucDemandDualComponent`, `continuous_neg_ucDemandDualComponent`,
  `neg_ucDemandDualComponent_subdifferential_norm_le`, `ucDual_weak_duality`.
- `ucSampleProblem`, `ucSampleSchedule`, `ucSampleProblem_nontrivial`,
  `ucSampleSchedule_isUcFeasible`, `ucSampleProblem_genFeasibleVec_nonempty`,
  `ucSampleProblem_feasible_nonempty`.
- `minDownErrataGen`, `minDownErrataPlan`, `minDownErrataPlan_separates_literal_tUp_from_tDn`.

## Source correspondence

`appendix.tex` (Appendix A, `\label{eq:uc_first_constraint}`–
`\label{eq:uc_last_constraint}`) and `body.tex` (Section 3,
`\label{sec_numerical_experiments}`, `arXiv:2110.12533v1`).

## Formalization notes

In `appendix.tex` (Appendix A, line 93, `arXiv:2110.12533v1`), the
minimum-downtime constraint prints $T^{\mathrm{u}}_g$ in the lower summation bound where the
parameter list defines $T^{\mathrm{u}/\mathrm{d}}_g$ as minimum uptime/downtime; `IsGenFeasible`
uses `spec.tDn` in `IsMinDownWindow`, and `minDownErrataPlan_separates_literal_tUp_from_tDn`
separates the two bounds on `minDownErrataGen` and `minDownErrataPlan`.
-/

@[expose] public section

open Filter Set Topology
open scoped BigOperators RealInnerProductSpace

namespace Papers.arxiv_2110_12533.UnitCommitment

/-! ### Minimum uptime, minimum downtime, and switching windows -/

section MinUpDown

/-- Backward time window `{i : Fin nT | i.val ≤ t.val ∧ t.val < i.val + L}` of length `L`
ending at period `t`, matching `{max(t - L + 1, 1), ..., t}` in 0-based indexing. -/
def backwardWindow (nT L : ℕ) (t : Fin nT) : Finset (Fin nT) :=
  Finset.univ.filter fun i : Fin nT ↦ i.val ≤ t.val ∧ t.val < i.val + L

/-- Sum of a time series `x : Fin nT → ℝ` over `backwardWindow nT L t`. -/
def windowSum {nT : ℕ} (L : ℕ) (x : Fin nT → ℝ) (t : Fin nT) : ℝ :=
  ∑ i ∈ backwardWindow nT L t, x i

/-- Definitional unfolding of `windowSum`. -/
theorem windowSum_def {nT : ℕ} (L : ℕ) (x : Fin nT → ℝ) (t : Fin nT) :
    windowSum L x t = ∑ i ∈ backwardWindow nT L t, x i := rfl

/-- For a window of length `1`, `windowSum 1 x t` equals `x t`. -/
@[simp, grind =]
theorem windowSum_one_len {nT : ℕ} (x : Fin nT → ℝ) (t : Fin nT) :
    windowSum 1 x t = x t := by
  have h : backwardWindow nT 1 t = {t} := by
    ext i
    simp only [backwardWindow, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_singleton, Fin.ext_iff]
    omega
  rw [windowSum_def, h, Finset.sum_singleton]

/-- Minimum-uptime window constraint: `∑_{i ∈ backwardWindow nT L t} startup i ≤ on t`. -/
def IsMinUpWindow {nT : ℕ} (L : ℕ) (on startup : Fin nT → ℝ) : Prop :=
  ∀ t : Fin nT, windowSum L startup t ≤ on t

/-- Logical equivalence characterizing `IsMinUpWindow`. -/
@[simp, grind =]
theorem isMinUpWindow_iff {nT : ℕ} {L : ℕ} {on startup : Fin nT → ℝ} :
    IsMinUpWindow L on startup ↔ ∀ t : Fin nT, windowSum L startup t ≤ on t := Iff.rfl

/-- Minimum-downtime window constraint: `∑_{i ∈ backwardWindow nT L t} shutdown i ≤ 1 - on t`. -/
def IsMinDownWindow {nT : ℕ} (L : ℕ) (on shutdown : Fin nT → ℝ) : Prop :=
  ∀ t : Fin nT, windowSum L shutdown t ≤ 1 - on t

/-- Logical equivalence characterizing `IsMinDownWindow`. -/
@[simp, grind =]
theorem isMinDownWindow_iff {nT : ℕ} {L : ℕ} {on shutdown : Fin nT → ℝ} :
    IsMinDownWindow L on shutdown ↔ ∀ t : Fin nT, windowSum L shutdown t ≤ 1 - on t := Iff.rfl

/-- Mutual exclusivity of start-up and shut-down indicators in every period. -/
def IsStartShutExclusive {nT : ℕ} (startup shutdown : Fin nT → ℝ) : Prop :=
  ∀ t : Fin nT, startup t + shutdown t ≤ 1

/-- Logical equivalence characterizing `IsStartShutExclusive`. -/
@[simp, grind =]
theorem isStartShutExclusive_iff {nT : ℕ} {startup shutdown : Fin nT → ℝ} :
    IsStartShutExclusive startup shutdown ↔ ∀ t : Fin nT, startup t + shutdown t ≤ 1 := Iff.rfl

/-- Consistency of commitment transitions with vanishing initial start-up and shut-down. -/
def IsStartShutConsistent {nT : ℕ} (on startup shutdown : Fin nT → ℝ) : Prop :=
  (∀ h : 0 < nT, startup ⟨0, h⟩ = 0 ∧ shutdown ⟨0, h⟩ = 0) ∧
  (∀ (t : Fin nT) (h : t.val + 1 < nT),
    on ⟨t.val + 1, h⟩ - on t = startup ⟨t.val + 1, h⟩ - shutdown ⟨t.val + 1, h⟩)

/-- Logical equivalence characterizing `IsStartShutConsistent`. -/
@[simp, grind =]
theorem isStartShutConsistent_iff {nT : ℕ} {on startup shutdown : Fin nT → ℝ} :
    IsStartShutConsistent on startup shutdown ↔
      (∀ h : 0 < nT, startup ⟨0, h⟩ = 0 ∧ shutdown ⟨0, h⟩ = 0) ∧
      (∀ (t : Fin nT) (h : t.val + 1 < nT),
        on ⟨t.val + 1, h⟩ - on t = startup ⟨t.val + 1, h⟩ - shutdown ⟨t.val + 1, h⟩) := Iff.rfl

/-- The all-zero schedule satisfies any minimum-uptime window. -/
theorem isMinUpWindow_zero {nT : ℕ} (L : ℕ) : IsMinUpWindow (nT := nT) L 0 0 := by
  intro t
  simp [windowSum_def]

/-- The all-zero schedule satisfies any minimum-downtime window. -/
theorem isMinDownWindow_zero {nT : ℕ} (L : ℕ) : IsMinDownWindow (nT := nT) L 0 0 := by
  intro t
  simp [windowSum_def]

/-- If `on` and `shutdown` are nonnegative and `shutdown t₀ = 1` under
`IsMinDownWindow L on shutdown`, then `on t = 0` for every period `t` with `t₀ ≤ t` and
`t.val < t₀.val + L`. -/
theorem IsMinDownWindow.eq_zero_of_shutDown_eq_one {nT L : ℕ} {on shutdown : Fin nT → ℝ}
    (hdown : IsMinDownWindow L on shutdown)
    (hon_nn : ∀ t, 0 ≤ on t) (hshut_nn : ∀ t, 0 ≤ shutdown t)
    {t₀ t : Fin nT} (hshut : shutdown t₀ = 1) (hle : t₀ ≤ t) (hlt : t.val < t₀.val + L) :
    on t = 0 := by
  have hmem : t₀ ∈ backwardWindow nT L t :=
    Finset.mem_filter.2 ⟨Finset.mem_univ t₀, hle, hlt⟩
  have h1 : (1 : ℝ) ≤ windowSum L shutdown t := by
    rw [windowSum_def, ← hshut]
    exact Finset.single_le_sum (fun i _ ↦ hshut_nn i) hmem
  have h2 := hdown t
  linarith [hon_nn t]

end MinUpDown

/-! ### Appendix A unit commitment formulation -/

section Formulation

/-- Technical and cost specification of a single thermal generator. -/
@[ext]
structure GeneratorSpec where
  /-- No-load cost per active period ($C^{\mathrm{nl}}_g$). -/ cNl : ℝ
  /-- Marginal generation cost per unit power ($C^{\mathrm{mr}}_g$). -/ cMr : ℝ
  /-- Start-up cost per start-up event ($C^{\mathrm{up}}_g$). -/ cUp : ℝ
  /-- Minimum power output when on ($P^{\min}_g$). -/ pMin : ℝ
  /-- Maximum power output when on ($P^{\max}_g$). -/ pMax : ℝ
  /-- Operating ramp-up limit ($P^{\mathrm{ru}}_g$). -/ pRu : ℝ
  /-- Operating ramp-down limit ($P^{\mathrm{rd}}_g$). -/ pRd : ℝ
  /-- Start-up ramp limit ($P^{\mathrm{su}}_g$). -/ pSu : ℝ
  /-- Shut-down ramp limit ($P^{\mathrm{sd}}_g$). -/ pSd : ℝ
  /-- Minimum uptime in periods ($T^{\mathrm{u}}_g$). -/ tUp : ℕ
  /-- Minimum downtime in periods ($T^{\mathrm{d}}_g$). -/ tDn : ℕ
  /-- Initial commitment status prior to period `0` (`0` or `1`). -/ initOn : ℝ

/-- Unit commitment problem instance with `nG` generators over `nT` time periods. -/
@[ext]
structure UcProblem (nG nT : ℕ) where
  /-- Generator specifications indexed by `Fin nG`. -/ gen : Fin nG → GeneratorSpec
  /-- Power demand at each period ($P^{\mathrm{d}}_t$). -/ demand : Fin nT → ℝ
  /-- Spinning reserve requirement at each period ($P^{\mathrm{r}}_t$). -/ reserve : Fin nT → ℝ

/-- Operating schedule of a single generator over `nT` time periods. -/
@[ext]
structure UcGenPlan (nT : ℕ) where
  /-- Commitment indicator ($\alpha_{gt} \in \{0, 1\}$). -/ on : Fin nT → ℝ
  /-- Start-up indicator ($\gamma_{gt} \in \{0, 1\}$). -/ startup : Fin nT → ℝ
  /-- Shut-down indicator ($\eta_{gt} \in \{0, 1\}$). -/ shutdown : Fin nT → ℝ
  /-- Power generation output ($p_{gt} \ge 0$). -/ power : Fin nT → ℝ

/-- Single-generator operational feasibility from Appendix A: binary commitment/transition
decisions, nonnegative power within capacity bounds, ramp-up/ramp-down limits for `t + 1 < nT`,
minimum uptime `spec.tUp` and downtime `spec.tDn` windows, mutual exclusivity of start-up and
shut-down, and commitment transition balance from `spec.initOn`. Note that Appendix A's downtime
equation prints $T^{\mathrm{u}}_g$ where the parameter table specifies $T^{\mathrm{d}}_g$. -/
def IsGenFeasible {nT : ℕ} (spec : GeneratorSpec) (plan : UcGenPlan nT) : Prop :=
  (∀ t, plan.on t = 0 ∨ plan.on t = 1) ∧ (∀ t, plan.startup t = 0 ∨ plan.startup t = 1) ∧
  (∀ t, plan.shutdown t = 0 ∨ plan.shutdown t = 1) ∧ (∀ t, 0 ≤ plan.power t) ∧
  (∀ t, spec.pMin * plan.on t ≤ plan.power t) ∧ (∀ t, plan.power t ≤ spec.pMax * plan.on t) ∧
  (∀ (t : Fin nT) (h : t.val + 1 < nT), plan.power ⟨t.val + 1, h⟩ - plan.power t ≤
    spec.pRu * plan.on t + spec.pSu * plan.startup ⟨t.val + 1, h⟩) ∧
  (∀ (t : Fin nT) (h : t.val + 1 < nT), plan.power t - plan.power ⟨t.val + 1, h⟩ ≤
    spec.pRd * plan.on ⟨t.val + 1, h⟩ + spec.pSd * plan.shutdown ⟨t.val + 1, h⟩) ∧
  IsMinUpWindow spec.tUp plan.on plan.startup ∧ IsMinDownWindow spec.tDn plan.on plan.shutdown ∧
  IsStartShutExclusive plan.startup plan.shutdown ∧
  (∀ h : 0 < nT, plan.on ⟨0, h⟩ - spec.initOn = plan.startup ⟨0, h⟩ - plan.shutdown ⟨0, h⟩) ∧
  (∀ (t : Fin nT) (h : t.val + 1 < nT),
    plan.on ⟨t.val + 1, h⟩ - plan.on t = plan.startup ⟨t.val + 1, h⟩ - plan.shutdown ⟨t.val + 1, h⟩)
theorem isGenFeasible_def {nT : ℕ} (spec : GeneratorSpec) (plan : UcGenPlan nT) :
    IsGenFeasible spec plan =
      ((∀ t, plan.on t = 0 ∨ plan.on t = 1) ∧ (∀ t, plan.startup t = 0 ∨ plan.startup t = 1) ∧
      (∀ t, plan.shutdown t = 0 ∨ plan.shutdown t = 1) ∧ (∀ t, 0 ≤ plan.power t) ∧
      (∀ t, spec.pMin * plan.on t ≤ plan.power t) ∧ (∀ t, plan.power t ≤ spec.pMax * plan.on t) ∧
      (∀ (t : Fin nT) (h : t.val + 1 < nT), plan.power ⟨t.val + 1, h⟩ - plan.power t ≤
        spec.pRu * plan.on t + spec.pSu * plan.startup ⟨t.val + 1, h⟩) ∧
      (∀ (t : Fin nT) (h : t.val + 1 < nT), plan.power t - plan.power ⟨t.val + 1, h⟩ ≤
        spec.pRd * plan.on ⟨t.val + 1, h⟩ + spec.pSd * plan.shutdown ⟨t.val + 1, h⟩) ∧
      IsMinUpWindow spec.tUp plan.on plan.startup ∧ IsMinDownWindow spec.tDn plan.on plan.shutdown ∧
      IsStartShutExclusive plan.startup plan.shutdown ∧
      (∀ h : 0 < nT, plan.on ⟨0, h⟩ - spec.initOn = plan.startup ⟨0, h⟩ - plan.shutdown ⟨0, h⟩) ∧
      (∀ (t : Fin nT) (h : t.val + 1 < nT), plan.on ⟨t.val + 1, h⟩ - plan.on t =
        plan.startup ⟨t.val + 1, h⟩ - plan.shutdown ⟨t.val + 1, h⟩)) := rfl
@[simp, grind =]
theorem isGenFeasible_iff {nT : ℕ} (spec : GeneratorSpec) (plan : UcGenPlan nT) :
    IsGenFeasible spec plan ↔
      ((∀ t, plan.on t = 0 ∨ plan.on t = 1) ∧ (∀ t, plan.startup t = 0 ∨ plan.startup t = 1) ∧
      (∀ t, plan.shutdown t = 0 ∨ plan.shutdown t = 1) ∧ (∀ t, 0 ≤ plan.power t) ∧
      (∀ t, spec.pMin * plan.on t ≤ plan.power t) ∧ (∀ t, plan.power t ≤ spec.pMax * plan.on t) ∧
      (∀ (t : Fin nT) (h : t.val + 1 < nT), plan.power ⟨t.val + 1, h⟩ - plan.power t ≤
        spec.pRu * plan.on t + spec.pSu * plan.startup ⟨t.val + 1, h⟩) ∧
      (∀ (t : Fin nT) (h : t.val + 1 < nT), plan.power t - plan.power ⟨t.val + 1, h⟩ ≤
        spec.pRd * plan.on ⟨t.val + 1, h⟩ + spec.pSd * plan.shutdown ⟨t.val + 1, h⟩) ∧
      IsMinUpWindow spec.tUp plan.on plan.startup ∧ IsMinDownWindow spec.tDn plan.on plan.shutdown ∧
      IsStartShutExclusive plan.startup plan.shutdown ∧
      (∀ h : 0 < nT, plan.on ⟨0, h⟩ - spec.initOn = plan.startup ⟨0, h⟩ - plan.shutdown ⟨0, h⟩) ∧
      (∀ (t : Fin nT) (h : t.val + 1 < nT), plan.on ⟨t.val + 1, h⟩ - plan.on t =
        plan.startup ⟨t.val + 1, h⟩ - plan.shutdown ⟨t.val + 1, h⟩)) := Iff.rfl

/-- Bridge from `IsGenFeasible` to `IsStartShutConsistent` when initial start-up
and shut-down indicators vanish at period `0`. -/
theorem IsGenFeasible.isStartShutConsistent {nT : ℕ} [NeZero nT] {spec : GeneratorSpec}
    {plan : UcGenPlan nT} (hf : IsGenFeasible spec plan)
    (h0 : plan.startup 0 = 0 ∧ plan.shutdown 0 = 0) :
    IsStartShutConsistent plan.on plan.startup plan.shutdown :=
  (isStartShutConsistent_iff).2 ⟨fun _ ↦ by
    have hz : (⟨0, _⟩ : Fin nT) = 0 := Fin.ext rfl
    rw [hz]; exact h0, hf.2.2.2.2.2.2.2.2.2.2.2.2⟩

/-- System-wide load-balance constraint: total generation meets demand in every period. -/
def IsLoadBalanced {nG nT : ℕ} (prob : UcProblem nG nT) (plan : Fin nG → UcGenPlan nT) : Prop :=
  ∀ t : Fin nT, prob.demand t ≤ ∑ g : Fin nG, (plan g).power t
theorem isLoadBalanced_def {nG nT : ℕ} (prob : UcProblem nG nT) (plan : Fin nG → UcGenPlan nT) :
    IsLoadBalanced prob plan = (∀ t, prob.demand t ≤ ∑ g, (plan g).power t) := rfl
@[simp, grind =]
theorem isLoadBalanced_iff {nG nT : ℕ} (prob : UcProblem nG nT) (plan : Fin nG → UcGenPlan nT) :
    IsLoadBalanced prob plan ↔ ∀ t, prob.demand t ≤ ∑ g, (plan g).power t := Iff.rfl

/-- System-wide reserve constraint: total headroom meets reserve requirement in every period. -/
def IsReserveFeasible {nG nT : ℕ} (prob : UcProblem nG nT)
    (plan : Fin nG → UcGenPlan nT) : Prop :=
  ∀ t : Fin nT,
    prob.reserve t ≤ ∑ g : Fin nG, ((prob.gen g).pMax * (plan g).on t - (plan g).power t)
theorem isReserveFeasible_def {nG nT : ℕ} (prob : UcProblem nG nT)
    (plan : Fin nG → UcGenPlan nT) :
    IsReserveFeasible prob plan = (∀ t,
      prob.reserve t ≤ ∑ g, ((prob.gen g).pMax * (plan g).on t - (plan g).power t)) := rfl
@[simp, grind =]
theorem isReserveFeasible_iff {nG nT : ℕ} (prob : UcProblem nG nT)
    (plan : Fin nG → UcGenPlan nT) :
    IsReserveFeasible prob plan ↔ ∀ t,
      prob.reserve t ≤ ∑ g, ((prob.gen g).pMax * (plan g).on t - (plan g).power t) := Iff.rfl

/-- Full primal feasibility of a multi-generator schedule for `prob`. -/
def IsUcFeasible {nG nT : ℕ} (prob : UcProblem nG nT) (plan : Fin nG → UcGenPlan nT) : Prop :=
  (∀ g : Fin nG, IsGenFeasible (prob.gen g) (plan g)) ∧
    IsLoadBalanced prob plan ∧ IsReserveFeasible prob plan
theorem isUcFeasible_def {nG nT : ℕ} (prob : UcProblem nG nT) (plan : Fin nG → UcGenPlan nT) :
    IsUcFeasible prob plan = ((∀ g, IsGenFeasible (prob.gen g) (plan g)) ∧
      IsLoadBalanced prob plan ∧ IsReserveFeasible prob plan) := rfl
@[simp, grind =]
theorem isUcFeasible_iff {nG nT : ℕ} (prob : UcProblem nG nT) (plan : Fin nG → UcGenPlan nT) :
    IsUcFeasible prob plan ↔ (∀ g, IsGenFeasible (prob.gen g) (plan g)) ∧
      IsLoadBalanced prob plan ∧ IsReserveFeasible prob plan := Iff.rfl

/-- Single-generator total operating and start-up cost over `nT` periods. -/
def ucGenCost {nT : ℕ} (spec : GeneratorSpec) (plan : UcGenPlan nT) : ℝ :=
  ∑ t : Fin nT, (spec.cNl * plan.on t + spec.cMr * plan.power t + spec.cUp * plan.startup t)
theorem ucGenCost_def {nT : ℕ} (spec : GeneratorSpec) (plan : UcGenPlan nT) :
    ucGenCost spec plan =
      ∑ t, (spec.cNl * plan.on t + spec.cMr * plan.power t + spec.cUp * plan.startup t) := rfl

/-- Total system operating and start-up cost across all generators and periods. -/
def ucTotalCost {nG nT : ℕ} (prob : UcProblem nG nT) (plan : Fin nG → UcGenPlan nT) : ℝ :=
  ∑ g : Fin nG, ucGenCost (prob.gen g) (plan g)
theorem ucTotalCost_def {nG nT : ℕ} (prob : UcProblem nG nT) (plan : Fin nG → UcGenPlan nT) :
    ucTotalCost prob plan = ∑ g, ucGenCost (prob.gen g) (plan g) := rfl

/-- Equivalent period-major summation order matching Appendix A's objective formula. -/
theorem ucTotalCost_eq_sum_time {nG nT : ℕ} (prob : UcProblem nG nT)
    (plan : Fin nG → UcGenPlan nT) :
    ucTotalCost prob plan = ∑ t : Fin nT, ∑ g : Fin nG, ((prob.gen g).cNl * (plan g).on t +
      (prob.gen g).cMr * (plan g).power t + (prob.gen g).cUp * (plan g).startup t) := by
  rw [ucTotalCost_def]; simp only [ucGenCost_def]; exact Finset.sum_comm

end Formulation

/-! ### Compactness and nonemptiness of single-generator feasible sets -/

section SingleUnitCompactness

/-- Cartesian vector representation `(on, startup, shutdown, power)` of a single-generator
schedule over `nT` periods, equipped with the product topology. -/
abbrev UcGenVec (nT : ℕ) : Type :=
  (Fin nT → ℝ) × (Fin nT → ℝ) × (Fin nT → ℝ) × (Fin nT → ℝ)

/-- Equivalence between `UcGenPlan nT` and its product-vector carrier `UcGenVec nT`. -/
def ucGenPlanEquivProd (nT : ℕ) : UcGenPlan nT ≃ UcGenVec nT where
  toFun p := (p.on, p.startup, p.shutdown, p.power); invFun p := ⟨p.1, p.2.1, p.2.2.1, p.2.2.2⟩
  left_inv _ := rfl; right_inv _ := rfl
@[simp, grind =] theorem ucGenPlanEquivProd_apply (nT : ℕ) (p : UcGenPlan nT) :
    ucGenPlanEquivProd nT p = (p.on, p.startup, p.shutdown, p.power) := rfl
@[simp, grind =] theorem ucGenPlanEquivProd_symm_apply (nT : ℕ) (p : UcGenVec nT) :
    (ucGenPlanEquivProd nT).symm p = ⟨p.1, p.2.1, p.2.2.1, p.2.2.2⟩ := rfl

/-- Single-generator feasible set embedded in `UcGenVec nT`. -/
def ucGenFeasibleVec {nT : ℕ} (spec : GeneratorSpec) : Set (UcGenVec nT) :=
  {p | IsGenFeasible spec ((ucGenPlanEquivProd nT).symm p)}
theorem ucGenFeasibleVec_def {nT : ℕ} (spec : GeneratorSpec) : ucGenFeasibleVec (nT := nT) spec =
    {p | IsGenFeasible spec ((ucGenPlanEquivProd nT).symm p)} := rfl
@[simp, grind =] theorem mem_ucGenFeasibleVec_iff {nT : ℕ} {spec : GeneratorSpec}
    {p : UcGenVec nT} :
    p ∈ ucGenFeasibleVec spec ↔ IsGenFeasible spec ((ucGenPlanEquivProd nT).symm p) := Iff.rfl

private lemma isClosed_binary_coord {nT : ℕ} (proj : UcGenVec nT → Fin nT → ℝ)
    (hcont : Continuous proj) :
    IsClosed {p : UcGenVec nT | ∀ t : Fin nT, proj p t = 0 ∨ proj p t = 1} := by
  rw [show {p | ∀ t : Fin nT, proj p t = 0 ∨ proj p t = 1} = ⋂ t : Fin nT,
    ({p | proj p t = 0} ∪ {p | proj p t = 1}) from by ext p; simp]
  exact isClosed_iInter fun t ↦ (isClosed_eq ((continuous_apply t).comp hcont)
    continuous_const).union (isClosed_eq ((continuous_apply t).comp hcont) continuous_const)

private lemma isClosed_forall_le {nT : ℕ} {α : Type*} (f g : α → UcGenVec nT → ℝ)
    (hf : ∀ i, Continuous (f i)) (hg : ∀ i, Continuous (g i)) :
    IsClosed {p : UcGenVec nT | ∀ i, f i p ≤ g i p} := by
  rw [show {p | ∀ i, f i p ≤ g i p} = ⋂ i, {p | f i p ≤ g i p} from by ext p; simp]
  exact isClosed_iInter fun i ↦ isClosed_le (hf i) (hg i)

private lemma isClosed_forall_step_le {nT : ℕ}
    (f g : (t : Fin nT) → t.val + 1 < nT → UcGenVec nT → ℝ)
    (hf : ∀ t h, Continuous (f t h)) (hg : ∀ t h, Continuous (g t h)) :
    IsClosed {p : UcGenVec nT | ∀ (t : Fin nT) (h : t.val + 1 < nT), f t h p ≤ g t h p} := by
  rw [show {p | ∀ (t : Fin nT) (h : t.val + 1 < nT), f t h p ≤ g t h p} =
    ⋂ t : Fin nT, ⋂ h : t.val + 1 < nT, {p | f t h p ≤ g t h p} from by ext p; simp]
  exact isClosed_iInter fun t ↦ isClosed_iInter fun h ↦ isClosed_le (hf t h) (hg t h)

private lemma isClosed_and {α : Type*} [TopologicalSpace α] {P Q : α → Prop}
    (hP : IsClosed {x | P x}) (hQ : IsClosed {x | Q x}) : IsClosed {x | P x ∧ Q x} := hP.inter hQ

/-- The single-generator feasible set `ucGenFeasibleVec spec` is closed in `UcGenVec nT`. -/
theorem isClosed_ucGenFeasibleVec {nT : ℕ} (spec : GeneratorSpec) :
    IsClosed (ucGenFeasibleVec (nT := nT) spec) := by
  rw [ucGenFeasibleVec_def]
  simp only [isGenFeasible_iff, ucGenPlanEquivProd_symm_apply, isMinUpWindow_iff,
    isMinDownWindow_iff, isStartShutExclusive_iff, windowSum_def]
  refine isClosed_and (isClosed_binary_coord (fun p ↦ p.1) (by fun_prop)) <|
    isClosed_and (isClosed_binary_coord (fun p ↦ p.2.1) (by fun_prop)) <|
    isClosed_and (isClosed_binary_coord (fun p ↦ p.2.2.1) (by fun_prop)) <|
    isClosed_and (isClosed_forall_le (fun (_ : Fin nT) _ ↦ (0 : ℝ)) (fun t p ↦ p.2.2.2 t)
      (fun _ ↦ by fun_prop) (fun _ ↦ by fun_prop)) <|
    isClosed_and (isClosed_forall_le (fun (t : Fin nT) p ↦ spec.pMin * p.1 t) (fun t p ↦ p.2.2.2 t)
      (fun _ ↦ by fun_prop) (fun _ ↦ by fun_prop)) <|
    isClosed_and (isClosed_forall_le (fun (t : Fin nT) p ↦ p.2.2.2 t) (fun t p ↦ spec.pMax * p.1 t)
      (fun _ ↦ by fun_prop) (fun _ ↦ by fun_prop)) <|
    isClosed_and (isClosed_forall_step_le (fun t h p ↦ p.2.2.2 ⟨t.val + 1, h⟩ - p.2.2.2 t)
      (fun t h p ↦ spec.pRu * p.1 t + spec.pSu * p.2.1 ⟨t.val + 1, h⟩)
      (fun _ _ ↦ by fun_prop) (fun _ _ ↦ by fun_prop)) <|
    isClosed_and (isClosed_forall_step_le (fun t h p ↦ p.2.2.2 t - p.2.2.2 ⟨t.val + 1, h⟩)
      (fun t h p ↦ spec.pRd * p.1 ⟨t.val + 1, h⟩ + spec.pSd * p.2.2.1 ⟨t.val + 1, h⟩)
      (fun _ _ ↦ by fun_prop) (fun _ _ ↦ by fun_prop)) <|
    isClosed_and (isClosed_forall_le (fun t p ↦ ∑ i ∈ backwardWindow nT spec.tUp t, p.2.1 i)
      (fun t p ↦ p.1 t) (fun _ ↦ by fun_prop) (fun _ ↦ by fun_prop)) <|
    isClosed_and (isClosed_forall_le (fun t p ↦ ∑ i ∈ backwardWindow nT spec.tDn t, p.2.2.1 i)
      (fun t p ↦ 1 - p.1 t) (fun _ ↦ by fun_prop) (fun _ ↦ by fun_prop)) <|
    isClosed_and (isClosed_forall_le (fun t p ↦ p.2.1 t + p.2.2.1 t)
      (fun _ _ ↦ 1) (fun _ ↦ by fun_prop) (fun _ ↦ by fun_prop)) (isClosed_and ?_ ?_)
  · rw [show {p : UcGenVec nT | ∀ h : 0 < nT, p.1 ⟨0, h⟩ - spec.initOn =
        p.2.1 ⟨0, h⟩ - p.2.2.1 ⟨0, h⟩} = ⋂ h : 0 < nT, {p : UcGenVec nT |
        p.1 ⟨0, h⟩ - spec.initOn = p.2.1 ⟨0, h⟩ - p.2.2.1 ⟨0, h⟩} from by ext p; simp]
    exact isClosed_iInter fun h ↦ isClosed_eq (by fun_prop) (by fun_prop)
  · rw [show {p : UcGenVec nT | ∀ (t : Fin nT) (h : t.val + 1 < nT), p.1 ⟨t.val + 1, h⟩ - p.1 t =
        p.2.1 ⟨t.val + 1, h⟩ - p.2.2.1 ⟨t.val + 1, h⟩} = ⋂ t : Fin nT, ⋂ h : t.val + 1 < nT,
        {p : UcGenVec nT | p.1 ⟨t.val + 1, h⟩ - p.1 t =
          p.2.1 ⟨t.val + 1, h⟩ - p.2.2.1 ⟨t.val + 1, h⟩} from by ext p; simp]
    exact isClosed_iInter fun t ↦ isClosed_iInter fun h ↦ isClosed_eq (by fun_prop) (by fun_prop)

/-- Compactness of the single-generator feasible set `ucGenFeasibleVec spec` in `UcGenVec nT`. -/
theorem isCompact_ucGenFeasibleVec {nT : ℕ} (spec : GeneratorSpec) :
    IsCompact (ucGenFeasibleVec (nT := nT) spec) := by
  let I01 : Set (Fin nT → ℝ) := Set.pi Set.univ fun _ ↦ Set.Icc (0 : ℝ) 1
  let IPow : Set (Fin nT → ℝ) := Set.pi Set.univ fun _ ↦ Set.Icc (0 : ℝ) (max 0 spec.pMax)
  have hbox_comp : IsCompact (I01 ×ˢ I01 ×ˢ I01 ×ˢ IPow) :=
    (isCompact_univ_pi fun _ ↦ isCompact_Icc).prod ((isCompact_univ_pi fun _ ↦ isCompact_Icc).prod
      ((isCompact_univ_pi fun _ ↦ isCompact_Icc).prod (isCompact_univ_pi fun _ ↦ isCompact_Icc)))
  have hsub : ucGenFeasibleVec (nT := nT) spec ⊆ I01 ×ˢ I01 ×ˢ I01 ×ˢ IPow := by
    intro p hp
    simp only [mem_ucGenFeasibleVec_iff, isGenFeasible_iff, ucGenPlanEquivProd_symm_apply] at hp
    rcases hp with ⟨hOn, hStart, hShut, hPow0, _, hPowMax, _⟩
    refine ⟨fun t _ ↦ ?_, fun t _ ↦ ?_, fun t _ ↦ ?_, fun t _ ↦ ?_⟩
    · rcases hOn t with h0 | h1 <;> [rw [h0]; rw [h1]] <;> norm_num
    · rcases hStart t with h0 | h1 <;> [rw [h0]; rw [h1]] <;> norm_num
    · rcases hShut t with h0 | h1 <;> [rw [h0]; rw [h1]] <;> norm_num
    · refine ⟨hPow0 t, (hPowMax t).trans ?_⟩
      rcases hOn t with h0 | h1 <;> [simp [h0]; simp [h1]]
  exact IsCompact.of_isClosed_subset hbox_comp (isClosed_ucGenFeasibleVec spec) hsub

/-- All-zero schedule (off in every period, zero transitions, zero power output). -/
def zeroPlan (nT : ℕ) : UcGenPlan nT where
  on := 0; startup := 0; shutdown := 0; power := 0
@[simp, grind =] theorem zeroPlan_on (nT : ℕ) : (zeroPlan nT).on = 0 := rfl
@[simp, grind =] theorem zeroPlan_startup (nT : ℕ) : (zeroPlan nT).startup = 0 := rfl
@[simp, grind =] theorem zeroPlan_shutdown (nT : ℕ) : (zeroPlan nT).shutdown = 0 := rfl
@[simp, grind =] theorem zeroPlan_power (nT : ℕ) : (zeroPlan nT).power = 0 := rfl

/-- When `spec.initOn = 0`, the all-zero schedule `zeroPlan nT` is feasible for `spec`. -/
theorem zeroPlan_isGenFeasible {nT : ℕ} {spec : GeneratorSpec} (hinit : spec.initOn = 0) :
    IsGenFeasible spec (zeroPlan nT) :=
  ⟨fun _ ↦ Or.inl rfl, fun _ ↦ Or.inl rfl, fun _ ↦ Or.inl rfl,
    fun _ ↦ le_rfl, fun _ ↦ by simp, fun _ ↦ by simp, fun _ _ ↦ by simp, fun _ _ ↦ by simp,
    isMinUpWindow_zero spec.tUp, isMinDownWindow_zero spec.tDn,
    fun _ ↦ by norm_num, fun _ ↦ by simp [hinit], fun _ _ ↦ by simp⟩

/-- When `spec.initOn = 0`, `ucGenFeasibleVec spec` is nonempty. -/
theorem nonempty_ucGenFeasibleVec_of_initOn_zero {nT : ℕ} {spec : GeneratorSpec}
    (hinit : spec.initOn = 0) : (ucGenFeasibleVec (nT := nT) spec).Nonempty :=
  ⟨ucGenPlanEquivProd nT (zeroPlan nT), zeroPlan_isGenFeasible hinit⟩

end SingleUnitCompactness

/-! ### Lagrangian relaxation dual -/

section LagrangianDual

/-- Nonnegative dual orthant `ℝ₊^{2 nT}` for demand (`Fin.castAdd nT t`) and reserve
(`Fin.natAdd nT t`) multipliers. -/
def dualOrthant (nT : ℕ) : Set (EuclideanSpace ℝ (Fin (nT + nT))) :=
  {lam | ∀ j : Fin (nT + nT), 0 ≤ lam j}
theorem dualOrthant_def (nT : ℕ) :
    dualOrthant nT = {lam : EuclideanSpace ℝ (Fin (nT + nT)) | ∀ j, 0 ≤ lam j} := rfl
@[simp, grind =] theorem mem_dualOrthant_iff {nT : ℕ} {lam : EuclideanSpace ℝ (Fin (nT + nT))} :
    lam ∈ dualOrthant nT ↔ ∀ j : Fin (nT + nT), 0 ≤ lam j := Iff.rfl
theorem nonempty_dualOrthant (nT : ℕ) : (dualOrthant nT).Nonempty := ⟨0, fun _ ↦ le_rfl⟩

theorem isClosed_dualOrthant (nT : ℕ) : IsClosed (dualOrthant nT) := by
  rw [show dualOrthant nT = ⋂ j : Fin (nT + nT), {lam | 0 ≤ lam j} from by ext lam; simp]
  exact isClosed_iInter fun j ↦ isClosed_le continuous_const (PiLp.continuous_apply 2 _ j)

theorem convex_dualOrthant (nT : ℕ) : Convex ℝ (dualOrthant nT) := fun _ hx _ hy _ _ ha hb _ j ↦
  add_nonneg (mul_nonneg ha (hx j)) (mul_nonneg hb (hy j))

/-- Single-generator Lagrangian cost at dual multiplier `lam` and schedule vector `p`. -/
def ucGenLagrangianCost {nT : ℕ} (spec : GeneratorSpec)
    (lam : EuclideanSpace ℝ (Fin (nT + nT))) (p : UcGenVec nT) : ℝ :=
  ∑ t : Fin nT, (spec.cNl * p.1 t + spec.cMr * p.2.2.2 t + spec.cUp * p.2.1 t -
    lam (Fin.castAdd nT t) * p.2.2.2 t - lam (Fin.natAdd nT t) * (spec.pMax * p.1 t - p.2.2.2 t))
theorem ucGenLagrangianCost_def {nT : ℕ} (spec : GeneratorSpec)
    (lam : EuclideanSpace ℝ (Fin (nT + nT))) (p : UcGenVec nT) :
    ucGenLagrangianCost spec lam p = ∑ t : Fin nT, (spec.cNl * p.1 t + spec.cMr * p.2.2.2 t +
      spec.cUp * p.2.1 t - lam (Fin.castAdd nT t) * p.2.2.2 t -
      lam (Fin.natAdd nT t) * (spec.pMax * p.1 t - p.2.2.2 t)) := rfl

/-- Dual gradient vector in `EuclideanSpace ℝ (Fin (nT + nT))` of
`lam ↦ -ucGenLagrangianCost spec lam p`. -/
noncomputable def ucGenDualSubgrad {nT : ℕ} (spec : GeneratorSpec) (p : UcGenVec nT) :
    EuclideanSpace ℝ (Fin (nT + nT)) :=
  WithLp.toLp 2 (Fin.addCases p.2.2.2 fun t : Fin nT ↦ spec.pMax * p.1 t - p.2.2.2 t)

private lemma neg_ucGenLagrangianCost_eq_inner_sub {nT : ℕ} (spec : GeneratorSpec)
    (lam : EuclideanSpace ℝ (Fin (nT + nT))) (p : UcGenVec nT) :
    -ucGenLagrangianCost spec lam p =
      ⟪lam, ucGenDualSubgrad spec p⟫ - ucGenCost spec ((ucGenPlanEquivProd nT).symm p) := by
  have hinner : ⟪lam, ucGenDualSubgrad spec p⟫ = ∑ t : Fin nT, (lam (Fin.castAdd nT t) * p.2.2.2 t +
      lam (Fin.natAdd nT t) * (spec.pMax * p.1 t - p.2.2.2 t)) := by
    rw [PiLp.inner_apply, Fin.sum_univ_add, ← Finset.sum_add_distrib]
    simp only [ucGenDualSubgrad, RCLike.inner_apply, conj_trivial, PiLp.toLp_apply,
      Fin.addCases_left, Fin.addCases_right, mul_comm]
  rw [hinner, ucGenLagrangianCost_def, ucGenCost_def, ucGenPlanEquivProd_symm_apply]
  simp only [← Finset.sum_sub_distrib, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma subdifferential_inner_sub_const {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (g₀ : H) (c : ℝ) (x₀ : H) :
    TauCeti.subdifferential (innerₗ H) (fun z ↦ ((⟪z, g₀⟫ - c : ℝ) : EReal)) x₀ = {g₀} := by
  ext g; rw [TauCeti.mem_subdifferential_coe_iff, Set.mem_singleton_iff]
  refine ⟨fun h ↦ ?_, fun hg y ↦ by rw [hg, innerₗ_apply_apply, inner_sub_left]; linarith⟩
  have h1 := h (x₀ + (g - g₀))
  rw [innerₗ_apply_apply, add_sub_cancel_left, inner_add_left] at h1
  have hnorm : ‖g - g₀‖ ^ 2 ≤ 0 := by rw [← real_inner_self_eq_norm_sq, inner_sub_right]; linarith
  exact sub_eq_zero.1 (norm_eq_zero.1 (le_antisymm (by nlinarith [norm_nonneg (g - g₀)])
    (norm_nonneg (g - g₀))))

/-- Negated single-generator dual component
`lam ↦ sup_{p ∈ X_g} (-ucGenLagrangianCost spec lam p)`. -/
noncomputable def ucNegDualComponent (nT : ℕ) (spec : GeneratorSpec)
    (lam : EuclideanSpace ℝ (Fin (nT + nT))) : ℝ :=
  Optimization.supEnvelope (ucGenFeasibleVec spec) (fun p z ↦ -ucGenLagrangianCost spec z p) lam
theorem ucNegDualComponent_def (nT : ℕ) (spec : GeneratorSpec)
    (lam : EuclideanSpace ℝ (Fin (nT + nT))) :
    ucNegDualComponent nT spec lam = Optimization.supEnvelope (ucGenFeasibleVec spec)
      (fun p z ↦ -ucGenLagrangianCost spec z p) lam := rfl

/-- Explicit subgradient norm bound `Real.sqrt nT * max 0 spec.pMax` for `ucNegDualComponent`. -/
noncomputable def ucSubgradBound (nT : ℕ) (spec : GeneratorSpec) : ℝ :=
  Real.sqrt nT * max 0 spec.pMax
theorem ucSubgradBound_def (nT : ℕ) (spec : GeneratorSpec) :
    ucSubgradBound nT spec = Real.sqrt nT * max 0 spec.pMax := rfl
theorem ucSubgradBound_nonneg (nT : ℕ) (spec : GeneratorSpec) : 0 ≤ ucSubgradBound nT spec := by
  rw [ucSubgradBound_def]; positivity

private lemma continuous_neg_ucGenLagrangianCost_param {nT : ℕ} (spec : GeneratorSpec)
    (lam : EuclideanSpace ℝ (Fin (nT + nT))) :
    Continuous (fun p : UcGenVec nT ↦ -ucGenLagrangianCost spec lam p) := by
  simp only [ucGenLagrangianCost_def]; fun_prop

private lemma convexOn_neg_ucGenLagrangianCost_lam {nT : ℕ} (spec : GeneratorSpec)
    (p : UcGenVec nT) :
    ConvexOn ℝ Set.univ (fun lam : EuclideanSpace ℝ (Fin (nT + nT)) ↦
      -ucGenLagrangianCost spec lam p) := by
  refine ⟨convex_univ, fun x _ y _ a b _ _ hab ↦ ?_⟩
  simp only [neg_ucGenLagrangianCost_eq_inner_sub, smul_eq_mul, inner_add_left,
    real_inner_smul_left]
  have hc : ucGenCost spec ((ucGenPlanEquivProd nT).symm p) =
      (a + b) * ucGenCost spec ((ucGenPlanEquivProd nT).symm p) := by rw [hab, one_mul]
  linarith

/-- Convexity of `ucNegDualComponent nT spec` on `Set.univ` when `ucGenFeasibleVec spec` is
nonempty. -/
theorem convexOn_ucNegDualComponent {nT : ℕ} {spec : GeneratorSpec}
    (hne : (ucGenFeasibleVec (nT := nT) spec).Nonempty) :
    ConvexOn ℝ Set.univ (ucNegDualComponent nT spec) :=
  Optimization.convexOn_supEnvelope convex_univ hne (isCompact_ucGenFeasibleVec spec)
    (fun p _ ↦ convexOn_neg_ucGenLagrangianCost_lam spec p)
    (fun lam _ ↦ (continuous_neg_ucGenLagrangianCost_param spec lam).continuousOn)

/-- Continuity of `ucNegDualComponent nT spec` when `ucGenFeasibleVec spec` is nonempty. -/
theorem continuous_ucNegDualComponent {nT : ℕ} {spec : GeneratorSpec}
    (hne : (ucGenFeasibleVec (nT := nT) spec).Nonempty) :
    Continuous (ucNegDualComponent nT spec) :=
  Optimization.continuous_supEnvelope hne (isCompact_ucGenFeasibleVec spec)
    (fun p _ ↦ convexOn_neg_ucGenLagrangianCost_lam spec p)
    (fun lam ↦ (continuous_neg_ucGenLagrangianCost_param spec lam).continuousOn)

private lemma norm_ucGenDualSubgrad_le {nT : ℕ} {spec : GeneratorSpec} {p : UcGenVec nT}
    (hp : p ∈ ucGenFeasibleVec spec) : ‖ucGenDualSubgrad spec p‖ ≤ ucSubgradBound nT spec := by
  simp only [mem_ucGenFeasibleVec_iff, isGenFeasible_iff, ucGenPlanEquivProd_symm_apply] at hp
  rcases hp with ⟨hOn, _, _, hPow0, _, hPowMax, _⟩
  refine le_of_sq_le_sq ?_ (ucSubgradBound_nonneg nT spec)
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_add]
  simp only [ucGenDualSubgrad, PiLp.toLp_apply, Fin.addCases_left, Fin.addCases_right,
    Real.norm_eq_abs, sq_abs, ← Finset.sum_add_distrib]
  calc ∑ t : Fin nT, (p.2.2.2 t ^ 2 + (spec.pMax * p.1 t - p.2.2.2 t) ^ 2)
      ≤ ∑ _t : Fin nT, (max 0 spec.pMax) ^ 2 := Finset.sum_le_sum fun t _ ↦ by
        have ha : 0 ≤ p.2.2.2 t := hPow0 t
        have hb : 0 ≤ spec.pMax * p.1 t - p.2.2.2 t := sub_nonneg.2 (hPowMax t)
        have hsum_le : p.2.2.2 t + (spec.pMax * p.1 t - p.2.2.2 t) ≤ max 0 spec.pMax := by
          rw [add_sub_cancel]; rcases hOn t with h0 | h1 <;> [simp [h0]; simp [h1]]
        exact (by nlinarith [mul_nonneg ha hb] :
            p.2.2.2 t ^ 2 + (spec.pMax * p.1 t - p.2.2.2 t) ^ 2 ≤
              (p.2.2.2 t + (spec.pMax * p.1 t - p.2.2.2 t)) ^ 2).trans
          (pow_le_pow_left₀ (add_nonneg ha hb) hsum_le 2)
    _ = (ucSubgradBound nT spec) ^ 2 := by
      simp [Finset.sum_const, nsmul_eq_mul, ucSubgradBound_def, mul_pow,
        Real.sq_sqrt (Nat.cast_nonneg nT)]

/-- Every subgradient of `ucNegDualComponent nT spec` at any `lam` has norm bounded by
`ucSubgradBound nT spec`. -/
theorem ucNegDualComponent_subdifferential_norm_le {nT : ℕ} {spec : GeneratorSpec}
    (hne : (ucGenFeasibleVec (nT := nT) spec).Nonempty) {lam g : EuclideanSpace ℝ (Fin (nT + nT))}
    (hg : g ∈ TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin (nT + nT))))
      (fun z ↦ (ucNegDualComponent nT spec z : EReal)) lam) :
    ‖g‖ ≤ ucSubgradBound nT spec := by
  have hsub := Optimization.subdifferential_innerₗ_supEnvelope_eq_convexHull hne
    (isCompact_ucGenFeasibleVec spec) (fun p _ ↦ convexOn_neg_ucGenLagrangianCost_lam spec p)
    (fun z ↦ (continuous_neg_ucGenLagrangianCost_param spec z).continuousOn) lam
  rw [show (fun z ↦ (ucNegDualComponent nT spec z : EReal)) = fun z ↦
    (Optimization.supEnvelope (ucGenFeasibleVec spec) (fun p w ↦ -ucGenLagrangianCost spec w p) z :
      EReal) from rfl, hsub] at hg
  rw [← dist_zero_right, ← Metric.mem_closedBall]
  refine convexHull_min (fun u hu ↦ ?_) (convex_closedBall 0 (ucSubgradBound nT spec)) hg
  obtain ⟨p, hpA, hpu⟩ := Set.mem_iUnion₂.1 hu
  rw [show (fun z ↦ ((-ucGenLagrangianCost spec z p : ℝ) : EReal)) = fun z ↦
      ((⟪z, ucGenDualSubgrad spec p⟫ - ucGenCost spec ((ucGenPlanEquivProd nT).symm p) : ℝ) :
        EReal) from funext fun z ↦ by rw [neg_ucGenLagrangianCost_eq_inner_sub],
    subdifferential_inner_sub_const] at hpu
  rw [Set.mem_singleton_iff.1 hpu, Metric.mem_closedBall, dist_zero_right]
  exact norm_ucGenDualSubgrad_le hpA.1

/-- Demand and reserve dual linear term `∑ t, (λᵈ_t * Pᵈ_t + λʳ_t * Pʳ_t)`. -/
def ucDemandDualComponent {nG nT : ℕ} (prob : UcProblem nG nT)
    (lam : EuclideanSpace ℝ (Fin (nT + nT))) : ℝ :=
  ∑ t : Fin nT, (lam (Fin.castAdd nT t) * prob.demand t + lam (Fin.natAdd nT t) * prob.reserve t)
theorem ucDemandDualComponent_def {nG nT : ℕ} (prob : UcProblem nG nT)
    (lam : EuclideanSpace ℝ (Fin (nT + nT))) :
    ucDemandDualComponent prob lam = ∑ t : Fin nT,
      (lam (Fin.castAdd nT t) * prob.demand t + lam (Fin.natAdd nT t) * prob.reserve t) := rfl

/-- Gradient vector in `EuclideanSpace ℝ (Fin (nT + nT))` of `ucDemandDualComponent prob`. -/
noncomputable def ucDemandDualGrad {nG nT : ℕ} (prob : UcProblem nG nT) :
    EuclideanSpace ℝ (Fin (nT + nT)) := WithLp.toLp 2 (Fin.addCases prob.demand prob.reserve)

private lemma ucDemandDualComponent_eq_inner {nG nT : ℕ} (prob : UcProblem nG nT)
    (lam : EuclideanSpace ℝ (Fin (nT + nT))) :
    ucDemandDualComponent prob lam = ⟪lam, ucDemandDualGrad prob⟫ := by
  rw [PiLp.inner_apply, Fin.sum_univ_add, ucDemandDualComponent_def]
  simp only [ucDemandDualGrad, RCLike.inner_apply, conj_trivial, PiLp.toLp_apply,
    Fin.addCases_left, Fin.addCases_right, mul_comm, Finset.sum_add_distrib]

/-- Convexity of `ucDemandDualComponent prob` on `Set.univ`. -/
theorem convexOn_ucDemandDualComponent {nG nT : ℕ} (prob : UcProblem nG nT) :
    ConvexOn ℝ Set.univ (ucDemandDualComponent prob) :=
  ⟨convex_univ, fun _ _ _ _ _ _ _ _ _ ↦ by
    simp only [ucDemandDualComponent_eq_inner, smul_eq_mul, inner_add_left,
      real_inner_smul_left, le_refl]⟩

/-- Continuity of `ucDemandDualComponent prob`. -/
theorem continuous_ucDemandDualComponent {nG nT : ℕ} (prob : UcProblem nG nT) :
    Continuous (ucDemandDualComponent prob) := by
  rw [show ucDemandDualComponent prob = fun lam ↦ ⟪lam, ucDemandDualGrad prob⟫ from
    funext (ucDemandDualComponent_eq_inner prob)]
  exact continuous_id.inner continuous_const

private lemma norm_sq_ucDemandDualGrad {nG nT : ℕ} (prob : UcProblem nG nT) :
    ‖ucDemandDualGrad prob‖ ^ 2 = ∑ t : Fin nT, (prob.demand t ^ 2 + prob.reserve t ^ 2) := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_add]
  simp only [ucDemandDualGrad, PiLp.toLp_apply, Real.norm_eq_abs, sq_abs, Fin.addCases_left,
    Fin.addCases_right, Finset.sum_add_distrib]

/-- Subgradient norm bound for `ucDemandDualComponent prob`. -/
theorem ucDemandDualComponent_subdifferential_norm_le {nG nT : ℕ} (prob : UcProblem nG nT)
    {lam g : EuclideanSpace ℝ (Fin (nT + nT))}
    (hg : g ∈ TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin (nT + nT))))
      (fun z ↦ (ucDemandDualComponent prob z : EReal)) lam) :
    ‖g‖ ≤ Real.sqrt (∑ t : Fin nT, (prob.demand t ^ 2 + prob.reserve t ^ 2)) := by
  rw [show (fun z ↦ (ucDemandDualComponent prob z : EReal)) = fun z ↦
      ((⟪z, ucDemandDualGrad prob⟫ - (0 : ℝ) : ℝ) : EReal) from
      funext fun z ↦ by simp [ucDemandDualComponent_eq_inner],
    subdifferential_inner_sub_const, Set.mem_singleton_iff] at hg
  rw [hg, ← norm_sq_ucDemandDualGrad prob, Real.sqrt_sq (norm_nonneg _)]

/-- Convexity of the negated demand/reserve dual term `lam ↦ -ucDemandDualComponent prob lam`. -/
theorem convexOn_neg_ucDemandDualComponent {nG nT : ℕ} (prob : UcProblem nG nT) :
    ConvexOn ℝ Set.univ (fun lam ↦ -ucDemandDualComponent prob lam) :=
  ⟨convex_univ, fun _ _ _ _ _ _ _ _ _ ↦ by
    simp only [ucDemandDualComponent_eq_inner, smul_eq_mul, inner_add_left, real_inner_smul_left]
    linarith⟩

/-- Continuity of the negated demand/reserve dual term `lam ↦ -ucDemandDualComponent prob lam`. -/
theorem continuous_neg_ucDemandDualComponent {nG nT : ℕ} (prob : UcProblem nG nT) :
    Continuous (fun lam ↦ -ucDemandDualComponent prob lam) :=
  (continuous_ucDemandDualComponent prob).neg

/-- Subgradient norm bound for `lam ↦ -ucDemandDualComponent prob lam`. -/
theorem neg_ucDemandDualComponent_subdifferential_norm_le {nG nT : ℕ} (prob : UcProblem nG nT)
    {lam g : EuclideanSpace ℝ (Fin (nT + nT))}
    (hg : g ∈ TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin (nT + nT))))
      (fun z ↦ ((-ucDemandDualComponent prob z : ℝ) : EReal)) lam) :
    ‖g‖ ≤ Real.sqrt (∑ t : Fin nT, (prob.demand t ^ 2 + prob.reserve t ^ 2)) := by
  rw [show (fun z ↦ ((-ucDemandDualComponent prob z : ℝ) : EReal)) = fun z ↦
      ((⟪z, -ucDemandDualGrad prob⟫ - (0 : ℝ) : ℝ) : EReal) from
      funext fun z ↦ by simp [ucDemandDualComponent_eq_inner],
    subdifferential_inner_sub_const, Set.mem_singleton_iff] at hg
  rw [hg, norm_neg, ← norm_sq_ucDemandDualGrad prob, Real.sqrt_sq (norm_nonneg _)]

/-- **Weak duality for the UC Lagrangian relaxation**: for any nonnegative multiplier vector
`lam ∈ dualOrthant nT` and any primal feasible schedule `plan`, the dual objective
`ucDemandDualComponent prob lam - ∑ g, ucNegDualComponent nT (prob.gen g) lam` is at most the
primal total cost `ucTotalCost prob plan`. -/
theorem ucDual_weak_duality {nG nT : ℕ} (prob : UcProblem nG nT)
    {lam : EuclideanSpace ℝ (Fin (nT + nT))} (hlam : lam ∈ dualOrthant nT)
    {plan : Fin nG → UcGenPlan nT} (hfeas : IsUcFeasible prob plan) :
    ucDemandDualComponent prob lam - ∑ g : Fin nG, ucNegDualComponent nT (prob.gen g) lam ≤
      ucTotalCost prob plan := by
  rcases hfeas with ⟨hGen, hBal, hRes⟩
  have hsum_comp : -(∑ g : Fin nG, ucNegDualComponent nT (prob.gen g) lam) ≤
      ∑ g : Fin nG, ucGenLagrangianCost (prob.gen g) lam (ucGenPlanEquivProd nT (plan g)) := by
    rw [← Finset.sum_neg_distrib]; refine Finset.sum_le_sum fun g _ ↦ ?_
    rw [ucNegDualComponent_def]
    linarith [Optimization.le_supEnvelope (Φ := fun p z ↦ -ucGenLagrangianCost (prob.gen g) z p)
      (isCompact_ucGenFeasibleVec (prob.gen g))
      (continuous_neg_ucGenLagrangianCost_param (prob.gen g) lam).continuousOn
      ((mem_ucGenFeasibleVec_iff (p := ucGenPlanEquivProd nT (plan g))).2 (hGen g))]
  have hlag_sum : ucDemandDualComponent prob lam +
        ∑ g : Fin nG, ucGenLagrangianCost (prob.gen g) lam (ucGenPlanEquivProd nT (plan g)) =
      ucTotalCost prob plan +
        ∑ t : Fin nT, lam (Fin.castAdd nT t) * (prob.demand t - ∑ g : Fin nG, (plan g).power t) +
        ∑ t : Fin nT, lam (Fin.natAdd nT t) * (prob.reserve t -
          ∑ g : Fin nG, ((prob.gen g).pMax * (plan g).on t - (plan g).power t)) := by
    rw [ucDemandDualComponent_def, ucTotalCost_eq_sum_time]
    simp only [ucGenLagrangianCost_def, ucGenPlanEquivProd_apply]
    rw [Finset.sum_comm, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    simp only [mul_sub, Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_add_distrib]; ring
  have hpen1 : ∑ t : Fin nT, lam (Fin.castAdd nT t) *
      (prob.demand t - ∑ g : Fin nG, (plan g).power t) ≤ 0 := Finset.sum_nonpos fun t _ ↦
    mul_nonpos_of_nonneg_of_nonpos (hlam (Fin.castAdd nT t)) (sub_nonpos.2 (hBal t))
  have hpen2 : ∑ t : Fin nT, lam (Fin.natAdd nT t) * (prob.reserve t - ∑ g : Fin nG,
      ((prob.gen g).pMax * (plan g).on t - (plan g).power t)) ≤ 0 := Finset.sum_nonpos fun t _ ↦
    mul_nonpos_of_nonneg_of_nonpos (hlam (Fin.natAdd nT t)) (sub_nonpos.2 (hRes t))
  linarith

end LagrangianDual

/-! ### Concrete 2-generator, 2-period UC instance -/

section ConcreteWitness

/-- First sample generator with lower marginal and start-up costs. -/
def ucSampleGen0 : GeneratorSpec where
  cNl := 10; cMr := 2; cUp := 5; pMin := 1; pMax := 4
  pRu := 3; pRd := 3; pSu := 2; pSd := 2; tUp := 1; tDn := 1; initOn := 0

/-- Second sample generator with larger capacity and distinct costs. -/
def ucSampleGen1 : GeneratorSpec where
  cNl := 15; cMr := 3; cUp := 8; pMin := 2; pMax := 6
  pRu := 4; pRd := 4; pSu := 3; pSd := 3; tUp := 1; tDn := 1; initOn := 0

/-- Concrete 2-generator, 2-period unit commitment problem with positive demand and reserve,
distinct generator costs, `0 < pMin`, and `tUp = tDn = 1`. -/
def ucSampleProblem : UcProblem 2 2 where
  gen := fun g ↦ if g = 0 then ucSampleGen0 else ucSampleGen1
  demand := fun t ↦ if t = 0 then 3 else 6
  reserve := fun t ↦ if t = 0 then 1 else 2

/-- Explicit feasible primal schedule for `ucSampleProblem`: generator `0` runs in both periods
at power `3`, while generator `1` starts up in period `1` at power `3`. -/
def ucSampleSchedule : Fin 2 → UcGenPlan 2
  | 0 => { on := fun _ ↦ 1, startup := fun t ↦ if t = 0 then 1 else 0,
           shutdown := 0, power := fun _ ↦ 3 }
  | 1 => { on := fun t ↦ if t = 0 then 0 else 1, startup := fun t ↦ if t = 0 then 0 else 1,
           shutdown := 0, power := fun t ↦ if t = 0 then 0 else 3 }

/-- The sample UC instance has distinct generator costs, strictly positive `pMin`, demand, and
reserve, and `tUp = tDn = 1`. -/
theorem ucSampleProblem_nontrivial :
    (ucSampleProblem.gen 0).cNl ≠ (ucSampleProblem.gen 1).cNl ∧
    (ucSampleProblem.gen 0).cMr ≠ (ucSampleProblem.gen 1).cMr ∧
    (∀ g : Fin 2, 0 < (ucSampleProblem.gen g).pMin) ∧
    (∀ t : Fin 2, 0 < ucSampleProblem.demand t) ∧ (∀ t : Fin 2, 0 < ucSampleProblem.reserve t) ∧
    (∀ g : Fin 2, (ucSampleProblem.gen g).tUp = 1 ∧ (ucSampleProblem.gen g).tDn = 1) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> try (intro i; fin_cases i)
  all_goals simp [ucSampleProblem, ucSampleGen0, ucSampleGen1]

/-- The explicit schedule `ucSampleSchedule` is primal feasible for `ucSampleProblem`. -/
theorem ucSampleSchedule_isUcFeasible : IsUcFeasible ucSampleProblem ucSampleSchedule := by
  refine ⟨fun g ↦ ?_,
    fun t ↦ by fin_cases t <;> norm_num [Fin.sum_univ_two, ucSampleProblem, ucSampleSchedule],
    fun t ↦ by fin_cases t <;>
      norm_num [Fin.sum_univ_two, ucSampleProblem, ucSampleGen0, ucSampleGen1, ucSampleSchedule]⟩
  fin_cases g <;>
  · refine ⟨fun t ↦ ?_, fun t ↦ ?_, fun t ↦ ?_, fun t ↦ ?_, fun t ↦ ?_, fun t ↦ ?_,
      fun t h ↦ ?_, fun t h ↦ ?_, fun t ↦ ?_, fun t ↦ ?_, fun t ↦ ?_, fun _ ↦ ?_, fun t h ↦ ?_⟩
    all_goals first
      | (fin_cases t <;> simp only [ucSampleProblem, ucSampleGen0, ucSampleGen1, ucSampleSchedule]
          at h ⊢ <;> first | omega | norm_num)
      | (fin_cases t <;> simp [ucSampleProblem, ucSampleGen0, ucSampleGen1, ucSampleSchedule]
          <;> norm_num)
      | norm_num [ucSampleProblem, ucSampleGen0, ucSampleGen1, ucSampleSchedule]

/-- Each single-generator feasible set of `ucSampleProblem` is nonempty. -/
theorem ucSampleProblem_genFeasibleVec_nonempty (g : Fin 2) :
    (ucGenFeasibleVec (nT := 2) (ucSampleProblem.gen g)).Nonempty :=
  ⟨ucGenPlanEquivProd 2 (ucSampleSchedule g), ucSampleSchedule_isUcFeasible.1 g⟩

/-- The primal feasible set of `ucSampleProblem` is nonempty. -/
theorem ucSampleProblem_feasible_nonempty :
    ∃ plan : Fin 2 → UcGenPlan 2, IsUcFeasible ucSampleProblem plan :=
  ⟨ucSampleSchedule, ucSampleSchedule_isUcFeasible⟩
end ConcreteWitness

/-! ### Separation witness for Appendix A minimum-downtime bound -/

section ErrataWitness

/-- Sample generator with distinct minimum uptime `tUp = 1` and minimum downtime `tDn = 2`
(`initOn = 0`), separating $T^{\mathrm{u}}_g$ from $T^{\mathrm{d}}_g$ in the Appendix A
minimum-downtime window. -/
def minDownErrataGen : GeneratorSpec where
  cNl := 10; cMr := 2; cUp := 5; pMin := 1; pMax := 4
  pRu := 2; pRd := 2; pSu := 2; pSd := 2; tUp := 1; tDn := 2; initOn := 0

/-- Three-period schedule `(1, 0, 1)` shutting down for period `t = 1` and restarting at `t = 2`,
which satisfies a `1`-period downtime window while violating `tDn = 2`. -/
def minDownErrataPlan : UcGenPlan 3 where
  on := fun t ↦ if t = 1 then 0 else 1
  startup := fun t ↦ if t = 1 then 0 else 1
  shutdown := fun t ↦ if t = 1 then 1 else 0
  power := fun t ↦ if t = 1 then 0 else 2

/-- Separation theorem showing that replacing `spec.tDn` with `spec.tUp` in `IsGenFeasible`'s
minimum-downtime constraint strictly alters the feasible set: `minDownErrataGen` has `tUp < tDn`,
and `minDownErrataPlan` is feasible with `tDn := minDownErrataGen.tUp` yet violates
`IsMinDownWindow` (and hence `IsGenFeasible`) under `minDownErrataGen.tDn`. -/
theorem minDownErrataPlan_separates_literal_tUp_from_tDn :
    minDownErrataGen.tUp < minDownErrataGen.tDn ∧
    IsGenFeasible { minDownErrataGen with tDn := minDownErrataGen.tUp } minDownErrataPlan ∧
    ¬ IsMinDownWindow minDownErrataGen.tDn minDownErrataPlan.on minDownErrataPlan.shutdown ∧
    ¬ IsGenFeasible minDownErrataGen minDownErrataPlan := by
  have hlt : minDownErrataGen.tUp < minDownErrataGen.tDn := by simp [minDownErrataGen]
  have hfeas :
      IsGenFeasible { minDownErrataGen with tDn := minDownErrataGen.tUp } minDownErrataPlan := by
    refine ⟨fun t ↦ ?_, fun t ↦ ?_, fun t ↦ ?_, fun t ↦ ?_, fun t ↦ ?_, fun t ↦ ?_,
      fun t h ↦ ?_, fun t h ↦ ?_, fun t ↦ ?_, fun t ↦ ?_, fun t ↦ ?_, fun _ ↦ ?_, fun t h ↦ ?_⟩
    all_goals first
      | (fin_cases t <;> simp only [minDownErrataGen, minDownErrataPlan] at h ⊢ <;>
          first | omega | norm_num)
      | (fin_cases t <;> simp [minDownErrataGen, minDownErrataPlan] <;> norm_num)
      | norm_num [minDownErrataGen, minDownErrataPlan]
  have hnot :
      ¬ IsMinDownWindow minDownErrataGen.tDn minDownErrataPlan.on minDownErrataPlan.shutdown := by
    intro hdown
    have hon2 : minDownErrataPlan.on 2 = 0 :=
      hdown.eq_zero_of_shutDown_eq_one
        (fun t ↦ by fin_cases t <;> norm_num [minDownErrataPlan])
        (fun t ↦ by fin_cases t <;> norm_num [minDownErrataPlan])
        (t₀ := 1) (t := 2) (by norm_num [minDownErrataPlan]) (by decide)
        (by simp [minDownErrataGen])
    norm_num [minDownErrataPlan] at hon2
  exact ⟨hlt, hfeas, hnot, fun hf ↦ hnot hf.2.2.2.2.2.2.2.2.2.1⟩

end ErrataWitness
end Papers.arxiv_2110_12533.UnitCommitment

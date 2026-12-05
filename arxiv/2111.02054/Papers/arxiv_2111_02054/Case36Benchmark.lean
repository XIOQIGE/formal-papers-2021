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

public import Papers.arxiv_2111_02054.ConvexRelaxationMPC
public import Papers.arxiv_2111_02054.ProblemFormulation
public import Papers.arxiv_2111_02054.TotalDifferentialSensitivity
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Tauto

/-!
# Section V 36-Bus and 141-Bus Benchmarks, Discrepancy Counterexamples, and Lemma 3 Refutation

This module formalizes Section V of Shourya Bose and Yu Zhang, *Load Restoration in Islanded
Microgrids: Formulation and Solution Strategies* (`arXiv:2111.02054v4`), under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- **Topology & Counts**: `case36EdgesList`, `case36Lines`, `case36MT`, `case36Droop`, `case36RES`,
  `case36ESS`, `case36Load`, `case36Network`, `case36Network_cardinalities`, `case141BusCounts`.
- **Parameters & Active Trajectory**: `case36Params`, `case36_validSystemParams`,
  `case36ActiveTrajectory`, `case36_isFeasible_activeTrajectory`,
  `case36_activeTrajectory_nontrivial`, `case36_isFeasibleMPC_activeTrajectory`.
- **Smooth Differential Counterexamples**: `td4_literal_counterexample`,
  `td9_literal_counterexample`.
- **Lemma 3 Refutation & Counts**: `lemma3_standing_hypotheses_nonvacuous`,
  `lemma3_disproof_active_case36`, `lemma3_disproof_load_pickup_case36`,
  `case36_sensitivity_overdetermined_counts`.

## Source correspondence (`arXiv:2111.02054v4`, `main.tex`)

- Figure 1, 36-bus MG (`main.tex:876–881, 1006, 1018–1020`) ->
  `case36EdgesList`–`case36Network_cardinalities`
- 141-bus MG & Table II (`\label{tab2}`, `main.tex:985–1004, 1028–1031`) -> `case141BusCounts`
- Table I (`\label{tab1}`, `main.tex:954–983, 1019`) -> `case36Params`, `case36_validSystemParams`
- Active AC DistFlow & MPC (`H = 5`, `main.tex:1012–1019`) -> `case36ActiveTrajectory`–
  `case36_isFeasibleMPC_activeTrajectory`
- Total differential discrepancies & Lemma 3 refutation (`main.tex:835, 853, 864–869, 1200–1212`)
  -> `td4_literal_counterexample`, `td9_literal_counterexample`,
  `lemma3_standing_hypotheses_nonvacuous`, `lemma3_disproof_active_case36`,
  `lemma3_disproof_load_pickup_case36`, `case36_sensitivity_overdetermined_counts`

## Formalization notes

1. Figure 1 (`fig/ieee36.png`) prints label `36` twice (above MT bus `1` and below load bus
   `35`) and omits label `21`; indexing buses in `Fin 36` (`k - 1`) places the top bus above `1`
   at `35` and the leaf below `35` at `20`.
2. `td4_literal_counterexample` and `td9_literal_counterexample` exhibit smooth 1-parameter curves
   through `case36ActiveTrajectory` satisfying exact `DistFlowConstraints` and `DroopConstraints`
   that differentiate to repaired `TD4_ApparentPower` and `TD9_DroopVoltage` while violating
   `TD4_ApparentPowerLiteral` and `TD9_DroopVoltageLiteral`.
3. `lemma3_disproof_active_case36` and `lemma3_disproof_load_pickup_case36` refute Lemma 3 at
   `case36ActiveTrajectory` under both repaired and literal systems, and
   `case36_sensitivity_overdetermined_counts` records the `H = 5` overdetermination deficit `19`.
-/

public section

namespace Papers.arxiv_2111_02054

open scoped BigOperators

/-! ### Section 1: 36-Bus Microgrid Topology (Figure 1) and 141-Bus Counts -/

/-- List of 35 directed edges of the 36-bus islanded microgrid (0-indexed `Fin 36` from
Figure 1, `fig/ieee36.png`, with the leaf below bus `35` indexed as `20`). -/
@[expose] def case36EdgesList : List (Fin 36 × Fin 36) :=
  [ (0, 35), (0, 1), (1, 4), (4, 11), (4, 33), (1, 12), (12, 3), (3, 13), (13, 14),
    (3, 15), (15, 6), (6, 16), (6, 17), (15, 5), (5, 18), (1, 2), (2, 19), (19, 34),
    (34, 21), (34, 20), (2, 22), (22, 8), (8, 23), (8, 7), (7, 24), (7, 25), (25, 26),
    (26, 9), (9, 27), (9, 28), (26, 29), (29, 30), (30, 10), (10, 31), (10, 32) ]

/-- Directed transmission line set $\mathcal{E}$ for the 36-bus microgrid. -/
@[expose] def case36Lines : Finset (Fin 36 × Fin 36) := case36EdgesList.toFinset

/-- Microturbine buses $\mathcal{N}^{\mathrm{MT}} = \{1, 3, 11\}$ (0-indexed `{0, 2, 10}`). -/
@[expose] def case36MT : Finset (Fin 36) := {0, 2, 10}

/-- Droop-controlled generation bus $\mathcal{N}^{\mathrm{droop}} = \{11\}$ (0-indexed `{10}`). -/
@[expose] def case36Droop : Finset (Fin 36) := {10}

/-- Renewable energy source buses $\mathcal{N}^{\mathrm{RES}} = \{8, 15\}$ (0-indexed `{7, 14}`). -/
@[expose] def case36RES : Finset (Fin 36) := {7, 14}

/-- Energy storage system buses $\mathcal{N}^{\mathrm{ESS}} = \{5, 7\}$ (0-indexed `{4, 6}`). -/
@[expose] def case36ESS : Finset (Fin 36) := {4, 6}

/-- Load buses $\mathcal{N}^{\mathrm{L}} = \mathcal{N} \setminus
(\mathcal{N}^{\mathrm{MT}} \cup \mathcal{N}^{\mathrm{RES}} \cup \mathcal{N}^{\mathrm{ESS}})$. -/
@[expose] def case36Load : Finset (Fin 36) := Finset.univ \ (case36MT ∪ case36RES ∪ case36ESS)

private def case36Parent (i : Fin 36) : Fin 36 :=
  match i.1 with
  | 0 => 0 | 1 => 0 | 2 => 1 | 3 => 12 | 4 => 1 | 5 => 15 | 6 => 15 | 7 => 8
  | 8 => 22 | 9 => 26 | 10 => 30 | 11 => 4 | 12 => 1 | 13 => 3 | 14 => 13 | 15 => 3
  | 16 => 6 | 17 => 6 | 18 => 5 | 19 => 2 | 20 => 34 | 21 => 34 | 22 => 2 | 23 => 8
  | 24 => 7 | 25 => 7 | 26 => 25 | 27 => 9 | 28 => 9 | 29 => 26 | 30 => 29 | 31 => 10
  | 32 => 10 | 33 => 4 | 34 => 19 | _ => 0

private def case36Depth (i : Fin 36) : ℕ :=
  match i.1 with
  | 0 => 0 | 1 => 1 | 35 => 1 | 2 => 2 | 4 => 2 | 12 => 2
  | 3 => 3 | 11 => 3 | 19 => 3 | 22 => 3 | 33 => 3 | 8 => 4 | 13 => 4 | 15 => 4 | 34 => 4
  | 5 => 5 | 6 => 5 | 7 => 5 | 14 => 5 | 20 => 5 | 21 => 5 | 23 => 5
  | 16 => 6 | 17 => 6 | 18 => 6 | 24 => 6 | 25 => 6 | 26 => 7 | 9 => 8 | 29 => 8
  | 27 => 9 | 28 => 9 | 30 => 9 | 10 => 10 | 31 => 11 | 32 => 11 | _ => 0

private theorem case36Lines_card : case36Lines.card = 35 := by
  have hNodup : case36EdgesList.Nodup := by decide
  rw [case36Lines, List.toFinset_card_of_nodup hNodup]; rfl

private theorem case36_edge_depth :
    ∀ e ∈ case36Lines, case36Depth e.1 < case36Depth e.2 := by
  have hAll : case36EdgesList.all
      (fun e => decide (case36Depth e.1 < case36Depth e.2)) = true := by decide
  intro e he; rw [case36Lines, List.mem_toFinset] at he
  exact of_decide_eq_true (List.all_eq_true.mp hAll e he)

private theorem case36_no_self_loops : ∀ e ∈ case36Lines, e.1 ≠ e.2 := fun e he heq => by
  have h := case36_edge_depth e he; rw [heq] at h; exact Nat.lt_irrefl _ h

private theorem case36_lines_antisymm :
    ∀ e ∈ case36Lines, (e.2, e.1) ∉ case36Lines := fun e he hrev => by
  have h1 := case36_edge_depth e he; have h2 := case36_edge_depth (e.2, e.1) hrev
  dsimp only at h2; omega

private theorem case36_parent_edge_and_depth :
    ∀ i : Fin 36, i ≠ 0 →
      (case36Parent i, i) ∈ case36Lines ∧ case36Depth (case36Parent i) < case36Depth i := by
  have hAll : (List.finRange 36).all (fun i =>
      if i = 0 then true else decide ((case36Parent i, i) ∈ case36EdgesList ∧
        case36Depth (case36Parent i) < case36Depth i)) = true := by decide
  intro i hi
  have hm := List.all_eq_true.mp hAll i (List.mem_finRange i)
  simp only [hi, ↓reduceIte, decide_eq_true_eq] at hm
  exact ⟨List.mem_toFinset.mpr hm.1, hm.2⟩

private theorem case36_isTree :
    (radialUnderlyingGraph (Finset.univ : Finset (Fin 36)) case36Lines
      case36_no_self_loops).IsTree := by
  let G := radialUnderlyingGraph (Finset.univ : Finset (Fin 36)) case36Lines case36_no_self_loops
  rw [SimpleGraph.isTree_iff_connected_and_card, SimpleGraph.connected_iff_exists_forall_reachable]
  refine ⟨⟨⟨0, Finset.mem_univ 0⟩, ?_⟩, ?_⟩
  · have hReach0 : ∀ n : ℕ, ∀ v : {x : Fin 36 // x ∈ (Finset.univ : Finset (Fin 36))},
        case36Depth v.1 ≤ n → G.Reachable ⟨0, Finset.mem_univ 0⟩ v := by
      intro n; induction n with
      | zero =>
        intro v hv
        have hv0 : v.1 = 0 := by
          by_contra hne; have hlt := (case36_parent_edge_and_depth v.1 hne).2; omega
        have hvEq : v = ⟨0, Finset.mem_univ 0⟩ := Subtype.ext hv0
        rw [hvEq]
      | succ m ih =>
        intro v hv; by_cases hv0 : v.1 = 0
        · have hvEq : v = ⟨0, Finset.mem_univ 0⟩ := Subtype.ext hv0
          rw [hvEq]
        · have hp := case36_parent_edge_and_depth v.1 hv0
          exact (ih ⟨case36Parent v.1, Finset.mem_univ _⟩ (by dsimp only; omega)).trans
            (SimpleGraph.Adj.reachable (Or.inl hp.1))
    intro v
    exact hReach0 (case36Depth v.1) v le_rfl
  · rw [card_radialUnderlyingGraph_edgeSet (Finset.univ : Finset (Fin 36)) case36Lines
      (fun _ _ => ⟨Finset.mem_univ _, Finset.mem_univ _⟩) case36_no_self_loops
      case36_lines_antisymm, case36Lines_card, Nat.card_eq_fintype_card, Fintype.card_coe,
      Finset.card_univ, Fintype.card_fin]

/-- The 36-bus islanded radial microgrid network `case36Network` (`Fin 36`). -/
def case36Network : MicrogridNetwork (Fin 36) where
  buses := Finset.univ
  lines := case36Lines
  loadBuses := case36Load
  mtBuses := case36MT
  resBuses := case36RES
  essBuses := case36ESS
  droopBuses := case36Droop
  lines_sub := fun _ _ => ⟨Finset.mem_univ _, Finset.mem_univ _⟩
  no_self_loops := case36_no_self_loops
  lines_antisymm := case36_lines_antisymm
  disjoint_load_mt := Finset.disjoint_left.mpr fun _ hi h => by
    simp only [case36Load, Finset.mem_sdiff, Finset.mem_union] at hi; exact hi.2 (Or.inl (Or.inl h))
  disjoint_load_res := Finset.disjoint_left.mpr fun _ hi h => by
    simp only [case36Load, Finset.mem_sdiff, Finset.mem_union] at hi; exact hi.2 (Or.inl (Or.inr h))
  disjoint_load_ess := Finset.disjoint_left.mpr fun _ hi h => by
    simp only [case36Load, Finset.mem_sdiff, Finset.mem_union] at hi; exact hi.2 (Or.inr h)
  disjoint_mt_res := by decide
  disjoint_mt_ess := by decide
  disjoint_res_ess := by decide
  bus_partition := by
    ext i; simp only [case36Load, Finset.mem_union, Finset.mem_sdiff, Finset.mem_univ, true_and]
    tauto
  droop_sub := fun _ _ => Finset.mem_univ _
  disjoint_load_droop := Finset.disjoint_left.mpr fun i hi hd => by
    have hmt : i ∈ case36MT := by
      simp only [case36Droop, Finset.mem_singleton] at hd; subst hd; simp [case36MT]
    simp only [case36Load, Finset.mem_sdiff, Finset.mem_union] at hi
    exact hi.2 (Or.inl (Or.inl hmt))
  mtBuses_nonempty := ⟨0, by simp [case36MT]⟩
  loadBuses_nonempty := ⟨1, by simp [case36Load, case36MT, case36RES, case36ESS]⟩
  isTree := case36_isTree

/-- Bus set of `case36Network` is `Finset.univ`. -/
@[simp] theorem case36Network_buses : case36Network.buses = Finset.univ := by rfl
/-- Line set of `case36Network` is `case36Lines`. -/
@[simp] theorem case36Network_lines : case36Network.lines = case36Lines := by rfl
/-- Load bus set of `case36Network` is `case36Load`. -/
@[simp] theorem case36Network_loadBuses : case36Network.loadBuses = case36Load := by rfl
/-- Microturbine bus set of `case36Network` is `case36MT`. -/
@[simp] theorem case36Network_mtBuses : case36Network.mtBuses = case36MT := by rfl
/-- RES bus set of `case36Network` is `case36RES`. -/
@[simp] theorem case36Network_resBuses : case36Network.resBuses = case36RES := by rfl
/-- ESS bus set of `case36Network` is `case36ESS`. -/
@[simp] theorem case36Network_essBuses : case36Network.essBuses = case36ESS := by rfl
/-- Droop bus set of `case36Network` is `case36Droop`. -/
@[simp] theorem case36Network_droopBuses : case36Network.droopBuses = case36Droop := by rfl

/-- Exact cardinalities of the 36-bus radial microgrid topology (`36` buses, `35` lines, `3` MTs
including the droop bus, `1` droop bus, `2` RESs, `2` ESSs, and `29` load buses). -/
theorem case36Network_cardinalities :
    case36Network.buses.card = 36 ∧ case36Network.lines.card = 35 ∧
    case36Network.mtBuses.card = 3 ∧ case36Network.droopBuses.card = 1 ∧
    case36Network.resBuses.card = 2 ∧ case36Network.essBuses.card = 2 ∧
    case36Network.loadBuses.card = 29 := by
  have hB : case36Network.buses.card = 36 := by simp
  have hL : case36Network.lines.card = 35 := case36Lines_card
  have hMT : case36Network.mtBuses.card = 3 := by decide
  have hD : case36Network.droopBuses.card = 1 := by decide
  have hR : case36Network.resBuses.card = 2 := by decide
  have hE : case36Network.essBuses.card = 2 := by decide
  have hPart := case36Network.card_buses_partition
  exact ⟨hB, hL, hMT, hD, hR, hE, by omega⟩

/-- Section V 141-bus microgrid bus counts (`main.tex:1029`) and Table II FNN input/output
dimensions (`[1403, 500, 250, 1630]` with `H = 5`): the text places `7` MTs at
`{3, 51, 56, 77, 91, 123, 138}`, `3` RESs at `{12, 43, 88}`, `6` ESSs at
`{16, 41, 77, 83, 124, 139}` (overlapping at bus `77`), and `2` droop buses at `{56, 91}`;
Table II uses `(nMT, nRES, nESS, nL, nDroop) = (7, 3, 6, 125, 2)` and `H = 5`. -/
theorem case141BusCounts :
    let mtSet : Finset ℕ := {3, 51, 56, 77, 91, 123, 138}
    let resSet : Finset ℕ := {12, 43, 88}
    let essSet : Finset ℕ := {16, 41, 77, 83, 124, 139}
    let droopSet : Finset ℕ := {56, 91}
    let nL : ℕ := 125
    let hMPC : ℕ := 5
    mtSet.card = 7 ∧ resSet.card = 3 ∧ essSet.card = 6 ∧ droopSet.card = 2 ∧
    droopSet ⊆ mtSet ∧ mtSet ∩ essSet = {77} ∧
    mtSet.card + resSet.card + essSet.card + nL = 141 ∧
    (essSet.card + mtSet.card + nL) + hMPC * (2 * nL + resSet.card) = 1403 ∧
    2 * hMPC * (2 * mtSet.card + 2 * resSet.card + 3 * essSet.card + nL) = 1630 ∧
    hMPC * (essSet.card + 2 * droopSet.card) - 1 = 49 := by
  intro mtSet resSet essSet droopSet nL hMPC
  have hMT : mtSet.card = 7 := by simp [mtSet]
  have hR : resSet.card = 3 := by simp [resSet]
  have hE : essSet.card = 6 := by simp [essSet]
  have hD : droopSet.card = 2 := by simp [droopSet]
  have hSub : droopSet ⊆ mtSet := fun x hx => by simp [droopSet, mtSet] at hx ⊢; tauto
  have hInter : mtSet ∩ essSet = {77} := by
    ext x; simp only [mtSet, essSet, Finset.mem_inter, Finset.mem_insert,
      Finset.mem_singleton]; omega
  refine ⟨hMT, hR, hE, hD, hSub, hInter, by omega, by omega, by omega, by omega⟩

/-! ### Section 2: Table I Parameters and Active AC DistFlow Trajectory on `case36` -/

/-- Table I and Section V physical system parameters for the 36-bus microgrid. -/
noncomputable def case36Params : SystemParams (Fin 36) where
  T := 24
  deltaT := 1
  CL := fun _ _ p => -p
  CMT := fun _ _ p => -(3 / 4 : ℝ) * p
  z := fun _ => ⟨1 / 1000, 1 / 1000⟩
  vMin := 95 / 100
  vMax := 105 / 100
  lMax := fun _ => 10
  pMTMin := fun _ => 0
  pMTMax := fun _ => 250
  pMTRampDown := -30
  pMTRampUp := 25
  tau := fun _ => 9 / 10
  initFuel := fun _ => 930
  pChMax := fun _ => 25
  pDisMax := fun _ => 25
  socMin := fun _ => 30
  socMax := fun _ => 900
  socInit := fun _ => 665
  etaCh := fun _ => 9 / 10
  etaDis := fun _ => 9 / 10
  pRESForecast := fun _ _ => 1
  qMax := fun i => if i ∈ case36RES then 70 else 35
  omegaStar := fun _ => 60
  vStar := fun _ => 99401 / 100000
  pStar := fun _ => 0
  qStar := fun _ => 0
  kP := 1 / 100
  kQ := 1 / 100
  omegaMin := 59
  omegaMax := 61
  pLoadForecast := fun i _ => if i = 1 then 399 / 200 else 1
  qLoadForecast := fun i _ => if i = 1 then 199 / 200 else 0
  epsilon := 2 / 100

/-- Time horizon of `case36Params` is $T = 24$. -/
@[simp] theorem case36Params_T : case36Params.T = 24 := by rfl
/-- Line resistance of `case36Params`. -/
theorem case36Params_r (e : Fin 36 × Fin 36) : case36Params.r e = 1 / 1000 := by rfl
/-- Line reactance of `case36Params`. -/
theorem case36Params_x (e : Fin 36 × Fin 36) : case36Params.x e = 1 / 1000 := by rfl
/-- Active load forecast of `case36Params`. -/
@[simp] theorem case36Params_pLoadForecast (i : Fin 36) (t : ℕ) :
    case36Params.pLoadForecast i t = if i = 1 then 399 / 200 else 1 := by rfl
/-- Reactive load forecast of `case36Params`. -/
@[simp] theorem case36Params_qLoadForecast (i : Fin 36) (t : ℕ) :
    case36Params.qLoadForecast i t = if i = 1 then 199 / 200 else 0 := by rfl

private theorem concaveOn_neg_mul (c : ℝ) : ConcaveOn ℝ Set.univ (fun p : ℝ => -c * p) :=
  ⟨convex_univ, fun _ _ _ _ _ _ _ _ _ => by simp only [smul_eq_mul]; ring_nf; rfl⟩

/-- `case36Params` satisfies all standing well-posedness assumptions `ValidSystemParams`. -/
theorem case36_validSystemParams : ValidSystemParams case36Network case36Params where
  one_le_T := by decide
  deltaT_pos := by norm_num [case36Params]
  CL_concave := fun _ _ _ _ => by simpa [case36Params] using concaveOn_neg_mul 1
  CMT_concave := fun _ _ _ _ => by simpa [case36Params] using concaveOn_neg_mul (3 / 4)
  vMin_nonneg := by norm_num [case36Params]
  vMin_le_vMax := by norm_num [case36Params]
  lMax_nonneg := fun _ _ => by norm_num [case36Params]
  pMT_bounds := fun _ _ => by norm_num [case36Params]
  tau_nonneg := fun _ _ => by norm_num [case36Params]
  initFuel_nonneg := fun _ _ => by norm_num [case36Params]
  pChMax_nonneg := fun _ _ => by norm_num [case36Params]
  pDisMax_nonneg := fun _ _ => by norm_num [case36Params]
  socInit_bounds := fun _ _ => by norm_num [case36Params]
  etaCh_bounds := fun _ _ => by norm_num [case36Params]
  etaDis_bounds := fun _ _ => by norm_num [case36Params]
  qMax_nonneg := fun i _ => by dsimp [case36Params]; split_ifs <;> norm_num
  vStar_nonneg := fun _ _ => by norm_num [case36Params]
  omega_bounds := by norm_num [case36Params]
  epsilon_nonneg := by norm_num [case36Params]

/-- Active load-restoring AC DistFlow trajectory on `case36Network` with MT injection
`s 0 t = ⟨2, 1⟩`, branch flow `SLine (0, 1) t = ⟨2, 1⟩`, `lLine (0, 1) t = 5`, load pickup
`rho 1 t = 1`, and voltages `1` on `{0, 35}` and `99401 / 100000` on `j ∉ {0, 35}`. -/
noncomputable def case36ActiveTrajectory : DecisionTrajectory (Fin 36) where
  s i _ := if i = 0 then ⟨2, 1⟩ else if i = 1 then ⟨-399 / 200, -199 / 200⟩ else 0
  v i _ := if i = 0 ∨ i = 35 then 1 else 99401 / 100000
  SLine e _ := if e = (0, 1) then ⟨2, 1⟩ else 0
  lLine e _ := if e = (0, 1) then 5 else 0
  fuel i t := 930 - (t : ℝ) * (9 / 10) * (if i = 0 then 2 else 0)
  soc _ _ := 665
  pCh _ _ := 0
  pDis _ _ := 0
  kappa _ _ := 1
  rho i _ := if i = 1 then 1 else 0
  omega _ := 60

/-- Nodal complex power injections of `case36ActiveTrajectory`. -/
@[simp] theorem case36ActiveTrajectory_s (i : Fin 36) (t : ℕ) :
    case36ActiveTrajectory.s i t =
      if i = 0 then ⟨2, 1⟩ else if i = 1 then ⟨-399 / 200, -199 / 200⟩ else 0 := by rfl
/-- Nodal squared voltages of `case36ActiveTrajectory`. -/
@[simp] theorem case36ActiveTrajectory_v (i : Fin 36) (t : ℕ) :
    case36ActiveTrajectory.v i t = if i = 0 ∨ i = 35 then 1 else 99401 / 100000 := by rfl
/-- Branch sending-end complex power flows of `case36ActiveTrajectory`. -/
@[simp] theorem case36ActiveTrajectory_SLine (e : Fin 36 × Fin 36) (t : ℕ) :
    case36ActiveTrajectory.SLine e t = if e = (0, 1) then ⟨2, 1⟩ else 0 := by rfl
/-- Branch squared current magnitudes of `case36ActiveTrajectory`. -/
@[simp] theorem case36ActiveTrajectory_lLine (e : Fin 36 × Fin 36) (t : ℕ) :
    case36ActiveTrajectory.lLine e t = if e = (0, 1) then 5 else 0 := by rfl

private theorem case36_edge_endpoints (e : Fin 36 × Fin 36) (he : e ∈ case36Lines) :
    (e = (0, 1) ∨ e = (0, 35)) ∨ (e.1 ≠ 0 ∧ e.1 ≠ 35 ∧ e.2 ≠ 0 ∧ e.2 ≠ 35) := by
  have hAll : case36EdgesList.all (fun x => decide ((x = (0, 1) ∨ x = (0, 35)) ∨
      (x.1 ≠ 0 ∧ x.1 ≠ 35 ∧ x.2 ≠ 0 ∧ x.2 ≠ 35))) = true := by decide
  rw [case36Lines, List.mem_toFinset] at he
  exact of_decide_eq_true (List.all_eq_true.mp hAll e he)

private theorem case36_depth_zero_eq : ∀ i : Fin 36, case36Depth i = 0 → i = 0 := by
  have hAll : (List.finRange 36).all (fun i => decide (case36Depth i = 0 → i = 0)) = true := by
    decide
  intro i hi; exact (of_decide_eq_true (List.all_eq_true.mp hAll i (List.mem_finRange i))) hi

private theorem case36_inNeighbors_zero : case36Network.inNeighbors 0 = ∅ := by
  refine Finset.eq_empty_iff_forall_notMem.mpr fun i hi => ?_
  rw [case36Network.mem_inNeighbors] at hi
  have h := case36_edge_depth (i, 0) hi
  dsimp only at h
  have h0 : case36Depth 0 = 0 := rfl
  omega

private theorem case36_inNeighbors_one : case36Network.inNeighbors 1 = {0} := by
  ext i; rw [case36Network.mem_inNeighbors, Finset.mem_singleton]
  refine ⟨fun hi => ?_, fun hi => ?_⟩
  · have h := case36_edge_depth (i, 1) hi
    dsimp only at h
    have h1 : case36Depth 1 = 1 := rfl
    exact case36_depth_zero_eq i (by omega)
  · subst hi; rw [case36Network_lines, case36Lines, List.mem_toFinset]; decide

private theorem case36_outNeighbor_one_mem : (1 : Fin 36) ∈ case36Network.outNeighbors 0 := by
  rw [case36Network.mem_outNeighbors, case36Network_lines, case36Lines, List.mem_toFinset]; decide

private theorem case36_line01_mem : ((0 : Fin 36), (1 : Fin 36)) ∈ case36Network.lines :=
  case36Network.mem_outNeighbors.mp case36_outNeighbor_one_mem

private theorem case36_not01_ess {i : Fin 36} (hi : i ∈ case36Network.essBuses) :
    i ≠ 0 ∧ i ≠ 1 := by
  simp only [case36Network_essBuses, case36ESS, Finset.mem_insert, Finset.mem_singleton] at hi
  rcases hi with rfl | rfl <;> exact ⟨by decide, by decide⟩

private theorem case36_not01_res {i : Fin 36} (hi : i ∈ case36Network.resBuses) :
    i ≠ 0 ∧ i ≠ 1 := by
  simp only [case36Network_resBuses, case36RES, Finset.mem_insert, Finset.mem_singleton] at hi
  rcases hi with rfl | rfl <;> exact ⟨by decide, by decide⟩

private theorem case36_not1_mt {i : Fin 36} (hi : i ∈ case36Network.mtBuses) : i ≠ 1 := by
  simp only [case36Network_mtBuses, case36MT, Finset.mem_insert, Finset.mem_singleton] at hi
  rcases hi with rfl | rfl | rfl <;> decide

private theorem case36_not0_load {i : Fin 36} (hi : i ∈ case36Network.loadBuses) : i ≠ 0 := by
  intro h0; subst h0; simp [case36Load, case36MT] at hi

private theorem dt_ext {Bus : Type*} {X Y : DecisionTrajectory Bus}
    (hs : X.s = Y.s) (hv : X.v = Y.v) (hS : X.SLine = Y.SLine) (hl : X.lLine = Y.lLine)
    (hf : X.fuel = Y.fuel) (hsoc : X.soc = Y.soc) (hc : X.pCh = Y.pCh) (hd : X.pDis = Y.pDis)
    (hk : X.kappa = Y.kappa) (hr : X.rho = Y.rho) (ho : X.omega = Y.omega) : X = Y := by
  cases X; cases Y; simp_all

private theorem case36_distFlow_of_fields (X : DecisionTrajectory (Fin 36))
    (s01 : ℂ) (l01 v0 vOther : ℝ)
    (hs : ∀ i t, X.s i t = if i = 0 then s01
      else if i = 1 then -(s01 - (⟨1 / 1000, 1 / 1000⟩ : ℂ) * (l01 : ℂ)) else 0)
    (hv : ∀ i t, X.v i t = if i = 0 ∨ i = 35 then v0 else vOther)
    (hS : ∀ e t, X.SLine e t = if e = (0, 1) then s01 else 0)
    (hl : ∀ e t, X.lLine e t = if e = (0, 1) then l01 else 0)
    (hApp : v0 * l01 = Complex.normSq s01)
    (hDrop : vOther = v0 - 2 * (starRingEnd ℂ ⟨1 / 1000, 1 / 1000⟩ * s01).re +
      Complex.normSq (⟨1 / 1000, 1 / 1000⟩ : ℂ) * l01) :
    DistFlowConstraints case36Network case36Params X := by
  refine ⟨?_, ?_, ?_⟩
  · intro t _ j _
    by_cases hj0 : j = 0
    · subst hj0
      have hout : ∑ m ∈ case36Network.outNeighbors 0, X.SLine (0, m) t = s01 := by
        rw [Finset.sum_eq_single 1]
        · simp [hS]
        · intro m _ hm; simp [hS, hm]
        · intro h1; exact absurd case36_outNeighbor_one_mem h1
      rw [case36_inNeighbors_zero, Finset.sum_empty, hout, sub_zero, hs]; simp
    · by_cases hj1 : j = 1
      · subst hj1
        have hout : ∑ m ∈ case36Network.outNeighbors 1, X.SLine (1, m) t = 0 :=
          Finset.sum_eq_zero fun m _ => by simp [hS, hj0]
        rw [hout, case36_inNeighbors_one, Finset.sum_singleton, hs, hS, hl]; simp [case36Params]
      · have hout : ∑ m ∈ case36Network.outNeighbors j, X.SLine (j, m) t = 0 :=
          Finset.sum_eq_zero fun m _ => by simp [hS, hj0]
        have hin : ∑ i ∈ case36Network.inNeighbors j,
            (X.SLine (i, j) t - case36Params.z (i, j) * (X.lLine (i, j) t : ℂ)) = 0 :=
          Finset.sum_eq_zero fun i _ => by simp [hS, hl, hj1]
        rw [hout, hin, sub_zero, hs]; simp [hj0, hj1]
  · intro t _ e he
    rcases case36_edge_endpoints e he with (rfl | rfl) | ⟨h1, h2, h3, h4⟩
    · simpa [hv, hS, hl, case36Params] using hDrop
    · simp [hv, hS, hl]
    · have hne : e ≠ (0, 1) := fun h => h1 (congrArg Prod.fst h)
      simp [hv, hS, hl, h1, h2, h3, h4, hne]
  · intro t _ e he
    rcases case36_edge_endpoints e he with (rfl | rfl) | ⟨h1, h2, _, _⟩
    · simpa [hv, hS, hl] using hApp
    · simp [hv, hS, hl]
    · have hne : e ≠ (0, 1) := fun h => h1 (congrArg Prod.fst h)
      simp [hv, hS, hl, h1, h2, hne]

/-- `case36ActiveTrajectory` is feasible for the full nonlinear multi-period AC load restoration
problem `IsFeasibleLoadRestoration`. -/
theorem case36_isFeasible_activeTrajectory :
    IsFeasibleLoadRestoration case36Network case36Params case36ActiveTrajectory := by
  have hDF := case36_distFlow_of_fields case36ActiveTrajectory ⟨2, 1⟩ 5 1 (99401 / 100000)
    (fun i t => by dsimp [case36ActiveTrajectory]; split_ifs <;> norm_num [Complex.ext_iff])
    (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)
    (by simp [Complex.normSq]; norm_num) (by simp [Complex.normSq, Complex.mul_re]; norm_num)
  refine ⟨hDF, ?_, ?_, ?_, ⟨?_, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ⟨?_, ?_⟩⟩
  · intro t _ i _; simp only [case36ActiveTrajectory_v, case36Params]; split_ifs <;> norm_num
  · intro t _ e _; simp only [case36ActiveTrajectory_lLine, case36Params]; split_ifs <;> norm_num
  · intro t _ i hi
    have hi1 := case36_not1_mt hi
    simp only [case36ActiveTrajectory_s, case36Params, hi1, ↓reduceIte]; split_ifs <;> norm_num
  · intro i hi t _ _
    have hi1 := case36_not1_mt hi
    simp only [case36ActiveTrajectory_s, case36Params, hi1, ↓reduceIte]; split_ifs <;> norm_num
  · intro i hi _
    have hi1 := case36_not1_mt hi
    simp only [case36ActiveTrajectory_s, case36Params, hi1, ↓reduceIte]; split_ifs <;> norm_num
  · intro i hi
    have hi1 := case36_not1_mt hi
    dsimp [case36ActiveTrajectory, case36Params]
    have hcard : (timeHorizon 24).card = 24 := card_timeHorizon 24
    simp only [hi1, ↓reduceIte]; split_ifs <;> simp [hcard]; norm_num
  · intro i hi
    have hi1 := case36_not1_mt hi
    dsimp [case36ActiveTrajectory, case36Params]
    refine ⟨by simp, fun t ht => ?_, by split_ifs <;> norm_num⟩
    have ht1 : 1 ≤ t := (mem_timeHorizon.mp ht).1
    have hcast : ((t : ℕ) : ℝ) = ((t - 1 : ℕ) : ℝ) + ((1 : ℕ) : ℝ) := by
      rw [← Nat.cast_add, Nat.sub_add_cancel ht1]
    simp only [hi1, ↓reduceIte]; split_ifs
    · rw [hcast]; simp; ring
    · simp
  · intro t _ i _; dsimp [case36ActiveTrajectory, case36Params]; norm_num
  · intro t _ i hi
    rcases case36_not01_ess hi with ⟨h0, h1⟩; dsimp [case36ActiveTrajectory]; simp [h0, h1]
  · intro i _; dsimp [case36ActiveTrajectory, case36Params]
    refine ⟨rfl, fun _ _ => by ring, fun _ _ => by norm_num⟩
  · intro t _ i hi
    rcases case36_not01_res hi with ⟨h0, h1⟩
    dsimp [case36ActiveTrajectory, case36Params]; simp [h0, h1]
  · intro t _ i _; dsimp [case36ActiveTrajectory, case36Params]; split_ifs <;> norm_num
  · intro t _
    refine ⟨fun i hi => ?_, by norm_num [case36ActiveTrajectory, case36Params],
      by norm_num [case36ActiveTrajectory, case36Params]⟩
    have hi10 : i = 10 := by
      rw [case36Network_droopBuses, case36Droop, Finset.mem_singleton] at hi; exact hi
    subst hi10; simp [case36ActiveTrajectory, case36Params]
  · intro t _ i hi
    have hi0 := case36_not0_load hi
    dsimp [case36ActiveTrajectory, case36Params]; split_ifs with hi1 <;> norm_num [hi0, hi1]
  · intro i _ t _ _; dsimp [case36ActiveTrajectory, case36Params]; split_ifs <;> norm_num

/-- Non-triviality of `case36ActiveTrajectory`: strictly positive current on line `(0, 1)`,
strict voltage drop `v 1 < v 0`, positive load pickup `rho 1 t = 1`, and strictly positive
step and full-horizon objectives. -/
theorem case36_activeTrajectory_nontrivial :
    (∀ t ∈ timeHorizon case36Params.T,
      0 < case36ActiveTrajectory.lLine (0, 1) t ∧
      case36ActiveTrajectory.v 1 t < case36ActiveTrajectory.v 0 t ∧
      0 < case36ActiveTrajectory.rho 1 t ∧
      0 < stepObjective case36Network case36Params case36ActiveTrajectory t) ∧
    0 < objective case36Network case36Params case36ActiveTrajectory := by
  have hStep : ∀ t ∈ timeHorizon case36Params.T,
      stepObjective case36Network case36Params case36ActiveTrajectory t = 99 / 200 := by
    intro t _; rw [stepObjective_def]
    have hL : ∑ i ∈ case36Network.loadBuses,
        case36Params.CL i t (case36ActiveTrajectory.s i t).re = 399 / 200 := by
      rw [Finset.sum_eq_single 1]
      · dsimp [case36Params, case36ActiveTrajectory]; norm_num
      · intro i hi hne
        have hi0 := case36_not0_load hi
        dsimp [case36Params, case36ActiveTrajectory]; simp [hi0, hne]
      · intro h1; exact absurd (by decide : (1 : Fin 36) ∈ case36Network.loadBuses) h1
    have hMT : ∑ i ∈ case36Network.mtBuses,
        case36Params.CMT i t (case36ActiveTrajectory.s i t).re = -(3 / 2) := by
      rw [Finset.sum_eq_single 0]
      · dsimp [case36Params, case36ActiveTrajectory]; norm_num
      · intro i hi hne
        have hi1 := case36_not1_mt hi
        dsimp [case36Params, case36ActiveTrajectory]; simp [hne, hi1]
      · intro h0; exact absurd (by decide : (0 : Fin 36) ∈ case36Network.mtBuses) h0
    rw [hL, hMT]; norm_num
  refine ⟨fun t ht => ⟨by norm_num, by norm_num, by norm_num [case36ActiveTrajectory], ?_⟩, ?_⟩
  · rw [hStep t ht]; norm_num
  · rw [objective_def, Finset.sum_congr rfl hStep, Finset.sum_const, card_timeHorizon,
      case36Params_T, nsmul_eq_mul]; norm_num

/-- `case36ActiveTrajectory` is feasible for the Section V `H = 5` convex-relaxed MPC
subproblem `IsFeasibleMPCSubproblem`. -/
theorem case36_isFeasibleMPC_activeTrajectory :
    IsFeasibleMPCSubproblem case36Network case36Params 1 5
      case36ActiveTrajectory case36ActiveTrajectory :=
  isFeasibleMPCSubproblem_of_loadRestoration
    (by intro k hk; rw [mem_mpcHorizon] at hk; rw [mem_timeHorizon, case36Params_T]; omega)
    (fun _ _ => by norm_num [case36Params])
    (fun _ _ => by norm_num [case36Params])
    (fun _ i _ => by dsimp [case36ActiveTrajectory]; split_ifs <;> norm_num)
    case36_isFeasible_activeTrajectory

/-! ### Section 3: Smooth Counterexamples to Literal Total-Differential Equations -/

private noncomputable def td4Curve (s : ℝ) : DecisionTrajectory (Fin 36) where
  s i t := if i = 1 then -(⟨2, 1⟩ - (⟨1 / 1000, 1 / 1000⟩ : ℂ) * ((5 / (1 + s) : ℝ) : ℂ))
    else case36ActiveTrajectory.s i t
  v i _ := if i = 0 ∨ i = 35 then 1 + s else 1 + s - 3 / 500 + (1 / 100000) / (1 + s)
  SLine := case36ActiveTrajectory.SLine
  lLine e t := if e = (0, 1) then 5 / (1 + s) else case36ActiveTrajectory.lLine e t
  fuel := case36ActiveTrajectory.fuel; soc := case36ActiveTrajectory.soc
  pCh := case36ActiveTrajectory.pCh; pDis := case36ActiveTrajectory.pDis
  kappa := case36ActiveTrajectory.kappa; rho := case36ActiveTrajectory.rho
  omega := case36ActiveTrajectory.omega

private noncomputable def td4Diff : TotalDifferential (Fin 36) where
  dP i _ := if i = 1 then -(1 / 200) else 0; dQ i _ := if i = 1 then -(1 / 200) else 0
  dv i _ := if i = 0 ∨ i = 35 then 1 else 99999 / 100000
  dPLine _ _ := 0; dQLine _ _ := 0; dlLine e _ := if e = (0, 1) then -5 else 0
  dPCh _ _ := 0; dPDis _ _ := 0; dSoC _ _ := 0; dFuel _ _ := 0
  dRho _ _ := 0; dKappa _ _ := 0; dOmega _ := 0

private theorem hasDerivAt_five_div_one_add : HasDerivAt (fun s : ℝ => 5 / (1 + s)) (-5) 0 := by
  have h1 : HasDerivAt (fun s : ℝ => 1 + s) 1 0 := (hasDerivAt_id' (0 : ℝ)).const_add 1
  have hinv := (h1.inv (by norm_num)).const_mul (5 : ℝ)
  exact (hinv.congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun s => by simp [div_eq_mul_inv, mul_comm])).congr_deriv
    (by norm_num)

/-- **Counterexample to literal Eq. (21c) (`\label{eq:TD4}`, `TD4_ApparentPowerLiteral`)**: smooth
1-parameter AC DistFlow curve `td4Curve` through `case36ActiveTrajectory` satisfying exact
`DistFlowConstraints` for `s > -1 / 2`, differentiating to `TD1`–`TD3` and repaired
`TD4_ApparentPower`, while violating `TD4_ApparentPowerLiteral`. -/
theorem td4_literal_counterexample :
    ∃ X : ℝ → DecisionTrajectory (Fin 36), ∃ d : TotalDifferential (Fin 36),
      X 0 = case36ActiveTrajectory ∧
      (∀ s : ℝ, -1 / 2 < s → DistFlowConstraints case36Network case36Params (X s)) ∧
      (∀ t ∈ timeHorizon case36Params.T, ∀ i ∈ case36Network.buses,
        HasDerivAt (fun s => (X s).v i t) (d.dv i t) 0 ∧
        HasDerivAt (fun s => ((X s).s i t).re) (d.dP i t) 0 ∧
        HasDerivAt (fun s => ((X s).s i t).im) (d.dQ i t) 0) ∧
      (∀ t ∈ timeHorizon case36Params.T, ∀ e ∈ case36Network.lines,
        HasDerivAt (fun s => (X s).lLine e t) (d.dlLine e t) 0 ∧
        HasDerivAt (fun s => (X s).pLine e t) (d.dPLine e t) 0 ∧
        HasDerivAt (fun s => (X s).qLine e t) (d.dQLine e t) 0) ∧
      TD1_ActiveBalance case36Network case36Params (timeHorizon case36Params.T) d ∧
      TD2_ReactiveBalance case36Network case36Params (timeHorizon case36Params.T) d ∧
      TD3_VoltageDrop case36Network case36Params (timeHorizon case36Params.T) d ∧
      TD4_ApparentPower case36Network (X 0) (timeHorizon case36Params.T) d ∧
      ¬ TD4_ApparentPowerLiteral case36Network (X 0) (timeHorizon case36Params.T) d := by
  refine ⟨td4Curve, td4Diff, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · apply dt_ext
    · ext i t; dsimp [td4Curve, case36ActiveTrajectory]
      split_ifs with h1 h0
      · exfalso; subst h1; exact absurd h0 (by decide)
      · apply Complex.ext <;> norm_num
      all_goals rfl
    · ext i t; dsimp [td4Curve, case36ActiveTrajectory]; split_ifs <;> norm_num
    · rfl
    · ext e t; dsimp [td4Curve, case36ActiveTrajectory]; split_ifs <;> norm_num
    all_goals rfl
  · intro s hs
    have hs1 : 1 + s ≠ 0 := by linarith
    refine case36_distFlow_of_fields (td4Curve s) ⟨2, 1⟩ (5 / (1 + s)) (1 + s)
      (1 + s - 3 / 500 + (1 / 100000) / (1 + s)) ?_ (fun _ _ => rfl) (fun _ _ => rfl) ?_ ?_ ?_
    · intro i t; dsimp [td4Curve, case36ActiveTrajectory]
      split_ifs with h0 h1
      · exfalso; subst h0; exact absurd h1 (by decide)
      · rfl
      · rfl
      · rfl
    · intro e t; dsimp [td4Curve, case36ActiveTrajectory]; split_ifs <;> rfl
    · simp [Complex.normSq]; field_simp [hs1]; norm_num
    · simp [Complex.normSq, Complex.mul_re]; ring
  · intro t _ i _
    refine ⟨?_, ?_, ?_⟩
    · dsimp [td4Curve, td4Diff]; split_ifs
      · simpa using (hasDerivAt_id' (0 : ℝ)).const_add 1
      · have h1 : HasDerivAt (fun s : ℝ => 1 + s) 1 0 := (hasDerivAt_id' (0 : ℝ)).const_add 1
        have hcomb :=
          (h1.sub_const (3 / 500 : ℝ)).add ((h1.inv (by norm_num)).const_mul (1 / 100000))
        exact (hcomb.congr_of_eventuallyEq
          (Filter.Eventually.of_forall fun s => by simp [div_eq_mul_inv, mul_comm])).congr_deriv
          (by norm_num)
    · dsimp [td4Curve, td4Diff]; split_ifs
      · have hRe : (fun s : ℝ =>
            (-(⟨2, 1⟩ - (⟨1 / 1000, 1 / 1000⟩ : ℂ) * ((5 / (1 + s) : ℝ) : ℂ))).re) =
            fun s : ℝ => -2 + (1 / 1000 : ℝ) * (5 / (1 + s)) := by
          ext s; rw [Complex.neg_re, Complex.sub_re, Complex.mul_re,
            Complex.ofReal_re, Complex.ofReal_im]; ring
        rw [hRe]
        exact ((hasDerivAt_five_div_one_add.const_mul (1 / 1000 : ℝ)).const_add (-2)).congr_deriv
          (by norm_num)
      · exact hasDerivAt_const (0 : ℝ) _
    · dsimp [td4Curve, td4Diff]; split_ifs
      · have hIm : (fun s : ℝ =>
            (-(⟨2, 1⟩ - (⟨1 / 1000, 1 / 1000⟩ : ℂ) * ((5 / (1 + s) : ℝ) : ℂ))).im) =
            fun s : ℝ => -1 + (1 / 1000 : ℝ) * (5 / (1 + s)) := by
          ext s; rw [Complex.neg_im, Complex.sub_im, Complex.mul_im,
            Complex.ofReal_re, Complex.ofReal_im]; ring
        rw [hIm]
        exact ((hasDerivAt_five_div_one_add.const_mul (1 / 1000 : ℝ)).const_add (-1)).congr_deriv
          (by norm_num)
      · exact hasDerivAt_const (0 : ℝ) _
  · intro t _ e _
    refine ⟨?_, ?_, ?_⟩
    · dsimp [td4Curve, td4Diff]; split_ifs
      · exact hasDerivAt_five_div_one_add
      · exact hasDerivAt_const (0 : ℝ) (case36ActiveTrajectory.lLine e t)
    · simpa [td4Curve, td4Diff, DecisionTrajectory.pLine_apply] using
        hasDerivAt_const (0 : ℝ) (case36ActiveTrajectory.pLine e t)
    · simpa [td4Curve, td4Diff, DecisionTrajectory.qLine_apply] using
        hasDerivAt_const (0 : ℝ) (case36ActiveTrajectory.qLine e t)
  · intro t _ j _; by_cases hj1 : j = 1
    · subst hj1; rw [case36_inNeighbors_one, Finset.sum_singleton]
      have hout : ∑ m ∈ case36Network.outNeighbors 1, td4Diff.dPLine (1, m) t = 0 :=
        Finset.sum_eq_zero fun _ _ => rfl
      rw [hout]; simp [td4Diff, case36Params]; norm_num
    · have hout : ∑ m ∈ case36Network.outNeighbors j, td4Diff.dPLine (j, m) t = 0 :=
        Finset.sum_eq_zero fun _ _ => rfl
      have hin : ∑ i ∈ case36Network.inNeighbors j,
          (td4Diff.dPLine (i, j) t - case36Params.r (i, j) * td4Diff.dlLine (i, j) t) = 0 :=
        Finset.sum_eq_zero fun i _ => by simp [td4Diff, hj1]
      rw [hout, hin, sub_zero]; simp [td4Diff, hj1]
  · intro t _ j _; by_cases hj1 : j = 1
    · subst hj1; rw [case36_inNeighbors_one, Finset.sum_singleton]
      have hout : ∑ m ∈ case36Network.outNeighbors 1, td4Diff.dQLine (1, m) t = 0 :=
        Finset.sum_eq_zero fun _ _ => rfl
      rw [hout]; simp [td4Diff, case36Params]; norm_num
    · have hout : ∑ m ∈ case36Network.outNeighbors j, td4Diff.dQLine (j, m) t = 0 :=
        Finset.sum_eq_zero fun _ _ => rfl
      have hin : ∑ i ∈ case36Network.inNeighbors j,
          (td4Diff.dQLine (i, j) t - case36Params.x (i, j) * td4Diff.dlLine (i, j) t) = 0 :=
        Finset.sum_eq_zero fun i _ => by simp [td4Diff, hj1]
      rw [hout, hin, sub_zero]; simp [td4Diff, hj1]
  · intro t _ e he
    rcases case36_edge_endpoints e he with (rfl | rfl) | ⟨h1, h2, h3, h4⟩
    · simp [td4Diff, case36Params]; norm_num
    · simp [td4Diff]
    · have hne : e ≠ (0, 1) := fun h => h1 (congrArg Prod.fst h)
      simp [td4Diff, h1, h2, h3, h4, hne]
  · intro t _ e he
    rcases case36_edge_endpoints e he with (rfl | rfl) | ⟨h1, h2, _, _⟩
    · simp [td4Curve, td4Diff]
    · simp [td4Curve, td4Diff]
    · have hne : e ≠ (0, 1) := fun h => h1 (congrArg Prod.fst h)
      simp [td4Curve, td4Diff, h1, h2, hne]
  · intro hLit
    have h01 := hLit 1 (one_mem_timeHorizon case36_validSystemParams.one_le_T) (0, 1)
      case36_line01_mem
    simp [td4Curve, td4Diff] at h01; norm_num at h01

private noncomputable def td9Curve (s : ℝ) : DecisionTrajectory (Fin 36) where
  s i t := if i = 10 then ⟨0, s⟩ else case36ActiveTrajectory.s i t
  v i t := if i = 10 then (Real.sqrt (99401 / 100000) - (1 / 100) * s) ^ 2
    else case36ActiveTrajectory.v i t
  SLine := case36ActiveTrajectory.SLine; lLine := case36ActiveTrajectory.lLine
  fuel := case36ActiveTrajectory.fuel; soc := case36ActiveTrajectory.soc
  pCh := case36ActiveTrajectory.pCh; pDis := case36ActiveTrajectory.pDis
  kappa := case36ActiveTrajectory.kappa; rho := case36ActiveTrajectory.rho
  omega := case36ActiveTrajectory.omega

private noncomputable def td9Diff : TotalDifferential (Fin 36) where
  dP _ _ := 0; dQ i _ := if i = 10 then 1 else 0
  dv i _ := if i = 10 then -(1 / 50) * Real.sqrt (99401 / 100000) else 0
  dPLine _ _ := 0; dQLine _ _ := 0; dlLine _ _ := 0; dPCh _ _ := 0
  dPDis _ _ := 0; dSoC _ _ := 0; dFuel _ _ := 0; dRho _ _ := 0; dKappa _ _ := 0; dOmega _ := 0

/-- **Counterexample to literal Eq. (21k) (`\label{eq:TD9}`, `TD9_DroopVoltageLiteral`)**: smooth
1-parameter droop curve `td9Curve` through `case36ActiveTrajectory` satisfying `DroopConstraints`
for `s ∈ Set.Icc (-1) 1`, differentiating to `TD8_DroopFreq` and repaired `TD9_DroopVoltage`, while
violating `TD9_DroopVoltageLiteral`. -/
theorem td9_literal_counterexample :
    ∃ X : ℝ → DecisionTrajectory (Fin 36), ∃ d : TotalDifferential (Fin 36),
      X 0 = case36ActiveTrajectory ∧
      (∀ s ∈ Set.Icc (-1 : ℝ) 1, DroopConstraints case36Network case36Params (X s)) ∧
      (∀ t ∈ timeHorizon case36Params.T, ∀ i ∈ case36Network.droopBuses,
        HasDerivAt (fun s => (X s).v i t) (d.dv i t) 0 ∧
        HasDerivAt (fun s => ((X s).s i t).re) (d.dP i t) 0 ∧
        HasDerivAt (fun s => ((X s).s i t).im) (d.dQ i t) 0) ∧
      TD8_DroopFreq case36Network case36Params (timeHorizon case36Params.T) d ∧
      TD9_DroopVoltage case36Network case36Params (X 0) (timeHorizon case36Params.T) d ∧
      ¬ TD9_DroopVoltageLiteral case36Network case36Params (X 0)
        (timeHorizon case36Params.T) d := by
  have hSqrtPos : 0 < Real.sqrt (99401 / 100000) := Real.sqrt_pos.mpr (by norm_num)
  have hSqrtNe : Real.sqrt (99401 / 100000) ≠ 0 := ne_of_gt hSqrtPos
  refine ⟨td9Curve, td9Diff, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · apply dt_ext
    · ext i t; dsimp [td9Curve, case36ActiveTrajectory]; split_ifs with h1 h0 h1'
      · subst h1; exact absurd h0 (by decide)
      · subst h1; exact absurd h1' (by decide)
      all_goals rfl
    · ext i t; dsimp [td9Curve, case36ActiveTrajectory]; split_ifs with h1 h0
      · subst h1; exact absurd h0 (by decide)
      · simp only [mul_zero, sub_zero]; exact Real.sq_sqrt (by norm_num)
      all_goals rfl
    all_goals rfl
  · intro s hs t _
    refine ⟨fun i hi => ?_, by norm_num [td9Curve, case36ActiveTrajectory, case36Params],
      by norm_num [td9Curve, case36ActiveTrajectory, case36Params]⟩
    have hi10 : i = 10 := by
      rw [case36Network_droopBuses, case36Droop, Finset.mem_singleton] at hi; exact hi
    subst hi10
    have hgt : (1 / 100 : ℝ) < Real.sqrt (99401 / 100000) := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1 / 100)]
      exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    have hNonneg : 0 ≤ Real.sqrt (99401 / 100000) - (1 / 100) * s := by linarith [hs.2]
    refine ⟨by simp [td9Curve, case36ActiveTrajectory, case36Params], ?_⟩
    simp only [td9Curve, case36Params, ↓reduceIte, sub_zero]
    rw [Real.sqrt_sq hNonneg]
  · intro t _ i hi
    have hi10 : i = 10 := by
      rw [case36Network_droopBuses, case36Droop, Finset.mem_singleton] at hi; exact hi
    subst hi10
    refine ⟨?_, ?_, ?_⟩
    · have hlin : HasDerivAt (fun s : ℝ => Real.sqrt (99401 / 100000) - (1 / 100) * s)
          (-(1 / 100)) 0 := by
        have h0 := ((hasDerivAt_id' (0 : ℝ)).const_mul (-(1 / 100 : ℝ))).const_add
          (Real.sqrt (99401 / 100000))
        exact (h0.congr_of_eventuallyEq
          (Filter.Eventually.of_forall fun s => by dsimp only; ring)).congr_deriv (by norm_num)
      have hsq := hlin.pow 2
      simp only [mul_zero, sub_zero] at hsq
      have hsq' : HasDerivAt (fun s : ℝ => (Real.sqrt (99401 / 100000) - (1 / 100) * s) ^ 2)
          (-(1 / 50) * Real.sqrt (99401 / 100000)) 0 := by
        refine hsq.congr_deriv ?_
        have h21 : (2 - 1 : ℕ) = 1 := rfl
        have h2 : ((2 : ℕ) : ℝ) = 2 := by norm_num
        rw [h21, pow_one, h2]; ring
      simpa only [td9Curve, td9Diff, ↓reduceIte] using hsq'
    · simpa [td9Curve, td9Diff] using hasDerivAt_const (0 : ℝ) (0 : ℝ)
    · simpa [td9Curve, td9Diff] using hasDerivAt_id' (0 : ℝ)
  · intro t _ i _; simp [td9Diff, case36Params]
  · intro t _ i hi
    have hi10 : i = 10 := by
      rw [case36Network_droopBuses, case36Droop, Finset.mem_singleton] at hi; exact hi
    subst hi10
    simp only [td9Curve, td9Diff, case36Params, ↓reduceIte, sub_zero, mul_zero,
      Real.sqrt_sq hSqrtPos.le]
    field_simp [hSqrtNe]; ring
  · intro hLit
    have h1 := hLit 1 (one_mem_timeHorizon case36_validSystemParams.one_le_T) 10
      (by simp [case36Network_droopBuses, case36Droop])
    simp only [td9Curve, td9Diff, case36Params, ↓reduceIte, sub_zero, mul_zero,
      Real.sqrt_sq hSqrtPos.le] at h1
    have hmul := congrArg (Real.sqrt (99401 / 100000) * ·) h1
    rw [← mul_assoc, mul_inv_cancel₀ hSqrtNe, one_mul, mul_zero] at hmul
    have : -(1 / 50 : ℝ) * Real.sqrt (99401 / 100000) < 0 := by nlinarith
    linarith

/-! ### Section 4: Standing Non-Vacuity, Lemma 3 Disproofs, and Overdetermination Counts -/

private theorem case36_sum_buses_partition (f : Fin 36 → ℝ) :
    ∑ j ∈ case36Network.buses, f j =
      (∑ j ∈ case36Network.loadBuses, f j) + (∑ j ∈ case36Network.mtBuses, f j) +
      (∑ j ∈ case36Network.resBuses, f j) + ∑ j ∈ case36Network.essBuses, f j := by
  rw [← case36Network.bus_partition, Finset.sum_union, Finset.sum_union, Finset.sum_union]
  · exact case36Network.disjoint_load_mt
  · rw [Finset.disjoint_union_left]
    exact ⟨case36Network.disjoint_load_res, case36Network.disjoint_mt_res⟩
  · rw [Finset.disjoint_union_left, Finset.disjoint_union_left]
    exact ⟨⟨case36Network.disjoint_load_ess, case36Network.disjoint_mt_ess⟩,
      case36Network.disjoint_res_ess⟩

private theorem case36_td_conservation_active (W : Finset ℕ) (h1 : 1 ∈ W)
    (d : TotalDifferential (Fin 36))
    (hSys : TotalDifferentialSystem case36Network case36Params case36ActiveTrajectory W d ∨
      TotalDifferentialSystemLiteral case36Network case36Params case36ActiveTrajectory W d)
    (hPinResESS : (∀ j ∈ case36Network.resBuses, d.dP j 1 = 0 ∧ d.dQ j 1 = 0) ∧
      (∀ j ∈ case36Network.essBuses, d.dPCh j 1 = 0 ∧ d.dPDis j 1 = 0 ∧ d.dQ j 1 = 0)) :
    (∑ j ∈ case36Network.loadBuses, d.dP j 1) + (∑ j ∈ case36Network.mtBuses, d.dP j 1) =
        (1 / 1000 : ℝ) * d.dlLine (0, 1) 1 ∧
      (∑ j ∈ case36Network.loadBuses, d.dQ j 1) + (∑ j ∈ case36Network.mtBuses, d.dQ j 1) =
        (1 / 1000 : ℝ) * d.dlLine (0, 1) 1 ∧
      (∀ j ∈ case36Network.loadBuses,
        d.dP j 1 = -(d.dRho j 1 * case36Params.pLoadForecast j 1) ∧
        d.dQ j 1 = -(d.dRho j 1 * case36Params.qLoadForecast j 1)) := by
  have hTD1 : TD1_ActiveBalance case36Network case36Params W d := hSys.elim (·.td1) (·.td1)
  have hTD2 : TD2_ReactiveBalance case36Network case36Params W d := hSys.elim (·.td2) (·.td2)
  have hTD4 : TD4_ApparentPower case36Network case36ActiveTrajectory W d ∨
      TD4_ApparentPowerLiteral case36Network case36ActiveTrajectory W d :=
    hSys.elim (Or.inl ·.td4) (Or.inr ·.td4)
  have hTD5 : TD5_ESSNetInjection case36Network W d := hSys.elim (·.td5) (·.td5)
  have hTD8a : TD8a_LoadPF case36Network case36Params W d := hSys.elim (·.td8a) (·.td8a)
  have hdlNe : ∀ e ∈ case36Network.lines, e ≠ (0, 1) → d.dlLine e 1 = 0 := by
    intro e he hne
    have hl : case36ActiveTrajectory.lLine e 1 = 0 := by simp [hne]
    have hp : case36ActiveTrajectory.pLine e 1 = 0 := by simp [DecisionTrajectory.pLine_apply, hne]
    have hq : case36ActiveTrajectory.qLine e 1 = 0 := by simp [DecisionTrajectory.qLine_apply, hne]
    have hv : case36ActiveTrajectory.v e.1 1 ≠ 0 := by
      dsimp [case36ActiveTrajectory]; split_ifs <;> norm_num
    have hmul : d.dlLine e 1 * case36ActiveTrajectory.v e.1 1 = 0 := by
      rcases hTD4 with h4 | h4
      · have := h4 1 h1 e he; rw [hl, hp, hq] at this; linarith
      · have := h4 1 h1 e he; rw [hl, hp, hq] at this; linarith
    exact (mul_eq_zero.mp hmul).resolve_right hv
  have hPBus := totalDiff_sum_buses_dP case36Network case36Params W d hTD1 1 h1
  have hQBus := totalDiff_sum_buses_dQ case36Network case36Params W d hTD2 1 h1
  have hPRhs : ∑ e ∈ case36Network.lines, case36Params.r e * d.dlLine e 1 =
      (1 / 1000 : ℝ) * d.dlLine (0, 1) 1 := by
    rw [Finset.sum_eq_single (0, 1)]
    · simp [case36Params]
    · intro e he hne; rw [hdlNe e he hne, mul_zero]
    · intro hmem; exact absurd case36_line01_mem hmem
  have hQRhs : ∑ e ∈ case36Network.lines, case36Params.x e * d.dlLine e 1 =
      (1 / 1000 : ℝ) * d.dlLine (0, 1) 1 := by
    rw [Finset.sum_eq_single (0, 1)]
    · simp [case36Params]
    · intro e he hne; rw [hdlNe e he hne, mul_zero]
    · intro hmem; exact absurd case36_line01_mem hmem
  have hPRES : ∑ j ∈ case36Network.resBuses, d.dP j 1 = 0 :=
    Finset.sum_eq_zero fun j hj => (hPinResESS.1 j hj).1
  have hQRES : ∑ j ∈ case36Network.resBuses, d.dQ j 1 = 0 :=
    Finset.sum_eq_zero fun j hj => (hPinResESS.1 j hj).2
  have hPESS : ∑ j ∈ case36Network.essBuses, d.dP j 1 = 0 := Finset.sum_eq_zero fun j hj => by
    rcases hPinResESS.2 j hj with ⟨hCh, hDis, _⟩; rw [hTD5 1 h1 j hj, hCh, hDis, sub_self]
  have hQESS : ∑ j ∈ case36Network.essBuses, d.dQ j 1 = 0 :=
    Finset.sum_eq_zero fun j hj => (hPinResESS.2 j hj).2.2
  rw [case36_sum_buses_partition, hPRES, hPESS, hPRhs] at hPBus
  rw [case36_sum_buses_partition, hQRES, hQESS, hQRhs] at hQBus
  exact ⟨by linarith, by linarith, hTD8a 1 h1⟩

/-- Joint non-vacuity of Lemma 3's standing and local hypotheses on the 36-bus benchmark. -/
theorem lemma3_standing_hypotheses_nonvacuous :
    case36Network.mtBuses.card + case36Network.resBuses.card + case36Network.essBuses.card <
      case36Network.loadBuses.card ∧
    ValidSystemParams case36Network case36Params ∧
    IsFeasibleLoadRestoration case36Network case36Params case36ActiveTrajectory ∧
    IsFeasibleMPCSubproblem case36Network case36Params 1 5
      case36ActiveTrajectory case36ActiveTrajectory ∧
    (0 : Fin 36) ∈ case36Network.mtBuses ∧
    (1 : Fin 36) ∈ case36Network.loadBuses ∧
    1 ∈ cpoWindow 1 5 ∧
    case36Params.pLoadForecast 1 1 ≠ 0 ∧
    TotalDifferentialSystem case36Network case36Params case36ActiveTrajectory
      (cpoWindow 1 5) TotalDifferential.zero ∧
    TotalDifferentialSystemLiteral case36Network case36Params case36ActiveTrajectory
      (cpoWindow 1 5) TotalDifferential.zero :=
  ⟨by rcases case36Network_cardinalities with ⟨_, _, hMT, _, hR, hE, hL⟩; omega,
    case36_validSystemParams, case36_isFeasible_activeTrajectory,
    case36_isFeasibleMPC_activeTrajectory, by simp [case36MT],
    by simp [case36Load, case36MT, case36RES, case36ESS],
    self_mem_cpoWindow 1 (by decide : 1 ≤ 5), by norm_num,
    totalDifferentialSystem_zero case36Network case36Params case36ActiveTrajectory (cpoWindow 1 5),
    totalDifferentialSystemLiteral_zero case36Network case36Params case36ActiveTrajectory
      (cpoWindow 1 5)⟩

/-- **Case-2 refutation of Lemma 3 on `case36` (MT active power target `.mtP 0 1`)**: at
`case36ActiveTrajectory`, using `totalDiff_sum_buses_dQ` and `totalDiff_sum_buses_dP`, both
`TotalDifferentialSystem` and `TotalDifferentialSystemLiteral` with
`ZeroOtherActionDiffs case36Network W (.mtP 0 1) d` force `d.coord (.mtP 0 1) = 0`. -/
theorem lemma3_disproof_active_case36 (W : Finset ℕ) (h1 : 1 ∈ W) :
    (∀ d : TotalDifferential (Fin 36),
      (TotalDifferentialSystem case36Network case36Params case36ActiveTrajectory W d ∨
        TotalDifferentialSystemLiteral case36Network case36Params case36ActiveTrajectory W d) →
      ZeroOtherActionDiffs case36Network W (.mtP 0 1) d → d.coord (.mtP 0 1) = 0) ∧
    (¬ ∃ d : TotalDifferential (Fin 36),
      (TotalDifferentialSystem case36Network case36Params case36ActiveTrajectory W d ∨
        TotalDifferentialSystemLiteral case36Network case36Params case36ActiveTrajectory W d) ∧
      ZeroOtherActionDiffs case36Network W (.mtP 0 1) d ∧ d.coord (.mtP 0 1) ≠ 0) := by
  have hZero : ∀ d : TotalDifferential (Fin 36),
      (TotalDifferentialSystem case36Network case36Params case36ActiveTrajectory W d ∨
        TotalDifferentialSystemLiteral case36Network case36Params case36ActiveTrajectory W d) →
      ZeroOtherActionDiffs case36Network W (.mtP 0 1) d → d.coord (.mtP 0 1) = 0 := by
    intro d hSys hPin
    rcases case36_td_conservation_active W h1 d hSys
      ⟨fun j hj => ⟨hPin (.resP j 1) ⟨hj, h1⟩ (by intro h; cases h),
          hPin (.resQ j 1) ⟨hj, h1⟩ (by intro h; cases h)⟩,
        fun j hj => ⟨hPin (.essPCh j 1) ⟨hj, h1⟩ (by intro h; cases h),
          hPin (.essPDis j 1) ⟨hj, h1⟩ (by intro h; cases h),
          hPin (.essQ j 1) ⟨hj, h1⟩ (by intro h; cases h)⟩⟩ with ⟨hP, hQ, hPF⟩
    have hQL : ∑ j ∈ case36Network.loadBuses, d.dQ j 1 = 0 := Finset.sum_eq_zero fun j hj => by
      have hrho : d.dRho j 1 = 0 := hPin (.loadRho j 1) ⟨hj, h1⟩ (by intro h; cases h)
      rw [(hPF j hj).2, hrho, zero_mul, neg_zero]
    have hQMT : ∑ j ∈ case36Network.mtBuses, d.dQ j 1 = 0 := Finset.sum_eq_zero fun j hj =>
      hPin (.mtQ j 1) ⟨hj, h1⟩ (by intro h; cases h)
    have hPL : ∑ j ∈ case36Network.loadBuses, d.dP j 1 = 0 := Finset.sum_eq_zero fun j hj => by
      have hrho : d.dRho j 1 = 0 := hPin (.loadRho j 1) ⟨hj, h1⟩ (by intro h; cases h)
      rw [(hPF j hj).1, hrho, zero_mul, neg_zero]
    have hPMT : ∑ j ∈ case36Network.mtBuses, d.dP j 1 = d.dP 0 1 := by
      refine Finset.sum_eq_single 0 ?_ (fun h => (h (by simp [case36MT])).elim)
      intro j hj hne; exact hPin (.mtP j 1) ⟨hj, h1⟩ (fun heq => hne (by injection heq))
    rw [hQL, hQMT] at hQ; rw [hPL, hPMT] at hP
    change d.dP 0 1 = 0; linarith
  exact ⟨hZero, fun ⟨d, hS, hP, hNe⟩ => hNe (hZero d hS hP)⟩

/-- **Case-2 refutation of Lemma 3 on `case36` (load pickup target `.loadRho 1 1`)**: at
`case36ActiveTrajectory`, using both `totalDiff_sum_buses_dP` and `totalDiff_sum_buses_dQ`, both
`TotalDifferentialSystem` and `TotalDifferentialSystemLiteral` with
`ZeroOtherActionDiffs case36Network W (.loadRho 1 1) d` force `d.coord (.loadRho 1 1) = 0`. -/
theorem lemma3_disproof_load_pickup_case36 (W : Finset ℕ) (h1 : 1 ∈ W) :
    (∀ d : TotalDifferential (Fin 36),
      (TotalDifferentialSystem case36Network case36Params case36ActiveTrajectory W d ∨
        TotalDifferentialSystemLiteral case36Network case36Params case36ActiveTrajectory W d) →
      ZeroOtherActionDiffs case36Network W (.loadRho 1 1) d → d.coord (.loadRho 1 1) = 0) ∧
    (¬ ∃ d : TotalDifferential (Fin 36),
      (TotalDifferentialSystem case36Network case36Params case36ActiveTrajectory W d ∨
        TotalDifferentialSystemLiteral case36Network case36Params case36ActiveTrajectory W d) ∧
      ZeroOtherActionDiffs case36Network W (.loadRho 1 1) d ∧ d.coord (.loadRho 1 1) ≠ 0) := by
  have hZero : ∀ d : TotalDifferential (Fin 36),
      (TotalDifferentialSystem case36Network case36Params case36ActiveTrajectory W d ∨
        TotalDifferentialSystemLiteral case36Network case36Params case36ActiveTrajectory W d) →
      ZeroOtherActionDiffs case36Network W (.loadRho 1 1) d → d.coord (.loadRho 1 1) = 0 := by
    intro d hSys hPin
    rcases case36_td_conservation_active W h1 d hSys
      ⟨fun j hj => ⟨hPin (.resP j 1) ⟨hj, h1⟩ (by intro h; cases h),
          hPin (.resQ j 1) ⟨hj, h1⟩ (by intro h; cases h)⟩,
        fun j hj => ⟨hPin (.essPCh j 1) ⟨hj, h1⟩ (by intro h; cases h),
          hPin (.essPDis j 1) ⟨hj, h1⟩ (by intro h; cases h),
          hPin (.essQ j 1) ⟨hj, h1⟩ (by intro h; cases h)⟩⟩ with ⟨hP, hQ, hPF⟩
    have hPMT : ∑ j ∈ case36Network.mtBuses, d.dP j 1 = 0 := Finset.sum_eq_zero fun j hj =>
      hPin (.mtP j 1) ⟨hj, h1⟩ (by intro h; cases h)
    have hQMT : ∑ j ∈ case36Network.mtBuses, d.dQ j 1 = 0 := Finset.sum_eq_zero fun j hj =>
      hPin (.mtQ j 1) ⟨hj, h1⟩ (by intro h; cases h)
    have h1Load : (1 : Fin 36) ∈ case36Network.loadBuses := by
      simp [case36Load, case36MT, case36RES, case36ESS]
    have hPL : ∑ j ∈ case36Network.loadBuses, d.dP j 1 = d.dP 1 1 := by
      refine Finset.sum_eq_single 1 ?_ (fun h => (h h1Load).elim)
      intro j hj hne
      have hrho : d.dRho j 1 = 0 := hPin (.loadRho j 1) ⟨hj, h1⟩ (fun heq => hne (by injection heq))
      rw [(hPF j hj).1, hrho, zero_mul, neg_zero]
    have hQL : ∑ j ∈ case36Network.loadBuses, d.dQ j 1 = d.dQ 1 1 := by
      refine Finset.sum_eq_single 1 ?_ (fun h => (h h1Load).elim)
      intro j hj hne
      have hrho : d.dRho j 1 = 0 := hPin (.loadRho j 1) ⟨hj, h1⟩ (fun heq => hne (by injection heq))
      rw [(hPF j hj).2, hrho, zero_mul, neg_zero]
    rw [hPL, hPMT] at hP; rw [hQL, hQMT] at hQ
    have h1PF := hPF 1 h1Load
    simp only [case36Params_pLoadForecast, case36Params_qLoadForecast, ↓reduceIte] at h1PF
    change d.dRho 1 1 = 0; linarith [h1PF.1, h1PF.2]
  exact ⟨hZero, fun ⟨d, hS, hP, hNe⟩ => hNe (hZero d hS hP)⟩

/-- Exact sensitivity variable and equation counts on `case36Network` with `H = 5`:
`totalDiffVarCount = 1270`, `actionVarCount = 225`, `zeroedActionVarCount = 224`,
`freeDiffVarCount = 1046`, `actualTotalDiffEqCount = 1065`, and
`actualTotalDiffEqCount - freeDiffVarCount = 19`. -/
theorem case36_sensitivity_overdetermined_counts :
    totalDiffVarCount case36Network 5 = 1270 ∧
    actionVarCount case36Network 5 = 225 ∧
    zeroedActionVarCount case36Network 5 = 224 ∧
    freeDiffVarCount case36Network 5 = 1046 ∧
    actualTotalDiffEqCount case36Network 5 = 1065 ∧
    freeDiffVarCount case36Network 5 < actualTotalDiffEqCount case36Network 5 ∧
    actualTotalDiffEqCount case36Network 5 - freeDiffVarCount case36Network 5 = 19 := by
  rcases case36Network_cardinalities with ⟨hB, hL, hMT, hD, hR, hE, hLoad⟩
  have hTot : totalDiffVarCount case36Network 5 =
      5 * (3 * case36Network.buses.card + 3 * case36Network.lines.card +
        3 * case36Network.essBuses.card + case36Network.mtBuses.card +
        case36Network.resBuses.card + case36Network.loadBuses.card + 1) := rfl
  have hAct : actionVarCount case36Network 5 =
      5 * (2 * case36Network.mtBuses.card + 2 * case36Network.resBuses.card +
        3 * case36Network.essBuses.card + case36Network.loadBuses.card) := rfl
  have hZero : zeroedActionVarCount case36Network 5 = actionVarCount case36Network 5 - 1 := rfl
  have hFree : freeDiffVarCount case36Network 5 =
      totalDiffVarCount case36Network 5 - zeroedActionVarCount case36Network 5 := rfl
  have hEq : actualTotalDiffEqCount case36Network 5 =
      5 * (2 * case36Network.buses.card + 2 * case36Network.lines.card +
        3 * case36Network.essBuses.card + case36Network.mtBuses.card +
        2 * case36Network.loadBuses.card + case36Network.resBuses.card +
        2 * case36Network.droopBuses.card) := rfl
  rw [hEq, hFree, hZero, hAct, hTot, hB, hL, hMT, hD, hR, hE, hLoad]
  norm_num

end Papers.arxiv_2111_02054

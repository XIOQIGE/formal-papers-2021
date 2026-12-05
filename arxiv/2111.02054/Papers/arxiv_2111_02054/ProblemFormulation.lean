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

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Basic.Complex.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Push
import Mathlib.Tactic.Ring

/-!
# Load Restoration in Islanded Microgrids: Problem Formulation

This module formalizes Section II (Load Restoration Problem Formulation) of Shourya Bose and
Yu Zhang, *Load Restoration in Islanded Microgrids: Formulation and Solution Strategies*
(`arXiv:2111.02054v4`), under standard Lean axioms.

## Main declarations

- `intRangeCC`, `timeHorizon`: discrete intervals $[a, b]_{\mathbb{Z}}$ and horizon $\mathcal{T}$.
- `radialUnderlyingGraph`, `card_radialUnderlyingGraph_edgeSet`, `MicrogridNetwork`,
  `MicrogridNetwork.underlyingGraph`, `MicrogridNetwork.card_buses_eq`,
  `MicrogridNetwork.droopBuses_subset_inverterBuses`, `MicrogridNetwork.card_buses_partition`,
  `MicrogridNetwork.card_nonLoadBuses_eq`: radial microgrid network on canonical
  `SimpleGraph.IsTree` with droop buses $\mathcal{N}^{\mathrm{droop}} \subset \mathcal{N}
  \setminus \mathcal{N}^{\mathrm{L}}$, derived tree cardinality $|\mathcal{N}| = |\mathcal{E}| + 1$,
  and bus partition identities.
- `SystemParams`, `ValidSystemParams`, `DecisionTrajectory`, `comboTrajectory`: complex network and
  device parameters (including concave cost functions $C^{\mathrm{L}}, C^{\mathrm{MT}}$, complex
  impedances $z_{ij}$, and droop setpoints), decision trajectories
  $\{\mathcal{X}_t\}_{t \in \mathcal{T}}$ with complex injections $s_{i,t}$, complex branch flows
  $S_{ij,t}$, and system frequency $\omega_t$, and convex combinations of trajectories.
- `stepObjective`, `objective`, `objective_combo_ge`: load restoration and microturbine cost
  objective $J_{\mathcal{T}}$ and its concavity under `ValidSystemParams`.
- `DistFlowComplexBalance`, `DistFlowActiveBalance`, `DistFlowReactiveBalance`,
  `DistFlowVoltageDrop`, `DistFlowBranchApparentPower`, `DistFlowConstraints`,
  `VoltageConstraints`, `CurrentConstraints`, `MTPowerBounds`, `MTRampConstraints`,
  `MTTotalFuelConstraint`, `MTFuelEvolution`, `ESSComplementarityConstraints`,
  `ESSNetInjectionConstraint`, `ESSSoCEvolution`, `RESConstraints`, `ReactivePowerConstraints`,
  `DroopConstraints`, `LoadConstraints`, `IsFeasibleLoadRestoration`,
  `IsOptimalLoadRestoration`: nonlinear AC DistFlow, microturbine, ESS, RES, reactive power,
  frequency/voltage droop, and load restoration constraints, feasibility, and optimality.
- `distFlowComplexBalance_iff_re_im`, `distFlowVoltageDrop_iff_re_im`,
  `distFlowBranchApparentPower_iff_re_im`, `mtFuel_telescope`, `mtFuel_terminal_nonneg_iff`,
  `mtFuelEvolution_iff_totalFuel`, `ess_complementarity_iff_mul_nonpos`, `essSoC_telescope`,
  `res_power_bounds_of_nonneg_forecast`, `reactivePowerConstraints_iff`,
  `stepObjective_eq_of_loadConstraints`, `rho_telescope_lower_bound`: real/imaginary DistFlow
  decompositions, exact MT fuel equivalence, ESS complementarity and SoC telescoping, RES/reactive
  bounds, and load pickup lower bound.

## Source correspondence

- Notation ($[a, b]_{\mathbb{Z}}$, $\mathcal{T}$) -> `intRangeCC`, `timeHorizon`
- Section II, network topology -> `radialUnderlyingGraph`, `card_radialUnderlyingGraph_edgeSet`,
  `MicrogridNetwork`, `MicrogridNetwork.card_buses_eq`,
  `MicrogridNetwork.droopBuses_subset_inverterBuses`, `MicrogridNetwork.card_buses_partition`,
  `MicrogridNetwork.card_nonLoadBuses_eq`
- Section II, `\label{eq:objective}` -> `stepObjective`, `objective`, `objective_combo_ge`
- Section II, `\label{eq:PF}`–`\label{eq:PFcons3}` -> `DistFlowComplexBalance`,
  `DistFlowActiveBalance`, `DistFlowReactiveBalance`, `distFlowComplexBalance_iff_re_im`,
  `DistFlowVoltageDrop`, `distFlowVoltageDrop_iff_re_im`, `DistFlowBranchApparentPower`,
  `distFlowBranchApparentPower_iff_re_im`, `DistFlowConstraints`
- Section II, `\label{eq:CurrentConstraint}` -> `VoltageConstraints`,
  `CurrentConstraints`
- Section II, `\label{eq:MTfuelalt}`–`\label{eq:MTfuelalt2}` ->
  `MTPowerBounds`, `MTRampConstraints`, `MTTotalFuelConstraint`, `MTFuelEvolution`,
  `mtFuel_telescope`, `mtFuel_terminal_nonneg_iff`, `mtFuelEvolution_iff_totalFuel`
- Section II, `\label{eq:OrigESSModelandInj}`–`\label{eq:SoCcons}` ->
  `ESSComplementarityConstraints`, `ess_complementarity_iff_mul_nonpos`,
  `ESSNetInjectionConstraint`, `ESSSoCEvolution`, `essSoC_telescope`
- Section II, RES curtailment & `\label{eq:ReacPowerCons}` -> `RESConstraints`,
  `res_power_bounds_of_nonneg_forecast`, `ReactivePowerConstraints`, `reactivePowerConstraints_iff`
- Section II, `\label{eq:DroopCons}`–`\label{eq:freq_regulation}` -> `DroopConstraints`
- Section II, `\label{eq:load_monotonicity}` -> `LoadConstraints`,
  `stepObjective_eq_of_loadConstraints`, `rho_telescope_lower_bound`
- Section II, `\label{eq:optprob}` -> `DecisionTrajectory`, `IsFeasibleLoadRestoration`,
  `IsOptimalLoadRestoration`

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2111_02054

/-! ### Discrete integer intervals and planning horizon -/

/-- The discrete integer interval $[a, b]_{\mathbb{Z}} = [a, b] \cap \mathbb{Z}$ represented on
nonnegative integer indices as `Finset.Icc a b`. -/
@[expose] def intRangeCC (a b : ℕ) : Finset ℕ := Finset.Icc a b

/-- Unfolding lemma for `intRangeCC`. -/
theorem intRangeCC_def (a b : ℕ) : intRangeCC a b = Finset.Icc a b := rfl

/-- Membership in the discrete integer interval `intRangeCC a b`. -/
@[simp, grind =]
theorem mem_intRangeCC {a b k : ℕ} : k ∈ intRangeCC a b ↔ a ≤ k ∧ k ≤ b := Finset.mem_Icc

/-- Cardinality of the discrete integer interval `intRangeCC a b`. -/
theorem card_intRangeCC (a b : ℕ) : (intRangeCC a b).card = b + 1 - a := Nat.card_Icc a b

/-- The finite load restoration planning horizon $\mathcal{T} = \{1, 2, \dots, T\}$. -/
@[expose] def timeHorizon (T : ℕ) : Finset ℕ := intRangeCC 1 T

/-- Unfolding lemma for `timeHorizon`. -/
theorem timeHorizon_def (T : ℕ) : timeHorizon T = intRangeCC 1 T := rfl

/-- Membership in the planning horizon `timeHorizon T`. -/
@[simp, grind =]
theorem mem_timeHorizon {T t : ℕ} : t ∈ timeHorizon T ↔ 1 ≤ t ∧ t ≤ T := Finset.mem_Icc

/-- The cardinality of the planning horizon $\mathcal{T} = \{1, \dots, T\}$ is $T$. -/
@[simp]
theorem card_timeHorizon (T : ℕ) : (timeHorizon T).card = T := by simp [timeHorizon, intRangeCC]

/-- When $1 \le T$, the initial time step $1$ belongs to $\mathcal{T}$. -/
theorem one_mem_timeHorizon {T : ℕ} (hT : 1 ≤ T) : 1 ∈ timeHorizon T :=
  mem_timeHorizon.mpr ⟨le_rfl, hT⟩

/-- When $1 \le T$, the terminal time step $T$ belongs to $\mathcal{T}$. -/
theorem self_mem_timeHorizon {T : ℕ} (hT : 1 ≤ T) : T ∈ timeHorizon T :=
  mem_timeHorizon.mpr ⟨hT, le_rfl⟩

/-- When $1 \le T$, the planning horizon $\mathcal{T}$ is nonempty. -/
theorem timeHorizon_nonempty {T : ℕ} (hT : 1 ≤ T) : (timeHorizon T).Nonempty :=
  ⟨1, one_mem_timeHorizon hT⟩

/-! ### Radial microgrid directed network and bus partition -/

/-- The underlying undirected simple graph on the bus set $\mathcal{N}$ induced by a finite set of
loopless directed lines $\mathcal{E}$. -/
@[expose] def radialUnderlyingGraph {Bus : Type*} (buses : Finset Bus)
    (lines : Finset (Bus × Bus)) (hNoLoop : ∀ e ∈ lines, e.1 ≠ e.2) :
    SimpleGraph {v : Bus // v ∈ buses} where
  Adj u v := (u.1, v.1) ∈ lines ∨ (v.1, u.1) ∈ lines
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨fun u h => by rcases h with h | h <;> exact hNoLoop (u.1, u.1) h rfl⟩

/-- Adjacency in `radialUnderlyingGraph`. -/
@[simp, grind =]
theorem radialUnderlyingGraph_adj {Bus : Type*} (buses : Finset Bus)
    (lines : Finset (Bus × Bus)) (hNoLoop : ∀ e ∈ lines, e.1 ≠ e.2)
    (u v : {v : Bus // v ∈ buses}) :
    (radialUnderlyingGraph buses lines hNoLoop).Adj u v ↔
      (u.1, v.1) ∈ lines ∨ (v.1, u.1) ∈ lines :=
  Iff.rfl

/-- The cardinality of the undirected edge set of `radialUnderlyingGraph` equals the number of
directed lines `lines.card` when `lines` is loopless and antisymmetric. -/
theorem card_radialUnderlyingGraph_edgeSet {Bus : Type*}
    (buses : Finset Bus) (lines : Finset (Bus × Bus))
    (hSub : ∀ e ∈ lines, e.1 ∈ buses ∧ e.2 ∈ buses)
    (hNoLoop : ∀ e ∈ lines, e.1 ≠ e.2)
    (hAnti : ∀ e ∈ lines, (e.2, e.1) ∉ lines) :
    Nat.card (radialUnderlyingGraph buses lines hNoLoop).edgeSet = lines.card := by
  let f : {e : Bus × Bus // e ∈ lines} → (radialUnderlyingGraph buses lines hNoLoop).edgeSet :=
    fun ⟨e, he⟩ => ⟨s(⟨e.1, (hSub e he).1⟩, ⟨e.2, (hSub e he).2⟩), Or.inl he⟩
  have hf_bij : Function.Bijective f := by
    constructor
    · rintro ⟨⟨a₁, b₁⟩, h₁⟩ ⟨⟨a₂, b₂⟩, h₂⟩ heq
      have hs : s((⟨a₁, (hSub _ h₁).1⟩ : {v // v ∈ buses}), ⟨b₁, (hSub _ h₁).2⟩) =
          s(⟨a₂, (hSub _ h₂).1⟩, ⟨b₂, (hSub _ h₂).2⟩) := congrArg Subtype.val heq
      rcases Sym2.eq_iff.mp hs with ⟨ha, hb⟩ | ⟨ha, hb⟩
      · cases Subtype.ext_iff.mp ha; cases Subtype.ext_iff.mp hb; rfl
      · have hrev : (b₁, a₁) ∈ lines := by
          cases Subtype.ext_iff.mp ha; cases Subtype.ext_iff.mp hb; exact h₂
        exact absurd hrev (hAnti (a₁, b₁) h₁)
    · rintro ⟨x, hx⟩
      induction x using Sym2.ind with
      | _ u v =>
        rcases hx with h | h
        · exact ⟨⟨(u.1, v.1), h⟩, Subtype.ext (by simp [f])⟩
        · exact ⟨⟨(v.1, u.1), h⟩, Subtype.ext (by simp [f, Sym2.eq_swap])⟩
  rw [← Nat.card_congr (Equiv.ofBijective f hf_bij), Nat.card_eq_fintype_card,
    Fintype.card_coe]

/-- A radial directed AC microgrid network $\mathcal{G} = (\mathcal{N}, \mathcal{E})$ whose
underlying undirected simple graph on $\mathcal{N}$ is a tree (`SimpleGraph.IsTree`), whose bus
set $\mathcal{N}$ is partitioned into disjoint subsets of load buses $\mathcal{N}^{\mathrm{L}}$,
microturbine buses $\mathcal{N}^{\mathrm{MT}}$, renewable energy source buses
$\mathcal{N}^{\mathrm{RES}}$, and energy storage system buses $\mathcal{N}^{\mathrm{ESS}}$,
together with a subset of droop-controlled generation buses
$\mathcal{N}^{\mathrm{droop}} \subseteq \mathcal{N} \setminus \mathcal{N}^{\mathrm{L}}$. -/
structure MicrogridNetwork (Bus : Type*) [DecidableEq Bus] where
  /-- Set of all buses $\mathcal{N}$ in the islanded microgrid. -/
  buses : Finset Bus
  /-- Set of directed transmission lines $\mathcal{E} \subseteq \mathcal{N} \times \mathcal{N}$. -/
  lines : Finset (Bus × Bus)
  /-- Subset of load buses $\mathcal{N}^{\mathrm{L}} \subseteq \mathcal{N}$. -/
  loadBuses : Finset Bus
  /-- Subset of microturbine (MT) buses $\mathcal{N}^{\mathrm{MT}} \subseteq \mathcal{N}$. -/
  mtBuses : Finset Bus
  /-- Subset of renewable energy source (RES) buses $\mathcal{N}^{\mathrm{RES}}$. -/
  resBuses : Finset Bus
  /-- Subset of energy storage system (ESS) buses $\mathcal{N}^{\mathrm{ESS}}$. -/
  essBuses : Finset Bus
  /-- Subset of droop-controlled buses
  $\mathcal{N}^{\mathrm{droop}} \subseteq \mathcal{N} \setminus \mathcal{N}^{\mathrm{L}}$. -/
  droopBuses : Finset Bus
  /-- Every directed transmission line connects two buses in $\mathcal{N}$. -/
  lines_sub : ∀ e ∈ lines, e.1 ∈ buses ∧ e.2 ∈ buses
  /-- No transmission line is a self-loop. -/
  no_self_loops : ∀ e ∈ lines, e.1 ≠ e.2
  /-- Directed lines are antisymmetric (no antiparallel duplicate lines). -/
  lines_antisymm : ∀ e ∈ lines, (e.2, e.1) ∉ lines
  /-- Load buses and MT buses are disjoint. -/
  disjoint_load_mt : Disjoint loadBuses mtBuses
  /-- Load buses and RES buses are disjoint. -/
  disjoint_load_res : Disjoint loadBuses resBuses
  /-- Load buses and ESS buses are disjoint. -/
  disjoint_load_ess : Disjoint loadBuses essBuses
  /-- MT buses and RES buses are disjoint. -/
  disjoint_mt_res : Disjoint mtBuses resBuses
  /-- MT buses and ESS buses are disjoint. -/
  disjoint_mt_ess : Disjoint mtBuses essBuses
  /-- RES buses and ESS buses are disjoint. -/
  disjoint_res_ess : Disjoint resBuses essBuses
  /-- The four bus categories partition the total bus set $\mathcal{N}$. -/
  bus_partition : loadBuses ∪ mtBuses ∪ resBuses ∪ essBuses = buses
  /-- Every droop bus belongs to $\mathcal{N}$. -/
  droop_sub : droopBuses ⊆ buses
  /-- Droop buses are disjoint from load buses
  ($\mathcal{N}^{\mathrm{droop}} \subseteq \mathcal{N} \setminus \mathcal{N}^{\mathrm{L}}$). -/
  disjoint_load_droop : Disjoint loadBuses droopBuses
  /-- The microgrid contains at least one microturbine bus. -/
  mtBuses_nonempty : mtBuses.Nonempty
  /-- The microgrid contains at least one load bus. -/
  loadBuses_nonempty : loadBuses.Nonempty
  /-- The underlying undirected network graph on $\mathcal{N}$ is a radial tree. -/
  isTree : (radialUnderlyingGraph buses lines no_self_loops).IsTree

namespace MicrogridNetwork

variable {Bus : Type*} [DecidableEq Bus] (G : MicrogridNetwork Bus)

/-- The underlying undirected simple graph on the bus set $\mathcal{N}$ of `G`. -/
@[expose] def underlyingGraph : SimpleGraph {v : Bus // v ∈ G.buses} :=
  radialUnderlyingGraph G.buses G.lines G.no_self_loops

/-- Unfolding lemma for `underlyingGraph`. -/
theorem underlyingGraph_def :
    G.underlyingGraph = radialUnderlyingGraph G.buses G.lines G.no_self_loops := rfl

/-- The underlying undirected graph of a `MicrogridNetwork` is a tree. -/
theorem underlyingGraph_isTree : G.underlyingGraph.IsTree := G.isTree

/-- Derived radial tree cardinality identity $|\mathcal{N}| = |\mathcal{E}| + 1$, proved from
`SimpleGraph.IsTree` via the edge-set bijection with `G.lines`. -/
theorem card_buses_eq : G.buses.card = G.lines.card + 1 := by
  have h := (SimpleGraph.isTree_iff_connected_and_card.mp G.isTree).2
  rw [card_radialUnderlyingGraph_edgeSet G.buses G.lines G.lines_sub G.no_self_loops
    G.lines_antisymm, Nat.card_eq_fintype_card, Fintype.card_coe] at h
  exact h.symm

/-- The set of inverter-interfaced distributed energy resource buses
$\mathcal{N}^{\mathrm{MT}} \cup \mathcal{N}^{\mathrm{ESS}} \cup \mathcal{N}^{\mathrm{RES}}$. -/
@[expose] def inverterBuses : Finset Bus := G.mtBuses ∪ G.essBuses ∪ G.resBuses

/-- Membership in `inverterBuses`. -/
@[simp, grind =]
theorem mem_inverterBuses {i : Bus} :
    i ∈ G.inverterBuses ↔ i ∈ G.mtBuses ∨ i ∈ G.essBuses ∨ i ∈ G.resBuses := by
  simp only [inverterBuses, Finset.mem_union, or_assoc]

/-- Downstream neighbor buses $\{k \in \mathcal{N} \mid (j, k) \in \mathcal{E}\}$ of bus $j$. -/
@[expose] def outNeighbors (j : Bus) : Finset Bus := G.buses.filter (fun k => (j, k) ∈ G.lines)

/-- Upstream neighbor buses $\{i \in \mathcal{N} \mid (i, j) \in \mathcal{E}\}$ of bus $j$. -/
@[expose] def inNeighbors (j : Bus) : Finset Bus := G.buses.filter (fun i => (i, j) ∈ G.lines)

/-- Membership in `outNeighbors`. -/
@[simp, grind =]
theorem mem_outNeighbors {j k : Bus} : k ∈ G.outNeighbors j ↔ (j, k) ∈ G.lines := by
  rw [outNeighbors, Finset.mem_filter]
  exact ⟨fun h => h.2, fun h => ⟨(G.lines_sub (j, k) h).2, h⟩⟩

/-- Membership in `inNeighbors`. -/
@[simp, grind =]
theorem mem_inNeighbors {i j : Bus} : i ∈ G.inNeighbors j ↔ (i, j) ∈ G.lines := by
  rw [inNeighbors, Finset.mem_filter]
  exact ⟨fun h => h.2, fun h => ⟨(G.lines_sub (i, j) h).1, h⟩⟩

/-- Every load bus belongs to $\mathcal{N}$. -/
theorem loadBuses_subset_buses : G.loadBuses ⊆ G.buses := by
  intro i hi; rw [← G.bus_partition]; simp [hi]

/-- Every MT bus belongs to $\mathcal{N}$. -/
theorem mtBuses_subset_buses : G.mtBuses ⊆ G.buses := by
  intro i hi; rw [← G.bus_partition]; simp [hi]

/-- Every RES bus belongs to $\mathcal{N}$. -/
theorem resBuses_subset_buses : G.resBuses ⊆ G.buses := by
  intro i hi; rw [← G.bus_partition]; simp [hi]

/-- Every ESS bus belongs to $\mathcal{N}$. -/
theorem essBuses_subset_buses : G.essBuses ⊆ G.buses := by
  intro i hi; rw [← G.bus_partition]; simp [hi]

/-- Every droop bus belongs to $\mathcal{N}$. -/
theorem droopBuses_subset_buses : G.droopBuses ⊆ G.buses := G.droop_sub

/-- The total bus set $\mathcal{N}$ is nonempty. -/
theorem buses_nonempty : G.buses.Nonempty := G.loadBuses_nonempty.mono G.loadBuses_subset_buses

/-- There is at least one load bus ($1 \le |\mathcal{N}^{\mathrm{L}}|$). -/
theorem one_le_card_loadBuses : 1 ≤ G.loadBuses.card := Finset.card_pos.mpr G.loadBuses_nonempty

/-- There is at least one MT bus ($1 \le |\mathcal{N}^{\mathrm{MT}}|$). -/
theorem one_le_card_mtBuses : 1 ≤ G.mtBuses.card := Finset.card_pos.mpr G.mtBuses_nonempty

/-- Load buses are disjoint from the inverter-interfaced DER buses. -/
theorem disjoint_load_inverterBuses : Disjoint G.loadBuses G.inverterBuses := by
  rw [inverterBuses, Finset.disjoint_union_right, Finset.disjoint_union_right]
  exact ⟨⟨G.disjoint_load_mt, G.disjoint_load_ess⟩, G.disjoint_load_res⟩

/-- Every droop bus belongs to the inverter-interfaced DER buses
$\mathcal{N}^{\mathrm{MT}} \cup \mathcal{N}^{\mathrm{ESS}} \cup \mathcal{N}^{\mathrm{RES}}$. -/
theorem droopBuses_subset_inverterBuses : G.droopBuses ⊆ G.inverterBuses := by
  intro i hi
  have hbus : i ∈ G.buses := G.droop_sub hi
  have hnload : i ∉ G.loadBuses := Finset.disjoint_right.mp G.disjoint_load_droop hi
  rw [← G.bus_partition] at hbus
  simp only [Finset.mem_union] at hbus
  rcases hbus with ((hL | hMT) | hRES) | hESS
  · exact absurd hL hnload
  · exact G.mem_inverterBuses.mpr (Or.inl hMT)
  · exact G.mem_inverterBuses.mpr (Or.inr (Or.inr hRES))
  · exact G.mem_inverterBuses.mpr (Or.inr (Or.inl hESS))

/-- Cardinality of the inverter-interfaced bus set
$\mathcal{N}^{\mathrm{MT}} \cup \mathcal{N}^{\mathrm{ESS}} \cup \mathcal{N}^{\mathrm{RES}}$. -/
theorem card_inverterBuses :
    G.inverterBuses.card = G.mtBuses.card + G.essBuses.card + G.resBuses.card := by
  rw [inverterBuses, Finset.card_union_of_disjoint, Finset.card_union_of_disjoint]
  · exact G.disjoint_mt_ess
  · rw [Finset.disjoint_union_left]
    exact ⟨G.disjoint_mt_res, G.disjoint_res_ess.symm⟩

/-- The total number of buses equals the sum of the cardinalities of the four disjoint bus
categories:
$|\mathcal{N}| = |\mathcal{N}^{\mathrm{L}}| + |\mathcal{N}^{\mathrm{MT}}| +
|\mathcal{N}^{\mathrm{RES}}| + |\mathcal{N}^{\mathrm{ESS}}|$. -/
theorem card_buses_partition :
    G.buses.card =
      G.loadBuses.card + G.mtBuses.card + G.resBuses.card + G.essBuses.card := by
  rw [← G.bus_partition, Finset.card_union_of_disjoint, Finset.card_union_of_disjoint,
    Finset.card_union_of_disjoint]
  · exact G.disjoint_load_mt
  · rw [Finset.disjoint_union_left]
    exact ⟨G.disjoint_load_res, G.disjoint_mt_res⟩
  · rw [Finset.disjoint_union_left, Finset.disjoint_union_left]
    exact ⟨⟨G.disjoint_load_ess, G.disjoint_mt_ess⟩, G.disjoint_res_ess⟩

/-- The number of non-load (DER) buses satisfies
$|\mathcal{N}^{\mathrm{MT}}| + |\mathcal{N}^{\mathrm{ESS}}| + |\mathcal{N}^{\mathrm{RES}}| =
|\mathcal{N}| - |\mathcal{N}^{\mathrm{L}}|$. -/
theorem card_nonLoadBuses_eq :
    G.mtBuses.card + G.essBuses.card + G.resBuses.card =
      G.buses.card - G.loadBuses.card := by
  have h := G.card_buses_partition
  omega

end MicrogridNetwork

/-! ### Physical system parameters and decision variable trajectories -/

/-- Physical network and device parameters for the multi-period islanded microgrid load
restoration problem over horizon $T$. -/
structure SystemParams (Bus : Type*) where
  /-- Planning horizon length $T$. -/
  T : ℕ
  /-- Time step duration $\Delta t$. -/
  deltaT : ℝ
  /-- Concave load restoration reward function $C^{\mathrm{L}}_{i,t}(\Re(s_{i,t}))$. -/
  CL : Bus → ℕ → ℝ → ℝ
  /-- Concave microturbine generation cost/utility function
  $C^{\mathrm{MT}}_{i,t}(\Re(s_{i,t}))$. -/
  CMT : Bus → ℕ → ℝ → ℝ
  /-- Complex transmission line impedance $z_{ij} = r_{ij} + \mathrm{i} x_{ij} \in \mathbb{C}$ for
  $(i, j) \in \mathcal{E}$. -/
  z : Bus × Bus → ℂ
  /-- Lower bound $\underline{v}$ on squared nodal voltage magnitude. -/
  vMin : ℝ
  /-- Upper bound $\bar{v}$ on squared nodal voltage magnitude. -/
  vMax : ℝ
  /-- Thermal upper bound $\bar{l}_{ij}$ on squared branch current magnitude. -/
  lMax : Bus × Bus → ℝ
  /-- Minimum real power output $\underline{P}^{\mathrm{MT}}_i$ of MT $i$. -/
  pMTMin : Bus → ℝ
  /-- Maximum real power output $\bar{P}^{\mathrm{MT}}_i$ of MT $i$. -/
  pMTMax : Bus → ℝ
  /-- Ramp-down lower bound $\underline{P}^{\mathrm{MT}}_{\mathrm{rd}}$ on MT power change. -/
  pMTRampDown : ℝ
  /-- Ramp-up upper bound $\bar{P}^{\mathrm{MT}}_{\mathrm{ru}}$ on MT power change. -/
  pMTRampUp : ℝ
  /-- Fuel-to-power conversion factor $\tau_i$ for MT $i$. -/
  tau : Bus → ℝ
  /-- Initial available fuel $E_i$ at MT $i$. -/
  initFuel : Bus → ℝ
  /-- Maximum charging power $\bar{P}^{\mathrm{ch}}_i$ of ESS $i$. -/
  pChMax : Bus → ℝ
  /-- Maximum discharging power $\bar{P}^{\mathrm{dis}}_i$ of ESS $i$. -/
  pDisMax : Bus → ℝ
  /-- Minimum state of charge $\underline{\mathcal{S}}_i$ of ESS $i$. -/
  socMin : Bus → ℝ
  /-- Maximum state of charge $\bar{\mathcal{S}}_i$ of ESS $i$. -/
  socMax : Bus → ℝ
  /-- Initial state of charge $\mathcal{S}^{\mathrm{init}}_i$ of ESS $i$. -/
  socInit : Bus → ℝ
  /-- Charging efficiency $\eta^{\mathrm{ch}}_i \in (0, 1]$ of ESS $i$. -/
  etaCh : Bus → ℝ
  /-- Discharging efficiency $\eta^{\mathrm{dis}}_i \in (0, 1]$ of ESS $i$. -/
  etaDis : Bus → ℝ
  /-- Forecast active power generation $\hat{P}^{\mathrm{RES}}_{i,t}$ of RES $i$ at step $t$. -/
  pRESForecast : Bus → ℕ → ℝ
  /-- Nameplate inverter reactive power capacity $\bar{Q}_i$ at bus $i$. -/
  qMax : Bus → ℝ
  /-- Nominal frequency setpoint $\omega_i^*$ at droop bus $i$. -/
  omegaStar : Bus → ℝ
  /-- Nominal squared voltage setpoint $v_i^*$ at droop bus $i$. -/
  vStar : Bus → ℝ
  /-- Nominal real power setpoint $P_i^*$ at droop bus $i$. -/
  pStar : Bus → ℝ
  /-- Nominal reactive power setpoint $Q_i^*$ at droop bus $i$. -/
  qStar : Bus → ℝ
  /-- Active power frequency droop coefficient $k_P$. -/
  kP : ℝ
  /-- Reactive power voltage droop coefficient $k_Q$. -/
  kQ : ℝ
  /-- Lower frequency regulation limit $\underline{\omega}$. -/
  omegaMin : ℝ
  /-- Upper frequency regulation limit $\bar{\omega}$. -/
  omegaMax : ℝ
  /-- Forecast active load demand $\hat{P}^{\mathrm{L}}_{i,t}$ at load bus $i$ and step $t$. -/
  pLoadForecast : Bus → ℕ → ℝ
  /-- Forecast reactive load demand $\hat{Q}^{\mathrm{L}}_{i,t}$ at load bus $i$ and step $t$. -/
  qLoadForecast : Bus → ℕ → ℝ
  /-- Almost-monotonic load pickup relaxation tolerance $\epsilon \ge 0$. -/
  epsilon : ℝ

namespace SystemParams

/-- Line resistance $r_{ij} = \Re(z_{ij})$ extracted from complex impedance $z_{ij}$. -/
@[expose] def r {Bus : Type*} (params : SystemParams Bus) (e : Bus × Bus) : ℝ :=
  (params.z e).re

/-- Line reactance $x_{ij} = \Im(z_{ij})$ extracted from complex impedance $z_{ij}$. -/
@[expose] def x {Bus : Type*} (params : SystemParams Bus) (e : Bus × Bus) : ℝ :=
  (params.z e).im

/-- Unfolding lemma for line resistance `SystemParams.r`. -/
theorem r_def {Bus : Type*} (params : SystemParams Bus) :
    params.r = fun e => (params.z e).re := rfl

/-- Unfolding lemma for line reactance `SystemParams.x`. -/
theorem x_def {Bus : Type*} (params : SystemParams Bus) :
    params.x = fun e => (params.z e).im := rfl

/-- Simplification lemma for applied line resistance `params.r e`. -/
@[simp]
theorem r_apply {Bus : Type*} (params : SystemParams Bus) (e : Bus × Bus) :
    params.r e = (params.z e).re := rfl

/-- Simplification lemma for applied line reactance `params.x e`. -/
@[simp]
theorem x_apply {Bus : Type*} (params : SystemParams Bus) (e : Bus × Bus) :
    params.x e = (params.z e).im := rfl

end SystemParams

/-- Standing physical well-posedness conditions on `SystemParams` specified in Section II:
positive horizon $T \ge 1$, positive step duration $\Delta t > 0$, concave objective components
$C^{\mathrm{L}}_{i,t}$ and $C^{\mathrm{MT}}_{i,t}$, ordered voltage limits
$0 \le \underline{v} \le \bar{v}$, nonnegative current and inverter capacities, ordered MT and ESS
bounds, efficiencies $\eta^{\mathrm{ch}}_i, \eta^{\mathrm{dis}}_i \in (0, 1]$, nonnegative droop
voltage setpoints $v_i^* \ge 0$, ordered frequency bounds $\underline{\omega} \le \bar{\omega}$,
and tolerance $\epsilon \ge 0$. -/
structure ValidSystemParams {Bus : Type*} [DecidableEq Bus]
    (G : MicrogridNetwork Bus) (params : SystemParams Bus) : Prop where
  /-- The planning horizon has at least one time step ($1 \le T$). -/
  one_le_T : 1 ≤ params.T
  /-- Time step duration is strictly positive ($\Delta t > 0$). -/
  deltaT_pos : 0 < params.deltaT
  /-- Each load restoration objective term $C^{\mathrm{L}}_{i,t}$ is concave on $\mathbb{R}$. -/
  CL_concave :
    ∀ t ∈ timeHorizon params.T, ∀ i ∈ G.loadBuses, ConcaveOn ℝ Set.univ (params.CL i t)
  /-- Each microturbine objective term $C^{\mathrm{MT}}_{i,t}$ is concave on $\mathbb{R}$. -/
  CMT_concave :
    ∀ t ∈ timeHorizon params.T, ∀ i ∈ G.mtBuses, ConcaveOn ℝ Set.univ (params.CMT i t)
  /-- Lower voltage bound is nonnegative ($0 \le \underline{v}$). -/
  vMin_nonneg : 0 ≤ params.vMin
  /-- Voltage bounds are ordered ($\underline{v} \le \bar{v}$). -/
  vMin_le_vMax : params.vMin ≤ params.vMax
  /-- Thermal current limits are nonnegative on all lines. -/
  lMax_nonneg : ∀ e ∈ G.lines, 0 ≤ params.lMax e
  /-- MT active power bounds are ordered on all MT buses. -/
  pMT_bounds : ∀ i ∈ G.mtBuses, params.pMTMin i ≤ params.pMTMax i
  /-- MT fuel conversion factors are nonnegative. -/
  tau_nonneg : ∀ i ∈ G.mtBuses, 0 ≤ params.tau i
  /-- Initial MT fuel reserves are nonnegative. -/
  initFuel_nonneg : ∀ i ∈ G.mtBuses, 0 ≤ params.initFuel i
  /-- ESS maximum charging powers are nonnegative. -/
  pChMax_nonneg : ∀ i ∈ G.essBuses, 0 ≤ params.pChMax i
  /-- ESS maximum discharging powers are nonnegative. -/
  pDisMax_nonneg : ∀ i ∈ G.essBuses, 0 ≤ params.pDisMax i
  /-- Initial ESS state of charge lies within $[\underline{\mathcal{S}}_i, \bar{\mathcal{S}}_i]$. -/
  socInit_bounds : ∀ i ∈ G.essBuses,
    params.socMin i ≤ params.socInit i ∧ params.socInit i ≤ params.socMax i
  /-- ESS charging efficiency lies in $(0, 1]$. -/
  etaCh_bounds : ∀ i ∈ G.essBuses, 0 < params.etaCh i ∧ params.etaCh i ≤ 1
  /-- ESS discharging efficiency lies in $(0, 1]$. -/
  etaDis_bounds : ∀ i ∈ G.essBuses, 0 < params.etaDis i ∧ params.etaDis i ≤ 1
  /-- Inverter reactive power capacities are nonnegative on all DER buses. -/
  qMax_nonneg : ∀ i ∈ G.inverterBuses, 0 ≤ params.qMax i
  /-- Droop nominal squared voltage setpoints are nonnegative ($v_i^* \ge 0$). -/
  vStar_nonneg : ∀ i ∈ G.droopBuses, 0 ≤ params.vStar i
  /-- Frequency regulation bounds are ordered ($\underline{\omega} \le \bar{\omega}$). -/
  omega_bounds : params.omegaMin ≤ params.omegaMax
  /-- Load pickup almost-monotonicity tolerance is nonnegative ($\epsilon \ge 0$). -/
  epsilon_nonneg : 0 ≤ params.epsilon

/-- Multi-period decision variable trajectory $\{\mathcal{X}_t\}_{t \in \mathcal{T}}$ collecting
the complex nodal power injections $s_{i,t}$, squared nodal voltage magnitudes $v_{i,t}$, complex
sending-end branch power flows $S_{ij,t}$, squared branch current magnitudes $l_{ij,t}$, MT
remaining fuel $\zeta_{i,t}$, ESS state of charge $\mathcal{S}_{i,t}$ and charge/discharge powers
$P^{\mathrm{ch}}_{i,t}, P^{\mathrm{dis}}_{i,t}$, RES curtailment ratios $\kappa_{i,t}$, load
pickup ratios $\rho_{i,t}$, and system frequency $\omega_t$. -/
structure DecisionTrajectory (Bus : Type*) where
  /-- Complex nodal power injection $s_{i,t} \in \mathbb{C}$ at bus $i$ and time step $t$. -/
  s : Bus → ℕ → ℂ
  /-- Squared nodal voltage magnitude $v_{i,t}$ at bus $i$ and time step $t$. -/
  v : Bus → ℕ → ℝ
  /-- Complex sending-end branch power flow $S_{ij,t} \in \mathbb{C}$ on line $(i, j)$ at
  step $t$. -/
  SLine : Bus × Bus → ℕ → ℂ
  /-- Squared sending-end branch current magnitude $l_{ij,t}$ on line $(i, j)$ at step $t$. -/
  lLine : Bus × Bus → ℕ → ℝ
  /-- Remaining fuel $\zeta_{i,t}$ in MT $i$ at time step $t$. -/
  fuel : Bus → ℕ → ℝ
  /-- State of charge $\mathcal{S}_{i,t}$ of ESS $i$ at time step $t$. -/
  soc : Bus → ℕ → ℝ
  /-- Charging power $P^{\mathrm{ch}}_{i,t}$ of ESS $i$ at time step $t$. -/
  pCh : Bus → ℕ → ℝ
  /-- Discharging power $P^{\mathrm{dis}}_{i,t}$ of ESS $i$ at time step $t$. -/
  pDis : Bus → ℕ → ℝ
  /-- Active power curtailment ratio $\kappa_{i,t}$ at RES bus $i$ and time step $t$. -/
  kappa : Bus → ℕ → ℝ
  /-- Load pickup ratio $\rho_{i,t}$ at load bus $i$ and time step $t$. -/
  rho : Bus → ℕ → ℝ
  /-- System AC frequency $\omega_t$ at time step $t$. -/
  omega : ℕ → ℝ

namespace DecisionTrajectory

variable {Bus : Type*} (X : DecisionTrajectory Bus)

/-- Nodal real power injection $P_{i,t} = \Re(s_{i,t})$. -/
@[expose] def P (i : Bus) (t : ℕ) : ℝ := (X.s i t).re

/-- Nodal reactive power injection $Q_{i,t} = \Im(s_{i,t})$. -/
@[expose] def Q (i : Bus) (t : ℕ) : ℝ := (X.s i t).im

/-- Sending-end branch active power flow $P_{ij,t} = \Re(S_{ij,t})$. -/
@[expose] def pLine (e : Bus × Bus) (t : ℕ) : ℝ := (X.SLine e t).re

/-- Sending-end branch reactive power flow $Q_{ij,t} = \Im(S_{ij,t})$. -/
@[expose] def qLine (e : Bus × Bus) (t : ℕ) : ℝ := (X.SLine e t).im

/-- Unfolding lemma for `DecisionTrajectory.P`. -/
theorem P_def : X.P = fun i t => (X.s i t).re := rfl

/-- Unfolding lemma for `DecisionTrajectory.Q`. -/
theorem Q_def : X.Q = fun i t => (X.s i t).im := rfl

/-- Unfolding lemma for `DecisionTrajectory.pLine`. -/
theorem pLine_def : X.pLine = fun e t => (X.SLine e t).re := rfl

/-- Unfolding lemma for `DecisionTrajectory.qLine`. -/
theorem qLine_def : X.qLine = fun e t => (X.SLine e t).im := rfl

/-- Simplification lemma for applied nodal real power injection `X.P i t`. -/
@[simp]
theorem P_apply (i : Bus) (t : ℕ) : X.P i t = (X.s i t).re := rfl

/-- Simplification lemma for applied nodal reactive power injection `X.Q i t`. -/
@[simp]
theorem Q_apply (i : Bus) (t : ℕ) : X.Q i t = (X.s i t).im := rfl

/-- Simplification lemma for applied branch active power flow `X.pLine e t`. -/
@[simp]
theorem pLine_apply (e : Bus × Bus) (t : ℕ) : X.pLine e t = (X.SLine e t).re := rfl

/-- Simplification lemma for applied branch reactive power flow `X.qLine e t`. -/
@[simp]
theorem qLine_apply (e : Bus × Bus) (t : ℕ) : X.qLine e t = (X.SLine e t).im := rfl

end DecisionTrajectory

/-- Affine/convex combination $a X + b Y$ of two decision trajectories `X` and `Y` with real
weights `a b : ℝ`. -/
@[expose] def comboTrajectory {Bus : Type*} (a b : ℝ) (X Y : DecisionTrajectory Bus) :
    DecisionTrajectory Bus where
  s i t := (a : ℂ) * X.s i t + (b : ℂ) * Y.s i t
  v i t := a * X.v i t + b * Y.v i t
  SLine e t := (a : ℂ) * X.SLine e t + (b : ℂ) * Y.SLine e t
  lLine e t := a * X.lLine e t + b * Y.lLine e t
  fuel i t := a * X.fuel i t + b * Y.fuel i t
  soc i t := a * X.soc i t + b * Y.soc i t
  pCh i t := a * X.pCh i t + b * Y.pCh i t
  pDis i t := a * X.pDis i t + b * Y.pDis i t
  kappa i t := a * X.kappa i t + b * Y.kappa i t
  rho i t := a * X.rho i t + b * Y.rho i t
  omega t := a * X.omega t + b * Y.omega t

/-- Complex nodal power injection of `comboTrajectory`. -/
@[simp]
theorem comboTrajectory_s {Bus : Type*} (a b : ℝ) (X Y : DecisionTrajectory Bus)
    (i : Bus) (t : ℕ) :
    (comboTrajectory a b X Y).s i t = (a : ℂ) * X.s i t + (b : ℂ) * Y.s i t := by
  unfold comboTrajectory; rfl

/-- Nodal real power injection of `comboTrajectory`. -/
theorem comboTrajectory_P {Bus : Type*} (a b : ℝ) (X Y : DecisionTrajectory Bus)
    (i : Bus) (t : ℕ) :
    (comboTrajectory a b X Y).P i t = a * X.P i t + b * Y.P i t := by
  simp only [DecisionTrajectory.P_apply, comboTrajectory_s, Complex.add_re, Complex.re_ofReal_mul]

/-- Nodal reactive power injection of `comboTrajectory`. -/
theorem comboTrajectory_Q {Bus : Type*} (a b : ℝ) (X Y : DecisionTrajectory Bus)
    (i : Bus) (t : ℕ) :
    (comboTrajectory a b X Y).Q i t = a * X.Q i t + b * Y.Q i t := by
  simp only [DecisionTrajectory.Q_apply, comboTrajectory_s, Complex.add_im, Complex.im_ofReal_mul]

/-- Complex sending-end branch power flow of `comboTrajectory`. -/
@[simp]
theorem comboTrajectory_SLine {Bus : Type*} (a b : ℝ) (X Y : DecisionTrajectory Bus)
    (e : Bus × Bus) (t : ℕ) :
    (comboTrajectory a b X Y).SLine e t = (a : ℂ) * X.SLine e t + (b : ℂ) * Y.SLine e t := by
  unfold comboTrajectory; rfl

/-- Sending-end branch active power flow of `comboTrajectory`. -/
theorem comboTrajectory_pLine {Bus : Type*} (a b : ℝ) (X Y : DecisionTrajectory Bus)
    (e : Bus × Bus) (t : ℕ) :
    (comboTrajectory a b X Y).pLine e t = a * X.pLine e t + b * Y.pLine e t := by
  simp only [DecisionTrajectory.pLine_apply, comboTrajectory_SLine, Complex.add_re,
    Complex.re_ofReal_mul]

/-- Sending-end branch reactive power flow of `comboTrajectory`. -/
theorem comboTrajectory_qLine {Bus : Type*} (a b : ℝ) (X Y : DecisionTrajectory Bus)
    (e : Bus × Bus) (t : ℕ) :
    (comboTrajectory a b X Y).qLine e t = a * X.qLine e t + b * Y.qLine e t := by
  simp only [DecisionTrajectory.qLine_apply, comboTrajectory_SLine, Complex.add_im,
    Complex.im_ofReal_mul]

/-- Squared nodal voltage magnitude of `comboTrajectory`. -/
@[simp]
theorem comboTrajectory_v {Bus : Type*} (a b : ℝ) (X Y : DecisionTrajectory Bus)
    (i : Bus) (t : ℕ) :
    (comboTrajectory a b X Y).v i t = a * X.v i t + b * Y.v i t := by
  unfold comboTrajectory; rfl

/-- Squared branch current magnitude of `comboTrajectory`. -/
@[simp]
theorem comboTrajectory_lLine {Bus : Type*} (a b : ℝ) (X Y : DecisionTrajectory Bus)
    (e : Bus × Bus) (t : ℕ) :
    (comboTrajectory a b X Y).lLine e t = a * X.lLine e t + b * Y.lLine e t := by
  unfold comboTrajectory; rfl

/-- Remaining MT fuel of `comboTrajectory`. -/
@[simp]
theorem comboTrajectory_fuel {Bus : Type*} (a b : ℝ) (X Y : DecisionTrajectory Bus)
    (i : Bus) (t : ℕ) :
    (comboTrajectory a b X Y).fuel i t = a * X.fuel i t + b * Y.fuel i t := by
  unfold comboTrajectory; rfl

/-- ESS state of charge of `comboTrajectory`. -/
@[simp]
theorem comboTrajectory_soc {Bus : Type*} (a b : ℝ) (X Y : DecisionTrajectory Bus)
    (i : Bus) (t : ℕ) :
    (comboTrajectory a b X Y).soc i t = a * X.soc i t + b * Y.soc i t := by
  unfold comboTrajectory; rfl

/-- ESS charging power of `comboTrajectory`. -/
@[simp]
theorem comboTrajectory_pCh {Bus : Type*} (a b : ℝ) (X Y : DecisionTrajectory Bus)
    (i : Bus) (t : ℕ) :
    (comboTrajectory a b X Y).pCh i t = a * X.pCh i t + b * Y.pCh i t := by
  unfold comboTrajectory; rfl

/-- ESS discharging power of `comboTrajectory`. -/
@[simp]
theorem comboTrajectory_pDis {Bus : Type*} (a b : ℝ) (X Y : DecisionTrajectory Bus)
    (i : Bus) (t : ℕ) :
    (comboTrajectory a b X Y).pDis i t = a * X.pDis i t + b * Y.pDis i t := by
  unfold comboTrajectory; rfl

/-- RES curtailment ratio of `comboTrajectory`. -/
@[simp]
theorem comboTrajectory_kappa {Bus : Type*} (a b : ℝ) (X Y : DecisionTrajectory Bus)
    (i : Bus) (t : ℕ) :
    (comboTrajectory a b X Y).kappa i t = a * X.kappa i t + b * Y.kappa i t := by
  unfold comboTrajectory; rfl

/-- Load pickup ratio of `comboTrajectory`. -/
@[simp]
theorem comboTrajectory_rho {Bus : Type*} (a b : ℝ) (X Y : DecisionTrajectory Bus)
    (i : Bus) (t : ℕ) :
    (comboTrajectory a b X Y).rho i t = a * X.rho i t + b * Y.rho i t := by
  unfold comboTrajectory; rfl

/-- System AC frequency of `comboTrajectory`. -/
@[simp]
theorem comboTrajectory_omega {Bus : Type*} (a b : ℝ) (X Y : DecisionTrajectory Bus) (t : ℕ) :
    (comboTrajectory a b X Y).omega t = a * X.omega t + b * Y.omega t := by
  unfold comboTrajectory; rfl

/-! ### Objective function and concavity -/

variable {Bus : Type*} [DecidableEq Bus]

/-- Per-step contribution to the load restoration objective at time step $t$:
$\sum_{i \in \mathcal{N}^{\mathrm{L}}} C^{\mathrm{L}}_{i,t}(\Re(s_{i,t})) +
\sum_{i \in \mathcal{N}^{\mathrm{MT}}} C^{\mathrm{MT}}_{i,t}(\Re(s_{i,t}))$. -/
@[expose] def stepObjective (G : MicrogridNetwork Bus) (params : SystemParams Bus)
    (X : DecisionTrajectory Bus) (t : ℕ) : ℝ :=
  ∑ i ∈ G.loadBuses, params.CL i t (X.s i t).re +
    ∑ i ∈ G.mtBuses, params.CMT i t (X.s i t).re

/-- Total multi-period load restoration objective function:
$J_{\mathcal{T}} = \sum_{t \in \mathcal{T}} \left(
\sum_{i \in \mathcal{N}^{\mathrm{L}}} C^{\mathrm{L}}_{i,t}(\Re(s_{i,t})) +
\sum_{i \in \mathcal{N}^{\mathrm{MT}}} C^{\mathrm{MT}}_{i,t}(\Re(s_{i,t})) \right)$. -/
@[expose] def objective (G : MicrogridNetwork Bus) (params : SystemParams Bus)
    (X : DecisionTrajectory Bus) : ℝ :=
  ∑ t ∈ timeHorizon params.T, stepObjective G params X t

/-- Unfolding lemma for `stepObjective`. -/
theorem stepObjective_def (G : MicrogridNetwork Bus) (params : SystemParams Bus)
    (X : DecisionTrajectory Bus) (t : ℕ) :
    stepObjective G params X t =
      ∑ i ∈ G.loadBuses, params.CL i t (X.s i t).re +
        ∑ i ∈ G.mtBuses, params.CMT i t (X.s i t).re := by
  unfold stepObjective; rfl

/-- Unfolding lemma for `objective`. -/
theorem objective_def (G : MicrogridNetwork Bus) (params : SystemParams Bus)
    (X : DecisionTrajectory Bus) :
    objective G params X = ∑ t ∈ timeHorizon params.T, stepObjective G params X t := by
  unfold objective; rfl

/-- The per-step objective is concave along convex combinations of trajectories under
`ValidSystemParams`. -/
theorem stepObjective_combo_ge {G : MicrogridNetwork Bus} {params : SystemParams Bus}
    (hVal : ValidSystemParams G params) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1)
    (X Y : DecisionTrajectory Bus) {t : ℕ} (ht : t ∈ timeHorizon params.T) :
    a * stepObjective G params X t + b * stepObjective G params Y t ≤
      stepObjective G params (comboTrajectory a b X Y) t := by
  simp only [stepObjective_def, comboTrajectory_s, Complex.add_re, Complex.re_ofReal_mul]
  have hL :
      a * ∑ i ∈ G.loadBuses, params.CL i t (X.s i t).re +
          b * ∑ i ∈ G.loadBuses, params.CL i t (Y.s i t).re ≤
        ∑ i ∈ G.loadBuses, params.CL i t (a * (X.s i t).re + b * (Y.s i t).re) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum (fun i hi => ?_)
    simpa only [smul_eq_mul] using
      (hVal.CL_concave t ht i hi).2 (Set.mem_univ _) (Set.mem_univ _) ha hb hab
  have hMT :
      a * ∑ i ∈ G.mtBuses, params.CMT i t (X.s i t).re +
          b * ∑ i ∈ G.mtBuses, params.CMT i t (Y.s i t).re ≤
        ∑ i ∈ G.mtBuses, params.CMT i t (a * (X.s i t).re + b * (Y.s i t).re) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum (fun i hi => ?_)
    simpa only [smul_eq_mul] using
      (hVal.CMT_concave t ht i hi).2 (Set.mem_univ _) (Set.mem_univ _) ha hb hab
  linarith

/-- The total load restoration objective $J_{\mathcal{T}}$ is concave with respect to
convex combinations of decision trajectories under `ValidSystemParams`. -/
theorem objective_combo_ge {G : MicrogridNetwork Bus} {params : SystemParams Bus}
    (hVal : ValidSystemParams G params) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1)
    (X Y : DecisionTrajectory Bus) :
    a * objective G params X + b * objective G params Y ≤
      objective G params (comboTrajectory a b X Y) := by
  simp only [objective_def, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum (fun t ht => stepObjective_combo_ge hVal ha hb hab X Y ht)

/-! ### Physical and operational constraints -/

/-- Complex DistFlow nodal power balance:
$s_{j,t} = \sum_{j \to k} S_{jk,t} - \sum_{i \to j} (S_{ij,t} - z_{ij} l_{ij,t})$
for all $j \in \mathcal{N}$ and $t \in \mathcal{T}$. -/
@[expose] def DistFlowComplexBalance (G : MicrogridNetwork Bus) (params : SystemParams Bus)
    (X : DecisionTrajectory Bus) : Prop :=
  ∀ t ∈ timeHorizon params.T, ∀ j ∈ G.buses,
    X.s j t =
      (∑ k ∈ G.outNeighbors j, X.SLine (j, k) t) -
        ∑ i ∈ G.inNeighbors j, (X.SLine (i, j) t - params.z (i, j) * (X.lLine (i, j) t : ℂ))

/-- DistFlow nodal real power balance:
$P_{j,t} = \sum_{j \to k} P_{jk,t} - \sum_{i \to j} (P_{ij,t} - r_{ij} l_{ij,t})$
for all $j \in \mathcal{N}$ and $t \in \mathcal{T}$. -/
@[expose] def DistFlowActiveBalance (G : MicrogridNetwork Bus) (params : SystemParams Bus)
    (X : DecisionTrajectory Bus) : Prop :=
  ∀ t ∈ timeHorizon params.T, ∀ j ∈ G.buses,
    X.P j t =
      (∑ k ∈ G.outNeighbors j, X.pLine (j, k) t) -
        ∑ i ∈ G.inNeighbors j, (X.pLine (i, j) t - params.r (i, j) * X.lLine (i, j) t)

/-- DistFlow nodal reactive power balance:
$Q_{j,t} = \sum_{j \to k} Q_{jk,t} - \sum_{i \to j} (Q_{ij,t} - x_{ij} l_{ij,t})$
for all $j \in \mathcal{N}$ and $t \in \mathcal{T}$. -/
@[expose] def DistFlowReactiveBalance (G : MicrogridNetwork Bus) (params : SystemParams Bus)
    (X : DecisionTrajectory Bus) : Prop :=
  ∀ t ∈ timeHorizon params.T, ∀ j ∈ G.buses,
    X.Q j t =
      (∑ k ∈ G.outNeighbors j, X.qLine (j, k) t) -
        ∑ i ∈ G.inNeighbors j, (X.qLine (i, j) t - params.x (i, j) * X.lLine (i, j) t)

/-- Equivalence between complex DistFlow nodal balance and the pair of real and reactive DistFlow
nodal balance equations. -/
theorem distFlowComplexBalance_iff_re_im (G : MicrogridNetwork Bus) (params : SystemParams Bus)
    (X : DecisionTrajectory Bus) :
    DistFlowComplexBalance G params X ↔
      DistFlowActiveBalance G params X ∧ DistFlowReactiveBalance G params X := by
  simp only [DistFlowComplexBalance, DistFlowActiveBalance, DistFlowReactiveBalance,
    DecisionTrajectory.P_apply, DecisionTrajectory.Q_apply, DecisionTrajectory.pLine_apply,
    DecisionTrajectory.qLine_apply, SystemParams.r_apply, SystemParams.x_apply]
  constructor
  · intro h
    refine ⟨fun t ht j hj => ?_, fun t ht j hj => ?_⟩
    · have hc := congrArg Complex.re (h t ht j hj)
      simpa only [Complex.sub_re, Complex.re_sum, Complex.re_mul_ofReal] using hc
    · have hc := congrArg Complex.im (h t ht j hj)
      simpa only [Complex.sub_im, Complex.im_sum, Complex.im_mul_ofReal] using hc
  · rintro ⟨hRe, hIm⟩ t ht j hj
    apply Complex.ext
    · simpa only [Complex.sub_re, Complex.re_sum, Complex.re_mul_ofReal] using hRe t ht j hj
    · simpa only [Complex.sub_im, Complex.im_sum, Complex.im_mul_ofReal] using hIm t ht j hj

/-- DistFlow branch voltage drop equation:
$v_{j,t} = v_{i,t} - 2 \Re(\bar{z}_{ij} S_{ij,t}) + |z_{ij}|^2 l_{ij,t}$
for all $(i, j) \in \mathcal{E}$ and $t \in \mathcal{T}$. -/
@[expose] def DistFlowVoltageDrop (G : MicrogridNetwork Bus) (params : SystemParams Bus)
    (X : DecisionTrajectory Bus) : Prop :=
  ∀ t ∈ timeHorizon params.T, ∀ e ∈ G.lines,
    X.v e.2 t =
      X.v e.1 t - 2 * (starRingEnd ℂ (params.z e) * X.SLine e t).re +
        Complex.normSq (params.z e) * X.lLine e t

/-- Real/imaginary coordinate form of the DistFlow branch voltage drop equation:
$v_{j,t} = v_{i,t} - 2(r_{ij} P_{ij,t} + x_{ij} Q_{ij,t}) + (r_{ij}^2 + x_{ij}^2) l_{ij,t}$. -/
theorem distFlowVoltageDrop_iff_re_im (G : MicrogridNetwork Bus) (params : SystemParams Bus)
    (X : DecisionTrajectory Bus) :
    DistFlowVoltageDrop G params X ↔
      ∀ t ∈ timeHorizon params.T, ∀ e ∈ G.lines,
        X.v e.2 t =
          X.v e.1 t - 2 * (params.r e * (X.SLine e t).re + params.x e * (X.SLine e t).im) +
            (params.r e ^ 2 + params.x e ^ 2) * X.lLine e t := by
  have hre (t : ℕ) (e : Bus × Bus) :
      (starRingEnd ℂ (params.z e) * X.SLine e t).re =
        params.r e * (X.SLine e t).re + params.x e * (X.SLine e t).im := by
    simp only [Complex.mul_re, Complex.conj_re, Complex.conj_im, SystemParams.r_apply,
      SystemParams.x_apply]
    ring
  have hsq (e : Bus × Bus) :
      Complex.normSq (params.z e) = params.r e ^ 2 + params.x e ^ 2 := by
    simp only [Complex.normSq_apply, SystemParams.r_apply, SystemParams.x_apply, sq]
  constructor <;> intro h t ht e he
  · rw [← hre t e, ← hsq e]
    exact h t ht e he
  · rw [hre t e, hsq e]
    exact h t ht e he

/-- Nonconvex quadratic DistFlow branch apparent power relation:
$v_{i,t} l_{ij,t} = |S_{ij,t}|^2$ for all $(i, j) \in \mathcal{E}$ and $t \in \mathcal{T}$. -/
@[expose] def DistFlowBranchApparentPower (G : MicrogridNetwork Bus) (params : SystemParams Bus)
    (X : DecisionTrajectory Bus) : Prop :=
  ∀ t ∈ timeHorizon params.T, ∀ e ∈ G.lines,
    X.v e.1 t * X.lLine e t = Complex.normSq (X.SLine e t)

/-- Real/imaginary coordinate form of the DistFlow branch apparent power relation:
$v_{i,t} l_{ij,t} = P_{ij,t}^2 + Q_{ij,t}^2$. -/
theorem distFlowBranchApparentPower_iff_re_im (G : MicrogridNetwork Bus)
    (params : SystemParams Bus) (X : DecisionTrajectory Bus) :
    DistFlowBranchApparentPower G params X ↔
      ∀ t ∈ timeHorizon params.T, ∀ e ∈ G.lines,
        X.v e.1 t * X.lLine e t = (X.SLine e t).re ^ 2 + (X.SLine e t).im ^ 2 := by
  have hsq (e : Bus × Bus) (t : ℕ) :
      Complex.normSq (X.SLine e t) = (X.SLine e t).re ^ 2 + (X.SLine e t).im ^ 2 := by
    simp only [Complex.normSq_apply, sq]
  constructor <;> intro h t ht e he
  · rw [← hsq e t]
    exact h t ht e he
  · rw [hsq e t]
    exact h t ht e he

/-- Complete nonlinear AC DistFlow power flow constraints on the radial microgrid. -/
@[expose] def DistFlowConstraints (G : MicrogridNetwork Bus) (params : SystemParams Bus)
    (X : DecisionTrajectory Bus) : Prop :=
  DistFlowComplexBalance G params X ∧ DistFlowVoltageDrop G params X ∧
    DistFlowBranchApparentPower G params X

/-- Unfolding lemma for `DistFlowConstraints`. -/
theorem distFlowConstraints_iff (G : MicrogridNetwork Bus) (params : SystemParams Bus)
    (X : DecisionTrajectory Bus) :
    DistFlowConstraints G params X ↔
      DistFlowComplexBalance G params X ∧ DistFlowVoltageDrop G params X ∧
        DistFlowBranchApparentPower G params X :=
  Iff.rfl

/-- Nodal squared voltage magnitude limits $0 \le v_{i,t}$ and
$\underline{v} \le v_{i,t} \le \bar{v}$ for all $i \in \mathcal{N}$ and $t \in \mathcal{T}$. -/
@[expose] def VoltageConstraints (G : MicrogridNetwork Bus) (params : SystemParams Bus)
    (X : DecisionTrajectory Bus) : Prop :=
  ∀ t ∈ timeHorizon params.T, ∀ i ∈ G.buses,
    0 ≤ X.v i t ∧ params.vMin ≤ X.v i t ∧ X.v i t ≤ params.vMax

/-- Transmission line squared current magnitude limits $0 \le l_{ij,t} \le \bar{l}_{ij}$ for all
$(i, j) \in \mathcal{E}$ and $t \in \mathcal{T}$. -/
@[expose] def CurrentConstraints (G : MicrogridNetwork Bus) (params : SystemParams Bus)
    (X : DecisionTrajectory Bus) : Prop :=
  ∀ t ∈ timeHorizon params.T, ∀ e ∈ G.lines, 0 ≤ X.lLine e t ∧ X.lLine e t ≤ params.lMax e

/-- Microturbine real power generation bounds
$\underline{P}^{\mathrm{MT}}_i \le \Re(s_{i,t}) \le \bar{P}^{\mathrm{MT}}_i$ for all
$i \in \mathcal{N}^{\mathrm{MT}}$ and $t \in \mathcal{T}$. -/
@[expose] def MTPowerBounds (G : MicrogridNetwork Bus) (params : SystemParams Bus)
    (X : DecisionTrajectory Bus) : Prop :=
  ∀ t ∈ timeHorizon params.T, ∀ i ∈ G.mtBuses,
    params.pMTMin i ≤ (X.s i t).re ∧ (X.s i t).re ≤ params.pMTMax i

/-- Microturbine active power ramp-rate constraints:
$\underline{P}^{\mathrm{MT}}_{\mathrm{rd}} \le \Re(s_{i,t}) - \Re(s_{i,t-1}) \le
\bar{P}^{\mathrm{MT}}_{\mathrm{ru}}$ for $t \in \mathcal{T} \setminus \{1\}$, and
$\Re(s_{i,1}) \le \bar{P}^{\mathrm{MT}}_{\mathrm{ru}}$ at $t = 1$. -/
@[expose] def MTRampConstraints (G : MicrogridNetwork Bus) (params : SystemParams Bus)
    (X : DecisionTrajectory Bus) : Prop :=
  (∀ i ∈ G.mtBuses, ∀ t ∈ timeHorizon params.T, t ≠ 1 →
    params.pMTRampDown ≤ (X.s i t).re - (X.s i (t - 1)).re ∧
      (X.s i t).re - (X.s i (t - 1)).re ≤ params.pMTRampUp) ∧
  (∀ i ∈ G.mtBuses, 1 ∈ timeHorizon params.T → (X.s i 1).re ≤ params.pMTRampUp)

/-- Cumulative microturbine fuel expenditure bound
$\left(\sum_{t \in \mathcal{T}} \Re(s_{i,t})\right) \tau_i \le E_i$ for all
$i \in \mathcal{N}^{\mathrm{MT}}$. -/
@[expose] def MTTotalFuelConstraint (G : MicrogridNetwork Bus) (params : SystemParams Bus)
    (X : DecisionTrajectory Bus) : Prop :=
  ∀ i ∈ G.mtBuses, (∑ t ∈ timeHorizon params.T, (X.s i t).re) * params.tau i ≤ params.initFuel i

/-- Recursive microturbine remaining-fuel evolution:
$\zeta_{i,0} = E_i$, $\zeta_{i,t} = \zeta_{i,t-1} - \tau_i \Re(s_{i,t})$ for all
$t \in \mathcal{T}$, and terminal nonnegativity $\zeta_{i,T} \ge 0$. -/
@[expose] def MTFuelEvolution (G : MicrogridNetwork Bus) (params : SystemParams Bus)
    (X : DecisionTrajectory Bus) : Prop :=
  ∀ i ∈ G.mtBuses,
    X.fuel i 0 = params.initFuel i ∧
    (∀ t ∈ timeHorizon params.T, X.fuel i t = X.fuel i (t - 1) - params.tau i * (X.s i t).re) ∧
    0 ≤ X.fuel i params.T

/-- Exact telescoping formula for the recursive microturbine remaining-fuel state:
if $\zeta_0 = E$ and $\zeta_t = \zeta_{t-1} - \tau P_t$ for all $t \in \mathcal{T}$, then for
every $t \le T$, $\zeta_t = E - \tau \sum_{k \in [1, t]_{\mathbb{Z}}} P_k$. -/
theorem mtFuel_telescope {fuel : ℕ → ℝ} {P : ℕ → ℝ} {E tau : ℝ} {T : ℕ}
    (hInit : fuel 0 = E)
    (hStep : ∀ t ∈ timeHorizon T, fuel t = fuel (t - 1) - tau * P t)
    {t : ℕ} (ht : t ≤ T) :
    fuel t = E - tau * ∑ k ∈ Finset.Icc 1 t, P k := by
  induction t with
  | zero => simp [hInit]
  | succ m ih =>
    have hmT : m ≤ T := Nat.le_of_succ_le ht
    have hm_mem : m + 1 ∈ timeHorizon T := mem_timeHorizon.mpr ⟨Nat.succ_pos m, ht⟩
    rw [hStep (m + 1) hm_mem, Nat.add_sub_cancel, ih hmT,
      Finset.sum_Icc_succ_top (Nat.succ_pos m)]
    ring

/-- Terminal fuel nonnegativity $\zeta_T \ge 0$ under the recursive evolution is equivalent to
the cumulative fuel bound $\left(\sum_{t \in \mathcal{T}} P_t\right) \tau \le E$. -/
theorem mtFuel_terminal_nonneg_iff {fuel : ℕ → ℝ} {P : ℕ → ℝ} {E tau : ℝ} {T : ℕ}
    (hInit : fuel 0 = E)
    (hStep : ∀ t ∈ timeHorizon T, fuel t = fuel (t - 1) - tau * P t) :
    0 ≤ fuel T ↔ (∑ t ∈ timeHorizon T, P t) * tau ≤ E := by
  rw [mtFuel_telescope hInit hStep le_rfl]
  have hIcc : Finset.Icc 1 T = timeHorizon T := rfl
  rw [hIcc]
  constructor <;> intro h <;> linarith

/-- Equivalence between the recursive microturbine fuel evolution `MTFuelEvolution` (existentially
quantified over the auxiliary fuel state trajectory) and the cumulative microturbine fuel
constraint `MTTotalFuelConstraint`. -/
theorem mtFuelEvolution_iff_totalFuel (G : MicrogridNetwork Bus)
    (params : SystemParams Bus) (X : DecisionTrajectory Bus) :
    (∃ fuel : Bus → ℕ → ℝ, MTFuelEvolution G params { X with fuel := fuel }) ↔
      MTTotalFuelConstraint G params X := by
  constructor
  · rintro ⟨fuel, hEvol⟩ i hi
    rcases hEvol i hi with ⟨hInit, hStep, hTerm⟩
    exact (mtFuel_terminal_nonneg_iff hInit hStep).mp hTerm
  · intro hTot
    refine ⟨fun i t => params.initFuel i - params.tau i * ∑ k ∈ Finset.Icc 1 t, (X.s i k).re, ?_⟩
    intro i hi
    refine ⟨by simp, ?_, ?_⟩
    · intro t ht
      rw [mem_timeHorizon] at ht
      dsimp only
      have hm : t - 1 + 1 = t := Nat.sub_add_cancel ht.1
      have hsum :
          ∑ k ∈ Finset.Icc 1 t, (X.s i k).re =
            (∑ k ∈ Finset.Icc 1 (t - 1), (X.s i k).re) + (X.s i t).re := by
        calc
          ∑ k ∈ Finset.Icc 1 t, (X.s i k).re
            = ∑ k ∈ Finset.Icc 1 (t - 1 + 1), (X.s i k).re := by rw [hm]
          _ = (∑ k ∈ Finset.Icc 1 (t - 1), (X.s i k).re) + (X.s i (t - 1 + 1)).re :=
            Finset.sum_Icc_succ_top (by omega) _
          _ = (∑ k ∈ Finset.Icc 1 (t - 1), (X.s i k).re) + (X.s i t).re := by rw [hm]
      rw [hsum]
      ring
    · have hIcc : Finset.Icc 1 params.T = timeHorizon params.T := rfl
      dsimp only
      rw [hIcc]
      linarith [hTot i hi]

/-- Energy storage system charge/discharge bounds and complementarity constraint:
$0 \le P^{\mathrm{dis}}_{i,t} \le \bar{P}^{\mathrm{dis}}_i$,
$0 \le P^{\mathrm{ch}}_{i,t} \le \bar{P}^{\mathrm{ch}}_i$, and
$P^{\mathrm{ch}}_{i,t} P^{\mathrm{dis}}_{i,t} = 0$ for all $i \in \mathcal{N}^{\mathrm{ESS}}$ and
$t \in \mathcal{T}$. -/
@[expose] def ESSComplementarityConstraints (G : MicrogridNetwork Bus) (params : SystemParams Bus)
    (X : DecisionTrajectory Bus) : Prop :=
  ∀ t ∈ timeHorizon params.T, ∀ i ∈ G.essBuses,
    (0 ≤ X.pDis i t ∧ X.pDis i t ≤ params.pDisMax i) ∧
    (0 ≤ X.pCh i t ∧ X.pCh i t ≤ params.pChMax i) ∧ X.pCh i t * X.pDis i t = 0

/-- Under nonnegativity of charge and discharge powers ($0 \le P^{\mathrm{ch}}$ and
$0 \le P^{\mathrm{dis}}$), the inequality form $P^{\mathrm{ch}} P^{\mathrm{dis}} \le 0$ is
equivalent to exact complementarity $P^{\mathrm{ch}} P^{\mathrm{dis}} = 0$. -/
theorem ess_complementarity_iff_mul_nonpos {pCh pDis : ℝ}
    (hCh : 0 ≤ pCh) (hDis : 0 ≤ pDis) :
    pCh * pDis ≤ 0 ↔ pCh * pDis = 0 := by
  have hnonneg : 0 ≤ pCh * pDis := mul_nonneg hCh hDis
  constructor <;> intro h <;> linarith

/-- Under `ESSComplementarityConstraints`, at every time step $t \in \mathcal{T}$ and ESS bus
$i \in \mathcal{N}^{\mathrm{ESS}}$, either the charging power vanishes ($P^{\mathrm{ch}}_{i,t} = 0$)
or the discharging power vanishes ($P^{\mathrm{dis}}_{i,t} = 0$). -/
theorem essComplementarityConstraints_eq_zero_or_eq_zero {G : MicrogridNetwork Bus}
    {params : SystemParams Bus} {X : DecisionTrajectory Bus}
    (hComp : ESSComplementarityConstraints G params X)
    {t : ℕ} (ht : t ∈ timeHorizon params.T) {i : Bus} (hi : i ∈ G.essBuses) :
    X.pCh i t = 0 ∨ X.pDis i t = 0 :=
  mul_eq_zero.mp (hComp t ht i hi).2.2

/-- Net real power injection of an ESS into the microgrid:
$\Re(s_{i,t}) = P^{\mathrm{dis}}_{i,t} - P^{\mathrm{ch}}_{i,t}$ for all
$i \in \mathcal{N}^{\mathrm{ESS}}$ and $t \in \mathcal{T}$. -/
@[expose] def ESSNetInjectionConstraint (G : MicrogridNetwork Bus) (params : SystemParams Bus)
    (X : DecisionTrajectory Bus) : Prop :=
  ∀ t ∈ timeHorizon params.T, ∀ i ∈ G.essBuses, (X.s i t).re = X.pDis i t - X.pCh i t

/-- State-of-charge (SoC) dynamics and bounds for each ESS $i \in \mathcal{N}^{\mathrm{ESS}}$:
initial condition $\mathcal{S}_{i,0} = \mathcal{S}^{\mathrm{init}}_i$,
$\mathcal{S}_{i,t} = \mathcal{S}_{i,t-1} + \eta^{\mathrm{ch}}_i P^{\mathrm{ch}}_{i,t} \Delta t -
\frac{1}{\eta^{\mathrm{dis}}_i} P^{\mathrm{dis}}_{i,t} \Delta t$ for all $t \in \mathcal{T}$, and
capacity bounds $\mathcal{S}_{i,t} \in [\underline{\mathcal{S}}_i, \bar{\mathcal{S}}_i]$ for
all $t \in \mathcal{T}$. -/
@[expose] def ESSSoCEvolution (G : MicrogridNetwork Bus) (params : SystemParams Bus)
    (X : DecisionTrajectory Bus) : Prop :=
  ∀ i ∈ G.essBuses,
    X.soc i 0 = params.socInit i ∧
    (∀ t ∈ timeHorizon params.T,
      X.soc i t =
        X.soc i (t - 1) + params.etaCh i * X.pCh i t * params.deltaT -
          (1 / params.etaDis i) * X.pDis i t * params.deltaT) ∧
    (∀ t ∈ timeHorizon params.T, params.socMin i ≤ X.soc i t ∧ X.soc i t ≤ params.socMax i)

/-- Exact telescoping formula for the ESS state of charge $\mathcal{S}_{i,t}$ over the planning
horizon: for every $t \le T$,
$\mathcal{S}_{i,t} = \mathcal{S}^{\mathrm{init}}_i +
\sum_{k \in [1, t]_{\mathbb{Z}}}
\left(\eta^{\mathrm{ch}}_i P^{\mathrm{ch}}_{i,k} \Delta t -
\frac{1}{\eta^{\mathrm{dis}}_i} P^{\mathrm{dis}}_{i,k} \Delta t\right)$. -/
theorem essSoC_telescope {soc pCh pDis : ℕ → ℝ} {socInit etaCh etaDis deltaT : ℝ} {T : ℕ}
    (hInit : soc 0 = socInit)
    (hStep : ∀ t ∈ timeHorizon T,
      soc t = soc (t - 1) + etaCh * pCh t * deltaT - (1 / etaDis) * pDis t * deltaT)
    {t : ℕ} (ht : t ≤ T) :
    soc t =
      socInit +
        ∑ k ∈ Finset.Icc 1 t, (etaCh * pCh k * deltaT - (1 / etaDis) * pDis k * deltaT) := by
  induction t with
  | zero => simp [hInit]
  | succ m ih =>
    have hmT : m ≤ T := Nat.le_of_succ_le ht
    have hm_mem : m + 1 ∈ timeHorizon T := mem_timeHorizon.mpr ⟨Nat.succ_pos m, ht⟩
    rw [hStep (m + 1) hm_mem, Nat.add_sub_cancel, ih hmT,
      Finset.sum_Icc_succ_top (Nat.succ_pos m)]
    ring

/-- Renewable energy source (RES) active power injection and curtailment ratio constraint:
$\kappa_{i,t} \in [0, 1]$ and $\Re(s_{i,t}) = (1 - \kappa_{i,t}) \hat{P}^{\mathrm{RES}}_{i,t}$
for all $i \in \mathcal{N}^{\mathrm{RES}}$ and $t \in \mathcal{T}$. -/
@[expose] def RESConstraints (G : MicrogridNetwork Bus) (params : SystemParams Bus)
    (X : DecisionTrajectory Bus) : Prop :=
  ∀ t ∈ timeHorizon params.T, ∀ i ∈ G.resBuses,
    (0 ≤ X.kappa i t ∧ X.kappa i t ≤ 1) ∧
    (X.s i t).re = (1 - X.kappa i t) * params.pRESForecast i t

/-- Under `RESConstraints` and a nonnegative RES active power forecast
$\hat{P}^{\mathrm{RES}}_{i,t} \ge 0$, the injected RES real power lies in
$[0, \hat{P}^{\mathrm{RES}}_{i,t}]$. -/
theorem res_power_bounds_of_nonneg_forecast {G : MicrogridNetwork Bus} {params : SystemParams Bus}
    {X : DecisionTrajectory Bus} (hRES : RESConstraints G params X)
    {t : ℕ} (ht : t ∈ timeHorizon params.T) {i : Bus} (hi : i ∈ G.resBuses)
    (hForecast : 0 ≤ params.pRESForecast i t) :
    0 ≤ (X.s i t).re ∧ (X.s i t).re ≤ params.pRESForecast i t := by
  rcases hRES t ht i hi with ⟨⟨hk0, hk1⟩, hP⟩
  rw [hP]
  exact ⟨mul_nonneg (by linarith) hForecast, by nlinarith⟩

/-- Inverter reactive power capacity constraint $|\Im(s_{i,t})| \le \bar{Q}_i$ for all
$i \in \mathcal{N}^{\mathrm{MT}} \cup \mathcal{N}^{\mathrm{ESS}} \cup \mathcal{N}^{\mathrm{RES}}$
and $t \in \mathcal{T}$. -/
@[expose] def ReactivePowerConstraints (G : MicrogridNetwork Bus) (params : SystemParams Bus)
    (X : DecisionTrajectory Bus) : Prop :=
  ∀ t ∈ timeHorizon params.T, ∀ i ∈ G.inverterBuses, |(X.s i t).im| ≤ params.qMax i

/-- Equivalent two-sided linear inequality form $-\bar{Q}_i \le \Im(s_{i,t}) \le \bar{Q}_i$ of
`ReactivePowerConstraints`. -/
theorem reactivePowerConstraints_iff (G : MicrogridNetwork Bus) (params : SystemParams Bus)
    (X : DecisionTrajectory Bus) :
    ReactivePowerConstraints G params X ↔
      ∀ t ∈ timeHorizon params.T, ∀ i ∈ G.inverterBuses,
        -params.qMax i ≤ (X.s i t).im ∧ (X.s i t).im ≤ params.qMax i := by
  simp only [ReactivePowerConstraints, abs_le]

/-- Droop-controlled inverter frequency/active-power and voltage/reactive-power coupling and
internal frequency regulation bounds:
$\omega_t = \omega_i^* - k_P (\Re(s_{i,t}) - P_i^*)$ and
$\sqrt{v_{i,t}} = \sqrt{v_i^*} - k_Q (\Im(s_{i,t}) - Q_i^*)$ for all
$i \in \mathcal{N}^{\mathrm{droop}}$, together with $\underline{\omega} \le \omega_t \le
\bar{\omega}$, for all $t \in \mathcal{T}$. -/
@[expose] def DroopConstraints (G : MicrogridNetwork Bus) (params : SystemParams Bus)
    (X : DecisionTrajectory Bus) : Prop :=
  ∀ t ∈ timeHorizon params.T,
    (∀ i ∈ G.droopBuses,
      X.omega t = params.omegaStar i - params.kP * ((X.s i t).re - params.pStar i) ∧
      Real.sqrt (X.v i t) =
        Real.sqrt (params.vStar i) - params.kQ * ((X.s i t).im - params.qStar i)) ∧
    params.omegaMin ≤ X.omega t ∧ X.omega t ≤ params.omegaMax

/-- Unfolding lemma for `DroopConstraints`. -/
theorem droopConstraints_iff (G : MicrogridNetwork Bus) (params : SystemParams Bus)
    (X : DecisionTrajectory Bus) :
    DroopConstraints G params X ↔
      ∀ t ∈ timeHorizon params.T,
        (∀ i ∈ G.droopBuses,
          X.omega t = params.omegaStar i - params.kP * ((X.s i t).re - params.pStar i) ∧
          Real.sqrt (X.v i t) =
            Real.sqrt (params.vStar i) - params.kQ * ((X.s i t).im - params.qStar i)) ∧
        params.omegaMin ≤ X.omega t ∧ X.omega t ≤ params.omegaMax :=
  Iff.rfl

/-- Load demand pickup ratio, constant power factor, and almost-monotonic load restoration
constraints: $\rho_{i,t} \in [0, 1]$, $\Re(s_{i,t}) = -\rho_{i,t} \hat{P}^{\mathrm{L}}_{i,t}$,
$\Im(s_{i,t}) = -\rho_{i,t} \hat{Q}^{\mathrm{L}}_{i,t}$ for all $i \in \mathcal{N}^{\mathrm{L}}$
and $t \in \mathcal{T}$, and $\rho_{i,t} - \rho_{i,t-1} \ge -\epsilon$ for all
$t \in \mathcal{T} \setminus \{1\}$. -/
@[expose] def LoadConstraints (G : MicrogridNetwork Bus) (params : SystemParams Bus)
    (X : DecisionTrajectory Bus) : Prop :=
  (∀ t ∈ timeHorizon params.T, ∀ i ∈ G.loadBuses,
    (0 ≤ X.rho i t ∧ X.rho i t ≤ 1) ∧
    (X.s i t).re = -(X.rho i t * params.pLoadForecast i t) ∧
    (X.s i t).im = -(X.rho i t * params.qLoadForecast i t)) ∧
  (∀ i ∈ G.loadBuses, ∀ t ∈ timeHorizon params.T, t ≠ 1 →
    -params.epsilon ≤ X.rho i t - X.rho i (t - 1))

/-- Under `LoadConstraints`, the per-step objective at step $t \in \mathcal{T}$ can be written
directly in terms of the load pickup ratios $\rho_{i,t}$ and MT active power injections
$\Re(s_{i,t})$. -/
theorem stepObjective_eq_of_loadConstraints {G : MicrogridNetwork Bus} {params : SystemParams Bus}
    {X : DecisionTrajectory Bus} (hLoad : LoadConstraints G params X)
    {t : ℕ} (ht : t ∈ timeHorizon params.T) :
    stepObjective G params X t =
      ∑ i ∈ G.loadBuses, params.CL i t (-(X.rho i t * params.pLoadForecast i t)) +
        ∑ i ∈ G.mtBuses, params.CMT i t (X.s i t).re := by
  rw [stepObjective_def]
  congr 1
  exact Finset.sum_congr rfl (fun i hi => by rw [(hLoad.1 t ht i hi).2.1])

/-- Multi-step telescoping lower bound for the almost-monotonic load pickup constraint:
if $\rho_{i,t} - \rho_{i,t-1} \ge -\epsilon$ for all $t \in \mathcal{T} \setminus \{1\}$, then
for any two time steps $t_1 \le t_2$ in $\mathcal{T}$,
$\rho_{i,t_2} \ge \rho_{i,t_1} - (t_2 - t_1) \epsilon$. -/
theorem rho_telescope_lower_bound {rho : ℕ → ℝ} {epsilon : ℝ} {T : ℕ}
    (hMono : ∀ t ∈ timeHorizon T, t ≠ 1 → -epsilon ≤ rho t - rho (t - 1))
    {t₁ t₂ : ℕ} (ht₁ : t₁ ∈ timeHorizon T) (ht₂ : t₂ ∈ timeHorizon T) (hle : t₁ ≤ t₂) :
    rho t₁ - (t₂ - t₁ : ℕ) * epsilon ≤ rho t₂ := by
  rw [mem_timeHorizon] at ht₁ ht₂
  induction t₂, hle using Nat.le_induction with
  | base => simp
  | succ m hm ih =>
    have hmT : m ≤ T := Nat.le_of_succ_le ht₂.2
    have hsucc_mem : m + 1 ∈ timeHorizon T := mem_timeHorizon.mpr ⟨by omega, ht₂.2⟩
    have hstep := hMono (m + 1) hsucc_mem (by omega)
    simp only [Nat.add_sub_cancel] at hstep
    have hih := ih ⟨by omega, hmT⟩
    have hcast : ((m + 1 - t₁ : ℕ) : ℝ) = ((m - t₁ : ℕ) : ℝ) + 1 := by
      rw [Nat.sub_add_comm hm]; push_cast; ring
    rw [hcast]
    linarith

/-! ### Full multi-period load restoration optimization problem -/

/-- Complete feasibility predicate for the islanded microgrid load restoration problem,
requiring satisfaction of all DistFlow, voltage, current, microturbine, energy storage,
renewable curtailment, inverter reactive power, droop, and load pickup constraints over the
planning horizon $\mathcal{T}$. -/
structure IsFeasibleLoadRestoration (G : MicrogridNetwork Bus) (params : SystemParams Bus)
    (X : DecisionTrajectory Bus) : Prop where
  /-- Nonlinear AC DistFlow equations hold on all buses and lines. -/
  distFlow : DistFlowConstraints G params X
  /-- Nodal squared voltage magnitude limits hold on all buses. -/
  voltage : VoltageConstraints G params X
  /-- Branch squared current magnitude limits hold on all lines. -/
  current : CurrentConstraints G params X
  /-- Microturbine active power output bounds hold on all MT buses. -/
  mtPower : MTPowerBounds G params X
  /-- Microturbine ramp-up and ramp-down constraints hold on all MT buses. -/
  mtRamp : MTRampConstraints G params X
  /-- Microturbine cumulative fuel constraint holds on all MT buses. -/
  mtTotalFuel : MTTotalFuelConstraint G params X
  /-- Microturbine recursive remaining-fuel evolution holds on all MT buses. -/
  mtFuel : MTFuelEvolution G params X
  /-- ESS charge/discharge limits and complementarity constraint hold on all ESS buses. -/
  essComp : ESSComplementarityConstraints G params X
  /-- ESS net active power injection identity holds on all ESS buses. -/
  essInj : ESSNetInjectionConstraint G params X
  /-- ESS state-of-charge evolution and bounds hold on all ESS buses. -/
  essSoC : ESSSoCEvolution G params X
  /-- RES active power forecast curtailment relation and ratio bounds hold on all RES buses. -/
  res : RESConstraints G params X
  /-- Inverter reactive power capacity bounds hold on all DER buses. -/
  reactive : ReactivePowerConstraints G params X
  /-- Droop control and frequency regulation constraints hold on all droop buses. -/
  droop : DroopConstraints G params X
  /-- Load pickup ratio bounds, constant power factor, and almost-monotonicity hold on all load
  buses. -/
  load : LoadConstraints G params X

/-- A decision trajectory $X^*$ is an optimal solution to the multi-period load restoration
problem if it is feasible and achieves at least as large an objective value $J_{\mathcal{T}}$ as
every feasible decision trajectory. -/
@[expose] def IsOptimalLoadRestoration (G : MicrogridNetwork Bus) (params : SystemParams Bus)
    (XStar : DecisionTrajectory Bus) : Prop :=
  IsFeasibleLoadRestoration G params XStar ∧
    ∀ X : DecisionTrajectory Bus,
      IsFeasibleLoadRestoration G params X → objective G params X ≤ objective G params XStar

/-- Unfolding lemma for `IsOptimalLoadRestoration`. -/
@[simp, grind =]
theorem isOptimalLoadRestoration_iff (G : MicrogridNetwork Bus) (params : SystemParams Bus)
    (XStar : DecisionTrajectory Bus) :
    IsOptimalLoadRestoration G params XStar ↔
      IsFeasibleLoadRestoration G params XStar ∧
        ∀ X : DecisionTrajectory Bus,
          IsFeasibleLoadRestoration G params X →
            objective G params X ≤ objective G params XStar :=
  Iff.rfl

end Papers.arxiv_2111_02054

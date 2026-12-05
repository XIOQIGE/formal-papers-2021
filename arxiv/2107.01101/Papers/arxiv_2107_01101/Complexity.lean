module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Naga V. C. Gudapati, Enrico Malaguti,
   Michele Monaci, "Network Design with Service Requirements: Scaling-up the Size of Solvable
   Problems", arXiv:2107.01101v1, https://arxiv.org/abs/2107.01101. Original paper copyright (c)
   2021 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2107_01101.Formulations
public import PaperLib.Computability.Complexity.CookLevin.Reduction

import PaperLib.Computability.Complexity.NotAllEqualSAT.PolyTime
import PaperLib.Computability.Complexity.PolynomialTime.ArrayMachine
import PaperLib.Computability.Complexity.PolynomialTime.Basic
import PaperLib.Computability.Complexity.PolynomialTime.Composition
import Mathlib.Tactic.FinCases

/-!
# NP-Hardness of Network Design with Service Requirements and Acyclic BCSP

Formalizes the complexity reduction in Section 2 and Section 3.1 of `arXiv:2107.01101v1`
unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

* `Papers.arxiv_2107_01101.NDSREdge`, `Papers.arxiv_2107_01101.NDSRNatDecisionInstance`,
  `Papers.arxiv_2107_01101.NDSRNatDecisionInstance.IsValid`,
  `Papers.arxiv_2107_01101.NDSRNatDecisionInstance.toNDSRInstance`: concrete discrete decision
  carrier for single-commodity, single-metric NDSR instances with natural-number costs and weights.
* `Papers.arxiv_2107_01101.ndsrDecisionLanguage`,
  `Papers.arxiv_2107_01101.bcspDecisionLanguage`: decision languages for NDSR and for acyclic
  zero-activation-cost budget-constrained shortest path (BCSP).
* `Papers.arxiv_2107_01101.toNDSRInstance_pathILP_iff_feasiblePath`,
  `Papers.arxiv_2107_01101.toNDSRInstance_arcILP_iff_feasiblePath`: exact bridge theorems
  reducing single-commodity, single-metric zero-activation-cost NDSR to BCSP.
* `Papers.arxiv_2107_01101.ndsrToNatList`, `Papers.arxiv_2107_01101.encodeNDSR`,
  `Papers.arxiv_2107_01101.natListToNDSR`: canonical binary encoding of NDSR instances and
  polynomial-time retract pair.
* `Papers.arxiv_2107_01101.partitionToNDSR`: DAG gadget reduction from `Partition` to acyclic
  BCSP and NDSR.
* `Papers.arxiv_2107_01101.bcspDecisionLanguage_isNPHard`,
  `Papers.arxiv_2107_01101.ndsrDecisionLanguage_isNPHard`: unconditional $\mathrm{NP}$-hardness
  of acyclic BCSP and NDSR under `encodeNDSR`.
* `Papers.arxiv_2107_01101.partitionToNDSR_witness_yes`,
  `Papers.arxiv_2107_01101.partitionToNDSR_witness_no`: concrete yes- and no-instance witnesses.

## Source correspondence

* Section 2 (lines 392–394): single-commodity, single-metric NDSR reduces to BCSP and is
  $\mathrm{NP}$-hard (`toNDSRInstance_pathILP_iff_feasiblePath`, `ndsrDecisionLanguage_isNPHard`).
* Section 3.1 (lines 825–827): BCSP remains $\mathrm{NP}$-hard even on acyclic graphs with a single
  metric (`bcspDecisionLanguage_isNPHard`).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2107_01101

open Computability Finset

/-! ### Section 1: Concrete Discrete Decision Carriers and Languages -/

/-- A directed arc `(src, dst)` carrying natural-number activation cost, flow cost, and metric
weight. -/
@[ext]
structure NDSREdge where
  /-- Source vertex index. -/
  src : ℕ
  /-- Target vertex index. -/
  dst : ℕ
  /-- Activation cost `F_a`. -/
  activationCost : ℕ
  /-- Flow cost `c_a`. -/
  flowCost : ℕ
  /-- Metric weight `w_a`. -/
  weight : ℕ
  deriving DecidableEq

/-- A concrete discrete single-commodity, single-metric NDSR decision instance with natural-number
edge data, metric limit `limit`, and objective threshold `budget`. -/
@[ext]
structure NDSRNatDecisionInstance where
  /-- Number of vertices `|\mathcal{V}|`. -/
  numVertices : ℕ
  /-- Source vertex index `s`. -/
  source : ℕ
  /-- Sink vertex index `t`. -/
  sink : ℕ
  /-- Service limit `W`. -/
  limit : ℕ
  /-- Objective decision threshold. -/
  budget : ℕ
  /-- Directed edge list `\mathcal{A}`. -/
  edges : List NDSREdge
  deriving DecidableEq

/-- Well-formedness predicate for `NDSRNatDecisionInstance`: positive vertex count, in-bounds
endpoints, and no parallel arcs. -/
def NDSRNatDecisionInstance.IsValid (inst : NDSRNatDecisionInstance) : Prop :=
  0 < inst.numVertices ∧ inst.source < inst.numVertices ∧ inst.sink < inst.numVertices ∧
    (∀ e ∈ inst.edges, e.src < inst.numVertices ∧ e.dst < inst.numVertices) ∧
    (inst.edges.map fun e ↦ (e.src, e.dst)).Nodup

/-- Definitional unfolding of `NDSRNatDecisionInstance.IsValid`. -/
lemma NDSRNatDecisionInstance.isValid_def (inst : NDSRNatDecisionInstance) :
    inst.IsValid ↔
      0 < inst.numVertices ∧ inst.source < inst.numVertices ∧ inst.sink < inst.numVertices ∧
        (∀ e ∈ inst.edges, e.src < inst.numVertices ∧ e.dst < inst.numVertices) ∧
        (inst.edges.map fun e ↦ (e.src, e.dst)).Nodup := Iff.rfl

/-- Embed a discrete `NDSRNatDecisionInstance` (with `0 < inst.numVertices`) as a genuine
single-commodity, single-metric `NDSRInstance (Fin inst.numVertices) Unit Unit`. -/
def NDSRNatDecisionInstance.toNDSRInstance (inst : NDSRNatDecisionInstance)
    (hpos : 0 < inst.numVertices) : NDSRInstance (Fin inst.numVertices) Unit Unit where
  graph := { Adj := fun u v ↦ ∃ e ∈ inst.edges, e.src = u.1 ∧ e.dst = v.1 }
  source _ := ⟨inst.source % inst.numVertices, Nat.mod_lt _ hpos⟩
  sink _ := ⟨inst.sink % inst.numVertices, Nat.mod_lt _ hpos⟩
  activationCost := fun u v _ ↦ match inst.edges.find?
      (fun e ↦ decide (e.src = u.1 ∧ e.dst = v.1)) with | some e => e.activationCost | none => 0
  flowCost := fun _ u v _ ↦ match inst.edges.find?
      (fun e ↦ decide (e.src = u.1 ∧ e.dst = v.1)) with | some e => e.flowCost | none => 0
  weight := fun _ _ u v _ ↦ match inst.edges.find?
      (fun e ↦ decide (e.src = u.1 ∧ e.dst = v.1)) with | some e => e.weight | none => 0
  limit := fun _ _ ↦ (inst.limit : ℝ)

/-- Decidable adjacency instance for the digraph underlying `inst.toNDSRInstance hpos`. -/
instance NDSRNatDecisionInstance.instDecidableRelToNDSRGraphAdj
    (inst : NDSRNatDecisionInstance) (hpos : 0 < inst.numVertices) :
    DecidableRel (inst.toNDSRInstance hpos).graph.Adj := fun u v ↦
  inferInstanceAs (Decidable (∃ e ∈ inst.edges, e.src = u.1 ∧ e.dst = v.1))

private lemma list_find?_eq_some_of_nodup_map {l : List NDSREdge}
    (hnd : (l.map fun e ↦ (e.src, e.dst)).Nodup) {e : NDSREdge} (he : e ∈ l) :
    l.find? (fun e' ↦ decide (e'.src = e.src ∧ e'.dst = e.dst)) = some e := by
  induction l with | nil => simp at he | cons x xs ih =>
    rw [List.map_cons, List.nodup_cons] at hnd
    by_cases hxeq : x.src = e.src ∧ x.dst = e.dst
    · rw [List.find?_cons, decide_eq_true hxeq]; dsimp only
      rcases List.mem_cons.mp he with rfl | hm
      · rfl
      · exact False.elim (hnd.1 (List.mem_map.mpr ⟨e, hm, Prod.ext hxeq.1.symm hxeq.2.symm⟩))
    · rw [List.find?_cons, decide_eq_false hxeq]; dsimp only
      rcases List.mem_cons.mp he with rfl | hm
      · exact False.elim (hxeq ⟨rfl, rfl⟩)
      · exact ih hnd.2 hm

/-- Adjacency characterization in `(inst.toNDSRInstance hpos).graph`. -/
lemma toNDSRInstance_adj_iff (inst : NDSRNatDecisionInstance) (hpos : 0 < inst.numVertices)
    (u v : Fin inst.numVertices) :
    (inst.toNDSRInstance hpos).graph.Adj u v ↔
      ∃ e ∈ inst.edges, e.src = u.1 ∧ e.dst = v.1 := Iff.rfl

/-- Source vertex in `inst.toNDSRInstance hpos` when `inst.source < inst.numVertices`. -/
lemma toNDSRInstance_source_eq {inst : NDSRNatDecisionInstance} (hpos : 0 < inst.numVertices)
    (hs : inst.source < inst.numVertices) :
    (inst.toNDSRInstance hpos).source () = ⟨inst.source, hs⟩ := Fin.ext (Nat.mod_eq_of_lt hs)

/-- Sink vertex in `inst.toNDSRInstance hpos` when `inst.sink < inst.numVertices`. -/
lemma toNDSRInstance_sink_eq {inst : NDSRNatDecisionInstance} (hpos : 0 < inst.numVertices)
    (ht : inst.sink < inst.numVertices) :
    (inst.toNDSRInstance hpos).sink () = ⟨inst.sink, ht⟩ := Fin.ext (Nat.mod_eq_of_lt ht)

private lemma toNDSRInstance_find?_of_mem {inst : NDSRNatDecisionInstance}
    (hnd : (inst.edges.map fun e ↦ (e.src, e.dst)).Nodup) {e : NDSREdge} (he : e ∈ inst.edges)
    {u v : Fin inst.numVertices} (hu : e.src = u.1) (hv : e.dst = v.1) :
    inst.edges.find? (fun e' ↦ decide (e'.src = u.1 ∧ e'.dst = v.1)) = some e := by
  rw [← hu, ← hv]; exact list_find?_eq_some_of_nodup_map hnd he

/-- Under no-parallel-arcs (`Nodup` on endpoint pairs), `activationCost` matches edge data. -/
lemma toNDSRInstance_activationCost_of_mem {inst : NDSRNatDecisionInstance}
    (hpos : 0 < inst.numVertices) (hnd : (inst.edges.map fun e ↦ (e.src, e.dst)).Nodup)
    {e : NDSREdge} (he : e ∈ inst.edges) {u v : Fin inst.numVertices} (hu : e.src = u.1)
    (hv : e.dst = v.1) (a : (inst.toNDSRInstance hpos).graph.AdjHom u v) :
    (inst.toNDSRInstance hpos).activationCost a = (e.activationCost : ℝ) := by
  change (match inst.edges.find? _ with | some e' => (e'.activationCost : ℝ) | none => 0) = _
  rw [toNDSRInstance_find?_of_mem hnd he hu hv]

/-- Under no-parallel-arcs (`Nodup` on endpoint pairs), `flowCost` matches edge data. -/
lemma toNDSRInstance_flowCost_of_mem {inst : NDSRNatDecisionInstance}
    (hpos : 0 < inst.numVertices) (hnd : (inst.edges.map fun e ↦ (e.src, e.dst)).Nodup)
    {e : NDSREdge} (he : e ∈ inst.edges) {u v : Fin inst.numVertices} (hu : e.src = u.1)
    (hv : e.dst = v.1) (a : (inst.toNDSRInstance hpos).graph.AdjHom u v) :
    (inst.toNDSRInstance hpos).flowCost () a = (e.flowCost : ℝ) := by
  change (match inst.edges.find? _ with | some e' => (e'.flowCost : ℝ) | none => 0) = _
  rw [toNDSRInstance_find?_of_mem hnd he hu hv]

/-- Under no-parallel-arcs (`Nodup` on endpoint pairs), `weight` matches edge data. -/
lemma toNDSRInstance_weight_of_mem {inst : NDSRNatDecisionInstance}
    (hpos : 0 < inst.numVertices) (hnd : (inst.edges.map fun e ↦ (e.src, e.dst)).Nodup)
    {e : NDSREdge} (he : e ∈ inst.edges) {u v : Fin inst.numVertices} (hu : e.src = u.1)
    (hv : e.dst = v.1) (a : (inst.toNDSRInstance hpos).graph.AdjHom u v) :
    (inst.toNDSRInstance hpos).weight () () a = (e.weight : ℝ) := by
  change (match inst.edges.find? _ with | some e' => (e'.weight : ℝ) | none => 0) = _
  rw [toNDSRInstance_find?_of_mem hnd he hu hv]

private lemma toNDSRInstance_flowCost_nonneg (inst : NDSRNatDecisionInstance)
    (hpos : 0 < inst.numVertices) (k : Unit) : 0 ≤ (inst.toNDSRInstance hpos).flowCost k := by
  intro _ _ _; change (0 : ℝ) ≤ match inst.edges.find? _ with | some e => _ | none => 0
  cases inst.edges.find? _ with | none => exact le_rfl | some _ => exact Nat.cast_nonneg _

private lemma toNDSRInstance_weight_nonneg (inst : NDSRNatDecisionInstance)
    (hpos : 0 < inst.numVertices) (k m : Unit) : 0 ≤ (inst.toNDSRInstance hpos).weight k m := by
  intro _ _ _; change (0 : ℝ) ≤ match inst.edges.find? _ with | some e => _ | none => 0
  cases inst.edges.find? _ with | none => exact le_rfl | some _ => exact Nat.cast_nonneg _

private lemma toNDSRInstance_activationCost_eq_zero {inst : NDSRNatDecisionInstance}
    (hpos : 0 < inst.numVertices) (hact : ∀ e ∈ inst.edges, e.activationCost = 0) :
    (inst.toNDSRInstance hpos).activationCost = 0 := by
  funext u v _
  change (match inst.edges.find? (fun e ↦ decide (e.src = u.1 ∧ e.dst = v.1)) with
    | some e => (e.activationCost : ℝ) | none => 0) = 0
  cases h : inst.edges.find? (fun e ↦ decide (e.src = u.1 ∧ e.dst = v.1)) with
  | none => rfl | some e => dsimp; rw [hact e (List.mem_of_find?_eq_some h), Nat.cast_zero]

/-- Decision language for single-commodity, single-metric NDSR (path-based ILP formulation). -/
def ndsrDecisionLanguage : Set NDSRNatDecisionInstance :=
  {inst | inst.IsValid ∧ ∃ hpos : 0 < inst.numVertices, ∃ z x,
    (inst.toNDSRInstance hpos).IsPathILPFeasible z x ∧
      (inst.toNDSRInstance hpos).pathObj z x ≤ (inst.budget : ℝ)}

/-- Definitional unfolding of `ndsrDecisionLanguage`. -/
lemma ndsrDecisionLanguage_def : ndsrDecisionLanguage =
    {inst | inst.IsValid ∧ ∃ hpos : 0 < inst.numVertices, ∃ z x,
      (inst.toNDSRInstance hpos).IsPathILPFeasible z x ∧
        (inst.toNDSRInstance hpos).pathObj z x ≤ (inst.budget : ℝ)} := rfl

/-- Membership characterization for `ndsrDecisionLanguage`. -/
@[simp, grind =] lemma mem_ndsrDecisionLanguage_iff (inst : NDSRNatDecisionInstance) :
    inst ∈ ndsrDecisionLanguage ↔
      inst.IsValid ∧ ∃ hpos : 0 < inst.numVertices, ∃ z x,
        (inst.toNDSRInstance hpos).IsPathILPFeasible z x ∧
          (inst.toNDSRInstance hpos).pathObj z x ≤ (inst.budget : ℝ) := Iff.rfl

/-- Decision language for acyclic zero-activation-cost budget-constrained shortest path (BCSP). -/
def bcspDecisionLanguage : Set NDSRNatDecisionInstance :=
  {inst | inst.IsValid ∧ (∀ e ∈ inst.edges, e.src < e.dst ∧ e.activationCost = 0) ∧
    ∃ hpos : 0 < inst.numVertices, ∃ p : (inst.toNDSRInstance hpos).FeasiblePath (),
      (inst.toNDSRInstance hpos).pathFlowCost () p ≤ (inst.budget : ℝ)}

/-- Definitional unfolding of `bcspDecisionLanguage`. -/
lemma bcspDecisionLanguage_def : bcspDecisionLanguage =
    {inst | inst.IsValid ∧ (∀ e ∈ inst.edges, e.src < e.dst ∧ e.activationCost = 0) ∧
      ∃ hpos : 0 < inst.numVertices, ∃ p : (inst.toNDSRInstance hpos).FeasiblePath (),
        (inst.toNDSRInstance hpos).pathFlowCost () p ≤ (inst.budget : ℝ)} := rfl

/-- Membership characterization for `bcspDecisionLanguage`. -/
@[simp, grind =] lemma mem_bcspDecisionLanguage_iff (inst : NDSRNatDecisionInstance) :
    inst ∈ bcspDecisionLanguage ↔
      inst.IsValid ∧ (∀ e ∈ inst.edges, e.src < e.dst ∧ e.activationCost = 0) ∧
        ∃ hpos : 0 < inst.numVertices, ∃ p : (inst.toNDSRInstance hpos).FeasiblePath (),
          (inst.toNDSRInstance hpos).pathFlowCost () p ≤ (inst.budget : ℝ) := Iff.rfl

/-! ### Section 2: Exact Bridge Between NDSR ILPs and BCSP -/

private lemma walkCost_nonneg {V : Type*} {Q : V → V → Type*} {c : TauCeti.Assignment Q ℝ}
    (hc : 0 ≤ c) {u v : V} (p : TauCeti.ArrowWalk Q u v) : 0 ≤ TauCeti.walkCost c p := by
  induction p with | nil => exact le_rfl | cons p e ih =>
    rw [TauCeti.walkCost_cons]; exact add_nonneg ih (hc _ _ e)

/-- Exact decision equivalence between the path-based ILP and arc-flow ILP on any
`NDSRNatDecisionInstance` (since edge flow costs and metric weights are nonnegative). -/
theorem toNDSRInstance_pathILP_iff_arcILP (inst : NDSRNatDecisionInstance)
    (hpos : 0 < inst.numVertices) (budget : ℝ) :
    (∃ z x, (inst.toNDSRInstance hpos).IsPathILPFeasible z x ∧
        (inst.toNDSRInstance hpos).pathObj z x ≤ budget) ↔
      (∃ z y, (inst.toNDSRInstance hpos).IsArcILPFeasible z y ∧
        (inst.toNDSRInstance hpos).arcObj z y ≤ budget) := by
  let I := inst.toNDSRInstance hpos; constructor
  · rintro ⟨z, x, hILP, hle⟩; obtain ⟨harc, hobj⟩ := hILP.to_isArcILPFeasible
    exact ⟨z, I.toArcFlow x, harc, hobj.le.trans hle⟩
  · rintro ⟨z, y, hILP, hle⟩
    obtain ⟨x, hxILP, hobj⟩ := I.exists_isPathILPFeasible_of_isArcILPFeasible
      (toNDSRInstance_flowCost_nonneg inst hpos) (toNDSRInstance_weight_nonneg inst hpos) hILP
    exact ⟨z, x, hxILP, hobj.trans hle⟩

/-- **NDSR-to-BCSP Bridge (Path ILP).** Whenever all edges have zero activation cost,
single-commodity, single-metric path-ILP feasibility within `budget` is equivalent to the existence
of a metric-feasible simple `s`–`t` path of flow cost at most `budget`. -/
theorem toNDSRInstance_pathILP_iff_feasiblePath (inst : NDSRNatDecisionInstance)
    (hpos : 0 < inst.numVertices) (hact : ∀ e ∈ inst.edges, e.activationCost = 0)
    (budget : ℝ) :
    (∃ z x, (inst.toNDSRInstance hpos).IsPathILPFeasible z x ∧
        (inst.toNDSRInstance hpos).pathObj z x ≤ budget) ↔
      (∃ p : (inst.toNDSRInstance hpos).FeasiblePath (),
        (inst.toNDSRInstance hpos).pathFlowCost () p ≤ budget) := by
  classical
  let I := inst.toNDSRInstance hpos
  have hact0 : I.activationCost = 0 := toNDSRInstance_activationCost_eq_zero hpos hact
  constructor
  · rintro ⟨z, x, hILP, hle⟩
    have hdem : ∑ p ∈ I.feasiblePaths (), x () p = 1 := hILP.2.1 ()
    have hex : ∃ p ∈ I.feasiblePaths (), x () p = 1 := by
      by_contra hnone; push Not at hnone
      have hsum0 : ∑ p ∈ I.feasiblePaths (), x () p = 0 :=
        Finset.sum_eq_zero fun p hp ↦ (hILP.2.2.2 () p).resolve_right (hnone p hp)
      linarith
    obtain ⟨p₀, hp₀_mem, hp₀_one⟩ := hex
    have hterm : ∀ p ∈ I.feasiblePaths (), 0 ≤ I.pathFlowCost () p * x () p := fun p _ ↦
      mul_nonneg (walkCost_nonneg (toNDSRInstance_flowCost_nonneg inst hpos ()) p.1.1)
        ((hILP.2.2.2 () p).elim (fun h ↦ h.ge) (fun h ↦ by linarith))
    have hp₀_le :
        I.pathFlowCost () p₀ ≤ ∑ p ∈ I.feasiblePaths (), I.pathFlowCost () p * x () p := by
      simpa [hp₀_one] using Finset.single_le_sum hterm hp₀_mem
    have hobj : I.pathObj z x = ∑ p ∈ I.feasiblePaths (), I.pathFlowCost () p * x () p := by
      rw [NDSRInstance.pathObj_def, hact0, TauCeti.assignmentCost_zero_left, zero_add]; simp
    exact ⟨p₀, hp₀_le.trans (hobj ▸ hle)⟩
  · rintro ⟨p₀, hp₀_le⟩
    let z : TauCeti.Assignment I.graph.AdjHom ℝ :=
      fun u v a ↦ if (⟨u, v, a⟩ : I.Arc) ∈ p₀.1.1.arrows then 1 else 0
    let x : ∀ k : Unit, I.FeasiblePath k → ℝ := fun _ p ↦ if p = p₀ then 1 else 0
    have hlink : I.IsPathLinking z x := by
      intro k u v a; obtain rfl : k = () := Subsingleton.elim k ()
      rw [Finset.sum_filter, Finset.sum_eq_single p₀]
      · dsimp [x, z]; split_ifs <;> simp
      · intro p _ hpne; dsimp [x]; rw [ite_eq_right hpne, ite_self]
      · exact fun hmem ↦ False.elim (hmem (I.mem_feasiblePaths () p₀))
    have hdem : I.IsPathDemandMet x := fun k ↦ by
      obtain rfl : k = () := Subsingleton.elim k ()
      rw [Finset.sum_eq_single p₀]
      · simp [x]
      · intro p _ hpne; simp [x, hpne]
      · exact fun hmem ↦ False.elim (hmem (I.mem_feasiblePaths () p₀))
    have hobj : I.pathObj z x = I.pathFlowCost () p₀ := by
      rw [NDSRInstance.pathObj_def, hact0, TauCeti.assignmentCost_zero_left, zero_add]
      simp only [Fintype.univ_punit, Finset.sum_singleton]
      rw [Finset.sum_eq_single p₀]
      · simp [x]
      · intro p _ hpne; simp [x, hpne]
      · exact fun hmem ↦ False.elim (hmem (I.mem_feasiblePaths () p₀))
    refine ⟨z, x, ⟨hlink, hdem, fun u v a ↦ ?_, fun _ p ↦ ?_⟩, hobj.le.trans hp₀_le⟩ <;>
      · dsimp [z, x]; split_ifs <;> simp

/-- **NDSR-to-BCSP Bridge (Arc-Flow ILP).** Whenever all edges have zero activation cost,
single-commodity, single-metric arc-ILP feasibility within `budget` is equivalent to the existence
of a metric-feasible simple `s`–`t` path of flow cost at most `budget`. -/
theorem toNDSRInstance_arcILP_iff_feasiblePath (inst : NDSRNatDecisionInstance)
    (hpos : 0 < inst.numVertices) (hact : ∀ e ∈ inst.edges, e.activationCost = 0)
    (budget : ℝ) :
    (∃ z y, (inst.toNDSRInstance hpos).IsArcILPFeasible z y ∧
        (inst.toNDSRInstance hpos).arcObj z y ≤ budget) ↔
      (∃ p : (inst.toNDSRInstance hpos).FeasiblePath (),
        (inst.toNDSRInstance hpos).pathFlowCost () p ≤ budget) :=
  (toNDSRInstance_pathILP_iff_arcILP inst hpos budget).symm.trans
    (toNDSRInstance_pathILP_iff_feasiblePath inst hpos hact budget)

/-- On any acyclic, zero-activation-cost instance, membership in `bcspDecisionLanguage` coincides
with membership in `ndsrDecisionLanguage`. -/
theorem mem_bcspDecisionLanguage_iff_mem_ndsrDecisionLanguage (inst : NDSRNatDecisionInstance)
    (hdag : ∀ e ∈ inst.edges, e.src < e.dst ∧ e.activationCost = 0) :
    inst ∈ bcspDecisionLanguage ↔ inst ∈ ndsrDecisionLanguage := by
  rw [mem_bcspDecisionLanguage_iff, mem_ndsrDecisionLanguage_iff]
  refine ⟨fun ⟨hv, _, hpos, h⟩ ↦ ⟨hv, hpos, ?_⟩, fun ⟨hv, hpos, h⟩ ↦ ⟨hv, hdag, hpos, ?_⟩⟩
  · exact (toNDSRInstance_pathILP_iff_feasiblePath inst hpos (fun e he ↦ (hdag e he).2) _).mpr h
  · exact (toNDSRInstance_pathILP_iff_feasiblePath inst hpos (fun e he ↦ (hdag e he).2) _).mp h

/-! ### Section 3: Canonical Binary Encoding and Retract Carrier -/

/-- Flatten an `NDSRNatDecisionInstance` into a `List ℕ` of length `5 * (1 + inst.edges.length)`:
header `[numVertices, source, sink, limit, budget]` followed by 5-tuples per edge. -/
def ndsrToNatList (inst : NDSRNatDecisionInstance) : List ℕ :=
  [inst.numVertices, inst.source, inst.sink, inst.limit, inst.budget] ++
    inst.edges.flatMap fun e ↦ [e.src, e.dst, e.activationCost, e.flowCost, e.weight]

/-- Definitional unfolding of `ndsrToNatList`. -/
lemma ndsrToNatList_def (inst : NDSRNatDecisionInstance) :
    ndsrToNatList inst = [inst.numVertices, inst.source, inst.sink, inst.limit, inst.budget] ++
      inst.edges.flatMap fun e ↦ [e.src, e.dst, e.activationCost, e.flowCost, e.weight] := rfl

/-- Canonical prefix-free LSB binary encoding of `NDSRNatDecisionInstance`. -/
def encodeNDSR : NDSRNatDecisionInstance → List Bool := encodeBinaryNatList ∘ ndsrToNatList

/-- Definitional unfolding of `encodeNDSR`. -/
lemma encodeNDSR_def (inst : NDSRNatDecisionInstance) :
    encodeNDSR inst = encodeBinaryNatList (ndsrToNatList inst) := rfl

/-- Parse a flattened 5-tuple `List ℕ` back into a list of `NDSREdge` records. -/
def parseEdges : List ℕ → List NDSREdge
  | a :: b :: c :: d :: e :: rest => ⟨a, b, c, d, e⟩ :: parseEdges rest | _ => []

/-- Surjective left inverse to `ndsrToNatList`, mapping lists of length `5k` (`k ≥ 1`) to the
decoded `NDSRNatDecisionInstance` and malformed lists to `⟨0, 0, 0, 0, 0, []⟩`. -/
def natListToNDSR (l : List ℕ) : NDSRNatDecisionInstance :=
  if 5 ≤ l.length ∧ l.length % 5 = 0 then match l with
    | nv :: s :: t :: lim :: bud :: rest => ⟨nv, s, t, lim, bud, parseEdges rest⟩
    | _ => ⟨0, 0, 0, 0, 0, []⟩ else ⟨0, 0, 0, 0, 0, []⟩

/-- Definitional unfolding of `natListToNDSR`. -/
lemma natListToNDSR_def (l : List ℕ) :
    natListToNDSR l = if 5 ≤ l.length ∧ l.length % 5 = 0 then match l with
      | nv :: s :: t :: lim :: bud :: rest => ⟨nv, s, t, lim, bud, parseEdges rest⟩
      | _ => ⟨0, 0, 0, 0, 0, []⟩ else ⟨0, 0, 0, 0, 0, []⟩ := rfl

private lemma length_flatMap_edges (es : List NDSREdge) :
    (es.flatMap fun e ↦ [e.src, e.dst, e.activationCost, e.flowCost, e.weight]).length =
      5 * es.length := by induction es with | nil => simp | cons _ _ ih => simp [ih]; omega

private lemma parseEdges_flatMap (es : List NDSREdge) :
    parseEdges (es.flatMap fun e ↦ [e.src, e.dst, e.activationCost, e.flowCost, e.weight]) =
      es := by
  induction es with | nil => rfl | cons e _ ih =>
    rcases e with ⟨a, b, c, d, w⟩; simp [parseEdges, ih]

private lemma flatMap_parseEdges : ∀ (l : List ℕ), l.length % 5 = 0 →
    (parseEdges l).flatMap (fun e ↦ [e.src, e.dst, e.activationCost, e.flowCost, e.weight]) = l
  | [], _ => rfl | [_], h => by simp at h | [_, _], h => by simp at h
  | [_, _, _], h => by simp at h | [_, _, _, _], h => by simp at h
  | _ :: _ :: _ :: _ :: _ :: rest, h => by
    have hrest : rest.length % 5 = 0 := by simp only [List.length_cons] at h; omega
    simp [parseEdges, flatMap_parseEdges rest hrest]

/-- `natListToNDSR` is an exact left inverse of `ndsrToNatList` on all instances. -/
theorem natListToNDSR_ndsrToNatList (inst : NDSRNatDecisionInstance) :
    natListToNDSR (ndsrToNatList inst) = inst := by
  have hlen : (ndsrToNatList inst).length = 5 + 5 * inst.edges.length := by
    rw [ndsrToNatList_def, List.length_append, length_flatMap_edges]; simp
  have hcond : 5 ≤ (ndsrToNatList inst).length ∧ (ndsrToNatList inst).length % 5 = 0 := by omega
  rw [natListToNDSR_def, ite_eq_left hcond]; rcases inst with ⟨_, _, _, _, _, _⟩
  simp [ndsrToNatList, parseEdges_flatMap]

/-- `ndsrToNatList ∘ natListToNDSR` acts as the identity on all lists of length `5k` (`k ≥ 1`) and
collapses malformed lists to `[0, 0, 0, 0, 0]`. -/
theorem ndsrToNatList_natListToNDSR (l : List ℕ) :
    ndsrToNatList (natListToNDSR l) =
      if 5 ≤ l.length ∧ l.length % 5 = 0 then l else [0, 0, 0, 0, 0] := by
  by_cases h : 5 ≤ l.length ∧ l.length % 5 = 0
  · rw [ite_eq_left h, natListToNDSR_def, ite_eq_left h]
    rcases l with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, _ | ⟨e, rest⟩⟩⟩⟩⟩ <;>
      [simp at h; simp at h; simp at h; simp at h; simp at h; skip]
    have hrest : rest.length % 5 = 0 := by simp only [List.length_cons] at h; omega
    simp [ndsrToNatList, flatMap_parseEdges rest hrest]
  · rw [ite_eq_right h, natListToNDSR_def, ite_eq_right h]; rfl

/-- Injectivity of `encodeNDSR`. -/
theorem encodeNDSR_injective : Function.Injective encodeNDSR := fun a b hab ↦ by
  have ha := congrArg natListToNDSR (encodeBinaryNatList_injective hab)
  rwa [natListToNDSR_ndsrToNatList, natListToNDSR_ndsrToNatList] at ha

/-! ### Section 4: DAG Gadget Reduction from `Partition` -/

/-- Polynomial-time gadget reduction from `Partition` (`ds : List ℕ`) to acyclic
zero-activation-cost single-commodity, single-metric NDSR (`NDSRNatDecisionInstance`). -/
def partitionToNDSR (ds : List ℕ) : NDSRNatDecisionInstance where
  numVertices := 2 * ds.length + 1; source := 0; sink := 2 * ds.length
  limit := ds.sum / 2; budget := ds.sum / 2
  edges := (List.range ds.length).flatMap fun i ↦
    [⟨2 * i, 2 * i + 2, 0, ds.getD i 0, 0⟩, ⟨2 * i, 2 * i + 1, 0, 0, ds.getD i 0⟩,
     ⟨2 * i + 1, 2 * i + 2, 0, 0, 0⟩]

/-- Definitional unfolding of `partitionToNDSR`. -/
lemma partitionToNDSR_def (ds : List ℕ) :
    partitionToNDSR ds =
      { numVertices := 2 * ds.length + 1, source := 0, sink := 2 * ds.length,
        limit := ds.sum / 2, budget := ds.sum / 2,
        edges := (List.range ds.length).flatMap fun i ↦
          [⟨2 * i, 2 * i + 2, 0, ds.getD i 0, 0⟩, ⟨2 * i, 2 * i + 1, 0, 0, ds.getD i 0⟩,
           ⟨2 * i + 1, 2 * i + 2, 0, 0, 0⟩] } := rfl

private lemma partitionToNDSR_edge_mem_iff (ds : List ℕ) (e : NDSREdge) :
    e ∈ (partitionToNDSR ds).edges ↔ ∃ i < ds.length,
      e = ⟨2 * i, 2 * i + 2, 0, ds.getD i 0, 0⟩ ∨ e = ⟨2 * i, 2 * i + 1, 0, 0, ds.getD i 0⟩ ∨
      e = ⟨2 * i + 1, 2 * i + 2, 0, 0, 0⟩ := by simp [partitionToNDSR_def]

/-- Every `partitionToNDSR ds` instance is valid (positive vertex count, valid endpoints, no
parallel arcs). -/
theorem partitionToNDSR_isValid (ds : List ℕ) : (partitionToNDSR ds).IsValid := by
  refine ⟨by simp [partitionToNDSR], by simp [partitionToNDSR], by simp [partitionToNDSR], ?_, ?_⟩
  · intro e he; obtain ⟨i, hi, rfl | rfl | rfl⟩ := (partitionToNDSR_edge_mem_iff ds e).mp he <;>
      · simp only [partitionToNDSR]; omega
  · have hnd : ∀ n : ℕ, ((List.range n).flatMap fun i ↦
        [(2 * i, 2 * i + 2), (2 * i, 2 * i + 1), (2 * i + 1, 2 * i + 2)]).Nodup := fun n ↦ by
      induction n with | zero => simp | succ n ih =>
        rw [List.range_succ, List.flatMap_append, List.nodup_append]
        refine ⟨ih, by simp [List.nodup_cons], fun ⟨a, b⟩ hab ⟨a', b'⟩ ha' heq ↦ ?_⟩
        simp only [List.mem_flatMap, List.mem_range, List.mem_cons, List.not_mem_nil, or_false,
          Prod.mk.injEq] at hab ha'
        rcases hab with ⟨i, hi, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ <;>
          rcases ha' with ⟨j, hj, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ <;>
          simp only [Prod.mk.injEq] at heq <;> omega
    simpa [partitionToNDSR, List.map_flatMap, Function.comp_def] using hnd ds.length

/-- Every edge of `partitionToNDSR ds` is strictly forward-directed (`e.src < e.dst`, forming a DAG)
and has activation cost `0`. -/
theorem partitionToNDSR_isDAG (ds : List ℕ) :
    ∀ e ∈ (partitionToNDSR ds).edges, e.src < e.dst ∧ e.activationCost = 0 := fun e he ↦ by
  obtain ⟨i, _, rfl | rfl | rfl⟩ := (partitionToNDSR_edge_mem_iff ds e).mp he <;>
    · dsimp only; exact ⟨by omega, rfl⟩

private lemma two_mul_lt_nv (n : ℕ) {i : ℕ} (hi : i < n) : 2 * i < 2 * n + 1 := by omega
private lemma two_mul_add_one_lt_nv (n : ℕ) {i : ℕ} (hi : i < n) : 2 * i + 1 < 2 * n + 1 := by omega
private lemma two_mul_le_nv (n : ℕ) {k : ℕ} (hk : k ≤ n) : 2 * k < 2 * n + 1 := by omega

private lemma maskedSum_append (l₁ l₂ : List ℕ) (m₁ m₂ : List Bool) (side : Bool)
    (h₁ : m₁.length = l₁.length) :
    maskedSum (l₁ ++ l₂) (m₁ ++ m₂) side = maskedSum l₁ m₁ side + maskedSum l₂ m₂ side := by
  induction l₁ generalizing m₁ with
  | nil => cases m₁ with | nil => simp | cons _ _ => simp at h₁
  | cons x xs ih => cases m₁ with | nil => simp at h₁ | cons b bs =>
    simp [ih bs (by simpa using h₁), Nat.add_assoc]

private lemma list_take_succ_getD (ds : List ℕ) {j : ℕ} (hj : j < ds.length) :
    ds.take (j + 1) = ds.take j ++ [ds.getD j 0] := by
  rw [List.take_succ_eq_append_getElem hj]
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj]

private lemma arrowWalk_cast_isPath {V : Type*} {Q : V → V → Type*} {s₁ s₂ t₁ t₂ : V}
    (hs : s₁ = s₂) (ht : t₁ = t₂) (w : TauCeti.ArrowWalk Q s₁ t₁) :
    (hs ▸ ht ▸ w : TauCeti.ArrowWalk Q s₂ t₂).IsPath ↔ w.IsPath := by subst hs; subst ht; rfl

private lemma walkCost_cast {V : Type*} {Q : V → V → Type*} (c : TauCeti.Assignment Q ℝ)
    {s₁ s₂ t₁ t₂ : V} (hs : s₁ = s₂) (ht : t₁ = t₂) (w : TauCeti.ArrowWalk Q s₁ t₁) :
    TauCeti.walkCost c (hs ▸ ht ▸ w : TauCeti.ArrowWalk Q s₂ t₂) = TauCeti.walkCost c w := by
  subst hs; subst ht; rfl

private lemma cons_isPath_of_le {N : ℕ} (k : ℕ) {Q : Fin N → Fin N → Type*}
    {s u v : Fin N} {w : TauCeti.ArrowWalk Q s u} (hw : w.IsPath)
    (hle : ∀ x ∈ w.vertices, x.1 ≤ k) (e : Q u v) (hkv : k < v.1) : (w.cons e).IsPath := by
  rw [TauCeti.ArrowWalk.isPath_def, TauCeti.ArrowWalk.vertices_cons]
  exact ((TauCeti.ArrowWalk.isPath_def w).mp hw).concat fun hm ↦ by have := hle v hm; omega

private lemma cons_vertices_le {N : ℕ} (k : ℕ) {Q : Fin N → Fin N → Type*}
    {s u v : Fin N} {w : TauCeti.ArrowWalk Q s u} (hle : ∀ x ∈ w.vertices, x.1 ≤ k) (e : Q u v)
    (hvk : v.1 ≤ k) : ∀ x ∈ (w.cons e).vertices, x.1 ≤ k := fun x hx ↦ by
  rw [TauCeti.ArrowWalk.vertices_cons, List.concat_eq_append, List.mem_append,
    List.mem_singleton] at hx; rcases hx with hx | rfl <;> [exact hle x hx; exact hvk]

private lemma partitionToNDSR_walk_eq_maskedSum (ds : List ℕ) : ∀ (k : ℕ) (hk : k ≤ ds.length)
      (w : TauCeti.ArrowWalk
        ((partitionToNDSR ds).toNDSRInstance (by simp [partitionToNDSR])).graph.AdjHom
        ⟨0, by simp [partitionToNDSR]⟩ ⟨2 * k, two_mul_le_nv ds.length hk⟩),
      ∃ mask : List Bool, mask.length = k ∧
        TauCeti.walkCost (((partitionToNDSR ds).toNDSRInstance
          (by simp [partitionToNDSR])).flowCost ()) w =
          (maskedSum (ds.take k) mask false : ℝ) ∧
        TauCeti.walkCost (((partitionToNDSR ds).toNDSRInstance
          (by simp [partitionToNDSR])).weight () ()) w =
          (maskedSum (ds.take k) mask true : ℝ) := by
  have hpos : 0 < (partitionToNDSR ds).numVertices := by simp [partitionToNDSR]
  let I := (partitionToNDSR ds).toNDSRInstance hpos
  have hnd := (partitionToNDSR_isValid ds).2.2.2.2
  intro k; induction k with
  | zero => intro _ w; cases w with | nil => exact ⟨[], rfl, by simp, by simp⟩ | @cons y _ q e =>
      obtain ⟨edge, hedge, _, hdst⟩ := e.down
      obtain ⟨j, _, rfl | rfl | rfl⟩ := (partitionToNDSR_edge_mem_iff ds edge).mp hedge <;>
        exact False.elim (by simp at hdst)
  | succ i ih => intro hi w; cases w with | @cons y _ q e =>
      obtain ⟨edge, hedge, hsrc, hdst⟩ := e.down
      obtain ⟨j, hj, rfl | rfl | rfl⟩ := (partitionToNDSR_edge_mem_iff ds edge).mp hedge
      · have hji : j = i := by simp at hdst; omega
        subst hji; obtain rfl : y = ⟨2 * j, two_mul_lt_nv ds.length hj⟩ :=
          Fin.ext (by simp only at hsrc; exact hsrc.symm)
        obtain ⟨mask, hml, hfc, hwt⟩ := ih (by omega) q
        have hm1 : ⟨2 * j, 2 * j + 2, 0, ds.getD j 0, 0⟩ ∈ (partitionToNDSR ds).edges :=
          (partitionToNDSR_edge_mem_iff ds _).mpr ⟨j, hj, Or.inl rfl⟩
        refine ⟨mask ++ [false], by simp [hml], ?_, ?_⟩
        · rw [TauCeti.walkCost_cons, hfc, toNDSRInstance_flowCost_of_mem hpos hnd hm1 rfl rfl e,
            list_take_succ_getD ds hj, maskedSum_append _ _ _ _ false (by simp [hml]; omega)]
          simp [Nat.cast_add]
        · rw [TauCeti.walkCost_cons, hwt, toNDSRInstance_weight_of_mem hpos hnd hm1 rfl rfl e,
            list_take_succ_getD ds hj, maskedSum_append _ _ _ _ true (by simp [hml]; omega)]; simp
      · exact False.elim (by simp at hdst; omega)
      · have hji : j = i := by simp at hdst; omega
        subst hji; obtain rfl : y = ⟨2 * j + 1, two_mul_add_one_lt_nv ds.length hj⟩ :=
          Fin.ext (by simp only at hsrc; exact hsrc.symm)
        cases q with | @cons z _ q' e' =>
          obtain ⟨edge', hedge', hsrc', hdst'⟩ := e'.down
          obtain ⟨j', hj', rfl | rfl | rfl⟩ := (partitionToNDSR_edge_mem_iff ds edge').mp hedge'
          · exact False.elim (by simp at hdst'; omega)
          · have hjj' : j' = j := by simp at hdst'; omega
            subst hjj'; obtain rfl : z = ⟨2 * j', two_mul_lt_nv ds.length hj'⟩ :=
              Fin.ext (by simp only at hsrc'; exact hsrc'.symm)
            obtain ⟨mask, hml, hfc, hwt⟩ := ih (by omega) q'
            have hm1 : ⟨2 * j', 2 * j' + 1, 0, 0, ds.getD j' 0⟩ ∈ (partitionToNDSR ds).edges :=
              (partitionToNDSR_edge_mem_iff ds _).mpr ⟨j', hj', Or.inr (Or.inl rfl)⟩
            have hm2 : ⟨2 * j' + 1, 2 * j' + 2, 0, 0, 0⟩ ∈ (partitionToNDSR ds).edges :=
              (partitionToNDSR_edge_mem_iff ds _).mpr ⟨j', hj', Or.inr (Or.inr rfl)⟩
            refine ⟨mask ++ [true], by simp [hml], ?_, ?_⟩
            · rw [TauCeti.walkCost_cons, TauCeti.walkCost_cons, hfc,
                toNDSRInstance_flowCost_of_mem hpos hnd hm1 rfl rfl e',
                toNDSRInstance_flowCost_of_mem hpos hnd hm2 rfl rfl e,
                list_take_succ_getD ds hj', maskedSum_append _ _ _ _ false (by simp [hml]; omega)]
              simp
            · rw [TauCeti.walkCost_cons, TauCeti.walkCost_cons, hwt,
                toNDSRInstance_weight_of_mem hpos hnd hm1 rfl rfl e',
                toNDSRInstance_weight_of_mem hpos hnd hm2 rfl rfl e,
                list_take_succ_getD ds hj', maskedSum_append _ _ _ _ true (by simp [hml]; omega)]
              simp [Nat.cast_add]
          · exact False.elim (by simp at hdst'; omega)

private lemma partitionToNDSR_exists_path_of_mask (ds : List ℕ) (mask : List Bool)
    (hm : mask.length = ds.length) : ∀ (k : ℕ) (hk : k ≤ ds.length),
      ∃ w : TauCeti.ArrowWalk
          ((partitionToNDSR ds).toNDSRInstance (by simp [partitionToNDSR])).graph.AdjHom
          ⟨0, by simp [partitionToNDSR]⟩ ⟨2 * k, two_mul_le_nv ds.length hk⟩,
        w.IsPath ∧ (∀ v ∈ w.vertices, v.1 ≤ 2 * k) ∧
        TauCeti.walkCost (((partitionToNDSR ds).toNDSRInstance
          (by simp [partitionToNDSR])).flowCost ()) w =
          (maskedSum (ds.take k) (mask.take k) false : ℝ) ∧
        TauCeti.walkCost (((partitionToNDSR ds).toNDSRInstance
          (by simp [partitionToNDSR])).weight () ()) w =
          (maskedSum (ds.take k) (mask.take k) true : ℝ) := by
  have hpos : 0 < (partitionToNDSR ds).numVertices := by simp [partitionToNDSR]
  let I := (partitionToNDSR ds).toNDSRInstance hpos
  have hnd := (partitionToNDSR_isValid ds).2.2.2.2
  intro k hk; induction k with
  | zero => exact ⟨TauCeti.ArrowWalk.nil _, TauCeti.ArrowWalk.isPath_nil _, fun v hv ↦ by
      simp only [TauCeti.ArrowWalk.vertices_nil, List.mem_singleton] at hv
      subst hv; exact le_rfl, by simp, by simp⟩
  | succ i ih =>
    obtain ⟨w, hw_path, hw_le, hfc, hwt⟩ := ih (by omega)
    have htake_m : mask.take (i + 1) = mask.take i ++ [mask.getD i false] := by
      rw [List.take_succ_eq_append_getElem (by omega : i < mask.length)]
      simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega : i < mask.length)]
    have hlen_m : (mask.take i).length = (ds.take i).length := by simp; omega
    cases hb : mask.getD i false with
    | false =>
      have hm1 : ⟨2 * i, 2 * i + 2, 0, ds.getD i 0, 0⟩ ∈ (partitionToNDSR ds).edges :=
        (partitionToNDSR_edge_mem_iff ds _).mpr ⟨i, by omega, Or.inl rfl⟩
      let e : I.graph.AdjHom ⟨2 * i, two_mul_lt_nv ds.length (by omega)⟩
          ⟨2 * (i + 1), two_mul_le_nv ds.length hk⟩ := ⟨⟨_, hm1, rfl, rfl⟩⟩
      refine ⟨w.cons e, cons_isPath_of_le (2 * i) hw_path hw_le e (by dsimp; omega),
        cons_vertices_le (2 * (i + 1)) (fun v hv ↦ (hw_le v hv).trans (by omega)) e
          (by dsimp; omega), ?_, ?_⟩
      · rw [TauCeti.walkCost_cons, hfc, toNDSRInstance_flowCost_of_mem hpos hnd hm1 rfl rfl e,
          list_take_succ_getD ds (by omega), htake_m, hb, maskedSum_append _ _ _ _ false hlen_m]
        simp [Nat.cast_add]
      · rw [TauCeti.walkCost_cons, hwt, toNDSRInstance_weight_of_mem hpos hnd hm1 rfl rfl e,
          list_take_succ_getD ds (by omega), htake_m, hb, maskedSum_append _ _ _ _ true hlen_m]
        simp
    | true =>
      have hm1 : ⟨2 * i, 2 * i + 1, 0, 0, ds.getD i 0⟩ ∈ (partitionToNDSR ds).edges :=
        (partitionToNDSR_edge_mem_iff ds _).mpr ⟨i, by omega, Or.inr (Or.inl rfl)⟩
      have hm2 : ⟨2 * i + 1, 2 * i + 2, 0, 0, 0⟩ ∈ (partitionToNDSR ds).edges :=
        (partitionToNDSR_edge_mem_iff ds _).mpr ⟨i, by omega, Or.inr (Or.inr rfl)⟩
      let e1 : I.graph.AdjHom ⟨2 * i, two_mul_lt_nv ds.length (by omega)⟩
          ⟨2 * i + 1, two_mul_add_one_lt_nv ds.length (by omega)⟩ := ⟨⟨_, hm1, rfl, rfl⟩⟩
      let e2 : I.graph.AdjHom ⟨2 * i + 1, two_mul_add_one_lt_nv ds.length (by omega)⟩
          ⟨2 * (i + 1), two_mul_le_nv ds.length hk⟩ := ⟨⟨_, hm2, rfl, rfl⟩⟩
      have h1p := cons_isPath_of_le (2 * i) hw_path hw_le e1 (by dsimp; omega)
      have h1l := cons_vertices_le (2 * i + 1)
        (fun v hv ↦ (hw_le v hv).trans (by omega)) e1 (by dsimp; omega)
      refine ⟨(w.cons e1).cons e2, cons_isPath_of_le (2 * i + 1) h1p h1l e2 (by dsimp; omega),
        cons_vertices_le (2 * (i + 1)) (fun v hv ↦ (h1l v hv).trans (by omega)) e2
          (by dsimp; omega), ?_, ?_⟩
      · rw [TauCeti.walkCost_cons, TauCeti.walkCost_cons, hfc,
          toNDSRInstance_flowCost_of_mem hpos hnd hm1 rfl rfl e1,
          toNDSRInstance_flowCost_of_mem hpos hnd hm2 rfl rfl e2,
          list_take_succ_getD ds (by omega), htake_m, hb, maskedSum_append _ _ _ _ false hlen_m]
        simp
      · rw [TauCeti.walkCost_cons, TauCeti.walkCost_cons, hwt,
          toNDSRInstance_weight_of_mem hpos hnd hm1 rfl rfl e1,
          toNDSRInstance_weight_of_mem hpos hnd hm2 rfl rfl e2,
          list_take_succ_getD ds (by omega), htake_m, hb, maskedSum_append _ _ _ _ true hlen_m]
        simp [Nat.cast_add]

/-- Every reduced instance `partitionToNDSR ds` (whether yes or no) possesses at least one
metric-feasible simple `s`–`t` path (via the zero-weight all-direct path). -/
theorem partitionToNDSR_nonempty_feasiblePath (ds : List ℕ) :
    Nonempty
      (((partitionToNDSR ds).toNDSRInstance (by simp [partitionToNDSR])).FeasiblePath ()) := by
  have hpos : 0 < (partitionToNDSR ds).numVertices := by simp [partitionToNDSR]
  let I := (partitionToNDSR ds).toNDSRInstance hpos
  let mask := List.replicate ds.length false
  obtain ⟨w, hw_path, _, _, hwt⟩ :=
    partitionToNDSR_exists_path_of_mask ds mask List.length_replicate ds.length le_rfl
  have hsrc : ⟨0, hpos⟩ = I.source () :=
    (toNDSRInstance_source_eq hpos (by simp [partitionToNDSR])).symm
  have hsnk : ⟨2 * ds.length, two_mul_le_nv ds.length le_rfl⟩ = I.sink () :=
    (toNDSRInstance_sink_eq hpos (by simp [partitionToNDSR])).symm
  have hmask_zero : ∀ l : List ℕ, maskedSum l (List.replicate l.length false) true = 0 := fun l ↦ by
    induction l with | nil => simp | cons _ _ ih => simp [List.replicate_succ, ih]
  have hwt0 : TauCeti.walkCost (I.weight () ()) w = 0 := by
    rw [hwt, List.take_length, show mask.take ds.length = List.replicate ds.length false from by
      simp [mask], hmask_zero]; simp
  let w' : TauCeti.ArrowWalk I.graph.AdjHom (I.source ()) (I.sink ()) := hsrc ▸ hsnk ▸ w
  refine ⟨⟨⟨w', (arrowWalk_cast_isPath hsrc hsnk w).mpr hw_path⟩, fun _ ↦ ?_⟩⟩
  change TauCeti.walkCost (I.weight () ()) w' ≤ ((partitionToNDSR ds).limit : ℝ)
  rw [walkCost_cast _ hsrc hsnk w, hwt0]; exact Nat.cast_nonneg _

/-- Exact reduction equivalence to acyclic BCSP: `partitionToNDSR ds ∈ bcspDecisionLanguage` iff
`ds ∈ partitionLanguage` (for both even and odd `ds.sum`). -/
theorem partitionToNDSR_mem_bcspDecisionLanguage_iff (ds : List ℕ) :
    partitionToNDSR ds ∈ bcspDecisionLanguage ↔ ds ∈ partitionLanguage := by
  have hpos : 0 < (partitionToNDSR ds).numVertices := by simp [partitionToNDSR]
  let I := (partitionToNDSR ds).toNDSRInstance hpos
  have hsrc : I.source () = ⟨0, hpos⟩ := toNDSRInstance_source_eq hpos (by simp [partitionToNDSR])
  have hsnk : I.sink () = ⟨2 * ds.length, two_mul_le_nv ds.length le_rfl⟩ :=
    toNDSRInstance_sink_eq hpos (by simp [partitionToNDSR])
  rw [mem_bcspDecisionLanguage_iff, mem_partitionLanguage_iff]; constructor
  · rintro ⟨_, _, _, ⟨p, hp_le⟩⟩
    have hp_feas := p.2 ()
    let w : TauCeti.ArrowWalk I.graph.AdjHom ⟨0, hpos⟩
        ⟨2 * ds.length, two_mul_le_nv ds.length le_rfl⟩ := hsrc ▸ hsnk ▸ p.1.1
    obtain ⟨mask, hml, hfc, hwt⟩ := partitionToNDSR_walk_eq_maskedSum ds ds.length le_rfl w
    rw [walkCost_cast _ hsrc hsnk p.1.1, List.take_length] at hfc hwt
    have hnat_fc : maskedSum ds mask false ≤ ds.sum / 2 := by exact_mod_cast
      (by rw [← hfc]; exact hp_le : (maskedSum ds mask false : ℝ) ≤ ((ds.sum / 2 : ℕ) : ℝ))
    have hnat_wt : maskedSum ds mask true ≤ ds.sum / 2 := by exact_mod_cast
      (by rw [← hwt]; exact hp_feas : (maskedSum ds mask true : ℝ) ≤ ((ds.sum / 2 : ℕ) : ℝ))
    have htot := maskedSum_true_add_false ds mask hml; exact ⟨mask, hml, by omega⟩
  · rintro ⟨mask, hml, heq⟩
    refine ⟨partitionToNDSR_isValid ds, partitionToNDSR_isDAG ds, hpos, ?_⟩
    obtain ⟨w, hw_path, _, hfc, hwt⟩ :=
      partitionToNDSR_exists_path_of_mask ds mask hml ds.length le_rfl
    have htot := maskedSum_true_add_false ds mask hml
    have hhalf_t : maskedSum ds mask true = ds.sum / 2 := by omega
    have hhalf_f : maskedSum ds mask false = ds.sum / 2 := by omega
    let w' : TauCeti.ArrowWalk I.graph.AdjHom (I.source ()) (I.sink ()) :=
      hsrc.symm ▸ hsnk.symm ▸ w
    have hm_take : mask.take ds.length = mask := List.take_of_length_le hml.le
    refine ⟨⟨⟨w', (arrowWalk_cast_isPath hsrc.symm hsnk.symm w).mpr hw_path⟩, fun _ ↦ ?_⟩, ?_⟩
    · change TauCeti.walkCost (I.weight () ()) w' ≤ ((partitionToNDSR ds).limit : ℝ)
      rw [walkCost_cast _ hsrc.symm hsnk.symm w, hwt, List.take_length, hm_take, hhalf_t]; rfl
    · change TauCeti.walkCost (I.flowCost ()) w' ≤ ((partitionToNDSR ds).budget : ℝ)
      rw [walkCost_cast _ hsrc.symm hsnk.symm w, hfc, List.take_length, hm_take, hhalf_f]; rfl

/-- Exact reduction equivalence to NDSR: `partitionToNDSR ds ∈ ndsrDecisionLanguage` iff
`ds ∈ partitionLanguage`. -/
theorem partitionToNDSR_mem_ndsrDecisionLanguage_iff (ds : List ℕ) :
    partitionToNDSR ds ∈ ndsrDecisionLanguage ↔ ds ∈ partitionLanguage :=
  (mem_bcspDecisionLanguage_iff_mem_ndsrDecisionLanguage
    (partitionToNDSR ds) (partitionToNDSR_isDAG ds)).symm.trans
    (partitionToNDSR_mem_bcspDecisionLanguage_iff ds)

/-! ### Section 5: Polynomial-Time Computability of Retract and Reduction -/

section PolyCombinators
variable {α β αΓ βΓ : Type} {ea : α → List αΓ} {eb : β → List βΓ}
private lemma pfst [Finite αΓ] [Finite βΓ] :
    ComputableInPolyTime (encodeProdList ea eb) ea Prod.fst := computableInPolyTime_fst ea eb
private lemma psnd [Finite αΓ] [Finite βΓ] :
    ComputableInPolyTime (encodeProdList ea eb) eb Prod.snd := computableInPolyTime_snd ea eb
private lemma pconst [Finite αΓ] (b : β) : ComputableInPolyTime ea eb (fun _ ↦ b) :=
  computableInPolyTime_const ea eb b
private lemma padd {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ f x + g x) :=
  (hf.prodMk hg).comp computableInPolyTime_add_unary
private lemma pmul {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ f x * g x) :=
  (hf.prodMk hg).comp computableInPolyTime_mul_unary
private lemma psub {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ f x - g x) :=
  (hf.prodMk hg).comp computableInPolyTime_sub_unary
private lemma pdiv {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ f x / g x) :=
  (hf.prodMk hg).comp computableInPolyTime_div_unary
private lemma pmod {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ f x % g x) :=
  (hf.prodMk hg).comp computableInPolyTime_mod_unary
private lemma ple {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea encodeBool (fun x ↦ decide (f x ≤ g x)) :=
  (hf.prodMk hg).comp computableInPolyTime_le_unary
private lemma peq {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea encodeBool (fun x ↦ decide (f x = g x)) :=
  (hf.prodMk hg).comp computableInPolyTime_eq_unary
private lemma papp {f g : α → List Bool} (hf : ComputableInPolyTime ea id f)
    (hg : ComputableInPolyTime ea id g) :
    ComputableInPolyTime ea (id : List Bool → List Bool) (fun x ↦ f x ++ g x) :=
  (hf.prodMk hg).comp computableInPolyTime_list_append
private lemma pcons {f : α → Bool} {g : α → List Bool} (hf : ComputableInPolyTime ea encodeBool f)
    (hg : ComputableInPolyTime ea id g) :
    ComputableInPolyTime ea (id : List Bool → List Bool) (fun x ↦ f x :: g x) :=
  (hf.prodMk hg).comp computableInPolyTime_list_cons
private lemma pgetD {f : α → List Bool} {g : α → ℕ} (hf : ComputableInPolyTime ea id f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea encodeBool (fun x ↦ (f x).getD (g x) false) :=
  (hf.prodMk hg).comp computableInPolyTime_list_getD
private lemma hL_bin :
    ComputableInPolyTime encodeBinaryNatList (id : List Bool → List Bool) encodeBinaryNatList :=
  (computableInPolyTime_id (id : List Bool → List Bool)).reencode fun _ ↦ rfl
private lemma hB_bin : ComputableInPolyTime encodeBinaryNatList unaryUnit
    (fun ds ↦ (encodeBinaryNatList ds).length / 2) :=
  pdiv (hL_bin.comp (computableInPolyTime_length (id : List Bool → List Bool))) (pconst 2)
end PolyCombinators

/-! #### Pair-Block Decomposition Helpers for `encodeBinaryNatList` -/

private lemma encodeBinaryNat_eq_cons (n : ℕ) (hn : n ≠ 0) :
    encodeBinaryNat n = decide (n % 2 = 1) :: encodeBinaryNat (n / 2) := by
  rw [encodeBinaryNat_def, encodeBinaryNat_def]; rcases Nat.even_or_odd' n with ⟨k, rfl | rfl⟩
  · rw [show 2 * k / 2 = k by omega, show (2 * k) % 2 = 0 by omega, Nat.bit0_bits k (by omega)]; rfl
  · rw [show (2 * k + 1) / 2 = k by omega, show (2 * k + 1) % 2 = 1 by omega, Nat.bit1_bits k]; rfl

private lemma sum_bits_pow_eq (n : ℕ) : ∑ j ∈ Finset.range (encodeBinaryNat n).length,
    (if (encodeBinaryNat n).getD j false then 2 ^ j else 0) = n := by
  induction n using Nat.strong_induction_on with | ind n ih =>
    rcases eq_or_ne n 0 with rfl | hn0
    · simp
    · rw [encodeBinaryNat_eq_cons n hn0, List.length_cons, Finset.sum_range_succ']
      simp only [List.getD_cons_zero, List.getD_cons_succ, pow_zero, pow_succ']
      rw [show ∑ j ∈ Finset.range (encodeBinaryNat (n / 2)).length,
            (if (encodeBinaryNat (n / 2)).getD j false then 2 * 2 ^ j else 0) =
            2 * ∑ j ∈ Finset.range (encodeBinaryNat (n / 2)).length,
              (if (encodeBinaryNat (n / 2)).getD j false then 2 ^ j else 0) by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by split_ifs <;> simp,
        ih (n / 2) (Nat.div_lt_self (Nat.pos_of_ne_zero hn0) (by decide))]
      by_cases hmod : n % 2 = 1 <;> simp [hmod] <;> omega

private lemma encodeBinaryNatList_append (l₁ l₂ : List ℕ) :
    encodeBinaryNatList (l₁ ++ l₂) = encodeBinaryNatList l₁ ++ encodeBinaryNatList l₂ := by
  simp [encodeBinaryNatList_def, List.flatMap_append]

private lemma encodeBinaryNatList_flatMap {α : Type*} (l : List α) (g : α → List ℕ) :
    encodeBinaryNatList (l.flatMap g) = l.flatMap (fun x ↦ encodeBinaryNatList (g x)) := by
  rw [encodeBinaryNatList_def, List.flatMap_assoc]
  exact List.flatMap_congr fun _ _ ↦ (encodeBinaryNatList_def _).symm

private lemma enc_len_props (ds : List ℕ) : (encodeBinaryNatList ds).length % 2 = 0 ∧
    ∀ d, (encodeBinaryNatList (d :: ds)).length / 2 =
      (encodeBinaryNat d).length + 1 + (encodeBinaryNatList ds).length / 2 := by
  have hfm : ∀ bs : List Bool, (bs.flatMap fun b ↦ [true, b]).length = 2 * bs.length := fun bs ↦ by
    induction bs with | nil => rfl | cons _ _ ih => simp; omega
  have hev : ∀ l, (encodeBinaryNatList l).length % 2 = 0 := fun l ↦ by
    induction l with | nil => simp [encodeBinaryNatList_nil] | cons d ds ih =>
      rw [encodeBinaryNatList_cons, List.length_append, List.length_append, hfm]; simp; omega
  exact ⟨hev ds, fun d ↦ by
    have := hev ds; rw [encodeBinaryNatList_cons, List.length_append, List.length_append, hfm]
    simp; omega⟩

private lemma getD_enc_cons (d : ℕ) (ds : List ℕ) (p : ℕ) :
    (p < (encodeBinaryNat d).length →
      (encodeBinaryNatList (d :: ds)).getD (2 * p) false = true ∧
      (encodeBinaryNatList (d :: ds)).getD (2 * p + 1) false = (encodeBinaryNat d).getD p false) ∧
    (encodeBinaryNatList (d :: ds)).getD (2 * (encodeBinaryNat d).length) false = false ∧
    (encodeBinaryNatList (d :: ds)).getD (2 * (encodeBinaryNat d).length + 1) false = false ∧
    ((encodeBinaryNatList (d :: ds)).getD (2 * ((encodeBinaryNat d).length + 1 + p)) false =
      (encodeBinaryNatList ds).getD (2 * p) false) ∧
    ((encodeBinaryNatList (d :: ds)).getD (2 * ((encodeBinaryNat d).length + 1 + p) + 1) false =
      (encodeBinaryNatList ds).getD (2 * p + 1) false) := by
  have haux : ∀ (bs r : List Bool) (q : ℕ),
      (q < bs.length → (bs.flatMap (fun b ↦ [true, b]) ++ r).getD (2 * q) false = true ∧
        (bs.flatMap (fun b ↦ [true, b]) ++ r).getD (2 * q + 1) false = bs.getD q false) ∧
      (bs.flatMap (fun b ↦ [true, b]) ++ r).getD (2 * bs.length + q) false = r.getD q false := by
    intro bs r; induction bs with
    | nil => intro q; exact ⟨fun h ↦ by simp at h, by simp⟩
    | cons b bs ih =>
      intro q; refine ⟨fun hq ↦ ?_, ?_⟩
      · cases q with | zero => simp | succ q' =>
          simpa [show 2 * (q' + 1) = 2 * q' + 2 by omega,
            show 2 * (q' + 1) + 1 = (2 * q' + 1) + 2 by omega] using (ih q').1 (by simpa using hq)
      · simpa [show 2 * (bs.length + 1) + q = (2 * bs.length + q) + 2 by omega] using (ih q).2
  rw [encodeBinaryNatList_cons, List.append_assoc]
  have hr := fun q ↦ (haux (encodeBinaryNat d) ([false, false] ++ encodeBinaryNatList ds) q).2
  refine ⟨(haux _ _ p).1, by simpa using hr 0, by simpa using hr 1,
    by simpa [show 2 * ((encodeBinaryNat d).length + 1 + p) =
      2 * (encodeBinaryNat d).length + (2 * p + 2) by omega] using hr (2 * p + 2),
    by simpa [show 2 * ((encodeBinaryNat d).length + 1 + p) + 1 =
      2 * (encodeBinaryNat d).length + (2 * p + 3) by omega] using hr (2 * p + 3)⟩

private lemma list_range_add (a b : ℕ) :
    List.range (a + b) = List.range a ++ (List.range b).map (a + ·) := by
  induction b with | zero => simp | succ b ih =>
    rw [show a + (b + 1) = (a + b) + 1 by omega, List.range_succ, ih, List.range_succ,
      List.map_append, List.map_cons, List.map_nil, List.append_assoc]

/-! #### Item Indexing, List Length, Singleton Extraction, and Retract Computability -/

private def itemIdx (L : List Bool) (p : ℕ) : ℕ :=
  ((List.range p).filter fun q ↦ !(L.getD (2 * q) false)).length

private lemma itemIdx_cons (d : ℕ) (ds : List ℕ) :
    (∀ p ≤ (encodeBinaryNat d).length, itemIdx (encodeBinaryNatList (d :: ds)) p = 0) ∧
    (∀ q, itemIdx (encodeBinaryNatList (d :: ds)) ((encodeBinaryNat d).length + 1 + q) =
      1 + itemIdx (encodeBinaryNatList ds) q) := by
  let m := (encodeBinaryNat d).length
  let f (q : ℕ) := !((encodeBinaryNatList (d :: ds)).getD (2 * q) false)
  have h1 : ∀ p ≤ m, ((List.range p).filter f).length = 0 := fun p hp ↦ by
    rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]; intro q hq; dsimp [f]
    rw [((getD_enc_cons d ds q).1 ((List.mem_range.mp hq).trans_le hp)).1]; simp
  have hpre : ((List.range (m + 1)).filter f).length = 1 := by
    rw [List.range_succ, List.filter_append, List.length_append, h1 m le_rfl, Nat.zero_add]
    simp only [List.filter_cons, List.filter_nil, f, m, (getD_enc_cons d ds 0).2.1, Bool.not_false]
    rfl
  refine ⟨h1, fun q ↦ ?_⟩
  change ((List.range (m + 1 + q)).filter f).length = _
  rw [list_range_add (m + 1) q, List.filter_append, List.length_append, hpre, List.filter_map,
    List.length_map]; congr 2; exact List.filter_congr fun r _ ↦ by
    dsimp [Function.comp_def, f]; rw [(getD_enc_cons d ds r).2.2.2.1]

private lemma itemIdx_total (ds : List ℕ) :
    itemIdx (encodeBinaryNatList ds) ((encodeBinaryNatList ds).length / 2) = ds.length := by
  induction ds with | nil => simp [itemIdx] | cons d ds ih =>
    rw [(enc_len_props ds).2 d, (itemIdx_cons d ds).2, ih]; simp; omega

private lemma extractSingleton_eq (ds : List ℕ) {i : ℕ} (hi : i < ds.length) :
    (List.range ((encodeBinaryNatList ds).length / 2)).flatMap (fun p ↦
      if itemIdx (encodeBinaryNatList ds) p = i then
        [(encodeBinaryNatList ds).getD (2 * p) false,
         (encodeBinaryNatList ds).getD (2 * p + 1) false]
      else []) = encodeBinaryNatList [ds.getD i 0] := by
  induction ds generalizing i with | nil => simp at hi | cons d ds ih =>
    let m := (encodeBinaryNat d).length; let B' := (encodeBinaryNatList ds).length / 2
    let L := encodeBinaryNatList (d :: ds); let L' := encodeBinaryNatList ds
    let P (p : ℕ) := [L.getD (2 * p) false, L.getD (2 * p + 1) false]
    rw [(enc_len_props ds).2 d, list_range_add (m + 1) B', List.range_succ,
      List.flatMap_append, List.flatMap_append]
    cases i with
    | zero =>
      have hrb : encodeBinaryNat d = (List.range m).map fun p ↦ (encodeBinaryNat d).getD p false :=
        List.ext_getElem (by simp [m]) fun p hp _ ↦ by
          simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simpa [m] using hp)]
      have h1 : (List.range m).flatMap (fun p ↦ if itemIdx L p = 0 then P p else []) =
          (encodeBinaryNat d).flatMap (fun b ↦ [true, b]) := by
        conv_rhs => rw [hrb, List.flatMap_map]
        refine List.flatMap_congr fun p hp ↦ ?_; have hpm := List.mem_range.mp hp
        dsimp [P]; rw [ite_eq_left ((itemIdx_cons d ds).1 p hpm.le),
          ((getD_enc_cons d ds p).1 hpm).1, ((getD_enc_cons d ds p).1 hpm).2]
      have h2 : [m].flatMap (fun p ↦ if itemIdx L p = 0 then P p else []) = [false, false] := by
        simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, P]
        rw [ite_eq_left ((itemIdx_cons d ds).1 m le_rfl),
          (getD_enc_cons d ds 0).2.1, (getD_enc_cons d ds 0).2.2.1]
      have h3 : ((List.range B').map (m + 1 + ·)).flatMap
          (fun p ↦ if itemIdx L p = 0 then P p else []) = [] := by
        rw [List.flatMap_map, List.flatMap_eq_nil_iff]
        intro q _; rw [ite_eq_right (by rw [(itemIdx_cons d ds).2]; omega)]
      rw [h1, h2, h3, List.append_nil]; simp [encodeBinaryNatList_cons]
    | succ i' =>
      have hi' : i' < ds.length := by simpa using hi
      have h1 : (List.range m).flatMap (fun p ↦ if itemIdx L p = i' + 1 then P p else []) = [] :=
        List.flatMap_eq_nil_iff.mpr fun p hp ↦
          ite_eq_right (by rw [(itemIdx_cons d ds).1 p (List.mem_range.mp hp).le]; omega)
      have h2 : [m].flatMap (fun p ↦ if itemIdx L p = i' + 1 then P p else []) = [] := by
        simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
        rw [ite_eq_right (by rw [(itemIdx_cons d ds).1 m le_rfl]; omega)]
      have h3 : ((List.range B').map (m + 1 + ·)).flatMap
          (fun p ↦ if itemIdx L p = i' + 1 then P p else []) =
          encodeBinaryNatList [ds.getD i' 0] := by
        rw [List.flatMap_map, ← ih hi']; refine List.flatMap_congr fun q _ ↦ ?_
        dsimp [Function.comp_def, P, L, L']
        rw [(itemIdx_cons d ds).2 q, (getD_enc_cons d ds q).2.2.2.1,
          (getD_enc_cons d ds q).2.2.2.2]
        by_cases hq : itemIdx L' q = i'
        · rw [ite_eq_left (by omega : 1 + itemIdx L' q = i' + 1), ite_eq_left hq]
        · rw [ite_eq_right (by omega : 1 + itemIdx L' q ≠ i' + 1), ite_eq_right hq]
      rw [h1, h2, h3, List.nil_append, List.nil_append, List.getD_cons_succ]

private lemma computableInPolyTime_itemIdx :
    ComputableInPolyTime (encodeProdList (id : List Bool → List Bool) unaryUnit) unaryUnit
      (fun p : List Bool × ℕ ↦ itemIdx p.1 p.2) :=
  psnd.count_lt (pgetD (pfst.comp pfst) (pmul (pconst 2) psnd)).not

private lemma computableInPolyTime_len_bin :
    ComputableInPolyTime encodeBinaryNatList unaryUnit (fun ds : List ℕ ↦ ds.length) :=
  ((hL_bin.prodMk hB_bin).comp computableInPolyTime_itemIdx).of_eq fun ds ↦ itemIdx_total ds

private lemma computableInPolyTime_extractSingleton :
    ComputableInPolyTime (encodeProdList encodeBinaryNatList unaryUnit) (id : List Bool → List Bool)
      (fun p : List ℕ × ℕ ↦
        (List.range ((encodeBinaryNatList p.1).length / 2)).flatMap fun q ↦
          if itemIdx (encodeBinaryNatList p.1) q = p.2 then
            [(encodeBinaryNatList p.1).getD (2 * q) false,
             (encodeBinaryNatList p.1).getD (2 * q + 1) false] else []) := by
  let encQ := encodeProdList (encodeProdList encodeBinaryNatList unaryUnit) unaryUnit
  have hL : ComputableInPolyTime encQ (id : List Bool → List Bool)
      (fun q : (List ℕ × ℕ) × ℕ ↦ encodeBinaryNatList q.1.1) := (pfst.comp pfst).comp hL_bin
  have hCond := peq ((hL.prodMk psnd).comp computableInPolyTime_itemIdx) (pfst.comp psnd)
  have hPair := pcons (pgetD hL (pmul (pconst 2) psnd))
    (pcons (pgetD hL (padd (pmul (pconst 2) psnd) (pconst 1))) (pconst []))
  refine ((pfst.comp hB_bin).build_flatMap_bool
    (ComputableInPolyTime.ite hCond hPair (pconst []))).of_eq fun ⟨ds, i⟩ ↦ ?_
  dsimp [Function.comp_apply]; refine List.flatMap_congr fun q _ ↦ ?_
  by_cases hq : itemIdx (encodeBinaryNatList ds) q = i
  · rw [ite_eq_left (decide_eq_true hq), ite_eq_left hq]
  · rw [ite_eq_right (by rw [decide_eq_false hq]; decide), ite_eq_right hq]

/-- Polynomial-time computability of `ndsrToNatList : NDSRNatDecisionInstance → List ℕ`. -/
theorem computableInPolyTime_ndsrToNatList :
    ComputableInPolyTime encodeNDSR encodeBinaryNatList ndsrToNatList :=
  (computableInPolyTime_id (id : List Bool → List Bool)).reencode fun _ ↦ rfl

/-- Polynomial-time computability of `natListToNDSR : List ℕ → NDSRNatDecisionInstance`. -/
theorem computableInPolyTime_natListToNDSR :
    ComputableInPolyTime encodeBinaryNatList encodeNDSR natListToNDSR := by
  have hCond : ComputableInPolyTime encodeBinaryNatList encodeBool
      (fun l : List ℕ ↦ decide (5 ≤ l.length ∧ l.length % 5 = 0)) :=
    ((ple (pconst 5) computableInPolyTime_len_bin).and
      (peq (pmod computableInPolyTime_len_bin (pconst 5)) (pconst 0))).of_eq fun l ↦ by simp
  refine (ComputableInPolyTime.ite hCond hL_bin
    (pconst (encodeBinaryNatList [0, 0, 0, 0, 0]))).of_encode_eq fun l ↦ ?_
  rw [encodeNDSR_def, ndsrToNatList_natListToNDSR]
  by_cases h : 5 ≤ l.length ∧ l.length % 5 = 0 <;> simp [h]

/-! #### Binary Column-Carry Half-Sum (`ds.sum / 2`) and Unary-to-Binary Encoding -/

private def encBitIdx (L : List Bool) : ℕ → ℕ
  | 0 => 0 | p + 1 => if L.getD (2 * p) false then encBitIdx L p + 1 else 0

private lemma encBitIdx_le (L : List Bool) (p : ℕ) : encBitIdx L p ≤ p := by
  induction p with | zero => exact le_rfl | succ p ih => rw [encBitIdx]; split_ifs <;> omega

private lemma encBitIdx_cons (d : ℕ) (ds : List ℕ) :
    (∀ p ≤ (encodeBinaryNat d).length, encBitIdx (encodeBinaryNatList (d :: ds)) p = p) ∧
    (∀ q, encBitIdx (encodeBinaryNatList (d :: ds)) ((encodeBinaryNat d).length + 1 + q) =
      encBitIdx (encodeBinaryNatList ds) q) := by
  let m := (encodeBinaryNat d).length; refine ⟨fun p hp ↦ ?_, fun q ↦ ?_⟩
  · induction p with | zero => rfl | succ p ih =>
      rw [encBitIdx, ((getD_enc_cons d ds p).1 (by omega)).1, ih (by omega)]; rfl
  · induction q with
    | zero => simp only [encBitIdx, (getD_enc_cons d ds 0).2.1]; rfl
    | succ q ih => rw [show m + 1 + (q + 1) = (m + 1 + q) + 1 by omega, encBitIdx, encBitIdx,
        (getD_enc_cons d ds q).2.2.2.1, ih]

private def colSum (L : List Bool) (j : ℕ) : ℕ :=
  ((List.range (L.length / 2)).filter fun p ↦
    L.getD (2 * p) false && decide (encBitIdx L p = j) && L.getD (2 * p + 1) false).length

private lemma colSum_le_half_len (L : List Bool) (j : ℕ) : colSum L j ≤ L.length / 2 :=
  (List.length_filter_le _ _).trans (by simp)

private lemma colSum_eq_zero_of_le {L : List Bool} {j : ℕ} (hj : L.length / 2 ≤ j) :
    colSum L j = 0 := by
  rw [colSum, List.length_eq_zero_iff, List.filter_eq_nil_iff]; intro p hp
  have := List.mem_range.mp hp; have := encBitIdx_le L p; simp [show encBitIdx L p ≠ j by omega]

private lemma sum_colSum_eq (ds : List ℕ) :
    ∑ j ∈ Finset.range ((encodeBinaryNatList ds).length / 2),
      colSum (encodeBinaryNatList ds) j * 2 ^ j = ds.sum := by
  have hfreq : ∀ m j, ((List.range m).filter (fun p ↦ decide (p = j))).length =
      if j < m then 1 else 0 := fun m j ↦ by
    induction m with | zero => simp | succ m ih =>
      rw [List.range_succ, List.filter_append, List.length_append, ih]
      by_cases h : m = j
      · subst h; simp
      · by_cases hlt : j < m <;> simp [h, hlt, show (j < m + 1) ↔ (j < m) by omega]
  induction ds with | nil => simp | cons d ds ih =>
    let m := (encodeBinaryNat d).length; let B' := (encodeBinaryNatList ds).length / 2
    let L := encodeBinaryNatList (d :: ds); let L' := encodeBinaryNatList ds
    let ind (j : ℕ) := if j < m ∧ (encodeBinaryNat d).getD j false = true then 1 else 0
    have hcol : ∀ j, colSum L j = ind j + colSum L' j := fun j ↦ by
      let f (p : ℕ) := L.getD (2 * p) false && decide (encBitIdx L p = j) &&
        L.getD (2 * p + 1) false
      have hmid : ([m].filter f).length = 0 := by
        simp only [List.filter_cons, List.filter_nil, f, L, m, (getD_enc_cons d ds 0).2.1,
          Bool.false_and]; rfl
      have hpre : ((List.range m).filter f).length = ind j := by
        rw [List.filter_congr (q := fun p ↦ decide (p = j) && (encodeBinaryNat d).getD j false)
            fun p hp ↦ by
          have hpm := List.mem_range.mp hp; dsimp [f, L]
          rw [((getD_enc_cons d ds p).1 hpm).1, (encBitIdx_cons d ds).1 p hpm.le,
            ((getD_enc_cons d ds p).1 hpm).2]
          by_cases hjp : p = j <;> [subst hjp; skip] <;> simp [*]]
        by_cases hc : (encodeBinaryNat d).getD j false = true
        · rw [List.filter_congr (q := fun p ↦ decide (p = j)) fun _ _ ↦ by
            rw [hc, Bool.and_true], hfreq m j]
          by_cases hj : j < m
          · rw [ite_eq_left hj]; dsimp [ind]; rw [ite_eq_left ⟨hj, hc⟩]
          · rw [ite_eq_right hj]; dsimp [ind]; rw [ite_eq_right fun h ↦ hj h.1]
        · have hcf : (encodeBinaryNat d).getD j false = false := Bool.eq_false_iff.mpr hc
          simp only [ind, show ¬ (j < m ∧ (encodeBinaryNat d).getD j false = true) from
            fun h ↦ hc h.2, ↓reduceIte, List.length_eq_zero_iff, List.filter_eq_nil_iff]
          intro p _; rw [hcf, Bool.and_false]; simp
      have hpost : (((List.range B').map (m + 1 + ·)).filter f).length = colSum L' j := by
        rw [colSum, List.filter_map, List.length_map]; congr 1
        exact List.filter_congr fun q _ ↦ by
          dsimp [Function.comp_def, f, L, L']
          rw [(getD_enc_cons d ds q).2.2.2.1, (encBitIdx_cons d ds).2 q,
            (getD_enc_cons d ds q).2.2.2.2]
      change ((List.range ((encodeBinaryNatList (d :: ds)).length / 2)).filter f).length = _
      rw [(enc_len_props ds).2 d, list_range_add (m + 1) B', List.range_succ, List.filter_append,
        List.filter_append, List.length_append, List.length_append, hpre, hmid, hpost, add_zero]
    rw [(enc_len_props ds).2 d, List.sum_cons, ← ih,
      show (∑ j ∈ Finset.range (m + 1 + B'), colSum L j * 2 ^ j) =
        (∑ j ∈ Finset.range (m + 1 + B'), ind j * 2 ^ j) +
        ∑ j ∈ Finset.range (m + 1 + B'), colSum L' j * 2 ^ j from
        (Finset.sum_add_distrib.symm.trans
          (Finset.sum_congr rfl fun j _ ↦ by rw [hcol j, Nat.add_mul])).symm]
    have h1 : (∑ j ∈ Finset.range (m + 1 + B'), ind j * 2 ^ j) = d := by
      rw [Finset.sum_range_add, Finset.sum_range_succ,
        show (∑ x ∈ Finset.range B', ind (m + 1 + x) * 2 ^ (m + 1 + x)) = 0 from
          Finset.sum_eq_zero fun x _ ↦ by simp [ind, show ¬ m + 1 + x < m by omega],
        show ind m * 2 ^ m = 0 by simp [ind], add_zero, add_zero,
        show (∑ j ∈ Finset.range m, ind j * 2 ^ j) = ∑ j ∈ Finset.range (encodeBinaryNat d).length,
          if (encodeBinaryNat d).getD j false then 2 ^ j else 0 from (Finset.sum_congr rfl
            fun j hj ↦ by
              have hjm : j < m := Finset.mem_range.mp hj
              dsimp [ind]; cases (encodeBinaryNat d).getD j false <;> simp [hjm]),
        sum_bits_pow_eq d]
    have h2 : (∑ j ∈ Finset.range (m + 1 + B'), colSum L' j * 2 ^ j) =
        ∑ j ∈ Finset.range B', colSum L' j * 2 ^ j := by
      rw [show m + 1 + B' = B' + (m + 1) by omega, Finset.sum_range_add,
        show (∑ x ∈ Finset.range (m + 1), colSum L' (B' + x) * 2 ^ (B' + x)) = 0 from
          Finset.sum_eq_zero fun x _ ↦ by
            rw [colSum_eq_zero_of_le (by omega : B' ≤ B' + x), zero_mul], add_zero]
    rw [h1, h2]

private lemma ds_sum_lt_two_pow (ds : List ℕ) :
    ds.sum < 2 ^ ((encodeBinaryNatList ds).length / 2) := by
  induction ds with | nil => simp | cons d ds ih =>
    let m := (encodeBinaryNat d).length; let B' := (encodeBinaryNatList ds).length / 2
    have hgeom : ∀ k : ℕ, ∑ j ∈ Finset.range k, 2 ^ j + 1 = 2 ^ k := fun k ↦ by
      induction k with | zero => simp | succ k ihk => rw [Finset.sum_range_succ, pow_succ']; omega
    have hd_lt : d < 2 ^ m := by
      have hle : d ≤ ∑ j ∈ Finset.range m, 2 ^ j := by
        rw [← sum_bits_pow_eq d]
        exact Finset.sum_le_sum fun j _ ↦ by split_ifs <;> [exact le_rfl; exact Nat.zero_le _]
      have := hgeom m; omega
    have h1 := Nat.pow_le_pow_right (by decide : 1 ≤ 2) (by omega : m ≤ m + B')
    have h2 := Nat.pow_le_pow_right (by decide : 1 ≤ 2) (by omega : B' ≤ m + B')
    rw [(enc_len_props ds).2 d, List.sum_cons]
    calc d + ds.sum < 2 ^ m + 2 ^ B' := Nat.add_lt_add hd_lt ih
      _ ≤ 2 ^ (m + B') + 2 ^ (m + B') := Nat.add_le_add h1 h2
      _ = 2 ^ (m + 1 + B') := by rw [show m + 1 + B' = (m + B') + 1 by omega, pow_succ']; omega

private def carryAt (L : List Bool) : ℕ → ℕ
  | 0 => 0 | j + 1 => (carryAt L j + colSum L j) / 2

private lemma carryAt_le_half_len (L : List Bool) (j : ℕ) : carryAt L j ≤ L.length / 2 := by
  induction j with | zero => exact Nat.zero_le _ | succ j ih =>
    rw [carryAt]; have := colSum_le_half_len L j; omega

private lemma sum_col_eq_bits_add_carry (c k : ℕ → ℕ) (B : ℕ) (hk0 : k 0 = 0)
    (hstep : ∀ j < B, k (j + 1) = (k j + c j) / 2) : ∀ m ≤ B,
      (∑ j ∈ Finset.range m, c j * 2 ^ j) =
        (∑ j ∈ Finset.range m, ((k j + c j) % 2) * 2 ^ j) + k m * 2 ^ m := by
  intro m; induction m with | zero => intro _; simp [hk0] | succ m ih =>
    intro hm; rw [Finset.sum_range_succ, Finset.sum_range_succ, ih (by omega), hstep m (by omega),
      pow_succ']
    have hdm : 2 * ((k m + c m) / 2) + (k m + c m) % 2 = k m + c m := Nat.div_add_mod _ 2
    have hpow : (k m + c m) * 2 ^ m = ((k m + c m) % 2) * 2 ^ m + ((k m + c m) / 2) * (2 * 2 ^ m) :=
      calc (k m + c m) * 2 ^ m = (2 * ((k m + c m) / 2) + (k m + c m) % 2) * 2 ^ m := by rw [hdm]
        _ = ((k m + c m) % 2) * 2 ^ m + ((k m + c m) / 2) * (2 * 2 ^ m) := by ring
    linarith

private def halfBit (L : List Bool) (j : ℕ) : Bool :=
  decide ((carryAt L (j + 1) + colSum L (j + 1)) % 2 = 1)

private lemma halfSum_eq_sum_halfBit (ds : List ℕ) :
    ds.sum / 2 = ∑ j ∈ Finset.range ((encodeBinaryNatList ds).length / 2 - 1),
      (if halfBit (encodeBinaryNatList ds) j then 2 ^ j else 0) := by
  have hsum := sum_col_eq_bits_add_carry (colSum (encodeBinaryNatList ds))
    (carryAt (encodeBinaryNatList ds)) ((encodeBinaryNatList ds).length / 2) rfl (fun _ _ ↦ rfl)
    ((encodeBinaryNatList ds).length / 2) le_rfl
  rw [sum_colSum_eq ds] at hsum; have hlt := ds_sum_lt_two_pow ds
  have hkB : carryAt (encodeBinaryNatList ds) ((encodeBinaryNatList ds).length / 2) = 0 := by
    by_contra hne; have h1 := Nat.le_mul_of_pos_left (2 ^ ((encodeBinaryNatList ds).length / 2))
      (Nat.pos_of_ne_zero hne); omega
  rw [hkB, zero_mul, add_zero] at hsum
  rcases eq_or_ne ((encodeBinaryNatList ds).length / 2) 0 with hB0 | hBne
  · have hds0 : ds.sum = 0 := by rw [hsum, hB0]; simp
    rw [hB0, hds0]; simp
  · obtain ⟨M, hM⟩ : ∃ M, (encodeBinaryNatList ds).length / 2 = M + 1 :=
      ⟨(encodeBinaryNatList ds).length / 2 - 1, by omega⟩
    rw [hM, Finset.sum_range_succ'] at hsum
    have hbit0 : (carryAt (encodeBinaryNatList ds) 0 + colSum (encodeBinaryNatList ds) 0) % 2 < 2 :=
      Nat.mod_lt _ (by decide)
    have hshift : (∑ j ∈ Finset.range M, ((carryAt (encodeBinaryNatList ds) (j + 1) +
        colSum (encodeBinaryNatList ds) (j + 1)) % 2) * 2 ^ (j + 1)) =
        2 * ∑ j ∈ Finset.range M, (if halfBit (encodeBinaryNatList ds) j then 2 ^ j else 0) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_; rw [pow_succ']; dsimp [halfBit]
      rcases Nat.mod_two_eq_zero_or_one (carryAt (encodeBinaryNatList ds) (j + 1) +
        colSum (encodeBinaryNatList ds) (j + 1)) with h0 | h1
      · simp [h0]
      · simp [h1]
    rw [hshift, pow_zero, mul_one] at hsum
    rw [show (encodeBinaryNatList ds).length / 2 - 1 = M by omega]; omega

private def hiBitPrefixRec (f : ℕ → Bool) : ℕ → ℕ
  | 0 => 0 | j + 1 => if f j then j + 1 else hiBitPrefixRec f j

private lemma hiBitPrefixRec_props (f : ℕ → Bool) (M : ℕ) :
    hiBitPrefixRec f M ≤ M ∧ (hiBitPrefixRec f M = 0 ∨ f (hiBitPrefixRec f M - 1) = true) ∧
      ∀ j, hiBitPrefixRec f M ≤ j → j < M → f j = false := by
  induction M with
  | zero => exact ⟨le_rfl, Or.inl rfl, fun _ _ h ↦ False.elim (Nat.not_lt_zero _ h)⟩
  | succ M ih =>
    obtain ⟨h1, h2, h3⟩ := ih; rw [hiBitPrefixRec]
    by_cases hM : f M = true
    · rw [ite_eq_left hM]
      exact ⟨le_rfl, Or.inr (by simpa using hM), fun _ hj1 hj2 ↦ False.elim (by omega)⟩
    · have hMf : f M = false := Bool.eq_false_iff.mpr hM
      rw [ite_eq_right (by rw [hMf]; decide)]
      refine ⟨h1.trans (Nat.le_succ M), h2, fun j hj1 hj2 ↦ ?_⟩
      rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp hj2) with hjlt | rfl
      · exact h3 j hj1 hjlt
      · exact hMf

private lemma sum_pow_hiBitPrefixRec (f : ℕ → Bool) (M : ℕ) :
    ∑ j ∈ Finset.range M, (if f j then 2 ^ j else 0) =
      ∑ j ∈ Finset.range (hiBitPrefixRec f M), (if f j then 2 ^ j else 0) := by
  obtain ⟨hle, _, hfalse⟩ := hiBitPrefixRec_props f M
  obtain ⟨d, hd⟩ : ∃ d, M = hiBitPrefixRec f M + d := ⟨M - hiBitPrefixRec f M, by omega⟩
  conv_lhs => rw [hd, Finset.sum_range_add]
  have hzero : ∑ x ∈ Finset.range d,
      (if f (hiBitPrefixRec f M + x) then 2 ^ (hiBitPrefixRec f M + x) else 0) = 0 :=
    Finset.sum_eq_zero fun x hx ↦ by
      have hxlt := Finset.mem_range.mp hx; rw [hfalse _ (by omega) (by omega)]; simp
  rw [hzero, add_zero]

private lemma encodeBinaryNat_eq_map_range (len : ℕ) (f : ℕ → Bool)
    (hlen : len = 0 ∨ f (len - 1) = true) :
    encodeBinaryNat (∑ j ∈ Finset.range len, (if f j then 2 ^ j else 0)) =
      (List.range len).map f := by
  induction len generalizing f with | zero => simp | succ len ih =>
    have hf_top : f len = true := hlen.elim (fun h0 ↦ absurd h0 (Nat.succ_ne_zero _))
      (fun h1 ↦ (Nat.add_sub_cancel len 1) ▸ h1)
    let N' := ∑ j ∈ Finset.range len, (if f (j + 1) then 2 ^ j else 0)
    have hsplit : (∑ j ∈ Finset.range (len + 1), (if f j then 2 ^ j else 0)) =
        (if f 0 then 1 else 0) + 2 * N' := by
      rw [Finset.sum_range_succ', pow_zero, add_comm,
        show (∑ j ∈ Finset.range len, if f (j + 1) then 2 ^ (j + 1) else 0) = 2 * N' by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_; rw [pow_succ']
          by_cases hf : f (j + 1) = true
          · simp [hf]
          · simp [hf]]
    rw [hsplit]; cases len with
    | zero => have hf0 : f 0 = true := hf_top; simp [N', hf0, encodeBinaryNat_def, Nat.one_bits]
    | succ len' =>
      have hN'_pos : 0 < N' := by
        have hterm : 2 ^ len' ≤ N' := by
          simpa [hf_top] using Finset.single_le_sum (f := fun j ↦ if f (j + 1) then 2 ^ j else 0)
            (fun _ _ ↦ Nat.zero_le _) (Finset.mem_range.mpr (Nat.lt_succ_self len'))
        have : 0 < 2 ^ len' := by positivity
        omega
      have hmod : ((if f 0 then 1 else 0) + 2 * N') % 2 = if f 0 then 1 else 0 := by
        cases f 0 <;> simp
      have hdiv : ((if f 0 then 1 else 0) + 2 * N') / 2 = N' := by
        cases f 0
        · simp
        · simp; omega
      have hrange : List.range (len' + 2) = 0 :: (List.range (len' + 1)).map (1 + ·) := by
        rw [show len' + 2 = 1 + (len' + 1) by omega, list_range_add 1 (len' + 1)]; rfl
      rw [encodeBinaryNat_eq_cons _ (by omega), hmod, hdiv,
        ih (fun j ↦ f (j + 1)) (Or.inr (by simpa using hf_top)), hrange, List.map_cons]
      cases f 0 <;> simp [List.map_map, Function.comp_def, add_comm]

private lemma computableInPolyTime_bitsOfSum {α αΓ : Type} [Finite αΓ] {ea : α → List αΓ}
    {bound : α → ℕ} {bit : α × ℕ → Bool} {val : α → ℕ}
    (hbound : ComputableInPolyTime ea unaryUnit bound)
    (hbit : ComputableInPolyTime (encodeProdList ea unaryUnit) encodeBool bit)
    (hval : ∀ x, val x = ∑ j ∈ Finset.range (bound x), if bit (x, j) then 2 ^ j else 0) :
    ComputableInPolyTime ea (id : List Bool → List Bool) (fun x ↦ encodeBinaryNat (val x)) := by
  let step : (α × ℕ) × List Bool → List Bool :=
    fun q ↦ if bit q.1 then true :: List.replicate q.1.2 true else q.2
  have hinv : ∀ x k, iterUnary step (fun _ ↦ []) x k =
      List.replicate (hiBitPrefixRec (fun j ↦ bit (x, j)) k) true := fun x k ↦ by
    induction k with | zero => rw [iterUnary_zero]; rfl | succ k ih =>
      rw [iterUnary_succ]; dsimp [step]; rw [ih, hiBitPrefixRec]
      cases bit (x, k) <;> simp [List.replicate_succ]
  have hStep : ComputableInPolyTime
      (encodeProdList (encodeProdList ea unaryUnit) (id : List Bool → List Bool))
      (id : List Bool → List Bool) step :=
    ComputableInPolyTime.ite (pfst.comp hbit) (((pconst true).prodMk (((pfst.comp psnd).prodMk
      (pconst true)).comp computableInPolyTime_list_replicate)).comp computableInPolyTime_list_cons)
      psnd
  obtain ⟨B, hB⟩ := hbound.exists_output_length_poly
  have hHiLen : ComputableInPolyTime ea unaryUnit
      (fun x ↦ hiBitPrefixRec (fun j ↦ bit (x, j)) (bound x)) := by
    have hiter := hbound.iterate_unary (pconst []) hStep B fun x j hj ↦ by
      rw [hinv x j, List.length_replicate]
      exact (hiBitPrefixRec_props _ j).1.trans (hj.trans (by simpa [length_unaryUnit] using hB x))
    exact (hiter.comp (computableInPolyTime_length id)).of_eq fun x ↦ by
      dsimp [Function.comp_apply]; rw [hinv x (bound x), List.length_replicate]
  refine (hHiLen.build_bool_list hbit).of_eq fun x ↦ ?_
  rw [hval x, sum_pow_hiBitPrefixRec]
  exact (encodeBinaryNat_eq_map_range _ _ (hiBitPrefixRec_props _ _).2.1).symm

private lemma divPow2_sum_bits (n m : ℕ) (hn : n < 2 ^ m) :
    n = ∑ j ∈ Finset.range m, if decide ((n / 2 ^ j) % 2 = 1) then 2 ^ j else 0 := by
  induction m generalizing n with | zero => simp [show n = 0 by omega] | succ m ih =>
    rw [Finset.sum_range_succ', pow_zero, Nat.div_one]
    have hdiv : n / 2 < 2 ^ m := by rw [pow_succ'] at hn; omega
    have hshift : (∑ j ∈ Finset.range m, if decide ((n / 2 ^ (j + 1)) % 2 = 1) then 2 ^ (j + 1)
        else 0) = 2 * ∑ j ∈ Finset.range m,
          if decide (((n / 2) / 2 ^ j) % 2 = 1) then 2 ^ j else 0 := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [pow_succ', ← Nat.div_div_eq_div_mul]; split_ifs <;> simp [mul_comm]
    rw [hshift, ← ih (n / 2) hdiv]; rcases Nat.mod_two_eq_zero_or_one n with h0 | h0 <;>
      simp [h0] <;> omega

private lemma computableInPolyTime_encodeBinaryNat_unary :
    ComputableInPolyTime unaryUnit (id : List Bool → List Bool) encodeBinaryNat := by
  let enc := encodeProdList unaryUnit unaryUnit
  let step : ((ℕ × ℕ) × ℕ) × List Bool → List Bool := fun q ↦ List.replicate (q.2.length / 2) true
  have hinv : ∀ (p : ℕ × ℕ) (k : ℕ), iterUnary step (fun x ↦ List.replicate x.1 true) p k =
      List.replicate (p.1 / 2 ^ k) true := fun ⟨n, j⟩ k ↦ by
    induction k with | zero => rw [iterUnary_zero]; simp | succ k ih =>
      rw [iterUnary_succ]; dsimp [step]; rw [ih, List.length_replicate, pow_succ,
        Nat.div_div_eq_div_mul]
  have hStep : ComputableInPolyTime (encodeProdList (encodeProdList enc unaryUnit) id)
      (id : List Bool → List Bool) step := ((pdiv (psnd.comp (computableInPolyTime_length id))
    (pconst 2)).prodMk (pconst true)).comp computableInPolyTime_list_replicate
  have hInit : ComputableInPolyTime enc (id : List Bool → List Bool)
      (fun p : ℕ × ℕ ↦ List.replicate p.1 true) :=
    (pfst.prodMk (pconst true)).comp computableInPolyTime_list_replicate
  have hDivPow : ComputableInPolyTime enc unaryUnit (fun p : ℕ × ℕ ↦ p.1 / 2 ^ p.2) := by
    have hiter := psnd.iterate_unary hInit hStep Polynomial.X fun ⟨n, j⟩ k _ ↦ by
      rw [hinv (n, j) k]; simp only [List.length_replicate, Polynomial.eval_X,
        length_encodeProdList, length_unaryUnit]
      exact (Nat.div_le_self n _).trans (Nat.le_add_right n j)
    exact (hiter.comp (computableInPolyTime_length id)).of_eq fun ⟨n, j⟩ ↦ by
      dsimp [Function.comp_apply]; rw [hinv (n, j) j, List.length_replicate]
  exact computableInPolyTime_bitsOfSum (computableInPolyTime_id unaryUnit)
    (peq (pmod hDivPow (pconst 2)) (pconst 1)) fun n ↦ divPow2_sum_bits n n Nat.lt_two_pow_self

private lemma computableInPolyTime_wrapBinaryNat :
    ComputableInPolyTime (id : List Bool → List Bool) (id : List Bool → List Bool)
      (fun bs : List Bool ↦ bs.flatMap (fun b ↦ [true, b]) ++ [false, false]) := by
  have hflat : ComputableInPolyTime (id : List Bool → List Bool) (id : List Bool → List Bool)
      (fun bs : List Bool ↦ (List.range bs.length).flatMap fun i ↦ [true, bs.getD i false]) :=
    (computableInPolyTime_length id).build_flatMap_bool
      (pcons (pconst true) (pcons (pgetD pfst psnd) (pconst [])))
  refine (papp hflat (pconst [false, false])).of_eq fun bs ↦ ?_
  have hrb : bs = (List.range bs.length).map fun i ↦ bs.getD i false :=
    List.ext_getElem (by simp) fun i hi _ ↦ by
      simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simpa using hi)]
  conv_rhs => rw [hrb, List.flatMap_map]

private lemma computableInPolyTime_encodeBinaryNatList_singleton_unary :
    ComputableInPolyTime unaryUnit (id : List Bool → List Bool)
      (fun n : ℕ ↦ encodeBinaryNatList [n]) :=
  (computableInPolyTime_encodeBinaryNat_unary.comp computableInPolyTime_wrapBinaryNat).of_eq
    fun n ↦ by simp [encodeBinaryNatList_cons]

private lemma computableInPolyTime_encBitIdx :
    ComputableInPolyTime (encodeProdList (id : List Bool → List Bool) unaryUnit) unaryUnit
      (fun p : List Bool × ℕ ↦ encBitIdx p.1 p.2) := by
  let enc := encodeProdList (id : List Bool → List Bool) unaryUnit
  let step : ((List Bool × ℕ) × ℕ) × List Bool → List Bool :=
    fun q ↦ if q.1.1.1.getD (2 * q.1.2) false then true :: q.2 else []
  have hinv : ∀ (p : List Bool × ℕ) (k : ℕ), iterUnary step (fun _ ↦ []) p k =
      List.replicate (encBitIdx p.1 k) true := fun ⟨L, p⟩ k ↦ by
    induction k with | zero => rw [iterUnary_zero]; rfl | succ k ih =>
      rw [iterUnary_succ]; dsimp [step]; rw [ih, encBitIdx]
      cases L.getD (2 * k) false <;> simp [List.replicate_succ]
  have hStep : ComputableInPolyTime (encodeProdList (encodeProdList enc unaryUnit) id)
      (id : List Bool → List Bool) step := ComputableInPolyTime.ite
    (pgetD ((pfst.comp pfst).comp pfst) (pmul (pconst 2) (pfst.comp psnd)))
    (((pconst true).prodMk psnd).comp computableInPolyTime_list_cons) (pconst [])
  have hiter := psnd.iterate_unary (ea := enc) (pconst []) hStep Polynomial.X fun ⟨L, p⟩ j hj ↦ by
    rw [hinv (L, p) j]; simp only [enc, List.length_replicate, Polynomial.eval_X,
      length_encodeProdList, id_eq, length_unaryUnit]; exact (encBitIdx_le L j).trans (by omega)
  exact (hiter.comp (computableInPolyTime_length id)).of_eq fun ⟨L, p⟩ ↦ by
    dsimp [Function.comp_apply]; rw [hinv (L, p) p, List.length_replicate]

private lemma computableInPolyTime_colSum :
    ComputableInPolyTime (encodeProdList encodeBinaryNatList unaryUnit) unaryUnit
      (fun p : List ℕ × ℕ ↦ colSum (encodeBinaryNatList p.1) p.2) := by
  let encQ := encodeProdList (encodeProdList encodeBinaryNatList unaryUnit) unaryUnit
  have hL : ComputableInPolyTime encQ (id : List Bool → List Bool)
      (fun q : (List ℕ × ℕ) × ℕ ↦ encodeBinaryNatList q.1.1) := (pfst.comp pfst).comp hL_bin
  have hBitIdx := (hL.prodMk psnd).comp computableInPolyTime_encBitIdx
  exact (pfst.comp hB_bin).count_lt (((pgetD hL (pmul (pconst 2) psnd)).and
    (peq hBitIdx (pfst.comp psnd))).and (pgetD hL (padd (pmul (pconst 2) psnd) (pconst 1))))

private lemma computableInPolyTime_carryAt :
    ComputableInPolyTime (encodeProdList encodeBinaryNatList unaryUnit) unaryUnit
      (fun p : List ℕ × ℕ ↦ carryAt (encodeBinaryNatList p.1) p.2) := by
  let enc := encodeProdList encodeBinaryNatList unaryUnit
  let step : ((List ℕ × ℕ) × ℕ) × List Bool → List Bool :=
    fun q ↦ List.replicate ((q.2.length + colSum (encodeBinaryNatList q.1.1.1) q.1.2) / 2) true
  have hinv : ∀ (p : List ℕ × ℕ) (k : ℕ), iterUnary step (fun _ ↦ []) p k =
      List.replicate (carryAt (encodeBinaryNatList p.1) k) true := fun ⟨ds, j⟩ k ↦ by
    induction k with | zero => rw [iterUnary_zero]; rfl | succ k ih =>
      rw [iterUnary_succ]; dsimp [step]; rw [ih, List.length_replicate, carryAt]
  have hCol : ComputableInPolyTime (encodeProdList (encodeProdList enc unaryUnit)
      (id : List Bool → List Bool)) unaryUnit (fun q : ((List ℕ × ℕ) × ℕ) × List Bool ↦
        colSum (encodeBinaryNatList q.1.1.1) q.1.2) :=
    (((pfst.comp pfst).comp pfst).prodMk (pfst.comp psnd)).comp computableInPolyTime_colSum
  have hStep : ComputableInPolyTime (encodeProdList (encodeProdList enc unaryUnit)
      (id : List Bool → List Bool)) (id : List Bool → List Bool) step :=
    ((pdiv (padd (psnd.comp (computableInPolyTime_length id)) hCol) (pconst 2)).prodMk
      (pconst true)).comp computableInPolyTime_list_replicate
  have hiter := psnd.iterate_unary (ea := enc) (pconst []) hStep Polynomial.X fun ⟨ds, j⟩ k _ ↦ by
    rw [hinv (ds, j) k]; simp only [enc, List.length_replicate, Polynomial.eval_X,
      length_encodeProdList, length_unaryUnit]
    exact (carryAt_le_half_len _ k).trans (Nat.le_add_right_of_le (Nat.div_le_self _ 2))
  exact (hiter.comp (computableInPolyTime_length id)).of_eq fun ⟨ds, j⟩ ↦ by
    dsimp [Function.comp_apply]; rw [hinv (ds, j) j, List.length_replicate]

private lemma computableInPolyTime_encodeBinaryNat_halfSum :
    ComputableInPolyTime encodeBinaryNatList (id : List Bool → List Bool)
      (fun ds : List ℕ ↦ encodeBinaryNat (ds.sum / 2)) := by
  let enc := encodeProdList encodeBinaryNatList unaryUnit
  have hp1 : ComputableInPolyTime enc unaryUnit (fun p : List ℕ × ℕ ↦ p.2 + 1) :=
    padd psnd (pconst 1)
  have hHalfBit := peq (pmod (padd ((pfst.prodMk hp1).comp computableInPolyTime_carryAt)
    ((pfst.prodMk hp1).comp computableInPolyTime_colSum)) (pconst 2)) (pconst 1)
  exact computableInPolyTime_bitsOfSum (psub hB_bin (pconst 1)) hHalfBit halfSum_eq_sum_halfBit

/-- Polynomial-time computability of `partitionToNDSR : List ℕ → NDSRNatDecisionInstance`. -/
theorem computableInPolyTime_partitionToNDSR :
    ComputableInPolyTime encodeBinaryNatList encodeNDSR partitionToNDSR := by
  let eid := (id : List Bool → List Bool); let hN := computableInPolyTime_len_bin
  let s1 := computableInPolyTime_encodeBinaryNatList_singleton_unary
  let hNV := (padd (pmul (pconst 2) hN) (pconst 1)).comp s1
  let hZero := pconst (ea := encodeBinaryNatList) (eb := eid) (encodeBinaryNatList [0])
  let hSnk := (pmul (pconst 2) hN).comp s1
  have hHalf : ComputableInPolyTime encodeBinaryNatList eid
      (fun ds : List ℕ ↦ encodeBinaryNatList [ds.sum / 2]) :=
    (computableInPolyTime_encodeBinaryNat_halfSum.comp computableInPolyTime_wrapBinaryNat).of_eq
      fun ds ↦ by simp [encodeBinaryNatList_cons]
  let hHdr := papp (papp (papp hNV hZero) (papp hSnk hHalf)) hHalf
  let p2 := (psnd : ComputableInPolyTime (encodeProdList encodeBinaryNatList unaryUnit) _ _)
  let h2i := (pmul (pconst 2) p2).comp s1
  let h2i1 := (padd (pmul (pconst 2) p2) (pconst 1)).comp s1
  let h2i2 := (padd (pmul (pconst 2) p2) (pconst 2)).comp s1
  let hZeroI := pconst (ea := encodeProdList encodeBinaryNatList unaryUnit) (eb := eid)
    (encodeBinaryNatList [0])
  let hEdges := hN.build_flatMap_bool (papp (papp
    (papp (papp (papp h2i h2i2) (papp hZeroI computableInPolyTime_extractSingleton)) hZeroI)
    (papp (papp (papp h2i h2i1) (papp hZeroI hZeroI)) computableInPolyTime_extractSingleton))
    (papp (papp (papp h2i1 h2i2) (papp hZeroI hZeroI)) hZeroI))
  refine (papp hHdr hEdges).of_encode_eq fun ds ↦ ?_
  rw [encodeNDSR_def, ndsrToNatList_def, partitionToNDSR_def]
  dsimp only [Function.comp_def]; rw [encodeBinaryNatList_append]; congr 1
  · simp only [show [2 * ds.length + 1, 0, 2 * ds.length, ds.sum / 2, ds.sum / 2] =
        (([2 * ds.length + 1] ++ [0]) ++ ([2 * ds.length] ++ [ds.sum / 2])) ++ [ds.sum / 2]
        from rfl, encodeBinaryNatList_append]
  · rw [encodeBinaryNatList_flatMap, List.flatMap_assoc]; refine List.flatMap_congr fun i hi ↦ ?_
    have hdsi := extractSingleton_eq ds (List.mem_range.mp hi)
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
    rw [show [2 * i, 2 * i + 2, 0, ds.getD i 0, 0] =
          (([2 * i] ++ [2 * i + 2]) ++ ([0] ++ [ds.getD i 0])) ++ [0] from rfl,
      show [2 * i, 2 * i + 1, 0, 0, ds.getD i 0] =
          (([2 * i] ++ [2 * i + 1]) ++ ([0] ++ [0])) ++ [ds.getD i 0] from rfl,
      show [2 * i + 1, 2 * i + 2, 0, 0, 0] =
          (([2 * i + 1] ++ [2 * i + 2]) ++ ([0] ++ [0])) ++ [0] from rfl]
    simp only [encodeBinaryNatList_append, hdsi, List.append_assoc]

/-! ### Section 6: Unconditional $\mathrm{NP}$-Hardness and Concrete Witnesses -/

/-- Polynomial-time many-one reduction from `partitionLanguage` to `bcspDecisionLanguage`. -/
theorem polyTimeManyOneReducible_partition_bcsp :
    PolyTimeManyOneReducible encodeBinaryNatList encodeNDSR
      partitionLanguage bcspDecisionLanguage :=
  polyTimeManyOneReducible_iff.mpr ⟨partitionToNDSR, computableInPolyTime_partitionToNDSR,
    fun ds ↦ (partitionToNDSR_mem_bcspDecisionLanguage_iff ds).symm⟩

/-- Polynomial-time many-one reduction from `partitionLanguage` to `ndsrDecisionLanguage`. -/
theorem polyTimeManyOneReducible_partition_ndsr :
    PolyTimeManyOneReducible encodeBinaryNatList encodeNDSR
      partitionLanguage ndsrDecisionLanguage :=
  polyTimeManyOneReducible_iff.mpr ⟨partitionToNDSR, computableInPolyTime_partitionToNDSR,
    fun ds ↦ (partitionToNDSR_mem_ndsrDecisionLanguage_iff ds).symm⟩

/-- Acyclic zero-activation-cost single-commodity, single-metric budget-constrained shortest path
(`bcspDecisionLanguage`) is unconditionally $\mathrm{NP}$-hard under `encodeNDSR`. -/
theorem bcspDecisionLanguage_isNPHard : IsNPHard encodeNDSR bcspDecisionLanguage :=
  partitionLanguage_isNPHard.of_retract_manyOneReducible polyTimeManyOneReducible_partition_bcsp
    ndsrToNatList natListToNDSR computableInPolyTime_ndsrToNatList
    computableInPolyTime_natListToNDSR natListToNDSR_ndsrToNatList

/-- Network Design with Service Requirements (`ndsrDecisionLanguage`) is unconditionally
$\mathrm{NP}$-hard under `encodeNDSR`. -/
theorem ndsrDecisionLanguage_isNPHard : IsNPHard encodeNDSR ndsrDecisionLanguage :=
  partitionLanguage_isNPHard.of_retract_manyOneReducible polyTimeManyOneReducible_partition_ndsr
    ndsrToNatList natListToNDSR computableInPolyTime_ndsrToNatList
    computableInPolyTime_natListToNDSR natListToNDSR_ndsrToNatList

/-- Concrete yes-instance witness from `[5, 5, 2, 2]`: valid, acyclic with zero activation costs,
and belonging to both `bcspDecisionLanguage` and `ndsrDecisionLanguage`. -/
theorem partitionToNDSR_witness_yes :
    (partitionToNDSR [5, 5, 2, 2]).IsValid ∧
    (∀ e ∈ (partitionToNDSR [5, 5, 2, 2]).edges, e.src < e.dst ∧ e.activationCost = 0) ∧
    partitionToNDSR [5, 5, 2, 2] ∈ bcspDecisionLanguage ∧
    partitionToNDSR [5, 5, 2, 2] ∈ ndsrDecisionLanguage :=
  ⟨partitionToNDSR_isValid _, partitionToNDSR_isDAG _, (partitionToNDSR_mem_bcspDecisionLanguage_iff
    _).mpr ((mem_posPartitionLanguage_iff _).mp partition_witness_5522.2.2.1).2.2,
   (partitionToNDSR_mem_ndsrDecisionLanguage_iff _).mpr
     ((mem_posPartitionLanguage_iff _).mp partition_witness_5522.2.2.1).2.2⟩

/-- Concrete no-instance witness from `[4, 3, 3]`: valid, acyclic with zero activation costs,
possessing a metric-feasible `s`–`t` path (all-direct path of weight `0 ≤ 5`), yet excluded from
both `bcspDecisionLanguage` and `ndsrDecisionLanguage`. -/
theorem partitionToNDSR_witness_no :
    (partitionToNDSR [4, 3, 3]).IsValid ∧
    (∀ e ∈ (partitionToNDSR [4, 3, 3]).edges, e.src < e.dst ∧ e.activationCost = 0) ∧
    Nonempty (((partitionToNDSR [4, 3, 3]).toNDSRInstance (by decide)).FeasiblePath ()) ∧
    partitionToNDSR [4, 3, 3] ∉ bcspDecisionLanguage ∧
    partitionToNDSR [4, 3, 3] ∉ ndsrDecisionLanguage :=
  ⟨partitionToNDSR_isValid _, partitionToNDSR_isDAG _, partitionToNDSR_nonempty_feasiblePath _,
   fun h ↦ partition_witness_433.2.2.1 ((partitionToNDSR_mem_bcspDecisionLanguage_iff _).mp h),
   fun h ↦ partition_witness_433.2.2.1 ((partitionToNDSR_mem_ndsrDecisionLanguage_iff _).mp h)⟩

end Papers.arxiv_2107_01101

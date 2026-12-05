module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Markus Leitner, Ivana Ljubić, Michele
   Monaci, Markus Sinnl, Kübra Tanınmış, "An Exact Method for Fortification Games",
   arXiv:2111.13400, https://arxiv.org/abs/2111.13400, DOI:
   https://doi.org/10.1016/j.ejor.2022.10.038. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Optimization.Bilevel.LayeredDAG
public import Mathlib.Combinatorics.Digraph.Basic
public import Papers.arxiv_2111_13400.Separation
public import Papers.arxiv_2111_13400.Strengthening

/-!
# Three-Level 0-1 Fortification Games: Shortest Path Fortification Game

Continuous-flow and path-based formulations of the Shortest Path Fortification Game (SPFG),
flow-to-simple-path exactness on general directed networks with cycles, path-substituted
fortification cuts, and head/tail path-elimination validity for enumerative strengthening from
Sections 4.2 and 5.2.1 of Markus Leitner, Ivana Ljubić, Michele Monaci, Markus Sinnl, and
Kübra Tanınmış, *An Exact Method for Fortification Games* (`arXiv:2111.13400v2`,
`main_v2.tex`).

## Main declarations

- **SPFG carrier, digraph embedding, and continuous-flow game**:
  `FortificationGame.ShortestPathFortificationGame`,
  `FortificationGame.ShortestPathFortificationGame.ofDigraph`,
  `FortificationGame.ShortestPathFortificationGame.IsUnitSTFlow`,
  `FortificationGame.ShortestPathFortificationGame.isUnitSTFlow_iff_excessAt`,
  `FortificationGame.ShortestPathFortificationGame.spfgFortSet`,
  `FortificationGame.ShortestPathFortificationGame.spfgInterdictSet`,
  `FortificationGame.ShortestPathFortificationGame.spfgInterdictSetAt`,
  `FortificationGame.ShortestPathFortificationGame.spfgRecourseObj`,
  `FortificationGame.ShortestPathFortificationGame.spfgFlowRecourseVal`,
  `FortificationGame.ShortestPathFortificationGame.spfgFlowFortVal`,
  `FortificationGame.ShortestPathFortificationGame.spfgFlowOptVal`.
- **Binary path game bridge and flow-to-path exactness**:
  `FortificationGame.ShortestPathFortificationGame.toFortificationGame`,
  `FortificationGame.ShortestPathFortificationGame.walkIndicator_isUnitSTFlow_of_isPath`,
  `FortificationGame.ShortestPathFortificationGame.pathRecourseSet_nonempty_of_nonempty_arrowWalk`,
  `FortificationGame.ShortestPathFortificationGame.interdictVal_le_spfgRecourseObj_of_isUnitSTFlow`,
  `FortificationGame.ShortestPathFortificationGame.spfgFlowRecourseVal_eq_interdictVal`,
  `FortificationGame.ShortestPathFortificationGame.spfgFlowFortVal_eq_fortVal`,
  `FortificationGame.ShortestPathFortificationGame.spfgFlowOptVal_eq_optVal`,
  `FortificationGame.ShortestPathFortificationGame.spfgFlowOptVal_eq_fortCutReformOptVal`,
  `FortificationGame.ShortestPathFortificationGame.spfgFlowFortVal_eq_sepOptVal`.
- **Path-substituted fortification cuts**:
  `FortificationGame.ShortestPathFortificationGame.spfgPathCutRHS`,
  `FortificationGame.ShortestPathFortificationGame.spfgPathCutRHS_eq_fortCutRHS`,
  `FortificationGame.ShortestPathFortificationGame.spfgPathCutRHS_eq_fortCutRHS_of_isMinOn`,
  `FortificationGame.ShortestPathFortificationGame.spfgPathCutRHS_summand_eq_neg`.
- **Head/tail path-elimination validity**:
  `FortificationGame.arrowWalk_isPath_head_ne`, `FortificationGame.arrowWalk_isPath_tail_ne`,
  `FortificationGame.not_exists_mem_pathRecourseSet_of_same_tail_or_head`,
  `FortificationGame.isEnumCoeffCond_of_no_same_tail_or_head`.
- **Cyclic directed-network witness**:
  `FortificationGame.diamondBidirectionalAdj`, `FortificationGame.diamondBidirectionalDigraph`,
  `FortificationGame.DiamondBidirHom`, `FortificationGame.diamondBidirectionalSPFG`,
  `FortificationGame.diamondBidirectionalSPFG_witness`.

## Source correspondence

Covers `main_v2.tex`:
- Section 4.2 (`\label{section:SPIF}`, lines 959–995): continuous-flow SPFG formulation (lines
  962–978), equivalence with the binary path fortification game and single-level fortification-cut
  reformulation (lines 978–983), and path-substituted fortification cut (lines 984–995).
- Section 5.2.1 (`lines 1288–1293`): head/tail conflict criterion for discarding pairs of arcs
  that cannot lie on a common simple `s`–`t` path.

-/

@[expose] public section

namespace Papers.arxiv_2111_13400

namespace FortificationGame

/-! ### Head/tail uniqueness on simple paths -/

section PathEndpoints

private theorem list_map_fst_arrows_eq_vertices_dropLast {V : Type*} {Q : V → V → Type*}
    {s t : V} (p : TauCeti.ArrowWalk Q s t) :
    p.arrows.map (fun a ↦ a.1) = p.vertices.dropLast := by
  induction p with
  | nil => simp
  | @cons u _ p e ih =>
    change Q u _ at e
    have hdrop : (TauCeti.ArrowWalk.vertices (Q := Q) p).dropLast ++ [u] =
        TauCeti.ArrowWalk.vertices (Q := Q) p :=
      @Quiver.Path.dropLast_append_end_eq V ⟨Q⟩ _ _ p
    have hvert : (TauCeti.ArrowWalk.cons (Q := Q) p e).vertices.dropLast =
        TauCeti.ArrowWalk.vertices (Q := Q) p := by
      rw [TauCeti.ArrowWalk.vertices_cons, List.concat_eq_append, List.dropLast_concat]
    rw [TauCeti.ArrowWalk.arrows_cons, List.map_append, List.map_singleton, ih, hdrop, hvert]

private theorem injOn_of_nodup_map {α β : Type*} {f : α → β} {l : List α}
    (hnd : (l.map f).Nodup) {a₁ a₂ : α} (ha₁ : a₁ ∈ l) (ha₂ : a₂ ∈ l) (hne : a₁ ≠ a₂) :
    f a₁ ≠ f a₂ := by
  induction l with
  | nil => simp at ha₁
  | cons x xs ih =>
    rw [List.map_cons, List.nodup_cons] at hnd
    rw [List.mem_cons] at ha₁ ha₂
    rcases ha₁ with rfl | ha₁ <;> rcases ha₂ with rfl | ha₂
    · exact absurd rfl hne
    · exact fun heq ↦ hnd.1 (heq ▸ List.mem_map_of_mem ha₂)
    · exact fun heq ↦ hnd.1 (heq.symm ▸ List.mem_map_of_mem ha₁)
    · exact ih hnd.2 ha₁ ha₂

/-- On any simple directed path `p`, distinct traversed arrows have distinct heads (`a₁.2.1 ≠
a₂.2.1`). -/
theorem arrowWalk_isPath_head_ne {V : Type*} {Q : V → V → Type*} {s t : V}
    {p : TauCeti.ArrowWalk Q s t} (hp : p.IsPath) {a₁ a₂ : Optimization.Bilevel.Arc Q}
    (ha₁ : a₁ ∈ p.arrows) (ha₂ : a₂ ∈ p.arrows) (hne : a₁ ≠ a₂) : a₁.2.1 ≠ a₂.2.1 := by
  have hnd_tail : p.vertices.tail.Nodup := ((TauCeti.ArrowWalk.isPath_def p).1 hp).tail
  have hnd : (p.arrows.map (fun a : Optimization.Bilevel.Arc Q ↦ a.2.1)).Nodup := by
    rw [TauCeti.ArrowWalk.map_target_arrows]; exact hnd_tail
  exact injOn_of_nodup_map hnd ha₁ ha₂ hne

/-- On any simple directed path `p`, distinct traversed arrows have distinct tails (`a₁.1 ≠
a₂.1`). -/
theorem arrowWalk_isPath_tail_ne {V : Type*} {Q : V → V → Type*} {s t : V}
    {p : TauCeti.ArrowWalk Q s t} (hp : p.IsPath) {a₁ a₂ : Optimization.Bilevel.Arc Q}
    (ha₁ : a₁ ∈ p.arrows) (ha₂ : a₂ ∈ p.arrows) (hne : a₁ ≠ a₂) : a₁.1 ≠ a₂.1 := by
  have hnd_drop : p.vertices.dropLast.Nodup :=
    ((TauCeti.ArrowWalk.isPath_def p).1 hp).sublist (List.dropLast_sublist _)
  have hnd : (p.arrows.map (fun a : Optimization.Bilevel.Arc Q ↦ a.1)).Nodup := by
    rw [list_map_fst_arrows_eq_vertices_dropLast]; exact hnd_drop
  exact injOn_of_nodup_map hnd ha₁ ha₂ hne

end PathEndpoints

private def castArrowWalk {V : Type*} {Q : V → V → Type*} {u v s t : V} (hu : u = s)
    (hv : v = t) (p : TauCeti.ArrowWalk Q u v) : TauCeti.ArrowWalk Q s t :=
  hu ▸ hv ▸ p

private theorem arrows_castArrowWalk {V : Type*} {Q : V → V → Type*} {u v s t : V}
    (hu : u = s) (hv : v = t) (p : TauCeti.ArrowWalk Q u v) :
    (castArrowWalk hu hv p).arrows = p.arrows := by subst hu hv; rfl

private theorem isPath_castArrowWalk {V : Type*} {Q : V → V → Type*} {u v s t : V}
    (hu : u = s) (hv : v = t) (p : TauCeti.ArrowWalk Q u v) :
    (castArrowWalk hu hv p).IsPath ↔ p.IsPath := by subst hu hv; rfl

private theorem sum_arc_mul_list_sum {V : Type*} {Q : V → V → Type*} [Fintype V]
    [∀ u v, Fintype (Q u v)] (ℓ : Optimization.Bilevel.Arc Q → ℝ)
    (L : List (TauCeti.WeightedWalk Q ℝ)) :
    (∑ a : Optimization.Bilevel.Arc Q, ℓ a * (L.map fun p ↦ p.assignment a.2.2).sum) =
      (L.map fun p ↦ ∑ a : Optimization.Bilevel.Arc Q, ℓ a * p.assignment a.2.2).sum := by
  induction L with
  | nil => simp
  | cons p L ih => simp only [List.map_cons, List.sum_cons, mul_add, Finset.sum_add_distrib, ih]

/-! ### Shortest Path Fortification Game carrier and continuous-flow model -/

/-- Shortest Path Fortification Game (SPFG) on a directed multigraph with vertex type `V` and
arrow family `Q : V → V → Type*`, storing distinct terminals `source ≠ sink`, nominal arc costs
`cost`, interdiction delays `delay`, fortification cardinality budget `fortBudget`, and interdiction
cardinality budget `interdictBudget`. -/
@[ext]
structure ShortestPathFortificationGame (V : Type*) (Q : V → V → Type*) where
  /-- Source vertex `s`. -/
  source : V
  /-- Sink vertex `t`. -/
  sink : V
  /-- The source and sink vertices are distinct. -/
  source_ne_sink : source ≠ sink
  /-- Nominal arc cost `c_{ij}` for each arc `a`. -/
  cost : Optimization.Bilevel.Arc Q → ℝ
  /-- Interdiction delay `d_{ij}` added when arc `a` is both interdicted and traversed. -/
  delay : Optimization.Bilevel.Arc Q → ℝ
  /-- Cardinality budget `B_F` for arc fortification. -/
  fortBudget : ℝ
  /-- Cardinality budget `B_I` for arc interdiction. -/
  interdictBudget : ℝ

namespace ShortestPathFortificationGame

section CarrierAndFlows

/-- Construct a `ShortestPathFortificationGame` directly from a `Digraph V` by lifting adjacency
into the arrow family `fun u v ↦ PLift (D.Adj u v)`. -/
def ofDigraph {V : Type*} (D : Digraph V) (source sink : V) (source_ne_sink : source ≠ sink)
    (cost delay : Optimization.Bilevel.Arc (fun u v ↦ PLift (D.Adj u v)) → ℝ)
    (fortBudget interdictBudget : ℝ) :
    ShortestPathFortificationGame V (fun u v ↦ PLift (D.Adj u v)) where
  source := source
  sink := sink
  source_ne_sink := source_ne_sink
  cost := cost
  delay := delay
  fortBudget := fortBudget
  interdictBudget := interdictBudget

lemma ofDigraph_def {V : Type*} (D : Digraph V) (s t : V) (h : s ≠ t)
    (c d : Optimization.Bilevel.Arc (fun u v ↦ PLift (D.Adj u v)) → ℝ) (bF bI : ℝ) :
    ofDigraph D s t h c d bF bI = ⟨s, t, h, c, d, bF, bI⟩ := rfl
@[simp, grind =] lemma ofDigraph_source {V : Type*} (D : Digraph V) (s t : V) (h : s ≠ t)
    (c d : Optimization.Bilevel.Arc (fun u v ↦ PLift (D.Adj u v)) → ℝ) (bF bI : ℝ) :
    (ofDigraph D s t h c d bF bI).source = s := rfl
@[simp, grind =] lemma ofDigraph_sink {V : Type*} (D : Digraph V) (s t : V) (h : s ≠ t)
    (c d : Optimization.Bilevel.Arc (fun u v ↦ PLift (D.Adj u v)) → ℝ) (bF bI : ℝ) :
    (ofDigraph D s t h c d bF bI).sink = t := rfl
@[simp, grind =] lemma ofDigraph_cost {V : Type*} (D : Digraph V) (s t : V) (h : s ≠ t)
    (c d : Optimization.Bilevel.Arc (fun u v ↦ PLift (D.Adj u v)) → ℝ) (bF bI : ℝ) :
    (ofDigraph D s t h c d bF bI).cost = c := rfl
@[simp, grind =] lemma ofDigraph_delay {V : Type*} (D : Digraph V) (s t : V) (h : s ≠ t)
    (c d : Optimization.Bilevel.Arc (fun u v ↦ PLift (D.Adj u v)) → ℝ) (bF bI : ℝ) :
    (ofDigraph D s t h c d bF bI).delay = d := rfl
@[simp, grind =] lemma ofDigraph_fortBudget {V : Type*} (D : Digraph V) (s t : V) (h : s ≠ t)
    (c d : Optimization.Bilevel.Arc (fun u v ↦ PLift (D.Adj u v)) → ℝ) (bF bI : ℝ) :
    (ofDigraph D s t h c d bF bI).fortBudget = bF := rfl
@[simp, grind =] lemma ofDigraph_interdictBudget {V : Type*} (D : Digraph V) (s t : V)
    (h : s ≠ t) (c d : Optimization.Bilevel.Arc (fun u v ↦ PLift (D.Adj u v)) → ℝ) (bF bI : ℝ) :
    (ofDigraph D s t h c d bF bI).interdictBudget = bI := rfl

section FiniteNetwork

variable {V : Type*} {Q : V → V → Type*} [Fintype V] [∀ u v, Fintype (Q u v)]

/-- Feasible fortification set `W = {w ∈ {0, 1}^A : ∑ a, w a ≤ B_F}` for SPFG. -/
def spfgFortSet (G : ShortestPathFortificationGame V Q) :
    Set (Optimization.Bilevel.Arc Q → ℝ) :=
  {w | Optimization.IsBinaryVec w ∧ (∑ a : Optimization.Bilevel.Arc Q, w a) ≤ G.fortBudget}

lemma spfgFortSet_def (G : ShortestPathFortificationGame V Q) : G.spfgFortSet =
    {w | Optimization.IsBinaryVec w ∧ (∑ a : Optimization.Bilevel.Arc Q, w a) ≤ G.fortBudget} := rfl
@[simp, grind =] lemma mem_spfgFortSet_iff (G : ShortestPathFortificationGame V Q)
    {w : Optimization.Bilevel.Arc Q → ℝ} : w ∈ G.spfgFortSet ↔
      Optimization.IsBinaryVec w ∧ (∑ a : Optimization.Bilevel.Arc Q, w a) ≤ G.fortBudget := Iff.rfl

/-- Feasible interdiction set `X = {x ∈ {0, 1}^A : ∑ a, x a ≤ B_I}` for SPFG. -/
def spfgInterdictSet (G : ShortestPathFortificationGame V Q) :
    Set (Optimization.Bilevel.Arc Q → ℝ) :=
  {x | Optimization.IsBinaryVec x ∧ (∑ a : Optimization.Bilevel.Arc Q, x a) ≤ G.interdictBudget}

lemma spfgInterdictSet_def (G : ShortestPathFortificationGame V Q) : G.spfgInterdictSet =
    {x | Optimization.IsBinaryVec x ∧
      (∑ a : Optimization.Bilevel.Arc Q, x a) ≤ G.interdictBudget} := rfl
@[simp, grind =] lemma mem_spfgInterdictSet_iff (G : ShortestPathFortificationGame V Q)
    {x : Optimization.Bilevel.Arc Q → ℝ} : x ∈ G.spfgInterdictSet ↔
      Optimization.IsBinaryVec x ∧ (∑ a : Optimization.Bilevel.Arc Q, x a) ≤ G.interdictBudget :=
  Iff.rfl

/-- Feasible interdiction set `X(w) = {x ∈ X : x ≤ 1 - w}` at fortification `w` for SPFG. -/
def spfgInterdictSetAt (G : ShortestPathFortificationGame V Q)
    (w : Optimization.Bilevel.Arc Q → ℝ) : Set (Optimization.Bilevel.Arc Q → ℝ) :=
  {x ∈ G.spfgInterdictSet | ∀ a, x a ≤ 1 - w a}

lemma spfgInterdictSetAt_def (G : ShortestPathFortificationGame V Q)
    (w : Optimization.Bilevel.Arc Q → ℝ) :
    G.spfgInterdictSetAt w = {x ∈ G.spfgInterdictSet | ∀ a, x a ≤ 1 - w a} := rfl
@[simp, grind =] lemma mem_spfgInterdictSetAt_iff (G : ShortestPathFortificationGame V Q)
    {w x : Optimization.Bilevel.Arc Q → ℝ} :
    x ∈ G.spfgInterdictSetAt w ↔ x ∈ G.spfgInterdictSet ∧ ∀ a, x a ≤ 1 - w a := Iff.rfl

/-- Continuous-flow recourse objective `∑ a, (c_a + d_a * x_a) * y_a` for SPFG. -/
noncomputable def spfgRecourseObj (G : ShortestPathFortificationGame V Q)
    (x y : Optimization.Bilevel.Arc Q → ℝ) : ℝ :=
  ∑ a : Optimization.Bilevel.Arc Q, (G.cost a + G.delay a * x a) * y a

lemma spfgRecourseObj_def (G : ShortestPathFortificationGame V Q)
    (x y : Optimization.Bilevel.Arc Q → ℝ) : G.spfgRecourseObj x y =
      ∑ a : Optimization.Bilevel.Arc Q, (G.cost a + G.delay a * x a) * y a := rfl
@[simp, grind =] lemma spfgRecourseObj_apply (G : ShortestPathFortificationGame V Q)
    (x y : Optimization.Bilevel.Arc Q → ℝ) : G.spfgRecourseObj x y =
      ∑ a : Optimization.Bilevel.Arc Q, (G.cost a + G.delay a * x a) * y a := rfl

end FiniteNetwork

section FlowModel

variable {V : Type*} {Q : V → V → Type*} [Fintype V] [DecidableEq V] [∀ u v, Fintype (Q u v)]

/-- Continuous unit `s`–`t` flow feasibility in SPFG: `y ≥ 0` and net outflow at vertex `i` equals
`1` at `G.source`, `-1` at `G.sink`, and `0` elsewhere. -/
def IsUnitSTFlow (G : ShortestPathFortificationGame V Q)
    (y : Optimization.Bilevel.Arc Q → ℝ) : Prop :=
  (∀ a, 0 ≤ y a) ∧ ∀ i : V,
    (∑ j, ∑ e : Q i j, y ⟨i, j, e⟩) - (∑ j, ∑ e : Q j i, y ⟨j, i, e⟩) =
      if i = G.source then 1 else if i = G.sink then -1 else 0

lemma isUnitSTFlow_def (G : ShortestPathFortificationGame V Q)
    (y : Optimization.Bilevel.Arc Q → ℝ) : G.IsUnitSTFlow y = ((∀ a, 0 ≤ y a) ∧ ∀ i : V,
      (∑ j, ∑ e : Q i j, y ⟨i, j, e⟩) - (∑ j, ∑ e : Q j i, y ⟨j, i, e⟩) =
        if i = G.source then 1 else if i = G.sink then -1 else 0) := rfl
@[simp, grind =] lemma isUnitSTFlow_iff (G : ShortestPathFortificationGame V Q)
    (y : Optimization.Bilevel.Arc Q → ℝ) : G.IsUnitSTFlow y ↔ ((∀ a, 0 ≤ y a) ∧ ∀ i : V,
      (∑ j, ∑ e : Q i j, y ⟨i, j, e⟩) - (∑ j, ∑ e : Q j i, y ⟨j, i, e⟩) =
        if i = G.source then 1 else if i = G.sink then -1 else 0) := Iff.rfl

/-- Bridge between SPFG unit `s`–`t` flow balance (net outflow) and `TauCeti.excessAt` (net
inflow). -/
theorem isUnitSTFlow_iff_excessAt (G : ShortestPathFortificationGame V Q)
    (y : Optimization.Bilevel.Arc Q → ℝ) :
    G.IsUnitSTFlow y ↔
      (∀ a, 0 ≤ y a) ∧ ∀ i : V,
        TauCeti.excessAt (Optimization.Bilevel.toAssignment y) i =
          (if i = G.sink then (1 : ℝ) else 0) - (if i = G.source then 1 else 0) := by
  rw [isUnitSTFlow_iff]
  refine and_congr_right fun _ ↦ forall_congr' fun i ↦ ?_
  have hexc : TauCeti.excessAt (Optimization.Bilevel.toAssignment y) i =
      -((∑ j, ∑ e : Q i j, y ⟨i, j, e⟩) - (∑ j, ∑ e : Q j i, y ⟨j, i, e⟩)) := by
    rw [TauCeti.excessAt_def]; simp only [Optimization.Bilevel.toAssignment_apply]; ring
  have hrhs : -((if i = G.source then (1 : ℝ) else if i = G.sink then -1 else 0)) =
      (if i = G.sink then (1 : ℝ) else 0) - (if i = G.source then 1 else 0) := by
    by_cases his : i = G.source
    · subst his; simp [G.source_ne_sink]
    · by_cases hit : i = G.sink
      · subst hit; simp [G.source_ne_sink.symm]
      · simp [his, hit]
  constructor
  · intro h; rw [hexc, h, hrhs]
  · intro h; have hneg := congrArg Neg.neg h; rw [hexc, neg_neg, ← hrhs, neg_neg] at hneg
    exact hneg

/-- Continuous-flow recourse value `inf {spfgRecourseObj G x y | G.IsUnitSTFlow y}`. -/
noncomputable def spfgFlowRecourseVal (G : ShortestPathFortificationGame V Q)
    (x : Optimization.Bilevel.Arc Q → ℝ) : ℝ :=
  sInf (G.spfgRecourseObj x '' {y | G.IsUnitSTFlow y})

lemma spfgFlowRecourseVal_def (G : ShortestPathFortificationGame V Q)
    (x : Optimization.Bilevel.Arc Q → ℝ) :
    G.spfgFlowRecourseVal x = sInf (G.spfgRecourseObj x '' {y | G.IsUnitSTFlow y}) := rfl
@[simp, grind =] lemma spfgFlowRecourseVal_apply (G : ShortestPathFortificationGame V Q)
    (x : Optimization.Bilevel.Arc Q → ℝ) :
    G.spfgFlowRecourseVal x = sInf (G.spfgRecourseObj x '' {y | G.IsUnitSTFlow y}) := rfl

/-- Continuous-flow fortification value `sup {spfgFlowRecourseVal G x | x ∈ spfgInterdictSetAt G
w}`. -/
noncomputable def spfgFlowFortVal (G : ShortestPathFortificationGame V Q)
    (w : Optimization.Bilevel.Arc Q → ℝ) : ℝ :=
  sSup (G.spfgFlowRecourseVal '' G.spfgInterdictSetAt w)

lemma spfgFlowFortVal_def (G : ShortestPathFortificationGame V Q)
    (w : Optimization.Bilevel.Arc Q → ℝ) :
    G.spfgFlowFortVal w = sSup (G.spfgFlowRecourseVal '' G.spfgInterdictSetAt w) := rfl
@[simp, grind =] lemma spfgFlowFortVal_apply (G : ShortestPathFortificationGame V Q)
    (w : Optimization.Bilevel.Arc Q → ℝ) :
    G.spfgFlowFortVal w = sSup (G.spfgFlowRecourseVal '' G.spfgInterdictSetAt w) := rfl

/-- Continuous-flow optimal three-level value `inf {spfgFlowFortVal G w | w ∈ spfgFortSet G}`. -/
noncomputable def spfgFlowOptVal (G : ShortestPathFortificationGame V Q) : ℝ :=
  sInf (G.spfgFlowFortVal '' G.spfgFortSet)

lemma spfgFlowOptVal_def (G : ShortestPathFortificationGame V Q) :
    G.spfgFlowOptVal = sInf (G.spfgFlowFortVal '' G.spfgFortSet) := rfl
@[simp, grind =] lemma spfgFlowOptVal_apply (G : ShortestPathFortificationGame V Q) :
    G.spfgFlowOptVal = sInf (G.spfgFlowFortVal '' G.spfgFortSet) := rfl

end FlowModel

end CarrierAndFlows

/-! ### Binary path `FortificationGame` bridge and flow-to-path exactness -/

section PathGameBridge

variable {V : Type*} {Q : V → V → Type*} [DecidableEq V] [∀ u v, DecidableEq (Q u v)]

/-- Binary simple-path `FortificationGame` associated with an SPFG `G`: unit fortification and
interdiction costs, `deprecCost := G.delay`, `recourseCost := G.cost`, and `recourseSet` consisting
of arc indicators of simple directed `s`–`t` paths. -/
def toFortificationGame (G : ShortestPathFortificationGame V Q) :
    FortificationGame (Optimization.Bilevel.Arc Q) where
  fortCost := fun _ ↦ 1
  interdictCost := fun _ ↦ 1
  deprecCost := G.delay
  recourseCost := G.cost
  fortBudget := G.fortBudget
  interdictBudget := G.interdictBudget
  recourseSet := {y | ∃ p : TauCeti.ArrowWalk Q G.source G.sink,
    p.IsPath ∧ y = Optimization.Bilevel.walkIndicator p}

lemma toFortificationGame_def (G : ShortestPathFortificationGame V Q) :
    G.toFortificationGame =
      { fortCost := fun _ ↦ 1, interdictCost := fun _ ↦ 1, deprecCost := G.delay,
        recourseCost := G.cost, fortBudget := G.fortBudget, interdictBudget := G.interdictBudget,
        recourseSet := {y | ∃ p : TauCeti.ArrowWalk Q G.source G.sink,
          p.IsPath ∧ y = Optimization.Bilevel.walkIndicator p} } := rfl
@[simp, grind =] lemma toFortificationGame_fortCost (G : ShortestPathFortificationGame V Q) :
    G.toFortificationGame.fortCost = fun _ ↦ 1 := rfl
@[simp, grind =] lemma toFortificationGame_interdictCost (G : ShortestPathFortificationGame V Q) :
    G.toFortificationGame.interdictCost = fun _ ↦ 1 := rfl
@[simp, grind =] lemma toFortificationGame_deprecCost (G : ShortestPathFortificationGame V Q) :
    G.toFortificationGame.deprecCost = G.delay := rfl
@[simp, grind =] lemma toFortificationGame_recourseCost (G : ShortestPathFortificationGame V Q) :
    G.toFortificationGame.recourseCost = G.cost := rfl
@[simp, grind =] lemma toFortificationGame_fortBudget (G : ShortestPathFortificationGame V Q) :
    G.toFortificationGame.fortBudget = G.fortBudget := rfl
@[simp, grind =] lemma toFortificationGame_interdictBudget
    (G : ShortestPathFortificationGame V Q) :
    G.toFortificationGame.interdictBudget = G.interdictBudget := rfl
@[simp, grind =] lemma toFortificationGame_recourseSet (G : ShortestPathFortificationGame V Q) :
    G.toFortificationGame.recourseSet = {y | ∃ p : TauCeti.ArrowWalk Q G.source G.sink,
      p.IsPath ∧ y = Optimization.Bilevel.walkIndicator p} := rfl
@[simp, grind =] lemma mem_toFortificationGame_recourseSet_iff
    (G : ShortestPathFortificationGame V Q) {y : Optimization.Bilevel.Arc Q → ℝ} :
    y ∈ G.toFortificationGame.recourseSet ↔
      ∃ p : TauCeti.ArrowWalk Q G.source G.sink,
        p.IsPath ∧ y = Optimization.Bilevel.walkIndicator p := Iff.rfl

/-- Every vector in `G.toFortificationGame.recourseSet` is a binary `0`–`1` vector. -/
theorem isBinaryVec_of_mem_toFortificationGame_recourseSet
    (G : ShortestPathFortificationGame V Q) {y : Optimization.Bilevel.Arc Q → ℝ}
    (hy : y ∈ G.toFortificationGame.recourseSet) : Optimization.IsBinaryVec y := by
  obtain ⟨p, _, rfl⟩ := (G.mem_toFortificationGame_recourseSet_iff).mp hy
  intro a
  rw [Optimization.Bilevel.walkIndicator_apply]
  split_ifs
  · exact Optimization.isBinary_one
  · exact Optimization.isBinary_zero

/-- Existence of any directed `s`–`t` walk implies nonemptiness of the simple-path recourse set
`G.toFortificationGame.recourseSet`. -/
theorem pathRecourseSet_nonempty_of_nonempty_arrowWalk (G : ShortestPathFortificationGame V Q)
    (hne : Nonempty (TauCeti.ArrowWalk Q G.source G.sink)) :
    G.toFortificationGame.recourseSet.Nonempty := by
  obtain ⟨p⟩ := hne
  obtain ⟨p', hp', _⟩ := TauCeti.ArrowWalk.exists_isPath_arrows_subset p
  exact ⟨Optimization.Bilevel.walkIndicator p',
    (G.mem_toFortificationGame_recourseSet_iff).mpr ⟨p', hp', rfl⟩⟩

section FiniteExactness

variable [Fintype V] [∀ u v, Fintype (Q u v)]

/-- The SPFG fortification feasible set coincides with `G.toFortificationGame.fortSet`. -/
theorem spfgFortSet_eq_fortSet (G : ShortestPathFortificationGame V Q) :
    G.spfgFortSet = G.toFortificationGame.fortSet := by
  ext w; simp [mem_spfgFortSet_iff, FortificationGame.mem_fortSet_iff, dotProduct]

/-- The SPFG interdiction feasible set coincides with `G.toFortificationGame.interdictSet`. -/
theorem spfgInterdictSet_eq_interdictSet (G : ShortestPathFortificationGame V Q) :
    G.spfgInterdictSet = G.toFortificationGame.interdictSet := by
  ext x; simp [mem_spfgInterdictSet_iff, FortificationGame.mem_interdictSet_iff, dotProduct]

/-- The SPFG residual interdiction feasible set at `w` coincides with
`G.toFortificationGame.interdictSetAt w`. -/
theorem spfgInterdictSetAt_eq_interdictSetAt (G : ShortestPathFortificationGame V Q)
    (w : Optimization.Bilevel.Arc Q → ℝ) :
    G.spfgInterdictSetAt w = G.toFortificationGame.interdictSetAt w := by
  ext x
  simp [mem_spfgInterdictSetAt_iff, FortificationGame.mem_interdictSetAt_iff,
    G.spfgInterdictSet_eq_interdictSet]

/-- The SPFG recourse objective coincides with `G.toFortificationGame.recourseObj`. -/
theorem spfgRecourseObj_eq_recourseObj (G : ShortestPathFortificationGame V Q)
    (x y : Optimization.Bilevel.Arc Q → ℝ) :
    G.spfgRecourseObj x y = G.toFortificationGame.recourseObj x y := by
  rw [spfgRecourseObj_apply, recourseObj_apply, toFortificationGame_recourseCost,
    toFortificationGame_deprecCost]
  simp only [dotProduct, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  ring

/-- The indicator vector of any simple `s`–`t` path satisfies `G.IsUnitSTFlow`. -/
theorem walkIndicator_isUnitSTFlow_of_isPath (G : ShortestPathFortificationGame V Q)
    {p : TauCeti.ArrowWalk Q G.source G.sink} (hp : p.IsPath) :
    G.IsUnitSTFlow (Optimization.Bilevel.walkIndicator p) := by
  rw [G.isUnitSTFlow_iff_excessAt]
  refine ⟨Optimization.Bilevel.walkIndicator_nonneg p, fun i ↦ ?_⟩
  rw [Optimization.Bilevel.toAssignment_walkIndicator_eq_walkAssignment hp,
    TauCeti.excessAt_walkAssignment]

/-- Flow-to-path lower bound on general directed networks (possibly with cycles): under nonnegative
costs `0 ≤ G.cost`, nonnegative delays `0 ≤ G.delay`, and nonnegative interdiction `0 ≤ x`, every
continuous unit `s`–`t` flow `y` has SPFG objective at least `G.toFortificationGame.interdictVal
x`. -/
theorem interdictVal_le_spfgRecourseObj_of_isUnitSTFlow
    (G : ShortestPathFortificationGame V Q) (hc : ∀ a, 0 ≤ G.cost a)
    (hd : ∀ a, 0 ≤ G.delay a) {x y : Optimization.Bilevel.Arc Q → ℝ}
    (hx : ∀ a, 0 ≤ x a) (hy : G.IsUnitSTFlow y) :
    G.toFortificationGame.interdictVal x ≤ G.spfgRecourseObj x y := by
  obtain ⟨hy0, hexc⟩ := (G.isUnitSTFlow_iff_excessAt y).mp hy
  obtain ⟨D⟩ := TauCeti.nonempty_pathCycleDecomposition (f := Optimization.Bilevel.toAssignment y)
    (fun u v e ↦ hy0 ⟨u, v, e⟩)
  have hsrc : ∀ p ∈ D.paths, p.source = G.source := fun p hp ↦ by
    by_contra hne
    have hneg := D.excessAt_source_neg p hp
    rw [hexc p.source] at hneg
    simp only [hne, ↓reduceIte, sub_zero] at hneg
    split_ifs at hneg <;> linarith
  have htgt : ∀ p ∈ D.paths, p.target = G.sink := fun p hp ↦ by
    by_contra hne
    have hpos := D.excessAt_target_pos p hp
    rw [hexc p.target] at hpos
    simp only [hne, ↓reduceIte, zero_sub] at hpos
    split_ifs at hpos <;> linarith
  have hweight_sum : (D.paths.map TauCeti.WeightedWalk.weight).sum = 1 := by
    have hsink := D.excessAt_eq_sum_sub_sum G.sink
    rw [hexc G.sink] at hsink
    simp only [↓reduceIte, G.source_ne_sink.symm, sub_zero] at hsink
    have hf_tgt : (D.paths.filter fun p ↦ p.target = G.sink) = D.paths :=
      List.filter_eq_self.2 fun p hp ↦ decide_eq_true (htgt p hp)
    have hf_src : (D.paths.filter fun p ↦ p.source = G.sink) = [] :=
      List.filter_eq_nil_iff.2 fun p hp ↦ by simp [hsrc p hp, G.source_ne_sink]
    rw [hf_tgt, hf_src, List.map_nil, List.sum_nil, sub_zero] at hsink
    exact hsink.symm
  let ℓ : Optimization.Bilevel.Arc Q → ℝ := fun a ↦ G.cost a + G.delay a * x a
  have hℓ0 : ∀ a, 0 ≤ ℓ a := fun a ↦ add_nonneg (hc a) (mul_nonneg (hd a) (hx a))
  have hpath_le_y : ∀ a : Optimization.Bilevel.Arc Q, D.pathAssignment a.2.2 ≤ y a := fun a ↦ by
    simpa [Optimization.Bilevel.toAssignment_apply] using D.pathAssignment_le a.1 a.2.1 a.2.2
  have hsum_le :
      (∑ a : Optimization.Bilevel.Arc Q, ℓ a * D.pathAssignment a.2.2) ≤
        G.spfgRecourseObj x y := by
    rw [spfgRecourseObj_apply]
    exact Finset.sum_le_sum fun a _ ↦ mul_le_mul_of_nonneg_left (hpath_le_y a) (hℓ0 a)
  have hpath_expand :
      (∑ a : Optimization.Bilevel.Arc Q, ℓ a * D.pathAssignment a.2.2) =
        (D.paths.map fun p ↦ ∑ a : Optimization.Bilevel.Arc Q, ℓ a * p.assignment a.2.2).sum := by
    rw [← sum_arc_mul_list_sum]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [D.pathAssignment_def]
    simp only [Pi.list_sum_apply, List.map_map, Function.comp_def]
  have hterm_ge : ∀ p ∈ D.paths,
      p.weight * G.toFortificationGame.interdictVal x ≤
        ∑ a : Optimization.Bilevel.Arc Q, ℓ a * p.assignment a.2.2 := by
    intro p hp
    let q : TauCeti.ArrowWalk Q G.source G.sink :=
      castArrowWalk (hsrc p hp) (htgt p hp) p.walk
    have hq_path : q.IsPath := (isPath_castArrowWalk _ _ p.walk).2 (D.isPath_walk p hp)
    have hmem : Optimization.Bilevel.walkIndicator q ∈ G.toFortificationGame.recourseSet :=
      (G.mem_toFortificationGame_recourseSet_iff).mpr ⟨q, hq_path, rfl⟩
    have hassign : ∀ a : Optimization.Bilevel.Arc Q,
        p.assignment a.2.2 = p.weight * Optimization.Bilevel.walkIndicator q a := fun a ↦ by
      rw [Optimization.Bilevel.walkIndicator_apply, arrows_castArrowWalk]
      by_cases ha : a ∈ p.walk.arrows
      · simpa [ha] using D.assignment_apply_of_mem_arrows hp (x := a.1) (y := a.2.1) (e := a.2.2) ha
      · have hzero : p.assignment a.2.2 = 0 := by
          rw [TauCeti.WeightedWalk.assignment_def]
          exact TauCeti.walkAssignment_eq_zero_of_notMem p.walk p.weight ha
        simp [ha, hzero]
    have hsum_eq :
        (∑ a : Optimization.Bilevel.Arc Q, ℓ a * p.assignment a.2.2) =
          p.weight * G.toFortificationGame.recourseObj x
            (Optimization.Bilevel.walkIndicator q) := by
      rw [← G.spfgRecourseObj_eq_recourseObj, spfgRecourseObj_apply, Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [hassign a]; ring
    rw [hsum_eq]
    have hval := G.toFortificationGame.interdictVal_le_recourseObj
      (fun _ hy ↦ G.isBinaryVec_of_mem_toFortificationGame_recourseSet hy) x hmem
    exact mul_le_mul_of_nonneg_left hval (D.weight_pos_of_mem_paths p hp).le
  have hlist_ge :
      (D.paths.map fun p ↦ p.weight * G.toFortificationGame.interdictVal x).sum ≤
        (D.paths.map fun p ↦ ∑ a : Optimization.Bilevel.Arc Q, ℓ a * p.assignment a.2.2).sum :=
    List.sum_le_sum hterm_ge
  have htot :
      (D.paths.map fun p ↦ p.weight * G.toFortificationGame.interdictVal x).sum =
        G.toFortificationGame.interdictVal x := by
    rw [List.sum_map_mul_right, hweight_sum, one_mul]
  linarith

/-- Flow-to-path exactness at the recourse level: under nonnegative costs, nonnegative delays,
`s`–`t` reachability, and nonnegative interdiction `0 ≤ x`, the continuous-flow shortest path
value equals the simple-path interdiction value `G.toFortificationGame.interdictVal x`. -/
theorem spfgFlowRecourseVal_eq_interdictVal
    (G : ShortestPathFortificationGame V Q) (hc : ∀ a, 0 ≤ G.cost a)
    (hd : ∀ a, 0 ≤ G.delay a) (hne : Nonempty (TauCeti.ArrowWalk Q G.source G.sink))
    {x : Optimization.Bilevel.Arc Q → ℝ} (hx : ∀ a, 0 ≤ x a) :
    G.spfgFlowRecourseVal x = G.toFortificationGame.interdictVal x := by
  have hYne : G.toFortificationGame.recourseSet.Nonempty :=
    G.pathRecourseSet_nonempty_of_nonempty_arrowWalk hne
  obtain ⟨y₀, hy₀⟩ := G.pathRecourseSet_nonempty_of_nonempty_arrowWalk hne
  obtain ⟨p₀, hp₀, rfl⟩ := (G.mem_toFortificationGame_recourseSet_iff).mp hy₀
  have hFne : (G.spfgRecourseObj x '' {y | G.IsUnitSTFlow y}).Nonempty :=
    ⟨G.spfgRecourseObj x (Optimization.Bilevel.walkIndicator p₀),
      Optimization.Bilevel.walkIndicator p₀,
      G.walkIndicator_isUnitSTFlow_of_isPath hp₀, rfl⟩
  have hFbdd : BddBelow (G.spfgRecourseObj x '' {y | G.IsUnitSTFlow y}) :=
    ⟨G.toFortificationGame.interdictVal x, by
      rintro _ ⟨y, hy, rfl⟩
      exact G.interdictVal_le_spfgRecourseObj_of_isUnitSTFlow hc hd hx hy⟩
  refine le_antisymm ?_ ?_
  · refine G.toFortificationGame.le_interdictVal hYne x fun y hy ↦ ?_
    obtain ⟨p, hp, rfl⟩ := (G.mem_toFortificationGame_recourseSet_iff).mp hy
    rw [← G.spfgRecourseObj_eq_recourseObj, spfgFlowRecourseVal_apply]
    exact csInf_le hFbdd
      ⟨Optimization.Bilevel.walkIndicator p, G.walkIndicator_isUnitSTFlow_of_isPath hp, rfl⟩
  · rw [spfgFlowRecourseVal_apply]
    refine le_csInf hFne ?_
    rintro _ ⟨y, hy, rfl⟩
    exact G.interdictVal_le_spfgRecourseObj_of_isUnitSTFlow hc hd hx hy

/-- Flow-to-path exactness at the fortification level: for any `w`, `G.spfgFlowFortVal w` equals
`G.toFortificationGame.fortVal w`. -/
theorem spfgFlowFortVal_eq_fortVal
    (G : ShortestPathFortificationGame V Q) (hc : ∀ a, 0 ≤ G.cost a)
    (hd : ∀ a, 0 ≤ G.delay a) (hne : Nonempty (TauCeti.ArrowWalk Q G.source G.sink))
    (w : Optimization.Bilevel.Arc Q → ℝ) :
    G.spfgFlowFortVal w = G.toFortificationGame.fortVal w := by
  rw [spfgFlowFortVal_apply, fortVal_apply, G.spfgInterdictSetAt_eq_interdictSetAt w]
  refine congrArg sSup (Set.image_congr fun x hx ↦ ?_)
  have hxBin := ((G.toFortificationGame.mem_interdictSet_iff).mp
    ((G.toFortificationGame.mem_interdictSetAt_iff).mp hx).1).1
  exact G.spfgFlowRecourseVal_eq_interdictVal hc hd hne fun a ↦ (hxBin a).nonneg

/-- Flow-to-path exactness for the three-level SPFG optimal value: `G.spfgFlowOptVal` equals
`G.toFortificationGame.optVal`. -/
theorem spfgFlowOptVal_eq_optVal
    (G : ShortestPathFortificationGame V Q) (hc : ∀ a, 0 ≤ G.cost a)
    (hd : ∀ a, 0 ≤ G.delay a) (hne : Nonempty (TauCeti.ArrowWalk Q G.source G.sink)) :
    G.spfgFlowOptVal = G.toFortificationGame.optVal := by
  rw [spfgFlowOptVal_apply, optVal_apply, G.spfgFortSet_eq_fortSet]
  exact congrArg sInf (Set.image_congr fun w _ ↦ G.spfgFlowFortVal_eq_fortVal hc hd hne w)

/-- Exactness of the single-level fortification-cut reformulation for continuous-flow SPFG when
`0 ≤ G.interdictBudget`, `0 ≤ G.cost`, `0 ≤ G.delay`, and `G.sink` is reachable from `G.source`. -/
theorem spfgFlowOptVal_eq_fortCutReformOptVal
    (G : ShortestPathFortificationGame V Q) (hBi : 0 ≤ G.interdictBudget)
    (hc : ∀ a, 0 ≤ G.cost a) (hd : ∀ a, 0 ≤ G.delay a)
    (hne : Nonempty (TauCeti.ArrowWalk Q G.source G.sink)) :
    G.spfgFlowOptVal = G.toFortificationGame.fortCutReformOptVal := by
  rw [G.spfgFlowOptVal_eq_optVal hc hd hne]
  exact G.toFortificationGame.optVal_eq_fortCutReformOptVal hBi
    (fun _ ↦ zero_le_one) hd
    (fun _ hy ↦ G.isBinaryVec_of_mem_toFortificationGame_recourseSet hy)
    (G.pathRecourseSet_nonempty_of_nonempty_arrowWalk hne)

/-- Separation equivalence for SPFG: when `0 ≤ G.interdictBudget`, `0 ≤ G.cost`, `0 ≤ G.delay`,
`s`–`t` reachability holds, and `wStar ≤ 1`, `G.spfgFlowFortVal wStar` equals the optimal value of
`(SEP)` on `G.toFortificationGame`. -/
theorem spfgFlowFortVal_eq_sepOptVal
    (G : ShortestPathFortificationGame V Q) (hBi : 0 ≤ G.interdictBudget)
    (hc : ∀ a, 0 ≤ G.cost a) (hd : ∀ a, 0 ≤ G.delay a)
    (hne : Nonempty (TauCeti.ArrowWalk Q G.source G.sink))
    {wStar : Optimization.Bilevel.Arc Q → ℝ} (hw : ∀ a, wStar a ≤ 1) :
    G.spfgFlowFortVal wStar = G.toFortificationGame.sepOptVal wStar := by
  rw [G.spfgFlowFortVal_eq_fortVal hc hd hne wStar]
  exact (G.toFortificationGame.sepOptVal_eq_fortVal_of_le_one hBi
    (fun _ hy ↦ G.isBinaryVec_of_mem_toFortificationGame_recourseSet hy)
    (G.pathRecourseSet_nonempty_of_nonempty_arrowWalk hne) hw).symm

end FiniteExactness

end PathGameBridge

/-! ### Path-substituted fortification cut -/

section PathSubstitutedCut

variable {V : Type*} {Q : V → V → Type*}

/-- Path-substituted fortification cut right-hand side `∑ a, (c_a * yHat_a + d_a * (yHat_a - w_a) *
xHat_a)` obtained by substituting an optimal path `yHat` for `Φ_I(xHat)`. -/
noncomputable def spfgPathCutRHS [Fintype V] [∀ u v, Fintype (Q u v)]
    (G : ShortestPathFortificationGame V Q)
    (xHat yHat w : Optimization.Bilevel.Arc Q → ℝ) : ℝ :=
  ∑ a : Optimization.Bilevel.Arc Q, (G.cost a * yHat a + G.delay a * (yHat a - w a) * xHat a)

lemma spfgPathCutRHS_def [Fintype V] [∀ u v, Fintype (Q u v)]
    (G : ShortestPathFortificationGame V Q)
    (xHat yHat w : Optimization.Bilevel.Arc Q → ℝ) :
    G.spfgPathCutRHS xHat yHat w =
      ∑ a : Optimization.Bilevel.Arc Q,
        (G.cost a * yHat a + G.delay a * (yHat a - w a) * xHat a) := rfl

@[simp, grind =]
lemma spfgPathCutRHS_apply [Fintype V] [∀ u v, Fintype (Q u v)]
    (G : ShortestPathFortificationGame V Q)
    (xHat yHat w : Optimization.Bilevel.Arc Q → ℝ) :
    G.spfgPathCutRHS xHat yHat w =
      ∑ a : Optimization.Bilevel.Arc Q,
        (G.cost a * yHat a + G.delay a * (yHat a - w a) * xHat a) := rfl

/-- When `yHat` achieves `G.toFortificationGame.recourseObj xHat yHat =
G.toFortificationGame.interdictVal xHat`, the path-substituted cut right-hand side
`G.spfgPathCutRHS xHat yHat w` equals `G.toFortificationGame.fortCutRHS xHat w`. -/
theorem spfgPathCutRHS_eq_fortCutRHS [Fintype V] [DecidableEq V] [∀ u v, Fintype (Q u v)]
    [∀ u v, DecidableEq (Q u v)] (G : ShortestPathFortificationGame V Q)
    {xHat yHat : Optimization.Bilevel.Arc Q → ℝ} (w : Optimization.Bilevel.Arc Q → ℝ)
    (hopt : G.toFortificationGame.recourseObj xHat yHat = G.toFortificationGame.interdictVal xHat) :
    G.spfgPathCutRHS xHat yHat w = G.toFortificationGame.fortCutRHS xHat w := by
  rw [spfgPathCutRHS_apply, fortCutRHS_apply, ← hopt, recourseObj_apply,
    toFortificationGame_recourseCost, toFortificationGame_deprecCost]
  simp only [dotProduct, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  ring

/-- Version of `spfgPathCutRHS_eq_fortCutRHS` when `yHat ∈ G.toFortificationGame.recourseSet`
minimizes `G.toFortificationGame.recourseObj xHat` over `G.toFortificationGame.recourseSet`. -/
theorem spfgPathCutRHS_eq_fortCutRHS_of_isMinOn [Fintype V] [DecidableEq V]
    [∀ u v, Fintype (Q u v)] [∀ u v, DecidableEq (Q u v)]
    (G : ShortestPathFortificationGame V Q) {xHat yHat : Optimization.Bilevel.Arc Q → ℝ}
    (w : Optimization.Bilevel.Arc Q → ℝ) (hy : yHat ∈ G.toFortificationGame.recourseSet)
    (hmin : IsMinOn (G.toFortificationGame.recourseObj xHat)
      G.toFortificationGame.recourseSet yHat) :
    G.spfgPathCutRHS xHat yHat w = G.toFortificationGame.fortCutRHS xHat w := by
  have hYbin : ∀ y ∈ G.toFortificationGame.recourseSet, Optimization.IsBinaryVec y :=
    fun _ h ↦ G.isBinaryVec_of_mem_toFortificationGame_recourseSet h
  have hopt :
      G.toFortificationGame.recourseObj xHat yHat = G.toFortificationGame.interdictVal xHat :=
    le_antisymm
      (G.toFortificationGame.le_interdictVal ⟨yHat, hy⟩ xHat fun _ hy' ↦ hmin hy')
      (G.toFortificationGame.interdictVal_le_recourseObj hYbin xHat hy)
  exact G.spfgPathCutRHS_eq_fortCutRHS w hopt

/-- When an arc `a` is interdicted (`xHat a = 1`) and not used by the optimal path (`yHat a = 0`),
its summand in `spfgPathCutRHS` reduces to `-(G.delay a * w a)`. -/
theorem spfgPathCutRHS_summand_eq_neg (G : ShortestPathFortificationGame V Q)
    {xHat yHat w : Optimization.Bilevel.Arc Q → ℝ} {a : Optimization.Bilevel.Arc Q}
    (hx : xHat a = 1) (hy : yHat a = 0) :
    G.cost a * yHat a + G.delay a * (yHat a - w a) * xHat a = -(G.delay a * w a) := by
  rw [hx, hy]; ring

end PathSubstitutedCut

/-! ### Section 5.2.1 head/tail path-elimination validity -/

section HeadTailElimination

variable {V : Type*} {Q : V → V → Type*} [DecidableEq V] [∀ u v, DecidableEq (Q u v)]

/-- If a finite arc set `P` contains two distinct arcs `a₁ ≠ a₂` sharing the same tail (`a₁.1 =
a₂.1`) or the same head (`a₁.2.1 = a₂.2.1`), then no simple `s`–`t` path indicator `y ∈
G.toFortificationGame.recourseSet` sets `y a = 1` for all `a ∈ P`. -/
theorem not_exists_mem_pathRecourseSet_of_same_tail_or_head
    (G : ShortestPathFortificationGame V Q) {P : Finset (Optimization.Bilevel.Arc Q)}
    {a₁ a₂ : Optimization.Bilevel.Arc Q} (ha₁ : a₁ ∈ P) (ha₂ : a₂ ∈ P) (hne : a₁ ≠ a₂)
    (hsame : a₁.1 = a₂.1 ∨ a₁.2.1 = a₂.2.1) :
    ¬ ∃ y ∈ G.toFortificationGame.recourseSet, ∀ a ∈ P, y a = 1 := by
  rintro ⟨y, hy, hyP⟩
  obtain ⟨p, hp, rfl⟩ := (G.mem_toFortificationGame_recourseSet_iff).mp hy
  have hp₁ : a₁ ∈ p.arrows := by
    by_contra hnot
    have hval := hyP a₁ ha₁
    rw [Optimization.Bilevel.walkIndicator_apply] at hval
    simp [hnot] at hval
  have hp₂ : a₂ ∈ p.arrows := by
    by_contra hnot
    have hval := hyP a₂ ha₂
    rw [Optimization.Bilevel.walkIndicator_apply] at hval
    simp [hnot] at hval
  rcases hsame with htail | hhead
  · exact arrowWalk_isPath_tail_ne hp hp₁ hp₂ hne htail
  · exact arrowWalk_isPath_head_ne hp hp₁ hp₂ hne hhead

/-- Soundness of head/tail pair elimination in enumerative fortification-cut strengthening: when
`0 ≤ dTilde`, verifying the enumerative coefficient condition solely on fortifiable subsets `P ⊆
support xHat` having no pair of distinct arcs with the same tail or same head suffices to establish
`G.toFortificationGame.IsEnumCoeffCond xHat dTilde`. -/
theorem isEnumCoeffCond_of_no_same_tail_or_head [Fintype V] [∀ u v, Fintype (Q u v)]
    (G : ShortestPathFortificationGame V Q)
    (hne : Nonempty (TauCeti.ArrowWalk Q G.source G.sink))
    {xHat dTilde : Optimization.Bilevel.Arc Q → ℝ} (hd0 : ∀ a, 0 ≤ dTilde a)
    (hcond : ∀ P ⊆ support xHat,
      (∃ w ∈ G.toFortificationGame.fortSet, ∀ a ∈ P, w a = 1) →
      (∀ a₁ ∈ P, ∀ a₂ ∈ P, a₁ ≠ a₂ → a₁.1 ≠ a₂.1 ∧ a₁.2.1 ≠ a₂.2.1) →
      G.toFortificationGame.interdictVal xHat -
        G.toFortificationGame.interdictVal (fortDrop xHat P) ≤ ∑ a ∈ P, dTilde a) :
    G.toFortificationGame.IsEnumCoeffCond xHat dTilde := by
  classical
  rw [isEnumCoeffCond_iff]
  intro P hP ⟨w, hw, hwP⟩
  have hYbin : ∀ y ∈ G.toFortificationGame.recourseSet, Optimization.IsBinaryVec y :=
    fun _ hy ↦ G.isBinaryVec_of_mem_toFortificationGame_recourseSet hy
  have hYne : G.toFortificationGame.recourseSet.Nonempty :=
    G.pathRecourseSet_nonempty_of_nonempty_arrowWalk hne
  obtain ⟨yStar, hyStar, hmin⟩ :=
    G.toFortificationGame.exists_isMinOn_recourseObj hYbin hYne (fortDrop xHat P)
  let Qsub : Finset (Optimization.Bilevel.Arc Q) := P.filter fun a ↦ yStar a = 1
  have hQsubP : Qsub ⊆ P := Finset.filter_subset _ P
  have hQ_disj : ∀ a₁ ∈ Qsub, ∀ a₂ ∈ Qsub, a₁ ≠ a₂ → a₁.1 ≠ a₂.1 ∧ a₁.2.1 ≠ a₂.2.1 := by
    intro a₁ ha₁ a₂ ha₂ hne12
    by_contra hbad
    rw [not_and_or, not_ne_iff, not_ne_iff] at hbad
    exact G.not_exists_mem_pathRecourseSet_of_same_tail_or_head ha₁ ha₂ hne12 hbad
      ⟨yStar, hyStar, fun a ha ↦ (Finset.mem_filter.mp ha).2⟩
  have hcondQ := hcond Qsub (hQsubP.trans hP) ⟨w, hw, fun a ha ↦ hwP a (hQsubP ha)⟩ hQ_disj
  have hobj_eq :
      G.toFortificationGame.recourseObj (fortDrop xHat Qsub) yStar =
        G.toFortificationGame.recourseObj (fortDrop xHat P) yStar := by
    simp only [recourseObj_apply]
    refine congrArg (G.toFortificationGame.recourseCost ⬝ᵥ yStar + ·)
      (Finset.sum_congr rfl fun a _ ↦ ?_)
    by_cases hy1 : yStar a = 1
    · have hmem : a ∈ Qsub ↔ a ∈ P := by simp [Qsub, hy1]
      by_cases haP : a ∈ P
      · rw [fortDrop_of_mem (hmem.mpr haP), fortDrop_of_mem haP]
      · rw [fortDrop_of_notMem (fun h ↦ haP (hmem.mp h)), fortDrop_of_notMem haP]
    · simp [(hYbin yStar hyStar a).eq_zero_of_ne_one hy1]
  have hval_Q_le_P :
      G.toFortificationGame.interdictVal (fortDrop xHat Qsub) ≤
        G.toFortificationGame.interdictVal (fortDrop xHat P) := by
    have hle_min :=
      G.toFortificationGame.le_interdictVal hYne (fortDrop xHat P) fun _ hy ↦ hmin hy
    exact (G.toFortificationGame.interdictVal_le_recourseObj hYbin (fortDrop xHat Qsub)
      hyStar).trans (hobj_eq.trans_le hle_min)
  have hsum_le : ∑ a ∈ Qsub, dTilde a ≤ ∑ a ∈ P, dTilde a :=
    Finset.sum_le_sum_of_subset_of_nonneg hQsubP fun a _ _ ↦ hd0 a
  linarith

end HeadTailElimination

end ShortestPathFortificationGame

export ShortestPathFortificationGame (ofDigraph ofDigraph_def ofDigraph_source ofDigraph_sink
  ofDigraph_cost ofDigraph_delay ofDigraph_fortBudget ofDigraph_interdictBudget spfgFortSet
  spfgFortSet_def mem_spfgFortSet_iff spfgInterdictSet spfgInterdictSet_def mem_spfgInterdictSet_iff
  spfgInterdictSetAt spfgInterdictSetAt_def mem_spfgInterdictSetAt_iff spfgRecourseObj
  spfgRecourseObj_def spfgRecourseObj_apply IsUnitSTFlow isUnitSTFlow_def isUnitSTFlow_iff
  isUnitSTFlow_iff_excessAt spfgFlowRecourseVal spfgFlowRecourseVal_def spfgFlowRecourseVal_apply
  spfgFlowFortVal spfgFlowFortVal_def spfgFlowFortVal_apply spfgFlowOptVal spfgFlowOptVal_def
  spfgFlowOptVal_apply toFortificationGame toFortificationGame_def toFortificationGame_fortCost
  toFortificationGame_interdictCost toFortificationGame_deprecCost
  toFortificationGame_recourseCost toFortificationGame_fortBudget
  toFortificationGame_interdictBudget toFortificationGame_recourseSet
  mem_toFortificationGame_recourseSet_iff isBinaryVec_of_mem_toFortificationGame_recourseSet
  pathRecourseSet_nonempty_of_nonempty_arrowWalk spfgFortSet_eq_fortSet
  spfgInterdictSet_eq_interdictSet spfgInterdictSetAt_eq_interdictSetAt
  spfgRecourseObj_eq_recourseObj walkIndicator_isUnitSTFlow_of_isPath
  interdictVal_le_spfgRecourseObj_of_isUnitSTFlow spfgFlowRecourseVal_eq_interdictVal
  spfgFlowFortVal_eq_fortVal spfgFlowOptVal_eq_optVal spfgFlowOptVal_eq_fortCutReformOptVal
  spfgFlowFortVal_eq_sepOptVal spfgPathCutRHS spfgPathCutRHS_def spfgPathCutRHS_apply
  spfgPathCutRHS_eq_fortCutRHS spfgPathCutRHS_eq_fortCutRHS_of_isMinOn
  spfgPathCutRHS_summand_eq_neg not_exists_mem_pathRecourseSet_of_same_tail_or_head
  isEnumCoeffCond_of_no_same_tail_or_head)

/-! ### Non-degenerate `Fin 4` cyclic directed-network witness -/

section Witness

/-- Boolean adjacency predicate for the 4-vertex cyclic diamond network (`0→1, 0→2, 1→3, 2→3`,
and bidirectional cycle arcs `1→2`, `2→1`). -/
def diamondBidirectionalAdj (u v : Fin 4) : Bool :=
  (u == 0 && (v == 1 || v == 2)) || ((u == 1 || u == 2) && v == 3) ||
  (u == 1 && v == 2) || (u == 2 && v == 1)

lemma diamondBidirectionalAdj_def (u v : Fin 4) : diamondBidirectionalAdj u v =
    ((u == 0 && (v == 1 || v == 2)) || ((u == 1 || u == 2) && v == 3) ||
      (u == 1 && v == 2) || (u == 2 && v == 1)) := rfl

/-- 4-vertex directed graph with source `0`, sink `3`, forward arcs `0→1`, `0→2`, `1→3`, `2→3`,
and bidirectional cycle arcs `1→2` and `2→1` (not a DAG). -/
def diamondBidirectionalDigraph : Digraph (Fin 4) :=
  Digraph.mk' diamondBidirectionalAdj

lemma diamondBidirectionalDigraph_def :
    diamondBidirectionalDigraph = Digraph.mk' diamondBidirectionalAdj := rfl

@[simp, grind =] lemma diamondBidirectionalDigraph_adj (u v : Fin 4) :
    diamondBidirectionalDigraph.Adj u v ↔ diamondBidirectionalAdj u v = true := Iff.rfl

/-- Decidable adjacency instance for `diamondBidirectionalDigraph`. -/
instance instDecidableRelAdjDiamondBidirectionalDigraph :
    DecidableRel diamondBidirectionalDigraph.Adj :=
  fun u v ↦ Bool.decEq (diamondBidirectionalAdj u v) true

/-- Arrow family of `diamondBidirectionalDigraph`. -/
abbrev DiamondBidirHom (u v : Fin 4) : Type :=
  PLift (diamondBidirectionalDigraph.Adj u v)

/-- Concrete 4-vertex cyclic SPFG witness on `diamondBidirectionalDigraph` with `source = 0`,
`sink = 3`, unit fortification and interdiction budgets (`fortBudget = 1`, `interdictBudget = 1`),
and nontrivial nominal costs and delays. -/
def diamondBidirectionalSPFG : ShortestPathFortificationGame (Fin 4) DiamondBidirHom :=
  ShortestPathFortificationGame.ofDigraph diamondBidirectionalDigraph 0 3 (by decide)
    (fun a ↦ if a.1 = 0 ∧ a.2.1 = 1 then 1 else if a.1 = 0 ∧ a.2.1 = 2 then 4
      else if a.1 = 1 ∧ a.2.1 = 2 then 1 else if a.1 = 2 ∧ a.2.1 = 1 then 1
      else if a.1 = 1 ∧ a.2.1 = 3 then 3 else 1)
    (fun a ↦ if a.1 = 0 ∧ a.2.1 = 1 then 4 else if a.1 = 1 ∧ a.2.1 = 2 then 1
      else if a.1 = 2 ∧ a.2.1 = 1 then 1 else 2)
    1 1

lemma diamondBidirectionalSPFG_def : diamondBidirectionalSPFG =
    ShortestPathFortificationGame.ofDigraph diamondBidirectionalDigraph 0 3 (by decide)
      (fun a ↦ if a.1 = 0 ∧ a.2.1 = 1 then 1 else if a.1 = 0 ∧ a.2.1 = 2 then 4
        else if a.1 = 1 ∧ a.2.1 = 2 then 1 else if a.1 = 2 ∧ a.2.1 = 1 then 1
        else if a.1 = 1 ∧ a.2.1 = 3 then 3 else 1)
      (fun a ↦ if a.1 = 0 ∧ a.2.1 = 1 then 4 else if a.1 = 1 ∧ a.2.1 = 2 then 1
        else if a.1 = 2 ∧ a.2.1 = 1 then 1 else 2)
      1 1 := rfl
@[simp, grind =] lemma diamondBidirectionalSPFG_source :
    diamondBidirectionalSPFG.source = 0 := rfl
@[simp, grind =] lemma diamondBidirectionalSPFG_sink :
    diamondBidirectionalSPFG.sink = 3 := rfl
@[simp, grind =] lemma diamondBidirectionalSPFG_cost :
    diamondBidirectionalSPFG.cost = fun a ↦ if a.1 = 0 ∧ a.2.1 = 1 then 1
      else if a.1 = 0 ∧ a.2.1 = 2 then 4 else if a.1 = 1 ∧ a.2.1 = 2 then 1
      else if a.1 = 2 ∧ a.2.1 = 1 then 1 else if a.1 = 1 ∧ a.2.1 = 3 then 3 else 1 := rfl
@[simp, grind =] lemma diamondBidirectionalSPFG_delay :
    diamondBidirectionalSPFG.delay = fun a ↦ if a.1 = 0 ∧ a.2.1 = 1 then 4
      else if a.1 = 1 ∧ a.2.1 = 2 then 1 else if a.1 = 2 ∧ a.2.1 = 1 then 1 else 2 := rfl
@[simp, grind =] lemma diamondBidirectionalSPFG_fortBudget :
    diamondBidirectionalSPFG.fortBudget = 1 := rfl
@[simp, grind =] lemma diamondBidirectionalSPFG_interdictBudget :
    diamondBidirectionalSPFG.interdictBudget = 1 := rfl

private def dbE01 : DiamondBidirHom 0 1 := PLift.up (by decide)
private def dbE02 : DiamondBidirHom 0 2 := PLift.up (by decide)
private def dbE12 : DiamondBidirHom 1 2 := PLift.up (by decide)
private def dbE13 : DiamondBidirHom 1 3 := PLift.up (by decide)
private def dbE21 : DiamondBidirHom 2 1 := PLift.up (by decide)
private def dbE23 : DiamondBidirHom 2 3 := PLift.up (by decide)
private def dbA01 : Optimization.Bilevel.Arc DiamondBidirHom := ⟨0, 1, dbE01⟩
private def dbA02 : Optimization.Bilevel.Arc DiamondBidirHom := ⟨0, 2, dbE02⟩
private def dbA12 : Optimization.Bilevel.Arc DiamondBidirHom := ⟨1, 2, dbE12⟩
private def dbA13 : Optimization.Bilevel.Arc DiamondBidirHom := ⟨1, 3, dbE13⟩
private def dbA21 : Optimization.Bilevel.Arc DiamondBidirHom := ⟨2, 1, dbE21⟩
private def dbA23 : Optimization.Bilevel.Arc DiamondBidirHom := ⟨2, 3, dbE23⟩

private lemma db_arc_cases (a : Optimization.Bilevel.Arc DiamondBidirHom) :
    a = dbA01 ∨ a = dbA02 ∨ a = dbA12 ∨ a = dbA13 ∨ a = dbA21 ∨ a = dbA23 := by
  have hmk : ∀ {u v : Fin 4} {e : DiamondBidirHom u v}
      (b : Optimization.Bilevel.Arc DiamondBidirHom),
      u = b.1 → v = b.2.1 → (⟨u, v, e⟩ : Optimization.Bilevel.Arc DiamondBidirHom) = b := by
    rintro u v e ⟨u', v', e'⟩ rfl rfl; congr 2; exact Subsingleton.elim _ _
  rcases a with ⟨u, v, e⟩
  fin_cases u <;> fin_cases v <;>
  first
    | exact absurd e.down (by decide)
    | exact Or.inl (hmk dbA01 rfl rfl) | exact Or.inr (Or.inl (hmk dbA02 rfl rfl))
    | exact Or.inr (Or.inr (Or.inl (hmk dbA12 rfl rfl)))
    | exact Or.inr (Or.inr (Or.inr (Or.inl (hmk dbA13 rfl rfl))))
    | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (hmk dbA21 rfl rfl)))))
    | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (hmk dbA23 rfl rfl)))))

private lemma dbA_ne :
    dbA01 ≠ dbA02 ∧ dbA01 ≠ dbA12 ∧ dbA01 ≠ dbA13 ∧ dbA01 ≠ dbA21 ∧ dbA01 ≠ dbA23 ∧
    dbA02 ≠ dbA12 ∧ dbA02 ≠ dbA13 ∧ dbA02 ≠ dbA21 ∧ dbA02 ≠ dbA23 ∧
    dbA12 ≠ dbA13 ∧ dbA12 ≠ dbA21 ∧ dbA12 ≠ dbA23 ∧
    dbA13 ≠ dbA21 ∧ dbA13 ≠ dbA23 ∧ dbA21 ≠ dbA23 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
  · intro h
    have hv := congrArg (fun a : Optimization.Bilevel.Arc DiamondBidirHom ↦ (a.1, a.2.1)) h
    simp only [dbA01, dbA02, dbA12, dbA13, dbA21, dbA23] at hv
    exact absurd hv (by decide)

private lemma db_sum_arc (f : Optimization.Bilevel.Arc DiamondBidirHom → ℝ) :
    (∑ a : Optimization.Bilevel.Arc DiamondBidirHom, f a) =
      f dbA01 + f dbA02 + f dbA12 + f dbA13 + f dbA21 + f dbA23 := by
  have hempty : ∀ u v : Fin 4, ¬ diamondBidirectionalDigraph.Adj u v →
      (∑ e : DiamondBidirHom u v, f ⟨u, v, e⟩) = 0 := fun u v h ↦
    Fintype.sum_eq_zero _ fun e ↦ absurd e.down h
  have huniq : ∀ (u v : Fin 4) (a : Optimization.Bilevel.Arc DiamondBidirHom),
      a.1 = u → a.2.1 = v → (∑ e : DiamondBidirHom u v, f ⟨u, v, e⟩) = f a := by
    rintro u v ⟨u', v', e'⟩ rfl rfl
    exact Fintype.sum_eq_single e' fun e he ↦ absurd (Subsingleton.elim e e') he
  rw [Fintype.sum_sigma]
  simp only [Fin.sum_univ_four, Fintype.sum_sigma]
  rw [hempty 0 0 (by decide), huniq 0 1 dbA01 rfl rfl, huniq 0 2 dbA02 rfl rfl,
    hempty 0 3 (by decide), hempty 1 0 (by decide), hempty 1 1 (by decide),
    huniq 1 2 dbA12 rfl rfl, huniq 1 3 dbA13 rfl rfl, hempty 2 0 (by decide),
    huniq 2 1 dbA21 rfl rfl, hempty 2 2 (by decide), huniq 2 3 dbA23 rfl rfl,
    hempty 3 0 (by decide), hempty 3 1 (by decide), hempty 3 2 (by decide),
    hempty 3 3 (by decide)]
  ring

private noncomputable def dbP13 : TauCeti.ArrowWalk DiamondBidirHom 0 3 :=
  ((TauCeti.ArrowWalk.nil 0).cons dbE01).cons dbE13

private noncomputable def dbP23 : TauCeti.ArrowWalk DiamondBidirHom 0 3 :=
  ((TauCeti.ArrowWalk.nil 0).cons dbE02).cons dbE23

private noncomputable def dbP123 : TauCeti.ArrowWalk DiamondBidirHom 0 3 :=
  (((TauCeti.ArrowWalk.nil 0).cons dbE01).cons dbE12).cons dbE23

private noncomputable def dbP213 : TauCeti.ArrowWalk DiamondBidirHom 0 3 :=
  (((TauCeti.ArrowWalk.nil 0).cons dbE02).cons dbE21).cons dbE13

private lemma dbPaths_isPath :
    dbP13.IsPath ∧ dbP23.IsPath ∧ dbP123.IsPath ∧ dbP213.IsPath := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
  · rw [TauCeti.ArrowWalk.isPath_def]
    simp only [dbP13, dbP23, dbP123, dbP213]
    decide

private lemma db_walk_01 {p : TauCeti.ArrowWalk DiamondBidirHom 0 1}
    (h2 : (2 : Fin 4) ∉ p.vertices) :
    p = (TauCeti.ArrowWalk.nil 0).cons dbE01 := by
  cases p with
  | @cons w _ q e =>
    change DiamondBidirHom w 1 at e
    fin_cases w
    · cases q with
      | nil => rw [Subsingleton.elim e dbE01]
      | @cons u _ _ e' =>
        change DiamondBidirHom u 0 at e'
        fin_cases u <;> exact absurd e'.down (by decide)
    · exact absurd e.down (by decide)
    · exfalso; apply h2
      rw [TauCeti.ArrowWalk.vertices_cons, List.concat_eq_append]
      exact List.mem_append_left _ (@Quiver.Path.end_mem_vertices _ ⟨DiamondBidirHom⟩ _ _ q)
    · exact absurd e.down (by decide)

private lemma db_walk_02 {p : TauCeti.ArrowWalk DiamondBidirHom 0 2}
    (h1 : (1 : Fin 4) ∉ p.vertices) :
    p = (TauCeti.ArrowWalk.nil 0).cons dbE02 := by
  cases p with
  | @cons w _ q e =>
    change DiamondBidirHom w 2 at e
    fin_cases w
    · cases q with
      | nil => rw [Subsingleton.elim e dbE02]
      | @cons u _ _ e' =>
        change DiamondBidirHom u 0 at e'
        fin_cases u <;> exact absurd e'.down (by decide)
    · exfalso; apply h1
      rw [TauCeti.ArrowWalk.vertices_cons, List.concat_eq_append]
      exact List.mem_append_left _ (@Quiver.Path.end_mem_vertices _ ⟨DiamondBidirHom⟩ _ _ q)
    · exact absurd e.down (by decide)
    · exact absurd e.down (by decide)

private lemma db_isPath_cases {p : TauCeti.ArrowWalk DiamondBidirHom 0 3} (hp : p.IsPath) :
    p = dbP13 ∨ p = dbP23 ∨ p = dbP123 ∨ p = dbP213 := by
  cases p with
  | @cons u _ q e =>
    change DiamondBidirHom u 3 at e
    have hq : TauCeti.ArrowWalk.IsPath (Q := DiamondBidirHom) q :=
      TauCeti.ArrowWalk.IsPath.of_cons (Q := DiamondBidirHom) hp
    fin_cases u
    · exact absurd e.down (by decide)
    · cases q with
      | @cons v _ r e' =>
        change DiamondBidirHom v 1 at e'
        fin_cases v
        · cases r with
          | nil => left; rw [Subsingleton.elim e dbE13, Subsingleton.elim e' dbE01]; rfl
          | @cons z _ _ e'' =>
            change DiamondBidirHom z 0 at e''
            fin_cases z <;> exact absurd e''.down (by decide)
        · exact absurd e'.down (by decide)
        · have hr_eq := db_walk_02
            (TauCeti.ArrowWalk.IsPath.target_notMem_vertices_of_cons (Q := DiamondBidirHom) hq)
          right; right; right; subst hr_eq
          rw [Subsingleton.elim e dbE13, Subsingleton.elim e' dbE21]; rfl
        · exact absurd e'.down (by decide)
    · cases q with
      | @cons v _ r e' =>
        change DiamondBidirHom v 2 at e'
        fin_cases v
        · cases r with
          | nil => right; left; rw [Subsingleton.elim e dbE23, Subsingleton.elim e' dbE02]; rfl
          | @cons z _ _ e'' =>
            change DiamondBidirHom z 0 at e''
            fin_cases z <;> exact absurd e''.down (by decide)
        · have hr_eq := db_walk_01
            (TauCeti.ArrowWalk.IsPath.target_notMem_vertices_of_cons (Q := DiamondBidirHom) hq)
          right; right; left; subst hr_eq
          rw [Subsingleton.elim e dbE23, Subsingleton.elim e' dbE12]; rfl
        · exact absurd e'.down (by decide)
        · exact absurd e'.down (by decide)
    · exact absurd e.down (by decide)

private lemma db_recourseObj_path (x : Optimization.Bilevel.Arc DiamondBidirHom → ℝ) :
    diamondBidirectionalSPFG.toFortificationGame.recourseObj x
        (Optimization.Bilevel.walkIndicator dbP13) = 4 + 4 * x dbA01 + 2 * x dbA13 ∧
    diamondBidirectionalSPFG.toFortificationGame.recourseObj x
        (Optimization.Bilevel.walkIndicator dbP23) = 5 + 2 * x dbA02 + 2 * x dbA23 ∧
    diamondBidirectionalSPFG.toFortificationGame.recourseObj x
        (Optimization.Bilevel.walkIndicator dbP123) = 3 + 4 * x dbA01 + x dbA12 + 2 * x dbA23 ∧
    diamondBidirectionalSPFG.toFortificationGame.recourseObj x
        (Optimization.Bilevel.walkIndicator dbP213) = 8 + 2 * x dbA02 + x dbA21 + 2 * x dbA13 := by
  have hexp : ∀ p : TauCeti.ArrowWalk DiamondBidirHom 0 3,
      diamondBidirectionalSPFG.toFortificationGame.recourseObj x
        (Optimization.Bilevel.walkIndicator p) =
        ∑ a : Optimization.Bilevel.Arc DiamondBidirHom,
          (diamondBidirectionalSPFG.cost a + diamondBidirectionalSPFG.delay a * x a) *
            Optimization.Bilevel.walkIndicator p a := fun p ↦ by
    rw [← diamondBidirectionalSPFG.spfgRecourseObj_eq_recourseObj, spfgRecourseObj_apply]
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
  · rw [hexp, db_sum_arc]
    simp [dbP13, dbP23, dbP123, dbP213, dbE01, dbE02, dbE12, dbE13, dbE21, dbE23,
      dbA01, dbA02, dbA12, dbA13, dbA21, dbA23, diamondBidirectionalSPFG]
    ring

private lemma db_interdictVal_eq (x : Optimization.Bilevel.Arc DiamondBidirHom → ℝ) :
    diamondBidirectionalSPFG.toFortificationGame.interdictVal x =
      min (min (4 + 4 * x dbA01 + 2 * x dbA13) (5 + 2 * x dbA02 + 2 * x dbA23))
        (min (3 + 4 * x dbA01 + x dbA12 + 2 * x dbA23)
          (8 + 2 * x dbA02 + x dbA21 + 2 * x dbA13)) := by
  have hYbin : ∀ y ∈ diamondBidirectionalSPFG.toFortificationGame.recourseSet,
      Optimization.IsBinaryVec y :=
    fun _ hy ↦ diamondBidirectionalSPFG.isBinaryVec_of_mem_toFortificationGame_recourseSet hy
  have hmem : ∀ p : TauCeti.ArrowWalk DiamondBidirHom 0 3, p.IsPath →
      Optimization.Bilevel.walkIndicator p ∈
        diamondBidirectionalSPFG.toFortificationGame.recourseSet := fun p hp ↦ ⟨p, hp, rfl⟩
  have hYne : diamondBidirectionalSPFG.toFortificationGame.recourseSet.Nonempty :=
    ⟨_, hmem dbP13 dbPaths_isPath.1⟩
  have hrec := db_recourseObj_path x
  refine le_antisymm ?_ ?_
  · refine le_min (le_min ?_ ?_) (le_min ?_ ?_)
    · have h := diamondBidirectionalSPFG.toFortificationGame.interdictVal_le_recourseObj
        hYbin x (hmem dbP13 dbPaths_isPath.1)
      have h' : diamondBidirectionalSPFG.toFortificationGame.recourseObj x
          (Optimization.Bilevel.walkIndicator dbP13) = 4 + 4 * x dbA01 + 2 * x dbA13 := hrec.1
      linarith
    · have h := diamondBidirectionalSPFG.toFortificationGame.interdictVal_le_recourseObj
        hYbin x (hmem dbP23 dbPaths_isPath.2.1)
      have h' : diamondBidirectionalSPFG.toFortificationGame.recourseObj x
          (Optimization.Bilevel.walkIndicator dbP23) = 5 + 2 * x dbA02 + 2 * x dbA23 := hrec.2.1
      linarith
    · have h := diamondBidirectionalSPFG.toFortificationGame.interdictVal_le_recourseObj
        hYbin x (hmem dbP123 dbPaths_isPath.2.2.1)
      have h' : diamondBidirectionalSPFG.toFortificationGame.recourseObj x
          (Optimization.Bilevel.walkIndicator dbP123) =
            3 + 4 * x dbA01 + x dbA12 + 2 * x dbA23 := hrec.2.2.1
      linarith
    · have h := diamondBidirectionalSPFG.toFortificationGame.interdictVal_le_recourseObj
        hYbin x (hmem dbP213 dbPaths_isPath.2.2.2)
      have h' : diamondBidirectionalSPFG.toFortificationGame.recourseObj x
          (Optimization.Bilevel.walkIndicator dbP213) =
            8 + 2 * x dbA02 + x dbA21 + 2 * x dbA13 := hrec.2.2.2
      linarith
  · refine diamondBidirectionalSPFG.toFortificationGame.le_interdictVal hYne x fun y hy ↦ ?_
    obtain ⟨p, hp, rfl⟩ :=
      (diamondBidirectionalSPFG.mem_toFortificationGame_recourseSet_iff).mp hy
    let p' : TauCeti.ArrowWalk DiamondBidirHom 0 3 := p
    have hp' : p'.IsPath := hp
    have hwalk : Optimization.Bilevel.walkIndicator p = Optimization.Bilevel.walkIndicator p' := rfl
    rw [hwalk]
    rcases db_isPath_cases hp' with rfl | rfl | rfl | rfl
    · rw [hrec.1]; exact (min_le_left _ _).trans (min_le_left _ _)
    · rw [hrec.2.1]; exact (min_le_left _ _).trans (min_le_right _ _)
    · rw [hrec.2.2.1]; exact (min_le_right _ _).trans (min_le_left _ _)
    · rw [hrec.2.2.2]; exact (min_le_right _ _).trans (min_le_right _ _)

private lemma db_flow_at (f : Optimization.Bilevel.Arc DiamondBidirHom → ℝ) (i : Fin 4) :
    (∑ j, ∑ e : DiamondBidirHom i j, f ⟨i, j, e⟩) -
        (∑ j, ∑ e : DiamondBidirHom j i, f ⟨j, i, e⟩) =
      match i with
      | 0 => (f dbA01 + f dbA02) - 0
      | 1 => (f dbA12 + f dbA13) - (f dbA01 + f dbA21)
      | 2 => (f dbA21 + f dbA23) - (f dbA02 + f dbA12)
      | 3 => 0 - (f dbA13 + f dbA23) := by
  have hempty : ∀ u v : Fin 4, ¬ diamondBidirectionalDigraph.Adj u v →
      (∑ e : DiamondBidirHom u v, f ⟨u, v, e⟩) = 0 := fun u v h ↦
    Fintype.sum_eq_zero _ fun e ↦ absurd e.down h
  have huniq : ∀ (u v : Fin 4) (a : Optimization.Bilevel.Arc DiamondBidirHom),
      a.1 = u → a.2.1 = v → (∑ e : DiamondBidirHom u v, f ⟨u, v, e⟩) = f a := by
    rintro u v ⟨u', v', e'⟩ rfl rfl
    exact Fintype.sum_eq_single e' fun e he ↦ absurd (Subsingleton.elim e e') he
  fin_cases i
  · change (∑ j, ∑ e : DiamondBidirHom 0 j, f ⟨0, j, e⟩) -
        (∑ j, ∑ e : DiamondBidirHom j 0, f ⟨j, 0, e⟩) = (f dbA01 + f dbA02) - 0
    simp only [Fin.sum_univ_four]
    rw [hempty 0 0 (by decide), huniq 0 1 dbA01 rfl rfl, huniq 0 2 dbA02 rfl rfl,
      hempty 0 3 (by decide), hempty 1 0 (by decide), hempty 2 0 (by decide),
      hempty 3 0 (by decide)]; ring
  · change (∑ j, ∑ e : DiamondBidirHom 1 j, f ⟨1, j, e⟩) -
        (∑ j, ∑ e : DiamondBidirHom j 1, f ⟨j, 1, e⟩) = (f dbA12 + f dbA13) - (f dbA01 + f dbA21)
    simp only [Fin.sum_univ_four]
    rw [hempty 1 0 (by decide), hempty 1 1 (by decide), huniq 1 2 dbA12 rfl rfl,
      huniq 1 3 dbA13 rfl rfl, huniq 0 1 dbA01 rfl rfl, huniq 2 1 dbA21 rfl rfl,
      hempty 3 1 (by decide)]; ring
  · change (∑ j, ∑ e : DiamondBidirHom 2 j, f ⟨2, j, e⟩) -
        (∑ j, ∑ e : DiamondBidirHom j 2, f ⟨j, 2, e⟩) = (f dbA21 + f dbA23) - (f dbA02 + f dbA12)
    simp only [Fin.sum_univ_four]
    rw [hempty 2 0 (by decide), huniq 2 1 dbA21 rfl rfl, hempty 2 2 (by decide),
      huniq 2 3 dbA23 rfl rfl, huniq 0 2 dbA02 rfl rfl, huniq 1 2 dbA12 rfl rfl,
      hempty 3 2 (by decide)]; ring
  · change (∑ j, ∑ e : DiamondBidirHom 3 j, f ⟨3, j, e⟩) -
        (∑ j, ∑ e : DiamondBidirHom j 3, f ⟨j, 3, e⟩) = 0 - (f dbA13 + f dbA23)
    simp only [Fin.sum_univ_four]
    rw [hempty 3 0 (by decide), hempty 3 1 (by decide), hempty 3 2 (by decide),
      hempty 3 3 (by decide), hempty 0 3 (by decide), huniq 1 3 dbA13 rfl rfl,
      huniq 2 3 dbA23 rfl rfl]; ring

private lemma db_xHat_mem_interdictSet :
    (fun a : Optimization.Bilevel.Arc DiamondBidirHom ↦ if a = dbA01 then (1 : ℝ) else 0) ∈
      diamondBidirectionalSPFG.toFortificationGame.interdictSet := by
  rw [mem_interdictSet_iff]
  refine ⟨fun a ↦ by dsimp only; split_ifs <;> [exact Optimization.isBinary_one;
    exact Optimization.isBinary_zero], ?_⟩
  rw [toFortificationGame_interdictCost, toFortificationGame_interdictBudget, dotProduct]
  simp only [one_mul, diamondBidirectionalSPFG, ofDigraph_interdictBudget]
  rw [db_sum_arc]
  simp [dbA_ne.1.symm, dbA_ne.2.1.symm, dbA_ne.2.2.1.symm, dbA_ne.2.2.2.1.symm,
    dbA_ne.2.2.2.2.1.symm]

private lemma db_xHat_interdictVal :
    diamondBidirectionalSPFG.toFortificationGame.interdictVal
      (fun a : Optimization.Bilevel.Arc DiamondBidirHom ↦ if a = dbA01 then 1 else 0) = 5 := by
  rw [db_interdictVal_eq]
  simp [dbA_ne.1.symm, dbA_ne.2.1.symm, dbA_ne.2.2.1.symm, dbA_ne.2.2.2.1.symm,
    dbA_ne.2.2.2.2.1.symm]
  norm_num

private lemma db_fortVal_zero : diamondBidirectionalSPFG.toFortificationGame.fortVal 0 = 5 := by
  let xHat : Optimization.Bilevel.Arc DiamondBidirHom → ℝ := fun a ↦ if a = dbA01 then 1 else 0
  have hBi : 0 ≤ diamondBidirectionalSPFG.interdictBudget := by simp [diamondBidirectionalSPFG]
  refine le_antisymm ?_ ?_
  · refine diamondBidirectionalSPFG.toFortificationGame.fortVal_le
      ⟨0, diamondBidirectionalSPFG.toFortificationGame.zero_mem_interdictSetAt hBi
        (fun _ ↦ zero_le_one)⟩ fun x hx ↦ ?_
    have hx_int := ((diamondBidirectionalSPFG.toFortificationGame.mem_interdictSetAt_iff).mp hx).1
    have hxBin := ((diamondBidirectionalSPFG.toFortificationGame.mem_interdictSet_iff).mp hx_int).1
    have hxsum : ∑ a : Optimization.Bilevel.Arc DiamondBidirHom, x a ≤ 1 := by
      have hb := ((diamondBidirectionalSPFG.toFortificationGame.mem_interdictSet_iff).mp hx_int).2
      rw [toFortificationGame_interdictCost, toFortificationGame_interdictBudget] at hb
      simpa [dotProduct, diamondBidirectionalSPFG] using hb
    rw [db_sum_arc] at hxsum; rw [db_interdictVal_eq x]
    have h01 := (hxBin dbA01).nonneg; have h02 := (hxBin dbA02).nonneg
    have h12 := (hxBin dbA12).nonneg; have h13 := (hxBin dbA13).nonneg
    have h21 := (hxBin dbA21).nonneg; have h23 := (hxBin dbA23).nonneg
    have hle23 : x dbA23 ≤ 1 := (hxBin dbA23).le_one
    rcases (Optimization.isBinary_iff (x dbA01)).mp (hxBin dbA01) with ha | ha
    · exact (min_le_right _ _).trans ((min_le_left _ _).trans (by linarith))
    · exact (min_le_left _ _).trans ((min_le_right _ _).trans (by linarith))
  · have hxHat_at0 : xHat ∈ diamondBidirectionalSPFG.toFortificationGame.interdictSetAt 0 :=
      ⟨db_xHat_mem_interdictSet, fun a ↦ by simp only [xHat]; split_ifs <;> norm_num⟩
    exact db_xHat_interdictVal ▸
      diamondBidirectionalSPFG.toFortificationGame.interdictVal_le_fortVal hxHat_at0

private lemma db_fortVal_wOpt :
    let wOpt : Optimization.Bilevel.Arc DiamondBidirHom → ℝ := fun a ↦ if a = dbA01 then 1 else 0
    diamondBidirectionalSPFG.toFortificationGame.fortVal wOpt = 4 := by
  intro wOpt
  have hBi : 0 ≤ diamondBidirectionalSPFG.interdictBudget := by simp [diamondBidirectionalSPFG]
  refine le_antisymm ?_ ?_
  · refine diamondBidirectionalSPFG.toFortificationGame.fortVal_le
      ⟨0, diamondBidirectionalSPFG.toFortificationGame.zero_mem_interdictSetAt hBi
        (fun a ↦ by simp only [wOpt]; split_ifs <;> norm_num)⟩ fun x hx ↦ ?_
    have hx' := (diamondBidirectionalSPFG.toFortificationGame.mem_interdictSetAt_iff).mp hx
    have hxBin := ((diamondBidirectionalSPFG.toFortificationGame.mem_interdictSet_iff).mp hx'.1).1
    have ha01_0 : x dbA01 = 0 := by
      have hle : x dbA01 ≤ 1 - wOpt dbA01 := hx'.2 dbA01
      have hw1 : wOpt dbA01 = 1 := by simp [wOpt]
      exact le_antisymm (by linarith) (hxBin dbA01).nonneg
    have hxsum : ∑ a : Optimization.Bilevel.Arc DiamondBidirHom, x a ≤ 1 := by
      have hb := ((diamondBidirectionalSPFG.toFortificationGame.mem_interdictSet_iff).mp hx'.1).2
      rw [toFortificationGame_interdictCost, toFortificationGame_interdictBudget] at hb
      simpa [dotProduct, diamondBidirectionalSPFG] using hb
    rw [db_sum_arc] at hxsum; rw [db_interdictVal_eq x]
    have h02 := (hxBin dbA02).nonneg; have h12 := (hxBin dbA12).nonneg
    have h13 := (hxBin dbA13).nonneg; have h21 := (hxBin dbA21).nonneg
    have h23 := (hxBin dbA23).nonneg
    rcases (Optimization.isBinary_iff (x dbA23)).mp (hxBin dbA23) with h23_ | h23_
    · exact (min_le_right _ _).trans ((min_le_left _ _).trans (by linarith))
    · exact (min_le_left _ _).trans ((min_le_left _ _).trans (by linarith))
  · let x12 : Optimization.Bilevel.Arc DiamondBidirHom → ℝ := fun a ↦ if a = dbA12 then 1 else 0
    have hx12_at : x12 ∈ diamondBidirectionalSPFG.toFortificationGame.interdictSetAt wOpt := by
      rw [mem_interdictSetAt_iff, mem_interdictSet_iff]
      refine ⟨⟨fun a ↦ by simp only [x12]; split_ifs <;> [exact Optimization.isBinary_one;
        exact Optimization.isBinary_zero], ?_⟩, fun a ↦ ?_⟩
      · rw [toFortificationGame_interdictCost, toFortificationGame_interdictBudget, dotProduct]
        simp only [one_mul, diamondBidirectionalSPFG, ofDigraph_interdictBudget]
        rw [db_sum_arc]
        simp [x12, dbA_ne.2.1, dbA_ne.2.2.2.2.2.1, dbA_ne.2.2.2.2.2.2.2.2.2.1.symm,
          dbA_ne.2.2.2.2.2.2.2.2.2.2.1.symm, dbA_ne.2.2.2.2.2.2.2.2.2.2.2.1.symm]
      · by_cases ha : a = dbA12
        · subst ha; simp [x12, wOpt, dbA_ne.2.1.symm]
        · have hw1 : wOpt a ≤ 1 := by simp only [wOpt]; split_ifs <;> norm_num
          simp only [x12, ha, ↓reduceIte]; linarith
    have hval : diamondBidirectionalSPFG.toFortificationGame.interdictVal x12 = 4 := by
      rw [db_interdictVal_eq]
      simp [x12, dbA_ne.2.1, dbA_ne.2.2.2.2.2.1, dbA_ne.2.2.2.2.2.2.2.2.2.1.symm,
        dbA_ne.2.2.2.2.2.2.2.2.2.2.1.symm, dbA_ne.2.2.2.2.2.2.2.2.2.2.2.1.symm]
      norm_num
    exact hval ▸ diamondBidirectionalSPFG.toFortificationGame.interdictVal_le_fortVal hx12_at

private lemma db_params_valid :
    (∀ a, 0 ≤ diamondBidirectionalSPFG.cost a) ∧ (∀ a, 0 ≤ diamondBidirectionalSPFG.delay a) ∧
    0 ≤ diamondBidirectionalSPFG.fortBudget ∧ 0 ≤ diamondBidirectionalSPFG.interdictBudget ∧
    Nonempty (TauCeti.ArrowWalk DiamondBidirHom 0 3) ∧
    (∃ c : TauCeti.ArrowWalk DiamondBidirHom 1 1, c.IsCycle) := by
  refine ⟨fun ⟨u, v, e⟩ ↦ ?_, fun ⟨u, v, e⟩ ↦ ?_, by simp, by simp, ⟨dbP123⟩, ?_⟩
  · fin_cases u <;> fin_cases v <;>
    · simp only [diamondBidirectionalSPFG_cost]; split_ifs <;> norm_num
  · fin_cases u <;> fin_cases v <;>
    · simp only [diamondBidirectionalSPFG_delay]; split_ifs <;> norm_num
  · let c : TauCeti.ArrowWalk DiamondBidirHom 1 1 :=
      ((TauCeti.ArrowWalk.nil 1).cons dbE12).cons dbE21
    exact ⟨c, by rw [TauCeti.ArrowWalk.isCycle_def]; exact ⟨by decide, by decide⟩⟩

private lemma db_yCyc_isUnitSTFlow_gt :
    let yCyc : Optimization.Bilevel.Arc DiamondBidirHom → ℝ := fun a ↦
      if a = dbA01 ∨ a = dbA02 ∨ a = dbA13 ∨ a = dbA23 then 1 / 2
      else if a = dbA12 ∨ a = dbA21 then 1 else 0
    diamondBidirectionalSPFG.IsUnitSTFlow yCyc ∧
    diamondBidirectionalSPFG.toFortificationGame.interdictVal 0 <
      diamondBidirectionalSPFG.spfgRecourseObj 0 yCyc := by
  intro yCyc
  have hy01 : yCyc dbA01 = 1 / 2 := by simp [yCyc]
  have hy02 : yCyc dbA02 = 1 / 2 := by simp [yCyc]
  have hy13 : yCyc dbA13 = 1 / 2 := by simp [yCyc]
  have hy23 : yCyc dbA23 = 1 / 2 := by simp [yCyc]
  have hy12 : yCyc dbA12 = 1 := by simp [yCyc, dbA_ne.2.1.symm, dbA_ne.2.2.2.2.2.1.symm,
    dbA_ne.2.2.2.2.2.2.2.2.2.1, dbA_ne.2.2.2.2.2.2.2.2.2.2.2.1]
  have hy21 : yCyc dbA21 = 1 := by simp [yCyc, dbA_ne.2.2.2.1.symm,
    dbA_ne.2.2.2.2.2.2.2.1.symm, dbA_ne.2.2.2.2.2.2.2.2.2.2.2.2.1.symm,
    dbA_ne.2.2.2.2.2.2.2.2.2.2.2.2.2.2]
  have hflow : diamondBidirectionalSPFG.IsUnitSTFlow yCyc := by
    rw [isUnitSTFlow_iff]
    refine ⟨fun a ↦ by simp only [yCyc]; split_ifs <;> norm_num, fun i ↦ ?_⟩
    rw [db_flow_at yCyc i]; fin_cases i
    · change (yCyc dbA01 + yCyc dbA02) - 0 = 1; rw [hy01, hy02]; norm_num
    · change (yCyc dbA12 + yCyc dbA13) - (yCyc dbA01 + yCyc dbA21) = 0
      rw [hy12, hy13, hy01, hy21]; norm_num
    · change (yCyc dbA21 + yCyc dbA23) - (yCyc dbA02 + yCyc dbA12) = 0
      rw [hy21, hy23, hy02, hy12]; norm_num
    · change 0 - (yCyc dbA13 + yCyc dbA23) = -1; rw [hy13, hy23]; norm_num
  refine ⟨hflow, ?_⟩
  rw [db_interdictVal_eq, spfgRecourseObj_apply, db_sum_arc, hy01, hy02, hy12, hy13, hy21, hy23]
  simp [diamondBidirectionalSPFG_cost, dbA01, dbA02, dbA12, dbA13, dbA21, dbA23]; norm_num

private lemma db_optVal_eq_four : diamondBidirectionalSPFG.toFortificationGame.optVal = 4 := by
  let wOpt : Optimization.Bilevel.Arc DiamondBidirHom → ℝ := fun a ↦ if a = dbA01 then 1 else 0
  have hwOpt_fort : wOpt ∈ diamondBidirectionalSPFG.toFortificationGame.fortSet := by
    rw [mem_fortSet_iff]
    have hI := (diamondBidirectionalSPFG.toFortificationGame.mem_interdictSet_iff).mp
      db_xHat_mem_interdictSet
    exact ⟨hI.1, by simpa [wOpt, diamondBidirectionalSPFG] using hI.2⟩
  have hw_unique : ∀ w ∈ diamondBidirectionalSPFG.toFortificationGame.fortSet,
      w dbA01 = 1 → w = wOpt := by
    intro w hw hw01
    have hwBin := ((diamondBidirectionalSPFG.toFortificationGame.mem_fortSet_iff).mp hw).1
    have hwsum : ∑ a : Optimization.Bilevel.Arc DiamondBidirHom, w a ≤ 1 := by
      have hb := ((diamondBidirectionalSPFG.toFortificationGame.mem_fortSet_iff).mp hw).2
      rw [toFortificationGame_fortCost, toFortificationGame_fortBudget] at hb
      simpa [dotProduct, diamondBidirectionalSPFG] using hb
    ext a; rw [db_sum_arc] at hwsum
    have h02 := (hwBin dbA02).nonneg; have h12 := (hwBin dbA12).nonneg
    have h13 := (hwBin dbA13).nonneg; have h21 := (hwBin dbA21).nonneg
    have h23 := (hwBin dbA23).nonneg
    rcases db_arc_cases a with rfl | rfl | rfl | rfl | rfl | rfl
    · simp [wOpt, hw01]
    · rw [show w dbA02 = 0 by linarith]; simp [wOpt, dbA_ne.1.symm]
    · rw [show w dbA12 = 0 by linarith]; simp [wOpt, dbA_ne.2.1.symm]
    · rw [show w dbA13 = 0 by linarith]; simp [wOpt, dbA_ne.2.2.1.symm]
    · rw [show w dbA21 = 0 by linarith]; simp [wOpt, dbA_ne.2.2.2.1.symm]
    · rw [show w dbA23 = 0 by linarith]; simp [wOpt, dbA_ne.2.2.2.2.1.symm]
  refine le_antisymm
    (db_fortVal_wOpt ▸ diamondBidirectionalSPFG.toFortificationGame.optVal_le_fortVal hwOpt_fort)
    (diamondBidirectionalSPFG.toFortificationGame.le_optVal ⟨wOpt, hwOpt_fort⟩ fun w hw ↦ ?_)
  have hwBin := ((diamondBidirectionalSPFG.toFortificationGame.mem_fortSet_iff).mp hw).1
  by_cases hw01 : w dbA01 = 1
  · rw [hw_unique w hw hw01, db_fortVal_wOpt]
  · have hw01_0 : w dbA01 = 0 := (hwBin dbA01).eq_zero_of_ne_one hw01
    have hxHat_at : (fun a ↦ if a = dbA01 then (1 : ℝ) else 0) ∈
        diamondBidirectionalSPFG.toFortificationGame.interdictSetAt w := by
      rw [mem_interdictSetAt_iff]; refine ⟨db_xHat_mem_interdictSet, fun a ↦ ?_⟩
      by_cases ha : a = dbA01
      · rw [ha, hw01_0]; simp
      · simp only [ha, ↓reduceIte]; linarith [(hwBin a).le_one]
    have hle := diamondBidirectionalSPFG.toFortificationGame.interdictVal_le_fortVal hxHat_at
    rw [db_xHat_interdictVal] at hle; linarith

private lemma db_path_cut_witness :
    let xHat : Optimization.Bilevel.Arc DiamondBidirHom → ℝ := fun a ↦ if a = dbA01 then 1 else 0
    ∃ yHat ∈ diamondBidirectionalSPFG.toFortificationGame.recourseSet,
      diamondBidirectionalSPFG.toFortificationGame.recourseObj xHat yHat =
        diamondBidirectionalSPFG.toFortificationGame.interdictVal xHat ∧
      (∀ w, diamondBidirectionalSPFG.spfgPathCutRHS xHat yHat w =
        diamondBidirectionalSPFG.toFortificationGame.fortCutRHS xHat w) ∧
      xHat dbA01 = 1 ∧ yHat dbA01 = 0 ∧
      diamondBidirectionalSPFG.cost dbA01 * yHat dbA01 +
        diamondBidirectionalSPFG.delay dbA01 * (yHat dbA01 - xHat dbA01) * xHat dbA01 =
        -(diamondBidirectionalSPFG.delay dbA01 * xHat dbA01) := by
  intro xHat
  have h2 : diamondBidirectionalSPFG.toFortificationGame.recourseObj xHat
      (Optimization.Bilevel.walkIndicator dbP23) =
      diamondBidirectionalSPFG.toFortificationGame.interdictVal xHat := by
    have hrec := (db_recourseObj_path xHat).2.1
    have hx02 : xHat dbA02 = 0 := by simp [xHat, dbA_ne.1.symm]
    have hx23 : xHat dbA23 = 0 := by simp [xHat, dbA_ne.2.2.2.2.1.symm]
    rw [hrec, hx02, hx23, db_xHat_interdictVal]; norm_num
  have hx1 : xHat dbA01 = 1 := by simp [xHat]
  have hy0 : Optimization.Bilevel.walkIndicator dbP23 dbA01 = 0 := by
    have hnot : dbA01 ∉ dbP23.arrows := by
      dsimp only [dbP23]
      rw [TauCeti.ArrowWalk.arrows_cons, TauCeti.ArrowWalk.arrows_cons,
        TauCeti.ArrowWalk.arrows_nil]
      simp only [List.nil_append, List.mem_append, List.mem_singleton]
      rintro (h | h)
      · exact dbA_ne.1 h
      · exact dbA_ne.2.2.2.2.1 h
    rw [Optimization.Bilevel.walkIndicator_apply]; simp [hnot]
  exact ⟨Optimization.Bilevel.walkIndicator dbP23, ⟨dbP23, dbPaths_isPath.2.1, rfl⟩,
    h2, fun w ↦ diamondBidirectionalSPFG.spfgPathCutRHS_eq_fortCutRHS w h2,
    hx1, hy0, diamondBidirectionalSPFG.spfgPathCutRHS_summand_eq_neg hx1 hy0⟩

private lemma db_enum_strengthening_valid :
    let xHat : Optimization.Bilevel.Arc DiamondBidirHom → ℝ := fun a ↦ if a = dbA01 then 1 else 0
    let dTilde : Optimization.Bilevel.Arc DiamondBidirHom → ℝ := fun a ↦ if a = dbA01 then 2 else 0
    diamondBidirectionalSPFG.toFortificationGame.IsEnumStrengtheningCoeff xHat dTilde := by
  intro xHat dTilde; rw [isEnumStrengtheningCoeff_iff]
  refine ⟨fun a ↦ ?_, diamondBidirectionalSPFG.isEnumCoeffCond_of_no_same_tail_or_head
    db_params_valid.2.2.2.2.1 (fun a ↦ by simp only [dTilde]; split_ifs <;> norm_num) ?_⟩
  · simp only [toFortificationGame_deprecCost, dTilde]; split_ifs with ha
    · rw [ha]; simp [dbA01]; norm_num
    · exact db_params_valid.2.1 a
  · intro P hP _ _
    have hsub : P ⊆ ({dbA01} : Finset (Optimization.Bilevel.Arc DiamondBidirHom)) := fun a ha ↦ by
      have hmem := mem_support_iff.mp (hP ha); simp only [xHat] at hmem
      split_ifs at hmem with heq
      · exact Finset.mem_singleton.mpr heq
      · norm_num at hmem
    rcases Finset.subset_singleton_iff.mp hsub with rfl | rfl
    · have hdrop : fortDrop xHat (∅ : Finset (Optimization.Bilevel.Arc DiamondBidirHom)) = xHat :=
        by ext a; simp
      simp [hdrop]
    · have hdrop :
          fortDrop xHat ({dbA01} : Finset (Optimization.Bilevel.Arc DiamondBidirHom)) = 0 := by
        ext a; by_cases ha : a = dbA01
        · rw [ha]; simp
        · simp [ha, xHat]
      rw [hdrop, db_xHat_interdictVal, db_interdictVal_eq, Finset.sum_singleton]
      norm_num [dTilde]

/-- Comprehensive verification on `diamondBidirectionalSPFG`:
1. Nonnegative costs, delays, budgets, `s`–`t` path, and genuine directed `2`-cycle `1 → 2 → 1`.
2. Fractional flow with positive cycle mass satisfies `IsUnitSTFlow` and is strictly suboptimal.
3. Exact three-level equivalence: `spfgFlowOptVal = optVal = fortCutReformOptVal = 4`, whereas
   without fortification `fortVal 0 = 5`.
4. Path-substituted fortification cut at `xHat = e_{01}`, `yHat = walkIndicator p_{023}` agrees
   with `fortCutRHS`, with the interdicted unused arc `0 → 1` contributing `-(4 * w (0 → 1))`.
5. Tail pruning on `{0 → 1, 0 → 2}`, enumerative strengthening coefficient `dTilde = 2` on
   `0 → 1`, and `(SEP)` equivalence `sepOptVal = fortVal`. -/
theorem diamondBidirectionalSPFG_witness :
    let a01 : Optimization.Bilevel.Arc DiamondBidirHom := ⟨0, 1, PLift.up (by decide)⟩
    let a02 : Optimization.Bilevel.Arc DiamondBidirHom := ⟨0, 2, PLift.up (by decide)⟩
    let xHat : Optimization.Bilevel.Arc DiamondBidirHom → ℝ := fun a ↦ if a = a01 then 1 else 0
    let wOpt : Optimization.Bilevel.Arc DiamondBidirHom → ℝ := xHat
    let dTilde : Optimization.Bilevel.Arc DiamondBidirHom → ℝ := fun a ↦ if a = a01 then 2 else 0
    let yCyc : Optimization.Bilevel.Arc DiamondBidirHom → ℝ := fun a ↦
      if a = a01 ∨ a = a02 ∨ a = ⟨1, 3, PLift.up (by decide)⟩ ∨
          a = ⟨2, 3, PLift.up (by decide)⟩ then 1 / 2
      else if a = ⟨1, 2, PLift.up (by decide)⟩ ∨ a = ⟨2, 1, PLift.up (by decide)⟩ then 1 else 0
    (∀ a, 0 ≤ diamondBidirectionalSPFG.cost a) ∧
    (∀ a, 0 ≤ diamondBidirectionalSPFG.delay a) ∧
    0 ≤ diamondBidirectionalSPFG.fortBudget ∧
    0 ≤ diamondBidirectionalSPFG.interdictBudget ∧
    Nonempty (TauCeti.ArrowWalk DiamondBidirHom 0 3) ∧
    (∃ c : TauCeti.ArrowWalk DiamondBidirHom 1 1, c.IsCycle) ∧
    diamondBidirectionalSPFG.IsUnitSTFlow yCyc ∧
    diamondBidirectionalSPFG.toFortificationGame.interdictVal 0 <
      diamondBidirectionalSPFG.spfgRecourseObj 0 yCyc ∧
    diamondBidirectionalSPFG.spfgFlowOptVal = 4 ∧
    diamondBidirectionalSPFG.toFortificationGame.optVal = 4 ∧
    diamondBidirectionalSPFG.toFortificationGame.fortCutReformOptVal = 4 ∧
    diamondBidirectionalSPFG.toFortificationGame.fortVal 0 = 5 ∧
    diamondBidirectionalSPFG.toFortificationGame.fortVal wOpt = 4 ∧
    (∃ yHat ∈ diamondBidirectionalSPFG.toFortificationGame.recourseSet,
      diamondBidirectionalSPFG.toFortificationGame.recourseObj xHat yHat =
        diamondBidirectionalSPFG.toFortificationGame.interdictVal xHat ∧
      (∀ w, diamondBidirectionalSPFG.spfgPathCutRHS xHat yHat w =
        diamondBidirectionalSPFG.toFortificationGame.fortCutRHS xHat w) ∧
      xHat a01 = 1 ∧ yHat a01 = 0 ∧
      diamondBidirectionalSPFG.cost a01 * yHat a01 +
        diamondBidirectionalSPFG.delay a01 * (yHat a01 - wOpt a01) * xHat a01 =
        -(diamondBidirectionalSPFG.delay a01 * wOpt a01)) ∧
    ¬ (∃ y ∈ diamondBidirectionalSPFG.toFortificationGame.recourseSet,
        ∀ a ∈ ({a01, a02} : Finset (Optimization.Bilevel.Arc DiamondBidirHom)), y a = 1) ∧
    diamondBidirectionalSPFG.toFortificationGame.IsEnumStrengtheningCoeff xHat dTilde ∧
    diamondBidirectionalSPFG.toFortificationGame.sepOptVal 0 = 5 ∧
    diamondBidirectionalSPFG.toFortificationGame.sepOptVal wOpt = 4 := by
  intro a01 a02 xHat wOpt dTilde yCyc
  obtain ⟨hc, hd, hBf, hBi, hne, hcyc⟩ := db_params_valid
  have hYbin : ∀ y ∈ diamondBidirectionalSPFG.toFortificationGame.recourseSet,
      Optimization.IsBinaryVec y :=
    fun _ hy ↦ diamondBidirectionalSPFG.isBinaryVec_of_mem_toFortificationGame_recourseSet hy
  have hYne : diamondBidirectionalSPFG.toFortificationGame.recourseSet.Nonempty :=
    diamondBidirectionalSPFG.pathRecourseSet_nonempty_of_nonempty_arrowWalk hne
  have hflow_opt : diamondBidirectionalSPFG.spfgFlowOptVal = 4 := by
    rw [diamondBidirectionalSPFG.spfgFlowOptVal_eq_optVal hc hd hne, db_optVal_eq_four]
  have hcut_opt : diamondBidirectionalSPFG.toFortificationGame.fortCutReformOptVal = 4 := by
    rw [← diamondBidirectionalSPFG.spfgFlowOptVal_eq_fortCutReformOptVal hBi hc hd hne, hflow_opt]
  have hfort_wOpt : diamondBidirectionalSPFG.toFortificationGame.fortVal wOpt = 4 := db_fortVal_wOpt
  have hprune : ¬ (∃ y ∈ diamondBidirectionalSPFG.toFortificationGame.recourseSet,
      ∀ a ∈ ({a01, a02} : Finset (Optimization.Bilevel.Arc DiamondBidirHom)), y a = 1) :=
    diamondBidirectionalSPFG.not_exists_mem_pathRecourseSet_of_same_tail_or_head
      (Finset.mem_insert_self a01 {a02})
      (Finset.mem_insert_of_mem (Finset.mem_singleton_self a02)) dbA_ne.1 (Or.inl rfl)
  have hsep0 : diamondBidirectionalSPFG.toFortificationGame.sepOptVal 0 = 5 := by
    rw [diamondBidirectionalSPFG.toFortificationGame.sepOptVal_eq_fortVal_of_le_one
      (wStar := 0) hBi hYbin hYne (fun _ ↦ zero_le_one), db_fortVal_zero]
  have hsep_wOpt : diamondBidirectionalSPFG.toFortificationGame.sepOptVal wOpt = 4 := by
    rw [diamondBidirectionalSPFG.toFortificationGame.sepOptVal_eq_fortVal_of_le_one
      (wStar := wOpt) hBi hYbin hYne (fun a ↦ by simp only [wOpt, xHat]; split_ifs <;> norm_num),
      hfort_wOpt]
  exact ⟨hc, hd, hBf, hBi, hne, hcyc, db_yCyc_isUnitSTFlow_gt.1, db_yCyc_isUnitSTFlow_gt.2,
    hflow_opt, db_optVal_eq_four, hcut_opt, db_fortVal_zero, hfort_wOpt,
    db_path_cut_witness, hprune, db_enum_strengthening_valid, hsep0, hsep_wOpt⟩

end Witness

end FortificationGame

end Papers.arxiv_2111_13400

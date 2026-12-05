module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Katrin Casel, Markus L. Schmid,
   "Fine-Grained Complexity of Regular Path Queries", arXiv:2101.01945,
   https://arxiv.org/abs/2101.01945, DOI: https://doi.org/10.46298/lmcs-19(4:15)2023. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Computability.RegularExpressions
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Data.Fintype.Option
public import Mathlib.Basic.Real.Basic
public import Mathlib.Logic.Equiv.Defs
public import Mathlib.Logic.Relation
public import Papers.arxiv_2101_01945.RAM

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith

/-!
# Section 2 Definitions: `Σ`-Graphs, Automata, Regular Path Queries, and Graph Databases

Formalizes the mathematical objects and canonical RAM encodings from Section 2 of Katrin Casel
and Markus L. Schmid, *"Fine-Grained Complexity of Regular Path Queries"* (`arXiv:2101.01945`).

## Main definitions

- `SigmaGraph`, `SigmaGraph.Path`, `SigmaGraph.size`, `SigmaGraph.underlyingRel`,
  `SigmaGraph.reaches`, `SigmaGraph.outDegree`, `SigmaGraph.maxDegree`, `SigmaGraph.avgDegree`,
  `SigmaGraph.reverse`: finite edge-labeled directed multigraphs over `Σ ∪ {ε}`.
- `SigmaNFA`, `SigmaNFA.lang`: nondeterministic finite automata represented as `Σ`-graphs.
- `RE`, `RE.star`, `RE.size`, `RE.nodeCount`, `RE.lang`, `RE.toRegularExpression`: regular
  expressions over `Σ` and their languages.
- `GraphDB`, `GraphDB.IsSparse`, `rpqEval`, `rpqBoole`: ε-free graph databases and RPQ semantics.
- `AdjSigmaGraph`, `AdjGraphDB`, `LabeledGraphDB`: concrete adjacency-list / CSR graph structures
  and `RAMInput` encodings (`encodeAdjGraph`, `encodeRE`, `encodeDBQuery`, `encodeTestInst`).

## Main results

- `SigmaGraph.reaches_iff_nonempty_path`, `SigmaGraph.avgDegree_le_maxDegree`,
  `SigmaGraph.maxDegree_le_card_verts`, `SigmaGraph.card_edges_le_mul_avgDegree`,
  `SigmaGraph.reaches_reverse_iff`.
- `RE.matches_toRegularExpression`: language equivalence with Mathlib's `RegularExpression`.
-/

public section

open scoped BigOperators

namespace Papers.arxiv_2101_01945

/-! ### Section 2.1: `Σ`-Graphs, Paths, Degrees, and Reversal -/

/-- A finite edge-labeled directed multigraph (`Σ`-graph) `G = (V, E)` over alphabet `Σ`,
where `none` represents the empty-word label `ε`. -/
@[ext]
structure SigmaGraph (Sym V : Type*) where
  /-- Finite set of vertices of the `Σ`-graph. -/
  verts : Finset V
  /-- Finite set of labeled directed edges `(u, x, v)` with `x ∈ Σ ∪ {ε}`. -/
  edges : Finset (V × Option Sym × V)
  /-- Every edge has both endpoints in `verts`. -/
  edges_wf : ∀ e ∈ edges, e.1 ∈ verts ∧ e.2.2 ∈ verts

namespace SigmaGraph

variable {Sym V : Type*}

theorem fst_mem_verts {G : SigmaGraph Sym V} {u : V} {x : Option Sym} {v : V}
    (he : (u, x, v) ∈ G.edges) : u ∈ G.verts :=
  (G.edges_wf (u, x, v) he).1

theorem snd_mem_verts {G : SigmaGraph Sym V} {u : V} {x : Option Sym} {v : V}
    (he : (u, x, v) ∈ G.edges) : v ∈ G.verts :=
  (G.edges_wf (u, x, v) he).2

/-- The finite set `E_x(u) = {v | (u, x, v) ∈ E}` of `x`-successors of `u` in `G`. -/
@[expose] def succs [DecidableEq V] [DecidableEq Sym] (G : SigmaGraph Sym V) (x : Option Sym)
    (u : V) : Finset V :=
  G.verts.filter fun v ↦ (u, x, v) ∈ G.edges

@[simp]
theorem mem_succs [DecidableEq V] [DecidableEq Sym] (G : SigmaGraph Sym V) (x : Option Sym)
    (u v : V) : v ∈ G.succs x u ↔ (u, x, v) ∈ G.edges :=
  ⟨fun h ↦ (Finset.mem_filter.mp h).2, fun h ↦ Finset.mem_filter.mpr ⟨G.snd_mem_verts h, h⟩⟩

/-- A labeled directed path in a `Σ`-graph `G` from `u` to `v`. -/
inductive Path (G : SigmaGraph Sym V) : V → V → Type _
  | nil {u : V} (hu : u ∈ G.verts) : Path G u u
  | cons {u v w : V} {a : Option Sym} (he : (u, a, v) ∈ G.edges) (p : Path G v w) : Path G u w

namespace Path

variable {G : SigmaGraph Sym V}

theorem fst_mem {u v : V} : G.Path u v → u ∈ G.verts
  | .nil hu => hu
  | .cons he _ => G.fst_mem_verts he

theorem snd_mem {u v : V} : G.Path u v → v ∈ G.verts
  | .nil hu => hu
  | .cons _ p => p.snd_mem

/-- Number of edges in a labeled path. -/
@[expose] def length {u v : V} : G.Path u v → ℕ
  | .nil _ => 0
  | .cons _ p => p.length + 1

/-- Word over `Σ` obtained by concatenating all non-`ε` labels along the path. -/
@[expose] def word {u v : V} : G.Path u v → List Sym
  | .nil _ => []
  | .cons (a := a) _ p => a.toList ++ p.word

@[simp] theorem length_nil {u : V} (hu : u ∈ G.verts) : (Path.nil hu : G.Path u u).length = 0 := rfl
@[simp] theorem length_cons {u v w : V} {a : Option Sym} (he : (u, a, v) ∈ G.edges)
    (p : G.Path v w) : (Path.cons he p).length = p.length + 1 := rfl
@[simp] theorem word_nil {u : V} (hu : u ∈ G.verts) : (Path.nil hu : G.Path u u).word = [] := rfl
@[simp] theorem word_cons {u v w : V} {a : Option Sym} (he : (u, a, v) ∈ G.edges) (p : G.Path v w) :
    (Path.cons he p).word = a.toList ++ p.word := rfl

/-- Single-edge path induced by `(u, a, v) ∈ G.edges`. -/
@[expose] def single {u v : V} {a : Option Sym} (he : (u, a, v) ∈ G.edges) : G.Path u v :=
  .cons he (.nil (G.snd_mem_verts he))

theorem single_eq {u v : V} {a : Option Sym} (he : (u, a, v) ∈ G.edges) :
    Path.single he = .cons he (.nil (G.snd_mem_verts he)) := rfl

@[simp] theorem word_single {u v : V} {a : Option Sym} (he : (u, a, v) ∈ G.edges) :
    (Path.single he).word = a.toList := by
  simp [single]

/-- Concatenation of two compatible paths in `G`. -/
@[expose] def append {u v w : V} : G.Path u v → G.Path v w → G.Path u w
  | .nil _, q => q
  | .cons he p, q => .cons he (p.append q)

@[simp] theorem length_append {u v w : V} (p : G.Path u v) (q : G.Path v w) :
    (p.append q).length = p.length + q.length := by
  induction p with
  | nil _ => simp [append]
  | cons _ _ ih => simp [append, ih]; omega

@[simp] theorem word_append {u v w : V} (p : G.Path u v) (q : G.Path v w) :
    (p.append q).word = p.word ++ q.word := by
  induction p with
  | nil _ => simp [append]
  | cons _ _ ih => simp [append, ih, List.append_assoc]

/-- Push forward a path along a vertex map preserving vertices and labeled edges. -/
@[expose] def map {V' : Type*} {G' : SigmaGraph Sym V'} (f : V → V')
    (hv : ∀ x ∈ G.verts, f x ∈ G'.verts)
    (he : ∀ {x a y}, (x, a, y) ∈ G.edges → (f x, a, f y) ∈ G'.edges)
    {u v : V} : G.Path u v → G'.Path (f u) (f v)
  | .nil hu => .nil (hv u hu)
  | .cons h p => .cons (he h) (p.map f hv he)

@[simp] theorem word_map {V' : Type*} {G' : SigmaGraph Sym V'} (f : V → V')
    (hv : ∀ x ∈ G.verts, f x ∈ G'.verts)
    (he : ∀ {x a y}, (x, a, y) ∈ G.edges → (f x, a, f y) ∈ G'.edges)
    {u v : V} (p : G.Path u v) : (p.map f hv he).word = p.word := by
  induction p with
  | nil _ => rfl
  | cons _ _ ih => simp [map, ih]

end Path

/-- Size `|G| = max{|V|, |E|}` of a `Σ`-graph `G = (V, E)`. -/
@[expose] def size (G : SigmaGraph Sym V) : ℕ :=
  max G.verts.card G.edges.card

theorem size_eq (G : SigmaGraph Sym V) : G.size = max G.verts.card G.edges.card := rfl

theorem card_verts_le_size (G : SigmaGraph Sym V) : G.verts.card ≤ G.size := le_max_left _ _
theorem card_edges_le_size (G : SigmaGraph Sym V) : G.edges.card ≤ G.size := le_max_right _ _

/-- Edge relation of the underlying simple loopless unlabeled directed graph of `G`. -/
@[expose] def underlyingRel (G : SigmaGraph Sym V) (u v : V) : Prop :=
  u ≠ v ∧ ∃ x : Option Sym, (u, x, v) ∈ G.edges

/-- Reflexive-transitive reachability relation `E*` on `G.verts` via the underlying graph. -/
@[expose] def reaches (G : SigmaGraph Sym V) (u v : V) : Prop :=
  u ∈ G.verts ∧ v ∈ G.verts ∧ Relation.ReflTransGen G.underlyingRel u v

theorem reaches_refl {G : SigmaGraph Sym V} {u : V} (hu : u ∈ G.verts) : G.reaches u u :=
  ⟨hu, hu, .refl⟩

theorem reaches_trans {G : SigmaGraph Sym V} {u v w : V}
    (huv : G.reaches u v) (hvw : G.reaches v w) : G.reaches u w :=
  ⟨huv.1, hvw.2.1, huv.2.2.trans hvw.2.2⟩

theorem reaches_iff_reflTransGen_edge {G : SigmaGraph Sym V} {u v : V}
    (hu : u ∈ G.verts) (hv : v ∈ G.verts) :
    G.reaches u v ↔ Relation.ReflTransGen (fun a b ↦ ∃ x, (a, x, b) ∈ G.edges) u v := by
  constructor
  · intro h
    exact @Relation.ReflTransGen.mono _ _ _ (fun _ _ hab ↦ hab.2) _ _ h.2.2
  · intro h
    refine ⟨hu, hv, ?_⟩
    clear hv
    induction h with
    | refl => exact .refl
    | @tail b c _ hbc ih =>
      by_cases hne : b = c
      · exact hne ▸ ih
      · exact .tail ih ⟨hne, hbc⟩

theorem reaches_iff_nonempty_path (G : SigmaGraph Sym V) (u v : V) :
    G.reaches u v ↔ Nonempty (G.Path u v) := by
  constructor
  · rintro ⟨hu, hv, hrel⟩
    clear hv
    induction hrel with
    | refl => exact ⟨.nil hu⟩
    | @tail b c _ hbc ih =>
      obtain ⟨p⟩ := ih
      obtain ⟨_, x, he⟩ := hbc
      exact ⟨p.append (.single he)⟩
  · rintro ⟨p⟩
    rw [reaches_iff_reflTransGen_edge p.fst_mem p.snd_mem]
    induction p with
    | nil _ => exact .refl
    | cons he _ ih => exact .head ⟨_, he⟩ ih

/-- Out-neighbors `⋃_{x ∈ Σ ∪ {ε}} E_x(u)` of `u` in `G`. -/
@[expose] def outNeighbors [DecidableEq V] (G : SigmaGraph Sym V) (u : V) : Finset V :=
  (G.edges.filter fun e ↦ e.1 = u).image fun e ↦ e.2.2

@[simp]
theorem mem_outNeighbors [DecidableEq V] (G : SigmaGraph Sym V) (u v : V) :
    v ∈ G.outNeighbors u ↔ ∃ x : Option Sym, (u, x, v) ∈ G.edges := by
  simp only [outNeighbors, Finset.mem_image, Finset.mem_filter]
  constructor
  · rintro ⟨⟨a, x, b⟩, ⟨he, rfl⟩, rfl⟩; exact ⟨x, he⟩
  · rintro ⟨x, he⟩; exact ⟨(u, x, v), ⟨he, rfl⟩, rfl⟩

theorem outNeighbors_subset_verts [DecidableEq V] (G : SigmaGraph Sym V) (u : V) :
    G.outNeighbors u ⊆ G.verts := by
  intro v hv
  obtain ⟨x, he⟩ := (G.mem_outNeighbors u v).mp hv
  exact G.snd_mem_verts he

/-- Out-degree `Δ(u) = |⋃_{x ∈ Σ ∪ {ε}} E_x(u)|` of `u`. -/
@[expose] def outDegree [DecidableEq V] (G : SigmaGraph Sym V) (u : V) : ℕ :=
  (G.outNeighbors u).card

theorem outDegree_le_card_verts [DecidableEq V] (G : SigmaGraph Sym V) (u : V) :
    G.outDegree u ≤ G.verts.card :=
  Finset.card_le_card (G.outNeighbors_subset_verts u)

/-- Maximum out-degree `Δ(G) = max_{u ∈ V} Δ(u)` (`0` when `V = ∅`). -/
@[expose] def maxDegree [DecidableEq V] (G : SigmaGraph Sym V) : ℕ :=
  G.verts.sup G.outDegree

theorem maxDegree_eq [DecidableEq V] (G : SigmaGraph Sym V) :
    G.maxDegree = G.verts.sup G.outDegree := rfl

theorem outDegree_le_maxDegree [DecidableEq V] {G : SigmaGraph Sym V} {u : V} (hu : u ∈ G.verts) :
    G.outDegree u ≤ G.maxDegree :=
  Finset.le_sup hu

theorem maxDegree_le_card_verts [DecidableEq V] (G : SigmaGraph Sym V) :
    G.maxDegree ≤ G.verts.card :=
  Finset.sup_le fun u _ ↦ G.outDegree_le_card_verts u

/-- Average out-degree `Δ̄(G) = |V|⁻¹ ∑_{u ∈ V} Δ(u)` (`0` when `V = ∅`). -/
@[expose] noncomputable def avgDegree [DecidableEq V] (G : SigmaGraph Sym V) : ℝ :=
  if G.verts.card = 0 then 0
  else (∑ u ∈ G.verts, (G.outDegree u : ℝ)) / (G.verts.card : ℝ)

theorem avgDegree_nonneg [DecidableEq V] (G : SigmaGraph Sym V) : 0 ≤ G.avgDegree := by
  unfold avgDegree
  split_ifs
  · exact le_rfl
  · exact div_nonneg (Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _) (Nat.cast_nonneg _)

theorem avgDegree_le_maxDegree [DecidableEq V] (G : SigmaGraph Sym V) :
    G.avgDegree ≤ (G.maxDegree : ℝ) := by
  unfold avgDegree
  split_ifs with h0
  · exact Nat.cast_nonneg _
  · have hpos : (0 : ℝ) < (G.verts.card : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero h0)
    rw [div_le_iff₀ hpos]
    calc ∑ u ∈ G.verts, (G.outDegree u : ℝ)
        ≤ ∑ _u ∈ G.verts, (G.maxDegree : ℝ) :=
          Finset.sum_le_sum fun u hu ↦ Nat.cast_le.mpr (G.outDegree_le_maxDegree hu)
      _ = (G.maxDegree : ℝ) * (G.verts.card : ℝ) := by simp [mul_comm]

theorem card_edges_le_mul_sum_outDegree [Fintype Sym] [DecidableEq V]
    (G : SigmaGraph Sym V) :
    G.edges.card ≤ (Fintype.card Sym + 1) * ∑ u ∈ G.verts, G.outDegree u := by
  classical
  have hsub : G.edges ⊆ G.verts.biUnion fun u ↦
      (Finset.univ : Finset (Option Sym)).biUnion fun x ↦
        (G.outNeighbors u).image fun v ↦ (u, x, v) := by
    intro ⟨u, x, v⟩ he
    refine Finset.mem_biUnion.mpr ⟨u, G.fst_mem_verts he, ?_⟩
    refine Finset.mem_biUnion.mpr ⟨x, Finset.mem_univ x, ?_⟩
    exact Finset.mem_image.mpr ⟨v, (G.mem_outNeighbors u v).mpr ⟨x, he⟩, rfl⟩
  calc G.edges.card
      ≤ (G.verts.biUnion fun u ↦ (Finset.univ : Finset (Option Sym)).biUnion fun x ↦
          (G.outNeighbors u).image fun v ↦ (u, x, v)).card := Finset.card_le_card hsub
    _ ≤ ∑ u ∈ G.verts, ((Finset.univ : Finset (Option Sym)).biUnion fun x ↦
          (G.outNeighbors u).image fun v ↦ (u, x, v)).card := Finset.card_biUnion_le
    _ ≤ ∑ u ∈ G.verts, ∑ x : Option Sym, ((G.outNeighbors u).image fun v ↦ (u, x, v)).card :=
        Finset.sum_le_sum fun _ _ ↦ Finset.card_biUnion_le
    _ ≤ ∑ u ∈ G.verts, ∑ _x : Option Sym, G.outDegree u :=
        Finset.sum_le_sum fun _ _ ↦ Finset.sum_le_sum fun _ _ ↦ Finset.card_image_le
    _ = (Fintype.card Sym + 1) * ∑ u ∈ G.verts, G.outDegree u := by simp [Finset.mul_sum]

theorem card_edges_le_mul_avgDegree [Fintype Sym] [DecidableEq V]
    (G : SigmaGraph Sym V) :
    (G.edges.card : ℝ) ≤ (Fintype.card Sym + 1 : ℝ) * (G.verts.card : ℝ) * G.avgDegree := by
  unfold avgDegree
  split_ifs with h0
  · have hverts : G.verts = ∅ := Finset.card_eq_zero.mp h0
    have hedges : G.edges = ∅ := by
      ext e
      simp only [Finset.notMem_empty, iff_false]
      intro he
      have := (G.edges_wf e he).1
      simp [hverts] at this
    simp [hedges]
  · have hne : (G.verts.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr h0
    have hnat : (G.edges.card : ℝ) ≤
        ((Fintype.card Sym + 1) * ∑ u ∈ G.verts, G.outDegree u : ℕ) :=
      Nat.cast_le.mpr G.card_edges_le_mul_sum_outDegree
    push_cast at hnat
    calc (G.edges.card : ℝ)
        ≤ ((Fintype.card Sym : ℝ) + 1) * ∑ u ∈ G.verts, (G.outDegree u : ℝ) := hnat
      _ = ((Fintype.card Sym : ℝ) + 1) * (G.verts.card : ℝ) *
            ((∑ u ∈ G.verts, (G.outDegree u : ℝ)) / (G.verts.card : ℝ)) := by
          rw [mul_assoc, mul_div_cancel₀ _ hne]

/-- Edge-reversal equivalence `(u, x, v) ↦ (v, x, u)`. -/
@[expose] def edgeSwapEquiv : (V × Option Sym × V) ≃ (V × Option Sym × V) where
  toFun e := (e.2.2, e.2.1, e.1)
  invFun e := (e.2.2, e.2.1, e.1)
  left_inv _ := rfl
  right_inv _ := rfl

/-- Reversed `Σ`-graph `Gᴿ = (V, {(v, x, u) | (u, x, v) ∈ E})`. -/
@[expose] def reverse (G : SigmaGraph Sym V) : SigmaGraph Sym V where
  verts := G.verts
  edges := G.edges.map edgeSwapEquiv.toEmbedding
  edges_wf e he := by
    obtain ⟨⟨u, x, v⟩, huv, rfl⟩ := Finset.mem_map.mp he
    exact ⟨G.snd_mem_verts huv, G.fst_mem_verts huv⟩

@[simp] theorem reverse_verts (G : SigmaGraph Sym V) : G.reverse.verts = G.verts := rfl

@[simp]
theorem mem_reverse_edges (G : SigmaGraph Sym V) (u : V) (x : Option Sym) (v : V) :
    (u, x, v) ∈ G.reverse.edges ↔ (v, x, u) ∈ G.edges := by
  change edgeSwapEquiv (v, x, u) ∈ G.edges.map edgeSwapEquiv.toEmbedding ↔ _
  exact Finset.mem_map_equiv

@[simp]
theorem reverse_reverse (G : SigmaGraph Sym V) : G.reverse.reverse = G := by
  ext x
  · rfl
  · rcases x with ⟨u, a, v⟩; simp

@[simp]
theorem size_reverse (G : SigmaGraph Sym V) : G.reverse.size = G.size := by
  simp [size, reverse]

/-- Reversal of a path in `G` to a path in `G.reverse`. -/
@[expose] def Path.reverse {G : SigmaGraph Sym V} {u v : V} : G.Path u v → G.reverse.Path v u
  | .nil hu => .nil hu
  | .cons he p => p.reverse.append (.single ((G.mem_reverse_edges _ _ _).mpr he))

@[simp]
theorem reaches_reverse_iff (G : SigmaGraph Sym V) (u v : V) :
    G.reverse.reaches u v ↔ G.reaches v u := by
  rw [reaches_iff_nonempty_path, reaches_iff_nonempty_path]
  constructor
  · rintro ⟨p⟩
    have hp : G.reverse.reverse.Path v u := p.reverse
    rw [G.reverse_reverse] at hp
    exact ⟨hp⟩
  · rintro ⟨p⟩
    exact ⟨p.reverse⟩

end SigmaGraph

/-! ### Section 2.2: NFAs, Regular Expressions, Graph Databases, and RPQs -/

/-- Nondeterministic finite automaton `M = (G, S, T)` modeled as a `Σ`-graph with nonempty
start and final state sets. -/
structure SigmaNFA (Sym V : Type*) where
  /-- Underlying `Σ`-graph of states and transitions. -/
  graph : SigmaGraph Sym V
  /-- Nonempty set of start states. -/
  start : Finset V
  /-- Nonempty set of final states. -/
  final : Finset V
  start_subset : start ⊆ graph.verts
  final_subset : final ⊆ graph.verts
  start_nonempty : start.Nonempty
  final_nonempty : final.Nonempty

namespace SigmaNFA

/-- Construct a single-start, single-final NFA `(G, {s}, {t})`. -/
@[expose] def single {Sym V : Type*} (G : SigmaGraph Sym V) {s t : V}
    (hs : s ∈ G.verts) (ht : t ∈ G.verts) : SigmaNFA Sym V where
  graph := G
  start := {s}
  final := {t}
  start_subset := Finset.singleton_subset_iff.mpr hs
  final_subset := Finset.singleton_subset_iff.mpr ht
  start_nonempty := Finset.singleton_nonempty s
  final_nonempty := Finset.singleton_nonempty t

theorem single_eq {Sym V : Type*} (G : SigmaGraph Sym V) {s t : V}
    (hs : s ∈ G.verts) (ht : t ∈ G.verts) :
    SigmaNFA.single G hs ht =
      ⟨G, {s}, {t}, Finset.singleton_subset_iff.mpr hs, Finset.singleton_subset_iff.mpr ht,
        Finset.singleton_nonempty s, Finset.singleton_nonempty t⟩ := rfl

/-- Language `L(M)` of all words labeling a path from some start state to some final state. -/
@[expose] def lang {Sym V : Type*} (M : SigmaNFA Sym V) : Language Sym :=
  { w : List Sym | ∃ s ∈ M.start, ∃ t ∈ M.final, ∃ p : M.graph.Path s t, p.word = w }

theorem mem_lang_single_iff {Sym V : Type*} (G : SigmaGraph Sym V) {s t : V}
    (hs : s ∈ G.verts) (ht : t ∈ G.verts) (w : List Sym) :
    w ∈ (SigmaNFA.single G hs ht).lang ↔ ∃ p : G.Path s t, p.word = w := by
  simp [SigmaNFA.single, SigmaNFA.lang]
  rfl

end SigmaNFA

/-- Regular expressions `RE_Σ` as defined in Section 2.2: atoms `a ∈ Σ ∪ {ε}`, concatenation,
alternation, and positive Kleene closure `^+`. -/
inductive RE (Sym : Type*)
  | atom (a : Option Sym)
  | concat (α β : RE Sym)
  | alt (α β : RE Sym)
  | plus (α : RE Sym)
  deriving DecidableEq, Repr

namespace RE

variable {Sym : Type*}

/-- Kleene star shorthand `α* := α⁺ ∨ ε`. -/
@[expose] def star (α : RE Sym) : RE Sym :=
  .alt (.plus α) (.atom none)

theorem star_eq (α : RE Sym) : α.star = .alt (.plus α) (.atom none) := rfl

/-- Number of nodes in the syntax tree of `α`. -/
@[expose] def nodeCount : RE Sym → ℕ
  | .atom _ => 1
  | .concat α β => 1 + α.nodeCount + β.nodeCount
  | .alt α β => 1 + α.nodeCount + β.nodeCount
  | .plus α => 1 + α.nodeCount

@[simp] theorem nodeCount_atom (a : Option Sym) : (RE.atom a).nodeCount = 1 := rfl
@[simp] theorem nodeCount_concat (α β : RE Sym) :
    (RE.concat α β).nodeCount = 1 + α.nodeCount + β.nodeCount := rfl
@[simp] theorem nodeCount_alt (α β : RE Sym) :
    (RE.alt α β).nodeCount = 1 + α.nodeCount + β.nodeCount := rfl
@[simp] theorem nodeCount_plus (α : RE Sym) : (RE.plus α).nodeCount = 1 + α.nodeCount := rfl

/-- String length `|α|` of `α` (counting atoms, operators, and parentheses). -/
@[expose] def size : RE Sym → ℕ
  | .atom _ => 1
  | .concat α β => 3 + α.size + β.size
  | .alt α β => 3 + α.size + β.size
  | .plus α => 3 + α.size

@[simp] theorem size_atom (a : Option Sym) : (RE.atom a).size = 1 := rfl
@[simp] theorem size_concat (α β : RE Sym) : (RE.concat α β).size = 3 + α.size + β.size := rfl
@[simp] theorem size_alt (α β : RE Sym) : (RE.alt α β).size = 3 + α.size + β.size := rfl
@[simp] theorem size_plus (α : RE Sym) : (RE.plus α).size = 3 + α.size := rfl

theorem one_le_nodeCount (α : RE Sym) : 1 ≤ α.nodeCount := by
  cases α <;> simp only [nodeCount] <;> omega

theorem nodeCount_le_size (α : RE Sym) : α.nodeCount ≤ α.size := by
  induction α with
  | atom _ => exact le_rfl
  | concat _ _ ih₁ ih₂ => simp only [nodeCount, size]; omega
  | alt _ _ ih₁ ih₂ => simp only [nodeCount, size]; omega
  | plus _ ih => simp only [nodeCount, size]; omega

theorem size_le_four_mul_nodeCount (α : RE Sym) : α.size ≤ 4 * α.nodeCount := by
  induction α with
  | atom _ => simp
  | concat _ _ ih₁ ih₂ => simp only [size, nodeCount]; omega
  | alt _ _ ih₁ ih₂ => simp only [size, nodeCount]; omega
  | plus _ ih => simp only [size, nodeCount]; omega

/-- Regular language `L(α)` denoted by `α ∈ RE_Σ`. -/
@[expose] def lang : RE Sym → Language Sym
  | .atom none => 1
  | .atom (some a) => {[a]}
  | .concat α β => α.lang * β.lang
  | .alt α β => α.lang + β.lang
  | .plus α => α.lang * KStar.kstar α.lang

@[simp] theorem lang_atom_none : (RE.atom (none : Option Sym)).lang = 1 := rfl
@[simp] theorem lang_atom_some (a : Sym) : (RE.atom (some a)).lang = {[a]} := rfl
@[simp] theorem lang_concat (α β : RE Sym) : (RE.concat α β).lang = α.lang * β.lang := rfl
@[simp] theorem lang_alt (α β : RE Sym) : (RE.alt α β).lang = α.lang + β.lang := rfl
@[simp] theorem lang_plus (α : RE Sym) : (RE.plus α).lang = α.lang * KStar.kstar α.lang := rfl

/-- Translation from `RE Σ` to Mathlib's `RegularExpression Σ`. -/
@[expose] def toRegularExpression : RE Sym → RegularExpression Sym
  | .atom none => .epsilon
  | .atom (some a) => .char a
  | .concat α β => .comp α.toRegularExpression β.toRegularExpression
  | .alt α β => .plus α.toRegularExpression β.toRegularExpression
  | .plus α => .comp α.toRegularExpression (.star α.toRegularExpression)

/-- `RE.lang` agrees exactly with Mathlib's `RegularExpression.matches'`. -/
theorem matches_toRegularExpression (α : RE Sym) :
    α.toRegularExpression.matches' = α.lang := by
  induction α with
  | atom a => cases a <;> rfl
  | concat _ _ ih₁ ih₂ => simp [toRegularExpression, ih₁, ih₂]
  | alt _ _ ih₁ ih₂ => simp [toRegularExpression, ih₁, ih₂]
  | plus _ ih => simp [toRegularExpression, ih]

/-- Lift a regular expression over `Σ` to `Option Σ` via `Option.some`. -/
@[expose] def liftOption : RE Sym → RE (Option Sym)
  | .atom none => .atom none
  | .atom (some a) => .atom (some (some a))
  | .concat α β => .concat α.liftOption β.liftOption
  | .alt α β => .alt α.liftOption β.liftOption
  | .plus α => .plus α.liftOption

theorem size_liftOption (α : RE Sym) : α.liftOption.size = α.size := by
  induction α with
  | atom a => cases a <;> rfl
  | concat _ _ ih₁ ih₂ => simp [liftOption, ih₁, ih₂]
  | alt _ _ ih₁ ih₂ => simp [liftOption, ih₁, ih₂]
  | plus _ ih => simp [liftOption, ih]

theorem nodeCount_liftOption (α : RE Sym) : α.liftOption.nodeCount = α.nodeCount := by
  induction α with
  | atom a => cases a <;> rfl
  | concat _ _ ih₁ ih₂ => simp [liftOption, ih₁, ih₂]
  | alt _ _ ih₁ ih₂ => simp [liftOption, ih₁, ih₂]
  | plus _ ih => simp [liftOption, ih]

/-- Word membership in `α.liftOption.lang` is lifting a word in `α.lang` by `Option.some`. -/
theorem mem_lang_liftOption_iff (α : RE Sym) (w : List (Option Sym)) :
    w ∈ α.liftOption.lang ↔ ∃ u ∈ α.lang, w = u.map some := by
  induction α generalizing w with
  | atom a =>
    cases a with
    | none =>
      simp only [liftOption, lang, Language.mem_one]
      constructor
      · rintro rfl; exact ⟨[], rfl, rfl⟩
      · rintro ⟨u, rfl, rfl⟩; rfl
    | some a =>
      simp only [liftOption, lang]
      constructor
      · rintro rfl; exact ⟨[a], rfl, rfl⟩
      · rintro ⟨u, rfl, rfl⟩; rfl
  | concat α β ih₁ ih₂ =>
    simp only [liftOption, lang, Language.mem_mul]
    constructor
    · rintro ⟨w₁, hw₁, w₂, hw₂, rfl⟩
      obtain ⟨u₁, hu₁, rfl⟩ := (ih₁ w₁).mp hw₁
      obtain ⟨u₂, hu₂, rfl⟩ := (ih₂ w₂).mp hw₂
      exact ⟨u₁ ++ u₂, ⟨u₁, hu₁, u₂, hu₂, rfl⟩, List.map_append.symm⟩
    · rintro ⟨u, ⟨u₁, hu₁, u₂, hu₂, rfl⟩, rfl⟩
      exact ⟨u₁.map some, (ih₁ _).mpr ⟨u₁, hu₁, rfl⟩, u₂.map some, (ih₂ _).mpr ⟨u₂, hu₂, rfl⟩,
        List.map_append.symm⟩
  | alt α β ih₁ ih₂ =>
    simp only [liftOption, lang, Language.mem_add]
    constructor
    · rintro (h | h)
      · obtain ⟨u, hu, rfl⟩ := (ih₁ w).mp h; exact ⟨u, Or.inl hu, rfl⟩
      · obtain ⟨u, hu, rfl⟩ := (ih₂ w).mp h; exact ⟨u, Or.inr hu, rfl⟩
    · rintro ⟨u, (hu | hu), rfl⟩
      · exact Or.inl ((ih₁ _).mpr ⟨u, hu, rfl⟩)
      · exact Or.inr ((ih₂ _).mpr ⟨u, hu, rfl⟩)
  | plus α ih =>
    have hstar : ∀ v : List (Option Sym),
        v ∈ KStar.kstar α.liftOption.lang ↔ ∃ u ∈ KStar.kstar α.lang, v = u.map some := by
      intro v
      simp only [Language.mem_kstar]
      constructor
      · rintro ⟨L, rfl, hL⟩
        have hex : ∀ x ∈ L, ∃ u ∈ α.lang, x = u.map some := fun x hx ↦ (ih x).mp (hL x hx)
        choose f hf using fun x : {x // x ∈ L} ↦ hex x.1 x.2
        refine ⟨(L.attach.map f).flatten, ?_, ?_⟩
        · exact ⟨L.attach.map f, rfl, fun y hy ↦ by
            obtain ⟨x, _, rfl⟩ := List.mem_map.mp hy; exact (hf x).1⟩
        · rw [List.map_flatten, List.map_map]
          congr 1
          calc L = L.attach.map Subtype.val := by simp
            _ = L.attach.map (List.map some ∘ f) :=
              List.map_congr_left fun x _ ↦ (hf x).2
      · rintro ⟨u, ⟨L, rfl, hL⟩, rfl⟩
        refine ⟨L.map (List.map some), ?_, ?_⟩
        · rw [List.map_flatten]
        · intro x hx
          obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
          exact (ih _).mpr ⟨y, hL y hy, rfl⟩
    simp only [liftOption, lang, Language.mem_mul]
    constructor
    · rintro ⟨w₁, hw₁, w₂, hw₂, rfl⟩
      obtain ⟨u₁, hu₁, rfl⟩ := (ih w₁).mp hw₁
      obtain ⟨u₂, hu₂, rfl⟩ := (hstar w₂).mp hw₂
      exact ⟨u₁ ++ u₂, ⟨u₁, hu₁, u₂, hu₂, rfl⟩, List.map_append.symm⟩
    · rintro ⟨u, ⟨u₁, hu₁, u₂, hu₂, rfl⟩, rfl⟩
      exact ⟨u₁.map some, (ih _).mpr ⟨u₁, hu₁, rfl⟩, u₂.map some, (hstar _).mpr ⟨u₂, hu₂, rfl⟩,
        List.map_append.symm⟩

end RE

/-- A graph database `D = (V_D, E_D)` over alphabet `Σ`: an `ε`-free `Σ`-graph. -/
@[ext]
structure GraphDB (Sym V : Type*) where
  /-- Underlying `Σ`-graph. -/
  graph : SigmaGraph Sym V
  /-- Graph databases contain no `ε`-labeled edges. -/
  no_eps : ∀ u v : V, (u, none, v) ∉ graph.edges

namespace GraphDB

variable {Sym V : Type*}

/-- Vertex finset of a graph database. -/
@[expose] def verts (D : GraphDB Sym V) : Finset V := D.graph.verts
/-- Edge finset of a graph database. -/
@[expose] def edges (D : GraphDB Sym V) : Finset (V × Option Sym × V) := D.graph.edges
/-- Size `|V_D| + |E_D|` of a graph database. -/
@[expose] def size (D : GraphDB Sym V) : ℕ := D.graph.size
/-- Maximum out-degree of a graph database. -/
@[expose] def maxDegree [DecidableEq V] (D : GraphDB Sym V) : ℕ := D.graph.maxDegree
/-- Average out-degree `|E_D| / |V_D|` of a graph database. -/
@[expose] noncomputable def avgDegree [DecidableEq V] (D : GraphDB Sym V) : ℝ := D.graph.avgDegree

theorem verts_eq (D : GraphDB Sym V) : D.verts = D.graph.verts := rfl
theorem edges_eq (D : GraphDB Sym V) : D.edges = D.graph.edges := rfl
theorem size_eq (D : GraphDB Sym V) : D.size = D.graph.size := rfl
theorem maxDegree_eq [DecidableEq V] (D : GraphDB Sym V) : D.maxDegree = D.graph.maxDegree := rfl

/-- A class `C` of graph databases is sparse if `|E_D| ≤ c |V_D|` for a uniform constant `c`. -/
@[expose] def IsSparseClass (C : Set (GraphDB Sym V)) : Prop :=
  ∃ c : ℕ, ∀ D ∈ C, D.edges.card ≤ c * D.verts.card

end GraphDB

/-- Semantic result `q(D)` of evaluating regular path query `q` on graph database `D`:
all pairs `(u, v) ∈ V_D × V_D` connected by a path in `D` whose label lies in `L(q)`. -/
@[expose] def rpqEval {Sym V : Type*} (D : GraphDB Sym V) (q : RE Sym) : Set (V × V) :=
  { p | p.1 ∈ D.verts ∧ p.2 ∈ D.verts ∧ ∃ path : D.graph.Path p.1 p.2, path.word ∈ q.lang }

theorem rpqEval_eq {Sym V : Type*} (D : GraphDB Sym V) (q : RE Sym) :
    rpqEval D q =
      { p | p.1 ∈ D.verts ∧ p.2 ∈ D.verts ∧ ∃ path : D.graph.Path p.1 p.2, path.word ∈ q.lang } :=
  rfl

/-- Finite-set version of `rpqEval D q` (using classical decidability of path existence). -/
@[expose] noncomputable def rpqEvalFinset {Sym V : Type*}
    (D : GraphDB Sym V) (q : RE Sym) : Finset (V × V) :=
  @Finset.filter (V × V) (fun p ↦ p ∈ rpqEval D q) (Classical.decPred _)
    (D.verts ×ˢ D.verts)

theorem mem_rpqEvalFinset_iff {Sym V : Type*}
    (D : GraphDB Sym V) (q : RE Sym) (u v : V) :
    (u, v) ∈ rpqEvalFinset D q ↔ (u, v) ∈ rpqEval D q := by
  classical
  simp only [rpqEvalFinset, Finset.mem_filter, Finset.mem_product]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨⟨h.1, h.2.1⟩, h⟩⟩

/-- Boolean evaluation `q_B(D)`: whether `q(D)` is nonempty. -/
@[expose] def rpqBoole {Sym V : Type*} (D : GraphDB Sym V) (q : RE Sym) : Prop :=
  (rpqEval D q).Nonempty

theorem rpqBoole_iff {Sym V : Type*} (D : GraphDB Sym V) (q : RE Sym) :
    rpqBoole D q ↔ (rpqEval D q).Nonempty := Iff.rfl

/-! ### Concrete Adjacency-List / CSR Graphs and Word-RAM Encodings -/

/-- Concrete adjacency-list representation of a `Σ`-graph on vertices `Fin numVerts`. -/
structure AdjSigmaGraph (Sym : Type*) where
  /-- Number of vertices `n`. -/
  numVerts : ℕ
  /-- Duplicate-free `x`-adjacency list of each vertex `u`. -/
  adj : Fin numVerts → Option Sym → List (Fin numVerts)
  /-- Every `x`-adjacency list has no duplicates. -/
  adj_nodup : ∀ u x, (adj u x).Nodup

namespace AdjSigmaGraph

variable {Sym : Type*}

/-- Semantic `SigmaGraph` represented by `G : AdjSigmaGraph Σ`. -/
@[expose] def toSigmaGraph [Fintype Sym] [DecidableEq Sym] (G : AdjSigmaGraph Sym) :
    SigmaGraph Sym (Fin G.numVerts) where
  verts := Finset.univ
  edges := Finset.univ.biUnion fun u : Fin G.numVerts ↦
    Finset.univ.biUnion fun x : Option Sym ↦
      (G.adj u x).toFinset.image fun v ↦ (u, x, v)
  edges_wf _ _ := ⟨Finset.mem_univ _, Finset.mem_univ _⟩

theorem toSigmaGraph_eq [Fintype Sym] [DecidableEq Sym] (G : AdjSigmaGraph Sym) :
    G.toSigmaGraph =
      ⟨Finset.univ, Finset.univ.biUnion fun u : Fin G.numVerts ↦
        Finset.univ.biUnion fun x : Option Sym ↦
          (G.adj u x).toFinset.image fun v ↦ (u, x, v),
        fun _ _ ↦ ⟨Finset.mem_univ _, Finset.mem_univ _⟩⟩ := rfl

@[simp]
theorem mem_toSigmaGraph_edges [Fintype Sym] [DecidableEq Sym] (G : AdjSigmaGraph Sym)
    (u : Fin G.numVerts) (x : Option Sym) (v : Fin G.numVerts) :
    (u, x, v) ∈ G.toSigmaGraph.edges ↔ v ∈ G.adj u x := by
  simp [toSigmaGraph]

theorem card_toSigmaGraph_edges [Fintype Sym] [DecidableEq Sym] (G : AdjSigmaGraph Sym) :
    G.toSigmaGraph.edges.card = ∑ u : Fin G.numVerts, ∑ x : Option Sym, (G.adj u x).length := by
  unfold toSigmaGraph
  dsimp only
  rw [Finset.card_biUnion]
  · refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [Finset.card_biUnion]
    · refine Finset.sum_congr rfl fun x _ ↦ ?_
      rw [Finset.card_image_of_injective _ fun _ _ h ↦ (Prod.mk.inj ((Prod.mk.inj h).2)).2]
      exact List.toFinset_card_of_nodup (G.adj_nodup u x)
    · intro x _ y _ hxy
      refine Finset.disjoint_left.mpr fun e hx hy ↦ hxy ?_
      obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨_, _, h⟩ := Finset.mem_image.mp hy
      exact (Prod.mk.inj ((Prod.mk.inj h).2)).1.symm
  · intro u _ w _ huw
    refine Finset.disjoint_left.mpr fun e hu hw ↦ huw ?_
    obtain ⟨_, _, hx⟩ := Finset.mem_biUnion.mp hu
    obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨_, _, hy⟩ := Finset.mem_biUnion.mp hw
    obtain ⟨_, _, h⟩ := Finset.mem_image.mp hy
    exact (Prod.mk.inj h).1.symm

end AdjSigmaGraph

/-- Concrete well-formed adjacency-list graph database (`ε`-free `AdjSigmaGraph Σ`). -/
structure AdjGraphDB (Sym : Type*) extends AdjSigmaGraph Sym where
  /-- No `ε`-edges. -/
  adj_none_empty : ∀ u : Fin numVerts, adj u none = []

namespace AdjGraphDB

/-- Semantic `GraphDB` represented by `D : AdjGraphDB Σ`. -/
@[expose] def toGraphDB {Sym : Type*} [Fintype Sym] [DecidableEq Sym] (D : AdjGraphDB Sym) :
    GraphDB Sym (Fin D.numVerts) where
  graph := D.toSigmaGraph
  no_eps u v := by simp [D.adj_none_empty u]

theorem toGraphDB_eq {Sym : Type*} [Fintype Sym] [DecidableEq Sym] (D : AdjGraphDB Sym) :
    D.toGraphDB = ⟨D.toSigmaGraph, fun u v ↦ by simp [D.adj_none_empty u]⟩ := rfl

/-- Image of `rpqEval D.toGraphDB q` in `Finset (ℕ × ℕ)` via vertex indices. -/
@[expose] noncomputable def rpqEvalNat {Sym : Type*} [Fintype Sym] [DecidableEq Sym]
    (D : AdjGraphDB Sym) (q : RE Sym) : Finset (ℕ × ℕ) :=
  (rpqEvalFinset D.toGraphDB q).image fun p ↦ (p.1.val, p.2.val)

theorem mem_rpqEvalNat_iff {Sym : Type*} [Fintype Sym] [DecidableEq Sym]
    (D : AdjGraphDB Sym) (q : RE Sym) (i j : ℕ) :
    (i, j) ∈ D.rpqEvalNat q ↔
      ∃ (hi : i < D.numVerts) (hj : j < D.numVerts),
        (⟨i, hi⟩, ⟨j, hj⟩) ∈ rpqEval D.toGraphDB q := by
  simp only [rpqEvalNat, Finset.mem_image, Prod.ext_iff]
  constructor
  · rintro ⟨⟨u, v⟩, huv, rfl, rfl⟩
    exact ⟨u.isLt, v.isLt, (mem_rpqEvalFinset_iff D.toGraphDB q u v).mp huv⟩
  · rintro ⟨hi, hj, huv⟩
    exact ⟨(⟨i, hi⟩, ⟨j, hj⟩), (mem_rpqEvalFinset_iff D.toGraphDB q _ _).mpr huv, rfl, rfl⟩

end AdjGraphDB

/-! ### Canonical CSR and Prefix-Token `RAMInput` Encodings -/

/-- Canonical enumeration of `Option Σ` into `Fin (Fintype.card Σ + 1)` with `none ↦ 0` and
`some a ↦ (Fintype.equivFin Σ a).val + 1`. -/
@[expose] noncomputable def optionCode {Sym : Type*} [Fintype Sym] :
    Option Sym ≃ Fin (Fintype.card Sym + 1) :=
  (Equiv.optionCongr (Fintype.equivFin Sym)).trans (finSuccEquiv (Fintype.card Sym)).symm

theorem optionCode_eq {Sym : Type*} [Fintype Sym] :
    optionCode (Sym := Sym) =
      (Equiv.optionCongr (Fintype.equivFin Sym)).trans (finSuccEquiv (Fintype.card Sym)).symm := rfl

@[simp]
theorem optionCode_none {Sym : Type*} [Fintype Sym] : (optionCode (Sym := Sym) none).val = 0 := by
  simp [optionCode]

@[simp]
theorem optionCode_some {Sym : Type*} [Fintype Sym] (a : Sym) :
    (optionCode (some a)).val = (Fintype.equivFin Sym a).val + 1 := by
  simp [optionCode]

/-- Flatten all `(u, x)`-adjacency lists of `G` in canonical `(u, optionCode x)` order into
CSR offset and target lists `(off, dst)`. -/
@[expose] noncomputable def csrLists {Sym : Type*} [Fintype Sym] (G : AdjSigmaGraph Sym) :
    List ℕ × List ℕ :=
  let K := Fintype.card Sym + 1
  let lists : List (List ℕ) :=
    (List.finRange G.numVerts).flatMap fun u ↦
      (List.finRange K).map fun c ↦
        (G.adj u (optionCode.symm c)).map Fin.val
  let offs := lists.scanl (fun acc l ↦ acc + l.length) 0
  (offs, lists.flatten)

theorem csrLists_eq {Sym : Type*} [Fintype Sym] (G : AdjSigmaGraph Sym) :
    csrLists G =
      let K := Fintype.card Sym + 1
      let lists : List (List ℕ) :=
        (List.finRange G.numVerts).flatMap fun u ↦
          (List.finRange K).map fun c ↦
            (G.adj u (optionCode.symm c)).map Fin.val
      let offs := lists.scanl (fun acc l ↦ acc + l.length) 0
      (offs, lists.flatten) := rfl

/-- Encode `G : AdjSigmaGraph Σ` into a 3-bank CSR `RAMInput`:
- Bank `0`: metadata `[numVerts, |Σ| + 1, numEdges]`
- Bank `1`: CSR offset array `off` of length `numVerts * (|Σ| + 1) + 1`
- Bank `2`: CSR target array `dst` of length `numEdges`. -/
@[expose] noncomputable def encodeAdjGraph {Sym : Type*} [Fintype Sym] (G : AdjSigmaGraph Sym) :
    RAMInput :=
  let K := Fintype.card Sym + 1
  let (offs, dsts) := csrLists G
  { numBanks := 3
    len := fun b ↦
      if b = 0 then 3
      else if b = 1 then offs.length
      else if b = 2 then dsts.length
      else 0
    data := fun b i ↦
      if b = 0 then
        if i = 0 then G.numVerts else if i = 1 then K else dsts.length
      else if b = 1 then offs.getD i 0
      else if b = 2 then dsts.getD i 0
      else 0 }

theorem encodeAdjGraph_eq {Sym : Type*} [Fintype Sym] (G : AdjSigmaGraph Sym) :
    encodeAdjGraph G =
      let K := Fintype.card Sym + 1
      let (offs, dsts) := csrLists G
      { numBanks := 3
        len := fun b ↦
          if b = 0 then 3 else if b = 1 then offs.length else if b = 2 then dsts.length else 0
        data := fun b i ↦
          if b = 0 then if i = 0 then G.numVerts else if i = 1 then K else dsts.length
          else if b = 1 then offs.getD i 0 else if b = 2 then dsts.getD i 0 else 0 } := rfl

/-- Prefix-notation token list encoding `q : RE Σ`:
- `0`: `ε`
- `1 + code(a)`: letter `a ∈ Σ`
- `|Σ| + 1`: `plus` (unary)
- `|Σ| + 2`: `concat` (binary)
- `|Σ| + 3`: `alt` (binary). -/
@[expose] noncomputable def RE.toPrefixTokens {Sym : Type*} [Fintype Sym] : RE Sym → List ℕ
  | .atom none => [0]
  | .atom (some a) => [1 + (Fintype.equivFin Sym a).val]
  | .plus α => (Fintype.card Sym + 1) :: α.toPrefixTokens
  | .concat α β => (Fintype.card Sym + 2) :: (α.toPrefixTokens ++ β.toPrefixTokens)
  | .alt α β => (Fintype.card Sym + 3) :: (α.toPrefixTokens ++ β.toPrefixTokens)

@[simp] theorem RE.toPrefixTokens_atom_none {Sym : Type*} [Fintype Sym] :
    (RE.atom (none : Option Sym)).toPrefixTokens = [0] := rfl
@[simp] theorem RE.toPrefixTokens_atom_some {Sym : Type*} [Fintype Sym] (a : Sym) :
    (RE.atom (some a)).toPrefixTokens = [1 + (Fintype.equivFin Sym a).val] := rfl
@[simp] theorem RE.toPrefixTokens_plus {Sym : Type*} [Fintype Sym] (α : RE Sym) :
    (RE.plus α).toPrefixTokens = (Fintype.card Sym + 1) :: α.toPrefixTokens := rfl
@[simp] theorem RE.toPrefixTokens_concat {Sym : Type*} [Fintype Sym] (α β : RE Sym) :
    (RE.concat α β).toPrefixTokens =
      (Fintype.card Sym + 2) :: (α.toPrefixTokens ++ β.toPrefixTokens) := rfl
@[simp] theorem RE.toPrefixTokens_alt {Sym : Type*} [Fintype Sym] (α β : RE Sym) :
    (RE.alt α β).toPrefixTokens =
      (Fintype.card Sym + 3) :: (α.toPrefixTokens ++ β.toPrefixTokens) := rfl

theorem RE.length_toPrefixTokens {Sym : Type*} [Fintype Sym] (α : RE Sym) :
    α.toPrefixTokens.length = α.nodeCount := by
  induction α with
  | atom a => cases a <;> rfl
  | plus _ ih => simp [ih]; omega
  | concat _ _ ih₁ ih₂ => simp [ih₁, ih₂]; omega
  | alt _ _ ih₁ ih₂ => simp [ih₁, ih₂]; omega

/-- Encode `q : RE Σ` as a 2-bank `RAMInput`: Bank `0` = `[|Σ| + 1]`, Bank `1` = prefix tokens. -/
@[expose] noncomputable def encodeRE {Sym : Type*} [Fintype Sym] (q : RE Sym) : RAMInput :=
  let toks := q.toPrefixTokens
  { numBanks := 2
    len := fun b ↦ if b = 0 then 1 else if b = 1 then toks.length else 0
    data := fun b i ↦ if b = 0 then Fintype.card Sym + 1 else if b = 1 then toks.getD i 0 else 0 }

theorem encodeRE_eq {Sym : Type*} [Fintype Sym] (q : RE Sym) :
    encodeRE q =
      let toks := q.toPrefixTokens
      { numBanks := 2
        len := fun b ↦ if b = 0 then 1 else if b = 1 then toks.length else 0
        data := fun b i ↦
          if b = 0 then Fintype.card Sym + 1 else if b = 1 then toks.getD i 0 else 0 } := rfl

/-- Encode a graph-database/query pair `(D, q)` as a 4-bank `RAMInput` (banks `0..2` = CSR of `D`,
bank `3` = prefix tokens of `q`). -/
@[expose] noncomputable def encodeDBQuery {Sym : Type*} [Fintype Sym]
    (p : AdjGraphDB Sym × RE Sym) : RAMInput :=
  let gIn := encodeAdjGraph p.1.toAdjSigmaGraph
  let toks := p.2.toPrefixTokens
  { numBanks := 4
    len := fun b ↦ if b < 3 then gIn.len b else if b = 3 then toks.length else 0
    data := fun b i ↦ if b < 3 then gIn.data b i else if b = 3 then toks.getD i 0 else 0 }

theorem encodeDBQuery_eq {Sym : Type*} [Fintype Sym] (p : AdjGraphDB Sym × RE Sym) :
    encodeDBQuery p =
      let gIn := encodeAdjGraph p.1.toAdjSigmaGraph
      let toks := p.2.toPrefixTokens
      { numBanks := 4
        len := fun b ↦ if b < 3 then gIn.len b else if b = 3 then toks.length else 0
        data := fun b i ↦
          if b < 3 then gIn.data b i else if b = 3 then toks.getD i 0 else 0 } := rfl

/-- Encode an `RPQ-Test` instance `(D, q, u, v)` as a 5-bank `RAMInput` (banks `0..3` = `(D, q)`,
bank `4` = `[u, v]`). -/
@[expose] noncomputable def encodeTestInst {Sym : Type*} [Fintype Sym]
    (inst : AdjGraphDB Sym × RE Sym × ℕ × ℕ) : RAMInput :=
  let dq := encodeDBQuery (inst.1, inst.2.1)
  { numBanks := 5
    len := fun b ↦ if b < 4 then dq.len b else if b = 4 then 2 else 0
    data := fun b i ↦
      if b < 4 then dq.data b i
      else if b = 4 then (if i = 0 then inst.2.2.1 else inst.2.2.2)
      else 0 }

theorem encodeTestInst_eq {Sym : Type*} [Fintype Sym]
    (inst : AdjGraphDB Sym × RE Sym × ℕ × ℕ) :
    encodeTestInst inst =
      let dq := encodeDBQuery (inst.1, inst.2.1)
      { numBanks := 5
        len := fun b ↦ if b < 4 then dq.len b else if b = 4 then 2 else 0
        data := fun b i ↦
          if b < 4 then dq.data b i
          else if b = 4 then (if i = 0 then inst.2.2.1 else inst.2.2.2)
          else 0 } := rfl

/-- A graph database whose vertices are arbitrary distinct natural-number labels (for Lemma 2.5). -/
structure LabeledGraphDB (Sym : Type*) where
  /-- Duplicate-free list of vertex identifiers (defining the linear order `⪯_D`). -/
  vertList : List ℕ
  vertList_nodup : vertList.Nodup
  /-- For each vertex identifier `u` in `vertList` and label `a ∈ Σ`, its list of `a`-successors
  (all belonging to `vertList`, duplicate-free). -/
  adj : ℕ → Sym → List ℕ
  adj_nodup : ∀ u a, (adj u a).Nodup
  adj_mem : ∀ u ∈ vertList, ∀ a v, v ∈ adj u a → v ∈ vertList

/-- Semantic `GraphDB` on `ℕ` induced by `D : LabeledGraphDB Σ`. -/
@[expose] def LabeledGraphDB.toGraphDB {Sym : Type*} [Fintype Sym] [DecidableEq Sym]
    (D : LabeledGraphDB Sym) : GraphDB Sym ℕ where
  graph :=
    { verts := D.vertList.toFinset
      edges := D.vertList.toFinset.biUnion fun u ↦
        (Finset.univ : Finset Sym).biUnion fun a ↦
          (D.adj u a).toFinset.image fun v ↦ (u, some a, v)
      edges_wf e he := by
        obtain ⟨u, hu, he1⟩ := Finset.mem_biUnion.mp he
        obtain ⟨a, _, he2⟩ := Finset.mem_biUnion.mp he1
        obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp he2
        exact ⟨hu, List.mem_toFinset.mpr
          (D.adj_mem u (List.mem_toFinset.mp hu) a v (List.mem_toFinset.mp hv))⟩ }
  no_eps u v h := by
    obtain ⟨_, _, h1⟩ := Finset.mem_biUnion.mp h
    obtain ⟨_, _, h2⟩ := Finset.mem_biUnion.mp h1
    obtain ⟨_, _, h3⟩ := Finset.mem_image.mp h2
    simp at h3

theorem LabeledGraphDB.toGraphDB_verts {Sym : Type*} [Fintype Sym] [DecidableEq Sym]
    (D : LabeledGraphDB Sym) : D.toGraphDB.verts = D.vertList.toFinset := rfl

theorem LabeledGraphDB.toGraphDB_edges {Sym : Type*} [Fintype Sym] [DecidableEq Sym]
    (D : LabeledGraphDB Sym) :
    D.toGraphDB.edges = D.vertList.toFinset.biUnion fun u ↦
      (Finset.univ : Finset Sym).biUnion fun a ↦
        (D.adj u a).toFinset.image fun v ↦ (u, some a, v) := rfl

theorem LabeledGraphDB.toGraphDB_graph {Sym : Type*} [Fintype Sym] [DecidableEq Sym]
    (D : LabeledGraphDB Sym) : D.toGraphDB.graph.verts = D.vertList.toFinset ∧
      D.toGraphDB.graph.edges = D.vertList.toFinset.biUnion fun u ↦
        (Finset.univ : Finset Sym).biUnion fun a ↦
          (D.adj u a).toFinset.image fun v ↦ (u, some a, v) := ⟨rfl, rfl⟩

end Papers.arxiv_2101_01945

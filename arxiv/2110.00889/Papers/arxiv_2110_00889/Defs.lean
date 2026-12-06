module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Keerthana Gurushankar, Pulkit Grover,
"A Minimal Intervention Definition of Reverse Engineering a Neural Circuit",
arXiv:2110.00889 (v1), https://arxiv.org/abs/2110.00889. Original paper copyright (c) 2021
Keerthana Gurushankar, Pulkit Grover, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original
authors is implied. See README.md. -/

public import Mathlib.Combinatorics.Digraph.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Nat.Find
public import Mathlib.Data.Part
public import Mathlib.Data.Set.Basic

/-!
# Computational Circuits and Minimal-Intervention Reverse Engineering

This file formalizes the discrete-time computational system model, input-output relationships,
graph-local single and multi-site interventions, bounded-description oracle summarization machines,
and the $(\mathcal{H}, L, M, Q)$-reverse engineering definition from Section 3 of Gurushankar and
Grover (`arXiv:2110.00889v1`).

## Main declarations

* `Papers.arxiv_2110_00889.CompCircuit`: A discrete-time computational system $\mathcal{C}$ on a
  directed graph `graph : Digraph V` over an alphabet `S` with graph-local node transition functions
  and designated `outputNodes`.
* `Papers.arxiv_2110_00889.CompCircuit.stepPerNode`,
  `Papers.arxiv_2110_00889.CompCircuit.runPerNode`,
  `Papers.arxiv_2110_00889.CompCircuit.stateAt`: Discrete-time execution under per-node input
  streams.
* `Papers.arxiv_2110_00889.CompCircuit.stepBroadcast`,
  `Papers.arxiv_2110_00889.CompCircuit.runBroadcast`,
  `Papers.arxiv_2110_00889.CompCircuit.stateAtBroadcast`: Discrete-time execution when a single
  input symbol is broadcast to all nodes at each step.
* `Papers.arxiv_2110_00889.CompCircuit.firstNonzeroOutputAt`,
  `Papers.arxiv_2110_00889.CompCircuit.firstNonzeroIORelation`: Partial output map recording the
  first nonzero transmission at each designated output node.
* `Papers.arxiv_2110_00889.CompCircuit.ioRelation`,
  `Papers.arxiv_2110_00889.CompCircuit.broadcastIORelation`: Finite-word input-output
  relationships.
* `Papers.arxiv_2110_00889.InterventionPlan`: A finite set of intervened `(node, time)` pairs on a
  directed graph `G : Digraph V` together with graph-local replacement node functions applied at
  those sites.
* `Papers.arxiv_2110_00889.CompCircuit.stateAtIntervened`,
  `Papers.arxiv_2110_00889.CompCircuit.runIntervened`,
  `Papers.arxiv_2110_00889.CompCircuit.intervenedIORelation`: Execution and input-output
  relationship under an intervention plan, together with sitewise congruence lemmas.
* `Papers.arxiv_2110_00889.TargetFamily`, `Papers.arxiv_2110_00889.InterventionOracle`,
  `Papers.arxiv_2110_00889.trueInterventionOracle`,
  `Papers.arxiv_2110_00889.IsMinimalInterventionFor`: Target I/O families, intervention
  membership oracles, and minimal-cardinality intervention optimality. Encoded partial-recursive
  summarization machines and $(\mathcal{H}, L, M, Q)$-reverse engineering live in
  `Papers.arxiv_2110_00889.Summarization`.

## Source correspondence

* `ITCS_Submission.tex` (`arXiv:2110.00889v1`):
  * Section 3.1 (``), Definition 1 (``, line 324):
    `CompCircuit`, `CompCircuit.stateAt`, `CompCircuit.firstNonzeroOutputAt`.
  * Section 3.1, Definition 2 (line 342): `CompCircuit.ioRelation`,
    `CompCircuit.broadcastIORelation`, `CompCircuit.firstNonzeroIORelation`.
  * Section 3.1, Definition 3 (line 347): `InterventionPlan`, `InterventionPlan.single`,
    `InterventionPlan.singleConst`, `CompCircuit.stateAtIntervened`,
    `CompCircuit.intervenedIORelation`.
  * Section 3.2, Definitions 4–5 (lines 378–390): `TargetFamily`, `InterventionOracle`,
    `trueInterventionOracle`, `IsMinimalInterventionFor`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2110_00889

/-- A discrete-time computational system $\mathcal{C}$ on a directed graph
$\mathcal{G}(\mathcal{V}, \mathcal{E})$ (`graph : Digraph V`) over an alphabet `S`. Each node stores
a symbol in `S` (initialized by `init`), updates its stored symbol at each time step according to
`nodeFun` as a function of incoming neighbor states, its own state, and an external input symbol
(enforced by `locality`), and exposes designated `outputNodes`. -/
@[ext]
structure CompCircuit (V S : Type*) where
  /-- Underlying directed graph $\mathcal{G}(\mathcal{V}, \mathcal{E})$, where `graph.Adj u v`
  denotes a directed edge $u \to v$. -/
  graph : Digraph V
  /-- Initial stored value at each node at time $t = 0$. -/
  init : V → S
  /-- Node transition function mapping node $i$, previous global state $s : V \to S$, and
  external input symbol $d \in S$ to node $i$'s updated stored symbol. -/
  nodeFun : V → (V → S) → S → S
  /-- Locality constraint: node $i$'s transition depends only on the stored values of nodes $j$
  with an incoming edge to $i$ (`graph.Adj j i`), node $i$ itself (`j = i`), and the external input
  symbol $d$. -/
  locality :
    ∀ (i : V) (s₁ s₂ : V → S) (d : S),
      (∀ j, graph.Adj j i ∨ j = i → s₁ j = s₂ j) → nodeFun i s₁ d = nodeFun i s₂ d
  /-- Subset of nodes designated as output nodes of the computational system. -/
  outputNodes : Set V

namespace CompCircuit

variable {V S : Type*}

/-- The closed incoming neighborhood of node `i` in `C`, consisting of all nodes `j` with a
directed edge `j → i` in `C.graph` together with `i` itself. -/
def inNeighborhood (C : CompCircuit V S) (i : V) : Set V :=
  {j | C.graph.Adj j i ∨ j = i}

theorem inNeighborhood_def (C : CompCircuit V S) (i : V) :
    C.inNeighborhood i = {j | C.graph.Adj j i ∨ j = i} := by rfl

@[simp, grind =]
theorem mem_inNeighborhood_iff (C : CompCircuit V S) (i j : V) :
    j ∈ C.inNeighborhood i ↔ C.graph.Adj j i ∨ j = i := by rfl

/-- Every node belongs to its own closed incoming neighborhood. -/
theorem self_mem_inNeighborhood (C : CompCircuit V S) (i : V) :
    i ∈ C.inNeighborhood i := by
  rw [C.mem_inNeighborhood_iff]
  exact Or.inr rfl

/-- Any incoming neighbor `j` with `C.graph.Adj j i` lies in `C.inNeighborhood i`. -/
theorem mem_inNeighborhood_of_adj (C : CompCircuit V S) {i j : V} (h : C.graph.Adj j i) :
    j ∈ C.inNeighborhood i := by
  rw [C.mem_inNeighborhood_iff]
  exact Or.inl h

/-- Node `i`'s transition depends only on the restriction of the system state to
`C.inNeighborhood i`. -/
theorem nodeFun_congr_inNeighborhood (C : CompCircuit V S) (i : V) {s₁ s₂ : V → S} (d : S)
    (h : ∀ j ∈ C.inNeighborhood i, s₁ j = s₂ j) :
    C.nodeFun i s₁ d = C.nodeFun i s₂ d :=
  C.locality i s₁ s₂ d h

/-- One synchronous time step of `C` when each node `i` receives external input symbol `inp i`. -/
def stepPerNode (C : CompCircuit V S) (st : V → S) (inp : V → S) : V → S :=
  fun i ↦ C.nodeFun i st (inp i)

theorem stepPerNode_def (C : CompCircuit V S) (st : V → S) (inp : V → S) :
    C.stepPerNode st inp = fun i ↦ C.nodeFun i st (inp i) := by rfl

@[simp, grind =]
theorem stepPerNode_apply (C : CompCircuit V S) (st : V → S) (inp : V → S) (i : V) :
    C.stepPerNode st inp i = C.nodeFun i st (inp i) := by rfl

/-- One synchronous time step of `C` when all nodes receive a common external input symbol `d`. -/
def stepBroadcast (C : CompCircuit V S) (st : V → S) (d : S) : V → S :=
  fun i ↦ C.nodeFun i st d

theorem stepBroadcast_def (C : CompCircuit V S) (st : V → S) (d : S) :
    C.stepBroadcast st d = fun i ↦ C.nodeFun i st d := by rfl

@[simp, grind =]
theorem stepBroadcast_apply (C : CompCircuit V S) (st : V → S) (d : S) (i : V) :
    C.stepBroadcast st d i = C.nodeFun i st d := by rfl

/-- Broadcast stepping coincides with per-node stepping on the constant input vector `fun _ ↦ d`. -/
theorem stepBroadcast_eq_stepPerNode_const (C : CompCircuit V S) (st : V → S) (d : S) :
    C.stepBroadcast st d = C.stepPerNode st (fun _ ↦ d) := by rfl

/-- System state of `C` after processing a finite list of per-node input vectors starting from
`C.init`. -/
def runPerNode (C : CompCircuit V S) (w : List (V → S)) : V → S :=
  w.foldl C.stepPerNode C.init

theorem runPerNode_def (C : CompCircuit V S) (w : List (V → S)) :
    C.runPerNode w = w.foldl C.stepPerNode C.init := by rfl

@[simp, grind =]
theorem runPerNode_nil (C : CompCircuit V S) :
    C.runPerNode [] = C.init := by rfl

@[simp, grind =]
theorem runPerNode_singleton (C : CompCircuit V S) (inp : V → S) :
    C.runPerNode [inp] = C.stepPerNode C.init inp := by rfl

/-- Stepping on a cons-list of per-node inputs folds from `C.stepPerNode C.init inp`. -/
theorem runPerNode_cons_eq_foldl (C : CompCircuit V S) (inp : V → S) (w : List (V → S)) :
    C.runPerNode (inp :: w) = w.foldl C.stepPerNode (C.stepPerNode C.init inp) := by rfl

@[simp, grind =]
theorem runPerNode_append (C : CompCircuit V S) (w₁ w₂ : List (V → S)) :
    C.runPerNode (w₁ ++ w₂) = w₂.foldl C.stepPerNode (C.runPerNode w₁) := by
  simp only [C.runPerNode_def]
  exact List.foldl_append

/-- Appending a single per-node input vector advances `runPerNode` by one `stepPerNode`. -/
theorem runPerNode_append_singleton (C : CompCircuit V S) (w : List (V → S)) (inp : V → S) :
    C.runPerNode (w ++ [inp]) = C.stepPerNode (C.runPerNode w) inp := by
  simp [C.runPerNode_def]

/-- System state of `C` after processing a finite string of broadcast input symbols starting from
`C.init`. -/
def runBroadcast (C : CompCircuit V S) (w : List S) : V → S :=
  w.foldl C.stepBroadcast C.init

theorem runBroadcast_def (C : CompCircuit V S) (w : List S) :
    C.runBroadcast w = w.foldl C.stepBroadcast C.init := by rfl

@[simp, grind =]
theorem runBroadcast_nil (C : CompCircuit V S) :
    C.runBroadcast [] = C.init := by rfl

@[simp, grind =]
theorem runBroadcast_singleton (C : CompCircuit V S) (d : S) :
    C.runBroadcast [d] = C.stepBroadcast C.init d := by rfl

@[simp, grind =]
theorem runBroadcast_append (C : CompCircuit V S) (w₁ w₂ : List S) :
    C.runBroadcast (w₁ ++ w₂) = w₂.foldl C.stepBroadcast (C.runBroadcast w₁) := by
  simp only [C.runBroadcast_def]
  exact List.foldl_append

/-- Appending a single broadcast symbol advances `runBroadcast` by one `stepBroadcast`. -/
theorem runBroadcast_append_singleton (C : CompCircuit V S) (w : List S) (d : S) :
    C.runBroadcast (w ++ [d]) = C.stepBroadcast (C.runBroadcast w) d := by
  simp [C.runBroadcast_def]

private lemma foldl_stepBroadcast_eq_foldl_stepPerNode_map (C : CompCircuit V S)
    (w : List S) (st : V → S) :
    w.foldl C.stepBroadcast st = (w.map fun d _ ↦ d).foldl C.stepPerNode st := by
  induction w generalizing st with
  | nil => rfl
  | cons d w ih => exact ih (C.stepBroadcast st d)

/-- Running `C` on a broadcast input word `w` agrees with running `C` on the constant per-node
input vectors induced by `w`. -/
theorem runBroadcast_eq_runPerNode_map (C : CompCircuit V S) (w : List S) :
    C.runBroadcast w = C.runPerNode (w.map fun d _ ↦ d) :=
  C.foldl_stepBroadcast_eq_foldl_stepPerNode_map w C.init

/-- State of the computational system `C` at discrete time step `t : ℕ` under an infinite stream
`inp : ℕ → V → S` of per-node external inputs. -/
def stateAt (C : CompCircuit V S) (inp : ℕ → V → S) : ℕ → V → S
  | 0 => C.init
  | t + 1 => C.stepPerNode (C.stateAt inp t) (inp t)

@[simp, grind =]
theorem stateAt_zero (C : CompCircuit V S) (inp : ℕ → V → S) :
    C.stateAt inp 0 = C.init := by rfl

@[simp, grind =]
theorem stateAt_succ (C : CompCircuit V S) (inp : ℕ → V → S) (t : ℕ) :
    C.stateAt inp (t + 1) = C.stepPerNode (C.stateAt inp t) (inp t) := by rfl

/-- State of `C` at time `t` depends only on input vectors prior to time `t`. -/
theorem stateAt_congr_of_lt (C : CompCircuit V S) {inp₁ inp₂ : ℕ → V → S} :
    ∀ (t : ℕ), (∀ k < t, inp₁ k = inp₂ k) → C.stateAt inp₁ t = C.stateAt inp₂ t := by
  intro t
  induction t with
  | zero =>
    intro _
    rfl
  | succ t ih =>
    intro h
    rw [C.stateAt_succ, C.stateAt_succ,
      ih (fun k hk ↦ h k (Nat.lt_succ_of_lt hk)),
      h t (Nat.lt_succ_self t)]

/-- State of the computational system `C` at discrete time step `t : ℕ` under a broadcast input
stream `inp : ℕ → S`. -/
def stateAtBroadcast (C : CompCircuit V S) (inp : ℕ → S) : ℕ → V → S :=
  C.stateAt (fun t _ ↦ inp t)

theorem stateAtBroadcast_def (C : CompCircuit V S) (inp : ℕ → S) :
    C.stateAtBroadcast inp = C.stateAt (fun t _ ↦ inp t) := by rfl

@[simp, grind =]
theorem stateAtBroadcast_zero (C : CompCircuit V S) (inp : ℕ → S) :
    C.stateAtBroadcast inp 0 = C.init := by rfl

@[simp, grind =]
theorem stateAtBroadcast_succ (C : CompCircuit V S) (inp : ℕ → S) (t : ℕ) :
    C.stateAtBroadcast inp (t + 1) = C.stepBroadcast (C.stateAtBroadcast inp t) (inp t) := by rfl

/-- Predicate asserting that node `i` transmits a nonzero symbol at some discrete time step under
input stream `inp`. -/
def HasNonzeroAt [Zero S] (C : CompCircuit V S) (inp : ℕ → V → S) (i : V) : Prop :=
  ∃ t : ℕ, C.stateAt inp t i ≠ 0

theorem hasNonzeroAt_def [Zero S] (C : CompCircuit V S) (inp : ℕ → V → S) (i : V) :
    C.HasNonzeroAt inp i = (∃ t : ℕ, C.stateAt inp t i ≠ 0) := by rfl

@[grind =]
theorem hasNonzeroAt_iff [Zero S] (C : CompCircuit V S) (inp : ℕ → V → S) (i : V) :
    C.HasNonzeroAt inp i ↔ ∃ t : ℕ, C.stateAt inp t i ≠ 0 := by rfl

/-- The partial value representing the first nonzero transmission of node `i` under input stream
`inp`, defined precisely when `C.HasNonzeroAt inp i` holds. -/
noncomputable def firstNonzeroOutputAt [Zero S] (C : CompCircuit V S) (inp : ℕ → V → S)
    (i : V) : Part S := by
  classical
  exact Part.assert (C.HasNonzeroAt inp i) fun h ↦ Part.some (C.stateAt inp (Nat.find h) i)

@[simp, grind =]
theorem dom_firstNonzeroOutputAt_iff [Zero S] (C : CompCircuit V S) (inp : ℕ → V → S) (i : V) :
    (C.firstNonzeroOutputAt inp i).Dom ↔ C.HasNonzeroAt inp i :=
  ⟨Exists.fst, fun h ↦ ⟨h, trivial⟩⟩

/-- Whenever a node `i` produces a first nonzero transmission, that value is nonzero. -/
theorem firstNonzeroOutputAt_get_ne_zero [Zero S] (C : CompCircuit V S) (inp : ℕ → V → S)
    (i : V) (h : (C.firstNonzeroOutputAt inp i).Dom) :
    (C.firstNonzeroOutputAt inp i).get h ≠ 0 := by
  classical
  change C.stateAt inp (Nat.find h.fst) i ≠ 0
  exact Nat.find_spec h.fst

/-- A value `s` belongs to `C.firstNonzeroOutputAt inp i` if and only if `s` is the transmission
of node `i` at the earliest time step `t` where node `i`'s state is nonzero. -/
theorem mem_firstNonzeroOutputAt_iff [Zero S] (C : CompCircuit V S) (inp : ℕ → V → S)
    (i : V) (s : S) :
    s ∈ C.firstNonzeroOutputAt inp i ↔
      ∃ t : ℕ, C.stateAt inp t i ≠ 0 ∧ (∀ t' < t, C.stateAt inp t' i = 0) ∧
        C.stateAt inp t i = s := by
  classical
  simp only [firstNonzeroOutputAt, Part.mem_assert_iff, Part.mem_some_iff, hasNonzeroAt_iff]
  constructor
  · rintro ⟨h, rfl⟩
    refine ⟨Nat.find h, Nat.find_spec h, ?_, rfl⟩
    intro t' ht'
    by_contra hne
    exact Nat.find_min h ht' hne
  · rintro ⟨t, hne, hmin, rfl⟩
    have h : ∃ t : ℕ, C.stateAt inp t i ≠ 0 := ⟨t, hne⟩
    refine ⟨h, ?_⟩
    have hle : Nat.find h ≤ t := Nat.find_min' h hne
    have hge : t ≤ Nat.find h := by
      by_contra hlt
      exact Nat.find_spec h (hmin (Nat.find h) (Nat.lt_of_not_ge hlt))
    rw [Nat.le_antisymm hle hge]

/-- The finite-word input-output relationship of `C`, mapping a finite list of per-node inputs to
the final values stored at the designated output nodes. -/
def ioRelation (C : CompCircuit V S) (w : List (V → S)) :
    {i : V // i ∈ C.outputNodes} → S :=
  fun i ↦ C.runPerNode w i.1

theorem ioRelation_def (C : CompCircuit V S) (w : List (V → S)) :
    C.ioRelation w = fun i ↦ C.runPerNode w i.1 := by rfl

@[simp, grind =]
theorem ioRelation_apply (C : CompCircuit V S) (w : List (V → S))
    (i : {i : V // i ∈ C.outputNodes}) :
    C.ioRelation w i = C.runPerNode w i.1 := by rfl

/-- The finite-word broadcast input-output relationship of `C`, mapping a finite string of symbols
in `S` to the final values stored at the designated output nodes. -/
def broadcastIORelation (C : CompCircuit V S) (w : List S) :
    {i : V // i ∈ C.outputNodes} → S :=
  fun i ↦ C.runBroadcast w i.1

theorem broadcastIORelation_def (C : CompCircuit V S) (w : List S) :
    C.broadcastIORelation w = fun i ↦ C.runBroadcast w i.1 := by rfl

@[simp, grind =]
theorem broadcastIORelation_apply (C : CompCircuit V S) (w : List S)
    (i : {i : V // i ∈ C.outputNodes}) :
    C.broadcastIORelation w i = C.runBroadcast w i.1 := by rfl

/-- The first-nonzero-transmission input-output relationship of `C`, mapping an input stream to
the partial function assigning each designated output node its first nonzero transmission. -/
noncomputable def firstNonzeroIORelation [Zero S] (C : CompCircuit V S) (inp : ℕ → V → S) :
    {i : V // i ∈ C.outputNodes} → Part S :=
  fun i ↦ C.firstNonzeroOutputAt inp i.1

theorem firstNonzeroIORelation_def [Zero S] (C : CompCircuit V S) (inp : ℕ → V → S) :
    C.firstNonzeroIORelation inp = fun i ↦ C.firstNonzeroOutputAt inp i.1 := by rfl

@[simp, grind =]
theorem firstNonzeroIORelation_apply [Zero S] (C : CompCircuit V S) (inp : ℕ → V → S)
    (i : {i : V // i ∈ C.outputNodes}) :
    C.firstNonzeroIORelation inp i = C.firstNonzeroOutputAt inp i.1 := by rfl

end CompCircuit

/-- A multi-intervention plan $\mathcal{Z}$ on a directed graph `G : Digraph V` over alphabet `S`.
Each element `(i, t) ∈ sites` specifies a single intervention at node `i` and time step `t`,
replacing node `i`'s transition rule at time `t` with a graph-local function `replaceFun (i, t)`
depending only on incoming neighbors of `i` in `G`, `i` itself, and the external input symbol. -/
structure InterventionPlan {V : Type*} (G : Digraph V) (S : Type*) where
  /-- Finite set of intervened `(node, time)` pairs. -/
  sites : Finset (V × ℕ)
  /-- Replacement node transition function at each `(node, time)` pair. -/
  replaceFun : V × ℕ → (V → S) → S → S
  /-- Graph-locality of replacement functions at intervened sites: `replaceFun (i, t)` depends only
  on incoming neighbors of `i` in `G`, `i` itself, and the external input symbol `d`. -/
  locality :
    ∀ (p : V × ℕ) (s₁ s₂ : V → S) (d : S),
      p ∈ sites →
      (∀ j, G.Adj j p.1 ∨ j = p.1 → s₁ j = s₂ j) →
      replaceFun p s₁ d = replaceFun p s₂ d

namespace InterventionPlan

variable {V S : Type*} {G : Digraph V}

/-- The number of single interventions $|\mathcal{Z}|$ in an intervention plan. -/
def card (Z : InterventionPlan G S) : ℕ :=
  Z.sites.card

theorem card_def (Z : InterventionPlan G S) :
    Z.card = Z.sites.card := by rfl

@[simp, grind =]
theorem sites_card (Z : InterventionPlan G S) :
    Z.sites.card = Z.card := by rfl

/-- The empty intervention plan performing zero interventions on `G`. -/
def empty (G : Digraph V) (S : Type*) : InterventionPlan G S where
  sites := ∅
  replaceFun := fun _ _ d ↦ d
  locality := fun _ _ _ _ hp _ ↦ absurd hp (Finset.notMem_empty _)

/-- The empty collection instance for intervention plans on `G`. -/
instance instEmptyCollection (G : Digraph V) (S : Type*) :
    EmptyCollection (InterventionPlan G S) :=
  ⟨empty G S⟩

@[simp, grind =]
theorem sites_empty : (∅ : InterventionPlan G S).sites = ∅ := by rfl

@[simp, grind =]
theorem card_empty : (∅ : InterventionPlan G S).card = 0 := by rfl

@[simp, grind =]
theorem card_eq_zero_iff (Z : InterventionPlan G S) :
    Z.card = 0 ↔ Z.sites = ∅ :=
  Finset.card_eq_zero (s := Z.sites)

/-- A single graph-local intervention modifying the function computed at node `v` at time step `t`
to `g`. -/
def single (G : Digraph V) (v : V) (t : ℕ) (g : (V → S) → S → S)
    (hg : ∀ (s₁ s₂ : V → S) (d : S),
      (∀ j, G.Adj j v ∨ j = v → s₁ j = s₂ j) → g s₁ d = g s₂ d) :
    InterventionPlan G S where
  sites := {(v, t)}
  replaceFun := fun _ ↦ g
  locality := by
    intro p s₁ s₂ d hp h
    have hpv : p.1 = v := by
      rw [Finset.mem_singleton] at hp
      exact congrArg Prod.fst hp
    subst hpv
    exact hg s₁ s₂ d h

@[simp, grind =]
theorem sites_single (G : Digraph V) (v : V) (t : ℕ) (g : (V → S) → S → S) (hg) :
    (single G v t g hg).sites = {(v, t)} := by rfl

@[simp, grind =]
theorem replaceFun_single (G : Digraph V) (v : V) (t : ℕ) (g : (V → S) → S → S) (hg)
    (p : V × ℕ) :
    (single G v t g hg).replaceFun p = g := by rfl

@[simp, grind =]
theorem card_single (G : Digraph V) (v : V) (t : ℕ) (g : (V → S) → S → S) (hg) :
    (single G v t g hg).card = 1 :=
  Finset.card_singleton (v, t)

/-- A single intervention clamping node `v` at time step `t` to a constant value `val : S`. -/
def singleConst (G : Digraph V) (v : V) (t : ℕ) (val : S) : InterventionPlan G S :=
  single G v t (fun _ _ ↦ val) (fun _ _ _ _ ↦ rfl)

@[simp, grind =]
theorem sites_singleConst (G : Digraph V) (v : V) (t : ℕ) (val : S) :
    (singleConst G v t val).sites = {(v, t)} := by rfl

@[simp, grind =]
theorem replaceFun_singleConst (G : Digraph V) (v : V) (t : ℕ) (val : S) (p : V × ℕ)
    (st : V → S) (d : S) :
    (singleConst G v t val).replaceFun p st d = val := by rfl

@[simp, grind =]
theorem card_singleConst (G : Digraph V) (v : V) (t : ℕ) (val : S) :
    (singleConst G v t val).card = 1 :=
  card_single G v t _ _

end InterventionPlan

namespace CompCircuit

variable {V S : Type*}

/-- The effective transition function at node `i` and time step `t` under intervention plan `Z`:
if `(i, t) ∈ Z.sites`, it uses `Z.replaceFun (i, t)`; otherwise it uses `C.nodeFun i`. -/
def effectiveNodeFun [DecidableEq V] (C : CompCircuit V S) (Z : InterventionPlan C.graph S)
    (t : ℕ) (i : V) : (V → S) → S → S :=
  if (i, t) ∈ Z.sites then Z.replaceFun (i, t) else C.nodeFun i

theorem effectiveNodeFun_def [DecidableEq V] (C : CompCircuit V S)
    (Z : InterventionPlan C.graph S) (t : ℕ) (i : V) :
    C.effectiveNodeFun Z t i =
      if (i, t) ∈ Z.sites then Z.replaceFun (i, t) else C.nodeFun i := by rfl

@[grind =]
theorem effectiveNodeFun_of_mem [DecidableEq V] (C : CompCircuit V S)
    (Z : InterventionPlan C.graph S) {t : ℕ} {i : V} (h : (i, t) ∈ Z.sites) :
    C.effectiveNodeFun Z t i = Z.replaceFun (i, t) := by
  simp [C.effectiveNodeFun_def Z, h]

@[grind =]
theorem effectiveNodeFun_of_not_mem [DecidableEq V] (C : CompCircuit V S)
    (Z : InterventionPlan C.graph S) {t : ℕ} {i : V} (h : (i, t) ∉ Z.sites) :
    C.effectiveNodeFun Z t i = C.nodeFun i := by
  simp [C.effectiveNodeFun_def Z, h]

@[simp, grind =]
theorem effectiveNodeFun_empty [DecidableEq V] (C : CompCircuit V S) (t : ℕ) (i : V) :
    C.effectiveNodeFun ∅ t i = C.nodeFun i := by
  simp [C.effectiveNodeFun_def]

/-- Graph-locality of `effectiveNodeFun`: whether or not `(i, t)` is intervened upon by `Z`, the
effective update at node `i` depends only on `C.inNeighborhood i` and `d`. -/
theorem effectiveNodeFun_congr_inNeighborhood [DecidableEq V] (C : CompCircuit V S)
    (Z : InterventionPlan C.graph S) (t : ℕ) (i : V) {s₁ s₂ : V → S} (d : S)
    (h : ∀ j ∈ C.inNeighborhood i, s₁ j = s₂ j) :
    C.effectiveNodeFun Z t i s₁ d = C.effectiveNodeFun Z t i s₂ d := by
  by_cases hmem : (i, t) ∈ Z.sites
  · rw [C.effectiveNodeFun_of_mem Z hmem]
    exact Z.locality (i, t) s₁ s₂ d hmem h
  · rw [C.effectiveNodeFun_of_not_mem Z hmem]
    exact C.locality i s₁ s₂ d h

/-- One synchronous step of `C` at time step `t` under intervention plan `Z`. -/
def stepIntervened [DecidableEq V] (C : CompCircuit V S) (Z : InterventionPlan C.graph S)
    (t : ℕ) (st : V → S) (inp : V → S) : V → S :=
  fun i ↦ C.effectiveNodeFun Z t i st (inp i)

theorem stepIntervened_def [DecidableEq V] (C : CompCircuit V S)
    (Z : InterventionPlan C.graph S) (t : ℕ) (st : V → S) (inp : V → S) :
    C.stepIntervened Z t st inp = fun i ↦ C.effectiveNodeFun Z t i st (inp i) := by rfl

@[simp, grind =]
theorem stepIntervened_apply [DecidableEq V] (C : CompCircuit V S)
    (Z : InterventionPlan C.graph S) (t : ℕ) (st : V → S) (inp : V → S) (i : V) :
    C.stepIntervened Z t st inp i = C.effectiveNodeFun Z t i st (inp i) := by rfl

@[simp, grind =]
theorem stepIntervened_empty [DecidableEq V] (C : CompCircuit V S)
    (t : ℕ) (st : V → S) (inp : V → S) :
    C.stepIntervened ∅ t st inp = C.stepPerNode st inp := by
  ext i
  simp [C.effectiveNodeFun_empty]

/-- Under any zero-cardinality intervention plan, `stepIntervened` coincides with `stepPerNode`. -/
theorem stepIntervened_of_card_eq_zero [DecidableEq V] (C : CompCircuit V S)
    {Z : InterventionPlan C.graph S} (h : Z.card = 0) (t : ℕ) (st : V → S) (inp : V → S) :
    C.stepIntervened Z t st inp = C.stepPerNode st inp := by
  have hsites : Z.sites = ∅ := (InterventionPlan.card_eq_zero_iff Z).mp h
  ext i
  simp [C.effectiveNodeFun_def, hsites]

/-- State of `C` at discrete time step `t` under intervention plan `Z` and input stream `inp`. -/
def stateAtIntervened [DecidableEq V] (C : CompCircuit V S) (Z : InterventionPlan C.graph S)
    (inp : ℕ → V → S) : ℕ → V → S
  | 0 => C.init
  | t + 1 => C.stepIntervened Z t (C.stateAtIntervened Z inp t) (inp t)

@[simp, grind =]
theorem stateAtIntervened_zero [DecidableEq V] (C : CompCircuit V S)
    (Z : InterventionPlan C.graph S) (inp : ℕ → V → S) :
    C.stateAtIntervened Z inp 0 = C.init := by rfl

@[simp, grind =]
theorem stateAtIntervened_succ [DecidableEq V] (C : CompCircuit V S)
    (Z : InterventionPlan C.graph S) (inp : ℕ → V → S) (t : ℕ) :
    C.stateAtIntervened Z inp (t + 1) =
      C.stepIntervened Z t (C.stateAtIntervened Z inp t) (inp t) := by rfl

/-- Under a zero-cardinality intervention plan, the intervened state trajectory coincides with the
unintervened state trajectory. -/
theorem stateAtIntervened_of_card_eq_zero [DecidableEq V] (C : CompCircuit V S)
    {Z : InterventionPlan C.graph S} (h : Z.card = 0) (inp : ℕ → V → S) (t : ℕ) :
    C.stateAtIntervened Z inp t = C.stateAt inp t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [stateAtIntervened_succ, ih, C.stepIntervened_of_card_eq_zero h, stateAt_succ]

@[simp, grind =]
theorem stateAtIntervened_empty [DecidableEq V] (C : CompCircuit V S)
    (inp : ℕ → V → S) (t : ℕ) :
    C.stateAtIntervened ∅ inp t = C.stateAt inp t :=
  C.stateAtIntervened_of_card_eq_zero InterventionPlan.card_empty inp t

/-- Auxiliary time-indexed fold executing `C` under intervention plan `Z` starting from time `t`
and state `st` across a list of per-node input vectors. -/
def runIntervenedAux [DecidableEq V] (C : CompCircuit V S) (Z : InterventionPlan C.graph S) :
    ℕ → (V → S) → List (V → S) → (V → S)
  | _, st, [] => st
  | t, st, inp :: w => C.runIntervenedAux Z (t + 1) (C.stepIntervened Z t st inp) w

@[simp, grind =]
theorem runIntervenedAux_nil [DecidableEq V] (C : CompCircuit V S)
    (Z : InterventionPlan C.graph S) (t : ℕ) (st : V → S) :
    C.runIntervenedAux Z t st [] = st := by rfl

@[simp, grind =]
theorem runIntervenedAux_cons [DecidableEq V] (C : CompCircuit V S)
    (Z : InterventionPlan C.graph S) (t : ℕ) (st : V → S) (inp : V → S) (w : List (V → S)) :
    C.runIntervenedAux Z t st (inp :: w) =
      C.runIntervenedAux Z (t + 1) (C.stepIntervened Z t st inp) w := by rfl

private lemma runIntervenedAux_of_card_eq_zero [DecidableEq V] (C : CompCircuit V S)
    {Z : InterventionPlan C.graph S} (h : Z.card = 0) (t : ℕ) (st : V → S) (w : List (V → S)) :
    C.runIntervenedAux Z t st w = w.foldl C.stepPerNode st := by
  induction w generalizing t st with
  | nil => rfl
  | cons inp w ih =>
    rw [runIntervenedAux_cons, C.stepIntervened_of_card_eq_zero h, List.foldl_cons, ih]

/-- System state of `C` after running on a finite input word `w` under intervention plan `Z`. -/
def runIntervened [DecidableEq V] (C : CompCircuit V S) (Z : InterventionPlan C.graph S)
    (w : List (V → S)) : V → S :=
  C.runIntervenedAux Z 0 C.init w

theorem runIntervened_def [DecidableEq V] (C : CompCircuit V S)
    (Z : InterventionPlan C.graph S) (w : List (V → S)) :
    C.runIntervened Z w = C.runIntervenedAux Z 0 C.init w := by rfl

@[simp, grind =]
theorem runIntervened_nil [DecidableEq V] (C : CompCircuit V S)
    (Z : InterventionPlan C.graph S) :
    C.runIntervened Z [] = C.init := by rfl

/-- Running `C` under a zero-cardinality intervention plan coincides with `C.runPerNode`. -/
theorem runIntervened_of_card_eq_zero [DecidableEq V] (C : CompCircuit V S)
    {Z : InterventionPlan C.graph S} (h : Z.card = 0) (w : List (V → S)) :
    C.runIntervened Z w = C.runPerNode w :=
  C.runIntervenedAux_of_card_eq_zero h 0 C.init w

@[simp, grind =]
theorem runIntervened_empty [DecidableEq V] (C : CompCircuit V S) (w : List (V → S)) :
    C.runIntervened ∅ w = C.runPerNode w :=
  C.runIntervened_of_card_eq_zero InterventionPlan.card_empty w

/-- The finite-word input-output relationship of `C` under intervention plan `Z`. -/
def intervenedIORelation [DecidableEq V] (C : CompCircuit V S) (Z : InterventionPlan C.graph S)
    (w : List (V → S)) : {i : V // i ∈ C.outputNodes} → S :=
  fun i ↦ C.runIntervened Z w i.1

theorem intervenedIORelation_def [DecidableEq V] (C : CompCircuit V S)
    (Z : InterventionPlan C.graph S) (w : List (V → S)) :
    C.intervenedIORelation Z w = fun i ↦ C.runIntervened Z w i.1 := by rfl

@[simp, grind =]
theorem intervenedIORelation_apply [DecidableEq V] (C : CompCircuit V S)
    (Z : InterventionPlan C.graph S) (w : List (V → S)) (i : {i : V // i ∈ C.outputNodes}) :
    C.intervenedIORelation Z w i = C.runIntervened Z w i.1 := by rfl

/-- Under a zero-cardinality intervention plan, the intervened input-output relationship coincides
with the original input-output relationship `C.ioRelation`. -/
theorem intervenedIORelation_of_card_eq_zero [DecidableEq V] (C : CompCircuit V S)
    {Z : InterventionPlan C.graph S} (h : Z.card = 0) :
    C.intervenedIORelation Z = C.ioRelation := by
  ext w i
  simp [intervenedIORelation, ioRelation, C.runIntervened_of_card_eq_zero h]

@[simp, grind =]
theorem intervenedIORelation_empty [DecidableEq V] (C : CompCircuit V S) :
    C.intervenedIORelation ∅ = C.ioRelation :=
  C.intervenedIORelation_of_card_eq_zero InterventionPlan.card_empty

/-- Two intervention plans with identical `sites` and agreeing `replaceFun` on `sites` induce the
same `effectiveNodeFun`. -/
theorem effectiveNodeFun_congr_sites [DecidableEq V] (C : CompCircuit V S)
    {Z₁ Z₂ : InterventionPlan C.graph S} (hsites : Z₁.sites = Z₂.sites)
    (hrep : ∀ p ∈ Z₁.sites, Z₁.replaceFun p = Z₂.replaceFun p) :
    C.effectiveNodeFun Z₁ = C.effectiveNodeFun Z₂ := by
  ext t i st d
  by_cases hmem : (i, t) ∈ Z₁.sites
  · have hmem₂ : (i, t) ∈ Z₂.sites := hsites ▸ hmem
    rw [C.effectiveNodeFun_of_mem Z₁ hmem, C.effectiveNodeFun_of_mem Z₂ hmem₂, hrep (i, t) hmem]
  · have hmem₂ : (i, t) ∉ Z₂.sites := hsites ▸ hmem
    rw [C.effectiveNodeFun_of_not_mem Z₁ hmem, C.effectiveNodeFun_of_not_mem Z₂ hmem₂]

/-- Two intervention plans with identical `sites` and agreeing `replaceFun` on `sites` induce the
same single-step transition `stepIntervened`. -/
theorem stepIntervened_congr [DecidableEq V] (C : CompCircuit V S)
    {Z₁ Z₂ : InterventionPlan C.graph S} (hsites : Z₁.sites = Z₂.sites)
    (hrep : ∀ p ∈ Z₁.sites, Z₁.replaceFun p = Z₂.replaceFun p) :
    C.stepIntervened Z₁ = C.stepIntervened Z₂ := by
  ext t st inp i
  simp [stepIntervened, C.effectiveNodeFun_congr_sites hsites hrep]

/-- Two intervention plans with identical `sites` and agreeing `replaceFun` on `sites` induce the
same state trajectory `stateAtIntervened`. -/
theorem stateAtIntervened_congr [DecidableEq V] (C : CompCircuit V S)
    {Z₁ Z₂ : InterventionPlan C.graph S} (hsites : Z₁.sites = Z₂.sites)
    (hrep : ∀ p ∈ Z₁.sites, Z₁.replaceFun p = Z₂.replaceFun p)
    (inp : ℕ → V → S) (t : ℕ) :
    C.stateAtIntervened Z₁ inp t = C.stateAtIntervened Z₂ inp t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [stateAtIntervened_succ, stateAtIntervened_succ, ih,
      C.stepIntervened_congr hsites hrep]

private lemma runIntervenedAux_congr [DecidableEq V] (C : CompCircuit V S)
    {Z₁ Z₂ : InterventionPlan C.graph S} (hsites : Z₁.sites = Z₂.sites)
    (hrep : ∀ p ∈ Z₁.sites, Z₁.replaceFun p = Z₂.replaceFun p)
    (t : ℕ) (st : V → S) (w : List (V → S)) :
    C.runIntervenedAux Z₁ t st w = C.runIntervenedAux Z₂ t st w := by
  induction w generalizing t st with
  | nil => rfl
  | cons inp w ih =>
    rw [runIntervenedAux_cons, runIntervenedAux_cons, C.stepIntervened_congr hsites hrep, ih]

/-- Two intervention plans with identical `sites` and agreeing `replaceFun` on `sites` induce the
same finite-word state `runIntervened`. -/
theorem runIntervened_congr [DecidableEq V] (C : CompCircuit V S)
    {Z₁ Z₂ : InterventionPlan C.graph S} (hsites : Z₁.sites = Z₂.sites)
    (hrep : ∀ p ∈ Z₁.sites, Z₁.replaceFun p = Z₂.replaceFun p) (w : List (V → S)) :
    C.runIntervened Z₁ w = C.runIntervened Z₂ w :=
  C.runIntervenedAux_congr hsites hrep 0 C.init w

/-- Two intervention plans with identical `sites` and agreeing `replaceFun` on `sites` induce the
same `intervenedIORelation`. -/
theorem intervenedIORelation_congr [DecidableEq V] (C : CompCircuit V S)
    {Z₁ Z₂ : InterventionPlan C.graph S} (hsites : Z₁.sites = Z₂.sites)
    (hrep : ∀ p ∈ Z₁.sites, Z₁.replaceFun p = Z₂.replaceFun p) :
    C.intervenedIORelation Z₁ = C.intervenedIORelation Z₂ := by
  ext w i
  simp [intervenedIORelation, C.runIntervened_congr hsites hrep w]

end CompCircuit

/-- A family $\mathcal{H} = \{\mathcal{F}_p\}_{p \in P}$ of target sets of input-output
relationships indexed by `P`. -/
abbrev TargetFamily (P IO : Type*) := P → Set IO

/-- An intervention membership oracle on graph `G` that, given an intervention plan `Z` and a
target index `p' : P`, returns whether the resulting intervened I/O relationship belongs to
$\mathcal{F}_{p'}$. -/
abbrev InterventionOracle {V : Type*} (G : Digraph V) (S P : Type*) :=
  InterventionPlan G S → P → Bool

/-- The ground-truth intervention oracle associated with an intervened I/O map `ioOf` and a target
family `H`, returning `true` precisely when `ioOf Z ∈ H p`. -/
noncomputable def trueInterventionOracle {V S P IO : Type*} {G : Digraph V}
    (ioOf : InterventionPlan G S → IO) (H : TargetFamily P IO) : InterventionOracle G S P := by
  classical
  exact fun Z p ↦ decide (ioOf Z ∈ H p)

@[simp, grind =]
theorem trueInterventionOracle_eq_true_iff {V S P IO : Type*} {G : Digraph V}
    (ioOf : InterventionPlan G S → IO) (H : TargetFamily P IO)
    (Z : InterventionPlan G S) (p : P) :
    trueInterventionOracle ioOf H Z p = true ↔ ioOf Z ∈ H p := by
  classical
  change decide (ioOf Z ∈ H p) = true ↔ ioOf Z ∈ H p
  exact decide_eq_true_iff

@[simp, grind =]
theorem trueInterventionOracle_eq_false_iff {V S P IO : Type*} {G : Digraph V}
    (ioOf : InterventionPlan G S → IO) (H : TargetFamily P IO)
    (Z : InterventionPlan G S) (p : P) :
    trueInterventionOracle ioOf H Z p = false ↔ ioOf Z ∉ H p := by
  classical
  change decide (ioOf Z ∈ H p) = false ↔ ioOf Z ∉ H p
  exact decide_eq_false_iff_not

/-- An intervention plan `Z` is a minimal-cardinality intervention achieving target class `Fp`
under the intervened I/O map `ioOf` if `ioOf Z ∈ Fp` and every `Z'` with `ioOf Z' ∈ Fp` satisfies
`Z.card ≤ Z'.card`. -/
def IsMinimalInterventionFor {V S IO : Type*} {G : Digraph V}
    (ioOf : InterventionPlan G S → IO) (Fp : Set IO) (Z : InterventionPlan G S) : Prop :=
  ioOf Z ∈ Fp ∧ ∀ Z' : InterventionPlan G S, ioOf Z' ∈ Fp → Z.card ≤ Z'.card

theorem isMinimalInterventionFor_def {V S IO : Type*} {G : Digraph V}
    (ioOf : InterventionPlan G S → IO) (Fp : Set IO) (Z : InterventionPlan G S) :
    IsMinimalInterventionFor ioOf Fp Z =
      (ioOf Z ∈ Fp ∧ ∀ Z' : InterventionPlan G S, ioOf Z' ∈ Fp → Z.card ≤ Z'.card) := by rfl

@[grind =]
theorem isMinimalInterventionFor_iff {V S IO : Type*} {G : Digraph V}
    (ioOf : InterventionPlan G S → IO) (Fp : Set IO) (Z : InterventionPlan G S) :
    IsMinimalInterventionFor ioOf Fp Z ↔
      ioOf Z ∈ Fp ∧ ∀ Z' : InterventionPlan G S, ioOf Z' ∈ Fp → Z.card ≤ Z'.card :=
  by rfl

/-- If the unintervened I/O relationship `ioOf ∅` already lies in `Fp`, then the empty intervention
plan `∅` is a minimal intervention for `Fp`. -/
theorem empty_isMinimalInterventionFor_of_mem {V S IO : Type*} {G : Digraph V}
    {ioOf : InterventionPlan G S → IO} {Fp : Set IO} (h : ioOf ∅ ∈ Fp) :
    IsMinimalInterventionFor ioOf Fp ∅ :=
  ⟨h, fun _ _ ↦ Nat.zero_le _⟩

/-- If the unintervened I/O relationship `ioOf ∅` lies in `Fp`, then any minimal intervention plan
for `Fp` has cardinality `0`. -/
theorem card_eq_zero_of_isMinimalInterventionFor_of_empty_mem {V S IO : Type*} {G : Digraph V}
    {ioOf : InterventionPlan G S → IO} {Fp : Set IO} {Z : InterventionPlan G S}
    (hmin : IsMinimalInterventionFor ioOf Fp Z) (h0 : ioOf ∅ ∈ Fp) :
    Z.card = 0 :=
  Nat.eq_zero_of_le_zero (hmin.2 ∅ h0)

end Papers.arxiv_2110_00889


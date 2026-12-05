module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sorin Stratulat, "E-Cyclist: Implementation
   of an Efficient Validation of FOLID Cyclic Induction Reasoning", arXiv:2109.03235,
   https://arxiv.org/abs/2109.03235, DOI: https://doi.org/10.4204/EPTCS.342.11. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2109_03235.TraceMultiset
public import Mathlib.Combinatorics.Digraph.Basic
public import CslibFrontier.Algorithms.Lean.DFS.SCC

import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Tactic.Linarith

/-!
# Cyclic Pre-Proofs, `rb`-Paths, SCC Decomposition, and E-Cyclist Soundness

This module formalizes cyclic pre-proofs as rooted finite-derivation digraphs with bud-companion
back-links, traces, progress points, the global trace condition, root-bud paths (`rb`-paths),
decomposition of infinite paths into non-singleton strongly connected components (via
`Cslib.Algorithms.Lean.DFS.sccs`), and the main soundness theorem of E-Cyclist
(`arXiv:2109.03235`, `main.tex:93-142`, `main.tex:161-167`, and `main.tex:474-495`).

## Main definitions

* `Papers.arxiv_2109_03235.CyclicPreProof`: a cyclic pre-proof digraph equipped with derivation
  edges, bud-companion induction function, sequent IAAs, and trace/progress step relations.
* `Papers.arxiv_2109_03235.CyclicPreProof.SatisfiesGlobalTraceCondition`: the Brotherston–Simpson
  global trace condition (`main.tex:107-118`).
* `Papers.arxiv_2109_03235.CyclicPreProof.IsRoot` and
  `Papers.arxiv_2109_03235.CyclicPreProof.IsNormalized`: root nodes and normalized tree-set
  pre-proofs (`main.tex:127-133`).
* `Papers.arxiv_2109_03235.RBPath`: a root-bud derivation path (`rb`-path) in a cyclic pre-proof.
* `Papers.arxiv_2109_03235.RBPath.IsValid` and
  `Papers.arxiv_2109_03235.RBPath.IsValidStrict`: local trace-based multiset validity of an
  `rb`-path (`main.tex:474-495`).

## Main results

* `Papers.arxiv_2109_03235.RBPath.inNonSingletonSCC_iff_sccs`: equivalence between
  `RBPath.InNonSingletonSCC` and membership in a component of size `≥ 2` returned by
  `Cslib.Algorithms.Lean.DFS.sccs`.
* `Papers.arxiv_2109_03235.CyclicPreProof.infinitePath_rbPath_decomp`: every infinite path
  eventually decomposes into a concatenation of `rb`-paths lying in non-singleton SCCs
  (`main.tex:131-133`).
* `Papers.arxiv_2109_03235.CyclicPreProof.globalTraceCondition_of_valid_scc_rbPaths`: E-Cyclist's
  soundness theorem — local trace-based multiset validity on every non-singleton-SCC `rb`-path
  implies the global trace condition (`main.tex:133-139`, `main.tex:474-495`, `main.tex:530-533`).
-/

public section

namespace Papers.arxiv_2109_03235

open Cslib.Algorithms.Lean.DFS

/-! ### Cyclic Pre-Proofs and Global Trace Condition -/

/-- A cyclic pre-proof (`main.tex:93-118`) represented as a rooted finite-derivation graph on
vertices `V` with inductive antecedent atoms `IAA`. Derivation edges (`children`) are acyclic
(well-founded), while cycles are introduced by the bud-companion induction function (`companion`).
-/
structure CyclicPreProof (V IAA : Type*) where
  /-- The root vertex of the pre-proof. -/
  root : V
  /-- Derivation premises (children) of each node. -/
  children : V → List V
  /-- Induction function mapping each bud to its unique companion (`none` on non-buds). -/
  companion : V → Option V
  /-- The root is not a bud. -/
  root_not_bud : companion root = none
  /-- Buds are terminal nodes of the derivation tree. -/
  bud_terminal : ∀ b c, companion b = some c → children b = []
  /-- Companions are non-bud nodes. -/
  companion_not_bud : ∀ b c, companion b = some c → companion c = none
  /-- Without back-links, every derivation path terminates (cycles come solely from back-links). -/
  derivation_wf : WellFounded (fun v u ↦ v ∈ children u)
  /-- Inductive antecedent atoms (IAAs) of the sequent labelling each node. -/
  iaas : V → List IAA
  /-- Every bud carries the same sequent IAAs as its companion. -/
  companion_iaas : ∀ b c, companion b = some c → iaas b = iaas c
  /-- Trace step relation along a derivation edge `u → v`. -/
  stepTrace : V → V → IAA → IAA → Prop
  /-- Progress-point step relation along a derivation edge `u → v`. -/
  stepProg : V → V → IAA → IAA → Prop
  /-- Every progress point is a trace step. -/
  stepProg_imp_stepTrace : ∀ u v a b, stepProg u v a b → stepTrace u v a b
  /-- Trace steps connect IAAs of the source sequent to IAAs of the target sequent. -/
  stepTrace_mem : ∀ u v a b, stepTrace u v a b → a ∈ iaas u ∧ b ∈ iaas v

namespace CyclicPreProof

variable {V IAA : Type*}

/-- Adjacency list of the pre-proof digraph: a bud links to its companion, and a non-bud links
to its derivation children. -/
def adj (P : CyclicPreProof V IAA) (u : V) : List V :=
  match P.companion u with
  | some c => [c]
  | none => P.children u

/-- The digraph associated to a cyclic pre-proof (`main.tex:102-103`). -/
def digraph (P : CyclicPreProof V IAA) : Digraph V :=
  ⟨fun u v ↦ Edge P.adj u v⟩

/-- Adjacency in `P.digraph` is definitionally `Edge P.adj`. -/
@[simp]
theorem digraph_adj_iff (P : CyclicPreProof V IAA) (u v : V) :
    P.digraph.Adj u v ↔ Edge P.adj u v :=
  Iff.rfl

/-- At a bud with companion `c`, the adjacency list is `[c]`. -/
theorem adj_eq_of_companion_some (P : CyclicPreProof V IAA) {b c : V}
    (h : P.companion b = some c) : P.adj b = [c] := by
  simp [adj, h]

/-- At a non-bud node, the adjacency list is its list of derivation children. -/
theorem adj_eq_of_companion_none (P : CyclicPreProof V IAA) {u : V}
    (h : P.companion u = none) : P.adj u = P.children u := by
  simp [adj, h]

/-- Every bud-companion pair is an edge in `P.adj`. -/
theorem edge_of_companion_some (P : CyclicPreProof V IAA) {b c : V}
    (h : P.companion b = some c) : Edge P.adj b c := by
  simp [Edge, adj, h]

/-- The only outgoing edge from a bud leads to its companion. -/
theorem edge_eq_of_companion_some (P : CyclicPreProof V IAA) {b c v : V}
    (h : P.companion b = some c) (he : Edge P.adj b v) : v = c := by
  simpa [Edge, adj, h] using he

/-- Every derivation edge `v ∈ P.children u` is an edge in `P.adj`. -/
theorem edge_of_mem_children (P : CyclicPreProof V IAA) {u v : V}
    (hv : v ∈ P.children u) : Edge P.adj u v := by
  cases hc : P.companion u with
  | none => simpa [Edge, adj, hc] using hv
  | some c =>
    have := P.bud_terminal u c hc
    simp [this] at hv

/-- Any node with at least one derivation child is not a bud. -/
theorem companion_eq_none_of_mem_children (P : CyclicPreProof V IAA) {u v : V}
    (hv : v ∈ P.children u) : P.companion u = none := by
  cases hc : P.companion u with
  | none => rfl
  | some c =>
    have := P.bud_terminal u c hc
    simp [this] at hv

/-- At a non-bud node, every outgoing edge in `P.adj` is a derivation child. -/
theorem mem_children_of_edge_companion_none (P : CyclicPreProof V IAA) {u v : V}
    (hc : P.companion u = none) (he : Edge P.adj u v) : v ∈ P.children u := by
  simpa [Edge, adj, hc] using he

/-- A trace step across an edge `u → v` of `P.digraph`: derivation edges use `P.stepTrace`,
while bud-companion back-links preserve each IAA identically. -/
def edgeTrace (P : CyclicPreProof V IAA) (u v : V) (a b : IAA) : Prop :=
  match P.companion u with
  | some c => c = v ∧ a ∈ P.iaas u ∧ a = b
  | none => v ∈ P.children u ∧ P.stepTrace u v a b

/-- A progress point across an edge `u → v` of `P.digraph` (only derivation steps progress). -/
def edgeProg (P : CyclicPreProof V IAA) (u v : V) (a b : IAA) : Prop :=
  P.companion u = none ∧ v ∈ P.children u ∧ P.stepProg u v a b

/-- Characterization of `edgeTrace` at a bud node. -/
theorem edgeTrace_of_companion_some_iff (P : CyclicPreProof V IAA) {u c v : V} {a b : IAA}
    (hc : P.companion u = some c) :
    P.edgeTrace u v a b ↔ c = v ∧ a ∈ P.iaas u ∧ a = b := by
  simp [edgeTrace, hc]

/-- Characterization of `edgeTrace` at a non-bud node. -/
theorem edgeTrace_of_companion_none_iff (P : CyclicPreProof V IAA) {u v : V} {a b : IAA}
    (hc : P.companion u = none) :
    P.edgeTrace u v a b ↔ v ∈ P.children u ∧ P.stepTrace u v a b := by
  simp [edgeTrace, hc]

/-- Characterization of `edgeProg`. -/
theorem edgeProg_iff (P : CyclicPreProof V IAA) {u v : V} {a b : IAA} :
    P.edgeProg u v a b ↔ P.companion u = none ∧ v ∈ P.children u ∧ P.stepProg u v a b :=
  Iff.rfl

/-- Every progressing edge step is a trace step. -/
theorem edgeProg_imp_edgeTrace (P : CyclicPreProof V IAA) {u v : V} {a b : IAA}
    (h : P.edgeProg u v a b) : P.edgeTrace u v a b := by
  obtain ⟨hc, hv, hp⟩ := h
  simp only [edgeTrace, hc]
  exact ⟨hv, P.stepProg_imp_stepTrace u v a b hp⟩

/-- Edge trace steps stay within the source and target sequent IAAs. -/
theorem edgeTrace_mem (P : CyclicPreProof V IAA) {u v : V} {a b : IAA}
    (h : P.edgeTrace u v a b) : a ∈ P.iaas u ∧ b ∈ P.iaas v := by
  cases hc : P.companion u with
  | some c =>
    simp only [edgeTrace, hc] at h
    obtain ⟨rfl, ha, rfl⟩ := h
    exact ⟨ha, P.companion_iaas u c hc ▸ ha⟩
  | none =>
    simp only [edgeTrace, hc] at h
    exact P.stepTrace_mem u v a b h.2

/-- An infinite path in the cyclic pre-proof digraph. -/
def IsInfinitePath (P : CyclicPreProof V IAA) (π : ℕ → V) : Prop :=
  ∀ n, P.digraph.Adj (π n) (π (n + 1))

/-- Characterization of `IsInfinitePath`. -/
theorem isInfinitePath_iff (P : CyclicPreProof V IAA) (π : ℕ → V) :
    P.IsInfinitePath π ↔ ∀ n, Edge P.adj (π n) (π (n + 1)) :=
  Iff.rfl

/-- A trace `τ` following the infinite path `π` starting from index `k₀`. -/
def IsTraceFrom (P : CyclicPreProof V IAA) (π : ℕ → V) (k₀ : ℕ) (τ : ℕ → IAA) : Prop :=
  (∀ n, τ n ∈ P.iaas (π (k₀ + n))) ∧
    ∀ n, P.edgeTrace (π (k₀ + n)) (π (k₀ + n + 1)) (τ n) (τ (n + 1))

/-- Characterization of `IsTraceFrom`. -/
theorem isTraceFrom_iff (P : CyclicPreProof V IAA) (π : ℕ → V) (k₀ : ℕ) (τ : ℕ → IAA) :
    P.IsTraceFrom π k₀ τ ↔
      (∀ n, τ n ∈ P.iaas (π (k₀ + n))) ∧
        ∀ n, P.edgeTrace (π (k₀ + n)) (π (k₀ + n + 1)) (τ n) (τ (n + 1)) :=
  Iff.rfl

/-- An infinitely progressing trace following `π` starting from index `k₀` (`main.tex:112-118`). -/
def IsInfinitelyProgressing (P : CyclicPreProof V IAA) (π : ℕ → V) (k₀ : ℕ) (τ : ℕ → IAA) :
    Prop :=
  P.IsTraceFrom π k₀ τ ∧
    ∀ N, ∃ n ≥ N, P.edgeProg (π (k₀ + n)) (π (k₀ + n + 1)) (τ n) (τ (n + 1))

/-- Characterization of `IsInfinitelyProgressing`. -/
theorem isInfinitelyProgressing_iff (P : CyclicPreProof V IAA) (π : ℕ → V) (k₀ : ℕ)
    (τ : ℕ → IAA) :
    P.IsInfinitelyProgressing π k₀ τ ↔
      P.IsTraceFrom π k₀ τ ∧
        ∀ N, ∃ n ≥ N, P.edgeProg (π (k₀ + n)) (π (k₀ + n + 1)) (τ n) (τ (n + 1)) :=
  Iff.rfl

/-- The **global trace condition** (`main.tex:107-118`): every infinite path in the pre-proof
admits an infinitely progressing trace starting from some point. -/
def SatisfiesGlobalTraceCondition (P : CyclicPreProof V IAA) : Prop :=
  ∀ π, P.IsInfinitePath π → ∃ k₀ τ, P.IsInfinitelyProgressing π k₀ τ

/-- Characterization of `SatisfiesGlobalTraceCondition`. -/
theorem satisfiesGlobalTraceCondition_iff (P : CyclicPreProof V IAA) :
    P.SatisfiesGlobalTraceCondition ↔
      ∀ π, P.IsInfinitePath π → ∃ k₀ τ, P.IsInfinitelyProgressing π k₀ τ :=
  Iff.rfl

/-! ### Roots, Normalized Pre-Proofs, and Derivation Chains -/

/-- The roots of the normalized tree-set digraph $\mathcal{P}$: the root of the pre-proof together
with all companions (`main.tex:130-131`). -/
def IsRoot (P : CyclicPreProof V IAA) (v : V) : Prop :=
  v = P.root ∨ ∃ b, P.companion b = some v

/-- Characterization of `IsRoot`. -/
theorem isRoot_iff (P : CyclicPreProof V IAA) (v : V) :
    P.IsRoot v ↔ v = P.root ∨ ∃ b, P.companion b = some v :=
  Iff.rfl

/-- No root is a bud. -/
theorem IsRoot.companion_eq_none (P : CyclicPreProof V IAA) {v : V} (hv : P.IsRoot v) :
    P.companion v = none := by
  rcases hv with rfl | ⟨b, hb⟩
  · exact P.root_not_bud
  · exact P.companion_not_bud b v hb

/-- A cyclic pre-proof is **normalized** (`main.tex:127-131`, `main.tex:447`) when no derivation
edge enters a root (equivalently, every companion is the root of its own derivation tree). -/
def IsNormalized (P : CyclicPreProof V IAA) : Prop :=
  ∀ u v, v ∈ P.children u → ¬ P.IsRoot v

/-- Characterization of `IsNormalized`. -/
theorem isNormalized_iff (P : CyclicPreProof V IAA) :
    P.IsNormalized ↔ ∀ u v, v ∈ P.children u → ¬ P.IsRoot v :=
  Iff.rfl

/-- A chain of derivation edges along a nonempty list of vertices. -/
def IsDerivChain (P : CyclicPreProof V IAA) : List V → Prop
  | [] => False
  | [_] => True
  | u :: v :: rest => v ∈ P.children u ∧ IsDerivChain P (v :: rest)

/-- Singleton derivation chain holds trivially. -/
@[simp]
theorem isDerivChain_singleton (P : CyclicPreProof V IAA) (u : V) :
    P.IsDerivChain [u] :=
  trivial

/-- Recursive characterization of `IsDerivChain` on a path of length at least 2. -/
theorem isDerivChain_cons_cons_iff (P : CyclicPreProof V IAA) (u v : V) (rest : List V) :
    P.IsDerivChain (u :: v :: rest) ↔ v ∈ P.children u ∧ P.IsDerivChain (v :: rest) :=
  Iff.rfl

/-- Existence of a trace along a list of derivation vertices from `a` to `b`. -/
def HasChainTrace (P : CyclicPreProof V IAA) : List V → IAA → IAA → Prop
  | [], _, _ => False
  | [u], a, b => a ∈ P.iaas u ∧ a = b
  | u :: v :: rest, a, b => ∃ c, P.stepTrace u v a c ∧ HasChainTrace P (v :: rest) c b

/-- No trace exists along an empty vertex list. -/
@[simp]
theorem not_hasChainTrace_nil (P : CyclicPreProof V IAA) (a b : IAA) :
    ¬ P.HasChainTrace [] a b :=
  id

/-- Characterization of `HasChainTrace` on a singleton path. -/
theorem hasChainTrace_singleton_iff (P : CyclicPreProof V IAA) (u : V) (a b : IAA) :
    P.HasChainTrace [u] a b ↔ a ∈ P.iaas u ∧ a = b :=
  Iff.rfl

/-- Characterization of `HasChainTrace` on a path of length at least 2. -/
theorem hasChainTrace_cons_cons_iff (P : CyclicPreProof V IAA) (u v : V) (rest : List V)
    (a b : IAA) :
    P.HasChainTrace (u :: v :: rest) a b ↔
      ∃ c, P.stepTrace u v a c ∧ P.HasChainTrace (v :: rest) c b :=
  Iff.rfl

/-- Existence of a strictly non-progressing trace along a list of derivation vertices. -/
def HasChainNonProgTrace (P : CyclicPreProof V IAA) : List V → IAA → IAA → Prop
  | [], _, _ => False
  | [u], a, b => a ∈ P.iaas u ∧ a = b
  | u :: v :: rest, a, b =>
    ∃ c, P.stepTrace u v a c ∧ ¬ P.stepProg u v a c ∧ HasChainNonProgTrace P (v :: rest) c b

/-- Characterization of `HasChainNonProgTrace` on a singleton path. -/
theorem hasChainNonProgTrace_singleton_iff (P : CyclicPreProof V IAA) (u : V) (a b : IAA) :
    P.HasChainNonProgTrace [u] a b ↔ a ∈ P.iaas u ∧ a = b :=
  Iff.rfl

/-- Characterization of `HasChainNonProgTrace` on a path of length at least 2. -/
theorem hasChainNonProgTrace_cons_cons_iff (P : CyclicPreProof V IAA) (u v : V) (rest : List V)
    (a b : IAA) :
    P.HasChainNonProgTrace (u :: v :: rest) a b ↔
      ∃ c, P.stepTrace u v a c ∧ ¬ P.stepProg u v a c ∧ P.HasChainNonProgTrace (v :: rest) c b :=
  Iff.rfl

/-- Existence of a progressing trace (containing at least one progress point) along a list of
derivation vertices. -/
def HasChainProgTrace (P : CyclicPreProof V IAA) : List V → IAA → IAA → Prop
  | [], _, _ => False
  | [_], _, _ => False
  | u :: v :: rest, a, b =>
    ∃ c, (P.stepProg u v a c ∧ HasChainTrace P (v :: rest) c b) ∨
      (P.stepTrace u v a c ∧ HasChainProgTrace P (v :: rest) c b)

/-- No singleton derivation path has a progressing trace. -/
@[simp]
theorem not_hasChainProgTrace_singleton (P : CyclicPreProof V IAA) (u : V) (a b : IAA) :
    ¬ P.HasChainProgTrace [u] a b :=
  id

/-- Characterization of `HasChainProgTrace` on a path of length at least 2. -/
theorem hasChainProgTrace_cons_cons_iff (P : CyclicPreProof V IAA) (u v : V) (rest : List V)
    (a b : IAA) :
    P.HasChainProgTrace (u :: v :: rest) a b ↔
      ∃ c, (P.stepProg u v a c ∧ P.HasChainTrace (v :: rest) c b) ∨
        (P.stepTrace u v a c ∧ P.HasChainProgTrace (v :: rest) c b) :=
  Iff.rfl

/-- Every strictly non-progressing chain trace is a chain trace. -/
theorem HasChainNonProgTrace.to_trace (P : CyclicPreProof V IAA) :
    ∀ {vs : List V} {a b : IAA}, P.HasChainNonProgTrace vs a b → P.HasChainTrace vs a b
  | [], _, _, h => h
  | [_], _, _, h => h
  | _ :: _ :: _, _, _, ⟨c, htr, _, hrest⟩ => ⟨c, htr, hrest.to_trace⟩

/-- Every progressing chain trace is a chain trace. -/
theorem HasChainProgTrace.to_trace (P : CyclicPreProof V IAA) :
    ∀ {vs : List V} {a b : IAA}, P.HasChainProgTrace vs a b → P.HasChainTrace vs a b
  | [], _, _, h => h
  | [_], _, _, h => False.elim h
  | _ :: _ :: _, _, _, ⟨c, Or.inl ⟨hp, hrest⟩⟩ =>
    ⟨c, P.stepProg_imp_stepTrace _ _ _ _ hp, hrest⟩
  | _ :: _ :: _, _, _, ⟨c, Or.inr ⟨htr, hrest⟩⟩ => ⟨c, htr, hrest.to_trace⟩

/-- A derivation chain gives reachability from its start vertex to its last vertex in `P.adj`. -/
theorem IsDerivChain.reflTransGen (P : CyclicPreProof V IAA) :
    ∀ {u : V} {tail : List V} (hne : tail ≠ []),
      P.IsDerivChain (u :: tail) →
      Relation.ReflTransGen (Edge P.adj) u (tail.getLast hne)
  | _, [], hne, _ => absurd rfl hne
  | _, [_], _, ⟨hv, _⟩ => Relation.ReflTransGen.single (P.edge_of_mem_children hv)
  | _, _ :: w :: rest, _, ⟨hv, hrest⟩ =>
    Relation.ReflTransGen.head (P.edge_of_mem_children hv)
      (IsDerivChain.reflTransGen P (List.cons_ne_nil w rest) hrest)

/-- Extract an indexed IAA sequence along `vs` witnessing `HasChainTrace P vs a b`. -/
private theorem exists_indexed_trace_of_hasChainTrace (P : CyclicPreProof V IAA) :
    ∀ {vs : List V} {a b : IAA},
      P.HasChainTrace vs a b →
      ∃ τ : ℕ → IAA,
        τ 0 = a ∧
        τ (vs.length - 1) = b ∧
        (∀ i (hi : i < vs.length), τ i ∈ P.iaas (vs[i]'hi)) ∧
        (∀ i (hi : i + 1 < vs.length),
          P.stepTrace (vs[i]'(by omega)) (vs[i + 1]'hi) (τ i) (τ (i + 1)))
  | [], _, _, h => False.elim h
  | [_], a, _, ⟨ha, hab⟩ => by
    refine ⟨fun _ ↦ a, rfl, hab, ?_, ?_⟩
    · intro i hi
      have hi0 : i = 0 := by simp at hi; omega
      subst hi0; exact ha
    · intro i hi; simp at hi
  | u :: v :: rest, a, _, ⟨c, htr, hrest⟩ => by
    obtain ⟨τ', hτ'0, hτ'last, hτ'mem, hτ'step⟩ :=
      exists_indexed_trace_of_hasChainTrace P hrest
    refine ⟨fun i ↦ match i with | 0 => a | j + 1 => τ' j, rfl, ?_, ?_, ?_⟩
    · simpa using hτ'last
    · intro i hi
      cases i with
      | zero => exact (P.stepTrace_mem u v a c htr).1
      | succ j => exact hτ'mem j (by simpa using hi)
    · intro i hi
      cases i with
      | zero => simpa [hτ'0] using htr
      | succ j => exact hτ'step j (by simpa using hi)

/-- Extract an indexed IAA sequence along `vs` witnessing `HasChainProgTrace P vs a b`,
including an explicit progress step index `j < vs.length - 1`. -/
private theorem exists_indexed_prog_of_hasChainProgTrace (P : CyclicPreProof V IAA) :
    ∀ {vs : List V} {a b : IAA},
      P.HasChainProgTrace vs a b →
      ∃ τ : ℕ → IAA,
        τ 0 = a ∧
        τ (vs.length - 1) = b ∧
        (∀ i (hi : i < vs.length), τ i ∈ P.iaas (vs[i]'hi)) ∧
        (∀ i (hi : i + 1 < vs.length),
          P.stepTrace (vs[i]'(by omega)) (vs[i + 1]'hi) (τ i) (τ (i + 1))) ∧
        (∃ (j : ℕ) (hj : j + 1 < vs.length),
          P.stepProg (vs[j]'(by omega)) (vs[j + 1]'hj) (τ j) (τ (j + 1)))
  | [], _, _, h => False.elim h
  | [_], _, _, h => False.elim h
  | u :: v :: rest, a, _, ⟨c, Or.inl ⟨hpr, hrest⟩⟩ => by
    obtain ⟨τ', hτ'0, hτ'last, hτ'mem, hτ'step⟩ :=
      exists_indexed_trace_of_hasChainTrace P hrest
    refine ⟨fun i ↦ match i with | 0 => a | j + 1 => τ' j, rfl, ?_, ?_, ?_, ?_⟩
    · simpa using hτ'last
    · intro i hi
      cases i with
      | zero => exact (P.stepTrace_mem u v a c (P.stepProg_imp_stepTrace _ _ _ _ hpr)).1
      | succ j => exact hτ'mem j (by simpa using hi)
    · intro i hi
      cases i with
      | zero => simpa [hτ'0] using P.stepProg_imp_stepTrace _ _ _ _ hpr
      | succ j => exact hτ'step j (by simpa using hi)
    · refine ⟨0, by simp, ?_⟩
      simpa [hτ'0] using hpr
  | u :: v :: rest, a, _, ⟨c, Or.inr ⟨htr, hrest⟩⟩ => by
    obtain ⟨τ', hτ'0, hτ'last, hτ'mem, hτ'step, ⟨j, hj, hjpr⟩⟩ :=
      exists_indexed_prog_of_hasChainProgTrace P hrest
    refine ⟨fun i ↦ match i with | 0 => a | k + 1 => τ' k, rfl, ?_, ?_, ?_, ?_⟩
    · simpa using hτ'last
    · intro i hi
      cases i with
      | zero => exact (P.stepTrace_mem u v a c htr).1
      | succ k => exact hτ'mem k (by simpa using hi)
    · intro i hi
      cases i with
      | zero => simpa [hτ'0] using htr
      | succ k => exact hτ'step k (by simpa using hi)
    · exact ⟨j + 1, by simpa using hj, hjpr⟩

end CyclicPreProof

/-! ### Root-Bud Paths (`rb`-Paths) and Strongly Connected Components -/

/-- A root-bud path (`rb`-path) in a cyclic pre-proof `P` (`main.tex:131-136`): a nonempty
derivation path `start :: tail` from a root `start` to a bud `tail.getLast _` whose companion
is `target`. -/
@[ext]
structure RBPath {V IAA : Type*} (P : CyclicPreProof V IAA) where
  /-- The starting root of the `rb`-path. -/
  start : V
  /-- Proof that `start` is a root of `P`. -/
  start_root : P.IsRoot start
  /-- The non-empty sequence of vertices after `start`, ending at the bud. -/
  tail : List V
  /-- Every `rb`-path traverses at least one derivation edge. -/
  tail_ne_nil : tail ≠ []
  /-- Successive vertices in `start :: tail` are linked by derivation edges. -/
  isChain : P.IsDerivChain (start :: tail)
  /-- The companion root attached to the terminal bud. -/
  target : V
  /-- The terminal vertex of `tail` is a bud whose companion is `target`. -/
  bud_comp : P.companion (tail.getLast tail_ne_nil) = some target

namespace RBPath

variable {V IAA : Type*} {P : CyclicPreProof V IAA}

/-- The terminal bud vertex of an `rb`-path. -/
def bud (p : RBPath P) : V :=
  p.tail.getLast p.tail_ne_nil

/-- The full list of derivation vertices along an `rb`-path, from `p.start` to `p.bud`. -/
def vertices (p : RBPath P) : List V :=
  p.start :: p.tail

/-- Projection equation for `RBPath.bud`. -/
theorem bud_eq (p : RBPath P) : p.bud = p.tail.getLast p.tail_ne_nil := by
  rfl

/-- Projection equation for `RBPath.vertices`. -/
theorem vertices_eq (p : RBPath P) : p.vertices = p.start :: p.tail := by
  rfl

/-- The target companion of an `rb`-path is always a root of `P`. -/
theorem target_root (p : RBPath P) : P.IsRoot p.target :=
  Or.inr ⟨p.bud, p.bud_comp⟩

/-- The starting root of an `rb`-path is distinct from its terminal bud. -/
theorem start_ne_bud (p : RBPath P) : p.start ≠ p.bud := by
  intro h
  have h1 : P.companion p.start = none := p.start_root.companion_eq_none P
  have h2 : P.companion p.bud = some p.target := p.bud_comp
  rw [h, h2] at h1
  cases h1

/-- Every vertex in `p.tail` of an `rb`-path in a normalized pre-proof is a non-root. -/
theorem not_isRoot_of_mem_tail (hnorm : P.IsNormalized) (p : RBPath P) :
    ∀ v ∈ p.tail, ¬ P.IsRoot v := by
  have aux : ∀ (u : V) (l : List V), P.IsDerivChain (u :: l) → ∀ v ∈ l, ¬ P.IsRoot v := by
    intro u l
    induction l generalizing u with
    | nil => intro _ v hv; cases hv
    | cons w rest ih =>
      intro hch v hv
      rcases List.mem_cons.mp hv with rfl | hv'
      · exact hnorm u v hch.1
      · exact ih w hch.2 v hv'
  exact aux p.start p.tail p.isChain

/-- Existence of any trace along `p` from IAA `a` of `S(p.start)` to IAA `b` of `S(p.bud)`. -/
def HasTrace (p : RBPath P) (a b : IAA) : Prop :=
  P.HasChainTrace p.vertices a b

/-- Characterization of `RBPath.HasTrace`. -/
theorem hasTrace_iff (p : RBPath P) (a b : IAA) :
    p.HasTrace a b ↔ P.HasChainTrace (p.start :: p.tail) a b :=
  Iff.rfl

/-- Existence of a strictly non-progressing trace along `p` from `a` to `b`. -/
def HasNonProgTrace (p : RBPath P) (a b : IAA) : Prop :=
  P.HasChainNonProgTrace p.vertices a b

/-- Characterization of `RBPath.HasNonProgTrace`. -/
theorem hasNonProgTrace_iff (p : RBPath P) (a b : IAA) :
    p.HasNonProgTrace a b ↔ P.HasChainNonProgTrace (p.start :: p.tail) a b :=
  Iff.rfl

/-- Existence of a progressing trace along `p` from `a` to `b`. -/
def HasProgTrace (p : RBPath P) (a b : IAA) : Prop :=
  P.HasChainProgTrace p.vertices a b

/-- Characterization of `RBPath.HasProgTrace`. -/
theorem hasProgTrace_iff (p : RBPath P) (a b : IAA) :
    p.HasProgTrace a b ↔ P.HasChainProgTrace (p.start :: p.tail) a b :=
  Iff.rfl

/-- Every strictly non-progressing trace along `p` is a trace along `p`. -/
theorem HasNonProgTrace.to_hasTrace {p : RBPath P} {a b : IAA}
    (h : p.HasNonProgTrace a b) : p.HasTrace a b :=
  CyclicPreProof.HasChainNonProgTrace.to_trace P h

/-- Every progressing trace along `p` is a trace along `p`. -/
theorem HasProgTrace.to_hasTrace {p : RBPath P} {a b : IAA}
    (h : p.HasProgTrace a b) : p.HasTrace a b :=
  CyclicPreProof.HasChainProgTrace.to_trace P h

/-- Local trace-based multiset validity of an `rb`-path `p` with respect to root measure `M`
(`main.tex:474-495`): `M p.target` is smaller than `M p.start` under `TraceMultisetLT`. -/
def IsValid (M : V → Multiset IAA) (p : RBPath P) : Prop :=
  TraceMultisetLT p.HasTrace p.HasProgTrace (M p.target) (M p.start)

/-- Characterization of `RBPath.IsValid`. -/
theorem isValid_iff (M : V → Multiset IAA) (p : RBPath P) :
    p.IsValid M ↔ TraceMultisetLT p.HasTrace p.HasProgTrace (M p.target) (M p.start) :=
  Iff.rfl

/-- Strict local validity requiring pairwise-deleted pairs to be strictly non-progressing traces
(`main.tex:490-494`). -/
def IsValidStrict (M : V → Multiset IAA) (p : RBPath P) : Prop :=
  TraceMultisetLT p.HasNonProgTrace p.HasProgTrace (M p.target) (M p.start)

/-- Characterization of `RBPath.IsValidStrict`. -/
theorem isValidStrict_iff (M : V → Multiset IAA) (p : RBPath P) :
    p.IsValidStrict M ↔ TraceMultisetLT p.HasNonProgTrace p.HasProgTrace (M p.target) (M p.start) :=
  Iff.rfl

/-- Strict local validity implies local validity. -/
theorem IsValidStrict.to_isValid {M : V → Multiset IAA} {p : RBPath P}
    (h : p.IsValidStrict M) : p.IsValid M :=
  h.mono_rel (fun _ _ ↦ HasNonProgTrace.to_hasTrace) (fun _ _ h' ↦ h')

/-- An `rb`-path belongs to a **non-singleton SCC** of `P` when its start root and bud are
mutually reachable (and distinct, which holds automatically by `start_ne_bud`). -/
def InNonSingletonSCC (p : RBPath P) : Prop :=
  StronglyConnected P.adj p.start p.bud

/-- Characterization of `RBPath.InNonSingletonSCC`. -/
theorem inNonSingletonSCC_iff (p : RBPath P) :
    p.InNonSingletonSCC ↔ StronglyConnected P.adj p.start p.bud :=
  Iff.rfl

/-- `p` lies in a non-singleton SCC iff `p.start` and `p.target` are strongly connected. -/
theorem inNonSingletonSCC_iff_sc_target (p : RBPath P) :
    p.InNonSingletonSCC ↔ StronglyConnected P.adj p.start p.target := by
  have hsb : Relation.ReflTransGen (Edge P.adj) p.start p.bud :=
    p.isChain.reflTransGen P p.tail_ne_nil
  have hbt : Edge P.adj p.bud p.target := P.edge_of_companion_some p.bud_comp
  constructor
  · intro h
    refine ⟨hsb.tail hbt, ?_⟩
    rcases Relation.ReflTransGen.cases_head h.2 with heq | ⟨w, hbw, hws⟩
    · exact False.elim (p.start_ne_bud heq.symm)
    · have hwt : w = p.target := P.edge_eq_of_companion_some p.bud_comp hbw
      exact hwt ▸ hws
  · intro h
    exact ⟨hsb, Relation.ReflTransGen.head hbt h.2⟩

/-- Equivalence between `RBPath.InNonSingletonSCC` and membership in a strongly connected
component of size `≥ 2` returned by `Cslib.Algorithms.Lean.DFS.sccs`. -/
theorem inNonSingletonSCC_iff_sccs [DecidableEq V] [Finite V]
    {vs : List V} (hvs : ∀ v, v ∈ vs) (p : RBPath P) :
    p.InNonSingletonSCC ↔
      ∃ c ∈ sccs P.adj vs, 2 ≤ c.length ∧ p.start ∈ c ∧ p.bud ∈ c := by
  let _ : Fintype V := Fintype.ofFinite V
  have hcond : IsSCCCondensation P.adj (sccs P.adj vs) := isSCCCondensation_sccs hvs
  constructor
  · intro hsc
    obtain ⟨c, hc_mem, hs, hb⟩ := (hcond.same_comp_iff p.start p.bud).mpr hsc
    refine ⟨c, hc_mem, ?_, hs, hb⟩
    cases c with
    | nil => exact False.elim (hcond.ne_nil [] hc_mem rfl)
    | cons x rest =>
      cases rest with
      | nil =>
        have hx1 : p.start = x := by simpa using hs
        have hx2 : p.bud = x := by simpa using hb
        exact False.elim (p.start_ne_bud (hx1.trans hx2.symm))
      | cons _ _ => simp
  · rintro ⟨c, hc_mem, _, hs, hb⟩
    exact (hcond.same_comp_iff p.start p.bud).mp ⟨c, hc_mem, hs, hb⟩

end RBPath

/-! ### Infinite-Path Decomposition and Main E-Cyclist Soundness Theorem -/

namespace CyclicPreProof

variable {V IAA : Type*}

/-- Every bounded monotone sequence `ℕ → ℕ` is eventually constant. -/
private theorem exists_eventually_const_of_monotone_bdd {g : ℕ → ℕ}
    (hmono : Monotone g) (M : ℕ) (hbdd : ∀ n, g n ≤ M) :
    ∃ N, ∀ n ≥ N, g n = g N := by
  classical
  have hex : ∃ m, ∀ n, g n ≤ m := ⟨M, hbdd⟩
  let m₀ := Nat.find hex
  have hm₀_ub : ∀ n, g n ≤ m₀ := Nat.find_spec hex
  cases hm : Nat.find hex with
  | zero =>
    refine ⟨0, fun n _ ↦ ?_⟩
    have h1 : g n ≤ 0 := hm ▸ hm₀_ub n
    have h2 : g 0 ≤ 0 := hm ▸ hm₀_ub 0
    omega
  | succ m =>
    have hlt : m < Nat.find hex := by rw [hm]; exact Nat.lt_succ_self m
    have hnot := Nat.find_min hex hlt
    push Not at hnot
    obtain ⟨N, hN⟩ := hnot
    have hN_eq : g N = m + 1 := by
      have hub : g N ≤ m + 1 := hm ▸ hm₀_ub N
      omega
    refine ⟨N, fun n hn ↦ ?_⟩
    have hge : g N ≤ g n := hmono hn
    have hle : g n ≤ m + 1 := hm ▸ hm₀_ub n
    omega

/-- No infinite downward chain exists for a well-founded relation. -/
private theorem not_infinite_descending {α : Type*} {r : α → α → Prop} (hwf : WellFounded r)
    (f : ℕ → α) (hf : ∀ n, r (f (n + 1)) (f n)) : False := by
  have aux : ∀ x, Acc r x → ∀ g : ℕ → α, g 0 = x → (∀ n, r (g (n + 1)) (g n)) → False := by
    intro x hacc
    induction hacc with
    | intro x _ ih =>
      intro g hg0 hg
      exact ih (g 1) (hg0 ▸ hg 0) (fun n ↦ g (n + 1)) rfl (fun n ↦ hg (n + 1))
  exact aux (f 0) (hwf.apply (f 0)) f rfl hf

/-- Every infinite path in a cyclic pre-proof visits a bud at or after any index `n`. -/
private theorem exists_bud_ge (P : CyclicPreProof V IAA) {π : ℕ → V} (hπ : P.IsInfinitePath π)
    (n : ℕ) : ∃ k ≥ n, (P.companion (π k)).isSome := by
  by_contra hno
  push Not at hno
  have hnone : ∀ k ≥ n, P.companion (π k) = none := fun k hk ↦ by
    cases hc : P.companion (π k) with
    | none => rfl
    | some c =>
      have := hno k hk
      simp [hc] at this
  apply not_infinite_descending P.derivation_wf (fun m ↦ π (n + m))
  intro m
  have hedge : Edge P.adj (π (n + m)) (π (n + m + 1)) := hπ (n + m)
  have hc := hnone (n + m) (Nat.le_add_right n m)
  simpa [Edge, adj, hc, Nat.add_assoc] using hedge

/-- Build a finite derivation chain from a contiguous segment of `π` containing no buds before
the last vertex. -/
private theorem isDerivChain_of_segment (P : CyclicPreProof V IAA) {π : ℕ → V}
    (hπ : P.IsInfinitePath π) :
    ∀ (d a : ℕ),
      (∀ j < d, P.companion (π (a + j)) = none) →
      P.IsDerivChain (List.ofFn (fun i : Fin (d + 1) ↦ π (a + i.1)))
  | 0, _, _ => trivial
  | d + 1, a, hnone => by
    have h0 : P.companion (π a) = none := by simpa using hnone 0 (Nat.succ_pos d)
    have hedge : Edge P.adj (π a) (π (a + 1)) := hπ a
    have hchild : π (a + 1) ∈ P.children (π a) := by simpa [Edge, adj, h0] using hedge
    have htail := isDerivChain_of_segment P hπ d (a + 1) (fun j hj ↦ by
      have := hnone (j + 1) (Nat.succ_lt_succ hj)
      simpa [Nat.add_assoc, Nat.add_comm 1 j] using this)
    have hcons :
        List.ofFn (fun i : Fin (d + 2) ↦ π (a + i.1)) =
          π a :: List.ofFn (fun i : Fin (d + 1) ↦ π (a + 1 + i.1)) := by
      rw [List.ofFn_succ]
      simp [Nat.add_assoc, Nat.add_comm 1]
    rw [hcons]
    have htail_cons :
        List.ofFn (fun i : Fin (d + 1) ↦ π (a + 1 + i.1)) =
          π (a + 1) :: List.ofFn (fun i : Fin d ↦ π (a + 1 + (i.1 + 1))) := by
      rw [List.ofFn_succ]
      simp
    rw [htail_cons] at htail ⊢
    exact ⟨hchild, htail⟩

/-- **Infinite-Path `rb`-Path Decomposition** (`main.tex:131-133`):
In any finite cyclic pre-proof `P`, every infinite path `π` has a starting index `idx 0` from
which `π` decomposes as an infinite concatenation of `rb`-paths `ps : ℕ → RBPath P`, each lying
in a non-singleton SCC of `P`. -/
theorem infinitePath_rbPath_decomp [Finite V] (P : CyclicPreProof V IAA) {π : ℕ → V}
    (hπ : P.IsInfinitePath π) :
    ∃ (ps : ℕ → RBPath P) (idx : ℕ → ℕ),
      (∀ i, (ps i).InNonSingletonSCC) ∧
      (∀ i, (ps i).target = (ps (i + 1)).start) ∧
      (∀ i, idx (i + 1) = idx i + (ps i).vertices.length) ∧
      (∀ i (j : ℕ) (hj : j < (ps i).vertices.length),
        π (idx i + j) = (ps i).vertices[j]'hj) := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  -- Step 1: Enumerate consecutive bud visits along `π`.
  let budIdx : ℕ → ℕ :=
    Nat.rec (Nat.find (P.exists_bud_ge hπ 0))
      (fun _ prev ↦ Nat.find (P.exists_bud_ge hπ (prev + 1)))
  have hbud_isSome : ∀ i, (P.companion (π (budIdx i))).isSome := by
    intro i
    cases i with
    | zero => exact (Nat.find_spec (P.exists_bud_ge hπ 0)).2
    | succ i => exact (Nat.find_spec (P.exists_bud_ge hπ (budIdx i + 1))).2
  have hbud_next_ge : ∀ i, budIdx i + 1 ≤ budIdx (i + 1) := fun i ↦
    (Nat.find_spec (P.exists_bud_ge hπ (budIdx i + 1))).1
  have hbud_next_root : ∀ i, P.IsRoot (π (budIdx i + 1)) := by
    intro i
    obtain ⟨c, hc⟩ := Option.isSome_iff_exists.mp (hbud_isSome i)
    have hnext : π (budIdx i + 1) = c := P.edge_eq_of_companion_some hc (hπ (budIdx i))
    exact Or.inr ⟨π (budIdx i), hnext ▸ hc⟩
  have hbud_strict : ∀ i, budIdx i + 1 < budIdx (i + 1) := by
    intro i
    have hle := hbud_next_ge i
    have hne : budIdx i + 1 ≠ budIdx (i + 1) := by
      intro heq
      have h1 : P.companion (π (budIdx i + 1)) = none :=
        (hbud_next_root i).companion_eq_none P
      have h2 := hbud_isSome (i + 1)
      rw [← heq, h1] at h2
      simp at h2
    omega
  have hbud_none_between : ∀ i k, budIdx i + 1 ≤ k → k < budIdx (i + 1) →
      P.companion (π k) = none := by
    intro i k h1 h2
    have hmin := Nat.find_min (P.exists_bud_ge hπ (budIdx i + 1)) h2
    cases hc : P.companion (π k) with
    | none => rfl
    | some c => exact False.elim (hmin ⟨h1, by simp [hc]⟩)
  -- Step 2: Assemble the raw `rb`-path between consecutive buds.
  let rawRB : ℕ → RBPath P := fun i ↦
    let a := budIdx i + 1
    let d := budIdx (i + 1) - a
    have hd_pos : 0 < d := by have := hbud_strict i; omega
    let tailList : List V := List.ofFn (fun j : Fin d ↦ π (a + (j.1 + 1)))
    have htail_ne : tailList ≠ [] := by
      intro h0
      have hlen : tailList.length = 0 := by simp [h0]
      simp only [tailList, List.length_ofFn] at hlen
      omega
    have hverts_eq : π a :: tailList = List.ofFn (fun j : Fin (d + 1) ↦ π (a + j.1)) := by
      rw [List.ofFn_succ]
      simp [tailList]
    have hchain : P.IsDerivChain (π a :: tailList) := by
      rw [hverts_eq]
      exact P.isDerivChain_of_segment hπ d a (fun j hj ↦
        hbud_none_between i (a + j) (by omega) (by omega))
    have hlast : tailList.getLast htail_ne = π (budIdx (i + 1)) := by
      rw [List.getLast_eq_getElem]
      have h1 : tailList[tailList.length - 1]'(by simp [tailList]; omega) =
          π (a + ((d - 1) + 1)) := by
        simp [tailList]
      rw [h1]
      congr 1
      omega
    have hc_some := Option.isSome_iff_exists.mp (hbud_isSome (i + 1))
    { start := π a
      start_root := hbud_next_root i
      tail := tailList
      tail_ne_nil := htail_ne
      isChain := hchain
      target := Classical.choose hc_some
      bud_comp := by simpa [hlast] using Classical.choose_spec hc_some }
  have hraw_target : ∀ i, (rawRB i).target = (rawRB (i + 1)).start := by
    intro i
    have hcomp : P.companion (π (budIdx (i + 1))) = some (rawRB i).target := by
      dsimp only [rawRB]
      exact Classical.choose_spec (Option.isSome_iff_exists.mp (hbud_isSome (i + 1)))
    exact (P.edge_eq_of_companion_some hcomp (hπ (budIdx (i + 1)))).symm
  have hraw_len : ∀ i, (rawRB i).vertices.length = budIdx (i + 1) - budIdx i := by
    intro i
    have hs := hbud_strict i
    simp only [RBPath.vertices, rawRB, List.length_cons, List.length_ofFn]
    omega
  have hraw_get : ∀ i (j : ℕ) (hj : j < (rawRB i).vertices.length),
      π (budIdx i + 1 + j) = (rawRB i).vertices[j]'hj := by
    intro i j hj
    cases j with
    | zero => rfl
    | succ j =>
      simp only [RBPath.vertices, rawRB, List.getElem_cons_succ, List.getElem_ofFn]
  -- Step 3: Use `Cslib.Algorithms.Lean.DFS.sccs` to stabilize into a single non-singleton SCC.
  let vs : List V := Finset.univ.toList
  have hvs : ∀ v : V, v ∈ vs := fun v ↦ Finset.mem_toList.mpr (Finset.mem_univ v)
  let comps := sccs P.adj vs
  have hcond : IsSCCCondensation P.adj comps := isSCCCondensation_sccs hvs
  let g : ℕ → ℕ := fun n ↦ indexComponents comps (π n)
  have hg_mono : Monotone g := monotone_nat_of_le_succ fun n ↦
    hcond.indexComponents_le_of_edge (hπ n)
  have hg_bdd : ∀ n, g n ≤ comps.length := fun n ↦ Nat.le_of_lt (hcond.indexComponents_lt (π n))
  obtain ⟨N₀, hN₀⟩ := exists_eventually_const_of_monotone_bdd hg_mono comps.length hg_bdd
  have hbud_ge_id : ∀ i, i ≤ budIdx i :=
    (strictMono_nat_of_lt_succ fun i ↦ by have := hbud_strict i; omega).id_le
  -- Shift by `N₀` so every `rb`-path lies past stabilization.
  refine ⟨fun i ↦ rawRB (N₀ + i), fun i ↦ budIdx (N₀ + i) + 1, ?_, ?_, ?_, ?_⟩
  · intro i
    have h1 : N₀ ≤ budIdx (N₀ + i) + 1 := by have := hbud_ge_id (N₀ + i); omega
    have h2 : N₀ ≤ budIdx (N₀ + i + 1) := by
      have := hbud_ge_id (N₀ + i)
      have := hbud_strict (N₀ + i)
      omega
    have heq_idx : indexComponents comps (rawRB (N₀ + i)).start =
        indexComponents comps (rawRB (N₀ + i)).bud := by
      have hstart : (rawRB (N₀ + i)).start = π (budIdx (N₀ + i) + 1) := rfl
      have hbud_eq : (rawRB (N₀ + i)).bud = π (budIdx (N₀ + i + 1)) := by
        dsimp only [RBPath.bud, rawRB]
        rw [List.getLast_eq_getElem]
        have hs := hbud_strict (N₀ + i)
        simp only [List.length_ofFn, List.getElem_ofFn]
        congr 1
        omega
      rw [hstart, hbud_eq]
      exact (hN₀ _ h1).trans (hN₀ _ h2).symm
    exact (hcond.indexComponents_eq_iff _ _).mp heq_idx
  · intro i
    have := hraw_target (N₀ + i)
    simpa [Nat.add_assoc] using this
  · intro i
    dsimp only
    have hlen := hraw_len (N₀ + i)
    have hs := hbud_strict (N₀ + i)
    have hidx : N₀ + (i + 1) = N₀ + i + 1 := by omega
    rw [hidx, hlen]
    omega
  · intro i j hj
    exact hraw_get (N₀ + i) j hj

/-- **Main E-Cyclist Soundness Theorem** (`main.tex:133-139`, `main.tex:474-495`,
`main.tex:530-533`):
Let `P` be a finite cyclic pre-proof and `M : V → Multiset IAA` assign to each root `r` a finite
multiset of IAAs of `S(r)` such that every `rb`-path `p` belonging to a non-singleton SCC of `P`
is locally valid (`p.IsValid M`). Then `P` satisfies the global trace condition. -/
theorem globalTraceCondition_of_valid_scc_rbPaths [Finite V] (P : CyclicPreProof V IAA)
    (M : V → Multiset IAA)
    (hvalid : ∀ p : RBPath P, p.InNonSingletonSCC → p.IsValid M) :
    P.SatisfiesGlobalTraceCondition := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  intro π hπ
  obtain ⟨ps, idx, hscc, htarget, hidx_step, hπ_vert⟩ := P.infinitePath_rbPath_decomp hπ
  -- Uniform cardinality bound on `M (ps i).start` across the finite vertex set `V`.
  let B : ℕ := Finset.univ.sup (fun v : V ↦ (M v).card)
  have hB : ∀ i, (M (ps i).start).card ≤ B := fun i ↦
    Finset.le_sup (f := fun v : V ↦ (M v).card) (Finset.mem_univ (ps i).start)
  have hchain_valid : ∀ i,
      TraceMultisetLT (ps i).HasTrace (ps i).HasProgTrace
        (M (ps (i + 1)).start) (M (ps i).start) := fun i ↦ by
    rw [← htarget i]
    exact hvalid (ps i) (hscc i)
  obtain ⟨a, _, ha_step, ha_prog⟩ :=
    exists_infinitelyProgressing_of_traceMultisetLT_chain
      (Atom := fun _ ↦ IAA)
      (fun i ↦ (ps i).HasTrace)
      (fun i ↦ (ps i).HasProgTrace)
      (fun i ↦ M (ps i).start) B hB hchain_valid
  -- For each `i`, choose a concrete finite IAA trace `seg i` along `(ps i).vertices`.
  have hseg_ex : ∀ i, ∃ seg : ℕ → IAA,
      seg 0 = a i ∧
      seg ((ps i).vertices.length - 1) = a (i + 1) ∧
      (∀ j (hj : j < (ps i).vertices.length), seg j ∈ P.iaas ((ps i).vertices[j]'hj)) ∧
      (∀ j (hj : j + 1 < (ps i).vertices.length),
        P.stepTrace ((ps i).vertices[j]'(by omega)) ((ps i).vertices[j + 1]'hj)
          (seg j) (seg (j + 1))) ∧
      ((ps i).HasProgTrace (a i) (a (i + 1)) →
        ∃ (j : ℕ) (hj : j + 1 < (ps i).vertices.length),
          P.stepProg ((ps i).vertices[j]'(by omega)) ((ps i).vertices[j + 1]'hj)
            (seg j) (seg (j + 1))) := by
    intro i
    by_cases hp : (ps i).HasProgTrace (a i) (a (i + 1))
    · obtain ⟨seg, h0, hlast, hmem, hstep, hprog⟩ :=
        P.exists_indexed_prog_of_hasChainProgTrace hp
      exact ⟨seg, h0, hlast, hmem, hstep, fun _ ↦ hprog⟩
    · have htr : (ps i).HasTrace (a i) (a (i + 1)) := by
        rcases ha_step i with h1 | h2
        · exact h1
        · exact False.elim (hp h2)
      obtain ⟨seg, h0, hlast, hmem, hstep⟩ := P.exists_indexed_trace_of_hasChainTrace htr
      exact ⟨seg, h0, hlast, hmem, hstep, fun h ↦ False.elim (hp h)⟩
  let seg : ℕ → ℕ → IAA := fun i ↦ Classical.choose (hseg_ex i)
  have hseg : ∀ i,
      seg i 0 = a i ∧
      seg i ((ps i).vertices.length - 1) = a (i + 1) ∧
      (∀ j (hj : j < (ps i).vertices.length), seg i j ∈ P.iaas ((ps i).vertices[j]'hj)) ∧
      (∀ j (hj : j + 1 < (ps i).vertices.length),
        P.stepTrace ((ps i).vertices[j]'(by omega)) ((ps i).vertices[j + 1]'hj)
          (seg i j) (seg i (j + 1))) ∧
      ((ps i).HasProgTrace (a i) (a (i + 1)) →
        ∃ (j : ℕ) (hj : j + 1 < (ps i).vertices.length),
          P.stepProg ((ps i).vertices[j]'(by omega)) ((ps i).vertices[j + 1]'hj)
            (seg i j) (seg i (j + 1))) :=
    fun i ↦ Classical.choose_spec (hseg_ex i)
  -- Stitch the finite traces `seg i` across the blocks `[idx i, idx (i + 1))`.
  have hlen_ge2 : ∀ i, 2 ≤ (ps i).vertices.length := fun i ↦ by
    have hne : (ps i).tail ≠ [] := (ps i).tail_ne_nil
    have hpos : 0 < (ps i).tail.length := List.length_pos_iff.mpr hne
    simp only [RBPath.vertices, List.length_cons]
    omega
  have hidx_strict : StrictMono idx := strictMono_nat_of_lt_succ fun i ↦ by
    have := hlen_ge2 i; rw [hidx_step i]; omega
  have hidx_ge : ∀ i, idx 0 + i ≤ idx i := by
    intro i
    induction i with
    | zero => simp
    | succ i ih =>
      have := hlen_ge2 i; rw [hidx_step i]; omega
  have hex_blk : ∀ d, ∃ i, idx i ≤ idx 0 + d ∧ idx 0 + d < idx (i + 1) := by
    intro d
    have hex : ∃ i, idx 0 + d < idx (i + 1) :=
      ⟨d, lt_of_le_of_lt (hidx_ge d) (hidx_strict (Nat.lt_succ_self d))⟩
    let i := Nat.find hex
    refine ⟨i, ?_, Nat.find_spec hex⟩
    cases hi : Nat.find hex with
    | zero =>
      have : i = 0 := hi
      rw [this]; exact Nat.le_add_right _ _
    | succ j =>
      have hlt : j < Nat.find hex := by rw [hi]; exact Nat.lt_succ_self j
      have hnot : ¬ idx 0 + d < idx (j + 1) := Nat.find_min hex hlt
      have : i = j + 1 := hi
      rw [this]; exact Nat.le_of_not_lt hnot
  let blk : ℕ → ℕ := fun d ↦ Classical.choose (hex_blk d)
  have hblk_le : ∀ d, idx (blk d) ≤ idx 0 + d := fun d ↦ (Classical.choose_spec (hex_blk d)).1
  have hblk_lt : ∀ d, idx 0 + d < idx (blk d + 1) := fun d ↦ (Classical.choose_spec (hex_blk d)).2
  have hblk_unique : ∀ d i, idx i ≤ idx 0 + d → idx 0 + d < idx (i + 1) → blk d = i := by
    intro d i h1 h2
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hle' : blk d + 1 ≤ i := hlt
      have := hidx_strict.monotone hle'
      have := hblk_lt d
      omega
    · have hle' : i + 1 ≤ blk d := hgt
      have := hidx_strict.monotone hle'
      have := hblk_le d
      omega
  let τ : ℕ → IAA := fun d ↦ seg (blk d) (idx 0 + d - idx (blk d))
  have hτ_in : ∀ i j, j < (ps i).vertices.length →
      τ (idx i - idx 0 + j) = seg i j := by
    intro i j hj
    have hge0 : idx 0 ≤ idx i := hidx_strict.monotone (Nat.zero_le i)
    have hadd : idx 0 + (idx i - idx 0 + j) = idx i + j := by omega
    have hlt : idx 0 + (idx i - idx 0 + j) < idx (i + 1) := by rw [hadd, hidx_step i]; omega
    have hb : blk (idx i - idx 0 + j) = i := hblk_unique _ i (by omega) hlt
    dsimp only [τ]
    rw [hb, hadd, Nat.add_sub_cancel_left]
  -- Extract edge properties along `(ps i).vertices`.
  have hchild_at : ∀ i (j : ℕ) (hj : j + 1 < (ps i).vertices.length),
      (ps i).vertices[j + 1]'hj ∈ P.children ((ps i).vertices[j]'(by omega)) := by
    intro i
    have aux : ∀ (l : List V), P.IsDerivChain l → ∀ (j : ℕ) (hj : j + 1 < l.length),
        l[j + 1]'hj ∈ P.children (l[j]'(by omega)) := by
      intro l hch
      induction l with
      | nil => exact False.elim hch
      | cons u rest ih =>
        cases rest with
        | nil => intro j hj; simp at hj
        | cons v rest' =>
          intro j hj
          cases j with
          | zero => exact hch.1
          | succ j => exact ih hch.2 j (by simpa using hj)
    exact aux (ps i).vertices (ps i).isChain
  have hlast_vert : ∀ i,
      (ps i).vertices[(ps i).vertices.length - 1]'(by have := hlen_ge2 i; omega) = (ps i).bud := by
    intro i
    have hne := (ps i).tail_ne_nil
    dsimp only [RBPath.bud, RBPath.vertices]
    rw [List.getLast_eq_getElem]
    obtain ⟨v, rest, ht⟩ := List.exists_cons_of_ne_nil hne
    simp [ht]
  refine ⟨idx 0, τ, ⟨?_, ?_⟩, ?_⟩
  · -- Membership `τ d ∈ P.iaas (π (idx 0 + d))`.
    intro d
    let i := blk d
    let j := idx 0 + d - idx i
    have hle : idx i ≤ idx 0 + d := hblk_le d
    have hlt : idx 0 + d < idx (i + 1) := hblk_lt d
    have hst : idx (i + 1) = idx i + (ps i).vertices.length := hidx_step i
    have hj : j < (ps i).vertices.length := by omega
    have hidx_eq : idx 0 + d = idx i + j := by omega
    rw [hidx_eq, hπ_vert i j hj]
    exact (hseg i).2.2.1 j hj
  · -- Edge trace at every step `d → d + 1`.
    intro d
    let i := blk d
    let j := idx 0 + d - idx i
    have hle : idx i ≤ idx 0 + d := hblk_le d
    have hlt : idx 0 + d < idx (i + 1) := hblk_lt d
    have hst : idx (i + 1) = idx i + (ps i).vertices.length := hidx_step i
    have hj : j < (ps i).vertices.length := by omega
    have hidx_eq : idx 0 + d = idx i + j := by omega
    by_cases hlast : j + 1 < (ps i).vertices.length
    · -- Derivation edge inside `ps i`.
      have hb1 : blk (d + 1) = i := hblk_unique (d + 1) i (by omega) (by omega)
      have hτ0 : τ d = seg i j := rfl
      have hτ1 : τ (d + 1) = seg i (j + 1) := by
        dsimp only [τ]; rw [hb1]; congr 1; omega
      rw [hidx_eq, Nat.add_assoc, hπ_vert i j hj, hπ_vert i (j + 1) hlast, hτ0, hτ1]
      have hch := hchild_at i j hlast
      have hcomp := P.companion_eq_none_of_mem_children hch
      simp only [edgeTrace, hcomp]
      exact ⟨hch, (hseg i).2.2.2.1 j hlast⟩
    · -- Back-link edge `(ps i).bud → (ps i).target = (ps (i + 1)).start`.
      have hj_eq : j = (ps i).vertices.length - 1 := by omega
      have hidx_next : idx 0 + d + 1 = idx (i + 1) := by omega
      have hb1 : blk (d + 1) = i + 1 :=
        hblk_unique (d + 1) (i + 1) (by omega)
          (by
            rw [show idx 0 + (d + 1) = idx (i + 1) by omega]
            exact hidx_strict (Nat.lt_succ_self _))
      have hτ0 : τ d = a (i + 1) := by
        change seg i j = a (i + 1)
        rw [hj_eq, (hseg i).2.1]
      have hτ1 : τ (d + 1) = a (i + 1) := by
        dsimp only [τ]
        rw [hb1]
        have hz : idx 0 + (d + 1) - idx (i + 1) = 0 := by omega
        rw [hz, (hseg (i + 1)).1]
      have hπ0 : π (idx 0 + d) = (ps i).bud := by
        rw [hidx_eq, hπ_vert i j hj]
        simpa [hj_eq] using hlast_vert i
      have hπ1 : π (idx 0 + d + 1) = (ps i).target := by
        rw [hidx_next, ← Nat.add_zero (idx (i + 1)),
          hπ_vert (i + 1) 0 (by have := hlen_ge2 (i + 1); omega)]
        exact (htarget i).symm
      rw [hπ0, hπ1, hτ0, hτ1]
      simp only [edgeTrace, RBPath.bud, (ps i).bud_comp, true_and, and_true]
      have hmem := (hseg i).2.2.1 ((ps i).vertices.length - 1) (by have := hlen_ge2 i; omega)
      rw [(hseg i).2.1, hlast_vert i] at hmem
      exact hmem
  · -- Infinitely many progress points.
    intro N
    obtain ⟨i, hiN, hiprog⟩ := ha_prog N
    obtain ⟨j, hj, hjprog⟩ := (hseg i).2.2.2.2 hiprog
    let d := idx i - idx 0 + j
    have hge0 : idx 0 ≤ idx i := hidx_strict.monotone (Nat.zero_le i)
    have hd_ge : N ≤ d := by
      have := hidx_ge i
      omega
    refine ⟨d, hd_ge, ?_⟩
    have hadd0 : idx 0 + d = idx i + j := by omega
    have hj0 : j < (ps i).vertices.length := by omega
    have hτ0 : τ d = seg i j := hτ_in i j hj0
    have hτ1 : τ (d + 1) = seg i (j + 1) := by
      simpa [d, Nat.add_assoc] using hτ_in i (j + 1) hj
    rw [hadd0, Nat.add_assoc, hπ_vert i j hj0, hπ_vert i (j + 1) hj, hτ0, hτ1]
    have hch := hchild_at i j hj
    exact ⟨P.companion_eq_none_of_mem_children hch, hch, hjprog⟩

/-- Corollary for strict pairwise non-progressing deletion (`RBPath.IsValidStrict`,
`main.tex:490-494`). -/
theorem globalTraceCondition_of_validStrict_scc_rbPaths [Finite V] (P : CyclicPreProof V IAA)
    (M : V → Multiset IAA)
    (hvalid : ∀ p : RBPath P, p.InNonSingletonSCC → p.IsValidStrict M) :
    P.SatisfiesGlobalTraceCondition :=
  P.globalTraceCondition_of_valid_scc_rbPaths M (fun p hp ↦ (hvalid p hp).to_isValid)

end CyclicPreProof

end Papers.arxiv_2109_03235

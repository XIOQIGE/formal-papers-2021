module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Nouhayla Ait Oussaid, Khalid Akhlil,
Sultana Ben Aadi, Mourad El Ouali, and Anand Srivastav, "Hemivariational Inequalities on
Graphs", arXiv:2106.05136 (v1), https://arxiv.org/abs/2106.05136. Original paper copyright (c)
2021 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.Analysis.Normed.Module.DoubleDual

import TauCeti.Analysis.Normed.Lp.Reflexive
import TauCeti.Analysis.Normed.Module.Dual.Reflexive.Submodule

/-!
# Weighted Directed Graphs and Discrete Sobolev Spaces

This module formalizes Section 2.1 ("Sobolev spaces on graphs") of Nouhayla Ait Oussaid,
Khalid Akhlil, Sultana Ben Aadi, Mourad El Ouali, and Anand Srivastav, *Hemivariational
Inequalities on Graphs* (`arXiv:2106.05136v1`), covering weighted directed graphs, local
finiteness, weighted sequence spaces $\ell^p$ and $\ell^2$, the discrete difference operator
$\mathcal{I}^T$, and the discrete Sobolev spaces $\mathsf{W}^{1,p}_{\rho,\mu}(\mathsf{V})$,
$\mathsf{W}^{1,p}_{0,\rho,\mu}(\mathsf{V})$, $\mathsf{W}^{1,2}_{\rho,\mu}(\mathsf{V})$, and
$\mathsf{W}_0$.

## Main declarations

- `Papers.arxiv_2106_05136.WeightedDigraph`, `Papers.arxiv_2106_05136.edgeInit`,
  `Papers.arxiv_2106_05136.edgeTerm`,
  `Papers.arxiv_2106_05136.etaPlus`, `Papers.arxiv_2106_05136.etaMinus`,
  `Papers.arxiv_2106_05136.WeightedDigraph.DirWalk`,
  `Papers.arxiv_2106_05136.WeightedDigraph.IsConnected`,
  `Papers.arxiv_2106_05136.WeightedDigraph.IsOutLocallyFinite`,
  `Papers.arxiv_2106_05136.WeightedDigraph.IsInLocallyFinite`,
  `Papers.arxiv_2106_05136.WeightedDigraph.IsLocallyFinite`,
  `Papers.arxiv_2106_05136.WeightedDigraph.isLocallyFinite_unweighted_iff`,
  `Papers.arxiv_2106_05136.WeightedDigraph.HasFiniteVertexMeasure`.
- `Papers.arxiv_2106_05136.lpScaleWeight`, `Papers.arxiv_2106_05136.WeightedLp`,
  `Papers.arxiv_2106_05136.weightedLpEquivLp`, `Papers.arxiv_2106_05136.WeightedL2`,
  `Papers.arxiv_2106_05136.weightedL2_inner_eq`,
  `Papers.arxiv_2106_05136.weightedL2_norm_sq_eq`,
  `Papers.arxiv_2106_05136.weightedLpEvalCLM`, `Papers.arxiv_2106_05136.EdgeLp`,
  `Papers.arxiv_2106_05136.VertexLp`,
  `Papers.arxiv_2106_05136.EdgeL2`, `Papers.arxiv_2106_05136.VertexL2`.
- `Papers.arxiv_2106_05136.diffOp`, `Papers.arxiv_2106_05136.GraphW1p`,
  `Papers.arxiv_2106_05136.graphW1pToVertexLp`, `Papers.arxiv_2106_05136.graphW1pDiffLp`,
  `Papers.arxiv_2106_05136.GraphW1p0`, `Papers.arxiv_2106_05136.GraphW12`,
  `Papers.arxiv_2106_05136.GraphW0`,
  `Papers.arxiv_2106_05136.w0ToVertexL2`, `Papers.arxiv_2106_05136.w0DiffL2`,
  `Papers.arxiv_2106_05136.w0EvalCLM`,
  `Papers.arxiv_2106_05136.finsuppToW0`.

## Source correspondence

- Section 2.1 (`main.tex`, lines 136–178): weighted directed graphs, incidence indicators
  (`etaPlus`, `etaMinus`), local finiteness (`IsLocallyFinite`, `isLocallyFinite_unweighted_iff`),
  and finite vertex measure (`HasFiniteVertexMeasure`).
- Section 2.1 (`main.tex`, lines 178–199): weighted sequence spaces $\ell^p(\mathsf{E}, \rho)$,
  $\ell^p(\mathsf{V}, \mu)$, $\ell^2(\mathsf{E}, \rho)$, and $\ell^2(\mathsf{V}, \mu)$.
- Section 2.1 (`main.tex`, lines 200–214, 235): difference operator $\mathcal{I}^T$ (`diffOp`),
  discrete Banach Sobolev spaces `GraphW1p` and `GraphW1p0`, and Hilbert Sobolev spaces
  `GraphW12` and `GraphW0`.
-/

public section

noncomputable section

open Filter NormedSpace Set Topology
open scoped ENNReal NNReal InnerProductSpace

universe u

namespace Papers.arxiv_2106_05136

/-! ### Part 1: Weighted Directed Graphs and Local Finiteness -/

/-- A positively weighted directed graph on vertex type `V`, consisting of a directed edge set
`edgeSet ⊆ V × V`, a positive symmetric edge weight `ρ : edgeSet → ℝ`, and a positive vertex
measure weight `μ : V → ℝ`. -/
structure WeightedDigraph (V : Type*) where
  /-- The set of directed edges as ordered vertex pairs. -/
  edgeSet : Set (V × V)
  /-- The positive weight assigned to each directed edge. -/
  ρ : edgeSet → ℝ
  /-- The positive measure weight assigned to each vertex. -/
  μ : V → ℝ
  /-- Strict positivity of the edge weight on every directed edge. -/
  ρ_pos : ∀ e : edgeSet, 0 < ρ e
  /-- Strict positivity of the vertex weight on every vertex. -/
  μ_pos : ∀ v : V, 0 < μ v
  /-- Symmetry of the edge weight whenever the reversed edge also lies in `edgeSet`. -/
  ρ_symm : ∀ {v w : V} (he : (v, w) ∈ edgeSet) (hswap : (w, v) ∈ edgeSet),
    ρ ⟨(v, w), he⟩ = ρ ⟨(w, v), hswap⟩

section GraphBasics

variable {V : Type u}

/-- The initial endpoint `e₋` of a directed edge `e = (v, w)`. -/
@[expose] def edgeInit {G : WeightedDigraph V} (e : G.edgeSet) : V := e.1.1

/-- The terminal endpoint `e₊` of a directed edge `e = (v, w)`. -/
@[expose] def edgeTerm {G : WeightedDigraph V} (e : G.edgeSet) : V := e.1.2

@[simp] theorem edgeInit_eq {G : WeightedDigraph V} (e : G.edgeSet) : edgeInit e = e.1.1 := rfl
@[simp] theorem edgeTerm_eq {G : WeightedDigraph V} (e : G.edgeSet) : edgeTerm e = e.1.2 := rfl

/-- Outgoing incidence indicator `η⁺_{v,e}`, equal to `1` if `v` is the initial endpoint of `e`
and `0` otherwise. -/
def etaPlus {G : WeightedDigraph V} (v : V) (e : G.edgeSet) : ℝ := by
  classical exact if e.1.1 = v then 1 else 0

/-- Incoming incidence indicator `η⁻_{v,e}`, equal to `1` if `v` is the terminal endpoint of `e`
and `0` otherwise. -/
def etaMinus {G : WeightedDigraph V} (v : V) (e : G.edgeSet) : ℝ := by
  classical exact if e.1.2 = v then 1 else 0

@[simp] theorem etaPlus_of_eq {G : WeightedDigraph V} {v : V} {e : G.edgeSet} (h : e.1.1 = v) :
    etaPlus v e = 1 := by classical simp [etaPlus, h]
@[simp] theorem etaPlus_of_ne {G : WeightedDigraph V} {v : V} {e : G.edgeSet} (h : e.1.1 ≠ v) :
    etaPlus v e = 0 := by classical simp [etaPlus, h]
@[simp] theorem etaMinus_of_eq {G : WeightedDigraph V} {v : V} {e : G.edgeSet} (h : e.1.2 = v) :
    etaMinus v e = 1 := by classical simp [etaMinus, h]
@[simp] theorem etaMinus_of_ne {G : WeightedDigraph V} {v : V} {e : G.edgeSet} (h : e.1.2 ≠ v) :
    etaMinus v e = 0 := by classical simp [etaMinus, h]

/-- Nonnegativity of `etaPlus`. -/
theorem etaPlus_nonneg {G : WeightedDigraph V} (v : V) (e : G.edgeSet) : 0 ≤ etaPlus v e := by
  by_cases h : e.1.1 = v <;> simp [h]

/-- Nonnegativity of `etaMinus`. -/
theorem etaMinus_nonneg {G : WeightedDigraph V} (v : V) (e : G.edgeSet) : 0 ≤ etaMinus v e := by
  by_cases h : e.1.2 = v <;> simp [h]

namespace WeightedDigraph

/-- Nonnegativity of `G.ρ`. -/
theorem ρ_nonneg (G : WeightedDigraph V) (e : G.edgeSet) : 0 ≤ G.ρ e := (G.ρ_pos e).le

/-- Nonnegativity of `G.μ`. -/
theorem μ_nonneg (G : WeightedDigraph V) (v : V) : 0 ≤ G.μ v := (G.μ_pos v).le

/-- Directed adjacency relation `(v, w) ∈ G.edgeSet`. -/
def Adj (G : WeightedDigraph V) (v w : V) : Prop := (v, w) ∈ G.edgeSet

@[simp] theorem adj_iff (G : WeightedDigraph V) (v w : V) : G.Adj v w ↔ (v, w) ∈ G.edgeSet :=
  Iff.rfl

/-- Symmetry of the directed edge relation: `(v, w) ∈ G.edgeSet ↔ (w, v) ∈ G.edgeSet`. -/
@[expose] def IsSymmetricEdges (G : WeightedDigraph V) : Prop :=
  ∀ v w : V, (v, w) ∈ G.edgeSet ↔ (w, v) ∈ G.edgeSet

/-- A directed walk along edges of `G.edgeSet` from an initial vertex to a terminal vertex. -/
inductive DirWalk (G : WeightedDigraph V) : V → V → Type u
  /-- The trivial zero-step walk at a vertex `v`. -/
  | nil {v : V} : DirWalk G v v
  /-- Prepending a directed edge `(u, v) ∈ G.edgeSet` to a walk from `v` to `w`. -/
  | cons {u v w : V} (he : (u, v) ∈ G.edgeSet) (p : DirWalk G v w) : DirWalk G u w

/-- The `ρ`-weighted length of a directed walk, summing `G.ρ` along its edges. -/
@[expose] def DirWalk.rhoLength {G : WeightedDigraph V} : ∀ {v w : V}, G.DirWalk v w → ℝ
  | _, _, .nil => 0
  | u, _, .cons (v := v) he p => G.ρ ⟨(u, v), he⟩ + p.rhoLength

/-- Combinatorial step count of a directed walk. -/
@[expose] def DirWalk.stepCount {G : WeightedDigraph V} : ∀ {v w : V}, G.DirWalk v w → ℕ
  | _, _, .nil => 0
  | _, _, .cons _ p => p.stepCount + 1

/-- List of initial vertices visited along a directed walk. -/
@[expose] def DirWalk.supportInit {G : WeightedDigraph V} : ∀ {v w : V}, G.DirWalk v w → List V
  | _, _, .nil => []
  | u, _, .cons _ p => u :: p.supportInit

/-- List of directed edges traversed by a directed walk. -/
@[expose] def DirWalk.edges {G : WeightedDigraph V} :
    ∀ {v w : V}, G.DirWalk v w → List G.edgeSet
  | _, _, .nil => []
  | u, _, .cons (v := v) he p => ⟨(u, v), he⟩ :: p.edges

@[simp] theorem DirWalk.rhoLength_nil {G : WeightedDigraph V} (v : V) :
    (DirWalk.nil : G.DirWalk v v).rhoLength = 0 := rfl

@[simp] theorem DirWalk.rhoLength_cons {G : WeightedDigraph V} {u v w : V}
    (he : (u, v) ∈ G.edgeSet) (p : G.DirWalk v w) :
    (DirWalk.cons he p).rhoLength = G.ρ ⟨(u, v), he⟩ + p.rhoLength := rfl

@[simp] theorem DirWalk.stepCount_nil {G : WeightedDigraph V} (v : V) :
    (DirWalk.nil : G.DirWalk v v).stepCount = 0 := rfl

@[simp] theorem DirWalk.stepCount_cons {G : WeightedDigraph V} {u v w : V}
    (he : (u, v) ∈ G.edgeSet) (p : G.DirWalk v w) :
    (DirWalk.cons he p).stepCount = p.stepCount + 1 := rfl

/-- The `ρ`-length of every directed walk is nonnegative. -/
theorem DirWalk.rhoLength_nonneg {G : WeightedDigraph V} {v w : V} (p : G.DirWalk v w) :
    0 ≤ p.rhoLength := by
  induction p with
  | nil => simp
  | cons he _ ih => exact add_nonneg (G.ρ_nonneg _) ih

/-- Lower bound on `p.rhoLength` in terms of `p.stepCount` under a uniform lower bound on `G.ρ`. -/
theorem DirWalk.stepCount_mul_le_rhoLength {G : WeightedDigraph V} {c : ℝ}
    (hc : ∀ e : G.edgeSet, c ≤ G.ρ e) {v w : V} (p : G.DirWalk v w) :
    (p.stepCount : ℝ) * c ≤ p.rhoLength := by
  induction p with
  | nil => simp [DirWalk.stepCount]
  | cons he p ih =>
    simp only [DirWalk.stepCount, Nat.cast_add, Nat.cast_one, DirWalk.rhoLength_cons]
    linarith [hc ⟨(_, _), he⟩]

/-- Concatenation of two directed walks in `G`. -/
@[expose] def DirWalk.append {G : WeightedDigraph V} :
    ∀ {u v w : V}, G.DirWalk u v → G.DirWalk v w → G.DirWalk u w
  | _, _, _, .nil, q => q
  | _, _, _, .cons he p, q => .cons he (p.append q)

@[simp] theorem DirWalk.rhoLength_append {G : WeightedDigraph V} {u v w : V}
    (p : G.DirWalk u v) (q : G.DirWalk v w) :
    (p.append q).rhoLength = p.rhoLength + q.rhoLength := by
  induction p with
  | nil => simp [DirWalk.append]
  | cons he p ih => simp [DirWalk.append, ih, add_assoc]

/-- Single-edge directed walk associated with `(u, v) ∈ G.edgeSet`. -/
@[expose] def DirWalk.single {G : WeightedDigraph V} {u v : V} (he : (u, v) ∈ G.edgeSet) :
    G.DirWalk u v := .cons he .nil

@[simp] theorem DirWalk.rhoLength_single {G : WeightedDigraph V} {u v : V}
    (he : (u, v) ∈ G.edgeSet) : (DirWalk.single he).rhoLength = G.ρ ⟨(u, v), he⟩ := by
  simp [DirWalk.single]

/-- Reversal of a directed walk when `G.edgeSet` is symmetric. -/
@[expose] def DirWalk.reverse {G : WeightedDigraph V} (hsymm : G.IsSymmetricEdges) :
    ∀ {v w : V}, G.DirWalk v w → G.DirWalk w v
  | _, _, .nil => .nil
  | _, _, .cons he p => (p.reverse hsymm).append (.single ((hsymm _ _).mp he))

@[simp] theorem DirWalk.rhoLength_reverse {G : WeightedDigraph V} (hsymm : G.IsSymmetricEdges)
    {v w : V} (p : G.DirWalk v w) : (p.reverse hsymm).rhoLength = p.rhoLength := by
  induction p with
  | nil => simp [DirWalk.reverse]
  | cons he p ih =>
    simp [DirWalk.reverse, ih, G.ρ_symm ((hsymm _ _).mp he) he, add_comm]

private theorem dirWalk_split_nodup {G : WeightedDigraph V} (x : V) :
    ∀ {a b : V} (s : G.DirWalk a b), s.supportInit.Nodup → x ∈ s.supportInit →
      ∃ s₂ : G.DirWalk x b, s₂.supportInit.Nodup ∧ s₂.rhoLength ≤ s.rhoLength
  | _, _, .nil, _, hmem => by simp [DirWalk.supportInit] at hmem
  | a, _, .cons (v := a₁) he' s', hnd, hmem => by
    simp only [DirWalk.supportInit, List.nodup_cons, List.mem_cons] at hnd hmem
    rcases hmem with rfl | hmem'
    · exact ⟨.cons he' s', by simp [DirWalk.supportInit, hnd], le_rfl⟩
    · obtain ⟨s₂, hnd₂, hln₂⟩ := dirWalk_split_nodup x s' hnd.2 hmem'
      exact ⟨s₂, hnd₂, by rw [DirWalk.rhoLength_cons]; linarith [G.ρ_nonneg ⟨(a, a₁), he'⟩]⟩

/-- Cycle-erasure on a directed walk, producing a simple directed walk (`Nodup` edge list) with no
larger `ρ`-length. -/
theorem DirWalk.exists_nodup_edges_le {G : WeightedDigraph V} {v w : V} (p : G.DirWalk v w) :
    ∃ q : G.DirWalk v w, q.edges.Nodup ∧ q.rhoLength ≤ p.rhoLength := by
  classical
  have hmain : ∀ {x y : V} (r : G.DirWalk x y),
      ∃ q : G.DirWalk x y, q.supportInit.Nodup ∧ q.rhoLength ≤ r.rhoLength := by
    intro x y r; induction r with
    | nil => exact ⟨.nil, by simp [DirWalk.supportInit], le_rfl⟩
    | @cons x z y he _ ih =>
      obtain ⟨q', hnodup, hlen⟩ := ih
      by_cases hx : x ∈ q'.supportInit
      · obtain ⟨q₂, hnd₂, hln₂⟩ := dirWalk_split_nodup x q' hnodup hx
        exact ⟨q₂, hnd₂, by rw [DirWalk.rhoLength_cons]; linarith [G.ρ_nonneg ⟨(x, z), he⟩]⟩
      · exact ⟨.cons he q', by simp [DirWalk.supportInit, hx, hnodup],
          by simp [DirWalk.rhoLength_cons, hlen]⟩
  obtain ⟨q, hnodup_v, hlen⟩ := hmain p
  refine ⟨q, ?_, hlen⟩
  have hedges_nodup : ∀ {a b : V} (s : G.DirWalk a b), s.supportInit.Nodup → s.edges.Nodup := by
    intro a b s; induction s with
    | nil => simp [DirWalk.edges]
    | cons he s' ih =>
      intro hnd
      simp only [DirWalk.supportInit, List.nodup_cons] at hnd
      simp only [DirWalk.edges, List.nodup_cons]
      refine ⟨fun hmem ↦ hnd.1 ?_, ih hnd.2⟩
      have hmap : ∀ {c d : V} (t : G.DirWalk c d),
          t.edges.map (fun e ↦ e.1.1) = t.supportInit := by
        intro c d t; induction t <;> simp [DirWalk.edges, DirWalk.supportInit, *]
      rw [← hmap s']
      exact List.mem_map_of_mem (f := fun e : G.edgeSet ↦ e.1.1) hmem
  exact hedges_nodup q hnodup_v

/-- If `Summable G.ρ`, every simple directed walk (`q.edges.Nodup`) has
`q.rhoLength ≤ ∑' e, G.ρ e`. -/
theorem DirWalk.rhoLength_le_tsum_of_nodup {G : WeightedDigraph V} (hρ : Summable G.ρ)
    {v w : V} {q : G.DirWalk v w} (hnd : q.edges.Nodup) :
    q.rhoLength ≤ ∑' e : G.edgeSet, G.ρ e := by
  classical
  have hsum_eq : ∀ {a b : V} (s : G.DirWalk a b), s.edges.Nodup →
      s.rhoLength = ∑ e ∈ s.edges.toFinset, G.ρ e := by
    intro a b s; induction s with
    | nil => simp [DirWalk.edges]
    | cons he s' ih =>
      intro hnd'
      simp only [DirWalk.edges, List.nodup_cons] at hnd'
      simp only [DirWalk.edges, List.toFinset_cons, DirWalk.rhoLength_cons]
      rw [Finset.sum_insert (by simpa using hnd'.1), ih hnd'.2]
  rw [hsum_eq q hnd]
  exact hρ.sum_le_tsum q.edges.toFinset fun e _ ↦ G.ρ_nonneg e

/-- Strong directed connectedness of a weighted digraph. -/
@[expose] def IsConnected (G : WeightedDigraph V) : Prop :=
  Nonempty V ∧ ∀ v w : V, Nonempty (G.DirWalk v w)

/-- Outward local finiteness: for every `v`, `e ↦ η⁺_{v,e} ρ(e)` is summable. -/
@[expose] def IsOutLocallyFinite (G : WeightedDigraph V) : Prop :=
  ∀ v : V, Summable (fun e : G.edgeSet ↦ etaPlus v e * G.ρ e)

/-- The weighted outdegree `deg⁺(v) = ∑' e, η⁺_{v,e} ρ(e)` of a vertex `v`. -/
def outDeg (G : WeightedDigraph V) (v : V) : ℝ := ∑' e : G.edgeSet, etaPlus v e * G.ρ e

/-- Inward local finiteness: for every `v`, `e ↦ η⁻_{v,e} ρ(e)` is summable. -/
@[expose] def IsInLocallyFinite (G : WeightedDigraph V) : Prop :=
  ∀ v : V, Summable (fun e : G.edgeSet ↦ etaMinus v e * G.ρ e)

/-- The weighted indegree `deg⁻(v) = ∑' e, η⁻_{v,e} ρ(e)` of a vertex `v`. -/
def inDeg (G : WeightedDigraph V) (v : V) : ℝ := ∑' e : G.edgeSet, etaMinus v e * G.ρ e

/-- Local finiteness of a weighted digraph: both outward and inward locally finite. -/
@[expose] def IsLocallyFinite (G : WeightedDigraph V) : Prop :=
  G.IsOutLocallyFinite ∧ G.IsInLocallyFinite

/-- The total weighted degree `deg(v) = deg⁺(v) + deg⁻(v)` of a vertex `v`. -/
def deg (G : WeightedDigraph V) (v : V) : ℝ := G.outDeg v + G.inDeg v

/-- Nonnegativity of `G.outDeg v`. -/
theorem outDeg_nonneg (G : WeightedDigraph V) (v : V) : 0 ≤ G.outDeg v :=
  tsum_nonneg fun e ↦ mul_nonneg (etaPlus_nonneg v e) (G.ρ_nonneg e)

/-- Nonnegativity of `G.inDeg v`. -/
theorem inDeg_nonneg (G : WeightedDigraph V) (v : V) : 0 ≤ G.inDeg v :=
  tsum_nonneg fun e ↦ mul_nonneg (etaMinus_nonneg v e) (G.ρ_nonneg e)

/-- Nonnegativity of `G.deg v`. -/
theorem deg_nonneg (G : WeightedDigraph V) (v : V) : 0 ≤ G.deg v :=
  add_nonneg (G.outDeg_nonneg v) (G.inDeg_nonneg v)

/-- Outward local finiteness is equivalent to bounded finite partial sums of outgoing weights. -/
theorem isOutLocallyFinite_iff_exists_bound (G : WeightedDigraph V) :
    G.IsOutLocallyFinite ↔
      ∀ v : V, ∃ M > 0, ∀ s : Finset G.edgeSet, ∑ e ∈ s, etaPlus v e * G.ρ e ≤ M := by
  refine ⟨fun hG v ↦ ⟨G.outDeg v + 1, by linarith [G.outDeg_nonneg v], fun s ↦ ?_⟩, fun h v ↦ ?_⟩
  · have hle := (hG v).sum_le_tsum s fun e _ ↦ mul_nonneg (etaPlus_nonneg v e) (G.ρ_nonneg e)
    linarith [show ∑' e, etaPlus v e * G.ρ e = G.outDeg v from rfl]
  · obtain ⟨M, -, hM⟩ := h v
    exact summable_of_sum_le (fun e ↦ mul_nonneg (etaPlus_nonneg v e) (G.ρ_nonneg e)) hM

/-- Inward local finiteness is equivalent to bounded finite partial sums of incoming weights. -/
theorem isInLocallyFinite_iff_exists_bound (G : WeightedDigraph V) :
    G.IsInLocallyFinite ↔
      ∀ v : V, ∃ M > 0, ∀ s : Finset G.edgeSet, ∑ e ∈ s, etaMinus v e * G.ρ e ≤ M := by
  refine ⟨fun hG v ↦ ⟨G.inDeg v + 1, by linarith [G.inDeg_nonneg v], fun s ↦ ?_⟩, fun h v ↦ ?_⟩
  · have hle := (hG v).sum_le_tsum s fun e _ ↦ mul_nonneg (etaMinus_nonneg v e) (G.ρ_nonneg e)
    linarith [show ∑' e, etaMinus v e * G.ρ e = G.inDeg v from rfl]
  · obtain ⟨M, -, hM⟩ := h v
    exact summable_of_sum_le (fun e ↦ mul_nonneg (etaMinus_nonneg v e) (G.ρ_nonneg e)) hM

/-- Local finiteness is equivalent to bounded finite partial sums of total incident edge weights. -/
theorem isLocallyFinite_iff_exists_bound (G : WeightedDigraph V) :
    G.IsLocallyFinite ↔
      ∀ v : V, ∃ M > 0,
        ∀ s : Finset G.edgeSet, ∑ e ∈ s, (etaPlus v e + etaMinus v e) * G.ρ e ≤ M := by
  constructor
  · rintro ⟨hout, hin⟩ v
    refine ⟨G.deg v + 1, by linarith [G.deg_nonneg v], fun s ↦ ?_⟩
    have hsum : ∑ e ∈ s, (etaPlus v e + etaMinus v e) * G.ρ e =
        (∑ e ∈ s, etaPlus v e * G.ρ e) + ∑ e ∈ s, etaMinus v e * G.ρ e := by
      simp [add_mul, Finset.sum_add_distrib]
    have h1 : ∑ e ∈ s, etaPlus v e * G.ρ e ≤ G.outDeg v :=
      (hout v).sum_le_tsum s fun e _ ↦ mul_nonneg (etaPlus_nonneg v e) (G.ρ_nonneg e)
    have h2 : ∑ e ∈ s, etaMinus v e * G.ρ e ≤ G.inDeg v :=
      (hin v).sum_le_tsum s fun e _ ↦ mul_nonneg (etaMinus_nonneg v e) (G.ρ_nonneg e)
    dsimp [deg]; linarith
  · intro h
    refine ⟨fun v ↦ ?_, fun v ↦ ?_⟩
    · obtain ⟨M, -, hM⟩ := h v
      refine summable_of_sum_le (c := M) (fun e ↦ mul_nonneg (etaPlus_nonneg v e) (G.ρ_nonneg e))
        fun s ↦ (Finset.sum_le_sum fun e _ ↦ ?_).trans (hM s)
      nlinarith [etaMinus_nonneg v e, G.ρ_nonneg e]
    · obtain ⟨M, -, hM⟩ := h v
      refine summable_of_sum_le (c := M) (fun e ↦ mul_nonneg (etaMinus_nonneg v e) (G.ρ_nonneg e))
        fun s ↦ (Finset.sum_le_sum fun e _ ↦ ?_).trans (hM s)
      nlinarith [etaPlus_nonneg v e, G.ρ_nonneg e]

/-- On an unweighted graph (`G.ρ e = 1`), `G` is locally finite iff each vertex has finitely
many incident directed edges. -/
theorem isLocallyFinite_unweighted_iff (G : WeightedDigraph V) (hρ : ∀ e : G.edgeSet, G.ρ e = 1) :
    G.IsLocallyFinite ↔ ∀ v : V, {e : G.edgeSet | e.1.1 = v ∨ e.1.2 = v}.Finite := by
  constructor
  · rintro ⟨hout, hin⟩ v
    have hfin1 : {e : G.edgeSet | e.1.1 = v}.Finite := by
      have ht := (hout v).tendsto_cofinite_zero.eventually
        (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))
      refine (eventually_cofinite.mp ht).subset fun e he ↦ ?_
      have heq : etaPlus v e * G.ρ e = 1 := by simp [etaPlus_of_eq he, hρ e]
      norm_num [heq]
    have hfin2 : {e : G.edgeSet | e.1.2 = v}.Finite := by
      have ht := (hin v).tendsto_cofinite_zero.eventually
        (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))
      refine (eventually_cofinite.mp ht).subset fun e he ↦ ?_
      have heq : etaMinus v e * G.ρ e = 1 := by simp [etaMinus_of_eq he, hρ e]
      norm_num [heq]
    exact (hfin1.union hfin2).subset fun e he ↦ he
  · intro hfin
    refine ⟨fun v ↦ ?_, fun v ↦ ?_⟩
    · refine summable_of_ne_finset_zero (s := (hfin v).toFinset) fun e he ↦ ?_
      have hne : e.1.1 ≠ v := fun h ↦ he ((hfin v).mem_toFinset.mpr (Or.inl h))
      simp [hne]
    · refine summable_of_ne_finset_zero (s := (hfin v).toFinset) fun e he ↦ ?_
      have hne : e.1.2 ≠ v := fun h ↦ he ((hfin v).mem_toFinset.mpr (Or.inr h))
      simp [hne]

/-- Finiteness of the total vertex measure `μ(V) = ∑' v, G.μ v < ∞`. -/
@[expose] def HasFiniteVertexMeasure (G : WeightedDigraph V) : Prop := Summable G.μ

/-- Total vertex measure `μ(V) = ∑' v, G.μ v` of a weighted digraph. -/
def vertexMeasureTotal (G : WeightedDigraph V) : ℝ := ∑' v : V, G.μ v

/-- Nonnegativity of `G.vertexMeasureTotal`. -/
theorem vertexMeasureTotal_nonneg (G : WeightedDigraph V) : 0 ≤ G.vertexMeasureTotal :=
  tsum_nonneg fun v ↦ G.μ_nonneg v

/-- Strict positivity of `G.vertexMeasureTotal` on a nonempty graph with finite vertex measure. -/
theorem vertexMeasureTotal_pos (G : WeightedDigraph V) [Nonempty V]
    (hμ : G.HasFiniteVertexMeasure) : 0 < G.vertexMeasureTotal := by
  let v₀ : V := Classical.arbitrary V
  exact (G.μ_pos v₀).trans_le (hμ.le_tsum v₀ fun w _ ↦ G.μ_nonneg w)

end WeightedDigraph

end GraphBasics

/-! ### Part 2: Weighted Sequence Spaces `ℓ^p` and `ℓ^2` -/

/-- Coordinate scaling factor `w(a)^{1/p}` (or `w(a)` when `p = ⊤`) identifying `ℓ^p(α, w)`
isometrically with `lp (fun _ : α ↦ ℝ) p`. -/
def lpScaleWeight {α : Type*} (w : α → ℝ) (p : ℝ≥0∞) (a : α) : ℝ := by
  classical exact if p = ⊤ then w a else (w a) ^ (1 / p.toReal)

@[simp] theorem lpScaleWeight_top {α : Type*} (w : α → ℝ) (a : α) :
    lpScaleWeight w ⊤ a = w a := by classical simp [lpScaleWeight]

/-- Formula `lpScaleWeight w p a = (w a) ^ (1 / p.toReal)` for finite exponent `p ≠ ⊤`. -/
theorem lpScaleWeight_of_ne_top {α : Type*} (w : α → ℝ) {p : ℝ≥0∞} (hp : p ≠ ⊤) (a : α) :
    lpScaleWeight w p a = (w a) ^ (1 / p.toReal) := by classical simp [lpScaleWeight, hp]

/-- Strict positivity of `lpScaleWeight w p a` when `0 < w a`. -/
theorem lpScaleWeight_pos {α : Type*} {w : α → ℝ} (hw : ∀ a, 0 < w a) (p : ℝ≥0∞) (a : α) :
    0 < lpScaleWeight w p a := by
  by_cases hp : p = ⊤
  · subst hp; simpa using hw a
  · rw [lpScaleWeight_of_ne_top w hp]; exact Real.rpow_pos_of_pos (hw a) _

/-- Nonvanishing of `lpScaleWeight w p a` when `0 < w a`. -/
theorem lpScaleWeight_ne_zero {α : Type*} {w : α → ℝ} (hw : ∀ a, 0 < w a) (p : ℝ≥0∞) (a : α) :
    lpScaleWeight w p a ≠ 0 := (lpScaleWeight_pos hw p a).ne'

/-- Positively weighted sequence space `ℓ^p(α, w)` over `ℝ`, represented via isometric
coordinate rescaling inside Mathlib's `lp (fun _ : α ↦ ℝ) p`. -/
structure WeightedLp (α : Type*) (w : α → ℝ) (hw : ∀ a, 0 < w a) (p : ℝ≥0∞) where
  /-- Underlying rescaled `lp` vector `a ↦ f a * lpScaleWeight w p a`. -/
  toLp : lp (fun _ : α ↦ ℝ) p

section WeightedLpAPI

variable {α : Type*} {w : α → ℝ} {hw : ∀ a, 0 < w a} {p : ℝ≥0∞}

/-- Injectivity of `WeightedLp.toLp`. -/
theorem WeightedLp.toLp_injective :
    Function.Injective (WeightedLp.toLp : WeightedLp α w hw p → lp (fun _ : α ↦ ℝ) p) := by
  rintro ⟨f⟩ ⟨g⟩ h; congr

/-- Pointwise function coercion on `WeightedLp α w hw p`. -/
instance instFunLikeWeightedLp : FunLike (WeightedLp α w hw p) α ℝ where
  coe f a := f.toLp a / lpScaleWeight w p a
  coe_injective f g hfg := by
    apply WeightedLp.toLp_injective; ext a
    exact (div_left_inj₀ (lpScaleWeight_ne_zero hw p a)).mp (congr_fun hfg a)

@[ext] theorem WeightedLp.ext {f g : WeightedLp α w hw p} (h : ∀ a, f a = g a) : f = g :=
  DFunLike.ext f g h

/-- Pointwise evaluation `f a` in terms of `f.toLp a / lpScaleWeight w p a`. -/
theorem WeightedLp.apply_eq_toLp_div (f : WeightedLp α w hw p) (a : α) :
    f a = f.toLp a / lpScaleWeight w p a := rfl

/-- Rescaled coordinate formula `f.toLp a = f a * lpScaleWeight w p a`. -/
theorem WeightedLp.toLp_apply_eq_mul (f : WeightedLp α w hw p) (a : α) :
    f.toLp a = f a * lpScaleWeight w p a :=
  (div_mul_cancel₀ (f.toLp a) (lpScaleWeight_ne_zero hw p a)).symm

/-- Zero element of `WeightedLp α w hw p`. -/
instance instZeroWeightedLp : Zero (WeightedLp α w hw p) := ⟨⟨0⟩⟩
/-- Addition on `WeightedLp α w hw p`. -/
instance instAddWeightedLp : Add (WeightedLp α w hw p) := ⟨fun f g ↦ ⟨f.toLp + g.toLp⟩⟩
/-- Negation on `WeightedLp α w hw p`. -/
instance instNegWeightedLp : Neg (WeightedLp α w hw p) := ⟨fun f ↦ ⟨-f.toLp⟩⟩
/-- Subtraction on `WeightedLp α w hw p`. -/
instance instSubWeightedLp : Sub (WeightedLp α w hw p) := ⟨fun f g ↦ ⟨f.toLp - g.toLp⟩⟩
/-- Real scalar multiplication on `WeightedLp α w hw p`. -/
instance instSMulRealWeightedLp : SMul ℝ (WeightedLp α w hw p) := ⟨fun c f ↦ ⟨c • f.toLp⟩⟩
/-- Natural-number scalar multiplication on `WeightedLp α w hw p`. -/
instance instSMulNatWeightedLp : SMul ℕ (WeightedLp α w hw p) := ⟨fun n f ↦ ⟨n • f.toLp⟩⟩
/-- Integer scalar multiplication on `WeightedLp α w hw p`. -/
instance instSMulIntWeightedLp : SMul ℤ (WeightedLp α w hw p) := ⟨fun n f ↦ ⟨n • f.toLp⟩⟩

@[simp] theorem WeightedLp.toLp_zero : (0 : WeightedLp α w hw p).toLp = 0 := rfl
@[simp] theorem WeightedLp.toLp_add (f g : WeightedLp α w hw p) :
    (f + g).toLp = f.toLp + g.toLp := rfl
@[simp] theorem WeightedLp.toLp_neg (f : WeightedLp α w hw p) : (-f).toLp = -f.toLp := rfl
@[simp] theorem WeightedLp.toLp_sub (f g : WeightedLp α w hw p) :
    (f - g).toLp = f.toLp - g.toLp := rfl
@[simp] theorem WeightedLp.toLp_smul (c : ℝ) (f : WeightedLp α w hw p) :
    (c • f).toLp = c • f.toLp := rfl
@[simp] theorem WeightedLp.toLp_nsmul (n : ℕ) (f : WeightedLp α w hw p) :
    (n • f).toLp = n • f.toLp := rfl
@[simp] theorem WeightedLp.toLp_zsmul (n : ℤ) (f : WeightedLp α w hw p) :
    (n • f).toLp = n • f.toLp := rfl

/-- Additive commutative group structure on `WeightedLp α w hw p`. -/
instance instAddCommGroupWeightedLp : AddCommGroup (WeightedLp α w hw p) :=
  Function.Injective.addCommGroup WeightedLp.toLp WeightedLp.toLp_injective
    WeightedLp.toLp_zero WeightedLp.toLp_add WeightedLp.toLp_neg WeightedLp.toLp_sub
    (fun f n ↦ WeightedLp.toLp_nsmul n f) (fun f n ↦ WeightedLp.toLp_zsmul n f)

/-- Real module structure on `WeightedLp α w hw p`. -/
instance instModuleWeightedLp : Module ℝ (WeightedLp α w hw p) :=
  Function.Injective.module ℝ
    ({ toFun := WeightedLp.toLp, map_zero' := WeightedLp.toLp_zero,
       map_add' := WeightedLp.toLp_add } : WeightedLp α w hw p →+ lp (fun _ : α ↦ ℝ) p)
    WeightedLp.toLp_injective WeightedLp.toLp_smul

/-- Underlying linear equivalence `WeightedLp α w hw p ≃ₗ[ℝ] lp (fun _ : α ↦ ℝ) p`. -/
@[expose] def weightedLpLinearEquiv (α : Type*) (w : α → ℝ) (hw : ∀ a, 0 < w a) (p : ℝ≥0∞) :
    WeightedLp α w hw p ≃ₗ[ℝ] lp (fun _ : α ↦ ℝ) p where
  toFun := WeightedLp.toLp
  invFun x := ⟨x⟩
  left_inv f := by cases f; rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp] theorem WeightedLp.zero_apply (a : α) : (0 : WeightedLp α w hw p) a = 0 := by
  rw [WeightedLp.apply_eq_toLp_div, WeightedLp.toLp_zero, lp.coeFn_zero, Pi.zero_apply, zero_div]
@[simp] theorem WeightedLp.add_apply (f g : WeightedLp α w hw p) (a : α) :
    (f + g) a = f a + g a := by
  rw [WeightedLp.apply_eq_toLp_div, WeightedLp.toLp_add, lp.coeFn_add, Pi.add_apply, add_div,
    ← WeightedLp.apply_eq_toLp_div, ← WeightedLp.apply_eq_toLp_div]
@[simp] theorem WeightedLp.neg_apply (f : WeightedLp α w hw p) (a : α) : (-f) a = -f a := by
  rw [WeightedLp.apply_eq_toLp_div, WeightedLp.toLp_neg, lp.coeFn_neg, Pi.neg_apply, neg_div,
    ← WeightedLp.apply_eq_toLp_div]
@[simp] theorem WeightedLp.sub_apply (f g : WeightedLp α w hw p) (a : α) :
    (f - g) a = f a - g a := by
  rw [WeightedLp.apply_eq_toLp_div, WeightedLp.toLp_sub, lp.coeFn_sub, Pi.sub_apply, sub_div,
    ← WeightedLp.apply_eq_toLp_div, ← WeightedLp.apply_eq_toLp_div]
@[simp] theorem WeightedLp.smul_apply (c : ℝ) (f : WeightedLp α w hw p) (a : α) :
    (c • f) a = c * f a := by
  rw [WeightedLp.apply_eq_toLp_div, WeightedLp.toLp_smul, lp.coeFn_smul, Pi.smul_apply,
    smul_eq_mul, mul_div_assoc, ← WeightedLp.apply_eq_toLp_div]

/-- Linear inclusion of finitely supported functions `α →₀ ℝ` into `WeightedLp α w hw p`. -/
def finsuppToWeightedLp (hw : ∀ a, 0 < w a) (p : ℝ≥0∞) :
    (α →₀ ℝ) →ₗ[ℝ] WeightedLp α w hw p where
  toFun f := ⟨⟨fun a ↦ f a * lpScaleWeight w p a, by
    refine Memℓp.of_exponent_ge (q := 0) ?_ (bot_le : 0 ≤ p)
    refine memℓp_zero (f.support.finite_toSet.subset fun a ha ↦ ?_)
    simp only [Set.mem_ofPred_eq, ne_eq, mul_eq_zero, not_or] at ha
    exact Finsupp.mem_support_iff.mpr ha.1⟩⟩
  map_add' f g := by
    apply WeightedLp.toLp_injective; ext a
    change (f + g) a * lpScaleWeight w p a = f a * lpScaleWeight w p a + g a * lpScaleWeight w p a
    simp [add_mul]
  map_smul' c f := by
    apply WeightedLp.toLp_injective; ext a
    change (c • f) a * lpScaleWeight w p a = c * (f a * lpScaleWeight w p a)
    simp [mul_assoc]

@[simp] theorem finsuppToWeightedLp_apply (hw : ∀ a, 0 < w a) (p : ℝ≥0∞)
    (f : α →₀ ℝ) (a : α) : finsuppToWeightedLp hw p f a = f a := by
  change f a * lpScaleWeight w p a / lpScaleWeight w p a = f a
  exact mul_div_cancel_right₀ (f a) (lpScaleWeight_ne_zero hw p a)

section Normed
variable [Fact (1 ≤ p)]

/-- Normed additive commutative group structure on `WeightedLp α w hw p` for `1 ≤ p`. -/
instance instNormedAddCommGroupWeightedLp : NormedAddCommGroup (WeightedLp α w hw p) :=
  NormedAddCommGroup.induced (WeightedLp α w hw p) (lp (fun _ : α ↦ ℝ) p)
    ({ toFun := WeightedLp.toLp, map_zero' := rfl, map_add' := fun _ _ ↦ rfl } :
      WeightedLp α w hw p →+ lp (fun _ : α ↦ ℝ) p) WeightedLp.toLp_injective

/-- Definitional identity `‖f‖ = ‖f.toLp‖` on `WeightedLp α w hw p`. -/
theorem WeightedLp.norm_def (f : WeightedLp α w hw p) : ‖f‖ = ‖f.toLp‖ := rfl
@[simp] theorem WeightedLp.norm_toLp (f : WeightedLp α w hw p) : ‖f.toLp‖ = ‖f‖ := rfl

/-- Normed real vector space structure on `WeightedLp α w hw p` for `1 ≤ p`. -/
instance instNormedSpaceWeightedLp : NormedSpace ℝ (WeightedLp α w hw p) where
  norm_smul_le c f := by
    rw [WeightedLp.norm_def, WeightedLp.toLp_smul, norm_smul, WeightedLp.norm_toLp]

end Normed

/-- Canonical linear isometric equivalence between `WeightedLp α w hw p` and
`lp (fun _ : α ↦ ℝ) p`. -/
@[expose] def weightedLpEquivLp (α : Type*) (w : α → ℝ) (hw : ∀ a, 0 < w a) (p : ℝ≥0∞)
    [Fact (1 ≤ p)] : WeightedLp α w hw p ≃ₗᵢ[ℝ] lp (fun _ : α ↦ ℝ) p :=
  { weightedLpLinearEquiv α w hw p with norm_map' _ := rfl }

@[simp] theorem weightedLpEquivLp_apply [Fact (1 ≤ p)] (f : WeightedLp α w hw p) :
    weightedLpEquivLp α w hw p f = f.toLp := rfl

@[simp] theorem weightedLpEquivLp_symm_toLp [Fact (1 ≤ p)] (x : lp (fun _ : α ↦ ℝ) p) :
    ((weightedLpEquivLp α w hw p).symm x).toLp = x := rfl

@[simp] theorem weightedLpEquivLp_symm_apply [Fact (1 ≤ p)] (x : lp (fun _ : α ↦ ℝ) p) (a : α) :
    (weightedLpEquivLp α w hw p).symm x a = x a / lpScaleWeight w p a := rfl

/-- Continuous point-evaluation functional `f ↦ f a` on `WeightedLp α w hw p`. -/
def weightedLpEvalCLM (hw : ∀ a, 0 < w a) (p : ℝ≥0∞) [Fact (1 ≤ p)] (a : α) :
    WeightedLp α w hw p →L[ℝ] ℝ :=
  ((lpScaleWeight w p a)⁻¹ • lp.evalCLM ℝ (fun _ : α ↦ ℝ) p a).comp
    (weightedLpEquivLp α w hw p).toContinuousLinearEquiv.toContinuousLinearMap

@[simp] theorem weightedLpEvalCLM_apply (hw : ∀ a, 0 < w a) (p : ℝ≥0∞) [Fact (1 ≤ p)] (a : α)
    (f : WeightedLp α w hw p) : weightedLpEvalCLM hw p a f = f a := by
  change (lpScaleWeight w p a)⁻¹ * f.toLp a = f.toLp a / lpScaleWeight w p a
  rw [div_eq_inv_mul]

section NormedTheorems
variable [Fact (1 ≤ p)]

/-- Completeness of `WeightedLp α w hw p` for `1 ≤ p`. -/
instance instCompleteSpaceWeightedLp : CompleteSpace (WeightedLp α w hw p) :=
  (weightedLpEquivLp α w hw p).toIsometryEquiv.completeSpace

/-- Coordinate `p`-th power rescaling identity `‖f.toLp a‖ ^ p.toReal = |f a| ^ p.toReal * w a`. -/
theorem abs_toLp_rpow_eq (hp : p ≠ ⊤) (f : WeightedLp α w hw p) (a : α) :
    ‖f.toLp a‖ ^ p.toReal = |f a| ^ p.toReal * w a := by
  have hp0 : 0 < p.toReal := ENNReal.toReal_pos (zero_lt_one.trans_le Fact.out).ne' hp
  rw [Real.norm_eq_abs, f.toLp_apply_eq_mul, lpScaleWeight_of_ne_top w hp, abs_mul,
    abs_of_pos (Real.rpow_pos_of_pos (hw a) _), Real.mul_rpow (abs_nonneg _)
      (Real.rpow_nonneg (hw a).le _), ← Real.rpow_mul (hw a).le, one_div_mul_cancel hp0.ne',
    Real.rpow_one]

/-- Summability of `a ↦ |f a| ^ p.toReal * w a` for every `f : WeightedLp α w hw p` (`p ≠ ⊤`). -/
theorem weightedLp_summable (hp : p ≠ ⊤) (f : WeightedLp α w hw p) :
    Summable (fun a ↦ |f a| ^ p.toReal * w a) := by
  have hp0 : 0 < p.toReal := ENNReal.toReal_pos (zero_lt_one.trans_le Fact.out).ne' hp
  simpa only [abs_toLp_rpow_eq hp f] using f.toLp.2.summable hp0

/-- Exact `ℓ^p(α, w)` norm formula for `p ≠ ⊤`. -/
theorem weightedLp_norm_eq (hp : p ≠ ⊤) (f : WeightedLp α w hw p) :
    ‖f‖ = (∑' a, |f a| ^ p.toReal * w a) ^ (1 / p.toReal) := by
  have hp0 : 0 < p.toReal := ENNReal.toReal_pos (zero_lt_one.trans_le Fact.out).ne' hp
  rw [← f.norm_toLp, lp.norm_eq_tsum_rpow hp0]; simp_rw [abs_toLp_rpow_eq hp f]

/-- Exact `p`-th power norm identity `‖f‖ ^ p.toReal = ∑' a, |f a| ^ p.toReal * w a` (`p ≠ ⊤`). -/
theorem weightedLp_norm_rpow_eq (hp : p ≠ ⊤) (f : WeightedLp α w hw p) :
    ‖f‖ ^ p.toReal = ∑' a, |f a| ^ p.toReal * w a := by
  have hp0 : 0 < p.toReal := ENNReal.toReal_pos (zero_lt_one.trans_le Fact.out).ne' hp
  rw [← f.norm_toLp, lp.norm_rpow_eq_tsum hp0]; simp_rw [abs_toLp_rpow_eq hp f]

/-- Exact `ℓ^∞(α, w)` norm formula `‖f‖ = ⨆ a, |f a| * w a`. -/
theorem weightedLp_norm_top_eq (f : WeightedLp α w hw ⊤) :
    ‖f‖ = ⨆ a, |f a| * w a := by
  rw [← f.norm_toLp, lp.norm_eq_ciSup]; congr 1; ext a
  rw [Real.norm_eq_abs, f.toLp_apply_eq_mul, lpScaleWeight_top, abs_mul, abs_of_pos (hw a)]

/-- Constructor building an element of `WeightedLp α w hw p` (`p ≠ ⊤`) from a summable function. -/
def weightedLpOfFun (hw : ∀ a, 0 < w a) (hp : p ≠ ⊤) (f : α → ℝ)
    (hf : Summable (fun a ↦ |f a| ^ p.toReal * w a)) : WeightedLp α w hw p :=
  ⟨⟨fun a ↦ f a * lpScaleWeight w p a, by
    have hp0 : 0 < p.toReal := ENNReal.toReal_pos (zero_lt_one.trans_le Fact.out).ne' hp
    refine (memℓp_gen_iff hp0).mpr (hf.congr fun a ↦ ?_)
    rw [Real.norm_eq_abs, lpScaleWeight_of_ne_top w hp, abs_mul,
      abs_of_pos (Real.rpow_pos_of_pos (hw a) _), Real.mul_rpow (abs_nonneg _)
        (Real.rpow_nonneg (hw a).le _), ← Real.rpow_mul (hw a).le, one_div_mul_cancel hp0.ne',
      Real.rpow_one]⟩⟩

@[simp] theorem weightedLpOfFun_apply (hw : ∀ a, 0 < w a) (hp : p ≠ ⊤) (f : α → ℝ)
    (hf : Summable (fun a ↦ |f a| ^ p.toReal * w a)) (a : α) :
    weightedLpOfFun hw hp f hf a = f a :=
  mul_div_cancel_right₀ (f a) (lpScaleWeight_ne_zero hw p a)

/-- Constructor building an element of `WeightedLp α w hw ⊤` from a bounded function. -/
def weightedLpTopOfFun (hw : ∀ a, 0 < w a) (f : α → ℝ)
    (hf : BddAbove (Set.range fun a ↦ |f a| * w a)) : WeightedLp α w hw ⊤ :=
  ⟨⟨fun a ↦ f a * lpScaleWeight w ⊤ a, memℓp_infty <| by
    have hfun : (fun a ↦ ‖f a * lpScaleWeight w ⊤ a‖) = fun a ↦ |f a| * w a := by
      ext a; rw [Real.norm_eq_abs, lpScaleWeight_top, abs_mul, abs_of_pos (hw a)]
    rwa [hfun]⟩⟩

@[simp] theorem weightedLpTopOfFun_apply (hw : ∀ a, 0 < w a) (f : α → ℝ)
    (hf : BddAbove (Set.range fun a ↦ |f a| * w a)) (a : α) :
    weightedLpTopOfFun hw f hf a = f a :=
  mul_div_cancel_right₀ (f a) (lpScaleWeight_ne_zero hw ⊤ a)

/-- Finitely supported functions are dense in `WeightedLp α w hw p` whenever `p ≠ ⊤`. -/
theorem denseRange_finsuppToWeightedLp (hw : ∀ a, 0 < w a) (hp : p ≠ ⊤) :
    DenseRange (finsuppToWeightedLp hw p) := by
  classical
  intro g
  have hg : (weightedLpEquivLp α w hw p).symm g.toLp = g := by cases g; rfl
  have hhas : Tendsto (fun s : Finset α ↦ ∑ a ∈ s, lp.single p a (g.toLp a))
      atTop (𝓝 g.toLp) := lp.hasSum_single hp g.toLp
  have hlim : Tendsto (fun s : Finset α ↦ (weightedLpEquivLp α w hw p).symm
      (∑ a ∈ s, lp.single p a (g.toLp a))) atTop (𝓝 g) := by
    rw [← hg]; exact ((weightedLpEquivLp α w hw p).symm.continuous.tendsto g.toLp).comp hhas
  refine mem_closure_of_tendsto hlim (Eventually.of_forall fun s ↦ ?_)
  refine ⟨∑ a ∈ s, Finsupp.single a (g a), ?_⟩
  ext b
  rw [finsuppToWeightedLp_apply, weightedLpEquivLp_symm_apply, lp.coeFn_sum, Finset.sum_apply]
  have hfsum : (∑ a ∈ s, Finsupp.single a (g a)) b = ∑ a ∈ s, Finsupp.single a (g a) b := by
    induction s using Finset.cons_induction with
    | empty => rfl
    | cons a t hat ih => rw [Finset.sum_cons, Finsupp.add_apply, ih, Finset.sum_cons]
  rw [hfsum]; simp only [lp.coeFn_single, Pi.single_apply, Finsupp.single_apply]
  rw [Finset.sum_ite_eq' s b, Finset.sum_ite_eq s b]
  by_cases hb : b ∈ s <;> simp [hb, WeightedLp.apply_eq_toLp_div]

/-- Reflexivity of `WeightedLp α w hw p` for `1 < p < ⊤`. -/
theorem weightedLp_surjective_inclusionInDoubleDual (hw : ∀ a, 0 < w a) (hp₁ : 1 < p)
    (hp : p ≠ ⊤) : Function.Surjective (inclusionInDoubleDual ℝ (WeightedLp α w hw p)) :=
  (weightedLpEquivLp α w hw p).toContinuousLinearEquiv.surjective_inclusionInDoubleDual_iff.mpr
    (lp.surjective_inclusionInDoubleDual hp₁ hp)

/-- Separability of `WeightedLp α w hw p` on a countable index type `α` when `p ≠ ⊤`. -/
theorem weightedLp_separableSpace [Countable α] (hw : ∀ a, 0 < w a) (hp : p ≠ ⊤) :
    TopologicalSpace.SeparableSpace (WeightedLp α w hw p) := by
  have : TopologicalSpace.SeparableSpace (lp (fun _ : α ↦ ℝ) p) := lp.separableSpace hp
  exact (weightedLpEquivLp α w hw p).symm.surjective.denseRange.separableSpace
    (weightedLpEquivLp α w hw p).symm.continuous

end NormedTheorems

end WeightedLpAPI

/-- Dedicated weighted Hilbert sequence space `ℓ^2(α, w)` over `ℝ`, defined directly as
`WeightedLp α w hw 2` so all `ℓ^p` and Hilbert structures share one carrier. -/
abbrev WeightedL2 (α : Type*) (w : α → ℝ) (hw : ∀ a, 0 < w a) := WeightedLp α w hw 2

section WeightedL2API

variable {α : Type*} {w : α → ℝ} {hw : ∀ a, 0 < w a}

/-- Real inner product space structure on `WeightedL2 α w hw`, transported from
`lp (fun _ : α ↦ ℝ) 2`. -/
instance instInnerProductSpaceWeightedL2 : InnerProductSpace ℝ (WeightedL2 α w hw) where
  inner f g := ⟪f.toLp, g.toLp⟫_ℝ
  norm_sq_eq_re_inner f := by rw [WeightedLp.norm_def]; exact norm_sq_eq_re_inner (𝕜 := ℝ) f.toLp
  conj_inner_symm f g := inner_conj_symm f.toLp g.toLp
  add_left f g h := inner_add_left f.toLp g.toLp h.toLp
  smul_left f g c := inner_smul_left f.toLp g.toLp c

/-- Definitional inner product identity `⟪f, g⟫_ℝ = ⟪f.toLp, g.toLp⟫_ℝ` on `WeightedL2`. -/
theorem WeightedL2.inner_eq_toLp (f g : WeightedL2 α w hw) :
    ⟪f, g⟫_ℝ = ⟪f.toLp, g.toLp⟫_ℝ := rfl

private lemma toLp2_inner_term_eq (f g : WeightedL2 α w hw) (a : α) :
    ⟪f.toLp a, g.toLp a⟫_ℝ = w a * f a * g a := by
  rw [real_inner_eq_re_inner, RCLike.inner_apply, conj_trivial, RCLike.re_to_real,
    f.toLp_apply_eq_mul, g.toLp_apply_eq_mul, lpScaleWeight_of_ne_top w (by norm_num)]
  simp only [ENNReal.toReal_ofNat, ← Real.sqrt_eq_rpow]
  calc g a * Real.sqrt (w a) * (f a * Real.sqrt (w a))
      = (Real.sqrt (w a) * Real.sqrt (w a)) * f a * g a := by ring
    _ = w a * f a * g a := by rw [Real.mul_self_sqrt (hw a).le]

/-- Summability of `a ↦ w a * f a * g a` on `WeightedL2 α w hw`. -/
theorem weightedL2_summable_inner (f g : WeightedL2 α w hw) :
    Summable (fun a ↦ w a * f a * g a) := by
  simpa only [toLp2_inner_term_eq f g] using lp.summable_inner (𝕜 := ℝ) f.toLp g.toLp

/-- Exact inner product formula `⟪f, g⟫_ℝ = ∑' a, w a * f a * g a` on `WeightedL2 α w hw`. -/
@[simp] theorem weightedL2_inner_eq (f g : WeightedL2 α w hw) :
    ⟪f, g⟫_ℝ = ∑' a, w a * f a * g a := by
  rw [WeightedL2.inner_eq_toLp, lp.inner_eq_tsum]; simp_rw [toLp2_inner_term_eq f g]

/-- Summability of `a ↦ w a * (f a) ^ 2` for every `f : WeightedL2 α w hw`. -/
theorem weightedL2_summable_sq (f : WeightedL2 α w hw) :
    Summable (fun a ↦ w a * (f a) ^ 2) := by
  simpa only [sq, mul_assoc] using weightedL2_summable_inner f f

/-- Exact squared norm formula `‖f‖ ^ 2 = ∑' a, w a * (f a) ^ 2` on `WeightedL2 α w hw`. -/
theorem weightedL2_norm_sq_eq (f : WeightedL2 α w hw) :
    ‖f‖ ^ 2 = ∑' a, w a * (f a) ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, weightedL2_inner_eq]; simp_rw [sq, mul_assoc]

/-- Pointwise bound `|f a| ≤ (Real.sqrt (w a))⁻¹ * ‖f‖` for `f : WeightedL2 α w hw`. -/
theorem weightedL2_abs_apply_le (f : WeightedL2 α w hw) (a : α) :
    |f a| ≤ (Real.sqrt (w a))⁻¹ * ‖f‖ := by
  have h1 : ‖f.toLp a‖ ≤ ‖f.toLp‖ := lp.norm_apply_le_norm (by norm_num) f.toLp a
  rw [Real.norm_eq_abs, f.toLp_apply_eq_mul, lpScaleWeight_of_ne_top w (by norm_num),
    ENNReal.toReal_ofNat, ← Real.sqrt_eq_rpow, abs_mul, abs_of_pos (Real.sqrt_pos.mpr (hw a)),
    f.norm_toLp] at h1
  exact (le_inv_mul_iff₀' (Real.sqrt_pos.mpr (hw a))).mpr h1

/-- Weak convergence in `WeightedL2 α w hw` implies pointwise convergence at every coordinate. -/
theorem weightedL2_tendsto_apply_of_tendsto_toWeakSpace {u : ℕ → WeightedL2 α w hw}
    {u₀ : WeightedL2 α w hw}
    (hu : Tendsto (toWeakSpace ℝ (WeightedL2 α w hw) ∘ u) atTop
      (𝓝 (toWeakSpace ℝ (WeightedL2 α w hw) u₀))) (a : α) :
    Tendsto (fun n ↦ u n a) atTop (𝓝 (u₀ a)) := by
  simpa using TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.mp hu
    (weightedLpEvalCLM hw 2 a)

/-- Constructor building an element of `WeightedL2 α w hw` from a summable function. -/
def weightedL2OfFun (hw : ∀ a, 0 < w a) (f : α → ℝ)
    (hf : Summable (fun a ↦ w a * (f a) ^ 2)) : WeightedL2 α w hw :=
  weightedLpOfFun hw (by norm_num) f <| hf.congr fun a ↦ by
    rw [ENNReal.toReal_ofNat, Real.rpow_two, sq_abs, mul_comm]

@[simp] theorem weightedL2OfFun_apply (hw : ∀ a, 0 < w a) (f : α → ℝ)
    (hf : Summable (fun a ↦ w a * (f a) ^ 2)) (a : α) :
    weightedL2OfFun hw f hf a = f a :=
  weightedLpOfFun_apply hw (by norm_num) f _ a

/-- Linear inclusion of finitely supported functions `α →₀ ℝ` into `WeightedL2 α w hw`. -/
abbrev finsuppToWeightedL2 (hw : ∀ a, 0 < w a) : (α →₀ ℝ) →ₗ[ℝ] WeightedL2 α w hw :=
  finsuppToWeightedLp hw 2

end WeightedL2API

/-- Weighted edge sequence space `ℓ^p(E, ρ)` on a weighted digraph `G`. -/
abbrev EdgeLp {V : Type*} (G : WeightedDigraph V) (p : ℝ≥0∞) :=
  WeightedLp G.edgeSet G.ρ G.ρ_pos p

/-- Weighted vertex sequence space `ℓ^p(V, μ)` on a weighted digraph `G`. -/
abbrev VertexLp {V : Type*} (G : WeightedDigraph V) (p : ℝ≥0∞) :=
  WeightedLp V G.μ G.μ_pos p

/-- Weighted edge Hilbert space `ℓ^2(E, ρ)` on a weighted digraph `G`. -/
abbrev EdgeL2 {V : Type*} (G : WeightedDigraph V) := WeightedL2 G.edgeSet G.ρ G.ρ_pos

/-- Weighted vertex Hilbert space `ℓ^2(V, μ)` on a weighted digraph `G`. -/
abbrev VertexL2 {V : Type*} (G : WeightedDigraph V) := WeightedL2 V G.μ G.μ_pos

/-! ### Part 3: Difference Operator and Discrete Sobolev Spaces -/

section DifferenceAndSobolev

variable {V : Type u}

/-- Linear difference operator `ℐᵀ : (V → ℝ) →ₗ[ℝ] (G.edgeSet → ℝ)` sending `φ` to
`e ↦ φ e.1.2 - φ e.1.1 = φ(e₊) - φ(e₋)`. -/
@[expose] def diffOp (G : WeightedDigraph V) : (V → ℝ) →ₗ[ℝ] (G.edgeSet → ℝ) where
  toFun φ e := φ e.1.2 - φ e.1.1
  map_add' _ _ := by ext e; simp; ring
  map_smul' _ _ := by ext e; simp [mul_sub]

@[simp] theorem diffOp_apply {G : WeightedDigraph V} (φ : V → ℝ) (e : G.edgeSet) :
    diffOp G φ e = φ e.1.2 - φ e.1.1 := rfl

/-- Incidence-sum formula `diffOp G φ e = ∑' v, (etaMinus v e - etaPlus v e) * φ v`. -/
theorem diffOp_eq_tsum_incidence {G : WeightedDigraph V} (φ : V → ℝ) (e : G.edgeSet) :
    diffOp G φ e = ∑' v : V, (etaMinus v e - etaPlus v e) * φ v := by
  classical
  let s : Finset V := {e.1.1, e.1.2}
  rw [tsum_eq_sum (s := s) fun v hv ↦ by
    have h1 : e.1.1 ≠ v := fun h ↦ hv (by simp [s, h])
    have h2 : e.1.2 ≠ v := fun h ↦ hv (by simp [s, h])
    simp [h1, h2]]
  by_cases heq : e.1.1 = e.1.2
  · simp [s, heq]
  · rw [Finset.sum_pair heq]; simp [heq, Ne.symm heq]; ring

/-- On a locally finite graph, every finitely supported vertex function has edge difference
`diffOp G φ` with summable weighted `p`-th power (`1 ≤ p < ⊤`). -/
theorem summable_diffOp_finsupp {G : WeightedDigraph V} (hG : G.IsLocallyFinite)
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ⊤) (φ : V →₀ ℝ) :
    Summable (fun e : G.edgeSet ↦ |diffOp G φ e| ^ p.toReal * G.ρ e) := by
  have hp0 : 0 < p.toReal := ENNReal.toReal_pos (zero_lt_one.trans_le Fact.out).ne' hp
  set M : ℝ := ∑ v ∈ φ.support, |φ v|
  have hM0 : 0 ≤ M := Finset.sum_nonneg fun u _ ↦ abs_nonneg (φ u)
  have h2M : 0 ≤ (2 * M) ^ p.toReal := Real.rpow_nonneg (by linarith) _
  have hbound : Summable (fun e : G.edgeSet ↦
      ∑ v ∈ φ.support, (2 * M) ^ p.toReal * (etaPlus v e + etaMinus v e) * G.ρ e) := by
    refine summable_sum fun v _ ↦ ?_
    have hv : Summable (fun e : G.edgeSet ↦ (etaPlus v e + etaMinus v e) * G.ρ e) := by
      simpa only [add_mul] using (hG.1 v).add (hG.2 v)
    simpa only [mul_assoc] using hv.mul_left ((2 * M) ^ p.toReal)
  refine Summable.of_nonneg_of_le
    (fun e ↦ mul_nonneg (Real.rpow_nonneg (abs_nonneg _) _) (G.ρ_nonneg e)) (fun e ↦ ?_) hbound
  by_cases hmem : e.1.1 ∈ φ.support ∨ e.1.2 ∈ φ.support
  · have habs1 : |φ e.1.1| ≤ M := by
      by_cases h1 : e.1.1 ∈ φ.support
      · exact Finset.single_le_sum (fun u _ ↦ abs_nonneg (φ u)) h1
      · simp [Finsupp.notMem_support_iff.mp h1, hM0]
    have habs2 : |φ e.1.2| ≤ M := by
      by_cases h2 : e.1.2 ∈ φ.support
      · exact Finset.single_le_sum (fun u _ ↦ abs_nonneg (φ u)) h2
      · simp [Finsupp.notMem_support_iff.mp h2, hM0]
    have hrpow : |diffOp G φ e| ^ p.toReal ≤ (2 * M) ^ p.toReal :=
      Real.rpow_le_rpow (abs_nonneg _)
        ((abs_sub _ _).trans (by linarith : |φ e.1.2| + |φ e.1.1| ≤ 2 * M)) hp0.le
    have h1 : (1 : ℝ) ≤ ∑ v ∈ φ.support, (etaPlus v e + etaMinus v e) := by
      rcases hmem with h1 | h2
      · refine le_trans ?_ (Finset.single_le_sum
          (fun v _ ↦ add_nonneg (etaPlus_nonneg v e) (etaMinus_nonneg v e)) h1)
        linarith [etaPlus_of_eq (e := e) rfl, etaMinus_nonneg e.1.1 e]
      · refine le_trans ?_ (Finset.single_le_sum
          (fun v _ ↦ add_nonneg (etaPlus_nonneg v e) (etaMinus_nonneg v e)) h2)
        linarith [etaMinus_of_eq (e := e) rfl, etaPlus_nonneg e.1.2 e]
    calc |diffOp G φ e| ^ p.toReal * G.ρ e
        ≤ (2 * M) ^ p.toReal * 1 * G.ρ e := by
          rw [mul_one]; exact mul_le_mul_of_nonneg_right hrpow (G.ρ_nonneg e)
      _ ≤ (2 * M) ^ p.toReal * (∑ v ∈ φ.support, (etaPlus v e + etaMinus v e)) * G.ρ e :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1 h2M) (G.ρ_nonneg e)
      _ = ∑ v ∈ φ.support, (2 * M) ^ p.toReal * (etaPlus v e + etaMinus v e) * G.ρ e := by
          rw [Finset.mul_sum, Finset.sum_mul]
  · rw [not_or] at hmem
    have h0 : diffOp G φ e = 0 := by
      simp [Finsupp.notMem_support_iff.mp hmem.1, Finsupp.notMem_support_iff.mp hmem.2]
    rw [h0, abs_zero, Real.zero_rpow hp0.ne', zero_mul]
    exact Finset.sum_nonneg fun v _ ↦
      mul_nonneg (mul_nonneg h2M (add_nonneg (etaPlus_nonneg v e) (etaMinus_nonneg v e)))
        (G.ρ_nonneg e)

/-- On a locally finite graph, every finitely supported vertex function has bounded weighted edge
differences `|diffOp G φ e| * G.ρ e`. -/
theorem bddAbove_diffOp_finsupp_top {G : WeightedDigraph V} (hG : G.IsLocallyFinite)
    (φ : V →₀ ℝ) : BddAbove (Set.range fun e : G.edgeSet ↦ |diffOp G φ e| * G.ρ e) := by
  have hs := summable_diffOp_finsupp (p := 1) hG (by norm_num) φ
  simpa using hs.tendsto_cofinite_zero.bddAbove_range_of_cofinite

private def graphW1pEdgeFunctional (G : WeightedDigraph V) (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (e : G.edgeSet) : WithLp p (VertexLp G p × EdgeLp G p) →L[ℝ] ℝ :=
  (weightedLpEvalCLM G.ρ_pos p e).comp (WithLp.sndL p ℝ (VertexLp G p) (EdgeLp G p)) -
    (weightedLpEvalCLM G.μ_pos p e.1.2 - weightedLpEvalCLM G.μ_pos p e.1.1).comp
      (WithLp.fstL p ℝ (VertexLp G p) (EdgeLp G p))

/-- Closed graph subspace inside `WithLp p (VertexLp G p × EdgeLp G p)` where `ψ = diffOp G φ`. -/
def graphW1pSubmodule (G : WeightedDigraph V) (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    Submodule ℝ (WithLp p (VertexLp G p × EdgeLp G p)) :=
  ⨅ e : G.edgeSet, LinearMap.ker (graphW1pEdgeFunctional G p e).toLinearMap

/-- Closedness of `graphW1pSubmodule G p` inside `WithLp p (VertexLp G p × EdgeLp G p)`. -/
theorem isClosed_graphW1pSubmodule (G : WeightedDigraph V) (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    IsClosed (graphW1pSubmodule G p : Set (WithLp p (VertexLp G p × EdgeLp G p))) := by
  have hcoe : (graphW1pSubmodule G p : Set (WithLp p (VertexLp G p × EdgeLp G p))) =
      ⋂ e : G.edgeSet, (LinearMap.ker (graphW1pEdgeFunctional G p e).toLinearMap : Set _) := by
    ext z; simp [graphW1pSubmodule]
  rw [hcoe]
  exact isClosed_iInter fun e ↦ ContinuousLinearMap.isClosed_ker (graphW1pEdgeFunctional G p e)

/-- Membership criterion for `graphW1pSubmodule G p`. -/
theorem mem_graphW1pSubmodule_iff {G : WeightedDigraph V} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (z : WithLp p (VertexLp G p × EdgeLp G p)) :
    z ∈ graphW1pSubmodule G p ↔ ∀ e : G.edgeSet, z.snd e = diffOp G z.fst e := by
  simp [graphW1pSubmodule, graphW1pEdgeFunctional, sub_eq_zero]

/-- Discrete Banach Sobolev space `W^{1,p}_{ρ,μ}(V)` (`1 ≤ p ≤ ∞`). -/
structure GraphW1p (G : WeightedDigraph V) (p : ℝ≥0∞) [Fact (1 ≤ p)] where
  /-- Underlying element of `graphW1pSubmodule G p`. -/
  val : graphW1pSubmodule G p

section GraphW1pAPI
variable {G : WeightedDigraph V} {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- Injectivity of `GraphW1p.val`. -/
theorem GraphW1p.val_injective :
    Function.Injective (GraphW1p.val : GraphW1p G p → graphW1pSubmodule G p) := by
  rintro ⟨u⟩ ⟨v⟩ h; congr

/-- Pointwise vertex evaluation on `GraphW1p G p`. -/
instance instFunLikeGraphW1p : FunLike (GraphW1p G p) V ℝ where
  coe u v := u.val.1.fst v
  coe_injective u₁ u₂ h := by
    apply GraphW1p.val_injective; apply Subtype.ext
    refine (WithLp.ext_iff p).mpr
      (Prod.ext (WeightedLp.ext (congr_fun h)) (WeightedLp.ext fun e ↦ ?_))
    change u₁.val.1.snd e = u₂.val.1.snd e
    rw [(mem_graphW1pSubmodule_iff u₁.val.1).mp u₁.val.2 e,
      (mem_graphW1pSubmodule_iff u₂.val.1).mp u₂.val.2 e]
    simp [congr_fun h e.1.2, congr_fun h e.1.1]

@[ext] theorem GraphW1p.ext {u₁ u₂ : GraphW1p G p} (h : ∀ v, u₁ v = u₂ v) : u₁ = u₂ :=
  DFunLike.ext u₁ u₂ h

/-- Zero element of `GraphW1p G p`. -/
instance instZeroGraphW1p : Zero (GraphW1p G p) := ⟨⟨0⟩⟩
/-- Addition on `GraphW1p G p`. -/
instance instAddGraphW1p : Add (GraphW1p G p) := ⟨fun u v ↦ ⟨u.val + v.val⟩⟩
/-- Negation on `GraphW1p G p`. -/
instance instNegGraphW1p : Neg (GraphW1p G p) := ⟨fun u ↦ ⟨-u.val⟩⟩
/-- Subtraction on `GraphW1p G p`. -/
instance instSubGraphW1p : Sub (GraphW1p G p) := ⟨fun u v ↦ ⟨u.val - v.val⟩⟩
/-- Real scalar multiplication on `GraphW1p G p`. -/
instance instSMulRealGraphW1p : SMul ℝ (GraphW1p G p) := ⟨fun c u ↦ ⟨c • u.val⟩⟩
/-- Natural-number scalar multiplication on `GraphW1p G p`. -/
instance instSMulNatGraphW1p : SMul ℕ (GraphW1p G p) := ⟨fun n u ↦ ⟨n • u.val⟩⟩
/-- Integer scalar multiplication on `GraphW1p G p`. -/
instance instSMulIntGraphW1p : SMul ℤ (GraphW1p G p) := ⟨fun n u ↦ ⟨n • u.val⟩⟩

@[simp] theorem GraphW1p.val_zero : (0 : GraphW1p G p).val = 0 := rfl
@[simp] theorem GraphW1p.val_add (u v : GraphW1p G p) : (u + v).val = u.val + v.val := rfl
@[simp] theorem GraphW1p.val_neg (u : GraphW1p G p) : (-u).val = -u.val := rfl
@[simp] theorem GraphW1p.val_sub (u v : GraphW1p G p) : (u - v).val = u.val - v.val := rfl
@[simp] theorem GraphW1p.val_smul (c : ℝ) (u : GraphW1p G p) : (c • u).val = c • u.val := rfl
@[simp] theorem GraphW1p.val_nsmul (n : ℕ) (u : GraphW1p G p) : (n • u).val = n • u.val := rfl
@[simp] theorem GraphW1p.val_zsmul (n : ℤ) (u : GraphW1p G p) : (n • u).val = n • u.val := rfl

/-- Additive commutative group structure on `GraphW1p G p`. -/
instance instAddCommGroupGraphW1p : AddCommGroup (GraphW1p G p) :=
  Function.Injective.addCommGroup GraphW1p.val GraphW1p.val_injective
    GraphW1p.val_zero GraphW1p.val_add GraphW1p.val_neg GraphW1p.val_sub
    (fun u n ↦ GraphW1p.val_nsmul n u) (fun u n ↦ GraphW1p.val_zsmul n u)

/-- Real module structure on `GraphW1p G p`. -/
instance instModuleGraphW1p : Module ℝ (GraphW1p G p) :=
  Function.Injective.module ℝ
    ({ toFun := GraphW1p.val, map_zero' := GraphW1p.val_zero,
       map_add' := GraphW1p.val_add } : GraphW1p G p →+ graphW1pSubmodule G p)
    GraphW1p.val_injective GraphW1p.val_smul

/-- Normed additive commutative group structure on `GraphW1p G p`. -/
instance instNormedAddCommGroupGraphW1p : NormedAddCommGroup (GraphW1p G p) :=
  NormedAddCommGroup.induced (GraphW1p G p) (graphW1pSubmodule G p)
    ({ toFun := GraphW1p.val, map_zero' := rfl, map_add' := fun _ _ ↦ rfl } :
      GraphW1p G p →+ graphW1pSubmodule G p) GraphW1p.val_injective

/-- Definitional norm identity `‖u‖ = ‖u.val‖` on `GraphW1p G p`. -/
theorem GraphW1p.norm_def (u : GraphW1p G p) : ‖u‖ = ‖u.val‖ := rfl

/-- Normed real vector space structure on `GraphW1p G p`. -/
instance instNormedSpaceGraphW1p : NormedSpace ℝ (GraphW1p G p) where
  norm_smul_le c u := by rw [GraphW1p.norm_def, GraphW1p.val_smul, norm_smul]; rfl

end GraphW1pAPI

/-- Linear isometric equivalence between `GraphW1p G p` and `graphW1pSubmodule G p`. -/
@[expose] def graphW1pEquivSubmodule (G : WeightedDigraph V) (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    GraphW1p G p ≃ₗᵢ[ℝ] graphW1pSubmodule G p where
  toFun := GraphW1p.val
  invFun z := ⟨z⟩
  left_inv u := by cases u; rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  norm_map' _ := rfl

/-- Completeness of `GraphW1p G p`. -/
instance instCompleteSpaceGraphW1p {G : WeightedDigraph V} {p : ℝ≥0∞} [Fact (1 ≤ p)] :
    CompleteSpace (GraphW1p G p) := by
  have : IsClosed (graphW1pSubmodule G p : Set (WithLp p (VertexLp G p × EdgeLp G p))) :=
    isClosed_graphW1pSubmodule G p
  exact (graphW1pEquivSubmodule G p).toIsometryEquiv.completeSpace

@[simp] theorem GraphW1p.zero_apply {G : WeightedDigraph V} {p : ℝ≥0∞} [Fact (1 ≤ p)] (v : V) :
    (0 : GraphW1p G p) v = 0 := by change (0 : VertexLp G p) v = 0; simp
@[simp] theorem GraphW1p.add_apply {G : WeightedDigraph V} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (u₁ u₂ : GraphW1p G p) (v : V) : (u₁ + u₂) v = u₁ v + u₂ v := by
  change (u₁.val.1.fst + u₂.val.1.fst) v = u₁.val.1.fst v + u₂.val.1.fst v; simp
@[simp] theorem GraphW1p.neg_apply {G : WeightedDigraph V} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (u : GraphW1p G p) (v : V) : (-u) v = -u v := by
  change (-u.val.1.fst) v = -u.val.1.fst v; simp
@[simp] theorem GraphW1p.sub_apply {G : WeightedDigraph V} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (u₁ u₂ : GraphW1p G p) (v : V) : (u₁ - u₂) v = u₁ v - u₂ v := by
  change (u₁.val.1.fst - u₂.val.1.fst) v = u₁.val.1.fst v - u₂.val.1.fst v; simp
@[simp] theorem GraphW1p.smul_apply {G : WeightedDigraph V} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (c : ℝ) (u : GraphW1p G p) (v : V) : (c • u) v = c * u v := by
  change (c • u.val.1.fst) v = c * u.val.1.fst v; simp

/-- Continuous linear embedding of `GraphW1p G p` into `VertexLp G p`. -/
@[expose] def graphW1pToVertexLp (G : WeightedDigraph V) (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    GraphW1p G p →L[ℝ] VertexLp G p :=
  (WithLp.fstL p ℝ (VertexLp G p) (EdgeLp G p)).comp
    ((graphW1pSubmodule G p).subtypeL.comp
      (graphW1pEquivSubmodule G p).toLinearIsometry.toContinuousLinearMap)

@[simp] theorem graphW1pToVertexLp_apply {G : WeightedDigraph V} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (u : GraphW1p G p) (v : V) : graphW1pToVertexLp G p u v = u v := rfl

/-- Contraction bound `‖graphW1pToVertexLp G p u‖ ≤ ‖u‖`. -/
theorem norm_graphW1pToVertexLp_le {G : WeightedDigraph V} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (u : GraphW1p G p) : ‖graphW1pToVertexLp G p u‖ ≤ ‖u‖ :=
  WithLp.norm_fst_le (p := p) (α := VertexLp G p) (β := EdgeLp G p) u.val.1

/-- Continuous linear difference map `GraphW1p G p →L[ℝ] EdgeLp G p`. -/
@[expose] def graphW1pDiffLp (G : WeightedDigraph V) (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    GraphW1p G p →L[ℝ] EdgeLp G p :=
  (WithLp.sndL p ℝ (VertexLp G p) (EdgeLp G p)).comp
    ((graphW1pSubmodule G p).subtypeL.comp
      (graphW1pEquivSubmodule G p).toLinearIsometry.toContinuousLinearMap)

@[simp] theorem graphW1pDiffLp_apply {G : WeightedDigraph V} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (u : GraphW1p G p) (e : G.edgeSet) : graphW1pDiffLp G p u e = diffOp G u e :=
  (mem_graphW1pSubmodule_iff u.val.1).mp u.val.2 e

/-- Contraction bound `‖graphW1pDiffLp G p u‖ ≤ ‖u‖`. -/
theorem norm_graphW1pDiffLp_le {G : WeightedDigraph V} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (u : GraphW1p G p) : ‖graphW1pDiffLp G p u‖ ≤ ‖u‖ :=
  WithLp.norm_snd_le (p := p) (α := VertexLp G p) (β := EdgeLp G p) u.val.1

/-- Exact `W^{1,p}_{ρ,μ}(V)` norm formula (`p ≠ ⊤`). -/
theorem graphW1p_norm_eq {G : WeightedDigraph V} {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ⊤)
    (u : GraphW1p G p) :
    ‖u‖ = (‖graphW1pToVertexLp G p u‖ ^ p.toReal +
      ‖graphW1pDiffLp G p u‖ ^ p.toReal) ^ (1 / p.toReal) :=
  WithLp.prod_norm_eq_add (ENNReal.toReal_pos (zero_lt_one.trans_le Fact.out).ne' hp) u.val.1

/-- Exact `W^{1,∞}_{ρ,μ}(V)` norm formula `max ‖φ‖_{ℓ^∞(V,μ)} ‖ℐᵀ φ‖_{ℓ^∞(E,ρ)}`. -/
theorem graphW1p_norm_top_eq {G : WeightedDigraph V} (u : GraphW1p G ⊤) :
    ‖u‖ = max ‖graphW1pToVertexLp G ⊤ u‖ ‖graphW1pDiffLp G ⊤ u‖ :=
  WithLp.prod_norm_eq_sup u.val.1

private lemma prod_lp_summable {α β : Type*} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp : p ≠ ⊤) (f : lp (fun _ : α ↦ ℝ) p) (g : lp (fun _ : β ↦ ℝ) p) :
    Summable (fun i : α ⊕ β ↦ ‖Sum.elim f g i‖ ^ p.toReal) := by
  have hp0 : 0 < p.toReal := ENNReal.toReal_pos (zero_lt_one.trans_le Fact.out).ne' hp
  exact Summable.sum (fun i ↦ ‖Sum.elim f g i‖ ^ p.toReal)
    (f.2.summable hp0) (g.2.summable hp0)

private def prodLpEquivSumLp {α β : Type*} (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    WithLp p (lp (fun _ : α ↦ ℝ) p × lp (fun _ : β ↦ ℝ) p) ≃ₗᵢ[ℝ]
      lp (fun _ : α ⊕ β ↦ ℝ) p where
  toFun z := ⟨Sum.elim z.fst z.snd, by
    rcases eq_or_ne p ⊤ with rfl | hp
    · obtain ⟨C₁, hC₁⟩ := z.fst.2.bddAbove; obtain ⟨C₂, hC₂⟩ := z.snd.2.bddAbove
      refine memℓp_infty ⟨max C₁ C₂, ?_⟩
      rintro _ ⟨i | j, rfl⟩
      · exact (hC₁ ⟨i, rfl⟩).trans (le_max_left _ _)
      · exact (hC₂ ⟨j, rfl⟩).trans (le_max_right _ _)
    · have hp0 : 0 < p.toReal := ENNReal.toReal_pos (zero_lt_one.trans_le Fact.out).ne' hp
      exact (memℓp_gen_iff hp0).mpr (prod_lp_summable hp z.fst z.snd)⟩
  invFun w := WithLp.toLp p (⟨fun a ↦ w (Sum.inl a), by
      rcases eq_or_ne p ⊤ with rfl | hp
      · obtain ⟨C, hC⟩ := w.2.bddAbove
        exact memℓp_infty ⟨C, by rintro _ ⟨a, rfl⟩; exact hC ⟨Sum.inl a, rfl⟩⟩
      · have hp0 : 0 < p.toReal := ENNReal.toReal_pos (zero_lt_one.trans_le Fact.out).ne' hp
        exact (memℓp_gen_iff hp0).mpr ((w.2.summable hp0).comp_injective Sum.inl_injective)⟩,
    ⟨fun b ↦ w (Sum.inr b), by
      rcases eq_or_ne p ⊤ with rfl | hp
      · obtain ⟨C, hC⟩ := w.2.bddAbove
        exact memℓp_infty ⟨C, by rintro _ ⟨b, rfl⟩; exact hC ⟨Sum.inr b, rfl⟩⟩
      · have hp0 : 0 < p.toReal := ENNReal.toReal_pos (zero_lt_one.trans_le Fact.out).ne' hp
        exact (memℓp_gen_iff hp0).mpr ((w.2.summable hp0).comp_injective Sum.inr_injective)⟩)
  left_inv z := by refine (WithLp.ext_iff p).mpr (Prod.ext ?_ ?_) <;> ext <;> rfl
  right_inv w := by ext x; rcases x with a | b <;> rfl
  map_add' _ _ := by ext x; rcases x with a | b <;> rfl
  map_smul' _ _ := by ext x; rcases x with a | b <;> rfl
  norm_map' z := by
    rcases eq_or_ne p ⊤ with rfl | hp
    · rw [WithLp.prod_norm_eq_sup]; refine le_antisymm ?_ (max_le ?_ ?_)
      · refine lp.norm_le_of_forall_le (by positivity) fun x ↦ ?_
        rcases x with a | b
        · exact (lp.norm_apply_le_norm ENNReal.top_ne_zero z.fst a).trans (le_max_left _ _)
        · exact (lp.norm_apply_le_norm ENNReal.top_ne_zero z.snd b).trans (le_max_right _ _)
      · refine lp.norm_le_of_forall_le (norm_nonneg _) fun a ↦ ?_
        exact lp.norm_apply_le_norm (E := fun _ : α ⊕ β ↦ ℝ) (p := ⊤) ENNReal.top_ne_zero
          (⟨Sum.elim z.fst z.snd, by
            obtain ⟨C₁, hC₁⟩ := z.fst.2.bddAbove; obtain ⟨C₂, hC₂⟩ := z.snd.2.bddAbove
            refine memℓp_infty ⟨max C₁ C₂, ?_⟩
            rintro _ ⟨i | j, rfl⟩
            · exact (hC₁ ⟨i, rfl⟩).trans (le_max_left _ _)
            · exact (hC₂ ⟨j, rfl⟩).trans (le_max_right _ _)⟩ :
            lp (fun _ : α ⊕ β ↦ ℝ) ⊤) (Sum.inl a)
      · refine lp.norm_le_of_forall_le (norm_nonneg _) fun b ↦ ?_
        exact lp.norm_apply_le_norm (E := fun _ : α ⊕ β ↦ ℝ) (p := ⊤) ENNReal.top_ne_zero
          (⟨Sum.elim z.fst z.snd, by
            obtain ⟨C₁, hC₁⟩ := z.fst.2.bddAbove; obtain ⟨C₂, hC₂⟩ := z.snd.2.bddAbove
            refine memℓp_infty ⟨max C₁ C₂, ?_⟩
            rintro _ ⟨i | j, rfl⟩
            · exact (hC₁ ⟨i, rfl⟩).trans (le_max_left _ _)
            · exact (hC₂ ⟨j, rfl⟩).trans (le_max_right _ _)⟩ :
            lp (fun _ : α ⊕ β ↦ ℝ) ⊤) (Sum.inr b)
    · have hp0 : 0 < p.toReal := ENNReal.toReal_pos (zero_lt_one.trans_le Fact.out).ne' hp
      rw [WithLp.prod_norm_eq_add hp0, lp.norm_eq_tsum_rpow hp0]; congr 1
      have h1 := (z.fst.2.summable hp0).hasSum
      have h2 := (z.snd.2.summable hp0).hasSum
      rw [(h1.sum h2).tsum_eq, lp.norm_rpow_eq_tsum hp0, lp.norm_rpow_eq_tsum hp0]

/-- Reflexivity of `GraphW1p G p` for `1 < p < ⊤`. -/
theorem graphW1p_surjective_inclusionInDoubleDual {G : WeightedDigraph V} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp₁ : 1 < p) (hp : p ≠ ⊤) :
    Function.Surjective (inclusionInDoubleDual ℝ (GraphW1p G p)) := by
  have hequiv : WithLp p (VertexLp G p × EdgeLp G p) ≃ₗᵢ[ℝ]
      lp (fun _ : V ⊕ G.edgeSet ↦ ℝ) p :=
    (LinearIsometryEquiv.withLpProdCongr (p := p) (weightedLpEquivLp V G.μ G.μ_pos p)
      (weightedLpEquivLp G.edgeSet G.ρ G.ρ_pos p)).trans (prodLpEquivSumLp p)
  have hrefl_prod : Function.Surjective
      (inclusionInDoubleDual ℝ (WithLp p (VertexLp G p × EdgeLp G p))) :=
    hequiv.toContinuousLinearEquiv.surjective_inclusionInDoubleDual_iff.mpr
      (lp.surjective_inclusionInDoubleDual hp₁ hp)
  have hrefl_sub : Function.Surjective (inclusionInDoubleDual ℝ (graphW1pSubmodule G p)) :=
    (graphW1pSubmodule G p).surjective_inclusionInDoubleDual
      (isClosed_graphW1pSubmodule G p) hrefl_prod
  exact
    (graphW1pEquivSubmodule G p).toContinuousLinearEquiv.surjective_inclusionInDoubleDual_iff.mpr
      hrefl_sub

/-- Separability of `GraphW1p G p` for `1 ≤ p < ⊤` when `V` is countable. -/
theorem graphW1p_separableSpace [Countable V] {G : WeightedDigraph V} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp : p ≠ ⊤) : TopologicalSpace.SeparableSpace (GraphW1p G p) := by
  have : Countable G.edgeSet := inferInstance
  have : TopologicalSpace.SeparableSpace (VertexLp G p) := weightedLp_separableSpace G.μ_pos hp
  have : TopologicalSpace.SeparableSpace (EdgeLp G p) := weightedLp_separableSpace G.ρ_pos hp
  have hprod : TopologicalSpace.SeparableSpace (WithLp p (VertexLp G p × EdgeLp G p)) :=
    (WithLp.prodContinuousLinearEquiv p ℝ (VertexLp G p)
      (EdgeLp G p)).symm.surjective.denseRange.separableSpace
      (WithLp.prodContinuousLinearEquiv p ℝ (VertexLp G p) (EdgeLp G p)).symm.continuous
  have hsub : TopologicalSpace.SeparableSpace (graphW1pSubmodule G p) := by
    have : SecondCountableTopology (WithLp p (VertexLp G p × EdgeLp G p)) :=
      UniformSpace.secondCountable_of_separable _
    exact TopologicalSpace.SecondCountableTopology.to_separableSpace
  exact (graphW1pEquivSubmodule G p).symm.surjective.denseRange.separableSpace
    (graphW1pEquivSubmodule G p).symm.continuous

/-- Linear inclusion of finitely supported vertex functions `V →₀ ℝ` into `GraphW1p G p`. -/
def finsuppToGraphW1p {G : WeightedDigraph V} (hG : G.IsLocallyFinite)
    (p : ℝ≥0∞) [Fact (1 ≤ p)] : (V →₀ ℝ) →ₗ[ℝ] GraphW1p G p where
  toFun φ := ⟨⟨WithLp.toLp p (finsuppToWeightedLp G.μ_pos p φ,
      if hp : p = ⊤ then
        hp ▸ weightedLpTopOfFun G.ρ_pos (diffOp G φ) (bddAbove_diffOp_finsupp_top hG φ)
      else weightedLpOfFun G.ρ_pos hp (diffOp G φ) (summable_diffOp_finsupp hG hp φ)),
    (mem_graphW1pSubmodule_iff _).mpr fun e ↦ by
      by_cases hp : p = ⊤
      · subst hp; simp
      · simp [hp]⟩⟩
  map_add' φ ψ := by
    ext v
    change (finsuppToWeightedLp G.μ_pos p (φ + ψ)) v =
      (finsuppToWeightedLp G.μ_pos p φ + finsuppToWeightedLp G.μ_pos p ψ) v
    simp
  map_smul' c φ := by
    ext v
    change (finsuppToWeightedLp G.μ_pos p (c • φ)) v =
      (c • finsuppToWeightedLp G.μ_pos p φ) v
    simp

@[simp] theorem finsuppToGraphW1p_apply {G : WeightedDigraph V} (hG : G.IsLocallyFinite)
    (p : ℝ≥0∞) [Fact (1 ≤ p)] (φ : V →₀ ℝ) (v : V) :
    finsuppToGraphW1p hG p φ v = φ v :=
  finsuppToWeightedLp_apply G.μ_pos p φ v

/-- Dense-range embedding of `GraphW1p G p` into `VertexLp G p` for `1 ≤ p < ⊤` on a locally
finite graph (Proposition 38(1) of Mugnolo). -/
theorem denseRange_graphW1pToVertexLp {G : WeightedDigraph V} (hG : G.IsLocallyFinite)
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ⊤) : DenseRange (graphW1pToVertexLp G p) := by
  refine (denseRange_finsuppToWeightedLp G.μ_pos hp).mono ?_
  rintro _ ⟨φ, rfl⟩; refine ⟨finsuppToGraphW1p hG p φ, ?_⟩; ext v; simp

/-- Discrete Banach Sobolev space `W^{1,p}_{0,ρ,μ}(V)`. -/
def GraphW1p0 {G : WeightedDigraph V} (hG : G.IsLocallyFinite) (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    Submodule ℝ (GraphW1p G p) :=
  (LinearMap.range (finsuppToGraphW1p hG p)).topologicalClosure

/-- Closedness of `GraphW1p0 hG p` inside `GraphW1p G p`. -/
theorem isClosed_graphW1p0 {G : WeightedDigraph V} (hG : G.IsLocallyFinite) (p : ℝ≥0∞)
    [Fact (1 ≤ p)] : IsClosed (GraphW1p0 hG p : Set (GraphW1p G p)) :=
  Submodule.isClosed_topologicalClosure _

/-- Continuous linear embedding of `GraphW1p0 hG p` into `VertexLp G p`. -/
@[expose] def graphW1p0ToVertexLp {G : WeightedDigraph V} (hG : G.IsLocallyFinite)
    (p : ℝ≥0∞) [Fact (1 ≤ p)] : GraphW1p0 hG p →L[ℝ] VertexLp G p :=
  (graphW1pToVertexLp G p).comp (GraphW1p0 hG p).subtypeL

@[simp] theorem graphW1p0ToVertexLp_apply {G : WeightedDigraph V} (hG : G.IsLocallyFinite)
    (p : ℝ≥0∞) [Fact (1 ≤ p)] (u : GraphW1p0 hG p) (v : V) :
    graphW1p0ToVertexLp hG p u v = u.1 v := rfl

/-- Dense-range embedding of `GraphW1p0 hG p` into `VertexLp G p` for `1 ≤ p < ⊤`. -/
theorem denseRange_graphW1p0ToVertexLp {G : WeightedDigraph V} (hG : G.IsLocallyFinite)
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ⊤) : DenseRange (graphW1p0ToVertexLp hG p) := by
  refine (denseRange_finsuppToWeightedLp G.μ_pos hp).mono ?_
  rintro _ ⟨φ, rfl⟩
  refine ⟨⟨finsuppToGraphW1p hG p φ, Submodule.le_topologicalClosure _ ⟨φ, rfl⟩⟩, ?_⟩
  ext v; simp

/-- Reflexivity of `GraphW1p0 hG p` for `1 < p < ⊤`. -/
theorem graphW1p0_surjective_inclusionInDoubleDual {G : WeightedDigraph V}
    (hG : G.IsLocallyFinite) {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp₁ : 1 < p) (hp : p ≠ ⊤) :
    Function.Surjective (inclusionInDoubleDual ℝ (GraphW1p0 hG p)) :=
  (GraphW1p0 hG p).surjective_inclusionInDoubleDual (isClosed_graphW1p0 hG p)
    (graphW1p_surjective_inclusionInDoubleDual hp₁ hp)

/-! #### Dedicated Hilbert Sobolev spaces `GraphW12` and `GraphW0` (`p = 2`) -/

/-- Discrete Hilbert Sobolev space `W^{1,2}_{ρ,μ}(V)`, realized directly as `GraphW1p G 2`
endowed with its `InnerProductSpace ℝ` inner product. -/
abbrev GraphW12 (G : WeightedDigraph V) := GraphW1p G 2

section GraphW12API
variable {G : WeightedDigraph V}

/-- Real inner product space structure on `GraphW12 G`, matching
`⟪φ, ψ⟫_{ρ,μ} = ∑' v, μ v * φ v * ψ v + ∑' e, ρ e * (diffOp G φ e) * (diffOp G ψ e)`. -/
instance instInnerProductSpaceGraphW12 : InnerProductSpace ℝ (GraphW12 G) where
  inner u v := ⟪graphW1pToVertexLp G 2 u, graphW1pToVertexLp G 2 v⟫_ℝ +
    ⟪graphW1pDiffLp G 2 u, graphW1pDiffLp G 2 v⟫_ℝ
  norm_sq_eq_re_inner u := by
    change ‖u‖ ^ 2 = RCLike.re (⟪graphW1pToVertexLp G 2 u, graphW1pToVertexLp G 2 u⟫_ℝ +
      ⟪graphW1pDiffLp G 2 u, graphW1pDiffLp G 2 u⟫_ℝ)
    rw [map_add, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, RCLike.re_to_real]
    exact WithLp.prod_norm_sq_eq_of_L2 u.val.1
  conj_inner_symm u v := by simp [real_inner_comm]
  add_left u v w := by simp only [map_add, inner_add_left]; ring
  smul_left u v c := by simp only [map_smul, inner_smul_left]; ring

/-- Exact inner product formula on `GraphW12 G`. -/
theorem graphW12_inner_eq (u w : GraphW12 G) :
    ⟪u, w⟫_ℝ = ⟪graphW1pToVertexLp G 2 u, graphW1pToVertexLp G 2 w⟫_ℝ +
      ⟪graphW1pDiffLp G 2 u, graphW1pDiffLp G 2 w⟫_ℝ := rfl

/-- Exact squared Sobolev norm identity on `GraphW12 G`. -/
theorem graphW12_norm_sq_eq (u : GraphW12 G) :
    ‖u‖ ^ 2 = ‖graphW1pToVertexLp G 2 u‖ ^ 2 + ‖graphW1pDiffLp G 2 u‖ ^ 2 :=
  WithLp.prod_norm_sq_eq_of_L2 u.val.1

end GraphW12API

/-- Discrete Hilbert Sobolev space `W_0 := W^{1,2}_{0,ρ,μ}(V)`, realized directly as
`↥(GraphW1p0 Fact.out 2)` with induced `InnerProductSpace ℝ` and `CompleteSpace` structures. -/
abbrev GraphW0 (G : WeightedDigraph V) [Fact G.IsLocallyFinite] :=
  ↥(GraphW1p0 (G := G) Fact.out 2)

section GraphW0API
variable (G : WeightedDigraph V) [Fact G.IsLocallyFinite]

/-- Completeness of the Hilbert Sobolev space `GraphW0 G`. -/
instance instCompleteSpaceGraphW0 : CompleteSpace (GraphW0 G) :=
  (isClosed_graphW1p0 Fact.out 2).completeSpace_coe

/-- Canonical continuous linear embedding `GraphW0 G →L[ℝ] VertexL2 G`. -/
abbrev w0ToVertexL2 : GraphW0 G →L[ℝ] VertexL2 G :=
  graphW1p0ToVertexLp (G := G) Fact.out 2

/-- Continuous linear difference operator `GraphW0 G →L[ℝ] EdgeL2 G`. -/
def w0DiffL2 : GraphW0 G →L[ℝ] EdgeL2 G :=
  (graphW1pDiffLp G 2).comp (GraphW1p0 Fact.out 2).subtypeL

@[simp] theorem w0DiffL2_apply (u : GraphW0 G) (e : G.edgeSet) :
    w0DiffL2 G u e = diffOp G u.1 e :=
  graphW1pDiffLp_apply u.1 e

/-- Injectivity of `w0ToVertexL2 G`. -/
theorem w0ToVertexL2_injective : Function.Injective (w0ToVertexL2 G) := by
  intro u₁ u₂ h; apply Subtype.ext; ext v; exact congr_arg (fun f : VertexL2 G ↦ f v) h

/-- Contraction bound `‖w0ToVertexL2 G u‖ ≤ ‖u‖`. -/
theorem norm_w0ToVertexL2_le (u : GraphW0 G) : ‖w0ToVertexL2 G u‖ ≤ ‖u‖ :=
  norm_graphW1pToVertexLp_le u.1

/-- Operator norm bound `‖w0ToVertexL2 G‖ ≤ 1`. -/
theorem opNorm_w0ToVertexL2_le_one : ‖w0ToVertexL2 G‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun u ↦ by
    change ‖w0ToVertexL2 G u‖ ≤ 1 * ‖u‖
    rw [one_mul]; exact norm_w0ToVertexL2_le G u

/-- Contraction bound `‖w0DiffL2 G u‖ ≤ ‖u‖`. -/
theorem norm_w0DiffL2_le (u : GraphW0 G) : ‖w0DiffL2 G u‖ ≤ ‖u‖ :=
  norm_graphW1pDiffLp_le u.1

/-- Exact inner product decomposition on `GraphW0 G`. -/
theorem w0_inner_eq (u w : GraphW0 G) :
    ⟪u, w⟫_ℝ = ⟪w0ToVertexL2 G u, w0ToVertexL2 G w⟫_ℝ + ⟪w0DiffL2 G u, w0DiffL2 G w⟫_ℝ := by
  change ⟪(u : GraphW12 G), (w : GraphW12 G)⟫_ℝ = _
  rw [graphW12_inner_eq]; rfl

/-- Exact squared Sobolev norm formula `‖u‖ ^ 2 = ‖w0ToVertexL2 G u‖ ^ 2 + ‖w0DiffL2 G u‖ ^ 2`. -/
theorem w0_norm_sq_eq (u : GraphW0 G) :
    ‖u‖ ^ 2 = ‖w0ToVertexL2 G u‖ ^ 2 + ‖w0DiffL2 G u‖ ^ 2 :=
  graphW12_norm_sq_eq u.1

/-- Continuous vertex point-evaluation functional `u ↦ u.1 v` on `GraphW0 G`. -/
def w0EvalCLM (v : V) : GraphW0 G →L[ℝ] ℝ :=
  (weightedLpEvalCLM G.μ_pos 2 v).comp (w0ToVertexL2 G)

@[simp] theorem w0EvalCLM_apply (v : V) (u : GraphW0 G) : w0EvalCLM G v u = u.1 v := by
  change weightedLpEvalCLM G.μ_pos 2 v (w0ToVertexL2 G u) = u.1 v
  rw [weightedLpEvalCLM_apply, graphW1p0ToVertexLp_apply]

/-- Pointwise bound `|u.1 v| ≤ (Real.sqrt (G.μ v))⁻¹ * ‖u‖` for `u : GraphW0 G`. -/
theorem w0_abs_apply_le (u : GraphW0 G) (v : V) :
    |u.1 v| ≤ (Real.sqrt (G.μ v))⁻¹ * ‖u‖ := by
  have h1 := weightedL2_abs_apply_le (w0ToVertexL2 G u) v
  rw [graphW1p0ToVertexLp_apply] at h1
  exact h1.trans (mul_le_mul_of_nonneg_left (norm_w0ToVertexL2_le G u) (by positivity))

/-- Linear inclusion of finitely supported vertex functions `V →₀ ℝ` into `GraphW0 G`. -/
def finsuppToW0 : (V →₀ ℝ) →ₗ[ℝ] GraphW0 G where
  toFun φ := ⟨finsuppToGraphW1p Fact.out 2 φ, Submodule.le_topologicalClosure _ ⟨φ, rfl⟩⟩
  map_add' φ ψ := by apply Subtype.ext; exact (finsuppToGraphW1p Fact.out 2).map_add φ ψ
  map_smul' c φ := by apply Subtype.ext; exact (finsuppToGraphW1p Fact.out 2).map_smul c φ

@[simp] theorem finsuppToW0_apply (φ : V →₀ ℝ) (v : V) : (finsuppToW0 G φ).1 v = φ v :=
  finsuppToGraphW1p_apply Fact.out 2 φ v

/-- Finitely supported vertex functions are dense in `GraphW0 G`. -/
theorem denseRange_finsuppToW0 : DenseRange (finsuppToW0 G) := by
  rintro ⟨u, hu⟩
  have hmem : u ∈ closure (LinearMap.range (finsuppToGraphW1p (G := G) Fact.out 2) :
      Set (GraphW1p G 2)) := by
    change u ∈ (GraphW1p0 (G := G) Fact.out 2 : Set (GraphW1p G 2)) at hu
    rw [GraphW1p0, Submodule.topologicalClosure_coe] at hu
    exact hu
  refine Metric.mem_closure_iff.mpr fun ε hε ↦ ?_
  obtain ⟨_, ⟨φ, rfl⟩, hw⟩ := Metric.mem_closure_iff.mp hmem ε hε
  exact ⟨finsuppToW0 G φ, ⟨φ, rfl⟩, hw⟩

/-- Dense range of `w0ToVertexL2 G` inside `VertexL2 G`. -/
theorem denseRange_w0ToVertexL2 : DenseRange (w0ToVertexL2 G) :=
  denseRange_graphW1p0ToVertexLp Fact.out (by norm_num)

/-- Reflexivity of `GraphW0 G`. -/
theorem w0_surjective_inclusionInDoubleDual :
    Function.Surjective (inclusionInDoubleDual ℝ (GraphW0 G)) :=
  graphW1p0_surjective_inclusionInDoubleDual Fact.out (by norm_num) (by norm_num)

/-- Separability of `GraphW0 G` when `V` is countable. -/
theorem w0_separableSpace [Countable V] : TopologicalSpace.SeparableSpace (GraphW0 G) := by
  have hW : TopologicalSpace.SeparableSpace (GraphW1p G 2) := graphW1p_separableSpace (by norm_num)
  have : SecondCountableTopology (GraphW1p G 2) := UniformSpace.secondCountable_of_separable _
  exact TopologicalSpace.SecondCountableTopology.to_separableSpace

end GraphW0API

end DifferenceAndSobolev

end Papers.arxiv_2106_05136

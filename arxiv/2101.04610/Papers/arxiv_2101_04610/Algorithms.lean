module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lotte Weedage, Nelly Litvak, Clara
   Stegehuis, "Locating highly connected clusters in large networks with HyperLogLog counters",
   arXiv:2101.04610 (v1), https://arxiv.org/abs/2101.04610, DOI:
   https://doi.org/10.1093/comnet/cnab023. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.ClusteringCoefficient
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Probability.Independence.Basic

import Mathlib.Data.Finset.Card

/-!
# HyperLogLog, HyperBall, and Subgraph Ball Algorithms

Formalizes the deterministic and probabilistic counting primitives from Sections 2–3 and Appendix A
of Weedage, Litvak, and Stegehuis (`arXiv:2101.04610v1`):

1. **HyperLogLog counter (`eq:hllsize`, Algorithm A.1)**: normalizing constant `hllAlpha`,
   register arrays `HLLRegisters b := Fin (2 ^ b) → WithBot ℕ`, `hllAdd`, `hllUnion`, `hllSize`,
   commutativity/idempotence of updates, and the ideal-multiset predicate `IsIdealMultiset`.
2. **Nodeballs and `HyperBall` (`def:nodeball`, Algorithm A.2)**: `nodeBallFinset` (bridging
   `SimpleGraph.closedBallFinset`), inductive neighborhood-union recurrence for `r + 1`, and
   exactness of `r` rounds of `HyperBall` register unions.
3. **Edgeballs, directed edgeballs, triangle/wedge balls, and graphlet balls (`eq:edgeball-1`,
   `eq:edgeball-2`, Algorithm 1, `def:out-edgeball`, `def:in-edgeball`,
   Algorithm 2, Algorithm 3, Algorithm 4)**:
   exact set-theoretic definitions, inductive recurrences, and endpoint-symmetry bijections.

## Main declarations

- `Papers.arxiv_2101_04610.hllAlpha`, `Papers.arxiv_2101_04610.HLLRegisters`,
  `Papers.arxiv_2101_04610.hllAdd`, `Papers.arxiv_2101_04610.hllUnion`,
  `Papers.arxiv_2101_04610.hllSize`, `Papers.arxiv_2101_04610.IsIdealMultiset`.
- `Papers.arxiv_2101_04610.nodeBallFinset`,
  `Papers.arxiv_2101_04610.nodeBallFinset_succ_eq_union`,
  `Papers.arxiv_2101_04610.hyperBallStep`, `Papers.arxiv_2101_04610.hyperBallIter`,
  `Papers.arxiv_2101_04610.hyperBallIter_singleton_eq_nodeBallFinset`.
- `Papers.arxiv_2101_04610.edgeBallFinset`,
  `Papers.arxiv_2101_04610.edgeBallFinset_succ`,
  `Papers.arxiv_2101_04610.symDirEdgeFinset`, `Papers.arxiv_2101_04610.outEdgeBallFinset`,
  `Papers.arxiv_2101_04610.inEdgeBallFinset`,
  `Papers.arxiv_2101_04610.card_inEdgeBallFinset_eq_card_outEdgeBallFinset`.
- `Papers.arxiv_2101_04610.triangleBallFinset`, `Papers.arxiv_2101_04610.graphWedgeFinset`,
  `Papers.arxiv_2101_04610.wedgeBallFinset`, `Papers.arxiv_2101_04610.graphletBallFinset`.

## Source correspondence

- `article.tex` (`arXiv:2101.04610v1`):
  - `\label{eq:hllsize}` (L123–126) & Algorithm A.1 (`\label{alg:hyperloglog}`, L710–741):
    `hllAlpha`, `HLLRegisters`, `hllAdd`, `hllUnion`, `hllSize`.
  - Definition 1 (L131–132): `IsIdealMultiset`.
  - Definition 2 (`\label{def:nodeball}`, L154–159) & Algorithm A.2 (`\label{alg:hyperball}`,
    L744–784): `nodeBallFinset`, `nodeBallFinset_zero`, `nodeBallFinset_succ_eq_union`,
    `hyperBallStep`, `hyperBallIter`, `hyperBallIter_singleton_eq_nodeBallFinset`.
  - Definition 3 (`\label{eq:edgeball-1}`, L167–178) & Algorithm 1
    (`\label{alg:hyperedgeball}`, L183–200): `edgeBallFinset`, `edgeBallFinset_zero`,
    `edgeBallFinset_succ`.
  - Definitions 5–6 (`\label{def:out-edgeball}`, L221–226; `\label{def:in-edgeball}`, L229–234) &
    Algorithm 2 (`\label{alg:directedhyperedgeball}`, L364–381): `symDirEdgeFinset`,
    `outEdgeBallFinset`, `inEdgeBallFinset`, `card_inEdgeBallFinset_eq_card_outEdgeBallFinset`.
  - Algorithm 3 (`\label{alg:triangleballalgorithm}`, L387–415) & Algorithm 4
    (`\label{alg:graphletballalgorithm}`, L423–440): `triangleBallFinset`, `graphWedgeFinset`,
    `wedgeBallFinset`, `graphletBallFinset`.
-/

@[expose] public section

open Finset MeasureTheory ProbabilityTheory SimpleGraph
open scoped BigOperators ENNReal

namespace Papers.arxiv_2101_04610

/-! ### 1. HyperLogLog Registers, Updates, and Cardinality Estimator -/

section HyperLogLog

/-- The HyperLogLog bias-correction constant
`\alpha_p := (p \int_0^\infty (\log_2((2 + u) / (1 + u)))^p du)^{-1}`. -/
noncomputable def hllAlpha (p : ℕ) : ℝ :=
  ((p : ℝ) * ∫ u in Set.Ioi (0 : ℝ), (Real.logb 2 ((2 + u) / (1 + u))) ^ p)⁻¹

/-- Definitional expansion of `hllAlpha`. -/
theorem hllAlpha_def (p : ℕ) :
    hllAlpha p = ((p : ℝ) * ∫ u in Set.Ioi (0 : ℝ), (Real.logb 2 ((2 + u) / (1 + u))) ^ p)⁻¹ :=
  rfl

/-- A HyperLogLog counter state with `p = 2 ^ b` registers taking values in `WithBot ℕ`, where
`⊥` denotes an uninitialized register (`-∞` in Algorithm A.1) and `some k` denotes the maximum
observed leftmost `1`-bit position `k`. -/
abbrev HLLRegisters (b : ℕ) := Fin (2 ^ b) → WithBot ℕ

/-- The empty HyperLogLog register array with all `2 ^ b` registers initialized to `⊥`. -/
def hllEmpty (b : ℕ) : HLLRegisters b := fun _ ↦ ⊥

@[simp, grind =]
theorem hllEmpty_apply (b : ℕ) (j : Fin (2 ^ b)) : hllEmpty b j = ⊥ := rfl

/-- Updating register `bucket` with leftmost `1`-bit rank `rank` (`\textsc{Add}` in Algorithm
A.1). -/
def hllAdd {b : ℕ} (M : HLLRegisters b) (bucket : Fin (2 ^ b)) (rank : ℕ) : HLLRegisters b :=
  Function.update M bucket (M bucket ⊔ (rank : WithBot ℕ))

/-- Register-wise maximum merge of two HyperLogLog counters (`\textsc{Union}` in Algorithm A.2). -/
def hllUnion {b : ℕ} (M N : HLLRegisters b) : HLLRegisters b :=
  fun j ↦ M j ⊔ N j

@[simp, grind =]
theorem hllUnion_apply {b : ℕ} (M N : HLLRegisters b) (j : Fin (2 ^ b)) :
    hllUnion M N j = M j ⊔ N j := rfl

theorem hllUnion_assoc {b : ℕ} (M N K : HLLRegisters b) :
    hllUnion (hllUnion M N) K = hllUnion M (hllUnion N K) := by
  ext j; simp [sup_assoc]

theorem hllUnion_comm {b : ℕ} (M N : HLLRegisters b) :
    hllUnion M N = hllUnion N M := by
  ext j; simp [sup_comm]

theorem hllUnion_idem {b : ℕ} (M : HLLRegisters b) :
    hllUnion M M = M := by
  ext j; simp

@[simp]
theorem hllUnion_empty_left {b : ℕ} (M : HLLRegisters b) :
    hllUnion (hllEmpty b) M = M := by
  ext j; simp

@[simp]
theorem hllUnion_empty_right {b : ℕ} (M : HLLRegisters b) :
    hllUnion M (hllEmpty b) = M := by
  ext j; simp

/-- Adding the same `(bucket, rank)` pair twice leaves a HyperLogLog counter unchanged. -/
theorem hllAdd_idem {b : ℕ} (M : HLLRegisters b) (bucket : Fin (2 ^ b)) (rank : ℕ) :
    hllAdd (hllAdd M bucket rank) bucket rank = hllAdd M bucket rank := by
  ext j
  by_cases hj : j = bucket
  · subst hj; simp [hllAdd]
  · simp [hllAdd, hj]

/-- Adding two items `(bucket₁, rank₁)` and `(bucket₂, rank₂)` commutes. -/
theorem hllAdd_comm {b : ℕ} (M : HLLRegisters b) (bucket₁ : Fin (2 ^ b)) (rank₁ : ℕ)
    (bucket₂ : Fin (2 ^ b)) (rank₂ : ℕ) :
    hllAdd (hllAdd M bucket₁ rank₁) bucket₂ rank₂ =
      hllAdd (hllAdd M bucket₂ rank₂) bucket₁ rank₁ := by
  ext j
  by_cases hj₁ : j = bucket₁ <;> by_cases hj₂ : j = bucket₂
  · subst hj₁; subst hj₂; simp only [hllAdd, Function.update_self]; ac_rfl
  · subst hj₁; simp [hllAdd, hj₂]
  · subst hj₂; simp [hllAdd, hj₁]
  · simp [hllAdd, hj₁, hj₂]

/-- Register contribution `2 ^ (-M[j])` (`0` when `M[j] = ⊥`). -/
noncomputable def hllRegisterTerm : WithBot ℕ → ℝ
  | ⊥ => 0
  | some k => (2 : ℝ) ^ (-(k : ℤ))

@[simp]
theorem hllRegisterTerm_bot : hllRegisterTerm ⊥ = 0 := rfl

@[simp]
theorem hllRegisterTerm_coe (k : ℕ) :
    hllRegisterTerm (k : WithBot ℕ) = (2 : ℝ) ^ (-(k : ℤ)) := rfl

/-- The HyperLogLog cardinality estimator `E = \alpha_p p^2 / \sum_{j=0}^{p-1} 2^{-M[j]}`
(`\textsc{Size}` in Algorithm A.1). -/
noncomputable def hllSize {b : ℕ} (M : HLLRegisters b) : ℝ :=
  hllAlpha (2 ^ b) * ((2 ^ b : ℕ) : ℝ) ^ 2 / ∑ j : Fin (2 ^ b), hllRegisterTerm (M j)

theorem hllSize_def {b : ℕ} (M : HLLRegisters b) :
    hllSize M =
      hllAlpha (2 ^ b) * ((2 ^ b : ℕ) : ℝ) ^ 2 / ∑ j : Fin (2 ^ b), hllRegisterTerm (M j) :=
  rfl

/-- An *ideal multiset* of cardinality `n` realized as a stream of length `m`: `U` consists of `n`
independent `Uniform(0, 1)` random variables and `seq : Fin m → Fin n` hits all `n` distinct items
via arbitrary replications and permutations (Definition 1). -/
def IsIdealMultiset {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (n m : ℕ)
    (U : Fin n → Ω → ℝ) (seq : Fin m → Fin n) : Prop :=
  ProbabilityTheory.iIndepFun U μ ∧
    (∀ i : Fin n, μ.map (U i) = volume.restrict (Set.Icc (0 : ℝ) 1)) ∧
    Function.Surjective seq

end HyperLogLog

/-! ### 2. Nodeballs and HyperBall Iteration -/

section NodeBall

variable {V : Type*} (G : SimpleGraph V) [Fintype V]

/-- The nodeball `\mathcal{B}_r(v)` consisting of all vertices at graph distance at most `r` from
`v` (Definition 2). -/
noncomputable def nodeBallFinset (v : V) (r : ℕ) : Finset V :=
  G.closedBallFinset v r

theorem nodeBallFinset_def (v : V) (r : ℕ) :
    nodeBallFinset G v r = G.closedBallFinset v r := rfl

@[simp, grind =]
theorem mem_nodeBallFinset {v u : V} {r : ℕ} :
    u ∈ nodeBallFinset G v r ↔ G.edist v u ≤ r :=
  G.mem_closedBallFinset

/-- `\mathcal{B}_0(v) = \{v\}` (Definition 2). -/
@[simp]
theorem nodeBallFinset_zero (v : V) : nodeBallFinset G v 0 = {v} := by
  ext u
  simp only [mem_nodeBallFinset, Nat.cast_zero, nonpos_iff_eq_zero, G.edist_eq_zero_iff,
    Finset.mem_singleton, eq_comm]

/-- `\mathcal{B}_1(v) = \mathrm{insert}\ v\ (G.\mathrm{neighborFinset}\ v)`. -/
theorem nodeBallFinset_one [DecidableEq V] [DecidableRel G.Adj] (v : V) :
    nodeBallFinset G v 1 = insert v (G.neighborFinset v) := by
  ext u
  simp only [mem_nodeBallFinset, Nat.cast_one, G.edist_le_one_iff_adj_or_eq, Finset.mem_insert,
    G.mem_neighborFinset, or_comm, eq_comm]

/-- Iterative expansion of nodeballs (Definition 2):
`\mathcal{B}_{r+1}(v) = \mathcal{B}_r(v) \cup \bigcup_{w \in N(v)} \mathcal{B}_r(w)`. -/
theorem nodeBallFinset_succ_eq_union [DecidableEq V] [DecidableRel G.Adj] (v : V) (r : ℕ) :
    nodeBallFinset G v (r + 1) =
      nodeBallFinset G v r ∪ (G.neighborFinset v).biUnion (fun w ↦ nodeBallFinset G w r) := by
  ext u
  simp only [mem_nodeBallFinset, Nat.cast_add, Nat.cast_one, Finset.mem_union,
    Finset.mem_biUnion, G.mem_neighborFinset]
  constructor
  · intro hle
    rcases le_or_gt (G.edist v u) r with hr | hgt
    · exact Or.inl hr
    · right
      have hne_top : G.edist v u ≠ ⊤ := ne_top_of_le_ne_top (by simp) hle
      obtain ⟨p, hp⟩ := G.exists_walk_of_edist_ne_top hne_top
      cases p with
      | nil => simp at hgt
      | @cons _ w _ hadj q =>
        refine ⟨w, hadj, ?_⟩
        rw [Walk.length_cons, Nat.cast_add, Nat.cast_one] at hp
        have hq_le : G.edist w u ≤ q.length := G.edist_le q
        have hlen : (q.length : ℕ∞) ≤ r := by
          have : (q.length : ℕ∞) + 1 ≤ (r : ℕ∞) + 1 := hp ▸ hle
          exact (WithTop.add_le_add_iff_right ENat.one_ne_top).mp this
        exact hq_le.trans hlen
  · rintro (hr | ⟨w, hadj, hwu⟩)
    · exact hr.trans (le_add_of_nonneg_right zero_le_one)
    · calc G.edist v u ≤ G.edist v w + G.edist w u := G.edist_triangle
        _ = 1 + G.edist w u := by rw [G.edist_eq_one_iff_adj.mpr hadj]
        _ ≤ 1 + (r : ℕ∞) := add_le_add_right hwu 1
        _ = (r : ℕ∞) + 1 := add_comm 1 (r : ℕ∞)

/-- When `v` has at least one neighbor, `\mathcal{B}_{r+1}(v)` equals the symmetric union
`\bigcup_{w \in N(v)} (\mathcal{B}_r(v) \cup \mathcal{B}_r(w))` written in Definition 2. -/
theorem nodeBallFinset_succ_of_nonempty_neighbors [DecidableEq V] [DecidableRel G.Adj]
    {v : V} (hv : (G.neighborFinset v).Nonempty) (r : ℕ) :
    nodeBallFinset G v (r + 1) =
      (G.neighborFinset v).biUnion (fun w ↦ nodeBallFinset G v r ∪ nodeBallFinset G w r) := by
  rw [nodeBallFinset_succ_eq_union]
  ext u
  simp only [Finset.mem_union, Finset.mem_biUnion]
  constructor
  · rintro (hu | ⟨w, hw, huw⟩)
    · obtain ⟨w₀, hw₀⟩ := hv
      exact ⟨w₀, hw₀, Or.inl hu⟩
    · exact ⟨w, hw, Or.inr huw⟩
  · rintro ⟨w, hw, hu | huw⟩
    · exact Or.inl hu
    · exact Or.inr ⟨w, hw, huw⟩

/-- One synchronous neighbor-union step of `HyperBall` (`\textsc{CountBall}` in Algorithm A.2). -/
def hyperBallStep {α : Type*} [DecidableEq α] [DecidableRel G.Adj]
    (s : V → Finset α) (v : V) : Finset α :=
  s v ∪ (G.neighborFinset v).biUnion (fun w ↦ s w)

/-- `r` synchronous iterations of `HyperBall` starting from initial node sets `s₀`. -/
def hyperBallIter {α : Type*} [DecidableEq α] [DecidableRel G.Adj]
    (s₀ : V → Finset α) : ℕ → V → Finset α
  | 0 => s₀
  | r + 1 => hyperBallStep G (hyperBallIter s₀ r)

/-- Exactness of `HyperBall` (`alg:hyperball`): starting from `s₀ v = {v}`, after `r` iterations
the counter at `v` holds `\mathcal{B}_r(v)`. -/
theorem hyperBallIter_singleton_eq_nodeBallFinset [DecidableEq V] [DecidableRel G.Adj]
    (v : V) (r : ℕ) :
    hyperBallIter G (fun u ↦ ({u} : Finset V)) r v = nodeBallFinset G v r := by
  induction r generalizing v with
  | zero => simp [hyperBallIter]
  | succ r ih =>
    simp only [hyperBallIter, hyperBallStep, ih, nodeBallFinset_succ_eq_union]

/-- Exactness of `HyperBall` for arbitrary vertex-indexed item sets `s₀`: after `r` iterations,
the set accumulated at `v` is `\bigcup_{u \in \mathcal{B}_r(v)} s₀ u`. -/
theorem hyperBallIter_eq_biUnion_nodeBallFinset {α : Type*} [DecidableEq α] [DecidableRel G.Adj]
    (s₀ : V → Finset α) (v : V) (r : ℕ) :
    hyperBallIter G s₀ r v = (nodeBallFinset G v r).biUnion s₀ := by
  classical
  induction r generalizing v with
  | zero => simp [hyperBallIter]
  | succ r ih =>
    simp only [hyperBallIter, hyperBallStep, ih]
    ext a
    simp only [nodeBallFinset_succ_eq_union, Finset.mem_union, Finset.mem_biUnion]
    constructor
    · rintro (⟨u, hu, ha⟩ | ⟨w, hw, u, hu, ha⟩)
      · exact ⟨u, Or.inl hu, ha⟩
      · exact ⟨u, Or.inr ⟨w, hw, hu⟩, ha⟩
    · rintro ⟨u, hu | ⟨w, hw, hu⟩, ha⟩
      · exact Or.inl ⟨u, hu, ha⟩
      · exact Or.inr ⟨w, hw, u, hu, ha⟩

end NodeBall

/-! ### 3. Undirected Edgeballs, Directed Edgeballs, Triangles, Wedges, and Graphlets -/

section SubgraphBalls

variable {V : Type*} (G : SimpleGraph V) [Fintype V]

/-- The undirected edgeball `\mathcal{E}_r(v) = \{\{x, y\} \in E \mid x \in \mathcal{B}_r(v)\}`
(Definition 3, equation `eq:edgeball-2`). -/
noncomputable def edgeBallFinset [DecidableEq V] [DecidableRel G.Adj]
    (v : V) (r : ℕ) : Finset (Sym2 V) :=
  G.edgeFinset.filter (fun e ↦ ∃ x ∈ nodeBallFinset G v r, x ∈ e)

theorem edgeBallFinset_def [DecidableEq V] [DecidableRel G.Adj] (v : V) (r : ℕ) :
    edgeBallFinset G v r = G.edgeFinset.filter (fun e ↦ ∃ x ∈ nodeBallFinset G v r, x ∈ e) :=
  rfl

@[simp, grind =]
theorem mem_edgeBallFinset [DecidableEq V] [DecidableRel G.Adj]
    {v : V} {r : ℕ} {e : Sym2 V} :
    e ∈ edgeBallFinset G v r ↔ e ∈ G.edgeSet ∧ ∃ x ∈ nodeBallFinset G v r, x ∈ e := by
  simp [edgeBallFinset]

/-- `\mathcal{E}_0(v)` consists of all edges incident to `v` (Definition 3). -/
theorem edgeBallFinset_zero [DecidableEq V] [DecidableRel G.Adj] (v : V) :
    edgeBallFinset G v 0 = G.edgeFinset.filter (fun e ↦ v ∈ e) := by
  ext e
  simp [edgeBallFinset]

/-- Inductive recurrence for undirected edgeballs (Definition 3, `eq:edgeball-1`). -/
theorem edgeBallFinset_succ [DecidableEq V] [DecidableRel G.Adj] (v : V) (r : ℕ) :
    edgeBallFinset G v (r + 1) =
      edgeBallFinset G v r ∪ (G.neighborFinset v).biUnion (fun w ↦ edgeBallFinset G w r) := by
  ext e
  simp only [mem_edgeBallFinset, nodeBallFinset_succ_eq_union, Finset.mem_union,
    Finset.mem_biUnion]
  constructor
  · rintro ⟨he, x, hx | ⟨w, hw, hxw⟩, hxe⟩
    · exact Or.inl ⟨he, x, hx, hxe⟩
    · exact Or.inr ⟨w, hw, he, x, hxw, hxe⟩
  · rintro (⟨he, x, hx, hxe⟩ | ⟨w, hw, he, x, hxw, hxe⟩)
    · exact ⟨he, x, Or.inl hx, hxe⟩
    · exact ⟨he, x, Or.inr ⟨w, hw, hxw⟩, hxe⟩

/-- Symmetric directed edge set `E'` obtained by orienting each undirected edge in both
directions (`(x, y)` and `(y, x)` for `G.Adj x y`). -/
def symDirEdgeFinset [DecidableRel G.Adj] : Finset (V × V) :=
  Finset.univ.filter (fun p ↦ G.Adj p.1 p.2)

@[simp, grind =]
theorem mem_symDirEdgeFinset [DecidableRel G.Adj] {p : V × V} :
    p ∈ symDirEdgeFinset G ↔ G.Adj p.1 p.2 := by
  simp [symDirEdgeFinset]

/-- The out-edgeball `\mathcal{E}_r^-(v) = \{(x, y) \in E' \mid x \in \mathcal{B}_r(v)\}`
(Definition 5). -/
noncomputable def outEdgeBallFinset [DecidableRel G.Adj] (v : V) (r : ℕ) : Finset (V × V) := by
  classical
  exact (symDirEdgeFinset G).filter (fun p ↦ p.1 ∈ nodeBallFinset G v r)

theorem outEdgeBallFinset_def [DecidableRel G.Adj] (v : V) (r : ℕ) :
    outEdgeBallFinset G v r =
      by classical exact (symDirEdgeFinset G).filter (fun p ↦ p.1 ∈ nodeBallFinset G v r) :=
  rfl

@[simp, grind =]
theorem mem_outEdgeBallFinset [DecidableRel G.Adj] {v : V} {r : ℕ} {p : V × V} :
    p ∈ outEdgeBallFinset G v r ↔ G.Adj p.1 p.2 ∧ p.1 ∈ nodeBallFinset G v r := by
  classical
  simp [outEdgeBallFinset]

/-- The in-edgeball `\mathcal{E}_r^+(v) = \{(x, y) \in E' \mid y \in \mathcal{B}_r(v)\}`
(Definition 6). -/
noncomputable def inEdgeBallFinset [DecidableRel G.Adj] (v : V) (r : ℕ) : Finset (V × V) := by
  classical
  exact (symDirEdgeFinset G).filter (fun p ↦ p.2 ∈ nodeBallFinset G v r)

theorem inEdgeBallFinset_def [DecidableRel G.Adj] (v : V) (r : ℕ) :
    inEdgeBallFinset G v r =
      by classical exact (symDirEdgeFinset G).filter (fun p ↦ p.2 ∈ nodeBallFinset G v r) :=
  rfl

@[simp, grind =]
theorem mem_inEdgeBallFinset [DecidableRel G.Adj] {v : V} {r : ℕ} {p : V × V} :
    p ∈ inEdgeBallFinset G v r ↔ G.Adj p.1 p.2 ∧ p.2 ∈ nodeBallFinset G v r := by
  classical
  simp [inEdgeBallFinset]

/-- In an undirected graph, `|\mathcal{E}_r^+(v)| = |\mathcal{E}_r^-(v)|` by reversal
`(x, y) ↦ (y, x)`. -/
theorem card_inEdgeBallFinset_eq_card_outEdgeBallFinset [DecidableRel G.Adj] (v : V) (r : ℕ) :
    (inEdgeBallFinset G v r).card = (outEdgeBallFinset G v r).card := by
  refine Finset.card_bij (fun p _ ↦ p.swap) ?_ ?_ ?_
  · intro p hp
    simp only [mem_inEdgeBallFinset] at hp
    simp [mem_outEdgeBallFinset, hp.1.symm, hp.2]
  · intro p₁ _ p₂ _ h
    exact Prod.swap_injective h
  · intro q hq
    simp only [mem_outEdgeBallFinset] at hq
    exact ⟨q.swap, by simp [mem_inEdgeBallFinset, hq.1.symm, hq.2], Prod.swap_swap q⟩

/-- Triangles reachable within `\mathcal{B}_r(v)` (`\Delta_r(v)`, Algorithm 3). -/
noncomputable def triangleBallFinset [DecidableEq V] [DecidableRel G.Adj]
    (v : V) (r : ℕ) : Finset (Finset V) :=
  (G.cliqueFinset 3).filter (fun t ↦ ∃ x ∈ nodeBallFinset G v r, x ∈ t)

theorem triangleBallFinset_def [DecidableEq V] [DecidableRel G.Adj] (v : V) (r : ℕ) :
    triangleBallFinset G v r =
      (G.cliqueFinset 3).filter (fun t ↦ ∃ x ∈ nodeBallFinset G v r, x ∈ t) :=
  rfl

/-- Centered wedges `(c, s(i, j))` in `G`, where `c` is adjacent to distinct vertices `i ≠ j`. -/
def graphWedgeFinset [DecidableEq V] [DecidableRel G.Adj] : Finset (V × Sym2 V) :=
  Finset.univ.filter (fun w ↦
    ∃ i j : V, w.2 = s(i, j) ∧ i ≠ j ∧ G.Adj w.1 i ∧ G.Adj w.1 j)

theorem graphWedgeFinset_def [DecidableEq V] [DecidableRel G.Adj] :
    graphWedgeFinset G =
      Finset.univ.filter (fun w ↦
        ∃ i j : V, w.2 = s(i, j) ∧ i ≠ j ∧ G.Adj w.1 i ∧ G.Adj w.1 j) :=
  rfl

/-- Wedges reachable from `\mathcal{B}_r(v)` (`w_r(v)`, Algorithm 3). -/
noncomputable def wedgeBallFinset [DecidableEq V] [DecidableRel G.Adj] (v : V) (r : ℕ) :
    Finset (V × Sym2 V) :=
  (graphWedgeFinset G).filter (fun w ↦ w.1 ∈ nodeBallFinset G v r ∨
    ∃ u ∈ nodeBallFinset G v r, u ∈ w.2)

theorem wedgeBallFinset_def [DecidableEq V] [DecidableRel G.Adj] (v : V) (r : ℕ) :
    wedgeBallFinset G v r =
      (graphWedgeFinset G).filter (fun w ↦ w.1 ∈ nodeBallFinset G v r ∨
        ∃ u ∈ nodeBallFinset G v r, u ∈ w.2) :=
  rfl

/-- Induced `k`-vertex graphlets reachable from `\mathcal{B}_r(v)` (Algorithm 4). -/
noncomputable def graphletBallFinset [DecidableEq V] (P : Finset V → Prop) [DecidablePred P]
    (v : V) (r : ℕ) : Finset (Finset V) :=
  (Finset.univ.filter P).filter (fun H ↦ ∃ x ∈ nodeBallFinset G v r, x ∈ H)

theorem graphletBallFinset_def [DecidableEq V] (P : Finset V → Prop) [DecidablePred P]
    (v : V) (r : ℕ) :
    graphletBallFinset G P v r =
      (Finset.univ.filter P).filter (fun H ↦ ∃ x ∈ nodeBallFinset G v r, x ∈ H) :=
  rfl

end SubgraphBalls

end Papers.arxiv_2101_04610

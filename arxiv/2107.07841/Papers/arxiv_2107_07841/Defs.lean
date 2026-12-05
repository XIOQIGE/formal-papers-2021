module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christian Konrad, Kheeran K. Naidu, "On
   Two-Pass Streaming Algorithms for Maximum Bipartite Matching", arXiv:2107.07841,
   https://arxiv.org/abs/2107.07841. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Foundations.Data.BitString
public import CslibFrontier.Algorithms.Lean.MaxFlow.BipartiteMatching
public import CslibFrontier.Computability.Streaming.Basic
public import CslibFrontier.Probability.Product
public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Combinatorics.SimpleGraph.Bipartite
public import Mathlib.Data.Finset.Card
public import Mathlib.Probability.ProbabilityMassFunction.Constructions

import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Sum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Core Definitions for Two-Pass Streaming Maximum Bipartite Matching

Core carriers, matching and semi-matching predicates, Ruzsa-Szemerédi graphs
(`defn:RS_graph`), one-way communication and two-pass greedy-first streaming models, and
Algorithms 1–3 (`alg:greedy`, `alg:greedyd`, `alg:MainAlgo`) from Christian Konrad and
Kheeran K. Naidu, *On Two-Pass Streaming Algorithms for Maximum Bipartite Matching*
(`arXiv:2107.07841`).

## Main definitions

- `BipartiteGraph`: finite bipartite graph `G = (A, B, E)` with canonical embedding
  `BipartiteGraph.toSimpleGraph : SimpleGraph (A ⊕ B)` and matching number
  `BipartiteGraph.matchingNumber`, bridged to `Cslib.Algorithms.Lean.MaxFlow.IsMatching` and
  König's theorem (`Cslib.Algorithms.Lean.MaxFlow.exists_maxMatching_eq_minVertexCover`).
- `BipartiteGraph.IsMatching`, `BipartiteGraph.IsMaximalMatching`,
  `BipartiteGraph.IsSemiMatching`, `BipartiteGraph.IsInducedMatching`.
- `BipartiteGraph.IsRuzsaSzemerediGraph`: Definition 4 (`defn:RS_graph`) of
  `(r, t)`-Ruzsa-Szemerédi graphs.
- `greedyMatching`, `greedySemiMatching`: Algorithms 1 and 2 (`alg:greedy`, `alg:greedyd`).
- `ThreeAugPath`, `mainAlgoSL`, `mainAlgoSR`, `mainAlgoCandidatePaths`,
  `mainAlgoMaxDisjointCount`, `mainAlgoAugment`: Algorithm 3 (`alg:MainAlgo`).
- `subsamplePMF`: independent Bernoulli(`p`) subset sampling via `Cslib.Probability.PMF.pi`.
- `OneWayProtocol`, `TwoPassGreedyStreaming`: communication and two-pass streaming models.
-/

public section

namespace Papers.arxiv_2107_07841

open Cslib.Probability.PMF

/-! ### 1. Bipartite Graphs, Matchings, and Semi-Matchings -/

/-- A finite bipartite graph `G = (A, B, E)` represented by its finite edge set
`E ⊆ A × B`. -/
@[ext]
structure BipartiteGraph (A B : Type*) where
  /-- The finite set of edges between the left side `A` and the right side `B`. -/
  edges : Finset (A × B)

namespace BipartiteGraph

variable {A B : Type*}

/-- Canonical embedding of a directed edge `(a, b) : A × B` into unordered pairs on `A ⊕ B`. -/
@[expose]
def edgeToSym2 (e : A × B) : Sym2 (A ⊕ B) :=
  s(Sum.inl e.1, Sum.inr e.2)

/-- `edgeToSym2` is injective on `A × B`. -/
theorem edgeToSym2_injective : Function.Injective (@edgeToSym2 A B) := by
  intro ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ h
  simp only [edgeToSym2, Sym2.eq, Sym2.rel_iff', Prod.mk.injEq, Prod.swap_prod_mk,
    Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq, and_false, or_false] at h
  exact Prod.ext h.1 h.2

/-- Canonical `SimpleGraph (A ⊕ B)` associated with a bipartite graph `G = (A, B, E)`. -/
@[expose]
def toSimpleGraph (G : BipartiteGraph A B) : SimpleGraph (A ⊕ B) where
  Adj u v :=
    match u, v with
    | Sum.inl a, Sum.inr b => (a, b) ∈ G.edges
    | Sum.inr b, Sum.inl a => (a, b) ∈ G.edges
    | _, _ => False
  symm := ⟨fun u v h => by rcases u with a | b <;> rcases v with a' | b' <;> exact h⟩
  loopless := ⟨fun x => by cases x <;> exact id⟩

/-- Adjacency characterization of `toSimpleGraph` on left-right pairs. -/
@[simp]
theorem toSimpleGraph_adj_inl_inr (G : BipartiteGraph A B) (a : A) (b : B) :
    G.toSimpleGraph.Adj (Sum.inl a) (Sum.inr b) ↔ (a, b) ∈ G.edges :=
  Iff.rfl

/-- Adjacency characterization of `toSimpleGraph` on right-left pairs. -/
@[simp]
theorem toSimpleGraph_adj_inr_inl (G : BipartiteGraph A B) (b : B) (a : A) :
    G.toSimpleGraph.Adj (Sum.inr b) (Sum.inl a) ↔ (a, b) ∈ G.edges :=
  Iff.rfl

/-- Every `BipartiteGraph.toSimpleGraph` is bipartite in Mathlib's sense. -/
theorem isBipartite_toSimpleGraph (G : BipartiteGraph A B) : G.toSimpleGraph.IsBipartite :=
  ⟨SimpleGraph.Coloring.mk (fun u => if u.isLeft then (0 : Fin 2) else 1) (by
    rintro (a | b) (a' | b') h
    · exact False.elim h
    · simp
    · simp
    · exact False.elim h)⟩

/-- Left endpoints `A(F)` of an edge set `F ⊆ A × B`. -/
@[expose]
def leftVerts [DecidableEq A] (F : Finset (A × B)) : Finset A :=
  F.image Prod.fst

/-- Right endpoints `B(F)` of an edge set `F ⊆ A × B`. -/
@[expose]
def rightVerts [DecidableEq B] (F : Finset (A × B)) : Finset B :=
  F.image Prod.snd

/-- Degree `deg_F(a)` of a left vertex `a ∈ A` in an edge set `F ⊆ A × B`. -/
@[expose]
def degA [DecidableEq A] (F : Finset (A × B)) (a : A) : ℕ :=
  (F.filter (fun e => e.1 = a)).card

/-- Degree `deg_F(b)` of a right vertex `b ∈ B` in an edge set `F ⊆ A × B`. -/
@[expose]
def degB [DecidableEq B] (F : Finset (A × B)) (b : B) : ℕ :=
  (F.filter (fun e => e.2 = b)).card

/-- Membership in `leftVerts F`. -/
@[simp]
theorem mem_leftVerts_iff [DecidableEq A] {F : Finset (A × B)} {a : A} :
    a ∈ leftVerts F ↔ ∃ b, (a, b) ∈ F := by
  simp only [leftVerts, Finset.mem_image, Prod.exists]
  exact ⟨fun ⟨_, b, hab, hEq⟩ => ⟨b, hEq ▸ hab⟩, fun ⟨b, hab⟩ => ⟨a, b, hab, rfl⟩⟩

/-- Membership in `rightVerts F`. -/
@[simp]
theorem mem_rightVerts_iff [DecidableEq B] {F : Finset (A × B)} {b : B} :
    b ∈ rightVerts F ↔ ∃ a, (a, b) ∈ F := by
  simp only [rightVerts, Finset.mem_image, Prod.exists]
  exact ⟨fun ⟨a, _, hab, hEq⟩ => ⟨a, hEq ▸ hab⟩, fun ⟨a, hab⟩ => ⟨a, b, hab, rfl⟩⟩

/-- `degA F a = 0` iff `a ∉ leftVerts F`. -/
theorem degA_eq_zero_iff [DecidableEq A] {F : Finset (A × B)} {a : A} :
    degA F a = 0 ↔ a ∉ leftVerts F := by
  simp only [degA, Finset.card_eq_zero, Finset.filter_eq_empty_iff, mem_leftVerts_iff,
    not_exists]
  exact ⟨fun h b hb => h hb rfl, fun h ⟨a', b⟩ hmem heq => h b (heq ▸ hmem)⟩

/-- `degB F b = 0` iff `b ∉ rightVerts F`. -/
theorem degB_eq_zero_iff [DecidableEq B] {F : Finset (A × B)} {b : B} :
    degB F b = 0 ↔ b ∉ rightVerts F := by
  simp only [degB, Finset.card_eq_zero, Finset.filter_eq_empty_iff, mem_rightVerts_iff,
    not_exists]
  exact ⟨fun h a ha => h ha rfl, fun h ⟨a, b'⟩ hmem heq => h a (heq ▸ hmem)⟩

/-- `0 < degA F a` iff `a ∈ leftVerts F`. -/
theorem degA_pos_iff [DecidableEq A] {F : Finset (A × B)} {a : A} :
    0 < degA F a ↔ a ∈ leftVerts F := by
  rw [Nat.pos_iff_ne_zero, ne_eq, degA_eq_zero_iff, not_not]

/-- `0 < degB F b` iff `b ∈ rightVerts F`. -/
theorem degB_pos_iff [DecidableEq B] {F : Finset (A × B)} {b : B} :
    0 < degB F b ↔ b ∈ rightVerts F := by
  rw [Nat.pos_iff_ne_zero, ne_eq, degB_eq_zero_iff, not_not]

/-- Sum of `degA F a` over `a ∈ leftVerts F` equals `F.card`. -/
theorem sum_degA_leftVerts [DecidableEq A] (F : Finset (A × B)) :
    ∑ a ∈ leftVerts F, degA F a = F.card := by
  classical
  simpa only [degA, leftVerts] using (Finset.card_eq_sum_card_image Prod.fst F).symm

/-- Sum of `degB F b` over `b ∈ rightVerts F` equals `F.card`. -/
theorem sum_degB_rightVerts [DecidableEq B] (F : Finset (A × B)) :
    ∑ b ∈ rightVerts F, degB F b = F.card := by
  classical
  simpa only [degB, rightVerts] using (Finset.card_eq_sum_card_image Prod.snd F).symm

/-- `degA` is monotone under subset inclusion. -/
theorem degA_mono [DecidableEq A] {F₁ F₂ : Finset (A × B)} (h : F₁ ⊆ F₂) (a : A) :
    degA F₁ a ≤ degA F₂ a :=
  Finset.card_le_card (Finset.filter_subset_filter _ h)

/-- `degB` is monotone under subset inclusion. -/
theorem degB_mono [DecidableEq B] {F₁ F₂ : Finset (A × B)} (h : F₁ ⊆ F₂) (b : B) :
    degB F₁ b ≤ degB F₂ b :=
  Finset.card_le_card (Finset.filter_subset_filter _ h)

/-- `degA` after inserting a fresh edge. -/
theorem degA_insert [DecidableEq A] [DecidableEq B] {F : Finset (A × B)} {e : A × B}
    (he : e ∉ F) (a : A) :
    degA (insert e F) a = degA F a + if e.1 = a then 1 else 0 := by
  simp only [degA, Finset.filter_insert]
  split_ifs with h
  · rw [Finset.card_insert_of_notMem]
    simp [he]
  · simp

/-- `degB` after inserting a fresh edge. -/
theorem degB_insert [DecidableEq A] [DecidableEq B] {F : Finset (A × B)} {e : A × B}
    (he : e ∉ F) (b : B) :
    degB (insert e F) b = degB F b + if e.2 = b then 1 else 0 := by
  simp only [degB, Finset.filter_insert]
  split_ifs with h
  · rw [Finset.card_insert_of_notMem]
    simp [he]
  · simp

/-- `leftVerts` of the empty edge set is empty. -/
theorem leftVerts_empty [DecidableEq A] : leftVerts (∅ : Finset (A × B)) = ∅ := by
  simp [leftVerts]

/-- `rightVerts` of the empty edge set is empty. -/
theorem rightVerts_empty [DecidableEq B] : rightVerts (∅ : Finset (A × B)) = ∅ := by
  simp [rightVerts]

/-- `leftVerts` after inserting an edge. -/
theorem leftVerts_insert [DecidableEq A] [DecidableEq B] (e : A × B) (F : Finset (A × B)) :
    leftVerts (insert e F) = insert e.1 (leftVerts F) := by
  simp [leftVerts]

/-- `rightVerts` after inserting an edge. -/
theorem rightVerts_insert [DecidableEq A] [DecidableEq B] (e : A × B) (F : Finset (A × B)) :
    rightVerts (insert e F) = insert e.2 (rightVerts F) := by
  simp [rightVerts]

/-- `degA` of the empty edge set is zero. -/
theorem degA_empty [DecidableEq A] (a : A) : degA (∅ : Finset (A × B)) a = 0 := by
  simp [degA]

/-- `degB` of the empty edge set is zero. -/
theorem degB_empty [DecidableEq B] (b : B) : degB (∅ : Finset (A × B)) b = 0 := by
  simp [degB]

/-- Filter-cardinality formula for `degA`. -/
theorem degA_eq_card_filter [DecidableEq A] (F : Finset (A × B)) (a : A) :
    degA F a = (F.filter fun e => e.1 = a).card :=
  rfl

/-- Filter-cardinality formula for `degB`. -/
theorem degB_eq_card_filter [DecidableEq B] (F : Finset (A × B)) (b : B) :
    degB F b = (F.filter fun e => e.2 = b).card :=
  rfl

/-- `degA` on a swapped edge set equals `degB` on the original edge set. -/
theorem degA_map_swap [DecidableEq A] (F : Finset (B × A)) (a : A) :
    degA (F.map ⟨Prod.swap, Prod.swap_injective⟩) a = degB F a := by
  unfold degA degB
  rw [← Finset.card_map ⟨Prod.swap, Prod.swap_injective⟩]
  congr 1; ext ⟨u, v⟩; simp

/-- `degB` on a swapped edge set equals `degA` on the original edge set. -/
theorem degB_map_swap [DecidableEq B] (F : Finset (B × A)) (b : B) :
    degB (F.map ⟨Prod.swap, Prod.swap_injective⟩) b = degA F b := by
  unfold degA degB
  rw [← Finset.card_map ⟨Prod.swap, Prod.swap_injective⟩]
  congr 1; ext ⟨u, v⟩
  simp only [Finset.mem_map, Finset.mem_filter, Function.Embedding.coeFn_mk, Prod.exists,
    Prod.swap_prod_mk, Prod.mk.injEq, ↓existsAndEq, true_and, exists_eq_right, and_true,
    exists_eq_right_right]
  constructor <;> rintro ⟨h1, rfl⟩ <;> exact ⟨h1, rfl⟩

/-- Induced bipartite subgraph `G[U ∪ W]` keeping edges with left endpoint in `U` and right
endpoint in `W`. -/
@[expose]
def induce [DecidableEq A] [DecidableEq B] (G : BipartiteGraph A B) (U : Finset A)
    (W : Finset B) : BipartiteGraph A B :=
  ⟨G.edges.filter (fun e => e.1 ∈ U ∧ e.2 ∈ W)⟩

/-- Membership in `(G.induce U W).edges`. -/
@[simp]
theorem mem_induce_edges [DecidableEq A] [DecidableEq B] {G : BipartiteGraph A B}
    {U : Finset A} {W : Finset B} {e : A × B} :
    e ∈ (G.induce U W).edges ↔ e ∈ G.edges ∧ e.1 ∈ U ∧ e.2 ∈ W := by
  simp [induce]

/-- Swapping the two sides of a bipartite graph. -/
@[expose]
def swap (G : BipartiteGraph A B) : BipartiteGraph B A :=
  ⟨G.edges.map ⟨Prod.swap, Prod.swap_injective⟩⟩

/-- Membership in `G.swap.edges`. -/
@[simp]
theorem mem_swap_edges {G : BipartiteGraph A B} {b : B} {a : A} :
    (b, a) ∈ G.swap.edges ↔ (a, b) ∈ G.edges := by
  simp [swap]

/-- A subset `M ⊆ G.edges` is a **matching** in `G` if distinct edges in `M` share neither their
left nor their right endpoint. -/
def IsMatching (G : BipartiteGraph A B) (M : Finset (A × B)) : Prop :=
  M ⊆ G.edges ∧
    (∀ e₁ ∈ M, ∀ e₂ ∈ M, e₁.1 = e₂.1 → e₁ = e₂) ∧
    (∀ e₁ ∈ M, ∀ e₂ ∈ M, e₁.2 = e₂.2 → e₁ = e₂)

/-- Logical characterization of `IsMatching`. -/
theorem isMatching_iff {G : BipartiteGraph A B} {M : Finset (A × B)} :
    G.IsMatching M ↔
      M ⊆ G.edges ∧
        (∀ e₁ ∈ M, ∀ e₂ ∈ M, e₁.1 = e₂.1 → e₁ = e₂) ∧
        (∀ e₁ ∈ M, ∀ e₂ ∈ M, e₁.2 = e₂.2 → e₁ = e₂) :=
  Iff.rfl

/-- Bridge to `Cslib.Algorithms.Lean.MaxFlow.IsMatching`. -/
theorem isMatching_iff_maxFlow [DecidableEq A] [DecidableEq B] {G : BipartiteGraph A B}
    {M : Finset (A × B)} :
    G.IsMatching M ↔
      Cslib.Algorithms.Lean.MaxFlow.IsMatching (fun e => decide (e ∈ G.edges)) M := by
  simp only [IsMatching, Cslib.Algorithms.Lean.MaxFlow.IsMatching, decide_eq_true_eq]
  constructor
  · rintro ⟨hsub, h1, h2⟩
    exact ⟨fun e he => hsub he,
      fun u v₁ v₂ m₁ m₂ => congrArg Prod.snd (h1 (u, v₁) m₁ (u, v₂) m₂ rfl),
      fun u₁ u₂ v m₁ m₂ => congrArg Prod.fst (h2 (u₁, v) m₁ (u₂, v) m₂ rfl)⟩
  · rintro ⟨hsub, h1, h2⟩
    refine ⟨fun e he => hsub e he, ?_, ?_⟩
    · rintro ⟨a₁, b₁⟩ m₁ ⟨a₂, b₂⟩ m₂ ha
      subst ha
      exact Prod.ext rfl (h1 a₁ b₁ b₂ m₁ m₂)
    · rintro ⟨a₁, b₁⟩ m₁ ⟨a₂, b₂⟩ m₂ hb
      subst hb
      exact Prod.ext (h2 a₁ a₂ b₁ m₁ m₂) rfl

/-- The empty edge set is always a matching. -/
@[simp]
theorem isMatching_empty (G : BipartiteGraph A B) : G.IsMatching ∅ :=
  ⟨Finset.empty_subset _, fun _ h => False.elim (Finset.notMem_empty _ h),
    fun _ h => False.elim (Finset.notMem_empty _ h)⟩

/-- Any subset of a matching is a matching. -/
theorem IsMatching.subset {G : BipartiteGraph A B} {M₁ M₂ : Finset (A × B)}
    (hM : G.IsMatching M₂) (hsub : M₁ ⊆ M₂) : G.IsMatching M₁ :=
  ⟨hsub.trans hM.1, fun e₁ h₁ e₂ h₂ => hM.2.1 e₁ (hsub h₁) e₂ (hsub h₂),
    fun e₁ h₁ e₂ h₂ => hM.2.2 e₁ (hsub h₁) e₂ (hsub h₂)⟩

/-- Every left vertex has degree at most `1` in a matching. -/
theorem IsMatching.degA_le_one [DecidableEq A] {G : BipartiteGraph A B} {M : Finset (A × B)}
    (hM : G.IsMatching M) (a : A) : degA M a ≤ 1 := by
  rw [degA, Finset.card_le_one]
  intro e₁ h₁ e₂ h₂
  simp only [Finset.mem_filter] at h₁ h₂
  exact hM.2.1 e₁ h₁.1 e₂ h₂.1 (h₁.2.trans h₂.2.symm)

/-- Every right vertex has degree at most `1` in a matching. -/
theorem IsMatching.degB_le_one [DecidableEq B] {G : BipartiteGraph A B} {M : Finset (A × B)}
    (hM : G.IsMatching M) (b : B) : degB M b ≤ 1 := by
  rw [degB, Finset.card_le_one]
  intro e₁ h₁ e₂ h₂
  simp only [Finset.mem_filter] at h₁ h₂
  exact hM.2.2 e₁ h₁.1 e₂ h₂.1 (h₁.2.trans h₂.2.symm)

/-- The number of matched left vertices equals `M.card`. -/
theorem IsMatching.card_leftVerts [DecidableEq A] {G : BipartiteGraph A B} {M : Finset (A × B)}
    (hM : G.IsMatching M) : (leftVerts M).card = M.card :=
  Finset.card_image_of_injOn fun e₁ h₁ e₂ h₂ heq => hM.2.1 e₁ h₁ e₂ h₂ heq

/-- The number of matched right vertices equals `M.card`. -/
theorem IsMatching.card_rightVerts [DecidableEq B] {G : BipartiteGraph A B} {M : Finset (A × B)}
    (hM : G.IsMatching M) : (rightVerts M).card = M.card :=
  Finset.card_image_of_injOn fun e₁ h₁ e₂ h₂ heq => hM.2.2 e₁ h₁ e₂ h₂ heq

/-- The matching number `μ(G)` of a finite bipartite graph `G`, defined as the maximum
cardinality of a matching `M ⊆ G.edges`. -/
noncomputable def matchingNumber (G : BipartiteGraph A B) : ℕ :=
  have := Classical.decPred (fun M : Finset (A × B) => G.IsMatching M)
  (G.edges.powerset.filter G.IsMatching).sup Finset.card

/-- Every matching in `G` has cardinality at most `G.matchingNumber`. -/
theorem IsMatching.card_le_matchingNumber {G : BipartiteGraph A B}
    {M : Finset (A × B)} (hM : G.IsMatching M) : M.card ≤ G.matchingNumber := by
  classical
  unfold matchingNumber
  exact Finset.le_sup (f := Finset.card)
    (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hM.1, hM⟩)

/-- Every finite bipartite graph admits a maximum matching of cardinality `G.matchingNumber`. -/
theorem exists_maximum_matching (G : BipartiteGraph A B) :
    ∃ M : Finset (A × B), G.IsMatching M ∧ M.card = G.matchingNumber := by
  classical
  let s := G.edges.powerset.filter G.IsMatching
  have hne : s.Nonempty := ⟨∅, Finset.mem_filter.mpr
    ⟨Finset.mem_powerset.mpr (Finset.empty_subset _), G.isMatching_empty⟩⟩
  obtain ⟨M, hMs, hMmax⟩ := Finset.exists_mem_eq_sup s hne Finset.card
  simp only [s, Finset.mem_filter, Finset.mem_powerset] at hMs
  exact ⟨M, hMs.2, by simpa [matchingNumber, s] using hMmax.symm⟩

/-- Swapping sides maps matchings of `H` to matchings of `H.swap`. -/
theorem IsMatching.map_swap {X Y : Type*} {H : BipartiteGraph X Y}
    {M : Finset (X × Y)} (hM : H.IsMatching M) :
    H.swap.IsMatching (M.map ⟨Prod.swap, Prod.swap_injective⟩) := by
  refine ⟨?_, ?_, ?_⟩
  · intro e he
    rcases Finset.mem_map.mp he with ⟨⟨x, y⟩, hxy, rfl⟩
    exact mem_swap_edges.mpr (hM.1 hxy)
  · intro e₁ h₁ e₂ h₂ ha
    rcases Finset.mem_map.mp h₁ with ⟨p₁, hp₁, rfl⟩
    rcases Finset.mem_map.mp h₂ with ⟨p₂, hp₂, rfl⟩
    exact congrArg Prod.swap (hM.2.2 p₁ hp₁ p₂ hp₂ ha)
  · intro e₁ h₁ e₂ h₂ hb
    rcases Finset.mem_map.mp h₁ with ⟨p₁, hp₁, rfl⟩
    rcases Finset.mem_map.mp h₂ with ⟨p₂, hp₂, rfl⟩
    exact congrArg Prod.swap (hM.2.1 p₁ hp₁ p₂ hp₂ hb)

/-- Swapping sides preserves the matching number. -/
theorem swap_matchingNumber (G : BipartiteGraph A B) :
    G.swap.matchingNumber = G.matchingNumber := by
  obtain ⟨M₁, hM₁, hc₁⟩ := G.exists_maximum_matching
  obtain ⟨M₂, hM₂, hc₂⟩ := G.swap.exists_maximum_matching
  have hle1 : G.matchingNumber ≤ G.swap.matchingNumber := by
    rw [← hc₁, ← Finset.card_map ⟨Prod.swap, Prod.swap_injective⟩]
    exact hM₁.map_swap.card_le_matchingNumber
  have hle2 : G.swap.matchingNumber ≤ G.matchingNumber := by
    have hsw : G.swap.swap = G := by
      ext ⟨a, b⟩; simp [swap]
    rw [← hc₂, ← Finset.card_map ⟨Prod.swap, Prod.swap_injective⟩, ← hsw]
    exact hM₂.map_swap.card_le_matchingNumber
  exact le_antisymm hle2 hle1

/-- Monotonicity of `matchingNumber` under edge inclusion. -/
theorem matchingNumber_mono {G₁ G₂ : BipartiteGraph A B}
    (h : G₁.edges ⊆ G₂.edges) : G₁.matchingNumber ≤ G₂.matchingNumber := by
  obtain ⟨M, hM, hcard⟩ := G₁.exists_maximum_matching
  rw [← hcard]
  exact IsMatching.card_le_matchingNumber ⟨hM.1.trans h, hM.2.1, hM.2.2⟩

/-- König's vertex cover theorem for `BipartiteGraph`, derived directly from
`Cslib.Algorithms.Lean.MaxFlow.exists_maxMatching_eq_minVertexCover`. -/
theorem exists_vertex_cover_card_eq_matchingNumber [Finite A] [Finite B]
    (G : BipartiteGraph A B) :
    ∃ (CA : Finset A) (CB : Finset B),
      CA.card + CB.card = G.matchingNumber ∧
      ∀ e ∈ G.edges, e.1 ∈ CA ∨ e.2 ∈ CB := by
  classical
  obtain ⟨M, C, hMmax, hCmin, hEq⟩ :=
    Cslib.Algorithms.Lean.MaxFlow.exists_maxMatching_eq_minVertexCover
      (fun e : A × B => decide (e ∈ G.edges))
  have hM : G.IsMatching M := isMatching_iff_maxFlow.mpr hMmax.1
  have hMcard : M.card = G.matchingNumber := by
    refine le_antisymm hM.card_le_matchingNumber ?_
    obtain ⟨M', hM', hcard'⟩ := G.exists_maximum_matching
    rw [← hcard']
    exact hMmax.2 M' (isMatching_iff_maxFlow.mp hM')
  refine ⟨C.left, C.right, ?_, ?_⟩
  · simpa [Cslib.Algorithms.Lean.MaxFlow.VertexCover.size, hMcard] using hEq.symm
  · intro ⟨a, b⟩ hab
    exact hCmin.1 a b (decide_eq_true hab)

/-- A matching `M` in `G` is **maximal** if every edge of `G` shares an endpoint with some edge
of `M`. -/
def IsMaximalMatching [DecidableEq A] [DecidableEq B] (G : BipartiteGraph A B)
    (M : Finset (A × B)) : Prop :=
  G.IsMatching M ∧ ∀ e ∈ G.edges, e.1 ∈ leftVerts M ∨ e.2 ∈ rightVerts M

/-- Logical characterization of `IsMaximalMatching`. -/
theorem isMaximalMatching_iff [DecidableEq A] [DecidableEq B] {G : BipartiteGraph A B}
    {M : Finset (A × B)} :
    G.IsMaximalMatching M ↔
      G.IsMatching M ∧ ∀ e ∈ G.edges, e.1 ∈ leftVerts M ∨ e.2 ∈ rightVerts M :=
  Iff.rfl

/-- A maximal matching has size at least half the matching number (`|M| ≥ μ(G) / 2`). -/
theorem IsMaximalMatching.matchingNumber_le_two_mul [DecidableEq A] [DecidableEq B]
    {G : BipartiteGraph A B} {M : Finset (A × B)}
    (hM : G.IsMaximalMatching M) : G.matchingNumber ≤ 2 * M.card := by
  obtain ⟨Mstar, hMstar, hcard⟩ := G.exists_maximum_matching
  rw [← hcard]
  have hsub : Mstar ⊆ Mstar.filter (fun e => e.1 ∈ leftVerts M) ∪
      Mstar.filter (fun e => e.2 ∈ rightVerts M) := by
    intro e he
    rcases hM.2 e (hMstar.1 he) with ha | hb
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨he, ha⟩)
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨he, hb⟩)
  have h1 : (Mstar.filter (fun e => e.1 ∈ leftVerts M)).card ≤ (leftVerts M).card := by
    calc (Mstar.filter (fun e => e.1 ∈ leftVerts M)).card
        = ((Mstar.filter (fun e => e.1 ∈ leftVerts M)).image Prod.fst).card := by
          symm
          exact Finset.card_image_of_injOn fun e₁ h₁ e₂ h₂ heq =>
            hMstar.2.1 e₁ (Finset.mem_filter.mp h₁).1 e₂ (Finset.mem_filter.mp h₂).1 heq
      _ ≤ (leftVerts M).card := Finset.card_le_card (by
          intro a ha
          rcases Finset.mem_image.mp ha with ⟨e, he, rfl⟩
          exact (Finset.mem_filter.mp he).2)
  have h2 : (Mstar.filter (fun e => e.2 ∈ rightVerts M)).card ≤ (rightVerts M).card := by
    calc (Mstar.filter (fun e => e.2 ∈ rightVerts M)).card
        = ((Mstar.filter (fun e => e.2 ∈ rightVerts M)).image Prod.snd).card := by
          symm
          exact Finset.card_image_of_injOn fun e₁ h₁ e₂ h₂ heq =>
            hMstar.2.2 e₁ (Finset.mem_filter.mp h₁).1 e₂ (Finset.mem_filter.mp h₂).1 heq
      _ ≤ (rightVerts M).card := Finset.card_le_card (by
          intro b hb
          rcases Finset.mem_image.mp hb with ⟨e, he, rfl⟩
          exact (Finset.mem_filter.mp he).2)
  have hle := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
  rw [hM.1.card_leftVerts] at h1
  rw [hM.1.card_rightVerts] at h2
  omega

/-- A **degree-`d`-constrained semi-matching** in `G = (A, B, E)` (Section 1, L184) is a subset
`S ⊆ G.edges` with `deg_S(a) ≤ 1` for all `a ∈ A` and `deg_S(b) ≤ d` for all `b ∈ B`. -/
def IsSemiMatching [DecidableEq A] [DecidableEq B] (G : BipartiteGraph A B) (d : ℕ)
    (S : Finset (A × B)) : Prop :=
  S ⊆ G.edges ∧ (∀ a : A, degA S a ≤ 1) ∧ (∀ b : B, degB S b ≤ d)

/-- Logical characterization of `IsSemiMatching`. -/
theorem isSemiMatching_iff [DecidableEq A] [DecidableEq B] {G : BipartiteGraph A B} {d : ℕ}
    {S : Finset (A × B)} :
    G.IsSemiMatching d S ↔
      S ⊆ G.edges ∧ (∀ a : A, degA S a ≤ 1) ∧ (∀ b : B, degB S b ≤ d) :=
  Iff.rfl

/-- In a degree-`d`-constrained semi-matching (`d ≥ 1`), the number of edges is at most
`d * μ(G)`. -/
theorem IsSemiMatching.card_le_mul_matchingNumber [Finite A] [Finite B] [DecidableEq A]
    [DecidableEq B] {G : BipartiteGraph A B} {d : ℕ} {S : Finset (A × B)}
    (hd : 1 ≤ d) (hS : G.IsSemiMatching d S) : S.card ≤ d * G.matchingNumber := by
  obtain ⟨CA, CB, hCcard, hCcov⟩ := G.exists_vertex_cover_card_eq_matchingNumber
  have hsub : S ⊆ CA.biUnion (fun a => S.filter fun e => e.1 = a) ∪
      CB.biUnion (fun b => S.filter fun e => e.2 = b) := by
    intro e he
    rcases hCcov e (hS.1 he) with ha | hb
    · exact Finset.mem_union_left _
        (Finset.mem_biUnion.mpr ⟨e.1, ha, Finset.mem_filter.mpr ⟨he, rfl⟩⟩)
    · exact Finset.mem_union_right _
        (Finset.mem_biUnion.mpr ⟨e.2, hb, Finset.mem_filter.mpr ⟨he, rfl⟩⟩)
  have hA : (CA.biUnion (fun a => S.filter fun e => e.1 = a)).card ≤ CA.card := by
    calc (CA.biUnion (fun a => S.filter fun e => e.1 = a)).card
        ≤ ∑ a ∈ CA, degA S a := Finset.card_biUnion_le
      _ ≤ ∑ _a ∈ CA, 1 := Finset.sum_le_sum fun a _ => hS.2.1 a
      _ = CA.card := by simp
  have hB : (CB.biUnion (fun b => S.filter fun e => e.2 = b)).card ≤ d * CB.card := by
    calc (CB.biUnion (fun b => S.filter fun e => e.2 = b)).card
        ≤ ∑ b ∈ CB, degB S b := Finset.card_biUnion_le
      _ ≤ ∑ _b ∈ CB, d := Finset.sum_le_sum fun b _ => hS.2.2 b
      _ = d * CB.card := by simp [Nat.mul_comm]
  have hle := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
  have hCA_le : CA.card ≤ d * CA.card := Nat.le_mul_of_pos_left _ (by omega)
  rw [← hCcard, Nat.mul_add]
  omega

/-- An **induced matching** in `G` (Section 2, L244): `M` is a matching in `G` and the subgraph
of `G` induced by the endpoints of `M` has edge set equal to `M`. -/
def IsInducedMatching (G : BipartiteGraph A B) (M : Finset (A × B)) : Prop :=
  G.IsMatching M ∧
    ∀ a b, (a, b) ∈ G.edges → (∃ b₁, (a, b₁) ∈ M) → (∃ a₂, (a₂, b) ∈ M) → (a, b) ∈ M

/-- Logical characterization of `IsInducedMatching`. -/
theorem isInducedMatching_iff {G : BipartiteGraph A B} {M : Finset (A × B)} :
    G.IsInducedMatching M ↔
      G.IsMatching M ∧
        ∀ a b, (a, b) ∈ G.edges → (∃ b₁, (a, b₁) ∈ M) → (∃ a₂, (a₂, b) ∈ M) → (a, b) ∈ M :=
  Iff.rfl

/-- Bipartite characterization of `IsInducedMatching` using `leftVerts` and `rightVerts`. -/
theorem isInducedMatching_iff_bipartite [DecidableEq A] [DecidableEq B]
    {G : BipartiteGraph A B} {M : Finset (A × B)} :
    G.IsInducedMatching M ↔
      G.IsMatching M ∧
        ∀ a b, (a, b) ∈ G.edges → a ∈ leftVerts M → b ∈ rightVerts M → (a, b) ∈ M := by
  simp only [IsInducedMatching, mem_leftVerts_iff, mem_rightVerts_iff]

/-- **Definition 4 (`defn:RS_graph`, main.tex:265–267)**: A bipartite graph `G = (A, B, E)` is
an `(r, t)`-Ruzsa-Szemerédi graph if `G.edges` can be partitioned into `t` pairwise disjoint
induced matchings `M₁, …, M_t` each of cardinality at least `r`. -/
def IsRuzsaSzemerediGraph (G : BipartiteGraph A B) (r t : ℕ) : Prop :=
  ∃ M : Fin t → Finset (A × B),
    (∀ i j, i ≠ j → Disjoint (M i) (M j)) ∧
    (∀ e, e ∈ G.edges ↔ ∃ i, e ∈ M i) ∧
    (∀ i, r ≤ (M i).card) ∧
    (∀ i, G.IsInducedMatching (M i))

/-- Logical characterization of `IsRuzsaSzemerediGraph`. -/
theorem isRuzsaSzemerediGraph_iff {G : BipartiteGraph A B} {r t : ℕ} :
    G.IsRuzsaSzemerediGraph r t ↔
      ∃ M : Fin t → Finset (A × B),
        (∀ i j, i ≠ j → Disjoint (M i) (M j)) ∧
        (∀ e, e ∈ G.edges ↔ ∃ i, e ∈ M i) ∧
        (∀ i, r ≤ (M i).card) ∧
        (∀ i, G.IsInducedMatching (M i)) :=
  Iff.rfl

end BipartiteGraph

/-! ### 2. Edge Streams and Greedy Algorithms (Algorithms 1 & 2) -/

section GreedyAlgorithms

variable {A B : Type*}

/-- A list `π` is an edge stream of a bipartite graph `G` if it lists every edge of `G`
without duplicates. -/
def IsEdgeStream (G : BipartiteGraph A B) (π : List (A × B)) : Prop :=
  π.Nodup ∧ ∀ e, e ∈ π ↔ e ∈ G.edges

/-- Logical characterization of `IsEdgeStream`. -/
theorem isEdgeStream_iff {G : BipartiteGraph A B} {π : List (A × B)} :
    IsEdgeStream G π ↔ π.Nodup ∧ ∀ e, e ∈ π ↔ e ∈ G.edges :=
  Iff.rfl

/-- Single step of Algorithm 1 (`alg:greedy`): insert `e = (a, b)` into `M` iff both endpoints
are currently unmatched. -/
@[expose]
def greedyStep [DecidableEq A] [DecidableEq B] (M : Finset (A × B)) (e : A × B) :
    Finset (A × B) :=
  if e.1 ∉ BipartiteGraph.leftVerts M ∧ e.2 ∉ BipartiteGraph.rightVerts M then
    insert e M
  else M

/-- **Algorithm 1 (`alg:greedy`, main.tex:154–164)**: The one-pass `Greedy` matching algorithm
on an edge stream `π`. -/
@[expose]
def greedyMatching [DecidableEq A] [DecidableEq B] (π : List (A × B)) : Finset (A × B) :=
  π.foldl greedyStep ∅

/-- `greedyStep` inserts `e` when both endpoints are unmatched. -/
theorem greedyStep_of_notMem [DecidableEq A] [DecidableEq B] {M : Finset (A × B)} {e : A × B}
    (ha : e.1 ∉ BipartiteGraph.leftVerts M) (hb : e.2 ∉ BipartiteGraph.rightVerts M) :
    greedyStep M e = insert e M := by
  simp [greedyStep, ha, hb]

/-- `greedyStep` leaves `M` unchanged when `e.1` is already matched. -/
theorem greedyStep_of_mem_left [DecidableEq A] [DecidableEq B] {M : Finset (A × B)} {e : A × B}
    (ha : e.1 ∈ BipartiteGraph.leftVerts M) : greedyStep M e = M := by
  simp [greedyStep, ha]

/-- `greedyStep` leaves `M` unchanged when `e.2` is already matched. -/
theorem greedyStep_of_mem_right [DecidableEq A] [DecidableEq B] {M : Finset (A × B)} {e : A × B}
    (hb : e.2 ∈ BipartiteGraph.rightVerts M) : greedyStep M e = M := by
  simp [greedyStep, hb]

/-- `greedyMatching` folds `greedyStep` from `∅`. -/
theorem greedyMatching_eq_foldl [DecidableEq A] [DecidableEq B] (π : List (A × B)) :
    greedyMatching π = π.foldl greedyStep ∅ :=
  rfl

private theorem greedyStep_subset [DecidableEq A] [DecidableEq B] (M : Finset (A × B))
    (e : A × B) : M ⊆ greedyStep M e := by
  unfold greedyStep
  split_ifs
  · exact Finset.subset_insert e M
  · exact Finset.Subset.rfl

private theorem foldl_greedyStep_subset [DecidableEq A] [DecidableEq B] (π : List (A × B))
    (M : Finset (A × B)) : M ⊆ π.foldl greedyStep M := by
  induction π generalizing M with
  | nil => exact Finset.Subset.rfl
  | cons e rest ih => exact (greedyStep_subset M e).trans (ih _)

private theorem foldl_greedyStep_isMatching [DecidableEq A] [DecidableEq B]
    {G : BipartiteGraph A B} (π : List (A × B)) (hπ : ∀ e ∈ π, e ∈ G.edges)
    (M : Finset (A × B)) (hM : G.IsMatching M) :
    G.IsMatching (π.foldl greedyStep M) := by
  induction π generalizing M with
  | nil => exact hM
  | cons e rest ih =>
    apply ih (fun x hx => hπ x (List.mem_cons_of_mem e hx))
    unfold greedyStep
    split_ifs with h
    · refine ⟨Finset.insert_subset (hπ e List.mem_cons_self) hM.1, ?_, ?_⟩
      · intro e₁ h₁ e₂ h₂ ha
        rcases Finset.mem_insert.mp h₁ with rfl | h₁' <;>
          rcases Finset.mem_insert.mp h₂ with rfl | h₂'
        · rfl
        · exfalso; exact h.1 (BipartiteGraph.mem_leftVerts_iff.mpr ⟨e₂.2, ha ▸ h₂'⟩)
        · exfalso; exact h.1 (BipartiteGraph.mem_leftVerts_iff.mpr ⟨e₁.2, ha.symm ▸ h₁'⟩)
        · exact hM.2.1 e₁ h₁' e₂ h₂' ha
      · intro e₁ h₁ e₂ h₂ hb
        rcases Finset.mem_insert.mp h₁ with rfl | h₁' <;>
          rcases Finset.mem_insert.mp h₂ with rfl | h₂'
        · rfl
        · exfalso; exact h.2 (BipartiteGraph.mem_rightVerts_iff.mpr ⟨e₂.1, hb ▸ h₂'⟩)
        · exfalso; exact h.2 (BipartiteGraph.mem_rightVerts_iff.mpr ⟨e₁.1, hb.symm ▸ h₁'⟩)
        · exact hM.2.2 e₁ h₁' e₂ h₂' hb
    · exact hM

private theorem foldl_greedyStep_covers [DecidableEq A] [DecidableEq B] (π : List (A × B))
    (M : Finset (A × B)) :
    ∀ e ∈ π, e.1 ∈ BipartiteGraph.leftVerts (π.foldl greedyStep M) ∨
      e.2 ∈ BipartiteGraph.rightVerts (π.foldl greedyStep M) := by
  induction π generalizing M with
  | nil => intro e he; cases he
  | cons x rest ih =>
    intro e he
    rcases List.mem_cons.mp he with rfl | hrest
    · have hsub := foldl_greedyStep_subset rest (greedyStep M e)
      have hcov : e.1 ∈ BipartiteGraph.leftVerts (greedyStep M e) ∨
          e.2 ∈ BipartiteGraph.rightVerts (greedyStep M e) := by
        unfold greedyStep
        split_ifs with h
        · exact Or.inl (BipartiteGraph.mem_leftVerts_iff.mpr ⟨e.2, Finset.mem_insert_self _ _⟩)
        · by_cases ha : e.1 ∈ BipartiteGraph.leftVerts M
          · exact Or.inl ha
          · push Not at h
            exact Or.inr (h ha)
      rcases hcov with ha | hb
      · exact Or.inl (Finset.image_subset_image hsub ha)
      · exact Or.inr (Finset.image_subset_image hsub hb)
    · exact ih (greedyStep M x) e hrest

/-- `greedyMatching π` is always a matching of `G` when `π` consists of edges of `G`. -/
theorem isMatching_greedyMatching [DecidableEq A] [DecidableEq B] {G : BipartiteGraph A B}
    {π : List (A × B)} (hπ : ∀ e ∈ π, e ∈ G.edges) : G.IsMatching (greedyMatching π) :=
  foldl_greedyStep_isMatching π hπ ∅ (G.isMatching_empty)

/-- `greedyMatching π` returns a maximal matching of `G` for any edge stream `π` of `G`. -/
theorem isMaximalMatching_greedyMatching [DecidableEq A] [DecidableEq B]
    {G : BipartiteGraph A B} {π : List (A × B)} (hπ : IsEdgeStream G π) :
    G.IsMaximalMatching (greedyMatching π) :=
  ⟨isMatching_greedyMatching (fun e he => (hπ.2 e).mp he),
    fun e he => foldl_greedyStep_covers π ∅ e ((hπ.2 e).mpr he)⟩

/-- If a stream starts with a maximal matching `P`, then `greedyMatching` recovers `P`
exactly. -/
theorem greedyMatching_prefix_maximal [DecidableEq A] [DecidableEq B] {G : BipartiteGraph A B}
    {P : Finset (A × B)} (hP : G.IsMaximalMatching P)
    {π₁ π₂ : List (A × B)} (hπ₁ : ∀ e, e ∈ π₁ ↔ e ∈ P) (hπ₂ : ∀ e ∈ π₂, e ∈ G.edges) :
    greedyMatching (π₁ ++ π₂) = P := by
  have h1 : ∀ l : List (A × B), (∀ e ∈ l, e ∈ P) →
      ∀ M ⊆ P, l.foldl greedyStep M = M ∪ l.toFinset := by
    intro l
    induction l with
    | nil => intro _ M _; simp
    | cons x rest ih =>
      intro hl M hMP
      have hxP : x ∈ P := hl x List.mem_cons_self
      have hstep : greedyStep M x = insert x M := by
        unfold greedyStep
        split_ifs with h
        · rfl
        · by_cases hxM : x ∈ M
          · exact (Finset.insert_eq_of_mem hxM).symm
          · exfalso
            apply h
            constructor
            · intro ha
              obtain ⟨b, hab⟩ := BipartiteGraph.mem_leftVerts_iff.mp ha
              have hEq := hP.1.2.1 (x.1, b) (hMP hab) x hxP rfl
              exact hxM (hEq ▸ hab)
            · intro hb
              obtain ⟨a, hab⟩ := BipartiteGraph.mem_rightVerts_iff.mp hb
              have hEq := hP.1.2.2 (a, x.2) (hMP hab) x hxP rfl
              exact hxM (hEq ▸ hab)
      simp only [List.foldl_cons, hstep, List.toFinset_cons]
      rw [ih (fun y hy => hl y (List.mem_cons_of_mem x hy)) (insert x M)
        (Finset.insert_subset hxP hMP)]
      ext y
      simp only [Finset.mem_union, Finset.mem_insert]
      tauto
  have h2 : ∀ l : List (A × B), (∀ e ∈ l, e ∈ G.edges) → l.foldl greedyStep P = P := by
    intro l
    induction l with
    | nil => intro _; rfl
    | cons x rest ih =>
      intro hl
      have hstep : greedyStep P x = P := by
        unfold greedyStep
        split_ifs with h
        · exfalso
          rcases hP.2 x (hl x List.mem_cons_self) with ha | hb
          · exact h.1 ha
          · exact h.2 hb
        · rfl
      simp only [List.foldl_cons, hstep]
      exact ih (fun y hy => hl y (List.mem_cons_of_mem x hy))
  unfold greedyMatching
  rw [List.foldl_append, h1 π₁ (fun e he => (hπ₁ e).mp he) ∅ (Finset.empty_subset _)]
  have hPeq : (∅ ∪ π₁.toFinset) = P := by
    ext e
    simp [hπ₁]
  rw [hPeq]
  exact h2 π₂ hπ₂

/-- Single step of Algorithm 2 (`alg:greedyd`): insert `(a, b)` into `S` iff `deg_S(a) = 0` and
`deg_S(b) < d`. -/
@[expose]
def greedySemiStep [DecidableEq A] [DecidableEq B] (d : ℕ) (S : Finset (A × B)) (e : A × B) :
    Finset (A × B) :=
  if BipartiteGraph.degA S e.1 = 0 ∧ BipartiteGraph.degB S e.2 < d then
    insert e S
  else S

/-- **Algorithm 2 (`alg:greedyd`, main.tex:167–177)**: The one-pass `Greedy_d` semi-matching
algorithm on an edge stream `π`. -/
@[expose]
def greedySemiMatching [DecidableEq A] [DecidableEq B] (d : ℕ) (π : List (A × B)) :
    Finset (A × B) :=
  π.foldl (greedySemiStep d) ∅

/-- Conditional expansion of `greedySemiStep`. -/
theorem greedySemiStep_eq_ite [DecidableEq A] [DecidableEq B] (d : ℕ) (S : Finset (A × B))
    (e : A × B) :
    greedySemiStep d S e =
      if BipartiteGraph.degA S e.1 = 0 ∧ BipartiteGraph.degB S e.2 < d then insert e S else S :=
  rfl

/-- `greedySemiStep` inserts `e` when its left endpoint has degree `0` and right endpoint has
degree `< d`. -/
theorem greedySemiStep_of_accept [DecidableEq A] [DecidableEq B] {d : ℕ} {S : Finset (A × B)}
    {e : A × B} (ha : BipartiteGraph.degA S e.1 = 0) (hb : BipartiteGraph.degB S e.2 < d) :
    greedySemiStep d S e = insert e S := by
  simp [greedySemiStep, ha, hb]

/-- `greedySemiStep` leaves `S` unchanged when the degree condition fails. -/
theorem greedySemiStep_of_reject [DecidableEq A] [DecidableEq B] {d : ℕ} {S : Finset (A × B)}
    {e : A × B} (h : ¬ (BipartiteGraph.degA S e.1 = 0 ∧ BipartiteGraph.degB S e.2 < d)) :
    greedySemiStep d S e = S := by
  simp [greedySemiStep, h]

/-- `greedySemiMatching` folds `greedySemiStep d` from `∅`. -/
theorem greedySemiMatching_eq_foldl [DecidableEq A] [DecidableEq B] (d : ℕ) (π : List (A × B)) :
    greedySemiMatching d π = π.foldl (greedySemiStep d) ∅ :=
  rfl

/-- `greedySemiStep` only adds edges. -/
theorem greedySemiStep_subset [DecidableEq A] [DecidableEq B] (d : ℕ) (S : Finset (A × B))
    (e : A × B) : S ⊆ greedySemiStep d S e := by
  unfold greedySemiStep
  split_ifs
  · exact Finset.subset_insert e S
  · exact Finset.Subset.rfl

/-- `foldl (greedySemiStep d)` is monotone with respect to the starting set. -/
theorem foldl_greedySemiStep_subset [DecidableEq A] [DecidableEq B] (d : ℕ) (π : List (A × B))
    (S : Finset (A × B)) : S ⊆ π.foldl (greedySemiStep d) S := by
  induction π generalizing S with
  | nil => exact Finset.Subset.rfl
  | cons e rest ih => exact (greedySemiStep_subset d S e).trans (ih _)

private theorem foldl_greedySemiStep_isSemiMatching [DecidableEq A] [DecidableEq B]
    {G : BipartiteGraph A B} (d : ℕ) (π : List (A × B)) (hπ : ∀ e ∈ π, e ∈ G.edges)
    (S : Finset (A × B)) (hS : G.IsSemiMatching d S) :
    G.IsSemiMatching d (π.foldl (greedySemiStep d) S) := by
  induction π generalizing S with
  | nil => exact hS
  | cons e rest ih =>
    apply ih (fun x hx => hπ x (List.mem_cons_of_mem e hx))
    unfold greedySemiStep
    split_ifs with h
    · have heNotMem : e ∉ S := fun heMem => by
        have hpos : 0 < BipartiteGraph.degA S e.1 :=
          BipartiteGraph.degA_pos_iff.mpr (BipartiteGraph.mem_leftVerts_iff.mpr ⟨e.2, heMem⟩)
        omega
      refine ⟨Finset.insert_subset (hπ e List.mem_cons_self) hS.1, ?_, ?_⟩
      · intro a
        rw [BipartiteGraph.degA_insert heNotMem]
        split_ifs with ha
        · subst ha; omega
        · simpa using hS.2.1 a
      · intro b
        rw [BipartiteGraph.degB_insert heNotMem]
        split_ifs with hb
        · subst hb; omega
        · simpa using hS.2.2 b
    · exact hS

/-- `greedySemiMatching d π` returns a valid degree-`d`-constrained semi-matching of `G`. -/
theorem isSemiMatching_greedySemiMatching [DecidableEq A] [DecidableEq B]
    {G : BipartiteGraph A B} (d : ℕ) {π : List (A × B)} (hπ : ∀ e ∈ π, e ∈ G.edges) :
    G.IsSemiMatching d (greedySemiMatching d π) :=
  foldl_greedySemiStep_isSemiMatching d π hπ ∅
    ⟨Finset.empty_subset _, fun _ => by simp [BipartiteGraph.degA],
      fun _ => by simp [BipartiteGraph.degB]⟩

/-- Every edge in `greedySemiMatching d π` comes from `π`. -/
theorem greedySemiMatching_subset_toFinset [DecidableEq A] [DecidableEq B] (d : ℕ)
    (π : List (A × B)) : greedySemiMatching d π ⊆ π.toFinset := by
  have haux : ∀ (l : List (A × B)) (S : Finset (A × B)),
      l.foldl (greedySemiStep d) S ⊆ S ∪ l.toFinset := by
    intro l
    induction l with
    | nil => intro S; simp
    | cons e rest ih =>
      intro S
      simp only [List.foldl_cons, List.toFinset_cons]
      refine (ih (greedySemiStep d S e)).trans ?_
      intro x hx
      rcases Finset.mem_union.mp hx with hx' | hx'
      · unfold greedySemiStep at hx'
        split_ifs at hx'
        · rcases Finset.mem_insert.mp hx' with rfl | hxS
          · exact Finset.mem_union_right _ (Finset.mem_insert_self _ _)
          · exact Finset.mem_union_left _ hxS
        · exact Finset.mem_union_left _ hx'
      · exact Finset.mem_union_right _ (Finset.mem_insert_of_mem hx')
  simpa [greedySemiMatching] using haux π ∅

/-- Maximality property of `greedySemiMatching`: for every edge `(a, b) ∈ π`, either `a` is
matched (`degA S a = 1`) or `b` is saturated (`degB S b = d`). -/
theorem greedySemiMatching_maximal [DecidableEq A] [DecidableEq B] {G : BipartiteGraph A B}
    {d : ℕ} {π : List (A × B)} (hπ : ∀ e ∈ π, e ∈ G.edges) :
    ∀ e ∈ π, BipartiteGraph.degA (greedySemiMatching d π) e.1 = 1 ∨
      BipartiteGraph.degB (greedySemiMatching d π) e.2 = d := by
  have hsemi := isSemiMatching_greedySemiMatching d hπ
  have haux : ∀ (l : List (A × B)) (S : Finset (A × B)),
      ∀ e ∈ l, 1 ≤ BipartiteGraph.degA (l.foldl (greedySemiStep d) S) e.1 ∨
        d ≤ BipartiteGraph.degB (l.foldl (greedySemiStep d) S) e.2 := by
    intro l
    induction l with
    | nil => intro _ e he; cases he
    | cons x rest ih =>
      intro S e he
      rcases List.mem_cons.mp he with rfl | hrest
      · have hsub := foldl_greedySemiStep_subset d rest (greedySemiStep d S e)
        have hnow : 1 ≤ BipartiteGraph.degA (greedySemiStep d S e) e.1 ∨
            d ≤ BipartiteGraph.degB (greedySemiStep d S e) e.2 := by
          unfold greedySemiStep
          split_ifs with h
          · left
            exact BipartiteGraph.degA_pos_iff.mpr
              (BipartiteGraph.mem_leftVerts_iff.mpr ⟨e.2, Finset.mem_insert_self _ _⟩)
          · by_cases ha : BipartiteGraph.degA S e.1 = 0
            · right
              push Not at h
              exact h ha
            · left; omega
        rcases hnow with h1 | h2
        · exact Or.inl (h1.trans (BipartiteGraph.degA_mono hsub _))
        · exact Or.inr (h2.trans (BipartiteGraph.degB_mono hsub _))
      · exact ih (greedySemiStep d S x) e hrest
  intro e he
  rcases haux π ∅ e he with h1 | h2
  · exact Or.inl (le_antisymm (hsemi.2.1 e.1) h1)
  · exact Or.inr (le_antisymm (hsemi.2.2 e.2) h2)

/-- Substream `π_H` of an edge stream `π` restricted to edges in `U × W`. -/
@[expose]
def substream [DecidableEq A] [DecidableEq B] (π : List (A × B)) (U : Finset A) (W : Finset B) :
    List (A × B) :=
  π.filter fun e => decide (e.1 ∈ U ∧ e.2 ∈ W)

/-- Membership in `substream π U W`. -/
@[simp]
theorem mem_substream_iff [DecidableEq A] [DecidableEq B] {π : List (A × B)} {U : Finset A}
    {W : Finset B} {e : A × B} :
    e ∈ substream π U W ↔ e ∈ π ∧ e.1 ∈ U ∧ e.2 ∈ W := by
  simp [substream]

/-- `substream` of the empty stream is empty. -/
theorem substream_nil [DecidableEq A] [DecidableEq B] (U : Finset A) (W : Finset B) :
    substream ([] : List (A × B)) U W = [] :=
  rfl

/-- Recursive step of `substream` on a cons stream. -/
theorem substream_cons [DecidableEq A] [DecidableEq B] (e : A × B) (π : List (A × B))
    (U : Finset A) (W : Finset B) :
    substream (e :: π) U W =
      if e.1 ∈ U ∧ e.2 ∈ W then e :: substream π U W else substream π U W := by
  simp only [substream, List.filter_cons]
  by_cases h : e.1 ∈ U ∧ e.2 ∈ W <;> simp [h]

/-- `substream` distributes over list append. -/
theorem substream_append [DecidableEq A] [DecidableEq B] (π₁ π₂ : List (A × B))
    (U : Finset A) (W : Finset B) :
    substream (π₁ ++ π₂) U W = substream π₁ U W ++ substream π₂ U W :=
  List.filter_append π₁ π₂

/-- Filter representation of `substream`. -/
theorem substream_eq_filter [DecidableEq A] [DecidableEq B] (π : List (A × B))
    (U : Finset A) (W : Finset B) :
    substream π U W = π.filter (fun e => decide (e.1 ∈ U ∧ e.2 ∈ W)) :=
  rfl

/-- If `π` is an edge stream of `G`, then `substream π U W` is an edge stream of
`G.induce U W`. -/
theorem isEdgeStream_substream [DecidableEq A] [DecidableEq B] {G : BipartiteGraph A B}
    {π : List (A × B)} (hπ : IsEdgeStream G π) (U : Finset A) (W : Finset B) :
    IsEdgeStream (G.induce U W) (substream π U W) :=
  ⟨hπ.1.filter _, fun e => by simp [hπ.2]⟩

end GreedyAlgorithms

/-! ### 3. Algorithm 3 (`alg:MainAlgo`): Finding 3-Augmenting Paths -/

section MainAlgorithm

variable {A B : Type*}

/-- A 3-augmenting path `(a, b'), (a, b), (a', b)` with middle edge `(a, b) ∈ M'`, left wing
`(a, b') ∈ S_L`, and right wing `(a', b) ∈ S_R`. -/
@[ext]
structure ThreeAugPath (A B : Type*) where
  /-- Matched left endpoint of the middle edge. -/
  a : A
  /-- Unmatched left endpoint of the right wing. -/
  a' : A
  /-- Matched right endpoint of the middle edge. -/
  b : B
  /-- Unmatched right endpoint of the left wing. -/
  b' : B
  deriving DecidableEq

/-- Two 3-augmenting paths are **vertex-disjoint** if their left vertex sets `{a, a'}` are
disjoint and their right vertex sets `{b, b'}` are disjoint. -/
def ThreeAugPath.VertexDisjoint (p q : ThreeAugPath A B) : Prop :=
  p.a ≠ q.a ∧ p.a ≠ q.a' ∧ p.a' ≠ q.a ∧ p.a' ≠ q.a' ∧
    p.b ≠ q.b ∧ p.b ≠ q.b' ∧ p.b' ≠ q.b ∧ p.b' ≠ q.b'

/-- Logical characterization of `ThreeAugPath.VertexDisjoint`. -/
theorem ThreeAugPath.vertexDisjoint_iff {p q : ThreeAugPath A B} :
    p.VertexDisjoint q ↔
      p.a ≠ q.a ∧ p.a ≠ q.a' ∧ p.a' ≠ q.a ∧ p.a' ≠ q.a' ∧
        p.b ≠ q.b ∧ p.b ≠ q.b' ∧ p.b' ≠ q.b ∧ p.b' ≠ q.b' :=
  Iff.rfl

/-- A set `Q` of 3-augmenting paths is pairwise vertex-disjoint. -/
def IsVertexDisjointPathSet (Q : Finset (ThreeAugPath A B)) : Prop :=
  ∀ p ∈ Q, ∀ q ∈ Q, p ≠ q → p.VertexDisjoint q

/-- Logical characterization of `IsVertexDisjointPathSet`. -/
theorem isVertexDisjointPathSet_iff {Q : Finset (ThreeAugPath A B)} :
    IsVertexDisjointPathSet Q ↔ ∀ p ∈ Q, ∀ q ∈ Q, p ≠ q → p.VertexDisjoint q :=
  Iff.rfl

/-- Subgraph `G_L' = G[A(M') ∪ (B \ B(M))]` in Algorithm 3 (L431). -/
@[expose]
def mainAlgoGL [Fintype B] [DecidableEq A] [DecidableEq B] (G : BipartiteGraph A B)
    (M' M : Finset (A × B)) : BipartiteGraph A B :=
  G.induce (BipartiteGraph.leftVerts M') (Finset.univ \ BipartiteGraph.rightVerts M)

/-- Subgraph `G_R' = G[(A \ A(M)) ∪ B(M')]` in Algorithm 3 (L431). -/
@[expose]
def mainAlgoGR [Fintype A] [DecidableEq A] [DecidableEq B] (G : BipartiteGraph A B)
    (M' M : Finset (A × B)) : BipartiteGraph A B :=
  G.induce (Finset.univ \ BipartiteGraph.leftVerts M) (BipartiteGraph.rightVerts M')

/-- Left semi-matching `S_L = Greedy_d(π_{G_L'})` computed by Algorithm 3 (L433). -/
@[expose]
def mainAlgoSL [Fintype B] [DecidableEq A] [DecidableEq B] (π : List (A × B))
    (M' M : Finset (A × B)) (d : ℕ) : Finset (A × B) :=
  greedySemiMatching d
    (substream π (BipartiteGraph.leftVerts M') (Finset.univ \ BipartiteGraph.rightVerts M))

/-- Right semi-matching `S_R = Greedy_d(π_{G_R'})` computed by Algorithm 3 (L434), with
`deg_{S_R}(b) ≤ 1` for `b ∈ B(M')` and `deg_{S_R}(a) ≤ d` for `a ∈ A \ A(M)`. -/
@[expose]
def mainAlgoSR [Fintype A] [DecidableEq A] [DecidableEq B] (π : List (A × B))
    (M' M : Finset (A × B)) (d : ℕ) : Finset (A × B) :=
  (greedySemiMatching d
    ((substream π (Finset.univ \ BipartiteGraph.leftVerts M)
      (BipartiteGraph.rightVerts M')).map Prod.swap)).map ⟨Prod.swap, Prod.swap_injective⟩

/-- Expansion of `mainAlgoSL` as `greedySemiMatching` on the left induced substream. -/
theorem mainAlgoSL_eq [Fintype B] [DecidableEq A] [DecidableEq B] (π : List (A × B))
    (M' M : Finset (A × B)) (d : ℕ) :
    mainAlgoSL π M' M d =
      greedySemiMatching d
        (substream π (BipartiteGraph.leftVerts M') (Finset.univ \ BipartiteGraph.rightVerts M)) :=
  rfl

/-- Expansion of `mainAlgoSR` as swapped `greedySemiMatching` on the right induced substream. -/
theorem mainAlgoSR_eq [Fintype A] [DecidableEq A] [DecidableEq B] (π : List (A × B))
    (M' M : Finset (A × B)) (d : ℕ) :
    mainAlgoSR π M' M d =
      (greedySemiMatching d
        ((substream π (Finset.univ \ BipartiteGraph.leftVerts M)
          (BipartiteGraph.rightVerts M')).map Prod.swap)).map ⟨Prod.swap, Prod.swap_injective⟩ :=
  rfl

/-- The set `𝒫` of candidate 3-augmenting paths formed from `S_L`, `M'`, and `S_R` in
Algorithm 3 (L435). -/
@[expose]
def mainAlgoCandidatePaths [DecidableEq A] [DecidableEq B] (SL SR M' : Finset (A × B)) :
    Finset (ThreeAugPath A B) :=
  ((SL ×ˢ M') ×ˢ SR).filter (fun t => t.1.1.1 = t.1.2.1 ∧ t.1.2.2 = t.2.2) |>.image
    fun t => ⟨t.1.2.1, t.2.1, t.1.2.2, t.1.1.2⟩

/-- Membership characterization of `mainAlgoCandidatePaths`. -/
theorem mem_mainAlgoCandidatePaths_iff [DecidableEq A] [DecidableEq B]
    {SL SR M' : Finset (A × B)} {p : ThreeAugPath A B} :
    p ∈ mainAlgoCandidatePaths SL SR M' ↔
      (p.a, p.b') ∈ SL ∧ (p.a, p.b) ∈ M' ∧ (p.a', p.b) ∈ SR := by
  simp only [mainAlgoCandidatePaths, Finset.mem_image, Finset.mem_filter, Finset.mem_product]
  constructor
  · rintro ⟨⟨⟨eL, eM⟩, eR⟩, ⟨⟨⟨hL, hM⟩, hR⟩, h1, h2⟩, hp⟩
    rcases p with ⟨a, a', b, b'⟩
    simp only [ThreeAugPath.mk.injEq] at hp
    rcases hp with ⟨rfl, rfl, rfl, rfl⟩
    refine ⟨?_, hM, ?_⟩
    · convert hL using 1; exact Prod.ext h1.symm rfl
    · convert hR using 1; exact Prod.ext rfl h2
  · rintro ⟨hL, hM, hR⟩
    exact ⟨(((p.a, p.b'), (p.a, p.b)), (p.a', p.b)), ⟨⟨⟨hL, hM⟩, hR⟩, rfl, rfl⟩, by cases p; rfl⟩

/-- Maximum cardinality `|𝒬|` of a vertex-disjoint subset `𝒬 ⊆ 𝒫` of 3-augmenting paths
returned by Algorithm 3 (L436). -/
noncomputable def mainAlgoMaxDisjointCount [DecidableEq A] [DecidableEq B]
    (SL SR M' : Finset (A × B)) : ℕ :=
  have := Classical.decPred (fun Q : Finset (ThreeAugPath A B) => IsVertexDisjointPathSet Q)
  ((mainAlgoCandidatePaths SL SR M').powerset.filter IsVertexDisjointPathSet).sup Finset.card

/-- There exists a vertex-disjoint subset `𝒬 ⊆ mainAlgoCandidatePaths SL SR M'` attaining
`mainAlgoMaxDisjointCount SL SR M'`. -/
theorem exists_mainAlgoMaxDisjointPaths [DecidableEq A] [DecidableEq B]
    (SL SR M' : Finset (A × B)) :
    ∃ Q ⊆ mainAlgoCandidatePaths SL SR M',
      IsVertexDisjointPathSet Q ∧ Q.card = mainAlgoMaxDisjointCount SL SR M' := by
  classical
  let s := (mainAlgoCandidatePaths SL SR M').powerset.filter IsVertexDisjointPathSet
  have hne : s.Nonempty := ⟨∅, Finset.mem_filter.mpr
    ⟨Finset.mem_powerset.mpr (Finset.empty_subset _),
      fun _ h => False.elim (Finset.notMem_empty _ h)⟩⟩
  obtain ⟨Q, hQs, hQmax⟩ := Finset.exists_mem_eq_sup s hne Finset.card
  simp only [s, Finset.mem_filter, Finset.mem_powerset] at hQs
  exact ⟨Q, hQs.1, hQs.2, by simpa [mainAlgoMaxDisjointCount, s] using hQmax.symm⟩

/-- Every vertex-disjoint subset `𝒬 ⊆ 𝒫` has cardinality at most `mainAlgoMaxDisjointCount`. -/
theorem card_le_mainAlgoMaxDisjointCount [DecidableEq A] [DecidableEq B]
    {SL SR M' : Finset (A × B)} {Q : Finset (ThreeAugPath A B)}
    (hsub : Q ⊆ mainAlgoCandidatePaths SL SR M') (hdisj : IsVertexDisjointPathSet Q) :
    Q.card ≤ mainAlgoMaxDisjointCount SL SR M' := by
  classical
  unfold mainAlgoMaxDisjointCount
  exact Finset.le_sup (f := Finset.card)
    (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hsub, hdisj⟩)

/-- Augmenting a matching `M` by a vertex-disjoint set `𝒬` of 3-augmenting paths replaces each
middle edge `(p.a, p.b)` with the two wing edges `(p.a, p.b')` and `(p.a', p.b)`. -/
@[expose]
def mainAlgoAugment [DecidableEq A] [DecidableEq B] (M : Finset (A × B))
    (Q : Finset (ThreeAugPath A B)) : Finset (A × B) :=
  (M \ Q.image (fun p => (p.a, p.b))) ∪
    Q.image (fun p => (p.a, p.b')) ∪
    Q.image (fun p => (p.a', p.b))

/-- Augmenting a matching `M` by vertex-disjoint 3-augmenting paths from Algorithm 3 yields a
valid matching in `G` of size `|M| + |𝒬|`. -/
theorem mainAlgoAugment_isMatching_and_card [Fintype A] [Fintype B] [DecidableEq A]
    [DecidableEq B] {G : BipartiteGraph A B} {M M' SL SR : Finset (A × B)}
    {Q : Finset (ThreeAugPath A B)}
    (hM : G.IsMatching M) (hM' : M' ⊆ M)
    (hSL : SL ⊆ (mainAlgoGL G M' M).edges) (hSR : SR ⊆ (mainAlgoGR G M' M).edges)
    (hQ : Q ⊆ mainAlgoCandidatePaths SL SR M') (hdisj : IsVertexDisjointPathSet Q) :
    G.IsMatching (mainAlgoAugment M Q) ∧ (mainAlgoAugment M Q).card = M.card + Q.card := by
  have hp_mem : ∀ p ∈ Q, (p.a, p.b') ∈ G.edges ∧ p.b' ∉ BipartiteGraph.rightVerts M ∧
      (p.a, p.b) ∈ M ∧ (p.a', p.b) ∈ G.edges ∧ p.a' ∉ BipartiteGraph.leftVerts M := by
    intro p hp
    have ⟨hL, hMp, hR⟩ := mem_mainAlgoCandidatePaths_iff.mp (hQ hp)
    have hL' := BipartiteGraph.mem_induce_edges.mp (hSL hL)
    have hR' := BipartiteGraph.mem_induce_edges.mp (hSR hR)
    exact ⟨hL'.1, (Finset.mem_sdiff.mp hL'.2.2).2, hM' hMp, hR'.1,
      (Finset.mem_sdiff.mp hR'.2.1).2⟩
  let mid := Q.image (fun p => (p.a, p.b))
  let leftW := Q.image (fun p => (p.a, p.b'))
  let rightW := Q.image (fun p => (p.a', p.b))
  have hmid_sub : mid ⊆ M := by
    intro e he
    rcases Finset.mem_image.mp he with ⟨p, hp, rfl⟩
    exact (hp_mem p hp).2.2.1
  have hmid_card : mid.card = Q.card := Finset.card_image_of_injOn fun p hp q hq hEq => by
    by_contra hne
    exact (hdisj p hp q hq hne).1 (congrArg Prod.fst hEq)
  have hleftW_card : leftW.card = Q.card := Finset.card_image_of_injOn fun p hp q hq hEq => by
    by_contra hne
    exact (hdisj p hp q hq hne).1 (congrArg Prod.fst hEq)
  have hrightW_card : rightW.card = Q.card := Finset.card_image_of_injOn fun p hp q hq hEq => by
    by_contra hne
    exact (hdisj p hp q hq hne).2.2.2.2.1 (congrArg Prod.snd hEq)
  have hdisj1 : Disjoint (M \ mid) leftW := by
    rw [Finset.disjoint_left]
    intro e he hL
    rcases Finset.mem_image.mp hL with ⟨p, hp, rfl⟩
    exact (hp_mem p hp).2.1
      (BipartiteGraph.mem_rightVerts_iff.mpr ⟨p.a, (Finset.mem_sdiff.mp he).1⟩)
  have hdisj2 : Disjoint ((M \ mid) ∪ leftW) rightW := by
    rw [Finset.disjoint_left]
    intro e he hR
    rcases Finset.mem_image.mp hR with ⟨p, hp, rfl⟩
    rcases Finset.mem_union.mp he with hM'e | hLe
    · exact (hp_mem p hp).2.2.2.2
        (BipartiteGraph.mem_leftVerts_iff.mpr ⟨p.b, (Finset.mem_sdiff.mp hM'e).1⟩)
    · rcases Finset.mem_image.mp hLe with ⟨q, hq, hEq⟩
      have haEq : q.a = p.a' := congrArg Prod.fst hEq
      exact (hp_mem p hp).2.2.2.2
        (BipartiteGraph.mem_leftVerts_iff.mpr ⟨q.b, haEq ▸ (hp_mem q hq).2.2.1⟩)
  have hcard : (mainAlgoAugment M Q).card = M.card + Q.card := by
    change ((M \ mid) ∪ leftW ∪ rightW).card = M.card + Q.card
    rw [Finset.card_union_of_disjoint hdisj2, Finset.card_union_of_disjoint hdisj1,
      Finset.card_sdiff_of_subset hmid_sub, hmid_card, hleftW_card, hrightW_card]
    have hle : Q.card ≤ M.card := hmid_card ▸ Finset.card_le_card hmid_sub
    omega
  refine ⟨⟨?_, ?_, ?_⟩, hcard⟩
  · intro e he
    rcases Finset.mem_union.mp he with he' | hR
    · rcases Finset.mem_union.mp he' with hMe | hL
      · exact hM.1 (Finset.mem_sdiff.mp hMe).1
      · rcases Finset.mem_image.mp hL with ⟨p, hp, rfl⟩
        exact (hp_mem p hp).1
    · rcases Finset.mem_image.mp hR with ⟨p, hp, rfl⟩
      exact (hp_mem p hp).2.2.2.1
  · intro e₁ h₁ e₂ h₂ ha
    rcases Finset.mem_union.mp h₁ with h₁' | hR₁ <;>
      rcases Finset.mem_union.mp h₂ with h₂' | hR₂
    · rcases Finset.mem_union.mp h₁' with hM₁ | hL₁ <;>
        rcases Finset.mem_union.mp h₂' with hM₂ | hL₂
      · exact hM.2.1 e₁ (Finset.mem_sdiff.mp hM₁).1 e₂ (Finset.mem_sdiff.mp hM₂).1 ha
      · rcases Finset.mem_image.mp hL₂ with ⟨p, hp, rfl⟩
        have hEq := hM.2.1 e₁ (Finset.mem_sdiff.mp hM₁).1 (p.a, p.b) (hp_mem p hp).2.2.1 ha
        exfalso
        exact (Finset.mem_sdiff.mp hM₁).2 (hEq ▸ Finset.mem_image.mpr ⟨p, hp, rfl⟩)
      · rcases Finset.mem_image.mp hL₁ with ⟨p, hp, rfl⟩
        have hEq := hM.2.1 (p.a, p.b) (hp_mem p hp).2.2.1 e₂ (Finset.mem_sdiff.mp hM₂).1 ha
        exfalso
        exact (Finset.mem_sdiff.mp hM₂).2 (hEq ▸ Finset.mem_image.mpr ⟨p, hp, rfl⟩)
      · rcases Finset.mem_image.mp hL₁ with ⟨p, hp, rfl⟩
        rcases Finset.mem_image.mp hL₂ with ⟨q, hq, rfl⟩
        have hpq : p = q := by_contra fun hne => (hdisj p hp q hq hne).1 ha
        subst hpq; rfl
    · rcases Finset.mem_image.mp hR₂ with ⟨p, hp, rfl⟩
      rcases Finset.mem_union.mp h₁' with hM₁ | hL₁
      · exfalso
        dsimp only at ha
        exact (hp_mem p hp).2.2.2.2
          (BipartiteGraph.mem_leftVerts_iff.mpr ⟨e₁.2, ha ▸ (Finset.mem_sdiff.mp hM₁).1⟩)
      · rcases Finset.mem_image.mp hL₁ with ⟨q, hq, rfl⟩
        exfalso
        dsimp only at ha
        exact (hp_mem p hp).2.2.2.2
          (BipartiteGraph.mem_leftVerts_iff.mpr ⟨q.b, ha ▸ (hp_mem q hq).2.2.1⟩)
    · rcases Finset.mem_image.mp hR₁ with ⟨p, hp, rfl⟩
      rcases Finset.mem_union.mp h₂' with hM₂ | hL₂
      · exfalso
        dsimp only at ha
        exact (hp_mem p hp).2.2.2.2
          (BipartiteGraph.mem_leftVerts_iff.mpr ⟨e₂.2, ha.symm ▸ (Finset.mem_sdiff.mp hM₂).1⟩)
      · rcases Finset.mem_image.mp hL₂ with ⟨q, hq, rfl⟩
        exfalso
        dsimp only at ha
        exact (hp_mem p hp).2.2.2.2
          (BipartiteGraph.mem_leftVerts_iff.mpr ⟨q.b, ha.symm ▸ (hp_mem q hq).2.2.1⟩)
    · rcases Finset.mem_image.mp hR₁ with ⟨p, hp, rfl⟩
      rcases Finset.mem_image.mp hR₂ with ⟨q, hq, rfl⟩
      have hpq : p = q := by_contra fun hne => (hdisj p hp q hq hne).2.2.2.1 ha
      subst hpq; rfl
  · intro e₁ h₁ e₂ h₂ hb
    rcases Finset.mem_union.mp h₁ with h₁' | hR₁ <;>
      rcases Finset.mem_union.mp h₂ with h₂' | hR₂
    · rcases Finset.mem_union.mp h₁' with hM₁ | hL₁ <;>
        rcases Finset.mem_union.mp h₂' with hM₂ | hL₂
      · exact hM.2.2 e₁ (Finset.mem_sdiff.mp hM₁).1 e₂ (Finset.mem_sdiff.mp hM₂).1 hb
      · rcases Finset.mem_image.mp hL₂ with ⟨p, hp, rfl⟩
        exfalso
        dsimp only at hb
        exact (hp_mem p hp).2.1
          (BipartiteGraph.mem_rightVerts_iff.mpr ⟨e₁.1, hb ▸ (Finset.mem_sdiff.mp hM₁).1⟩)
      · rcases Finset.mem_image.mp hL₁ with ⟨p, hp, rfl⟩
        exfalso
        dsimp only at hb
        exact (hp_mem p hp).2.1
          (BipartiteGraph.mem_rightVerts_iff.mpr ⟨e₂.1, hb.symm ▸ (Finset.mem_sdiff.mp hM₂).1⟩)
      · rcases Finset.mem_image.mp hL₁ with ⟨p, hp, rfl⟩
        rcases Finset.mem_image.mp hL₂ with ⟨q, hq, rfl⟩
        have hpq : p = q := by_contra fun hne => (hdisj p hp q hq hne).2.2.2.2.2.2.2 hb
        subst hpq; rfl
    · rcases Finset.mem_image.mp hR₂ with ⟨p, hp, rfl⟩
      rcases Finset.mem_union.mp h₁' with hM₁ | hL₁
      · have hEq := hM.2.2 e₁ (Finset.mem_sdiff.mp hM₁).1 (p.a, p.b) (hp_mem p hp).2.2.1 hb
        exfalso
        exact (Finset.mem_sdiff.mp hM₁).2 (hEq ▸ Finset.mem_image.mpr ⟨p, hp, rfl⟩)
      · rcases Finset.mem_image.mp hL₁ with ⟨q, hq, rfl⟩
        exfalso
        dsimp only at hb
        exact (hp_mem q hq).2.1
          (BipartiteGraph.mem_rightVerts_iff.mpr ⟨p.a, hb.symm ▸ (hp_mem p hp).2.2.1⟩)
    · rcases Finset.mem_image.mp hR₁ with ⟨p, hp, rfl⟩
      rcases Finset.mem_union.mp h₂' with hM₂ | hL₂
      · have hEq := hM.2.2 (p.a, p.b) (hp_mem p hp).2.2.1 e₂ (Finset.mem_sdiff.mp hM₂).1 hb
        exfalso
        exact (Finset.mem_sdiff.mp hM₂).2 (hEq ▸ Finset.mem_image.mpr ⟨p, hp, rfl⟩)
      · rcases Finset.mem_image.mp hL₂ with ⟨q, hq, rfl⟩
        exfalso
        dsimp only at hb
        exact (hp_mem q hq).2.1
          (BipartiteGraph.mem_rightVerts_iff.mpr ⟨p.a, hb ▸ (hp_mem p hp).2.2.1⟩)
    · rcases Finset.mem_image.mp hR₁ with ⟨p, hp, rfl⟩
      rcases Finset.mem_image.mp hR₂ with ⟨q, hq, rfl⟩
      have hpq : p = q := by_contra fun hne => (hdisj p hp q hq hne).2.2.2.2.1 hb
      subst hpq; rfl

end MainAlgorithm

/-! ### 4. Bernoulli Subsampling Product Measure -/

section Subsampling

/-- Bernoulli(`p`) `PMF Bool` for `p ∈ [0, 1]`. -/
@[expose]
noncomputable def bernoulliPMF (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) : PMF Bool :=
  PMF.ofFintype (fun b => if b then ENNReal.ofReal p else ENNReal.ofReal (1 - p)) (by
    rw [Fintype.sum_bool]
    simp only [↓reduceIte, Bool.false_eq_true]
    rw [← ENNReal.ofReal_add hp0 (sub_nonneg.mpr hp1), add_sub_cancel, ENNReal.ofReal_one])

/-- The `true` probability of `bernoulliPMF p` equals `p`. -/
@[simp]
theorem bernoulliPMF_apply_true_toReal {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    (bernoulliPMF p hp0 hp1 true).toReal = p := by
  simp [bernoulliPMF, ENNReal.toReal_ofReal hp0]

/-- The `false` probability of `bernoulliPMF p` equals `1 - p`. -/
@[simp]
theorem bernoulliPMF_apply_false_toReal {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    (bernoulliPMF p hp0 hp1 false).toReal = 1 - p := by
  simp [bernoulliPMF, ENNReal.toReal_ofReal (sub_nonneg.mpr hp1)]

/-- Independent Bernoulli(`p`) subsampling over a finite index type `ι`, built with
`Cslib.Probability.PMF.pi`. -/
@[expose]
noncomputable def subsamplePMF (ι : Type*) [Fintype ι] (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    PMF (ι → Bool) :=
  Cslib.Probability.PMF.pi (fun _ : ι => bernoulliPMF p hp0 hp1)

/-- Product-measure formula for `subsamplePMF`. -/
theorem subsamplePMF_eq_pi (ι : Type*) [Fintype ι] (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    subsamplePMF ι p hp0 hp1 = Cslib.Probability.PMF.pi (fun _ : ι => bernoulliPMF p hp0 hp1) :=
  rfl

/-- Subsetting a finite set `S` by a Boolean mask `mask : α → Bool`. -/
@[expose]
def filterByMask {α : Type*} (S : Finset α) (mask : α → Bool) : Finset α :=
  S.filter (fun x => mask x = true)

/-- Membership in `filterByMask S mask`. -/
@[simp]
theorem mem_filterByMask_iff {α : Type*} {S : Finset α} {mask : α → Bool}
    {x : α} : x ∈ filterByMask S mask ↔ x ∈ S ∧ mask x = true := by
  simp [filterByMask]

end Subsampling

/-! ### 5. One-Way Communication and Two-Pass Greedy-First Streaming Models -/

section Models

/-- A deterministic one-way two-party communication protocol where Alice sends a `b`-bit
message (`Cslib.BitString b`) to Bob, who outputs a value in `Z`. -/
@[ext]
structure OneWayProtocol (X Y Z : Type*) (b : ℕ) where
  /-- Alice's `b`-bit message function. -/
  alice : X → Cslib.BitString b
  /-- Bob's output function given Alice's message and Bob's input. -/
  bob : Cslib.BitString b → Y → Z

/-- Output of a deterministic one-way communication protocol on input `(x, y)`. -/
@[expose]
def OneWayProtocol.run {X Y Z : Type*} {b : ℕ} (P : OneWayProtocol X Y Z b) (x : X) (y : Y) :
    Z :=
  P.bob (P.alice x) y

/-- Evaluation formula for `OneWayProtocol.run`. -/
theorem OneWayProtocol.run_eq {X Y Z : Type*} {b : ℕ} (P : OneWayProtocol X Y Z b) (x : X)
    (y : Y) : P.run x y = P.bob (P.alice x) y :=
  rfl

/-- A deterministic two-pass streaming algorithm for bipartite matching on `(A, B)` that
solely runs `Greedy` in the first pass and then executes a `Cslib.Streaming.Algorithm`
parameterized by the first-pass matching `M` in the second pass. -/
structure TwoPassGreedyStreaming (σ A B : Type*) [DecidableEq A] [DecidableEq B] where
  /-- Second-pass one-pass streaming algorithm initialized with the first-pass `Greedy`
  matching `M`. -/
  pass2 : Finset (A × B) → Cslib.Streaming.Algorithm σ (A × B) (Finset (A × B))

/-- Output matching of a deterministic two-pass greedy-first streaming algorithm on stream
`π`. -/
@[expose]
def TwoPassGreedyStreaming.run {σ A B : Type*} [DecidableEq A] [DecidableEq B]
    (alg : TwoPassGreedyStreaming σ A B) (π : List (A × B)) : Finset (A × B) :=
  (alg.pass2 (greedyMatching π)).run π

/-- Evaluation formula for `TwoPassGreedyStreaming.run`. -/
theorem TwoPassGreedyStreaming.run_eq {σ A B : Type*} [DecidableEq A] [DecidableEq B]
    (alg : TwoPassGreedyStreaming σ A B) (π : List (A × B)) :
    alg.run π = (alg.pass2 (greedyMatching π)).run π :=
  rfl

/-- Space bound `b` bits for a deterministic two-pass greedy-first streaming algorithm on
streams of length at most `m` (measured via `Cslib.Streaming.Algorithm.SpaceLE` on the
second pass). -/
def TwoPassGreedyStreaming.SpaceLE {σ A B : Type*} [DecidableEq A] [DecidableEq B]
    (alg : TwoPassGreedyStreaming σ A B) (m b : ℕ) : Prop :=
  ∀ M : Finset (A × B), (alg.pass2 M).SpaceLE m b

/-- Logical characterization of `TwoPassGreedyStreaming.SpaceLE`. -/
theorem TwoPassGreedyStreaming.spaceLE_iff {σ A B : Type*} [DecidableEq A] [DecidableEq B]
    {alg : TwoPassGreedyStreaming σ A B} {m b : ℕ} :
    alg.SpaceLE m b ↔ ∀ M : Finset (A × B), (alg.pass2 M).SpaceLE m b :=
  Iff.rfl

/-- A randomized two-pass greedy-first streaming algorithm represented as a `PMF` over
deterministic algorithms (public-coin / distributional model). -/
abbrev RandomizedTwoPassGreedy (σ A B : Type*) [DecidableEq A] [DecidableEq B] : Type _ :=
  PMF (TwoPassGreedyStreaming σ A B)

/-- Space bound `b` bits for a randomized two-pass greedy-first streaming algorithm on
streams of length at most `m`. -/
def RandomizedTwoPassGreedy.SpaceLE {σ A B : Type*} [DecidableEq A] [DecidableEq B]
    (μ : RandomizedTwoPassGreedy σ A B) (m b : ℕ) : Prop :=
  ∀ alg ∈ μ.support, alg.SpaceLE m b

/-- Logical characterization of `RandomizedTwoPassGreedy.SpaceLE`. -/
theorem RandomizedTwoPassGreedy.spaceLE_iff {σ A B : Type*} [DecidableEq A] [DecidableEq B]
    {μ : RandomizedTwoPassGreedy σ A B} {m b : ℕ} :
    μ.SpaceLE m b ↔ ∀ alg ∈ μ.support, alg.SpaceLE m b :=
  Iff.rfl

end Models

end Papers.arxiv_2107_07841

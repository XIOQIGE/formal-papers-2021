module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yong Lu, Qi Wu, "The rank of a signed graph
   in terms of girth", arXiv:2109.02830 (v1), https://arxiv.org/abs/2109.02830. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.CycleSpace
public import PaperLib.Combinatorics.SimpleGraph.PendantPruning
public import Mathlib.Combinatorics.SimpleGraph.Bipartite
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import Mathlib.Combinatorics.SimpleGraph.Girth
public import Mathlib.Combinatorics.SimpleGraph.Hasse
public import Mathlib.Combinatorics.SimpleGraph.Star
public import Papers.arxiv_2109_02830.Defs

/-!
# Structural Graph Families for Extremal Rank-Girth Characterizations

This module formalizes the structural graph classes and explicit constructions from Section 1 and
Section 3 of Yong Lu and Qi Wu, *"The rank of a signed graph in terms of girth"*
(`arXiv:2109.02830v1`), under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2109_02830.HasNoIsolatedVertices`, `pendantCount`, `cyclomaticNum`:
  absence of isolated vertices, pendant vertex count $p(G)$, and cycle space dimension $c(G)$.
* `Papers.arxiv_2109_02830.IsPathGraph`, `IsCycleGraph`, `IsCompleteBipartiteGraph`,
  `IsSignedCompleteTripartite`: path, cycle, complete bipartite, and signed complete tripartite
  graph predicates.
* `Papers.arxiv_2109_02830.IsCanonicalUnicyclic`, `HasConsecutiveOddGaps`, `InCanonicalF1`,
  `InCanonicalF2WithOddGaps`, `InCanonicalF2`: canonical unicyclic graphs and classes $F_1, F_2$.
* `Papers.arxiv_2109_02830.cycleJoinedStarGraph`, `IsCycleJoinedToStar`, `thetaGraph`,
  `tricyclicT1`, `AllCyclesOfLengthUnbalanced`: cycle-star joins, bicyclic $\theta(p, l, q)$
  graphs, and the 10-vertex tricyclic graph $T_1$.

## Source correspondence

* Section 1 (`The_rank_of_a_signed_graph_in_terms_of_girth.tex`, lines 64–90) and Section 3
  (`F_1, F_2` at lines 325–326; `T_1` at lines 296, 375), `arXiv:2109.02830v1`.
-/

public section

namespace Papers.arxiv_2109_02830

open SimpleGraph

section GraphFamilies

variable {V : Type*}

/-- Every vertex of `G` has at least one neighbor (no isolated vertices). -/
def HasNoIsolatedVertices (G : SimpleGraph V) : Prop :=
  ∀ v : V, (G.neighborSet v).Nonempty

theorem hasNoIsolatedVertices_def (G : SimpleGraph V) :
    HasNoIsolatedVertices G ↔ ∀ v : V, (G.neighborSet v).Nonempty := by rfl

/-- Number of pendant (degree-one) vertices $p(G)$ of a finite simple graph `G`. -/
noncomputable def pendantCount [Fintype V] (G : SimpleGraph V) : ℕ :=
  (@Finset.filter V (fun v ↦ @SimpleGraph.IsPendant V _ G (Classical.decRel G.Adj) v)
    (Classical.decPred _) Finset.univ).card

theorem pendantCount_eq_filter_isPendant [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    pendantCount G = (Finset.univ.filter fun v : V ↦ G.IsPendant v).card := by
  unfold pendantCount
  congr!

/-- Dimension of the cycle space $c(G) = |E(G)| - |V(G)| + \omega(G)$ of a finite simple graph,
wrapping `SimpleGraph.cyclomaticNumber` without decidability binders. -/
noncomputable def cyclomaticNum [Fintype V] (G : SimpleGraph V) : ℕ :=
  @SimpleGraph.cyclomaticNumber V G _ (@Fintype.ofFinite _ G.edgeSet.toFinite)

theorem cyclomaticNum_eq_cyclomaticNumber [Fintype V] (G : SimpleGraph V) [Fintype G.edgeSet] :
    cyclomaticNum G = G.cyclomaticNumber := by
  unfold cyclomaticNum
  congr!

/-- `G` is a path graph $P_n$ ($n \ge 1$). -/
def IsPathGraph [Fintype V] (G : SimpleGraph V) : Prop :=
  1 ≤ Fintype.card V ∧ Nonempty (G ≃g SimpleGraph.pathGraph (Fintype.card V))

theorem isPathGraph_def [Fintype V] (G : SimpleGraph V) :
    IsPathGraph G ↔
      1 ≤ Fintype.card V ∧ Nonempty (G ≃g SimpleGraph.pathGraph (Fintype.card V)) := by rfl

/-- `G` is a cycle graph $C_n$ ($n \ge 3$). -/
def IsCycleGraph [Fintype V] (G : SimpleGraph V) : Prop :=
  3 ≤ Fintype.card V ∧ Nonempty (G ≃g SimpleGraph.cycleGraph (Fintype.card V))

theorem isCycleGraph_def [Fintype V] (G : SimpleGraph V) :
    IsCycleGraph G ↔
      3 ≤ Fintype.card V ∧ Nonempty (G ≃g SimpleGraph.cycleGraph (Fintype.card V)) := by rfl

/-- `G` is a complete bipartite graph $K_{a,b}$ with nonempty parts ($a, b \ge 1$). -/
def IsCompleteBipartiteGraph (G : SimpleGraph V) : Prop :=
  ∃ V₁ V₂ : Set V, V₁.Nonempty ∧ V₂.Nonempty ∧ V₁ ∪ V₂ = Set.univ ∧
    G.IsBipartiteWith V₁ V₂ ∧ G.IsCompleteBetween V₁ V₂

theorem isCompleteBipartiteGraph_def (G : SimpleGraph V) :
    IsCompleteBipartiteGraph G ↔
      ∃ V₁ V₂ : Set V, V₁.Nonempty ∧ V₂.Nonempty ∧ V₁ ∪ V₂ = Set.univ ∧
        G.IsBipartiteWith V₁ V₂ ∧ G.IsCompleteBetween V₁ V₂ := by rfl

/-- `(G, σ)` is a complete tripartite signed graph with partition $(V_1, V_2, V_3)$ in which each
part $V_i$ contains a vertex $u_i$ whose signed neighborhoods match (up to global sign flip) those
of every other vertex in $V_i$. -/
def IsSignedCompleteTripartite (G : SimpleGraph V) (σ : Sym2 V → ℤˣ) : Prop :=
  ∃ V₁ V₂ V₃ : Set V,
    V₁.Nonempty ∧ V₂.Nonempty ∧ V₃.Nonempty ∧
    Disjoint V₁ V₂ ∧ Disjoint V₁ V₃ ∧ Disjoint V₂ V₃ ∧
    V₁ ∪ V₂ ∪ V₃ = Set.univ ∧
    (∀ x y : V, G.Adj x y ↔
      (x ∈ V₁ ∧ y ∈ V₂ ∪ V₃) ∨ (x ∈ V₂ ∧ y ∈ V₁ ∪ V₃) ∨ (x ∈ V₃ ∧ y ∈ V₁ ∪ V₂)) ∧
    (∀ P : Set V, (P = V₁ ∨ P = V₂ ∨ P = V₃) →
      ∃ u ∈ P, ∀ v ∈ P, v ≠ u →
        (posNeighborSet G σ v = posNeighborSet G σ u ∧
          negNeighborSet G σ v = negNeighborSet G σ u) ∨
        (posNeighborSet G σ v = negNeighborSet G σ u ∧
          negNeighborSet G σ v = posNeighborSet G σ u))

theorem isSignedCompleteTripartite_def (G : SimpleGraph V) (σ : Sym2 V → ℤˣ) :
    IsSignedCompleteTripartite G σ ↔
      ∃ V₁ V₂ V₃ : Set V,
        V₁.Nonempty ∧ V₂.Nonempty ∧ V₃.Nonempty ∧
        Disjoint V₁ V₂ ∧ Disjoint V₁ V₃ ∧ Disjoint V₂ V₃ ∧
        V₁ ∪ V₂ ∪ V₃ = Set.univ ∧
        (∀ x y : V, G.Adj x y ↔
          (x ∈ V₁ ∧ y ∈ V₂ ∪ V₃) ∨ (x ∈ V₂ ∧ y ∈ V₁ ∪ V₃) ∨ (x ∈ V₃ ∧ y ∈ V₁ ∪ V₂)) ∧
        (∀ P : Set V, (P = V₁ ∨ P = V₂ ∨ P = V₃) →
          ∃ u ∈ P, ∀ v ∈ P, v ≠ u →
            (posNeighborSet G σ v = posNeighborSet G σ u ∧
              negNeighborSet G σ v = negNeighborSet G σ u) ∨
            (posNeighborSet G σ v = negNeighborSet G σ u ∧
              negNeighborSet G σ v = posNeighborSet G σ u)) := by rfl

/-- `G` is a *canonical unicyclic graph*: a cycle $C_g$ ($g \ge 3$) with pendant stars attached at
none, some, or all of its vertices. -/
def IsCanonicalUnicyclic (G : SimpleGraph V) : Prop :=
  ∃ (g : ℕ) (_ : 3 ≤ g) (count : Fin g → ℕ),
    Nonempty (G ≃g (SimpleGraph.cycleGraph g).attachPendants count)

theorem isCanonicalUnicyclic_def (G : SimpleGraph V) :
    IsCanonicalUnicyclic G ↔
      ∃ (g : ℕ) (_ : 3 ≤ g) (count : Fin g → ℕ),
        Nonempty (G ≃g (SimpleGraph.cycleGraph g).attachPendants count) := by rfl

/-- Between any two consecutive star centers (`0 < count u`) around `cycleGraph g`, the number of
intermediate cycle vertices is odd. -/
def HasConsecutiveOddGaps {g : ℕ} (count : Fin g → ℕ) : Prop :=
  ∀ (u : Fin g) (d : ℕ), 1 ≤ d → d < g → 0 < count u →
    0 < count ⟨(u.1 + d) % g, Nat.mod_lt _ (Nat.zero_lt_of_lt u.2)⟩ →
    (∀ t : ℕ, 1 ≤ t → t < d →
      count ⟨(u.1 + t) % g, Nat.mod_lt _ (Nat.zero_lt_of_lt u.2)⟩ = 0) →
    Odd (d - 1)

theorem hasConsecutiveOddGaps_def {g : ℕ} (count : Fin g → ℕ) :
    HasConsecutiveOddGaps count ↔
      ∀ (u : Fin g) (d : ℕ), 1 ≤ d → d < g → 0 < count u →
        0 < count ⟨(u.1 + d) % g, Nat.mod_lt _ (Nat.zero_lt_of_lt u.2)⟩ →
        (∀ t : ℕ, 1 ≤ t → t < d →
          count ⟨(u.1 + t) % g, Nat.mod_lt _ (Nat.zero_lt_of_lt u.2)⟩ = 0) →
        Odd (d - 1) := by rfl

/-- `G ∈ F₁`: obtained by identifying one vertex of $C_g$ ($g \ge 3$) with the center of a star
$S_q$ ($q \ge 2$). -/
def InCanonicalF1 (G : SimpleGraph V) : Prop :=
  ∃ (g : ℕ) (_ : 3 ≤ g) (count : Fin g → ℕ),
    (∃! u : Fin g, 0 < count u) ∧
    Nonempty (G ≃g (SimpleGraph.cycleGraph g).attachPendants count)

theorem inCanonicalF1_def (G : SimpleGraph V) :
    InCanonicalF1 G ↔
      ∃ (g : ℕ) (_ : 3 ≤ g) (count : Fin g → ℕ),
        (∃! u : Fin g, 0 < count u) ∧
        Nonempty (G ≃g (SimpleGraph.cycleGraph g).attachPendants count) := by rfl

/-- `G ∈ F₂` with odd gaps: obtained by identifying $i$ ($2 \le i \le g$) vertices of $C_g$ with
centers of stars $S_{q_j}$ ($q_j \ge 2$) such that consecutive star centers on $C_g$ have an odd
number of cycle vertices between them. -/
def InCanonicalF2WithOddGaps (G : SimpleGraph V) : Prop :=
  ∃ (g : ℕ) (_ : 3 ≤ g) (count : Fin g → ℕ),
    (∃ u v : Fin g, u ≠ v ∧ 0 < count u ∧ 0 < count v) ∧
    HasConsecutiveOddGaps count ∧
    Nonempty (G ≃g (SimpleGraph.cycleGraph g).attachPendants count)

theorem inCanonicalF2WithOddGaps_def (G : SimpleGraph V) :
    InCanonicalF2WithOddGaps G ↔
      ∃ (g : ℕ) (_ : 3 ≤ g) (count : Fin g → ℕ),
        (∃ u v : Fin g, u ≠ v ∧ 0 < count u ∧ 0 < count v) ∧
        HasConsecutiveOddGaps count ∧
        Nonempty (G ≃g (SimpleGraph.cycleGraph g).attachPendants count) := by rfl

/-- `G ∈ F₂`: obtained by identifying $i$ ($2 \le i \le g$) vertices of $C_g$ with centers of
stars $S_{q_j}$ ($q_j \ge 2$). -/
def InCanonicalF2 (G : SimpleGraph V) : Prop :=
  ∃ (g : ℕ) (_ : 3 ≤ g) (count : Fin g → ℕ),
    (∃ u v : Fin g, u ≠ v ∧ 0 < count u ∧ 0 < count v) ∧
    Nonempty (G ≃g (SimpleGraph.cycleGraph g).attachPendants count)

theorem inCanonicalF2_def (G : SimpleGraph V) :
    InCanonicalF2 G ↔
      ∃ (g : ℕ) (_ : 3 ≤ g) (count : Fin g → ℕ),
        (∃ u v : Fin g, u ≠ v ∧ 0 < count u ∧ 0 < count v) ∧
        Nonempty (G ≃g (SimpleGraph.cycleGraph g).attachPendants count) := by rfl

/-- Underlying graph obtained by joining vertex `0` of $C_g$ to the center of a star $S_{k+1}$
(`Unit ⊕ Fin k`, with center `Sum.inl ()`). -/
def cycleJoinedStarGraph (g k : ℕ) : SimpleGraph (Fin g ⊕ (Unit ⊕ Fin k)) where
  Adj a b :=
    match a, b with
    | Sum.inl u, Sum.inl v => (SimpleGraph.cycleGraph g).Adj u v
    | Sum.inr x, Sum.inr y => (SimpleGraph.starGraph (Sum.inl () : Unit ⊕ Fin k)).Adj x y
    | Sum.inl u, Sum.inr (Sum.inl ()) => u.1 = 0
    | Sum.inr (Sum.inl ()), Sum.inl u => u.1 = 0
    | _, _ => False
  symm := ⟨by
    intro a b h
    rcases a with u | (_ | i) <;> rcases b with v | (_ | j) <;>
      simp_all [SimpleGraph.adj_comm]⟩
  loopless := ⟨by
    intro a h
    rcases a with u | (_ | i) <;> simp at h⟩

@[simp]
theorem cycleJoinedStarGraph_adj_inl_inl (g k : ℕ) (u v : Fin g) :
    (cycleJoinedStarGraph g k).Adj (Sum.inl u) (Sum.inl v) ↔
      (SimpleGraph.cycleGraph g).Adj u v := by rfl

@[simp]
theorem cycleJoinedStarGraph_adj_inr_inr (g k : ℕ) (x y : Unit ⊕ Fin k) :
    (cycleJoinedStarGraph g k).Adj (Sum.inr x) (Sum.inr y) ↔
      (SimpleGraph.starGraph (Sum.inl () : Unit ⊕ Fin k)).Adj x y := by rfl

@[simp]
theorem cycleJoinedStarGraph_adj_inl_center (g k : ℕ) (u : Fin g) :
    (cycleJoinedStarGraph g k).Adj (Sum.inl u) (Sum.inr (Sum.inl ())) ↔ u.1 = 0 := by rfl

@[simp]
theorem cycleJoinedStarGraph_adj_center_inl (g k : ℕ) (u : Fin g) :
    (cycleJoinedStarGraph g k).Adj (Sum.inr (Sum.inl ())) (Sum.inl u) ↔ u.1 = 0 := by rfl

@[simp]
theorem cycleJoinedStarGraph_adj_inl_leaf (g k : ℕ) (u : Fin g) (i : Fin k) :
    ¬ (cycleJoinedStarGraph g k).Adj (Sum.inl u) (Sum.inr (Sum.inr i)) := by
  intro h; exact h

@[simp]
theorem cycleJoinedStarGraph_adj_leaf_inl (g k : ℕ) (i : Fin k) (u : Fin g) :
    ¬ (cycleJoinedStarGraph g k).Adj (Sum.inr (Sum.inr i)) (Sum.inl u) := by
  intro h; exact h

/-- `(G, σ)` is obtained by joining a vertex of a cycle $(C_g, \sigma)$ ($g \ge 3$) to the center
of a star $(S_{k+1}, \sigma)$ ($k \ge 1$), with the cycle balanced iff `bal` holds. -/
def IsCycleJoinedToStar (G : SimpleGraph V) (σ : Sym2 V → ℤˣ) (g : ℕ) (bal : Bool) : Prop :=
  3 ≤ g ∧ ∃ (k : ℕ) (_ : 1 ≤ k) (e : G ≃g cycleJoinedStarGraph g k),
    let σC : Sym2 (Fin g) → ℤˣ := fun ed ↦ σ (ed.map fun u ↦ e.symm (Sum.inl u))
    if bal then IsSignedBalanced (SimpleGraph.cycleGraph g) σC
    else ¬ IsSignedBalanced (SimpleGraph.cycleGraph g) σC

theorem isCycleJoinedToStar_def (G : SimpleGraph V) (σ : Sym2 V → ℤˣ) (g : ℕ) (bal : Bool) :
    IsCycleJoinedToStar G σ g bal ↔
      3 ≤ g ∧ ∃ (k : ℕ) (_ : 1 ≤ k) (e : G ≃g cycleJoinedStarGraph g k),
        let σC : Sym2 (Fin g) → ℤˣ := fun ed ↦ σ (ed.map fun u ↦ e.symm (Sum.inl u))
        if bal then IsSignedBalanced (SimpleGraph.cycleGraph g) σC
        else ¬ IsSignedBalanced (SimpleGraph.cycleGraph g) σC := by rfl

/-- Adjacency along a single strand of order `m` between poles `Sum.inl 0` and `Sum.inl 1` through
`m - 2` internal vertices `Fin (m - 2)`. -/
def thetaStrandAdj (m : ℕ) : (Fin 2 ⊕ Fin (m - 2)) → (Fin 2 ⊕ Fin (m - 2)) → Prop
  | Sum.inl i, Sum.inl j => m = 2 ∧ i ≠ j
  | Sum.inl i, Sum.inr x =>
      (i = 0 ∧ x.1 = 0) ∨ (i = 1 ∧ x.1 + 1 = m - 2)
  | Sum.inr x, Sum.inl i =>
      (i = 0 ∧ x.1 = 0) ∨ (i = 1 ∧ x.1 + 1 = m - 2)
  | Sum.inr x, Sum.inr y => x.1 + 1 = y.1 ∨ y.1 + 1 = x.1

@[simp]
theorem thetaStrandAdj_inl_inl (m : ℕ) (i j : Fin 2) :
    thetaStrandAdj m (Sum.inl i) (Sum.inl j) ↔ m = 2 ∧ i ≠ j := by rfl

@[simp]
theorem thetaStrandAdj_inl_inr (m : ℕ) (i : Fin 2) (x : Fin (m - 2)) :
    thetaStrandAdj m (Sum.inl i) (Sum.inr x) ↔
      (i = 0 ∧ x.1 = 0) ∨ (i = 1 ∧ x.1 + 1 = m - 2) := by rfl

@[simp]
theorem thetaStrandAdj_inr_inl (m : ℕ) (x : Fin (m - 2)) (i : Fin 2) :
    thetaStrandAdj m (Sum.inr x) (Sum.inl i) ↔
      (i = 0 ∧ x.1 = 0) ∨ (i = 1 ∧ x.1 + 1 = m - 2) := by rfl

@[simp]
theorem thetaStrandAdj_inr_inr (m : ℕ) (x y : Fin (m - 2)) :
    thetaStrandAdj m (Sum.inr x) (Sum.inr y) ↔ x.1 + 1 = y.1 ∨ y.1 + 1 = x.1 := by rfl

private lemma thetaStrandAdj_symm (m : ℕ) {a b : Fin 2 ⊕ Fin (m - 2)} (h : thetaStrandAdj m a b) :
    thetaStrandAdj m b a := by
  rcases a with i | x <;> rcases b with j | y <;> simp only [thetaStrandAdj] at h ⊢
  · exact ⟨h.1, h.2.symm⟩
  · exact h
  · exact h
  · exact h.symm

private lemma thetaStrandAdj_irrefl (m : ℕ) (a : Fin 2 ⊕ Fin (m - 2)) :
    ¬ thetaStrandAdj m a a := by
  rcases a with i | x <;> simp [thetaStrandAdj]

/-- Vertex type of the bicyclic $\theta(p, l, q)$ graph: two poles `Fin 2` and three open internal
strands of sizes `p - 2`, `l - 2`, `q - 2`. -/
abbrev ThetaVert (p l q : ℕ) : Type :=
  Fin 2 ⊕ Fin (p - 2) ⊕ Fin (l - 2) ⊕ Fin (q - 2)

/-- The bicyclic theta graph $\theta(p, l, q)$ obtained from paths $P_p, P_l, P_q$ by identifying
their initial vertices at `Sum.inl 0` and their terminal vertices at `Sum.inl 1`. -/
def thetaGraph (p l q : ℕ) : SimpleGraph (ThetaVert p l q) where
  Adj a b :=
    match a, b with
    | Sum.inl i, Sum.inl j => (p = 2 ∨ l = 2 ∨ q = 2) ∧ i ≠ j
    | Sum.inl i, Sum.inr (Sum.inl x) => thetaStrandAdj p (Sum.inl i) (Sum.inr x)
    | Sum.inr (Sum.inl x), Sum.inl i => thetaStrandAdj p (Sum.inr x) (Sum.inl i)
    | Sum.inr (Sum.inl x), Sum.inr (Sum.inl y) => thetaStrandAdj p (Sum.inr x) (Sum.inr y)
    | Sum.inl i, Sum.inr (Sum.inr (Sum.inl x)) => thetaStrandAdj l (Sum.inl i) (Sum.inr x)
    | Sum.inr (Sum.inr (Sum.inl x)), Sum.inl i => thetaStrandAdj l (Sum.inr x) (Sum.inl i)
    | Sum.inr (Sum.inr (Sum.inl x)), Sum.inr (Sum.inr (Sum.inl y)) =>
        thetaStrandAdj l (Sum.inr x) (Sum.inr y)
    | Sum.inl i, Sum.inr (Sum.inr (Sum.inr x)) => thetaStrandAdj q (Sum.inl i) (Sum.inr x)
    | Sum.inr (Sum.inr (Sum.inr x)), Sum.inl i => thetaStrandAdj q (Sum.inr x) (Sum.inl i)
    | Sum.inr (Sum.inr (Sum.inr x)), Sum.inr (Sum.inr (Sum.inr y)) =>
        thetaStrandAdj q (Sum.inr x) (Sum.inr y)
    | _, _ => False
  symm := ⟨by
    intro a b h
    rcases a with i | (x | x | x) <;> rcases b with j | (y | y | y)
    · exact ⟨h.1, h.2.symm⟩
    · exact thetaStrandAdj_symm p h
    · exact thetaStrandAdj_symm l h
    · exact thetaStrandAdj_symm q h
    · exact thetaStrandAdj_symm p h
    · exact thetaStrandAdj_symm p h
    · exact h
    · exact h
    · exact thetaStrandAdj_symm l h
    · exact h
    · exact thetaStrandAdj_symm l h
    · exact h
    · exact thetaStrandAdj_symm q h
    · exact h
    · exact h
    · exact thetaStrandAdj_symm q h⟩
  loopless := ⟨by
    intro a h
    rcases a with i | (x | x | x) <;> simp only at h
    · exact h.2 rfl
    all_goals exact thetaStrandAdj_irrefl _ _ h⟩

theorem thetaGraph_adj (p l q : ℕ) (a b : ThetaVert p l q) :
    (thetaGraph p l q).Adj a b ↔
      match a, b with
      | Sum.inl i, Sum.inl j => (p = 2 ∨ l = 2 ∨ q = 2) ∧ i ≠ j
      | Sum.inl i, Sum.inr (Sum.inl x) => thetaStrandAdj p (Sum.inl i) (Sum.inr x)
      | Sum.inr (Sum.inl x), Sum.inl i => thetaStrandAdj p (Sum.inr x) (Sum.inl i)
      | Sum.inr (Sum.inl x), Sum.inr (Sum.inl y) => thetaStrandAdj p (Sum.inr x) (Sum.inr y)
      | Sum.inl i, Sum.inr (Sum.inr (Sum.inl x)) => thetaStrandAdj l (Sum.inl i) (Sum.inr x)
      | Sum.inr (Sum.inr (Sum.inl x)), Sum.inl i => thetaStrandAdj l (Sum.inr x) (Sum.inl i)
      | Sum.inr (Sum.inr (Sum.inl x)), Sum.inr (Sum.inr (Sum.inl y)) =>
          thetaStrandAdj l (Sum.inr x) (Sum.inr y)
      | Sum.inl i, Sum.inr (Sum.inr (Sum.inr x)) => thetaStrandAdj q (Sum.inl i) (Sum.inr x)
      | Sum.inr (Sum.inr (Sum.inr x)), Sum.inl i => thetaStrandAdj q (Sum.inr x) (Sum.inl i)
      | Sum.inr (Sum.inr (Sum.inr x)), Sum.inr (Sum.inr (Sum.inr y)) =>
          thetaStrandAdj q (Sum.inr x) (Sum.inr y)
      | _, _ => False := by rfl

/-- The 10-vertex tricyclic graph $T_1$ (Figure 6; 1-subdivision of $K_4$): a 6-cycle `0..5`,
vertices `6, 7, 8` adjacent to `0, 2, 4` respectively, and apex `9` adjacent to `6, 7, 8`. -/
def tricyclicT1 : SimpleGraph (Fin 10) where
  Adj u v :=
    (u.1, v.1) ∈ [(0, 1), (1, 2), (2, 3), (3, 4), (4, 5), (5, 0),
                  (0, 6), (2, 7), (4, 8), (9, 6), (9, 7), (9, 8)] ∨
    (v.1, u.1) ∈ [(0, 1), (1, 2), (2, 3), (3, 4), (4, 5), (5, 0),
                  (0, 6), (2, 7), (4, 8), (9, 6), (9, 7), (9, 8)]
  symm := ⟨fun _ _ h ↦ h.symm⟩
  loopless := ⟨fun u ↦ by fin_cases u <;> decide⟩

theorem tricyclicT1_adj (u v : Fin 10) :
    tricyclicT1.Adj u v ↔
      (u.1, v.1) ∈ [(0, 1), (1, 2), (2, 3), (3, 4), (4, 5), (5, 0),
                    (0, 6), (2, 7), (4, 8), (9, 6), (9, 7), (9, 8)] ∨
      (v.1, u.1) ∈ [(0, 1), (1, 2), (2, 3), (3, 4), (4, 5), (5, 0),
                    (0, 6), (2, 7), (4, 8), (9, 6), (9, 7), (9, 8)] := by rfl

/-- Decidability of adjacency in `tricyclicT1`. -/
instance instDecidableRelTricyclicT1Adj : DecidableRel tricyclicT1.Adj := fun u v ↦
  decidable_of_iff _ (tricyclicT1_adj u v).symm

/-- Every cycle of length `k` in `(G, σ)` is unbalanced (has walk sign `-1`). -/
def AllCyclesOfLengthUnbalanced (G : SimpleGraph V) (σ : Sym2 V → ℤˣ) (k : ℕ) : Prop :=
  ∀ ⦃u : V⦄ (c : G.Walk u u), c.IsCycle → c.length = k → walkSign σ c = -1

theorem allCyclesOfLengthUnbalanced_def (G : SimpleGraph V) (σ : Sym2 V → ℤˣ) (k : ℕ) :
    AllCyclesOfLengthUnbalanced G σ k ↔
      ∀ ⦃u : V⦄ (c : G.Walk u u), c.IsCycle → c.length = k → walkSign σ c = -1 := by rfl

end GraphFamilies

end Papers.arxiv_2109_02830

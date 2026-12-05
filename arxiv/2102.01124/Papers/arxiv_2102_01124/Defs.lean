module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sukanya Pandey, Vibha Sahlot, "Role
   Coloring Bipartite Graphs", arXiv:2102.01124, https://arxiv.org/abs/2102.01124. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Complexity.Problems.Graph
public import Mathlib.Combinatorics.SimpleGraph.Bipartite
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Logic.Relation
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.FinCases

/-!
# Role Coloring Bipartite Graphs: Core Definitions and Preliminaries

Core graph-theoretic definitions, complexity languages, and Section 2 observations for
Sukanya Pandey and Vibha Sahlot, *Role Coloring Bipartite Graphs* (`arXiv:2102.01124`).

## Main definitions

* `Papers.arxiv_2102_01124.RoleGraph`: symmetric adjacency relation on role colors (allowing
  self-loops), together with `neighborSet`, `neighborFinset`, `degree`, `Reachable`, and
  `Connected`.
* `Papers.arxiv_2102_01124.IsKRoleColoring`, `HasKRoleColoring`, `IsRRoleColoring`,
  `HasRRoleColoring`, `inducedRoleGraph`: $k$-role colorings and $R$-role colorings
  (`main.tex:249-267`).
* `Papers.arxiv_2102_01124.IsBipartition`, `IsChainWith`, `IsBipartiteChainWith`,
  `IsBipartiteChain`, `IsInducedTwoK2Free`, `universalVertices`, `pendantVertices`
  (`main.tex:530-536`).
* `Papers.arxiv_2102_01124.IsAlmostBipartiteVertex`, `IsAlmostBipartiteEdge`,
  `IsAlmostBipartite` (`main.tex:635`).
* Decision problem languages on `Cslib.Complexity.Graph`: `KRoleColoring`, `RRoleColoring`,
  `BipartiteKRoleColoring`, `ConnectedBipartiteKRoleColoring`, `BipartiteChainThreeRoleColoring`,
  and `AlmostBipartite*KRoleColoring`.

## Main results

* `Papers.arxiv_2102_01124.hasKRoleColoring_iff_exists_roleGraph`: equivalence between
  $k$-role colorings and $R$-role colorings.
* `Papers.arxiv_2102_01124.IsRRoleColoring.degree_le`: Observation 2.1 (`main.tex:330-331`).
* `Papers.arxiv_2102_01124.IsKRoleColoring.connected_inducedRoleGraph`: Observation 2.2
  (`main.tex:333-337`).
* `Papers.arxiv_2102_01124.hasKRoleColoring_two_of_isBipartite`: every finite bipartite graph
  on at least two vertices admits a $2$-role coloring (`main.tex:234, 287`).
-/

public section

namespace Papers.arxiv_2102_01124

open Cslib.Complexity

universe u v

/-! ### Role graphs (symmetric graphs allowing self-loops) -/

/-- A role graph on a set of colors `C`: a symmetric adjacency relation allowing self-loops
(`main.tex:255, 264`). -/
@[ext]
structure RoleGraph (C : Type u) where
  /-- Adjacency relation between role colors (self-loops allowed). -/
  Adj : C → C → Prop
  /-- Adjacency in a role graph is symmetric. -/
  symm : ∀ ⦃c d : C⦄, Adj c d → Adj d c

namespace RoleGraph

variable {C : Type u}

/-- Symmetry of adjacency in a role graph. -/
theorem adj_comm (R : RoleGraph C) {c d : C} : R.Adj c d ↔ R.Adj d c :=
  ⟨fun h ↦ R.symm h, fun h ↦ R.symm h⟩

/-- The neighborhood of a color `c` in a role graph `R`, including `c` itself when `c` has a
self-loop (`main.tex:262, 658`). -/
@[expose] def neighborSet (R : RoleGraph C) (c : C) : Set C :=
  {d | R.Adj c d}

/-- Membership in `R.neighborSet c` is adjacency `R.Adj c d`. -/
@[simp]
theorem mem_neighborSet {R : RoleGraph C} {c d : C} : d ∈ R.neighborSet c ↔ R.Adj c d :=
  Iff.rfl

/-- The finite neighborhood of a color `c` in a finite decidable role graph `R`. -/
@[expose] def neighborFinset (R : RoleGraph C) [Fintype C] [DecidableRel R.Adj] (c : C) :
    Finset C :=
  Finset.univ.filter (R.Adj c)

/-- Membership in `R.neighborFinset c`. -/
@[simp]
theorem mem_neighborFinset (R : RoleGraph C) [Fintype C] [DecidableRel R.Adj] (c d : C) :
    d ∈ R.neighborFinset c ↔ R.Adj c d := by
  simp [neighborFinset]

/-- The degree of a color `c` in a finite role graph `R` is the cardinality of its neighborhood
(`main.tex:256, 303, 658`). -/
@[expose] def degree (R : RoleGraph C) [Fintype C] [DecidableRel R.Adj] (c : C) : ℕ :=
  (R.neighborFinset c).card

/-- Reachability between colors in a role graph `R`. -/
@[expose] def Reachable (R : RoleGraph C) (c d : C) : Prop :=
  Relation.ReflTransGen R.Adj c d

/-- A role graph is preconnected if every two colors are connected by a path. -/
@[expose] def Preconnected (R : RoleGraph C) : Prop :=
  ∀ c d, R.Reachable c d

/-- A role graph is connected if it is nonempty and preconnected. -/
@[expose] def Connected (R : RoleGraph C) : Prop :=
  R.Preconnected ∧ Nonempty C

/-- Symmetry of reachability in a role graph. -/
theorem Reachable.symm {R : RoleGraph C} {c d : C} (h : R.Reachable c d) : R.Reachable d c := by
  induction h with
  | refl => exact .refl
  | tail _ hab ih => exact Relation.ReflTransGen.head (R.symm hab) ih

/-- Transitivity of reachability in a role graph. -/
theorem Reachable.trans {R : RoleGraph C} {a b c : C}
    (h₁ : R.Reachable a b) (h₂ : R.Reachable b c) : R.Reachable a c :=
  Relation.ReflTransGen.trans h₁ h₂

/-- A single edge gives reachability. -/
theorem Adj.reachable {R : RoleGraph C} {c d : C} (h : R.Adj c d) : R.Reachable c d :=
  Relation.ReflTransGen.single h

/-- A nonempty subset of a connected role graph closed under adjacency must be all of `Set.univ`. -/
theorem eq_univ_of_closed_of_connected {R : RoleGraph C} (hconn : R.Connected) {S : Set C}
    (hne : S.Nonempty) (hclosed : ∀ c ∈ S, ∀ d, R.Adj c d → d ∈ S) : S = Set.univ := by
  obtain ⟨c₀, hc₀⟩ := hne
  ext d
  simp only [Set.mem_univ, iff_true]
  have hreach : R.Reachable c₀ d := hconn.1 c₀ d
  induction hreach with
  | refl => exact hc₀
  | tail _ hab ih => exact hclosed _ ih _ hab

/-- In a connected role graph, every nonempty proper subset has an edge leaving it. -/
theorem exists_adj_outside_of_connected {R : RoleGraph C} (hconn : R.Connected) {S : Set C}
    (hne : S.Nonempty) (hproper : ∃ d, d ∉ S) : ∃ c ∈ S, ∃ d ∉ S, R.Adj c d := by
  by_contra h
  push Not at h
  have huniv := eq_univ_of_closed_of_connected hconn hne fun c hc d hadj ↦ by
    by_contra hd
    exact h c hc d hd hadj
  obtain ⟨d, hd⟩ := hproper
  exact hd (huniv ▸ Set.mem_univ d)

/-- In a connected role graph with at least two colors, a color cannot have itself as its sole
neighbor. -/
theorem ne_of_neighborSet_eq_singleton {R : RoleGraph C} (hconn : R.Connected) [Nontrivial C]
    {c d : C} (hN : R.neighborSet c = {d}) : c ≠ d := by
  rintro rfl
  obtain ⟨e, he⟩ := exists_ne c
  have hclosed : ∀ x ∈ ({c} : Set C), ∀ y, R.Adj x y → y ∈ ({c} : Set C) := by
    intro x hx y hxy
    rw [Set.mem_singleton_iff] at hx ⊢
    subst hx
    have : y ∈ R.neighborSet x := hxy
    rwa [hN, Set.mem_singleton_iff] at this
  have huniv := eq_univ_of_closed_of_connected hconn ⟨c, rfl⟩ hclosed
  have : e ∈ ({c} : Set C) := huniv ▸ Set.mem_univ e
  exact he (Set.mem_singleton_iff.mp this)

end RoleGraph

/-! ### Role colorings -/

/-- A $k$-role coloring of a simple graph `G` is a surjective map `α : V → Fin k` such that
vertices with the same color have the same set of neighbor colors (`main.tex:249-251, 260`). -/
@[expose] def IsKRoleColoring {V : Type u} (G : SimpleGraph V) (k : ℕ) (α : V → Fin k) : Prop :=
  Function.Surjective α ∧ ∀ u v, α u = α v → α '' G.neighborSet u = α '' G.neighborSet v

/-- A simple graph `G` admits a valid $k$-role coloring (`main.tex:260`). -/
@[expose] def HasKRoleColoring {V : Type u} (G : SimpleGraph V) (k : ℕ) : Prop :=
  ∃ α : V → Fin k, IsKRoleColoring G k α

/-- An $R$-role coloring of a simple graph `G` is a surjective map `α : V → C` satisfying
`α '' G.neighborSet u = R.neighborSet (α u)` for all `u` (`main.tex:264`). -/
@[expose] def IsRRoleColoring {V : Type u} {C : Type v} (G : SimpleGraph V) (R : RoleGraph C)
    (α : V → C) : Prop :=
  Function.Surjective α ∧ ∀ u, α '' G.neighborSet u = R.neighborSet (α u)

/-- A simple graph `G` admits a valid $R$-role coloring (`main.tex:264`). -/
@[expose] def HasRRoleColoring {V : Type u} {C : Type v} (G : SimpleGraph V) (R : RoleGraph C) :
    Prop :=
  ∃ α : V → C, IsRRoleColoring G R α

/-- The role graph corresponding to a coloring `α : V → C` of `G`: colors `c₁` and `c₂` are
adjacent iff some edge `(u, v)` of `G` has `α u = c₁` and `α v = c₂` (`main.tex:255`). -/
@[expose] def inducedRoleGraph {V : Type u} {C : Type v} (G : SimpleGraph V) (α : V → C) :
    RoleGraph C where
  Adj c₁ c₂ := ∃ u v, G.Adj u v ∧ α u = c₁ ∧ α v = c₂
  symm _ _ := fun ⟨u, v, huv, hu, hv⟩ ↦ ⟨v, u, huv.symm, hv, hu⟩

/-- A $k$-role coloring `α` is an $R$-role coloring for its induced role graph
`inducedRoleGraph G α` (`main.tex:255-267`). -/
theorem IsKRoleColoring.isRRoleColoring_inducedRoleGraph {V : Type u} {G : SimpleGraph V} {k : ℕ}
    {α : V → Fin k} (hα : IsKRoleColoring G k α) :
    IsRRoleColoring G (inducedRoleGraph G α) α := by
  refine ⟨hα.1, fun u ↦ ?_⟩
  ext c
  simp only [Set.mem_image, SimpleGraph.mem_neighborSet, RoleGraph.mem_neighborSet,
    inducedRoleGraph]
  constructor
  · rintro ⟨v, huv, rfl⟩
    exact ⟨u, v, huv, rfl, rfl⟩
  · rintro ⟨u', v', huv', hu', rfl⟩
    have hEq := hα.2 u u' hu'.symm
    have hmem : α v' ∈ α '' G.neighborSet u' := ⟨v', huv', rfl⟩
    rw [← hEq] at hmem
    exact hmem

/-- Every $R$-role coloring into `Fin k` is a $k$-role coloring. -/
theorem IsRRoleColoring.isKRoleColoring {V : Type u} {G : SimpleGraph V} {k : ℕ}
    {R : RoleGraph (Fin k)} {α : V → Fin k} (hα : IsRRoleColoring G R α) :
    IsKRoleColoring G k α :=
  ⟨hα.1, fun u v huv ↦ by rw [hα.2 u, hα.2 v, huv]⟩

/-- The induced role graph of an $R$-role coloring recovers `R`. -/
theorem IsRRoleColoring.inducedRoleGraph_eq {V : Type u} {C : Type v} {G : SimpleGraph V}
    {R : RoleGraph C} {α : V → C} (hα : IsRRoleColoring G R α) :
    inducedRoleGraph G α = R := by
  ext c₁ c₂
  constructor
  · rintro ⟨u, v, huv, rfl, rfl⟩
    have hmem : α v ∈ α '' G.neighborSet u := ⟨v, huv, rfl⟩
    rwa [hα.2 u] at hmem
  · intro hAdj
    obtain ⟨u, rfl⟩ := hα.1 c₁
    have hmem : c₂ ∈ α '' G.neighborSet u := by
      rw [hα.2 u]
      exact hAdj
    obtain ⟨v, huv, rfl⟩ := hmem
    exact ⟨u, v, huv, rfl, rfl⟩

/-- `G` admits a $k$-role coloring iff it admits an $R$-role coloring for some role graph `R` on
`Fin k` (`main.tex:255-267`). -/
theorem hasKRoleColoring_iff_exists_roleGraph {V : Type u} {G : SimpleGraph V} {k : ℕ} :
    HasKRoleColoring G k ↔ ∃ R : RoleGraph (Fin k), HasRRoleColoring G R :=
  ⟨fun ⟨α, hα⟩ ↦ ⟨inducedRoleGraph G α, α, hα.isRRoleColoring_inducedRoleGraph⟩,
    fun ⟨_, α, hα⟩ ↦ ⟨α, hα.isKRoleColoring⟩⟩

/-- Permuting colors preserves $k$-role colorings. -/
theorem IsKRoleColoring.comp_equiv {V : Type u} {G : SimpleGraph V} {k : ℕ} {α : V → Fin k}
    (hα : IsKRoleColoring G k α) (e : Equiv.Perm (Fin k)) :
    IsKRoleColoring G k (e ∘ α) := by
  refine ⟨e.surjective.comp hα.1, fun u v huv ↦ ?_⟩
  have huv' : α u = α v := e.injective huv
  rw [Set.image_comp, Set.image_comp, hα.2 u v huv']

/-- Transferring a $k$-role coloring across a graph isomorphism. -/
theorem IsKRoleColoring.comp_iso {V : Type u} {W : Type v} {G : SimpleGraph V} {H : SimpleGraph W}
    {k : ℕ} (e : G ≃g H) {α : W → Fin k} (hα : IsKRoleColoring H k α) :
    IsKRoleColoring G k (α ∘ e) := by
  refine ⟨hα.1.comp e.surjective, fun u v huv ↦ ?_⟩
  have hN : ∀ x : V, (α ∘ e) '' G.neighborSet x = α '' H.neighborSet (e x) := fun x ↦ by
    ext c
    simp only [Set.mem_image, Function.comp_apply, SimpleGraph.mem_neighborSet]
    constructor
    · rintro ⟨y, hxy, rfl⟩
      exact ⟨e y, e.map_rel_iff.mpr hxy, rfl⟩
    · rintro ⟨y, hxy, rfl⟩
      exact ⟨e.symm y, e.map_rel_iff.mp (by simpa using hxy), by simp⟩
  rw [hN u, hN v, hα.2 (e u) (e v) huv]

/-- Graph isomorphism preserves existence of a $k$-role coloring. -/
theorem hasKRoleColoring_congr {V : Type u} {W : Type v} {G : SimpleGraph V} {H : SimpleGraph W}
    {k : ℕ} (e : G ≃g H) : HasKRoleColoring G k ↔ HasKRoleColoring H k :=
  ⟨fun ⟨α, hα⟩ ↦ ⟨α ∘ e.symm, hα.comp_iso e.symm⟩, fun ⟨α, hα⟩ ↦ ⟨α ∘ e, hα.comp_iso e⟩⟩

/-- Transferring an $R$-role coloring across a graph isomorphism. -/
theorem IsRRoleColoring.comp_iso {V : Type u} {W : Type v} {C : Type*} {G : SimpleGraph V}
    {H : SimpleGraph W} {R : RoleGraph C} (e : G ≃g H) {α : W → C} (hα : IsRRoleColoring H R α) :
    IsRRoleColoring G R (α ∘ e) := by
  refine ⟨hα.1.comp e.surjective, fun u ↦ ?_⟩
  have hN : (α ∘ e) '' G.neighborSet u = α '' H.neighborSet (e u) := by
    ext c
    simp only [Set.mem_image, Function.comp_apply, SimpleGraph.mem_neighborSet]
    constructor
    · rintro ⟨y, huy, rfl⟩
      exact ⟨e y, e.map_rel_iff.mpr huy, rfl⟩
    · rintro ⟨y, huy, rfl⟩
      exact ⟨e.symm y, e.map_rel_iff.mp (by simpa using huy), by simp⟩
  rw [hN, hα.2 (e u)]
  rfl

/-- Graph isomorphism preserves existence of an $R$-role coloring. -/
theorem hasRRoleColoring_congr {V : Type u} {W : Type v} {C : Type*} {G : SimpleGraph V}
    {H : SimpleGraph W} {R : RoleGraph C} (e : G ≃g H) :
    HasRRoleColoring G R ↔ HasRRoleColoring H R :=
  ⟨fun ⟨α, hα⟩ ↦ ⟨α ∘ e.symm, hα.comp_iso e.symm⟩, fun ⟨α, hα⟩ ↦ ⟨α ∘ e, hα.comp_iso e⟩⟩

/-- If `u` has a single neighbor `v` in `G`, then under an $R$-role coloring `α` the color `α u`
has `{α v}` as its exact neighborhood in `R`. -/
theorem IsRRoleColoring.neighborSet_eq_singleton_of_neighborSet_eq_singleton
    {V : Type u} {C : Type v} {G : SimpleGraph V} {R : RoleGraph C} {α : V → C}
    (hα : IsRRoleColoring G R α) {u v : V} (hu : G.neighborSet u = {v}) :
    R.neighborSet (α u) = {α v} := by
  rw [← hα.2 u, hu, Set.image_singleton]

/-- If `u` has exactly two neighbors `v₁, v₂` in `G`, then under an $R$-role coloring `α` the
neighborhood of `α u` in `R` is `{α v₁, α v₂}`. -/
theorem IsRRoleColoring.neighborSet_eq_pair_of_neighborSet_eq_pair
    {V : Type u} {C : Type v} {G : SimpleGraph V} {R : RoleGraph C} {α : V → C}
    (hα : IsRRoleColoring G R α) {u v₁ v₂ : V} (hu : G.neighborSet u = {v₁, v₂}) :
    R.neighborSet (α u) = {α v₁, α v₂} := by
  rw [← hα.2 u, hu, Set.image_pair]

/-! ### Section 2: Observations 2.1 and 2.2 -/

/-- **Observation 2.1** (`main.tex:330-331`, citing Fiala–Paulusma): If `G` has an $R$-role coloring
`α`, then `deg_G(u) ≥ deg_R(α(u))` for all vertices `u ∈ V(G)`. -/
theorem IsRRoleColoring.degree_le {V : Type u} {C : Type v} [Fintype V] [Fintype C]
    {G : SimpleGraph V} {R : RoleGraph C} {α : V → C} (hα : IsRRoleColoring G R α)
    [DecidableRel G.Adj] [DecidableRel R.Adj] (u : V) :
    R.degree (α u) ≤ G.degree u := by
  classical
  have himg : (G.neighborFinset u).image α = R.neighborFinset (α u) := by
    ext c
    simp only [Finset.mem_image, SimpleGraph.mem_neighborFinset, RoleGraph.mem_neighborFinset]
    have hmem : c ∈ α '' G.neighborSet u ↔ c ∈ R.neighborSet (α u) := by rw [hα.2 u]
    simpa only [Set.mem_image, SimpleGraph.mem_neighborSet, RoleGraph.mem_neighborSet] using hmem
  rw [RoleGraph.degree, ← himg, ← SimpleGraph.card_neighborFinset_eq_degree]
  exact Finset.card_image_le

/-- **Observation 2.1** for $k$-role colorings with respect to the induced role graph. -/
theorem IsKRoleColoring.degree_le {V : Type u} [Fintype V] {G : SimpleGraph V}
    {k : ℕ} {α : V → Fin k} (hα : IsKRoleColoring G k α)
    [DecidableRel G.Adj] [DecidableRel (inducedRoleGraph G α).Adj] (u : V) :
    (inducedRoleGraph G α).degree (α u) ≤ G.degree u :=
  hα.isRRoleColoring_inducedRoleGraph.degree_le u

/-- **Observation 2.2** (`main.tex:333-337`, citing Fiala–Paulusma): If `G` is a connected graph
with an $R$-role coloring `α`, then the role graph `R` is connected. -/
theorem IsRRoleColoring.connected_roleGraph {V : Type u} {C : Type v} {G : SimpleGraph V}
    {R : RoleGraph C} {α : V → C} (hα : IsRRoleColoring G R α) (hconn : G.Connected) :
    R.Connected := by
  have hwalk : ∀ {u v : V}, G.Walk u v → R.Reachable (α u) (α v) := by
    intro u v p
    induction p with
    | nil => exact .refl
    | @cons a b _ hadj _ ih =>
      have hmem : α b ∈ R.neighborSet (α a) := by
        rw [← hα.2 a]
        exact ⟨b, hadj, rfl⟩
      exact RoleGraph.Reachable.trans (RoleGraph.Adj.reachable hmem) ih
  refine ⟨fun c₁ c₂ ↦ ?_, ⟨α hconn.nonempty.some⟩⟩
  obtain ⟨u, rfl⟩ := hα.1 c₁
  obtain ⟨v, rfl⟩ := hα.1 c₂
  obtain ⟨p⟩ := hconn.preconnected u v
  exact hwalk p

/-- **Observation 2.2** (`main.tex:333-337`): If `G` is a connected graph with a valid $k$-role
coloring `α`, then the role graph corresponding to `α` is connected. -/
theorem IsKRoleColoring.connected_inducedRoleGraph {V : Type u} {G : SimpleGraph V} {k : ℕ}
    {α : V → Fin k} (hα : IsKRoleColoring G k α) (hconn : G.Connected) :
    (inducedRoleGraph G α).Connected :=
  hα.isRRoleColoring_inducedRoleGraph.connected_roleGraph hconn

/-- Remark in Abstract and Introduction (`main.tex:234, 287`): every finite bipartite graph on at
least two vertices admits a valid $2$-role coloring. -/
theorem hasKRoleColoring_two_of_isBipartite {V : Type u} [Fintype V] {G : SimpleGraph V}
    (hbip : G.IsBipartite) (hcard : 2 ≤ Fintype.card V) : HasKRoleColoring G 2 := by
  classical
  by_cases hedge : ∃ u v, G.Adj u v
  · by_cases hiso : ∃ w, ∀ v, ¬G.Adj w v
    · obtain ⟨w₀, hw₀⟩ := hiso
      obtain ⟨u₀, v₀, huv₀⟩ := hedge
      let α : V → Fin 2 := fun v ↦ if ∃ w, G.Adj v w then 1 else 0
      refine ⟨α, ?_, ?_⟩
      · intro c
        fin_cases c
        · exact ⟨w₀, by simp [α, hw₀]⟩
        · exact ⟨u₀, by simp [α, show ∃ w, G.Adj u₀ w from ⟨v₀, huv₀⟩]⟩
      · have hN : ∀ v, α '' G.neighborSet v = if ∃ w, G.Adj v w then {1} else ∅ := by
          intro v
          by_cases hv : ∃ w, G.Adj v w
          · rw [ite_eq_left hv]
            ext c
            simp only [Set.mem_image, SimpleGraph.mem_neighborSet, Set.mem_singleton_iff]
            constructor
            · rintro ⟨w, hvw, rfl⟩
              simp [α, show ∃ z, G.Adj w z from ⟨v, hvw.symm⟩]
            · rintro rfl
              obtain ⟨w, hvw⟩ := hv
              exact ⟨w, hvw, by simp [α, show ∃ z, G.Adj w z from ⟨v, hvw.symm⟩]⟩
          · rw [ite_eq_right hv]
            ext c
            simp only [Set.mem_image, SimpleGraph.mem_neighborSet, Set.mem_empty_iff_false,
              iff_false, not_exists, not_and]
            intro w hvw _
            exact hv ⟨w, hvw⟩
        intro u v huv
        rw [hN u, hN v]
        by_cases hu : ∃ w, G.Adj u w <;> by_cases hv : ∃ w, G.Adj v w <;>
          simp_all [α]
    · push Not at hiso
      obtain ⟨col⟩ := hbip
      obtain ⟨u₀, v₀, huv₀⟩ := hedge
      let α : V → Fin 2 := fun v ↦ col v
      refine ⟨α, ?_, ?_⟩
      · intro c
        have hne : col u₀ ≠ col v₀ := col.valid huv₀
        by_cases hc : c = col u₀
        · exact ⟨u₀, hc.symm⟩
        · refine ⟨v₀, ?_⟩
          have hu := (col u₀).isLt
          have hv := (col v₀).isLt
          have hci := c.isLt
          ext
          simp only [α]
          have hne' : (col u₀ : ℕ) ≠ (col v₀ : ℕ) := fun h ↦ hne (Fin.ext h)
          have hc' : (c : ℕ) ≠ (col u₀ : ℕ) := fun h ↦ hc (Fin.ext h)
          omega
      · have hN : ∀ v, α '' G.neighborSet v = {1 - col v} := by
          intro v
          obtain ⟨w, hvw⟩ := hiso v
          ext c
          simp only [Set.mem_image, SimpleGraph.mem_neighborSet, Set.mem_singleton_iff]
          constructor
          · rintro ⟨z, hvz, rfl⟩
            have hne := col.valid hvz
            have hz := (col z).isLt
            have hv := (col v).isLt
            have hne' : (col v : ℕ) ≠ (col z : ℕ) := fun h ↦ hne (Fin.ext h)
            generalize hcv : col v = a at hne' hv ⊢
            generalize hcz : col z = b at hne' hz ⊢
            fin_cases a <;> fin_cases b <;> simp_all [α]
          · rintro rfl
            refine ⟨w, hvw, ?_⟩
            have hne := col.valid hvw
            have hne' : (col v : ℕ) ≠ (col w : ℕ) := fun h ↦ hne (Fin.ext h)
            generalize hcv : col v = a at hne' ⊢
            generalize hcw : col w = b at hne' ⊢
            fin_cases a <;> fin_cases b <;> simp_all [α]
        intro u v huv
        rw [hN u, hN v]
        simp only [α] at huv
        rw [huv]
  · push Not at hedge
    have hnt : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
    obtain ⟨u₀, v₀, huv₀⟩ := exists_pair_ne V
    let α : V → Fin 2 := fun v ↦ if v = u₀ then 0 else 1
    refine ⟨α, ?_, ?_⟩
    · intro c
      fin_cases c
      · exact ⟨u₀, by simp [α]⟩
      · exact ⟨v₀, by simp [α, huv₀.symm]⟩
    · intro u v _
      have hE : ∀ x, G.neighborSet x = ∅ := fun x ↦ by
        ext y
        simp [SimpleGraph.mem_neighborSet, hedge x y]
      rw [hE u, hE v]

/-! ### Bipartite chain graphs and almost bipartite graphs -/

/-- A bipartition `(X, Y)` of `G`: disjoint independent sets covering the entire vertex set
(`main.tex:306, 536`). -/
@[expose] def IsBipartition {V : Type u} (G : SimpleGraph V) (X Y : Set V) : Prop :=
  G.IsBipartiteWith X Y ∧ X ∪ Y = Set.univ

/-- Neighborhoods of vertices in `X` and in `Y` are each linearly ordered by inclusion
(`main.tex:530`). -/
@[expose] def IsChainWith {V : Type u} (G : SimpleGraph V) (X Y : Set V) : Prop :=
  (∀ x₁ ∈ X, ∀ x₂ ∈ X, G.neighborSet x₁ ⊆ G.neighborSet x₂ ∨ G.neighborSet x₂ ⊆ G.neighborSet x₁) ∧
    (∀ y₁ ∈ Y, ∀ y₂ ∈ Y, G.neighborSet y₁ ⊆ G.neighborSet y₂ ∨ G.neighborSet y₂ ⊆ G.neighborSet y₁)

/-- A bipartite chain graph with explicit bipartition `(X, Y)` (`main.tex:530`). -/
@[expose] def IsBipartiteChainWith {V : Type u} (G : SimpleGraph V) (X Y : Set V) : Prop :=
  IsBipartition G X Y ∧ IsChainWith G X Y

/-- A graph is a bipartite chain graph if it admits a chain bipartition (`main.tex:530`). -/
@[expose] def IsBipartiteChain {V : Type u} (G : SimpleGraph V) : Prop :=
  ∃ X Y, IsBipartiteChainWith G X Y

/-- A graph is induced-$2K_2$-free if no two vertex-disjoint edges lack all cross-edges
(`main.tex:291, 530`). -/
@[expose] def IsInducedTwoK2Free {V : Type u} (G : SimpleGraph V) : Prop :=
  ∀ a b c d : V, a ≠ c → a ≠ d → b ≠ c → b ≠ d →
    G.Adj a b → G.Adj c d → G.Adj a c ∨ G.Adj a d ∨ G.Adj b c ∨ G.Adj b d

/-- Universal vertices in partition `X` relative to `Y`: vertices in `X` adjacent to every vertex
in `Y` (`main.tex:532`). -/
@[expose] def universalVertices {V : Type u} (G : SimpleGraph V) (X Y : Set V) : Set V :=
  {x ∈ X | ∀ y ∈ Y, G.Adj x y}

/-- Pendant vertices in a subset `S`: vertices in `S` of degree `1` (`main.tex:303, 536`). -/
@[expose] def pendantVertices {V : Type u} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (S : Set V) : Set V :=
  {v ∈ S | G.degree v = 1}

/-- A graph is `d`-vertex-almost-bipartite if deleting at most `d` vertices leaves a bipartite
graph (`main.tex:635`). -/
@[expose] def IsAlmostBipartiteVertex {V : Type u} (d : ℕ) (G : SimpleGraph V) : Prop :=
  ∃ S : Finset V, S.card ≤ d ∧ (G.induce (S : Set V)ᶜ).IsBipartite

/-- A graph is `d`-edge-almost-bipartite if deleting at most `d` edges leaves a bipartite graph
(`main.tex:635`). -/
@[expose] def IsAlmostBipartiteEdge {V : Type u} (d : ℕ) (G : SimpleGraph V) : Prop :=
  ∃ F : Finset (Sym2 V), F.card ≤ d ∧ (G.deleteEdges (F : Set (Sym2 V))).IsBipartite

/-- An almost bipartite graph (parameter `d`): at most `d` vertices or at most `d` edges can be
deleted to obtain a bipartite graph (`main.tex:635`). -/
@[expose] def IsAlmostBipartite {V : Type u} (d : ℕ) (G : SimpleGraph V) : Prop :=
  IsAlmostBipartiteVertex d G ∨ IsAlmostBipartiteEdge d G

/-! ### Decision problem languages on `Cslib.Complexity.Graph` -/

/-- The language of finite graphs admitting a valid $k$-role coloring (`main.tex:260`). -/
@[expose] def KRoleColoring (k : ℕ) : Set Graph :=
  {G | HasKRoleColoring G.induced k}

/-- The language of finite graphs admitting a valid $R$-role coloring (`main.tex:264`). -/
@[expose] def RRoleColoring {k : ℕ} (R : RoleGraph (Fin k)) : Set Graph :=
  {G | HasRRoleColoring G.induced R}

/-- The language of connected finite graphs. -/
@[expose] def ConnectedGraph : Set Graph :=
  {G | G.induced.Connected}

/-- The language of bipartite finite graphs. -/
@[expose] def BipartiteGraph : Set Graph :=
  {G | G.induced.IsBipartite}

/-- The language of bipartite graphs admitting a valid $k$-role coloring (`main.tex:371-373`). -/
@[expose] def BipartiteKRoleColoring (k : ℕ) : Set Graph :=
  {G | G.induced.IsBipartite ∧ HasKRoleColoring G.induced k}

/-- Membership characterization for `BipartiteKRoleColoring`. -/
theorem mem_bipartiteKRoleColoring_iff {k : ℕ} {G : Graph} :
    G ∈ BipartiteKRoleColoring k ↔ G.induced.IsBipartite ∧ HasKRoleColoring G.induced k :=
  Iff.rfl

/-- The language of connected bipartite graphs admitting a valid $k$-role coloring
(`main.tex:381-383, 480-482`). -/
@[expose] def ConnectedBipartiteKRoleColoring (k : ℕ) : Set Graph :=
  {G | G.induced.Connected ∧ G.induced.IsBipartite ∧ HasKRoleColoring G.induced k}

/-- Membership characterization for `ConnectedBipartiteKRoleColoring`. -/
theorem mem_connectedBipartiteKRoleColoring_iff {k : ℕ} {G : Graph} :
    G ∈ ConnectedBipartiteKRoleColoring k ↔
      G.induced.Connected ∧ G.induced.IsBipartite ∧ HasKRoleColoring G.induced k :=
  Iff.rfl

/-- The language of connected bipartite graphs admitting a valid $R$-role coloring
(`main.tex:641`). -/
@[expose] def ConnectedBipartiteRRoleColoring {k : ℕ} (R : RoleGraph (Fin k)) : Set Graph :=
  {G | G.induced.Connected ∧ G.induced.IsBipartite ∧ HasRRoleColoring G.induced R}

/-- Membership characterization for `ConnectedBipartiteRRoleColoring`. -/
theorem mem_connectedBipartiteRRoleColoring_iff {k : ℕ} {R : RoleGraph (Fin k)} {G : Graph} :
    G ∈ ConnectedBipartiteRRoleColoring R ↔
      G.induced.Connected ∧ G.induced.IsBipartite ∧ HasRRoleColoring G.induced R :=
  Iff.rfl

/-- The language of bipartite chain graphs admitting a valid $3$-role coloring
(`main.tex:538-550`). -/
@[expose] def BipartiteChainThreeRoleColoring : Set Graph :=
  {G | IsBipartiteChain G.induced ∧ HasKRoleColoring G.induced 3}

/-- Membership characterization for `BipartiteChainThreeRoleColoring`. -/
theorem mem_bipartiteChainThreeRoleColoring_iff {G : Graph} :
    G ∈ BipartiteChainThreeRoleColoring ↔
      IsBipartiteChain G.induced ∧ HasKRoleColoring G.induced 3 :=
  Iff.rfl

/-- The language of `d`-vertex-almost-bipartite graphs admitting a valid $k$-role coloring
(`main.tex:635-639`). -/
@[expose] def AlmostBipartiteVertexKRoleColoring (d k : ℕ) : Set Graph :=
  {G | IsAlmostBipartiteVertex d G.induced ∧ HasKRoleColoring G.induced k}

/-- Membership characterization for `AlmostBipartiteVertexKRoleColoring`. -/
theorem mem_almostBipartiteVertexKRoleColoring_iff {d k : ℕ} {G : Graph} :
    G ∈ AlmostBipartiteVertexKRoleColoring d k ↔
      IsAlmostBipartiteVertex d G.induced ∧ HasKRoleColoring G.induced k :=
  Iff.rfl

/-- The language of `d`-edge-almost-bipartite graphs admitting a valid $k$-role coloring
(`main.tex:635-639`). -/
@[expose] def AlmostBipartiteEdgeKRoleColoring (d k : ℕ) : Set Graph :=
  {G | IsAlmostBipartiteEdge d G.induced ∧ HasKRoleColoring G.induced k}

/-- Membership characterization for `AlmostBipartiteEdgeKRoleColoring`. -/
theorem mem_almostBipartiteEdgeKRoleColoring_iff {d k : ℕ} {G : Graph} :
    G ∈ AlmostBipartiteEdgeKRoleColoring d k ↔
      IsAlmostBipartiteEdge d G.induced ∧ HasKRoleColoring G.induced k :=
  Iff.rfl

/-- The language of `d`-almost-bipartite graphs (vertex or edge deletion) admitting a valid
$k$-role coloring (`main.tex:635-639`). -/
@[expose] def AlmostBipartiteKRoleColoring (d k : ℕ) : Set Graph :=
  {G | IsAlmostBipartite d G.induced ∧ HasKRoleColoring G.induced k}

/-- Membership characterization for `AlmostBipartiteKRoleColoring`. -/
theorem mem_almostBipartiteKRoleColoring_iff {d k : ℕ} {G : Graph} :
    G ∈ AlmostBipartiteKRoleColoring d k ↔
      IsAlmostBipartite d G.induced ∧ HasKRoleColoring G.induced k :=
  Iff.rfl

/-- The language of connected `d`-almost-bipartite graphs admitting a valid $k$-role coloring
(`main.tex:635-639`). -/
@[expose] def ConnectedAlmostBipartiteKRoleColoring (d k : ℕ) : Set Graph :=
  {G | G.induced.Connected ∧ IsAlmostBipartite d G.induced ∧ HasKRoleColoring G.induced k}

/-- Membership characterization for `ConnectedAlmostBipartiteKRoleColoring`. -/
theorem mem_connectedAlmostBipartiteKRoleColoring_iff {d k : ℕ} {G : Graph} :
    G ∈ ConnectedAlmostBipartiteKRoleColoring d k ↔
      G.induced.Connected ∧ IsAlmostBipartite d G.induced ∧ HasKRoleColoring G.induced k :=
  Iff.rfl

end Papers.arxiv_2102_01124

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Davide Mattiolo, Giuseppe Mazzuoccolo,
   Vahan Mkrtchyan, "On sublinear approximations for the Petersen coloring conjecture",
   arXiv:2104.09241 (v1), https://arxiv.org/abs/2104.09241. Original paper copyright (c) 2021
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import TauCeti.Combinatorics.Graph.Connectivity.Bridge.Forest
public import TauCeti.Combinatorics.Graph.Connectivity.EdgeConnectivity
public import TauCeti.Combinatorics.Graph.Connectivity.VertexConnectivity
public import TauCeti.Combinatorics.Graph.Connectivity.Whitney
public import TauCeti.Combinatorics.Graph.Regular
public import TauCeti.Combinatorics.Graph.Simple

/-!
# Multigraph Amplification Constructions for Sublinear Approximations

This module formalizes the multigraph amplification constructions for bridgeless, $2$-connected,
and $3$-connected cubic multigraphs from Section 2 of Davide Mattiolo, Giuseppe Mazzuoccolo, and
Vahan Mkrtchyan, *On sublinear approximations for the Petersen coloring conjecture*
(`arXiv:2104.09241v1`), under standard Lean axioms.

Given a cubic multigraph $G$, the paper builds arbitrarily large cubic multigraphs $H$ made of
$t$ (or $2t$) copies of $G$, $G - e$, or $G - v$ while preserving the relevant connectivity class:
1. **Disjoint copies** (`disjointCopies`): $t$ disjoint copies of $G$, preserving looplessness,
   $k$-regularity, and bridgelessness.
2. **Cyclic single-edge join** (`cyclicOneEdgeJoin`): $t$ copies of $G - e_0$ joined in a cycle,
   preserving looplessness, $k$-regularity, $2$-edge-connectivity, and $2$-vertex-connectivity.
3. **Vertex-replacement construction** (`vertexReplacementGraph`): $2t$ copies of $G - v_0$
   connected along the prism base graph on $\mathrm{Fin}\,t \times \mathrm{Bool}$, preserving
   looplessness, $3$-regularity, $3$-edge-connectivity, and $3$-vertex-connectivity for $t \ge 3$.

## Main declarations

* `Papers.arxiv_2104_09241.disjointCopies`: the multigraph consisting of $t$ disjoint copies
  of $G$.
* `Papers.arxiv_2104_09241.cyclicOneEdgeJoin`: the cyclic join of $t$ copies of $G - e_0$.
* `Papers.arxiv_2104_09241.isVertexConnected_two_iff_isEdgeConnected_two`: on a loopless cubic
  multigraph, $2$-vertex-connectivity is equivalent to $2$-edge-connectivity on at least $3$
  vertices.
* `Papers.arxiv_2104_09241.isVertexConnected_three_iff_isEdgeConnected_three`: on a loopless
  cubic multigraph, $3$-vertex-connectivity is equivalent to $3$-edge-connectivity on at least $3$
  vertices.
* `Papers.arxiv_2104_09241.vertexReplacementGraph`: the cubic multigraph obtained by replacing
  each of the $2t$ vertices of the prism graph by a copy of $G - v_0$.

## Source correspondence

* Section 2, proof of Theorem 1 (``): `disjointCopies`,
  `isRegularOfDegree_disjointCopies`, `not_isBridge_disjointCopies`.
* Section 2, proof of Theorem 2 (``): `cyclicOneEdgeJoin`,
  `isRegularOfDegree_cyclicOneEdgeJoin`, `isEdgeConnected_two_cyclicOneEdgeJoin`,
  `isVertexConnected_two_cyclicOneEdgeJoin`.
* Section 2, proof of Theorem 3 (``): `vertexReplacementGraph`,
  `isRegularOfDegree_three_vertexReplacementGraph`,
  `isEdgeConnected_three_vertexReplacementGraph`,
  `isVertexConnected_three_vertexReplacementGraph`.
-/

public section

open Set Finset
open scoped Graph

namespace Papers.arxiv_2104_09241

universe u v

variable {α : Type u} {β : Type v}

/-! ### Part 1: Disjoint copies of a multigraph -/

/-- Transport reachability along vertex and edge maps that preserve links. -/
private theorem reachable_of_map {α₁ β₁ α₂ β₂ : Type*} {G₁ : Graph α₁ β₁} {G₂ : Graph α₂ β₂}
    (fv : α₁ → α₂) (fe : β₁ → β₂) (hV : ∀ ⦃x⦄, x ∈ V(G₁) → fv x ∈ V(G₂))
    (hL : ∀ ⦃e x y⦄, G₁.IsLink e x y → G₂.IsLink (fe e) (fv x) (fv y))
    {x y : α₁} (h : G₁.Reachable x y) : G₂.Reachable (fv x) (fv y) := by
  obtain ⟨hx, ⟨p⟩⟩ := Graph.reachable_def.mp h
  suffices ∀ {a b}, G₁.Walk a b → a ∈ V(G₁) → G₂.Reachable (fv a) (fv b) from this p hx
  intro a b q
  induction q with
  | nil => exact fun ha ↦ Graph.Reachable.refl (hV ha)
  | cons _ he _ ih => exact fun _ ↦ (hL he).reachable.trans (ih he.right_mem)

/-- The multigraph consisting of `t` vertex-disjoint copies of `G`, indexed by `Fin t`. -/
def disjointCopies (t : ℕ) (G : Graph α β) : Graph (Fin t × α) (Fin t × β) where
  vertexSet := {p | p.2 ∈ V(G)}
  IsLink e p q := e.1 = p.1 ∧ p.1 = q.1 ∧ G.IsLink e.2 p.2 q.2
  isLink_symm _ _ := ⟨fun _ _ ⟨h₁, h₂, h₃⟩ ↦ ⟨h₁.trans h₂, h₂.symm, h₃.symm⟩⟩
  eq_or_eq_of_isLink_of_isLink _ _ _ _ _ h h' := by
    have hp := h.1.symm.trans h'.1
    exact (h.2.2.left_eq_or_eq h'.2.2).imp (Prod.ext hp) (Prod.ext (hp.trans h'.2.1))
  left_mem_of_isLink _ _ _ h := h.2.2.left_mem

@[simp, grind =]
theorem mem_vertexSet_disjointCopies {t : ℕ} {G : Graph α β} {p : Fin t × α} :
    p ∈ V(disjointCopies t G) ↔ p.2 ∈ V(G) := Iff.rfl

theorem vertexSet_disjointCopies (t : ℕ) (G : Graph α β) :
    V(disjointCopies t G) = Set.univ ×ˢ V(G) := by ext ⟨i, x⟩; simp

@[simp, grind =]
theorem disjointCopies_isLink {t : ℕ} {G : Graph α β} {e : Fin t × β} {p q : Fin t × α} :
    (disjointCopies t G).IsLink e p q ↔ e.1 = p.1 ∧ p.1 = q.1 ∧ G.IsLink e.2 p.2 q.2 := Iff.rfl

@[simp, grind =]
theorem mem_edgeSet_disjointCopies {t : ℕ} {G : Graph α β} {e : Fin t × β} :
    e ∈ E(disjointCopies t G) ↔ e.2 ∈ E(G) := by
  rcases e with ⟨i, e⟩
  simp only [Graph.edge_mem_iff_exists_isLink, disjointCopies_isLink, Prod.exists]
  exact ⟨fun ⟨_, _, _, _, _, _, h⟩ ↦ ⟨_, _, h⟩, fun ⟨x, y, h⟩ ↦ ⟨i, x, i, y, rfl, rfl, h⟩⟩

theorem edgeSet_disjointCopies (t : ℕ) (G : Graph α β) :
    E(disjointCopies t G) = Set.univ ×ˢ E(G) := by ext ⟨i, e⟩; simp

@[simp, grind =]
theorem disjointCopies_inc {t : ℕ} {G : Graph α β} {e : Fin t × β} {p : Fin t × α} :
    (disjointCopies t G).Inc e p ↔ e.1 = p.1 ∧ G.Inc e.2 p.2 := by
  rcases e with ⟨i, e⟩; rcases p with ⟨j, x⟩
  simp only [Graph.Inc, disjointCopies_isLink, Prod.exists]
  exact ⟨fun ⟨_, _, h₁, _, h₃⟩ ↦ ⟨h₁, _, h₃⟩, fun ⟨h₁, y, h₃⟩ ↦ h₁ ▸ ⟨i, y, rfl, rfl, h₃⟩⟩

/-- The incidence set of `(i, x)` in `disjointCopies t G` is the `i`-th copy of
`G.incidenceSet x`. -/
theorem incidenceSet_disjointCopies (t : ℕ) (G : Graph α β) (i : Fin t) (x : α) :
    (disjointCopies t G).incidenceSet (i, x) = Prod.mk i '' G.incidenceSet x := by
  ext ⟨j, e⟩
  simp only [Graph.mem_incidenceSet, disjointCopies_inc, Set.mem_image, Prod.mk.injEq]
  exact ⟨fun ⟨h₁, h₂⟩ ↦ ⟨e, h₂, h₁.symm, rfl⟩, fun ⟨_, h₂, h₁, rfl⟩ ↦ ⟨h₁.symm, h₂⟩⟩

/-- Disjoint copies of a loopless multigraph form a loopless multigraph. -/
instance instLooplessDisjointCopies (t : ℕ) (G : Graph α β) [G.Loopless] :
    (disjointCopies t G).Loopless where
  not_isLoopAt e p h := by
    rw [← Graph.isLink_self_iff, disjointCopies_isLink] at h
    exact G.not_isLoopAt e.2 p.2 h.2.2

instance instFiniteVertexSetDisjointCopies (t : ℕ) (G : Graph α β) [Finite V(G)] :
    Finite V(disjointCopies t G) := by rw [vertexSet_disjointCopies]; infer_instance

instance instFiniteEdgeSetDisjointCopies (t : ℕ) (G : Graph α β) [Finite E(G)] :
    Finite E(disjointCopies t G) := by rw [edgeSet_disjointCopies]; infer_instance

/-- The number of actual vertices of `disjointCopies t G` is `t * V(G).ncard`. -/
@[simp]
theorem ncard_vertexSet_disjointCopies (t : ℕ) (G : Graph α β) :
    V(disjointCopies t G).ncard = t * V(G).ncard := by
  rw [vertexSet_disjointCopies, Set.ncard_prod, Set.ncard_univ, Nat.card_fin]

/-- The number of actual edges of `disjointCopies t G` is `t * E(G).ncard`. -/
@[simp]
theorem ncard_edgeSet_disjointCopies (t : ℕ) (G : Graph α β) :
    E(disjointCopies t G).ncard = t * E(G).ncard := by
  rw [edgeSet_disjointCopies, Set.ncard_prod, Set.ncard_univ, Nat.card_fin]

/-- Disjoint copies of a `k`-regular multigraph form a `k`-regular multigraph. -/
theorem isRegularOfDegree_disjointCopies {t k : ℕ} {G : Graph α β}
    (hG : G.IsRegularOfDegree k) : (disjointCopies t G).IsRegularOfDegree k := by
  rw [Graph.isRegularOfDegree_def]
  rintro ⟨i, x⟩ hx
  rw [incidenceSet_disjointCopies, (Prod.mk_right_injective i).encard_image]
  exact Graph.isRegularOfDegree_def.mp hG x hx

/-- Disjoint copies of a bridgeless multigraph have no bridges. -/
theorem not_isBridge_disjointCopies {t : ℕ} {G : Graph α β}
    (hG : ∀ e, ¬ G.IsBridge e) (e : Fin t × β) :
    ¬ (disjointCopies t G).IsBridge e := by
  rintro he
  rcases e with ⟨i, e⟩
  obtain ⟨⟨j, x⟩, ⟨l, y⟩, hlink⟩ := Graph.exists_isLink_of_mem_edgeSet he.mem_edgeSet
  obtain ⟨rfl, rfl, hxy⟩ := disjointCopies_isLink.mp hlink
  have hnb := hG e
  rw [hxy.isBridge_iff_not_reachable_deleteEdges, not_not] at hnb
  refine he.not_reachable_deleteEdges hlink
    (reachable_of_map (Prod.mk i) (Prod.mk i) (fun _ hz ↦ hz) ?_ hnb)
  intro f a b hf
  rw [Graph.deleteEdges_isLink] at hf ⊢
  exact ⟨⟨rfl, rfl, hf.1⟩, fun h ↦ hf.2 (congrArg Prod.snd h)⟩

/-! ### Cyclic index arithmetic on `Fin t` -/

/-- The next index `(i + 1) mod t` in `Fin t`. -/
def cyclicNext (t : ℕ) [NeZero t] (i : Fin t) : Fin t :=
  ⟨(i.1 + 1) % t, Nat.mod_lt _ (NeZero.pos t)⟩

/-- The previous index `(i + t - 1) mod t` in `Fin t`. -/
def cyclicPrev (t : ℕ) [NeZero t] (i : Fin t) : Fin t :=
  ⟨(i.1 + t - 1) % t, Nat.mod_lt _ (NeZero.pos t)⟩

@[simp]
theorem cyclicNext_cyclicPrev (t : ℕ) [NeZero t] (i : Fin t) :
    cyclicNext t (cyclicPrev t i) = i := by
  ext; dsimp [cyclicNext, cyclicPrev]
  have h1 : i.1 + t - 1 = i.1 + (t - 1) := by omega
  have h2 : i.1 + (t - 1) + 1 = i.1 + t := by have := NeZero.pos t; omega
  rw [h1, Nat.mod_add_mod, h2, Nat.add_mod_right, Nat.mod_eq_of_lt i.2]

@[simp]
theorem cyclicPrev_cyclicNext (t : ℕ) [NeZero t] (i : Fin t) :
    cyclicPrev t (cyclicNext t i) = i := by
  ext; dsimp [cyclicNext, cyclicPrev]
  have h1 : (i.1 + 1) % t + t - 1 = (i.1 + 1) % t + (t - 1) := by have := NeZero.pos t; omega
  have h2 : i.1 + 1 + (t - 1) = i.1 + t := by have := NeZero.pos t; omega
  rw [h1, Nat.mod_add_mod, h2, Nat.add_mod_right, Nat.mod_eq_of_lt i.2]

theorem cyclicNext_injective (t : ℕ) [NeZero t] : Function.Injective (cyclicNext t) :=
  Function.LeftInverse.injective (cyclicPrev_cyclicNext t)

theorem cyclicPrev_injective (t : ℕ) [NeZero t] : Function.Injective (cyclicPrev t) :=
  Function.LeftInverse.injective (cyclicNext_cyclicPrev t)

theorem cyclicNext_eq_iff (t : ℕ) [NeZero t] {i j : Fin t} :
    cyclicNext t i = j ↔ i = cyclicPrev t j :=
  ⟨fun h ↦ by rw [← h, cyclicPrev_cyclicNext], fun h ↦ by rw [h, cyclicNext_cyclicPrev]⟩

theorem cyclicNext_ne_self {t : ℕ} [NeZero t] (ht : 2 ≤ t) (i : Fin t) :
    cyclicNext t i ≠ i := by
  intro h
  have hval : (i.1 + 1) % t = i.1 := congrArg Fin.val h
  by_cases hi : i.1 + 1 < t
  · rw [Nat.mod_eq_of_lt hi] at hval; omega
  · have hit : i.1 + 1 = t := by omega
    rw [hit, Nat.mod_self] at hval; omega

theorem cyclicPrev_ne_self {t : ℕ} [NeZero t] (ht : 2 ≤ t) (i : Fin t) :
    cyclicPrev t i ≠ i := fun h ↦
  cyclicNext_ne_self ht (cyclicPrev t i) (by rw [cyclicNext_cyclicPrev, h])

/-- Iterating `cyclicNext t` `k` times from `i`. -/
def cyclicShift (t : ℕ) [NeZero t] (i : Fin t) : ℕ → Fin t
  | 0 => i
  | k + 1 => cyclicNext t (cyclicShift t i k)

@[simp]
theorem cyclicShift_zero (t : ℕ) [NeZero t] (i : Fin t) : cyclicShift t i 0 = i := by rfl

@[simp]
theorem cyclicShift_succ (t : ℕ) [NeZero t] (i : Fin t) (k : ℕ) :
    cyclicShift t i (k + 1) = cyclicNext t (cyclicShift t i k) := by rfl

theorem val_cyclicShift (t : ℕ) [NeZero t] (i : Fin t) (k : ℕ) :
    (cyclicShift t i k).1 = (i.1 + k) % t := by
  induction k with
  | zero => simp [Nat.mod_eq_of_lt i.2]
  | succ k ih => dsimp [cyclicShift, cyclicNext]; rw [ih, Nat.mod_add_mod, Nat.add_assoc]

/-- Every index `j : Fin t` is reached from `i : Fin t` in `< t` steps of `cyclicNext t`. -/
theorem exists_cyclicShift_lt (t : ℕ) [NeZero t] (i j : Fin t) :
    ∃ k < t, cyclicShift t i k = j := by
  refine ⟨(j.1 + t - i.1) % t, Nat.mod_lt _ (NeZero.pos t), ?_⟩
  ext; rw [val_cyclicShift, Nat.add_mod_mod]
  have h1 : i.1 + (j.1 + t - i.1) = j.1 + t := by omega
  rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt j.2]

/-- If `m + 1 < t`, `cyclicShift t (cyclicNext t i₀) m` does not equal `i₀`. -/
theorem cyclicShift_cyclicNext_ne {t : ℕ} [NeZero t] (i₀ : Fin t) {m : ℕ} (hm : m + 1 < t) :
    cyclicShift t (cyclicNext t i₀) m ≠ i₀ := by
  intro h
  have hval := congrArg Fin.val h
  rw [val_cyclicShift] at hval; dsimp [cyclicNext] at hval; rw [Nat.mod_add_mod] at hval
  by_cases hlt : i₀.1 + 1 + m < t
  · rw [Nat.mod_eq_of_lt hlt] at hval; omega
  · have hlt2 : i₀.1 + 1 + m - t < t := by omega
    have heq : i₀.1 + 1 + m = (i₀.1 + 1 + m - t) + t := by omega
    rw [heq, Nat.add_mod_right, Nat.mod_eq_of_lt hlt2] at hval; omega

/-! ### Part 2: Cyclic join of `t` copies of `G - e₀` -/

/-- The multigraph obtained by taking `t` disjoint copies of `G - e₀` (where `G.IsLink e₀ u v`)
and joining `(i, v)` to `(cyclicNext t i, u)` for each `i : Fin t`. -/
def cyclicOneEdgeJoin (t : ℕ) [NeZero t] (G : Graph α β) (e₀ : β) (u v : α)
    (hlink : G.IsLink e₀ u v) : Graph (Fin t × α) ((Fin t × β) ⊕ Fin t) where
  vertexSet := {p | p.2 ∈ V(G)}
  IsLink e p q := match e with
    | .inl ie => ie.2 ≠ e₀ ∧ ie.1 = p.1 ∧ p.1 = q.1 ∧ G.IsLink ie.2 p.2 q.2
    | .inr i => (p = (i, v) ∧ q = (cyclicNext t i, u)) ∨ (p = (cyclicNext t i, u) ∧ q = (i, v))
  isLink_symm e _ := ⟨fun _ _ h ↦ by
    cases e with
    | inl _ => exact ⟨h.1, h.2.1.trans h.2.2.1, h.2.2.1.symm, h.2.2.2.symm⟩
    | inr _ => exact h.symm.imp And.symm And.symm⟩
  eq_or_eq_of_isLink_of_isLink e _ _ _ _ h h' := by
    cases e with
    | inl _ =>
      have hp := h.2.1.symm.trans h'.2.1
      exact (h.2.2.2.left_eq_or_eq h'.2.2.2).imp (Prod.ext hp) (Prod.ext (hp.trans h'.2.2.1))
    | inr _ =>
      rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases h' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp
  left_mem_of_isLink e _ _ h := by
    cases e with
    | inl _ => exact h.2.2.2.left_mem
    | inr _ => rcases h with ⟨rfl, -⟩ | ⟨rfl, -⟩; exacts [hlink.right_mem, hlink.left_mem]

@[simp, grind =]
theorem mem_vertexSet_cyclicOneEdgeJoin {t : ℕ} [NeZero t] {G : Graph α β} {e₀ : β} {u v : α}
    {hlink : G.IsLink e₀ u v} {p : Fin t × α} :
    p ∈ V(cyclicOneEdgeJoin t G e₀ u v hlink) ↔ p.2 ∈ V(G) := Iff.rfl

theorem vertexSet_cyclicOneEdgeJoin (t : ℕ) [NeZero t] (G : Graph α β) (e₀ : β) (u v : α)
    (hlink : G.IsLink e₀ u v) :
    V(cyclicOneEdgeJoin t G e₀ u v hlink) = Set.univ ×ˢ V(G) := by ext ⟨i, x⟩; simp

@[simp, grind =]
theorem cyclicOneEdgeJoin_isLink_inl {t : ℕ} [NeZero t] {G : Graph α β} {e₀ : β} {u v : α}
    {hlink : G.IsLink e₀ u v} {ie : Fin t × β} {p q : Fin t × α} :
    (cyclicOneEdgeJoin t G e₀ u v hlink).IsLink (.inl ie) p q ↔
      ie.2 ≠ e₀ ∧ ie.1 = p.1 ∧ p.1 = q.1 ∧ G.IsLink ie.2 p.2 q.2 := Iff.rfl

@[simp, grind =]
theorem cyclicOneEdgeJoin_isLink_inr {t : ℕ} [NeZero t] {G : Graph α β} {e₀ : β} {u v : α}
    {hlink : G.IsLink e₀ u v} {i : Fin t} {p q : Fin t × α} :
    (cyclicOneEdgeJoin t G e₀ u v hlink).IsLink (.inr i) p q ↔
      (p = (i, v) ∧ q = (cyclicNext t i, u)) ∨ (p = (cyclicNext t i, u) ∧ q = (i, v)) := Iff.rfl

/-- The cyclic one-edge join of a loopless multigraph is loopless. -/
instance instLooplessCyclicOneEdgeJoin (t : ℕ) [NeZero t] (G : Graph α β) [G.Loopless]
    (e₀ : β) (u v : α) (hlink : G.IsLink e₀ u v) :
    (cyclicOneEdgeJoin t G e₀ u v hlink).Loopless where
  not_isLoopAt e p h := by
    rw [← Graph.isLink_self_iff] at h
    cases e with
    | inl ie => exact G.not_isLoopAt ie.2 p.2 h.2.2.2
    | inr _ =>
      rcases h with ⟨rfl, hq⟩ | ⟨rfl, hq⟩
      · exact hlink.ne (Prod.mk.inj hq).2.symm
      · exact hlink.ne (Prod.mk.inj hq).2

instance instFiniteVertexSetCyclicOneEdgeJoin (t : ℕ) [NeZero t] (G : Graph α β) [Finite V(G)]
    (e₀ : β) (u v : α) (hlink : G.IsLink e₀ u v) :
    Finite V(cyclicOneEdgeJoin t G e₀ u v hlink) := by
  rw [vertexSet_cyclicOneEdgeJoin]; infer_instance

/-- The number of actual vertices of `cyclicOneEdgeJoin` is `t * V(G).ncard`. -/
@[simp]
theorem ncard_vertexSet_cyclicOneEdgeJoin (t : ℕ) [NeZero t] (G : Graph α β)
    (e₀ : β) (u v : α) (hlink : G.IsLink e₀ u v) :
    V(cyclicOneEdgeJoin t G e₀ u v hlink).ncard = t * V(G).ncard := by
  rw [vertexSet_cyclicOneEdgeJoin, Set.ncard_prod, Set.ncard_univ, Nat.card_fin]

@[simp, grind =]
theorem cyclicOneEdgeJoin_inc_inl {t : ℕ} [NeZero t] {G : Graph α β} {e₀ : β} {u v : α}
    {hlink : G.IsLink e₀ u v} {ie : Fin t × β} {p : Fin t × α} :
    (cyclicOneEdgeJoin t G e₀ u v hlink).Inc (.inl ie) p ↔
      ie.2 ≠ e₀ ∧ ie.1 = p.1 ∧ G.Inc ie.2 p.2 := by
  rcases ie with ⟨i, e⟩; rcases p with ⟨j, x⟩
  simp only [Graph.Inc, cyclicOneEdgeJoin_isLink_inl, Prod.exists]
  exact ⟨fun ⟨_, y, hne, h1, _, h⟩ ↦ ⟨hne, h1, y, h⟩,
    fun ⟨hne, h1, y, h⟩ ↦ h1 ▸ ⟨i, y, hne, rfl, rfl, h⟩⟩

@[simp, grind =]
theorem cyclicOneEdgeJoin_inc_inr {t : ℕ} [NeZero t] {G : Graph α β} {e₀ : β} {u v : α}
    {hlink : G.IsLink e₀ u v} {j : Fin t} {p : Fin t × α} :
    (cyclicOneEdgeJoin t G e₀ u v hlink).Inc (.inr j) p ↔
      p = (j, v) ∨ p = (cyclicNext t j, u) := by
  simp only [Graph.Inc, cyclicOneEdgeJoin_isLink_inr]
  refine ⟨fun ⟨_, h⟩ ↦ h.imp And.left And.left, ?_⟩
  rintro (rfl | rfl)
  · exact ⟨(cyclicNext t j, u), .inl ⟨rfl, rfl⟩⟩
  · exact ⟨(j, v), .inr ⟨rfl, rfl⟩⟩

/-- Adding one outside element after removing one inside element preserves `encard` under an
injective map. -/
private theorem encard_insert_image_sdiff {γ δ : Type*} {f : γ → δ} (hf : Function.Injective f)
    {S : Set γ} {e₀ : γ} (he₀ : e₀ ∈ S) {d : δ} (hd : ∀ e, f e ≠ d) :
    (insert d (f '' (S \ {e₀}))).encard = S.encard := by
  have hnot : d ∉ f '' (S \ {e₀}) := by rintro ⟨e, -, h⟩; exact hd e h
  rw [Set.encard_insert_of_notMem hnot, hf.encard_image, Set.encard_sdiff_singleton_add_one he₀]

/-- Each vertex `(i, x)` in `cyclicOneEdgeJoin` has the same incidence cardinal as `x` in `G`. -/
theorem encard_incidenceSet_cyclicOneEdgeJoin (t : ℕ) [NeZero t] (G : Graph α β) [G.Loopless]
    (e₀ : β) (u v : α) (hlink : G.IsLink e₀ u v) (i : Fin t) (x : α) :
    ((cyclicOneEdgeJoin t G e₀ u v hlink).incidenceSet (i, x)).encard =
      (G.incidenceSet x).encard := by
  let f : β → (Fin t × β) ⊕ Fin t := fun e ↦ .inl (i, e)
  have hf : Function.Injective f := fun _ _ h ↦ (Prod.mk.inj (Sum.inl.inj h)).2
  have hinl (je : Fin t × β) :
      (.inl je : (Fin t × β) ⊕ Fin t) ∈
          (cyclicOneEdgeJoin t G e₀ u v hlink).incidenceSet (i, x) ↔
        .inl je ∈ f '' (G.incidenceSet x \ {e₀}) := by
    rcases je with ⟨j, e⟩
    simp only [Graph.mem_incidenceSet, cyclicOneEdgeJoin_inc_inl, Set.mem_image, Set.mem_sdiff,
      Set.mem_singleton_iff, Sum.inl.injEq, Prod.mk.injEq, f]
    refine ⟨fun ⟨hne, hj, hinc⟩ ↦ ⟨e, ⟨hinc, hne⟩, hj.symm, rfl⟩, ?_⟩
    rintro ⟨_, ⟨hinc, hne⟩, rfl, rfl⟩; exact ⟨hne, rfl, hinc⟩
  have huv : u ≠ v := hlink.ne
  by_cases hxu : x = u
  · subst hxu
    have hset : (cyclicOneEdgeJoin t G e₀ x v hlink).incidenceSet (i, x) =
        insert (.inr (cyclicPrev t i)) (f '' (G.incidenceSet x \ {e₀})) := by
      ext (je | j)
      · simpa only [Set.mem_insert_iff, reduceCtorEq, false_or] using hinl je
      · simp only [Graph.mem_incidenceSet, cyclicOneEdgeJoin_inc_inr, Prod.mk.injEq, huv,
          and_false, and_true, false_or, Set.mem_insert_iff, Sum.inr.injEq, Set.mem_image,
          reduceCtorEq, exists_false, or_false, f]
        rw [eq_comm, cyclicNext_eq_iff, eq_comm]
    rw [hset, encard_insert_image_sdiff hf hlink.inc_left (fun _ ↦ Sum.inl_ne_inr)]
  · by_cases hxv : x = v
    · subst hxv
      have hset : (cyclicOneEdgeJoin t G e₀ u x hlink).incidenceSet (i, x) =
          insert (.inr i) (f '' (G.incidenceSet x \ {e₀})) := by
        ext (je | j)
        · simpa only [Set.mem_insert_iff, reduceCtorEq, false_or] using hinl je
        · simp only [Graph.mem_incidenceSet, cyclicOneEdgeJoin_inc_inr, Prod.mk.injEq, hxu,
            and_false, and_true, or_false, Set.mem_insert_iff, Sum.inr.injEq, Set.mem_image,
            reduceCtorEq, exists_false, f]
          exact eq_comm
      rw [hset, encard_insert_image_sdiff hf hlink.inc_right (fun _ ↦ Sum.inl_ne_inr)]
    · have he₀ : e₀ ∉ G.incidenceSet x := by
        rintro ⟨y, hy⟩; rcases hy.left_eq_or_eq hlink with rfl | rfl <;> tauto
      have hset : (cyclicOneEdgeJoin t G e₀ u v hlink).incidenceSet (i, x) =
          f '' G.incidenceSet x := by
        ext (je | j)
        · rw [hinl, Set.sdiff_singleton_eq_self he₀]
        · simp [Graph.mem_incidenceSet, cyclicOneEdgeJoin_inc_inr, hxu, hxv, f]
      rw [hset, hf.encard_image]

/-- The cyclic one-edge join of a loopless `k`-regular multigraph is `k`-regular. -/
theorem isRegularOfDegree_cyclicOneEdgeJoin {t k : ℕ} [NeZero t] {G : Graph α β} [G.Loopless]
    {e₀ : β} {u v : α} {hlink : G.IsLink e₀ u v} (hG : G.IsRegularOfDegree k) :
    (cyclicOneEdgeJoin t G e₀ u v hlink).IsRegularOfDegree k := by
  rw [Graph.isRegularOfDegree_def]
  rintro ⟨i, x⟩ hx
  rw [encard_incidenceSet_cyclicOneEdgeJoin]
  exact Graph.isRegularOfDegree_def.mp hG x hx

/-- Any walk in `G - {e₀}` avoiding `F₀` lifts to reachability in copy `i` of
`cyclicOneEdgeJoin`. -/
private theorem reachable_copy_cyclicOneEdgeJoin {t : ℕ} [NeZero t] {G : Graph α β} {e₀ : β}
    {u v : α} (hlink : G.IsLink e₀ u v) (i : Fin t) {x y : α}
    {F₀ : Set β} (hxy : (G.deleteEdges (insert e₀ F₀)).Reachable x y)
    {F : Set ((Fin t × β) ⊕ Fin t)} (hF : ∀ e ∈ E(G), .inl (i, e) ∈ F → e ∈ F₀) :
    ((cyclicOneEdgeJoin t G e₀ u v hlink).deleteEdges F).Reachable (i, x) (i, y) := by
  refine reachable_of_map (Prod.mk i) (fun e ↦ .inl (i, e)) (fun _ hz ↦ hz) ?_ hxy
  intro e a b he
  rw [Graph.deleteEdges_isLink, Set.mem_insert_iff, not_or] at he
  rw [Graph.deleteEdges_isLink, cyclicOneEdgeJoin_isLink_inl]
  exact ⟨⟨he.2.1, rfl, rfl, he.1⟩, fun hf ↦ he.2.2 (hF e he.1.edge_mem hf)⟩

/-- Stepping through `m` consecutive copies of `cyclicOneEdgeJoin` when their internal edges and
connecting edges are not in `F`. -/
private theorem reachable_cyclicShift_cyclicOneEdgeJoin {t : ℕ} [NeZero t] {G : Graph α β}
    {e₀ : β} {u v : α} (hlink : G.IsLink e₀ u v) (hG : G.IsEdgeConnected 2)
    {F : Set ((Fin t × β) ⊕ Fin t)} (i₀ : Fin t) :
    ∀ (m : ℕ),
      (∀ k ≤ m, ∀ e ∈ E(G), .inl (cyclicShift t i₀ k, e) ∉ F) →
      (∀ k < m, .inr (cyclicShift t i₀ k) ∉ F) →
      ∀ {x y : α}, x ∈ V(G) → y ∈ V(G) →
        ((cyclicOneEdgeJoin t G e₀ u v hlink).deleteEdges F).Reachable
          (i₀, x) (cyclicShift t i₀ m, y)
  | 0, hint, _, _, _, hx, hy =>
    reachable_copy_cyclicOneEdgeJoin hlink i₀ (F₀ := ∅)
      (Graph.isEdgeReachable_def.mp (hG.isEdgeReachable hx hy) (by simp))
      fun e he hf ↦ (hint 0 le_rfl e he hf).elim
  | m + 1, hint, hconn, _, _, hx, hy =>
    (reachable_cyclicShift_cyclicOneEdgeJoin hlink hG i₀ m
      (fun k hk ↦ hint k (Nat.le_succ_of_le hk))
      (fun k hk ↦ hconn k (Nat.lt_succ_of_lt hk)) hx hlink.right_mem).trans
      ((Graph.IsLink.reachable (e := .inr (cyclicShift t i₀ m))
        ((Graph.deleteEdges_isLink ..).mpr ⟨Or.inl ⟨rfl, rfl⟩, hconn m (Nat.lt_succ_self m)⟩)).trans
        (reachable_copy_cyclicOneEdgeJoin hlink (cyclicShift t i₀ (m + 1)) (F₀ := ∅)
          (Graph.isEdgeReachable_def.mp (hG.isEdgeReachable hlink.left_mem hy) (by simp))
          fun e he hf ↦ (hint (m + 1) le_rfl e he hf).elim))

/-- If `G` is `2`-edge-connected, then `cyclicOneEdgeJoin t G e₀ u v hlink` is
`2`-edge-connected. -/
theorem isEdgeConnected_two_cyclicOneEdgeJoin {t : ℕ} [NeZero t] {G : Graph α β}
    {e₀ : β} {u v : α} (hlink : G.IsLink e₀ u v) (hG : G.IsEdgeConnected 2) :
    (cyclicOneEdgeJoin t G e₀ u v hlink).IsEdgeConnected 2 := by
  let H := cyclicOneEdgeJoin t G e₀ u v hlink
  have hVne : V(H).Nonempty := ⟨(0, u), hlink.left_mem⟩
  rw [Graph.isEdgeConnected_iff_forall_connected hVne]
  have hsingle (f : (Fin t × β) ⊕ Fin t) : (H.deleteEdges {f}).Connected := by
    cases f with
    | inr j₀ =>
      have hbase (j : Fin t) {y : α} (hy : y ∈ V(G)) :
          (H.deleteEdges {.inr j₀}).Reachable (cyclicNext t j₀, u) (j, y) := by
        obtain ⟨m, hm, rfl⟩ := exists_cyclicShift_lt t (cyclicNext t j₀) j
        refine reachable_cyclicShift_cyclicOneEdgeJoin hlink hG (cyclicNext t j₀) m
          (fun _ _ _ _ hf ↦ Sum.inl_ne_inr hf) (fun k hk hf ↦ ?_) hlink.left_mem hy
        exact cyclicShift_cyclicNext_ne j₀ (by omega)
          (Sum.inr.inj (Set.mem_singleton_iff.mp hf))
      rw [Graph.connected_iff_forall_reachable]
      exact ⟨hVne, fun ⟨i, x⟩ ⟨j, y⟩ hx hy ↦ (hbase i hx).symm.trans (hbase j hy)⟩
    | inl ie =>
      rcases ie with ⟨i₀, e₁⟩
      have hne_i₀ {j : Fin t} (hj : j ≠ i₀) {y : α} (hy : y ∈ V(G)) :
          (H.deleteEdges {.inl (i₀, e₁)}).Reachable (i₀, v) (j, y) := by
        obtain ⟨m, hm, hm_eq⟩ := exists_cyclicShift_lt t (cyclicNext t i₀) j
        refine (Graph.IsLink.reachable (e := .inr i₀)
          ((Graph.deleteEdges_isLink ..).mpr ⟨Or.inl ⟨rfl, rfl⟩, by simp⟩)).trans ?_
        rw [← hm_eq]
        refine reachable_cyclicShift_cyclicOneEdgeJoin hlink hG (cyclicNext t i₀) m
          (fun k hk _ _ hf ↦ ?_) (fun _ _ hf ↦ Sum.inr_ne_inl hf) hlink.left_mem hy
        have hki₀ : cyclicShift t (cyclicNext t i₀) k = i₀ :=
          (Prod.mk.inj (Sum.inl.inj (Set.mem_singleton_iff.mp hf))).1
        by_cases hkm : k + 1 < t
        · exact cyclicShift_cyclicNext_ne i₀ hkm hki₀
        · have hkeq : k = m := by omega
          subst hkeq; exact hj (hm_eq.symm.trans hki₀)
      have hvu : (H.deleteEdges {.inl (i₀, e₁)}).Reachable (i₀, v) (i₀, u) := by
        by_cases ht : t = 1
        · have hnext : cyclicNext t i₀ = i₀ := by
            ext; have hi₀ : i₀.1 = 0 := by have := i₀.2; omega
            dsimp [cyclicNext]; rw [hi₀]; exact Nat.mod_eq_zero_of_dvd ⟨1, by omega⟩
          exact Graph.IsLink.reachable (e := .inr i₀)
            ((Graph.deleteEdges_isLink ..).mpr ⟨Or.inl ⟨rfl, by rw [hnext]⟩, by simp⟩)
        · have ht2 : 2 ≤ t := by have := NeZero.pos t; omega
          exact (hne_i₀ (cyclicPrev_ne_self ht2 i₀) hlink.right_mem).trans
            (Graph.IsLink.reachable (e := .inr (cyclicPrev t i₀))
              ((Graph.deleteEdges_isLink ..).mpr ⟨Or.inl ⟨rfl, by simp⟩, by simp⟩))
      have hall (j : Fin t) {y : α} (hy : y ∈ V(G)) :
          (H.deleteEdges {.inl (i₀, e₁)}).Reachable (i₀, u) (j, y) := by
        by_cases hj : j = i₀
        · subst hj
          by_cases he : e₁ = e₀
          · subst he
            exact reachable_copy_cyclicOneEdgeJoin hlink j (F₀ := {e₁})
              (Graph.isEdgeReachable_def.mp (hG.isEdgeReachable hlink.left_mem hy) (by simp))
              fun _ _ hf ↦ by
                simpa using (Prod.mk.inj (Sum.inl.inj (Set.mem_singleton_iff.mp hf))).2
          · have hlink' : (G.deleteEdges {e₁}).IsLink e₀ u v :=
              (Graph.deleteEdges_isLink ..).mpr ⟨hlink, Ne.symm he⟩
            have hreach : (G.deleteEdges {e₁}).Reachable u y :=
              Graph.isEdgeReachable_def.mp (hG.isEdgeReachable hlink.left_mem hy) (by simp)
            rcases hlink'.reachable_iff_reachable_deleteEdges_or.mp hreach with h1 | h2
            · rw [Graph.deleteEdges_deleteEdges, Set.union_comm, Set.singleton_union] at h1
              exact reachable_copy_cyclicOneEdgeJoin hlink j h1 fun _ _ hf ↦ by
                simpa using (Prod.mk.inj (Sum.inl.inj (Set.mem_singleton_iff.mp hf))).2
            · rw [Graph.deleteEdges_deleteEdges, Set.union_comm, Set.singleton_union] at h2
              exact hvu.symm.trans (reachable_copy_cyclicOneEdgeJoin hlink j h2 fun _ _ hf ↦ by
                simpa using (Prod.mk.inj (Sum.inl.inj (Set.mem_singleton_iff.mp hf))).2)
        · exact hvu.symm.trans (hne_i₀ hj hy)
      rw [Graph.connected_iff_forall_reachable]
      exact ⟨hVne, fun ⟨i, x⟩ ⟨j, y⟩ hx hy ↦ (hall i hx).symm.trans (hall j hy)⟩
  intro F hF
  obtain rfl | ⟨f, rfl⟩ := Set.encard_le_one_iff_eq.mp (ENat.lt_two_iff.mp hF)
  · have hconn := hsingle (.inr 0)
    rw [Graph.connected_iff_forall_reachable] at hconn ⊢
    exact ⟨hVne, fun x y hx hy ↦
      (hconn.2 hx hy).mono (H.deleteEdges_anti_right (Set.empty_subset _))⟩
  · exact hsingle f

/-! ### Edge connectivity and vertex connectivity on loopless cubic multigraphs -/

/-- Every edge crossing the reachable set of `x₀` in `G.deleteVerts X` links a vertex in that
reachable set to a vertex in `X ∩ V(G)`. -/
private theorem isLink_of_mem_edgeCut_reachable_deleteVerts {G : Graph α β} {X : Set α}
    {x₀ : α} {f : β}
    (hf : f ∈ G.edgeCut {z | (G.deleteVerts X).Reachable x₀ z}) :
    ∃ a ∈ {z | (G.deleteVerts X).Reachable x₀ z}, ∃ w ∈ X ∩ V(G), G.IsLink f a w := by
  obtain ⟨a, b, hab, ha, hb⟩ := Graph.mem_edgeCut_iff.mp hf
  have haX : a ∉ X := ((Graph.vertexSet_deleteVerts G X) ▸ ha.right_mem).2
  have hbX : b ∈ X := by
    by_contra hbX
    exact hb (ha.trans (Graph.IsLink.reachable ((Graph.deleteVerts_isLink ..).mpr ⟨hab, haX, hbX⟩)))
  exact ⟨a, ha, b, ⟨hbX, hab.right_mem⟩, hab⟩

/-- If `x₀` and `y₀` are separated in `G.deleteVerts X`, their reachable sets in `G.deleteVerts X`
have disjoint edge cuts in `G`. -/
private theorem disjoint_edgeCut_reachable_deleteVerts {G : Graph α β} {X : Set α} {x₀ y₀ : α}
    (hsep : ¬ (G.deleteVerts X).Reachable x₀ y₀) :
    Disjoint (G.edgeCut {z | (G.deleteVerts X).Reachable x₀ z})
      (G.edgeCut {z | (G.deleteVerts X).Reachable y₀ z}) := by
  rw [Set.disjoint_left]
  intro e heA heB
  obtain ⟨a, ha, w₁, _, hab₁⟩ := isLink_of_mem_edgeCut_reachable_deleteVerts heA
  obtain ⟨b, hb, w₂, hw₂, hab₂⟩ := isLink_of_mem_edgeCut_reachable_deleteVerts heB
  rcases hab₁.eq_and_eq_or_eq_and_eq hab₂ with ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact hsep (ha.trans hb.symm)
  · exact ((Graph.vertexSet_deleteVerts G X) ▸ ha.right_mem).2 hw₂.1

/-- On a cubic multigraph with at least `3` vertices, `2`-edge-connectivity implies
`2`-vertex-connectivity. -/
theorem isVertexConnected_two_of_isEdgeConnected_two {G : Graph α β}
    (hreg : G.IsRegularOfDegree 3) (hcard : 3 ≤ ENat.card V(G)) (hec : G.IsEdgeConnected 2) :
    G.IsVertexConnected 2 := by
  refine SimpleGraph.isVertexConnected_def.mpr
    ⟨by norm_num; exact hcard, fun s t ↦ Graph.isVertexReachable_iff.mpr fun X hX hs ht ↦ ?_⟩
  by_contra hsep
  set A := {z | (G.deleteVerts X).Reachable (s : α) z}
  set B := {z | (G.deleteVerts X).Reachable (t : α) z}
  have hsA : (s : α) ∈ A := Graph.Reachable.refl (by simp [s.2, hs])
  have htB : (t : α) ∈ B := Graph.Reachable.refl (by simp [t.2, ht])
  have hcutA : 2 ≤ (G.edgeCut A).encard := by
    by_contra! hlt
    exact G.not_reachable_deleteEdges_edgeCut hsA hsep
      (Graph.isEdgeReachable_def.mp (hec.isEdgeReachable s.2 t.2) hlt)
  have hcutB : 2 ≤ (G.edgeCut B).encard := by
    by_contra! hlt
    exact G.not_reachable_deleteEdges_edgeCut htB (fun h ↦ hsep h.symm)
      (Graph.isEdgeReachable_def.mp (hec.isEdgeReachable t.2 s.2) hlt)
  obtain ⟨e₀, he₀⟩ := Set.encard_pos.mp (lt_of_lt_of_le (by decide) hcutA)
  obtain ⟨_, -, w, ⟨hwX, hwV⟩, -⟩ := isLink_of_mem_edgeCut_reachable_deleteVerts he₀
  have hXsub : X.Subsingleton := Set.encard_le_one_iff_subsingleton.mp (ENat.lt_two_iff.mp hX)
  have hsub {u : α} : G.edgeCut {z | (G.deleteVerts X).Reachable u z} ⊆ G.incidenceSet w := by
    intro e he
    obtain ⟨_, -, w', ⟨hw'X, -⟩, hlink⟩ := isLink_of_mem_edgeCut_reachable_deleteVerts he
    exact (hXsub hw'X hwX ▸ hlink).inc_right
  have hle : (G.edgeCut A).encard + (G.edgeCut B).encard ≤ 3 := by
    rw [← Set.encard_union_eq (disjoint_edgeCut_reachable_deleteVerts hsep)]
    exact (Set.encard_le_encard (Set.union_subset hsub hsub)).trans
      (Graph.isRegularOfDegree_def.mp hreg w hwV).le
  exact absurd ((add_le_add hcutA hcutB).trans hle) (by decide)

/-- On a cubic multigraph, `2`-vertex-connectivity is equivalent to having at least `3`
vertices and being `2`-edge-connected. -/
theorem isVertexConnected_two_iff_isEdgeConnected_two {G : Graph α β}
    (hreg : G.IsRegularOfDegree 3) :
    G.IsVertexConnected 2 ↔ 3 ≤ ENat.card V(G) ∧ G.IsEdgeConnected 2 :=
  ⟨fun h ↦ ⟨by have hc := h.add_one_le_card; norm_num at hc; exact hc, h.isEdgeConnected⟩,
    fun ⟨hcard, hec⟩ ↦ isVertexConnected_two_of_isEdgeConnected_two hreg hcard hec⟩

/-- On a finite cubic multigraph, `2`-vertex-connectivity is equivalent to having more
than `2` vertices and being `2`-edge-connected. -/
theorem isVertexConnected_two_iff_ncard_and_isEdgeConnected_two {G : Graph α β}
    [Finite V(G)] (hreg : G.IsRegularOfDegree 3) :
    G.IsVertexConnected 2 ↔ 2 < V(G).ncard ∧ G.IsEdgeConnected 2 := by
  rw [isVertexConnected_two_iff_isEdgeConnected_two hreg, ENat.card_eq_coe_natCard,
    Nat.card_coe_set_eq]
  refine and_congr_left' ?_
  rw [← Nat.cast_ofNat, Nat.cast_le]
  omega

/-- If `G` is a loopless `2`-vertex-connected cubic multigraph, then
`cyclicOneEdgeJoin t G e₀ u v hlink` is `2`-vertex-connected for every `t ≥ 1`. -/
theorem isVertexConnected_two_cyclicOneEdgeJoin {t : ℕ} [NeZero t] {G : Graph α β} [G.Loopless]
    (hreg : G.IsRegularOfDegree 3) {e₀ : β} {u v : α} (hlink : G.IsLink e₀ u v)
    (hG : G.IsVertexConnected 2) :
    (cyclicOneEdgeJoin t G e₀ u v hlink).IsVertexConnected 2 := by
  rw [isVertexConnected_two_iff_isEdgeConnected_two hreg] at hG
  rw [isVertexConnected_two_iff_isEdgeConnected_two (isRegularOfDegree_cyclicOneEdgeJoin hreg)]
  refine ⟨?_, isEdgeConnected_two_cyclicOneEdgeJoin hlink hG.2⟩
  have hinj : Function.Injective (fun x : V(G) ↦
      (⟨(0, x.1), x.2⟩ : V(cyclicOneEdgeJoin t G e₀ u v hlink))) :=
    fun _ _ h ↦ Subtype.ext (Prod.mk.inj (Subtype.mk.inj h)).2
  exact hG.1.trans (ENat.card_le_card_of_injective hinj)

/-- In a `k`-regular multigraph, every vertex `x` has finite incidence set of `ncard ≤ k`. -/
private theorem finite_and_ncard_incidenceSet_le {G : Graph α β} {k : ℕ}
    (hreg : G.IsRegularOfDegree k) (x : α) :
    (G.incidenceSet x).Finite ∧ (G.incidenceSet x).ncard ≤ k := by
  by_cases hx : x ∈ V(G)
  · have h := Graph.isRegularOfDegree_def.mp hreg x hx
    have hfin : (G.incidenceSet x).Finite := Set.encard_lt_top_iff.mp (h ▸ ENat.natCast_lt_top k)
    exact ⟨hfin, by rw [← ENat.natCast_le_natCast, hfin.cast_ncard_eq, h]⟩
  · have hemp : G.incidenceSet x = ∅ :=
      Set.eq_empty_iff_forall_notMem.mpr fun _ hinc ↦ hx hinc.vertex_mem
    simp [hemp]

/-- A loopless cubic multigraph on at least `3` vertices that is `3`-edge-connected is simple. -/
theorem simple_of_isEdgeConnected_three {G : Graph α β} [G.Loopless]
    (hreg : G.IsRegularOfDegree 3) (hcard : 3 ≤ ENat.card V(G)) (hec : G.IsEdgeConnected 3) :
    G.Simple where
  not_isLoopAt := G.not_isLoopAt
  eq_of_isLink e f x y he hf := by
    by_contra hne
    let U : Set α := {x, y}
    have hUle : U.encard ≤ 2 := (Set.encard_insert_le {y} x).trans (by simp; rfl)
    have hVnot : ¬ V(G) ⊆ U := fun hsub ↦
      absurd (hcard.trans ((ENat.card_coe_set_eq V(G) ▸ Set.encard_le_encard hsub).trans hUle))
        (by decide)
    obtain ⟨z, hzV, hzU⟩ := Set.not_subset.mp hVnot
    have hsub : G.edgeCut U ⊆ (G.incidenceSet x \ {e, f}) ∪ (G.incidenceSet y \ {e, f}) := by
      intro g hg
      obtain ⟨a, b, hab, haU, hbU⟩ := Graph.mem_edgeCut_iff.mp hg
      have hne_e : g ≠ e := by
        rintro rfl
        rcases hab.eq_and_eq_or_eq_and_eq he with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> exact hbU (by simp [U])
      have hne_f : g ≠ f := by
        rintro rfl
        rcases hab.eq_and_eq_or_eq_and_eq hf with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> exact hbU (by simp [U])
      rcases haU with rfl | rfl
      · exact .inl ⟨hab.inc_left, by simp [hne_e, hne_f]⟩
      · exact .inr ⟨hab.inc_left, by simp [hne_e, hne_f]⟩
    have hcard_sdiff {w : α} (he_w : e ∈ G.incidenceSet w) (hf_w : f ∈ G.incidenceSet w) :
        (G.incidenceSet w \ {e, f}).encard ≤ 1 := by
      have ⟨hfin, hle⟩ := finite_and_ncard_incidenceSet_le hreg w
      have hsub_ef : ({e, f} : Set β) ⊆ G.incidenceSet w := by
        rintro g (rfl | rfl) <;> assumption
      rw [← (hfin.sdiff).cast_ncard_eq, Set.ncard_sdiff hsub_ef (Set.toFinite _),
        Set.ncard_pair hne]
      exact_mod_cast (by omega : (G.incidenceSet w).ncard - 2 ≤ 1)
    have hcut_le : (G.edgeCut U).encard ≤ 2 :=
      (Set.encard_le_encard hsub).trans ((Set.encard_union_le _ _).trans
        (add_le_add (hcard_sdiff he.inc_left hf.inc_left) (hcard_sdiff he.inc_right hf.inc_right)))
    exact G.not_reachable_deleteEdges_edgeCut (by simp [U]) hzU
      (Graph.isEdgeReachable_def.mp (hec.isEdgeReachable he.left_mem hzV)
        (lt_of_le_of_lt hcut_le (by decide)))

/-- Any set of `encard = 3` consists of three pairwise distinct elements. -/
private theorem exists_eq_triple_of_encard_eq_three {γ : Type*} {s : Set γ} (hs : s.encard = 3) :
    ∃ a b c : γ, a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ s = {a, b, c} := by
  have hsfin : s.Finite := Set.encard_lt_top_iff.mp (by rw [hs]; decide)
  obtain ⟨a, ha⟩ := Set.encard_pos.mp (by rw [hs]; decide)
  have h1 := Set.encard_sdiff_singleton_add_one ha
  rw [hs] at h1
  have hs' : (s \ {a}).encard = 2 := by
    rw [← hsfin.sdiff.cast_ncard_eq] at h1 ⊢
    have hnat : (s \ {a}).ncard + 1 = 3 := by exact_mod_cast h1
    exact_mod_cast (by omega : (s \ {a}).ncard = 2)
  obtain ⟨b, c, hbc, hbc_eq⟩ := Set.encard_eq_two.mp hs'
  have ha_not : a ∉ ({b, c} : Set γ) := by rw [← hbc_eq]; simp
  rw [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at ha_not
  refine ⟨a, b, c, ha_not.1, ha_not.2, hbc, ?_⟩
  rw [← Set.insert_eq_of_mem ha, ← Set.insert_sdiff_singleton, hbc_eq]

/-- In a simple cubic multigraph, every actual vertex `v₀` has three distinct incident edges
linking it to three distinct neighbors `v₁, v₂, v₃ ∈ V(G) \ {v₀}`. -/
theorem exists_three_neighbors_of_simple_cubic {G : Graph α β} [G.Simple]
    (hreg : G.IsRegularOfDegree 3) {v₀ : α} (hv₀ : v₀ ∈ V(G)) :
    ∃ (v₁ v₂ v₃ : α) (e₁ e₂ e₃ : β),
      G.IsLink e₁ v₀ v₁ ∧ G.IsLink e₂ v₀ v₂ ∧ G.IsLink e₃ v₀ v₃ ∧
      v₁ ≠ v₂ ∧ v₁ ≠ v₃ ∧ v₂ ≠ v₃ ∧
      v₁ ≠ v₀ ∧ v₂ ≠ v₀ ∧ v₃ ≠ v₀ ∧
      G.incidenceSet v₀ = {e₁, e₂, e₃} := by
  obtain ⟨e₁, e₂, e₃, he₁₂, he₁₃, he₂₃, hinc⟩ :=
    exists_eq_triple_of_encard_eq_three (Graph.isRegularOfDegree_def.mp hreg v₀ hv₀)
  obtain ⟨v₁, hlink₁⟩ : e₁ ∈ G.incidenceSet v₀ := by simp [hinc]
  obtain ⟨v₂, hlink₂⟩ : e₂ ∈ G.incidenceSet v₀ := by simp [hinc]
  obtain ⟨v₃, hlink₃⟩ : e₃ ∈ G.incidenceSet v₀ := by simp [hinc]
  refine ⟨v₁, v₂, v₃, e₁, e₂, e₃, hlink₁, hlink₂, hlink₃,
    fun h ↦ he₁₂ (hlink₁.eq (h ▸ hlink₂)), fun h ↦ he₁₃ (hlink₁.eq (h ▸ hlink₃)),
    fun h ↦ he₂₃ (hlink₂.eq (h ▸ hlink₃)),
    hlink₁.ne.symm, hlink₂.ne.symm, hlink₃.ne.symm, hinc⟩

/-- A nonempty simple cubic multigraph has at least `4` actual vertices. -/
theorem four_le_card_of_simple_cubic {G : Graph α β} [G.Simple]
    (hreg : G.IsRegularOfDegree 3) (hne : V(G).Nonempty) :
    4 ≤ ENat.card V(G) := by
  obtain ⟨v₀, hv₀⟩ := hne
  obtain ⟨v₁, v₂, v₃, _, _, _, hlink₁, hlink₂, hlink₃, hv₁₂, hv₁₃, hv₂₃, hv₁₀, hv₂₀, hv₃₀, -⟩ :=
    exists_three_neighbors_of_simple_cubic hreg hv₀
  let f : Fin 4 → V(G)
    | 0 => ⟨v₀, hv₀⟩
    | 1 => ⟨v₁, hlink₁.right_mem⟩
    | 2 => ⟨v₂, hlink₂.right_mem⟩
    | 3 => ⟨v₃, hlink₃.right_mem⟩
  have hf : Function.Injective f := by
    intro i j hij
    have hval : (f i).1 = (f j).1 := congrArg Subtype.val hij
    fin_cases i <;> fin_cases j <;> first | rfl | (dsimp [f] at hval; exfalso; tauto)
  simpa using ENat.card_le_card_of_injective hf

/-- Helper bounding `(G.edgeCut (insert w₁ A)).ncard` when `X = {w₁, w₂}` separates `x₀` in `G`. -/
private theorem ncard_edgeCut_insert_reachable_le {G : Graph α β}
    (hreg : G.IsRegularOfDegree 3) {X : Set α} {w₁ w₂ x₀ : α} (hX : X = {w₁, w₂}) :
    let A := {z | (G.deleteVerts X).Reachable x₀ z}
    (G.edgeCut (insert w₁ A)).Finite ∧
      (G.edgeCut (insert w₁ A)).ncard ≤
        (G.edgeCut A ∩ G.incidenceSet w₂).ncard +
          (3 - (G.edgeCut A ∩ G.incidenceSet w₁).ncard) := by
  intro A
  have hsub : G.edgeCut (insert w₁ A) ⊆
      (G.edgeCut A ∩ G.incidenceSet w₂) ∪
        (G.incidenceSet w₁ \ (G.edgeCut A ∩ G.incidenceSet w₁)) := by
    intro e he
    obtain ⟨p, q, hpq, hp, hq⟩ := Graph.mem_edgeCut_iff.mp he
    rw [Set.mem_insert_iff, not_or] at hq
    rcases hp with rfl | hpA
    · refine .inr ⟨hpq.inc_left, fun heA₁ ↦ ?_⟩
      obtain ⟨a, haA, w, -, haw⟩ := isLink_of_mem_edgeCut_reachable_deleteVerts heA₁.1
      rcases hpq.eq_and_eq_or_eq_and_eq haw with ⟨rfl, _⟩ | ⟨_, rfl⟩
      · exact ((Graph.vertexSet_deleteVerts G X) ▸ haA.right_mem).2 (by simp [hX])
      · exact hq.2 haA
    · have heA : e ∈ G.edgeCut A := Graph.mem_edgeCut_iff.mpr ⟨p, q, hpq, hpA, hq.2⟩
      obtain ⟨a, haA, w, ⟨hwX, -⟩, haw⟩ := isLink_of_mem_edgeCut_reachable_deleteVerts heA
      have hqw : q = w := by
        rcases hpq.eq_and_eq_or_eq_and_eq haw with ⟨_, rfl⟩ | ⟨rfl, _⟩
        · rfl
        · exact (((Graph.vertexSet_deleteVerts G X) ▸ hpA.right_mem).2 hwX).elim
      subst hqw
      rw [hX, Set.mem_insert_iff, Set.mem_singleton_iff] at hwX
      rcases hwX with rfl | rfl
      · exact (hq.1 rfl).elim
      · exact .inl ⟨heA, hpq.inc_right⟩
  have ⟨hfin₁, hle₁⟩ := finite_and_ncard_incidenceSet_le hreg w₁
  have ⟨hfin₂, _⟩ := finite_and_ncard_incidenceSet_le hreg w₂
  have hfin_union : ((G.edgeCut A ∩ G.incidenceSet w₂) ∪
      (G.incidenceSet w₁ \ (G.edgeCut A ∩ G.incidenceSet w₁))).Finite :=
    (hfin₂.subset Set.inter_subset_right).union hfin₁.sdiff
  refine ⟨hfin_union.subset hsub, ?_⟩
  have h1 := Set.ncard_le_ncard hsub hfin_union
  have h2 := Set.ncard_union_le (G.edgeCut A ∩ G.incidenceSet w₂)
    (G.incidenceSet w₁ \ (G.edgeCut A ∩ G.incidenceSet w₁))
  have h3 := Set.ncard_sdiff (s := G.edgeCut A ∩ G.incidenceSet w₁)
    Set.inter_subset_right (hfin₁.subset Set.inter_subset_right)
  omega

/-- On a loopless cubic multigraph with at least `3` vertices, `3`-edge-connectivity implies
`3`-vertex-connectivity. -/
theorem isVertexConnected_three_of_isEdgeConnected_three {G : Graph α β} [G.Loopless]
    (hreg : G.IsRegularOfDegree 3) (hcard : 3 ≤ ENat.card V(G)) (hec : G.IsEdgeConnected 3) :
    G.IsVertexConnected 3 := by
  have hsimple : G.Simple := simple_of_isEdgeConnected_three hreg hcard hec
  have hne : V(G).Nonempty :=
    Set.encard_pos.mp ((ENat.card_coe_set_eq V(G)) ▸ lt_of_lt_of_le (by decide) hcard)
  have hcard4 : 4 ≤ ENat.card V(G) := four_le_card_of_simple_cubic hreg hne
  have hvc2 : G.IsVertexConnected 2 :=
    isVertexConnected_two_of_isEdgeConnected_two hreg hcard (hec.anti (by decide))
  refine SimpleGraph.isVertexConnected_def.mpr
    ⟨by norm_num; exact hcard4, fun s t ↦ Graph.isVertexReachable_iff.mpr fun X hX hs ht ↦ ?_⟩
  by_cases hX2 : X.encard < 2
  · exact (Graph.isVertexReachable_iff.mp (hvc2.isVertexReachable s t)) hX2 hs ht
  have hXeq2 : X.encard = 2 :=
    le_antisymm (Order.le_of_lt_add_one (show X.encard < 2 + 1 from hX)) (not_lt.mp hX2)
  obtain ⟨w₁, w₂, _, hXpair⟩ := Set.encard_eq_two.mp hXeq2
  by_contra hsep
  set A := {z | (G.deleteVerts X).Reachable (s : α) z}
  set B := {z | (G.deleteVerts X).Reachable (t : α) z}
  have hsA : (s : α) ∈ A := Graph.Reachable.refl (by simp [s.2, hs])
  have htB : (t : α) ∈ B := Graph.Reachable.refl (by simp [t.2, ht])
  have ⟨hfin₁, hle₁⟩ := finite_and_ncard_incidenceSet_le hreg w₁
  have ⟨hfin₂, hle₂⟩ := finite_and_ncard_incidenceSet_le hreg w₂
  have hcut_ge {u v : V(G)} {U : Set α} (hu : (u : α) ∈ U) (hv : (v : α) ∉ U)
      (hfinU : (G.edgeCut U).Finite) : 3 ≤ (G.edgeCut U).ncard := by
    by_contra! hlt
    have hlt' : (G.edgeCut U).encard < 3 := by
      rw [← hfinU.cast_ncard_eq]; exact_mod_cast hlt
    exact G.not_reachable_deleteEdges_edgeCut hu hv
      (Graph.isEdgeReachable_def.mp (hec.isEdgeReachable u.2 v.2) hlt')
  have hcut_sub (u : α) : G.edgeCut {z | (G.deleteVerts X).Reachable u z} ⊆
      (G.edgeCut {z | (G.deleteVerts X).Reachable u z} ∩ G.incidenceSet w₁) ∪
        (G.edgeCut {z | (G.deleteVerts X).Reachable u z} ∩ G.incidenceSet w₂) := by
    intro e he
    obtain ⟨_, -, w, ⟨hwX, -⟩, hlink⟩ := isLink_of_mem_edgeCut_reachable_deleteVerts he
    rw [hXpair, Set.mem_insert_iff, Set.mem_singleton_iff] at hwX
    rcases hwX with rfl | rfl
    · exact .inl ⟨he, hlink.inc_right⟩
    · exact .inr ⟨he, hlink.inc_right⟩
  have hfinA₁ : (G.edgeCut A ∩ G.incidenceSet w₁).Finite := hfin₁.subset Set.inter_subset_right
  have hfinA₂ : (G.edgeCut A ∩ G.incidenceSet w₂).Finite := hfin₂.subset Set.inter_subset_right
  have hfinB₁ : (G.edgeCut B ∩ G.incidenceSet w₁).Finite := hfin₁.subset Set.inter_subset_right
  have hfinB₂ : (G.edgeCut B ∩ G.incidenceSet w₂).Finite := hfin₂.subset Set.inter_subset_right
  have hfinA : (G.edgeCut A).Finite := (hfinA₁.union hfinA₂).subset (hcut_sub s)
  have hfinB : (G.edgeCut B).Finite := (hfinB₁.union hfinB₂).subset (hcut_sub t)
  have hAge3 : 3 ≤ (G.edgeCut A).ncard := hcut_ge (u := s) (v := t) hsA hsep hfinA
  have hBge3 : 3 ≤ (G.edgeCut B).ncard :=
    hcut_ge (u := t) (v := s) htB (fun h ↦ hsep h.symm) hfinB
  have hA_le : (G.edgeCut A).ncard ≤
      (G.edgeCut A ∩ G.incidenceSet w₁).ncard + (G.edgeCut A ∩ G.incidenceSet w₂).ncard :=
    (Set.ncard_le_ncard (hcut_sub s) (hfinA₁.union hfinA₂)).trans (Set.ncard_union_le _ _)
  have hB_le : (G.edgeCut B).ncard ≤
      (G.edgeCut B ∩ G.incidenceSet w₁).ncard + (G.edgeCut B ∩ G.incidenceSet w₂).ncard :=
    (Set.ncard_le_ncard (hcut_sub t) (hfinB₁.union hfinB₂)).trans (Set.ncard_union_le _ _)
  have hdisjAB : Disjoint (G.edgeCut A) (G.edgeCut B) :=
    disjoint_edgeCut_reachable_deleteVerts hsep
  have hAB {w : α} (hfinw : (G.incidenceSet w).Finite) (hlew : (G.incidenceSet w).ncard ≤ 3) :
      (G.edgeCut A ∩ G.incidenceSet w).ncard + (G.edgeCut B ∩ G.incidenceSet w).ncard ≤ 3 := by
    rw [← Set.ncard_union_eq (hdisjAB.mono Set.inter_subset_left Set.inter_subset_left)
      (hfinw.subset Set.inter_subset_right) (hfinw.subset Set.inter_subset_right)]
    exact (Set.ncard_le_ncard (Set.union_subset Set.inter_subset_right Set.inter_subset_right)
      hfinw).trans hlew
  have hAB₁ := hAB hfin₁ hle₁
  have hAB₂ := hAB hfin₂ hle₂
  have hins₁ := ncard_edgeCut_insert_reachable_le hreg (x₀ := (s : α)) hXpair
  have hins₂ := ncard_edgeCut_insert_reachable_le hreg (x₀ := (s : α))
    (hXpair.trans (Set.pair_comm w₁ w₂))
  have hge_ins₁ : 3 ≤ (G.edgeCut (insert w₁ A)).ncard :=
    hcut_ge (u := s) (v := t) (Set.mem_insert_of_mem _ hsA)
      (fun h ↦ h.elim (fun h1 ↦ ht (by simp [hXpair, h1])) hsep) hins₁.1
  have hge_ins₂ : 3 ≤ (G.edgeCut (insert w₂ A)).ncard :=
    hcut_ge (u := s) (v := t) (Set.mem_insert_of_mem _ hsA)
      (fun h ↦ h.elim (fun h1 ↦ ht (by simp [hXpair, h1])) hsep) hins₂.1
  have hle_ins₁ : (G.edgeCut (insert w₁ A)).ncard ≤
      (G.edgeCut A ∩ G.incidenceSet w₂).ncard +
        (3 - (G.edgeCut A ∩ G.incidenceSet w₁).ncard) := hins₁.2
  have hle_ins₂ : (G.edgeCut (insert w₂ A)).ncard ≤
      (G.edgeCut A ∩ G.incidenceSet w₁).ncard +
        (3 - (G.edgeCut A ∩ G.incidenceSet w₂).ncard) := hins₂.2
  omega

/-- On a loopless cubic multigraph, `3`-vertex-connectivity is equivalent to having at least `3`
vertices and being `3`-edge-connected. -/
theorem isVertexConnected_three_iff_isEdgeConnected_three {G : Graph α β} [G.Loopless]
    (hreg : G.IsRegularOfDegree 3) :
    G.IsVertexConnected 3 ↔ 3 ≤ ENat.card V(G) ∧ G.IsEdgeConnected 3 :=
  ⟨fun h ↦ ⟨le_trans (by decide) h.add_one_le_card, h.isEdgeConnected⟩,
    fun ⟨hcard, hec⟩ ↦ isVertexConnected_three_of_isEdgeConnected_three hreg hcard hec⟩

/-- On a finite loopless cubic multigraph, `3`-vertex-connectivity is equivalent to having more
than `2` vertices and being `3`-edge-connected. -/
theorem isVertexConnected_three_iff_ncard_and_isEdgeConnected_three {G : Graph α β} [G.Loopless]
    [Finite V(G)] (hreg : G.IsRegularOfDegree 3) :
    G.IsVertexConnected 3 ↔ 2 < V(G).ncard ∧ G.IsEdgeConnected 3 := by
  rw [isVertexConnected_three_iff_isEdgeConnected_three hreg, ENat.card_eq_coe_natCard,
    Nat.card_coe_set_eq]
  refine and_congr_left' ?_
  rw [← Nat.cast_ofNat, Nat.cast_le]
  omega

/-! ### Part 3: Vertex-replacement construction of `G - v₀` -/

/-- The multigraph obtained by taking `2t` copies of `G - v₀` indexed by `Fin t × Bool` (where
`v₁, v₂, v₃` are the three neighbors of `v₀` in `G`) and connecting them along the prism graph:
rim edges join `((i, b), v₁)` to `((cyclicNext t i, b), v₂)` and rung edges join
`((i, false), v₃)` to `((i, true), v₃)`. -/
def vertexReplacementGraph (t : ℕ) [NeZero t] (G : Graph α β) [G.Loopless] (v₀ v₁ v₂ v₃ : α)
    {e₁ e₂ e₃ : β} (hlink₁ : G.IsLink e₁ v₀ v₁) (hlink₂ : G.IsLink e₂ v₀ v₂)
    (hlink₃ : G.IsLink e₃ v₀ v₃) :
    Graph ((Fin t × Bool) × α) (((Fin t × Bool) × β) ⊕ ((Fin t × Bool) ⊕ Fin t)) where
  vertexSet := {p | p.2 ∈ V(G) \ {v₀}}
  IsLink e p q := match e with
    | .inl ce => ce.1 = p.1 ∧ p.1 = q.1 ∧ (G.deleteVerts {v₀}).IsLink ce.2 p.2 q.2
    | .inr (.inl cb) =>
        (p = (cb, v₁) ∧ q = ((cyclicNext t cb.1, cb.2), v₂)) ∨
          (p = ((cyclicNext t cb.1, cb.2), v₂) ∧ q = (cb, v₁))
    | .inr (.inr i) =>
        (p = ((i, false), v₃) ∧ q = ((i, true), v₃)) ∨
          (p = ((i, true), v₃) ∧ q = ((i, false), v₃))
  isLink_symm e _ := ⟨fun _ _ h ↦ by
    cases e with
    | inl _ => exact ⟨h.1.trans h.2.1, h.2.1.symm, h.2.2.symm⟩
    | inr r => cases r <;> exact h.symm.imp And.symm And.symm⟩
  eq_or_eq_of_isLink_of_isLink e _ _ _ _ h h' := by
    cases e with
    | inl _ =>
      have hp := h.1.symm.trans h'.1
      exact (h.2.2.left_eq_or_eq h'.2.2).imp (Prod.ext hp) (Prod.ext (hp.trans h'.2.1))
    | inr r =>
      cases r <;>
        (rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases h' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp)
  left_mem_of_isLink e _ _ h := by
    cases e with
    | inl _ => have hm := h.2.2.left_mem; rwa [Graph.vertexSet_deleteVerts] at hm
    | inr r =>
      cases r with
      | inl _ =>
        rcases h with ⟨rfl, -⟩ | ⟨rfl, -⟩
        · exact ⟨hlink₁.right_mem, hlink₁.ne.symm⟩
        · exact ⟨hlink₂.right_mem, hlink₂.ne.symm⟩
      | inr _ => rcases h with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> exact ⟨hlink₃.right_mem, hlink₃.ne.symm⟩

@[simp, grind =]
theorem mem_vertexSet_vertexReplacementGraph {t : ℕ} [NeZero t] {G : Graph α β} [G.Loopless]
    {v₀ v₁ v₂ v₃ : α} {e₁ e₂ e₃ : β} {hlink₁ : G.IsLink e₁ v₀ v₁}
    {hlink₂ : G.IsLink e₂ v₀ v₂} {hlink₃ : G.IsLink e₃ v₀ v₃} {p : (Fin t × Bool) × α} :
    p ∈ V(vertexReplacementGraph t G v₀ v₁ v₂ v₃ hlink₁ hlink₂ hlink₃) ↔ p.2 ∈ V(G) \ {v₀} :=
  Iff.rfl

theorem vertexSet_vertexReplacementGraph (t : ℕ) [NeZero t] (G : Graph α β) [G.Loopless]
    (v₀ v₁ v₂ v₃ : α) {e₁ e₂ e₃ : β} (hlink₁ : G.IsLink e₁ v₀ v₁)
    (hlink₂ : G.IsLink e₂ v₀ v₂) (hlink₃ : G.IsLink e₃ v₀ v₃) :
    V(vertexReplacementGraph t G v₀ v₁ v₂ v₃ hlink₁ hlink₂ hlink₃) =
      Set.univ ×ˢ (V(G) \ {v₀}) := by ext ⟨cb, x⟩; simp

@[simp, grind =]
theorem vertexReplacementGraph_isLink_inl {t : ℕ} [NeZero t] {G : Graph α β} [G.Loopless]
    {v₀ v₁ v₂ v₃ : α} {e₁ e₂ e₃ : β} {hlink₁ : G.IsLink e₁ v₀ v₁}
    {hlink₂ : G.IsLink e₂ v₀ v₂} {hlink₃ : G.IsLink e₃ v₀ v₃}
    {ce : (Fin t × Bool) × β} {p q : (Fin t × Bool) × α} :
    (vertexReplacementGraph t G v₀ v₁ v₂ v₃ hlink₁ hlink₂ hlink₃).IsLink (.inl ce) p q ↔
      ce.1 = p.1 ∧ p.1 = q.1 ∧ (G.deleteVerts {v₀}).IsLink ce.2 p.2 q.2 := Iff.rfl

@[simp, grind =]
theorem vertexReplacementGraph_isLink_inr_inl {t : ℕ} [NeZero t] {G : Graph α β} [G.Loopless]
    {v₀ v₁ v₂ v₃ : α} {e₁ e₂ e₃ : β} {hlink₁ : G.IsLink e₁ v₀ v₁}
    {hlink₂ : G.IsLink e₂ v₀ v₂} {hlink₃ : G.IsLink e₃ v₀ v₃}
    {cb : Fin t × Bool} {p q : (Fin t × Bool) × α} :
    (vertexReplacementGraph t G v₀ v₁ v₂ v₃ hlink₁ hlink₂ hlink₃).IsLink (.inr (.inl cb)) p q ↔
      (p = (cb, v₁) ∧ q = ((cyclicNext t cb.1, cb.2), v₂)) ∨
        (p = ((cyclicNext t cb.1, cb.2), v₂) ∧ q = (cb, v₁)) := Iff.rfl

@[simp, grind =]
theorem vertexReplacementGraph_isLink_inr_inr {t : ℕ} [NeZero t] {G : Graph α β} [G.Loopless]
    {v₀ v₁ v₂ v₃ : α} {e₁ e₂ e₃ : β} {hlink₁ : G.IsLink e₁ v₀ v₁}
    {hlink₂ : G.IsLink e₂ v₀ v₂} {hlink₃ : G.IsLink e₃ v₀ v₃}
    {i : Fin t} {p q : (Fin t × Bool) × α} :
    (vertexReplacementGraph t G v₀ v₁ v₂ v₃ hlink₁ hlink₂ hlink₃).IsLink (.inr (.inr i)) p q ↔
      (p = ((i, false), v₃) ∧ q = ((i, true), v₃)) ∨
        (p = ((i, true), v₃) ∧ q = ((i, false), v₃)) := Iff.rfl

/-- The vertex-replacement graph is loopless when `v₁ ≠ v₂`. -/
theorem loopless_vertexReplacementGraph {t : ℕ} [NeZero t] {G : Graph α β} [G.Loopless]
    {v₀ v₁ v₂ v₃ : α} {e₁ e₂ e₃ : β} (hlink₁ : G.IsLink e₁ v₀ v₁)
    (hlink₂ : G.IsLink e₂ v₀ v₂) (hlink₃ : G.IsLink e₃ v₀ v₃) (hv₁₂ : v₁ ≠ v₂) :
    (vertexReplacementGraph t G v₀ v₁ v₂ v₃ hlink₁ hlink₂ hlink₃).Loopless where
  not_isLoopAt e p h := by
    rw [← Graph.isLink_self_iff] at h
    cases e with
    | inl ce => exact G.not_isLoopAt ce.2 p.2 ((Graph.deleteVerts_isLink ..).mp h.2.2).1
    | inr r =>
      cases r with
      | inl _ =>
        rcases h with ⟨rfl, hq⟩ | ⟨rfl, hq⟩
        · exact hv₁₂ (Prod.mk.inj hq).2
        · exact hv₁₂ (Prod.mk.inj hq).2.symm
      | inr _ => rcases h with ⟨rfl, hq⟩ | ⟨rfl, hq⟩ <;> simp at hq

instance instFiniteVertexSetVertexReplacementGraph (t : ℕ) [NeZero t] (G : Graph α β)
    [G.Loopless] [Finite V(G)] (v₀ v₁ v₂ v₃ : α) {e₁ e₂ e₃ : β}
    (hlink₁ : G.IsLink e₁ v₀ v₁) (hlink₂ : G.IsLink e₂ v₀ v₂) (hlink₃ : G.IsLink e₃ v₀ v₃) :
    Finite V(vertexReplacementGraph t G v₀ v₁ v₂ v₃ hlink₁ hlink₂ hlink₃) := by
  rw [vertexSet_vertexReplacementGraph]
  have : Finite ↥(V(G) \ {v₀}) := (Set.toFinite V(G)).sdiff
  infer_instance

/-- The number of actual vertices of `vertexReplacementGraph` is `2 * t * (V(G).ncard - 1)`. -/
@[simp]
theorem ncard_vertexSet_vertexReplacementGraph (t : ℕ) [NeZero t] (G : Graph α β)
    [G.Loopless] (v₀ v₁ v₂ v₃ : α) {e₁ e₂ e₃ : β}
    (hlink₁ : G.IsLink e₁ v₀ v₁) (hlink₂ : G.IsLink e₂ v₀ v₂) (hlink₃ : G.IsLink e₃ v₀ v₃) :
    V(vertexReplacementGraph t G v₀ v₁ v₂ v₃ hlink₁ hlink₂ hlink₃).ncard =
      2 * t * (V(G).ncard - 1) := by
  have hv₀ : ({v₀} : Set α) ⊆ V(G) := Set.singleton_subset_iff.mpr hlink₁.left_mem
  have hbool : Nat.card Bool = 2 := Nat.card_eq_fintype_card
  rw [vertexSet_vertexReplacementGraph, Set.ncard_prod, Set.ncard_univ, Nat.card_prod,
    Nat.card_fin, hbool, Nat.mul_comm t 2, Set.ncard_sdiff hv₀,
    Set.ncard_singleton]

/-- In a multigraph `G`, the incidence set in `G.deleteVerts {v₀}` of `x ≠ v₀` removes
precisely the edges linking `v₀` to `x`. -/
private theorem incidenceSet_deleteVerts_singleton_eq {G : Graph α β}
    {v₀ x : α} (hx : x ≠ v₀) :
    (G.deleteVerts {v₀}).incidenceSet x = G.incidenceSet x \ {e | G.IsLink e v₀ x} := by
  ext e
  simp only [Graph.mem_incidenceSet, Graph.Inc, Graph.deleteVerts_isLink, Set.mem_singleton_iff,
    Set.mem_sdiff, Set.mem_ofPred_eq]
  refine ⟨fun ⟨y, h, _, hyv₀⟩ ↦ ⟨⟨y, h⟩, fun h₀ ↦ hyv₀ (h.right_unique h₀.symm)⟩, ?_⟩
  rintro ⟨⟨y, h⟩, hnot⟩
  refine ⟨y, h, hx, ?_⟩
  rintro rfl; exact hnot h.symm

/-- The vertex-replacement graph of a simple cubic multigraph is `3`-regular. -/
theorem isRegularOfDegree_three_vertexReplacementGraph {t : ℕ} [NeZero t] {G : Graph α β}
    [G.Simple] (hreg : G.IsRegularOfDegree 3) {v₀ v₁ v₂ v₃ : α} {e₁ e₂ e₃ : β}
    (hlink₁ : G.IsLink e₁ v₀ v₁) (hlink₂ : G.IsLink e₂ v₀ v₂) (hlink₃ : G.IsLink e₃ v₀ v₃)
    (hv₁₂ : v₁ ≠ v₂) (hv₁₃ : v₁ ≠ v₃) (hv₂₃ : v₂ ≠ v₃)
    (hinc : G.incidenceSet v₀ = {e₁, e₂, e₃}) :
    (vertexReplacementGraph t G v₀ v₁ v₂ v₃ hlink₁ hlink₂ hlink₃).IsRegularOfDegree 3 := by
  let H := vertexReplacementGraph t G v₀ v₁ v₂ v₃ hlink₁ hlink₂ hlink₃
  rw [Graph.isRegularOfDegree_def]
  rintro ⟨cb, x⟩ ⟨hxV, hxv₀⟩
  let f : β → ((Fin t × Bool) × β) ⊕ ((Fin t × Bool) ⊕ Fin t) := fun e ↦ .inl (cb, e)
  have hf : Function.Injective f := fun _ _ h ↦ (Prod.mk.inj (Sum.inl.inj h)).2
  have hinl (ce : (Fin t × Bool) × β) :
      (.inl ce : ((Fin t × Bool) × β) ⊕ ((Fin t × Bool) ⊕ Fin t)) ∈ H.incidenceSet (cb, x) ↔
        .inl ce ∈ f '' (G.incidenceSet x \ {e | G.IsLink e v₀ x}) := by
    rcases ce with ⟨cb', e⟩
    rw [← incidenceSet_deleteVerts_singleton_eq hxv₀]
    simp only [Graph.mem_incidenceSet, Graph.Inc, vertexReplacementGraph_isLink_inl,
      Set.mem_image, Sum.inl.injEq, Prod.mk.injEq, f, H]
    refine ⟨fun ⟨q, h1, _, h⟩ ↦ ⟨e, ⟨q.2, h⟩, h1.symm, rfl⟩, ?_⟩
    rintro ⟨_, ⟨y, h⟩, rfl, rfl⟩; exact ⟨(cb, y), rfl, rfl, h⟩
  have hlink_v₀ (e : β) :
      G.IsLink e v₀ x ↔ (e = e₁ ∧ x = v₁) ∨ (e = e₂ ∧ x = v₂) ∨ (e = e₃ ∧ x = v₃) := by
    refine ⟨fun h ↦ ?_,
      fun h ↦ by rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption⟩
    have he : e ∈ G.incidenceSet v₀ := h.inc_left
    rw [hinc, Set.mem_insert_iff, Set.mem_insert_iff, Set.mem_singleton_iff] at he
    rcases he with rfl | rfl | rfl
    · exact .inl ⟨rfl, h.right_unique hlink₁⟩
    · exact .inr (.inl ⟨rfl, h.right_unique hlink₂⟩)
    · exact .inr (.inr ⟨rfl, h.right_unique hlink₃⟩)
  have hinr_inl (cb' : Fin t × Bool) :
      (.inr (.inl cb') : ((Fin t × Bool) × β) ⊕ ((Fin t × Bool) ⊕ Fin t)) ∈
          H.incidenceSet (cb, x) ↔
        (cb' = cb ∧ x = v₁) ∨ (cb' = (cyclicPrev t cb.1, cb.2) ∧ x = v₂) := by
    simp only [Graph.mem_incidenceSet, Graph.Inc, vertexReplacementGraph_isLink_inr_inl, H]
    refine ⟨?_, ?_⟩
    · rintro ⟨_, ⟨hp, -⟩ | ⟨hp, -⟩⟩
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hp; exact .inl ⟨rfl, rfl⟩
      · obtain ⟨hcb, rfl⟩ := Prod.mk.inj hp; obtain ⟨h1, h2⟩ := Prod.mk.inj hcb
        rw [eq_comm, cyclicNext_eq_iff] at h1; exact .inr ⟨Prod.ext h1 h2.symm, rfl⟩
    · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
      · exact ⟨((cyclicNext t cb'.1, cb'.2), v₂), .inl ⟨rfl, rfl⟩⟩
      · exact ⟨((cyclicPrev t cb.1, cb.2), v₁), .inr ⟨by simp, rfl⟩⟩
  have hinr_inr (i : Fin t) :
      (.inr (.inr i) : ((Fin t × Bool) × β) ⊕ ((Fin t × Bool) ⊕ Fin t)) ∈
          H.incidenceSet (cb, x) ↔
        i = cb.1 ∧ x = v₃ := by
    simp only [Graph.mem_incidenceSet, Graph.Inc, vertexReplacementGraph_isLink_inr_inr, H]
    refine ⟨?_, ?_⟩
    · rintro ⟨_, ⟨hp, -⟩ | ⟨hp, -⟩⟩ <;>
        (obtain ⟨hcb, rfl⟩ := Prod.mk.inj hp; exact ⟨(Prod.mk.inj hcb).1.symm, rfl⟩)
    · rintro ⟨rfl, rfl⟩
      rcases cb with ⟨i, (_ | _)⟩
      · exact ⟨((i, true), x), .inl ⟨rfl, rfl⟩⟩
      · exact ⟨((i, false), x), .inr ⟨rfl, rfl⟩⟩
  have hdeg := Graph.isRegularOfDegree_def.mp hreg x hxV
  have hport {e₀ : β} (he₀ : e₀ ∈ G.incidenceSet x) (hs : {e | G.IsLink e v₀ x} = {e₀})
      (d : (Fin t × Bool) ⊕ Fin t)
      (hd : ∀ r, (.inr r : ((Fin t × Bool) × β) ⊕ ((Fin t × Bool) ⊕ Fin t)) ∈
        H.incidenceSet (cb, x) ↔ r = d) :
      (H.incidenceSet (cb, x)).encard = (3 : ℕ) := by
    have hset : H.incidenceSet (cb, x) = insert (.inr d) (f '' (G.incidenceSet x \ {e₀})) := by
      ext (ce | r)
      · simpa only [hs, Set.mem_insert_iff, reduceCtorEq, false_or] using hinl ce
      · simp [hd, Set.mem_image, f]
    rw [hset, encard_insert_image_sdiff hf he₀ (fun _ ↦ Sum.inl_ne_inr), hdeg]
  by_cases hx1 : x = v₁
  · subst hx1
    exact hport hlink₁.inc_right (by ext; simp [hlink_v₀, hv₁₂, hv₁₃]) (.inl cb)
      (by rintro (cb' | i) <;> simp [hinr_inl, hinr_inr, hv₁₂, hv₁₃])
  · by_cases hx2 : x = v₂
    · subst hx2
      exact hport hlink₂.inc_right (by ext; simp [hlink_v₀, Ne.symm hv₁₂, hv₂₃])
        (.inl (cyclicPrev t cb.1, cb.2))
        (by rintro (cb' | i) <;> simp [hinr_inl, hinr_inr, Ne.symm hv₁₂, hv₂₃])
    · by_cases hx3 : x = v₃
      · subst hx3
        exact hport hlink₃.inc_right (by ext; simp [hlink_v₀, Ne.symm hv₁₃, Ne.symm hv₂₃])
          (.inr cb.1)
          (by rintro (cb' | i) <;> simp [hinr_inl, hinr_inr, Ne.symm hv₁₃, Ne.symm hv₂₃])
      · have hs : {e | G.IsLink e v₀ x} = ∅ := by ext e; simp [hlink_v₀, hx1, hx2, hx3]
        have hset : H.incidenceSet (cb, x) = f '' G.incidenceSet x := by
          ext (ce | (cb' | i))
          · simpa only [hs, Set.sdiff_empty] using hinl ce
          · simp [hinr_inl, hx1, hx2, f]
          · simp [hinr_inr, hx3, f]
        rw [hset, hf.encard_image, hdeg]

/-- If `B ⊆ F` and `F.encard < 3`, then either `B.encard < 2` or `F ⊆ B`. -/
private theorem encard_lt_two_or_subset_of_encard_lt_three {γ : Type*} {F B : Set γ}
    (hF : F.encard < 3) (hBF : B ⊆ F) :
    B.encard < 2 ∨ F ⊆ B := by
  by_cases hB : B.encard < 2
  · exact .inl hB
  · right
    have hFfin : F.Finite := Set.encard_lt_top_iff.mp (hF.trans_le le_top)
    have hFle : F.ncard ≤ 2 := by
      have h1 : (F.ncard : ℕ∞) < 3 := hFfin.cast_ncard_eq ▸ hF
      have h2 : F.ncard < 3 := by exact_mod_cast h1
      omega
    have hBge : 2 ≤ B.ncard := by
      have h1 : (2 : ℕ∞) ≤ (B.ncard : ℕ∞) :=
        (hFfin.subset hBF).cast_ncard_eq.symm ▸ not_lt.mp hB
      exact_mod_cast h1
    rw [Set.eq_of_subset_of_ncard_le hBF (hFle.trans hBge) hFfin]

/-- Deleting one vertex from a `3`-vertex-connected multigraph leaves a `2`-edge-connected
multigraph. -/
private theorem isEdgeConnected_two_deleteVerts_singleton {G : Graph α β} [G.Loopless]
    {v₀ v₁ v₂ v₃ : α} {e₁ e₂ e₃ : β} (hlink₁ : G.IsLink e₁ v₀ v₁)
    (hlink₂ : G.IsLink e₂ v₀ v₂) (hlink₃ : G.IsLink e₃ v₀ v₃)
    (hv₁₂ : v₁ ≠ v₂) (hv₁₃ : v₁ ≠ v₃) (hv₂₃ : v₂ ≠ v₃)
    (hvc : G.IsVertexConnected 3) :
    (G.deleteVerts {v₀}).IsEdgeConnected 2 := by
  refine Graph.IsVertexConnected.isEdgeConnected ?_
  refine SimpleGraph.isVertexConnected_def.mpr ⟨?_, ?_⟩
  · let f : Fin 3 → V(G.deleteVerts {v₀})
      | 0 => ⟨v₁, (Graph.vertexSet_deleteVerts G {v₀}).symm ▸ ⟨hlink₁.right_mem, hlink₁.ne.symm⟩⟩
      | 1 => ⟨v₂, (Graph.vertexSet_deleteVerts G {v₀}).symm ▸ ⟨hlink₂.right_mem, hlink₂.ne.symm⟩⟩
      | 2 => ⟨v₃, (Graph.vertexSet_deleteVerts G {v₀}).symm ▸ ⟨hlink₃.right_mem, hlink₃.ne.symm⟩⟩
    have hf : Function.Injective f := by
      intro i j hij
      have hval : (f i).1 = (f j).1 := congrArg Subtype.val hij
      fin_cases i <;> fin_cases j <;> first | rfl | (dsimp [f] at hval; exfalso; tauto)
    have hcard := ENat.card_le_card_of_injective hf
    norm_num at hcard ⊢; exact hcard
  · rintro ⟨s, hsV⟩ ⟨r, hrV⟩
    apply Graph.isVertexReachable_iff.mpr
    intro X hX hs hr
    rw [Graph.vertexSet_deleteVerts] at hsV hrV
    have hX' : (insert v₀ X).encard < 3 :=
      lt_of_le_of_lt (Set.encard_insert_le X v₀) (WithTop.add_lt_add_right ENat.one_ne_top hX)
    have hreach := (Graph.isVertexReachable_iff.mp
      (hvc.isVertexReachable ⟨s, hsV.1⟩ ⟨r, hrV.1⟩)) hX'
      (fun h ↦ h.elim hsV.2 hs) (fun h ↦ h.elim hrV.2 hr)
    have hdel : G.deleteVerts (insert v₀ X) = (G.deleteVerts {v₀}).deleteVerts X := by
      refine Graph.ext ?_ fun e x y ↦ ?_
      · ext x; simp only [Graph.vertexSet_deleteVerts, Set.mem_sdiff, Set.mem_insert_iff,
          Set.mem_singleton_iff]; tauto
      · simp only [Graph.deleteVerts_isLink, Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
    rwa [hdel] at hreach

/-- In a `3`-edge-connected multigraph `G` where `v₀` has incident edges `{e₁, e₂, e₃}` to
`v₁, v₂, v₃`, deleting `v₀` and at most `2` edges leaves every vertex `x ∈ V(G) \ {v₀}` reachable
from `v₁`, `v₂`, or `v₃`. -/
private theorem reachable_port_deleteVerts_deleteEdges {G : Graph α β}
    {v₀ v₁ v₂ v₃ : α} {e₁ e₂ e₃ : β} (hlink₁ : G.IsLink e₁ v₀ v₁)
    (hlink₂ : G.IsLink e₂ v₀ v₂) (hlink₃ : G.IsLink e₃ v₀ v₃)
    (hinc : G.incidenceSet v₀ = {e₁, e₂, e₃}) (hec : G.IsEdgeConnected 3)
    {x : α} (hx : x ∈ V(G) \ {v₀}) {F₀ : Set β} (hF₀ : F₀.encard < 3) :
    ((G.deleteVerts {v₀}).deleteEdges F₀).Reachable x v₁ ∨
      ((G.deleteVerts {v₀}).deleteEdges F₀).Reachable x v₂ ∨
      ((G.deleteVerts {v₀}).deleteEdges F₀).Reachable x v₃ := by
  have hreach : (G.deleteEdges F₀).Reachable x v₀ :=
    Graph.isEdgeReachable_def.mp (hec.isEdgeReachable hx.1 hlink₁.left_mem) hF₀
  obtain ⟨_, p, hp⟩ := Graph.reachable_deleteEdges_iff_exists_walk.mp hreach
  suffices ∀ {y z : α} (q : G.Walk y z), y ∈ V(G) \ {v₀} → z = v₀ → (∀ e ∈ q.edges, e ∉ F₀) →
      ((G.deleteVerts {v₀}).deleteEdges F₀).Reachable y v₁ ∨
        ((G.deleteVerts {v₀}).deleteEdges F₀).Reachable y v₂ ∨
        ((G.deleteVerts {v₀}).deleteEdges F₀).Reachable y v₃ from
    this p hx rfl hp
  intro y z q
  induction q with
  | nil => intro hy hz _; exact (hy.2 hz).elim
  | @cons y w z e he q ih =>
    intro hy hz hq
    have heF₀ : e ∉ F₀ := hq e (by simp)
    have hq' : ∀ f ∈ q.edges, f ∉ F₀ := fun f hf ↦
      hq f (by rw [Graph.Walk.edges_cons]; exact List.mem_cons_of_mem e hf)
    by_cases hw : w = v₀
    · subst hw
      have he_inc : e ∈ G.incidenceSet w := he.symm.inc_left
      have hy_mem : y ∈ V((G.deleteVerts {w}).deleteEdges F₀) := by
        rw [Graph.vertexSet_deleteEdges, Graph.vertexSet_deleteVerts]; exact hy
      rw [hinc, Set.mem_insert_iff, Set.mem_insert_iff, Set.mem_singleton_iff] at he_inc
      rcases he_inc with rfl | rfl | rfl
      · obtain rfl : y = v₁ := he.symm.right_unique hlink₁
        exact .inl (Graph.Reachable.refl hy_mem)
      · obtain rfl : y = v₂ := he.symm.right_unique hlink₂
        exact .inr (.inl (Graph.Reachable.refl hy_mem))
      · obtain rfl : y = v₃ := he.symm.right_unique hlink₃
        exact .inr (.inr (Graph.Reachable.refl hy_mem))
    · have hstep : ((G.deleteVerts {v₀}).deleteEdges F₀).Reachable y w :=
        Graph.IsLink.reachable (e := e) ((Graph.deleteEdges_isLink ..).mpr
          ⟨(Graph.deleteVerts_isLink ..).mpr ⟨he, hy.2, hw⟩, heF₀⟩)
      rcases ih ⟨he.right_mem, hw⟩ hz hq' with h1 | h2 | h3
      · exact .inl (hstep.trans h1)
      · exact .inr (.inl (hstep.trans h2))
      · exact .inr (.inr (hstep.trans h3))

/-- Reachability in `(G.deleteVerts {v₀}).deleteEdges F₀` lifts to copy `cb` of
`vertexReplacementGraph`. -/
private theorem reachable_copy_vertexReplacement {t : ℕ} [NeZero t] {G : Graph α β} [G.Loopless]
    {v₀ v₁ v₂ v₃ : α} {e₁ e₂ e₃ : β} (hlink₁ : G.IsLink e₁ v₀ v₁)
    (hlink₂ : G.IsLink e₂ v₀ v₂) (hlink₃ : G.IsLink e₃ v₀ v₃) (cb : Fin t × Bool)
    {x y : α} {F : Set (((Fin t × Bool) × β) ⊕ ((Fin t × Bool) ⊕ Fin t))}
    (hxy : ((G.deleteVerts {v₀}).deleteEdges {e | .inl (cb, e) ∈ F}).Reachable x y) :
    ((vertexReplacementGraph t G v₀ v₁ v₂ v₃ hlink₁ hlink₂ hlink₃).deleteEdges F).Reachable
      (cb, x) (cb, y) := by
  refine reachable_of_map (Prod.mk cb) (fun e ↦ .inl (cb, e))
    (fun z hz ↦ by rwa [Graph.vertexSet_deleteEdges, Graph.vertexSet_deleteVerts] at hz) ?_ hxy
  intro e a b he
  rw [Graph.deleteEdges_isLink, Set.mem_ofPred_eq] at he
  rw [Graph.deleteEdges_isLink, vertexReplacementGraph_isLink_inl]
  exact ⟨⟨rfl, rfl, he.1⟩, he.2⟩

/-- Stepping along rim `b` of `vertexReplacementGraph` through `m` copies when each visited copy
is internally connected and its rim edge is not in `F`. -/
private theorem reachable_rimShift_vertexReplacement {t : ℕ} [NeZero t] {G : Graph α β}
    [G.Loopless] {v₀ v₁ v₂ v₃ : α} {e₁ e₂ e₃ : β} (hlink₁ : G.IsLink e₁ v₀ v₁)
    (hlink₂ : G.IsLink e₂ v₀ v₂) (hlink₃ : G.IsLink e₃ v₀ v₃)
    (hG2 : (G.deleteVerts {v₀}).IsEdgeConnected 2)
    {F : Set (((Fin t × Bool) × β) ⊕ ((Fin t × Bool) ⊕ Fin t))} (i₀ : Fin t) (b : Bool) :
    ∀ (m : ℕ),
      (∀ k ≤ m, {e | .inl ((cyclicShift t i₀ k, b), e) ∈ F}.encard < 2) →
      (∀ k < m, .inr (.inl (cyclicShift t i₀ k, b)) ∉ F) →
      ∀ {x y : α}, x ∈ V(G) \ {v₀} → y ∈ V(G) \ {v₀} →
        ((vertexReplacementGraph t G v₀ v₁ v₂ v₃ hlink₁ hlink₂ hlink₃).deleteEdges F).Reachable
          ((i₀, b), x) ((cyclicShift t i₀ m, b), y)
  | 0, hint, _, _, _, hx, hy =>
    reachable_copy_vertexReplacement hlink₁ hlink₂ hlink₃ (i₀, b)
      (Graph.isEdgeReachable_def.mp (hG2.isEdgeReachable
        ((Graph.vertexSet_deleteVerts G {v₀}).symm ▸ hx)
        ((Graph.vertexSet_deleteVerts G {v₀}).symm ▸ hy)) (hint 0 le_rfl))
  | m + 1, hint, hconn, _, y, hx, hy => by
    have hv₂ : v₂ ∈ V(G.deleteVerts {v₀}) :=
      (Graph.vertexSet_deleteVerts G {v₀}).symm ▸ ⟨hlink₂.right_mem, hlink₂.ne.symm⟩
    have hy' : y ∈ V(G.deleteVerts {v₀}) := (Graph.vertexSet_deleteVerts G {v₀}).symm ▸ hy
    exact (reachable_rimShift_vertexReplacement hlink₁ hlink₂ hlink₃ hG2 i₀ b m
      (fun k hk ↦ hint k (Nat.le_succ_of_le hk))
      (fun k hk ↦ hconn k (Nat.lt_succ_of_lt hk)) hx ⟨hlink₁.right_mem, hlink₁.ne.symm⟩).trans
      ((Graph.IsLink.reachable (e := .inr (.inl (cyclicShift t i₀ m, b)))
        ((Graph.deleteEdges_isLink ..).mpr ⟨Or.inl ⟨rfl, rfl⟩, hconn m (Nat.lt_succ_self m)⟩)).trans
        (reachable_copy_vertexReplacement hlink₁ hlink₂ hlink₃ (cyclicShift t i₀ (m + 1), b)
          (Graph.isEdgeReachable_def.mp (hG2.isEdgeReachable hv₂ hy') (hint (m + 1) le_rfl))))

/-- If every copy on rim `b` has `< 2` deleted internal edges and at most `1` rim edge on side `b`
is in `F`, then all vertices on rim `b` are mutually reachable in `H.deleteEdges F`. -/
private theorem reachable_rim_of_encard_lt_two {t : ℕ} [NeZero t] {G : Graph α β} [G.Loopless]
    {v₀ v₁ v₂ v₃ : α} {e₁ e₂ e₃ : β} (hlink₁ : G.IsLink e₁ v₀ v₁)
    (hlink₂ : G.IsLink e₂ v₀ v₂) (hlink₃ : G.IsLink e₃ v₀ v₃)
    (hG2 : (G.deleteVerts {v₀}).IsEdgeConnected 2)
    {F : Set (((Fin t × Bool) × β) ⊕ ((Fin t × Bool) ⊕ Fin t))} (b : Bool)
    (hint : ∀ i : Fin t, {e | .inl ((i, b), e) ∈ F}.encard < 2)
    (hrim : {f ∈ F | ∃ i : Fin t, f = .inr (.inl (i, b))}.encard < 2)
    {i j : Fin t} {x y : α} (hx : x ∈ V(G) \ {v₀}) (hy : y ∈ V(G) \ {v₀}) :
    ((vertexReplacementGraph t G v₀ v₁ v₂ v₃ hlink₁ hlink₂ hlink₃).deleteEdges F).Reachable
      ((i, b), x) ((j, b), y) := by
  have hv₁ : v₁ ∈ V(G) \ {v₀} := ⟨hlink₁.right_mem, hlink₁.ne.symm⟩
  have hsub := Set.encard_le_one_iff_subsingleton.mp (ENat.lt_two_iff.mp hrim)
  by_cases hne : {f ∈ F | ∃ i : Fin t, f = .inr (.inl (i, b))}.Nonempty
  · obtain ⟨_, hfF, i₀, rfl⟩ := hne
    have hbase (l : Fin t) {z : α} (hz : z ∈ V(G) \ {v₀}) :
        ((vertexReplacementGraph t G v₀ v₁ v₂ v₃ hlink₁ hlink₂ hlink₃).deleteEdges F).Reachable
          ((cyclicNext t i₀, b), v₁) ((l, b), z) := by
      obtain ⟨m, hm, rfl⟩ := exists_cyclicShift_lt t (cyclicNext t i₀) l
      refine reachable_rimShift_vertexReplacement hlink₁ hlink₂ hlink₃ hG2 (cyclicNext t i₀) b m
        (fun k _ ↦ hint _) (fun k hk hf' ↦ ?_) hv₁ hz
      exact cyclicShift_cyclicNext_ne i₀ (by omega)
        (Prod.mk.inj (Sum.inl.inj (Sum.inr.inj (hsub ⟨hf', _, rfl⟩ ⟨hfF, i₀, rfl⟩)))).1
    exact (hbase i hx).symm.trans (hbase j hy)
  · rw [Set.not_nonempty_iff_eq_empty] at hne
    obtain ⟨m, _, rfl⟩ := exists_cyclicShift_lt t i j
    refine reachable_rimShift_vertexReplacement hlink₁ hlink₂ hlink₃ hG2 i b m
      (fun k _ ↦ hint _) (fun k _ hf' ↦ ?_) hx hy
    have hmem : (.inr (.inl (cyclicShift t i k, b)) :
        ((Fin t × Bool) × β) ⊕ ((Fin t × Bool) ⊕ Fin t)) ∈
        {f ∈ F | ∃ i : Fin t, f = .inr (.inl (i, b))} := ⟨hf', _, rfl⟩
    rw [hne] at hmem; exact hmem

/-- Reaching an intact copy `cb` from `((i₀, !b₀), v₃)` when rim `!b₀` is intact and rung `cb.1`
is not in `F`. -/
private theorem reachable_via_opposite_rim {t : ℕ} [NeZero t] {G : Graph α β} [G.Loopless]
    {v₀ v₁ v₂ v₃ : α} {e₁ e₂ e₃ : β} (hlink₁ : G.IsLink e₁ v₀ v₁)
    (hlink₂ : G.IsLink e₂ v₀ v₂) (hlink₃ : G.IsLink e₃ v₀ v₃)
    (hG2 : (G.deleteVerts {v₀}).IsEdgeConnected 2)
    {F : Set (((Fin t × Bool) × β) ⊕ ((Fin t × Bool) ⊕ Fin t))} (i₀ : Fin t) (b₀ : Bool)
    (hint_opp : ∀ j : Fin t, {e | .inl ((j, !b₀), e) ∈ F}.encard < 2)
    (hrim_opp : {f ∈ F | ∃ i : Fin t, f = .inr (.inl (i, !b₀))}.encard < 2)
    {cb : Fin t × Bool} (hcb_int : {e | .inl (cb, e) ∈ F}.encard < 2)
    (hrung_cb : .inr (.inr cb.1) ∉ F) {x : α} (hx : x ∈ V(G) \ {v₀}) :
    ((vertexReplacementGraph t G v₀ v₁ v₂ v₃ hlink₁ hlink₂ hlink₃).deleteEdges F).Reachable
      ((i₀, !b₀), v₃) (cb, x) := by
  have hv₃ : v₃ ∈ V(G) \ {v₀} := ⟨hlink₃.right_mem, hlink₃.ne.symm⟩
  rcases cb with ⟨i, b⟩
  by_cases hb : b = !b₀
  · rw [hb]
    exact reachable_rim_of_encard_lt_two hlink₁ hlink₂ hlink₃ hG2 (!b₀) hint_opp hrim_opp hv₃ hx
  · have hb' : b = b₀ := by cases b <;> cases b₀ <;> simp_all
    rw [hb'] at hcb_int ⊢
    refine (reachable_rim_of_encard_lt_two hlink₁ hlink₂ hlink₃ hG2 (!b₀)
      hint_opp hrim_opp hv₃ hv₃ (i := i₀) (j := i)).trans ?_
    have h2 : ((vertexReplacementGraph t G v₀ v₁ v₂ v₃ hlink₁ hlink₂ hlink₃).deleteEdges
        F).Reachable ((i, !b₀), v₃) ((i, b₀), v₃) := by
      refine Graph.IsLink.reachable (e := .inr (.inr i)) ?_
      rw [Graph.deleteEdges_isLink, vertexReplacementGraph_isLink_inr_inr]
      cases b₀ <;> exact ⟨by simp, hrung_cb⟩
    exact h2.trans (reachable_copy_vertexReplacement hlink₁ hlink₂ hlink₃ (i, b₀)
      (Graph.isEdgeReachable_def.mp (hG2.isEdgeReachable
        ((Graph.vertexSet_deleteVerts G {v₀}).symm ▸ hv₃)
        ((Graph.vertexSet_deleteVerts G {v₀}).symm ▸ hx)) hcb_int))

/-- If `G` is a simple `3`-vertex-connected cubic multigraph and `3 ≤ t`, then
`vertexReplacementGraph t G v₀ v₁ v₂ v₃ hlink₁ hlink₂ hlink₃` is `3`-edge-connected. -/
theorem isEdgeConnected_three_vertexReplacementGraph {t : ℕ} [NeZero t] {G : Graph α β}
    [G.Simple] {v₀ v₁ v₂ v₃ : α} {e₁ e₂ e₃ : β}
    (hlink₁ : G.IsLink e₁ v₀ v₁) (hlink₂ : G.IsLink e₂ v₀ v₂) (hlink₃ : G.IsLink e₃ v₀ v₃)
    (hv₁₂ : v₁ ≠ v₂) (hv₁₃ : v₁ ≠ v₃) (hv₂₃ : v₂ ≠ v₃)
    (hinc : G.incidenceSet v₀ = {e₁, e₂, e₃})
    (hvc : G.IsVertexConnected 3) (ht : 3 ≤ t) :
    (vertexReplacementGraph t G v₀ v₁ v₂ v₃ hlink₁ hlink₂ hlink₃).IsEdgeConnected 3 := by
  let H := vertexReplacementGraph t G v₀ v₁ v₂ v₃ hlink₁ hlink₂ hlink₃
  have hv₁ : v₁ ∈ V(G) \ {v₀} := ⟨hlink₁.right_mem, hlink₁.ne.symm⟩
  have hv₂ : v₂ ∈ V(G) \ {v₀} := ⟨hlink₂.right_mem, hlink₂.ne.symm⟩
  have hv₃ : v₃ ∈ V(G) \ {v₀} := ⟨hlink₃.right_mem, hlink₃.ne.symm⟩
  have hVne : V(H).Nonempty := ⟨((0, false), v₁), hv₁⟩
  have hG2 : (G.deleteVerts {v₀}).IsEdgeConnected 2 :=
    isEdgeConnected_two_deleteVerts_singleton hlink₁ hlink₂ hlink₃ hv₁₂ hv₁₃ hv₂₃ hvc
  rw [Graph.isEdgeConnected_iff_forall_connected hVne]
  intro F hF
  by_cases hcopy : ∀ cb : Fin t × Bool, {e | .inl (cb, e) ∈ F}.encard < 2
  · have hrim_or (b : Bool) :
        {f ∈ F | ∃ i : Fin t, f = .inr (.inl (i, b))}.encard < 2 ∨
          F ⊆ {f ∈ F | ∃ i : Fin t, f = .inr (.inl (i, b))} :=
      encard_lt_two_or_subset_of_encard_lt_three hF (fun _ h ↦ h.1)
    have hfrom_sub (b₀ : Bool) (hF_b₀ : F ⊆ {f ∈ F | ∃ i : Fin t, f = .inr (.inl (i, b₀))}) :
        ∀ (cb : Fin t × Bool) {x : α}, x ∈ V(G) \ {v₀} →
          (H.deleteEdges F).Reachable ((0, !b₀), v₃) (cb, x) := by
      have hrim_opp : {f ∈ F | ∃ i : Fin t, f = .inr (.inl (i, !b₀))}.encard < 2 := by
        have hemp : {f ∈ F | ∃ i : Fin t, f = .inr (.inl (i, !b₀))} = ∅ := by
          ext f; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and,
            not_exists]
          intro hf i rfl; obtain ⟨_, j, h⟩ := hF_b₀ hf
          exact Bool.not_ne_self b₀ (Prod.mk.inj (Sum.inl.inj (Sum.inr.inj h))).2
        rw [hemp, Set.encard_empty]; decide
      have hrung_not (i : Fin t) : .inr (.inr i) ∉ F := fun hf ↦ by
        obtain ⟨_, _, h⟩ := hF_b₀ hf; exact Sum.inr_ne_inl (Sum.inr.inj h)
      exact fun cb _ hx ↦ reachable_via_opposite_rim hlink₁ hlink₂ hlink₃ hG2 0 b₀
        (fun j ↦ hcopy (j, !b₀)) hrim_opp (hcopy cb) (hrung_not cb.1) hx
    rw [Graph.connected_iff_forall_reachable]
    refine ⟨hVne, fun ⟨cb₁, x⟩ ⟨cb₂, y⟩ hx hy ↦ ?_⟩
    rcases hrim_or false with hfalse | hF_false
    · rcases hrim_or true with htrue | hF_true
      · have hex_rung : ∃ i : Fin t, .inr (.inr i) ∉ F := by
          by_contra! hall_rung
          have hinj : Function.Injective (fun i : Fin t ↦
              (.inr (.inr i) : ((Fin t × Bool) × β) ⊕ ((Fin t × Bool) ⊕ Fin t))) :=
            fun _ _ h ↦ Sum.inr.inj (Sum.inr.inj h)
          have hle : (t : ℕ∞) ≤ F.encard := by
            have hcard_univ : (Set.univ : Set (Fin t)).encard = t := by simp
            rw [← hcard_univ, ← hinj.encard_image]
            exact Set.encard_le_encard (by rintro _ ⟨i, -, rfl⟩; exact hall_rung i)
          have ht3 : (3 : ℕ∞) ≤ (t : ℕ∞) := by exact_mod_cast ht
          exact not_lt_of_ge (ht3.trans hle) hF
        obtain ⟨i_r, hi_r⟩ := hex_rung
        have hbase (cb : Fin t × Bool) {z : α} (hz : z ∈ V(G) \ {v₀}) :
            (H.deleteEdges F).Reachable ((i_r, false), v₃) (cb, z) := by
          rcases cb with ⟨i, (_ | _)⟩
          · exact reachable_rim_of_encard_lt_two hlink₁ hlink₂ hlink₃ hG2 false
              (fun j ↦ hcopy (j, false)) hfalse hv₃ hz
          · exact (Graph.IsLink.reachable (e := .inr (.inr i_r))
              ((Graph.deleteEdges_isLink ..).mpr ⟨Or.inl ⟨rfl, rfl⟩, hi_r⟩)).trans
              (reachable_rim_of_encard_lt_two hlink₁ hlink₂ hlink₃ hG2 true
                (fun j ↦ hcopy (j, true)) htrue hv₃ hz)
        exact (hbase cb₁ hx).symm.trans (hbase cb₂ hy)
      · exact (hfrom_sub true hF_true cb₁ hx).symm.trans (hfrom_sub true hF_true cb₂ hy)
    · exact (hfrom_sub false hF_false cb₁ hx).symm.trans (hfrom_sub false hF_false cb₂ hy)
  · push Not at hcopy
    obtain ⟨cb₀, hcb₀⟩ := hcopy
    let B₀ : Set (((Fin t × Bool) × β) ⊕ ((Fin t × Bool) ⊕ Fin t)) :=
      {f ∈ F | ∃ e : β, f = .inl (cb₀, e)}
    have hinj : Function.Injective (fun e : β ↦
        (.inl (cb₀, e) : ((Fin t × Bool) × β) ⊕ ((Fin t × Bool) ⊕ Fin t))) :=
      fun _ _ h ↦ (Prod.mk.inj (Sum.inl.inj h)).2
    have hB₀_eq : B₀ = (fun e ↦ .inl (cb₀, e)) '' {e | .inl (cb₀, e) ∈ F} := by
      ext f; simp only [B₀, Set.mem_ofPred_eq, Set.mem_image]
      refine ⟨?_, ?_⟩
      · rintro ⟨hf, e, rfl⟩; exact ⟨e, hf, rfl⟩
      · rintro ⟨e, hf, rfl⟩; exact ⟨hf, e, rfl⟩
    have hB₀_ge : ¬ B₀.encard < 2 := by rw [hB₀_eq, hinj.encard_image]; exact not_lt.mpr hcb₀
    have hF_sub : F ⊆ B₀ :=
      (encard_lt_two_or_subset_of_encard_lt_three (B := B₀) hF
        (fun _ (h : _ ∧ _) ↦ h.1)).resolve_left hB₀_ge
    have hnotF_inr (r : (Fin t × Bool) ⊕ Fin t) :
        (.inr r : ((Fin t × Bool) × β) ⊕ ((Fin t × Bool) ⊕ Fin t)) ∉ F := fun hr ↦ by
      obtain ⟨_, _, h⟩ := hF_sub hr; exact Sum.inr_ne_inl h
    have hcopy_ne {cb : Fin t × Bool} (hne : cb ≠ cb₀) :
        {e | .inl (cb, e) ∈ F}.encard < 2 := by
      have hemp : {e | .inl (cb, e) ∈ F} = ∅ := by
        ext e; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
        intro hf; obtain ⟨_, _, h⟩ := hF_sub hf; exact hne (Prod.mk.inj (Sum.inl.inj h)).1
      rw [hemp, Set.encard_empty]; decide
    have hrim_not : {f ∈ F | ∃ i : Fin t, f = .inr (.inl (i, !cb₀.2))}.encard < 2 := by
      have hemp : {f ∈ F | ∃ i : Fin t, f = .inr (.inl (i, !cb₀.2))} = ∅ := by
        ext f; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and,
          not_exists]
        intro hf _ rfl; exact hnotF_inr _ hf
      rw [hemp, Set.encard_empty]; decide
    have hother {cb : Fin t × Bool} (hne : cb ≠ cb₀) {x : α} (hx : x ∈ V(G) \ {v₀}) :
        (H.deleteEdges F).Reachable ((cb₀.1, !cb₀.2), v₃) (cb, x) :=
      reachable_via_opposite_rim hlink₁ hlink₂ hlink₃ hG2 cb₀.1 cb₀.2
        (fun j ↦ hcopy_ne fun h ↦ Bool.not_ne_self cb₀.2 (Prod.mk.inj h).2)
        hrim_not (hcopy_ne hne) (hnotF_inr _) hx
    have ht2 : 2 ≤ t := by omega
    have hport₁ : (H.deleteEdges F).Reachable ((cb₀.1, !cb₀.2), v₃) (cb₀, v₁) :=
      (hother (fun h ↦ cyclicNext_ne_self ht2 cb₀.1 (Prod.mk.inj h).1) hv₂).trans
        (Graph.IsLink.reachable (e := .inr (.inl cb₀))
          ((Graph.deleteEdges_isLink ..).mpr ⟨.inr ⟨rfl, rfl⟩, hnotF_inr _⟩))
    have hport₂ : (H.deleteEdges F).Reachable ((cb₀.1, !cb₀.2), v₃) (cb₀, v₂) :=
      (hother (fun h ↦ cyclicPrev_ne_self ht2 cb₀.1 (Prod.mk.inj h).1) hv₁).trans
        (Graph.IsLink.reachable (e := .inr (.inl (cyclicPrev t cb₀.1, cb₀.2)))
          ((Graph.deleteEdges_isLink ..).mpr ⟨.inl ⟨rfl, by simp⟩, hnotF_inr _⟩))
    have hport₃ : (H.deleteEdges F).Reachable ((cb₀.1, !cb₀.2), v₃) (cb₀, v₃) := by
      refine Graph.IsLink.reachable (e := .inr (.inr cb₀.1)) ?_
      rw [Graph.deleteEdges_isLink, vertexReplacementGraph_isLink_inr_inr]
      rcases cb₀ with ⟨i₀, (_ | _)⟩ <;> exact ⟨by simp, hnotF_inr _⟩
    have hall (cb : Fin t × Bool) {x : α} (hx : x ∈ V(G) \ {v₀}) :
        (H.deleteEdges F).Reachable ((cb₀.1, !cb₀.2), v₃) (cb, x) := by
      by_cases hcb : cb = cb₀
      · subst hcb
        have hF₀ : {e | .inl (cb, e) ∈ F}.encard < 3 := by
          rw [← hinj.encard_image, ← hB₀_eq]
          exact lt_of_le_of_lt (Set.encard_le_encard (fun _ h ↦ h.1)) hF
        rcases reachable_port_deleteVerts_deleteEdges hlink₁ hlink₂ hlink₃ hinc
          hvc.isEdgeConnected hx hF₀ with h1 | h2 | h3
        · exact hport₁.trans (reachable_copy_vertexReplacement hlink₁ hlink₂ hlink₃ cb h1).symm
        · exact hport₂.trans (reachable_copy_vertexReplacement hlink₁ hlink₂ hlink₃ cb h2).symm
        · exact hport₃.trans (reachable_copy_vertexReplacement hlink₁ hlink₂ hlink₃ cb h3).symm
      · exact hother hcb hx
    rw [Graph.connected_iff_forall_reachable]
    exact ⟨hVne, fun ⟨cb₁, x⟩ ⟨cb₂, y⟩ hx hy ↦ (hall cb₁ hx).symm.trans (hall cb₂ hy)⟩

/-- If `G` is a simple `3`-vertex-connected cubic multigraph and `3 ≤ t`, then
`vertexReplacementGraph t G v₀ v₁ v₂ v₃ hlink₁ hlink₂ hlink₃` is `3`-vertex-connected. -/
theorem isVertexConnected_three_vertexReplacementGraph {t : ℕ} [NeZero t] {G : Graph α β}
    [G.Simple] (hreg : G.IsRegularOfDegree 3) {v₀ v₁ v₂ v₃ : α} {e₁ e₂ e₃ : β}
    (hlink₁ : G.IsLink e₁ v₀ v₁) (hlink₂ : G.IsLink e₂ v₀ v₂) (hlink₃ : G.IsLink e₃ v₀ v₃)
    (hv₁₂ : v₁ ≠ v₂) (hv₁₃ : v₁ ≠ v₃) (hv₂₃ : v₂ ≠ v₃)
    (hinc : G.incidenceSet v₀ = {e₁, e₂, e₃})
    (hvc : G.IsVertexConnected 3) (ht : 3 ≤ t) :
    (vertexReplacementGraph t G v₀ v₁ v₂ v₃ hlink₁ hlink₂ hlink₃).IsVertexConnected 3 := by
  let _ : (vertexReplacementGraph t G v₀ v₁ v₂ v₃ hlink₁ hlink₂ hlink₃).Loopless :=
    loopless_vertexReplacementGraph hlink₁ hlink₂ hlink₃ hv₁₂
  have hregH := isRegularOfDegree_three_vertexReplacementGraph (t := t) hreg
    hlink₁ hlink₂ hlink₃ hv₁₂ hv₁₃ hv₂₃ hinc
  rw [isVertexConnected_three_iff_isEdgeConnected_three hregH]
  refine ⟨?_, isEdgeConnected_three_vertexReplacementGraph hlink₁ hlink₂ hlink₃
    hv₁₂ hv₁₃ hv₂₃ hinc hvc ht⟩
  let f : Fin 3 → V(vertexReplacementGraph t G v₀ v₁ v₂ v₃ hlink₁ hlink₂ hlink₃)
    | 0 => ⟨((0, false), v₁), hlink₁.right_mem, hlink₁.ne.symm⟩
    | 1 => ⟨((0, false), v₂), hlink₂.right_mem, hlink₂.ne.symm⟩
    | 2 => ⟨((0, false), v₃), hlink₃.right_mem, hlink₃.ne.symm⟩
  have hf : Function.Injective f := by
    intro i j hij
    have hval : (f i).1.2 = (f j).1.2 := congrArg (fun z ↦ z.1.2) hij
    fin_cases i <;> fin_cases j <;> first | rfl | (dsimp [f] at hval; exfalso; tauto)
  simpa using ENat.card_le_card_of_injective hf

end Papers.arxiv_2104_09241


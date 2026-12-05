module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: M. Einollahzadeh, M. A. Nematollahi, "An
   improved lower bound for the Seidel energy of tree graphs", arXiv:2109.04826,
   https://arxiv.org/abs/2109.04826. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SpectralGraph.InducedInterlacing
public import PaperLib.Combinatorics.SpectralGraph.SeidelEnergy
public import Mathlib.Combinatorics.SimpleGraph.Hasse

import Mathlib.Combinatorics.SimpleGraph.Finite

/-!
# Core Definitions for the Seidel Energy Lower Bound of Tree Graphs

This module introduces the paper-specific combinatorial definitions and auxiliary spectral
quantities used throughout the formalization of M. Einollahzadeh and M. A. Nematollahi,
*"An improved lower bound for the Seidel energy of tree graphs"* (`arXiv:2109.04826v1`):

- **Cross-edges, odd pairs, odd sets, and the odd-set graph `Λ(G)`**:
  `crossEdges`, `IsOddPair`, `oddPairCount`, `IsOddSet`, `oddSetGraph`, `oddSetDegree`, together
  with pairwise parity characterizations (`isOddPair_pair_iff`, `oddSetGraph_adj_iff_exists_pair`,
  `not_oddSetGraph_adj_iff`) and Seidel-switching invariance (`isOddPair_seidelSwitch`,
  `oddPairCount_seidelSwitch`, `oddSetGraph_seidelSwitch`).
- **Adjacent-leaf parameter `D(T)` and special tree families**:
  `adjLeafCount`, `maxAdjLeaves`, `IsStarGraph`, `IsCase1Pair`, `IsCase2Pair`, `IsCase3Pair`,
  `IsType1Tree`, and `IsType2Tree`.
- **Auxiliary spectral functionals**:
  `seidelSmallDeficit` (`D_-(G) = ∑ max(0, 1 - |θᵢ|)`) and `bipartiteExcess`
  (`B(G) = ∑_{i ≥ 1} max(0, 2 αᵢ - 1)`).

## Source correspondence

Corresponds to Section 1 and Section 2 of
`An_improved_lower_bound_for_the_Seidel_energy_of_tree_graphs.tex`
(`arXiv:2109.04826v1`):
- Section 1 (odd pairs, `s(G)`, odd sets, `Λ(G)`, `λ(v)`, switching invariance):
  `crossEdges`, `IsOddPair`, `oddPairCount`, `IsOddSet`, `oddSetGraph`, `oddSetDegree`,
  `isOddPair_seidelSwitch`, `oddPairCount_seidelSwitch`, `oddSetGraph_seidelSwitch`.
- Section 2 (Lemma `\ref{nl-1}` cases, Definition 3 `D(T)`, Type 1 and Type 2 trees):
  `IsCase1Pair`, `IsCase2Pair`, `IsCase3Pair`, `adjLeafCount`, `maxAdjLeaves`, `IsStarGraph`,
  `IsType1Tree`, `IsType2Tree`.

## Formalization Notes

None.
-/

public section

open SimpleGraph

namespace Papers.arxiv_2109_04826

/-! ### 1. Cross-Edges, Odd Pairs, Odd Sets, and the Odd-Set Graph `Λ(G)` -/

section OddPairs

variable {V : Type*}

/-- The finite set `E(X, Y)` of edges of `G` with one endpoint in `X` and the other in `Y`. -/
def crossEdges (G : SimpleGraph V) [DecidableRel G.Adj] [DecidableEq V]
    (X Y : Finset V) : Finset (Sym2 V) :=
  ((X ×ˢ Y).filter fun p ↦ G.Adj p.1 p.2).image fun p ↦ s(p.1, p.2)

/-- Definitional expansion of `crossEdges`. -/
theorem crossEdges_def (G : SimpleGraph V) [DecidableRel G.Adj] [DecidableEq V]
    (X Y : Finset V) :
    crossEdges G X Y = ((X ×ˢ Y).filter fun p ↦ G.Adj p.1 p.2).image fun p ↦ s(p.1, p.2) := by
  rfl

/-- `crossEdges G X Y` is symmetric in `X` and `Y`. -/
theorem crossEdges_comm (G : SimpleGraph V) [DecidableRel G.Adj] [DecidableEq V]
    (X Y : Finset V) :
    crossEdges G X Y = crossEdges G Y X := by
  ext e
  simp only [crossEdges_def, Finset.mem_image, Finset.mem_filter, Finset.mem_product, Prod.exists]
  constructor
  · rintro ⟨a, b, ⟨⟨ha, hb⟩, hab⟩, rfl⟩
    exact ⟨b, a, ⟨⟨hb, ha⟩, hab.symm⟩, Sym2.eq_swap⟩
  · rintro ⟨b, a, ⟨⟨hb, ha⟩, hba⟩, rfl⟩
    exact ⟨a, b, ⟨⟨ha, hb⟩, hba.symm⟩, Sym2.eq_swap⟩

/-- For disjoint finite vertex sets `X` and `Y`, `#E(X, Y)` equals the number of adjacent ordered
pairs in `X × Y`. -/
theorem card_crossEdges_of_disjoint (G : SimpleGraph V) [DecidableRel G.Adj] [DecidableEq V]
    {X Y : Finset V} (hXY : Disjoint X Y) :
    (crossEdges G X Y).card = ((X ×ˢ Y).filter fun p ↦ G.Adj p.1 p.2).card := by
  rw [crossEdges_def]
  refine Finset.card_image_of_injOn fun p hp q hq hpq ↦ ?_
  simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_product] at hp hq
  rcases Sym2.eq_iff.mp hpq with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact Prod.ext h1 h2
  · exfalso
    exact Finset.disjoint_left.mp hXY hp.1.1 (h1 ▸ hq.1.2)

/-- For disjoint two-element sets `{u, v}` and `{x, y}`, `#E({u, v}, {x, y})` is the sum of the four
edge indicators between `{u, v}` and `{x, y}`. -/
theorem card_crossEdges_pair (G : SimpleGraph V) [DecidableRel G.Adj] [DecidableEq V]
    {u v x y : V} (huv : u ≠ v) (hxy : x ≠ y)
    (hux : u ≠ x) (huy : u ≠ y) (hvx : v ≠ x) (hvy : v ≠ y) :
    (crossEdges G {u, v} {x, y}).card =
      (if G.Adj u x then 1 else 0) + (if G.Adj u y then 1 else 0) +
        (if G.Adj v x then 1 else 0) + (if G.Adj v y then 1 else 0) := by
  have hdisj : Disjoint ({u, v} : Finset V) {x, y} := by
    rw [Finset.disjoint_left]
    intro z hzu hzx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hzu hzx
    rcases hzu with rfl | rfl <;> rcases hzx with rfl | rfl <;> contradiction
  rw [card_crossEdges_of_disjoint G hdisj, Finset.card_filter, Finset.sum_product,
    Finset.sum_pair huv, Finset.sum_pair hxy, Finset.sum_pair hxy]
  dsimp only
  omega

/-- An ordered pair `(X, Y)` of disjoint two-element subsets of `V` is an **odd pair** of `G` if
`#E(X, Y)` is odd (hence equal to `1` or `3`). -/
def IsOddPair (G : SimpleGraph V) [DecidableRel G.Adj] [DecidableEq V]
    (X Y : Finset V) : Prop :=
  Disjoint X Y ∧ X.card = 2 ∧ Y.card = 2 ∧ Odd (crossEdges G X Y).card

/-- Definitional expansion of `IsOddPair`. -/
theorem isOddPair_def (G : SimpleGraph V) [DecidableRel G.Adj] [DecidableEq V]
    (X Y : Finset V) :
    IsOddPair G X Y ↔ Disjoint X Y ∧ X.card = 2 ∧ Y.card = 2 ∧ Odd (crossEdges G X Y).card := by
  rfl

/-- Decidability of `IsOddPair`. -/
instance instDecidableIsOddPair (G : SimpleGraph V) [DecidableRel G.Adj] [DecidableEq V]
    (X Y : Finset V) : Decidable (IsOddPair G X Y) :=
  decidable_of_iff' _ (isOddPair_def G X Y)

/-- The odd-pair relation is symmetric in `X` and `Y`. -/
theorem isOddPair_comm (G : SimpleGraph V) [DecidableRel G.Adj] [DecidableEq V]
    (X Y : Finset V) :
    IsOddPair G X Y ↔ IsOddPair G Y X := by
  simp only [isOddPair_def, disjoint_comm, crossEdges_comm G X Y]
  tauto

private lemma odd_four_indicators (a b c d : Prop)
    [Decidable a] [Decidable b] [Decidable c] [Decidable d] :
    Odd ((if a then 1 else 0) + (if b then 1 else 0) +
        (if c then 1 else 0) + (if d then 1 else 0)) ↔
      ((a ↔ c) ↔ ¬ (b ↔ d)) := by
  by_cases ha : a <;> by_cases hb : b <;> by_cases hc : c <;> by_cases hd : d <;>
    simp only [ha, hb, hc, hd, ↓reduceIte, iff_true, iff_false,
      not_true_eq_false, not_false_eq_true] <;>
    decide

/-- Pairwise parity characterization of `IsOddPair G {u, v} {x, y}`: for four pairwise distinct
vertices `u, v, x, y`, `({u, v}, {x, y})` is an odd pair if and only if `x` and `y` have opposite
adjacency parities to `{u, v}`. -/
theorem isOddPair_pair_iff (G : SimpleGraph V) [DecidableRel G.Adj] [DecidableEq V]
    {u v x y : V} (huv : u ≠ v) (hxy : x ≠ y)
    (hux : u ≠ x) (huy : u ≠ y) (hvx : v ≠ x) (hvy : v ≠ y) :
    IsOddPair G {u, v} {x, y} ↔
      ((G.Adj u x ↔ G.Adj v x) ↔ ¬ (G.Adj u y ↔ G.Adj v y)) := by
  have hdisj : Disjoint ({u, v} : Finset V) {x, y} := by
    rw [Finset.disjoint_left]
    intro z hzu hzx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hzu hzx
    rcases hzu with rfl | rfl <;> rcases hzx with rfl | rfl <;> contradiction
  rw [isOddPair_def, card_crossEdges_pair G huv hxy hux huy hvx hvy]
  have hc1 : ({u, v} : Finset V).card = 2 := Finset.card_pair huv
  have hc2 : ({x, y} : Finset V).card = 2 := Finset.card_pair hxy
  simp only [hdisj, hc1, hc2, true_and]
  exact odd_four_indicators (G.Adj u x) (G.Adj u y) (G.Adj v x) (G.Adj v y)

private lemma switch_parity_iff (p q r s a b c d : Prop) :
    ((((p ↔ r) ↔ a) ↔ ((q ↔ r) ↔ b)) ↔ ¬ (((p ↔ s) ↔ c) ↔ ((q ↔ s) ↔ d))) ↔
      ((a ↔ b) ↔ ¬ (c ↔ d)) := by
  have h1 (x y z w : Prop) : ((x ↔ z) ↔ (y ↔ w)) ↔ ((x ↔ y) ↔ (z ↔ w)) := by tauto
  have h2 (x y z : Prop) : ((x ↔ z) ↔ (y ↔ z)) ↔ (x ↔ y) := by tauto
  rw [h1 (p ↔ r) (q ↔ r) a b, h2 p q r, h1 (p ↔ s) (q ↔ s) c d, h2 p q s]
  tauto

private lemma disjoint_pair_ne {u v x y : V} [DecidableEq V]
    (hdisj : Disjoint ({u, v} : Finset V) {x, y}) :
    u ≠ x ∧ u ≠ y ∧ v ≠ x ∧ v ≠ y := by
  have hu : u ∈ ({u, v} : Finset V) := Finset.mem_insert_self u {v}
  have hv : v ∈ ({u, v} : Finset V) := Finset.mem_insert_of_mem (Finset.mem_singleton_self v)
  refine ⟨?_, ?_, ?_, ?_⟩ <;> intro e <;> subst e
  · exact Finset.disjoint_left.mp hdisj hu (Finset.mem_insert_self _ _)
  · exact Finset.disjoint_left.mp hdisj hu (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
  · exact Finset.disjoint_left.mp hdisj hv (Finset.mem_insert_self _ _)
  · exact Finset.disjoint_left.mp hdisj hv (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))

/-- Seidel switching preserves every odd pair of `G`. -/
theorem isOddPair_seidelSwitch (G : SimpleGraph V) (S : Set V) [DecidableRel G.Adj]
    [DecidableRel (G.seidelSwitch S).Adj] [DecidableEq V] (X Y : Finset V) :
    IsOddPair (G.seidelSwitch S) X Y ↔ IsOddPair G X Y := by
  have hpair :
      ∀ {u v x y : V}, u ≠ v → x ≠ y → u ≠ x → u ≠ y → v ≠ x → v ≠ y →
        (IsOddPair (G.seidelSwitch S) {u, v} {x, y} ↔ IsOddPair G {u, v} {x, y}) := by
    intro u v x y huv hxy hux huy hvx hvy
    rw [isOddPair_pair_iff (G.seidelSwitch S) huv hxy hux huy hvx hvy,
      isOddPair_pair_iff G huv hxy hux huy hvx hvy]
    simp only [seidelSwitch_adj, hux, huy, hvx, hvy, ne_eq, not_false_eq_true, true_and]
    exact switch_parity_iff (u ∈ S) (v ∈ S) (x ∈ S) (y ∈ S)
      (G.Adj u x) (G.Adj v x) (G.Adj u y) (G.Adj v y)
  constructor <;> intro h
  · obtain ⟨hdisj, hX, hY, _⟩ := (isOddPair_def _ _ _).mp h
    obtain ⟨u, v, huv, rfl⟩ := Finset.card_eq_two.mp hX
    obtain ⟨x, y, hxy, rfl⟩ := Finset.card_eq_two.mp hY
    obtain ⟨hux, huy, hvx, hvy⟩ := disjoint_pair_ne hdisj
    exact (hpair huv hxy hux huy hvx hvy).mp h
  · obtain ⟨hdisj, hX, hY, _⟩ := (isOddPair_def _ _ _).mp h
    obtain ⟨u, v, huv, rfl⟩ := Finset.card_eq_two.mp hX
    obtain ⟨x, y, hxy, rfl⟩ := Finset.card_eq_two.mp hY
    obtain ⟨hux, huy, hvx, hvy⟩ := disjoint_pair_ne hdisj
    exact (hpair huv hxy hux huy hvx hvy).mpr h

/-- The number `s(G)` of ordered odd pairs `(X, Y)` in a finite simple graph `G`. -/
def oddPairCount (G : SimpleGraph V) [Fintype V] [DecidableEq V] [DecidableRel G.Adj] : ℕ :=
  (Finset.univ.filter fun p : Finset V × Finset V ↦ IsOddPair G p.1 p.2).card

/-- Definitional expansion of `oddPairCount`. -/
theorem oddPairCount_def (G : SimpleGraph V) [Fintype V] [DecidableEq V] [DecidableRel G.Adj] :
    oddPairCount G =
      (Finset.univ.filter fun p : Finset V × Finset V ↦ IsOddPair G p.1 p.2).card := by
  rfl

/-- Seidel switching leaves `oddPairCount G` unchanged. -/
theorem oddPairCount_seidelSwitch (G : SimpleGraph V) (S : Set V) [Fintype V] [DecidableEq V]
    [DecidableRel G.Adj] [DecidableRel (G.seidelSwitch S).Adj] :
    oddPairCount (G.seidelSwitch S) = oddPairCount G := by
  simp only [oddPairCount_def, isOddPair_seidelSwitch]

/-- A subset `X` of `V` is an **odd set** of `G` if `X` is the first component of an odd pair of
`G`. -/
def IsOddSet (G : SimpleGraph V) [DecidableRel G.Adj] [DecidableEq V] (X : Finset V) : Prop :=
  ∃ Y : Finset V, IsOddPair G X Y

/-- Definitional expansion of `IsOddSet`. -/
theorem isOddSet_def (G : SimpleGraph V) [DecidableRel G.Adj] [DecidableEq V] (X : Finset V) :
    IsOddSet G X ↔ ∃ Y : Finset V, IsOddPair G X Y := by
  rfl

/-- Decidability of `IsOddSet` on a finite vertex type. -/
instance instDecidableIsOddSet (G : SimpleGraph V) [Fintype V] [DecidableEq V]
    [DecidableRel G.Adj] (X : Finset V) : Decidable (IsOddSet G X) :=
  decidable_of_iff' _ (isOddSet_def G X)

/-- The **odd-set graph** `Λ(G)` on the same vertex set `V` as `G`, in which distinct `u, v : V`
are adjacent if and only if `{u, v}` is an odd set of `G`. -/
def oddSetGraph (G : SimpleGraph V) [DecidableRel G.Adj] [DecidableEq V] : SimpleGraph V where
  Adj u v := u ≠ v ∧ IsOddSet G {u, v}
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, by simpa [Finset.pair_comm] using h.2⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

/-- Adjacency in `oddSetGraph G` (`Λ(G)`). -/
@[simp]
theorem oddSetGraph_adj (G : SimpleGraph V) [DecidableRel G.Adj] [DecidableEq V] (u v : V) :
    (oddSetGraph G).Adj u v ↔ u ≠ v ∧ IsOddSet G {u, v} := by
  rfl

/-- Decidability of adjacency in `oddSetGraph G` on a finite vertex type. -/
instance instDecidableRelOddSetGraphAdj (G : SimpleGraph V) [Fintype V] [DecidableEq V]
    [DecidableRel G.Adj] : DecidableRel (oddSetGraph G).Adj := fun u v ↦
  decidable_of_iff' _ (oddSetGraph_adj G u v)

/-- Explicit witness characterization of adjacency in `Λ(G)`: `u` and `v` are adjacent in `Λ(G)` if
and only if `u ≠ v` and there exist distinct `x, y ∉ {u, v}` whose adjacency parities to `{u, v}`
differ. -/
theorem oddSetGraph_adj_iff_exists_pair (G : SimpleGraph V) [DecidableRel G.Adj] [DecidableEq V]
    (u v : V) :
    (oddSetGraph G).Adj u v ↔
      u ≠ v ∧ ∃ x y : V, x ≠ y ∧ x ≠ u ∧ x ≠ v ∧ y ≠ u ∧ y ≠ v ∧
        ((G.Adj u x ↔ G.Adj v x) ↔ ¬ (G.Adj u y ↔ G.Adj v y)) := by
  rw [oddSetGraph_adj, isOddSet_def]
  constructor
  · rintro ⟨huv, Y, hY⟩
    obtain ⟨hdisj, _, hY2, _⟩ := (isOddPair_def _ _ _).mp hY
    obtain ⟨x, y, hxy, rfl⟩ := Finset.card_eq_two.mp hY2
    obtain ⟨hux, huy, hvx, hvy⟩ := disjoint_pair_ne hdisj
    refine ⟨huv, x, y, hxy, hux.symm, hvx.symm, huy.symm, hvy.symm, ?_⟩
    exact (isOddPair_pair_iff G huv hxy hux huy hvx hvy).mp hY
  · rintro ⟨huv, x, y, hxy, hxu, hxv, hyu, hyv, hpar⟩
    refine ⟨huv, {x, y}, ?_⟩
    exact (isOddPair_pair_iff G huv hxy hxu.symm hyu.symm hxv.symm hyv.symm).mpr hpar

/-- Characterization of non-adjacency of distinct vertices `u ≠ v` in `Λ(G)`: either every vertex
outside `{u, v}` is adjacent to both or neither of `u, v`, or every vertex outside `{u, v}` is
adjacent to exactly one of `u, v`. -/
theorem not_oddSetGraph_adj_iff (G : SimpleGraph V) [DecidableRel G.Adj] [DecidableEq V]
    {u v : V} (huv : u ≠ v) :
    ¬ (oddSetGraph G).Adj u v ↔
      (∀ z : V, z ≠ u → z ≠ v → (G.Adj u z ↔ G.Adj v z)) ∨
        (∀ z : V, z ≠ u → z ≠ v → ¬ (G.Adj u z ↔ G.Adj v z)) := by
  rw [oddSetGraph_adj_iff_exists_pair]
  constructor
  · intro h
    by_contra hnot
    push Not at hnot
    obtain ⟨⟨x, hxu, hxv, hx⟩, ⟨y, hyu, hyv, hy⟩⟩ := hnot
    have hx' : ¬ (G.Adj u x ↔ G.Adj v x) := by tauto
    have hxy : x ≠ y := fun e ↦ hx' (e ▸ hy)
    exact h ⟨huv, x, y, hxy, hxu, hxv, hyu, hyv, by tauto⟩
  · rintro (hall | hall) ⟨_, x, y, _, hxu, hxv, hyu, hyv, hpar⟩
    · have hx := hall x hxu hxv
      have hy := hall y hyu hyv
      exact (hpar.mp hx) hy
    · have hx := hall x hxu hxv
      have hy := hall y hyu hyv
      exact hx (hpar.mpr hy)

/-- Seidel switching leaves the odd-set graph `Λ(G)` unchanged. -/
theorem oddSetGraph_seidelSwitch (G : SimpleGraph V) (S : Set V) [DecidableRel G.Adj]
    [DecidableRel (G.seidelSwitch S).Adj] [DecidableEq V] :
    oddSetGraph (G.seidelSwitch S) = oddSetGraph G := by
  ext u v
  simp only [oddSetGraph_adj, isOddSet_def, isOddPair_seidelSwitch]

/-- The degree `λ(v)` of a vertex `v` in the odd-set graph `Λ(G)`. -/
def oddSetDegree (G : SimpleGraph V) [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
    (v : V) : ℕ :=
  (oddSetGraph G).degree v

/-- Definitional expansion of `oddSetDegree`. -/
theorem oddSetDegree_def (G : SimpleGraph V) [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
    (v : V) :
    oddSetDegree G v = (oddSetGraph G).degree v := by
  rfl

/-- Graph isomorphisms preserve adjacency in the odd-set graph `Λ(G)`. -/
theorem oddSetGraph_adj_of_iso {W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    [DecidableRel G.Adj] [DecidableRel H.Adj] [DecidableEq V] [DecidableEq W]
    (e : G ≃g H) (u v : V) :
    (oddSetGraph H).Adj (e u) (e v) ↔ (oddSetGraph G).Adj u v := by
  simp only [oddSetGraph_adj_iff_exists_pair, ne_eq, EmbeddingLike.apply_eq_iff_eq]
  constructor
  · rintro ⟨huv, x, y, hxy, hxu, hxv, hyu, hyv, hpar⟩
    refine ⟨huv, e.symm x, e.symm y, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro h; exact hxy (e.symm.injective h)
    · intro h; exact hxu (by simpa using congrArg e h)
    · intro h; exact hxv (by simpa using congrArg e h)
    · intro h; exact hyu (by simpa using congrArg e h)
    · intro h; exact hyv (by simpa using congrArg e h)
    · have hadj (a : V) (b : W) : G.Adj a (e.symm b) ↔ H.Adj (e a) b := by
        rw [← e.map_adj_iff, e.apply_symm_apply]
      simpa only [hadj] using hpar
  · rintro ⟨huv, x, y, hxy, hxu, hxv, hyu, hyv, hpar⟩
    refine ⟨huv, e x, e y, fun h ↦ hxy (e.injective h), fun h ↦ hxu (e.injective h),
      fun h ↦ hxv (e.injective h), fun h ↦ hyu (e.injective h),
      fun h ↦ hyv (e.injective h), ?_⟩
    simpa [e.map_adj_iff] using hpar

/-- Graph isomorphisms induce isomorphisms of odd-set graphs. -/
def oddSetGraphIsoOfIso {W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    [DecidableRel G.Adj] [DecidableRel H.Adj] [DecidableEq V] [DecidableEq W]
    (e : G ≃g H) : oddSetGraph G ≃g oddSetGraph H where
  toEquiv := e.toEquiv
  map_rel_iff' := oddSetGraph_adj_of_iso e _ _

/-- Isomorphic finite simple graphs have equal odd-set edge counts. -/
theorem card_edgeFinset_oddSetGraph_of_iso {W : Type*} [Fintype V] [Fintype W]
    [DecidableEq V] [DecidableEq W] {G : SimpleGraph V} {H : SimpleGraph W}
    [DecidableRel G.Adj] [DecidableRel H.Adj] (e : G ≃g H) :
    (oddSetGraph G).edgeFinset.card = (oddSetGraph H).edgeFinset.card := by
  have h := Fintype.card_congr (oddSetGraphIsoOfIso e).mapEdgeSet
  simpa [SimpleGraph.edgeFinset] using h

end OddPairs

/-! ### 2. Adjacent-Leaf Parameter `D(T)` and Special Tree Families -/

section TreeFamilies

variable {V : Type*}

/-- The number of leaves (degree-`1` vertices) of `G` adjacent to a vertex `v`. -/
def adjLeafCount (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj] (v : V) : ℕ :=
  ((G.neighborFinset v).filter fun w ↦ G.degree w = 1).card

/-- Definitional expansion of `adjLeafCount`. -/
theorem adjLeafCount_def (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj] (v : V) :
    adjLeafCount G v = ((G.neighborFinset v).filter fun w ↦ G.degree w = 1).card := by
  rfl

/-- The maximum number `D(G)` of leaves adjacent to any single vertex of `G`. -/
def maxAdjLeaves (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj] : ℕ :=
  Finset.univ.sup (adjLeafCount G)

/-- Definitional expansion of `maxAdjLeaves`. -/
theorem maxAdjLeaves_def (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj] :
    maxAdjLeaves G = Finset.univ.sup (adjLeafCount G) := by
  rfl

/-- Every vertex has at most `maxAdjLeaves G` adjacent leaves. -/
theorem adjLeafCount_le_maxAdjLeaves (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj]
    (v : V) :
    adjLeafCount G v ≤ maxAdjLeaves G :=
  Finset.le_sup (f := adjLeafCount G) (Finset.mem_univ v)

/-- Upper-bound characterization of `maxAdjLeaves G`. -/
theorem maxAdjLeaves_le_iff (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj] (k : ℕ) :
    maxAdjLeaves G ≤ k ↔ ∀ v : V, adjLeafCount G v ≤ k := by
  simp [maxAdjLeaves_def]

/-- On a nonempty finite graph, `maxAdjLeaves G` is attained by some vertex. -/
theorem exists_adjLeafCount_eq_maxAdjLeaves (G : SimpleGraph V) [Fintype V] [Nonempty V]
    [DecidableRel G.Adj] :
    ∃ v : V, adjLeafCount G v = maxAdjLeaves G := by
  obtain ⟨v, -, hv⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty (adjLeafCount G)
  exact ⟨v, hv.symm⟩

/-- Every vertex has at most `G.degree v` adjacent leaves. -/
theorem adjLeafCount_le_degree (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj] (v : V) :
    adjLeafCount G v ≤ G.degree v := by
  rw [adjLeafCount_def, ← G.card_neighborFinset_eq_degree]
  exact Finset.card_filter_le _ _

/-- `maxAdjLeaves G ≤ G.maxDegree` for every finite simple graph `G`. -/
theorem maxAdjLeaves_le_maxDegree (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj] :
    maxAdjLeaves G ≤ G.maxDegree := by
  rw [maxAdjLeaves_le_iff]
  exact fun v ↦ (adjLeafCount_le_degree G v).trans (G.degree_le_maxDegree v)

/-- On a nonempty finite simple graph, `maxAdjLeaves G < Fintype.card V`. -/
theorem maxAdjLeaves_lt_card (G : SimpleGraph V) [Fintype V] [Nonempty V] [DecidableRel G.Adj] :
    maxAdjLeaves G < Fintype.card V := by
  obtain ⟨v, hv⟩ := exists_adjLeafCount_eq_maxAdjLeaves G
  rw [← hv]
  exact (adjLeafCount_le_degree G v).trans_lt (G.degree_lt_card_verts v)

/-- Graph isomorphisms preserve `adjLeafCount`. -/
theorem adjLeafCount_of_iso {W : Type*} [Fintype V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W} [DecidableRel G.Adj] [DecidableRel H.Adj]
    (e : G ≃g H) (v : V) :
    adjLeafCount H (e v) = adjLeafCount G v := by
  rw [adjLeafCount_def, adjLeafCount_def]
  refine Finset.card_bij (fun w _ ↦ e.symm w) ?_ ?_ ?_
  · intro w hw
    simp only [Finset.mem_filter, mem_neighborFinset] at hw ⊢
    refine ⟨?_, ?_⟩
    · rw [← e.map_adj_iff, e.apply_symm_apply]; exact hw.1
    · rw [← e.degree_eq (e.symm w), e.apply_symm_apply]; exact hw.2
  · intro w₁ _ w₂ _ h; exact e.symm.injective h
  · intro u hu
    simp only [Finset.mem_filter, mem_neighborFinset] at hu
    refine ⟨e u, ?_, e.symm_apply_apply u⟩
    simp only [Finset.mem_filter, mem_neighborFinset]
    exact ⟨e.map_adj_iff.mpr hu.1, by rw [e.degree_eq]; exact hu.2⟩

/-- Isomorphic finite simple graphs have equal `maxAdjLeaves`. -/
theorem maxAdjLeaves_of_iso {W : Type*} [Fintype V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W} [DecidableRel G.Adj] [DecidableRel H.Adj]
    (e : G ≃g H) :
    maxAdjLeaves G = maxAdjLeaves H := by
  apply le_antisymm
  · rw [maxAdjLeaves_le_iff]
    intro v
    rw [← adjLeafCount_of_iso e v]
    exact adjLeafCount_le_maxAdjLeaves H (e v)
  · rw [maxAdjLeaves_le_iff]
    intro w
    rw [← e.apply_symm_apply w, adjLeafCount_of_iso e (e.symm w)]
    exact adjLeafCount_le_maxAdjLeaves G (e.symm w)

/-- A simple graph `G` on `V` is a **star graph** if it equals `SimpleGraph.starGraph r` for some
center vertex `r : V`. -/
def IsStarGraph (G : SimpleGraph V) : Prop :=
  ∃ r : V, G = starGraph r

/-- Definitional expansion of `IsStarGraph`. -/
theorem isStarGraph_def (G : SimpleGraph V) :
    IsStarGraph G ↔ ∃ r : V, G = starGraph r := by
  rfl

/-- Every star graph on a finite vertex type `V` is isomorphic to `starGraph (0 : Fin n)` where
`n = Fintype.card V` (for `Nonempty V`), and conversely. -/
theorem isStarGraph_iff_nonempty_iso_starGraph_fin [Fintype V] [Nonempty V] (G : SimpleGraph V) :
    IsStarGraph G ↔ Nonempty (G ≃g starGraph (⟨0, Fintype.card_pos⟩ : Fin (Fintype.card V))) := by
  classical
  constructor
  · rintro ⟨r, rfl⟩
    let c0 : Fin (Fintype.card V) := ⟨0, Fintype.card_pos⟩
    let e0 := Fintype.equivFin V
    let e : V ≃ Fin (Fintype.card V) := e0.trans (Equiv.swap (e0 r) c0)
    refine ⟨⟨e, ?_⟩⟩
    intro u v
    have her : e r = c0 := by simp [e]
    have hiff (z : V) : e z = c0 ↔ z = r := by
      rw [← her]; exact e.injective.eq_iff
    simp only [starGraph_adj, ne_eq, EmbeddingLike.apply_eq_iff_eq]
    rw [hiff u, hiff v]
  · rintro ⟨e⟩
    refine ⟨e.symm ⟨0, Fintype.card_pos⟩, ?_⟩
    ext u v
    rw [← e.map_adj_iff, starGraph_adj, starGraph_adj]
    have hiff (z : V) : e z = ⟨0, Fintype.card_pos⟩ ↔ z = e.symm ⟨0, Fintype.card_pos⟩ :=
      e.eq_symm_apply.symm
    simp only [ne_eq, EmbeddingLike.apply_eq_iff_eq]
    rw [hiff u, hiff v]

/-- **Case 1** of the non-adjacent pair classification in `Λ(T)`: `u` and `v` are two distinct
leaves adjacent to a common vertex `w`. -/
def IsCase1Pair (T : SimpleGraph V) [Fintype V] [DecidableRel T.Adj] (u v : V) : Prop :=
  u ≠ v ∧ T.degree u = 1 ∧ T.degree v = 1 ∧ ∃ w : V, T.Adj u w ∧ T.Adj v w

/-- **Case 2** of the non-adjacent pair classification in `Λ(T)` (double-star / star configuration
centered on the edge `uv`): `u` and `v` are adjacent, and every other vertex is a leaf adjacent to
`u` or `v`. -/
def IsCase2Pair (T : SimpleGraph V) [Fintype V] [DecidableRel T.Adj] (u v : V) : Prop :=
  T.Adj u v ∧ ∀ z : V, z ≠ u → z ≠ v → T.degree z = 1 ∧ (T.Adj u z ∨ T.Adj v z)

/-- **Case 3** of the non-adjacent pair classification in `Λ(T)` (four-vertex spine `u-p₁-p₂-v`
with leaves attached to `u` and `v`): `u` and `v` are connected by an induced path `u - p₁ - p₂ - v`
with `deg(p₁) = deg(p₂) = 2`, and every remaining vertex is a leaf adjacent to `u` or `v`. -/
def IsCase3Pair (T : SimpleGraph V) [Fintype V] [DecidableRel T.Adj] (u v : V) : Prop :=
  ∃ p₁ p₂ : V,
    u ≠ v ∧ p₁ ≠ u ∧ p₁ ≠ v ∧ p₂ ≠ u ∧ p₂ ≠ v ∧ p₁ ≠ p₂ ∧
      T.Adj u p₁ ∧ T.Adj p₁ p₂ ∧ T.Adj p₂ v ∧ ¬ T.Adj u v ∧
      T.degree p₁ = 2 ∧ T.degree p₂ = 2 ∧
      ∀ z : V, z ≠ u → z ≠ v → z ≠ p₁ → z ≠ p₂ → T.degree z = 1 ∧ (T.Adj u z ∨ T.Adj v z)

/-- A **Type 1** tree (double star of order `a + b + 2` with `a ≥ b ≥ 1`): a Case 2 configuration
on an edge `uv` in which both `u` and `v` have at least one adjacent leaf distinct from the other
endpoint. -/
def IsType1Tree (T : SimpleGraph V) [Fintype V] [DecidableRel T.Adj] : Prop :=
  ∃ u v : V, IsCase2Pair T u v ∧ (∃ x : V, x ≠ v ∧ T.Adj u x) ∧ (∃ y : V, y ≠ u ∧ T.Adj v y)

/-- A **Type 2** tree (order `a + b + 4` with `a ≥ b ≥ 0` and `(a, b) ≠ (0, 0)`): a Case 3
configuration on a length-3 spine `u - p₁ - p₂ - v` with at least one leaf attached to `u` or `v`
(equivalently, order at least `5`). -/
def IsType2Tree (T : SimpleGraph V) [Fintype V] [DecidableRel T.Adj] : Prop :=
  ∃ u v : V, IsCase3Pair T u v ∧ 5 ≤ Fintype.card V

/-- Definitional expansion of `IsCase1Pair`. -/
theorem isCase1Pair_def (T : SimpleGraph V) [Fintype V] [DecidableRel T.Adj] (u v : V) :
    IsCase1Pair T u v ↔
      u ≠ v ∧ T.degree u = 1 ∧ T.degree v = 1 ∧ ∃ w : V, T.Adj u w ∧ T.Adj v w := by
  rfl

/-- Definitional expansion of `IsCase2Pair`. -/
theorem isCase2Pair_def (T : SimpleGraph V) [Fintype V] [DecidableRel T.Adj] (u v : V) :
    IsCase2Pair T u v ↔
      T.Adj u v ∧ ∀ z : V, z ≠ u → z ≠ v → T.degree z = 1 ∧ (T.Adj u z ∨ T.Adj v z) := by
  rfl

/-- Definitional expansion of `IsCase3Pair`. -/
theorem isCase3Pair_def (T : SimpleGraph V) [Fintype V] [DecidableRel T.Adj] (u v : V) :
    IsCase3Pair T u v ↔
      ∃ p₁ p₂ : V,
        u ≠ v ∧ p₁ ≠ u ∧ p₁ ≠ v ∧ p₂ ≠ u ∧ p₂ ≠ v ∧ p₁ ≠ p₂ ∧
          T.Adj u p₁ ∧ T.Adj p₁ p₂ ∧ T.Adj p₂ v ∧ ¬ T.Adj u v ∧
          T.degree p₁ = 2 ∧ T.degree p₂ = 2 ∧
          ∀ z : V, z ≠ u → z ≠ v → z ≠ p₁ → z ≠ p₂ → T.degree z = 1 ∧ (T.Adj u z ∨ T.Adj v z) := by
  rfl

/-- Definitional expansion of `IsType1Tree`. -/
theorem isType1Tree_def (T : SimpleGraph V) [Fintype V] [DecidableRel T.Adj] :
    IsType1Tree T ↔
      ∃ u v : V, IsCase2Pair T u v ∧
        (∃ x : V, x ≠ v ∧ T.Adj u x) ∧ (∃ y : V, y ≠ u ∧ T.Adj v y) := by
  rfl

/-- Definitional expansion of `IsType2Tree`. -/
theorem isType2Tree_def (T : SimpleGraph V) [Fintype V] [DecidableRel T.Adj] :
    IsType2Tree T ↔ ∃ u v : V, IsCase3Pair T u v ∧ 5 ≤ Fintype.card V := by
  rfl

end TreeFamilies

/-! ### 3. Auxiliary Spectral Functionals -/

section SpectralFunctionals

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The small-eigenvalue Seidel deficit `D_-(G) = ∑ i, max(0, 1 - |θᵢ(G)|)` measuring the total
deficit of Seidel eigenvalues lying in `(-1, 1)`. -/
noncomputable def seidelSmallDeficit (G : SimpleGraph V) [DecidableRel G.Adj] : ℝ :=
  ∑ i : Fin (Fintype.card V), max 0 (1 - |G.seidelEigenvalues i|)

/-- Definitional expansion of `seidelSmallDeficit`. -/
theorem seidelSmallDeficit_def (G : SimpleGraph V) [DecidableRel G.Adj] :
    seidelSmallDeficit G = ∑ i : Fin (Fintype.card V), max 0 (1 - |G.seidelEigenvalues i|) := by
  rfl

/-- `seidelSmallDeficit G` is always nonnegative. -/
theorem seidelSmallDeficit_nonneg (G : SimpleGraph V) [DecidableRel G.Adj] :
    0 ≤ seidelSmallDeficit G :=
  Finset.sum_nonneg fun _ _ ↦ le_max_left _ _

/-- The non-principal positive adjacency excess `B(G) = ∑_{i ≥ 1} max(0, 2 αᵢ(G) - 1)` used in the
Weyl–Cauchy spectral lower bound for bipartite graphs and trees. -/
noncomputable def bipartiteExcess (G : SimpleGraph V) [DecidableRel G.Adj] : ℝ :=
  ∑ i : Fin (Fintype.card V), if (i : ℕ) = 0 then 0 else max 0 (2 * G.adjEigenvalues i - 1)

/-- Definitional expansion of `bipartiteExcess`. -/
theorem bipartiteExcess_def (G : SimpleGraph V) [DecidableRel G.Adj] :
    bipartiteExcess G =
      ∑ i : Fin (Fintype.card V),
        if (i : ℕ) = 0 then 0 else max 0 (2 * G.adjEigenvalues i - 1) := by
  rfl

/-- `bipartiteExcess G` is always nonnegative. -/
theorem bipartiteExcess_nonneg (G : SimpleGraph V) [DecidableRel G.Adj] :
    0 ≤ bipartiteExcess G := by
  refine Finset.sum_nonneg fun i _ ↦ ?_
  split_ifs
  · exact le_rfl
  · exact le_max_left _ _

/-- Isomorphic finite simple graphs have equal `bipartiteExcess`. -/
theorem bipartiteExcess_of_iso {W : Type*} [Fintype W] [DecidableEq W]
    {G : SimpleGraph V} {H : SimpleGraph W} [DecidableRel G.Adj] [DecidableRel H.Adj]
    (e : G ≃g H) :
    bipartiteExcess G = bipartiteExcess H := by
  rw [bipartiteExcess_def, bipartiteExcess_def]
  refine Fintype.sum_equiv (finCongr (Fintype.card_congr e.toEquiv)) _ _ fun i ↦ ?_
  have hval : ((finCongr (Fintype.card_congr e.toEquiv) i : Fin (Fintype.card W)) : ℕ) = (i : ℕ) :=
    rfl
  have heig : G.adjEigenvalues i =
      H.adjEigenvalues (finCongr (Fintype.card_congr e.toEquiv) i) := by
    simpa [finCongr] using congrFun e.adjEigenvalues_eq i
  simp only [hval, heig]

end SpectralFunctionals

end Papers.arxiv_2109_04826

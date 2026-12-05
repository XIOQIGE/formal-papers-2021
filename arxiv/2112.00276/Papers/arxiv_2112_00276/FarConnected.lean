module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marston Conder, Jeroen Schillewaert,
   Gabriel Verret, "Parameters for certain locally-regular graphs", arXiv:2112.00276 (v1),
   https://arxiv.org/abs/2112.00276. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.Bipartite
public import Mathlib.Combinatorics.SimpleGraph.CompleteMultipartite
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import Mathlib.Combinatorics.SimpleGraph.Metric
public import Mathlib.SetTheory.Cardinal.Finite
public import Papers.arxiv_2112_00276.Basic

import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Data.ZMod.Defs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Far-Connected Graphs, Twin Reduction, and Complete Multipartite Classification

This module formalizes Section 4 and the main classification theorem of Conder, Schillewaert, and
Verret, *Parameters for certain locally-regular graphs* (`arXiv:2112.00276v1`), proved under
standard Lean axioms:

1. **Triangle neighborhood Venn identities and local-complement distance**: for any triangle
   `{x, y, z}` in a `(k, t)`-regular graph on an arbitrary (possibly infinite) vertex set, the
   outer regions `N(x) \ (N(y) ∪ N(z))`, `N(z) \ (N(x) ∪ N(y))`, and `N(y) \ (N(x) ∪ N(z))` have
   equal cardinality, and `N(x) ⊆ N(y) ∪ N(z)` holds iff `3 ≤ (localGraph G x)ᶜ.edist y z`.
2. **Far-connectedness and benchmark families**: `distGeThreeGraph`, `IsFarConnected`,
   far-connectedness of disconnected nonempty graphs, and `IsFarConnected (cycleGraph n) ↔ 7 ≤ n`
   for `3 ≤ n`.
3. **Counting short paths across a bipartition**: `twoPathFinset`, its path bijection
   `twoPathFinsetEquivPath`, the Cauchy--Schwarz upper bound `card_twoPathFinset_le`, and the
   `cycleGraph 5` switching witness `countingTwoPaths_switch_counterexample_cycleGraph_five`.
4. **Order threshold and sharpness family**: `isFarConnected_of_lt_card`,
   `isFarConnected_of_lt_enatCard`, `conderSharpnessGraph`, `conderSharpnessGraph_spec`, and
   `not_isBipartite_conderSharpnessGraph`.
5. **Twins and complete multipartite classification**: `AreTwins`, `twinSet`,
   `finite_and_ncard_twinSet_eq`, `dvd_and_iso_completeMultipartite_of_forall_isFarConnected`,
   `dvd_and_iso_completeMultipartite_of_isKTRegular_sub`, and non-existence corollaries including
   `not_existsKTRegular_seven_four` and `infinite_nonexistent_kt_pairs`.

## Main declarations

- `Papers.arxiv_2112_00276.ncard_sdiff_union_eq_of_triangle`,
  `Papers.arxiv_2112_00276.neighborSet_sdiff_eq_of_subset_union`,
  `Papers.arxiv_2112_00276.neighborSet_subset_union_iff_three_le_edist_compl_localGraph`
- `Papers.arxiv_2112_00276.distGeThreeGraph`, `Papers.arxiv_2112_00276.IsFarConnected`,
  `Papers.arxiv_2112_00276.isFarConnected_of_not_connected`,
  `Papers.arxiv_2112_00276.isFarConnected_cycleGraph_iff`
- `Papers.arxiv_2112_00276.twoPathFinset`, `Papers.arxiv_2112_00276.twoPathFinsetEquivPath`,
  `Papers.arxiv_2112_00276.card_twoPathFinset_le`,
  `Papers.arxiv_2112_00276.cycleGraphFiveSwitched`,
  `Papers.arxiv_2112_00276.countingTwoPaths_switch_counterexample_cycleGraph_five`
- `Papers.arxiv_2112_00276.isFarConnected_of_lt_card`,
  `Papers.arxiv_2112_00276.isFarConnected_of_lt_enatCard`,
  `Papers.arxiv_2112_00276.conderSharpnessGraph`,
  `Papers.arxiv_2112_00276.conderSharpnessGraph_spec`,
  `Papers.arxiv_2112_00276.not_isBipartite_conderSharpnessGraph`
- `Papers.arxiv_2112_00276.AreTwins`, `Papers.arxiv_2112_00276.twinSet`,
  `Papers.arxiv_2112_00276.finite_and_ncard_twinSet_eq`,
  `Papers.arxiv_2112_00276.dvd_and_iso_completeMultipartite_of_forall_isFarConnected`,
  `Papers.arxiv_2112_00276.dvd_and_iso_completeEquipartiteGraph_of_forall_isFarConnected`,
  `Papers.arxiv_2112_00276.dvd_and_iso_completeMultipartite_of_isKTRegular_sub`,
  `Papers.arxiv_2112_00276.dvd_and_iso_completeEquipartiteGraph_of_isKTRegular_sub`,
  `Papers.arxiv_2112_00276.not_isKTRegular_of_not_dvd`,
  `Papers.arxiv_2112_00276.not_existsKTRegular_of_not_dvd`,
  `Papers.arxiv_2112_00276.not_existsKTRegular_seven_four`,
  `Papers.arxiv_2112_00276.infinite_nonexistent_kt_pairs`

## Source correspondence

`main.tex` (lines 80--90 and 174--355):
-  (lines 82--88): `dvd_and_iso_completeMultipartite_of_isKTRegular_sub`,
  `dvd_and_iso_completeEquipartiteGraph_of_isKTRegular_sub`, `not_isKTRegular_of_not_dvd`,
  `not_existsKTRegular_of_not_dvd`, `not_existsKTRegular_seven_four`,
  `infinite_nonexistent_kt_pairs`.
-  (lines 175--353):  (`ncard_sdiff_union_eq_of_triangle`),
   (`neighborSet_sdiff_eq_of_subset_union`,
  `neighborSet_subset_union_iff_three_le_edist_compl_localGraph`), far-connectedness
  (`distGeThreeGraph`, `IsFarConnected`, `isFarConnected_of_not_connected`,
  `isFarConnected_cycleGraph_iff`),  (`twoPathFinset`,
  `twoPathFinsetEquivPath`, `card_twoPathFinset_le`, `cycleGraphFiveSwitched`,
  `countingTwoPaths_switch_counterexample_cycleGraph_five`),
  (`isFarConnected_of_lt_card`, `isFarConnected_of_lt_enatCard`),
  (`conderSharpnessGraph`, `card_conderSharpnessGraph_verts`,
  `isRegularOfDegree_conderSharpnessGraph`, `edist_conderSharpnessGraph_inl_inr_le_two`,
  `connected_conderSharpnessGraph`, `not_isFarConnected_conderSharpnessGraph`,
  `conderSharpnessGraph_spec`, `not_isBipartite_conderSharpnessGraph`),
  (`AreTwins`, `twinSet`, `finite_and_ncard_twinSet_eq`), and
  (`completeGraph_lexProd_bot_eq_completeEquipartiteGraph`,
  `dvd_and_iso_completeMultipartite_of_forall_isFarConnected`,
  `dvd_and_iso_completeEquipartiteGraph_of_forall_isFarConnected`).

## Formalization Notes

- In the proof of  (`arXiv:2112.00276v1`, lines 263--270), the edge
  switch replacing `{x_i, y_ℓ}` and `{x_k, x_j}` by `{x_i, x_k}` and `{x_j, y_ℓ}` need not strictly
  increase `|𝒫|` when `x_k` and `y_ℓ` use the deleted edges in length-2 paths, nor can every finite
  `d`-regular bipartition reach a cut-biregular graph (`cycleGraph 5` with `X = {0, 1, 2}` and
  `Y = {3, 4}`, `countingTwoPaths_switch_counterexample_cycleGraph_five`). The lemma statement
  itself holds without modification and is proved via Cauchy--Schwarz (`card_twoPathFinset_le`).
- In  (`arXiv:2112.00276v1`, line 303), `G` is described in passing as bipartite
  on `V ∪ W`; each column `{w_{ik} : 1 ≤ i ≤ d}` spans a `K_d` clique, so `G` is not bipartite for
  `3 ≤ d` (`not_isBipartite_conderSharpnessGraph`), while all stated order, `d`-regularity,
  connectivity, cross-part distance `≤ 2`, and non-far-connectedness properties hold for `1 ≤ d`
  (`conderSharpnessGraph_spec`). See `README.md#formalization-notes`.
-/

@[expose] public section

namespace Papers.arxiv_2112_00276

open SimpleGraph

/-! ### 1. Triangle Venn Identities and Local-Complement Distance Characterization -/

section TriangleVenn

private lemma ncard_sdiff_add_ncard_inter {α : Type*} (s t : Set α) (hs : s.Finite) :
    (s \ t).ncard + (s ∩ t).ncard = s.ncard := by
  rw [← Set.ncard_union_eq Set.disjoint_sdiff_inter hs.sdiff (hs.inter_of_left t),
    Set.sdiff_union_inter]

private lemma ncard_sdiff_union_add_two_mul_eq {V : Type*} {G : SimpleGraph V} {k t : ℕ}
    {x y z : V} (hG : IsKTRegular G k t) (hxy : G.Adj x y) (hxz : G.Adj x z) :
    (G.neighborSet x \ (G.neighborSet y ∪ G.neighborSet z)).ncard + 2 * t =
      k + (G.neighborSet x ∩ G.neighborSet y ∩ G.neighborSet z).ncard := by
  have hxFin : (G.neighborSet x).Finite := hG.finite_neighborSet x
  have hdiff :=
    ncard_sdiff_add_ncard_inter (G.neighborSet x) (G.neighborSet y ∪ G.neighborSet z) hxFin
  have hinter_eq :
      G.neighborSet x ∩ (G.neighborSet y ∪ G.neighborSet z) =
        (G.neighborSet x ∩ G.neighborSet y) ∪ (G.neighborSet x ∩ G.neighborSet z) :=
    Set.inter_union_distrib_left _ _ _
  have hunion :=
    Set.ncard_union_add_ncard_inter (G.neighborSet x ∩ G.neighborSet y)
      (G.neighborSet x ∩ G.neighborSet z) (hxFin.inter_of_left _) (hxFin.inter_of_left _)
  have htriple :
      (G.neighborSet x ∩ G.neighborSet y) ∩ (G.neighborSet x ∩ G.neighborSet z) =
        G.neighborSet x ∩ G.neighborSet y ∩ G.neighborSet z := by
    ext u; simp only [Set.mem_inter_iff]; tauto
  have hxy_cn : (G.neighborSet x ∩ G.neighborSet y).ncard = t := hG.ncard_commonNeighbors hxy
  have hxz_cn : (G.neighborSet x ∩ G.neighborSet z).ncard = t := hG.ncard_commonNeighbors hxz
  rw [hinter_eq, hG.ncard_neighborSet x] at hdiff
  rw [htriple, hxy_cn, hxz_cn] at hunion
  omega

/-- For any triangle `{x, y, z}` in a `(k, t)`-regular graph `G` (on a possibly infinite vertex
type), the three outer Venn regions `N(x) \ (N(y) ∪ N(z))`, `N(z) \ (N(x) ∪ N(y))`, and
`N(y) \ (N(x) ∪ N(z))` have the same finite cardinality. -/
theorem ncard_sdiff_union_eq_of_triangle {V : Type*} {G : SimpleGraph V} {k t : ℕ} {x y z : V}
    (hG : IsKTRegular G k t) (hxy : G.Adj x y) (hyz : G.Adj y z) (hxz : G.Adj x z) :
    (G.neighborSet x \ (G.neighborSet y ∪ G.neighborSet z)).ncard =
        (G.neighborSet z \ (G.neighborSet x ∪ G.neighborSet y)).ncard ∧
      (G.neighborSet z \ (G.neighborSet x ∪ G.neighborSet y)).ncard =
        (G.neighborSet y \ (G.neighborSet x ∪ G.neighborSet z)).ncard := by
  have hx := ncard_sdiff_union_add_two_mul_eq hG hxy hxz
  have hz := ncard_sdiff_union_add_two_mul_eq hG hxz.symm hyz.symm
  have hy := ncard_sdiff_union_add_two_mul_eq hG hxy.symm hyz
  have hzx : G.neighborSet z ∩ G.neighborSet x ∩ G.neighborSet y =
      G.neighborSet x ∩ G.neighborSet y ∩ G.neighborSet z := by
    ext u; simp only [Set.mem_inter_iff]; tauto
  have hyx : G.neighborSet y ∩ G.neighborSet x ∩ G.neighborSet z =
      G.neighborSet x ∩ G.neighborSet y ∩ G.neighborSet z := by
    ext u; simp only [Set.mem_inter_iff]; tauto
  rw [hzx] at hz
  rw [hyx] at hy
  omega

/-- If `G` is `(k, t)`-regular, `y` and `z` are neighbors of `x`, and
`N(x) ⊆ N(y) ∪ N(z)`, then `{x, y, z}` automatically forms a triangle and the pairwise neighborhood
differences satisfy `N(y) \ N(x) = N(z) \ N(x)`, `N(x) \ N(y) = N(z) \ N(y)`, and
`N(x) \ N(z) = N(y) \ N(z)`. -/
theorem neighborSet_sdiff_eq_of_subset_union {V : Type*} {G : SimpleGraph V} {k t : ℕ}
    {x y z : V} (hG : IsKTRegular G k t) (hy : y ∈ G.neighborSet x) (hz : z ∈ G.neighborSet x)
    (hsub : G.neighborSet x ⊆ G.neighborSet y ∪ G.neighborSet z) :
    G.neighborSet y \ G.neighborSet x = G.neighborSet z \ G.neighborSet x ∧
      G.neighborSet x \ G.neighborSet y = G.neighborSet z \ G.neighborSet y ∧
      G.neighborSet x \ G.neighborSet z = G.neighborSet y \ G.neighborSet z := by
  have hyz : G.Adj y z := (hsub hy).elim (fun hyy ↦ absurd hyy (G.loopless.irrefl y)) Adj.symm
  have ⟨hxz_eq, hzy_eq⟩ := ncard_sdiff_union_eq_of_triangle hG hy hyz hz
  have hx_zero : (G.neighborSet x \ (G.neighborSet y ∪ G.neighborSet z)).ncard = 0 := by
    rw [Set.sdiff_eq_empty.mpr hsub, Set.ncard_empty]
  have hsub_z : G.neighborSet z ⊆ G.neighborSet x ∪ G.neighborSet y :=
    Set.sdiff_eq_empty.mp ((Set.ncard_eq_zero (hG.finite_neighborSet z).sdiff).mp (by omega))
  have hsub_y : G.neighborSet y ⊆ G.neighborSet x ∪ G.neighborSet z :=
    Set.sdiff_eq_empty.mp ((Set.ncard_eq_zero (hG.finite_neighborSet y).sdiff).mp (by omega))
  refine ⟨?_, ?_, ?_⟩ <;> ext u <;> simp only [Set.mem_sdiff]
  · exact ⟨fun ⟨huy, hux⟩ ↦ ⟨(hsub_y huy).resolve_left hux, hux⟩,
      fun ⟨huz, hux⟩ ↦ ⟨(hsub_z huz).resolve_left hux, hux⟩⟩
  · exact ⟨fun ⟨hux, huy⟩ ↦ ⟨(hsub hux).resolve_left huy, huy⟩,
      fun ⟨huz, huy⟩ ↦ ⟨(hsub_z huz).resolve_right huy, huy⟩⟩
  · exact ⟨fun ⟨hux, huz⟩ ↦ ⟨(hsub hux).resolve_right huz, huz⟩,
      fun ⟨huy, huz⟩ ↦ ⟨(hsub_y huy).resolve_right huz, huz⟩⟩

private lemma three_le_enat_iff_two_lt {a : ℕ∞} : 3 ≤ a ↔ 2 < a := by
  cases a with
  | top => decide
  | coe n =>
    change ((3 : ℕ) : ℕ∞) ≤ (n : ℕ∞) ↔ ((2 : ℕ) : ℕ∞) < (n : ℕ∞)
    rw [Nat.cast_le, Nat.cast_lt]
    omega

/-- For any two neighbors `y, z : G.neighborSet x` of `x` (including `y = z`), the inclusion
`N(x) ⊆ N(y) ∪ N(z)` holds if and only if `y` and `z` lie at extended distance at least `3` in the
complement `(localGraph G x)ᶜ` of the local graph at `x`. -/
theorem neighborSet_subset_union_iff_three_le_edist_compl_localGraph {V : Type*}
    {G : SimpleGraph V} {x : V} (y z : G.neighborSet x) :
    G.neighborSet x ⊆ G.neighborSet y.1 ∪ G.neighborSet z.1 ↔
      3 ≤ (localGraph G x)ᶜ.edist y z := by
  rw [three_le_enat_iff_two_lt, SimpleGraph.two_lt_edist_iff]
  constructor
  · intro hsub
    have hyz : G.Adj y.1 z.1 :=
      (hsub y.2).elim (fun hyy ↦ absurd hyy (G.loopless.irrefl y.1)) Adj.symm
    have hne : y ≠ z := fun h ↦ G.ne_of_adj hyz (congrArg Subtype.val h)
    refine ⟨hne, by simp [localGraph_adj, hyz], Set.eq_empty_iff_forall_notMem.mpr fun w hw ↦ ?_⟩
    rw [SimpleGraph.mem_commonNeighbors, compl_adj, compl_adj, localGraph_adj,
      localGraph_adj] at hw
    exact (hsub w.2).elim hw.1.2 hw.2.2
  · rintro ⟨hne, hnadj_compl, hempty⟩ u hu
    have hyz : G.Adj y.1 z.1 := by
      rw [compl_adj, localGraph_adj, not_and] at hnadj_compl
      exact Classical.not_not.mp (hnadj_compl hne)
    let w : G.neighborSet x := ⟨u, hu⟩
    by_cases hwy : w = y
    · have hu_eq : u = y.1 := congrArg Subtype.val hwy
      rw [hu_eq]
      exact Or.inr hyz.symm
    · by_cases hwz : w = z
      · have hu_eq : u = z.1 := congrArg Subtype.val hwz
        rw [hu_eq]
        exact Or.inl hyz
      · have hnotMem : w ∉ (localGraph G x)ᶜ.commonNeighbors y z := hempty ▸ Set.notMem_empty w
        rw [SimpleGraph.mem_commonNeighbors, compl_adj, compl_adj, localGraph_adj,
          localGraph_adj] at hnotMem
        by_contra hnor
        rw [Set.mem_union, not_or] at hnor
        exact hnotMem ⟨⟨Ne.symm hwy, hnor.1⟩, ⟨Ne.symm hwz, hnor.2⟩⟩

end TriangleVenn

/-! ### 2. Distance-At-Least-Three Graph, Far-Connectedness, and Cycle Benchmark -/

section FarConnected

/-- The **distance-at-least-three graph** `G^{≥ 3}` on the vertex set of `G`, in which `x` and `y`
are adjacent if and only if `3 ≤ G.edist x y` (including `G.edist x y = ⊤` when `x` and `y` lie in
distinct connected components of `G`). -/
def distGeThreeGraph {V : Type*} (G : SimpleGraph V) : SimpleGraph V where
  Adj x y := 3 ≤ G.edist x y
  symm := by refine ⟨fun x y h ↦ ?_⟩; rwa [G.edist_comm] at h
  loopless := by refine ⟨fun x h ↦ ?_⟩; simp at h

/-- Definitional unfolding of `distGeThreeGraph`. -/
theorem distGeThreeGraph_def {V : Type*} (G : SimpleGraph V) (x y : V) :
    (distGeThreeGraph G).Adj x y = (3 ≤ G.edist x y) :=
  rfl

/-- Two vertices are adjacent in `distGeThreeGraph G` if and only if `3 ≤ G.edist x y`. -/
@[simp, grind =]
theorem distGeThreeGraph_adj {V : Type*} {G : SimpleGraph V} {x y : V} :
    (distGeThreeGraph G).Adj x y ↔ 3 ≤ G.edist x y :=
  Iff.rfl

/-- Elementary neighborhood characterization of adjacency in `distGeThreeGraph G`: two vertices are
at extended distance at least `3` if and only if they are distinct, non-adjacent, and have no
common neighbor. -/
theorem distGeThreeGraph_adj_iff_commonNeighbors_eq_empty {V : Type*} {G : SimpleGraph V}
    {x y : V} :
    (distGeThreeGraph G).Adj x y ↔ x ≠ y ∧ ¬ G.Adj x y ∧ G.commonNeighbors x y = ∅ := by
  rw [distGeThreeGraph_adj, three_le_enat_iff_two_lt, SimpleGraph.two_lt_edist_iff]

/-- On a finite vertex type with decidable equality and decidable adjacency, adjacency in
`distGeThreeGraph G` is decidable. -/
instance instDecidableRelDistGeThreeGraphAdj {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] : DecidableRel (distGeThreeGraph G).Adj :=
  fun x y ↦ decidable_of_iff
    (x ≠ y ∧ ¬ G.Adj x y ∧ ∀ z : V, ¬ (G.Adj x z ∧ G.Adj y z))
    (by
      rw [distGeThreeGraph_adj_iff_commonNeighbors_eq_empty, Set.eq_empty_iff_forall_notMem]
      simp [SimpleGraph.mem_commonNeighbors])

/-- A simple graph `G` is **far-connected** if `distGeThreeGraph G` is connected. -/
def IsFarConnected {V : Type*} (G : SimpleGraph V) : Prop :=
  (distGeThreeGraph G).Connected

/-- Definitional unfolding of `IsFarConnected`. -/
theorem isFarConnected_def {V : Type*} (G : SimpleGraph V) :
    IsFarConnected G = (distGeThreeGraph G).Connected :=
  rfl

/-- Logical characterization of `IsFarConnected`. -/
@[simp, grind =]
theorem isFarConnected_iff {V : Type*} {G : SimpleGraph V} :
    IsFarConnected G ↔ (distGeThreeGraph G).Connected :=
  Iff.rfl

namespace Iso

/-- A graph isomorphism `e : G ≃g H` induces an isomorphism
`distGeThreeGraph G ≃g distGeThreeGraph H`. -/
def distGeThreeGraphIso {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) :
    distGeThreeGraph G ≃g distGeThreeGraph H where
  toEquiv := e.toEquiv
  map_rel_iff' := by simp [SimpleGraph.Iso.edist_eq]

@[simp]
theorem coe_distGeThreeGraphIso_apply {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) (v : V) : distGeThreeGraphIso e v = e v :=
  rfl

/-- Graph isomorphisms preserve `IsFarConnected`. -/
theorem isFarConnected_iff {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) :
    IsFarConnected G ↔ IsFarConnected H := by
  let f := distGeThreeGraphIso e
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have _ : Nonempty W := Nonempty.map f h.nonempty
    exact ⟨h.preconnected.map f.toHom f.surjective⟩
  · have _ : Nonempty V := Nonempty.map f.symm h.nonempty
    exact ⟨h.preconnected.map f.symm.toHom f.symm.surjective⟩

end Iso

/-- Every disconnected simple graph on a nonempty vertex set is far-connected. -/
theorem isFarConnected_of_not_connected {V : Type*} [Nonempty V] {G : SimpleGraph V}
    (h : ¬ G.Connected) : IsFarConnected G := by
  obtain ⟨a, b, hab⟩ : ∃ a b : V, ¬ G.Reachable a b := by
    by_contra! hreach
    exact h ⟨hreach⟩
  have hadj : ∀ {u v : V}, ¬ G.Reachable u v → (distGeThreeGraph G).Adj u v := fun huv ↦ by
    rw [distGeThreeGraph_adj, G.edist_eq_top_of_not_reachable huv]; exact le_top
  have hreach_a : ∀ x : V, (distGeThreeGraph G).Reachable x a := by
    intro x
    by_cases hxa : G.Reachable x a
    · exact (hadj fun hxb ↦ hab (hxa.symm.trans hxb)).reachable.trans (hadj hab).symm.reachable
    · exact (hadj hxa).reachable
  exact ⟨fun x y ↦ (hreach_a x).trans (hreach_a y).symm⟩

private lemma distGeThreeGraph_cycleGraph_adj_iff {m : ℕ} {x y : Fin (m + 3)} :
    (distGeThreeGraph (cycleGraph (m + 3))).Adj x y ↔
      y ≠ x ∧ y ≠ x + 1 ∧ y ≠ x - 1 ∧ y ≠ x + 2 ∧ y ≠ x - 2 := by
  let _ : CommRing (Fin (m + 3)) := Fin.instCommRing (m + 3)
  rw [distGeThreeGraph_adj_iff_commonNeighbors_eq_empty]
  have hadj_iff : ∀ u v : Fin (m + 3),
      (cycleGraph (m + 3)).Adj u v ↔ v = u - 1 ∨ v = u + 1 := by
    intro u v
    change v ∈ (cycleGraph ((m + 1) + 2)).neighborSet u ↔ _
    rw [cycleGraph_neighborSet, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨hne, hnadj, hempty⟩
    rw [hadj_iff] at hnadj
    have hno_cn : ∀ z : Fin (m + 3),
        ¬ ((cycleGraph (m + 3)).Adj x z ∧ (cycleGraph (m + 3)).Adj y z) := fun z hz ↦ by
      have hz' : z ∈ (cycleGraph (m + 3)).commonNeighbors x y := hz
      rw [hempty] at hz'; exact hz'
    refine ⟨hne.symm, fun h ↦ hnadj (Or.inr h), fun h ↦ hnadj (Or.inl h), ?_, ?_⟩
    · exact fun hy ↦ hno_cn (x + 1)
        ⟨(hadj_iff x (x + 1)).mpr (Or.inr rfl), (hadj_iff y (x + 1)).mpr (hy ▸ Or.inl (by ring))⟩
    · exact fun hy ↦ hno_cn (x - 1)
        ⟨(hadj_iff x (x - 1)).mpr (Or.inl rfl), (hadj_iff y (x - 1)).mpr (hy ▸ Or.inr (by ring))⟩
  · rintro ⟨hne, hn1, hnm1, hn2, hnm2⟩
    refine ⟨hne.symm, fun h ↦ ((hadj_iff x y).mp h).elim hnm1 hn1,
      Set.eq_empty_iff_forall_notMem.mpr ?_⟩
    rintro z ⟨hxz, hyz⟩
    rw [mem_neighborSet, hadj_iff] at hxz
    rcases hxz with rfl | rfl <;> rcases (hadj_iff _ y).mp hyz.symm with rfl | rfl
    · exact hnm2 (by ring)
    · exact hne (by ring)
    · exact hne (by ring)
    · exact hn2 (by ring)

private lemma fin_ofNat_ne_zero {n : ℕ} [NeZero n] {k : ℕ} (hk1 : 1 ≤ k) (hk2 : k < n) :
    (Fin.ofNat n k) ≠ 0 := by
  intro h
  have hval : (Fin.ofNat n k).val = 0 := congrArg Fin.val h
  simp only [Fin.val_ofNat, Nat.mod_eq_of_lt hk2] at hval
  omega

/-- For `3 ≤ n`, the cycle graph `cycleGraph n` is far-connected if and only if `7 ≤ n`. -/
theorem isFarConnected_cycleGraph_iff {n : ℕ} (hn : 3 ≤ n) :
    IsFarConnected (cycleGraph n) ↔ 7 ≤ n := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 3 := ⟨n - 3, by omega⟩
  constructor
  · intro hfar
    by_contra! hlt
    have hclosed : ∀ u v : Fin (m + 3),
        (distGeThreeGraph (cycleGraph (m + 3))).Adj u v → u.val % 3 = 0 → v.val % 3 = 0 := by
      rcases (by omega : m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3) with rfl | rfl | rfl | rfl <;> decide
    have hwalk : ∀ {a b : Fin (m + 3)},
        (distGeThreeGraph (cycleGraph (m + 3))).Walk a b → a.val % 3 = 0 → b.val % 3 = 0 := by
      intro a b p
      induction p with
      | nil => exact id
      | cons hadj _ ih => exact fun ha ↦ ih (hclosed _ _ hadj ha)
    obtain ⟨p⟩ := hfar.preconnected (0 : Fin (m + 3)) ⟨1, by omega⟩
    have hmem : (1 : ℕ) % 3 = 0 := hwalk p rfl
    omega
  · intro hge
    have hm : 4 ≤ m := by omega
    let _ : CommRing (Fin (m + 3)) := Fin.instCommRing (m + 3)
    have hne0 : ∀ {k : ℕ}, 1 ≤ k → k < m + 3 → (k : Fin (m + 3)) ≠ 0 :=
      fun hk1 hk2 ↦ fin_ofNat_ne_zero hk1 hk2
    have hadj_four : ∀ i : Fin (m + 3),
        (distGeThreeGraph (cycleGraph (m + 3))).Adj i (i + 4) := fun i ↦ by
      rw [distGeThreeGraph_cycleGraph_adj_iff]
      exact ⟨fun h ↦ hne0 (k := 4) (by omega) (by omega) (by linear_combination h),
        fun h ↦ hne0 (k := 3) (by omega) (by omega) (by linear_combination h),
        fun h ↦ hne0 (k := 5) (by omega) (by omega) (by linear_combination h),
        fun h ↦ hne0 (k := 2) (by omega) (by omega) (by linear_combination h),
        fun h ↦ hne0 (k := 6) (by omega) (by omega) (by linear_combination h)⟩
    have hadj_three : ∀ i : Fin (m + 3),
        (distGeThreeGraph (cycleGraph (m + 3))).Adj (i + 4) (i + 1) := fun i ↦ by
      rw [distGeThreeGraph_cycleGraph_adj_iff]
      exact ⟨fun h ↦ hne0 (k := 3) (by omega) (by omega) (by linear_combination -h),
        fun h ↦ hne0 (k := 4) (by omega) (by omega) (by linear_combination -h),
        fun h ↦ hne0 (k := 2) (by omega) (by omega) (by linear_combination -h),
        fun h ↦ hne0 (k := 5) (by omega) (by omega) (by linear_combination -h),
        fun h ↦ hne0 (k := 1) (by omega) (by omega) (by linear_combination -h)⟩
    have hstep : ∀ i : Fin (m + 3),
        (distGeThreeGraph (cycleGraph (m + 3))).Reachable i (i + 1) :=
      fun i ↦ (hadj_four i).reachable.trans (hadj_three i).reachable
    have hreach_zero :
        ∀ k : ℕ, (distGeThreeGraph (cycleGraph (m + 3))).Reachable 0 (k : Fin (m + 3)) := by
      intro k
      induction k with
      | zero => exact Reachable.refl 0
      | succ k ih =>
        rw [Nat.cast_add, Nat.cast_one]
        exact ih.trans (hstep (k : Fin (m + 3)))
    refine ⟨fun x y ↦ ?_⟩
    have hx : (distGeThreeGraph (cycleGraph (m + 3))).Reachable 0 x := by
      simpa using hreach_zero x.val
    have hy : (distGeThreeGraph (cycleGraph (m + 3))).Reachable 0 y := by
      simpa using hreach_zero y.val
    exact hx.symm.trans hy

end FarConnected

/-! ### 3. Counting Short Paths Across a Bipartition and Switching Discrepancy Witness -/

section CountingTwoPaths

/-- Finite set of simple paths of length `1` (`(x, none, y)`) or `2` (`(x, some z, y)`) in `G`
with initial endpoint `x ∈ X` and terminal endpoint `y ∈ Y`. When `X` and `Y` are disjoint, each
undirected path of length at most `2` with one endpoint in `X` and one endpoint in `Y` has a unique
endpoint in `X` and a unique endpoint in `Y`, and `twoPathFinset G X Y` is in canonical bijection
with such paths (`twoPathFinsetEquivPath`). -/
def twoPathFinset {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (X Y : Finset V) : Finset (V × Option V × V) :=
  Finset.univ.filter fun p ↦
    p.1 ∈ X ∧ p.2.2 ∈ Y ∧
      ((p.2.1 = none ∧ G.Adj p.1 p.2.2) ∨
        ∃ z : V, p.2.1 = some z ∧ G.Adj p.1 z ∧ G.Adj z p.2.2)

/-- Definitional unfolding of `twoPathFinset`. -/
theorem twoPathFinset_def {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (X Y : Finset V) :
    twoPathFinset G X Y =
      Finset.univ.filter fun p ↦
        p.1 ∈ X ∧ p.2.2 ∈ Y ∧
          ((p.2.1 = none ∧ G.Adj p.1 p.2.2) ∨
            ∃ z : V, p.2.1 = some z ∧ G.Adj p.1 z ∧ G.Adj z p.2.2) :=
  rfl

/-- Membership characterization for `twoPathFinset G X Y`. -/
theorem mem_twoPathFinset_iff {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {X Y : Finset V} {p : V × Option V × V} :
    p ∈ twoPathFinset G X Y ↔
      p.1 ∈ X ∧ p.2.2 ∈ Y ∧
        ((p.2.1 = none ∧ G.Adj p.1 p.2.2) ∨
          ∃ z : V, p.2.1 = some z ∧ G.Adj p.1 z ∧ G.Adj z p.2.2) := by
  simp [twoPathFinset_def]

/-- A tuple `(x, none, y)` belongs to `twoPathFinset G X Y` iff `x ∈ X`, `y ∈ Y`, and
`G.Adj x y`. -/
@[simp, grind =]
theorem mem_twoPathFinset_none {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {X Y : Finset V} {x y : V} :
    (x, none, y) ∈ twoPathFinset G X Y ↔ x ∈ X ∧ y ∈ Y ∧ G.Adj x y := by
  simp [mem_twoPathFinset_iff]

/-- A tuple `(x, some z, y)` belongs to `twoPathFinset G X Y` iff `x ∈ X`, `y ∈ Y`, `G.Adj x z`,
and `G.Adj z y`. -/
@[simp, grind =]
theorem mem_twoPathFinset_some {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {X Y : Finset V} {x z y : V} :
    (x, some z, y) ∈ twoPathFinset G X Y ↔ x ∈ X ∧ y ∈ Y ∧ G.Adj x z ∧ G.Adj z y := by
  simp [mem_twoPathFinset_iff]

/-- When `Disjoint X Y`, `twoPathFinset G X Y` corresponds bijectively to simple paths
`p : G.Walk x.1 y.1` (`p.IsPath`) of length at most `2` between `x : X` and `y : Y`. -/
def twoPathFinsetEquivPath {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {X Y : Finset V} (hdisj : Disjoint X Y) :
    twoPathFinset G X Y ≃
      {p : Σ (x : X) (y : Y), G.Walk x.1 y.1 // p.2.2.IsPath ∧ p.2.2.length ≤ 2} where
  toFun
    | ⟨(x, none, y), hp⟩ =>
      have ⟨hx, hy, hxy⟩ := mem_twoPathFinset_none.mp hp
      ⟨⟨⟨x, hx⟩, ⟨y, hy⟩, Walk.cons hxy Walk.nil⟩,
        Walk.IsPath.cons Walk.IsPath.nil (by simp [hxy.ne]), by simp⟩
    | ⟨(x, some z, y), hp⟩ =>
      have ⟨hx, hy, hxz, hzy⟩ := mem_twoPathFinset_some.mp hp
      have hxy_ne : x ≠ y := fun h ↦ Finset.disjoint_left.mp hdisj hx (h ▸ hy)
      have hpath₁ : (Walk.cons hzy Walk.nil).IsPath :=
        Walk.IsPath.cons Walk.IsPath.nil (by simp [hzy.ne])
      have hpath₂ : (Walk.cons hxz (Walk.cons hzy Walk.nil)).IsPath :=
        Walk.IsPath.cons hpath₁ (by simp [hxz.ne, hxy_ne])
      ⟨⟨⟨x, hx⟩, ⟨y, hy⟩, Walk.cons hxz (Walk.cons hzy Walk.nil)⟩, hpath₂, by simp⟩
  invFun := fun ⟨⟨⟨u, hu⟩, ⟨v, hv⟩, w⟩, _, hlen⟩ ↦
    match u, v, hu, hv, w, hlen with
    | u, _, hu, hv, .nil, _ =>
      False.elim (Finset.disjoint_left.mp hdisj hu hv)
    | u, v, hu, hv, .cons hxy .nil, _ =>
      ⟨(u, none, v), mem_twoPathFinset_none.mpr ⟨hu, hv, hxy⟩⟩
    | u, v, hu, hv, .cons (v := z) hxz (.cons hzy .nil), _ =>
      ⟨(u, some z, v), mem_twoPathFinset_some.mpr ⟨hu, hv, hxz, hzy⟩⟩
    | _, _, _, _, .cons _ (.cons _ (.cons _ _)), hlen =>
      False.elim (by simp only [Walk.length_cons] at hlen; omega)
  left_inv := by
    rintro ⟨⟨x, _ | z, y⟩, hp⟩ <;> rfl
  right_inv := by
    rintro ⟨⟨⟨u, hu⟩, ⟨v, hv⟩, w⟩, hpath, hlen⟩
    match u, v, hu, hv, w, hpath, hlen with
    | u, _, hu, hv, .nil, _, _ =>
      exact False.elim (Finset.disjoint_left.mp hdisj hu hv)
    | _, _, _, _, .cons _ .nil, _, _ => rfl
    | _, _, _, _, .cons _ (.cons _ .nil), _, _ => rfl
    | _, _, _, _, .cons _ (.cons _ (.cons _ _)), _, hlen =>
      exact False.elim (by simp only [Walk.length_cons] at hlen; omega)

private lemma sum_cut_degree_swap {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (X Y : Finset V) :
    ∑ x ∈ X, (G.neighborFinset x ∩ Y).card = ∑ y ∈ Y, (G.neighborFinset y ∩ X).card := by
  have hcard : ∀ A B : Finset V,
      ∑ u ∈ A, (G.neighborFinset u ∩ B).card =
        ((A ×ˢ B).filter fun p ↦ G.Adj p.1 p.2).card := by
    intro A B
    rw [Finset.card_filter, Finset.sum_product]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [← Finset.card_filter]
    congr 1; ext v; simp [mem_neighborFinset, and_comm]
  rw [hcard X Y, hcard Y X]
  refine Finset.card_bij (fun p _ ↦ (p.2, p.1)) ?_ ?_ ?_
  · intro p hp
    simp only [Finset.mem_filter, Finset.mem_product] at hp ⊢
    exact ⟨⟨hp.1.2, hp.1.1⟩, hp.2.symm⟩
  · rintro ⟨a₁, b₁⟩ _ ⟨a₂, b₂⟩ _ h
    simpa [Prod.ext_iff, and_comm] using h
  · rintro ⟨b, a⟩ hba
    refine ⟨(a, b), ?_, rfl⟩
    simp only [Finset.mem_filter, Finset.mem_product] at hba ⊢
    exact ⟨⟨hba.1.2, hba.1.1⟩, hba.2.symm⟩

private lemma card_twoPathFinset_eq_sum {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {d : ℕ} {X Y : Finset V}
    (hreg : G.IsRegularOfDegree d) (hdisj : Disjoint X Y) (huniv : X ∪ Y = Finset.univ) :
    (twoPathFinset G X Y).card =
      (∑ x ∈ X, (G.neighborFinset x ∩ Y).card) +
        (∑ x ∈ X, (G.neighborFinset x ∩ Y).card * (d - (G.neighborFinset x ∩ Y).card)) +
        (∑ y ∈ Y, (G.neighborFinset y ∩ X).card * (d - (G.neighborFinset y ∩ X).card)) := by
  let fnone : V × V → V × Option V × V := fun p ↦ (p.1, none, p.2)
  let fsome : V → V × V → V × Option V × V := fun z p ↦ (p.1, some z, p.2)
  let P₁ : Finset (V × Option V × V) :=
    ((X ×ˢ Y).filter fun p ↦ G.Adj p.1 p.2).image fnone
  let P₂ : Finset V → Finset (V × Option V × V) := fun S ↦
    S.biUnion fun z ↦ ((G.neighborFinset z ∩ X) ×ˢ (G.neighborFinset z ∩ Y)).image (fsome z)
  have hdecomp : twoPathFinset G X Y = (P₁ ∪ P₂ X) ∪ P₂ Y := by
    ext ⟨x, m, y⟩
    cases m with
    | none => simp [P₁, P₂, fnone, fsome, and_assoc]
    | some z =>
      simp only [mem_twoPathFinset_some, Finset.mem_union, Finset.mem_image, Finset.mem_filter,
        Finset.mem_product, Finset.mem_biUnion, Finset.mem_inter, mem_neighborFinset, P₁, P₂,
        fnone, fsome]
      constructor
      · rintro ⟨hx, hy, hxz, hzy⟩
        rcases Finset.mem_union.mp (huniv.symm ▸ Finset.mem_univ z) with hzX | hzY
        · exact Or.inl (Or.inr ⟨z, hzX, (x, y), ⟨⟨hxz.symm, hx⟩, ⟨hzy, hy⟩⟩, rfl⟩)
        · exact Or.inr ⟨z, hzY, (x, y), ⟨⟨hxz.symm, hx⟩, ⟨hzy, hy⟩⟩, rfl⟩
      · rintro ((⟨⟨_, _⟩, _, h⟩ | ⟨z', _, ⟨x', y'⟩, ⟨⟨h1, hx⟩, ⟨h2, hy⟩⟩, h⟩) |
          ⟨z', _, ⟨x', y'⟩, ⟨⟨h1, hx⟩, ⟨h2, hy⟩⟩, h⟩)
        · simp at h
        · obtain ⟨rfl, rfl, rfl⟩ : x' = x ∧ z' = z ∧ y' = y := by simpa using h
          exact ⟨hx, hy, h1.symm, h2⟩
        · obtain ⟨rfl, rfl, rfl⟩ : x' = x ∧ z' = z ∧ y' = y := by simpa using h
          exact ⟨hx, hy, h1.symm, h2⟩
  have hdisj₁ : Disjoint P₁ (P₂ X) := by
    rw [Finset.disjoint_left]
    intro p hp₁ hp₂
    simp only [Finset.mem_image, P₁, fnone] at hp₁
    simp only [Finset.mem_biUnion, Finset.mem_image, P₂, fsome] at hp₂
    rcases hp₁ with ⟨_, _, rfl⟩
    rcases hp₂ with ⟨_, _, _, _, h⟩
    simp at h
  have hdisj₂ : Disjoint (P₁ ∪ P₂ X) (P₂ Y) := by
    rw [Finset.disjoint_left]
    intro p hp hpY
    simp only [Finset.mem_biUnion, Finset.mem_image, P₂, fsome] at hpY
    rcases hpY with ⟨zY, hzY, ⟨a', b'⟩, _, rfl⟩
    rcases Finset.mem_union.mp hp with hp₁ | hpX
    · simp [P₁, fnone] at hp₁
    · simp only [Finset.mem_biUnion, Finset.mem_image, P₂, fsome] at hpX
      rcases hpX with ⟨zX, hzX, ⟨a'', b''⟩, _, h⟩
      have hzeq : zX = zY := by simpa using (congrArg (fun q ↦ q.2.1) h)
      exact Finset.disjoint_left.mp hdisj hzX (hzeq ▸ hzY)
  have hfnone_inj : Function.Injective fnone := fun _ _ h ↦ by simpa [fnone, Prod.ext_iff] using h
  have hfsome_inj : ∀ z : V, Function.Injective (fsome z) :=
    fun _ _ _ h ↦ by simpa [fsome, Prod.ext_iff] using h
  have hcard₁ : P₁.card = ∑ x ∈ X, (G.neighborFinset x ∩ Y).card := by
    rw [Finset.card_image_of_injective _ hfnone_inj, Finset.card_filter, Finset.sum_product]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [← Finset.card_filter]
    congr 1; ext y; simp [mem_neighborFinset, and_comm]
  have hdeg_split : ∀ v : V,
      (G.neighborFinset v ∩ X).card + (G.neighborFinset v ∩ Y).card = d := fun v ↦ by
    rw [← Finset.card_union_of_disjoint
        (hdisj.mono Finset.inter_subset_right Finset.inter_subset_right),
      ← Finset.inter_union_distrib_left, huniv, Finset.inter_univ, card_neighborFinset_eq_degree,
      hreg v]
  have hcard₂ : ∀ S : Finset V,
      (P₂ S).card =
        ∑ z ∈ S, (G.neighborFinset z ∩ X).card * (G.neighborFinset z ∩ Y).card := by
    intro S
    rw [Finset.card_biUnion]
    · refine Finset.sum_congr rfl fun z _ ↦ ?_
      rw [Finset.card_image_of_injective _ (hfsome_inj z), Finset.card_product]
    · intro z₁ _ z₂ _ hne
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro p hp₁ hp₂
      simp only [Finset.mem_image, fsome] at hp₁ hp₂
      rcases hp₁ with ⟨_, _, rfl⟩
      rcases hp₂ with ⟨_, _, h⟩
      exact hne (by simpa using (congrArg (fun q ↦ q.2.1) h).symm)
  rw [hdecomp, Finset.card_union_of_disjoint hdisj₂, Finset.card_union_of_disjoint hdisj₁,
    hcard₁, hcard₂ X, hcard₂ Y]
  congr 1
  · congr 1
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    have hsplit := hdeg_split x
    rw [show (G.neighborFinset x ∩ X).card = d - (G.neighborFinset x ∩ Y).card by omega, mul_comm]
  · refine Finset.sum_congr rfl fun y _ ↦ ?_
    have hsplit := hdeg_split y
    rw [show (G.neighborFinset y ∩ Y).card = d - (G.neighborFinset y ∩ X).card by omega]

/-- **Upper bound on paths of length at most `2` across a bipartition**: in a connected finite
`d`-regular graph `G` partitioned into disjoint vertex sets `X` and `Y` (`X ∪ Y = Finset.univ`),
the number of simple paths of length `1` or `2` between `X` and `Y` satisfies
`|𝒫| ≤ (|X| |Y| / (|X| + |Y|)) * (d^2 + d + 1/4)`. -/
theorem card_twoPathFinset_le {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {d : ℕ} {X Y : Finset V} (hconn : G.Connected)
    (hreg : G.IsRegularOfDegree d) (hdisj : Disjoint X Y) (huniv : X ∪ Y = Finset.univ) :
    ((twoPathFinset G X Y).card : ℚ) ≤
      ((X.card * Y.card : ℚ) / (X.card + Y.card : ℚ)) * ((d : ℚ) ^ 2 + d + 1 / 4) := by
  have hcardV_pos : 0 < Fintype.card V := Fintype.card_pos_iff.mpr hconn.nonempty
  have hsum_card : X.card + Y.card = Fintype.card V := by
    rw [← Finset.card_union_of_disjoint hdisj, huniv, Finset.card_univ]
  have hmn_pos : (0 : ℚ) < (X.card : ℚ) + (Y.card : ℚ) := by
    have : 0 < X.card + Y.card := by omega
    exact_mod_cast this
  suffices hmul :
      ((X.card : ℚ) + (Y.card : ℚ)) * ((twoPathFinset G X Y).card : ℚ) ≤
        ((X.card : ℚ) * (Y.card : ℚ)) * ((d : ℚ) ^ 2 + d + 1 / 4) by
    rw [div_mul_eq_mul_div, le_div_iff₀ hmn_pos, mul_comm ((twoPathFinset G X Y).card : ℚ)]
    exact hmul
  rcases X.eq_empty_or_nonempty with rfl | hXne
  · have hP0 : twoPathFinset G ∅ Y = ∅ := by ext p; simp [mem_twoPathFinset_iff]
    simp [hP0]
  rcases Y.eq_empty_or_nonempty with rfl | hYne
  · have hP0 : twoPathFinset G X ∅ = ∅ := by ext p; simp [mem_twoPathFinset_iff]
    simp [hP0]
  let b : V → ℕ := fun x ↦ (G.neighborFinset x ∩ Y).card
  let s : V → ℕ := fun y ↦ (G.neighborFinset y ∩ X).card
  have hb_le : ∀ x, b x ≤ d := fun x ↦
    (Finset.card_le_card Finset.inter_subset_left).trans_eq
      ((card_neighborFinset_eq_degree G x).trans (hreg x))
  have hs_le : ∀ y, s y ≤ d := fun y ↦
    (Finset.card_le_card Finset.inter_subset_left).trans_eq
      ((card_neighborFinset_eq_degree G y).trans (hreg y))
  have hP_nat : (twoPathFinset G X Y).card =
      (∑ x ∈ X, b x) + (∑ x ∈ X, b x * (d - b x)) + (∑ y ∈ Y, s y * (d - s y)) :=
    card_twoPathFinset_eq_sum hreg hdisj huniv
  let E : ℚ := ∑ x ∈ X, (b x : ℚ)
  have hE_eq : ∑ y ∈ Y, (s y : ℚ) = E := by
    dsimp [E, b, s]; exact_mod_cast (sum_cut_degree_swap G X Y).symm
  have hP_rat : ((twoPathFinset G X Y).card : ℚ) =
      (1 + 2 * (d : ℚ)) * E - (∑ x ∈ X, (b x : ℚ) ^ 2) - (∑ y ∈ Y, (s y : ℚ) ^ 2) := by
    have hsumX : ((∑ x ∈ X, b x * (d - b x) : ℕ) : ℚ) =
        (d : ℚ) * E - ∑ x ∈ X, (b x : ℚ) ^ 2 := by
      rw [Nat.cast_sum]
      calc (∑ x ∈ X, ((b x * (d - b x) : ℕ) : ℚ))
          = ∑ x ∈ X, ((b x : ℚ) * (d : ℚ) - (b x : ℚ) ^ 2) :=
            Finset.sum_congr rfl fun x _ ↦ by rw [Nat.cast_mul, Nat.cast_sub (hb_le x)]; ring
        _ = (∑ x ∈ X, (b x : ℚ) * (d : ℚ)) - ∑ x ∈ X, (b x : ℚ) ^ 2 := Finset.sum_sub_distrib _ _
        _ = (d : ℚ) * E - ∑ x ∈ X, (b x : ℚ) ^ 2 := by
            rw [Finset.mul_sum]
            exact congrArg (· - _) (Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _)
    have hsumY : ((∑ y ∈ Y, s y * (d - s y) : ℕ) : ℚ) =
        (d : ℚ) * E - ∑ y ∈ Y, (s y : ℚ) ^ 2 := by
      rw [Nat.cast_sum]
      calc (∑ y ∈ Y, ((s y * (d - s y) : ℕ) : ℚ))
          = ∑ y ∈ Y, ((s y : ℚ) * (d : ℚ) - (s y : ℚ) ^ 2) :=
            Finset.sum_congr rfl fun y _ ↦ by rw [Nat.cast_mul, Nat.cast_sub (hs_le y)]; ring
        _ = (∑ y ∈ Y, (s y : ℚ) * (d : ℚ)) - ∑ y ∈ Y, (s y : ℚ) ^ 2 := Finset.sum_sub_distrib _ _
        _ = (d : ℚ) * E - ∑ y ∈ Y, (s y : ℚ) ^ 2 := by
            rw [← hE_eq, Finset.mul_sum]
            exact congrArg (· - _) (Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _)
    rw [hP_nat, Nat.cast_add, Nat.cast_add, hsumX, hsumY, Nat.cast_sum]
    dsimp [E]; ring
  have hcsX : E ^ 2 ≤ (X.card : ℚ) * ∑ x ∈ X, (b x : ℚ) ^ 2 := by
    simpa [E] using Finset.sum_mul_sq_le_sq_mul_sq X (fun _ ↦ (1 : ℚ)) (fun x ↦ (b x : ℚ))
  have hcsY : E ^ 2 ≤ (Y.card : ℚ) * ∑ y ∈ Y, (s y : ℚ) ^ 2 := by
    simpa [hE_eq] using Finset.sum_mul_sq_le_sq_mul_sq Y (fun _ ↦ (1 : ℚ)) (fun y ↦ (s y : ℚ))
  let m : ℚ := X.card
  let n : ℚ := Y.card
  have hm_pos : 0 < m := Nat.cast_pos.mpr hXne.card_pos
  have hn_pos : 0 < n := Nat.cast_pos.mpr hYne.card_pos
  have hstep1 : m * n * ((twoPathFinset G X Y).card : ℚ) ≤
      m * n * (1 + 2 * (d : ℚ)) * E - (m + n) * E ^ 2 := by
    rw [hP_rat]
    linarith [mul_le_mul_of_nonneg_left hcsX hn_pos.le, mul_le_mul_of_nonneg_left hcsY hm_pos.le]
  have hstep2 := mul_le_mul_of_nonneg_left hstep1 hmn_pos.le
  have hsq : 0 ≤ ((m + n) * E - m * n * ((d : ℚ) + 1 / 2)) ^ 2 := sq_nonneg _
  have hcancel : (m * n) * ((m + n) * ((twoPathFinset G X Y).card : ℚ)) ≤
      (m * n) * (m * n * ((d : ℚ) ^ 2 + d + 1 / 4)) := by nlinarith
  exact le_of_mul_le_mul_left hcancel (mul_pos hm_pos hn_pos)

/-- The `2`-regular graph on `Fin 5` obtained from `cycleGraph 5` under the edge switch at
`x_i = 0`, `x_j = 1`, `x_k = 2`, `y_ℓ = 4` by deleting `{0, 4}` and `{2, 1}` and adding `{0, 2}`
and `{1, 4}`. -/
def cycleGraphFiveSwitched : SimpleGraph (Fin 5) where
  Adj u v :=
    ((cycleGraph 5).Adj u v ∧ s(u, v) ≠ s(0, 4) ∧ s(u, v) ≠ s(2, 1)) ∨
      s(u, v) = s(0, 2) ∨ s(u, v) = s(1, 4)
  symm := by
    refine ⟨fun u v h ↦ ?_⟩
    rcases h with ⟨hadj, h1, h2⟩ | h02 | h14
    · exact Or.inl ⟨hadj.symm, by rwa [Sym2.eq_swap], by rwa [Sym2.eq_swap]⟩
    · exact Or.inr (Or.inl (by rwa [Sym2.eq_swap]))
    · exact Or.inr (Or.inr (by rwa [Sym2.eq_swap]))
  loopless := by refine ⟨?_⟩; decide

/-- Definitional unfolding of `cycleGraphFiveSwitched`. -/
theorem cycleGraphFiveSwitched_def (u v : Fin 5) :
    cycleGraphFiveSwitched.Adj u v =
      (((cycleGraph 5).Adj u v ∧ s(u, v) ≠ s(0, 4) ∧ s(u, v) ≠ s(2, 1)) ∨
        s(u, v) = s(0, 2) ∨ s(u, v) = s(1, 4)) :=
  rfl

/-- Adjacency characterization for `cycleGraphFiveSwitched`. -/
@[simp, grind =]
theorem cycleGraphFiveSwitched_adj {u v : Fin 5} :
    cycleGraphFiveSwitched.Adj u v ↔
      ((cycleGraph 5).Adj u v ∧ s(u, v) ≠ s(0, 4) ∧ s(u, v) ≠ s(2, 1)) ∨
        s(u, v) = s(0, 2) ∨ s(u, v) = s(1, 4) :=
  Iff.rfl

/-- Decidable adjacency relation on `cycleGraphFiveSwitched`. -/
instance instDecidableRelCycleGraphFiveSwitchedAdj : DecidableRel cycleGraphFiveSwitched.Adj :=
  fun u v ↦
    inferInstanceAs <|
      Decidable
        (((cycleGraph 5).Adj u v ∧ s(u, v) ≠ s(0, 4) ∧ s(u, v) ≠ s(2, 1)) ∨
          s(u, v) = s(0, 2) ∨ s(u, v) = s(1, 4))

/-- Explicit `5`-cycle witness for the edge-switching step on `X = {0, 1, 2}` and `Y = {3, 4}`:
1. `cycleGraph 5` is connected and `2`-regular, `X` and `Y` partition `Fin 5`,
   `a(0) = 1 < 2 = a(1)`, `2 ∈ X \ {0}` is adjacent to `1` and not `0`, and `4 ∈ Y` is adjacent
   to `0` and not `1`;
2. `cycleGraphFiveSwitched` is `2`-regular and has the exact same `twoPathFinset` count (`6 = 6`,
   zero net gain rather than positive net gain `(2 - 1) + (1 - 0) = 2`);
3. No `2`-regular simple graph on `Fin 5` admits equal positive cut-degrees `1 ≤ r` from `X` to `Y`
   and `1 ≤ s` from `Y` to `X`. -/
theorem countingTwoPaths_switch_counterexample_cycleGraph_five :
    (cycleGraph 5).Connected ∧
      (cycleGraph 5).IsRegularOfDegree 2 ∧
      Disjoint ({0, 1, 2} : Finset (Fin 5)) {3, 4} ∧
      ({0, 1, 2} : Finset (Fin 5)) ∪ {3, 4} = Finset.univ ∧
      ((cycleGraph 5).neighborFinset 0 ∩ {0, 1, 2}).card = 1 ∧
      ((cycleGraph 5).neighborFinset 1 ∩ {0, 1, 2}).card = 2 ∧
      (2 : Fin 5) ∈ ({0, 1, 2} : Finset (Fin 5)).erase 0 ∧
      (cycleGraph 5).Adj 2 1 ∧
      ¬ (cycleGraph 5).Adj 2 0 ∧
      (4 : Fin 5) ∈ ({3, 4} : Finset (Fin 5)) ∧
      (cycleGraph 5).Adj 4 0 ∧
      ¬ (cycleGraph 5).Adj 4 1 ∧
      cycleGraphFiveSwitched.IsRegularOfDegree 2 ∧
      (twoPathFinset cycleGraphFiveSwitched {0, 1, 2} {3, 4}).card = 6 ∧
      (twoPathFinset (cycleGraph 5) {0, 1, 2} {3, 4}).card = 6 ∧
      (twoPathFinset cycleGraphFiveSwitched {0, 1, 2} {3, 4}).card =
        (twoPathFinset (cycleGraph 5) {0, 1, 2} {3, 4}).card ∧
      ¬ ∃ (G' : SimpleGraph (Fin 5)) (r s : ℕ),
        IsValencyRegular G' 2 ∧ 1 ≤ r ∧ 1 ≤ s ∧
          (∀ x ∈ ({0, 1, 2} : Finset (Fin 5)),
            (G'.neighborSet x ∩ ↑({3, 4} : Finset (Fin 5))).ncard = r) ∧
          (∀ y ∈ ({3, 4} : Finset (Fin 5)),
            (G'.neighborSet y ∩ ↑({0, 1, 2} : Finset (Fin 5))).ncard = s) := by
  have hreg_c5 : (cycleGraph 5).IsRegularOfDegree 2 := fun _ ↦ cycleGraph_degree_three_le
  have hreg_sw : cycleGraphFiveSwitched.IsRegularOfDegree 2 := by intro v; revert v; decide
  have hdisj : Disjoint ({0, 1, 2} : Finset (Fin 5)) {3, 4} := by decide
  have huniv : ({0, 1, 2} : Finset (Fin 5)) ∪ {3, 4} = Finset.univ := by decide
  have hcard_sw : (twoPathFinset cycleGraphFiveSwitched {0, 1, 2} {3, 4}).card = 6 := by
    rw [card_twoPathFinset_eq_sum hreg_sw hdisj huniv]; decide
  have hcard_c5 : (twoPathFinset (cycleGraph 5) {0, 1, 2} {3, 4}).card = 6 := by
    rw [card_twoPathFinset_eq_sum hreg_c5 hdisj huniv]; decide
  refine ⟨connected_cycleGraph_add_one, hreg_c5, hdisj, huniv, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide, by decide, hreg_sw, hcard_sw, hcard_c5,
    hcard_sw.trans hcard_c5.symm, ?_⟩
  rintro ⟨G', r, s, hreg, hr, hs, hX, hY⟩
  classical
  let _ : DecidableRel G'.Adj := Classical.decRel G'.Adj
  have hreg' : G'.IsRegularOfDegree 2 := isValencyRegular_iff_isRegularOfDegree.mp hreg
  have hncard_inter : ∀ (v : Fin 5) (S : Finset (Fin 5)),
      (G'.neighborSet v ∩ (S : Set (Fin 5))).ncard = (G'.neighborFinset v ∩ S).card :=
    fun v S ↦ (congrArg Set.ncard (by ext w; simp :
      G'.neighborSet v ∩ (S : Set (Fin 5)) = ↑(G'.neighborFinset v ∩ S))).trans
      (Set.ncard_coe_finset _)
  have hr_le : r ≤ 2 := by
    have h0 := (hncard_inter 0 {3, 4}).symm.trans (hX 0 (by decide))
    have hle := Finset.card_le_card (Finset.inter_subset_left (s₁ := G'.neighborFinset 0)
      (s₂ := {3, 4}))
    rw [card_neighborFinset_eq_degree, hreg' 0] at hle
    omega
  have hs_le : s ≤ 2 := by
    have h3 := (hncard_inter 3 {0, 1, 2}).symm.trans (hY 3 (by decide))
    have hle := Finset.card_le_card (Finset.inter_subset_left (s₁ := G'.neighborFinset 3)
      (s₂ := {0, 1, 2}))
    rw [card_neighborFinset_eq_degree, hreg' 3] at hle
    omega
  have hswap := sum_cut_degree_swap G' {0, 1, 2} {3, 4}
  have hsumX :
      ∑ x ∈ ({0, 1, 2} : Finset (Fin 5)), (G'.neighborFinset x ∩ {3, 4}).card = 3 * r := by
    rw [Finset.sum_congr rfl fun x hx ↦ (hncard_inter x {3, 4}).symm.trans (hX x hx),
      Finset.sum_const, (by decide : ({0, 1, 2} : Finset (Fin 5)).card = 3), smul_eq_mul]
  have hsumY :
      ∑ y ∈ ({3, 4} : Finset (Fin 5)), (G'.neighborFinset y ∩ {0, 1, 2}).card = 2 * s := by
    rw [Finset.sum_congr rfl fun y hy ↦ (hncard_inter y {0, 1, 2}).symm.trans (hY y hy),
      Finset.sum_const, (by decide : ({3, 4} : Finset (Fin 5)).card = 2), smul_eq_mul]
  omega

end CountingTwoPaths

/-! ### 4. Order Bound for Far-Connectedness and Conder--Schillewaert--Verret Sharpness Family -/

section OrderBoundAndSharpness

/-- Every finite `d`-regular simple graph of order strictly greater than `d^2 + d` is
far-connected. -/
theorem isFarConnected_of_lt_card {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {d : ℕ} (hreg : G.IsRegularOfDegree d)
    (hcard : d ^ 2 + d < Fintype.card V) : IsFarConnected G := by
  classical
  have _ : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  by_cases hconn : G.Connected
  · by_contra hnotFar
    obtain ⟨u, v, huv⟩ : ∃ u v : V, ¬ (distGeThreeGraph G).Reachable u v := by
      by_contra! hreach
      exact hnotFar ⟨hreach⟩
    let X : Finset V := Finset.univ.filter fun x ↦ (distGeThreeGraph G).Reachable u x
    let Y : Finset V := Finset.univ \ X
    have hdisj : Disjoint X Y := Finset.disjoint_sdiff
    have huniv : X ∪ Y = Finset.univ := Finset.union_sdiff_of_subset (Finset.subset_univ X)
    have huX : u ∈ X := Finset.mem_filter.mpr ⟨Finset.mem_univ u, Reachable.refl u⟩
    have hvY : v ∈ Y := by
      simp only [Y, X, Finset.mem_sdiff, Finset.mem_univ, Finset.mem_filter, true_and]; exact huv
    have hsurj : X ×ˢ Y ⊆ (twoPathFinset G X Y).image (fun p ↦ (p.1, p.2.2)) := by
      rintro ⟨x, y⟩ hxy
      obtain ⟨hxX, hyY⟩ := Finset.mem_product.mp hxy
      have hxReach : (distGeThreeGraph G).Reachable u x := (Finset.mem_filter.mp hxX).2
      have hyNotReach : ¬ (distGeThreeGraph G).Reachable u y := fun hyReach ↦
        (Finset.mem_sdiff.mp hyY).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ y, hyReach⟩)
      have hnotAdj3 : ¬ (distGeThreeGraph G).Adj x y :=
        fun hadj ↦ hyNotReach (hxReach.trans hadj.reachable)
      rw [distGeThreeGraph_adj_iff_commonNeighbors_eq_empty] at hnotAdj3
      have hne_xy : x ≠ y := fun h ↦ Finset.disjoint_left.mp hdisj hxX (h ▸ hyY)
      by_cases hadj : G.Adj x y
      · exact Finset.mem_image.mpr
          ⟨(x, none, y), mem_twoPathFinset_none.mpr ⟨hxX, hyY, hadj⟩, rfl⟩
      · obtain ⟨z, hxz, hyz⟩ : (G.commonNeighbors x y).Nonempty :=
          Set.nonempty_iff_ne_empty.mpr fun hempty ↦ hnotAdj3 ⟨hne_xy, hadj, hempty⟩
        exact Finset.mem_image.mpr
          ⟨(x, some z, y), mem_twoPathFinset_some.mpr ⟨hxX, hyY, hxz, hyz.symm⟩, rfl⟩
    have hprod_le : X.card * Y.card ≤ (twoPathFinset G X Y).card :=
      (Finset.card_product X Y).symm.trans_le
        ((Finset.card_le_card hsurj).trans Finset.card_image_le)
    have hprod_le_rat : ((X.card * Y.card : ℕ) : ℚ) ≤ ((twoPathFinset G X Y).card : ℚ) := by
      exact_mod_cast hprod_le
    have hub := card_twoPathFinset_le hconn hreg hdisj huniv
    have hsum_card : X.card + Y.card = Fintype.card V := by
      rw [← Finset.card_union_of_disjoint hdisj, huniv, Finset.card_univ]
    have hXY_pos : (0 : ℚ) < (X.card : ℚ) * (Y.card : ℚ) :=
      mul_pos (Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨u, huX⟩))
        (Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨v, hvY⟩))
    have hsum_pos : (0 : ℚ) < (X.card : ℚ) + (Y.card : ℚ) := by
      rw [← Nat.cast_add, hsum_card]
      exact_mod_cast (by omega : 0 < Fintype.card V)
    have hle_rat : ((X.card : ℚ) * (Y.card : ℚ)) ≤
        (((X.card : ℚ) * (Y.card : ℚ)) / ((X.card : ℚ) + (Y.card : ℚ))) *
          ((d : ℚ) ^ 2 + d + 1 / 4) := by
      simpa [Nat.cast_mul] using hprod_le_rat.trans hub
    rw [← mul_div_right_comm] at hle_rat
    have hcard_le_rat : ((X.card : ℚ) + (Y.card : ℚ)) ≤ (d : ℚ) ^ 2 + d + 1 / 4 :=
      le_of_mul_le_mul_left ((le_div_iff₀ hsum_pos).mp hle_rat) hXY_pos
    have hcard_ge_rat : ((d ^ 2 + d + 1 : ℕ) : ℚ) ≤ (X.card : ℚ) + (Y.card : ℚ) := by
      rw [← Nat.cast_add, hsum_card]; exact_mod_cast hcard
    push_cast at hcard_ge_rat
    linarith
  · exact isFarConnected_of_not_connected hconn

private lemma finite_dist_lt_three {V : Type*} {G : SimpleGraph V}
    (hfin : ∀ v : V, (G.neighborSet v).Finite) (w : V) :
    {x : V | ¬ (distGeThreeGraph G).Adj w x}.Finite := by
  refine ((Set.finite_singleton w).union
      ((hfin w).union ((hfin w).biUnion fun z _ ↦ hfin z))).subset fun x hx ↦ ?_
  rw [Set.mem_ofPred_eq, distGeThreeGraph_adj_iff_commonNeighbors_eq_empty] at hx
  by_cases hwx : w = x
  · exact Or.inl hwx.symm
  · by_cases hadj : G.Adj w x
    · exact Or.inr (Or.inl hadj)
    · obtain ⟨z, hwz, hxz⟩ : (G.commonNeighbors w x).Nonempty :=
        Set.nonempty_iff_ne_empty.mpr fun hempty ↦ hx ⟨hwx, hadj, hempty⟩
      exact Or.inr (Or.inr (Set.mem_biUnion hwz hxz.symm))

/-- Every `d`-regular simple graph (finite or infinite) whose vertex set satisfies
`d^2 + d < ENat.card V` is far-connected; in particular, every infinite `d`-regular simple graph is
far-connected. -/
theorem isFarConnected_of_lt_enatCard {V : Type*} {G : SimpleGraph V} {d : ℕ}
    (hreg : IsValencyRegular G d) (hcard : ((d ^ 2 + d : ℕ) : ℕ∞) < ENat.card V) :
    IsFarConnected G := by
  have _ : Nonempty V := (ENat.card_pos_iff_nonempty V).mp (lt_of_le_of_lt zero_le hcard)
  by_contra hnotFar
  obtain ⟨u, v, huv⟩ : ∃ u v : V, ¬ (distGeThreeGraph G).Reachable u v := by
    by_contra! hreach
    exact hnotFar ⟨hreach⟩
  have huniv_sub :
      (Set.univ : Set V) ⊆
        {x : V | ¬ (distGeThreeGraph G).Adj v x} ∪ {x : V | ¬ (distGeThreeGraph G).Adj u x} := by
    intro x _
    by_cases hux : (distGeThreeGraph G).Reachable u x
    · exact Or.inl fun hvx ↦ huv (hux.trans hvx.symm.reachable)
    · exact Or.inr fun hux_adj ↦ hux hux_adj.reachable
  have hfinUniv : (Set.univ : Set V).Finite :=
    ((finite_dist_lt_three hreg.finite_neighborSet v).union
      (finite_dist_lt_three hreg.finite_neighborSet u)).subset huniv_sub
  have _ : Finite V := Set.finite_univ_iff.mp hfinUniv
  classical
  let _ : Fintype V := Fintype.ofFinite V
  let _ : DecidableRel G.Adj := Classical.decRel G.Adj
  have hreg' : G.IsRegularOfDegree d := isValencyRegular_iff_isRegularOfDegree.mp hreg
  rw [ENat.card_eq_coe_fintype_card, Nat.cast_lt] at hcard
  exact hnotFar (isFarConnected_of_lt_card hreg' hcard)

/-- Sharpness graph of order `d^2 + d` on `Fin d ⊕ (Fin d × Fin d)`: each left vertex `Sum.inl i`
is adjacent to `Sum.inr (i, k)` for all `k : Fin d`, and two right vertices `Sum.inr (i, k)` and
`Sum.inr (j, ℓ)` are adjacent iff `i ≠ j` and `k = ℓ`. -/
def conderSharpnessGraph (d : ℕ) : SimpleGraph (Fin d ⊕ Fin d × Fin d) where
  Adj u v :=
    match u, v with
    | Sum.inl i, Sum.inr (j, _) => i = j
    | Sum.inr (j, _), Sum.inl i => i = j
    | Sum.inr (i, k), Sum.inr (j, ℓ) => i ≠ j ∧ k = ℓ
    | Sum.inl _, Sum.inl _ => False
  symm := by
    refine ⟨fun u v h ↦ ?_⟩
    rcases u with i | ⟨i, k⟩ <;> rcases v with j | ⟨j, ℓ⟩ <;> simp_all [eq_comm]
  loopless := by
    refine ⟨fun u h ↦ ?_⟩
    rcases u with i | ⟨i, k⟩ <;> simp_all

/-- Definitional unfolding of `conderSharpnessGraph`. -/
theorem conderSharpnessGraph_def (d : ℕ) (u v : Fin d ⊕ Fin d × Fin d) :
    (conderSharpnessGraph d).Adj u v =
      match u, v with
      | Sum.inl i, Sum.inr (j, _) => i = j
      | Sum.inr (j, _), Sum.inl i => i = j
      | Sum.inr (i, k), Sum.inr (j, ℓ) => i ≠ j ∧ k = ℓ
      | Sum.inl _, Sum.inl _ => False :=
  rfl

/-- Adjacency characterization for `conderSharpnessGraph d`. -/
@[simp, grind =]
theorem conderSharpnessGraph_adj {d : ℕ} {u v : Fin d ⊕ Fin d × Fin d} :
    (conderSharpnessGraph d).Adj u v ↔
      match u, v with
      | Sum.inl i, Sum.inr (j, _) => i = j
      | Sum.inr (j, _), Sum.inl i => i = j
      | Sum.inr (i, k), Sum.inr (j, ℓ) => i ≠ j ∧ k = ℓ
      | Sum.inl _, Sum.inl _ => False :=
  Iff.rfl

/-- Decidable adjacency relation on `conderSharpnessGraph d`. -/
instance instDecidableRelConderSharpnessGraphAdj (d : ℕ) :
    DecidableRel (conderSharpnessGraph d).Adj :=
  fun u v ↦ by
    rcases u with _ | ⟨_, _⟩ <;> rcases v with _ | ⟨_, _⟩ <;>
      exact decidable_of_iff' _ conderSharpnessGraph_adj

/-- The vertex set `Fin d ⊕ Fin d × Fin d` of `conderSharpnessGraph d` has cardinality `d^2 + d`. -/
theorem card_conderSharpnessGraph_verts (d : ℕ) :
    Fintype.card (Fin d ⊕ Fin d × Fin d) = d ^ 2 + d := by
  simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]; ring

/-- `conderSharpnessGraph d` is `d`-regular for every `d : ℕ`. -/
theorem isRegularOfDegree_conderSharpnessGraph (d : ℕ) :
    (conderSharpnessGraph d).IsRegularOfDegree d := by
  rintro (i | ⟨i, k⟩)
  · rw [← card_neighborFinset_eq_degree]
    have hnbhd : (conderSharpnessGraph d).neighborFinset (Sum.inl i) =
        Finset.univ.image (fun k : Fin d ↦ (Sum.inr (i, k) : Fin d ⊕ Fin d × Fin d)) := by
      ext (j | ⟨j, ℓ⟩) <;> simp [eq_comm]
    have hinj : Function.Injective (fun k : Fin d ↦ (Sum.inr (i, k) : Fin d ⊕ Fin d × Fin d)) :=
      fun _ _ h ↦ by simpa using h
    rw [hnbhd, Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
  · rw [← card_neighborFinset_eq_degree]
    have hd_pos : 1 ≤ d := by have := i.isLt; omega
    let f : Fin d → Fin d ⊕ Fin d × Fin d := fun j ↦ Sum.inr (j, k)
    have hfinj : Function.Injective f := fun _ _ h ↦ by simpa [f] using h
    let R : Finset (Fin d ⊕ Fin d × Fin d) := (Finset.univ.erase i).image f
    have hnbhd : (conderSharpnessGraph d).neighborFinset (Sum.inr (i, k)) =
        insert (Sum.inl i) R := by
      ext (j | ⟨j, ℓ⟩)
      · simp [R, f, eq_comm]
      · simp only [mem_neighborFinset, conderSharpnessGraph_adj, Finset.mem_insert,
          reduceCtorEq, false_or, Finset.mem_image, Finset.mem_erase, Finset.mem_univ, and_true,
          R, f]
        exact ⟨fun ⟨hij, hkl⟩ ↦ ⟨j, hij.symm, by rw [hkl]⟩,
          fun ⟨j', hj', h⟩ ↦ by obtain ⟨rfl, rfl⟩ : j' = j ∧ k = ℓ := by simpa using h
                                exact ⟨hj'.symm, rfl⟩⟩
    have hnotMem : (Sum.inl i : Fin d ⊕ Fin d × Fin d) ∉ R := by simp [R, f]
    rw [hnbhd, Finset.card_insert_of_notMem hnotMem, Finset.card_image_of_injective _ hfinj,
      Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin]
    omega

/-- Every left vertex `Sum.inl i` and right vertex `Sum.inr jk` in `conderSharpnessGraph d` lie at
extended distance at most `2` (via `(Sum.inl i, Sum.inr (i, jk.2), Sum.inr jk)`). -/
theorem edist_conderSharpnessGraph_inl_inr_le_two {d : ℕ} (i : Fin d) (jk : Fin d × Fin d) :
    (conderSharpnessGraph d).edist (Sum.inl i) (Sum.inr jk) ≤ 2 := by
  rcases jk with ⟨j, k⟩
  have h1 : (conderSharpnessGraph d).Adj (Sum.inl i) (Sum.inr (i, k)) := by simp
  by_cases hij : i = j
  · subst hij; exact (edist_le (Walk.cons h1 Walk.nil)).trans (by simp)
  · have h2 : (conderSharpnessGraph d).Adj (Sum.inr (i, k)) (Sum.inr (j, k)) := by simp [hij]
    exact (edist_le (Walk.cons h1 (Walk.cons h2 Walk.nil))).trans (by simp)

/-- For `1 ≤ d`, `conderSharpnessGraph d` is connected. -/
theorem connected_conderSharpnessGraph {d : ℕ} (hd : 1 ≤ d) :
    (conderSharpnessGraph d).Connected := by
  let i₀ : Fin d := ⟨0, hd⟩
  have _ : Nonempty (Fin d ⊕ Fin d × Fin d) := ⟨Sum.inl i₀⟩
  have hreach₀ : ∀ v : Fin d ⊕ Fin d × Fin d,
      (conderSharpnessGraph d).Reachable (Sum.inl i₀) v := by
    rintro (j | ⟨j, k⟩)
    · have h1 : (conderSharpnessGraph d).Adj (Sum.inl i₀) (Sum.inr (i₀, i₀)) := by simp
      by_cases hij : i₀ = j
      · subst hij; exact Reachable.refl _
      · have h2 : (conderSharpnessGraph d).Adj (Sum.inr (i₀, i₀)) (Sum.inr (j, i₀)) := by simp [hij]
        have h3 : (conderSharpnessGraph d).Adj (Sum.inr (j, i₀)) (Sum.inl j) := by simp
        exact h1.reachable.trans (h2.reachable.trans h3.reachable)
    · have h1 : (conderSharpnessGraph d).Adj (Sum.inl i₀) (Sum.inr (i₀, k)) := by simp
      by_cases hij : i₀ = j
      · subst hij; exact h1.reachable
      · have h2 : (conderSharpnessGraph d).Adj (Sum.inr (i₀, k)) (Sum.inr (j, k)) := by simp [hij]
        exact h1.reachable.trans h2.reachable
  exact ⟨fun u v ↦ (hreach₀ u).symm.trans (hreach₀ v)⟩

/-- `conderSharpnessGraph d` is never far-connected. -/
theorem not_isFarConnected_conderSharpnessGraph (d : ℕ) :
    ¬ IsFarConnected (conderSharpnessGraph d) := by
  intro hfar
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · obtain ⟨v⟩ := hfar.nonempty
    rcases v with i | ⟨i, _⟩ <;> exact i.elim0
  · let i₀ : Fin d := ⟨0, hd⟩
    let S : Set (Fin d ⊕ Fin d × Fin d) := Set.range Sum.inl
    have hclosed : ∀ {u v : Fin d ⊕ Fin d × Fin d},
        (distGeThreeGraph (conderSharpnessGraph d)).Adj u v → u ∈ S → v ∈ S := by
      rintro _ (j | jk) hadj ⟨i, rfl⟩
      · exact ⟨j, rfl⟩
      · rw [distGeThreeGraph_adj] at hadj
        have hle := edist_conderSharpnessGraph_inl_inr_le_two i jk
        exact False.elim (not_le_of_gt (lt_of_le_of_lt hle (by decide : (2 : ℕ∞) < 3)) hadj)
    have hwalk : ∀ {a b : Fin d ⊕ Fin d × Fin d},
        (distGeThreeGraph (conderSharpnessGraph d)).Walk a b → a ∈ S → b ∈ S := by
      intro a b p
      induction p with
      | nil => exact id
      | cons hadj _ ih => exact fun ha ↦ ih (hclosed hadj ha)
    obtain ⟨p⟩ := hfar.preconnected (Sum.inl i₀) (Sum.inr (i₀, i₀))
    obtain ⟨j, hj⟩ := hwalk p ⟨i₀, rfl⟩
    cases hj

/-- Bundled sharpness properties of `conderSharpnessGraph d` for `1 ≤ d`: it has order `d^2 + d`,
is `d`-regular and connected, satisfies `edist (Sum.inl i) (Sum.inr jk) ≤ 2` across the two vertex
parts, and is not far-connected. -/
theorem conderSharpnessGraph_spec {d : ℕ} (hd : 1 ≤ d) :
    Fintype.card (Fin d ⊕ Fin d × Fin d) = d ^ 2 + d ∧
      (conderSharpnessGraph d).IsRegularOfDegree d ∧
      (conderSharpnessGraph d).Connected ∧
      (∀ (i : Fin d) (jk : Fin d × Fin d),
        (conderSharpnessGraph d).edist (Sum.inl i) (Sum.inr jk) ≤ 2) ∧
      ¬ IsFarConnected (conderSharpnessGraph d) :=
  ⟨card_conderSharpnessGraph_verts d, isRegularOfDegree_conderSharpnessGraph d,
    connected_conderSharpnessGraph hd, edist_conderSharpnessGraph_inl_inr_le_two,
    not_isFarConnected_conderSharpnessGraph d⟩

/-- For `3 ≤ d`, `conderSharpnessGraph d` is not bipartite, as `{Sum.inr (0, 0), Sum.inr (1, 0),
Sum.inr (2, 0)}` spans a triangle in the right vertex set. -/
theorem not_isBipartite_conderSharpnessGraph {d : ℕ} (hd : 3 ≤ d) :
    ¬ (conderSharpnessGraph d).IsBipartite := by
  rintro ⟨c⟩
  let k₀ : Fin d := ⟨0, by omega⟩
  let v₀ : Fin d ⊕ Fin d × Fin d := Sum.inr (⟨0, by omega⟩, k₀)
  let v₁ : Fin d ⊕ Fin d × Fin d := Sum.inr (⟨1, by omega⟩, k₀)
  let v₂ : Fin d ⊕ Fin d × Fin d := Sum.inr (⟨2, by omega⟩, k₀)
  have h01 : (c v₀).val ≠ (c v₁).val := fun h ↦ c.valid (by simp [v₀, v₁]) (Fin.ext h)
  have h12 : (c v₁).val ≠ (c v₂).val := fun h ↦ c.valid (by simp [v₁, v₂]) (Fin.ext h)
  have h02 : (c v₀).val ≠ (c v₂).val := fun h ↦ c.valid (by simp [v₀, v₂]) (Fin.ext h)
  have := (c v₀).isLt; have := (c v₁).isLt; have := (c v₂).isLt
  omega

end OrderBoundAndSharpness

/-! ### 5. Twins, Complete Multipartite Classification, and Non-Existence Corollaries -/

section TwinsAndClassification

/-- Two vertices `x` and `y` in `G` are **twins** (allowing `x = y`) if they have the exact same
open neighborhood `G.neighborSet x = G.neighborSet y`. -/
def AreTwins {V : Type*} (G : SimpleGraph V) (x y : V) : Prop :=
  G.neighborSet x = G.neighborSet y

/-- Definitional unfolding of `AreTwins`. -/
theorem areTwins_def {V : Type*} (G : SimpleGraph V) (x y : V) :
    AreTwins G x y = (G.neighborSet x = G.neighborSet y) :=
  rfl

/-- Logical characterization of `AreTwins`. -/
@[simp, grind =]
theorem areTwins_iff {V : Type*} {G : SimpleGraph V} {x y : V} :
    AreTwins G x y ↔ G.neighborSet x = G.neighborSet y :=
  Iff.rfl

/-- `AreTwins G` is reflexive. -/
theorem AreTwins.refl {V : Type*} (G : SimpleGraph V) (x : V) : AreTwins G x x :=
  rfl

/-- `AreTwins G` is symmetric. -/
theorem AreTwins.symm {V : Type*} {G : SimpleGraph V} {x y : V} (h : AreTwins G x y) :
    AreTwins G y x :=
  Eq.symm h

/-- `AreTwins G` is transitive. -/
theorem AreTwins.trans {V : Type*} {G : SimpleGraph V} {x y z : V}
    (hxy : AreTwins G x y) (hyz : AreTwins G y z) : AreTwins G x z :=
  Eq.trans hxy hyz

/-- Twins in a simple graph are never adjacent. -/
theorem AreTwins.not_adj {V : Type*} {G : SimpleGraph V} {x y : V} (h : AreTwins G x y) :
    ¬ G.Adj x y := by
  intro hxy
  have hy : y ∈ G.neighborSet x := hxy
  rw [areTwins_iff.mp h] at hy
  exact G.loopless.irrefl y hy

/-- The set of all twins of `x` in `G` (including `x` itself). -/
def twinSet {V : Type*} (G : SimpleGraph V) (x : V) : Set V :=
  {y : V | AreTwins G x y}

/-- Definitional unfolding of `twinSet`. -/
theorem twinSet_def {V : Type*} (G : SimpleGraph V) (x : V) :
    twinSet G x = {y : V | AreTwins G x y} :=
  rfl

/-- Membership characterization for `twinSet`. -/
@[simp, grind =]
theorem mem_twinSet_iff {V : Type*} {G : SimpleGraph V} {x y : V} :
    y ∈ twinSet G x ↔ AreTwins G x y :=
  Iff.rfl

/-- Every vertex belongs to its own `twinSet`. -/
theorem self_mem_twinSet {V : Type*} (G : SimpleGraph V) (x : V) : x ∈ twinSet G x :=
  AreTwins.refl G x

private lemma twinSet_eq_neighborSet_sdiff_of_isFarConnected {V : Type*} {G : SimpleGraph V}
    {k t : ℕ} {x : V} (hG : IsKTRegular G k t) (hfar : IsFarConnected (localGraph G x)ᶜ)
    (y : G.neighborSet x) :
    twinSet G x = G.neighborSet y.1 \ G.neighborSet x := by
  have hsdiff_const : ∀ u v : G.neighborSet x,
      G.neighborSet u.1 \ G.neighborSet x = G.neighborSet v.1 \ G.neighborSet x := by
    intro u v
    obtain ⟨p⟩ := hfar.preconnected u v
    induction p with
    | nil => rfl
    | @cons a b c hadj _ ih =>
      have hsub : G.neighborSet x ⊆ G.neighborSet a.1 ∪ G.neighborSet b.1 :=
        (neighborSet_subset_union_iff_three_le_edist_compl_localGraph a b).mpr hadj
      exact (neighborSet_sdiff_eq_of_subset_union hG a.2 b.2 hsub).1.trans ih
  ext x'
  simp only [mem_twinSet_iff, areTwins_iff, Set.mem_sdiff, mem_neighborSet]
  refine ⟨fun heq ↦ ?_, fun ⟨hyx', hnot_xx'⟩ ↦ ?_⟩
  · have hy' : y.1 ∈ G.neighborSet x' := heq ▸ y.2
    exact ⟨hy'.symm, (areTwins_iff.mpr heq).not_adj⟩
  have hsub : G.neighborSet x ⊆ G.neighborSet x' := fun z hz ↦ by
    have hx'_mem : x' ∈ G.neighborSet z \ G.neighborSet x := by
      rw [← hsdiff_const y ⟨z, hz⟩]; exact ⟨hyx', hnot_xx'⟩
    exact hx'_mem.1.symm
  exact Set.eq_of_subset_of_ncard_le hsub
    (by rw [hG.ncard_neighborSet x, hG.ncard_neighborSet x']) (hG.finite_neighborSet x')

/-- If `G` is a `(k, t)`-regular graph (on a possibly infinite vertex set) and `(localGraph G x)ᶜ`
is far-connected at a vertex `x`, then `twinSet G x` is finite and has cardinality `k - t`. -/
theorem finite_and_ncard_twinSet_eq {V : Type*} {G : SimpleGraph V} {k t : ℕ} {x : V}
    (hG : IsKTRegular G k t) (hfar : IsFarConnected (localGraph G x)ᶜ) :
    (twinSet G x).Finite ∧ (twinSet G x).ncard = k - t := by
  obtain ⟨y₀⟩ := hfar.nonempty
  rw [twinSet_eq_neighborSet_sdiff_of_isFarConnected hG hfar y₀]
  have hyFin : (G.neighborSet y₀.1).Finite := hG.finite_neighborSet y₀.1
  refine ⟨hyFin.sdiff, ?_⟩
  have hdiff := ncard_sdiff_add_ncard_inter (G.neighborSet y₀.1) (G.neighborSet x) hyFin
  have hcn : (G.neighborSet y₀.1 ∩ G.neighborSet x).ncard = t :=
    hG.ncard_commonNeighbors y₀.2.symm
  rw [hG.ncard_neighborSet y₀.1, hcn] at hdiff
  omega

/-- Definitional identity between the complete multipartite lexicographic product
`(completeGraph (Fin r)).lexProd (⊥ : SimpleGraph (Fin m))` (`K_r[K̄_m]`) and Mathlib's
`completeEquipartiteGraph r m` on `Fin r × Fin m`. -/
theorem completeGraph_lexProd_bot_eq_completeEquipartiteGraph (r m : ℕ) :
    (completeGraph (Fin r)).lexProd (⊥ : SimpleGraph (Fin m)) = completeEquipartiteGraph r m := by
  ext ⟨u₁, w₁⟩ ⟨u₂, w₂⟩; simp

private def twinSetoid {V : Type*} (G : SimpleGraph V) : Setoid V where
  r := AreTwins G
  iseqv := ⟨AreTwins.refl G, AreTwins.symm, AreTwins.trans⟩

/-- If `G` is a connected `(k, t)`-regular graph (on an a priori possibly infinite vertex set) such
that `(localGraph G x)ᶜ` is far-connected for every vertex `x`, then `k - t` divides both `t` and
`k`, and `G` is isomorphic to the complete multipartite graph
`(completeGraph (Fin ((2 * k - t) / (k - t)))).lexProd (⊥ : SimpleGraph (Fin (k - t)))`. -/
theorem dvd_and_iso_completeMultipartite_of_forall_isFarConnected {V : Type*} {G : SimpleGraph V}
    {k t : ℕ} (hconn : G.Connected) (hG : IsKTRegular G k t)
    (hfar : ∀ x : V, IsFarConnected (localGraph G x)ᶜ) :
    (k - t) ∣ t ∧ (k - t) ∣ k ∧
      Nonempty
        (G ≃g (completeGraph (Fin ((2 * k - t) / (k - t)))).lexProd
          (⊥ : SimpleGraph (Fin (k - t)))) := by
  classical
  obtain ⟨x₀⟩ := hconn.nonempty
  obtain ⟨y₀⟩ := (hfar x₀).nonempty
  have hk_pos : 1 ≤ k := by
    rw [← hG.ncard_neighborSet x₀]
    exact (Set.ncard_pos (hG.finite_neighborSet x₀)).mpr ⟨y₀.1, y₀.2⟩
  have ht_lt_k : t + 1 ≤ k := by
    have _ : Nonempty V := ⟨x₀⟩
    exact (t_add_one_le_and_even_of_isKTRegular hk_pos hG).1
  have hm_pos : 1 ≤ k - t := by omega
  have huniv_partition : ∀ x : V, twinSet G x ∪ G.neighborSet x = Set.univ := by
    intro x
    let S : Set V := twinSet G x ∪ G.neighborSet x
    have hclosed : ∀ {u v : V}, G.Adj u v → u ∈ S → v ∈ S := by
      intro u v huv hu
      rcases hu with hu_twin | hu_nbhd
      · exact Or.inr (hu_twin.symm ▸ huv)
      · by_cases hxv : G.Adj x v
        · exact Or.inr hxv
        · have hv_mem : v ∈ G.neighborSet u \ G.neighborSet x := ⟨huv, hxv⟩
          rw [← twinSet_eq_neighborSet_sdiff_of_isFarConnected hG (hfar x) ⟨u, hu_nbhd⟩] at hv_mem
          exact Or.inl hv_mem
    have hwalk : ∀ {a b : V}, G.Walk a b → a ∈ S → b ∈ S := by
      intro a b p
      induction p with
      | nil => exact id
      | cons hadj _ ih => exact fun ha ↦ ih (hclosed hadj ha)
    ext u
    refine ⟨fun _ ↦ trivial, fun _ ↦ ?_⟩
    obtain ⟨p⟩ := hconn.preconnected x u
    exact hwalk p (Or.inl (self_mem_twinSet G x))
  have hadj_iff_not_twins : ∀ x y : V, G.Adj x y ↔ ¬ AreTwins G x y := by
    intro x y
    refine ⟨fun hxy htw ↦ htw.not_adj hxy, fun hntw ↦ ?_⟩
    have hy : y ∈ (Set.univ : Set V) := trivial
    rw [← huniv_partition x] at hy
    exact hy.resolve_left hntw
  have hfinUniv : (Set.univ : Set V).Finite := by
    rw [← huniv_partition x₀]
    exact (finite_and_ncard_twinSet_eq hG (hfar x₀)).1.union (hG.finite_neighborSet x₀)
  have _ : Finite V := Set.finite_univ_iff.mp hfinUniv
  let _ : Fintype V := Fintype.ofFinite V
  have hcardV : Fintype.card V = 2 * k - t := by
    rw [← Nat.card_eq_fintype_card, ← Set.ncard_univ, ← huniv_partition x₀]
    have hdisj : Disjoint (twinSet G x₀) (G.neighborSet x₀) :=
      Set.disjoint_left.mpr fun _ hy_tw hy_nb ↦ hy_tw.not_adj hy_nb
    have ⟨hfin_tw, hncard_tw⟩ := finite_and_ncard_twinSet_eq hG (hfar x₀)
    rw [Set.ncard_union_eq hdisj hfin_tw (hG.finite_neighborSet x₀), hncard_tw,
      hG.ncard_neighborSet x₀]
    omega
  let s := twinSetoid G
  let Q := Quotient s
  let _ : DecidableRel s.r := Classical.decRel _
  have hfiber_card : ∀ q : Q, Fintype.card {v : V // Quotient.mk s v = q} = k - t := by
    intro q
    obtain ⟨x, rfl⟩ := Quotient.exists_rep q
    have hset_eq : ({v : V | Quotient.mk s v = Quotient.mk s x} : Set V) = twinSet G x := by
      ext v
      simp only [Set.mem_ofPred_eq, Quotient.eq, mem_twinSet_iff]
      exact ⟨AreTwins.symm, AreTwins.symm⟩
    rw [← Nat.card_eq_fintype_card, ← Set.ncard_ofPred, hset_eq]
    exact (finite_and_ncard_twinSet_eq hG (hfar x)).2
  let eFiber : ∀ q : Q, {v : V // Quotient.mk s v = q} ≃ Fin (k - t) :=
    fun q ↦ Fintype.equivFinOfCardEq (hfiber_card q)
  let eProd : V ≃ Q × Fin (k - t) :=
    (Equiv.sigmaFiberEquiv (Quotient.mk s)).symm.trans
      ((Equiv.sigmaCongrRight eFiber).trans (Equiv.sigmaEquivProd Q (Fin (k - t))))
  set r := Fintype.card Q
  have hprod_card : 2 * k - t = r * (k - t) := by
    calc 2 * k - t = Fintype.card V := hcardV.symm
      _ = Fintype.card (Q × Fin (k - t)) := Fintype.card_congr eProd
      _ = r * (k - t) := by simp [r, Fintype.card_prod, Fintype.card_fin]
  have hr_eq : (2 * k - t) / (k - t) = r := hprod_card ▸ Nat.mul_div_left r hm_pos
  have hr_ge_two : 2 ≤ r :=
    (Nat.mul_le_mul_right_iff hm_pos).mp ((by omega : 2 * (k - t) ≤ 2 * k - t).trans_eq hprod_card)
  have hk_mul : k = (k - t) * (r - 1) := by
    have h2 : r * (k - t) = (k - t) * (r - 1) + (k - t) := by
      have : r = (r - 1) + 1 := by omega
      conv_lhs => rw [this]
      ring
    omega
  have ht_mul : t = (k - t) * (r - 2) := by
    have h2 : (k - t) * (r - 1) = (k - t) * (r - 2) + (k - t) := by
      rw [show r - 1 = (r - 2) + 1 by omega, mul_add, mul_one]
    omega
  let eQ : Q ≃ Fin ((2 * k - t) / (k - t)) := Fintype.equivFinOfCardEq hr_eq.symm
  let eTotal : V ≃ Fin ((2 * k - t) / (k - t)) × Fin (k - t) :=
    eProd.trans (eQ.prodCongr (Equiv.refl _))
  refine ⟨⟨r - 2, ht_mul⟩, ⟨r - 1, hk_mul⟩, ⟨{ toEquiv := eTotal, map_rel_iff' := ?_ }⟩⟩
  intro x y
  have hfst : ∀ v : V, (eTotal v).1 = eQ (Quotient.mk s v) := fun _ ↦ rfl
  have hq_iff : (Quotient.mk s x = Quotient.mk s y) ↔ AreTwins G x y := Quotient.eq
  simp only [lexProd_adj, top_adj, bot_adj, and_false, or_false, hfst, ne_eq,
    eQ.injective.eq_iff]
  rw [hadj_iff_not_twins, hq_iff]

/-- Equivalent formulation of `dvd_and_iso_completeMultipartite_of_forall_isFarConnected` using
Mathlib's `completeEquipartiteGraph ((2 * k - t) / (k - t)) (k - t)`. -/
theorem dvd_and_iso_completeEquipartiteGraph_of_forall_isFarConnected {V : Type*}
    {G : SimpleGraph V} {k t : ℕ} (hconn : G.Connected) (hG : IsKTRegular G k t)
    (hfar : ∀ x : V, IsFarConnected (localGraph G x)ᶜ) :
    (k - t) ∣ t ∧ (k - t) ∣ k ∧
      Nonempty (G ≃g completeEquipartiteGraph ((2 * k - t) / (k - t)) (k - t)) := by
  obtain ⟨ht, hk, ⟨e⟩⟩ := dvd_and_iso_completeMultipartite_of_forall_isFarConnected hconn hG hfar
  rw [← completeGraph_lexProd_bot_eq_completeEquipartiteGraph]
  exact ⟨ht, hk, ⟨e⟩⟩

/-- **Main classification of connected `(k, k - d)`-regular graphs for `k ≥ d^2 - d + 1`**: if
`1 ≤ d`, `G` is a connected `(k, k - d)`-regular graph (on an arbitrary, a priori possibly infinite
vertex set), and `d^2 - d + 1 ≤ k`, then `d` divides `k` and `G` is isomorphic to
`(completeGraph (Fin ((k + d) / d))).lexProd (⊥ : SimpleGraph (Fin d))` (`K_{(k+d)/d}[K̄_d]`). -/
theorem dvd_and_iso_completeMultipartite_of_isKTRegular_sub {V : Type*} {G : SimpleGraph V}
    {k d : ℕ} (hd : 1 ≤ d) (hconn : G.Connected) (hG : IsKTRegular G k (k - d))
    (hk : d ^ 2 - d + 1 ≤ k) :
    d ∣ k ∧
      Nonempty
        (G ≃g (completeGraph (Fin ((k + d) / d))).lexProd (⊥ : SimpleGraph (Fin d))) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hd
  have hsq_eq : (m + 1) ^ 2 - (m + 1) + 1 = m ^ 2 + m + 1 := by
    have : (m + 1) ^ 2 = (m ^ 2 + m) + (m + 1) := by ring
    omega
  rw [hsq_eq] at hk
  have hd_le_k : m + 1 ≤ k := by nlinarith
  have hsub_d : k - (k - (m + 1)) = m + 1 := by omega
  have h2k_sub : 2 * k - (k - (m + 1)) = k + (m + 1) := by omega
  have hdeg_compl : k - 1 - (k - (m + 1)) = m := by omega
  have hfar : ∀ x : V, IsFarConnected (localGraph G x)ᶜ := fun x ↦ by
    have hreg_compl : IsValencyRegular (localGraph G x)ᶜ m :=
      hdeg_compl ▸ hG.isValencyRegular_compl_localGraph x
    have hcard_x : ((m ^ 2 + m : ℕ) : ℕ∞) < ENat.card (G.neighborSet x) := by
      classical
      let _ : Fintype (G.neighborSet x) := (hG.finite_neighborSet x).fintype
      rw [ENat.card_eq_coe_fintype_card, Set.fintypeCard_eq_ncard, hG.ncard_neighborSet x,
        Nat.cast_lt]
      omega
    exact isFarConnected_of_lt_enatCard hreg_compl hcard_x
  obtain ⟨_, hdvd_k, ⟨e⟩⟩ :=
    dvd_and_iso_completeMultipartite_of_forall_isFarConnected hconn hG hfar
  rw [hsub_d] at hdvd_k
  rw [hsub_d, h2k_sub] at e
  exact ⟨hdvd_k, ⟨e⟩⟩

/-- Equivalent formulation of `dvd_and_iso_completeMultipartite_of_isKTRegular_sub` using
Mathlib's `completeEquipartiteGraph ((k + d) / d) d`. -/
theorem dvd_and_iso_completeEquipartiteGraph_of_isKTRegular_sub {V : Type*} {G : SimpleGraph V}
    {k d : ℕ} (hd : 1 ≤ d) (hconn : G.Connected) (hG : IsKTRegular G k (k - d))
    (hk : d ^ 2 - d + 1 ≤ k) :
    d ∣ k ∧ Nonempty (G ≃g completeEquipartiteGraph ((k + d) / d) d) := by
  obtain ⟨hdvd, ⟨e⟩⟩ := dvd_and_iso_completeMultipartite_of_isKTRegular_sub hd hconn hG hk
  rw [← completeGraph_lexProd_bot_eq_completeEquipartiteGraph]
  exact ⟨hdvd, ⟨e⟩⟩

/-- On any nonempty vertex type `V`, if `1 ≤ d`, `d^2 - d + 1 ≤ k`, and `¬ d ∣ k`, then no simple
graph on `V` is `(k, k - d)`-regular. -/
theorem not_isKTRegular_of_not_dvd {V : Type*} [Nonempty V] {G : SimpleGraph V} {k d : ℕ}
    (hd : 1 ≤ d) (hk : d ^ 2 - d + 1 ≤ k) (hndvd : ¬ d ∣ k) :
    ¬ IsKTRegular G k (k - d) := fun hG ↦ by
  obtain ⟨_, _, hconn, hH⟩ := exists_connected_type_zero_of_isKTRegular hG
  exact hndvd (dvd_and_iso_completeMultipartite_of_isKTRegular_sub hd hconn hH hk).1

/-- If `1 ≤ d`, `d^2 - d + 1 ≤ k`, and `¬ d ∣ k`, then no nonempty `(k, k - d)`-regular simple
graph exists (`¬ ExistsKTRegular k (k - d)`). -/
theorem not_existsKTRegular_of_not_dvd {k d : ℕ} (hd : 1 ≤ d) (hk : d ^ 2 - d + 1 ≤ k)
    (hndvd : ¬ d ∣ k) : ¬ ExistsKTRegular k (k - d) := by
  rw [existsKTRegular_iff]
  rintro ⟨_, _, _, hG⟩
  exact not_isKTRegular_of_not_dvd hd hk hndvd hG

/-- No `(7, 4)`-regular simple graph exists (`d = 3`, `3^2 - 3 + 1 = 7 ≤ 7`, `3 ∤ 7`). -/
theorem not_existsKTRegular_seven_four : ¬ ExistsKTRegular 7 4 :=
  not_existsKTRegular_of_not_dvd (k := 7) (d := 3) (by omega) (by omega) (by omega)

/-- Infinitely many parameter pairs `(k, t)` satisfy all Handshaking necessary conditions
(`1 ≤ k`, `t + 1 ≤ k`, and `Even (k * t)`) yet admit no `(k, t)`-regular graph, witnessed by the
infinite family `(6 * m + 7, 6 * m + 4)` with `k - t = 3`. -/
theorem infinite_nonexistent_kt_pairs :
    Set.Infinite
      {p : ℕ × ℕ | 1 ≤ p.1 ∧ p.2 + 1 ≤ p.1 ∧ Even (p.1 * p.2) ∧ ¬ ExistsKTRegular p.1 p.2} := by
  refine Set.infinite_of_injective_forall_mem (f := fun m : ℕ ↦ (6 * m + 7, 6 * m + 4))
    (fun m₁ m₂ h ↦ by have h1 : 6 * m₁ + 7 = 6 * m₂ + 7 := congrArg Prod.fst h; omega) fun m ↦ ?_
  refine ⟨by omega, by omega, ⟨(6 * m + 7) * (3 * m + 2), by ring⟩, ?_⟩
  rw [show 6 * m + 4 = (6 * m + 7) - 3 by omega]
  exact not_existsKTRegular_of_not_dvd (k := 6 * m + 7) (d := 3) (by omega) (by omega) (by omega)

end TwinsAndClassification

end Papers.arxiv_2112_00276

end

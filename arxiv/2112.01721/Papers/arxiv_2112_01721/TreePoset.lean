module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yen-Jen Cheng, Louis Kao, Chih-Wen Weng,
   "Sharp bounds of the $A_\alpha$-spectral radii of mixed trees", arXiv:2112.01721,
   https://arxiv.org/abs/2112.01721. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.Metric
public import Mathlib.Logic.Relation
public import Papers.arxiv_2112_01721.Defs

import Mathlib.Combinatorics.SimpleGraph.DegreeSum

/-!
# The Poset of Mixed Trees under Kelmans Transformations

This module formalizes the poset structure on mixed trees induced by admissible Kelmans
transformations from Yen-Jen Cheng, Louis Kao, and Chih-Wen Weng,
*Sharp bounds of the $A_\alpha$-spectral radii of mixed trees* (`arXiv:2112.01721`).

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

* `TreeKelmansAdmissible`: the seven local configurations preserving the mixed-tree property
  under the mixed-graph Kelmans transformation $T_b^a$.
* `existsUnique_common_neighbor_of_dist_two`: uniqueness of the common neighbor of two vertices
  at distance $2$ in a mixed tree.
* `isMixedTree_kelmansGraph_iff`: characterization of when $T_b^a$ remains a mixed tree.
* `TreeKelmansStep`, `TreeKelmansLe`, `IsMaximalMixedTree`: the tree-poset step relation,
  order relation (reflexive, transitive, antisymmetric up to isomorphism), and maximality.
* `no_digons_iff_mixedSize_eq_pred`: a mixed tree has no undirected edges iff $m = n - 1$.
* `isMaximalMixedTree_iff`: characterization of maximal mixed trees as either mixed stars or
  oriented trees in which every length-$2$ alternating configuration has a leaf endpoint.
* `exists_treeKelmansLe_maximal`: every finite mixed tree lies below a maximal mixed tree.

## Source correspondence
Section `\label{s2.7}`,
`2021_12_3_mixed_tree_spectral-radius.tex` (`arXiv:2112.01721`).

## Formalization notes
None.
-/

public section

namespace Papers.arxiv_2112_01721

open scoped BigOperators
open Finset

/-! ### 1. Underlying adjacency, walk, and isomorphism helpers -/

section Helpers

variable {V : Type*}

private theorem noArcBetween_ne {G : MixedGraph V} {a b : V} (h : NoArcBetween G a b) : a ≠ b :=
  ((noArcBetween_def G a b).mp h).1

private theorem noArcBetween_not_arc {G : MixedGraph V} {a b : V} (h : NoArcBetween G a b) :
    ¬ G.arc a b :=
  ((noArcBetween_def G a b).mp h).2.1

private theorem noArcBetween_not_arc_symm {G : MixedGraph V} {a b : V} (h : NoArcBetween G a b) :
    ¬ G.arc b a :=
  ((noArcBetween_def G a b).mp h).2.2

private theorem sum_split_two [Fintype V] [DecidableEq V] {a b : V} (hab : a ≠ b) (f : V → ℕ) :
    ∑ u : V, f u = f a + f b + ∑ u ∈ (Finset.univ.erase a).erase b, f u := by
  have ha : a ∈ (Finset.univ : Finset V) := Finset.mem_univ a
  have hb : b ∈ (Finset.univ : Finset V).erase a :=
    Finset.mem_erase.mpr ⟨hab.symm, Finset.mem_univ b⟩
  rw [← Finset.add_sum_erase _ _ ha, ← Finset.add_sum_erase _ _ hb, add_assoc]

private theorem underlyingGraph_adj_iff_toDigraph (G : MixedGraph V) (u v : V) :
    G.underlyingGraph.Adj u v ↔ G.toDigraph.Adj u v ∨ G.toDigraph.Adj v u := by
  simp only [MixedGraph.underlyingGraph_adj, MixedGraph.toDigraph_adj]
  exact ⟨fun h ↦ h.elim (fun d ↦ Or.inl (Or.inl d)) (fun h ↦ h.elim (Or.inl ∘ Or.inr)
    (Or.inr ∘ Or.inr)), fun h ↦ h.elim (fun h ↦ h.elim Or.inl (Or.inr ∘ Or.inl))
    (fun h ↦ h.elim (fun d ↦ Or.inl d.symm) (Or.inr ∘ Or.inr))⟩

private theorem toDigraph_adj_symm_of_noArcBetween {G : MixedGraph V} {a b : V}
    (hno : NoArcBetween G a b) :
    G.toDigraph.Adj a b ↔ G.toDigraph.Adj b a := by
  simp only [MixedGraph.toDigraph_adj, noArcBetween_not_arc hno, noArcBetween_not_arc_symm hno,
    or_false]
  exact ⟨fun h ↦ h.symm, fun h ↦ h.symm⟩

private theorem underlyingGraph_adj_ab_of_noArcBetween {G : MixedGraph V} {a b : V}
    (hno : NoArcBetween G a b) :
    G.underlyingGraph.Adj a b ↔ G.digon.Adj a b := by
  simp [MixedGraph.underlyingGraph_adj, noArcBetween_not_arc hno, noArcBetween_not_arc_symm hno]

private theorem isMixedTree_iso_iff {W : Type*} {T₁ : MixedGraph V} {T₂ : MixedGraph W}
    (φ : T₁.Iso T₂) : IsMixedTree T₁ ↔ IsMixedTree T₂ := by
  rw [isMixedTree_iff, isMixedTree_iff]
  exact φ.toUnderlyingGraphIso.isTree_iff

private theorem dist_eq_of_iso {W : Type*} {G : MixedGraph V} {H : MixedGraph W}
    (φ : G.Iso H) (u v : V) :
    H.underlyingGraph.dist (φ u) (φ v) = G.underlyingGraph.dist u v := by
  let ψ := φ.toUnderlyingGraphIso
  change H.underlyingGraph.dist (ψ.toHom u) (ψ.toHom v) = G.underlyingGraph.dist u v
  by_cases hr : G.underlyingGraph.Reachable u v
  · have h1 := ψ.toHom.dist_le hr
    have h2 : G.underlyingGraph.dist u v ≤ H.underlyingGraph.dist (ψ.toHom u) (ψ.toHom v) := by
      have hle := ψ.symm.toHom.dist_le (hr.map ψ.toHom)
      change G.underlyingGraph.dist (ψ.symm (ψ u)) (ψ.symm (ψ v)) ≤
        H.underlyingGraph.dist (ψ.toHom u) (ψ.toHom v) at hle
      rwa [ψ.symm_apply_apply, ψ.symm_apply_apply] at hle
    omega
  · have hr' : ¬ H.underlyingGraph.Reachable (ψ.toHom u) (ψ.toHom v) := fun h ↦ by
      have hback := h.map ψ.symm.toHom
      change G.underlyingGraph.Reachable (ψ.symm (ψ u)) (ψ.symm (ψ v)) at hback
      rw [ψ.symm_apply_apply, ψ.symm_apply_apply] at hback
      exact hr hback
    rw [SimpleGraph.dist_eq_zero_iff_eq_or_not_reachable.mpr (Or.inr hr),
      SimpleGraph.dist_eq_zero_iff_eq_or_not_reachable.mpr (Or.inr hr')]

private theorem digon_adj_iff_toDigraph (M : MixedGraph V) (x y : V) :
    M.digon.Adj x y ↔ M.toDigraph.Adj x y ∧ M.toDigraph.Adj y x := by
  simp only [MixedGraph.toDigraph_adj]
  exact ⟨fun h ↦ ⟨Or.inl h, Or.inl h.symm⟩, fun ⟨h1, h2⟩ ↦
    h1.elim id fun ha ↦ h2.elim (fun d ↦ d.symm) fun ha' ↦ (M.arc_asymm ha ha').elim⟩

private theorem arc_iff_toDigraph (M : MixedGraph V) (x y : V) :
    M.arc x y ↔ M.toDigraph.Adj x y ∧ ¬ M.toDigraph.Adj y x := by
  simp only [MixedGraph.toDigraph_adj]
  exact ⟨fun ha ↦ ⟨Or.inr ha, fun h ↦ h.elim (fun d ↦ M.disjoint_digon_arc d.symm ha)
    (M.arc_asymm ha)⟩, fun ⟨h1, h2⟩ ↦ h1.elim (fun d ↦ (h2 (Or.inl d.symm)).elim) id⟩

private def mixedGraphIsoOfDigraphEquiv {W : Type*} {G : MixedGraph V} {H : MixedGraph W}
    (e : V ≃ W) (hdir : ∀ u v : V, H.toDigraph.Adj (e u) (e v) ↔ G.toDigraph.Adj u v) :
    G.Iso H where
  toEquiv := e
  map_digon_iff' := fun {u v} ↦ by
    rw [digon_adj_iff_toDigraph H, digon_adj_iff_toDigraph G, hdir, hdir]
  map_arc_iff' := fun {u v} ↦ by
    rw [arc_iff_toDigraph H, arc_iff_toDigraph G, hdir, hdir]

private def iso_kelmansGraph_of_iso {W : Type*} [DecidableEq V] [DecidableEq W]
    {G : MixedGraph V} {H : MixedGraph W} (φ : G.Iso H) (a b : V) :
    (kelmansGraph G a b).Iso (kelmansGraph H (φ a) (φ b)) :=
  mixedGraphIsoOfDigraphEquiv φ.toEquiv fun u v ↦ by
    have hmap : ∀ x y : V, H.toDigraph.Adj (φ x) (φ y) ↔ G.toDigraph.Adj x y := fun x y ↦ by
      simp [MixedGraph.toDigraph_adj, φ.map_digon_iff, φ.map_arc_iff]
    simp only [MixedGraph.Iso.coe_toEquiv, kelmansGraph_toDigraph_adj, kelmansDirRel_def,
      EmbeddingLike.apply_eq_iff_eq, hmap]

private theorem kelmansGraph_underlyingGraph_adj_ab [DecidableEq V] (G : MixedGraph V)
    {a b : V} (hab : a ≠ b) :
    (kelmansGraph G a b).underlyingGraph.Adj a b ↔ G.underlyingGraph.Adj a b := by
  rw [underlyingGraph_adj_iff_toDigraph, underlyingGraph_adj_iff_toDigraph,
    kelmansGraph_toDigraph_adj_ab G hab, kelmansGraph_toDigraph_adj_ba G hab]

private theorem kelmansGraph_underlyingGraph_adj_ax [DecidableEq V] (G : MixedGraph V)
    (a b : V) {x : V} (hxa : x ≠ a) (hxb : x ≠ b) :
    (kelmansGraph G a b).underlyingGraph.Adj a x ↔
      G.underlyingGraph.Adj a x ∨ G.underlyingGraph.Adj b x := by
  rw [underlyingGraph_adj_iff_toDigraph, underlyingGraph_adj_iff_toDigraph,
    underlyingGraph_adj_iff_toDigraph, kelmansGraph_toDigraph_adj_aj G a b hxa hxb,
    kelmansGraph_toDigraph_adj_ia G a b hxa hxb]
  tauto

private theorem kelmansGraph_underlyingGraph_adj_bx [DecidableEq V] (G : MixedGraph V)
    {a b : V} (hab : a ≠ b) {x : V} (hxa : x ≠ a) (hxb : x ≠ b) :
    (kelmansGraph G a b).underlyingGraph.Adj b x ↔
      (G.toDigraph.Adj a x ∧ G.toDigraph.Adj b x) ∨
        (G.toDigraph.Adj x a ∧ G.toDigraph.Adj x b) := by
  rw [underlyingGraph_adj_iff_toDigraph, kelmansGraph_toDigraph_adj_bj G hab hxa hxb,
    kelmansGraph_toDigraph_adj_ib G hab hxa hxb]

private theorem kelmansGraph_underlyingGraph_adj_other [DecidableEq V] (G : MixedGraph V)
    (a b : V) {u v : V} (hua : u ≠ a) (hub : u ≠ b) (hva : v ≠ a) (hvb : v ≠ b) :
    (kelmansGraph G a b).underlyingGraph.Adj u v ↔ G.underlyingGraph.Adj u v := by
  rw [underlyingGraph_adj_iff_toDigraph, underlyingGraph_adj_iff_toDigraph,
    kelmansGraph_toDigraph_adj_other G a b hua hub hva hvb,
    kelmansGraph_toDigraph_adj_other G a b hva hvb hua hub]

private theorem kelmansGraph_underlyingGraph_adj_of_ne_right [DecidableEq V] (G : MixedGraph V)
    (a b : V) {u v : V} (hub : u ≠ b) (hvb : v ≠ b) (huv : G.underlyingGraph.Adj u v) :
    (kelmansGraph G a b).underlyingGraph.Adj u v := by
  by_cases hua : u = a
  · subst hua
    exact (kelmansGraph_underlyingGraph_adj_ax G u b huv.ne.symm hvb).mpr (Or.inl huv)
  · by_cases hva : v = a
    · subst hva
      rw [SimpleGraph.adj_comm, kelmansGraph_underlyingGraph_adj_ax G v b hua hub]
      exact Or.inl huv.symm
    · exact (kelmansGraph_underlyingGraph_adj_other G a b hua hub hva hvb).mpr huv

private theorem common_neighbor_kelmans_cond_iff (G : MixedGraph V) {a b x : V}
    (hax : G.underlyingGraph.Adj a x) (hxb : G.underlyingGraph.Adj x b) :
    ((G.toDigraph.Adj a x ∧ G.toDigraph.Adj b x) ∨
        (G.toDigraph.Adj x a ∧ G.toDigraph.Adj x b)) ↔
      (G.digon.Adj a x ∨ G.digon.Adj x b ∨
        (G.arc a x ∧ G.arc b x) ∨ (G.arc x a ∧ G.arc x b)) := by
  simp only [MixedGraph.toDigraph_adj, underlyingGraph_adj_iff_toDigraph] at hax hxb ⊢
  constructor
  · rintro (⟨hd1 | ha1, hd2 | ha2⟩ | ⟨hd1 | ha1, hd2 | ha2⟩)
    · exact Or.inl hd1
    · exact Or.inl hd1
    · exact Or.inr (Or.inl hd2.symm)
    · exact Or.inr (Or.inr (Or.inl ⟨ha1, ha2⟩))
    · exact Or.inl hd1.symm
    · exact Or.inl hd1.symm
    · exact Or.inr (Or.inl hd2)
    · exact Or.inr (Or.inr (Or.inr ⟨ha1, ha2⟩))
  · rintro (hd1 | hd2 | ⟨ha1, ha2⟩ | ⟨ha1, ha2⟩)
    · rcases hxb with h | h
      · exact Or.inr ⟨Or.inl hd1.symm, h⟩
      · exact Or.inl ⟨Or.inl hd1, h⟩
    · rcases hax with h | h
      · exact Or.inl ⟨h, Or.inl hd2.symm⟩
      · exact Or.inr ⟨h, Or.inl hd2⟩
    · exact Or.inl ⟨Or.inr ha1, Or.inr ha2⟩
    · exact Or.inr ⟨Or.inr ha1, Or.inr ha2⟩

private theorem no_common_neighbor_of_adj_in_tree {T : MixedGraph V} (hT : IsMixedTree T)
    {a b x : V} (hab : T.underlyingGraph.Adj a b)
    (hax : T.underlyingGraph.Adj a x) (hxb : T.underlyingGraph.Adj x b) : False := by
  rw [isMixedTree_iff] at hT
  have hp1 : (SimpleGraph.Walk.cons hab .nil).IsPath := by
    rw [SimpleGraph.Walk.isPath_def]; simp [hab.ne]
  have hp2 : (SimpleGraph.Walk.cons hax (SimpleGraph.Walk.cons hxb .nil)).IsPath := by
    rw [SimpleGraph.Walk.isPath_def]; simp [hax.ne, hab.ne, hxb.ne]
  have hlen := congrArg SimpleGraph.Walk.length ((hT.existsUnique_path a b).unique hp1 hp2)
  simp at hlen

private theorem transfer_walk_not_mem [DecidableEq V] (G : MixedGraph V) (a b : V) :
    ∀ {u v : V} (p : G.underlyingGraph.Walk u v), b ∉ p.support →
      ∃ q : (kelmansGraph G a b).underlyingGraph.Walk u v, q.support = p.support
  | _, _, .nil, _ => ⟨.nil, rfl⟩
  | u, _, .cons (v := w) huw p', hnot => by
    simp only [SimpleGraph.Walk.support_cons, List.mem_cons, not_or] at hnot
    have hub : u ≠ b := fun h ↦ hnot.1 h.symm
    have hwb : w ≠ b := fun h ↦ hnot.2 (h ▸ SimpleGraph.Walk.start_mem_support p')
    obtain ⟨q', hq'⟩ := transfer_walk_not_mem G a b p' hnot.2
    exact ⟨SimpleGraph.Walk.cons
      (kelmansGraph_underlyingGraph_adj_of_ne_right G a b hub hwb huw) q', by simp [hq']⟩

end Helpers

/-! ### 2. Admissible tree Kelmans pairs and characterization of tree preservation -/

section TreePreservation

variable {V : Type*}

/-- The seven local configurations on a pair `(a, b)` of vertices in a mixed tree `T` under which
the Kelmans transformation $T_b^a$ remains a mixed tree: `a` and `b` have no oriented arc between
them, and either they share an undirected edge or they are at distance $2$ with a common neighbor
`x` forming one of $a - x - b$, $a - x \to b$, $a - x \leftarrow b$, $a \to x - b$,
$a \leftarrow x - b$, $a \to x \leftarrow b$, or $a \leftarrow x \to b$. -/
def TreeKelmansAdmissible (T : MixedGraph V) (a b : V) : Prop :=
  NoArcBetween T a b ∧
    (T.digon.Adj a b ∨
      (T.underlyingGraph.dist a b = 2 ∧
        ∃ x : V,
          T.underlyingGraph.Adj a x ∧ T.underlyingGraph.Adj x b ∧
            (T.digon.Adj a x ∨ T.digon.Adj x b ∨
              (T.arc a x ∧ T.arc b x) ∨ (T.arc x a ∧ T.arc x b))))

/-- Definitional expansion of `TreeKelmansAdmissible`. -/
theorem treeKelmansAdmissible_def (T : MixedGraph V) (a b : V) :
    TreeKelmansAdmissible T a b ↔
      NoArcBetween T a b ∧
        (T.digon.Adj a b ∨
          (T.underlyingGraph.dist a b = 2 ∧
            ∃ x : V,
              T.underlyingGraph.Adj a x ∧ T.underlyingGraph.Adj x b ∧
                (T.digon.Adj a x ∨ T.digon.Adj x b ∨
                  (T.arc a x ∧ T.arc b x) ∨ (T.arc x a ∧ T.arc x b)))) := by
  rfl

/-- An admissible tree Kelmans pair has no oriented arc between its endpoints. -/
theorem TreeKelmansAdmissible.noArcBetween {T : MixedGraph V} {a b : V}
    (h : TreeKelmansAdmissible T a b) : NoArcBetween T a b :=
  h.1

/-- `TreeKelmansAdmissible` is symmetric in `a` and `b`. -/
theorem TreeKelmansAdmissible.symm {T : MixedGraph V} {a b : V}
    (h : TreeKelmansAdmissible T a b) : TreeKelmansAdmissible T b a := by
  refine ⟨h.1.symm, ?_⟩
  rcases h.2 with hdig | ⟨hd, x, hax, hxb, hcond⟩
  · exact Or.inl hdig.symm
  · refine Or.inr ⟨by rw [SimpleGraph.dist_comm]; exact hd, x, hxb.symm, hax.symm, ?_⟩
    rcases hcond with h1 | h2 | ⟨h3, h4⟩ | ⟨h3, h4⟩
    · exact Or.inr (Or.inl h1.symm)
    · exact Or.inl h2.symm
    · exact Or.inr (Or.inr (Or.inl ⟨h4, h3⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨h4, h3⟩))

private theorem treeKelmansAdmissible_iso_iff {W : Type*} {T₁ : MixedGraph V} {T₂ : MixedGraph W}
    (φ : T₁.Iso T₂) (a b : V) :
    TreeKelmansAdmissible T₂ (φ a) (φ b) ↔ TreeKelmansAdmissible T₁ a b := by
  have hno : NoArcBetween T₂ (φ a) (φ b) ↔ NoArcBetween T₁ a b := by
    simp only [noArcBetween_def, ne_eq, EmbeddingLike.apply_eq_iff_eq, φ.map_arc_iff]
  have hadj : ∀ u v : V,
      T₂.underlyingGraph.Adj (φ u) (φ v) ↔ T₁.underlyingGraph.Adj u v := fun u v ↦
    φ.toUnderlyingGraphIso.map_rel_iff
  simp only [treeKelmansAdmissible_def, hno, φ.map_digon_iff, dist_eq_of_iso φ]
  refine and_congr_right fun _ ↦ or_congr_right <| and_congr_right fun _ ↦ ?_
  constructor
  · rintro ⟨y, hay, hyb, hcond⟩
    have hfy : φ (φ.symm y) = y := φ.apply_symm_apply y
    refine ⟨φ.symm y, (hadj a (φ.symm y)).mp (by rwa [hfy]),
      (hadj (φ.symm y) b).mp (by rwa [hfy]), ?_⟩
    rcases hcond with h1 | h2 | ⟨h3, h4⟩ | ⟨h3, h4⟩
    · exact Or.inl (φ.map_digon_iff.mp (by rwa [hfy]))
    · exact Or.inr (Or.inl (φ.map_digon_iff.mp (by rwa [hfy])))
    · exact Or.inr (Or.inr (Or.inl
        ⟨φ.map_arc_iff.mp (by rwa [hfy]), φ.map_arc_iff.mp (by rwa [hfy])⟩))
    · exact Or.inr (Or.inr (Or.inr
        ⟨φ.map_arc_iff.mp (by rwa [hfy]), φ.map_arc_iff.mp (by rwa [hfy])⟩))
  · rintro ⟨x, hax, hxb, hcond⟩
    refine ⟨φ x, (hadj a x).mpr hax, (hadj x b).mpr hxb, ?_⟩
    rcases hcond with h1 | h2 | ⟨h3, h4⟩ | ⟨h3, h4⟩
    · exact Or.inl (φ.map_digon_iff.mpr h1)
    · exact Or.inr (Or.inl (φ.map_digon_iff.mpr h2))
    · exact Or.inr (Or.inr (Or.inl ⟨φ.map_arc_iff.mpr h3, φ.map_arc_iff.mpr h4⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨φ.map_arc_iff.mpr h3, φ.map_arc_iff.mpr h4⟩))

/-- In a mixed tree, any two vertices at distance $2$ have a unique common neighbor in the
underlying tree. -/
theorem existsUnique_common_neighbor_of_dist_two {T : MixedGraph V} (hT : IsMixedTree T)
    {a b : V} (hd : T.underlyingGraph.dist a b = 2) :
    ∃! x : V, T.underlyingGraph.Adj a x ∧ T.underlyingGraph.Adj x b := by
  rw [isMixedTree_iff] at hT
  have hab : a ≠ b := fun h ↦ by subst h; simp at hd
  obtain ⟨p, hp_len⟩ := hT.connected.exists_walk_length_eq_dist a b
  rw [hd] at hp_len
  cases p with
  | nil => simp at hp_len
  | @cons _ x _ hax p1 =>
    cases p1 with
    | nil => simp at hp_len
    | @cons _ y _ hxy p2 =>
      cases p2 with
      | nil =>
        refine ⟨x, ⟨hax, hxy⟩, fun z ⟨haz, hzb⟩ ↦ ?_⟩
        have hpx : (SimpleGraph.Walk.cons hax (SimpleGraph.Walk.cons hxy .nil)).IsPath := by
          rw [SimpleGraph.Walk.isPath_def]; simp [hax.ne, hab, hxy.ne]
        have hpz : (SimpleGraph.Walk.cons haz (SimpleGraph.Walk.cons hzb .nil)).IsPath := by
          rw [SimpleGraph.Walk.isPath_def]; simp [haz.ne, hab, hzb.ne]
        have hsupp := congrArg SimpleGraph.Walk.support ((hT.existsUnique_path a b).unique hpz hpx)
        simpa using hsupp
      | cons _ _ => simp at hp_len

private theorem kelmansGraph_edgeFinset_card_eq [Fintype V] [DecidableEq V] {T : MixedGraph V}
    [DecidableRel T.digon.Adj] [DecidableRel T.arc] {a b : V}
    [DecidableRel (kelmansGraph T a b).digon.Adj] [DecidableRel (kelmansGraph T a b).arc]
    (hT : IsMixedTree T) (hadm : TreeKelmansAdmissible T a b) :
    (kelmansGraph T a b).underlyingGraph.edgeFinset.card = T.underlyingGraph.edgeFinset.card := by
  have hab : a ≠ b := noArcBetween_ne hadm.1
  have hcomm : ∀ (M : MixedGraph V) (x y : V),
      M.underlyingGraph.Adj x y ↔ M.underlyingGraph.Adj y x :=
    fun _ _ _ ↦ ⟨SimpleGraph.Adj.symm, SimpleGraph.Adj.symm⟩
  have hcommon : ∀ u : V, u ≠ a → u ≠ b →
      T.underlyingGraph.Adj a u → T.underlyingGraph.Adj b u →
      (kelmansGraph T a b).underlyingGraph.Adj b u := fun u hua hub hau hbu ↦ by
    rcases hadm.2 with hdig | ⟨hd, x, hax, hxb, hcond⟩
    · exact (no_common_neighbor_of_adj_in_tree hT (Or.inl hdig) hau hbu.symm).elim
    · obtain ⟨_, _, hyu⟩ := existsUnique_common_neighbor_of_dist_two hT hd
      have hxu : u = x := (hyu u ⟨hau, hbu.symm⟩).trans (hyu x ⟨hax, hxb⟩).symm
      subst hxu
      rw [kelmansGraph_underlyingGraph_adj_bx T hab hua hub]
      exact (common_neighbor_kelmans_cond_iff T hau hbu.symm).mpr hcond
  have hbx_imp : ∀ {u : V}, u ≠ a → u ≠ b → (kelmansGraph T a b).underlyingGraph.Adj b u →
      T.underlyingGraph.Adj a u ∧ T.underlyingGraph.Adj b u := fun {u} hua hub h ↦ by
    rw [kelmansGraph_underlyingGraph_adj_bx T hab hua hub] at h
    rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
      exact ⟨(underlyingGraph_adj_iff_toDigraph T a u).mpr (by tauto),
        (underlyingGraph_adj_iff_toDigraph T b u).mpr (by tauto)⟩
  have hpair : ∀ u : V, u ≠ a → u ≠ b →
      (if (kelmansGraph T a b).underlyingGraph.Adj a u then 1 else 0) +
          (if (kelmansGraph T a b).underlyingGraph.Adj b u then 1 else 0) =
        (if T.underlyingGraph.Adj a u then 1 else 0) +
          (if T.underlyingGraph.Adj b u then 1 else 0) := fun u hua hub ↦ by
    have h1 := kelmansGraph_underlyingGraph_adj_ax T a b hua hub
    by_cases hau : T.underlyingGraph.Adj a u <;> by_cases hbu : T.underlyingGraph.Adj b u
    · simp only [hau, hbu, h1.mpr (Or.inl hau), hcommon u hua hub hau hbu, ↓reduceIte]
    · have hnbu : ¬ (kelmansGraph T a b).underlyingGraph.Adj b u :=
        fun h ↦ hbu (hbx_imp hua hub h).2
      simp only [hau, hbu, h1.mpr (Or.inl hau), hnbu, ↓reduceIte]
    · have hnbu : ¬ (kelmansGraph T a b).underlyingGraph.Adj b u :=
        fun h ↦ hau (hbx_imp hua hub h).1
      simp only [hau, hbu, h1.mpr (Or.inr hbu), hnbu, ↓reduceIte]
    · have hnbu : ¬ (kelmansGraph T a b).underlyingGraph.Adj b u :=
        fun h ↦ hau (hbx_imp hua hub h).1
      have hnau : ¬ (kelmansGraph T a b).underlyingGraph.Adj a u := by rw [h1]; tauto
      simp only [hau, hbu, hnau, hnbu, ↓reduceIte]
  have hdeg_sum : ∀ (G : SimpleGraph V) [DecidableRel G.Adj] (u : V),
      G.degree u = ∑ v : V, if G.Adj u v then 1 else 0 := fun G _ u ↦ by
    rw [← SimpleGraph.card_neighborFinset_eq_degree, Finset.card_eq_sum_ones, ← Finset.sum_filter]
    exact Finset.sum_congr (by ext v; simp [SimpleGraph.mem_neighborFinset]) fun _ _ ↦ rfl
  have hother : ∀ u ∈ (Finset.univ.erase a).erase b,
      (kelmansGraph T a b).underlyingGraph.degree u = T.underlyingGraph.degree u := fun u hu ↦ by
    have hub : u ≠ b := (Finset.mem_erase.mp hu).1
    have hua : u ≠ a := (Finset.mem_erase.mp (Finset.mem_erase.mp hu).2).1
    rw [hdeg_sum, hdeg_sum, sum_split_two hab, sum_split_two hab]
    have hrest :
        ∑ v ∈ (Finset.univ.erase a).erase b,
            (if (kelmansGraph T a b).underlyingGraph.Adj u v then 1 else 0) =
          ∑ v ∈ (Finset.univ.erase a).erase b, (if T.underlyingGraph.Adj u v then 1 else 0) :=
      Finset.sum_congr rfl fun v hv ↦ by
        simp only [kelmansGraph_underlyingGraph_adj_other T a b hua hub
          (Finset.mem_erase.mp (Finset.mem_erase.mp hv).2).1 (Finset.mem_erase.mp hv).1]
    have hsym := hpair u hua hub
    rw [hrest]
    simp only [hcomm (kelmansGraph T a b) u a, hcomm (kelmansGraph T a b) u b,
      hcomm T u a, hcomm T u b]
    omega
  have hab_deg :
      (kelmansGraph T a b).underlyingGraph.degree a +
          (kelmansGraph T a b).underlyingGraph.degree b =
        T.underlyingGraph.degree a + T.underlyingGraph.degree b := by
    rw [hdeg_sum, hdeg_sum, hdeg_sum, hdeg_sum, sum_split_two hab, sum_split_two hab,
      sum_split_two hab, sum_split_two hab]
    simp only [SimpleGraph.irrefl, ↓reduceIte, zero_add, add_zero,
      hcomm (kelmansGraph T a b) b a, hcomm T b a, kelmansGraph_underlyingGraph_adj_ab T hab]
    have hsum_pair :
        (∑ v ∈ (Finset.univ.erase a).erase b,
            (if (kelmansGraph T a b).underlyingGraph.Adj a v then 1 else 0)) +
          (∑ v ∈ (Finset.univ.erase a).erase b,
            (if (kelmansGraph T a b).underlyingGraph.Adj b v then 1 else 0)) =
        (∑ v ∈ (Finset.univ.erase a).erase b, (if T.underlyingGraph.Adj a v then 1 else 0)) +
          (∑ v ∈ (Finset.univ.erase a).erase b, (if T.underlyingGraph.Adj b v then 1 else 0)) := by
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun v hv ↦ hpair v
        (Finset.mem_erase.mp (Finset.mem_erase.mp hv).2).1 (Finset.mem_erase.mp hv).1
    omega
  have hsum_deg :
      ∑ u : V, (kelmansGraph T a b).underlyingGraph.degree u =
        ∑ u : V, T.underlyingGraph.degree u := by
    rw [sum_split_two hab (fun u ↦ (kelmansGraph T a b).underlyingGraph.degree u),
      sum_split_two hab (fun u ↦ T.underlyingGraph.degree u), hab_deg, Finset.sum_congr rfl hother]
  have h1 := SimpleGraph.sum_degrees_eq_twice_card_edges (kelmansGraph T a b).underlyingGraph
  have h2 := SimpleGraph.sum_degrees_eq_twice_card_edges T.underlyingGraph
  omega

/-- A mixed-graph Kelmans transformation $T_b^a$ of a finite mixed tree $T$ (where `a, b` have no
oriented arc between them) remains a mixed tree if and only if `(a, b)` satisfies one of the seven
admissible local configurations (`TreeKelmansAdmissible T a b`). -/
theorem isMixedTree_kelmansGraph_iff [Finite V] [DecidableEq V] {T : MixedGraph V}
    {a b : V} (hT : IsMixedTree T) (hno : NoArcBetween T a b) :
    IsMixedTree (kelmansGraph T a b) ↔ TreeKelmansAdmissible T a b := by
  have _ : Fintype V := Fintype.ofFinite V
  have hT_tree : T.underlyingGraph.IsTree := (isMixedTree_iff T).mp hT
  have hab : a ≠ b := noArcBetween_ne hno
  set T' := kelmansGraph T a b
  constructor
  · intro hT'
    have hT'_tree : T'.underlyingGraph.IsTree := (isMixedTree_iff T').mp hT'
    have hdist_pos : 1 ≤ T.underlyingGraph.dist a b := by
      have hne0 : T.underlyingGraph.dist a b ≠ 0 := fun h0 ↦
        hab ((SimpleGraph.dist_eq_zero_iff_eq_or_not_reachable.mp h0).resolve_right
          (not_not.mpr (hT_tree.connected a b)))
      omega
    by_cases hd1 : T.underlyingGraph.dist a b = 1
    · exact ⟨hno, Or.inl ((underlyingGraph_adj_ab_of_noArcBetween hno).mp
        (SimpleGraph.dist_eq_one_iff_adj.mp hd1))⟩
    · by_cases hd2 : T.underlyingGraph.dist a b = 2
      · obtain ⟨x, ⟨hax, hxb⟩, hx_uniq⟩ := existsUnique_common_neighbor_of_dist_two hT hd2
        have hxa : x ≠ a := hax.ne.symm
        have hxb_ne : x ≠ b := hxb.ne
        have hbx' : T'.underlyingGraph.Adj b x := by
          by_contra hnbx'
          have hisol : ∀ y : V, ¬ T'.underlyingGraph.Adj b y := fun y hby' ↦ by
            by_cases hyb : y = b
            · exact hby'.ne hyb.symm
            · by_cases hya : y = a
              · subst hya
                exact hd1 (SimpleGraph.dist_eq_one_iff_adj.mpr
                  ((kelmansGraph_underlyingGraph_adj_ab T hab).mp hby'.symm))
              · rw [kelmansGraph_underlyingGraph_adj_bx T hab hya hyb] at hby'
                have hay : T.underlyingGraph.Adj a y := hby'.elim
                  (fun h ↦ (underlyingGraph_adj_iff_toDigraph T a y).mpr (Or.inl h.1))
                  (fun h ↦ (underlyingGraph_adj_iff_toDigraph T a y).mpr (Or.inr h.1))
                have hby : T.underlyingGraph.Adj b y := hby'.elim
                  (fun h ↦ (underlyingGraph_adj_iff_toDigraph T b y).mpr (Or.inl h.2))
                  (fun h ↦ (underlyingGraph_adj_iff_toDigraph T b y).mpr (Or.inr h.2))
                have hyx : y = x := hx_uniq y ⟨hay, hby.symm⟩
                subst hyx
                exact hnbx' ((kelmansGraph_underlyingGraph_adj_bx T hab hxa hxb_ne).mpr hby')
          obtain ⟨p⟩ := hT'_tree.connected b a
          cases p with
          | nil => exact hab rfl
          | cons hby _ => exact hisol _ hby
        rw [kelmansGraph_underlyingGraph_adj_bx T hab hxa hxb_ne] at hbx'
        exact ⟨hno, Or.inr ⟨hd2, x, hax, hxb,
          (common_neighbor_kelmans_cond_iff T hax hxb).mp hbx'⟩⟩
      · exfalso
        have hd3 : 3 ≤ T.underlyingGraph.dist b a := by rw [SimpleGraph.dist_comm]; omega
        obtain ⟨p, hp_len⟩ := hT_tree.connected.exists_walk_length_eq_dist b a
        have hp_path : p.IsPath := SimpleGraph.Walk.isPath_of_length_eq_dist p hp_len
        cases p with
        | nil =>
          rw [SimpleGraph.Walk.length_nil] at hp_len
          omega
        | @cons _ v _ hbv p1 =>
          have hlen1 : 2 ≤ p1.length := by
            simp only [SimpleGraph.Walk.length_cons] at hp_len; omega
          rw [SimpleGraph.Walk.isPath_def, SimpleGraph.Walk.support_cons,
            List.nodup_cons] at hp_path
          have hva : v ≠ a := fun h ↦ by
            subst h
            have : T.underlyingGraph.dist b v ≤ 1 := by
              simpa using SimpleGraph.dist_le (SimpleGraph.Walk.cons hbv .nil)
            omega
          have hav' : T'.underlyingGraph.Adj a v :=
            (kelmansGraph_underlyingGraph_adj_ax T a b hva hbv.ne.symm).mpr (Or.inr hbv)
          obtain ⟨q, hq_supp⟩ := transfer_walk_not_mem T a b p1 hp_path.1
          have hq_path : q.IsPath := by rw [SimpleGraph.Walk.isPath_def, hq_supp]; exact hp_path.2
          have hq_len : q.length = p1.length := by
            have := congrArg List.length hq_supp
            simp only [SimpleGraph.Walk.length_support] at this; omega
          have hpath1 : (SimpleGraph.Walk.cons hav' .nil).IsPath := by
            rw [SimpleGraph.Walk.isPath_def]; simp [hav'.ne]
          have hlen_eq := congrArg SimpleGraph.Walk.length
            ((hT'_tree.existsUnique_path a v).unique hpath1 hq_path.reverse)
          simp only [SimpleGraph.Walk.length_cons, SimpleGraph.Walk.length_nil,
            SimpleGraph.Walk.length_reverse, hq_len] at hlen_eq
          omega
  · intro hadm
    have hreach_ab : T'.underlyingGraph.Reachable a b := by
      rcases hadm.2 with hdig | ⟨_, x, hax, hxb, hcond⟩
      · exact SimpleGraph.Adj.reachable
          ((kelmansGraph_underlyingGraph_adj_ab T hab).mpr (Or.inl hdig))
      · have hax' : T'.underlyingGraph.Adj a x :=
          (kelmansGraph_underlyingGraph_adj_ax T a b hax.ne.symm hxb.ne).mpr (Or.inl hax)
        have hbx' : T'.underlyingGraph.Adj b x :=
          (kelmansGraph_underlyingGraph_adj_bx T hab hax.ne.symm hxb.ne).mpr
            ((common_neighbor_kelmans_cond_iff T hax hxb).mpr hcond)
        exact (SimpleGraph.Adj.reachable hax').trans (SimpleGraph.Adj.reachable hbx'.symm)
    have hreach_step : ∀ {u w : V}, T.underlyingGraph.Adj u w →
        T'.underlyingGraph.Reachable a u → T'.underlyingGraph.Reachable a w := fun {u w} huw hu ↦ by
      by_cases hwa : w = a
      · subst hwa; exact SimpleGraph.Reachable.refl _
      · by_cases hwb : w = b
        · subst hwb; exact hreach_ab
        · by_cases hub : u = b
          · subst hub
            exact SimpleGraph.Adj.reachable
              ((kelmansGraph_underlyingGraph_adj_ax T a u hwa hwb).mpr (Or.inr huw))
          · exact hu.trans (SimpleGraph.Adj.reachable
              (kelmansGraph_underlyingGraph_adj_of_ne_right T a b hub hwb huw))
    have hreach_walk : ∀ {u w : V} (p : T.underlyingGraph.Walk u w),
        T'.underlyingGraph.Reachable a u → T'.underlyingGraph.Reachable a w := by
      intro u w p
      induction p with
      | nil => exact id
      | cons hstep _ ih => exact fun hu ↦ ih (hreach_step hstep hu)
    have hconn' : T'.underlyingGraph.Connected := by
      rw [SimpleGraph.connected_iff_exists_forall_reachable]
      refine ⟨a, fun w ↦ ?_⟩
      obtain ⟨p⟩ := hT_tree.connected a w
      exact hreach_walk p (SimpleGraph.Reachable.refl a)
    classical
    rw [isMixedTree_iff, SimpleGraph.isTree_iff_connected_and_card]
    refine ⟨hconn', ?_⟩
    have hcard_T : Nat.card T.underlyingGraph.edgeSet + 1 = Nat.card V :=
      (SimpleGraph.isTree_iff_connected_and_card.mp hT_tree).2
    have hcard_eq : Nat.card T'.underlyingGraph.edgeSet = Nat.card T.underlyingGraph.edgeSet := by
      rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card,
        ← Set.toFinset_card, ← Set.toFinset_card]
      exact kelmansGraph_edgeFinset_card_eq hT hadm
    omega

end TreePreservation

/-! ### 3. Degree-square potential and isomorphism criterion for Kelmans steps -/

section KelmansIsoPotential

variable {V : Type*}

private theorem outNeighbors_kelmansGraph_a [Fintype V] [DecidableEq V] (G : MixedGraph V)
    [DecidableRel G.digon.Adj] [DecidableRel G.arc] {a b : V}
    [DecidableRel (kelmansGraph G a b).digon.Adj] [DecidableRel (kelmansGraph G a b).arc] :
    (outNeighbors (kelmansGraph G a b) a).erase b =
      (outNeighbors G a).erase b ∪ (outNeighbors G b).erase a := by
  ext v; simp only [Finset.mem_erase, Finset.mem_union, mem_outNeighbors]
  by_cases hvb : v = b
  · subst hvb; simp [MixedGraph.toDigraph_adj]
  · by_cases hva : v = a
    · subst hva; simp [MixedGraph.toDigraph_adj]
    · rw [kelmansGraph_toDigraph_adj_aj G a b hva hvb]; tauto

private theorem outNeighbors_kelmansGraph_b [Fintype V] [DecidableEq V] (G : MixedGraph V)
    [DecidableRel G.digon.Adj] [DecidableRel G.arc] {a b : V} (hab : a ≠ b)
    [DecidableRel (kelmansGraph G a b).digon.Adj] [DecidableRel (kelmansGraph G a b).arc] :
    (outNeighbors (kelmansGraph G a b) b).erase a =
      (outNeighbors G a).erase b ∩ (outNeighbors G b).erase a := by
  ext v; simp only [Finset.mem_erase, Finset.mem_inter, mem_outNeighbors]
  by_cases hvb : v = b
  · subst hvb; simp [MixedGraph.toDigraph_adj]
  · by_cases hva : v = a
    · subst hva; simp [MixedGraph.toDigraph_adj]
    · rw [kelmansGraph_toDigraph_adj_bj G hab hva hvb]; tauto

private theorem inNeighbors_kelmansGraph_a [Fintype V] [DecidableEq V] (G : MixedGraph V)
    [DecidableRel G.digon.Adj] [DecidableRel G.arc] {a b : V}
    [DecidableRel (kelmansGraph G a b).digon.Adj] [DecidableRel (kelmansGraph G a b).arc] :
    (inNeighbors (kelmansGraph G a b) a).erase b =
      (inNeighbors G a).erase b ∪ (inNeighbors G b).erase a := by
  ext v; simp only [Finset.mem_erase, Finset.mem_union, mem_inNeighbors]
  by_cases hvb : v = b
  · subst hvb; simp [MixedGraph.toDigraph_adj]
  · by_cases hva : v = a
    · subst hva; simp [MixedGraph.toDigraph_adj]
    · rw [kelmansGraph_toDigraph_adj_ia G a b hva hvb]; tauto

private theorem inNeighbors_kelmansGraph_b [Fintype V] [DecidableEq V] (G : MixedGraph V)
    [DecidableRel G.digon.Adj] [DecidableRel G.arc] {a b : V} (hab : a ≠ b)
    [DecidableRel (kelmansGraph G a b).digon.Adj] [DecidableRel (kelmansGraph G a b).arc] :
    (inNeighbors (kelmansGraph G a b) b).erase a =
      (inNeighbors G a).erase b ∩ (inNeighbors G b).erase a := by
  ext v; simp only [Finset.mem_erase, Finset.mem_inter, mem_inNeighbors]
  by_cases hvb : v = b
  · subst hvb; simp [MixedGraph.toDigraph_adj]
  · by_cases hva : v = a
    · subst hva; simp [MixedGraph.toDigraph_adj]
    · rw [kelmansGraph_toDigraph_adj_ib G hab hva hvb]; tauto

private theorem card_eq_card_erase_add [DecidableEq V] (s : Finset V) (x : V) :
    s.card = (s.erase x).card + if x ∈ s then 1 else 0 := by
  split_ifs with hx
  · exact (Finset.card_erase_add_one hx).symm
  · rw [Finset.erase_eq_of_notMem hx, add_zero]

private theorem totalDeg_kelmansGraph_other [Fintype V] [DecidableEq V] (G : MixedGraph V)
    [DecidableRel G.digon.Adj] [DecidableRel G.arc] {a b : V} (hab : a ≠ b)
    [DecidableRel (kelmansGraph G a b).digon.Adj] [DecidableRel (kelmansGraph G a b).arc]
    {u : V} (hua : u ≠ a) (hub : u ≠ b) :
    totalDeg (kelmansGraph G a b) u = totalDeg G u := by
  have hout : outDeg (kelmansGraph G a b) u = outDeg G u := by
    rw [outDeg_def, outDeg_def, outNeighbors_def, outNeighbors_def]
    simp_rw [Finset.card_filter]
    rw [sum_split_two hab, sum_split_two hab]
    have hrest :
        ∑ v ∈ (Finset.univ.erase a).erase b,
            (if (kelmansGraph G a b).toDigraph.Adj u v then 1 else 0) =
          ∑ v ∈ (Finset.univ.erase a).erase b, (if G.toDigraph.Adj u v then 1 else 0) :=
      Finset.sum_congr rfl fun v hv ↦ by
        simp only [kelmansGraph_toDigraph_adj_other G a b hua hub
          (Finset.mem_erase.mp (Finset.mem_erase.mp hv).2).1 (Finset.mem_erase.mp hv).1]
    rw [hrest]
    simp only [kelmansGraph_toDigraph_adj_ia G a b hua hub,
      kelmansGraph_toDigraph_adj_ib G hab hua hub]
    by_cases h1 : G.toDigraph.Adj u a <;> by_cases h2 : G.toDigraph.Adj u b <;>
      simp only [MixedGraph.toDigraph_adj] at h1 h2 <;> simp [h1, h2]
  have hin : inDeg (kelmansGraph G a b) u = inDeg G u := by
    rw [inDeg_def, inDeg_def, inNeighbors_def, inNeighbors_def]
    simp_rw [Finset.card_filter]
    rw [sum_split_two hab, sum_split_two hab]
    have hrest :
        ∑ v ∈ (Finset.univ.erase a).erase b,
            (if (kelmansGraph G a b).toDigraph.Adj v u then 1 else 0) =
          ∑ v ∈ (Finset.univ.erase a).erase b, (if G.toDigraph.Adj v u then 1 else 0) :=
      Finset.sum_congr rfl fun v hv ↦ by
        simp only [kelmansGraph_toDigraph_adj_other G a b
          (Finset.mem_erase.mp (Finset.mem_erase.mp hv).2).1 (Finset.mem_erase.mp hv).1 hua hub]
    rw [hrest]
    simp only [kelmansGraph_toDigraph_adj_aj G a b hua hub,
      kelmansGraph_toDigraph_adj_bj G hab hua hub]
    by_cases h1 : G.toDigraph.Adj a u <;> by_cases h2 : G.toDigraph.Adj b u <;>
      simp only [MixedGraph.toDigraph_adj] at h1 h2 <;> simp [h1, h2]
  rw [totalDeg_def, totalDeg_def, hout, hin]

private theorem kelmansGraph_deg_relations [Fintype V] [DecidableEq V] (G : MixedGraph V)
    [DecidableRel G.digon.Adj] [DecidableRel G.arc] {a b : V} (hno : NoArcBetween G a b)
    [DecidableRel (kelmansGraph G a b).digon.Adj] [DecidableRel (kelmansGraph G a b).arc] :
    totalDeg (kelmansGraph G a b) a + totalDeg (kelmansGraph G a b) b =
      totalDeg G a + totalDeg G b ∧
    totalDeg G a ≤ totalDeg (kelmansGraph G a b) a ∧
    totalDeg G b ≤ totalDeg (kelmansGraph G a b) a ∧
    (totalDeg (kelmansGraph G a b) a = totalDeg G a ↔
      (outNeighbors G b).erase a ⊆ (outNeighbors G a).erase b ∧
      (inNeighbors G b).erase a ⊆ (inNeighbors G a).erase b) ∧
    (totalDeg (kelmansGraph G a b) a = totalDeg G b ↔
      (outNeighbors G a).erase b ⊆ (outNeighbors G b).erase a ∧
      (inNeighbors G a).erase b ⊆ (inNeighbors G b).erase a) := by
  have hab : a ≠ b := noArcBetween_ne hno
  set Oa := (outNeighbors G a).erase b
  set Ob := (outNeighbors G b).erase a
  set Ia := (inNeighbors G a).erase b
  set Ib := (inNeighbors G b).erase a
  set c : ℕ := if G.toDigraph.Adj a b then 1 else 0
  have hsym : G.toDigraph.Adj a b ↔ G.toDigraph.Adj b a := toDigraph_adj_symm_of_noArcBetween hno
  have htot : ∀ (M : MixedGraph V) [DecidableRel M.digon.Adj] [DecidableRel M.arc] (x y : V),
      (if M.toDigraph.Adj x y then 1 else 0) = c → (if M.toDigraph.Adj y x then 1 else 0) = c →
      totalDeg M x = ((outNeighbors M x).erase y).card + ((inNeighbors M x).erase y).card + 2 * c :=
    fun M _ _ x y h1 h2 ↦ by
      rw [totalDeg_def, outDeg_def, inDeg_def, card_eq_card_erase_add (outNeighbors M x) y,
        card_eq_card_erase_add (inNeighbors M x) y]
      simp only [mem_outNeighbors, mem_inNeighbors, h1, h2]
      omega
  have hc_ba : (if G.toDigraph.Adj b a then 1 else 0) = c := by simp only [c, hsym]
  have hc_ab' : (if (kelmansGraph G a b).toDigraph.Adj a b then 1 else 0) = c := by
    simp only [c, kelmansGraph_toDigraph_adj_ab G hab]
  have hc_ba' : (if (kelmansGraph G a b).toDigraph.Adj b a then 1 else 0) = c := by
    simp only [c, kelmansGraph_toDigraph_adj_ba G hab, hsym]
  have hda : totalDeg G a = Oa.card + Ia.card + 2 * c := htot G a b rfl hc_ba
  have hdb : totalDeg G b = Ob.card + Ib.card + 2 * c := htot G b a hc_ba rfl
  have hda' : totalDeg (kelmansGraph G a b) a = (Oa ∪ Ob).card + (Ia ∪ Ib).card + 2 * c := by
    rw [htot (kelmansGraph G a b) a b hc_ab' hc_ba', outNeighbors_kelmansGraph_a,
      inNeighbors_kelmansGraph_a]
  have hdb' : totalDeg (kelmansGraph G a b) b = (Oa ∩ Ob).card + (Ia ∩ Ib).card + 2 * c := by
    rw [htot (kelmansGraph G a b) b a hc_ba' hc_ab', outNeighbors_kelmansGraph_b G hab,
      inNeighbors_kelmansGraph_b G hab]
  have huO := Finset.card_union_add_card_inter Oa Ob
  have huI := Finset.card_union_add_card_inter Ia Ib
  have hOa_le : Oa.card ≤ (Oa ∪ Ob).card := Finset.card_le_card Finset.subset_union_left
  have hIa_le : Ia.card ≤ (Ia ∪ Ib).card := Finset.card_le_card Finset.subset_union_left
  have hOb_le : Ob.card ≤ (Oa ∪ Ob).card := Finset.card_le_card Finset.subset_union_right
  have hIb_le : Ib.card ≤ (Ia ∪ Ib).card := Finset.card_le_card Finset.subset_union_right
  refine ⟨by omega, by omega, by omega, ?_, ?_⟩
  · refine ⟨fun heq ↦ ⟨Finset.union_eq_left.mp
      (Finset.eq_of_subset_of_card_le Finset.subset_union_left (by omega)).symm,
      Finset.union_eq_left.mp
        (Finset.eq_of_subset_of_card_le Finset.subset_union_left (by omega)).symm⟩,
      fun ⟨hO, hI⟩ ↦ by rw [hda', hda, Finset.union_eq_left.mpr hO, Finset.union_eq_left.mpr hI]⟩
  · refine ⟨fun heq ↦ ⟨Finset.union_eq_right.mp
      (Finset.eq_of_subset_of_card_le Finset.subset_union_right (by omega)).symm,
      Finset.union_eq_right.mp
        (Finset.eq_of_subset_of_card_le Finset.subset_union_right (by omega)).symm⟩,
      fun ⟨hO, hI⟩ ↦ by rw [hda', hdb, Finset.union_eq_right.mpr hO, Finset.union_eq_right.mpr hI]⟩

private theorem kelmansGraph_eq_self_of_subset [Fintype V] [DecidableEq V] (G : MixedGraph V)
    [DecidableRel G.digon.Adj] [DecidableRel G.arc] {a b : V}
    (hO : (outNeighbors G b).erase a ⊆ (outNeighbors G a).erase b)
    (hI : (inNeighbors G b).erase a ⊆ (inNeighbors G a).erase b) :
    kelmansGraph G a b = G := by
  apply MixedGraph.toDigraph_injective
  ext i j
  rw [kelmansGraph_toDigraph_adj, kelmansDirRel_def]
  split_ifs with h1 h2 h3 h4 h5 h6
  · subst h1; simp [MixedGraph.toDigraph_adj]
  · rfl
  · subst h3
    refine ⟨fun h ↦ h.elim id fun hbi ↦ (mem_inNeighbors G j i).mp
      (Finset.mem_erase.mp (hI (Finset.mem_erase.mpr ⟨h1, (mem_inNeighbors G b i).mpr hbi⟩))).2,
      Or.inl⟩
  · subst h4
    have hia : i ≠ a := fun h ↦ h2 (Or.inl ⟨h, rfl⟩)
    refine ⟨And.right, fun hbi ↦ ⟨(mem_inNeighbors G a i).mp
      (Finset.mem_erase.mp (hI (Finset.mem_erase.mpr ⟨hia, (mem_inNeighbors G j i).mpr hbi⟩))).2,
      hbi⟩⟩
  · subst h5
    refine ⟨fun h ↦ h.elim id fun hbj ↦ (mem_outNeighbors G i j).mp
      (Finset.mem_erase.mp (hO (Finset.mem_erase.mpr ⟨h3, (mem_outNeighbors G b j).mpr hbj⟩))).2,
      Or.inl⟩
  · subst h6
    refine ⟨And.right, fun hbj ↦ ⟨(mem_outNeighbors G a j).mp
      (Finset.mem_erase.mp (hO (Finset.mem_erase.mpr ⟨h3, (mem_outNeighbors G i j).mpr hbj⟩))).2,
      hbj⟩⟩
  · rfl

private def kelmansGraph_swap_iso_of_subset [Fintype V] [DecidableEq V] (G : MixedGraph V)
    [DecidableRel G.digon.Adj] [DecidableRel G.arc] {a b : V} (hno : NoArcBetween G a b)
    (hO : (outNeighbors G a).erase b ⊆ (outNeighbors G b).erase a)
    (hI : (inNeighbors G a).erase b ⊆ (inNeighbors G b).erase a) :
    G.Iso (kelmansGraph G a b) := by
  have hab : a ≠ b := noArcBetween_ne hno
  refine mixedGraphIsoOfDigraphEquiv (Equiv.swap a b) fun u v ↦ ?_
  by_cases huv : u = v
  · subst huv; simp [MixedGraph.toDigraph_adj]
  · by_cases hua : u = a
    · subst hua
      by_cases hvb : v = b
      · subst hvb
        simp only [Equiv.swap_apply_left, Equiv.swap_apply_right,
          kelmansGraph_toDigraph_adj_ba G hab]
        exact (toDigraph_adj_symm_of_noArcBetween hno).symm
      · simp only [Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne (Ne.symm huv) hvb,
          kelmansGraph_toDigraph_adj_bj G hab (Ne.symm huv) hvb]
        exact ⟨And.left, fun h ↦ ⟨h, (mem_outNeighbors G b v).mp (Finset.mem_erase.mp
          (hO (Finset.mem_erase.mpr ⟨hvb, (mem_outNeighbors G u v).mpr h⟩))).2⟩⟩
    · by_cases hub : u = b
      · subst hub
        by_cases hva : v = a
        · subst hva
          simp only [Equiv.swap_apply_right, Equiv.swap_apply_left,
            kelmansGraph_toDigraph_adj_ab G hab]
          exact toDigraph_adj_symm_of_noArcBetween hno
        · simp only [Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne hva (Ne.symm huv),
            kelmansGraph_toDigraph_adj_aj G a u hva (Ne.symm huv)]
          exact ⟨fun h ↦ h.elim (fun hav ↦ (mem_outNeighbors G u v).mp (Finset.mem_erase.mp
            (hO (Finset.mem_erase.mpr ⟨Ne.symm huv, (mem_outNeighbors G a v).mpr hav⟩))).2) id,
            Or.inr⟩
      · by_cases hva : v = a
        · subst hva
          simp only [Equiv.swap_apply_of_ne_of_ne hua hub, Equiv.swap_apply_left,
            kelmansGraph_toDigraph_adj_ib G hab hua hub]
          exact ⟨And.left, fun h ↦ ⟨h, (mem_inNeighbors G b u).mp (Finset.mem_erase.mp
            (hI (Finset.mem_erase.mpr ⟨hub, (mem_inNeighbors G v u).mpr h⟩))).2⟩⟩
        · by_cases hvb : v = b
          · subst hvb
            simp only [Equiv.swap_apply_of_ne_of_ne hua hub, Equiv.swap_apply_right,
              kelmansGraph_toDigraph_adj_ia G a v hua hub]
            exact ⟨fun h ↦ h.elim (fun hau ↦ (mem_inNeighbors G v u).mp (Finset.mem_erase.mp
              (hI (Finset.mem_erase.mpr ⟨hub, (mem_inNeighbors G a u).mpr hau⟩))).2) id, Or.inr⟩
          · simp only [Equiv.swap_apply_of_ne_of_ne hua hub, Equiv.swap_apply_of_ne_of_ne hva hvb]
            exact kelmansGraph_toDigraph_adj_other G a b hua hub hva hvb

private theorem sum_totalDeg_sq_kelmansGraph [Fintype V] [DecidableEq V] (G : MixedGraph V)
    [DecidableRel G.digon.Adj] [DecidableRel G.arc] {a b : V} (hno : NoArcBetween G a b)
    [DecidableRel (kelmansGraph G a b).digon.Adj] [DecidableRel (kelmansGraph G a b).arc] :
    ∑ u : V, (totalDeg (kelmansGraph G a b) u) ^ 2 =
      (∑ u : V, (totalDeg G u) ^ 2) +
        2 * (totalDeg (kelmansGraph G a b) a - totalDeg G a) *
          (totalDeg (kelmansGraph G a b) a - totalDeg G b) := by
  have hab : a ≠ b := noArcBetween_ne hno
  rw [sum_split_two hab (fun u ↦ (totalDeg (kelmansGraph G a b) u) ^ 2),
    sum_split_two hab (fun u ↦ (totalDeg G u) ^ 2)]
  have hother :
      ∑ u ∈ (Finset.univ.erase a).erase b, (totalDeg (kelmansGraph G a b) u) ^ 2 =
        ∑ u ∈ (Finset.univ.erase a).erase b, (totalDeg G u) ^ 2 :=
    Finset.sum_congr rfl fun u hu ↦ by
      rw [totalDeg_kelmansGraph_other G hab
        (Finset.mem_erase.mp (Finset.mem_erase.mp hu).2).1 (Finset.mem_erase.mp hu).1]
  rw [hother]
  obtain ⟨hsum, hle_a, hle_b, _, _⟩ := kelmansGraph_deg_relations G hno
  set p := totalDeg G a
  set q := totalDeg G b
  set p' := totalDeg (kelmansGraph G a b) a
  set q' := totalDeg (kelmansGraph G a b) b
  have hsq : p' ^ 2 + q' ^ 2 = p ^ 2 + q ^ 2 + 2 * (p' - p) * (p' - q) := by
    zify [hle_a, hle_b]
    have hq' : (q' : ℤ) = (p : ℤ) + (q : ℤ) - (p' : ℤ) := by omega
    rw [hq']; ring
  omega

private theorem sum_totalDeg_sq_eq_of_iso {W : Type*} [Fintype V] [Fintype W]
    {G : MixedGraph V} {H : MixedGraph W}
    [DecidableRel G.digon.Adj] [DecidableRel G.arc]
    [DecidableRel H.digon.Adj] [DecidableRel H.arc] (φ : G.Iso H) :
    ∑ u : W, (totalDeg H u) ^ 2 = ∑ u : V, (totalDeg G u) ^ 2 :=
  (Fintype.sum_equiv φ.toEquiv (fun u ↦ (totalDeg G u) ^ 2)
    (fun w ↦ (totalDeg H w) ^ 2) fun u ↦ by
      rw [MixedGraph.Iso.coe_toEquiv, totalDeg_eq_of_iso φ u]).symm

private theorem kelmansGraph_iso_iff_neighbors [Fintype V] [DecidableEq V] (G : MixedGraph V)
    [DecidableRel G.digon.Adj] [DecidableRel G.arc] {a b : V} (hno : NoArcBetween G a b) :
    Nonempty (G.Iso (kelmansGraph G a b)) ↔
      ((outNeighbors G a).erase b ⊆ (outNeighbors G b).erase a ∧
        (inNeighbors G a).erase b ⊆ (inNeighbors G b).erase a) ∨
      ((outNeighbors G b).erase a ⊆ (outNeighbors G a).erase b ∧
        (inNeighbors G b).erase a ⊆ (inNeighbors G a).erase b) := by
  classical
  obtain ⟨_, hle_a, hle_b, heq_a, heq_b⟩ := kelmansGraph_deg_relations G hno
  constructor
  · rintro ⟨φ⟩
    have hsum_eq := sum_totalDeg_sq_eq_of_iso φ
    have hdiff := sum_totalDeg_sq_kelmansGraph G hno
    have hprod :
        2 * (totalDeg (kelmansGraph G a b) a - totalDeg G a) *
          (totalDeg (kelmansGraph G a b) a - totalDeg G b) = 0 := by omega
    rcases mul_eq_zero.mp hprod with h1 | h2
    · rcases mul_eq_zero.mp h1 with h0 | ha0
      · omega
      · exact Or.inr (heq_a.mp (by omega))
    · exact Or.inl (heq_b.mp (by omega))
  · rintro (⟨hO, hI⟩ | ⟨hO, hI⟩)
    · exact ⟨kelmansGraph_swap_iso_of_subset G hno hO hI⟩
    · rw [kelmansGraph_eq_self_of_subset G hO hI]
      exact ⟨MixedGraph.Iso.refl G⟩

private noncomputable def degSqSum [Fintype V] (G : MixedGraph V) : ℕ :=
  let _ := Classical.decRel G.digon.Adj
  let _ := Classical.decRel G.arc
  ∑ u : V, (totalDeg G u) ^ 2

private theorem degSqSum_eq_of_iso [Fintype V] {G H : MixedGraph V} (φ : G.Iso H) :
    degSqSum H = degSqSum G := by
  dsimp only [degSqSum]
  exact @sum_totalDeg_sq_eq_of_iso V V _ _ G H
    (Classical.decRel _) (Classical.decRel _) (Classical.decRel _) (Classical.decRel _) φ

private theorem degSqSum_kelmansGraph_le [Fintype V] [DecidableEq V] (G : MixedGraph V)
    {a b : V} (hno : NoArcBetween G a b) :
    degSqSum G ≤ degSqSum (kelmansGraph G a b) := by
  dsimp only [degSqSum]
  have hdiff := @sum_totalDeg_sq_kelmansGraph V _ _ G
    (Classical.decRel _) (Classical.decRel _) a b hno
    (Classical.decRel _) (Classical.decRel _)
  omega

private theorem degSqSum_kelmansGraph_lt_of_not_iso [Fintype V] [DecidableEq V] (G : MixedGraph V)
    {a b : V} (hno : NoArcBetween G a b) (hnot : ¬ Nonempty (G.Iso (kelmansGraph G a b))) :
    degSqSum G < degSqSum (kelmansGraph G a b) := by
  have hle := degSqSum_kelmansGraph_le G hno
  refine lt_of_le_of_ne hle fun heq ↦ hnot ?_
  dsimp only [degSqSum] at heq
  obtain ⟨_, hle_a, hle_b, heq_a, heq_b⟩ := @kelmansGraph_deg_relations V _ _ G
    (Classical.decRel _) (Classical.decRel _) a b hno (Classical.decRel _) (Classical.decRel _)
  have hdiff := @sum_totalDeg_sq_kelmansGraph V _ _ G
    (Classical.decRel _) (Classical.decRel _) a b hno (Classical.decRel _) (Classical.decRel _)
  have hprod :
      2 * (@totalDeg V _ (kelmansGraph G a b) (Classical.decRel _) (Classical.decRel _) a -
            @totalDeg V _ G (Classical.decRel _) (Classical.decRel _) a) *
          (@totalDeg V _ (kelmansGraph G a b) (Classical.decRel _) (Classical.decRel _) a -
            @totalDeg V _ G (Classical.decRel _) (Classical.decRel _) b) = 0 := by omega
  rw [@kelmansGraph_iso_iff_neighbors V _ _ G (Classical.decRel _) (Classical.decRel _) a b hno]
  rcases mul_eq_zero.mp hprod with h1 | h2
  · rcases mul_eq_zero.mp h1 with h0 | ha0
    · omega
    · exact Or.inr (heq_a.mp (by omega))
  · exact Or.inl (heq_b.mp (by omega))

end KelmansIsoPotential

/-! ### 4. The mixed-tree Kelmans poset and maximality -/

section TreeOrder

variable {V : Type*}

/-- One admissible Kelmans transformation step on mixed trees (up to isomorphism). -/
def TreeKelmansStep [DecidableEq V] (T₁ T₂ : MixedGraph V) : Prop :=
  IsMixedTree T₁ ∧
    ∃ a b : V, TreeKelmansAdmissible T₁ a b ∧ Nonempty ((kelmansGraph T₁ a b).Iso T₂)

/-- Definitional expansion of `TreeKelmansStep`. -/
theorem treeKelmansStep_def [DecidableEq V] (T₁ T₂ : MixedGraph V) :
    TreeKelmansStep T₁ T₂ ↔
      IsMixedTree T₁ ∧
        ∃ a b : V, TreeKelmansAdmissible T₁ a b ∧ Nonempty ((kelmansGraph T₁ a b).Iso T₂) := by
  rfl

/-- The tree-poset order $T_1 \le T_2$ generated by admissible Kelmans transformations on mixed
trees (up to isomorphism). -/
def TreeKelmansLe [DecidableEq V] (T₁ T₂ : MixedGraph V) : Prop :=
  IsMixedTree T₁ ∧ (Nonempty (T₁.Iso T₂) ∨ Relation.TransGen TreeKelmansStep T₁ T₂)

/-- Definitional expansion of `TreeKelmansLe`. -/
theorem treeKelmansLe_def [DecidableEq V] (T₁ T₂ : MixedGraph V) :
    TreeKelmansLe T₁ T₂ ↔
      IsMixedTree T₁ ∧ (Nonempty (T₁.Iso T₂) ∨ Relation.TransGen TreeKelmansStep T₁ T₂) := by
  rfl

/-- A mixed tree `T` is maximal in the tree Kelmans poset when every admissible Kelmans
transformation produces an isomorphic mixed tree. -/
def IsMaximalMixedTree [DecidableEq V] (T : MixedGraph V) : Prop :=
  IsMixedTree T ∧ ∀ a b : V, TreeKelmansAdmissible T a b → Nonempty (T.Iso (kelmansGraph T a b))

/-- Definitional expansion of `IsMaximalMixedTree`. -/
theorem isMaximalMixedTree_def [DecidableEq V] (T : MixedGraph V) :
    IsMaximalMixedTree T ↔
      IsMixedTree T ∧
        ∀ a b : V, TreeKelmansAdmissible T a b → Nonempty (T.Iso (kelmansGraph T a b)) := by
  rfl

private theorem treeKelmansStep_iso_left [DecidableEq V] {T₁ T₂ T₃ : MixedGraph V}
    (φ : T₁.Iso T₂) (hstep : TreeKelmansStep T₂ T₃) : TreeKelmansStep T₁ T₃ := by
  rcases hstep with ⟨hT₂, a, b, hadm, ⟨ψ⟩⟩
  refine ⟨(isMixedTree_iso_iff φ).mpr hT₂, φ.symm a, φ.symm b, ?_, ?_⟩
  · have h := (treeKelmansAdmissible_iso_iff φ (φ.symm a) (φ.symm b)).mp
    simp only [MixedGraph.Iso.apply_symm_apply] at h
    exact h hadm
  · have hkel : (kelmansGraph T₁ (φ.symm a) (φ.symm b)).Iso (kelmansGraph T₂ a b) := by
      simpa using iso_kelmansGraph_of_iso φ (φ.symm a) (φ.symm b)
    exact ⟨hkel.trans ψ⟩

private theorem treeKelmansStep_iso_right [DecidableEq V] {T₁ T₂ T₃ : MixedGraph V}
    (hstep : TreeKelmansStep T₁ T₂) (φ : T₂.Iso T₃) : TreeKelmansStep T₁ T₃ := by
  rcases hstep with ⟨hT₁, a, b, hadm, ⟨ψ⟩⟩
  exact ⟨hT₁, a, b, hadm, ⟨ψ.trans φ⟩⟩

private theorem transGen_treeKelmansStep_iso_left [DecidableEq V] {T₁ T₂ T₃ : MixedGraph V}
    (φ : T₁.Iso T₂) (htr : Relation.TransGen TreeKelmansStep T₂ T₃) :
    Relation.TransGen TreeKelmansStep T₁ T₃ := by
  induction htr with
  | single h => exact Relation.TransGen.single (treeKelmansStep_iso_left φ h)
  | tail _ hstep ih => exact Relation.TransGen.tail ih hstep

private theorem transGen_treeKelmansStep_iso_right [DecidableEq V] {T₁ T₂ T₃ : MixedGraph V}
    (htr : Relation.TransGen TreeKelmansStep T₁ T₂) (φ : T₂.Iso T₃) :
    Relation.TransGen TreeKelmansStep T₁ T₃ := by
  cases htr with
  | single h => exact Relation.TransGen.single (treeKelmansStep_iso_right h φ)
  | tail hprev hstep => exact Relation.TransGen.tail hprev (treeKelmansStep_iso_right hstep φ)

/-- Reflexivity of `TreeKelmansLe` on mixed trees. -/
theorem treeKelmansLe_refl [DecidableEq V] {T : MixedGraph V} (hT : IsMixedTree T) :
    TreeKelmansLe T T :=
  ⟨hT, Or.inl ⟨MixedGraph.Iso.refl T⟩⟩

/-- Every single `TreeKelmansStep` gives a `TreeKelmansLe` relation. -/
theorem treeKelmansLe_of_step [DecidableEq V] {T₁ T₂ : MixedGraph V}
    (hstep : TreeKelmansStep T₁ T₂) : TreeKelmansLe T₁ T₂ :=
  ⟨hstep.1, Or.inr (Relation.TransGen.single hstep)⟩

/-- Transitivity of `TreeKelmansLe`. -/
theorem treeKelmansLe_trans [DecidableEq V] {T₁ T₂ T₃ : MixedGraph V}
    (h12 : TreeKelmansLe T₁ T₂) (h23 : TreeKelmansLe T₂ T₃) : TreeKelmansLe T₁ T₃ := by
  rcases h12 with ⟨hT₁, hφ | htr12⟩
  · obtain ⟨φ⟩ := hφ
    rcases h23 with ⟨_, hψ | htr23⟩
    · obtain ⟨ψ⟩ := hψ
      exact ⟨hT₁, Or.inl ⟨φ.trans ψ⟩⟩
    · exact ⟨hT₁, Or.inr (transGen_treeKelmansStep_iso_left φ htr23)⟩
  · rcases h23 with ⟨_, hψ | htr23⟩
    · obtain ⟨ψ⟩ := hψ
      exact ⟨hT₁, Or.inr (transGen_treeKelmansStep_iso_right htr12 ψ)⟩
    · exact ⟨hT₁, Or.inr (htr12.trans htr23)⟩

/-- The left graph of a `TreeKelmansLe` relation is a mixed tree. -/
theorem TreeKelmansLe.isMixedTree_left [DecidableEq V] {T₁ T₂ : MixedGraph V}
    (h : TreeKelmansLe T₁ T₂) : IsMixedTree T₁ :=
  h.1

/-- The right graph of a `TreeKelmansLe` relation on a finite vertex set is a mixed tree. -/
theorem TreeKelmansLe.isMixedTree_right [Finite V] [DecidableEq V] {T₁ T₂ : MixedGraph V}
    (h : TreeKelmansLe T₁ T₂) : IsMixedTree T₂ := by
  rcases h with ⟨hT₁, hφ | htr⟩
  · obtain ⟨φ⟩ := hφ
    exact (isMixedTree_iso_iff φ).mp hT₁
  · induction htr with
    | single hstep =>
      rcases hstep with ⟨hT, _, _, hadm, ⟨φ⟩⟩
      exact (isMixedTree_iso_iff φ).mp ((isMixedTree_kelmansGraph_iff hT hadm.1).mpr hadm)
    | tail _ hstep _ =>
      rcases hstep with ⟨hT, _, _, hadm, ⟨φ⟩⟩
      exact (isMixedTree_iso_iff φ).mp ((isMixedTree_kelmansGraph_iff hT hadm.1).mpr hadm)

/-- `TreeKelmansLe` preserves `mixedSize`. -/
theorem TreeKelmansLe.mixedSize_eq [Fintype V] [DecidableEq V] {T₁ T₂ : MixedGraph V}
    [DecidableRel T₁.digon.Adj] [DecidableRel T₁.arc]
    [DecidableRel T₂.digon.Adj] [DecidableRel T₂.arc]
    (h : TreeKelmansLe T₁ T₂) : mixedSize T₂ = mixedSize T₁ := by
  have hdec : ∀ (G : MixedGraph V) (d₁ d₂ : DecidableRel G.digon.Adj) (a₁ a₂ : DecidableRel G.arc),
      @mixedSize V _ G d₁ a₁ = @mixedSize V _ G d₂ a₂ := fun G d₁ d₂ a₁ a₂ ↦ by
    rw [← @sum_outDeg_eq_mixedSize V _ G d₁ a₁, ← @sum_outDeg_eq_mixedSize V _ G d₂ a₂]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    simp only [outDeg_def, outNeighbors_def]
    congr 1; ext v; simp
  have hstep_size : ∀ {A B : MixedGraph V}, TreeKelmansStep A B →
      @mixedSize V _ B (Classical.decRel _) (Classical.decRel _) =
        @mixedSize V _ A (Classical.decRel _) (Classical.decRel _) := fun {A B} hs ↦ by
    rcases hs with ⟨_, a, b, hadm, ⟨φ⟩⟩
    let _ := Classical.decRel A.digon.Adj
    let _ := Classical.decRel A.arc
    have h1 := @mixedSize_eq_of_iso V _ V _ (kelmansGraph A a b) B
      (Classical.decRel _) (Classical.decRel _) (Classical.decRel _) (Classical.decRel _) φ
    have h2 : mixedSize (kelmansGraph A a b) = mixedSize A :=
      kelmansGraph_mixedSize A (noArcBetween_ne hadm.1)
    have h3 := hdec (kelmansGraph A a b) (Classical.decRel _)
      (instDecidableRelKelmansGraphDigonAdj A a b) (Classical.decRel _)
      (instDecidableRelKelmansGraphArc A a b)
    omega
  rw [hdec T₂ _ (Classical.decRel _) _ (Classical.decRel _),
    hdec T₁ _ (Classical.decRel _) _ (Classical.decRel _)]
  rcases h with ⟨_, hφ | htr⟩
  · obtain ⟨φ⟩ := hφ
    exact @mixedSize_eq_of_iso V _ V _ T₁ T₂
      (Classical.decRel _) (Classical.decRel _) (Classical.decRel _) (Classical.decRel _) φ
  · induction htr with
    | single hs => exact hstep_size hs
    | tail _ hs ih => exact (hstep_size hs).trans ih

private theorem degSqSum_step [Fintype V] [DecidableEq V] {T₁ T₂ : MixedGraph V}
    (hstep : TreeKelmansStep T₁ T₂) :
    degSqSum T₁ ≤ degSqSum T₂ ∧ (degSqSum T₁ = degSqSum T₂ → Nonempty (T₁.Iso T₂)) := by
  rcases hstep with ⟨_, a, b, hadm, ⟨φ⟩⟩
  have heq := degSqSum_eq_of_iso φ
  have hle := degSqSum_kelmansGraph_le T₁ hadm.1
  refine ⟨by omega, fun h ↦ ?_⟩
  by_contra hnot
  have hlt := degSqSum_kelmansGraph_lt_of_not_iso T₁ hadm.1 fun ⟨ψ⟩ ↦ hnot ⟨ψ.trans φ⟩
  omega

private theorem degSqSum_le [Fintype V] [DecidableEq V] {T₁ T₂ : MixedGraph V}
    (hle : TreeKelmansLe T₁ T₂) :
    degSqSum T₁ ≤ degSqSum T₂ ∧ (degSqSum T₁ = degSqSum T₂ → Nonempty (T₁.Iso T₂)) := by
  rcases hle with ⟨_, hφ | htr⟩
  · obtain ⟨φ⟩ := hφ
    exact ⟨by rw [degSqSum_eq_of_iso φ], fun _ ↦ ⟨φ⟩⟩
  · induction htr with
    | single hs => exact degSqSum_step hs
    | tail _ hs ih =>
      obtain ⟨hle1, heq1⟩ := ih
      obtain ⟨hle2, heq2⟩ := degSqSum_step hs
      refine ⟨le_trans hle1 hle2, fun heq ↦ ?_⟩
      obtain ⟨φ1⟩ := heq1 (by omega)
      obtain ⟨φ2⟩ := heq2 (by omega)
      exact ⟨φ1.trans φ2⟩

/-- Antisymmetry of `TreeKelmansLe` up to mixed-graph isomorphism on finite vertex sets. -/
theorem treeKelmansLe_antisymm [Finite V] [DecidableEq V] {T₁ T₂ : MixedGraph V}
    (h12 : TreeKelmansLe T₁ T₂) (h21 : TreeKelmansLe T₂ T₁) : Nonempty (T₁.Iso T₂) := by
  have _ : Fintype V := Fintype.ofFinite V
  obtain ⟨hle1, heq1⟩ := degSqSum_le h12
  obtain ⟨hle2, _⟩ := degSqSum_le h21
  exact heq1 (le_antisymm hle1 hle2)

/-- A mixed tree `T` satisfies `IsMaximalMixedTree T` iff every mixed tree `T'` with
`TreeKelmansLe T T'` is isomorphic to `T`. -/
theorem isMaximalMixedTree_iff_forall_treeKelmansLe [DecidableEq V] {T : MixedGraph V}
    (hT : IsMixedTree T) :
    IsMaximalMixedTree T ↔ ∀ T' : MixedGraph V, TreeKelmansLe T T' → Nonempty (T.Iso T') := by
  constructor
  · intro hmax T' hle
    rcases hle with ⟨_, h_iso | htr⟩
    · exact h_iso
    · induction htr with
      | single hstep =>
        rcases hstep with ⟨_, a, b, hadm, ⟨φ⟩⟩
        obtain ⟨ψ⟩ := hmax.2 a b hadm
        exact ⟨ψ.trans φ⟩
      | tail _ hstep ih =>
        obtain ⟨ψ⟩ := ih
        rcases treeKelmansStep_iso_left ψ hstep with ⟨_, a, b, hadm, ⟨φ⟩⟩
        obtain ⟨θ⟩ := hmax.2 a b hadm
        exact ⟨θ.trans φ⟩
  · intro hall
    exact ⟨hT, fun a b hadm ↦ hall (kelmansGraph T a b)
      (treeKelmansLe_of_step ⟨hT, a, b, hadm, ⟨MixedGraph.Iso.refl _⟩⟩)⟩

/-- Every finite mixed tree lies below a maximal mixed tree in `TreeKelmansLe`. -/
theorem exists_treeKelmansLe_maximal [Finite V] [DecidableEq V] {T : MixedGraph V}
    (hT : IsMixedTree T) :
    ∃ T' : MixedGraph V, TreeKelmansLe T T' ∧ IsMaximalMixedTree T' := by
  have _ : Fintype V := Fintype.ofFinite V
  let M : ℕ := Fintype.card V * (2 * Fintype.card V) ^ 2
  have hbound : ∀ G : MixedGraph V, degSqSum G ≤ M := fun G ↦ by
    dsimp only [degSqSum]
    have hterm : ∀ u : V,
        (@totalDeg V _ G (Classical.decRel _) (Classical.decRel _) u) ^ 2 ≤
          (2 * Fintype.card V) ^ 2 := fun u ↦ by
      have h1 : @outDeg V _ G (Classical.decRel _) (Classical.decRel _) u ≤ Fintype.card V := by
        rw [outDeg_def]; exact Finset.card_le_univ _
      have h2 : @inDeg V _ G (Classical.decRel _) (Classical.decRel _) u ≤ Fintype.card V := by
        rw [inDeg_def]; exact Finset.card_le_univ _
      have htot : @totalDeg V _ G (Classical.decRel _) (Classical.decRel _) u ≤
          2 * Fintype.card V := by rw [totalDeg_def]; omega
      exact Nat.pow_le_pow_left htot 2
    exact (Finset.sum_le_sum fun u _ ↦ hterm u).trans (by simp [M])
  suffices h : ∀ k : ℕ, ∀ G : MixedGraph V, IsMixedTree G → M - degSqSum G ≤ k →
      ∃ T' : MixedGraph V, TreeKelmansLe G T' ∧ IsMaximalMixedTree T' from
    h (M - degSqSum T) T hT le_rfl
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro G hG hk
    by_cases hmax : IsMaximalMixedTree G
    · exact ⟨G, treeKelmansLe_refl hG, hmax⟩
    · simp only [isMaximalMixedTree_def, hG, true_and, not_forall] at hmax
      obtain ⟨a, b, hadm, hnot_iso⟩ := hmax
      let G₁ := kelmansGraph G a b
      have hG₁ : IsMixedTree G₁ := (isMixedTree_kelmansGraph_iff hG hadm.1).mpr hadm
      have hlt : degSqSum G < degSqSum G₁ :=
        degSqSum_kelmansGraph_lt_of_not_iso G hadm.1 hnot_iso
      have hbG₁ : degSqSum G₁ ≤ M := hbound G₁
      obtain ⟨T', hle', hmax'⟩ := ih (M - degSqSum G₁) (by omega) G₁ hG₁ le_rfl
      exact ⟨T', treeKelmansLe_trans
        (treeKelmansLe_of_step ⟨hG, a, b, hadm, ⟨MixedGraph.Iso.refl G₁⟩⟩) hle', hmax'⟩

end TreeOrder

/-! ### 5. Characterization of maximal mixed trees -/

section MaximalCharacterization

variable {V : Type*}

/-- A finite mixed tree has no undirected edges (digons) if and only if its mixed size equals
$|V| - 1$. -/
theorem no_digons_iff_mixedSize_eq_pred [Fintype V] {T : MixedGraph V}
    [DecidableRel T.digon.Adj] [DecidableRel T.arc] (hT : IsMixedTree T) :
    (∀ u v : V, ¬ T.digon.Adj u v) ↔ mixedSize T = Fintype.card V - 1 := by
  have hsum := hT.size_identities.2.2.2.1
  constructor
  · intro hnodig
    have hempty : T.digonFinset = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro e he
      refine Sym2.ind (fun u v hmem ↦ ?_) e he
      rw [MixedGraph.mem_digonFinset, SimpleGraph.mem_edgeSet] at hmem
      exact hnodig u v hmem
    have hzero : T.digonCount = 0 := by rw [MixedGraph.digonCount_def, hempty, Finset.card_empty]
    omega
  · intro hsize u v huv
    have hzero : T.digonCount = 0 := by omega
    rw [MixedGraph.digonCount_def, Finset.card_eq_zero] at hzero
    have hmem : s(u, v) ∈ T.digonFinset := by
      rw [MixedGraph.mem_digonFinset, SimpleGraph.mem_edgeSet]; exact huv
    rw [hzero] at hmem
    exact Finset.notMem_empty _ hmem

private theorem only_neighbor_of_degree_one [Fintype V] {T : MixedGraph V}
    [DecidableRel T.digon.Adj] [DecidableRel T.arc] {u x : V}
    (hdeg : T.underlyingGraph.degree u = 1) (hux : T.underlyingGraph.Adj u x) :
    ∀ w : V, T.underlyingGraph.Adj u w → w = x := fun w huw ↦ by
  have hcard : (T.underlyingGraph.neighborFinset u).card = 1 := by
    rw [SimpleGraph.card_neighborFinset_eq_degree]; exact hdeg
  obtain ⟨y, hy⟩ := Finset.card_eq_one.mp hcard
  have hx : x = y := Finset.mem_singleton.mp (hy ▸ (SimpleGraph.mem_neighborFinset _ _ _).mpr hux)
  have hw : w = y := Finset.mem_singleton.mp (hy ▸ (SimpleGraph.mem_neighborFinset _ _ _).mpr huw)
  exact hw.trans hx.symm

private theorem exists_other_neighbor_of_degree_ne_one [Fintype V]
    {T : MixedGraph V} [DecidableRel T.digon.Adj] [DecidableRel T.arc] {u x : V}
    (hux : T.underlyingGraph.Adj u x) (hne : T.underlyingGraph.degree u ≠ 1) :
    ∃ w : V, w ≠ x ∧ T.underlyingGraph.Adj u w := by
  classical
  have hx : x ∈ T.underlyingGraph.neighborFinset u := (SimpleGraph.mem_neighborFinset _ _ _).mpr hux
  have hpos : 1 ≤ T.underlyingGraph.degree u := by
    rw [← SimpleGraph.card_neighborFinset_eq_degree]; exact Finset.one_le_card.mpr ⟨x, hx⟩
  have hcard : 0 < ((T.underlyingGraph.neighborFinset u).erase x).card := by
    rw [Finset.card_erase_of_mem hx, SimpleGraph.card_neighborFinset_eq_degree]; omega
  obtain ⟨w, hw⟩ := Finset.card_pos.mp hcard
  exact ⟨w, (Finset.mem_erase.mp hw).1,
    (SimpleGraph.mem_neighborFinset _ _ _).mp (Finset.mem_erase.mp hw).2⟩

private theorem not_neighbor_subset_of_private_neighbor [Fintype V] [DecidableEq V]
    {T : MixedGraph V} [DecidableRel T.digon.Adj] [DecidableRel T.arc]
    {a b w : V} (haw : T.underlyingGraph.Adj a w) (hwb : w ≠ b)
    (hnbw : ¬ T.underlyingGraph.Adj b w) :
    ¬ ((outNeighbors T a).erase b ⊆ (outNeighbors T b).erase a ∧
        (inNeighbors T a).erase b ⊆ (inNeighbors T b).erase a) := by
  rintro ⟨hO, hI⟩
  rcases (underlyingGraph_adj_iff_toDigraph T a w).mp haw with h1 | h1
  · have hw := hO (Finset.mem_erase.mpr ⟨hwb, (mem_outNeighbors T a w).mpr h1⟩)
    exact hnbw ((underlyingGraph_adj_iff_toDigraph T b w).mpr
      (Or.inl ((mem_outNeighbors T b w).mp (Finset.mem_erase.mp hw).2)))
  · have hw := hI (Finset.mem_erase.mpr ⟨hwb, (mem_inNeighbors T a w).mpr h1⟩)
    exact hnbw ((underlyingGraph_adj_iff_toDigraph T b w).mpr
      (Or.inr ((mem_inNeighbors T b w).mp (Finset.mem_erase.mp hw).2)))

private theorem neighbor_subset_of_singleton_nbr [Fintype V] [DecidableEq V] {T : MixedGraph V}
    [DecidableRel T.digon.Adj] [DecidableRel T.arc] {a b x : V} (hxa : x ≠ a)
    (ha_only : ∀ v : V, T.underlyingGraph.Adj a v → v = x)
    (hout : T.toDigraph.Adj a x → T.toDigraph.Adj b x)
    (hin : T.toDigraph.Adj x a → T.toDigraph.Adj x b) :
    (outNeighbors T a).erase b ⊆ (outNeighbors T b).erase a ∧
      (inNeighbors T a).erase b ⊆ (inNeighbors T b).erase a := by
  refine ⟨fun v hv ↦ ?_, fun v hv ↦ ?_⟩
  · have hdir : T.toDigraph.Adj a v := (mem_outNeighbors T a v).mp (Finset.mem_erase.mp hv).2
    have hvx : v = x := ha_only v ((underlyingGraph_adj_iff_toDigraph T a v).mpr (Or.inl hdir))
    subst hvx
    exact Finset.mem_erase.mpr ⟨hxa, (mem_outNeighbors T b v).mpr (hout hdir)⟩
  · have hdir : T.toDigraph.Adj v a := (mem_inNeighbors T a v).mp (Finset.mem_erase.mp hv).2
    have hvx : v = x := ha_only v ((underlyingGraph_adj_iff_toDigraph T a v).mpr (Or.inr hdir))
    subst hvx
    exact Finset.mem_erase.mpr ⟨hxa, (mem_inNeighbors T b v).mpr (hin hdir)⟩

private theorem neighbor_subset_of_only_adj_other [Fintype V] [DecidableEq V] {T : MixedGraph V}
    [DecidableRel T.digon.Adj] [DecidableRel T.arc] {a b : V}
    (ha_only : ∀ v : V, T.underlyingGraph.Adj a v → v = b) :
    (outNeighbors T a).erase b ⊆ (outNeighbors T b).erase a ∧
      (inNeighbors T a).erase b ⊆ (inNeighbors T b).erase a := by
  refine ⟨fun v hv ↦ ?_, fun v hv ↦ ?_⟩
  · have hvb : v ≠ b := (Finset.mem_erase.mp hv).1
    have hav : T.underlyingGraph.Adj a v := (underlyingGraph_adj_iff_toDigraph T a v).mpr
      (Or.inl ((mem_outNeighbors T a v).mp (Finset.mem_erase.mp hv).2))
    exact (hvb (ha_only v hav)).elim
  · have hvb : v ≠ b := (Finset.mem_erase.mp hv).1
    have hav : T.underlyingGraph.Adj a v := (underlyingGraph_adj_iff_toDigraph T a v).mpr
      (Or.inr ((mem_inNeighbors T a v).mp (Finset.mem_erase.mp hv).2))
    exact (hvb (ha_only v hav)).elim

private theorem dist_eq_two_of_common_neighbor_of_not_adj {T : MixedGraph V}
    {a b x : V} (hab : a ≠ b) (hnab : ¬ T.underlyingGraph.Adj a b)
    (hax : T.underlyingGraph.Adj a x) (hxb : T.underlyingGraph.Adj x b) :
    T.underlyingGraph.dist a b = 2 := by
  have hle : T.underlyingGraph.dist a b ≤ 2 := by
    simpa using SimpleGraph.dist_le (SimpleGraph.Walk.cons hax (SimpleGraph.Walk.cons hxb .nil))
  have hne0 : T.underlyingGraph.dist a b ≠ 0 := fun h0 ↦
    hab ((SimpleGraph.dist_eq_zero_iff_eq_or_not_reachable.mp h0).resolve_right
      (not_not.mpr ((SimpleGraph.Adj.reachable hax).trans (SimpleGraph.Adj.reachable hxb))))
  have hne1 : T.underlyingGraph.dist a b ≠ 1 := fun h1 ↦
    hnab (SimpleGraph.dist_eq_one_iff_adj.mp h1)
  omega

private theorem digon_endpoint_leaf_of_maximal [Fintype V] [DecidableEq V] {T : MixedGraph V}
    [DecidableRel T.digon.Adj] [DecidableRel T.arc]
    (hmax : IsMaximalMixedTree T) {u v : V} (huv : T.digon.Adj u v) :
    T.underlyingGraph.degree u = 1 ∨ T.underlyingGraph.degree v = 1 := by
  have hno : NoArcBetween T u v :=
    (noArcBetween_def T u v).mpr ⟨huv.ne, T.disjoint_digon_arc huv, T.disjoint_digon_arc_symm huv⟩
  have hinc := (kelmansGraph_iso_iff_neighbors T hno).mp (hmax.2 u v ⟨hno, Or.inl huv⟩)
  by_contra hnot
  push Not at hnot
  obtain ⟨w₁, hw₁v, huw₁⟩ := exists_other_neighbor_of_degree_ne_one (Or.inl huv) hnot.1
  obtain ⟨w₂, hw₂u, hvw₂⟩ := exists_other_neighbor_of_degree_ne_one (Or.inl huv.symm) hnot.2
  have hnvw₁ : ¬ T.underlyingGraph.Adj v w₁ := fun h ↦
    no_common_neighbor_of_adj_in_tree hmax.1 (Or.inl huv) huw₁ h.symm
  have hnuw₂ : ¬ T.underlyingGraph.Adj u w₂ := fun h ↦
    no_common_neighbor_of_adj_in_tree hmax.1 (Or.inl huv) h hvw₂.symm
  rcases hinc with h1 | h2
  · exact not_neighbor_subset_of_private_neighbor huw₁ hw₁v hnvw₁ h1
  · exact not_neighbor_subset_of_private_neighbor hvw₂ hw₂u hnuw₂ h2

private theorem not_digon_of_leaf_of_not_star [Fintype V] [DecidableEq V] {T : MixedGraph V}
    [DecidableRel T.digon.Adj] [DecidableRel T.arc]
    (hmax : IsMaximalMixedTree T) (hnotstar : ¬ IsMixedStar T)
    {u v : V} (huv : T.digon.Adj u v) (huleaf : T.underlyingGraph.degree u = 1) : False := by
  have hT : IsMixedTree T := hmax.1
  have hT_tree : T.underlyingGraph.IsTree := (isMixedTree_iff T).mp hT
  have hu_only := only_neighbor_of_degree_one huleaf (Or.inl huv)
  have hex_nonadj : ∃ z₀ : V, z₀ ≠ v ∧ ¬ T.underlyingGraph.Adj v z₀ := by
    by_contra hall
    push Not at hall
    apply hnotstar
    rw [isMixedStar_iff_exists_center]
    refine ⟨hT, v, fun a b ↦ ⟨fun hab ↦ ?_, fun h ↦ ?_⟩⟩
    · by_cases hav : a = v
      · exact Or.inl ⟨hav, fun hbv ↦ hab.ne (hav.trans hbv.symm)⟩
      · by_cases hbv : b = v
        · exact Or.inr ⟨hbv, hav⟩
        · exact (no_common_neighbor_of_adj_in_tree hT (hall a hav) (hall b hbv) hab.symm).elim
    · rcases h with ⟨rfl, hbv⟩ | ⟨rfl, hav⟩
      · exact hall b hbv
      · exact (hall a hav).symm
  obtain ⟨z₀, hz₀v, hnvz₀⟩ := hex_nonadj
  obtain ⟨p, hp_len⟩ := hT_tree.connected.exists_walk_length_eq_dist v z₀
  have hp_path : p.IsPath := SimpleGraph.Walk.isPath_of_length_eq_dist p hp_len
  have hdist_ge : 2 ≤ p.length := by
    have := hT_tree.connected.one_lt_dist_of_ne_of_not_adj hz₀v.symm hnvz₀; omega
  cases p with
  | nil => simp at hdist_ge
  | @cons _ y _ hvy p1 =>
    cases p1 with
    | nil => simp at hdist_ge
    | @cons _ z _ hyz p2 =>
      rw [SimpleGraph.Walk.isPath_def, SimpleGraph.Walk.support_cons, List.nodup_cons] at hp_path
      have hvz : v ≠ z := fun h ↦ by
        apply hp_path.1
        rw [h, SimpleGraph.Walk.support_cons]
        exact List.mem_cons_of_mem _ (SimpleGraph.Walk.start_mem_support p2)
      have hyu : y ≠ u := fun h ↦ hvz (hu_only z (h ▸ hyz)).symm
      have hzu : z ≠ u := fun h ↦ hvy.ne.symm (hu_only y (h ▸ hyz.symm))
      have hnu_y : ¬ T.underlyingGraph.Adj u y := fun h ↦ hvy.ne.symm (hu_only y h)
      have hnu_z : ¬ T.underlyingGraph.Adj u z := fun h ↦ hvz.symm (hu_only z h)
      have hdeg_ge2 : ∀ {w x₁ x₂ : V}, x₁ ≠ x₂ →
          T.underlyingGraph.Adj w x₁ → T.underlyingGraph.Adj w x₂ →
          2 ≤ T.underlyingGraph.degree w := fun {w x₁ x₂} hne h1 h2 ↦ by
        rw [← SimpleGraph.card_neighborFinset_eq_degree]
        have hsub : ({x₁, x₂} : Finset V) ⊆ T.underlyingGraph.neighborFinset w := by
          intro t ht
          simp only [Finset.mem_insert, Finset.mem_singleton] at ht
          rcases ht with rfl | rfl <;> exact (SimpleGraph.mem_neighborFinset _ _ _).mpr ‹_›
        exact (Finset.card_pair hne) ▸ Finset.card_le_card hsub
      have hdeg_v := hdeg_ge2 hyu.symm (Or.inl huv.symm) hvy
      have hdeg_y := hdeg_ge2 hvz hvy.symm hyz
      have hndig_vy : ¬ T.digon.Adj v y := fun hdig ↦ by
        rcases digon_endpoint_leaf_of_maximal hmax hdig with h1 | h2 <;> omega
      have hno_uy : NoArcBetween T u y := (noArcBetween_def T u y).mpr
        ⟨hyu.symm, fun h ↦ hnu_y (Or.inr (Or.inl h)), fun h ↦ hnu_y (Or.inr (Or.inr h))⟩
      have hdist_uy := dist_eq_two_of_common_neighbor_of_not_adj hyu.symm hnu_y (Or.inl huv) hvy
      have hinc := (kelmansGraph_iso_iff_neighbors T hno_uy).mp
        (hmax.2 u y ⟨hno_uy, Or.inr ⟨hdist_uy, v, Or.inl huv, hvy, Or.inl huv⟩⟩)
      rcases hinc with ⟨hO, hI⟩ | h2
      · rcases (MixedGraph.underlyingGraph_adj T v y).mp hvy with hd | hvy_a | hyv_a
        · exact hndig_vy hd
        · have hv_Oy := hO (Finset.mem_erase.mpr ⟨hvy.ne,
            (mem_outNeighbors T u v).mpr ((MixedGraph.toDigraph_adj T u v).mpr (Or.inl huv))⟩)
          rcases (MixedGraph.toDigraph_adj T y v).mp
              ((mem_outNeighbors T y v).mp (Finset.mem_erase.mp hv_Oy).2) with hd | ha
          · exact hndig_vy hd.symm
          · exact T.arc_asymm hvy_a ha
        · have hv_Iy := hI (Finset.mem_erase.mpr ⟨hvy.ne,
            (mem_inNeighbors T u v).mpr ((MixedGraph.toDigraph_adj T v u).mpr (Or.inl huv.symm))⟩)
          rcases (MixedGraph.toDigraph_adj T v y).mp
              ((mem_inNeighbors T y v).mp (Finset.mem_erase.mp hv_Iy).2) with hd | ha
          · exact hndig_vy hd
          · exact T.arc_asymm hyv_a ha
      · exact not_neighbor_subset_of_private_neighbor hyz hzu hnu_z h2

private theorem neighbor_subset_of_arc_pair [Fintype V] [DecidableEq V] {T : MixedGraph V}
    [DecidableRel T.digon.Adj] [DecidableRel T.arc] {a b x : V} (hxa : x ≠ a)
    (ha_only : ∀ v : V, T.underlyingGraph.Adj a v → v = x)
    (harcs : (T.arc a x ∧ T.arc b x) ∨ (T.arc x a ∧ T.arc x b)) :
    (outNeighbors T a).erase b ⊆ (outNeighbors T b).erase a ∧
      (inNeighbors T a).erase b ⊆ (inNeighbors T b).erase a := by
  rcases harcs with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact neighbor_subset_of_singleton_nbr hxa ha_only
      (fun _ ↦ (MixedGraph.toDigraph_adj T b x).mpr (Or.inr h2))
      (fun h ↦ ((MixedGraph.toDigraph_adj T x a).mp h).elim
        (fun d ↦ (T.not_digon_of_arc h1 d.symm).elim) (fun a' ↦ (T.arc_asymm h1 a').elim))
  · exact neighbor_subset_of_singleton_nbr hxa ha_only
      (fun h ↦ ((MixedGraph.toDigraph_adj T a x).mp h).elim
        (fun d ↦ (T.not_digon_of_arc_symm h1 d).elim) (fun a' ↦ (T.arc_asymm h1 a').elim))
      (fun _ ↦ (MixedGraph.toDigraph_adj T x b).mpr (Or.inr h2))

/-- A finite mixed tree $T$ is maximal in the tree Kelmans poset if and only if either $T$ is a
mixed star, or $T$ has no undirected edges and whenever $a \to x \leftarrow b$ or
$a \leftarrow x \to b$ appears in $T$ with $a \ne b$, at least one of $a$ and $b$ is a leaf. -/
theorem isMaximalMixedTree_iff [Fintype V] [DecidableEq V] {T : MixedGraph V}
    [DecidableRel T.digon.Adj] [DecidableRel T.arc] (hT : IsMixedTree T) :
    IsMaximalMixedTree T ↔
      IsMixedStar T ∨
        ((∀ u v : V, ¬ T.digon.Adj u v) ∧
          ∀ a x b : V, a ≠ b →
            ((T.arc a x ∧ T.arc b x) ∨ (T.arc x a ∧ T.arc x b)) →
            T.underlyingGraph.degree a = 1 ∨ T.underlyingGraph.degree b = 1) := by
  constructor
  · intro hmax
    by_cases hstar : IsMixedStar T
    · exact Or.inl hstar
    · refine Or.inr ⟨fun u v huv ↦ ?_, fun a x b hab hcond ↦ ?_⟩
      · rcases digon_endpoint_leaf_of_maximal hmax huv with huleaf | hvleaf
        · exact not_digon_of_leaf_of_not_star hmax hstar huv huleaf
        · exact not_digon_of_leaf_of_not_star hmax hstar huv.symm hvleaf
      · have hax : T.underlyingGraph.Adj a x :=
          hcond.elim (fun h ↦ Or.inr (Or.inl h.1)) (fun h ↦ Or.inr (Or.inr h.1))
        have hxb : T.underlyingGraph.Adj x b :=
          hcond.elim (fun h ↦ Or.inr (Or.inr h.2)) (fun h ↦ Or.inr (Or.inl h.2))
        have hnab : ¬ T.underlyingGraph.Adj a b := fun h ↦
          no_common_neighbor_of_adj_in_tree hT h hax hxb
        have hno : NoArcBetween T a b := (noArcBetween_def T a b).mpr
          ⟨hab, fun h ↦ hnab (Or.inr (Or.inl h)), fun h ↦ hnab (Or.inr (Or.inr h))⟩
        have hdist := dist_eq_two_of_common_neighbor_of_not_adj hab hnab hax hxb
        have hadm : TreeKelmansAdmissible T a b :=
          ⟨hno, Or.inr ⟨hdist, x, hax, hxb,
            hcond.elim (Or.inr ∘ Or.inr ∘ Or.inl) (Or.inr ∘ Or.inr ∘ Or.inr)⟩⟩
        have hinc := (kelmansGraph_iso_iff_neighbors T hno).mp (hmax.2 a b hadm)
        obtain ⟨y, _, hy_uniq⟩ := existsUnique_common_neighbor_of_dist_two hT hdist
        have hxy : x = y := hy_uniq x ⟨hax, hxb⟩
        by_contra hnot
        push Not at hnot
        obtain ⟨w₁, hw₁x, haw₁⟩ := exists_other_neighbor_of_degree_ne_one hax hnot.1
        obtain ⟨w₂, hw₂x, hbw₂⟩ := exists_other_neighbor_of_degree_ne_one hxb.symm hnot.2
        have hw₁b : w₁ ≠ b := fun h ↦ hnab (h ▸ haw₁)
        have hw₂a : w₂ ≠ a := fun h ↦ hnab (h ▸ hbw₂).symm
        have hnbw₁ : ¬ T.underlyingGraph.Adj b w₁ := fun h ↦
          hw₁x ((hy_uniq w₁ ⟨haw₁, h.symm⟩).trans hxy.symm)
        have hnaw₂ : ¬ T.underlyingGraph.Adj a w₂ := fun h ↦
          hw₂x ((hy_uniq w₂ ⟨h, hbw₂.symm⟩).trans hxy.symm)
        rcases hinc with h1 | h2
        · exact not_neighbor_subset_of_private_neighbor haw₁ hw₁b hnbw₁ h1
        · exact not_neighbor_subset_of_private_neighbor hbw₂ hw₂a hnaw₂ h2
  · rintro (hstar | ⟨hnodig, hleaf⟩)
    · refine ⟨hT, fun a b hadm ↦ ?_⟩
      rw [kelmansGraph_iso_iff_neighbors T hadm.1]
      obtain ⟨_, c, hc⟩ := isMixedStar_iff_exists_center.mp hstar
      by_cases hac : a = c
      · subst hac
        exact Or.inr (neighbor_subset_of_only_adj_other fun v hv ↦
          ((hc b v).mp hv).elim (fun h ↦ (noArcBetween_ne hadm.1 h.1.symm).elim) And.left)
      · by_cases hbc : b = c
        · subst hbc
          exact Or.inl (neighbor_subset_of_only_adj_other fun v hv ↦
            ((hc a v).mp hv).elim (fun h ↦ (noArcBetween_ne hadm.1 h.1).elim) And.left)
        · have hnab : ¬ T.underlyingGraph.Adj a b := by rw [hc]; tauto
          rcases hadm.2 with hdig | ⟨_, x, hax, _, hcond⟩
          · exact (hnab (Or.inl hdig)).elim
          · have hxc : x = c := ((hc a x).mp hax).elim (fun h ↦ (hac h.1).elim) And.left
            subst hxc
            have ha_only : ∀ v, T.underlyingGraph.Adj a v → v = x := fun v hv ↦
              ((hc a v).mp hv).elim (fun h ↦ (hac h.1).elim) And.left
            have hb_only : ∀ v, T.underlyingGraph.Adj b v → v = x := fun v hv ↦
              ((hc b v).mp hv).elim (fun h ↦ (hbc h.1).elim) And.left
            rcases hcond with h1 | h2 | h3 | h4
            · exact Or.inr (neighbor_subset_of_singleton_nbr (Ne.symm hbc) hb_only
                (fun _ ↦ (MixedGraph.toDigraph_adj T a x).mpr (Or.inl h1))
                (fun _ ↦ (MixedGraph.toDigraph_adj T x a).mpr (Or.inl h1.symm)))
            · exact Or.inl (neighbor_subset_of_singleton_nbr (Ne.symm hac) ha_only
                (fun _ ↦ (MixedGraph.toDigraph_adj T b x).mpr (Or.inl h2.symm))
                (fun _ ↦ (MixedGraph.toDigraph_adj T x b).mpr (Or.inl h2)))
            · exact Or.inl (neighbor_subset_of_arc_pair (Ne.symm hac) ha_only (Or.inl h3))
            · exact Or.inl (neighbor_subset_of_arc_pair (Ne.symm hac) ha_only (Or.inr h4))
    · refine ⟨hT, fun a b hadm ↦ ?_⟩
      rw [kelmansGraph_iso_iff_neighbors T hadm.1]
      rcases hadm.2 with hdig | ⟨_, x, hax, hxb, hcond⟩
      · exact (hnodig a b hdig).elim
      · have harcs : (T.arc a x ∧ T.arc b x) ∨ (T.arc x a ∧ T.arc x b) := by
          rcases hcond with h1 | h2 | h3 | h4
          · exact (hnodig a x h1).elim
          · exact (hnodig x b h2).elim
          · exact Or.inl h3
          · exact Or.inr h4
        rcases hleaf a x b (noArcBetween_ne hadm.1) harcs with hda | hdb
        · exact Or.inl (neighbor_subset_of_arc_pair hax.ne.symm
            (only_neighbor_of_degree_one hda hax) harcs)
        · exact Or.inr (neighbor_subset_of_arc_pair hxb.ne
            (only_neighbor_of_degree_one hdb hxb.symm)
            (harcs.elim (fun h ↦ Or.inl h.symm) (fun h ↦ Or.inr h.symm)))

end MaximalCharacterization

end Papers.arxiv_2112_01721

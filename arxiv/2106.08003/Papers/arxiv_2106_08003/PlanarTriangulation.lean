module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael A. Bekos, Martin Gronemann,
   Chrysanthi N. Raftopoulou, "On the Queue Number of Planar Graphs", arXiv:2106.08003,
   https://arxiv.org/abs/2106.08003. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.StructuralDecomposition.NearTriangulation
public import PaperLib.Combinatorics.StructuralDecomposition.PlanarColoring
public import PaperLib.Combinatorics.StructuralDecomposition.PlanarMapChord
public import PaperLib.Combinatorics.StructuralDecomposition.PlanarMapSubdivision
public import PaperLib.Combinatorics.StructuralDecomposition.ProductStructure.BFSTree

import PaperLib.Combinatorics.StructuralDecomposition.KuratowskiSeparators
import PaperLib.Combinatorics.StructuralDecomposition.PlanarLensGluing
import PaperLib.Combinatorics.StructuralDecomposition.WagnerPlanarMap
import TauCeti.GroupTheory.Perm.SwapFactors

/-!
# BFS Trees, Full Plane Triangulations, Sperner's Lemma, and Outer-Edge Slitting

This module establishes the planar-map foundations used in the tripod decomposition of Section 4.3
(`sec:planar-refine`) of Bekos, Gronemann, and Raftopoulou, *On the Queue Number of Planar Graphs*
(`arXiv:2106.08003`), unconditionally under standard Lean axioms:

## Main definitions

* `Papers.arxiv_2106_08003.SlitOuterEdge`: data produced by slitting a `2`-connected planar map
  `M` along an interior dart `e = (u → v)` incident to an outer-face dart `b_u` (`b_u.fst = u`,
  `v ∉ onOuter M b_u`), duplicating `u` into two outer vertices `u_L`, `u_R` and bringing `v` onto
  the outer face while preserving `2`-vertex-connectivity, `PlanarMap`, and all interior faces.

## Main results

* `Papers.arxiv_2106_08003.exists_isBFSTree`: every finite connected simple graph admits a BFS
  spanning tree rooted at any vertex.
* `Papers.arxiv_2106_08003.exists_fullTriangulation_of_isWagnerPlanar`: every finite
  Wagner-planar graph on at least `4` vertices embeds as a spanning subgraph of a `2`-connected
  Wagner-planar full plane triangulation `(H, M)` (`∀ d, (M.facePerm ^ 3) d = d`).
* `Papers.arxiv_2106_08003.sperner_rainbow_triangle`: combinatorial Sperner's lemma on any finite
  `2`-connected near-triangulation: if the outer face contains an odd number of `{0, 1}`-colored
  edges (in particular, `3` consecutive monochromatic arcs colored `0, 1, 2`), then there is an
  interior triangular face whose three vertices carry all three colors `0, 1, 2`.
* `Papers.arxiv_2106_08003.slitOuterEdge`: existence of the outer-edge slit preserving
  `2`-connectivity, `PlanarMap`, and interior triangular faces.
-/

public section

namespace Papers.arxiv_2106_08003

open Equiv Equiv.Perm SimpleGraph

/-! ### 1. Existence of a BFS Spanning Tree -/

section BFSTreeExistence

variable {V : Type*}

private lemma walk_map_le_length {G H : SimpleGraph V} (hle : G ≤ H) {u v : V} (w : G.Walk u v) :
    (w.map (Hom.ofLE hle)).length = w.length :=
  Walk.length_map _ _

private lemma dist_le_of_le {G H : SimpleGraph V} (hle : G ≤ H) {u v : V}
    (hr : G.Reachable u v) : H.dist u v ≤ G.dist u v := by
  obtain ⟨w, hw⟩ := hr.exists_walk_length_eq_dist
  calc H.dist u v ≤ (w.map (Hom.ofLE hle)).length := H.dist_le _
    _ = G.dist u v := by rw [walk_map_le_length, hw]

/-- Every connected simple graph admits a BFS spanning tree rooted at any given vertex. -/
theorem exists_isBFSTree {G : SimpleGraph V} (hconn : G.Connected) (root : V) :
    ∃ T : SimpleGraph V, G.IsBFSTree T root := by
  classical
  have hparent : ∀ v : V, v ≠ root → ∃ p : V, G.Adj p v ∧ G.dist root p + 1 = G.dist root v := by
    intro v hv
    obtain ⟨w, _, hw_len⟩ := hconn.exists_path_of_dist root v
    have hnil : ¬ w.Nil := Walk.not_nil_of_ne hv.symm
    have hadj : G.Adj w.penultimate v := w.adj_penultimate hnil
    have hconcat := w.concat_dropLast hadj
    have hlen_c := congrArg Walk.length hconcat
    rw [Walk.length_concat, hw_len] at hlen_c
    have hle1 : G.dist root w.penultimate ≤ w.dropLast.length := G.dist_le w.dropLast
    have hle2 : G.dist root v ≤ G.dist root w.penultimate + G.dist w.penultimate v :=
      hconn.dist_triangle
    have hadj_d : G.dist w.penultimate v ≤ 1 := G.dist_le hadj.toWalk
    exact ⟨w.penultimate, hadj, by omega⟩
  let par : V → V := fun v ↦ if hv : v ≠ root then (hparent v hv).choose else root
  have hpar_adj : ∀ v : V, v ≠ root → G.Adj (par v) v := fun v hv ↦ by
    dsimp only [par]; split_ifs; exact (hparent v hv).choose_spec.1
  have hpar_dist : ∀ v : V, v ≠ root → G.dist root (par v) + 1 = G.dist root v := fun v hv ↦ by
    dsimp only [par]; split_ifs; exact (hparent v hv).choose_spec.2
  let T : SimpleGraph V :=
    { Adj := fun u v ↦ (u ≠ root ∧ par u = v) ∨ (v ≠ root ∧ par v = u)
      symm := ⟨fun _ _ h ↦ h.symm⟩
      loopless := ⟨fun u h ↦ by
        rcases h with ⟨hu, heq⟩ | ⟨hu, heq⟩ <;>
          exact (hpar_adj u hu).ne heq⟩ }
  have hTle : T ≤ G := by
    intro u v h
    rcases h with ⟨hu, rfl⟩ | ⟨hv, rfl⟩
    · exact (hpar_adj u hu).symm
    · exact hpar_adj v hv
  have hwalk_root : ∀ d : ℕ, ∀ v : V, G.dist root v = d →
      ∃ w : T.Walk root v, w.length = d := by
    intro d
    induction d with
    | zero =>
      intro v hv
      have hvr : v = root := ((hconn root v).dist_eq_zero_iff.mp hv).symm
      subst hvr; exact ⟨Walk.nil, rfl⟩
    | succ d ih =>
      intro v hv
      have hne : v ≠ root := fun h ↦ by subst h; simp at hv
      have hdp : G.dist root (par v) = d := by have := hpar_dist v hne; omega
      obtain ⟨w, hw⟩ := ih (par v) hdp
      have hadj : T.Adj (par v) v := Or.inr ⟨hne, rfl⟩
      exact ⟨w.concat hadj, by rw [Walk.length_concat, hw]⟩
  have hTconn : T.Connected := by
    have : Nonempty V := ⟨root⟩
    refine ⟨fun u v ↦ ?_⟩
    obtain ⟨wu, _⟩ := hwalk_root (G.dist root u) u rfl
    obtain ⟨wv, _⟩ := hwalk_root (G.dist root v) v rfl
    exact (Walk.reachable wu).symm.trans (Walk.reachable wv)
  have hTdist : ∀ v : V, T.dist root v = G.dist root v := by
    intro v
    have h1 : G.dist root v ≤ T.dist root v := dist_le_of_le hTle (hTconn root v)
    obtain ⟨w, hw⟩ := hwalk_root (G.dist root v) v rfl
    have h2 : T.dist root v ≤ G.dist root v := hw ▸ T.dist_le w
    omega
  have hTacyc : T.IsAcyclic := by
    have hcontra : ∀ {u : V} (w : T.Walk u u), w.IsCycle →
        (∀ x ∈ w.support, G.dist root x ≤ G.dist root u) → False := by
      intro u w hw hmax
      have hlen3 : 3 ≤ w.length := hw.three_le_length
      have hnodup : w.edges.Nodup := hw.edges_nodup
      cases w with
      | nil => simp at hlen3
      | @cons _ a _ hadj_a rest =>
        have ha_mem : a ∈ (Walk.cons hadj_a rest).support :=
          List.mem_cons_of_mem _ rest.start_mem_support
        have ha_le : G.dist root a ≤ G.dist root u := hmax a ha_mem
        have ha_par : a = par u := by
          rcases hadj_a with ⟨_, heq⟩ | ⟨ha, hpa⟩
          · exact heq.symm
          · have := hpar_dist a ha; rw [hpa] at this; omega
        have hrest_nil : ¬ rest.Nil := by
          intro hnil
          cases hnil
          simp at hlen3
        let b := rest.penultimate
        have hadj_b : T.Adj b u := Walk.adj_penultimate hrest_nil
        have hcat := rest.concat_dropLast hadj_b
        have hb_mem : b ∈ (Walk.cons hadj_a rest).support := by
          apply List.mem_cons_of_mem
          rw [← hcat, Walk.support_concat]
          exact List.mem_append_left _ rest.dropLast.end_mem_support
        have hb_le : G.dist root b ≤ G.dist root u := hmax b hb_mem
        have hb_par : b = par u := by
          rcases hadj_b with ⟨hb, hpb⟩ | ⟨_, heq⟩
          · have := hpar_dist b hb; rw [hpb] at this; omega
          · exact heq.symm
        have hab_eq : a = b := ha_par.trans hb_par.symm
        have hnot_mem : s(u, a) ∉ rest.edges := (List.nodup_cons.mp hnodup).1
        have hmem_rest : s(b, u) ∈ rest.edges := by
          rw [← hcat, Walk.edges_concat, List.concat_eq_append]
          exact List.mem_append_right _ (List.mem_singleton_self _)
        have hsame : s(u, a) = s(b, u) := by rw [hab_eq, Sym2.eq_swap]
        exact hnot_mem (hsame.symm ▸ hmem_rest)
    intro v c hc
    have hne : c.support.toFinset.Nonempty := ⟨v, List.mem_toFinset.mpr c.start_mem_support⟩
    obtain ⟨u, hu_mem, hu_max⟩ := c.support.toFinset.exists_max_image (fun x ↦ G.dist root x) hne
    have hu_sup : u ∈ c.support := List.mem_toFinset.mp hu_mem
    exact hcontra (c.rotate u hu_sup) (hc.rotate hu_sup) fun x hx ↦
      hu_max x (List.mem_toFinset.mpr ((Walk.mem_support_rotate_iff c u hu_sup).mp hx))
  exact ⟨T, ⟨hTconn, hTacyc⟩, hTle, hTdist⟩

end BFSTreeExistence

/-! ### 2. Embedding Every Finite Wagner-Planar Graph into a Full Plane Triangulation -/

section FullTriangulation

variable {V : Type*}

private lemma completeGraph_facePerm_cubed [Finite V] (M : PlanarMap (completeGraph V))
    (h2 : (completeGraph V).IsVertexConnected 2)
    (d₀ : (completeGraph V).Dart) : (M.facePerm ^ 3) d₀ = d₀ := by
  by_contra hne3
  obtain ⟨m, hm3, hper, _, hc_inj, _, _⟩ := M.exists_faceCycle_enum h2 d₀
  have hm4 : 4 ≤ m := by
    by_contra hlt
    have hm_eq : m = 3 := by omega
    subst hm_eq; exact hne3 hper
  have hne02 : d₀.fst ≠ ((M.facePerm ^ 2) d₀).fst := fun heq ↦ by
    have hEq : (⟨0, by omega⟩ : Fin m) = ⟨2, by omega⟩ := hc_inj (by simpa using heq)
    have : (0 : ℕ) = 2 := congrArg Fin.val hEq; omega
  have hne13 : (M.facePerm d₀).fst ≠ ((M.facePerm ^ 3) d₀).fst := fun heq ↦ by
    have hEq : (⟨1, by omega⟩ : Fin m) = ⟨3, by omega⟩ := hc_inj (by simpa using heq)
    have : (1 : ℕ) = 3 := congrArg Fin.val hEq; omega
  exact M.not_adj_of_face_quad h2 hne3 hne02 hne13

private lemma isVertexConnected_three_of_maximal_isKuratowskiPlanar [Finite V]
    {M : SimpleGraph V} (hMK : M.IsKuratowskiPlanar) (h5 : 5 ≤ Nat.card V)
    (hmax : ∀ u v : V, u ≠ v → ¬ M.Adj u v →
      ¬ (M ⊔ SimpleGraph.fromEdgeSet {s(u, v)}).IsKuratowskiPlanar) :
    M.IsVertexConnected 3 := by
  have h2 : M.IsVertexConnected 2 :=
    isVertexConnected_two_of_maximal_isKuratowskiPlanar hMK (by omega) hmax
  by_contra hnot3
  rw [isVertexConnected_iff] at hnot3
  push Not at hnot3
  have hcard_enat : (3 : ENat) + 1 ≤ ENat.card V := by
    rw [ENat.card_eq_coe_natCard]
    exact_mod_cast (show 4 ≤ Nat.card V by omega)
  obtain ⟨s, hs_lt, hdisc⟩ := hnot3 hcard_enat
  have hs_ge2 : (2 : ENat) ≤ s.encard := by
    by_contra hlt2
    push Not at hlt2
    exact hdisc ((isVertexConnected_iff.mp h2).2 hlt2)
  have hs_eq2 : s.encard = 2 := by
    have hfin : s.Finite := Set.toFinite s
    rw [← hfin.cast_ncard_eq] at hs_lt hs_ge2 ⊢
    have h1 : s.ncard < 3 := by exact_mod_cast hs_lt
    have h2' : 2 ≤ s.ncard := by exact_mod_cast hs_ge2
    exact_mod_cast (show s.ncard = 2 by omega)
  obtain ⟨x, y, hxy_ne, rfl⟩ := Set.encard_eq_two.mp hs_eq2
  obtain ⟨hxy_adj, A, B, hAne, hBne, hdisj, hxA, hyA, hxB, hyB, hcov, hnoedge⟩ :=
    adj_of_two_separator_of_maximal_isKuratowskiPlanar hMK (by omega) hmax hxy_ne hdisc
  have hcover_set : A ∪ B ∪ ({x, y} : Set V) = Set.univ := by
    ext v
    simp only [Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_univ, iff_true]
    rcases hcov v with h | h | h | h
    · exact Or.inl (Or.inl h)
    · exact Or.inl (Or.inr h)
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr h)
  have h1 := (hMK.of_isTopologicalMinor (Copy.induce M (A ∪ {x, y})).isTopologicalMinor
    ).isStraightLinePlanar
  have h2' := (hMK.of_isTopologicalMinor (Copy.induce M (B ∪ {x, y})).isTopologicalMinor
    ).isStraightLinePlanar
  obtain ⟨a, haA, b, hbB, htop⟩ := exists_isTopologicallyPlanar_sup_edge_of_two_separator
    hxy_adj hAne hBne hdisj hxA hyA hxB hyB hcover_set
    (fun a ha b hb hadj ↦ hnoedge hadj ha hb) h1 h2'
  have hab_ne : a ≠ b := fun h ↦ Set.disjoint_left.mp hdisj haA (h ▸ hbB)
  exact hmax a b hab_ne (fun hadj ↦ hnoedge hadj haA hbB) htop.isKuratowskiPlanar

/-- Every finite Wagner-planar simple graph on at least `4` vertices embeds as a spanning subgraph
of a `2`-vertex-connected Wagner-planar full plane triangulation `(H, M)` in which every face has
length `3`. -/
theorem exists_fullTriangulation_of_isWagnerPlanar [Finite V] {G : SimpleGraph V}
    (hW : G.IsWagnerPlanar) (h4 : 4 ≤ Nat.card V) :
    ∃ (H : SimpleGraph V) (M : PlanarMap H),
      G ≤ H ∧ H.IsVertexConnected 2 ∧ H.IsWagnerPlanar ∧
      ∀ d : H.Dart, (M.facePerm ^ 3) d = d := by
  classical
  by_cases h5 : 5 ≤ Nat.card V
  · obtain ⟨H, hGH, hHK, hmax⟩ := exists_maximal_isKuratowskiPlanar hW.isKuratowskiPlanar
    have h3 : H.IsVertexConnected 3 :=
      isVertexConnected_three_of_maximal_isKuratowskiPlanar hHK h5 hmax
    have h2 : H.IsVertexConnected 2 :=
      isVertexConnected_iff.mpr
        ⟨(show (2 : ENat) + 1 ≤ 3 + 1 by decide).trans (isVertexConnected_iff.mp h3).1,
          fun s hs ↦ (isVertexConnected_iff.mp h3).2 (lt_trans hs (by decide : (2 : ENat) < 3))⟩
    have hHW : H.IsWagnerPlanar := hHK.isWagnerPlanar
    obtain ⟨M⟩ := hHW.exists_planarMap_of_isVertexConnected_three h3
    refine ⟨H, M, hGH, h2, hHW, fun d₀ ↦ ?_⟩
    by_contra hne3
    obtain ⟨m, hm3, hper, _, hc_inj, _, _⟩ := M.exists_faceCycle_enum h2 d₀
    have hm4 : 4 ≤ m := by
      by_contra hlt
      have hm_eq : m = 3 := by omega
      subst hm_eq; exact hne3 hper
    let d₁ := M.facePerm d₀
    let d₂ := (M.facePerm ^ 2) d₀
    let d₃ := (M.facePerm ^ 3) d₀
    have hne02 : d₀.fst ≠ d₂.fst := fun heq ↦ by
      have hEq : (⟨0, by omega⟩ : Fin m) = ⟨2, by omega⟩ :=
        hc_inj (by simpa [d₂] using heq)
      have : (0 : ℕ) = 2 := congrArg Fin.val hEq
      omega
    have hne13 : d₁.fst ≠ d₃.fst := fun heq ↦ by
      have hEq : (⟨1, by omega⟩ : Fin m) = ⟨3, by omega⟩ :=
        hc_inj (by simpa [d₁, d₃] using heq)
      have : (1 : ℕ) = 3 := congrArg Fin.val hEq
      omega
    have hpair : ∃ a b : H.Dart, M.SameFace a b ∧ a.fst ≠ b.fst ∧ ¬ H.Adj a.fst b.fst := by
      by_cases h02 : H.Adj d₀.fst d₂.fst
      · have hn13 : ¬ H.Adj d₁.fst d₃.fst := M.not_adj_of_face_quad h2 hne3 h02
        refine ⟨d₁, d₃, ⟨2, ?_⟩, hne13, hn13⟩
        dsimp only [d₁, d₃]
        rw [zpow_ofNat, ← Perm.mul_apply, ← pow_succ]
      · exact ⟨d₀, d₂, ⟨2, rfl⟩, hne02, h02⟩
    obtain ⟨a, b, hface, hne, hnadj⟩ := hpair
    let H₁ := addEdgeGraph H a.fst b.fst
    let M₁ := M.addChord hface hne hnadj
    have hconn₁ : H₁.Preconnected :=
      (h2.connected (by decide)).preconnected.mono (le_addEdgeGraph H a.fst b.fst)
    have hK₁ : H₁.IsKuratowskiPlanar := (M₁.isWagnerPlanar hconn₁).isKuratowskiPlanar
    exact hmax a.fst b.fst hne hnadj hK₁
  · have hn4 : Nat.card V = 4 := by omega
    let eV : V ≃ Fin 4 := (Finite.equivFin V).trans (finCongr hn4)
    let eK4 : completeGraph (Fin 4) ≃g completeGraph V :=
      { toEquiv := eV.symm
        map_rel_iff' := fun {a b} ↦ by simp [eV.symm.injective.ne_iff] }
    obtain ⟨M4⟩ := exists_planarMap_completeGraph_fin4
    let M : PlanarMap (completeGraph V) := M4.ofIso eK4
    have h2 : (completeGraph V).IsVertexConnected 2 := by
      have _ := Fintype.ofFinite V
      rw [isVertexConnected_two_iff_card]
      refine ⟨by rw [← Nat.card_eq_fintype_card]; omega, fun w ↦ ?_⟩
      obtain ⟨x, hx⟩ := Fintype.exists_ne_of_one_lt_card
        (by rw [← Nat.card_eq_fintype_card]; omega) w
      have : Nonempty ({w}ᶜ : Set V) := ⟨⟨x, hx⟩⟩
      refine ⟨fun a b ↦ ?_⟩
      by_cases hab : a = b
      · rw [hab]
      · exact Adj.reachable (fun h ↦ hab (Subtype.ext h))
    have hW4 : (completeGraph V).IsWagnerPlanar :=
      M.isWagnerPlanar (h2.connected (by decide)).preconnected
    exact ⟨completeGraph V, M, fun _ _ h ↦ h.ne, h2, hW4, completeGraph_facePerm_cubed M h2⟩

end FullTriangulation

/-! ### 3. Combinatorial Sperner's Lemma on Near-Triangulations -/

section SpernerLemma

variable {V : Type*}

private lemma even_card_of_fpf_invol {α : Type*} (S : Finset α)
    (f : α → α) (hmem : ∀ x ∈ S, f x ∈ S) (hinv : ∀ x ∈ S, f (f x) = x)
    (hne : ∀ x ∈ S, f x ≠ x) : Even S.card := by
  classical
  suffices h : ∀ n : ℕ, ∀ T : Finset α, T.card = n →
      (∀ x ∈ T, f x ∈ T) → (∀ x ∈ T, f (f x) = x) → (∀ x ∈ T, f x ≠ x) → Even T.card from
    h S.card S rfl hmem hinv hne
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro T hcard hm hi hn
    by_cases hemp : T = ∅
    · subst hemp; simp
    · obtain ⟨x, hx⟩ := Finset.nonempty_iff_ne_empty.mpr hemp
      let y := f x
      have hy : y ∈ T := hm x hx
      have hxy : y ≠ x := hn x hx
      let T' := (T.erase x).erase y
      have hT'_card : T'.card + 2 = T.card := by
        have hy' : y ∈ T.erase x := Finset.mem_erase.mpr ⟨hxy, hy⟩
        rw [Finset.card_erase_of_mem hy', Finset.card_erase_of_mem hx]
        have : 2 ≤ T.card := by
          have hsub : ({x, y} : Finset α) ⊆ T := by
            intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
            rcases hz with rfl | rfl <;> assumption
          have := Finset.card_le_card hsub
          rwa [Finset.card_pair hxy.symm] at this
        omega
      have heven' : Even T'.card := ih T'.card (by omega) T' rfl
        (fun z hz ↦ by
          simp only [T', Finset.mem_erase] at hz ⊢
          refine ⟨?_, ?_, hm z hz.2.2⟩
          · intro hfz; exact hz.2.1 (by rw [← hi z hz.2.2, hfz, hi x hx])
          · intro hfz; exact hz.1 (by rw [← hi z hz.2.2, hfz]) )
        (fun z hz ↦ hi z (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hz)))
        (fun z hz ↦ hn z (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hz)))
      rcases heven' with ⟨k, hk⟩
      exact ⟨k + 1, by omega⟩

/-- **Combinatorial Sperner's Lemma on Near-Triangulations**: if `(G, M, d_out)` is a finite
near-triangulation and `c : V → Fin 3` is a `3`-coloring with an odd number of `{0, 1}`-colored
darts on the outer face `d_out`, then there exists an interior triangular face dart `d`
(`¬ M.SameFace d_out d`) whose three vertices `d.fst`, `d.snd`, `(M.facePerm d).snd` carry colors
`0`, `1`, and `2` (in some order). -/
theorem sperner_rainbow_triangle [Finite V] {G : SimpleGraph V}
    (M : PlanarMap G) (d_out : G.Dart)
    (htri : ∀ d : G.Dart, ¬ M.SameFace d d_out → (M.facePerm ^ 3) d = d)
    (c : V → Fin 3)
    (hodd : Odd (let _ : Finite G.Dart := M.finite_dart
      let _ : Fintype G.Dart := Fintype.ofFinite G.Dart
      let _ := Classical.decPred fun d : G.Dart ↦
        M.SameFace d_out d ∧ ((c d.fst = 0 ∧ c d.snd = 1) ∨ (c d.fst = 1 ∧ c d.snd = 0))
      (Finset.univ.filter fun d : G.Dart ↦
        M.SameFace d_out d ∧ ((c d.fst = 0 ∧ c d.snd = 1) ∨ (c d.fst = 1 ∧ c d.snd = 0))).card)) :
    ∃ d : G.Dart, ¬ M.SameFace d_out d ∧
      c d.fst = 0 ∧ c d.snd = 1 ∧ c (M.facePerm d).snd = 2 ∨
      ¬ M.SameFace d_out d ∧
      c d.fst = 1 ∧ c d.snd = 0 ∧ c (M.facePerm d).snd = 2 := by
  classical
  let _ : Finite G.Dart := M.finite_dart
  let _ : Fintype G.Dart := Fintype.ofFinite G.Dart
  let is01 : G.Dart → Prop := fun d ↦ (c d.fst = 0 ∧ c d.snd = 1) ∨ (c d.fst = 1 ∧ c d.snd = 0)
  let Tall : Finset G.Dart := Finset.univ.filter is01
  let Sout : Finset G.Dart := Finset.univ.filter fun d ↦ M.SameFace d_out d ∧ is01 d
  let Sin : Finset G.Dart := Finset.univ.filter fun d ↦ ¬ M.SameFace d_out d ∧ is01 d
  have heven_all : Even Tall.card :=
    even_card_of_fpf_invol Tall Dart.symm
      (fun d hd ↦ by
        simp only [Tall, Finset.mem_filter, Finset.mem_univ, true_and, is01] at hd ⊢
        exact hd.symm.imp And.symm And.symm)
      (fun d _ ↦ Dart.symm_symm d)
      (fun d _ ↦ G.dartSymmPerm_ne_self d)
  have hpart : Tall.card = Sout.card + Sin.card := by
    have hunion : Tall = Sout ∪ Sin := by
      ext d; simp only [Tall, Sout, Sin, Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
        true_and]; tauto
    have hdisj : Disjoint Sout Sin := by
      rw [Finset.disjoint_left]; intro d h1 h2
      simp only [Sout, Sin, Finset.mem_filter] at h1 h2; exact h2.2.1 h1.2.1
    rw [hunion, Finset.card_union_of_disjoint hdisj]
  have hodd_out : Odd Sout.card := by
    have hcard_eq : Sout.card = (let _ : Finite G.Dart := M.finite_dart
      let _ : Fintype G.Dart := Fintype.ofFinite G.Dart
      let _ := Classical.decPred fun d : G.Dart ↦
        M.SameFace d_out d ∧ ((c d.fst = 0 ∧ c d.snd = 1) ∨ (c d.fst = 1 ∧ c d.snd = 0))
      (Finset.univ.filter fun d : G.Dart ↦
        M.SameFace d_out d ∧
          ((c d.fst = 0 ∧ c d.snd = 1) ∨ (c d.fst = 1 ∧ c d.snd = 0))).card) := by
      congr 1; ext d; simp [Sout, is01]
    rwa [hcard_eq]
  have hodd_in : Odd Sin.card := by
    rcases heven_all with ⟨a, ha⟩
    rcases hodd_out with ⟨b, hb⟩
    exact ⟨a - b - 1, by omega⟩
  by_contra hno
  push Not at hno
  have hno_rainbow : ∀ d ∈ Sin, c (M.facePerm d).snd ≠ 2 := by
    intro d hd h2
    simp only [Sin, Finset.mem_filter, Finset.mem_univ, true_and, is01] at hd
    rcases hd.2 with ⟨h0, h1⟩ | ⟨h1, h0⟩
    · exact (hno d).1 hd.1 h0 h1 h2
    · exact (hno d).2 hd.1 h1 h0 h2
  let partner : G.Dart → G.Dart := fun d ↦
    if M.facePerm d ∈ Sin then M.facePerm d else (M.facePerm ^ 2) d
  have htri_d : ∀ d ∈ Sin, (M.facePerm ^ 3) d = d := fun d hd ↦ by
    simp only [Sin, Finset.mem_filter, Finset.mem_univ, true_and] at hd
    exact htri d (fun h ↦ hd.1 h.symm)
  have hfp_verts : ∀ d ∈ Sin,
      (M.facePerm d).fst = d.snd ∧
      ((M.facePerm ^ 2) d).fst = (M.facePerm d).snd ∧
      ((M.facePerm ^ 2) d).snd = d.fst := by
    intro d hd
    have h1 : (M.facePerm d).fst = d.snd := M.facePerm_fst d
    have h2 : ((M.facePerm ^ 2) d).fst = (M.facePerm d).snd := by
      rw [pow_two, Perm.mul_apply, M.facePerm_fst]
    have h3 : ((M.facePerm ^ 2) d).snd = d.fst := by
      have hstep : (M.facePerm ((M.facePerm ^ 2) d)).fst = ((M.facePerm ^ 2) d).snd :=
        M.facePerm_fst _
      have hcube : M.facePerm ((M.facePerm ^ 2) d) = d := by
        rw [← Perm.mul_apply, ← pow_succ']; exact htri_d d hd
      rw [hcube] at hstep; exact hstep.symm
    exact ⟨h1, h2, h3⟩
  have hnot_out_fp : ∀ d ∈ Sin, ¬ M.SameFace d_out (M.facePerm d) := fun d hd h ↦ by
    simp only [Sin, Finset.mem_filter, Finset.mem_univ, true_and] at hd
    exact hd.1 (h.trans (M.sameFace_symm ⟨1, by simp⟩))
  have hnot_out_fp2 : ∀ d ∈ Sin, ¬ M.SameFace d_out ((M.facePerm ^ 2) d) := fun d hd h ↦ by
    simp only [Sin, Finset.mem_filter, Finset.mem_univ, true_and] at hd
    exact hd.1 (h.trans (M.sameFace_symm ⟨2, by simp⟩))
  have hcases : ∀ d ∈ Sin,
      (M.facePerm d ∈ Sin ∧ (M.facePerm ^ 2) d ∉ Sin) ∨
      (M.facePerm d ∉ Sin ∧ (M.facePerm ^ 2) d ∈ Sin) := by
    intro d hd
    have h2 := hno_rainbow d hd
    have ⟨hv1, hv2, hv3⟩ := hfp_verts d hd
    have hn1 := hnot_out_fp d hd
    have hn2 := hnot_out_fp2 d hd
    have hd_is01 : is01 d := (Finset.mem_filter.mp hd).2.2
    simp only [Sin, Finset.mem_filter, Finset.mem_univ, true_and, is01, hv1, hv2, hv3, hn1, hn2,
      not_false_eq_true, not_and, not_or]
    have hc2 : c (M.facePerm d).snd = 0 ∨ c (M.facePerm d).snd = 1 := by
      generalize hx : c (M.facePerm d).snd = x at h2 ⊢
      fin_cases x <;> simp_all
    rcases hd_is01 with ⟨h0, h1⟩ | ⟨h1, h0⟩ <;> rcases hc2 with h2' | h2'
    · left; simp only [h0, h1, h2']; decide
    · right; simp only [h0, h1, h2']; decide
    · right; simp only [h0, h1, h2']; decide
    · left; simp only [h0, h1, h2']; decide
  have heven_in : Even Sin.card := by
    refine even_card_of_fpf_invol Sin partner ?_ ?_ ?_
    · intro d hd
      dsimp only [partner]
      rcases hcases d hd with ⟨h1, _⟩ | ⟨h1, h2⟩
      · simp only [h1, ↓reduceIte]
      · simp only [h1, ↓reduceIte]; exact h2
    · intro d hd
      have hc := htri_d d hd
      dsimp only [partner]
      rcases hcases d hd with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · simp only [h1, ↓reduceIte]
        have hfp_fp : M.facePerm (M.facePerm d) = (M.facePerm ^ 2) d := by
          rw [pow_two, Perm.mul_apply]
        rw [hfp_fp]
        simp only [h2, ↓reduceIte]
        rw [← Perm.mul_apply, ← pow_succ, hc]
      · simp only [h1, ↓reduceIte]
        have hfp_fp2 : M.facePerm ((M.facePerm ^ 2) d) = d := by
          rw [← Perm.mul_apply, ← pow_succ']; exact hc
        rw [hfp_fp2]
        simp only [hd, ↓reduceIte]
    · intro d hd
      dsimp only [partner]
      have ⟨hv1, _, hv3⟩ := hfp_verts d hd
      split_ifs
      · intro heq
        exact d.adj.ne (hv1.symm.trans (congrArg (fun x : G.Dart ↦ x.fst) heq)).symm
      · intro heq
        exact d.adj.ne (hv3.symm.trans (congrArg (fun x : G.Dart ↦ x.snd) heq))
  rcases hodd_in with ⟨k, hk⟩
  rcases heven_in with ⟨m, hm⟩
  omega

end SpernerLemma

/-! ### 4. Outer-Edge Slitting via `splitRho2` -/

section SlitOuterEdge

variable {V : Type*}

/-- Result of slitting a finite `2`-connected planar map `(G, M)` along an interior dart
`e = (u → v)` starting at an outer-face vertex `u = b_u.fst` and ending at an interior vertex
`v ∉ onOuter M b_u`. Vertex `u` duplicates into `some u` (`u_L`) and `none` (`u_R`), bringing
`some v` onto the outer face between `none` and `some u`. -/
structure SlitOuterEdge {G : SimpleGraph V} (M : PlanarMap G) (b_u e : G.Dart) where
  /-- The slit simple graph on `Option V`. -/
  G' : SimpleGraph (Option V)
  /-- The slit planar map on `G'`. -/
  M' : PlanarMap G'
  /-- The lifted outer dart starting at `some u = u_L`. -/
  b_u' : G'.Dart
  /-- The new outer dart `(none → some v)` entering the slit. -/
  e_in' : G'.Dart
  /-- The new outer dart `(some v → some u)` exiting the slit. -/
  e_out' : G'.Dart
  /-- Vertex projection `Option V → V` sending `some w ↦ w` and `none ↦ e.fst`. -/
  proj : Option V → V
  proj_some : ∀ w : V, proj (some w) = w
  proj_none : proj none = e.fst
  /-- `proj` is a graph homomorphism `G' →g G`. -/
  proj_adj : ∀ ⦃x y : Option V⦄, G'.Adj x y → G.Adj (proj x) (proj y)
  /-- `G'` is `2`-vertex-connected. -/
  conn' : G'.IsVertexConnected 2
  /-- Endpoints of the three distinguished outer darts. -/
  b_u'_fst : b_u'.fst = some e.fst
  b_u'_snd : b_u'.snd = some b_u.snd
  e_in'_fst : e_in'.fst = none
  e_in'_snd : e_in'.snd = some e.snd
  e_out'_fst : e_out'.fst = some e.snd
  e_out'_snd : e_out'.snd = some e.fst
  /-- Outer-face transitions through the slit: `e_in' ↦ e_out' ↦ b_u'`. -/
  facePerm_e_in' : M'.facePerm e_in' = e_out'
  facePerm_e_out' : M'.facePerm e_out' = b_u'
  /-- Outer-face vertex characterization: the outer vertices of `M'` are `none`, `some e.snd`,
  and `some w` for original outer vertices `w`. -/
  onOuter_iff : ∀ x : Option V, onOuter M' b_u' x ↔
    x = none ∨ x = some e.snd ∨ ∃ w : V, x = some w ∧ onOuter M b_u w
  /-- Every vertex `w ≠ e.fst` preserves all `G`-neighbors inside `G'` at `some w`. -/
  adj_of_ne_u : ∀ w : V, w ≠ e.fst → ∀ z : V, G.Adj w z →
    ∃ x : Option V, proj x = z ∧ G'.Adj (some w) x
  /-- Every interior face of `M'` has the same length (`3`) when `M` is a near-triangulation. -/
  nearTri : (∀ d : G.Dart, ¬ M.SameFace d b_u → (M.facePerm ^ 3) d = d) →
    ∀ d' : G'.Dart, ¬ M'.SameFace d' b_u' → (M'.facePerm ^ 3) d' = d'
  /-- Slitting preserves the exact number of non-outer darts. -/
  innerDart_card :
    Nat.card { d' : G'.Dart // ¬ M'.SameFace b_u' d' } =
      Nat.card { d : G.Dart // ¬ M.SameFace b_u d }
  /-- Exact outer-cycle dart list: walking `M'.facePerm` starting from `b_u'` reproduces all
  original outer darts of `M` (projected by `proj`) followed by `e_in'` and `e_out'`. -/
  outer_step_proj : ∀ d' : G'.Dart, M'.SameFace b_u' d' → d' ≠ e_in' → d' ≠ e_out' →
    ∃ d : G.Dart, M.SameFace b_u d ∧ proj d'.fst = d.fst ∧ proj d'.snd = d.snd ∧
      (M.facePerm d = b_u → M'.facePerm d' = e_in') ∧
      (M.facePerm d ≠ b_u →
        M'.facePerm d' ≠ e_in' ∧ M'.facePerm d' ≠ e_out' ∧
        proj (M'.facePerm d').fst = (M.facePerm d).fst ∧
        proj (M'.facePerm d').snd = (M.facePerm d).snd)
  /-- Every non-outer dart `d` of `M` lifts to a non-outer dart `d'` of `M'` whose entire
  `facePerm` orbit projects identically to `d`'s orbit in `M`. -/
  inner_lift : ∀ d : G.Dart, ¬ M.SameFace b_u d →
    ∃ d' : G'.Dart, ¬ M'.SameFace b_u' d' ∧
      ∀ n : ℕ, proj ((M'.facePerm ^ n) d').fst = ((M.facePerm ^ n) d).fst ∧
        proj ((M'.facePerm ^ n) d').snd = ((M.facePerm ^ n) d).snd
  /-- Every non-outer dart `d'` of `M'` projects to a non-outer dart `d` of `M` whose
  `facePerm` image matches the projection of `M'.facePerm d'`. -/
  inner_step_proj : ∀ d' : G'.Dart, ¬ M'.SameFace b_u' d' →
    ∃ d : G.Dart, ¬ M.SameFace b_u d ∧ proj d'.fst = d.fst ∧ proj d'.snd = d.snd ∧
      proj (M'.facePerm d').fst = (M.facePerm d).fst ∧
      proj (M'.facePerm d').snd = (M.facePerm d).snd

private lemma splitRho2_fst {G : SimpleGraph V} [DecidableEq G.Dart] (M : PlanarMap G)
    {b_u e : G.Dart} (hu : b_u.fst = e.fst) (x : G.Dart ⊕ Bool) :
    splitFst e (splitRho2 M b_u e x) = splitFst e x := by
  change splitFst e (Equiv.swap (Sum.inl b_u) (Sum.inr false) (splitRho1 M e x)) = splitFst e x
  by_cases h1 : splitRho1 M e x = Sum.inl b_u
  · rw [h1, Equiv.swap_apply_left]
    have hf := splitRho1_fst M e x; rw [h1] at hf; exact hu.symm.trans hf
  · by_cases h2 : splitRho1 M e x = Sum.inr false
    · rw [h2, Equiv.swap_apply_right]
      have hf := splitRho1_fst M e x; rw [h2] at hf; exact hu.trans hf
    · rw [Equiv.swap_apply_of_ne_of_ne h1 h2]; exact splitRho1_fst M e x

/-- **Outer-Edge Slitting Theorem**: slitting a finite `2`-connected planar map `(G, M)` along an
interior dart `e = (u → v)` incident to an outer-face dart `b_u` (`b_u.fst = u`,
`v ∉ onOuter M b_u`) produces a `2`-connected planar map on `Option V` preserving all interior
faces. -/
theorem slitOuterEdge [Finite V] {G : SimpleGraph V} (h2 : G.IsVertexConnected 2)
    (M : PlanarMap G) {b_u e : G.Dart} (hu : b_u.fst = e.fst)
    (hv : ¬ onOuter M b_u e.snd) : Nonempty (SlitOuterEdge M b_u e) := by
  classical
  let _ : Finite G.Dart := M.finite_dart
  let _ := Fintype.ofFinite V
  let _ := Fintype.ofFinite (G.Dart ⊕ Bool)
  set ρ₁ := splitRho1 M e
  set ρ₂ := splitRho2 M b_u e
  set α₁ := addEdgeSumSymm G
  set φ₁ := ρ₁ * α₁
  set φ₂ := ρ₂ * α₁
  have hnot_e : ¬ M.SameFace b_u e := fun h ↦
    hv (onOuter_congr_sameFace h e.snd |>.mpr (onOuter_snd M e))
  have hnot_es : ¬ M.SameFace b_u e.symm := fun h ↦
    hv ⟨e.symm, h, rfl⟩
  have hbu_ne_e : b_u ≠ e := fun h ↦ hnot_e (h ▸ M.sameFace_refl b_u)
  have hbu_ne_es : b_u ≠ e.symm := fun h ↦ hnot_es (h ▸ M.sameFace_refl b_u)
  have hρ₁_sc_u : ρ₁.SameCycle (Sum.inl b_u) (Sum.inr false) :=
    splitRho1_sameCycle_of_fst_eq M e (Sum.inl b_u) (Sum.inr false) hu
  have hρ₂_not_sc : ¬ ρ₂.SameCycle (Sum.inl b_u) (Sum.inr false) := by
    have horb : TauCeti.orbitCount ρ₂ = TauCeti.orbitCount ρ₁ + 1 :=
      TauCeti.orbitCount_swap_mul_of_sameCycle Sum.inl_ne_inr hρ₁_sc_u
    intro hsc
    have hback := TauCeti.orbitCount_swap_mul_of_sameCycle Sum.inl_ne_inr hsc
    have heq : Equiv.swap (Sum.inl b_u) (Sum.inr false) * ρ₂ = ρ₁ := by
      rw [show ρ₂ = Equiv.swap (Sum.inl b_u) (Sum.inr false) * ρ₁ from splitRho2_def M b_u e,
        ← mul_assoc, Equiv.swap_mul_self, one_mul]
    rw [heq] at hback; omega
  have hρ₂_e : ρ₂ (Sum.inl e) = Sum.inl b_u := by
    simp only [ρ₂, splitRho2_def, Perm.mul_apply, splitRho1_apply_d1, Equiv.swap_apply_right]
  have hρ₂_sc_e : ρ₂.SameCycle (Sum.inl e) (Sum.inl b_u) := ⟨1, by simp [hρ₂_e]⟩
  have hsplit_inl : ∀ d : G.Dart, splitFst e (Sum.inl d) = d.fst := fun _ ↦ rfl
  have hsplit_false : splitFst e (Sum.inr false) = e.fst := rfl
  have hsplit_true : splitFst e (Sum.inr true) = e.snd := rfl
  let slitFst : G.Dart ⊕ Bool → Option V := fun x ↦
    if splitFst e x = e.fst then
      if ρ₂.SameCycle x (Sum.inl b_u) then some e.fst else none
    else some (splitFst e x)
  let proj : Option V → V := fun | some w => w | none => e.fst
  have hproj_slit : ∀ x : G.Dart ⊕ Bool, proj (slitFst x) = splitFst e x := fun x ↦ by
    dsimp only [slitFst, proj]
    split_ifs with h1 h2
    · exact h1.symm
    · exact h1.symm
    · rfl
  have hslit_ρ₂ : ∀ x : G.Dart ⊕ Bool, slitFst (ρ₂ x) = slitFst x := fun x ↦ by
    dsimp only [slitFst]
    rw [splitRho2_fst M hu x]
    have hsc : ρ₂.SameCycle (ρ₂ x) (Sum.inl b_u) ↔ ρ₂.SameCycle x (Sum.inl b_u) := by
      have hstep : ρ₂.SameCycle x (ρ₂ x) := ⟨1, by simp⟩
      exact ⟨fun h ↦ hstep.trans h, fun h ↦ hstep.symm.trans h⟩
    simp only [hsc]
  have hslit_e : slitFst (Sum.inl e) = some e.fst := by
    simp [slitFst, hsplit_inl, hρ₂_sc_e]
  have hslit_bu : slitFst (Sum.inl b_u) = some e.fst := by
    simp [slitFst, hsplit_inl, hu, SameCycle.refl]
  have hslit_false : slitFst (Sum.inr false) = none := by
    have hn : ¬ ρ₂.SameCycle (Sum.inr false) (Sum.inl b_u) := fun h ↦ hρ₂_not_sc h.symm
    simp [slitFst, hsplit_false, hn]
  have hslit_true : slitFst (Sum.inr true) = some e.snd := by
    simp [slitFst, hsplit_true, e.adj.ne.symm]
  have hslit_es : slitFst (Sum.inl e.symm) = some e.snd := by
    simp [slitFst, hsplit_inl, e.adj.ne.symm]
  have hα₁_splitFst : ∀ x : G.Dart ⊕ Bool, G.Adj (splitFst e x) (splitFst e (α₁ x)) := by
    rintro (d | (_ | _))
    · change G.Adj d.fst d.snd; exact d.adj
    · change G.Adj e.fst e.snd; exact e.adj
    · change G.Adj e.snd e.fst; exact e.adj.symm
  have hα₁_inv : Function.Involutive α₁ := by
    rintro (d | (_ | _))
    · change Sum.inl d.symm.symm = Sum.inl d; rw [Dart.symm_symm]
    · rfl
    · rfl
  -- Define `G'` on `Option V`.
  let G' : SimpleGraph (Option V) :=
    { Adj := fun x y ↦ ∃ a : G.Dart ⊕ Bool, slitFst a = x ∧ slitFst (α₁ a) = y
      symm := ⟨fun _ _ ⟨a, ha1, ha2⟩ ↦ ⟨α₁ a, ha2, by rwa [hα₁_inv a]⟩⟩
      loopless := ⟨fun x ⟨a, ha1, ha2⟩ ↦ by
        have hadj := hα₁_splitFst a
        rw [← hproj_slit a, ← hproj_slit (α₁ a), ha1, ha2] at hadj
        exact G.loopless.irrefl _ hadj⟩ }
  -- Bijection `G.Dart ⊕ Bool ≃ G'.Dart`.
  have hdart_inj : Function.Injective (fun a : G.Dart ⊕ Bool ↦
      (⟨(slitFst a, slitFst (α₁ a)), ⟨a, rfl, rfl⟩⟩ : G'.Dart)) := by
    intro a₁ a₂ heq
    have hf1 : slitFst a₁ = slitFst a₂ := congrArg (fun d : G'.Dart ↦ d.fst) heq
    have hf2 : slitFst (α₁ a₁) = slitFst (α₁ a₂) := congrArg (fun d : G'.Dart ↦ d.snd) heq
    have hp1 : splitFst e a₁ = splitFst e a₂ := by rw [← hproj_slit a₁, ← hproj_slit a₂, hf1]
    have hp2 : splitFst e (α₁ a₁) = splitFst e (α₁ a₂) := by
      rw [← hproj_slit (α₁ a₁), ← hproj_slit (α₁ a₂), hf2]
    rcases a₁ with d₁ | (_ | _) <;> rcases a₂ with d₂ | (_ | _)
    · apply congrArg Sum.inl; apply Dart.ext; exact Prod.ext hp1 hp2
    · have hde : d₁ = e := by apply Dart.ext; exact Prod.ext hp1 hp2
      subst hde; rw [hslit_e, hslit_false] at hf1; cases hf1
    · have hde : d₁ = e.symm := by apply Dart.ext; exact Prod.ext hp1 hp2
      subst hde
      change slitFst (Sum.inl e) = slitFst (Sum.inr false) at hf2
      rw [hslit_e, hslit_false] at hf2; cases hf2
    · have hde : d₂ = e := by apply Dart.ext; exact Prod.ext hp1.symm hp2.symm
      subst hde; rw [hslit_e, hslit_false] at hf1; cases hf1
    · rfl
    · exact (e.adj.ne hp1).elim
    · have hde : d₂ = e.symm := by apply Dart.ext; exact Prod.ext hp1.symm hp2.symm
      subst hde
      change slitFst (Sum.inr false) = slitFst (Sum.inl e) at hf2
      rw [hslit_e, hslit_false] at hf2; cases hf2
    · exact (e.adj.ne.symm hp1).elim
    · rfl
  have hdart_surj : Function.Surjective (fun a : G.Dart ⊕ Bool ↦
      (⟨(slitFst a, slitFst (α₁ a)), ⟨a, rfl, rfl⟩⟩ : G'.Dart)) := by
    rintro ⟨⟨x, y⟩, h⟩
    obtain ⟨a, ha1, ha2⟩ := h
    refine ⟨a, ?_⟩
    apply Dart.ext; exact Prod.ext ha1 ha2
  let eDart : G.Dart ⊕ Bool ≃ G'.Dart := Equiv.ofBijective _ ⟨hdart_inj, hdart_surj⟩
  have heDart_symm : eDart.permCongr α₁ = G'.dartSymmPerm := by
    apply Equiv.ext; intro d
    obtain ⟨a, rfl⟩ := eDart.surjective d
    rw [Equiv.permCongr_apply, Equiv.symm_apply_apply]
    apply Dart.ext; apply Prod.ext
    · rfl
    · change slitFst (α₁ (α₁ a)) = slitFst a; rw [hα₁_inv a]
  -- `sameCycle_of_fst_eq` for `ρ₂` with respect to `slitFst`.
  have hρ₂_other : ∀ x y : G.Dart ⊕ Bool, splitFst e x = splitFst e y →
      splitFst e x ≠ e.fst → ρ₂.SameCycle x y := by
    intro x y hxy hne
    obtain ⟨n, hn⟩ := (splitRho1_sameCycle_of_fst_eq M e x y hxy).exists_nat_pow_eq
    suffices h : ∀ k : ℕ, (ρ₂ ^ k) x = (ρ₁ ^ k) x by
      exact ⟨(n : ℤ), by rw [zpow_natCast, h n, hn]⟩
    intro k
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [pow_succ', pow_succ', Perm.mul_apply, Perm.mul_apply, ih]
      have hfk : splitFst e (ρ₁ ((ρ₁ ^ k) x)) = splitFst e x := by
        rw [splitRho1_fst]
        clear ih hn
        induction k with
        | zero => rfl
        | succ m ihm => rw [pow_succ', Perm.mul_apply, splitRho1_fst, ihm]
      change Equiv.swap (Sum.inl b_u) (Sum.inr false) (ρ₁ ((ρ₁ ^ k) x)) = ρ₁ ((ρ₁ ^ k) x)
      exact Equiv.swap_apply_of_ne_of_ne
        (fun h ↦ hne (hfk.symm.trans (by rw [h]; exact hu)))
        (fun h ↦ hne (hfk.symm.trans (by rw [h]; rfl)))
  have hρ₂_sc_slit : ∀ x y : G.Dart ⊕ Bool, slitFst x = slitFst y → ρ₂.SameCycle x y := by
    intro x y hxy
    have hp : splitFst e x = splitFst e y := by rw [← hproj_slit x, ← hproj_slit y, hxy]
    by_cases hfx : splitFst e x = e.fst
    · have hfy : splitFst e y = e.fst := hp.symm.trans hfx
      have hsc_x : ρ₂.SameCycle x (Sum.inl b_u) ∨ ρ₂.SameCycle x (Sum.inr false) :=
        sameCycle_swap_mul_or_of_sameCycle (σ := ρ₁) (a := Sum.inl b_u) (b := Sum.inr false)
          (splitRho1_sameCycle_of_fst_eq M e x (Sum.inl b_u) (hfx.trans hu.symm))
      have hsc_y : ρ₂.SameCycle y (Sum.inl b_u) ∨ ρ₂.SameCycle y (Sum.inr false) :=
        sameCycle_swap_mul_or_of_sameCycle (σ := ρ₁) (a := Sum.inl b_u) (b := Sum.inr false)
          (splitRho1_sameCycle_of_fst_eq M e y (Sum.inl b_u) (hfy.trans hu.symm))
      dsimp only [slitFst] at hxy
      simp only [hfx, hfy, ↓reduceIte] at hxy
      by_cases hx : ρ₂.SameCycle x (Sum.inl b_u) <;> by_cases hy : ρ₂.SameCycle y (Sum.inl b_u)
      · exact hx.trans hy.symm
      · simp only [hx, hy, ↓reduceIte] at hxy; cases hxy
      · simp only [hx, hy, ↓reduceIte] at hxy; cases hxy
      · exact (hsc_x.resolve_left hx).trans (hsc_y.resolve_left hy).symm
    · exact hρ₂_other x y hp hfx
  -- Euler characteristic calculation for `ρ₂`, `α₁`, `φ₂`.
  have hbool : Nat.card Bool = 2 := by rw [Nat.card_eq_fintype_card, Fintype.card_bool]
  have hρ₁_orb : TauCeti.orbitCount ρ₁ = TauCeti.orbitCount M.rot := splitRho1_orbitCount M e
  have hρ₂_orb : TauCeti.orbitCount ρ₂ = TauCeti.orbitCount ρ₁ + 1 :=
    TauCeti.orbitCount_swap_mul_of_sameCycle Sum.inl_ne_inr hρ₁_sc_u
  have hα₁_orb : TauCeti.orbitCount α₁ + 1 = TauCeti.orbitCount G.dartSymmPerm + 2 := by
    have hnot : ¬ (G.dartSymmPerm.sumCongr (1 : Perm Bool)).SameCycle
        (Sum.inr false) (Sum.inr true) := by
      intro h; obtain ⟨k, hk⟩ := sameCycle_sumCongr_inr.mp h; simp at hk
    have h := TauCeti.orbitCount_swap_mul_add_one_of_not_sameCycle hnot
    rw [orbitCount_sumCongr, TauCeti.orbitCount_one, hbool] at h; exact h
  have hφ₁_orb : TauCeti.orbitCount φ₁ = TauCeti.orbitCount M.facePerm + 1 :=
    splitFace1_orbitCount M e
  have hφ₁_d2 : φ₁ (Sum.inr false) = Sum.inl e.symm := by
    rw [show φ₁ = splitRho1 M e * addEdgeSumSymm G from rfl, splitRho1_mul_symm]
    simp only [Perm.mul_apply]
    rw [Equiv.swap_apply_of_ne_of_ne (x := Sum.inr false) (by simp) (by simp)]
    simp only [Equiv.Perm.sumCongr_apply, Sum.map_inr, Perm.one_apply]
    rw [Equiv.swap_apply_of_ne_of_ne (x := Sum.inr false) (by simp) (by simp),
      Equiv.swap_apply_left]
  have hφ₁_d1' : φ₁ (Sum.inl e.symm) = Sum.inr false := by
    rw [show φ₁ = splitRho1 M e * addEdgeSumSymm G from rfl, splitRho1_mul_symm]
    simp only [Perm.mul_apply, Equiv.swap_apply_left, Equiv.Perm.sumCongr_apply, Sum.map_inr,
      Perm.one_apply, Equiv.swap_apply_right]
  have hφ₁_not_bu : ¬ φ₁.SameCycle (Sum.inl b_u) (Sum.inr false) := by
    intro h
    have hinv : ∀ k : ℕ, (φ₁ ^ k) (Sum.inr false) = Sum.inr false ∨
        (φ₁ ^ k) (Sum.inr false) = Sum.inl e.symm := by
      intro k; induction k with
      | zero => exact Or.inl rfl
      | succ k ih =>
        rw [pow_succ', Perm.mul_apply]
        rcases ih with h0 | h0 <;> rw [h0]
        · exact Or.inr hφ₁_d2
        · exact Or.inl hφ₁_d1'
    obtain ⟨n, hn⟩ := h.symm.exists_nat_pow_eq
    rcases hinv n with h0 | h0
    · exact Sum.inl_ne_inr (hn.symm.trans h0)
    · exact hbu_ne_es (Sum.inl.inj (hn.symm.trans h0))
  have hφ₂_eq : φ₂ = Equiv.swap (Sum.inl b_u) (Sum.inr false) * φ₁ := by
    simp [φ₂, ρ₂, splitRho2_def, φ₁, ρ₁, mul_assoc]
  have hφ₂_orb : TauCeti.orbitCount φ₂ + 1 = TauCeti.orbitCount φ₁ := by
    rw [hφ₂_eq]; exact TauCeti.orbitCount_swap_mul_add_one_of_not_sameCycle hφ₁_not_bu
  let M' : PlanarMap G' :=
    { rot := eDart.permCongr ρ₂
      rot_fst := fun d ↦ by
        obtain ⟨a, rfl⟩ := eDart.surjective d
        rw [Equiv.permCongr_apply, Equiv.symm_apply_apply]
        exact hslit_ρ₂ a
      sameCycle_of_fst_eq := fun d₁ d₂ hfst ↦ by
        obtain ⟨a₁, rfl⟩ := eDart.surjective d₁
        obtain ⟨a₂, rfl⟩ := eDart.surjective d₂
        obtain ⟨k, hk⟩ := hρ₂_sc_slit a₁ a₂ hfst
        refine ⟨k, ?_⟩
        have hz : (eDart.permCongr ρ₂) ^ k = eDart.permCongr (ρ₂ ^ k) :=
          (map_zpow eDart.permCongrHom ρ₂ k).symm
        rw [hz, Equiv.permCongr_apply, Equiv.symm_apply_apply, hk]
      euler_eq_two := by
        rw [← heDart_symm, ← Equiv.permCongr_mul, Equiv.orbitCount_permCongr,
          Equiv.orbitCount_permCongr, Equiv.orbitCount_permCongr, ← Nat.card_congr eDart,
          Nat.card_sum, hbool, TauCeti.orbitCount_mul_comm α₁ ρ₂]
        have hM := M.euler_eq_two
        rw [TauCeti.orbitCount_mul_comm G.dartSymmPerm M.rot] at hM
        change (TauCeti.orbitCount M.rot : ℤ) + TauCeti.orbitCount G.dartSymmPerm +
          TauCeti.orbitCount M.facePerm = (Nat.card G.Dart : ℤ) + 2 at hM
        rw [show ρ₂ * α₁ = φ₂ from rfl]
        omega }
  have hM'_fp : M'.facePerm = eDart.permCongr φ₂ := by
    rw [PlanarMap.facePerm_def]
    dsimp only [M']
    rw [← heDart_symm, ← Equiv.permCongr_mul]
  -- Explicit action of `φ₂` on every dart.
  have hφ₂_false : φ₂ (Sum.inr false) = Sum.inl e.symm := by
    rw [hφ₂_eq, Perm.mul_apply, hφ₁_d2]
    exact Equiv.swap_apply_of_ne_of_ne (fun h ↦ hbu_ne_es (Sum.inl.inj h).symm) Sum.inl_ne_inr
  have hφ₂_es : φ₂ (Sum.inl e.symm) = Sum.inl b_u := by
    rw [hφ₂_eq, Perm.mul_apply, hφ₁_d1', Equiv.swap_apply_right]
  have hφ₁_inl : ∀ d : G.Dart, d ≠ e.symm →
      φ₁ (Sum.inl d) = if M.facePerm d = e.symm then Sum.inr true else Sum.inl (M.facePerm d) := by
    intro d hde
    rw [show φ₁ = splitRho1 M e * addEdgeSumSymm G from rfl, splitRho1_mul_symm]
    simp only [Perm.mul_apply]
    rw [Equiv.swap_apply_of_ne_of_ne (fun h ↦ hde (Sum.inl.inj h)) Sum.inl_ne_inr]
    simp only [Equiv.Perm.sumCongr_apply, Sum.map_inl]
    split_ifs with hf
    · rw [hf, Equiv.swap_apply_left]
      exact Equiv.swap_apply_of_ne_of_ne (by simp) (by simp)
    · rw [Equiv.swap_apply_of_ne_of_ne (fun h ↦ hf (Sum.inl.inj h)) Sum.inl_ne_inr]
      exact Equiv.swap_apply_of_ne_of_ne Sum.inl_ne_inr (fun h ↦ hf (Sum.inl.inj h))
  have hφ₁_true : φ₁ (Sum.inr true) = Sum.inl (M.facePerm e.symm) := by
    rw [show φ₁ = splitRho1 M e * addEdgeSumSymm G from rfl, splitRho1_mul_symm]
    simp only [Perm.mul_apply, Equiv.swap_apply_right, Equiv.Perm.sumCongr_apply, Sum.map_inl]
    have hne_es : M.facePerm e.symm ≠ e.symm := fun h ↦ by
      have hf := congrArg (fun x : G.Dart ↦ x.fst) h
      rw [M.facePerm_fst] at hf; exact e.adj.ne hf
    rw [Equiv.swap_apply_of_ne_of_ne (fun h ↦ hne_es (Sum.inl.inj h)) Sum.inl_ne_inr]
    exact Equiv.swap_apply_of_ne_of_ne Sum.inl_ne_inr (fun h ↦ hne_es (Sum.inl.inj h))
  have hφ₂_true : φ₂ (Sum.inr true) = Sum.inl (M.facePerm e.symm) := by
    rw [hφ₂_eq, Perm.mul_apply, hφ₁_true]
    have hne_bu : M.facePerm e.symm ≠ b_u := fun h ↦
      hnot_es (M.sameFace_symm ⟨1, by simpa using h⟩)
    exact Equiv.swap_apply_of_ne_of_ne (fun h ↦ hne_bu (Sum.inl.inj h)) Sum.inl_ne_inr
  have hφ₂_inl : ∀ d : G.Dart, d ≠ e.symm →
      φ₂ (Sum.inl d) =
        if M.facePerm d = b_u then Sum.inr false
        else if M.facePerm d = e.symm then Sum.inr true
        else Sum.inl (M.facePerm d) := by
    intro d hde
    rw [hφ₂_eq, Perm.mul_apply, hφ₁_inl d hde]
    by_cases h1 : M.facePerm d = b_u
    · simp only [h1, hbu_ne_es, ↓reduceIte]
      exact Equiv.swap_apply_left _ _
    · by_cases h2 : M.facePerm d = e.symm
      · simp only [h2, hbu_ne_es.symm, ↓reduceIte]
        exact Equiv.swap_apply_of_ne_of_ne (fun h ↦ by cases h) (fun h ↦ by cases h)
      · simp only [h1, h2, ↓reduceIte]
        exact Equiv.swap_apply_of_ne_of_ne (fun h ↦ h1 (Sum.inl.inj h)) Sum.inl_ne_inr
  -- Check that `b_u'` and `e_in'` and `e_out'` form the exact outer cycle.
  let b_u' := eDart (Sum.inl b_u)
  let e_in' := eDart (Sum.inr false)
  let e_out' := eDart (Sum.inl e.symm)
  -- Characterize the `φ₂`-cycle of `Sum.inl b_u`.
  have hφ₂_outer_set : ∀ x : G.Dart ⊕ Bool, φ₂.SameCycle (Sum.inl b_u) x ↔
      x = Sum.inr false ∨ x = Sum.inl e.symm ∨ ∃ d : G.Dart, x = Sum.inl d ∧ M.SameFace b_u d := by
    let P : G.Dart ⊕ Bool → Prop := fun x ↦
      x = Sum.inr false ∨ x = Sum.inl e.symm ∨ ∃ d : G.Dart, x = Sum.inl d ∧ M.SameFace b_u d
    have hP_closed : ∀ x, P x → P (φ₂ x) := by
      intro x hx
      rcases hx with rfl | rfl | ⟨d, rfl, hd⟩
      · rw [hφ₂_false]; exact Or.inr (Or.inl rfl)
      · rw [hφ₂_es]; exact Or.inr (Or.inr ⟨b_u, rfl, M.sameFace_refl b_u⟩)
      · have hde : d ≠ e.symm := fun h ↦ hnot_es (h ▸ hd)
        rw [hφ₂_inl d hde]
        split_ifs with h1 h2
        · exact Or.inl rfl
        · exact (hnot_es (hd.trans ⟨1, by simpa using h2⟩)).elim
        · exact Or.inr (Or.inr ⟨M.facePerm d, rfl, hd.trans ⟨1, by simp⟩⟩)
    have hP_imp : ∀ x, φ₂.SameCycle (Sum.inl b_u) x → P x := by
      intro x hx
      obtain ⟨n, hn⟩ := hx.exists_nat_pow_eq
      rw [← hn]
      clear hx hn
      induction n with
      | zero => exact Or.inr (Or.inr ⟨b_u, rfl, M.sameFace_refl b_u⟩)
      | succ n ih => rw [pow_succ', Perm.mul_apply]; exact hP_closed _ ih
    have hP_rev : ∀ x, P x → φ₂.SameCycle (Sum.inl b_u) x := by
      intro x hx
      have hsc_es : φ₂.SameCycle (Sum.inl b_u) (Sum.inl e.symm) :=
        SameCycle.symm ⟨1, by simpa using hφ₂_es⟩
      have hsc_f : φ₂.SameCycle (Sum.inl b_u) (Sum.inr false) :=
        hsc_es.trans (SameCycle.symm ⟨1, by simpa using hφ₂_false⟩)
      rcases hx with rfl | rfl | ⟨d, rfl, hd⟩
      · exact hsc_f
      · exact hsc_es
      · obtain ⟨n, hn⟩ := hd.exists_nat_pow_eq
        -- Walk forward from `b_u` under `M.facePerm` until reaching `d`.
        suffices hwalk : ∀ k : ℕ, φ₂.SameCycle (Sum.inl b_u) (Sum.inl ((M.facePerm ^ k) b_u)) by
          rw [← hn]; exact hwalk n
        intro k
        induction k with
        | zero => exact SameCycle.refl _ _
        | succ k ih =>
          set dk := (M.facePerm ^ k) b_u
          have hdk_sf : M.SameFace b_u dk := ⟨(k : ℤ), by rw [zpow_natCast]⟩
          have hdk_ne : dk ≠ e.symm := fun h ↦ hnot_es (h ▸ hdk_sf)
          have hstep : φ₂ (Sum.inl dk) =
              if M.facePerm dk = b_u then Sum.inr false
              else Sum.inl (M.facePerm dk) := by
            rw [hφ₂_inl dk hdk_ne]
            have hne2 : M.facePerm dk ≠ e.symm := fun h ↦
              hnot_es (hdk_sf.trans ⟨1, by simpa using h⟩)
            simp only [hne2, ↓reduceIte]
          rw [pow_succ', Perm.mul_apply]
          by_cases hb : M.facePerm dk = b_u
          · rw [hb]
          · simp only [hb, ↓reduceIte] at hstep
            exact ih.trans ⟨1, by simpa using hstep⟩
    intro x; exact ⟨hP_imp x, hP_rev x⟩
  -- Non-outer darts map under `τ_inv` (`inr true ↔ inl e.symm`) identically to `M.facePerm`.
  let mapIn : G.Dart ⊕ Bool → G.Dart := fun
    | Sum.inl d => d
    | Sum.inr true => e.symm
    | Sum.inr false => e
  have hφ₂_inner_step : ∀ x : G.Dart ⊕ Bool, ¬ φ₂.SameCycle (Sum.inl b_u) x →
      ¬ M.SameFace (mapIn x) b_u ∧ mapIn (φ₂ x) = M.facePerm (mapIn x) := by
    intro x hnot
    have hnotP := (hφ₂_outer_set x).not.mp hnot
    push Not at hnotP
    rcases x with d | (_ | _)
    · have hde : d ≠ e.symm := fun h ↦ hnotP.2.1 (congrArg Sum.inl h)
      have hnsf : ¬ M.SameFace b_u d := fun h ↦ hnotP.2.2 d rfl h
      refine ⟨fun h ↦ hnsf h.symm, ?_⟩
      rw [hφ₂_inl d hde]
      have hnbu : M.facePerm d ≠ b_u := fun h ↦ hnsf (M.sameFace_symm ⟨1, by simpa using h⟩)
      simp only [hnbu, ↓reduceIte]
      split_ifs with h2
      · simp [mapIn, h2]
      · rfl
    · exact (hnotP.1 rfl).elim
    · refine ⟨fun h ↦ hnot_es h.symm, ?_⟩
      rw [hφ₂_true]
  have hφ₂_inner_pow : ∀ x : G.Dart ⊕ Bool, ¬ φ₂.SameCycle (Sum.inl b_u) x →
      ∀ k : ℕ, mapIn ((φ₂ ^ k) x) = (M.facePerm ^ k) (mapIn x) := by
    intro x hnot k
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [pow_succ', pow_succ', Perm.mul_apply, Perm.mul_apply]
      have hnotk : ¬ φ₂.SameCycle (Sum.inl b_u) ((φ₂ ^ k) x) := fun h ↦
        hnot (h.trans (SameCycle.symm ⟨(k : ℤ), by rw [zpow_natCast]⟩))
      exact (hφ₂_inner_step _ hnotk).2.trans (congrArg M.facePerm ih)
  -- Prove `2`-vertex-connectivity of `G'` (the clean 4-case proof!).
  have hconn' : G'.IsVertexConnected 2 := by
    rw [isVertexConnected_two_iff_card]
    have hcardV : 3 ≤ Fintype.card V := ((isVertexConnected_two_iff_card G).mp h2).1
    refine ⟨by rw [Fintype.card_option]; omega, fun z ↦ ?_⟩
    -- Helper: lift any edge `G.Adj a b` avoiding `u` directly to `G'.Adj (some a) (some b)`.
    have hlift_edge_ne : ∀ {a b : V}, a ≠ e.fst → b ≠ e.fst → G.Adj a b →
        G'.Adj (some a) (some b) := fun {a b} ha hb hab ↦ by
      let d : G.Dart := ⟨(a, b), hab⟩
      refine ⟨Sum.inl d, ?_, ?_⟩
      · simp [slitFst, hsplit_inl, d, ha]
      · change slitFst (Sum.inl d.symm) = some b
        simp [slitFst, hsplit_inl, d, hb]
    -- Helper: lift any edge `G.Adj a e.fst` to `some a` adj to `some e.fst` or `none`.
    have hlift_edge_u : ∀ {a : V}, G.Adj a e.fst →
        G'.Adj (some a) (some e.fst) ∨ G'.Adj (some a) none := fun {a} ha ↦ by
      let d : G.Dart := ⟨(a, e.fst), ha⟩
      have hfa : slitFst (Sum.inl d) = some a := by
        simp [slitFst, hsplit_inl, d, ha.ne]
      have hfu : slitFst (Sum.inl d.symm) = some e.fst ∨ slitFst (Sum.inl d.symm) = none := by
        have hsp : splitFst e (Sum.inl d.symm) = e.fst := rfl
        dsimp only [slitFst]
        rw [hsp]
        simp only [↓reduceIte]
        split_ifs <;> simp
      rcases hfu with h | h
      · exact Or.inl ⟨Sum.inl d, hfa, h⟩
      · exact Or.inr ⟨Sum.inl d, hfa, h⟩
    have hadj_uL_v : G'.Adj (some e.fst) (some e.snd) := ⟨Sum.inl e, hslit_e, hslit_es⟩
    have hadj_uR_v : G'.Adj none (some e.snd) := ⟨Sum.inr false, hslit_false, hslit_true⟩
    -- Helper: lift a `G`-walk avoiding `w` when `z = some w` and `w ≠ e.fst`.
    have hlift_some : ∀ (w : V) (hwu : w ≠ e.fst),
        (G'.induce ({some w}ᶜ : Set (Option V))).Reachable
          ⟨some e.fst, fun h ↦ hwu (Option.some.inj (Set.mem_singleton_iff.mp h)).symm⟩
          ⟨none, fun h ↦ by cases Set.mem_singleton_iff.mp h⟩ →
        (G'.induce ({some w}ᶜ : Set (Option V))).Connected := by
      intro w hwu hbridge
      have hGw := ((isVertexConnected_two_iff_card G).mp h2).2 w
      have hstep : ∀ {p0 p1 : ({w}ᶜ : Set V)} (q : (G.induce ({w}ᶜ : Set V)).Walk p0 p1)
          (x y : Option V) (hx : x ≠ some w) (hy : y ≠ some w), proj x = p0.1 → proj y = p1.1 →
          (G'.induce ({some w}ᶜ : Set (Option V))).Reachable ⟨x, hx⟩ ⟨y, hy⟩ := by
        intro p0 p1 q
        induction q with
        | nil =>
          intro x y hx hy hpx hpy
          have hp : proj x = proj y := hpx.trans hpy.symm
          rcases x with _ | x <;> rcases y with _ | y
          · rfl
          · simp only [proj] at hp; subst hp; exact hbridge.symm
          · simp only [proj] at hp; subst hp; exact hbridge
          · simp only [proj] at hp; subst hp; rfl
        | @cons p0 p2 p1 h02 rest ih =>
          intro x y hx hy hpx hpy
          have hp2w : p2.1 ≠ w := p2.2
          have hx2s : some p2.1 ≠ some w := fun h ↦ hp2w (Option.some.inj h)
          have h02G : G.Adj p0.1 p2.1 := h02
          have h1 : ∃ x2 : Option V, ∃ hx2 : x2 ≠ some w, proj x2 = p2.1 ∧
              (G'.induce ({some w}ᶜ : Set (Option V))).Reachable ⟨x, hx⟩ ⟨x2, hx2⟩ := by
            by_cases hp0u : p0.1 = e.fst
            · rcases hlift_edge_u (hp0u ▸ h02G.symm) with hadjL | hadjR
              · rcases x with _ | xv
                · exact ⟨some p2.1, hx2s, rfl, hbridge.symm.trans (Adj.reachable hadjL.symm)⟩
                · simp only [proj] at hpx
                  have hxe : xv = e.fst := hpx.trans hp0u
                  subst hxe
                  exact ⟨some p2.1, hx2s, rfl, Adj.reachable hadjL.symm⟩
              · rcases x with _ | xv
                · exact ⟨some p2.1, hx2s, rfl, Adj.reachable hadjR.symm⟩
                · simp only [proj] at hpx
                  have hxe : xv = e.fst := hpx.trans hp0u
                  subst hxe
                  exact ⟨some p2.1, hx2s, rfl, hbridge.trans (Adj.reachable hadjR.symm)⟩
            · have hx_eq : x = some p0.1 := by
                rcases x with _ | xv
                · exact (hp0u hpx.symm).elim
                · exact congrArg some hpx
              subst hx_eq
              by_cases hp2u : p2.1 = e.fst
              · rcases hlift_edge_u (hp2u ▸ h02G) with hadjL | hadjR
                · exact ⟨some e.fst, fun h ↦ hwu (Option.some.inj h).symm, hp2u.symm,
                    Adj.reachable hadjL⟩
                · exact ⟨none, by simp, hp2u.symm, Adj.reachable hadjR⟩
              · exact ⟨some p2.1, hx2s, rfl, Adj.reachable (hlift_edge_ne hp0u hp2u h02G)⟩
          obtain ⟨x2, hx2, hpx2, hr1⟩ := h1
          exact hr1.trans (ih x2 y hx2 hy hpx2 hpy)
      have : Nonempty ({some w}ᶜ : Set (Option V)) :=
        ⟨⟨none, fun h ↦ by cases Set.mem_singleton_iff.mp h⟩⟩
      refine ⟨fun ⟨a, ha⟩ ⟨b, hb⟩ ↦ ?_⟩
      have haw : proj a ≠ w := by
        rcases a with _ | a
        · exact hwu.symm
        · exact fun h ↦ ha (congrArg some h)
      have hbw : proj b ≠ w := by
        rcases b with _ | b
        · exact hwu.symm
        · exact fun h ↦ hb (congrArg some h)
      obtain ⟨p⟩ := hGw.preconnected ⟨proj a, haw⟩ ⟨proj b, hbw⟩
      exact hstep p a b ha hb rfl rfl
    rcases z with _ | w
    · -- Case 4: `z = none` (`u_R`). Every `some x` (`x ≠ u`) connects via `G - u`.
      have hGu := ((isVertexConnected_two_iff_card G).mp h2).2 e.fst
      have hreach_v : ∀ x : ({none}ᶜ : Set (Option V)),
          (G'.induce ({none}ᶜ : Set (Option V))).Reachable x ⟨some e.snd, by simp⟩ := by
        rintro ⟨_ | a, ha⟩
        · exact (ha rfl).elim
        · by_cases hau : a = e.fst
          · subst hau; exact Adj.reachable hadj_uL_v
          · obtain ⟨p⟩ := hGu.preconnected ⟨a, hau⟩ ⟨e.snd, e.adj.ne.symm⟩
            suffices h : ∀ {p0 p1 : ({e.fst}ᶜ : Set V)}
                (q : (G.induce ({e.fst}ᶜ : Set V)).Walk p0 p1),
                (G'.induce ({none}ᶜ : Set (Option V))).Reachable
                  ⟨some p0.1, by simp⟩ ⟨some p1.1, by simp⟩ from h p
            intro p0 p1 q
            induction q with
            | nil => rfl
            | @cons p0 p2 p1 h02 _ ih =>
              exact (Adj.reachable (show (G'.induce ({none}ᶜ : Set (Option V))).Adj
                ⟨some p0.1, by simp⟩ ⟨some p2.1, by simp⟩ from
                  hlift_edge_ne p0.2 p2.2 h02)).trans ih
      have : Nonempty ({none}ᶜ : Set (Option V)) := ⟨⟨some e.snd, by simp⟩⟩
      exact ⟨fun a b ↦ (hreach_v a).trans (hreach_v b).symm⟩
    · by_cases hwu : w = e.fst
      · -- Case 3: `z = some u` (`u_L`). Every `some x` (`x ≠ u`) connects via `G - u`.
        subst hwu
        have hGu := ((isVertexConnected_two_iff_card G).mp h2).2 e.fst
        have hreach_v : ∀ x : ({some e.fst}ᶜ : Set (Option V)),
            (G'.induce ({some e.fst}ᶜ : Set (Option V))).Reachable
              x ⟨some e.snd, fun h ↦ e.adj.ne (Option.some.inj h).symm⟩ := by
          rintro ⟨_ | a, ha⟩
          · exact Adj.reachable hadj_uR_v
          · have hau : a ≠ e.fst := fun h ↦ ha (congrArg some h)
            obtain ⟨p⟩ := hGu.preconnected ⟨a, hau⟩ ⟨e.snd, e.adj.ne.symm⟩
            suffices h : ∀ {p0 p1 : ({e.fst}ᶜ : Set V)}
                (q : (G.induce ({e.fst}ᶜ : Set V)).Walk p0 p1),
                (G'.induce ({some e.fst}ᶜ : Set (Option V))).Reachable
                  ⟨some p0.1, fun h ↦ p0.2 (Option.some.inj h)⟩
                  ⟨some p1.1, fun h ↦ p1.2 (Option.some.inj h)⟩ from h p
            intro p0 p1 q
            induction q with
            | nil => rfl
            | @cons p0 p2 p1 h02 _ ih =>
              exact (Adj.reachable (show (G'.induce ({some e.fst}ᶜ : Set (Option V))).Adj
                ⟨some p0.1, fun h ↦ p0.2 (Option.some.inj h)⟩
                ⟨some p2.1, fun h ↦ p2.2 (Option.some.inj h)⟩ from
                  hlift_edge_ne p0.2 p2.2 h02)).trans ih
        have : Nonempty ({some e.fst}ᶜ : Set (Option V)) :=
          ⟨⟨some e.snd, fun h ↦ e.adj.ne (Option.some.inj h).symm⟩⟩
        exact ⟨fun a b ↦ (hreach_v a).trans (hreach_v b).symm⟩
      · by_cases hwv : w = e.snd
        · -- Case 2: `z = some v`. Bridge `u_L` to `u_R` along the outer cycle (which avoids `v`!).
          subst hwv
          obtain ⟨m, hm3, hper, _, hc_inj, _, _⟩ := M.exists_faceCycle_enum h2 b_u
          have hwalk_out : ∀ k : ℕ, k ≤ m - 1 →
              (G'.induce ({some e.snd}ᶜ : Set (Option V))).Reachable
                ⟨some e.fst, fun h ↦ e.adj.ne (Option.some.inj h)⟩
                ⟨(eDart (Sum.inl ((M.facePerm ^ k) b_u))).fst, fun h ↦ by
                  have hp : proj (eDart (Sum.inl ((M.facePerm ^ k) b_u))).fst =
                      ((M.facePerm ^ k) b_u).fst := hproj_slit _
                  rw [h] at hp
                  exact hv ⟨(M.facePerm ^ k) b_u, ⟨(k : ℤ), by rw [zpow_natCast]⟩, hp.symm⟩⟩ := by
            intro k hk
            induction k with
            | zero =>
              have hfst : (eDart (Sum.inl b_u)).fst = some e.fst := hslit_bu
              have heq : (⟨some e.fst, fun h ↦ e.adj.ne (Option.some.inj h)⟩ :
                  ({some e.snd}ᶜ : Set (Option V))) =
                  ⟨(eDart (Sum.inl ((M.facePerm ^ 0) b_u))).fst,
                    by simp [hfst, e.adj.ne]⟩ := by
                apply Subtype.ext; simpa using hfst.symm
              rw [heq]
            | succ k ih =>
              set dk := (M.facePerm ^ k) b_u
              set dk1 := (M.facePerm ^ (k + 1)) b_u
              have hdk_sf : M.SameFace b_u dk := ⟨(k : ℤ), by rw [zpow_natCast]⟩
              have hdk_ne_es : dk ≠ e.symm := fun h ↦ hnot_es (h ▸ hdk_sf)
              have hfp_dk : M.facePerm dk = dk1 := by
                dsimp only [dk, dk1]; rw [pow_succ', Perm.mul_apply]
              have hdk1_ne_bu : dk1 ≠ b_u := fun h ↦ by
                have h0 := hc_inj (a₁ := ⟨k + 1, by omega⟩) (a₂ := ⟨0, by omega⟩)
                  (by simpa [dk1] using congrArg (fun x : G.Dart ↦ x.fst) h)
                have : k + 1 = 0 := congrArg Fin.val h0; omega
              have hdk1_ne_es : dk1 ≠ e.symm := fun h ↦
                hnot_es (h ▸ (hdk_sf.trans ⟨1, by simpa using hfp_dk⟩))
              have hstep_φ : φ₂ (Sum.inl dk) = Sum.inl dk1 := by
                rw [hφ₂_inl dk hdk_ne_es, hfp_dk]
                simp only [hdk1_ne_bu, hdk1_ne_es, ↓reduceIte]
              have hsnd : (eDart (Sum.inl dk)).snd = (eDart (Sum.inl dk1)).fst := by
                have h1 := M'.facePerm_fst (eDart (Sum.inl dk))
                rw [hM'_fp, Equiv.permCongr_apply, Equiv.symm_apply_apply, hstep_φ] at h1
                exact h1.symm
              have hadj_step : G'.Adj (eDart (Sum.inl dk)).fst (eDart (Sum.inl dk1)).fst := by
                rw [← hsnd]; exact (eDart (Sum.inl dk)).adj
              exact (ih (by omega)).trans (Adj.reachable hadj_step)
          -- Final edge `(M.facePerm ^ (m - 1)) b_u` ends at `none = u_R`!
          set dlast := (M.facePerm ^ (m - 1)) b_u
          have hfp_last : M.facePerm dlast = b_u := by
            rw [← Perm.mul_apply, ← pow_succ', show m - 1 + 1 = m by omega]; exact hper
          have hdlast_ne_es : dlast ≠ e.symm := fun h ↦
            hnot_es (h ▸ ⟨((m - 1 : ℕ) : ℤ), by rw [zpow_natCast]⟩)
          have hstep_last : φ₂ (Sum.inl dlast) = Sum.inr false := by
            rw [hφ₂_inl dlast hdlast_ne_es]
            simp only [hfp_last, ↓reduceIte]
          have hsnd_last : (eDart (Sum.inl dlast)).snd = none := by
            have h1 := M'.facePerm_fst (eDart (Sum.inl dlast))
            rw [hM'_fp, Equiv.permCongr_apply, Equiv.symm_apply_apply, hstep_last] at h1
            exact h1.symm.trans hslit_false
          have hbridge : (G'.induce ({some e.snd}ᶜ : Set (Option V))).Reachable
              ⟨some e.fst, fun h ↦ e.adj.ne (Option.some.inj h)⟩
              ⟨none, fun h ↦ by cases Set.mem_singleton_iff.mp h⟩ :=
            (hwalk_out (m - 1) le_rfl).trans (Adj.reachable (by
              change G'.Adj (eDart (Sum.inl dlast)).fst none
              rw [← hsnd_last]; exact (eDart (Sum.inl dlast)).adj))
          exact hlift_some e.snd e.adj.ne.symm hbridge
        · -- Case 1: `z = some w` (`w ≠ u, w ≠ v`). Bridge `u_L — v — u_R`!
          have hv_ne : some e.snd ≠ some w := fun h ↦ hwv (Option.some.inj h).symm
          have hbridge : (G'.induce ({some w}ᶜ : Set (Option V))).Reachable
              ⟨some e.fst, fun h ↦ hwu (Option.some.inj h).symm⟩
              ⟨none, fun h ↦ by cases Set.mem_singleton_iff.mp h⟩ :=
            (Adj.reachable (show (G'.induce ({some w}ᶜ : Set (Option V))).Adj
              ⟨some e.fst, fun h ↦ hwu (Option.some.inj h).symm⟩
              ⟨some e.snd, hv_ne⟩ from hadj_uL_v)).trans
              (Adj.reachable hadj_uR_v.symm)
          exact hlift_some w hwu hbridge
  have hsf_iff : ∀ a : G.Dart ⊕ Bool,
      M'.SameFace b_u' (eDart a) ↔ φ₂.SameCycle (Sum.inl b_u) a := fun a ↦ by
    constructor
    · rintro ⟨k, hk⟩
      refine ⟨k, eDart.injective ?_⟩
      have hz : (eDart.permCongr φ₂) ^ k = eDart.permCongr (φ₂ ^ k) :=
        (map_zpow eDart.permCongrHom φ₂ k).symm
      rw [hM'_fp, hz, Equiv.permCongr_apply, Equiv.symm_apply_apply] at hk
      exact hk
    · rintro ⟨k, hk⟩
      refine ⟨k, ?_⟩
      have hz : (eDart.permCongr φ₂) ^ k = eDart.permCongr (φ₂ ^ k) :=
        (map_zpow eDart.permCongrHom φ₂ k).symm
      rw [hM'_fp, hz, Equiv.permCongr_apply, Equiv.symm_apply_apply, hk]
  have hinnerDart_card :
      Nat.card { d' : G'.Dart // ¬ M'.SameFace b_u' d' } =
        Nat.card { d : G.Dart // ¬ M.SameFace b_u d } := by
    refine Nat.card_congr
      { toFun := fun ⟨d', hd'⟩ ↦
          ⟨mapIn (eDart.symm d'), fun h ↦ by
            have hnot : ¬ φ₂.SameCycle (Sum.inl b_u) (eDart.symm d') := fun hsc ↦
              hd' (by simpa using (hsf_iff (eDart.symm d')).mpr hsc)
            exact (hφ₂_inner_step (eDart.symm d') hnot).1 h.symm⟩
        invFun := fun ⟨d, hd⟩ ↦
          ⟨eDart (if d = e.symm then Sum.inr true else Sum.inl d), fun h ↦ by
            have hsc := (hsf_iff _).mp h
            split_ifs at hsc with hde
            · rcases (hφ₂_outer_set (Sum.inr true)).mp hsc with h1 | h2 | ⟨_, h3, _⟩
              · cases h1
              · cases h2
              · cases h3
            · rcases (hφ₂_outer_set (Sum.inl d)).mp hsc with h1 | h2 | ⟨d0, h3, hd0⟩
              · cases h1
              · exact hde (Sum.inl.inj h2)
              · exact hd ((Sum.inl.inj h3) ▸ hd0)⟩
        left_inv := fun ⟨d', hd'⟩ ↦ by
          apply Subtype.ext
          dsimp only
          have hnot : ¬ φ₂.SameCycle (Sum.inl b_u) (eDart.symm d') := fun hsc ↦
            hd' (by simpa using (hsf_iff (eDart.symm d')).mpr hsc)
          have hnotP := (hφ₂_outer_set (eDart.symm d')).not.mp hnot
          push Not at hnotP
          cases h : eDart.symm d' with
          | inl d =>
            have hde : d ≠ e.symm := fun heq ↦ hnotP.2.1 (h.trans (congrArg Sum.inl heq))
            simp only [mapIn, hde, ↓reduceIte]
            rw [← h, Equiv.apply_symm_apply]
          | inr b =>
            cases b with
            | false => exact (hnotP.1 h).elim
            | true =>
              simp only [mapIn, ↓reduceIte]
              rw [← h, Equiv.apply_symm_apply]
        right_inv := fun ⟨d, hd⟩ ↦ by
          apply Subtype.ext
          dsimp only
          rw [Equiv.symm_apply_apply]
          split_ifs with hde
          · exact hde.symm
          · rfl }
  -- Assemble `SlitOuterEdge`.
  refine ⟨{
    G' := G'
    M' := M'
    b_u' := b_u'
    e_in' := e_in'
    e_out' := e_out'
    proj := proj
    proj_some := fun _ ↦ rfl
    proj_none := rfl
    proj_adj := fun _ _ ⟨a, ha1, ha2⟩ ↦ by
      rw [← ha1, ← ha2, hproj_slit, hproj_slit]; exact hα₁_splitFst a
    conn' := hconn'
    b_u'_fst := hslit_bu
    b_u'_snd := by
      change slitFst (Sum.inl b_u.symm) = some b_u.snd
      have hne : b_u.snd ≠ e.fst := hu ▸ b_u.adj.ne.symm
      simp [slitFst, hsplit_inl, hne]
    e_in'_fst := hslit_false
    e_in'_snd := hslit_true
    e_out'_fst := hslit_es
    e_out'_snd := hslit_e
    facePerm_e_in' := by
      rw [hM'_fp, Equiv.permCongr_apply, Equiv.symm_apply_apply, hφ₂_false]
    facePerm_e_out' := by
      rw [hM'_fp, Equiv.permCongr_apply, Equiv.symm_apply_apply, hφ₂_es]
    onOuter_iff := fun x ↦ by
      constructor
      · rintro ⟨d', hsf, rfl⟩
        obtain ⟨a, rfl⟩ := eDart.surjective d'
        have hsc : φ₂.SameCycle (Sum.inl b_u) a := by
          obtain ⟨k, hk⟩ := hsf
          refine ⟨k, eDart.injective ?_⟩
          have hz : (eDart.permCongr φ₂) ^ k = eDart.permCongr (φ₂ ^ k) :=
            (map_zpow eDart.permCongrHom φ₂ k).symm
          rw [hM'_fp, hz, Equiv.permCongr_apply, Equiv.symm_apply_apply] at hk
          exact hk
        rcases (hφ₂_outer_set a).mp hsc with rfl | rfl | ⟨d, rfl, hd⟩
        · exact Or.inl hslit_false
        · exact Or.inr (Or.inl hslit_es)
        · by_cases hdu : d.fst = e.fst
          · have hfst_d : (eDart (Sum.inl d)).fst =
                if ρ₂.SameCycle (Sum.inl d) (Sum.inl b_u) then some e.fst else none := by
              change slitFst (Sum.inl d) = _
              simp [slitFst, hsplit_inl, hdu]
            rw [hfst_d]
            split_ifs
            · exact Or.inr (Or.inr ⟨e.fst, rfl, ⟨d, hd, hdu⟩⟩)
            · exact Or.inl rfl
          · exact Or.inr (Or.inr ⟨d.fst,
              by change slitFst (Sum.inl d) = _; simp [slitFst, hsplit_inl, hdu], ⟨d, hd, rfl⟩⟩)
      · rintro (rfl | rfl | ⟨w, rfl, ⟨d, hd, rfl⟩⟩)
        · refine ⟨e_in', ?_, hslit_false⟩
          have hsc := (hφ₂_outer_set (Sum.inr false)).mpr (Or.inl rfl)
          obtain ⟨k, hk⟩ := hsc
          refine ⟨k, ?_⟩
          have hz : (eDart.permCongr φ₂) ^ k = eDart.permCongr (φ₂ ^ k) :=
            (map_zpow eDart.permCongrHom φ₂ k).symm
          rw [hM'_fp, hz, Equiv.permCongr_apply, Equiv.symm_apply_apply, hk]
        · refine ⟨e_out', ?_, hslit_es⟩
          have hsc := (hφ₂_outer_set (Sum.inl e.symm)).mpr (Or.inr (Or.inl rfl))
          obtain ⟨k, hk⟩ := hsc
          refine ⟨k, ?_⟩
          have hz : (eDart.permCongr φ₂) ^ k = eDart.permCongr (φ₂ ^ k) :=
            (map_zpow eDart.permCongrHom φ₂ k).symm
          rw [hM'_fp, hz, Equiv.permCongr_apply, Equiv.symm_apply_apply, hk]
        · by_cases hdu : d.fst = e.fst
          · rw [hdu]; exact ⟨b_u', M'.sameFace_refl b_u', hslit_bu⟩
          · refine ⟨eDart (Sum.inl d), ?_,
              by change slitFst (Sum.inl d) = _; simp [slitFst, hsplit_inl, hdu]⟩
            have hsc := (hφ₂_outer_set (Sum.inl d)).mpr (Or.inr (Or.inr ⟨d, rfl, hd⟩))
            obtain ⟨k, hk⟩ := hsc
            refine ⟨k, ?_⟩
            have hz : (eDart.permCongr φ₂) ^ k = eDart.permCongr (φ₂ ^ k) :=
              (map_zpow eDart.permCongrHom φ₂ k).symm
            rw [hM'_fp, hz, Equiv.permCongr_apply, Equiv.symm_apply_apply, hk]
    adj_of_ne_u := fun w hwu z hadj ↦ by
      let d : G.Dart := ⟨(w, z), hadj⟩
      refine ⟨slitFst (Sum.inl d.symm), hproj_slit _, ⟨Sum.inl d, ?_, rfl⟩⟩
      simp [slitFst, hsplit_inl, d, hwu]
    nearTri := fun htri d' hnot' ↦ by
      obtain ⟨a, rfl⟩ := eDart.surjective d'
      have hnot_φ : ¬ φ₂.SameCycle (Sum.inl b_u) a := fun h ↦
        hnot' ((hsf_iff a).mpr h).symm
      have h3m := htri (mapIn a) (hφ₂_inner_step a hnot_φ).1
      have hmap3 := hφ₂_inner_pow a hnot_φ 3
      rw [h3m] at hmap3
      have hnot3 : ¬ φ₂.SameCycle (Sum.inl b_u) ((φ₂ ^ 3) a) := fun h ↦
        hnot_φ (h.trans (SameCycle.symm ⟨3, by simp⟩))
      have ha3 : (φ₂ ^ 3) a = a := by
        have hP1 := (hφ₂_outer_set a).not.mp hnot_φ
        have hP2 := (hφ₂_outer_set ((φ₂ ^ 3) a)).not.mp hnot3
        push Not at hP1 hP2
        rcases a with d | (_ | _) <;> rcases h3 : (φ₂ ^ 3) _ with d2 | (_ | _)
        · rw [h3] at hmap3; exact congrArg Sum.inl hmap3
        · rw [h3] at hP2; exact (hP2.1 rfl).elim
        · rw [h3] at hmap3; simp only [mapIn] at hmap3
          exact (hP1.2.1 (congrArg Sum.inl hmap3.symm)).elim
        · exact (hP1.1 rfl).elim
        · exact (hP1.1 rfl).elim
        · exact (hP1.1 rfl).elim
        · rw [h3] at hmap3 hP2; simp only [mapIn] at hmap3
          exact (hP2.2.1 (congrArg Sum.inl hmap3)).elim
        · rw [h3] at hP2; exact (hP2.1 rfl).elim
        · rfl
      have hz : (eDart.permCongr φ₂) ^ 3 = eDart.permCongr (φ₂ ^ 3) :=
        (map_zpow eDart.permCongrHom φ₂ 3).symm
      rw [hM'_fp, hz, Equiv.permCongr_apply, Equiv.symm_apply_apply, ha3]
    innerDart_card := hinnerDart_card
    outer_step_proj := fun d' hsf hne1 hne2 ↦ by
      obtain ⟨a, rfl⟩ := eDart.surjective d'
      have hsc : φ₂.SameCycle (Sum.inl b_u) a := (hsf_iff a).mp hsf
      rcases (hφ₂_outer_set a).mp hsc with rfl | rfl | ⟨d, rfl, hd⟩
      · exact (hne1 rfl).elim
      · exact (hne2 rfl).elim
      · have hde : d ≠ e.symm := fun h ↦ hnot_es (h ▸ hd)
        have hne_es : M.facePerm d ≠ e.symm := fun h ↦
          hnot_es (hd.trans ⟨1, by simpa using h⟩)
        refine ⟨d, hd, hproj_slit (Sum.inl d), hproj_slit (Sum.inl d.symm), fun hbu ↦ ?_,
          fun hnbu ↦ ?_⟩
        · rw [hM'_fp, Equiv.permCongr_apply, Equiv.symm_apply_apply, hφ₂_inl d hde]
          simp only [hbu, ↓reduceIte]
          rfl
        · rw [hM'_fp, Equiv.permCongr_apply, Equiv.symm_apply_apply, hφ₂_inl d hde]
          simp only [hnbu, hne_es, ↓reduceIte]
          refine ⟨fun h ↦ Sum.inl_ne_inr (eDart.injective h),
            fun h ↦ hne_es (Sum.inl.inj (eDart.injective h)),
            hproj_slit (Sum.inl (M.facePerm d)),
            hproj_slit (Sum.inl (M.facePerm d).symm)⟩
    inner_lift := fun d hnd ↦ by
      have hproj_map : ∀ x : G.Dart ⊕ Bool,
          proj (eDart x).fst = (mapIn x).fst ∧ proj (eDart x).snd = (mapIn x).snd := by
        rintro (d0 | (_ | _))
        · exact ⟨hproj_slit (Sum.inl d0), hproj_slit (Sum.inl d0.symm)⟩
        · exact ⟨hproj_slit (Sum.inr false), hproj_slit (Sum.inr true)⟩
        · exact ⟨hproj_slit (Sum.inr true), hproj_slit (Sum.inr false)⟩
      let a : G.Dart ⊕ Bool := if d = e.symm then Sum.inr true else Sum.inl d
      have hmap_a : mapIn a = d := by
        dsimp only [a]; split_ifs with hde
        · exact hde.symm
        · rfl
      have hnot_a : ¬ φ₂.SameCycle (Sum.inl b_u) a := by
        intro hsc
        dsimp only [a] at hsc
        split_ifs at hsc with hde
        · rcases (hφ₂_outer_set (Sum.inr true)).mp hsc with h1 | h2 | ⟨_, h3, _⟩
          · cases h1
          · cases h2
          · cases h3
        · rcases (hφ₂_outer_set (Sum.inl d)).mp hsc with h1 | h2 | ⟨d0, h3, hd0⟩
          · cases h1
          · exact hde (Sum.inl.inj h2)
          · exact hnd ((Sum.inl.inj h3) ▸ hd0)
      refine ⟨eDart a, fun h ↦ hnot_a ((hsf_iff a).mp h), fun n ↦ ?_⟩
      have hpow : (M'.facePerm ^ n) (eDart a) = eDart ((φ₂ ^ n) a) := by
        have hz : (eDart.permCongr φ₂) ^ n = eDart.permCongr (φ₂ ^ n) :=
          (map_pow eDart.permCongrHom φ₂ n).symm
        rw [hM'_fp, hz, Equiv.permCongr_apply, Equiv.symm_apply_apply]
      rw [hpow, ← hmap_a, ← hφ₂_inner_pow a hnot_a n]
      exact hproj_map ((φ₂ ^ n) a)
    inner_step_proj := fun d' hnd' ↦ by
      have hproj_map : ∀ x : G.Dart ⊕ Bool,
          proj (eDart x).fst = (mapIn x).fst ∧ proj (eDart x).snd = (mapIn x).snd := by
        rintro (d0 | (_ | _))
        · exact ⟨hproj_slit (Sum.inl d0), hproj_slit (Sum.inl d0.symm)⟩
        · exact ⟨hproj_slit (Sum.inr false), hproj_slit (Sum.inr true)⟩
        · exact ⟨hproj_slit (Sum.inr true), hproj_slit (Sum.inr false)⟩
      obtain ⟨a, rfl⟩ := eDart.surjective d'
      have hnot_a : ¬ φ₂.SameCycle (Sum.inl b_u) a := fun h ↦ hnd' ((hsf_iff a).mpr h)
      have ⟨hns, hstep⟩ := hφ₂_inner_step a hnot_a
      have hfp : M'.facePerm (eDart a) = eDart (φ₂ a) := by
        rw [hM'_fp, Equiv.permCongr_apply, Equiv.symm_apply_apply]
      refine ⟨mapIn a, fun h ↦ hns h.symm, (hproj_map a).1, (hproj_map a).2, ?_, ?_⟩
      · rw [hfp, ← hstep]; exact (hproj_map (φ₂ a)).1
      · rw [hfp, ← hstep]; exact (hproj_map (φ₂ a)).2
  }⟩

end SlitOuterEdge

end Papers.arxiv_2106_08003

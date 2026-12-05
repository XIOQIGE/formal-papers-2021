module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: R. Inkulu, A. Singh, "Vertex Fault-Tolerant
   Spanners for Weighted Points in Polygonal Domains", arXiv:2103.05931,
   https://arxiv.org/abs/2103.05931. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.GroupTheory.GeometricGroupTheory.GraphMinor
public import PaperLib.Topology.JordanCurve.PlanarGraph.Basic

import Mathlib.Analysis.Real.Sqrt
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Nat.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import PaperLib.Combinatorics.StructuralDecomposition.ThomassenPlanarMap
import Papers.arxiv_2103_05931.PlanarCotree
import Papers.arxiv_2103_05931.PlanarTriangulation

/-!
# Theorem 2 (`thm4`): Weighted Planar Separator Theorem

This module proves **Theorem 2** (`\label{thm4}`, `main.tex` lines 447–453; Lipton–Tarjan 1979 /
Alon–Seymour–Thomas 1994) unconditionally under standard Lean axioms (zero megatheorems) by
combining BFS layering, connected-prefix contraction (preserving Wagner planarity),
`exists_planarMap_triangulation`, `cotree_dual_tree_separator`, and
`exists_balanced_subset_two_thirds`.
-/

public section

open scoped BigOperators

namespace Papers.arxiv_2103_05931

open SimpleGraph

/-! ### 1. Balanced 2-Bin Component Grouping -/

section BalancedGrouping

/-- Elementary 2-bin grouping lemma: if `S` is a finite set of weights summing to at most `W`
with `0 ≤ W` and every element at most `(1 / 2) * W`, then `S` partitions into `A ⊆ S` and
`S \ A` each of total weight at most `(2 / 3) * W`. -/
theorem exists_balanced_subset_two_thirds {α : Type*} [DecidableEq α]
    (S : Finset α) (f : α → ℝ) {W : ℝ} (hW : 0 ≤ W)
    (hsum : ∑ a ∈ S, f a ≤ W) (hmax : ∀ a ∈ S, f a ≤ (1 / 2 : ℝ) * W) :
    ∃ A ⊆ S, ∑ a ∈ A, f a ≤ (2 / 3 : ℝ) * W ∧ ∑ a ∈ S \ A, f a ≤ (2 / 3 : ℝ) * W := by
  by_cases hbig : ∃ a₀ ∈ S, (1 / 3 : ℝ) * W ≤ f a₀
  · obtain ⟨a₀, ha₀S, ha₀_ge⟩ := hbig
    refine ⟨{a₀}, Finset.singleton_subset_iff.mpr ha₀S, ?_, ?_⟩
    · rw [Finset.sum_singleton]
      linarith [hmax a₀ ha₀S]
    · have hsplit := Finset.sum_sdiff (Finset.singleton_subset_iff.mpr ha₀S) (f := f)
      rw [Finset.sum_singleton] at hsplit
      linarith
  · push Not at hbig
    have hind : ∀ T : Finset α, T ⊆ S →
        (∑ a ∈ T, f a < (1 / 3 : ℝ) * W) ∨
        ∃ A ⊆ T, (1 / 3 : ℝ) * W ≤ ∑ a ∈ A, f a ∧ ∑ a ∈ A, f a ≤ (2 / 3 : ℝ) * W := by
      intro T
      induction T using Finset.induction_on with
      | empty =>
        intro _
        by_cases hW0 : W = 0
        · right; refine ⟨∅, Finset.Subset.refl _, ?_, ?_⟩ <;> simp [hW0]
        · left
          have hWpos : 0 < W := lt_of_le_of_ne hW (Ne.symm hW0)
          simp; linarith
      | @insert x T hx ih =>
        intro hsub
        have hxS : x ∈ S := hsub (Finset.mem_insert_self x T)
        have hTsub : T ⊆ S := (Finset.subset_insert x T).trans hsub
        rcases ih hTsub with hsmall | ⟨A, hAT, hlo, hhi⟩
        · have hsum_ins : ∑ a ∈ insert x T, f a = f x + ∑ a ∈ T, f a := Finset.sum_insert hx
          have hfx := hbig x hxS
          by_cases hge : (1 / 3 : ℝ) * W ≤ ∑ a ∈ insert x T, f a
          · right
            exact ⟨insert x T, Finset.Subset.refl _, hge, by linarith⟩
          · left; exact not_le.mp hge
        · right
          exact ⟨A, hAT.trans (Finset.subset_insert x T), hlo, hhi⟩
    rcases hind S (Finset.Subset.refl S) with hsmall | ⟨A, hAS, hlo, hhi⟩
    · refine ⟨S, Finset.Subset.refl S, by linarith, ?_⟩
      simp; linarith
    · refine ⟨A, hAS, hhi, ?_⟩
      have hsplit := Finset.sum_sdiff hAS (f := f)
      linarith

/-- Given a separator `R : Finset V` such that every connected component of `G.induce Rᶜ` has
total weight at most `(1 / 2) * ∑ v, w v`, group the components into disjoint sets `P, Q` with no
crossing edge of `G` and each of weight at most `(2 / 3) * ∑ v, w v`. -/
private lemma partition_from_half_separator {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (w : V → ℝ) (hw : ∀ v : V, 0 ≤ w v) (R : Finset V)
    (hR : ∀ (C : (G.induce ((R : Set V)ᶜ)).ConnectedComponent) (S : Finset V),
      (∀ v : V, v ∈ S ↔ ∃ hv : v ∉ R,
        (G.induce ((R : Set V)ᶜ)).connectedComponentMk ⟨v, hv⟩ = C) →
      ∑ v ∈ S, w v ≤ (1 / 2 : ℝ) * ∑ v : V, w v) :
    ∃ P Q : Finset V,
      Disjoint P Q ∧ Disjoint P R ∧ Disjoint Q R ∧
      P ∪ Q ∪ R = Finset.univ ∧
      (∀ u ∈ P, ∀ v ∈ Q, ¬ G.Adj u v) ∧
      ∑ v ∈ P, w v ≤ (2 / 3 : ℝ) * ∑ v : V, w v ∧
      ∑ v ∈ Q, w v ≤ (2 / 3 : ℝ) * ∑ v : V, w v := by
  classical
  let G' := G.induce ((R : Set V)ᶜ)
  have _ : Fintype G'.ConnectedComponent := Fintype.ofFinite _
  let compFinset (C : G'.ConnectedComponent) : Finset V :=
    Finset.univ.filter (fun v ↦ ∃ hv : v ∉ R, G'.connectedComponentMk ⟨v, hv⟩ = C)
  have hcomp_disj : Set.PairwiseDisjoint (↑(Finset.univ : Finset G'.ConnectedComponent))
      compFinset := by
    intro C₁ _ C₂ _ hne
    change Disjoint (compFinset C₁) (compFinset C₂)
    rw [Finset.disjoint_left]
    intro v hv1 hv2
    obtain ⟨_, _, hmk1⟩ := Finset.mem_filter.mp hv1
    obtain ⟨_, _, hmk2⟩ := Finset.mem_filter.mp hv2
    exact hne (hmk1.symm.trans hmk2)
  have hcomp_union : (Finset.univ : Finset G'.ConnectedComponent).biUnion compFinset =
      Finset.univ \ R := by
    ext v
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_sdiff,
      compFinset, Finset.mem_filter]
    constructor
    · rintro ⟨_, hv, _⟩; exact hv
    · intro hv; exact ⟨G'.connectedComponentMk ⟨v, hv⟩, hv, rfl⟩
  set W : ℝ := ∑ v : V, w v
  have hW_nn : 0 ≤ W := Finset.sum_nonneg fun v _ ↦ hw v
  let cw : G'.ConnectedComponent → ℝ := fun C ↦ ∑ v ∈ compFinset C, w v
  have hcw_max : ∀ C ∈ (Finset.univ : Finset G'.ConnectedComponent), cw C ≤ (1 / 2 : ℝ) * W :=
    fun C _ ↦ hR C (compFinset C) (fun v ↦ by simp [compFinset, G'])
  have hcw_sum : ∑ C : G'.ConnectedComponent, cw C ≤ W := by
    have h1 : ∑ C : G'.ConnectedComponent, cw C = ∑ v ∈ Finset.univ \ R, w v := by
      rw [← hcomp_union, Finset.sum_biUnion hcomp_disj]
    rw [h1]
    exact Finset.sum_le_univ_sum_of_nonneg hw
  obtain ⟨𝒞₁, _, h𝒞₁_le, h𝒞₂_le⟩ :=
    exists_balanced_subset_two_thirds Finset.univ cw hW_nn hcw_sum hcw_max
  let 𝒞₂ : Finset G'.ConnectedComponent := Finset.univ \ 𝒞₁
  let P : Finset V := 𝒞₁.biUnion compFinset
  let Q : Finset V := 𝒞₂.biUnion compFinset
  have hP_sub : P ⊆ Finset.univ \ R := by
    rw [← hcomp_union]
    exact Finset.biUnion_subset_biUnion_of_subset_left compFinset (Finset.subset_univ 𝒞₁)
  have hQ_sub : Q ⊆ Finset.univ \ R := by
    rw [← hcomp_union]
    exact Finset.biUnion_subset_biUnion_of_subset_left compFinset (Finset.subset_univ 𝒞₂)
  have hdisj_PQ : Disjoint P Q := by
    rw [Finset.disjoint_left]
    intro v hvP hvQ
    obtain ⟨C₁, hC₁, hv1⟩ := Finset.mem_biUnion.mp hvP
    obtain ⟨C₂, hC₂, hv2⟩ := Finset.mem_biUnion.mp hvQ
    have hC_eq : C₁ = C₂ := by
      by_contra hne
      exact Finset.disjoint_left.mp (hcomp_disj (Finset.mem_univ C₁) (Finset.mem_univ C₂) hne)
        hv1 hv2
    subst hC_eq
    exact (Finset.mem_sdiff.mp hC₂).2 hC₁
  have hdisj_PR : Disjoint P R := Finset.disjoint_of_subset_left hP_sub disjoint_sdiff_self_left
  have hdisj_QR : Disjoint Q R := Finset.disjoint_of_subset_left hQ_sub disjoint_sdiff_self_left
  have hunion_all : P ∪ Q ∪ R = Finset.univ := by
    have hPQ : P ∪ Q = Finset.univ \ R := by
      dsimp only [P, Q, 𝒞₂]
      rw [← Finset.union_biUnion, Finset.union_sdiff_of_subset (Finset.subset_univ 𝒞₁),
        hcomp_union]
    rw [hPQ, Finset.sdiff_union_of_subset (Finset.subset_univ R)]
  have hno_edge : ∀ u ∈ P, ∀ v ∈ Q, ¬ G.Adj u v := by
    intro u huP v hvQ hadj
    obtain ⟨C₁, hC₁, hu1⟩ := Finset.mem_biUnion.mp huP
    obtain ⟨C₂, hC₂, hv2⟩ := Finset.mem_biUnion.mp hvQ
    obtain ⟨_, huR, hmk1⟩ := Finset.mem_filter.mp hu1
    obtain ⟨_, hvR, hmk2⟩ := Finset.mem_filter.mp hv2
    have hadj' : G'.Adj ⟨u, huR⟩ ⟨v, hvR⟩ := hadj
    have hsame : G'.connectedComponentMk ⟨u, huR⟩ = G'.connectedComponentMk ⟨v, hvR⟩ :=
      ConnectedComponent.eq.mpr hadj'.reachable
    have hC_eq : C₁ = C₂ := hmk1.symm.trans (hsame.trans hmk2)
    subst hC_eq
    exact (Finset.mem_sdiff.mp hC₂).2 hC₁
  have hwP : ∑ v ∈ P, w v ≤ (2 / 3 : ℝ) * W := by
    rw [Finset.sum_biUnion (hcomp_disj.subset (Finset.subset_univ 𝒞₁))]
    exact h𝒞₁_le
  have hwQ : ∑ v ∈ Q, w v ≤ (2 / 3 : ℝ) * W := by
    rw [Finset.sum_biUnion (hcomp_disj.subset (Finset.subset_univ 𝒞₂))]
    exact h𝒞₂_le
  exact ⟨P, Q, hdisj_PQ, hdisj_PR, hdisj_QR, hunion_all, hno_edge, hwP, hwQ⟩

end BalancedGrouping

/-! ### 2. BFS Layering and Theorem 2 (`thm4`) -/

section Theorem2

/-- BFS distance from root `r` inside a connected graph `G`. -/
private noncomputable def bfsDist {U : Type*} (G : SimpleGraph U)
    (hconn : G.Connected) (r v : U) : ℕ := by
  classical
  exact Nat.find (show ∃ d : ℕ, ∃ p : G.Walk r v, p.length = d from
    let ⟨p⟩ := hconn r v; ⟨p.length, p, rfl⟩)

private lemma bfsDist_spec {U : Type*} {G : SimpleGraph U}
    (hconn : G.Connected) (r v : U) :
    ∃ p : G.Walk r v, p.length = bfsDist G hconn r v := by
  classical
  exact Nat.find_spec (show ∃ d : ℕ, ∃ p : G.Walk r v, p.length = d from
    let ⟨p⟩ := hconn r v; ⟨p.length, p, rfl⟩)

private lemma bfsDist_le_length {U : Type*} {G : SimpleGraph U}
    (hconn : G.Connected) {r v : U} (p : G.Walk r v) :
    bfsDist G hconn r v ≤ p.length := by
  classical
  exact Nat.find_min' (show ∃ d : ℕ, ∃ q : G.Walk r v, q.length = d from
    let ⟨q⟩ := hconn r v; ⟨q.length, q, rfl⟩) ⟨p, rfl⟩

private lemma bfsDist_self {U : Type*} {G : SimpleGraph U}
    (hconn : G.Connected) (r : U) : bfsDist G hconn r r = 0 :=
  Nat.eq_zero_of_le_zero (bfsDist_le_length hconn Walk.nil)

private lemma bfsDist_lt_card {U : Type*} [Fintype U] {G : SimpleGraph U}
    (hconn : G.Connected) (r v : U) : bfsDist G hconn r v < Fintype.card U := by
  obtain ⟨p, hp⟩ := hconn.exists_isPath r v
  have h1 := bfsDist_le_length hconn p
  have h2 := hp.support_nodup.length_le_card
  rw [Walk.length_support] at h2
  omega

private lemma bfsDist_adj_le {U : Type*} {G : SimpleGraph U}
    (hconn : G.Connected) (r : U) {u v : U} (huv : G.Adj u v) :
    bfsDist G hconn r v ≤ bfsDist G hconn r u + 1 := by
  obtain ⟨p, hp⟩ := bfsDist_spec hconn r u
  exact (bfsDist_le_length hconn (p.concat huv)).trans (by rw [Walk.length_concat, hp])

private lemma exists_bfs_parent {U : Type*} {G : SimpleGraph U}
    (hconn : G.Connected) (r v : U) (hpos : 0 < bfsDist G hconn r v) :
    ∃ u : U, G.Adj u v ∧ bfsDist G hconn r u + 1 = bfsDist G hconn r v := by
  obtain ⟨p, hp⟩ := bfsDist_spec hconn r v
  have hnot_nil : ¬ p.Nil := by
    intro hnil; rw [Walk.length_eq_zero_iff.mpr hnil] at hp; omega
  let u := p.penultimate
  have huv : G.Adj u v := p.adj_penultimate hnot_nil
  have hlen_drop : (p.dropLast).length + 1 = p.length := Walk.length_dropLast_add_one hnot_nil
  have hle1 : bfsDist G hconn r u ≤ (p.dropLast).length := bfsDist_le_length hconn p.dropLast
  have hle2 : bfsDist G hconn r v ≤ bfsDist G hconn r u + 1 := bfsDist_adj_le hconn r huv
  exact ⟨u, huv, by omega⟩

/-- Build a rooted spanning tree of radius `≤ D` from a parent map decreasing a rank function. -/
private lemma exists_spanning_tree_of_parent {U : Type*} [Finite U]
    {G : SimpleGraph U} (r : U) (rank : U → ℕ) (D : ℕ)
    (hrank_le : ∀ u : U, rank u ≤ D)
    (hparent : ∀ u : U, u ≠ r → ∃ p : U, G.Adj p u ∧ rank p < rank u) :
    ∃ T : SimpleGraph U, T ≤ G ∧ T.IsTree ∧
      ∀ u : U, ∃ w : T.Walk r u, w.length ≤ D := by
  classical
  have _ : Fintype U := Fintype.ofFinite U
  let par (u : U) : U := if h : u = r then r else (hparent u h).choose
  let T : SimpleGraph U := fromEdgeSet {e : Sym2 U | ∃ u : U, u ≠ r ∧ e = s(par u, u)}
  have hpar_adj : ∀ u : U, u ≠ r → G.Adj (par u) u := fun u hu ↦ by
    simp only [par, hu, ↓reduceDIte]; exact (hparent u hu).choose_spec.1
  have hpar_lt : ∀ u : U, u ≠ r → rank (par u) < rank u := fun u hu ↦ by
    simp only [par, hu, ↓reduceDIte]; exact (hparent u hu).choose_spec.2
  have hTG : T ≤ G := by
    intro x y hxy
    obtain ⟨⟨u, hu, hEq⟩, _⟩ := hxy
    rw [Sym2.eq_iff] at hEq
    rcases hEq with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [h1, h2]; exact hpar_adj u hu
    · rw [h1, h2]; exact (hpar_adj u hu).symm
  have hT_par : ∀ u : U, u ≠ r → T.Adj (par u) u := fun u hu ↦
    ⟨⟨u, hu, rfl⟩, G.ne_of_adj (hpar_adj u hu)⟩
  have hwalk_rank : ∀ k : ℕ, ∀ u : U, rank u ≤ k → ∃ w : T.Walk r u, w.length ≤ rank u := by
    intro k
    induction k with
    | zero =>
      intro u hu
      have hur : u = r := by
        by_contra hne
        have := hpar_lt u hne
        omega
      subst hur
      exact ⟨.nil, by simp⟩
    | succ n ih =>
      intro u hu
      by_cases hur : u = r
      · subst hur; exact ⟨.nil, by simp⟩
      · have hlt := hpar_lt u hur
        obtain ⟨w, hw⟩ := ih (par u) (by omega)
        refine ⟨w.concat (hT_par u hur), ?_⟩
        rw [Walk.length_concat]
        omega
  have hT_conn : T.Connected := by
    let _ : Nonempty U := ⟨r⟩
    refine Connected.mk fun x y ↦ ?_
    obtain ⟨wx, _⟩ := hwalk_rank (rank x) x le_rfl
    obtain ⟨wy, _⟩ := hwalk_rank (rank y) y le_rfl
    exact wx.reachable.symm.trans wy.reachable
  have hT_card_le : T.edgeFinset.card + 1 ≤ Fintype.card U := by
    have hsub : T.edgeFinset ⊆ (Finset.univ.erase r).image (fun u ↦ s(par u, u)) := by
      intro e he
      induction e using Sym2.ind with | _ x y =>
        obtain ⟨⟨u, hu, hEq⟩, _⟩ := mem_edgeFinset.mp he
        exact Finset.mem_image.mpr ⟨u, Finset.mem_erase.mpr ⟨hu, Finset.mem_univ _⟩, hEq.symm⟩
    have h1 := (Finset.card_le_card hsub).trans Finset.card_image_le
    have h2' := Finset.card_erase_add_one (Finset.mem_univ r)
    rw [Finset.card_univ] at h2'
    omega
  have hT_card_ge : Fintype.card U ≤ T.edgeFinset.card + 1 := by
    have h := hT_conn.card_vert_le_card_edgeSet_add_one
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, ← edgeFinset_card] at h
    exact h
  have hT_tree : T.IsTree := by
    rw [isTree_iff_connected_and_card]
    refine ⟨hT_conn, ?_⟩
    rw [Nat.card_eq_fintype_card, ← edgeFinset_card, Nat.card_eq_fintype_card]
    omega
  exact ⟨T, hTG, hT_tree, fun u ↦
    let ⟨w, hw⟩ := hwalk_rank (rank u) u le_rfl
    ⟨w, hw.trans (hrank_le u)⟩⟩

private lemma eq_of_walk_length_zero {U : Type*} {G : SimpleGraph U} {a b : U}
    (p : G.Walk a b) (h : p.length = 0) : a = b := by
  cases p with
  | nil => rfl
  | cons _ _ => simp at h

/-- **Weighted Planar Separator Theorem for Wagner-planar graphs**: every finite Wagner-planar
graph `G` on `V` admits a `(2/3)`-balanced vertex separator `R` of size `≤ 8 √|V|`. -/
theorem planar_weighted_separator_of_isWagnerPlanar {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (hGW : G.IsWagnerPlanar)
    (w : V → ℝ) (hw : ∀ v : V, 0 ≤ w v) :
    ∃ P Q R : Finset V,
      Disjoint P Q ∧ Disjoint P R ∧ Disjoint Q R ∧
      P ∪ Q ∪ R = Finset.univ ∧
      (R.card : ℝ) ≤ 8 * Real.sqrt (Fintype.card V : ℝ) ∧
      (∀ u ∈ P, ∀ v ∈ Q, ¬ G.Adj u v) ∧
      ∑ v ∈ P, w v ≤ (2 / 3 : ℝ) * ∑ v : V, w v ∧
      ∑ v ∈ Q, w v ≤ (2 / 3 : ℝ) * ∑ v : V, w v := by
  classical
  set n : ℕ := Fintype.card V
  set W : ℝ := ∑ v : V, w v
  have hW_nn : 0 ≤ W := Finset.sum_nonneg fun v _ ↦ hw v
  by_cases hn0 : n = 0
  · have hemp : (Finset.univ : Finset V) = ∅ := Finset.card_eq_zero.mp hn0
    refine ⟨∅, ∅, ∅, by simp, by simp, by simp, by simp [hemp], by simp, by simp,
      by simp; linarith, by simp; linarith⟩
  have hn_pos : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr hn0
  set m : ℕ := Nat.sqrt n
  have hm_pos : 1 ≤ m := Nat.sqrt_pos.mpr hn_pos
  have hm_le_sqrt : (m : ℝ) ≤ Real.sqrt (n : ℝ) := by
    have hsq : (m : ℝ) ^ 2 ≤ (n : ℝ) := by
      have := Nat.sqrt_le n
      exact_mod_cast (by simpa [sq] using this : m ^ 2 ≤ n)
    calc (m : ℝ) = Real.sqrt ((m : ℝ) ^ 2) := (Real.sqrt_sq (Nat.cast_nonneg m)).symm
      _ ≤ Real.sqrt (n : ℝ) := Real.sqrt_le_sqrt hsq
  have hn_lt_sq : n < (m + 1) * (m + 1) := Nat.lt_succ_sqrt n
  let compV (C : G.ConnectedComponent) : Finset V :=
    Finset.univ.filter fun v ↦ G.connectedComponentMk v = C
  by_cases hheavy : ∃ C : G.ConnectedComponent, (2 / 3 : ℝ) * W < ∑ v ∈ compV C, w v
  · obtain ⟨C₀, hC₀_heavy⟩ := hheavy
    let K : Finset V := compV C₀
    have hW_pos : 0 < W := by
      have hK_le : ∑ v ∈ K, w v ≤ W := Finset.sum_le_univ_sum_of_nonneg hw
      linarith
    have hK_ne : K.Nonempty := by
      by_contra hemp
      rw [Finset.not_nonempty_iff_eq_empty] at hemp
      have h0 : ∑ v ∈ K, w v = 0 := by rw [hemp, Finset.sum_empty]
      linarith
    obtain ⟨r, hrK⟩ := hK_ne
    have hK_conn : (G.induce (K : Set V)).Connected := by
      let _ : Nonempty (K : Set V) := ⟨⟨r, hrK⟩⟩
      refine Connected.mk fun ⟨x, hx⟩ ⟨y, hy⟩ ↦ ?_
      have hreach : G.Reachable x y := ConnectedComponent.eq.mp
        ((Finset.mem_filter.mp hx).2.trans (Finset.mem_filter.mp hy).2.symm)
      obtain ⟨p⟩ := hreach
      refine ⟨p.induce (K : Set V) fun z hz ↦ ?_⟩
      have hzx : G.Reachable x z := (p.takeUntil z hz).reachable
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        (ConnectedComponent.eq.mpr hzx.symm).trans (Finset.mem_filter.mp hx).2⟩
    have hK_closed : ∀ u ∈ K, ∀ v : V, G.Adj u v → v ∈ K := fun u hu v huv ↦
      Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        (ConnectedComponent.eq.mpr huv.symm.reachable).trans (Finset.mem_filter.mp hu).2⟩
    let distK (v : V) (hv : v ∈ K) : ℕ := bfsDist (G.induce (K : Set V)) hK_conn ⟨r, hrK⟩ ⟨v, hv⟩
    have hdistK_r : distK r hrK = 0 := bfsDist_self hK_conn ⟨r, hrK⟩
    let layer (j : ℕ) : Finset V :=
      Finset.univ.filter fun v ↦ ∃ hv : v ∈ K, distK v hv + 1 = j
    have hlayer0 : layer 0 = ∅ := by ext v; simp [layer]
    have hlayer_disj : Set.PairwiseDisjoint (Set.univ : Set ℕ) layer := by
      intro i _ j _ hij
      change Disjoint (layer i) (layer j)
      rw [Finset.disjoint_left]
      intro v hvi hvj
      obtain ⟨_, hi⟩ := (Finset.mem_filter.mp hvi).2
      obtain ⟨_, hj⟩ := (Finset.mem_filter.mp hvj).2
      exact hij (hi.symm.trans hj)
    have hdistK_lt : ∀ (v : V) (hv : v ∈ K), distK v hv < n := fun v hv ↦ by
      have h1 := bfsDist_lt_card hK_conn ⟨r, hrK⟩ ⟨v, hv⟩
      have hcard : Fintype.card (K : Set V) = K.card := Fintype.card_coe K
      rw [hcard] at h1
      exact lt_of_lt_of_le h1 (Finset.card_le_univ K)
    have hK_eq_layers : (Finset.range (n + 1)).biUnion layer = K := by
      ext v
      simp only [Finset.mem_biUnion, Finset.mem_range, layer, Finset.mem_filter, Finset.mem_univ,
        true_and]
      constructor
      · rintro ⟨_, _, hv, _⟩; exact hv
      · intro hv; exact ⟨distK v hv + 1, by have := hdistK_lt v hv; omega, hv, rfl⟩
    have hex_med : ∃ j : ℕ, (1 / 2 : ℝ) * W < ∑ i ∈ Finset.range (j + 1), ∑ v ∈ layer i, w v := by
      refine ⟨n, ?_⟩
      rw [← Finset.sum_biUnion (hlayer_disj.subset (Set.subset_univ _)), hK_eq_layers]
      linarith
    let ℓ₁ : ℕ := Nat.find hex_med
    have hℓ₁_gt : (1 / 2 : ℝ) * W < ∑ i ∈ Finset.range (ℓ₁ + 1), ∑ v ∈ layer i, w v :=
      Nat.find_spec hex_med
    have hℓ₁_pos : 1 ≤ ℓ₁ := by
      by_contra h0
      have hEq : ℓ₁ = 0 := by omega
      rw [hEq] at hℓ₁_gt
      simp [hlayer0] at hℓ₁_gt
      linarith
    have hℓ₁_lt_le : ∑ i ∈ Finset.range ℓ₁, ∑ v ∈ layer i, w v ≤ (1 / 2 : ℝ) * W := by
      have hlt : ℓ₁ - 1 < ℓ₁ := by omega
      have hnot := Nat.find_min hex_med hlt
      rw [show ℓ₁ - 1 + 1 = ℓ₁ by omega] at hnot
      exact not_lt.mp hnot
    have hpigeon : ∀ a : ℕ, ∃ j ∈ Finset.Ico a (a + (m + 1)), (layer j).card ≤ m := by
      intro a
      by_contra hall
      push Not at hall
      have hsum_ge : (m + 1) * (m + 1) ≤ ∑ j ∈ Finset.Ico a (a + (m + 1)), (layer j).card := by
        calc (m + 1) * (m + 1) = ∑ _j ∈ Finset.Ico a (a + (m + 1)), (m + 1) := by
              rw [Finset.sum_const, Nat.card_Ico, Nat.add_sub_cancel_left, smul_eq_mul]
          _ ≤ ∑ j ∈ Finset.Ico a (a + (m + 1)), (layer j).card :=
              Finset.sum_le_sum fun j hj ↦ hall j hj
      have hsum_le : ∑ j ∈ Finset.Ico a (a + (m + 1)), (layer j).card ≤ n := by
        rw [← Finset.card_biUnion (hlayer_disj.subset (Set.subset_univ _))]
        exact Finset.card_le_univ _
      omega
    have hex_lo : ∃ ℓ₀ : ℕ, ℓ₀ ≤ ℓ₁ ∧ ℓ₁ - ℓ₀ ≤ m ∧ (layer ℓ₀).card ≤ m := by
      by_cases hsmall : ℓ₁ ≤ m
      · exact ⟨0, Nat.zero_le _, by omega, by simp [hlayer0]⟩
      · obtain ⟨ℓ₀, hℓ₀_mem, hℓ₀_card⟩ := hpigeon (ℓ₁ - m)
        rw [Finset.mem_Ico] at hℓ₀_mem
        exact ⟨ℓ₀, by omega, by omega, hℓ₀_card⟩
    obtain ⟨ℓ₀, hℓ₀_le, hℓ₁_sub_ℓ₀, hℓ₀_card⟩ := hex_lo
    obtain ⟨ℓ₂, hℓ₂_mem, hℓ₂_card⟩ := hpigeon (ℓ₁ + 1)
    rw [Finset.mem_Ico] at hℓ₂_mem
    let B_sep : Finset V := layer ℓ₀ ∪ layer ℓ₂
    let M : Finset V := Finset.univ.filter fun v ↦
      ∃ hv : v ∈ K, ℓ₀ < distK v hv + 1 ∧ distK v hv + 1 < ℓ₂
    let Below : Finset V := Finset.univ.filter fun v ↦
      ∃ hv : v ∈ K, distK v hv + 1 < ℓ₀
    let Above : Finset V := Finset.univ.filter fun v ↦
      ∃ hv : v ∈ K, ℓ₂ < distK v hv + 1
    let Outside : Finset V := Finset.univ \ K
    have hw_Below : ∑ v ∈ Below, w v ≤ (1 / 2 : ℝ) * W := by
      have hsub : Below ⊆ (Finset.range ℓ₁).biUnion layer := by
        intro v hv
        obtain ⟨hvK, hlt⟩ := (Finset.mem_filter.mp hv).2
        refine Finset.mem_biUnion.mpr ⟨distK v hvK + 1, Finset.mem_range.mpr (by omega),
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvK, rfl⟩⟩
      calc ∑ v ∈ Below, w v ≤ ∑ v ∈ (Finset.range ℓ₁).biUnion layer, w v :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub (fun v _ _ ↦ hw v)
        _ = ∑ i ∈ Finset.range ℓ₁, ∑ v ∈ layer i, w v :=
            Finset.sum_biUnion (hlayer_disj.subset (Set.subset_univ _))
        _ ≤ (1 / 2 : ℝ) * W := hℓ₁_lt_le
    have hw_Above : ∑ v ∈ Above, w v ≤ (1 / 2 : ℝ) * W := by
      have hdisj_AB : Disjoint Above ((Finset.range (ℓ₁ + 1)).biUnion layer) := by
        rw [Finset.disjoint_left]
        intro v hvA hvR
        obtain ⟨hvK, hgt⟩ := (Finset.mem_filter.mp hvA).2
        obtain ⟨i, hi, hvi⟩ := Finset.mem_biUnion.mp hvR
        obtain ⟨_, hEq⟩ := (Finset.mem_filter.mp hvi).2
        rw [Finset.mem_range] at hi
        omega
      have hsum_le : ∑ v ∈ Above, w v + ∑ v ∈ (Finset.range (ℓ₁ + 1)).biUnion layer, w v ≤ W := by
        rw [← Finset.sum_union hdisj_AB]
        exact Finset.sum_le_univ_sum_of_nonneg hw
      rw [Finset.sum_biUnion (hlayer_disj.subset (Set.subset_univ _))] at hsum_le
      linarith
    have hw_Outside : ∑ v ∈ Outside, w v ≤ (1 / 2 : ℝ) * W := by
      have hsplit := Finset.sum_sdiff (Finset.subset_univ K) (f := w)
      change ∑ v ∈ Outside, w v + ∑ v ∈ K, w v = W at hsplit
      linarith
    have hno_cross_adj : ∀ {u v : V}, G.Adj u v → u ∉ B_sep → v ∉ B_sep →
        (u ∈ M ↔ v ∈ M) ∧ (u ∈ Below ↔ v ∈ Below) ∧ (u ∈ Above ↔ v ∈ Above) ∧
        (u ∈ Outside ↔ v ∈ Outside) := by
      intro u v huv huB hvB
      have hK_iff : u ∈ K ↔ v ∈ K := ⟨fun h ↦ hK_closed u h v huv, fun h ↦ hK_closed v h u huv.symm⟩
      have hOut : u ∈ Outside ↔ v ∈ Outside := by simp [Outside, hK_iff]
      by_cases huK : u ∈ K
      · have hvK : v ∈ K := hK_iff.mp huK
        have hd1 : distK v hvK ≤ distK u huK + 1 := bfsDist_adj_le hK_conn ⟨r, hrK⟩ huv
        have hd2 : distK u huK ≤ distK v hvK + 1 := bfsDist_adj_le hK_conn ⟨r, hrK⟩ huv.symm
        have hu_ne0 : distK u huK + 1 ≠ ℓ₀ := fun h ↦ huB (Finset.mem_union_left _
          (Finset.mem_filter.mpr ⟨Finset.mem_univ _, huK, h⟩))
        have hu_ne2 : distK u huK + 1 ≠ ℓ₂ := fun h ↦ huB (Finset.mem_union_right _
          (Finset.mem_filter.mpr ⟨Finset.mem_univ _, huK, h⟩))
        have hv_ne0 : distK v hvK + 1 ≠ ℓ₀ := fun h ↦ hvB (Finset.mem_union_left _
          (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvK, h⟩))
        have hv_ne2 : distK v hvK + 1 ≠ ℓ₂ := fun h ↦ hvB (Finset.mem_union_right _
          (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvK, h⟩))
        refine ⟨?_, ?_, ?_, hOut⟩ <;>
          simp only [M, Below, Above, Finset.mem_filter, Finset.mem_univ, true_and] <;>
          exact ⟨fun ⟨_, h⟩ ↦ ⟨hvK, by omega⟩, fun ⟨_, h⟩ ↦ ⟨huK, by omega⟩⟩
      · have hvK : v ∉ K := fun h ↦ huK (hK_iff.mpr h)
        refine ⟨?_, ?_, ?_, hOut⟩ <;>
          simp only [M, Below, Above, Finset.mem_filter, Finset.mem_univ, true_and] <;>
          exact ⟨fun ⟨h, _⟩ ↦ (huK h).elim, fun ⟨h, _⟩ ↦ (hvK h).elim⟩
    have hcomp_outside_M : ∀ (R : Finset V), B_sep ⊆ R →
        ∀ (C : (G.induce ((R : Set V)ᶜ)).ConnectedComponent) (comp : Finset V),
        (∀ v : V, v ∈ comp ↔ ∃ hv : v ∉ R,
          (G.induce ((R : Set V)ᶜ)).connectedComponentMk ⟨v, hv⟩ = C) →
        (∃ u ∈ comp, u ∉ M) → ∑ v ∈ comp, w v ≤ (1 / 2 : ℝ) * W := by
      intro R hBR C comp hcomp ⟨u₀, hu₀, hu₀M⟩
      obtain ⟨hu₀R, hu₀C⟩ := (hcomp u₀).mp hu₀
      have hwalk_same : ∀ {S : Finset V},
          (∀ {x y : V}, G.Adj x y → x ∉ B_sep → y ∉ B_sep → (x ∈ S ↔ y ∈ S)) →
          u₀ ∈ S → comp ⊆ S := by
        intro S hS hu₀S v hv
        obtain ⟨hvR, hvC⟩ := (hcomp v).mp hv
        obtain ⟨pw⟩ := ConnectedComponent.eq.mp (hu₀C.trans hvC.symm)
        have hind : ∀ {a b : ((R : Set V)ᶜ : Set V)}
            (p : (G.induce ((R : Set V)ᶜ)).Walk a b), a.1 ∈ S → b.1 ∈ S := by
          intro a b p
          induction p with
          | nil => exact id
          | @cons a c b hac rest ih =>
            intro ha
            exact ih ((hS hac (fun h ↦ a.2 (hBR h)) (fun h ↦ c.2 (hBR h))).mp ha)
        exact hind pw hu₀S
      by_cases hu₀K : u₀ ∈ K
      · have hu_ne0 : distK u₀ hu₀K + 1 ≠ ℓ₀ := fun h ↦ hu₀R (hBR (Finset.mem_union_left _
          (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu₀K, h⟩)))
        have hu_ne2 : distK u₀ hu₀K + 1 ≠ ℓ₂ := fun h ↦ hu₀R (hBR (Finset.mem_union_right _
          (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu₀K, h⟩)))
        have hnotM : ¬ (ℓ₀ < distK u₀ hu₀K + 1 ∧ distK u₀ hu₀K + 1 < ℓ₂) := fun h ↦
          hu₀M (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu₀K, h⟩)
        by_cases hlt : distK u₀ hu₀K + 1 < ℓ₀
        · have hsub : comp ⊆ Below :=
            hwalk_same (fun h hx hy ↦ (hno_cross_adj h hx hy).2.1)
              (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu₀K, hlt⟩)
          exact (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun v _ _ ↦ hw v)).trans hw_Below
        · have hgt : ℓ₂ < distK u₀ hu₀K + 1 := by omega
          have hsub : comp ⊆ Above :=
            hwalk_same (fun h hx hy ↦ (hno_cross_adj h hx hy).2.2.1)
              (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu₀K, hgt⟩)
          exact (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun v _ _ ↦ hw v)).trans hw_Above
      · have hsub : comp ⊆ Outside :=
          hwalk_same (fun h hx hy ↦ (hno_cross_adj h hx hy).2.2.2)
            (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hu₀K⟩)
        exact (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun v _ _ ↦ hw v)).trans hw_Outside
    by_cases hM_light : ∑ v ∈ M, w v ≤ (1 / 2 : ℝ) * W
    · have hR_ok : ∀ (C : (G.induce ((B_sep : Set V)ᶜ)).ConnectedComponent) (comp : Finset V),
          (∀ v : V, v ∈ comp ↔ ∃ hv : v ∉ B_sep,
            (G.induce ((B_sep : Set V)ᶜ)).connectedComponentMk ⟨v, hv⟩ = C) →
          ∑ v ∈ comp, w v ≤ (1 / 2 : ℝ) * W := by
        intro C comp hcomp
        by_cases hemp : comp = ∅
        · rw [hemp, Finset.sum_empty]; linarith
        · obtain ⟨u₀, hu₀⟩ := Finset.nonempty_iff_ne_empty.mpr hemp
          obtain ⟨hu₀R, hu₀C⟩ := (hcomp u₀).mp hu₀
          by_cases hu₀M : u₀ ∈ M
          · have hsub : comp ⊆ M := by
              intro v hv
              obtain ⟨hvR, hvC⟩ := (hcomp v).mp hv
              obtain ⟨pw⟩ := ConnectedComponent.eq.mp (hu₀C.trans hvC.symm)
              have hind : ∀ {a b : ((B_sep : Set V)ᶜ : Set V)}
                  (p : (G.induce ((B_sep : Set V)ᶜ)).Walk a b), a.1 ∈ M → b.1 ∈ M := by
                intro a b p
                induction p with
                | nil => exact id
                | @cons a c b hac rest ih =>
                  intro ha; exact ih ((hno_cross_adj hac a.2 c.2).1.mp ha)
              exact hind pw hu₀M
            exact (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun v _ _ ↦ hw v)).trans hM_light
          · exact hcomp_outside_M B_sep (Finset.Subset.refl _) C comp hcomp ⟨u₀, hu₀, hu₀M⟩
      obtain ⟨P, Q, hPQ, hPR, hQR, hunion, hno_edge, hwP, hwQ⟩ :=
        partition_from_half_separator G w hw B_sep hR_ok
      have hcard_B : (B_sep.card : ℝ) ≤ 8 * Real.sqrt (n : ℝ) := by
        have h1 : B_sep.card ≤ 2 * m := (Finset.card_union_le _ _).trans (by omega)
        have h2 : (B_sep.card : ℝ) ≤ 2 * (m : ℝ) := by exact_mod_cast h1
        linarith
      exact ⟨P, Q, B_sep, hPQ, hPR, hQR, hunion, hcard_B, hno_edge, hwP, hwQ⟩
    · by_cases hM_small : M.card ≤ 3
      · let R := B_sep ∪ M
        have hR_ok : ∀ (C : (G.induce ((R : Set V)ᶜ)).ConnectedComponent) (comp : Finset V),
            (∀ v : V, v ∈ comp ↔ ∃ hv : v ∉ R,
              (G.induce ((R : Set V)ᶜ)).connectedComponentMk ⟨v, hv⟩ = C) →
            ∑ v ∈ comp, w v ≤ (1 / 2 : ℝ) * W := by
          intro C comp hcomp
          by_cases hemp : comp = ∅
          · rw [hemp, Finset.sum_empty]; linarith
          · obtain ⟨u₀, hu₀⟩ := Finset.nonempty_iff_ne_empty.mpr hemp
            obtain ⟨hu₀R, _⟩ := (hcomp u₀).mp hu₀
            exact hcomp_outside_M R Finset.subset_union_left C comp hcomp
              ⟨u₀, hu₀, fun h ↦ hu₀R (Finset.mem_union_right _ h)⟩
        obtain ⟨P, Q, hPQ, hPR, hQR, hunion, hno_edge, hwP, hwQ⟩ :=
          partition_from_half_separator G w hw R hR_ok
        have hcard_R : (R.card : ℝ) ≤ 8 * Real.sqrt (n : ℝ) := by
          have h1 : R.card ≤ 2 * m + 3 :=
            (Finset.card_union_le _ _).trans
              (Nat.add_le_add ((Finset.card_union_le _ _).trans (by omega)) hM_small)
          have h2 : (R.card : ℝ) ≤ 5 * (m : ℝ) := by exact_mod_cast (by omega : R.card ≤ 5 * m)
          linarith
        exact ⟨P, Q, R, hPQ, hPR, hQR, hunion, hcard_R, hno_edge, hwP, hwQ⟩
      · have hM_ge4 : 4 ≤ M.card := by omega
        by_cases hℓ₀_zero : ℓ₀ = 0
        · have hrM : r ∈ M := Finset.mem_filter.mpr
            ⟨Finset.mem_univ _, hrK, by rw [hℓ₀_zero]; omega, by rw [hdistK_r]; omega⟩
          have hM_wagner : (G.induce (M : Set V)).IsWagnerPlanar := by
            have hmin : IsMinor (G.induce (M : Set V)) G := by
              refine ⟨fun x ↦ {x.1}, (isMinorModel_iff _ _ _).mpr ⟨?_, ?_, ?_, ?_⟩⟩
              · intro x; exact ⟨x.1, Set.mem_singleton _⟩
              · intro x
                let _ : Nonempty ({x.1} : Set V) := ⟨⟨x.1, Set.mem_singleton _⟩⟩
                refine Connected.mk fun ⟨a, ha⟩ ⟨b, hb⟩ ↦ ?_
                have hEq : (⟨a, ha⟩ : ({x.1} : Set V)) = ⟨b, hb⟩ :=
                  Subtype.ext ((Set.mem_singleton_iff.mp ha).trans
                    (Set.mem_singleton_iff.mp hb).symm)
                rw [hEq]
              · intro x y hne
                rw [Set.disjoint_left]
                intro z hzx hzy
                exact hne (Subtype.ext ((Set.mem_singleton_iff.mp hzx).symm.trans
                  (Set.mem_singleton_iff.mp hzy)))
              · intro x y hxy; exact ⟨x.1, Set.mem_singleton _, y.1, Set.mem_singleton _, hxy⟩
            exact ⟨fun h5 ↦ hGW.1 (h5.trans hmin), fun h33 ↦ hGW.2 (h33.trans hmin)⟩
          obtain ⟨T_M, hTM_le, hTM_tree, hTM_rad⟩ := exists_spanning_tree_of_parent
            (G := G.induce (M : Set V)) ⟨r, hrM⟩
            (fun x ↦ distK x.1 (Finset.mem_filter.mp x.2).2.1) (2 * m)
            (fun x ↦ by
              have hx := (Finset.mem_filter.mp x.2).2.2.2
              omega)
            (fun x hxr ↦ by
              have hxK := (Finset.mem_filter.mp x.2).2.1
              have hpos : 0 < distK x.1 hxK := by
                by_contra h0
                obtain ⟨p, hp⟩ := bfsDist_spec hK_conn ⟨r, hrK⟩ ⟨x.1, hxK⟩
                have hp0 : p.length = 0 := by dsimp only [distK] at h0; omega
                exact hxr (Subtype.ext (congrArg Subtype.val (eq_of_walk_length_zero p hp0)).symm)
              obtain ⟨⟨u, huK⟩, huv, hdu⟩ := exists_bfs_parent hK_conn ⟨r, hrK⟩ ⟨x.1, hxK⟩ hpos
              have hdu' : distK u huK + 1 = distK x.1 hxK := hdu
              have huM : u ∈ M := Finset.mem_filter.mpr ⟨Finset.mem_univ _, huK,
                by rw [hℓ₀_zero]; omega,
                by have := (Finset.mem_filter.mp x.2).2.2.2; omega⟩
              exact ⟨⟨u, huM⟩, huv, by change distK u huK < distK x.1 hxK; omega⟩)
          have hM_card4 : 4 ≤ Fintype.card M := by rw [Fintype.card_coe]; exact hM_ge4
          obtain ⟨H_M, Map_M, hle_HM, h2_HM, htri_HM⟩ :=
            exists_planarMap_triangulation (by omega : 3 ≤ Fintype.card M) hM_wagner
          obtain ⟨R_M_sub, hr_in_RM, hRM_erase, hRM_comp⟩ :=
            cotree_dual_tree_separator hM_card4 h2_HM Map_M htri_HM
              (hTM_le.trans hle_HM) hTM_tree ⟨r, hrM⟩ (2 * m) hTM_rad
              (fun x : M ↦ w x.1) (fun x ↦ hw x.1)
          let R_M : Finset V := R_M_sub.image Subtype.val
          let R : Finset V := B_sep ∪ R_M
          have hR_ok : ∀ (C : (G.induce ((R : Set V)ᶜ)).ConnectedComponent) (comp : Finset V),
              (∀ v : V, v ∈ comp ↔ ∃ hv : v ∉ R,
                (G.induce ((R : Set V)ᶜ)).connectedComponentMk ⟨v, hv⟩ = C) →
              ∑ v ∈ comp, w v ≤ (1 / 2 : ℝ) * W := by
            intro C comp hcomp
            by_cases hemp : comp = ∅
            · rw [hemp, Finset.sum_empty]; linarith
            · obtain ⟨u₀, hu₀⟩ := Finset.nonempty_iff_ne_empty.mpr hemp
              obtain ⟨hu₀R, hu₀C⟩ := (hcomp u₀).mp hu₀
              by_cases hu₀M : u₀ ∈ M
              · have hu₀_notRM : ⟨u₀, hu₀M⟩ ∉ R_M_sub := fun h ↦
                  hu₀R (Finset.mem_union_right _ (Finset.mem_image_of_mem Subtype.val h))
                let CM := (H_M.induce ((R_M_sub : Set M)ᶜ)).connectedComponentMk
                  ⟨⟨u₀, hu₀M⟩, hu₀_notRM⟩
                let compM := Finset.univ.filter fun x : M ↦ ∃ hx : x ∉ R_M_sub,
                  (H_M.induce ((R_M_sub : Set M)ᶜ)).connectedComponentMk ⟨x, hx⟩ = CM
                have hsub_img : comp ⊆ compM.image Subtype.val := by
                  intro v hv
                  obtain ⟨hvR, hvC⟩ := (hcomp v).mp hv
                  obtain ⟨pw⟩ := ConnectedComponent.eq.mp (hu₀C.trans hvC.symm)
                  have hind : ∀ {a b : ((R : Set V)ᶜ : Set V)}
                      (p : (G.induce ((R : Set V)ᶜ)).Walk a b) (haM : a.1 ∈ M),
                      ∃ hbM : b.1 ∈ M, (H_M.induce ((R_M_sub : Set M)ᶜ)).Reachable
                        ⟨⟨a.1, haM⟩, fun h ↦ a.2 (Finset.mem_union_right _
                          (Finset.mem_image_of_mem Subtype.val h))⟩
                        ⟨⟨b.1, hbM⟩, fun h ↦ b.2 (Finset.mem_union_right _
                          (Finset.mem_image_of_mem Subtype.val h))⟩ := by
                    intro a b p
                    induction p with
                    | nil => intro haM; exact ⟨haM, Reachable.refl _⟩
                    | @cons a c b hac rest ih =>
                      intro haM
                      have hcM : c.1 ∈ M := (hno_cross_adj hac
                        (fun h ↦ a.2 (Finset.mem_union_left _ h))
                        (fun h ↦ c.2 (Finset.mem_union_left _ h))).1.mp haM
                      obtain ⟨hbM, hrest⟩ := ih hcM
                      have hstep : (H_M.induce ((R_M_sub : Set M)ᶜ)).Adj
                          ⟨⟨a.1, haM⟩, fun h ↦ a.2 (Finset.mem_union_right _
                            (Finset.mem_image_of_mem Subtype.val h))⟩
                          ⟨⟨c.1, hcM⟩, fun h ↦ c.2 (Finset.mem_union_right _
                            (Finset.mem_image_of_mem Subtype.val h))⟩ := hle_HM hac
                      exact ⟨hbM, hstep.reachable.trans hrest⟩
                  obtain ⟨hvM, hreachM⟩ := hind pw hu₀M
                  refine Finset.mem_image.mpr ⟨⟨v, hvM⟩, Finset.mem_filter.mpr
                    ⟨Finset.mem_univ _, fun h ↦ hvR (Finset.mem_union_right _
                      (Finset.mem_image_of_mem Subtype.val h)),
                      ConnectedComponent.eq.mpr hreachM.symm⟩, rfl⟩
                calc ∑ v ∈ comp, w v ≤ ∑ v ∈ compM.image Subtype.val, w v :=
                      Finset.sum_le_sum_of_subset_of_nonneg hsub_img (fun v _ _ ↦ hw v)
                  _ = ∑ x ∈ compM, w x.1 := Finset.sum_image (fun _ _ _ _ h ↦ Subtype.ext h)
                  _ ≤ (1 / 2 : ℝ) * ∑ x : M, w x.1 :=
                      hRM_comp CM compM (fun x ↦ by simp [compM])
                  _ ≤ (1 / 2 : ℝ) * W := by
                      have hsumM : ∑ x : M, w x.1 = ∑ v ∈ M, w v :=
                        (Finset.sum_attach M w).symm ▸ rfl
                      have hleW : ∑ v ∈ M, w v ≤ W := Finset.sum_le_univ_sum_of_nonneg hw
                      linarith
              · exact hcomp_outside_M R Finset.subset_union_left C comp hcomp ⟨u₀, hu₀, hu₀M⟩
          obtain ⟨P, Q, hPQ, hPR, hQR, hunion, hno_edge, hwP, hwQ⟩ :=
            partition_from_half_separator G w hw R hR_ok
          have hcard_R : (R.card : ℝ) ≤ 8 * Real.sqrt (n : ℝ) := by
            have hB0 : B_sep.card ≤ m := by
              have : B_sep = layer ℓ₂ := by simp [B_sep, hℓ₀_zero, hlayer0]
              rw [this]; exact hℓ₂_card
            have hRM_card : R_M.card ≤ 6 * m + 1 := by
              have h1 : R_M.card ≤ R_M_sub.card := Finset.card_image_le
              have h2' := Finset.card_erase_add_one hr_in_RM
              omega
            have hR_le : R.card ≤ 8 * m := by
              have h1 := (Finset.card_union_le B_sep R_M).trans (Nat.add_le_add hB0 hRM_card)
              dsimp only [R]; omega
            have hR_real : (R.card : ℝ) ≤ 8 * (m : ℝ) := by exact_mod_cast hR_le
            linarith
          exact ⟨P, Q, R, hPQ, hPR, hQR, hunion, hcard_R, hno_edge, hwP, hwQ⟩
        · have hℓ₀_pos : 1 ≤ ℓ₀ := Nat.one_le_iff_ne_zero.mpr hℓ₀_zero
          let A₀ : Finset V := Finset.univ.filter fun v ↦
            ∃ hv : v ∈ K, distK v hv + 1 ≤ ℓ₀
          have hrA₀ : r ∈ A₀ := Finset.mem_filter.mpr
            ⟨Finset.mem_univ _, hrK, by rw [hdistK_r]; omega⟩
          have hA₀_conn : (G.induce (A₀ : Set V)).Connected := by
            let _ : Nonempty (A₀ : Set V) := ⟨⟨r, hrA₀⟩⟩
            have hreach_r : ∀ k : ℕ, ∀ x : (A₀ : Set V),
                distK x.1 (Finset.mem_filter.mp x.2).2.1 ≤ k →
                (G.induce (A₀ : Set V)).Reachable ⟨r, hrA₀⟩ x := by
              intro k
              induction k with
              | zero =>
                intro x hx
                have hxK := (Finset.mem_filter.mp x.2).2.1
                obtain ⟨p, hp⟩ := bfsDist_spec hK_conn ⟨r, hrK⟩ ⟨x.1, hxK⟩
                have hp0 : p.length = 0 := by dsimp only [distK] at hx; omega
                have hEq : x = ⟨r, hrA₀⟩ :=
                  Subtype.ext (congrArg Subtype.val (eq_of_walk_length_zero p hp0)).symm
                rw [hEq]
              | succ t ih =>
                intro x hx
                have hxK := (Finset.mem_filter.mp x.2).2.1
                by_cases h0 : distK x.1 hxK = 0
                · exact ih x (by omega)
                · have hpos : 0 < bfsDist (G.induce (K : Set V)) hK_conn ⟨r, hrK⟩ ⟨x.1, hxK⟩ := by
                    dsimp only [distK] at h0; omega
                  obtain ⟨⟨u, huK⟩, huv, hdu⟩ :=
                    exists_bfs_parent hK_conn ⟨r, hrK⟩ ⟨x.1, hxK⟩ hpos
                  have hdu' : distK u huK + 1 = distK x.1 hxK := hdu
                  have huA₀ : u ∈ A₀ := Finset.mem_filter.mpr ⟨Finset.mem_univ _, huK,
                    by have := (Finset.mem_filter.mp x.2).2.2; omega⟩
                  have hstep : (G.induce (A₀ : Set V)).Adj ⟨u, huA₀⟩ x := huv
                  exact (ih ⟨u, huA₀⟩ (by change distK u huK ≤ t; omega)).trans hstep.reachable
            refine Connected.mk fun x y ↦
              (hreach_r _ x le_rfl).symm.trans (hreach_r _ y le_rfl)
          let H_con : SimpleGraph (Option M) :=
            { Adj := fun a b ↦ match a, b with
                | none, none => False
                | none, some x => ∃ u ∈ A₀, G.Adj u x.1
                | some x, none => ∃ u ∈ A₀, G.Adj x.1 u
                | some x, some y => G.Adj x.1 y.1
              symm := ⟨by
                rintro (_ | x) (_ | y) h
                · exact h
                · obtain ⟨u, hu, huv⟩ := h; exact ⟨u, hu, huv.symm⟩
                · obtain ⟨u, hu, huv⟩ := h; exact ⟨u, hu, huv.symm⟩
                · exact h.symm⟩
              loopless := ⟨by
                rintro (_ | x) h
                · exact h
                · exact G.loopless.irrefl _ h⟩ }
          have hHcon_minor : IsMinor H_con G := by
            let B : Option M → Set V := fun a ↦ match a with
              | none => (A₀ : Set V)
              | some x => {x.1}
            refine ⟨B, (isMinorModel_iff _ _ _).mpr ⟨?_, ?_, ?_, ?_⟩⟩
            · rintro (_ | x)
              · exact ⟨r, hrA₀⟩
              · exact ⟨x.1, Set.mem_singleton _⟩
            · rintro (_ | x)
              · exact hA₀_conn
              · let _ : Nonempty ({x.1} : Set V) := ⟨⟨x.1, Set.mem_singleton _⟩⟩
                refine Connected.mk fun ⟨a, ha⟩ ⟨b, hb⟩ ↦ ?_
                have hEq : (⟨a, ha⟩ : ({x.1} : Set V)) = ⟨b, hb⟩ :=
                  Subtype.ext ((Set.mem_singleton_iff.mp ha).trans
                    (Set.mem_singleton_iff.mp hb).symm)
                rw [hEq]
            · rintro (_ | x) (_ | y) hne
              · exact (hne rfl).elim
              · rw [Set.disjoint_left]
                intro z hzA hzy
                rw [Set.mem_singleton_iff.mp hzy] at hzA
                have h1 := (Finset.mem_filter.mp hzA).2.2
                have h2 := (Finset.mem_filter.mp y.2).2.2.1
                omega
              · rw [Set.disjoint_left]
                intro z hzx hzA
                rw [Set.mem_singleton_iff.mp hzx] at hzA
                have h1 := (Finset.mem_filter.mp hzA).2.2
                have h2 := (Finset.mem_filter.mp x.2).2.2.1
                omega
              · rw [Set.disjoint_left]
                intro z hzx hzy
                exact hne (congrArg some (Subtype.ext
                  ((Set.mem_singleton_iff.mp hzx).symm.trans (Set.mem_singleton_iff.mp hzy))))
            · rintro (_ | x) (_ | y) hadj
              · exact hadj.elim
              · obtain ⟨u, huA, huv⟩ := hadj
                exact ⟨u, huA, y.1, Set.mem_singleton _, huv⟩
              · obtain ⟨u, huA, huv⟩ := hadj
                exact ⟨x.1, Set.mem_singleton _, u, huA, huv⟩
              · exact ⟨x.1, Set.mem_singleton _, y.1, Set.mem_singleton _, hadj⟩
          have hHcon_wagner : H_con.IsWagnerPlanar :=
            ⟨fun h5 ↦ hGW.1 (h5.trans hHcon_minor), fun h33 ↦ hGW.2 (h33.trans hHcon_minor)⟩
          let rankOpt : Option M → ℕ := fun a ↦ match a with
            | none => 0
            | some x => distK x.1 (Finset.mem_filter.mp x.2).2.1 + 1 - ℓ₀
          obtain ⟨T_con, hTcon_le, hTcon_tree, hTcon_rad⟩ := exists_spanning_tree_of_parent
            (G := H_con) (none : Option M) rankOpt (2 * m)
            (fun a ↦ by
              cases a with
              | none => simp [rankOpt]
              | some x =>
                have hx := (Finset.mem_filter.mp x.2).2.2.2
                dsimp only [rankOpt]; omega)
            (fun a ha ↦ by
              cases a with
              | none => exact (ha rfl).elim
              | some x =>
                have hxK := (Finset.mem_filter.mp x.2).2.1
                have hx_lo := (Finset.mem_filter.mp x.2).2.2.1
                have hx_hi := (Finset.mem_filter.mp x.2).2.2.2
                have hpos : 0 < bfsDist (G.induce (K : Set V)) hK_conn ⟨r, hrK⟩ ⟨x.1, hxK⟩ := by
                  dsimp only [distK] at hx_lo; omega
                obtain ⟨⟨u, huK⟩, huv, hdu⟩ :=
                  exists_bfs_parent hK_conn ⟨r, hrK⟩ ⟨x.1, hxK⟩ hpos
                have hdu' : distK u huK + 1 = distK x.1 hxK := hdu
                by_cases hu_le : distK u huK + 1 ≤ ℓ₀
                · refine ⟨none, ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ _, huK, hu_le⟩, huv⟩,
                    ?_⟩
                  dsimp only [rankOpt]; omega
                · have huM : u ∈ M := Finset.mem_filter.mpr
                    ⟨Finset.mem_univ _, huK, by omega, by omega⟩
                  refine ⟨some ⟨u, huM⟩, huv, ?_⟩
                  dsimp only [rankOpt]; omega)
          have hOpt_card4 : 4 ≤ Fintype.card (Option M) := by
            rw [Fintype.card_option, Fintype.card_coe]; omega
          obtain ⟨H_opt, Map_opt, hle_Hopt, h2_Hopt, htri_Hopt⟩ :=
            exists_planarMap_triangulation (by omega : 3 ≤ Fintype.card (Option M)) hHcon_wagner
          let w_opt : Option M → ℝ := fun a ↦ match a with
            | none => 0
            | some x => w x.1
          have hw_opt_nn : ∀ a : Option M, 0 ≤ w_opt a := fun a ↦ by
            cases a with | none => exact le_rfl | some x => exact hw x.1
          obtain ⟨R_opt, _, hRopt_erase, hRopt_comp⟩ :=
            cotree_dual_tree_separator hOpt_card4 h2_Hopt Map_opt htri_Hopt
              (hTcon_le.trans hle_Hopt) hTcon_tree none (2 * m) hTcon_rad w_opt hw_opt_nn
          let R_M : Finset V := M.filter fun v ↦ ∃ hv : v ∈ M, (some ⟨v, hv⟩ : Option M) ∈ R_opt
          let R : Finset V := B_sep ∪ R_M
          have hR_ok : ∀ (C : (G.induce ((R : Set V)ᶜ)).ConnectedComponent) (comp : Finset V),
              (∀ v : V, v ∈ comp ↔ ∃ hv : v ∉ R,
                (G.induce ((R : Set V)ᶜ)).connectedComponentMk ⟨v, hv⟩ = C) →
              ∑ v ∈ comp, w v ≤ (1 / 2 : ℝ) * W := by
            intro C comp hcomp
            by_cases hemp : comp = ∅
            · rw [hemp, Finset.sum_empty]; linarith
            · obtain ⟨u₀, hu₀⟩ := Finset.nonempty_iff_ne_empty.mpr hemp
              obtain ⟨hu₀R, hu₀C⟩ := (hcomp u₀).mp hu₀
              by_cases hu₀M : u₀ ∈ M
              · have hu₀_notOpt : (some ⟨u₀, hu₀M⟩ : Option M) ∉ R_opt := fun h ↦
                  hu₀R (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hu₀M, hu₀M, h⟩))
                let CM := (H_opt.induce ((R_opt : Set (Option M))ᶜ)).connectedComponentMk
                  ⟨some ⟨u₀, hu₀M⟩, hu₀_notOpt⟩
                let compOpt := Finset.univ.filter fun a : Option M ↦ ∃ ha : a ∉ R_opt,
                  (H_opt.induce ((R_opt : Set (Option M))ᶜ)).connectedComponentMk ⟨a, ha⟩ = CM
                have hsum_le_opt : ∑ v ∈ comp, w v ≤ ∑ a ∈ compOpt, w_opt a := by
                  let φ : V → Option M := fun v ↦ if hv : v ∈ M then some ⟨v, hv⟩ else none
                  have hcomp_inM : ∀ v ∈ comp, ∃ hv : v ∈ M,
                      (some ⟨v, hv⟩ : Option M) ∈ compOpt := by
                    intro v hv
                    obtain ⟨hvR, hvC⟩ := (hcomp v).mp hv
                    obtain ⟨pw⟩ := ConnectedComponent.eq.mp (hu₀C.trans hvC.symm)
                    have hind : ∀ {a b : ((R : Set V)ᶜ : Set V)}
                        (p : (G.induce ((R : Set V)ᶜ)).Walk a b) (haM : a.1 ∈ M),
                        ∃ hbM : b.1 ∈ M, (H_opt.induce ((R_opt : Set (Option M))ᶜ)).Reachable
                          ⟨some ⟨a.1, haM⟩, fun h ↦ a.2 (Finset.mem_union_right _
                            (Finset.mem_filter.mpr ⟨haM, haM, h⟩))⟩
                          ⟨some ⟨b.1, hbM⟩, fun h ↦ b.2 (Finset.mem_union_right _
                            (Finset.mem_filter.mpr ⟨hbM, hbM, h⟩))⟩ := by
                      intro a b p
                      induction p with
                      | nil => intro haM; exact ⟨haM, Reachable.refl _⟩
                      | @cons a c b hac rest ih =>
                        intro haM
                        have hcM : c.1 ∈ M := (hno_cross_adj hac
                          (fun h ↦ a.2 (Finset.mem_union_left _ h))
                          (fun h ↦ c.2 (Finset.mem_union_left _ h))).1.mp haM
                        obtain ⟨hbM, hrest⟩ := ih hcM
                        have hstep : (H_opt.induce ((R_opt : Set (Option M))ᶜ)).Adj
                            ⟨some ⟨a.1, haM⟩, fun h ↦ a.2 (Finset.mem_union_right _
                              (Finset.mem_filter.mpr ⟨haM, haM, h⟩))⟩
                            ⟨some ⟨c.1, hcM⟩, fun h ↦ c.2 (Finset.mem_union_right _
                              (Finset.mem_filter.mpr ⟨hcM, hcM, h⟩))⟩ := hle_Hopt hac
                        exact ⟨hbM, hstep.reachable.trans hrest⟩
                    obtain ⟨hvM, hreachM⟩ := hind pw hu₀M
                    refine ⟨hvM, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
                      fun h ↦ hvR (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hvM, hvM, h⟩)),
                      ConnectedComponent.eq.mpr hreachM.symm⟩⟩
                  have himg_sub : comp.image φ ⊆ compOpt := by
                    intro a ha
                    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp ha
                    obtain ⟨hvM, hmem⟩ := hcomp_inM v hv
                    simp only [φ, hvM, ↓reduceDIte]; exact hmem
                  have hinj : Set.InjOn φ comp := by
                    intro x hx y hy hEq
                    obtain ⟨hxM, _⟩ := hcomp_inM x hx
                    obtain ⟨hyM, _⟩ := hcomp_inM y hy
                    simp only [φ, hxM, hyM, ↓reduceDIte] at hEq
                    exact congrArg Subtype.val (Option.some.inj hEq)
                  calc ∑ v ∈ comp, w v = ∑ v ∈ comp, w_opt (φ v) := by
                        refine Finset.sum_congr rfl fun v hv ↦ ?_
                        obtain ⟨hvM, _⟩ := hcomp_inM v hv
                        simp only [φ, hvM, ↓reduceDIte, w_opt]
                    _ = ∑ a ∈ comp.image φ, w_opt a := (Finset.sum_image hinj).symm
                    _ ≤ ∑ a ∈ compOpt, w_opt a :=
                        Finset.sum_le_sum_of_subset_of_nonneg himg_sub (fun a _ _ ↦ hw_opt_nn a)
                have hsum_wopt : ∑ a : Option M, w_opt a ≤ W := by
                  rw [Fintype.sum_option]
                  have h1 : w_opt none + ∑ x : M, w_opt (some x) = ∑ v ∈ M, w v := by
                    simp [w_opt, Finset.sum_attach]
                  rw [h1]
                  exact Finset.sum_le_univ_sum_of_nonneg hw
                have hbound := hRopt_comp CM compOpt (fun a ↦ by simp [compOpt])
                linarith
              · exact hcomp_outside_M R Finset.subset_union_left C comp hcomp ⟨u₀, hu₀, hu₀M⟩
          obtain ⟨P, Q, hPQ, hPR, hQR, hunion, hno_edge, hwP, hwQ⟩ :=
            partition_from_half_separator G w hw R hR_ok
          have hcard_R : (R.card : ℝ) ≤ 8 * Real.sqrt (n : ℝ) := by
            have hRM_card : R_M.card ≤ (R_opt.erase none).card := by
              refine Finset.card_le_card_of_injOn
                (fun v ↦ if hv : v ∈ M then some ⟨v, hv⟩ else none) ?_ ?_
              · intro v hv
                obtain ⟨hvM, _, hmem⟩ := Finset.mem_filter.mp hv
                simp only [hvM, ↓reduceDIte]
                exact Finset.mem_erase.mpr ⟨Option.some_ne_none _, hmem⟩
              · intro x hx y hy hEq
                have hxM := (Finset.mem_filter.mp hx).1
                have hyM := (Finset.mem_filter.mp hy).1
                simp only [hxM, hyM, ↓reduceDIte] at hEq
                exact congrArg Subtype.val (Option.some.inj hEq)
            have hR_le : R.card ≤ 8 * m := by
              have hB_le : B_sep.card ≤ 2 * m :=
                (Finset.card_union_le _ _).trans (by omega)
              have h1 := (Finset.card_union_le B_sep R_M).trans (Nat.add_le_add hB_le hRM_card)
              dsimp only [R]; omega
            have hR_real : (R.card : ℝ) ≤ 8 * (m : ℝ) := by exact_mod_cast hR_le
            linarith
          exact ⟨P, Q, R, hPQ, hPR, hQR, hunion, hcard_R, hno_edge, hwP, hwQ⟩
  · push Not at hheavy
    by_cases hmid : ∃ C : G.ConnectedComponent, (1 / 3 : ℝ) * W ≤ ∑ v ∈ compV C, w v
    · obtain ⟨C₀, hC₀_ge⟩ := hmid
      have hC₀_le : ∑ v ∈ compV C₀, w v ≤ (2 / 3 : ℝ) * W := hheavy C₀
      let P := compV C₀
      let Q := Finset.univ \ P
      refine ⟨P, Q, ∅, disjoint_sdiff_self_right, Finset.disjoint_empty_right _,
        Finset.disjoint_empty_right _, by simp [Q], by simp, ?_, hC₀_le, ?_⟩
      · intro u hu v hv huv
        have hvP : v ∈ P := Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          (ConnectedComponent.eq.mpr huv.symm.reachable).trans (Finset.mem_filter.mp hu).2⟩
        exact (Finset.mem_sdiff.mp hv).2 hvP
      · have hsplit := Finset.sum_sdiff (Finset.subset_univ P) (f := w)
        change ∑ v ∈ Q, w v + ∑ v ∈ P, w v = W at hsplit
        linarith
    · push Not at hmid
      have hR_ok : ∀ (C : (G.induce ((∅ : Finset V) : Set V)ᶜ).ConnectedComponent)
          (comp : Finset V),
          (∀ v : V, v ∈ comp ↔ ∃ hv : v ∉ (∅ : Finset V),
            (G.induce ((∅ : Finset V) : Set V)ᶜ).connectedComponentMk ⟨v, hv⟩ = C) →
          ∑ v ∈ comp, w v ≤ (1 / 2 : ℝ) * W := by
        intro C comp hcomp
        by_cases hemp : comp = ∅
        · rw [hemp, Finset.sum_empty]; linarith
        · obtain ⟨u₀, hu₀⟩ := Finset.nonempty_iff_ne_empty.mpr hemp
          obtain ⟨_, hu₀C⟩ := (hcomp u₀).mp hu₀
          have hsub : comp ⊆ compV (G.connectedComponentMk u₀) := by
            intro v hv
            obtain ⟨_, hvC⟩ := (hcomp v).mp hv
            obtain ⟨pw⟩ := ConnectedComponent.eq.mp (hu₀C.trans hvC.symm)
            have hreach : G.Reachable u₀ v := ⟨pw.map ⟨Subtype.val, fun h ↦ h⟩⟩
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, ConnectedComponent.eq.mpr hreach.symm⟩
          have h1 := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun v _ _ ↦ hw v)
          have h2 := hmid (G.connectedComponentMk u₀)
          linarith
      obtain ⟨P, Q, hPQ, hPR, hQR, hunion, hno_edge, hwP, hwQ⟩ :=
        partition_from_half_separator G w hw ∅ hR_ok
      exact ⟨P, Q, ∅, hPQ, hPR, hQR, hunion, by simp, hno_edge, hwP, hwQ⟩

/-- **Theorem 2 (`thm4`, `main.tex` lines 447–453; Lipton–Tarjan 1979 / Alon–Seymour–Thomas 1994)**:
Every finite topologically planar vertex-weighted graph `G` on `V` with nonnegative weights
`w : V → ℝ` admits a partition of `V` into pairwise disjoint `P, Q, R : Finset V` such that:
- `P ∪ Q ∪ R = Finset.univ`;
- `(R.card : ℝ) ≤ 8 * Real.sqrt (Fintype.card V : ℝ)` (`|R| = O(√|V|)`);
- there is no edge of `G` between `P` and `Q`;
- `∑ v ∈ P, w v ≤ (2 / 3) * ∑ v : V, w v` and `∑ v ∈ Q, w v ≤ (2 / 3) * ∑ v : V, w v`. -/
theorem planar_weighted_separator {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (hG : G.IsTopologicallyPlanar)
    (w : V → ℝ) (hw : ∀ v : V, 0 ≤ w v) :
    ∃ P Q R : Finset V,
      Disjoint P Q ∧ Disjoint P R ∧ Disjoint Q R ∧
      P ∪ Q ∪ R = Finset.univ ∧
      (R.card : ℝ) ≤ 8 * Real.sqrt (Fintype.card V : ℝ) ∧
      (∀ u ∈ P, ∀ v ∈ Q, ¬ G.Adj u v) ∧
      ∑ v ∈ P, w v ≤ (2 / 3 : ℝ) * ∑ v : V, w v ∧
      ∑ v ∈ Q, w v ≤ (2 / 3 : ℝ) * ∑ v : V, w v :=
  planar_weighted_separator_of_isWagnerPlanar G (isWagnerPlanar_of_isTopologicallyPlanar hG) w hw

end Theorem2

end Papers.arxiv_2103_05931

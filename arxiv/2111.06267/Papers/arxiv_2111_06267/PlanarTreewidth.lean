module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ajinkya Gaikwad, Soumen Maity, "The
   Harmless Set Problem", arXiv:2111.06267, https://arxiv.org/abs/2111.06267. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.GraphMinor.Treewidth
public import PaperLib.GroupTheory.GeometricGroupTheory.GraphMinor

import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Combinatorics.SimpleGraph.Metric
import PaperLib.Combinatorics.GraphMinor.Contraction
import PaperLib.Combinatorics.SimpleGraph.RootedTree
import PaperLib.Combinatorics.StructuralDecomposition.NearTriangulation
import PaperLib.Combinatorics.StructuralDecomposition.PlanarMapChord
import PaperLib.Combinatorics.StructuralDecomposition.PlanarMapSurgery
import PaperLib.Combinatorics.StructuralDecomposition.PlanarTwoSum
import PaperLib.Combinatorics.StructuralDecomposition.ThomassenPlanarMap
import PaperLib.Combinatorics.StructuralDecomposition.WagnerEdgeSurgery
import PaperLib.Combinatorics.StructuralDecomposition.WagnerPlanarMap

/-!
# Section 7 (Treewidth Bound): Diameter-to-Treewidth Bound on Finite Planar Graphs

This module proves the radius-to-treewidth bound on finite Wagner-planar graphs, used in
Section 7 (`main.tex:1665–1667`) of Gaikwad & Maity:

* `IsWagnerPlanar.hasTreewidthLe_of_dist_le`: every finite connected Wagner-planar graph `G`
  with root `r` satisfying `∀ v, G.dist r v ≤ d` has `G.HasTreewidthLe (3 * d + 2)`.
* `IsWagnerPlanar.hasTreewidthLe_of_reachable_dist_le`: component-wise lifting for possibly
  disconnected finite Wagner-planar graphs (`∀ u v, G.Reachable u v → G.dist u v ≤ d` implies
  `G.HasTreewidthLe (3 * d + 2)`).
* `IsWagnerPlanar.hasTreewidthLe_eighteen_mul`: for `1 ≤ k`, if every reachable pair satisfies
  `G.dist u v < 6 * k`, then `G.HasTreewidthLe (18 * k)`.
-/

@[expose] public section

namespace Papers.arxiv_2111_06267

open SimpleGraph

/-! ### Part 1: Edge-Maximal 2-Connected Planar Supergraph Has All Faces of Length ≤ 3 -/

section PlanarTriangulation

private lemma addEdgeGraph_ncard_lt {V : Type*} [Finite V]
    (H : SimpleGraph V) {u v : V} (hne : u ≠ v) (hnadj : ¬ H.Adj u v) :
    H.edgeSet.ncard < (addEdgeGraph H u v).edgeSet.ncard := by
  classical
  let _ : DecidableRel H.Adj := Classical.decRel _
  let _ : DecidableRel (addEdgeGraph H u v).Adj := Classical.decRel _
  refine Set.ncard_lt_ncard (Set.ssubset_iff_subset_ne.mpr ⟨fun e he ↦ ?_, fun heq ↦ ?_⟩)
    (Set.toFinite _)
  · induction e using Sym2.ind with | _ a b =>
    exact le_addEdgeGraph H u v he
  · have hmem : s(u, v) ∈ (addEdgeGraph H u v).edgeSet := addEdgeGraph_adj_of_ne H hne
    rw [← heq] at hmem; exact hnadj hmem

private lemma exists_planar_triangulation_of_isWagnerPlanar {V : Type*} [Finite V]
    {G : SimpleGraph V} (hcard3 : 3 ≤ Nat.card V) (hplan : G.IsWagnerPlanar) :
    ∃ (H : SimpleGraph V) (M : PlanarMap H),
      G ≤ H ∧ H.IsVertexConnected 2 ∧
      ∀ d : H.Dart, ∃ m ≤ 3, (M.facePerm ^ m) d = d ∧
        ∀ d' : H.Dart, M.SameFace d d' → ∃ i < m, (M.facePerm ^ i) d = d' := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  obtain ⟨H₀, hGH₀, hWH₀, h2H₀⟩ := exists_twoConnected_isWagnerPlanar_sup hcard3 hplan
  obtain ⟨H₁, hH₀₁, _, h2H₁, ⟨M₁⟩⟩ :=
    exists_planarMap_supergraph_of_isWagnerPlanar_twoConnected h2H₀ hWH₀
  let S : Finset (SimpleGraph V) :=
    Finset.univ.filter fun K : SimpleGraph V ↦
      G ≤ K ∧ K.IsVertexConnected 2 ∧ Nonempty (PlanarMap K)
  have hH₁_mem : H₁ ∈ S :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, hGH₀.trans hH₀₁, h2H₁, ⟨M₁⟩⟩
  obtain ⟨H, hHS, hmax⟩ := S.exists_max_image (fun K : SimpleGraph V ↦ K.edgeSet.ncard)
    ⟨H₁, hH₁_mem⟩
  obtain ⟨hGH, h2H, ⟨MH⟩⟩ := (Finset.mem_filter.mp hHS).2
  refine ⟨H, MH, hGH, h2H, fun d₀ ↦ ?_⟩
  obtain ⟨m, _, hpow_m, _, hc_inj, _, hsame⟩ := MH.exists_faceCycle_enum h2H d₀
  by_cases hm3 : m ≤ 3
  · refine ⟨m, hm3, hpow_m, fun d' hd' ↦ ?_⟩
    obtain ⟨⟨i, hi⟩, rfl⟩ := (hsame d').mp hd'
    exact ⟨i, hi, rfl⟩
  · exfalso
    have hm4 : 4 ≤ m := by omega
    let d₁ := MH.facePerm d₀
    let d₂ := (MH.facePerm ^ 2) d₀
    let d₃ := (MH.facePerm ^ 3) d₀
    have hne02 : d₀.fst ≠ d₂.fst := fun heq ↦ by
      have hi : (⟨0, by omega⟩ : Fin m) = ⟨2, by omega⟩ := hc_inj (by simpa [d₂] using heq)
      have hval := congrArg Fin.val hi; simp at hval
    have hne13 : d₁.fst ≠ d₃.fst := fun heq ↦ by
      have hi : (⟨1, by omega⟩ : Fin m) = ⟨3, by omega⟩ := hc_inj (by simpa [d₁, d₃] using heq)
      have hval := congrArg Fin.val hi; simp at hval
    have hne30 : d₃ ≠ d₀ := fun heq ↦ by
      have hfst : d₃.fst = d₀.fst := congrArg (fun d : H.Dart ↦ d.fst) heq
      have hi : (⟨3, by omega⟩ : Fin m) = ⟨0, by omega⟩ := hc_inj (by simpa [d₃] using hfst)
      have hval := congrArg Fin.val hi; simp at hval
    have hstep : ∀ {a b : H.Dart}, MH.SameFace a b → a.fst ≠ b.fst → ¬ H.Adj a.fst b.fst →
        False := fun {a b} hface hne hnadj ↦ by
      let H' := addEdgeGraph H a.fst b.fst
      let M' := MH.addChord hface hne hnadj
      have h2' : H'.IsVertexConnected 2 :=
        isVertexConnected_two_of_le (le_addEdgeGraph H a.fst b.fst) h2H
      have hmem' : H' ∈ S := Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, hGH.trans (le_addEdgeGraph H a.fst b.fst), h2', ⟨M'⟩⟩
      have hlt := addEdgeGraph_ncard_lt H hne hnadj
      have hle := hmax H' hmem'
      dsimp only [H'] at hle
      omega
    by_cases hadj02 : H.Adj d₀.fst d₂.fst
    · have hnadj13 : ¬ H.Adj d₁.fst d₃.fst := MH.not_adj_of_face_quad h2H hne30 hadj02
      have hface13 : MH.SameFace d₁ d₃ := ⟨2, by
        rw [zpow_two, Equiv.Perm.mul_apply]
        simp [d₁, d₃, pow_succ', Equiv.Perm.mul_apply]⟩
      exact hstep hface13 hne13 hnadj13
    · exact hstep ⟨2, rfl⟩ hne02 hadj02

end PlanarTriangulation

/-! ### Part 2: BFS Shortest-Path Spanning Tree and Sector Bridge Cut -/

section BFSSpanningTree

private lemma exists_parent_of_ne {V : Type*} {H : SimpleGraph V}
    (hconn : H.Connected) (r v : V) (hvr : v ≠ r) :
    ∃ p : V, H.Adj v p ∧ H.dist r p + 1 = H.dist r v := by
  obtain ⟨w, hw_len⟩ := hconn.exists_walk_length_eq_dist r v
  cases hrev : w.reverse with
  | nil =>
    have h0 : w.length = 0 := by rw [← Walk.length_reverse, hrev, Walk.length_nil]
    cases w
    · exact (hvr rfl).elim
    · simp at h0
  | @cons _ p _ hpv q =>
    refine ⟨p, hpv, ?_⟩
    have hq_len : q.length + 1 = H.dist r v := by
      rw [← hw_len, ← Walk.length_reverse w, hrev, Walk.length_cons]
    have hdist_le : H.dist r p ≤ q.length := by
      simpa [Walk.length_reverse] using H.dist_le q.reverse
    have hdist_ge : H.dist r v ≤ H.dist r p + 1 := by
      obtain ⟨q', hq'_len⟩ := hconn.exists_walk_length_eq_dist r p
      simpa [hq'_len] using H.dist_le (q'.concat hpv.symm)
    omega

private noncomputable def bfsParent {V : Type*} {H : SimpleGraph V}
    (hconn : H.Connected) (r v : V) : V :=
  by classical exact if h : v = r then r else (exists_parent_of_ne hconn r v h).choose

private lemma bfsParent_spec {V : Type*} {H : SimpleGraph V} (hconn : H.Connected)
    {r v : V} (hvr : v ≠ r) :
    H.Adj v (bfsParent hconn r v) ∧ H.dist r (bfsParent hconn r v) + 1 = H.dist r v := by
  classical
  simp only [bfsParent, hvr, ↓reduceDIte]
  exact (exists_parent_of_ne hconn r v hvr).choose_spec

private noncomputable def bfsTree {V : Type*} {H : SimpleGraph V}
    (hconn : H.Connected) (r : V) : SimpleGraph V where
  Adj u v := (u ≠ r ∧ bfsParent hconn r u = v) ∨ (v ≠ r ∧ bfsParent hconn r v = u)
  symm := ⟨fun _ _ ↦ Or.symm⟩
  loopless := ⟨fun v h ↦ by
    rcases h with ⟨hvr, hp⟩ | ⟨hvr, hp⟩ <;> exact (bfsParent_spec hconn hvr).1.ne hp.symm⟩

private lemma bfsTree_le {V : Type*} {H : SimpleGraph V} (hconn : H.Connected)
    (r : V) : bfsTree hconn r ≤ H := by
  rintro u v (⟨hvr, rfl⟩ | ⟨hvr, rfl⟩)
  · exact (bfsParent_spec hconn hvr).1
  · exact (bfsParent_spec hconn hvr).1.symm

private lemma bfsTree_walk_dist_le {V : Type*} {H : SimpleGraph V}
    (hconn : H.Connected) (r : V) :
    ∀ (n : ℕ) (v : V), H.dist r v = n →
      ∃ p : (bfsTree hconn r).Walk r v, p.length ≤ n := by
  intro n
  induction n with
  | zero =>
    intro v hv
    have heq : r = v := (hconn.dist_eq_zero_iff).mp hv
    subst heq
    exact ⟨.nil, le_rfl⟩
  | succ n ih =>
    intro v hv
    have hvr : v ≠ r := fun heq ↦ by subst heq; simp at hv
    obtain ⟨_, hdist_p⟩ := bfsParent_spec hconn hvr
    have hp_dist : H.dist r (bfsParent hconn r v) = n := by omega
    obtain ⟨q, hq_len⟩ := ih _ hp_dist
    have hadj : (bfsTree hconn r).Adj (bfsParent hconn r v) v := Or.inr ⟨hvr, rfl⟩
    exact ⟨q.concat hadj, by simpa using Nat.succ_le_succ hq_len⟩

private lemma bfsTree_isTree {V : Type*} [Finite V] {H : SimpleGraph V} (hconn : H.Connected)
    (r : V) : (bfsTree hconn r).IsTree := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  let T := bfsTree hconn r
  have : Nonempty V := ⟨r⟩
  have hT_conn : T.Connected := ⟨fun u v ↦ by
    obtain ⟨pu, _⟩ := bfsTree_walk_dist_le hconn r (H.dist r u) u rfl
    obtain ⟨pv, _⟩ := bfsTree_walk_dist_le hconn r (H.dist r v) v rfl
    exact ⟨pu.reverse.append pv⟩⟩
  refine isTree_iff_connected_and_card.mpr ⟨hT_conn, ?_⟩
  let f : {v : V // v ≠ r} → T.edgeSet := fun ⟨v, hv⟩ ↦
    ⟨s(v, bfsParent hconn r v), Or.inl ⟨hv, rfl⟩⟩
  have hbij : Function.Bijective f := by
    refine ⟨?_, ?_⟩
    · rintro ⟨v₁, hv₁⟩ ⟨v₂, hv₂⟩ heq
      have hs : s(v₁, bfsParent hconn r v₁) = s(v₂, bfsParent hconn r v₂) :=
        congrArg Subtype.val heq
      rcases Sym2.eq_iff.mp hs with ⟨h1, _⟩ | ⟨h1, h2⟩
      · exact Subtype.ext h1
      · exfalso
        have hd1 := (bfsParent_spec hconn hv₁).2
        have hd2 := (bfsParent_spec hconn hv₂).2
        rw [h2, h1] at hd1; omega
    · rintro ⟨e, he⟩
      induction e using Sym2.ind with | _ u v =>
      rcases he with ⟨hu, hp⟩ | ⟨hv, hp⟩
      · exact ⟨⟨u, hu⟩, Subtype.ext (by simp [f, hp])⟩
      · exact ⟨⟨v, hv⟩, Subtype.ext (by simp [f, hp, Sym2.eq_swap])⟩
  have hcard_eq : Nat.card {v : V // v ≠ r} = Nat.card T.edgeSet :=
    Nat.card_congr (Equiv.ofBijective f hbij)
  have hpart : ({v : V // v ≠ r} ⊕ Unit) ≃ V :=
    { toFun := Sum.elim Subtype.val (fun _ ↦ r)
      invFun := fun v ↦ if h : v = r then .inr () else .inl ⟨v, h⟩
      left_inv := by rintro (⟨v, hv⟩ | ⟨⟩) <;> simp [*]
      right_inv := fun v ↦ by by_cases h : v = r <;> simp [h] }
  have hpart_card : Nat.card {v : V // v ≠ r} + Nat.card Unit = Nat.card V := by
    rw [← Nat.card_sum]; exact Nat.card_congr hpart
  have hunit : Nat.card Unit = 1 := Nat.card_unique
  change Nat.card T.edgeSet + 1 = Nat.card V
  rw [← hcard_eq, ← hunit, hpart_card]

private lemma bfsTree_dist_le {V : Type*} {H : SimpleGraph V} (hconn : H.Connected)
    (r v : V) : (bfsTree hconn r).dist r v ≤ H.dist r v := by
  obtain ⟨p, hp⟩ := bfsTree_walk_dist_le hconn r (H.dist r v) v rfl
  exact ((bfsTree hconn r).dist_le p).trans hp

private lemma sector_compl_support_subset {V : Type*} {T : SimpleGraph V} (hT : T.IsTree)
    {r v a b : V} (ha : a ∉ hT.sector r v) (hb : b ∉ hT.sector r v) :
    ∀ z ∈ (hT.uniquePath a b).support, z ∉ hT.sector r v := by
  have hvr : v ≠ r := fun heq ↦ ha (by simp [heq])
  have hpre : (T.induce (hT.sector r v)ᶜ).Preconnected := by
    have hanc : ∀ x ∉ hT.sector r v, ∀ w ∈ (hT.uniquePath r x).support, w ∉ hT.sector r v :=
      fun x hx w hw_supp hw_sec ↦ hx (hT.isAncestor_trans hw_sec hw_supp)
    intro ⟨x, hx⟩ ⟨y, hy⟩
    have hr_not : r ∉ hT.sector r v := fun hv_sec ↦ hvr (hT.isAncestor_root_iff.mp hv_sec)
    let px : (T.induce (hT.sector r v)ᶜ).Walk ⟨r, hr_not⟩ ⟨x, hx⟩ :=
      (hT.uniquePath r x).induce (hT.sector r v)ᶜ (hanc x hx)
    let py : (T.induce (hT.sector r v)ᶜ).Walk ⟨r, hr_not⟩ ⟨y, hy⟩ :=
      (hT.uniquePath r y).induce (hT.sector r v)ᶜ (hanc y hy)
    exact ⟨px.reverse.append py⟩
  exact fun z hz ↦ (hT.preconnected_induce_iff_forall_isPath_subset.mp hpre) ha hb
    (hT.uniquePath_isPath a b) hz

private lemma sector_connected {V : Type*} {T : SimpleGraph V} (hT : T.IsTree) (r v : V) :
    (T.induce (hT.sector r v)).Connected := by
  have hmem : ∀ x ∈ hT.sector r v, ∀ w ∈ (hT.uniquePath v x).support, w ∈ hT.sector r v := by
    intro x hx w hw
    rw [hT.mem_sector_iff, hT.isAncestor_iff_dist_add_dist_eq] at hx ⊢
    have hvw := hT.dist_add_dist_eq_of_mem_uniquePath_support hw
    have htr1 := hT.connected.dist_triangle (u := r) (v := w) (w := x)
    have htr2 := hT.connected.dist_triangle (u := r) (v := v) (w := w)
    omega
  have hpre : (T.induce (hT.sector r v)).Preconnected := fun ⟨x, hx⟩ ⟨y, hy⟩ ↦ by
    let px : (T.induce (hT.sector r v)).Walk ⟨v, hT.self_mem_sector r v⟩ ⟨x, hx⟩ :=
      (hT.uniquePath v x).induce (hT.sector r v) (hmem x hx)
    let py : (T.induce (hT.sector r v)).Walk ⟨v, hT.self_mem_sector r v⟩ ⟨y, hy⟩ :=
      (hT.uniquePath v y).induce (hT.sector r v) (hmem y hy)
    exact ⟨px.reverse.append py⟩
  exact (connected_iff _).mpr ⟨hpre, ⟨⟨v, hT.self_mem_sector r v⟩⟩⟩

end BFSSpanningTree

/-! ### Part 3: Dual Spanning Tree and Cut Parity -/

section DualSpanningTree

private def dartFace {V : Type*} {H : SimpleGraph V} (M : PlanarMap H) (d : H.Dart) :
    Quotient (Equiv.Perm.SameCycle.setoid M.facePerm) := ⟦d⟧

private lemma dartFace_facePerm {V : Type*} {H : SimpleGraph V} (M : PlanarMap H)
    (d : H.Dart) : dartFace M (M.facePerm d) = dartFace M d :=
  Quotient.sound (Equiv.Perm.SameCycle.symm ⟨1, rfl⟩)

private lemma dartFace_rot {V : Type*} {H : SimpleGraph V} (M : PlanarMap H)
    (d : H.Dart) : dartFace M (M.rot d) = dartFace M d.symm := by
  have h : M.facePerm d.symm = M.rot d := by change M.rot d.symm.symm = M.rot d; simp
  rw [← h, dartFace_facePerm]

private lemma sameFace_not_symm {V : Type*} [Finite V] {H : SimpleGraph V}
    (h2 : H.IsVertexConnected 2) (M : PlanarMap H) (d : H.Dart) :
    ¬ M.SameFace d d.symm := by
  intro hsf
  obtain ⟨m, hm3, _, _, hc_inj, _, hsame⟩ := M.exists_faceCycle_enum h2 d
  obtain ⟨⟨j, hj⟩, hj_eq⟩ := (hsame d.symm).mp hsf
  have hj1 : (⟨j, hj⟩ : Fin m) = ⟨1, by omega⟩ := hc_inj (by
    change ((M.facePerm ^ j) d).fst = (M.facePerm d).fst
    rw [hj_eq, M.facePerm_fst]; rfl)
  have hj_val : j = 1 := congrArg Fin.val hj1
  subst hj_val
  have hfp : M.facePerm d = d.symm := by simpa using hj_eq
  have h2_eq : (⟨2, by omega⟩ : Fin m) = ⟨0, by omega⟩ := hc_inj (by
    change ((M.facePerm ^ 2) d).fst = ((M.facePerm ^ 0) d).fst
    rw [pow_two, Equiv.Perm.mul_apply, hfp, M.facePerm_fst]; simp)
  have hval := congrArg Fin.val h2_eq; simp at hval

private lemma even_card_perm_flips {α : Type*} [Finite α] (σ : Equiv.Perm α)
    (f : α → Bool) : Even (Nat.card {x : α // f x ≠ f (σ x)}) := by
  classical
  let _ : Fintype α := Fintype.ofFinite α
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  let g : α → ZMod 2 := fun x ↦ if f x then 1 else 0
  have hsum : ∑ x : α, (g x + g (σ x)) = 0 := by
    rw [Finset.sum_add_distrib, Equiv.sum_comp σ g]
    have h2 : ∀ a : ZMod 2, a + a = 0 := by decide
    simp [h2]
  have hflt : (∑ x : α, (g x + g (σ x))).val =
      (Finset.univ.filter fun x : α ↦ f x ≠ f (σ x)).card % 2 := by
    have hpt : ∀ x : α, g x + g (σ x) = if f x ≠ f (σ x) then (1 : ZMod 2) else 0 := fun x ↦ by
      dsimp only [g]; cases f x <;> cases f (σ x) <;> decide
    simp_rw [hpt, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one, ZMod.val_natCast]
  rw [hsum, ZMod.val_zero] at hflt
  obtain ⟨k, hk⟩ := Nat.dvd_of_mod_eq_zero hflt.symm
  exact ⟨k, by omega⟩

private def dualCutEdgeSet {V : Type*} {H : SimpleGraph V} (M : PlanarMap H)
    (A : Set (Quotient (Equiv.Perm.SameCycle.setoid M.facePerm))) : Set (Sym2 V) :=
  {e ∈ H.edgeSet | ∃ d : H.Dart, d.edge = e ∧ (dartFace M d ∈ A ↔ dartFace M d.symm ∉ A)}

private lemma even_degree_dualCutEdgeSet {V : Type*} [Fintype V] {H : SimpleGraph V}
    (M : PlanarMap H)
    (A : Set (Quotient (Equiv.Perm.SameCycle.setoid M.facePerm)))
    [DecidableRel (SimpleGraph.fromEdgeSet (dualCutEdgeSet M A)).Adj] (v : V) :
    Even ((SimpleGraph.fromEdgeSet (dualCutEdgeSet M A)).degree v) := by
  classical
  let Dv := {d : H.Dart // d.fst = v}
  let σ : Equiv.Perm Dv :=
    { toFun := fun ⟨d, hd⟩ ↦ ⟨M.rot d, (M.rot_fst d).trans hd⟩
      invFun := fun ⟨d, hd⟩ ↦ ⟨M.rot.symm d, by
        have h1 := M.rot_fst (M.rot.symm d)
        rw [M.rot.apply_symm_apply] at h1
        exact h1.symm.trans hd⟩
      left_inv := fun ⟨d, _⟩ ↦ Subtype.ext (M.rot.symm_apply_apply d)
      right_inv := fun ⟨d, _⟩ ↦ Subtype.ext (M.rot.apply_symm_apply d) }
  let f : Dv → Bool := fun ⟨d, _⟩ ↦ decide (dartFace M d ∈ A)
  have hev := even_card_perm_flips σ f
  let K := SimpleGraph.fromEdgeSet (dualCutEdgeSet M A)
  let φ : {x : Dv // f x ≠ f (σ x)} → K.neighborSet v := fun ⟨⟨d, hd⟩, hne⟩ ↦
    ⟨d.snd, by
      rw [mem_neighborSet, fromEdgeSet_adj]
      have hdiff : dartFace M d ∈ A ↔ dartFace M d.symm ∉ A := by
        change decide (dartFace M d ∈ A) ≠ decide (dartFace M (M.rot d) ∈ A) at hne
        rw [dartFace_rot] at hne
        by_cases h1 : dartFace M d ∈ A <;> by_cases h2 : dartFace M d.symm ∈ A <;> simp_all
      exact ⟨⟨hd ▸ d.adj, ⟨d, hd ▸ rfl, hdiff⟩⟩, hd ▸ d.adj.ne⟩⟩
  have hbij : Function.Bijective φ := by
    refine ⟨?_, ?_⟩
    · rintro ⟨⟨d₁, hd₁⟩, _⟩ ⟨⟨d₂, hd₂⟩, _⟩ heq
      have hsnd : d₁.snd = d₂.snd := congrArg Subtype.val heq
      exact Subtype.ext (Subtype.ext (Dart.ext _ _ (Prod.ext (hd₁.trans hd₂.symm) hsnd)))
    · rintro ⟨w, hw⟩
      rw [mem_neighborSet, fromEdgeSet_adj] at hw
      obtain ⟨⟨hvw, d, hd_eq, hdiff⟩, _⟩ := hw
      let dw : H.Dart := ⟨(v, w), hvw⟩
      have hdiff_dw : dartFace M dw ∈ A ↔ dartFace M dw.symm ∉ A := by
        have hpair : d = dw ∨ d = dw.symm := (dart_edge_eq_iff d dw).mp hd_eq
        rcases hpair with rfl | rfl
        · exact hdiff
        · rw [Dart.symm_symm] at hdiff; tauto
      refine ⟨⟨⟨dw, rfl⟩, ?_⟩, rfl⟩
      change decide (dartFace M dw ∈ A) ≠ decide (dartFace M (M.rot dw) ∈ A)
      rw [dartFace_rot]
      by_cases h1 : dartFace M dw ∈ A <;> by_cases h2 : dartFace M dw.symm ∈ A <;> simp_all
  have hcard : Nat.card {x : Dv // f x ≠ f (σ x)} = Nat.card (K.neighborSet v) :=
    Nat.card_congr (Equiv.ofBijective φ hbij)
  have hnc : ((fromEdgeSet (dualCutEdgeSet M A)).neighborFinset v).card =
      Nat.card (K.neighborSet v) := by
    rw [← Set.ncard_coe_finset, SimpleGraph.coe_neighborFinset, Nat.card_coe_set_eq]
  rw [← SimpleGraph.card_neighborFinset_eq_degree, hnc, ← hcard]
  exact hev

private lemma dart_same_side_of_dualCut_empty {V : Type*} {H : SimpleGraph V} (hconn : H.Connected)
    (M : PlanarMap H)
    (A : Set (Quotient (Equiv.Perm.SameCycle.setoid M.facePerm)))
    (hempty : dualCutEdgeSet M A = ∅) (d₁ d₂ : H.Dart) :
    dartFace M d₁ ∈ A ↔ dartFace M d₂ ∈ A := by
  have hsym : ∀ d : H.Dart, dartFace M d ∈ A ↔ dartFace M d.symm ∈ A := fun d ↦ by
    by_contra hnot
    have hmem : d.edge ∈ dualCutEdgeSet M A := ⟨d.edge_mem, d, rfl, by tauto⟩
    rw [hempty] at hmem; exact hmem
  have hrot_pres : ∀ d : H.Dart, dartFace M (M.rot d) ∈ A ↔ dartFace M d ∈ A := fun d ↦ by
    rw [dartFace_rot]; exact (hsym d).symm
  have hpow_rot : ∀ (k : ℤ) (a : H.Dart),
      dartFace M ((M.rot ^ k) a) ∈ A ↔ dartFace M a ∈ A := fun k a ↦ by
    induction k using Int.induction_on with
    | zero => rfl
    | succ n ih =>
      rw [add_comm, zpow_add, zpow_one, Equiv.Perm.mul_apply, hrot_pres, ih]
    | pred n ih =>
      have h1 : M.rot ((M.rot ^ (-(n : ℤ) - 1)) a) = (M.rot ^ (-(n : ℤ))) a := by
        change (M.rot ^ (1 : ℤ) * M.rot ^ (-(n : ℤ) - 1)) a = _
        rw [← zpow_add, show (1 : ℤ) + (-(n : ℤ) - 1) = -(n : ℤ) by omega]
      rw [← h1, hrot_pres] at ih; exact ih
  have hfst_pres : ∀ a b : H.Dart, a.fst = b.fst → (dartFace M a ∈ A ↔ dartFace M b ∈ A) := by
    intro a b hab
    obtain ⟨k, hk⟩ := M.sameCycle_of_fst_eq _ _ hab
    rw [← hk]
    exact (hpow_rot k a).symm
  obtain ⟨w⟩ := hconn d₁.fst d₂.fst
  suffices hwalk : ∀ {u v : V} (p : H.Walk u v) (da db : H.Dart),
      da.fst = u → db.fst = v → (dartFace M da ∈ A ↔ dartFace M db ∈ A) from
    hwalk w d₁ d₂ rfl rfl
  intro u v p
  induction p with
  | nil => intro da db ha hb; exact hfst_pres da db (ha.trans hb.symm)
  | @cons u x v hux q ih =>
    intro da db ha hb
    let dux : H.Dart := ⟨(u, x), hux⟩
    exact (hfst_pres da dux ha).trans ((hsym dux).trans (ih dux.symm db rfl hb))

private lemma not_all_even_degree_of_acyclic_ne_bot {V : Type*} [Fintype V]
    {K T : SimpleGraph V} [DecidableRel K.Adj] (hle : K ≤ T) (hT : T.IsTree)
    (hne : K ≠ ⊥) : ∃ v : V, ¬ Even (K.degree v) := by
  classical
  by_contra hall
  push Not at hall
  let S : Finset ℕ := (Finset.range (Fintype.card V + 1)).filter fun n ↦
    ∃ u w : V, ∃ p : K.Walk u w, p.IsPath ∧ p.length = n
  have h1S : 1 ∈ S := by
    have hex : ∃ a b : V, K.Adj a b := by
      by_contra hnone; push Not at hnone
      apply hne; ext a b; simp [hnone a b]
    obtain ⟨a, b, hab⟩ := hex
    have hcard2 : 2 ≤ Fintype.card V :=
      Fintype.one_lt_card_iff.mpr ⟨a, b, hab.ne⟩
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), a, b, Walk.cons hab .nil,
      by simp [Walk.isPath_def, hab.ne], rfl⟩
  let M := S.max' ⟨1, h1S⟩
  have hM_ge : 1 ≤ M := S.le_max' 1 h1S
  obtain ⟨u, w, p, hp, hplen⟩ := (Finset.mem_filter.mp (S.max'_mem ⟨1, h1S⟩)).2
  cases hp_rev : p.reverse with
  | nil =>
    have hlen0 : p.length = 0 := by rw [← Walk.length_reverse, hp_rev, Walk.length_nil]
    omega
  | @cons _ prev _ hw_prev q_rev =>
    have hdeg_pos : 0 < K.degree w :=
      Finset.card_pos.mpr ⟨prev, (K.mem_neighborFinset w prev).mpr hw_prev⟩
    have hev := hall w
    have hdeg_ge2 : 2 ≤ K.degree w := by
      rcases hev with ⟨k, hk⟩; omega
    have hne_single : (K.neighborFinset w).erase prev |>.Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]
      intro hemp
      have hsub : K.neighborFinset w ⊆ {prev} := by
        intro z hz
        rw [Finset.mem_singleton]
        by_contra hne_p
        have hmem : z ∈ (K.neighborFinset w).erase prev := Finset.mem_erase.mpr ⟨hne_p, hz⟩
        rw [hemp] at hmem; exact Finset.notMem_empty _ hmem
      have := Finset.card_le_card hsub
      rw [Finset.card_singleton, K.card_neighborFinset_eq_degree] at this
      omega
    obtain ⟨z, hz⟩ := hne_single
    rw [Finset.mem_erase, K.mem_neighborFinset] at hz
    obtain ⟨hz_ne_prev, hwz⟩ := hz
    by_cases hzp : z ∈ p.support
    · let q : K.Walk z w := p.dropUntil z hzp
      have hq_path : q.IsPath := hp.dropUntil hzp
      have hq_ne_one : q.length ≠ 1 := by
        intro hq1
        cases hq_cases : q with
        | nil => simp [hq_cases] at hq1
        | @cons _ y _ hzy q' =>
          cases q' with
          | nil =>
            have hrev_spec := congrArg Walk.reverse (p.take_spec hzp)
            rw [Walk.reverse_append, show (p.dropUntil z hzp) = q from rfl, hq_cases] at hrev_spec
            have hp_rev' : p.reverse = Walk.cons hzy.symm (p.takeUntil z hzp).reverse := by
              simpa [Walk.reverse_cons] using hrev_spec.symm
            have hsnd := congrArg (fun r : K.Walk w u ↦ r.getVert 1) (hp_rev.symm.trans hp_rev')
            dsimp only [Walk.getVert] at hsnd
            rw [Walk.getVert_zero, Walk.getVert_zero] at hsnd
            exact hz_ne_prev hsnd.symm
          | cons _ _ => simp [hq_cases] at hq1
      let inc : K →g T := ⟨id, @hle⟩
      let qT : T.Walk z w := q.map inc
      have hqT_path : qT.IsPath := hq_path.map Function.injective_id
      let eT : T.Walk z w := Walk.cons (hle hwz.symm) .nil
      have heT_path : eT.IsPath := by simp [eT, Walk.isPath_def, hwz.ne.symm]
      have heq := (hT.existsUnique_path z w).unique hqT_path heT_path
      have hlen_eq := congrArg Walk.length heq
      simp only [qT, eT, Walk.length_map, Walk.length_cons, Walk.length_nil] at hlen_eq
      exact hq_ne_one hlen_eq
    · let p' : K.Walk u z := p.concat hwz
      have hp' : p'.IsPath := hp.concat hzp hwz
      have hle_card : p'.length + 1 ≤ Fintype.card V := by
        simpa [Walk.length_support] using hp'.support_nodup.length_le_card
      have hp'_len : p'.length = M + 1 := by simp [p', M, hplen]
      have hm_mem : M + 1 ∈ S := Finset.mem_filter.mpr
        ⟨Finset.mem_range.mpr (by omega), u, z, p', hp', hp'_len⟩
      have hle := S.le_max' (M + 1) hm_mem
      omega

private noncomputable def dualGraph {V : Type*} {H : SimpleGraph V} (M : PlanarMap H)
    (T : SimpleGraph V) :
    SimpleGraph (Quotient (Equiv.Perm.SameCycle.setoid M.facePerm)) where
  Adj f₁ f₂ := f₁ ≠ f₂ ∧
    ∃ d : H.Dart, d.edge ∉ T.edgeSet ∧ dartFace M d = f₁ ∧ dartFace M d.symm = f₂
  symm := ⟨fun _ _ h ↦
    ⟨h.1.symm, let ⟨d, hd, h1, h2⟩ := h.2; ⟨d.symm, by simpa using hd, h2, by simpa using h1⟩⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

private lemma dualGraph_connected {V : Type*} [Finite V] {H : SimpleGraph V}
    (M : PlanarMap H) (h2 : H.IsVertexConnected 2) (hconn : H.Connected)
    {T : SimpleGraph V} (hT : T.IsTree) :
    (dualGraph M T).Connected := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  have : Nonempty (Quotient (Equiv.Perm.SameCycle.setoid M.facePerm)) := by
    obtain ⟨v⟩ := hconn.nonempty
    have hdeg := h2.two_le_degree_of_two v
    obtain ⟨w, hw⟩ := (H.degree_pos_iff_exists_adj v).mp (by omega)
    exact ⟨dartFace M ⟨(v, w), hw⟩⟩
  refine ⟨fun f₀ f₁ ↦ ?_⟩
  by_contra hnot
  let A : Set (Quotient (Equiv.Perm.SameCycle.setoid M.facePerm)) :=
    {f | (dualGraph M T).Reachable f₀ f}
  have hf0 : f₀ ∈ A := Reachable.refl f₀
  have hf1 : f₁ ∉ A := hnot
  have hsubT : dualCutEdgeSet M A ⊆ T.edgeSet := by
    intro e ⟨_, d, hd_eq, hdiff⟩
    by_contra hd_not
    have hd_edge_not : d.edge ∉ T.edgeSet := hd_eq ▸ hd_not
    have hne : dartFace M d ≠ dartFace M d.symm := fun heq ↦
      sameFace_not_symm h2 M d (Quotient.exact heq)
    have hadj : (dualGraph M T).Adj (dartFace M d) (dartFace M d.symm) :=
      ⟨hne, d, hd_edge_not, rfl, rfl⟩
    have hsame : dartFace M d ∈ A ↔ dartFace M d.symm ∈ A :=
      ⟨fun h ↦ h.trans hadj.reachable, fun h ↦ h.trans hadj.symm.reachable⟩
    tauto
  have hne_empty : (dualCutEdgeSet M A).Nonempty := by
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty] at hemp
    obtain ⟨d₀, hd₀⟩ := Quotient.exists_rep f₀
    obtain ⟨d₁, hd₁⟩ := Quotient.exists_rep f₁
    have hsame := dart_same_side_of_dualCut_empty hconn M A hemp d₀ d₁
    change dartFace M d₀ ∈ A ↔ dartFace M d₁ ∈ A at hsame
    have heq0 : dartFace M d₀ = f₀ := hd₀
    have heq1 : dartFace M d₁ = f₁ := hd₁
    rw [heq0, heq1] at hsame
    exact hf1 (hsame.mp hf0)
  let K := SimpleGraph.fromEdgeSet (dualCutEdgeSet M A)
  have hKT : K ≤ T := fun u v huv ↦ hsubT (by rw [fromEdgeSet_adj] at huv; exact huv.1)
  have hKne : K ≠ ⊥ := by
    intro hbot
    obtain ⟨e, he⟩ := hne_empty
    induction e using Sym2.ind with | _ u v =>
    have huv_ne : u ≠ v := (H.ne_of_adj (he.1)).elim
    have hadj : K.Adj u v := by rw [fromEdgeSet_adj]; exact ⟨he, huv_ne⟩
    rw [hbot] at hadj; exact hadj
  obtain ⟨v, hodd⟩ := not_all_even_degree_of_acyclic_ne_bot hKT hT hKne
  exact hodd (even_degree_dualCutEdgeSet M A v)

private lemma card_le_card_edgeFinset_add_one :
    ∀ (n : ℕ) {Q : Type*} [Fintype Q] [Nonempty Q] (D : SimpleGraph Q) [DecidableRel D.Adj],
      D.Connected → D.edgeFinset.card = n → Fintype.card Q ≤ D.edgeFinset.card + 1 := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro Q _ hne D _ hconn hcard
    by_cases hemp : D.edgeFinset = ∅
    · have hbot : D = ⊥ := by
        ext u v; simp only [bot_adj, iff_false]
        intro huv
        have : s(u, v) ∈ D.edgeFinset := (D.mem_edgeFinset).mpr huv
        rw [hemp] at this; exact Finset.notMem_empty _ this
      have hsub : Subsingleton Q := ⟨fun a b ↦ by
        obtain ⟨w⟩ := hconn a b
        cases w with
        | nil => rfl
        | cons h _ => rw [hbot] at h; exact h.elim⟩
      have hc1 : Fintype.card Q ≤ 1 := Fintype.card_le_one_iff_subsingleton.mpr hsub
      omega
    · obtain ⟨e, he⟩ := Finset.nonempty_iff_ne_empty.mpr hemp
      induction e using Sym2.ind with
      | _ a b =>
        let _ : DecidableEq Q := Classical.decEq Q
        have hab : D.Adj a b := (D.mem_edgeFinset).mp he
        let D' := D.deleteEdges {s(a, b)}
        let _ : DecidableRel D'.Adj := Classical.decRel _
        have hsub : D'.edgeFinset = D.edgeFinset.erase s(a, b) := by
          ext x
          induction x using Sym2.ind with | _ u v =>
          simp [D', D.mem_edgeFinset, D'.mem_edgeFinset, and_comm, ne_comm]
        have hcard' : D'.edgeFinset.card + 1 = D.edgeFinset.card := by
          rw [hsub, Finset.card_erase_add_one he]
        by_cases hc' : D'.Connected
        · have hle := ih D'.edgeFinset.card (by omega) D' hc' rfl
          omega
        · have hreach_ab : ∀ q : Q, D'.Reachable a q ∨ D'.Reachable b q := by
            intro q
            have h : ∀ {u : Q} (p : D.Walk u q),
                (D'.Reachable a u ∨ D'.Reachable b u) → D'.Reachable a q ∨ D'.Reachable b q := by
              intro u p
              induction p with
              | nil => exact id
              | @cons u v q huv p' ihp =>
                intro hu
                by_cases heq : s(u, v) = s(a, b)
                · rcases Sym2.eq_iff.mp heq with ⟨_, hv⟩ | ⟨_, hv⟩
                  · rw [hv] at ihp; exact ihp (Or.inr (Reachable.refl b))
                  · rw [hv] at ihp; exact ihp (Or.inl (Reachable.refl a))
                · let huv' : D'.Adj u v := deleteEdges_adj.mpr ⟨huv, heq⟩
                  exact ihp (by
                    rcases hu with ha | hb
                    · exact Or.inl (ha.trans huv'.reachable)
                    · exact Or.inr (hb.trans huv'.reachable))
            obtain ⟨w⟩ := hconn a q
            exact h w (Or.inl (Reachable.refl a))
          have hb_not : ¬ D'.Reachable a b := by
            intro hba
            apply hc'
            refine ⟨fun x y ↦ ?_⟩
            have hx : D'.Reachable a x :=
              (hreach_ab x).elim id (fun h ↦ hba.trans h)
            have hy : D'.Reachable a y :=
              (hreach_ab y).elim id (fun h ↦ hba.trans h)
            exact hx.symm.trans hy
          let S : Set Q := {q : Q | D'.Reachable a q}
          have : Nonempty S := ⟨⟨a, Reachable.refl a⟩⟩
          have : Nonempty (Sᶜ : Set Q) := ⟨⟨b, hb_not⟩⟩
          let _ : Fintype S := Fintype.ofFinite S
          let _ : Fintype (Sᶜ : Set Q) := Fintype.ofFinite _
          have hS_conn : (D'.induce S).Connected := by
            refine ⟨fun x y ↦ ?_⟩
            suffices hax : ∀ z : S, (D'.induce S).Reachable ⟨a, Reachable.refl a⟩ z from
              (hax x).symm.trans (hax y)
            rintro ⟨z, hz⟩
            obtain ⟨p⟩ := hz
            exact ⟨p.induce S fun w hw ↦ ⟨p.takeUntil w hw⟩⟩
          have hSc_conn : (D'.induce (Sᶜ : Set Q)).Connected := by
            refine ⟨fun x y ↦ ?_⟩
            suffices hbx : ∀ z : (Sᶜ : Set Q),
                (D'.induce (Sᶜ : Set Q)).Reachable ⟨b, hb_not⟩ z from
              (hbx x).symm.trans (hbx y)
            rintro ⟨z, hz⟩
            obtain ⟨p⟩ := (hreach_ab z).resolve_left hz
            exact ⟨p.induce (Sᶜ : Set Q) fun w hw haw ↦ hz (haw.trans ⟨p.dropUntil w hw⟩)⟩
          let _ : DecidableRel (D'.induce S).Adj := Classical.decRel _
          let _ : DecidableRel (D'.induce (Sᶜ : Set Q)).Adj := Classical.decRel _
          let φ : (D'.induce S).edgeFinset ⊕ (D'.induce (Sᶜ : Set Q)).edgeFinset →
              D'.edgeFinset :=
            Sum.elim
              (fun e ↦ ⟨Sym2.map Subtype.val e.1, by
                obtain ⟨e1, he1⟩ := e
                induction e1 using Sym2.ind with | _ x y =>
                simp only [Sym2.map_mk]
                rw [mem_edgeFinset, mem_edgeSet] at he1 ⊢; exact he1⟩)
              (fun e ↦ ⟨Sym2.map Subtype.val e.1, by
                obtain ⟨e1, he1⟩ := e
                induction e1 using Sym2.ind with | _ x y =>
                simp only [Sym2.map_mk]
                rw [mem_edgeFinset, mem_edgeSet] at he1 ⊢; exact he1⟩)
          have hφ_inj : Function.Injective φ := by
            intro u v huv
            have huv' : (φ u).1 = (φ v).1 := congrArg Subtype.val huv
            rcases u with ⟨e₁, he₁⟩ | ⟨e₁, he₁⟩ <;> rcases v with ⟨e₂, he₂⟩ | ⟨e₂, he₂⟩
            · induction e₁ using Sym2.ind with | _ x₁ y₁ =>
              induction e₂ using Sym2.ind with | _ x₂ y₂ =>
              change s(x₁.1, y₁.1) = s(x₂.1, y₂.1) at huv'
              rcases Sym2.eq_iff.mp huv' with ⟨h1, h2⟩ | ⟨h1, h2⟩
              · have hx : x₁ = x₂ := Subtype.ext h1; have hy : y₁ = y₂ := Subtype.ext h2
                subst hx hy; rfl
              · have hx : x₁ = y₂ := Subtype.ext h1; have hy : y₁ = x₂ := Subtype.ext h2
                subst hx hy
                exact congrArg Sum.inl (Subtype.ext Sym2.eq_swap)
            · exfalso
              induction e₁ using Sym2.ind with | _ x₁ y₁ =>
              induction e₂ using Sym2.ind with | _ x₂ y₂ =>
              change s(x₁.1, y₁.1) = s(x₂.1, y₂.1) at huv'
              rcases Sym2.eq_iff.mp huv' with ⟨h1, _⟩ | ⟨h1, _⟩
              · exact x₂.2 (h1 ▸ x₁.2)
              · exact y₂.2 (h1 ▸ x₁.2)
            · exfalso
              induction e₁ using Sym2.ind with | _ x₁ y₁ =>
              induction e₂ using Sym2.ind with | _ x₂ y₂ =>
              change s(x₁.1, y₁.1) = s(x₂.1, y₂.1) at huv'
              rcases Sym2.eq_iff.mp huv' with ⟨h1, _⟩ | ⟨h1, _⟩
              · exact x₁.2 (h1.symm ▸ x₂.2)
              · exact x₁.2 (h1.symm ▸ y₂.2)
            · induction e₁ using Sym2.ind with | _ x₁ y₁ =>
              induction e₂ using Sym2.ind with | _ x₂ y₂ =>
              change s(x₁.1, y₁.1) = s(x₂.1, y₂.1) at huv'
              rcases Sym2.eq_iff.mp huv' with ⟨h1, h2⟩ | ⟨h1, h2⟩
              · have hx : x₁ = x₂ := Subtype.ext h1; have hy : y₁ = y₂ := Subtype.ext h2
                subst hx hy; rfl
              · have hx : x₁ = y₂ := Subtype.ext h1; have hy : y₁ = x₂ := Subtype.ext h2
                subst hx hy
                exact congrArg Sum.inr (Subtype.ext Sym2.eq_swap)
          have hsum_edges : (D'.induce S).edgeFinset.card +
              (D'.induce (Sᶜ : Set Q)).edgeFinset.card ≤ D'.edgeFinset.card := by
            have hle := Fintype.card_le_of_injective φ hφ_inj
            simpa only [Fintype.card_sum, Fintype.card_coe] using hle
          have ih1 := ih (D'.induce S).edgeFinset.card (by omega) (D'.induce S) hS_conn rfl
          have ih2 := ih (D'.induce (Sᶜ : Set Q)).edgeFinset.card (by omega)
            (D'.induce (Sᶜ : Set Q)) hSc_conn rfl
          let ψ : (S ⊕ (Sᶜ : Set Q)) ≃ Q :=
            { toFun := Sum.elim Subtype.val Subtype.val
              invFun := fun q ↦ by
                classical exact if hq : q ∈ S then Sum.inl ⟨q, hq⟩ else Sum.inr ⟨q, hq⟩
              left_inv := by
                rintro (⟨q, hq⟩ | ⟨q, hq⟩)
                · simp [hq]
                · have hq' : q ∉ S := hq; simp [hq']
              right_inv := fun q ↦ by by_cases hq : q ∈ S <;> simp [hq] }
          have hcard_Q := Fintype.card_congr ψ
          rw [Fintype.card_sum] at hcard_Q
          omega

end DualSpanningTree

/-! ### Part 4: Dual Spanning Tree, Off-Tree Bijection, and Fundamental Cut Path Property -/

section DualTreeAndCut

private lemma dualGraph_adj_of_off_tree {V : Type*} [Finite V] {H : SimpleGraph V}
    (M : PlanarMap H) (h2 : H.IsVertexConnected 2) {T : SimpleGraph V}
    {d : H.Dart} (hd : d.edge ∉ T.edgeSet) :
    (dualGraph M T).Adj (dartFace M d) (dartFace M d.symm) := by
  have hne : dartFace M d ≠ dartFace M d.symm := fun heq ↦
    sameFace_not_symm h2 M d (Quotient.exact heq)
  exact ⟨hne, d, hd, rfl, rfl⟩

private lemma dualGraph_isTree_and_offTree_inj {V : Type*} [Finite V] {H : SimpleGraph V}
    (M : PlanarMap H) (h2 : H.IsVertexConnected 2) (hconn : H.Connected)
    {T : SimpleGraph V} (hT : T.IsTree) (hTH : T ≤ H) :
    (dualGraph M T).IsTree ∧
    ∀ ⦃d₁ d₂ : H.Dart⦄, d₁.edge ∉ T.edgeSet → d₂.edge ∉ T.edgeSet →
      s(dartFace M d₁, dartFace M d₁.symm) = s(dartFace M d₂, dartFace M d₂.symm) →
      d₁.edge = d₂.edge := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  let _ : DecidableEq V := Classical.decEq V
  let Q := Quotient (Equiv.Perm.SameCycle.setoid M.facePerm)
  let _ : Fintype Q := Fintype.ofFinite Q
  let _ : DecidableEq Q := Classical.decEq Q
  let D := dualGraph M T
  let _ : DecidableRel D.Adj := Classical.decRel _
  let _ : DecidableRel H.Adj := Classical.decRel _
  let _ : DecidableRel T.Adj := Classical.decRel _
  have hD_conn : D.Connected := dualGraph_connected M h2 hconn hT
  have : Nonempty Q := hD_conn.nonempty
  have hnoiso : ∀ v : V, ∃ w : V, H.Adj v w := fun v ↦
    (H.degree_pos_iff_exists_adj v).mp (by have := h2.two_le_degree_of_two v; omega)
  have hV_orb : TauCeti.orbitCount M.rot = Fintype.card V := M.orbitCount_rot_eq_card hnoiso
  have hE_pm : 2 * TauCeti.orbitCount H.dartSymmPerm = Nat.card H.Dart :=
    (H.isPerfectMatching_dartSymmPerm).two_mul_orbitCount
  have hE_orb : TauCeti.orbitCount H.dartSymmPerm = H.edgeFinset.card := by
    let φE : Quotient (Equiv.Perm.SameCycle.setoid H.dartSymmPerm) → H.edgeFinset :=
      Quotient.lift
        (fun d : H.Dart ↦ ⟨d.edge, H.mem_edgeFinset.mpr d.edge_mem⟩)
        (fun d₁ d₂ ⟨k, hk⟩ ↦ by
          apply Subtype.ext
          have hpow : ∀ (z : ℤ) (d : H.Dart), ((H.dartSymmPerm ^ z) d).edge = d.edge := by
            intro z
            refine Int.induction_on z (fun d ↦ by simp)
              (fun n ih d ↦ by
                rw [zpow_add_one, Equiv.Perm.mul_apply, ih, dartSymmPerm_apply, Dart.edge_symm])
              (fun n ih d ↦ by
                rw [zpow_sub_one, Equiv.Perm.mul_apply, ih]
                have hinv : H.dartSymmPerm⁻¹ d = d.symm :=
                  Equiv.Perm.inv_eq_iff_eq.mpr rfl
                rw [hinv, Dart.edge_symm])
          simpa [← hk] using (hpow k d₁).symm)
    have hinj : Function.Injective φE := by
      intro q₁ q₂ h
      induction q₁ using Quotient.inductionOn with | _ d₁ =>
      induction q₂ using Quotient.inductionOn with | _ d₂ =>
      apply Quotient.sound
      rcases (dart_edge_eq_iff d₁ d₂).mp (congrArg Subtype.val h) with rfl | rfl
      · exact Equiv.Perm.SameCycle.refl _ _
      · exact ⟨1, by simp⟩
    have hsurj : Function.Surjective φE := by
      rintro ⟨e, he⟩
      induction e using Sym2.ind with | _ u v =>
      exact ⟨Quotient.mk _ ⟨(u, v), H.mem_edgeFinset.mp he⟩, rfl⟩
    rw [TauCeti.orbitCount_def, Nat.card_congr (Equiv.ofBijective φE ⟨hinj, hsurj⟩),
      Nat.card_eq_fintype_card, Fintype.card_coe]
  have hF_orb : TauCeti.orbitCount (H.dartSymmPerm * M.rot) = Fintype.card Q := by
    rw [TauCeti.orbitCount_mul_comm, ← M.facePerm_def, TauCeti.orbitCount_def,
      Nat.card_eq_fintype_card]
  have heul := M.euler_eq_two
  rw [hV_orb, hF_orb] at heul
  have hH_edge_card : Nat.card H.edgeSet = H.edgeFinset.card := by
    rw [← SimpleGraph.coe_edgeFinset H, Nat.card_coe_set_eq, Set.ncard_coe_finset]
  have hT_edge_card : Nat.card T.edgeSet = T.edgeFinset.card := by
    rw [← SimpleGraph.coe_edgeFinset T, Nat.card_coe_set_eq, Set.ncard_coe_finset]
  have hE_diff : Nat.card H.edgeSet = Nat.card T.edgeSet + (H.edgeFinset \ T.edgeFinset).card := by
    have hsub : T.edgeFinset ⊆ H.edgeFinset := fun e he ↦
      H.mem_edgeFinset.mpr (SimpleGraph.edgeSet_mono hTH (T.mem_edgeFinset.mp he))
    have hcd := Finset.card_sdiff_add_card_inter H.edgeFinset T.edgeFinset
    rw [Finset.inter_eq_right.mpr hsub] at hcd
    omega
  have hT_card : Nat.card T.edgeSet + 1 = Nat.card V := (isTree_iff_connected_and_card.mp hT).2
  have hV_card : Nat.card V = Fintype.card V := Nat.card_eq_fintype_card
  have hQ_eq : Fintype.card Q = (H.edgeFinset \ T.edgeFinset).card + 1 := by omega
  let ψ : D.edgeFinset → ↥(H.edgeFinset \ T.edgeFinset) := fun ⟨e, he⟩ ↦
    let hpair : ∃ d : H.Dart, d.edge ∉ T.edgeSet ∧ s(dartFace M d, dartFace M d.symm) = e := by
      induction e using Sym2.ind with | _ f₁ f₂ =>
      rw [D.mem_edgeFinset, mem_edgeSet] at he
      obtain ⟨_, d, hd, rfl, rfl⟩ := he
      exact ⟨d, hd, rfl⟩
    let d := Classical.choose hpair
    ⟨d.edge, Finset.mem_sdiff.mpr ⟨H.mem_edgeFinset.mpr d.edge_mem,
      by simpa [T.mem_edgeFinset] using (Classical.choose_spec hpair).1⟩⟩
  have hψ_inj : Function.Injective ψ := by
    rintro ⟨e₁, he₁⟩ ⟨e₂, he₂⟩ heq
    have hd1 : ∃ d : H.Dart, d.edge ∉ T.edgeSet ∧ s(dartFace M d, dartFace M d.symm) = e₁ := by
      induction e₁ using Sym2.ind with | _ f₁ f₂ =>
      rw [D.mem_edgeFinset, mem_edgeSet] at he₁
      obtain ⟨_, d, hd, rfl, rfl⟩ := he₁; exact ⟨d, hd, rfl⟩
    have hd2 : ∃ d : H.Dart, d.edge ∉ T.edgeSet ∧ s(dartFace M d, dartFace M d.symm) = e₂ := by
      induction e₂ using Sym2.ind with | _ f₁ f₂ =>
      rw [D.mem_edgeFinset, mem_edgeSet] at he₂
      obtain ⟨_, d, hd, rfl, rfl⟩ := he₂; exact ⟨d, hd, rfl⟩
    have hedge : (Classical.choose hd1).edge = (Classical.choose hd2).edge :=
      congrArg Subtype.val heq
    rcases (dart_edge_eq_iff (Classical.choose hd1) (Classical.choose hd2)).mp hedge with h | h
    · exact Subtype.ext ((Classical.choose_spec hd1).2.symm.trans
        (by rw [h]; exact (Classical.choose_spec hd2).2))
    · exact Subtype.ext ((Classical.choose_spec hd1).2.symm.trans
        (by rw [h, Dart.symm_symm, Sym2.eq_swap]; exact (Classical.choose_spec hd2).2))
  have hD_le : D.edgeFinset.card ≤ (H.edgeFinset \ T.edgeFinset).card := by
    have hle := Fintype.card_le_of_injective ψ hψ_inj
    simpa only [Fintype.card_coe] using hle
  have hQ_le : Fintype.card Q ≤ D.edgeFinset.card + 1 :=
    card_le_card_edgeFinset_add_one D.edgeFinset.card D hD_conn rfl
  have hcard_eq : D.edgeFinset.card = (H.edgeFinset \ T.edgeFinset).card := by omega
  have hD_tree : D.IsTree := by
    refine isTree_iff_connected_and_card.mpr ⟨hD_conn, ?_⟩
    have hD_card : Nat.card D.edgeSet = D.edgeFinset.card := by
      rw [← SimpleGraph.coe_edgeFinset D, Nat.card_coe_set_eq, Set.ncard_coe_finset]
    rw [hD_card, Nat.card_eq_fintype_card (α := Q)]
    omega
  refine ⟨hD_tree, fun d₁ d₂ hd₁ hd₂ hpair ↦ ?_⟩
  let φ : ↥(H.edgeFinset \ T.edgeFinset) → D.edgeFinset := fun ⟨e, he⟩ ↦
    let hex : ∃ d : H.Dart, d.edge = e := by
      rw [Finset.mem_sdiff, H.mem_edgeFinset] at he
      induction e using Sym2.ind with | _ u v =>
      exact ⟨⟨(u, v), he.1⟩, rfl⟩
    let d := Classical.choose hex
    have hd_off : d.edge ∉ T.edgeSet := by
      rw [Classical.choose_spec hex]
      rw [Finset.mem_sdiff, T.mem_edgeFinset] at he
      exact he.2
    ⟨s(dartFace M d, dartFace M d.symm), by
      rw [D.mem_edgeFinset, mem_edgeSet]
      exact dualGraph_adj_of_off_tree M h2 hd_off⟩
  have hφ_surj : Function.Surjective φ := by
    rintro ⟨e_D, he_D⟩
    induction e_D using Sym2.ind with | _ f₁ f₂ =>
    rw [D.mem_edgeFinset, mem_edgeSet] at he_D
    obtain ⟨_, d, hd, rfl, rfl⟩ := he_D
    have hmem : d.edge ∈ H.edgeFinset \ T.edgeFinset :=
      Finset.mem_sdiff.mpr ⟨H.mem_edgeFinset.mpr d.edge_mem, by simpa [T.mem_edgeFinset] using hd⟩
    refine ⟨⟨d.edge, hmem⟩, Subtype.ext ?_⟩
    dsimp only [φ]
    let hex : ∃ d' : H.Dart, d'.edge = d.edge := ⟨d, rfl⟩
    rcases (dart_edge_eq_iff (Classical.choose hex) d).mp (Classical.choose_spec hex) with h | h
    · rw [h]
    · rw [h, Dart.symm_symm, Sym2.eq_swap]
  have hφ_bij : Function.Bijective φ :=
    (Fintype.bijective_iff_surjective_and_card φ).mpr
      ⟨hφ_surj, by simpa only [Fintype.card_coe] using hcard_eq.symm⟩
  have hm1 : d₁.edge ∈ H.edgeFinset \ T.edgeFinset :=
    Finset.mem_sdiff.mpr ⟨H.mem_edgeFinset.mpr d₁.edge_mem, by simpa [T.mem_edgeFinset] using hd₁⟩
  have hm2 : d₂.edge ∈ H.edgeFinset \ T.edgeFinset :=
    Finset.mem_sdiff.mpr ⟨H.mem_edgeFinset.mpr d₂.edge_mem, by simpa [T.mem_edgeFinset] using hd₂⟩
  have hφ1 : (φ ⟨d₁.edge, hm1⟩).1 = s(dartFace M d₁, dartFace M d₁.symm) := by
    dsimp only [φ]
    let hex : ∃ d' : H.Dart, d'.edge = d₁.edge := ⟨d₁, rfl⟩
    rcases (dart_edge_eq_iff (Classical.choose hex) d₁).mp (Classical.choose_spec hex) with h | h
    · rw [h]
    · rw [h, Dart.symm_symm, Sym2.eq_swap]
  have hφ2 : (φ ⟨d₂.edge, hm2⟩).1 = s(dartFace M d₂, dartFace M d₂.symm) := by
    dsimp only [φ]
    let hex : ∃ d' : H.Dart, d'.edge = d₂.edge := ⟨d₂, rfl⟩
    rcases (dart_edge_eq_iff (Classical.choose hex) d₂).mp (Classical.choose_spec hex) with h | h
    · rw [h]
    · rw [h, Dart.symm_symm, Sym2.eq_swap]
  have hφ_eq : φ ⟨d₁.edge, hm1⟩ = φ ⟨d₂.edge, hm2⟩ :=
    Subtype.ext (hφ1.trans (hpair.trans hφ2.symm))
  have hsub_eq : (⟨d₁.edge, hm1⟩ : ↥(H.edgeFinset \ T.edgeFinset)) = ⟨d₂.edge, hm2⟩ :=
    hφ_bij.1 hφ_eq
  exact congrArg (fun x : ↥(H.edgeFinset \ T.edgeFinset) ↦ x.1) hsub_eq

private lemma dualCut_edges_subset_uniquePath {V : Type*} [Finite V] {H : SimpleGraph V}
    (M : PlanarMap H) (h2 : H.IsVertexConnected 2) (hconn : H.Connected)
    {T : SimpleGraph V} (hT : T.IsTree) (hTH : T ≤ H)
    {d₀ : H.Dart} (hd₀ : d₀.edge ∉ T.edgeSet) :
    let D := dualGraph M T
    let f₁ := dartFace M d₀
    let f₂ := dartFace M d₀.symm
    let A : Set (Quotient (Equiv.Perm.SameCycle.setoid M.facePerm)) :=
      {f | (D.deleteEdges {s(f₁, f₂)}).Reachable f₁ f}
    dualCutEdgeSet M A ⊆ insert d₀.edge {e | e ∈ (hT.uniquePath d₀.fst d₀.snd).edges} := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  intro D f₁ f₂ A
  obtain ⟨hD_tree, hoff_inj⟩ := dualGraph_isTree_and_offTree_inj M h2 hconn hT hTH
  have hadj_D : D.Adj f₁ f₂ := dualGraph_adj_of_off_tree M h2 hd₀
  have hsubT : dualCutEdgeSet M A ⊆ insert d₀.edge T.edgeSet := by
    intro e ⟨_, d, hd_eq, hdiff⟩
    by_cases hdT : d.edge ∈ T.edgeSet
    · exact Or.inr (hd_eq ▸ hdT)
    · have hadj_d : D.Adj (dartFace M d) (dartFace M d.symm) :=
        dualGraph_adj_of_off_tree M h2 hdT
      by_cases hpair : s(dartFace M d, dartFace M d.symm) = s(f₁, f₂)
      · exact Or.inl (hd_eq.symm.trans (hoff_inj hdT hd₀ hpair))
      · exfalso
        have hadj' : (D.deleteEdges {s(f₁, f₂)}).Adj (dartFace M d) (dartFace M d.symm) :=
          deleteEdges_adj.mpr ⟨hadj_d, hpair⟩
        have hsame : dartFace M d ∈ A ↔ dartFace M d.symm ∈ A :=
          ⟨fun h ↦ h.trans hadj'.reachable, fun h ↦ h.trans hadj'.symm.reachable⟩
        tauto
  intro e he
  rcases hsubT he with rfl | heT
  · exact Set.mem_insert _ _
  · by_cases heP : e ∈ (hT.uniquePath d₀.fst d₀.snd).edges
    · exact Or.inr heP
    · exfalso
      let T' := T.deleteEdges {e}
      let U : Set V := {x : V | T'.Reachable d₀.fst x}
      have haU : d₀.fst ∈ U := Reachable.refl d₀.fst
      have hbU : d₀.snd ∈ U := by
        let p := hT.uniquePath d₀.fst d₀.snd
        have hp' : ∀ e' ∈ p.edges, e' ≠ e := fun e' he' heq ↦ heP (heq ▸ he')
        exact ⟨p.transfer T' fun e' he' ↦ by
          induction e' using Sym2.ind with | _ u v =>
          exact deleteEdges_adj.mpr ⟨p.edges_subset_edgeSet he', hp' _ he'⟩⟩
      let K := SimpleGraph.fromEdgeSet (dualCutEdgeSet M A)
      let _ : DecidableRel K.Adj := Classical.decRel _
      let UF : Finset V := U.toFinset
      have hcross : ∀ u v : V, K.Adj u v → (u ∈ U ↔ v ∈ U) ∨ s(u, v) = e := by
        intro u v huv
        have he_mem : s(u, v) ∈ dualCutEdgeSet M A := by
          rw [fromEdgeSet_adj] at huv; exact huv.1
        rcases hsubT he_mem with h0 | hT'
        · left
          change s(u, v) = s(d₀.fst, d₀.snd) at h0
          rcases Sym2.eq_iff.mp h0 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact ⟨fun _ ↦ hbU, fun _ ↦ haU⟩
          · exact ⟨fun _ ↦ haU, fun _ ↦ hbU⟩
        · by_cases heq : s(u, v) = e
          · exact Or.inr heq
          · left
            have hadj' : T'.Adj u v := deleteEdges_adj.mpr ⟨hT', heq⟩
            exact ⟨fun h ↦ h.trans hadj'.reachable, fun h ↦ h.trans hadj'.symm.reachable⟩
      have he_cross : ∃ u v : V, s(u, v) = e ∧ u ∈ U ∧ v ∉ U := by
        induction e using Sym2.ind with | _ u v =>
        have huvT : T.Adj u v := heT
        have hnot_reach : ¬ T'.Reachable u v := by
          rintro ⟨q⟩
          let inc : T' →g T := ⟨id, @deleteEdges_le _ T {s(u, v)}⟩
          let pT : T.Walk u v := Walk.cons huvT .nil
          have hpT_path : pT.IsPath := by simp [pT, Walk.isPath_def, huvT.ne]
          let q' := q.toPath
          let q'T : T.Walk u v := q'.1.map inc
          have hq'T_path : q'T.IsPath := q'.2.map Function.injective_id
          have heq := (hT.existsUnique_path u v).unique hq'T_path hpT_path
          have hlen : q'.1.length = 1 := by
            have := congrArg Walk.length heq
            simpa [q'T, pT] using this
          cases hq1 : q'.1 with
          | nil => rw [hq1] at hlen; simp at hlen
          | @cons _ w _ huw q'' =>
            cases q'' with
            | nil => exact (deleteEdges_adj.mp huw).2 rfl
            | cons _ _ => rw [hq1] at hlen; simp at hlen
        have hreach_uv : ∀ x : V, T'.Reachable u x ∨ T'.Reachable v x := by
          intro x
          have hwalk : ∀ {y : V}, T.Walk y x → (T'.Reachable u y ∨ T'.Reachable v y) →
              T'.Reachable u x ∨ T'.Reachable v x := by
            intro y p
            induction p with
            | nil => exact id
            | @cons y z x hyz p' ihp =>
              intro hy
              by_cases heq : s(y, z) = s(u, v)
              · rcases Sym2.eq_iff.mp heq with ⟨_, hz⟩ | ⟨_, hz⟩
                · exact ihp (by subst hz; exact Or.inr (Reachable.refl _))
                · exact ihp (by subst hz; exact Or.inl (Reachable.refl _))
              · have hyz' : T'.Adj y z := deleteEdges_adj.mpr ⟨hyz, heq⟩
                exact ihp (hy.elim (fun h1 ↦ Or.inl (h1.trans hyz'.reachable))
                  (fun h2 ↦ Or.inr (h2.trans hyz'.reachable)))
          obtain ⟨w⟩ := hT.connected u x
          exact hwalk w (Or.inl (Reachable.refl u))
        rcases hreach_uv d₀.fst with hu | hv
        · refine ⟨u, v, rfl, hu.symm, fun hdv ↦ hnot_reach (hu.trans hdv)⟩
        · refine ⟨v, u, Sym2.eq_swap, hv.symm, fun hdu ↦ by
            have hdu' : T'.Reachable d₀.fst u := hdu
            exact hnot_reach (hv.trans hdu').symm⟩
      obtain ⟨u₀, v₀, he_uv, hu₀, hv₀⟩ := he_cross
      have he_K : K.Adj u₀ v₀ := by
        rw [fromEdgeSet_adj]; exact ⟨he_uv ▸ he, (he_uv ▸ he).1.ne⟩
      have hsum_K : Even (∑ x ∈ UF, K.degree x) :=
        Finset.even_sum _ fun x _ ↦ even_degree_dualCutEdgeSet M A x
      let _ : DecidableRel (K.induce U).Adj := Classical.decRel _
      have hsum_ind : Even (∑ x : U, (K.induce U).degree x) := by
        rw [SimpleGraph.sum_degrees_eq_twice_card_edges]; exact even_two_mul _
      have hdeg_split : ∑ x ∈ UF, K.degree x = (∑ x : U, (K.induce U).degree x) + 1 := by
        have hpt : ∀ x : U, K.degree x.1 = (K.induce U).degree x +
            (if x.1 = u₀ then 1 else 0) := by
          intro x
          have hx_in : x.1 ∈ U := x.2
          rw [← K.card_neighborFinset_eq_degree, ← (K.induce U).card_neighborFinset_eq_degree]
          have hpart : (K.neighborFinset x.1).filter (· ∈ U) ∪
              (K.neighborFinset x.1).filter (· ∉ U) = K.neighborFinset x.1 :=
            Finset.filter_union_filter_not_eq _ _
          have hdisj : Disjoint ((K.neighborFinset x.1).filter (· ∈ U))
              ((K.neighborFinset x.1).filter (· ∉ U)) :=
            Finset.disjoint_filter_filter_not _ _ _
          rw [← hpart, Finset.card_union_of_disjoint hdisj]
          congr 1
          · refine Finset.card_bij (fun y hy ↦ ⟨y, (Finset.mem_filter.mp hy).2⟩) ?_ ?_ ?_
            · intro y hy; rw [mem_neighborFinset]
              exact (K.mem_neighborFinset _ _).mp (Finset.mem_filter.mp hy).1
            · intro y₁ _ y₂ _ h; exact congrArg Subtype.val h
            · intro ⟨y, hy⟩ hxy; rw [mem_neighborFinset] at hxy
              exact ⟨y, Finset.mem_filter.mpr ⟨(K.mem_neighborFinset _ _).mpr hxy, hy⟩, rfl⟩
          · by_cases hxu : x.1 = u₀
            · simp only [hxu, ↓reduceIte, Finset.card_eq_one]
              refine ⟨v₀, Finset.eq_singleton_iff_unique_mem.mpr ⟨?_, ?_⟩⟩
              · rw [hxu]; exact Finset.mem_filter.mpr ⟨(K.mem_neighborFinset _ _).mpr he_K, hv₀⟩
              · intro w hw
                rw [Finset.mem_filter, K.mem_neighborFinset, hxu] at hw
                rcases hcross u₀ w hw.1 with hiff | hew
                · exact (hw.2 (hiff.mp hu₀)).elim
                · rcases Sym2.eq_iff.mp (hew.trans he_uv.symm) with ⟨_, hrv⟩ | ⟨hru, _⟩
                  · exact hrv
                  · exact (hv₀ (hru ▸ hu₀)).elim
            · simp only [hxu, ↓reduceIte, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
              intro w hw hwn
              rw [K.mem_neighborFinset] at hw
              rcases hcross x.1 w hw with hiff | hew
              · exact hwn (hiff.mp hx_in)
              · rcases Sym2.eq_iff.mp (hew.trans he_uv.symm) with ⟨hx1, _⟩ | ⟨hx1, _⟩
                · exact hxu hx1
                · exact hv₀ (hx1 ▸ hx_in)
        have hsum_U : ∑ x ∈ UF, K.degree x = ∑ x : U, K.degree x.1 := by
          rw [← Finset.sum_attach UF (fun x ↦ K.degree x), ← Finset.sum_coe_sort_eq_attach UF]
          refine Finset.sum_bij (fun x _ ↦ ⟨x.1, (Set.mem_toFinset).mp x.2⟩)
            (fun _ _ ↦ Finset.mem_univ _)
            (fun _ _ _ _ h ↦ Subtype.ext (congrArg (Subtype.val : U → V) h))
            (fun ⟨x, hx⟩ _ ↦ ⟨⟨x, (Set.mem_toFinset).mpr hx⟩, Finset.mem_univ _, rfl⟩)
            (fun _ _ ↦ rfl)
        rw [hsum_U]
        simp_rw [hpt, Finset.sum_add_distrib]
        congr 1
        have hu_U : (⟨u₀, hu₀⟩ : U) ∈ Finset.univ := Finset.mem_univ _
        rw [Finset.sum_eq_single ⟨u₀, hu₀⟩ (fun ⟨y, hy⟩ _ hne ↦ by
          have : y ≠ u₀ := fun h ↦ hne (Subtype.ext h)
          simp [this]) (fun h ↦ (h hu_U).elim)]
        simp
      rw [hdeg_split] at hsum_K
      obtain ⟨k₁, hk1⟩ := hsum_K
      obtain ⟨k₂, hk2⟩ := hsum_ind
      omega

end DualTreeAndCut

/-! ### Part 5: Radius-to-Treewidth and Diameter-to-Treewidth Bounds for Finite Planar Graphs -/

section PlanarTreewidthBounds

/-- Every finite connected Wagner-planar graph `G` with root `r` at distance at most `d` from
all vertices has `G.HasTreewidthLe (3 * d + 2)`. -/
theorem IsWagnerPlanar.hasTreewidthLe_of_dist_le {V : Type*} [Finite V] {G : SimpleGraph V}
    (hplan : G.IsWagnerPlanar) (hconn : G.Connected) (r : V) {d : ℕ}
    (hdist : ∀ v : V, G.dist r v ≤ d) :
    G.HasTreewidthLe (3 * d + 2) := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  by_cases hcard2 : Nat.card V ≤ 2
  · refine (hasTreewidthLe_natCard_sub_one G).mono ?_; omega
  have hcard3 : 3 ≤ Nat.card V := by omega
  obtain ⟨H, MH, hGH, h2H, htri⟩ := exists_planar_triangulation_of_isWagnerPlanar hcard3 hplan
  have hconnH : H.Connected := hconn.mono hGH
  have hdistH : ∀ v : V, H.dist r v ≤ d := fun v ↦ by
    obtain ⟨p, hp⟩ := hconn.exists_walk_length_eq_dist r v
    let incG : G →g H := ⟨id, @hGH⟩
    let hpH : H.Walk r v := p.map incG
    have hle : H.dist r v ≤ p.length := by simpa [hpH] using H.dist_le hpH
    exact hle.trans (hp ▸ hdist v)
  let T := bfsTree hconnH r
  have hT : T.IsTree := bfsTree_isTree hconnH r
  have hTH : T ≤ H := bfsTree_le hconnH r
  have hdistT : ∀ v : V, T.dist r v ≤ d := fun v ↦ (bfsTree_dist_le hconnH r v).trans (hdistH v)
  let Q := Quotient (Equiv.Perm.SameCycle.setoid MH.facePerm)
  let _ : Finite Q := Quotient.finite _
  let D := dualGraph MH T
  obtain ⟨hD, _⟩ := dualGraph_isTree_and_offTree_inj MH h2H hconnH hT hTH
  let _ : DecidableRel H.Adj := Classical.decRel _
  let faceVerts : Q → Finset V := fun f ↦
    (Finset.univ.filter fun dart : H.Dart ↦ dartFace MH dart =
      f).image (fun dart : H.Dart ↦ dart.fst)
  have hfaceVerts_card : ∀ f : Q, (faceVerts f).card ≤ 3 := fun f ↦ by
    obtain ⟨d₀, hd₀⟩ := Quotient.exists_rep f
    obtain ⟨m, hm3, _, hcov⟩ := htri d₀
    have hsub : faceVerts f ⊆
        (Finset.range m).image (fun i ↦ ((MH.facePerm ^ i) d₀).fst) := by
      intro v hv
      rw [Finset.mem_image] at hv ⊢
      obtain ⟨dart, hdart_mem, rfl⟩ := hv
      rw [Finset.mem_filter] at hdart_mem
      have hsc : MH.SameFace d₀ dart := Quotient.exact (hd₀.trans hdart_mem.2.symm)
      obtain ⟨i, hi, rfl⟩ := hcov dart hsc
      exact ⟨i, Finset.mem_range.mpr hi, rfl⟩
    calc (faceVerts f).card
        ≤ ((Finset.range m).image
            (fun i ↦ ((MH.facePerm ^ i) d₀).fst)).card := Finset.card_le_card hsub
      _ ≤ (Finset.range m).card := Finset.card_image_le
      _ = m := Finset.card_range _
      _ ≤ 3 := hm3
  let bagFinset : Q → Finset V := fun f ↦
    (faceVerts f).biUnion fun x ↦ hT.ancestorFinset r x
  let X : Q → Set V := fun f ↦ (bagFinset f : Set V)
  refine HasTreewidthLe.anti hGH (HasTreewidthLe.of_finite (T := D) (X := X)
    (isTreeDecompositionOfWidthLe_iff.mpr ⟨isTreeDecomposition_iff.mpr ⟨hD, ?_, ?_, ?_⟩, ?_⟩))
  · ext v
    simp only [Set.mem_iUnion, Set.mem_univ, iff_true, X, Finset.mem_coe, bagFinset,
      Finset.mem_biUnion, IsTree.mem_ancestorFinset_iff]
    have hV2 : 1 < Fintype.card V := by rw [← Nat.card_eq_fintype_card]; omega
    have : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp hV2
    obtain ⟨w, hne⟩ := exists_ne v
    obtain ⟨p⟩ := hconnH v w
    have hp_nn : ¬ p.Nil := Walk.not_nil_of_ne hne.symm
    let dart : H.Dart := ⟨(v, p.snd), p.adj_snd hp_nn⟩
    refine ⟨dartFace MH dart, v, Finset.mem_image.mpr ⟨dart, by simp, rfl⟩,
      hT.isAncestor_refl r v⟩
  · intro u v huv
    let dart : H.Dart := ⟨(u, v), huv⟩
    let dart' := MH.facePerm dart
    refine ⟨dartFace MH dart, ?_, ?_⟩
    · simp only [X, Finset.mem_coe, bagFinset, Finset.mem_biUnion, IsTree.mem_ancestorFinset_iff]
      exact ⟨u, Finset.mem_image.mpr ⟨dart, by simp, rfl⟩, hT.isAncestor_refl r u⟩
    · simp only [X, Finset.mem_coe, bagFinset, Finset.mem_biUnion, IsTree.mem_ancestorFinset_iff]
      refine ⟨v, Finset.mem_image.mpr ⟨dart', ?_, ?_⟩, hT.isAncestor_refl r v⟩
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, dartFace_facePerm MH dart⟩
      · exact MH.facePerm_fst dart
  · intro v
    rw [hD.preconnected_induce_iff_forall_isPath_subset]
    intro f₁ f₂ hf₁ hf₂ p hp f hg
    have hpath_eq : p = hD.uniquePath f₁ f₂ := hD.uniquePath_eq_of_isPath hp
    rw [hpath_eq] at hg
    by_cases hvr : v = r
    · obtain ⟨d₀, hd₀⟩ := Quotient.exists_rep f
      simp only [X, Finset.mem_coe, bagFinset, Finset.mem_biUnion, IsTree.mem_ancestorFinset_iff]
      refine ⟨d₀.fst, Finset.mem_image.mpr ⟨d₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hd₀⟩,
        rfl⟩, ?_⟩
      rw [hvr]; exact hT.isAncestor_root r d₀.fst
    · by_contra hnot
      have hne_f1 : f ≠ f₁ := fun h ↦ hnot (h ▸ hf₁)
      let pf1 : D.Walk f₁ f := (hD.uniquePath f₁ f₂).takeUntil f hg
      have hpf1_path : pf1.IsPath := (hD.uniquePath_isPath f₁ f₂).takeUntil hg
      have hpf1_rev_path : pf1.reverse.IsPath := hpf1_path.reverse
      cases hrev : pf1.reverse with
      | nil =>
        have hlen0 : pf1.length = 0 := by rw [← Walk.length_reverse, hrev, Walk.length_nil]
        cases hp1 : pf1 with
        | nil => exact hne_f1 rfl
        | cons _ _ => rw [hp1] at hlen0; simp at hlen0
      | @cons _ a _ hfa qrev =>
        have hqrev_path : qrev.IsPath := (hrev ▸ hpf1_rev_path).of_cons
        have hf_not_qrev : f ∉ qrev.support := by
          have hnd : (f :: qrev.support).Nodup := by
            have := (hrev ▸ hpf1_rev_path).support_nodup
            simpa [Walk.support_cons] using this
          exact (List.nodup_cons.mp hnd).1
        have ha_edge_pf1 : s(a, f) ∈ pf1.edges := by
          have hrev_e : s(f, a) ∈ pf1.reverse.edges := by rw [hrev]; simp [Walk.edges_cons]
          have : s(a, f) ∈ pf1.reverse.edges := by rwa [Sym2.eq_swap]
          simpa [Walk.edges_reverse] using this
        have ha_edge : s(a, f) ∈ (hD.uniquePath f₁ f₂).edges :=
          ((hD.uniquePath f₁ f₂).isSubwalk_takeUntil hg).edges_subset ha_edge_pf1
        let F_left : Set Q := {q : Q | (D.deleteEdges {s(a, f)}).Reachable a q}
        have hf1_F : f₁ ∈ F_left := by
          have hno : ∀ e' ∈ qrev.edges, e' ≠ s(a, f) := fun e' he' heq ↦ by
            have hmem_f : f ∈ e' := heq ▸ Sym2.mem_mk_right a f
            induction e' using Sym2.ind with | _ u v =>
            rcases Sym2.mem_iff.mp hmem_f with rfl | rfl
            · exact hf_not_qrev (qrev.fst_mem_support_of_mem_edges he')
            · exact hf_not_qrev (qrev.snd_mem_support_of_mem_edges he')
          exact ⟨qrev.transfer (D.deleteEdges {s(a, f)}) fun e' he' ↦ by
            induction e' using Sym2.ind with | _ u v =>
            exact deleteEdges_adj.mpr ⟨qrev.edges_subset_edgeSet he', hno _ he'⟩⟩
        have hf2_not_F : f₂ ∉ F_left := by
          intro hf2_F
          obtain ⟨w⟩ := hf1_F.symm.trans hf2_F
          let wp := w.toPath
          let incD : (D.deleteEdges {s(a, f)}) →g D := ⟨id, @deleteEdges_le _ D {s(a, f)}⟩
          have hwp_D : (wp.val.map incD).IsPath := wp.property.map Function.injective_id
          have ha_mem_wp : s(a, f) ∈ (wp.val.map incD).edges := by
            rw [hD.uniquePath_eq_of_isPath hwp_D]; exact ha_edge
          rw [Walk.edges_map, List.mem_map] at ha_mem_wp
          obtain ⟨e', he', heq_e⟩ := ha_mem_wp
          induction e' using Sym2.ind with | _ x y =>
          have heq_e' : s(x, y) = s(a, f) := by simpa [incD] using heq_e
          exact (deleteEdges_adj.mp (wp.val.edges_subset_edgeSet he')).2 heq_e'
        have ha_adj : D.Adj a f := hfa.symm
        obtain ⟨_, d₀, hd₀_off, hd₀_a, hd₀_f⟩ := ha_adj
        have hd_not_sec : ∀ d : H.Dart, dartFace MH d = f → d.fst ∉ hT.sector r v := by
          intro d hdf hsec; apply hnot
          simp only [X, Finset.mem_coe, bagFinset, Finset.mem_biUnion,
            IsTree.mem_ancestorFinset_iff]
          exact ⟨d.fst, Finset.mem_image.mpr ⟨d, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hdf⟩,
            rfl⟩, hsec⟩
        have hd0_snd_not : d₀.snd ∉ hT.sector r v := hd_not_sec d₀.symm hd₀_f
        have hd0_fst_not : d₀.fst ∉ hT.sector r v := by
          have hfp : dartFace MH (MH.facePerm d₀.symm) = f :=
            (dartFace_facePerm MH d₀.symm).trans hd₀_f
          have hns := hd_not_sec (MH.facePerm d₀.symm) hfp
          rw [MH.facePerm_fst d₀.symm] at hns
          exact hns
        have hcut_sub := dualCut_edges_subset_uniquePath MH h2H hconnH hT hTH hd₀_off
        have hcut_no_sec : ∀ d : H.Dart, d.fst ∈ hT.sector r v →
            (dartFace MH d ∈ F_left ↔ dartFace MH d.symm ∈ F_left) := by
          intro d hd_sec
          by_contra hnot_iff
          have hsub_F : ∀ {q : Q}, q ∈ F_left ↔
              q ∈ {q : Q | (D.deleteEdges {s(dartFace MH d₀, dartFace MH d₀.symm)}).Reachable
                (dartFace MH d₀) q} := fun {q} ↦ by
            simp only [F_left, Set.mem_ofPred_eq, hd₀_a, hd₀_f]
          have hmem_cut' : d.edge ∈ dualCutEdgeSet MH
              {q : Q | (D.deleteEdges {s(dartFace MH d₀, dartFace MH d₀.symm)}).Reachable
                (dartFace MH d₀) q} := by
            refine ⟨d.edge_mem, d, rfl, ?_⟩
            rw [← hsub_F, ← hsub_F]
            tauto
          rcases hcut_sub hmem_cut' with h0 | hP
          · rcases Sym2.eq_iff.mp (h0 : s(d.fst, d.snd) = s(d₀.fst, d₀.snd)) with ⟨h1, _⟩ | ⟨h1, _⟩
            · exact hd0_fst_not (h1 ▸ hd_sec)
            · exact hd0_snd_not (h1 ▸ hd_sec)
          · change s(d.fst, d.snd) ∈ (hT.uniquePath d₀.fst d₀.snd).edges at hP
            have hmem_supp : d.fst ∈ (hT.uniquePath d₀.fst d₀.snd).support :=
              (hT.uniquePath d₀.fst d₀.snd).fst_mem_support_of_mem_edges hP
            exact sector_compl_support_subset hT hd0_fst_not hd0_snd_not d.fst hmem_supp hd_sec
        have hrot_sec : ∀ d : H.Dart, d.fst ∈ hT.sector r v →
            (dartFace MH (MH.rot d) ∈ F_left ↔ dartFace MH d ∈ F_left) := fun d hd_sec ↦ by
          rw [dartFace_rot]; exact (hcut_no_sec d hd_sec).symm
        have hrot_fst_zpow : ∀ (da : H.Dart) (z : ℤ), ((MH.rot ^ z) da).fst = da.fst := by
          intro da z
          induction z using Int.induction_on with
          | zero => rfl
          | succ m ihm => rw [add_comm, zpow_add, zpow_one, Equiv.Perm.mul_apply, MH.rot_fst, ihm]
          | pred m ihm =>
            have h1 : MH.rot ((MH.rot ^ (-(m : ℤ) - 1)) da) = (MH.rot ^ (-(m : ℤ))) da := by
              change (MH.rot ^ (1 : ℤ) * MH.rot ^ (-(m : ℤ) - 1)) da = _
              rw [← zpow_add, show (1 : ℤ) + (-(m : ℤ) - 1) = -(m : ℤ) by omega]
            rw [← h1, MH.rot_fst] at ihm; exact ihm
        have hfst_sec : ∀ da db : H.Dart, da.fst ∈ hT.sector r v → da.fst = db.fst →
            (dartFace MH da ∈ F_left ↔ dartFace MH db ∈ F_left) := by
          intro da db hda hab
          obtain ⟨k, rfl⟩ := MH.sameCycle_of_fst_eq _ _ hab
          clear hab
          induction k using Int.induction_on with
          | zero => rfl
          | succ n ih =>
            have hpow : ((MH.rot ^ (n : ℤ)) da).fst ∈ hT.sector r v := by rwa [hrot_fst_zpow]
            rw [add_comm, zpow_add, zpow_one, Equiv.Perm.mul_apply, hrot_sec _ hpow, ih]
          | pred n ih =>
            have h1 : MH.rot ((MH.rot ^ (-(n : ℤ) - 1)) da) = (MH.rot ^ (-(n : ℤ))) da := by
              change (MH.rot ^ (1 : ℤ) * MH.rot ^ (-(n : ℤ) - 1)) da = _
              rw [← zpow_add, show (1 : ℤ) + (-(n : ℤ) - 1) = -(n : ℤ) by omega]
            have hpow : ((MH.rot ^ (-(n : ℤ) - 1)) da).fst ∈ hT.sector r v := by
              rwa [hrot_fst_zpow]
            rw [← h1, hrot_sec _ hpow] at ih; exact ih
        have hwalk_sec : ∀ {x y : hT.sector r v} (w : (T.induce (hT.sector r v)).Walk x y)
            (da db : H.Dart), da.fst = x.1 → db.fst = y.1 →
            (dartFace MH da ∈ F_left ↔ dartFace MH db ∈ F_left) := by
          intro x y w
          induction w with
          | @nil u => intro da db ha hb; exact hfst_sec da db (ha ▸ u.2) (ha.trans hb.symm)
          | @cons x y z hxy q ih =>
            intro da db ha hb
            let dxy : H.Dart := ⟨(x.1, y.1), hTH hxy⟩
            exact (hfst_sec da dxy (ha ▸ x.2) ha).trans
              ((hcut_no_sec dxy x.2).trans (ih dxy.symm db rfl hb))
        have hd_sec_iff : ∀ da db : H.Dart, da.fst ∈ hT.sector r v → db.fst ∈ hT.sector r v →
            (dartFace MH da ∈ F_left ↔ dartFace MH db ∈ F_left) := by
          intro da db ha hb
          obtain ⟨w⟩ := (sector_connected hT r v) ⟨da.fst, ha⟩ ⟨db.fst, hb⟩
          exact hwalk_sec w da db rfl rfl
        simp only [X, Finset.mem_coe, bagFinset, Finset.mem_biUnion,
          IsTree.mem_ancestorFinset_iff] at hf₁ hf₂
        obtain ⟨_, hx1_fv, hx1_sec⟩ := hf₁; obtain ⟨_, hx2_fv, hx2_sec⟩ := hf₂
        obtain ⟨d₁, hd1_mem, hd1_fst⟩ := Finset.mem_image.mp hx1_fv
        obtain ⟨d₂, hd2_mem, hd2_fst⟩ := Finset.mem_image.mp hx2_fv
        have heq_F := hd_sec_iff d₁ d₂ (hd1_fst ▸ hx1_sec) (hd2_fst ▸ hx2_sec)
        rw [(Finset.mem_filter.mp hd1_mem).2, (Finset.mem_filter.mp hd2_mem).2] at heq_F
        exact hf2_not_F (heq_F.mp hf1_F)
  · intro f; refine ⟨Set.toFinite _, ?_⟩; rw [Set.ncard_coe_finset]
    calc (bagFinset f).card
        ≤ ∑ x ∈ faceVerts f, (hT.ancestorFinset r x).card := Finset.card_biUnion_le
      _ = ∑ x ∈ faceVerts f, (T.dist r x + 1) := Finset.sum_congr rfl fun x _ ↦ by
          rw [hT.card_ancestorFinset r x, vertexLength_def]
      _ ≤ ∑ _ ∈ faceVerts f, (d + 1) := Finset.sum_le_sum fun x _ ↦ by have := hdistT x; omega
      _ = (faceVerts f).card * (d + 1) := by simp
      _ ≤ 3 * (d + 1) := Nat.mul_le_mul_right _ (hfaceVerts_card f)
      _ = (3 * d + 2) + 1 := by omega

private lemma hasTreewidthLe_of_partition {V ι : Type*} [Finite V] [Finite ι]
    {G : SimpleGraph V} (c : V → ι) (hc : ∀ ⦃u v : V⦄, G.Adj u v → c u = c v) {k : ℕ}
    (hparts : ∀ i : ι, (G.induce (c ⁻¹' {i})).HasTreewidthLe k) : G.HasTreewidthLe k := by
  classical
  let _ : Fintype ι := Fintype.ofFinite ι
  choose n T X hTD hbags using hparts
  have hpos : ∀ i : ι, 0 < n i := fun i ↦ by
    obtain ⟨t⟩ := (hTD i).isTree.connected.nonempty
    exact Nat.pos_of_ne_zero fun h0 ↦ by rw [h0] at t; exact Fin.elim0 t
  let I := Option (Σ i : ι, Fin (n i))
  let T' : SimpleGraph I :=
    { Adj := fun a b ↦ match a, b with
        | none, some ⟨j, t⟩ => t.val = 0
        | some ⟨i, s⟩, none => s.val = 0
        | some ⟨i, s⟩, some ⟨j, t⟩ => ∃ h : i = j, (T i).Adj s (h ▸ t)
        | none, none => False
      symm := ⟨by
        rintro (none | ⟨i, s⟩) (none | ⟨j, t⟩) hab
        · exact hab
        · exact hab
        · exact hab
        · rcases hab with ⟨h_eq, hadj⟩; subst h_eq; exact ⟨rfl, hadj.symm⟩⟩
      loopless := ⟨by
        rintro (none | ⟨i, s⟩) h
        · exact h
        · rcases h with ⟨_, hadj⟩; exact (T i).loopless.irrefl s hadj⟩ }
  have hT'_conn : T'.Connected := by
    refine ⟨fun a b ↦ ?_⟩
    suffices hroot : ∀ x : I, T'.Reachable none x from (hroot a).symm.trans (hroot b)
    rintro (none | ⟨i, t⟩)
    · rfl
    · let r₀ : Fin (n i) := ⟨0, hpos i⟩
      have h1 : T'.Adj none (some ⟨i, r₀⟩) := rfl
      obtain ⟨p⟩ := (hTD i).isTree.connected r₀ t
      let f : T i →g T' := ⟨fun s ↦ some ⟨i, s⟩, fun hadj ↦ ⟨rfl, hadj⟩⟩
      exact h1.reachable.trans ⟨p.map f⟩
  have hT'_tree : T'.IsTree := by
    refine isTree_iff_connected_and_card.mpr ⟨hT'_conn, ?_⟩
    let _ : DecidableRel T'.Adj := Classical.decRel _
    have hV_card : Nat.card I = 1 + ∑ i : ι, n i := by
      rw [Nat.card_eq_fintype_card, Fintype.card_option, Fintype.card_sigma]
      simp [Nat.add_comm]
    let φE : (Σ i : ι, (T i).edgeSet) ⊕ ι → T'.edgeSet :=
      Sum.elim
        (fun ⟨i, ⟨e, he⟩⟩ ↦ ⟨Sym2.map (fun s ↦ some ⟨i, s⟩) e, by
          induction e using Sym2.ind with | _ s t => exact ⟨rfl, he⟩⟩)
        (fun i ↦ ⟨s(none, some ⟨i, ⟨0, hpos i⟩⟩), rfl⟩)
    have hinj : Function.Injective φE := by
      rintro (⟨i₁, ⟨e₁, he₁⟩⟩ | i₁) (⟨i₂, ⟨e₂, he₂⟩⟩ | i₂) h
      · have hv := congrArg Subtype.val h
        induction e₁ using Sym2.ind with | _ s₁ t₁ =>
        induction e₂ using Sym2.ind with | _ s₂ t₂ =>
        simp only [φE, Sum.elim_inl, Sym2.map_mk, Sym2.eq_iff] at hv
        rcases hv with ⟨hs, ht⟩ | ⟨hs, ht⟩
        · have hs0 := Option.some.inj hs; have ht0 := Option.some.inj ht
          have hij : i₁ = i₂ := congrArg Sigma.fst hs0; subst hij
          have hs' : s₁ = s₂ := eq_of_heq (Sigma.ext_iff.mp hs0).2
          have ht' : t₁ = t₂ := eq_of_heq (Sigma.ext_iff.mp ht0).2
          subst hs' ht'; rfl
        · have hs0 := Option.some.inj hs; have ht0 := Option.some.inj ht
          have hij : i₁ = i₂ := congrArg Sigma.fst hs0; subst hij
          have hs' : s₁ = t₂ := eq_of_heq (Sigma.ext_iff.mp hs0).2
          have ht' : t₁ = s₂ := eq_of_heq (Sigma.ext_iff.mp ht0).2
          subst hs' ht'
          exact congrArg Sum.inl (Sigma.ext rfl (heq_of_eq (Subtype.ext Sym2.eq_swap)))
      · exfalso
        have hv := congrArg Subtype.val h
        induction e₁ using Sym2.ind with | _ s₁ t₁ =>
        simp only [φE, Sum.elim_inl, Sum.elim_inr, Sym2.map_mk, Sym2.eq_iff] at hv
        rcases hv with ⟨h1, _⟩ | ⟨_, h2⟩
        · cases h1
        · cases h2
      · exfalso
        have hv := congrArg Subtype.val h
        induction e₂ using Sym2.ind with | _ s₂ t₂ =>
        simp only [φE, Sum.elim_inr, Sum.elim_inl, Sym2.map_mk, Sym2.eq_iff] at hv
        rcases hv with ⟨h1, _⟩ | ⟨h1, _⟩ <;> cases h1
      · have hv := congrArg Subtype.val h
        simp only [φE, Sum.elim_inr, Sym2.eq_iff] at hv
        rcases hv with ⟨_, h2⟩ | ⟨h1, _⟩
        · exact congrArg Sum.inr (congrArg Sigma.fst (Option.some.inj h2))
        · cases h1
    have hsurj : Function.Surjective φE := by
      rintro ⟨e, he⟩
      induction e using Sym2.ind with | _ a b =>
      rcases a with none | ⟨i, s⟩ <;> rcases b with none | ⟨j, t⟩
      · exact (he : False).elim
      · have ht' : t = ⟨0, hpos j⟩ := Fin.ext he; subst ht'; exact ⟨Sum.inr j, rfl⟩
      · have hs' : s = ⟨0, hpos i⟩ := Fin.ext he; subst hs'
        exact ⟨Sum.inr i, Subtype.ext Sym2.eq_swap⟩
      · rcases he with ⟨rfl, hadj⟩; exact ⟨Sum.inl ⟨i, ⟨s(s, t), hadj⟩⟩, rfl⟩
    have hE_card : Nat.card T'.edgeSet = ∑ i : ι, Nat.card (T i).edgeSet + Fintype.card ι := by
      rw [← Nat.card_congr (Equiv.ofBijective φE ⟨hinj, hsurj⟩), Nat.card_sum, Nat.card_sigma,
        Nat.card_eq_fintype_card]
    have hT_edges : ∑ i : ι, (Nat.card (T i).edgeSet + 1) = ∑ i : ι, n i := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simpa using (isTree_iff_connected_and_card.mp (hTD i).isTree).2
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, smul_eq_mul,
      mul_one] at hT_edges
    omega
  let X' : I → Set V := fun a ↦ match a with
    | none => ∅
    | some ⟨i, t⟩ => Subtype.val '' X i t
  refine HasTreewidthLe.of_finite (T := T') (X := X')
    (isTreeDecompositionOfWidthLe_iff.mpr ⟨isTreeDecomposition_iff.mpr ⟨hT'_tree, ?_, ?_, ?_⟩, ?_⟩)
  · ext v; simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
    obtain ⟨t, ht⟩ := (hTD (c v)).exists_mem_of_vertex ⟨v, rfl⟩
    exact ⟨some ⟨c v, t⟩, ⟨v, rfl⟩, ht, rfl⟩
  · intro u v huv
    have hc_eq : c u = c v := hc huv
    have huv_i : (G.induce (c ⁻¹' {c u})).Adj ⟨u, rfl⟩ ⟨v, hc_eq.symm⟩ := huv
    obtain ⟨t, hu, hv⟩ := (hTD (c u)).exists_bag_of_adj huv_i
    exact ⟨some ⟨c u, t⟩, ⟨⟨u, rfl⟩, hu, rfl⟩, ⟨⟨v, hc_eq.symm⟩, hv, rfl⟩⟩
  · rintro v ⟨a, ha⟩ ⟨b, hb⟩
    rcases a with none | ⟨i, s⟩ <;> rcases b with none | ⟨j, t⟩
    · exact (ha : False).elim
    · exact (ha : False).elim
    · exact (hb : False).elim
    · obtain ⟨⟨u, hu⟩, hxu, rfl⟩ := ha
      obtain ⟨⟨w, hw⟩, hyw, hvw⟩ := hb
      dsimp at hvw
      have hij : i = j := (hvw ▸ hu).symm.trans hw; subst hij
      have hvw_sub : (⟨u, hu⟩ : c ⁻¹' {i}) = ⟨w, hw⟩ := Subtype.ext hvw.symm
      rw [← hvw_sub] at hyw
      obtain ⟨p⟩ := (hTD i).preconnected_fiber ⟨u, hu⟩ ⟨s, hxu⟩ ⟨t, hyw⟩
      let g : (T i).induce {r | ⟨u, hu⟩ ∈ X i r} →g T'.induce {r | u ∈ X' r} :=
        { toFun := fun ⟨r, hr⟩ ↦ ⟨some ⟨i, r⟩, ⟨⟨u, hu⟩, hr, rfl⟩⟩
          map_rel' := fun hadj ↦ ⟨rfl, hadj⟩ }
      exact ⟨p.map g⟩
  · rintro (none | ⟨i, t⟩)
    · exact ⟨Set.toFinite _, by simp [X']⟩
    · refine ⟨((hbags i t).1).image Subtype.val, ?_⟩
      exact (Set.ncard_image_le (hbags i t).1).trans (hbags i t).2

/-- Component-wise diameter-to-treewidth bound for possibly disconnected finite Wagner-planar
graphs: if every reachable pair of vertices satisfies `G.dist u v ≤ d`, then
`G.HasTreewidthLe (3 * d + 2)`. -/
theorem IsWagnerPlanar.hasTreewidthLe_of_reachable_dist_le {V : Type*} [Finite V]
    {G : SimpleGraph V} (hplan : G.IsWagnerPlanar) {d : ℕ}
    (hdist : ∀ u v : V, G.Reachable u v → G.dist u v ≤ d) :
    G.HasTreewidthLe (3 * d + 2) := by
  classical
  refine hasTreewidthLe_of_partition G.connectedComponentMk
    (fun _ _ hadj ↦ ConnectedComponent.sound hadj.reachable) fun C ↦ ?_
  let S : Set V := G.connectedComponentMk ⁻¹' {C}; let GS := G.induce S
  have hreach_S : ∀ {r : V} (hr : r ∈ S) (z : S), GS.Reachable ⟨r, hr⟩ z := fun {r} hr ⟨z, hz⟩ ↦ by
    obtain ⟨p⟩ := ConnectedComponent.exact (hr.trans hz.symm)
    exact ⟨p.induce S fun w hw ↦ (ConnectedComponent.eq.mpr ⟨p.takeUntil w hw⟩).symm.trans hr⟩
  induction C using ConnectedComponent.ind with
  | _ r =>
    have hr : r ∈ S := rfl
    have : Nonempty S := ⟨⟨r, hr⟩⟩
    have hC_conn : GS.Connected := ⟨fun x y ↦ (hreach_S hr x).symm.trans (hreach_S hr y)⟩
    refine IsWagnerPlanar.hasTreewidthLe_of_dist_le (hplan.of_isMinor (isMinor_induce G S))
      hC_conn ⟨r, hr⟩ fun ⟨v, hv⟩ ↦ ?_
    have hrv : G.Reachable r v := ConnectedComponent.exact (hr.trans hv.symm)
    obtain ⟨p, hp_len⟩ := hrv.exists_walk_length_eq_dist
    let hpS : GS.Walk ⟨r, hr⟩ ⟨v, hv⟩ := p.induce S fun w hw ↦
      (ConnectedComponent.eq.mpr ⟨p.takeUntil w hw⟩).symm.trans hr
    exact ((GS.dist_le hpS).trans_eq ((Walk.length_induce _).trans hp_len)).trans (hdist r v hrv)

/-- Section 7 (`main.tex:1665–1667`): if `1 ≤ k` and every reachable pair in a finite
Wagner-planar graph `G` satisfies `G.dist u v < 6 * k`, then `G.HasTreewidthLe (18 * k)`. -/
theorem IsWagnerPlanar.hasTreewidthLe_eighteen_mul {V : Type*} [Finite V] {G : SimpleGraph V}
    (hplan : G.IsWagnerPlanar) {k : ℕ} (hk : 1 ≤ k)
    (hdist : ∀ u v : V, G.Reachable u v → G.dist u v < 6 * k) :
    G.HasTreewidthLe (18 * k) :=
  (IsWagnerPlanar.hasTreewidthLe_of_reachable_dist_le hplan fun u v h ↦
    Nat.le_sub_one_of_lt (hdist u v h)).mono (by omega)

end PlanarTreewidthBounds

end Papers.arxiv_2111_06267

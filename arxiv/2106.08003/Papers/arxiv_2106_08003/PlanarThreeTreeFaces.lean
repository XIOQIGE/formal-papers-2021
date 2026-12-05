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


public import Papers.arxiv_2106_08003.OuterplanarOrder
public import Papers.arxiv_2106_08003.StackTreeNoncrossing
public import Papers.arxiv_2106_08003.StackTreeSectorOrder

import Mathlib.Data.Finset.Max
import Mathlib.Data.List.Nodup

/-!
# Type-3 Face Hierarchy and Global Vertex Order of Maximal Planar 3-Trees

This module extends each peeling-level outerplanar component `type3Verts (subtreeAt p)` of a
`StackTree` to a `TriangulatedPolygon` with an `OuterplanarEnvelopeDrawing`, maps Type-3 child
faces injectively onto interior triangles (`innerTriOfChildFace_injective`), proves exact equality
between `tripleCycLo` and `triCyclicKey`, establishes the recursive Type-3 face hierarchy
`type3FacesAt`, and builds the global vertex ordering `stackLayoutOrder` realizing `(T.1)`–`(T.2)`.

## Main definitions

* `Papers.arxiv_2106_08003.faceSupGraph`, `faceDrawing`, `innerTriOfChildFace`.
* `Papers.arxiv_2106_08003.type3FacesAt`, `type3FaceLt`, `nodeCompFace`, `stackLayoutOrder`.

## Main results

* `Papers.arxiv_2106_08003.exists_triangulatedPolygon_ge_of_hasNoncrossingEdges`.
* `Papers.arxiv_2106_08003.tripleCycLo_eq_triCyclicKey` and
  `Papers.arxiv_2106_08003.innerTriOfChildFace_injective`.
* `Papers.arxiv_2106_08003.type3FacesAt_level_spec` and
  `Papers.arxiv_2106_08003.existsUnique_type3Face_of_node`.
* `Papers.arxiv_2106_08003.stackLayoutOrder_lt_iff` and
  `Papers.arxiv_2106_08003.stackLayoutOrder_mono_level`.
-/

public section

namespace Papers.arxiv_2106_08003

open SimpleGraph

/-! ### 1. Extending a Noncrossing Graph to a Triangulated Polygon -/

section NoncrossingExtension

/-- The outer cycle graph on `Fin m` (`3 ≤ m`), joining `(i, i + 1)` and `(0, m - 1)`. -/
private def outerCycleGraph (m : ℕ) (hm : 3 ≤ m) : SimpleGraph (Fin m) where
  Adj u v :=
    u.val + 1 = v.val ∨ v.val + 1 = u.val ∨
    (u.val = 0 ∧ v.val = m - 1) ∨ (u.val = m - 1 ∧ v.val = 0)
  symm := ⟨fun _ _ h ↦ by rcases h with h | h | h | h <;> tauto⟩
  loopless := ⟨fun u h ↦ by rcases h with h | h | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega⟩

/-- Every noncrossing graph `G` on `Fin m` (`3 ≤ m`) is a subgraph of a `TriangulatedPolygon`
`G_hat` on the same cyclic vertex ordering `0, …, m - 1`. -/
theorem exists_triangulatedPolygon_ge_of_hasNoncrossingEdges {m : ℕ} (hm : 3 ≤ m)
    {G : SimpleGraph (Fin m)} (hnc : HasNoncrossingPolygonEdges G) :
    ∃ G_hat : SimpleGraph (Fin m), G ≤ G_hat ∧ TriangulatedPolygon m G_hat := by
  classical
  let G₀ : SimpleGraph (Fin m) := G ⊔ outerCycleGraph m hm
  have hnc₀ : HasNoncrossingPolygonEdges G₀ := by
    rw [hasNoncrossingPolygonEdges_iff]
    rintro ⟨a, b, c, d, hab, hbc, hcd, hac, hbd⟩
    have hacG : G.Adj a c := by
      rcases hac with h | h
      · exact h
      · rcases h with h | h | ⟨_, h2⟩ | ⟨h1, _⟩ <;>
          (have := hab; have := hbc; have := hcd; have := d.isLt; omega)
    have hbdG : G.Adj b d := by
      rcases hbd with h | h
      · exact h
      · rcases h with h | h | ⟨h1, _⟩ | ⟨_, h2⟩ <;>
          (have := hab; have := hbc; have := hcd; have := d.isLt; omega)
    exact hnc.not_adj_of_lt hab hbc hcd hacG hbdG
  let S : Finset (SimpleGraph (Fin m)) :=
    Finset.univ.filter fun H ↦ G₀ ≤ H ∧ HasNoncrossingPolygonEdges H
  have hG₀_mem : G₀ ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_rfl, hnc₀⟩
  obtain ⟨G_hat, hG_hat_mem, hmax⟩ :=
    Finset.exists_max_image S (fun H ↦ H.edgeFinset.card) ⟨G₀, hG₀_mem⟩
  obtain ⟨_, hle₀, hncH⟩ := Finset.mem_filter.mp hG_hat_mem
  have hG_le : G ≤ G_hat := le_sup_left.trans hle₀
  have hC_le : outerCycleGraph m hm ≤ G_hat := le_sup_right.trans hle₀
  refine ⟨G_hat, hG_le, ⟨hm, hncH, fun i hi ↦ hC_le (Or.inl rfl),
    hC_le (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))), ?_⟩⟩
  intro i j hij hadj_ij
  let N : Finset (Fin m) := Finset.univ.filter fun k : Fin m ↦ i < k ∧ k < j ∧ G_hat.Adj i k
  have hNne : N.Nonempty := by
    refine ⟨⟨i.val + 1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_, ?_⟩⟩
    · exact Fin.mk_lt_mk.mpr (by omega)
    · exact Fin.mk_lt_mk.mpr (by omega)
    · exact hC_le (Or.inl rfl)
  let k := N.max' hNne
  have hk_mem := Finset.mem_filter.mp (Finset.max'_mem N hNne)
  have hik : i < k := hk_mem.2.1
  have hkj : k < j := hk_mem.2.2.1
  have hadj_ik : G_hat.Adj i k := hk_mem.2.2.2
  refine ⟨k, hik, hkj, hadj_ik, ?_⟩
  by_contra hnadj_kj
  let H' : SimpleGraph (Fin m) :=
    { Adj := fun u v ↦ G_hat.Adj u v ∨ (u = k ∧ v = j) ∨ (u = j ∧ v = k)
      symm := ⟨fun _ _ h ↦ by
        rcases h with h | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact Or.inl h.symm
        · exact Or.inr (Or.inr ⟨rfl, rfl⟩)
        · exact Or.inr (Or.inl ⟨rfl, rfl⟩)⟩
      loopless := ⟨fun u h ↦ by
        rcases h with h | ⟨rfl, h⟩ | ⟨rfl, h⟩
        · exact G_hat.loopless.irrefl u h
        · exact ne_of_lt hkj h
        · exact ne_of_gt hkj h⟩ }
  have hleH : G_hat ≤ H' := fun _ _ h ↦ Or.inl h
  have hNC' : HasNoncrossingPolygonEdges H' := by
    rw [hasNoncrossingPolygonEdges_iff]
    rintro ⟨a, b, c, d, hab, hbc, hcd, hac, hbd⟩
    have hno_cross_kj : ∀ x y : Fin m, G_hat.Adj x y →
        ¬ ((x < k ∧ k < y ∧ y < j) ∨ (k < x ∧ x < j ∧ j < y)) := by
      rintro x y hxy (⟨hxk, hky, hyj⟩ | ⟨hkx, hxj, hjy⟩)
      · rcases lt_trichotomy x i with hxi | rfl | hix
        · exact hncH.not_adj_of_lt hxi (lt_trans hik hky) hyj hxy hadj_ij
        · have hy_mem : y ∈ N :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, lt_trans hik hky, hyj, hxy⟩
          exact not_lt_of_ge (Finset.le_max' N y hy_mem) hky
        · exact hncH.not_adj_of_lt hix hxk hky hadj_ik hxy
      · exact hncH.not_adj_of_lt (lt_trans hik hkx) hxj hjy hadj_ij hxy
    rcases hac with hacH | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rcases hbd with hbdH | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hncH.not_adj_of_lt hab hbc hcd hacH hbdH
      · exact hno_cross_kj a c hacH (Or.inl ⟨hab, hbc, hcd⟩)
      · exact absurd (lt_trans hbc hcd) (not_lt_of_gt hkj)
    · rcases hbd with hbdH | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hno_cross_kj b d hbdH (Or.inr ⟨hab, hbc, hcd⟩)
      · exact absurd hab (lt_irrefl _)
      · exact absurd hbc (lt_irrefl _)
    · exact absurd (lt_trans hab hbc) (not_lt_of_gt hkj)
  have hH'_mem : H' ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hle₀.trans hleH, hNC'⟩
  have hcard_lt : G_hat.edgeFinset.card < H'.edgeFinset.card := by
    apply Finset.card_lt_card
    rw [Finset.ssubset_iff_subset_ne]
    refine ⟨fun e he ↦ ?_, fun heq ↦ hnadj_kj ?_⟩
    · rw [SimpleGraph.mem_edgeFinset] at he ⊢
      exact SimpleGraph.edgeSet_mono hleH he
    · have hmem : s(k, j) ∈ H'.edgeFinset :=
        SimpleGraph.mem_edgeFinset.mpr (Or.inr (Or.inl ⟨rfl, rfl⟩))
      rw [← heq, SimpleGraph.mem_edgeFinset] at hmem
      exact hmem
  have hmax' : H'.edgeFinset.card ≤ G_hat.edgeFinset.card := by
    convert hmax H' hH'_mem
  exact not_lt_of_ge hmax' hcard_lt

end NoncrossingExtension

/-! ### 2. Per-Face Envelope Drawings and Child-Face Triangles -/

section FaceEnvelope

/-- The induced subgraph of `stackGraph T` on the vertex list `type3Verts (subtreeAt p)` indexed
by `Fin (type3Verts (subtreeAt p)).length`. -/
@[expose] def compGraph (T : StackTree) (p : FacePos T) :
    SimpleGraph (Fin (type3Verts (subtreeAt p)).length) :=
  (stackGraph T).comap
    (fun i ↦ Sum.inr (liftNodeAt p ((type3Verts (subtreeAt p)).get i)))

private lemma faceVerts_liftPosAt (T : StackTree) (p : FacePos T) (q : FacePos (subtreeAt p)) :
    faceVerts T (liftPosAt p q) =
      faceVertsAt (Sum.inr ∘ liftNodeAt p) (faceVerts T p).1 (faceVerts T p).2.1
        (faceVerts T p).2.2 q :=
  faceVertsAt_liftPosAt Sum.inr (Sum.inl 0) (Sum.inl 1) (Sum.inl 2) p q

/-- If `type3ChildFaces (subtreeAt p)` is nonempty, then `type3Verts (subtreeAt p)` has length at
least `3`. -/
theorem three_le_length_of_mem_type3ChildFaces (T : StackTree) (p : FacePos T)
    {q : FacePos (subtreeAt p)} (hq : q ∈ type3ChildFaces (subtreeAt p)) :
    3 ≤ (type3Verts (subtreeAt p)).length := by
  classical
  set L := type3Verts (subtreeAt p)
  have hvm := type3ChildFaces_verts_mem (subtreeAt p) (Sum.inr ∘ liftNodeAt p)
    (faceVerts T p).1 (faceVerts T p).2.1 (faceVerts T p).2.2 hq
  rw [← faceVerts_liftPosAt T p q] at hvm
  obtain ⟨⟨w1, hw1, he1⟩, ⟨w2, hw2, he2⟩, ⟨w3, hw3, he3⟩⟩ := hvm
  have hne := faceVerts_pairwise_ne T (liftPosAt p q)
  have h12 : w1 ≠ w2 := fun h ↦ hne.1 (by rw [← he1, ← he2, h])
  have h23 : w2 ≠ w3 := fun h ↦ hne.2.1 (by rw [← he2, ← he3, h])
  have h13 : w1 ≠ w3 := fun h ↦ hne.2.2 (by rw [← he1, ← he3, h])
  have hsub : ({w1, w2, w3} : Finset _) ⊆ L.toFinset := by
    intro w hw
    simp only [Finset.mem_insert, Finset.mem_singleton] at hw
    rcases hw with rfl | rfl | rfl <;> exact List.mem_toFinset.mpr ‹_›
  have hcard3 : ({w1, w2, w3} : Finset _).card = 3 := by
    rw [Finset.card_insert_of_notMem (by simp [h12, h13]),
      Finset.card_insert_of_notMem (by simp [h23]), Finset.card_singleton]
  have hle := (Finset.card_le_card hsub).trans (List.toFinset_card_le L)
  omega

/-- Chosen `TriangulatedPolygon` supergraph of `compGraph T p` when `3 ≤ L.length`. -/
noncomputable def faceSupGraph (T : StackTree) (p : FacePos T)
    (hm : 3 ≤ (type3Verts (subtreeAt p)).length) :
    SimpleGraph (Fin (type3Verts (subtreeAt p)).length) :=
  Classical.choose (exists_triangulatedPolygon_ge_of_hasNoncrossingEdges hm
    (type3Verts_hasNoncrossingEdges T p))

theorem compGraph_le_faceSupGraph (T : StackTree) (p : FacePos T)
    (hm : 3 ≤ (type3Verts (subtreeAt p)).length) :
    compGraph T p ≤ faceSupGraph T p hm :=
  (Classical.choose_spec (exists_triangulatedPolygon_ge_of_hasNoncrossingEdges hm
    (type3Verts_hasNoncrossingEdges T p))).1

theorem faceTriPoly (T : StackTree) (p : FacePos T)
    (hm : 3 ≤ (type3Verts (subtreeAt p)).length) :
    TriangulatedPolygon (type3Verts (subtreeAt p)).length (faceSupGraph T p hm) :=
  (Classical.choose_spec (exists_triangulatedPolygon_ge_of_hasNoncrossingEdges hm
    (type3Verts_hasNoncrossingEdges T p))).2

/-- Chosen `OuterplanarEnvelopeDrawing` of `faceSupGraph T p hm`. -/
noncomputable def faceDrawing (T : StackTree) (p : FacePos T)
    (hm : 3 ≤ (type3Verts (subtreeAt p)).length) :
    OuterplanarEnvelopeDrawing (faceSupGraph T p hm) :=
  Classical.choice (faceTriPoly T p hm).exists_outerplanarEnvelopeDrawing

/-- Helper sorting three pairwise distinct elements of `Fin m` into strictly increasing order. -/
private def sort3 {m : ℕ} (i j k : Fin m) : Fin m × Fin m × Fin m :=
  let a := min (min i j) k
  let c := max (max i j) k
  let b := if i ≠ a ∧ i ≠ c then i else if j ≠ a ∧ j ≠ c then j else k
  (a, b, c)

private lemma sort3_spec {m : ℕ} {i j k : Fin m} (hij : i ≠ j) (hjk : j ≠ k) (hki : k ≠ i) :
    let s := sort3 i j k
    s.1 < s.2.1 ∧ s.2.1 < s.2.2 ∧
    ({s.1, s.2.1, s.2.2} : Set (Fin m)) = {i, j, k} := by
  dsimp only [sort3]
  rcases lt_or_gt_of_ne hij with h1 | h1 <;>
    rcases lt_or_gt_of_ne hjk with h2 | h2 <;>
    rcases lt_or_gt_of_ne hki with h3 | h3
  · exact (lt_irrefl i (lt_trans h1 (lt_trans h2 h3))).elim
  · -- i < j < k
    have ha : min (min i j) k = i := by
      simp [min_eq_left (le_of_lt h1), min_eq_left (le_of_lt h3)]
    have hc : max (max i j) k = k := by
      simp [max_eq_right (le_of_lt h1), max_eq_right (le_of_lt h2)]
    rw [ha, hc]
    simp only [ne_eq, not_true_eq_false, false_and, ↓reduceIte, ne_of_gt h1, ne_of_lt h2, and_self]
    refine ⟨h1, h2, ?_⟩; ext x; simp
  · -- k < i < j
    have ha : min (min i j) k = k := by
      simp [min_eq_left (le_of_lt h1), min_eq_right (le_of_lt h3)]
    have hc : max (max i j) k = j := by
      simp [max_eq_right (le_of_lt h1), max_eq_left (le_of_lt h2)]
    rw [ha, hc]
    simp only [ne_eq, ne_of_gt h3, ne_of_lt h1, not_false_eq_true, and_self, ↓reduceIte]
    refine ⟨h3, h1, ?_⟩; ext x; simp; tauto
  · -- i < k < j
    have ha : min (min i j) k = i := by
      simp [min_eq_left (le_of_lt h1), min_eq_left (le_of_lt h3)]
    have hc : max (max i j) k = j := by
      simp [max_eq_right (le_of_lt h1), max_eq_left (le_of_lt h2)]
    rw [ha, hc]
    simp only [ne_eq, not_true_eq_false, false_and, and_false, ↓reduceIte]
    refine ⟨h3, h2, ?_⟩; ext x; simp; tauto
  · -- j < k < i
    have ha : min (min i j) k = j := by
      simp [min_eq_right (le_of_lt h1), min_eq_left (le_of_lt h2)]
    have hc : max (max i j) k = i := by
      simp [max_eq_left (le_of_lt h1), max_eq_left (le_of_lt h3)]
    rw [ha, hc]
    simp only [ne_eq, not_true_eq_false, false_and, and_false, ↓reduceIte]
    refine ⟨h2, h3, ?_⟩; ext x; simp; tauto
  · -- j < i < k
    have ha : min (min i j) k = j := by
      simp [min_eq_right (le_of_lt h1), min_eq_left (le_of_lt h2)]
    have hc : max (max i j) k = k := by
      simp [max_eq_left (le_of_lt h1), max_eq_right (le_of_lt h3)]
    rw [ha, hc]
    simp only [ne_eq, ne_of_gt h1, ne_of_lt h3, not_false_eq_true, and_self, ↓reduceIte]
    refine ⟨h1, h3, ?_⟩; ext x; simp; tauto
  · -- k < j < i
    have ha : min (min i j) k = k := by
      simp [min_eq_right (le_of_lt h1), min_eq_right (le_of_lt h2)]
    have hc : max (max i j) k = i := by
      simp [max_eq_left (le_of_lt h1), max_eq_left (le_of_lt h3)]
    rw [ha, hc]
    simp only [ne_eq, not_true_eq_false, and_false, ↓reduceIte, ne_of_gt h2, ne_of_lt h1, and_self]
    refine ⟨h2, h1, ?_⟩; ext x; simp; tauto
  · exact (lt_irrefl i (lt_trans h3 (lt_trans h2 h1))).elim

/-- Extract the `InnerTriangle (faceSupGraph T p hm)` corresponding to a Type-3 child face
`q ∈ type3ChildFaces (subtreeAt p)`. -/
noncomputable def innerTriOfChildFace (T : StackTree) (p : FacePos T)
    (q : FacePos (subtreeAt p)) (hq : q ∈ type3ChildFaces (subtreeAt p)) :
    InnerTriangle (faceSupGraph T p (three_le_length_of_mem_type3ChildFaces T p hq)) := by
  let hm := three_le_length_of_mem_type3ChildFaces T p hq
  let L := type3Verts (subtreeAt p)
  have hvm := type3ChildFaces_verts_mem (subtreeAt p) (Sum.inr ∘ liftNodeAt p)
    (faceVerts T p).1 (faceVerts T p).2.1 (faceVerts T p).2.2 hq
  rw [← faceVerts_liftPosAt T p q] at hvm
  let w1 := Classical.choose hvm.1
  let w2 := Classical.choose hvm.2.1
  let w3 := Classical.choose hvm.2.2
  have hw1 := Classical.choose_spec hvm.1
  have hw2 := Classical.choose_spec hvm.2.1
  have hw3 := Classical.choose_spec hvm.2.2
  let i1 : Fin L.length := ⟨L.idxOf w1, List.idxOf_lt_length_iff.mpr hw1.1⟩
  let i2 : Fin L.length := ⟨L.idxOf w2, List.idxOf_lt_length_iff.mpr hw2.1⟩
  let i3 : Fin L.length := ⟨L.idxOf w3, List.idxOf_lt_length_iff.mpr hw3.1⟩
  have hget : ∀ (w : StackNode (subtreeAt p)) (hw : w ∈ L),
      L.get ⟨L.idxOf w, List.idxOf_lt_length_iff.mpr hw⟩ = w := fun w hw ↦ by
    simp
  have hne := faceVerts_pairwise_ne T (liftPosAt p q)
  have h12 : i1 ≠ i2 := fun h ↦ by
    have : w1 = w2 := by
      have := congrArg L.get h; rwa [hget w1 hw1.1, hget w2 hw2.1] at this
    exact hne.1 (hw1.2.symm.trans ((congrArg (Sum.inr ∘ liftNodeAt p) this).trans hw2.2))
  have h23 : i2 ≠ i3 := fun h ↦ by
    have : w2 = w3 := by
      have := congrArg L.get h; rwa [hget w2 hw2.1, hget w3 hw3.1] at this
    exact hne.2.1 (hw2.2.symm.trans ((congrArg (Sum.inr ∘ liftNodeAt p) this).trans hw3.2))
  have h31 : i3 ≠ i1 := fun h ↦ by
    have : w3 = w1 := by
      have := congrArg L.get h; rwa [hget w3 hw3.1, hget w1 hw1.1] at this
    exact hne.2.2 (hw3.2.symm.trans ((congrArg (Sum.inr ∘ liftNodeAt p) this).trans hw1.2))
  let s := sort3 i1 i2 i3
  have hs := sort3_spec h12 h23 h31
  have htri := faceVerts_isTriangle T (liftPosAt p q)
  have hadj_pair : ∀ x y : Fin L.length,
      x ∈ ({i1, i2, i3} : Set (Fin L.length)) →
      y ∈ ({i1, i2, i3} : Set (Fin L.length)) → x ≠ y →
      (faceSupGraph T p hm).Adj x y := by
    intro x y hx hy hxy
    apply compGraph_le_faceSupGraph T p hm
    change (stackGraph T).Adj (Sum.inr (liftNodeAt p (L.get x)))
      (Sum.inr (liftNodeAt p (L.get y)))
    have hval : ∀ z : Fin L.length, z ∈ ({i1, i2, i3} : Set (Fin L.length)) →
        (z = i1 ∧ Sum.inr (liftNodeAt p (L.get z)) = (faceVerts T (liftPosAt p q)).1) ∨
        (z = i2 ∧ Sum.inr (liftNodeAt p (L.get z)) = (faceVerts T (liftPosAt p q)).2.1) ∨
        (z = i3 ∧ Sum.inr (liftNodeAt p (L.get z)) = (faceVerts T (liftPosAt p q)).2.2) := by
      intro z hz
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
      rcases hz with rfl | rfl | rfl
      · exact Or.inl ⟨rfl, by simpa [i1, hget w1 hw1.1] using hw1.2⟩
      · exact Or.inr (Or.inl ⟨rfl, by simpa [i2, hget w2 hw2.1] using hw2.2⟩)
      · exact Or.inr (Or.inr ⟨rfl, by simpa [i3, hget w3 hw3.1] using hw3.2⟩)
    rcases hval x hx with ⟨rfl, hx'⟩ | ⟨rfl, hx'⟩ | ⟨rfl, hx'⟩ <;>
      rcases hval y hy with ⟨rfl, hy'⟩ | ⟨rfl, hy'⟩ | ⟨rfl, hy'⟩
    · exact (hxy rfl).elim
    · rw [hx', hy']; exact htri.1
    · rw [hx', hy']; exact htri.2.2.symm
    · rw [hx', hy']; exact htri.1.symm
    · exact (hxy rfl).elim
    · rw [hx', hy']; exact htri.2.1
    · rw [hx', hy']; exact htri.2.2
    · rw [hx', hy']; exact htri.2.1.symm
    · exact (hxy rfl).elim
  exact
    { a := s.1
      b := s.2.1
      c := s.2.2
      hab := hs.1
      hbc := hs.2.1
      adj_ab := hadj_pair s.1 s.2.1 (hs.2.2 ▸ by simp [s]) (hs.2.2 ▸ by simp [s]) (ne_of_lt hs.1)
      adj_bc := hadj_pair s.2.1 s.2.2 (hs.2.2 ▸ by simp [s]) (hs.2.2 ▸ by simp [s])
        (ne_of_lt hs.2.1)
      adj_ac := hadj_pair s.1 s.2.2 (hs.2.2 ▸ by simp [s]) (hs.2.2 ▸ by simp [s])
        (ne_of_lt (lt_trans hs.1 hs.2.1)) }

/-- The three vertices of `innerTriOfChildFace T p q hq` map bijectively onto the three vertices
of `faceVerts T (liftPosAt p q)`. -/
theorem innerTriOfChildFace_mem_iff (T : StackTree) (p : FacePos T)
    (q : FacePos (subtreeAt p)) (hq : q ∈ type3ChildFaces (subtreeAt p))
    (i : Fin (type3Verts (subtreeAt p)).length) :
    let t := innerTriOfChildFace T p q hq
    (i = t.a ∨ i = t.b ∨ i = t.c) ↔
      memTriple (Sum.inr (liftNodeAt p ((type3Verts (subtreeAt p)).get i)))
        (faceVerts T (liftPosAt p q)) := by
  dsimp only [innerTriOfChildFace]
  let L := type3Verts (subtreeAt p)
  have hvm := type3ChildFaces_verts_mem (subtreeAt p) (Sum.inr ∘ liftNodeAt p)
    (faceVerts T p).1 (faceVerts T p).2.1 (faceVerts T p).2.2 hq
  rw [← faceVerts_liftPosAt T p q] at hvm
  let w1 := Classical.choose hvm.1
  let w2 := Classical.choose hvm.2.1
  let w3 := Classical.choose hvm.2.2
  have hw1 := Classical.choose_spec hvm.1
  have hw2 := Classical.choose_spec hvm.2.1
  have hw3 := Classical.choose_spec hvm.2.2
  let i1 : Fin L.length := ⟨L.idxOf w1, List.idxOf_lt_length_iff.mpr hw1.1⟩
  let i2 : Fin L.length := ⟨L.idxOf w2, List.idxOf_lt_length_iff.mpr hw2.1⟩
  let i3 : Fin L.length := ⟨L.idxOf w3, List.idxOf_lt_length_iff.mpr hw3.1⟩
  have hget : ∀ (w : StackNode (subtreeAt p)) (hw : w ∈ L),
      L.get ⟨L.idxOf w, List.idxOf_lt_length_iff.mpr hw⟩ = w := fun w hw ↦ by
    simp
  have hne := faceVerts_pairwise_ne T (liftPosAt p q)
  have h12 : i1 ≠ i2 := fun h ↦ by
    have : w1 = w2 := by
      have := congrArg L.get h; rwa [hget w1 hw1.1, hget w2 hw2.1] at this
    exact hne.1 (hw1.2.symm.trans ((congrArg (Sum.inr ∘ liftNodeAt p) this).trans hw2.2))
  have h23 : i2 ≠ i3 := fun h ↦ by
    have : w2 = w3 := by
      have := congrArg L.get h; rwa [hget w2 hw2.1, hget w3 hw3.1] at this
    exact hne.2.1 (hw2.2.symm.trans ((congrArg (Sum.inr ∘ liftNodeAt p) this).trans hw3.2))
  have h31 : i3 ≠ i1 := fun h ↦ by
    have : w3 = w1 := by
      have := congrArg L.get h; rwa [hget w3 hw3.1, hget w1 hw1.1] at this
    exact hne.2.2 (hw3.2.symm.trans ((congrArg (Sum.inr ∘ liftNodeAt p) this).trans hw1.2))
  have hs := (sort3_spec h12 h23 h31).2.2
  have hset_eq : (i = (sort3 i1 i2 i3).1 ∨ i = (sort3 i1 i2 i3).2.1 ∨
      i = (sort3 i1 i2 i3).2.2) ↔ (i = i1 ∨ i = i2 ∨ i = i3) := by
    have hmem := Set.ext_iff.mp hs i
    simpa [Set.mem_insert_iff, Set.mem_singleton_iff] using hmem
  rw [hset_eq]
  have hnd : L.Nodup := nodup_type3Verts (subtreeAt p)
  have hget_inj : Function.Injective L.get := fun a b hab ↦ by
    have ha := List.Nodup.idxOf_getElem hnd a.val a.isLt
    have hb := List.Nodup.idxOf_getElem hnd b.val b.isLt
    exact Fin.ext (by rw [← ha, ← hb]; simpa using congrArg L.idxOf hab)
  have he1 : Sum.inr (liftNodeAt p (L.get i1)) = (faceVerts T (liftPosAt p q)).1 := by
    simpa [i1, hget w1 hw1.1] using hw1.2
  have he2 : Sum.inr (liftNodeAt p (L.get i2)) = (faceVerts T (liftPosAt p q)).2.1 := by
    simpa [i2, hget w2 hw2.1] using hw2.2
  have he3 : Sum.inr (liftNodeAt p (L.get i3)) = (faceVerts T (liftPosAt p q)).2.2 := by
    simpa [i3, hget w3 hw3.1] using hw3.2
  change (i = i1 ∨ i = i2 ∨ i = i3) ↔
    (Sum.inr (liftNodeAt p (L.get i)) = (faceVerts T (liftPosAt p q)).1 ∨
     Sum.inr (liftNodeAt p (L.get i)) = (faceVerts T (liftPosAt p q)).2.1 ∨
     Sum.inr (liftNodeAt p (L.get i)) = (faceVerts T (liftPosAt p q)).2.2)
  simp only [← he1, ← he2, ← he3, Sum.inr.injEq, (liftNodeAt_injective p).eq_iff,
    hget_inj.eq_iff]

/-- Exact equality between `tripleCycLo` (used by `sectorKey_order_iso_tripleCycLo`) and
`triCyclicKey` (used by `cyclic_top_side_separation`) on any incident Type-3 child face! -/
theorem tripleCycLo_eq_triCyclicKey (T : StackTree) (p : FacePos T)
    (u : StackNode (subtreeAt p)) (hu : u ∈ type3Verts (subtreeAt p))
    (q : FacePos (subtreeAt p)) (hq : q ∈ type3ChildFaces (subtreeAt p))
    (hinc : memTriple (Sum.inr (liftNodeAt p u)) (faceVerts T (liftPosAt p q))) :
    let L := type3Verts (subtreeAt p)
    let pos : StackVert T → ℕ := fun v ↦
      match v with
      | Sum.inl _ => 0
      | Sum.inr z =>
        if hz : inSubFace p z then
          cycPos L.length (L.idxOf u) (L.idxOf (subNodeOfIn p z hz))
        else 0
    let iu : Fin L.length := ⟨L.idxOf u, List.idxOf_lt_length_iff.mpr hu⟩
    tripleCycLo pos (Sum.inr (liftNodeAt p u)) (faceVerts T (liftPosAt p q)) =
      OuterplanarEnvelopeDrawing.triCyclicKey iu (innerTriOfChildFace T p q hq) := by
  intro L pos iu
  set t := innerTriOfChildFace T p q hq
  have hnd : L.Nodup := nodup_type3Verts (subtreeAt p)
  have hget_iu : L.get iu = u := by
    simp [iu]
  have hpos_get : ∀ i : Fin L.length,
      pos (Sum.inr (liftNodeAt p (L.get i))) = cycPos L.length iu.val i.val := fun i ↦ by
    have hin : inSubFace p (liftNodeAt p (L.get i)) := inSubFace_liftNodeAt p (L.get i)
    have hsub : subNodeOfIn p (liftNodeAt p (L.get i)) hin = L.get i :=
      liftNodeAt_injective p (liftNodeAt_subNodeOfIn p (liftNodeAt p (L.get i)) hin)
    have hidx : L.idxOf (L.get i) = i.val := by
      simpa using List.Nodup.idxOf_getElem hnd i.val i.isLt
    simp only [pos, hin, ↓reduceDIte, hsub, hidx, iu]
  have hiu_mem : iu = t.a ∨ iu = t.b ∨ iu = t.c :=
    (innerTriOfChildFace_mem_iff T p q hq iu).mpr (by dsimp only [L] at hget_iu; rwa [hget_iu])
  let f := fun i : Fin L.length ↦ (Sum.inr (liftNodeAt p (L.get i)) : StackVert T)
  have hf_a : memTriple (f t.a) (faceVerts T (liftPosAt p q)) :=
    (innerTriOfChildFace_mem_iff T p q hq t.a).mp (Or.inl rfl)
  have hf_b : memTriple (f t.b) (faceVerts T (liftPosAt p q)) :=
    (innerTriOfChildFace_mem_iff T p q hq t.b).mp (Or.inr (Or.inl rfl))
  have hf_c : memTriple (f t.c) (faceVerts T (liftPosAt p q)) :=
    (innerTriOfChildFace_mem_iff T p q hq t.c).mp (Or.inr (Or.inr rfl))
  have hf_inj : Function.Injective f := by
    intro x y hxy
    have hx := List.Nodup.idxOf_getElem hnd x.val x.isLt
    have hy := List.Nodup.idxOf_getElem hnd y.val y.isLt
    have hget_eq : L.get x = L.get y := liftNodeAt_injective p (Sum.inr.inj hxy)
    exact Fin.ext (by rw [← hx, ← hy]; simpa using congrArg L.idxOf hget_eq)
  -- Helper: `tripleCycLo pos (f i0) tr = min (pos (f i1)) (pos (f i2))`.
  have hlo_eq : ∀ {i0 i1 i2 : Fin L.length}, i0 ≠ i1 → i1 ≠ i2 → i2 ≠ i0 →
      memTriple (f i0) (faceVerts T (liftPosAt p q)) →
      memTriple (f i1) (faceVerts T (liftPosAt p q)) →
      memTriple (f i2) (faceVerts T (liftPosAt p q)) →
      tripleCycLo pos (f i0) (faceVerts T (liftPosAt p q)) = min (pos (f i1)) (pos (f i2)) := by
    intro i0 i1 i2 h01 h12 h20 m0 m1 m2
    have h01' := hf_inj.ne h01
    have h12' := hf_inj.ne h12
    have h20' := hf_inj.ne h20
    rcases m0 with h0 | h0 | h0 <;> rcases m1 with h1 | h1 | h1 <;> rcases m2 with h2 | h2 | h2
    all_goals
      try exact (h01' (h0.trans h1.symm)).elim
      try exact (h12' (h1.trans h2.symm)).elim
      try exact (h20' (h2.trans h0.symm)).elim
    all_goals (rw [h0, h1] at h01'; rw [h2, h0] at h20'; rw [h0, h1, h2])
    · exact tripleCycLo_of_fst pos _ _ rfl
    · rw [tripleCycLo_of_fst pos _ _ rfl]; exact min_comm _ _
    · exact tripleCycLo_of_snd pos _ _ h01'.symm rfl
    · rw [tripleCycLo_of_snd pos _ _ h20' rfl]; exact min_comm _ _
    · exact tripleCycLo_of_thd pos _ _ h01'.symm h20'
    · rw [tripleCycLo_of_thd pos _ _ h20' h01'.symm]; exact min_comm _ _
  have hab := t.hab; have hbc := t.hbc
  have h12 : t.a ≠ t.b := ne_of_lt hab
  have h23 : t.b ≠ t.c := ne_of_lt hbc
  have h31 : t.c ≠ t.a := ne_of_gt (lt_trans hab hbc)
  have hfu : Sum.inr (liftNodeAt p u) = f iu := by dsimp only [f]; rw [hget_iu]
  rw [hfu]
  rcases hiu_mem with h | h | h
  · rw [h, hlo_eq h12 h23 h31 hf_a hf_b hf_c, hpos_get t.b, hpos_get t.c,
      OuterplanarEnvelopeDrawing.triCyclicKey_of_a rfl, h]
    rw [cycPos_of_le (le_of_lt hab), cycPos_of_le (le_of_lt (lt_trans hab hbc))]
    omega
  · rw [h, hlo_eq h23 h31 h12 hf_b hf_c hf_a, hpos_get t.c, hpos_get t.a,
      OuterplanarEnvelopeDrawing.triCyclicKey_of_b h12 rfl, h]
    have hc_lt : t.c.val < L.length := t.c.isLt
    rw [cycPos_of_le (le_of_lt hbc), cycPos_of_gt hab]
    omega
  · rw [h, hlo_eq h31 h12 h23 hf_c hf_a hf_b, hpos_get t.a, hpos_get t.b,
      OuterplanarEnvelopeDrawing.triCyclicKey_of_c h31.symm h23, h]
    rw [cycPos_of_gt (lt_trans hab hbc), cycPos_of_gt hbc]
    dsimp only [L]; omega

/-- Distinct Type-3 child faces `q₁, q₂ ∈ type3ChildFaces (subtreeAt p)` map to distinct
`InnerTriangle`s of `faceSupGraph T p hm`! -/
theorem innerTriOfChildFace_injective (T : StackTree) (p : FacePos T)
    {q₁ q₂ : FacePos (subtreeAt p)} (hq₁ : q₁ ∈ type3ChildFaces (subtreeAt p))
    (hq₂ : q₂ ∈ type3ChildFaces (subtreeAt p))
    (heq : innerTriOfChildFace T p q₁ hq₁ = innerTriOfChildFace T p q₂ hq₂) :
    q₁ = q₂ := by
  set L := type3Verts (subtreeAt p)
  set t₁ := innerTriOfChildFace T p q₁ hq₁
  set u := L.get t₁.a
  have hu : u ∈ L := List.get_mem L t₁.a
  have hinc₁ : memTriple (Sum.inr (liftNodeAt p u)) (faceVerts T (liftPosAt p q₁)) :=
    (innerTriOfChildFace_mem_iff T p q₁ hq₁ t₁.a).mp (Or.inl rfl)
  have hinc₂ : memTriple (Sum.inr (liftNodeAt p u)) (faceVerts T (liftPosAt p q₂)) :=
    (innerTriOfChildFace_mem_iff T p q₂ hq₂ t₁.a).mp (by rw [← heq]; exact Or.inl rfl)
  -- `u` lies in both `faceVertsAt ... q₁` and `faceVertsAt ... q₂`.
  have htr_ne : ∀ r : StackVert T, memTriple r (faceVerts T p) →
      ∀ k : StackNode (subtreeAt p), Sum.inr (liftNodeAt p k) ≠ r := by
    suffices h : ∀ {t : StackTree} (emb : StackNode t → StackVert T) (a b c : StackVert T)
        (d : ℕ), vertDepth T a ≤ d → vertDepth T b ≤ d → vertDepth T c ≤ d →
        (∀ z : StackNode t, vertDepth T (emb z) = d + 1 + nodeDepth z) →
        ∀ (rpos : FacePos t) (r : StackVert T), memTriple r (faceVertsAt emb a b c rpos) →
        ∀ k : StackNode (subtreeAt rpos), emb (liftNodeAt rpos k) ≠ r from
      h Sum.inr (Sum.inl 0) (Sum.inl 1) (Sum.inl 2) 0
        (by simp [vertDepth_inl]) (by simp [vertDepth_inl]) (by simp [vertDepth_inl])
        (fun z ↦ by rw [vertDepth_inr]; omega) p
    intro t; induction t with
    | leaf => intro _ _ _ _ _ _ _ _ _ rpos _ _ k; cases rpos; exact nomatch k
    | node s0 s1 s2 ih0 ih1 ih2 =>
      intro emb a b c d ha hb hc hemb rpos r hr k
      have hroot : vertDepth T (emb .root) = d + 1 := by
        simpa [nodeDepth_root] using hemb .root
      cases rpos with
      | here =>
        have hk := hemb k
        rcases hr with rfl | rfl | rfl <;>
          (intro he; change emb k = _ at he; rw [he] at hk; omega)
      | go0 r0 =>
        exact ih0 (emb ∘ .child0) a b (emb .root) (d + 1) (by omega) (by omega) (by omega)
          (fun z ↦ by
            have h := hemb (StackNode.child0 z); rw [nodeDepth_child0] at h
            dsimp only [Function.comp_apply]; omega) r0 r hr k
      | go1 r1 =>
        exact ih1 (emb ∘ .child1) b c (emb .root) (d + 1) (by omega) (by omega) (by omega)
          (fun z ↦ by
            have h := hemb (StackNode.child1 z); rw [nodeDepth_child1] at h
            dsimp only [Function.comp_apply]; omega) r1 r hr k
      | go2 r2 =>
        exact ih2 (emb ∘ .child2) c a (emb .root) (d + 1) (by omega) (by omega) (by omega)
          (fun z ↦ by
            have h := hemb (StackNode.child2 z); rw [nodeDepth_child2] at h
            dsimp only [Function.comp_apply]; omega) r2 r hr k
  have htr_ne_u : ∀ k : StackNode (subtreeAt p),
      Sum.inr (liftNodeAt p k) ≠ (faceVerts T p).1 ∧
      Sum.inr (liftNodeAt p k) ≠ (faceVerts T p).2.1 ∧
      Sum.inr (liftNodeAt p k) ≠ (faceVerts T p).2.2 := fun k ↦
    ⟨htr_ne _ (Or.inl rfl) k, htr_ne _ (Or.inr (Or.inl rfl)) k,
      htr_ne _ (Or.inr (Or.inr rfl)) k⟩
  have hne_p := faceVerts_pairwise_ne T p
  have hk₁_some : (sectorKeyAtNode u q₁).isSome := by
    rw [sectorKeyAtNode_isSome_iff_mem (Sum.inr ∘ liftNodeAt p) (faceVerts T p).1
      (faceVerts T p).2.1 (faceVerts T p).2.2
      (Sum.inr_injective.comp (liftNodeAt_injective p))
      hne_p.1 hne_p.2.1 hne_p.2.2 htr_ne_u u q₁, ← faceVerts_liftPosAt T p q₁]
    exact hinc₁
  have hk₂_some : (sectorKeyAtNode u q₂).isSome := by
    rw [sectorKeyAtNode_isSome_iff_mem (Sum.inr ∘ liftNodeAt p) (faceVerts T p).1
      (faceVerts T p).2.1 (faceVerts T p).2.2
      (Sum.inr_injective.comp (liftNodeAt_injective p))
      hne_p.1 hne_p.2.1 hne_p.2.2 htr_ne_u u q₂, ← faceVerts_liftPosAt T p q₂]
    exact hinc₂
  obtain ⟨k₁, hk₁⟩ := Option.isSome_iff_exists.mp hk₁_some
  obtain ⟨k₂, hk₂⟩ := Option.isSome_iff_exists.mp hk₂_some
  obtain ⟨shift, hiso⟩ := sectorKey_order_iso_tripleCycLo T p u hu
  have hlo₁ := tripleCycLo_eq_triCyclicKey T p u hu q₁ hq₁ hinc₁
  have hlo₂ := tripleCycLo_eq_triCyclicKey T p u hu q₂ hq₂ hinc₂
  dsimp only at hlo₁ hlo₂ hiso
  have hlo_eq : tripleCycLo
      (fun v : StackVert T ↦ match v with
        | Sum.inl _ => 0
        | Sum.inr z => if hz : inSubFace p z then
            cycPos (type3Verts (subtreeAt p)).length ((type3Verts (subtreeAt p)).idxOf u)
              ((type3Verts (subtreeAt p)).idxOf (subNodeOfIn p z hz)) else 0)
      (Sum.inr (liftNodeAt p u)) (faceVerts T (liftPosAt p q₁)) =
      tripleCycLo
      (fun v : StackVert T ↦ match v with
        | Sum.inl _ => 0
        | Sum.inr z => if hz : inSubFace p z then
            cycPos (type3Verts (subtreeAt p)).length ((type3Verts (subtreeAt p)).idxOf u)
              ((type3Verts (subtreeAt p)).idxOf (subNodeOfIn p z hz)) else 0)
      (Sum.inr (liftNodeAt p u)) (faceVerts T (liftPosAt p q₂)) := by
    rw [hlo₁, hlo₂]
    exact congrArg _ heq
  rcases sectorKeyLt_trichotomy (shiftSector shift k₁) (shiftSector shift k₂) with hlt | hkeq | hgt
  · exact (ne_of_lt ((hiso q₁ hq₁ q₂ hq₂ k₁ k₂ hk₁ hk₂).mpr hlt) hlo_eq).elim
  · have hk : k₁ = k₂ := shiftSector_injective shift hkeq
    exact sectorKeyAtNode_injective u hk₁ (hk ▸ hk₂)
  · exact (ne_of_lt ((hiso q₂ hq₂ q₁ hq₁ k₂ k₁ hk₂ hk₁).mpr hgt) hlo_eq.symm).elim

end FaceEnvelope

/-! ### 3. Type-3 Face Hierarchy, Peeling Levels, and Global Five-Queue Layout -/

section GlobalLayout

/-- Prefix relation on `FacePos t`: `isPrefixPos p r` holds iff `r` lies in the subtree at `p`. -/
@[expose] def isPrefixPos : {t : StackTree} → FacePos t → FacePos t → Prop
  | _, .here, _ => True
  | .node _ _ _, .go0 p, .go0 r => isPrefixPos p r
  | .node _ _ _, .go1 p, .go1 r => isPrefixPos p r
  | .node _ _ _, .go2 p, .go2 r => isPrefixPos p r
  | .node _ _ _, .go0 _, .here => False
  | .node _ _ _, .go0 _, .go1 _ => False
  | .node _ _ _, .go0 _, .go2 _ => False
  | .node _ _ _, .go1 _, .here => False
  | .node _ _ _, .go1 _, .go0 _ => False
  | .node _ _ _, .go1 _, .go2 _ => False
  | .node _ _ _, .go2 _, .here => False
  | .node _ _ _, .go2 _, .go0 _ => False
  | .node _ _ _, .go2 _, .go1 _ => False

theorem isPrefixPos_liftPosAt : ∀ {t : StackTree} (p : FacePos t) (q : FacePos (subtreeAt p)),
    isPrefixPos p (liftPosAt p q)
  | _, .here, _ => trivial
  | .node _ _ _, .go0 p, q => isPrefixPos_liftPosAt p q
  | .node _ _ _, .go1 p, q => isPrefixPos_liftPosAt p q
  | .node _ _ _, .go2 p, q => isPrefixPos_liftPosAt p q

theorem liftPosAt_here : ∀ {t : StackTree} (p : FacePos t), liftPosAt p .here = p
  | _, .here => rfl
  | .node _ _ _, .go0 p => congrArg FacePos.go0 (liftPosAt_here p)
  | .node _ _ _, .go1 p => congrArg FacePos.go1 (liftPosAt_here p)
  | .node _ _ _, .go2 p => congrArg FacePos.go2 (liftPosAt_here p)

theorem isPrefixPos_trans : ∀ {t : StackTree} {p₁ p₂ p₃ : FacePos t},
    isPrefixPos p₁ p₂ → isPrefixPos p₂ p₃ → isPrefixPos p₁ p₃ := by
  intro t; induction t with
  | leaf => intro p₁ p₂ p₃ _ _; cases p₁; trivial
  | node t0 t1 t2 ih0 ih1 ih2 =>
    intro p₁ p₂ p₃ h12 h23
    cases p₁ with
    | here => trivial
    | go0 a =>
      cases p₂ with
      | go0 b =>
        cases p₃ with
        | go0 c => exact ih0 h12 h23
        | here | go1 _ | go2 _ => exact False.elim h23
      | here | go1 _ | go2 _ => exact False.elim h12
    | go1 a =>
      cases p₂ with
      | go1 b =>
        cases p₃ with
        | go1 c => exact ih1 h12 h23
        | here | go0 _ | go2 _ => exact False.elim h23
      | here | go0 _ | go2 _ => exact False.elim h12
    | go2 a =>
      cases p₂ with
      | go2 b =>
        cases p₃ with
        | go2 c => exact ih2 h12 h23
        | here | go0 _ | go1 _ => exact False.elim h23
      | here | go0 _ | go1 _ => exact False.elim h12

theorem isPrefixPos_total_of_common : ∀ {t : StackTree} {p₁ p₂ r : FacePos t},
    isPrefixPos p₁ r → isPrefixPos p₂ r → isPrefixPos p₁ p₂ ∨ isPrefixPos p₂ p₁ := by
  intro t; induction t with
  | leaf => intro p₁ _ _ _ _; cases p₁; exact Or.inl trivial
  | node t0 t1 t2 ih0 ih1 ih2 =>
    intro p₁ p₂ r h1 h2
    cases p₁ with
    | here => exact Or.inl trivial
    | go0 a =>
      cases p₂ with
      | here => exact Or.inr trivial
      | go0 b =>
        cases r with
        | go0 c => exact ih0 h1 h2
        | here | go1 _ | go2 _ => exact False.elim h1
      | go1 _ | go2 _ =>
        cases r with
        | go0 _ => exact False.elim h2
        | here | go1 _ | go2 _ => exact False.elim h1
    | go1 a =>
      cases p₂ with
      | here => exact Or.inr trivial
      | go1 b =>
        cases r with
        | go1 c => exact ih1 h1 h2
        | here | go0 _ | go2 _ => exact False.elim h1
      | go0 _ | go2 _ =>
        cases r with
        | go1 _ => exact False.elim h2
        | here | go0 _ | go2 _ => exact False.elim h1
    | go2 a =>
      cases p₂ with
      | here => exact Or.inr trivial
      | go2 b =>
        cases r with
        | go2 c => exact ih2 h1 h2
        | here | go0 _ | go1 _ => exact False.elim h1
      | go0 _ | go1 _ =>
        cases r with
        | go2 _ => exact False.elim h2
        | here | go0 _ | go1 _ => exact False.elim h1

theorem isPrefixPos_liftPosAt_cancel : ∀ {t : StackTree} (p : FacePos t)
    {q₁ q₂ : FacePos (subtreeAt p)},
    isPrefixPos (liftPosAt p q₁) (liftPosAt p q₂) → isPrefixPos q₁ q₂
  | _, .here, _, _, h => h
  | .node _ _ _, .go0 p, _, _, h => isPrefixPos_liftPosAt_cancel p h
  | .node _ _ _, .go1 p, _, _, h => isPrefixPos_liftPosAt_cancel p h
  | .node _ _ _, .go2 p, _, _, h => isPrefixPos_liftPosAt_cancel p h

theorem exists_liftPosAt_of_isPrefixPos : ∀ {t : StackTree} {p r : FacePos t},
    isPrefixPos p r → ∃ q : FacePos (subtreeAt p), r = liftPosAt p q := by
  intro t; induction t with
  | leaf => intro p r _; cases p; exact ⟨r, rfl⟩
  | node t0 t1 t2 ih0 ih1 ih2 =>
    intro p r h
    cases p with
    | here => exact ⟨r, rfl⟩
    | go0 p' =>
      cases r with
      | go0 r' => obtain ⟨q, hq⟩ := ih0 h; exact ⟨q, congrArg FacePos.go0 hq⟩
      | _ => exact h.elim
    | go1 p' =>
      cases r with
      | go1 r' => obtain ⟨q, hq⟩ := ih1 h; exact ⟨q, congrArg FacePos.go1 hq⟩
      | _ => exact h.elim
    | go2 p' =>
      cases r with
      | go2 r' => obtain ⟨q, hq⟩ := ih2 h; exact ⟨q, congrArg FacePos.go2 hq⟩
      | _ => exact h.elim

/-- Every non-root face `r ≠ .here` in a `StackTree` contains at least one interior node. -/
private lemma exists_node_mem_faceVertsAt_of_ne_here {V : Type*} :
    ∀ {t : StackTree} (emb : StackNode t → V) (a b c : V) (r : FacePos t),
      r ≠ .here → ∃ w : StackNode t, memTriple (emb w) (faceVertsAt emb a b c r)
  | .leaf, _, _, _, _, .here, h => (h rfl).elim
  | .node _ _ _, _, _, _, _, .here, h => (h rfl).elim
  | .node t0 t1 t2, emb, a, b, _, .go0 r, _ => by
    cases r with
    | here => exact ⟨.root, Or.inr (Or.inr rfl)⟩
    | go0 r' =>
      obtain ⟨w, hw⟩ := exists_node_mem_faceVertsAt_of_ne_here (emb ∘ .child0) a b (emb .root)
        (.go0 r') (by simp)
      exact ⟨.child0 w, hw⟩
    | go1 r' =>
      obtain ⟨w, hw⟩ := exists_node_mem_faceVertsAt_of_ne_here (emb ∘ .child0) a b (emb .root)
        (.go1 r') (by simp)
      exact ⟨.child0 w, hw⟩
    | go2 r' =>
      obtain ⟨w, hw⟩ := exists_node_mem_faceVertsAt_of_ne_here (emb ∘ .child0) a b (emb .root)
        (.go2 r') (by simp)
      exact ⟨.child0 w, hw⟩
  | .node t0 t1 t2, emb, _, b, c, .go1 r, _ => by
    cases r with
    | here => exact ⟨.root, Or.inr (Or.inr rfl)⟩
    | go0 r' =>
      obtain ⟨w, hw⟩ := exists_node_mem_faceVertsAt_of_ne_here (emb ∘ .child1) b c (emb .root)
        (.go0 r') (by simp)
      exact ⟨.child1 w, hw⟩
    | go1 r' =>
      obtain ⟨w, hw⟩ := exists_node_mem_faceVertsAt_of_ne_here (emb ∘ .child1) b c (emb .root)
        (.go1 r') (by simp)
      exact ⟨.child1 w, hw⟩
    | go2 r' =>
      obtain ⟨w, hw⟩ := exists_node_mem_faceVertsAt_of_ne_here (emb ∘ .child1) b c (emb .root)
        (.go2 r') (by simp)
      exact ⟨.child1 w, hw⟩
  | .node t0 t1 t2, emb, a, _, c, .go2 r, _ => by
    cases r with
    | here => exact ⟨.root, Or.inr (Or.inr rfl)⟩
    | go0 r' =>
      obtain ⟨w, hw⟩ := exists_node_mem_faceVertsAt_of_ne_here (emb ∘ .child2) c a (emb .root)
        (.go0 r') (by simp)
      exact ⟨.child2 w, hw⟩
    | go1 r' =>
      obtain ⟨w, hw⟩ := exists_node_mem_faceVertsAt_of_ne_here (emb ∘ .child2) c a (emb .root)
        (.go1 r') (by simp)
      exact ⟨.child2 w, hw⟩
    | go2 r' =>
      obtain ⟨w, hw⟩ := exists_node_mem_faceVertsAt_of_ne_here (emb ∘ .child2) c a (emb .root)
        (.go2 r') (by simp)
      exact ⟨.child2 w, hw⟩

/-- `type3ChildFaces t` is an antichain under `isPrefixPos`: no child face is a strict prefix of
another. -/
theorem type3ChildFaces_antichain (t : StackTree) {q₁ q₂ : FacePos t}
    (hq₁ : q₁ ∈ type3ChildFaces t) (hq₂ : q₂ ∈ type3ChildFaces t)
    (hpre : isPrefixPos q₁ q₂) : q₁ = q₂ := by
  obtain ⟨r, rfl⟩ := exists_liftPosAt_of_isPrefixPos hpre
  by_cases hr : r = .here
  · subst hr; exact (liftPosAt_here q₁).symm
  · exfalso
    obtain ⟨w, hw⟩ := exists_node_mem_faceVertsAt_of_ne_here
      (Sum.inr ∘ liftNodeAt q₁ : StackNode (subtreeAt q₁) → Fin 3 ⊕ StackNode t)
      (faceVertsAt Sum.inr (Sum.inl 0) (Sum.inl 1) (Sum.inl 2) q₁).1
      (faceVertsAt Sum.inr (Sum.inl 0) (Sum.inl 1) (Sum.inl 2) q₁).2.1
      (faceVertsAt Sum.inr (Sum.inl 0) (Sum.inl 1) (Sum.inl 2) q₁).2.2 r hr
    rw [← faceVertsAt_liftPosAt Sum.inr (Sum.inl 0) (Sum.inl 1) (Sum.inl 2) q₁ r] at hw
    have hvm := type3ChildFaces_verts_mem t (Sum.inr : StackNode t → Fin 3 ⊕ StackNode t)
      (Sum.inl 0) (Sum.inl 1) (Sum.inl 2) hq₂
    have hw_mem : liftNodeAt q₁ w ∈ type3Verts t := by
      rcases hw with h | h | h
      · obtain ⟨z, hz, hz'⟩ := hvm.1; cases h.trans hz'.symm; exact hz
      · obtain ⟨z, hz, hz'⟩ := hvm.2.1; cases h.trans hz'.symm; exact hz
      · obtain ⟨z, hz, hz'⟩ := hvm.2.2; cases h.trans hz'.symm; exact hz
    rcases type3_partition t (liftNodeAt q₁ w) with ⟨_, hno⟩ | ⟨hnot, _⟩
    · exact hno q₁ hq₁ (inSubFace_liftNodeAt q₁ w)
    · exact hnot hw_mem

/-- The list of all Type-3 faces of `T` at peeling level `j`. -/
@[expose] def type3FacesAt (T : StackTree) : ℕ → List (FacePos T)
  | 0 => [.here]
  | j + 1 => (type3FacesAt T j).flatMap fun p ↦ (type3ChildFaces (subtreeAt p)).map (liftPosAt p)

theorem type3FacesAt_zero (T : StackTree) : type3FacesAt T 0 = [.here] := rfl

theorem type3FacesAt_succ (T : StackTree) (j : ℕ) :
    type3FacesAt T (j + 1) =
      (type3FacesAt T j).flatMap fun p ↦ (type3ChildFaces (subtreeAt p)).map (liftPosAt p) := rfl

theorem type3FacesAt_antichain (T : StackTree) : ∀ (j : ℕ) {p₁ p₂ : FacePos T},
    p₁ ∈ type3FacesAt T j → p₂ ∈ type3FacesAt T j → isPrefixPos p₁ p₂ → p₁ = p₂
  | 0, p₁, p₂, h1, h2, _ => by
    simp only [type3FacesAt, List.mem_singleton] at h1 h2; rw [h1, h2]
  | j + 1, p₁, p₂, h1, h2, hpre => by
    simp only [type3FacesAt, List.mem_flatMap, List.mem_map] at h1 h2
    obtain ⟨par₁, hpar₁, q₁, hq₁, rfl⟩ := h1
    obtain ⟨par₂, hpar₂, q₂, hq₂, rfl⟩ := h2
    have hpre₁ : isPrefixPos par₁ (liftPosAt par₂ q₂) :=
      isPrefixPos_trans (isPrefixPos_liftPosAt par₁ q₁) hpre
    have hpar_eq : par₁ = par₂ := by
      rcases isPrefixPos_total_of_common hpre₁ (isPrefixPos_liftPosAt par₂ q₂) with h | h
      · exact type3FacesAt_antichain T j hpar₁ hpar₂ h
      · exact (type3FacesAt_antichain T j hpar₂ hpar₁ h).symm
    subst hpar_eq
    have hq_eq := type3ChildFaces_antichain (subtreeAt par₁) hq₁ hq₂
      (isPrefixPos_liftPosAt_cancel par₁ hpre)
    rw [hq_eq]

/-- Every `p ∈ type3FacesAt T (j + 1)` has a unique parent `(par, q)` with `par ∈ type3FacesAt T j`,
`q ∈ type3ChildFaces (subtreeAt par)`, and `p = liftPosAt par q`. -/
theorem type3FacesAt_parent_unique (T : StackTree) {j : ℕ}
    {par₁ par₂ : FacePos T} (hp₁ : par₁ ∈ type3FacesAt T j) (hp₂ : par₂ ∈ type3FacesAt T j)
    {q₁ : FacePos (subtreeAt par₁)} {q₂ : FacePos (subtreeAt par₂)}
    (heq : liftPosAt par₁ q₁ = liftPosAt par₂ q₂) :
    par₁ = par₂ ∧ HEq q₁ q₂ := by
  have h1 : isPrefixPos par₁ (liftPosAt par₂ q₂) := heq ▸ isPrefixPos_liftPosAt par₁ q₁
  have h2 : isPrefixPos par₂ (liftPosAt par₂ q₂) := isPrefixPos_liftPosAt par₂ q₂
  have hpar : par₁ = par₂ := by
    rcases isPrefixPos_total_of_common h1 h2 with h | h
    · exact type3FacesAt_antichain T j hp₁ hp₂ h
    · exact (type3FacesAt_antichain T j hp₂ hp₁ h).symm
  subst hpar
  exact ⟨rfl, heq_of_eq (liftPosAt_injective par₁ heq)⟩

/-- Helper: `inSubFace (liftPosAt p q) x` iff `x` lies in `p` and its sub-node lies in `q`. -/
theorem inSubFace_liftPosAt_iff : ∀ {t : StackTree} (p : FacePos t) (q : FacePos (subtreeAt p))
    (x : StackNode t),
    inSubFace (liftPosAt p q) x ↔ ∃ h : inSubFace p x, inSubFace q (subNodeOfIn p x h)
  | _, .here, _, _ => ⟨fun h ↦ ⟨trivial, h⟩, fun ⟨_, h⟩ ↦ h⟩
  | .node _ _ _, .go0 p, q, .child0 x => inSubFace_liftPosAt_iff p q x
  | .node _ _ _, .go1 p, q, .child1 x => inSubFace_liftPosAt_iff p q x
  | .node _ _ _, .go2 p, q, .child2 x => inSubFace_liftPosAt_iff p q x
  | .node _ _ _, .go0 _, _, .root => by simp [inSubFace, liftPosAt]
  | .node _ _ _, .go0 _, _, .child1 _ => by simp [inSubFace, liftPosAt]
  | .node _ _ _, .go0 _, _, .child2 _ => by simp [inSubFace, liftPosAt]
  | .node _ _ _, .go1 _, _, .root => by simp [inSubFace, liftPosAt]
  | .node _ _ _, .go1 _, _, .child0 _ => by simp [inSubFace, liftPosAt]
  | .node _ _ _, .go1 _, _, .child2 _ => by simp [inSubFace, liftPosAt]
  | .node _ _ _, .go2 _, _, .root => by simp [inSubFace, liftPosAt]
  | .node _ _ _, .go2 _, _, .child0 _ => by simp [inSubFace, liftPosAt]
  | .node _ _ _, .go2 _, _, .child1 _ => by simp [inSubFace, liftPosAt]

/-- Boundary peeling level invariant: for every `p ∈ type3FacesAt T j`:
(1) all three vertices of `faceVerts T p` have `stackLevel = j`,
(2) for every `x` with `inSubFace p x`, `stackLevel T (Sum.inr x) = j + 1 ↔
    subNodeOfIn p x h ∈ type3Verts (subtreeAt p)`, and
(3) every `x` with `inSubFace p x` has `j + 1 ≤ stackLevel T (Sum.inr x)`. -/
theorem type3FacesAt_level_spec (T : StackTree) :
    ∀ (j : ℕ) (p : FacePos T), p ∈ type3FacesAt T j →
      (stackLevel T (faceVerts T p).1 = j ∧
       stackLevel T (faceVerts T p).2.1 = j ∧
       stackLevel T (faceVerts T p).2.2 = j) ∧
      (∀ (x : StackNode T) (hx : inSubFace p x),
        (stackLevel T (Sum.inr x) = j + 1 ↔ subNodeOfIn p x hx ∈ type3Verts (subtreeAt p)) ∧
        j + 1 ≤ stackLevel T (Sum.inr x)) := by
  intro j
  induction j with
  | zero =>
    intro p hp
    simp only [type3FacesAt, List.mem_singleton] at hp; subst hp
    refine ⟨⟨by simp [faceVerts_here, stackLevel_inl],
      by simp [faceVerts_here, stackLevel_inl],
      by simp [faceVerts_here, stackLevel_inl]⟩, fun x _ ↦ ?_⟩
    have hmem := mem_type3Verts_iff_stackLevelAux 0 T x
    have hge : 1 ≤ stackLevel T (Sum.inr x) := by
      have : ∀ (t : StackTree) (a b c : ℕ) (z : StackNode t),
          min a (min b c) + 1 ≤ stackLevelAux a b c z := by
        intro t; induction t with
        | leaf => intro _ _ _ z; exact nomatch z
        | node t0 t1 t2 ih0 ih1 ih2 =>
          intro a b c z
          cases z with
          | root => exact le_rfl
          | child0 z' =>
            have := ih0 a b (min a (min b c) + 1) z'; rw [stackLevelAux_child0]; omega
          | child1 z' =>
            have := ih1 b c (min a (min b c) + 1) z'; rw [stackLevelAux_child1]; omega
          | child2 z' =>
            have := ih2 c a (min a (min b c) + 1) z'; rw [stackLevelAux_child2]; omega
      simpa [stackLevel_inr] using this T 0 0 0 x
    exact ⟨hmem.symm, hge⟩
  | succ j ih =>
    intro p hp
    simp only [type3FacesAt, List.mem_flatMap, List.mem_map] at hp
    obtain ⟨par, hpar, q, hq, rfl⟩ := hp
    obtain ⟨hbd_par, hin_par⟩ := ih par hpar
    have hvm := type3ChildFaces_verts_mem (subtreeAt par) (Sum.inr ∘ liftNodeAt par)
      (faceVerts T par).1 (faceVerts T par).2.1 (faceVerts T par).2.2 hq
    rw [← faceVerts_liftPosAt T par q] at hvm
    have hlv_eq : ∀ z : StackVert T, (∃ w ∈ type3Verts (subtreeAt par),
        Sum.inr (liftNodeAt par w) = z) → stackLevel T z = j + 1 := by
      rintro z ⟨w, hw, rfl⟩
      have hin := inSubFace_liftNodeAt par w
      have hsub : subNodeOfIn par (liftNodeAt par w) hin = w :=
        liftNodeAt_injective par (liftNodeAt_subNodeOfIn par (liftNodeAt par w) hin)
      exact ((hin_par (liftNodeAt par w) hin).1.mpr (by rw [hsub]; exact hw))
    have hbd : stackLevel T (faceVerts T (liftPosAt par q)).1 = j + 1 ∧
        stackLevel T (faceVerts T (liftPosAt par q)).2.1 = j + 1 ∧
        stackLevel T (faceVerts T (liftPosAt par q)).2.2 = j + 1 :=
      ⟨hlv_eq _ hvm.1, hlv_eq _ hvm.2.1, hlv_eq _ hvm.2.2⟩
    -- Prove `stackLevel T (Sum.inr (liftNodeAt r z)) = stackLevelAux l1 l2 l3 z`.
    have hsub_aux : ∀ (r : FacePos T) (z : StackNode (subtreeAt r)),
        stackLevel T (Sum.inr (liftNodeAt r z)) =
          stackLevelAux
            (stackLevel T (faceVerts T r).1)
            (stackLevel T (faceVerts T r).2.1)
            (stackLevel T (faceVerts T r).2.2) z := by
      suffices h : ∀ (t : StackTree) (a b c : ℕ) (r : FacePos t) (z : StackNode (subtreeAt r)),
          stackLevelAux a b c (liftNodeAt r z) =
            stackLevelAux
              (faceVertsAt (stackLevelAux a b c) a b c r).1
              (faceVertsAt (stackLevelAux a b c) a b c r).2.1
              (faceVertsAt (stackLevelAux a b c) a b c r).2.2 z by
        intro r z
        have hcomp : ∀ (s : StackTree) (emb : StackNode s → StackVert T) (x y w : StackVert T)
            (r' : FacePos s),
            faceVertsAt (stackLevel T ∘ emb) (stackLevel T x) (stackLevel T y) (stackLevel T w) r' =
              (stackLevel T (faceVertsAt emb x y w r').1,
               stackLevel T (faceVertsAt emb x y w r').2.1,
               stackLevel T (faceVertsAt emb x y w r').2.2) := by
          intro s; induction s with
          | leaf => intro _ _ _ _ r'; cases r'; rfl
          | node s0 s1 s2 i0 i1 i2 =>
            intro emb x y w r'; cases r' with
            | here => rfl
            | go0 r0 => exact i0 (emb ∘ .child0) x y (emb .root) r0
            | go1 r1 => exact i1 (emb ∘ .child1) y w (emb .root) r1
            | go2 r2 => exact i2 (emb ∘ .child2) w x (emb .root) r2
        have h1 := h T 0 0 0 r z
        have h2 := hcomp T Sum.inr (Sum.inl 0) (Sum.inl 1) (Sum.inl 2) r
        have hfun : (stackLevel T ∘ (Sum.inr : StackNode T → StackVert T)) =
            stackLevelAux (t := T) 0 0 0 := rfl
        have h2' : faceVertsAt (stackLevelAux (t := T) 0 0 0) 0 0 0 r =
            (stackLevel T (faceVerts T r).1,
             stackLevel T (faceVerts T r).2.1,
             stackLevel T (faceVerts T r).2.2) := by
          rw [hfun, stackLevel_inl, stackLevel_inl, stackLevel_inl] at h2
          exact h2
        change stackLevelAux 0 0 0 (liftNodeAt r z) = _
        rw [h1, h2']
      intro t; induction t with
      | leaf => intro _ _ _ r z; cases r; exact nomatch z
      | node t0 t1 t2 ih0 ih1 ih2 =>
        intro a b c r z
        cases r with
        | here => rfl
        | go0 r0 => exact ih0 a b (min a (min b c) + 1) r0 z
        | go1 r1 => exact ih1 b c (min a (min b c) + 1) r1 z
        | go2 r2 => exact ih2 c a (min a (min b c) + 1) r2 z
    refine ⟨hbd, fun x hx ↦ ?_⟩
    have hxp : liftNodeAt (liftPosAt par q) (subNodeOfIn (liftPosAt par q) x hx) = x :=
      liftNodeAt_subNodeOfIn (liftPosAt par q) x hx
    have hlv := hsub_aux (liftPosAt par q) (subNodeOfIn (liftPosAt par q) x hx)
    rw [hxp, hbd.1, hbd.2.1, hbd.2.2] at hlv
    have hmem := mem_type3Verts_iff_stackLevelAux (j + 1) (subtreeAt (liftPosAt par q))
      (subNodeOfIn (liftPosAt par q) x hx)
    have hge : j + 2 ≤ stackLevelAux (j + 1) (j + 1) (j + 1)
        (subNodeOfIn (liftPosAt par q) x hx) := by
      have : ∀ (t : StackTree) (a b c : ℕ) (z : StackNode t),
          min a (min b c) + 1 ≤ stackLevelAux a b c z := by
        intro t; induction t with
        | leaf => intro _ _ _ z; exact nomatch z
        | node t0 t1 t2 i0 i1 i2 =>
          intro a b c z; cases z with
          | root => exact le_rfl
          | child0 z' =>
            have := i0 a b (min a (min b c) + 1) z'; rw [stackLevelAux_child0]; omega
          | child1 z' =>
            have := i1 b c (min a (min b c) + 1) z'; rw [stackLevelAux_child1]; omega
          | child2 z' =>
            have := i2 c a (min a (min b c) + 1) z'; rw [stackLevelAux_child2]; omega
      have hmin := this (subtreeAt (liftPosAt par q)) (j + 1) (j + 1) (j + 1)
        (subNodeOfIn (liftPosAt par q) x hx)
      simp only [min_self] at hmin
      omega
    exact ⟨by rw [hlv]; exact hmem.symm, by omega⟩

/-- Every interior node `x : StackNode T` belongs to `type3Verts (subtreeAt p)` for a **unique**
Type-3 face `p ∈ type3FacesAt T (stackLevel T (Sum.inr x) - 1)`. -/
theorem existsUnique_type3Face_of_node (T : StackTree) (x : StackNode T) :
    ∃! p : FacePos T,
      p ∈ type3FacesAt T (stackLevel T (Sum.inr x) - 1) ∧
      ∃ hx : inSubFace p x, subNodeOfIn p x hx ∈ type3Verts (subtreeAt p) := by
  -- Prove by induction on `k := stackLevel T (Sum.inr x) - 1` a stronger invariant:
  -- for every `j ≤ stackLevel T (Sum.inr x) - 1`, there is a unique `p ∈ type3FacesAt T j`
  -- with `inSubFace p x`.
  have hge1 : 1 ≤ stackLevel T (Sum.inr x) :=
    (type3FacesAt_level_spec T 0 .here (by simp [type3FacesAt])).2 x trivial |>.2
  have huniq_at : ∀ j : ℕ, j + 1 ≤ stackLevel T (Sum.inr x) →
      ∃! p : FacePos T, p ∈ type3FacesAt T j ∧ inSubFace p x := by
    intro j
    induction j with
    | zero =>
      intro _
      refine ⟨.here, ⟨by simp [type3FacesAt], trivial⟩, fun p hp ↦ ?_⟩
      simpa [type3FacesAt] using hp.1
    | succ j ih =>
      intro hle
      obtain ⟨par, ⟨hpar_m, hpar_in⟩, hpar_u⟩ := ih (by omega)
      have hspec := (type3FacesAt_level_spec T j par hpar_m).2 x hpar_in
      have hnot_mem : subNodeOfIn par x hpar_in ∉ type3Verts (subtreeAt par) := by
        intro hmem; have := hspec.1.mpr hmem; omega
      rcases type3_partition (subtreeAt par) (subNodeOfIn par x hpar_in) with
        ⟨hmem, _⟩ | ⟨_, q, ⟨hq_m, hq_in⟩, hq_u⟩
      · exact (hnot_mem hmem).elim
      · refine ⟨liftPosAt par q, ⟨?_, (inSubFace_liftPosAt_iff par q x).mpr ⟨hpar_in, hq_in⟩⟩,
          fun p' hp' ↦ ?_⟩
        · simp only [type3FacesAt, List.mem_flatMap, List.mem_map]
          exact ⟨par, hpar_m, q, hq_m, rfl⟩
        · obtain ⟨hp'_m, hp'_in⟩ := hp'
          simp only [type3FacesAt, List.mem_flatMap, List.mem_map] at hp'_m
          obtain ⟨par', hpar'_m, q', hq'_m, rfl⟩ := hp'_m
          obtain ⟨hpar'_in, hq'_in⟩ := (inSubFace_liftPosAt_iff par' q' x).mp hp'_in
          have hpar_eq : par' = par := hpar_u par' ⟨hpar'_m, hpar'_in⟩
          subst hpar_eq
          have hq_eq : q' = q := hq_u q' ⟨hq'_m, hq'_in⟩
          rw [hq_eq]
  obtain ⟨p, ⟨hp_m, hp_in⟩, hp_u⟩ := huniq_at (stackLevel T (Sum.inr x) - 1) (by omega)
  have hspec := (type3FacesAt_level_spec T (stackLevel T (Sum.inr x) - 1) p hp_m).2 x hp_in
  refine ⟨p, ⟨hp_m, hp_in, hspec.1.mp (by omega)⟩, fun p' ⟨hp'_m, hp'_in, _⟩ ↦
    hp_u p' ⟨hp'_m, hp'_in⟩⟩

/-- Strict order on Type-3 child faces of `p` induced by `OuterplanarEnvelopeDrawing.triLt`. -/
@[expose] def childFaceLt (T : StackTree) (p : FacePos T) (q₁ q₂ : FacePos (subtreeAt p)) : Prop :=
  ∃ (h₁ : q₁ ∈ type3ChildFaces (subtreeAt p)) (h₂ : q₂ ∈ type3ChildFaces (subtreeAt p)),
    (faceDrawing T p (three_le_length_of_mem_type3ChildFaces T p h₁)).triLt
      (innerTriOfChildFace T p q₁ h₁) (innerTriOfChildFace T p q₂ h₂)

/-- Strict total order on `type3FacesAt T j`, defined recursively on peeling level `j` by
lexicographically comparing parent Type-3 faces and then `childFaceLt`. -/
@[expose] def type3FaceLt (T : StackTree) : ℕ → FacePos T → FacePos T → Prop
  | 0, _, _ => False
  | j + 1, p₁, p₂ =>
    ∃ (par₁ : FacePos T) (q₁ : FacePos (subtreeAt par₁))
      (par₂ : FacePos T) (q₂ : FacePos (subtreeAt par₂)),
      par₁ ∈ type3FacesAt T j ∧ q₁ ∈ type3ChildFaces (subtreeAt par₁) ∧ p₁ = liftPosAt par₁ q₁ ∧
      par₂ ∈ type3FacesAt T j ∧ q₂ ∈ type3ChildFaces (subtreeAt par₂) ∧ p₂ = liftPosAt par₂ q₂ ∧
      (type3FaceLt T j par₁ par₂ ∨
        ∃ (heq : par₁ = par₂), childFaceLt T par₁ q₁ (heq ▸ q₂))

theorem type3FaceLt_irrefl (T : StackTree) : ∀ (j : ℕ) (p : FacePos T), ¬ type3FaceLt T j p p
  | 0, _, h => h
  | j + 1, p, ⟨par₁, q₁, par₂, q₂, hp₁, hq₁, he1, hp₂, hq₂, he2, hor⟩ => by
    obtain ⟨rfl, hq_heq⟩ := type3FacesAt_parent_unique T hp₁ hp₂ (he1.symm.trans he2)
    have hq_eq : q₁ = q₂ := eq_of_heq hq_heq
    subst hq_eq
    rcases hor with hlt | ⟨_, _, _, htri⟩
    · exact type3FaceLt_irrefl T j par₁ hlt
    · exact (faceDrawing T par₁ _).triLt_irrefl _ htri

theorem type3FaceLt_trans (T : StackTree) : ∀ {j : ℕ} {p₁ p₂ p₃ : FacePos T},
    type3FaceLt T j p₁ p₂ → type3FaceLt T j p₂ p₃ → type3FaceLt T j p₁ p₃
  | 0, _, _, _, h, _ => h.elim
  | j + 1, p₁, p₂, p₃,
    ⟨par₁, q₁, par₂, q₂, hp₁, hq₁, he1, hp₂, hq₂, he2, h12⟩,
    ⟨par₂', q₂', par₃, q₃, hp₂', hq₂', he2', hp₃, hq₃, he3, h23⟩ => by
    obtain ⟨rfl, hq_heq⟩ := type3FacesAt_parent_unique T hp₂ hp₂' (he2.symm.trans he2')
    have hq_eq : q₂ = q₂' := eq_of_heq hq_heq
    subst hq_eq
    refine ⟨par₁, q₁, par₃, q₃, hp₁, hq₁, he1, hp₃, hq₃, he3, ?_⟩
    rcases h12 with h1 | ⟨rfl, h1⟩ <;> rcases h23 with h2 | ⟨rfl, h2⟩
    · exact Or.inl (type3FaceLt_trans T h1 h2)
    · exact Or.inl h1
    · exact Or.inl h2
    · obtain ⟨_, _, ht1⟩ := h1; obtain ⟨_, _, ht2⟩ := h2
      exact Or.inr ⟨rfl, hq₁, hq₃, (faceDrawing T par₁ _).triLt_trans ht1 ht2⟩

theorem type3FaceLt_trichotomy (T : StackTree) : ∀ (j : ℕ) {p₁ p₂ : FacePos T},
    p₁ ∈ type3FacesAt T j → p₂ ∈ type3FacesAt T j →
    type3FaceLt T j p₁ p₂ ∨ p₁ = p₂ ∨ type3FaceLt T j p₂ p₁
  | 0, p₁, p₂, h1, h2 => by
    simp only [type3FacesAt, List.mem_singleton] at h1 h2; exact Or.inr (Or.inl (h1.trans h2.symm))
  | j + 1, p₁, p₂, h1, h2 => by
    simp only [type3FacesAt, List.mem_flatMap, List.mem_map] at h1 h2
    obtain ⟨par₁, hp₁, q₁, hq₁, rfl⟩ := h1
    obtain ⟨par₂, hp₂, q₂, hq₂, rfl⟩ := h2
    rcases type3FaceLt_trichotomy T j hp₁ hp₂ with hlt | rfl | hgt
    · exact Or.inl ⟨par₁, q₁, par₂, q₂, hp₁, hq₁, rfl, hp₂, hq₂, rfl, Or.inl hlt⟩
    · let hm := three_le_length_of_mem_type3ChildFaces T par₁ hq₁
      rcases (faceDrawing T par₁ hm).triLt_trichotomy (faceTriPoly T par₁ hm)
          (innerTriOfChildFace T par₁ q₁ hq₁) (innerTriOfChildFace T par₁ q₂ hq₂) with
        ht | ht | ht
      · exact Or.inl ⟨par₁, q₁, par₁, q₂, hp₁, hq₁, rfl, hp₂, hq₂, rfl, Or.inr ⟨rfl, hq₁, hq₂, ht⟩⟩
      · exact Or.inr (Or.inl (congrArg (liftPosAt par₁)
          (innerTriOfChildFace_injective T par₁ hq₁ hq₂ ht)))
      · exact Or.inr (Or.inr ⟨par₁, q₂, par₁, q₁, hp₂, hq₂, rfl, hp₁, hq₁, rfl,
          Or.inr ⟨rfl, hq₂, hq₁, ht⟩⟩)
    · exact Or.inr (Or.inr ⟨par₂, q₂, par₁, q₁, hp₂, hq₂, rfl, hp₁, hq₁, rfl, Or.inl hgt⟩)

/-- Local vertex rank inside a Type-3 component `p`: `outerVertexOrder` when `3 ≤ L.length`, and
list index `i.val` when `L.length < 3`. -/
@[expose] noncomputable def compLocalRank (T : StackTree) (p : FacePos T)
    (i : Fin (type3Verts (subtreeAt p)).length) : ℕ :=
  if hm : 3 ≤ (type3Verts (subtreeAt p)).length then
    (faceDrawing T p hm).outerVertexOrder i
  else i.val

theorem compLocalRank_of_three_le (T : StackTree) (p : FacePos T)
    (hm : 3 ≤ (type3Verts (subtreeAt p)).length) (i : Fin (type3Verts (subtreeAt p)).length) :
    compLocalRank T p i = (faceDrawing T p hm).outerVertexOrder i := by
  simp [compLocalRank, hm]

theorem compLocalRank_of_lt_three (T : StackTree) (p : FacePos T)
    (hm : (type3Verts (subtreeAt p)).length < 3) (i : Fin (type3Verts (subtreeAt p)).length) :
    compLocalRank T p i = i.val := by
  simp [compLocalRank, Nat.not_le.mpr hm]

theorem compLocalRank_injective (T : StackTree) (p : FacePos T) :
    Function.Injective (compLocalRank T p) := by
  intro i j hij
  dsimp only [compLocalRank] at hij
  split_ifs at hij with hm
  · exact (faceDrawing T p hm).outerVertexOrder_injective hij
  · exact Fin.ext hij

/-- The unique Type-3 face `p ∈ type3FacesAt T (stackLevel T (Sum.inr x) - 1)` containing `x` in
its next-level component `type3Verts (subtreeAt p)`. -/
noncomputable def nodeCompFace (T : StackTree) (x : StackNode T) : FacePos T :=
  Classical.choose (existsUnique_type3Face_of_node T x)

theorem nodeCompFace_mem_faces (T : StackTree) (x : StackNode T) :
    nodeCompFace T x ∈ type3FacesAt T (stackLevel T (Sum.inr x) - 1) :=
  (Classical.choose_spec (existsUnique_type3Face_of_node T x)).1.1

theorem nodeCompFace_inSubFace (T : StackTree) (x : StackNode T) :
    inSubFace (nodeCompFace T x) x :=
  (Classical.choose_spec (existsUnique_type3Face_of_node T x)).1.2.choose

theorem nodeCompFace_mem_verts (T : StackTree) (x : StackNode T) :
    subNodeOfIn (nodeCompFace T x) x (nodeCompFace_inSubFace T x) ∈
      type3Verts (subtreeAt (nodeCompFace T x)) :=
  (Classical.choose_spec (existsUnique_type3Face_of_node T x)).1.2.choose_spec

theorem nodeCompFace_eq_of_mem (T : StackTree) {j : ℕ} {p : FacePos T}
    (hp : p ∈ type3FacesAt T j) {u : StackNode (subtreeAt p)}
    (hu : u ∈ type3Verts (subtreeAt p)) :
    nodeCompFace T (liftNodeAt p u) = p := by
  have hin := inSubFace_liftNodeAt p u
  have hsub : subNodeOfIn p (liftNodeAt p u) hin = u :=
    liftNodeAt_injective p (liftNodeAt_subNodeOfIn p (liftNodeAt p u) hin)
  have hlv : stackLevel T (Sum.inr (liftNodeAt p u)) = j + 1 :=
    ((type3FacesAt_level_spec T j p hp).2 (liftNodeAt p u) hin).1.mpr (by rw [hsub]; exact hu)
  have huniq := (Classical.choose_spec (existsUnique_type3Face_of_node T (liftNodeAt p u))).2
  exact (huniq p ⟨by simpa [hlv] using hp, hin, by rw [hsub]; exact hu⟩).symm

/-- Local `Fin` index of `x : StackNode T` inside `type3Verts (subtreeAt (nodeCompFace T x))`. -/
@[expose] noncomputable def nodeCompIdx (T : StackTree) (x : StackNode T) :
    Fin (type3Verts (subtreeAt (nodeCompFace T x))).length :=
  ⟨(type3Verts (subtreeAt (nodeCompFace T x))).idxOf
      (subNodeOfIn (nodeCompFace T x) x (nodeCompFace_inSubFace T x)),
    List.idxOf_lt_length_iff.mpr (nodeCompFace_mem_verts T x)⟩

theorem type3Verts_get_nodeCompIdx (T : StackTree) (x : StackNode T) :
    (type3Verts (subtreeAt (nodeCompFace T x))).get (nodeCompIdx T x) =
      subNodeOfIn (nodeCompFace T x) x (nodeCompFace_inSubFace T x) := by
  simp [nodeCompIdx]

/-- Strict global linear order `stackLayoutLt T u v` on `StackVert T` realizing `(T.1)`–`(T.4)`. -/
@[expose] def stackLayoutLt (T : StackTree) (u v : StackVert T) : Prop :=
  stackLevel T u < stackLevel T v ∨
  (stackLevel T u = stackLevel T v ∧
    match u, v with
    | Sum.inl i, Sum.inl j => i.val < j.val
    | Sum.inr x, Sum.inr y =>
      type3FaceLt T (stackLevel T (Sum.inr x) - 1) (nodeCompFace T x) (nodeCompFace T y) ∨
      (nodeCompFace T x = nodeCompFace T y ∧
        compLocalRank T (nodeCompFace T x) (nodeCompIdx T x) <
          compLocalRank T (nodeCompFace T y) (nodeCompIdx T y))
    | _, _ => False)

theorem stackLayoutLt_irrefl (T : StackTree) (u : StackVert T) : ¬ stackLayoutLt T u u := by
  rintro (h | ⟨_, h⟩)
  · exact lt_irrefl _ h
  · cases u with
    | inl i => exact lt_irrefl _ h
    | inr x =>
      rcases h with h | ⟨_, h⟩
      · exact type3FaceLt_irrefl T _ _ h
      · exact lt_irrefl _ h

theorem stackLayoutLt_trans (T : StackTree) {u v w : StackVert T}
    (huv : stackLayoutLt T u v) (hvw : stackLayoutLt T v w) : stackLayoutLt T u w := by
  rcases huv with h1 | ⟨e1, h1⟩ <;> rcases hvw with h2 | ⟨e2, h2⟩
  · exact Or.inl (lt_trans h1 h2)
  · exact Or.inl (e2 ▸ h1)
  · exact Or.inl (e1.symm ▸ h2)
  · right; refine ⟨e1.trans e2, ?_⟩
    cases u with
    | inl i =>
      cases v with
      | inl j =>
        cases w with
        | inl k => exact lt_trans h1 h2
        | inr _ => exact h2.elim
      | inr _ => exact h1.elim
    | inr x =>
      cases v with
      | inl _ => exact h1.elim
      | inr y =>
        cases w with
        | inl _ => exact h2.elim
        | inr z =>
          dsimp only at h1 h2 ⊢
          rw [e1] at h1
          rcases h1 with h1 | ⟨he1, h1⟩ <;> rcases h2 with h2 | ⟨he2, h2⟩
          · exact Or.inl (by rw [e1]; exact type3FaceLt_trans T h1 h2)
          · exact Or.inl (by rw [e1, ← he2]; exact h1)
          · exact Or.inl (by rw [e1, he1]; exact h2)
          · exact Or.inr ⟨he1.trans he2, lt_trans h1 h2⟩

theorem stackLayoutLt_trichotomy (T : StackTree) (u v : StackVert T) :
    stackLayoutLt T u v ∨ u = v ∨ stackLayoutLt T v u := by
  rcases lt_trichotomy (stackLevel T u) (stackLevel T v) with hlt | heq | hgt
  · exact Or.inl (Or.inl hlt)
  · cases u with
    | inl i =>
      cases v with
      | inl j =>
        rcases lt_trichotomy i.val j.val with h | h | h
        · exact Or.inl (Or.inr ⟨heq, h⟩)
        · exact Or.inr (Or.inl (congrArg Sum.inl (Fin.ext h)))
        · exact Or.inr (Or.inr (Or.inr ⟨heq.symm, h⟩))
      | inr y =>
        have h1 : stackLevel T (Sum.inl i) = 0 := stackLevel_inl T i
        have h2 : 1 ≤ stackLevel T (Sum.inr y) :=
          (type3FacesAt_level_spec T 0 .here (by simp [type3FacesAt])).2 y trivial |>.2
        omega
    | inr x =>
      cases v with
      | inl j =>
        have h1 : stackLevel T (Sum.inl j) = 0 := stackLevel_inl T j
        have h2 : 1 ≤ stackLevel T (Sum.inr x) :=
          (type3FacesAt_level_spec T 0 .here (by simp [type3FacesAt])).2 x trivial |>.2
        omega
      | inr y =>
        have hp₁ := nodeCompFace_mem_faces T x
        have hp₂ : nodeCompFace T y ∈ type3FacesAt T (stackLevel T (Sum.inr x) - 1) := by
          rw [heq]; exact nodeCompFace_mem_faces T y
        rcases type3FaceLt_trichotomy T (stackLevel T (Sum.inr x) - 1) hp₁ hp₂ with
          h | h | h
        · exact Or.inl (Or.inr ⟨heq, Or.inl h⟩)
        · rcases lt_trichotomy (compLocalRank T (nodeCompFace T x) (nodeCompIdx T x))
              (compLocalRank T (nodeCompFace T y) (nodeCompIdx T y)) with hr | hr | hr
          · exact Or.inl (Or.inr ⟨heq, Or.inr ⟨h, hr⟩⟩)
          · right; left; apply congrArg Sum.inr
            have hval : (nodeCompIdx T x).val = (nodeCompIdx T y).val := by
              have htr : ∀ (p₁ p₂ : FacePos T) (hp : p₁ = p₂)
                  (i₁ : Fin (type3Verts (subtreeAt p₁)).length)
                  (i₂ : Fin (type3Verts (subtreeAt p₂)).length),
                  compLocalRank T p₁ i₁ = compLocalRank T p₂ i₂ → i₁.val = i₂.val := by
                intro p₁ p₂ hp i₁ i₂ hcr; subst hp
                exact congrArg Fin.val (compLocalRank_injective T p₁ hcr)
              exact htr _ _ h _ _ hr
            have hsub_eq : HEq (subNodeOfIn (nodeCompFace T x) x (nodeCompFace_inSubFace T x))
                (subNodeOfIn (nodeCompFace T y) y (nodeCompFace_inSubFace T y)) := by
              have htr : ∀ (p₁ p₂ : FacePos T) (hp : p₁ = p₂)
                  (a : StackNode (subtreeAt p₁)) (b : StackNode (subtreeAt p₂))
                  (ha : a ∈ type3Verts (subtreeAt p₁)) (hb : b ∈ type3Verts (subtreeAt p₂)),
                  (type3Verts (subtreeAt p₁)).idxOf a = (type3Verts (subtreeAt p₂)).idxOf b →
                  HEq a b := by
                intro p₁ p₂ hp a b ha hb hi; subst hp
                have ha' := List.getElem_idxOf (List.idxOf_lt_length_iff.mpr ha)
                have hb' := List.getElem_idxOf (List.idxOf_lt_length_iff.mpr hb)
                exact heq_of_eq (by rw [← ha', ← hb']; simp [hi])
              exact htr _ _ h _ _ (nodeCompFace_mem_verts T x) (nodeCompFace_mem_verts T y) hval
            have htr_lift : ∀ (p₁ p₂ : FacePos T) (hp : p₁ = p₂)
                (a : StackNode (subtreeAt p₁)) (b : StackNode (subtreeAt p₂)),
                HEq a b → liftNodeAt p₁ a = liftNodeAt p₂ b := by
              intro p₁ p₂ hp a b hab; subst hp; rw [eq_of_heq hab]
            have hx := liftNodeAt_subNodeOfIn (nodeCompFace T x) x (nodeCompFace_inSubFace T x)
            have hy := liftNodeAt_subNodeOfIn (nodeCompFace T y) y (nodeCompFace_inSubFace T y)
            rw [← hx, ← hy]
            exact htr_lift _ _ h _ _ hsub_eq
          · exact Or.inr (Or.inr (Or.inr ⟨heq.symm, Or.inr ⟨h.symm, hr⟩⟩))
        · exact Or.inr (Or.inr (Or.inr ⟨heq.symm, Or.inl (by rw [← heq]; exact h)⟩))
  · exact Or.inr (Or.inr (Or.inl hgt))

/-- Global `ℕ`-valued vertex placement `π_H` of `stackGraph T` realizing `stackLayoutLt T`. -/
noncomputable def stackLayoutOrder (T : StackTree) (v : StackVert T) : ℕ :=
  let _ := Classical.decPred (fun u : StackVert T ↦ stackLayoutLt T u v)
  (Finset.univ.filter fun u : StackVert T ↦ stackLayoutLt T u v).card

theorem stackLayoutOrder_lt_iff (T : StackTree) (u v : StackVert T) :
    stackLayoutOrder T u < stackLayoutOrder T v ↔ stackLayoutLt T u v := by
  classical
  have hlt_imp : ∀ a b : StackVert T, stackLayoutLt T a b →
      stackLayoutOrder T a < stackLayoutOrder T b := by
    intro a b hab
    apply Finset.card_lt_card
    rw [Finset.ssubset_iff_subset_ne]
    refine ⟨fun w hw ↦ ?_, fun heq ↦ ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw ⊢
      exact stackLayoutLt_trans T hw hab
    · have ha_mem : a ∈ Finset.univ.filter (fun w : StackVert T ↦ stackLayoutLt T w b) := by
        simp [hab]
      rw [← heq] at ha_mem
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha_mem
      exact stackLayoutLt_irrefl T a ha_mem
  constructor
  · intro h
    rcases stackLayoutLt_trichotomy T u v with hlt | rfl | hgt
    · exact hlt
    · exact (lt_irrefl _ h).elim
    · exact (lt_asymm h (hlt_imp v u hgt)).elim
  · exact hlt_imp u v

theorem stackLayoutOrder_injective (T : StackTree) : Function.Injective (stackLayoutOrder T) := by
  intro u v huv
  rcases stackLayoutLt_trichotomy T u v with hlt | rfl | hgt
  · exact absurd ((stackLayoutOrder_lt_iff T u v).mpr hlt) (by rw [huv]; exact lt_irrefl _)
  · rfl
  · exact absurd ((stackLayoutOrder_lt_iff T v u).mpr hgt) (by rw [huv]; exact lt_irrefl _)

/-- **Invariant `(T.1)`**: `stackLayoutOrder` respects peeling levels. -/
theorem stackLayoutOrder_mono_level (T : StackTree) {u v : StackVert T}
    (h : stackLevel T u < stackLevel T v) :
    stackLayoutOrder T u < stackLayoutOrder T v :=
  (stackLayoutOrder_lt_iff T u v).mpr (Or.inl h)


end GlobalLayout

end Papers.arxiv_2106_08003

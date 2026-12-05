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

public import Papers.arxiv_2106_08003.QueueRainbow
public import Papers.arxiv_2106_08003.StackTreeLevels

import Mathlib.Data.List.Nodup

/-!
# Noncrossing Outerplanar Ordering of `StackTree` Peeling-Level Components

Proves `type3Verts_hasNoncrossingEdges`: for every Type-3 face position `p` of a `StackTree` `T`,
the induced subgraph of `stackGraph T` on the next-level vertex list `type3Verts (subtreeAt p)`
satisfies `HasNoncrossingPolygonEdges`.
-/

public section

namespace Papers.arxiv_2106_08003

open SimpleGraph

section Noncrossing

/-- Local parent-adjacency relation between nodes inside a `StackTree` relative to external
boundary vertices `(0, 1, 2)`. -/
private def internalAdj {t : StackTree} (x y : StackNode t) : Prop :=
  memTriple (Sum.inr x) (faceVertsAt (Sum.inr : StackNode t → Fin 3 ⊕ StackNode t)
    (Sum.inl 0) (Sum.inl 1) (Sum.inl 2) (nodePos y)) ∨
  memTriple (Sum.inr y) (faceVertsAt (Sum.inr : StackNode t → Fin 3 ⊕ StackNode t)
    (Sum.inl 0) (Sum.inl 1) (Sum.inl 2) (nodePos x))

/-- Adjacency of an internal node `x` to boundary corner `s : Fin 3` of its root face. -/
private def cornerAdj {t : StackTree} (s : Fin 3) (x : StackNode t) : Prop :=
  memTriple (Sum.inl s) (faceVertsAt (Sum.inr : StackNode t → Fin 3 ⊕ StackNode t)
    (Sum.inl 0) (Sum.inl 1) (Sum.inl 2) (nodePos x))

private lemma internalAdj_symm {t : StackTree} {x y : StackNode t} (h : internalAdj x y) :
    internalAdj y x := h.symm

private lemma faceVertsAt_map {V W : Type*} (f : V → W) :
    ∀ {t : StackTree} (emb : StackNode t → V) (a b c : V) (q : FacePos t),
      let tr := faceVertsAt emb a b c q
      faceVertsAt (f ∘ emb) (f a) (f b) (f c) q = (f tr.1, f tr.2.1, f tr.2.2)
  | _, _, _, _, _, .here => rfl
  | .node _ _ _, emb, a, b, _, .go0 q => faceVertsAt_map f (emb ∘ .child0) a b (emb .root) q
  | .node _ _ _, emb, _, b, c, .go1 q => faceVertsAt_map f (emb ∘ .child1) b c (emb .root) q
  | .node _ _ _, emb, a, _, c, .go2 q => faceVertsAt_map f (emb ∘ .child2) c a (emb .root) q

private lemma memTriple_faceVertsAt_iff {A B : Type*} :
    ∀ {u : StackTree} (e1 : StackNode u → A) (e2 : StackNode u → B)
      (a1 b1 c1 : A) (a2 b2 c2 : B) (p1 : A) (p2 : B),
      (p1 = a1 ↔ p2 = a2) → (p1 = b1 ↔ p2 = b2) → (p1 = c1 ↔ p2 = c2) →
      (∀ k, p1 = e1 k ↔ p2 = e2 k) →
      ∀ q : FacePos u,
        memTriple p1 (faceVertsAt e1 a1 b1 c1 q) ↔ memTriple p2 (faceVertsAt e2 a2 b2 c2 q)
  | .leaf, _, _, _, _, _, _, _, _, _, _, ha, hb, hc, _, .here => by
    simp only [faceVertsAt, memTriple, ha, hb, hc]
  | .node _ _ _, _, _, _, _, _, _, _, _, _, _, ha, hb, hc, _, .here => by
    simp only [faceVertsAt, memTriple, ha, hb, hc]
  | .node _ _ _, e1, e2, a1, b1, _, a2, b2, _, p1, p2, ha, hb, _, he, .go0 q =>
    memTriple_faceVertsAt_iff (e1 ∘ .child0) (e2 ∘ .child0) a1 b1 (e1 .root) a2 b2 (e2 .root)
      p1 p2 ha hb (he .root) (fun k ↦ he (.child0 k)) q
  | .node _ _ _, e1, e2, _, b1, c1, _, b2, c2, p1, p2, _, hb, hc, he, .go1 q =>
    memTriple_faceVertsAt_iff (e1 ∘ .child1) (e2 ∘ .child1) b1 c1 (e1 .root) b2 c2 (e2 .root)
      p1 p2 hb hc (he .root) (fun k ↦ he (.child1 k)) q
  | .node _ _ _, e1, e2, a1, _, c1, a2, _, c2, p1, p2, ha, _, hc, he, .go2 q =>
    memTriple_faceVertsAt_iff (e1 ∘ .child2) (e2 ∘ .child2) c1 a1 (e1 .root) c2 a2 (e2 .root)
      p1 p2 hc ha (he .root) (fun k ↦ he (.child2 k)) q

private lemma internalAdj_iff_stackGraph {T : StackTree} (p : FacePos T)
    (x y : StackNode (subtreeAt p)) :
    internalAdj x y ↔ (stackGraph T).Adj (Sum.inr (liftNodeAt p x)) (Sum.inr (liftNodeAt p y)) := by
  have htr_ne : ∀ r : StackVert T, memTriple r (faceVerts T p) →
      ∀ k : StackNode (subtreeAt p), Sum.inr (liftNodeAt p k) ≠ r := by
    suffices h : ∀ {t : StackTree} (emb : StackNode t → StackVert T) (a b c : StackVert T)
        (d : ℕ), vertDepth T a ≤ d → vertDepth T b ≤ d → vertDepth T c ≤ d →
        (∀ u : StackNode t, vertDepth T (emb u) = d + 1 + nodeDepth u) →
        ∀ (q : FacePos t) (r : StackVert T), memTriple r (faceVertsAt emb a b c q) →
        ∀ k : StackNode (subtreeAt q), emb (liftNodeAt q k) ≠ r from
      h Sum.inr (Sum.inl 0) (Sum.inl 1) (Sum.inl 2) 0
        (by simp [vertDepth_inl]) (by simp [vertDepth_inl]) (by simp [vertDepth_inl])
        (fun u ↦ by rw [vertDepth_inr]; omega) p
    intro t
    induction t with
    | leaf => intro _ _ _ _ _ _ _ _ _ q _ _ k; cases q; exact nomatch k
    | node s0 s1 s2 ih0 ih1 ih2 =>
      intro emb a b c d ha hb hc hemb q r hr k
      have hroot : vertDepth T (emb .root) = d + 1 := by
        simpa [nodeDepth_root] using hemb .root
      cases q with
      | here =>
        have hk := hemb k
        rcases hr with rfl | rfl | rfl <;>
          (intro heq; change emb k = _ at heq; rw [heq] at hk; omega)
      | go0 q0 =>
        exact ih0 (emb ∘ .child0) a b (emb .root) (d + 1) (by omega) (by omega) (by omega)
          (fun u ↦ by
            have h := hemb (StackNode.child0 u); rw [nodeDepth_child0] at h
            dsimp only [Function.comp_apply]; omega)
          q0 r hr k
      | go1 q1 =>
        exact ih1 (emb ∘ .child1) b c (emb .root) (d + 1) (by omega) (by omega) (by omega)
          (fun u ↦ by
            have h := hemb (StackNode.child1 u); rw [nodeDepth_child1] at h
            dsimp only [Function.comp_apply]; omega)
          q1 r hr k
      | go2 q2 =>
        exact ih2 (emb ∘ .child2) c a (emb .root) (d + 1) (by omega) (by omega) (by omega)
          (fun u ↦ by
            have h := hemb (StackNode.child2 u); rw [nodeDepth_child2] at h
            dsimp only [Function.comp_apply]; omega)
          q2 r hr k
  have hmap : ∀ z w : StackNode (subtreeAt p),
      memTriple (Sum.inr w) (faceVertsAt Sum.inr (Sum.inl (0 : Fin 3)) (Sum.inl 1) (Sum.inl 2)
        (nodePos z)) ↔
      memTriple (Sum.inr (liftNodeAt p w)) (parentTri T (liftNodeAt p z)) := by
    intro z w
    have h1 := faceVertsAt_liftPosAt Sum.inr (Sum.inl (0 : Fin 3)) (Sum.inl 1) (Sum.inl 2) p
      (nodePos z)
    rw [liftPosAt_nodePos] at h1
    change _ ↔ memTriple (Sum.inr (liftNodeAt p w))
      (faceVertsAt Sum.inr (Sum.inl 0) (Sum.inl 1) (Sum.inl 2) (nodePos (liftNodeAt p z)))
    rw [h1]
    have hinj : Function.Injective
        (Sum.inr ∘ liftNodeAt p : StackNode (subtreeAt p) → StackVert T) :=
      Sum.inr_injective.comp (liftNodeAt_injective p)
    exact memTriple_faceVertsAt_iff Sum.inr (Sum.inr ∘ liftNodeAt p)
      (Sum.inl 0) (Sum.inl 1) (Sum.inl 2)
      (faceVerts T p).1 (faceVerts T p).2.1 (faceVerts T p).2.2
      (Sum.inr w) (Sum.inr (liftNodeAt p w))
      (by simp [htr_ne _ (Or.inl rfl) w])
      (by simp [htr_ne _ (Or.inr (Or.inl rfl)) w])
      (by simp [htr_ne _ (Or.inr (Or.inr rfl)) w])
      (fun k ↦ by simpa using hinj.eq_iff.symm) (nodePos z)
  exact or_congr (hmap y x) (hmap x y)

/-! ### Child-Subtree Lift Characterization for `internalAdj` and `cornerAdj` -/

private def liftVert0 {t0 t1 t2 : StackTree} :
    Fin 3 ⊕ StackNode t0 → Fin 3 ⊕ StackNode (.node t0 t1 t2)
  | Sum.inl 0 => Sum.inl 0
  | Sum.inl 1 => Sum.inl 1
  | Sum.inl 2 => Sum.inr .root
  | Sum.inr w => Sum.inr (.child0 w)

private def liftVert1 {t0 t1 t2 : StackTree} :
    Fin 3 ⊕ StackNode t1 → Fin 3 ⊕ StackNode (.node t0 t1 t2)
  | Sum.inl 0 => Sum.inl 1
  | Sum.inl 1 => Sum.inl 2
  | Sum.inl 2 => Sum.inr .root
  | Sum.inr w => Sum.inr (.child1 w)

private def liftVert2 {t0 t1 t2 : StackTree} :
    Fin 3 ⊕ StackNode t2 → Fin 3 ⊕ StackNode (.node t0 t1 t2)
  | Sum.inl 0 => Sum.inl 2
  | Sum.inl 1 => Sum.inl 0
  | Sum.inl 2 => Sum.inr .root
  | Sum.inr w => Sum.inr (.child2 w)

private lemma liftVert0_inj {t0 t1 t2 : StackTree} :
    Function.Injective (@liftVert0 t0 t1 t2) := by
  rintro (a | a) (b | b) h
  · fin_cases a <;> fin_cases b <;> first | rfl | cases h
  · fin_cases a <;> cases h
  · fin_cases b <;> cases h
  · cases h; rfl

private lemma liftVert1_inj {t0 t1 t2 : StackTree} :
    Function.Injective (@liftVert1 t0 t1 t2) := by
  rintro (a | a) (b | b) h
  · fin_cases a <;> fin_cases b <;> first | rfl | cases h
  · fin_cases a <;> cases h
  · fin_cases b <;> cases h
  · cases h; rfl

private lemma liftVert2_inj {t0 t1 t2 : StackTree} :
    Function.Injective (@liftVert2 t0 t1 t2) := by
  rintro (a | a) (b | b) h
  · fin_cases a <;> fin_cases b <;> first | rfl | cases h
  · fin_cases a <;> cases h
  · fin_cases b <;> cases h
  · cases h; rfl

private lemma not_memTriple_map_of_not_range {V W : Type*} {f : V → W} (z : W)
    (hz : ∀ x, f x ≠ z) (tr : V × V × V) :
    ¬ memTriple z (f tr.1, f tr.2.1, f tr.2.2) := by
  rintro (h | h | h) <;> exact hz _ h.symm

private lemma faceVertsAt_go0_eq {t0 t1 t2 : StackTree} (q : FacePos t0) :
    let tr := faceVertsAt (Sum.inr : StackNode t0 → Fin 3 ⊕ StackNode t0)
      (Sum.inl 0) (Sum.inl 1) (Sum.inl 2) q
    faceVertsAt (Sum.inr : StackNode (.node t0 t1 t2) → Fin 3 ⊕ StackNode (.node t0 t1 t2))
      (Sum.inl 0) (Sum.inl 1) (Sum.inl 2) (.go0 q) =
      (liftVert0 tr.1, liftVert0 tr.2.1, liftVert0 tr.2.2) :=
  faceVertsAt_map (@liftVert0 t0 t1 t2) Sum.inr (Sum.inl 0) (Sum.inl 1) (Sum.inl 2) q

private lemma faceVertsAt_go1_eq {t0 t1 t2 : StackTree} (q : FacePos t1) :
    let tr := faceVertsAt (Sum.inr : StackNode t1 → Fin 3 ⊕ StackNode t1)
      (Sum.inl 0) (Sum.inl 1) (Sum.inl 2) q
    faceVertsAt (Sum.inr : StackNode (.node t0 t1 t2) → Fin 3 ⊕ StackNode (.node t0 t1 t2))
      (Sum.inl 0) (Sum.inl 1) (Sum.inl 2) (.go1 q) =
      (liftVert1 tr.1, liftVert1 tr.2.1, liftVert1 tr.2.2) :=
  faceVertsAt_map (@liftVert1 t0 t1 t2) Sum.inr (Sum.inl 0) (Sum.inl 1) (Sum.inl 2) q

private lemma faceVertsAt_go2_eq {t0 t1 t2 : StackTree} (q : FacePos t2) :
    let tr := faceVertsAt (Sum.inr : StackNode t2 → Fin 3 ⊕ StackNode t2)
      (Sum.inl 0) (Sum.inl 1) (Sum.inl 2) q
    faceVertsAt (Sum.inr : StackNode (.node t0 t1 t2) → Fin 3 ⊕ StackNode (.node t0 t1 t2))
      (Sum.inl 0) (Sum.inl 1) (Sum.inl 2) (.go2 q) =
      (liftVert2 tr.1, liftVert2 tr.2.1, liftVert2 tr.2.2) :=
  faceVertsAt_map (@liftVert2 t0 t1 t2) Sum.inr (Sum.inl 0) (Sum.inl 1) (Sum.inl 2) q

private lemma internalAdj_child0_iff {t0 t1 t2 : StackTree} (x y : StackNode t0) :
    internalAdj (t := .node t0 t1 t2) (.child0 x) (.child0 y) ↔ internalAdj x y := by
  simp only [internalAdj, nodePos_child0, faceVertsAt_go0_eq]
  exact or_congr (memTriple_map_iff liftVert0_inj (Sum.inr x) _)
    (memTriple_map_iff liftVert0_inj (Sum.inr y) _)

private lemma internalAdj_child1_iff {t0 t1 t2 : StackTree} (x y : StackNode t1) :
    internalAdj (t := .node t0 t1 t2) (.child1 x) (.child1 y) ↔ internalAdj x y := by
  simp only [internalAdj, nodePos_child1, faceVertsAt_go1_eq]
  exact or_congr (memTriple_map_iff liftVert1_inj (Sum.inr x) _)
    (memTriple_map_iff liftVert1_inj (Sum.inr y) _)

private lemma internalAdj_child2_iff {t0 t1 t2 : StackTree} (x y : StackNode t2) :
    internalAdj (t := .node t0 t1 t2) (.child2 x) (.child2 y) ↔ internalAdj x y := by
  simp only [internalAdj, nodePos_child2, faceVertsAt_go2_eq]
  exact or_congr (memTriple_map_iff liftVert2_inj (Sum.inr x) _)
    (memTriple_map_iff liftVert2_inj (Sum.inr y) _)

private lemma internalAdj_root_child0_iff {t0 t1 t2 : StackTree} (y : StackNode t0) :
    internalAdj (t := .node t0 t1 t2) .root (.child0 y) ↔ cornerAdj 2 y := by
  simp only [internalAdj, cornerAdj, nodePos_root, nodePos_child0, faceVertsAt_here, memTriple_mk,
    Sum.inr_ne_inl, or_self, or_false, faceVertsAt_go0_eq]
  exact memTriple_map_iff liftVert0_inj (Sum.inl 2) _

private lemma internalAdj_root_child1_iff {t0 t1 t2 : StackTree} (y : StackNode t1) :
    internalAdj (t := .node t0 t1 t2) .root (.child1 y) ↔ cornerAdj 2 y := by
  simp only [internalAdj, cornerAdj, nodePos_root, nodePos_child1, faceVertsAt_here, memTriple_mk,
    Sum.inr_ne_inl, or_self, or_false, faceVertsAt_go1_eq]
  exact memTriple_map_iff liftVert1_inj (Sum.inl 2) _

private lemma internalAdj_root_child2_iff {t0 t1 t2 : StackTree} (y : StackNode t2) :
    internalAdj (t := .node t0 t1 t2) .root (.child2 y) ↔ cornerAdj 2 y := by
  simp only [internalAdj, cornerAdj, nodePos_root, nodePos_child2, faceVertsAt_here, memTriple_mk,
    Sum.inr_ne_inl, or_self, or_false, faceVertsAt_go2_eq]
  exact memTriple_map_iff liftVert2_inj (Sum.inl 2) _

private lemma not_internalAdj_child01 {t0 t1 t2 : StackTree}
    (x : StackNode t0) (y : StackNode t1) :
    ¬ internalAdj (t := .node t0 t1 t2) (.child0 x) (.child1 y) := by
  simp only [internalAdj, nodePos_child0, nodePos_child1, faceVertsAt_go0_eq, faceVertsAt_go1_eq]
  rintro (h | h)
  · exact not_memTriple_map_of_not_range (f := @liftVert1 t0 t1 t2)
      (Sum.inr (@StackNode.child0 t0 t1 t2 x))
      (fun | Sum.inl 0, heq | Sum.inl 1, heq | Sum.inl 2, heq | Sum.inr _, heq => by cases heq) _ h
  · exact not_memTriple_map_of_not_range (f := @liftVert0 t0 t1 t2)
      (Sum.inr (@StackNode.child1 t0 t1 t2 y))
      (fun | Sum.inl 0, heq | Sum.inl 1, heq | Sum.inl 2, heq | Sum.inr _, heq => by cases heq) _ h

private lemma not_internalAdj_child02 {t0 t1 t2 : StackTree}
    (x : StackNode t0) (y : StackNode t2) :
    ¬ internalAdj (t := .node t0 t1 t2) (.child0 x) (.child2 y) := by
  simp only [internalAdj, nodePos_child0, nodePos_child2, faceVertsAt_go0_eq, faceVertsAt_go2_eq]
  rintro (h | h)
  · exact not_memTriple_map_of_not_range (f := @liftVert2 t0 t1 t2)
      (Sum.inr (@StackNode.child0 t0 t1 t2 x))
      (fun | Sum.inl 0, heq | Sum.inl 1, heq | Sum.inl 2, heq | Sum.inr _, heq => by cases heq) _ h
  · exact not_memTriple_map_of_not_range (f := @liftVert0 t0 t1 t2)
      (Sum.inr (@StackNode.child2 t0 t1 t2 y))
      (fun | Sum.inl 0, heq | Sum.inl 1, heq | Sum.inl 2, heq | Sum.inr _, heq => by cases heq) _ h

private lemma not_internalAdj_child12 {t0 t1 t2 : StackTree}
    (x : StackNode t1) (y : StackNode t2) :
    ¬ internalAdj (t := .node t0 t1 t2) (.child1 x) (.child2 y) := by
  simp only [internalAdj, nodePos_child1, nodePos_child2, faceVertsAt_go1_eq, faceVertsAt_go2_eq]
  rintro (h | h)
  · exact not_memTriple_map_of_not_range (f := @liftVert2 t0 t1 t2)
      (Sum.inr (@StackNode.child1 t0 t1 t2 x))
      (fun | Sum.inl 0, heq | Sum.inl 1, heq | Sum.inl 2, heq | Sum.inr _, heq => by cases heq) _ h
  · exact not_memTriple_map_of_not_range (f := @liftVert1 t0 t1 t2)
      (Sum.inr (@StackNode.child2 t0 t1 t2 y))
      (fun | Sum.inl 0, heq | Sum.inl 1, heq | Sum.inl 2, heq | Sum.inr _, heq => by cases heq) _ h

private lemma cornerAdj_child0_0 {t0 t1 t2 : StackTree} (y : StackNode t0) :
    cornerAdj (t := .node t0 t1 t2) 0 (.child0 y) ↔ cornerAdj 0 y := by
  simp only [cornerAdj, nodePos_child0, faceVertsAt_go0_eq]
  exact memTriple_map_iff liftVert0_inj (Sum.inl 0) _

private lemma cornerAdj_child0_1 {t0 t1 t2 : StackTree} (y : StackNode t0) :
    cornerAdj (t := .node t0 t1 t2) 1 (.child0 y) ↔ cornerAdj 1 y := by
  simp only [cornerAdj, nodePos_child0, faceVertsAt_go0_eq]
  exact memTriple_map_iff liftVert0_inj (Sum.inl 1) _

private lemma not_cornerAdj_child0_2 {t0 t1 t2 : StackTree} (y : StackNode t0) :
    ¬ cornerAdj (t := .node t0 t1 t2) 2 (.child0 y) := by
  simp only [cornerAdj, nodePos_child0, faceVertsAt_go0_eq]
  exact not_memTriple_map_of_not_range (f := @liftVert0 t0 t1 t2) (Sum.inl 2)
    (fun | Sum.inl 0, heq | Sum.inl 1, heq | Sum.inl 2, heq | Sum.inr _, heq => by cases heq) _

private lemma not_cornerAdj_child1_0 {t0 t1 t2 : StackTree} (y : StackNode t1) :
    ¬ cornerAdj (t := .node t0 t1 t2) 0 (.child1 y) := by
  simp only [cornerAdj, nodePos_child1, faceVertsAt_go1_eq]
  exact not_memTriple_map_of_not_range (f := @liftVert1 t0 t1 t2) (Sum.inl 0)
    (fun | Sum.inl 0, heq | Sum.inl 1, heq | Sum.inl 2, heq | Sum.inr _, heq => by cases heq) _

private lemma cornerAdj_child1_1 {t0 t1 t2 : StackTree} (y : StackNode t1) :
    cornerAdj (t := .node t0 t1 t2) 1 (.child1 y) ↔ cornerAdj 0 y := by
  simp only [cornerAdj, nodePos_child1, faceVertsAt_go1_eq]
  exact memTriple_map_iff liftVert1_inj (Sum.inl 0) _

private lemma cornerAdj_child1_2 {t0 t1 t2 : StackTree} (y : StackNode t1) :
    cornerAdj (t := .node t0 t1 t2) 2 (.child1 y) ↔ cornerAdj 1 y := by
  simp only [cornerAdj, nodePos_child1, faceVertsAt_go1_eq]
  exact memTriple_map_iff liftVert1_inj (Sum.inl 1) _

private lemma cornerAdj_child2_0 {t0 t1 t2 : StackTree} (y : StackNode t2) :
    cornerAdj (t := .node t0 t1 t2) 0 (.child2 y) ↔ cornerAdj 1 y := by
  simp only [cornerAdj, nodePos_child2, faceVertsAt_go2_eq]
  exact memTriple_map_iff liftVert2_inj (Sum.inl 1) _

private lemma not_cornerAdj_child2_1 {t0 t1 t2 : StackTree} (y : StackNode t2) :
    ¬ cornerAdj (t := .node t0 t1 t2) 1 (.child2 y) := by
  simp only [cornerAdj, nodePos_child2, faceVertsAt_go2_eq]
  exact not_memTriple_map_of_not_range (f := @liftVert2 t0 t1 t2) (Sum.inl 1)
    (fun | Sum.inl 0, heq | Sum.inl 1, heq | Sum.inl 2, heq | Sum.inr _, heq => by cases heq) _

private lemma cornerAdj_child2_2 {t0 t1 t2 : StackTree} (y : StackNode t2) :
    cornerAdj (t := .node t0 t1 t2) 2 (.child2 y) ↔ cornerAdj 0 y := by
  simp only [cornerAdj, nodePos_child2, faceVertsAt_go2_eq]
  exact memTriple_map_iff liftVert2_inj (Sum.inl 0) _

private lemma list_map_idxOf_inj {α β : Type*} [DecidableEq α] [DecidableEq β]
    (f : α → β) (hf : Function.Injective f) (L : List α) {x : α} :
    (L.map f).idxOf (f x) = L.idxOf x := by
  induction L with
  | nil => simp
  | cons hd tl ih =>
    by_cases h : hd = x
    · subst h; simp
    · simp [h, hf.ne h, ih]

/-! ### Boundary-Corner Noncrossing Lemmas -/

/-- Exact index decomposition of a list of the form `LL.map fL ++ [r] ++ LR.map fR`. -/
private lemma idxOf_split_root {α β γ : Type*} [DecidableEq α] [DecidableEq β] [DecidableEq γ]
    (fL : α → γ) (fR : β → γ) (hfL : Function.Injective fL) (hfR : Function.Injective fR)
    (r : γ) (LL : List α) (LR : List β)
    (hLr : ∀ a, fL a ≠ r) (hRr : ∀ b, fR b ≠ r) (hLR : ∀ a b, fL a ≠ fR b)
    {x : γ} (hx : x ∈ LL.map fL ++ [r] ++ LR.map fR) :
    let L := LL.map fL ++ [r] ++ LR.map fR
    (∃ w ∈ LL, x = fL w ∧ L.idxOf x = LL.idxOf w ∧ L.idxOf x < LL.length) ∨
    (x = r ∧ L.idxOf x = LL.length) ∨
    (∃ w ∈ LR, x = fR w ∧ L.idxOf x = LL.length + 1 + LR.idxOf w ∧ LL.length < L.idxOf x) := by
  intro L
  simp only [List.mem_append, List.mem_map, List.mem_singleton] at hx
  rcases hx with (⟨w, hw, rfl⟩ | hx_eq) | ⟨w, hw, rfl⟩
  · left
    have h1 : L.idxOf (fL w) = LL.idxOf w := by
      rw [show L = LL.map fL ++ ([r] ++ LR.map fR) by simp [L, List.append_assoc],
        List.idxOf_append_of_mem (List.mem_map.mpr ⟨w, hw, rfl⟩), list_map_idxOf_inj fL hfL LL]
    exact ⟨w, hw, rfl, h1, h1 ▸ List.idxOf_lt_length_iff.mpr hw⟩
  · subst hx_eq
    right; left
    have hnot : x ∉ LL.map fL := fun hm ↦ by
      rcases List.mem_map.mp hm with ⟨a, _, h⟩; exact hLr a h
    have h1 : L.idxOf x = LL.length := by
      rw [show L = LL.map fL ++ ([x] ++ LR.map fR) by simp [L, List.append_assoc],
        List.idxOf_append_of_notMem hnot]
      simp
    exact ⟨rfl, h1⟩
  · right; right
    have hnot : fR w ∉ LL.map fL ++ [r] := by
      simp only [List.mem_append, List.mem_map, List.mem_singleton, not_or]
      exact ⟨fun ⟨a, _, h⟩ ↦ hLR a w h, hRr w⟩
    have h1 : L.idxOf (fR w) = LL.length + 1 + LR.idxOf w := by
      rw [show L = (LL.map fL ++ [r]) ++ LR.map fR from rfl,
        List.idxOf_append_of_notMem hnot, List.length_append, List.length_map,
        List.length_singleton, list_map_idxOf_inj fR hfR LR]
    exact ⟨w, hw, rfl, h1, by omega⟩

private lemma idxOf_split_type1_false {t0 t1 t2 : StackTree} {x : StackNode (.node t0 t1 t2)}
    (hx : x ∈ type1Verts false (.node t0 t1 t2)) :
    let L := type1Verts false (.node t0 t1 t2)
    (∃ w ∈ type1Verts false t0, x = .child0 w ∧ L.idxOf x = (type1Verts false t0).idxOf w ∧
      L.idxOf x < (type1Verts false t0).length) ∨
    (x = .root ∧ L.idxOf x = (type1Verts false t0).length) ∨
    (∃ w ∈ type1Verts true t1, x = .child1 w ∧
      L.idxOf x = (type1Verts false t0).length + 1 + (type1Verts true t1).idxOf w ∧
      (type1Verts false t0).length < L.idxOf x) :=
  idxOf_split_root (@StackNode.child0 t0 t1 t2) (@StackNode.child1 t0 t1 t2)
    (fun _ _ h ↦ by cases h; rfl) (fun _ _ h ↦ by cases h; rfl) .root
    (type1Verts false t0) (type1Verts true t1)
    (fun _ h ↦ by cases h) (fun _ h ↦ by cases h) (fun _ _ h ↦ by cases h) hx

private lemma idxOf_split_type1_true {t0 t1 t2 : StackTree} {x : StackNode (.node t0 t1 t2)}
    (hx : x ∈ type1Verts true (.node t0 t1 t2)) :
    let L := type1Verts true (.node t0 t1 t2)
    (∃ w ∈ type1Verts false t2, x = .child2 w ∧ L.idxOf x = (type1Verts false t2).idxOf w ∧
      L.idxOf x < (type1Verts false t2).length) ∨
    (x = .root ∧ L.idxOf x = (type1Verts false t2).length) ∨
    (∃ w ∈ type1Verts true t0, x = .child0 w ∧
      L.idxOf x = (type1Verts false t2).length + 1 + (type1Verts true t0).idxOf w ∧
      (type1Verts false t2).length < L.idxOf x) :=
  idxOf_split_root (@StackNode.child2 t0 t1 t2) (@StackNode.child0 t0 t1 t2)
    (fun _ _ h ↦ by cases h; rfl) (fun _ _ h ↦ by cases h; rfl) .root
    (type1Verts false t2) (type1Verts true t0)
    (fun _ h ↦ by cases h) (fun _ h ↦ by cases h) (fun _ _ h ↦ by cases h) hx

/-- No vertex adjacent to the right corner `vHi` precedes a vertex adjacent to the left corner
`vLo` in `type1Verts slot0 t`. -/
private lemma type1_no_vHi_before_vLo (slot0 : Bool) (t : StackTree)
    {a b : StackNode t} (ha : a ∈ type1Verts slot0 t) (hb : b ∈ type1Verts slot0 t)
    (hab : (type1Verts slot0 t).idxOf a < (type1Verts slot0 t).idxOf b)
    (hHi : cornerAdj (if slot0 then 1 else 2) a)
    (hLo : cornerAdj (if slot0 then 2 else 0) b) : False := by
  cases t with
  | leaf => exact nomatch a
  | node t0 t1 t2 =>
    cases slot0
    · simp only [Bool.false_eq_true, ↓reduceIte] at hHi hLo
      have hpa := idxOf_split_type1_false ha
      have hpb := idxOf_split_type1_false hb
      rcases hpa with ⟨wa, _, rfl, _, hia⟩ | ⟨rfl, hia⟩ | ⟨wa, _, rfl, _, hia⟩
      · exact not_cornerAdj_child0_2 wa hHi
      · rcases hpb with ⟨wb, _, rfl, _, hib⟩ | ⟨rfl, hib⟩ | ⟨wb, _, rfl, _, hib⟩
        · omega
        · omega
        · exact not_cornerAdj_child1_0 wb hLo
      · rcases hpb with ⟨wb, _, rfl, _, hib⟩ | ⟨rfl, hib⟩ | ⟨wb, _, rfl, _, hib⟩
        · omega
        · omega
        · exact not_cornerAdj_child1_0 wb hLo
    · simp only [↓reduceIte] at hHi hLo
      have hpa := idxOf_split_type1_true ha
      have hpb := idxOf_split_type1_true hb
      rcases hpa with ⟨wa, _, rfl, _, hia⟩ | ⟨rfl, hia⟩ | ⟨wa, _, rfl, _, hia⟩
      · exact not_cornerAdj_child2_1 wa hHi
      · rcases hpb with ⟨wb, _, rfl, _, hib⟩ | ⟨rfl, hib⟩ | ⟨wb, _, rfl, _, hib⟩
        · omega
        · omega
        · exact not_cornerAdj_child0_2 wb hLo
      · rcases hpb with ⟨wb, _, rfl, _, hib⟩ | ⟨rfl, hib⟩ | ⟨wb, _, rfl, _, hib⟩
        · omega
        · omega
        · exact not_cornerAdj_child0_2 wb hLo

/-- No internal edge `(a, c)` in `type1Verts slot0 t` straddles a vertex `b` adjacent to either
corner `vLo` or `vHi`. -/
private lemma type1_no_straddle_corner : ∀ (slot0 : Bool) (t : StackTree)
    {a b c : StackNode t},
    a ∈ type1Verts slot0 t → b ∈ type1Verts slot0 t → c ∈ type1Verts slot0 t →
    (type1Verts slot0 t).idxOf a < (type1Verts slot0 t).idxOf b →
    (type1Verts slot0 t).idxOf b < (type1Verts slot0 t).idxOf c →
    internalAdj a c →
    ¬ cornerAdj (if slot0 then 2 else 0) b ∧ ¬ cornerAdj (if slot0 then 1 else 2) b := by
  intro slot0 t
  induction t generalizing slot0 with
  | leaf => intro a _ _ _ _ _ _ _ _; exact nomatch a
  | node t0 t1 t2 ih0 ih1 ih2 =>
    intro a b c ha hb hc hab hbc hac
    cases slot0
    · simp only [Bool.false_eq_true, ↓reduceIte]
      have hpa := idxOf_split_type1_false ha
      have hpb := idxOf_split_type1_false hb
      have hpc := idxOf_split_type1_false hc
      rcases hpa with ⟨wa, hwa, rfl, hia, hia'⟩ | ⟨rfl, hia⟩ | ⟨wa, hwa, rfl, hia, hia'⟩ <;>
        rcases hpb with ⟨wb, hwb, rfl, hib, hib'⟩ | ⟨rfl, hib⟩ | ⟨wb, hwb, rfl, hib, hib'⟩ <;>
        rcases hpc with ⟨wc, hwc, rfl, hic, hic'⟩ | ⟨rfl, hic⟩ | ⟨wc, hwc, rfl, hic, hic'⟩
      all_goals first
        | omega
        | exact (not_internalAdj_child01 wa wc hac).elim
        | (refine ⟨fun h0 ↦ ?_, not_cornerAdj_child0_2 wb⟩
           exact (ih0 false hwa hwb hwc (by omega) (by omega)
             ((internalAdj_child0_iff wa wc).mp hac)).1 ((cornerAdj_child0_0 wb).mp h0))
        | (refine ⟨fun h0 ↦ ?_, not_cornerAdj_child0_2 wb⟩
           exact type1_no_vHi_before_vLo false t0 hwa hwb (by omega)
             ((internalAdj_root_child0_iff wa).mp hac.symm) ((cornerAdj_child0_0 wb).mp h0))
        | (refine ⟨not_cornerAdj_child1_0 wb, fun h2 ↦ ?_⟩
           exact type1_no_vHi_before_vLo true t1 hwb hwc (by omega)
             ((cornerAdj_child1_2 wb).mp h2) ((internalAdj_root_child1_iff wc).mp hac))
        | (refine ⟨not_cornerAdj_child1_0 wb, fun h2 ↦ ?_⟩
           exact (ih1 true hwa hwb hwc (by omega) (by omega)
             ((internalAdj_child1_iff wa wc).mp hac)).2 ((cornerAdj_child1_2 wb).mp h2))
    · simp only [↓reduceIte]
      have hpa := idxOf_split_type1_true ha
      have hpb := idxOf_split_type1_true hb
      have hpc := idxOf_split_type1_true hc
      rcases hpa with ⟨wa, hwa, rfl, hia, hia'⟩ | ⟨rfl, hia⟩ | ⟨wa, hwa, rfl, hia, hia'⟩ <;>
        rcases hpb with ⟨wb, hwb, rfl, hib, hib'⟩ | ⟨rfl, hib⟩ | ⟨wb, hwb, rfl, hib, hib'⟩ <;>
        rcases hpc with ⟨wc, hwc, rfl, hic, hic'⟩ | ⟨rfl, hic⟩ | ⟨wc, hwc, rfl, hic, hic'⟩
      all_goals first
        | omega
        | exact (not_internalAdj_child02 wc wa hac.symm).elim
        | (refine ⟨fun h2 ↦ ?_, not_cornerAdj_child2_1 wb⟩
           exact (ih2 false hwa hwb hwc (by omega) (by omega)
             ((internalAdj_child2_iff wa wc).mp hac)).1 ((cornerAdj_child2_2 wb).mp h2))
        | (refine ⟨fun h2 ↦ ?_, not_cornerAdj_child2_1 wb⟩
           exact type1_no_vHi_before_vLo false t2 hwa hwb (by omega)
             ((internalAdj_root_child2_iff wa).mp hac.symm) ((cornerAdj_child2_2 wb).mp h2))
        | (refine ⟨not_cornerAdj_child0_2 wb, fun h1 ↦ ?_⟩
           exact type1_no_vHi_before_vLo true t0 hwb hwc (by omega)
             ((cornerAdj_child0_1 wb).mp h1) ((internalAdj_root_child0_iff wc).mp hac))
        | (refine ⟨not_cornerAdj_child0_2 wb, fun h1 ↦ ?_⟩
           exact (ih0 true hwa hwb hwc (by omega) (by omega)
             ((internalAdj_child0_iff wa wc).mp hac)).2 ((cornerAdj_child0_1 wb).mp h1))

/-- Exact 4-block index decomposition for `type2Verts (.node t0 t1 t2)`. -/
private lemma type2Verts_idx_cases {t0 t1 t2 : StackTree}
    {x : StackNode (.node t0 t1 t2)} (hx : x ∈ type2Verts (.node t0 t1 t2)) :
    let L := type2Verts (.node t0 t1 t2)
    let n2 := (type1Verts false t2).length
    let n0 := (type2Verts t0).length
    (∃ w ∈ type1Verts false t2, x = .child2 w ∧ L.idxOf x = (type1Verts false t2).idxOf w ∧
      L.idxOf x < n2) ∨
    (x = .root ∧ L.idxOf x = n2) ∨
    (∃ w ∈ type2Verts t0, x = .child0 w ∧ L.idxOf x = n2 + 1 + (type2Verts t0).idxOf w ∧
      n2 < L.idxOf x ∧ L.idxOf x < n2 + 1 + n0) ∨
    (∃ w ∈ type1Verts true t1, x = .child1 w ∧
      L.idxOf x = n2 + 1 + n0 + (type1Verts true t1).idxOf w ∧ n2 + 1 + n0 ≤ L.idxOf x) := by
  intro L n2 n0
  let L2 := (type1Verts false t2).map (@StackNode.child2 t0 t1 t2)
  let L0 := (type2Verts t0).map (@StackNode.child0 t0 t1 t2)
  let L1 := (type1Verts true t1).map (@StackNode.child1 t0 t1 t2)
  have hL : L = L2 ++ [.root] ++ L0 ++ L1 := rfl
  simp only [type2Verts_node, List.mem_append, List.mem_singleton, List.mem_map] at hx
  rcases hx with ((⟨w, hw, rfl⟩ | rfl) | ⟨w, hw, rfl⟩) | ⟨w, hw, rfl⟩
  · left
    have hin : StackNode.child2 w ∈ L2 := List.mem_map.mpr ⟨w, hw, rfl⟩
    have h1 : L.idxOf (.child2 w) = (type1Verts false t2).idxOf w := by
      rw [show L = L2 ++ ([.root] ++ L0 ++ L1) by simp [hL, List.append_assoc],
        List.idxOf_append_of_mem hin,
        list_map_idxOf_inj (@StackNode.child2 t0 t1 t2) (fun _ _ h ↦ by cases h; rfl)]
    exact ⟨w, hw, rfl, h1, h1 ▸ List.idxOf_lt_length_iff.mpr hw⟩
  · right; left
    have hnot : (@StackNode.root t0 t1 t2) ∉ L2 := fun hm ↦ by
      rcases List.mem_map.mp hm with ⟨_, _, h⟩; cases h
    have h1 : L.idxOf .root = n2 := by
      rw [show L = L2 ++ ([.root] ++ (L0 ++ L1)) by simp [hL, List.append_assoc],
        List.idxOf_append_of_notMem hnot]
      simp [L2, n2]
    exact ⟨rfl, h1⟩
  · right; right; left
    have hin : StackNode.child0 w ∈ L0 := List.mem_map.mpr ⟨w, hw, rfl⟩
    have hnot : (@StackNode.child0 t0 t1 t2 w) ∉ L2 ++ [.root] := by
      simp only [List.mem_append, List.mem_singleton, not_or]
      exact ⟨(fun hm ↦ by rcases List.mem_map.mp hm with ⟨_, _, h⟩; cases h), (fun h ↦ by cases h)⟩
    have h1 : L.idxOf (.child0 w) = n2 + 1 + (type2Verts t0).idxOf w := by
      rw [show L = (L2 ++ [.root]) ++ (L0 ++ L1) by simp [hL, List.append_assoc],
        List.idxOf_append_of_notMem hnot, List.idxOf_append_of_mem hin,
        List.length_append, List.length_singleton, List.length_map,
        list_map_idxOf_inj (@StackNode.child0 t0 t1 t2) (fun _ _ h ↦ by cases h; rfl)]
    have hlt := List.idxOf_lt_length_iff.mpr hw
    exact ⟨w, hw, rfl, h1, by omega, by omega⟩
  · right; right; right
    have hnot : (@StackNode.child1 t0 t1 t2 w) ∉ L2 ++ [.root] ++ L0 := by
      simp only [List.mem_append, List.mem_singleton, not_or]
      exact ⟨⟨(fun hm ↦ by rcases List.mem_map.mp hm with ⟨_, _, h⟩; cases h),
        (fun h ↦ by cases h)⟩, (fun hm ↦ by rcases List.mem_map.mp hm with ⟨_, _, h⟩; cases h)⟩
    have h1 : L.idxOf (.child1 w) = n2 + 1 + n0 + (type1Verts true t1).idxOf w := by
      rw [hL, List.idxOf_append_of_notMem hnot, List.length_append, List.length_append,
        List.length_singleton, List.length_map, List.length_map,
        list_map_idxOf_inj (@StackNode.child1 t0 t1 t2) (fun _ _ h ↦ by cases h; rfl)]
    exact ⟨w, hw, rfl, h1, by omega⟩

/-- No internal edge `(a, c)` in `type2Verts t` straddles a vertex `b` adjacent to corner `2`. -/
private lemma type2_no_straddle_slot2 (t : StackTree) {a b c : StackNode t}
    (ha : a ∈ type2Verts t) (hb : b ∈ type2Verts t) (hc : c ∈ type2Verts t)
    (hab : (type2Verts t).idxOf a < (type2Verts t).idxOf b)
    (hbc : (type2Verts t).idxOf b < (type2Verts t).idxOf c)
    (hac : internalAdj a c) (hb2 : cornerAdj 2 b) : False := by
  cases t with
  | leaf => exact nomatch a
  | node t0 t1 t2 =>
    rcases type2Verts_idx_cases ha with ⟨wa, hwa, rfl, hia, hia'⟩ | ⟨rfl, hia⟩ |
        ⟨wa, hwa, rfl, hia, hia1, hia2⟩ | ⟨wa, hwa, rfl, hia, hia'⟩ <;>
      rcases type2Verts_idx_cases hb with ⟨wb, hwb, rfl, hib, hib'⟩ | ⟨rfl, hib⟩ |
        ⟨wb, hwb, rfl, hib, hib1, hib2⟩ | ⟨wb, hwb, rfl, hib, hib'⟩ <;>
      rcases type2Verts_idx_cases hc with ⟨wc, hwc, rfl, hic, hic'⟩ | ⟨rfl, hic⟩ |
        ⟨wc, hwc, rfl, hic, hic1, hic2⟩ | ⟨wc, hwc, rfl, hic, hic'⟩
    all_goals first
      | omega
      | exact not_cornerAdj_child0_2 wb hb2
      | exact not_internalAdj_child01 wa wc hac
      | exact not_internalAdj_child02 wc wa hac.symm
      | exact not_internalAdj_child12 wc wa hac.symm
      | exact (type1_no_straddle_corner false t2 hwa hwb hwc (by omega) (by omega)
          ((internalAdj_child2_iff wa wc).mp hac)).1 ((cornerAdj_child2_2 wb).mp hb2)
      | exact type1_no_vHi_before_vLo false t2 hwa hwb (by omega)
          ((internalAdj_root_child2_iff wa).mp hac.symm) ((cornerAdj_child2_2 wb).mp hb2)
      | exact type1_no_vHi_before_vLo true t1 hwb hwc (by omega)
          ((cornerAdj_child1_2 wb).mp hb2) ((internalAdj_root_child1_iff wc).mp hac)
      | exact (type1_no_straddle_corner true t1 hwa hwb hwc (by omega) (by omega)
          ((internalAdj_child1_iff wa wc).mp hac)).2 ((cornerAdj_child1_2 wb).mp hb2)

/-! ### Noncrossing for `type1Verts`, `type2Verts`, and `type3Verts` -/

private lemma type1Verts_no_cross : ∀ (slot0 : Bool) (t : StackTree),
    ∀ {a b c d : StackNode t},
      a ∈ type1Verts slot0 t → b ∈ type1Verts slot0 t →
      c ∈ type1Verts slot0 t → d ∈ type1Verts slot0 t →
      (type1Verts slot0 t).idxOf a < (type1Verts slot0 t).idxOf b →
      (type1Verts slot0 t).idxOf b < (type1Verts slot0 t).idxOf c →
      (type1Verts slot0 t).idxOf c < (type1Verts slot0 t).idxOf d →
      internalAdj a c → internalAdj b d → False := by
  intro slot0 t
  induction t generalizing slot0 with
  | leaf => intro a _ _ _ _ _ _ _ _ _ _ _ _; exact nomatch a
  | node t0 t1 t2 ih0 ih1 ih2 =>
    intro a b c d ha hb hc hd hab hbc hcd hac hbd
    cases slot0
    · have hpa := idxOf_split_type1_false ha
      have hpb := idxOf_split_type1_false hb
      have hpc := idxOf_split_type1_false hc
      have hpd := idxOf_split_type1_false hd
      rcases hpa with ⟨wa, hwa, rfl, hia, hia'⟩ | ⟨rfl, hia⟩ | ⟨wa, hwa, rfl, hia, hia'⟩ <;>
        rcases hpb with ⟨wb, hwb, rfl, hib, hib'⟩ | ⟨rfl, hib⟩ | ⟨wb, hwb, rfl, hib, hib'⟩ <;>
        rcases hpc with ⟨wc, hwc, rfl, hic, hic'⟩ | ⟨rfl, hic⟩ | ⟨wc, hwc, rfl, hic, hic'⟩ <;>
        rcases hpd with ⟨wd, hwd, rfl, hid, hid'⟩ | ⟨rfl, hid⟩ | ⟨wd, hwd, rfl, hid, hid'⟩
      all_goals first
        | omega
        | exact not_internalAdj_child01 wa wc hac
        | exact not_internalAdj_child01 wb wd hbd
        | exact ih0 false hwa hwb hwc hwd (by omega) (by omega) (by omega)
            ((internalAdj_child0_iff wa wc).mp hac) ((internalAdj_child0_iff wb wd).mp hbd)
        | exact ih1 true hwa hwb hwc hwd (by omega) (by omega) (by omega)
            ((internalAdj_child1_iff wa wc).mp hac) ((internalAdj_child1_iff wb wd).mp hbd)
        | exact (type1_no_straddle_corner false t0 hwa hwb hwc (by omega) (by omega)
            ((internalAdj_child0_iff wa wc).mp hac)).2
            ((internalAdj_root_child0_iff wb).mp hbd.symm)
        | exact (type1_no_straddle_corner true t1 hwb hwc hwd (by omega) (by omega)
            ((internalAdj_child1_iff wb wd).mp hbd)).1 ((internalAdj_root_child1_iff wc).mp hac)
    · have hpa := idxOf_split_type1_true ha
      have hpb := idxOf_split_type1_true hb
      have hpc := idxOf_split_type1_true hc
      have hpd := idxOf_split_type1_true hd
      rcases hpa with ⟨wa, hwa, rfl, hia, hia'⟩ | ⟨rfl, hia⟩ | ⟨wa, hwa, rfl, hia, hia'⟩ <;>
        rcases hpb with ⟨wb, hwb, rfl, hib, hib'⟩ | ⟨rfl, hib⟩ | ⟨wb, hwb, rfl, hib, hib'⟩ <;>
        rcases hpc with ⟨wc, hwc, rfl, hic, hic'⟩ | ⟨rfl, hic⟩ | ⟨wc, hwc, rfl, hic, hic'⟩ <;>
        rcases hpd with ⟨wd, hwd, rfl, hid, hid'⟩ | ⟨rfl, hid⟩ | ⟨wd, hwd, rfl, hid, hid'⟩
      all_goals first
        | omega
        | exact not_internalAdj_child02 wc wa hac.symm
        | exact not_internalAdj_child02 wd wb hbd.symm
        | exact ih2 false hwa hwb hwc hwd (by omega) (by omega) (by omega)
            ((internalAdj_child2_iff wa wc).mp hac) ((internalAdj_child2_iff wb wd).mp hbd)
        | exact ih0 true hwa hwb hwc hwd (by omega) (by omega) (by omega)
            ((internalAdj_child0_iff wa wc).mp hac) ((internalAdj_child0_iff wb wd).mp hbd)
        | exact (type1_no_straddle_corner false t2 hwa hwb hwc (by omega) (by omega)
            ((internalAdj_child2_iff wa wc).mp hac)).2
            ((internalAdj_root_child2_iff wb).mp hbd.symm)
        | exact (type1_no_straddle_corner true t0 hwb hwc hwd (by omega) (by omega)
            ((internalAdj_child0_iff wb wd).mp hbd)).1 ((internalAdj_root_child0_iff wc).mp hac)

private lemma type2Verts_no_cross : ∀ (t : StackTree),
    ∀ {a b c d : StackNode t},
      a ∈ type2Verts t → b ∈ type2Verts t → c ∈ type2Verts t → d ∈ type2Verts t →
      (type2Verts t).idxOf a < (type2Verts t).idxOf b →
      (type2Verts t).idxOf b < (type2Verts t).idxOf c →
      (type2Verts t).idxOf c < (type2Verts t).idxOf d →
      internalAdj a c → internalAdj b d → False := by
  intro t
  induction t with
  | leaf => intro a _ _ _ _ _ _ _ _ _ _ _ _; exact nomatch a
  | node t0 t1 t2 ih0 _ _ =>
    intro a b c d ha hb hc hd hab hbc hcd hac hbd
    rcases type2Verts_idx_cases ha with ⟨wa, hwa, rfl, hia, hia'⟩ | ⟨rfl, hia⟩ |
        ⟨wa, hwa, rfl, hia, hia1, hia2⟩ | ⟨wa, hwa, rfl, hia, hia'⟩ <;>
      rcases type2Verts_idx_cases hb with ⟨wb, hwb, rfl, hib, hib'⟩ | ⟨rfl, hib⟩ |
        ⟨wb, hwb, rfl, hib, hib1, hib2⟩ | ⟨wb, hwb, rfl, hib, hib'⟩ <;>
      rcases type2Verts_idx_cases hc with ⟨wc, hwc, rfl, hic, hic'⟩ | ⟨rfl, hic⟩ |
        ⟨wc, hwc, rfl, hic, hic1, hic2⟩ | ⟨wc, hwc, rfl, hic, hic'⟩ <;>
      rcases type2Verts_idx_cases hd with ⟨wd, hwd, rfl, hid, hid'⟩ | ⟨rfl, hid⟩ |
        ⟨wd, hwd, rfl, hid, hid1, hid2⟩ | ⟨wd, hwd, rfl, hid, hid'⟩
    all_goals first
      | omega
      | exact not_internalAdj_child01 wa wc hac
      | exact not_internalAdj_child01 wb wd hbd
      | exact not_internalAdj_child02 wc wa hac.symm
      | exact not_internalAdj_child02 wd wb hbd.symm
      | exact not_internalAdj_child12 wc wa hac.symm
      | exact not_internalAdj_child12 wd wb hbd.symm
      | exact type1Verts_no_cross false t2 hwa hwb hwc hwd (by omega) (by omega) (by omega)
          ((internalAdj_child2_iff wa wc).mp hac) ((internalAdj_child2_iff wb wd).mp hbd)
      | exact ih0 hwa hwb hwc hwd (by omega) (by omega) (by omega)
          ((internalAdj_child0_iff wa wc).mp hac) ((internalAdj_child0_iff wb wd).mp hbd)
      | exact type1Verts_no_cross true t1 hwa hwb hwc hwd (by omega) (by omega) (by omega)
          ((internalAdj_child1_iff wa wc).mp hac) ((internalAdj_child1_iff wb wd).mp hbd)
      | exact (type1_no_straddle_corner false t2 hwa hwb hwc (by omega) (by omega)
          ((internalAdj_child2_iff wa wc).mp hac)).2 ((internalAdj_root_child2_iff wb).mp hbd.symm)
      | exact type2_no_straddle_slot2 t0 hwb hwc hwd (by omega) (by omega)
          ((internalAdj_child0_iff wb wd).mp hbd) ((internalAdj_root_child0_iff wc).mp hac)
      | exact (type1_no_straddle_corner true t1 hwb hwc hwd (by omega) (by omega)
          ((internalAdj_child1_iff wb wd).mp hbd)).1 ((internalAdj_root_child1_iff wc).mp hac)

private lemma type3Verts_no_cross (t : StackTree) {a b c d : StackNode t}
    (ha : a ∈ type3Verts t) (hb : b ∈ type3Verts t)
    (hc : c ∈ type3Verts t) (hd : d ∈ type3Verts t)
    (hab : (type3Verts t).idxOf a < (type3Verts t).idxOf b)
    (hbc : (type3Verts t).idxOf b < (type3Verts t).idxOf c)
    (hcd : (type3Verts t).idxOf c < (type3Verts t).idxOf d)
    (hac : internalAdj a c) (hbd : internalAdj b d) : False := by
  cases t with
  | leaf => exact nomatch a
  | node t0 t1 t2 =>
    let M := type3Verts (.node t0 t1 t2)
    let M0 := (type2Verts t0).map (@StackNode.child0 t0 t1 t2)
    let M1 := (type2Verts t1).map (@StackNode.child1 t0 t1 t2)
    let M2 := (type2Verts t2).map (@StackNode.child2 t0 t1 t2)
    let n0 := (type2Verts t0).length
    let n1 := (type2Verts t1).length
    have hpart : ∀ x ∈ M,
        (x = .root ∧ M.idxOf x = 0) ∨
        (∃ w ∈ type2Verts t0, x = .child0 w ∧ M.idxOf x = 1 + (type2Verts t0).idxOf w ∧
          1 ≤ M.idxOf x ∧ M.idxOf x < 1 + n0) ∨
        (∃ w ∈ type2Verts t1, x = .child1 w ∧ M.idxOf x = 1 + n0 + (type2Verts t1).idxOf w ∧
          1 + n0 ≤ M.idxOf x ∧ M.idxOf x < 1 + n0 + n1) ∨
        (∃ w ∈ type2Verts t2, x = .child2 w ∧
          M.idxOf x = 1 + n0 + n1 + (type2Verts t2).idxOf w ∧ 1 + n0 + n1 ≤ M.idxOf x) := by
      intro x hx
      simp only [M, type3Verts_node, List.mem_append, List.mem_singleton, List.mem_map] at hx
      rcases hx with ((rfl | ⟨w, hw, rfl⟩) | ⟨w, hw, rfl⟩) | ⟨w, hw, rfl⟩
      · left; exact ⟨rfl, by simp [M, type3Verts_node]⟩
      · right; left
        have hin : StackNode.child0 w ∈ M0 := List.mem_map.mpr ⟨w, hw, rfl⟩
        have h1 : M.idxOf (.child0 w) = 1 + (type2Verts t0).idxOf w := by
          rw [show M = [.root] ++ (M0 ++ (M1 ++ M2)) by
              simp [M, type3Verts_node, M0, M1, M2, List.append_assoc],
            List.idxOf_append_of_notMem (by simp), List.idxOf_append_of_mem hin,
            List.length_singleton,
            list_map_idxOf_inj (@StackNode.child0 t0 t1 t2) (fun _ _ h ↦ by cases h; rfl)]
        have hlt := List.idxOf_lt_length_iff.mpr hw
        exact ⟨w, hw, rfl, h1, by omega, by omega⟩
      · right; right; left
        have hin : StackNode.child1 w ∈ M1 := List.mem_map.mpr ⟨w, hw, rfl⟩
        have hnot : (@StackNode.child1 t0 t1 t2 w) ∉ [.root] ++ M0 := by
          simp only [List.mem_append, List.mem_singleton, not_or]
          exact ⟨(fun h ↦ by cases h),
            fun hm ↦ by rcases List.mem_map.mp hm with ⟨_, _, h⟩; cases h⟩
        have h1 : M.idxOf (.child1 w) = 1 + n0 + (type2Verts t1).idxOf w := by
          rw [show M = ([.root] ++ M0) ++ (M1 ++ M2) by
              simp [M, type3Verts_node, M0, M1, M2, List.append_assoc],
            List.idxOf_append_of_notMem hnot, List.idxOf_append_of_mem hin,
            List.length_append, List.length_singleton, List.length_map,
            list_map_idxOf_inj (@StackNode.child1 t0 t1 t2) (fun _ _ h ↦ by cases h; rfl)]
        have hlt := List.idxOf_lt_length_iff.mpr hw
        exact ⟨w, hw, rfl, h1, by omega, by omega⟩
      · right; right; right
        have hnot : (@StackNode.child2 t0 t1 t2 w) ∉ [.root] ++ M0 ++ M1 := by
          simp only [List.mem_append, List.mem_singleton, not_or]
          exact ⟨⟨(fun h ↦ by cases h),
              fun hm ↦ by rcases List.mem_map.mp hm with ⟨_, _, h⟩; cases h⟩,
            fun hm ↦ by rcases List.mem_map.mp hm with ⟨_, _, h⟩; cases h⟩
        have h1 : M.idxOf (.child2 w) = 1 + n0 + n1 + (type2Verts t2).idxOf w := by
          rw [show M = ([.root] ++ M0 ++ M1) ++ M2 from rfl,
            List.idxOf_append_of_notMem hnot, List.length_append, List.length_append,
            List.length_singleton, List.length_map, List.length_map,
            list_map_idxOf_inj (@StackNode.child2 t0 t1 t2) (fun _ _ h ↦ by cases h; rfl)]
        exact ⟨w, hw, rfl, h1, by omega⟩
    dsimp only [M] at hpart
    rcases hpart a ha with ⟨rfl, hia⟩ | ⟨wa, hwa, rfl, hia, hia1, hia2⟩ |
        ⟨wa, hwa, rfl, hia, hia1, hia2⟩ | ⟨wa, hwa, rfl, hia, hia1⟩ <;>
      rcases hpart b hb with ⟨rfl, hib⟩ | ⟨wb, hwb, rfl, hib, hib1, hib2⟩ |
        ⟨wb, hwb, rfl, hib, hib1, hib2⟩ | ⟨wb, hwb, rfl, hib, hib1⟩ <;>
      rcases hpart c hc with ⟨rfl, hic⟩ | ⟨wc, hwc, rfl, hic, hic1, hic2⟩ |
        ⟨wc, hwc, rfl, hic, hic1, hic2⟩ | ⟨wc, hwc, rfl, hic, hic1⟩ <;>
      rcases hpart d hd with ⟨rfl, hid⟩ | ⟨wd, hwd, rfl, hid, hid1, hid2⟩ |
        ⟨wd, hwd, rfl, hid, hid1, hid2⟩ | ⟨wd, hwd, rfl, hid, hid1⟩
    all_goals first
      | omega
      | exact not_internalAdj_child01 wa wc hac
      | exact not_internalAdj_child01 wb wd hbd
      | exact not_internalAdj_child02 wa wc hac
      | exact not_internalAdj_child02 wb wd hbd
      | exact not_internalAdj_child12 wa wc hac
      | exact not_internalAdj_child12 wb wd hbd
      | exact type2Verts_no_cross t0 hwa hwb hwc hwd (by omega) (by omega) (by omega)
          ((internalAdj_child0_iff wa wc).mp hac) ((internalAdj_child0_iff wb wd).mp hbd)
      | exact type2Verts_no_cross t1 hwa hwb hwc hwd (by omega) (by omega) (by omega)
          ((internalAdj_child1_iff wa wc).mp hac) ((internalAdj_child1_iff wb wd).mp hbd)
      | exact type2Verts_no_cross t2 hwa hwb hwc hwd (by omega) (by omega) (by omega)
          ((internalAdj_child2_iff wa wc).mp hac) ((internalAdj_child2_iff wb wd).mp hbd)
      | exact type2_no_straddle_slot2 t0 hwb hwc hwd (by omega) (by omega)
          ((internalAdj_child0_iff wb wd).mp hbd) ((internalAdj_root_child0_iff wc).mp hac)
      | exact type2_no_straddle_slot2 t1 hwb hwc hwd (by omega) (by omega)
          ((internalAdj_child1_iff wb wd).mp hbd) ((internalAdj_root_child1_iff wc).mp hac)
      | exact type2_no_straddle_slot2 t2 hwb hwc hwd (by omega) (by omega)
          ((internalAdj_child2_iff wb wd).mp hbd) ((internalAdj_root_child2_iff wc).mp hac)

/-- **Noncrossing Theorem for `type3Verts`**: for any Type-3 face position `p` of `T`, the induced
subgraph of `stackGraph T` on the vertices of `type3Verts (subtreeAt p)` in list order satisfies
`HasNoncrossingPolygonEdges`. -/
theorem type3Verts_hasNoncrossingEdges (T : StackTree) (p : FacePos T) :
    let L := type3Verts (subtreeAt p)
    let G_C : SimpleGraph (Fin L.length) :=
      (stackGraph T).comap (fun i : Fin L.length ↦ Sum.inr (liftNodeAt p (L.get i)))
    HasNoncrossingPolygonEdges G_C := by
  intro L G_C
  rw [hasNoncrossingPolygonEdges_iff]
  rintro ⟨i, j, k, l, hij, hjk, hkl, hik, hjl⟩
  have hnd : L.Nodup := nodup_type3Verts (subtreeAt p)
  have hidx_get : ∀ m : Fin L.length, L.idxOf (L.get m) = m.val := fun m ↦ by
    simpa using List.Nodup.idxOf_getElem hnd m.val m.isLt
  exact type3Verts_no_cross (subtreeAt p) (List.get_mem L i) (List.get_mem L j)
    (List.get_mem L k) (List.get_mem L l)
    (by rw [hidx_get i, hidx_get j]; exact hij)
    (by rw [hidx_get j, hidx_get k]; exact hjk)
    (by rw [hidx_get k, hidx_get l]; exact hkl)
    ((internalAdj_iff_stackGraph p _ _).mpr hik)
    ((internalAdj_iff_stackGraph p _ _).mpr hjl)

end Noncrossing

end Papers.arxiv_2106_08003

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

public import PaperLib.Combinatorics.StructuralDecomposition.ProductStructure.PlanarThreeTree
public import PaperLib.Combinatorics.StructuralDecomposition.ProductStructure.Tripod

import Mathlib.Data.Finset.Card
import Mathlib.Data.List.Nodup

/-!
# Stacked Plane Triangulations (`StackTree`), Peeling Levels, and Sector Cyclic Order

This module develops an inductive combinatorial representation of maximal plane `3`-trees
(`StackTree`), matching the peeling-into-levels decomposition and Lemma `lem:parent-child`
(`main.tex:226-241, 503-510`) of Bekos, Gronemann, and Raftopoulou, *On the Queue Number of Planar
Graphs* (`arXiv:2106.08003`), together with the exact noncrossing outerplanar vertex order of each
peeling-level component and the binary-tree sector order around every interior vertex.

## Main definitions

* `Papers.arxiv_2106_08003.StackTree`, `StackNode`, `StackVert`: ternary stacking tree, interior
  vertices, and full vertex set `Fin 3 ⊕ StackNode T`.
* `Papers.arxiv_2106_08003.FacePos`, `faceVerts`, `parentTri`, `stackGraph`: active triangular
  face positions, parent triangles in counterclockwise order, and the induced maximal planar
  `3`-tree `stackGraph T`.
* `Papers.arxiv_2106_08003.stackLevel`: recursive peeling level from the outer triangle
  `Set.range Sum.inl`.
* `Papers.arxiv_2106_08003.type1Verts`, `type2Verts`, `type3Verts`: counterclockwise outerplanar
  vertex traversal of a peeling-level component inside a Type-3 face.
* `Papers.arxiv_2106_08003.sectorKey`, `sectorKeyLt`, `shiftSector`: canonical counterclockwise
  sector address `Fin 3 × List Bool` of any descendant face incident to an interior vertex.

## Main results

* `Papers.arxiv_2106_08003.stackGraph_isMaximalPlanarThreeTree`: every `stackGraph T` satisfies
  `SimpleGraph.IsMaximalPlanarThreeTree`.
* `Papers.arxiv_2106_08003.stackLevel_eq_peelingDist`: `stackLevel T v` equals the graph peeling
  distance `(stackGraph T).peelingDist (Set.range Sum.inl) v`.
* `Papers.arxiv_2106_08003.lemma_parent_child` (`lem:parent-child`): every stacked vertex lies
  at peeling level greater than or equal to each of its three parent-triangle vertices.
* `Papers.arxiv_2106_08003.type3Verts_hasNoncrossingEdges`: the induced level-component graph on
  `type3Verts t` satisfies `SimpleGraph.HasNoncrossingEdges`.
* `Papers.arxiv_2106_08003.sectorKey_order_iso_cycDist`: around every interior vertex `u` in a
  level component `type3Verts t`, there is a constant cyclic shift `s : Fin 3` under which the
  counterclockwise polygon index order agrees strictly with `sectorKey u` on all Type-3 child faces.
-/

public section

namespace Papers.arxiv_2106_08003

open SimpleGraph

/-! ### 1. Inductive Stacked Plane Triangulations (`StackTree`) -/

section StackTreeCore

/-- A ternary tree recording the recursive subdivision of the outer triangle `(0, 1, 2)` into
nested triangular faces of a maximal plane `3`-tree. -/
inductive StackTree : Type
  | leaf : StackTree
  | node (t0 t1 t2 : StackTree) : StackTree
  deriving DecidableEq

/-- Interior vertices of a `StackTree`, addressed by their path from the root face. -/
inductive StackNode : StackTree → Type
  | root {t0 t1 t2 : StackTree} : StackNode (.node t0 t1 t2)
  | child0 {t0 t1 t2 : StackTree} : StackNode t0 → StackNode (.node t0 t1 t2)
  | child1 {t0 t1 t2 : StackTree} : StackNode t1 → StackNode (.node t0 t1 t2)
  | child2 {t0 t1 t2 : StackTree} : StackNode t2 → StackNode (.node t0 t1 t2)
  deriving DecidableEq

/-- All vertices of the maximal plane `3`-tree `stackGraph T`: the three outer-face vertices
`Sum.inl (0 | 1 | 2)` and the stacked interior vertices `Sum.inr x`. -/
abbrev StackVert (T : StackTree) : Type := Fin 3 ⊕ StackNode T

/-- List of all `StackNode`s in a `StackTree`. -/
def allStackNodes : (T : StackTree) → List (StackNode T)
  | .leaf => []
  | .node t0 t1 t2 =>
    .root :: ((allStackNodes t0).map .child0 ++
      ((allStackNodes t1).map .child1 ++ (allStackNodes t2).map .child2))

theorem mem_allStackNodes : ∀ {T : StackTree} (x : StackNode T), x ∈ allStackNodes T
  | .node _ _ _, .root => by simp [allStackNodes]
  | .node _ _ _, .child0 x => by
    simp only [allStackNodes, List.mem_cons, List.mem_append, List.mem_map]
    exact Or.inr (Or.inl ⟨x, mem_allStackNodes x, rfl⟩)
  | .node _ _ _, .child1 x => by
    simp only [allStackNodes, List.mem_cons, List.mem_append, List.mem_map]
    exact Or.inr (Or.inr (Or.inl ⟨x, mem_allStackNodes x, rfl⟩))
  | .node _ _ _, .child2 x => by
    simp only [allStackNodes, List.mem_cons, List.mem_append, List.mem_map]
    exact Or.inr (Or.inr (Or.inr ⟨x, mem_allStackNodes x, rfl⟩))

theorem nodup_allStackNodes : ∀ (T : StackTree), (allStackNodes T).Nodup
  | .leaf => List.nodup_nil
  | .node t0 t1 t2 => by
    have h0 : ((allStackNodes t0).map (@StackNode.child0 t0 t1 t2)).Nodup :=
      (nodup_allStackNodes t0).map fun _ _ h ↦ by cases h; rfl
    have h1 : ((allStackNodes t1).map (@StackNode.child1 t0 t1 t2)).Nodup :=
      (nodup_allStackNodes t1).map fun _ _ h ↦ by cases h; rfl
    have h2 : ((allStackNodes t2).map (@StackNode.child2 t0 t1 t2)).Nodup :=
      (nodup_allStackNodes t2).map fun _ _ h ↦ by cases h; rfl
    simp only [allStackNodes, List.nodup_cons, List.nodup_append, List.mem_append, List.mem_map]
    refine ⟨?_, ⟨h0, ⟨h1, h2, ?_⟩, ?_⟩⟩
    · rintro (⟨_, _, h⟩ | ⟨_, _, h⟩ | ⟨_, _, h⟩) <;> cases h
    · rintro _ ⟨_, _, rfl⟩ _ ⟨_, _, rfl⟩ h; cases h
    · rintro _ ⟨_, _, rfl⟩ _ (⟨_, _, rfl⟩ | ⟨_, _, rfl⟩) h <;> cases h

instance instFintypeStackNode (T : StackTree) : Fintype (StackNode T) where
  elems := ⟨allStackNodes T, nodup_allStackNodes T⟩
  complete := mem_allStackNodes

/-- Positions of all triangular faces (active or subdivided) inside a `StackTree`. -/
inductive FacePos : StackTree → Type
  | here {t : StackTree} : FacePos t
  | go0 {t0 t1 t2 : StackTree} : FacePos t0 → FacePos (.node t0 t1 t2)
  | go1 {t0 t1 t2 : StackTree} : FacePos t1 → FacePos (.node t0 t1 t2)
  | go2 {t0 t1 t2 : StackTree} : FacePos t2 → FacePos (.node t0 t1 t2)
  deriving DecidableEq

/-- List of all `FacePos` positions in a `StackTree`. -/
def allFacePos : (T : StackTree) → List (FacePos T)
  | .leaf => [.here]
  | .node t0 t1 t2 =>
    .here :: ((allFacePos t0).map .go0 ++
      ((allFacePos t1).map .go1 ++ (allFacePos t2).map .go2))

theorem mem_allFacePos : ∀ {T : StackTree} (p : FacePos T), p ∈ allFacePos T
  | .leaf, .here => by simp [allFacePos]
  | .node _ _ _, .here => by simp [allFacePos]
  | .node _ _ _, .go0 p => by
    simp only [allFacePos, List.mem_cons, List.mem_append, List.mem_map]
    exact Or.inr (Or.inl ⟨p, mem_allFacePos p, rfl⟩)
  | .node _ _ _, .go1 p => by
    simp only [allFacePos, List.mem_cons, List.mem_append, List.mem_map]
    exact Or.inr (Or.inr (Or.inl ⟨p, mem_allFacePos p, rfl⟩))
  | .node _ _ _, .go2 p => by
    simp only [allFacePos, List.mem_cons, List.mem_append, List.mem_map]
    exact Or.inr (Or.inr (Or.inr ⟨p, mem_allFacePos p, rfl⟩))

theorem nodup_allFacePos : ∀ (T : StackTree), (allFacePos T).Nodup
  | .leaf => by simp [allFacePos]
  | .node t0 t1 t2 => by
    have h0 : ((allFacePos t0).map (@FacePos.go0 t0 t1 t2)).Nodup :=
      (nodup_allFacePos t0).map fun _ _ h ↦ by cases h; rfl
    have h1 : ((allFacePos t1).map (@FacePos.go1 t0 t1 t2)).Nodup :=
      (nodup_allFacePos t1).map fun _ _ h ↦ by cases h; rfl
    have h2 : ((allFacePos t2).map (@FacePos.go2 t0 t1 t2)).Nodup :=
      (nodup_allFacePos t2).map fun _ _ h ↦ by cases h; rfl
    simp only [allFacePos, List.nodup_cons, List.nodup_append, List.mem_append, List.mem_map]
    refine ⟨?_, ⟨h0, ⟨h1, h2, ?_⟩, ?_⟩⟩
    · rintro (⟨_, _, h⟩ | ⟨_, _, h⟩ | ⟨_, _, h⟩) <;> cases h
    · rintro _ ⟨_, _, rfl⟩ _ ⟨_, _, rfl⟩ h; cases h
    · rintro _ ⟨_, _, rfl⟩ _ (⟨_, _, rfl⟩ | ⟨_, _, rfl⟩) h <;> cases h

instance instFintypeFacePos (T : StackTree) : Fintype (FacePos T) where
  elems := ⟨allFacePos T, nodup_allFacePos T⟩
  complete := mem_allFacePos

/-- The subtree rooted at face position `p`. -/
@[expose]
def subtreeAt : {T : StackTree} → FacePos T → StackTree
  | t, .here => t
  | .node _ _ _, .go0 p => subtreeAt p
  | .node _ _ _, .go1 p => subtreeAt p
  | .node _ _ _, .go2 p => subtreeAt p

/-- Canonical face position where an interior node `x` is stacked. -/
@[expose]
def nodePos : {T : StackTree} → StackNode T → FacePos T
  | .node _ _ _, .root => .here
  | .node _ _ _, .child0 x => .go0 (nodePos x)
  | .node _ _ _, .child1 x => .go1 (nodePos x)
  | .node _ _ _, .child2 x => .go2 (nodePos x)

theorem nodePos_root {t0 t1 t2 : StackTree} :
    nodePos (.root : StackNode (.node t0 t1 t2)) = .here := rfl

theorem nodePos_child0 {t0 t1 t2 : StackTree} (x : StackNode t0) :
    nodePos (.child0 x : StackNode (.node t0 t1 t2)) = .go0 (nodePos x) := rfl

theorem nodePos_child1 {t0 t1 t2 : StackTree} (x : StackNode t1) :
    nodePos (.child1 x : StackNode (.node t0 t1 t2)) = .go1 (nodePos x) := rfl

theorem nodePos_child2 {t0 t1 t2 : StackTree} (x : StackNode t2) :
    nodePos (.child2 x : StackNode (.node t0 t1 t2)) = .go2 (nodePos x) := rfl

theorem nodePos_injective : ∀ {T : StackTree}, Function.Injective (@nodePos T)
  | .leaf, x, _, _ => nomatch x
  | .node _ _ _, .root, .root, _ => rfl
  | .node _ _ _, .child0 _, .child0 _, h =>
    congrArg StackNode.child0 (nodePos_injective (FacePos.go0.inj h))
  | .node _ _ _, .child1 _, .child1 _, h =>
    congrArg StackNode.child1 (nodePos_injective (FacePos.go1.inj h))
  | .node _ _ _, .child2 _, .child2 _, h =>
    congrArg StackNode.child2 (nodePos_injective (FacePos.go2.inj h))
  | .node _ _ _, .root, .child0 _, h => nomatch h
  | .node _ _ _, .root, .child1 _, h => nomatch h
  | .node _ _ _, .root, .child2 _, h => nomatch h
  | .node _ _ _, .child0 _, .root, h => nomatch h
  | .node _ _ _, .child1 _, .root, h => nomatch h
  | .node _ _ _, .child2 _, .root, h => nomatch h
  | .node _ _ _, .child0 _, .child1 _, h => nomatch h
  | .node _ _ _, .child0 _, .child2 _, h => nomatch h
  | .node _ _ _, .child1 _, .child0 _, h => nomatch h
  | .node _ _ _, .child1 _, .child2 _, h => nomatch h
  | .node _ _ _, .child2 _, .child0 _, h => nomatch h
  | .node _ _ _, .child2 _, .child1 _, h => nomatch h

/-- The counterclockwise boundary triple `(a, b, c)` of a face position `p` relative to an ambient
vertex embedding `embed` and outer face `(a, b, c)`. -/
@[expose]
def faceVertsAt {V : Type*} : {t : StackTree} → (StackNode t → V) → V → V → V →
    FacePos t → V × V × V
  | _, _, a, b, c, .here => (a, b, c)
  | .node _ _ _, embed, a, b, _, .go0 p => faceVertsAt (embed ∘ .child0) a b (embed .root) p
  | .node _ _ _, embed, _, b, c, .go1 p => faceVertsAt (embed ∘ .child1) b c (embed .root) p
  | .node _ _ _, embed, a, _, c, .go2 p => faceVertsAt (embed ∘ .child2) c a (embed .root) p

theorem faceVertsAt_here {V : Type*} {t : StackTree} (embed : StackNode t → V) (a b c : V) :
    faceVertsAt embed a b c .here = (a, b, c) := rfl

theorem faceVertsAt_go0 {V : Type*} {t0 t1 t2 : StackTree}
    (embed : StackNode (.node t0 t1 t2) → V) (a b c : V) (p : FacePos t0) :
    faceVertsAt embed a b c (.go0 p) = faceVertsAt (embed ∘ .child0) a b (embed .root) p := rfl

theorem faceVertsAt_go1 {V : Type*} {t0 t1 t2 : StackTree}
    (embed : StackNode (.node t0 t1 t2) → V) (a b c : V) (p : FacePos t1) :
    faceVertsAt embed a b c (.go1 p) = faceVertsAt (embed ∘ .child1) b c (embed .root) p := rfl

theorem faceVertsAt_go2 {V : Type*} {t0 t1 t2 : StackTree}
    (embed : StackNode (.node t0 t1 t2) → V) (a b c : V) (p : FacePos t2) :
    faceVertsAt embed a b c (.go2 p) = faceVertsAt (embed ∘ .child2) c a (embed .root) p := rfl

/-- The counterclockwise boundary triple `(a, b, c)` of a face position `p` in `StackVert T`. -/
@[expose]
def faceVerts (T : StackTree) (p : FacePos T) : StackVert T × StackVert T × StackVert T :=
  faceVertsAt Sum.inr (Sum.inl 0) (Sum.inl 1) (Sum.inl 2) p

theorem faceVerts_here (T : StackTree) :
    faceVerts T .here = (Sum.inl 0, Sum.inl 1, Sum.inl 2) := rfl

/-- The parent triangle `(a, b, c)` of an interior vertex `x : StackNode T`. -/
@[expose]
def parentTri (T : StackTree) (x : StackNode T) : StackVert T × StackVert T × StackVert T :=
  faceVerts T (nodePos x)

theorem parentTri_root {t0 t1 t2 : StackTree} :
    parentTri (.node t0 t1 t2) .root = (Sum.inl 0, Sum.inl 1, Sum.inl 2) := rfl

/-- Depth of an interior node `x : StackNode T` (strictly larger for descendants). -/
@[expose]
def nodeDepth : {T : StackTree} → StackNode T → ℕ
  | .node _ _ _, .root => 0
  | .node _ _ _, .child0 x => nodeDepth x + 1
  | .node _ _ _, .child1 x => nodeDepth x + 1
  | .node _ _ _, .child2 x => nodeDepth x + 1

theorem nodeDepth_root {t0 t1 t2 : StackTree} :
    nodeDepth (.root : StackNode (.node t0 t1 t2)) = 0 := rfl

theorem nodeDepth_child0 {t0 t1 t2 : StackTree} (x : StackNode t0) :
    nodeDepth (.child0 x : StackNode (.node t0 t1 t2)) = nodeDepth x + 1 := rfl

theorem nodeDepth_child1 {t0 t1 t2 : StackTree} (x : StackNode t1) :
    nodeDepth (.child1 x : StackNode (.node t0 t1 t2)) = nodeDepth x + 1 := rfl

theorem nodeDepth_child2 {t0 t1 t2 : StackTree} (x : StackNode t2) :
    nodeDepth (.child2 x : StackNode (.node t0 t1 t2)) = nodeDepth x + 1 := rfl

/-- Depth of any `StackVert T` (`0` for outer vertices, `nodeDepth x + 1` for interior nodes). -/
@[expose]
def vertDepth (T : StackTree) : StackVert T → ℕ
  | Sum.inl _ => 0
  | Sum.inr x => nodeDepth x + 1

theorem vertDepth_inl (T : StackTree) (i : Fin 3) : vertDepth T (Sum.inl i) = 0 := rfl

theorem vertDepth_inr (T : StackTree) (x : StackNode T) :
    vertDepth T (Sum.inr x) = nodeDepth x + 1 := rfl

/-- Membership in a vertex triple `(a, b, c)`. -/
@[expose]
def memTriple {V : Type*} (v : V) (t : V × V × V) : Prop :=
  v = t.1 ∨ v = t.2.1 ∨ v = t.2.2

theorem memTriple_mk {V : Type*} (v a b c : V) :
    memTriple v (a, b, c) ↔ v = a ∨ v = b ∨ v = c := Iff.rfl

theorem memTriple_map_iff {V W : Type*} {f : V → W} (hf : Function.Injective f) (v : V)
    (t : V × V × V) :
    memTriple (f v) (f t.1, f t.2.1, f t.2.2) ↔ memTriple v t := by
  simp only [memTriple, hf.eq_iff]

private lemma faceVertsAt_depth {T : StackTree} {t : StackTree} (embed : StackNode t → StackVert T)
    (a b c : StackVert T) (d : ℕ)
    (ha : vertDepth T a ≤ d) (hb : vertDepth T b ≤ d) (hc : vertDepth T c ≤ d)
    (hembed : ∀ x : StackNode t, vertDepth T (embed x) = d + 1 + nodeDepth x) :
    ∀ (x : StackNode t),
      let tr := faceVertsAt embed a b c (nodePos x)
      vertDepth T tr.1 < vertDepth T (embed x) ∧
      vertDepth T tr.2.1 < vertDepth T (embed x) ∧
      vertDepth T tr.2.2 < vertDepth T (embed x) := by
  induction t generalizing d a b c with
  | leaf => intro x; exact nomatch x
  | node t0 t1 t2 ih0 ih1 ih2 =>
    intro x
    have hroot : vertDepth T (embed .root) = d + 1 := by simpa [nodeDepth] using hembed .root
    cases x with
    | root =>
      change vertDepth T a < vertDepth T (embed .root) ∧
        vertDepth T b < vertDepth T (embed .root) ∧
        vertDepth T c < vertDepth T (embed .root)
      omega
    | child0 y =>
      exact ih0 (embed ∘ .child0) a b (embed .root) (d + 1) (by omega) (by omega) (by omega)
        (fun z ↦ by
          dsimp only [Function.comp_apply]
          have hz := hembed (StackNode.child0 z)
          simp only [nodeDepth] at hz
          omega) y
    | child1 y =>
      exact ih1 (embed ∘ .child1) b c (embed .root) (d + 1) (by omega) (by omega) (by omega)
        (fun z ↦ by
          dsimp only [Function.comp_apply]
          have hz := hembed (StackNode.child1 z)
          simp only [nodeDepth] at hz
          omega) y
    | child2 y =>
      exact ih2 (embed ∘ .child2) c a (embed .root) (d + 1) (by omega) (by omega) (by omega)
        (fun z ↦ by
          dsimp only [Function.comp_apply]
          have hz := hembed (StackNode.child2 z)
          simp only [nodeDepth] at hz
          omega) y

/-- Every parent-triangle vertex of `x` has strictly smaller `vertDepth` than `Sum.inr x`. -/
theorem vertDepth_lt_of_mem_parentTri (T : StackTree) (x : StackNode T) {v : StackVert T}
    (hv : memTriple v (parentTri T x)) :
    vertDepth T v < vertDepth T (Sum.inr x) := by
  have h := faceVertsAt_depth (T := T) Sum.inr (Sum.inl 0) (Sum.inl 1) (Sum.inl 2) 0
    (by simp [vertDepth]) (by simp [vertDepth]) (by simp [vertDepth])
    (fun y ↦ by simp [vertDepth]; omega) x
  rcases hv with rfl | rfl | rfl
  · exact h.1
  · exact h.2.1
  · exact h.2.2

/-- The maximal plane `3`-tree `SimpleGraph (StackVert T)` defined by `T`. -/
@[expose]
def stackGraph (T : StackTree) : SimpleGraph (StackVert T) where
  Adj u v := match u, v with
    | Sum.inl i, Sum.inl j => i ≠ j
    | Sum.inl i, Sum.inr y => memTriple (Sum.inl i) (parentTri T y)
    | Sum.inr x, Sum.inl j => memTriple (Sum.inl j) (parentTri T x)
    | Sum.inr x, Sum.inr y =>
      memTriple (Sum.inr x) (parentTri T y) ∨ memTriple (Sum.inr y) (parentTri T x)
  symm := ⟨fun u v h ↦ by cases u <;> cases v <;> simp_all [ne_comm, or_comm]⟩
  loopless := ⟨fun u h ↦ by
    cases u with
    | inl i => exact h rfl
    | inr x =>
      rcases h with h | h <;>
        exact lt_irrefl _ (vertDepth_lt_of_mem_parentTri T x h)⟩

private lemma faceVertsAt_map {V W : Type*} (f : V → W) {t : StackTree}
    (embed : StackNode t → V) (a b c : V) (p : FacePos t) :
    let tr := faceVertsAt embed a b c p
    faceVertsAt (f ∘ embed) (f a) (f b) (f c) p = (f tr.1, f tr.2.1, f tr.2.2) := by
  induction p generalizing a b c with
  | here => rfl
  | go0 p ih => exact ih (embed ∘ .child0) a b (embed .root)
  | go1 p ih => exact ih (embed ∘ .child1) b c (embed .root)
  | go2 p ih => exact ih (embed ∘ .child2) c a (embed .root)

private lemma memTriple_faceVertsAt_pairwise_ne {T : StackTree} {t : StackTree}
    (embed : StackNode t → StackVert T) (a b c : StackVert T) (d : ℕ)
    (hab : a ≠ b) (hbc : b ≠ c) (hca : c ≠ a)
    (ha : vertDepth T a ≤ d) (hb : vertDepth T b ≤ d) (hc : vertDepth T c ≤ d)
    (hembed : ∀ x : StackNode t, vertDepth T (embed x) = d + 1 + nodeDepth x) :
    ∀ p : FacePos t,
      let tr := faceVertsAt embed a b c p
      tr.1 ≠ tr.2.1 ∧ tr.2.1 ≠ tr.2.2 ∧ tr.2.2 ≠ tr.1 := by
  induction t generalizing d a b c with
  | leaf => intro p; cases p; exact ⟨hab, hbc, hca⟩
  | node t0 t1 t2 ih0 ih1 ih2 =>
    intro p
    have hr : vertDepth T (embed .root) = d + 1 := by simpa [nodeDepth] using hembed .root
    have hra : embed .root ≠ a := fun h ↦ by rw [h] at hr; omega
    have hrb : embed .root ≠ b := fun h ↦ by rw [h] at hr; omega
    have hrc : embed .root ≠ c := fun h ↦ by rw [h] at hr; omega
    cases p with
    | here => exact ⟨hab, hbc, hca⟩
    | go0 q =>
      exact ih0 (embed ∘ .child0) a b (embed .root) (d + 1) hab hrb.symm hra
        (by omega) (by omega) (by omega)
        (fun z ↦ by
          dsimp only [Function.comp_apply]
          have hz := hembed (StackNode.child0 z)
          simp only [nodeDepth] at hz
          omega) q
    | go1 q =>
      exact ih1 (embed ∘ .child1) b c (embed .root) (d + 1) hbc hrc.symm hrb
        (by omega) (by omega) (by omega)
        (fun z ↦ by
          dsimp only [Function.comp_apply]
          have hz := hembed (StackNode.child1 z)
          simp only [nodeDepth] at hz
          omega) q
    | go2 q =>
      exact ih2 (embed ∘ .child2) c a (embed .root) (d + 1) hca hra.symm hrc
        (by omega) (by omega) (by omega)
        (fun z ↦ by
          dsimp only [Function.comp_apply]
          have hz := hembed (StackNode.child2 z)
          simp only [nodeDepth] at hz
          omega) q

/-- Every face position `p` of `T` has three pairwise distinct boundary vertices. -/
theorem faceVerts_pairwise_ne (T : StackTree) (p : FacePos T) :
    let tr := faceVerts T p
    tr.1 ≠ tr.2.1 ∧ tr.2.1 ≠ tr.2.2 ∧ tr.2.2 ≠ tr.1 :=
  memTriple_faceVertsAt_pairwise_ne (T := T) Sum.inr (Sum.inl 0) (Sum.inl 1) (Sum.inl 2) 0
    (by simp) (by simp) (by simp)
    (by simp [vertDepth]) (by simp [vertDepth]) (by simp [vertDepth])
    (fun y ↦ by simp [vertDepth]; omega) p

private lemma faceVerts_adj_aux {T : StackTree} {t : StackTree}
    (embed : StackNode t → StackVert T) (a b c : StackVert T)
    (hab : (stackGraph T).Adj a b) (hbc : (stackGraph T).Adj b c) (hca : (stackGraph T).Adj c a)
    (hstep : ∀ x : StackNode t,
      let tr := faceVertsAt embed a b c (nodePos x)
      (stackGraph T).Adj (embed x) tr.1 ∧
      (stackGraph T).Adj (embed x) tr.2.1 ∧
      (stackGraph T).Adj (embed x) tr.2.2) :
    ∀ p : FacePos t,
      let tr := faceVertsAt embed a b c p
      (stackGraph T).Adj tr.1 tr.2.1 ∧
      (stackGraph T).Adj tr.2.1 tr.2.2 ∧
      (stackGraph T).Adj tr.2.2 tr.1 := by
  induction t generalizing a b c with
  | leaf => intro p; cases p; exact ⟨hab, hbc, hca⟩
  | node t0 t1 t2 ih0 ih1 ih2 =>
    intro p
    have hroot := hstep .root
    cases p with
    | here => exact ⟨hab, hbc, hca⟩
    | go0 q =>
      exact ih0 (embed ∘ .child0) a b (embed .root) hab hroot.2.1.symm hroot.1
        (fun y ↦ hstep (StackNode.child0 y)) q
    | go1 q =>
      exact ih1 (embed ∘ .child1) b c (embed .root) hbc hroot.2.2.symm hroot.2.1
        (fun y ↦ hstep (StackNode.child1 y)) q
    | go2 q =>
      exact ih2 (embed ∘ .child2) c a (embed .root) hca hroot.1.symm hroot.2.2
        (fun y ↦ hstep (StackNode.child2 y)) q

/-- Any vertex in `parentTri T x` is adjacent to `Sum.inr x` in `stackGraph T`. -/
theorem stackGraph_adj_of_mem_parentTri (T : StackTree) (x : StackNode T) {v : StackVert T}
    (hv : memTriple v (parentTri T x)) : (stackGraph T).Adj (Sum.inr x) v := by
  cases v with
  | inl _ => exact hv
  | inr _ => exact Or.inr hv

/-- The three vertices of every face position `p` form a triangle in `stackGraph T`. -/
theorem faceVerts_isTriangle (T : StackTree) (p : FacePos T) :
    let tr := faceVerts T p
    (stackGraph T).Adj tr.1 tr.2.1 ∧
    (stackGraph T).Adj tr.2.1 tr.2.2 ∧
    (stackGraph T).Adj tr.2.2 tr.1 :=
  faceVerts_adj_aux (T := T) Sum.inr (Sum.inl 0) (Sum.inl 1) (Sum.inl 2)
    (by simp [stackGraph]) (by simp [stackGraph]) (by simp [stackGraph])
    (fun x ↦
      ⟨stackGraph_adj_of_mem_parentTri T x (Or.inl rfl),
       stackGraph_adj_of_mem_parentTri T x (Or.inr (Or.inl rfl)),
       stackGraph_adj_of_mem_parentTri T x (Or.inr (Or.inr rfl))⟩) p

/-- Expanding an arbitrary `StackTree` `t` inside an active face `(a, b, c) ∈ F` of a
`SimpleGraph.IsStackedTriangulationState` produces a new `IsStackedTriangulationState` on
`V ⊕ StackNode t`. -/
private def expandGraph {V : Type} (G : SimpleGraph V) (a b c : V) (t : StackTree) :
    SimpleGraph (V ⊕ StackNode t) where
  Adj u v := match u, v with
    | Sum.inl x, Sum.inl y => G.Adj x y
    | Sum.inl x, Sum.inr y => memTriple (Sum.inl x) (faceVertsAt Sum.inr (Sum.inl a)
        (Sum.inl b) (Sum.inl c) (nodePos y))
    | Sum.inr x, Sum.inl y => memTriple (Sum.inl y) (faceVertsAt Sum.inr (Sum.inl a)
        (Sum.inl b) (Sum.inl c) (nodePos x))
    | Sum.inr x, Sum.inr y =>
      memTriple (Sum.inr x) (faceVertsAt Sum.inr (Sum.inl a) (Sum.inl b) (Sum.inl c) (nodePos y)) ∨
      memTriple (Sum.inr y) (faceVertsAt Sum.inr (Sum.inl a) (Sum.inl b) (Sum.inl c) (nodePos x))
  symm := ⟨fun u v h ↦ by cases u <;> cases v <;> simp_all [G.adj_comm, or_comm]⟩
  loopless := ⟨fun u h ↦ by
    cases u with
    | inl x => exact G.loopless.irrefl x h
    | inr x =>
      -- Every node's parent triple has strictly smaller `nodeDepth` (or lies in `Sum.inl`).
      let depth : V ⊕ StackNode t → ℕ := fun | Sum.inl _ => 0 | Sum.inr z => nodeDepth z + 1
      have hlt : ∀ {t' : StackTree} (emb : StackNode t' → V ⊕ StackNode t) (p q r : V ⊕ StackNode t)
          (d : ℕ), depth p ≤ d → depth q ≤ d → depth r ≤ d →
          (∀ z : StackNode t', depth (emb z) = d + 1 + nodeDepth z) →
          ∀ z : StackNode t',
            let tr := faceVertsAt emb p q r (nodePos z)
            depth tr.1 < depth (emb z) ∧ depth tr.2.1 < depth (emb z) ∧
              depth tr.2.2 < depth (emb z) := by
        intro t'
        induction t' with
        | leaf => intro _ _ _ _ _ _ _ _ _ z; exact nomatch z
        | node s0 s1 s2 ih0 ih1 ih2 =>
          intro emb p q r d hp hq hr hemb z
          have hroot : depth (emb .root) = d + 1 := by simpa [nodeDepth] using hemb .root
          cases z with
          | root =>
            change depth p < depth (emb .root) ∧ depth q < depth (emb .root) ∧
              depth r < depth (emb .root)
            omega
          | child0 y =>
            exact ih0 (emb ∘ .child0) p q (emb .root) (d + 1) (by omega) (by omega) (by omega)
              (fun w ↦ by
                dsimp only [Function.comp_apply]
                have hw := hemb (StackNode.child0 w)
                simp only [nodeDepth] at hw
                omega) y
          | child1 y =>
            exact ih1 (emb ∘ .child1) q r (emb .root) (d + 1) (by omega) (by omega) (by omega)
              (fun w ↦ by
                dsimp only [Function.comp_apply]
                have hw := hemb (StackNode.child1 w)
                simp only [nodeDepth] at hw
                omega) y
          | child2 y =>
            exact ih2 (emb ∘ .child2) r p (emb .root) (d + 1) (by omega) (by omega) (by omega)
              (fun w ↦ by
                dsimp only [Function.comp_apply]
                have hw := hemb (StackNode.child2 w)
                simp only [nodeDepth] at hw
                omega) y
      have hx := hlt Sum.inr (Sum.inl a) (Sum.inl b) (Sum.inl c) 0
        (by simp [depth]) (by simp [depth]) (by simp [depth])
        (fun z ↦ by simp [depth]; omega) x
      dsimp only at hx
      rcases h with (h | h | h) | (h | h | h) <;> (rw [← h] at hx; omega)⟩

/-- Number of interior nodes of a `StackTree`. -/
def treeSize : StackTree → ℕ
  | .leaf => 0
  | .node t0 t1 t2 => 1 + treeSize t0 + treeSize t1 + treeSize t2

private def rotOnce : StackTree → StackTree
  | .leaf => .leaf
  | .node s0 s1 s2 => .node s2 s0 s1

private lemma treeSize_rotOnce (s : StackTree) : treeSize (rotOnce s) = treeSize s := by
  cases s <;> simp [rotOnce, treeSize]; omega

private def rotOnceIso (s : StackTree) {W : Type} (H : SimpleGraph W) (p q r : W) :
    expandGraph H r p q (rotOnce s) ≃g expandGraph H p q r s := by
  cases s with
  | leaf =>
    exact
      { toFun := fun | Sum.inl w => Sum.inl w | Sum.inr x => nomatch x
        invFun := fun | Sum.inl w => Sum.inl w | Sum.inr x => nomatch x
        left_inv := fun | Sum.inl _ => rfl | Sum.inr x => nomatch x
        right_inv := fun | Sum.inl _ => rfl | Sum.inr x => nomatch x
        map_rel_iff' := fun {u v} ↦ by
          rcases u with u | x <;> rcases v with v | y
          · exact Iff.rfl
          · exact nomatch y
          · exact nomatch x
          · exact nomatch x }
  | node s0 s1 s2 =>
    let eNode : StackNode (.node s2 s0 s1) ≃ StackNode (.node s0 s1 s2) :=
      { toFun := fun
          | .root => .root | .child0 x => .child2 x
          | .child1 x => .child0 x | .child2 x => .child1 x
        invFun := fun
          | .root => .root | .child0 x => .child1 x
          | .child1 x => .child2 x | .child2 x => .child0 x
        left_inv := fun | .root => rfl | .child0 _ => rfl | .child1 _ => rfl | .child2 _ => rfl
        right_inv := fun | .root => rfl | .child0 _ => rfl | .child1 _ => rfl | .child2 _ => rfl }
    let eSum : W ⊕ StackNode (.node s2 s0 s1) ≃ W ⊕ StackNode (.node s0 s1 s2) :=
      Equiv.sumCongr (Equiv.refl W) eNode
    have htri_eq : ∀ x : StackNode (.node s2 s0 s1), ∀ v : W ⊕ StackNode (.node s2 s0 s1),
        memTriple v (faceVertsAt Sum.inr (Sum.inl r) (Sum.inl p) (Sum.inl q) (nodePos x)) ↔
        memTriple (eSum v) (faceVertsAt Sum.inr (Sum.inl p) (Sum.inl q) (Sum.inl r)
          (nodePos (eNode x))) := by
      intro x v
      cases x with
      | root =>
        change (v = Sum.inl r ∨ v = Sum.inl p ∨ v = Sum.inl q) ↔
          (eSum v = Sum.inl p ∨ eSum v = Sum.inl q ∨ eSum v = Sum.inl r)
        rcases v with w | y <;> simp [eSum]; tauto
      | child0 y =>
        have hm := faceVertsAt_map eSum (Sum.inr ∘ StackNode.child0) (Sum.inl r) (Sum.inl p)
          (Sum.inr .root) (nodePos y)
        change memTriple v (faceVertsAt (Sum.inr ∘ StackNode.child0) (Sum.inl r) (Sum.inl p)
          (Sum.inr .root) (nodePos y)) ↔
          memTriple (eSum v) (faceVertsAt (eSum ∘ Sum.inr ∘ StackNode.child0) (eSum (Sum.inl r))
            (eSum (Sum.inl p)) (eSum (Sum.inr .root)) (nodePos y))
        rw [hm]
        simp only [memTriple, eSum.injective.eq_iff]
      | child1 y =>
        have hm := faceVertsAt_map eSum (Sum.inr ∘ StackNode.child1) (Sum.inl p) (Sum.inl q)
          (Sum.inr .root) (nodePos y)
        change memTriple v (faceVertsAt (Sum.inr ∘ StackNode.child1) (Sum.inl p) (Sum.inl q)
          (Sum.inr .root) (nodePos y)) ↔
          memTriple (eSum v) (faceVertsAt (eSum ∘ Sum.inr ∘ StackNode.child1) (eSum (Sum.inl p))
            (eSum (Sum.inl q)) (eSum (Sum.inr .root)) (nodePos y))
        rw [hm]
        simp only [memTriple, eSum.injective.eq_iff]
      | child2 y =>
        have hm := faceVertsAt_map eSum (Sum.inr ∘ StackNode.child2) (Sum.inl q) (Sum.inl r)
          (Sum.inr .root) (nodePos y)
        change memTriple v (faceVertsAt (Sum.inr ∘ StackNode.child2) (Sum.inl q) (Sum.inl r)
          (Sum.inr .root) (nodePos y)) ↔
          memTriple (eSum v) (faceVertsAt (eSum ∘ Sum.inr ∘ StackNode.child2) (eSum (Sum.inl q))
            (eSum (Sum.inl r)) (eSum (Sum.inr .root)) (nodePos y))
        rw [hm]
        simp only [memTriple, eSum.injective.eq_iff]
    exact
      { toEquiv := eSum
        map_rel_iff' := fun {u v} ↦ by
          rcases u with u | x <;> rcases v with v | y
          · exact Iff.rfl
          · exact (htri_eq y (Sum.inl u)).symm
          · exact (htri_eq x (Sum.inl v)).symm
          · exact (or_congr (htri_eq y (Sum.inr x)) (htri_eq x (Sum.inr y))).symm }

private lemma rotOnceIso_inl {W : Type} (t : StackTree) (H : SimpleGraph W) (p q r : W) (w : W) :
    rotOnceIso t H p q r (Sum.inl w) = Sum.inl w := by
  cases t <;> rfl

private lemma isStackedTriangulationState_expandGraph_aux :
    ∀ (n : ℕ) (t : StackTree), treeSize t ≤ n →
      ∀ {V : Type} {G : SimpleGraph V} {F : Set (V × V × V)} {a b c : V},
      IsStackedTriangulationState.{0} G F → (a, b, c) ∈ F →
      ∃ F' : Set ((V ⊕ StackNode t) × (V ⊕ StackNode t) × (V ⊕ StackNode t)),
        IsStackedTriangulationState.{0} (expandGraph G a b c t) F' ∧
        (∀ tr ∈ F \ {(a, b, c)}, (Sum.inl tr.1, Sum.inl tr.2.1, Sum.inl tr.2.2) ∈ F') := by
  intro n
  induction n with
  | zero =>
    intro t ht V G F a b c hGF _
    cases t with
    | leaf =>
      let e : G ≃g expandGraph G a b c .leaf :=
        { toFun := Sum.inl
          invFun := fun | Sum.inl v => v | Sum.inr x => nomatch x
          left_inv := fun _ ↦ rfl
          right_inv := fun | Sum.inl _ => rfl | Sum.inr x => nomatch x
          map_rel_iff' := Iff.rfl }
      refine ⟨(fun tr : V × V × V ↦ (e tr.1, e tr.2.1, e tr.2.2)) '' F, hGF.iso e, ?_⟩
      intro tr htr; exact ⟨tr, htr.1, rfl⟩
    | node _ _ _ => simp [treeSize] at ht
  | succ n ih =>
    intro t ht V G F a b c hGF habc
    cases t with
    | leaf =>
      let e : G ≃g expandGraph G a b c .leaf :=
        { toFun := Sum.inl
          invFun := fun | Sum.inl v => v | Sum.inr x => nomatch x
          left_inv := fun _ ↦ rfl
          right_inv := fun | Sum.inl _ => rfl | Sum.inr x => nomatch x
          map_rel_iff' := Iff.rfl }
      refine ⟨(fun tr : V × V × V ↦ (e tr.1, e tr.2.1, e tr.2.2)) '' F, hGF.iso e, ?_⟩
      intro tr htr; exact ⟨tr, htr.1, rfl⟩
    | node t0 t1 t2 =>
      simp only [treeSize] at ht
      have htri := hGF.face_isTriangle habc
      have hst0 := hGF.stack habc
      let G0 := attachCliqueGraph G {a, b, c}
      let F0 : Set (Option V × Option V × Option V) :=
        ((fun tr : V × V × V ↦ (some tr.1, some tr.2.1, some tr.2.2)) '' (F \ {(a, b, c)})) ∪
          {(none, some a, some b), (none, some b, some c), (none, some c, some a)}
      -- Expand `rotOnce t0` into `(none, some a, some b)` then transport via `rotOnceIso`.
      obtain ⟨F1r, h1r, hF1r_keep⟩ := ih (rotOnce t0) (by rw [treeSize_rotOnce]; omega)
        hst0 (Or.inr (Or.inl rfl))
      let e1 := rotOnceIso t0 G0 (some a) (some b) none
      have h1 := h1r.iso e1
      let G1 := expandGraph G0 (some a) (some b) none t0
      let F1 := (fun tr ↦ (e1 tr.1, e1 tr.2.1, e1 tr.2.2)) '' F1r
      have hF1_keep : ∀ tr ∈ F0 \ {(none, some a, some b)},
          (Sum.inl tr.1, Sum.inl tr.2.1, Sum.inl tr.2.2) ∈ F1 := by
        intro tr htr
        refine ⟨(Sum.inl tr.1, Sum.inl tr.2.1, Sum.inl tr.2.2), hF1r_keep tr htr, ?_⟩
        simp only [e1, rotOnceIso_inl]
      -- Expand `rotOnce t1` into `(Sum.inl none, Sum.inl (some b), Sum.inl (some c))`.
      have hmem_f1 : (Sum.inl none, Sum.inl (some b), Sum.inl (some c)) ∈ F1 :=
        hF1_keep (none, some b, some c) ⟨Or.inr (Or.inr (Or.inl rfl)), fun h ↦ by
          have := congrArg (fun x : Option V × Option V × Option V ↦ x.2.1) h
          exact htri.1 (Option.some.inj this).symm⟩
      obtain ⟨F2r, h2r, hF2r_keep⟩ := ih (rotOnce t1) (by rw [treeSize_rotOnce]; omega) h1 hmem_f1
      let e2 := rotOnceIso t1 G1 (Sum.inl (some b)) (Sum.inl (some c)) (Sum.inl none)
      have h2 := h2r.iso e2
      let G2 := expandGraph G1 (Sum.inl (some b)) (Sum.inl (some c)) (Sum.inl none) t1
      let F2 := (fun tr ↦ (e2 tr.1, e2 tr.2.1, e2 tr.2.2)) '' F2r
      have hF2_keep : ∀ tr ∈ F1 \ {(Sum.inl none, Sum.inl (some b), Sum.inl (some c))},
          (Sum.inl tr.1, Sum.inl tr.2.1, Sum.inl tr.2.2) ∈ F2 := by
        intro tr htr
        refine ⟨(Sum.inl tr.1, Sum.inl tr.2.1, Sum.inl tr.2.2), hF2r_keep tr htr, ?_⟩
        simp only [e2, rotOnceIso_inl]
      -- Expand `rotOnce t2` into `(Sum.inl (Sum.inl none), ...)`.
      have hmem_f2_1 : (Sum.inl none, Sum.inl (some c), Sum.inl (some a)) ∈ F1 :=
        hF1_keep (none, some c, some a) ⟨Or.inr (Or.inr (Or.inr rfl)), fun h ↦ by
          have := congrArg (fun x : Option V × Option V × Option V ↦ x.2.1) h
          exact htri.2.2.1 (Option.some.inj this).symm⟩
      have hmem_f2 : (Sum.inl (Sum.inl none), Sum.inl (Sum.inl (some c)),
          Sum.inl (Sum.inl (some a))) ∈ F2 :=
        hF2_keep _ ⟨hmem_f2_1, fun h ↦ by
          have := congrArg (fun x ↦ x.2.1) h
          exact htri.2.1 (Option.some.inj (Sum.inl.inj this)).symm⟩
      obtain ⟨F3r, h3r, hF3r_keep⟩ := ih (rotOnce t2) (by rw [treeSize_rotOnce]; omega) h2 hmem_f2
      let e3 := rotOnceIso t2 G2 (Sum.inl (Sum.inl (some c))) (Sum.inl (Sum.inl (some a)))
        (Sum.inl (Sum.inl none))
      have h3 := h3r.iso e3
      let G3 := expandGraph G2 (Sum.inl (Sum.inl (some c))) (Sum.inl (Sum.inl (some a)))
        (Sum.inl (Sum.inl none)) t2
      let F3 := (fun tr ↦ (e3 tr.1, e3 tr.2.1, e3 tr.2.2)) '' F3r
      -- Construct the canonical graph isomorphism `G3 ≃g expandGraph G a b c (.node t0 t1 t2)`.
      let eAll : (((Option V ⊕ StackNode t0) ⊕ StackNode t1) ⊕ StackNode t2) ≃
          (V ⊕ StackNode (.node t0 t1 t2)) :=
        { toFun := fun
            | Sum.inl (Sum.inl (Sum.inl (some v))) => Sum.inl v
            | Sum.inl (Sum.inl (Sum.inl none)) => Sum.inr .root
            | Sum.inl (Sum.inl (Sum.inr x)) => Sum.inr (.child0 x)
            | Sum.inl (Sum.inr x) => Sum.inr (.child1 x)
            | Sum.inr x => Sum.inr (.child2 x)
          invFun := fun
            | Sum.inl v => Sum.inl (Sum.inl (Sum.inl (some v)))
            | Sum.inr .root => Sum.inl (Sum.inl (Sum.inl none))
            | Sum.inr (.child0 x) => Sum.inl (Sum.inl (Sum.inr x))
            | Sum.inr (.child1 x) => Sum.inl (Sum.inr x)
            | Sum.inr (.child2 x) => Sum.inr x
          left_inv := fun
            | Sum.inl (Sum.inl (Sum.inl (some _))) => rfl
            | Sum.inl (Sum.inl (Sum.inl none)) => rfl
            | Sum.inl (Sum.inl (Sum.inr _)) => rfl
            | Sum.inl (Sum.inr _) => rfl
            | Sum.inr _ => rfl
          right_inv := fun
            | Sum.inl _ => rfl | Sum.inr .root => rfl | Sum.inr (.child0 _) => rfl
            | Sum.inr (.child1 _) => rfl | Sum.inr (.child2 _) => rfl }
      have hm0 : ∀ (x : StackNode t0) (w : Option V ⊕ StackNode t0),
          memTriple w (faceVertsAt Sum.inr (Sum.inl (some a)) (Sum.inl (some b)) (Sum.inl none)
            (nodePos x)) ↔
          memTriple (eAll (Sum.inl (Sum.inl w)))
            (faceVertsAt Sum.inr (Sum.inl a) (Sum.inl b) (Sum.inl c) (nodePos (.child0 x))) := by
        intro x w
        let f0 : Option V ⊕ StackNode t0 → V ⊕ StackNode (.node t0 t1 t2) :=
          fun z ↦ eAll (Sum.inl (Sum.inl z))
        have hf0_inj : Function.Injective f0 := fun u v h ↦
          Sum.inl.inj (Sum.inl.inj (eAll.injective h))
        have hm := faceVertsAt_map f0 Sum.inr (Sum.inl (some a)) (Sum.inl (some b))
          (Sum.inl none) (nodePos x)
        change memTriple w _ ↔ memTriple (f0 w)
          (faceVertsAt (f0 ∘ Sum.inr) (f0 (Sum.inl (some a))) (f0 (Sum.inl (some b)))
            (f0 (Sum.inl none)) (nodePos x))
        rw [hm]; simp only [memTriple, hf0_inj.eq_iff]
      have hm1 : ∀ (x : StackNode t1) (w : (Option V ⊕ StackNode t0) ⊕ StackNode t1),
          memTriple w (faceVertsAt Sum.inr (Sum.inl (Sum.inl (some b)))
            (Sum.inl (Sum.inl (some c))) (Sum.inl (Sum.inl none)) (nodePos x)) ↔
          memTriple (eAll (Sum.inl w))
            (faceVertsAt Sum.inr (Sum.inl a) (Sum.inl b) (Sum.inl c) (nodePos (.child1 x))) := by
        intro x w
        let f1 : (Option V ⊕ StackNode t0) ⊕ StackNode t1 → V ⊕ StackNode (.node t0 t1 t2) :=
          fun z ↦ eAll (Sum.inl z)
        have hf1_inj : Function.Injective f1 := fun u v h ↦ Sum.inl.inj (eAll.injective h)
        have hm := faceVertsAt_map f1 Sum.inr (Sum.inl (Sum.inl (some b)))
          (Sum.inl (Sum.inl (some c))) (Sum.inl (Sum.inl none)) (nodePos x)
        change memTriple w _ ↔ memTriple (f1 w)
          (faceVertsAt (f1 ∘ Sum.inr) (f1 (Sum.inl (Sum.inl (some b))))
            (f1 (Sum.inl (Sum.inl (some c)))) (f1 (Sum.inl (Sum.inl none))) (nodePos x))
        rw [hm]; simp only [memTriple, hf1_inj.eq_iff]
      have hm2 : ∀ (x : StackNode t2)
          (w : ((Option V ⊕ StackNode t0) ⊕ StackNode t1) ⊕ StackNode t2),
          memTriple w (faceVertsAt Sum.inr (Sum.inl (Sum.inl (Sum.inl (some c))))
            (Sum.inl (Sum.inl (Sum.inl (some a)))) (Sum.inl (Sum.inl (Sum.inl none)))
            (nodePos x)) ↔
          memTriple (eAll w)
            (faceVertsAt Sum.inr (Sum.inl a) (Sum.inl b) (Sum.inl c) (nodePos (.child2 x))) := by
        intro x w
        have hm := faceVertsAt_map eAll Sum.inr (Sum.inl (Sum.inl (Sum.inl (some c))))
          (Sum.inl (Sum.inl (Sum.inl (some a)))) (Sum.inl (Sum.inl (Sum.inl none))) (nodePos x)
        change memTriple w _ ↔ memTriple (eAll w)
          (faceVertsAt (eAll ∘ Sum.inr) (eAll (Sum.inl (Sum.inl (Sum.inl (some c)))))
            (eAll (Sum.inl (Sum.inl (Sum.inl (some a)))))
            (eAll (Sum.inl (Sum.inl (Sum.inl none)))) (nodePos x))
        rw [hm]; simp only [memTriple, eAll.injective.eq_iff]
      have hnot_mem : ∀ {s : StackTree} (emb : StackNode s → V ⊕ StackNode (.node t0 t1 t2))
          (p q r : V ⊕ StackNode (.node t0 t1 t2)) (z : V ⊕ StackNode (.node t0 t1 t2)),
          z ≠ p → z ≠ q → z ≠ r → (∀ y, z ≠ emb y) →
          ∀ y : StackNode s, ¬ memTriple z (faceVertsAt emb p q r (nodePos y)) := by
        intro s
        induction s with
        | leaf => intro _ _ _ _ _ _ _ _ _ y; exact nomatch y
        | node u0 u1 u2 iu0 iu1 iu2 =>
          intro emb p q r z hzp hzq hzr hzemb y
          cases y with
          | root => rintro (h | h | h) <;> [exact hzp h; exact hzq h; exact hzr h]
          | child0 w => exact iu0 _ _ _ _ z hzp hzq (hzemb .root) (fun k ↦ hzemb (.child0 k)) w
          | child1 w => exact iu1 _ _ _ _ z hzq hzr (hzemb .root) (fun k ↦ hzemb (.child1 k)) w
          | child2 w => exact iu2 _ _ _ _ z hzr hzp (hzemb .root) (fun k ↦ hzemb (.child2 k)) w
      let eIso : G3 ≃g expandGraph G a b c (.node t0 t1 t2) :=
        { toEquiv := eAll
          map_rel_iff' := fun {u v} ↦ by
            rcases u with (((_ | u) | u0) | u1) | u2 <;>
              rcases v with (((_ | v) | v0) | v1) | v2
            · change (expandGraph G a b c (.node t0 t1 t2)).Adj (Sum.inr StackNode.root)
                (Sum.inr StackNode.root) ↔ G0.Adj none none
              simp [G0, expandGraph]
            · change (expandGraph G a b c (.node t0 t1 t2)).Adj (Sum.inr StackNode.root)
                (Sum.inl v) ↔ G0.Adj none (some v)
              simp [G0, expandGraph, attachCliqueGraph_adj_none_some, memTriple, faceVertsAt,
                nodePos]
            · have h1 := (hm0 v0 (Sum.inl none)).symm
              have h2 : ¬ memTriple (Sum.inr (StackNode.child0 v0))
                  (faceVertsAt Sum.inr (Sum.inl a) (Sum.inl b) (Sum.inl c)
                    (nodePos (StackNode.root : StackNode (.node t0 t1 t2)))) := by
                simp [memTriple, faceVertsAt, nodePos]
              change (memTriple (Sum.inr StackNode.root) _ ∨
                memTriple (Sum.inr (StackNode.child0 v0)) _) ↔ memTriple (Sum.inl none) _
              simpa [eAll, h2] using h1
            · have h1 := (hm1 v1 (Sum.inl (Sum.inl none))).symm
              have h2 : ¬ memTriple (Sum.inr (StackNode.child1 v1))
                  (faceVertsAt Sum.inr (Sum.inl a) (Sum.inl b) (Sum.inl c)
                    (nodePos (StackNode.root : StackNode (.node t0 t1 t2)))) := by
                simp [memTriple, faceVertsAt, nodePos]
              change (memTriple (Sum.inr StackNode.root) _ ∨
                memTriple (Sum.inr (StackNode.child1 v1)) _) ↔ memTriple (Sum.inl (Sum.inl none)) _
              simpa [eAll, h2] using h1
            · have h1 := (hm2 v2 (Sum.inl (Sum.inl (Sum.inl none)))).symm
              have h2 : ¬ memTriple (Sum.inr (StackNode.child2 v2))
                  (faceVertsAt Sum.inr (Sum.inl a) (Sum.inl b) (Sum.inl c)
                    (nodePos (StackNode.root : StackNode (.node t0 t1 t2)))) := by
                simp [memTriple, faceVertsAt, nodePos]
              change (memTriple (Sum.inr StackNode.root) _ ∨
                memTriple (Sum.inr (StackNode.child2 v2)) _) ↔
                  memTriple (Sum.inl (Sum.inl (Sum.inl none))) _
              simpa [eAll, h2] using h1
            · change (expandGraph G a b c (.node t0 t1 t2)).Adj (Sum.inl u)
                (Sum.inr StackNode.root) ↔ G0.Adj (some u) none
              simp [G0, expandGraph, attachCliqueGraph_adj_some_none, memTriple, faceVertsAt,
                nodePos]
            · exact Iff.rfl
            · change memTriple (Sum.inl u) _ ↔ memTriple (Sum.inl (some u)) _
              exact (hm0 v0 (Sum.inl (some u))).symm
            · change memTriple (Sum.inl u) _ ↔ memTriple (Sum.inl (Sum.inl (some u))) _
              exact (hm1 v1 (Sum.inl (Sum.inl (some u)))).symm
            · change memTriple (Sum.inl u) _ ↔
                memTriple (Sum.inl (Sum.inl (Sum.inl (some u)))) _
              exact (hm2 v2 (Sum.inl (Sum.inl (Sum.inl (some u))))).symm
            · have h1 := (hm0 u0 (Sum.inl none)).symm
              have h2 : ¬ memTriple (Sum.inr (StackNode.child0 u0))
                  (faceVertsAt Sum.inr (Sum.inl a) (Sum.inl b) (Sum.inl c)
                    (nodePos (StackNode.root : StackNode (.node t0 t1 t2)))) := by
                simp [memTriple, faceVertsAt, nodePos]
              change (memTriple (Sum.inr (StackNode.child0 u0)) _ ∨
                memTriple (Sum.inr StackNode.root) _) ↔ memTriple (Sum.inl none) _
              simpa [eAll, h2] using h1
            · change memTriple (Sum.inl v) _ ↔ memTriple (Sum.inl (some v)) _
              exact (hm0 u0 (Sum.inl (some v))).symm
            · change (memTriple (Sum.inr (StackNode.child0 u0)) _ ∨
                memTriple (Sum.inr (StackNode.child0 v0)) _) ↔
                (memTriple (Sum.inr u0) _ ∨ memTriple (Sum.inr v0) _)
              exact (or_congr (hm0 v0 (Sum.inr u0)) (hm0 u0 (Sum.inr v0))).symm
            · have h1 := hm1 v1 (Sum.inl (Sum.inr u0))
              have h2 : ¬ memTriple (Sum.inr (StackNode.child1 v1))
                  (faceVertsAt Sum.inr (Sum.inl a) (Sum.inl b) (Sum.inl c)
                    (nodePos (StackNode.child0 u0))) :=
                hnot_mem _ _ _ _ _ (by simp) (by simp) (by simp) (fun _ ↦ by simp) u0
              change (memTriple (Sum.inr (StackNode.child0 u0)) _ ∨
                memTriple (Sum.inr (StackNode.child1 v1)) _) ↔ memTriple (Sum.inl (Sum.inr u0)) _
              simpa [eAll, h2] using h1.symm
            · have h1 := hm2 v2 (Sum.inl (Sum.inl (Sum.inr u0)))
              have h2 : ¬ memTriple (Sum.inr (StackNode.child2 v2))
                  (faceVertsAt Sum.inr (Sum.inl a) (Sum.inl b) (Sum.inl c)
                    (nodePos (StackNode.child0 u0))) :=
                hnot_mem _ _ _ _ _ (by simp) (by simp) (by simp) (fun _ ↦ by simp) u0
              change (memTriple (Sum.inr (StackNode.child0 u0)) _ ∨
                memTriple (Sum.inr (StackNode.child2 v2)) _) ↔
                  memTriple (Sum.inl (Sum.inl (Sum.inr u0))) _
              simpa [eAll, h2] using h1.symm
            · have h1 := (hm1 u1 (Sum.inl (Sum.inl none))).symm
              have h2 : ¬ memTriple (Sum.inr (StackNode.child1 u1))
                  (faceVertsAt Sum.inr (Sum.inl a) (Sum.inl b) (Sum.inl c)
                    (nodePos (StackNode.root : StackNode (.node t0 t1 t2)))) := by
                simp [memTriple, faceVertsAt, nodePos]
              change (memTriple (Sum.inr (StackNode.child1 u1)) _ ∨
                memTriple (Sum.inr StackNode.root) _) ↔
                  memTriple (Sum.inl (Sum.inl none)) _
              simpa [eAll, h2] using h1
            · change memTriple (Sum.inl v) _ ↔ memTriple (Sum.inl (Sum.inl (some v))) _
              exact (hm1 u1 (Sum.inl (Sum.inl (some v)))).symm
            · have h1 := hm1 u1 (Sum.inl (Sum.inr v0))
              have h2 : ¬ memTriple (Sum.inr (StackNode.child1 u1))
                  (faceVertsAt Sum.inr (Sum.inl a) (Sum.inl b) (Sum.inl c)
                    (nodePos (StackNode.child0 v0))) :=
                hnot_mem _ _ _ _ _ (by simp) (by simp) (by simp) (fun _ ↦ by simp) v0
              change (memTriple (Sum.inr (StackNode.child1 u1)) _ ∨
                memTriple (Sum.inr (StackNode.child0 v0)) _) ↔ memTriple (Sum.inl (Sum.inr v0)) _
              simpa [eAll, h2] using h1.symm
            · change (memTriple (Sum.inr (StackNode.child1 u1)) _ ∨
                memTriple (Sum.inr (StackNode.child1 v1)) _) ↔
                (memTriple (Sum.inr u1) _ ∨ memTriple (Sum.inr v1) _)
              exact (or_congr (hm1 v1 (Sum.inr u1)) (hm1 u1 (Sum.inr v1))).symm
            · have h1 := hm2 v2 (Sum.inl (Sum.inr u1))
              have h2 : ¬ memTriple (Sum.inr (StackNode.child2 v2))
                  (faceVertsAt Sum.inr (Sum.inl a) (Sum.inl b) (Sum.inl c)
                    (nodePos (StackNode.child1 u1))) :=
                hnot_mem _ _ _ _ _ (by simp) (by simp) (by simp) (fun _ ↦ by simp) u1
              change (memTriple (Sum.inr (StackNode.child1 u1)) _ ∨
                memTriple (Sum.inr (StackNode.child2 v2)) _) ↔ memTriple (Sum.inl (Sum.inr u1)) _
              simpa [eAll, h2] using h1.symm
            · have h1 := (hm2 u2 (Sum.inl (Sum.inl (Sum.inl none)))).symm
              have h2 : ¬ memTriple (Sum.inr (StackNode.child2 u2))
                  (faceVertsAt Sum.inr (Sum.inl a) (Sum.inl b) (Sum.inl c)
                    (nodePos (StackNode.root : StackNode (.node t0 t1 t2)))) := by
                simp [memTriple, faceVertsAt, nodePos]
              change (memTriple (Sum.inr (StackNode.child2 u2)) _ ∨
                memTriple (Sum.inr StackNode.root) _) ↔
                  memTriple (Sum.inl (Sum.inl (Sum.inl none))) _
              simpa [eAll, h2] using h1
            · change memTriple (Sum.inl v) _ ↔
                memTriple (Sum.inl (Sum.inl (Sum.inl (some v)))) _
              exact (hm2 u2 (Sum.inl (Sum.inl (Sum.inl (some v))))).symm
            · have h1 := hm2 u2 (Sum.inl (Sum.inl (Sum.inr v0)))
              have h2 : ¬ memTriple (Sum.inr (StackNode.child2 u2))
                  (faceVertsAt Sum.inr (Sum.inl a) (Sum.inl b) (Sum.inl c)
                    (nodePos (StackNode.child0 v0))) :=
                hnot_mem _ _ _ _ _ (by simp) (by simp) (by simp) (fun _ ↦ by simp) v0
              change (memTriple (Sum.inr (StackNode.child2 u2)) _ ∨
                memTriple (Sum.inr (StackNode.child0 v0)) _) ↔
                  memTriple (Sum.inl (Sum.inl (Sum.inr v0))) _
              simpa [eAll, h2] using h1.symm
            · have h1 := hm2 u2 (Sum.inl (Sum.inr v1))
              have h2 : ¬ memTriple (Sum.inr (StackNode.child2 u2))
                  (faceVertsAt Sum.inr (Sum.inl a) (Sum.inl b) (Sum.inl c)
                    (nodePos (StackNode.child1 v1))) :=
                hnot_mem _ _ _ _ _ (by simp) (by simp) (by simp) (fun _ ↦ by simp) v1
              change (memTriple (Sum.inr (StackNode.child2 u2)) _ ∨
                memTriple (Sum.inr (StackNode.child1 v1)) _) ↔ memTriple (Sum.inl (Sum.inr v1)) _
              simpa [eAll, h2] using h1.symm
            · change (memTriple (Sum.inr (StackNode.child2 u2)) _ ∨
                memTriple (Sum.inr (StackNode.child2 v2)) _) ↔
                (memTriple (Sum.inr u2) _ ∨ memTriple (Sum.inr v2) _)
              exact (or_congr (hm2 v2 (Sum.inr u2)) (hm2 u2 (Sum.inr v2))).symm }
      refine ⟨(fun tr ↦ (eIso tr.1, eIso tr.2.1, eIso tr.2.2)) '' F3, h3.iso eIso, ?_⟩
      intro tr htr
      have h0_mem : (some tr.1, some tr.2.1, some tr.2.2) ∈ F0 \ {(none, some a, some b)} :=
        ⟨Or.inl ⟨tr, htr, rfl⟩, fun h ↦ Option.some_ne_none _ (congrArg Prod.fst h)⟩
      have h1_mem : (Sum.inl (some tr.1), Sum.inl (some tr.2.1), Sum.inl (some tr.2.2)) ∈
          F1 \ {(Sum.inl none, Sum.inl (some b), Sum.inl (some c))} :=
        ⟨hF1_keep _ h0_mem, fun h ↦ Option.some_ne_none _ (Sum.inl.inj (congrArg Prod.fst h))⟩
      have h2_mem : (Sum.inl (Sum.inl (some tr.1)), Sum.inl (Sum.inl (some tr.2.1)),
          Sum.inl (Sum.inl (some tr.2.2))) ∈
          F2 \ {(Sum.inl (Sum.inl none), Sum.inl (Sum.inl (some c)),
            Sum.inl (Sum.inl (some a)))} :=
        ⟨hF2_keep _ h1_mem, fun h ↦
          Option.some_ne_none _ (Sum.inl.inj (Sum.inl.inj (congrArg Prod.fst h)))⟩
      have h3_mem : (Sum.inl (Sum.inl (Sum.inl (some tr.1))),
          Sum.inl (Sum.inl (Sum.inl (some tr.2.1))),
          Sum.inl (Sum.inl (Sum.inl (some tr.2.2)))) ∈ F3 := by
        refine ⟨_, hF3r_keep _ h2_mem, ?_⟩
        simp only [e3, rotOnceIso_inl]
      exact ⟨_, h3_mem, rfl⟩

/-- Every `stackGraph T` is a maximal planar `3`-tree (`SimpleGraph.IsMaximalPlanarThreeTree`). -/
theorem stackGraph_isMaximalPlanarThreeTree (T : StackTree) :
    (stackGraph T).IsMaximalPlanarThreeTree := by
  have hbase : IsStackedTriangulationState.{0} (⊤ : SimpleGraph (ULift.{0} (Fin 3)))
      {(⟨(0 : Fin 3)⟩, ⟨(1 : Fin 3)⟩, ⟨(2 : Fin 3)⟩)} := .base
  obtain ⟨F', hF', _⟩ :=
    isStackedTriangulationState_expandGraph_aux (treeSize T) T le_rfl hbase (Set.mem_singleton _)
  let e : expandGraph (⊤ : SimpleGraph (ULift.{0} (Fin 3))) ⟨0⟩ ⟨1⟩ ⟨2⟩ T ≃g stackGraph T :=
    { toEquiv := Equiv.sumCongr Equiv.ulift (Equiv.refl (StackNode T))
      map_rel_iff' := fun {u v} ↦ by
        have hm : ∀ x : StackNode T,
            faceVertsAt (Equiv.sumCongr Equiv.ulift (Equiv.refl (StackNode T)) ∘ Sum.inr)
              (Sum.inl 0) (Sum.inl 1) (Sum.inl 2) (nodePos x) =
            let tr := faceVertsAt Sum.inr (Sum.inl (ULift.up (0 : Fin 3)))
              (Sum.inl (ULift.up 1)) (Sum.inl (ULift.up 2)) (nodePos x)
            (Equiv.sumCongr Equiv.ulift (Equiv.refl _) tr.1,
             Equiv.sumCongr Equiv.ulift (Equiv.refl _) tr.2.1,
             Equiv.sumCongr Equiv.ulift (Equiv.refl _) tr.2.2) := fun x ↦
          faceVertsAt_map (Equiv.sumCongr Equiv.ulift (Equiv.refl _)) Sum.inr
            (Sum.inl ⟨0⟩) (Sum.inl ⟨1⟩) (Sum.inl ⟨2⟩) (nodePos x)
        have hmt : ∀ (x : StackNode T) (w : ULift.{0} (Fin 3) ⊕ StackNode T),
            memTriple w (faceVertsAt Sum.inr (Sum.inl ⟨0⟩) (Sum.inl ⟨1⟩) (Sum.inl ⟨2⟩)
              (nodePos x)) ↔
            memTriple (Equiv.sumCongr Equiv.ulift (Equiv.refl _) w) (parentTri T x) := by
          intro x w
          change memTriple w _ ↔ memTriple _ (faceVertsAt
            (Equiv.sumCongr Equiv.ulift (Equiv.refl _) ∘ Sum.inr)
            (Sum.inl 0) (Sum.inl 1) (Sum.inl 2) (nodePos x))
          rw [hm x]
          let eqv : ULift.{0} (Fin 3) ⊕ StackNode T ≃ StackVert T :=
            Equiv.sumCongr Equiv.ulift (Equiv.refl (StackNode T))
          let tr := faceVertsAt Sum.inr (Sum.inl (ULift.up (0 : Fin 3)))
            (Sum.inl (ULift.up 1)) (Sum.inl (ULift.up 2)) (nodePos x)
          change (w = tr.1 ∨ w = tr.2.1 ∨ w = tr.2.2) ↔
            (eqv w = eqv tr.1 ∨ eqv w = eqv tr.2.1 ∨ eqv w = eqv tr.2.2)
          simp only [eqv.injective.eq_iff]
        rcases u with i | x <;> rcases v with j | y
        · rcases i with ⟨i⟩; rcases j with ⟨j⟩
          change i ≠ j ↔ (ULift.up i : ULift.{0} (Fin 3)) ≠ ULift.up j
          simp
        · change memTriple (Sum.inl i.down) (parentTri T y) ↔ memTriple (Sum.inl i) _
          exact (hmt y (Sum.inl i)).symm
        · change memTriple (Sum.inl j.down) (parentTri T x) ↔ memTriple (Sum.inl j) _
          exact (hmt x (Sum.inl j)).symm
        · change (memTriple (Sum.inr x) (parentTri T y) ∨ memTriple (Sum.inr y) (parentTri T x)) ↔
            (memTriple (Sum.inr x) _ ∨ memTriple (Sum.inr y) _)
          exact (or_congr (hmt y (Sum.inr x)) (hmt x (Sum.inr y))).symm }
  exact ⟨_, hF'.iso e⟩

end StackTreeCore

/-! ### 2. Peeling Levels and Lemma `lem:parent-child` -/

section PeelingLevels

/-- Peeling level of a `StackNode` inside a face whose boundary vertices have levels
`(la, lb, lc)`. -/
@[expose]
def stackLevelAux (la lb lc : ℕ) : {t : StackTree} → StackNode t → ℕ
  | .node _ _ _, .root => min la (min lb lc) + 1
  | .node _ _ _, .child0 x => stackLevelAux la lb (min la (min lb lc) + 1) x
  | .node _ _ _, .child1 x => stackLevelAux lb lc (min la (min lb lc) + 1) x
  | .node _ _ _, .child2 x => stackLevelAux lc la (min la (min lb lc) + 1) x

theorem stackLevelAux_root {t0 t1 t2 : StackTree} (la lb lc : ℕ) :
    stackLevelAux la lb lc (.root : StackNode (.node t0 t1 t2)) = min la (min lb lc) + 1 := rfl

theorem stackLevelAux_child0 {t0 t1 t2 : StackTree} (la lb lc : ℕ) (x : StackNode t0) :
    stackLevelAux la lb lc (.child0 x : StackNode (.node t0 t1 t2)) =
      stackLevelAux la lb (min la (min lb lc) + 1) x := rfl

theorem stackLevelAux_child1 {t0 t1 t2 : StackTree} (la lb lc : ℕ) (x : StackNode t1) :
    stackLevelAux la lb lc (.child1 x : StackNode (.node t0 t1 t2)) =
      stackLevelAux lb lc (min la (min lb lc) + 1) x := rfl

theorem stackLevelAux_child2 {t0 t1 t2 : StackTree} (la lb lc : ℕ) (x : StackNode t2) :
    stackLevelAux la lb lc (.child2 x : StackNode (.node t0 t1 t2)) =
      stackLevelAux lc la (min la (min lb lc) + 1) x := rfl

/-- Peeling level of a vertex in `stackGraph T` from the outer triangle `Set.range Sum.inl`. -/
@[expose]
def stackLevel (T : StackTree) : StackVert T → ℕ
  | Sum.inl _ => 0
  | Sum.inr x => stackLevelAux 0 0 0 x

theorem stackLevel_inl (T : StackTree) (i : Fin 3) : stackLevel T (Sum.inl i) = 0 := rfl

theorem stackLevel_inr (T : StackTree) (x : StackNode T) :
    stackLevel T (Sum.inr x) = stackLevelAux 0 0 0 x := rfl

private lemma stackLevelAux_spec {T : StackTree} {t : StackTree}
    (embed : StackNode t → StackVert T) (a b c : StackVert T)
    (la lb lc : ℕ)
    (ha : stackLevel T a = la) (hb : stackLevel T b = lb) (hc : stackLevel T c = lc)
    (hdiff : max la (max lb lc) ≤ min la (min lb lc) + 1)
    (hembed : ∀ x : StackNode t, stackLevel T (embed x) = stackLevelAux la lb lc x) :
    ∀ x : StackNode t,
      let tr := faceVertsAt embed a b c (nodePos x)
      let lv := stackLevel T (embed x)
      stackLevel T tr.1 ≤ lv ∧ stackLevel T tr.2.1 ≤ lv ∧ stackLevel T tr.2.2 ≤ lv ∧
      lv = min (stackLevel T tr.1) (min (stackLevel T tr.2.1) (stackLevel T tr.2.2)) + 1 ∧
      max (stackLevel T tr.1) (max (stackLevel T tr.2.1) (stackLevel T tr.2.2)) ≤ lv := by
  induction t generalizing a b c la lb lc with
  | leaf => intro x; exact nomatch x
  | node t0 t1 t2 ih0 ih1 ih2 =>
    intro x
    set m := min la (min lb lc)
    have hroot : stackLevel T (embed .root) = m + 1 := by
      simpa [stackLevelAux, m] using hembed .root
    have hla : la ≤ m + 1 := by omega
    have hlb : lb ≤ m + 1 := by omega
    have hlc : lc ≤ m + 1 := by omega
    cases x with
    | root =>
      change stackLevel T a ≤ stackLevel T (embed .root) ∧
        stackLevel T b ≤ stackLevel T (embed .root) ∧
        stackLevel T c ≤ stackLevel T (embed .root) ∧
        stackLevel T (embed .root) =
          min (stackLevel T a) (min (stackLevel T b) (stackLevel T c)) + 1 ∧
        max (stackLevel T a) (max (stackLevel T b) (stackLevel T c)) ≤
          stackLevel T (embed .root)
      rw [ha, hb, hc, hroot]
      exact ⟨hla, hlb, hlc, rfl, hdiff⟩
    | child0 y =>
      exact ih0 (embed ∘ .child0) a b (embed .root) la lb (m + 1) ha hb hroot (by omega)
        (fun z ↦ by simpa [stackLevelAux, m] using hembed (.child0 z)) y
    | child1 y =>
      exact ih1 (embed ∘ .child1) b c (embed .root) lb lc (m + 1) hb hc hroot (by omega)
        (fun z ↦ by simpa [stackLevelAux, m] using hembed (.child1 z)) y
    | child2 y =>
      exact ih2 (embed ∘ .child2) c a (embed .root) lc la (m + 1) hc ha hroot (by omega)
        (fun z ↦ by simpa [stackLevelAux, m] using hembed (.child2 z)) y

/-- **Lemma `lem:parent-child` (`main.tex:503-510`) on `StackTree`**: every stacked vertex `x` has
peeling level equal to `min(level of parentTri T x) + 1`, and at least the peeling level of each of
its three parent-triangle vertices. -/
theorem stackLevel_parentTri_spec (T : StackTree) (x : StackNode T) :
    let tr := parentTri T x
    let lv := stackLevel T (Sum.inr x)
    stackLevel T tr.1 ≤ lv ∧ stackLevel T tr.2.1 ≤ lv ∧ stackLevel T tr.2.2 ≤ lv ∧
    lv = min (stackLevel T tr.1) (min (stackLevel T tr.2.1) (stackLevel T tr.2.2)) + 1 ∧
    max (stackLevel T tr.1) (max (stackLevel T tr.2.1) (stackLevel T tr.2.2)) ≤ lv :=
  stackLevelAux_spec (T := T) Sum.inr (Sum.inl 0) (Sum.inl 1) (Sum.inl 2) 0 0 0
    rfl rfl rfl (by decide) (fun _ ↦ rfl) x

/-- Every edge of `stackGraph T` changes `stackLevel` by at most `1`. -/
theorem stackLevel_le_succ_of_adj (T : StackTree) {u v : StackVert T}
    (h : (stackGraph T).Adj u v) : stackLevel T v ≤ stackLevel T u + 1 := by
  rcases u with i | x <;> rcases v with j | y
  · simp [stackLevel]
  · have hsp := stackLevel_parentTri_spec T y
    dsimp only at hsp
    rcases h with h | h | h <;> (rw [← h] at hsp; omega)
  · simp [stackLevel]
  · rcases h with hxy | hyx
    · have hsp := stackLevel_parentTri_spec T y
      dsimp only at hsp
      rcases hxy with h | h | h <;> (rw [← h] at hsp; omega)
    · have hsp := stackLevel_parentTri_spec T x
      dsimp only at hsp
      rcases hyx with h | h | h <;> (rw [← h] at hsp; omega)

/-- `stackLevel T v` equals the canonical shortest-path peeling distance
`(stackGraph T).peelingDist (Set.range Sum.inl) v`. -/
theorem stackLevel_eq_peelingDist (T : StackTree) (v : StackVert T) :
    stackLevel T v = (stackGraph T).peelingDist (Set.range Sum.inl) v := by
  have hle_dist : ∀ u : StackVert T,
      (stackGraph T).peelingDist (Set.range Sum.inl) u ≤ stackLevel T u := by
    suffices h : ∀ d : ℕ, ∀ u : StackVert T, vertDepth T u = d →
        (stackGraph T).peelingDist (Set.range Sum.inl) u ≤ stackLevel T u from
      fun u ↦ h (vertDepth T u) u rfl
    intro d
    induction d using Nat.strong_induction_on with
    | ind d ih =>
      intro u hd
      rcases u with i | x
      · rw [SimpleGraph.peelingDist_eq_zero_of_mem
          (⟨i, rfl⟩ : Sum.inl i ∈ Set.range (Sum.inl : Fin 3 → StackVert T))]
        exact Nat.zero_le _
      · have hsp := stackLevel_parentTri_spec T x
        have hreach : ∀ w : StackVert T, vertDepth T w < d →
            ∃ r ∈ Set.range (Sum.inl : Fin 3 → StackVert T), (stackGraph T).Reachable r w := by
          intro w hw
          have haux : ∀ k : ℕ, ∀ z : StackVert T, vertDepth T z ≤ k →
              ∃ r ∈ Set.range (Sum.inl : Fin 3 → StackVert T), (stackGraph T).Reachable r z := by
            intro k
            induction k with
            | zero =>
              intro z hz
              rcases z with i | y
              · exact ⟨Sum.inl i, ⟨i, rfl⟩, Reachable.refl _⟩
              · simp [vertDepth] at hz
            | succ k ihk =>
              intro z hz
              rcases z with i | y
              · exact ⟨Sum.inl i, ⟨i, rfl⟩, Reachable.refl _⟩
              · have hlt := vertDepth_lt_of_mem_parentTri T y (Or.inl rfl)
                obtain ⟨r, hr, hrz⟩ := ihk (parentTri T y).1 (by omega)
                have hadj : (stackGraph T).Adj (parentTri T y).1 (Sum.inr y) :=
                  (stackGraph_adj_of_mem_parentTri T y (Or.inl rfl)).symm
                exact ⟨r, hr, hrz.trans hadj.reachable⟩
          exact haux (vertDepth T w) w le_rfl
        have hadj1 : (stackGraph T).Adj (parentTri T x).1 (Sum.inr x) :=
          (stackGraph_adj_of_mem_parentTri T x (Or.inl rfl)).symm
        have hadj2 : (stackGraph T).Adj (parentTri T x).2.1 (Sum.inr x) :=
          (stackGraph_adj_of_mem_parentTri T x (Or.inr (Or.inl rfl))).symm
        have hadj3 : (stackGraph T).Adj (parentTri T x).2.2 (Sum.inr x) :=
          (stackGraph_adj_of_mem_parentTri T x (Or.inr (Or.inr rfl))).symm
        have hd1 : vertDepth T (parentTri T x).1 < d :=
          hd ▸ vertDepth_lt_of_mem_parentTri T x (Or.inl rfl)
        have hd2 : vertDepth T (parentTri T x).2.1 < d :=
          hd ▸ vertDepth_lt_of_mem_parentTri T x (Or.inr (Or.inl rfl))
        have hd3 : vertDepth T (parentTri T x).2.2 < d :=
          hd ▸ vertDepth_lt_of_mem_parentTri T x (Or.inr (Or.inr rfl))
        have hp1 := (peelingDist_le_succ_of_adj (hreach _ hd1) hadj1).trans
          (Nat.add_le_add_right (ih _ hd1 _ rfl) 1)
        have hp2 := (peelingDist_le_succ_of_adj (hreach _ hd2) hadj2).trans
          (Nat.add_le_add_right (ih _ hd2 _ rfl) 1)
        have hp3 := (peelingDist_le_succ_of_adj (hreach _ hd3) hadj3).trans
          (Nat.add_le_add_right (ih _ hd3 _ rfl) 1)
        omega
  have hge_dist : stackLevel T v ≤ (stackGraph T).peelingDist (Set.range Sum.inl) v := by
    rw [peelingDist_def]
    have hne : {d : ℕ | ∃ r ∈ Set.range (Sum.inl : Fin 3 → StackVert T),
        ∃ w : (stackGraph T).Walk r v, w.length = d}.Nonempty := by
      -- Reachability from `Set.range Sum.inl` by induction on `vertDepth`.
      have hreach : ∀ k : ℕ, ∀ z : StackVert T, vertDepth T z ≤ k →
          ∃ r ∈ Set.range (Sum.inl : Fin 3 → StackVert T), (stackGraph T).Reachable r z := by
        intro k; induction k with
        | zero =>
          intro z hz; rcases z with i | y
          · exact ⟨Sum.inl i, ⟨i, rfl⟩, Reachable.refl _⟩
          · simp [vertDepth] at hz
        | succ k ihk =>
          intro z hz; rcases z with i | y
          · exact ⟨Sum.inl i, ⟨i, rfl⟩, Reachable.refl _⟩
          · have hlt := vertDepth_lt_of_mem_parentTri T y (Or.inl rfl)
            obtain ⟨r, hr, hrz⟩ := ihk (parentTri T y).1 (by omega)
            have hadj : (stackGraph T).Adj (parentTri T y).1 (Sum.inr y) :=
              (stackGraph_adj_of_mem_parentTri T y (Or.inl rfl)).symm
            exact ⟨r, hr, hrz.trans hadj.reachable⟩
      obtain ⟨r, hr, ⟨w⟩⟩ := hreach (vertDepth T v) v le_rfl
      exact ⟨w.length, r, hr, w, rfl⟩
    refine le_csInf hne ?_
    rintro d ⟨r, ⟨i, rfl⟩, w, rfl⟩
    suffices hwalk : ∀ {a b : StackVert T} (q : (stackGraph T).Walk a b),
        stackLevel T b ≤ stackLevel T a + q.length by
      simpa [stackLevel] using hwalk w
    intro a b q
    induction q with
    | nil => simp
    | @cons a b c hab _ ih =>
      have h1 := stackLevel_le_succ_of_adj T hab
      simp only [Walk.length_cons]
      omega
  exact le_antisymm hge_dist (hle_dist v)

/-- **Lemma `lem:parent-child` (`main.tex:503-510`)**: in the peeling-into-levels decomposition of
`stackGraph T` from the outer triangle `Set.range Sum.inl`, every interior vertex `Sum.inr x` has
peeling level greater than or equal to each of its three parent-triangle vertices. -/
theorem lemma_parent_child (T : StackTree) (x : StackNode T) {p : StackVert T}
    (hp : memTriple p (parentTri T x)) :
    (stackGraph T).peelingDist (Set.range Sum.inl) p ≤
      (stackGraph T).peelingDist (Set.range Sum.inl) (Sum.inr x) := by
  rw [← stackLevel_eq_peelingDist, ← stackLevel_eq_peelingDist]
  have hsp := stackLevel_parentTri_spec T x
  rcases hp with rfl | rfl | rfl
  · exact hsp.1
  · exact hsp.2.1
  · exact hsp.2.2.1

end PeelingLevels


end Papers.arxiv_2106_08003

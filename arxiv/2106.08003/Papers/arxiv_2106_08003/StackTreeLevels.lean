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

public import Papers.arxiv_2106_08003.StackTree

import Mathlib.Data.List.Nodup

/-!
# Peeling-Level Components and Child Faces in `StackTree`

This module defines the Type-1, Type-2, and Type-3 counterclockwise vertex traversals
(`type1Verts`, `type2Verts`, `type3Verts`) and child-face lists (`type1ChildFaces`,
`type2ChildFaces`, `type3ChildFaces`) of a `StackTree`, and proves exact peeling-level membership,
nodup, subtree partitioning (`type3_partition`), and boundary-vertex inclusion
(`type3ChildFaces_verts_mem`).
-/

public section

namespace Papers.arxiv_2106_08003

open SimpleGraph

/-! ### 3. Type-3 / Type-2 / Type-1 Component Traversal and Noncrossing Property -/

section LevelComponents

/-- Counterclockwise outerplanar vertex list of a Type-1 face subtree (`slot0 = true` when the
lower-level vertex sits in slot `0` of `(x, u, v)`; `slot0 = false` when it sits in slot `1` of
`(v, x, u)`). -/
@[expose]
def type1Verts (slot0 : Bool) : (t : StackTree) → List (StackNode t)
  | .leaf => []
  | .node t0 t1 t2 =>
    if slot0 then
      (type1Verts false t2).map .child2 ++ [.root] ++ (type1Verts true t0).map .child0
    else
      (type1Verts false t0).map .child0 ++ [.root] ++ (type1Verts true t1).map .child1

theorem type1Verts_leaf (slot0 : Bool) : type1Verts slot0 .leaf = [] := rfl

theorem type1Verts_node_true (t0 t1 t2 : StackTree) :
    type1Verts true (.node t0 t1 t2) =
      (type1Verts false t2).map .child2 ++ [.root] ++ (type1Verts true t0).map .child0 := rfl

theorem type1Verts_node_false (t0 t1 t2 : StackTree) :
    type1Verts false (.node t0 t1 t2) =
      (type1Verts false t0).map .child0 ++ [.root] ++ (type1Verts true t1).map .child1 := rfl

/-- Counterclockwise outerplanar vertex list of a Type-2 face subtree `(a, b, u)` where `u` lies at
the next peeling level in slot `2`. -/
@[expose]
def type2Verts : (t : StackTree) → List (StackNode t)
  | .leaf => []
  | .node t0 t1 t2 =>
    (type1Verts false t2).map .child2 ++ [.root] ++
      (type2Verts t0).map .child0 ++ (type1Verts true t1).map .child1

theorem type2Verts_leaf : type2Verts .leaf = [] := rfl

theorem type2Verts_node (t0 t1 t2 : StackTree) :
    type2Verts (.node t0 t1 t2) =
      (type1Verts false t2).map .child2 ++ [.root] ++
        (type2Verts t0).map .child0 ++ (type1Verts true t1).map .child1 := rfl

/-- Counterclockwise outerplanar vertex list of the next-level component inside a Type-3 face
`(a, b, c)` (all three boundary vertices at the same peeling level `j`). -/
@[expose]
def type3Verts : (t : StackTree) → List (StackNode t)
  | .leaf => []
  | .node t0 t1 t2 =>
    [.root] ++ (type2Verts t0).map .child0 ++
      (type2Verts t1).map .child1 ++ (type2Verts t2).map .child2

theorem type3Verts_leaf : type3Verts .leaf = [] := rfl

theorem type3Verts_node (t0 t1 t2 : StackTree) :
    type3Verts (.node t0 t1 t2) =
      [.root] ++ (type2Verts t0).map .child0 ++
        (type2Verts t1).map .child1 ++ (type2Verts t2).map .child2 := rfl

/-- List of all Type-3 child face positions at level `j + 1` inside a Type-1 face subtree. -/
@[expose]
def type1ChildFaces (slot0 : Bool) : (t : StackTree) → List (FacePos t)
  | .leaf => []
  | .node t0 t1 t2 =>
    if slot0 then
      (type1ChildFaces false t2).map .go2 ++ [.go1 .here] ++ (type1ChildFaces true t0).map .go0
    else
      (type1ChildFaces false t0).map .go0 ++ [.go2 .here] ++ (type1ChildFaces true t1).map .go1

theorem type1ChildFaces_leaf (slot0 : Bool) : type1ChildFaces slot0 .leaf = [] := rfl

theorem type1ChildFaces_node_true (t0 t1 t2 : StackTree) :
    type1ChildFaces true (.node t0 t1 t2) =
      (type1ChildFaces false t2).map .go2 ++ [.go1 .here] ++
        (type1ChildFaces true t0).map .go0 := rfl

theorem type1ChildFaces_node_false (t0 t1 t2 : StackTree) :
    type1ChildFaces false (.node t0 t1 t2) =
      (type1ChildFaces false t0).map .go0 ++ [.go2 .here] ++
        (type1ChildFaces true t1).map .go1 := rfl

/-- List of all Type-3 child face positions at level `j + 1` inside a Type-2 face subtree. -/
@[expose]
def type2ChildFaces : (t : StackTree) → List (FacePos t)
  | .leaf => []
  | .node t0 t1 t2 =>
    (type1ChildFaces false t2).map .go2 ++ (type2ChildFaces t0).map .go0 ++
      (type1ChildFaces true t1).map .go1

theorem type2ChildFaces_leaf : type2ChildFaces .leaf = [] := rfl

theorem type2ChildFaces_node (t0 t1 t2 : StackTree) :
    type2ChildFaces (.node t0 t1 t2) =
      (type1ChildFaces false t2).map .go2 ++ (type2ChildFaces t0).map .go0 ++
        (type1ChildFaces true t1).map .go1 := rfl

/-- List of all Type-3 child face positions at level `j + 1` inside a Type-3 face subtree. -/
@[expose]
def type3ChildFaces : (t : StackTree) → List (FacePos t)
  | .leaf => []
  | .node t0 t1 t2 =>
    (type2ChildFaces t0).map .go0 ++ (type2ChildFaces t1).map .go1 ++
      (type2ChildFaces t2).map .go2

theorem type3ChildFaces_leaf : type3ChildFaces .leaf = [] := rfl

theorem type3ChildFaces_node (t0 t1 t2 : StackTree) :
    type3ChildFaces (.node t0 t1 t2) =
      (type2ChildFaces t0).map .go0 ++ (type2ChildFaces t1).map .go1 ++
        (type2ChildFaces t2).map .go2 := rfl

theorem nodup_type1Verts : ∀ (slot0 : Bool) (t : StackTree), (type1Verts slot0 t).Nodup
  | _, .leaf => List.nodup_nil
  | true, .node t0 t1 t2 => by
    have h2 : ((type1Verts false t2).map (@StackNode.child2 t0 t1 t2)).Nodup :=
      (nodup_type1Verts false t2).map fun _ _ h ↦ by cases h; rfl
    have h0 : ((type1Verts true t0).map (@StackNode.child0 t0 t1 t2)).Nodup :=
      (nodup_type1Verts true t0).map fun _ _ h ↦ by cases h; rfl
    simp only [type1Verts, ↓reduceIte, List.nodup_append, List.mem_append, List.mem_map,
      List.mem_singleton]
    refine ⟨⟨h2, List.nodup_singleton _, ?_⟩, h0, ?_⟩
    · rintro _ ⟨_, _, rfl⟩ _ rfl h; cases h
    · rintro _ (⟨_, _, rfl⟩ | rfl) _ ⟨_, _, rfl⟩ h <;> cases h
  | false, .node t0 t1 t2 => by
    have h0 : ((type1Verts false t0).map (@StackNode.child0 t0 t1 t2)).Nodup :=
      (nodup_type1Verts false t0).map fun _ _ h ↦ by cases h; rfl
    have h1 : ((type1Verts true t1).map (@StackNode.child1 t0 t1 t2)).Nodup :=
      (nodup_type1Verts true t1).map fun _ _ h ↦ by cases h; rfl
    simp only [type1Verts, Bool.false_eq_true, ↓reduceIte, List.nodup_append, List.mem_append,
      List.mem_map, List.mem_singleton]
    refine ⟨⟨h0, List.nodup_singleton _, ?_⟩, h1, ?_⟩
    · rintro _ ⟨_, _, rfl⟩ _ rfl h; cases h
    · rintro _ (⟨_, _, rfl⟩ | rfl) _ ⟨_, _, rfl⟩ h <;> cases h

theorem nodup_type2Verts : ∀ (t : StackTree), (type2Verts t).Nodup
  | .leaf => List.nodup_nil
  | .node t0 t1 t2 => by
    have h2 : ((type1Verts false t2).map (@StackNode.child2 t0 t1 t2)).Nodup :=
      (nodup_type1Verts false t2).map fun _ _ h ↦ by cases h; rfl
    have h0 : ((type2Verts t0).map (@StackNode.child0 t0 t1 t2)).Nodup :=
      (nodup_type2Verts t0).map fun _ _ h ↦ by cases h; rfl
    have h1 : ((type1Verts true t1).map (@StackNode.child1 t0 t1 t2)).Nodup :=
      (nodup_type1Verts true t1).map fun _ _ h ↦ by cases h; rfl
    simp only [type2Verts, List.nodup_append, List.mem_append, List.mem_map, List.mem_singleton]
    refine ⟨⟨⟨h2, List.nodup_singleton _, ?_⟩, h0, ?_⟩, h1, ?_⟩
    · rintro _ ⟨_, _, rfl⟩ _ rfl h; cases h
    · rintro _ (⟨_, _, rfl⟩ | rfl) _ ⟨_, _, rfl⟩ h <;> cases h
    · rintro _ ((⟨_, _, rfl⟩ | rfl) | ⟨_, _, rfl⟩) _ ⟨_, _, rfl⟩ h <;> cases h

theorem nodup_type3Verts : ∀ (t : StackTree), (type3Verts t).Nodup
  | .leaf => List.nodup_nil
  | .node t0 t1 t2 => by
    have h0 : ((type2Verts t0).map (@StackNode.child0 t0 t1 t2)).Nodup :=
      (nodup_type2Verts t0).map fun _ _ h ↦ by cases h; rfl
    have h1 : ((type2Verts t1).map (@StackNode.child1 t0 t1 t2)).Nodup :=
      (nodup_type2Verts t1).map fun _ _ h ↦ by cases h; rfl
    have h2 : ((type2Verts t2).map (@StackNode.child2 t0 t1 t2)).Nodup :=
      (nodup_type2Verts t2).map fun _ _ h ↦ by cases h; rfl
    simp only [type3Verts, List.nodup_append, List.mem_append, List.mem_map, List.mem_singleton]
    refine ⟨⟨⟨List.nodup_singleton _, h0, ?_⟩, h1, ?_⟩, h2, ?_⟩
    · rintro _ rfl _ ⟨_, _, rfl⟩ h; cases h
    · rintro _ (rfl | ⟨_, _, rfl⟩) _ ⟨_, _, rfl⟩ h <;> cases h
    · rintro _ ((rfl | ⟨_, _, rfl⟩) | ⟨_, _, rfl⟩) _ ⟨_, _, rfl⟩ h <;> cases h

theorem nodup_type1ChildFaces : ∀ (slot0 : Bool) (t : StackTree), (type1ChildFaces slot0 t).Nodup
  | _, .leaf => List.nodup_nil
  | true, .node t0 t1 t2 => by
    have h2 : ((type1ChildFaces false t2).map (@FacePos.go2 t0 t1 t2)).Nodup :=
      (nodup_type1ChildFaces false t2).map fun _ _ h ↦ by cases h; rfl
    have h0 : ((type1ChildFaces true t0).map (@FacePos.go0 t0 t1 t2)).Nodup :=
      (nodup_type1ChildFaces true t0).map fun _ _ h ↦ by cases h; rfl
    simp only [type1ChildFaces, ↓reduceIte, List.nodup_append, List.mem_append, List.mem_map,
      List.mem_singleton]
    refine ⟨⟨h2, List.nodup_singleton _, ?_⟩, h0, ?_⟩
    · rintro _ ⟨_, _, rfl⟩ _ rfl h; cases h
    · rintro _ (⟨_, _, rfl⟩ | rfl) _ ⟨_, _, rfl⟩ h <;> cases h
  | false, .node t0 t1 t2 => by
    have h0 : ((type1ChildFaces false t0).map (@FacePos.go0 t0 t1 t2)).Nodup :=
      (nodup_type1ChildFaces false t0).map fun _ _ h ↦ by cases h; rfl
    have h1 : ((type1ChildFaces true t1).map (@FacePos.go1 t0 t1 t2)).Nodup :=
      (nodup_type1ChildFaces true t1).map fun _ _ h ↦ by cases h; rfl
    simp only [type1ChildFaces, Bool.false_eq_true, ↓reduceIte, List.nodup_append, List.mem_append,
      List.mem_map, List.mem_singleton]
    refine ⟨⟨h0, List.nodup_singleton _, ?_⟩, h1, ?_⟩
    · rintro _ ⟨_, _, rfl⟩ _ rfl h; cases h
    · rintro _ (⟨_, _, rfl⟩ | rfl) _ ⟨_, _, rfl⟩ h <;> cases h

theorem nodup_type2ChildFaces : ∀ (t : StackTree), (type2ChildFaces t).Nodup
  | .leaf => List.nodup_nil
  | .node t0 t1 t2 => by
    have h2 : ((type1ChildFaces false t2).map (@FacePos.go2 t0 t1 t2)).Nodup :=
      (nodup_type1ChildFaces false t2).map fun _ _ h ↦ by cases h; rfl
    have h0 : ((type2ChildFaces t0).map (@FacePos.go0 t0 t1 t2)).Nodup :=
      (nodup_type2ChildFaces t0).map fun _ _ h ↦ by cases h; rfl
    have h1 : ((type1ChildFaces true t1).map (@FacePos.go1 t0 t1 t2)).Nodup :=
      (nodup_type1ChildFaces true t1).map fun _ _ h ↦ by cases h; rfl
    simp only [type2ChildFaces, List.nodup_append, List.mem_append, List.mem_map]
    refine ⟨⟨h2, h0, ?_⟩, h1, ?_⟩
    · rintro _ ⟨_, _, rfl⟩ _ ⟨_, _, rfl⟩ h; cases h
    · rintro _ (⟨_, _, rfl⟩ | ⟨_, _, rfl⟩) _ ⟨_, _, rfl⟩ h <;> cases h

theorem nodup_type3ChildFaces : ∀ (t : StackTree), (type3ChildFaces t).Nodup
  | .leaf => List.nodup_nil
  | .node t0 t1 t2 => by
    have h0 : ((type2ChildFaces t0).map (@FacePos.go0 t0 t1 t2)).Nodup :=
      (nodup_type2ChildFaces t0).map fun _ _ h ↦ by cases h; rfl
    have h1 : ((type2ChildFaces t1).map (@FacePos.go1 t0 t1 t2)).Nodup :=
      (nodup_type2ChildFaces t1).map fun _ _ h ↦ by cases h; rfl
    have h2 : ((type2ChildFaces t2).map (@FacePos.go2 t0 t1 t2)).Nodup :=
      (nodup_type2ChildFaces t2).map fun _ _ h ↦ by cases h; rfl
    simp only [type3ChildFaces, List.nodup_append, List.mem_append, List.mem_map]
    refine ⟨⟨h0, h1, ?_⟩, h2, ?_⟩
    · rintro _ ⟨_, _, rfl⟩ _ ⟨_, _, rfl⟩ h; cases h
    · rintro _ (⟨_, _, rfl⟩ | ⟨_, _, rfl⟩) _ ⟨_, _, rfl⟩ h <;> cases h

/-- Exact level characterization for `type1Verts`: every vertex in `t` has level `j + 1` iff it
lies in `type1Verts slot0 t` (when the face boundary has level `(j, j + 1, j + 1)` or
`(j + 1, j, j + 1)`). -/
theorem mem_type1Verts_iff_stackLevelAux (slot0 : Bool) (j : ℕ) :
    ∀ (t : StackTree) (x : StackNode t),
      x ∈ type1Verts slot0 t ↔
        (if slot0 then stackLevelAux j (j + 1) (j + 1) x
         else stackLevelAux (j + 1) j (j + 1) x) = j + 1 := by
  intro t
  induction t generalizing slot0 with
  | leaf => intro x; exact nomatch x
  | node t0 t1 t2 ih0 ih1 ih2 =>
    intro x
    cases slot0
    · -- `slot0 = false`: boundary levels `(j + 1, j, j + 1)`, `min = j`, root level `j + 1`.
      have hmin : min (j + 1) (min j (j + 1)) + 1 = j + 1 := by omega
      cases x with
      | root => simp only [type1Verts, Bool.false_eq_true, ↓reduceIte, List.mem_append,
          List.mem_singleton, true_or, or_true, stackLevelAux_root, hmin]
      | child0 y =>
        simp only [type1Verts, Bool.false_eq_true, ↓reduceIte, List.mem_append, List.mem_map,
          List.mem_singleton, stackLevelAux_child0, hmin]
        have h := ih0 false y
        simp only [Bool.false_eq_true, ↓reduceIte] at h
        constructor
        · rintro ((⟨w, hw, heq⟩ | hne) | ⟨w, _, heq⟩)
          · cases heq; exact h.mp hw
          · cases hne
          · cases heq
        · intro hy; exact Or.inl (Or.inl ⟨y, h.mpr hy, rfl⟩)
      | child1 y =>
        simp only [type1Verts, Bool.false_eq_true, ↓reduceIte, List.mem_append, List.mem_map,
          List.mem_singleton, stackLevelAux_child1, hmin]
        have h := ih1 true y
        simp only [↓reduceIte] at h
        constructor
        · rintro ((⟨w, _, heq⟩ | hne) | ⟨w, hw, heq⟩)
          · cases heq
          · cases hne
          · cases heq; exact h.mp hw
        · intro hy; exact Or.inr ⟨y, h.mpr hy, rfl⟩
      | child2 y =>
        -- Child 2 has boundary `(j + 1, j + 1, j + 1)`, so all nodes in `t2` have level ≥ j + 2.
        have hge : ∀ {s : StackTree} (la lb lc : ℕ), j + 1 ≤ la → j + 1 ≤ lb → j + 1 ≤ lc →
            ∀ z : StackNode s, j + 2 ≤ stackLevelAux la lb lc z := by
          intro s; induction s with
          | leaf => intro _ _ _ _ _ _ z; exact nomatch z
          | node a b c ia ib ic =>
            intro la lb lc ha hb hc z
            cases z with
            | root => rw [stackLevelAux_root]; omega
            | child0 w => exact ia la lb _ ha hb (by omega) w
            | child1 w => exact ib lb lc _ hb hc (by omega) w
            | child2 w => exact ic lc la _ hc ha (by omega) w
        have h2 := hge (j + 1) (j + 1) (j + 1) le_rfl le_rfl le_rfl y
        simp only [type1Verts, Bool.false_eq_true, ↓reduceIte, List.mem_append, List.mem_map,
          List.mem_singleton, stackLevelAux_child2, hmin]
        constructor
        · rintro ((⟨_, _, h⟩ | h) | ⟨_, _, h⟩) <;> cases h
        · intro hy; omega
    · -- `slot0 = true`: boundary levels `(j, j + 1, j + 1)`, `min = j`, root level `j + 1`.
      have hmin : min j (min (j + 1) (j + 1)) + 1 = j + 1 := by omega
      cases x with
      | root => simp only [type1Verts, ↓reduceIte, List.mem_append, List.mem_singleton, true_or,
          or_true, stackLevelAux_root, hmin]
      | child0 y =>
        simp only [type1Verts, ↓reduceIte, List.mem_append, List.mem_map, List.mem_singleton,
          stackLevelAux_child0, hmin]
        have h := ih0 true y
        simp only [↓reduceIte] at h
        constructor
        · rintro ((⟨_, _, heq⟩ | hne) | ⟨w, hw, heq⟩)
          · cases heq
          · cases hne
          · cases heq; exact h.mp hw
        · intro hy; exact Or.inr ⟨y, h.mpr hy, rfl⟩
      | child1 y =>
        have hge : ∀ {s : StackTree} (la lb lc : ℕ), j + 1 ≤ la → j + 1 ≤ lb → j + 1 ≤ lc →
            ∀ z : StackNode s, j + 2 ≤ stackLevelAux la lb lc z := by
          intro s; induction s with
          | leaf => intro _ _ _ _ _ _ z; exact nomatch z
          | node a b c ia ib ic =>
            intro la lb lc ha hb hc z
            cases z with
            | root => rw [stackLevelAux_root]; omega
            | child0 w => exact ia la lb _ ha hb (by omega) w
            | child1 w => exact ib lb lc _ hb hc (by omega) w
            | child2 w => exact ic lc la _ hc ha (by omega) w
        have h2 := hge (j + 1) (j + 1) (j + 1) le_rfl le_rfl le_rfl y
        simp only [type1Verts, ↓reduceIte, List.mem_append, List.mem_map, List.mem_singleton,
          stackLevelAux_child1, hmin]
        constructor
        · rintro ((⟨_, _, h⟩ | h) | ⟨_, _, h⟩) <;> cases h
        · intro hy; omega
      | child2 y =>
        simp only [type1Verts, ↓reduceIte, List.mem_append, List.mem_map, List.mem_singleton,
          stackLevelAux_child2, hmin]
        have h := ih2 false y
        simp only [Bool.false_eq_true, ↓reduceIte] at h
        constructor
        · rintro ((⟨w, hw, heq⟩ | hne) | ⟨_, _, heq⟩)
          · cases heq; exact h.mp hw
          · cases hne
          · cases heq
        · intro hy; exact Or.inl (Or.inl ⟨y, h.mpr hy, rfl⟩)

/-- Exact level characterization for `type2Verts`. -/
theorem mem_type2Verts_iff_stackLevelAux (j : ℕ) :
    ∀ (t : StackTree) (x : StackNode t),
      x ∈ type2Verts t ↔ stackLevelAux j j (j + 1) x = j + 1 := by
  intro t
  induction t with
  | leaf => intro x; exact nomatch x
  | node t0 t1 t2 ih0 _ _ =>
    intro x
    have hmin : min j (min j (j + 1)) + 1 = j + 1 := by omega
    cases x with
    | root => simp only [type2Verts, List.mem_append, List.mem_singleton, true_or, or_true,
        stackLevelAux_root, hmin]
    | child0 y =>
      simp only [type2Verts, List.mem_append, List.mem_map, List.mem_singleton,
        stackLevelAux_child0, hmin]
      have h := ih0 y
      constructor
      · rintro (((⟨_, _, heq⟩ | hne) | ⟨w, hw, heq⟩) | ⟨_, _, heq⟩)
        · cases heq
        · cases hne
        · cases heq; exact h.mp hw
        · cases heq
      · intro hy; exact Or.inl (Or.inr ⟨y, h.mpr hy, rfl⟩)
    | child1 y =>
      simp only [type2Verts, List.mem_append, List.mem_map, List.mem_singleton,
        stackLevelAux_child1, hmin]
      have h := mem_type1Verts_iff_stackLevelAux true j t1 y
      simp only [↓reduceIte] at h
      constructor
      · rintro (((⟨_, _, heq⟩ | hne) | ⟨_, _, heq⟩) | ⟨w, hw, heq⟩)
        · cases heq
        · cases hne
        · cases heq
        · cases heq; exact h.mp hw
      · intro hy; exact Or.inr ⟨y, h.mpr hy, rfl⟩
    | child2 y =>
      simp only [type2Verts, List.mem_append, List.mem_map, List.mem_singleton,
        stackLevelAux_child2, hmin]
      have h := mem_type1Verts_iff_stackLevelAux false j t2 y
      simp only [Bool.false_eq_true, ↓reduceIte] at h
      constructor
      · rintro (((⟨w, hw, heq⟩ | hne) | ⟨_, _, heq⟩) | ⟨_, _, heq⟩)
        · cases heq; exact h.mp hw
        · cases hne
        · cases heq
        · cases heq
      · intro hy; exact Or.inl (Or.inl (Or.inl ⟨y, h.mpr hy, rfl⟩))

/-- Exact level characterization for `type3Verts`: a node `x` inside a Type-3 face at level `j`
lies in `type3Verts t` iff `stackLevelAux j j j x = j + 1`. -/
theorem mem_type3Verts_iff_stackLevelAux (j : ℕ) :
    ∀ (t : StackTree) (x : StackNode t),
      x ∈ type3Verts t ↔ stackLevelAux j j j x = j + 1 := by
  intro t x
  cases t with
  | leaf => exact nomatch x
  | node t0 t1 t2 =>
    have hmin : min j (min j j) + 1 = j + 1 := by omega
    cases x with
    | root => simp only [type3Verts, List.mem_append, List.mem_singleton, true_or,
        stackLevelAux_root, hmin]
    | child0 y =>
      simp only [type3Verts, List.mem_append, List.mem_map, List.mem_singleton,
        stackLevelAux_child0, hmin]
      have h := mem_type2Verts_iff_stackLevelAux j t0 y
      constructor
      · rintro (((hne | ⟨w, hw, heq⟩) | ⟨_, _, heq⟩) | ⟨_, _, heq⟩)
        · cases hne
        · cases heq; exact h.mp hw
        · cases heq
        · cases heq
      · intro hy; exact Or.inl (Or.inl (Or.inr ⟨y, h.mpr hy, rfl⟩))
    | child1 y =>
      simp only [type3Verts, List.mem_append, List.mem_map, List.mem_singleton,
        stackLevelAux_child1, hmin]
      have h := mem_type2Verts_iff_stackLevelAux j t1 y
      constructor
      · rintro (((hne | ⟨_, _, heq⟩) | ⟨w, hw, heq⟩) | ⟨_, _, heq⟩)
        · cases hne
        · cases heq
        · cases heq; exact h.mp hw
        · cases heq
      · intro hy; exact Or.inl (Or.inr ⟨y, h.mpr hy, rfl⟩)
    | child2 y =>
      simp only [type3Verts, List.mem_append, List.mem_map, List.mem_singleton,
        stackLevelAux_child2, hmin]
      have h := mem_type2Verts_iff_stackLevelAux j t2 y
      constructor
      · rintro (((hne | ⟨_, _, heq⟩) | ⟨_, _, heq⟩) | ⟨w, hw, heq⟩)
        · cases hne
        · cases heq
        · cases heq
        · cases heq; exact h.mp hw
      · intro hy; exact Or.inr ⟨y, h.mpr hy, rfl⟩

/-- Every node in a Type-3 subtree `t` either lies in `type3Verts t` (level `j + 1`) or lies
strictly inside a unique child face `q ∈ type3ChildFaces t` (level `≥ j + 2`). -/
@[expose]
def inSubFace : {t : StackTree} → FacePos t → StackNode t → Prop
  | _, .here, _ => True
  | .node _ _ _, .go0 p, .child0 x => inSubFace p x
  | .node _ _ _, .go1 p, .child1 x => inSubFace p x
  | .node _ _ _, .go2 p, .child2 x => inSubFace p x
  | .node _ _ _, .go0 _, _ => False
  | .node _ _ _, .go1 _, _ => False
  | .node _ _ _, .go2 _, _ => False

/-- Decidability of `inSubFace p x`. -/
instance instDecidableInSubFace :
    ∀ {t : StackTree} (p : FacePos t) (x : StackNode t), Decidable (inSubFace p x)
  | _, .here, _ => isTrue trivial
  | .node _ _ _, .go0 p, .child0 x => instDecidableInSubFace p x
  | .node _ _ _, .go1 p, .child1 x => instDecidableInSubFace p x
  | .node _ _ _, .go2 p, .child2 x => instDecidableInSubFace p x
  | .node _ _ _, .go0 _, .root => isFalse id
  | .node _ _ _, .go0 _, .child1 _ => isFalse id
  | .node _ _ _, .go0 _, .child2 _ => isFalse id
  | .node _ _ _, .go1 _, .root => isFalse id
  | .node _ _ _, .go1 _, .child0 _ => isFalse id
  | .node _ _ _, .go1 _, .child2 _ => isFalse id
  | .node _ _ _, .go2 _, .root => isFalse id
  | .node _ _ _, .go2 _, .child0 _ => isFalse id
  | .node _ _ _, .go2 _, .child1 _ => isFalse id

/-- Extract the local `StackNode` inside `subtreeAt p` when `inSubFace p x`. -/
@[expose]
def subNodeOfIn : {t : StackTree} → (p : FacePos t) → (x : StackNode t) →
    inSubFace p x → StackNode (subtreeAt p)
  | _, .here, x, _ => x
  | .node _ _ _, .go0 p, .child0 x, h => subNodeOfIn p x h
  | .node _ _ _, .go1 p, .child1 x, h => subNodeOfIn p x h
  | .node _ _ _, .go2 p, .child2 x, h => subNodeOfIn p x h
  | .node _ _ _, .go0 _, .root, h => h.elim
  | .node _ _ _, .go0 _, .child1 _, h => h.elim
  | .node _ _ _, .go0 _, .child2 _, h => h.elim
  | .node _ _ _, .go1 _, .root, h => h.elim
  | .node _ _ _, .go1 _, .child0 _, h => h.elim
  | .node _ _ _, .go1 _, .child2 _, h => h.elim
  | .node _ _ _, .go2 _, .root, h => h.elim
  | .node _ _ _, .go2 _, .child0 _, h => h.elim
  | .node _ _ _, .go2 _, .child1 _, h => h.elim

/-- Embed a local `StackNode (subtreeAt p)` back into `StackNode t`. -/
@[expose]
def liftNodeAt : {t : StackTree} → (p : FacePos t) → StackNode (subtreeAt p) → StackNode t
  | _, .here, x => x
  | .node _ _ _, .go0 p, x => .child0 (liftNodeAt p x)
  | .node _ _ _, .go1 p, x => .child1 (liftNodeAt p x)
  | .node _ _ _, .go2 p, x => .child2 (liftNodeAt p x)

theorem liftNodeAt_here {t : StackTree} (x : StackNode t) :
    liftNodeAt (.here : FacePos t) x = x := rfl

theorem liftNodeAt_go0 {t0 t1 t2 : StackTree} (p : FacePos t0) (x : StackNode (subtreeAt p)) :
    liftNodeAt (.go0 p : FacePos (.node t0 t1 t2)) x = .child0 (liftNodeAt p x) := rfl

theorem liftNodeAt_go1 {t0 t1 t2 : StackTree} (p : FacePos t1) (x : StackNode (subtreeAt p)) :
    liftNodeAt (.go1 p : FacePos (.node t0 t1 t2)) x = .child1 (liftNodeAt p x) := rfl

theorem liftNodeAt_go2 {t0 t1 t2 : StackTree} (p : FacePos t2) (x : StackNode (subtreeAt p)) :
    liftNodeAt (.go2 p : FacePos (.node t0 t1 t2)) x = .child2 (liftNodeAt p x) := rfl

/-- Embed a local `FacePos (subtreeAt p)` back into `FacePos t`. -/
@[expose]
def liftPosAt : {t : StackTree} → (p : FacePos t) → FacePos (subtreeAt p) → FacePos t
  | _, .here, q => q
  | .node _ _ _, .go0 p, q => .go0 (liftPosAt p q)
  | .node _ _ _, .go1 p, q => .go1 (liftPosAt p q)
  | .node _ _ _, .go2 p, q => .go2 (liftPosAt p q)

theorem liftNodeAt_injective : ∀ {t : StackTree} (p : FacePos t),
    Function.Injective (liftNodeAt p)
  | _, .here, _, _, h => h
  | .node _ _ _, .go0 p, _, _, h => liftNodeAt_injective p (StackNode.child0.inj h)
  | .node _ _ _, .go1 p, _, _, h => liftNodeAt_injective p (StackNode.child1.inj h)
  | .node _ _ _, .go2 p, _, _, h => liftNodeAt_injective p (StackNode.child2.inj h)

theorem liftPosAt_injective : ∀ {t : StackTree} (p : FacePos t),
    Function.Injective (liftPosAt p)
  | _, .here, _, _, h => h
  | .node _ _ _, .go0 p, _, _, h => liftPosAt_injective p (FacePos.go0.inj h)
  | .node _ _ _, .go1 p, _, _, h => liftPosAt_injective p (FacePos.go1.inj h)
  | .node _ _ _, .go2 p, _, _, h => liftPosAt_injective p (FacePos.go2.inj h)

theorem inSubFace_liftNodeAt : ∀ {t : StackTree} (p : FacePos t) (x : StackNode (subtreeAt p)),
    inSubFace p (liftNodeAt p x)
  | _, .here, _ => trivial
  | .node _ _ _, .go0 p, x => inSubFace_liftNodeAt p x
  | .node _ _ _, .go1 p, x => inSubFace_liftNodeAt p x
  | .node _ _ _, .go2 p, x => inSubFace_liftNodeAt p x

theorem liftNodeAt_subNodeOfIn : ∀ {t : StackTree} (p : FacePos t) (x : StackNode t)
    (h : inSubFace p x), liftNodeAt p (subNodeOfIn p x h) = x
  | _, .here, _, _ => rfl
  | .node _ _ _, .go0 p, .child0 x, h => congrArg StackNode.child0 (liftNodeAt_subNodeOfIn p x h)
  | .node _ _ _, .go1 p, .child1 x, h => congrArg StackNode.child1 (liftNodeAt_subNodeOfIn p x h)
  | .node _ _ _, .go2 p, .child2 x, h => congrArg StackNode.child2 (liftNodeAt_subNodeOfIn p x h)
  | .node _ _ _, .go0 _, .root, h => h.elim
  | .node _ _ _, .go0 _, .child1 _, h => h.elim
  | .node _ _ _, .go0 _, .child2 _, h => h.elim
  | .node _ _ _, .go1 _, .root, h => h.elim
  | .node _ _ _, .go1 _, .child0 _, h => h.elim
  | .node _ _ _, .go1 _, .child2 _, h => h.elim
  | .node _ _ _, .go2 _, .root, h => h.elim
  | .node _ _ _, .go2 _, .child0 _, h => h.elim
  | .node _ _ _, .go2 _, .child1 _, h => h.elim

theorem liftPosAt_nodePos : ∀ {t : StackTree} (p : FacePos t) (x : StackNode (subtreeAt p)),
    liftPosAt p (nodePos x) = nodePos (liftNodeAt p x)
  | _, .here, _ => rfl
  | .node _ _ _, .go0 p, x => congrArg FacePos.go0 (liftPosAt_nodePos p x)
  | .node _ _ _, .go1 p, x => congrArg FacePos.go1 (liftPosAt_nodePos p x)
  | .node _ _ _, .go2 p, x => congrArg FacePos.go2 (liftPosAt_nodePos p x)

theorem faceVertsAt_liftPosAt {V : Type*} : ∀ {t : StackTree} (embed : StackNode t → V)
    (a b c : V) (p : FacePos t) (q : FacePos (subtreeAt p)),
    let tr := faceVertsAt embed a b c p
    faceVertsAt embed a b c (liftPosAt p q) =
      faceVertsAt (embed ∘ liftNodeAt p) tr.1 tr.2.1 tr.2.2 q
  | _, _, _, _, _, .here, _ => rfl
  | .node _ _ _, embed, a, b, _, .go0 p, q =>
    faceVertsAt_liftPosAt (embed ∘ .child0) a b (embed .root) p q
  | .node _ _ _, embed, _, b, c, .go1 p, q =>
    faceVertsAt_liftPosAt (embed ∘ .child1) b c (embed .root) p q
  | .node _ _ _, embed, a, _, c, .go2 p, q =>
    faceVertsAt_liftPosAt (embed ∘ .child2) c a (embed .root) p q

/-- Partition of a Type-1 subtree into level-`(j+1)` vertices and Type-3 child subtrees. -/
theorem type1_partition (slot0 : Bool) : ∀ (t : StackTree) (x : StackNode t),
    (x ∈ type1Verts slot0 t ∧ ∀ q ∈ type1ChildFaces slot0 t, ¬ inSubFace q x) ∨
    (x ∉ type1Verts slot0 t ∧ ∃! q, q ∈ type1ChildFaces slot0 t ∧ inSubFace q x) := by
  intro t
  induction t generalizing slot0 with
  | leaf => intro x; exact nomatch x
  | node t0 t1 t2 ih0 ih1 ih2 =>
    intro x
    cases slot0
    · cases x with
      | root =>
        left
        refine ⟨by simp [type1Verts], fun q hq ↦ ?_⟩
        simp only [type1ChildFaces, Bool.false_eq_true, ↓reduceIte, List.mem_append, List.mem_map,
          List.mem_singleton] at hq
        rcases hq with (⟨_, _, rfl⟩ | rfl) | ⟨_, _, rfl⟩ <;> simp [inSubFace]
      | child0 y =>
        rcases ih0 false y with ⟨hy, hno⟩ | ⟨hy, q, ⟨hqm, hqin⟩, huniq⟩
        · left
          refine ⟨by simp [type1Verts, hy], fun q hq ↦ ?_⟩
          simp only [type1ChildFaces, Bool.false_eq_true, ↓reduceIte, List.mem_append, List.mem_map,
            List.mem_singleton] at hq
          rcases hq with (⟨q', hq', rfl⟩ | rfl) | ⟨_, _, rfl⟩
          · exact hno q' hq'
          · simp [inSubFace]
          · simp [inSubFace]
        · right
          refine ⟨by simp [type1Verts, hy], .go0 q, ⟨by simp [type1ChildFaces, hqm], hqin⟩,
            fun r hr ↦ ?_⟩
          simp only [type1ChildFaces, Bool.false_eq_true, ↓reduceIte, List.mem_append, List.mem_map,
            List.mem_singleton] at hr
          rcases hr.1 with (⟨r', hr', rfl⟩ | rfl) | ⟨_, _, rfl⟩
          · exact congrArg FacePos.go0 (huniq r' ⟨hr', hr.2⟩)
          · exact hr.2.elim
          · exact hr.2.elim
      | child1 y =>
        rcases ih1 true y with ⟨hy, hno⟩ | ⟨hy, q, ⟨hqm, hqin⟩, huniq⟩
        · left
          refine ⟨by simp [type1Verts, hy], fun q hq ↦ ?_⟩
          simp only [type1ChildFaces, Bool.false_eq_true, ↓reduceIte, List.mem_append, List.mem_map,
            List.mem_singleton] at hq
          rcases hq with (⟨_, _, rfl⟩ | rfl) | ⟨q', hq', rfl⟩
          · simp [inSubFace]
          · simp [inSubFace]
          · exact hno q' hq'
        · right
          refine ⟨by simp [type1Verts, hy], .go1 q, ⟨by simp [type1ChildFaces, hqm], hqin⟩,
            fun r hr ↦ ?_⟩
          simp only [type1ChildFaces, Bool.false_eq_true, ↓reduceIte, List.mem_append, List.mem_map,
            List.mem_singleton] at hr
          rcases hr.1 with (⟨_, _, rfl⟩ | rfl) | ⟨r', hr', rfl⟩
          · exact hr.2.elim
          · exact hr.2.elim
          · exact congrArg FacePos.go1 (huniq r' ⟨hr', hr.2⟩)
      | child2 y =>
        right
        refine ⟨by simp [type1Verts], .go2 .here, ⟨by simp [type1ChildFaces], trivial⟩,
          fun r hr ↦ ?_⟩
        simp only [type1ChildFaces, Bool.false_eq_true, ↓reduceIte, List.mem_append, List.mem_map,
          List.mem_singleton] at hr
        rcases hr.1 with (⟨_, _, rfl⟩ | rfl) | ⟨_, _, rfl⟩
        · exact hr.2.elim
        · rfl
        · exact hr.2.elim
    · cases x with
      | root =>
        left
        refine ⟨by simp [type1Verts], fun q hq ↦ ?_⟩
        simp only [type1ChildFaces, ↓reduceIte, List.mem_append, List.mem_map,
          List.mem_singleton] at hq
        rcases hq with (⟨_, _, rfl⟩ | rfl) | ⟨_, _, rfl⟩ <;> simp [inSubFace]
      | child0 y =>
        rcases ih0 true y with ⟨hy, hno⟩ | ⟨hy, q, ⟨hqm, hqin⟩, huniq⟩
        · left
          refine ⟨by simp [type1Verts, hy], fun q hq ↦ ?_⟩
          simp only [type1ChildFaces, ↓reduceIte, List.mem_append, List.mem_map,
            List.mem_singleton] at hq
          rcases hq with (⟨_, _, rfl⟩ | rfl) | ⟨q', hq', rfl⟩
          · simp [inSubFace]
          · simp [inSubFace]
          · exact hno q' hq'
        · right
          refine ⟨by simp [type1Verts, hy], .go0 q, ⟨by simp [type1ChildFaces, hqm], hqin⟩,
            fun r hr ↦ ?_⟩
          simp only [type1ChildFaces, ↓reduceIte, List.mem_append, List.mem_map,
            List.mem_singleton] at hr
          rcases hr.1 with (⟨_, _, rfl⟩ | rfl) | ⟨r', hr', rfl⟩
          · exact hr.2.elim
          · exact hr.2.elim
          · exact congrArg FacePos.go0 (huniq r' ⟨hr', hr.2⟩)
      | child1 y =>
        right
        refine ⟨by simp [type1Verts], .go1 .here, ⟨by simp [type1ChildFaces], trivial⟩,
          fun r hr ↦ ?_⟩
        simp only [type1ChildFaces, ↓reduceIte, List.mem_append, List.mem_map,
          List.mem_singleton] at hr
        rcases hr.1 with (⟨_, _, rfl⟩ | rfl) | ⟨_, _, rfl⟩
        · exact hr.2.elim
        · rfl
        · exact hr.2.elim
      | child2 y =>
        rcases ih2 false y with ⟨hy, hno⟩ | ⟨hy, q, ⟨hqm, hqin⟩, huniq⟩
        · left
          refine ⟨by simp [type1Verts, hy], fun q hq ↦ ?_⟩
          simp only [type1ChildFaces, ↓reduceIte, List.mem_append, List.mem_map,
            List.mem_singleton] at hq
          rcases hq with (⟨q', hq', rfl⟩ | rfl) | ⟨_, _, rfl⟩
          · exact hno q' hq'
          · simp [inSubFace]
          · simp [inSubFace]
        · right
          refine ⟨by simp [type1Verts, hy], .go2 q, ⟨by simp [type1ChildFaces, hqm], hqin⟩,
            fun r hr ↦ ?_⟩
          simp only [type1ChildFaces, ↓reduceIte, List.mem_append, List.mem_map,
            List.mem_singleton] at hr
          rcases hr.1 with (⟨r', hr', rfl⟩ | rfl) | ⟨_, _, rfl⟩
          · exact congrArg FacePos.go2 (huniq r' ⟨hr', hr.2⟩)
          · exact hr.2.elim
          · exact hr.2.elim

/-- Partition of a Type-2 subtree into level-`(j+1)` vertices and Type-3 child subtrees. -/
theorem type2_partition : ∀ (t : StackTree) (x : StackNode t),
    (x ∈ type2Verts t ∧ ∀ q ∈ type2ChildFaces t, ¬ inSubFace q x) ∨
    (x ∉ type2Verts t ∧ ∃! q, q ∈ type2ChildFaces t ∧ inSubFace q x) := by
  intro t
  induction t with
  | leaf => intro x; exact nomatch x
  | node t0 t1 t2 ih0 _ _ =>
    intro x
    cases x with
    | root =>
      left
      refine ⟨by simp [type2Verts], fun q hq ↦ ?_⟩
      simp only [type2ChildFaces, List.mem_append, List.mem_map] at hq
      rcases hq with (⟨_, _, rfl⟩ | ⟨_, _, rfl⟩) | ⟨_, _, rfl⟩ <;> simp [inSubFace]
    | child0 y =>
      rcases ih0 y with ⟨hy, hno⟩ | ⟨hy, q, ⟨hqm, hqin⟩, huniq⟩
      · left
        refine ⟨by simp [type2Verts, hy], fun q hq ↦ ?_⟩
        simp only [type2ChildFaces, List.mem_append, List.mem_map] at hq
        rcases hq with (⟨_, _, rfl⟩ | ⟨q', hq', rfl⟩) | ⟨_, _, rfl⟩
        · simp [inSubFace]
        · exact hno q' hq'
        · simp [inSubFace]
      · right
        refine ⟨by simp [type2Verts, hy], .go0 q, ⟨by simp [type2ChildFaces, hqm], hqin⟩,
          fun r hr ↦ ?_⟩
        simp only [type2ChildFaces, List.mem_append, List.mem_map] at hr
        rcases hr.1 with (⟨_, _, rfl⟩ | ⟨r', hr', rfl⟩) | ⟨_, _, rfl⟩
        · exact hr.2.elim
        · exact congrArg FacePos.go0 (huniq r' ⟨hr', hr.2⟩)
        · exact hr.2.elim
    | child1 y =>
      rcases type1_partition true t1 y with ⟨hy, hno⟩ | ⟨hy, q, ⟨hqm, hqin⟩, huniq⟩
      · left
        refine ⟨by simp [type2Verts, hy], fun q hq ↦ ?_⟩
        simp only [type2ChildFaces, List.mem_append, List.mem_map] at hq
        rcases hq with (⟨_, _, rfl⟩ | ⟨_, _, rfl⟩) | ⟨q', hq', rfl⟩
        · simp [inSubFace]
        · simp [inSubFace]
        · exact hno q' hq'
      · right
        refine ⟨by simp [type2Verts, hy], .go1 q, ⟨by simp [type2ChildFaces, hqm], hqin⟩,
          fun r hr ↦ ?_⟩
        simp only [type2ChildFaces, List.mem_append, List.mem_map] at hr
        rcases hr.1 with (⟨_, _, rfl⟩ | ⟨_, _, rfl⟩) | ⟨r', hr', rfl⟩
        · exact hr.2.elim
        · exact hr.2.elim
        · exact congrArg FacePos.go1 (huniq r' ⟨hr', hr.2⟩)
    | child2 y =>
      rcases type1_partition false t2 y with ⟨hy, hno⟩ | ⟨hy, q, ⟨hqm, hqin⟩, huniq⟩
      · left
        refine ⟨by simp [type2Verts, hy], fun q hq ↦ ?_⟩
        simp only [type2ChildFaces, List.mem_append, List.mem_map] at hq
        rcases hq with (⟨q', hq', rfl⟩ | ⟨_, _, rfl⟩) | ⟨_, _, rfl⟩
        · exact hno q' hq'
        · simp [inSubFace]
        · simp [inSubFace]
      · right
        refine ⟨by simp [type2Verts, hy], .go2 q, ⟨by simp [type2ChildFaces, hqm], hqin⟩,
          fun r hr ↦ ?_⟩
        simp only [type2ChildFaces, List.mem_append, List.mem_map] at hr
        rcases hr.1 with (⟨r', hr', rfl⟩ | ⟨_, _, rfl⟩) | ⟨_, _, rfl⟩
        · exact congrArg FacePos.go2 (huniq r' ⟨hr', hr.2⟩)
        · exact hr.2.elim
        · exact hr.2.elim

/-- Partition of a Type-3 subtree into its next-level vertices `type3Verts t` and its Type-3 child
subtrees `type3ChildFaces t`. -/
theorem type3_partition (t : StackTree) (x : StackNode t) :
    (x ∈ type3Verts t ∧ ∀ q ∈ type3ChildFaces t, ¬ inSubFace q x) ∨
    (x ∉ type3Verts t ∧ ∃! q, q ∈ type3ChildFaces t ∧ inSubFace q x) := by
  cases t with
  | leaf => exact nomatch x
  | node t0 t1 t2 =>
    cases x with
    | root =>
      left
      refine ⟨by simp [type3Verts], fun q hq ↦ ?_⟩
      simp only [type3ChildFaces, List.mem_append, List.mem_map] at hq
      rcases hq with (⟨_, _, rfl⟩ | ⟨_, _, rfl⟩) | ⟨_, _, rfl⟩ <;> simp [inSubFace]
    | child0 y =>
      rcases type2_partition t0 y with ⟨hy, hno⟩ | ⟨hy, q, ⟨hqm, hqin⟩, huniq⟩
      · left
        refine ⟨by simp [type3Verts, hy], fun q hq ↦ ?_⟩
        simp only [type3ChildFaces, List.mem_append, List.mem_map] at hq
        rcases hq with (⟨q', hq', rfl⟩ | ⟨_, _, rfl⟩) | ⟨_, _, rfl⟩
        · exact hno q' hq'
        · simp [inSubFace]
        · simp [inSubFace]
      · right
        refine ⟨by simp [type3Verts, hy], .go0 q, ⟨by simp [type3ChildFaces, hqm], hqin⟩,
          fun r hr ↦ ?_⟩
        simp only [type3ChildFaces, List.mem_append, List.mem_map] at hr
        rcases hr.1 with (⟨r', hr', rfl⟩ | ⟨_, _, rfl⟩) | ⟨_, _, rfl⟩
        · exact congrArg FacePos.go0 (huniq r' ⟨hr', hr.2⟩)
        · exact hr.2.elim
        · exact hr.2.elim
    | child1 y =>
      rcases type2_partition t1 y with ⟨hy, hno⟩ | ⟨hy, q, ⟨hqm, hqin⟩, huniq⟩
      · left
        refine ⟨by simp [type3Verts, hy], fun q hq ↦ ?_⟩
        simp only [type3ChildFaces, List.mem_append, List.mem_map] at hq
        rcases hq with (⟨_, _, rfl⟩ | ⟨q', hq', rfl⟩) | ⟨_, _, rfl⟩
        · simp [inSubFace]
        · exact hno q' hq'
        · simp [inSubFace]
      · right
        refine ⟨by simp [type3Verts, hy], .go1 q, ⟨by simp [type3ChildFaces, hqm], hqin⟩,
          fun r hr ↦ ?_⟩
        simp only [type3ChildFaces, List.mem_append, List.mem_map] at hr
        rcases hr.1 with (⟨_, _, rfl⟩ | ⟨r', hr', rfl⟩) | ⟨_, _, rfl⟩
        · exact hr.2.elim
        · exact congrArg FacePos.go1 (huniq r' ⟨hr', hr.2⟩)
        · exact hr.2.elim
    | child2 y =>
      rcases type2_partition t2 y with ⟨hy, hno⟩ | ⟨hy, q, ⟨hqm, hqin⟩, huniq⟩
      · left
        refine ⟨by simp [type3Verts, hy], fun q hq ↦ ?_⟩
        simp only [type3ChildFaces, List.mem_append, List.mem_map] at hq
        rcases hq with (⟨_, _, rfl⟩ | ⟨_, _, rfl⟩) | ⟨q', hq', rfl⟩
        · simp [inSubFace]
        · simp [inSubFace]
        · exact hno q' hq'
      · right
        refine ⟨by simp [type3Verts, hy], .go2 q, ⟨by simp [type3ChildFaces, hqm], hqin⟩,
          fun r hr ↦ ?_⟩
        simp only [type3ChildFaces, List.mem_append, List.mem_map] at hr
        rcases hr.1 with (⟨_, _, rfl⟩ | ⟨_, _, rfl⟩) | ⟨r', hr', rfl⟩
        · exact hr.2.elim
        · exact hr.2.elim
        · exact congrArg FacePos.go2 (huniq r' ⟨hr', hr.2⟩)

/-- Every Type-3 child face `q ∈ type3ChildFaces t` has all three boundary vertices in
`type3Verts t`! -/
theorem type1ChildFaces_verts_mem {V : Type*} (slot0 : Bool) :
    ∀ (t : StackTree) (embed : StackNode t → V) (x u v : V)
      (q : FacePos t), q ∈ type1ChildFaces slot0 t →
      let tr := if slot0 then faceVertsAt embed x u v q else faceVertsAt embed v x u q
      (tr.1 = u ∨ tr.1 = v ∨ ∃ w ∈ type1Verts slot0 t, embed w = tr.1) ∧
      (tr.2.1 = u ∨ tr.2.1 = v ∨ ∃ w ∈ type1Verts slot0 t, embed w = tr.2.1) ∧
      (tr.2.2 = u ∨ tr.2.2 = v ∨ ∃ w ∈ type1Verts slot0 t, embed w = tr.2.2) := by
  intro t
  induction t generalizing slot0 with
  | leaf => intro _ _ _ _ q hq; simp [type1ChildFaces] at hq
  | node t0 t1 t2 ih0 ih1 ih2 =>
    intro embed x u v q hq
    cases slot0
    · simp only [type1ChildFaces, Bool.false_eq_true, ↓reduceIte, List.mem_append, List.mem_map,
        List.mem_singleton] at hq
      rcases hq with (⟨q0, hq0, rfl⟩ | rfl) | ⟨q1, hq1, rfl⟩
      · have h := ih0 false (embed ∘ .child0) x (embed .root) v q0 hq0
        simp only [Bool.false_eq_true, ↓reduceIte] at h ⊢
        change _ ∧ _ ∧ _
        have hlift : ∀ z : V, (z = embed .root ∨ z = v ∨
            ∃ w ∈ type1Verts false t0, embed (.child0 w) = z) →
            z = u ∨ z = v ∨ ∃ w ∈ type1Verts false (.node t0 t1 t2), embed w = z := by
          rintro z (rfl | rfl | ⟨w, hw, rfl⟩)
          · exact Or.inr (Or.inr ⟨.root, by simp [type1Verts], rfl⟩)
          · exact Or.inr (Or.inl rfl)
          · exact Or.inr (Or.inr ⟨.child0 w, by simp [type1Verts, hw], rfl⟩)
        exact ⟨hlift _ h.1, hlift _ h.2.1, hlift _ h.2.2⟩
      · exact ⟨Or.inl rfl, Or.inr (Or.inl rfl), Or.inr (Or.inr ⟨.root, by simp [type1Verts], rfl⟩)⟩
      · have h := ih1 true (embed ∘ .child1) x u (embed .root) q1 hq1
        simp only [↓reduceIte, Bool.false_eq_true] at h ⊢
        have hlift : ∀ z : V, (z = u ∨ z = embed .root ∨
            ∃ w ∈ type1Verts true t1, embed (.child1 w) = z) →
            z = u ∨ z = v ∨ ∃ w ∈ type1Verts false (.node t0 t1 t2), embed w = z := by
          rintro z (rfl | rfl | ⟨w, hw, rfl⟩)
          · exact Or.inl rfl
          · exact Or.inr (Or.inr ⟨.root, by simp [type1Verts], rfl⟩)
          · exact Or.inr (Or.inr ⟨.child1 w, by simp [type1Verts, hw], rfl⟩)
        exact ⟨hlift _ h.1, hlift _ h.2.1, hlift _ h.2.2⟩
    · simp only [type1ChildFaces, ↓reduceIte, List.mem_append, List.mem_map,
        List.mem_singleton] at hq
      rcases hq with (⟨q2, hq2, rfl⟩ | rfl) | ⟨q0, hq0, rfl⟩
      · have h := ih2 false (embed ∘ .child2) x (embed .root) v q2 hq2
        simp only [Bool.false_eq_true, ↓reduceIte] at h ⊢
        have hlift : ∀ z : V, (z = embed .root ∨ z = v ∨
            ∃ w ∈ type1Verts false t2, embed (.child2 w) = z) →
            z = u ∨ z = v ∨ ∃ w ∈ type1Verts true (.node t0 t1 t2), embed w = z := by
          rintro z (rfl | rfl | ⟨w, hw, rfl⟩)
          · exact Or.inr (Or.inr ⟨.root, by simp [type1Verts], rfl⟩)
          · exact Or.inr (Or.inl rfl)
          · exact Or.inr (Or.inr ⟨.child2 w, by simp [type1Verts, hw], rfl⟩)
        exact ⟨hlift _ h.1, hlift _ h.2.1, hlift _ h.2.2⟩
      · exact ⟨Or.inl rfl, Or.inr (Or.inl rfl), Or.inr (Or.inr ⟨.root, by simp [type1Verts], rfl⟩)⟩
      · have h := ih0 true (embed ∘ .child0) x u (embed .root) q0 hq0
        simp only [↓reduceIte] at h ⊢
        have hlift : ∀ z : V, (z = u ∨ z = embed .root ∨
            ∃ w ∈ type1Verts true t0, embed (.child0 w) = z) →
            z = u ∨ z = v ∨ ∃ w ∈ type1Verts true (.node t0 t1 t2), embed w = z := by
          rintro z (rfl | rfl | ⟨w, hw, rfl⟩)
          · exact Or.inl rfl
          · exact Or.inr (Or.inr ⟨.root, by simp [type1Verts], rfl⟩)
          · exact Or.inr (Or.inr ⟨.child0 w, by simp [type1Verts, hw], rfl⟩)
        exact ⟨hlift _ h.1, hlift _ h.2.1, hlift _ h.2.2⟩

theorem type2ChildFaces_verts_mem {V : Type*} :
    ∀ (t : StackTree) (embed : StackNode t → V) (a b u : V)
      (q : FacePos t), q ∈ type2ChildFaces t →
      let tr := faceVertsAt embed a b u q
      (tr.1 = u ∨ ∃ w ∈ type2Verts t, embed w = tr.1) ∧
      (tr.2.1 = u ∨ ∃ w ∈ type2Verts t, embed w = tr.2.1) ∧
      (tr.2.2 = u ∨ ∃ w ∈ type2Verts t, embed w = tr.2.2) := by
  intro t
  induction t with
  | leaf => intro _ _ _ _ q hq; simp [type2ChildFaces] at hq
  | node t0 t1 t2 ih0 _ _ =>
    intro embed a b u q hq
    simp only [type2ChildFaces, List.mem_append, List.mem_map] at hq
    rcases hq with (⟨q2, hq2, rfl⟩ | ⟨q0, hq0, rfl⟩) | ⟨q1, hq1, rfl⟩
    · have h := type1ChildFaces_verts_mem false t2 (embed ∘ .child2) a (embed .root) u q2 hq2
      simp only [Bool.false_eq_true, ↓reduceIte] at h
      have hlift : ∀ z : V, (z = embed .root ∨ z = u ∨
          ∃ w ∈ type1Verts false t2, embed (.child2 w) = z) →
          z = u ∨ ∃ w ∈ type2Verts (.node t0 t1 t2), embed w = z := by
        rintro z (rfl | rfl | ⟨w, hw, rfl⟩)
        · exact Or.inr ⟨.root, by simp [type2Verts], rfl⟩
        · exact Or.inl rfl
        · exact Or.inr ⟨.child2 w, by simp [type2Verts, hw], rfl⟩
      exact ⟨hlift _ h.1, hlift _ h.2.1, hlift _ h.2.2⟩
    · have h := ih0 (embed ∘ .child0) a b (embed .root) q0 hq0
      have hlift : ∀ z : V, (z = embed .root ∨ ∃ w ∈ type2Verts t0, embed (.child0 w) = z) →
          z = u ∨ ∃ w ∈ type2Verts (.node t0 t1 t2), embed w = z := by
        rintro z (rfl | ⟨w, hw, rfl⟩)
        · exact Or.inr ⟨.root, by simp [type2Verts], rfl⟩
        · exact Or.inr ⟨.child0 w, by simp [type2Verts, hw], rfl⟩
      exact ⟨hlift _ h.1, hlift _ h.2.1, hlift _ h.2.2⟩
    · have h := type1ChildFaces_verts_mem true t1 (embed ∘ .child1) b u (embed .root) q1 hq1
      simp only [↓reduceIte] at h
      have hlift : ∀ z : V, (z = u ∨ z = embed .root ∨
          ∃ w ∈ type1Verts true t1, embed (.child1 w) = z) →
          z = u ∨ ∃ w ∈ type2Verts (.node t0 t1 t2), embed w = z := by
        rintro z (rfl | rfl | ⟨w, hw, rfl⟩)
        · exact Or.inl rfl
        · exact Or.inr ⟨.root, by simp [type2Verts], rfl⟩
        · exact Or.inr ⟨.child1 w, by simp [type2Verts, hw], rfl⟩
      exact ⟨hlift _ h.1, hlift _ h.2.1, hlift _ h.2.2⟩

/-- Every Type-3 child face `q ∈ type3ChildFaces t` has all three boundary vertices in
`type3Verts t`. -/
theorem type3ChildFaces_verts_mem {V : Type*} (t : StackTree) (embed : StackNode t → V) (a b c : V)
    {q : FacePos t} (hq : q ∈ type3ChildFaces t) :
    let tr := faceVertsAt embed a b c q
    (∃ w ∈ type3Verts t, embed w = tr.1) ∧
    (∃ w ∈ type3Verts t, embed w = tr.2.1) ∧
    (∃ w ∈ type3Verts t, embed w = tr.2.2) := by
  cases t with
  | leaf => simp [type3ChildFaces] at hq
  | node t0 t1 t2 =>
    simp only [type3ChildFaces, List.mem_append, List.mem_map] at hq
    rcases hq with (⟨q0, hq0, rfl⟩ | ⟨q1, hq1, rfl⟩) | ⟨q2, hq2, rfl⟩
    · have h := type2ChildFaces_verts_mem t0 (embed ∘ .child0) a b (embed .root) q0 hq0
      have hlift : ∀ z : V, (z = embed .root ∨ ∃ w ∈ type2Verts t0, embed (.child0 w) = z) →
          ∃ w ∈ type3Verts (.node t0 t1 t2), embed w = z := by
        rintro z (rfl | ⟨w, hw, rfl⟩)
        · exact ⟨.root, by simp [type3Verts], rfl⟩
        · exact ⟨.child0 w, by simp [type3Verts, hw], rfl⟩
      exact ⟨hlift _ h.1, hlift _ h.2.1, hlift _ h.2.2⟩
    · have h := type2ChildFaces_verts_mem t1 (embed ∘ .child1) b c (embed .root) q1 hq1
      have hlift : ∀ z : V, (z = embed .root ∨ ∃ w ∈ type2Verts t1, embed (.child1 w) = z) →
          ∃ w ∈ type3Verts (.node t0 t1 t2), embed w = z := by
        rintro z (rfl | ⟨w, hw, rfl⟩)
        · exact ⟨.root, by simp [type3Verts], rfl⟩
        · exact ⟨.child1 w, by simp [type3Verts, hw], rfl⟩
      exact ⟨hlift _ h.1, hlift _ h.2.1, hlift _ h.2.2⟩
    · have h := type2ChildFaces_verts_mem t2 (embed ∘ .child2) c a (embed .root) q2 hq2
      have hlift : ∀ z : V, (z = embed .root ∨ ∃ w ∈ type2Verts t2, embed (.child2 w) = z) →
          ∃ w ∈ type3Verts (.node t0 t1 t2), embed w = z := by
        rintro z (rfl | ⟨w, hw, rfl⟩)
        · exact ⟨.root, by simp [type3Verts], rfl⟩
        · exact ⟨.child2 w, by simp [type3Verts, hw], rfl⟩
      exact ⟨hlift _ h.1, hlift _ h.2.1, hlift _ h.2.2⟩


end LevelComponents

end Papers.arxiv_2106_08003

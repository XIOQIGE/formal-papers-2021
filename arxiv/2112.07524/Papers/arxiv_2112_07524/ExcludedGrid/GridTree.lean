module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Loïc Magne, Christophe Paul, Abhijat
   Sharma, Dimitrios M. Thilikos, "Edge-trewidth: Algorithmic and combinatorial properties",
   arXiv:2112.07524, https://arxiv.org/abs/2112.07524. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2112_07524.ExcludedGrid.GridCluster

/-!
# Union-by-Diameter Merge Trees and Weighted Cluster Flows

This module provides the structural combinatorial machinery shared by Stages 2–4 of the
qualitative Excluded Grid Theorem:

1. **Merge trees** (`BuildTree`): binary merge histories with structural path extraction
   (`pathIn`, `pathSteps`), tree distance/diameter (`distH`, `diamH`), the Diameter Jump Lemma
   (`diamH_jump_of_merge`), union-by-diameter attachment depth bound (`attachDepth_le_fDiam`),
   non-circular depth-wise vertex counting (`depthCount_le_of_anchorBound`), and the subtree
   boundary crossing bound (`count_crossing_pathSteps_le`, at most `2` crossings per simple path).
2. **Weighted cluster flows** (`ClusterFlow`): weighted lists of cluster walks with pair-capacity
   (`flowLoad`, `RespectsCap`), vertex load (`flowVertexLoad`), scaling, reversal, and linearity.
-/

open scoped Finset

namespace Papers.arxiv_2112_07524.ExcludedGrid

open SimpleGraph

public section GridTree

/-! ### Binary merge trees -/

/-- A binary merge tree recording the history of super-cluster merges over vertices in `α`. -/
inductive BuildTree (α : Type*) where
  | leaf (v : α) : BuildTree α
  | merge (t₁ t₂ : BuildTree α) (u v : α) : BuildTree α

namespace BuildTree

variable {α : Type*}

/-- The finite set of vertices stored at the leaves of a `BuildTree`. -/
@[expose]
def verts [DecidableEq α] : BuildTree α → Finset α
  | .leaf v => {v}
  | .merge t₁ t₂ _ _ => t₁.verts ∪ t₂.verts

@[simp]
theorem verts_leaf [DecidableEq α] (v : α) : (BuildTree.leaf v).verts = {v} := rfl

@[simp]
theorem verts_merge [DecidableEq α] (t₁ t₂ : BuildTree α) (u v : α) :
    (BuildTree.merge t₁ t₂ u v).verts = t₁.verts ∪ t₂.verts := rfl

theorem verts_nonempty [DecidableEq α] : ∀ t : BuildTree α, t.verts.Nonempty
  | .leaf v => Finset.singleton_nonempty v
  | .merge t₁ _ _ _ => (verts_nonempty t₁).mono Finset.subset_union_left

/-- The canonical root vertex of a `BuildTree` (the leftmost leaf). -/
@[expose]
def root : BuildTree α → α
  | .leaf v => v
  | .merge t₁ _ _ _ => t₁.root

@[simp]
theorem root_leaf (v : α) : (BuildTree.leaf v).root = v := rfl

@[simp]
theorem root_merge (t₁ t₂ : BuildTree α) (u v : α) :
    (BuildTree.merge t₁ t₂ u v).root = t₁.root := rfl

theorem root_mem_verts [DecidableEq α] : ∀ t : BuildTree α, t.root ∈ t.verts
  | .leaf v => Finset.mem_singleton_self v
  | .merge t₁ _ _ _ => Finset.mem_union_left _ (root_mem_verts t₁)

/-- Validity predicate: every merge joins vertex-disjoint subtrees along a valid endpoint pair. -/
@[expose]
def WellFormed [DecidableEq α] : BuildTree α → Prop
  | .leaf _ => True
  | .merge t₁ t₂ u v =>
      t₁.WellFormed ∧ t₂.WellFormed ∧ Disjoint t₁.verts t₂.verts ∧
        u ∈ t₁.verts ∧ v ∈ t₂.verts

/-- Subtree relation `s ≤ t` on `BuildTree`. -/
inductive IsSubtree : BuildTree α → BuildTree α → Prop where
  | refl (t : BuildTree α) : IsSubtree t t
  | left {s t₁ t₂ : BuildTree α} {u v : α} :
      IsSubtree s t₁ → IsSubtree s (.merge t₁ t₂ u v)
  | right {s t₁ t₂ : BuildTree α} {u v : α} :
      IsSubtree s t₂ → IsSubtree s (.merge t₁ t₂ u v)

theorem IsSubtree.trans {s t r : BuildTree α} (h1 : IsSubtree s t) (h2 : IsSubtree t r) :
    IsSubtree s r := by
  induction h2 with
  | refl => exact h1
  | left _ ih => exact .left ih
  | right _ ih => exact .right ih

theorem IsSubtree.verts_subset [DecidableEq α] {s t : BuildTree α} (h : IsSubtree s t) :
    s.verts ⊆ t.verts := by
  induction h with
  | refl => exact Finset.Subset.refl _
  | left _ ih => exact ih.trans Finset.subset_union_left
  | right _ ih => exact ih.trans Finset.subset_union_right

theorem IsSubtree.wellFormed [DecidableEq α] {s t : BuildTree α} (h : IsSubtree s t)
    (ht : t.WellFormed) : s.WellFormed := by
  induction h with
  | refl => exact ht
  | left _ ih => exact ih ht.1
  | right _ ih => exact ih ht.2.1

/-- Structural simple path between two vertices `a, b` in a `BuildTree`. -/
@[expose]
def pathIn [DecidableEq α] : BuildTree α → α → α → List α
  | .leaf v, _, _ => [v]
  | .merge t₁ t₂ u v, a, b =>
      if a ∈ t₁.verts then
        if b ∈ t₁.verts then t₁.pathIn a b
        else t₁.pathIn a u ++ t₂.pathIn v b
      else
        if b ∈ t₁.verts then t₂.pathIn a v ++ t₁.pathIn u b
        else t₂.pathIn a b

@[simp]
theorem pathIn_leaf [DecidableEq α] (v a b : α) :
    (BuildTree.leaf v).pathIn a b = [v] := rfl

theorem pathIn_ne_nil [DecidableEq α] : ∀ (t : BuildTree α) (a b : α), t.pathIn a b ≠ []
  | .leaf _, _, _ => List.cons_ne_nil _ _
  | .merge t₁ t₂ u v, a, b => by
      dsimp only [pathIn]
      split_ifs
      · exact pathIn_ne_nil t₁ a b
      · exact List.append_ne_nil_of_left_ne_nil (pathIn_ne_nil t₁ a u) _
      · exact List.append_ne_nil_of_left_ne_nil (pathIn_ne_nil t₂ a v) _
      · exact pathIn_ne_nil t₂ a b

theorem mem_verts_of_mem_pathIn [DecidableEq α] :
    ∀ {t : BuildTree α} {a b x : α}, x ∈ t.pathIn a b → x ∈ t.verts
  | .leaf v, _, _, _, hx => by simpa using hx
  | .merge t₁ t₂ u v, a, b, x, hx => by
      dsimp only [pathIn] at hx
      split_ifs at hx
      · exact Finset.mem_union_left _ (mem_verts_of_mem_pathIn hx)
      · rcases List.mem_append.mp hx with h1 | h2
        · exact Finset.mem_union_left _ (mem_verts_of_mem_pathIn h1)
        · exact Finset.mem_union_right _ (mem_verts_of_mem_pathIn h2)
      · rcases List.mem_append.mp hx with h1 | h2
        · exact Finset.mem_union_right _ (mem_verts_of_mem_pathIn h1)
        · exact Finset.mem_union_left _ (mem_verts_of_mem_pathIn h2)
      · exact Finset.mem_union_right _ (mem_verts_of_mem_pathIn hx)

theorem pathIn_self [DecidableEq α] :
    ∀ {t : BuildTree α} {a : α}, t.WellFormed → a ∈ t.verts → t.pathIn a a = [a]
  | .leaf v, a, _, ha => by
      have : a = v := Finset.mem_singleton.mp ha
      subst this; rfl
  | .merge t₁ t₂ u v, a, hval, ha => by
      dsimp only [pathIn]
      by_cases ha1 : a ∈ t₁.verts
      · simp only [ha1, ↓reduceIte]
        exact pathIn_self hval.1 ha1
      · simp only [ha1, ↓reduceIte]
        have ha2 : a ∈ t₂.verts := (Finset.mem_union.mp ha).resolve_left ha1
        exact pathIn_self hval.2.1 ha2

theorem head_pathIn [DecidableEq α] :
    ∀ {t : BuildTree α} {a b : α}, t.WellFormed → a ∈ t.verts → b ∈ t.verts →
      (t.pathIn a b).head? = some a
  | .leaf v, a, _, _, ha, _ => by
      have : a = v := Finset.mem_singleton.mp ha
      subst this; rfl
  | .merge t₁ t₂ u v, a, b, hval, ha, hb => by
      dsimp only [pathIn]
      by_cases ha1 : a ∈ t₁.verts <;> by_cases hb1 : b ∈ t₁.verts
      · simp only [ha1, hb1, ↓reduceIte]
        exact head_pathIn hval.1 ha1 hb1
      · simp only [ha1, hb1, ↓reduceIte]
        rw [List.head?_append_of_ne_nil _ (pathIn_ne_nil t₁ a u)]
        exact head_pathIn hval.1 ha1 hval.2.2.2.1
      · simp only [ha1, hb1, ↓reduceIte]
        have ha2 : a ∈ t₂.verts := (Finset.mem_union.mp ha).resolve_left ha1
        rw [List.head?_append_of_ne_nil _ (pathIn_ne_nil t₂ a v)]
        exact head_pathIn hval.2.1 ha2 hval.2.2.2.2
      · simp only [ha1, hb1, ↓reduceIte]
        have ha2 : a ∈ t₂.verts := (Finset.mem_union.mp ha).resolve_left ha1
        have hb2 : b ∈ t₂.verts := (Finset.mem_union.mp hb).resolve_left hb1
        exact head_pathIn hval.2.1 ha2 hb2

theorem getLast_pathIn [DecidableEq α] :
    ∀ {t : BuildTree α} {a b : α}, t.WellFormed → a ∈ t.verts → b ∈ t.verts →
      (t.pathIn a b).getLast? = some b
  | .leaf v, _, b, _, _, hb => by
      have : b = v := Finset.mem_singleton.mp hb
      subst this; rfl
  | .merge t₁ t₂ u v, a, b, hval, ha, hb => by
      dsimp only [pathIn]
      by_cases ha1 : a ∈ t₁.verts <;> by_cases hb1 : b ∈ t₁.verts
      · simp only [ha1, hb1, ↓reduceIte]
        exact getLast_pathIn hval.1 ha1 hb1
      · simp only [ha1, hb1, ↓reduceIte]
        have hb2 : b ∈ t₂.verts := (Finset.mem_union.mp hb).resolve_left hb1
        rw [List.getLast?_append_of_ne_nil _ (pathIn_ne_nil t₂ v b)]
        exact getLast_pathIn hval.2.1 hval.2.2.2.2 hb2
      · simp only [ha1, hb1, ↓reduceIte]
        rw [List.getLast?_append_of_ne_nil _ (pathIn_ne_nil t₁ u b)]
        exact getLast_pathIn hval.1 hval.2.2.2.1 hb1
      · simp only [ha1, hb1, ↓reduceIte]
        have ha2 : a ∈ t₂.verts := (Finset.mem_union.mp ha).resolve_left ha1
        have hb2 : b ∈ t₂.verts := (Finset.mem_union.mp hb).resolve_left hb1
        exact getLast_pathIn hval.2.1 ha2 hb2

theorem nodup_pathIn [DecidableEq α] :
    ∀ {t : BuildTree α} {a b : α},
      t.WellFormed → a ∈ t.verts → b ∈ t.verts → (t.pathIn a b).Nodup
  | .leaf v, _, _, _, _, _ => List.nodup_singleton v
  | .merge t₁ t₂ u v, a, b, hval, ha, hb => by
      dsimp only [pathIn]
      by_cases ha1 : a ∈ t₁.verts <;> by_cases hb1 : b ∈ t₁.verts
      · simp only [ha1, hb1, ↓reduceIte]
        exact nodup_pathIn hval.1 ha1 hb1
      · simp only [ha1, hb1, ↓reduceIte]
        have hb2 : b ∈ t₂.verts := (Finset.mem_union.mp hb).resolve_left hb1
        refine List.nodup_append.mpr ⟨nodup_pathIn hval.1 ha1 hval.2.2.2.1,
          nodup_pathIn hval.2.1 hval.2.2.2.2 hb2, fun x hx1 y hy2 heq ↦ ?_⟩
        subst heq
        exact Finset.disjoint_left.mp hval.2.2.1
          (mem_verts_of_mem_pathIn hx1) (mem_verts_of_mem_pathIn hy2)
      · simp only [ha1, hb1, ↓reduceIte]
        have ha2 : a ∈ t₂.verts := (Finset.mem_union.mp ha).resolve_left ha1
        refine List.nodup_append.mpr ⟨nodup_pathIn hval.2.1 ha2 hval.2.2.2.2,
          nodup_pathIn hval.1 hval.2.2.2.1 hb1, fun x hx2 y hy1 heq ↦ ?_⟩
        subst heq
        exact Finset.disjoint_left.mp hval.2.2.1
          (mem_verts_of_mem_pathIn hy1) (mem_verts_of_mem_pathIn hx2)
      · simp only [ha1, hb1, ↓reduceIte]
        have ha2 : a ∈ t₂.verts := (Finset.mem_union.mp ha).resolve_left ha1
        have hb2 : b ∈ t₂.verts := (Finset.mem_union.mp hb).resolve_left hb1
        exact nodup_pathIn hval.2.1 ha2 hb2

theorem reverse_pathIn [DecidableEq α] :
    ∀ {t : BuildTree α} {a b : α}, t.WellFormed → a ∈ t.verts → b ∈ t.verts →
      (t.pathIn a b).reverse = t.pathIn b a
  | .leaf _, _, _, _, _, _ => rfl
  | .merge t₁ t₂ u v, a, b, hval, ha, hb => by
      dsimp only [pathIn]
      by_cases ha1 : a ∈ t₁.verts <;> by_cases hb1 : b ∈ t₁.verts
      · simp only [ha1, hb1, ↓reduceIte]
        exact reverse_pathIn hval.1 ha1 hb1
      · simp only [ha1, hb1, ↓reduceIte, List.reverse_append]
        have hb2 : b ∈ t₂.verts := (Finset.mem_union.mp hb).resolve_left hb1
        rw [reverse_pathIn hval.1 ha1 hval.2.2.2.1, reverse_pathIn hval.2.1 hval.2.2.2.2 hb2]
      · simp only [ha1, hb1, ↓reduceIte, List.reverse_append]
        have ha2 : a ∈ t₂.verts := (Finset.mem_union.mp ha).resolve_left ha1
        rw [reverse_pathIn hval.2.1 ha2 hval.2.2.2.2, reverse_pathIn hval.1 hval.2.2.2.1 hb1]
      · simp only [ha1, hb1, ↓reduceIte]
        have ha2 : a ∈ t₂.verts := (Finset.mem_union.mp ha).resolve_left ha1
        have hb2 : b ∈ t₂.verts := (Finset.mem_union.mp hb).resolve_left hb1
        exact reverse_pathIn hval.2.1 ha2 hb2

/-- Tree distance between `a` and `b` in `t`. -/
@[expose]
def distH [DecidableEq α] (t : BuildTree α) (a b : α) : ℕ :=
  (t.pathIn a b).length - 1

theorem distH_self [DecidableEq α] {t : BuildTree α} {a : α} (hval : t.WellFormed)
    (ha : a ∈ t.verts) : t.distH a a = 0 := by
  simp [distH, pathIn_self hval ha]

theorem distH_symm [DecidableEq α] {t : BuildTree α} {a b : α} (hval : t.WellFormed)
    (ha : a ∈ t.verts) (hb : b ∈ t.verts) : t.distH a b = t.distH b a := by
  simp only [distH, ← reverse_pathIn hval ha hb, List.length_reverse]

theorem distH_merge_left [DecidableEq α] {t₁ t₂ : BuildTree α} {u v a b : α}
    (ha : a ∈ t₁.verts) (hb : b ∈ t₁.verts) :
    (BuildTree.merge t₁ t₂ u v).distH a b = t₁.distH a b := by
  simp [distH, pathIn, ha, hb]

theorem distH_merge_right [DecidableEq α] {t₁ t₂ : BuildTree α} {u v a b : α}
    (ha : a ∉ t₁.verts) (hb : b ∉ t₁.verts) :
    (BuildTree.merge t₁ t₂ u v).distH a b = t₂.distH a b := by
  simp [distH, pathIn, ha, hb]

theorem distH_merge_left_right [DecidableEq α] {t₁ t₂ : BuildTree α} {u v a b : α}
    (ha : a ∈ t₁.verts) (hb : b ∉ t₁.verts) :
    (BuildTree.merge t₁ t₂ u v).distH a b = t₁.distH a u + 1 + t₂.distH v b := by
  simp only [distH, pathIn, ha, hb, ↓reduceIte, List.length_append]
  have h1 : 1 ≤ (t₁.pathIn a u).length := List.length_pos_iff.mpr (pathIn_ne_nil t₁ a u)
  have h2 : 1 ≤ (t₂.pathIn v b).length := List.length_pos_iff.mpr (pathIn_ne_nil t₂ v b)
  omega

theorem distH_merge_right_left [DecidableEq α] {t₁ t₂ : BuildTree α} {u v a b : α}
    (ha : a ∉ t₁.verts) (hb : b ∈ t₁.verts) :
    (BuildTree.merge t₁ t₂ u v).distH a b = t₂.distH a v + 1 + t₁.distH u b := by
  simp only [distH, pathIn, ha, hb, ↓reduceIte, List.length_append]
  have h1 : 1 ≤ (t₂.pathIn a v).length := List.length_pos_iff.mpr (pathIn_ne_nil t₂ a v)
  have h2 : 1 ≤ (t₁.pathIn u b).length := List.length_pos_iff.mpr (pathIn_ne_nil t₁ u b)
  omega

theorem distH_triangle [DecidableEq α] :
    ∀ {t : BuildTree α} {a b c : α},
      t.WellFormed → a ∈ t.verts → b ∈ t.verts → c ∈ t.verts →
      t.distH a c ≤ t.distH a b + t.distH b c
  | .leaf _, _, _, _, _, _, _, _ => by simp [distH]
  | .merge t₁ t₂ u v, a, b, c, hval, ha, hb, hc => by
      have hu := hval.2.2.2.1
      have hv := hval.2.2.2.2
      by_cases ha1 : a ∈ t₁.verts <;> by_cases hb1 : b ∈ t₁.verts <;>
        by_cases hc1 : c ∈ t₁.verts
      · rw [distH_merge_left ha1 hc1, distH_merge_left ha1 hb1, distH_merge_left hb1 hc1]
        exact distH_triangle hval.1 ha1 hb1 hc1
      · rw [distH_merge_left_right ha1 hc1, distH_merge_left ha1 hb1,
          distH_merge_left_right hb1 hc1]
        have := distH_triangle hval.1 ha1 hb1 hu
        omega
      · rw [distH_merge_left ha1 hc1, distH_merge_left_right ha1 hb1,
          distH_merge_right_left hb1 hc1]
        have := distH_triangle hval.1 ha1 hu hc1
        omega
      · have hb2 : b ∈ t₂.verts := (Finset.mem_union.mp hb).resolve_left hb1
        have hc2 : c ∈ t₂.verts := (Finset.mem_union.mp hc).resolve_left hc1
        rw [distH_merge_left_right ha1 hc1, distH_merge_left_right ha1 hb1,
          distH_merge_right hb1 hc1]
        have := distH_triangle hval.2.1 hv hb2 hc2
        omega
      · have ha2 : a ∈ t₂.verts := (Finset.mem_union.mp ha).resolve_left ha1
        rw [distH_merge_right_left ha1 hc1, distH_merge_right_left ha1 hb1,
          distH_merge_left hb1 hc1]
        have := distH_triangle hval.1 hu hb1 hc1
        omega
      · have ha2 : a ∈ t₂.verts := (Finset.mem_union.mp ha).resolve_left ha1
        have hc2 : c ∈ t₂.verts := (Finset.mem_union.mp hc).resolve_left hc1
        rw [distH_merge_right ha1 hc1, distH_merge_right_left ha1 hb1,
          distH_merge_left_right hb1 hc1]
        have := distH_triangle hval.2.1 ha2 hv hc2
        omega
      · have ha2 : a ∈ t₂.verts := (Finset.mem_union.mp ha).resolve_left ha1
        have hb2 : b ∈ t₂.verts := (Finset.mem_union.mp hb).resolve_left hb1
        rw [distH_merge_right_left ha1 hc1, distH_merge_right ha1 hb1,
          distH_merge_right_left hb1 hc1]
        have := distH_triangle hval.2.1 ha2 hb2 hv
        omega
      · have ha2 : a ∈ t₂.verts := (Finset.mem_union.mp ha).resolve_left ha1
        have hb2 : b ∈ t₂.verts := (Finset.mem_union.mp hb).resolve_left hb1
        have hc2 : c ∈ t₂.verts := (Finset.mem_union.mp hc).resolve_left hc1
        rw [distH_merge_right ha1 hc1, distH_merge_right ha1 hb1, distH_merge_right hb1 hc1]
        exact distH_triangle hval.2.1 ha2 hb2 hc2

/-- Diameter of a `BuildTree`. -/
@[expose]
def diamH [DecidableEq α] (t : BuildTree α) : ℕ :=
  (t.verts ×ˢ t.verts).sup fun p ↦ t.distH p.1 p.2

theorem distH_le_diamH [DecidableEq α] {t : BuildTree α} {a b : α}
    (ha : a ∈ t.verts) (hb : b ∈ t.verts) : t.distH a b ≤ t.diamH :=
  Finset.le_sup (b := (a, b)) (f := fun p : α × α ↦ t.distH p.1 p.2)
    (Finset.mem_product.mpr ⟨ha, hb⟩)

theorem exists_distH_eq_diamH [DecidableEq α] (t : BuildTree α) :
    ∃ a ∈ t.verts, ∃ b ∈ t.verts, t.distH a b = t.diamH := by
  have hne : (t.verts ×ˢ t.verts).Nonempty := (verts_nonempty t).product (verts_nonempty t)
  obtain ⟨⟨a, b⟩, hab, heq⟩ :=
    Finset.exists_mem_eq_sup (t.verts ×ˢ t.verts) hne (fun p ↦ t.distH p.1 p.2)
  rcases Finset.mem_product.mp hab with ⟨ha, hb⟩
  exact ⟨a, ha, b, hb, heq.symm⟩

theorem diamH_leaf [DecidableEq α] (v : α) : (BuildTree.leaf v).diamH = 0 := by
  simp [diamH, distH]

theorem diamH_le_merge_left [DecidableEq α] (t₁ t₂ : BuildTree α) (u v : α) :
    t₁.diamH ≤ (BuildTree.merge t₁ t₂ u v).diamH := by
  obtain ⟨a, ha, b, hb, heq⟩ := exists_distH_eq_diamH t₁
  rw [← heq, ← distH_merge_left (t₂ := t₂) (u := u) (v := v) ha hb]
  exact distH_le_diamH (Finset.mem_union_left _ ha) (Finset.mem_union_left _ hb)

theorem diamH_le_merge_right [DecidableEq α] {t₁ t₂ : BuildTree α} {u v : α}
    (hdisj : Disjoint t₁.verts t₂.verts) :
    t₂.diamH ≤ (BuildTree.merge t₁ t₂ u v).diamH := by
  obtain ⟨a, ha, b, hb, heq⟩ := exists_distH_eq_diamH t₂
  have ha1 : a ∉ t₁.verts := Finset.disjoint_right.mp hdisj ha
  have hb1 : b ∉ t₁.verts := Finset.disjoint_right.mp hdisj hb
  rw [← heq, ← distH_merge_right (t₁ := t₁) (u := u) (v := v) ha1 hb1]
  exact distH_le_diamH (Finset.mem_union_right _ ha) (Finset.mem_union_right _ hb)

/-- **Diameter Jump Lemma**: merging two valid disjoint trees of diameter at least `D` produces a
tree of diameter at least `D + 1`. -/
theorem diamH_jump_of_merge [DecidableEq α] {t₁ t₂ : BuildTree α} {u v : α} {D : ℕ}
    (h1 : t₁.WellFormed) (h2 : t₂.WellFormed) (hdisj : Disjoint t₁.verts t₂.verts)
    (hu : u ∈ t₁.verts) (hv : v ∈ t₂.verts)
    (hD1 : D ≤ t₁.diamH) (hD2 : D ≤ t₂.diamH) :
    D + 1 ≤ (BuildTree.merge t₁ t₂ u v).diamH := by
  obtain ⟨a₁, ha₁, b₁, hb₁, heq1⟩ := exists_distH_eq_diamH t₁
  obtain ⟨a₂, ha₂, b₂, hb₂, heq2⟩ := exists_distH_eq_diamH t₂
  have htri1 : D ≤ t₁.distH a₁ u + t₁.distH u b₁ :=
    hD1.trans (heq1 ▸ distH_triangle h1 ha₁ hu hb₁)
  have hsym1 : t₁.distH u b₁ = t₁.distH b₁ u := distH_symm h1 hu hb₁
  have hex1 : ∃ x ∈ t₁.verts, D ≤ 2 * t₁.distH x u := by
    by_cases h : t₁.distH a₁ u ≤ t₁.distH b₁ u
    · exact ⟨b₁, hb₁, by omega⟩
    · exact ⟨a₁, ha₁, by omega⟩
  have htri2 : D ≤ t₂.distH a₂ v + t₂.distH v b₂ :=
    hD2.trans (heq2 ▸ distH_triangle h2 ha₂ hv hb₂)
  have hsym2 : t₂.distH a₂ v = t₂.distH v a₂ := distH_symm h2 ha₂ hv
  have hex2 : ∃ y ∈ t₂.verts, D ≤ 2 * t₂.distH v y := by
    by_cases h : t₂.distH v a₂ ≤ t₂.distH v b₂
    · exact ⟨b₂, hb₂, by omega⟩
    · exact ⟨a₂, ha₂, by omega⟩
  obtain ⟨x, hx1, hDx⟩ := hex1
  obtain ⟨y, hy2, hDy⟩ := hex2
  have hy1 : y ∉ t₁.verts := Finset.disjoint_right.mp hdisj hy2
  have hdist := distH_merge_left_right (t₁ := t₁) (t₂ := t₂) (u := u) (v := v) hx1 hy1
  have hle : (BuildTree.merge t₁ t₂ u v).distH x y ≤ (BuildTree.merge t₁ t₂ u v).diamH :=
    distH_le_diamH (Finset.mem_union_left _ hx1) (Finset.mem_union_right _ hy2)
  omega

/-! ### Union-by-diameter balance and attachment depth -/

/-- Union-by-diameter invariant: every merge places the smaller-diameter tree on the right. -/
@[expose]
def IsDiamBalanced [DecidableEq α] : BuildTree α → Prop
  | .leaf _ => True
  | .merge t₁ t₂ _ _ =>
      t₁.IsDiamBalanced ∧ t₂.IsDiamBalanced ∧ t₂.diamH ≤ t₁.diamH

/-- Attachment depth of a vertex `x` in the merge-attachment tree of `t`. -/
@[expose]
def attachDepth [DecidableEq α] : BuildTree α → α → ℕ
  | .leaf _, _ => 0
  | .merge t₁ t₂ u _, x =>
      if x ∈ t₁.verts then t₁.attachDepth x
      else t₁.attachDepth u + 1 + t₂.attachDepth x

@[simp]
theorem attachDepth_leaf [DecidableEq α] (v x : α) :
    (BuildTree.leaf v).attachDepth x = 0 := rfl

theorem attachDepth_root [DecidableEq α] : ∀ t : BuildTree α, t.attachDepth t.root = 0
  | .leaf _ => rfl
  | .merge t₁ _ _ _ => by
      simp [attachDepth, root_mem_verts t₁, attachDepth_root t₁]

theorem attachDepth_le_of_isSubtree [DecidableEq α] {s t : BuildTree α} (h : IsSubtree s t)
    (ht : t.WellFormed) {x : α} (hx : x ∈ s.verts) : s.attachDepth x ≤ t.attachDepth x := by
  induction h with
  | refl => exact le_rfl
  | left h1 ih =>
      have hx1 : x ∈ _ := h1.verts_subset hx
      simpa only [attachDepth, hx1, ↓reduceIte] using ih ht.1
  | right h2 ih =>
      have hx2 : x ∈ _ := h2.verts_subset hx
      have hx1 : x ∉ _ := Finset.disjoint_right.mp ht.2.2.1 hx2
      simp only [attachDepth, hx1, ↓reduceIte]
      have := ih ht.2.1
      omega

/-- Diameter-to-attachment-depth bound function:
`fDiam 0 = 0`, `fDiam (D + 1) = (D + 1) * (fDiam D + 1)`. -/
@[expose]
def fDiam : ℕ → ℕ
  | 0 => 0
  | D + 1 => (D + 1) * (fDiam D + 1)

private lemma attachDepth_le_fDiam_aux [DecidableEq α] :
    ∀ D : ℕ, ∀ t : BuildTree α, t.WellFormed → t.IsDiamBalanced → t.diamH ≤ D →
      ∀ x ∈ t.verts, t.attachDepth x ≤ fDiam D := by
  intro D
  induction D with
  | zero =>
      intro t hval _ hdiam x _
      cases t with
      | leaf _ => simp [fDiam]
      | merge t₁ t₂ u v =>
          have hv1 : v ∉ t₁.verts := Finset.disjoint_right.mp hval.2.2.1 hval.2.2.2.2
          have h1 : 1 ≤ (BuildTree.merge t₁ t₂ u v).distH u v := by
            rw [distH_merge_left_right hval.2.2.2.1 hv1]; omega
          have h2 := distH_le_diamH (t := BuildTree.merge t₁ t₂ u v)
            (Finset.mem_union_left _ hval.2.2.2.1) (Finset.mem_union_right _ hval.2.2.2.2)
          omega
  | succ D ihD =>
      have hstrong : ∀ t : BuildTree α,
          t.WellFormed → t.IsDiamBalanced → t.diamH ≤ D + 1 →
          ∀ x ∈ t.verts, t.attachDepth x ≤ t.distH x t.root * (fDiam D + 1) := by
        intro t
        induction t with
        | leaf v =>
            intro _ _ _ _ _
            simp
        | merge t₁ t₂ u v ih1 _ =>
            intro hval hbal hdiam x hx
            have hdiam1 : t₁.diamH ≤ D + 1 := (diamH_le_merge_left t₁ t₂ u v).trans hdiam
            have hdiam2 : t₂.diamH ≤ D := by
              by_contra hgt
              push Not at hgt
              have h2ge : D + 1 ≤ t₂.diamH := Nat.succ_le_of_lt hgt
              have h1ge : D + 1 ≤ t₁.diamH := h2ge.trans hbal.2.2
              have hjump := diamH_jump_of_merge hval.1 hval.2.1 hval.2.2.1
                hval.2.2.2.1 hval.2.2.2.2 h1ge h2ge
              omega
            by_cases hx1 : x ∈ t₁.verts
            · simp only [attachDepth, hx1, ↓reduceIte]
              rw [root_merge, distH_merge_left hx1 (root_mem_verts t₁)]
              exact ih1 hval.1 hbal.1 hdiam1 x hx1
            · have hx2 : x ∈ t₂.verts := (Finset.mem_union.mp hx).resolve_left hx1
              simp only [attachDepth, hx1, ↓reduceIte]
              have hu_bd := ih1 hval.1 hbal.1 hdiam1 u hval.2.2.2.1
              have hx2_bd := ihD t₂ hval.2.1 hbal.2.1 hdiam2 x hx2
              have hdist :
                  (BuildTree.merge t₁ t₂ u v).distH x
                    (BuildTree.merge t₁ t₂ u v).root =
                  t₂.distH x v + 1 + t₁.distH u t₁.root := by
                rw [root_merge, distH_merge_right_left hx1 (root_mem_verts t₁)]
              rw [hdist]
              have hmul : (t₁.distH u t₁.root + 1) * (fDiam D + 1) ≤
                  (t₂.distH x v + 1 + t₁.distH u t₁.root) * (fDiam D + 1) :=
                Nat.mul_le_mul_right _ (by omega)
              nlinarith
      intro t hval hbal hdiam x hx
      have h1 := hstrong t hval hbal hdiam x hx
      have h2 : t.distH x t.root ≤ D + 1 := (distH_le_diamH hx (root_mem_verts t)).trans hdiam
      have h3 : t.distH x t.root * (fDiam D + 1) ≤ (D + 1) * (fDiam D + 1) :=
        Nat.mul_le_mul_right _ h2
      exact h1.trans h3

/-- In any valid diameter-balanced `BuildTree`, every vertex has `attachDepth ≤ fDiam t.diamH`. -/
theorem attachDepth_le_fDiam [DecidableEq α] {t : BuildTree α}
    (hval : t.WellFormed) (hbal : t.IsDiamBalanced) {x : α} (hx : x ∈ t.verts) :
    t.attachDepth x ≤ fDiam t.diamH :=
  attachDepth_le_fDiam_aux t.diamH t hval hbal le_rfl x hx

/-! ### Left-spine decomposition and non-circular depth counting -/

/-- Total number of merge nodes inside `t` whose left-anchor vertex equals `u`. -/
@[expose]
def anchorCount [DecidableEq α] : BuildTree α → α → ℕ
  | .leaf _, _ => 0
  | .merge t₁ t₂ u₀ _, u =>
      t₁.anchorCount u + t₂.anchorCount u + if u = u₀ then 1 else 0

/-- Number of vertices in `t` at attachment depth `h`. -/
@[expose]
def depthCount [DecidableEq α] (t : BuildTree α) (h : ℕ) : ℕ :=
  #(t.verts.filter fun x ↦ t.attachDepth x = h)

/-- Sequence of `(left_anchor, right_subtree)` attachments along the left spine of `t`. -/
@[expose]
def leftSpine : BuildTree α → List (α × BuildTree α)
  | .leaf _ => []
  | .merge t₁ t₂ u _ => t₁.leftSpine ++ [(u, t₂)]

private lemma depthCount_zero [DecidableEq α] :
    ∀ {t : BuildTree α}, t.WellFormed → t.depthCount 0 = 1
  | .leaf v, _ => by simp [depthCount]
  | .merge t₁ t₂ u v, hval => by
      have hfilt :
          (t₁.verts ∪ t₂.verts).filter
              (fun x ↦ (BuildTree.merge t₁ t₂ u v).attachDepth x = 0) =
            t₁.verts.filter (fun x ↦ t₁.attachDepth x = 0) := by
        ext x
        simp only [Finset.mem_filter, Finset.mem_union]
        by_cases hx1 : x ∈ t₁.verts
        · simp [attachDepth, hx1]
        · simp [attachDepth, hx1]
      simpa [depthCount, hfilt] using depthCount_zero hval.1

private lemma leftSpine_props [DecidableEq α] :
    ∀ {t : BuildTree α}, t.WellFormed →
      (∀ p ∈ t.leftSpine, p.1 ∈ t.verts ∧ IsSubtree p.2 t) ∧
      (∀ u : α, (t.leftSpine.countP fun p ↦ decide (p.1 = u)) ≤ t.anchorCount u) ∧
      (∀ h : ℕ, t.depthCount (h + 1) =
        (t.leftSpine.map fun p ↦
          if t.attachDepth p.1 ≤ h then p.2.depthCount (h - t.attachDepth p.1) else 0).sum)
  | .leaf v, _ => by
      refine ⟨by simp [leftSpine], fun _ ↦ by simp [leftSpine, anchorCount], fun h ↦ ?_⟩
      simp [depthCount, leftSpine]
  | .merge t₁ t₂ u₀ v₀, hval => by
      obtain ⟨hmem1, hcnt1, hdep1⟩ := leftSpine_props hval.1
      refine ⟨?_, ?_, ?_⟩
      · intro p hp
        rcases List.mem_append.mp hp with h1 | h2
        · exact ⟨Finset.mem_union_left _ (hmem1 p h1).1, .left (hmem1 p h1).2⟩
        · have heq : p = (u₀, t₂) := List.mem_singleton.mp h2
          subst heq
          exact ⟨Finset.mem_union_left _ hval.2.2.2.1, .right (.refl t₂)⟩
      · intro u
        simp only [leftSpine, List.countP_append, List.countP_cons, List.countP_nil,
          anchorCount]
        have h1 := hcnt1 u
        by_cases hu : u = u₀
        · subst hu; simp; omega
        · have hu' : u₀ ≠ u := Ne.symm hu
          simp [hu, hu']; omega
      · intro h
        have hpart :
            (t₁.verts ∪ t₂.verts).filter
                (fun x ↦ (BuildTree.merge t₁ t₂ u₀ v₀).attachDepth x = h + 1) =
              t₁.verts.filter (fun x ↦ t₁.attachDepth x = h + 1) ∪
              t₂.verts.filter
                (fun x ↦ t₁.attachDepth u₀ + 1 + t₂.attachDepth x = h + 1) := by
          ext x
          simp only [Finset.mem_filter, Finset.mem_union]
          by_cases hx1 : x ∈ t₁.verts
          · have hx2 : x ∉ t₂.verts := Finset.disjoint_left.mp hval.2.2.1 hx1
            simp [attachDepth, hx1, hx2]
          · simp [attachDepth, hx1]
        have hdisj_f : Disjoint
            (t₁.verts.filter (fun x ↦ t₁.attachDepth x = h + 1))
            (t₂.verts.filter
              (fun x ↦ t₁.attachDepth u₀ + 1 + t₂.attachDepth x = h + 1)) :=
          hval.2.2.1.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)
        have hcard : (BuildTree.merge t₁ t₂ u₀ v₀).depthCount (h + 1) =
            t₁.depthCount (h + 1) +
            #(t₂.verts.filter
              (fun x ↦ t₁.attachDepth u₀ + 1 + t₂.attachDepth x = h + 1)) := by
          unfold depthCount
          rw [verts_merge, hpart, Finset.card_union_of_disjoint hdisj_f]
        have h2eq :
            #(t₂.verts.filter
                (fun x ↦ t₁.attachDepth u₀ + 1 + t₂.attachDepth x = h + 1)) =
              if (BuildTree.merge t₁ t₂ u₀ v₀).attachDepth u₀ ≤ h then
                t₂.depthCount (h - (BuildTree.merge t₁ t₂ u₀ v₀).attachDepth u₀)
              else 0 := by
          have hu_dep :
              (BuildTree.merge t₁ t₂ u₀ v₀).attachDepth u₀ = t₁.attachDepth u₀ := by
            simp [attachDepth, hval.2.2.2.1]
          rw [hu_dep]
          split_ifs with hle
          · unfold depthCount
            congr 1; ext x
            simp only [Finset.mem_filter]
            exact and_congr_right fun _ ↦ by omega
          · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
            intro x _; omega
        have hmap1 :
            (t₁.leftSpine.map fun p ↦
              if (BuildTree.merge t₁ t₂ u₀ v₀).attachDepth p.1 ≤ h then
                p.2.depthCount (h - (BuildTree.merge t₁ t₂ u₀ v₀).attachDepth p.1)
              else 0) =
            (t₁.leftSpine.map fun p ↦
              if t₁.attachDepth p.1 ≤ h then
                p.2.depthCount (h - t₁.attachDepth p.1)
              else 0) := by
          refine List.map_congr_left fun p hp ↦ ?_
          have hp1 : p.1 ∈ t₁.verts := (hmem1 p hp).1
          simp [attachDepth, hp1]
        rw [hcard, h2eq, hdep1 h]
        simp only [leftSpine, List.map_append, List.map_cons, List.map_nil, List.sum_append,
          List.sum_cons, List.sum_nil, add_zero, hmap1]

private lemma list_sum_group_by_depth [DecidableEq α] {t : BuildTree α}
    (M : ℕ → ℕ) (h : ℕ) :
    ∀ L : List (α × BuildTree α), (∀ p ∈ L, p.1 ∈ t.verts) →
      (L.map fun p ↦ if t.attachDepth p.1 ≤ h then M (h - t.attachDepth p.1) else 0).sum =
        ∑ h' ∈ Finset.range (h + 1),
          ∑ u ∈ t.verts.filter (fun x ↦ t.attachDepth x = h'),
            (L.countP fun p ↦ decide (p.1 = u)) * M (h - h') := by
  intro L
  induction L with
  | nil => intro _; simp
  | cons hd tl ih =>
      intro hmem
      have hhd : hd.1 ∈ t.verts := hmem hd (List.mem_cons_self ..)
      have htl : ∀ p ∈ tl, p.1 ∈ t.verts := fun p hp ↦ hmem p (List.mem_cons_of_mem _ hp)
      rw [List.map_cons, List.sum_cons, ih htl]
      have hstep :
          ∀ h' ∈ Finset.range (h + 1),
            ∑ u ∈ t.verts.filter (fun x ↦ t.attachDepth x = h'),
                ((hd :: tl).countP fun p ↦ decide (p.1 = u)) * M (h - h') =
              (∑ u ∈ t.verts.filter (fun x ↦ t.attachDepth x = h'),
                (tl.countP fun p ↦ decide (p.1 = u)) * M (h - h')) +
              if t.attachDepth hd.1 = h' then M (h - h') else 0 := by
        intro h' _
        have hpoint :
            ∀ u ∈ t.verts.filter (fun x ↦ t.attachDepth x = h'),
              ((hd :: tl).countP fun p ↦ decide (p.1 = u)) * M (h - h') =
                (tl.countP fun p ↦ decide (p.1 = u)) * M (h - h') +
                if hd.1 = u then M (h - h') else 0 := by
          intro u _
          simp only [List.countP_cons]
          by_cases heq : hd.1 = u
          · subst heq; simp [add_mul]
          · simp [heq]
        rw [Finset.sum_congr rfl hpoint, Finset.sum_add_distrib]
        congr 1
        by_cases hdep : t.attachDepth hd.1 = h'
        · simp only [hdep, ↓reduceIte]
          have hmem_f : hd.1 ∈ t.verts.filter (fun x ↦ t.attachDepth x = h') :=
            Finset.mem_filter.mpr ⟨hhd, hdep⟩
          rw [Finset.sum_eq_single hd.1]
          · simp
          · intro u _ hne; simp [Ne.symm hne]
          · intro hnot; exact (hnot hmem_f).elim
        · simp only [hdep, ↓reduceIte]
          refine Finset.sum_eq_zero fun u hu ↦ ?_
          have hne : hd.1 ≠ u := fun heq ↦ hdep (heq ▸ (Finset.mem_filter.mp hu).2)
          simp [hne]
      rw [Finset.sum_congr rfl hstep, Finset.sum_add_distrib, add_comm]
      congr 1
      by_cases hle : t.attachDepth hd.1 ≤ h
      · simp only [hle, ↓reduceIte]
        rw [Finset.sum_eq_single (t.attachDepth hd.1)]
        · simp
        · intro h' _ hne; simp [Ne.symm hne]
        · intro hnot; exact (hnot (Finset.mem_range.mpr (by omega))).elim
      · simp only [hle, ↓reduceIte]
        refine (Finset.sum_eq_zero fun h' hh' ↦ ?_).symm
        have hlt : h' < h + 1 := Finset.mem_range.mp hh'
        have hne : t.attachDepth hd.1 ≠ h' := by omega
        simp [hne]

private lemma list_sum_map_le {β : Type*} {f g : β → ℕ} :
    ∀ L : List β, (∀ x ∈ L, f x ≤ g x) → (L.map f).sum ≤ (L.map g).sum
  | [], _ => le_rfl
  | a :: tl, h => by
      simp only [List.map_cons, List.sum_cons]
      exact Nat.add_le_add (h a (List.mem_cons_self ..))
        (list_sum_map_le tl fun x hx ↦ h x (List.mem_cons_of_mem _ hx))

private lemma depthCount_le_of_anchorBound_aux [DecidableEq α] {M c : ℕ → ℕ}
    (hM0 : M 0 = 1)
    (hMstep : ∀ h : ℕ,
      ∑ h' ∈ Finset.range (h + 1), M h' * c h' * M (h - h') ≤ M (h + 1)) :
    ∀ t : BuildTree α, t.WellFormed →
      (∀ s : BuildTree α, IsSubtree s t →
        ∀ u ∈ s.verts, s.anchorCount u ≤ c (s.attachDepth u)) →
      (∀ h : ℕ, t.depthCount h ≤ M h) ∧
      (∀ p ∈ t.leftSpine, ∀ h : ℕ, p.2.depthCount h ≤ M h) := by
  intro t
  induction t with
  | leaf v =>
      intro hval _
      refine ⟨fun h ↦ ?_, by simp [leftSpine]⟩
      cases h with
      | zero => rw [depthCount_zero hval, hM0]
      | succ _ => simp [depthCount]
  | merge t₁ t₂ u₀ v₀ ih1 ih2 =>
      intro hval hanc
      have h1 := ih1 hval.1 (fun s hs ↦ hanc s (.left hs))
      have h2 := ih2 hval.2.1 (fun s hs ↦ hanc s (.right hs))
      have hsp : ∀ p ∈ (BuildTree.merge t₁ t₂ u₀ v₀).leftSpine, ∀ h : ℕ,
          p.2.depthCount h ≤ M h := by
        intro p hp h
        rcases List.mem_append.mp hp with hp1 | hp2
        · exact h1.2 p hp1 h
        · have heq : p = (u₀, t₂) := List.mem_singleton.mp hp2
          subst heq
          exact h2.1 h
      refine ⟨?_, hsp⟩
      intro h
      induction h using Nat.strong_induction_on with
      | ind n ihn =>
          cases n with
          | zero => rw [depthCount_zero hval, hM0]
          | succ k =>
              obtain ⟨hmem, hcnt, hdep⟩ := leftSpine_props hval
              rw [hdep k]
              have hstep1 :
                  ((BuildTree.merge t₁ t₂ u₀ v₀).leftSpine.map fun p ↦
                    if (BuildTree.merge t₁ t₂ u₀ v₀).attachDepth p.1 ≤ k then
                      p.2.depthCount (k - (BuildTree.merge t₁ t₂ u₀ v₀).attachDepth p.1)
                    else 0).sum ≤
                  ((BuildTree.merge t₁ t₂ u₀ v₀).leftSpine.map fun p ↦
                    if (BuildTree.merge t₁ t₂ u₀ v₀).attachDepth p.1 ≤ k then
                      M (k - (BuildTree.merge t₁ t₂ u₀ v₀).attachDepth p.1)
                    else 0).sum := by
                refine list_sum_map_le _ fun p hp ↦ ?_
                split_ifs
                · exact hsp p hp _
                · exact le_rfl
              refine hstep1.trans ?_
              rw [list_sum_group_by_depth M k _ (fun p hp ↦ (hmem p hp).1)]
              refine (Finset.sum_le_sum fun h' hh' ↦ ?_).trans (hMstep k)
              have hh'_lt : h' < k + 1 := Finset.mem_range.mp hh'
              have hinner :
                  ∑ u ∈ (BuildTree.merge t₁ t₂ u₀ v₀).verts.filter
                      (fun x ↦ (BuildTree.merge t₁ t₂ u₀ v₀).attachDepth x = h'),
                    ((BuildTree.merge t₁ t₂ u₀ v₀).leftSpine.countP
                      fun p ↦ decide (p.1 = u)) * M (k - h') ≤
                  ∑ _u ∈ (BuildTree.merge t₁ t₂ u₀ v₀).verts.filter
                      (fun x ↦ (BuildTree.merge t₁ t₂ u₀ v₀).attachDepth x = h'),
                    c h' * M (k - h') := by
                refine Finset.sum_le_sum fun u hu ↦ Nat.mul_le_mul_right _ ?_
                rcases Finset.mem_filter.mp hu with ⟨huV, huD⟩
                exact (hcnt u).trans (huD ▸ hanc _ (.refl _) u huV)
              refine hinner.trans ?_
              rw [Finset.sum_const, smul_eq_mul]
              change (BuildTree.merge t₁ t₂ u₀ v₀).depthCount h' * (c h' * M (k - h')) ≤
                M h' * c h' * M (k - h')
              rw [mul_assoc]
              exact Nat.mul_le_mul_right _ (ihn h' hh'_lt)

/-- **Non-Circular Depth-Wise Vertex Count**: if every subtree `s ≤ t` satisfies
`s.anchorCount u ≤ c (s.attachDepth u)` for all `u ∈ s.verts`, and `M` satisfies
`M 0 = 1` and `∑ h' ≤ h, M h' * c h' * M (h - h') ≤ M (h + 1)`, then `t.depthCount h ≤ M h`
for every `h`. -/
theorem depthCount_le_of_anchorBound [DecidableEq α] {M c : ℕ → ℕ}
    (hM0 : M 0 = 1)
    (hMstep : ∀ h : ℕ,
      ∑ h' ∈ Finset.range (h + 1), M h' * c h' * M (h - h') ≤ M (h + 1))
    {t : BuildTree α} (hval : t.WellFormed)
    (hanc : ∀ s : BuildTree α, IsSubtree s t →
      ∀ u ∈ s.verts, s.anchorCount u ≤ c (s.attachDepth u))
    (h : ℕ) : t.depthCount h ≤ M h :=
  (depthCount_le_of_anchorBound_aux hM0 hMstep t hval hanc).1 h

/-- Total vertex count of a `BuildTree` whose vertices all have `attachDepth < L`. -/
theorem card_verts_eq_sum_depthCount [DecidableEq α] {t : BuildTree α} {L : ℕ}
    (hL : ∀ x ∈ t.verts, t.attachDepth x < L) :
    #t.verts = ∑ h ∈ Finset.range L, t.depthCount h := by
  simpa [depthCount] using Finset.card_eq_sum_card_fiberwise
    (f := t.attachDepth) (s := t.verts) (t := Finset.range L)
    (fun x hx ↦ Finset.mem_range.mpr (hL x hx))

/-- Total vertex count bound from diameter and per-depth anchor bounds. -/
theorem card_verts_le_of_anchorBound [DecidableEq α] {M c : ℕ → ℕ} {D : ℕ}
    (hM0 : M 0 = 1)
    (hMstep : ∀ h : ℕ,
      ∑ h' ∈ Finset.range (h + 1), M h' * c h' * M (h - h') ≤ M (h + 1))
    {t : BuildTree α} (hval : t.WellFormed) (hbal : t.IsDiamBalanced) (hdiam : t.diamH ≤ D)
    (hanc : ∀ s : BuildTree α, IsSubtree s t →
      ∀ u ∈ s.verts, s.anchorCount u ≤ c (s.attachDepth u)) :
    #t.verts ≤ ∑ h ∈ Finset.range (fDiam D + 1), M h := by
  have hL : ∀ x ∈ t.verts, t.attachDepth x < fDiam D + 1 := by
    intro x hx
    exact Nat.lt_succ_of_le (attachDepth_le_fDiam_aux D t hval hbal hdiam x hx)
  rw [card_verts_eq_sum_depthCount hL]
  exact Finset.sum_le_sum fun h _ ↦ depthCount_le_of_anchorBound hM0 hMstep hval hanc h

/-! ### Path steps and subtree crossing bound -/

/-- Consecutive vertex pairs along a list `p`. -/
@[expose]
def pathEdges (p : List α) : List (α × α) :=
  p.zip p.tail

@[simp]
theorem pathEdges_nil : pathEdges ([] : List α) = [] := rfl

@[simp]
theorem pathEdges_singleton (a : α) : pathEdges [a] = [] := rfl

@[simp]
theorem pathEdges_cons_cons (a b : α) (tl : List α) :
    pathEdges (a :: b :: tl) = (a, b) :: pathEdges (b :: tl) := rfl

theorem pathEdges_length (p : List α) : (pathEdges p).length = p.length - 1 := by
  cases p with
  | nil => rfl
  | cons a tl => simp [pathEdges]

theorem pathEdges_append {p q : List α} {x y : α}
    (hp : p.getLast? = some x) (hq : q.head? = some y) :
    pathEdges (p ++ q) = pathEdges p ++ (x, y) :: pathEdges q := by
  induction p with
  | nil => simp at hp
  | cons a tl ih =>
      cases tl with
      | nil =>
          simp only [List.getLast?_singleton, Option.some.injEq] at hp
          subst hp
          cases q with
          | nil => simp at hq
          | cons b qt =>
              simp only [List.head?_cons, Option.some.injEq] at hq
              subst hq
              rfl
      | cons b tl' =>
          have hp' : (b :: tl').getLast? = some x := by simpa using hp
          simp only [List.cons_append, pathEdges_cons_cons]
          rw [← List.cons_append, ih hp']

theorem pathEdges_reverse (p : List α) :
    pathEdges p.reverse = (pathEdges p).reverse.map Prod.swap := by
  induction p with
  | nil => rfl
  | cons a tl ih =>
      cases tl with
      | nil => rfl
      | cons b tl' =>
          have hlast : (b :: tl').reverse.getLast? = some b := by
            rw [List.getLast?_reverse]
            rfl
          rw [List.reverse_cons, pathEdges_append hlast rfl, ih]
          simp [pathEdges_cons_cons]

theorem mem_of_mem_pathEdges {p : List α} {e : α × α} (he : e ∈ pathEdges p) :
    e.1 ∈ p ∧ e.2 ∈ p := by
  induction p with
  | nil => simp at he
  | cons a tl ih =>
      cases tl with
      | nil => simp at he
      | cons b tl' =>
          simp only [pathEdges_cons_cons, List.mem_cons] at he
          rcases he with rfl | htl
          · exact ⟨List.mem_cons_self .., List.mem_cons_of_mem _ (List.mem_cons_self ..)⟩
          · obtain ⟨h1, h2⟩ := ih htl
            exact ⟨List.mem_cons_of_mem _ h1, List.mem_cons_of_mem _ h2⟩

theorem exists_crossing_pathEdges {p : List α} {S : Finset α} {a b : α}
    (ha : p.head? = some a) (hb : p.getLast? = some b) (haS : a ∈ S) (hbS : b ∉ S) :
    ∃ e ∈ pathEdges p, e.1 ∈ S ∧ e.2 ∉ S := by
  classical
  induction p generalizing a with
  | nil => simp at ha
  | cons x tl ih =>
      simp only [List.head?_cons, Option.some.injEq] at ha
      subst ha
      cases tl with
      | nil =>
          simp only [List.getLast?_singleton, Option.some.injEq] at hb
          subst hb
          exact (hbS haS).elim
      | cons y tl' =>
          by_cases hy : y ∈ S
          · have hb' : (y :: tl').getLast? = some b := by simpa using hb
            obtain ⟨e, he, h1, h2⟩ := ih rfl hb' hy
            exact ⟨e, List.mem_cons_of_mem _ he, h1, h2⟩
          · exact ⟨(x, y), List.mem_cons_self .., haS, hy⟩

/-- Sequence of directed merge steps along the tree path from `a` to `b`. -/
@[expose]
def pathSteps [DecidableEq α] : BuildTree α → α → α → List (α × α)
  | .leaf _, _, _ => []
  | .merge t₁ t₂ u v, a, b =>
      if a ∈ t₁.verts then
        if b ∈ t₁.verts then t₁.pathSteps a b
        else t₁.pathSteps a u ++ (u, v) :: t₂.pathSteps v b
      else
        if b ∈ t₁.verts then t₂.pathSteps a v ++ (v, u) :: t₁.pathSteps u b
        else t₂.pathSteps a b

theorem pathSteps_eq_pathEdges_pathIn [DecidableEq α] :
    ∀ {t : BuildTree α} {a b : α}, t.WellFormed → a ∈ t.verts → b ∈ t.verts →
      t.pathSteps a b = pathEdges (t.pathIn a b)
  | .leaf _, _, _, _, _, _ => rfl
  | .merge t₁ t₂ u v, a, b, hval, ha, hb => by
      dsimp only [pathSteps, pathIn]
      by_cases ha1 : a ∈ t₁.verts <;> by_cases hb1 : b ∈ t₁.verts
      · simp only [ha1, hb1, ↓reduceIte]
        exact pathSteps_eq_pathEdges_pathIn hval.1 ha1 hb1
      · simp only [ha1, hb1, ↓reduceIte]
        have hb2 : b ∈ t₂.verts := (Finset.mem_union.mp hb).resolve_left hb1
        rw [pathEdges_append (getLast_pathIn hval.1 ha1 hval.2.2.2.1)
          (head_pathIn hval.2.1 hval.2.2.2.2 hb2),
          pathSteps_eq_pathEdges_pathIn hval.1 ha1 hval.2.2.2.1,
          pathSteps_eq_pathEdges_pathIn hval.2.1 hval.2.2.2.2 hb2]
      · simp only [ha1, hb1, ↓reduceIte]
        have ha2 : a ∈ t₂.verts := (Finset.mem_union.mp ha).resolve_left ha1
        rw [pathEdges_append (getLast_pathIn hval.2.1 ha2 hval.2.2.2.2)
          (head_pathIn hval.1 hval.2.2.2.1 hb1),
          pathSteps_eq_pathEdges_pathIn hval.2.1 ha2 hval.2.2.2.2,
          pathSteps_eq_pathEdges_pathIn hval.1 hval.2.2.2.1 hb1]
      · simp only [ha1, hb1, ↓reduceIte]
        have ha2 : a ∈ t₂.verts := (Finset.mem_union.mp ha).resolve_left ha1
        have hb2 : b ∈ t₂.verts := (Finset.mem_union.mp hb).resolve_left hb1
        exact pathSteps_eq_pathEdges_pathIn hval.2.1 ha2 hb2

theorem pathSteps_length [DecidableEq α] {t : BuildTree α} {a b : α}
    (hval : t.WellFormed) (ha : a ∈ t.verts) (hb : b ∈ t.verts) :
    (t.pathSteps a b).length = t.distH a b := by
  rw [pathSteps_eq_pathEdges_pathIn hval ha hb, pathEdges_length, distH]

theorem mem_verts_of_mem_pathSteps [DecidableEq α] {t : BuildTree α} {a b : α} {e : α × α}
    (hval : t.WellFormed) (ha : a ∈ t.verts) (hb : b ∈ t.verts) (he : e ∈ t.pathSteps a b) :
    e.1 ∈ t.verts ∧ e.2 ∈ t.verts := by
  rw [pathSteps_eq_pathEdges_pathIn hval ha hb] at he
  obtain ⟨h1, h2⟩ := mem_of_mem_pathEdges he
  exact ⟨mem_verts_of_mem_pathIn h1, mem_verts_of_mem_pathIn h2⟩

theorem mem_pathSteps_exists_merge [DecidableEq α] :
    ∀ {t : BuildTree α} {a b : α} {e : α × α}, e ∈ t.pathSteps a b →
      ∃ s₁ s₂ u v, IsSubtree (.merge s₁ s₂ u v) t ∧ (e = (u, v) ∨ e = (v, u))
  | .leaf _, _, _, _, he => by simp [pathSteps] at he
  | .merge t₁ t₂ u v, a, b, e, he => by
      dsimp only [pathSteps] at he
      split_ifs at he
      · obtain ⟨s₁, s₂, x, y, hsub, hxy⟩ := mem_pathSteps_exists_merge he
        exact ⟨s₁, s₂, x, y, .left hsub, hxy⟩
      · rcases List.mem_append.mp he with h1 | h2
        · obtain ⟨s₁, s₂, x, y, hsub, hxy⟩ := mem_pathSteps_exists_merge h1
          exact ⟨s₁, s₂, x, y, .left hsub, hxy⟩
        · rcases List.mem_cons.mp h2 with rfl | h2'
          · exact ⟨t₁, t₂, u, v, .refl _, Or.inl rfl⟩
          · obtain ⟨s₁, s₂, x, y, hsub, hxy⟩ := mem_pathSteps_exists_merge h2'
            exact ⟨s₁, s₂, x, y, .right hsub, hxy⟩
      · rcases List.mem_append.mp he with h1 | h2
        · obtain ⟨s₁, s₂, x, y, hsub, hxy⟩ := mem_pathSteps_exists_merge h1
          exact ⟨s₁, s₂, x, y, .right hsub, hxy⟩
        · rcases List.mem_cons.mp h2 with rfl | h2'
          · exact ⟨t₁, t₂, u, v, .refl _, Or.inr rfl⟩
          · obtain ⟨s₁, s₂, x, y, hsub, hxy⟩ := mem_pathSteps_exists_merge h2'
            exact ⟨s₁, s₂, x, y, .left hsub, hxy⟩
      · obtain ⟨s₁, s₂, x, y, hsub, hxy⟩ := mem_pathSteps_exists_merge he
        exact ⟨s₁, s₂, x, y, .right hsub, hxy⟩

theorem nodup_sym2_pathSteps [DecidableEq α] :
    ∀ {t : BuildTree α} {a b : α}, t.WellFormed → a ∈ t.verts → b ∈ t.verts →
      ((t.pathSteps a b).map fun e ↦ s(e.1, e.2)).Nodup
  | .leaf _, _, _, _, _, _ => List.nodup_nil
  | .merge t₁ t₂ u v, a, b, hval, ha, hb => by
      dsimp only [pathSteps]
      by_cases ha1 : a ∈ t₁.verts <;> by_cases hb1 : b ∈ t₁.verts
      · simp only [ha1, hb1, ↓reduceIte]
        exact nodup_sym2_pathSteps hval.1 ha1 hb1
      · simp only [ha1, hb1, ↓reduceIte, List.map_append, List.map_cons]
        have hb2 : b ∈ t₂.verts := (Finset.mem_union.mp hb).resolve_left hb1
        have hnd1 := nodup_sym2_pathSteps hval.1 ha1 hval.2.2.2.1
        have hnd2 := nodup_sym2_pathSteps hval.2.1 hval.2.2.2.2 hb2
        have huv2 : s(u, v) ∉ (t₂.pathSteps v b).map fun e ↦ s(e.1, e.2) := by
          intro hmem
          obtain ⟨e, he, heq⟩ := List.mem_map.mp hmem
          have hmem2 := mem_verts_of_mem_pathSteps hval.2.1 hval.2.2.2.2 hb2 he
          have hu2 : u ∈ t₂.verts := by
            rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact hmem2.1
            · exact hmem2.2
          exact Finset.disjoint_left.mp hval.2.2.1 hval.2.2.2.1 hu2
        refine List.nodup_append.mpr ⟨hnd1, List.nodup_cons.mpr ⟨huv2, hnd2⟩, ?_⟩
        intro z hz1 w hw2 hzw
        subst hzw
        obtain ⟨e₁, he₁, rfl⟩ := List.mem_map.mp hz1
        have hmem1 := mem_verts_of_mem_pathSteps hval.1 ha1 hval.2.2.2.1 he₁
        rcases List.mem_cons.mp hw2 with heq | hw2'
        · have hv1 : v ∈ t₁.verts := by
            rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact hmem1.2
            · exact hmem1.1
          exact Finset.disjoint_left.mp hval.2.2.1 hv1 hval.2.2.2.2
        · obtain ⟨e₂, he₂, heq⟩ := List.mem_map.mp hw2'
          have hmem2 := mem_verts_of_mem_pathSteps hval.2.1 hval.2.2.2.2 hb2 he₂
          have h12 : e₁.1 ∈ t₂.verts := by
            rcases Sym2.eq_iff.mp heq with ⟨h, _⟩ | ⟨_, h⟩
            · exact h ▸ hmem2.1
            · exact h ▸ hmem2.2
          exact Finset.disjoint_left.mp hval.2.2.1 hmem1.1 h12
      · simp only [ha1, hb1, ↓reduceIte, List.map_append, List.map_cons]
        have ha2 : a ∈ t₂.verts := (Finset.mem_union.mp ha).resolve_left ha1
        have hnd2 := nodup_sym2_pathSteps hval.2.1 ha2 hval.2.2.2.2
        have hnd1 := nodup_sym2_pathSteps hval.1 hval.2.2.2.1 hb1
        have hvu1 : s(v, u) ∉ (t₁.pathSteps u b).map fun e ↦ s(e.1, e.2) := by
          intro hmem
          obtain ⟨e, he, heq⟩ := List.mem_map.mp hmem
          have hmem1 := mem_verts_of_mem_pathSteps hval.1 hval.2.2.2.1 hb1 he
          have hv1 : v ∈ t₁.verts := by
            rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact hmem1.1
            · exact hmem1.2
          exact Finset.disjoint_left.mp hval.2.2.1 hv1 hval.2.2.2.2
        refine List.nodup_append.mpr ⟨hnd2, List.nodup_cons.mpr ⟨hvu1, hnd1⟩, ?_⟩
        intro z hz2 w hw1 hzw
        subst hzw
        obtain ⟨e₂, he₂, rfl⟩ := List.mem_map.mp hz2
        have hmem2 := mem_verts_of_mem_pathSteps hval.2.1 ha2 hval.2.2.2.2 he₂
        rcases List.mem_cons.mp hw1 with heq | hw1'
        · have hu2 : u ∈ t₂.verts := by
            rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact hmem2.2
            · exact hmem2.1
          exact Finset.disjoint_left.mp hval.2.2.1 hval.2.2.2.1 hu2
        · obtain ⟨e₁, he₁, heq⟩ := List.mem_map.mp hw1'
          have hmem1 := mem_verts_of_mem_pathSteps hval.1 hval.2.2.2.1 hb1 he₁
          have h21 : e₂.1 ∈ t₁.verts := by
            rcases Sym2.eq_iff.mp heq with ⟨h, _⟩ | ⟨_, h⟩
            · exact h ▸ hmem1.1
            · exact h ▸ hmem1.2
          exact Finset.disjoint_left.mp hval.2.2.1 h21 hmem2.1
      · simp only [ha1, hb1, ↓reduceIte]
        have ha2 : a ∈ t₂.verts := (Finset.mem_union.mp ha).resolve_left ha1
        have hb2 : b ∈ t₂.verts := (Finset.mem_union.mp hb).resolve_left hb1
        exact nodup_sym2_pathSteps hval.2.1 ha2 hb2

/-- Indicator for whether a directed step `e` crosses the boundary of `S`. -/
@[expose]
def isCrossingStep [DecidableEq α] (S : Finset α) (e : α × α) : Bool :=
  decide (e.1 ∈ S) != decide (e.2 ∈ S)

private lemma countP_crossing_zero_of_subset [DecidableEq α] {t : BuildTree α} {S : Finset α}
    {a b : α} (hval : t.WellFormed) (ha : a ∈ t.verts) (hb : b ∈ t.verts)
    (hsub : t.verts ⊆ S) :
    (t.pathSteps a b).countP (isCrossingStep S) = 0 := by
  rw [List.countP_eq_zero]
  intro e he
  obtain ⟨h1, h2⟩ := mem_verts_of_mem_pathSteps hval ha hb he
  simp [isCrossingStep, hsub h1, hsub h2]

private lemma countP_crossing_zero_of_disjoint [DecidableEq α] {t : BuildTree α} {S : Finset α}
    {a b : α} (hval : t.WellFormed) (ha : a ∈ t.verts) (hb : b ∈ t.verts)
    (hdisj : Disjoint S t.verts) :
    (t.pathSteps a b).countP (isCrossingStep S) = 0 := by
  rw [List.countP_eq_zero]
  intro e he
  obtain ⟨h1, h2⟩ := mem_verts_of_mem_pathSteps hval ha hb he
  have hn1 : e.1 ∉ S := Finset.disjoint_right.mp hdisj h1
  have hn2 : e.2 ∉ S := Finset.disjoint_right.mp hdisj h2
  simp [isCrossingStep, hn1, hn2]

/-- **Subtree Crossing Bound**: any simple path in a valid `BuildTree` `t` crosses the boundary
of any subtree `s ≤ t` at most once per endpoint outside `s`. -/
theorem count_crossing_pathSteps_le [DecidableEq α] {s t : BuildTree α} (h : IsSubtree s t) :
    t.WellFormed → ∀ {a b : α}, a ∈ t.verts → b ∈ t.verts →
      (t.pathSteps a b).countP (isCrossingStep s.verts) ≤
        (if a ∈ s.verts then 0 else 1) + (if b ∈ s.verts then 0 else 1) := by
  induction h with
  | refl =>
      intro hval a b ha hb
      rw [countP_crossing_zero_of_subset hval ha hb (Finset.Subset.refl _)]
      exact Nat.zero_le _
  | left h1 ih =>
      rename_i t₁ t₂ u v
      intro hval a b ha hb
      have hdisj_s2 : Disjoint s.verts t₂.verts :=
        hval.2.2.1.mono_left h1.verts_subset
      dsimp only [pathSteps]
      by_cases ha1 : a ∈ t₁.verts <;> by_cases hb1 : b ∈ t₁.verts
      · simp only [ha1, hb1, ↓reduceIte]
        exact ih hval.1 ha1 hb1
      · simp only [ha1, hb1, ↓reduceIte, List.countP_append, List.countP_cons]
        have hb2 : b ∈ t₂.verts := (Finset.mem_union.mp hb).resolve_left hb1
        have hbn : b ∉ s.verts := Finset.disjoint_right.mp hdisj_s2 hb2
        have hvn : v ∉ s.verts := Finset.disjoint_right.mp hdisj_s2 hval.2.2.2.2
        have h2zero := countP_crossing_zero_of_disjoint hval.2.1 hval.2.2.2.2 hb2 hdisj_s2
        have h1bd := ih hval.1 ha1 hval.2.2.2.1
        rw [h2zero]
        by_cases hus : u ∈ s.verts
        · simp [isCrossingStep, hus, hvn, hbn] at h1bd ⊢
          omega
        · simp [isCrossingStep, hus, hvn, hbn] at h1bd ⊢
          omega
      · simp only [ha1, hb1, ↓reduceIte, List.countP_append, List.countP_cons]
        have ha2 : a ∈ t₂.verts := (Finset.mem_union.mp ha).resolve_left ha1
        have han : a ∉ s.verts := Finset.disjoint_right.mp hdisj_s2 ha2
        have hvn : v ∉ s.verts := Finset.disjoint_right.mp hdisj_s2 hval.2.2.2.2
        have h2zero := countP_crossing_zero_of_disjoint hval.2.1 ha2 hval.2.2.2.2 hdisj_s2
        have h1bd := ih hval.1 hval.2.2.2.1 hb1
        rw [h2zero]
        by_cases hus : u ∈ s.verts
        · simp [isCrossingStep, hus, hvn, han] at h1bd ⊢
          omega
        · simp [isCrossingStep, hus, hvn, han] at h1bd ⊢
          omega
      · simp only [ha1, hb1, ↓reduceIte]
        have ha2 : a ∈ t₂.verts := (Finset.mem_union.mp ha).resolve_left ha1
        have hb2 : b ∈ t₂.verts := (Finset.mem_union.mp hb).resolve_left hb1
        rw [countP_crossing_zero_of_disjoint hval.2.1 ha2 hb2 hdisj_s2]
        exact Nat.zero_le _
  | right h2 ih =>
      rename_i t₁ t₂ u v
      intro hval a b ha hb
      have hdisj_s1 : Disjoint s.verts t₁.verts :=
        hval.2.2.1.symm.mono_left h2.verts_subset
      dsimp only [pathSteps]
      by_cases ha1 : a ∈ t₁.verts <;> by_cases hb1 : b ∈ t₁.verts
      · simp only [ha1, hb1, ↓reduceIte]
        rw [countP_crossing_zero_of_disjoint hval.1 ha1 hb1 hdisj_s1]
        exact Nat.zero_le _
      · simp only [ha1, hb1, ↓reduceIte, List.countP_append, List.countP_cons]
        have hb2 : b ∈ t₂.verts := (Finset.mem_union.mp hb).resolve_left hb1
        have han : a ∉ s.verts := Finset.disjoint_right.mp hdisj_s1 ha1
        have hun : u ∉ s.verts := Finset.disjoint_right.mp hdisj_s1 hval.2.2.2.1
        have h1zero := countP_crossing_zero_of_disjoint hval.1 ha1 hval.2.2.2.1 hdisj_s1
        have h2bd := ih hval.2.1 hval.2.2.2.2 hb2
        rw [h1zero]
        by_cases hvs : v ∈ s.verts
        · simp [isCrossingStep, hvs, hun, han] at h2bd ⊢
          omega
        · simp [isCrossingStep, hvs, hun, han] at h2bd ⊢
          omega
      · simp only [ha1, hb1, ↓reduceIte, List.countP_append, List.countP_cons]
        have ha2 : a ∈ t₂.verts := (Finset.mem_union.mp ha).resolve_left ha1
        have hbn : b ∉ s.verts := Finset.disjoint_right.mp hdisj_s1 hb1
        have hun : u ∉ s.verts := Finset.disjoint_right.mp hdisj_s1 hval.2.2.2.1
        have h1zero := countP_crossing_zero_of_disjoint hval.1 hval.2.2.2.1 hb1 hdisj_s1
        have h2bd := ih hval.2.1 ha2 hval.2.2.2.2
        rw [h1zero]
        by_cases hvs : v ∈ s.verts
        · simp [isCrossingStep, hvs, hun, hbn] at h2bd ⊢
          omega
        · simp [isCrossingStep, hvs, hun, hbn] at h2bd ⊢
          omega
      · simp only [ha1, hb1, ↓reduceIte]
        have ha2 : a ∈ t₂.verts := (Finset.mem_union.mp ha).resolve_left ha1
        have hb2 : b ∈ t₂.verts := (Finset.mem_union.mp hb).resolve_left hb1
        exact ih hval.2.1 ha2 hb2

/-- Corollary: any simple path in `t` crosses any subtree `s ≤ t` at most twice. -/
theorem count_crossing_pathSteps_le_two [DecidableEq α] {s t : BuildTree α} (h : IsSubtree s t)
    (hval : t.WellFormed) {a b : α} (ha : a ∈ t.verts) (hb : b ∈ t.verts) :
    (t.pathSteps a b).countP (isCrossingStep s.verts) ≤ 2 := by
  have h1 := count_crossing_pathSteps_le h hval ha hb
  split_ifs at h1 <;> omega

end BuildTree

end GridTree

end Papers.arxiv_2112_07524.ExcludedGrid

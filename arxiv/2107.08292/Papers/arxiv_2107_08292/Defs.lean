module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mislav Blažević, Stefan Canzar, Khaled
   Elbassioni, Domagoj Matijević, "Anti Tai Mapping for Unordered Labeled Trees",
   arXiv:2107.08292, https://arxiv.org/abs/2107.08292. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Cslib.Foundations.Relation.Defs
public import Mathlib.Combinatorics.Digraph.Basic
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Order.Antichain
public import PaperLib.Combinatorics.SimpleGraph.RootedTree
public import PaperLib.Combinatorics.SimpleGraph.RootedTreePoset

import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Tauto

/-!
# Core Definitions for Anti Tai Mappings and Semi-Independent Antimatchings

This module defines the fundamental objects of Mislav Blažević, Stefan Canzar, Khaled Elbassioni,
and Domagoj Matijević, *Anti Tai Mapping for Unordered Labeled Trees* (`arXiv:2107.08292`,
Sections 1 and 2):

1. **Ancestor order, comparability, root-to-leaf paths, and path intervals** on a finite rooted
   tree `(T, r)` built on `SimpleGraph.IsTree` and `PaperLib.Combinatorics.SimpleGraph.RootedTree`.
2. **Lowest ancestor on a root-to-leaf path** (`lowestAncestorOnPath`, denoted `l(x)` in
   Section 2.2) and the side-subtree decomposition off a descending path `[u, u']`.
3. **Tai mappings, anti Tai mappings, and semi-independent antimatchings (si-antimatchings)**
   (`main.tex:150-195`, Definition 2.1 at `main.tex:210-213`), together with the conflict graph
   `antiTaiGraph` (`main.tex:181`), the equivalence of Equations (1) and (2), the inclusion of
   si-antimatchings into anti Tai mappings, and the valid clique inequalities for `STAB(G)`
   (`main.tex:183-185`).
4. **Weighted optimization primitives** (`mappingWeight`, `maxFinset`, `maxWeightOver`) over an
   arbitrary linearly ordered commutative additive monoid.
-/

public section

namespace Papers.arxiv_2107_08292

open SimpleGraph

/-! ### Weight Optimization Helpers -/

section MappingWeightHelpers

variable {V₁ V₂ R : Type*} [AddCommMonoid R]

/-- Total weight `w(M) = ∑ (x, y) ∈ M, w x y` of a finite relation `M ⊆ V₁ × V₂`. -/
def mappingWeight (w : V₁ → V₂ → R) (M : Finset (V₁ × V₂)) : R :=
  ∑ p ∈ M, w p.1 p.2

/-- The weight of the empty mapping is `0`. -/
@[simp]
theorem mappingWeight_empty (w : V₁ → V₂ → R) :
    mappingWeight w (∅ : Finset (V₁ × V₂)) = 0 := by
  simp [mappingWeight]

/-- The weight of a singleton mapping `{(x, y)}` is `w x y`. -/
@[simp]
theorem mappingWeight_singleton (w : V₁ → V₂ → R) (x : V₁) (y : V₂) :
    mappingWeight w ({(x, y)} : Finset (V₁ × V₂)) = w x y := by
  simp [mappingWeight]

/-- Disjoint union additivity of `mappingWeight`. -/
theorem mappingWeight_union [DecidableEq V₁] [DecidableEq V₂]
    (w : V₁ → V₂ → R) {M₁ M₂ : Finset (V₁ × V₂)} (hd : Disjoint M₁ M₂) :
    mappingWeight w (M₁ ∪ M₂) = mappingWeight w M₁ + mappingWeight w M₂ :=
  Finset.sum_union hd

/-- Monotonicity of `mappingWeight` for nonnegative weights. -/
theorem mappingWeight_mono [LinearOrder R] [IsOrderedAddMonoid R]
    {w : V₁ → V₂ → R} (hw : ∀ x y, 0 ≤ w x y)
    {M₁ M₂ : Finset (V₁ × V₂)} (hsub : M₁ ⊆ M₂) :
    mappingWeight w M₁ ≤ mappingWeight w M₂ :=
  Finset.sum_le_sum_of_subset_of_nonneg hsub fun p _ _ ↦ hw p.1 p.2

/-- Nonnegativity of `mappingWeight` for nonnegative weights. -/
theorem zero_le_mappingWeight [LinearOrder R] [IsOrderedAddMonoid R]
    {w : V₁ → V₂ → R} (hw : ∀ x y, 0 ≤ w x y) (M : Finset (V₁ × V₂)) :
    0 ≤ mappingWeight w M :=
  Finset.sum_nonneg fun p _ ↦ hw p.1 p.2

/-- Sum formula for `mappingWeight`. -/
theorem mappingWeight_eq_sum (w : V₁ → V₂ → R) (M : Finset (V₁ × V₂)) :
    mappingWeight w M = ∑ p ∈ M, w p.1 p.2 := by
  rfl

/-- Swapping coordinates preserves `mappingWeight`. -/
theorem mappingWeight_image_swap [DecidableEq V₁] [DecidableEq V₂]
    (w : V₁ → V₂ → R) (M : Finset (V₁ × V₂)) :
    mappingWeight (fun y x ↦ w x y) (M.image Prod.swap) = mappingWeight w M := by
  simp only [mappingWeight]
  rw [Finset.sum_image (fun _ _ _ _ h ↦ Prod.swap_injective h)]
  rfl

/-- Insert equation for `mappingWeight`. -/
theorem mappingWeight_insert [DecidableEq V₁] [DecidableEq V₂]
    (w : V₁ → V₂ → R) {p : V₁ × V₂} {M : Finset (V₁ × V₂)} (hp : p ∉ M) :
    mappingWeight w (insert p M) = w p.1 p.2 + mappingWeight w M :=
  Finset.sum_insert hp

/-- Disjoint biUnion additivity of `mappingWeight`. -/
theorem mappingWeight_biUnion {ι : Type*} [DecidableEq V₁] [DecidableEq V₂]
    (w : V₁ → V₂ → R) {s : Finset ι} {f : ι → Finset (V₁ × V₂)}
    (hd : Set.PairwiseDisjoint (s : Set ι) f) :
    mappingWeight w (s.biUnion f) = ∑ i ∈ s, mappingWeight w (f i) :=
  Finset.sum_biUnion hd

end MappingWeightHelpers

section MaxHelpers

variable {α R : Type*} [AddCommMonoid R] [LinearOrder R]

/-- The maximum of `f` over a finite set `s`, returning `0` when `s` is empty. -/
@[expose] def maxFinset (s : Finset α) (f : α → R) : R :=
  if h : s.Nonempty then s.sup' h f else 0

/-- `maxFinset` on the empty finset equals `0`. -/
@[simp]
theorem maxFinset_empty (f : α → R) : maxFinset (∅ : Finset α) f = 0 := by
  simp [maxFinset]

/-- `maxFinset` on a singleton finset `{a}` equals `f a`. -/
@[simp]
theorem maxFinset_singleton (a : α) (f : α → R) : maxFinset ({a} : Finset α) f = f a := by
  simp [maxFinset]

/-- `maxFinset` on a non-nonempty finset equals `0`. -/
theorem maxFinset_of_not_nonempty {s : Finset α} (hs : ¬ s.Nonempty) (f : α → R) :
    maxFinset s f = 0 := by
  simp [maxFinset, hs]

/-- `maxFinset` on a nonempty finset equals `Finset.sup'`. -/
theorem maxFinset_eq_sup' {s : Finset α} (hs : s.Nonempty) (f : α → R) :
    maxFinset s f = s.sup' hs f := by
  simp [maxFinset, hs]

/-- Every element of `s` has value at most `maxFinset s f`. -/
theorem le_maxFinset {s : Finset α} {a : α} (ha : a ∈ s) (f : α → R) :
    f a ≤ maxFinset s f := by
  rw [maxFinset_eq_sup' ⟨a, ha⟩]
  exact Finset.le_sup' f ha

/-- `maxFinset s f ≤ c` whenever `0 ≤ c` and every element of `s` satisfies `f a ≤ c`. -/
theorem maxFinset_le {s : Finset α} {f : α → R} {c : R}
    (h0 : 0 ≤ c) (hf : ∀ a ∈ s, f a ≤ c) :
    maxFinset s f ≤ c := by
  by_cases hs : s.Nonempty
  · rw [maxFinset_eq_sup' hs]
    exact Finset.sup'_le hs f hf
  · simp [maxFinset, hs, h0]

/-- `maxFinset s f` is nonnegative whenever `f` is nonnegative on `s`. -/
theorem zero_le_maxFinset {s : Finset α} {f : α → R} (hf : ∀ a ∈ s, 0 ≤ f a) :
    0 ≤ maxFinset s f := by
  by_cases hs : s.Nonempty
  · obtain ⟨a, ha⟩ := hs
    exact (hf a ha).trans (le_maxFinset ha f)
  · simp [maxFinset, hs]

/-- On a nonempty finset, `maxFinset s f` is attained at some element of `s`. -/
theorem exists_mem_maxFinset_eq {s : Finset α} (hs : s.Nonempty) (f : α → R) :
    ∃ a ∈ s, f a = maxFinset s f := by
  obtain ⟨a, ha, hmax⟩ := Finset.exists_mem_eq_sup' hs f
  exact ⟨a, ha, by rw [maxFinset_eq_sup' hs, hmax]⟩

/-- Monotonicity of `maxFinset` with respect to subset inclusion for nonnegative functions. -/
theorem maxFinset_mono {s t : Finset α} {f : α → R}
    (hst : s ⊆ t) (hf : ∀ a ∈ t, 0 ≤ f a) :
    maxFinset s f ≤ maxFinset t f :=
  maxFinset_le (zero_le_maxFinset hf) fun _ ha ↦ le_maxFinset (hst ha) f

/-- Pointwise monotonicity of `maxFinset` for nonnegative upper functions. -/
theorem maxFinset_le_maxFinset {s : Finset α} {f g : α → R}
    (hg : ∀ a ∈ s, 0 ≤ g a) (hfg : ∀ a ∈ s, f a ≤ g a) :
    maxFinset s f ≤ maxFinset s g :=
  maxFinset_le (zero_le_maxFinset hg) fun a ha ↦ (hfg a ha).trans (le_maxFinset ha g)

/-- Maximum weight over all finite mappings `M : Finset (V₁ × V₂)` satisfying `P`. -/
noncomputable def maxWeightOver {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    (P : Finset (V₁ × V₂) → Prop) (w : V₁ → V₂ → R) : R := by
  classical
  exact maxFinset (Finset.univ.filter P) (mappingWeight w)

/-- Every mapping satisfying `P` has weight at most `maxWeightOver P w`. -/
theorem mappingWeight_le_maxWeightOver {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    {P : Finset (V₁ × V₂) → Prop} (w : V₁ → V₂ → R)
    {M : Finset (V₁ × V₂)} (hM : P M) :
    mappingWeight w M ≤ maxWeightOver P w := by
  classical
  unfold maxWeightOver
  exact le_maxFinset (Finset.mem_filter.mpr ⟨Finset.mem_univ M, hM⟩) (mappingWeight w)

/-- `maxWeightOver P w ≤ c` whenever `0 ≤ c` and every `P`-mapping has weight `≤ c`. -/
theorem maxWeightOver_le {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    {P : Finset (V₁ × V₂) → Prop} {w : V₁ → V₂ → R} {c : R}
    (h0 : 0 ≤ c) (hP : ∀ M, P M → mappingWeight w M ≤ c) :
    maxWeightOver P w ≤ c := by
  classical
  unfold maxWeightOver
  exact maxFinset_le h0 fun M hM ↦ hP M (Finset.mem_filter.mp hM).2

/-- Whenever at least one mapping satisfies `P`, `maxWeightOver P w` is attained. -/
theorem exists_maxWeightOver_eq {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    {P : Finset (V₁ × V₂) → Prop} (w : V₁ → V₂ → R)
    (hne : ∃ M, P M) :
    ∃ M, P M ∧ mappingWeight w M = maxWeightOver P w := by
  classical
  obtain ⟨M₀, hM₀⟩ := hne
  have hfilt : (Finset.univ.filter P).Nonempty :=
    ⟨M₀, Finset.mem_filter.mpr ⟨Finset.mem_univ M₀, hM₀⟩⟩
  obtain ⟨M, hM, heq⟩ := exists_mem_maxFinset_eq hfilt (mappingWeight w)
  exact ⟨M, (Finset.mem_filter.mp hM).2, heq⟩

end MaxHelpers

/-! ### Rooted Tree Order, Comparability, Paths, and Intervals -/

section RootedTreeHelpers

variable {V : Type*} {T : SimpleGraph V}

/-- Strict ancestor relation `u < v` in the rooted tree `(T, r)`: `u` is an ancestor of `v`
and `u ≠ v`. -/
@[expose] def StrictAncestor (hT : T.IsTree) (r u v : V) : Prop :=
  hT.IsAncestor r u v ∧ u ≠ v

/-- Characterization of `StrictAncestor`. -/
theorem strictAncestor_iff (hT : T.IsTree) {r u v : V} :
    StrictAncestor hT r u v ↔ hT.IsAncestor r u v ∧ u ≠ v := by
  rfl

/-- Comparability `u ~ v` in the rooted tree `(T, r)`: `u` and `v` lie on a common root-to-leaf
path, equivalently `u ≤ v ∨ v ≤ u` in the ancestor order (`main.tex:189`). -/
@[expose] def TreeComparable (hT : T.IsTree) (r u v : V) : Prop :=
  hT.IsAncestor r u v ∨ hT.IsAncestor r v u

/-- Characterization of `TreeComparable`. -/
theorem treeComparable_iff (hT : T.IsTree) {r u v : V} :
    TreeComparable hT r u v ↔ hT.IsAncestor r u v ∨ hT.IsAncestor r v u := by
  rfl

/-- `TreeComparable` is reflexive. -/
theorem treeComparable_refl (hT : T.IsTree) (r u : V) : TreeComparable hT r u u :=
  Or.inl (hT.isAncestor_refl r u)

/-- `TreeComparable` is symmetric. -/
theorem treeComparable_symm {hT : T.IsTree} {r u v : V} (h : TreeComparable hT r u v) :
    TreeComparable hT r v u :=
  h.symm

/-- `TreeComparable` commutes. -/
theorem treeComparable_comm (hT : T.IsTree) (r u v : V) :
    TreeComparable hT r u v ↔ TreeComparable hT r v u :=
  ⟨treeComparable_symm, treeComparable_symm⟩

/-- `StrictAncestor` is irreflexive. -/
theorem strictAncestor_irrefl (hT : T.IsTree) (r u : V) : ¬ StrictAncestor hT r u u :=
  fun h ↦ h.2 rfl

/-- `StrictAncestor` is transitive. -/
theorem strictAncestor_trans {hT : T.IsTree} {r u v w : V}
    (huv : StrictAncestor hT r u v) (hvw : StrictAncestor hT r v w) :
    StrictAncestor hT r u w :=
  ⟨hT.isAncestor_trans huv.1 hvw.1, fun h ↦ huv.2 (hT.isAncestor_antisymm huv.1 (h ▸ hvw.1))⟩

/-- `StrictAncestor` implies `IsAncestor`. -/
theorem StrictAncestor.isAncestor {hT : T.IsTree} {r u v : V} (h : StrictAncestor hT r u v) :
    hT.IsAncestor r u v :=
  h.1

/-- `StrictAncestor` implies `TreeComparable`. -/
theorem StrictAncestor.comparable {hT : T.IsTree} {r u v : V} (h : StrictAncestor hT r u v) :
    TreeComparable hT r u v :=
  Or.inl h.1

/-- `IsAncestor` followed by `StrictAncestor` gives `StrictAncestor`. -/
theorem strictAncestor_of_isAncestor_of_strictAncestor {hT : T.IsTree} {r u v w : V}
    (huv : hT.IsAncestor r u v) (hvw : StrictAncestor hT r v w) :
    StrictAncestor hT r u w :=
  ⟨hT.isAncestor_trans huv hvw.1, fun h ↦ hvw.2 (hT.isAncestor_antisymm hvw.1 (h ▸ huv))⟩

/-- `StrictAncestor` followed by `IsAncestor` gives `StrictAncestor`. -/
theorem strictAncestor_of_strictAncestor_of_isAncestor {hT : T.IsTree} {r u v w : V}
    (huv : StrictAncestor hT r u v) (hvw : hT.IsAncestor r v w) :
    StrictAncestor hT r u w :=
  ⟨hT.isAncestor_trans huv.1 hvw, fun h ↦ huv.2 (hT.isAncestor_antisymm huv.1 (h ▸ hvw))⟩

/-- Any two ancestors of a common vertex `z` in a rooted tree are comparable. -/
theorem isAncestor_comparable_of_isAncestor_right (hT : T.IsTree) {r a b z : V}
    (ha : hT.IsAncestor r a z) (hb : hT.IsAncestor r b z) :
    TreeComparable hT r a b := by
  have hpa : (hT.uniquePath r a).append (hT.uniquePath a z) = hT.uniquePath r z :=
    hT.uniquePath_append_of_mem_support ha
  by_cases hab : a ∈ (hT.uniquePath r b).support
  · exact Or.inl hab
  · right
    have hbz : b ∈ (hT.uniquePath r a).support ∨ b ∈ (hT.uniquePath a z).support := by
      rw [← Walk.mem_support_append_iff, hpa]
      exact hb
    rcases hbz with hba | hbaz
    · exact hba
    · exfalso
      have hlen_a : T.dist r a + T.dist a z = T.dist r z :=
        hT.isAncestor_iff_dist_add_dist_eq.mp ha
      have hlen_b : T.dist r b + T.dist b z = T.dist r z :=
        hT.isAncestor_iff_dist_add_dist_eq.mp hb
      have hlen_abz : T.dist a b + T.dist b z = T.dist a z :=
        hT.dist_add_dist_eq_of_mem_uniquePath_support hbaz
      have htri : T.dist r b ≤ T.dist r a + T.dist a b := by
        calc
          T.dist r b ≤ ((hT.uniquePath r a).append (hT.uniquePath a b)).length := T.dist_le _
          _ = (hT.uniquePath r a).length + (hT.uniquePath a b).length := Walk.length_append _ _
          _ = T.dist r a + T.dist a b := by
            rw [hT.uniquePath_length_eq_dist, hT.uniquePath_length_eq_dist]
      have heq : T.dist r a + T.dist a b = T.dist r b := by omega
      exact hab (hT.isAncestor_iff_dist_add_dist_eq.mpr heq)

/-- Crucial tree-order lemma: if `u` is comparable with two incomparable vertices `x` and `y`,
then `u` is a strict common ancestor of both `x` and `y`. -/
theorem strictAncestor_of_comparable_of_not_comparable (hT : T.IsTree) {r u x y : V}
    (hux : TreeComparable hT r u x) (huy : TreeComparable hT r u y)
    (hxy : ¬ TreeComparable hT r x y) :
    StrictAncestor hT r u x ∧ StrictAncestor hT r u y := by
  have hux' : hT.IsAncestor r u x := by
    rcases hux with h | hxu
    · exact h
    · exfalso
      rcases huy with huy' | hyu
      · exact hxy (Or.inl (hT.isAncestor_trans hxu huy'))
      · exact hxy (isAncestor_comparable_of_isAncestor_right hT hxu hyu)
  have huy' : hT.IsAncestor r u y := by
    rcases huy with h | hyu
    · exact h
    · exact (hxy (Or.inr (hT.isAncestor_trans hyu hux'))).elim
  refine ⟨⟨hux', fun h ↦ hxy (Or.inl (h ▸ huy'))⟩, ⟨huy', fun h ↦ hxy (Or.inr (h ▸ hux'))⟩⟩

/-- Distinct children of `w` have mutually incomparable sectors. -/
theorem not_comparable_of_mem_sector_child_ne (hT : T.IsTree) {r w c₁ c₂ u v : V}
    (hc₁ : hT.IsChild r w c₁) (hc₂ : hT.IsChild r w c₂) (hne : c₁ ≠ c₂)
    (hu : hT.IsAncestor r c₁ u) (hv : hT.IsAncestor r c₂ v) :
    ¬ TreeComparable hT r u v := by
  rintro (huv | hvu)
  · have hc₁v : hT.IsAncestor r c₁ v := hT.isAncestor_trans hu huv
    exact Set.disjoint_left.mp (hT.disjoint_sector_of_isChild_ne hc₁ hc₂ hne) hc₁v hv
  · have hc₂u : hT.IsAncestor r c₂ u := hT.isAncestor_trans hv hvu
    exact Set.disjoint_left.mp (hT.disjoint_sector_of_isChild_ne hc₁ hc₂ hne) hu hc₂u

/-- A vertex `v` is a leaf of the rooted tree `(T, r)` if it has no children. -/
@[expose] def IsRootedLeaf (hT : T.IsTree) (r v : V) : Prop :=
  hT.children r v = ∅

/-- A vertex `v` is a rooted leaf iff it has no strict descendants. -/
theorem isRootedLeaf_iff_no_strict_desc (hT : T.IsTree) {r v : V} :
    IsRootedLeaf hT r v ↔ ∀ w, hT.IsAncestor r v w → w = v := by
  constructor
  · intro hleaf w hvw
    by_contra hne
    obtain ⟨c, ⟨hvc, _⟩, -⟩ :=
      (hT.mem_sector_ne_iff_existsUnique_child (o := r) (u := v) (v := w)).mp ⟨hvw, hne⟩
    have hc : c ∈ hT.children r v := hvc
    rw [hleaf] at hc
    exact Set.notMem_empty c hc
  · intro hno
    ext c
    simp only [IsTree.mem_children_iff, Set.mem_empty_iff_false, iff_false]
    intro hvc
    exact hvc.ne (hno c hvc.isAncestor).symm

/-- Every vertex in a finite rooted tree has a descendant that is a rooted leaf. -/
theorem exists_rootedLeaf_descendant [Finite V] (hT : T.IsTree) (r v : V) :
    ∃ ℓ, hT.IsAncestor r v ℓ ∧ IsRootedLeaf hT r ℓ := by
  classical
  have := Fintype.ofFinite V
  let s : Finset V := Finset.univ.filter (fun w ↦ hT.IsAncestor r v w)
  have hs : s.Nonempty := ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ v, hT.isAncestor_refl r v⟩⟩
  obtain ⟨ℓ, hℓs, hmax⟩ := s.exists_max_image (T.vertexLength r) hs
  have hvℓ : hT.IsAncestor r v ℓ := (Finset.mem_filter.mp hℓs).2
  refine ⟨ℓ, hvℓ, (isRootedLeaf_iff_no_strict_desc hT).mpr fun w hℓw ↦ ?_⟩
  by_contra hne
  have hws : w ∈ s := Finset.mem_filter.mpr ⟨Finset.mem_univ w, hT.isAncestor_trans hvℓ hℓw⟩
  have hlt := hT.vertexLength_lt_of_isAncestor_ne hℓw (Ne.symm hne)
  have hle := hmax w hws
  omega

/-- The root-to-vertex path `{u | IsAncestor r u v}` in `(T, r)`. -/
@[expose] def rootPath (hT : T.IsTree) (r v : V) : Set V :=
  {u : V | hT.IsAncestor r u v}

/-- Membership in `rootPath hT r v`. -/
@[simp]
theorem mem_rootPath_iff (hT : T.IsTree) {r u v : V} :
    u ∈ rootPath hT r v ↔ hT.IsAncestor r u v :=
  Iff.rfl

/-- A set `P ⊆ V` is a root-to-leaf path in `(T, r)` if `P = rootPath hT r ℓ` for some rooted
leaf `ℓ`. -/
@[expose] def IsRootToLeafPath (hT : T.IsTree) (r : V) (P : Set V) : Prop :=
  ∃ ℓ, IsRootedLeaf hT r ℓ ∧ P = rootPath hT r ℓ

/-- Characterization of `IsRootToLeafPath`. -/
theorem isRootToLeafPath_iff (hT : T.IsTree) (r : V) (P : Set V) :
    IsRootToLeafPath hT r P ↔ ∃ ℓ, IsRootedLeaf hT r ℓ ∧ P = rootPath hT r ℓ := by
  rfl

/-- Every root-to-leaf path contains the root `r`. -/
theorem IsRootToLeafPath.root_mem {hT : T.IsTree} {r : V} {P : Set V}
    (hP : IsRootToLeafPath hT r P) : r ∈ P := by
  obtain ⟨ℓ, _, rfl⟩ := hP
  exact hT.isAncestor_root r ℓ

/-- Every root-to-leaf path is ancestor-closed (downward-closed). -/
theorem IsRootToLeafPath.isAncestor_mem {hT : T.IsTree} {r : V} {P : Set V}
    (hP : IsRootToLeafPath hT r P) {u v : V} (hv : v ∈ P) (huv : hT.IsAncestor r u v) :
    u ∈ P := by
  obtain ⟨ℓ, _, rfl⟩ := hP
  exact hT.isAncestor_trans huv hv

/-- Any two vertices on a root-to-leaf path are comparable. -/
theorem IsRootToLeafPath.comparable {hT : T.IsTree} {r : V} {P : Set V}
    (hP : IsRootToLeafPath hT r P) {u v : V} (hu : u ∈ P) (hv : v ∈ P) :
    TreeComparable hT r u v := by
  obtain ⟨ℓ, _, rfl⟩ := hP
  exact isAncestor_comparable_of_isAncestor_right hT hu hv

/-- Every vertex in a finite rooted tree lies on some root-to-leaf path. -/
theorem exists_isRootToLeafPath_containing [Finite V] (hT : T.IsTree) (r v : V) :
    ∃ P, IsRootToLeafPath hT r P ∧ v ∈ P := by
  obtain ⟨ℓ, hvℓ, hleaf⟩ := exists_rootedLeaf_descendant hT r v
  exact ⟨rootPath hT r ℓ, ⟨ℓ, hleaf, rfl⟩, hvℓ⟩

/-- Any pairwise-comparable subset of a finite rooted tree lies on some root-to-leaf path. -/
theorem exists_isRootToLeafPath_of_pairwise_comparable [Finite V] (hT : T.IsTree) (r : V)
    {S : Set V} (hS : ∀ u ∈ S, ∀ v ∈ S, TreeComparable hT r u v) :
    ∃ P, IsRootToLeafPath hT r P ∧ S ⊆ P := by
  classical
  have := Fintype.ofFinite V
  by_cases hne : S.Nonempty
  · let F : Finset V := Finset.univ.filter (fun u ↦ u ∈ S)
    have hF : F.Nonempty := by
      obtain ⟨u, hu⟩ := hne
      exact ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ u, hu⟩⟩
    obtain ⟨m, hmF, hmax⟩ := F.exists_max_image (T.vertexLength r) hF
    have hmS : m ∈ S := (Finset.mem_filter.mp hmF).2
    obtain ⟨P, hP, hmP⟩ := exists_isRootToLeafPath_containing hT r m
    refine ⟨P, hP, fun u hu ↦ ?_⟩
    rcases hS u hu m hmS with hum | hmu
    · exact hP.isAncestor_mem hmP hum
    · by_cases heq : m = u
      · exact heq ▸ hmP
      · exfalso
        have hlt := hT.vertexLength_lt_of_isAncestor_ne hmu heq
        have hle := hmax u (Finset.mem_filter.mpr ⟨Finset.mem_univ u, hu⟩)
        omega
  · obtain ⟨P, hP, _⟩ := exists_isRootToLeafPath_containing hT r r
    refine ⟨P, hP, fun u hu ↦ (hne ⟨u, hu⟩).elim⟩

/-- The closed path interval `[u, v]` between an ancestor `u` and descendant `v`. -/
@[expose] def pathInterval (hT : T.IsTree) (r u v : V) : Set V :=
  {x : V | hT.IsAncestor r u x ∧ hT.IsAncestor r x v}

/-- Membership in `pathInterval hT r u v`. -/
theorem mem_pathInterval_iff (hT : T.IsTree) {r u v x : V} :
    x ∈ pathInterval hT r u v ↔ hT.IsAncestor r u x ∧ hT.IsAncestor r x v :=
  Iff.rfl

/-- Finite path interval `[u, v]` in a finite rooted tree. -/
noncomputable def pathIntervalFinset (hT : T.IsTree) [Fintype V] (r u v : V) : Finset V := by
  classical
  exact Finset.univ.filter (fun x ↦ hT.IsAncestor r u x ∧ hT.IsAncestor r x v)

/-- Membership in `pathIntervalFinset hT r u v`. -/
@[simp]
theorem mem_pathIntervalFinset_iff (hT : T.IsTree) [Fintype V] {r u v x : V} :
    x ∈ pathIntervalFinset hT r u v ↔ hT.IsAncestor r u x ∧ hT.IsAncestor r x v := by
  classical
  simp [pathIntervalFinset]

/-- `[u, u] = {u}` in `pathIntervalFinset`. -/
@[simp]
theorem pathIntervalFinset_self (hT : T.IsTree) [Fintype V] (r u : V) :
    pathIntervalFinset hT r u u = {u} := by
  ext x
  simp only [mem_pathIntervalFinset_iff, Finset.mem_singleton]
  refine ⟨fun ⟨h1, h2⟩ ↦ hT.isAncestor_antisymm h2 h1, ?_⟩
  rintro rfl
  exact ⟨hT.isAncestor_refl r x, hT.isAncestor_refl r x⟩

/-- Every pair of vertices in `[u, v]` is comparable. -/
theorem treeComparable_of_mem_pathInterval (hT : T.IsTree) {r u v x y : V}
    (hx : x ∈ pathInterval hT r u v) (hy : y ∈ pathInterval hT r u v) :
    TreeComparable hT r x y :=
  isAncestor_comparable_of_isAncestor_right hT hx.2 hy.2

/-- When `u` is a strict ancestor of `v`, `u` is an ancestor of `treeParent r v`. -/
theorem isAncestor_treeParent_of_strictAncestor (hT : T.IsTree) {r u v : V}
    (huv : StrictAncestor hT r u v) :
    hT.IsAncestor r u (hT.treeParent r v) := by
  have hvr : v ≠ r := by
    intro h
    rw [h] at huv
    exact huv.2 (hT.isAncestor_root_iff.mp huv.1)
  rcases (hT.isAncestor_iff_eq_or_isAncestor_treeParent hvr).mp huv.1 with heq | hp
  · exact (huv.2 heq).elim
  · exact hp

/-- When `u` is a strict ancestor of `v`, `[u, v]` splits as `insert v [u, p(v)]`. -/
theorem pathIntervalFinset_eq_insert_parent (hT : T.IsTree) [Fintype V] [DecidableEq V] {r u v : V}
    (huv : StrictAncestor hT r u v) :
    pathIntervalFinset hT r u v = insert v (pathIntervalFinset hT r u (hT.treeParent r v)) := by
  have hvr : v ≠ r := by
    intro h
    rw [h] at huv
    exact huv.2 (hT.isAncestor_root_iff.mp huv.1)
  ext x
  simp only [mem_pathIntervalFinset_iff, Finset.mem_insert]
  constructor
  · rintro ⟨hux, hxv⟩
    rcases (hT.isAncestor_iff_eq_or_isAncestor_treeParent hvr).mp hxv with rfl | hxp
    · exact Or.inl rfl
    · exact Or.inr ⟨hux, hxp⟩
  · rintro (rfl | ⟨hux, hxp⟩)
    · exact ⟨huv.1, hT.isAncestor_refl r x⟩
    · exact ⟨hux, hT.isAncestor_trans hxp (hT.treeParent_isAncestor hvr)⟩

/-- `v` does not lie in `[u, p(v)]` when `u < v`. -/
theorem notMem_pathIntervalFinset_parent (hT : T.IsTree) [Fintype V] {r u v : V}
    (huv : StrictAncestor hT r u v) :
    v ∉ pathIntervalFinset hT r u (hT.treeParent r v) := by
  have hvr : v ≠ r := by
    intro h
    rw [h] at huv
    exact huv.2 (hT.isAncestor_root_iff.mp huv.1)
  intro hmem
  have hv := (mem_pathIntervalFinset_iff hT).mp hmem
  have hchild := hT.isChild_treeParent hvr
  exact hchild.ne (hT.isAncestor_antisymm hchild.isAncestor hv.2)

/-- Finite subtree vertex set `τ(u)` rooted at `u`. -/
noncomputable def sectorFinset (hT : T.IsTree) [Fintype V] (r u : V) : Finset V := by
  classical
  exact Finset.univ.filter (fun v ↦ hT.IsAncestor r u v)

/-- Membership in `sectorFinset hT r u`. -/
@[simp]
theorem mem_sectorFinset_iff (hT : T.IsTree) [Fintype V] {r u v : V} :
    v ∈ sectorFinset hT r u ↔ hT.IsAncestor r u v := by
  classical
  simp [sectorFinset]

/-- The root's sector finset is `Finset.univ`. -/
@[simp]
theorem sectorFinset_root (hT : T.IsTree) [Fintype V] (r : V) :
    sectorFinset hT r r = Finset.univ := by
  ext v
  simp

/-- Strict descendant has strictly smaller `sectorFinset` cardinality. -/
theorem card_sectorFinset_lt_of_strictAncestor (hT : T.IsTree) [Fintype V] {r u v : V}
    (huv : StrictAncestor hT r u v) :
    (sectorFinset hT r v).card < (sectorFinset hT r u).card := by
  apply Finset.card_lt_card
  rw [Finset.ssubset_iff_subset_ne]
  refine ⟨fun w hw ↦ ?_, fun heq ↦ ?_⟩
  · exact (mem_sectorFinset_iff hT).mpr
      (hT.isAncestor_trans huv.1 ((mem_sectorFinset_iff hT).mp hw))
  · have hu : u ∈ sectorFinset hT r v := by
      rw [heq]
      exact (mem_sectorFinset_iff hT).mpr (hT.isAncestor_refl r u)
    exact huv.2 (hT.isAncestor_antisymm huv.1 ((mem_sectorFinset_iff hT).mp hu))

/-- Ancestor has `sectorFinset` cardinality at least as large. -/
theorem card_sectorFinset_le_of_isAncestor (hT : T.IsTree) [Fintype V] {r u v : V}
    (huv : hT.IsAncestor r u v) :
    (sectorFinset hT r v).card ≤ (sectorFinset hT r u).card :=
  Finset.card_le_card fun _ hw ↦ (mem_sectorFinset_iff hT).mpr
    (hT.isAncestor_trans huv ((mem_sectorFinset_iff hT).mp hw))

/-- Strict-descendant finset `τ(u) \ {u}`. -/
noncomputable def strictSectorFinset (hT : T.IsTree) [Fintype V] (r u : V) : Finset V := by
  classical
  exact (sectorFinset hT r u).erase u

/-- Membership in `strictSectorFinset hT r u`. -/
@[simp]
theorem mem_strictSectorFinset_iff (hT : T.IsTree) [Fintype V] {r u v : V} :
    v ∈ strictSectorFinset hT r u ↔ StrictAncestor hT r u v := by
  classical
  simp only [strictSectorFinset, Finset.mem_erase, mem_sectorFinset_iff, StrictAncestor]
  exact ⟨fun ⟨hne, ha⟩ ↦ ⟨ha, hne.symm⟩, fun ⟨ha, hne⟩ ↦ ⟨hne.symm, ha⟩⟩

/-- Finite children set `c(u)` in a finite rooted tree (not requiring a `LocallyFinite` instance
in the type signature). -/
noncomputable def childrenFin (hT : T.IsTree) [Fintype V] (r u : V) : Finset V := by
  classical
  exact Finset.univ.filter (fun v ↦ hT.IsChild r u v)

/-- Membership in `childrenFin hT r u`. -/
@[simp]
theorem mem_childrenFin_iff (hT : T.IsTree) [Fintype V] {r u v : V} :
    v ∈ childrenFin hT r u ↔ hT.IsChild r u v := by
  classical
  simp [childrenFin]

/-- The strict descendants of `u` partition as the disjoint union of the sectors of its children. -/
theorem strictSectorFinset_eq_biUnion_children (hT : T.IsTree) [Fintype V] [DecidableEq V]
    (r u : V) :
    strictSectorFinset hT r u = (childrenFin hT r u).biUnion (sectorFinset hT r) := by
  ext v
  simp only [mem_strictSectorFinset_iff, StrictAncestor, Finset.mem_biUnion, mem_childrenFin_iff,
    mem_sectorFinset_iff]
  constructor
  · rintro ⟨huv, hne⟩
    obtain ⟨c, ⟨huc, hcv⟩, -⟩ :=
      (hT.mem_sector_ne_iff_existsUnique_child (o := r) (u := u) (v := v)).mp ⟨huv, hne.symm⟩
    exact ⟨c, huc, hcv⟩
  · rintro ⟨c, huc, hcv⟩
    refine ⟨hT.isAncestor_trans huc.isAncestor hcv, ?_⟩
    rintro rfl
    exact hT.notMem_sector_of_isChild huc hcv

/-- The side children attached along `[u, p(u')]` off the descending path `[u, u']`:
`c(x) \ [u, u']` for `x ∈ [u, p(u')]`. -/
noncomputable def sideChildrenFin (hT : T.IsTree) [Fintype V] (r u u' x : V) : Finset V := by
  classical
  exact (childrenFin hT r x).filter (fun y ↦ y ∉ pathIntervalFinset hT r u u')

/-- Membership in `sideChildrenFin hT r u u' x`. -/
@[simp]
theorem mem_sideChildrenFin_iff (hT : T.IsTree) [Fintype V] {r u u' x y : V} :
    y ∈ sideChildrenFin hT r u u' x ↔ hT.IsChild r x y ∧ ¬ (hT.IsAncestor r u y ∧
      hT.IsAncestor r y u') := by
  classical
  simp [sideChildrenFin]

/-- For `u < u'`, every side child `y ∈ c(x) \ [u, u']` with `x ∈ [u, p(u')]` has its entire
subtree `τ(y)` incomparable with `τ(u')`. -/
theorem not_comparable_sideChild_sector_target (hT : T.IsTree) [Fintype V] {r u u' x y a b : V}
    (huu' : StrictAncestor hT r u u')
    (hx : x ∈ pathIntervalFinset hT r u (hT.treeParent r u'))
    (hy : y ∈ sideChildrenFin hT r u u' x)
    (ha : hT.IsAncestor r y a) (hb : hT.IsAncestor r u' b) :
    ¬ TreeComparable hT r a b := by
  have hx' := (mem_pathIntervalFinset_iff hT).mp hx
  have hy' := (mem_sideChildrenFin_iff hT).mp hy
  have hu'r : u' ≠ r := by
    intro h
    rw [h] at huu'
    exact huu'.2 (hT.isAncestor_root_iff.mp huu'.1)
  have hxu' : StrictAncestor hT r x u' :=
    strictAncestor_of_isAncestor_of_strictAncestor hx'.2
      ⟨hT.treeParent_isAncestor hu'r, (hT.isChild_treeParent hu'r).ne⟩
  obtain ⟨c, ⟨hxc, hcu'⟩, -⟩ :=
    (hT.mem_sector_ne_iff_existsUnique_child (o := r) (u := x) (v := u')).mp
      ⟨hxu'.1, hxu'.2.symm⟩
  have hyc : y ≠ c := by
    rintro rfl
    exact hy'.2 ⟨hT.isAncestor_trans hx'.1 hy'.1.isAncestor, hcu'⟩
  exact not_comparable_of_mem_sector_child_ne hT hy'.1 hxc hyc ha (hT.isAncestor_trans hcu' hb)

/-- Distinct side children attached along `[u, p(u')]` have mutually incomparable subtrees. -/
theorem not_comparable_sideChild_sectors (hT : T.IsTree) [Fintype V]
    {r u u' x₁ x₂ y₁ y₂ a₁ a₂ : V}
    (huu' : StrictAncestor hT r u u')
    (hx₁ : x₁ ∈ pathIntervalFinset hT r u (hT.treeParent r u'))
    (hx₂ : x₂ ∈ pathIntervalFinset hT r u (hT.treeParent r u'))
    (hy₁ : y₁ ∈ sideChildrenFin hT r u u' x₁)
    (hy₂ : y₂ ∈ sideChildrenFin hT r u u' x₂)
    (hne : y₁ ≠ y₂)
    (ha₁ : hT.IsAncestor r y₁ a₁) (ha₂ : hT.IsAncestor r y₂ a₂) :
    ¬ TreeComparable hT r a₁ a₂ := by
  have hx₁' := (mem_pathIntervalFinset_iff hT).mp hx₁
  have hx₂' := (mem_pathIntervalFinset_iff hT).mp hx₂
  have hy₁' := (mem_sideChildrenFin_iff hT).mp hy₁
  have hy₂' := (mem_sideChildrenFin_iff hT).mp hy₂
  have hu'r : u' ≠ r := by
    intro h
    rw [h] at huu'
    exact huu'.2 (hT.isAncestor_root_iff.mp huu'.1)
  rcases isAncestor_comparable_of_isAncestor_right hT hx₁'.2 hx₂'.2 with h12 | h21
  · by_cases hx : x₁ = x₂
    · subst hx
      exact not_comparable_of_mem_sector_child_ne hT hy₁'.1 hy₂'.1 hne ha₁ ha₂
    · obtain ⟨c, ⟨hx₁c, hcx₂⟩, -⟩ :=
        (hT.mem_sector_ne_iff_existsUnique_child (o := r) (u := x₁) (v := x₂)).mp
          ⟨h12, Ne.symm hx⟩
      have hy₁c : y₁ ≠ c := by
        rintro rfl
        exact hy₁'.2 ⟨hT.isAncestor_trans hx₁'.1 hy₁'.1.isAncestor,
          hT.isAncestor_trans hcx₂ (hT.isAncestor_trans hx₂'.2 (hT.treeParent_isAncestor hu'r))⟩
      exact not_comparable_of_mem_sector_child_ne hT hy₁'.1 hx₁c hy₁c ha₁
        (hT.isAncestor_trans hcx₂ (hT.isAncestor_trans hy₂'.1.isAncestor ha₂))
  · by_cases hx : x₂ = x₁
    · subst hx
      exact not_comparable_of_mem_sector_child_ne hT hy₁'.1 hy₂'.1 hne ha₁ ha₂
    · obtain ⟨c, ⟨hx₂c, hcx₁⟩, -⟩ :=
        (hT.mem_sector_ne_iff_existsUnique_child (o := r) (u := x₂) (v := x₁)).mp
          ⟨h21, Ne.symm hx⟩
      have hy₂c : y₂ ≠ c := by
        rintro rfl
        exact hy₂'.2 ⟨hT.isAncestor_trans hx₂'.1 hy₂'.1.isAncestor,
          hT.isAncestor_trans hcx₁ (hT.isAncestor_trans hx₁'.2 (hT.treeParent_isAncestor hu'r))⟩
      exact fun h ↦ not_comparable_of_mem_sector_child_ne hT hy₂'.1 hx₂c hy₂c ha₂
        (hT.isAncestor_trans hcx₁ (hT.isAncestor_trans hy₁'.1.isAncestor ha₁)) h.symm

/-- Every vertex `w ∈ τ(u) \ τ(u')` not on `[u, u']` lies in the subtree `τ(y)` of a unique
side child `y ∈ c(x) \ [u, u']` attached at `x ∈ [u, p(u')]`. -/
theorem exists_sideChild_of_mem_sector_not_mem_path (hT : T.IsTree) [Fintype V]
    {r u u' w : V} (huu' : StrictAncestor hT r u u')
    (hwu : hT.IsAncestor r u w) (hw_not_path : w ∉ pathInterval hT r u u')
    (hw_not_desc : ¬ hT.IsAncestor r u' w) :
    ∃ x ∈ pathIntervalFinset hT r u (hT.treeParent r u'),
      ∃ y ∈ sideChildrenFin hT r u u' x, hT.IsAncestor r y w := by
  classical
  let s : Finset V := (pathIntervalFinset hT r u u').filter (fun x ↦ hT.IsAncestor r x w)
  have hu_mem : u ∈ s := Finset.mem_filter.mpr
    ⟨(mem_pathIntervalFinset_iff hT).mpr ⟨hT.isAncestor_refl r u, huu'.1⟩, hwu⟩
  obtain ⟨x, hxs, hmax⟩ := s.exists_max_image (T.vertexLength r) ⟨u, hu_mem⟩
  have hx_int : hT.IsAncestor r u x ∧ hT.IsAncestor r x u' :=
    (mem_pathIntervalFinset_iff hT).mp (Finset.mem_filter.mp hxs).1
  have hxw : hT.IsAncestor r x w := (Finset.mem_filter.mp hxs).2
  have hxu' : x ≠ u' := fun h ↦ hw_not_desc (h ▸ hxw)
  have hx_parent : x ∈ pathIntervalFinset hT r u (hT.treeParent r u') :=
    (mem_pathIntervalFinset_iff hT).mpr
      ⟨hx_int.1, isAncestor_treeParent_of_strictAncestor hT ⟨hx_int.2, hxu'⟩⟩
  have hwx : w ≠ x := fun h ↦ hw_not_path (h ▸ hx_int)
  obtain ⟨y, ⟨hxy, hyw⟩, -⟩ :=
    (hT.mem_sector_ne_iff_existsUnique_child (o := r) (u := x) (v := w)).mp ⟨hxw, hwx⟩
  refine ⟨x, hx_parent, y, (mem_sideChildrenFin_iff hT).mpr ⟨hxy, ?_⟩, hyw⟩
  rintro ⟨huy, hyu'⟩
  have hys : y ∈ s := Finset.mem_filter.mpr
    ⟨(mem_pathIntervalFinset_iff hT).mpr ⟨huy, hyu'⟩, hyw⟩
  have hle := hmax y hys
  have hlt := hT.vertexLength_lt_of_isAncestor_ne hxy.isAncestor hxy.ne
  omega

private theorem exists_lowestAncestorOnPath [Finite V] (hT : T.IsTree) (r : V)
    (P : Set V) (hP : IsRootToLeafPath hT r P) (x : V) :
    ∃ p ∈ P, hT.IsAncestor r p x ∧ ∀ q ∈ P, hT.IsAncestor r q x → hT.IsAncestor r q p := by
  classical
  have := Fintype.ofFinite V
  let s : Finset V := Finset.univ.filter (fun p ↦ p ∈ P ∧ hT.IsAncestor r p x)
  have hs : s.Nonempty :=
    ⟨r, Finset.mem_filter.mpr ⟨Finset.mem_univ r, hP.root_mem, hT.isAncestor_root r x⟩⟩
  obtain ⟨p, hps, hmax⟩ := s.exists_max_image (T.vertexLength r) hs
  have hpP : p ∈ P := (Finset.mem_filter.mp hps).2.1
  have hpx : hT.IsAncestor r p x := (Finset.mem_filter.mp hps).2.2
  refine ⟨p, hpP, hpx, fun q hqP hqx ↦ ?_⟩
  rcases isAncestor_comparable_of_isAncestor_right hT hqx hpx with hqp | hpq
  · exact hqp
  · by_cases heq : p = q
    · exact heq ▸ hT.isAncestor_refl r p
    · exfalso
      have hqs : q ∈ s := Finset.mem_filter.mpr ⟨Finset.mem_univ q, hqP, hqx⟩
      have hle := hmax q hqs
      have hlt := hT.vertexLength_lt_of_isAncestor_ne hpq heq
      omega

/-- Lowest ancestor `l(x)` of `x` on a root-to-leaf path `P` in a finite rooted tree
(`main.tex:301`). It is the unique deepest ancestor of `x` belonging to `P`. -/
noncomputable def lowestAncestorOnPath [Finite V] (hT : T.IsTree) (r : V)
    (P : Set V) (hP : IsRootToLeafPath hT r P) (x : V) : V :=
  Classical.choose (exists_lowestAncestorOnPath hT r P hP x)

/-- `lowestAncestorOnPath` lies on `P`. -/
theorem lowestAncestorOnPath_mem [Finite V] (hT : T.IsTree) (r : V)
    (P : Set V) (hP : IsRootToLeafPath hT r P) (x : V) :
    lowestAncestorOnPath hT r P hP x ∈ P :=
  (Classical.choose_spec (exists_lowestAncestorOnPath hT r P hP x)).1

/-- `lowestAncestorOnPath` is an ancestor of `x`. -/
theorem lowestAncestorOnPath_isAncestor [Finite V] (hT : T.IsTree) (r : V)
    (P : Set V) (hP : IsRootToLeafPath hT r P) (x : V) :
    hT.IsAncestor r (lowestAncestorOnPath hT r P hP x) x :=
  (Classical.choose_spec (exists_lowestAncestorOnPath hT r P hP x)).2.1

/-- Every ancestor of `x` lying on `P` is an ancestor of `lowestAncestorOnPath hT r P hP x`. -/
theorem isAncestor_lowestAncestorOnPath_of_mem [Finite V] (hT : T.IsTree) (r : V)
    (P : Set V) (hP : IsRootToLeafPath hT r P) {x p : V}
    (hpP : p ∈ P) (hpx : hT.IsAncestor r p x) :
    hT.IsAncestor r p (lowestAncestorOnPath hT r P hP x) :=
  (Classical.choose_spec (exists_lowestAncestorOnPath hT r P hP x)).2.2 p hpP hpx

/-- If `x ∈ P`, then `lowestAncestorOnPath hT r P hP x = x`. -/
theorem lowestAncestorOnPath_eq_self [Finite V] (hT : T.IsTree) (r : V)
    (P : Set V) (hP : IsRootToLeafPath hT r P) {x : V} (hx : x ∈ P) :
    lowestAncestorOnPath hT r P hP x = x :=
  hT.isAncestor_antisymm
    (lowestAncestorOnPath_isAncestor hT r P hP x)
    (isAncestor_lowestAncestorOnPath_of_mem hT r P hP hx (hT.isAncestor_refl r x))

/-- For `p ∈ P` and `x ∉ P`, `p` is comparable with `x` iff `p` is an ancestor of `l(x)`. -/
theorem comparable_iff_isAncestor_lowestAncestorOnPath [Finite V] (hT : T.IsTree) (r : V)
    (P : Set V) (hP : IsRootToLeafPath hT r P) {p x : V} (hp : p ∈ P) (hx : x ∉ P) :
    TreeComparable hT r p x ↔ hT.IsAncestor r p (lowestAncestorOnPath hT r P hP x) := by
  constructor
  · rintro (hpx | hxp)
    · exact isAncestor_lowestAncestorOnPath_of_mem hT r P hP hp hpx
    · exact (hx (hP.isAncestor_mem hp hxp)).elim
  · intro hpl
    exact Or.inl (hT.isAncestor_trans hpl (lowestAncestorOnPath_isAncestor hT r P hP x))

/-- For `p ∈ P` and `x ∉ P`, `l(x) < p` iff `p` and `x` are incomparable. -/
theorem strictAncestor_lowestAncestorOnPath_iff_not_comparable [Finite V] (hT : T.IsTree) (r : V)
    (P : Set V) (hP : IsRootToLeafPath hT r P) {p x : V} (hp : p ∈ P) (hx : x ∉ P) :
    StrictAncestor hT r (lowestAncestorOnPath hT r P hP x) p ↔ ¬ TreeComparable hT r p x := by
  rw [comparable_iff_isAncestor_lowestAncestorOnPath hT r P hP hp hx]
  have hcomp := hP.comparable (lowestAncestorOnPath_mem hT r P hP x) hp
  constructor
  · rintro ⟨hlp, hne⟩ hpl
    exact hne (hT.isAncestor_antisymm hlp hpl)
  · intro hnot
    rcases hcomp with hlp | hpl
    · exact ⟨hlp, fun heq ↦ hnot (heq ▸ hT.isAncestor_refl r p)⟩
    · exact (hnot hpl).elim

end RootedTreeHelpers

/-! ### Tai Mapping, Anti Tai Mapping, Si-Antimatching, and Conflict Graph -/

section MappingRelations

variable {V₁ V₂ : Type*}

/-- Image `M(A) = {y | ∃ x ∈ A, (x, y) ∈ M}` of a set `A ⊆ V₁` under a relation `M ⊆ V₁ × V₂`
(`main.tex:224`). -/
@[expose] def relImage (M : Set (V₁ × V₂)) (A : Set V₁) : Set V₂ :=
  {y : V₂ | ∃ x ∈ A, (x, y) ∈ M}

/-- Preimage `M⁻¹(B) = {x | ∃ y ∈ B, (x, y) ∈ M}` of a set `B ⊆ V₂` under a relation `M ⊆ V₁ × V₂`
(`main.tex:226`). -/
@[expose] def relPreimage (M : Set (V₁ × V₂)) (B : Set V₂) : Set V₁ :=
  {x : V₁ | ∃ y ∈ B, (x, y) ∈ M}

/-- Left incident vertex set `V₁^M` (`main.tex:228`). -/
@[expose] def domSet (M : Set (V₁ × V₂)) : Set V₁ :=
  {x : V₁ | ∃ y : V₂, (x, y) ∈ M}

/-- Right incident vertex set `V₂^M` (`main.tex:228`). -/
@[expose] def codSet (M : Set (V₁ × V₂)) : Set V₂ :=
  {y : V₂ | ∃ x : V₁, (x, y) ∈ M}

/-- Membership characterization of `relImage`. -/
theorem mem_relImage_iff {M : Set (V₁ × V₂)} {A : Set V₁} {y : V₂} :
    y ∈ relImage M A ↔ ∃ x ∈ A, (x, y) ∈ M :=
  Iff.rfl

/-- Membership characterization of `relPreimage`. -/
theorem mem_relPreimage_iff {M : Set (V₁ × V₂)} {B : Set V₂} {x : V₁} :
    x ∈ relPreimage M B ↔ ∃ y ∈ B, (x, y) ∈ M :=
  Iff.rfl

/-- Membership characterization of `domSet`. -/
theorem mem_domSet_iff {M : Set (V₁ × V₂)} {x : V₁} :
    x ∈ domSet M ↔ ∃ y : V₂, (x, y) ∈ M :=
  Iff.rfl

/-- Membership characterization of `codSet`. -/
theorem mem_codSet_iff {M : Set (V₁ × V₂)} {y : V₂} :
    y ∈ codSet M ↔ ∃ x : V₁, (x, y) ∈ M :=
  Iff.rfl

/-- Tai mapping in the two-clause form of Equation (1) (`main.tex:152-154`) for partial orders
`le₁`, `le₂`. -/
def IsTaiMappingEq1 (le₁ : V₁ → V₁ → Prop) (le₂ : V₂ → V₂ → Prop)
    (M : Set (V₁ × V₂)) : Prop :=
  ∀ ⦃p⦄, p ∈ M → ∀ ⦃q⦄, q ∈ M → p ≠ q →
    ((p.1 = q.1 ↔ p.2 = q.2) ∧
      ((le₁ p.1 q.1 ∧ p.1 ≠ q.1) ↔ (le₂ p.2 q.2 ∧ p.2 ≠ q.2)))

/-- Tai mapping in the concise form of Equation (2) (`main.tex:161-163`) for partial orders
`le₁`, `le₂`. -/
def IsTaiMappingOn (le₁ : V₁ → V₁ → Prop) (le₂ : V₂ → V₂ → Prop)
    (M : Set (V₁ × V₂)) : Prop :=
  ∀ ⦃p⦄, p ∈ M → ∀ ⦃q⦄, q ∈ M → p ≠ q → (le₁ p.1 q.1 ↔ le₂ p.2 q.2)

/-- Anti Tai mapping as defined in Equation (3) (`main.tex:178-180`) for partial orders
`le₁`, `le₂`. -/
def IsAntiTaiMappingOn (le₁ : V₁ → V₁ → Prop) (le₂ : V₂ → V₂ → Prop)
    (M : Set (V₁ × V₂)) : Prop :=
  ∀ ⦃p⦄, p ∈ M → ∀ ⦃q⦄, q ∈ M → p ≠ q →
    ((le₁ p.1 q.1 ↔ ¬ le₂ p.2 q.2) ∨ (le₁ q.1 p.1 ↔ ¬ le₂ q.2 p.2))

/-- Semi-independent antimatching (si-antimatching) as defined in Equation (5) (`main.tex:192-194`)
and Definition 2.1 (`main.tex:210-213`). -/
def IsSiAntimatchingOn (le₁ : V₁ → V₁ → Prop) (le₂ : V₂ → V₂ → Prop)
    (M : Set (V₁ × V₂)) : Prop :=
  ∀ ⦃p⦄, p ∈ M → ∀ ⦃q⦄, q ∈ M → p ≠ q →
    ((le₁ p.1 q.1 ∨ le₁ q.1 p.1) ↔ ¬ (le₂ p.2 q.2 ∨ le₂ q.2 p.2))

/-- Equivalence of Equations (1) and (2) (`main.tex:152-163`) for any two partial orders `le₁`,
`le₂`. -/
theorem isTaiMappingEq1_iff_isTaiMappingOn
    {le₁ : V₁ → V₁ → Prop} {le₂ : V₂ → V₂ → Prop}
    (h₁ : IsPartialOrder V₁ le₁) (h₂ : IsPartialOrder V₂ le₂)
    (M : Set (V₁ × V₂)) :
    IsTaiMappingEq1 le₁ le₂ M ↔ IsTaiMappingOn le₁ le₂ M := by
  constructor
  · intro h p hp q hq hpq
    obtain ⟨heq, hlt⟩ := h hp hq hpq
    constructor
    · intro hle₁
      by_cases h1 : p.1 = q.1
      · rw [heq.mp h1]
        exact h₂.refl q.2
      · exact (hlt.mp ⟨hle₁, h1⟩).1
    · intro hle₂
      by_cases h2 : p.2 = q.2
      · rw [heq.mpr h2]
        exact h₁.refl q.1
      · exact (hlt.mpr ⟨hle₂, h2⟩).1
  · intro h p hp q hq hpq
    have hpq' := h hp hq hpq
    have hqp' := h hq hp hpq.symm
    have hne1 : p.1 ≠ q.1 := by
      intro h1
      have h2 : p.2 = q.2 :=
        h₂.antisymm _ _ (hpq'.mp (h1 ▸ h₁.refl q.1)) (hqp'.mp (h1 ▸ h₁.refl q.1))
      exact hpq (Prod.ext h1 h2)
    have hne2 : p.2 ≠ q.2 := by
      intro h2
      have h1 : p.1 = q.1 :=
        h₁.antisymm _ _ (hpq'.mpr (h2 ▸ h₂.refl q.2)) (hqp'.mpr (h2 ▸ h₂.refl q.2))
      exact hpq (Prod.ext h1 h2)
    refine ⟨⟨fun h1 ↦ (hne1 h1).elim, fun h2 ↦ (hne2 h2).elim⟩, ?_⟩
    exact ⟨fun ⟨hle, _⟩ ↦ ⟨hpq'.mp hle, hne2⟩, fun ⟨hle, _⟩ ↦ ⟨hpq'.mpr hle, hne1⟩⟩

/-- Every si-antimatching is an anti Tai mapping (`main.tex:195`). -/
theorem isAntiTaiMappingOn_of_isSiAntimatchingOn
    {le₁ : V₁ → V₁ → Prop} {le₂ : V₂ → V₂ → Prop} {M : Set (V₁ × V₂)}
    (hM : IsSiAntimatchingOn le₁ le₂ M) :
    IsAntiTaiMappingOn le₁ le₂ M := by
  intro p hp q hq hpq
  have h := hM hp hq hpq
  by_cases h1 : le₁ p.1 q.1 ∨ le₁ q.1 p.1
  · have h2 : ¬ (le₂ p.2 q.2 ∨ le₂ q.2 p.2) := h.mp h1
    push Not at h2
    rcases h1 with hpq1 | hqp1
    · exact Or.inl ⟨fun _ ↦ h2.1, fun _ ↦ hpq1⟩
    · exact Or.inr ⟨fun _ ↦ h2.2, fun _ ↦ hqp1⟩
  · have h2 : le₂ p.2 q.2 ∨ le₂ q.2 p.2 := by
      by_contra hnot
      exact h1 (h.mpr hnot)
    push Not at h1
    rcases h2 with hpq2 | hqp2
    · exact Or.inl ⟨fun hle ↦ (h1.1 hle).elim, fun hnot ↦ (hnot hpq2).elim⟩
    · exact Or.inr ⟨fun hle ↦ (h1.2 hle).elim, fun hnot ↦ (hnot hqp2).elim⟩

/-- The conflict graph `G = (V₁ × V₂, E)` of Section 1 (`main.tex:181`), where distinct pairs
`(x, y)` and `(x', y')` are adjacent iff they satisfy Equation (3). -/
def antiTaiGraphOn (le₁ : V₁ → V₁ → Prop) (le₂ : V₂ → V₂ → Prop) : SimpleGraph (V₁ × V₂) where
  Adj p q := p ≠ q ∧ ((le₁ p.1 q.1 ↔ ¬ le₂ p.2 q.2) ∨ (le₁ q.1 p.1 ↔ ¬ le₂ q.2 p.2))
  symm := ⟨fun _ _ ⟨hne, h⟩ ↦ ⟨hne.symm, h.symm⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

/-- Independent sets in `antiTaiGraphOn` are precisely Tai mappings (`main.tex:181`). -/
theorem isIndepSet_antiTaiGraphOn_iff_isTaiMappingOn
    (le₁ : V₁ → V₁ → Prop) (le₂ : V₂ → V₂ → Prop) (M : Set (V₁ × V₂)) :
    (antiTaiGraphOn le₁ le₂).IsIndepSet M ↔ IsTaiMappingOn le₁ le₂ M := by
  constructor
  · intro h p hp q hq hpq
    have hna : ¬ (antiTaiGraphOn le₁ le₂).Adj p q := h hp hq hpq
    simp only [antiTaiGraphOn, hpq, ne_eq, not_false_eq_true, true_and, not_or] at hna
    have h1 := hna.1
    by_contra hnot
    exact h1 (by tauto)
  · intro h p hp q hq hpq hadj
    have hpq' := h hp hq hpq
    have hqp' := h hq hp hpq.symm
    rcases hadj.2 with h1 | h2
    · exact (by tauto : False)
    · exact (by tauto : False)

/-- Cliques in `antiTaiGraphOn` are precisely anti Tai mappings (`main.tex:181`). -/
theorem isClique_antiTaiGraphOn_iff_isAntiTaiMappingOn
    (le₁ : V₁ → V₁ → Prop) (le₂ : V₂ → V₂ → Prop) (M : Set (V₁ × V₂)) :
    (antiTaiGraphOn le₁ le₂).IsClique M ↔ IsAntiTaiMappingOn le₁ le₂ M := by
  constructor
  · intro h p hp q hq hpq
    exact (h hp hq hpq).2
  · intro h p hp q hq hpq
    exact ⟨hpq, h hp hq hpq⟩

/-- Valid clique inequality for `QSTAB(G)` (`main.tex:183-185`): any Tai mapping `I` and any anti
Tai mapping `Q` intersect in at most one pair. -/
theorem card_inter_le_one_of_isTaiMappingOn_of_isAntiTaiMappingOn [DecidableEq V₁] [DecidableEq V₂]
    {le₁ : V₁ → V₁ → Prop} {le₂ : V₂ → V₂ → Prop}
    {I Q : Finset (V₁ × V₂)}
    (hI : IsTaiMappingOn le₁ le₂ (I : Set (V₁ × V₂)))
    (hQ : IsAntiTaiMappingOn le₁ le₂ (Q : Set (V₁ × V₂))) :
    (I ∩ Q).card ≤ 1 := by
  rw [Finset.card_le_one]
  intro p hp q hq
  by_contra hpq
  have hpI : p ∈ (I : Set (V₁ × V₂)) := (Finset.mem_inter.mp hp).1
  have hqI : q ∈ (I : Set (V₁ × V₂)) := (Finset.mem_inter.mp hq).1
  have hpQ : p ∈ (Q : Set (V₁ × V₂)) := (Finset.mem_inter.mp hp).2
  have hqQ : q ∈ (Q : Set (V₁ × V₂)) := (Finset.mem_inter.mp hq).2
  have h1 := hI hpI hqI hpq
  have h2 := hI hqI hpI (Ne.symm hpq)
  rcases hQ hpQ hqQ hpq with h3 | h4 <;> tauto

/-- Anti Tai mapping is symmetric under swapping the two coordinates. -/
theorem isAntiTaiMappingOn_swap {le₁ : V₁ → V₁ → Prop} {le₂ : V₂ → V₂ → Prop}
    {M : Set (V₁ × V₂)} (hM : IsAntiTaiMappingOn le₁ le₂ M) :
    IsAntiTaiMappingOn le₂ le₁ (Prod.swap '' M) := by
  rintro ⟨y, x⟩ ⟨⟨x', y'⟩, hp, h1⟩ ⟨y₂, x₂⟩ ⟨⟨x₂', y₂'⟩, hq, h2⟩ hne
  simp only [Prod.swap_prod_mk, Prod.mk.injEq] at h1 h2
  rcases h1 with ⟨rfl, rfl⟩
  rcases h2 with ⟨rfl, rfl⟩
  have hne' : (x', y') ≠ (x₂', y₂') := fun h ↦ hne (by cases h; rfl)
  rcases hM hp hq hne' with h | h
  · exact Or.inl (by tauto)
  · exact Or.inr (by tauto)

/-- Si-antimatching is symmetric under swapping the two coordinates. -/
theorem isSiAntimatchingOn_swap {le₁ : V₁ → V₁ → Prop} {le₂ : V₂ → V₂ → Prop}
    {M : Set (V₁ × V₂)} (hM : IsSiAntimatchingOn le₁ le₂ M) :
    IsSiAntimatchingOn le₂ le₁ (Prod.swap '' M) := by
  rintro ⟨y, x⟩ ⟨⟨x', y'⟩, hp, h1⟩ ⟨y₂, x₂⟩ ⟨⟨x₂', y₂'⟩, hq, h2⟩ hne
  simp only [Prod.swap_prod_mk, Prod.mk.injEq] at h1 h2
  rcases h1 with ⟨rfl, rfl⟩
  rcases h2 with ⟨rfl, rfl⟩
  have hne' : (x', y') ≠ (x₂', y₂') := fun h ↦ hne (by cases h; rfl)
  have h := hM hp hq hne'
  tauto

/-- Subset monotonicity for `IsAntiTaiMappingOn`. -/
theorem IsAntiTaiMappingOn.mono {le₁ : V₁ → V₁ → Prop} {le₂ : V₂ → V₂ → Prop}
    {M N : Set (V₁ × V₂)} (hN : IsAntiTaiMappingOn le₁ le₂ N) (hsub : M ⊆ N) :
    IsAntiTaiMappingOn le₁ le₂ M :=
  fun _ hp _ hq hpq ↦ hN (hsub hp) (hsub hq) hpq

/-- Subset monotonicity for `IsSiAntimatchingOn`. -/
theorem IsSiAntimatchingOn.mono {le₁ : V₁ → V₁ → Prop} {le₂ : V₂ → V₂ → Prop}
    {M N : Set (V₁ × V₂)} (hN : IsSiAntimatchingOn le₁ le₂ N) (hsub : M ⊆ N) :
    IsSiAntimatchingOn le₁ le₂ M :=
  fun _ hp _ hq hpq ↦ hN (hsub hp) (hsub hq) hpq

/-- The empty relation is an si-antimatching. -/
theorem isSiAntimatchingOn_empty (le₁ : V₁ → V₁ → Prop) (le₂ : V₂ → V₂ → Prop) :
    IsSiAntimatchingOn le₁ le₂ ∅ :=
  fun _ hp ↦ hp.elim

/-- The empty relation is an anti Tai mapping. -/
theorem isAntiTaiMappingOn_empty (le₁ : V₁ → V₁ → Prop) (le₂ : V₂ → V₂ → Prop) :
    IsAntiTaiMappingOn le₁ le₂ ∅ :=
  fun _ hp ↦ hp.elim

/-! ### Specializations to Rooted Trees -/

variable {T₁ : SimpleGraph V₁} {T₂ : SimpleGraph V₂}

/-- Tai mapping between two rooted trees `(T₁, r₁)` and `(T₂, r₂)`. -/
def IsTaiMapping (hT₁ : T₁.IsTree) (r₁ : V₁) (hT₂ : T₂.IsTree) (r₂ : V₂)
    (M : Set (V₁ × V₂)) : Prop :=
  IsTaiMappingOn (hT₁.IsAncestor r₁) (hT₂.IsAncestor r₂) M

/-- Anti Tai mapping between two rooted trees `(T₁, r₁)` and `(T₂, r₂)`. -/
def IsAntiTaiMapping (hT₁ : T₁.IsTree) (r₁ : V₁) (hT₂ : T₂.IsTree) (r₂ : V₂)
    (M : Set (V₁ × V₂)) : Prop :=
  IsAntiTaiMappingOn (hT₁.IsAncestor r₁) (hT₂.IsAncestor r₂) M

/-- Semi-independent antimatching between two rooted trees `(T₁, r₁)` and `(T₂, r₂)`. -/
def IsSiAntimatching (hT₁ : T₁.IsTree) (r₁ : V₁) (hT₂ : T₂.IsTree) (r₂ : V₂)
    (M : Set (V₁ × V₂)) : Prop :=
  IsSiAntimatchingOn (hT₁.IsAncestor r₁) (hT₂.IsAncestor r₂) M

/-- Conflict graph `G = (V₁ × V₂, E)` between two rooted trees (`main.tex:181`). -/
def antiTaiGraph (hT₁ : T₁.IsTree) (r₁ : V₁) (hT₂ : T₂.IsTree) (r₂ : V₂) :
    SimpleGraph (V₁ × V₂) :=
  antiTaiGraphOn (hT₁.IsAncestor r₁) (hT₂.IsAncestor r₂)

/-- Equation (1) is equivalent to `IsTaiMapping` for rooted trees (`main.tex:152-163`). -/
theorem isTaiMapping_iff_eq1 (hT₁ : T₁.IsTree) (r₁ : V₁) (hT₂ : T₂.IsTree) (r₂ : V₂)
    (M : Set (V₁ × V₂)) :
    IsTaiMappingEq1 (hT₁.IsAncestor r₁) (hT₂.IsAncestor r₂) M ↔
      IsTaiMapping hT₁ r₁ hT₂ r₂ M :=
  isTaiMappingEq1_iff_isTaiMappingOn
    (hT₁.isPartialOrder_isAncestor r₁) (hT₂.isPartialOrder_isAncestor r₂) M

/-- Independent sets of `antiTaiGraph` are Tai mappings (`main.tex:181`). -/
theorem isIndepSet_antiTaiGraph_iff_isTaiMapping (hT₁ : T₁.IsTree) (r₁ : V₁)
    (hT₂ : T₂.IsTree) (r₂ : V₂) (M : Set (V₁ × V₂)) :
    (antiTaiGraph hT₁ r₁ hT₂ r₂).IsIndepSet M ↔ IsTaiMapping hT₁ r₁ hT₂ r₂ M :=
  isIndepSet_antiTaiGraphOn_iff_isTaiMappingOn (hT₁.IsAncestor r₁) (hT₂.IsAncestor r₂) M

/-- Cliques of `antiTaiGraph` are anti Tai mappings (`main.tex:181`). -/
theorem isClique_antiTaiGraph_iff_isAntiTaiMapping (hT₁ : T₁.IsTree) (r₁ : V₁)
    (hT₂ : T₂.IsTree) (r₂ : V₂) (M : Set (V₁ × V₂)) :
    (antiTaiGraph hT₁ r₁ hT₂ r₂).IsClique M ↔ IsAntiTaiMapping hT₁ r₁ hT₂ r₂ M :=
  isClique_antiTaiGraphOn_iff_isAntiTaiMappingOn (hT₁.IsAncestor r₁) (hT₂.IsAncestor r₂) M

/-- Every si-antimatching between rooted trees is an anti Tai mapping (`main.tex:195`). -/
theorem isAntiTaiMapping_of_isSiAntimatching {hT₁ : T₁.IsTree} {r₁ : V₁}
    {hT₂ : T₂.IsTree} {r₂ : V₂} {M : Set (V₁ × V₂)}
    (hM : IsSiAntimatching hT₁ r₁ hT₂ r₂ M) :
    IsAntiTaiMapping hT₁ r₁ hT₂ r₂ M :=
  isAntiTaiMappingOn_of_isSiAntimatchingOn hM

/-- A root-to-leaf path `P₁` in `(T₁, r₁)` is maximal with respect to `M` if no other
root-to-leaf path contains strictly more vertices of `domSet M` (`main.tex:229`). -/
def IsMaximalPath (hT₁ : T₁.IsTree) (r₁ : V₁)
    (M : Set (V₁ × V₂)) (P₁ : Set V₁) : Prop :=
  IsRootToLeafPath hT₁ r₁ P₁ ∧
    ∀ P', IsRootToLeafPath hT₁ r₁ P' →
      Set.ncard (P' ∩ domSet M) ≤ Set.ncard (P₁ ∩ domSet M)

/-- Every finite rooted tree admits a maximal root-to-leaf path with respect to any relation `M`. -/
theorem exists_isMaximalPath [Finite V₁] (hT₁ : T₁.IsTree) (r₁ : V₁) (M : Set (V₁ × V₂)) :
    ∃ P₁, IsMaximalPath hT₁ r₁ M P₁ := by
  classical
  have := Fintype.ofFinite V₁
  let leaves : Finset V₁ := Finset.univ.filter (fun ℓ ↦ IsRootedLeaf hT₁ r₁ ℓ)
  have hleaves : leaves.Nonempty := by
    obtain ⟨ℓ, _, hleaf⟩ := exists_rootedLeaf_descendant hT₁ r₁ r₁
    exact ⟨ℓ, Finset.mem_filter.mpr ⟨Finset.mem_univ ℓ, hleaf⟩⟩
  obtain ⟨ℓ₀, hℓ₀, hmax⟩ := leaves.exists_max_image
    (fun ℓ ↦ Set.ncard (rootPath hT₁ r₁ ℓ ∩ domSet M)) hleaves
  refine ⟨rootPath hT₁ r₁ ℓ₀, ⟨ℓ₀, (Finset.mem_filter.mp hℓ₀).2, rfl⟩, ?_⟩
  rintro P' ⟨ℓ', hleaf', rfl⟩
  exact hmax ℓ' (Finset.mem_filter.mpr ⟨Finset.mem_univ ℓ', hleaf'⟩)

/-- Maximum weight of an si-antimatching between `(T₁, r₁)` and `(T₂, r₂)`. -/
noncomputable def maxWeightSiAntimatching [Fintype V₁] [Fintype V₂]
    {R : Type*} [AddCommMonoid R] [LinearOrder R]
    (hT₁ : T₁.IsTree) (r₁ : V₁) (hT₂ : T₂.IsTree) (r₂ : V₂)
    (w : V₁ → V₂ → R) : R :=
  maxWeightOver (fun M ↦ IsSiAntimatching hT₁ r₁ hT₂ r₂ (M : Set (V₁ × V₂))) w

/-- Maximum weight of an anti Tai mapping between `(T₁, r₁)` and `(T₂, r₂)`. -/
noncomputable def maxWeightAntiTai [Fintype V₁] [Fintype V₂]
    {R : Type*} [AddCommMonoid R] [LinearOrder R]
    (hT₁ : T₁.IsTree) (r₁ : V₁) (hT₂ : T₂.IsTree) (r₂ : V₂)
    (w : V₁ → V₂ → R) : R :=
  maxWeightOver (fun M ↦ IsAntiTaiMapping hT₁ r₁ hT₂ r₂ (M : Set (V₁ × V₂))) w

/-- Characterization of `IsAntiTaiMappingOn`. -/
theorem isAntiTaiMappingOn_iff {le₁ : V₁ → V₁ → Prop} {le₂ : V₂ → V₂ → Prop}
    {M : Set (V₁ × V₂)} :
    IsAntiTaiMappingOn le₁ le₂ M ↔
      ∀ ⦃p⦄, p ∈ M → ∀ ⦃q⦄, q ∈ M → p ≠ q →
        ((le₁ p.1 q.1 ↔ ¬ le₂ p.2 q.2) ∨ (le₁ q.1 p.1 ↔ ¬ le₂ q.2 p.2)) := by
  rfl

/-- Characterization of `IsSiAntimatchingOn`. -/
theorem isSiAntimatchingOn_iff {le₁ : V₁ → V₁ → Prop} {le₂ : V₂ → V₂ → Prop}
    {M : Set (V₁ × V₂)} :
    IsSiAntimatchingOn le₁ le₂ M ↔
      ∀ ⦃p⦄, p ∈ M → ∀ ⦃q⦄, q ∈ M → p ≠ q →
        ((le₁ p.1 q.1 ∨ le₁ q.1 p.1) ↔ ¬ (le₂ p.2 q.2 ∨ le₂ q.2 p.2)) := by
  rfl

/-- Characterization of `IsAntiTaiMapping` for rooted trees. -/
theorem isAntiTaiMapping_iff {hT₁ : T₁.IsTree} {r₁ : V₁} {hT₂ : T₂.IsTree} {r₂ : V₂}
    {M : Set (V₁ × V₂)} :
    IsAntiTaiMapping hT₁ r₁ hT₂ r₂ M ↔
      ∀ ⦃p⦄, p ∈ M → ∀ ⦃q⦄, q ∈ M → p ≠ q →
        ((hT₁.IsAncestor r₁ p.1 q.1 ↔ ¬ hT₂.IsAncestor r₂ p.2 q.2) ∨
          (hT₁.IsAncestor r₁ q.1 p.1 ↔ ¬ hT₂.IsAncestor r₂ q.2 p.2)) := by
  rfl

/-- Characterization of `IsSiAntimatching` for rooted trees using `TreeComparable`. -/
theorem isSiAntimatching_iff {hT₁ : T₁.IsTree} {r₁ : V₁} {hT₂ : T₂.IsTree} {r₂ : V₂}
    {M : Set (V₁ × V₂)} :
    IsSiAntimatching hT₁ r₁ hT₂ r₂ M ↔
      ∀ ⦃p⦄, p ∈ M → ∀ ⦃q⦄, q ∈ M → p ≠ q →
        (TreeComparable hT₁ r₁ p.1 q.1 ↔ ¬ TreeComparable hT₂ r₂ p.2 q.2) := by
  rfl

/-- Elimination rule for `IsSiAntimatching`. -/
theorem IsSiAntimatching.comparable_iff {hT₁ : T₁.IsTree} {r₁ : V₁}
    {hT₂ : T₂.IsTree} {r₂ : V₂} {M : Set (V₁ × V₂)}
    (hM : IsSiAntimatching hT₁ r₁ hT₂ r₂ M)
    {x x' : V₁} {y y' : V₂} (hp : (x, y) ∈ M) (hq : (x', y') ∈ M)
    (hne : (x, y) ≠ (x', y')) :
    TreeComparable hT₁ r₁ x x' ↔ ¬ TreeComparable hT₂ r₂ y y' :=
  hM hp hq hne

/-- Swapping coordinates preserves `IsSiAntimatching`. -/
theorem isSiAntimatching_swap {hT₁ : T₁.IsTree} {r₁ : V₁}
    {hT₂ : T₂.IsTree} {r₂ : V₂} {M : Set (V₁ × V₂)}
    (hM : IsSiAntimatching hT₁ r₁ hT₂ r₂ M) :
    IsSiAntimatching hT₂ r₂ hT₁ r₁ (Prod.swap '' M) :=
  isSiAntimatchingOn_swap hM

/-- Swapping coordinates preserves `IsAntiTaiMapping`. -/
theorem isAntiTaiMapping_swap {hT₁ : T₁.IsTree} {r₁ : V₁}
    {hT₂ : T₂.IsTree} {r₂ : V₂} {M : Set (V₁ × V₂)}
    (hM : IsAntiTaiMapping hT₁ r₁ hT₂ r₂ M) :
    IsAntiTaiMapping hT₂ r₂ hT₁ r₁ (Prod.swap '' M) :=
  isAntiTaiMappingOn_swap hM

/-- Subset monotonicity for `IsSiAntimatching`. -/
theorem IsSiAntimatching.mono {hT₁ : T₁.IsTree} {r₁ : V₁}
    {hT₂ : T₂.IsTree} {r₂ : V₂} {M N : Set (V₁ × V₂)}
    (hN : IsSiAntimatching hT₁ r₁ hT₂ r₂ N) (hsub : M ⊆ N) :
    IsSiAntimatching hT₁ r₁ hT₂ r₂ M :=
  IsSiAntimatchingOn.mono hN hsub

/-- Subset monotonicity for `IsAntiTaiMapping`. -/
theorem IsAntiTaiMapping.mono {hT₁ : T₁.IsTree} {r₁ : V₁}
    {hT₂ : T₂.IsTree} {r₂ : V₂} {M N : Set (V₁ × V₂)}
    (hN : IsAntiTaiMapping hT₁ r₁ hT₂ r₂ N) (hsub : M ⊆ N) :
    IsAntiTaiMapping hT₁ r₁ hT₂ r₂ M :=
  IsAntiTaiMappingOn.mono hN hsub

/-- The empty relation is an si-antimatching between rooted trees. -/
theorem isSiAntimatching_empty (hT₁ : T₁.IsTree) (r₁ : V₁) (hT₂ : T₂.IsTree) (r₂ : V₂) :
    IsSiAntimatching hT₁ r₁ hT₂ r₂ ∅ :=
  isSiAntimatchingOn_empty _ _

/-- The empty relation is an anti Tai mapping between rooted trees. -/
theorem isAntiTaiMapping_empty (hT₁ : T₁.IsTree) (r₁ : V₁) (hT₂ : T₂.IsTree) (r₂ : V₂) :
    IsAntiTaiMapping hT₁ r₁ hT₂ r₂ ∅ :=
  isAntiTaiMappingOn_empty _ _

/-- Characterization of `IsMaximalPath`. -/
theorem isMaximalPath_iff {hT₁ : T₁.IsTree} {r₁ : V₁} {M : Set (V₁ × V₂)} {P₁ : Set V₁} :
    IsMaximalPath hT₁ r₁ M P₁ ↔
      IsRootToLeafPath hT₁ r₁ P₁ ∧
        ∀ P', IsRootToLeafPath hT₁ r₁ P' →
          Set.ncard (P' ∩ domSet M) ≤ Set.ncard (P₁ ∩ domSet M) := by
  rfl

/-- Every si-antimatching has weight at most `maxWeightSiAntimatching`. -/
theorem mappingWeight_le_maxWeightSiAntimatching [Fintype V₁] [Fintype V₂]
    {R : Type*} [AddCommMonoid R] [LinearOrder R]
    {hT₁ : T₁.IsTree} {r₁ : V₁} {hT₂ : T₂.IsTree} {r₂ : V₂}
    (w : V₁ → V₂ → R) {M : Finset (V₁ × V₂)}
    (hM : IsSiAntimatching hT₁ r₁ hT₂ r₂ (M : Set (V₁ × V₂))) :
    mappingWeight w M ≤ maxWeightSiAntimatching hT₁ r₁ hT₂ r₂ w :=
  mappingWeight_le_maxWeightOver w hM

/-- Upper bound criterion for `maxWeightSiAntimatching`. -/
theorem maxWeightSiAntimatching_le [Fintype V₁] [Fintype V₂]
    {R : Type*} [AddCommMonoid R] [LinearOrder R]
    {hT₁ : T₁.IsTree} {r₁ : V₁} {hT₂ : T₂.IsTree} {r₂ : V₂}
    {w : V₁ → V₂ → R} {c : R} (h0 : 0 ≤ c)
    (h : ∀ M : Finset (V₁ × V₂), IsSiAntimatching hT₁ r₁ hT₂ r₂ (M : Set (V₁ × V₂)) →
      mappingWeight w M ≤ c) :
    maxWeightSiAntimatching hT₁ r₁ hT₂ r₂ w ≤ c :=
  maxWeightOver_le h0 h

/-- Every anti Tai mapping has weight at most `maxWeightAntiTai`. -/
theorem mappingWeight_le_maxWeightAntiTai [Fintype V₁] [Fintype V₂]
    {R : Type*} [AddCommMonoid R] [LinearOrder R]
    {hT₁ : T₁.IsTree} {r₁ : V₁} {hT₂ : T₂.IsTree} {r₂ : V₂}
    (w : V₁ → V₂ → R) {M : Finset (V₁ × V₂)}
    (hM : IsAntiTaiMapping hT₁ r₁ hT₂ r₂ (M : Set (V₁ × V₂))) :
    mappingWeight w M ≤ maxWeightAntiTai hT₁ r₁ hT₂ r₂ w :=
  mappingWeight_le_maxWeightOver w hM

/-- Upper bound criterion for `maxWeightAntiTai`. -/
theorem maxWeightAntiTai_le [Fintype V₁] [Fintype V₂]
    {R : Type*} [AddCommMonoid R] [LinearOrder R]
    {hT₁ : T₁.IsTree} {r₁ : V₁} {hT₂ : T₂.IsTree} {r₂ : V₂}
    {w : V₁ → V₂ → R} {c : R} (h0 : 0 ≤ c)
    (h : ∀ M : Finset (V₁ × V₂), IsAntiTaiMapping hT₁ r₁ hT₂ r₂ (M : Set (V₁ × V₂)) →
      mappingWeight w M ≤ c) :
    maxWeightAntiTai hT₁ r₁ hT₂ r₂ w ≤ c :=
  maxWeightOver_le h0 h

end MappingRelations

end Papers.arxiv_2107_08292

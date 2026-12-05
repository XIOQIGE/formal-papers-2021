module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Suhua Wang, Enhui Shi, Hui Xu, Zhiwen Xie,
   "Sensitive group actions on regular curves of almost $\leq n$ order", arXiv:2102.00401v1,
   https://arxiv.org/abs/2102.00401v1. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Dynamics.TopologicalEntropy.GroupAction
public import PaperLib.GroupTheory.GeometricGroupTheory.WordMetric
public import PaperLib.GroupTheory.Semigroup.PingPong
public import PaperLib.Topology.Connected.SierpinskiContinuum
public import Mathlib.Topology.Homeomorph.Defs
public import Mathlib.Topology.MetricSpace.Bounded
public import Mathlib.Dynamics.Transitive

import Mathlib.Topology.Baire.LocallyCompactRegular

/-!
# Preliminaries on Group Actions, Geometric Entropy, Semi Ping-Pong, and Boundary Bumping

This module formalizes Section 2 of Wang, Shi, Xu, and Xie (`arXiv:2102.00401v1`):
1. **Topological transitivity, transitive points, and sensitivity (Section 2.1)**:
   - `IsTopologicallyTransitiveOn` and `IsTopologicallyTransitive` (with Mathlib equivalence
     `isTopologicallyTransitive_iff_mulAction`) for group actions on topological spaces and
     invariant subsets.
   - `IsTransitivePtOn` and `IsTransitivePt` (points with dense orbits), together with the Baire
     category existence theorem `IsTopologicallyTransitiveOn.exists_isTransitivePtOn` for any
     topologically transitive continuous group action on a nonempty open invariant subset of a
     compact metric space, and the equivalences
     `isTopologicallyTransitiveOn_iff_exists_isTransitivePtOn` and
     `isTopologicallyTransitive_iff_exists_isTransitivePt`.
   - `IsSensitiveWith` and `IsSensitive` (sensitive dependence on initial conditions), with
     non-degeneracy `IsSensitive.nontrivial`.
2. **Geometric entropy and semi ping-pong (Section 2.2)**:
   - `(n, ε)`-separated pairs and finite sets (`IsSeparatedAt`, `IsSeparatedSetAt`), maximal
     separated cardinality `maxSeparatedCard`, geometric entropy `geometricEntropy` of a finitely
     generated group action with respect to a finite symmetric generating set containing `1`, and
     `HasPositiveGeometricEntropy` for general group actions.
   - `semiPingPong_geometricEntropy_pos`: every semi ping-pong configuration with metric separation
     between target sets implies positive geometric entropy on a compact metric space.
3. **Boundary bumping theorem (Section 2.3)**:
   - `boundaryBumping`: for every nonempty proper open subset `U` of a continuum `X`, every
     connected component of `closure U` intersects `frontier U`.

## Main declarations

- `Papers.«arxiv-2102.00401».IsTopologicallyTransitiveOn`,
  `Papers.«arxiv-2102.00401».IsTopologicallyTransitive`,
  `Papers.«arxiv-2102.00401».isTopologicallyTransitive_iff_mulAction`,
  `Papers.«arxiv-2102.00401».IsTransitivePtOn`, `Papers.«arxiv-2102.00401».IsTransitivePt`,
  `Papers.«arxiv-2102.00401».IsTopologicallyTransitiveOn.exists_isTransitivePtOn`,
  `Papers.«arxiv-2102.00401».isTopologicallyTransitiveOn_iff_exists_isTransitivePtOn`,
  `Papers.«arxiv-2102.00401».isTopologicallyTransitive_iff_exists_isTransitivePt`.
- `Papers.«arxiv-2102.00401».IsSensitiveWith`, `Papers.«arxiv-2102.00401».IsSensitive`,
  `Papers.«arxiv-2102.00401».IsSensitive.nontrivial`.
- `Papers.«arxiv-2102.00401».IsSeparatedAt`, `Papers.«arxiv-2102.00401».IsSeparatedSetAt`,
  `Papers.«arxiv-2102.00401».maxSeparatedCard`, `Papers.«arxiv-2102.00401».geometricEntropyAt`,
  `Papers.«arxiv-2102.00401».geometricEntropy`,
  `Papers.«arxiv-2102.00401».HasPositiveGeometricEntropy`,
  `Papers.«arxiv-2102.00401».semiPingPong_geometricEntropy_pos`.
- `Papers.«arxiv-2102.00401».boundaryBumping`.

## Source correspondence

- `sensitive-nilpotent-group.tex` (`arXiv:2102.00401v1`):
  - Section 2.1 (`L230-247`): `IsTopologicallyTransitiveOn`, `IsTopologicallyTransitive`,
    `isTopologicallyTransitive_iff_mulAction`, `IsTransitivePtOn`, `IsTransitivePt`,
    `IsTopologicallyTransitiveOn.exists_isTransitivePtOn`,
    `isTopologicallyTransitiveOn_iff_exists_isTransitivePtOn`,
    `isTopologicallyTransitive_iff_exists_isTransitivePt`, `IsSensitiveWith`, `IsSensitive`.
  - Section 2.2 (`L248-268`): `IsSeparatedAt`, `IsSeparatedSetAt`, `maxSeparatedCard`,
    `geometricEntropy`, `HasPositiveGeometricEntropy`, `semiPingPong_geometricEntropy_pos`.
  - Section 2.3, Theorem 2.1 (`\label{Boundary bumping}`, `L301-303`): `boundaryBumping`.
-/

@[expose] public section

namespace Papers.arxiv_2102_00401

open ENNReal EReal Filter Set Topology
open scoped Pointwise

section GroupActions

/-- A group action `(X, G)` is *topologically transitive* on a subset `V ⊆ X` if for any two
open sets `U₁, U₂` meeting `V`, there exists `g : G` such that `g • (U₁ ∩ V)` meets `U₂ ∩ V`. -/
def IsTopologicallyTransitiveOn (G : Type*) {X : Type*} [TopologicalSpace X] [SMul G X]
    (V : Set X) : Prop :=
  ∀ U₁ U₂ : Set X, IsOpen U₁ → (U₁ ∩ V).Nonempty → IsOpen U₂ → (U₂ ∩ V).Nonempty →
    ∃ g : G, ((fun x ↦ g • x) '' (U₁ ∩ V) ∩ (U₂ ∩ V)).Nonempty

/-- Definitional unfolding of `IsTopologicallyTransitiveOn`. -/
lemma isTopologicallyTransitiveOn_def (G : Type*) {X : Type*} [TopologicalSpace X] [SMul G X]
    (V : Set X) :
    IsTopologicallyTransitiveOn G V =
      ∀ U₁ U₂ : Set X, IsOpen U₁ → (U₁ ∩ V).Nonempty → IsOpen U₂ → (U₂ ∩ V).Nonempty →
        ∃ g : G, ((fun x ↦ g • x) '' (U₁ ∩ V) ∩ (U₂ ∩ V)).Nonempty :=
  rfl

/-- Characterization of `IsTopologicallyTransitiveOn`. -/
@[simp, grind =]
theorem isTopologicallyTransitiveOn_iff (G : Type*) {X : Type*} [TopologicalSpace X] [SMul G X]
    {V : Set X} :
    IsTopologicallyTransitiveOn G V ↔
      ∀ U₁ U₂ : Set X, IsOpen U₁ → (U₁ ∩ V).Nonempty → IsOpen U₂ → (U₂ ∩ V).Nonempty →
        ∃ g : G, ((fun x ↦ g • x) '' (U₁ ∩ V) ∩ (U₂ ∩ V)).Nonempty :=
  Iff.rfl

/-- A group action `(X, G)` is *topologically transitive* on `X` if for any two nonempty open
subsets `U₁, U₂ ⊆ X`, there exists `g : G` with `(g • U₁) ∩ U₂ ≠ ∅`. -/
def IsTopologicallyTransitive (G X : Type*) [TopologicalSpace X] [SMul G X] : Prop :=
  IsTopologicallyTransitiveOn G (Set.univ : Set X)

/-- Definitional unfolding of `IsTopologicallyTransitive`. -/
lemma isTopologicallyTransitive_def (G X : Type*) [TopologicalSpace X] [SMul G X] :
    IsTopologicallyTransitive G X = IsTopologicallyTransitiveOn G (Set.univ : Set X) :=
  rfl

/-- Characterization of `IsTopologicallyTransitive`. -/
@[simp, grind =]
theorem isTopologicallyTransitive_iff (G : Type*) {X : Type*} [TopologicalSpace X] [SMul G X] :
    IsTopologicallyTransitive G X ↔
      ∀ U₁ U₂ : Set X, IsOpen U₁ → U₁.Nonempty → IsOpen U₂ → U₂.Nonempty →
        ∃ g : G, ((fun x ↦ g • x) '' U₁ ∩ U₂).Nonempty := by
  simp [IsTopologicallyTransitive, isTopologicallyTransitiveOn_iff]

/-- Equivalence between `IsTopologicallyTransitive` and Mathlib's
`MulAction.IsTopologicallyTransitive`. -/
theorem isTopologicallyTransitive_iff_mulAction (G X : Type*) [Monoid G] [TopologicalSpace X]
    [MulAction G X] :
    IsTopologicallyTransitive G X ↔ MulAction.IsTopologicallyTransitive G X := by
  rw [isTopologicallyTransitive_iff, MulAction.isTopologicallyTransitive_iff]
  rfl

/-- A point `x ∈ V` is a *transitive point* of the restricted action on `V` if
`V ⊆ closure (G • x)`. -/
def IsTransitivePtOn (G : Type*) {X : Type*} [TopologicalSpace X] [SMul G X]
    (V : Set X) (x : X) : Prop :=
  x ∈ V ∧ V ⊆ closure (MulAction.orbit G x)

/-- Definitional unfolding of `IsTransitivePtOn`. -/
lemma isTransitivePtOn_def (G : Type*) {X : Type*} [TopologicalSpace X] [SMul G X]
    (V : Set X) (x : X) :
    IsTransitivePtOn G V x = (x ∈ V ∧ V ⊆ closure (MulAction.orbit G x)) :=
  rfl

/-- Characterization of `IsTransitivePtOn`. -/
@[simp, grind =]
theorem isTransitivePtOn_iff (G : Type*) {X : Type*} [TopologicalSpace X] [SMul G X]
    {V : Set X} {x : X} :
    IsTransitivePtOn G V x ↔ x ∈ V ∧ V ⊆ closure (MulAction.orbit G x) :=
  Iff.rfl

/-- A point `x : X` is a *transitive point* of `(X, G)` if its orbit `G • x` is dense in `X`. -/
def IsTransitivePt (G : Type*) {X : Type*} [TopologicalSpace X] [SMul G X] (x : X) : Prop :=
  Dense (MulAction.orbit G x)

/-- Definitional unfolding of `IsTransitivePt`. -/
lemma isTransitivePt_def (G : Type*) {X : Type*} [TopologicalSpace X] [SMul G X] (x : X) :
    IsTransitivePt G x = Dense (MulAction.orbit G x) :=
  rfl

/-- Characterization of `IsTransitivePt`. -/
@[simp, grind =]
theorem isTransitivePt_iff (G : Type*) {X : Type*} [TopologicalSpace X] [SMul G X] {x : X} :
    IsTransitivePt G x ↔ Dense (MulAction.orbit G x) :=
  Iff.rfl

/-- On `Set.univ`, `IsTransitivePtOn` coincides with `IsTransitivePt`. -/
theorem isTransitivePtOn_univ_iff (G : Type*) {X : Type*} [TopologicalSpace X] [SMul G X] {x : X} :
    IsTransitivePtOn G (Set.univ : Set X) x ↔ IsTransitivePt G x := by
  simp [IsTransitivePtOn, IsTransitivePt, dense_iff_closure_eq, Set.univ_subset_iff]

end GroupActions

section TransitivePointsBaire

/-- On a compact metric space `X`, any topologically transitive continuous action of a group `G`
on a nonempty `G`-invariant open subset `V ⊆ X` admits a transitive point `x₀ ∈ V`. -/
theorem IsTopologicallyTransitiveOn.exists_isTransitivePtOn {G X : Type*} [Group G]
    [MetricSpace X] [CompactSpace X] [MulAction G X] [ContinuousConstSMul G X]
    {V : Set X} (hV_open : IsOpen V) (hV_ne : V.Nonempty)
    (hV_inv : ∀ (g : G) {x : X}, x ∈ V → g • x ∈ V)
    (htrans : IsTopologicallyTransitiveOn G V) :
    ∃ x₀ : X, IsTransitivePtOn G V x₀ := by
  let _ : MulAction G V :=
    { smul := fun g y ↦ ⟨g • y.1, hV_inv g y.2⟩
      one_smul := fun y ↦ Subtype.ext (one_smul G y.1)
      mul_smul := fun g₁ g₂ y ↦ Subtype.ext (mul_smul g₁ g₂ y.1) }
  have _ : ContinuousConstSMul G V :=
    ⟨fun g ↦ (continuous_const_smul g |>.comp continuous_subtype_val).subtype_mk _⟩
  have _ : Nonempty V := hV_ne.to_subtype
  have _ : LocallyCompactSpace V := hV_open.locallyCompactSpace
  obtain ⟨B, hB_count, hB_not_empty, hB_basis⟩ := TopologicalSpace.exists_countable_basis V
  let O : Set V → Set V := fun U ↦ ⋃ g : G, (fun y : V ↦ g • y) ⁻¹' U
  have hO_open : ∀ U ∈ B, IsOpen (O U) := fun U hU ↦
    isOpen_iUnion fun g ↦ (hB_basis.isOpen hU).preimage (continuous_const_smul g)
  have hO_dense : ∀ U ∈ B, Dense (O U) := by
    intro U hU
    rw [dense_iff_inter_open]
    intro W hW_open hW_ne
    have hWU_open : IsOpen ((Subtype.val : V → X) '' W) := hV_open.isOpenMap_subtype_val W hW_open
    have hUU_open : IsOpen ((Subtype.val : V → X) '' U) :=
      hV_open.isOpenMap_subtype_val U (hB_basis.isOpen hU)
    have hW_inter : (((Subtype.val : V → X) '' W) ∩ V).Nonempty := by
      obtain ⟨w, hw⟩ := hW_ne
      exact ⟨w.1, ⟨w, hw, rfl⟩, w.2⟩
    have hU_nonempty : U.Nonempty :=
      Set.nonempty_iff_ne_empty.mpr fun hE ↦ hB_not_empty (hE ▸ hU)
    have hU_inter : (((Subtype.val : V → X) '' U) ∩ V).Nonempty := by
      obtain ⟨u, hu⟩ := hU_nonempty
      exact ⟨u.1, ⟨u, hu, rfl⟩, u.2⟩
    obtain ⟨g, x, ⟨w, ⟨⟨y, hyW, rfl⟩, _⟩, hyx⟩, ⟨⟨u, huU, hgu⟩, _⟩⟩ :=
      htrans _ _ hWU_open hW_inter hUU_open hU_inter
    have hgy_mem : g • y ∈ U := by
      have heq : g • y = u := Subtype.ext (hyx.trans hgu.symm)
      rwa [heq]
    exact ⟨y, hyW, mem_iUnion.mpr ⟨g, hgy_mem⟩⟩
  have hInter_dense : Dense (⋂ U ∈ B, O U) :=
    dense_biInter_of_isOpen hO_open hB_count hO_dense
  obtain ⟨y₀, hy₀⟩ := hInter_dense.nonempty
  refine ⟨y₀.1, y₀.2, fun z hzV ↦ ?_⟩
  rw [mem_closure_iff]
  intro W hW_open hzW
  have hW_sub_open : IsOpen ((Subtype.val : V → X) ⁻¹' W) :=
    hW_open.preimage continuous_subtype_val
  obtain ⟨U, hUB, hzU, hUW⟩ :=
    hB_basis.mem_nhds_iff.mp (hW_sub_open.mem_nhds (show (⟨z, hzV⟩ : V) ∈ _ from hzW))
  have hy₀_OU : y₀ ∈ O U := mem_iInter₂.mp hy₀ U hUB
  obtain ⟨g, hgy₀⟩ := mem_iUnion.mp hy₀_OU
  exact ⟨g • y₀.1, hUW hgy₀, ⟨g, rfl⟩⟩

/-- When `V` is a nonempty `G`-invariant open subset of a compact metric space `X`, topological
transitivity on `V` is equivalent to the existence of a transitive point in `V`. -/
theorem isTopologicallyTransitiveOn_iff_exists_isTransitivePtOn {G X : Type*} [Group G]
    [MetricSpace X] [CompactSpace X] [MulAction G X] [ContinuousConstSMul G X]
    {V : Set X} (hV_open : IsOpen V) (hV_ne : V.Nonempty)
    (hV_inv : ∀ (g : G) {x : X}, x ∈ V → g • x ∈ V) :
    IsTopologicallyTransitiveOn G V ↔ ∃ x₀ : X, IsTransitivePtOn G V x₀ := by
  refine ⟨IsTopologicallyTransitiveOn.exists_isTransitivePtOn hV_open hV_ne hV_inv, ?_⟩
  rintro ⟨x₀, hx₀V, hx₀_dense⟩ U₁ U₂ hU₁ ⟨y₁, hy₁U₁, hy₁V⟩ hU₂ ⟨y₂, hy₂U₂, hy₂V⟩
  obtain ⟨_, hz₁U₁, g₁, rfl⟩ := mem_closure_iff.mp (hx₀_dense hy₁V) U₁ hU₁ hy₁U₁
  obtain ⟨_, hz₂U₂, g₂, rfl⟩ := mem_closure_iff.mp (hx₀_dense hy₂V) U₂ hU₂ hy₂U₂
  refine ⟨g₂ * g₁⁻¹, g₂ • x₀, ⟨g₁ • x₀, ⟨hz₁U₁, hV_inv g₁ hx₀V⟩, ?_⟩,
    ⟨hz₂U₂, hV_inv g₂ hx₀V⟩⟩
  simp [mul_smul]

/-- On a nonempty compact metric space `X`, topological transitivity of a continuous group action
`(X, G)` is equivalent to the existence of a transitive point `x₀ ∈ X`. -/
theorem isTopologicallyTransitive_iff_exists_isTransitivePt {G X : Type*} [Group G]
    [MetricSpace X] [CompactSpace X] [Nonempty X] [MulAction G X] [ContinuousConstSMul G X] :
    IsTopologicallyTransitive G X ↔ ∃ x₀ : X, IsTransitivePt G x₀ := by
  simp_rw [IsTopologicallyTransitive, ← isTransitivePtOn_univ_iff]
  exact isTopologicallyTransitiveOn_iff_exists_isTransitivePtOn isOpen_univ Set.univ_nonempty
    (fun _ _ _ ↦ Set.mem_univ _)

end TransitivePointsBaire

section Sensitivity

/-- A group action `(X, G)` is *sensitive with constant `c > 0`* if for every nonempty open set
`U ⊆ X`, there exists `g : G` such that `Metric.diam (g • U) > c`. -/
def IsSensitiveWith (G : Type*) {X : Type*} [PseudoMetricSpace X] [SMul G X] (c : ℝ) : Prop :=
  0 < c ∧ ∀ U : Set X, IsOpen U → U.Nonempty → ∃ g : G, c < Metric.diam ((fun x ↦ g • x) '' U)

/-- Definitional unfolding of `IsSensitiveWith`. -/
lemma isSensitiveWith_def (G : Type*) {X : Type*} [PseudoMetricSpace X] [SMul G X] (c : ℝ) :
    IsSensitiveWith G (X := X) c =
      (0 < c ∧ ∀ U : Set X, IsOpen U → U.Nonempty →
        ∃ g : G, c < Metric.diam ((fun x ↦ g • x) '' U)) :=
  rfl

/-- Characterization of `IsSensitiveWith`. -/
@[simp, grind =]
theorem isSensitiveWith_iff (G : Type*) {X : Type*} [PseudoMetricSpace X] [SMul G X] {c : ℝ} :
    IsSensitiveWith G (X := X) c ↔
      0 < c ∧ ∀ U : Set X, IsOpen U → U.Nonempty →
        ∃ g : G, c < Metric.diam ((fun x ↦ g • x) '' U) :=
  Iff.rfl

/-- A group action `(X, G)` is *sensitive* if it is sensitive with some constant `c > 0`. -/
def IsSensitive (G X : Type*) [PseudoMetricSpace X] [SMul G X] : Prop :=
  ∃ c : ℝ, IsSensitiveWith G (X := X) c

/-- Definitional unfolding of `IsSensitive`. -/
lemma isSensitive_def (G X : Type*) [PseudoMetricSpace X] [SMul G X] :
    IsSensitive G X = ∃ c : ℝ, IsSensitiveWith G (X := X) c :=
  rfl

/-- Characterization of `IsSensitive`. -/
@[simp, grind =]
theorem isSensitive_iff (G : Type*) {X : Type*} [PseudoMetricSpace X] [SMul G X] :
    IsSensitive G X ↔ ∃ c : ℝ, IsSensitiveWith G (X := X) c :=
  Iff.rfl

/-- Any sensitivity constant `c` on a compact pseudometric space is strictly smaller than the
diameter of the whole space `X`. -/
theorem IsSensitiveWith.lt_diam_univ (G : Type*) {X : Type*} [PseudoMetricSpace X] [SMul G X]
    [CompactSpace X] [Nonempty X] {c : ℝ}
    (hsens : IsSensitiveWith G (X := X) c) :
    c < Metric.diam (Set.univ : Set X) := by
  obtain ⟨_, h⟩ := hsens
  obtain ⟨g, hg⟩ := h Set.univ isOpen_univ Set.univ_nonempty
  exact hg.trans_le (Metric.diam_mono (Set.subset_univ _) isCompact_univ.isBounded)

/-- Any nonempty metric space admitting a sensitive group action has at least two distinct
points. -/
theorem IsSensitive.nontrivial {G X : Type*} [PseudoMetricSpace X] [Nonempty X] [SMul G X]
    (hsens : IsSensitive G X) : Nontrivial X := by
  obtain ⟨c, hc, h⟩ := hsens
  obtain ⟨g, hg⟩ := h Set.univ isOpen_univ Set.univ_nonempty
  by_contra hnot
  rw [not_nontrivial_iff_subsingleton] at hnot
  have hzero : Metric.diam ((fun x ↦ g • x) '' Set.univ) = 0 :=
    Metric.diam_subsingleton ((Set.subsingleton_of_subsingleton (α := X)).image _)
  linarith

end Sensitivity

section GeometricEntropy

/-- Two distinct points `x, y : X` are *`(n, ε)`-separated* with respect to a generating set
`S : Set G` if there exists `g : G` with word length `Group.wordLength S g ≤ n` and
`ε < dist (g • x) (g • y)`. -/
def IsSeparatedAt {G X : Type*} [Group G] [PseudoMetricSpace X] [SMul G X]
    (S : Set G) (n : ℕ) (ε : ℝ) (x y : X) : Prop :=
  x ≠ y ∧ ∃ g : G, Group.wordLength S g ≤ n ∧ ε < dist (g • x) (g • y)

/-- Definitional unfolding of `IsSeparatedAt`. -/
lemma isSeparatedAt_def {G X : Type*} [Group G] [PseudoMetricSpace X] [SMul G X]
    (S : Set G) (n : ℕ) (ε : ℝ) (x y : X) :
    IsSeparatedAt S n ε x y =
      (x ≠ y ∧ ∃ g : G, Group.wordLength S g ≤ n ∧ ε < dist (g • x) (g • y)) :=
  rfl

/-- Characterization of `IsSeparatedAt`. -/
@[simp, grind =]
theorem isSeparatedAt_iff {G X : Type*} [Group G] [PseudoMetricSpace X] [SMul G X]
    {S : Set G} {n : ℕ} {ε : ℝ} {x y : X} :
    IsSeparatedAt S n ε x y ↔
      x ≠ y ∧ ∃ g : G, Group.wordLength S g ≤ n ∧ ε < dist (g • x) (g • y) :=
  Iff.rfl

/-- A finite subset `F : Finset X` is *`(n, ε)`-separated* if any two distinct points of `F` are
`(n, ε)`-separated. -/
def IsSeparatedSetAt {G X : Type*} [Group G] [PseudoMetricSpace X] [SMul G X]
    (S : Set G) (n : ℕ) (ε : ℝ) (F : Finset X) : Prop :=
  (F : Set X).Pairwise (IsSeparatedAt S n ε)

/-- Definitional unfolding of `IsSeparatedSetAt`. -/
lemma isSeparatedSetAt_def {G X : Type*} [Group G] [PseudoMetricSpace X] [SMul G X]
    (S : Set G) (n : ℕ) (ε : ℝ) (F : Finset X) :
    IsSeparatedSetAt S n ε F = (F : Set X).Pairwise (IsSeparatedAt S n ε) :=
  rfl

/-- Characterization of `IsSeparatedSetAt`. -/
@[simp, grind =]
theorem isSeparatedSetAt_iff {G X : Type*} [Group G] [PseudoMetricSpace X] [SMul G X]
    {S : Set G} {n : ℕ} {ε : ℝ} {F : Finset X} :
    IsSeparatedSetAt S n ε F ↔ (F : Set X).Pairwise (IsSeparatedAt S n ε) :=
  Iff.rfl

/-- The supremum cardinality `s(φ, S, ε, n)` in `ℕ∞` of all `(n, ε)`-separated finite subsets of
`X`. -/
noncomputable def maxSeparatedCard (G X : Type*) [Group G] [PseudoMetricSpace X] [SMul G X]
    (S : Set G) (n : ℕ) (ε : ℝ) : ℕ∞ :=
  ⨆ (F : Finset X) (_ : IsSeparatedSetAt S n ε F), (F.card : ℕ∞)

/-- Definitional unfolding of `maxSeparatedCard`. -/
theorem maxSeparatedCard_def {G X : Type*} [Group G] [PseudoMetricSpace X] [SMul G X]
    (S : Set G) (n : ℕ) (ε : ℝ) :
    maxSeparatedCard G X S n ε =
      ⨆ (F : Finset X) (_ : IsSeparatedSetAt S n ε F), (F.card : ℕ∞) :=
  rfl

/-- Any finite `(n, ε)`-separated subset `F` satisfies
`(F.card : ℕ∞) ≤ maxSeparatedCard G X S n ε`. -/
theorem IsSeparatedSetAt.card_le_maxSeparatedCard {G X : Type*} [Group G] [PseudoMetricSpace X]
    [SMul G X] {S : Set G} {n : ℕ} {ε : ℝ} {F : Finset X}
    (hF : IsSeparatedSetAt S n ε F) :
    (F.card : ℕ∞) ≤ maxSeparatedCard G X S n ε :=
  le_iSup₂ (f := fun (F : Finset X) (_ : IsSeparatedSetAt S n ε F) ↦ (F.card : ℕ∞)) F hF

/-- Exponential growth rate at scale `ε` for the geometric entropy of `(X, G)` with respect to
`S`. -/
noncomputable def geometricEntropyAt (G X : Type*) [Group G] [PseudoMetricSpace X] [SMul G X]
    (S : Set G) (ε : ℝ) : EReal :=
  Filter.limsup (fun n : ℕ ↦ ENNReal.log (maxSeparatedCard G X S n ε) / (n : EReal)) Filter.atTop

/-- Definitional unfolding of `geometricEntropyAt`. -/
theorem geometricEntropyAt_def {G X : Type*} [Group G] [PseudoMetricSpace X] [SMul G X]
    (S : Set G) (ε : ℝ) :
    geometricEntropyAt G X S ε =
      Filter.limsup (fun n : ℕ ↦ ENNReal.log (maxSeparatedCard G X S n ε) / (n : EReal))
        Filter.atTop :=
  rfl

/-- The Ghys–Langevin–Walczak geometric entropy `h(φ)` of a group action `(X, G)` with respect to
a symmetric generating set `S`. -/
noncomputable def geometricEntropy (G X : Type*) [Group G] [PseudoMetricSpace X] [SMul G X]
    (S : Set G) : EReal :=
  Filter.liminf (fun ε : ℝ ↦ geometricEntropyAt G X S ε) (nhdsWithin 0 (Set.Ioi 0))

/-- Definitional unfolding of `geometricEntropy`. -/
theorem geometricEntropy_def {G X : Type*} [Group G] [PseudoMetricSpace X] [SMul G X]
    (S : Set G) :
    geometricEntropy G X S =
      Filter.liminf (fun ε : ℝ ↦ geometricEntropyAt G X S ε) (nhdsWithin 0 (Set.Ioi 0)) :=
  rfl

/-- A general group action `(X, G)` has *positive geometric entropy* if there exist a finitely
generated subgroup `H ≤ G` and a finite symmetric generating set `S ⊆ H` containing `1` such that
the restricted `H`-action on `X` has strictly positive geometric entropy with respect to `S`. -/
def HasPositiveGeometricEntropy (G X : Type*) [Group G] [PseudoMetricSpace X] [SMul G X] : Prop :=
  ∃ (H : Subgroup G) (S : Set H),
    S.Finite ∧ Group.IsSymmetricGeneratingSet S ∧ (1 : H) ∈ S ∧ 0 < geometricEntropy H X S

/-- Definitional unfolding of `HasPositiveGeometricEntropy`. -/
lemma hasPositiveGeometricEntropy_def (G X : Type*) [Group G] [PseudoMetricSpace X] [SMul G X] :
    HasPositiveGeometricEntropy G X =
      ∃ (H : Subgroup G) (S : Set H),
        S.Finite ∧ Group.IsSymmetricGeneratingSet S ∧ (1 : H) ∈ S ∧ 0 < geometricEntropy H X S :=
  rfl

/-- Characterization of `HasPositiveGeometricEntropy`. -/
@[simp, grind =]
theorem hasPositiveGeometricEntropy_iff {G X : Type*} [Group G] [PseudoMetricSpace X] [SMul G X] :
    HasPositiveGeometricEntropy G X ↔
      ∃ (H : Subgroup G) (S : Set H),
        S.Finite ∧ Group.IsSymmetricGeneratingSet S ∧ (1 : H) ∈ S ∧ 0 < geometricEntropy H X S :=
  Iff.rfl

private def wordAction {G X : Type*} [SMul G X] (g₁ g₂ : G) (x₀ : X) :
    ∀ {m : ℕ}, (Fin m → Bool) → X
  | 0, _ => x₀
  | _ + 1, w => cond (w 0) g₁ g₂ • wordAction g₁ g₂ x₀ (Fin.tail w)

private def wordPrefix {H : Type*} [Group H] (h₁ h₂ : H) :
    ∀ {m : ℕ}, (Fin m → Bool) → Fin (m + 1) → H
  | 0, _, _ => 1
  | _ + 1, _, ⟨0, _⟩ => 1
  | _ + 1, w, ⟨j + 1, hj⟩ =>
      cond (w 0) h₁ h₂ * wordPrefix h₁ h₂ (Fin.tail w) ⟨j, Nat.lt_of_succ_lt_succ hj⟩

private lemma wordLength_wordPrefix_le {H : Type*} [Group H] {S : Set H}
    (hS : Subgroup.closure S = ⊤) {h₁ h₂ : H} {k : ℕ}
    (hk₁ : Group.wordLength S h₁ ≤ k) (hk₂ : Group.wordLength S h₂ ≤ k) :
    ∀ {m : ℕ} (w : Fin m → Bool) (j : Fin (m + 1)),
      Group.wordLength S (wordPrefix h₁ h₂ w j) ≤ j.1 * k
  | 0, _, _ => by
    simp [wordPrefix, Group.wordLength_one]
  | _ + 1, _, ⟨0, _⟩ => by
    simp [wordPrefix, Group.wordLength_one]
  | _ + 1, w, ⟨j + 1, hj⟩ => by
    simp only [wordPrefix]
    have hmul : Group.wordLength S
        (cond (w 0) h₁ h₂ * wordPrefix h₁ h₂ (Fin.tail w) ⟨j, Nat.lt_of_succ_lt_succ hj⟩) ≤
        Group.wordLength S (cond (w 0) h₁ h₂) +
          Group.wordLength S (wordPrefix h₁ h₂ (Fin.tail w) ⟨j, Nat.lt_of_succ_lt_succ hj⟩) := by
      have hmem1 : cond (w 0) h₁ h₂ ∈ Submonoid.closure (Group.symmUnit S) := by
        change cond (w 0) h₁ h₂ ∈ (Submonoid.closure (Group.symmUnit S) : Set H)
        rw [Group.submonoid_closure_symmUnit_eq_subgroup_closure, hS]
        trivial
      have hmem2 : wordPrefix h₁ h₂ (Fin.tail w) ⟨j, Nat.lt_of_succ_lt_succ hj⟩ ∈
          Submonoid.closure (Group.symmUnit S) := by
        change _ ∈ (Submonoid.closure (Group.symmUnit S) : Set H)
        rw [Group.submonoid_closure_symmUnit_eq_subgroup_closure, hS]
        trivial
      simpa only [Group.wordLength_def] using Monoid.setWordLength_mul_le hmem1 hmem2
    have hprev := wordLength_wordPrefix_le hS hk₁ hk₂ (Fin.tail w) ⟨j, Nat.lt_of_succ_lt_succ hj⟩
    have hgen : Group.wordLength S (cond (w 0) h₁ h₂) ≤ k := by
      cases w 0 <;> simp [hk₁, hk₂]
    have hsum : Group.wordLength S
        (cond (w 0) h₁ h₂ * wordPrefix h₁ h₂ (Fin.tail w) ⟨j, Nat.lt_of_succ_lt_succ hj⟩) ≤
        k + j * k := hmul.trans (by simpa using Nat.add_le_add hgen hprev)
    calc
      Group.wordLength S _ ≤ k + j * k := hsum
      _ = (j + 1) * k := by ring

private lemma wordAction_mem_base {G X : Type*} [SMul G X] {A B₁ B₂ : Set X} {g₁ g₂ : G}
    (hpp : MulAction.IsSemiPingPong G A B₁ B₂ g₁ g₂) {x₀ : X} (hx₀ : x₀ ∈ A) :
    ∀ {m : ℕ} (w : Fin m → Bool), wordAction g₁ g₂ x₀ w ∈ A
  | 0, _ => hx₀
  | _ + 1, w => hpp.smul_cond_mem_base (w 0) (wordAction_mem_base hpp hx₀ (Fin.tail w))

private lemma inv_wordPrefix_smul_wordAction_mem {H X : Type*} [Group H] [MulAction H X]
    {A B₁ B₂ : Set X} {h₁ h₂ : H} (hpp : MulAction.IsSemiPingPong H A B₁ B₂ h₁ h₂)
    {x₀ : X} (hx₀ : x₀ ∈ A) :
    ∀ {m : ℕ} (w : Fin m → Bool) (j : Fin m),
      (wordPrefix h₁ h₂ w ⟨j.1, Nat.lt_succ_of_lt j.2⟩)⁻¹ • wordAction h₁ h₂ x₀ w ∈
        cond (w j) B₁ B₂
  | _ + 1, w, ⟨0, _⟩ => by
    simp only [wordPrefix, inv_one, one_smul, wordAction, Fin.zero_eta]
    exact hpp.smul_cond_mem (w 0) (wordAction_mem_base hpp hx₀ (Fin.tail w))
  | _ + 1, w, ⟨j + 1, hj⟩ => by
    simp only [wordPrefix, mul_inv_rev, mul_smul, wordAction, inv_smul_smul]
    exact inv_wordPrefix_smul_wordAction_mem hpp hx₀ (Fin.tail w) ⟨j, Nat.lt_of_succ_lt_succ hj⟩

private lemma wordPrefix_eq_of_eq_lt {H : Type*} [Group H] (h₁ h₂ : H) :
    ∀ {m : ℕ} {w₁ w₂ : Fin m → Bool} (j : Fin (m + 1)),
      (∀ i : Fin m, i.1 < j.1 → w₁ i = w₂ i) →
      wordPrefix h₁ h₂ w₁ j = wordPrefix h₁ h₂ w₂ j
  | 0, _, _, _, _ => rfl
  | _ + 1, _, _, ⟨0, _⟩, _ => rfl
  | _ + 1, w₁, w₂, ⟨j + 1, hj⟩, heq => by
    simp only [wordPrefix]
    have h0 : w₁ 0 = w₂ 0 := heq 0 (Nat.zero_lt_succ j)
    have htail : wordPrefix h₁ h₂ (Fin.tail w₁) ⟨j, Nat.lt_of_succ_lt_succ hj⟩ =
        wordPrefix h₁ h₂ (Fin.tail w₂) ⟨j, Nat.lt_of_succ_lt_succ hj⟩ :=
      wordPrefix_eq_of_eq_lt h₁ h₂ ⟨j, Nat.lt_of_succ_lt_succ hj⟩ fun i hi ↦
        heq i.succ (Nat.succ_lt_succ hi)
    rw [htail, h0]

private lemma exists_first_ne_fin :
    ∀ {m : ℕ} {w₁ w₂ : Fin m → Bool}, w₁ ≠ w₂ →
      ∃ j : Fin m, (∀ i : Fin m, i.1 < j.1 → w₁ i = w₂ i) ∧ w₁ j ≠ w₂ j
  | 0, w₁, w₂, hne => False.elim (hne (funext fun i ↦ Fin.elim0 i))
  | _ + 1, w₁, w₂, hne => by
    by_cases h0 : w₁ 0 = w₂ 0
    · have htail_ne : Fin.tail w₁ ≠ Fin.tail w₂ := fun htail ↦ by
        apply hne
        ext i
        refine Fin.cases h0 (fun j ↦ ?_) i
        exact congrFun htail j
      obtain ⟨j, hj_lt, hj_ne⟩ := exists_first_ne_fin htail_ne
      refine ⟨j.succ, fun i hi ↦ ?_, hj_ne⟩
      refine Fin.cases (fun _ ↦ h0) (fun k hk ↦ ?_) i hi
      exact hj_lt k (Nat.lt_of_succ_lt_succ hk)
    · exact ⟨0, fun i hi ↦ False.elim (Nat.not_lt_zero i.1 hi), h0⟩

/-- If `(A, B₁, B₂, g₁, g₂)` is a semi ping-pong configuration with `B₁` and `B₂` separated by a
positive distance `ε₀ > 0`, then for every finitely generated subgroup `H ≤ G` containing `g₁, g₂`
and every symmetric generating set `S ⊆ H` containing `1`, the geometric entropy of `(X, H)` with
respect to `S` is strictly positive. -/
theorem semiPingPong_geometricEntropy_pos_subgroup {G X : Type*} [Group G] [MetricSpace X]
    [MulAction G X] {A B₁ B₂ : Set X} {g₁ g₂ : G}
    (hpp : MulAction.IsSemiPingPong G A B₁ B₂ g₁ g₂)
    {ε₀ : ℝ} (hε₀ : 0 < ε₀) (hsep : ∀ u ∈ B₁, ∀ v ∈ B₂, ε₀ ≤ dist u v)
    (H : Subgroup G) (hg₁ : g₁ ∈ H) (hg₂ : g₂ ∈ H)
    {S : Set H} (hS_gen : Subgroup.closure S = ⊤) :
    0 < geometricEntropy H X S := by
  classical
  let h₁ : H := ⟨g₁, hg₁⟩
  let h₂ : H := ⟨g₂, hg₂⟩
  have hppH : MulAction.IsSemiPingPong H A B₁ B₂ h₁ h₂ := hpp
  obtain ⟨x₀, hx₀⟩ := hpp.nonempty
  let k : ℕ := max (max (Group.wordLength S h₁) (Group.wordLength S h₂)) 1
  have hk_pos : 0 < k := lt_of_lt_of_le Nat.zero_lt_one (le_max_right _ _)
  have hk₁ : Group.wordLength S h₁ ≤ k := (le_max_left _ _).trans (le_max_left _ _)
  have hk₂ : Group.wordLength S h₂ ≤ k := (le_max_right _ _).trans (le_max_left _ _)
  have hcard_ge : ∀ (ε : ℝ), 0 < ε → ε < ε₀ → ∀ m : ℕ,
      (2 ^ m : ℕ∞) ≤ maxSeparatedCard H X S (k * m) ε := by
    intro ε hε_pos hε m
    let f : (Fin m → Bool) → X := wordAction h₁ h₂ x₀
    have hf_sep : ∀ w₁ w₂ : Fin m → Bool, w₁ ≠ w₂ → IsSeparatedAt S (k * m) ε (f w₁) (f w₂) := by
      intro w₁ w₂ hne
      obtain ⟨j, hj_lt, hj_ne⟩ := exists_first_ne_fin hne
      let j' : Fin (m + 1) := ⟨j.1, Nat.lt_succ_of_lt j.2⟩
      let h_inv : H := (wordPrefix h₁ h₂ w₁ j')⁻¹
      have h_pref_eq : wordPrefix h₁ h₂ w₁ j' = wordPrefix h₁ h₂ w₂ j' :=
        wordPrefix_eq_of_eq_lt h₁ h₂ j' hj_lt
      have hmem₁ := inv_wordPrefix_smul_wordAction_mem hppH hx₀ w₁ j
      have hmem₂ : h_inv • f w₂ ∈ cond (w₂ j) B₁ B₂ := by
        change (wordPrefix h₁ h₂ w₁ j')⁻¹ • wordAction h₁ h₂ x₀ w₂ ∈ _
        rw [h_pref_eq]
        exact inv_wordPrefix_smul_wordAction_mem hppH hx₀ w₂ j
      have hdist : ε < dist (h_inv • f w₁) (h_inv • f w₂) := by
        cases hw₁ : w₁ j <;> cases hw₂ : w₂ j <;>
          simp only [hw₁, hw₂, Bool.cond_true, Bool.cond_false] at hj_ne hmem₁ hmem₂
        · exact False.elim (hj_ne rfl)
        · exact hε.trans_le (by rw [dist_comm]; exact hsep _ hmem₂ _ hmem₁)
        · exact hε.trans_le (hsep _ hmem₁ _ hmem₂)
        · exact False.elim (hj_ne rfl)
      have hf_ne : f w₁ ≠ f w₂ := fun heq ↦ by
        rw [heq, dist_self] at hdist
        linarith
      refine ⟨hf_ne, h_inv, ?_, hdist⟩
      rw [Group.wordLength_inv]
      exact (wordLength_wordPrefix_le hS_gen hk₁ hk₂ w₁ j').trans
        (by rw [Nat.mul_comm]; exact Nat.mul_le_mul_left k (Nat.le_of_lt j.2))
    have hf_inj : Function.Injective f := fun w₁ w₂ heq ↦
      by_contra fun hne ↦ (hf_sep w₁ w₂ hne).1 heq
    let F : Finset X := Finset.univ.image f
    have hF_card : F.card = 2 ^ m := by
      rw [Finset.card_image_of_injective _ hf_inj, Finset.card_univ, Fintype.card_fun,
        Fintype.card_bool, Fintype.card_fin]
    have hF_sep : IsSeparatedSetAt S (k * m) ε F := by
      intro x hx y hy hxy
      rcases Finset.mem_image.mp hx with ⟨w₁, _, rfl⟩
      rcases Finset.mem_image.mp hy with ⟨w₂, _, rfl⟩
      exact hf_sep w₁ w₂ fun hw ↦ hxy (congrArg f hw)
    simpa [hF_card] using hF_sep.card_le_maxSeparatedCard
  let c₀ : ℝ := Real.log 2 / (k : ℝ)
  have hc₀_pos : 0 < c₀ := div_pos (Real.log_pos one_lt_two) (Nat.cast_pos.mpr hk_pos)
  have h_ent_at : ∀ ε : ℝ, 0 < ε → ε < ε₀ → (c₀ : EReal) ≤ geometricEntropyAt H X S ε := by
    intro ε hε_pos hε
    rw [geometricEntropyAt_def]
    refine le_limsup_of_frequently_le ?_ ?_
    · rw [Filter.frequently_atTop]
      intro N
      let m : ℕ := N + 1
      refine ⟨k * m, ?_, ?_⟩
      · calc
          N ≤ m := Nat.le_succ N
          _ = 1 * m := (Nat.one_mul m).symm
          _ ≤ k * m := Nat.mul_le_mul_right m hk_pos
      · have hm : 1 ≤ m := Nat.succ_le_succ (Nat.zero_le N)
        have hcard_m : ((2 : ℝ≥0∞) ^ m) ≤ (maxSeparatedCard H X S (k * m) ε : ℝ≥0∞) := by
          exact_mod_cast hcard_ge ε hε_pos hε m
        have hlog_ge : ENNReal.log ((2 : ℝ≥0∞) ^ m) ≤
            ENNReal.log (maxSeparatedCard H X S (k * m) ε) :=
          ENNReal.log_monotone hcard_m
        have h2_eq : (2 : ℝ≥0∞) = ENNReal.ofReal 2 := by norm_num
        have hlog2 : ENNReal.log ((2 : ℝ≥0∞) ^ m) = ((m : ℝ) * Real.log 2 : EReal) := by
          rw [ENNReal.log_pow, h2_eq, ENNReal.log_ofReal]
          norm_num
        have hkm_pos : (0 : ℝ) < ((k * m : ℕ) : ℝ) := by
          positivity
        rw [hlog2] at hlog_ge
        have hdiv :
            (((m : ℝ) * Real.log 2 : ℝ) : EReal) / ((k * m : ℕ) : EReal) = (c₀ : EReal) := by
          rw [← EReal.coe_natCast, ← EReal.coe_div]
          congr 1
          push_cast
          have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hm)
          dsimp only [c₀]
          field_simp [hm_ne]
        rw [← hdiv]
        exact monotone_div_right_of_nonneg (by exact_mod_cast Nat.zero_le (k * m)) hlog_ge
    · exact Filter.isBoundedUnder_of_eventually_le (a := ⊤)
        (Filter.Eventually.of_forall fun _ ↦ le_top)
  have h_ev : ∀ᶠ ε : ℝ in nhdsWithin 0 (Set.Ioi 0), (c₀ : EReal) ≤ geometricEntropyAt H X S ε :=
    Filter.eventually_iff_exists_mem.mpr
      ⟨Set.Ioo 0 ε₀, Ioo_mem_nhdsGT hε₀, fun ε hε ↦ h_ent_at ε hε.1 hε.2⟩
  have h_le : (c₀ : EReal) ≤ geometricEntropy H X S :=
    le_liminf_of_le (Filter.isCoboundedUnder_ge_of_le _ fun _ ↦ le_top) h_ev
  exact (EReal.coe_pos.mpr hc₀_pos).trans_le h_le

/-- Any group action on a metric space admitting a semi ping-pong configuration with metric
separation between target sets has positive geometric entropy. -/
theorem semiPingPong_geometricEntropy_pos {G X : Type*} [Group G] [MetricSpace X] [MulAction G X]
    {A B₁ B₂ : Set X} {g₁ g₂ : G} (hpp : MulAction.IsSemiPingPong G A B₁ B₂ g₁ g₂)
    {ε₀ : ℝ} (hε₀ : 0 < ε₀) (hsep : ∀ u ∈ B₁, ∀ v ∈ B₂, ε₀ ≤ dist u v) :
    HasPositiveGeometricEntropy G X := by
  let H : Subgroup G := Subgroup.closure ({g₁, g₂} : Set G)
  have hg₁ : g₁ ∈ H := Subgroup.subset_closure (by simp)
  have hg₂ : g₂ ∈ H := Subgroup.subset_closure (by simp)
  let h₁ : H := ⟨g₁, hg₁⟩
  let h₂ : H := ⟨g₂, hg₂⟩
  let S : Set H := Group.symmUnit ({h₁, h₂} : Set H)
  have hS_fin : S.Finite := by
    dsimp only [S]
    rw [Group.symmUnit_def]
    exact (((Set.toFinite ({h₁, h₂} : Set H)).union
      (Set.toFinite ({h₁, h₂} : Set H)).inv).union (Set.finite_singleton 1))
  have hS_inv : S⁻¹ = S := Group.inv_symmUnit _
  have hS_closure : Subgroup.closure S = ⊤ := by
    rw [Group.closure_symmUnit_eq_closure, eq_top_iff]
    rintro ⟨x, hx⟩ _
    have hmap : Subgroup.map H.subtype (Subgroup.closure ({h₁, h₂} : Set H)) = H := by
      rw [MonoidHom.map_closure]
      have himg : H.subtype '' ({h₁, h₂} : Set H) = ({g₁, g₂} : Set G) := by
        ext z
        simp [h₁, h₂]
      rw [himg]
    have hx' : x ∈ Subgroup.map H.subtype (Subgroup.closure ({h₁, h₂} : Set H)) :=
      hmap.symm ▸ hx
    obtain ⟨y, hy, hyx⟩ := Subgroup.mem_map.mp hx'
    have hyx' : y = ⟨x, hx⟩ := Subtype.ext (show (y : G) = x from hyx)
    exact hyx' ▸ hy
  refine ⟨H, S, hS_fin, ⟨hS_inv, hS_closure⟩, Group.one_mem_symmUnit _, ?_⟩
  exact semiPingPong_geometricEntropy_pos_subgroup hpp hε₀ hsep H hg₁ hg₂ hS_closure

end GeometricEntropy

section BoundaryBumping

/-- **Boundary Bumping Theorem**: Let `X` be a continuum (compact Hausdorff connected space) and
let `U ⊆ X` be a nonempty proper open subset. Then every connected component of `closure U`
intersects `frontier U`. -/
theorem boundaryBumping {X : Type*} [TopologicalSpace X] [CompactSpace X] [T2Space X]
    [ConnectedSpace X] {U : Set X} (hU : IsOpen U) (hUne : U ≠ Set.univ)
    {x : X} (hx : x ∈ closure U) :
    (connectedComponentIn (closure U) x ∩ frontier U).Nonempty := by
  by_cases hxU : x ∈ U
  · exact TopologicalSpace.boundary_bumping_connectedComponentIn hU hUne hxU
  · refine ⟨x, mem_connectedComponentIn hx, ?_⟩
    rw [hU.frontier_eq]
    exact ⟨hx, hxU⟩

end BoundaryBumping

end Papers.arxiv_2102_00401

module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dominika Jasińska, Yuri Kozitsky, "A Markov
   process for an infinite age-structured population", arXiv:2112.04992 (v1),
   https://arxiv.org/abs/2112.04992. Original paper copyright (c) 2021 Dominika Jasińska, Yuri
   Kozitsky, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode, Section 5).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2112_04992.MultiConfig

import Mathlib.MeasureTheory.Function.SimpleFuncDense
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Topology.Metrizable.Basic
import Mathlib.Topology.UrysohnsLemma

/-!
# Marked Configuration Space $(\widehat{\Gamma}, \kappa)$

Formalization of marked configurations $\widehat{\Gamma}$ (`MarkedConfig V σ`), ground projections
`toMultiConfig` ($\breve{p}$) and `groundConfig` ($p$), configuration operations (`markedWindow`,
`markedSingleton`, `markedUnion`, `markedInsert`, `markedErase`, `markedSum`), the Polish metric
`markedConfigDist` ($\kappa$), compact window approximation, the repaired ground projection bound
(with counterexample to factor $1$ on $\mathbb{R}$), completeness, separability, and continuity
and Borel measurability of particle sums.

## Main declarations

- `Papers.arxiv_2112_04992.MarkedConfig`, `Papers.arxiv_2112_04992.toMultiConfig`,
  `Papers.arxiv_2112_04992.groundConfig`, `Papers.arxiv_2112_04992.markedWindow`,
  `Papers.arxiv_2112_04992.markedSingleton`, `Papers.arxiv_2112_04992.markedUnion`,
  `Papers.arxiv_2112_04992.markedInsert`, `Papers.arxiv_2112_04992.markedErase`,
  `Papers.arxiv_2112_04992.markedSum`.
- `Papers.arxiv_2112_04992.markedConfigDistPart`, `Papers.arxiv_2112_04992.markedConfigDist`,
  `Papers.arxiv_2112_04992.markedConfigDist_lt_one`,
  `Papers.arxiv_2112_04992.exists_compact_abs_markedConfigDist_window_sub_lt`,
  `Papers.arxiv_2112_04992.multiConfigDist_toMultiConfig_le`,
  `Papers.arxiv_2112_04992.exists_not_multiConfigDist_toMultiConfig_le_markedConfigDist_real`,
  `Papers.arxiv_2112_04992.markedConfigSliceDist`,
  `Papers.arxiv_2112_04992.markedConfigSliceDist_le`,
  `Papers.arxiv_2112_04992.continuous_markedSum_compactAge`,
  `Papers.arxiv_2112_04992.measurable_markedSum`.

## Source correspondence

`main.tex` (`arXiv:2112.04992v1`, Section 2.2 lines 534–745):
`\label{uM10}`, `\label{uM13}`
(repaired factor `2`, see `README.md#formalization-notes`), `\label{uJ}`.
-/

public section

namespace Papers.arxiv_2112_04992

noncomputable section

open Filter Function MeasureTheory Metric Set Topology
open scoped BoundedContinuousFunction CompactlySupported NNReal Topology

section Basic
variable {X : Type*} [TopologicalSpace X]

/-- Locally finite marked configuration $\hat{\gamma} \in \widehat{\Gamma}$ assigning a finite
age multiset `marks x : MarkSpace σ` to each spatial location `x : X`. -/
@[ext] structure MarkedConfig (V : SpatialTestFamily X) (σ : AgeExponentSeq) where
  /-- Age multiset $a_{\hat{\gamma}}(x) \in \mathcal{A}$ at site $x \in X$. -/
  marks : X → MarkSpace σ
  /-- Local finiteness: each compact set meets only finitely many occupied sites. -/
  locallyFinite : ∀ ⦃K : Set X⦄, IsCompact K → ({x ∈ K | marks x ≠ ∅}).Finite

/-- Empty marked configuration $\varnothing \in \widehat{\Gamma}$. -/
instance (V : SpatialTestFamily X) (σ : AgeExponentSeq) : EmptyCollection (MarkedConfig V σ) :=
  ⟨⟨fun _ ↦ ∅, fun _ _ ↦ by simp⟩⟩
/-- Default empty marked configuration. -/
instance (V : SpatialTestFamily X) (σ : AgeExponentSeq) : Inhabited (MarkedConfig V σ) := ⟨∅⟩
@[simp, grind =] theorem MarkedConfig.marks_empty (V : SpatialTestFamily X) (σ : AgeExponentSeq)
    (x : X) : (∅ : MarkedConfig V σ).marks x = ∅ := by rfl

/-- Projection $\breve{p} : \widehat{\Gamma} \to \breve{\Gamma}$ forgetting particle ages. -/
def toMultiConfig {V : SpatialTestFamily X} {σ : AgeExponentSeq}
    (γ : MarkedConfig V σ) : MultiConfig V where
  mult x := (γ.marks x).ages.card
  locallyFinite _ hK := (γ.locallyFinite hK).subset fun _ ⟨hxK, hne⟩ ↦
    ⟨hxK, fun h0 ↦ hne (by simp [h0])⟩
@[simp, grind =] theorem toMultiConfig_mult {V : SpatialTestFamily X} {σ : AgeExponentSeq}
    (γ : MarkedConfig V σ) (x : X) : (toMultiConfig γ).mult x = (γ.marks x).ages.card := by rfl
@[simp, grind =] theorem toMultiConfig_empty (V : SpatialTestFamily X) (σ : AgeExponentSeq) :
    toMultiConfig (∅ : MarkedConfig V σ) = ∅ := by ext x; simp

/-- Ground simple configuration $p(\hat{\gamma}) \in \Gamma$ of occupied locations. -/
def groundConfig {V : SpatialTestFamily X} {σ : AgeExponentSeq}
    (γ : MarkedConfig V σ) : SimpleConfig X where
  pts := {x : X | γ.marks x ≠ ∅}
  locallyFinite _ hK := (γ.locallyFinite hK).subset fun _ ⟨hx1, hx2⟩ ↦ ⟨hx2, hx1⟩
theorem groundConfig_pts {V : SpatialTestFamily X} {σ : AgeExponentSeq} (γ : MarkedConfig V σ) :
    (groundConfig γ).pts = {x : X | γ.marks x ≠ ∅} := by rfl
@[simp, grind =] theorem mem_groundConfig_pts {V : SpatialTestFamily X} {σ : AgeExponentSeq}
    (γ : MarkedConfig V σ) (x : X) : x ∈ (groundConfig γ).pts ↔ γ.marks x ≠ ∅ := by rfl
theorem groundConfig_eq_multiGround_toMultiConfig {V : SpatialTestFamily X} {σ : AgeExponentSeq}
    (γ : MarkedConfig V σ) : groundConfig γ = multiGround (toMultiConfig γ) := by
  ext x; simp [groundConfig_pts, multiGround_pts]
@[simp, grind =] theorem groundConfig_empty (V : SpatialTestFamily X) (σ : AgeExponentSeq) :
    groundConfig (∅ : MarkedConfig V σ) = ∅ := by ext x; simp [groundConfig_pts]

/-- Window restriction $\hat{\gamma} \cap \Lambda$ of a marked configuration to `Λ : Set X`. -/
def markedWindow {V : SpatialTestFamily X} {σ : AgeExponentSeq} (Λ : Set X)
    (γ : MarkedConfig V σ) : MarkedConfig V σ where
  marks x := by classical exact if x ∈ Λ then γ.marks x else ∅
  locallyFinite _ hK := (γ.locallyFinite hK).subset fun _ ⟨hxK, hne⟩ ↦
    ⟨hxK, fun h0 ↦ by classical simp [h0] at hne⟩
@[simp, grind =] theorem markedWindow_marks_of_mem {V : SpatialTestFamily X} {σ : AgeExponentSeq}
    {Λ : Set X} (γ : MarkedConfig V σ) {x : X} (hx : x ∈ Λ) :
    (markedWindow Λ γ).marks x = γ.marks x := by
  classical exact ite_eq_left_iff.mpr fun h ↦ absurd hx h
@[simp, grind =] theorem markedWindow_marks_of_not_mem {V : SpatialTestFamily X}
    {σ : AgeExponentSeq} {Λ : Set X} (γ : MarkedConfig V σ) {x : X} (hx : x ∉ Λ) :
    (markedWindow Λ γ).marks x = ∅ := by
  classical exact ite_eq_right_iff.mpr fun h ↦ absurd h hx
@[simp, grind =] theorem markedWindow_empty {V : SpatialTestFamily X} {σ : AgeExponentSeq}
    (Λ : Set X) : markedWindow Λ (∅ : MarkedConfig V σ) = ∅ := by
  ext x; by_cases hx : x ∈ Λ <;> simp [hx]
@[simp, grind =] theorem markedWindow_idem {V : SpatialTestFamily X} {σ : AgeExponentSeq}
    (Λ : Set X) (γ : MarkedConfig V σ) :
    markedWindow Λ (markedWindow Λ γ) = markedWindow Λ γ := by
  ext x; by_cases hx : x ∈ Λ <;> simp [hx]
theorem toMultiConfig_markedWindow {V : SpatialTestFamily X} {σ : AgeExponentSeq}
    (Λ : Set X) (γ : MarkedConfig V σ) :
    toMultiConfig (markedWindow Λ γ) = multiWindow Λ (toMultiConfig γ) := by
  ext x; by_cases hx : x ∈ Λ <;> simp [hx]

/-- Single-particle marked configuration $\{(x, \alpha)\}$. -/
def markedSingleton (V : SpatialTestFamily X) (σ : AgeExponentSeq) (x : X)
    (α : ℝ≥0) : MarkedConfig V σ where
  marks y := by classical exact if y = x then ⟨{α}⟩ else ∅
  locallyFinite _ _ := (finite_singleton x).subset fun _ ⟨_, hne⟩ ↦ by
    classical by_contra hy; exact hne (ite_eq_right_iff.mpr fun h ↦ absurd h hy)
@[simp, grind =] theorem markedSingleton_marks_self (V : SpatialTestFamily X) (σ : AgeExponentSeq)
    (x : X) (α : ℝ≥0) : (markedSingleton V σ x α).marks x = ⟨{α}⟩ := by
  classical exact ite_eq_left_iff.mpr fun h ↦ absurd rfl h
@[simp, grind =] theorem markedSingleton_marks_of_ne (V : SpatialTestFamily X)
    (σ : AgeExponentSeq) {x y : X} (hy : y ≠ x) (α : ℝ≥0) :
    (markedSingleton V σ x α).marks y = ∅ := by
  classical exact ite_eq_right_iff.mpr fun h ↦ absurd h hy

/-- Superposition $\hat{\gamma}_1 \cup \hat{\gamma}_2$ adding age multisets pointwise. -/
def markedUnion {V : SpatialTestFamily X} {σ : AgeExponentSeq}
    (γ₁ γ₂ : MarkedConfig V σ) : MarkedConfig V σ where
  marks x := ⟨(γ₁.marks x).ages + (γ₂.marks x).ages⟩
  locallyFinite _ hK := ((γ₁.locallyFinite hK).union (γ₂.locallyFinite hK)).subset fun x hx ↦ by
    by_cases h1 : γ₁.marks x = ∅
    · exact Or.inr ⟨hx.1, fun h2 ↦ hx.2 (by ext; simp [h1, h2])⟩
    · exact Or.inl ⟨hx.1, h1⟩
@[simp, grind =] theorem markedUnion_ages {V : SpatialTestFamily X} {σ : AgeExponentSeq}
    (γ₁ γ₂ : MarkedConfig V σ) (x : X) :
    ((markedUnion γ₁ γ₂).marks x).ages = (γ₁.marks x).ages + (γ₂.marks x).ages := by rfl
@[simp, grind =] theorem markedUnion_empty_left {V : SpatialTestFamily X} {σ : AgeExponentSeq}
    (γ : MarkedConfig V σ) : markedUnion ∅ γ = γ := by ext x; simp
@[simp, grind =] theorem markedUnion_empty_right {V : SpatialTestFamily X} {σ : AgeExponentSeq}
    (γ : MarkedConfig V σ) : markedUnion γ ∅ = γ := by ext x; simp
theorem markedUnion_comm {V : SpatialTestFamily X} {σ : AgeExponentSeq}
    (γ₁ γ₂ : MarkedConfig V σ) :
    markedUnion γ₁ γ₂ = markedUnion γ₂ γ₁ := by ext x; simp [add_comm]
theorem markedUnion_assoc {V : SpatialTestFamily X} {σ : AgeExponentSeq}
    (γ₁ γ₂ γ₃ : MarkedConfig V σ) :
    markedUnion (markedUnion γ₁ γ₂) γ₃ = markedUnion γ₁ (markedUnion γ₂ γ₃) := by
  ext x; simp [add_assoc]

/-- Insertion $\hat{\gamma} \cup (x, \alpha)$ of one particle `(x, α)` into `γ`. -/
def markedInsert {V : SpatialTestFamily X} {σ : AgeExponentSeq} (x : X) (α : ℝ≥0)
    (γ : MarkedConfig V σ) : MarkedConfig V σ :=
  markedUnion γ (markedSingleton V σ x α)
theorem markedInsert_def {V : SpatialTestFamily X} {σ : AgeExponentSeq} (x : X) (α : ℝ≥0)
    (γ : MarkedConfig V σ) :
    markedInsert x α γ = markedUnion γ (markedSingleton V σ x α) := by rfl
@[simp, grind =] theorem markedInsert_ages_self {V : SpatialTestFamily X} {σ : AgeExponentSeq}
    (x : X) (α : ℝ≥0) (γ : MarkedConfig V σ) :
    ((markedInsert x α γ).marks x).ages = α ::ₘ (γ.marks x).ages := by
  simp [markedInsert_def, add_comm]
@[simp, grind =] theorem markedInsert_ages_of_ne {V : SpatialTestFamily X} {σ : AgeExponentSeq}
    {x y : X} (hy : y ≠ x) (α : ℝ≥0) (γ : MarkedConfig V σ) :
    ((markedInsert x α γ).marks y).ages = (γ.marks y).ages := by simp [markedInsert_def, hy]

/-- Erasure $\hat{\gamma} \setminus (x, \alpha)$ removing one copy of age `α` at site `x`. -/
def markedErase {V : SpatialTestFamily X} {σ : AgeExponentSeq} (x : X) (α : ℝ≥0)
    (γ : MarkedConfig V σ) : MarkedConfig V σ where
  marks y := by classical exact if y = x then ⟨(γ.marks x).ages.erase α⟩ else γ.marks y
  locallyFinite _ hK := (γ.locallyFinite hK).subset fun y ⟨hyK, hne⟩ ↦ by
    classical refine ⟨hyK, fun h0 ↦ hne ?_⟩
    by_cases hyx : y = x
    · subst hyx; simp [h0, ← MarkSpace.ages_eq_zero_iff]
    · simp [hyx, h0]
@[simp, grind =] theorem markedErase_ages_self {V : SpatialTestFamily X} {σ : AgeExponentSeq}
    (x : X) (α : ℝ≥0) (γ : MarkedConfig V σ) :
    ((markedErase x α γ).marks x).ages = (γ.marks x).ages.erase α := by
  classical
  rw [show (markedErase x α γ).marks x = ⟨(γ.marks x).ages.erase α⟩ from
    ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
@[simp, grind =] theorem markedErase_ages_of_ne {V : SpatialTestFamily X} {σ : AgeExponentSeq}
    {x y : X} (hy : y ≠ x) (α : ℝ≥0) (γ : MarkedConfig V σ) :
    ((markedErase x α γ).marks y).ages = (γ.marks y).ages := by
  classical
  rw [show (markedErase x α γ).marks y = γ.marks y from ite_eq_right_iff.mpr fun h ↦ absurd h hy]
@[simp, grind =] theorem markedErase_markedInsert_self {V : SpatialTestFamily X}
    {σ : AgeExponentSeq} (x : X) (α : ℝ≥0) (γ : MarkedConfig V σ) :
    markedErase x α (markedInsert x α γ) = γ := by ext y; by_cases hy : y = x <;> simp [hy]

/-- Particle sum $\sum_{\hat{x} \in \hat{\gamma}} g(\hat{x})$. -/
def markedSum {V : SpatialTestFamily X} {σ : AgeExponentSeq}
    (γ : MarkedConfig V σ) (g : X → ℝ≥0 → ℝ) : ℝ :=
  ∑' x : X, ((γ.marks x).ages.map (g x)).sum
theorem markedSum_def {V : SpatialTestFamily X} {σ : AgeExponentSeq}
    (γ : MarkedConfig V σ) (g : X → ℝ≥0 → ℝ) :
    markedSum γ g = ∑' x : X, ((γ.marks x).ages.map (g x)).sum := by rfl
@[simp, grind =] theorem markedSum_empty {V : SpatialTestFamily X} {σ : AgeExponentSeq}
    (g : X → ℝ≥0 → ℝ) : markedSum (∅ : MarkedConfig V σ) g = 0 := by simp [markedSum_def]
@[simp, grind =] theorem markedSum_zero {V : SpatialTestFamily X} {σ : AgeExponentSeq}
    (γ : MarkedConfig V σ) : markedSum γ (fun _ _ ↦ 0) = 0 := by simp [markedSum_def]
theorem markedSum_nonneg {V : SpatialTestFamily X} {σ : AgeExponentSeq} (γ : MarkedConfig V σ)
    {g : X → ℝ≥0 → ℝ} (hg : ∀ x α, 0 ≤ g x α) : 0 ≤ markedSum γ g :=
  tsum_nonneg fun x ↦ Multiset.sum_nonneg fun _ hr ↦ by
    rcases Multiset.mem_map.mp hr with ⟨α, _, rfl⟩; exact hg x α
theorem markedSum_const_age {V : SpatialTestFamily X} {σ : AgeExponentSeq}
    (γ : MarkedConfig V σ) (h : X → ℝ) :
    markedSum γ (fun x _ ↦ h x) = multiSum (toMultiConfig γ) h := by
  simp [markedSum_def, multiSum_def, toMultiConfig_mult]
theorem markedSum_eq_sum_of_support_subset_compact {V : SpatialTestFamily X} {σ : AgeExponentSeq}
    (γ : MarkedConfig V σ) {g : X → ℝ≥0 → ℝ} {K : Set X} (hK : IsCompact K)
    (hg : ∀ x ∉ K, ∀ α, g x α = 0) :
    markedSum γ g = ∑ x ∈ (γ.locallyFinite hK).toFinset, ((γ.marks x).ages.map (g x)).sum := by
  rw [markedSum_def]; refine tsum_eq_sum fun x hx ↦ ?_; rw [Set.Finite.mem_toFinset] at hx
  by_cases hxK : x ∈ K
  · simp [show γ.marks x = ∅ from by_contra fun hne ↦ hx ⟨hxK, hne⟩]
  · simp [hg x hxK]
@[simp, grind =] theorem markedSum_markedSingleton (V : SpatialTestFamily X) (σ : AgeExponentSeq)
    (x : X) (α : ℝ≥0) (g : X → ℝ≥0 → ℝ) : markedSum (markedSingleton V σ x α) g = g x α := by
  rw [markedSum_def, tsum_eq_single x (fun y hy ↦ by simp [hy])]; simp
theorem markedSum_markedWindow_of_support_subset {V : SpatialTestFamily X} {σ : AgeExponentSeq}
    {Λ : Set X} (γ : MarkedConfig V σ) {g : X → ℝ≥0 → ℝ} (hg : ∀ x ∉ Λ, ∀ α, g x α = 0) :
    markedSum (markedWindow Λ γ) g = markedSum γ g := by
  rw [markedSum_def, markedSum_def]; congr 1; ext x; by_cases hx : x ∈ Λ <;> simp [hx, hg x]
theorem markedSum_markedUnion_of_support_subset_compact {V : SpatialTestFamily X}
    {σ : AgeExponentSeq} (γ₁ γ₂ : MarkedConfig V σ) {g : X → ℝ≥0 → ℝ} {K : Set X}
    (hK : IsCompact K) (hg : ∀ x ∉ K, ∀ α, g x α = 0) :
    markedSum (markedUnion γ₁ γ₂) g = markedSum γ₁ g + markedSum γ₂ g := by
  classical
  let S : Finset X := (γ₁.locallyFinite hK).toFinset ∪ (γ₂.locallyFinite hK).toFinset
  have heval : ∀ γ : MarkedConfig V σ, (γ.locallyFinite hK).toFinset ⊆ S →
      markedSum γ g = ∑ x ∈ S, ((γ.marks x).ages.map (g x)).sum := fun γ hsub ↦ by
    rw [markedSum_eq_sum_of_support_subset_compact γ hK hg]
    refine Finset.sum_subset hsub fun x _ hx ↦ ?_
    by_cases hxK : x ∈ K
    · simp [show γ.marks x = ∅ from
        by_contra fun hne ↦ hx ((Set.Finite.mem_toFinset _).mpr ⟨hxK, hne⟩)]
    · simp [hg x hxK]
  have hsub12 : ((markedUnion γ₁ γ₂).locallyFinite hK).toFinset ⊆ S := fun x hx ↦ by
    rcases (Set.Finite.mem_toFinset _).mp hx with ⟨hxK, hne⟩
    by_cases h1 : γ₁.marks x = ∅
    · exact Finset.mem_union_right _
        ((Set.Finite.mem_toFinset _).mpr ⟨hxK, fun h2 ↦ hne (by ext; simp [h1, h2])⟩)
    · exact Finset.mem_union_left _ ((Set.Finite.mem_toFinset _).mpr ⟨hxK, h1⟩)
  rw [heval _ hsub12, heval _ Finset.subset_union_left, heval _ Finset.subset_union_right,
    ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun x _ ↦ by simp [Multiset.map_add, Multiset.sum_add]
theorem markedSum_markedInsert_of_support_subset_compact {V : SpatialTestFamily X}
    {σ : AgeExponentSeq} (x : X) (α : ℝ≥0) (γ : MarkedConfig V σ) {g : X → ℝ≥0 → ℝ}
    {K : Set X} (hK : IsCompact K) (hg : ∀ y ∉ K, ∀ β, g y β = 0) :
    markedSum (markedInsert x α γ) g = markedSum γ g + g x α := by
  rw [markedInsert_def, markedSum_markedUnion_of_support_subset_compact _ _ hK hg,
    markedSum_markedSingleton]
theorem markedSum_markedErase_of_support_subset_compact {V : SpatialTestFamily X}
    {σ : AgeExponentSeq} {x : X} {α : ℝ≥0} {γ : MarkedConfig V σ} (hmem : α ∈ (γ.marks x).ages)
    {g : X → ℝ≥0 → ℝ} {K : Set X} (hK : IsCompact K) (hg : ∀ y ∉ K, ∀ β, g y β = 0) :
    markedSum (markedErase x α γ) g = markedSum γ g - g x α := by
  have hins : markedInsert x α (markedErase x α γ) = γ := by
    refine MarkedConfig.ext (funext fun y ↦ MarkSpace.ext ?_)
    by_cases hy : y = x
    · subst hy; simpa using Multiset.cons_erase hmem
    · simp [hy]
  have hsum := markedSum_markedInsert_of_support_subset_compact x α (markedErase x α γ) hK hg
  rw [hins] at hsum; linarith
end Basic

/-! ### Series metric `κ` on `MarkedConfig V σ` -/

private abbrev wt3 (p : ℕ+ × ℕ+ × ℕ+) : ℝ :=
  (2 : ℝ) ^ (-((p.1 : ℕ) + (p.2.1 : ℕ) + (p.2.2 : ℕ) : ℕ) : ℤ)
private lemma zpow_neg_triple (s k n : ℕ+) :
    wt3 (s, k, n) =
      (2 : ℝ) ^ (-(s : ℕ) : ℤ) * ((2 : ℝ) ^ (-(k : ℕ) : ℤ) * (2 : ℝ) ^ (-(n : ℕ) : ℤ)) := by
  have h : (-(((s : ℕ) + (k : ℕ) + (n : ℕ) : ℕ) : ℤ)) =
      -((s : ℕ) : ℤ) + (-((k : ℕ) : ℤ) + -((n : ℕ) : ℤ)) := by push_cast; ring
  rw [wt3, h, zpow_add₀ (by norm_num), zpow_add₀ (by norm_num)]
theorem summable_two_zpow_neg_triple :
    Summable fun p : ℕ+ × ℕ+ × ℕ+ ↦
      (2 : ℝ) ^ (-((p.1 : ℕ) + (p.2.1 : ℕ) + (p.2.2 : ℕ) : ℕ) : ℤ) := by
  have h2 := summable_two_zpow_neg_pnat.mul_of_nonneg summable_two_zpow_neg_pnat
    (fun _ ↦ by positivity) (fun _ ↦ by positivity)
  convert summable_two_zpow_neg_pnat.mul_of_nonneg h2
    (fun _ ↦ by positivity) (fun _ ↦ by positivity) using 1
  ext ⟨s, k, n⟩; exact zpow_neg_triple s k n
private lemma summable_two_zpow_neg_slice (s : ℕ+) : Summable fun q : ℕ+ × ℕ+ ↦ wt3 (s, q) := by
  have h2 := summable_two_zpow_neg_pnat.mul_of_nonneg summable_two_zpow_neg_pnat
    (fun _ ↦ by positivity) (fun _ ↦ by positivity)
  exact (h2.mul_left ((2 : ℝ) ^ (-(s : ℕ) : ℤ))).congr fun ⟨k, n⟩ ↦ (zpow_neg_triple s k n).symm
private lemma tsum_two_zpow_neg_slice (s : ℕ+) :
    (∑' q : ℕ+ × ℕ+, wt3 (s, q)) = (2 : ℝ) ^ (-(s : ℕ) : ℤ) := by
  have hk : ∀ k : ℕ+, Summable fun n : ℕ+ ↦ wt3 (s, k, n) := fun k ↦
    (summable_two_zpow_neg_pnat.mul_left
      ((2 : ℝ) ^ (-(s : ℕ) : ℤ) * (2 : ℝ) ^ (-(k : ℕ) : ℤ))).congr fun n ↦ by
        rw [zpow_neg_triple s k n, mul_assoc]
  rw [(summable_two_zpow_neg_slice s).tsum_prod' hk]
  simp_rw [zpow_neg_triple, tsum_mul_left, tsum_two_zpow_neg_pnat, mul_one]
  rw [tsum_two_zpow_neg_pnat, mul_one]
theorem tsum_two_zpow_neg_triple :
    (∑' p : ℕ+ × ℕ+ × ℕ+, (2 : ℝ) ^ (-((p.1 : ℕ) + (p.2.1 : ℕ) + (p.2.2 : ℕ) : ℕ) : ℤ)) = 1 := by
  rw [summable_two_zpow_neg_triple.tsum_prod' summable_two_zpow_neg_slice]
  simp_rw [tsum_two_zpow_neg_slice, tsum_two_zpow_neg_pnat]
private lemma exists_finset_tail_two_zpow_triple_lt {ε : ℝ} (hε : 0 < ε) :
    ∃ G : Finset (ℕ+ × ℕ+ × ℕ+), (∑' p : {p : ℕ+ × ℕ+ × ℕ+ // p ∉ G}, wt3 p.1) < ε := by
  obtain ⟨G, hG⟩ := eventually_atTop.mp ((tendsto_order.mp summable_two_zpow_neg_triple.hasSum).1
    (1 - ε) (by rw [tsum_two_zpow_neg_triple]; linarith))
  have hG' : 1 - ε < ∑ p ∈ G, wt3 p := hG G le_rfl
  have hsplit := summable_two_zpow_neg_triple.sum_add_tsum_compl (s := G)
  rw [tsum_two_zpow_neg_triple] at hsplit
  change ∑ p ∈ G, wt3 p + (∑' p : {p : ℕ+ × ℕ+ × ℕ+ // p ∉ G}, wt3 p.1) = 1 at hsplit
  exact ⟨G, by linarith⟩

section DistDefs
variable {X : Type*} [TopologicalSpace X] {V : SpatialTestFamily X} {σ : AgeExponentSeq}
/-- Coordinate pseudometric $\kappa_{s,k,n}(\hat{\gamma}, \hat{\gamma}')$. -/
def markedConfigDistPart (V : SpatialTestFamily X) (σ : AgeExponentSeq) (s k n : ℕ+)
    (γ γ' : MarkedConfig V σ) : ℝ :=
  |markedSum γ (compoundTestG V.toSpatialTestSeq σ s k n) -
    markedSum γ' (compoundTestG V.toSpatialTestSeq σ s k n)|
theorem markedConfigDistPart_def (V : SpatialTestFamily X) (σ : AgeExponentSeq) (s k n : ℕ+)
    (γ γ' : MarkedConfig V σ) :
    markedConfigDistPart V σ s k n γ γ' =
      |markedSum γ (compoundTestG V.toSpatialTestSeq σ s k n) -
        markedSum γ' (compoundTestG V.toSpatialTestSeq σ s k n)| := by rfl
private abbrev κTerm (V : SpatialTestFamily X) (σ : AgeExponentSeq)
    (γ γ' : MarkedConfig V σ) (p : ℕ+ × ℕ+ × ℕ+) : ℝ :=
  wt3 p * (markedConfigDistPart V σ p.1 p.2.1 p.2.2 γ γ' /
    (1 + markedConfigDistPart V σ p.1 p.2.1 p.2.2 γ γ'))
theorem markedSum_compoundTestG_eq (V : SpatialTestFamily X) (σ : AgeExponentSeq) (s k n : ℕ+)
    (γ : MarkedConfig V σ) :
    markedSum γ (compoundTestG V.toSpatialTestSeq σ s k n) =
      ∑' x : X, V s x * ((γ.marks x).ages.map (markTestW σ k n)).sum := by
  rw [markedSum_def]; congr 1; ext x
  rw [show compoundTestG V.toSpatialTestSeq σ s k n x = fun α ↦ V s x * markTestW σ k n α from
    funext fun α ↦ compoundTestG_def _ _ _ _ _ _ _]
  exact Multiset.sum_map_mul_left
theorem summable_markedConfigDist (V : SpatialTestFamily X) (σ : AgeExponentSeq)
    (γ γ' : MarkedConfig V σ) :
    Summable fun p : ℕ+ × ℕ+ × ℕ+ ↦
      (2 : ℝ) ^ (-((p.1 : ℕ) + (p.2.1 : ℕ) + (p.2.2 : ℕ) : ℕ) : ℤ) *
        (markedConfigDistPart V σ p.1 p.2.1 p.2.2 γ γ' /
          (1 + markedConfigDistPart V σ p.1 p.2.1 p.2.2 γ γ')) := by
  refine Summable.of_nonneg_of_le (fun p ↦ ?_) (fun p ↦ ?_) summable_two_zpow_neg_triple
  · have : 0 ≤ markedConfigDistPart V σ p.1 p.2.1 p.2.2 γ γ' := abs_nonneg _; positivity
  · have : 0 ≤ markedConfigDistPart V σ p.1 p.2.1 p.2.2 γ γ' := abs_nonneg _
    exact mul_le_of_le_one_right (by positivity) (div_le_one_of_le₀ (by linarith) (by positivity))
/-- Series metric $\kappa(\hat{\gamma}, \hat{\gamma}')$ on `MarkedConfig V σ`. -/
def markedConfigDist (V : SpatialTestFamily X) (σ : AgeExponentSeq)
    (γ γ' : MarkedConfig V σ) : ℝ := ∑' p : ℕ+ × ℕ+ × ℕ+, κTerm V σ γ γ' p
theorem markedConfigDist_def (V : SpatialTestFamily X) (σ : AgeExponentSeq)
    (γ γ' : MarkedConfig V σ) :
    markedConfigDist V σ γ γ' =
      ∑' p : ℕ+ × ℕ+ × ℕ+,
        (2 : ℝ) ^ (-((p.1 : ℕ) + (p.2.1 : ℕ) + (p.2.2 : ℕ) : ℕ) : ℤ) *
          (markedConfigDistPart V σ p.1 p.2.1 p.2.2 γ γ' /
            (1 + markedConfigDistPart V σ p.1 p.2.1 p.2.2 γ γ')) := by rfl
theorem markedConfigDist_lt_one (V : SpatialTestFamily X) (σ : AgeExponentSeq)
    (γ γ' : MarkedConfig V σ) : markedConfigDist V σ γ γ' < 1 := by
  rw [markedConfigDist_def]; conv_rhs => rw [← tsum_two_zpow_neg_triple]
  refine Summable.tsum_lt_tsum (i := (1, 1, 1)) (fun p ↦ ?_) ?_
    (summable_markedConfigDist V σ γ γ') summable_two_zpow_neg_triple
  · have : 0 ≤ markedConfigDistPart V σ p.1 p.2.1 p.2.2 γ γ' := abs_nonneg _
    exact mul_le_of_le_one_right (by positivity) (div_le_one_of_le₀ (by linarith) (by positivity))
  · have : 0 ≤ markedConfigDistPart V σ 1 1 1 γ γ' := abs_nonneg _
    exact mul_lt_of_lt_one_right (by positivity) ((div_lt_one (by positivity)).mpr (by linarith))
private lemma le_markedConfigDist_term (s k n : ℕ+) (γ γ' : MarkedConfig V σ) :
    κTerm V σ γ γ' (s, k, n) ≤ markedConfigDist V σ γ γ' :=
  (summable_markedConfigDist V σ γ γ').le_tsum (s, k, n) fun p _ ↦ by
    have : 0 ≤ markedConfigDistPart V σ p.1 p.2.1 p.2.2 γ γ' := abs_nonneg _; positivity
private lemma markedConfigDist_lt_of_finset {γ γ' : MarkedConfig V σ}
    {G : Finset (ℕ+ × ℕ+ × ℕ+)} {ε : ℝ} (hε : 0 < ε)
    (hG : (∑' p : {p : ℕ+ × ℕ+ × ℕ+ // p ∉ G}, wt3 p.1) < ε / 2)
    (hpart : ∀ p ∈ G, markedConfigDistPart V σ p.1 p.2.1 p.2.2 γ γ' ≤ ε / 2) :
    markedConfigDist V σ γ γ' < ε := by
  rw [markedConfigDist_def]
  have hsplit := (summable_markedConfigDist V σ γ γ').sum_add_tsum_compl (s := G)
  change ∑ p ∈ G, κTerm V σ γ γ' p +
    (∑' p : {p : ℕ+ × ℕ+ × ℕ+ // p ∉ G}, κTerm V σ γ γ' p.1) = _ at hsplit
  rw [← hsplit]
  have hhead : ∑ p ∈ G, κTerm V σ γ γ' p ≤ ε / 2 := by
    refine (Finset.sum_le_sum (g := fun p ↦ wt3 p * (ε / 2)) fun p hp ↦ ?_).trans ?_
    · have hd : 0 ≤ markedConfigDistPart V σ p.1 p.2.1 p.2.2 γ γ' := abs_nonneg _
      exact mul_le_mul_of_nonneg_left ((div_le_self hd (by linarith)).trans (hpart p hp))
        (by positivity)
    · rw [← Finset.sum_mul]
      exact mul_le_of_le_one_left (half_pos hε).le
        ((summable_two_zpow_neg_triple.sum_le_tsum G fun _ _ ↦ by positivity).trans_eq
          tsum_two_zpow_neg_triple)
  have htail : (∑' p : {p : ℕ+ × ℕ+ × ℕ+ // p ∉ G}, κTerm V σ γ γ' p.1) < ε / 2 :=
    (Summable.tsum_le_tsum (fun p ↦ by
      have : 0 ≤ markedConfigDistPart V σ p.1.1 p.1.2.1 p.1.2.2 γ γ' := abs_nonneg _
      exact mul_le_of_le_one_right (by positivity)
        (div_le_one_of_le₀ (by linarith) (by positivity)))
      ((summable_markedConfigDist V σ γ γ').subtype _)
      (summable_two_zpow_neg_triple.subtype _)).trans_lt hG
  linarith
private lemma markedConfigDist_tail_le (F : Finset ℕ+) (γ γ' : MarkedConfig V σ) :
    (∑' p : {p : ℕ+ × ℕ+ × ℕ+ // p.1 ∉ F}, κTerm V σ γ γ' p.1) ≤
      ∑' s : {s : ℕ+ // s ∉ F}, (2 : ℝ) ^ (-(s.1 : ℕ) : ℤ) := by
  refine (Summable.tsum_le_tsum (fun p ↦ by
      have : 0 ≤ markedConfigDistPart V σ p.1.1 p.1.2.1 p.1.2.2 γ γ' := abs_nonneg _
      exact mul_le_of_le_one_right (by positivity)
        (div_le_one_of_le₀ (by linarith) (by positivity)))
      ((summable_markedConfigDist V σ γ γ').subtype _)
      (summable_two_zpow_neg_triple.subtype _)).trans_eq ?_
  let e : {s : ℕ+ // s ∉ F} × (ℕ+ × ℕ+) ≃ {p : ℕ+ × ℕ+ × ℕ+ // p.1 ∉ F} :=
    ⟨fun ⟨⟨s, hs⟩, q⟩ ↦ ⟨(s, q), hs⟩, fun ⟨⟨s, q⟩, hs⟩ ↦ ⟨⟨s, hs⟩, q⟩,
      fun ⟨⟨_, _⟩, _⟩ ↦ rfl, fun ⟨⟨_, _⟩, _⟩ ↦ rfl⟩
  rw [← e.tsum_eq]; dsimp only [comp_def]
  have hsum_e : Summable fun x : {s : ℕ+ // s ∉ F} × (ℕ+ × ℕ+) ↦ wt3 (x.1.1, x.2) :=
    e.summable_iff.mpr (summable_two_zpow_neg_triple.subtype _)
  rw [show (∑' c : {s : ℕ+ // s ∉ F} × (ℕ+ × ℕ+), wt3 (e c).1) =
    ∑' x : {s : ℕ+ // s ∉ F} × (ℕ+ × ℕ+), wt3 (x.1.1, x.2) from rfl,
    hsum_e.tsum_prod' fun s ↦ summable_two_zpow_neg_slice s.1]
  simp_rw [tsum_two_zpow_neg_slice]
/-- Spatial slice pseudometric $\tilde{\kappa}_s(\hat{\gamma}, \hat{\gamma}')$. -/
def markedConfigSliceDist (V : SpatialTestFamily X) (σ : AgeExponentSeq) (s : ℕ+)
    (γ γ' : MarkedConfig V σ) : ℝ := ∑' q : ℕ+ × ℕ+, κTerm V σ γ γ' (s, q)
theorem markedConfigSliceDist_def (V : SpatialTestFamily X) (σ : AgeExponentSeq) (s : ℕ+)
    (γ γ' : MarkedConfig V σ) :
    markedConfigSliceDist V σ s γ γ' =
      ∑' q : ℕ+ × ℕ+,
        (2 : ℝ) ^ (-((s : ℕ) + (q.1 : ℕ) + (q.2 : ℕ) : ℕ) : ℤ) *
          (markedConfigDistPart V σ s q.1 q.2 γ γ' /
            (1 + markedConfigDistPart V σ s q.1 q.2 γ γ')) := by rfl
private lemma summable_markedConfigSliceDist (s : ℕ+) (γ γ' : MarkedConfig V σ) :
    Summable fun q : ℕ+ × ℕ+ ↦ κTerm V σ γ γ' (s, q) :=
  ((summable_markedConfigDist V σ γ γ').comp_injective
    (i := fun q : ℕ+ × ℕ+ ↦ (s, q)) fun _ _ h ↦ by cases h; rfl).congr fun _ ↦ rfl
private lemma markDist_le_scale_sliceDist {s : ℕ+} {q : ℝ} (hq_pos : 0 < q) (hq_le : q ≤ 1)
    {a a' : MarkSpace σ} {γ γ' : MarkedConfig V σ}
    (hpart : ∀ k n : ℕ+, markedConfigDistPart V σ s k n γ γ' = q * markDistPart σ k n a a') :
    dist a a' ≤ ((2 : ℝ) ^ (s : ℕ) / q) * markedConfigSliceDist V σ s γ γ' := by
  rw [markSpace_dist_def, markDist_def, markedConfigSliceDist_def, ← tsum_mul_left]
  refine (summable_markDist σ a a').tsum_le_tsum (fun ⟨k, n⟩ ↦ ?_)
    ((summable_markedConfigSliceDist s γ γ').mul_left _)
  rw [hpart k n, show (2 : ℝ) ^ (-((s : ℕ) + (k : ℕ) + (n : ℕ) : ℕ) : ℤ) =
    wt3 (s, k, n) from rfl, zpow_neg_triple s k n]
  have hd : 0 ≤ markDistPart σ k n a a' := by rw [markDistPart_def]; exact abs_nonneg _
  have hpow : (2 : ℝ) ^ (s : ℕ) * (2 : ℝ) ^ (-(s : ℕ) : ℤ) = 1 := by
    rw [zpow_neg, zpow_natCast, mul_inv_cancel₀ (by positivity)]
  have hkn : (2 : ℝ) ^ (-(k : ℕ) : ℤ) * (2 : ℝ) ^ (-(n : ℕ) : ℤ) =
      (2 : ℝ) ^ (-(k + n : ℕ) : ℤ) := by rw [← zpow_add₀ (by norm_num)]; congr 1; push_cast; ring
  have hrew : ((2 : ℝ) ^ (s : ℕ) / q) *
      ((2 : ℝ) ^ (-(s : ℕ) : ℤ) * ((2 : ℝ) ^ (-(k : ℕ) : ℤ) * (2 : ℝ) ^ (-(n : ℕ) : ℤ)) *
        (q * markDistPart σ k n a a' / (1 + q * markDistPart σ k n a a'))) =
      (2 : ℝ) ^ (-(k + n : ℕ) : ℤ) *
        (markDistPart σ k n a a' / (1 + q * markDistPart σ k n a a')) := by
    calc _ = ((2 : ℝ) ^ (s : ℕ) * (2 : ℝ) ^ (-(s : ℕ) : ℤ)) *
          ((2 : ℝ) ^ (-(k : ℕ) : ℤ) * (2 : ℝ) ^ (-(n : ℕ) : ℤ)) *
          ((q / q) * (markDistPart σ k n a a' / (1 + q * markDistPart σ k n a a'))) := by ring
      _ = _ := by rw [hpow, div_self hq_pos.ne', hkn, one_mul, one_mul]
  rw [hrew]
  exact mul_le_mul_of_nonneg_left
    (div_le_div_of_nonneg_left hd (by positivity) (by nlinarith)) (by positivity)
private def markedAgesOn (Δ : Set X) (hΔ : IsCompact Δ) (γ : MarkedConfig V σ) : MarkSpace σ :=
  ⟨(γ.locallyFinite hΔ).toFinset.val.bind fun y ↦ (γ.marks y).ages⟩
private lemma markedAgesOn_card (Δ : Set X) (hΔ : IsCompact Δ) (γ : MarkedConfig V σ) :
    (markedAgesOn Δ hΔ γ).ages.card = multiCardOn Δ hΔ (toMultiConfig γ) := by
  rw [markedAgesOn, Multiset.card_bind, multiCardOn_def, Finset.sum_eq_multiset_sum]
  rw [show (γ.locallyFinite hΔ).toFinset = ((toMultiConfig γ).locallyFinite hΔ).toFinset by
    ext y; simp [toMultiConfig_mult]]; rfl
private lemma markedAgesOn_sum_map (Δ : Set X) (hΔ : IsCompact Δ) (γ : MarkedConfig V σ)
    (f : ℝ≥0 → ℝ) :
    ((markedAgesOn Δ hΔ γ).ages.map f).sum =
      ∑ y ∈ (γ.locallyFinite hΔ).toFinset, ((γ.marks y).ages.map f).sum := by
  rw [markedAgesOn, Multiset.map_bind, Multiset.sum_bind, Finset.sum_eq_multiset_sum]
private lemma markedAgesOn_eq_of_support_subset {Δ Δ' : Set X} (hΔ : IsCompact Δ)
    (hΔ' : IsCompact Δ') (γ : MarkedConfig V σ) (hsub : Δ' ⊆ Δ)
    (hzero : ∀ y ∈ Δ \ Δ', γ.marks y = ∅) :
    markedAgesOn Δ hΔ γ = markedAgesOn Δ' hΔ' γ := by
  have hfin : (γ.locallyFinite hΔ).toFinset = (γ.locallyFinite hΔ').toFinset := by
    ext y; simp only [Set.Finite.mem_toFinset, mem_ofPred_eq]
    exact ⟨fun ⟨hyΔ, hne⟩ ↦ ⟨by_contra fun hn ↦ hne (hzero y ⟨hyΔ, hn⟩), hne⟩,
      fun ⟨hyΔ', hne⟩ ↦ ⟨hsub hyΔ', hne⟩⟩
  simp [markedAgesOn, hfin]
private lemma markedSum_compoundTestG_eq_markedAgesOn {s : ℕ+} {q : ℝ} {Δ W₁ : Set X}
    (hΔ : IsCompact Δ) (hVs0 : ∀ y ∉ Δ, V s y = 0) (hVs1 : ∀ y ∈ W₁, V s y = q)
    (η : MarkedConfig V σ) (hzero : ∀ y ∈ Δ, y ∉ W₁ → η.marks y = ∅) (k n : ℕ+) :
    markedSum η (compoundTestG V.toSpatialTestSeq σ s k n) =
      q * ((markedAgesOn Δ hΔ η).ages.map (markTestW σ k n)).sum := by
  rw [markedSum_eq_sum_of_support_subset_compact η hΔ
      (fun y hy _ ↦ by rw [compoundTestG_def, hVs0 y hy, zero_mul]),
    markedAgesOn_sum_map Δ hΔ η, Finset.mul_sum]
  refine Finset.sum_congr rfl fun y hy ↦ ?_
  rcases (Set.Finite.mem_toFinset _).mp hy with ⟨hyΔ, hne⟩
  have hyW₁ : y ∈ W₁ := by_contra fun hn ↦ hne (hzero y hyΔ hn)
  rw [show compoundTestG V.toSpatialTestSeq σ s k n y = fun α ↦ V s y * markTestW σ k n α from
    funext fun α ↦ compoundTestG_def _ _ _ _ _ _ _, Multiset.sum_map_mul_left, hVs1 y hyW₁]
private lemma markedSum_compoundTestG_eq_single_of_bump {s k n : ℕ+} {q : ℝ} {x : X}
    {W₁ W₂ : Set X} (hxW₁ : x ∈ W₁) (hW₁_sub : closure W₁ ⊆ W₂) (hW₂_cpt : IsCompact (closure W₂))
    (hVs1 : ∀ y ∈ W₁, V s y = q) (hVs0 : ∀ y ∉ W₂, V s y = 0)
    (η : MarkedConfig V σ) (hiso : ∀ y ∈ closure W₂, y ≠ x → η.marks y = ∅) :
    markedSum η (compoundTestG V.toSpatialTestSeq σ s k n) =
      q * ((η.marks x).ages.map (markTestW σ k n)).sum := by
  rw [markedSum_compoundTestG_eq_markedAgesOn hW₂_cpt
      (fun y hy ↦ hVs0 y fun h ↦ hy (subset_closure h)) hVs1 η
      (fun y hy hn ↦ hiso y hy fun h ↦ hn (h ▸ hxW₁)) k n,
    markedAgesOn_sum_map (closure W₂) hW₂_cpt η]
  by_cases hx0 : η.marks x = ∅
  · rw [hx0]; simp only [MarkSpace.ages_empty, Multiset.map_zero, Multiset.sum_zero, mul_zero]
    rw [Finset.sum_eq_zero fun y hy ↦ ?_, mul_zero]
    rcases (Set.Finite.mem_toFinset _).mp hy with ⟨hyc, hne⟩
    exact absurd (by_cases (fun h : y = x ↦ h ▸ hx0) (hiso y hyc)) hne
  · have hx_mem : x ∈ (η.locallyFinite hW₂_cpt).toFinset :=
      (Set.Finite.mem_toFinset _).mpr ⟨subset_closure (hW₁_sub (subset_closure hxW₁)), hx0⟩
    rw [Finset.sum_eq_single x (fun y hy hyx ↦ by
      simp [hiso y ((Set.Finite.mem_toFinset _).mp hy).1 hyx]) (fun h ↦ absurd hx_mem h)]
end DistDefs

section Metric
variable {X : Type*} [TopologicalSpace X] [T2Space X] [LocallyCompactSpace X]
/-- Metric space structure on `MarkedConfig V σ` over a locally compact Hausdorff space. -/
instance (V : SpatialTestFamily X) (σ : AgeExponentSeq) : MetricSpace (MarkedConfig V σ) where
  dist := markedConfigDist V σ
  dist_self γ := by simp [markedConfigDist_def, markedConfigDistPart_def]
  dist_comm γ γ' := by
    simp only [markedConfigDist_def, markedConfigDistPart_def]; congr 1 with p; rw [abs_sub_comm]
  dist_triangle a b c := by
    simp only [markedConfigDist_def]
    refine ((summable_markedConfigDist V σ a c).tsum_le_tsum (fun p ↦ ?_)
      ((summable_markedConfigDist V σ a b).add (summable_markedConfigDist V σ b c))).trans_eq
      ((summable_markedConfigDist V σ a b).tsum_add (summable_markedConfigDist V σ b c))
    have hfrac := div_one_add_le_add (abs_nonneg _) (abs_nonneg _) (abs_nonneg _)
      (show markedConfigDistPart V σ p.1 p.2.1 p.2.2 a c ≤
          markedConfigDistPart V σ p.1 p.2.1 p.2.2 a b +
            markedConfigDistPart V σ p.1 p.2.1 p.2.2 b c from abs_sub_le _ _ _)
    rw [← mul_add]; exact mul_le_mul_of_nonneg_left hfrac (by positivity)
  eq_of_dist_eq_zero {γ γ'} h := by
    have hsum_eq : ∀ s k n : ℕ+, markedSum γ (compoundTestG V.toSpatialTestSeq σ s k n) =
        markedSum γ' (compoundTestG V.toSpatialTestSeq σ s k n) := fun s k n ↦ by
      refine sub_eq_zero.mp (abs_eq_zero.mp ?_); by_contra hne
      have hp : 0 < markedConfigDistPart V σ s k n γ γ' :=
        lt_of_le_of_ne (abs_nonneg _) (Ne.symm hne)
      have hterm : 0 < κTerm V σ γ γ' (s, k, n) := by dsimp [κTerm]; positivity
      linarith [le_markedConfigDist_term s k n γ γ']
    refine MarkedConfig.ext (funext fun x ↦ MarkSpace.ext ?_)
    let S : Set X := ((groundConfig γ).pts ∪ (groundConfig γ').pts) \ {x}
    have hS_closed : IsClosed S := isClosed_of_locallyFinite fun K hK ↦
      (((groundConfig γ).locallyFinite hK).union ((groundConfig γ').locallyFinite hK)).subset
        fun _ ⟨⟨hy, _⟩, hyK⟩ ↦ hy.elim (fun h1 ↦ Or.inl ⟨h1, hyK⟩) (fun h2 ↦ Or.inr ⟨h2, hyK⟩)
    obtain ⟨s, q, W₁, W₂, hq_pos, _, _, _, hxW₁, hW₁_sub, hW₂_cpt, hW₂_sub, hVs1, hVs0⟩ :=
      V.exists_bump x hS_closed.isOpen_compl (fun ⟨_, h⟩ ↦ h rfl)
    refine eq_of_sum_markTestW_eq σ fun k n ↦ ?_
    have hmul := hsum_eq s k n
    rw [markedSum_compoundTestG_eq_single_of_bump hxW₁ hW₁_sub hW₂_cpt hVs1 hVs0 γ
        (fun y hy hyx ↦ by_contra fun hne ↦ hW₂_sub hy ⟨Or.inl hne, hyx⟩),
      markedSum_compoundTestG_eq_single_of_bump hxW₁ hW₁_sub hW₂_cpt hVs1 hVs0 γ'
        (fun y hy hyx ↦ by_contra fun hne ↦ hW₂_sub hy ⟨Or.inr hne, hyx⟩)] at hmul
    exact mul_left_cancel₀ hq_pos.ne' hmul
theorem markedConfig_dist_def (V : SpatialTestFamily X) (σ : AgeExponentSeq)
    (γ γ' : MarkedConfig V σ) : dist γ γ' = markedConfigDist V σ γ γ' := by rfl
theorem markedConfigDist_markedUnion_right {V : SpatialTestFamily X} {σ : AgeExponentSeq}
    (γ₁ γ₂ η : MarkedConfig V σ) : dist (markedUnion γ₁ η) (markedUnion γ₂ η) = dist γ₁ γ₂ := by
  simp only [markedConfig_dist_def, markedConfigDist_def, markedConfigDistPart_def]
  congr 1 with ⟨s, k, n⟩
  have hsupp : ∀ x ∉ tsupport (V s), ∀ α : ℝ≥0,
      compoundTestG V.toSpatialTestSeq σ s k n x α = 0 := fun x hx _ ↦ by
    rw [compoundTestG_def,
      show V s x = 0 from by_contra fun hne ↦ hx (subset_tsupport (V s) hne), zero_mul]
  rw [markedSum_markedUnion_of_support_subset_compact γ₁ η (V.hasCompactSupport_seq s) hsupp,
    markedSum_markedUnion_of_support_subset_compact γ₂ η (V.hasCompactSupport_seq s) hsupp,
    add_sub_add_right_eq_sub]
theorem markedConfigDist_markedUnion_left {V : SpatialTestFamily X} {σ : AgeExponentSeq}
    (η γ₁ γ₂ : MarkedConfig V σ) : dist (markedUnion η γ₁) (markedUnion η γ₂) = dist γ₁ γ₂ := by
  rw [markedUnion_comm η γ₁, markedUnion_comm η γ₂, markedConfigDist_markedUnion_right]
theorem continuous_markedUnion (V : SpatialTestFamily X) (σ : AgeExponentSeq) :
    Continuous fun p : MarkedConfig V σ × MarkedConfig V σ ↦ markedUnion p.1 p.2 := by
  rw [Metric.continuous_iff]; rintro ⟨γ₁, γ₂⟩ ε hε
  refine ⟨ε / 2, half_pos hε, fun ⟨η₁, η₂⟩ hdist ↦ ?_⟩
  have htri := dist_triangle (markedUnion η₁ η₂) (markedUnion γ₁ η₂) (markedUnion γ₁ γ₂)
  rw [markedConfigDist_markedUnion_right, markedConfigDist_markedUnion_left] at htri
  linarith [(le_max_left (dist η₁ γ₁) (dist η₂ γ₂)).trans_lt hdist,
    (le_max_right (dist η₁ γ₁) (dist η₂ γ₂)).trans_lt hdist]
theorem continuous_markedSingleton (V : SpatialTestFamily X) (σ : AgeExponentSeq) :
    Continuous fun p : X × ℝ≥0 ↦ markedSingleton V σ p.1 p.2 := by
  rw [continuous_iff_continuousAt]; rintro ⟨x, α⟩; rw [Metric.continuousAt_iff']; intro ε hε
  obtain ⟨G, hG_tail⟩ := exists_finset_tail_two_zpow_triple_lt (half_pos hε)
  have hcont_g : ∀ s k n : ℕ+,
      Continuous fun p : X × ℝ≥0 ↦ compoundTestG V.toSpatialTestSeq σ s k n p.1 p.2 :=
    fun s k n ↦ by
      simp_rw [compoundTestG_def]
      exact ((V.continuous_seq s).comp continuous_fst).mul
        (((isContAgeDiff_markTestW σ k n).continuous.comp continuous_ofNNReal_compactAge).comp
          continuous_snd)
  have hall : ∀ᶠ q in 𝓝 (x, α), ∀ p ∈ G,
      |compoundTestG V.toSpatialTestSeq σ p.1 p.2.1 p.2.2 q.1 q.2 -
        compoundTestG V.toSpatialTestSeq σ p.1 p.2.1 p.2.2 x α| < ε / 2 :=
    (eventually_all_finset G).mpr fun p _ ↦
      (Metric.tendsto_nhds.mp ((hcont_g p.1 p.2.1 p.2.2).continuousAt (x := (x, α))).tendsto)
        (ε / 2) (half_pos hε)
  filter_upwards [hall] with q hq; rw [markedConfig_dist_def]
  exact markedConfigDist_lt_of_finset hε hG_tail fun p hp ↦ by
    simpa [markedConfigDistPart_def] using (hq p hp).le
theorem continuous_markedInsert (V : SpatialTestFamily X) (σ : AgeExponentSeq) :
    Continuous fun p : (X × ℝ≥0) × MarkedConfig V σ ↦ markedInsert p.1.1 p.1.2 p.2 :=
  (continuous_markedUnion V σ).comp
    (continuous_snd.prodMk ((continuous_markedSingleton V σ).comp continuous_fst))
/-- Compact window approximation of `markedConfigDist` (Proposition 2.6). -/
theorem exists_compact_abs_markedConfigDist_window_sub_lt (V : SpatialTestFamily X)
    (σ : AgeExponentSeq) {ε : ℝ} (hε : 0 < ε) :
    ∃ Λ : Set X, IsCompact Λ ∧ ∀ γ γ' : MarkedConfig V σ,
      |dist γ γ' - dist (markedWindow Λ γ) (markedWindow Λ γ')| < ε := by
  obtain ⟨F, hF_tail⟩ := exists_finset_tail_two_zpow_lt hε
  let Λ : Set X := ⋃ s ∈ F, tsupport (V s)
  refine ⟨Λ, F.finite_toSet.isCompact_biUnion fun s _ ↦ V.hasCompactSupport_seq s, fun γ γ' ↦ ?_⟩
  let A : Set (ℕ+ × ℕ+ × ℕ+) := {p | p.1 ∈ F}
  have hsplit : ∀ η η' : MarkedConfig V σ,
      dist η η' = (∑' p : A, κTerm V σ η η' p.1) + (∑' p : (Aᶜ : Set _), κTerm V σ η η' p.1) :=
    fun η η' ↦ by
      rw [markedConfig_dist_def, markedConfigDist_def]
      exact ((summable_markedConfigDist V σ η η').tsum_subtype_add_tsum_subtype_compl A).symm
  have hhead : (∑' p : A, κTerm V σ (markedWindow Λ γ) (markedWindow Λ γ') p.1) =
      ∑' p : A, κTerm V σ γ γ' p.1 := by
    congr 1; ext ⟨⟨s, k, n⟩, hs⟩
    have hsupp : ∀ x ∉ Λ, ∀ α : ℝ≥0, compoundTestG V.toSpatialTestSeq σ s k n x α = 0 :=
      fun x hx _ ↦ by
        rw [compoundTestG_def, show V s x = 0 from by_contra fun hne ↦
          hx (mem_iUnion₂.mpr ⟨s, hs, subset_tsupport (V s) hne⟩), zero_mul]
    simp only [κTerm, markedConfigDistPart_def,
      markedSum_markedWindow_of_support_subset γ hsupp,
      markedSum_markedWindow_of_support_subset γ' hsupp]
  rw [hsplit γ γ', hsplit (markedWindow Λ γ) (markedWindow Λ γ'), hhead, add_sub_add_left_eq_sub]
  have hnn : ∀ η η', 0 ≤ ∑' p : {p : ℕ+ × ℕ+ × ℕ+ // p.1 ∉ F}, κTerm V σ η η' p.1 :=
    fun η η' ↦ tsum_nonneg fun p ↦ by
      have : 0 ≤ markedConfigDistPart V σ p.1.1 p.1.2.1 p.1.2.2 η η' := abs_nonneg _
      dsimp [κTerm]; positivity
  have hlt1 := (markedConfigDist_tail_le F γ γ').trans_lt hF_tail
  have hlt2 :=
    (markedConfigDist_tail_le F (markedWindow Λ γ) (markedWindow Λ γ')).trans_lt hF_tail
  change |∑' p : {p : ℕ+ × ℕ+ × ℕ+ // p.1 ∉ F}, κTerm V σ γ γ' p.1 -
    ∑' p : {p : ℕ+ × ℕ+ × ℕ+ // p.1 ∉ F},
      κTerm V σ (markedWindow Λ γ) (markedWindow Λ γ') p.1| < ε
  rw [abs_lt]; constructor <;> linarith [hnn γ γ', hnn (markedWindow Λ γ) (markedWindow Λ γ')]
theorem exists_compact_markedConfigDist_window_lt (V : SpatialTestFamily X) (σ : AgeExponentSeq)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ Λ : Set X, IsCompact Λ ∧ ∀ γ : MarkedConfig V σ, dist γ (markedWindow Λ γ) < ε := by
  obtain ⟨Λ, hΛ, hbound⟩ := exists_compact_abs_markedConfigDist_window_sub_lt V σ hε
  refine ⟨Λ, hΛ, fun γ ↦ ?_⟩
  have h := hbound γ (markedWindow Λ γ)
  rwa [markedWindow_idem, dist_self, sub_zero, abs_of_nonneg dist_nonneg] at h
/-- Repaired ground projection Lipschitz bound:
`dist (toMultiConfig γ) (toMultiConfig γ') ≤ 2 * dist γ γ'`. -/
theorem multiConfigDist_toMultiConfig_le {V : SpatialTestFamily X} {σ : AgeExponentSeq}
    (γ γ' : MarkedConfig V σ) : dist (toMultiConfig γ) (toMultiConfig γ') ≤ 2 * dist γ γ' := by
  rw [multiConfig_dist_def, multiConfigDist_def, markedConfig_dist_def, markedConfigDist_def]
  let dPart : ℕ+ → ℝ := fun s ↦ multiConfigDistPart V s (toMultiConfig γ) (toMultiConfig γ')
  have hk1_part : ∀ s n : ℕ+, markedConfigDistPart V σ s 1 n γ γ' = dPart s := fun s n ↦ by
    rw [markedConfigDistPart_def]; dsimp only [dPart]; rw [multiConfigDistPart_def]
    have hconv : ∀ η : MarkedConfig V σ,
        markedSum η (compoundTestG V.toSpatialTestSeq σ s 1 n) =
          multiSum (toMultiConfig η) (V s) := fun η ↦ by
      rw [← markedSum_const_age]; congr 1; ext x α; simp [compoundTestG_def]
    rw [hconv γ, hconv γ']
  let e : ℕ+ × ℕ+ → ℕ+ × ℕ+ × ℕ+ := fun ⟨s, n⟩ ↦ (s, 1, n)
  have he_inj : Function.Injective e := fun ⟨_, _⟩ ⟨_, _⟩ h ↦ by cases h; rfl
  let f : ℕ+ × ℕ+ → ℝ := fun ⟨s, n⟩ ↦ wt3 (s, 1, n) * (dPart s / (1 + dPart s))
  have hf_eq : ∀ q : ℕ+ × ℕ+, f q = κTerm V σ γ γ' (q.1, 1, q.2) := fun ⟨s, n⟩ ↦ by
    dsimp only [f, κTerm]; rw [hk1_part s n]
  have hf_sum : Summable f :=
    ((summable_markedConfigDist V σ γ γ').comp_injective he_inj).congr fun q ↦ (hf_eq q).symm
  have htsum_le := hf_sum.tsum_le_tsum_of_inj e he_inj (fun p _ ↦ by
      have : 0 ≤ markedConfigDistPart V σ p.1 p.2.1 p.2.2 γ γ' := abs_nonneg _; positivity)
    (fun q ↦ (hf_eq q).le) (summable_markedConfigDist V σ γ γ')
  have hterm : ∀ s n : ℕ+, f (s, n) =
      ((1 / 2 : ℝ) * ((2 : ℝ) ^ (-(s : ℕ) : ℤ) * (dPart s / (1 + dPart s)))) *
        (2 : ℝ) ^ (-(n : ℕ) : ℤ) := fun s n ↦ by
    dsimp only [f]; rw [zpow_neg_triple s 1 n]; norm_num; ring
  have hinner : ∀ s : ℕ+, Summable fun n : ℕ+ ↦ f (s, n) := fun s ↦
    (summable_two_zpow_neg_pnat.mul_left _).congr fun n ↦ (hterm s n).symm
  have htsum_eq : (∑' q : ℕ+ × ℕ+, f q) =
      (1 / 2 : ℝ) * ∑' s : ℕ+, (2 : ℝ) ^ (-(s : ℕ) : ℤ) * (dPart s / (1 + dPart s)) := by
    rw [hf_sum.tsum_prod' hinner, ← tsum_mul_left]; congr 1; ext s
    simp_rw [hterm, tsum_mul_left, tsum_two_zpow_neg_pnat, mul_one]
  linarith
theorem continuous_toMultiConfig (V : SpatialTestFamily X) (σ : AgeExponentSeq) :
    Continuous (toMultiConfig (V := V) (σ := σ)) := by
  rw [Metric.continuous_iff]; intro γ ε hε
  exact ⟨ε / 2, half_pos hε,
    fun γ' h ↦ (multiConfigDist_toMultiConfig_le γ' γ).trans_lt (by linarith)⟩
private lemma exists_lt_toMultiConfig_dist (V : SpatialTestFamily X) (σ : AgeExponentSeq)
    (x₀ : X) :
    ∃ γ γ' : MarkedConfig V σ, dist γ γ' < dist (toMultiConfig γ) (toMultiConfig γ') := by
  let γ : MarkedConfig V σ := markedSingleton V σ x₀ 1; let γ' : MarkedConfig V σ := ∅
  refine ⟨γ, γ', ?_⟩
  rw [markedConfig_dist_def, markedConfigDist_def, multiConfig_dist_def, multiConfigDist_def]
  let dPart : ℕ+ → ℝ := fun s ↦ multiConfigDistPart V s (toMultiConfig γ) (toMultiConfig γ')
  have heval1 : ∀ s k n : ℕ+, markedConfigDistPart V σ s k n γ γ' = V s x₀ * markTestW σ k n 1 :=
    fun s k n ↦ by
      rw [markedConfigDistPart_def, markedSum_empty, sub_zero]
      simp [γ, compoundTestG_def, abs_of_nonneg (mul_nonneg (V.seq_nonneg s x₀)
        (markTestW_pos σ k n 1).le)]
  have heval2 : ∀ s : ℕ+, dPart s = V s x₀ := fun s ↦ by
    dsimp only [dPart]
    rw [multiConfigDistPart_def, toMultiConfig_empty, multiSum_empty, sub_zero,
      ← markedSum_const_age]; simp [γ, abs_of_nonneg (V.seq_nonneg s x₀)]
  obtain ⟨s₀, c₀, hc₀_pos, hge₀⟩ := V.exists_ge_on_compact (isCompact_singleton (x := x₀))
  have hVs₀_pos : 0 < V s₀ x₀ := lt_of_lt_of_le hc₀_pos (hge₀ x₀ rfl)
  have hfrac_le : ∀ s k n : ℕ+,
      markedConfigDistPart V σ s k n γ γ' / (1 + markedConfigDistPart V σ s k n γ γ') ≤
        dPart s / (1 + dPart s) := fun s k n ↦ by
    rw [heval1 s k n, heval2 s]
    have ha : 0 ≤ V s x₀ * markTestW σ k n 1 :=
      mul_nonneg (V.seq_nonneg s x₀) (markTestW_pos σ k n 1).le
    have hb : 0 ≤ V s x₀ := V.seq_nonneg s x₀
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    linarith [mul_le_of_le_one_right hb (markTestW_le_one σ k n 1)]
  have hfrac_lt :
      markedConfigDistPart V σ s₀ 2 1 γ γ' / (1 + markedConfigDistPart V σ s₀ 2 1 γ γ') <
        dPart s₀ / (1 + dPart s₀) := by
    rw [heval1 s₀ 2 1, heval2 s₀]
    have ha : 0 ≤ V s₀ x₀ * markTestW σ 2 1 1 :=
      mul_nonneg (V.seq_nonneg s₀ x₀) (markTestW_pos σ 2 1 1).le
    have hw_lt : markTestW σ 2 1 1 < 1 := by
      rw [markTestW_def, Real.exp_lt_one_iff]
      have hσ2 : (0 : ℝ) < σ 2 := σ.seq_one ▸ σ.strictMono (by decide : (1 : ℕ+) < 2)
      nlinarith [markTestU_pos_of_pos (n := 1) (α := 1) zero_lt_one]
    rw [div_lt_div_iff₀ (by positivity) (by positivity)]
    linarith [mul_lt_of_lt_one_right hVs₀_pos hw_lt]
  let rhsTerm : ℕ+ × ℕ+ × ℕ+ → ℝ := fun p ↦ wt3 p * (dPart p.1 / (1 + dPart p.1))
  have hrhs_sum : Summable rhsTerm :=
    Summable.of_nonneg_of_le (fun p ↦ by
      have : 0 ≤ dPart p.1 := by dsimp [dPart]; rw [multiConfigDistPart_def]; exact abs_nonneg _
      dsimp [rhsTerm]; positivity) (fun p ↦ by
      have : 0 ≤ dPart p.1 := by dsimp [dPart]; rw [multiConfigDistPart_def]; exact abs_nonneg _
      exact mul_le_of_le_one_right (by positivity)
        (div_le_one_of_le₀ (by linarith) (by positivity)))
      summable_two_zpow_neg_triple
  refine (Summable.tsum_lt_tsum (i := (s₀, 2, 1))
    (fun p ↦ mul_le_mul_of_nonneg_left (hfrac_le p.1 p.2.1 p.2.2) (by positivity))
    (mul_lt_mul_of_pos_left hfrac_lt (by positivity))
    (summable_markedConfigDist V σ γ γ') hrhs_sum).trans_eq ?_
  have hinner : ∀ s : ℕ+, Summable fun q : ℕ+ × ℕ+ ↦ rhsTerm (s, q) := fun s ↦
    ((summable_two_zpow_neg_slice s).mul_right (dPart s / (1 + dPart s))).congr fun ⟨_, _⟩ ↦ rfl
  rw [hrhs_sum.tsum_prod' hinner]; congr 1; ext s
  dsimp only [rhsTerm]; rw [tsum_mul_right, tsum_two_zpow_neg_slice]
theorem markedConfigSliceDist_le (V : SpatialTestFamily X) (σ : AgeExponentSeq) (s : ℕ+)
    (γ γ' : MarkedConfig V σ) : markedConfigSliceDist V σ s γ γ' ≤ dist γ γ' := by
  rw [markedConfigSliceDist_def, markedConfig_dist_def, markedConfigDist_def]
  exact (summable_markedConfigSliceDist s γ γ').tsum_le_tsum_of_inj
    (fun q : ℕ+ × ℕ+ ↦ (s, q)) (fun _ _ h ↦ by cases h; rfl)
    (fun p _ ↦ by
      have : 0 ≤ markedConfigDistPart V σ p.1 p.2.1 p.2.2 γ γ' := abs_nonneg _; positivity)
    (fun _ ↦ le_rfl) (summable_markedConfigDist V σ γ γ')
private lemma exists_pairwise_disjoint_isolating_compact (F : Finset X) :
    ∃ Δ : X → Set X, (∀ x ∈ F, IsCompact (Δ x)) ∧ (∀ x ∈ F, x ∈ interior (Δ x)) ∧
      (F : Set X).PairwiseDisjoint Δ := by
  classical
  have hsep : ∀ x y : X, ∃ P : Set X × Set X,
      x ≠ y → IsOpen P.1 ∧ IsOpen P.2 ∧ x ∈ P.1 ∧ y ∈ P.2 ∧ Disjoint P.1 P.2 := fun x y ↦ by
    by_cases hxy : x ≠ y
    · obtain ⟨U, V, hU, hV, hxU, hyV, hdisj⟩ := t2_separation hxy
      exact ⟨(U, V), fun _ ↦ ⟨hU, hV, hxU, hyV, hdisj⟩⟩
    · exact ⟨(∅, ∅), fun h ↦ absurd h hxy⟩
  choose P hP using hsep
  let O : X → Set X := fun x ↦ (⋂ y ∈ F.erase x, (P x y).1) ∩ (⋂ y ∈ F.erase x, (P y x).2)
  have hO_open : ∀ x ∈ F, IsOpen (O x) := fun x _ ↦
    ((F.erase x).finite_toSet.isOpen_biInter fun y hy ↦
      (hP x y (Finset.ne_of_mem_erase hy).symm).1).inter
    ((F.erase x).finite_toSet.isOpen_biInter fun y hy ↦
      (hP y x (Finset.ne_of_mem_erase hy)).2.1)
  have hO_mem : ∀ x ∈ F, x ∈ O x := fun x _ ↦
    ⟨mem_iInter₂.mpr fun y hy ↦ (hP x y (Finset.ne_of_mem_erase hy).symm).2.2.1,
      mem_iInter₂.mpr fun y hy ↦ (hP y x (Finset.ne_of_mem_erase hy)).2.2.2.1⟩
  have hO_disj : (F : Set X).PairwiseDisjoint O := fun x hx y hy hxy ↦
    (hP x y hxy).2.2.2.2.mono
      (inter_subset_left.trans (biInter_subset_of_mem (Finset.mem_erase.mpr ⟨hxy.symm, hy⟩)))
      (inter_subset_right.trans (biInter_subset_of_mem (Finset.mem_erase.mpr ⟨hxy, hx⟩)))
  have hcomp : ∀ x : X, ∃ K : Set X, x ∈ F → IsCompact K ∧ x ∈ interior K ∧ K ⊆ O x := fun x ↦ by
    by_cases hx : x ∈ F
    · obtain ⟨K, hK, hxK, hKO⟩ := exists_compact_subset (hO_open x hx) (hO_mem x hx)
      exact ⟨K, fun _ ↦ ⟨hK, hxK, hKO⟩⟩
    · exact ⟨∅, fun h ↦ absurd h hx⟩
  choose Δ hΔ using hcomp
  exact ⟨Δ, fun x hx ↦ (hΔ x hx).1, fun x hx ↦ (hΔ x hx).2.1,
    fun x hx y hy hxy ↦ (hO_disj hx hy hxy).mono (hΔ x hx).2.2 (hΔ y hy).2.2⟩
end Metric

/-- Counterexample to the constant-`1` inequality in `(\ref{uM13})` on `X = ℝ`. -/
theorem exists_not_multiConfigDist_toMultiConfig_le_markedConfigDist_real :
    ∃ γ γ' : MarkedConfig (canonicalSpatialTestFamily ℝ) canonicalAgeExponentSeq,
      dist γ γ' < dist (toMultiConfig γ) (toMultiConfig γ') :=
  exists_lt_toMultiConfig_dist (canonicalSpatialTestFamily ℝ) canonicalAgeExponentSeq 0

/-! ### Completeness, Polish structure, and `markedSum` regularity -/

private lemma multiset_exists_list {α : Type*} (s : Multiset α) :
    ∃ l : List α, Multiset.ofList l = s := by
  induction s using Multiset.induction_on with
  | empty => exact ⟨[], rfl⟩
  | cons a t ih =>
    rcases ih with ⟨l, rfl⟩
    exact ⟨a :: l, show Multiset.ofList (a :: l) = a ::ₘ Multiset.ofList l from rfl⟩

private lemma continuous_sum_map_compactAge (σ : AgeExponentSeq) (w : C(CompactAge, ℝ)) :
    Continuous fun b : MarkSpace σ ↦
      (b.ages.map (fun α ↦ w (CompactAge.ofNNReal α))).sum := by
  rw [continuous_iff_seqContinuous]; intro u b hu
  refine tendsto_of_subseq_tendsto fun ns hns ↦ ?_
  have hsub : Tendsto (fun j ↦ u (ns j)) atTop (𝓝 b) := hu.comp hns
  obtain ⟨N, hN⟩ := eventually_atTop.mp ((Metric.tendsto_nhds.mp hsub) (1 / 8) (by norm_num))
  let m : ℕ := b.ages.card
  have hcard : ∀ r : ℕ, (u (ns (r + N))).ages.card = m := fun r ↦ by
    by_contra hne
    linarith [hN (r + N) (Nat.le_add_left N r),
      markSpace_dist_ge_of_card_ne (a := u (ns (r + N))) (a' := b) hne]
  have hrep : ∀ r : ℕ, ∃ f : Fin m → CompactAge,
      (u (ns (r + N))).ages = Multiset.ofList (List.ofFn fun i ↦ (f i).toNNReal) := fun r ↦ by
    obtain ⟨l, hl⟩ := multiset_exists_list (u (ns (r + N))).ages
    have hlen : l.length = m := by
      have := congrArg Multiset.card hl; simpa using this.trans (hcard r)
    refine ⟨fun i ↦ CompactAge.ofNNReal (l.get (i.cast hlen.symm)), ?_⟩
    rw [← hl]; exact congrArg Multiset.ofList
      (List.ext_getElem (by simp [hlen]) fun i _ _ ↦ by simp).symm
  choose f hf using hrep
  obtain ⟨f_lim, _, φ, hφ_mono, hφ_lim⟩ :=
    (isCompact_univ : IsCompact (univ : Set (Fin m → CompactAge))).isSeqCompact
      (fun r ↦ mem_univ (f r))
  refine ⟨fun j ↦ φ j + N, ?_⟩
  let c_lim : Multiset ℝ≥0 := Multiset.ofList (List.ofFn fun i : Fin m ↦ (f_lim i).toNNReal)
  have hc_eq : c_lim = b.ages := eq_of_sum_markTestW_eq σ fun k n ↦ by
    have h1 : Tendsto (fun j ↦ ((u (ns (φ j + N))).ages.map (markTestW σ k n)).sum)
        atTop (𝓝 ((c_lim.map (markTestW σ k n)).sum)) := by
      rw [show (fun j ↦ ((u (ns (φ j + N))).ages.map (markTestW σ k n)).sum) =
          fun j ↦ ∑ i : Fin m, markTestW σ k n (f (φ j) i).toNNReal from
          funext fun j ↦ by rw [hf (φ j)]; simp [List.map_ofFn, List.sum_ofFn],
        show (c_lim.map (markTestW σ k n)).sum = ∑ i : Fin m, markTestW σ k n (f_lim i).toNNReal
          by simp [c_lim, List.map_ofFn, List.sum_ofFn]]
      exact tendsto_finsetSum Finset.univ fun i _ ↦
        (((isContAgeDiff_markTestW σ k n).continuous.tendsto (f_lim i)).comp
          ((tendsto_pi_nhds.mp hφ_lim) i))
    have h2 : Tendsto (fun j ↦ ((u (ns (φ j + N))).ages.map (markTestW σ k n)).sum)
        atTop (𝓝 ((b.ages.map (markTestW σ k n)).sum)) := by
      have hu_sub := hsub.comp (hφ_mono.add_const N).tendsto_atTop
      rw [Metric.tendsto_nhds]; intro ε hε
      let r₀ : ℝ := (2 : ℝ) ^ (-(k + n : ℕ) : ℤ) * (ε / (1 + ε))
      filter_upwards [(Metric.tendsto_nhds.mp hu_sub) r₀ (by dsimp [r₀]; positivity)] with j hj
      rw [Real.dist_eq, ← markDistPart_def]
      let uj := u (ns (φ j + N))
      have hle : (2 : ℝ) ^ (-(k + n : ℕ) : ℤ) *
          (markDistPart σ k n uj b / (1 + markDistPart σ k n uj b)) ≤ dist uj b := by
        rw [markSpace_dist_def, markDist_def]
        exact (summable_markDist σ uj b).le_tsum (k, n) fun p _ ↦ by
          have : 0 ≤ markDistPart σ p.1 p.2 uj b := by rw [markDistPart_def]; exact abs_nonneg _
          positivity
      have hlt := lt_of_mul_lt_mul_left (lt_of_le_of_lt hle hj) (by positivity)
      have hd : 0 ≤ markDistPart σ k n uj b := by rw [markDistPart_def]; exact abs_nonneg _
      rw [div_lt_div_iff₀ (by positivity) (by positivity)] at hlt; linarith
    exact tendsto_nhds_unique h1 h2
  dsimp only [comp_def]
  rw [show (fun j ↦ ((u (ns (φ j + N))).ages.map (fun α ↦ w (CompactAge.ofNNReal α))).sum) =
      fun j ↦ ∑ i : Fin m, w (f (φ j) i) from
      funext fun j ↦ by rw [hf (φ j)]; simp [List.map_ofFn, List.sum_ofFn],
    show (b.ages.map (fun α ↦ w (CompactAge.ofNNReal α))).sum = ∑ i : Fin m, w (f_lim i) by
      rw [← hc_eq]; simp [c_lim, List.map_ofFn, List.sum_ofFn]]
  exact tendsto_finsetSum Finset.univ fun i _ ↦
    (w.continuous.tendsto (f_lim i)).comp ((tendsto_pi_nhds.mp hφ_lim) i)

private lemma tendsto_multiset_sum_map {α : Type*} (c : Multiset α) {f : ℕ → α → ℝ} {g : α → ℝ}
    (h : ∀ a ∈ c, Tendsto (fun n ↦ f n a) atTop (𝓝 (g a))) :
    Tendsto (fun n ↦ (c.map (f n)).sum) atTop (𝓝 ((c.map g).sum)) := by
  induction c using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    simp only [Multiset.map_cons, Multiset.sum_cons]
    exact (h a (Multiset.mem_cons_self a s)).add (ih fun b hb ↦ h b (Multiset.mem_cons_of_mem hb))

private lemma finset_sum_multiset_sum_map {ι α : Type*} (s : Finset ι) (c : Multiset α)
    (f : ι → α → ℝ) : ∑ i ∈ s, (c.map (f i)).sum = (c.map fun a ↦ ∑ i ∈ s, f i a).sum := by
  induction c using Multiset.induction_on with
  | empty => simp
  | cons a t ih => simp [Multiset.map_cons, Multiset.sum_cons, Finset.sum_add_distrib, ih]

section Polish
variable {X : Type*} [TopologicalSpace X] [PolishSpace X] [LocallyCompactSpace X]
variable {V : SpatialTestFamily X} {σ : AgeExponentSeq}

private lemma cauchySeq_markedAgesOn_of_isolating {u : ℕ → MarkedConfig V σ} (hu : CauchySeq u)
    {γ₀ : MultiConfig V} (hγ₀ : Tendsto (fun m ↦ toMultiConfig (u m)) atTop (𝓝 γ₀))
    {x : X} {Δ : Set X} (hΔ : IsCompact Δ) (hx : x ∈ interior Δ)
    (hiso : ∀ y ∈ Δ, y ≠ x → γ₀.mult y = 0) :
    CauchySeq (fun m ↦ markedAgesOn Δ hΔ (u m)) := by
  obtain ⟨s, q, W₁, _, hq_pos, hq_lt, hW₁, _, hxW₁, _, _, hW₂_sub, hVs1, hVs0⟩ :=
    V.exists_bump x isOpen_interior hx
  have hev_bd := eventually_mult_eq_zero_on_compact (hΔ.diff hW₁)
    (fun y ⟨hyΔ, hyW₁⟩ ↦ hiso y hyΔ fun hyx ↦ hyW₁ (hyx ▸ hxW₁)) hγ₀
  rw [Metric.cauchySeq_iff]; intro ε hε
  obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp hev_bd
  let δ : ℝ := ε * (q : ℝ) / (2 : ℝ) ^ (s : ℕ)
  obtain ⟨N₂, hN₂⟩ := Metric.cauchySeq_iff.mp hu δ (by dsimp [δ]; positivity)
  refine ⟨max N₁ N₂, fun m hm l hl ↦ ?_⟩
  have heval_u : ∀ r ≥ N₁, ∀ k n : ℕ+,
      markedSum (u r) (compoundTestG V.toSpatialTestSeq σ s k n) =
        (q : ℝ) * ((markedAgesOn Δ hΔ (u r)).ages.map (markTestW σ k n)).sum := fun r hr k n ↦
    markedSum_compoundTestG_eq_markedAgesOn hΔ
      (fun y hy ↦ hVs0 y fun h ↦ hy (interior_subset (hW₂_sub (subset_closure h)))) hVs1 (u r)
      (fun y hyΔ hn ↦ MarkSpace.ages_eq_zero_iff.mp
        (Multiset.card_eq_zero.mp (hN₁ r hr y ⟨hyΔ, hn⟩))) k n
  have hpart : ∀ k n : ℕ+, markedConfigDistPart V σ s k n (u m) (u l) =
      (q : ℝ) * markDistPart σ k n (markedAgesOn Δ hΔ (u m)) (markedAgesOn Δ hΔ (u l)) :=
    fun k n ↦ by
      rw [markedConfigDistPart_def, markDistPart_def, heval_u m (le_trans (le_max_left _ _) hm),
        heval_u l (le_trans (le_max_left _ _) hl), ← mul_sub, abs_mul, abs_of_pos hq_pos]
  calc dist (markedAgesOn Δ hΔ (u m)) (markedAgesOn Δ hΔ (u l))
      ≤ ((2 : ℝ) ^ (s : ℕ) / (q : ℝ)) * markedConfigSliceDist V σ s (u m) (u l) :=
        markDist_le_scale_sliceDist hq_pos hq_lt.le hpart
    _ ≤ ((2 : ℝ) ^ (s : ℕ) / (q : ℝ)) * dist (u m) (u l) :=
        mul_le_mul_of_nonneg_left (markedConfigSliceDist_le V σ s (u m) (u l)) (by positivity)
    _ < ((2 : ℝ) ^ (s : ℕ) / (q : ℝ)) * δ := mul_lt_mul_of_pos_left
        (hN₂ m (le_trans (le_max_right _ _) hm) l (le_trans (le_max_right _ _) hl))
        (by positivity)
    _ = ε := by dsimp [δ]; field_simp

private lemma isClosed_multiGround_sdiff {γ₀ : MultiConfig V} (x : X) :
    IsClosed ((multiGround γ₀).pts \ {x}) :=
  isClosed_of_locallyFinite fun _ hK ↦
    ((multiGround γ₀).locallyFinite hK).subset fun _ ⟨⟨hy, _⟩, hyK⟩ ↦ ⟨hy, hyK⟩

private lemma tendsto_markedSum_of_local_marks {u : ℕ → MarkedConfig V σ} {γ : MarkedConfig V σ}
    (hγ₀ : Tendsto (fun m ↦ toMultiConfig (u m)) atTop (𝓝 (toMultiConfig γ)))
    (hlocal : ∀ (x : X) {Δ : Set X} (hΔ : IsCompact Δ),
      x ∈ interior Δ → (∀ y ∈ Δ, y ≠ x → (toMultiConfig γ).mult y = 0) →
      Tendsto (fun m ↦ markedAgesOn Δ hΔ (u m)) atTop (𝓝 (γ.marks x)))
    {g : X → ℝ≥0 → ℝ} (hg_cont : Continuous fun p : X × CompactAge ↦ g p.1 p.2.toNNReal)
    {K : Set X} (hK : IsCompact K) (hg_supp : ∀ x ∉ K, ∀ α, g x α = 0) :
    Tendsto (fun m ↦ markedSum (u m) g) atTop (𝓝 (markedSum γ g)) := by
  classical
  let curG : C(X, C(CompactAge, ℝ)) := ContinuousMap.curry ⟨fun p ↦ g p.1 p.2.toNNReal, hg_cont⟩
  rw [Metric.tendsto_atTop]; intro δ hδ
  let J : Finset X := ((toMultiConfig γ).locallyFinite hK).toFinset
  let M_tot : ℕ := ∑ x ∈ J, (toMultiConfig γ).mult x
  let η : ℝ := δ / (2 * (M_tot + 1)); have hη_pos : 0 < η := by dsimp [η]; positivity
  obtain ⟨Δ_base, _, hΔb_int, hΔb_disj⟩ := exists_pairwise_disjoint_isolating_compact J
  have hex_Δ : ∀ x : X, ∃ D : Set X, IsCompact D ∧ (x ∈ J → x ∈ interior D ∧ D ⊆ Δ_base x ∧
      (∀ y ∈ D, y ≠ x → (toMultiConfig γ).mult y = 0) ∧
      (∀ y ∈ D, ∀ α : ℝ≥0, |g y α - g x α| < η)) := fun x ↦ by
    by_cases hx : x ∈ J
    · let U_x := interior (Δ_base x) ∩ ((multiGround (toMultiConfig γ)).pts \ {x})ᶜ ∩
          curG ⁻¹' ball (curG x) η
      have hUx_open : IsOpen U_x := (isOpen_interior.inter
        (isClosed_multiGround_sdiff (γ₀ := toMultiConfig γ) x).isOpen_compl).inter
        (isOpen_ball.preimage curG.continuous)
      obtain ⟨D, hD_cpt, hxD_int, hD_sub⟩ := exists_compact_subset hUx_open
        ⟨⟨hΔb_int x hx, fun ⟨_, h⟩ ↦ h rfl⟩, mem_ball_self hη_pos⟩
      refine ⟨D, hD_cpt, fun _ ↦ ⟨hxD_int,
        hD_sub.trans (inter_subset_left.trans (inter_subset_left.trans interior_subset)),
        fun y hyD hyx ↦ by_contra fun hm ↦
          (hD_sub hyD).1.2 ⟨(mem_multiGround_pts _ y).mpr hm, hyx⟩, fun y hyD α ↦ ?_⟩⟩
      simpa [curG, Real.dist_eq] using (ContinuousMap.dist_apply_le_dist
        (f := curG y) (g := curG x) (CompactAge.ofNNReal α)).trans_lt (mem_ball.mp (hD_sub hyD).2)
    · exact ⟨∅, isCompact_empty, fun h ↦ absurd h hx⟩
  choose Δ hΔ_cpt hΔ_spec using hex_Δ
  let U : Set X := ⋃ x ∈ J, interior (Δ x)
  have hev_R := eventually_mult_eq_zero_on_compact
    (hK.diff (isOpen_biUnion fun _ _ ↦ isOpen_interior))
    (fun y (⟨hyK, hyU⟩ : y ∈ K \ U) ↦ by_contra fun hne ↦
      hyU (mem_iUnion₂.mpr ⟨y, (Set.Finite.mem_toFinset _).mpr ⟨hyK, hne⟩,
        (hΔ_spec y ((Set.Finite.mem_toFinset _).mpr ⟨hyK, hne⟩)).1⟩)) hγ₀
  have hev_card : ∀ᶠ m in atTop, ∀ x ∈ J,
      multiCardOn (Δ x) (hΔ_cpt x) (toMultiConfig (u m)) = (toMultiConfig γ).mult x :=
    (eventually_all_finset J).mpr fun x hx ↦
      eventually_multiCardOn_eq_of_isolating (hΔ_cpt x) (hΔ_spec x hx).1 (hΔ_spec x hx).2.2.1 hγ₀
  let η₂ : ℝ := δ / (2 * (J.card + 1)); have hη₂_pos : 0 < η₂ := by dsimp [η₂]; positivity
  have hev_g : ∀ᶠ m in atTop, ∀ x ∈ J,
      |((markedAgesOn (Δ x) (hΔ_cpt x) (u m)).ages.map (g x)).sum -
        ((γ.marks x).ages.map (g x)).sum| < η₂ :=
    (eventually_all_finset J).mpr fun x hx ↦ by
      have hlim_gx := ((continuous_sum_map_compactAge σ (curG x)).tendsto (γ.marks x)).comp
        (hlocal x (hΔ_cpt x) (hΔ_spec x hx).1 (hΔ_spec x hx).2.2.1)
      filter_upwards [(Metric.tendsto_nhds.mp hlim_gx) η₂ hη₂_pos] with m hm
      simpa [curG, Real.dist_eq] using hm
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hev_R.and (hev_card.and hev_g))
  refine ⟨N, fun m hm ↦ ?_⟩; rcases hN m hm with ⟨hmR, hm_card, hm_g⟩; rw [Real.dist_eq]
  have hγ_sum : markedSum γ g = ∑ x ∈ J, ((γ.marks x).ages.map (g x)).sum := by
    rw [markedSum_eq_sum_of_support_subset_compact γ hK hg_supp,
      show (γ.locallyFinite hK).toFinset = J by ext x; simp [J, toMultiConfig_mult]]
  let part : X → Finset X := fun x ↦ ((u m).locallyFinite (hΔ_cpt x)).toFinset
  have hUm_split : markedSum (u m) g =
      ∑ x ∈ J, ∑ y ∈ part x, (((u m).marks y).ages.map (g y)).sum := by
    rw [markedSum_eq_sum_of_support_subset_compact (u m) hK hg_supp]
    have hdisj_part : Set.PairwiseDisjoint (J : Set X) part := fun x hx y hy hxy ↦
      Finset.disjoint_left.mpr fun z hzx hzy ↦ disjoint_left.mp (hΔb_disj hx hy hxy)
        ((hΔ_spec x (Finset.mem_coe.mp hx)).2.1 ((Set.Finite.mem_toFinset _).mp hzx).1)
        ((hΔ_spec y (Finset.mem_coe.mp hy)).2.1 ((Set.Finite.mem_toFinset _).mp hzy).1)
    rw [← Finset.sum_biUnion hdisj_part]
    have hT_sub : ((u m).locallyFinite hK).toFinset ⊆ J.biUnion part := fun y hy ↦ by
      rcases (Set.Finite.mem_toFinset _).mp hy with ⟨hyK, hne⟩
      rcases mem_iUnion₂.mp (by_contra fun hn ↦ hne (MarkSpace.ages_eq_zero_iff.mp
        (Multiset.card_eq_zero.mp (hmR y ⟨hyK, hn⟩)))) with ⟨x, hxJ, hy_int⟩
      exact Finset.mem_biUnion.mpr
        ⟨x, hxJ, (Set.Finite.mem_toFinset _).mpr ⟨interior_subset hy_int, hne⟩⟩
    rw [← Finset.sum_subset hT_sub]; intro y hyB hyT
    rcases Finset.mem_biUnion.mp hyB with ⟨_, _, hyx⟩
    simp [hg_supp y fun hK' ↦
      hyT ((Set.Finite.mem_toFinset _).mpr ⟨hK', ((Set.Finite.mem_toFinset _).mp hyx).2⟩)]
  let mid : ℝ := ∑ x ∈ J, ((markedAgesOn (Δ x) (hΔ_cpt x) (u m)).ages.map (g x)).sum
  have hdiff1 : |markedSum (u m) g - mid| < δ / 2 := by
    rw [hUm_split]; dsimp only [mid]; rw [← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans_lt ?_
    calc ∑ x ∈ J, |(∑ y ∈ part x, (((u m).marks y).ages.map (g y)).sum) -
            ((markedAgesOn (Δ x) (hΔ_cpt x) (u m)).ages.map (g x)).sum|
        ≤ ∑ x ∈ J, ((toMultiConfig γ).mult x : ℝ) * η := Finset.sum_le_sum fun x hx ↦ by
          rw [markedAgesOn_sum_map, ← Finset.sum_sub_distrib]
          refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
          have hterm_le : ∀ y ∈ part x,
              |(((u m).marks y).ages.map (g y)).sum - (((u m).marks y).ages.map (g x)).sum| ≤
                η * (((u m).marks y).ages.card : ℝ) := fun y hy ↦ by
            have hyΔ := ((Set.Finite.mem_toFinset _).mp hy).1
            rw [← Multiset.sum_map_sub]; refine Multiset.abs_sum_le_sum_abs.trans ?_
            rw [Multiset.map_map]
            exact (Multiset.sum_le_card_nsmul _ η fun _ hr ↦ by
              rcases Multiset.mem_map.mp hr with ⟨α, _, rfl⟩
              exact ((hΔ_spec x hx).2.2.2 y hyΔ α).le).trans_eq (by simp [mul_comm])
          calc ∑ y ∈ part x,
                |(((u m).marks y).ages.map (g y)).sum - (((u m).marks y).ages.map (g x)).sum|
              ≤ ∑ y ∈ part x, η * (((u m).marks y).ages.card : ℝ) := Finset.sum_le_sum hterm_le
            _ = ((toMultiConfig γ).mult x : ℝ) * η := by
                rw [← Finset.mul_sum, mul_comm,
                  show part x = ((toMultiConfig (u m)).locallyFinite (hΔ_cpt x)).toFinset by
                    ext y; simp [part, toMultiConfig_mult], ← Nat.cast_sum]
                exact congrArg (fun t : ℕ ↦ (t : ℝ) * η)
                  (by simpa [multiCardOn_def] using hm_card x hx)
      _ = (M_tot : ℝ) * η := by rw [← Finset.sum_mul, ← Nat.cast_sum]
      _ < ((M_tot : ℝ) + 1) * η := mul_lt_mul_of_pos_right (by linarith) hη_pos
      _ = δ / 2 := by dsimp [η]; field_simp
  have hdiff2 : |mid - markedSum γ g| < δ / 2 := by
    rw [hγ_sum]; dsimp only [mid]; rw [← Finset.sum_sub_distrib]
    calc |∑ x ∈ J, (((markedAgesOn (Δ x) (hΔ_cpt x) (u m)).ages.map (g x)).sum -
            ((γ.marks x).ages.map (g x)).sum)|
        ≤ ∑ x ∈ J, |((markedAgesOn (Δ x) (hΔ_cpt x) (u m)).ages.map (g x)).sum -
            ((γ.marks x).ages.map (g x)).sum| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ (J.card : ℝ) * η₂ := by simpa using Finset.sum_le_sum fun x hx ↦ (hm_g x hx).le
      _ < ((J.card : ℝ) + 1) * η₂ := mul_lt_mul_of_pos_right (by linarith) hη₂_pos
      _ = δ / 2 := by dsimp [η₂]; field_simp
  linarith [abs_sub_le (markedSum (u m) g) mid (markedSum γ g)]

/-- Proposition 2.7: `MarkedConfig V σ` is a complete metric space. -/
instance (V : SpatialTestFamily X) (σ : AgeExponentSeq) : CompleteSpace (MarkedConfig V σ) := by
  classical
  refine Metric.complete_of_cauchySeq_tendsto fun u hu ↦ ?_
  have hu_multi : CauchySeq (fun m ↦ toMultiConfig (u m)) := by
    rw [Metric.cauchySeq_iff]; intro ε hε
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hu (ε / 2) (half_pos hε)
    exact ⟨N, fun m hm l hl ↦ (multiConfigDist_toMultiConfig_le (u m) (u l)).trans_lt
      (by linarith [hN m hm l hl])⟩
  obtain ⟨γ₀, hγ₀⟩ := cauchySeq_tendsto_of_complete hu_multi
  have hex_iso : ∀ x : X, ∃ Δ : Set X,
      IsCompact Δ ∧ x ∈ interior Δ ∧ ∀ y ∈ Δ, y ≠ x → γ₀.mult y = 0 := fun x ↦ by
    obtain ⟨Δ, hΔ, hx_int, hΔ_sub⟩ := exists_compact_subset
      (isClosed_multiGround_sdiff (γ₀ := γ₀) x).isOpen_compl (fun ⟨_, h⟩ ↦ h rfl)
    exact ⟨Δ, hΔ, hx_int, fun y hyΔ hyx ↦
      by_contra fun hm ↦ hΔ_sub hyΔ ⟨(mem_multiGround_pts _ y).mpr hm, hyx⟩⟩
  choose Δ₀ hΔ₀_cpt hΔ₀_int hΔ₀_iso using hex_iso
  have hlim_x : ∀ x : X, ∃ a : MarkSpace σ,
      Tendsto (fun m ↦ markedAgesOn (Δ₀ x) (hΔ₀_cpt x) (u m)) atTop (𝓝 a) := fun x ↦
    cauchySeq_tendsto_of_complete
      (cauchySeq_markedAgesOn_of_isolating hu hγ₀ (hΔ₀_cpt x) (hΔ₀_int x) (hΔ₀_iso x))
  choose a_lim ha_lim using hlim_x
  have ha_card : ∀ x : X, (a_lim x).ages.card = γ₀.mult x := fun x ↦ by
    obtain ⟨m, hm_c, hm_d⟩ := ((eventually_multiCardOn_eq_of_isolating (hΔ₀_cpt x) (hΔ₀_int x)
      (hΔ₀_iso x) hγ₀).and ((Metric.tendsto_nhds.mp (ha_lim x)) (1 / 8) (by norm_num))).exists
    by_contra hne
    have hmc : (markedAgesOn (Δ₀ x) (hΔ₀_cpt x) (u m)).ages.card = γ₀.mult x :=
      (markedAgesOn_card _ _ _).trans hm_c
    linarith [markSpace_dist_ge_of_card_ne (a := markedAgesOn (Δ₀ x) (hΔ₀_cpt x) (u m))
      (a' := a_lim x) (hmc ▸ Ne.symm hne)]
  let γ : MarkedConfig V σ :=
    { marks := a_lim
      locallyFinite := fun K hK ↦ (γ₀.locallyFinite hK).subset fun x ⟨hxK, hne⟩ ↦
        ⟨hxK, fun h0 ↦ hne (MarkSpace.ages_eq_zero_iff.mp (Multiset.card_eq_zero.mp
          ((ha_card x).trans h0)))⟩ }
  have hγ_multi : toMultiConfig γ = γ₀ := by ext x; exact ha_card x
  have hlocal : ∀ (x : X) {Δ : Set X} (hΔ : IsCompact Δ),
      x ∈ interior Δ → (∀ y ∈ Δ, y ≠ x → (toMultiConfig γ).mult y = 0) →
      Tendsto (fun m ↦ markedAgesOn Δ hΔ (u m)) atTop (𝓝 (γ.marks x)) :=
    fun x {Δ} hΔ hxΔ hisoΔ ↦ by
      obtain ⟨Δ', hΔ'_cpt, hxΔ'_int, hΔ'_sub⟩ := exists_compact_subset
        (isOpen_interior.inter isOpen_interior) ⟨hΔ₀_int x, hxΔ⟩
      have hev0 := eventually_mult_eq_zero_on_compact ((hΔ₀_cpt x).diff isOpen_interior)
        (fun y ⟨hyΔ₀, hy'⟩ ↦ hΔ₀_iso x y hyΔ₀ fun hyx ↦ hy' (hyx ▸ hxΔ'_int)) hγ₀
      have hev1 := eventually_mult_eq_zero_on_compact (hΔ.diff isOpen_interior)
        (fun y ⟨hyΔ, hy'⟩ ↦ hγ_multi ▸ hisoΔ y hyΔ fun hyx ↦ hy' (hyx ▸ hxΔ'_int)) hγ₀
      refine (ha_lim x).congr' ((hev0.and hev1).mono fun m ⟨hm0, hm1⟩ ↦ ?_)
      exact (markedAgesOn_eq_of_support_subset (hΔ₀_cpt x) hΔ'_cpt (u m)
          (hΔ'_sub.trans (inter_subset_left.trans interior_subset)) fun y ⟨hyΔ₀, hy'⟩ ↦
            MarkSpace.ages_eq_zero_iff.mp (Multiset.card_eq_zero.mp
              (hm0 y ⟨hyΔ₀, fun h ↦ hy' (interior_subset h)⟩))).trans
        (markedAgesOn_eq_of_support_subset hΔ hΔ'_cpt (u m)
          (hΔ'_sub.trans (inter_subset_right.trans interior_subset)) fun y ⟨hyΔ, hy'⟩ ↦
            MarkSpace.ages_eq_zero_iff.mp (Multiset.card_eq_zero.mp
              (hm1 y ⟨hyΔ, fun h ↦ hy' (interior_subset h)⟩))).symm
  refine ⟨γ, Metric.tendsto_atTop.mpr fun ε hε ↦ ?_⟩
  obtain ⟨G, hG_tail⟩ := exists_finset_tail_two_zpow_triple_lt (half_pos hε)
  have hev_G : ∀ᶠ m in atTop, ∀ p ∈ G,
      markedConfigDistPart V σ p.1 p.2.1 p.2.2 (u m) γ ≤ ε / 2 :=
    (eventually_all_finset G).mpr fun p _ ↦ by
      have ht := tendsto_markedSum_of_local_marks (hγ_multi.symm ▸ hγ₀) hlocal
        (g := compoundTestG V.toSpatialTestSeq σ p.1 p.2.1 p.2.2) (by
          simp_rw [compoundTestG_def]
          exact ((V.continuous_seq p.1).comp continuous_fst).mul
            ((isContAgeDiff_markTestW σ p.2.1 p.2.2).continuous.comp continuous_snd))
        (V.hasCompactSupport_seq p.1) fun x hx _ ↦ by
          rw [compoundTestG_def,
            show V p.1 x = 0 from by_contra fun hne ↦ hx (subset_tsupport (V p.1) hne), zero_mul]
      filter_upwards [(Metric.tendsto_nhds.mp ht) (ε / 2) (half_pos hε)] with m hm
      simpa [Real.dist_eq, markedConfigDistPart_def] using hm.le
  obtain ⟨N, hN⟩ := eventually_atTop.mp hev_G
  exact ⟨N, fun m hm ↦ by
    rw [markedConfig_dist_def]; exact markedConfigDist_lt_of_finset hε hG_tail (hN m hm)⟩

/-- `MarkedConfig V σ` is separable when `X` is a locally compact Polish space. -/
instance (V : SpatialTestFamily X) (σ : AgeExponentSeq) :
    TopologicalSpace.SeparableSpace (MarkedConfig V σ) := by
  classical
  by_cases hneX : Nonempty X
  · have : Nonempty X := hneX
    let d : ℕ → X × ℝ≥0 := TopologicalSpace.denseSeq (X × ℝ≥0)
    have hd : DenseRange d := TopologicalSpace.denseRange_denseSeq (X × ℝ≥0)
    let foldIns : List (X × ℝ≥0) → MarkedConfig V σ → MarkedConfig V σ :=
      fun l η ↦ l.foldr (fun p acc ↦ markedInsert p.1 p.2 acc) η
    let ofList : List ℕ → MarkedConfig V σ := fun l ↦ foldIns (l.map d) ∅
    have hofList_dist : ∀ (l₁ l₂ : List (X × ℝ≥0)), l₁.length = l₂.length →
        dist (foldIns l₁ ∅) (foldIns l₂ ∅) ≤ (List.zipWith (fun p q ↦
          dist (markedSingleton V σ p.1 p.2) (markedSingleton V σ q.1 q.2)) l₁ l₂).sum :=
      fun l₁ ↦ by
        induction l₁ with
        | nil => intro l₂ hl; cases l₂ <;> simp at hl ⊢
        | cons p t₁ ih =>
          intro l₂ hl; cases l₂ with
          | nil => simp at hl
          | cons q t₂ =>
            simp only [List.length_cons, Nat.add_right_cancel_iff] at hl
            simp only [foldIns, List.foldr_cons, List.zipWith_cons_cons, List.sum_cons,
              markedInsert_def]
            have htri := dist_triangle
              (markedUnion (foldIns t₁ ∅) (markedSingleton V σ p.1 p.2))
              (markedUnion (foldIns t₁ ∅) (markedSingleton V σ q.1 q.2))
              (markedUnion (foldIns t₂ ∅) (markedSingleton V σ q.1 q.2))
            rw [markedConfigDist_markedUnion_left, markedConfigDist_markedUnion_right] at htri
            exact htri.trans (add_le_add le_rfl (ih t₂ hl))
    have hsite : ∀ (x : X) (c : Multiset ℝ≥0), ∃ lx : List (X × ℝ≥0), ∀ η : MarkedConfig V σ,
        ((foldIns lx η).marks x).ages = c + (η.marks x).ages ∧
        ∀ y ≠ x, (foldIns lx η).marks y = η.marks y := fun x c ↦ by
      induction c using Multiset.induction_on with
      | empty => exact ⟨[], fun _ ↦ ⟨by simp [foldIns], fun _ _ ↦ rfl⟩⟩
      | cons α s ih =>
        rcases ih with ⟨lx, hlx⟩
        exact ⟨(x, α) :: lx, fun η ↦ ⟨by simp [foldIns, List.foldr_cons, (hlx η).1],
          fun y hy ↦ by ext; simp [foldIns, List.foldr_cons, hy, (hlx η).2 y hy]⟩⟩
    refine TopologicalSpace.SeparableSpace.of_denseRange ofList ?_
    rw [Metric.denseRange_iff]; intro γ ε hε
    obtain ⟨Λ, hΛ, hwin⟩ := exists_compact_markedConfigDist_window_lt V σ (half_pos hε)
    have hfin : ∀ S : Finset X, ∃ L : List (X × ℝ≥0), ∀ y : X,
        (foldIns L ∅).marks y = if y ∈ S then γ.marks y else ∅ := fun S ↦ by
      induction S using Finset.induction_on with
      | empty => exact ⟨[], fun _ ↦ by simp [foldIns]⟩
      | insert x S hxS ih =>
        rcases ih with ⟨L, hL⟩; rcases hsite x (γ.marks x).ages with ⟨lx, hlx⟩
        have happ : foldIns (lx ++ L) ∅ = foldIns lx (foldIns L ∅) := by
          simp [foldIns, List.foldr_append]
        refine ⟨lx ++ L, fun y ↦ ?_⟩
        by_cases hyx : y = x
        · subst hyx; rw [happ]; refine MarkSpace.ext ?_
          rw [(hlx _).1, hL y, ite_eq_right_iff.mpr fun h ↦ absurd h hxS]; simp
        · rw [happ, (hlx _).2 y hyx, hL y]; simp [hyx]
    obtain ⟨L, hL⟩ := hfin ((γ.locallyFinite hΛ).toFinset)
    have hL_fold : foldIns L ∅ = markedWindow Λ γ := by
      ext y; have hy := hL y
      by_cases hyΛ : y ∈ Λ
      · by_cases hy0 : γ.marks y = ∅
        · simp [hy, hyΛ, hy0]
        · have hmem : y ∈ (γ.locallyFinite hΛ).toFinset :=
            (Set.Finite.mem_toFinset _).mpr ⟨hyΛ, hy0⟩
          simp [hy, hyΛ, hmem]
      · have hnot : y ∉ (γ.locallyFinite hΛ).toFinset :=
          fun hm ↦ hyΛ ((Set.Finite.mem_toFinset _).mp hm).1
        simp [hy, hyΛ, hnot]
    let δ : ℝ := ε / (2 * (L.length + 1)); have hδ_pos : 0 < δ := by dsimp [δ]; positivity
    have hex_i : ∀ p : X × ℝ≥0, ∃ i : ℕ,
        dist (markedSingleton V σ (d i).1 (d i).2) (markedSingleton V σ p.1 p.2) < δ := fun p ↦ by
      obtain ⟨i, hi⟩ := hd.exists_mem_open
        (isOpen_ball.preimage (continuous_markedSingleton V σ)) ⟨p, mem_ball_self hδ_pos⟩
      exact ⟨i, mem_ball.mp hi⟩
    refine ⟨L.map fun p ↦ (hex_i p).choose, ?_⟩
    have hdist_approx : dist (ofList (L.map fun p ↦ (hex_i p).choose))
        (markedWindow Λ γ) < ε / 2 := by
      rw [show ofList (L.map fun p ↦ (hex_i p).choose) =
        foldIns (L.map fun p ↦ d (hex_i p).choose) ∅ by
          simp [ofList, Function.comp_def], ← hL_fold]
      refine (hofList_dist _ L (by simp)).trans_lt ?_
      have hzip : ∀ M : List (X × ℝ≥0),
          (List.zipWith (fun p q ↦ dist (markedSingleton V σ p.1 p.2)
            (markedSingleton V σ q.1 q.2)) (M.map fun p ↦ d (hex_i p).choose) M).sum ≤
            (M.length : ℝ) * δ := fun M ↦ by
        induction M with
        | nil => simp
        | cons a _ ih =>
          simp only [List.map_cons, List.zipWith_cons_cons, List.sum_cons, List.length_cons,
            Nat.cast_add, Nat.cast_one]
          linarith [(hex_i a).choose_spec]
      calc (List.zipWith _ _ L).sum ≤ (L.length : ℝ) * δ := hzip L
        _ < ((L.length : ℝ) + 1) * δ := mul_lt_mul_of_pos_right (by linarith) hδ_pos
        _ = ε / 2 := by dsimp [δ]; field_simp
    have htri := dist_triangle γ (markedWindow Λ γ) (ofList (L.map fun p ↦ (hex_i p).choose))
    rw [dist_comm (markedWindow Λ γ)] at htri; linarith [hwin γ]
  · have : IsEmpty X := not_nonempty_iff.mp hneX
    have : Subsingleton (MarkedConfig V σ) := ⟨fun a b ↦ by ext x; exact IsEmpty.elim ‹_› x⟩
    infer_instance

/-- `MarkedConfig V σ` is a Polish space when `X` is a locally compact Polish space. -/
instance (V : SpatialTestFamily X) (σ : AgeExponentSeq) : PolishSpace (MarkedConfig V σ) :=
  inferInstance
/-- Borel measurable space on `MarkedConfig V σ`. -/
instance (V : SpatialTestFamily X) (σ : AgeExponentSeq) : MeasurableSpace (MarkedConfig V σ) :=
  borel (MarkedConfig V σ)
/-- `MarkedConfig V σ` carries its Borel $\sigma$-algebra. -/
instance (V : SpatialTestFamily X) (σ : AgeExponentSeq) : BorelSpace (MarkedConfig V σ) := ⟨rfl⟩

/-- Continuity of `fun γ ↦ markedSum γ g` whenever `g` descends to a continuous function on
`X × CompactAge` with compact spatial support. -/
theorem continuous_markedSum_compactAge (V : SpatialTestFamily X) (σ : AgeExponentSeq)
    {g : X → ℝ≥0 → ℝ} (hg_cont : Continuous fun p : X × CompactAge ↦ g p.1 p.2.toNNReal)
    {K : Set X} (hK : IsCompact K) (hg_supp : ∀ x ∉ K, ∀ α, g x α = 0) :
    Continuous fun γ : MarkedConfig V σ ↦ markedSum γ g := by
  classical
  rw [continuous_iff_seqContinuous]; intro u γ hlim
  have hγ₀ : Tendsto (fun m ↦ toMultiConfig (u m)) atTop (𝓝 (toMultiConfig γ)) :=
    ((continuous_toMultiConfig V σ).tendsto γ).comp hlim
  refine tendsto_markedSum_of_local_marks hγ₀ (fun x {Δ} hΔ hxΔ hiso ↦ ?_) hg_cont hK hg_supp
  obtain ⟨a, ha⟩ := cauchySeq_tendsto_of_complete
    (cauchySeq_markedAgesOn_of_isolating hlim.cauchySeq hγ₀ hΔ hxΔ hiso)
  suffices h_eq : a = γ.marks x by rwa [h_eq] at ha
  obtain ⟨s, q, W₁, _, hq_pos, _, hW₁, _, hxW₁, hW₁_sub, hW₂_cpt, hW₂_sub, hVs1, hVs0⟩ :=
    V.exists_bump x isOpen_interior hxΔ
  have hev_bd := eventually_mult_eq_zero_on_compact (hΔ.diff hW₁)
    (fun y ⟨hyΔ, hyW₁⟩ ↦ hiso y hyΔ fun hyx ↦ hyW₁ (hyx ▸ hxW₁)) hγ₀
  refine MarkSpace.ext (eq_of_sum_markTestW_eq σ fun k n ↦ ?_)
  have heval_u := hev_bd.mono fun m hm_bd ↦ markedSum_compoundTestG_eq_markedAgesOn hΔ
    (fun y hy ↦ hVs0 y fun h ↦ hy (interior_subset (hW₂_sub (subset_closure h)))) hVs1 (u m)
    (fun y hyΔ hn ↦ MarkSpace.ages_eq_zero_iff.mp
      (Multiset.card_eq_zero.mp (hm_bd y ⟨hyΔ, hn⟩))) k n
  have heval_γ := markedSum_compoundTestG_eq_single_of_bump (k := k) (n := n) hxW₁ hW₁_sub
    hW₂_cpt hVs1 hVs0 γ fun y hy hyx ↦ MarkSpace.ages_eq_zero_iff.mp
      (Multiset.card_eq_zero.mp (hiso y (interior_subset (hW₂_sub hy)) hyx))
  have hlim_L : Tendsto (fun m ↦ markedSum (u m) (compoundTestG V.toSpatialTestSeq σ s k n))
      atTop (𝓝 (markedSum γ (compoundTestG V.toSpatialTestSeq σ s k n))) := by
    rw [Metric.tendsto_nhds]; intro ε hε
    let r : ℝ := wt3 (s, k, n) * (ε / (1 + ε))
    filter_upwards [(Metric.tendsto_nhds.mp hlim) r (by dsimp [r, wt3]; positivity)] with m hm
    rw [Real.dist_eq, ← markedConfigDistPart_def]
    have hle := le_markedConfigDist_term s k n (u m) γ; rw [← markedConfig_dist_def] at hle
    have h2 := lt_of_mul_lt_mul_left (lt_of_le_of_lt hle hm) (by dsimp [wt3]; positivity)
    have hd : 0 ≤ markedConfigDistPart V σ s k n (u m) γ := abs_nonneg _
    rw [div_lt_div_iff₀ (by positivity) (by positivity)] at h2; linarith
  have hcont_w := continuous_sum_map_compactAge σ ⟨_, (isContAgeDiff_markTestW σ k n).continuous⟩
  have hlim_R := (tendsto_const_nhds (x := (q : ℝ)).mul ((hcont_w.tendsto a).comp ha)).congr'
    (heval_u.mono fun _ h ↦ h.symm)
  have heq := tendsto_nhds_unique hlim_R hlim_L; rw [heval_γ] at heq
  exact mul_left_cancel₀ hq_pos.ne' heq

omit [PolishSpace X] [LocallyCompactSpace X] in
private lemma tendsto_markedSum_of_pointwise {K' : Set X} (hK' : IsCompact K')
    (γ : MarkedConfig V σ) {hseq : ℕ → X → ℝ≥0 → ℝ} {hlim : X → ℝ≥0 → ℝ}
    (hsupp : ∀ n, ∀ x ∉ K', ∀ α, hseq n x α = 0) (hsupp_lim : ∀ x ∉ K', ∀ α, hlim x α = 0)
    (hpt : ∀ x ∈ (γ.locallyFinite hK').toFinset, ∀ α ∈ (γ.marks x).ages,
      Tendsto (fun n ↦ hseq n x α) atTop (𝓝 (hlim x α))) :
    Tendsto (fun n ↦ markedSum γ (hseq n)) atTop (𝓝 (markedSum γ hlim)) := by
  rw [markedSum_eq_sum_of_support_subset_compact γ hK' hsupp_lim]
  exact (tendsto_finsetSum _ fun x hx ↦
    tendsto_multiset_sum_map _ fun α hα ↦ hpt x hx α hα).congr fun n ↦
      (markedSum_eq_sum_of_support_subset_compact γ hK' (hsupp n)).symm

private lemma measurable_markedSum_indicator_compact [MeasurableSpace X] [BorelSpace X]
    {K : Set X} (hK : IsCompact K) {A : Set (X × CompactAge)} (hA : MeasurableSet A) :
    Measurable fun γ : MarkedConfig V σ ↦
      markedSum γ (fun x α ↦ (K ×ˢ univ ∩ A).indicator 1 (x, CompactAge.ofNNReal α)) := by
  let E : CompactExhaustion X := CompactExhaustion.choice X
  obtain ⟨N₀, hN₀⟩ := E.exists_superset_of_isCompact hK
  obtain ⟨ψ, hψ0, hψ1, _⟩ := exists_continuous_zero_one_of_isClosed
    isOpen_interior.isClosed_compl hK.isClosed
    (disjoint_left.mpr fun _ hx1 hx2 ↦ hx1 (E.subset_interior_succ N₀ (hN₀ hx2)))
  have hψ_supp : ∀ x ∉ E (N₀ + 1), ψ x = 0 :=
    fun x hx ↦ hψ0 fun hx_int ↦ hx (interior_subset hx_int)
  let K' : Set X := E (N₀ + 1); have hK' : IsCompact K' := E.isCompact (N₀ + 1)
  let indΨ : Set (X × CompactAge) → X → ℝ≥0 → ℝ := fun B x α ↦
    B.indicator (fun p ↦ ψ p.1) (x, CompactAge.ofNNReal α)
  have hsupp_ind : ∀ B, ∀ x ∉ K', ∀ α, indΨ B x α = 0 := fun B x hx α ↦ by
    dsimp only [indΨ]; by_cases hm : (x, CompactAge.ofNNReal α) ∈ B
    · rw [indicator_of_mem hm, hψ_supp x hx]
    · exact indicator_of_notMem hm _
  have hψ_meas : ∀ (B : Set (X × CompactAge)), MeasurableSet B →
      Measurable fun γ : MarkedConfig V σ ↦ markedSum γ (indΨ B) := by
    have h_eq : (inferInstance : MeasurableSpace (X × CompactAge)) =
        MeasurableSpace.generateFrom {s : Set (X × CompactAge) | IsClosed s} := by
      rw [BorelSpace.measurable_eq (α := X × CompactAge), borel_eq_generateFrom_isClosed]
    refine MeasurableSpace.induction_on_inter h_eq (fun _ hs _ ht _ ↦ hs.inter ht) ?_ ?_ ?_ ?_
    · rw [show indΨ ∅ = fun _ _ ↦ 0 from funext fun _ ↦ funext fun _ ↦ by simp [indΨ]]
      simp only [markedSum_zero]; exact measurable_const
    · intro C hC; by_cases hC_ne : C.Nonempty
      · let _ : MetricSpace (X × CompactAge) :=
          TopologicalSpace.metrizableSpaceMetric (X × CompactAge)
        let f : ℕ → X → ℝ≥0 → ℝ := fun n x α ↦
          ψ x * max 0 (1 - ((n : ℝ) + 1) * infDist (x, CompactAge.ofNNReal α) C)
        have hsupp_f : ∀ n, ∀ x ∉ K', ∀ α, f n x α = 0 :=
          fun n x hx α ↦ by dsimp only [f]; rw [hψ_supp x hx, zero_mul]
        have hf_meas : ∀ n : ℕ, Measurable fun γ : MarkedConfig V σ ↦ markedSum γ (f n) := fun n ↦
          (continuous_markedSum_compactAge V σ
            ((ψ.continuous.comp continuous_fst).mul (continuous_const.max
              (continuous_const.sub (continuous_const.mul (continuous_infDist_pt C)))))
            hK' (hsupp_f n)).measurable
        refine measurable_of_tendsto_metrizable hf_meas (tendsto_pi_nhds.mpr fun γ ↦ ?_)
        refine tendsto_markedSum_of_pointwise hK' γ hsupp_f (hsupp_ind C) fun x _ α _ ↦ ?_
        by_cases hmem : (x, CompactAge.ofNNReal α) ∈ C
        · simp [f, indΨ, indicator_of_mem hmem, (hC.mem_iff_infDist_zero hC_ne).mp hmem]
        · have hd_pos : 0 < infDist (x, CompactAge.ofNNReal α) C :=
            lt_of_le_of_ne infDist_nonneg (Ne.symm (mt (hC.mem_iff_infDist_zero hC_ne).mpr hmem))
          rw [show indΨ C x α = 0 from indicator_of_notMem hmem _]
          refine tendsto_atTop_of_eventually_const
            (i₀ := Nat.ceil (infDist (x, CompactAge.ofNNReal α) C)⁻¹) fun n hn ↦ ?_
          have h1 : (infDist (x, CompactAge.ofNNReal α) C)⁻¹ ≤ (n : ℝ) :=
            (Nat.le_ceil _).trans (by exact_mod_cast hn)
          have h2 := (inv_mul_cancel₀ hd_pos.ne').symm.trans_le
            (mul_le_mul_of_nonneg_right h1 hd_pos.le)
          simp [f, max_eq_left (by nlinarith : 1 - ((n : ℝ) + 1) *
            infDist (x, CompactAge.ofNNReal α) C ≤ 0)]
      · rw [not_nonempty_iff_eq_empty.mp hC_ne,
          show indΨ ∅ = fun _ _ ↦ 0 from funext fun _ ↦ funext fun _ ↦ by simp [indΨ]]
        simp only [markedSum_zero]; exact measurable_const
    · intro B _ hB
      have hψ_cont : Measurable fun γ : MarkedConfig V σ ↦ markedSum γ (fun x _ ↦ ψ x) :=
        (continuous_markedSum_compactAge V σ (ψ.continuous.comp continuous_fst) hK'
          fun x hx _ ↦ hψ_supp x hx).measurable
      have h_eq : (fun γ : MarkedConfig V σ ↦ markedSum γ (indΨ Bᶜ)) =
          fun γ ↦ markedSum γ (fun x _ ↦ ψ x) - markedSum γ (indΨ B) := by
        ext γ; rw [markedSum_eq_sum_of_support_subset_compact γ hK' (hsupp_ind Bᶜ),
          markedSum_eq_sum_of_support_subset_compact γ hK' (fun x hx _ ↦ hψ_supp x hx),
          markedSum_eq_sum_of_support_subset_compact γ hK' (hsupp_ind B),
          ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun x _ ↦ ?_
        rw [← Multiset.sum_map_sub]; congr 1; refine Multiset.map_congr rfl fun α _ ↦ ?_
        by_cases hm : (x, CompactAge.ofNNReal α) ∈ B
        · simp [indΨ, indicator_of_mem hm, indicator_of_notMem (notMem_compl_iff.mpr hm)]
        · simp [indΨ, indicator_of_notMem hm, indicator_of_mem (mem_compl hm)]
      rw [h_eq]; exact hψ_cont.sub hB
    · intro f hdisj _ hf
      refine measurable_of_tendsto_metrizable
        (fun n ↦ Finset.measurable_sum (Finset.range n) fun i _ ↦ hf i)
        (tendsto_pi_nhds.mpr fun γ ↦ ?_)
      have hrew : ∀ n, (∑ i ∈ Finset.range n, markedSum γ (indΨ (f i))) =
          markedSum γ (fun x α ↦ ∑ i ∈ Finset.range n, indΨ (f i) x α) := fun n ↦ by
        rw [markedSum_eq_sum_of_support_subset_compact γ hK'
            (fun x hx α ↦ Finset.sum_eq_zero fun i _ ↦ hsupp_ind (f i) x hx α),
          Finset.sum_congr rfl fun i _ ↦
            markedSum_eq_sum_of_support_subset_compact γ hK' (hsupp_ind (f i)), Finset.sum_comm]
        exact Finset.sum_congr rfl fun x _ ↦ finset_sum_multiset_sum_map _ _ _
      simp_rw [hrew]; refine tendsto_markedSum_of_pointwise hK' γ
        (fun n x hx α ↦ Finset.sum_eq_zero fun i _ ↦ hsupp_ind (f i) x hx α)
        (hsupp_ind _) fun x _ α _ ↦ ?_
      by_cases hex : ∃ i, (x, CompactAge.ofNNReal α) ∈ f i
      · rcases hex with ⟨i₀, hi₀⟩
        rw [show indΨ (⋃ i, f i) x α = ψ x from indicator_of_mem (mem_iUnion.mpr ⟨i₀, hi₀⟩) _]
        refine tendsto_atTop_of_eventually_const (i₀ := i₀ + 1) fun n hn ↦ ?_
        rw [Finset.sum_eq_single i₀ (fun j _ hji ↦ indicator_of_notMem
          (fun hj ↦ disjoint_left.mp (hdisj hji) hj hi₀) _)
          (fun hn' ↦ absurd (Finset.mem_range.mpr (by omega)) hn')]
        exact indicator_of_mem hi₀ _
      · push Not at hex
        rw [show indΨ (⋃ i, f i) x α = 0 from indicator_of_notMem
          (fun h ↦ by rcases mem_iUnion.mp h with ⟨i, hi⟩; exact hex i hi) _]
        exact tendsto_atTop_of_eventually_const (i₀ := 0) fun n _ ↦
          Finset.sum_eq_zero fun j _ ↦ indicator_of_notMem (hex j) _
  have h_eq : (fun γ : MarkedConfig V σ ↦ markedSum γ
        (fun x α ↦ (K ×ˢ univ ∩ A).indicator 1 (x, CompactAge.ofNNReal α))) =
      fun γ ↦ markedSum γ (indΨ (K ×ˢ univ ∩ A)) := by
    ext γ; rw [markedSum_def, markedSum_def]; congr 1; ext x; congr 1
    refine Multiset.map_congr rfl fun α _ ↦ ?_
    by_cases hm : (x, CompactAge.ofNNReal α) ∈ K ×ˢ univ ∩ A
    · simp [indΨ, indicator_of_mem hm, hψ1 hm.1.1]
    · simp [indΨ, indicator_of_notMem hm]
  rw [h_eq]; exact hψ_meas _ ((hK.isClosed.measurableSet.prod MeasurableSet.univ).inter hA)

/-- Borel measurability of `fun γ ↦ markedSum γ g` for any Borel-measurable `g` with compact
spatial support. -/
theorem measurable_markedSum [MeasurableSpace X] [BorelSpace X] (V : SpatialTestFamily X)
    (σ : AgeExponentSeq) {g : X → ℝ≥0 → ℝ} (hg_meas : Measurable (uncurry g))
    {K : Set X} (hK : IsCompact K) (hg_supp : ∀ x ∉ K, ∀ α, g x α = 0) :
    Measurable fun γ : MarkedConfig V σ ↦ markedSum γ g := by
  let gC : X × CompactAge → ℝ := fun p ↦ g p.1 p.2.toNNReal
  have hgC_meas : Measurable gC :=
    hg_meas.comp (measurable_fst.prodMk (measurable_toNNReal_compactAge.comp measurable_snd))
  let sf : ℕ → SimpleFunc (X × CompactAge) ℝ := SimpleFunc.approxOn gC hgC_meas univ 0 trivial
  let KU : Set (X × CompactAge) := K ×ˢ univ
  let sfK : ℕ → X → ℝ≥0 → ℝ := fun n x α ↦ KU.indicator (sf n) (x, CompactAge.ofNNReal α)
  have hsupp_sf : ∀ n, ∀ x ∉ K, ∀ α, sfK n x α = 0 := fun n x hx α ↦
    indicator_of_notMem (s := KU) (fun h ↦ hx h.1) _
  have hsf_meas : ∀ n : ℕ, Measurable fun γ : MarkedConfig V σ ↦ markedSum γ (sfK n) := fun n ↦ by
    have hsupp_r : ∀ r, ∀ x ∉ K, ∀ α : ℝ≥0, (KU ∩ (sf n) ⁻¹' {r}).indicator
        (1 : X × CompactAge → ℝ) (x, CompactAge.ofNNReal α) = 0 :=
      fun r _ hx _ ↦ indicator_of_notMem (s := KU ∩ (sf n) ⁻¹' {r}) (fun h ↦ hx h.1.1) _
    have hlin : (fun γ : MarkedConfig V σ ↦ markedSum γ (sfK n)) =
        fun γ ↦ ∑ r ∈ (sf n).range, r * markedSum γ (fun x α ↦
          (KU ∩ (sf n) ⁻¹' {r}).indicator 1 (x, CompactAge.ofNNReal α)) := by
      ext γ
      have hrhs : (∑ r ∈ (sf n).range, r * markedSum γ (fun x α ↦
            (KU ∩ (sf n) ⁻¹' {r}).indicator 1 (x, CompactAge.ofNNReal α))) =
          ∑ r ∈ (sf n).range, ∑ x ∈ (γ.locallyFinite hK).toFinset,
            r * (((γ.marks x).ages.map fun α ↦
              (KU ∩ (sf n) ⁻¹' {r}).indicator 1 (x, CompactAge.ofNNReal α)).sum) :=
        Finset.sum_congr rfl fun r _ ↦ by
          rw [markedSum_eq_sum_of_support_subset_compact γ hK (hsupp_r r), Finset.mul_sum]
      rw [markedSum_eq_sum_of_support_subset_compact γ hK (hsupp_sf n), hrhs, Finset.sum_comm]
      refine Finset.sum_congr rfl fun x hx ↦ ?_
      have hpK_fn : ∀ α : ℝ≥0, (x, CompactAge.ofNNReal α) ∈ KU :=
        fun _ ↦ ⟨((Set.Finite.mem_toFinset _).mp hx).1, trivial⟩
      simp_rw [← Multiset.sum_map_mul_left]; rw [finset_sum_multiset_sum_map]
      congr 1; refine Multiset.map_congr rfl fun α _ ↦ ?_
      rw [show sfK n x α = sf n (x, CompactAge.ofNNReal α) from indicator_of_mem (hpK_fn α) _,
        Finset.sum_eq_single (sf n (x, CompactAge.ofNNReal α))
          (fun r _ hr ↦ by
            rw [indicator_of_notMem (fun (hm : (x, CompactAge.ofNNReal α) ∈ KU ∩ (sf n) ⁻¹' {r}) ↦
              hr hm.2.symm), mul_zero])
          (fun hn ↦ absurd (SimpleFunc.mem_range_self (sf n) _) hn),
        indicator_of_mem (show (x, CompactAge.ofNNReal α) ∈
          KU ∩ (sf n) ⁻¹' {sf n (x, CompactAge.ofNNReal α)} from ⟨hpK_fn α, rfl⟩),
        Pi.one_apply, mul_one]
    rw [hlin]
    exact Finset.measurable_sum _ fun r _ ↦ measurable_const.mul
      (measurable_markedSum_indicator_compact hK (SimpleFunc.measurableSet_fiber (sf n) r))
  refine measurable_of_tendsto_metrizable hsf_meas (tendsto_pi_nhds.mpr fun γ ↦ ?_)
  refine tendsto_markedSum_of_pointwise hK γ hsupp_sf hg_supp fun x hx α _ ↦ ?_
  have hpK : (x, CompactAge.ofNNReal α) ∈ KU := ⟨((Set.Finite.mem_toFinset _).mp hx).1, trivial⟩
  simp_rw [show ∀ n, sfK n x α = sf n (x, CompactAge.ofNNReal α) from
    fun n ↦ indicator_of_mem hpK _]
  exact SimpleFunc.tendsto_approxOn hgC_meas (y₀ := (0 : ℝ))
    (h₀ := mem_univ 0) (x := (x, CompactAge.ofNNReal α)) (by simp)

end Polish
end
end Papers.arxiv_2112_04992

module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Felix Pogorzelski, Christoph Richard,
   Nicolae Strungaru, "Leptin densities in amenable groups", arXiv:2107.04760,
   https://arxiv.org/abs/2107.04760, DOI: https://doi.org/10.1007/s00041-022-09978-8. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Group.Measure
public import Mathlib.MeasureTheory.Measure.Regular

import Mathlib.SetTheory.Cardinal.ENNReal

/-!
# Delone Measures and Standard Packing Estimates on Locally Compact Groups

This module formalizes Section 2 of *Leptin densities in amenable groups* by Felix Pogorzelski,
Christoph Richard, and Nicolae Strungaru (`arXiv:2107.04760`), proved under standard Lean axioms,
together with the shared compact-set families and point counting measure primitives used throughout
the paper.

Working on a topological group $G$ equipped with a Borel measure $\nu$, we define:
- the families $\mathcal{K}(G)$ (`compactSets`), $\mathcal{K}_p(G)$ (`posCompactSets`), and
  $\mathcal{K}_{s0}(G)$ (`symmUnitCompactSets`) of nonempty compact sets, positive-measure compact
  sets, and symmetric compact neighborhoods/subsets containing the identity, together with compact
  symmetric identity neighborhoods (`IsCompactSymmNhdsOne`);
- the point counting measure $\nu_\Lambda(A) = \mathrm{card}(\Lambda \cap A)$ (`pointMeasure`),
  locally finite point sets (`IsLocallyFiniteSet`), outer/Radon regularity of `pointMeasure Λ` for
  locally finite point sets, and right/left uniform discreteness and relative denseness predicates;
- upper translation bounded, lower translation bounded, and Delone measures
  (`IsUpperTranslationBounded`, `IsLowerTranslationBounded`, `IsDeloneMeasure`), proving their
  compact-covering characterizations, local finiteness, point-measure characterizations, and the
  Haar measure benchmark on unimodular locally compact groups;
- maximal right-disjoint packings (`IsMaximalRightDisjointPacking`) inside compact sets and the
  Ornstein–Weiss covering/packing volume inequalities and upper/lower comparison bounds on
  unimodular locally compact groups.

## Main declarations

- **Compact-set collections**: `compactSets`, `posCompactSets`, `symmUnitCompactSets`,
  `IsCompactSymmNhdsOne`, `exists_isCompactSymmNhdsOne_subset`,
  `exists_isCompactSymmNhdsOne_sq_subset`.
- **Point counting measure and point-set predicates**: `pointMeasure`, `IsLocallyFiniteSet`,
  `IsLocallyFiniteSet.pointMeasure_apply_eq_encard`,
  `IsLocallyFiniteSet.outerRegular_pointMeasure`, `IsLocallyFiniteSet.regular_pointMeasure`,
  `IsRightWeaklyUniformlyDiscrete`, `IsRightUniformlyDiscrete`, `IsLeftUniformlyDiscrete`,
  `IsRightRelativelyDense`, `IsLeftRelativelyDense`.
- **Delone measures**: `IsUpperTranslationBounded`, `IsLowerTranslationBounded`, `IsDeloneMeasure`,
  `isUpperTranslationBounded_iff_forall_isCompact`, `IsUpperTranslationBounded.exists_sq_le`,
  `IsUpperTranslationBounded.isFiniteMeasureOnCompacts`,
  `isUpperTranslationBounded_pointMeasure_iff`, `isLowerTranslationBounded_pointMeasure_iff`,
  `isDeloneMeasure_pointMeasure_iff`, `isDeloneMeasure_haar`.
- **Unimodular packing estimates**: `IsMaximalRightDisjointPacking`,
  `exists_isMaximalRightDisjointPacking`, `IsMaximalRightDisjointPacking.biUnion_subset_mul`,
  `IsMaximalRightDisjointPacking.subset_biUnion_inv_mul`,
  `IsMaximalRightDisjointPacking.card_mul_measure_le`,
  `IsMaximalRightDisjointPacking.measure_le_card_mul`,
  `measure_le_of_sq_upper_bound`, `measure_mul_ge_of_lower_bound`.

## Source correspondence

- `main.tex`, Section 2:
  - `\label{sec:DM}` (Definition 2.1): `IsUpperTranslationBounded`, `IsLowerTranslationBounded`,
    `IsDeloneMeasure`.
  - `\label{rem:utb}` (Remark 2.2 and Section 2.1 discussion): `pointMeasure`,
    `IsLocallyFiniteSet`, `IsRightWeaklyUniformlyDiscrete`, `IsRightUniformlyDiscrete`,
    `IsLeftUniformlyDiscrete`, `IsRightRelativelyDense`, `IsLeftRelativelyDense`,
    `isUpperTranslationBounded_iff_forall_isCompact`,
    `IsUpperTranslationBounded.isFiniteMeasureOnCompacts`,
    `isUpperTranslationBounded_pointMeasure_iff`,
    `isLowerTranslationBounded_pointMeasure_iff`, `isDeloneMeasure_haar`.
  - `\label{subsec:se}`, `\label{lem:nOW}` (Lemma 2.3): `IsMaximalRightDisjointPacking`,
    `exists_isMaximalRightDisjointPacking`, `IsMaximalRightDisjointPacking.biUnion_subset_mul`,
    `IsMaximalRightDisjointPacking.subset_biUnion_inv_mul`,
    `IsMaximalRightDisjointPacking.card_mul_measure_le`,
    `IsMaximalRightDisjointPacking.measure_le_card_mul`.
  - `\label{lem:tbb}` (Lemma 2.4): `measure_le_of_sq_upper_bound`.
  - `\label{lem:tba}` (Lemma 2.5): `measure_mul_ge_of_lower_bound`.
  - Sections 2, 3, and 5 notation ($\mathcal{K}, \mathcal{K}_p, \mathcal{K}_{s0}$):
    `compactSets`, `posCompactSets`, `symmUnitCompactSets`, `IsCompactSymmNhdsOne`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2107_04760

open scoped ENNReal NNReal Pointwise Topology
open Filter MeasureTheory Set

/-! ### 1. Compact-set collections and symmetric compact unit neighborhoods -/

section CompactSets

/-- The family $\mathcal{K}(G)$ of all nonempty compact subsets of a topological space $G$. -/
@[expose] def compactSets (G : Type*) [TopologicalSpace G] : Set (Set G) :=
  {K | IsCompact K ∧ K.Nonempty}

/-- Definitional equality for `compactSets`. -/
theorem compactSets_def (G : Type*) [TopologicalSpace G] :
    compactSets G = {K | IsCompact K ∧ K.Nonempty} := by rfl

@[simp, grind =]
theorem mem_compactSets_iff {G : Type*} [TopologicalSpace G] {K : Set G} :
    K ∈ compactSets G ↔ IsCompact K ∧ K.Nonempty := Iff.rfl

/-- On any nonempty topological space $G$, the family $\mathcal{K}(G)$ is nonempty. -/
theorem compactSets_nonempty (G : Type*) [TopologicalSpace G] [Nonempty G] :
    (compactSets G).Nonempty := by
  obtain ⟨x⟩ := ‹Nonempty G›
  exact ⟨{x}, isCompact_singleton, singleton_nonempty x⟩

/-- Pointwise multiplication preserves $\mathcal{K}(G)$ under continuous multiplication. -/
theorem mul_mem_compactSets {G : Type*} [TopologicalSpace G] [Mul G] [ContinuousMul G]
    {K L : Set G} (hK : K ∈ compactSets G) (hL : L ∈ compactSets G) :
    K * L ∈ compactSets G :=
  ⟨hK.1.mul hL.1, hK.2.mul hL.2⟩

/-- Pointwise inversion preserves $\mathcal{K}(G)$ under continuous involutive inversion. -/
theorem inv_mem_compactSets {G : Type*} [TopologicalSpace G] [InvolutiveInv G] [ContinuousInv G]
    {K : Set G} (hK : K ∈ compactSets G) :
    K⁻¹ ∈ compactSets G :=
  ⟨hK.1.inv, hK.2.inv⟩

end CompactSets

section PosCompactSets

private lemma mem_mul_singleton_iff {G : Type*} [Mul G] {A : Set G} {x y : G} :
    y ∈ A * {x} ↔ ∃ a ∈ A, a * x = y := by
  simp [mul_singleton]

private lemma mem_singleton_mul_iff {G : Type*} [Mul G] {x : G} {A : Set G} {y : G} :
    y ∈ {x} * A ↔ ∃ a ∈ A, x * a = y := by
  simp [singleton_mul]

private lemma eq_preimage_mul_left_singleton {G : Type*} [Group G] (k : G) (A : Set G) :
    {k} * A = (fun x ↦ k⁻¹ * x) ⁻¹' A := by
  ext x
  simp only [singleton_mul, mem_image, mem_preimage]
  exact ⟨fun ⟨a, ha, hax⟩ ↦ by subst hax; simpa using ha, fun hx ↦ ⟨k⁻¹ * x, hx, by group⟩⟩

private lemma eq_preimage_mul_right_singleton {G : Type*} [Group G] (A : Set G) (x : G) :
    A * {x} = (fun y ↦ y * x⁻¹) ⁻¹' A := by
  ext y
  simp only [mul_singleton, mem_image, mem_preimage]
  exact ⟨fun ⟨a, ha, hay⟩ ↦ by subst hay; simpa using ha, fun hy ↦ ⟨y * x⁻¹, hy, by group⟩⟩

private lemma measure_singleton_mul {G : Type*} [Group G] [MeasurableSpace G] [MeasurableMul G]
    (m : Measure G) [m.IsMulLeftInvariant] (k : G) (A : Set G) :
    m ({k} * A) = m A := by
  rw [eq_preimage_mul_left_singleton, measure_preimage_mul]

private lemma measure_mul_singleton {G : Type*} [Group G] [MeasurableSpace G] [MeasurableMul G]
    (m : Measure G) [m.IsMulRightInvariant] (A : Set G) (x : G) :
    m (A * {x}) = m A := by
  rw [eq_preimage_mul_right_singleton, measure_preimage_mul_right]

/-- The family $\mathcal{K}_p(m)$ of compact subsets of $G$ having strictly positive measure
with respect to $m$. -/
@[expose] def posCompactSets {G : Type*} [TopologicalSpace G] [MeasurableSpace G]
    (m : Measure G) : Set (Set G) :=
  {A | IsCompact A ∧ 0 < m A}

/-- Definitional equality for `posCompactSets`. -/
theorem posCompactSets_def {G : Type*} [TopologicalSpace G] [MeasurableSpace G] (m : Measure G) :
    posCompactSets m = {A | IsCompact A ∧ 0 < m A} := by rfl

@[simp, grind =]
theorem mem_posCompactSets_iff {G : Type*} [TopologicalSpace G] [MeasurableSpace G]
    {m : Measure G} {A : Set G} :
    A ∈ posCompactSets m ↔ IsCompact A ∧ 0 < m A := Iff.rfl

/-- Every positive-measure compact set is nonempty and compact. -/
theorem posCompactSets_subset_compactSets {G : Type*} [TopologicalSpace G] [MeasurableSpace G]
    (m : Measure G) :
    posCompactSets m ⊆ compactSets G :=
  fun _ hA ↦ ⟨hA.1, nonempty_of_measure_ne_zero hA.2.ne'⟩

/-- Every set in `posCompactSets m` has finite measure when `m` is finite on compacts. -/
theorem measure_ne_top_of_mem_posCompactSets {G : Type*} [TopologicalSpace G] [MeasurableSpace G]
    {m : Measure G} [IsFiniteMeasureOnCompacts m] {A : Set G} (hA : A ∈ posCompactSets m) :
    m A ≠ ⊤ :=
  hA.1.measure_lt_top.ne

/-- For any left Haar measure $m$ on a locally compact group $G$, the collection
$\mathcal{K}_p(m)$ is nonempty. -/
theorem posCompactSets_nonempty {G : Type*} [Group G] [TopologicalSpace G]
    [LocallyCompactSpace G] [MeasurableSpace G] (m : Measure G) [m.IsHaarMeasure] :
    (posCompactSets m).Nonempty := by
  obtain ⟨K, hKc, hK1⟩ := exists_compact_mem_nhds (1 : G)
  exact ⟨K, hKc, m.measure_pos_of_mem_nhds hK1⟩

/-- Left multiplication by a nonempty compact set preserves `posCompactSets m` for any
left-invariant Borel measure $m$ on a topological group. -/
theorem mul_left_mem_posCompactSets {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G] {m : Measure G}
    [m.IsMulLeftInvariant] {K A : Set G} (hK : K ∈ compactSets G) (hA : A ∈ posCompactSets m) :
    K * A ∈ posCompactSets m := by
  refine ⟨hK.1.mul hA.1, ?_⟩
  obtain ⟨k, hk⟩ := hK.2
  calc 0 < m A := hA.2
    _ = m ({k} * A) := (measure_singleton_mul m k A).symm
    _ ≤ m (K * A) := measure_mono (mul_subset_mul_right (singleton_subset_iff.mpr hk))

/-- Right translation by a group element preserves `posCompactSets m` for any right-invariant
Borel measure $m$ on a topological group. -/
theorem mul_singleton_mem_posCompactSets {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G] {m : Measure G}
    [m.IsMulRightInvariant] {A : Set G} (hA : A ∈ posCompactSets m) (x : G) :
    A * {x} ∈ posCompactSets m := by
  refine ⟨hA.1.mul isCompact_singleton, ?_⟩
  rw [measure_mul_singleton]
  exact hA.2

end PosCompactSets

section SymmUnitCompactSets

/-- The family $\mathcal{K}_{s0}(G)$ of compact symmetric subsets of $G$ containing $1$. -/
@[expose] def symmUnitCompactSets (G : Type*) [One G] [Inv G] [TopologicalSpace G] :
    Set (Set G) :=
  {K | IsCompact K ∧ K⁻¹ = K ∧ (1 : G) ∈ K}

/-- Definitional equality for `symmUnitCompactSets`. -/
theorem symmUnitCompactSets_def (G : Type*) [One G] [Inv G] [TopologicalSpace G] :
    symmUnitCompactSets G = {K | IsCompact K ∧ K⁻¹ = K ∧ (1 : G) ∈ K} := by rfl

@[simp, grind =]
theorem mem_symmUnitCompactSets_iff {G : Type*} [One G] [Inv G] [TopologicalSpace G]
    {K : Set G} :
    K ∈ symmUnitCompactSets G ↔ IsCompact K ∧ K⁻¹ = K ∧ (1 : G) ∈ K := Iff.rfl

/-- Every symmetric compact set containing $1$ belongs to `compactSets G`. -/
theorem symmUnitCompactSets_subset_compactSets {G : Type*} [One G] [Inv G]
    [TopologicalSpace G] :
    symmUnitCompactSets G ⊆ compactSets G :=
  fun _ hK ↦ ⟨hK.1, ⟨1, hK.2.2⟩⟩

/-- If $K \in \mathcal{K}_{s0}(G)$, then its pointwise square $K \cdot K$ also belongs to
$\mathcal{K}_{s0}(G)$. -/
theorem sq_mem_symmUnitCompactSets {G : Type*} [DivisionMonoid G] [TopologicalSpace G]
    [ContinuousMul G] {K : Set G} (hK : K ∈ symmUnitCompactSets G) :
    K * K ∈ symmUnitCompactSets G := by
  refine ⟨hK.1.mul hK.1, ?_, ⟨1, hK.2.2, 1, hK.2.2, mul_one 1⟩⟩
  rw [mul_inv_rev, hK.2.1]

/-- A subset $B \subseteq G$ is a **compact symmetric unit neighborhood** if $B$ is compact,
$B^{-1} = B$, and $B$ is a neighborhood of $1 \in G$. -/
@[expose] def IsCompactSymmNhdsOne {G : Type*} [One G] [Inv G] [TopologicalSpace G]
    (B : Set G) : Prop :=
  IsCompact B ∧ B⁻¹ = B ∧ B ∈ 𝓝 (1 : G)

/-- Definitional characterization of `IsCompactSymmNhdsOne`. -/
theorem isCompactSymmNhdsOne_def {G : Type*} [One G] [Inv G] [TopologicalSpace G] (B : Set G) :
    IsCompactSymmNhdsOne B ↔ IsCompact B ∧ B⁻¹ = B ∧ B ∈ 𝓝 (1 : G) := Iff.rfl

@[simp, grind =]
theorem isCompactSymmNhdsOne_iff {G : Type*} [One G] [Inv G] [TopologicalSpace G] {B : Set G} :
    IsCompactSymmNhdsOne B ↔ IsCompact B ∧ B⁻¹ = B ∧ B ∈ 𝓝 (1 : G) := Iff.rfl

/-- Every compact symmetric unit neighborhood belongs to $\mathcal{K}_{s0}(G)$. -/
theorem IsCompactSymmNhdsOne.mem_symmUnitCompactSets {G : Type*} [One G] [Inv G]
    [TopologicalSpace G] {B : Set G} (hB : IsCompactSymmNhdsOne B) :
    B ∈ symmUnitCompactSets G :=
  ⟨hB.1, hB.2.1, mem_of_mem_nhds hB.2.2⟩

/-- Every compact symmetric unit neighborhood has strictly positive Haar measure, hence belongs to
$\mathcal{K}_p(m)$. -/
theorem IsCompactSymmNhdsOne.mem_posCompactSets {G : Type*} [Group G] [TopologicalSpace G]
    [MeasurableSpace G] {m : Measure G} [m.IsHaarMeasure] {B : Set G}
    (hB : IsCompactSymmNhdsOne B) :
    B ∈ posCompactSets m :=
  ⟨hB.1, m.measure_pos_of_mem_nhds hB.2.2⟩

/-- The pointwise square $B \cdot B$ of a compact symmetric unit neighborhood is again a compact
symmetric unit neighborhood. -/
theorem IsCompactSymmNhdsOne.sq {G : Type*} [Group G] [TopologicalSpace G] [ContinuousMul G]
    {B : Set G} (hB : IsCompactSymmNhdsOne B) :
    IsCompactSymmNhdsOne (B * B) := by
  have hmem := sq_mem_symmUnitCompactSets hB.mem_symmUnitCompactSets
  refine ⟨hmem.1, hmem.2.1, mem_of_superset hB.2.2 fun x hx ↦ ?_⟩
  exact ⟨x, hx, 1, mem_of_mem_nhds hB.2.2, mul_one x⟩

/-- Every neighborhood $U$ of $1$ in a locally compact topological group contains a compact
symmetric unit neighborhood $B \subseteq U$. -/
theorem exists_isCompactSymmNhdsOne_subset {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [LocallyCompactSpace G] {U : Set G} (hU : U ∈ 𝓝 (1 : G)) :
    ∃ B : Set G, IsCompactSymmNhdsOne B ∧ B ⊆ U := by
  have hW : U ∩ U⁻¹ ∈ 𝓝 (1 : G) := inter_mem hU (inv_mem_nhds_one G hU)
  obtain ⟨K, hK1, hKW, hKc⟩ := LocallyCompactSpace.local_compact_nhds (1 : G) (U ∩ U⁻¹) hW
  refine ⟨K ∪ K⁻¹, ⟨hKc.union hKc.inv, ?_, mem_of_superset hK1 subset_union_left⟩, ?_⟩
  · rw [union_inv, inv_inv, union_comm]
  · refine union_subset (hKW.trans inter_subset_left) ?_
    intro x hx
    have hx' : x⁻¹ ∈ U ∩ U⁻¹ := hKW hx
    simpa using hx'.2

/-- Every neighborhood $U$ of $1$ in a locally compact topological group contains a compact
symmetric unit neighborhood $B$ satisfying $B \cdot B \subseteq U$. -/
theorem exists_isCompactSymmNhdsOne_sq_subset {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [LocallyCompactSpace G] {U : Set G} (hU : U ∈ 𝓝 (1 : G)) :
    ∃ B : Set G, IsCompactSymmNhdsOne B ∧ B * B ⊆ U := by
  obtain ⟨V, hV1, hVV⟩ := exists_nhds_one_split hU
  obtain ⟨B, hB, hBV⟩ := exists_isCompactSymmNhdsOne_subset hV1
  exact ⟨B, hB, (mul_subset_mul hBV hBV).trans (mul_subset_iff.mpr hVV)⟩

end SymmUnitCompactSets

/-! ### 2. Point counting measure and point-set properties -/

section PointMeasure

/-- The point counting measure $\nu_\Lambda = \sum_{x \in \Lambda} \delta_x$ associated to a subset
$\Lambda \subseteq G$. -/
noncomputable def pointMeasure {G : Type*} [MeasurableSpace G] (Λ : Set G) : Measure G :=
  Measure.sum (fun x : Λ ↦ Measure.dirac (x : G))

/-- Definitional equality for `pointMeasure`. -/
theorem pointMeasure_def {G : Type*} [MeasurableSpace G] (Λ : Set G) :
    pointMeasure Λ = Measure.sum (fun x : Λ ↦ Measure.dirac (x : G)) := by rfl

@[simp]
theorem pointMeasure_empty {G : Type*} [MeasurableSpace G] :
    pointMeasure (∅ : Set G) = 0 := by
  simp [pointMeasure]

private lemma tsum_subtype_indicator_eq_encard {G : Type*} (Λ A : Set G) :
    (∑' x : Λ, A.indicator (1 : G → ℝ≥0∞) (x : G)) = (Λ ∩ A).encard := by
  have hind : (fun x : Λ ↦ A.indicator (1 : G → ℝ≥0∞) (x : G)) =
      {x : Λ | (x : G) ∈ A}.indicator (1 : Λ → ℝ≥0∞) := by
    ext x
    by_cases hx : (x : G) ∈ A <;> simp [hx]
  have himg : Subtype.val '' {x : Λ | (x : G) ∈ A} = Λ ∩ A := by
    ext y
    exact ⟨fun ⟨x, hxA, hxy⟩ ↦ ⟨hxy ▸ x.2, hxy ▸ hxA⟩,
      fun ⟨hyΛ, hyA⟩ ↦ ⟨⟨y, hyΛ⟩, hyA, rfl⟩⟩
  rw [hind, ← tsum_subtype {x : Λ | (x : G) ∈ A} (1 : Λ → ℝ≥0∞)]
  simp only [Pi.one_apply, ENNReal.tsum_set_one]
  rw [← himg, Subtype.val_injective.encard_image]

private lemma encard_inter_le_pointMeasure_apply {G : Type*} [MeasurableSpace G]
    (Λ A : Set G) :
    ((Λ ∩ A).encard : ℝ≥0∞) ≤ pointMeasure Λ A := by
  rw [← tsum_subtype_indicator_eq_encard, pointMeasure]
  exact (tsum_le_tsum fun _ : Λ ↦ Measure.le_dirac_apply).trans (Measure.le_sum_apply _ _)

@[simp]
theorem pointMeasure_apply {G : Type*} [MeasurableSpace G] (Λ : Set G) {A : Set G}
    (hA : MeasurableSet A) :
    pointMeasure Λ A = (Λ ∩ A).encard := by
  rw [pointMeasure, Measure.sum_apply _ hA]
  simp_rw [Measure.dirac_apply' _ hA]
  exact tsum_subtype_indicator_eq_encard Λ A

/-- Monotonicity of `pointMeasure` with respect to set inclusion $\Lambda_1 \subseteq \Lambda_2$. -/
theorem pointMeasure_mono {G : Type*} [MeasurableSpace G] {Λ₁ Λ₂ : Set G} (h : Λ₁ ⊆ Λ₂) :
    pointMeasure Λ₁ ≤ pointMeasure Λ₂ :=
  Measure.le_iff.mpr fun s hs ↦ by
    rw [pointMeasure_apply Λ₁ hs, pointMeasure_apply Λ₂ hs]
    exact ENat.toENNReal_mono (encard_le_encard (inter_subset_inter_left s h))

/-- A subset $\Lambda \subseteq G$ is **locally finite** if $\Lambda \cap K$ is finite for every
compact set $K \subseteq G$. -/
def IsLocallyFiniteSet {G : Type*} [TopologicalSpace G] (Λ : Set G) : Prop :=
  ∀ K : Set G, IsCompact K → (Λ ∩ K).Finite

/-- Definitional characterization of `IsLocallyFiniteSet`. -/
theorem isLocallyFiniteSet_def {G : Type*} [TopologicalSpace G] (Λ : Set G) :
    IsLocallyFiniteSet Λ ↔ ∀ K : Set G, IsCompact K → (Λ ∩ K).Finite := Iff.rfl

@[simp, grind =]
theorem isLocallyFiniteSet_iff {G : Type*} [TopologicalSpace G] {Λ : Set G} :
    IsLocallyFiniteSet Λ ↔ ∀ K : Set G, IsCompact K → (Λ ∩ K).Finite := Iff.rfl

/-- If $\Lambda \subseteq G$ is locally finite in a Hausdorff Borel space, then `pointMeasure Λ`
assigns finite measure to every compact set. -/
theorem IsLocallyFiniteSet.isFiniteMeasureOnCompacts_pointMeasure {G : Type*}
    [TopologicalSpace G] [T2Space G] [MeasurableSpace G] [BorelSpace G] {Λ : Set G}
    (hΛ : IsLocallyFiniteSet Λ) :
    IsFiniteMeasureOnCompacts (pointMeasure Λ) where
  lt_top_of_isCompact K hK := by
    rw [pointMeasure_apply Λ hK.isClosed.measurableSet]
    exact ENat.toENNReal_lt_top.mpr ((hΛ K hK).encard_lt_top)

/-- On a locally compact Hausdorff Borel space, for any locally finite set $\Lambda \subseteq G$
and any subset $A \subseteq G$, there exists an open neighborhood $U \supseteq A$ such that
$\Lambda \cap U = \Lambda \cap A$. -/
private lemma IsLocallyFiniteSet.exists_isOpen_superset_inter_eq {G : Type*} [TopologicalSpace G]
    [LocallyCompactSpace G] [T2Space G] {Λ : Set G} (hΛ : IsLocallyFiniteSet Λ) (A : Set G) :
    ∃ U : Set G, A ⊆ U ∧ IsOpen U ∧ Λ ∩ U = Λ ∩ A := by
  choose K hKc hKx using fun x : G ↦ exists_compact_mem_nhds x
  let V : G → Set G := fun x ↦ interior (K x) \ ((Λ ∩ K x) \ {x})
  have hVopen : ∀ x : G, IsOpen (V x) := fun x ↦
    isOpen_interior.sdiff (((hΛ (K x) (hKc x)).sdiff).isClosed)
  have hxV : ∀ x : G, x ∈ V x := fun x ↦
    ⟨mem_interior_iff_mem_nhds.mpr (hKx x), fun h ↦ h.2 rfl⟩
  have hVinter : ∀ x y : G, y ∈ Λ → y ∈ V x → y = x := by
    intro x y hyΛ hyV
    by_contra hyx
    exact hyV.2 ⟨⟨hyΛ, interior_subset hyV.1⟩, hyx⟩
  refine ⟨⋃ x ∈ A, V x, fun x hx ↦ mem_biUnion hx (hxV x), isOpen_biUnion fun x _ ↦ hVopen x, ?_⟩
  refine Subset.antisymm ?_ (inter_subset_inter_right Λ fun x hx ↦ mem_biUnion hx (hxV x))
  rintro y ⟨hyΛ, hyU⟩
  obtain ⟨x, hxA, hyV⟩ := mem_iUnion₂.mp hyU
  exact ⟨hyΛ, (hVinter x y hyΛ hyV) ▸ hxA⟩

/-- On a locally compact Hausdorff Borel space, if $\Lambda \subseteq G$ is locally finite, then
`pointMeasure Λ A = (Λ ∩ A).encard` holds for **every** subset $A \subseteq G$, without any
measurability assumption on $A$. -/
theorem IsLocallyFiniteSet.pointMeasure_apply_eq_encard {G : Type*} [TopologicalSpace G]
    [LocallyCompactSpace G] [T2Space G] [MeasurableSpace G] [BorelSpace G] {Λ : Set G}
    (hΛ : IsLocallyFiniteSet Λ) (A : Set G) :
    pointMeasure Λ A = (Λ ∩ A).encard := by
  refine le_antisymm ?_ (encard_inter_le_pointMeasure_apply Λ A)
  obtain ⟨U, hAU, hUopen, hΛU⟩ := hΛ.exists_isOpen_superset_inter_eq A
  calc pointMeasure Λ A ≤ pointMeasure Λ U := measure_mono hAU
    _ = (Λ ∩ U).encard := pointMeasure_apply Λ hUopen.measurableSet
    _ = (Λ ∩ A).encard := by rw [hΛU]

/-- On a locally compact Hausdorff Borel space, the point counting measure `pointMeasure Λ` of any
locally finite set $\Lambda \subseteq G$ is outer regular. -/
theorem IsLocallyFiniteSet.outerRegular_pointMeasure {G : Type*} [TopologicalSpace G]
    [LocallyCompactSpace G] [T2Space G] [MeasurableSpace G] [BorelSpace G] {Λ : Set G}
    (hΛ : IsLocallyFiniteSet Λ) :
    (pointMeasure Λ).OuterRegular where
  outerRegular A _hA r hr := by
    obtain ⟨U, hAU, hUopen, hΛU⟩ := hΛ.exists_isOpen_superset_inter_eq A
    refine ⟨U, hAU, hUopen, ?_⟩
    rwa [hΛ.pointMeasure_apply_eq_encard U, hΛU, ← hΛ.pointMeasure_apply_eq_encard A]

/-- On a locally compact Hausdorff Borel space, the point counting measure `pointMeasure Λ` of any
locally finite set $\Lambda \subseteq G$ is Radon regular (`Measure.Regular`). -/
theorem IsLocallyFiniteSet.regular_pointMeasure {G : Type*} [TopologicalSpace G]
    [LocallyCompactSpace G] [T2Space G] [MeasurableSpace G] [BorelSpace G] {Λ : Set G}
    (hΛ : IsLocallyFiniteSet Λ) :
    (pointMeasure Λ).Regular := by
  have : IsFiniteMeasureOnCompacts (pointMeasure Λ) := hΛ.isFiniteMeasureOnCompacts_pointMeasure
  have : (pointMeasure Λ).OuterRegular := hΛ.outerRegular_pointMeasure
  have : ∀ x : Λ, (Measure.dirac (x : G)).InnerRegular := fun x ↦
    ⟨fun A hA r hr ↦ by
      rw [Measure.dirac_apply' (x : G) hA] at hr
      by_cases hx : (x : G) ∈ A
      · refine ⟨{(x : G)}, singleton_subset_iff.mpr hx, isCompact_singleton, ?_⟩
        simpa [hx] using hr
      · simp [hx] at hr⟩
  have : (pointMeasure Λ).InnerRegular := by rw [pointMeasure]; infer_instance
  exact { innerRegular := fun U hU r hr ↦
    MeasurableSet.exists_lt_isCompact (μ := pointMeasure Λ) hU.measurableSet hr }

end PointMeasure

section PointSetPredicates

/-- A subset $\Lambda \subseteq G$ is **right weakly uniformly discrete** (right relatively
separated) if there exist a compact symmetric unit neighborhood $B$ and $N \in \mathbb{N}$ such
that $\mathrm{card}(\Lambda \cap B x) \le N$ for every $x \in G$. -/
def IsRightWeaklyUniformlyDiscrete {G : Type*} [Group G] [TopologicalSpace G] (Λ : Set G) : Prop :=
  ∃ B : Set G, IsCompactSymmNhdsOne B ∧ ∃ N : ℕ, ∀ x : G, (Λ ∩ (B * {x})).encard ≤ N

/-- Definitional characterization of `IsRightWeaklyUniformlyDiscrete`. -/
theorem isRightWeaklyUniformlyDiscrete_def {G : Type*} [Group G] [TopologicalSpace G]
    (Λ : Set G) :
    IsRightWeaklyUniformlyDiscrete Λ ↔
      ∃ B : Set G, IsCompactSymmNhdsOne B ∧ ∃ N : ℕ, ∀ x : G, (Λ ∩ (B * {x})).encard ≤ N := Iff.rfl

@[simp, grind =] theorem isRightWeaklyUniformlyDiscrete_iff {G : Type*} [Group G]
    [TopologicalSpace G] {Λ : Set G} :
    IsRightWeaklyUniformlyDiscrete Λ ↔
      ∃ B : Set G, IsCompactSymmNhdsOne B ∧ ∃ N : ℕ, ∀ x : G, (Λ ∩ (B * {x})).encard ≤ N := Iff.rfl

/-- Every right weakly uniformly discrete subset of a topological group is locally finite. -/
theorem IsRightWeaklyUniformlyDiscrete.isLocallyFiniteSet {G : Type*} [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] {Λ : Set G}
    (hΛ : IsRightWeaklyUniformlyDiscrete Λ) :
    IsLocallyFiniteSet Λ := by
  obtain ⟨B, hB, N, hN⟩ := hΛ
  obtain ⟨V, hVB, hVopen, h1V⟩ := mem_nhds_iff.mp hB.2.2
  intro K hK
  obtain ⟨t, ht⟩ := hK.elim_finite_subcover (fun x : G ↦ V * {x})
    (fun _ ↦ hVopen.mul_right) (fun x _ ↦ mem_iUnion.mpr ⟨x, ⟨1, h1V, x, rfl, one_mul x⟩⟩)
  have hsub : Λ ∩ K ⊆ ⋃ x ∈ t, Λ ∩ (B * {x}) := by
    intro y ⟨hyΛ, hyK⟩
    obtain ⟨x, hxt, hyVx⟩ := mem_iUnion₂.mp (ht hyK)
    exact mem_biUnion hxt ⟨hyΛ, mul_subset_mul_right hVB hyVx⟩
  refine (t.finite_toSet.biUnion fun x _ ↦ ?_).subset hsub
  exact encard_lt_top_iff.mp ((hN x).trans_lt (ENat.natCast_lt_top N))

/-- A subset $\Lambda \subseteq G$ is **right uniformly discrete** (right separated) if there
exists a unit neighborhood $U \in \mathcal{N}(1)$ such that $\Lambda \cap U x$ has at most one
element for every $x \in G$. -/
def IsRightUniformlyDiscrete {G : Type*} [Group G] [TopologicalSpace G] (Λ : Set G) : Prop :=
  ∃ U ∈ 𝓝 (1 : G), ∀ x : G, (Λ ∩ (U * {x})).Subsingleton

/-- Definitional characterization of `IsRightUniformlyDiscrete`. -/
theorem isRightUniformlyDiscrete_def {G : Type*} [Group G] [TopologicalSpace G] (Λ : Set G) :
    IsRightUniformlyDiscrete Λ ↔ ∃ U ∈ 𝓝 (1 : G), ∀ x : G, (Λ ∩ (U * {x})).Subsingleton := Iff.rfl

@[simp, grind =] theorem isRightUniformlyDiscrete_iff {G : Type*} [Group G] [TopologicalSpace G]
    {Λ : Set G} :
    IsRightUniformlyDiscrete Λ ↔ ∃ U ∈ 𝓝 (1 : G), ∀ x : G, (Λ ∩ (U * {x})).Subsingleton := Iff.rfl

/-- On a locally compact topological group, right uniform discreteness implies right weak uniform
discreteness (with multiplicity bound $N = 1$). -/
theorem IsRightUniformlyDiscrete.isRightWeaklyUniformlyDiscrete {G : Type*} [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G] {Λ : Set G}
    (hΛ : IsRightUniformlyDiscrete Λ) :
    IsRightWeaklyUniformlyDiscrete Λ := by
  obtain ⟨U, hU, hsub⟩ := hΛ
  obtain ⟨B, hB, hBU⟩ := exists_isCompactSymmNhdsOne_subset hU
  refine ⟨B, hB, 1, fun x ↦ ?_⟩
  have hss : (Λ ∩ (B * {x})).Subsingleton :=
    (hsub x).anti (inter_subset_inter_right Λ (mul_subset_mul_right hBU))
  simpa using encard_le_one_iff_subsingleton.mpr hss

/-- A subset $\Lambda \subseteq G$ is **left uniformly discrete** (left separated) if there exists
a unit neighborhood $U \in \mathcal{N}(1)$ such that $\Lambda \cap x U$ has at most one element for
every $x \in G$. -/
def IsLeftUniformlyDiscrete {G : Type*} [Group G] [TopologicalSpace G] (Λ : Set G) : Prop :=
  ∃ U ∈ 𝓝 (1 : G), ∀ x : G, (Λ ∩ ({x} * U)).Subsingleton

/-- Definitional characterization of `IsLeftUniformlyDiscrete`. -/
theorem isLeftUniformlyDiscrete_def {G : Type*} [Group G] [TopologicalSpace G] (Λ : Set G) :
    IsLeftUniformlyDiscrete Λ ↔ ∃ U ∈ 𝓝 (1 : G), ∀ x : G, (Λ ∩ ({x} * U)).Subsingleton := Iff.rfl

@[simp, grind =] theorem isLeftUniformlyDiscrete_iff {G : Type*} [Group G] [TopologicalSpace G]
    {Λ : Set G} :
    IsLeftUniformlyDiscrete Λ ↔ ∃ U ∈ 𝓝 (1 : G), ∀ x : G, (Λ ∩ ({x} * U)).Subsingleton := Iff.rfl

/-- Left uniform discreteness of $\Lambda$ is equivalent to right uniform discreteness of
$\Lambda^{-1}$. -/
theorem isLeftUniformlyDiscrete_iff_inv {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] {Λ : Set G} :
    IsLeftUniformlyDiscrete Λ ↔ IsRightUniformlyDiscrete Λ⁻¹ := by
  constructor
  · rintro ⟨U, hU, hsub⟩
    refine ⟨U⁻¹, inv_mem_nhds_one G hU, fun x y hy z hz ↦ ?_⟩
    have hy' : y⁻¹ ∈ Λ ∩ ({x⁻¹} * U) := by
      refine ⟨hy.1, ?_⟩
      obtain ⟨u, hu, hyu⟩ := mem_mul_singleton_iff.mp hy.2
      exact ⟨x⁻¹, rfl, u⁻¹, by simpa using hu, by rw [← hyu]; group⟩
    have hz' : z⁻¹ ∈ Λ ∩ ({x⁻¹} * U) := by
      refine ⟨hz.1, ?_⟩
      obtain ⟨u, hu, hzu⟩ := mem_mul_singleton_iff.mp hz.2
      exact ⟨x⁻¹, rfl, u⁻¹, by simpa using hu, by rw [← hzu]; group⟩
    exact inv_injective (hsub x⁻¹ hy' hz')
  · rintro ⟨U, hU, hsub⟩
    refine ⟨U⁻¹, inv_mem_nhds_one G hU, fun x y hy z hz ↦ ?_⟩
    have hy' : y⁻¹ ∈ Λ⁻¹ ∩ (U * {x⁻¹}) := by
      refine ⟨by simpa using hy.1, ?_⟩
      obtain ⟨u, hu, hyu⟩ := mem_singleton_mul_iff.mp hy.2
      exact ⟨u⁻¹, by simpa using hu, x⁻¹, rfl, by rw [← hyu]; group⟩
    have hz' : z⁻¹ ∈ Λ⁻¹ ∩ (U * {x⁻¹}) := by
      refine ⟨by simpa using hz.1, ?_⟩
      obtain ⟨u, hu, hzu⟩ := mem_singleton_mul_iff.mp hz.2
      exact ⟨u⁻¹, by simpa using hu, x⁻¹, rfl, by rw [← hzu]; group⟩
    exact inv_injective (hsub x⁻¹ hy' hz')

/-- A subset $\Lambda \subseteq G$ is **right relatively dense** if there exists a compact set
$K \subseteq G$ such that $\Lambda \cap K x$ is nonempty for every $x \in G$. -/
def IsRightRelativelyDense {G : Type*} [Group G] [TopologicalSpace G] (Λ : Set G) : Prop :=
  ∃ K : Set G, IsCompact K ∧ ∀ x : G, (Λ ∩ (K * {x})).Nonempty

/-- Definitional characterization of `IsRightRelativelyDense`. -/
theorem isRightRelativelyDense_def {G : Type*} [Group G] [TopologicalSpace G] (Λ : Set G) :
    IsRightRelativelyDense Λ ↔ ∃ K : Set G, IsCompact K ∧ ∀ x : G, (Λ ∩ (K * {x})).Nonempty :=
  Iff.rfl

@[simp, grind =] theorem isRightRelativelyDense_iff {G : Type*} [Group G] [TopologicalSpace G]
    {Λ : Set G} :
    IsRightRelativelyDense Λ ↔ ∃ K : Set G, IsCompact K ∧ ∀ x : G, (Λ ∩ (K * {x})).Nonempty :=
  Iff.rfl

/-- A subset $\Lambda \subseteq G$ is **left relatively dense** if there exists a compact set
$K \subseteq G$ such that $\Lambda \cap x K$ is nonempty for every $x \in G$. -/
def IsLeftRelativelyDense {G : Type*} [Group G] [TopologicalSpace G] (Λ : Set G) : Prop :=
  ∃ K : Set G, IsCompact K ∧ ∀ x : G, (Λ ∩ ({x} * K)).Nonempty

/-- Definitional characterization of `IsLeftRelativelyDense`. -/
theorem isLeftRelativelyDense_def {G : Type*} [Group G] [TopologicalSpace G] (Λ : Set G) :
    IsLeftRelativelyDense Λ ↔ ∃ K : Set G, IsCompact K ∧ ∀ x : G, (Λ ∩ ({x} * K)).Nonempty :=
  Iff.rfl

@[simp, grind =] theorem isLeftRelativelyDense_iff {G : Type*} [Group G] [TopologicalSpace G]
    {Λ : Set G} :
    IsLeftRelativelyDense Λ ↔ ∃ K : Set G, IsCompact K ∧ ∀ x : G, (Λ ∩ ({x} * K)).Nonempty :=
  Iff.rfl

/-- Left relative denseness of $\Lambda$ is equivalent to right relative denseness of
$\Lambda^{-1}$. -/
theorem isLeftRelativelyDense_iff_inv {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] {Λ : Set G} :
    IsLeftRelativelyDense Λ ↔ IsRightRelativelyDense Λ⁻¹ := by
  constructor
  · rintro ⟨K, hK, hdense⟩
    refine ⟨K⁻¹, hK.inv, fun x ↦ ?_⟩
    obtain ⟨y, hyΛ, _, rfl, k, hk, rfl⟩ := hdense x⁻¹
    refine ⟨(x⁻¹ * k)⁻¹, by simpa using hyΛ, k⁻¹, by simpa using hk, x, rfl, by group⟩
  · rintro ⟨K, hK, hdense⟩
    refine ⟨K⁻¹, hK.inv, fun x ↦ ?_⟩
    obtain ⟨y, hyΛ, k, hk, _, rfl, rfl⟩ := hdense x⁻¹
    refine ⟨(k * x⁻¹)⁻¹, by simpa using hyΛ, x, rfl, k⁻¹, by simpa using hk, by group⟩

end PointSetPredicates

/-! ### 3. Delone measures and translation-boundedness characterizations -/

section DeloneMeasures

/-- A measure $\nu$ on a topological group $G$ is **upper translation bounded** if there exist
$C_u \ge 0$ and a compact symmetric unit neighborhood $B_u \subseteq G$ such that
$\nu(B_u x) \le C_u$ for all $x \in G$. -/
def IsUpperTranslationBounded {G : Type*} [Group G] [TopologicalSpace G] [MeasurableSpace G]
    (ν : Measure G) : Prop :=
  ∃ C_u : ℝ, 0 ≤ C_u ∧ ∃ B_u : Set G, IsCompactSymmNhdsOne B_u ∧
    ∀ x : G, ν (B_u * {x}) ≤ ENNReal.ofReal C_u

/-- Definitional characterization of `IsUpperTranslationBounded`. -/
theorem isUpperTranslationBounded_def {G : Type*} [Group G] [TopologicalSpace G]
    [MeasurableSpace G] (ν : Measure G) :
    IsUpperTranslationBounded ν ↔
      ∃ C_u : ℝ, 0 ≤ C_u ∧ ∃ B_u : Set G, IsCompactSymmNhdsOne B_u ∧
        ∀ x : G, ν (B_u * {x}) ≤ ENNReal.ofReal C_u := Iff.rfl

@[simp, grind =] theorem isUpperTranslationBounded_iff {G : Type*} [Group G] [TopologicalSpace G]
    [MeasurableSpace G] {ν : Measure G} :
    IsUpperTranslationBounded ν ↔
      ∃ C_u : ℝ, 0 ≤ C_u ∧ ∃ B_u : Set G, IsCompactSymmNhdsOne B_u ∧
        ∀ x : G, ν (B_u * {x}) ≤ ENNReal.ofReal C_u := Iff.rfl

/-- A measure $\nu$ on a topological group $G$ is **lower translation bounded** if there exist
$C_l > 0$ and a compact symmetric unit neighborhood $B_l \subseteq G$ such that
$C_l \le \nu(B_l x)$ for all $x \in G$. -/
def IsLowerTranslationBounded {G : Type*} [Group G] [TopologicalSpace G] [MeasurableSpace G]
    (ν : Measure G) : Prop :=
  ∃ C_l : ℝ, 0 < C_l ∧ ∃ B_l : Set G, IsCompactSymmNhdsOne B_l ∧
    ∀ x : G, ENNReal.ofReal C_l ≤ ν (B_l * {x})

/-- Definitional characterization of `IsLowerTranslationBounded`. -/
theorem isLowerTranslationBounded_def {G : Type*} [Group G] [TopologicalSpace G]
    [MeasurableSpace G] (ν : Measure G) :
    IsLowerTranslationBounded ν ↔
      ∃ C_l : ℝ, 0 < C_l ∧ ∃ B_l : Set G, IsCompactSymmNhdsOne B_l ∧
        ∀ x : G, ENNReal.ofReal C_l ≤ ν (B_l * {x}) := Iff.rfl

@[simp, grind =] theorem isLowerTranslationBounded_iff {G : Type*} [Group G] [TopologicalSpace G]
    [MeasurableSpace G] {ν : Measure G} :
    IsLowerTranslationBounded ν ↔
      ∃ C_l : ℝ, 0 < C_l ∧ ∃ B_l : Set G, IsCompactSymmNhdsOne B_l ∧
        ∀ x : G, ENNReal.ofReal C_l ≤ ν (B_l * {x}) := Iff.rfl

/-- A measure $\nu$ on a topological group $G$ is a **Delone measure** if it is both upper
translation bounded and lower translation bounded. -/
def IsDeloneMeasure {G : Type*} [Group G] [TopologicalSpace G] [MeasurableSpace G]
    (ν : Measure G) : Prop :=
  IsUpperTranslationBounded ν ∧ IsLowerTranslationBounded ν

/-- Definitional characterization of `IsDeloneMeasure`. -/
theorem isDeloneMeasure_def {G : Type*} [Group G] [TopologicalSpace G] [MeasurableSpace G]
    (ν : Measure G) :
    IsDeloneMeasure ν ↔ IsUpperTranslationBounded ν ∧ IsLowerTranslationBounded ν := Iff.rfl

@[simp, grind =] theorem isDeloneMeasure_iff {G : Type*} [Group G] [TopologicalSpace G]
    [MeasurableSpace G] {ν : Measure G} :
    IsDeloneMeasure ν ↔ IsUpperTranslationBounded ν ∧ IsLowerTranslationBounded ν := Iff.rfl

/-- Projection from `IsDeloneMeasure` to `IsUpperTranslationBounded`. -/
theorem IsDeloneMeasure.isUpperTranslationBounded {G : Type*} [Group G] [TopologicalSpace G]
    [MeasurableSpace G] {ν : Measure G} (hν : IsDeloneMeasure ν) :
    IsUpperTranslationBounded ν := hν.1

/-- Projection from `IsDeloneMeasure` to `IsLowerTranslationBounded`. -/
theorem IsDeloneMeasure.isLowerTranslationBounded {G : Type*} [Group G] [TopologicalSpace G]
    [MeasurableSpace G] {ν : Measure G} (hν : IsDeloneMeasure ν) :
    IsLowerTranslationBounded ν :=
  hν.2

private lemma exists_upper_bound_of_nhds_one_of_isCompact {G : Type*} [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] [MeasurableSpace G] {ν : Measure G}
    {B : Set G} (hB : B ∈ 𝓝 (1 : G)) {C₀ : ℝ} (hC₀ : 0 ≤ C₀)
    (hbound : ∀ x : G, ν (B * {x}) ≤ ENNReal.ofReal C₀) {K : Set G} (hK : IsCompact K) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : G, ν (K * {x}) ≤ ENNReal.ofReal C := by
  obtain ⟨V, hVB, hVopen, h1V⟩ := mem_nhds_iff.mp hB
  obtain ⟨t, ht⟩ := hK.elim_finite_subcover (fun y : G ↦ V * {y})
    (fun _ ↦ hVopen.mul_right) (fun y _ ↦ mem_iUnion.mpr ⟨y, ⟨1, h1V, y, rfl, one_mul y⟩⟩)
  refine ⟨(t.card : ℝ) * C₀, mul_nonneg (Nat.cast_nonneg _) hC₀, fun x ↦ ?_⟩
  have hKx : K * {x} ⊆ ⋃ y ∈ t, B * {y * x} := by
    intro z hz
    obtain ⟨k, hk, hzk⟩ := mem_mul_singleton_iff.mp hz
    obtain ⟨y, hyt, hyk⟩ := mem_iUnion₂.mp (ht hk)
    obtain ⟨v, hv, hvy⟩ := mem_mul_singleton_iff.mp hyk
    exact mem_biUnion hyt ⟨v, hVB hv, y * x, rfl, by rw [← hzk, ← hvy, mul_assoc]⟩
  calc ν (K * {x}) ≤ ν (⋃ y ∈ t, B * {y * x}) := measure_mono hKx
    _ ≤ ∑ y ∈ t, ν (B * {y * x}) := measure_biUnion_finset_le t _
    _ ≤ ∑ _y ∈ t, ENNReal.ofReal C₀ := Finset.sum_le_sum fun y _ ↦ hbound (y * x)
    _ = (t.card : ℝ≥0∞) * ENNReal.ofReal C₀ := by simp
    _ = ENNReal.ofReal ((t.card : ℝ) * C₀) := by
      rw [ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]

/-- On a locally compact topological group, a measure $\nu$ is upper translation bounded if and
only if right translates of every compact set have uniformly bounded $\nu$-measure. -/
theorem isUpperTranslationBounded_iff_forall_isCompact {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [LocallyCompactSpace G] [MeasurableSpace G] {ν : Measure G} :
    IsUpperTranslationBounded ν ↔
      ∀ K : Set G, IsCompact K → ∃ C : ℝ, 0 ≤ C ∧ ∀ x : G, ν (K * {x}) ≤ ENNReal.ofReal C := by
  constructor
  · rintro ⟨C₀, hC₀, B_u, hBu, hbound⟩ K hK
    exact exists_upper_bound_of_nhds_one_of_isCompact hBu.2.2 hC₀ hbound hK
  · intro h
    obtain ⟨B_u, hBu, -⟩ := exists_isCompactSymmNhdsOne_subset (univ_mem : (univ : Set G) ∈ 𝓝 1)
    obtain ⟨C, hC, hbound⟩ := h B_u hBu.1
    exact ⟨C, hC, B_u, hBu, hbound⟩

/-- If $\nu$ is upper translation bounded, there exist $C_u \ge 0$ and a compact symmetric unit
neighborhood $B_u$ such that $\nu(B_u^2 x) \le C_u$ for all $x \in G$. -/
theorem IsUpperTranslationBounded.exists_sq_le {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [MeasurableSpace G] {ν : Measure G} (hν : IsUpperTranslationBounded ν) :
    ∃ C_u : ℝ, 0 ≤ C_u ∧ ∃ B_u : Set G, IsCompactSymmNhdsOne B_u ∧
      ∀ x : G, ν ((B_u * B_u) * {x}) ≤ ENNReal.ofReal C_u := by
  obtain ⟨C₀, hC₀, B_u, hBu, hbound⟩ := hν
  obtain ⟨C, hC, hsq⟩ := exists_upper_bound_of_nhds_one_of_isCompact hBu.2.2 hC₀ hbound
    (hBu.1.mul hBu.1)
  exact ⟨C, hC, B_u, hBu, hsq⟩

/-- Every upper translation bounded measure on a topological group is locally finite (assigns
finite measure to all compact subsets). -/
theorem IsUpperTranslationBounded.isFiniteMeasureOnCompacts {G : Type*} [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] [MeasurableSpace G] {ν : Measure G}
    (hν : IsUpperTranslationBounded ν) :
    IsFiniteMeasureOnCompacts ν where
  lt_top_of_isCompact K hK := by
    obtain ⟨C₀, hC₀, B_u, hBu, hbound⟩ := hν
    obtain ⟨C, _, hKbound⟩ := exists_upper_bound_of_nhds_one_of_isCompact hBu.2.2 hC₀ hbound hK
    have hK1 : K * {(1 : G)} = K := by simp
    exact (hK1 ▸ hKbound 1).trans_lt ENNReal.ofReal_lt_top

/-- On a Hausdorff Borel topological group, the point counting measure `pointMeasure Λ` is upper
translation bounded if and only if $\Lambda$ is right weakly uniformly discrete. -/
theorem isUpperTranslationBounded_pointMeasure_iff {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [T2Space G] [MeasurableSpace G] [BorelSpace G] {Λ : Set G} :
    IsUpperTranslationBounded (pointMeasure Λ) ↔ IsRightWeaklyUniformlyDiscrete Λ := by
  constructor
  · rintro ⟨C_u, _, B_u, hBu, hbound⟩
    refine ⟨B_u, hBu, ⌈C_u⌉₊, fun x ↦ ?_⟩
    have hm : MeasurableSet (B_u * {x}) := (hBu.1.mul isCompact_singleton).isClosed.measurableSet
    have hx : ((Λ ∩ (B_u * {x})).encard : ℝ≥0∞) ≤ (⌈C_u⌉₊ : ℝ≥0∞) := by
      calc ((Λ ∩ (B_u * {x})).encard : ℝ≥0∞)
        _ = pointMeasure Λ (B_u * {x}) := (pointMeasure_apply Λ hm).symm
        _ ≤ ENNReal.ofReal C_u := hbound x
        _ ≤ ENNReal.ofReal (⌈C_u⌉₊ : ℝ) := ENNReal.ofReal_le_ofReal (Nat.le_ceil C_u)
        _ = (⌈C_u⌉₊ : ℝ≥0∞) := ENNReal.ofReal_natCast ⌈C_u⌉₊
    exact ENat.toENNReal_le.mp (by simpa using hx)
  · rintro ⟨B, hB, N, hN⟩
    refine ⟨N, Nat.cast_nonneg N, B, hB, fun x ↦ ?_⟩
    have hm : MeasurableSet (B * {x}) := (hB.1.mul isCompact_singleton).isClosed.measurableSet
    rw [pointMeasure_apply Λ hm, ENNReal.ofReal_natCast]
    exact ENat.toENNReal_mono (hN x)

/-- On a locally compact Hausdorff Borel topological group, the point counting measure
`pointMeasure Λ` is lower translation bounded if and only if $\Lambda$ is right relatively
dense. -/
theorem isLowerTranslationBounded_pointMeasure_iff {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] [MeasurableSpace G]
    [BorelSpace G] {Λ : Set G} :
    IsLowerTranslationBounded (pointMeasure Λ) ↔ IsRightRelativelyDense Λ := by
  constructor
  · rintro ⟨C_l, hCl, B_l, hBl, hbound⟩
    refine ⟨B_l, hBl.1, fun x ↦ ?_⟩
    have hm : MeasurableSet (B_l * {x}) := (hBl.1.mul isCompact_singleton).isClosed.measurableSet
    have hpos : (0 : ℝ≥0∞) < ((Λ ∩ (B_l * {x})).encard : ℝ≥0∞) := by
      calc (0 : ℝ≥0∞) < ENNReal.ofReal C_l := ENNReal.ofReal_pos.mpr hCl
        _ ≤ pointMeasure Λ (B_l * {x}) := hbound x
        _ = (Λ ∩ (B_l * {x})).encard := pointMeasure_apply Λ hm
    exact nonempty_of_encard_ne_zero fun h0 ↦ by
      rw [h0, ENat.toENNReal_zero] at hpos
      exact lt_irrefl 0 hpos
  · rintro ⟨K, hK, hdense⟩
    obtain ⟨B₀, hB₀, -⟩ := exists_isCompactSymmNhdsOne_subset (univ_mem : (univ : Set G) ∈ 𝓝 1)
    let B_l : Set G := B₀ ∪ (K ∪ K⁻¹)
    have hBl : IsCompactSymmNhdsOne B_l := by
      refine ⟨hB₀.1.union (hK.union hK.inv), ?_, mem_of_superset hB₀.2.2 subset_union_left⟩
      simp only [B_l, union_inv, inv_inv, hB₀.2.1]
      rw [union_comm K⁻¹ K]
    have hKsub : K ⊆ B_l := subset_union_of_subset_right subset_union_left B₀
    refine ⟨1, zero_lt_one, B_l, hBl, fun x ↦ ?_⟩
    have hm : MeasurableSet (B_l * {x}) := (hBl.1.mul isCompact_singleton).isClosed.measurableSet
    rw [pointMeasure_apply Λ hm, ENNReal.ofReal_one]
    have hne : (Λ ∩ (B_l * {x})).Nonempty :=
      (hdense x).mono (inter_subset_inter_right Λ (mul_subset_mul_right hKsub))
    have h1 : (1 : ℕ∞) ≤ (Λ ∩ (B_l * {x})).encard := one_le_encard_iff_nonempty.mpr hne
    simpa using ENat.toENNReal_mono h1

/-- On a locally compact Hausdorff Borel topological group, `pointMeasure Λ` is a Delone measure if
and only if $\Lambda$ is both right weakly uniformly discrete and right relatively dense (a weak
Delone set). -/
theorem isDeloneMeasure_pointMeasure_iff {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] [MeasurableSpace G]
    [BorelSpace G] {Λ : Set G} :
    IsDeloneMeasure (pointMeasure Λ) ↔
      IsRightWeaklyUniformlyDiscrete Λ ∧ IsRightRelativelyDense Λ := by
  rw [isDeloneMeasure_iff, isUpperTranslationBounded_pointMeasure_iff,
    isLowerTranslationBounded_pointMeasure_iff]

/-- Any Haar measure $m$ on a unimodular locally compact Borel topological group is a Delone
measure. -/
theorem isDeloneMeasure_haar {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [LocallyCompactSpace G] [MeasurableSpace G] [BorelSpace G] (m : Measure G)
    [m.IsHaarMeasure] [m.IsMulRightInvariant] :
    IsDeloneMeasure m := by
  obtain ⟨B, hB, -⟩ := exists_isCompactSymmNhdsOne_subset (univ_mem : (univ : Set G) ∈ 𝓝 1)
  have hBpos : 0 < m B := m.measure_pos_of_mem_nhds hB.2.2
  have hBtop : m B ≠ ⊤ := hB.1.measure_lt_top.ne
  have hcpos : 0 < (m B).toReal := ENNReal.toReal_pos hBpos.ne' hBtop
  have hBx : ∀ x : G, m (B * {x}) = ENNReal.ofReal (m B).toReal := by
    intro x
    rw [measure_mul_singleton m B x, ENNReal.ofReal_toReal hBtop]
  exact ⟨⟨(m B).toReal, hcpos.le, B, hB, fun x ↦ (hBx x).le⟩,
    ⟨(m B).toReal, hcpos, B, hB, fun x ↦ (hBx x).ge⟩⟩

/-- On a locally compact topological group, the zero measure is upper translation bounded. -/
theorem isUpperTranslationBounded_zero {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [LocallyCompactSpace G] [MeasurableSpace G] :
    IsUpperTranslationBounded (0 : Measure G) := by
  obtain ⟨B, hB, -⟩ := exists_isCompactSymmNhdsOne_subset (univ_mem : (univ : Set G) ∈ 𝓝 1)
  exact ⟨0, le_rfl, B, hB, fun _ ↦ by simp⟩

/-- The zero measure on any topological group is never lower translation bounded. -/
theorem not_isLowerTranslationBounded_zero {G : Type*} [Group G] [TopologicalSpace G]
    [MeasurableSpace G] :
    ¬ IsLowerTranslationBounded (0 : Measure G) := by
  rintro ⟨C_l, hCl, _, _, hbound⟩
  have h : ENNReal.ofReal C_l = 0 := nonpos_iff_eq_zero.mp (by simpa using hbound 1)
  exact not_le_of_gt hCl (ENNReal.ofReal_eq_zero.mp h)

/-- The zero measure on any topological group is never a Delone measure. -/
theorem not_isDeloneMeasure_zero {G : Type*} [Group G] [TopologicalSpace G]
    [MeasurableSpace G] :
    ¬ IsDeloneMeasure (0 : Measure G) :=
  fun h ↦ not_isLowerTranslationBounded_zero h.2

end DeloneMeasures

/-! ### 4. Standard estimates on unimodular groups -/

section UnimodularEstimates

/-- A finite subset $S \subseteq A$ is a **maximal right-disjoint $B$-packing** inside $A$ if
$S \subseteq A$, the right translates $\{B a\}_{a \in S}$ are pairwise disjoint, and no element
$a \in A$ has $B a$ disjoint from $B b$ for every $b \in S$ unless $a \in S$. -/
def IsMaximalRightDisjointPacking {G : Type*} [Mul G] (A B : Set G) (S : Finset G) : Prop :=
  (S : Set G) ⊆ A ∧ (S : Set G).PairwiseDisjoint (fun a ↦ B * {a}) ∧
    ∀ a ∈ A, (∀ b ∈ S, Disjoint (B * {a}) (B * {b})) → a ∈ S

/-- Definitional characterization of `IsMaximalRightDisjointPacking`. -/
theorem isMaximalRightDisjointPacking_def {G : Type*} [Mul G] (A B : Set G) (S : Finset G) :
    IsMaximalRightDisjointPacking A B S ↔
      (S : Set G) ⊆ A ∧ (S : Set G).PairwiseDisjoint (fun a ↦ B * {a}) ∧
        ∀ a ∈ A, (∀ b ∈ S, Disjoint (B * {a}) (B * {b})) → a ∈ S := Iff.rfl

@[simp, grind =] theorem isMaximalRightDisjointPacking_iff {G : Type*} [Mul G]
    {A B : Set G} {S : Finset G} :
    IsMaximalRightDisjointPacking A B S ↔
      (S : Set G) ⊆ A ∧ (S : Set G).PairwiseDisjoint (fun a ↦ B * {a}) ∧
        ∀ a ∈ A, (∀ b ∈ S, Disjoint (B * {a}) (B * {b})) → a ∈ S := Iff.rfl

/-- For every compact set $A \subseteq G$ and every unit neighborhood $B \in \mathcal{N}(1)$ in a
topological group $G$, there exists a finite subset $S \subseteq A$ forming a maximal
right-disjoint $B$-packing inside $A$. -/
theorem exists_isMaximalRightDisjointPacking {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] {A B : Set G} (hA : IsCompact A) (hB : B ∈ 𝓝 (1 : G)) :
    ∃ S : Finset G, IsMaximalRightDisjointPacking A B S := by
  classical
  obtain ⟨W, hWB, hWopen, h1W⟩ := mem_nhds_iff.mp (inv_mem_nhds_one G hB)
  obtain ⟨t, ht⟩ := hA.elim_finite_subcover (fun x : G ↦ W * {x})
    (fun _ ↦ hWopen.mul_right) (fun x _ ↦ mem_iUnion.mpr ⟨x, ⟨1, h1W, x, rfl, one_mul x⟩⟩)
  have hcard : ∀ T : Finset G, (T : Set G) ⊆ A →
      (T : Set G).PairwiseDisjoint (fun a ↦ B * {a}) → T.card ≤ t.card := by
    intro T hTA hTdisj
    have hex : ∀ a : T, ∃ x ∈ t, (a : G) ∈ W * {x} := fun a ↦ by
      simpa using mem_iUnion₂.mp (ht (hTA a.2))
    choose f hf_mem hf_in using hex
    let g : T → t := fun a ↦ ⟨f a, hf_mem a⟩
    have hginj : Function.Injective g := by
      intro a₁ a₂ hgeq
      have hfeq : f a₁ = f a₂ := congrArg Subtype.val hgeq
      obtain ⟨w₁, hw₁, hw₁eq⟩ := mem_mul_singleton_iff.mp (hf_in a₁)
      obtain ⟨w₂, hw₂, hw₂eq⟩ := mem_mul_singleton_iff.mp (hf_in a₂)
      rw [hfeq] at hw₁eq
      have hx₁ : f a₂ ∈ B * {(a₁ : G)} := ⟨w₁⁻¹, hWB hw₁, a₁, rfl, by rw [← hw₁eq]; group⟩
      have hx₂ : f a₂ ∈ B * {(a₂ : G)} := ⟨w₂⁻¹, hWB hw₂, a₂, rfl, by rw [← hw₂eq]; group⟩
      by_contra hne
      exact Set.disjoint_left.mp (hTdisj a₁.2 a₂.2 (Subtype.ext_iff.not.mp hne)) hx₁ hx₂
    simpa using Fintype.card_le_of_injective g hginj
  have hins : ∀ {S : Finset G} {a : G}, (S : Set G) ⊆ A →
      (S : Set G).PairwiseDisjoint (fun b ↦ B * {b}) → a ∈ A → a ∉ S →
      (∀ b ∈ S, Disjoint (B * {a}) (B * {b})) →
      ((insert a S : Finset G) : Set G) ⊆ A ∧
        ((insert a S : Finset G) : Set G).PairwiseDisjoint (fun b ↦ B * {b}) ∧
        (insert a S).card = S.card + 1 ∧ (insert a S).card ≤ t.card := by
    intro S a hSA hSdisj haA haS hall
    have hA' : ((insert a S : Finset G) : Set G) ⊆ A := by
      rw [Finset.coe_insert]; exact insert_subset haA hSA
    have hd' : ((insert a S : Finset G) : Set G).PairwiseDisjoint (fun b ↦ B * {b}) := by
      rw [Finset.coe_insert]; exact hSdisj.insert fun b hb _ ↦ hall b hb
    exact ⟨hA', hd', Finset.card_insert_of_notMem haS, hcard (insert a S) hA' hd'⟩
  have hstep : ∀ k : ℕ, ∀ S : Finset G, (S : Set G) ⊆ A →
      (S : Set G).PairwiseDisjoint (fun a ↦ B * {a}) → t.card - S.card ≤ k →
      ∃ S' : Finset G, IsMaximalRightDisjointPacking A B S' := by
    intro k
    induction k with
    | zero =>
      intro S hSA hSdisj hk
      refine ⟨S, hSA, hSdisj, fun a haA hall ↦ ?_⟩
      by_contra haS
      obtain ⟨_, _, hScard, hle⟩ := hins hSA hSdisj haA haS hall
      omega
    | succ k ih =>
      intro S hSA hSdisj hk
      by_cases hmax : ∀ a ∈ A, (∀ b ∈ S, Disjoint (B * {a}) (B * {b})) → a ∈ S
      · exact ⟨S, hSA, hSdisj, hmax⟩
      · push Not at hmax
        obtain ⟨a, haA, hall, haS⟩ := hmax
        obtain ⟨hS₁A, hS₁disj, hScard, hle⟩ := hins hSA hSdisj haA haS hall
        exact ih (insert a S) hS₁A hS₁disj (by omega)
  exact hstep t.card ∅ (by simp) (by simp) (by simp)

/-- Packing inclusion $\bigcup_{a \in S} B a \subseteq B A$ for any maximal right-disjoint
$B$-packing $S \subseteq A$. -/
theorem IsMaximalRightDisjointPacking.biUnion_subset_mul {G : Type*} [Mul G]
    {A B : Set G} {S : Finset G} (hS : IsMaximalRightDisjointPacking A B S) :
    (⋃ a ∈ S, B * {a}) ⊆ B * A :=
  iUnion₂_subset fun _ ha ↦ mul_subset_mul_left (singleton_subset_iff.mpr (hS.1 ha))

/-- Covering inclusion $A \subseteq \bigcup_{a \in S} B^{-1} B a$ for any maximal right-disjoint
$B$-packing $S \subseteq A$ associated to a unit neighborhood $B \in \mathcal{N}(1)$. -/
theorem IsMaximalRightDisjointPacking.subset_biUnion_inv_mul {G : Type*} [Group G]
    [TopologicalSpace G] {A B : Set G} {S : Finset G}
    (hS : IsMaximalRightDisjointPacking A B S) (hB : B ∈ 𝓝 (1 : G)) :
    A ⊆ ⋃ a ∈ S, (B⁻¹ * B) * {a} := by
  intro a haA
  have h1B : (1 : G) ∈ B := mem_of_mem_nhds hB
  by_cases haS : a ∈ S
  · refine mem_biUnion haS ⟨1, ⟨1, ?_, 1, h1B, one_mul 1⟩, a, rfl, one_mul a⟩
    simpa using h1B
  · have hnd : ¬ ∀ b ∈ S, Disjoint (B * {a}) (B * {b}) := fun hall ↦ haS (hS.2.2 a haA hall)
    push Not at hnd
    obtain ⟨b, hbS, hnotdisj⟩ := hnd
    obtain ⟨z, hza, hzb⟩ := Set.not_disjoint_iff.mp hnotdisj
    obtain ⟨b₁, hb₁, hzb₁⟩ := mem_mul_singleton_iff.mp hza
    obtain ⟨b₂, hb₂, hzb₂⟩ := mem_mul_singleton_iff.mp hzb
    refine mem_biUnion hbS ⟨b₁⁻¹ * b₂, ⟨b₁⁻¹, ?_, b₂, hb₂, rfl⟩, b, rfl, ?_⟩
    · simpa using hb₁
    · calc (b₁⁻¹ * b₂) * b = b₁⁻¹ * (b₂ * b) := mul_assoc _ _ _
        _ = b₁⁻¹ * z := by rw [hzb₂]
        _ = b₁⁻¹ * (b₁ * a) := by rw [← hzb₁]
        _ = a := inv_mul_cancel_left b₁ a

/-- Lower right-invariant measure bound $|S| \cdot m(B) \le m(B A)$ for a maximal right-disjoint
$B$-packing $S \subseteq A$ when $B$ is measurable. -/
theorem IsMaximalRightDisjointPacking.card_mul_measure_le {G : Type*} [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G]
    {A B : Set G} {S : Finset G} (hS : IsMaximalRightDisjointPacking A B S)
    (m : Measure G) [m.IsMulRightInvariant] (hBm : MeasurableSet B) :
    (S.card : ℝ≥0∞) * m B ≤ m (B * A) := by
  have hmeas : ∀ a ∈ S, MeasurableSet (B * {a}) := fun a _ ↦ by
    rw [eq_preimage_mul_right_singleton]
    exact measurable_mul_const a⁻¹ hBm
  calc (S.card : ℝ≥0∞) * m B = ∑ a ∈ S, m (B * {a}) := by
        simp_rw [measure_mul_singleton m B]
        simp
    _ = m (⋃ a ∈ S, B * {a}) := (measure_biUnion_finset hS.2.1 hmeas).symm
    _ ≤ m (B * A) := measure_mono hS.biUnion_subset_mul

/-- Upper right-invariant measure bound $m(A) \le |S| \cdot m(B^{-1} B)$ for a maximal
right-disjoint $B$-packing $S \subseteq A$ associated to a unit neighborhood
$B \in \mathcal{N}(1)$. -/
theorem IsMaximalRightDisjointPacking.measure_le_card_mul {G : Type*} [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G]
    {A B : Set G} {S : Finset G} (hS : IsMaximalRightDisjointPacking A B S)
    (m : Measure G) [m.IsMulRightInvariant] (hB : B ∈ 𝓝 (1 : G)) :
    m A ≤ (S.card : ℝ≥0∞) * m (B⁻¹ * B) := by
  calc m A ≤ m (⋃ a ∈ S, (B⁻¹ * B) * {a}) := measure_mono (hS.subset_biUnion_inv_mul hB)
    _ ≤ ∑ a ∈ S, m ((B⁻¹ * B) * {a}) := measure_biUnion_finset_le S _
    _ = (S.card : ℝ≥0∞) * m (B⁻¹ * B) := by
      simp_rw [measure_mul_singleton m (B⁻¹ * B)]
      simp

/-- Upper comparison bound on a unimodular locally compact Hausdorff group: if $B_u$ is a compact
symmetric unit neighborhood and $\nu(B_u^2 x) \le C_u$ for all $x \in G$, then
$\nu(A) \le \frac{C_u}{m(B_u)} \cdot m(B_u A)$ for every compact subset $A \subseteq G$. -/
theorem measure_le_of_sq_upper_bound {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [T2Space G] [MeasurableSpace G] [BorelSpace G]
    (m : Measure G) [m.IsHaarMeasure] [m.IsMulRightInvariant] {ν : Measure G}
    {B_u : Set G} {C_u : ℝ} {A : Set G} (hBu : IsCompactSymmNhdsOne B_u)
    (hbound : ∀ x : G, ν ((B_u * B_u) * {x}) ≤ ENNReal.ofReal C_u) (hA : IsCompact A) :
    ν A ≤ (ENNReal.ofReal C_u / m B_u) * m (B_u * A) := by
  obtain ⟨S, hS⟩ := exists_isMaximalRightDisjointPacking hA hBu.2.2
  have hmB_ne_zero : m B_u ≠ 0 := (m.measure_pos_of_mem_nhds hBu.2.2).ne'
  have hmB_ne_top : m B_u ≠ ⊤ := hBu.1.measure_lt_top.ne
  have hcov : A ⊆ ⋃ a ∈ S, (B_u * B_u) * {a} := by
    simpa [hBu.2.1] using hS.subset_biUnion_inv_mul hBu.2.2
  have hνA : ν A ≤ (S.card : ℝ≥0∞) * ENNReal.ofReal C_u := by
    calc ν A ≤ ν (⋃ a ∈ S, (B_u * B_u) * {a}) := measure_mono hcov
      _ ≤ ∑ a ∈ S, ν ((B_u * B_u) * {a}) := measure_biUnion_finset_le S _
      _ ≤ ∑ _a ∈ S, ENNReal.ofReal C_u := Finset.sum_le_sum fun a _ ↦ hbound a
      _ = (S.card : ℝ≥0∞) * ENNReal.ofReal C_u := by simp
  have hmBA : (S.card : ℝ≥0∞) * m B_u ≤ m (B_u * A) :=
    hS.card_mul_measure_le m hBu.1.isClosed.measurableSet
  calc ν A ≤ (S.card : ℝ≥0∞) * ENNReal.ofReal C_u := hνA
    _ = (S.card : ℝ≥0∞) * ((ENNReal.ofReal C_u / m B_u) * m B_u) := by
        rw [ENNReal.div_mul_cancel hmB_ne_zero hmB_ne_top]
    _ = (ENNReal.ofReal C_u / m B_u) * ((S.card : ℝ≥0∞) * m B_u) := by ring
    _ ≤ (ENNReal.ofReal C_u / m B_u) * m (B_u * A) := by gcongr

/-- Lower comparison bound on a unimodular locally compact Hausdorff group: if $B_l$ is a compact
symmetric unit neighborhood and $C_l \le \nu(B_l x)$ for all $x \in G$, then
$\frac{C_l}{m(B_l^2)} \cdot m(A) \le \nu(B_l A)$ for every compact subset $A \subseteq G$. -/
theorem measure_mul_ge_of_lower_bound {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [T2Space G] [MeasurableSpace G] [BorelSpace G]
    (m : Measure G) [m.IsHaarMeasure] [m.IsMulRightInvariant] {ν : Measure G}
    {B_l : Set G} {C_l : ℝ} {A : Set G} (hBl : IsCompactSymmNhdsOne B_l)
    (hbound : ∀ x : G, ENNReal.ofReal C_l ≤ ν (B_l * {x})) (hA : IsCompact A) :
    (ENNReal.ofReal C_l / m (B_l * B_l)) * m A ≤ ν (B_l * A) := by
  obtain ⟨S, hS⟩ := exists_isMaximalRightDisjointPacking hA hBl.2.2
  have hBl2 : IsCompactSymmNhdsOne (B_l * B_l) := hBl.sq
  have hmB2_ne_zero : m (B_l * B_l) ≠ 0 := (m.measure_pos_of_mem_nhds hBl2.2.2).ne'
  have hmB2_ne_top : m (B_l * B_l) ≠ ⊤ := hBl2.1.measure_lt_top.ne
  have hmA : m A ≤ (S.card : ℝ≥0∞) * m (B_l * B_l) := by
    simpa [hBl.2.1] using hS.measure_le_card_mul m hBl.2.2
  have hmeas : ∀ a ∈ S, MeasurableSet (B_l * {a}) := fun a _ ↦ by
    rw [eq_preimage_mul_right_singleton]
    exact measurable_mul_const a⁻¹ hBl.1.isClosed.measurableSet
  have hνBA : (S.card : ℝ≥0∞) * ENNReal.ofReal C_l ≤ ν (B_l * A) := by
    calc (S.card : ℝ≥0∞) * ENNReal.ofReal C_l
      _ = ∑ _a ∈ S, ENNReal.ofReal C_l := by simp
      _ ≤ ∑ a ∈ S, ν (B_l * {a}) := Finset.sum_le_sum fun a _ ↦ hbound a
      _ = ν (⋃ a ∈ S, B_l * {a}) := (measure_biUnion_finset hS.2.1 hmeas).symm
      _ ≤ ν (B_l * A) := measure_mono hS.biUnion_subset_mul
  calc (ENNReal.ofReal C_l / m (B_l * B_l)) * m A
    _ ≤ (ENNReal.ofReal C_l / m (B_l * B_l)) * ((S.card : ℝ≥0∞) * m (B_l * B_l)) := by gcongr
    _ = (S.card : ℝ≥0∞) * ((ENNReal.ofReal C_l / m (B_l * B_l)) * m (B_l * B_l)) := by ring
    _ = (S.card : ℝ≥0∞) * ENNReal.ofReal C_l := by
        rw [ENNReal.div_mul_cancel hmB2_ne_zero hmB2_ne_top]
    _ ≤ ν (B_l * A) := hνBA

end UnimodularEstimates

end Papers.arxiv_2107_04760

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

public import Papers.arxiv_2107_04760.LeptinDensity

import PaperLib.MeasureTheory.Group.FolnerExistence
import Mathlib.MeasureTheory.Measure.Haar.Basic
import Mathlib.MeasureTheory.Measure.Haar.Unique

/-!
# Følner Nets, Strong Følner Characterizations, and Net Densities

This module formalizes Section 5.2 and Section 5.3 (up to Remark 5.11) of *Leptin densities in
amenable groups* by Felix Pogorzelski, Christoph Richard, and Nicolae Strungaru
(`arXiv:2107.04760`), proved under standard Lean axioms.

## Main declarations

- **Følner, strong Følner, and van Hove nets**: `IsFolnerNet`, `IsStrongFolnerNet`, `IsVanHoveNet`,
  `isFolnerNet_iff_iSup_netLimsup`, `isStrongFolnerNet_iff_iSup_netLimsup`,
  `isVanHoveNet_iff_iSup_netLimsup`, `IsFolnerNet.comp_isStrictlyCofinal`,
  `IsStrongFolnerNet.comp_isStrictlyCofinal`, `IsVanHoveNet.comp_isStrictlyCofinal`,
  `IsFolnerNet.mul_singleton`, `IsStrongFolnerNet.mul_singleton`, `IsVanHoveNet.mul_singleton`,
  `IsFolnerNet.isNetLimit_measure_mul_div_one`, `exists_folnerSeq_of_sigmaCompact_amenable`,
  `IsFolnerNet.amenable`, `exists_isFolnerNet_of_amenable`, `amenable_iff_exists_isFolnerNet`.
- **Strong Følner characterizations and thickening**: `innerPart`,
  `innerPart_eq_biInter_singleton_mul`, `sdiff_innerPart_eq_inter_strongFolnerBoundary`,
  `IsStrongFolnerNet.isFolnerNet`, `isStrongFolnerNet_iff_isVanHoveNet`, `strongFolnerNet_tfae`,
  `strongFolnerNet_symmUnitCompactSets_tfae`,
  `isStrongFolnerNet_iff_isFolnerNet_of_discreteTopology`, `IsFolnerNet.strongFolnerNet_mul_left`,
  `exists_isStrongFolnerNet_of_amenable`, `amenable_iff_exists_isStrongFolnerNet`,
  `exists_strongFolnerSeq_of_sigmaCompact_amenable`.
- **Upper translation bounded invariance and net densities**:
  `isNetLimit_iSup_folnerSymmBoundary_of_isUpperTranslationBounded`,
  `isNetLimit_iSup_strongFolnerBoundary_of_isUpperTranslationBounded`,
  `isNetLimit_iSup_vanHoveBoundary_of_isUpperTranslationBounded`,
  `iSup_netLimsup_boundary_of_isUpperTranslationBounded`, `lowerNetDensity`, `upperNetDensity`,
  `HasNetDensity`, `hasNetDensity_iff_isNetLimit`, `lowerNetBeurlingDensity`,
  `upperNetBeurlingDensity`, `lowerNetBeurlingDensity_eq_netLiminf_iInf_div`,
  `upperNetBeurlingDensity_eq_netLimsup_iSup_div`, `lowerNetBeurlingDensity_le_lowerNetDensity`,
  `lowerNetDensity_le_upperNetDensity`, `upperNetDensity_le_upperNetBeurlingDensity`,
  `IsFolnerNet.upperNetBeurlingDensity_lt_top_of_isUpperTranslationBounded`,
  `upperNetBeurlingDensity_lt_top_of_isUpperTranslationBounded`,
  `lowerNetBeurlingDensity_pos_of_isLowerTranslationBounded`.

## Source correspondence

- `main.tex`, Section 5.2 (lines 790–918): `\label{def:Folner}`
  (Definition 5.5), Remark 5.6, `\label{lem:refine2}` (Proposition 5.7 & Remark 5.8),
  Proposition 5.8, and `\label{lem:assm}` (Lemma 5.9).
- `main.tex`, Section 5.3 (lines 919–942): `\label{def:adensities}`
  (Definition 5.10) and Remark 5.11.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2107_04760

open Filter MeasureTheory Measure Set TauCeti TopologicalSpace
open scoped ENNReal NNReal Pointwise symmDiff Topology

universe u

/-! ### 1. Order-limit and pointwise-set helpers -/

private lemma isNetLimit_zero_of_eventually_le {ι : Type*} [Preorder ι] [IsDirected ι (· ≤ ·)]
    [Nonempty ι] {u v : ι → ℝ≥0∞} {i₁ : ι} (hle : ∀ i, i₁ ≤ i → u i ≤ v i) (hv : IsNetLimit v 0) :
    IsNetLimit u 0 := by
  rw [isNetLimit_iff_tendsto] at hv ⊢
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hv
    (Eventually.of_forall fun _ ↦ bot_le) (eventually_atTop.mpr ⟨i₁, hle⟩)

private lemma isNetLimit_zero_of_le {ι : Type*} [Preorder ι] {u v : ι → ℝ≥0∞}
    (hle : ∀ i, u i ≤ v i) (hv : IsNetLimit v 0) : IsNetLimit u 0 := by
  rw [isNetLimit_def] at hv ⊢; intro U hU
  obtain ⟨ε, hε, hεU⟩ := ENNReal.nhds_zero_basis.mem_iff.mp hU
  obtain ⟨i₀, hi₀⟩ := hv (Iio ε) (Iio_mem_nhds hε)
  exact ⟨i₀, fun i hi ↦ hεU ((hle i).trans_lt (hi₀ i hi))⟩

private lemma isNetLimit_zero_const_mul {ι : Type*} [Preorder ι] [IsDirected ι (· ≤ ·)]
    [Nonempty ι] {u : ι → ℝ≥0∞} {c : ℝ≥0∞} (hc : c ≠ ⊤) (hu : IsNetLimit u 0) :
    IsNetLimit (fun i ↦ c * u i) 0 := by
  rw [isNetLimit_iff_tendsto] at hu ⊢; simpa using ENNReal.Tendsto.const_mul hu (Or.inr hc)

private lemma isNetLimit_const_mul_one {ι : Type*} [Preorder ι] [IsDirected ι (· ≤ ·)]
    [Nonempty ι] {u : ι → ℝ≥0∞} {c : ℝ≥0∞} (hc : c ≠ ⊤) (hu : IsNetLimit u 1) :
    IsNetLimit (fun i ↦ c * u i) c := by
  rw [isNetLimit_iff_tendsto] at hu ⊢; simpa using ENNReal.Tendsto.const_mul hu (Or.inr hc)

private lemma isNetLimit_zero_add {ι : Type*} [Preorder ι] [IsDirected ι (· ≤ ·)] [Nonempty ι]
    {u v : ι → ℝ≥0∞} (hu : IsNetLimit u 0) (hv : IsNetLimit v 0) :
    IsNetLimit (fun i ↦ u i + v i) 0 := by
  rw [isNetLimit_iff_tendsto] at hu hv ⊢; simpa using hu.add hv

private lemma isNetLimit_zero_finset_sum {ι α : Type*} [Preorder ι] [IsDirected ι (· ≤ ·)]
    [Nonempty ι] (s : Finset α) {u : α → ι → ℝ≥0∞} (hu : ∀ a ∈ s, IsNetLimit (u a) 0) :
    IsNetLimit (fun i ↦ ∑ a ∈ s, u a i) 0 := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [isNetLimit_iff_tendsto]; simp
  | insert a s ha ih =>
    simpa only [Finset.sum_insert ha] using isNetLimit_zero_add
      (hu a (Finset.mem_insert_self a s)) (ih fun b hb ↦ hu b (Finset.mem_insert_of_mem hb))

private lemma isNetLimit_zero_iff_netLimsup_eq_zero {ι : Type*} [Preorder ι]
    [IsDirected ι (· ≤ ·)] [Nonempty ι] {x : ι → ℝ≥0∞} : IsNetLimit x 0 ↔ netLimsup x = 0 := by
  rw [isNetLimit_iff_netLiminf_eq_and_netLimsup_eq]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨le_antisymm ((netLiminf_le_netLimsup x).trans h.le) bot_le, h⟩⟩

private lemma isNetLimit_one_of_one_le_of_le_one_add {ι : Type*} [Preorder ι]
    [IsDirected ι (· ≤ ·)] [Nonempty ι] {y z : ι → ℝ≥0∞}
    (hone_le : ∀ i, 1 ≤ y i) (hle_add : ∀ i, y i ≤ 1 + z i) (hz : IsNetLimit z 0) :
    IsNetLimit y 1 := by
  rw [isNetLimit_iff_tendsto] at hz ⊢
  have h1 : Tendsto (fun _ : ι ↦ (1 : ℝ≥0∞)) atTop (𝓝 1) := tendsto_const_nhds
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le h1 (by simpa using h1.add hz) hone_le hle_add

private lemma isNetLimit_one_iff_zero_of_add_eq_one {ι : Type*} [Preorder ι]
    [IsDirected ι (· ≤ ·)] [Nonempty ι] {y w : ι → ℝ≥0∞} (hadd : ∀ i, y i + w i = 1) :
    IsNetLimit y 1 ↔ IsNetLimit w 0 := by
  simp only [isNetLimit_iff_tendsto, tendsto_order]
  refine ⟨fun hy ↦ ⟨fun b hb ↦ (not_lt_bot hb).elim, fun ε hε ↦ ?_⟩,
    fun hw ↦ ⟨fun b hb ↦ ?_, fun b hb ↦
      Eventually.of_forall fun i ↦ (le_self_add.trans_eq (hadd i)).trans_lt hb⟩⟩
  · by_cases hε1 : 1 < ε
    · exact Eventually.of_forall fun i ↦ (le_add_self.trans_eq (hadd i)).trans_lt hε1
    · push Not at hε1
      have hε_top : ε ≠ ⊤ := (hε1.trans_lt ENNReal.one_lt_top).ne
      filter_upwards [hy.1 _ (ENNReal.sub_lt_self ENNReal.one_ne_top one_ne_zero hε.ne')] with i hyi
      by_contra! hwε
      exact ((tsub_add_cancel_of_le hε1).symm.trans_lt
        (ENNReal.add_lt_add_of_lt_of_le hε_top hyi hwε)).ne' (hadd i)
  · have hb_top : b ≠ ⊤ := (hb.trans ENNReal.one_lt_top).ne
    filter_upwards [hw.2 _ (tsub_pos_iff_lt.mpr hb)] with i hwi
    by_contra! hyb
    exact ((ENNReal.add_lt_add_of_le_of_lt (hyb.trans_lt hb_top.lt_top).ne hyb hwi).trans_eq
      (add_tsub_cancel_of_le hb.le)).not_ge (hadd i).ge

private lemma isNetLimit_div_zero_of_subset {G ι : Type*} [MeasurableSpace G] [Preorder ι]
    {m : Measure G} {S T A : ι → Set G} (h : ∀ i, S i ⊆ T i)
    (hT : IsNetLimit (fun i ↦ m (T i) / m (A i)) 0) :
    IsNetLimit (fun i ↦ m (S i) / m (A i)) 0 :=
  isNetLimit_zero_of_le (fun i ↦ ENNReal.div_le_div_right (measure_mono (h i)) _) hT

private lemma netLiminf_mono {ι : Type*} [Preorder ι] {x y : ι → ℝ≥0∞} (h : ∀ i, x i ≤ y i) :
    netLiminf x ≤ netLiminf y := by
  rw [netLiminf_def, netLiminf_def]; exact iSup_mono fun _ ↦ iInf_mono fun j ↦ h j.1

private lemma netLimsup_mono {ι : Type*} [Preorder ι] {x y : ι → ℝ≥0∞} (h : ∀ i, x i ≤ y i) :
    netLimsup x ≤ netLimsup y := by
  rw [netLimsup_def, netLimsup_def]; exact iInf_mono fun _ ↦ iSup_mono fun j ↦ h j.1

private lemma mem_singleton_mul_iff {G : Type*} [Group G] {k x : G} {A : Set G} :
    x ∈ ({k} : Set G) * A ↔ k⁻¹ * x ∈ A := by
  simp only [singleton_mul, mem_image]
  exact ⟨fun ⟨a, ha, hka⟩ ↦ by subst hka; simpa using ha, fun hx ↦ ⟨_, hx, mul_inv_cancel_left k x⟩⟩

private lemma mem_mul_singleton_iff {G : Type*} [Group G] {A : Set G} {s x : G} :
    x ∈ A * ({s} : Set G) ↔ x * s⁻¹ ∈ A := by
  simp only [mul_singleton, mem_image]
  exact ⟨fun ⟨a, ha, has⟩ ↦ by subst has; simpa using ha,
    fun hx ↦ ⟨_, hx, inv_mul_cancel_right x s⟩⟩

/-! ### 2. Følner, strong Følner, and van Hove nets and amenability -/

section FolnerNetMulDefs

variable {G ι : Type*} [Mul G] [TopologicalSpace G] [MeasurableSpace G] [Preorder ι]

/-- A net `A : ι → Set G` in `posCompactSets m` is a **Følner net** if
`m (folnerSymmBoundary K (A i)) / m (A i)` converges to `0` for every `K ∈ compactSets G`. -/
def IsFolnerNet (m : Measure G) (A : ι → Set G) : Prop :=
  (∀ i, A i ∈ posCompactSets m) ∧
    ∀ K ∈ compactSets G, IsNetLimit (fun i ↦ m (folnerSymmBoundary K (A i)) / m (A i)) 0

theorem isFolnerNet_def (m : Measure G) (A : ι → Set G) :
    IsFolnerNet m A ↔ (∀ i, A i ∈ posCompactSets m) ∧
      ∀ K ∈ compactSets G, IsNetLimit (fun i ↦ m (folnerSymmBoundary K (A i)) / m (A i)) 0 := by rfl

@[simp, grind =]
theorem isFolnerNet_iff {m : Measure G} {A : ι → Set G} :
    IsFolnerNet m A ↔ (∀ i, A i ∈ posCompactSets m) ∧
      ∀ K ∈ compactSets G, IsNetLimit (fun i ↦ m (folnerSymmBoundary K (A i)) / m (A i)) 0 := by rfl

/-- Characterization of `IsFolnerNet` via the supremum over `K ∈ compactSets G` of `netLimsup`. -/
theorem isFolnerNet_iff_iSup_netLimsup [IsDirected ι (· ≤ ·)] [Nonempty ι]
    {m : Measure G} {A : ι → Set G} :
    IsFolnerNet m A ↔ (∀ i, A i ∈ posCompactSets m) ∧
      (⨆ K ∈ compactSets G, netLimsup (fun i ↦ m (folnerSymmBoundary K (A i)) / m (A i))) = 0 := by
  simp_rw [isFolnerNet_iff, isNetLimit_zero_iff_netLimsup_eq_zero, ENNReal.iSup_eq_zero]

/-- Any subnet of a Følner net along a strictly cofinal map is a Følner net. -/
theorem IsFolnerNet.comp_isStrictlyCofinal {J : Type*} [Preorder J] {m : Measure G}
    {A : ι → Set G} {φ : J → ι} (hA : IsFolnerNet m A) (hφ : IsStrictlyCofinal φ) :
    IsFolnerNet m (A ∘ φ) :=
  ⟨fun j ↦ hA.1 (φ j), fun K hK ↦ (hA.2 K hK).comp_isStrictlyCofinal hφ⟩

end FolnerNetMulDefs

section FolnerNetGroupDefs

variable {G ι : Type*} [Group G] [TopologicalSpace G] [MeasurableSpace G] [Preorder ι]

/-- A net `A : ι → Set G` in `posCompactSets m` is a **strong Følner net** if
`m (strongFolnerBoundary K (A i)) / m (A i)` converges to `0` for every `K ∈ compactSets G`. -/
def IsStrongFolnerNet (m : Measure G) (A : ι → Set G) : Prop :=
  (∀ i, A i ∈ posCompactSets m) ∧
    ∀ K ∈ compactSets G, IsNetLimit (fun i ↦ m (strongFolnerBoundary K (A i)) / m (A i)) 0

theorem isStrongFolnerNet_def (m : Measure G) (A : ι → Set G) :
    IsStrongFolnerNet m A ↔ (∀ i, A i ∈ posCompactSets m) ∧
      ∀ K ∈ compactSets G, IsNetLimit (fun i ↦ m (strongFolnerBoundary K (A i)) / m (A i)) 0 := by
  rfl

@[simp, grind =]
theorem isStrongFolnerNet_iff {m : Measure G} {A : ι → Set G} :
    IsStrongFolnerNet m A ↔ (∀ i, A i ∈ posCompactSets m) ∧
      ∀ K ∈ compactSets G, IsNetLimit (fun i ↦ m (strongFolnerBoundary K (A i)) / m (A i)) 0 := by
  rfl

/-- Characterization of `IsStrongFolnerNet` via the supremum over `K ∈ compactSets G` of
`netLimsup`. -/
theorem isStrongFolnerNet_iff_iSup_netLimsup [IsDirected ι (· ≤ ·)] [Nonempty ι]
    {m : Measure G} {A : ι → Set G} :
    IsStrongFolnerNet m A ↔ (∀ i, A i ∈ posCompactSets m) ∧
      (⨆ K ∈ compactSets G,
        netLimsup (fun i ↦ m (strongFolnerBoundary K (A i)) / m (A i))) = 0 := by
  simp_rw [isStrongFolnerNet_iff, isNetLimit_zero_iff_netLimsup_eq_zero, ENNReal.iSup_eq_zero]

/-- A net `A : ι → Set G` in `posCompactSets m` is a **van Hove net** if
`m (vanHoveBoundary K (A i)) / m (A i)` converges to `0` for every `K ∈ compactSets G`. -/
def IsVanHoveNet (m : Measure G) (A : ι → Set G) : Prop :=
  (∀ i, A i ∈ posCompactSets m) ∧
    ∀ K ∈ compactSets G, IsNetLimit (fun i ↦ m (vanHoveBoundary K (A i)) / m (A i)) 0

theorem isVanHoveNet_def (m : Measure G) (A : ι → Set G) :
    IsVanHoveNet m A ↔ (∀ i, A i ∈ posCompactSets m) ∧
      ∀ K ∈ compactSets G, IsNetLimit (fun i ↦ m (vanHoveBoundary K (A i)) / m (A i)) 0 := by rfl

@[simp, grind =]
theorem isVanHoveNet_iff {m : Measure G} {A : ι → Set G} :
    IsVanHoveNet m A ↔ (∀ i, A i ∈ posCompactSets m) ∧
      ∀ K ∈ compactSets G, IsNetLimit (fun i ↦ m (vanHoveBoundary K (A i)) / m (A i)) 0 := by rfl

/-- Characterization of `IsVanHoveNet` via the supremum over `K ∈ compactSets G` of `netLimsup`. -/
theorem isVanHoveNet_iff_iSup_netLimsup [IsDirected ι (· ≤ ·)] [Nonempty ι]
    {m : Measure G} {A : ι → Set G} :
    IsVanHoveNet m A ↔ (∀ i, A i ∈ posCompactSets m) ∧
      (⨆ K ∈ compactSets G, netLimsup (fun i ↦ m (vanHoveBoundary K (A i)) / m (A i))) = 0 := by
  simp_rw [isVanHoveNet_iff, isNetLimit_zero_iff_netLimsup_eq_zero, ENNReal.iSup_eq_zero]

/-- Any subnet of a strong Følner net along a strictly cofinal map is a strong Følner net. -/
theorem IsStrongFolnerNet.comp_isStrictlyCofinal {J : Type*} [Preorder J] {m : Measure G}
    {A : ι → Set G} {φ : J → ι} (hA : IsStrongFolnerNet m A) (hφ : IsStrictlyCofinal φ) :
    IsStrongFolnerNet m (A ∘ φ) :=
  ⟨fun j ↦ hA.1 (φ j), fun K hK ↦ (hA.2 K hK).comp_isStrictlyCofinal hφ⟩

/-- Any subnet of a van Hove net along a strictly cofinal map is a van Hove net. -/
theorem IsVanHoveNet.comp_isStrictlyCofinal {J : Type*} [Preorder J] {m : Measure G}
    {A : ι → Set G} {φ : J → ι} (hA : IsVanHoveNet m A) (hφ : IsStrictlyCofinal φ) :
    IsVanHoveNet m (A ∘ φ) :=
  ⟨fun j ↦ hA.1 (φ j), fun K hK ↦ (hA.2 K hK).comp_isStrictlyCofinal hφ⟩

end FolnerNetGroupDefs

private lemma measure_singleton_mul_eq {G : Type*} [Group G] [MeasurableSpace G] [MeasurableMul G]
    (m : Measure G) [m.IsMulLeftInvariant] (k : G) (S : Set G) : m ({k} * S) = m S := by
  rw [show {k} * S = (fun x ↦ k⁻¹ * x) ⁻¹' S from Set.ext fun _ ↦ mem_singleton_mul_iff,
    measure_preimage_mul]

private lemma measure_mul_singleton_eq {G : Type*} [Group G] [MeasurableSpace G] [MeasurableMul G]
    (m : Measure G) [m.IsMulRightInvariant] (S : Set G) (x : G) : m (S * {x}) = m S := by
  rw [show S * {x} = (fun y ↦ y * x⁻¹) ⁻¹' S from Set.ext fun _ ↦ mem_mul_singleton_iff,
    measure_preimage_mul_right]

section RightShift

variable {G ι : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [MeasurableSpace G] [BorelSpace G] [Preorder ι]

/-- Pointwise right-translation by `x : ι → G` preserves Følner nets under right-invariance. -/
theorem IsFolnerNet.mul_singleton {m : Measure G} [m.IsMulRightInvariant] {A : ι → Set G}
    (hA : IsFolnerNet m A) (x : ι → G) : IsFolnerNet m (fun i ↦ A i * {x i}) :=
  ⟨fun i ↦ mul_singleton_mem_posCompactSets (hA.1 i) (x i), fun K hK ↦ by
    simpa only [folnerSymmBoundary_mul_right, measure_mul_singleton_eq] using hA.2 K hK⟩

/-- Pointwise right-translation by `x : ι → G` preserves strong Følner nets under
right-invariance. -/
theorem IsStrongFolnerNet.mul_singleton {m : Measure G} [m.IsMulRightInvariant] {A : ι → Set G}
    (hA : IsStrongFolnerNet m A) (x : ι → G) : IsStrongFolnerNet m (fun i ↦ A i * {x i}) :=
  ⟨fun i ↦ mul_singleton_mem_posCompactSets (hA.1 i) (x i), fun K hK ↦ by
    simpa only [strongFolnerBoundary_mul_right, measure_mul_singleton_eq] using hA.2 K hK⟩

/-- Pointwise right-translation by `x : ι → G` preserves van Hove nets under right-invariance. -/
theorem IsVanHoveNet.mul_singleton {m : Measure G} [m.IsMulRightInvariant] {A : ι → Set G}
    (hA : IsVanHoveNet m A) (x : ι → G) : IsVanHoveNet m (fun i ↦ A i * {x i}) :=
  ⟨fun i ↦ mul_singleton_mem_posCompactSets (hA.1 i) (x i), fun K hK ↦ by
    simpa only [vanHoveBoundary_mul_right, measure_mul_singleton_eq] using hA.2 K hK⟩

/-- Along any Følner net with respect to a left Haar measure `m`, `m (K * A i) / m (A i)` converges
to `1` for every `K ∈ compactSets G`. -/
theorem IsFolnerNet.isNetLimit_measure_mul_div_one [IsDirected ι (· ≤ ·)] [Nonempty ι]
    {m : Measure G} [m.IsHaarMeasure] {A : ι → Set G} (hA : IsFolnerNet m A) {K : Set G}
    (hK : K ∈ compactSets G) : IsNetLimit (fun i ↦ m (K * A i) / m (A i)) 1 := by
  refine isNetLimit_one_of_one_le_of_le_one_add (fun i ↦ ?_) (fun i ↦ ?_) (hA.2 K hK)
  · obtain ⟨k, hk⟩ := hK.2
    rw [ENNReal.le_div_iff_mul_le (Or.inl (hA.1 i).2.ne') (Or.inl (hA.1 i).1.measure_lt_top.ne),
      one_mul, ← measure_singleton_mul_eq m k (A i)]
    exact measure_mono (mul_subset_mul_right (singleton_subset_iff.mpr hk))
  · exact (ENNReal.div_le_div_right ((measure_mono (mul_subset_union_folnerSymmBoundary K (A i))
      ).trans (measure_union_le _ _)) _).trans_eq <| by
        rw [ENNReal.add_div, ENNReal.div_self (hA.1 i).2.ne' (hA.1 i).1.measure_lt_top.ne]

private lemma measure_folnerSymmBoundary_le_two_mul (m : Measure G) [m.IsMulLeftInvariant]
    {K K' : Set G} (hKne : K.Nonempty) (h1K' : (1 : G) ∈ K') (hKK' : K ⊆ K')
    (hKinvK' : K⁻¹ ⊆ K') (A : Set G) :
    m (folnerSymmBoundary K A) ≤ 2 * m (folnerSymmBoundary K' A) := by
  obtain ⟨k, hk⟩ := hKne
  have hkinv : k⁻¹ ∈ K' := hKinvK' (inv_mem_inv.mpr hk)
  have hmul : {k⁻¹} * (A \ ({k} * A)) = ({k⁻¹} * A) \ A := by
    ext x; simp only [Set.mem_sdiff, mem_singleton_mul_iff, inv_inv, inv_mul_cancel_left]
  have hs2 : m (A \ (K * A)) ≤ m ((K' * A) \ A) :=
    calc m (A \ (K * A))
        ≤ m (A \ ({k} * A)) := measure_mono
            (sdiff_subset_sdiff Subset.rfl (mul_subset_mul_right (singleton_subset_iff.mpr hk)))
      _ = m (({k⁻¹} * A) \ A) := by rw [← measure_singleton_mul_eq m k⁻¹, hmul]
      _ ≤ m ((K' * A) \ A) := measure_mono
            (sdiff_subset_sdiff (mul_subset_mul_right (singleton_subset_iff.mpr hkinv)) Subset.rfl)
  rw [folnerSymmBoundary_def, folnerSymmBoundary_of_one_mem h1K', two_mul]
  exact (measure_union_le _ _).trans
    (add_le_add (measure_mono (sdiff_subset_sdiff (mul_subset_mul_right hKK') Subset.rfl)) hs2)

end RightShift

section HaarExistence

variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [T2Space G] [MeasurableSpace G] [BorelSpace G]

omit [LocallyCompactSpace G] in
private lemma measure_mul_div_eq_one_add (μ : Measure G) [IsFiniteMeasureOnCompacts μ]
    {K A : Set G} (hKc : IsCompact K) (h1K : (1 : G) ∈ K) (hA : A ∈ posCompactSets μ) :
    μ (K * A) / μ A = 1 + μ (folnerSymmBoundary K A) / μ A := by
  rw [← union_folnerSymmBoundary_of_one_mem h1K A,
    measure_union (disjoint_self_folnerSymmBoundary_of_one_mem h1K A)
      (by rw [folnerSymmBoundary_def]; exact
        (hKc.mul hA.1).isClosed.measurableSet.symmDiff hA.1.isClosed.measurableSet),
    ENNReal.add_div, ENNReal.div_self hA.2.ne' hA.1.measure_lt_top.ne]

/-- Every $\sigma$-compact amenable locally compact Hausdorff Borel group equipped with a left
Haar measure `m` admits a Følner sequence `ℕ → Set G`. -/
theorem exists_folnerSeq_of_sigmaCompact_amenable [SigmaCompactSpace G] [Amenable G]
    (m : Measure G) [m.IsHaarMeasure] : ∃ A : ℕ → Set G, IsFolnerNet m A := by
  obtain ⟨K₀⟩ : Nonempty (PositiveCompacts G) := inferInstance
  let μ₀ : Measure G := haarMeasure K₀
  obtain ⟨F, hFc, hFpos, hFlim⟩ := exists_isCompactLeftFolnerSeq_of_amenable μ₀
  have hFm : ∀ n, F n ∈ posCompactSets m := fun n ↦ by
    rw [posCompactSets_eq_of_isHaarMeasure m μ₀]; exact ⟨hFc n, hFpos n⟩
  refine ⟨F, hFm, fun K hK ↦ ?_⟩
  let K' : Set G := insert (1 : G) (K ∪ K⁻¹)
  have hK'c : IsCompact K' := (hK.1.union hK.1.inv).insert 1
  have h1K' : (1 : G) ∈ K' := mem_insert 1 _
  have ht : Tendsto (fun n ↦
      ENNReal.ofReal ((μ₀ (symmDiff (K' * F n) (F n))).toReal / (μ₀ (F n)).toReal))
      atTop (𝓝 0) := by simpa using ENNReal.tendsto_ofReal (hFlim K' hK'c ⟨1, h1K'⟩)
  have hlim_μ₀ : IsNetLimit (fun n ↦ μ₀ (folnerSymmBoundary K' (F n)) / μ₀ (F n)) 0 := by
    rw [isNetLimit_iff_tendsto]; refine ht.congr fun n ↦ ?_
    have hsub : symmDiff (K' * F n) (F n) ⊆ K' * F n := by
      rw [← folnerSymmBoundary_def, folnerSymmBoundary_of_one_mem h1K']; exact sdiff_subset
    have htop : μ₀ (symmDiff (K' * F n) (F n)) ≠ ⊤ :=
      ((measure_mono hsub).trans_lt (hK'c.mul (hFc n)).measure_lt_top).ne
    rw [← ENNReal.toReal_div, ENNReal.ofReal_toReal (ENNReal.div_ne_top htop (hFpos n).ne'),
      folnerSymmBoundary_def]
  have hlim_m : IsNetLimit (fun n ↦ m (folnerSymmBoundary K' (F n)) / m (F n)) 0 := by
    have hne : (haarScalarFactor m μ₀ : ℝ≥0∞) ≠ 0 :=
      ENNReal.coe_ne_zero.mpr (haarScalarFactor_pos_of_isHaarMeasure m μ₀).ne'
    have hratio : ∀ n, m (folnerSymmBoundary K' (F n)) / m (F n) =
        μ₀ (folnerSymmBoundary K' (F n)) / μ₀ (F n) := fun n ↦ by
      have hmul_eq : m (K' * F n) / m (F n) = μ₀ (K' * F n) / μ₀ (F n) := by
        rw [measure_isMulInvariant_eq_smul_of_isCompact_closure m μ₀ (hK'c.mul (hFc n)).closure,
          measure_isMulInvariant_eq_smul_of_isCompact_closure m μ₀ (hFc n).closure,
          ENNReal.smul_def, ENNReal.smul_def, smul_eq_mul, smul_eq_mul]
        exact ENNReal.mul_div_mul_left _ _ hne ENNReal.coe_ne_top
      rw [measure_mul_div_eq_one_add m hK'c h1K' (hFm n),
        measure_mul_div_eq_one_add μ₀ hK'c h1K' ⟨hFc n, hFpos n⟩] at hmul_eq
      exact (ENNReal.add_right_inj ENNReal.one_ne_top).mp hmul_eq
    simp_rw [hratio]; exact hlim_μ₀
  refine isNetLimit_zero_of_le (fun n ↦ ?_)
    (isNetLimit_zero_const_mul (c := 2) (by norm_num) hlim_m)
  exact (ENNReal.div_le_div_right (measure_folnerSymmBoundary_le_two_mul m hK.2 h1K'
    (subset_union_left.trans (subset_insert 1 _)) (subset_union_right.trans (subset_insert 1 _))
    (F n)) _).trans_eq (by simp only [div_eq_mul_inv, mul_assoc])

/-- Existence of a Følner net on `G` implies `Amenable G`. -/
theorem IsFolnerNet.amenable {ι : Type*} [Preorder ι] {m : Measure G} [m.IsHaarMeasure]
    {A : ι → Set G} (hA : IsFolnerNet m A) : Amenable G := by
  rw [amenable_iff_forall_folnerSymmBoundary_inf_eq_zero m]; intro K hK
  refine le_antisymm (le_of_forall_pos_le_add fun ε hε ↦ ?_) bot_le; rw [zero_add]
  obtain ⟨i₀, hi₀⟩ := (isNetLimit_def _ _).mp (hA.2 K hK) (Iio ε) (Iio_mem_nhds hε)
  exact (biInf_le _ (hA.1 i₀)).trans (hi₀ i₀ le_rfl).le

/-- Every amenable locally compact Hausdorff Borel group `G : Type u` admits a Følner net indexed
by a nonempty directed partially ordered set in `Type u`. -/
theorem exists_isFolnerNet_of_amenable [Amenable G] (m : Measure G) [m.IsHaarMeasure] :
    ∃ (ι : Type u) (_ : PartialOrder ι) (_ : IsDirected ι (· ≤ ·)) (_ : Nonempty ι)
      (A : ι → Set G), IsFolnerNet m A := by
  let ι : Type u := {K : Set G // K ∈ symmUnitCompactSets G} × ℕ
  let k0 : {K : Set G // K ∈ symmUnitCompactSets G} :=
    ⟨{(1 : G)}, isCompact_singleton, by simp, rfl⟩
  have hne : Nonempty ι := ⟨(k0, 0)⟩
  have hdir : IsDirected ι (· ≤ ·) := ⟨fun p q ↦
    ⟨(⟨p.1.1 ∪ q.1.1, p.1.2.1.union q.1.2.1, by rw [union_inv, p.1.2.2.1, q.1.2.2.1],
      Or.inl p.1.2.2.2⟩, max p.2 q.2),
      ⟨subset_union_left, le_max_left _ _⟩, ⟨subset_union_right, le_max_right _ _⟩⟩⟩
  have hex : ∀ p : ι, ∃ A ∈ posCompactSets m,
      m (folnerSymmBoundary p.1.1 A) / m A < ENNReal.ofReal (1 / ((p.2 : ℝ) + 1)) := fun p ↦ by
    have hinf := (amenable_iff_forall_folnerSymmBoundary_inf_eq_zero m).mp inferInstance
      p.1.1 (symmUnitCompactSets_subset_compactSets p.1.2)
    have hlt : (⨅ A ∈ posCompactSets m, m (folnerSymmBoundary p.1.1 A) / m A) <
        ENNReal.ofReal (1 / ((p.2 : ℝ) + 1)) := by
      rw [hinf]; exact ENNReal.ofReal_pos.mpr (by positivity)
    simpa only [iInf_lt_iff, exists_prop] using hlt
  choose A hA hA_lt using hex
  refine ⟨ι, inferInstance, hdir, hne, A, hA, fun K hK ↦ ?_⟩
  let K' : Set G := insert (1 : G) (K ∪ K⁻¹)
  have hK' : K' ∈ symmUnitCompactSets G :=
    ⟨(hK.1.union hK.1.inv).insert 1, by ext x; simp [K', or_comm, or_assoc], mem_insert 1 _⟩
  have h0 : IsNetLimit (fun n : ℕ ↦ ENNReal.ofReal (1 / ((n : ℝ) + 1))) 0 := by
    rw [isNetLimit_iff_tendsto]
    simpa using ENNReal.tendsto_ofReal tendsto_one_div_add_atTop_nhds_zero_nat
  have hlim_p : IsNetLimit (fun p : ι ↦ 2 * ENNReal.ofReal (1 / ((p.2 : ℝ) + 1))) 0 :=
    isNetLimit_zero_const_mul (by norm_num)
      (h0.comp_isStrictlyCofinal ((isStrictlyCofinal_def _).mpr fun N ↦ ⟨(k0, N), fun _ hp ↦ hp.2⟩))
  refine isNetLimit_zero_of_eventually_le (i₁ := (⟨K', hK'⟩, 0)) (fun p hp ↦ ?_) hlim_p
  have hKp : K ⊆ p.1.1 := (subset_union_left.trans (subset_insert 1 _)).trans hp.1
  have hKinvp : K⁻¹ ⊆ p.1.1 := (subset_union_right.trans (subset_insert 1 _)).trans hp.1
  calc m (folnerSymmBoundary K (A p)) / m (A p)
      ≤ (2 * m (folnerSymmBoundary p.1.1 (A p))) / m (A p) := ENNReal.div_le_div_right
          (measure_folnerSymmBoundary_le_two_mul m hK.2 p.1.2.2.2 hKp hKinvp (A p)) _
    _ = 2 * (m (folnerSymmBoundary p.1.1 (A p)) / m (A p)) := by
          simp only [div_eq_mul_inv, mul_assoc]
    _ ≤ 2 * ENNReal.ofReal (1 / ((p.2 : ℝ) + 1)) := mul_le_mul_right (hA_lt p).le 2

/-- Amenability of a locally compact Hausdorff Borel group `G : Type u` is equivalent to the
existence of a Følner net over a nonempty directed partially ordered set. -/
theorem amenable_iff_exists_isFolnerNet (m : Measure G) [m.IsHaarMeasure] :
    Amenable G ↔ ∃ (ι : Type u) (_ : PartialOrder ι) (_ : IsDirected ι (· ≤ ·)) (_ : Nonempty ι)
      (A : ι → Set G), IsFolnerNet m A :=
  ⟨fun _ ↦ exists_isFolnerNet_of_amenable m, fun ⟨_, _, _, _, _, hA⟩ ↦ hA.amenable⟩

end HaarExistence

/-! ### 3. Inner part, strong Følner characterizations, and thickening -/

/-- The **inner part** $\mathrm{Int}_K(A) := \{g \in A \mid K \cdot \{g\} \subseteq A\}$. -/
def innerPart {G : Type*} [Mul G] (K A : Set G) : Set G := {g ∈ A | K * {g} ⊆ A}

theorem innerPart_def {G : Type*} [Mul G] (K A : Set G) :
    innerPart K A = {g ∈ A | K * {g} ⊆ A} := by rfl

@[simp, grind =]
theorem mem_innerPart_iff {G : Type*} [Mul G] {K A : Set G} {g : G} :
    g ∈ innerPart K A ↔ g ∈ A ∧ K * {g} ⊆ A := by rfl

/-- For any symmetric subset `K ⊆ G` containing `1`, $\mathrm{Int}_K(A) = \bigcap_{k \in K} k A$. -/
theorem innerPart_eq_biInter_singleton_mul {G : Type*} [Group G] {K : Set G}
    (hK_symm : K⁻¹ = K) (h1 : (1 : G) ∈ K) (A : Set G) :
    innerPart K A = ⋂ k ∈ K, {k} * A := by
  ext g; simp only [mem_innerPart_iff, mem_iInter, mem_singleton_mul_iff]
  refine ⟨fun ⟨_, hsub⟩ k hk ↦
    hsub (mem_mul_singleton_iff.mpr (by simpa [hK_symm] using inv_mem_inv.mpr hk)), fun hall ↦
    ⟨by simpa using hall 1 h1, fun x hx ↦ ?_⟩⟩
  simpa [mul_inv_rev, mul_assoc] using
    hall (x * g⁻¹)⁻¹ (hK_symm ▸ inv_mem_inv.mpr (mem_mul_singleton_iff.mp hx))

/-- For any subset `K ⊆ G` containing `1`, $A \setminus \mathrm{Int}_K(A) = A \cap \partial_K A$. -/
theorem sdiff_innerPart_eq_inter_strongFolnerBoundary {G : Type*} [Group G] {K : Set G}
    (h1 : (1 : G) ∈ K) (A : Set G) :
    A \ innerPart K A = A ∩ strongFolnerBoundary K A := by
  ext x; simp only [Set.mem_sdiff, mem_innerPart_iff, strongFolnerBoundary_def, mem_inter_iff]
  refine ⟨fun ⟨hxA, hnot⟩ ↦ ?_, fun ⟨hxA, _, k, hk, y, hyAc, hky⟩ ↦ ⟨hxA, fun ⟨_, hsub⟩ ↦ hyAc ?_⟩⟩
  · obtain ⟨y, hyKx, hyA⟩ := not_subset.mp fun h ↦ hnot ⟨hxA, h⟩
    exact ⟨hxA, ⟨1, (inv_one : (1 : G)⁻¹ = 1) ▸ inv_mem_inv.mpr h1, x, hxA, one_mul x⟩,
      ⟨(y * x⁻¹)⁻¹, inv_mem_inv.mpr (mem_mul_singleton_iff.mp hyKx), y, hyA, by group⟩⟩
  · have hkinv : k⁻¹ ∈ K := inv_inv k ▸ inv_mem_inv.mpr hk
    exact hsub (mem_mul_singleton_iff.mpr (by rw [← hky]; simpa [mul_assoc] using hkinv))

/-- Every strong Følner net on a topological group with continuous inversion is a Følner net. -/
theorem IsStrongFolnerNet.isFolnerNet {G ι : Type*} [Group G] [TopologicalSpace G]
    [ContinuousInv G] [MeasurableSpace G] [Preorder ι] {m : Measure G} {A : ι → Set G}
    (hA : IsStrongFolnerNet m A) : IsFolnerNet m A :=
  ⟨hA.1, fun K hK ↦ isNetLimit_div_zero_of_subset
    (fun i ↦ folnerSymmBoundary_subset_strongFolnerBoundary_inv_insert_one hK.2 (A i))
    (hA.2 (insert (1 : G) K⁻¹) ⟨hK.1.inv.insert 1, ⟨1, mem_insert 1 _⟩⟩)⟩

section VanHoveEquiv

variable {G ι : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [MeasurableSpace G] [Preorder ι]

/-- On a locally compact topological group, every strong Følner net is a van Hove net. -/
theorem IsStrongFolnerNet.isVanHoveNet {m : Measure G} {A : ι → Set G}
    (hA : IsStrongFolnerNet m A) : IsVanHoveNet m A := ⟨hA.1, fun K hK ↦ by
  obtain ⟨B, hB, hKB⟩ := exists_isCompactSymmNhdsOne_superset K hK.1
  exact isNetLimit_div_zero_of_subset (fun i ↦ (vanHoveBoundary_mono_left hKB (A i)).trans
    (vanHoveBoundary_subset_strongFolnerBoundary_sq hB.2.1 hB.2.2 (A i)))
    (hA.2 (B * B) (symmUnitCompactSets_subset_compactSets hB.sq.mem_symmUnitCompactSets))⟩

/-- On a locally compact topological group, every van Hove net is a strong Følner net. -/
theorem IsVanHoveNet.isStrongFolnerNet {m : Measure G} {A : ι → Set G}
    (hA : IsVanHoveNet m A) : IsStrongFolnerNet m A := ⟨hA.1, fun K hK ↦ by
  obtain ⟨B, hB, hKB⟩ := exists_isCompactSymmNhdsOne_superset K hK.1
  exact isNetLimit_div_zero_of_subset (fun i ↦ (strongFolnerBoundary_mono_left hKB (A i)).trans
    (strongFolnerBoundary_subset_vanHoveBoundary hB.2.1 (A i)))
    (hA.2 B (symmUnitCompactSets_subset_compactSets hB.mem_symmUnitCompactSets))⟩

/-- On a locally compact topological group, strong Følner nets and van Hove nets coincide. -/
theorem isStrongFolnerNet_iff_isVanHoveNet {m : Measure G} {A : ι → Set G} :
    IsStrongFolnerNet m A ↔ IsVanHoveNet m A :=
  ⟨IsStrongFolnerNet.isVanHoveNet, IsVanHoveNet.isStrongFolnerNet⟩

end VanHoveEquiv

private lemma interior_inv_eq_of_symm {G : Type*} [Group G] [TopologicalSpace G] [ContinuousInv G]
    {B : Set G} (hB_symm : B⁻¹ = B) : (interior B)⁻¹ = interior B := by
  have hsub : (interior B)⁻¹ ⊆ interior B :=
    interior_maximal ((inv_subset_inv.mpr (interior_subset (s := B))).trans_eq hB_symm)
      isOpen_interior.inv
  exact Subset.antisymm hsub (by simpa using inv_subset_inv.mpr hsub)

private lemma isNetLimit_biInter_div_one_iff {G ι : Type*} [Group G] [TopologicalSpace G]
    [ContinuousMul G] [T2Space G] [MeasurableSpace G] [BorelSpace G]
    [Preorder ι] [IsDirected ι (· ≤ ·)] [Nonempty ι] {m : Measure G}
    [IsFiniteMeasureOnCompacts m] {S : Set G} (h1 : (1 : G) ∈ S) {A : ι → Set G}
    (hA : ∀ i, A i ∈ posCompactSets m) :
    IsNetLimit (fun i ↦ m (⋂ s ∈ S, {s} * A i) / m (A i)) 1 ↔
      IsNetLimit (fun i ↦ m (A i \ (⋂ s ∈ S, {s} * A i)) / m (A i)) 0 := by
  refine isNetLimit_one_iff_zero_of_add_eq_one fun i ↦ ?_
  have hsub : (⋂ s ∈ S, {s} * A i) ⊆ A i := (biInter_subset_of_mem h1).trans (by simp)
  have hmeas : MeasurableSet (A i \ (⋂ s ∈ S, {s} * A i)) :=
    (hA i).1.isClosed.measurableSet.diff
      (isClosed_biInter fun _ _ ↦ (isCompact_singleton.mul (hA i).1).isClosed).measurableSet
  rw [← ENNReal.add_div, ← measure_union disjoint_sdiff_self_right hmeas,
    union_sdiff_cancel hsub, ENNReal.div_self (hA i).2.ne' (hA i).1.measure_lt_top.ne]

section LocallyCompactProp57

variable {G ι : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [T2Space G] [MeasurableSpace G] [BorelSpace G]
  [Preorder ι] [IsDirected ι (· ≤ ·)] [Nonempty ι]

/-- Six-way equivalence characterizing strong Følner nets via open and compact-neighborhood inner
parts and left-multiplied Følner, van Hove, and strong Følner boundary ratios over
`compactSets G`. -/
theorem strongFolnerNet_tfae (m : Measure G) [m.IsHaarMeasure] {A : ι → Set G}
    (hA : ∀ i, A i ∈ posCompactSets m) :
    List.TFAE [
      IsStrongFolnerNet m A,
      IsFolnerNet m A ∧ ∃ O : Set G, IsOpen O ∧ (1 : G) ∈ O ∧
        IsNetLimit (fun i ↦ m (⋂ o ∈ O, {o} * A i) / m (A i)) 1,
      IsFolnerNet m A ∧ ∀ K : Set G, IsCompactSymmNhdsOne K →
        IsNetLimit (fun i ↦ m (⋂ k ∈ K, {k} * A i) / m (A i)) 1,
      ∀ K ∈ compactSets G, ∀ L ∈ compactSets G,
        IsNetLimit (fun i ↦ m (L * folnerSymmBoundary K (A i)) / m (A i)) 0,
      ∀ K ∈ compactSets G, ∀ L ∈ compactSets G,
        IsNetLimit (fun i ↦ m (L * vanHoveBoundary K (A i)) / m (A i)) 0,
      ∀ K ∈ compactSets G, ∀ L ∈ compactSets G,
        IsNetLimit (fun i ↦ m (L * strongFolnerBoundary K (A i)) / m (A i)) 0] := by
  tfae_have 1 → 2 := fun h1 ↦ by
    obtain ⟨B, hB, -⟩ := exists_isCompactSymmNhdsOne_subset (univ_mem : (univ : Set G) ∈ 𝓝 1)
    let O : Set G := interior B
    have h1O : (1 : G) ∈ O := mem_interior_iff_mem_nhds.mpr hB.2.2
    have hOsymm : O⁻¹ = O := interior_inv_eq_of_symm hB.2.1
    refine ⟨h1.isFolnerNet, O, isOpen_interior, h1O, (isNetLimit_biInter_div_one_iff h1O hA).mpr <|
      isNetLimit_div_zero_of_subset (fun i x hx ↦ ?_)
        (h1.2 B (symmUnitCompactSets_subset_compactSets hB.mem_symmUnitCompactSets))⟩
    rw [← innerPart_eq_biInter_singleton_mul hOsymm h1O,
      sdiff_innerPart_eq_inter_strongFolnerBoundary h1O] at hx
    exact strongFolnerBoundary_mono_left interior_subset (A i) hx.2
  tfae_have 2 → 3 := fun ⟨hFol, O, hOopen, h1O, hOlim⟩ ↦ ⟨hFol, fun K hK ↦ by
    let IO : ι → Set G := fun i ↦ ⋂ o ∈ O, {o} * A i
    let IK : ι → Set G := fun i ↦ ⋂ k ∈ K, {k} * A i
    have hOdiff := (isNetLimit_biInter_div_one_iff h1O hA).mp hOlim
    obtain ⟨t, ht⟩ := hK.1.elim_finite_subcover (fun s : G ↦ {s} * O)
      (fun s ↦ by simpa [singleton_mul] using (Homeomorph.mulLeft s).isOpenMap O hOopen)
      (fun x _ ↦ mem_iUnion.mpr ⟨x, ⟨x, rfl, 1, h1O, mul_one x⟩⟩)
    refine (isNetLimit_biInter_div_one_iff (mem_of_mem_nhds hK.2.2) hA).mpr <|
      isNetLimit_zero_of_le (fun i ↦ ?_)
        (isNetLimit_zero_finset_sum t fun s _ ↦ isNetLimit_zero_add
          (hFol.2 {s⁻¹} ⟨isCompact_singleton, singleton_nonempty s⁻¹⟩) hOdiff)
    have hcov : A i \ IK i ⊆ ⋃ s ∈ t, (A i \ ({s} * IO i)) := fun x ⟨hxA, hxnot⟩ ↦ by
      rw [mem_iInter₂] at hxnot; push Not at hxnot; obtain ⟨k, hkK, hxk⟩ := hxnot
      obtain ⟨s, hst, hkso⟩ := mem_iUnion₂.mp (ht hkK)
      refine mem_biUnion hst ⟨hxA, fun hxs ↦ hxk (mem_singleton_mul_iff.mpr ?_)⟩
      simpa [mul_inv_rev, mul_assoc] using mem_singleton_mul_iff.mp
        (mem_iInter₂.mp (mem_singleton_mul_iff.mp hxs) (s⁻¹ * k) (mem_singleton_mul_iff.mp hkso))
    have hterm : ∀ s ∈ t, m (A i \ ({s} * IO i)) ≤
        m (folnerSymmBoundary {s⁻¹} (A i)) + m (A i \ IO i) := fun s _ ↦ by
      have hmul_eq : {s⁻¹} * (A i \ ({s} * IO i)) = ({s⁻¹} * A i) \ IO i := by
        ext y; simp only [Set.mem_sdiff, mem_singleton_mul_iff, inv_inv, inv_mul_cancel_left]
      have hsub_u : ({s⁻¹} * A i) \ IO i ⊆ folnerSymmBoundary {s⁻¹} (A i) ∪ (A i \ IO i) :=
        fun y ⟨hys, hynot⟩ ↦ by
          by_cases hyA : y ∈ A i
          · exact Or.inr ⟨hyA, hynot⟩
          · rw [folnerSymmBoundary_def]; exact Or.inl (Or.inl ⟨hys, hyA⟩)
      rw [← measure_singleton_mul_eq m s⁻¹, hmul_eq]
      exact (measure_mono hsub_u).trans (measure_union_le _ _)
    refine (ENNReal.div_le_div_right (((measure_mono hcov).trans
      (measure_biUnion_finset_le t _)).trans (Finset.sum_le_sum hterm)) _).trans_eq ?_
    rw [ENNReal.sum_div]; exact Finset.sum_congr rfl fun _ _ ↦ ENNReal.add_div⟩
  tfae_have 3 → 1 := fun ⟨hFol, hall⟩ ↦ ⟨hA, fun K hK ↦ by
    obtain ⟨B, hB, hKB⟩ := exists_isCompactSymmNhdsOne_superset K hK.1
    have h1B : (1 : G) ∈ B := mem_of_mem_nhds hB.2.2
    have h1B2 : (1 : G) ∈ B * B := ⟨1, h1B, 1, h1B, mul_one 1⟩
    refine isNetLimit_zero_of_le (fun i ↦ ?_) (isNetLimit_zero_add
      (hFol.2 (B * B) (symmUnitCompactSets_subset_compactSets hB.sq.mem_symmUnitCompactSets))
      ((isNetLimit_biInter_div_one_iff h1B hA).mp (hall B hB)))
    have hsub : strongFolnerBoundary K (A i) ⊆
        folnerSymmBoundary (B * B) (A i) ∪ (A i \ (⋂ k ∈ B, {k} * A i)) := fun x hx ↦ by
      have hxB := strongFolnerBoundary_mono_left hKB (A i) hx
      rw [strongFolnerBoundary_def, hB.2.1] at hxB
      rcases hxB with ⟨hxBA, b, hbB, y, hyAc, rfl⟩
      have hnotI : b * y ∉ ⋂ k ∈ B, {k} * A i := fun hxI ↦ hyAc (by
        simpa [inv_mul_cancel_left] using mem_singleton_mul_iff.mp (mem_iInter₂.mp hxI b hbB))
      by_cases hyA : b * y ∈ A i
      · exact Or.inr ⟨hyA, hnotI⟩
      · rw [folnerSymmBoundary_of_one_mem h1B2, mul_assoc]
        exact Or.inl ⟨⟨1, h1B, b * y, hxBA, one_mul _⟩, hyA⟩
    exact (ENNReal.div_le_div_right ((measure_mono hsub).trans (measure_union_le _ _)) _).trans_eq
      ENNReal.add_div⟩
  tfae_have 1 → 6 := fun h1 K hK L hL ↦ isNetLimit_div_zero_of_subset
    (fun i ↦ mul_strongFolnerBoundary_subset L K (A i))
    (h1.2 (K * L⁻¹) (mul_mem_compactSets hK (inv_mem_compactSets hL)))
  tfae_have 6 → 5 := fun h6 K hK L hL ↦ by
    obtain ⟨B, hB, hKB⟩ := exists_isCompactSymmNhdsOne_superset K hK.1
    exact isNetLimit_div_zero_of_subset (fun i ↦ mul_subset_mul_left
      ((vanHoveBoundary_mono_left hKB (A i)).trans
        (vanHoveBoundary_subset_strongFolnerBoundary_sq hB.2.1 hB.2.2 (A i))))
      (h6 (B * B) (symmUnitCompactSets_subset_compactSets hB.sq.mem_symmUnitCompactSets) L hL)
  tfae_have 5 → 4 := fun h5 K hK L hL ↦ by
    obtain ⟨B, hB, hKB⟩ := exists_isCompactSymmNhdsOne_superset (insert (1 : G) K) (hK.1.insert 1)
    have hinvB : insert (1 : G) K⁻¹ ⊆ B := insert_subset (mem_of_mem_nhds hB.2.2)
      (hB.2.1 ▸ inv_subset_inv.mpr ((subset_insert 1 K).trans hKB))
    exact isNetLimit_div_zero_of_subset (fun i ↦ mul_subset_mul_left
      ((folnerSymmBoundary_subset_strongFolnerBoundary_inv_insert_one hK.2 (A i)).trans
        ((strongFolnerBoundary_mono_left hinvB (A i)).trans
          (strongFolnerBoundary_subset_vanHoveBoundary hB.2.1 (A i)))))
      (h5 B (symmUnitCompactSets_subset_compactSets hB.mem_symmUnitCompactSets) L hL)
  tfae_have 4 → 1 := fun h4 ↦ ⟨hA, fun K hK ↦ by
    obtain ⟨B, hB, hKB⟩ := exists_isCompactSymmNhdsOne_superset K hK.1
    have hBc := symmUnitCompactSets_subset_compactSets hB.mem_symmUnitCompactSets
    exact isNetLimit_div_zero_of_subset (fun i ↦ (strongFolnerBoundary_mono_left hKB (A i)).trans
      (strongFolnerBoundary_subset_mul_folnerSymmBoundary hB.2.1 hB.2.2 (A i))) (h4 B hBc B hBc)⟩
  tfae_finish

/-- Equivalence of `IsStrongFolnerNet m A` with the left-multiplied boundary-ratio conditions over
`symmUnitCompactSets G` ($\mathcal{K}_{s0}(G)$). -/
theorem strongFolnerNet_symmUnitCompactSets_tfae (m : Measure G) [m.IsHaarMeasure]
    {A : ι → Set G} (hA : ∀ i, A i ∈ posCompactSets m) :
    List.TFAE [
      IsStrongFolnerNet m A,
      ∀ K ∈ symmUnitCompactSets G, ∀ L ∈ symmUnitCompactSets G,
        IsNetLimit (fun i ↦ m (L * folnerSymmBoundary K (A i)) / m (A i)) 0,
      ∀ K ∈ symmUnitCompactSets G, ∀ L ∈ symmUnitCompactSets G,
        IsNetLimit (fun i ↦ m (L * vanHoveBoundary K (A i)) / m (A i)) 0,
      ∀ K ∈ symmUnitCompactSets G, ∀ L ∈ symmUnitCompactSets G,
        IsNetLimit (fun i ↦ m (L * strongFolnerBoundary K (A i)) / m (A i)) 0] := by
  tfae_have 1 → 4 := fun h1 K hK L hL ↦ by
    have h16 := (strongFolnerNet_tfae m hA).out 1 6
    exact h16.mp h1 K (symmUnitCompactSets_subset_compactSets hK)
      L (symmUnitCompactSets_subset_compactSets hL)
  tfae_have 4 → 3 := fun h4 K hK L hL ↦ by
    obtain ⟨B, hB, hKB⟩ := exists_isCompactSymmNhdsOne_superset K hK.1
    exact isNetLimit_div_zero_of_subset (fun i ↦ mul_subset_mul_left
      ((vanHoveBoundary_mono_left hKB (A i)).trans
        (vanHoveBoundary_subset_strongFolnerBoundary_sq hB.2.1 hB.2.2 (A i))))
      (h4 (B * B) (sq_mem_symmUnitCompactSets hB.mem_symmUnitCompactSets) L hL)
  tfae_have 3 → 2 := fun h3 K hK L hL ↦ isNetLimit_div_zero_of_subset
    (fun i ↦ mul_subset_mul_left
      (folnerSymmBoundary_subset_vanHoveBoundary_of_one_mem hK.2.2 (A i))) (h3 K hK L hL)
  tfae_have 2 → 1 := fun h2 ↦ ⟨hA, fun K hK ↦ by
    obtain ⟨B, hB, hKB⟩ := exists_isCompactSymmNhdsOne_superset K hK.1
    have hBs : B ∈ symmUnitCompactSets G := hB.mem_symmUnitCompactSets
    exact isNetLimit_div_zero_of_subset (fun i ↦ (strongFolnerBoundary_mono_left hKB (A i)).trans
      (strongFolnerBoundary_subset_mul_folnerSymmBoundary hB.2.1 hB.2.2 (A i))) (h2 B hBs B hBs)⟩
  tfae_finish

/-- Thickening construction of strong Følner nets: if `A` is a Følner net and `L` is a compact
symmetric unit neighborhood, then `fun i ↦ L * A i` is a strong Følner net. -/
theorem IsFolnerNet.strongFolnerNet_mul_left {m : Measure G} [m.IsHaarMeasure] {A : ι → Set G}
    (hFol : IsFolnerNet m A) {L : Set G} (hL : IsCompactSymmNhdsOne L) :
    IsStrongFolnerNet m (fun i ↦ L * A i) := by
  have hLc : L ∈ compactSets G := symmUnitCompactSets_subset_compactSets hL.mem_symmUnitCompactSets
  have h1L : (1 : G) ∈ L := mem_of_mem_nhds hL.2.2
  have hLA_pos : ∀ i, L * A i ∈ posCompactSets m := fun i ↦
    mul_left_mem_posCompactSets hLc (hFol.1 i)
  have hsubA : ∀ i, A i ⊆ L * A i := fun i a ha ↦ ⟨1, h1L, a, ha, one_mul a⟩
  have hLA_folner : IsFolnerNet m (fun i ↦ L * A i) := ⟨hLA_pos, fun K hK ↦ by
    refine isNetLimit_zero_of_le (fun i ↦ ?_)
      (isNetLimit_zero_add (hFol.2 (K * L) (mul_mem_compactSets hK hLc)) (hFol.2 L hLc))
    have htri : folnerSymmBoundary K (L * A i) ⊆
        folnerSymmBoundary (K * L) (A i) ∪ folnerSymmBoundary L (A i) := fun x hx ↦ by
      rw [folnerSymmBoundary_def, ← mul_assoc, mem_symmDiff] at hx
      rw [folnerSymmBoundary_def, folnerSymmBoundary_def, mem_union, mem_symmDiff, mem_symmDiff]
      by_cases hxA : x ∈ A i <;> tauto
    exact (ENNReal.div_le_div ((measure_mono htri).trans (measure_union_le _ _))
      (measure_mono (hsubA i))).trans_eq ENNReal.add_div⟩
  let O : Set G := interior L
  have h1O : (1 : G) ∈ O := mem_interior_iff_mem_nhds.mpr hL.2.2
  have hOsymm : O⁻¹ = O := interior_inv_eq_of_symm hL.2.1
  have h21 := (strongFolnerNet_tfae m hLA_pos).out 2 1
  refine h21.mp ⟨hLA_folner, O, isOpen_interior, h1O,
    (isNetLimit_biInter_div_one_iff h1O hLA_pos).mpr <|
      isNetLimit_zero_of_le (fun i ↦ ?_) (hFol.2 L hLc)⟩
  have hA_in_I : A i ⊆ ⋂ o ∈ O, {o} * (L * A i) := fun a ha ↦
    mem_iInter₂.mpr fun o ho ↦ mem_singleton_mul_iff.mpr <| by
      have ho_inv : o⁻¹ ∈ O := hOsymm ▸ inv_mem_inv.mpr ho
      exact ⟨o⁻¹, interior_subset ho_inv, a, ha, rfl⟩
  have hsdiff : (L * A i) \ (⋂ o ∈ O, {o} * (L * A i)) ⊆ folnerSymmBoundary L (A i) := by
    rw [folnerSymmBoundary_of_one_mem h1L]; exact sdiff_subset_sdiff Subset.rfl hA_in_I
  exact ENNReal.div_le_div (measure_mono hsdiff) (measure_mono (hsubA i))

end LocallyCompactProp57

/-- On a discrete topological group, every Følner net is a strong Følner net. -/
theorem isStrongFolnerNet_iff_isFolnerNet_of_discreteTopology {G ι : Type*} [Group G]
    [TopologicalSpace G] [DiscreteTopology G] [MeasurableSpace G] [BorelSpace G]
    [Preorder ι] [IsDirected ι (· ≤ ·)] [Nonempty ι] {m : Measure G} [m.IsHaarMeasure]
    {A : ι → Set G} : IsStrongFolnerNet m A ↔ IsFolnerNet m A := by
  refine ⟨IsStrongFolnerNet.isFolnerNet, fun hFol ↦ ?_⟩
  have h21 := (strongFolnerNet_tfae m hFol.1).out 2 1
  refine h21.mp ⟨hFol, {(1 : G)}, isOpen_discrete _, rfl, ?_⟩
  rw [isNetLimit_biInter_div_one_iff rfl hFol.1, isNetLimit_iff_tendsto]
  simp

section StrongExistence

variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [T2Space G] [MeasurableSpace G] [BorelSpace G]

/-- Every amenable locally compact Hausdorff Borel group `G : Type u` admits a strong Følner net
indexed by a nonempty directed partially ordered set in `Type u`. -/
theorem exists_isStrongFolnerNet_of_amenable [Amenable G] (m : Measure G) [m.IsHaarMeasure] :
    ∃ (ι : Type u) (_ : PartialOrder ι) (_ : IsDirected ι (· ≤ ·)) (_ : Nonempty ι)
      (A : ι → Set G), IsStrongFolnerNet m A := by
  obtain ⟨ι, instPO, instDir, instNe, A, hA⟩ := exists_isFolnerNet_of_amenable m
  obtain ⟨L, hL, -⟩ := exists_isCompactSymmNhdsOne_subset (univ_mem : (univ : Set G) ∈ 𝓝 (1 : G))
  exact ⟨ι, instPO, instDir, instNe, fun i ↦ L * A i, hA.strongFolnerNet_mul_left hL⟩

/-- Amenability of `G : Type u` is equivalent to the existence of a strong Følner net over a
nonempty directed partially ordered set. -/
theorem amenable_iff_exists_isStrongFolnerNet (m : Measure G) [m.IsHaarMeasure] :
    Amenable G ↔ ∃ (ι : Type u) (_ : PartialOrder ι) (_ : IsDirected ι (· ≤ ·)) (_ : Nonempty ι)
      (A : ι → Set G), IsStrongFolnerNet m A :=
  ⟨fun _ ↦ exists_isStrongFolnerNet_of_amenable m,
    fun ⟨_, _, _, _, _, hA⟩ ↦ hA.isFolnerNet.amenable⟩

/-- Every $\sigma$-compact amenable locally compact Hausdorff Borel group equipped with a left
Haar measure `m` admits a strong Følner sequence `ℕ → Set G`. -/
theorem exists_strongFolnerSeq_of_sigmaCompact_amenable [SigmaCompactSpace G] [Amenable G]
    (m : Measure G) [m.IsHaarMeasure] : ∃ A : ℕ → Set G, IsStrongFolnerNet m A := by
  obtain ⟨F, hF⟩ := exists_folnerSeq_of_sigmaCompact_amenable m
  obtain ⟨L, hL, -⟩ := exists_isCompactSymmNhdsOne_subset (univ_mem : (univ : Set G) ∈ 𝓝 (1 : G))
  exact ⟨fun n ↦ L * F n, hF.strongFolnerNet_mul_left hL⟩

end StrongExistence

/-! ### 4. Asymptotic boundary invariance for upper translation bounded measures -/

section UpperTranslationBoundedInvariance

private lemma closure_subset_mul_of_nhds_one {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] {V : Set G} (hV : V ∈ 𝓝 (1 : G)) (T : Set G) :
    closure T ⊆ V * T := fun x hx ↦ by
  have hmem : {y : G | x * y⁻¹ ∈ V} ∈ 𝓝 x :=
    (continuous_const.mul continuous_inv).continuousAt.preimage_mem_nhds (by simpa using hV)
  obtain ⟨y, hyV, hyT⟩ := mem_closure_iff_nhds.mp hx _ hmem
  exact ⟨x * y⁻¹, hyV, y, hyT, inv_mul_cancel_right x y⟩

variable {G ι : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [T2Space G] [MeasurableSpace G] [BorelSpace G]
  [Preorder ι] [IsDirected ι (· ≤ ·)] [Nonempty ι]

private lemma isNetLimit_iSup_div_zero_of_isUpperTranslationBounded (m : Measure G)
    [m.IsHaarMeasure] [m.IsMulRightInvariant] {ν : Measure G} (hν : IsUpperTranslationBounded ν)
    {A S : ι → Set G} {L : Set G} (hL : L ∈ compactSets G)
    (hrel : ∀ i, ∃ C : Set G, IsCompact C ∧ S i ⊆ C)
    (hlim : ∀ M ∈ compactSets G, IsNetLimit (fun i ↦ m (M * S i) / m (A i)) 0) :
    IsNetLimit (fun i ↦ ⨆ s : G, ν ((L * S i) * {s}) / m (A i)) 0 := by
  obtain ⟨C_u, _, B_u, hBu, hBu_sq⟩ := hν.exists_sq_le
  obtain ⟨V, hV, -⟩ := exists_isCompactSymmNhdsOne_subset (univ_mem : (univ : Set G) ∈ 𝓝 (1 : G))
  have hM_c : (B_u * V) * L ∈ compactSets G := mul_mem_compactSets
    (mul_mem_compactSets (symmUnitCompactSets_subset_compactSets hBu.mem_symmUnitCompactSets)
      (symmUnitCompactSets_subset_compactSets hV.mem_symmUnitCompactSets)) hL
  have hc_top : ENNReal.ofReal C_u / m B_u ≠ ⊤ :=
    ENNReal.div_ne_top ENNReal.ofReal_ne_top (m.measure_pos_of_mem_nhds hBu.2.2).ne'
  refine isNetLimit_zero_of_le (fun i ↦ iSup_le fun s ↦ ?_)
    (isNetLimit_zero_const_mul hc_top (hlim ((B_u * V) * L) hM_c))
  obtain ⟨C, hCc, hSC⟩ := hrel i
  have hclos_comp : IsCompact (closure (L * S i)) :=
    (hL.1.mul hCc).of_isClosed_subset isClosed_closure
      (closure_minimal (mul_subset_mul_left hSC) (hL.1.mul hCc).isClosed)
  have hsub_clos : B_u * closure (L * S i) ⊆ ((B_u * V) * L) * S i := by
    simpa only [mul_assoc] using
      mul_subset_mul_left (s := B_u) (closure_subset_mul_of_nhds_one hV.2.2 (L * S i))
  have hν_le : ν ((L * S i) * {s}) ≤
      (ENNReal.ofReal C_u / m B_u) * m (((B_u * V) * L) * S i) :=
    calc ν ((L * S i) * {s})
        ≤ ν (closure (L * S i) * {s}) := measure_mono (mul_subset_mul_right subset_closure)
      _ ≤ (ENNReal.ofReal C_u / m B_u) * m (B_u * (closure (L * S i) * {s})) :=
          measure_le_of_sq_upper_bound m hBu hBu_sq (hclos_comp.mul isCompact_singleton)
      _ = (ENNReal.ofReal C_u / m B_u) * m (B_u * closure (L * S i)) := by
          rw [← mul_assoc, measure_mul_singleton_eq]
      _ ≤ (ENNReal.ofReal C_u / m B_u) * m (((B_u * V) * L) * S i) :=
          mul_le_mul_right (measure_mono hsub_clos) _
  exact (ENNReal.div_le_div_right hν_le _).trans_eq (by simp only [div_eq_mul_inv, mul_assoc])

/-- On a unimodular locally compact group, if `ν` is upper translation bounded and `A` is a strong
Følner net, then `⨆ s : G, ν (L * folnerSymmBoundary K (A i * {s})) / m (A i)` converges to `0`
for all `K, L ∈ compactSets G`. -/
theorem isNetLimit_iSup_folnerSymmBoundary_of_isUpperTranslationBounded (m : Measure G)
    [m.IsHaarMeasure] [m.IsMulRightInvariant] {ν : Measure G} (hν : IsUpperTranslationBounded ν)
    {A : ι → Set G} (hA : IsStrongFolnerNet m A) {K L : Set G} (hK : K ∈ compactSets G)
    (hL : L ∈ compactSets G) :
    IsNetLimit (fun i ↦ ⨆ s : G, ν (L * folnerSymmBoundary K (A i * {s})) / m (A i)) 0 := by
  have h14 := (strongFolnerNet_tfae m hA.1).out 1 4
  simpa only [folnerSymmBoundary_mul_right, ← mul_assoc] using
    isNetLimit_iSup_div_zero_of_isUpperTranslationBounded m hν hL
      (fun i ↦ ⟨(K * A i) ∪ A i, (hK.1.mul (hA.1 i).1).union (hA.1 i).1,
        by rw [folnerSymmBoundary_def]; exact symmDiff_subset_union⟩)
      (fun M hM ↦ h14.mp hA K hK M hM)

/-- On a unimodular locally compact group, if `ν` is upper translation bounded and `A` is a strong
Følner net, then `⨆ s : G, ν (L * strongFolnerBoundary K (A i * {s})) / m (A i)` converges to `0`
for all `K, L ∈ compactSets G`. -/
theorem isNetLimit_iSup_strongFolnerBoundary_of_isUpperTranslationBounded (m : Measure G)
    [m.IsHaarMeasure] [m.IsMulRightInvariant] {ν : Measure G} (hν : IsUpperTranslationBounded ν)
    {A : ι → Set G} (hA : IsStrongFolnerNet m A) {K L : Set G} (hK : K ∈ compactSets G)
    (hL : L ∈ compactSets G) :
    IsNetLimit (fun i ↦ ⨆ s : G, ν (L * strongFolnerBoundary K (A i * {s})) / m (A i)) 0 := by
  have h16 := (strongFolnerNet_tfae m hA.1).out 1 6
  simpa only [strongFolnerBoundary_mul_right, ← mul_assoc] using
    isNetLimit_iSup_div_zero_of_isUpperTranslationBounded m hν hL
      (fun i ↦ ⟨K⁻¹ * A i, hK.1.inv.mul (hA.1 i).1,
        by rw [strongFolnerBoundary_def]; exact inter_subset_left⟩)
      (fun M hM ↦ h16.mp hA K hK M hM)

/-- On a unimodular locally compact group, if `ν` is upper translation bounded and `A` is a strong
Følner net, then `⨆ s : G, ν (L * vanHoveBoundary K (A i * {s})) / m (A i)` converges to `0` for
all `K, L ∈ compactSets G`. -/
theorem isNetLimit_iSup_vanHoveBoundary_of_isUpperTranslationBounded (m : Measure G)
    [m.IsHaarMeasure] [m.IsMulRightInvariant] {ν : Measure G} (hν : IsUpperTranslationBounded ν)
    {A : ι → Set G} (hA : IsStrongFolnerNet m A) {K L : Set G} (hK : K ∈ compactSets G)
    (hL : L ∈ compactSets G) :
    IsNetLimit (fun i ↦ ⨆ s : G, ν (L * vanHoveBoundary K (A i * {s})) / m (A i)) 0 := by
  have h15 := (strongFolnerNet_tfae m hA.1).out 1 5
  simpa only [vanHoveBoundary_mul_right, ← mul_assoc] using
    isNetLimit_iSup_div_zero_of_isUpperTranslationBounded m hν hL
      (fun i ↦ ⟨(K * A i) ∪ A i, (hK.1.mul (hA.1 i).1).union (hA.1 i).1, by
        rw [vanHoveBoundary_def]; exact union_subset_union inter_subset_left inter_subset_right⟩)
      (fun M hM ↦ h15.mp hA K hK M hM)

/-- Combined supremum-over-`compactSets G` formulation of asymptotic boundary invariance for upper
translation bounded measures along strong Følner nets on unimodular groups. -/
theorem iSup_netLimsup_boundary_of_isUpperTranslationBounded (m : Measure G)
    [m.IsHaarMeasure] [m.IsMulRightInvariant] {ν : Measure G} (hν : IsUpperTranslationBounded ν)
    {A : ι → Set G} (hA : IsStrongFolnerNet m A) :
    (⨆ K ∈ compactSets G, ⨆ L ∈ compactSets G,
      netLimsup (fun i ↦ ⨆ s : G, ν (L * folnerSymmBoundary K (A i * {s})) / m (A i))) = 0 ∧
    (⨆ K ∈ compactSets G, ⨆ L ∈ compactSets G,
      netLimsup (fun i ↦ ⨆ s : G, ν (L * strongFolnerBoundary K (A i * {s})) / m (A i))) = 0 ∧
    (⨆ K ∈ compactSets G, ⨆ L ∈ compactSets G,
      netLimsup (fun i ↦ ⨆ s : G, ν (L * vanHoveBoundary K (A i * {s})) / m (A i))) = 0 := by
  refine ⟨?_, ?_, ?_⟩ <;> simp_rw [ENNReal.iSup_eq_zero, ← isNetLimit_zero_iff_netLimsup_eq_zero]
  · exact fun _ hK _ hL ↦
      isNetLimit_iSup_folnerSymmBoundary_of_isUpperTranslationBounded m hν hA hK hL
  · exact fun _ hK _ hL ↦
      isNetLimit_iSup_strongFolnerBoundary_of_isUpperTranslationBounded m hν hA hK hL
  · exact fun _ hK _ hL ↦
      isNetLimit_iSup_vanHoveBoundary_of_isUpperTranslationBounded m hν hA hK hL

end UpperTranslationBoundedInvariance

/-! ### 5. Net densities and Beurling net densities -/

section BasicNetDensities

variable {G ι : Type*} [MeasurableSpace G] [Preorder ι]

/-- The **lower density** $D^-_{\mathcal{A}} = \liminf_{i \in \iota} \frac{\nu(A_i)}{m(A_i)}$. -/
noncomputable def lowerNetDensity (m ν : Measure G) (A : ι → Set G) : ℝ≥0∞ :=
  netLiminf (fun i ↦ ν (A i) / m (A i))

theorem lowerNetDensity_def (m ν : Measure G) (A : ι → Set G) :
    lowerNetDensity m ν A = netLiminf (fun i ↦ ν (A i) / m (A i)) := by rfl

/-- The **upper density** $D^+_{\mathcal{A}} = \limsup_{i \in \iota} \frac{\nu(A_i)}{m(A_i)}$. -/
noncomputable def upperNetDensity (m ν : Measure G) (A : ι → Set G) : ℝ≥0∞ :=
  netLimsup (fun i ↦ ν (A i) / m (A i))

theorem upperNetDensity_def (m ν : Measure G) (A : ι → Set G) :
    upperNetDensity m ν A = netLimsup (fun i ↦ ν (A i) / m (A i)) := by rfl

/-- A measure `ν` **has net density** `d` with respect to `m` along `A` if
`lowerNetDensity m ν A = d` and `upperNetDensity m ν A = d`. -/
def HasNetDensity (m ν : Measure G) (A : ι → Set G) (d : ℝ≥0∞) : Prop :=
  lowerNetDensity m ν A = d ∧ upperNetDensity m ν A = d

theorem hasNetDensity_def (m ν : Measure G) (A : ι → Set G) (d : ℝ≥0∞) :
    HasNetDensity m ν A d ↔ lowerNetDensity m ν A = d ∧ upperNetDensity m ν A = d := by rfl

@[simp, grind =]
theorem hasNetDensity_iff {m ν : Measure G} {A : ι → Set G} {d : ℝ≥0∞} :
    HasNetDensity m ν A d ↔ lowerNetDensity m ν A = d ∧ upperNetDensity m ν A = d := by rfl

/-- Over a nonempty directed preorder, `HasNetDensity m ν A d` holds iff `ν (A i) / m (A i)`
converges to `d`. -/
theorem hasNetDensity_iff_isNetLimit [IsDirected ι (· ≤ ·)] [Nonempty ι]
    {m ν : Measure G} {A : ι → Set G} {d : ℝ≥0∞} :
    HasNetDensity m ν A d ↔ IsNetLimit (fun i ↦ ν (A i) / m (A i)) d := by
  rw [hasNetDensity_iff, lowerNetDensity_def, upperNetDensity_def,
    isNetLimit_iff_netLiminf_eq_and_netLimsup_eq]

/-- Over a directed preorder, $D^-_{\mathcal{A}} \le D^+_{\mathcal{A}}$. -/
theorem lowerNetDensity_le_upperNetDensity [IsDirected ι (· ≤ ·)]
    (m ν : Measure G) (A : ι → Set G) : lowerNetDensity m ν A ≤ upperNetDensity m ν A :=
  netLiminf_le_netLimsup _

end BasicNetDensities

section BeurlingNetDensities

variable {G ι : Type*} [Mul G] [MeasurableSpace G] [Preorder ι]

/-- The **lower net Beurling density**
$B^-_{\mathcal{A}} = \liminf_{i \in \iota} \frac{\inf_{s \in G} \nu(A_i s)}{m(A_i)}$. -/
noncomputable def lowerNetBeurlingDensity (m ν : Measure G) (A : ι → Set G) : ℝ≥0∞ :=
  netLiminf (fun i ↦ (⨅ s : G, ν (A i * {s})) / m (A i))

theorem lowerNetBeurlingDensity_def (m ν : Measure G) (A : ι → Set G) :
    lowerNetBeurlingDensity m ν A = netLiminf (fun i ↦ (⨅ s : G, ν (A i * {s})) / m (A i)) := by
  rfl

/-- When `m` is locally finite and `∀ i, A i ∈ posCompactSets m`, division by `m (A i)` commutes
with the infimum over `s : G` in `lowerNetBeurlingDensity`. -/
theorem lowerNetBeurlingDensity_eq_netLiminf_iInf_div [TopologicalSpace G] {m : Measure G}
    [IsFiniteMeasureOnCompacts m] (ν : Measure G) {A : ι → Set G}
    (hA : ∀ i, A i ∈ posCompactSets m) :
    lowerNetBeurlingDensity m ν A = netLiminf (fun i ↦ ⨅ s : G, ν (A i * {s}) / m (A i)) := by
  rw [lowerNetBeurlingDensity_def]
  congr 1; ext i; exact ENNReal.iInf_div_of_ne (hA i).2.ne' (hA i).1.measure_lt_top.ne

/-- The **upper net Beurling density**
$B^+_{\mathcal{A}} = \limsup_{i \in \iota} \frac{\sup_{s \in G} \nu(A_i s)}{m(A_i)}$. -/
noncomputable def upperNetBeurlingDensity (m ν : Measure G) (A : ι → Set G) : ℝ≥0∞ :=
  netLimsup (fun i ↦ (⨆ s : G, ν (A i * {s})) / m (A i))

theorem upperNetBeurlingDensity_def (m ν : Measure G) (A : ι → Set G) :
    upperNetBeurlingDensity m ν A = netLimsup (fun i ↦ (⨆ s : G, ν (A i * {s})) / m (A i)) := by
  rfl

/-- Division by `m (A i)` commutes with the supremum over `s : G` in `upperNetBeurlingDensity`. -/
theorem upperNetBeurlingDensity_eq_netLimsup_iSup_div (m ν : Measure G) (A : ι → Set G) :
    upperNetBeurlingDensity m ν A = netLimsup (fun i ↦ ⨆ s : G, ν (A i * {s}) / m (A i)) := by
  rw [upperNetBeurlingDensity_def]
  congr 1; ext i; exact ENNReal.iSup_div (fun s : G ↦ ν (A i * {s})) (m (A i))

end BeurlingNetDensities

section MonoidInequalities

variable {G ι : Type*} [MulOneClass G] [MeasurableSpace G] [Preorder ι]

/-- For any net `A : ι → Set G` on a monoid `G`, $B^-_{\mathcal{A}} \le D^-_{\mathcal{A}}$. -/
theorem lowerNetBeurlingDensity_le_lowerNetDensity (m ν : Measure G) (A : ι → Set G) :
    lowerNetBeurlingDensity m ν A ≤ lowerNetDensity m ν A := by
  rw [lowerNetBeurlingDensity_def, lowerNetDensity_def]
  refine netLiminf_mono fun i ↦ ENNReal.div_le_div_right ?_ _
  have h1 : A i * {(1 : G)} = A i := by simp [Set.mul_singleton]
  exact (iInf_le (fun s : G ↦ ν (A i * {s})) 1).trans_eq (congrArg ν h1)

/-- For any net `A : ι → Set G` on a monoid `G`, $D^+_{\mathcal{A}} \le B^+_{\mathcal{A}}$. -/
theorem upperNetDensity_le_upperNetBeurlingDensity (m ν : Measure G) (A : ι → Set G) :
    upperNetDensity m ν A ≤ upperNetBeurlingDensity m ν A := by
  rw [upperNetDensity_def, upperNetBeurlingDensity_def]
  refine netLimsup_mono fun i ↦ ENNReal.div_le_div_right ?_ _
  have h1 : A i * {(1 : G)} = A i := by simp [Set.mul_singleton]
  exact (congrArg ν h1.symm).trans_le (le_iSup (fun s : G ↦ ν (A i * {s})) 1)

end MonoidInequalities

section UnimodularBounds

variable {G ι : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
  [MeasurableSpace G] [BorelSpace G] [Preorder ι] [IsDirected ι (· ≤ ·)] [Nonempty ι]

/-- On a unimodular topological group, if `ν` is upper translation bounded and `A` is a Følner net,
then `upperNetBeurlingDensity m ν A < ⊤`. -/
theorem IsFolnerNet.upperNetBeurlingDensity_lt_top_of_isUpperTranslationBounded
    {m : Measure G} [m.IsHaarMeasure] [m.IsMulRightInvariant] {ν : Measure G}
    (hν : IsUpperTranslationBounded ν) {A : ι → Set G} (hA : IsFolnerNet m A) :
    upperNetBeurlingDensity m ν A < ⊤ := by
  obtain ⟨C_u, _, B_u, hBu, hBu_sq⟩ := hν.exists_sq_le
  have hc_top : ENNReal.ofReal C_u / m B_u ≠ ⊤ :=
    ENNReal.div_ne_top ENNReal.ofReal_ne_top (m.measure_pos_of_mem_nhds hBu.2.2).ne'
  have hlim_prod := isNetLimit_const_mul_one hc_top
    (hA.isNetLimit_measure_mul_div_one
      (symmUnitCompactSets_subset_compactSets hBu.mem_symmUnitCompactSets))
  refine (le_of_le_of_eq ?_ hlim_prod.netLimsup_eq).trans_lt hc_top.lt_top
  rw [upperNetBeurlingDensity_def]; refine netLimsup_mono fun i ↦ ?_
  have hsup : (⨆ s : G, ν (A i * {s})) ≤ (ENNReal.ofReal C_u / m B_u) * m (B_u * A i) :=
    iSup_le fun s ↦ (measure_le_of_sq_upper_bound m hBu hBu_sq
      ((hA.1 i).1.mul isCompact_singleton)).trans_eq (by rw [← mul_assoc, measure_mul_singleton_eq])
  exact (ENNReal.div_le_div_right hsup _).trans_eq (by simp only [div_eq_mul_inv, mul_assoc])

/-- On a unimodular topological group, if `ν` is upper translation bounded and `A` is a strong
Følner net, then `upperNetBeurlingDensity m ν A < ⊤`. -/
theorem upperNetBeurlingDensity_lt_top_of_isUpperTranslationBounded
    {m : Measure G} [m.IsHaarMeasure] [m.IsMulRightInvariant] {ν : Measure G}
    (hν : IsUpperTranslationBounded ν) {A : ι → Set G} (hA : IsStrongFolnerNet m A) :
    upperNetBeurlingDensity m ν A < ⊤ :=
  hA.isFolnerNet.upperNetBeurlingDensity_lt_top_of_isUpperTranslationBounded hν

/-- On a unimodular locally compact group, if `ν` is lower translation bounded and `A` is a strong
Følner net, then `0 < lowerNetBeurlingDensity m ν A`. -/
theorem lowerNetBeurlingDensity_pos_of_isLowerTranslationBounded [LocallyCompactSpace G]
    {m : Measure G} [m.IsHaarMeasure] [m.IsMulRightInvariant] {ν : Measure G}
    (hν : IsLowerTranslationBounded ν) {A : ι → Set G} (hA : IsStrongFolnerNet m A) :
    0 < lowerNetBeurlingDensity m ν A := by
  obtain ⟨C_l, hCl_pos, B_l, hBl, hBl_low⟩ := isLowerTranslationBounded_iff.mp hν
  have hc_pos : 0 < ENNReal.ofReal C_l / m (B_l * B_l) :=
    ENNReal.div_pos (ENNReal.ofReal_pos.mpr hCl_pos).ne' hBl.sq.1.measure_lt_top.ne
  have hc_top : ENNReal.ofReal C_l / m (B_l * B_l) ≠ ⊤ :=
    ENNReal.div_ne_top ENNReal.ofReal_ne_top (m.measure_pos_of_mem_nhds hBl.sq.2.2).ne'
  have h13 := (strongFolnerNet_tfae m hA.1).out 1 3
  have hlim_prod := isNetLimit_const_mul_one hc_top ((h13.mp hA).2 B_l hBl)
  refine hc_pos.trans_le ?_
  rw [lowerNetBeurlingDensity_def, ← hlim_prod.netLiminf_eq]; refine netLiminf_mono fun i ↦ ?_
  let I : Set G := ⋂ k ∈ B_l, {k} * A i
  have hIc : IsCompact I := (hA.1 i).1.of_isClosed_subset
    (isClosed_biInter fun _ _ ↦ (isCompact_singleton.mul (hA.1 i).1).isClosed)
    ((biInter_subset_of_mem (mem_of_mem_nhds hBl.2.2)).trans (by simp))
  have hBlI : B_l * I ⊆ A i := by
    rintro _ ⟨b, hb, x, hxI, rfl⟩
    simpa [inv_inv] using
      mem_singleton_mul_iff.mp (mem_iInter₂.mp hxI b⁻¹ (hBl.2.1 ▸ inv_mem_inv.mpr hb))
  have hinf : (ENNReal.ofReal C_l / m (B_l * B_l)) * m I ≤ ⨅ s : G, ν (A i * {s}) :=
    le_iInf fun s ↦ (by rw [measure_mul_singleton_eq m I s] :
      (ENNReal.ofReal C_l / m (B_l * B_l)) * m I =
        (ENNReal.ofReal C_l / m (B_l * B_l)) * m (I * {s})).trans_le <|
      (measure_mul_ge_of_lower_bound m hBl hBl_low (hIc.mul isCompact_singleton)).trans <| by
        rw [← mul_assoc]; exact measure_mono (mul_subset_mul_right hBlI)
  exact (by simp only [div_eq_mul_inv, mul_assoc] :
    (ENNReal.ofReal C_l / m (B_l * B_l)) * (m I / m (A i)) =
      ((ENNReal.ofReal C_l / m (B_l * B_l)) * m I) / m (A i)).trans_le
    (ENNReal.div_le_div_right hinf _)

end UnimodularBounds

end Papers.arxiv_2107_04760

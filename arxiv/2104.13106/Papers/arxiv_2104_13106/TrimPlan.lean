module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Gennaro Auricchio and Marco Veneroni, "On the Structure of Optimal Transportation Plans between
Discrete Measures", arXiv:2104.13106 (v1), https://arxiv.org/abs/2104.13106. Original paper
copyright (c) 2021 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import TauCeti.MeasureTheory.OptimalTransport.Cost.Basic

/-!
# Discrete Optimal Transport Plans, Trim Plans, and Acyclicity

This module develops finitely supported discrete measures on general measurable spaces with
measurable singletons, real-valued optimal transport plans (`IsRealOptimalCoupling`) bridging to
`TauCeti.IsOptimalCoupling`, trim optimal plans (`IsTrimPlan`) minimizing support cardinality,
restriction inheritance, and the Dantzig–Thapa acyclicity and leaf-existence theorems for the
bipartite support graph of a trim plan.

All declarations live in `namespace Papers.arxiv_2104_13106`. Working over general
`{X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]` with
`[MeasurableSingletonClass X] [MeasurableSingletonClass Y]` ensures all results apply uniformly
both to finite discrete types (`Fintype`) and to discrete measures supported in Euclidean space
`EuclideanSpace ℝ (Fin d)`.

## Main declarations

- **Discrete finite support & atom support**:
  - `Papers.arxiv_2104_13106.IsFinitelySupported`,
    `Papers.arxiv_2104_13106.isFinitelySupported_def`,
    `Papers.arxiv_2104_13106.isFinitelySupported_iff`,
    `Papers.arxiv_2104_13106.IsFinitelySupported.isFiniteMeasure`,
    `Papers.arxiv_2104_13106.IsFinitelySupported.of_le`,
    `Papers.arxiv_2104_13106.IsFinitelySupported.add`,
    `Papers.arxiv_2104_13106.IsFinitelySupported.sub`,
    `Papers.arxiv_2104_13106.IsFinitelySupported.restrict`,
    `Papers.arxiv_2104_13106.IsFinitelySupported.smul`,
    `Papers.arxiv_2104_13106.isFinitelySupported_zero`,
    `Papers.arxiv_2104_13106.isFinitelySupported_dirac`,
    `Papers.arxiv_2104_13106.isFinitelySupported_finset_sum`,
    `Papers.arxiv_2104_13106.isFinitelySupported_finset_sum_dirac`,
    `Papers.arxiv_2104_13106.isFinitelySupported_of_fintype`.
  - `Papers.arxiv_2104_13106.atomSupport`, `Papers.arxiv_2104_13106.atomSupport_def`,
    `Papers.arxiv_2104_13106.mem_atomSupport_iff`,
    `Papers.arxiv_2104_13106.IsFinitelySupported.finite_atomSupport`,
    `Papers.arxiv_2104_13106.IsFinitelySupported.atomSupportFinset`,
    `Papers.arxiv_2104_13106.IsFinitelySupported.eq_sum_dirac_atomSupportFinset`,
    `Papers.arxiv_2104_13106.IsFinitelySupported.measure_compl_atomSupport_eq_zero`,
    `Papers.arxiv_2104_13106.IsFinitelySupported.isFinitelySupported_coupling`.
- **Real-cost optimal plans & bridge to `TauCeti.IsOptimalCoupling`**:
  - `Papers.arxiv_2104_13106.IsRealOptimalCoupling`,
    `Papers.arxiv_2104_13106.isRealOptimalCoupling_def`,
    `Papers.arxiv_2104_13106.isRealOptimalCoupling_iff`,
    `Papers.arxiv_2104_13106.IsRealOptimalCoupling.restrict`,
    `Papers.arxiv_2104_13106.isRealOptimalCoupling_iff_isOptimalCoupling`,
    `Papers.arxiv_2104_13106.exists_isRealOptimalCoupling`.
- **Trim optimal plans and Dantzig–Thapa acyclicity**:
  - `Papers.arxiv_2104_13106.IsTrimPlan`, `Papers.arxiv_2104_13106.isTrimPlan_def`,
    `Papers.arxiv_2104_13106.isTrimPlan_iff`, `Papers.arxiv_2104_13106.exists_isTrimPlan`,
    `Papers.arxiv_2104_13106.IsTrimPlan.restrict`,
    `Papers.arxiv_2104_13106.IsTrimPlan.of_add_disjoint`.
  - `Papers.arxiv_2104_13106.supportBipartiteGraph`,
    `Papers.arxiv_2104_13106.IsTrimPlan.isAcyclic_supportBipartiteGraph`,
    `Papers.arxiv_2104_13106.IsTrimPlan.ncard_atomSupport_le`,
    `Papers.arxiv_2104_13106.IsTrimPlan.exists_unique_partner_left`,
    `Papers.arxiv_2104_13106.IsTrimPlan.exists_unique_partner_right`,
    `Papers.arxiv_2104_13106.IsTrimPlan.exists_unique_partner`,
    `Papers.arxiv_2104_13106.IsTrimPlan.exists_unique_partner_both`.

## Source correspondence

- `corpeofpaper.tex` (`arXiv:2104.13106v1`, Section 3, lines 1–95):
  - Definition 5 (`lines 7–14`):
    `Papers.arxiv_2104_13106.IsTrimPlan`, `Papers.arxiv_2104_13106.exists_isTrimPlan`.
  - Lemma 2 (``, `lines 16–55`):
    `Papers.arxiv_2104_13106.IsTrimPlan.restrict`,
    `Papers.arxiv_2104_13106.IsTrimPlan.of_add_disjoint`.
  - Dantzig–Thapa support bound and degree-1 leaf existence (`lines 89–101`):
    `Papers.arxiv_2104_13106.IsTrimPlan.isAcyclic_supportBipartiteGraph`,
    `Papers.arxiv_2104_13106.IsTrimPlan.ncard_atomSupport_le`,
    `Papers.arxiv_2104_13106.IsTrimPlan.exists_unique_partner`,
    `Papers.arxiv_2104_13106.IsTrimPlan.exists_unique_partner_both`.

## Formalization Notes

None.
-/

public section

noncomputable section

open MeasureTheory Set
open scoped ENNReal

namespace Papers.arxiv_2104_13106

/-! ### 1. Finitely supported measures and atom support -/

section FinitelySupported

variable {X : Type*} [MeasurableSpace X]

/-- A measure `μ` on `X` is **finitely supported** if it is a finite measure and assigns zero mass
to the complement of some finite set `s : Finset X`. -/
def IsFinitelySupported (μ : Measure X) : Prop :=
  IsFiniteMeasure μ ∧ ∃ s : Finset X, μ (s : Set X)ᶜ = 0

/-- Definitional equation for `Papers.arxiv_2104_13106.IsFinitelySupported`. -/
theorem isFinitelySupported_def (μ : Measure X) :
    IsFinitelySupported μ = (IsFiniteMeasure μ ∧ ∃ s : Finset X, μ (s : Set X)ᶜ = 0) := by
  rfl

/-- Characterization of `Papers.arxiv_2104_13106.IsFinitelySupported`. -/
@[simp, grind =]
theorem isFinitelySupported_iff (μ : Measure X) :
    IsFinitelySupported μ ↔ IsFiniteMeasure μ ∧ ∃ s : Finset X, μ (s : Set X)ᶜ = 0 := by
  rfl

/-- A finitely supported measure is a finite measure. -/
theorem IsFinitelySupported.isFiniteMeasure {μ : Measure X} (hμ : IsFinitelySupported μ) :
    IsFiniteMeasure μ :=
  hμ.1

/-- Any measure dominated by a finitely supported measure is finitely supported. -/
theorem IsFinitelySupported.of_le {μ ν : Measure X} (hμ : IsFinitelySupported μ) (hν : ν ≤ μ) :
    IsFinitelySupported ν := by
  have hfin : IsFiniteMeasure μ := hμ.isFiniteMeasure
  obtain ⟨s, hs⟩ := hμ.2
  exact ⟨isFiniteMeasure_of_le μ hν, s, nonpos_iff_eq_zero.1 ((hν _).trans hs.le)⟩

/-- The zero measure is finitely supported. -/
theorem isFinitelySupported_zero : IsFinitelySupported (0 : Measure X) :=
  ⟨inferInstance, ∅, by simp⟩

/-- The sum of two finitely supported measures is finitely supported. -/
theorem IsFinitelySupported.add {μ ν : Measure X}
    (hμ : IsFinitelySupported μ) (hν : IsFinitelySupported ν) :
    IsFinitelySupported (μ + ν) := by
  classical
  have hfinμ : IsFiniteMeasure μ := hμ.isFiniteMeasure
  have hfinν : IsFiniteMeasure ν := hν.isFiniteMeasure
  obtain ⟨s, hs⟩ := hμ.2
  obtain ⟨t, ht⟩ := hν.2
  refine ⟨inferInstance, s ∪ t, nonpos_iff_eq_zero.1 ?_⟩
  rw [add_apply, Finset.coe_union, Set.compl_union]
  calc
    μ ((s : Set X)ᶜ ∩ (t : Set X)ᶜ) + ν ((s : Set X)ᶜ ∩ (t : Set X)ᶜ)
        ≤ μ (s : Set X)ᶜ + ν (t : Set X)ᶜ :=
          add_le_add (measure_mono Set.inter_subset_left) (measure_mono Set.inter_subset_right)
    _ = 0 := by rw [hs, ht, add_zero]

/-- Subtracting any measure from a finitely supported measure yields a finitely supported
measure. -/
theorem IsFinitelySupported.sub {μ : Measure X} (hμ : IsFinitelySupported μ) (ν : Measure X) :
    IsFinitelySupported (μ - ν) :=
  hμ.of_le Measure.sub_le

/-- Restricting a finitely supported measure to any subset yields a finitely supported measure. -/
theorem IsFinitelySupported.restrict {μ : Measure X} (hμ : IsFinitelySupported μ) (A : Set X) :
    IsFinitelySupported (μ.restrict A) :=
  hμ.of_le Measure.restrict_le_self

/-- Scaling a finitely supported measure by a finite scalar `c ≠ ∞` preserves finite support. -/
theorem IsFinitelySupported.smul {μ : Measure X} (hμ : IsFinitelySupported μ)
    {c : ℝ≥0∞} (hc : c ≠ ⊤) : IsFinitelySupported (c • μ) := by
  have hfin : IsFiniteMeasure μ := hμ.isFiniteMeasure
  obtain ⟨s, hs⟩ := hμ.2
  refine ⟨⟨by simp [ENNReal.mul_lt_top hc.lt_top hfin.measure_univ_lt_top]⟩, s, ?_⟩
  rw [smul_apply, hs, smul_zero]

/-- A finite sum of finitely supported measures is finitely supported. -/
theorem isFinitelySupported_finset_sum {ι : Type*} (s : Finset ι) (μ : ι → Measure X)
    (hμ : ∀ i ∈ s, IsFinitelySupported (μ i)) :
    IsFinitelySupported (∑ i ∈ s, μ i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using isFinitelySupported_zero
  | @insert i t hi ih =>
      rw [Finset.sum_insert hi]
      exact (hμ i (Finset.mem_insert_self i t)).add
        (ih fun j hj ↦ hμ j (Finset.mem_insert_of_mem hj))

/-- Every finite measure on a finite type is finitely supported. -/
theorem isFinitelySupported_of_fintype [Finite X] (μ : Measure X) [IsFiniteMeasure μ] :
    IsFinitelySupported μ := by
  have : Fintype X := Fintype.ofFinite X
  exact ⟨‹_›, Finset.univ, by simp⟩

/-- Every Dirac measure on a space with measurable singletons is finitely supported. -/
theorem isFinitelySupported_dirac [MeasurableSingletonClass X] (x : X) :
    IsFinitelySupported (Measure.dirac x) :=
  ⟨inferInstance, {x}, by simp⟩

/-- A finite linear combination of Dirac measures with finite `ℝ≥0∞` weights on a space with
measurable singletons is finitely supported. -/
theorem isFinitelySupported_finset_sum_dirac [MeasurableSingletonClass X]
    (s : Finset X) {w : X → ℝ≥0∞} (hw : ∀ x ∈ s, w x ≠ ⊤) :
    IsFinitelySupported (∑ x ∈ s, w x • Measure.dirac x) :=
  isFinitelySupported_finset_sum s (fun x ↦ w x • Measure.dirac x) fun x hx ↦
    (isFinitelySupported_dirac x).smul (hw x hx)

/-- The **atom support** of a measure `μ`: the set of points whose singleton has nonzero mass. -/
def atomSupport (μ : Measure X) : Set X :=
  {x | μ {x} ≠ 0}

/-- Definitional equation for `atomSupport`. -/
theorem atomSupport_def (μ : Measure X) : atomSupport μ = {x | μ {x} ≠ 0} := by
  rfl

/-- Membership characterization for `atomSupport`. -/
@[simp, grind =]
theorem mem_atomSupport_iff {μ : Measure X} {x : X} : x ∈ atomSupport μ ↔ μ {x} ≠ 0 := by
  rfl

/-- The atom support of the zero measure is empty. -/
@[simp]
theorem atomSupport_zero : atomSupport (0 : Measure X) = ∅ := by
  ext x; simp

/-- The atom support of a sum of measures is the union of their atom supports. -/
@[simp]
theorem atomSupport_add (μ ν : Measure X) :
    atomSupport (μ + ν) = atomSupport μ ∪ atomSupport ν := by
  ext x
  simp only [Set.mem_union, mem_atomSupport_iff, add_apply, ne_eq, add_eq_zero]
  tauto

/-- The atom support of a dominated measure is contained in the atom support of the dominating
measure. -/
theorem atomSupport_mono {μ ν : Measure X} (h : μ ≤ ν) : atomSupport μ ⊆ atomSupport ν := by
  intro x hx
  rw [mem_atomSupport_iff] at hx ⊢
  exact fun h0 ↦ hx (nonpos_iff_eq_zero.1 ((h {x}).trans h0.le))

/-- The atom support of a restricted measure on a space with measurable singletons is the
intersection of the original atom support with the restricting set. -/
@[simp]
theorem atomSupport_restrict [MeasurableSingletonClass X] (μ : Measure X) (A : Set X) :
    atomSupport (μ.restrict A) = atomSupport μ ∩ A := by
  ext x
  rw [Set.mem_inter_iff, mem_atomSupport_iff, mem_atomSupport_iff,
    Measure.restrict_apply (measurableSet_singleton x)]
  by_cases hx : x ∈ A <;> simp [hx]

/-- The atom support of a finitely supported measure is contained in any carrier finset. -/
theorem IsFinitelySupported.atomSupport_subset_of_compl_eq_zero {μ : Measure X}
    {s : Finset X} (hs : μ (s : Set X)ᶜ = 0) :
    atomSupport μ ⊆ (s : Set X) := by
  intro x hx
  by_contra hxs
  exact hx (nonpos_iff_eq_zero.1 ((measure_mono (Set.singleton_subset_iff.2 hxs)).trans hs.le))

/-- The atom support of a finitely supported measure is finite. -/
theorem IsFinitelySupported.finite_atomSupport {μ : Measure X} (hμ : IsFinitelySupported μ) :
    (atomSupport μ).Finite := by
  obtain ⟨s, hs⟩ := hμ.2
  exact s.finite_toSet.subset (IsFinitelySupported.atomSupport_subset_of_compl_eq_zero hs)

/-- The finite set of atoms of a finitely supported measure. -/
def IsFinitelySupported.atomSupportFinset {μ : Measure X} (hμ : IsFinitelySupported μ) :
    Finset X := by
  classical
  exact hμ.finite_atomSupport.toFinset

/-- Definitional characterization of membership in `atomSupportFinset`. -/
@[simp, grind =]
theorem IsFinitelySupported.mem_atomSupportFinset_iff {μ : Measure X}
    (hμ : IsFinitelySupported μ) (x : X) :
    x ∈ hμ.atomSupportFinset ↔ x ∈ atomSupport μ := by
  classical
  simp [IsFinitelySupported.atomSupportFinset]

/-- Coercion of `atomSupportFinset` to a set equals `atomSupport`. -/
@[simp]
theorem IsFinitelySupported.coe_atomSupportFinset {μ : Measure X}
    (hμ : IsFinitelySupported μ) :
    (hμ.atomSupportFinset : Set X) = atomSupport μ := by
  ext x; simp

/-- The cardinality of `atomSupportFinset` equals `(atomSupport μ).ncard`. -/
theorem IsFinitelySupported.card_atomSupportFinset {μ : Measure X}
    (hμ : IsFinitelySupported μ) :
    hμ.atomSupportFinset.card = (atomSupport μ).ncard := by
  rw [← Set.ncard_coe_finset, hμ.coe_atomSupportFinset]

/-- A finitely supported measure assigns zero mass to the complement of its atom support. -/
theorem IsFinitelySupported.measure_compl_atomSupport_eq_zero
    {μ : Measure X} (hμ : IsFinitelySupported μ) :
    μ (atomSupport μ)ᶜ = 0 := by
  obtain ⟨s, hs⟩ := hμ.2
  have hsub : (atomSupport μ)ᶜ ⊆ (s : Set X)ᶜ ∪ ⋃ x ∈ (s : Set X) \ atomSupport μ, {x} := by
    intro x hx
    by_cases hxs : x ∈ s
    · exact Or.inr (Set.mem_biUnion ⟨hxs, hx⟩ (Set.mem_singleton x))
    · exact Or.inl hxs
  have hnull_biUnion : μ (⋃ x ∈ (s : Set X) \ atomSupport μ, {x}) = 0 := by
    rw [measure_biUnion_null_iff ((s.finite_toSet.subset Set.sdiff_subset).countable)]
    intro x hx
    simpa [mem_atomSupport_iff] using hx.2
  refine measure_mono_null hsub ?_
  exact nonpos_iff_eq_zero.1 ((measure_union_le _ _).trans (by rw [hs, hnull_biUnion, add_zero]))

/-- A finitely supported measure equals the Dirac sum over its `atomSupportFinset`. -/
theorem IsFinitelySupported.eq_sum_dirac_atomSupportFinset [MeasurableSingletonClass X]
    {μ : Measure X} (hμ : IsFinitelySupported μ) :
    μ = ∑ x ∈ hμ.atomSupportFinset, μ {x} • Measure.dirac x := by
  classical
  have hfin : IsFiniteMeasure μ := hμ.isFiniteMeasure
  have hnull : μ (hμ.atomSupportFinset : Set X)ᶜ = 0 := by
    simpa only [hμ.coe_atomSupportFinset] using hμ.measure_compl_atomSupport_eq_zero
  exact Measure.ae_mem_finset_iff.1 (mem_ae_iff.2 hnull)

/-- A finitely supported measure equals the Dirac sum over any finite superset of its atom
support. -/
theorem IsFinitelySupported.eq_sum_dirac_of_subset [MeasurableSingletonClass X]
    {μ : Measure X} (hμ : IsFinitelySupported μ) {s : Finset X}
    (hs : atomSupport μ ⊆ (s : Set X)) :
    μ = ∑ x ∈ s, μ {x} • Measure.dirac x := by
  classical
  have hsub : hμ.atomSupportFinset ⊆ s := fun x hx ↦ hs ((hμ.mem_atomSupportFinset_iff x).1 hx)
  conv_lhs => rw [hμ.eq_sum_dirac_atomSupportFinset]
  refine Finset.sum_subset (f := fun x ↦ μ {x} • Measure.dirac x) hsub fun x _ hx ↦ ?_
  rw [hμ.mem_atomSupportFinset_iff, mem_atomSupport_iff, not_not] at hx
  rw [hx, zero_smul]

/-- A finitely supported measure vanishes iff its atom support is empty. -/
theorem IsFinitelySupported.eq_zero_iff_atomSupport_eq_empty [MeasurableSingletonClass X]
    {μ : Measure X} (hμ : IsFinitelySupported μ) :
    μ = 0 ↔ atomSupport μ = ∅ := by
  constructor
  · rintro rfl; exact atomSupport_zero
  · intro h
    have hfin : hμ.atomSupportFinset = ∅ := by
      rw [← Finset.coe_eq_empty, hμ.coe_atomSupportFinset, h]
    rw [hμ.eq_sum_dirac_atomSupportFinset, hfin, Finset.sum_empty]

/-- A nonzero finitely supported measure has a nonempty atom support. -/
theorem IsFinitelySupported.nonempty_atomSupport [MeasurableSingletonClass X]
    {μ : Measure X} (hμ : IsFinitelySupported μ) (hμ₀ : μ ≠ 0) :
    (atomSupport μ).Nonempty :=
  Set.nonempty_iff_ne_empty.2 fun h ↦ hμ₀ (hμ.eq_zero_iff_atomSupport_eq_empty.2 h)

/-- Every function into a seminormed additive group is integrable against a finitely supported
measure when singletons are measurable. -/
theorem IsFinitelySupported.integrable [MeasurableSingletonClass X]
    {E : Type*} [SeminormedAddCommGroup E] {μ : Measure X} (hμ : IsFinitelySupported μ)
    (f : X → E) :
    Integrable f μ := by
  have hfin : IsFiniteMeasure μ := hμ.isFiniteMeasure
  rw [hμ.eq_sum_dirac_atomSupportFinset, integrable_finsetSum_measure]
  intro x _
  exact (integrable_dirac eNorm_lt_top).smul_measure (measure_ne_top μ {x})

/-- Bochner integration of a function against a finitely supported measure over any finite
superset of its atom support. -/
theorem IsFinitelySupported.integral_eq_sum_of_subset [MeasurableSingletonClass X]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] {μ : Measure X}
    (hμ : IsFinitelySupported μ) {s : Finset X} (hs : atomSupport μ ⊆ (s : Set X))
    (f : X → E) :
    ∫ x, f x ∂μ = ∑ x ∈ s, (μ {x}).toReal • f x := by
  have hfin : IsFiniteMeasure μ := hμ.isFiniteMeasure
  conv_lhs => rw [hμ.eq_sum_dirac_of_subset hs]
  rw [integral_finsetSum_measure]
  · simp only [integral_smul_measure, integral_dirac]
  · intro x _
    exact (integrable_dirac eNorm_lt_top).smul_measure (measure_ne_top μ {x})

/-- Bochner integration against a finitely supported measure reduces to a finite sum over
`atomSupportFinset`. -/
theorem IsFinitelySupported.integral_eq_sum [MeasurableSingletonClass X]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] {μ : Measure X}
    (hμ : IsFinitelySupported μ) (f : X → E) :
    ∫ x, f x ∂μ = ∑ x ∈ hμ.atomSupportFinset, (μ {x}).toReal • f x :=
  hμ.integral_eq_sum_of_subset hμ.coe_atomSupportFinset.symm.subset f

/-- Lebesgue integration against a finitely supported measure reduces to a finite sum over
`atomSupportFinset`. -/
theorem IsFinitelySupported.lintegral_eq_sum [MeasurableSingletonClass X]
    {μ : Measure X} (hμ : IsFinitelySupported μ) (f : X → ℝ≥0∞) :
    ∫⁻ x, f x ∂μ = ∑ x ∈ hμ.atomSupportFinset, μ {x} * f x := by
  conv_lhs => rw [hμ.eq_sum_dirac_atomSupportFinset]
  rw [lintegral_finsetSum_measure]
  simp only [lintegral_smul_measure, lintegral_dirac, smul_eq_mul]

/-- Lebesgue integration of `ENNReal.ofReal ∘ f` for nonnegative `f` equals `ENNReal.ofReal` of
the Bochner integral against a finitely supported measure. -/
theorem IsFinitelySupported.lintegral_ofReal_eq [MeasurableSingletonClass X]
    {μ : Measure X} (hμ : IsFinitelySupported μ) {f : X → ℝ} (hf : ∀ x, 0 ≤ f x) :
    ∫⁻ x, ENNReal.ofReal (f x) ∂μ = ENNReal.ofReal (∫ x, f x ∂μ) := by
  have hfin : IsFiniteMeasure μ := hμ.isFiniteMeasure
  rw [hμ.lintegral_eq_sum, hμ.integral_eq_sum]
  simp_rw [smul_eq_mul]
  rw [ENNReal.ofReal_sum_of_nonneg fun x _ ↦ mul_nonneg ENNReal.toReal_nonneg (hf x)]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal (measure_ne_top μ {x})]

/-- Splitting a finitely supported measure into its restrictions to `A` and `Aᶜ` for any set `A`
(not necessarily measurable). -/
theorem IsFinitelySupported.restrict_add_restrict_compl [MeasurableSingletonClass X]
    {μ : Measure X} (hμ : IsFinitelySupported μ) (A : Set X) :
    μ.restrict A + μ.restrict Aᶜ = μ := by
  classical
  have hpart (B : Set X) : μ.restrict B =
      ∑ x ∈ hμ.atomSupportFinset, (if x ∈ B then μ {x} else 0) • Measure.dirac x := by
    refine ((hμ.restrict B).eq_sum_dirac_of_subset (s := hμ.atomSupportFinset) (by simp)).trans
      (Finset.sum_congr rfl fun x _ ↦ ?_)
    rw [Measure.restrict_apply (measurableSet_singleton x)]
    by_cases hx : x ∈ B <;> simp [hx]
  rw [hpart A, hpart Aᶜ, ← Finset.sum_add_distrib]
  conv_rhs => rw [hμ.eq_sum_dirac_atomSupportFinset]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [← add_smul]
  by_cases hx : x ∈ A <;> simp [hx]

end FinitelySupported

section CouplingSupport

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]

/-- The atom support of any coupling lies in the Cartesian product of the atom supports of its
marginals. -/
theorem atomSupport_subset_prod_of_isCoupling
    [MeasurableSingletonClass X] [MeasurableSingletonClass Y]
    {π : Measure (X × Y)} {μ : Measure X} {ν : Measure Y} (hπ : TauCeti.IsCoupling π μ ν) :
    atomSupport π ⊆ atomSupport μ ×ˢ atomSupport ν := by
  rintro ⟨a, b⟩ hab
  rw [mem_atomSupport_iff] at hab
  refine ⟨fun ha ↦ hab ?_, fun hb ↦ hab ?_⟩
  · have hle : π {(a, b)} ≤ π ({a} ×ˢ Set.univ) :=
      measure_mono (Set.singleton_subset_iff.2 ⟨Set.mem_singleton a, Set.mem_univ b⟩)
    rw [hπ.measure_prod_univ (measurableSet_singleton a), ha] at hle
    exact nonpos_iff_eq_zero.1 hle
  · have hle : π {(a, b)} ≤ π (Set.univ ×ˢ {b}) :=
      measure_mono (Set.singleton_subset_iff.2 ⟨Set.mem_univ a, Set.mem_singleton b⟩)
    rw [hπ.measure_univ_prod (measurableSet_singleton b), hb] at hle
    exact nonpos_iff_eq_zero.1 hle

/-- Every coupling of two finitely supported measures is finitely supported. -/
theorem IsFinitelySupported.isFinitelySupported_coupling
    [MeasurableSingletonClass X] [MeasurableSingletonClass Y]
    {μ : Measure X} {ν : Measure Y} (hμ : IsFinitelySupported μ) (hν : IsFinitelySupported ν)
    {π : Measure (X × Y)} (hπ : TauCeti.IsCoupling π μ ν) :
    IsFinitelySupported π := by
  have hfinμ : IsFiniteMeasure μ := hμ.isFiniteMeasure
  have hfinπ : IsFiniteMeasure π := hπ.isFiniteMeasure
  obtain ⟨s, hs⟩ := hμ.2
  obtain ⟨t, ht⟩ := hν.2
  refine ⟨hfinπ, s ×ˢ t, nonpos_iff_eq_zero.1 ?_⟩
  have hsub : ((s ×ˢ t : Finset (X × Y)) : Set (X × Y))ᶜ ⊆
      ((s : Set X)ᶜ ×ˢ Set.univ) ∪ (Set.univ ×ˢ (t : Set Y)ᶜ) := by
    rintro ⟨a, b⟩ hab
    simp only [Finset.coe_product, Set.mem_compl_iff, Set.mem_prod, Finset.mem_coe,
      not_and_or] at hab ⊢
    exact hab.imp (fun ha ↦ ⟨ha, Set.mem_univ _⟩) (fun hb ↦ ⟨Set.mem_univ _, hb⟩)
  calc
    π ((s ×ˢ t : Finset (X × Y)) : Set (X × Y))ᶜ
        ≤ π (((s : Set X)ᶜ ×ˢ Set.univ) ∪ (Set.univ ×ˢ (t : Set Y)ᶜ)) := measure_mono hsub
    _ ≤ π ((s : Set X)ᶜ ×ˢ Set.univ) + π (Set.univ ×ˢ (t : Set Y)ᶜ) := measure_union_le _ _
    _ = μ (s : Set X)ᶜ + ν (t : Set Y)ᶜ := by
          rw [hπ.measure_prod_univ s.measurableSet.compl,
            hπ.measure_univ_prod t.measurableSet.compl]
    _ = 0 := by rw [hs, ht, add_zero]

/-- The first marginal of a finitely supported product measure is finitely supported. -/
theorem IsFinitelySupported.fst [MeasurableSingletonClass X]
    {π : Measure (X × Y)} (hπ : IsFinitelySupported π) :
    IsFinitelySupported π.fst := by
  classical
  have hfin : IsFiniteMeasure π := hπ.isFiniteMeasure
  obtain ⟨u, hu⟩ := hπ.2
  refine ⟨inferInstance, u.image Prod.fst, ?_⟩
  rw [Measure.fst_apply (u.image Prod.fst).measurableSet.compl]
  exact measure_mono_null (t := (u : Set (X × Y))ᶜ)
    (fun z hz hzu ↦ hz (Finset.mem_coe.2 (Finset.mem_image_of_mem _ hzu))) hu

/-- The second marginal of a finitely supported product measure is finitely supported. -/
theorem IsFinitelySupported.snd [MeasurableSingletonClass Y]
    {π : Measure (X × Y)} (hπ : IsFinitelySupported π) :
    IsFinitelySupported π.snd := by
  classical
  have hfin : IsFiniteMeasure π := hπ.isFiniteMeasure
  obtain ⟨u, hu⟩ := hπ.2
  refine ⟨inferInstance, u.image Prod.snd, ?_⟩
  rw [Measure.snd_apply (u.image Prod.snd).measurableSet.compl]
  exact measure_mono_null (t := (u : Set (X × Y))ᶜ)
    (fun z hz hzu ↦ hz (Finset.mem_coe.2 (Finset.mem_image_of_mem _ hzu))) hu

/-- The atom support of `π.map Prod.swap` is the swapped image of `atomSupport π`. -/
@[simp]
theorem atomSupport_map_swap [MeasurableSingletonClass X] [MeasurableSingletonClass Y]
    (π : Measure (X × Y)) :
    atomSupport (π.map Prod.swap) = Prod.swap '' atomSupport π := by
  ext ⟨b, a⟩
  rw [mem_atomSupport_iff, Measure.map_apply measurable_swap (measurableSet_singleton (b, a)),
    show Prod.swap ⁻¹' {(b, a)} = ({(a, b)} : Set (X × Y)) by ext ⟨x, y⟩; simp [and_comm]]
  refine ⟨fun h ↦ ⟨(a, b), h, rfl⟩, fun ⟨⟨x, y⟩, hxy, heq⟩ ↦ ?_⟩
  rcases Prod.ext_iff.1 heq with ⟨rfl, rfl⟩
  exact hxy

end CouplingSupport

/-! ### 2. Discrete real-cost optimal transport plans -/

section RealOptimalCoupling

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]

/-- `IsRealOptimalCoupling c π μ ν` asserts that `π` is a coupling of `μ` and `ν` minimizing the
Bochner integral `∫ z, c z ∂π` among all couplings of `μ` and `ν`, for a real-valued cost
`c : X × Y → ℝ`. -/
def IsRealOptimalCoupling (c : X × Y → ℝ) (π : Measure (X × Y))
    (μ : Measure X) (ν : Measure Y) : Prop :=
  TauCeti.IsCoupling π μ ν ∧
    ∀ σ : Measure (X × Y), TauCeti.IsCoupling σ μ ν → ∫ z, c z ∂π ≤ ∫ z, c z ∂σ

/-- Definitional equation for `IsRealOptimalCoupling`. -/
theorem isRealOptimalCoupling_def (c : X × Y → ℝ) (π : Measure (X × Y))
    (μ : Measure X) (ν : Measure Y) :
    IsRealOptimalCoupling c π μ ν =
      (TauCeti.IsCoupling π μ ν ∧
        ∀ σ : Measure (X × Y), TauCeti.IsCoupling σ μ ν → ∫ z, c z ∂π ≤ ∫ z, c z ∂σ) := by
  rfl

/-- Characterization of `IsRealOptimalCoupling`. -/
@[simp, grind =]
theorem isRealOptimalCoupling_iff (c : X × Y → ℝ) (π : Measure (X × Y))
    (μ : Measure X) (ν : Measure Y) :
    IsRealOptimalCoupling c π μ ν ↔
      TauCeti.IsCoupling π μ ν ∧
        ∀ σ : Measure (X × Y), TauCeti.IsCoupling σ μ ν → ∫ z, c z ∂π ≤ ∫ z, c z ∂σ := by
  rfl

/-- A real-optimal coupling is a coupling. -/
theorem IsRealOptimalCoupling.isCoupling {c : X × Y → ℝ} {π : Measure (X × Y)}
    {μ : Measure X} {ν : Measure Y} (hπ : IsRealOptimalCoupling c π μ ν) :
    TauCeti.IsCoupling π μ ν :=
  hπ.1

/-- A real-optimal coupling achieves cost at most that of any competitor coupling. -/
theorem IsRealOptimalCoupling.integral_le {c : X × Y → ℝ} {π : Measure (X × Y)}
    {μ : Measure X} {ν : Measure Y} (hπ : IsRealOptimalCoupling c π μ ν)
    {σ : Measure (X × Y)} (hσ : TauCeti.IsCoupling σ μ ν) :
    ∫ z, c z ∂π ≤ ∫ z, c z ∂σ :=
  hπ.2 σ hσ

/-- Any two real-optimal couplings of the same marginals have equal total cost. -/
theorem IsRealOptimalCoupling.integral_eq {c : X × Y → ℝ} {π σ : Measure (X × Y)}
    {μ : Measure X} {ν : Measure Y} (hπ : IsRealOptimalCoupling c π μ ν)
    (hσ : IsRealOptimalCoupling c σ μ ν) :
    ∫ z, c z ∂π = ∫ z, c z ∂σ :=
  le_antisymm (hπ.integral_le hσ.isCoupling) (hσ.integral_le hπ.isCoupling)

/-- Exchanging the two coordinates of a real-optimal coupling preserves optimality for the
swapped cost. -/
theorem IsRealOptimalCoupling.swap {c : X × Y → ℝ} {π : Measure (X × Y)}
    {μ : Measure X} {ν : Measure Y} (hπ : IsRealOptimalCoupling c π μ ν) :
    IsRealOptimalCoupling (fun z : Y × X ↦ c z.swap) (π.map Prod.swap) ν μ := by
  refine ⟨hπ.isCoupling.swap, fun σ hσ ↦ ?_⟩
  have hσ' : TauCeti.IsCoupling (σ.map Prod.swap) μ ν := by
    simpa [Measure.map_map measurable_swap measurable_swap, Prod.swap_swap_eq] using hσ.swap
  have heq₁ : ∫ z, c z.swap ∂π.map Prod.swap = ∫ z, c z ∂π :=
    integral_map_equiv (MeasurableEquiv.prodComm : X × Y ≃ᵐ Y × X) (fun z : Y × X ↦ c z.swap)
  have heq₂ : ∫ z, c z ∂σ.map Prod.swap = ∫ z, c z.swap ∂σ :=
    integral_map_equiv (MeasurableEquiv.prodComm : Y × X ≃ᵐ X × Y) c
  rw [heq₁, ← heq₂]
  exact hπ.integral_le hσ'

private lemma fst_finset_sum {ι : Type*} (s : Finset ι) (ρ : ι → Measure (X × Y)) :
    (∑ i ∈ s, ρ i).fst = ∑ i ∈ s, (ρ i).fst := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i t hi ih => rw [Finset.sum_insert hi, Finset.sum_insert hi, Measure.fst_add, ih]

private lemma snd_finset_sum {ι : Type*} (s : Finset ι) (ρ : ι → Measure (X × Y)) :
    (∑ i ∈ s, ρ i).snd = ∑ i ∈ s, (ρ i).snd := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i t hi ih => rw [Finset.sum_insert hi, Finset.sum_insert hi, Measure.snd_add, ih]

variable [MeasurableSingletonClass X] [MeasurableSingletonClass Y]

/-- If `π = π₁ + π₂` is real-optimal between finitely supported `μ, ν`, then `π₁` is real-optimal
between its own marginals. -/
theorem IsRealOptimalCoupling.of_add_left {c : X × Y → ℝ} {π π₁ π₂ : Measure (X × Y)}
    {μ : Measure X} {ν : Measure Y} (hπ : IsRealOptimalCoupling c π μ ν)
    (hμ : IsFinitelySupported μ) (hν : IsFinitelySupported ν) (hadd : π = π₁ + π₂) :
    IsRealOptimalCoupling c π₁ π₁.fst π₁.snd := by
  have hπfin : IsFinitelySupported π := hμ.isFinitelySupported_coupling hν hπ.isCoupling
  have hπ₁fin : IsFinitelySupported π₁ := hπfin.of_le (hadd ▸ Measure.le_add_right le_rfl)
  have hπ₂fin : IsFinitelySupported π₂ := hπfin.of_le (hadd ▸ Measure.le_add_left le_rfl)
  refine ⟨⟨rfl, rfl⟩, fun η hη ↦ ?_⟩
  have hηπ₂ : TauCeti.IsCoupling (η + π₂) μ ν := by
    refine ⟨?_, ?_⟩
    · rw [Measure.fst_add, hη.fst_eq, ← Measure.fst_add, ← hadd, hπ.isCoupling.fst_eq]
    · rw [Measure.snd_add, hη.snd_eq, ← Measure.snd_add, ← hadd, hπ.isCoupling.snd_eq]
  have hηfin : IsFinitelySupported η := hπ₁fin.fst.isFinitelySupported_coupling hπ₁fin.snd hη
  have hle := hπ.integral_le hηπ₂
  rw [hadd, integral_add_measure (hπ₁fin.integrable c) (hπ₂fin.integrable c),
    integral_add_measure (hηfin.integrable c) (hπ₂fin.integrable c)] at hle
  linarith

/-- If `π = π₁ + π₂` is real-optimal between finitely supported `μ, ν`, then `π₂` is real-optimal
between its own marginals. -/
theorem IsRealOptimalCoupling.of_add_right {c : X × Y → ℝ} {π π₁ π₂ : Measure (X × Y)}
    {μ : Measure X} {ν : Measure Y} (hπ : IsRealOptimalCoupling c π μ ν)
    (hμ : IsFinitelySupported μ) (hν : IsFinitelySupported ν) (hadd : π = π₁ + π₂) :
    IsRealOptimalCoupling c π₂ π₂.fst π₂.snd :=
  hπ.of_add_left hμ hν (hadd.trans (add_comm π₁ π₂))

/-- Every restriction `π.restrict A` (for any set `A`) of a real-optimal plan between finitely
supported marginals is real-optimal between its own marginals. -/
theorem IsRealOptimalCoupling.restrict {c : X × Y → ℝ} {π : Measure (X × Y)}
    {μ : Measure X} {ν : Measure Y} (hπ : IsRealOptimalCoupling c π μ ν)
    (hμ : IsFinitelySupported μ) (hν : IsFinitelySupported ν) (A : Set (X × Y)) :
    IsRealOptimalCoupling c (π.restrict A) (π.restrict A).fst (π.restrict A).snd :=
  hπ.of_add_left hμ hν
    ((hμ.isFinitelySupported_coupling hν hπ.isCoupling).restrict_add_restrict_compl A).symm

/-- For finitely supported marginals and a nonnegative real cost `c`, `IsRealOptimalCoupling`
coincides with `TauCeti.IsOptimalCoupling` for the `ℝ≥0∞`-valued cost `ENNReal.ofReal ∘ c`. -/
theorem isRealOptimalCoupling_iff_isOptimalCoupling {c : X × Y → ℝ}
    {π : Measure (X × Y)} {μ : Measure X} {ν : Measure Y}
    (hμ : IsFinitelySupported μ) (hν : IsFinitelySupported ν) (hc : ∀ z, 0 ≤ c z) :
    IsRealOptimalCoupling c π μ ν ↔
      TauCeti.IsOptimalCoupling (fun z ↦ ENNReal.ofReal (c z)) π μ ν := by
  rw [isRealOptimalCoupling_iff, TauCeti.isOptimalCoupling_iff]
  refine and_congr_right fun hπ ↦ ?_
  have hπfin : IsFinitelySupported π := hμ.isFinitelySupported_coupling hν hπ
  refine forall₂_congr fun σ hσ ↦ ?_
  have hσfin : IsFinitelySupported σ := hμ.isFinitelySupported_coupling hν hσ
  rw [hπfin.lintegral_ofReal_eq hc, hσfin.lintegral_ofReal_eq hc,
    ENNReal.ofReal_le_ofReal_iff (integral_nonneg fun z ↦ hc z)]

private lemma isCompact_realCouplingPolytope {X Y : Type*} (S : Finset X) (T : Finset Y)
    (a : S → ℝ) (b : T → ℝ) (M : ℝ) (ha : ∀ i, a i ≤ M) :
    IsCompact {W : S → T → ℝ |
      (∀ i j, 0 ≤ W i j) ∧ (∀ i, ∑ j : T, W i j = a i) ∧ (∀ j, ∑ i : S, W i j = b j)} := by
  have hnonneg : IsClosed {W : S → T → ℝ | ∀ i j, 0 ≤ W i j} := by
    rw [show {W : S → T → ℝ | ∀ i j, 0 ≤ W i j} = ⋂ i, ⋂ j, {W | 0 ≤ W i j} by ext; simp]
    exact isClosed_iInter fun i ↦ isClosed_iInter fun j ↦
      isClosed_le continuous_const ((continuous_apply j).comp (continuous_apply i))
  have hrows : IsClosed {W : S → T → ℝ | ∀ i, ∑ j : T, W i j = a i} := by
    rw [show {W : S → T → ℝ | ∀ i, ∑ j : T, W i j = a i} =
        ⋂ i, {W | ∑ j : T, W i j = a i} by ext; simp]
    exact isClosed_iInter fun i ↦ isClosed_eq
      (continuous_finsetSum Finset.univ fun j _ ↦
        (continuous_apply j).comp (continuous_apply i)) continuous_const
  have hcols : IsClosed {W : S → T → ℝ | ∀ j, ∑ i : S, W i j = b j} := by
    rw [show {W : S → T → ℝ | ∀ j, ∑ i : S, W i j = b j} =
        ⋂ j, {W | ∑ i : S, W i j = b j} by ext; simp]
    exact isClosed_iInter fun j ↦ isClosed_eq
      (continuous_finsetSum Finset.univ fun i _ ↦
        (continuous_apply j).comp (continuous_apply i)) continuous_const
  have hclosed : IsClosed {W : S → T → ℝ |
      (∀ i j, 0 ≤ W i j) ∧ (∀ i, ∑ j : T, W i j = a i) ∧ (∀ j, ∑ i : S, W i j = b j)} := by
    rw [show {W : S → T → ℝ |
        (∀ i j, 0 ≤ W i j) ∧ (∀ i, ∑ j : T, W i j = a i) ∧ (∀ j, ∑ i : S, W i j = b j)} =
        {W | ∀ i j, 0 ≤ W i j} ∩
          ({W | ∀ i, ∑ j : T, W i j = a i} ∩ {W | ∀ j, ∑ i : S, W i j = b j}) by ext; simp]
    exact hnonneg.inter (hrows.inter hcols)
  have hbox : IsCompact (Set.univ.pi fun _ : S ↦ Set.univ.pi fun _ : T ↦ Set.Icc (0 : ℝ) M) :=
    isCompact_univ_pi fun _ ↦ isCompact_univ_pi fun _ ↦ isCompact_Icc
  refine hbox.of_isClosed_subset hclosed fun W hW i _ j _ ↦ ⟨hW.1 i j, ?_⟩
  exact (hW.2.1 i ▸ Finset.single_le_sum (fun j' _ ↦ hW.1 i j') (Finset.mem_univ j)).trans (ha i)

/-- For any two finitely supported measures of equal total mass and any real-valued cost
`c : X × Y → ℝ`, there exists an optimal coupling `IsRealOptimalCoupling c π μ ν`. -/
theorem exists_isRealOptimalCoupling (c : X × Y → ℝ) {μ : Measure X} {ν : Measure Y}
    (hμ : IsFinitelySupported μ) (hν : IsFinitelySupported ν) (hmass : μ Set.univ = ν Set.univ) :
    ∃ π : Measure (X × Y), IsRealOptimalCoupling c π μ ν := by
  classical
  have hfinμ : IsFiniteMeasure μ := hμ.isFiniteMeasure
  have hfinν : IsFiniteMeasure ν := hν.isFiniteMeasure
  rcases eq_or_ne μ 0 with rfl | hμ₀
  · have hν₀ : ν = 0 := Measure.measure_univ_eq_zero.mp (by simpa using hmass.symm)
    subst hν₀
    refine ⟨0, TauCeti.isCoupling_zero, fun σ hσ ↦ ?_⟩
    have hσ₀ : σ = 0 :=
      Measure.measure_univ_eq_zero.mp (by simpa using hσ.measure_univ_left.symm)
    subst hσ₀
    exact le_rfl
  set S : Finset X := hμ.atomSupportFinset
  set T : Finset Y := hν.atomSupportFinset
  let M : ℝ := (μ Set.univ).toReal
  have hMpos : 0 < M :=
    ENNReal.toReal_pos (Measure.measure_univ_ne_zero.2 hμ₀) (measure_ne_top μ Set.univ)
  have hsumS : ∑ i : S, (μ {i.1}).toReal = M := by
    have hμu : ∑ x ∈ S, μ {x} = μ Set.univ := by
      have h := congrArg (fun η : Measure X ↦ η Set.univ) hμ.eq_sum_dirac_atomSupportFinset
      simp only [sum_apply, smul_apply, smul_eq_mul, Measure.dirac_apply' _ MeasurableSet.univ,
        Set.indicator_of_mem (Set.mem_univ _), Pi.one_apply, mul_one] at h
      exact h.symm
    rw [Finset.sum_coe_sort S (fun x ↦ (μ {x}).toReal),
      ← ENNReal.toReal_sum (fun x _ ↦ measure_ne_top μ {x}), hμu]
  have hsumT : ∑ j : T, (ν {j.1}).toReal = M := by
    have hνu : ∑ y ∈ T, ν {y} = ν Set.univ := by
      have h := congrArg (fun η : Measure Y ↦ η Set.univ) hν.eq_sum_dirac_atomSupportFinset
      simp only [sum_apply, smul_apply, smul_eq_mul, Measure.dirac_apply' _ MeasurableSet.univ,
        Set.indicator_of_mem (Set.mem_univ _), Pi.one_apply, mul_one] at h
      exact h.symm
    rw [Finset.sum_coe_sort T (fun y ↦ (ν {y}).toReal),
      ← ENNReal.toReal_sum (fun y _ ↦ measure_ne_top ν {y}), hνu, ← hmass]
  let K : Set (S → T → ℝ) :=
    {W | (∀ i j, 0 ≤ W i j) ∧ (∀ i, ∑ j : T, W i j = (μ {i.1}).toReal) ∧
      (∀ j, ∑ i : S, W i j = (ν {j.1}).toReal)}
  have hKne : K.Nonempty := by
    refine ⟨fun i j ↦ (μ {i.1}).toReal * (ν {j.1}).toReal / M, ?_, ?_, ?_⟩
    · intro i j
      exact div_nonneg (mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg) hMpos.le
    · intro i
      simp only [mul_div_assoc, ← Finset.mul_sum, ← Finset.sum_div, hsumT]
      rw [div_self hMpos.ne', mul_one]
    · intro j
      simp only [div_eq_mul_inv, ← Finset.sum_mul, hsumS]
      rw [mul_assoc, mul_comm (ν {j.1}).toReal, ← mul_assoc, mul_inv_cancel₀ hMpos.ne', one_mul]
  have hKcompact : IsCompact K :=
    isCompact_realCouplingPolytope S T (fun i ↦ (μ {i.1}).toReal) (fun j ↦ (ν {j.1}).toReal) M
      fun i ↦ ENNReal.toReal_mono (measure_ne_top μ Set.univ) (measure_mono (Set.subset_univ _))
  let F : (S → T → ℝ) → ℝ := fun W ↦ ∑ i : S, ∑ j : T, W i j * c (i.1, j.1)
  have hFcont : Continuous F := by fun_prop
  obtain ⟨W₀, hW₀, hW₀min⟩ := hKcompact.exists_isMinOn hKne hFcont.continuousOn
  let π₀ : Measure (X × Y) :=
    ∑ i : S, ∑ j : T, ENNReal.ofReal (W₀ i j) • Measure.dirac (i.1, j.1)
  have hπ₀_coup : TauCeti.IsCoupling π₀ μ ν := by
    constructor
    · rw [fst_finset_sum]
      conv_rhs => rw [hμ.eq_sum_dirac_atomSupportFinset, ← Finset.sum_coe_sort S]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [fst_finset_sum]
      simp only [Measure.fst, Measure.map_smul _ measurable_fst.aemeasurable,
        Measure.map_dirac' measurable_fst, ← Finset.sum_smul,
        ← ENNReal.ofReal_sum_of_nonneg (fun j _ ↦ hW₀.1 i j), hW₀.2.1 i,
        ENNReal.ofReal_toReal (measure_ne_top μ {i.1})]
    · rw [snd_finset_sum]
      simp_rw [snd_finset_sum]
      rw [Finset.sum_comm]
      conv_rhs => rw [hν.eq_sum_dirac_atomSupportFinset, ← Finset.sum_coe_sort T]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp only [Measure.snd, Measure.map_smul _ measurable_snd.aemeasurable,
        Measure.map_dirac' measurable_snd, ← Finset.sum_smul,
        ← ENNReal.ofReal_sum_of_nonneg (fun i _ ↦ hW₀.1 i j), hW₀.2.2 j,
        ENNReal.ofReal_toReal (measure_ne_top ν {j.1})]
  have hπ₀_cost : ∫ z, c z ∂π₀ = F W₀ := by
    rw [integral_finsetSum_measure]
    · refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [integral_finsetSum_measure]
      · refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [integral_smul_measure, integral_dirac, smul_eq_mul, ENNReal.toReal_ofReal (hW₀.1 i j)]
      · intro j _
        exact (integrable_dirac eNorm_lt_top).smul_measure ENNReal.ofReal_ne_top
    · intro i _
      exact integrable_finsetSum_measure.2 fun j _ ↦
        (integrable_dirac eNorm_lt_top).smul_measure ENNReal.ofReal_ne_top
  refine ⟨π₀, hπ₀_coup, fun σ hσ ↦ ?_⟩
  have hσfin : IsFinitelySupported σ := hμ.isFinitelySupported_coupling hν hσ
  have hfinσ : IsFiniteMeasure σ := hσfin.isFiniteMeasure
  have hσsub : atomSupport σ ⊆ ((S ×ˢ T : Finset (X × Y)) : Set (X × Y)) :=
    (atomSupport_subset_prod_of_isCoupling hσ).trans (by simp [S, T])
  have hσeq : σ = ∑ z ∈ S ×ˢ T, σ {z} • Measure.dirac z := hσfin.eq_sum_dirac_of_subset hσsub
  let Wσ : S → T → ℝ := fun i j ↦ (σ {(i.1, j.1)}).toReal
  have hWσ : Wσ ∈ K := by
    refine ⟨fun _ _ ↦ ENNReal.toReal_nonneg, fun i ↦ ?_, fun j ↦ ?_⟩
    · have happly := congrArg (fun η : Measure (X × Y) ↦ η ({i.1} ×ˢ Set.univ)) hσeq
      rw [hσ.measure_prod_univ (measurableSet_singleton i.1)] at happly
      simp only [sum_apply, smul_apply, smul_eq_mul, Measure.dirac_apply,
        Finset.sum_product, Set.indicator_apply, Set.mem_prod, Set.mem_singleton_iff,
        Set.mem_univ, and_true, Pi.one_apply, mul_ite, mul_one, mul_zero,
        Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq', i.2,
        ↓reduceIte, ← Finset.sum_coe_sort T] at happly
      rw [← ENNReal.toReal_sum fun j _ ↦ measure_ne_top σ _, ← happly]
    · have happly := congrArg (fun η : Measure (X × Y) ↦ η (Set.univ ×ˢ {j.1})) hσeq
      rw [hσ.measure_univ_prod (measurableSet_singleton j.1)] at happly
      simp only [sum_apply, smul_apply, smul_eq_mul, Measure.dirac_apply,
        Finset.sum_product, Set.indicator_apply, Set.mem_prod, Set.mem_univ,
        Set.mem_singleton_iff, true_and, Pi.one_apply, mul_ite, mul_one, mul_zero] at happly
      rw [Finset.sum_comm] at happly
      simp only [Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq', j.2,
        ↓reduceIte, ← Finset.sum_coe_sort S] at happly
      rw [← ENNReal.toReal_sum fun i _ ↦ measure_ne_top σ _, ← happly]
  have hσ_cost : ∫ z, c z ∂σ = F Wσ := by
    rw [hσfin.integral_eq_sum_of_subset hσsub c]
    simp only [F, Wσ, smul_eq_mul, Finset.sum_product, ← Finset.sum_coe_sort S,
      ← Finset.sum_coe_sort T]
  rw [hπ₀_cost, hσ_cost]
  exact isMinOn_iff.1 hW₀min Wσ hWσ

end RealOptimalCoupling

/-! ### 3. Trim optimal plans and restriction inheritance -/

section TrimPlan

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]

/-- A real-optimal coupling `π` between `μ` and `ν` is **trim** if its atom support has minimum
cardinality among all real-optimal couplings of `μ` and `ν`. -/
def IsTrimPlan (c : X × Y → ℝ) (π : Measure (X × Y))
    (μ : Measure X) (ν : Measure Y) : Prop :=
  IsRealOptimalCoupling c π μ ν ∧
    ∀ σ : Measure (X × Y), IsRealOptimalCoupling c σ μ ν →
      (atomSupport π).ncard ≤ (atomSupport σ).ncard

/-- Definitional equation for `IsTrimPlan`. -/
theorem isTrimPlan_def (c : X × Y → ℝ) (π : Measure (X × Y))
    (μ : Measure X) (ν : Measure Y) :
    IsTrimPlan c π μ ν =
      (IsRealOptimalCoupling c π μ ν ∧
        ∀ σ : Measure (X × Y), IsRealOptimalCoupling c σ μ ν →
          (atomSupport π).ncard ≤ (atomSupport σ).ncard) := by
  rfl

/-- Characterization of `IsTrimPlan`. -/
@[simp, grind =]
theorem isTrimPlan_iff (c : X × Y → ℝ) (π : Measure (X × Y))
    (μ : Measure X) (ν : Measure Y) :
    IsTrimPlan c π μ ν ↔
      IsRealOptimalCoupling c π μ ν ∧
        ∀ σ : Measure (X × Y), IsRealOptimalCoupling c σ μ ν →
          (atomSupport π).ncard ≤ (atomSupport σ).ncard := by
  rfl

/-- A trim plan is a real-optimal coupling. -/
theorem IsTrimPlan.isRealOptimalCoupling {c : X × Y → ℝ} {π : Measure (X × Y)}
    {μ : Measure X} {ν : Measure Y} (hπ : IsTrimPlan c π μ ν) :
    IsRealOptimalCoupling c π μ ν :=
  hπ.1

/-- A trim plan is a coupling. -/
theorem IsTrimPlan.isCoupling {c : X × Y → ℝ} {π : Measure (X × Y)}
    {μ : Measure X} {ν : Measure Y} (hπ : IsTrimPlan c π μ ν) :
    TauCeti.IsCoupling π μ ν :=
  hπ.1.1

/-- The atom support of a trim plan has cardinality at most that of any real-optimal competitor. -/
theorem IsTrimPlan.ncard_le {c : X × Y → ℝ} {π : Measure (X × Y)}
    {μ : Measure X} {ν : Measure Y} (hπ : IsTrimPlan c π μ ν)
    {σ : Measure (X × Y)} (hσ : IsRealOptimalCoupling c σ μ ν) :
    (atomSupport π).ncard ≤ (atomSupport σ).ncard :=
  hπ.2 σ hσ

variable [MeasurableSingletonClass X] [MeasurableSingletonClass Y]

/-- Exchanging the two coordinates of a trim plan yields a trim plan for the swapped cost and
swapped marginals. -/
theorem IsTrimPlan.swap {c : X × Y → ℝ} {π : Measure (X × Y)}
    {μ : Measure X} {ν : Measure Y} (hπ : IsTrimPlan c π μ ν) :
    IsTrimPlan (fun z : Y × X ↦ c z.swap) (π.map Prod.swap) ν μ := by
  refine ⟨hπ.isRealOptimalCoupling.swap, fun σ hσ ↦ ?_⟩
  have hσ' : IsRealOptimalCoupling c (σ.map Prod.swap) μ ν := by
    simpa [Measure.map_map measurable_swap measurable_swap, Prod.swap_swap_eq] using hσ.swap
  have hcard₁ : (atomSupport (π.map Prod.swap)).ncard = (atomSupport π).ncard := by
    rw [atomSupport_map_swap]
    exact Set.ncard_image_of_injective _ Prod.swap_injective
  have hcard₂ : (atomSupport (σ.map Prod.swap)).ncard = (atomSupport σ).ncard := by
    rw [atomSupport_map_swap]
    exact Set.ncard_image_of_injective _ Prod.swap_injective
  rw [hcard₁, ← hcard₂]
  exact hπ.ncard_le hσ'

/-- For any two finitely supported measures of equal total mass and any real cost `c`, there
exists a trim optimal plan `IsTrimPlan c π μ ν`. -/
theorem exists_isTrimPlan (c : X × Y → ℝ) {μ : Measure X} {ν : Measure Y}
    (hμ : IsFinitelySupported μ) (hν : IsFinitelySupported ν) (hmass : μ Set.univ = ν Set.univ) :
    ∃ π : Measure (X × Y), IsTrimPlan c π μ ν := by
  classical
  let P : ℕ → Prop := fun n ↦
    ∃ σ : Measure (X × Y), IsRealOptimalCoupling c σ μ ν ∧ (atomSupport σ).ncard = n
  have hP : ∃ n, P n := by
    obtain ⟨σ, hσ⟩ := exists_isRealOptimalCoupling c hμ hν hmass
    exact ⟨(atomSupport σ).ncard, σ, hσ, rfl⟩
  obtain ⟨π, hπopt, hπcard⟩ := Nat.find_spec hP
  refine ⟨π, hπopt, fun σ hσ ↦ ?_⟩
  rw [hπcard]
  exact Nat.find_min' hP ⟨σ, hσ, rfl⟩

private theorem isTrimPlan_of_add_disjoint_left {c : X × Y → ℝ} {π π₁ π₂ : Measure (X × Y)}
    {μ : Measure X} {ν : Measure Y} (hπ : IsTrimPlan c π μ ν)
    (hμ : IsFinitelySupported μ) (hν : IsFinitelySupported ν) (hadd : π = π₁ + π₂)
    (hdisj : Disjoint (atomSupport π₁) (atomSupport π₂)) :
    IsTrimPlan c π₁ π₁.fst π₁.snd := by
  have hπfin : IsFinitelySupported π := hμ.isFinitelySupported_coupling hν hπ.isCoupling
  have hπ₁fin : IsFinitelySupported π₁ := hπfin.of_le (hadd ▸ Measure.le_add_right le_rfl)
  have hπ₂fin : IsFinitelySupported π₂ := hπfin.of_le (hadd ▸ Measure.le_add_left le_rfl)
  have hopt₁ : IsRealOptimalCoupling c π₁ π₁.fst π₁.snd :=
    hπ.isRealOptimalCoupling.of_add_left hμ hν hadd
  refine ⟨hopt₁, fun η hη ↦ ?_⟩
  have hηfin : IsFinitelySupported η :=
    hπ₁fin.fst.isFinitelySupported_coupling hπ₁fin.snd hη.isCoupling
  have heq_cost : ∫ z, c z ∂η = ∫ z, c z ∂π₁ := hη.integral_eq hopt₁
  have hσopt : IsRealOptimalCoupling c (η + π₂) μ ν := by
    refine ⟨⟨?_, ?_⟩, fun τ hτ ↦ ?_⟩
    · rw [Measure.fst_add, hη.isCoupling.fst_eq, ← Measure.fst_add, ← hadd, hπ.isCoupling.fst_eq]
    · rw [Measure.snd_add, hη.isCoupling.snd_eq, ← Measure.snd_add, ← hadd, hπ.isCoupling.snd_eq]
    · rw [integral_add_measure (hηfin.integrable c) (hπ₂fin.integrable c), heq_cost,
        ← integral_add_measure (hπ₁fin.integrable c) (hπ₂fin.integrable c), ← hadd]
      exact hπ.isRealOptimalCoupling.integral_le hτ
  have hcard_le := hπ.ncard_le hσopt
  have hsupp_π : (atomSupport π).ncard = (atomSupport π₁).ncard + (atomSupport π₂).ncard := by
    rw [hadd, atomSupport_add,
      Set.ncard_union_eq hdisj hπ₁fin.finite_atomSupport hπ₂fin.finite_atomSupport]
  have hsupp_σ : (atomSupport (η + π₂)).ncard ≤ (atomSupport η).ncard + (atomSupport π₂).ncard := by
    rw [atomSupport_add]
    exact Set.ncard_union_le (atomSupport η) (atomSupport π₂)
  omega

/-- **Disjoint decomposition of a trim plan.** If `π = π₁ + π₂` is a trim optimal plan between
finitely supported measures and `π₁, π₂` have disjoint atom supports, then both `π₁` and `π₂` are
trim optimal plans between their own marginals. -/
theorem IsTrimPlan.of_add_disjoint {c : X × Y → ℝ} {π π₁ π₂ : Measure (X × Y)}
    {μ : Measure X} {ν : Measure Y} (hπ : IsTrimPlan c π μ ν)
    (hμ : IsFinitelySupported μ) (hν : IsFinitelySupported ν) (hadd : π = π₁ + π₂)
    (hdisj : Disjoint (atomSupport π₁) (atomSupport π₂)) :
    IsTrimPlan c π₁ π₁.fst π₁.snd ∧ IsTrimPlan c π₂ π₂.fst π₂.snd :=
  ⟨isTrimPlan_of_add_disjoint_left hπ hμ hν hadd hdisj,
    isTrimPlan_of_add_disjoint_left hπ hμ hν (hadd.trans (add_comm π₁ π₂)) hdisj.symm⟩

/-- **Restriction inheritance for trim plans.** Every restriction `π.restrict A` (for any set
`A : Set (X × Y)`) of a trim optimal plan between finitely supported measures is a trim optimal plan
between its own marginals. -/
theorem IsTrimPlan.restrict {c : X × Y → ℝ} {π : Measure (X × Y)}
    {μ : Measure X} {ν : Measure Y} (hπ : IsTrimPlan c π μ ν)
    (hμ : IsFinitelySupported μ) (hν : IsFinitelySupported ν) (A : Set (X × Y)) :
    IsTrimPlan c (π.restrict A) (π.restrict A).fst (π.restrict A).snd := by
  have hπfin : IsFinitelySupported π := hμ.isFinitelySupported_coupling hν hπ.isCoupling
  have hdisj : Disjoint (atomSupport (π.restrict A)) (atomSupport (π.restrict Aᶜ)) := by
    rw [atomSupport_restrict, atomSupport_restrict]
    exact Set.disjoint_of_subset_left Set.inter_subset_right
      (Set.disjoint_of_subset_right Set.inter_subset_right disjoint_compl_right)
  exact (hπ.of_add_disjoint hμ hν (hπfin.restrict_add_restrict_compl A).symm hdisj).1

end TrimPlan

/-! ### 4. Support bipartite graph, acyclicity, and degree-1 leaf existence -/

section BipartiteAcyclicity

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]

/-- The **support bipartite graph** of a plan `π : Measure (X × Y)` on `X ⊕ Y`: a left vertex
`Sum.inl a` is adjacent to a right vertex `Sum.inr b` iff `(a, b) ∈ atomSupport π`. -/
def supportBipartiteGraph (π : Measure (X × Y)) : SimpleGraph (X ⊕ Y) where
  Adj u v := match u, v with
    | Sum.inl a, Sum.inr b => (a, b) ∈ atomSupport π
    | Sum.inr b, Sum.inl a => (a, b) ∈ atomSupport π
    | _, _ => False
  symm.symm u v h := by rcases u with a | b <;> rcases v with a' | b' <;> exact h
  loopless := ⟨fun u h ↦ by cases u <;> exact h⟩

/-- Characterization of adjacency in `supportBipartiteGraph`. -/
theorem supportBipartiteGraph_adj (π : Measure (X × Y)) (u v : X ⊕ Y) :
    (supportBipartiteGraph π).Adj u v ↔ match u, v with
      | Sum.inl a, Sum.inr b => (a, b) ∈ atomSupport π
      | Sum.inr b, Sum.inl a => (a, b) ∈ atomSupport π
      | _, _ => False := by
  rfl

@[simp]
theorem supportBipartiteGraph_inl_inl (π : Measure (X × Y)) (a a' : X) :
    ¬ (supportBipartiteGraph π).Adj (Sum.inl a) (Sum.inl a') :=
  id

@[simp]
theorem supportBipartiteGraph_inr_inr (π : Measure (X × Y)) (b b' : Y) :
    ¬ (supportBipartiteGraph π).Adj (Sum.inr b) (Sum.inr b') :=
  id

@[simp, grind =]
theorem supportBipartiteGraph_inl_inr (π : Measure (X × Y)) (a : X) (b : Y) :
    (supportBipartiteGraph π).Adj (Sum.inl a) (Sum.inr b) ↔ (a, b) ∈ atomSupport π := by
  rfl

@[simp, grind =]
theorem supportBipartiteGraph_inr_inl (π : Measure (X × Y)) (b : Y) (a : X) :
    (supportBipartiteGraph π).Adj (Sum.inr b) (Sum.inl a) ↔ (a, b) ∈ atomSupport π := by
  rfl

variable [MeasurableSingletonClass X] [MeasurableSingletonClass Y]

private theorem cycle_perturbation_absurd {c : X × Y → ℝ} {π : Measure (X × Y)}
    {μ : Measure X} {ν : Measure Y} (hπ : IsTrimPlan c π μ ν)
    (hπfin : IsFinitelySupported π) {k : ℕ} (hk : 0 < k)
    {pAdd pSub : Fin k → X × Y}
    (hpSub_inj : Function.Injective pSub)
    (hdisj : ∀ r₁ r₂, pAdd r₁ ≠ pSub r₂)
    (hpAdd_supp : ∀ r, pAdd r ∈ atomSupport π)
    (hpSub_supp : ∀ r, pSub r ∈ atomSupport π)
    (hfst : (∑ r : Fin k, Measure.dirac (pAdd r)).fst =
      (∑ r : Fin k, Measure.dirac (pSub r)).fst)
    (hsnd : (∑ r : Fin k, Measure.dirac (pAdd r)).snd =
      (∑ r : Fin k, Measure.dirac (pSub r)).snd)
    (hcost : ∑ r : Fin k, c (pAdd r) ≤ ∑ r : Fin k, c (pSub r)) :
    False := by
  classical
  have hne_fin : Nonempty (Fin k) := Fin.pos_iff_nonempty.1 hk
  have hfinπ : IsFiniteMeasure π := hπfin.isFiniteMeasure
  obtain ⟨r₀, -, hr₀min⟩ :=
    Finset.univ.exists_min_image (fun r : Fin k ↦ π {pSub r}) Finset.univ_nonempty
  set ε : ℝ≥0∞ := π {pSub r₀}
  have hεtop : ε ≠ ⊤ := measure_ne_top π _
  let κAdd : Measure (X × Y) := ∑ r : Fin k, Measure.dirac (pAdd r)
  let κSub : Measure (X × Y) := ∑ r : Fin k, Measure.dirac (pSub r)
  have hle_π : ε • κSub ≤ π := by
    have h1 : ε • κSub ≤ ∑ r : Fin k, π {pSub r} • Measure.dirac (pSub r) := by
      simp only [κSub, Finset.smul_sum]
      refine Finset.sum_le_sum fun r _ ↦ Measure.le_iff.2 fun s _ ↦ ?_
      simp only [smul_apply, smul_eq_mul]
      gcongr
      exact hr₀min r (Finset.mem_univ r)
    have h2 : ∑ r : Fin k, π {pSub r} • Measure.dirac (pSub r) =
        ∑ z ∈ Finset.univ.image pSub, π {z} • Measure.dirac z :=
      (Finset.sum_image (f := fun z ↦ π {z} • Measure.dirac z)
        (fun r₁ _ r₂ _ h ↦ hpSub_inj h)).symm
    have h3 : Finset.univ.image pSub ⊆ hπfin.atomSupportFinset := by
      intro z hz
      obtain ⟨r, -, rfl⟩ := Finset.mem_image.1 hz
      exact (hπfin.mem_atomSupportFinset_iff _).2 (hpSub_supp r)
    have h4 : ∑ z ∈ Finset.univ.image pSub, π {z} • Measure.dirac z ≤ π := by
      conv_rhs => rw [hπfin.eq_sum_dirac_atomSupportFinset, ← Finset.sum_sdiff h3]
      exact Measure.le_add_left le_rfl
    exact h1.trans (h2.le.trans h4)
  have hκSub_fin : IsFinitelySupported (ε • κSub) :=
    (isFinitelySupported_finset_sum Finset.univ (fun r ↦ Measure.dirac (pSub r))
      fun r _ ↦ isFinitelySupported_dirac (pSub r)).smul hεtop
  have hκAdd_fin : IsFinitelySupported (ε • κAdd) :=
    (isFinitelySupported_finset_sum Finset.univ (fun r ↦ Measure.dirac (pAdd r))
      fun r _ ↦ isFinitelySupported_dirac (pAdd r)).smul hεtop
  have hfin_sub : IsFiniteMeasure (ε • κSub) := hκSub_fin.isFiniteMeasure
  have hcoup_κ : TauCeti.IsCoupling (ε • κAdd) (ε • κSub).fst (ε • κSub).snd := by
    constructor
    · simp only [Measure.fst, Measure.map_smul _ measurable_fst.aemeasurable] at hfst ⊢
      exact congrArg (ε • ·) hfst
    · simp only [Measure.snd, Measure.map_smul _ measurable_snd.aemeasurable] at hsnd ⊢
      exact congrArg (ε • ·) hsnd
  let σ : Measure (X × Y) := (π - ε • κSub) + ε • κAdd
  have hσ_coup : TauCeti.IsCoupling σ μ ν := hπ.isCoupling.sub_add hle_π hcoup_κ
  have hπ_rem_fin : IsFinitelySupported (π - ε • κSub) := hπfin.sub (ε • κSub)
  have hσ_cost : ∫ z, c z ∂σ ≤ ∫ z, c z ∂π := by
    have hπ_eq : π = (π - ε • κSub) + ε • κSub := (Measure.sub_add_cancel_of_le hle_π).symm
    have hκ_cost (p : Fin k → X × Y) :
        ∫ z, c z ∂(ε • ∑ r : Fin k, Measure.dirac (p r)) = ε.toReal * ∑ r : Fin k, c (p r) := by
      rw [integral_smul_measure,
        integral_finsetSum_measure (fun r _ ↦ integrable_dirac eNorm_lt_top)]
      simp only [integral_dirac, smul_eq_mul]
    calc
      ∫ z, c z ∂σ
          = ∫ z, c z ∂(π - ε • κSub) + ∫ z, c z ∂(ε • κAdd) :=
            integral_add_measure (hπ_rem_fin.integrable c) (hκAdd_fin.integrable c)
      _ ≤ ∫ z, c z ∂(π - ε • κSub) + ∫ z, c z ∂(ε • κSub) := by
            rw [hκ_cost pAdd, hκ_cost pSub]
            gcongr
      _ = ∫ z, c z ∂π := by
            conv_rhs => rw [hπ_eq]
            exact (integral_add_measure (hπ_rem_fin.integrable c) (hκSub_fin.integrable c)).symm
  have hσ_opt : IsRealOptimalCoupling c σ μ ν :=
    ⟨hσ_coup, fun τ hτ ↦ hσ_cost.trans (hπ.isRealOptimalCoupling.integral_le hτ)⟩
  have hsupp_sub : atomSupport σ ⊆ atomSupport π := by
    intro z hz
    by_contra hzπ
    rw [mem_atomSupport_iff] at hz hzπ
    have hrem : (π - ε • κSub) {z} = 0 :=
      nonpos_iff_eq_zero.1 ((Measure.sub_le {z}).trans (not_not.1 hzπ).le)
    have hadd_z : (ε • κAdd) {z} = 0 := by
      simp only [κAdd, smul_apply, sum_apply, smul_eq_mul, Measure.dirac_apply]
      refine mul_eq_zero_of_right ε (Finset.sum_eq_zero fun r _ ↦ ?_)
      have hne : pAdd r ≠ z := fun hr ↦ hzπ (hr ▸ hpAdd_supp r)
      exact Set.indicator_of_notMem (by simpa using hne) _
    exact hz (by simp only [σ, add_apply, hrem, hadd_z, add_zero])
  have hr₀_notMem : pSub r₀ ∉ atomSupport σ := by
    rw [mem_atomSupport_iff, not_not]
    have hrem : (π - ε • κSub) {pSub r₀} = 0 := by
      rw [Measure.sub_apply (measurableSet_singleton _) hle_π]
      have hsub_val : (ε • κSub) {pSub r₀} = ε := by
        simp only [κSub, smul_apply, sum_apply, smul_eq_mul, Measure.dirac_apply]
        rw [Finset.sum_eq_single r₀]
        · simp
        · intro r _ hr
          have hne : pSub r ≠ pSub r₀ := fun h ↦ hr (hpSub_inj h)
          exact Set.indicator_of_notMem (by simpa using hne) _
        · intro hr
          exact absurd (Finset.mem_univ r₀) hr
      rw [hsub_val, tsub_self]
    have hadd_val : (ε • κAdd) {pSub r₀} = 0 := by
      simp only [κAdd, smul_apply, sum_apply, smul_eq_mul, Measure.dirac_apply]
      refine mul_eq_zero_of_right ε (Finset.sum_eq_zero fun r _ ↦ ?_)
      exact Set.indicator_of_notMem (by simpa using hdisj r r₀) _
    simp only [σ, add_apply, hrem, hadd_val, add_zero]
  have hlt : (atomSupport σ).ncard < (atomSupport π).ncard :=
    Set.ncard_lt_ncard (Set.ssubset_iff_subset_ne.2
      ⟨hsupp_sub, fun heq ↦ hr₀_notMem (heq ▸ hpSub_supp r₀)⟩) hπfin.finite_atomSupport
  exact absurd (hπ.ncard_le hσ_opt) (not_le_of_gt hlt)

/-- **Dantzig–Thapa acyclicity**: the support bipartite graph of any trim optimal plan between
finitely supported measures is acyclic. -/
theorem IsTrimPlan.isAcyclic_supportBipartiteGraph {c : X × Y → ℝ} {π : Measure (X × Y)}
    {μ : Measure X} {ν : Measure Y} (hπ : IsTrimPlan c π μ ν)
    (hμ : IsFinitelySupported μ) (hν : IsFinitelySupported ν) :
    (supportBipartiteGraph π).IsAcyclic := by
  classical
  have hπfin : IsFinitelySupported π := hμ.isFinitelySupported_coupling hν hπ.isCoupling
  rw [SimpleGraph.isAcyclic_iff_forall_not_isCycle]
  intro v₀ w₀ hw₀
  obtain ⟨a₀, w, hw⟩ : ∃ a₀ : X, ∃ w : (supportBipartiteGraph π).Walk (Sum.inl a₀) (Sum.inl a₀),
      w.IsCycle := by
    cases w₀ with
    | nil => exact absurd hw₀ SimpleGraph.Walk.not_isCycle_nil
    | @cons _ v₁ _ hadj w₁ =>
      rcases v₀ with a₀ | b₀
      · exact ⟨a₀, SimpleGraph.Walk.cons hadj w₁, hw₀⟩
      · rcases v₁ with a₀ | b₁
        · exact ⟨a₀, (SimpleGraph.Walk.cons hadj w₁).rotate (Sum.inl a₀)
            (List.mem_cons_of_mem _ (SimpleGraph.Walk.start_mem_support w₁)), hw₀.rotate _⟩
        · exact absurd hadj (supportBipartiteGraph_inr_inr π b₀ b₁)
  set n : ℕ := w.length
  have hn3 : 3 ≤ n := hw.three_le_length
  have hparity : ∀ i ≤ n, i % 2 = 0 ↔ (w.getVert i).isLeft = true := by
    intro i hi
    induction i with
    | zero => simp
    | succ i ih =>
      have hadj := w.adj_getVert_succ hi
      have hprev := ih (Nat.le_of_succ_le hi)
      rcases hu : w.getVert i with a | b <;> rcases hv : w.getVert (i + 1) with a' | b'
      · rw [hu, hv] at hadj; exact absurd hadj (supportBipartiteGraph_inl_inl π a a')
      · rw [hu] at hprev; simp only [Sum.isLeft_inl, iff_true] at hprev
        simp only [Sum.isLeft_inr, Bool.false_eq_true, iff_false]; omega
      · rw [hu] at hprev; simp only [Sum.isLeft_inr, Bool.false_eq_true, iff_false] at hprev
        simp only [Sum.isLeft_inl, iff_true]; omega
      · rw [hu, hv] at hadj; exact absurd hadj (supportBipartiteGraph_inr_inr π b b')
  have hn_even : n % 2 = 0 := (hparity n le_rfl).2 (by rw [w.getVert_length]; rfl)
  set k : ℕ := n / 2
  have hk_eq : 2 * k = n := by omega
  have hk_pos : 0 < k := by omega
  have hk_ne : NeZero k := ⟨hk_pos.ne'⟩
  let a : Fin k → X := fun r ↦
    (w.getVert (2 * r.1)).getLeft ((hparity (2 * r.1) (by omega)).1 (by omega))
  let b : Fin k → Y := fun r ↦
    (w.getVert (2 * r.1 + 1)).getRight (by
      have h := (hparity (2 * r.1 + 1) (by omega)).not
      rcases hv : w.getVert (2 * r.1 + 1) with a' | b' <;> simp_all)
  have ha_getVert (r : Fin k) : w.getVert (2 * r.1) = Sum.inl (a r) :=
    (Sum.inl_getLeft _ _).symm
  have hb_getVert (r : Fin k) : w.getVert (2 * r.1 + 1) = Sum.inr (b r) :=
    (Sum.inr_getRight _ _).symm
  have ha_succ_getVert (r : Fin k) : w.getVert (2 * r.1 + 2) = Sum.inl (a (r + 1)) := by
    have h1k : 1 < k := by omega
    have h1val : (1 : Fin k).1 = 1 := by simp [Nat.mod_eq_of_lt h1k]
    by_cases hr : r.1 + 1 < k
    · have hfin : (r + 1 : Fin k).1 = r.1 + 1 := by
        rw [Fin.val_add, h1val, Nat.mod_eq_of_lt hr]
      have h2 : 2 * (r + 1 : Fin k).1 = 2 * r.1 + 2 := by omega
      rw [← h2, ha_getVert]
    · have hrk : r.1 + 1 = k := by omega
      have hr0 : r + 1 = ⟨0, hk_pos⟩ :=
        Fin.ext (by rw [Fin.val_add, h1val, hrk, Nat.mod_self])
      have h2 : 2 * r.1 + 2 = n := by omega
      have h0 : w.getVert 0 = Sum.inl (a ⟨0, hk_pos⟩) := ha_getVert ⟨0, hk_pos⟩
      rw [h2, w.getVert_length, ← w.getVert_zero, h0, hr0]
  let pEven : Fin k → X × Y := fun r ↦ (a r, b r)
  let pOdd : Fin k → X × Y := fun r ↦ (a (r + 1), b r)
  have hlen (r : Fin k) : 2 * r.1 < w.edges.length := by rw [w.length_edges]; omega
  have hlen1 (r : Fin k) : 2 * r.1 + 1 < w.edges.length := by rw [w.length_edges]; omega
  have hedge_even (r : Fin k) :
      w.edges[2 * r.1]'(hlen r) = s(Sum.inl (a r), Sum.inr (b r)) := by
    rw [w.getElem_edges, ha_getVert, hb_getVert]
  have hedge_odd (r : Fin k) :
      w.edges[2 * r.1 + 1]'(hlen1 r) = s(Sum.inl (a (r + 1)), Sum.inr (b r)) := by
    rw [w.getElem_edges, hb_getVert, ha_succ_getVert, Sym2.eq_swap]
  have hnodup := List.nodup_iff_injective_getElem.1 hw.isTrail.edges_nodup
  have hpEven_inj : Function.Injective pEven := by
    intro r₁ r₂ heq
    have h1 : a r₁ = a r₂ := congrArg Prod.fst heq
    have h2 : b r₁ = b r₂ := congrArg Prod.snd heq
    have hidx : (⟨2 * r₁.1, hlen r₁⟩ : Fin w.edges.length) = ⟨2 * r₂.1, hlen r₂⟩ :=
      hnodup (by dsimp; rw [hedge_even r₁, hedge_even r₂, h1, h2])
    exact Fin.ext (by have := congrArg Fin.val hidx; dsimp at this; omega)
  have hpOdd_inj : Function.Injective pOdd := by
    intro r₁ r₂ heq
    have h1 : a (r₁ + 1) = a (r₂ + 1) := congrArg Prod.fst heq
    have h2 : b r₁ = b r₂ := congrArg Prod.snd heq
    have hidx : (⟨2 * r₁.1 + 1, hlen1 r₁⟩ : Fin w.edges.length) = ⟨2 * r₂.1 + 1, hlen1 r₂⟩ :=
      hnodup (by dsimp; rw [hedge_odd r₁, hedge_odd r₂, h1, h2])
    exact Fin.ext (by have := congrArg Fin.val hidx; dsimp at this; omega)
  have hdisj : ∀ r₁ r₂, pEven r₁ ≠ pOdd r₂ := by
    intro r₁ r₂ heq
    have h1 : a r₁ = a (r₂ + 1) := congrArg Prod.fst heq
    have h2 : b r₁ = b r₂ := congrArg Prod.snd heq
    have hidx : (⟨2 * r₁.1, hlen r₁⟩ : Fin w.edges.length) = ⟨2 * r₂.1 + 1, hlen1 r₂⟩ :=
      hnodup (by dsimp; rw [hedge_even r₁, hedge_odd r₂, h1, h2])
    have := congrArg Fin.val hidx
    dsimp at this
    omega
  have hpEven_supp : ∀ r, pEven r ∈ atomSupport π := fun r ↦ by
    have hadj := w.adj_getVert_succ (by omega : 2 * r.1 < n)
    rwa [ha_getVert, hb_getVert, supportBipartiteGraph_inl_inr] at hadj
  have hpOdd_supp : ∀ r, pOdd r ∈ atomSupport π := fun r ↦ by
    have hadj := w.adj_getVert_succ (by omega : 2 * r.1 + 1 < n)
    rwa [hb_getVert, ha_succ_getVert, supportBipartiteGraph_inr_inl] at hadj
  have hfst_eq : (∑ r : Fin k, Measure.dirac (pEven r)).fst =
      (∑ r : Fin k, Measure.dirac (pOdd r)).fst := by
    rw [fst_finset_sum, fst_finset_sum]
    simp only [Measure.fst, Measure.map_dirac' measurable_fst, pEven, pOdd]
    exact (Fintype.sum_equiv (Equiv.addRight (1 : Fin k)) _ _ fun _ ↦ rfl).symm
  have hsnd_eq : (∑ r : Fin k, Measure.dirac (pEven r)).snd =
      (∑ r : Fin k, Measure.dirac (pOdd r)).snd := by
    rw [snd_finset_sum, snd_finset_sum]
    simp only [Measure.snd, Measure.map_dirac' measurable_snd, pEven, pOdd]
  rcases le_total (∑ r : Fin k, c (pEven r)) (∑ r : Fin k, c (pOdd r)) with hle | hle
  · exact cycle_perturbation_absurd hπ hπfin hk_pos hpOdd_inj hdisj
      hpEven_supp hpOdd_supp hfst_eq hsnd_eq hle
  · exact cycle_perturbation_absurd hπ hπfin hk_pos hpEven_inj
      (fun r₁ r₂ h ↦ hdisj r₂ r₁ h.symm) hpOdd_supp hpEven_supp hfst_eq.symm hsnd_eq.symm hle

/-- **Support cardinality bound for trim plans.** A trim optimal plan between nonzero finitely
supported measures `μ` and `ν` satisfies `#spt(π) ≤ #spt(μ) + #spt(ν) - 1`. -/
theorem IsTrimPlan.ncard_atomSupport_le {c : X × Y → ℝ} {π : Measure (X × Y)}
    {μ : Measure X} {ν : Measure Y} (hπ : IsTrimPlan c π μ ν)
    (hμ : IsFinitelySupported μ) (hν : IsFinitelySupported ν) (hμ₀ : μ ≠ 0) :
    (atomSupport π).ncard ≤ (atomSupport μ).ncard + (atomSupport ν).ncard - 1 := by
  classical
  have hπfin : IsFinitelySupported π := hμ.isFinitelySupported_coupling hν hπ.isCoupling
  let S := hμ.atomSupportFinset
  let T := hν.atomSupportFinset
  let V := ↥S ⊕ ↥T
  obtain ⟨a₀, ha₀⟩ := hμ.nonempty_atomSupport hμ₀
  have hVne : Nonempty V := ⟨Sum.inl ⟨a₀, (hμ.mem_atomSupportFinset_iff a₀).2 ha₀⟩⟩
  let f : V ↪ X ⊕ Y :=
    { toFun := Sum.map Subtype.val Subtype.val
      inj' := by
        rintro (x₁ | y₁) (x₂ | y₂) h
        · exact congrArg Sum.inl (Subtype.ext (Sum.inl.inj h))
        · exact absurd h Sum.inl_ne_inr
        · exact absurd h Sum.inr_ne_inl
        · exact congrArg Sum.inr (Subtype.ext (Sum.inr.inj h)) }
  let H : SimpleGraph V := (supportBipartiteGraph π).comap f
  have hHacyc : H.IsAcyclic := (hπ.isAcyclic_supportBipartiteGraph hμ hν).of_comap f
  have hHbound := hHacyc.ncard_edgeSet_add_one_le_card
  have hVcard : Nat.card V = (atomSupport μ).ncard + (atomSupport ν).ncard := by
    rw [Nat.card_eq_fintype_card, Fintype.card_sum, Fintype.card_coe, Fintype.card_coe,
      hμ.card_atomSupportFinset, hν.card_atomSupportFinset]
  have hsub : atomSupport π ⊆ atomSupport μ ×ˢ atomSupport ν :=
    atomSupport_subset_prod_of_isCoupling hπ.isCoupling
  let φ : hπfin.atomSupportFinset → H.edgeSet := fun z ↦
    let hz := hsub ((hπfin.mem_atomSupportFinset_iff z.1).1 z.2)
    ⟨s(Sum.inl ⟨z.1.1, (hμ.mem_atomSupportFinset_iff z.1.1).2 hz.1⟩,
        Sum.inr ⟨z.1.2, (hν.mem_atomSupportFinset_iff z.1.2).2 hz.2⟩), by
      dsimp only [H, SimpleGraph.comap_adj, f, Sum.map_inl, Sum.map_inr]
      exact (supportBipartiteGraph_inl_inr π _ _).2 ((hπfin.mem_atomSupportFinset_iff z.1).1 z.2)⟩
  have hφ_bij : Function.Bijective φ := by
    refine ⟨fun z₁ z₂ heq ↦ ?_, fun e ↦ ?_⟩
    · have hsym := congrArg Subtype.val heq
      rw [Sym2.eq_iff] at hsym
      rcases hsym with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Subtype.ext (Prod.ext (congrArg Subtype.val (Sum.inl.inj h1))
          (congrArg Subtype.val (Sum.inr.inj h2)))
      · exact absurd h1 Sum.inl_ne_inr
    · rcases e with ⟨e, he⟩
      induction e using Sym2.inductionOn with
      | _ u v =>
        rw [SimpleGraph.mem_edgeSet] at he
        rcases u with a | b <;> rcases v with a' | b'
        · exact absurd he (supportBipartiteGraph_inl_inl π a.1 a'.1)
        · exact ⟨⟨(a.1, b'.1), (hπfin.mem_atomSupportFinset_iff _).2 he⟩, Subtype.ext rfl⟩
        · exact ⟨⟨(a'.1, b.1), (hπfin.mem_atomSupportFinset_iff _).2 he⟩,
            Subtype.ext Sym2.eq_swap⟩
        · exact absurd he (supportBipartiteGraph_inr_inr π b.1 b'.1)
  have hEcard : H.edgeSet.ncard = (atomSupport π).ncard := by
    have hnat := Nat.card_congr (Equiv.ofBijective φ hφ_bij)
    rw [Nat.card_eq_fintype_card, Fintype.card_coe, hπfin.card_atomSupportFinset,
      Nat.card_coe_set_eq H.edgeSet] at hnat
    exact hnat.symm
  omega

/-- **Unique partner on the left.** When `π` is a trim plan between nonzero finitely supported
measures with `(atomSupport ν).ncard ≤ (atomSupport μ).ncard`, some `a ∈ atomSupport μ` is
paired with a unique `b` in `atomSupport π`. -/
theorem IsTrimPlan.exists_unique_partner_left {c : X × Y → ℝ} {π : Measure (X × Y)}
    {μ : Measure X} {ν : Measure Y} (hπ : IsTrimPlan c π μ ν)
    (hμ : IsFinitelySupported μ) (hν : IsFinitelySupported ν) (hμ₀ : μ ≠ 0)
    (hle : (atomSupport ν).ncard ≤ (atomSupport μ).ncard) :
    ∃ a ∈ atomSupport μ, ∃! b : Y, (a, b) ∈ atomSupport π := by
  classical
  have hπfin : IsFinitelySupported π := hμ.isFinitelySupported_coupling hν hπ.isCoupling
  set S := hμ.atomSupportFinset
  set T := hν.atomSupportFinset
  set E := hπfin.atomSupportFinset
  have hsub : atomSupport π ⊆ atomSupport μ ×ˢ atomSupport ν :=
    atomSupport_subset_prod_of_isCoupling hπ.isCoupling
  let deg : X → ℕ := fun a ↦ (T.filter fun b ↦ (a, b) ∈ atomSupport π).card
  have hdeg_pos : ∀ a ∈ S, 1 ≤ deg a := by
    intro a haS
    have ha : μ {a} ≠ 0 := mem_atomSupport_iff.1 ((hμ.mem_atomSupportFinset_iff a).1 haS)
    by_contra h0
    have hcard0 : deg a = 0 := by omega
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff] at hcard0
    have hmass : μ {a} = ∑ b ∈ T, π {(a, b)} := by
      have h1 := hπ.isCoupling.measure_prod_univ (measurableSet_singleton a)
      have hsubST : atomSupport π ⊆ ((S ×ˢ T : Finset (X × Y)) : Set (X × Y)) :=
        hsub.trans (by simp [S, T])
      conv_lhs => rw [← h1, hπfin.eq_sum_dirac_of_subset hsubST]
      simp only [sum_apply, smul_apply, smul_eq_mul, Measure.dirac_apply, Finset.sum_product,
        Set.indicator_apply, Set.mem_prod, Set.mem_singleton_iff, Set.mem_univ, and_true,
        Pi.one_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_irrel, Finset.sum_const_zero,
        Finset.sum_ite_eq', haS, ↓reduceIte]
    have hsum0 : ∑ b ∈ T, π {(a, b)} = 0 :=
      Finset.sum_eq_zero fun b hb ↦ not_not.1 (mem_atomSupport_iff.1.mt (hcard0 hb))
    exact ha (hmass.trans hsum0)
  have hsum_deg : ∑ a ∈ S, deg a = E.card := by
    have hE_eq : E = S.biUnion fun a ↦ (T.filter fun b ↦ (a, b) ∈ atomSupport π).image (a, ·) := by
      ext ⟨a, b⟩
      simp only [E, hπfin.mem_atomSupportFinset_iff, Finset.mem_biUnion, Finset.mem_image,
        Finset.mem_filter, Prod.mk.injEq]
      constructor
      · intro hab
        have hmem := hsub hab
        exact ⟨a, (hμ.mem_atomSupportFinset_iff a).2 hmem.1,
          b, ⟨(hν.mem_atomSupportFinset_iff b).2 hmem.2, hab⟩, rfl, rfl⟩
      · rintro ⟨_, _, _, ⟨_, hab'⟩, rfl, rfl⟩
        exact hab'
    rw [hE_eq, Finset.card_biUnion]
    · exact Finset.sum_congr rfl fun a _ ↦
        (Finset.card_image_of_injective _ fun _ _ h ↦ (Prod.ext_iff.1 h).2).symm
    · intro a₁ _ a₂ _ hne
      rw [Function.onFun, Finset.disjoint_left]
      rintro ⟨x, y⟩ h1 h2
      obtain ⟨_, _, hax1⟩ := Finset.mem_image.1 h1
      obtain ⟨_, _, hax2⟩ := Finset.mem_image.1 h2
      exact hne ((Prod.ext_iff.1 hax1).1.trans (Prod.ext_iff.1 hax2).1.symm)
  have hbound : E.card < 2 * S.card := by
    have hnc := hπ.ncard_atomSupport_le hμ hν hμ₀
    rw [← hπfin.card_atomSupportFinset, ← hμ.card_atomSupportFinset,
      ← hν.card_atomSupportFinset] at hnc
    rw [← hμ.card_atomSupportFinset, ← hν.card_atomSupportFinset] at hle
    change E.card ≤ S.card + T.card - 1 at hnc
    change T.card ≤ S.card at hle
    have hSne : 1 ≤ S.card := by
      obtain ⟨a₀, ha₀⟩ := hμ.nonempty_atomSupport hμ₀
      exact Finset.card_pos.2 ⟨a₀, (hμ.mem_atomSupportFinset_iff a₀).2 ha₀⟩
    omega
  have hex : ∃ a ∈ S, deg a < 2 := by
    by_contra hge
    push Not at hge
    have h2 : 2 * S.card ≤ ∑ a ∈ S, deg a := by
      calc
        2 * S.card = ∑ _a ∈ S, 2 := by simp [mul_comm]
        _ ≤ ∑ a ∈ S, deg a := Finset.sum_le_sum fun a ha ↦ hge a ha
    omega
  obtain ⟨a, haS, ha_lt⟩ := hex
  have ha_eq : deg a = 1 := by have := hdeg_pos a haS; omega
  obtain ⟨b, hb⟩ := Finset.card_eq_one.1 ha_eq
  refine ⟨a, (hμ.mem_atomSupportFinset_iff a).1 haS, b, ?_, ?_⟩
  · have hmem : b ∈ T.filter fun b' ↦ (a, b') ∈ atomSupport π := by rw [hb]; simp
    exact (Finset.mem_filter.1 hmem).2
  · intro b' hb'
    have hb'T : b' ∈ T := (hν.mem_atomSupportFinset_iff b').2 (hsub hb').2
    have hmem : b' ∈ T.filter fun b'' ↦ (a, b'') ∈ atomSupport π :=
      Finset.mem_filter.2 ⟨hb'T, hb'⟩
    rw [hb, Finset.mem_singleton] at hmem
    exact hmem

/-- **Unique partner on the right.** When `π` is a trim plan between nonzero finitely supported
measures with `(atomSupport μ).ncard ≤ (atomSupport ν).ncard`, some `b ∈ atomSupport ν` is
paired with a unique `a` in `atomSupport π`. -/
theorem IsTrimPlan.exists_unique_partner_right {c : X × Y → ℝ} {π : Measure (X × Y)}
    {μ : Measure X} {ν : Measure Y} (hπ : IsTrimPlan c π μ ν)
    (hμ : IsFinitelySupported μ) (hν : IsFinitelySupported ν) (hμ₀ : μ ≠ 0)
    (hle : (atomSupport μ).ncard ≤ (atomSupport ν).ncard) :
    ∃ b ∈ atomSupport ν, ∃! a : X, (a, b) ∈ atomSupport π := by
  have hν₀ : ν ≠ 0 := by
    intro h
    apply hμ₀
    rw [← Measure.measure_univ_eq_zero, hπ.isCoupling.measure_univ_eq, h]
    simp
  obtain ⟨b, hb, a, ha, ha_uniq⟩ := hπ.swap.exists_unique_partner_left hν hμ hν₀ hle
  refine ⟨b, hb, a, ?_, fun a' ha' ↦ ?_⟩
  · rw [atomSupport_map_swap] at ha
    rcases ha with ⟨⟨x, y⟩, hxy, heq⟩
    rcases Prod.ext_iff.1 heq with ⟨rfl, rfl⟩
    exact hxy
  · refine ha_uniq a' ?_
    rw [atomSupport_map_swap]
    exact ⟨(a', b), ha', rfl⟩

/-- **Existence of a degree-1 leaf.** For any trim optimal plan `π` between nonzero finitely
supported measures `μ` and `ν`, either some `a ∈ atomSupport μ` has a unique partner `b` in
`atomSupport π` or some `b ∈ atomSupport ν` has a unique partner `a` in `atomSupport π`. -/
theorem IsTrimPlan.exists_unique_partner {c : X × Y → ℝ} {π : Measure (X × Y)}
    {μ : Measure X} {ν : Measure Y} (hπ : IsTrimPlan c π μ ν)
    (hμ : IsFinitelySupported μ) (hν : IsFinitelySupported ν) (hμ₀ : μ ≠ 0) :
    (∃ a ∈ atomSupport μ, ∃! b : Y, (a, b) ∈ atomSupport π) ∨
      (∃ b ∈ atomSupport ν, ∃! a : X, (a, b) ∈ atomSupport π) := by
  rcases le_total (atomSupport ν).ncard (atomSupport μ).ncard with hle | hle
  · exact Or.inl (hπ.exists_unique_partner_left hμ hν hμ₀ hle)
  · exact Or.inr (hπ.exists_unique_partner_right hμ hν hμ₀ hle)

/-- **Two-sided leaf existence for equal-size supports.** When `π` is a trim optimal plan between
nonzero finitely supported measures `μ` and `ν` with
`(atomSupport μ).ncard = (atomSupport ν).ncard`, both sides contain a point with a unique partner
in `atomSupport π`. -/
theorem IsTrimPlan.exists_unique_partner_both {c : X × Y → ℝ} {π : Measure (X × Y)}
    {μ : Measure X} {ν : Measure Y} (hπ : IsTrimPlan c π μ ν)
    (hμ : IsFinitelySupported μ) (hν : IsFinitelySupported ν) (hμ₀ : μ ≠ 0)
    (hcard : (atomSupport μ).ncard = (atomSupport ν).ncard) :
    (∃ a ∈ atomSupport μ, ∃! b : Y, (a, b) ∈ atomSupport π) ∧
      (∃ b ∈ atomSupport ν, ∃! a : X, (a, b) ∈ atomSupport π) :=
  ⟨hπ.exists_unique_partner_left hμ hν hμ₀ hcard.ge,
    hπ.exists_unique_partner_right hμ hν hμ₀ hcard.le⟩

end BipartiteAcyclicity

end Papers.arxiv_2104_13106

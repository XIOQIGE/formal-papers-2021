module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Liangang Ma, "Sequential convergence on the
   space of Borel measures", arXiv:2102.05840, https://arxiv.org/abs/2102.05840. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.MeasureTheory.Measure.TotalVariation.Basic
public import Mathlib.Topology.ContinuousMap.CompactlySupported
public import TauCeti.MeasureTheory.Measure.TotalVariation.Basic

import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.MeasureTheory.Integral.CompactlySupported
import Mathlib.Topology.Instances.EReal.Lemmas

/-!
# Sequential Convergence Modes on Spaces of Borel Measures: Definitions and Hierarchy

This module formalizes in Lean under standard Lean axioms the function classes, extended Borel
integration predicates, sequential convergence modes on spaces of Borel measures, and the basic
convergence hierarchy from Liangang Ma, *Sequential convergence on the space of Borel measures*
(`arXiv:2102.05840`).

## Main declarations

- **Function families**: `VanishesAtInfty`, `MemCompactSupportCont`,
  `tsupport_eq_closure_preimage_Iio_union_Ioi`, `MemBoundedCont`, `MemBoundedMeasurable`,
  `MemMeasurableIcc`, and inclusion lemmas.
- **Extended Borel integration**: `HasExtendedIntegral`, `extendedIntegral`,
  `TendstoExtendedIntegral`, and Bochner/Lebesgue bridges.
- **Convergence modes**: `TendstoFuncFamily`, `TendstoSetFamily`, `TendstoVague`,
  `TendstoVagueZeroAtInfty`, `TendstoWeak`, `TendstoSetwise`,
  `tendstoSetwise_iff_forall_measurableSet`, `etvIntegralSup`, `tvIntegralSup`, `TendstoTV`.
- **Mode hierarchy**: `TendstoSetwise.tendstoWeak`, `TendstoWeak.tendstoVagueZeroAtInfty`,
  `TendstoVagueZeroAtInfty.tendstoVague`, `TendstoWeak.tendstoVague`.

## Source correspondence

Source: `main.tex` (`arXiv:2102.05840`).

- Section 2 (`\label{sec2}`, `main.tex:139-161`): `VanishesAtInfty`, `MemCompactSupportCont`,
  `tsupport_eq_closure_preimage_Iio_union_Ioi`, `MemBoundedCont`, `MemBoundedMeasurable`,
  `MemMeasurableIcc`, and inclusions.
- Definition 2.1 (`\label{def2}`) and Remark 2.2 (`\label{rem1}`, `main.tex:165-181`):
  `TendstoVague`, `TendstoVagueZeroAtInfty`.
- Definition 2.6 (`main.tex:232-238`): `TendstoWeak`,
  `tendstoWeak_iff_tendsto_finiteMeasure`, `tendstoWeak_iff_tendsto_probabilityMeasure`.
- Definition 2.7 (`\label{def1}`, `main.tex:245-259`): `TendstoSetwise`,
  `tendstoSetwise_iff_forall_measurableSet`, `tendstoSetwise_iff_forall_measurableSet_ennreal`.
- Definition 2.11 (`\label{eq24}`, `main.tex:292-303`): `etvIntegralSup`, `tvIntegralSup`,
  `TendstoTV`.
- Mode hierarchy (`main.tex:322-326`): `TendstoSetwise.tendstoWeak`,
  `TendstoWeak.tendstoVagueZeroAtInfty`, `TendstoVagueZeroAtInfty.tendstoVague`,
  `TendstoWeak.tendstoVague`.
- Section 4 (`main.tex:688-705`) and Section 6 (`main.tex:1183-1197`): `HasExtendedIntegral`,
  `extendedIntegral`, `TendstoExtendedIntegral`, `TendstoFuncFamily`, `TendstoSetFamily`.

## Formalization notes

None.
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter Set Topology
open scoped ENNReal NNReal BoundedContinuousFunction CompactlySupported ZeroAtInfty

namespace Papers.arxiv_2102_05840

/-! ### 1. Function families on `X → ℝ` -/

section FunctionFamilies
variable {X : Type*}

section Topological
variable [TopologicalSpace X]

/-- Continuous `f : X → ℝ` with compact preimages `f ⁻¹' (Iic (-a) ∪ Ici a)` for all `a > 0`. -/
def VanishesAtInfty (f : X → ℝ) : Prop :=
  Continuous f ∧ ∀ a : ℝ, 0 < a → IsCompact (f ⁻¹' (Set.Iic (-a) ∪ Set.Ici a))

theorem vanishesAtInfty_def (f : X → ℝ) : VanishesAtInfty f ↔
    Continuous f ∧ ∀ a : ℝ, 0 < a → IsCompact (f ⁻¹' (Set.Iic (-a) ∪ Set.Ici a)) := Iff.rfl

@[simp, grind =]
theorem vanishesAtInfty_iff_tendsto_cocompact {f : X → ℝ} :
    VanishesAtInfty f ↔ Continuous f ∧ Tendsto f (cocompact X) (𝓝 0) := by
  refine ⟨fun ⟨hcont, hcomp⟩ ↦ ⟨hcont, Metric.tendsto_nhds.mpr fun ε hε ↦ ?_⟩,
    fun ⟨hcont, htend⟩ ↦ ⟨hcont, fun a ha ↦ ?_⟩⟩
  · filter_upwards [(hcomp (ε / 2) (half_pos hε)).compl_mem_cocompact] with x hx
    simp only [mem_compl_iff, mem_preimage, mem_union, mem_Iic, mem_Ici, not_or, not_le] at hx
    rw [Real.dist_eq, sub_zero, abs_lt]; exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
  · obtain ⟨K, hK, hKsub⟩ := mem_cocompact.mp (htend (Ioo_mem_nhds (neg_lt_zero.mpr ha) ha))
    refine hK.of_isClosed_subset ((isClosed_Iic.union isClosed_Ici).preimage hcont) fun x hx ↦ ?_
    by_contra hxK; have hx' : f x ∈ Ioo (-a) a := hKsub hxK
    rcases hx with hxle | hxge <;> [linarith [hx'.1, mem_Iic.mp hxle];
      linarith [hx'.2, mem_Ici.mp hxge]]

/-- Bundle a function satisfying `VanishesAtInfty` as an element of `C₀(X, ℝ)`. -/
def VanishesAtInfty.toZeroAtInfty {f : X → ℝ} (hf : VanishesAtInfty f) : C₀(X, ℝ) :=
  ⟨⟨f, hf.1⟩, (vanishesAtInfty_iff_tendsto_cocompact.mp hf).2⟩

@[simp, grind =]
theorem VanishesAtInfty.coe_toZeroAtInfty {f : X → ℝ} (hf : VanishesAtInfty f) :
    (hf.toZeroAtInfty : X → ℝ) = f := rfl

/-- Every `g : C₀(X, ℝ)` satisfies `VanishesAtInfty`. -/
theorem vanishesAtInfty_coe_zeroAtInfty (g : C₀(X, ℝ)) : VanishesAtInfty (g : X → ℝ) :=
  vanishesAtInfty_iff_tendsto_cocompact.mpr ⟨g.continuous, zero_at_infty g⟩

theorem vanishesAtInfty_iff_exists_zeroAtInfty {f : X → ℝ} :
    VanishesAtInfty f ↔ ∃ g : C₀(X, ℝ), (g : X → ℝ) = f :=
  ⟨fun hf ↦ ⟨hf.toZeroAtInfty, rfl⟩, fun ⟨g, hg⟩ ↦ hg ▸ vanishesAtInfty_coe_zeroAtInfty g⟩

/-- Continuous real-valued functions `f : X → ℝ` with compact topological support. -/
def MemCompactSupportCont (f : X → ℝ) : Prop := Continuous f ∧ HasCompactSupport f

theorem memCompactSupportCont_def (f : X → ℝ) :
    MemCompactSupportCont f ↔ Continuous f ∧ HasCompactSupport f := Iff.rfl

/-- The topological support of `f : X → ℝ` equals the closure of `f ⁻¹' (Iio 0 ∪ Ioi 0)`. -/
theorem tsupport_eq_closure_preimage_Iio_union_Ioi (f : X → ℝ) :
    tsupport f = closure (f ⁻¹' (Set.Iio 0 ∪ Set.Ioi 0)) := by
  rw [tsupport]; congr 1; ext x
  simp only [Function.mem_support, mem_preimage, mem_union, mem_Iio, mem_Ioi, ne_iff_lt_or_gt]

/-- Bundle a function satisfying `MemCompactSupportCont` as an element of `C_c(X, ℝ)`. -/
def MemCompactSupportCont.toCompactSupport {f : X → ℝ} (hf : MemCompactSupportCont f) : C_c(X, ℝ) :=
  ⟨⟨f, hf.1⟩, hf.2⟩

@[simp, grind =]
theorem MemCompactSupportCont.coe_toCompactSupport {f : X → ℝ} (hf : MemCompactSupportCont f) :
    (hf.toCompactSupport : X → ℝ) = f := rfl

/-- Every `g : C_c(X, ℝ)` satisfies `MemCompactSupportCont`. -/
theorem memCompactSupportCont_coe (g : C_c(X, ℝ)) : MemCompactSupportCont (g : X → ℝ) :=
  ⟨g.continuous, g.hasCompactSupport⟩

theorem memCompactSupportCont_iff_exists_compactlySupported {f : X → ℝ} :
    MemCompactSupportCont f ↔ ∃ g : C_c(X, ℝ), (g : X → ℝ) = f :=
  ⟨fun hf ↦ ⟨hf.toCompactSupport, rfl⟩, fun ⟨g, hg⟩ ↦ hg ▸ memCompactSupportCont_coe g⟩

/-- Bounded continuous real-valued functions `f : X → ℝ`. -/
def MemBoundedCont (f : X → ℝ) : Prop := Continuous f ∧ Bornology.IsBounded (Set.range f)

theorem memBoundedCont_def (f : X → ℝ) :
    MemBoundedCont f ↔ Continuous f ∧ Bornology.IsBounded (Set.range f) := Iff.rfl

theorem memBoundedCont_iff_exists_abs_le {f : X → ℝ} :
    MemBoundedCont f ↔ Continuous f ∧ ∃ C : ℝ, ∀ x, |f x| ≤ C := by
  rw [memBoundedCont_def, isBounded_iff_forall_norm_le]
  simp only [forall_mem_range, Real.norm_eq_abs]

/-- Bundle a function satisfying `MemBoundedCont` as an element of `X →ᵇ ℝ`. -/
def MemBoundedCont.toBoundedContinuousFunction {f : X → ℝ} (hf : MemBoundedCont f) : X →ᵇ ℝ :=
  ⟨⟨f, hf.1⟩, Metric.isBounded_range_iff.mp hf.2⟩

@[simp, grind =]
theorem MemBoundedCont.coe_toBoundedContinuousFunction {f : X → ℝ} (hf : MemBoundedCont f) :
    (hf.toBoundedContinuousFunction : X → ℝ) = f := rfl

/-- Every `g : X →ᵇ ℝ` satisfies `MemBoundedCont`. -/
theorem memBoundedCont_coe (g : X →ᵇ ℝ) : MemBoundedCont (g : X → ℝ) :=
  ⟨g.continuous, g.isBounded_range⟩

theorem memBoundedCont_iff_exists_boundedContinuousFunction {f : X → ℝ} :
    MemBoundedCont f ↔ ∃ g : X →ᵇ ℝ, (g : X → ℝ) = f :=
  ⟨fun hf ↦ ⟨hf.toBoundedContinuousFunction, rfl⟩, fun ⟨g, hg⟩ ↦ hg ▸ memBoundedCont_coe g⟩

/-- Every compactly supported continuous function vanishes at infinity (without `T2Space`). -/
theorem MemCompactSupportCont.vanishesAtInfty {f : X → ℝ} (hf : MemCompactSupportCont f) :
    VanishesAtInfty f := by
  refine ⟨hf.1, fun a ha ↦ hf.2.of_isClosed_subset
    ((isClosed_Iic.union isClosed_Ici).preimage hf.1) fun x hx ↦ subset_tsupport f ?_⟩
  rw [Function.mem_support]
  rcases hx with hxle | hxge <;> [linarith [mem_Iic.mp hxle]; linarith [mem_Ici.mp hxge]]

/-- Every continuous function vanishing at infinity is bounded and continuous. -/
theorem VanishesAtInfty.memBoundedCont {f : X → ℝ} (hf : VanishesAtInfty f) : MemBoundedCont f := by
  refine ⟨hf.1, ?_⟩
  let K : Set X := f ⁻¹' (Set.Iic (-1) ∪ Set.Ici 1)
  have hK : IsCompact (f '' K) := (hf.2 1 zero_lt_one).image hf.1
  have hKc : f '' Kᶜ ⊆ Set.Ioo (-1) 1 := by
    rintro _ ⟨x, hx, rfl⟩
    simp only [K, mem_compl_iff, mem_preimage, mem_union, mem_Iic, mem_Ici, not_or, not_le] at hx
    exact mem_Ioo.mpr hx
  rw [show Set.range f = f '' K ∪ f '' Kᶜ by rw [← image_union, union_compl_self, image_univ]]
  exact hK.isBounded.union ((Metric.isBounded_Ioo (-1) 1).subset hKc)

end Topological

section Measurable
variable [MeasurableSpace X]

/-- Bounded measurable real-valued functions `f : X → ℝ`. -/
def MemBoundedMeasurable (f : X → ℝ) : Prop := Measurable f ∧ Bornology.IsBounded (Set.range f)

theorem memBoundedMeasurable_def (f : X → ℝ) :
    MemBoundedMeasurable f ↔ Measurable f ∧ Bornology.IsBounded (Set.range f) := Iff.rfl

theorem memBoundedMeasurable_iff_exists_abs_le {f : X → ℝ} :
    MemBoundedMeasurable f ↔ Measurable f ∧ ∃ C : ℝ, ∀ x, |f x| ≤ C := by
  rw [memBoundedMeasurable_def, isBounded_iff_forall_norm_le]
  simp only [forall_mem_range, Real.norm_eq_abs]

/-- Measurable functions `f : X → ℝ` taking values in `[-γ, γ]`. -/
def MemMeasurableIcc (γ : ℝ) (f : X → ℝ) : Prop := Measurable f ∧ ∀ x, f x ∈ Set.Icc (-γ) γ

theorem memMeasurableIcc_def (γ : ℝ) (f : X → ℝ) :
    MemMeasurableIcc γ f ↔ Measurable f ∧ ∀ x, f x ∈ Set.Icc (-γ) γ := Iff.rfl

theorem memMeasurableIcc_iff_abs_le {γ : ℝ} {f : X → ℝ} :
    MemMeasurableIcc γ f ↔ Measurable f ∧ ∀ x, |f x| ≤ γ := by
  simp only [memMeasurableIcc_def, mem_Icc, _root_.abs_le]

/-- Every measurable function taking values in `[-γ, γ]` is bounded and measurable. -/
theorem MemMeasurableIcc.memBoundedMeasurable {γ : ℝ} {f : X → ℝ} (hf : MemMeasurableIcc γ f) :
    MemBoundedMeasurable f :=
  memBoundedMeasurable_iff_exists_abs_le.mpr ⟨hf.1, γ, fun x ↦ _root_.abs_le.mpr (hf.2 x)⟩

end Measurable

/-- On a space with measurable open sets, every bounded continuous function is bounded and
measurable. -/
theorem MemBoundedCont.memBoundedMeasurable [TopologicalSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X] {f : X → ℝ} (hf : MemBoundedCont f) : MemBoundedMeasurable f :=
  ⟨hf.1.measurable, hf.2⟩

end FunctionFamilies

/-! ### 2. Extended Borel integration -/

section ExtendedIntegration
variable {X : Type*} [MeasurableSpace X]

private lemma ofReal_max_zero (r : ℝ) : ENNReal.ofReal (max r 0) = ENNReal.ofReal r := by
  rcases le_total 0 r with hr | hr <;> simp [hr]

/-- A real-valued function `f : X → ℝ` has a well-defined extended integral under `μ` if at least
one of its positive or negative parts has finite Lebesgue integral. -/
def HasExtendedIntegral (μ : Measure X) (f : X → ℝ) : Prop :=
  (∫⁻ x, ENNReal.ofReal (f x) ∂μ) ≠ ⊤ ∨ (∫⁻ x, ENNReal.ofReal (-f x) ∂μ) ≠ ⊤

theorem hasExtendedIntegral_def (μ : Measure X) (f : X → ℝ) : HasExtendedIntegral μ f ↔
    (∫⁻ x, ENNReal.ofReal (f x) ∂μ) ≠ ⊤ ∨ (∫⁻ x, ENNReal.ofReal (-f x) ∂μ) ≠ ⊤ := Iff.rfl

theorem hasExtendedIntegral_iff_posPart_or_negPart (μ : Measure X) (f : X → ℝ) :
    HasExtendedIntegral μ f ↔ (∫⁻ x, ENNReal.ofReal (max (f x) 0) ∂μ) ≠ ⊤ ∨
      (∫⁻ x, ENNReal.ofReal (max (-f x) 0) ∂μ) ≠ ⊤ := by
  simp only [hasExtendedIntegral_def, ofReal_max_zero]

/-- Extended `EReal`-valued integral of `f : X → ℝ` under `μ` via positive and negative parts. -/
def extendedIntegral (μ : Measure X) (f : X → ℝ) : EReal :=
  (∫⁻ x, ENNReal.ofReal (f x) ∂μ : EReal) - (∫⁻ x, ENNReal.ofReal (-f x) ∂μ : EReal)

theorem extendedIntegral_def (μ : Measure X) (f : X → ℝ) : extendedIntegral μ f =
    (∫⁻ x, ENNReal.ofReal (f x) ∂μ : EReal) - (∫⁻ x, ENNReal.ofReal (-f x) ∂μ : EReal) := rfl

/-- Expression for `extendedIntegral` explicitly via `max (f x) 0` and `max (-f x) 0`. -/
theorem extendedIntegral_eq_posPart_sub_negPart (μ : Measure X) (f : X → ℝ) :
    extendedIntegral μ f = (∫⁻ x, ENNReal.ofReal (max (f x) 0) ∂μ : EReal) -
      (∫⁻ x, ENNReal.ofReal (max (-f x) 0) ∂μ : EReal) := by
  simp only [extendedIntegral_def, ofReal_max_zero]

@[simp, grind =]
theorem extendedIntegral_zero_measure (f : X → ℝ) :
    extendedIntegral (0 : Measure X) f = 0 := by simp [extendedIntegral_def]

@[simp, grind =]
theorem extendedIntegral_zero_fun (μ : Measure X) :
    extendedIntegral μ 0 = 0 := by simp [extendedIntegral_def]

private lemma lintegral_ofReal_ne_top_of_integrable {μ : Measure X} {f : X → ℝ}
    (hf : Integrable f μ) : (∫⁻ x, ENNReal.ofReal (f x) ∂μ) ≠ ⊤ := by
  refine ne_top_of_le_ne_top hf.2.ne (lintegral_mono fun x ↦ ?_)
  rw [← ofReal_norm, Real.norm_eq_abs]; exact ENNReal.ofReal_le_ofReal (le_abs_self (f x))

/-- Every Bochner integrable function has a well-defined extended integral. -/
theorem Integrable.hasExtendedIntegral {μ : Measure X} {f : X → ℝ} (hf : Integrable f μ) :
    HasExtendedIntegral μ f := Or.inl (lintegral_ofReal_ne_top_of_integrable hf)

/-- For Bochner integrable `f`, `extendedIntegral μ f = ((∫ x, f x ∂μ : ℝ) : EReal)`. -/
theorem extendedIntegral_of_integrable {μ : Measure X} {f : X → ℝ} (hf : Integrable f μ) :
    extendedIntegral μ f = ((∫ x, f x ∂μ : ℝ) : EReal) := by
  have hneg : (∫⁻ x, ENNReal.ofReal (-f x) ∂μ) ≠ ⊤ := lintegral_ofReal_ne_top_of_integrable hf.neg
  rw [integral_eq_lintegral_pos_part_sub_lintegral_neg_part hf, EReal.coe_sub,
    EReal.coe_ennreal_toReal (lintegral_ofReal_ne_top_of_integrable hf),
    EReal.coe_ennreal_toReal hneg, extendedIntegral_def]

/-- Every nonnegative function has a well-defined extended integral under any `μ`. -/
theorem hasExtendedIntegral_of_nonneg (μ : Measure X) {f : X → ℝ} (hf : ∀ x, 0 ≤ f x) :
    HasExtendedIntegral μ f := Or.inr <| by
  simp [fun x ↦ ENNReal.ofReal_eq_zero.mpr (neg_nonpos.mpr (hf x))]

/-- For nonnegative `f`, `extendedIntegral μ f` equals the coerced Lebesgue integral. -/
theorem extendedIntegral_of_nonneg (μ : Measure X) {f : X → ℝ} (hf : ∀ x, 0 ≤ f x) :
    extendedIntegral μ f = ((∫⁻ x, ENNReal.ofReal (f x) ∂μ : ℝ≥0∞) : EReal) := by
  simp [extendedIntegral_def, fun x ↦ ENNReal.ofReal_eq_zero.mpr (neg_nonpos.mpr (hf x))]

/-- Every bounded measurable function is Bochner integrable under any finite measure. -/
theorem MemBoundedMeasurable.integrable {f : X → ℝ} (hf : MemBoundedMeasurable f) (μ : Measure X)
    [IsFiniteMeasure μ] : Integrable f μ := by
  obtain ⟨hmeas, C, hC⟩ := memBoundedMeasurable_iff_exists_abs_le.mp hf
  exact Integrable.of_bound hmeas.aestronglyMeasurable C
    (Eventually.of_forall fun x ↦ by simpa [Real.norm_eq_abs] using hC x)

/-- Every compactly supported continuous function is integrable for measures finite on compacts. -/
theorem MemCompactSupportCont.integrable [TopologicalSpace X] [OpensMeasurableSpace X] {f : X → ℝ}
    (hf : MemCompactSupportCont f) (μ : Measure X) [IsFiniteMeasureOnCompacts μ] : Integrable f μ :=
  hf.1.integrable_of_hasCompactSupport hf.2

/-- Sequential convergence of extended integrals of `f : X → ℝ` along `ν : ℕ → Measure X` to `μ`. -/
def TendstoExtendedIntegral (ν : ℕ → Measure X) (μ : Measure X) (f : X → ℝ) : Prop :=
  (∀ᶠ n in atTop, HasExtendedIntegral (ν n) f) ∧ HasExtendedIntegral μ f ∧
    Tendsto (fun n ↦ extendedIntegral (ν n) f) atTop (𝓝 (extendedIntegral μ f))

theorem tendstoExtendedIntegral_def (ν : ℕ → Measure X) (μ : Measure X) (f : X → ℝ) :
    TendstoExtendedIntegral ν μ f ↔ (∀ᶠ n in atTop, HasExtendedIntegral (ν n) f) ∧
      HasExtendedIntegral μ f ∧
        Tendsto (fun n ↦ extendedIntegral (ν n) f) atTop (𝓝 (extendedIntegral μ f)) := Iff.rfl

theorem tendstoExtendedIntegral_iff_tendsto_integral_of_eventually {ν : ℕ → Measure X}
    {μ : Measure X} {f : X → ℝ} (hν : ∀ᶠ n in atTop, Integrable f (ν n)) (hμ : Integrable f μ) :
    TendstoExtendedIntegral ν μ f ↔ Tendsto (fun n ↦ ∫ x, f x ∂(ν n)) atTop (𝓝 (∫ x, f x ∂μ)) := by
  have hext_ν : (fun n ↦ extendedIntegral (ν n) f) =ᶠ[atTop]
      fun n ↦ ((∫ x, f x ∂(ν n) : ℝ) : EReal) :=
    hν.mono fun _ hn ↦ extendedIntegral_of_integrable hn
  rw [tendstoExtendedIntegral_def, extendedIntegral_of_integrable hμ]
  exact ⟨fun ⟨_, _, ht⟩ ↦ EReal.tendsto_coe.mp (ht.congr' hext_ν),
    fun ht ↦ ⟨hν.mono fun _ hn ↦ Integrable.hasExtendedIntegral hn,
      Integrable.hasExtendedIntegral hμ, (EReal.tendsto_coe.mpr ht).congr' hext_ν.symm⟩⟩

/-- When `f` is Bochner integrable for all `ν n` and `μ`, extended convergence reduces to Bochner.
-/
theorem tendstoExtendedIntegral_iff_tendsto_integral {ν : ℕ → Measure X} {μ : Measure X}
    {f : X → ℝ} (hν : ∀ n, Integrable f (ν n)) (hμ : Integrable f μ) :
    TendstoExtendedIntegral ν μ f ↔ Tendsto (fun n ↦ ∫ x, f x ∂(ν n)) atTop (𝓝 (∫ x, f x ∂μ)) :=
  tendstoExtendedIntegral_iff_tendsto_integral_of_eventually (Eventually.of_forall hν) hμ

theorem MemBoundedMeasurable.tendstoExtendedIntegral_iff_tendsto_integral {ν : ℕ → Measure X}
    {μ : Measure X} [∀ n, IsFiniteMeasure (ν n)] [IsFiniteMeasure μ] {f : X → ℝ}
    (hf : MemBoundedMeasurable f) : TendstoExtendedIntegral ν μ f ↔
      Tendsto (fun n ↦ ∫ x, f x ∂(ν n)) atTop (𝓝 (∫ x, f x ∂μ)) :=
  Papers.arxiv_2102_05840.tendstoExtendedIntegral_iff_tendsto_integral
    (fun n ↦ hf.integrable (ν n)) (hf.integrable μ)

theorem MemCompactSupportCont.tendstoExtendedIntegral_iff_tendsto_integral [TopologicalSpace X]
    [OpensMeasurableSpace X] {ν : ℕ → Measure X} {μ : Measure X}
    [∀ n, IsFiniteMeasureOnCompacts (ν n)] [IsFiniteMeasureOnCompacts μ] {f : X → ℝ}
    (hf : MemCompactSupportCont f) : TendstoExtendedIntegral ν μ f ↔
      Tendsto (fun n ↦ ∫ x, f x ∂(ν n)) atTop (𝓝 (∫ x, f x ∂μ)) :=
  Papers.arxiv_2102_05840.tendstoExtendedIntegral_iff_tendsto_integral
    (fun n ↦ hf.integrable (ν n)) (hf.integrable μ)

theorem tendstoExtendedIntegral_iff_tendsto_lintegral_of_nonneg {ν : ℕ → Measure X} {μ : Measure X}
    {f : X → ℝ} (hf : ∀ x, 0 ≤ f x) : TendstoExtendedIntegral ν μ f ↔
      Tendsto (fun n ↦ ∫⁻ x, ENNReal.ofReal (f x) ∂(ν n)) atTop
        (𝓝 (∫⁻ x, ENNReal.ofReal (f x) ∂μ)) := by
  simp only [tendstoExtendedIntegral_def, hasExtendedIntegral_of_nonneg _ hf, eventually_true,
    true_and, extendedIntegral_of_nonneg _ hf, EReal.tendsto_coe_ennreal]

end ExtendedIntegration

/-! ### 3. Sequential convergence modes and mode hierarchy -/

section ConvergenceModes
variable {X : Type*}

section GeneralFamilies
variable [MeasurableSpace X]

/-- Sequential `F`-convergence of Borel measures against a test family `F : Set (X → ℝ)`. -/
def TendstoFuncFamily (F : Set (X → ℝ)) (ν : ℕ → Measure X) (μ : Measure X) : Prop :=
  ∀ f ∈ F, TendstoExtendedIntegral ν μ f

theorem tendstoFuncFamily_def (F : Set (X → ℝ)) (ν : ℕ → Measure X) (μ : Measure X) :
    TendstoFuncFamily F ν μ ↔ ∀ f ∈ F, TendstoExtendedIntegral ν μ f := Iff.rfl

/-- Monotonicity of `TendstoFuncFamily` in the test family `F`. -/
theorem TendstoFuncFamily.mono {F₁ F₂ : Set (X → ℝ)} {ν : ℕ → Measure X} {μ : Measure X}
    (hsub : F₁ ⊆ F₂) (h : TendstoFuncFamily F₂ ν μ) : TendstoFuncFamily F₁ ν μ :=
  fun f hf ↦ h f (hsub hf)

/-- Sequential `S`-convergence of Borel measures on a family of sets `S : Set (Set X)`. -/
def TendstoSetFamily (S : Set (Set X)) (ν : ℕ → Measure X) (μ : Measure X) : Prop :=
  ∀ A ∈ S, Tendsto (fun n ↦ ν n A) atTop (𝓝 (μ A))

theorem tendstoSetFamily_def (S : Set (Set X)) (ν : ℕ → Measure X) (μ : Measure X) :
    TendstoSetFamily S ν μ ↔ ∀ A ∈ S, Tendsto (fun n ↦ ν n A) atTop (𝓝 (μ A)) := Iff.rfl

/-- Monotonicity of `TendstoSetFamily` in the set family `S`. -/
theorem TendstoSetFamily.mono {S₁ S₂ : Set (Set X)} {ν : ℕ → Measure X} {μ : Measure X}
    (hsub : S₁ ⊆ S₂) (h : TendstoSetFamily S₂ ν μ) : TendstoSetFamily S₁ ν μ :=
  fun A hA ↦ h A (hsub hA)

/-- For finite measures, `ν n A → μ A` in `ℝ≥0∞` iff `(ν n).real A → μ.real A`. -/
theorem tendsto_measure_iff_tendsto_measureReal {ν : ℕ → Measure X} {μ : Measure X}
    [∀ n, IsFiniteMeasure (ν n)] [IsFiniteMeasure μ] (A : Set X) :
    Tendsto (fun n ↦ ν n A) atTop (𝓝 (μ A)) ↔
      Tendsto (fun n ↦ (ν n).real A) atTop (𝓝 (μ.real A)) := by
  refine ⟨fun h ↦ (ENNReal.tendsto_toReal (measure_ne_top μ A)).comp h, fun h ↦ ?_⟩
  simpa only [Function.comp_def, ofReal_measureReal (measure_ne_top _ A)] using
    (ENNReal.continuous_ofReal.tendsto (μ.real A)).comp h

theorem tendstoSetFamily_iff_measureReal {S : Set (Set X)} {ν : ℕ → Measure X} {μ : Measure X}
    [∀ n, IsFiniteMeasure (ν n)] [IsFiniteMeasure μ] :
    TendstoSetFamily S ν μ ↔ ∀ A ∈ S, Tendsto (fun n ↦ (ν n).real A) atTop (𝓝 (μ.real A)) := by
  simp only [tendstoSetFamily_def, tendsto_measure_iff_tendsto_measureReal]

end GeneralFamilies

section VagueAndWeak
variable [TopologicalSpace X] [MeasurableSpace X]

/-- Vague sequential convergence of Borel measures against compactly supported continuous functions.
-/
def TendstoVague (ν : ℕ → Measure X) (μ : Measure X) : Prop :=
  TendstoFuncFamily {f | MemCompactSupportCont f} ν μ

theorem tendstoVague_def (ν : ℕ → Measure X) (μ : Measure X) :
    TendstoVague ν μ ↔ TendstoFuncFamily {f | MemCompactSupportCont f} ν μ := Iff.rfl

/-- Vague sequential convergence against continuous functions vanishing at infinity. -/
def TendstoVagueZeroAtInfty (ν : ℕ → Measure X) (μ : Measure X) : Prop :=
  TendstoFuncFamily {f | VanishesAtInfty f} ν μ

theorem tendstoVagueZeroAtInfty_def (ν : ℕ → Measure X) (μ : Measure X) :
    TendstoVagueZeroAtInfty ν μ ↔ TendstoFuncFamily {f | VanishesAtInfty f} ν μ := Iff.rfl

theorem tendstoVagueZeroAtInfty_iff_zeroAtInfty_extendedIntegral {ν : ℕ → Measure X}
    {μ : Measure X} : TendstoVagueZeroAtInfty ν μ ↔
      ∀ f : C₀(X, ℝ), TendstoExtendedIntegral ν μ f :=
  ⟨fun h f ↦ h f (vanishesAtInfty_coe_zeroAtInfty f),
    fun h _ hf ↦ hf.coe_toZeroAtInfty ▸ h hf.toZeroAtInfty⟩

/-- Weak sequential convergence of Borel measures against bounded continuous functions. -/
def TendstoWeak (ν : ℕ → Measure X) (μ : Measure X) : Prop :=
  TendstoFuncFamily {f | MemBoundedCont f} ν μ

theorem tendstoWeak_def (ν : ℕ → Measure X) (μ : Measure X) :
    TendstoWeak ν μ ↔ TendstoFuncFamily {f | MemBoundedCont f} ν μ := Iff.rfl

section OpensMeasurable
variable [OpensMeasurableSpace X]

theorem tendstoVague_iff_tendsto_integral_of_isFiniteMeasureOnCompacts {ν : ℕ → Measure X}
    {μ : Measure X} [∀ n, IsFiniteMeasureOnCompacts (ν n)] [IsFiniteMeasureOnCompacts μ] :
    TendstoVague ν μ ↔ ∀ f, MemCompactSupportCont f →
      Tendsto (fun n ↦ ∫ x, f x ∂(ν n)) atTop (𝓝 (∫ x, f x ∂μ)) :=
  ⟨fun h f hf ↦ hf.tendstoExtendedIntegral_iff_tendsto_integral.mp (h f hf),
    fun h f hf ↦ hf.tendstoExtendedIntegral_iff_tendsto_integral.mpr (h f hf)⟩

theorem tendstoVague_iff_tendsto_integral {ν : ℕ → Measure X} {μ : Measure X}
    [∀ n, IsFiniteMeasure (ν n)] [IsFiniteMeasure μ] : TendstoVague ν μ ↔
      ∀ f, MemCompactSupportCont f → Tendsto (fun n ↦ ∫ x, f x ∂(ν n)) atTop (𝓝 (∫ x, f x ∂μ)) :=
  tendstoVague_iff_tendsto_integral_of_isFiniteMeasureOnCompacts

theorem tendstoVague_iff_compactlySupported_of_isFiniteMeasureOnCompacts {ν : ℕ → Measure X}
    {μ : Measure X} [∀ n, IsFiniteMeasureOnCompacts (ν n)] [IsFiniteMeasureOnCompacts μ] :
    TendstoVague ν μ ↔
      ∀ f : C_c(X, ℝ), Tendsto (fun n ↦ ∫ x, f x ∂(ν n)) atTop (𝓝 (∫ x, f x ∂μ)) := by
  rw [tendstoVague_iff_tendsto_integral_of_isFiniteMeasureOnCompacts]
  exact ⟨fun h f ↦ h f (memCompactSupportCont_coe f),
    fun h _ hf ↦ hf.coe_toCompactSupport ▸ h hf.toCompactSupport⟩

theorem tendstoVague_iff_compactlySupported {ν : ℕ → Measure X} {μ : Measure X}
    [∀ n, IsFiniteMeasure (ν n)] [IsFiniteMeasure μ] : TendstoVague ν μ ↔
      ∀ f : C_c(X, ℝ), Tendsto (fun n ↦ ∫ x, f x ∂(ν n)) atTop (𝓝 (∫ x, f x ∂μ)) :=
  tendstoVague_iff_compactlySupported_of_isFiniteMeasureOnCompacts

theorem tendstoVagueZeroAtInfty_iff_tendsto_integral {ν : ℕ → Measure X} {μ : Measure X}
    [∀ n, IsFiniteMeasure (ν n)] [IsFiniteMeasure μ] : TendstoVagueZeroAtInfty ν μ ↔
      ∀ f, VanishesAtInfty f → Tendsto (fun n ↦ ∫ x, f x ∂(ν n)) atTop (𝓝 (∫ x, f x ∂μ)) :=
  ⟨fun h f hf ↦
      hf.memBoundedCont.memBoundedMeasurable.tendstoExtendedIntegral_iff_tendsto_integral.mp
        (h f hf),
    fun h f hf ↦
      hf.memBoundedCont.memBoundedMeasurable.tendstoExtendedIntegral_iff_tendsto_integral.mpr
        (h f hf)⟩

theorem tendstoVagueZeroAtInfty_iff_zeroAtInfty {ν : ℕ → Measure X} {μ : Measure X}
    [∀ n, IsFiniteMeasure (ν n)] [IsFiniteMeasure μ] : TendstoVagueZeroAtInfty ν μ ↔
      ∀ f : C₀(X, ℝ), Tendsto (fun n ↦ ∫ x, f x ∂(ν n)) atTop (𝓝 (∫ x, f x ∂μ)) := by
  rw [tendstoVagueZeroAtInfty_iff_tendsto_integral]
  exact ⟨fun h f ↦ h f (vanishesAtInfty_coe_zeroAtInfty f),
    fun h _ hf ↦ hf.coe_toZeroAtInfty ▸ h hf.toZeroAtInfty⟩

theorem tendstoWeak_iff_tendsto_integral {ν : ℕ → Measure X} {μ : Measure X}
    [∀ n, IsFiniteMeasure (ν n)] [IsFiniteMeasure μ] : TendstoWeak ν μ ↔
      ∀ f, MemBoundedCont f → Tendsto (fun n ↦ ∫ x, f x ∂(ν n)) atTop (𝓝 (∫ x, f x ∂μ)) :=
  ⟨fun h f hf ↦ hf.memBoundedMeasurable.tendstoExtendedIntegral_iff_tendsto_integral.mp (h f hf),
    fun h f hf ↦ hf.memBoundedMeasurable.tendstoExtendedIntegral_iff_tendsto_integral.mpr (h f hf)⟩

theorem tendstoWeak_iff_boundedContinuousFunction {ν : ℕ → Measure X} {μ : Measure X}
    [∀ n, IsFiniteMeasure (ν n)] [IsFiniteMeasure μ] : TendstoWeak ν μ ↔
      ∀ f : X →ᵇ ℝ, Tendsto (fun n ↦ ∫ x, f x ∂(ν n)) atTop (𝓝 (∫ x, f x ∂μ)) := by
  rw [tendstoWeak_iff_tendsto_integral]
  exact ⟨fun h f ↦ h f (memBoundedCont_coe f),
    fun h _ hf ↦ hf.coe_toBoundedContinuousFunction ▸ h hf.toBoundedContinuousFunction⟩

theorem tendstoWeak_iff_tendsto_finiteMeasure {ν : ℕ → Measure X} {μ : Measure X}
    [∀ n, IsFiniteMeasure (ν n)] [IsFiniteMeasure μ] : TendstoWeak ν μ ↔
      Tendsto (β := FiniteMeasure X) (fun n ↦ ⟨ν n, inferInstance⟩) atTop
        (𝓝 ⟨μ, inferInstance⟩) := by
  rw [tendstoWeak_iff_boundedContinuousFunction,
    FiniteMeasure.tendsto_iff_forall_integral_tendsto
      (μs := fun n ↦ (⟨ν n, inferInstance⟩ : FiniteMeasure X)) (μ := ⟨μ, inferInstance⟩)]
  rfl

/-- Equivalence between `TendstoWeak ν μ` on probability measures and convergence in
`ProbabilityMeasure X`. -/
theorem tendstoWeak_iff_tendsto_probabilityMeasure {ν : ℕ → Measure X} {μ : Measure X}
    [∀ n, IsProbabilityMeasure (ν n)] [IsProbabilityMeasure μ] : TendstoWeak ν μ ↔
      Tendsto (β := ProbabilityMeasure X) (fun n ↦ ⟨ν n, inferInstance⟩) atTop
        (𝓝 ⟨μ, inferInstance⟩) := by
  rw [tendstoWeak_iff_boundedContinuousFunction,
    ProbabilityMeasure.tendsto_iff_forall_integral_tendsto
      (μs := fun n ↦ (⟨ν n, inferInstance⟩ : ProbabilityMeasure X)) (μ := ⟨μ, inferInstance⟩)]
  rfl

end OpensMeasurable
end VagueAndWeak

section Setwise
variable [MeasurableSpace X]

/-- Setwise sequential convergence of Borel measures against bounded measurable functions. -/
def TendstoSetwise (ν : ℕ → Measure X) (μ : Measure X) : Prop :=
  TendstoFuncFamily {f | MemBoundedMeasurable f} ν μ

theorem tendstoSetwise_def (ν : ℕ → Measure X) (μ : Measure X) :
    TendstoSetwise ν μ ↔ TendstoFuncFamily {f | MemBoundedMeasurable f} ν μ := Iff.rfl

theorem tendstoSetwise_iff_tendsto_integral {ν : ℕ → Measure X} {μ : Measure X}
    [∀ n, IsFiniteMeasure (ν n)] [IsFiniteMeasure μ] : TendstoSetwise ν μ ↔
      ∀ f, MemBoundedMeasurable f → Tendsto (fun n ↦ ∫ x, f x ∂(ν n)) atTop (𝓝 (∫ x, f x ∂μ)) :=
  ⟨fun h f hf ↦ hf.tendstoExtendedIntegral_iff_tendsto_integral.mp (h f hf),
    fun h f hf ↦ hf.tendstoExtendedIntegral_iff_tendsto_integral.mpr (h f hf)⟩

private lemma integrable_and_integral_finset_sum_aux {ι : Type*} (s : Finset ι) {g : ι → X → ℝ}
    {ρ : Measure X} (hg : ∀ i ∈ s, Integrable (g i) ρ) :
    Integrable (fun x ↦ ∑ i ∈ s, g i x) ρ ∧
      ∫ x, (∑ i ∈ s, g i x) ∂ρ = ∑ i ∈ s, ∫ x, g i x ∂ρ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    obtain ⟨hint, heq⟩ := ih fun i hi ↦ hg i (Finset.mem_insert_of_mem hi)
    have ha' := hg a (Finset.mem_insert_self a s)
    simp only [Finset.sum_insert ha]
    exact ⟨ha'.fun_add hint, (integral_add ha' hint).trans (congrArg (∫ x, g a x ∂ρ + ·) heq)⟩

private lemma tendsto_finset_sum_aux {ι : Type*} (s : Finset ι) {u : ι → ℕ → ℝ} {l : ι → ℝ}
    (hu : ∀ i ∈ s, Tendsto (u i) atTop (𝓝 (l i))) :
    Tendsto (fun n ↦ ∑ i ∈ s, u i n) atTop (𝓝 (∑ i ∈ s, l i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simpa only [Finset.sum_insert ha] using (hu a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hu i (Finset.mem_insert_of_mem hi))

private lemma exists_simple_approx {f : X → ℝ} (hf : MemBoundedMeasurable f) {δ : ℝ} (hδ : 0 < δ) :
    ∃ g : X → ℝ, MemBoundedMeasurable g ∧ (∀ x, |f x - g x| ≤ δ) ∧
      ∃ (K : Finset ℤ) (E : ℤ → Set X), (∀ k, MeasurableSet (E k)) ∧
        ∀ (ρ : Measure X) [IsFiniteMeasure ρ],
          ∫ x, g x ∂ρ = ∑ k ∈ K, (k : ℝ) * δ * ρ.real (E k) := by
  obtain ⟨hmeas, C, hC⟩ := memBoundedMeasurable_iff_exists_abs_le.mp hf
  let B : ℝ := max C 0
  have hB : ∀ x, |f x| ≤ B := fun x ↦ (hC x).trans (le_max_left C 0)
  let N : ℕ := Nat.ceil (B / δ) + 1
  let K : Finset ℤ := Finset.Icc (-(N : ℤ)) (N : ℤ)
  let E : ℤ → Set X := fun k ↦ f ⁻¹' Set.Ico ((k : ℝ) * δ) (((k : ℝ) + 1) * δ)
  have hE_meas : ∀ k : ℤ, MeasurableSet (E k) := fun k ↦ measurableSet_Ico.preimage hmeas
  let g : X → ℝ := fun x ↦ ∑ k ∈ K, (E k).indicator (fun _ ↦ (k : ℝ) * δ) x
  have hg_eq : ∀ x, g x = (⌊f x / δ⌋ : ℝ) * δ := fun x ↦ by
    let k₀ : ℤ := ⌊f x / δ⌋
    have hk₀_mem : k₀ ∈ K := by
      have hdiv : |f x / δ| ≤ B / δ := by
        rw [abs_div, abs_of_pos hδ]; exact div_le_div_of_nonneg_right (hB x) hδ.le
      have hceil : B / δ ≤ (Nat.ceil (B / δ) : ℝ) := Nat.le_ceil (B / δ)
      have hcastN : ((N : ℤ) : ℝ) = (Nat.ceil (B / δ) : ℝ) + 1 := by simp [N]
      have hcastNegN : ((-(N : ℤ) : ℤ) : ℝ) = -((Nat.ceil (B / δ) : ℝ) + 1) := by simp [N]
      exact Finset.mem_Icc.mpr
        ⟨Int.le_floor.mpr (by rw [hcastNegN]; linarith [(_root_.abs_le.mp hdiv).1]),
        Int.floor_le_iff.mpr (by rw [hcastN]; linarith [(_root_.abs_le.mp hdiv).2])⟩
    have hxE : ∀ k : ℤ, x ∈ E k ↔ k = k₀ := fun k ↦ by
      simp only [E, mem_preimage, mem_Ico, k₀]
      rw [← le_div_iff₀ hδ, ← div_lt_iff₀ hδ, ← Int.floor_eq_iff, eq_comm]
    dsimp only [g]
    rw [Finset.sum_eq_single k₀ (fun k _ hk_ne ↦ indicator_of_notMem (mt (hxE k).mp hk_ne) _)
      (fun hk_not ↦ absurd hk₀_mem hk_not)]
    exact indicator_of_mem ((hxE k₀).mpr rfl) _
  have hfg : ∀ x, |f x - g x| ≤ δ := fun x ↦ by
    rw [hg_eq x]
    have h1 : (⌊f x / δ⌋ : ℝ) * δ ≤ f x := (le_div_iff₀ hδ).mp (Int.floor_le (f x / δ))
    have h2 : f x < ((⌊f x / δ⌋ : ℝ) + 1) * δ :=
      (div_lt_iff₀ hδ).mp (Int.lt_floor_add_one (f x / δ))
    exact _root_.abs_le.mpr ⟨by linarith, by linarith⟩
  refine ⟨g, memBoundedMeasurable_iff_exists_abs_le.mpr
    ⟨Finset.measurable_sum K fun k _ ↦ measurable_const.indicator (hE_meas k), B + δ, fun x ↦
      (by ring_nf : |g x| = |f x - (f x - g x)|).trans_le
        ((abs_sub _ _).trans (add_le_add (hB x) (hfg x)))⟩, hfg, K, E, hE_meas, fun ρ _ ↦ ?_⟩
  rw [(integrable_and_integral_finset_sum_aux K
    fun k _ ↦ (integrable_const _).indicator (hE_meas k)).2]
  exact Finset.sum_congr rfl fun k _ ↦ by
    rw [integral_indicator_const _ (hE_meas k), smul_eq_mul, mul_comm]

/-- Simple-function density characterization of setwise convergence for finite measures. -/
theorem tendstoSetwise_iff_forall_measurableSet {ν : ℕ → Measure X} {μ : Measure X}
    [∀ n, IsFiniteMeasure (ν n)] [IsFiniteMeasure μ] : TendstoSetwise ν μ ↔
      ∀ A, MeasurableSet A → Tendsto (fun n ↦ (ν n).real A) atTop (𝓝 (μ.real A)) := by
  rw [tendstoSetwise_iff_tendsto_integral]
  refine ⟨fun h A hA ↦ ?_, fun h f hf ↦ ?_⟩
  · simpa [integral_indicator_const _ hA] using h (A.indicator fun _ ↦ (1 : ℝ))
      (memBoundedMeasurable_iff_exists_abs_le.mpr
        ⟨measurable_const.indicator hA, 1, fun x ↦ by by_cases hx : x ∈ A <;> simp [hx]⟩)
  · obtain ⟨M, hM⟩ :=
      (Metric.isBounded_range_of_tendsto _ (h univ MeasurableSet.univ)).exists_pos_norm_le
    rw [Metric.tendsto_nhds]; intro ε hε
    have hdenom : 0 < M + μ.real univ + 1 :=
      by linarith [hM.1, measureReal_nonneg (μ := μ) (s := univ)]
    let δ : ℝ := ε / (4 * (M + μ.real univ + 1))
    have hδ : 0 < δ := div_pos hε (by positivity)
    obtain ⟨g, hg_mb, hfg_bound, K, E, hE_meas, hg_int⟩ := exists_simple_approx hf hδ
    have hg_tendsto : Tendsto (fun n ↦ ∫ x, g x ∂(ν n)) atTop (𝓝 (∫ x, g x ∂μ)) := by
      simp_rw [hg_int]
      exact tendsto_finset_sum_aux K fun k _ ↦ (h (E k) (hE_meas k)).const_mul ((k : ℝ) * δ)
    have herr : ∀ ρ : Measure X, [IsFiniteMeasure ρ] →
        |∫ x, f x ∂ρ - ∫ x, g x ∂ρ| ≤ δ * ρ.real univ := fun ρ _ ↦ by
      rw [← integral_sub (hf.integrable ρ) (hg_mb.integrable ρ), ← Real.norm_eq_abs]
      refine (norm_integral_le_integral_norm _).trans ((integral_mono
        ((hf.integrable ρ).sub (hg_mb.integrable ρ)).norm (integrable_const δ) fun x ↦ by
          simpa [Real.norm_eq_abs] using hfg_bound x).trans_eq ?_)
      rw [integral_const, smul_eq_mul, mul_comm]
    filter_upwards [(Metric.tendsto_nhds.mp hg_tendsto) (ε / 2) (half_pos hε)] with n hn
    rw [Real.dist_eq] at hn ⊢
    have hνn_le : (ν n).real univ ≤ M := by
      simpa [Real.norm_eq_abs, abs_of_nonneg (measureReal_nonneg (μ := ν n) (s := univ))]
        using hM.2 ((ν n).real univ) ⟨n, rfl⟩
    have hδ_sum : δ * (ν n).real univ + δ * μ.real univ < ε / 2 := by
      have hsum_lt : (ν n).real univ + μ.real univ < 2 * (M + μ.real univ + 1) :=
        by linarith [hM.1, measureReal_nonneg (μ := μ) (s := univ)]
      calc δ * (ν n).real univ + δ * μ.real univ = δ * ((ν n).real univ + μ.real univ) := by ring
        _ < δ * (2 * (M + μ.real univ + 1)) := mul_lt_mul_of_pos_left hsum_lt hδ
        _ = ε / 2 := by dsimp [δ]; field_simp [hdenom.ne']; ring
    have htri : |∫ x, f x ∂(ν n) - ∫ x, f x ∂μ| ≤ |∫ x, f x ∂(ν n) - ∫ x, g x ∂(ν n)| +
        |∫ x, g x ∂(ν n) - ∫ x, g x ∂μ| + |∫ x, f x ∂μ - ∫ x, g x ∂μ| :=
      (by ring_nf : |∫ x, f x ∂(ν n) - ∫ x, f x ∂μ| =
        |(∫ x, f x ∂(ν n) - ∫ x, g x ∂(ν n)) + (∫ x, g x ∂(ν n) - ∫ x, g x ∂μ) -
          (∫ x, f x ∂μ - ∫ x, g x ∂μ)|).trans_le
        ((abs_sub _ _).trans (add_le_add (abs_add_le _ _) le_rfl))
    linarith [herr (ν n), herr μ]

/-- `ℝ≥0∞` measurable-set characterization of setwise convergence for finite measures. -/
theorem tendstoSetwise_iff_forall_measurableSet_ennreal {ν : ℕ → Measure X} {μ : Measure X}
    [∀ n, IsFiniteMeasure (ν n)] [IsFiniteMeasure μ] :
    TendstoSetwise ν μ ↔ ∀ A, MeasurableSet A → Tendsto (fun n ↦ ν n A) atTop (𝓝 (μ A)) := by
  simp only [tendstoSetwise_iff_forall_measurableSet, tendsto_measure_iff_tendsto_measureReal]

theorem tendstoSetwise_iff_tendstoSetFamily_measurableSet {ν : ℕ → Measure X} {μ : Measure X}
    [∀ n, IsFiniteMeasure (ν n)] [IsFiniteMeasure μ] :
    TendstoSetwise ν μ ↔ TendstoSetFamily {A | MeasurableSet A} ν μ :=
  tendstoSetwise_iff_forall_measurableSet_ennreal

end Setwise

section TotalVariationDef
variable [MeasurableSpace X]

/-- Extended `ℝ≥0∞`-valued supremum of `|∫ f ∂μ₁ - ∫ f ∂μ₂|` over `MemMeasurableIcc γ f`, guarded
to evaluate to `⊤` if `f` fails Bochner integrability under `μ₁` or `μ₂`. -/
def etvIntegralSup (γ : ℝ) (μ₁ μ₂ : Measure X) : ℝ≥0∞ := by
  classical
  exact sSup ((fun f : X → ℝ ↦
    if Integrable f μ₁ ∧ Integrable f μ₂ then
      ENNReal.ofReal |∫ x, f x ∂μ₁ - ∫ x, f x ∂μ₂|
    else ⊤) '' {f | MemMeasurableIcc γ f})

theorem etvIntegralSup_def (γ : ℝ) (μ₁ μ₂ : Measure X)
    [DecidablePred fun f : X → ℝ ↦ Integrable f μ₁ ∧ Integrable f μ₂] :
    etvIntegralSup γ μ₁ μ₂ = sSup ((fun f : X → ℝ ↦
      if Integrable f μ₁ ∧ Integrable f μ₂ then ENNReal.ofReal |∫ x, f x ∂μ₁ - ∫ x, f x ∂μ₂|
      else ⊤) '' {f | MemMeasurableIcc γ f}) := by rw [etvIntegralSup]; congr!

/-- Real-valued supremum of `|∫ f ∂μ₁ - ∫ f ∂μ₂|` over measurable functions `f : X → [-γ, γ]`. -/
def tvIntegralSup (γ : ℝ) (μ₁ μ₂ : Measure X) : ℝ :=
  sSup ((fun f : X → ℝ ↦ |∫ x, f x ∂μ₁ - ∫ x, f x ∂μ₂|) '' {f | MemMeasurableIcc γ f})

theorem tvIntegralSup_def (γ : ℝ) (μ₁ μ₂ : Measure X) : tvIntegralSup γ μ₁ μ₂ =
    sSup ((fun f : X → ℝ ↦ |∫ x, f x ∂μ₁ - ∫ x, f x ∂μ₂|) '' {f | MemMeasurableIcc γ f}) := rfl

/-- Sequential convergence in total variation (TV): `etvIntegralSup 1 (ν n) μ → 0` as `n → ∞`. -/
def TendstoTV (ν : ℕ → Measure X) (μ : Measure X) : Prop :=
  Tendsto (fun n ↦ etvIntegralSup 1 (ν n) μ) atTop (𝓝 0)

theorem tendstoTV_def (ν : ℕ → Measure X) (μ : Measure X) :
    TendstoTV ν μ ↔ Tendsto (fun n ↦ etvIntegralSup 1 (ν n) μ) atTop (𝓝 0) := Iff.rfl

end TotalVariationDef
end ConvergenceModes

/-! ### 4. Basic mode hierarchy (Setwise → Weak → Vague) -/

section BasicHierarchy
variable {X : Type*}

/-- On a space with measurable open sets, setwise convergence implies weak convergence. -/
theorem TendstoSetwise.tendstoWeak [TopologicalSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X] {ν : ℕ → Measure X} {μ : Measure X} (h : TendstoSetwise ν μ) :
    TendstoWeak ν μ := h.mono fun _ hf ↦ hf.memBoundedMeasurable

/-- Weak convergence implies convergence against continuous functions vanishing at infinity. -/
theorem TendstoWeak.tendstoVagueZeroAtInfty [TopologicalSpace X] [MeasurableSpace X]
    {ν : ℕ → Measure X} {μ : Measure X} (h : TendstoWeak ν μ) :
    TendstoVagueZeroAtInfty ν μ := h.mono fun _ hf ↦ hf.memBoundedCont

/-- Convergence against continuous functions vanishing at infinity implies vague convergence. -/
theorem TendstoVagueZeroAtInfty.tendstoVague [TopologicalSpace X] [MeasurableSpace X]
    {ν : ℕ → Measure X} {μ : Measure X} (h : TendstoVagueZeroAtInfty ν μ) :
    TendstoVague ν μ := h.mono fun _ hf ↦ hf.vanishesAtInfty

/-- Weak convergence implies vague convergence. -/
theorem TendstoWeak.tendstoVague [TopologicalSpace X] [MeasurableSpace X]
    {ν : ℕ → Measure X} {μ : Measure X} (h : TendstoWeak ν μ) :
    TendstoVague ν μ := h.tendstoVagueZeroAtInfty.tendstoVague

end BasicHierarchy

end Papers.arxiv_2102_05840

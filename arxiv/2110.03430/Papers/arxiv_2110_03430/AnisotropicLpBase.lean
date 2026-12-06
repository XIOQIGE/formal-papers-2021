module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: M. R. Formica, E. Ostrovsky, L. Sirota,
   "Moment and exponential tail estimations for norms of random variables and random operators
   in mixed (anisotropic) Lebesgue-Riesz spaces", arXiv:2110.03430,
   https://arxiv.org/abs/2110.03430. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import PaperLib.MeasureTheory.Function.MixedLp
public import PaperLib.MeasureTheory.Measure.MeasureAlgebra
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
public import Mathlib.MeasureTheory.Measure.Regular

import TauCeti.MeasureTheory.Function.Lp.LIntegralRpow
import TauCeti.MeasureTheory.Integral.MinkowskiIntegral

/-!
# Anisotropic Lebesgue–Riesz Spaces: Definitions, Measurability, and Structure

This module defines separable measures via the Fréchet–Nikodym measure algebra and develops the
`l`-tuple mixed (anisotropic) Lebesgue–Riesz extended seminorm `eAnisotropicNorm`, membership
predicate `MemAnisotropicLp`, and real-valued seminorm `anisotropicNorm` from Section 1 of
Formica, Ostrovsky, and Sirota (`arXiv:2110.03430v1`) under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2110_03430.IsSeparableMeasure`,
  `Papers.arxiv_2110_03430.isSeparableMeasure_iff`,
  `Papers.arxiv_2110_03430.measure_sdiff_add_sdiff_eq_symmDiff`,
  `Papers.arxiv_2110_03430.isSeparableMeasure_of_outerRegular_of_secondCountable`,
  `Papers.arxiv_2110_03430.isSeparableMeasure_volume_restrict_Ioo`:
  separable measures via `MeasureTheory.MeasureAlgebra μ` and countable measurable approximation.
* `Papers.arxiv_2110_03430.eAnisotropicNorm`,
  `Papers.arxiv_2110_03430.MemAnisotropicLp`,
  `Papers.arxiv_2110_03430.anisotropicNorm`,
  `Papers.arxiv_2110_03430.ofRealVec`,
  `Papers.arxiv_2110_03430.eMaxExp`,
  `Papers.arxiv_2110_03430.maxExp`:
  iterated `l`-tuple mixed Lebesgue–Riesz seminorms, membership predicate, real-exponent lift, and
  maximum exponent functionals.
* `Papers.arxiv_2110_03430.measurableEquivSnoc`,
  `Papers.arxiv_2110_03430.measurePreserving_snoc`,
  `Papers.arxiv_2110_03430.measurable_eAnisotropicNorm_prod_left`,
  `Papers.arxiv_2110_03430.aestronglyMeasurable_eAnisotropicNorm_prod_left`,
  `Papers.arxiv_2110_03430.aestronglyMeasurable_eAnisotropicNorm_prod_right`,
  `Papers.arxiv_2110_03430.eAnisotropicNorm_congr_ae`,
  `Papers.arxiv_2110_03430.ae_lt_top_of_eAnisotropicNorm_lt_top`:
  product splitting, joint-to-section measurability, almost-everywhere congruence, and a.e.
  finiteness.
* `Papers.arxiv_2110_03430.eAnisotropicLIntegral`,
  `Papers.arxiv_2110_03430.eAnisotropicNorm_eq_eAnisotropicLIntegral_rpow`,
  `Papers.arxiv_2110_03430.eAnisotropicNorm_one`,
  `Papers.arxiv_2110_03430.eAnisotropicNorm_two`,
  `Papers.arxiv_2110_03430.eAnisotropicNorm_three`,
  `Papers.arxiv_2110_03430.eAnisotropicNorm_cons`,
  `Papers.arxiv_2110_03430.eAnisotropicNorm_const_eq_eLpNorm_pi`:
  nested ratio-of-exponents integral formula, `l = 1, 2, 3` specializations, head-peeling
  (`Fin.cons`) recursion, and isotropic product-measure identification.

## Source correspondence

Corresponds to Section 1 (`main.tex`, lines 118–166 and 188–208).
See `Papers/arxiv_2110_03430/AnisotropicLp.lean` for factorization, Hölder, and permutation
inequalities.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set
open scoped ENNReal NNReal symmDiff Topology

namespace Papers.arxiv_2110_03430

/-! ### 1. Separable Measures and Symmetric-Difference Distance -/

section SeparableMeasure

/-- For measurable sets `D₁` and `D₂`, the sum of set-difference measures equals the measure of
their symmetric difference `D₁ ∆ D₂`. -/
theorem measure_sdiff_add_sdiff_eq_symmDiff {α : Type*} [MeasurableSpace α] (μ : Measure α)
    {D₁ D₂ : Set α} (hD₁ : MeasurableSet D₁) (hD₂ : MeasurableSet D₂) :
    μ (D₁ \ D₂) + μ (D₂ \ D₁) = μ (D₁ ∆ D₂) := by
  rw [Set.symmDiff_def, measure_union disjoint_sdiff_sdiff (hD₂.diff hD₁)]

/-- A measure `μ` on `α` is separable if its Fréchet–Nikodym measure algebra
`MeasureTheory.MeasureAlgebra μ` (under `edist [D₁] [D₂] = μ (D₁ ∆ D₂)`) is separable. -/
def IsSeparableMeasure {α : Type*} [MeasurableSpace α] (μ : Measure α) : Prop :=
  TopologicalSpace.SeparableSpace (MeasureTheory.MeasureAlgebra μ)

theorem isSeparableMeasure_def {α : Type*} [MeasurableSpace α] (μ : Measure α) :
    IsSeparableMeasure μ ↔ TopologicalSpace.SeparableSpace (MeasureTheory.MeasureAlgebra μ) :=
  Iff.rfl

/-- Characterization of `IsSeparableMeasure μ` via a countable family `S` of measurable sets
approximating every measurable set `D` in symmetric-difference measure `μ (D ∆ B) < ε`. -/
@[simp, grind =]
theorem isSeparableMeasure_iff {α : Type*} [MeasurableSpace α] {μ : Measure α} :
    IsSeparableMeasure μ ↔
      ∃ S : Set (Set α), S.Countable ∧ (∀ B ∈ S, MeasurableSet B) ∧
        ∀ D : Set α, MeasurableSet D → ∀ ε : ℝ≥0∞, 0 < ε → ∃ B ∈ S, μ (D ∆ B) < ε := by
  refine ⟨fun h ↦ ?_, fun ⟨S, hSc, hSm, happrox⟩ ↦ ?_⟩
  · obtain ⟨s, hsc, hsd⟩ := h.exists_countable_dense
    refine ⟨(fun a : MeasureAlgebra μ ↦ (Quotient.out a).1) '' s, hsc.image _,
      fun _ ⟨a, _, ha⟩ ↦ ha ▸ (Quotient.out a).2, fun D hD ε hε ↦ ?_⟩
    obtain ⟨a, has, ha⟩ := EMetric.mem_closure_iff.mp (hsd (MeasureAlgebra.mk μ D hD)) ε hε
    refine ⟨(Quotient.out a).1, ⟨a, has, rfl⟩, ?_⟩
    have hout : MeasureAlgebra.mk μ (Quotient.out a).1 (Quotient.out a).2 = a := Quotient.out_eq a
    rwa [← MeasureAlgebra.edist_mk_mk hD (Quotient.out a).2, hout]
  · have : Countable S := hSc.to_subtype
    refine ⟨⟨Set.range (fun B : S ↦ MeasureAlgebra.mk μ B.1 (hSm B.1 B.2)),
      Set.countable_range _, fun a ↦ ?_⟩⟩
    induction a using MeasureAlgebra.ind with | _ D hD =>
    rw [EMetric.mem_closure_iff]
    intro ε hε
    obtain ⟨B, hBS, hlt⟩ := happrox D hD ε hε
    exact ⟨MeasureAlgebra.mk μ B (hSm B hBS), ⟨⟨B, hBS⟩, rfl⟩,
      by rwa [MeasureAlgebra.edist_mk_mk hD (hSm B hBS)]⟩

theorem isSeparableMeasure_zero {α : Type*} [MeasurableSpace α] :
    IsSeparableMeasure (0 : Measure α) := by
  rw [isSeparableMeasure_iff]
  exact ⟨{∅}, Set.countable_singleton _, by simp, fun _ _ _ hε ↦ ⟨∅, rfl, by simpa using hε⟩⟩

theorem isSeparableMeasure_dirac {α : Type*} [MeasurableSpace α] (x : α) :
    IsSeparableMeasure (Measure.dirac x) := by
  rw [isSeparableMeasure_iff]
  refine ⟨{∅, Set.univ}, (Set.finite_singleton _ |>.insert _).countable, ?_, fun D hD ε hε ↦ ?_⟩
  · rintro B (rfl | rfl) <;> simp
  · by_cases hx : x ∈ D
    · refine ⟨Set.univ, Or.inr rfl, ?_⟩
      have hmem : x ∉ D ∆ Set.univ := by simp [Set.mem_symmDiff, hx]
      rw [Measure.dirac_apply' _ (hD.symmDiff MeasurableSet.univ), Set.indicator_of_notMem hmem]
      exact hε
    · refine ⟨∅, Or.inl rfl, ?_⟩
      have hmem : x ∉ D ∆ (∅ : Set α) := by simp [Set.mem_symmDiff, hx]
      rw [Measure.dirac_apply' _ (hD.symmDiff MeasurableSet.empty), Set.indicator_of_notMem hmem]
      exact hε

theorem isSeparableMeasure_of_finite {α : Type*} [MeasurableSpace α] [Finite α] (μ : Measure α) :
    IsSeparableMeasure μ := by
  rw [isSeparableMeasure_iff]
  exact ⟨{B : Set α | MeasurableSet B}, (Set.toFinite _).countable, fun _ hB ↦ hB,
    fun D hD _ hε ↦ ⟨D, hD, by simpa using hε⟩⟩

/-- Every finite outer-regular measure on a second-countable topological space with measurable open
sets is separable. -/
theorem isSeparableMeasure_of_outerRegular_of_secondCountable {α : Type*} [TopologicalSpace α]
    [SecondCountableTopology α] [MeasurableSpace α] [OpensMeasurableSpace α] (μ : Measure α)
    [μ.OuterRegular] [IsFiniteMeasure μ] : IsSeparableMeasure μ := by
  classical
  obtain ⟨ℬ, hℬ_count, -, hℬ_basis⟩ := TopologicalSpace.exists_countable_basis α
  have : Countable ℬ := hℬ_count.to_subtype
  let S : Set (Set α) := Set.range (fun F : Finset ℬ ↦ ⋃ b ∈ F, (b : Set α))
  rw [isSeparableMeasure_iff]
  refine ⟨S, Set.countable_range _, ?_, fun D hD ε hε ↦ ?_⟩
  · rintro _ ⟨F, rfl⟩
    exact (isOpen_biUnion fun b _ ↦ hℬ_basis.isOpen b.2).measurableSet
  · rcases eq_or_ne ε ∞ with rfl | hε_top
    · exact ⟨∅, ⟨∅, by simp⟩, by simp⟩
    · have hδ_pos : 0 < ε / 2 := ENNReal.half_pos hε.ne'
      obtain ⟨U, hDU, hUo, -, hUD⟩ :=
        hD.exists_isOpen_sdiff_lt (measure_ne_top μ D) hδ_pos.ne'
      let ι := {b : ℬ // (b : Set α) ⊆ U}
      rcases isEmpty_or_nonempty ι with h_emp | h_nonemp
      · have hU_empty : U = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun x hxU ↦ by
          obtain ⟨b, hbℬ, -, hbU⟩ := hℬ_basis.mem_nhds_iff.mp (hUo.mem_nhds hxU)
          exact h_emp.false ⟨⟨b, hbℬ⟩, hbU⟩
        exact ⟨∅, ⟨∅, by simp⟩, by simpa [Set.eq_empty_of_subset hDU hU_empty] using hε⟩
      · obtain ⟨g, hg_surj⟩ := exists_surjective_nat ι
        let W : ℕ → Set α := fun n ↦ ⋃ k ∈ Finset.range n, ((g k).1 : Set α)
        have hW_mem : ∀ n, W n ∈ S := fun n ↦ ⟨(Finset.range n).image (fun k ↦ (g k).1), by
          ext x; simp [W]⟩
        have hW_sub : ∀ n, W n ⊆ U := fun n ↦ Set.iUnion₂_subset fun k _ ↦ (g k).2
        have hW_open : ∀ n, IsOpen (W n) := fun n ↦
          isOpen_biUnion fun k _ ↦ hℬ_basis.isOpen (g k).1.2
        have hW_mono : Monotone W := fun _ _ hmn ↦
          Set.biUnion_subset_biUnion_left (Finset.range_mono hmn)
        have hW_iUnion : (⋃ n, W n) = U := by
          refine Set.Subset.antisymm (Set.iUnion_subset hW_sub) fun x hxU ↦ ?_
          obtain ⟨b, hbℬ, hxb, hbU⟩ := hℬ_basis.mem_nhds_iff.mp (hUo.mem_nhds hxU)
          obtain ⟨k, hk⟩ := hg_surj ⟨⟨b, hbℬ⟩, hbU⟩
          refine Set.mem_iUnion.mpr ⟨k + 1,
            Set.mem_biUnion (Finset.mem_range.mpr (Nat.lt_succ_self k)) ?_⟩
          simpa [hk] using hxb
        have h_anti : Antitone (fun n ↦ U \ W n) := fun _ _ hmn ↦
          Set.sdiff_subset_sdiff Subset.rfl (hW_mono hmn)
        have h_tendsto := tendsto_measure_iInter_atTop
          (fun n ↦ (hUo.measurableSet.diff (hW_open n).measurableSet).nullMeasurableSet) h_anti
          ⟨0, measure_ne_top μ _⟩
        rw [← Set.sdiff_iUnion, hW_iUnion, Set.sdiff_self, measure_empty] at h_tendsto
        obtain ⟨n, hn⟩ := (h_tendsto.eventually (Iio_mem_nhds hδ_pos)).exists
        refine ⟨W n, hW_mem n, ?_⟩
        have hsymm_sub : D ∆ W n ⊆ (U \ W n) ∪ (U \ D) := fun x hx ↦
          hx.elim (fun h ↦ Or.inl ⟨hDU h.1, h.2⟩) (fun h ↦ Or.inr ⟨hW_sub n h.1, h.2⟩)
        calc μ (D ∆ W n)
            ≤ μ ((U \ W n) ∪ (U \ D)) := measure_mono hsymm_sub
          _ ≤ μ (U \ W n) + μ (U \ D) := measure_union_le _ _
          _ < ε / 2 + ε / 2 := ENNReal.add_lt_add hn hUD
          _ = ε := ENNReal.add_halves ε

/-- Restricted Lebesgue measure on any bounded open interval `(a, b) ⊆ ℝ` is separable. -/
theorem isSeparableMeasure_volume_restrict_Ioo (a b : ℝ) :
    IsSeparableMeasure ((volume : Measure ℝ).restrict (Set.Ioo a b)) := by
  have : IsFiniteMeasure ((volume : Measure ℝ).restrict (Set.Ioo a b)) :=
    ⟨by simp [Real.volume_Ioo]⟩
  exact isSeparableMeasure_of_outerRegular_of_secondCountable _

end SeparableMeasure

/-! ### 2. Iterated Anisotropic Lebesgue–Riesz Seminorms and Spaces -/

section Defs

/-- Iterated `l`-tuple mixed (anisotropic) Lebesgue–Riesz extended seminorm
`‖f‖_{p_1, ..., p_l} : ℝ≥0∞` of `f : (∀ k : Fin l, X k) → ε` with exponent vector
`p : Fin l → ℝ≥0∞` and coordinate measures `μ : ∀ k : Fin l, Measure (X k)`.

Integrates `0 : Fin l` innermost with exponent `p 0` and `Fin.last` outermost with exponent
`p (Fin.last _)`. -/
def eAnisotropicNorm : (l : ℕ) → {X : Fin l → Type*} → [∀ k, MeasurableSpace (X k)] →
    {ε : Type*} → [TopologicalSpace ε] → [ENorm ε] →
    ((∀ k, X k) → ε) → (Fin l → ℝ≥0∞) → (∀ k, Measure (X k)) → ℝ≥0∞
  | 0, _, _, _, _, _, f, _, _ => ‖f isEmptyElim‖ₑ
  | l + 1, _, _, _, _, _, f, p, μ =>
    MeasureTheory.eLpNorm
      (fun x_last ↦ eAnisotropicNorm l (fun x_init ↦ f (Fin.snoc x_init x_last))
        (Fin.init p) (Fin.init μ))
      (p (Fin.last l)) (μ (Fin.last l))

/-- Membership in the `l`-tuple anisotropic Lebesgue–Riesz space `L(p; X, μ)`. -/
def MemAnisotropicLp (l : ℕ) {X : Fin l → Type*} [∀ k, MeasurableSpace (X k)]
    {ε : Type*} [TopologicalSpace ε] [ENorm ε]
    (f : (∀ k, X k) → ε) (p : Fin l → ℝ≥0∞) (μ : ∀ k, Measure (X k)) : Prop :=
  AEStronglyMeasurable f (Measure.pi μ) ∧ eAnisotropicNorm l f p μ < ∞

/-- Real-valued `l`-tuple mixed (anisotropic) Lebesgue–Riesz seminorm
`(eAnisotropicNorm l f p μ).toReal`. Equals `0` if `eAnisotropicNorm l f p μ = ∞`. -/
def anisotropicNorm (l : ℕ) {X : Fin l → Type*} [∀ k, MeasurableSpace (X k)]
    {ε : Type*} [TopologicalSpace ε] [ENorm ε]
    (f : (∀ k, X k) → ε) (p : Fin l → ℝ≥0∞) (μ : ∀ k, Measure (X k)) : ℝ :=
  (eAnisotropicNorm l f p μ).toReal

/-- Coordinatewise embedding `k ↦ ENNReal.ofReal (p k)` of `p : Fin l → ℝ` into `Fin l → ℝ≥0∞`. -/
def ofRealVec {l : ℕ} (p : Fin l → ℝ) : Fin l → ℝ≥0∞ :=
  fun k ↦ ENNReal.ofReal (p k)

/-- Maximum exponent `⨆ k, p k` in `ℝ≥0∞` of `p : Fin l → ℝ≥0∞`. -/
def eMaxExp {l : ℕ} (p : Fin l → ℝ≥0∞) : ℝ≥0∞ :=
  ⨆ k, p k

/-- Maximum exponent `\overline{p} = \max_k p_k` of a non-empty tuple `p : Fin l → ℝ`. -/
def maxExp {l : ℕ} [NeZero l] (p : Fin l → ℝ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty p

@[simp, grind =]
theorem eAnisotropicNorm_zero {X : Fin 0 → Type*} [∀ k, MeasurableSpace (X k)]
    {ε : Type*} [TopologicalSpace ε] [ENorm ε]
    (f : (∀ k, X k) → ε) (p : Fin 0 → ℝ≥0∞) (μ : ∀ k, Measure (X k)) :
    eAnisotropicNorm 0 f p μ = ‖f isEmptyElim‖ₑ := rfl

theorem eAnisotropicNorm_zero_apply {X : Fin 0 → Type*} [∀ k, MeasurableSpace (X k)]
    {ε : Type*} [TopologicalSpace ε] [ENorm ε]
    (f : (∀ k, X k) → ε) (p : Fin 0 → ℝ≥0∞) (μ : ∀ k, Measure (X k)) (x₀ : ∀ k, X k) :
    eAnisotropicNorm 0 f p μ = ‖f x₀‖ₑ := by
  rw [eAnisotropicNorm_zero, Subsingleton.elim isEmptyElim x₀]

@[simp, grind =]
theorem eAnisotropicNorm_succ (l : ℕ) {X : Fin (l + 1) → Type*} [∀ k, MeasurableSpace (X k)]
    {ε : Type*} [TopologicalSpace ε] [ENorm ε]
    (f : (∀ k, X k) → ε) (p : Fin (l + 1) → ℝ≥0∞) (μ : ∀ k, Measure (X k)) :
    eAnisotropicNorm (l + 1) f p μ =
      MeasureTheory.eLpNorm
        (fun x_last ↦ eAnisotropicNorm l (fun x_init ↦ f (Fin.snoc x_init x_last))
          (Fin.init p) (Fin.init μ))
        (p (Fin.last l)) (μ (Fin.last l)) := rfl

theorem anisotropicNorm_def (l : ℕ) {X : Fin l → Type*} [∀ k, MeasurableSpace (X k)]
    {ε : Type*} [TopologicalSpace ε] [ENorm ε]
    (f : (∀ k, X k) → ε) (p : Fin l → ℝ≥0∞) (μ : ∀ k, Measure (X k)) :
    anisotropicNorm l f p μ = (eAnisotropicNorm l f p μ).toReal := rfl

theorem memAnisotropicLp_def (l : ℕ) {X : Fin l → Type*} [∀ k, MeasurableSpace (X k)]
    {ε : Type*} [TopologicalSpace ε] [ENorm ε]
    (f : (∀ k, X k) → ε) (p : Fin l → ℝ≥0∞) (μ : ∀ k, Measure (X k)) :
    MemAnisotropicLp l f p μ ↔
      AEStronglyMeasurable f (Measure.pi μ) ∧ eAnisotropicNorm l f p μ < ∞ := Iff.rfl

@[simp, grind =]
theorem memAnisotropicLp_iff {l : ℕ} {X : Fin l → Type*} [∀ k, MeasurableSpace (X k)]
    {ε : Type*} [TopologicalSpace ε] [ENorm ε]
    {f : (∀ k, X k) → ε} {p : Fin l → ℝ≥0∞} {μ : ∀ k, Measure (X k)} :
    MemAnisotropicLp l f p μ ↔
      AEStronglyMeasurable f (Measure.pi μ) ∧ eAnisotropicNorm l f p μ < ∞ := Iff.rfl

theorem MemAnisotropicLp.aestronglyMeasurable {l : ℕ} {X : Fin l → Type*}
    [∀ k, MeasurableSpace (X k)] {ε : Type*} [TopologicalSpace ε] [ENorm ε]
    {f : (∀ k, X k) → ε} {p : Fin l → ℝ≥0∞}
    {μ : ∀ k, Measure (X k)} (hf : MemAnisotropicLp l f p μ) :
    AEStronglyMeasurable f (Measure.pi μ) := hf.1

theorem MemAnisotropicLp.eAnisotropicNorm_lt_top {l : ℕ} {X : Fin l → Type*}
    [∀ k, MeasurableSpace (X k)] {ε : Type*} [TopologicalSpace ε] [ENorm ε]
    {f : (∀ k, X k) → ε} {p : Fin l → ℝ≥0∞}
    {μ : ∀ k, Measure (X k)} (hf : MemAnisotropicLp l f p μ) :
    eAnisotropicNorm l f p μ < ∞ := hf.2

theorem MemAnisotropicLp.eAnisotropicNorm_ne_top {l : ℕ} {X : Fin l → Type*}
    [∀ k, MeasurableSpace (X k)] {ε : Type*} [TopologicalSpace ε] [ENorm ε]
    {f : (∀ k, X k) → ε} {p : Fin l → ℝ≥0∞}
    {μ : ∀ k, Measure (X k)} (hf : MemAnisotropicLp l f p μ) :
    eAnisotropicNorm l f p μ ≠ ∞ := hf.2.ne

theorem ofReal_anisotropicNorm {l : ℕ} {X : Fin l → Type*} [∀ k, MeasurableSpace (X k)]
    {ε : Type*} [TopologicalSpace ε] [ENorm ε]
    {f : (∀ k, X k) → ε} {p : Fin l → ℝ≥0∞} {μ : ∀ k, Measure (X k)}
    (hf : MemAnisotropicLp l f p μ) :
    ENNReal.ofReal (anisotropicNorm l f p μ) = eAnisotropicNorm l f p μ :=
  ENNReal.ofReal_toReal hf.eAnisotropicNorm_ne_top

@[simp]
theorem anisotropicNorm_nonneg (l : ℕ) {X : Fin l → Type*} [∀ k, MeasurableSpace (X k)]
    {ε : Type*} [TopologicalSpace ε] [ENorm ε]
    (f : (∀ k, X k) → ε) (p : Fin l → ℝ≥0∞) (μ : ∀ k, Measure (X k)) :
    0 ≤ anisotropicNorm l f p μ :=
  ENNReal.toReal_nonneg

theorem ofRealVec_def {l : ℕ} (p : Fin l → ℝ) :
    ofRealVec p = fun k ↦ ENNReal.ofReal (p k) := rfl

@[simp, grind =]
theorem ofRealVec_apply {l : ℕ} (p : Fin l → ℝ) (k : Fin l) :
    ofRealVec p k = ENNReal.ofReal (p k) := rfl

@[simp]
theorem init_ofRealVec {l : ℕ} (p : Fin (l + 1) → ℝ) :
    Fin.init (ofRealVec p) = ofRealVec (Fin.init p) := rfl

@[simp]
theorem tail_ofRealVec {l : ℕ} (p : Fin (l + 1) → ℝ) :
    Fin.tail (ofRealVec p) = ofRealVec (Fin.tail p) := rfl

@[simp]
theorem ofRealVec_const {l : ℕ} (q : ℝ) :
    ofRealVec (fun _ : Fin l ↦ q) = fun _ ↦ ENNReal.ofReal q := rfl

theorem one_le_ofRealVec {l : ℕ} {p : Fin l → ℝ} (hp : ∀ k, 1 ≤ p k) (k : Fin l) :
    1 ≤ ofRealVec p k := by
  simpa using ENNReal.ofReal_le_ofReal (hp k)

theorem ofRealVec_ne_zero {l : ℕ} {p : Fin l → ℝ} (hp : ∀ k, 0 < p k) (k : Fin l) :
    ofRealVec p k ≠ 0 :=
  (ENNReal.ofReal_pos.mpr (hp k)).ne'

theorem ofRealVec_ne_top {l : ℕ} (p : Fin l → ℝ) (k : Fin l) :
    ofRealVec p k ≠ ∞ :=
  ENNReal.ofReal_ne_top

theorem eMaxExp_def {l : ℕ} (p : Fin l → ℝ≥0∞) : eMaxExp p = ⨆ k, p k := rfl

@[simp, grind =]
theorem eMaxExp_le_iff {l : ℕ} {p : Fin l → ℝ≥0∞} {r : ℝ≥0∞} :
    eMaxExp p ≤ r ↔ ∀ k, p k ≤ r :=
  iSup_le_iff

theorem le_eMaxExp {l : ℕ} (p : Fin l → ℝ≥0∞) (k : Fin l) :
    p k ≤ eMaxExp p :=
  le_iSup p k

theorem maxExp_def {l : ℕ} [NeZero l] (p : Fin l → ℝ) :
    maxExp p = Finset.univ.sup' Finset.univ_nonempty p := rfl

@[simp, grind =]
theorem maxExp_le_iff {l : ℕ} [NeZero l] {p : Fin l → ℝ} {r : ℝ} :
    maxExp p ≤ r ↔ ∀ k, p k ≤ r := by
  simp [maxExp]

theorem le_maxExp {l : ℕ} [NeZero l] (p : Fin l → ℝ) (k : Fin l) :
    p k ≤ maxExp p :=
  Finset.le_sup' p (Finset.mem_univ k)

theorem one_le_maxExp {l : ℕ} [NeZero l] {p : Fin l → ℝ} (hp : ∀ k, 1 ≤ p k) :
    1 ≤ maxExp p :=
  (hp 0).trans (le_maxExp p 0)

theorem ofReal_maxExp {l : ℕ} [NeZero l] (p : Fin l → ℝ) :
    ENNReal.ofReal (maxExp p) = eMaxExp (ofRealVec p) := by
  obtain ⟨k₀, -, hk₀⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty p
  refine le_antisymm ?_ (eMaxExp_le_iff.mpr fun k ↦ ENNReal.ofReal_le_ofReal (le_maxExp p k))
  rw [maxExp_def, hk₀]
  exact le_eMaxExp (ofRealVec p) k₀

end Defs

/-! ### 3. Product-Measure Splitting, Section Measurability, and Congruence -/

section MeasurabilityAndCongruence

/-- Restricted `MeasurableSpace` instance on the initial `l` coordinates `Fin.init X`. -/
scoped instance instMeasurableSpaceInit {l : ℕ} {X : Fin (l + 1) → Type*}
    [hX : ∀ k, MeasurableSpace (X k)] (k : Fin l) : MeasurableSpace (Fin.init X k) :=
  hX k.castSucc

/-- Restricted `SigmaFinite` instance on `Fin.init μ`. -/
scoped instance instSigmaFiniteInit {l : ℕ} {X : Fin (l + 1) → Type*}
    [∀ k, MeasurableSpace (X k)] (μ : ∀ k, Measure (X k)) [hμ : ∀ k, SigmaFinite (μ k)]
    (k : Fin l) : SigmaFinite (Fin.init μ k) :=
  hμ k.castSucc

/-- Restricted `SFinite` instance on `Fin.init μ`. -/
scoped instance instSFiniteInit {l : ℕ} {X : Fin (l + 1) → Type*}
    [∀ k, MeasurableSpace (X k)] (μ : ∀ k, Measure (X k)) [hμ : ∀ k, SFinite (μ k)]
    (k : Fin l) : SFinite (Fin.init μ k) :=
  hμ k.castSucc

/-- Restricted `SigmaFinite` instance on `Fin.tail μ`. -/
scoped instance instSigmaFiniteTail {l : ℕ} {X : Fin (l + 1) → Type*}
    [∀ k, MeasurableSpace (X k)] (μ : ∀ k, Measure (X k)) [hμ : ∀ k, SigmaFinite (μ k)]
    (k : Fin l) : SigmaFinite (Fin.tail μ k) :=
  hμ k.succ

/-- Measurable equivalence splitting the last coordinate `Fin.last l` from the initial `l`
coordinates via `Fin.snoc` and `(Fin.init, · (Fin.last l))`. -/
def measurableEquivSnoc {l : ℕ} (X : Fin (l + 1) → Type*) [∀ k, MeasurableSpace (X k)] :
    ((∀ k : Fin l, X k.castSucc) × X (Fin.last l)) ≃ᵐ (∀ k : Fin (l + 1), X k) where
  toFun z := Fin.snoc z.1 z.2
  invFun x := (Fin.init x, x (Fin.last l))
  left_inv z := Prod.ext (Fin.init_snoc z.2 z.1) (Fin.snoc_last z.2 z.1)
  right_inv x := Fin.snoc_init_self x
  measurable_toFun := by
    change Measurable fun z : (∀ k : Fin l, X k.castSucc) × X (Fin.last l) ↦ Fin.snoc z.1 z.2
    refine measurable_pi_iff.2 fun j ↦ ?_
    cases j using Fin.lastCases with
    | last =>
      change Measurable fun z : (∀ k : Fin l, X k.castSucc) × X (Fin.last l) ↦
        Fin.snoc z.1 z.2 (Fin.last l)
      simp only [Fin.snoc_last]
      exact measurable_snd
    | cast i =>
      change Measurable fun z : (∀ k : Fin l, X k.castSucc) × X (Fin.last l) ↦
        Fin.snoc z.1 z.2 i.castSucc
      simp only [Fin.snoc_castSucc]
      exact (measurable_pi_apply i).comp measurable_fst
  measurable_invFun :=
    (measurable_pi_iff.2 fun i ↦ measurable_pi_apply i.castSucc).prodMk
      (measurable_pi_apply (Fin.last l))

theorem measurePreserving_snoc {l : ℕ} {X : Fin (l + 1) → Type*}
    [∀ k, MeasurableSpace (X k)] (μ : ∀ k, Measure (X k)) [∀ k, SigmaFinite (μ k)] :
    MeasurePreserving (measurableEquivSnoc X)
      ((Measure.pi (Fin.init μ)).prod (μ (Fin.last l))) (Measure.pi μ) := by
  refine ⟨(measurableEquivSnoc X).measurable, (Measure.pi_eq fun s _ ↦ ?_).symm⟩
  rw [(measurableEquivSnoc X).map_apply, Fin.prod_univ_castSucc]
  have hpi : ∏ i : Fin l, μ i.castSucc (s i.castSucc) =
      Measure.pi (Fin.init μ) (Set.univ.pi (Fin.init s)) :=
    (Measure.pi_pi (Fin.init μ) (Fin.init s)).symm
  rw [hpi, ← Measure.prod_prod]
  congr 1
  ext ⟨x_init, x_last⟩
  simp [measurableEquivSnoc, Set.mem_pi, Fin.forall_iff_castSucc, Fin.init, and_comm]

/-- Helper turning an `ae` statement under `Measure.dirac isEmptyElim` over a `Fin 0` Pi-type
into pointwise evaluation at `isEmptyElim` (no `[MeasurableSingletonClass]` needed). -/
theorem ae_dirac_pi_zero_iff {X : Fin 0 → Type*} [∀ k, MeasurableSpace (X k)]
    {P : (∀ k, X k) → Prop} :
    (∀ᵐ x ∂Measure.dirac (isEmptyElim : ∀ k, X k), P x) ↔ P isEmptyElim := by
  have hs : MeasurableSet {x : ∀ k, X k | P x} := by
    by_cases hP : P isEmptyElim
    · convert MeasurableSet.univ using 1
      ext x; simpa [Subsingleton.elim x isEmptyElim] using hP
    · convert MeasurableSet.empty using 1
      ext x; simpa [Subsingleton.elim x isEmptyElim] using hP
  exact ae_dirac_iff hs

/-- The extended anisotropic seminorm depends only on `‖f x‖ₑ`. -/
@[simp]
theorem eAnisotropicNorm_enorm (l : ℕ) {X : Fin l → Type*} [∀ k, MeasurableSpace (X k)]
    {ε : Type*} [TopologicalSpace ε] [ENorm ε]
    (f : (∀ k, X k) → ε) (p : Fin l → ℝ≥0∞) (μ : ∀ k, Measure (X k)) :
    eAnisotropicNorm l (fun x ↦ ‖f x‖ₑ) p μ = eAnisotropicNorm l f p μ := by
  induction l with
  | zero => simp
  | succ l ih =>
    simp only [eAnisotropicNorm_succ]
    congr 1; ext x_last
    exact ih (fun x_init ↦ f (Fin.snoc x_init x_last)) (Fin.init p) (Fin.init μ)

private theorem measurable_eAnisotropicNorm_prod_left_max.{u₁, u₂} :
    ∀ (l : ℕ) {X : Fin l → Type u₁} [∀ k, MeasurableSpace (X k)]
      {Z : Type (max u₁ u₂)} [MeasurableSpace Z]
      {g : (∀ k, X k) × Z → ℝ≥0∞}, Measurable g →
      ∀ (p : Fin l → ℝ≥0∞) (μ : ∀ k, Measure (X k)) [∀ k, SFinite (μ k)],
      Measurable fun z ↦ eAnisotropicNorm l (fun x ↦ g (x, z)) p μ
  | 0, _, _, _, _, g, hg, p, μ, _ => by
    simp only [eAnisotropicNorm_zero, eNorm_eq_self]
    exact hg.comp (measurable_const.prodMk measurable_id)
  | l + 1, X, _, Z, _, g, hg, p, μ, _ => by
    simp only [eAnisotropicNorm_succ]
    let g' : (∀ k : Fin l, X k.castSucc) × (Z × X (Fin.last l)) → ℝ≥0∞ :=
      fun w ↦ g (Fin.snoc w.1 w.2.2, w.2.1)
    have hg' : Measurable g' :=
      hg.comp (((measurableEquivSnoc X).measurable.comp
        (measurable_fst.prodMk (measurable_snd.comp measurable_snd))).prodMk
        (measurable_fst.comp measurable_snd))
    have h_inner : Measurable fun u : Z × X (Fin.last l) ↦
        eAnisotropicNorm l (fun x_init ↦ g (Fin.snoc x_init u.2, u.1))
          (Fin.init p) (Fin.init μ) :=
      measurable_eAnisotropicNorm_prod_left_max l hg' (Fin.init p) (Fin.init μ)
    exact h_inner.eLpNorm_prod_right

/-- Joint-to-section measurability of `eAnisotropicNorm` for measurable `ℝ≥0∞`-valued integrands
and s-finite coordinate measures (including `p k = 0` or `∞`). -/
theorem measurable_eAnisotropicNorm_prod_left.{u₁, u₂} (l : ℕ) {X : Fin l → Type u₁}
    [∀ k, MeasurableSpace (X k)] {Z : Type u₂} [MeasurableSpace Z]
    {g : (∀ k, X k) × Z → ℝ≥0∞} (hg : Measurable g)
    (p : Fin l → ℝ≥0∞) (μ : ∀ k, Measure (X k)) [∀ k, SFinite (μ k)] :
    Measurable fun z ↦ eAnisotropicNorm l (fun x ↦ g (x, z)) p μ := by
  let g_lift : (∀ k, X k) × ULift.{u₁, u₂} Z → ℝ≥0∞ := fun w ↦ g (w.1, w.2.down)
  have hg_lift : Measurable g_lift :=
    hg.comp (measurable_fst.prodMk (measurable_down.comp measurable_snd))
  have hm := measurable_eAnisotropicNorm_prod_left_max.{u₁, u₂} l hg_lift p μ
  exact hm.comp measurable_up

/-- Almost-everywhere congruence of `eAnisotropicNorm` on `Measure.pi μ`. -/
theorem eAnisotropicNorm_congr_ae (l : ℕ) {X : Fin l → Type*} [∀ k, MeasurableSpace (X k)]
    {ε : Type*} [TopologicalSpace ε] [ENorm ε]
    {μ : ∀ k, Measure (X k)} [∀ k, SigmaFinite (μ k)] {f₁ f₂ : (∀ k, X k) → ε}
    (h : f₁ =ᵐ[Measure.pi μ] f₂) (p : Fin l → ℝ≥0∞) :
    eAnisotropicNorm l f₁ p μ = eAnisotropicNorm l f₂ p μ := by
  induction l with
  | zero =>
    rw [Measure.pi_of_empty μ isEmptyElim] at h
    have hpt : f₁ isEmptyElim = f₂ isEmptyElim := ae_dirac_pi_zero_iff.mp h
    simp [hpt]
  | succ l ih =>
    simp only [eAnisotropicNorm_succ]
    have hprod := (measurePreserving_snoc μ).quasiMeasurePreserving.ae_eq_comp h
    have hswap := Measure.measurePreserving_swap.quasiMeasurePreserving.ae_eq_comp hprod
    refine eLpNorm_congr_ae ?_
    filter_upwards [Measure.ae_ae_of_ae_prod hswap] with x_last hx
    exact ih hx (Fin.init p)

theorem anisotropicNorm_congr_ae (l : ℕ) {X : Fin l → Type*} [∀ k, MeasurableSpace (X k)]
    {ε : Type*} [TopologicalSpace ε] [ENorm ε]
    {μ : ∀ k, Measure (X k)} [∀ k, SigmaFinite (μ k)] {f₁ f₂ : (∀ k, X k) → ε}
    (h : f₁ =ᵐ[Measure.pi μ] f₂) (p : Fin l → ℝ≥0∞) :
    anisotropicNorm l f₁ p μ = anisotropicNorm l f₂ p μ := by
  simp only [anisotropicNorm_def, eAnisotropicNorm_congr_ae l h p]

theorem memAnisotropicLp_congr_ae (l : ℕ) {X : Fin l → Type*} [∀ k, MeasurableSpace (X k)]
    {ε : Type*} [TopologicalSpace ε] [ENorm ε]
    {μ : ∀ k, Measure (X k)} [∀ k, SigmaFinite (μ k)] {f₁ f₂ : (∀ k, X k) → ε}
    (h : f₁ =ᵐ[Measure.pi μ] f₂) (p : Fin l → ℝ≥0∞) :
    MemAnisotropicLp l f₁ p μ ↔ MemAnisotropicLp l f₂ p μ := by
  simp only [memAnisotropicLp_iff, aestronglyMeasurable_congr h, eAnisotropicNorm_congr_ae l h p]

/-- Section `eAnisotropicNorm` measurability on `(Measure.pi μ).prod ν`. -/
theorem aestronglyMeasurable_eAnisotropicNorm_prod_left (l : ℕ) {X : Fin l → Type*}
    [∀ k, MeasurableSpace (X k)] {Z ε : Type*} [MeasurableSpace Z]
    [TopologicalSpace ε] [ContinuousENorm ε]
    {μ : ∀ k, Measure (X k)} [∀ k, SigmaFinite (μ k)] {ν : Measure Z} [SFinite ν]
    {φ : (∀ k, X k) × Z → ε} (hφ : AEStronglyMeasurable φ ((Measure.pi μ).prod ν))
    (p : Fin l → ℝ≥0∞) :
    AEStronglyMeasurable (fun z ↦ eAnisotropicNorm l (fun x ↦ φ (x, z)) p μ) ν := by
  have hg := hφ.eNorm
  refine (measurable_eAnisotropicNorm_prod_left l hg.measurable_mk p μ).aestronglyMeasurable.congr
    ?_
  have hswap := Measure.measurePreserving_swap.quasiMeasurePreserving.ae_eq_comp hg.ae_eq_mk
  filter_upwards [Measure.ae_ae_of_ae_prod hswap] with z hz
  rw [← eAnisotropicNorm_enorm l (fun x ↦ φ (x, z)) p μ]
  exact (eAnisotropicNorm_congr_ae l hz p).symm

/-- Section `eAnisotropicNorm` measurability on `ν.prod (Measure.pi μ)`. -/
theorem aestronglyMeasurable_eAnisotropicNorm_prod_right (l : ℕ) {X : Fin l → Type*}
    [∀ k, MeasurableSpace (X k)] {Z ε : Type*} [MeasurableSpace Z]
    [TopologicalSpace ε] [ContinuousENorm ε]
    {μ : ∀ k, Measure (X k)} [∀ k, SigmaFinite (μ k)] {ν : Measure Z} [SFinite ν]
    {ψ : Z × (∀ k, X k) → ε} (hψ : AEStronglyMeasurable ψ (ν.prod (Measure.pi μ)))
    (p : Fin l → ℝ≥0∞) :
    AEStronglyMeasurable (fun z ↦ eAnisotropicNorm l (fun x ↦ ψ (z, x)) p μ) ν :=
  aestronglyMeasurable_eAnisotropicNorm_prod_left l hψ.prod_swap p

/-- Real-valued section `anisotropicNorm` measurability on `(Measure.pi μ).prod ν`. -/
theorem aestronglyMeasurable_anisotropicNorm_prod_left (l : ℕ) {X : Fin l → Type*}
    [∀ k, MeasurableSpace (X k)] {Z ε : Type*} [MeasurableSpace Z]
    [TopologicalSpace ε] [ContinuousENorm ε]
    {μ : ∀ k, Measure (X k)} [∀ k, SigmaFinite (μ k)] {ν : Measure Z} [SFinite ν]
    {φ : (∀ k, X k) × Z → ε} (hφ : AEStronglyMeasurable φ ((Measure.pi μ).prod ν))
    (p : Fin l → ℝ≥0∞) :
    AEStronglyMeasurable (fun z ↦ anisotropicNorm l (fun x ↦ φ (x, z)) p μ) ν :=
  (ENNReal.measurable_toReal.comp_aemeasurable
    (aestronglyMeasurable_eAnisotropicNorm_prod_left l hφ p).aemeasurable).aestronglyMeasurable

/-- Real-valued section `anisotropicNorm` measurability on `ν.prod (Measure.pi μ)`. -/
theorem aestronglyMeasurable_anisotropicNorm_prod_right (l : ℕ) {X : Fin l → Type*}
    [∀ k, MeasurableSpace (X k)] {Z ε : Type*} [MeasurableSpace Z]
    [TopologicalSpace ε] [ContinuousENorm ε]
    {μ : ∀ k, Measure (X k)} [∀ k, SigmaFinite (μ k)] {ν : Measure Z} [SFinite ν]
    {ψ : Z × (∀ k, X k) → ε} (hψ : AEStronglyMeasurable ψ (ν.prod (Measure.pi μ)))
    (p : Fin l → ℝ≥0∞) :
    AEStronglyMeasurable (fun z ↦ anisotropicNorm l (fun x ↦ ψ (z, x)) p μ) ν :=
  aestronglyMeasurable_anisotropicNorm_prod_left l hψ.prod_swap p

theorem aestronglyMeasurable_eAnisotropicNorm_snoc {l : ℕ} {X : Fin (l + 1) → Type*}
    [∀ k, MeasurableSpace (X k)] {ε : Type*} [TopologicalSpace ε] [ContinuousENorm ε]
    {μ : ∀ k, Measure (X k)} [∀ k, SigmaFinite (μ k)]
    {f : (∀ k, X k) → ε} (hf : AEStronglyMeasurable f (Measure.pi μ))
    (p : Fin l → ℝ≥0∞) :
    AEStronglyMeasurable
      (fun x_last ↦ eAnisotropicNorm l (fun x_init ↦ f (Fin.snoc x_init x_last))
        p (Fin.init μ))
      (μ (Fin.last l)) :=
  aestronglyMeasurable_eAnisotropicNorm_prod_left l
    (hf.comp_measurePreserving (measurePreserving_snoc μ)) p

private theorem ae_lt_top_of_eAnisotropicNorm_lt_top_measurable (l : ℕ) {X : Fin l → Type*}
    [∀ k, MeasurableSpace (X k)] {μ : ∀ k, Measure (X k)} [∀ k, SigmaFinite (μ k)]
    {g : (∀ k, X k) → ℝ≥0∞} (hg : Measurable g)
    {p : Fin l → ℝ≥0∞} (hp0 : ∀ k, p k ≠ 0) (hfin : eAnisotropicNorm l g p μ < ∞) :
    ∀ᵐ x ∂Measure.pi μ, g x < ∞ := by
  induction l with
  | zero =>
    rw [Measure.pi_of_empty μ isEmptyElim]
    exact ae_dirac_pi_zero_iff.mpr (by simpa using hfin)
  | succ l ih =>
    rw [eAnisotropicNorm_succ] at hfin
    have h_last := TauCeti.ae_lt_top_of_eLpNorm_ne_top (hp0 (Fin.last l)) hfin.ne
    have h_swap_set : MeasurableSet {w : X (Fin.last l) × (∀ k : Fin l, X k.castSucc) |
        g (Fin.snoc w.2 w.1) < ∞} :=
      (measurableSet_lt (hg.comp (measurableEquivSnoc X).measurable) measurable_const).preimage
        measurable_swap
    have h_prod_swap : ∀ᵐ w ∂(μ (Fin.last l)).prod (Measure.pi (Fin.init μ)),
        g (Fin.snoc w.2 w.1) < ∞ := by
      refine (Measure.ae_prod_iff_ae_ae h_swap_set).2 ?_
      filter_upwards [h_last] with x_last hx_last
      exact ih (hg.comp ((measurableEquivSnoc X).measurable.comp
        (measurable_id.prodMk measurable_const))) (fun k ↦ hp0 k.castSucc) hx_last
    have h_prod : ∀ᵐ w ∂(Measure.pi (Fin.init μ)).prod (μ (Fin.last l)),
        g (measurableEquivSnoc X w) < ∞ :=
      Measure.measurePreserving_swap.quasiMeasurePreserving.ae h_prod_swap
    exact ((measurePreserving_snoc μ).symm.quasiMeasurePreserving.ae h_prod).mono fun x hx ↦ by
      simpa only [(measurableEquivSnoc X).apply_symm_apply] using hx

/-- An a.e. measurable `ℝ≥0∞`-valued function with finite `eAnisotropicNorm` for `∀ k, p k ≠ 0`
is almost everywhere finite on `Measure.pi μ`. -/
theorem ae_lt_top_of_eAnisotropicNorm_lt_top (l : ℕ) {X : Fin l → Type*}
    [∀ k, MeasurableSpace (X k)] {μ : ∀ k, Measure (X k)} [∀ k, SigmaFinite (μ k)]
    {f : (∀ k, X k) → ℝ≥0∞} (hf : AEMeasurable f (Measure.pi μ))
    {p : Fin l → ℝ≥0∞} (hp0 : ∀ k, p k ≠ 0) (hfin : eAnisotropicNorm l f p μ < ∞) :
    ∀ᵐ x ∂Measure.pi μ, f x < ∞ := by
  have hfg : f =ᵐ[Measure.pi μ] hf.mk f := hf.ae_eq_mk
  rw [eAnisotropicNorm_congr_ae l hfg p] at hfin
  filter_upwards [hfg,
    ae_lt_top_of_eAnisotropicNorm_lt_top_measurable l hf.measurable_mk hp0 hfin] with x hx hlt
  exact hx.symm ▸ hlt

end MeasurabilityAndCongruence

/-! ### 4. Integral Formula, Special Dimensions, Head-Peeling, and Isotropic Case -/

section Structure

/-- Nested power-ratio Lebesgue integral appearing inside the `(1 / p_l)`-power formula for
`eAnisotropicNorm (m + 1) f p μ`. -/
def eAnisotropicLIntegral : (m : ℕ) → {X : Fin (m + 1) → Type*} → [∀ k, MeasurableSpace (X k)] →
    {ε : Type*} → [TopologicalSpace ε] → [ENorm ε] →
    ((∀ k, X k) → ε) → (Fin (m + 1) → ℝ≥0∞) → (∀ k, Measure (X k)) → ℝ≥0∞
  | 0, _, _, _, _, _, f, p, μ =>
    ∫⁻ x₀, ‖f (Fin.snoc isEmptyElim x₀)‖ₑ ^ (p 0).toReal ∂μ 0
  | m + 1, _, _, _, _, _, f, p, μ =>
    ∫⁻ x_last,
      eAnisotropicLIntegral m (fun x_init ↦ f (Fin.snoc x_init x_last))
        (Fin.init p) (Fin.init μ) ^
        ((p (Fin.last (m + 1))).toReal / (p (Fin.last m).castSucc).toReal)
      ∂μ (Fin.last (m + 1))

/-- Recursive outer-integral representation of `eAnisotropicNorm (l + 1)` for
`0 < p (Fin.last l) < ∞`. -/
theorem eAnisotropicNorm_succ_eq_lintegral_rpow (l : ℕ) {X : Fin (l + 1) → Type*}
    [∀ k, MeasurableSpace (X k)] {ε : Type*} [TopologicalSpace ε] [ContinuousENorm ε]
    {μ : ∀ k, Measure (X k)} [∀ k, SigmaFinite (μ k)]
    {f : (∀ k, X k) → ε} (hf : AEStronglyMeasurable f (Measure.pi μ))
    {p : Fin (l + 1) → ℝ≥0∞} (hp0 : p (Fin.last l) ≠ 0) (hptop : p (Fin.last l) ≠ ∞) :
    eAnisotropicNorm (l + 1) f p μ =
      (∫⁻ x_last, eAnisotropicNorm l (fun x_init ↦ f (Fin.snoc x_init x_last))
        (Fin.init p) (Fin.init μ) ^ (p (Fin.last l)).toReal ∂μ (Fin.last l)) ^
        (1 / (p (Fin.last l)).toReal) := by
  rw [eAnisotropicNorm_succ, eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hptop
    (aestronglyMeasurable_eAnisotropicNorm_snoc hf (Fin.init p))]
  simp only [eNorm_eq_self]

/-- Explicit nested ratio-of-exponents integral identity for `eAnisotropicNorm (m + 1)` when
`0 < p k < ∞` for all `k`. -/
theorem eAnisotropicNorm_eq_eAnisotropicLIntegral_rpow (m : ℕ) {X : Fin (m + 1) → Type*}
    [∀ k, MeasurableSpace (X k)] {ε : Type*} [TopologicalSpace ε] [ContinuousENorm ε]
    {μ : ∀ k, Measure (X k)} [∀ k, SigmaFinite (μ k)]
    {f : (∀ k, X k) → ε} (hf : AEStronglyMeasurable f (Measure.pi μ))
    {p : Fin (m + 1) → ℝ≥0∞} (hp0 : ∀ k, p k ≠ 0) (hptop : ∀ k, p k ≠ ∞) :
    eAnisotropicNorm (m + 1) f p μ =
      eAnisotropicLIntegral m f p μ ^ (1 / (p (Fin.last m)).toReal) := by
  induction m with
  | zero =>
    rw [eAnisotropicNorm_succ_eq_lintegral_rpow 0 hf (hp0 0) (hptop 0), eAnisotropicLIntegral]
    rfl
  | succ m ih =>
    rw [eAnisotropicNorm_succ_eq_lintegral_rpow (m + 1) hf
      (hp0 (Fin.last (m + 1))) (hptop (Fin.last (m + 1))), eAnisotropicLIntegral]
    congr 1
    have h_ae := (hf.comp_measurePreserving (measurePreserving_snoc μ)).prodMk_right
    refine lintegral_congr_ae ?_
    filter_upwards [h_ae] with x_last hx_last
    have hx_last' : AEStronglyMeasurable (fun x_init ↦ f (Fin.snoc x_init x_last))
        (Measure.pi (Fin.init μ)) := hx_last
    have h_ih := ih (p := Fin.init p) hx_last'
      (fun k ↦ hp0 k.castSucc) (fun k ↦ hptop k.castSucc)
    change eAnisotropicNorm (m + 1) (fun x_init ↦ f (Fin.snoc x_init x_last))
        (Fin.init p) (Fin.init μ) ^ (p (Fin.last (m + 1))).toReal = _
    rw [h_ih, ← ENNReal.rpow_mul, Fin.init, one_div_mul_eq_div]

/-- At `l = 1`, `eAnisotropicNorm 1 f p μ` coincides with the classical `eLpNorm` on `(X 0, μ 0)`.
-/
theorem eAnisotropicNorm_one {X : Fin 1 → Type*} [∀ k, MeasurableSpace (X k)]
    {ε : Type*} [TopologicalSpace ε] [ContinuousENorm ε]
    {μ : ∀ k, Measure (X k)} {f : (∀ k, X k) → ε}
    (hf : AEStronglyMeasurable f (Measure.pi μ)) (p : Fin 1 → ℝ≥0∞) :
    eAnisotropicNorm 1 f p μ =
      eLpNorm (fun x₀ : X 0 ↦ f ((MeasurableEquiv.piUnique X).symm x₀)) (p 0) (μ 0) := by
  rw [eAnisotropicNorm_succ]
  have h_eq : (fun x₀ : X 0 ↦ ‖f (Fin.snoc isEmptyElim x₀)‖ₑ) =
      fun x₀ : X 0 ↦ ‖f ((MeasurableEquiv.piUnique X).symm x₀)‖ₑ := by
    funext x₀; congr 2
  have hf₀ : AEStronglyMeasurable (fun x₀ : X 0 ↦ f ((MeasurableEquiv.piUnique X).symm x₀))
      (μ 0) :=
    hf.comp_measurePreserving (measurePreserving_piUnique μ).symm
  simp only [eAnisotropicNorm_zero, Fin.last_zero]
  change eLpNorm (fun x₀ : X 0 ↦ ‖f (Fin.snoc isEmptyElim x₀)‖ₑ) (p 0) (μ 0) = _
  rw [h_eq]
  exact eLpNorm_eNorm _ hf₀

/-- At `l = 1`, `eAnisotropicNorm 1 f p μ` equals `eLpNorm f (p 0) (Measure.pi μ)`. -/
theorem eAnisotropicNorm_one_eq_eLpNorm_pi {X : Fin 1 → Type*} [∀ k, MeasurableSpace (X k)]
    {ε : Type*} [TopologicalSpace ε] [ContinuousENorm ε]
    {μ : ∀ k, Measure (X k)} {f : (∀ k, X k) → ε}
    (hf : AEStronglyMeasurable f (Measure.pi μ)) (p : Fin 1 → ℝ≥0∞) :
    eAnisotropicNorm 1 f p μ = eLpNorm f (p 0) (Measure.pi μ) := by
  rw [eAnisotropicNorm_one hf p]
  exact eLpNorm_comp_measurePreserving hf (measurePreserving_piUnique μ).symm

/-- Classical `1`-dimensional `L_p` identification for `g : α → ε` lifted to `Fin 1 → α`. -/
theorem eAnisotropicNorm_one_const {α ε : Type*} [MeasurableSpace α]
    [TopologicalSpace ε] [ContinuousENorm ε] {ν : Measure α} {g : α → ε}
    (hg : AEStronglyMeasurable g ν) (q : ℝ≥0∞) :
    eAnisotropicNorm 1 (fun x : Fin 1 → α ↦ g (x 0)) (fun _ ↦ q) (fun _ ↦ ν) =
      eLpNorm g q ν := by
  have hf : AEStronglyMeasurable (fun x : Fin 1 → α ↦ g (x 0)) (Measure.pi fun _ ↦ ν) :=
    hg.comp_measurePreserving (measurePreserving_funUnique ν (Fin 1))
  rw [eAnisotropicNorm_one hf]
  rfl

/-- Classical `1`-dimensional real `L_p` integral formula `(∫ |g|^q dν)^{1/q}` for `0 < q < ∞`. -/
theorem anisotropicNorm_one_const_eq_rpow_integral {α : Type*} [MeasurableSpace α]
    {ν : Measure α} {g : α → ℝ} (hg : AEStronglyMeasurable g ν) {q : ℝ} (hq : 0 < q) :
    anisotropicNorm 1 (fun x : Fin 1 → α ↦ g (x 0)) (ofRealVec fun _ ↦ q) (fun _ ↦ ν) =
      (∫ x, |g x| ^ q ∂ν) ^ (1 / q) := by
  rw [anisotropicNorm_def, ofRealVec_const, eAnisotropicNorm_one_const hg]
  have hq0 : ENNReal.ofReal q ≠ 0 := (ENNReal.ofReal_pos.mpr hq).ne'
  simpa [lpNorm, ENNReal.toReal_ofReal hq.le, Real.norm_eq_abs] using
    lpNorm_eq_integral_norm_rpow_toReal hq0 ENNReal.ofReal_ne_top hg

/-- At `l = 2`, `eAnisotropicNorm 2 f p μ` coincides with `MeasureTheory.eMixedLpNorm` along
`MeasurableEquiv.piFinTwo X`. -/
theorem eAnisotropicNorm_two {X : Fin 2 → Type*} [∀ k, MeasurableSpace (X k)]
    {ε : Type*} [TopologicalSpace ε] [ContinuousENorm ε]
    {μ : ∀ k, Measure (X k)} [∀ k, SigmaFinite (μ k)]
    {f : (∀ k, X k) → ε} (hf : AEStronglyMeasurable f (Measure.pi μ)) (p : Fin 2 → ℝ≥0∞) :
    eAnisotropicNorm 2 f p μ =
      MeasureTheory.eMixedLpNorm (f ∘ (MeasurableEquiv.piFinTwo X).symm)
        (p 0) (p 1) (μ 0) (μ 1) := by
  rw [eAnisotropicNorm_succ, MeasureTheory.eMixedLpNorm_def]
  have hf₂ : AEStronglyMeasurable (f ∘ (MeasurableEquiv.piFinTwo X).symm) ((μ 0).prod (μ 1)) :=
    hf.comp_measurePreserving (measurePreserving_piFinTwo μ).symm
  refine eLpNorm_congr_ae ?_
  filter_upwards [hf₂.prodMk_right] with x₁ hx₁
  have h_eq : (fun x₀ : X 0 ↦ ‖f (Fin.snoc (Fin.snoc isEmptyElim x₀) x₁)‖ₑ) =
      fun x₀ : X 0 ↦ ‖(f ∘ (MeasurableEquiv.piFinTwo X).symm) (x₀, x₁)‖ₑ := by
    ext x₀; congr 1; congr 1; ext k; fin_cases k <;> rfl
  rw [eAnisotropicNorm_succ]
  simp only [eAnisotropicNorm_zero, Fin.last_zero, Fin.init, Fin.castSucc_zero]
  change eLpNorm (fun x₀ : X 0 ↦ ‖f (Fin.snoc (Fin.snoc isEmptyElim x₀) x₁)‖ₑ) (p 0) (μ 0) = _
  rw [h_eq]
  exact eLpNorm_eNorm _ hx₁

/-- Real-valued `l = 2` bridge to `MeasureTheory.mixedLpNorm`. -/
theorem anisotropicNorm_two {X : Fin 2 → Type*} [∀ k, MeasurableSpace (X k)]
    {ε : Type*} [TopologicalSpace ε] [ContinuousENorm ε]
    {μ : ∀ k, Measure (X k)} [∀ k, SigmaFinite (μ k)]
    {f : (∀ k, X k) → ε} (hf : AEStronglyMeasurable f (Measure.pi μ)) (p : Fin 2 → ℝ≥0∞) :
    anisotropicNorm 2 f p μ =
      MeasureTheory.mixedLpNorm (f ∘ (MeasurableEquiv.piFinTwo X).symm)
        (p 0) (p 1) (μ 0) (μ 1) := by
  rw [anisotropicNorm_def, MeasureTheory.mixedLpNorm_def, eAnisotropicNorm_two hf p]

/-- Membership `l = 2` bridge to `MeasureTheory.MemMixedLp`. -/
theorem memAnisotropicLp_two_iff {X : Fin 2 → Type*} [∀ k, MeasurableSpace (X k)]
    {ε : Type*} [TopologicalSpace ε] [ContinuousENorm ε]
    {μ : ∀ k, Measure (X k)} [∀ k, SigmaFinite (μ k)]
    {f : (∀ k, X k) → ε} {p : Fin 2 → ℝ≥0∞} :
    MemAnisotropicLp 2 f p μ ↔
      MeasureTheory.MemMixedLp (f ∘ (MeasurableEquiv.piFinTwo X).symm)
        (p 0) (p 1) (μ 0) (μ 1) := by
  have hmeas_iff : AEStronglyMeasurable f (Measure.pi μ) ↔
      AEStronglyMeasurable (f ∘ (MeasurableEquiv.piFinTwo X).symm) ((μ 0).prod (μ 1)) :=
    ⟨fun hf ↦ hf.comp_measurePreserving (measurePreserving_piFinTwo μ).symm,
      fun hg ↦ by
        have h1 := hg.comp_measurePreserving (measurePreserving_piFinTwo μ)
        have hcomp : (f ∘ (MeasurableEquiv.piFinTwo X).symm) ∘ MeasurableEquiv.piFinTwo X = f := by
          ext x
          change f ((MeasurableEquiv.piFinTwo X).symm (MeasurableEquiv.piFinTwo X x)) = f x
          rw [MeasurableEquiv.symm_apply_apply]
        rwa [hcomp] at h1⟩
  refine ⟨fun ⟨hf, hfin⟩ ↦ ⟨hmeas_iff.1 hf, by rwa [← eAnisotropicNorm_two hf p]⟩,
    fun ⟨hg, hfin⟩ ↦ ⟨hmeas_iff.2 hg, by rwa [eAnisotropicNorm_two (hmeas_iff.2 hg) p]⟩⟩

/-- Homogeneous `2`-variable bridge from `g : α × α → ε` to `eAnisotropicNorm 2`. -/
theorem eAnisotropicNorm_two_arrow {α ε : Type*} [MeasurableSpace α]
    [TopologicalSpace ε] [ContinuousENorm ε]
    {μ₀ μ₁ : Measure α} [SigmaFinite μ₀] [SigmaFinite μ₁]
    {g : α × α → ε} (hg : AEStronglyMeasurable g (μ₀.prod μ₁)) (p₀ p₁ : ℝ≥0∞) :
    eAnisotropicNorm 2 (fun x : Fin 2 → α ↦ g (x 0, x 1)) ![p₀, p₁] ![μ₀, μ₁] =
      MeasureTheory.eMixedLpNorm g p₀ p₁ μ₀ μ₁ := by
  have : ∀ k : Fin 2, SigmaFinite (![μ₀, μ₁] k) := Fin.forall_fin_two.2 ⟨‹_›, ‹_›⟩
  have hf : AEStronglyMeasurable (fun x : Fin 2 → α ↦ g (x 0, x 1)) (Measure.pi ![μ₀, μ₁]) :=
    hg.comp_measurePreserving (measurePreserving_finTwoArrow_vec μ₀ μ₁)
  rw [eAnisotropicNorm_two hf]
  rfl

/-- At `l = 3`, `eAnisotropicNorm 3 f p μ` unfolds into the three nested `L_p` norms integrating
`x₀ ∈ X 0` innermost, `x₁ ∈ X 1` middle, and `x₂ ∈ X 2` outermost. -/
theorem eAnisotropicNorm_three {X : Fin 3 → Type*} [∀ k, MeasurableSpace (X k)]
    {ε : Type*} [TopologicalSpace ε] [ContinuousENorm ε]
    {μ : ∀ k, Measure (X k)} [∀ k, SigmaFinite (μ k)]
    {f : (∀ k, X k) → ε} (hf : AEStronglyMeasurable f (Measure.pi μ)) (p : Fin 3 → ℝ≥0∞) :
    eAnisotropicNorm 3 f p μ =
      eLpNorm (fun x₂ : X 2 ↦
        eLpNorm (fun x₁ : X 1 ↦
          eLpNorm (fun x₀ : X 0 ↦
            f (Fin.cons x₀ (Fin.cons x₁ (Fin.cons x₂ isEmptyElim))))
            (p 0) (μ 0))
          (p 1) (μ 1))
        (p 2) (μ 2) := by
  rw [eAnisotropicNorm_succ]
  have h_ae₂ := (hf.comp_measurePreserving (measurePreserving_snoc μ)).prodMk_right
  refine eLpNorm_congr_ae ?_
  filter_upwards [h_ae₂] with x₂ hx₂
  have hx₂' : AEStronglyMeasurable (fun x_init ↦ f (Fin.snoc x_init x₂))
      (Measure.pi (Fin.init μ)) := hx₂
  change eAnisotropicNorm 2 (fun x_init ↦ f (Fin.snoc x_init x₂)) (Fin.init p) (Fin.init μ) = _
  rw [eAnisotropicNorm_two hx₂' (Fin.init p), MeasureTheory.eMixedLpNorm_def]
  congr 1; funext x₁; congr 1; funext x₀
  change f (Fin.snoc ((MeasurableEquiv.piFinTwo (Fin.init X)).symm (x₀, x₁)) x₂) =
    f (Fin.cons x₀ (Fin.cons x₁ (Fin.cons x₂ isEmptyElim)))
  congr 1; funext k; fin_cases k <;> rfl

/-- Real-valued `l = 3` iterated `lpNorm` identity `‖f‖_{p_1, p_2, p_3} = ‖‖‖f‖_{p_1}‖_{p_2}‖_{p_3}`
for `f ∈ MemAnisotropicLp 3 f p μ` with `∀ k, p k ≠ 0`. -/
theorem anisotropicNorm_three {X : Fin 3 → Type*} [∀ k, MeasurableSpace (X k)]
    {E : Type*} [NormedAddCommGroup E]
    {μ : ∀ k, Measure (X k)} [∀ k, SigmaFinite (μ k)]
    {f : (∀ k, X k) → E} {p : Fin 3 → ℝ≥0∞} (hf : MemAnisotropicLp 3 f p μ)
    (hp0 : ∀ k, p k ≠ 0) :
    anisotropicNorm 3 f p μ =
      lpNorm (fun x₂ : X 2 ↦
        lpNorm (fun x₁ : X 1 ↦
          lpNorm (fun x₀ : X 0 ↦
            f (Fin.cons x₀ (Fin.cons x₁ (Fin.cons x₂ isEmptyElim))))
            (p 0) (μ 0))
          (p 1) (μ 1))
        (p 2) (μ 2) := by
  let g : X 0 → X 1 → X 2 → E := fun x₀ x₁ x₂ ↦
    f (Fin.cons x₀ (Fin.cons x₁ (Fin.cons x₂ isEmptyElim)))
  have h3 := eAnisotropicNorm_three hf.1 p
  have hfin3 : eLpNorm (fun x₂ : X 2 ↦
      eLpNorm (fun x₁ : X 1 ↦ eLpNorm (fun x₀ : X 0 ↦ g x₀ x₁ x₂) (p 0) (μ 0))
        (p 1) (μ 1)) (p 2) (μ 2) < ∞ := h3 ▸ hf.2
  have h_ae₂_meas := (hf.1.comp_measurePreserving (measurePreserving_snoc μ)).prodMk_right
  have h_ae₂_fin : ∀ᵐ x₂ ∂μ 2,
      eLpNorm (fun x₁ : X 1 ↦ eLpNorm (fun x₀ : X 0 ↦ g x₀ x₁ x₂) (p 0) (μ 0)) (p 1) (μ 1) < ∞ :=
    TauCeti.ae_lt_top_of_eLpNorm_ne_top (hp0 2) hfin3.ne
  have hg_pair : ∀ x₂ : X 2,
      (fun z : X 0 × X 1 ↦ g z.1 z.2 x₂) =
        (fun x_init ↦ f (Fin.snoc x_init x₂)) ∘
          (MeasurableEquiv.piFinTwo (Fin.init X)).symm := fun x₂ ↦ by
    funext ⟨x₀, x₁⟩
    change f (Fin.cons x₀ (Fin.cons x₁ (Fin.cons x₂ isEmptyElim))) =
      f (Fin.snoc ((MeasurableEquiv.piFinTwo (Fin.init X)).symm (x₀, x₁)) x₂)
    congr 1; funext k; fin_cases k <;> rfl
  have h_sec_eq : ∀ {x₂ : X 2},
      AEStronglyMeasurable (fun x_init ↦ f (Fin.snoc x_init x₂)) (Measure.pi (Fin.init μ)) →
      eLpNorm (fun x₁ : X 1 ↦ eLpNorm (fun x₀ : X 0 ↦ g x₀ x₁ x₂) (p 0) (μ 0)) (p 1) (μ 1) < ∞ →
      eLpNorm (fun x₁ : X 1 ↦ lpNorm (fun x₀ : X 0 ↦ g x₀ x₁ x₂) (p 0) (μ 0)) (p 1) (μ 1) =
        eLpNorm (fun x₁ : X 1 ↦ eLpNorm (fun x₀ : X 0 ↦ g x₀ x₁ x₂) (p 0) (μ 0)) (p 1) (μ 1) := by
    intro x₂ hx₂ hx₂_fin
    have hx₂_g : AEStronglyMeasurable (fun z : X 0 × X 1 ↦ g z.1 z.2 x₂) ((μ 0).prod (μ 1)) := by
      rw [hg_pair x₂]
      exact hx₂.comp_measurePreserving (measurePreserving_piFinTwo (Fin.init μ)).symm
    have hx₁_fin := TauCeti.ae_lt_top_of_eLpNorm_ne_top (hp0 1) hx₂_fin.ne
    refine eLpNorm_congr_eNorm_ae
      ((ENNReal.measurable_toReal.comp_aemeasurable
        (hx₂_g.eLpNorm_prod_left (q := p 0)).aemeasurable).aestronglyMeasurable)
      (hx₂_g.eLpNorm_prod_left (q := p 0)) ?_
    filter_upwards [hx₁_fin] with x₁ hx₁
    simp [lpNorm, Real.eNorm_of_nonneg ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hx₁.ne]
  rw [anisotropicNorm_def, h3, lpNorm]
  congr 1
  refine eLpNorm_congr_eNorm_ae ?_ ?_ ?_
  · refine (aestronglyMeasurable_eAnisotropicNorm_snoc hf.1 (Fin.init p)).congr ?_
    filter_upwards [h_ae₂_meas] with x₂ hx₂
    have hx₂' : AEStronglyMeasurable (fun x_init ↦ f (Fin.snoc x_init x₂))
        (Measure.pi (Fin.init μ)) := hx₂
    change eAnisotropicNorm 2 (fun x_init ↦ f (Fin.snoc x_init x₂)) (Fin.init p) (Fin.init μ) = _
    rw [eAnisotropicNorm_two hx₂' (Fin.init p), MeasureTheory.eMixedLpNorm_def]
    congr 1; funext x₁; congr 1; funext x₀
    exact (congrFun (hg_pair x₂) (x₀, x₁)).symm
  · refine (aestronglyMeasurable_anisotropicNorm_prod_left 2
      (hf.1.comp_measurePreserving (measurePreserving_snoc μ)) (Fin.init p)).congr ?_
    filter_upwards [h_ae₂_meas, h_ae₂_fin] with x₂ hx₂ hx₂_fin
    have hx₂' : AEStronglyMeasurable (fun x_init ↦ f (Fin.snoc x_init x₂))
        (Measure.pi (Fin.init μ)) := hx₂
    change anisotropicNorm 2 (fun x_init ↦ f (Fin.snoc x_init x₂)) (Fin.init p) (Fin.init μ) = _
    rw [anisotropicNorm_two hx₂' (Fin.init p), MeasureTheory.mixedLpNorm_def,
      MeasureTheory.eMixedLpNorm_def, lpNorm, h_sec_eq hx₂' hx₂_fin]
    congr 2; funext x₁; congr 1; funext x₀
    exact (congrFun (hg_pair x₂) (x₀, x₁)).symm
  · filter_upwards [h_ae₂_meas, h_ae₂_fin] with x₂ hx₂ hx₂_fin
    have hx₂' : AEStronglyMeasurable (fun x_init ↦ f (Fin.snoc x_init x₂))
        (Measure.pi (Fin.init μ)) := hx₂
    change eLpNorm (fun x₁ : X 1 ↦ eLpNorm (fun x₀ : X 0 ↦ g x₀ x₁ x₂) (p 0) (μ 0)) (p 1) (μ 1) =
      ‖lpNorm (fun x₁ : X 1 ↦ lpNorm (fun x₀ : X 0 ↦ g x₀ x₁ x₂) (p 0) (μ 0)) (p 1) (μ 1)‖ₑ
    rw [lpNorm, Real.eNorm_of_nonneg ENNReal.toReal_nonneg, h_sec_eq hx₂' hx₂_fin,
      ENNReal.ofReal_toReal hx₂_fin.ne]

private lemma snoc_cons_dep {l : ℕ} {X : Fin (l + 2) → Type*}
    (x₀ : X 0) (y : ∀ j : Fin l, X j.castSucc.succ) (x_last : X (Fin.last (l + 1))) :
    Fin.snoc (α := X) (Fin.cons (α := Fin.init X) x₀ y) x_last =
      Fin.cons (α := X) x₀ (Fin.snoc (α := Fin.tail X) y x_last) := by
  funext k
  cases k using Fin.cases with
  | zero =>
    have h1 : Fin.snoc (α := X) (Fin.cons (α := Fin.init X) x₀ y) x_last
        (0 : Fin (l + 1)).castSucc = (Fin.cons (α := Fin.init X) x₀ y) 0 :=
      Fin.snoc_castSucc x_last (Fin.cons (α := Fin.init X) x₀ y) 0
    have h2 : (Fin.cons (α := Fin.init X) x₀ y) 0 = x₀ := rfl
    exact h1.trans (h2.trans (Fin.cons_zero x₀ (Fin.snoc (α := Fin.tail X) y x_last)).symm)
  | succ j =>
    cases j using Fin.lastCases with
    | last =>
      have h1 : Fin.snoc (α := X) (Fin.cons (α := Fin.init X) x₀ y) x_last
          (Fin.last (l + 1)) = x_last :=
        Fin.snoc_last x_last (Fin.cons (α := Fin.init X) x₀ y)
      have h2 : Fin.cons (α := X) x₀ (Fin.snoc (α := Fin.tail X) y x_last)
          (Fin.last l).succ = (Fin.snoc (α := Fin.tail X) y x_last) (Fin.last l) :=
        Fin.cons_succ x₀ (Fin.snoc (α := Fin.tail X) y x_last) (Fin.last l)
      exact h1.trans ((Fin.snoc_last (α := Fin.tail X) x_last y).symm.trans h2.symm)
    | cast i =>
      have h1 : Fin.snoc (α := X) (Fin.cons (α := Fin.init X) x₀ y) x_last i.succ.castSucc =
          (Fin.cons (α := Fin.init X) x₀ y) i.succ :=
        Fin.snoc_castSucc x_last (Fin.cons (α := Fin.init X) x₀ y) i.succ
      have h2 : (Fin.cons (α := Fin.init X) x₀ y) i.succ = y i := rfl
      have h3 : Fin.cons (α := X) x₀ (Fin.snoc (α := Fin.tail X) y x_last) i.castSucc.succ =
          (Fin.snoc (α := Fin.tail X) y x_last) i.castSucc :=
        Fin.cons_succ x₀ (Fin.snoc (α := Fin.tail X) y x_last) i.castSucc
      exact h1.trans (h2.trans
        ((Fin.snoc_castSucc (α := Fin.tail X) x_last y i).symm.trans h3.symm))

/-- **Head-peeling (`Fin.cons`) recursion**: integrating the innermost variable `x₀ ∈ X 0` first
yields a function on `∀ k : Fin l, X k.succ` whose `l`-tuple anisotropic seminorm equals
`eAnisotropicNorm (l + 1) f p μ`. -/
theorem eAnisotropicNorm_cons (l : ℕ) {X : Fin (l + 1) → Type*} [∀ k, MeasurableSpace (X k)]
    {ε : Type*} [TopologicalSpace ε] [ContinuousENorm ε]
    {μ : ∀ k, Measure (X k)} [∀ k, SigmaFinite (μ k)]
    {f : (∀ k, X k) → ε} (hf : AEStronglyMeasurable f (Measure.pi μ))
    (p : Fin (l + 1) → ℝ≥0∞) :
    eAnisotropicNorm (l + 1) f p μ =
      eAnisotropicNorm l
        (fun x_tail ↦ eLpNorm (fun x₀ ↦ f (Fin.cons x₀ x_tail)) (p 0) (μ 0))
        (Fin.tail p) (Fin.tail μ) := by
  induction l with
  | zero =>
    rw [eAnisotropicNorm_one hf p, eAnisotropicNorm_zero]
    simp only [eNorm_eq_self]
    congr 1; funext x₀; congr 1; funext k; rw [Subsingleton.elim k 0]; rfl
  | succ l ih =>
    rw [eAnisotropicNorm_succ, eAnisotropicNorm_succ]
    have h_ae := (hf.comp_measurePreserving (measurePreserving_snoc μ)).prodMk_right
    refine eLpNorm_congr_ae ?_
    filter_upwards [h_ae] with x_last hx_last
    have hx_last' : AEStronglyMeasurable (fun x_init ↦ f (Fin.snoc x_init x_last))
        (Measure.pi (Fin.init μ)) := hx_last
    change eAnisotropicNorm (l + 1) (fun x_init ↦ f (Fin.snoc x_init x_last))
        (Fin.init p) (Fin.init μ) = _
    rw [ih hx_last' (Fin.init p)]
    congr 1; funext y; congr 1; funext x₀
    exact congrArg f (snoc_cons_dep x₀ y x_last)

/-- **Isotropic diagonal identity**: when all coordinates share the same nonzero exponent `q ≠ 0`,
`eAnisotropicNorm l f (fun _ ↦ q) μ = eLpNorm f q (Measure.pi μ)` (including `l = 0` and `q = ∞`).
-/
theorem eAnisotropicNorm_const_eq_eLpNorm_pi (l : ℕ) {X : Fin l → Type*}
    [∀ k, MeasurableSpace (X k)] {ε : Type*} [TopologicalSpace ε] [ContinuousENorm ε]
    {μ : ∀ k, Measure (X k)} [∀ k, SigmaFinite (μ k)]
    {f : (∀ k, X k) → ε} (hf : AEStronglyMeasurable f (Measure.pi μ))
    {q : ℝ≥0∞} (hq0 : q ≠ 0) :
    eAnisotropicNorm l f (fun _ ↦ q) μ = eLpNorm f q (Measure.pi μ) := by
  induction l with
  | zero =>
    rw [eAnisotropicNorm_zero]
    have hpi : Measure.pi μ = Measure.dirac (isEmptyElim : ∀ k : Fin 0, X k) :=
      Measure.pi_of_empty μ isEmptyElim
    rw [hpi] at hf ⊢
    rcases eq_or_ne q ∞ with rfl | hqtop
    · rw [eLpNorm_exponent_top hf, eLpNormEssSup]
      simp [essSup_dirac]
    · rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hq0 hqtop hf, lintegral_dirac,
        one_div, ENNReal.rpow_rpow_inv (ENNReal.toReal_pos hq0 hqtop).ne']
  | succ l ih =>
    rw [eAnisotropicNorm_succ]
    have h_prod := hf.comp_measurePreserving (measurePreserving_snoc μ)
    have h_sec : (fun x_last ↦ eAnisotropicNorm l (fun x_init ↦ f (Fin.snoc x_init x_last))
        (Fin.init fun _ ↦ q) (Fin.init μ)) =ᵐ[μ (Fin.last l)]
        fun x_last ↦ eLpNorm (fun x_init ↦ f (Fin.snoc x_init x_last))
          q (Measure.pi (Fin.init μ)) := by
      filter_upwards [h_prod.prodMk_right] with x_last hx_last
      exact ih hx_last
    rw [eLpNorm_congr_ae h_sec]
    change MeasureTheory.eMixedLpNorm (f ∘ measurableEquivSnoc X) q q
        (Measure.pi (Fin.init μ)) (μ (Fin.last l)) = eLpNorm f q (Measure.pi μ)
    rw [MeasureTheory.eMixedLpNorm_eq_eLpNorm_prod h_prod q]
    exact eLpNorm_comp_measurePreserving hf (measurePreserving_snoc μ)

/-- For `l ≥ 1` (`[NeZero l]`), the isotropic identity holds for every `q : ℝ≥0∞` (including `0`).
-/
theorem eAnisotropicNorm_const_eq_eLpNorm_pi_of_neZero (l : ℕ) [NeZero l] {X : Fin l → Type*}
    [∀ k, MeasurableSpace (X k)] {ε : Type*} [TopologicalSpace ε] [ContinuousENorm ε]
    {μ : ∀ k, Measure (X k)} [∀ k, SigmaFinite (μ k)]
    {f : (∀ k, X k) → ε} (hf : AEStronglyMeasurable f (Measure.pi μ)) (q : ℝ≥0∞) :
    eAnisotropicNorm l f (fun _ ↦ q) μ = eLpNorm f q (Measure.pi μ) := by
  rcases eq_or_ne q 0 with rfl | hq0
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne l)
    rw [eAnisotropicNorm_succ,
      eLpNorm_exponent_zero (aestronglyMeasurable_eAnisotropicNorm_snoc hf _),
      eLpNorm_exponent_zero hf]
  · exact eAnisotropicNorm_const_eq_eLpNorm_pi l hf hq0

/-- Real-valued isotropic diagonal identity for `[NeZero l]`. -/
theorem anisotropicNorm_const_eq_lpNorm_pi (l : ℕ) [NeZero l] {X : Fin l → Type*}
    [∀ k, MeasurableSpace (X k)] {E : Type*} [NormedAddCommGroup E]
    {μ : ∀ k, Measure (X k)} [∀ k, SigmaFinite (μ k)]
    {f : (∀ k, X k) → E} (hf : AEStronglyMeasurable f (Measure.pi μ)) (q : ℝ≥0∞) :
    anisotropicNorm l f (fun _ ↦ q) μ = lpNorm f q (Measure.pi μ) := by
  rw [anisotropicNorm_def, lpNorm, eAnisotropicNorm_const_eq_eLpNorm_pi_of_neZero l hf q]

/-- Membership isotropic characterization for `[NeZero l]`. -/
theorem memAnisotropicLp_const_iff (l : ℕ) [NeZero l] {X : Fin l → Type*}
    [∀ k, MeasurableSpace (X k)] {ε : Type*} [TopologicalSpace ε] [ContinuousENorm ε]
    {μ : ∀ k, Measure (X k)} [∀ k, SigmaFinite (μ k)]
    {f : (∀ k, X k) → ε} {q : ℝ≥0∞} :
    MemAnisotropicLp l f (fun _ ↦ q) μ ↔ MemLp f q (Measure.pi μ) := by
  refine ⟨fun ⟨hf, hfin⟩ ↦ ?_, fun hf ↦ ?_⟩
  · rw [memLp_iff, ← eAnisotropicNorm_const_eq_eLpNorm_pi_of_neZero l hf q]
    exact hfin
  · refine ⟨hf.aestronglyMeasurable, ?_⟩
    rw [eAnisotropicNorm_const_eq_eLpNorm_pi_of_neZero l hf.aestronglyMeasurable q]
    exact hf.eLpNorm_lt_top

end Structure

end Papers.arxiv_2110_03430

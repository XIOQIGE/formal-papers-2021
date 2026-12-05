module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Abdolreza Tahmasebi Birgani, Mohammad
   Sadegh Asgari, "(p, q)-Frame measures on LCA groups: Perturbations and construction",
   arXiv:2103.14993, https://arxiv.org/abs/2103.14993, DOI:
   https://doi.org/10.1016/j.jmaa.2021.125183. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2103_14993.Defs
public import Mathlib.MeasureTheory.Group.Convolution
public import Mathlib.MeasureTheory.Group.IntegralConvolution
public import Mathlib.MeasureTheory.Measure.Support

import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp

/-!
# `L^p` Norm Bridges, Supports, Packing Pairs, and Measure Translations

This module provides reusable `L^p` / `lintegral` bridges for `(p, q)`-Bessel and frame measures
together with Definitions 3.07 (`def3.07`) and 3.011 (`def3.011`) from `arXiv:2103.14993`:

* `integrable_of_memLp_of_one_lt`, `isPQBesselMeasureWith_iff_onL1InterLpWith`,
  `eLpNorm_ofReal_rpow_eq_lintegral`, `norm_toLp_fourierTransform_rpow_le_iff`,
  `norm_toLp_fourierTransform_rpow_ge_iff`, `isPQBesselMeasureWith_of_lintegral`,
  `isPQFrameMeasureWith_iff_lintegral`.
* Definition 3.07 (`def3.07`): `IsBorelSupport`, `IsPackingPair`, and `support_conv_eq_closure`.
* Definition 3.011 (`def3.011`): `translateMeasure` and its integration formulas.
-/

public section

noncomputable section

open MeasureTheory Set Topology
open scoped ENNReal Pointwise

namespace Papers.arxiv_2103_14993

/-! ### `L^p` norm and `lintegral` bridges for `(p, q)`-Bessel and frame measures -/

section LpBridges

theorem integrable_of_memLp_of_one_lt {G : Type*} [MeasurableSpace G] {p : ℝ} (hp : 1 < p)
    {μ : Measure G} [IsFiniteMeasure μ] {f : G → ℂ} (hf : MemLp f (ENNReal.ofReal p) μ) :
    Integrable f μ :=
  memLp_one_iff_integrable.1 <| hf.mono_exponent (by simp [hp.le])

theorem isPQBesselMeasureWith_iff_onL1InterLpWith {G : Type*} [AddCommGroup G] [TopologicalSpace G]
    [MeasurableSpace G] [MeasurableSpace (PontryaginDual (Multiplicative G))]
    {p q B : ℝ} {μ : Measure G} [IsFiniteMeasure μ]
    {ν : Measure (PontryaginDual (Multiplicative G))} :
    IsPQBesselMeasureWith p q B μ ν ↔ IsPQBesselMeasureOnL1InterLpWith p q B μ ν := by
  rw [isPQBesselMeasureWith_iff, isPQBesselMeasureOnL1InterLpWith_iff]
  refine ⟨fun h ↦ ⟨h.1, h.2.1, h.2.2.1, fun f _ hf ↦ h.2.2.2 f hf⟩, fun h ↦ ?_⟩
  exact ⟨h.1, h.2.1, h.2.2.1, fun f hf ↦ h.2.2.2 f (integrable_of_memLp_of_one_lt h.1 hf) hf⟩

theorem eLpNorm_ofReal_rpow_eq_lintegral {X : Type*} [MeasurableSpace X]
    {m : Measure X} {r : ℝ} (hr : 1 < r) {g : X → ℂ} (hg : AEStronglyMeasurable g m) :
    eLpNorm g (ENNReal.ofReal r) m ^ r = ∫⁻ x, ‖g x‖ₑ ^ r ∂m := by
  have hr0 : (0 : ℝ) < r := by linarith
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_ne_zero_iff.2 hr0)
      ENNReal.ofReal_ne_top hg,
    ENNReal.toReal_ofReal hr0.le, ← ENNReal.rpow_mul, one_div_mul_cancel hr0.ne', ENNReal.rpow_one]

theorem eLpNorm_ofReal_rpow_eq_ofReal_norm_rpow {X : Type*} [MeasurableSpace X]
    {m : Measure X} {p r : ℝ} (hr : 0 ≤ r) (u : Lp ℂ (ENNReal.ofReal p) m) :
    eLpNorm (⇑u) (ENNReal.ofReal p) m ^ r = ENNReal.ofReal (‖u‖ ^ r) := by
  rw [Lp.norm_def, ← ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg hr,
    ENNReal.ofReal_toReal (Lp.eLpNorm_ne_top u)]

section FourierLpEquiv

variable {G : Type*} [AddCommGroup G] [TopologicalSpace G] [MeasurableSpace G]
  [MeasurableSpace (PontryaginDual (Multiplicative G))]

theorem norm_toLp_fourierTransform_rpow_le_iff {p q B : ℝ} (hq : 1 < q) (hB : 0 ≤ B)
    {μ : Measure G} {ν : Measure (PontryaginDual (Multiplicative G))}
    {f : G → ℂ} (hf : MemLp f (ENNReal.ofReal p) μ)
    (hhat : MemLp (fourierTransform μ f) (ENNReal.ofReal q) ν) :
    ‖hhat.toLp (fourierTransform μ f)‖ ^ q ≤ B * ‖hf.toLp f‖ ^ q ↔
      eLpNorm (fourierTransform μ f) (ENNReal.ofReal q) ν ^ q ≤
        ENNReal.ofReal B * eLpNorm f (ENNReal.ofReal p) μ ^ q := by
  have hq0 : (0 : ℝ) ≤ q := by linarith
  have hl : eLpNorm (fourierTransform μ f) (ENNReal.ofReal q) ν ^ q =
      ENNReal.ofReal (‖hhat.toLp (fourierTransform μ f)‖ ^ q) :=
    (eLpNorm_congr_ae hhat.coeFn_toLp) ▸
      eLpNorm_ofReal_rpow_eq_ofReal_norm_rpow hq0 (hhat.toLp (fourierTransform μ f))
  have hr : eLpNorm f (ENNReal.ofReal p) μ ^ q = ENNReal.ofReal (‖hf.toLp f‖ ^ q) :=
    (eLpNorm_congr_ae hf.coeFn_toLp) ▸ eLpNorm_ofReal_rpow_eq_ofReal_norm_rpow hq0 (hf.toLp f)
  have hnonneg : 0 ≤ B * ‖hf.toLp f‖ ^ q :=
    mul_nonneg hB (Real.rpow_nonneg (by rw [Lp.norm_def]; exact ENNReal.toReal_nonneg) q)
  rw [hl, hr, ← ENNReal.ofReal_mul hB, ENNReal.ofReal_le_ofReal_iff hnonneg]

theorem norm_toLp_fourierTransform_rpow_ge_iff {p q A : ℝ} (hq : 1 < q) (hA : 0 ≤ A)
    {μ : Measure G} {ν : Measure (PontryaginDual (Multiplicative G))}
    {f : G → ℂ} (hf : MemLp f (ENNReal.ofReal p) μ)
    (hhat : MemLp (fourierTransform μ f) (ENNReal.ofReal q) ν) :
    A * ‖hf.toLp f‖ ^ q ≤ ‖hhat.toLp (fourierTransform μ f)‖ ^ q ↔
      ENNReal.ofReal A * eLpNorm f (ENNReal.ofReal p) μ ^ q ≤
        eLpNorm (fourierTransform μ f) (ENNReal.ofReal q) ν ^ q := by
  have hq0 : (0 : ℝ) ≤ q := by linarith
  have hl : eLpNorm (fourierTransform μ f) (ENNReal.ofReal q) ν ^ q =
      ENNReal.ofReal (‖hhat.toLp (fourierTransform μ f)‖ ^ q) :=
    (eLpNorm_congr_ae hhat.coeFn_toLp) ▸
      eLpNorm_ofReal_rpow_eq_ofReal_norm_rpow hq0 (hhat.toLp (fourierTransform μ f))
  have hr : eLpNorm f (ENNReal.ofReal p) μ ^ q = ENNReal.ofReal (‖hf.toLp f‖ ^ q) :=
    (eLpNorm_congr_ae hf.coeFn_toLp) ▸ eLpNorm_ofReal_rpow_eq_ofReal_norm_rpow hq0 (hf.toLp f)
  have hnonneg : 0 ≤ ‖hhat.toLp (fourierTransform μ f)‖ ^ q :=
    Real.rpow_nonneg (by rw [Lp.norm_def]; exact ENNReal.toReal_nonneg) q
  rw [hl, hr, ← ENNReal.ofReal_mul hA, ENNReal.ofReal_le_ofReal_iff hnonneg]

theorem isPQBesselMeasureWith_of_lintegral {p q B : ℝ} (hp : 1 < p) (hq : 1 < q) (hB : 0 < B)
    {μ : Measure G} {ν : Measure (PontryaginDual (Multiplicative G))}
    (haesm : ∀ f : G → ℂ, MemLp f (ENNReal.ofReal p) μ →
      AEStronglyMeasurable (fourierTransform μ f) ν)
    (h : ∀ f : G → ℂ, MemLp f (ENNReal.ofReal p) μ →
      (∫⁻ γ, ‖fourierTransform μ f γ‖ₑ ^ q ∂ν) ≤
        ENNReal.ofReal B * (∫⁻ x, ‖f x‖ₑ ^ p ∂μ) ^ (q / p)) :
    IsPQBesselMeasureWith p q B μ ν := by
  rw [isPQBesselMeasureWith_iff]
  refine ⟨hp, hq, hB, fun f hf ↦ ?_⟩
  have hq0 : (0 : ℝ) < q := by linarith
  have hp0 : (0 : ℝ) < p := by linarith
  have heq := eLpNorm_ofReal_rpow_eq_lintegral hq (haesm f hf)
  have hfp : eLpNorm f (ENNReal.ofReal p) μ ^ q = (∫⁻ x, ‖f x‖ₑ ^ p ∂μ) ^ (q / p) := by
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_ne_zero_iff.2 hp0)
      ENNReal.ofReal_ne_top hf.aestronglyMeasurable, ENNReal.toReal_ofReal hp0.le,
      ← ENNReal.rpow_mul, one_div_mul_eq_div]
  have hlt : eLpNorm (fourierTransform μ f) (ENNReal.ofReal q) ν < ⊤ := by
    rw [← ENNReal.rpow_lt_top_iff_of_pos hq0, heq]
    have hfp_lt : eLpNorm f (ENNReal.ofReal p) μ ^ q < ⊤ :=
      ENNReal.rpow_lt_top_of_nonneg hq0.le hf.eLpNorm_lt_top.ne
    exact (h f hf).trans_lt (hfp ▸ ENNReal.mul_lt_top ENNReal.ofReal_lt_top hfp_lt)
  exact ⟨memLp_iff.2 hlt, heq ▸ hfp ▸ h f hf⟩

theorem isPQFrameMeasureWith_iff_lintegral {p q A B : ℝ} (hp : 1 < p) (hq : 1 < q)
    (hA : 0 < A) (hAB : A ≤ B) {μ : Measure G} {ν : Measure (PontryaginDual (Multiplicative G))}
    (haesm : ∀ f : G → ℂ, MemLp f (ENNReal.ofReal p) μ →
      AEStronglyMeasurable (fourierTransform μ f) ν) :
    IsPQFrameMeasureWith p q A B μ ν ↔
      ∀ f : G → ℂ, MemLp f (ENNReal.ofReal p) μ →
        ENNReal.ofReal A * (∫⁻ x, ‖f x‖ₑ ^ p ∂μ) ^ (q / p) ≤
          (∫⁻ γ, ‖fourierTransform μ f γ‖ₑ ^ q ∂ν) ∧
        (∫⁻ γ, ‖fourierTransform μ f γ‖ₑ ^ q ∂ν) ≤
          ENNReal.ofReal B * (∫⁻ x, ‖f x‖ₑ ^ p ∂μ) ^ (q / p) := by
  have hp0 : (0 : ℝ) < p := by linarith
  have hfp : ∀ f : G → ℂ, MemLp f (ENNReal.ofReal p) μ →
      eLpNorm f (ENNReal.ofReal p) μ ^ q = (∫⁻ x, ‖f x‖ₑ ^ p ∂μ) ^ (q / p) := fun f hf ↦ by
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_ne_zero_iff.2 hp0)
      ENNReal.ofReal_ne_top hf.aestronglyMeasurable, ENNReal.toReal_ofReal hp0.le,
      ← ENNReal.rpow_mul, one_div_mul_eq_div]
  rw [isPQFrameMeasureWith_iff]
  refine ⟨fun h f hf ↦ ?_, fun h ↦ ?_⟩
  · simpa [eLpNorm_ofReal_rpow_eq_lintegral hq (haesm f hf), hfp f hf] using (h.2.2.2.2 f hf).2
  · have hb := isPQBesselMeasureWith_of_lintegral hp hq (lt_of_lt_of_le hA hAB) haesm
      fun f hf ↦ (h f hf).2
    rw [isPQBesselMeasureWith_iff] at hb
    refine ⟨hp, hq, hA, hAB, fun f hf ↦ ?_⟩
    exact ⟨(hb.2.2.2 f hf).1,
      (eLpNorm_ofReal_rpow_eq_lintegral hq (haesm f hf)) ▸ (hfp f hf) ▸ (h f hf).1,
      (hb.2.2.2 f hf).2⟩

end FourierLpEquiv

end LpBridges

/-! ### Definitions 3.07 and 3.011: Supports, packing pairs, and measure translations -/

section SupportAndTranslation

variable {G : Type*} [AddCommGroup G] [TopologicalSpace G] [MeasurableSpace G]

omit [AddCommGroup G] in
/-- **Definition 3.07(ii)**: `X` is a Borel support of `μ`. -/
def IsBorelSupport (μ : Measure G) (X : Set G) : Prop :=
  MeasurableSet X ∧ X ⊆ μ.support ∧ μ X = μ μ.support

omit [AddCommGroup G] in
theorem isBorelSupport_iff {μ : Measure G} {X : Set G} :
    IsBorelSupport μ X ↔ MeasurableSet X ∧ X ⊆ μ.support ∧ μ X = μ μ.support := by
  unfold IsBorelSupport; rfl

/-- **Definition 3.07(iii)**: `(μ, μ')` is a packing pair of measures. -/
def IsPackingPair (μ μ' : Measure G) : Prop :=
  (μ.support - μ.support) ∩ (μ'.support - μ'.support) = ({0} : Set G)

theorem isPackingPair_iff {μ μ' : Measure G} :
    IsPackingPair μ μ' ↔
      (μ.support - μ.support) ∩ (μ'.support - μ'.support) = ({0} : Set G) := by
  unfold IsPackingPair; rfl

/-- Sharp repair of the side identity in Definition 3.07(i): `(μ ∗ μ').support` equals
`closure (μ.support + μ'.support)`. -/
theorem support_conv_eq_closure [IsTopologicalAddGroup G] [SecondCountableTopology G] [BorelSpace G]
    (μ μ' : Measure G) [SFinite μ'] :
    (μ ∗ μ').support = closure (μ.support + μ'.support) := by
  apply Subset.antisymm
  · refine Measure.support_subset_of_isClosed isClosed_closure ?_
    change (μ ∗ μ') (closure (μ.support + μ'.support))ᶜ = 0
    set U : Set G := (closure (μ.support + μ'.support))ᶜ
    have hU : IsOpen U := isClosed_closure.isOpen_compl
    have hind : Measurable (U.indicator (1 : G → ℝ≥0∞)) :=
      measurable_const.indicator hU.measurableSet
    rw [← lintegral_indicator_one hU.measurableSet, Measure.lintegral_conv hind]
    refine lintegral_eq_zero_of_ae_eq_zero ?_
    filter_upwards [Measure.support_mem_ae (μ := μ)] with x hx
    refine lintegral_eq_zero_of_ae_eq_zero ?_
    filter_upwards [Measure.support_mem_ae (μ := μ')] with y hy
    have hxy : x + y ∉ U := fun hmem ↦ hmem (subset_closure (Set.add_mem_add hx hy))
    simp [U, hxy]
  · refine closure_minimal ?_ Measure.isClosed_support
    rintro _ ⟨x, hx, y, hy, rfl⟩
    rw [Measure.mem_support_iff_forall]
    intro W hW
    obtain ⟨W₀, hW₀_sub, hW₀_open, hxyW₀⟩ := mem_nhds_iff.1 hW
    obtain ⟨U, hU, V, hV, hUV⟩ :=
      mem_nhds_prod_iff.1 (continuous_add.continuousAt.preimage_mem_nhds (hW₀_open.mem_nhds hxyW₀))
    obtain ⟨U₀, hU₀_sub, hU₀_open, hxU₀⟩ := mem_nhds_iff.1 hU
    obtain ⟨V₀, hV₀_sub, hV₀_open, hyV₀⟩ := mem_nhds_iff.1 hV
    have hμU : 0 < μ U₀ :=
      (Measure.mem_support_iff_forall x).1 hx U₀ (hU₀_open.mem_nhds hxU₀)
    have hμ'V : 0 < μ' V₀ :=
      (Measure.mem_support_iff_forall y).1 hy V₀ (hV₀_open.mem_nhds hyV₀)
    have hsub : U₀ ×ˢ V₀ ⊆ (fun p : G × G ↦ p.1 + p.2) ⁻¹' W₀ := fun p hp ↦
      hUV (Set.mk_mem_prod (hU₀_sub hp.1) (hV₀_sub hp.2))
    refine lt_of_lt_of_le (ENNReal.mul_pos hμU.ne' hμ'V.ne') ?_
    calc
      μ U₀ * μ' V₀ = (μ.prod μ') (U₀ ×ˢ V₀) := (Measure.prod_prod U₀ V₀).symm
      _ ≤ (μ.prod μ') ((fun p : G × G ↦ p.1 + p.2) ⁻¹' W₀) := measure_mono hsub
      _ = (μ ∗ μ') W₀ := (Measure.map_apply measurable_add hW₀_open.measurableSet).symm
      _ ≤ (μ ∗ μ') W := measure_mono hW₀_sub

omit [TopologicalSpace G] in
/-- **Definition 3.011**: translation `T_a μ` of `μ` by `a ∈ G`, `(T_a μ)(F) = μ(F + a)`. -/
def translateMeasure (a : G) (μ : Measure G) : Measure G :=
  μ.map (fun x ↦ x - a)

omit [TopologicalSpace G] in
theorem translateMeasure_def (a : G) (μ : Measure G) :
    translateMeasure a μ = μ.map (fun x ↦ x - a) := by
  unfold translateMeasure; rfl

@[simp]
theorem translateMeasure_apply [IsTopologicalAddGroup G] [BorelSpace G] (a : G) (μ : Measure G)
    {F : Set G} (hF : MeasurableSet F) :
    translateMeasure a μ F = μ ((fun y ↦ y + a) '' F) := by
  rw [translateMeasure_def, Measure.map_apply (measurable_sub_const a) hF]
  congr 1; ext x; simp [sub_eq_add_neg]

theorem translateMeasure_eq_dirac_conv [IsTopologicalAddGroup G] [BorelSpace G]
    [SecondCountableTopology G] (a : G) (μ : Measure G) [SFinite μ] :
    translateMeasure a μ = Measure.dirac (-a) ∗ μ := by
  rw [Measure.dirac_conv, translateMeasure_def]
  congr 1; ext x; simp [neg_add_eq_sub]

omit [TopologicalSpace G] in
scoped instance isFiniteMeasure_translateMeasure (a : G) (μ : Measure G) [IsFiniteMeasure μ] :
    IsFiniteMeasure (translateMeasure a μ) := by
  rw [translateMeasure_def]; infer_instance

theorem lintegral_translateMeasure [IsTopologicalAddGroup G] [BorelSpace G] (a : G)
    (μ : Measure G) {f : G → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ x, f x ∂(translateMeasure a μ) = ∫⁻ x, f (x - a) ∂μ := by
  rw [translateMeasure_def]
  exact lintegral_map hf (measurable_sub_const a)

theorem integral_translateMeasure [IsTopologicalAddGroup G] [BorelSpace G] (a : G) (μ : Measure G)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : G → E}
    (hf : AEStronglyMeasurable f (translateMeasure a μ)) :
    ∫ x, f x ∂(translateMeasure a μ) = ∫ x, f (x - a) ∂μ := by
  rw [translateMeasure_def] at hf ⊢
  exact integral_map (measurable_sub_const a).aemeasurable hf

end SupportAndTranslation

end Papers.arxiv_2103_14993

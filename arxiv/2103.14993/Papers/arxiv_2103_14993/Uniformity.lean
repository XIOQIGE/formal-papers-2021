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

public import Mathlib.MeasureTheory.Function.EssSup
public import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym
public import Papers.arxiv_2103_14993.Defs
public import Papers.arxiv_2103_14993.SupportAndLp

import PaperLib.Topology.ProperMetric.Vaughan
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Basic.Real.ConjExponents
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.MeasureTheory.Group.LIntegral
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Haar.Basic
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.Topology.MetricSpace.Polish

/-!
# Uniformity of Measures Admitting `(p, q)`-Frame Measures

This module formalizes the uniformity results from Section 3 of `arXiv:2103.14993` under
standard Lean axioms:

* Second-countability and Polish-space bridges (`secondCountable_of_sigmaCompact_metrizable`,
  `polishSpace_of_sigmaCompact_metrizable`) for `σ`-compact metrizable locally compact spaces
  via Vaughan's proper metric construction.
* The Radon–Nikodym essential supremum bound for translated restrictions (`thm3.11`).
* The positive-Haar-measure overlap lemma (`lem3.13`) and the essential-supremum-to-infimum
  uniformity inequality for absolutely continuous measures with respect to Haar measure (`thm3.14`).

## Source correspondence

* `thm3.11` (`main.tex:430-459`): `thm3_11`, `thm3_11_essSup_ne_top`, `thm3_11_toReal`.
* `lem3.13` (`main.tex:468-477`): `lem3_13`.
* `thm3.14` (`main.tex:483-508`): `thm3_14`, `thm3_14_essSup_ne_top`, `thm3_14_essInf_ne_zero`,
  `thm3_14_toReal`.
-/

public section

noncomputable section

open Filter MeasureTheory Set Topology
open scoped ENNReal NNReal Pointwise

namespace Papers.arxiv_2103_14993

/-! ### Private topological, measure-theoretic, and analytic helpers -/

section PrivateHelpers

private theorem lintegral_ind_one {α : Type*} [MeasurableSpace α] {μ : Measure α} {s : Set α}
    (hs : MeasurableSet s) : ∫⁻ x, s.indicator (fun _ ↦ (1 : ℝ≥0∞)) x ∂μ = μ s := by
  rw [lintegral_indicator hs, setLIntegral_one]

private theorem image_add_eq_preimage_sub {G : Type*} [AddCommGroup G] (S : Set G) (a : G) :
    (fun y ↦ y + a) '' S = (fun x ↦ x - a) ⁻¹' S := by
  ext x
  exact ⟨fun ⟨y, hy, hyx⟩ ↦ by subst hyx; simpa using hy,
    fun hx ↦ ⟨x - a, hx, sub_add_cancel x a⟩⟩

private theorem measurableSet_image_add {G : Type*} [AddCommGroup G] [TopologicalSpace G]
    [IsTopologicalAddGroup G] [MeasurableSpace G] [BorelSpace G] {S : Set G}
    (hS : MeasurableSet S) (a : G) : MeasurableSet ((fun y ↦ y + a) '' S) := by
  rw [image_add_eq_preimage_sub]; exact hS.preimage (continuous_sub_right a).measurable

private theorem haar_image_add_eq {G : Type*} [AddCommGroup G] [TopologicalSpace G]
    [IsTopologicalAddGroup G] [MeasurableSpace G] [BorelSpace G]
    (μ_G : Measure G) [μ_G.IsAddHaarMeasure] (S : Set G) (a : G) :
    μ_G ((fun x ↦ x + a) '' S) = μ_G S := by
  rw [image_add_eq_preimage_sub]
  have hpre : (fun x : G ↦ x - a) ⁻¹' S = (fun x : G ↦ (-a) + x) ⁻¹' S := by
    ext x; simp [sub_eq_add_neg, add_comm]
  rw [hpre, measure_preimage_add]

private theorem pos_measure_gt_of_lt_essSup {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f : α → ℝ≥0∞} {c : ℝ≥0∞} (h : c < essSup f μ) : 0 < μ {x | c < f x} := by
  rw [pos_iff_ne_zero]; intro hz
  have hae : f ≤ᵐ[μ] fun _ ↦ c :=
    (ae_iff.2 (by simpa only [not_not] using hz)).mono fun _ hnot ↦ not_lt.1 hnot
  exact not_le_of_gt h (essSup_le_of_ae_le c hae)

private theorem withDensity_coe_zero_null {G : Type*} [MeasurableSpace G]
    (μ_G : Measure G) {φ : G → ℝ≥0} (hφ : Measurable φ) :
    (μ_G.withDensity (fun x ↦ (φ x : ℝ≥0∞))) {x | φ x = 0} = 0 := by
  have hm : MeasurableSet {x | φ x = 0} := hφ (measurableSet_singleton 0)
  rw [withDensity_apply _ hm, MeasureTheory.setLIntegral_eq_zero_iff hm hφ.coe_nnreal_ennreal]
  exact .of_forall fun _ hx ↦ ENNReal.coe_eq_zero.2 hx

private theorem essSup_withDensity_coe_ne_zero {G : Type*} [MeasurableSpace G]
    {μ_G : Measure G} {φ : G → ℝ≥0} (hφ : Measurable φ)
    (hμ : μ_G.withDensity (fun x ↦ (φ x : ℝ≥0∞)) ≠ 0) :
    essSup (fun x ↦ (φ x : ℝ≥0∞)) (μ_G.withDensity (fun x ↦ (φ x : ℝ≥0∞))) ≠ 0 := by
  let μ : Measure G := μ_G.withDensity (fun x ↦ (φ x : ℝ≥0∞))
  intro hM0
  have hφ0 : ∀ᵐ x ∂μ, φ x = 0 :=
    (ENNReal.essSup_eq_zero_iff.1 hM0).mono fun _ hx ↦ ENNReal.coe_eq_zero.1 hx
  have h1 : μ {x | φ x ≠ 0} = 0 :=
    measure_mono_null (fun _ hx ↦ hx) (ae_iff.1 hφ0)
  have h_univ : μ Set.univ = 0 :=
    measure_mono_null (fun x _ ↦ ne_or_eq (φ x) 0)
      (measure_union_null h1 (withDensity_coe_zero_null μ_G hφ))
  exact hμ (Measure.measure_univ_eq_zero.1 h_univ)

private theorem essInf_withDensity_coe_ne_top {G : Type*} [MeasurableSpace G]
    {μ_G : Measure G} {φ : G → ℝ≥0}
    (hμ : μ_G.withDensity (fun x ↦ (φ x : ℝ≥0∞)) ≠ 0) :
    essInf (fun x ↦ (φ x : ℝ≥0∞)) (μ_G.withDensity (fun x ↦ (φ x : ℝ≥0∞))) ≠ ⊤ := by
  intro hm_top
  let μ : Measure G := μ_G.withDensity (fun x ↦ (φ x : ℝ≥0∞))
  have hae : ∀ᵐ x ∂μ, (⊤ : ℝ≥0∞) ≤ (φ x : ℝ≥0∞) := hm_top ▸ ae_essInf_le
  have : NeZero μ := ⟨hμ⟩
  obtain ⟨x, hx⟩ := hae.exists
  exact ENNReal.coe_ne_top (top_le_iff.1 hx)

private theorem ofReal_rpow_mul_le_of_mul_le_rpow {A q r : ℝ} (hA : 0 < A) (hq : 0 < q)
    {x : ℝ≥0∞} (h : ENNReal.ofReal A * ENNReal.ofReal r ^ q ≤ x ^ q) :
    ENNReal.ofReal (A ^ (1 / q) * r) ≤ x := by
  have hr := ENNReal.rpow_le_rpow h (div_nonneg zero_le_one hq.le)
  rwa [ENNReal.mul_rpow_of_nonneg _ _ (div_nonneg zero_le_one hq.le),
    ← ENNReal.rpow_mul, mul_one_div_cancel hq.ne', ENNReal.rpow_one,
    ← ENNReal.rpow_mul, mul_one_div_cancel hq.ne', ENNReal.rpow_one,
    ENNReal.ofReal_rpow_of_pos hA, ← ENNReal.ofReal_mul (Real.rpow_nonneg hA.le _)] at hr

private theorem le_ofReal_rpow_mul_of_rpow_le_mul {B q r : ℝ} (hB : 0 < B) (hq : 0 < q)
    {x : ℝ≥0∞} (h : x ^ q ≤ ENNReal.ofReal B * ENNReal.ofReal r ^ q) :
    x ≤ ENNReal.ofReal (B ^ (1 / q) * r) := by
  have hr := ENNReal.rpow_le_rpow h (div_nonneg zero_le_one hq.le)
  rwa [ENNReal.mul_rpow_of_nonneg _ _ (div_nonneg zero_le_one hq.le),
    ← ENNReal.rpow_mul, mul_one_div_cancel hq.ne', ENNReal.rpow_one,
    ← ENNReal.rpow_mul, mul_one_div_cancel hq.ne', ENNReal.rpow_one,
    ENNReal.ofReal_rpow_of_pos hB, ← ENNReal.ofReal_mul (Real.rpow_nonneg hB.le _)] at hr

end PrivateHelpers

/-! ### Second-countability and Polish-space bridges for `σ`-compact metrizable spaces -/

/-- Every `σ`-compact metrizable topological space is second-countable. -/
theorem secondCountable_of_sigmaCompact_metrizable (G : Type*) [TopologicalSpace G]
    [SigmaCompactSpace G] [TopologicalSpace.MetrizableSpace G] :
    SecondCountableTopology G := by
  let _ : MetricSpace G := TopologicalSpace.metrizableSpaceMetric G
  exact EMetric.secondCountable_of_sigmaCompact G

/-- Every `σ`-compact, locally compact, metrizable topological space is Polish. -/
theorem polishSpace_of_sigmaCompact_metrizable (G : Type*) [TopologicalSpace G]
    [LocallyCompactSpace G] [SigmaCompactSpace G] [TopologicalSpace.MetrizableSpace G] :
    PolishSpace G := by
  have _ : T2Space G := inferInstance
  have _ : SecondCountableTopology G := secondCountable_of_sigmaCompact_metrizable G
  have _ : TopologicalSpace.IsCompletelyMetrizableSpace G :=
    ⟨⟨TopologicalSpace.vaughanMetricSpace G,
      TopologicalSpace.vaughanMetricSpace_toTopologicalSpace G,
      TopologicalSpace.completeSpace_vaughanMetricSpace G⟩⟩
  exact ⟨⟩

/-! ### Radon–Nikodym translation uniformity (`thm3.11`) -/

section Theorem3_11

private theorem rnDeriv_translate_rpow_bound {G : Type*} [AddCommGroup G] [TopologicalSpace G]
    [IsTopologicalAddGroup G] [MeasurableSpace G] [BorelSpace G]
    [MeasurableSpace (PontryaginDual (Multiplicative G))]
    {p q A B : ℝ} {μ : Measure G} [IsFiniteMeasure μ]
    {ν : Measure (PontryaginDual (Multiplicative G))}
    (hν : IsPQFrameMeasureWith p q A B μ ν) {F : Set G} (hF : MeasurableSet F) (a : G)
    (hac : translateMeasure a (μ.restrict ((fun y ↦ y + a) '' F)) ≪ μ)
    {r₀ : ℝ} (hr₀_pos : 0 < r₀)
    (hr₀_lt : ENNReal.ofReal r₀ <
      essSup ((translateMeasure a (μ.restrict ((fun y ↦ y + a) '' F))).rnDeriv μ) μ) :
    r₀ ^ (q * (1 - 1 / p)) ≤ B / A := by
  rcases isPQFrameMeasureWith_iff.1 hν with ⟨hp, hq, hA, hAB, hframe⟩
  have hB : 0 < B := hA.trans_le hAB
  have hp0 : 0 < p := by linarith
  have hq0 : 0 < q := by linarith
  let F_a : Set G := (fun y ↦ y + a) '' F
  have hFa_meas : MeasurableSet F_a := measurableSet_image_add hF a
  let μ_T : Measure G := translateMeasure a (μ.restrict F_a)
  let φ : G → ℝ≥0∞ := μ_T.rnDeriv μ
  have hφ_meas : Measurable φ := Measure.measurable_rnDeriv μ_T μ
  have hμT_eq : μ.withDensity φ = μ_T := Measure.withDensity_rnDeriv_eq μ_T μ hac
  have hμT_compl : μ_T Fᶜ = 0 := by
    dsimp only [μ_T]
    rw [translateMeasure_apply a _ hF.compl]
    have hdisj : ((fun y ↦ y + a) '' Fᶜ) ∩ F_a = ∅ := by
      ext y; simp only [mem_inter_iff, mem_image, mem_compl_iff, mem_empty_iff_false, iff_false,
        not_and, F_a]
      rintro ⟨x, hx, rfl⟩ ⟨z, hz, hzx⟩; exact hx (add_right_cancel hzx ▸ hz)
    rw [Measure.restrict_apply (measurableSet_image_add hF.compl a), hdisj, measure_empty]
  have hcompl_null : μ (Fᶜ ∩ {x | ENNReal.ofReal r₀ < φ x}) = 0 := by
    have hzero : ∫⁻ x in Fᶜ, φ x ∂μ = 0 := by rw [← withDensity_apply _ hF.compl, hμT_eq, hμT_compl]
    have hae' : ∀ᵐ x ∂μ, x ∈ Fᶜ → φ x = 0 :=
      (ae_restrict_iff' hF.compl).1 ((lintegral_eq_zero_iff hφ_meas).1 hzero)
    refine measure_mono_null ?_ (ae_iff.1 hae')
    intro x ⟨hxc, hlt⟩ hx
    have h0 : φ x = 0 := hx hxc
    change ENNReal.ofReal r₀ < φ x at hlt
    rw [h0] at hlt
    exact not_lt_of_ge zero_le hlt
  have htop_null : μ {x | φ x = ⊤} = 0 := by
    refine measure_mono_null ?_ (ae_iff.1 (Measure.rnDeriv_lt_top μ_T μ))
    intro _ hx hlt; exact hlt.ne hx
  have hpos_meas : 0 < μ {x | ENNReal.ofReal r₀ < φ x} := pos_measure_gt_of_lt_essSup hr₀_lt
  let S : Set G := {x | x ∈ F ∧ ENNReal.ofReal r₀ < φ x ∧ φ x < ⊤}
  have hS_pos : 0 < μ S := by
    have hsub : {x | ENNReal.ofReal r₀ < φ x} ⊆
        S ∪ (Fᶜ ∩ {x | ENNReal.ofReal r₀ < φ x}) ∪ {x | φ x = ⊤} := by
      intro x hx
      by_cases hxF : x ∈ F
      · by_cases hxtop : φ x = ⊤
        · exact Or.inr hxtop
        · exact Or.inl (Or.inl ⟨hxF, hx, lt_top_iff_ne_top.2 hxtop⟩)
      · exact Or.inl (Or.inr ⟨hxF, hx⟩)
    by_contra hS0
    exact hpos_meas.ne' (measure_mono_null hsub
      (measure_union_null (measure_union_null (le_antisymm (not_lt.1 hS0) zero_le) hcompl_null)
        htop_null))
  have hbound_for_eps : ∀ ε > 0,
      A ^ (1 / q) * r₀ ^ (1 - 1 / p) ≤ B ^ (1 / q) * (1 + ε / r₀ ^ (1 / p)) := by
    intro ε hε
    let E_k : ℕ → Set G := fun k ↦
      {x | x ∈ F ∧ ENNReal.ofReal (r₀ + (k : ℝ) * ε) ≤ φ x ∧
        φ x < ENNReal.ofReal (r₀ + ((k : ℝ) + 1) * ε)}
    have hcov : S ⊆ ⋃ k : ℕ, E_k k := by
      intro x ⟨hxF, hrx, htop⟩
      have hlt_real : r₀ < (φ x).toReal := by
        rwa [← ENNReal.ofReal_lt_ofReal_iff_of_nonneg hr₀_pos.le, ENNReal.ofReal_toReal htop.ne]
      let k : ℕ := Nat.floor (((φ x).toReal - r₀) / ε)
      have hrk : r₀ + (k : ℝ) * ε ≤ (φ x).toReal := by
        have := (le_div_iff₀ hε).1 (Nat.floor_le (div_nonneg (sub_nonneg.2 hlt_real.le) hε.le))
        linarith
      have hRk : (φ x).toReal < r₀ + ((k : ℝ) + 1) * ε := by
        have := (div_lt_iff₀ hε).1 (Nat.lt_floor_add_one (((φ x).toReal - r₀) / ε)); linarith
      refine mem_iUnion.2 ⟨k, hxF, ?_, ?_⟩
      · rw [← ENNReal.ofReal_toReal htop.ne]; exact ENNReal.ofReal_le_ofReal hrk
      · rw [← ENNReal.ofReal_toReal htop.ne]
        exact (ENNReal.ofReal_lt_ofReal_iff (by positivity)).2 hRk
    have hE_exists : ∃ k : ℕ, 0 < μ (E_k k) := by
      by_contra hnone; push Not at hnone
      exact hS_pos.ne' (measure_mono_null hcov
        (measure_iUnion_null fun k ↦ le_antisymm (hnone k) zero_le))
    obtain ⟨k, hk_pos⟩ := hE_exists
    let E : Set G := E_k k
    let r_k : ℝ := r₀ + (k : ℝ) * ε
    let R_k : ℝ := r₀ + ((k : ℝ) + 1) * ε
    have hRk_pos : 0 < R_k := by positivity
    have hE_meas : MeasurableSet E :=
      hF.inter ((measurableSet_le measurable_const hφ_meas).inter
        (measurableSet_lt hφ_meas measurable_const))
    have hE_sub : E ⊆ F := fun _ hx ↦ hx.1
    have hE_lt : μ E < ⊤ := measure_lt_top μ E
    have hE_toReal_pos : 0 < (μ E).toReal := ENNReal.toReal_pos hk_pos.ne' hE_lt.ne
    let c : ℝ := (μ E).toReal ^ (-(1 / p))
    have hc_pos : 0 < c := Real.rpow_pos_of_pos hE_toReal_pos _
    let g : G → ℂ := E.indicator (fun _ ↦ (c : ℂ))
    have hg_meas : StronglyMeasurable g := stronglyMeasurable_const.indicator hE_meas
    have hg_enorm_pow : ∀ x : G, ‖g x‖ₑ ^ p = E.indicator (fun _ ↦ (μ E)⁻¹) x := fun x ↦ by
      by_cases hx : x ∈ E
      · dsimp only [g]
        rw [indicator_of_mem hx, indicator_of_mem hx, ← eNorm_norm, Complex.norm_real,
          Real.norm_of_nonneg hc_pos.le, Real.eNorm_eq_ofReal hc_pos.le,
          ENNReal.ofReal_rpow_of_pos hc_pos,
          show c ^ p = (μ E).toReal⁻¹ by
            dsimp only [c]
            rw [← Real.rpow_mul hE_toReal_pos.le, neg_mul, one_div_mul_cancel hp0.ne',
              Real.rpow_neg_one],
          ENNReal.ofReal_inv_of_pos hE_toReal_pos, ENNReal.ofReal_toReal hE_lt.ne]
      · simp [g, hx, ENNReal.zero_rpow_of_pos hp0]
    have hg_lint : ∫⁻ x, ‖g x‖ₑ ^ p ∂μ = 1 := by
      simp_rw [hg_enorm_pow]
      rw [lintegral_indicator hE_meas, setLIntegral_const,
        ENNReal.inv_mul_cancel hk_pos.ne' hE_lt.ne]
    have hg_eLp : eLpNorm g (ENNReal.ofReal p) μ = 1 := by
      apply ENNReal.rpow_left_injective hp0.ne'; dsimp only
      rw [eLpNorm_ofReal_rpow_eq_lintegral hp hg_meas.aestronglyMeasurable, hg_lint,
        ENNReal.one_rpow]
    have hg_mem : MemLp g (ENNReal.ofReal p) μ := memLp_iff.2 (by rw [hg_eLp]; simp)
    let g_shift : G → ℂ := fun x ↦ g (x - a)
    have hgs_meas : StronglyMeasurable g_shift :=
      hg_meas.comp_measurable (continuous_sub_right a).measurable
    have hgs_lint : ∫⁻ x, ‖g_shift x‖ₑ ^ p ∂μ = ∫⁻ y, φ y * ‖g y‖ₑ ^ p ∂μ := by
      have hsupp : (fun x ↦ ‖g_shift x‖ₑ ^ p) =
          F_a.indicator (fun x ↦ ‖g (x - a)‖ₑ ^ p) := by
        ext x; by_cases hx : x ∈ F_a
        · simp [hx, g_shift]
        · have hx' : x - a ∉ E := fun hxe ↦ hx ⟨x - a, hE_sub hxe, sub_add_cancel x a⟩
          simp [hx, g_shift, g, hx', ENNReal.zero_rpow_of_pos hp0]
      rw [hsupp, lintegral_indicator hFa_meas,
        ← lintegral_translateMeasure a (μ.restrict F_a) (hg_meas.measurable.eNorm.pow_const p)]
      change ∫⁻ y, ‖g y‖ₑ ^ p ∂μ_T = _
      rw [← hμT_eq, lintegral_withDensity_eq_lintegral_mul₀' hφ_meas.aemeasurable
        (hg_meas.eNorm.pow_const p).aemeasurable]
      rfl
    have hgs_le_Rk : ∫⁻ x, ‖g_shift x‖ₑ ^ p ∂μ ≤ ENNReal.ofReal R_k := by
      rw [hgs_lint]
      calc ∫⁻ y, φ y * ‖g y‖ₑ ^ p ∂μ
        _ ≤ ∫⁻ y, ENNReal.ofReal R_k * ‖g y‖ₑ ^ p ∂μ := by
            refine lintegral_mono fun y ↦ ?_
            by_cases hy : y ∈ E
            · gcongr; exact hy.2.2.le
            · simp [g, hy, ENNReal.zero_rpow_of_pos hp0]
        _ = ENNReal.ofReal R_k * ∫⁻ y, ‖g y‖ₑ ^ p ∂μ :=
            lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
        _ = ENNReal.ofReal R_k := by rw [hg_lint, mul_one]
    have hgs_eLp : eLpNorm g_shift (ENNReal.ofReal p) μ ≤ ENNReal.ofReal (R_k ^ (1 / p)) := by
      rw [← ENNReal.rpow_le_rpow_iff hp0,
        eLpNorm_ofReal_rpow_eq_lintegral hp hgs_meas.aestronglyMeasurable,
        ENNReal.ofReal_rpow_of_pos (Real.rpow_pos_of_pos hRk_pos _),
        ← Real.rpow_mul hRk_pos.le, one_div_mul_cancel hp0.ne', Real.rpow_one]
      exact hgs_le_Rk
    have hgs_mem : MemLp g_shift (ENNReal.ofReal p) μ :=
      memLp_iff.2 (hgs_eLp.trans_lt ENNReal.ofReal_lt_top)
    let f₁ : G → ℂ := fun y ↦ (R_k : ℂ) * g y
    let f₂ : G → ℂ := fun y ↦ g y * ((φ y).toReal : ℂ)
    let h_err : G → ℂ := fun y ↦ ((R_k : ℂ) - ((φ y).toReal : ℂ)) * g y
    have hφr : StronglyMeasurable (fun y ↦ ((φ y).toReal : ℂ)) :=
      (Complex.continuous_ofReal.measurable.comp
        (ENNReal.measurable_toReal.comp hφ_meas)).stronglyMeasurable
    have hf₂_meas : StronglyMeasurable f₂ := hg_meas.mul hφr
    have hh_meas : StronglyMeasurable h_err := (stronglyMeasurable_const.sub hφr).mul hg_meas
    have hE_bds : ∀ y ∈ E, r_k ≤ (φ y).toReal ∧ (φ y).toReal ≤ R_k := fun y hy ↦ by
      have htop : φ y ≠ ⊤ := (hy.2.2.trans ENNReal.ofReal_lt_top).ne
      refine ⟨?_, ?_⟩
      · rw [← ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg, ENNReal.ofReal_toReal htop]
        exact hy.2.1
      · rw [← ENNReal.ofReal_le_ofReal_iff hRk_pos.le, ENNReal.ofReal_toReal htop]
        exact hy.2.2.le
    have hf₂_norm : ∀ y : G, ‖f₂ y‖ ≤ R_k * ‖g y‖ := fun y ↦ by
      by_cases hy : y ∈ E
      · dsimp only [f₂]
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ENNReal.toReal_nonneg, mul_comm]
        exact mul_le_mul_of_nonneg_right (hE_bds y hy).2 (norm_nonneg _)
      · simp [f₂, g, hy]
    have hh_norm : ∀ y : G, ‖h_err y‖ ≤ ε * ‖g y‖ := fun y ↦ by
      by_cases hy : y ∈ E
      · have ⟨_, hy_hi⟩ := hE_bds y hy
        have hdiff : ‖(R_k : ℂ) - ((φ y).toReal : ℂ)‖ ≤ ε := by
          rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
            abs_of_nonneg (sub_nonneg.2 hy_hi)]
          linarith
        dsimp only [h_err]; rw [norm_mul]
        exact mul_le_mul_of_nonneg_right hdiff (norm_nonneg _)
      · simp [h_err, g, hy]
    have hf₁_eLp : eLpNorm f₁ (ENNReal.ofReal p) μ = ENNReal.ofReal R_k := by
      have heq : f₁ = (R_k : ℂ) • g := funext fun y ↦ by simp [f₁, smul_eq_mul]
      rw [heq, eLpNorm_const_smul, hg_eLp, mul_one, ← ofReal_norm, Complex.norm_real,
        Real.norm_of_nonneg hRk_pos.le]
    have hf₁_mem : MemLp f₁ (ENNReal.ofReal p) μ :=
      memLp_iff.2 (by rw [hf₁_eLp]; exact ENNReal.ofReal_lt_top)
    have hf₂_mem : MemLp f₂ (ENNReal.ofReal p) μ :=
      hf₁_mem.mono hf₂_meas.aestronglyMeasurable (.of_forall fun y ↦ by
        simpa [f₁, norm_mul, Complex.norm_real, Real.norm_of_nonneg hRk_pos.le] using hf₂_norm y)
    have hh_eLp : eLpNorm h_err (ENNReal.ofReal p) μ ≤ ENNReal.ofReal ε := by
      have hsmul : eLpNorm ((ε : ℂ) • g) (ENNReal.ofReal p) μ = ENNReal.ofReal ε := by
        rw [eLpNorm_const_smul, hg_eLp, mul_one, ← ofReal_norm, Complex.norm_real,
          Real.norm_of_nonneg hε.le]
      have hcongr : eLpNorm (fun y ↦ ε * ‖g y‖) (ENNReal.ofReal p) μ =
          eLpNorm ((ε : ℂ) • g) (ENNReal.ofReal p) μ :=
        eLpNorm_congr_norm_ae (hg_meas.norm.const_mul ε).aestronglyMeasurable
          (hg_meas.const_smul (ε : ℂ)).aestronglyMeasurable
          (.of_forall fun y ↦ by
            simp [Real.norm_of_nonneg (mul_nonneg hε.le (norm_nonneg (g y))),
              Real.norm_of_nonneg hε.le])
      calc eLpNorm h_err (ENNReal.ofReal p) μ
        _ ≤ eLpNorm (fun y ↦ ε * ‖g y‖) (ENNReal.ofReal p) μ :=
            eLpNorm_mono_real hh_meas.aestronglyMeasurable fun y ↦ hh_norm y
        _ = ENNReal.ofReal ε := hcongr.trans hsmul
    have hh_mem : MemLp h_err (ENNReal.ofReal p) μ :=
      memLp_iff.2 (hh_eLp.trans_lt ENNReal.ofReal_lt_top)
    have hft_shift : ∀ γ : PontryaginDual (Multiplicative G),
        fourierTransform μ g_shift γ = star (charPairing a γ) * fourierTransform μ f₂ γ := by
      intro γ
      let H : G → ℂ := fun y ↦ g y * star (charPairing (y + a) γ)
      have hH_meas : StronglyMeasurable H := hg_meas.mul
        (((continuous_charPairing_left γ).comp (continuous_add_const a)).star).stronglyMeasurable
      have hsupp : (fun x ↦ g_shift x * star (charPairing x γ)) =
          F_a.indicator (fun x ↦ H (x - a)) := by
        ext x; by_cases hx : x ∈ F_a
        · simp [H, hx, g_shift]
        · have hx' : x - a ∉ E := fun hxe ↦ hx ⟨x - a, hE_sub hxe, sub_add_cancel x a⟩
          simp [hx, g_shift, g, hx']
      rw [fourierTransform_def, hsupp, integral_indicator hFa_meas,
        ← integral_translateMeasure a (μ.restrict F_a) hH_meas.aestronglyMeasurable]
      change ∫ y, H y ∂μ_T = _
      rw [← hμT_eq, integral_withDensity_eq_integral_toReal_smul₀ hφ_meas.aemeasurable
        (Measure.rnDeriv_lt_top μ_T μ), fourierTransform_def, ← integral_const_mul]
      refine integral_congr_ae (.of_forall fun y ↦ ?_)
      dsimp only [H, f₂]; rw [Complex.real_smul, charPairing_add, star_mul']; ring
    have hft_shift_norm : eLpNorm (fourierTransform μ g_shift) (ENNReal.ofReal q) ν =
        eLpNorm (fourierTransform μ f₂) (ENNReal.ofReal q) ν :=
      eLpNorm_congr_norm_ae (hframe g_shift hgs_mem).1.aestronglyMeasurable
        (hframe f₂ hf₂_mem).1.aestronglyMeasurable
        (.of_forall fun γ ↦ by rw [hft_shift γ, norm_mul, norm_star, norm_charPairing, one_mul])
    have hft_sum : fourierTransform μ f₁ =
        fun γ ↦ fourierTransform μ f₂ γ + fourierTransform μ h_err γ := by
      ext γ
      rw [← fourierTransform_add (integrable_of_memLp_of_one_lt hp hf₂_mem)
        (integrable_of_memLp_of_one_lt hp hh_mem) γ]
      exact fourierTransform_congr_ae (.of_forall fun y ↦ by dsimp only [f₁, f₂, h_err]; ring) γ
    have htri : eLpNorm (fourierTransform μ f₁) (ENNReal.ofReal q) ν ≤
        eLpNorm (fourierTransform μ f₂) (ENNReal.ofReal q) ν +
          eLpNorm (fourierTransform μ h_err) (ENNReal.ofReal q) ν := by
      rw [hft_sum]
      exact eLpNorm_add_le (ENNReal.one_le_ofReal.2 hq.le)
    have h1_low : ENNReal.ofReal (A ^ (1 / q) * R_k) ≤
        eLpNorm (fourierTransform μ f₁) (ENNReal.ofReal q) ν :=
      ofReal_rpow_mul_le_of_mul_le_rpow hA hq0 (by rw [← hf₁_eLp]; exact (hframe f₁ hf₁_mem).2.1)
    have h2_up : eLpNorm (fourierTransform μ f₂) (ENNReal.ofReal q) ν ≤
        ENNReal.ofReal (B ^ (1 / q) * R_k ^ (1 / p)) := by
      rw [← hft_shift_norm]
      exact le_ofReal_rpow_mul_of_rpow_le_mul hB hq0
        ((hframe g_shift hgs_mem).2.2.trans (by gcongr))
    have h3_up : eLpNorm (fourierTransform μ h_err) (ENNReal.ofReal q) ν ≤
        ENNReal.ofReal (B ^ (1 / q) * ε) :=
      le_ofReal_rpow_mul_of_rpow_le_mul hB hq0 ((hframe h_err hh_mem).2.2.trans (by gcongr))
    have hcomb : ENNReal.ofReal (A ^ (1 / q) * R_k) ≤
        ENNReal.ofReal (B ^ (1 / q) * R_k ^ (1 / p) + B ^ (1 / q) * ε) := by
      rw [ENNReal.ofReal_add (by positivity) (by positivity)]
      exact h1_low.trans (htri.trans (add_le_add h2_up h3_up))
    have hreal : A ^ (1 / q) * R_k ≤ B ^ (1 / q) * (R_k ^ (1 / p) + ε) := by
      linarith [(ENNReal.ofReal_le_ofReal_iff (by positivity)).1 hcomb]
    have hr0_le_Rk : r₀ ≤ R_k := by
      dsimp only [R_k]; linarith [mul_nonneg (Nat.cast_nonneg k) hε.le]
    have hRk_p_pos : 0 < R_k ^ (1 / p) := Real.rpow_pos_of_pos hRk_pos _
    have hexp_1p : 0 < 1 - 1 / p := sub_pos.2 ((div_lt_one hp0).2 hp)
    have hdiv : A ^ (1 / q) * R_k ^ (1 - 1 / p) ≤ B ^ (1 / q) * (1 + ε / R_k ^ (1 / p)) := by
      have hmul : A ^ (1 / q) * (R_k / R_k ^ (1 / p)) ≤
          B ^ (1 / q) * (1 + ε / R_k ^ (1 / p)) := by
        rw [mul_div_assoc', div_le_iff₀ hRk_p_pos]
        calc A ^ (1 / q) * R_k ≤ B ^ (1 / q) * (R_k ^ (1 / p) + ε) := hreal
          _ = B ^ (1 / q) * (1 + ε / R_k ^ (1 / p)) * R_k ^ (1 / p) := by
              field_simp [hRk_p_pos.ne']
      have hrpow_sub : R_k ^ (1 - 1 / p) = R_k / R_k ^ (1 / p) := by
        rw [Real.rpow_sub hRk_pos, Real.rpow_one, div_eq_mul_inv]
      rwa [hrpow_sub]
    have hr1 := Real.rpow_le_rpow hr₀_pos.le hr0_le_Rk hexp_1p.le
    calc A ^ (1 / q) * r₀ ^ (1 - 1 / p)
      _ ≤ A ^ (1 / q) * R_k ^ (1 - 1 / p) := mul_le_mul_of_nonneg_left hr1 (by positivity)
      _ ≤ B ^ (1 / q) * (1 + ε / R_k ^ (1 / p)) := hdiv
      _ ≤ B ^ (1 / q) * (1 + ε / r₀ ^ (1 / p)) := by gcongr
  have hno_eps : A ^ (1 / q) * r₀ ^ (1 - 1 / p) ≤ B ^ (1 / q) := by
    apply le_of_forall_pos_le_add; intro δ hδ
    let C : ℝ := B ^ (1 / q) / r₀ ^ (1 / p)
    have hC : 0 < C := div_pos (Real.rpow_pos_of_pos hB _) (Real.rpow_pos_of_pos hr₀_pos _)
    calc A ^ (1 / q) * r₀ ^ (1 - 1 / p)
      _ ≤ B ^ (1 / q) * (1 + δ / C / r₀ ^ (1 / p)) := hbound_for_eps (δ / C) (div_pos hδ hC)
      _ = B ^ (1 / q) + δ := by
          dsimp only [C]; field_simp [hr₀_pos.ne', (Real.rpow_pos_of_pos hB (1 / q)).ne']
  have hpow_q : (A ^ (1 / q) * r₀ ^ (1 - 1 / p)) ^ q ≤ (B ^ (1 / q)) ^ q :=
    Real.rpow_le_rpow (by positivity) hno_eps hq0.le
  rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul hA.le,
    ← Real.rpow_mul hB.le, ← Real.rpow_mul hr₀_pos.le, one_div_mul_cancel hq0.ne',
    Real.rpow_one, Real.rpow_one, mul_comm (1 - 1 / p) q] at hpow_q
  exact (le_div_iff₀' hA).2 hpow_q

/-- Essential-supremum bound on the Radon–Nikodym derivative of a translated restriction
with respect to a measure admitting a `(p, q)`-frame measure. -/
theorem thm3_11 {G : Type*} [AddCommGroup G] [TopologicalSpace G] [IsTopologicalAddGroup G]
    [MeasurableSpace G] [BorelSpace G] [MeasurableSpace (PontryaginDual (Multiplicative G))]
    {p q A B : ℝ} {μ : Measure G} [IsFiniteMeasure μ]
    {ν : Measure (PontryaginDual (Multiplicative G))}
    (hν : IsPQFrameMeasureWith p q A B μ ν) {F : Set G} (hF : MeasurableSet F) (a : G)
    (hac : translateMeasure a (μ.restrict ((fun y ↦ y + a) '' F)) ≪ μ) :
    essSup ((translateMeasure a (μ.restrict ((fun y ↦ y + a) '' F))).rnDeriv μ) μ ^
        (q * (1 - 1 / p)) ≤
      ENNReal.ofReal (B / A) := by
  rcases isPQFrameMeasureWith_iff.1 hν with ⟨hp, hq, hA, hAB, _⟩
  have hB : 0 < B := hA.trans_le hAB
  have hα : 0 < q * (1 - 1 / p) :=
    mul_pos (by linarith) (sub_pos.2 ((div_lt_one (by linarith)).2 hp))
  let φ := (translateMeasure a (μ.restrict ((fun y ↦ y + a) '' F))).rnDeriv μ
  let M : ℝ≥0∞ := essSup φ μ
  have hM_le : M ≤ ENNReal.ofReal ((B / A) ^ (1 / (q * (1 - 1 / p)))) := by
    by_contra hnot
    obtain ⟨t, hCt, htM⟩ := exists_between (not_le.1 hnot)
    have ht_pos : 0 < t.toReal := ENNReal.toReal_pos (zero_le.trans_lt hCt).ne' htM.ne_top
    have hbound := rnDeriv_translate_rpow_bound hν hF a hac ht_pos
      (by rwa [ENNReal.ofReal_toReal htM.ne_top])
    have hpow := Real.rpow_le_rpow (Real.rpow_nonneg ht_pos.le _) hbound
      (div_nonneg zero_le_one hα.le)
    rw [← Real.rpow_mul ht_pos.le, mul_one_div_cancel hα.ne', Real.rpow_one] at hpow
    have hle : t ≤ ENNReal.ofReal ((B / A) ^ (1 / (q * (1 - 1 / p)))) := by
      rw [← ENNReal.ofReal_toReal htM.ne_top]; exact ENNReal.ofReal_le_ofReal hpow
    exact not_lt_of_ge hle hCt
  calc M ^ (q * (1 - 1 / p))
    _ ≤ ENNReal.ofReal ((B / A) ^ (1 / (q * (1 - 1 / p)))) ^ (q * (1 - 1 / p)) :=
        ENNReal.rpow_le_rpow hM_le hα.le
    _ = ENNReal.ofReal (B / A) := by
        rw [ENNReal.ofReal_rpow_of_pos (Real.rpow_pos_of_pos (div_pos hB hA) _),
          ← Real.rpow_mul (div_pos hB hA).le, one_div_mul_cancel hα.ne', Real.rpow_one]

/-- Finiteness of the Radon–Nikodym essential supremum for translated restrictions under a
`(p, q)`-frame measure. -/
theorem thm3_11_essSup_ne_top {G : Type*} [AddCommGroup G] [TopologicalSpace G]
    [IsTopologicalAddGroup G] [MeasurableSpace G] [BorelSpace G]
    [MeasurableSpace (PontryaginDual (Multiplicative G))]
    {p q A B : ℝ} {μ : Measure G} [IsFiniteMeasure μ]
    {ν : Measure (PontryaginDual (Multiplicative G))}
    (hν : IsPQFrameMeasureWith p q A B μ ν) {F : Set G} (hF : MeasurableSet F) (a : G)
    (hac : translateMeasure a (μ.restrict ((fun y ↦ y + a) '' F)) ≪ μ) :
    essSup ((translateMeasure a (μ.restrict ((fun y ↦ y + a) '' F))).rnDeriv μ) μ ≠ ⊤ := by
  have h := thm3_11 hν hF a hac
  rcases isPQFrameMeasureWith_iff.1 hν with ⟨hp, hq, _, _, _⟩
  have hα : 0 < q * (1 - 1 / p) :=
    mul_pos (by linarith) (sub_pos.2 ((div_lt_one (by linarith)).2 hp))
  intro htop; rw [htop, ENNReal.top_rpow_of_pos hα] at h
  exact absurd h (not_le_of_gt ENNReal.ofReal_lt_top)

/-- Real-valued form of the Radon–Nikodym essential-supremum bound for translated restrictions. -/
theorem thm3_11_toReal {G : Type*} [AddCommGroup G] [TopologicalSpace G] [IsTopologicalAddGroup G]
    [MeasurableSpace G] [BorelSpace G] [MeasurableSpace (PontryaginDual (Multiplicative G))]
    {p q A B : ℝ} {μ : Measure G} [IsFiniteMeasure μ]
    {ν : Measure (PontryaginDual (Multiplicative G))}
    (hν : IsPQFrameMeasureWith p q A B μ ν) {F : Set G} (hF : MeasurableSet F) (a : G)
    (hac : translateMeasure a (μ.restrict ((fun y ↦ y + a) '' F)) ≪ μ) :
    (essSup ((translateMeasure a (μ.restrict ((fun y ↦ y + a) '' F))).rnDeriv μ) μ).toReal ^
        (q * (1 - 1 / p)) ≤
      B / A := by
  have h := thm3_11 hν hF a hac
  have hne := thm3_11_essSup_ne_top hν hF a hac
  rcases isPQFrameMeasureWith_iff.1 hν with ⟨hp, hq, hA, hAB, _⟩
  have hB : 0 < B := hA.trans_le hAB
  rw [← ENNReal.ofReal_toReal hne,
    ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg
      (mul_pos (by linarith) (sub_pos.2 ((div_lt_one (by linarith)).2 hp))).le] at h
  exact (ENNReal.ofReal_le_ofReal_iff (div_pos hB hA).le).1 h

end Theorem3_11

/-! ### Positive Haar overlap lemma (`lem3.13`) and uniformity theorem (`thm3.14`) -/

section HaarUniformity

/-- Given two measurable subsets of positive Haar measure in a `σ`-compact metrizable LCA group,
some translate of a positive-measure measurable subset of the first lies inside the second. -/
theorem lem3_13 {G : Type*} [AddCommGroup G] [TopologicalSpace G] [IsTopologicalAddGroup G]
    [SigmaCompactSpace G] [TopologicalSpace.MetrizableSpace G] [MeasurableSpace G] [BorelSpace G]
    (μ_G : Measure G) [μ_G.IsAddHaarMeasure] {X Y : Set G}
    (hX : MeasurableSet X) (hY : MeasurableSet Y)
    (hXpos : 0 < μ_G X) (hYpos : 0 < μ_G Y) :
    ∃ (F : Set G) (a : G), MeasurableSet F ∧ F ⊆ X ∧ 0 < μ_G F ∧ (fun x ↦ x + a) '' F ⊆ Y := by
  have _ : SecondCountableTopology G := secondCountable_of_sigmaCompact_metrizable G
  have _ : BorelSpace (G × G) := inferInstance
  let Ffn : G → G → ℝ≥0∞ := fun a x ↦
    X.indicator (fun _ ↦ (1 : ℝ≥0∞)) x * Y.indicator (fun _ ↦ (1 : ℝ≥0∞)) (x + a)
  have hmeas : Measurable (Function.uncurry Ffn) :=
    ((measurable_const.indicator hX).comp measurable_snd).mul
      ((measurable_const.indicator hY).comp (continuous_snd.add continuous_fst).measurable)
  have hswap := lintegral_lintegral_swap (μ := μ_G) (ν := μ_G) hmeas.aemeasurable
  have hrhs : (∫⁻ x, ∫⁻ a, Ffn a x ∂μ_G ∂μ_G) = μ_G X * μ_G Y := by
    have hinner : ∀ x : G, (∫⁻ a, Ffn a x ∂μ_G) = X.indicator (fun _ ↦ 1) x * μ_G Y := fun x ↦ by
      dsimp only [Ffn]
      have hmy : Measurable (fun a : G ↦ Y.indicator (fun _ ↦ (1 : ℝ≥0∞)) (x + a)) :=
        (measurable_const.indicator hY).comp (measurable_const_add x)
      rw [lintegral_const_mul _ hmy,
        MeasureTheory.lintegral_add_left_eq_self (Y.indicator (fun _ ↦ (1 : ℝ≥0∞))) x,
        lintegral_ind_one hY]
    simp_rw [hinner, lintegral_mul_const _ (measurable_const.indicator hX), lintegral_ind_one hX]
  have hpos : 0 < ∫⁻ a, ∫⁻ x, Ffn a x ∂μ_G ∂μ_G := by
    rw [hswap, hrhs]; exact ENNReal.mul_pos hXpos.ne' hYpos.ne'
  have hex : ∃ a : G, 0 < ∫⁻ x, Ffn a x ∂μ_G := by
    by_contra hnone; push Not at hnone
    have hzero : ∀ a : G, ∫⁻ x, Ffn a x ∂μ_G = 0 := fun a ↦ le_antisymm (hnone a) zero_le
    simp_rw [hzero, lintegral_zero] at hpos
    exact lt_irrefl _ hpos
  obtain ⟨a, ha_pos⟩ := hex
  let F : Set G := X ∩ (fun x ↦ x + a) ⁻¹' Y
  have hF_meas : MeasurableSet F := hX.inter (hY.preimage (continuous_add_const a).measurable)
  have hind_eq : (fun x : G ↦ Ffn a x) = F.indicator (fun _ ↦ (1 : ℝ≥0∞)) := by
    ext x; by_cases hx : x ∈ X <;> by_cases hy : x + a ∈ Y <;> simp [Ffn, F, hx, hy]
  rw [hind_eq, lintegral_ind_one hF_meas] at ha_pos
  exact ⟨F, a, hF_meas, inter_subset_left, ha_pos, fun _ ⟨_, hx, h⟩ ↦ h ▸ hx.2⟩

private theorem thm3_14_key_ratio {G : Type*} [AddCommGroup G] [TopologicalSpace G]
    [IsTopologicalAddGroup G] [SigmaCompactSpace G]
    [TopologicalSpace.MetrizableSpace G] [MeasurableSpace G] [BorelSpace G]
    [MeasurableSpace (PontryaginDual (Multiplicative G))]
    (μ_G : Measure G) [μ_G.IsAddHaarMeasure] {φ : G → ℝ≥0} (hφ_meas : Measurable φ)
    {p q A B : ℝ} {ν : Measure (PontryaginDual (Multiplicative G))}
    [IsFiniteMeasure (μ_G.withDensity (fun x ↦ (φ x : ℝ≥0∞)))]
    (hν : IsPQFrameMeasureWith p q A B (μ_G.withDensity (fun x ↦ (φ x : ℝ≥0∞))) ν)
    {L' m' : ℝ≥0} (hL' : 0 < L') (hm' : 0 < m')
    (hL'_lt : (L' : ℝ≥0∞) <
      essSup (fun x ↦ (φ x : ℝ≥0∞)) (μ_G.withDensity (fun x ↦ (φ x : ℝ≥0∞))))
    (hm'_gt : essInf (fun x ↦ (φ x : ℝ≥0∞))
        (μ_G.withDensity (fun x ↦ (φ x : ℝ≥0∞))) < (m' : ℝ≥0∞)) :
    ((L' : ℝ) / (m' : ℝ)) ^ (q * (1 - 1 / p)) ≤ B / A := by
  let μ : Measure G := μ_G.withDensity (fun x ↦ (φ x : ℝ≥0∞))
  have _ : SecondCountableTopology G := secondCountable_of_sigmaCompact_metrizable G
  have hpos_m : 0 < μ {x | (φ x : ℝ≥0∞) < (m' : ℝ≥0∞)} := by
    rw [pos_iff_ne_zero]; intro hz
    have hae : (fun _ ↦ (m' : ℝ≥0∞)) ≤ᵐ[μ] (fun x ↦ (φ x : ℝ≥0∞)) :=
      (ae_iff.2 (by simpa only [not_not] using hz)).mono fun _ hnot ↦ not_lt.1 hnot
    exact not_le_of_gt hm'_gt (le_essInf_of_ae_le _ hae)
  let S : Set G := {x | 0 < φ x ∧ φ x < m'}
  have hS_pos : 0 < μ S := by
    have hsub : {x | (φ x : ℝ≥0∞) < (m' : ℝ≥0∞)} ⊆ S ∪ {x | φ x = 0} := by
      intro x hx
      have hxm : φ x < m' := ENNReal.coe_lt_coe.1 hx
      by_cases hx0 : 0 < φ x
      · exact Or.inl ⟨hx0, hxm⟩
      · exact Or.inr (eq_bot_iff.2 (not_lt.1 hx0))
    by_contra hS0
    exact hpos_m.ne' (measure_mono_null hsub
      (measure_union_null (le_antisymm (not_lt.1 hS0) zero_le)
        (withDensity_coe_zero_null μ_G hφ_meas)))
  let X_n : ℕ → Set G := fun n ↦
    {x | (m' : ℝ) / ((n : ℝ) + 2) ≤ (φ x : ℝ) ∧ φ x < m'}
  have hcov : S ⊆ ⋃ n : ℕ, X_n n := by
    intro x ⟨hx0, hxm⟩
    have hx_pos : (0 : ℝ) < (φ x : ℝ) := hx0
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt (div_pos hx_pos hm')
    refine mem_iUnion.2 ⟨n, ?_, hxm⟩
    have h1 : ((n : ℝ) + 2)⁻¹ ≤ ((n : ℝ) + 1)⁻¹ :=
      inv_anti₀ (by positivity) (by linarith)
    have h2 : ((n : ℝ) + 2)⁻¹ < (φ x : ℝ) / (m' : ℝ) :=
      h1.trans_lt (by simpa [one_div] using hn)
    rw [div_eq_mul_inv]
    exact (mul_lt_mul_of_pos_left h2 (show (0 : ℝ) < m' from hm')).le.trans_eq
      (by field_simp [(show (0 : ℝ) < m' from hm').ne'])
  have hex_n : ∃ n : ℕ, 0 < μ (X_n n) := by
    by_contra hnone; push Not at hnone
    exact hS_pos.ne' (measure_mono_null hcov
      (measure_iUnion_null fun n ↦ le_antisymm (hnone n) zero_le))
  obtain ⟨n, hn_pos⟩ := hex_n
  let X : Set G := X_n n
  have hX_meas : MeasurableSet X :=
    (measurableSet_le measurable_const hφ_meas.coe_nnreal_real).inter
      (measurableSet_lt hφ_meas measurable_const)
  have hX_haar_pos : 0 < μ_G X := by
    by_contra h0
    exact hn_pos.ne' (withDensity_absolutelyContinuous μ_G _ (le_antisymm (not_lt.1 h0) zero_le))
  let Y : Set G := {y | L' < φ y}
  have hY_meas : MeasurableSet Y := measurableSet_lt measurable_const hφ_meas
  have hY_pos : 0 < μ Y := by
    have h1 := pos_measure_gt_of_lt_essSup hL'_lt
    have h_eq : {y | (L' : ℝ≥0∞) < (φ y : ℝ≥0∞)} = Y := by
      ext y; exact ENNReal.coe_lt_coe
    rwa [h_eq] at h1
  have hY_haar_pos : 0 < μ_G Y := by
    by_contra h0
    exact hY_pos.ne' (withDensity_absolutelyContinuous μ_G _ (le_antisymm (not_lt.1 h0) zero_le))
  obtain ⟨F, a, hF_meas, hF_sub, hF_haar_pos, hFa_sub⟩ :=
    lem3_13 μ_G hX_meas hY_meas hX_haar_pos hY_haar_pos
  have hc_pos : 0 < (m' : ℝ) / ((n : ℝ) + 2) := div_pos hm' (by positivity)
  have hF_low : ENNReal.ofReal ((m' : ℝ) / ((n : ℝ) + 2)) * μ_G F ≤ μ F := by
    rw [withDensity_apply _ hF_meas, ← setLIntegral_const F _]
    refine setLIntegral_mono' hF_meas fun x hx ↦ ?_
    rw [← ENNReal.ofReal_coe_nnreal]
    exact ENNReal.ofReal_le_ofReal (hF_sub hx).1
  have hF_pos : 0 < μ F :=
    lt_of_lt_of_le (ENNReal.mul_pos (ENNReal.ofReal_pos.2 hc_pos).ne' hF_haar_pos.ne') hF_low
  have hF_haar_lt : μ_G F < ⊤ := by
    by_contra htop
    have htop' : μ_G F = ⊤ := top_le_iff.1 (not_lt.1 htop)
    rw [htop', ENNReal.mul_top (ENNReal.ofReal_pos.2 hc_pos).ne'] at hF_low
    exact absurd hF_low (not_le_of_gt (measure_lt_top μ F))
  have hac : translateMeasure a (μ.restrict ((fun y ↦ y + a) '' F)) ≪ μ := by
    refine Measure.AbsolutelyContinuous.mk fun s hs hμs ↦ ?_
    have hSF_null : μ (s ∩ F) = 0 := measure_mono_null inter_subset_left hμs
    have hSF_haar_null : μ_G (s ∩ F) = 0 := by
      have hle : ENNReal.ofReal ((m' : ℝ) / ((n : ℝ) + 2)) * μ_G (s ∩ F) ≤ μ (s ∩ F) := by
        rw [withDensity_apply _ (hs.inter hF_meas), ← setLIntegral_const (s ∩ F) _]
        refine setLIntegral_mono' (hs.inter hF_meas) fun x hx ↦ ?_
        rw [← ENNReal.ofReal_coe_nnreal]
        exact ENNReal.ofReal_le_ofReal (hF_sub hx.2).1
      rw [hSF_null, nonpos_iff_eq_zero, mul_eq_zero] at hle
      exact hle.resolve_left (ENNReal.ofReal_pos.2 hc_pos).ne'
    have himg_null : μ ((fun x ↦ x + a) '' (s ∩ F)) = 0 :=
      withDensity_absolutelyContinuous μ_G _ (by rw [haar_image_add_eq μ_G _ a, hSF_haar_null])
    rw [translateMeasure_apply a _ hs, Measure.restrict_apply (measurableSet_image_add hs a)]
    have hinter : ((fun y ↦ y + a) '' s) ∩ ((fun y ↦ y + a) '' F) =
        (fun x ↦ x + a) '' (s ∩ F) := by
      ext y; constructor
      · rintro ⟨⟨x₁, hx₁, rfl⟩, ⟨x₂, hx₂, hx₁₂⟩⟩
        exact ⟨x₁, ⟨hx₁, add_right_cancel hx₁₂ ▸ hx₂⟩, rfl⟩
      · rintro ⟨x, hx, rfl⟩; exact ⟨⟨x, hx.1, rfl⟩, ⟨x, hx.2, rfl⟩⟩
    rwa [hinter]
  have h311 := thm3_11 hν hF_meas a hac
  let μ_T := translateMeasure a (μ.restrict ((fun y ↦ y + a) '' F))
  have hμT_F : μ_T F = μ ((fun y ↦ y + a) '' F) := by
    rw [translateMeasure_apply a _ hF_meas,
      Measure.restrict_apply (measurableSet_image_add hF_meas a), inter_self]
  have hμT_low : (L' : ℝ≥0∞) * μ_G F ≤ μ_T F := by
    rw [hμT_F, withDensity_apply _ (measurableSet_image_add hF_meas a),
      ← haar_image_add_eq μ_G F a, ← setLIntegral_const _ _]
    exact setLIntegral_mono' (measurableSet_image_add hF_meas a) fun y hy ↦
      ENNReal.coe_le_coe.2 (hFa_sub hy).le
  have hμ_F_up : μ F ≤ (m' : ℝ≥0∞) * μ_G F := by
    rw [withDensity_apply _ hF_meas, ← setLIntegral_const F _]
    exact setLIntegral_mono' hF_meas fun x hx ↦ ENNReal.coe_le_coe.2 (hF_sub hx).2.le
  have hμT_up : μ_T F ≤ essSup (μ_T.rnDeriv μ) μ * μ F := by
    nth_rw 1 [← Measure.withDensity_rnDeriv_eq μ_T μ hac]
    rw [withDensity_apply _ hF_meas]
    calc ∫⁻ x in F, μ_T.rnDeriv μ x ∂μ
      _ ≤ ∫⁻ _ in F, essSup (μ_T.rnDeriv μ) μ ∂μ :=
          setLIntegral_mono_ae' hF_meas
            ((ae_le_essSup (f := μ_T.rnDeriv μ)).mono fun _ h _ ↦ h)
      _ = essSup (μ_T.rnDeriv μ) μ * μ F := setLIntegral_const F _
  have hmul : (L' : ℝ≥0∞) * μ_G F ≤
      (essSup (μ_T.rnDeriv μ) μ * (m' : ℝ≥0∞)) * μ_G F := by
    calc (L' : ℝ≥0∞) * μ_G F ≤ μ_T F := hμT_low
      _ ≤ essSup (μ_T.rnDeriv μ) μ * μ F := hμT_up
      _ ≤ essSup (μ_T.rnDeriv μ) μ * ((m' : ℝ≥0∞) * μ_G F) := by gcongr
      _ = (essSup (μ_T.rnDeriv μ) μ * (m' : ℝ≥0∞)) * μ_G F := (mul_assoc _ _ _).symm
  have hmul' : (L' : ℝ≥0∞) ≤ essSup (μ_T.rnDeriv μ) μ * (m' : ℝ≥0∞) :=
    (ENNReal.mul_le_mul_iff_left hF_haar_pos.ne' hF_haar_lt.ne).1 hmul
  have hdiv : ENNReal.ofReal ((L' : ℝ) / (m' : ℝ)) ≤ essSup (μ_T.rnDeriv μ) μ := by
    rw [ENNReal.ofReal_div_of_pos (show (0 : ℝ) < m' from hm'), ENNReal.ofReal_coe_nnreal,
      ENNReal.ofReal_coe_nnreal,
      ENNReal.div_le_iff_le_mul (.inl (ENNReal.coe_ne_zero.2 hm'.ne')) (.inl ENNReal.coe_ne_top)]
    exact hmul'
  rcases isPQFrameMeasureWith_iff.1 hν with ⟨hp, hq, hA, hAB, _⟩
  have hα : 0 < q * (1 - 1 / p) :=
    mul_pos (by linarith) (sub_pos.2 ((div_lt_one (by linarith)).2 hp))
  have hfin : ENNReal.ofReal (((L' : ℝ) / (m' : ℝ)) ^ (q * (1 - 1 / p))) ≤
      ENNReal.ofReal (B / A) := by
    calc ENNReal.ofReal (((L' : ℝ) / (m' : ℝ)) ^ (q * (1 - 1 / p)))
      _ = ENNReal.ofReal ((L' : ℝ) / (m' : ℝ)) ^ (q * (1 - 1 / p)) :=
          (ENNReal.ofReal_rpow_of_pos (div_pos hL' hm')).symm
      _ ≤ essSup (μ_T.rnDeriv μ) μ ^ (q * (1 - 1 / p)) := ENNReal.rpow_le_rpow hdiv hα.le
      _ ≤ ENNReal.ofReal (B / A) := h311
  exact (ENNReal.ofReal_le_ofReal_iff (div_pos (hA.trans_le hAB) hA).le).1 hfin

/-- Uniformity of a finite measure `φ dμ_G` admitting a `(p, q)`-frame measure: the ratio
`(essSup φ / essInf φ)^(q(1 - 1/p))` is bounded by `B / A`. -/
theorem thm3_14 {G : Type*} [AddCommGroup G] [TopologicalSpace G] [IsTopologicalAddGroup G]
    [SigmaCompactSpace G] [TopologicalSpace.MetrizableSpace G] [MeasurableSpace G] [BorelSpace G]
    [MeasurableSpace (PontryaginDual (Multiplicative G))]
    (μ_G : Measure G) [μ_G.IsAddHaarMeasure] {φ : G → ℝ≥0} (hφ_meas : Measurable φ)
    {p q A B : ℝ} {ν : Measure (PontryaginDual (Multiplicative G))}
    [IsFiniteMeasure (μ_G.withDensity (fun x ↦ (φ x : ℝ≥0∞)))]
    (hν : IsPQFrameMeasureWith p q A B (μ_G.withDensity (fun x ↦ (φ x : ℝ≥0∞))) ν) :
    (essSup (fun x ↦ (φ x : ℝ≥0∞)) (μ_G.withDensity (fun x ↦ (φ x : ℝ≥0∞))) /
        essInf (fun x ↦ (φ x : ℝ≥0∞)) (μ_G.withDensity (fun x ↦ (φ x : ℝ≥0∞)))) ^
        (q * (1 - 1 / p)) ≤
      ENNReal.ofReal (B / A) := by
  let μ : Measure G := μ_G.withDensity (fun x ↦ (φ x : ℝ≥0∞))
  let ψ : G → ℝ≥0∞ := fun x ↦ (φ x : ℝ≥0∞)
  let M : ℝ≥0∞ := essSup ψ μ
  let m : ℝ≥0∞ := essInf ψ μ
  rcases isPQFrameMeasureWith_iff.1 hν with ⟨hp, hq, hA, hAB, _⟩
  have hB : 0 < B := hA.trans_le hAB
  have hα : 0 < q * (1 - 1 / p) :=
    mul_pos (by linarith) (sub_pos.2 ((div_lt_one (by linarith)).2 hp))
  let C : ℝ := (B / A) ^ (1 / (q * (1 - 1 / p)))
  have hC_pos : 0 < C := Real.rpow_pos_of_pos (div_pos hB hA) _
  by_cases hμ0 : μ = 0
  · have hM0 : M = 0 := by simp [M, hμ0]
    rw [show M / m = 0 from by rw [hM0, ENNReal.zero_div], ENNReal.zero_rpow_of_pos hα]
    exact zero_le
  have hkey : ∀ {L' m' : ℝ≥0}, 0 < L' → 0 < m' →
      (L' : ℝ≥0∞) < M → m < (m' : ℝ≥0∞) → (L' : ℝ) ≤ C * (m' : ℝ) :=
    fun {L' m'} hL' hm' hL_lt hm_gt ↦ by
      have hr := thm3_14_key_ratio μ_G hφ_meas hν hL' hm' hL_lt hm_gt
      have hpow := Real.rpow_le_rpow (Real.rpow_nonneg (div_pos hL' hm').le _) hr
        (div_nonneg zero_le_one hα.le)
      rw [← Real.rpow_mul (div_pos hL' hm').le, mul_one_div_cancel hα.ne', Real.rpow_one] at hpow
      exact (div_le_iff₀ (show (0 : ℝ) < m' from hm')).1 hpow
  have hM_pos : 0 < M := pos_iff_ne_zero.2 (essSup_withDensity_coe_ne_zero hφ_meas hμ0)
  have hm_ne_top : m ≠ ⊤ := essInf_withDensity_coe_ne_top hμ0
  have hm_pos : 0 < m := by
    rw [pos_iff_ne_zero]; intro hm0
    have hL' : ∃ L' : ℝ≥0, 0 < L' ∧ (L' : ℝ≥0∞) < M := by
      by_cases hMtop : M = ⊤
      · exact ⟨1, one_pos, hMtop ▸ ENNReal.coe_lt_top⟩
      · have hM2 := ENNReal.toReal_pos hM_pos.ne' hMtop
        let L' : ℝ≥0 := ⟨M.toReal / 2, (half_pos hM2).le⟩
        refine ⟨L', half_pos hM2, ?_⟩
        rw [← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_toReal hMtop]
        exact (ENNReal.ofReal_lt_ofReal_iff hM2).2 (half_lt_self hM2)
    obtain ⟨L', hL'_pos, hL'_lt⟩ := hL'
    let m' : ℝ≥0 := ⟨(L' : ℝ) / (2 * C), by positivity⟩
    have hm'_pos : 0 < m' := div_pos hL'_pos (by positivity)
    have hbad := hkey hL'_pos hm'_pos hL'_lt (hm0 ▸ ENNReal.coe_pos.2 hm'_pos)
    have : (L' : ℝ) ≤ (L' : ℝ) / 2 :=
      hbad.trans_eq (by rw [show (m' : ℝ) = (L' : ℝ) / (2 * C) from rfl]; field_simp [hC_pos.ne'])
    linarith [show (0 : ℝ) < (L' : ℝ) from hL'_pos]
  have hM_ne_top : M ≠ ⊤ := by
    intro hMtop
    let m' : ℝ≥0 := ⟨m.toReal + 1, by positivity⟩
    have hm'_pos : 0 < m' := by change (0 : ℝ) < m.toReal + 1; positivity
    have hm_gt : m < (m' : ℝ≥0∞) := by
      rw [← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_toReal hm_ne_top]
      exact (ENNReal.ofReal_lt_ofReal_iff hm'_pos).2 (lt_add_one _)
    let L' : ℝ≥0 := ⟨C * (m' : ℝ) + 1, by positivity⟩
    have hL'_pos : 0 < L' := by change (0 : ℝ) < C * (m' : ℝ) + 1; positivity
    have hbad := hkey hL'_pos hm'_pos (hMtop ▸ ENNReal.coe_lt_top) hm_gt
    change C * (m' : ℝ) + 1 ≤ C * (m' : ℝ) at hbad
    linarith
  have hm_toReal_pos : 0 < m.toReal := ENNReal.toReal_pos hm_pos.ne' hm_ne_top
  have hM_toReal_pos : 0 < M.toReal := ENNReal.toReal_pos hM_pos.ne' hM_ne_top
  have hM_le_Cm : M.toReal ≤ C * m.toReal := by
    apply le_of_forall_pos_le_add; intro ε hε
    let δ : ℝ := min (M.toReal / 2) (ε / 2)
    have hδ_pos : 0 < δ := lt_min (half_pos hM_toReal_pos) (half_pos hε)
    have hL'_pos_r : 0 < M.toReal - δ := by
      have := min_le_left (M.toReal / 2) (ε / 2); dsimp only [δ]; linarith
    let L' : ℝ≥0 := ⟨M.toReal - δ, hL'_pos_r.le⟩
    have hL'_lt : (L' : ℝ≥0∞) < M := by
      rw [← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_toReal hM_ne_top]
      exact (ENNReal.ofReal_lt_ofReal_iff hM_toReal_pos).2 (sub_lt_self _ hδ_pos)
    let ε' : ℝ := ε / (2 * C)
    have hε'_pos : 0 < ε' := div_pos hε (by positivity)
    let m' : ℝ≥0 := ⟨m.toReal + ε', by positivity⟩
    have hm'_pos : 0 < m' := by change (0 : ℝ) < m.toReal + ε'; positivity
    have hm_gt : m < (m' : ℝ≥0∞) := by
      rw [← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_toReal hm_ne_top]
      exact (ENNReal.ofReal_lt_ofReal_iff hm'_pos).2 (lt_add_of_pos_right _ hε'_pos)
    have hk := hkey hL'_pos_r hm'_pos hL'_lt hm_gt
    have hδ_le : δ ≤ ε / 2 := min_le_right _ _
    have hCε' : C * ε' = ε / 2 := by dsimp only [ε']; field_simp [hC_pos.ne']
    calc M.toReal = (L' : ℝ) + δ := by rw [show (L' : ℝ) = M.toReal - δ from rfl]; ring
      _ ≤ C * (m' : ℝ) + δ := add_le_add hk le_rfl
      _ = C * m.toReal + C * ε' + δ := by rw [show (m' : ℝ) = m.toReal + ε' from rfl]; ring
      _ ≤ C * m.toReal + ε := by linarith
  have hpow_toReal : (M.toReal / m.toReal) ^ (q * (1 - 1 / p)) ≤ B / A := by
    have hp1 := Real.rpow_le_rpow (div_nonneg hM_toReal_pos.le hm_toReal_pos.le)
      ((div_le_iff₀ hm_toReal_pos).2 hM_le_Cm) hα.le
    dsimp only [C] at hp1
    rwa [← Real.rpow_mul (div_pos hB hA).le, one_div_mul_cancel hα.ne', Real.rpow_one] at hp1
  change (M / m) ^ (q * (1 - 1 / p)) ≤ ENNReal.ofReal (B / A)
  rw [← ENNReal.ofReal_toReal hM_ne_top, ← ENNReal.ofReal_toReal hm_ne_top,
    ← ENNReal.ofReal_div_of_pos hm_toReal_pos,
    ENNReal.ofReal_rpow_of_nonneg (div_nonneg hM_toReal_pos.le hm_toReal_pos.le) hα.le]
  exact ENNReal.ofReal_le_ofReal hpow_toReal

/-- Essential-supremum finiteness for an absolutely continuous measure admitting a `(p, q)`-frame
measure. -/
theorem thm3_14_essSup_ne_top {G : Type*} [AddCommGroup G] [TopologicalSpace G]
    [IsTopologicalAddGroup G] [SigmaCompactSpace G]
    [TopologicalSpace.MetrizableSpace G] [MeasurableSpace G] [BorelSpace G]
    [MeasurableSpace (PontryaginDual (Multiplicative G))]
    (μ_G : Measure G) [μ_G.IsAddHaarMeasure] {φ : G → ℝ≥0} (hφ_meas : Measurable φ)
    {p q : ℝ} {ν : Measure (PontryaginDual (Multiplicative G))}
    [IsFiniteMeasure (μ_G.withDensity (fun x ↦ (φ x : ℝ≥0∞)))]
    (hν : IsPQFrameMeasure p q (μ_G.withDensity (fun x ↦ (φ x : ℝ≥0∞))) ν) :
    essSup (fun x ↦ (φ x : ℝ≥0∞)) (μ_G.withDensity (fun x ↦ (φ x : ℝ≥0∞))) ≠ ⊤ := by
  let μ : Measure G := μ_G.withDensity (fun x ↦ (φ x : ℝ≥0∞))
  by_cases hμ0 : μ = 0
  · simp [μ, hμ0]
  obtain ⟨A, B, hAB⟩ := isPQFrameMeasure_iff.1 hν
  have h314 := thm3_14 μ_G hφ_meas hAB
  rcases isPQFrameMeasureWith_iff.1 hAB with ⟨hp, hq, _, _, _⟩
  have hα : 0 < q * (1 - 1 / p) :=
    mul_pos (by linarith) (sub_pos.2 ((div_lt_one (by linarith)).2 hp))
  have hm_ne_top := essInf_withDensity_coe_ne_top hμ0
  intro hM_top
  change essSup (fun x ↦ (φ x : ℝ≥0∞)) μ = ⊤ at hM_top
  change (essSup (fun x ↦ (φ x : ℝ≥0∞)) μ /
      essInf (fun x ↦ (φ x : ℝ≥0∞)) μ) ^ (q * (1 - 1 / p)) ≤ ENNReal.ofReal (B / A)
    at h314
  rw [hM_top, ENNReal.top_div_of_ne_top hm_ne_top, ENNReal.top_rpow_of_pos hα] at h314
  exact absurd h314 (not_le_of_gt ENNReal.ofReal_lt_top)

/-- Essential-infimum positivity for an absolutely continuous measure admitting a `(p, q)`-frame
measure. -/
theorem thm3_14_essInf_ne_zero {G : Type*} [AddCommGroup G] [TopologicalSpace G]
    [IsTopologicalAddGroup G] [SigmaCompactSpace G]
    [TopologicalSpace.MetrizableSpace G] [MeasurableSpace G] [BorelSpace G]
    [MeasurableSpace (PontryaginDual (Multiplicative G))]
    (μ_G : Measure G) [μ_G.IsAddHaarMeasure] {φ : G → ℝ≥0} (hφ_meas : Measurable φ)
    {p q : ℝ} {ν : Measure (PontryaginDual (Multiplicative G))}
    [IsFiniteMeasure (μ_G.withDensity (fun x ↦ (φ x : ℝ≥0∞)))]
    (hν : IsPQFrameMeasure p q (μ_G.withDensity (fun x ↦ (φ x : ℝ≥0∞))) ν) :
    essInf (fun x ↦ (φ x : ℝ≥0∞)) (μ_G.withDensity (fun x ↦ (φ x : ℝ≥0∞))) ≠ 0 := by
  let μ : Measure G := μ_G.withDensity (fun x ↦ (φ x : ℝ≥0∞))
  by_cases hμ0 : μ = 0
  · simp [μ, hμ0]
  obtain ⟨A, B, hAB⟩ := isPQFrameMeasure_iff.1 hν
  have h314 := thm3_14 μ_G hφ_meas hAB
  rcases isPQFrameMeasureWith_iff.1 hAB with ⟨hp, hq, _, _, _⟩
  have hα : 0 < q * (1 - 1 / p) :=
    mul_pos (by linarith) (sub_pos.2 ((div_lt_one (by linarith)).2 hp))
  have hM_ne_zero := essSup_withDensity_coe_ne_zero hφ_meas hμ0
  intro hm0
  change essInf (fun x ↦ (φ x : ℝ≥0∞)) μ = 0 at hm0
  change (essSup (fun x ↦ (φ x : ℝ≥0∞)) μ /
      essInf (fun x ↦ (φ x : ℝ≥0∞)) μ) ^ (q * (1 - 1 / p)) ≤ ENNReal.ofReal (B / A)
    at h314
  rw [hm0, ENNReal.div_zero hM_ne_zero, ENNReal.top_rpow_of_pos hα] at h314
  exact absurd h314 (not_le_of_gt ENNReal.ofReal_lt_top)

/-- Real-valued form of the uniformity inequality for an absolutely continuous measure admitting a
`(p, q)`-frame measure. -/
theorem thm3_14_toReal {G : Type*} [AddCommGroup G] [TopologicalSpace G] [IsTopologicalAddGroup G]
    [SigmaCompactSpace G] [TopologicalSpace.MetrizableSpace G] [MeasurableSpace G] [BorelSpace G]
    [MeasurableSpace (PontryaginDual (Multiplicative G))]
    (μ_G : Measure G) [μ_G.IsAddHaarMeasure] {φ : G → ℝ≥0} (hφ_meas : Measurable φ)
    {p q A B : ℝ} {ν : Measure (PontryaginDual (Multiplicative G))}
    [IsFiniteMeasure (μ_G.withDensity (fun x ↦ (φ x : ℝ≥0∞)))]
    (hν : IsPQFrameMeasureWith p q A B (μ_G.withDensity (fun x ↦ (φ x : ℝ≥0∞))) ν) :
    ((essSup (fun x ↦ (φ x : ℝ≥0∞)) (μ_G.withDensity (fun x ↦ (φ x : ℝ≥0∞)))).toReal /
        (essInf (fun x ↦ (φ x : ℝ≥0∞))
          (μ_G.withDensity (fun x ↦ (φ x : ℝ≥0∞)))).toReal) ^
        (q * (1 - 1 / p)) ≤
      B / A := by
  let μ : Measure G := μ_G.withDensity (fun x ↦ (φ x : ℝ≥0∞))
  rcases isPQFrameMeasureWith_iff.1 hν with ⟨hp, hq, hA, hAB, _⟩
  have hB : 0 < B := hA.trans_le hAB
  have hα : 0 < q * (1 - 1 / p) :=
    mul_pos (by linarith) (sub_pos.2 ((div_lt_one (by linarith)).2 hp))
  by_cases hμ0 : μ = 0
  · simp only [μ] at hμ0
    rw [hμ0, essSup_measure_zero, ENNReal.bot_eq_zero, ENNReal.toReal_zero, zero_div,
      Real.zero_rpow hα.ne']
    exact (div_pos hB hA).le
  have hM_ne := thm3_14_essSup_ne_top μ_G hφ_meas (isPQFrameMeasure_iff.2 ⟨A, B, hν⟩)
  have hm_ne0 := thm3_14_essInf_ne_zero μ_G hφ_meas (isPQFrameMeasure_iff.2 ⟨A, B, hν⟩)
  have hm_ne_top := essInf_withDensity_coe_ne_top hμ0
  have h314 := thm3_14 μ_G hφ_meas hν
  change (essSup (fun x ↦ (φ x : ℝ≥0∞)) μ /
      essInf (fun x ↦ (φ x : ℝ≥0∞)) μ) ^ (q * (1 - 1 / p)) ≤ ENNReal.ofReal (B / A)
    at h314
  have hm_pos : 0 < (essInf (fun x ↦ (φ x : ℝ≥0∞)) μ).toReal :=
    ENNReal.toReal_pos hm_ne0 hm_ne_top
  rw [← ENNReal.ofReal_toReal hM_ne, ← ENNReal.ofReal_toReal hm_ne_top,
    ← ENNReal.ofReal_div_of_pos hm_pos,
    ENNReal.ofReal_rpow_of_nonneg (div_nonneg ENNReal.toReal_nonneg hm_pos.le) hα.le] at h314
  exact (ENNReal.ofReal_le_ofReal_iff (div_pos hB hA).le).1 h314

end HaarUniformity

end Papers.arxiv_2103_14993

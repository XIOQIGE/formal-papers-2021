module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Freddy Delbaen, "Law of Large Numbers for
   Risk Measures", arXiv:2109.10612, https://arxiv.org/abs/2109.10612. Public domain dedication
   under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without
   warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications:
   formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2109_10612.ChoquetOrliczAndo

import Mathlib.MeasureTheory.Integral.Prod

/-!
# Choquet Integral Representation for Core Risk Measures

This module formalizes the Hardy–Littlewood quantile pairing inequality and the Choquet integral
representation from Section 4 (`lines 316, 318`) of Freddy Delbaen's
*Law of Large Numbers for Risk Measures* (`arXiv:2109.10612`):

1. **Hardy–Littlewood / quantile pairing inequality**
   (`integral_mul_quantile_le_of_mem_choquetScenarioSet`,
   `integral_mul_le_integral_distortionDeriv_mul_quantile`): For every $h \in \mathcal{S}_f(P)$ and
   $\xi \in L^\Psi(P)$, $\mathbb{E}[h\xi] \le \int_0^1 q_\xi(t)\,f'(t)\,dt$.
2. **Choquet integral representation** (`choquetRisk_eq_integral_quantile_mul_deriv`,
   `choquetLawRisk_eq_integral_quantile_mul_deriv`): On an atomless probability space, when
   $f' \in L^\Phi(0, 1)$ and $\xi \in L^\Psi(P)$ (no $\Delta_2$ condition required; see
   `ChoquetRyff.lean` for Ryff's theorem and closed convex hulls),
   $\rho_{\mathcal{S}_f}(\xi) = \int_0^1 q_\xi(t)\,f'(t)\,dt$.

## Main declarations

* `Papers.«arxiv-2109.10612».integral_mul_quantile_le_of_mem_choquetScenarioSet`
* `Papers.«arxiv-2109.10612».integral_mul_le_integral_distortionDeriv_mul_quantile`
* `Papers.«arxiv-2109.10612».choquetRisk_eq_integral_quantile_mul_deriv`
* `Papers.«arxiv-2109.10612».choquetLawRisk_eq_integral_quantile_mul_deriv`

## Source correspondence

* `main.tex`, Section 4 (`lines 316, 318`).

## Formalization notes

None.
-/

public noncomputable section

open Filter Function MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal NNReal

namespace Papers.arxiv_2109_10612

section ChoquetRepresentation

lemma integral_mul_quantile_le_of_bdd {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {f : ℝ → ℝ} (hf : IsConvexDistortion f)
    {h : Ω → ℝ} (hh : h ∈ (choquetScenarioSet P hf).densities)
    {ξ : Ω → ℝ} (hξ_meas : Measurable ξ) {M : ℝ} (hξ_bdd : ∀ ω, |ξ ω| ≤ M) :
    ∫ ω, h ω * ξ ω ∂P ≤
      ∫ t, (P.map ξ).quantile t * distortionDeriv f t ∂unitProbMeasure := by
  let S := choquetScenarioSet P hf
  have hh_int : Integrable h P := S.mem_L1 h hh
  let hpos : Ω → ℝ := fun ω ↦ max (hh_int.1.mk h ω) 0
  have hhpos_m : Measurable hpos := (hh_int.1.stronglyMeasurable_mk.measurable).max measurable_const
  have hhpos_ae : h =ᵐ[P] hpos := by
    filter_upwards [hh_int.1.ae_eq_mk, S.nonneg h hh] with ω hmk hnn
    change 0 ≤ h ω at hnn
    dsimp only [hpos]
    rw [← hmk, max_eq_left hnn]
  have hhpos_mem : hpos ∈ S.densities := S.mem_of_ae_eq hh hhpos_ae
  have hhpos_int : Integrable hpos P := S.mem_L1 hpos hhpos_mem
  have hhpos_nn : ∀ ω, 0 ≤ hpos ω := fun _ ↦ le_max_right _ _
  have hhpos_one : ∫ ω, hpos ω ∂P = 1 := S.integral_one hpos hhpos_mem
  have hhpos_core : ∀ A : Set Ω, MeasurableSet A → f (P.real A) ≤ ∫ ω in A, hpos ω ∂P :=
    fun A hA ↦ (mem_choquetScenarioSet_iff_without_nonneg P hf).mp hhpos_mem |>.2.2 A hA
  let M₀ : ℝ := max M 1
  have hM₀_pos : 0 < M₀ := by positivity
  have h2M₀_pos : 0 < 2 * M₀ := by positivity
  have hξ_shift : ∀ ω, 0 ≤ ξ ω + M₀ ∧ ξ ω + M₀ ≤ 2 * M₀ := by
    intro ω
    obtain ⟨hlo, hhi⟩ := abs_le.mp ((hξ_bdd ω).trans (le_max_left M 1))
    exact ⟨by linarith, by linarith⟩
  let q : ℝ → ℝ := (P.map ξ).quantile
  have hq_meas : Measurable q := Measure.measurable_quantile _
  have hq_shift : ∀ t ∈ Ioo (0 : ℝ) 1, 0 ≤ q t + M₀ ∧ q t + M₀ ≤ 2 * M₀ := by
    intro t ht
    have hlo : -M₀ ≤ q t := by
      refine le_of_forall_lt fun y hy ↦ ?_
      by_contra hq_le
      push Not at hq_le
      have hle_cdf := (Measure.quantile_le_iff (P.map ξ) ht.1 ht.2).mp hq_le
      rw [cdf_eq_real, Measure.real, Measure.map_apply hξ_meas measurableSet_Iic] at hle_cdf
      have hemp : ξ ⁻¹' Iic y = ∅ := by
        ext ω
        simp only [mem_preimage, mem_Iic, mem_empty_iff_false, iff_false, not_le]
        linarith [(hξ_shift ω).1]
      rw [hemp, measure_empty, ENNReal.toReal_zero] at hle_cdf
      linarith [ht.1]
    have hhi : q t ≤ M₀ := by
      rw [Measure.quantile_le_iff (P.map ξ) ht.1 ht.2, cdf_eq_real, Measure.real,
        Measure.map_apply hξ_meas measurableSet_Iic]
      have huniv : ξ ⁻¹' Iic M₀ = univ := by
        ext ω
        simp only [mem_preimage, mem_Iic, mem_univ, iff_true]
        have := (hξ_shift ω).2
        linarith
      rw [huniv, measure_univ, ENNReal.toReal_one]
      exact ht.2.le
    exact ⟨by linarith, by linarith⟩
  let μy : Measure ℝ := volume.restrict (Ioo (0 : ℝ) (2 * M₀))
  have : IsFiniteMeasure μy :=
    ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioo]; exact ENNReal.ofReal_lt_top⟩
  have hlc_left : ∫ ω, hpos ω * (ξ ω + M₀) ∂P =
      ∫ y, (∫ ω in {ω | y < ξ ω + M₀}, hpos ω ∂P) ∂μy := by
    let E : Set (Ω × ℝ) := {p : Ω × ℝ | p.2 < ξ p.1 + M₀}
    have hE_meas : MeasurableSet E :=
      measurableSet_lt measurable_snd ((hξ_meas.add measurable_const).comp measurable_fst)
    let F : Ω × ℝ → ℝ := fun p ↦ hpos p.1 * E.indicator (fun _ ↦ (1 : ℝ)) p
    have hF_meas : AEStronglyMeasurable F (P.prod μy) :=
      (hhpos_int.1.comp_fst).mul ((measurable_const.indicator hE_meas).aestronglyMeasurable)
    have hF_int : Integrable F (P.prod μy) := by
      refine (hhpos_int.comp_fst (ν := μy)).mono' hF_meas (Eventually.of_forall fun p ↦ ?_)
      rw [Real.norm_of_nonneg
        (mul_nonneg (hhpos_nn p.1) (indicator_nonneg (fun _ _ ↦ zero_le_one) _))]
      have hind1 : E.indicator (fun _ ↦ (1 : ℝ)) p ≤ 1 := by
        simp only [indicator]; split_ifs <;> norm_num
      exact (mul_le_mul_of_nonneg_left hind1 (hhpos_nn p.1)).trans_eq (mul_one _)
    have h1 := MeasureTheory.integral_prod F hF_int
    have h2 := MeasureTheory.integral_prod_symm F hF_int
    have h1_eval : (∫ ω, ∫ y, F (ω, y) ∂μy ∂P) = ∫ ω, hpos ω * (ξ ω + M₀) ∂P := by
      refine integral_congr_ae (Eventually.of_forall fun ω ↦ ?_)
      dsimp only [F]
      rw [MeasureTheory.integral_const_mul]
      have hind_eq : (fun y : ℝ ↦ E.indicator (fun _ ↦ (1 : ℝ)) (ω, y)) =
          (Iio (ξ ω + M₀)).indicator (fun _ ↦ (1 : ℝ)) := by
        ext y; simp only [E, indicator, mem_ofPred_eq, mem_Iio]
      rw [hind_eq, MeasureTheory.integral_indicator measurableSet_Iio,
        setIntegral_const, smul_eq_mul, mul_one]
      have hreal : μy.real (Iio (ξ ω + M₀)) = ξ ω + M₀ := by
        have hinter : Iio (ξ ω + M₀) ∩ Ioo (0 : ℝ) (2 * M₀) = Ioo (0 : ℝ) (ξ ω + M₀) := by
          ext y
          simp only [mem_inter_iff, mem_Iio, mem_Ioo]
          exact ⟨fun ⟨h1, h2, _⟩ ↦ ⟨h2, h1⟩,
            fun ⟨h1, h2⟩ ↦ ⟨h2, h1, h2.trans_le (hξ_shift ω).2⟩⟩
        rw [Measure.real, Measure.restrict_apply measurableSet_Iio, hinter, Real.volume_Ioo,
          sub_zero, ENNReal.toReal_ofReal (hξ_shift ω).1]
      rw [hreal]
    have h2_eval : (∫ y, ∫ ω, F (ω, y) ∂P ∂μy) =
        ∫ y, (∫ ω in {ω | y < ξ ω + M₀}, hpos ω ∂P) ∂μy := by
      refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
      have hind_eq : (fun ω : Ω ↦ F (ω, y)) =
          {ω : Ω | y < ξ ω + M₀}.indicator hpos := by
        ext ω
        by_cases hω : y < ξ ω + M₀
        · have hmem : (ω, y) ∈ E := hω
          simp [F, indicator_of_mem hmem, indicator_of_mem (show ω ∈ {ω | y < ξ ω + M₀} from hω)]
        · have hnmem : (ω, y) ∉ E := hω
          simp [F, indicator_of_notMem hnmem,
            indicator_of_notMem (show ω ∉ {ω | y < ξ ω + M₀} from hω)]
      dsimp only
      have hset : MeasurableSet {ω | y < ξ ω + M₀} :=
        measurableSet_lt measurable_const (hξ_meas.add measurable_const)
      rw [hind_eq, MeasureTheory.integral_indicator hset]
    rw [← h1_eval, ← h1, h2, h2_eval]
  have hlc_right : ∫ t, distortionDeriv f t * (q t + M₀) ∂unitProbMeasure =
      ∫ y, (∫ t in {t | y < q t + M₀}, distortionDeriv f t ∂unitProbMeasure) ∂μy := by
    let E : Set (ℝ × ℝ) := {p : ℝ × ℝ | p.2 < q p.1 + M₀}
    have hE_meas : MeasurableSet E :=
      measurableSet_lt measurable_snd ((hq_meas.add measurable_const).comp measurable_fst)
    let F : ℝ × ℝ → ℝ := fun p ↦ distortionDeriv f p.1 * E.indicator (fun _ ↦ (1 : ℝ)) p
    have hF_meas : AEStronglyMeasurable F (unitProbMeasure.prod μy) :=
      (hf.measurable_distortionDeriv.aestronglyMeasurable.comp_fst).mul
        ((measurable_const.indicator hE_meas).aestronglyMeasurable)
    have hF_int : Integrable F (unitProbMeasure.prod μy) := by
      refine (hf.integrable_distortionDeriv_unit.comp_fst (ν := μy)).mono' hF_meas
        (Eventually.of_forall fun p ↦ ?_)
      rw [Real.norm_of_nonneg
        (mul_nonneg (hf.distortionDeriv_nonneg p.1) (indicator_nonneg (fun _ _ ↦ zero_le_one) _))]
      have hind1 : E.indicator (fun _ ↦ (1 : ℝ)) p ≤ 1 := by
        simp only [indicator]; split_ifs <;> norm_num
      exact (mul_le_mul_of_nonneg_left hind1 (hf.distortionDeriv_nonneg p.1)).trans_eq (mul_one _)
    have h1 := MeasureTheory.integral_prod F hF_int
    have h2 := MeasureTheory.integral_prod_symm F hF_int
    have h1_eval : (∫ t, ∫ y, F (t, y) ∂μy ∂unitProbMeasure) =
        ∫ t, distortionDeriv f t * (q t + M₀) ∂unitProbMeasure := by
      rw [unitProbMeasure_def]
      refine setIntegral_congr_fun measurableSet_Ioo fun t ht ↦ ?_
      dsimp only [F]
      rw [MeasureTheory.integral_const_mul]
      have hind_eq : (fun y : ℝ ↦ E.indicator (fun _ ↦ (1 : ℝ)) (t, y)) =
          (Iio (q t + M₀)).indicator (fun _ ↦ (1 : ℝ)) := by
        ext y; simp only [E, indicator, mem_ofPred_eq, mem_Iio]
      rw [hind_eq, MeasureTheory.integral_indicator measurableSet_Iio,
        setIntegral_const, smul_eq_mul, mul_one]
      have hreal : μy.real (Iio (q t + M₀)) = q t + M₀ := by
        have hinter : Iio (q t + M₀) ∩ Ioo (0 : ℝ) (2 * M₀) = Ioo (0 : ℝ) (q t + M₀) := by
          ext y
          simp only [mem_inter_iff, mem_Iio, mem_Ioo]
          exact ⟨fun ⟨h1, h2, _⟩ ↦ ⟨h2, h1⟩,
            fun ⟨h1, h2⟩ ↦ ⟨h2, h1, h2.trans_le (hq_shift t ht).2⟩⟩
        rw [Measure.real, Measure.restrict_apply measurableSet_Iio, hinter, Real.volume_Ioo,
          sub_zero, ENNReal.toReal_ofReal (hq_shift t ht).1]
      rw [hreal]
    have h2_eval : (∫ y, ∫ t, F (t, y) ∂unitProbMeasure ∂μy) =
        ∫ y, (∫ t in {t | y < q t + M₀}, distortionDeriv f t ∂unitProbMeasure) ∂μy := by
      refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
      have hind_eq : (fun t : ℝ ↦ F (t, y)) =
          {t : ℝ | y < q t + M₀}.indicator (distortionDeriv f) := by
        ext t
        by_cases ht : y < q t + M₀
        · have hmem : (t, y) ∈ E := ht
          simp [F, indicator_of_mem hmem, indicator_of_mem (show t ∈ {t | y < q t + M₀} from ht)]
        · have hnmem : (t, y) ∉ E := ht
          simp [F, indicator_of_notMem hnmem,
            indicator_of_notMem (show t ∉ {t | y < q t + M₀} from ht)]
      dsimp only
      have hset : MeasurableSet {t | y < q t + M₀} :=
        measurableSet_lt measurable_const (hq_meas.add measurable_const)
      rw [hind_eq, MeasureTheory.integral_indicator hset]
    rw [← h1_eval, ← h1, h2, h2_eval]
  have hslice_le : ∀ y ∈ Ioo (0 : ℝ) (2 * M₀),
      (∫ ω in {ω | y < ξ ω + M₀}, hpos ω ∂P) ≤
        ∫ t in {t | y < q t + M₀}, distortionDeriv f t ∂unitProbMeasure := by
    intro y _
    let u : ℝ := P.real {ω | ξ ω ≤ y - M₀}
    have hu : u ∈ Icc (0 : ℝ) 1 := ⟨measureReal_nonneg, measureReal_le_one⟩
    have hleft_le : (∫ ω in {ω | y < ξ ω + M₀}, hpos ω ∂P) ≤ 1 - f u := by
      let A : Set Ω := {ω | ξ ω ≤ y - M₀}
      have hA : MeasurableSet A := measurableSet_le hξ_meas measurable_const
      have hAc : {ω | y < ξ ω + M₀} = Aᶜ := by
        ext ω; simp only [A, mem_ofPred_eq, mem_compl_iff, not_le]
        constructor <;> intro h <;> linarith
      have hadd : (∫ ω in A, hpos ω ∂P) + ∫ ω in Aᶜ, hpos ω ∂P = 1 := by
        rw [MeasureTheory.integral_add_compl hA hhpos_int, hhpos_one]
      have hcore := hhpos_core A hA
      rw [hAc]
      dsimp only [u]
      linarith
    have hright_eq : (∫ t in {t | y < q t + M₀}, distortionDeriv f t ∂unitProbMeasure) =
        1 - f u := by
      have hinter_eq : {t | y < q t + M₀} ∩ Ioo (0 : ℝ) 1 = Ioo u 1 := by
        ext t
        simp only [mem_inter_iff, mem_ofPred_eq, mem_Ioo]
        constructor
        · rintro ⟨hyq, ht0, ht1⟩
          refine ⟨?_, ht1⟩
          by_contra htu
          push Not at htu
          have hq_le : (P.map ξ).quantile t ≤ y - M₀ :=
            (Measure.quantile_le_iff (P.map ξ) ht0 ht1).mpr (by
              rw [cdf_eq_real, Measure.real, Measure.map_apply hξ_meas measurableSet_Iic]
              exact htu)
          linarith
        · rintro ⟨hut, ht1⟩
          have ht0 : 0 < t := lt_of_le_of_lt hu.1 hut
          refine ⟨?_, ht0, ht1⟩
          by_contra hq_le
          push Not at hq_le
          have hle_cdf :=
            (Measure.quantile_le_iff (P.map ξ) ht0 ht1).mp (by linarith : q t ≤ y - M₀)
          rw [cdf_eq_real, Measure.real, Measure.map_apply hξ_meas measurableSet_Iic] at hle_cdf
          dsimp only [u, Measure.real] at hut
          exact not_lt_of_ge hle_cdf hut
      have hmeas_q : MeasurableSet {t : ℝ | y < q t + M₀} :=
        measurableSet_lt measurable_const (hq_meas.add measurable_const)
      rw [unitProbMeasure_def, Measure.restrict_restrict hmeas_q, hinter_eq,
        hf.setIntegral_distortionDeriv_Ioo hu]
    linarith
  have hshift_le : ∫ ω, hpos ω * (ξ ω + M₀) ∂P ≤
      ∫ t, distortionDeriv f t * (q t + M₀) ∂unitProbMeasure := by
    rw [hlc_left, hlc_right]
    dsimp only [μy]
    refine setIntegral_mono_on ?_ ?_ measurableSet_Ioo hslice_le
    · have hdom : Integrable (fun _ : ℝ ↦ (1 : ℝ)) (volume.restrict (Ioo (0 : ℝ) (2 * M₀))) :=
        integrableOn_const (hs := by rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top)
      let G₁ : ℝ → Ω → ℝ := fun y ω ↦
        hpos ω * {r : ℝ × Ω | r.1 < ξ r.2 + M₀}.indicator (fun _ ↦ (1 : ℝ)) (y, ω)
      have hG₁_meas : Measurable (Function.uncurry G₁) :=
        (hhpos_m.comp measurable_snd).mul (measurable_const.indicator
          (measurableSet_lt measurable_fst ((hξ_meas.add measurable_const).comp measurable_snd)))
      have hmeas_int : Measurable (fun y : ℝ ↦ ∫ ω, G₁ y ω ∂P) :=
        hG₁_meas.stronglyMeasurable.integral_prod_right.measurable
      have heq_fn1 : (fun y : ℝ ↦ ∫ ω in {ω | y < ξ ω + M₀}, hpos ω ∂P) =
          fun y : ℝ ↦ ∫ ω, G₁ y ω ∂P := by
        ext y
        have hind : (fun ω : Ω ↦ G₁ y ω) = {ω | y < ξ ω + M₀}.indicator hpos := by
          ext ω
          by_cases hω : y < ξ ω + M₀ <;>
            simp [G₁, indicator_of_mem, indicator_of_notMem, hω]
        have hset : MeasurableSet {ω | y < ξ ω + M₀} :=
          measurableSet_lt measurable_const (hξ_meas.add measurable_const)
        rw [hind, MeasureTheory.integral_indicator hset]
      have hmeas_slice : Measurable (fun y : ℝ ↦ ∫ ω in {ω | y < ξ ω + M₀}, hpos ω ∂P) := by
        rwa [heq_fn1]
      refine hdom.mono' hmeas_slice.aestronglyMeasurable (Eventually.of_forall fun y ↦ ?_)
      have hset : MeasurableSet {ω | y < ξ ω + M₀} :=
        measurableSet_lt measurable_const (hξ_meas.add measurable_const)
      rw [Real.norm_of_nonneg (setIntegral_nonneg hset fun ω _ ↦ hhpos_nn ω), ← hhpos_one]
      exact setIntegral_le_integral hhpos_int (Eventually.of_forall hhpos_nn)
    · have hdom : Integrable (fun _ : ℝ ↦ (1 : ℝ)) (volume.restrict (Ioo (0 : ℝ) (2 * M₀))) :=
        integrableOn_const (hs := by rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top)
      let G₂ : ℝ → ℝ → ℝ := fun y t ↦
        distortionDeriv f t * {r : ℝ × ℝ | r.1 < q r.2 + M₀}.indicator (fun _ ↦ (1 : ℝ)) (y, t)
      have hG₂_meas : Measurable (Function.uncurry G₂) :=
        (hf.measurable_distortionDeriv.comp measurable_snd).mul (measurable_const.indicator
          (measurableSet_lt measurable_fst ((hq_meas.add measurable_const).comp measurable_snd)))
      have hmeas_int : Measurable (fun y : ℝ ↦ ∫ t, G₂ y t ∂unitProbMeasure) :=
        hG₂_meas.stronglyMeasurable.integral_prod_right.measurable
      have heq_fn2 :
          (fun y : ℝ ↦ ∫ t in {t | y < q t + M₀}, distortionDeriv f t ∂unitProbMeasure) =
            fun y : ℝ ↦ ∫ t, G₂ y t ∂unitProbMeasure := by
        ext y
        have hind : (fun t : ℝ ↦ G₂ y t) = {t | y < q t + M₀}.indicator (distortionDeriv f) := by
          ext t
          by_cases ht : y < q t + M₀ <;>
            simp [G₂, indicator_of_mem, indicator_of_notMem, ht]
        have hset : MeasurableSet {t | y < q t + M₀} :=
          measurableSet_lt measurable_const (hq_meas.add measurable_const)
        rw [hind, MeasureTheory.integral_indicator hset]
      have hmeas_slice :
          Measurable (fun y : ℝ ↦
            ∫ t in {t | y < q t + M₀}, distortionDeriv f t ∂unitProbMeasure) := by
        rwa [heq_fn2]
      refine hdom.mono' hmeas_slice.aestronglyMeasurable (Eventually.of_forall fun y ↦ ?_)
      have hset : MeasurableSet {t | y < q t + M₀} :=
        measurableSet_lt measurable_const (hq_meas.add measurable_const)
      rw [Real.norm_of_nonneg (setIntegral_nonneg hset fun t _ ↦ hf.distortionDeriv_nonneg t),
        ← hf.integral_distortionDeriv_unit]
      exact setIntegral_le_integral hf.integrable_distortionDeriv_unit
        (Eventually.of_forall hf.distortionDeriv_nonneg)
  have hprod_h : Integrable (fun ω ↦ hpos ω * ξ ω) P :=
    hhpos_int.mul_bdd hξ_meas.aestronglyMeasurable
      (Eventually.of_forall fun ω ↦ by rw [Real.norm_eq_abs]; exact hξ_bdd ω)
  have hprod_f : Integrable (fun t ↦ distortionDeriv f t * q t) unitProbMeasure := by
    refine hf.integrable_distortionDeriv_unit.mul_bdd (c := M₀) hq_meas.aestronglyMeasurable ?_
    rw [unitProbMeasure_def]
    refine ae_restrict_of_forall_mem measurableSet_Ioo fun t ht ↦ ?_
    rw [Real.norm_eq_abs, abs_le]
    obtain ⟨h1, h2⟩ := hq_shift t ht
    exact ⟨by linarith, by linarith⟩
  have hlhs_expand : ∫ ω, hpos ω * (ξ ω + M₀) ∂P = (∫ ω, hpos ω * ξ ω ∂P) + M₀ := by
    have heq : (fun ω ↦ hpos ω * (ξ ω + M₀)) = fun ω ↦ hpos ω * ξ ω + M₀ * hpos ω := by
      ext ω; ring
    rw [heq, integral_add hprod_h (hhpos_int.const_mul M₀), MeasureTheory.integral_const_mul,
      hhpos_one, mul_one]
  have hrhs_expand : ∫ t, distortionDeriv f t * (q t + M₀) ∂unitProbMeasure =
      (∫ t, distortionDeriv f t * q t ∂unitProbMeasure) + M₀ := by
    have heq : (fun t ↦ distortionDeriv f t * (q t + M₀)) =
        fun t ↦ distortionDeriv f t * q t + M₀ * distortionDeriv f t := by
      ext t; ring
    rw [heq, integral_add hprod_f (hf.integrable_distortionDeriv_unit.const_mul M₀),
      MeasureTheory.integral_const_mul, hf.integral_distortionDeriv_unit, mul_one]
  rw [hlhs_expand, hrhs_expand] at hshift_le
  have hcongr_h : ∫ ω, h ω * ξ ω ∂P = ∫ ω, hpos ω * ξ ω ∂P :=
    integral_congr_ae (hhpos_ae.mono fun ω hω ↦ by simp [hω])
  have hcomm_f : ∫ t, q t * distortionDeriv f t ∂unitProbMeasure =
      ∫ t, distortionDeriv f t * q t ∂unitProbMeasure :=
    integral_congr_ae (Eventually.of_forall fun t ↦ mul_comm _ _)
  rw [hcongr_h, hcomm_f]
  linarith

private lemma quantile_trunc_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {ξ : Ω → ℝ} (hξ_meas : Measurable ξ) (N : ℕ)
    {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    (P.map (fun ω ↦ max (-(N : ℝ)) (min (N : ℝ) (ξ ω)))).quantile t =
      max (-(N : ℝ)) (min (N : ℝ) ((P.map ξ).quantile t)) := by
  let φ : ℝ → ℝ := fun x ↦ max (-(N : ℝ)) (min (N : ℝ) x)
  have hφ_meas : Measurable φ := measurable_const.max (measurable_const.min measurable_id)
  have hN_nn : -(N : ℝ) ≤ (N : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) N]
  refine le_antisymm ?_ ?_
  · have hcomp_eq : (fun ω ↦ max (-(N : ℝ)) (min (N : ℝ) (ξ ω))) = φ ∘ ξ := rfl
    rw [hcomp_eq, Measure.quantile_le_iff _ ht.1 ht.2, cdf_eq_real, Measure.real,
      Measure.map_apply (hφ_meas.comp hξ_meas) measurableSet_Iic]
    rcases le_or_gt (N : ℝ) ((P.map ξ).quantile t) with hgeN | hltN
    · have hmax_eq : φ ((P.map ξ).quantile t) = (N : ℝ) := by
        dsimp only [φ]
        rw [min_eq_left hgeN, max_eq_right hN_nn]
      have huniv : (φ ∘ ξ) ⁻¹' Iic (φ ((P.map ξ).quantile t)) = univ := by
        ext ω
        simp only [Function.comp_apply, mem_preimage, mem_Iic, mem_univ, iff_true, hmax_eq]
        dsimp only [φ]
        exact max_le hN_nn (min_le_left _ _)
      rw [huniv, measure_univ, ENNReal.toReal_one]
      exact ht.2.le
    · have hφ_ge_q : (P.map ξ).quantile t ≤ φ ((P.map ξ).quantile t) := by
        dsimp only [φ]
        rw [min_eq_right hltN.le]
        exact le_max_right _ _
      have hcdf_ge := (Measure.quantile_le_iff (P.map ξ) ht.1 ht.2).mp hφ_ge_q
      rw [cdf_eq_real, Measure.real, Measure.map_apply hξ_meas measurableSet_Iic] at hcdf_ge
      have hsub : ξ ⁻¹' Iic (φ ((P.map ξ).quantile t)) ⊆
          (φ ∘ ξ) ⁻¹' Iic (φ ((P.map ξ).quantile t)) := by
        intro ω hω
        simp only [mem_preimage, mem_Iic, Function.comp_apply] at hω ⊢
        dsimp only [φ]
        exact max_le (le_max_left _ _) ((min_le_right _ _).trans hω)
      have hmono := ENNReal.toReal_mono (measure_ne_top P _) (measure_mono hsub)
      exact hcdf_ge.trans hmono
  · by_contra hlt
    push Not at hlt
    have hcomp_eq : (fun ω ↦ max (-(N : ℝ)) (min (N : ℝ) (ξ ω))) = φ ∘ ξ := rfl
    rw [hcomp_eq] at hlt
    have hle_cdf := (Measure.quantile_le_iff (P.map (φ ∘ ξ)) ht.1 ht.2).mp le_rfl
    rw [cdf_eq_real, Measure.real,
      Measure.map_apply (hφ_meas.comp hξ_meas) measurableSet_Iic] at hle_cdf
    have hlt_N : (P.map (φ ∘ ξ)).quantile t < (N : ℝ) :=
      lt_of_lt_of_le hlt (max_le hN_nn (min_le_left _ _))
    have hge_negN : -(N : ℝ) ≤ (P.map (φ ∘ ξ)).quantile t := by
      refine le_of_forall_lt fun y hy ↦ ?_
      by_contra hq_le
      push Not at hq_le
      have hle2 := (Measure.quantile_le_iff (P.map (φ ∘ ξ)) ht.1 ht.2).mp hq_le
      rw [cdf_eq_real, Measure.real,
        Measure.map_apply (hφ_meas.comp hξ_meas) measurableSet_Iic] at hle2
      have hemp : (φ ∘ ξ) ⁻¹' Iic y = ∅ := by
        ext ω
        simp only [Function.comp_apply, mem_preimage, mem_Iic, mem_empty_iff_false, iff_false,
          not_le]
        exact hy.trans_le (le_max_left _ _)
      rw [hemp, measure_empty, ENNReal.toReal_zero] at hle2
      linarith [ht.1]
    have hpre_eq : (φ ∘ ξ) ⁻¹' Iic ((P.map (φ ∘ ξ)).quantile t) =
        ξ ⁻¹' Iic ((P.map (φ ∘ ξ)).quantile t) := by
      ext ω
      simp only [Function.comp_apply, mem_preimage, mem_Iic, φ, max_le_iff, min_le_iff]
      constructor
      · rintro ⟨_, h | h⟩
        · linarith
        · exact h
      · intro h
        exact ⟨hge_negN, Or.inr h⟩
    rw [hpre_eq] at hle_cdf
    have hq_le := (Measure.quantile_le_iff (P.map ξ) ht.1 ht.2).mpr (by
      rwa [cdf_eq_real, Measure.real, Measure.map_apply hξ_meas measurableSet_Iic])
    have hφ_le : φ ((P.map ξ).quantile t) ≤ (P.map (φ ∘ ξ)).quantile t := by
      dsimp only [φ]
      exact max_le hge_negN ((min_le_right _ _).trans hq_le)
    linarith

/-- **Hardy–Littlewood / quantile pairing inequality (`line 318`)**:
For every $h \in \mathcal{S}_f(P)$ and every measurable $\xi \in L^\Psi(P)$ (where
$f' \in L^\Phi(0, 1)$), $\mathbb{E}[h\xi] \le \int_0^1 q_\xi(t)\,f'(t)\,dt$. -/
theorem integral_mul_quantile_le_of_mem_choquetScenarioSet {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {f : ℝ → ℝ} (hf : IsConvexDistortion f)
    {Φ : ℝ → ℝ} (hΦ : IsNFunction Φ)
    (hf' : MemOrlicz (toYoungFunction Φ) (distortionDeriv f) unitProbMeasure)
    {h : Ω → ℝ} (hh : h ∈ (choquetScenarioSet P hf).densities)
    {ξ : Ω → ℝ} (hξ_meas : Measurable ξ)
    (hξ : MemOrlicz (toYoungFunction (nComplement Φ)) ξ P) :
    ∫ ω, h ω * ξ ω ∂P ≤
      ∫ t, (P.map ξ).quantile t * distortionDeriv f t ∂unitProbMeasure := by
  let S := choquetScenarioSet P hf
  have hS_orlicz := choquetScenarioSet_inOrlicz_of_memOrlicz (P := P) hf hΦ hf'
  rw [ScenarioSet.inOrlicz_iff] at hS_orlicz
  have hh_orlicz : MemOrlicz (toYoungFunction Φ) h P := hS_orlicz h hh
  have hq_meas : Measurable (P.map ξ).quantile := Measure.measurable_quantile _
  have hq_orlicz :
      MemOrlicz (toYoungFunction (nComplement Φ)) (P.map ξ).quantile unitProbMeasure := by
    have hpres : unitProbMeasure.map (P.map ξ).quantile = P.map ξ := by
      rw [unitProbMeasure_def]
      exact Measure.map_quantile_volume_Ioo (P.map ξ)
    rw [memOrlicz_iff] at hξ ⊢
    refine ⟨hq_meas.aestronglyMeasurable, ?_⟩
    have h1 := hξ.2
    have hlint_eq : ∀ c : ℝ≥0,
        ∫⁻ t, toYoungFunction (nComplement Φ) (‖(P.map ξ).quantile t‖₊ / c) ∂unitProbMeasure =
          ∫⁻ ω, toYoungFunction (nComplement Φ) (‖ξ ω‖₊ / c) ∂P := by
      intro c
      have hm1 : Measurable (fun x : ℝ ↦
          toYoungFunction (nComplement Φ) (‖x‖₊ / c)) :=
        hΦ.nComplement.isYoungFunction.measurable.comp (measurable_nnNorm.div_const c)
      calc ∫⁻ t, toYoungFunction (nComplement Φ) (‖(P.map ξ).quantile t‖₊ / c) ∂unitProbMeasure
          = ∫⁻ x, toYoungFunction (nComplement Φ) (‖x‖₊ / c)
              ∂(unitProbMeasure.map (P.map ξ).quantile) :=
            (lintegral_map hm1 hq_meas).symm
        _ = ∫⁻ x, toYoungFunction (nComplement Φ) (‖x‖₊ / c) ∂(P.map ξ) := by rw [hpres]
        _ = ∫⁻ ω, toYoungFunction (nComplement Φ) (‖ξ ω‖₊ / c) ∂P := lintegral_map hm1 hξ_meas
    rw [eLuxemburgNorm_def] at h1 ⊢
    simp only [hlint_eq]
    exact h1
  let trunc : ℕ → ℝ → ℝ := fun N x ↦ max (-(N : ℝ)) (min (N : ℝ) x)
  have htrunc_meas : ∀ N, Measurable (trunc N) := fun N ↦
    measurable_const.max (measurable_const.min measurable_id)
  have htrunc_bdd : ∀ (N : ℕ) (x : ℝ), |trunc N x| ≤ (N : ℝ) := by
    intro N x
    dsimp only [trunc]
    rw [abs_le]
    refine ⟨le_max_left _ _, max_le ?_ (min_le_left _ _)⟩
    linarith [Nat.cast_nonneg (α := ℝ) N]
  have htrunc_abs_le : ∀ (N : ℕ) (x : ℝ), |trunc N x| ≤ |x| := by
    intro N x
    dsimp only [trunc]
    have hN0 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
    rcases lt_or_ge x (-(N : ℝ)) with hlt | hge
    · rw [min_eq_right (by linarith), max_eq_left hlt.le,
        abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]
      linarith
    · rcases le_or_gt x (N : ℝ) with hle | hgt
      · rw [min_eq_right hle, max_eq_right hge]
      · rw [min_eq_left hgt.le, max_eq_right (by linarith),
          abs_of_nonneg hN0, abs_of_nonneg (by linarith)]
        linarith
  have htrunc_tend : ∀ x : ℝ, Tendsto (fun N : ℕ ↦ trunc N x) atTop (𝓝 x) := by
    intro x
    obtain ⟨N₀, hN₀⟩ := exists_nat_ge |x|
    refine tendsto_atTop_of_eventually_const (i₀ := N₀) fun N hN ↦ ?_
    obtain ⟨hlo, hhi⟩ := abs_le.mp (hN₀.trans (Nat.cast_le.mpr hN))
    dsimp only [trunc]
    rw [min_eq_right hhi, max_eq_right hlo]
  have hh_abs_orlicz : MemOrlicz (toYoungFunction Φ) (fun ω ↦ |h ω|) P := by
    rw [memOrlicz_iff]
    refine ⟨hh_orlicz.aestronglyMeasurable.norm, ?_⟩
    simpa [eLuxemburgNorm_def] using hh_orlicz.eLuxemburgNorm_lt_top
  have hξ_abs_orlicz : MemOrlicz (toYoungFunction (nComplement Φ)) (fun ω ↦ |ξ ω|) P := by
    rw [memOrlicz_iff]
    refine ⟨hξ.aestronglyMeasurable.norm, ?_⟩
    simpa [eLuxemburgNorm_def] using hξ.eLuxemburgNorm_lt_top
  have hq_abs_orlicz : MemOrlicz (toYoungFunction (nComplement Φ))
      (fun t ↦ |(P.map ξ).quantile t|) unitProbMeasure := by
    rw [memOrlicz_iff]
    refine ⟨hq_orlicz.aestronglyMeasurable.norm, ?_⟩
    simpa [eLuxemburgNorm_def] using hq_orlicz.eLuxemburgNorm_lt_top
  have hf'_abs_orlicz :
      MemOrlicz (toYoungFunction Φ) (fun t ↦ |distortionDeriv f t|) unitProbMeasure := by
    rw [memOrlicz_iff]
    refine ⟨hf'.aestronglyMeasurable.norm, ?_⟩
    simpa [eLuxemburgNorm_def] using hf'.eLuxemburgNorm_lt_top
  have hdom_h : Integrable (fun ω ↦ |h ω| * |ξ ω|) P :=
    (integrable_mul_of_memOrlicz_nComplement hΦ hh_abs_orlicz hξ_abs_orlicz).1
  have hdom_f : Integrable (fun t ↦ |(P.map ξ).quantile t| * |distortionDeriv f t|)
      unitProbMeasure :=
    (integrable_mul_of_memOrlicz_nComplement hΦ hf'_abs_orlicz hq_abs_orlicz).1.congr
      (Eventually.of_forall fun t ↦ mul_comm _ _)
  have htend_lhs : Tendsto (fun N : ℕ ↦ ∫ ω, h ω * trunc N (ξ ω) ∂P) atTop
      (𝓝 (∫ ω, h ω * ξ ω ∂P)) := by
    refine tendsto_integral_of_dominated_convergence (fun ω ↦ |h ω| * |ξ ω|)
      (fun N ↦ (S.mem_L1 h hh).1.mul ((htrunc_meas N).comp hξ_meas).aestronglyMeasurable)
      hdom_h
      (fun N ↦ Eventually.of_forall fun ω ↦ ?_)
      (Eventually.of_forall fun ω ↦ (tendsto_const_nhds.mul (htrunc_tend (ξ ω))))
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul_of_nonneg_left (htrunc_abs_le N (ξ ω)) (abs_nonneg _)
  have htend_rhs :
      Tendsto (fun N : ℕ ↦ ∫ t, (P.map (fun ω ↦ trunc N (ξ ω))).quantile t *
        distortionDeriv f t ∂unitProbMeasure) atTop
      (𝓝 (∫ t, (P.map ξ).quantile t * distortionDeriv f t ∂unitProbMeasure)) := by
    have hcongr_n : ∀ N : ℕ,
        (∫ t, (P.map (fun ω ↦ trunc N (ξ ω))).quantile t * distortionDeriv f t ∂unitProbMeasure) =
          ∫ t, trunc N ((P.map ξ).quantile t) * distortionDeriv f t ∂unitProbMeasure := by
      intro N
      rw [unitProbMeasure_def]
      refine setIntegral_congr_fun measurableSet_Ioo fun t ht ↦ ?_
      rw [quantile_trunc_eq hξ_meas N ht]
    simp_rw [hcongr_n]
    refine tendsto_integral_of_dominated_convergence
      (fun t ↦ |(P.map ξ).quantile t| * |distortionDeriv f t|)
      (fun N ↦
        (((htrunc_meas N).comp hq_meas).mul hf.measurable_distortionDeriv).aestronglyMeasurable)
      hdom_f
      (fun N ↦ Eventually.of_forall fun t ↦ ?_)
      (Eventually.of_forall fun t ↦ (htrunc_tend ((P.map ξ).quantile t)).mul tendsto_const_nhds)
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul_of_nonneg_right (htrunc_abs_le N ((P.map ξ).quantile t)) (abs_nonneg _)
  refine le_of_tendsto_of_tendsto htend_lhs htend_rhs (Eventually.of_forall fun N ↦ ?_)
  exact integral_mul_quantile_le_of_bdd hf hh ((htrunc_meas N).comp hξ_meas)
    fun ω ↦ htrunc_bdd N (ξ ω)

/-- Monotone pairing inequality on `((0, 1), unitProbMeasure)`: for every `h ∈ choquetScenarioSet`
and every nondecreasing measurable `q ∈ L^\Psi(0, 1)`,
$\int_0^1 h(t)\,q(t)\,dt \le \int_0^1 q(t)\,f'(t)\,dt$. -/
theorem integral_mul_le_integral_distortionDeriv_mul_quantile
    {f : ℝ → ℝ} (hf : IsConvexDistortion f) {Φ : ℝ → ℝ} (hΦ : IsNFunction Φ)
    (hf' : MemOrlicz (toYoungFunction Φ) (distortionDeriv f) unitProbMeasure)
    {h : ℝ → ℝ} (hh : h ∈ (choquetScenarioSet unitProbMeasure hf).densities)
    {q : ℝ → ℝ} (hq_meas : Measurable q) (hq_mono : MonotoneOn q (Ioo (0 : ℝ) 1))
    (hq : MemOrlicz (toYoungFunction (nComplement Φ)) q unitProbMeasure) :
    ∫ t, h t * q t ∂unitProbMeasure ≤
      ∫ t, q t * distortionDeriv f t ∂unitProbMeasure := by
  have hle := integral_mul_quantile_le_of_mem_choquetScenarioSet hf hΦ hf' hh hq_meas hq
  have hae : (unitProbMeasure.map q).quantile =ᵐ[unitProbMeasure] q := by
    rw [unitProbMeasure_def]
    exact Measure.quantile_map_volume_Ioo_ae hq_mono
  have hcongr : ∫ t, (unitProbMeasure.map q).quantile t * distortionDeriv f t ∂unitProbMeasure =
      ∫ t, q t * distortionDeriv f t ∂unitProbMeasure :=
    integral_congr_ae (hae.mono fun t ht ↦ by simp [ht])
  rwa [hcongr] at hle

/-- **Delbaen Section 4 (`line 318`, Choquet integral representation of $\rho_{\mathcal{S}_f}$)**:
On an atomless probability space `(Ω, P)`, for every measurable `ξ ∈ L^\Psi(P)` (with
`f' ∈ L^\Phi(0, 1)`),
$$\rho_{\mathcal{S}_f}(\xi) = \int_0^1 q_\xi(t)\,f'(t)\,dt.$$ -/
theorem choquetRisk_eq_integral_quantile_mul_deriv {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] [IsAtomless P]
    {f : ℝ → ℝ} (hf : IsConvexDistortion f) {Φ : ℝ → ℝ} (hΦ : IsNFunction Φ)
    (hf' : MemOrlicz (toYoungFunction Φ) (distortionDeriv f) unitProbMeasure)
    {ξ : Ω → ℝ} (hξ_meas : Measurable ξ)
    (hξ_orlicz : MemOrlicz (toYoungFunction (nComplement Φ)) ξ P) :
    (choquetScenarioSet P hf).risk ξ =
      ∫ t, (P.map ξ).quantile t * distortionDeriv f t ∂unitProbMeasure := by
  let S := choquetScenarioSet P hf
  obtain ⟨U, hU, -, hU_map, hξ_ae⟩ := IsAtomless.exists_uniform_quantile_ae_eq P hξ_meas
  rw [← unitProbMeasure_def] at hU_map
  let hξ : Ω → ℝ := distortionDeriv f ∘ U
  have hhξ_nn : ∀ᵐ ω ∂P, 0 ≤ hξ ω :=
    Eventually.of_forall fun ω ↦ hf.distortionDeriv_nonneg (U ω)
  have hhξ_mem : hξ ∈ S.densities := by
    rw [mem_choquetScenarioSet_iff_convex_dominance hf hhξ_nn]
    intro β _ hβ_f
    rw [← hU_map] at hβ_f ⊢
    have hβ_h : Integrable (fun ω ↦ β (distortionDeriv f (U ω))) P :=
      (integrable_map_measure hβ_f.1 hU.aemeasurable).mp hβ_f
    have hmap_int : ∫ t, β (distortionDeriv f t) ∂(P.map U) =
        ∫ ω, β (distortionDeriv f (U ω)) ∂P :=
      integral_map hU.aemeasurable hβ_f.1
    dsimp only [hξ, Function.comp_def]
    exact ⟨hβ_h, hmap_int.symm.le⟩
  have hprod_unit_int : Integrable (fun t ↦ (P.map ξ).quantile t * distortionDeriv f t)
      unitProbMeasure := by
    have hq_orlicz : MemOrlicz (toYoungFunction (nComplement Φ))
        (P.map ξ).quantile unitProbMeasure := by
      refine (memOrlicz_comp_map_iff hU hU_map hΦ.nComplement (Measure.measurable_quantile _)).mp ?_
      rw [memOrlicz_iff] at hξ_orlicz ⊢
      refine ⟨((Measure.measurable_quantile _).comp hU).aestronglyMeasurable, ?_⟩
      have h1 := hξ_orlicz.2
      rw [eLuxemburgNorm_def] at h1 ⊢
      have hae_lint : ∀ c : ℝ≥0,
          ∫⁻ ω, toYoungFunction (nComplement Φ) (‖((P.map ξ).quantile ∘ U) ω‖₊ / c) ∂P =
            ∫⁻ ω, toYoungFunction (nComplement Φ) (‖ξ ω‖₊ / c) ∂P := by
        intro c
        refine lintegral_congr_ae (hξ_ae.mono fun ω hω ↦ ?_)
        simp [hω]
      simp only [hae_lint]
      exact h1
    exact (integrable_mul_of_memOrlicz_nComplement hΦ hf' hq_orlicz).1.congr
      (Eventually.of_forall fun t ↦ mul_comm _ _)
  have hattain : ∫ ω, ξ ω * hξ ω ∂P =
      ∫ t, (P.map ξ).quantile t * distortionDeriv f t ∂unitProbMeasure := by
    have h1 : ∫ ω, ξ ω * hξ ω ∂P =
        ∫ ω, ((P.map ξ).quantile (U ω)) * (distortionDeriv f (U ω)) ∂P :=
      integral_congr_ae (hξ_ae.mono fun ω hω ↦ by simp [hξ, hω])
    rw [h1, ← hU_map]
    rw [← hU_map] at hprod_unit_int
    exact (integral_map hU.aemeasurable hprod_unit_int.1).symm
  have hbdd : BddAbove ((fun h ↦ ∫ ω, ξ ω * h ω ∂P) '' S.densities) := by
    refine ⟨∫ t, (P.map ξ).quantile t * distortionDeriv f t ∂unitProbMeasure, ?_⟩
    rintro _ ⟨h, hh, rfl⟩
    dsimp only
    have hcomm : ∫ ω, ξ ω * h ω ∂P = ∫ ω, h ω * ξ ω ∂P :=
      integral_congr_ae (Eventually.of_forall fun ω ↦ mul_comm _ _)
    rw [hcomm]
    exact integral_mul_quantile_le_of_mem_choquetScenarioSet hf hΦ hf' hh hξ_meas hξ_orlicz
  refine le_antisymm ?_ ?_
  · rw [ScenarioSet.risk_def]
    refine csSup_le (S.nonempty.image _) ?_
    rintro _ ⟨h, hh, rfl⟩
    dsimp only
    have hcomm : ∫ ω, ξ ω * h ω ∂P = ∫ ω, h ω * ξ ω ∂P :=
      integral_congr_ae (Eventually.of_forall fun ω ↦ mul_comm _ _)
    rw [hcomm]
    exact integral_mul_quantile_le_of_mem_choquetScenarioSet hf hΦ hf' hh hξ_meas hξ_orlicz
  · rw [ScenarioSet.risk_def, ← hattain]
    exact le_csSup hbdd ⟨hξ, hhξ_mem, rfl⟩

/-- Law-invariant Choquet integral representation: for any `μ : ProbabilityMeasure ℝ` with
`μ.quantile ∈ L^\Psi(0, 1)`, $\rho_{\mathcal{S}_f}(\mu) = \int_0^1 q_\mu(t)\,f'(t)\,dt$. -/
theorem choquetLawRisk_eq_integral_quantile_mul_deriv {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] [IsAtomless P]
    {f : ℝ → ℝ} (hf : IsConvexDistortion f) {Φ : ℝ → ℝ} (hΦ : IsNFunction Φ)
    (hf' : MemOrlicz (toYoungFunction Φ) (distortionDeriv f) unitProbMeasure)
    (μ : ProbabilityMeasure ℝ)
    (hq : MemOrlicz (toYoungFunction (nComplement Φ)) (μ : Measure ℝ).quantile unitProbMeasure) :
    (choquetScenarioSet P hf).lawRisk μ =
      ∫ t, (μ : Measure ℝ).quantile t * distortionDeriv f t ∂unitProbMeasure := by
  obtain ⟨η, hη_meas, hη_map, hlaw_eq⟩ := (choquetScenarioSet P hf).lawRisk_exists_eq μ
  have hq_m : Measurable (μ : Measure ℝ).quantile := Measure.measurable_quantile _
  have hpres : unitProbMeasure.map (μ : Measure ℝ).quantile = (μ : Measure ℝ) := by
    rw [unitProbMeasure_def]
    exact Measure.map_quantile_volume_Ioo _
  have hη_orlicz : MemOrlicz (toYoungFunction (nComplement Φ)) η P := by
    rw [memOrlicz_iff] at hq ⊢
    refine ⟨hη_meas.aestronglyMeasurable, ?_⟩
    have h1 := hq.2
    rw [eLuxemburgNorm_def] at h1 ⊢
    have hlint_eq : ∀ c : ℝ≥0,
        ∫⁻ ω, toYoungFunction (nComplement Φ) (‖η ω‖₊ / c) ∂P =
          ∫⁻ t, toYoungFunction (nComplement Φ) (‖(μ : Measure ℝ).quantile t‖₊ / c)
            ∂unitProbMeasure := by
      intro c
      have hm1 : Measurable (fun x : ℝ ↦
          toYoungFunction (nComplement Φ) (‖x‖₊ / c)) :=
        hΦ.nComplement.isYoungFunction.measurable.comp (measurable_nnNorm.div_const c)
      calc ∫⁻ ω, toYoungFunction (nComplement Φ) (‖η ω‖₊ / c) ∂P
          = ∫⁻ x, toYoungFunction (nComplement Φ) (‖x‖₊ / c) ∂(P.map η) :=
            (lintegral_map hm1 hη_meas).symm
        _ = ∫⁻ x, toYoungFunction (nComplement Φ) (‖x‖₊ / c)
              ∂(unitProbMeasure.map (μ : Measure ℝ).quantile) := by rw [hη_map, hpres]
        _ = ∫⁻ t, toYoungFunction (nComplement Φ) (‖(μ : Measure ℝ).quantile t‖₊ / c)
              ∂unitProbMeasure := lintegral_map hm1 hq_m
    simp only [hlint_eq]
    exact h1
  rw [hlaw_eq, choquetRisk_eq_integral_quantile_mul_deriv hf hΦ hf' hη_meas hη_orlicz, hη_map]

end ChoquetRepresentation

end Papers.arxiv_2109_10612

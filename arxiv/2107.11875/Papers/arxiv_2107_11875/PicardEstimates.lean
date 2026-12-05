module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Georgy Chargaziya, Alexei Daletskii,
   "Stochastic differential equations in a scale of Hilbert spaces 2. Global solutions",
   arXiv:2107.11875, https://arxiv.org/abs/2107.11875. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2107_11875.PicardOperator
public import Papers.arxiv_2107_11875.Series

import PaperLib.Probability.VariationalSPDE.CylindricalWiener

/-!
# Generalized Lipschitz Contraction and Scale Compatibility of $\mathcal{T}$

This file formalizes the core contraction and scale-compatibility estimates from Section 3
of `arXiv:2107.11875v2` for the Picard integral operator $\mathcal{T}$ on
$\mathfrak{Z}_T^p$ (`2 ≤ p`):
- The $L^p$-moment contraction inequality Eq. (10)
  (`picardMap_integral_sub_norm_rpow_le`).
- The generalized Lipschitz norm estimate Eq. (11) from Theorem 8 (`picardMap_norm_sub_le`).
- Domain and codomain scale compatibility of $\mathcal{T}$ (`picardMap_embed_ae`,
  `embedProcess_picardMap_ae`).

## Main declarations

- `Papers.arxiv_2107_11875.picardMap_integral_sub_norm_rpow_le`,
  `Papers.arxiv_2107_11875.picardMap_norm_sub_le`,
  `Papers.arxiv_2107_11875.picardMap_embed_ae`,
  `Papers.arxiv_2107_11875.embedProcess_picardMap_ae`.

## Source correspondence

- Eq. (10): `picardMap_integral_sub_norm_rpow_le`.
- Eq. (11) (Theorem 8): `picardMap_norm_sub_le`.
- Scale compatibility of $\mathcal{T}$: `picardMap_embed_ae`, `embedProcess_picardMap_ae`.

## Formalization notes

None.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set Finset
open scoped NNReal ENNReal Topology

namespace Papers.arxiv_2107_11875

section PicardEstimates

variable {Ω κ ℋ : Type*} {mΩ : MeasurableSpace Ω}
  [NormedAddCommGroup ℋ] [InnerProductSpace ℝ ℋ] [CompleteSpace ℋ]
  [TopologicalSpace.SeparableSpace ℋ]
  {a b : ℝ} {X : NormedSpace.HilbertScale a b}

private lemma integrableOn_integral_norm_sub_rpow
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} [IsProbabilityMeasure P]
    {T t : ℝ≥0} (ht : t ≤ T) {p : ℝ} (hp : 1 ≤ p)
    {α : Set.Icc a b} {u₁ u₂ : ℝ≥0 → Ω → X.space α}
    (hu₁ : IsInProcessSpace ℱ P T p (X.space α) u₁)
    (hu₂ : IsInProcessSpace ℱ P T p (X.space α) u₂) :
    IntegrableOn (fun s : ℝ ↦ ∫ ω, ‖u₁ s.toNNReal ω - u₂ s.toNNReal ω‖ ^ p ∂P) (Set.Icc 0 t) := by
  have hp0 : 0 < p := by linarith
  have hsub_t : Set.Icc (0 : ℝ) t ⊆ Set.Icc (0 : ℝ) T :=
    Set.Icc_subset_Icc_right (NNReal.coe_le_coe.mpr ht)
  have hdiff := hu₁.sub hp hu₂
  have hdiff' := hdiff; rw [isInProcessSpace_def] at hdiff'; obtain ⟨hdiff_prog, _, _⟩ := hdiff'
  have hprog_p : IsStronglyProgressiveOn ℱ T (fun s ω ↦ ‖u₁ s ω - u₂ s ω‖ ^ p) := by
    intro r hr
    have hc : Continuous (fun v : X.space α ↦ ‖v‖ ^ p) :=
      continuous_norm.rpow_const fun _ ↦ Or.inr hp0.le
    exact hc.comp_stronglyMeasurable (hdiff_prog r hr)
  have hprod_T : StronglyMeasurable
      (Function.uncurry fun ω (s : ℝ) ↦
        (Set.Icc (0 : ℝ) T).indicator (fun s ↦ ‖u₁ s.toNNReal ω - u₂ s.toNNReal ω‖ ^ p) s) :=
    hprog_p.stronglyMeasurable_indicator_Icc.comp_measurable measurable_swap
  refine (integrableOn_const (C := processNorm P T p (fun s ω ↦ u₁ s ω - u₂ s ω) ^ p)
    (hs := measure_Icc_lt_top.ne)).mono' ?_ ?_
  · have hsm_T : AEStronglyMeasurable
        (fun s : ℝ ↦
          ∫ ω, (Set.Icc (0 : ℝ) T).indicator
            (fun s ↦ ‖u₁ s.toNNReal ω - u₂ s.toNNReal ω‖ ^ p) s ∂P)
        (volume : Measure ℝ) :=
      (hprod_T.integral_prod_left (μ := P)).aestronglyMeasurable
    have hsm : AEStronglyMeasurable
        (fun s : ℝ ↦
          ∫ ω, (Set.Icc (0 : ℝ) T).indicator
            (fun s ↦ ‖u₁ s.toNNReal ω - u₂ s.toNNReal ω‖ ^ p) s ∂P)
        (volume.restrict (Set.Icc (0 : ℝ) t)) :=
      hsm_T.mono_measure Measure.restrict_le_self
    refine hsm.congr ((ae_restrict_mem measurableSet_Icc).mono fun s hs ↦ ?_)
    dsimp only [Function.uncurry_apply_pair]
    rw [integral_congr_ae (Eventually.of_forall fun ω ↦ Set.indicator_of_mem (hsub_t hs) _)]
  · filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
    rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) p)]
    exact integral_norm_rpow_le_processNorm_rpow hp0 hdiff
      ((Real.toNNReal_le_iff_le_coe.mpr hs.2).trans ht)

private lemma swap_integral_Icc_norm_sub_rpow
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} [IsProbabilityMeasure P]
    {T t : ℝ≥0} (ht : t ≤ T) {p : ℝ} (hp : 1 ≤ p)
    {α : Set.Icc a b} {u₁ u₂ : ℝ≥0 → Ω → X.space α}
    (hu₁ : IsInProcessSpace ℱ P T p (X.space α) u₁)
    (hu₂ : IsInProcessSpace ℱ P T p (X.space α) u₂) :
    ∫ ω, (∫ s in Set.Icc (0 : ℝ) t, ‖u₁ s.toNNReal ω - u₂ s.toNNReal ω‖ ^ p) ∂P =
      ∫ s in Set.Icc (0 : ℝ) t, (∫ ω, ‖u₁ s.toNNReal ω - u₂ s.toNNReal ω‖ ^ p ∂P) := by
  have hp0 : 0 < p := by linarith
  have hdiff := hu₁.sub hp hu₂
  have hdiff' := hdiff
  rw [isInProcessSpace_def] at hdiff'
  obtain ⟨hdiff_prog, hdiff_mem, _⟩ := hdiff'
  have hprog_p : IsStronglyProgressiveOn ℱ T (fun s ω ↦ ‖u₁ s ω - u₂ s ω‖ ^ p) := by
    intro r hr
    exact (continuous_norm.rpow_const fun _ ↦ Or.inr hp0.le).comp_stronglyMeasurable
      (hdiff_prog r hr)
  have hprod_t : StronglyMeasurable
      (Function.uncurry fun ω (s : ℝ) ↦
        (Set.Icc (0 : ℝ) t).indicator (fun s ↦ ‖u₁ s.toNNReal ω - u₂ s.toNNReal ω‖ ^ p) s) := by
    have hsub_t : Set.Icc (0 : ℝ) t ⊆ Set.Icc (0 : ℝ) T :=
      Set.Icc_subset_Icc_right (NNReal.coe_le_coe.mpr ht)
    have hprod_T : StronglyMeasurable
        (Function.uncurry fun ω (s : ℝ) ↦
          (Set.Icc (0 : ℝ) T).indicator (fun s ↦ ‖u₁ s.toNNReal ω - u₂ s.toNNReal ω‖ ^ p) s) :=
      hprog_p.stronglyMeasurable_indicator_Icc.comp_measurable measurable_swap
    have heq : (Function.uncurry fun ω (s : ℝ) ↦
        (Set.Icc (0 : ℝ) t).indicator (fun s ↦ ‖u₁ s.toNNReal ω - u₂ s.toNNReal ω‖ ^ p) s) =
        Set.indicator {q : Ω × ℝ | q.2 ∈ Set.Icc (0 : ℝ) t}
          (Function.uncurry fun ω (s : ℝ) ↦
            (Set.Icc (0 : ℝ) T).indicator
              (fun s ↦ ‖u₁ s.toNNReal ω - u₂ s.toNNReal ω‖ ^ p) s) := by
      ext ⟨ω, s⟩
      by_cases hs : s ∈ Set.Icc (0 : ℝ) t
      · simp only [Function.uncurry_apply_pair, Set.indicator_of_mem hs,
          Set.indicator_of_mem (show (ω, s) ∈ {q : Ω × ℝ | q.2 ∈ Set.Icc (0 : ℝ) t} from hs),
          Set.indicator_of_mem (hsub_t hs)]
      · simp only [Function.uncurry_apply_pair, Set.indicator_of_notMem hs,
          Set.indicator_of_notMem (show (ω, s) ∉ {q : Ω × ℝ | q.2 ∈ Set.Icc (0 : ℝ) t} from hs)]
    rw [heq]
    exact hprod_T.indicator (measurableSet_Icc.preimage measurable_snd)
  have hprod_int : Integrable
      (Function.uncurry fun ω (s : ℝ) ↦
        (Set.Icc (0 : ℝ) t).indicator (fun s ↦ ‖u₁ s.toNNReal ω - u₂ s.toNNReal ω‖ ^ p) s)
      (P.prod volume) := by
    rw [integrable_prod_iff' hprod_t.aestronglyMeasurable]
    refine ⟨Eventually.of_forall fun s ↦ ?_, ?_⟩
    · by_cases hs : s ∈ Set.Icc (0 : ℝ) t
      · simp only [Function.uncurry_apply_pair, Set.indicator_of_mem hs]
        have h :=
          (hdiff_mem s.toNNReal
            ((Real.toNNReal_le_iff_le_coe.mpr hs.2).trans ht)).integrable_norm_rpow
            (ENNReal.ofReal_pos.mpr hp0).ne' ENNReal.ofReal_ne_top
        simpa only [ENNReal.toReal_ofReal hp0.le] using h
      · simp [Function.uncurry_apply_pair, Set.indicator_of_notMem hs]
    · dsimp only [Function.uncurry_apply_pair]
      have hcongr : (fun s : ℝ ↦ ∫ ω,
          ‖(Set.Icc (0 : ℝ) t).indicator (fun s ↦ ‖u₁ s.toNNReal ω - u₂ s.toNNReal ω‖ ^ p) s‖ ∂P) =
          (Set.Icc (0 : ℝ) t).indicator
            (fun s : ℝ ↦ ∫ ω, ‖u₁ s.toNNReal ω - u₂ s.toNNReal ω‖ ^ p ∂P) := by
        ext s
        by_cases hs : s ∈ Set.Icc (0 : ℝ) t
        · simp [Set.indicator_of_mem hs, Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) p)]
        · simp [Set.indicator_of_notMem hs]
      rw [hcongr, integrable_indicator_iff measurableSet_Icc]
      exact integrableOn_integral_norm_sub_rpow ht hp hu₁ hu₂
  have h1 := integral_integral_swap hprod_int
  conv_lhs at h1 =>
    arg 2; ext ω
    rw [integral_indicator measurableSet_Icc]
  have hrhs : (fun s : ℝ ↦
      ∫ ω, (Set.Icc (0 : ℝ) t).indicator (fun s ↦ ‖u₁ s.toNNReal ω - u₂ s.toNNReal ω‖ ^ p) s ∂P) =
      (Set.Icc (0 : ℝ) t).indicator
        (fun s : ℝ ↦ ∫ ω, ‖u₁ s.toNNReal ω - u₂ s.toNNReal ω‖ ^ p ∂P) := by
    ext s
    by_cases hs : s ∈ Set.Icc (0 : ℝ) t
    · simp [Set.indicator_of_mem hs]
    · simp [Set.indicator_of_notMem hs]
  rw [hrhs, integral_indicator measurableSet_Icc] at h1
  exact h1

private lemma integrableOn_drift_Icc
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} [IsProbabilityMeasure P]
    {T t : ℝ≥0} (ht : t ≤ T) {p q Lf : ℝ} (hp : 1 ≤ p)
    {f : ∀ {α β : Set.Icc a b}, α < β → X.space α → X.space β}
    (hf : NormedSpace.HasGeneralizedLipschitzConst X.toBanachScale X.toBanachScale q Lf f)
    {α β : Set.Icc a b} (hαβ : α < β) {v : ℝ≥0 → Ω → X.space α}
    (hv : IsInProcessSpace ℱ P T p (X.space α) v) :
    ∀ᵐ ω ∂P, IntegrableOn (fun s : ℝ ↦ f hαβ (v s.toNNReal ω)) (Set.Icc 0 t) := by
  have hp0 : 0 < p := by linarith
  have hp_ne0 : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.mpr hp0).ne'
  have hsub_t : Set.Icc (0 : ℝ) t ⊆ Set.Icc (0 : ℝ) T :=
    Set.Icc_subset_Icc_right (NNReal.coe_le_coe.mpr ht)
  have hfv := hv.comp_generalizedLipschitz hp hf hαβ
  obtain ⟨hfv_ae, _, _⟩ := process_rpow_integrable_Icc ht hp hfv
  have hfv' := hfv
  rw [isInProcessSpace_def] at hfv'
  obtain ⟨hfv_prog, _, _⟩ := hfv'
  filter_upwards [hfv_ae] with ω hω
  have hsm : AEStronglyMeasurable (fun s : ℝ ↦ f hαβ (v s.toNNReal ω))
      (volume.restrict (Set.Icc 0 t)) :=
    ((hfv_prog.stronglyMeasurable_indicator_Icc.comp_measurable
      (measurable_id.prodMk (measurable_const (a := ω)))).aestronglyMeasurable.mono_measure
      Measure.restrict_le_self).congr
      ((ae_restrict_mem measurableSet_Icc).mono fun s hs ↦ by
        simp only [Function.comp_apply, id_eq, Set.indicator_of_mem (hsub_t hs)])
  have hmemLp : MemLp (fun s : ℝ ↦ f hαβ (v s.toNNReal ω)) (ENNReal.ofReal p)
      (volume.restrict (Set.Icc 0 t)) :=
    (integrable_norm_rpow_iff hsm hp_ne0 ENNReal.ofReal_ne_top).mp
      (by rwa [ENNReal.toReal_ofReal hp0.le])
  have hp_ge1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal p := by
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal hp
  have _ : IsFiniteMeasure (volume.restrict (Set.Icc (0 : ℝ) t)) :=
    ⟨by simp [Real.volume_Icc]⟩
  exact memLp_one_iff_integrable.mp (hmemLp.mono_exponent hp_ge1)

/-- $L^p$-moment contraction along `[0, t]` (`2 ≤ p`) for the Picard integral operator
$\mathcal{T}$ with `L = max Lf LB`. -/
theorem picardMap_integral_sub_norm_rpow_le
    [∀ α, TopologicalSpace.SeparableSpace (X.space α)]
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {W : κ → ℝ≥0 → Ω → ℝ}
    (hW : IsNormalCylindricalBrownian ℱ W P)
    (e : HilbertBasis κ ℝ ℋ) (T : ℝ≥0) {p q Lf LB : ℝ} (hp : 2 ≤ p)
    {f : ∀ {α β : Set.Icc a b}, α < β → X.space α → X.space β}
    {B : ∀ {α β : Set.Icc a b}, α < β → X.space α →
      NormedSpace.HilbertSchmidtOperator ℋ (X.space β)}
    (hf : NormedSpace.HasGeneralizedLipschitzConst X.toBanachScale X.toBanachScale q Lf f)
    (hB : NormedSpace.HasGeneralizedLipschitzConst X.toBanachScale (X.hsScale ℋ) q LB B)
    {α₀ : Set.Icc a b} (u₀ : X.space α₀)
    {α β : Set.Icc a b} (hα₀ : α₀ ≤ β) (hαβ : α < β)
    {u₁ u₂ : ℝ≥0 → Ω → X.space α}
    (hu₁ : IsInProcessSpace ℱ P T p (X.space α) u₁)
    (hu₂ : IsInProcessSpace ℱ P T p (X.space α) u₂)
    {t : ℝ≥0} (ht : t ≤ T) :
    ∫ ω, ‖picardMap ℱ P W e T f B u₀ hα₀ hαβ u₁ t ω -
        picardMap ℱ P W e T f B u₀ hα₀ hαβ u₂ t ω‖ ^ p ∂P ≤
      picardLipConst p (max Lf LB) T / ((β : ℝ) - (α : ℝ)) ^ (p / q) *
        ∫ s in Set.Icc (0 : ℝ) t, (∫ ω, ‖u₁ s.toNNReal ω - u₂ s.toNNReal ω‖ ^ p ∂P) := by
  let _ : IsProbabilityMeasure P := hW.isProbabilityMeasure
  have hp0 : 0 < p := by linarith
  have hp1 : 1 ≤ p := by linarith
  have hp_ne0 : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.mpr hp0).ne'
  have hβα : 0 < (β : ℝ) - (α : ℝ) := sub_pos.mpr hαβ
  have hq : 0 < q := hf.q_pos
  let L : ℝ := max Lf LB
  have hL_pos : 0 < L := lt_of_lt_of_le hf.L_pos (le_max_left _ _)
  have hLf_le : Lf ≤ L := le_max_left _ _
  have hLB_le : LB ≤ L := le_max_right _ _
  have hu₁' := hu₁; rw [isInProcessSpace_def] at hu₁'; obtain ⟨hu₁_prog, _, _⟩ := hu₁'
  have hu₂' := hu₂; rw [isInProcessSpace_def] at hu₂'; obtain ⟨hu₂_prog, _, _⟩ := hu₂'
  have hdiff := hu₁.sub hp1 hu₂
  obtain ⟨hdiff_ae, hdiff_int, _⟩ := process_rpow_integrable_Icc ht hp1 hdiff
  have hsub_t : Set.Icc (0 : ℝ) t ⊆ Set.Icc (0 : ℝ) T :=
    Set.Icc_subset_Icc_right (NNReal.coe_le_coe.mpr ht)
  let I₁ := picardWienerIntegral ℱ P W e T B hαβ u₁
  let I₂ := picardWienerIntegral ℱ P W e T B hαβ u₂
  have hI₁ := isCylindricalHSWienerIntegral_picardWienerIntegral hW e T hp hB hαβ hu₁
  have hI₂ := isCylindricalHSWienerIntegral_picardWienerIntegral hW e T hp hB hαβ hu₂
  have hI_sub := hI₁.wSub hW hI₂
  have hfu₁ := hu₁.comp_generalizedLipschitz hp1 hf hαβ
  have hfu₂ := hu₂.comp_generalizedLipschitz hp1 hf hαβ
  have hfu1' := hfu₁; rw [isInProcessSpace_def] at hfu1'; obtain ⟨hf_prog1, hf_mem1, _⟩ := hfu1'
  have hfu2' := hfu₂; rw [isInProcessSpace_def] at hfu2'; obtain ⟨hf_prog2, hf_mem2, _⟩ := hfu2'
  have hf_ae1 := integrableOn_drift_Icc ht hp1 hf hαβ hu₁
  have hf_ae2 := integrableOn_drift_Icc ht hp1 hf hαβ hu₂
  let C_lip : ℝ := (L / ((β : ℝ) - (α : ℝ)) ^ (1 / q)) ^ p
  have hC_lip_nn : 0 ≤ C_lip := by positivity
  have hC_lip_eq : C_lip = L ^ p / ((β : ℝ) - (α : ℝ)) ^ (p / q) := by
    dsimp only [C_lip]
    rw [Real.div_rpow hL_pos.le (Real.rpow_nonneg hβα.le _),
      ← Real.rpow_mul hβα.le, one_div_mul_eq_div]
  have hdrift_int : Integrable
      (fun ω ↦ ‖driftIntegral f hαβ u₁ t ω - driftIntegral f hαβ u₂ t ω‖ ^ p) P := by
    have hsm : AEStronglyMeasurable
        (fun ω ↦ driftIntegral f hαβ u₁ t ω - driftIntegral f hαβ u₂ t ω) P := by
      simp only [driftIntegral_def]
      exact (((hf_prog1.stronglyMeasurable_setIntegral_Icc ht).mono (ℱ.le t)).sub
        ((hf_prog2.stronglyMeasurable_setIntegral_Icc ht).mono (ℱ.le t))).aestronglyMeasurable
    refine (hdiff_int.const_mul ((t : ℝ) ^ (p - 1) * C_lip)).mono'
      ((continuous_norm.rpow_const fun _ ↦ Or.inr hp0.le).comp_aestronglyMeasurable hsm) ?_
    filter_upwards [hf_ae1, hf_ae2, hdiff_ae] with ω h1ω h2ω hdω
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) p)]
    have hsub_int : driftIntegral f hαβ u₁ t ω - driftIntegral f hαβ u₂ t ω =
        ∫ s in Set.Icc (0 : ℝ) t, (f hαβ (u₁ s.toNNReal ω) - f hαβ (u₂ s.toNNReal ω)) := by
      simp only [driftIntegral_def]
      exact (integral_sub h1ω h2ω).symm
    rw [hsub_int]
    have hlip_p : IntegrableOn (fun s : ℝ ↦ ‖f hαβ (u₁ s.toNNReal ω) - f hαβ (u₂ s.toNNReal ω)‖ ^ p)
        (Set.Icc 0 t) := by
      refine (hdω.const_mul C_lip).mono' ?_ ?_
      · exact (continuous_norm.rpow_const fun _ ↦ Or.inr hp0.le).comp_aestronglyMeasurable
          (h1ω.sub h2ω).aestronglyMeasurable
      · filter_upwards [ae_restrict_mem measurableSet_Icc] with s _
        rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) p)]
        have hstep : ‖f hαβ (u₁ s.toNNReal ω) - f hαβ (u₂ s.toNNReal ω)‖ ≤
            (L / ((β : ℝ) - (α : ℝ)) ^ (1 / q)) * ‖u₁ s.toNNReal ω - u₂ s.toNNReal ω‖ :=
          (hf.norm_sub_le hαβ (u₁ s.toNNReal ω) (u₂ s.toNNReal ω)).trans
            (mul_le_mul_of_nonneg_right
              (div_le_div_of_nonneg_right hLf_le (Real.rpow_nonneg hβα.le _)) (norm_nonneg _))
        calc ‖f hαβ (u₁ s.toNNReal ω) - f hαβ (u₂ s.toNNReal ω)‖ ^ p
            ≤ ((L / ((β : ℝ) - (α : ℝ)) ^ (1 / q)) * ‖u₁ s.toNNReal ω - u₂ s.toNNReal ω‖) ^ p :=
              Real.rpow_le_rpow (norm_nonneg _) hstep hp0.le
          _ = C_lip * ‖u₁ s.toNNReal ω - u₂ s.toNNReal ω‖ ^ p := by
              rw [Real.mul_rpow (by positivity) (norm_nonneg _)]
    calc ‖∫ s in Set.Icc (0 : ℝ) t, (f hαβ (u₁ s.toNNReal ω) - f hαβ (u₂ s.toNNReal ω))‖ ^ p
        ≤ (t : ℝ) ^ (p - 1) *
            ∫ s in Set.Icc (0 : ℝ) t, ‖f hαβ (u₁ s.toNNReal ω) - f hαβ (u₂ s.toNNReal ω)‖ ^ p :=
          norm_bochner_integral_Icc_rpow_le t.2 hp1 (h1ω.sub h2ω) hlip_p
      _ ≤ (t : ℝ) ^ (p - 1) *
            ∫ s in Set.Icc (0 : ℝ) t, C_lip * ‖u₁ s.toNNReal ω - u₂ s.toNNReal ω‖ ^ p := by
          refine mul_le_mul_of_nonneg_left
            (setIntegral_mono_on hlip_p (hdω.const_mul C_lip) measurableSet_Icc fun s _ ↦ ?_)
            (Real.rpow_nonneg t.2 _)
          have hstep : ‖f hαβ (u₁ s.toNNReal ω) - f hαβ (u₂ s.toNNReal ω)‖ ≤
              (L / ((β : ℝ) - (α : ℝ)) ^ (1 / q)) * ‖u₁ s.toNNReal ω - u₂ s.toNNReal ω‖ :=
            (hf.norm_sub_le hαβ (u₁ s.toNNReal ω) (u₂ s.toNNReal ω)).trans
              (mul_le_mul_of_nonneg_right
                (div_le_div_of_nonneg_right hLf_le (Real.rpow_nonneg hβα.le _)) (norm_nonneg _))
          calc ‖f hαβ (u₁ s.toNNReal ω) - f hαβ (u₂ s.toNNReal ω)‖ ^ p
              ≤ ((L / ((β : ℝ) - (α : ℝ)) ^ (1 / q)) * ‖u₁ s.toNNReal ω - u₂ s.toNNReal ω‖) ^ p :=
                Real.rpow_le_rpow (norm_nonneg _) hstep hp0.le
            _ = C_lip * ‖u₁ s.toNNReal ω - u₂ s.toNNReal ω‖ ^ p := by
                rw [Real.mul_rpow (by positivity) (norm_nonneg _)]
      _ = (t : ℝ) ^ (p - 1) * C_lip *
            ∫ s in Set.Icc (0 : ℝ) t, ‖u₁ s.toNNReal ω - u₂ s.toNNReal ω‖ ^ p := by
          rw [integral_const_mul, mul_assoc]
  have hdrift_mom : ∫ ω, ‖driftIntegral f hαβ u₁ t ω - driftIntegral f hαβ u₂ t ω‖ ^ p ∂P ≤
      (T : ℝ) ^ (p - 1) * C_lip *
        ∫ s in Set.Icc (0 : ℝ) t, (∫ ω, ‖u₁ s.toNNReal ω - u₂ s.toNNReal ω‖ ^ p ∂P) := by
    calc ∫ ω, ‖driftIntegral f hαβ u₁ t ω - driftIntegral f hαβ u₂ t ω‖ ^ p ∂P
        ≤ ∫ ω, ((t : ℝ) ^ (p - 1) * C_lip *
            ∫ s in Set.Icc (0 : ℝ) t, ‖u₁ s.toNNReal ω - u₂ s.toNNReal ω‖ ^ p) ∂P := by
          refine integral_mono_ae hdrift_int (hdiff_int.const_mul _) ?_
          filter_upwards [hf_ae1, hf_ae2, hdiff_ae] with ω h1ω h2ω hdω
          have hsub_int : driftIntegral f hαβ u₁ t ω - driftIntegral f hαβ u₂ t ω =
              ∫ s in Set.Icc (0 : ℝ) t, (f hαβ (u₁ s.toNNReal ω) - f hαβ (u₂ s.toNNReal ω)) := by
            simp only [driftIntegral_def]
            exact (integral_sub h1ω h2ω).symm
          rw [hsub_int]
          have hlip_p : IntegrableOn
              (fun s : ℝ ↦ ‖f hαβ (u₁ s.toNNReal ω) - f hαβ (u₂ s.toNNReal ω)‖ ^ p)
              (Set.Icc 0 t) := by
            refine (hdω.const_mul C_lip).mono'
              ((continuous_norm.rpow_const fun _ ↦ Or.inr hp0.le).comp_aestronglyMeasurable
                (h1ω.sub h2ω).aestronglyMeasurable) ?_
            filter_upwards [ae_restrict_mem measurableSet_Icc] with s _
            rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) p)]
            have hstep : ‖f hαβ (u₁ s.toNNReal ω) - f hαβ (u₂ s.toNNReal ω)‖ ≤
                (L / ((β : ℝ) - (α : ℝ)) ^ (1 / q)) * ‖u₁ s.toNNReal ω - u₂ s.toNNReal ω‖ :=
              (hf.norm_sub_le hαβ (u₁ s.toNNReal ω) (u₂ s.toNNReal ω)).trans
                (mul_le_mul_of_nonneg_right
                  (div_le_div_of_nonneg_right hLf_le (Real.rpow_nonneg hβα.le _)) (norm_nonneg _))
            calc ‖f hαβ (u₁ s.toNNReal ω) - f hαβ (u₂ s.toNNReal ω)‖ ^ p
                ≤ ((L / ((β : ℝ) - (α : ℝ)) ^ (1 / q)) * ‖u₁ s.toNNReal ω - u₂ s.toNNReal ω‖) ^ p :=
                  Real.rpow_le_rpow (norm_nonneg _) hstep hp0.le
              _ = C_lip * ‖u₁ s.toNNReal ω - u₂ s.toNNReal ω‖ ^ p := by
                  rw [Real.mul_rpow (by positivity) (norm_nonneg _)]
          calc ‖∫ s in Set.Icc (0 : ℝ) t, (f hαβ (u₁ s.toNNReal ω) - f hαβ (u₂ s.toNNReal ω))‖ ^ p
              ≤ (t : ℝ) ^ (p - 1) *
                  ∫ s in Set.Icc (0 : ℝ) t,
                    ‖f hαβ (u₁ s.toNNReal ω) - f hαβ (u₂ s.toNNReal ω)‖ ^ p :=
                norm_bochner_integral_Icc_rpow_le t.2 hp1 (h1ω.sub h2ω) hlip_p
            _ ≤ (t : ℝ) ^ (p - 1) * C_lip *
                  ∫ s in Set.Icc (0 : ℝ) t, ‖u₁ s.toNNReal ω - u₂ s.toNNReal ω‖ ^ p := by
                rw [mul_assoc]
                refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg t.2 _)
                rw [← integral_const_mul]
                refine setIntegral_mono_on hlip_p (hdω.const_mul C_lip) measurableSet_Icc
                  fun s _ ↦ ?_
                have hstep : ‖f hαβ (u₁ s.toNNReal ω) - f hαβ (u₂ s.toNNReal ω)‖ ≤
                    (L / ((β : ℝ) - (α : ℝ)) ^ (1 / q)) * ‖u₁ s.toNNReal ω - u₂ s.toNNReal ω‖ :=
                  (hf.norm_sub_le hαβ (u₁ s.toNNReal ω) (u₂ s.toNNReal ω)).trans
                    (mul_le_mul_of_nonneg_right
                      (div_le_div_of_nonneg_right hLf_le (Real.rpow_nonneg hβα.le _))
                      (norm_nonneg _))
                calc ‖f hαβ (u₁ s.toNNReal ω) - f hαβ (u₂ s.toNNReal ω)‖ ^ p
                    ≤ ((L / ((β : ℝ) - (α : ℝ)) ^ (1 / q)) *
                        ‖u₁ s.toNNReal ω - u₂ s.toNNReal ω‖) ^ p :=
                      Real.rpow_le_rpow (norm_nonneg _) hstep hp0.le
                  _ = C_lip * ‖u₁ s.toNNReal ω - u₂ s.toNNReal ω‖ ^ p := by
                      rw [Real.mul_rpow (by positivity) (norm_nonneg _)]
      _ = (t : ℝ) ^ (p - 1) * C_lip *
            ∫ s in Set.Icc (0 : ℝ) t, (∫ ω, ‖u₁ s.toNNReal ω - u₂ s.toNNReal ω‖ ^ p ∂P) := by
          rw [integral_const_mul, swap_integral_Icc_norm_sub_rpow ht hp1 hu₁ hu₂]
      _ ≤ (T : ℝ) ^ (p - 1) * C_lip *
            ∫ s in Set.Icc (0 : ℝ) t, (∫ ω, ‖u₁ s.toNNReal ω - u₂ s.toNNReal ω‖ ^ p ∂P) := by
          have htp : (t : ℝ) ^ (p - 1) ≤ (T : ℝ) ^ (p - 1) :=
            Real.rpow_le_rpow t.2 (NNReal.coe_le_coe.mpr ht) (by linarith)
          have hint_nn :
              0 ≤ ∫ s in Set.Icc (0 : ℝ) t, (∫ ω, ‖u₁ s.toNNReal ω - u₂ s.toNNReal ω‖ ^ p ∂P) :=
            integral_nonneg fun _ ↦ integral_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) p
          gcongr
  have hB_ae_p : ∀ᵐ ω ∂P, IntegrableOn
      (fun s : ℝ ↦
        ((B hαβ (u₁ s.toNNReal ω)).toContinuousLinearMap -
          (B hαβ (u₂ s.toNNReal ω)).toContinuousLinearMap).hilbertSchmidtNorm ^ p)
      (Set.Icc 0 t) := by
    have hB_prog : IsStronglyProgressiveOn ℱ T
        (fun s ω ↦
          ((B hαβ (u₁ s ω)).toContinuousLinearMap -
            (B hαβ (u₂ s ω)).toContinuousLinearMap).hilbertSchmidtNorm ^ p) := by
      have heq : (fun s ω ↦
          ((B hαβ (u₁ s ω)).toContinuousLinearMap -
            (B hαβ (u₂ s ω)).toContinuousLinearMap).hilbertSchmidtNorm ^ p) =
          fun s ω ↦ ‖B hαβ (u₁ s ω) - B hαβ (u₂ s ω)‖ ^ p := by
        ext s ω
        have hsub : (B hαβ (u₁ s ω)).toContinuousLinearMap -
            (B hαβ (u₂ s ω)).toContinuousLinearMap =
            (B hαβ (u₁ s ω) - B hαβ (u₂ s ω)).toContinuousLinearMap := rfl
        rw [hsub, NormedSpace.HilbertSchmidtOperator.norm_eq_hilbertSchmidtNorm]
      rw [heq]
      intro r hr
      exact (continuous_norm.rpow_const fun _ ↦ Or.inr hp0.le).comp_stronglyMeasurable
        (((hu₁_prog.comp_continuous (hB.continuous hαβ)) r hr).sub
          ((hu₂_prog.comp_continuous (hB.continuous hαβ)) r hr))
    filter_upwards [hdiff_ae] with ω hω
    have hsm : AEStronglyMeasurable
        (fun s : ℝ ↦
          ((B hαβ (u₁ s.toNNReal ω)).toContinuousLinearMap -
            (B hαβ (u₂ s.toNNReal ω)).toContinuousLinearMap).hilbertSchmidtNorm ^ p)
        (volume.restrict (Set.Icc 0 t)) :=
      ((hB_prog.stronglyMeasurable_indicator_Icc.comp_measurable
        (measurable_id.prodMk (measurable_const (a := ω)))).aestronglyMeasurable.mono_measure
        Measure.restrict_le_self).congr
        ((ae_restrict_mem measurableSet_Icc).mono fun s hs ↦ by
          simp only [Function.comp_apply, id_eq, Set.indicator_of_mem (hsub_t hs)])
    refine (hω.const_mul C_lip).mono' hsm ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with s _
    rw [Real.norm_of_nonneg
      (Real.rpow_nonneg (ContinuousLinearMap.hilbertSchmidtNorm_nonneg _) p)]
    have hsub : (B hαβ (u₁ s.toNNReal ω)).toContinuousLinearMap -
        (B hαβ (u₂ s.toNNReal ω)).toContinuousLinearMap =
        (B hαβ (u₁ s.toNNReal ω) - B hαβ (u₂ s.toNNReal ω)).toContinuousLinearMap := rfl
    rw [hsub, ← NormedSpace.HilbertSchmidtOperator.norm_eq_hilbertSchmidtNorm]
    have hstep : ‖B hαβ (u₁ s.toNNReal ω) - B hαβ (u₂ s.toNNReal ω)‖ ≤
        (L / ((β : ℝ) - (α : ℝ)) ^ (1 / q)) * ‖u₁ s.toNNReal ω - u₂ s.toNNReal ω‖ :=
      (hB.norm_sub_le hαβ (u₁ s.toNNReal ω) (u₂ s.toNNReal ω)).trans
        (mul_le_mul_of_nonneg_right
          (div_le_div_of_nonneg_right hLB_le (Real.rpow_nonneg hβα.le _)) (norm_nonneg _))
    calc ‖B hαβ (u₁ s.toNNReal ω) - B hαβ (u₂ s.toNNReal ω)‖ ^ p
        ≤ ((L / ((β : ℝ) - (α : ℝ)) ^ (1 / q)) * ‖u₁ s.toNNReal ω - u₂ s.toNNReal ω‖) ^ p :=
          Real.rpow_le_rpow (norm_nonneg _) hstep hp0.le
      _ = C_lip * ‖u₁ s.toNNReal ω - u₂ s.toNNReal ω‖ ^ p := by
          rw [Real.mul_rpow (by positivity) (norm_nonneg _)]
  have hB_int_p : Integrable
      (fun ω ↦ ∫ s in Set.Icc (0 : ℝ) t,
        ((B hαβ (u₁ s.toNNReal ω)).toContinuousLinearMap -
          (B hαβ (u₂ s.toNNReal ω)).toContinuousLinearMap).hilbertSchmidtNorm ^ p) P := by
    have hB_prog : IsStronglyProgressiveOn ℱ T
        (fun s ω ↦
          ((B hαβ (u₁ s ω)).toContinuousLinearMap -
            (B hαβ (u₂ s ω)).toContinuousLinearMap).hilbertSchmidtNorm ^ p) := by
      have heq : (fun s ω ↦
          ((B hαβ (u₁ s ω)).toContinuousLinearMap -
            (B hαβ (u₂ s ω)).toContinuousLinearMap).hilbertSchmidtNorm ^ p) =
          fun s ω ↦ ‖B hαβ (u₁ s ω) - B hαβ (u₂ s ω)‖ ^ p := by
        ext s ω
        have hsub : (B hαβ (u₁ s ω)).toContinuousLinearMap -
            (B hαβ (u₂ s ω)).toContinuousLinearMap =
            (B hαβ (u₁ s ω) - B hαβ (u₂ s ω)).toContinuousLinearMap := rfl
        rw [hsub, NormedSpace.HilbertSchmidtOperator.norm_eq_hilbertSchmidtNorm]
      rw [heq]
      intro r hr
      exact (continuous_norm.rpow_const fun _ ↦ Or.inr hp0.le).comp_stronglyMeasurable
        (((hu₁_prog.comp_continuous (hB.continuous hαβ)) r hr).sub
          ((hu₂_prog.comp_continuous (hB.continuous hαβ)) r hr))
    refine (hdiff_int.const_mul C_lip).mono'
      ((hB_prog.stronglyMeasurable_setIntegral_Icc ht).mono (ℱ.le t)).aestronglyMeasurable ?_
    filter_upwards [hB_ae_p, hdiff_ae] with ω hBω hdω
    rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦
      Real.rpow_nonneg (ContinuousLinearMap.hilbertSchmidtNorm_nonneg _) p), ← integral_const_mul]
    refine setIntegral_mono_on hBω (hdω.const_mul C_lip) measurableSet_Icc fun s _ ↦ ?_
    have hsub : (B hαβ (u₁ s.toNNReal ω)).toContinuousLinearMap -
        (B hαβ (u₂ s.toNNReal ω)).toContinuousLinearMap =
        (B hαβ (u₁ s.toNNReal ω) - B hαβ (u₂ s.toNNReal ω)).toContinuousLinearMap := rfl
    rw [hsub, ← NormedSpace.HilbertSchmidtOperator.norm_eq_hilbertSchmidtNorm]
    have hstep : ‖B hαβ (u₁ s.toNNReal ω) - B hαβ (u₂ s.toNNReal ω)‖ ≤
        (L / ((β : ℝ) - (α : ℝ)) ^ (1 / q)) * ‖u₁ s.toNNReal ω - u₂ s.toNNReal ω‖ :=
      (hB.norm_sub_le hαβ (u₁ s.toNNReal ω) (u₂ s.toNNReal ω)).trans
        (mul_le_mul_of_nonneg_right
          (div_le_div_of_nonneg_right hLB_le (Real.rpow_nonneg hβα.le _)) (norm_nonneg _))
    calc ‖B hαβ (u₁ s.toNNReal ω) - B hαβ (u₂ s.toNNReal ω)‖ ^ p
        ≤ ((L / ((β : ℝ) - (α : ℝ)) ^ (1 / q)) * ‖u₁ s.toNNReal ω - u₂ s.toNNReal ω‖) ^ p :=
          Real.rpow_le_rpow (norm_nonneg _) hstep hp0.le
      _ = C_lip * ‖u₁ s.toNNReal ω - u₂ s.toNNReal ω‖ ^ p := by
          rw [Real.mul_rpow (by positivity) (norm_nonneg _)]
  have hbdg := hI_sub.memLp_and_integral_norm_rpow_le hW ht hp hB_ae_p hB_int_p
  have hbdg_int : Integrable (fun ω ↦ ‖I₁ t ω - I₂ t ω‖ ^ p) P := by
    have h := hbdg.1.integrable_norm_rpow hp_ne0 ENNReal.ofReal_ne_top
    simpa only [ENNReal.toReal_ofReal hp0.le] using h
  have hwiener_mom : ∫ ω, ‖I₁ t ω - I₂ t ω‖ ^ p ∂P ≤
      (p * (p - 1) / 2) ^ (p / 2) * (T : ℝ) ^ (p / 2 - 1) * C_lip *
        ∫ s in Set.Icc (0 : ℝ) t, (∫ ω, ‖u₁ s.toNNReal ω - u₂ s.toNNReal ω‖ ^ p ∂P) := by
    have hinner : ∫ ω, (∫ s in Set.Icc (0 : ℝ) t,
        ((B hαβ (u₁ s.toNNReal ω)).toContinuousLinearMap -
          (B hαβ (u₂ s.toNNReal ω)).toContinuousLinearMap).hilbertSchmidtNorm ^ p) ∂P ≤
          C_lip * ∫ s in Set.Icc (0 : ℝ) t, (∫ ω, ‖u₁ s.toNNReal ω - u₂ s.toNNReal ω‖ ^ p ∂P) := by
      calc ∫ ω, (∫ s in Set.Icc (0 : ℝ) t,
            ((B hαβ (u₁ s.toNNReal ω)).toContinuousLinearMap -
              (B hαβ (u₂ s.toNNReal ω)).toContinuousLinearMap).hilbertSchmidtNorm ^ p) ∂P
          ≤ ∫ ω, (C_lip *
              ∫ s in Set.Icc (0 : ℝ) t, ‖u₁ s.toNNReal ω - u₂ s.toNNReal ω‖ ^ p) ∂P := by
            refine integral_mono_ae hB_int_p (hdiff_int.const_mul C_lip) ?_
            filter_upwards [hB_ae_p, hdiff_ae] with ω hBω hdω
            rw [← integral_const_mul]
            refine setIntegral_mono_on hBω (hdω.const_mul C_lip) measurableSet_Icc fun s _ ↦ ?_
            have hsub : (B hαβ (u₁ s.toNNReal ω)).toContinuousLinearMap -
                (B hαβ (u₂ s.toNNReal ω)).toContinuousLinearMap =
                (B hαβ (u₁ s.toNNReal ω) - B hαβ (u₂ s.toNNReal ω)).toContinuousLinearMap := rfl
            rw [hsub, ← NormedSpace.HilbertSchmidtOperator.norm_eq_hilbertSchmidtNorm]
            have hstep : ‖B hαβ (u₁ s.toNNReal ω) - B hαβ (u₂ s.toNNReal ω)‖ ≤
                (L / ((β : ℝ) - (α : ℝ)) ^ (1 / q)) * ‖u₁ s.toNNReal ω - u₂ s.toNNReal ω‖ :=
              (hB.norm_sub_le hαβ (u₁ s.toNNReal ω) (u₂ s.toNNReal ω)).trans
                (mul_le_mul_of_nonneg_right
                  (div_le_div_of_nonneg_right hLB_le (Real.rpow_nonneg hβα.le _)) (norm_nonneg _))
            calc ‖B hαβ (u₁ s.toNNReal ω) - B hαβ (u₂ s.toNNReal ω)‖ ^ p
                ≤ ((L / ((β : ℝ) - (α : ℝ)) ^ (1 / q)) *
                    ‖u₁ s.toNNReal ω - u₂ s.toNNReal ω‖) ^ p :=
                  Real.rpow_le_rpow (norm_nonneg _) hstep hp0.le
              _ = C_lip * ‖u₁ s.toNNReal ω - u₂ s.toNNReal ω‖ ^ p := by
                  rw [Real.mul_rpow (by positivity) (norm_nonneg _)]
        _ = C_lip *
              ∫ s in Set.Icc (0 : ℝ) t, (∫ ω, ‖u₁ s.toNNReal ω - u₂ s.toNNReal ω‖ ^ p ∂P) := by
            rw [integral_const_mul, swap_integral_Icc_norm_sub_rpow ht hp1 hu₁ hu₂]
    have hc_nn : 0 ≤ (p * (p - 1) / 2) ^ (p / 2) := by positivity
    have htp2 : (t : ℝ) ^ (p / 2 - 1) ≤ (T : ℝ) ^ (p / 2 - 1) :=
      Real.rpow_le_rpow t.2 (NNReal.coe_le_coe.mpr ht) (by linarith)
    have hint_nn :
        0 ≤ ∫ s in Set.Icc (0 : ℝ) t, (∫ ω, ‖u₁ s.toNNReal ω - u₂ s.toNNReal ω‖ ^ p ∂P) :=
      integral_nonneg fun _ ↦ integral_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) p
    calc ∫ ω, ‖I₁ t ω - I₂ t ω‖ ^ p ∂P
        ≤ (p * (p - 1) / 2) ^ (p / 2) * (t : ℝ) ^ (p / 2 - 1) *
            ∫ ω, (∫ s in Set.Icc (0 : ℝ) t,
              ((B hαβ (u₁ s.toNNReal ω)).toContinuousLinearMap -
                (B hαβ (u₂ s.toNNReal ω)).toContinuousLinearMap).hilbertSchmidtNorm ^ p) ∂P :=
          hbdg.2
      _ ≤ (p * (p - 1) / 2) ^ (p / 2) * (t : ℝ) ^ (p / 2 - 1) *
            (C_lip *
              ∫ s in Set.Icc (0 : ℝ) t, (∫ ω, ‖u₁ s.toNNReal ω - u₂ s.toNNReal ω‖ ^ p ∂P)) := by
          gcongr
      _ ≤ (p * (p - 1) / 2) ^ (p / 2) * (T : ℝ) ^ (p / 2 - 1) * C_lip *
            ∫ s in Set.Icc (0 : ℝ) t, (∫ ω, ‖u₁ s.toNNReal ω - u₂ s.toNNReal ω‖ ^ p ∂P) := by
          rw [← mul_assoc]
          gcongr
  have hsum_int : Integrable
      (fun ω ↦ 2 ^ (p - 1) * ‖driftIntegral f hαβ u₁ t ω - driftIntegral f hαβ u₂ t ω‖ ^ p +
        2 ^ (p - 1) * ‖I₁ t ω - I₂ t ω‖ ^ p) P :=
    (hdrift_int.const_mul _).add (hbdg_int.const_mul _)
  have htot_int : Integrable
      (fun ω ↦ ‖picardMap ℱ P W e T f B u₀ hα₀ hαβ u₁ t ω -
        picardMap ℱ P W e T f B u₀ hα₀ hαβ u₂ t ω‖ ^ p) P := by
    have hT1 := picardMap_mem_processSpace hW e T hp hf hB u₀ hα₀ hαβ hu₁
    have hT2 := picardMap_mem_processSpace hW e T hp hf hB u₀ hα₀ hαβ hu₂
    have hT_sub := hT1.sub hp1 hT2
    rw [isInProcessSpace_def] at hT_sub
    have h := (hT_sub.2.1 t ht).integrable_norm_rpow hp_ne0 ENNReal.ofReal_ne_top
    simpa only [ENNReal.toReal_ofReal hp0.le] using h
  calc ∫ ω, ‖picardMap ℱ P W e T f B u₀ hα₀ hαβ u₁ t ω -
          picardMap ℱ P W e T f B u₀ hα₀ hαβ u₂ t ω‖ ^ p ∂P
      ≤ ∫ ω, (2 ^ (p - 1) * ‖driftIntegral f hαβ u₁ t ω - driftIntegral f hαβ u₂ t ω‖ ^ p +
          2 ^ (p - 1) * ‖I₁ t ω - I₂ t ω‖ ^ p) ∂P := by
        refine integral_mono_ae htot_int hsum_int (Eventually.of_forall fun ω ↦ ?_)
        dsimp only
        have hdiff_eq : picardMap ℱ P W e T f B u₀ hα₀ hαβ u₁ t ω -
            picardMap ℱ P W e T f B u₀ hα₀ hαβ u₂ t ω =
            (driftIntegral f hαβ u₁ t ω - driftIntegral f hαβ u₂ t ω) + (I₁ t ω - I₂ t ω) := by
          simp only [picardMap_def, I₁, I₂]
          abel
        rw [hdiff_eq]
        have htri :
            ‖(driftIntegral f hαβ u₁ t ω - driftIntegral f hαβ u₂ t ω) + (I₁ t ω - I₂ t ω)‖ ≤
              ‖driftIntegral f hαβ u₁ t ω - driftIntegral f hαβ u₂ t ω‖ +
                1 * ‖I₁ t ω - I₂ t ω‖ := by
          rw [one_mul]
          exact norm_add_le _ _
        have hconv := rpow_linear_bound hp1 (norm_nonneg (driftIntegral f hαβ u₁ t ω -
          driftIntegral f hαβ u₂ t ω)) zero_le_one (norm_nonneg (I₁ t ω - I₂ t ω))
        rw [Real.one_rpow, mul_one] at hconv
        exact (Real.rpow_le_rpow (norm_nonneg _) htri hp0.le).trans hconv
    _ = 2 ^ (p - 1) * ∫ ω, ‖driftIntegral f hαβ u₁ t ω - driftIntegral f hαβ u₂ t ω‖ ^ p ∂P +
          2 ^ (p - 1) * ∫ ω, ‖I₁ t ω - I₂ t ω‖ ^ p ∂P := by
        rw [integral_add (hdrift_int.const_mul _) (hbdg_int.const_mul _),
          integral_const_mul, integral_const_mul]
    _ ≤ 2 ^ (p - 1) * ((T : ℝ) ^ (p - 1) * C_lip *
            ∫ s in Set.Icc (0 : ℝ) t, (∫ ω, ‖u₁ s.toNNReal ω - u₂ s.toNNReal ω‖ ^ p ∂P)) +
          2 ^ (p - 1) * ((p * (p - 1) / 2) ^ (p / 2) * (T : ℝ) ^ (p / 2 - 1) * C_lip *
            ∫ s in Set.Icc (0 : ℝ) t, (∫ ω, ‖u₁ s.toNNReal ω - u₂ s.toNNReal ω‖ ^ p ∂P)) := by
        gcongr
    _ = picardLipConstExact p L T / ((β : ℝ) - (α : ℝ)) ^ (p / q) *
          ∫ s in Set.Icc (0 : ℝ) t, (∫ ω, ‖u₁ s.toNNReal ω - u₂ s.toNNReal ω‖ ^ p ∂P) := by
        rw [picardLipConstExact_def, hC_lip_eq]
        ring
    _ ≤ picardLipConst p L T / ((β : ℝ) - (α : ℝ)) ^ (p / q) *
          ∫ s in Set.Icc (0 : ℝ) t, (∫ ω, ‖u₁ s.toNNReal ω - u₂ s.toNNReal ω‖ ^ p ∂P) := by
        have hint_nn :
            0 ≤ ∫ s in Set.Icc (0 : ℝ) t, (∫ ω, ‖u₁ s.toNNReal ω - u₂ s.toNNReal ω‖ ^ p ∂P) :=
          integral_nonneg fun _ ↦ integral_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) p
        gcongr
        exact picardLipConstExact_le_picardLipConst hp hL_pos.le T.2

/-- Generalized Lipschitz norm bound for $\mathcal{T}$ on $\mathfrak{Z}_T^p$ (`2 ≤ p`):
`‖T(u₁) - T(u₂)‖_{Z_{β,T}^p} ≤ (L̂(T) T)^(1/p) / (β - α)^(1/q) * ‖u₁ - u₂‖_{Z_{α,T}^p}`. -/
theorem picardMap_norm_sub_le
    [∀ α, TopologicalSpace.SeparableSpace (X.space α)]
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {W : κ → ℝ≥0 → Ω → ℝ}
    (hW : IsNormalCylindricalBrownian ℱ W P)
    (e : HilbertBasis κ ℝ ℋ) (T : ℝ≥0) {p q Lf LB : ℝ} (hp : 2 ≤ p)
    {f : ∀ {α β : Set.Icc a b}, α < β → X.space α → X.space β}
    {B : ∀ {α β : Set.Icc a b}, α < β → X.space α →
      NormedSpace.HilbertSchmidtOperator ℋ (X.space β)}
    (hf : NormedSpace.HasGeneralizedLipschitzConst X.toBanachScale X.toBanachScale q Lf f)
    (hB : NormedSpace.HasGeneralizedLipschitzConst X.toBanachScale (X.hsScale ℋ) q LB B)
    {α₀ : Set.Icc a b} (u₀ : X.space α₀)
    {α β : Set.Icc a b} (hα₀ : α₀ ≤ β) (hαβ : α < β)
    {u₁ u₂ : ℝ≥0 → Ω → X.space α}
    (hu₁ : IsInProcessSpace ℱ P T p (X.space α) u₁)
    (hu₂ : IsInProcessSpace ℱ P T p (X.space α) u₂) :
    processNorm P T p (fun t ω ↦
        picardMap ℱ P W e T f B u₀ hα₀ hαβ u₁ t ω -
          picardMap ℱ P W e T f B u₀ hα₀ hαβ u₂ t ω) ≤
      (picardLipConst p (max Lf LB) T * T) ^ (1 / p) / ((β : ℝ) - (α : ℝ)) ^ (1 / q) *
        processNorm P T p (fun t ω ↦ u₁ t ω - u₂ t ω) := by
  let _ : IsProbabilityMeasure P := hW.isProbabilityMeasure
  have hp0 : 0 < p := by linarith
  have hp1 : 1 ≤ p := by linarith
  have hβα : 0 < (β : ℝ) - (α : ℝ) := sub_pos.mpr hαβ
  have hq : 0 < q := hf.q_pos
  let L : ℝ := max Lf LB
  have hL_pos : 0 < L := lt_of_lt_of_le hf.L_pos (le_max_left _ _)
  have hdiff := hu₁.sub hp1 hu₂
  let R : ℝ := (picardLipConst p L T * T) ^ (1 / p) / ((β : ℝ) - (α : ℝ)) ^ (1 / q) *
    processNorm P T p (fun t ω ↦ u₁ t ω - u₂ t ω)
  have hC_nn : 0 ≤ picardLipConst p L T := by
    rw [picardLipConst_def]; positivity
  have hR_nn : 0 ≤ R := by
    have := processNorm_nonneg P T p (fun t ω ↦ u₁ t ω - u₂ t ω)
    positivity
  refine processNorm_le_of_forall_integral_le P T hp0 hR_nn fun t ht ↦ ?_
  have hint_le : ∫ s in Set.Icc (0 : ℝ) t, (∫ ω, ‖u₁ s.toNNReal ω - u₂ s.toNNReal ω‖ ^ p ∂P) ≤
      (T : ℝ) * processNorm P T p (fun s ω ↦ u₁ s ω - u₂ s ω) ^ p := by
    calc ∫ s in Set.Icc (0 : ℝ) t, (∫ ω, ‖u₁ s.toNNReal ω - u₂ s.toNNReal ω‖ ^ p ∂P)
        ≤ ∫ _s in Set.Icc (0 : ℝ) t, processNorm P T p (fun s ω ↦ u₁ s ω - u₂ s ω) ^ p :=
          setIntegral_mono_on (integrableOn_integral_norm_sub_rpow ht hp1 hu₁ hu₂)
            (integrableOn_const (hs := measure_Icc_lt_top.ne)) measurableSet_Icc fun s hs ↦
              integral_norm_rpow_le_processNorm_rpow hp0 hdiff
                ((Real.toNNReal_le_iff_le_coe.mpr hs.2).trans ht)
      _ = (t : ℝ) * processNorm P T p (fun s ω ↦ u₁ s ω - u₂ s ω) ^ p := by
          simp [Measure.real, Real.volume_Icc]
      _ ≤ (T : ℝ) * processNorm P T p (fun s ω ↦ u₁ s ω - u₂ s ω) ^ p := by
          have := processNorm_nonneg P T p (fun s ω ↦ u₁ s ω - u₂ s ω)
          gcongr
  have hR_pow : R ^ p = picardLipConst p L T * T / ((β : ℝ) - (α : ℝ)) ^ (p / q) *
      processNorm P T p (fun s ω ↦ u₁ s ω - u₂ s ω) ^ p := by
    dsimp only [R]
    have hnum : 0 ≤ (picardLipConst p L T * T) ^ (1 / p) := by positivity
    have hden : 0 ≤ ((β : ℝ) - (α : ℝ)) ^ (1 / q) := by positivity
    have h1 : ((picardLipConst p L T * T) ^ (1 / p)) ^ p = picardLipConst p L T * T :=
      calc ((picardLipConst p L T * (T : ℝ)) ^ (1 / p)) ^ p
          = (picardLipConst p L T * (T : ℝ)) ^ (1 / p * p) :=
            (Real.rpow_mul (mul_nonneg hC_nn T.2) (1 / p) p).symm
        _ = picardLipConst p L T * T := by rw [one_div_mul_cancel hp0.ne', Real.rpow_one]
    have h2 : (((β : ℝ) - (α : ℝ)) ^ (1 / q)) ^ p = ((β : ℝ) - (α : ℝ)) ^ (p / q) := by
      rw [← Real.rpow_mul hβα.le, one_div_mul_eq_div]
    rw [Real.mul_rpow (div_nonneg hnum hden) (processNorm_nonneg _ _ _ _),
      Real.div_rpow hnum hden, h1, h2]
  calc ∫ ω, ‖picardMap ℱ P W e T f B u₀ hα₀ hαβ u₁ t ω -
          picardMap ℱ P W e T f B u₀ hα₀ hαβ u₂ t ω‖ ^ p ∂P
      ≤ picardLipConst p L T / ((β : ℝ) - (α : ℝ)) ^ (p / q) *
          ∫ s in Set.Icc (0 : ℝ) t, (∫ ω, ‖u₁ s.toNNReal ω - u₂ s.toNNReal ω‖ ^ p ∂P) :=
        picardMap_integral_sub_norm_rpow_le hW e T hp hf hB u₀ hα₀ hαβ hu₁ hu₂ ht
    _ ≤ picardLipConst p L T / ((β : ℝ) - (α : ℝ)) ^ (p / q) *
          ((T : ℝ) * processNorm P T p (fun s ω ↦ u₁ s ω - u₂ s ω) ^ p) := by
        gcongr
    _ = R ^ p := by
        rw [hR_pow]; ring

/-- Domain scale compatibility of `picardMap`: if `α₁ ≤ α₂ < β` and `u₂` agrees with
`X.embed h₁₂ ∘ u₁` almost everywhere at each time `s ≤ T`, then `picardMap` from `α₁` to `β`
agrees almost everywhere at each `t ≤ T` with `picardMap` from `α₂` to `β`. -/
theorem picardMap_embed_ae
    [∀ α, TopologicalSpace.SeparableSpace (X.space α)]
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {W : κ → ℝ≥0 → Ω → ℝ}
    (hW : IsNormalCylindricalBrownian ℱ W P)
    (e : HilbertBasis κ ℝ ℋ) (T : ℝ≥0) {p q Lf LB : ℝ} (hp : 2 ≤ p)
    {f : ∀ {α β : Set.Icc a b}, α < β → X.space α → X.space β}
    {B : ∀ {α β : Set.Icc a b}, α < β → X.space α →
      NormedSpace.HilbertSchmidtOperator ℋ (X.space β)}
    (hf : NormedSpace.HasGeneralizedLipschitzConst X.toBanachScale X.toBanachScale q Lf f)
    (hB : NormedSpace.HasGeneralizedLipschitzConst X.toBanachScale (X.hsScale ℋ) q LB B)
    {α₀ : Set.Icc a b} (u₀ : X.space α₀)
    {α₁ α₂ β : Set.Icc a b} (hα₀ : α₀ ≤ β) (h₁₂ : α₁ ≤ α₂) (h₂β : α₂ < β)
    {u₁ : ℝ≥0 → Ω → X.space α₁} {u₂ : ℝ≥0 → Ω → X.space α₂}
    (hu₁ : IsInProcessSpace ℱ P T p (X.space α₁) u₁)
    (hu₂ : IsInProcessSpace ℱ P T p (X.space α₂) u₂)
    (hu_eq : ∀ s ≤ T, ∀ᵐ ω ∂P, X.embed h₁₂ (u₁ s ω) = u₂ s ω)
    {t : ℝ≥0} (ht : t ≤ T) :
    ∀ᵐ ω ∂P, picardMap ℱ P W e T f B u₀ hα₀ (lt_of_le_of_lt h₁₂ h₂β) u₁ t ω =
      picardMap ℱ P W e T f B u₀ hα₀ h₂β u₂ t ω := by
  let _ : IsProbabilityMeasure P := hW.isProbabilityMeasure
  have h₁β : α₁ < β := lt_of_le_of_lt h₁₂ h₂β
  let u₁_emb : ℝ≥0 → Ω → X.space α₂ := fun s ω ↦ X.embed h₁₂ (u₁ s ω)
  have hu₁_emb : IsInProcessSpace ℱ P T p (X.space α₂) u₁_emb :=
    hu₁.embed_hilbert h₁₂ (by linarith : 0 < p)
  have hdiff_zero : processNorm P T p (fun s ω ↦ u₁_emb s ω - u₂ s ω) = 0 := by
    refine le_antisymm (processNorm_le_of_forall_integral_le P T (by linarith) le_rfl fun s hs ↦ ?_)
      (processNorm_nonneg _ _ _ _)
    rw [Real.zero_rpow (by linarith : p ≠ 0)]
    have hae : ∀ᵐ ω ∂P, ‖u₁_emb s ω - u₂ s ω‖ ^ p = 0 := by
      filter_upwards [hu_eq s hs] with ω hω
      simp [u₁_emb, hω, Real.zero_rpow (by linarith : p ≠ 0)]
    rw [integral_congr_ae hae, integral_zero]
  have hT_diff_zero : processNorm P T p
      (fun s ω ↦ picardMap ℱ P W e T f B u₀ hα₀ h₂β u₁_emb s ω -
        picardMap ℱ P W e T f B u₀ hα₀ h₂β u₂ s ω) = 0 := by
    refine le_antisymm ?_ (processNorm_nonneg _ _ _ _)
    calc processNorm P T p (fun s ω ↦
            picardMap ℱ P W e T f B u₀ hα₀ h₂β u₁_emb s ω -
              picardMap ℱ P W e T f B u₀ hα₀ h₂β u₂ s ω)
        ≤ (picardLipConst p (max Lf LB) T * T) ^ (1 / p) / ((β : ℝ) - (α₂ : ℝ)) ^ (1 / q) *
            processNorm P T p (fun s ω ↦ u₁_emb s ω - u₂ s ω) :=
          picardMap_norm_sub_le hW e T hp hf hB u₀ hα₀ h₂β hu₁_emb hu₂
      _ = 0 := by rw [hdiff_zero, mul_zero]
  have hT1 := picardMap_mem_processSpace hW e T hp hf hB u₀ hα₀ h₂β hu₁_emb
  have hT2 := picardMap_mem_processSpace hW e T hp hf hB u₀ hα₀ h₂β hu₂
  have hae2 := ((processNorm_sub_eq_zero_iff (by linarith : 1 ≤ p) hT1 hT2).mp hT_diff_zero) t ht
  have hdrift_eq (ω : Ω) :
      driftIntegral f h₁β u₁ t ω = driftIntegral f h₂β u₁_emb t ω := by
    simp only [driftIntegral_def, u₁_emb]
    refine setIntegral_congr_fun measurableSet_Icc fun s _ ↦ ?_
    have hc := hf.isScaleCompatible h₁₂ le_rfl h₁β h₂β (u₁ s.toNNReal ω)
    rwa [X.toBanachScale.embed_apply_refl β (f h₁β (u₁ s.toNNReal ω))] at hc
  have hI₁ := isCylindricalHSWienerIntegral_picardWienerIntegral hW e T hp hB h₁β hu₁
  have hI₂ := isCylindricalHSWienerIntegral_picardWienerIntegral hW e T hp hB h₂β hu₁_emb
  have hB_eq : (fun s ω ↦ (B h₁β (u₁ s ω)).toContinuousLinearMap) =
      fun s ω ↦ (B h₂β (u₁_emb s ω)).toContinuousLinearMap := by
    ext s ω x
    have hc := hB.isScaleCompatible h₁₂ le_rfl h₁β h₂β (u₁ s ω)
    rw [(X.hsScale ℋ).embed_apply_refl β (B h₁β (u₁ s ω)), X.toBanachScale_embed] at hc
    exact congrArg
      (fun A : NormedSpace.HilbertSchmidtOperator ℋ (X.space β) ↦ A.toContinuousLinearMap x) hc
  have hI₁' : IsCylindricalHSWienerIntegral ℱ P W e T
      (fun s ω ↦ (B h₂β (u₁_emb s ω)).toContinuousLinearMap)
      (picardWienerIntegral ℱ P W e T B h₁β u₁) := by
    rwa [← hB_eq]
  have hwiener_ae := (hI₁'.ae_forall_eq_of_ae_eq hW hI₂
    (Eventually.of_forall fun _ ↦ Eventually.of_forall fun _ ↦ rfl)).mono fun ω hω ↦ hω t ht
  filter_upwards [hae2, hwiener_ae] with ω hω2 hωw
  have heq1 : picardMap ℱ P W e T f B u₀ hα₀ h₁β u₁ t ω =
      picardMap ℱ P W e T f B u₀ hα₀ h₂β u₁_emb t ω := by
    simp only [picardMap_def, hdrift_eq, hωw]
  exact heq1.trans hω2

/-- Codomain scale compatibility of `picardMap`: embedding the output of `picardMap` from
`X.space β₁` to `X.space β₂` (`β₁ ≤ β₂`) equals `picardMap` directly into `X.space β₂`
almost everywhere simultaneously for all `t ≤ T`. -/
theorem embedProcess_picardMap_ae
    [∀ α, TopologicalSpace.SeparableSpace (X.space α)]
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {W : κ → ℝ≥0 → Ω → ℝ}
    (hW : IsNormalCylindricalBrownian ℱ W P)
    (e : HilbertBasis κ ℝ ℋ) (T : ℝ≥0) {p q Lf LB : ℝ} (hp : 2 ≤ p)
    {f : ∀ {α β : Set.Icc a b}, α < β → X.space α → X.space β}
    {B : ∀ {α β : Set.Icc a b}, α < β → X.space α →
      NormedSpace.HilbertSchmidtOperator ℋ (X.space β)}
    (hf : NormedSpace.HasGeneralizedLipschitzConst X.toBanachScale X.toBanachScale q Lf f)
    (hB : NormedSpace.HasGeneralizedLipschitzConst X.toBanachScale (X.hsScale ℋ) q LB B)
    {α₀ : Set.Icc a b} (u₀ : X.space α₀)
    {α β₁ β₂ : Set.Icc a b} (hα₀ : α₀ ≤ β₁) (hαβ₁ : α < β₁) (h₁₂ : β₁ ≤ β₂)
    {u : ℝ≥0 → Ω → X.space α} (hu : IsInProcessSpace ℱ P T p (X.space α) u) :
    ∀ᵐ ω ∂P, ∀ t ≤ T,
      X.embed h₁₂ (picardMap ℱ P W e T f B u₀ hα₀ hαβ₁ u t ω) =
        picardMap ℱ P W e T f B u₀ (hα₀.trans h₁₂) (lt_of_lt_of_le hαβ₁ h₁₂) u t ω := by
  let _ : IsProbabilityMeasure P := hW.isProbabilityMeasure
  have hp1 : 1 ≤ p := by linarith
  have hαβ₂ : α < β₂ := lt_of_lt_of_le hαβ₁ h₁₂
  have hf_ae := integrableOn_drift_Icc le_rfl hp1 hf hαβ₁ hu
  have hI₁ := isCylindricalHSWienerIntegral_picardWienerIntegral hW e T hp hB hαβ₁ hu
  have hI₂ := isCylindricalHSWienerIntegral_picardWienerIntegral hW e T hp hB hαβ₂ hu
  have hI₁_comp := hI₁.comp_left hW (X.embed h₁₂)
  have hB_eq : (fun s ω ↦ (X.embed h₁₂).comp (B hαβ₁ (u s ω)).toContinuousLinearMap) =
      fun s ω ↦ (B hαβ₂ (u s ω)).toContinuousLinearMap := by
    ext s ω x
    have hc := hB.isScaleCompatible le_rfl h₁₂ hαβ₁ hαβ₂ (u s ω)
    rw [X.toBanachScale.embed_apply_refl α (u s ω), X.hsScale_embed ℋ h₁₂] at hc
    have hc1 := congrArg
      (fun A : NormedSpace.HilbertSchmidtOperator ℋ (X.space β₂) ↦ A.toContinuousLinearMap x) hc
    have hc2 := congrArg (fun T : ℋ →L[ℝ] X.space β₂ ↦ T x)
      (NormedSpace.HilbertSchmidtOperator.toContinuousLinearMap_compLeft
        (X.embed h₁₂) (B hαβ₁ (u s ω)))
    exact hc2.symm.trans hc1
  have hI₁' : IsCylindricalHSWienerIntegral ℱ P W e T
      (fun s ω ↦ (B hαβ₂ (u s ω)).toContinuousLinearMap)
      (fun t ω ↦ X.embed h₁₂ (picardWienerIntegral ℱ P W e T B hαβ₁ u t ω)) := by
    rwa [← hB_eq]
  have hwiener_ae := hI₁'.ae_forall_eq_of_ae_eq hW hI₂
    (Eventually.of_forall fun _ ↦ Eventually.of_forall fun _ ↦ rfl)
  filter_upwards [hf_ae, hwiener_ae] with ω hfω hwω t ht
  have hsub_t : Set.Icc (0 : ℝ) t ⊆ Set.Icc (0 : ℝ) T :=
    Set.Icc_subset_Icc_right (NNReal.coe_le_coe.mpr ht)
  have hdrift : X.embed h₁₂ (driftIntegral f hαβ₁ u t ω) = driftIntegral f hαβ₂ u t ω := by
    simp only [driftIntegral_def]
    rw [← (X.embed h₁₂).integral_comp_comm (hfω.mono_set hsub_t)]
    refine setIntegral_congr_fun measurableSet_Icc fun s _ ↦ ?_
    have hc := hf.isScaleCompatible le_rfl h₁₂ hαβ₁ hαβ₂ (u s.toNNReal ω)
    rwa [X.toBanachScale.embed_apply_refl α (u s.toNNReal ω)] at hc
  simp only [picardMap_def, map_add, ← ContinuousLinearMap.comp_apply, X.embed_comp hα₀ h₁₂,
    hdrift, hwω t ht]

end PicardEstimates

end Papers.arxiv_2107_11875

end

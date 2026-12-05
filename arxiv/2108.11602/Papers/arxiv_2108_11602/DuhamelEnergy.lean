module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Augusto Del Zotto, "Enhanced Dissipation
   and Transition Threshold for the Poiseuille Flow in a Periodic Strip", arXiv:2108.11602,
   https://arxiv.org/abs/2108.11602, DOI: https://doi.org/10.1137/21m1444011. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2108_11602.LinearEstimates
public import Papers.arxiv_2108_11602.NonlinearBridge

import PaperLib.Analysis.Semigroups.Duhamel
import TauCeti.Analysis.Semigroups.Resolvent.Basic
import TauCeti.MeasureTheory.Function.L2Space
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Lebesgue.Countable

/-!
# Sharp Energy Identity and $L^2_t H^1$ Estimates for Duhamel Mild Solutions

Continuity, linearity, modewise and strip-level $L^2$ energy identities, $L^2_t H^1$
regularity, and stability bounds for `duhamelMild` under general `IntegrableOn` forcing on
`Set.Ioc 0 T` under standard Lean axioms (`arXiv:2108.11602`).

## Main declarations

- Continuity, algebraic identities, and basic stability of `duhamelMild`:
  `continuousOn_duhamelMild_Icc`, `continuousOn_duhamelMild`, `duhamelMild_add_forcing`,
  `duhamelMild_sub_eq`, `duhamelMild_smul`, `norm_duhamelMild_le`,
  `norm_duhamelMild_le_of_le`, `integrableOn_inner_duhamelMild`
- Modewise inhomogeneous Duhamel operator and energy identity:
  `modeDuhamel`, `modeDuhamel_def`, `modeDuhamel_zero`, `continuousOn_modeDuhamel_Icc`,
  `modeDuhamel_sub_eq`, `norm_modeDuhamel_le`, `stripModeCLM_duhamelMild`,
  `ae_memModeH1_modeDuhamel`, `integrableOn_modeGradNormSq_modeDuhamel`,
  `norm_modeDuhamel_sq_add_integral_eq`
- Strip-level `duhamelMild` $L^2_t H^1$ regularity and energy identities:
  `ae_memStripH1_duhamelMild`, `integrableOn_stripGradNormSq_duhamelMild`,
  `duhamelMild_energy_eq_zero`, `duhamelMild_energy_eq`, `duhamelMild_energy_le`,
  `duhamelMild_energy_le_of_inner_nonpos`, `sqrt_integral_stripGradNormSq_duhamelMild_le`
-/

public noncomputable section

namespace Papers.arxiv_2108_11602

open MeasureTheory Filter
open scoped Topology InnerProductSpace

/-! ### 1. Generic Contraction-Semigroup Duhamel Continuity & Integrability -/

section GenericContractionDuhamel

private lemma continuous_contraction_realOperator_uncurry {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] [CompleteSpace X] (S : TauCeti.Semigroups.ContractionSemigroup X) :
    Continuous (fun p : ℝ × X ↦ S.toStronglyContinuousSemigroup.realOperator p.1 p.2) := by
  rw [continuous_iff_continuousAt]; rintro ⟨s₀, x₀⟩; rw [Metric.continuousAt_iff]; intro ε hε
  obtain ⟨δ₁, hδ₁, hcont⟩ := Metric.continuousAt_iff.mp
    (S.toStronglyContinuousSemigroup.continuous_realOperator_apply x₀).continuousAt (ε / 2)
    (half_pos hε)
  refine ⟨min δ₁ (ε / 2), lt_min hδ₁ (half_pos hε), fun {p} hp ↦ ?_⟩
  have hp1 : dist p.1 s₀ < δ₁ := lt_of_le_of_lt (le_max_left _ _) (hp.trans_le (min_le_left _ _))
  have hp2 : dist p.2 x₀ < ε / 2 :=
    lt_of_le_of_lt (le_max_right _ _) (hp.trans_le (min_le_right _ _))
  have h1 : ‖S.toStronglyContinuousSemigroup.realOperator p.1 (p.2 - x₀)‖ < ε / 2 :=
    ((ContinuousLinearMap.le_opNorm _ _).trans
      (mul_le_of_le_one_left (norm_nonneg _) (S.contracting_real p.1))).trans_lt
      (by rwa [← dist_eq_norm])
  have h2 : ‖S.toStronglyContinuousSemigroup.realOperator p.1 x₀ -
      S.toStronglyContinuousSemigroup.realOperator s₀ x₀‖ < ε / 2 := by
    simpa only [dist_eq_norm] using hcont hp1
  rw [dist_eq_norm, show S.toStronglyContinuousSemigroup.realOperator p.1 p.2 -
      S.toStronglyContinuousSemigroup.realOperator s₀ x₀ =
      S.toStronglyContinuousSemigroup.realOperator p.1 (p.2 - x₀) +
        (S.toStronglyContinuousSemigroup.realOperator p.1 x₀ -
          S.toStronglyContinuousSemigroup.realOperator s₀ x₀) by rw [map_sub]; abel]
  exact (norm_add_le _ _).trans_lt (by linarith)

private lemma aestronglyMeasurable_contraction_sub {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] [CompleteSpace X] (S : TauCeti.Semigroups.ContractionSemigroup X) (t : ℝ)
    {f : ℝ → X} {A : Set ℝ} (hf : IntegrableOn f A volume) :
    AEStronglyMeasurable
      (fun s : ℝ ↦ S.toStronglyContinuousSemigroup.realOperator (t - s) (f s))
      (volume.restrict A) :=
  (continuous_contraction_realOperator_uncurry S).comp_aestronglyMeasurable
    ((continuous_const.sub continuous_id).aestronglyMeasurable.prodMk hf.aestronglyMeasurable)

private lemma integrableOn_contraction_sub {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] [CompleteSpace X] (S : TauCeti.Semigroups.ContractionSemigroup X)
    (t : ℝ) {f : ℝ → X} {A : Set ℝ} (hf : IntegrableOn f A volume) :
    IntegrableOn
      (fun s : ℝ ↦ S.toStronglyContinuousSemigroup.realOperator (t - s) (f s)) A volume := by
  refine hf.norm.mono' (aestronglyMeasurable_contraction_sub S t hf) ?_
  filter_upwards with s
  exact (ContinuousLinearMap.le_opNorm _ _).trans
    (mul_le_of_le_one_left (norm_nonneg _) (S.contracting_real (t - s)))

private lemma continuousOn_contraction_integral_Icc {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] [CompleteSpace X] (S : TauCeti.Semigroups.ContractionSemigroup X)
    {T : ℝ} (_hT : 0 ≤ T) {f : ℝ → X} (hf : IntegrableOn f (Set.Ioc 0 T) volume) :
    ContinuousOn
      (fun t : ℝ ↦ ∫ s in Set.Ioc 0 t,
        S.toStronglyContinuousSemigroup.realOperator (t - s) (f s))
      (Set.Icc 0 T) := by
  rw [continuousOn_iff_continuous_domRestrict]
  refine continuous_iff_seqContinuous.mpr fun t t₀ ht ↦ ?_
  let μ : Measure ℝ := volume.restrict (Set.Ioc 0 T)
  let F : ℝ → ℝ → X := fun r s ↦
    if s ≤ r then S.toStronglyContinuousSemigroup.realOperator (r - s) (f s) else 0
  have hfun : ∀ r : ℝ, F r = (Set.Iic r).indicator
      (fun s : ℝ ↦ S.toStronglyContinuousSemigroup.realOperator (r - s) (f s)) := fun r ↦ by
    ext s; simp [F, Set.indicator]
  have hI_eq : ∀ r : Set.Icc 0 T,
      (∫ s in Set.Ioc 0 (r : ℝ),
        S.toStronglyContinuousSemigroup.realOperator ((r : ℝ) - s) (f s)) =
      ∫ s : ℝ, F (r : ℝ) s ∂μ := fun r ↦ by
    rw [hfun (r : ℝ), setIntegral_indicator measurableSet_Iic, Set.Ioc_inter_Iic,
      min_eq_right r.2.2]
  have hmeas_r : ∀ r : Set.Icc 0 T, AEStronglyMeasurable (F (r : ℝ)) μ := fun r ↦ by
    rw [hfun (r : ℝ)]
    exact (aestronglyMeasurable_contraction_sub S (r : ℝ) hf).indicator measurableSet_Iic
  have hbound : ∀ n : ℕ, ∀ᵐ s ∂μ, ‖F (t n : ℝ) s‖ ≤ ‖f s‖ := fun n ↦ by
    filter_upwards with s; dsimp [F]; split_ifs
    · exact (ContinuousLinearMap.le_opNorm _ _).trans
        (mul_le_of_le_one_left (norm_nonneg _) (S.contracting_real _))
    · simp
  have ht_val : Tendsto (fun n : ℕ ↦ (t n : ℝ)) atTop (𝓝 (t₀ : ℝ)) :=
    (Continuous.subtype_val continuous_id).continuousAt.tendsto.comp ht
  have hae_lim : ∀ᵐ s ∂μ, Tendsto (fun n ↦ F (t n : ℝ) s) atTop (𝓝 (F (t₀ : ℝ) s)) := by
    filter_upwards [ae_restrict_of_ae (ae_iff.mpr (by simp : volume {s : ℝ | ¬ s ≠ (t₀ : ℝ)} = 0))]
      with s hs
    rcases lt_or_gt_of_ne hs with hlt | hgt
    · have hev : ∀ᶠ n in atTop, s ≤ (t n : ℝ) :=
        (ht_val.eventually (eventually_gt_nhds hlt)).mono fun _ hn ↦ hn.le
      have hlim_sub : Tendsto
          (fun n : ℕ ↦ S.toStronglyContinuousSemigroup.realOperator ((t n : ℝ) - s) (f s))
          atTop (𝓝 (S.toStronglyContinuousSemigroup.realOperator ((t₀ : ℝ) - s) (f s))) :=
        ((S.toStronglyContinuousSemigroup.continuous_realOperator_apply (f s)).comp
          (continuous_id.sub continuous_const)).continuousAt.tendsto.comp ht_val
      rw [show F (t₀ : ℝ) s = S.toStronglyContinuousSemigroup.realOperator ((t₀ : ℝ) - s) (f s)
        by simp [F, hlt.le]]
      exact hlim_sub.congr' (hev.mono fun _ hn ↦ by simp [F, hn])
    · have hev : ∀ᶠ n in atTop, ¬ s ≤ (t n : ℝ) :=
        (ht_val.eventually (eventually_lt_nhds hgt)).mono fun _ hn ↦ not_le.mpr hn
      rw [show F (t₀ : ℝ) s = 0 by simp [F, not_le.mpr hgt]]
      exact tendsto_const_nhds.congr' (hev.mono fun _ hn ↦ by simp [F, hn])
  have hlim := tendsto_integral_of_dominated_convergence (fun s ↦ ‖f s‖)
    (fun n ↦ hmeas_r (t n)) hf.norm hbound hae_lim
  change Tendsto (fun n : ℕ ↦ ∫ s in Set.Ioc 0 (t n : ℝ),
      S.toStronglyContinuousSemigroup.realOperator ((t n : ℝ) - s) (f s))
    atTop (𝓝 (∫ s in Set.Ioc 0 (t₀ : ℝ),
      S.toStronglyContinuousSemigroup.realOperator ((t₀ : ℝ) - s) (f s)))
  rw [hI_eq t₀]
  exact hlim.congr fun n ↦ (hI_eq (t n)).symm

private lemma continuousOn_contraction_duhamel_Icc {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] [CompleteSpace X] (S : TauCeti.Semigroups.ContractionSemigroup X)
    {T : ℝ} (hT : 0 ≤ T) (w₀ : X) {f : ℝ → X} (hf : IntegrableOn f (Set.Ioc 0 T) volume) :
    ContinuousOn
      (fun t : ℝ ↦ S.toStronglyContinuousSemigroup.realOperator t w₀ +
        ∫ s in Set.Ioc 0 t, S.toStronglyContinuousSemigroup.realOperator (t - s) (f s))
      (Set.Icc 0 T) :=
  ((S.toStronglyContinuousSemigroup.realOperator_continuousOn_Ici w₀).mono
    Set.Icc_subset_Ici_self).add (continuousOn_contraction_integral_Icc S hT hf)

private lemma norm_contraction_duhamel_le {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] [CompleteSpace X] (S : TauCeti.Semigroups.ContractionSemigroup X)
    (w₀ : X) {f : ℝ → X} {t : ℝ} (hf : IntegrableOn f (Set.Ioc 0 t) volume) :
    ‖S.toStronglyContinuousSemigroup.realOperator t w₀ +
        ∫ s in Set.Ioc 0 t, S.toStronglyContinuousSemigroup.realOperator (t - s) (f s)‖ ≤
      ‖w₀‖ + ∫ s in Set.Ioc 0 t, ‖f s‖ := by
  have h1 : ‖S.toStronglyContinuousSemigroup.realOperator t w₀‖ ≤ ‖w₀‖ :=
    (ContinuousLinearMap.le_opNorm _ _).trans
      (mul_le_of_le_one_left (norm_nonneg _) (S.contracting_real t))
  have h2 : ‖∫ s in Set.Ioc 0 t, S.toStronglyContinuousSemigroup.realOperator (t - s) (f s)‖ ≤
      ∫ s in Set.Ioc 0 t, ‖f s‖ :=
    (norm_integral_le_integral_norm _).trans
      (setIntegral_mono_on (integrableOn_contraction_sub S t hf).norm hf.norm measurableSet_Ioc
        fun _ _ ↦ (ContinuousLinearMap.le_opNorm _ _).trans
          (mul_le_of_le_one_left (norm_nonneg _) (S.contracting_real _)))
  exact (norm_add_le _ _).trans (add_le_add h1 h2)

private lemma integral_norm_Ioc_le {E : Type*} [NormedAddCommGroup E] {f : ℝ → E} {s T : ℝ}
    (hf : IntegrableOn f (Set.Ioc 0 T) volume) (hs : s ≤ T) :
    ∫ r in Set.Ioc 0 s, ‖f r‖ ≤ ∫ r in Set.Ioc 0 T, ‖f r‖ :=
  setIntegral_mono_set hf.norm (ae_of_all _ fun _ ↦ norm_nonneg _)
    (Eventually.of_forall fun _ h ↦ Set.Ioc_subset_Ioc_right hs h)

end GenericContractionDuhamel

/-! ### 2. Continuity, Linearity, and Stability of `duhamelMild` -/

theorem continuousOn_duhamelMild_Icc (ν : ℝ) (hν : 0 < ν) (ω₀ : StripL2) {T : ℝ} (hT : 0 ≤ T)
    {f : ℝ → StripL2} (hf : IntegrableOn f (Set.Ioc 0 T) volume) :
    ContinuousOn (duhamelMild ν hν ω₀ f) (Set.Icc 0 T) := by
  rw [show duhamelMild ν hν ω₀ f = fun t : ℝ ↦
      (poiseuilleSemigroup ν hν).toStronglyContinuousSemigroup.realOperator t ω₀ +
        ∫ s in Set.Ioc 0 t,
          (poiseuilleSemigroup ν hν).toStronglyContinuousSemigroup.realOperator (t - s) (f s)
    from funext fun t ↦ duhamelMild_def ν hν ω₀ f t]
  exact continuousOn_contraction_duhamel_Icc (poiseuilleSemigroup ν hν) hT ω₀ hf

theorem continuousOn_duhamelMild (ν : ℝ) (hν : 0 < ν) (ω₀ : StripL2) {f : ℝ → StripL2}
    (hf : ∀ T : ℝ, 0 ≤ T → IntegrableOn f (Set.Ioc 0 T) volume) :
    ContinuousOn (duhamelMild ν hν ω₀ f) (Set.Ici 0) := fun t ht ↦ by
  have hT : 0 ≤ t + 1 := by linarith [Set.mem_Ici.mp ht]
  exact (continuousOn_duhamelMild_Icc ν hν ω₀ hT (hf (t + 1) hT) t
    ⟨ht, by linarith⟩).mono_of_mem_nhdsWithin (mem_nhdsWithin.mpr
      ⟨Set.Iio (t + 1), isOpen_Iio, lt_add_one t, fun _ ⟨hx1, hx2⟩ ↦ ⟨hx2, hx1.le⟩⟩)

theorem duhamelMild_add_forcing (ν : ℝ) (hν : 0 < ν) (ω₁ ω₂ : StripL2)
    {f₁ f₂ : ℝ → StripL2} {t : ℝ}
    (hf₁ : IntegrableOn f₁ (Set.Ioc 0 t) volume)
    (hf₂ : IntegrableOn f₂ (Set.Ioc 0 t) volume) :
    duhamelMild ν hν (ω₁ + ω₂) (f₁ + f₂) t =
      duhamelMild ν hν ω₁ f₁ t + duhamelMild ν hν ω₂ f₂ t := by
  rw [duhamelMild_def, duhamelMild_def, duhamelMild_def, map_add]
  simp_rw [Pi.add_apply, map_add]
  rw [integral_add (integrableOn_contraction_sub _ t hf₁) (integrableOn_contraction_sub _ t hf₂)]
  abel

theorem duhamelMild_smul (ν : ℝ) (hν : 0 < ν) (c : ℝ) (ω₀ : StripL2) (f : ℝ → StripL2)
    (t : ℝ) :
    duhamelMild ν hν (c • ω₀) (c • f) t = c • duhamelMild ν hν ω₀ f t := by
  rw [duhamelMild_def, duhamelMild_def, map_smul, smul_add]
  congr 1; simp_rw [Pi.smul_apply, ContinuousLinearMap.map_smul]; exact integral_smul c _

theorem duhamelMild_sub_eq (ν : ℝ) (hν : 0 < ν) (ω₁ ω₂ : StripL2)
    {f₁ f₂ : ℝ → StripL2} {t : ℝ}
    (hf₁ : IntegrableOn f₁ (Set.Ioc 0 t) volume)
    (hf₂ : IntegrableOn f₂ (Set.Ioc 0 t) volume) :
    duhamelMild ν hν ω₁ f₁ t - duhamelMild ν hν ω₂ f₂ t =
      duhamelMild ν hν (ω₁ - ω₂) (f₁ - f₂) t := by
  have hneg : duhamelMild ν hν (-ω₂) (-f₂) t = -duhamelMild ν hν ω₂ f₂ t := by
    simpa only [neg_one_smul] using duhamelMild_smul ν hν (-1) ω₂ f₂ t
  rw [sub_eq_add_neg, sub_eq_add_neg, sub_eq_add_neg, ← hneg]
  exact (duhamelMild_add_forcing ν hν ω₁ (-ω₂) hf₁ hf₂.neg).symm

theorem norm_duhamelMild_le (ν : ℝ) (hν : 0 < ν) (ω₀ : StripL2) {f : ℝ → StripL2} {t : ℝ}
    (hf : IntegrableOn f (Set.Ioc 0 t) volume) :
    ‖duhamelMild ν hν ω₀ f t‖ ≤ ‖ω₀‖ + ∫ s in Set.Ioc 0 t, ‖f s‖ := by
  rw [duhamelMild_def]; exact norm_contraction_duhamel_le (poiseuilleSemigroup ν hν) ω₀ hf

theorem norm_duhamelMild_le_of_le (ν : ℝ) (hν : 0 < ν) (ω₀ : StripL2) {f : ℝ → StripL2}
    {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) (hf : IntegrableOn f (Set.Ioc 0 t) volume) :
    ‖duhamelMild ν hν ω₀ f t‖ ≤ ‖duhamelMild ν hν ω₀ f s‖ + ∫ τ in s..t, ‖f τ‖ := by
  have hts : 0 ≤ t - s := sub_nonneg.mpr hst
  have hadd_eq : s + (t - s) = t := add_sub_cancel s t
  have hadd := duhamelMild_add ν hν ω₀ hs hts (by simpa [hadd_eq] using hf)
  rw [hadd_eq] at hadd; rw [hadd]
  have hii_sub : IntervalIntegrable f volume (0 + s) ((t - s) + s) :=
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le (hs.trans hst)).mpr hf).mono_set
      (Set.uIcc_subset_uIcc (Set.mem_uIcc_of_le (by linarith) (by linarith))
        (Set.mem_uIcc_of_le (by linarith) (by linarith)))
  have hf_shift : IntegrableOn (fun r : ℝ ↦ f (r + s)) (Set.Ioc 0 (t - s)) volume := by
    have hc := hii_sub.comp_add_right s
    simp only [add_sub_cancel_right] at hc
    exact (intervalIntegrable_iff_integrableOn_Ioc_of_le hts).mp hc
  have hle := norm_duhamelMild_le ν hν (duhamelMild ν hν ω₀ f s) hf_shift
  have hint_eq : (∫ r in Set.Ioc 0 (t - s), ‖f (r + s)‖) = ∫ τ in s..t, ‖f τ‖ := by
    rw [← intervalIntegral.integral_of_le hts,
      intervalIntegral.integral_comp_add_right (fun r : ℝ ↦ ‖f r‖) s]
    simp [zero_add, sub_add_cancel]
  linarith

theorem integrableOn_inner_duhamelMild (ν : ℝ) (hν : 0 < ν) (ω₀ : StripL2) {T : ℝ}
    (hT : 0 ≤ T) {f : ℝ → StripL2} (hf : IntegrableOn f (Set.Ioc 0 T) volume) :
    IntegrableOn (fun τ : ℝ ↦ ⟪f τ, duhamelMild ν hν ω₀ f τ⟫_ℝ) (Set.Ioc 0 T) volume := by
  let M : ℝ := ‖ω₀‖ + ∫ s in Set.Ioc 0 T, ‖f s‖
  have hu_meas : AEStronglyMeasurable (duhamelMild ν hν ω₀ f) (volume.restrict (Set.Ioc 0 T)) :=
    ((continuousOn_duhamelMild_Icc ν hν ω₀ hT hf).mono
      Set.Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc
  refine (hf.norm.const_mul M).mono'
    (continuous_inner.comp_aestronglyMeasurable (hf.aestronglyMeasurable.prodMk hu_meas)) ?_
  rw [ae_restrict_iff' measurableSet_Ioc]; filter_upwards with τ hτ
  have hτ_le : ‖duhamelMild ν hν ω₀ f τ‖ ≤ M :=
    (norm_duhamelMild_le ν hν ω₀ (hf.mono_set (Set.Ioc_subset_Ioc_right hτ.2))).trans
      (add_le_add le_rfl (integral_norm_Ioc_le hf hτ.2))
  exact (abs_real_inner_le_norm _ _).trans
    ((mul_le_mul_of_nonneg_left hτ_le (norm_nonneg (f τ))).trans_eq (mul_comm _ _))

/-! ### 3. Modewise Duhamel Operator & Resolvent-Forced Classical Energy Identity -/

/-- Modewise Duhamel mild solution for the `j`-th linearized Poiseuille semigroup. -/
def modeDuhamel (ν : ℝ) (hν : 0 < ν) (j : ℤ) (w₀ : ModeL2) (f : ℝ → ModeL2) (t : ℝ) :
    ModeL2 :=
  (modePoiseuilleSemigroup ν hν j).toStronglyContinuousSemigroup.realOperator t w₀ +
    ∫ s in Set.Ioc 0 t,
      (modePoiseuilleSemigroup ν hν j).toStronglyContinuousSemigroup.realOperator (t - s) (f s)

lemma modeDuhamel_def (ν : ℝ) (hν : 0 < ν) (j : ℤ) (w₀ : ModeL2) (f : ℝ → ModeL2) (t : ℝ) :
    modeDuhamel ν hν j w₀ f t =
      (modePoiseuilleSemigroup ν hν j).toStronglyContinuousSemigroup.realOperator t w₀ +
        ∫ s in Set.Ioc 0 t,
          (modePoiseuilleSemigroup ν hν j).toStronglyContinuousSemigroup.realOperator
            (t - s) (f s) := by
  rfl

@[simp] theorem modeDuhamel_zero (ν : ℝ) (hν : 0 < ν) (j : ℤ) (w₀ : ModeL2)
    (f : ℝ → ModeL2) :
    modeDuhamel ν hν j w₀ f 0 = w₀ := by
  simp [modeDuhamel_def]

theorem continuousOn_modeDuhamel_Icc (ν : ℝ) (hν : 0 < ν) (j : ℤ) (w₀ : ModeL2)
    {T : ℝ} (hT : 0 ≤ T) {f : ℝ → ModeL2} (hf : IntegrableOn f (Set.Ioc 0 T) volume) :
    ContinuousOn (modeDuhamel ν hν j w₀ f) (Set.Icc 0 T) := by
  rw [show modeDuhamel ν hν j w₀ f = fun t : ℝ ↦
      (modePoiseuilleSemigroup ν hν j).toStronglyContinuousSemigroup.realOperator t w₀ +
        ∫ s in Set.Ioc 0 t,
          (modePoiseuilleSemigroup ν hν j).toStronglyContinuousSemigroup.realOperator (t - s) (f s)
    from funext fun t ↦ modeDuhamel_def ν hν j w₀ f t]
  exact continuousOn_contraction_duhamel_Icc (modePoiseuilleSemigroup ν hν j) hT w₀ hf

theorem modeDuhamel_sub_eq (ν : ℝ) (hν : 0 < ν) (j : ℤ) (w₁ w₂ : ModeL2)
    {f₁ f₂ : ℝ → ModeL2} {t : ℝ}
    (hf₁ : IntegrableOn f₁ (Set.Ioc 0 t) volume)
    (hf₂ : IntegrableOn f₂ (Set.Ioc 0 t) volume) :
    modeDuhamel ν hν j w₁ f₁ t - modeDuhamel ν hν j w₂ f₂ t =
      modeDuhamel ν hν j (w₁ - w₂) (f₁ - f₂) t := by
  rw [modeDuhamel_def, modeDuhamel_def, modeDuhamel_def, map_sub]
  simp_rw [Pi.sub_apply, map_sub]
  rw [integral_sub (integrableOn_contraction_sub _ t hf₁) (integrableOn_contraction_sub _ t hf₂)]
  abel

theorem norm_modeDuhamel_le (ν : ℝ) (hν : 0 < ν) (j : ℤ) (w₀ : ModeL2) {f : ℝ → ModeL2}
    {t : ℝ} (hf : IntegrableOn f (Set.Ioc 0 t) volume) :
    ‖modeDuhamel ν hν j w₀ f t‖ ≤ ‖w₀‖ + ∫ s in Set.Ioc 0 t, ‖f s‖ := by
  rw [modeDuhamel_def]; exact norm_contraction_duhamel_le (modePoiseuilleSemigroup ν hν j) w₀ hf

theorem stripModeCLM_duhamelMild (ν : ℝ) (hν : 0 < ν) (j : ℤ) (ω₀ : StripL2)
    {f : ℝ → StripL2} {t : ℝ} (hf : IntegrableOn f (Set.Ioc 0 t) volume) :
    stripModeCLM j (duhamelMild ν hν ω₀ f t) =
      modeDuhamel ν hν j (stripModeCLM j ω₀) (fun s ↦ stripModeCLM j (f s)) t := by
  rw [duhamelMild_def, modeDuhamel_def, map_add, stripModeCLM_poiseuilleSemigroup]
  congr 1
  rw [← (stripModeCLM j).integral_comp_comm
    (integrableOn_contraction_sub (poiseuilleSemigroup ν hν) t hf)]
  exact setIntegral_congr_fun measurableSet_Ioc fun s _ ↦
    stripModeCLM_poiseuilleSemigroup ν hν (t - s) j (f s)

private lemma mode_re_inner_eq (u v : ModeL2) : ⟪u, v⟫_ℝ = (⟪u, v⟫_ℂ).re :=
  L2.real_inner_eq_re_inner u v

private lemma modePoiseuilleSemigroup_generator_apply (ν : ℝ) (hν : 0 < ν) (j : ℤ)
    {w : ModeL2}
    (hw : w ∈ (modePoiseuilleSemigroup ν hν j).toStronglyContinuousSemigroup.generator.domain) :
    (modePoiseuilleSemigroup ν hν j).toStronglyContinuousSemigroup.generator ⟨w, hw⟩ =
      modePoiseuilleApply ν j w := by
  have haux : ∀ (G : ModeL2 →ₗ.[ℝ] ModeL2), G = modePoiseuillePMap ν j →
      ∀ (hgw : w ∈ G.domain), G ⟨w, hgw⟩ = modePoiseuilleApply ν j w := by
    rintro G rfl hgw; exact modePoiseuillePMap_apply ν j ⟨w, hgw⟩
  exact haux _ (modePoiseuilleSemigroup_generator ν hν j) hw

private def IsClassicalModeForcing (ν : ℝ) (hν : 0 < ν) (j : ℤ) (g : ℝ → ModeL2) : Prop :=
  ContinuousOn g (Set.Ici 0) ∧
    ∃ Ag : ℝ → ModeL2, ContinuousOn Ag (Set.Ici 0) ∧
      ∀ s : ℝ, 0 ≤ s →
        ∃ hs : g s ∈ (modePoiseuilleSemigroup ν hν j).toStronglyContinuousSemigroup.domain,
          (modePoiseuilleSemigroup ν hν j).toStronglyContinuousSemigroup.generator
            ⟨g s, by
              rw [TauCeti.Semigroups.StronglyContinuousSemigroup.generator_domain]; exact hs⟩ =
            Ag s

private lemma resolvent_generator_eq (ν : ℝ) (hν : 0 < ν) (j : ℤ) (k : ℝ) (hk : 0 < k)
    (x : ModeL2) :
    ∃ hs : (modePoiseuilleSemigroup ν hν j).resolvent k hk x ∈
        (modePoiseuilleSemigroup ν hν j).toStronglyContinuousSemigroup.domain,
      (modePoiseuilleSemigroup ν hν j).toStronglyContinuousSemigroup.generator
        ⟨(modePoiseuilleSemigroup ν hν j).resolvent k hk x, by
          rw [TauCeti.Semigroups.StronglyContinuousSemigroup.generator_domain]; exact hs⟩ =
        k • (modePoiseuilleSemigroup ν hν j).resolvent k hk x - x := by
  refine ⟨(modePoiseuilleSemigroup ν hν j).resolvent_mem_domain k hk x, ?_⟩
  have hinv := (modePoiseuilleSemigroup ν hν j).resolventRightInv k hk x
  calc (modePoiseuilleSemigroup ν hν j).toStronglyContinuousSemigroup.generator
        ⟨(modePoiseuilleSemigroup ν hν j).resolvent k hk x, _⟩
      = k • (modePoiseuilleSemigroup ν hν j).resolvent k hk x -
          (k • (modePoiseuilleSemigroup ν hν j).resolvent k hk x -
            (modePoiseuilleSemigroup ν hν j).toStronglyContinuousSemigroup.generator
              ⟨(modePoiseuilleSemigroup ν hν j).resolvent k hk x, _⟩) :=
        (sub_sub_cancel _ _).symm
    _ = k • (modePoiseuilleSemigroup ν hν j).resolvent k hk x - x := by rw [hinv]

private lemma isClassicalModeForcing_resolvent (ν : ℝ) (hν : 0 < ν) (j : ℤ) {k : ℝ}
    (hk : 0 < k) {h : ℝ → ModeL2} (hh : Continuous h) :
    IsClassicalModeForcing ν hν j
      (fun s : ℝ ↦ (modePoiseuilleSemigroup ν hν j).resolvent k hk (k • h s)) := by
  have hg_cont : Continuous
      (fun s : ℝ ↦ (modePoiseuilleSemigroup ν hν j).resolvent k hk (k • h s)) :=
    ((modePoiseuilleSemigroup ν hν j).resolvent k hk).continuous.comp
      ((continuous_const_smul k).comp hh)
  refine ⟨hg_cont.continuousOn, fun s : ℝ ↦
      k • (modePoiseuilleSemigroup ν hν j).resolvent k hk (k • h s) - k • h s,
    (((continuous_const_smul k).comp hg_cont).sub
      ((continuous_const_smul k).comp hh)).continuousOn,
    fun s _ ↦ resolvent_generator_eq ν hν j k hk (k • h s)⟩

private lemma isClassicalModeForcing_sub {ν : ℝ} {hν : 0 < ν} {j : ℤ} {g₁ g₂ : ℝ → ModeL2}
    (hg₁ : IsClassicalModeForcing ν hν j g₁) (hg₂ : IsClassicalModeForcing ν hν j g₂) :
    IsClassicalModeForcing ν hν j (g₁ - g₂) := by
  rcases hg₁ with ⟨hg₁_cont, Ag₁, hAg₁_cont, hAg₁⟩
  rcases hg₂ with ⟨hg₂_cont, Ag₂, hAg₂_cont, hAg₂⟩
  refine ⟨hg₁_cont.sub hg₂_cont, Ag₁ - Ag₂, hAg₁_cont.sub hAg₂_cont, fun s hs ↦ ?_⟩
  rcases hAg₁ s hs with ⟨hs₁, hgen₁⟩; rcases hAg₂ s hs with ⟨hs₂, hgen₂⟩
  refine ⟨Submodule.sub_mem _ hs₁ hs₂, ?_⟩
  have h1 := modePoiseuilleSemigroup_generator_apply ν hν j
    (by rw [TauCeti.Semigroups.StronglyContinuousSemigroup.generator_domain]; exact hs₁)
  have h2 := modePoiseuilleSemigroup_generator_apply ν hν j
    (by rw [TauCeti.Semigroups.StronglyContinuousSemigroup.generator_domain]; exact hs₂)
  have h12 := modePoiseuilleSemigroup_generator_apply ν hν j
    (by
      rw [TauCeti.Semigroups.StronglyContinuousSemigroup.generator_domain]
      exact Submodule.sub_mem _ hs₁ hs₂)
  have hmem₁ : MemModePoiseuilleDomain j (g₁ s) :=
    (mem_modePoiseuilleDomainSubmodule j).mp ((modePoiseuilleSemigroup_domain ν hν j).symm ▸ hs₁)
  have hmem₂ : MemModePoiseuilleDomain j (g₂ s) :=
    (mem_modePoiseuilleDomainSubmodule j).mp ((modePoiseuilleSemigroup_domain ν hν j).symm ▸ hs₂)
  have hneg : modePoiseuilleApply ν j (-g₂ s) = -modePoiseuilleApply ν j (g₂ s) := by
    rw [← neg_one_smul ℂ (g₂ s), modePoiseuilleApply_smul ν (-1) hmem₂, neg_one_smul]
  dsimp only [Pi.sub_apply]
  rw [h12, sub_eq_add_neg, modePoiseuilleApply_add ν hmem₁
    (memModePoiseuilleDomain_neg hmem₂), hneg, ← sub_eq_add_neg, ← h1, ← h2, hgen₁, hgen₂]

private lemma modeDuhamel_energy_eq_classical (ν : ℝ) (hν : 0 < ν) (j : ℤ)
    {w₀ : ModeL2} (hw₀ : w₀ ∈ modePoiseuilleDomainSubmodule j) {g : ℝ → ModeL2}
    (hg : IsClassicalModeForcing ν hν j g) {T : ℝ} (hT : 0 ≤ T) :
    (∀ t : ℝ, 0 ≤ t → MemModePoiseuilleDomain j (modeDuhamel ν hν j w₀ g t)) ∧
      ContinuousOn (fun t : ℝ ↦ modeDerivY (modeDuhamel ν hν j w₀ g t)) (Set.Ici 0) ∧
      ContinuousOn (fun t : ℝ ↦ modeGradNormSq j (modeDuhamel ν hν j w₀ g t)) (Set.Ici 0) ∧
      ‖modeDuhamel ν hν j w₀ g T‖ ^ 2 +
          2 * ν * ∫ s in (0 : ℝ)..T, modeGradNormSq j (modeDuhamel ν hν j w₀ g s) =
        ‖w₀‖ ^ 2 + 2 * ∫ s in (0 : ℝ)..T, (⟪g s, modeDuhamel ν hν j w₀ g s⟫_ℂ).re := by
  let S := (modePoiseuilleSemigroup ν hν j).toStronglyContinuousSemigroup
  rcases hg with ⟨hg_cont, Ag, hAg_cont, hAg⟩
  have hw₀_dom : w₀ ∈ S.domain := by rwa [modePoiseuilleSemigroup_domain ν hν j]
  have hsol := S.isInhomogeneousClassicalSolution_duhamel hw₀_dom hg_cont ⟨Ag, hAg_cont, hAg⟩
  have hu_eq : ∀ t : ℝ, modeDuhamel ν hν j w₀ g t = S.duhamel g w₀ t := fun t ↦ by
    rw [modeDuhamel_def, S.duhamel_apply]
  have hmem_dom : ∀ t : ℝ, 0 ≤ t → MemModePoiseuilleDomain j (modeDuhamel ν hν j w₀ g t) :=
    fun t ht ↦ by
      rw [hu_eq t, ← mem_modePoiseuilleDomainSubmodule j, ← modePoiseuilleSemigroup_domain ν hν j]
      exact S.generator_domain ▸ hsol.mem_domain ht
  have hderiv_u : ∀ t : ℝ, 0 ≤ t →
      HasDerivWithinAt (modeDuhamel ν hν j w₀ g)
        (modePoiseuilleApply ν j (modeDuhamel ν hν j w₀ g t) + g t) (Set.Ici 0) t := fun t ht ↦
    ((hsol.hasDerivWithinAt ht).congr (fun s _ ↦ hu_eq s) (hu_eq t)).congr_deriv (by
      rw [hu_eq t, modePoiseuilleSemigroup_generator_apply ν hν j (hsol.mem_domain ht)])
  rcases (TauCeti.Semigroups.isInhomogeneousClassicalSolution_iff.mp hsol).2 with
    ⟨u', hu'_cont, hu'_eq⟩
  have hA_cont : ContinuousOn (fun t : ℝ ↦ modePoiseuilleApply ν j (modeDuhamel ν hν j w₀ g t))
      (Set.Ici 0) := by
    refine (hu'_cont.sub hg_cont).congr fun t ht ↦ ?_
    obtain ⟨hut, _, hu't⟩ := hu'_eq t ht
    dsimp only [Pi.sub_apply]
    rw [hu't, modePoiseuilleSemigroup_generator_apply ν hν j hut, add_sub_cancel_right, hu_eq t]
  have hu_cont : ContinuousOn (modeDuhamel ν hν j w₀ g) (Set.Ici 0) :=
    hsol.continuousOn.congr fun s _ ↦ hu_eq s
  have hdy_cont : ContinuousOn (fun t : ℝ ↦ modeDerivY (modeDuhamel ν hν j w₀ g t))
      (Set.Ici 0) := by
    intro t₀ ht₀; rw [Metric.continuousWithinAt_iff]; intro ε hε
    have hε2 : 0 < ν * ε ^ 2 := by positivity
    obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := Metric.continuousWithinAt_iff.mp (hu_cont t₀ ht₀)
      (Real.sqrt (ν * ε ^ 2)) (Real.sqrt_pos.mpr hε2)
    obtain ⟨δ₂, hδ₂_pos, hδ₂⟩ := Metric.continuousWithinAt_iff.mp (hA_cont t₀ ht₀)
      (Real.sqrt (ν * ε ^ 2)) (Real.sqrt_pos.mpr hε2)
    refine ⟨min δ₁ δ₂, lt_min hδ₁_pos hδ₂_pos, fun t ht_ici ht_dist ↦ ?_⟩
    have hmem_t := hmem_dom t ht_ici; have hmem_t₀ := hmem_dom t₀ ht₀
    have hA_sub : modePoiseuilleApply ν j
          (modeDuhamel ν hν j w₀ g t - modeDuhamel ν hν j w₀ g t₀) =
        modePoiseuilleApply ν j (modeDuhamel ν hν j w₀ g t) -
          modePoiseuilleApply ν j (modeDuhamel ν hν j w₀ g t₀) := by
      rw [sub_eq_add_neg, modePoiseuilleApply_add ν hmem_t (memModePoiseuilleDomain_neg hmem_t₀),
        ← neg_one_smul ℂ, modePoiseuilleApply_smul ν (-1) hmem_t₀, neg_one_smul, sub_eq_add_neg]
    have hdy_sub := modeDerivY_sub (memModeH1_of_memModeH2 hmem_t.1)
      (memModeH1_of_memModeH2 hmem_t₀.1)
    have hre := re_inner_modePoiseuilleApply_self ν (memModePoiseuilleDomain_sub hmem_t hmem_t₀)
    have hsq_le : ν * ‖modeDerivY (modeDuhamel ν hν j w₀ g t) -
        modeDerivY (modeDuhamel ν hν j w₀ g t₀)‖ ^ 2 ≤
        ‖modePoiseuilleApply ν j (modeDuhamel ν hν j w₀ g t) -
          modePoiseuilleApply ν j (modeDuhamel ν hν j w₀ g t₀)‖ *
          ‖modeDuhamel ν hν j w₀ g t - modeDuhamel ν hν j w₀ g t₀‖ := by
      calc ν * ‖modeDerivY (modeDuhamel ν hν j w₀ g t) -
            modeDerivY (modeDuhamel ν hν j w₀ g t₀)‖ ^ 2
          ≤ ν * ((j : ℝ) ^ 2 * ‖modeDuhamel ν hν j w₀ g t - modeDuhamel ν hν j w₀ g t₀‖ ^ 2 +
              ‖modeDerivY (modeDuhamel ν hν j w₀ g t -
                modeDuhamel ν hν j w₀ g t₀)‖ ^ 2) := by
            rw [← hdy_sub]; nlinarith [sq_nonneg ((j : ℝ) *
              ‖modeDuhamel ν hν j w₀ g t - modeDuhamel ν hν j w₀ g t₀‖)]
        _ = -(⟪modePoiseuilleApply ν j
              (modeDuhamel ν hν j w₀ g t - modeDuhamel ν hν j w₀ g t₀),
              modeDuhamel ν hν j w₀ g t - modeDuhamel ν hν j w₀ g t₀⟫_ℂ).re := by rw [hre]; ring
        _ ≤ _ := by
            rw [hA_sub, ← mode_re_inner_eq]; exact (neg_le_abs _).trans (abs_real_inner_le_norm _ _)
    have hprod_lt :
        ‖modePoiseuilleApply ν j (modeDuhamel ν hν j w₀ g t) -
          modePoiseuilleApply ν j (modeDuhamel ν hν j w₀ g t₀)‖ *
          ‖modeDuhamel ν hν j w₀ g t - modeDuhamel ν hν j w₀ g t₀‖ < ν * ε ^ 2 := by
      rw [← dist_eq_norm, ← dist_eq_norm, ← Real.mul_self_sqrt hε2.le]
      exact mul_lt_mul'' (hδ₂ ht_ici (lt_of_lt_of_le ht_dist (min_le_right _ _)))
        (hδ₁ ht_ici (lt_of_lt_of_le ht_dist (min_le_left _ _))) dist_nonneg dist_nonneg
    rw [dist_eq_norm]
    exact (abs_lt_of_sq_lt_sq' (lt_of_mul_lt_mul_left (hsq_le.trans_lt hprod_lt) hν.le) hε.le).2
  have hgrad_cont : ContinuousOn (fun t : ℝ ↦ modeGradNormSq j (modeDuhamel ν hν j w₀ g t))
      (Set.Ici 0) := by
    rw [show (fun t : ℝ ↦ modeGradNormSq j (modeDuhamel ν hν j w₀ g t)) =
      fun t : ℝ ↦ (j : ℝ) ^ 2 * ‖modeDuhamel ν hν j w₀ g t‖ ^ 2 +
        ‖modeDerivY (modeDuhamel ν hν j w₀ g t)‖ ^ 2 from funext fun _ ↦ modeGradNormSq_def j _]
    exact ((hu_cont.norm.pow 2).const_mul ((j : ℝ) ^ 2)).add (hdy_cont.norm.pow 2)
  refine ⟨hmem_dom, hdy_cont, hgrad_cont, ?_⟩
  have hnorm_deriv : ∀ t ∈ Set.Ioo 0 T,
      HasDerivWithinAt (fun s : ℝ ↦ ‖modeDuhamel ν hν j w₀ g s‖ ^ 2)
        (-2 * ν * modeGradNormSq j (modeDuhamel ν hν j w₀ g t) +
          2 * (⟪g t, modeDuhamel ν hν j w₀ g t⟫_ℂ).re) (Set.Ioi t) t := fun t ht ↦ by
    have hcomm1 : ⟪modeDuhamel ν hν j w₀ g t,
          modePoiseuilleApply ν j (modeDuhamel ν hν j w₀ g t)⟫_ℝ =
        ⟪modePoiseuilleApply ν j (modeDuhamel ν hν j w₀ g t),
          modeDuhamel ν hν j w₀ g t⟫_ℝ := real_inner_comm _ _
    have hcomm2 : ⟪modeDuhamel ν hν j w₀ g t, g t⟫_ℝ =
        ⟪g t, modeDuhamel ν hν j w₀ g t⟫_ℝ := real_inner_comm _ _
    refine (((hderiv_u t ht.1.le).mono fun _ hr ↦
      ht.1.le.trans (Set.mem_Ioi.mp hr).le).norm_sq).congr_deriv ?_
    rw [inner_add_right, hcomm1, hcomm2, mode_re_inner_eq, mode_re_inner_eq,
      re_inner_modePoiseuilleApply_self ν (hmem_dom t ht.1.le), modeGradNormSq_def]
    ring
  have hc_inner : Continuous (fun p : ModeL2 × ModeL2 ↦ ⟪p.1, p.2⟫_ℝ) := continuous_inner
  have h2_cont : ContinuousOn (fun s : ℝ ↦ 2 * (⟪g s, modeDuhamel ν hν j w₀ g s⟫_ℂ).re)
      (Set.Icc 0 T) := by
    rw [show (fun s : ℝ ↦ 2 * (⟪g s, modeDuhamel ν hν j w₀ g s⟫_ℂ).re) =
      fun s : ℝ ↦ 2 * ⟪g s,
        modeDuhamel ν hν j w₀ g s⟫_ℝ from funext fun _ ↦ by rw [mode_re_inner_eq]]
    exact (hc_inner.comp_continuousOn ((hg_cont.mono Set.Icc_subset_Ici_self).prodMk
      (hu_cont.mono Set.Icc_subset_Ici_self))).const_mul 2
  have h1_cont : ContinuousOn
      (fun s : ℝ ↦ -2 * ν * modeGradNormSq j (modeDuhamel ν hν j w₀ g s)) (Set.Icc 0 T) :=
    (hgrad_cont.mono Set.Icc_subset_Ici_self).const_mul (-2 * ν)
  have hftc := intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le_real hT
    ((hu_cont.mono Set.Icc_subset_Ici_self).norm.pow 2) hnorm_deriv
    (h1_cont.add h2_cont).integrableOn_Icc
  rw [intervalIntegral.integral_add (h1_cont.intervalIntegrable_of_Icc hT)
      (h2_cont.intervalIntegrable_of_Icc hT), intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul] at hftc
  simp only [Pi.pow_apply, modeDuhamel_zero] at hftc
  linarith

/-! ### 4. Resolvent Approximation & Modewise Energy Identity for General Forcing -/

private lemma tendsto_smul_resolvent_nat (ν : ℝ) (hν : 0 < ν) (j : ℤ) (x : ModeL2) :
    Tendsto
      (fun m : ℕ ↦ (m + 1 : ℝ) • (modePoiseuilleSemigroup ν hν j).resolvent (m + 1 : ℝ)
        (by positivity) x)
      atTop (𝓝 x) := by
  let Sc := modePoiseuilleSemigroup ν hν j
  let S := Sc.toStronglyContinuousSemigroup
  have hrewrite : ∀ m : ℕ,
      (m + 1 : ℝ) • Sc.resolvent (m + 1 : ℝ) (by positivity) x =
        ∫ u in Set.Ioi (0 : ℝ), Real.exp (-u) • S.realOperator (u / (m + 1 : ℝ)) x := fun m ↦ by
    have hm : (0 : ℝ) < m + 1 := by positivity
    have hcomp := MeasureTheory.integral_comp_mul_left_Ioi'
      (fun u : ℝ ↦ Real.exp (-u) • S.realOperator (u / (m + 1 : ℝ)) x) 0 hm
    simp only [mul_zero] at hcomp; rw [Sc.resolvent_apply, ← hcomp]
    exact congrArg _ (setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ by
      rw [mul_div_cancel_left₀ t hm.ne'])
  have hmeas : ∀ m : ℕ, AEStronglyMeasurable
      (fun u : ℝ ↦ Real.exp (-u) • S.realOperator (u / (m + 1 : ℝ)) x)
      (volume.restrict (Set.Ioi (0 : ℝ))) := fun m ↦
    ((Real.continuous_exp.comp continuous_neg).smul
      ((S.continuous_realOperator_apply x).comp
        (continuous_id.div_const (m + 1 : ℝ)))).aestronglyMeasurable
  have hbound : ∀ m : ℕ, ∀ᵐ u ∂volume.restrict (Set.Ioi (0 : ℝ)),
      ‖Real.exp (-u) • S.realOperator (u / (m + 1 : ℝ)) x‖ ≤ ‖x‖ * Real.exp (-u) := fun m ↦ by
    filter_upwards with u
    rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le, mul_comm (Real.exp (-u))]
    exact mul_le_mul_of_nonneg_right ((ContinuousLinearMap.le_opNorm _ _).trans
      (mul_le_of_le_one_left (norm_nonneg _) (Sc.contracting_real _))) (Real.exp_pos _).le
  have hlim_pt : ∀ᵐ u ∂volume.restrict (Set.Ioi (0 : ℝ)),
      Tendsto (fun m : ℕ ↦ Real.exp (-u) • S.realOperator (u / (m + 1 : ℝ)) x)
        atTop (𝓝 (Real.exp (-u) • x)) := by
    filter_upwards with u
    have hdiv : Tendsto (fun m : ℕ ↦ u / (m + 1 : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop
        (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    have hlim_op := (S.realOperator_continuousAt_zero x).tendsto.comp hdiv
    rw [S.realOperator_zero_apply x] at hlim_op
    exact tendsto_const_nhds.smul hlim_op
  have hlim := tendsto_integral_of_dominated_convergence (fun u : ℝ ↦ ‖x‖ * Real.exp (-u))
    hmeas ((integrableOn_exp_neg_Ioi 0).const_mul ‖x‖) hbound hlim_pt
  rw [show (∫ u in Set.Ioi (0 : ℝ), Real.exp (-u) • x) = x by
    rw [integral_smul_const, integral_exp_neg_Ioi_zero, one_smul]] at hlim
  exact hlim.congr fun m ↦ (hrewrite m).symm

private lemma exists_classicalModeForcing_approx (ν : ℝ) (hν : 0 < ν) (j : ℤ)
    (w₀ : ModeL2) {T : ℝ} (_hT : 0 ≤ T) {f : ℝ → ModeL2}
    (hf : IntegrableOn f (Set.Ioc 0 T) volume) :
    ∃ (w : ℕ → ModeL2) (g : ℕ → ℝ → ModeL2),
      (∀ n : ℕ, w n ∈ modePoiseuilleDomainSubmodule j) ∧
      (∀ n : ℕ, IsClassicalModeForcing ν hν j (g n)) ∧
      Tendsto w atTop (𝓝 w₀) ∧
      (∀ n : ℕ, ∫ s in Set.Ioc 0 T, ‖f s - g n s‖ ≤ 1 / (n + 1 : ℝ)) := by
  let Sc := modePoiseuilleSemigroup ν hν j
  have hdense : Dense (modePoiseuilleDomainSubmodule j : Set ModeL2) := by
    rw [← modePoiseuillePMap_domain ν j]; exact dense_modePoiseuillePMap_domain ν j
  have hw_ex : ∀ n : ℕ, ∃ y ∈ modePoiseuilleDomainSubmodule j, dist y w₀ < 1 / (n + 1 : ℝ) :=
    fun n ↦ by
      obtain ⟨y, hy, hdy⟩ := Metric.mem_closure_iff.mp (hdense w₀) (1 / (n + 1 : ℝ)) (by positivity)
      exact ⟨y, hy, dist_comm w₀ y ▸ hdy⟩
  choose w hw_dom hw_dist using hw_ex
  have hf_ind : Integrable ((Set.Ioc 0 T).indicator f) volume :=
    MeasureTheory.IntegrableOn.integrable_indicator hf measurableSet_Ioc
  have hh_ex : ∀ n : ℕ, ∃ h : ℝ → ModeL2, Continuous h ∧ Integrable h volume ∧
      ∫ s in Set.Ioc 0 T, ‖f s - h s‖ ≤ 1 / (2 * (n + 1 : ℝ)) := fun n ↦ by
    obtain ⟨h, _, hh_int_le, hh_cont, hh_int⟩ :=
      MeasureTheory.Integrable.exists_hasCompactSupport_integral_sub_le hf_ind
        (show (0 : ℝ) < 1 / (2 * (n + 1 : ℝ)) by positivity)
    refine ⟨h, hh_cont, hh_int, ?_⟩
    have hnorm_int : Integrable (fun s ↦ ‖(Set.Ioc 0 T).indicator f s - h s‖) volume := by
      simpa only [Pi.sub_apply] using (hf_ind.sub hh_int).norm
    have hmono : ∫ s in Set.Ioc 0 T, ‖(Set.Ioc 0 T).indicator f s - h s‖ ≤
        ∫ s : ℝ, ‖(Set.Ioc 0 T).indicator f s - h s‖ :=
      setIntegral_le_integral hnorm_int (ae_of_all _ fun _ ↦ norm_nonneg _)
    have hcongr : ∫ s in Set.Ioc 0 T, ‖f s - h s‖ =
        ∫ s in Set.Ioc 0 T, ‖(Set.Ioc 0 T).indicator f s - h s‖ :=
      setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ by simp [Set.indicator_of_mem hs]
    linarith
  choose h hh_cont hh_int hh_err using hh_ex
  have hm_ex : ∀ n : ℕ, ∃ m : ℕ,
      ∫ s in Set.Ioc 0 T,
        ‖(m + 1 : ℝ) • Sc.resolvent (m + 1 : ℝ) (by positivity) (h n s) - h n s‖ <
          1 / (2 * (n + 1 : ℝ)) := fun n ↦ by
    have hmeas : ∀ m : ℕ, AEStronglyMeasurable
        (fun s : ℝ ↦
          ‖(m + 1 : ℝ) • Sc.resolvent (m + 1 : ℝ) (by positivity) (h n s) - h n s‖)
        (volume.restrict (Set.Ioc 0 T)) := fun m ↦
      (((continuous_const_smul (m + 1 : ℝ)).comp
        (Sc.resolvent (m + 1 : ℝ) (by positivity)).continuous).comp
        (hh_cont n) |>.sub (hh_cont n)).norm.aestronglyMeasurable
    have hbound : ∀ m : ℕ, ∀ᵐ s ∂volume.restrict (Set.Ioc 0 T),
        ‖‖(m + 1 : ℝ) • Sc.resolvent (m + 1 : ℝ) (by positivity) (h n s) - h n s‖‖ ≤
          2 * ‖h n s‖ := fun m ↦ by
      filter_upwards with s; rw [Real.norm_of_nonneg (norm_nonneg _)]
      have hm : (0 : ℝ) < m + 1 := by positivity
      have hres : ‖(m + 1 : ℝ) • Sc.resolvent (m + 1 : ℝ) hm (h n s)‖ ≤ ‖h n s‖ := by
        rw [norm_smul, Real.norm_of_nonneg hm.le]
        calc (m + 1 : ℝ) * ‖Sc.resolvent (m + 1 : ℝ) hm (h n s)‖
            ≤ (m + 1 : ℝ) * ((1 / (m + 1 : ℝ)) * ‖h n s‖) := by
              gcongr; exact (ContinuousLinearMap.le_opNorm _ _).trans
                (mul_le_mul_of_nonneg_right (Sc.resolvent_norm_le _ _) (norm_nonneg _))
          _ = ‖h n s‖ := by field_simp [hm.ne']
      linarith [norm_sub_le ((m + 1 : ℝ) • Sc.resolvent (m + 1 : ℝ) hm (h n s)) (h n s)]
    have hpt : ∀ᵐ s ∂volume.restrict (Set.Ioc 0 T),
        Tendsto (fun m : ℕ ↦
          ‖(m + 1 : ℝ) • Sc.resolvent (m + 1 : ℝ) (by positivity) (h n s) - h n s‖)
          atTop (𝓝 0) := by
      filter_upwards with s
      simpa only [sub_self, norm_zero] using
        ((tendsto_smul_resolvent_nat ν hν j (h n s)).sub_const (h n s)).norm
    have hlim := tendsto_integral_of_dominated_convergence (fun s : ℝ ↦ 2 * ‖h n s‖)
      hmeas ((hh_int n).integrableOn.norm.const_mul 2) hbound hpt
    simp only [integral_zero] at hlim
    exact (hlim.eventually (eventually_lt_nhds (by positivity : (0 : ℝ) < 1 / (2 * (n +
      1 : ℝ))))).exists
  choose m hm_err using hm_ex
  let g : ℕ → ℝ → ModeL2 := fun n s ↦
    Sc.resolvent (m n + 1 : ℝ) (by positivity) ((m n + 1 : ℝ) • h n s)
  refine ⟨w, g, hw_dom, fun n ↦ isClassicalModeForcing_resolvent ν hν j (by positivity) (hh_cont n),
    ?_, fun n ↦ ?_⟩
  · refine Metric.tendsto_atTop.mpr fun ε hε ↦ ?_
    obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
    exact ⟨N, fun n hn ↦ (hw_dist n).trans_le ((one_div_le_one_div_of_le (by positivity)
      (by exact_mod_cast Nat.succ_le_succ hn)).trans hN.le)⟩
  · have hg_eq : ∀ s : ℝ,
        g n s = (m n + 1 : ℝ) • Sc.resolvent (m n + 1 : ℝ) (by positivity) (h n s) :=
      fun s ↦ (Sc.resolvent (m n + 1 : ℝ) _).map_smul _ _
    have hint₁ : IntegrableOn (fun s ↦ ‖f s - h n s‖) (Set.Ioc 0 T) volume :=
      (hf.sub (hh_int n).integrableOn).norm
    have hg_cont : Continuous (g n) := (Sc.resolvent (m n + 1 : ℝ) _).continuous.comp
      ((continuous_const_smul (m n + 1 : ℝ)).comp (hh_cont n))
    have hg_int : IntegrableOn (g n) (Set.Ioc 0 T) volume :=
      hg_cont.continuousOn.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
    have hint₂ : IntegrableOn (fun s ↦ ‖g n s - h n s‖) (Set.Ioc 0 T) volume :=
      ((hg_cont.sub (hh_cont n)).continuousOn.integrableOn_Icc.mono_set
        Set.Ioc_subset_Icc_self).norm
    have hint_le : ∫ s in Set.Ioc 0 T, ‖f s - g n s‖ ≤
        (∫ s in Set.Ioc 0 T, ‖f s - h n s‖) + ∫ s in Set.Ioc 0 T, ‖g n s - h n s‖ := by
      rw [← integral_add hint₁ hint₂]
      refine setIntegral_mono_on (hf.sub hg_int).norm (hint₁.add hint₂) measurableSet_Ioc
        fun s _ ↦ by rw [show f s - g n s =
          (f s - h n s) - (g n s - h n s) by abel]; exact norm_sub_le _ _
    have h2 : ∫ s in Set.Ioc 0 T, ‖g n s - h n s‖ < 1 / (2 * (n + 1 : ℝ)) := by
      simpa only [hg_eq] using hm_err n
    have hsum_half : (1 : ℝ) / (2 * (n + 1 : ℝ)) + 1 / (2 * (n + 1 : ℝ)) = 1 / (n + 1 : ℝ) := by
      field_simp; ring
    linarith [hh_err n]

private lemma modeDuhamel_diff_grad_bound (ν : ℝ) (hν : 0 < ν) (j : ℤ) {T : ℝ} (hT : 0 ≤ T)
    {w₁ w₂ : ModeL2} (hw₁ : w₁ ∈ modePoiseuilleDomainSubmodule j)
    (hw₂ : w₂ ∈ modePoiseuilleDomainSubmodule j) {g₁ g₂ : ℝ → ModeL2}
    (hg₁ : IsClassicalModeForcing ν hν j g₁) (hg₂ : IsClassicalModeForcing ν hν j g₂) :
    2 * ν * ∫ s in (0 : ℝ)..T,
        ‖modeDerivY (modeDuhamel ν hν j w₁ g₁ s) - modeDerivY (modeDuhamel ν hν j w₂ g₂ s)‖ ^ 2 ≤
      2 * (‖w₁ - w₂‖ + ∫ s in Set.Ioc 0 T, ‖g₁ s - g₂ s‖) ^ 2 := by
  have hg₁_int : IntegrableOn g₁ (Set.Ioc 0 T) volume :=
    (hg₁.1.mono Set.Icc_subset_Ici_self).integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
  have hg₂_int : IntegrableOn g₂ (Set.Ioc 0 T) volume :=
    (hg₂.1.mono Set.Icc_subset_Ici_self).integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
  have hcl₁ := modeDuhamel_energy_eq_classical ν hν j hw₁ hg₁ hT
  have hcl₂ := modeDuhamel_energy_eq_classical ν hν j hw₂ hg₂ hT
  have hcl₁₂ := modeDuhamel_energy_eq_classical ν hν j (Submodule.sub_mem _ hw₁ hw₂)
    (isClassicalModeForcing_sub hg₁ hg₂) hT
  let v := modeDuhamel ν hν j (w₁ - w₂) (g₁ - g₂)
  let M : ℝ := ‖w₁ - w₂‖ + ∫ s in Set.Ioc 0 T, ‖g₁ s - g₂ s‖
  have hM_nn : 0 ≤ M := add_nonneg (norm_nonneg _)
    (setIntegral_nonneg measurableSet_Ioc fun _ _ ↦ norm_nonneg _)
  have hv_bd : ∀ s ∈ Set.Icc 0 T, ‖v s‖ ≤ M := fun s hs ↦ by
    have hle := norm_modeDuhamel_le ν hν j (w₁ - w₂)
      ((hg₁_int.sub hg₂_int).mono_set (Set.Ioc_subset_Ioc_right hs.2))
    dsimp only [Pi.sub_apply] at hle
    exact hle.trans (add_le_add le_rfl (integral_norm_Ioc_le (hg₁_int.sub hg₂_int) hs.2))
  have h_rhs : ‖w₁ - w₂‖ ^ 2 + 2 * ∫ s in (0 : ℝ)..T, (⟪(g₁ - g₂) s, v s⟫_ℂ).re ≤
      2 * M ^ 2 := by
    have hint_le : ∫ s in (0 : ℝ)..T, (⟪(g₁ - g₂) s, v s⟫_ℂ).re ≤
        M * ∫ s in Set.Ioc 0 T, ‖g₁ s - g₂ s‖ := by
      rw [intervalIntegral.integral_of_le hT, ← integral_const_mul]
      have hpair_int : IntegrableOn (fun s : ℝ ↦ (⟪(g₁ - g₂) s, v s⟫_ℂ).re)
          (Set.Ioc 0 T) volume :=
        ((Complex.continuous_re.comp continuous_inner).comp_continuousOn
          (((hg₁.1.sub hg₂.1).mono Set.Icc_subset_Ici_self).prodMk
            (continuousOn_modeDuhamel_Icc ν hν j (w₁ - w₂) hT
              (hg₁_int.sub hg₂_int)))).integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
      refine setIntegral_mono_on hpair_int ((hg₁_int.sub hg₂_int).norm.const_mul M)
        measurableSet_Ioc fun s hs ↦ ?_
      dsimp only [Pi.sub_apply]; rw [← mode_re_inner_eq]
      exact ((le_abs_self _).trans (abs_real_inner_le_norm _ _)).trans
        ((mul_le_mul_of_nonneg_left (hv_bd s ⟨hs.1.le, hs.2⟩) (norm_nonneg _)).trans_eq
          (mul_comm _ _))
    have ha_le : ‖w₁ - w₂‖ ≤ M := le_add_of_nonneg_right
      (setIntegral_nonneg measurableSet_Ioc fun _ _ ↦ norm_nonneg _)
    have hb_le : ∫ s in Set.Ioc 0 T, ‖g₁ s - g₂ s‖ ≤ M := le_add_of_nonneg_left (norm_nonneg _)
    nlinarith [sq_nonneg M, sq_nonneg ‖w₁ - w₂‖]
  have h_lhs : 2 * ν * ∫ s in (0 : ℝ)..T,
        ‖modeDerivY (modeDuhamel ν hν j w₁ g₁ s) - modeDerivY (modeDuhamel ν hν j w₂ g₂ s)‖ ^ 2 ≤
      ‖v T‖ ^ 2 + 2 * ν * ∫ s in (0 : ℝ)..T, modeGradNormSq j (v s) := by
    have hle_int : ∫ s in (0 : ℝ)..T,
          ‖modeDerivY (modeDuhamel ν hν j w₁ g₁ s) - modeDerivY (modeDuhamel ν hν j w₂ g₂ s)‖ ^ 2 ≤
        ∫ s in (0 : ℝ)..T, modeGradNormSq j (v s) := by
      rw [intervalIntegral.integral_of_le hT, intervalIntegral.integral_of_le hT]
      refine setIntegral_mono_on
        ((((hcl₁.2.1.sub hcl₂.2.1).mono
          Set.Icc_subset_Ici_self).norm.pow 2).integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self)
        ((hcl₁₂.2.2.1.mono Set.Icc_subset_Ici_self).integrableOn_Icc.mono_set
          Set.Ioc_subset_Icc_self) measurableSet_Ioc fun s hs ↦ ?_
      have hsub_dy : modeDerivY (modeDuhamel ν hν j w₁ g₁ s) -
            modeDerivY (modeDuhamel ν hν j w₂ g₂ s) = modeDerivY (v s) := by
        dsimp only [v]
        rw [← modeDuhamel_sub_eq ν hν j w₁ w₂ (hg₁_int.mono_set (Set.Ioc_subset_Ioc_right hs.2))
          (hg₂_int.mono_set (Set.Ioc_subset_Ioc_right hs.2))]
        exact (modeDerivY_sub (memModeH1_of_memModeH2 (hcl₁.1 s hs.1.le).1)
          (memModeH1_of_memModeH2 (hcl₂.1 s hs.1.le).1)).symm
      rw [hsub_dy, modeGradNormSq_def]
      linarith [sq_nonneg ((j : ℝ) * ‖v s‖)]
    linarith [mul_le_mul_of_nonneg_left hle_int (by positivity : 0 ≤ 2 * ν), sq_nonneg ‖v T‖]
  linarith [hcl₁₂.2.2.2]

private lemma modeDuhamel_approx_unif_and_bounds (ν : ℝ) (hν : 0 < ν) (j : ℤ) {T : ℝ}
    (_hT : 0 ≤ T) {w₀ : ModeL2} {f : ℝ → ModeL2} (hf : IntegrableOn f (Set.Ioc 0 T) volume)
    {w : ℕ → ModeL2} {g : ℕ → ℝ → ModeL2}
    (hg_cont : ∀ n : ℕ, ContinuousOn (g n) (Set.Ici 0))
    (hw_lim : Tendsto w atTop (𝓝 w₀))
    (hg_err : ∀ n : ℕ, ∫ s in Set.Ioc 0 T, ‖f s - g n s‖ ≤ 1 / (n + 1 : ℝ)) :
    (∀ n : ℕ, IntegrableOn (g n) (Set.Ioc 0 T) volume) ∧
      (∀ n : ℕ, ∀ s ∈ Set.Icc 0 T,
        ‖modeDuhamel ν hν j (w n) (g n) s - modeDuhamel ν hν j w₀ f s‖ ≤
          ‖w n - w₀‖ + ∫ r in Set.Ioc 0 T, ‖g n r - f r‖) ∧
      Tendsto (fun n : ℕ ↦ ‖w n - w₀‖ + ∫ s in Set.Ioc 0 T, ‖g n s - f s‖) atTop (𝓝 0) ∧
      ∃ B : ℝ, 0 ≤ B ∧ (∀ s ∈ Set.Icc 0 T, ‖modeDuhamel ν hν j w₀ f s‖ ≤ B) ∧
        ∀ n : ℕ, ∀ s ∈ Set.Icc 0 T, ‖modeDuhamel ν hν j (w n) (g n) s‖ ≤ B := by
  have hg_int : ∀ n : ℕ, IntegrableOn (g n) (Set.Ioc 0 T) volume := fun n ↦
    ((hg_cont n).mono Set.Icc_subset_Ici_self).integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
  have hu_unif : ∀ n : ℕ, ∀ s ∈ Set.Icc 0 T,
      ‖modeDuhamel ν hν j (w n) (g n) s - modeDuhamel ν hν j w₀ f s‖ ≤
        ‖w n - w₀‖ + ∫ r in Set.Ioc 0 T, ‖g n r - f r‖ := fun n s hs ↦ by
    have hle := norm_modeDuhamel_le ν hν j (w n - w₀)
      (((hg_int n).mono_set (Set.Ioc_subset_Ioc_right hs.2)).sub
        (hf.mono_set (Set.Ioc_subset_Ioc_right hs.2)))
    rw [← modeDuhamel_sub_eq ν hν j (w n) w₀ ((hg_int n).mono_set (Set.Ioc_subset_Ioc_right hs.2))
      (hf.mono_set (Set.Ioc_subset_Ioc_right hs.2))] at hle
    dsimp only [Pi.sub_apply] at hle
    exact hle.trans (add_le_add le_rfl (integral_norm_Ioc_le ((hg_int n).sub hf) hs.2))
  have herr_lim : Tendsto (fun n : ℕ ↦ ‖w n - w₀‖ + ∫ s in Set.Ioc 0 T, ‖g n s - f s‖)
      atTop (𝓝 0) := by
    have hg_norm : Tendsto (fun n : ℕ ↦ ∫ s in Set.Ioc 0 T, ‖g n s - f s‖) atTop (𝓝 0) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
        (tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))
        (fun _ ↦ setIntegral_nonneg measurableSet_Ioc fun _ _ ↦ norm_nonneg _)
        (fun n ↦ by simpa only [norm_sub_rev] using hg_err n)
    simpa only [sub_self, norm_zero, add_zero] using (hw_lim.sub_const w₀).norm.add hg_norm
  obtain ⟨N₀, hN₀⟩ := Metric.tendsto_atTop.mp hw_lim 1 one_pos
  let Bw : ℝ := ‖w₀‖ + 1 + ∑ k ∈ Finset.range N₀, ‖w k‖
  have hBw : ∀ n : ℕ, ‖w n‖ ≤ Bw := fun n ↦ by
    by_cases hn : n < N₀
    · have := Finset.single_le_sum (f := fun k ↦ ‖w k‖) (fun _ _ ↦ norm_nonneg _)
        (Finset.mem_range.mpr hn)
      linarith [norm_nonneg w₀]
    · have h1 : ‖w n - w₀‖ ≤ 1 := by rw [← dist_eq_norm]; exact (hN₀ n (not_lt.mp hn)).le
      have h2 := Finset.sum_nonneg (s := Finset.range N₀) (f := fun k ↦ ‖w k‖)
        fun _ _ ↦ norm_nonneg _
      linarith [norm_sub_norm_le (w n) w₀]
  let B : ℝ := max ‖w₀‖ Bw + (∫ s in Set.Ioc 0 T, ‖f s‖) + 1
  have hB_nn : 0 ≤ B := by
    have := norm_nonneg w₀
    have := setIntegral_nonneg (μ := volume) measurableSet_Ioc fun s (_ : s ∈ Set.Ioc 0 T) ↦
      norm_nonneg (f s)
    linarith [le_max_left ‖w₀‖ Bw]
  refine ⟨hg_int, hu_unif, herr_lim, B, hB_nn, fun s hs ↦ ?_, fun n s hs ↦ ?_⟩
  · have h1 := norm_modeDuhamel_le ν hν j w₀ (hf.mono_set (Set.Ioc_subset_Ioc_right hs.2))
    have h2 := integral_norm_Ioc_le hf hs.2
    linarith [le_max_left ‖w₀‖ Bw]
  · have h1 := norm_modeDuhamel_le ν hν j (w n)
      ((hg_int n).mono_set (Set.Ioc_subset_Ioc_right hs.2))
    have htri := integral_norm_Ioc_le (hg_int n) hs.2
    have hsub_int : IntegrableOn (fun r ↦ ‖f r - g n r‖) (Set.Ioc 0 T) volume :=
      (hf.sub (hg_int n)).norm
    have hsub : ∫ r in Set.Ioc 0 T, ‖g n r‖ ≤
        (∫ r in Set.Ioc 0 T, ‖f r‖) + ∫ r in Set.Ioc 0 T, ‖f r - g n r‖ := by
      rw [← integral_add hf.norm hsub_int]
      refine setIntegral_mono_on (hg_int n).norm (hf.norm.add hsub_int) measurableSet_Ioc
        fun r _ ↦ by
          calc ‖g n r‖ = ‖f r - (f r - g n r)‖ := by congr 1; abel
            _ ≤ ‖f r‖ + ‖f r - g n r‖ := norm_sub_le _ _
    have h1_err : ∫ r in Set.Ioc 0 T, ‖f r - g n r‖ ≤ 1 :=
      (hg_err n).trans (div_le_one_of_le₀ (by linarith : (1 : ℝ) ≤ (n : ℝ) + 1) (by positivity))
    linarith [(hBw n).trans (le_max_right ‖w₀‖ Bw)]

private lemma tendsto_modeDuhamel_forcing_inner (ν : ℝ) (hν : 0 < ν) (j : ℤ) {T : ℝ}
    (hT : 0 ≤ T) {w₀ : ModeL2} {f : ℝ → ModeL2} (hf : IntegrableOn f (Set.Ioc 0 T) volume)
    {w : ℕ → ModeL2} {g : ℕ → ℝ → ModeL2}
    (hg_cont : ∀ k : ℕ, ContinuousOn (g k) (Set.Ici 0))
    (hg_int : ∀ k : ℕ, IntegrableOn (g k) (Set.Ioc 0 T) volume)
    (hu_unif : ∀ k : ℕ, ∀ s ∈ Set.Icc 0 T,
      ‖modeDuhamel ν hν j (w k) (g k) s - modeDuhamel ν hν j w₀ f s‖ ≤
        ‖w k - w₀‖ + ∫ r in Set.Ioc 0 T, ‖g k r - f r‖)
    (herr_lim : Tendsto (fun k : ℕ ↦ ‖w k - w₀‖ + ∫ r in Set.Ioc 0 T, ‖g k r - f r‖) atTop (𝓝 0))
    (hg_err : ∀ k : ℕ, ∫ s in Set.Ioc 0 T, ‖f s - g k s‖ ≤ 1 / (k + 1 : ℝ))
    {B : ℝ} (hB_nn : 0 ≤ B)
    (hB_u : ∀ s ∈ Set.Icc 0 T, ‖modeDuhamel ν hν j w₀ f s‖ ≤ B)
    (hB_un : ∀ k : ℕ, ∀ s ∈ Set.Icc 0 T, ‖modeDuhamel ν hν j (w k) (g k) s‖ ≤ B)
    (ns : ℕ → ℕ) (hns_mono : StrictMono ns) :
    Tendsto (fun k : ℕ ↦
        ∫ s in (0 : ℝ)..T, (⟪g (ns k) s, modeDuhamel ν hν j (w (ns k)) (g (ns k)) s⟫_ℂ).re)
      atTop (𝓝 (∫ s in (0 : ℝ)..T, (⟪f s, modeDuhamel ν hν j w₀ f s⟫_ℂ).re)) := by
  let u := modeDuhamel ν hν j w₀ f
  let uₙ : ℕ → ℝ → ModeL2 := fun k ↦ modeDuhamel ν hν j (w (ns k)) (g (ns k))
  let errTerm : ℕ → ℝ := fun k ↦
    B * (∫ s in Set.Ioc 0 T, ‖g (ns k) s - f s‖) +
      (‖w (ns k) - w₀‖ + ∫ s in Set.Ioc 0 T, ‖g (ns k) s - f s‖) * ∫ s in Set.Ioc 0 T, ‖f s‖
  have hdiv : Tendsto (fun k : ℕ ↦ (1 : ℝ) / (k + 1 : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have herr_k : Tendsto (fun k : ℕ ↦ ∫ s in Set.Ioc 0 T, ‖g (ns k) s - f s‖) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (hdiv.comp hns_mono.tendsto_atTop)
      (fun _ ↦ setIntegral_nonneg (μ := volume) measurableSet_Ioc fun _ _ ↦ norm_nonneg _)
      (fun k ↦ by
        dsimp only [Function.comp_apply]
        calc ∫ s in Set.Ioc 0 T, ‖g (ns k) s - f s‖
            = ∫ s in Set.Ioc 0 T, ‖f s - g (ns k) s‖ :=
              setIntegral_congr_fun measurableSet_Ioc fun s _ ↦ norm_sub_rev _ _
          _ ≤ 1 / ((ns k : ℝ) + 1) := hg_err (ns k))
  have herr_tot : Tendsto errTerm atTop (𝓝 0) := by
    have h1 := (tendsto_const_nhds (x := B)).mul herr_k
    have h2 := (herr_lim.comp hns_mono.tendsto_atTop).mul
      (tendsto_const_nhds (x := ∫ s in Set.Ioc 0 T, ‖f s‖))
    simpa only [errTerm, Function.comp_apply, mul_zero, zero_mul, add_zero] using h1.add h2
  rw [Metric.tendsto_atTop]; intro ε hε
  obtain ⟨K, hK⟩ := Metric.tendsto_atTop.mp herr_tot ε hε
  refine ⟨K, fun k hk ↦ ?_⟩
  have hK_nn : 0 ≤ errTerm k := by
    dsimp only [errTerm]
    exact add_nonneg
      (mul_nonneg hB_nn (setIntegral_nonneg (μ := volume) measurableSet_Ioc fun _ _ ↦
        norm_nonneg _))
      (mul_nonneg (add_nonneg (norm_nonneg _)
        (setIntegral_nonneg (μ := volume) measurableSet_Ioc fun _ _ ↦ norm_nonneg _))
        (setIntegral_nonneg (μ := volume) measurableSet_Ioc fun _ _ ↦ norm_nonneg _))
  have hK' : errTerm k < ε := by
    have := hK k hk; rwa [Real.dist_eq, sub_zero, abs_of_nonneg hK_nn] at this
  have hc_re : Continuous (fun p : ModeL2 × ModeL2 ↦ (⟪p.1, p.2⟫_ℂ).re) :=
    Complex.continuous_re.comp continuous_inner
  have h_int_gn : IntegrableOn (fun s ↦ (⟪g (ns k) s, uₙ k s⟫_ℂ).re) (Set.Ioc 0 T) volume :=
    ((hc_re.comp_continuousOn (((hg_cont (ns k)).mono Set.Icc_subset_Ici_self).prodMk
      (continuousOn_modeDuhamel_Icc ν hν j (w (ns k)) hT
        (hg_int (ns k))))).integrableOn_Icc).mono_set Set.Ioc_subset_Icc_self
  have h_int_f : IntegrableOn (fun s ↦ (⟪f s, u s⟫_ℂ).re) (Set.Ioc 0 T) volume := by
    have hu_meas : AEStronglyMeasurable u (volume.restrict (Set.Ioc 0 T)) :=
      ((continuousOn_modeDuhamel_Icc ν hν j w₀ hT hf).mono
        Set.Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc
    refine (hf.norm.const_mul B).mono'
      (hc_re.comp_aestronglyMeasurable (hf.aestronglyMeasurable.prodMk hu_meas)) ?_
    rw [ae_restrict_iff' measurableSet_Ioc]; filter_upwards with s hs
    rw [Real.norm_eq_abs, ← mode_re_inner_eq]
    exact (abs_real_inner_le_norm _ _).trans
      ((mul_le_mul_of_nonneg_left (hB_u s ⟨hs.1.le, hs.2⟩) (norm_nonneg _)).trans_eq
        (mul_comm _ _))
  let εk := ‖w (ns k) - w₀‖ + ∫ s in Set.Ioc 0 T, ‖g (ns k) s - f s‖
  have hgf_int : IntegrableOn (fun s ↦ ‖g (ns k) s - f s‖) (Set.Ioc 0 T) volume :=
    ((hg_int (ns k)).sub hf).norm
  have hdom : IntegrableOn (fun s ↦ B * ‖g (ns k) s - f s‖ + εk * ‖f s‖)
      (Set.Ioc 0 T) volume := (hgf_int.const_mul B).add (hf.norm.const_mul εk)
  have hdiff_le : ‖∫ s in Set.Ioc 0 T, ((⟪g (ns k) s, uₙ k s⟫_ℂ).re - (⟪f s, u s⟫_ℂ).re)‖ ≤
      errTerm k := by
    refine (norm_integral_le_integral_norm _).trans
      ((setIntegral_mono_on (h_int_gn.sub h_int_f).norm hdom measurableSet_Ioc
        fun s hs ↦ ?_).trans_eq (by
          dsimp only [errTerm, εk]
          rw [integral_add (hgf_int.const_mul B) (hf.norm.const_mul _),
            integral_const_mul, integral_const_mul]))
    dsimp only [Pi.sub_apply]
    rw [Real.norm_eq_abs, ← mode_re_inner_eq, ← mode_re_inner_eq,
      show ⟪g (ns k) s, uₙ k s⟫_ℝ - ⟪f s, u s⟫_ℝ =
        ⟪g (ns k) s - f s, uₙ k s⟫_ℝ + ⟪f s, uₙ k s - u s⟫_ℝ by
          rw [inner_sub_left, inner_sub_right]; ring]
    refine (abs_add_le _ _).trans ((add_le_add (abs_real_inner_le_norm _ _)
      (abs_real_inner_le_norm _ _)).trans ?_)
    rw [mul_comm ‖g (ns k) s - f s‖, mul_comm ‖f s‖]
    exact add_le_add (mul_le_mul_of_nonneg_right (hB_un (ns k) s ⟨hs.1.le, hs.2⟩) (norm_nonneg _))
      (mul_le_mul_of_nonneg_right (hu_unif (ns k) s ⟨hs.1.le, hs.2⟩) (norm_nonneg _))
  rw [Real.dist_eq, intervalIntegral.integral_of_le hT, intervalIntegral.integral_of_le hT,
    ← integral_sub h_int_gn h_int_f, ← Real.norm_eq_abs]
  exact hdiff_le.trans_lt hK'

private lemma intervalIntegral_modeGradNormSq_eq (j : ℤ) {T : ℝ} (hT : 0 ≤ T) {v : ℝ → ModeL2}
    (hv : ContinuousOn v (Set.Icc 0 T))
    (hdy : IntervalIntegrable (fun s ↦ ‖modeDerivY (v s)‖ ^ 2) volume 0 T) :
    ∫ s in (0 : ℝ)..T, modeGradNormSq j (v s) =
      (∫ s in (0 : ℝ)..T, (j : ℝ) ^ 2 * ‖v s‖ ^ 2) +
        ∫ s in (0 : ℝ)..T, ‖modeDerivY (v s)‖ ^ 2 := by
  have h1 : IntervalIntegrable (fun s ↦ (j : ℝ) ^ 2 * ‖v s‖ ^ 2) volume 0 T :=
    ((hv.norm.pow 2).const_mul ((j : ℝ) ^ 2)).intervalIntegrable_of_Icc hT
  rw [← intervalIntegral.integral_add h1 hdy]
  exact intervalIntegral.integral_congr fun s _ ↦ modeGradNormSq_def j (v s)

theorem ae_memModeH1_and_energy_modeDuhamel (ν : ℝ) (hν : 0 < ν) (j : ℤ) {T : ℝ} (hT : 0 ≤ T)
    (w₀ : ModeL2) {f : ℝ → ModeL2} (hf : IntegrableOn f (Set.Ioc 0 T) volume) :
    (∀ᵐ s ∂volume.restrict (Set.Ioc 0 T), MemModeH1 (modeDuhamel ν hν j w₀ f s)) ∧
      IntegrableOn (fun s : ℝ ↦ modeGradNormSq j (modeDuhamel ν hν j w₀ f s))
        (Set.Ioc 0 T) volume ∧
      ‖modeDuhamel ν hν j w₀ f T‖ ^ 2 +
          2 * ν * ∫ s in (0 : ℝ)..T, modeGradNormSq j (modeDuhamel ν hν j w₀ f s) =
        ‖w₀‖ ^ 2 + 2 * ∫ s in (0 : ℝ)..T, (⟪f s, modeDuhamel ν hν j w₀ f s⟫_ℂ).re := by
  let μ : Measure ℝ := volume.restrict (Set.Ioc 0 T)
  have : IsFiniteMeasure μ := ⟨by simp [μ, Real.volume_Ioc]⟩
  obtain ⟨w, g, hw_dom, hg_cl, hw_lim, hg_err⟩ :=
    exists_classicalModeForcing_approx ν hν j w₀ hT hf
  obtain ⟨hg_int, hu_unif, herr_lim, B, hB_nn, hB_u, hB_un⟩ :=
    modeDuhamel_approx_unif_and_bounds ν hν j hT hf (fun n ↦ (hg_cl n).1) hw_lim hg_err
  let u : ℝ → ModeL2 := modeDuhamel ν hν j w₀ f
  let uₙ : ℕ → ℝ → ModeL2 := fun n ↦ modeDuhamel ν hν j (w n) (g n)
  have hcl : ∀ n : ℕ,
      (∀ t : ℝ, 0 ≤ t → MemModePoiseuilleDomain j (uₙ n t)) ∧
      ContinuousOn (fun t : ℝ ↦ modeDerivY (uₙ n t)) (Set.Ici 0) ∧
      ContinuousOn (fun t : ℝ ↦ modeGradNormSq j (uₙ n t)) (Set.Ici 0) ∧
      ‖uₙ n T‖ ^ 2 + 2 * ν * ∫ s in (0 : ℝ)..T, modeGradNormSq j (uₙ n s) =
        ‖w n‖ ^ 2 + 2 * ∫ s in (0 : ℝ)..T, (⟪g n s, uₙ n s⟫_ℂ).re :=
    fun n ↦ modeDuhamel_energy_eq_classical ν hν j (hw_dom n) (hg_cl n) hT
  have hD_mem : ∀ n : ℕ, MemLp (fun s : ℝ ↦ modeDerivY (uₙ n s)) 2 μ := fun n ↦ by
    have hc : ContinuousOn (fun t : ℝ ↦ modeDerivY (uₙ n t)) (Set.Icc 0 T) :=
      (hcl n).2.1.mono Set.Icc_subset_Ici_self
    obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hc
    refine MemLp.of_bound ((hc.mono Set.Ioc_subset_Icc_self).aestronglyMeasurable
      measurableSet_Ioc) C ?_
    rw [ae_restrict_iff' measurableSet_Ioc]; filter_upwards with s hs; exact hC s ⟨hs.1.le, hs.2⟩
  let Dₙ : ℕ → Lp ModeL2 2 μ := fun n ↦ (hD_mem n).toLp (fun s : ℝ ↦ modeDerivY (uₙ n s))
  have hD_norm_sq : ∀ n m : ℕ,
      ‖Dₙ n - Dₙ m‖ ^ 2 = ∫ s in (0 : ℝ)..T, ‖modeDerivY (uₙ n s) - modeDerivY (uₙ m s)‖ ^ 2 :=
    fun n m ↦ by
      rw [intervalIntegral.integral_of_le hT, ← real_inner_self_eq_norm_sq (Dₙ n - Dₙ m),
        L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [Lp.coeFn_sub (Dₙ n) (Dₙ m), (hD_mem n).coeFn_toLp,
        (hD_mem m).coeFn_toLp] with s hs1 hs2 hs3
      have hval : (Dₙ n - Dₙ m) s = modeDerivY (uₙ n s) - modeDerivY (uₙ m s) := by
        calc (Dₙ n - Dₙ m) s = (Dₙ n : ℝ → ModeL2) s - (Dₙ m : ℝ → ModeL2) s := by
              simpa only [Pi.sub_apply] using hs1
          _ = modeDerivY (uₙ n s) - modeDerivY (uₙ m s) := by rw [hs2, hs3]
      rw [hval, real_inner_self_eq_norm_sq]
  have hD_cauchy : CauchySeq Dₙ := by
    rw [Metric.cauchySeq_iff]; intro ε hε
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp herr_lim ((Real.sqrt ν / 2) * ε) (by positivity)
    refine ⟨N, fun n hn m hm ↦ ?_⟩
    have hn_le := hN n hn; have hm_le := hN m hm
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (add_nonneg (norm_nonneg _)
      (setIntegral_nonneg measurableSet_Ioc fun _ _ ↦ norm_nonneg _))] at hn_le hm_le
    have htri_w : ‖w n - w m‖ ≤ ‖w n - w₀‖ + ‖w m - w₀‖ := by
      rw [show w n - w m = (w n - w₀) - (w m - w₀) by abel]; exact norm_sub_le _ _
    have htri_g : ∫ s in Set.Ioc 0 T, ‖g n s - g m s‖ ≤
        (∫ s in Set.Ioc 0 T, ‖g n s - f s‖) + ∫ s in Set.Ioc 0 T, ‖g m s - f s‖ := by
      have h1 : IntegrableOn (fun s ↦ ‖g n s - f s‖) (Set.Ioc 0 T) volume :=
        ((hg_int n).sub hf).norm
      have h2 : IntegrableOn (fun s ↦ ‖g m s - f s‖) (Set.Ioc 0 T) volume :=
        ((hg_int m).sub hf).norm
      rw [← integral_add h1 h2]
      refine setIntegral_mono_on ((hg_int n).sub (hg_int m)).norm (h1.add h2) measurableSet_Ioc
        fun s _ ↦ by rw [show g n s - g m s =
          (g n s - f s) - (g m s - f s) by abel]; exact norm_sub_le _ _
    have hM_nn : 0 ≤ ‖w n - w m‖ + ∫ s in Set.Ioc 0 T, ‖g n s - g m s‖ :=
      add_nonneg (norm_nonneg _) (setIntegral_nonneg measurableSet_Ioc fun _ _ ↦ norm_nonneg _)
    have h1 := modeDuhamel_diff_grad_bound ν hν j hT (hw_dom n) (hw_dom m) (hg_cl n) (hg_cl m)
    rw [← hD_norm_sq n m] at h1
    have h2 : (‖w n - w m‖ + ∫ s in Set.Ioc 0 T, ‖g n s - g m s‖) ^ 2 < (Real.sqrt ν * ε) ^ 2 := by
      have : ‖w n - w m‖ + ∫ s in Set.Ioc 0 T, ‖g n s - g m s‖ < Real.sqrt ν * ε := by linarith
      gcongr
    rw [mul_pow, Real.sq_sqrt hν.le] at h2
    rw [dist_eq_norm]
    exact (abs_lt_of_sq_lt_sq' (by nlinarith : ‖Dₙ n - Dₙ m‖ ^ 2 < ε ^ 2) hε.le).2
  obtain ⟨D, hD_lim⟩ := cauchySeq_tendsto_of_complete hD_cauchy
  obtain ⟨ns, hns_mono, hns_ae⟩ :=
    (tendstoInMeasure_of_tendsto_Lp hD_lim).exists_seq_tendsto_ae
  have hns_u : ∀ s ∈ Set.Icc 0 T, Tendsto (fun k : ℕ ↦ uₙ (ns k) s) atTop (𝓝 (u s)) := by
    intro s hs; refine Metric.tendsto_atTop.mpr fun ε hε ↦ ?_
    obtain ⟨K, hK⟩ := Metric.tendsto_atTop.mp herr_lim ε hε
    refine ⟨K, fun k hk ↦ ?_⟩
    have h2 := hK (ns k) (hk.trans (hns_mono.id_le k))
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (add_nonneg (norm_nonneg _)
      (setIntegral_nonneg measurableSet_Ioc fun _ _ ↦ norm_nonneg _))] at h2
    rw [dist_eq_norm]; exact (hu_unif (ns k) s hs).trans_lt h2
  have hae_h1 : ∀ᵐ s ∂μ, MemModeH1 (u s) ∧ modeDerivY (u s) = D s := by
    have hae_all : ∀ᵐ s ∂μ, ∀ k : ℕ, Dₙ (ns k) s = modeDerivY (uₙ (ns k) s) :=
      ae_all_iff.mpr fun k ↦ (hD_mem (ns k)).coeFn_toLp
    filter_upwards [ae_restrict_mem measurableSet_Ioc, hns_ae, hae_all] with s hs hs_lim hs_eq
    rw [memModeH1_iff_weakDeriv]; intro φ
    have h_lhs : Tendsto (fun k : ℕ ↦ ⟪uₙ (ns k) s, modeDerivY (φ.toLp 2 volume)⟫_ℂ)
        atTop (𝓝 ⟪u s, modeDerivY (φ.toLp 2 volume)⟫_ℂ) :=
      Filter.Tendsto.inner (𝕜 := ℂ) (hns_u s ⟨hs.1.le, hs.2⟩) tendsto_const_nhds
    have h_rhs : Tendsto (fun k : ℕ ↦ -⟪modeDerivY (uₙ (ns k) s), φ.toLp 2 volume⟫_ℂ)
        atTop (𝓝 (-⟪D s, φ.toLp 2 volume⟫_ℂ)) := by
      rw [show (fun k : ℕ ↦ -⟪modeDerivY (uₙ (ns k) s), φ.toLp 2 volume⟫_ℂ) =
        fun k : ℕ ↦ -⟪Dₙ (ns k) s, φ.toLp 2 volume⟫_ℂ from funext fun k ↦ by rw [hs_eq k]]
      exact (Filter.Tendsto.inner (𝕜 := ℂ) hs_lim tendsto_const_nhds).neg
    exact tendsto_nhds_unique h_lhs (h_rhs.congr fun k ↦ ((memModeH1_iff_weakDeriv.mp
      ⟨memModeH1_of_memModeH2 ((hcl (ns k)).1 s hs.1.le).1, rfl⟩) φ).symm)
  have hint_dy : IntegrableOn (fun s : ℝ ↦ ‖modeDerivY (u s)‖ ^ 2) (Set.Ioc 0 T) volume := by
    have hD_int : Integrable (fun s : ℝ ↦ ‖D s‖ ^ 2) μ := by
      simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using
        (Lp.memLp D).integrable_norm_rpow (by norm_num) (by norm_num)
    exact hD_int.congr (hae_h1.mono fun s hs ↦ by dsimp only; rw [hs.2])
  have hint_grad : IntegrableOn (fun s : ℝ ↦ modeGradNormSq j (u s)) (Set.Ioc 0 T) volume := by
    rw [show (fun s : ℝ ↦ modeGradNormSq j (u s)) =
      fun s : ℝ ↦ (j : ℝ) ^ 2 * ‖u s‖ ^ 2 + ‖modeDerivY (u s)‖ ^ 2
      from funext fun _ ↦ modeGradNormSq_def j _]
    exact (((continuousOn_modeDuhamel_Icc ν hν j w₀ hT hf).norm.pow 2).const_mul
      ((j : ℝ) ^ 2) |>.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self).add hint_dy
  have hlim_T : Tendsto (fun k : ℕ ↦ ‖uₙ (ns k) T‖ ^ 2) atTop (𝓝 (‖u T‖ ^ 2)) := by
    dsimp only [uₙ, u]; exact ((hns_u T ⟨hT, le_rfl⟩).norm).pow 2
  have hlim_w : Tendsto (fun k : ℕ ↦ ‖w (ns k)‖ ^ 2) atTop (𝓝 (‖w₀‖ ^ 2)) :=
    ((hw_lim.comp hns_mono.tendsto_atTop).norm).pow 2
  have hlim_dy : Tendsto (fun k : ℕ ↦ ∫ s in (0 : ℝ)..T, ‖modeDerivY (uₙ (ns k) s)‖ ^ 2)
      atTop (𝓝 (∫ s in (0 : ℝ)..T, ‖modeDerivY (u s)‖ ^ 2)) := by
    have hnorm_Dₙ : ∀ k : ℕ,
        ∫ s in (0 : ℝ)..T, ‖modeDerivY (uₙ (ns k) s)‖ ^ 2 = ‖Dₙ (ns k)‖ ^ 2 := fun k ↦ by
      dsimp only [Dₙ]
      rw [intervalIntegral.integral_of_le hT, ← real_inner_self_eq_norm_sq, L2.inner_def]
      exact integral_congr_ae ((hD_mem (ns k)).coeFn_toLp.mono fun s hs ↦ by
        dsimp only; rw [hs, real_inner_self_eq_norm_sq])
    rw [show ∫ s in (0 : ℝ)..T, ‖modeDerivY (u s)‖ ^ 2 = ‖D‖ ^ 2 by
      rw [intervalIntegral.integral_of_le hT, ← real_inner_self_eq_norm_sq D, L2.inner_def]
      exact integral_congr_ae (hae_h1.mono fun s hs ↦ by
        dsimp only; rw [hs.2, real_inner_self_eq_norm_sq])]
    exact (((hD_lim.comp hns_mono.tendsto_atTop).norm).pow 2).congr fun k ↦ (hnorm_Dₙ k).symm
  have hlim_u2 : Tendsto (fun k : ℕ ↦ ∫ s in (0 : ℝ)..T, (j : ℝ) ^ 2 * ‖uₙ (ns k) s‖ ^ 2)
      atTop (𝓝 (∫ s in (0 : ℝ)..T, (j : ℝ) ^ 2 * ‖u s‖ ^ 2)) := by
    simp only [intervalIntegral.integral_of_le hT]
    refine tendsto_integral_of_dominated_convergence (fun _ : ℝ ↦ (j : ℝ) ^ 2 * B ^ 2)
      (fun k ↦ (((continuousOn_modeDuhamel_Icc ν hν j (w (ns k)) hT (hg_int (ns k))).mono
        Set.Ioc_subset_Icc_self).norm.pow 2 |>.const_mul ((j : ℝ) ^ 2)).aestronglyMeasurable
        measurableSet_Ioc)
      (integrableOn_const (by simp))
      (fun k ↦ by
        rw [ae_restrict_iff' measurableSet_Ioc]; filter_upwards with s hs
        rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _))]
        exact mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (norm_nonneg _) (hB_un (ns k) s ⟨hs.1.le, hs.2⟩) 2) (sq_nonneg _))
      (by
        rw [ae_restrict_iff' measurableSet_Ioc]; filter_upwards with s hs
        exact tendsto_const_nhds.mul (((hns_u s ⟨hs.1.le, hs.2⟩).norm).pow 2))
  have hlim_grad : Tendsto (fun k : ℕ ↦ ∫ s in (0 : ℝ)..T, modeGradNormSq j (uₙ (ns k) s))
      atTop (𝓝 (∫ s in (0 : ℝ)..T, modeGradNormSq j (u s))) := by
    rw [intervalIntegral_modeGradNormSq_eq j hT (continuousOn_modeDuhamel_Icc ν hν j w₀ hT hf)
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le hT).mpr hint_dy)]
    exact (hlim_u2.add hlim_dy).congr fun k ↦ (intervalIntegral_modeGradNormSq_eq j hT
      (continuousOn_modeDuhamel_Icc ν hν j (w (ns k)) hT (hg_int (ns k)))
      (((hcl (ns k)).2.1.mono Set.Icc_subset_Ici_self).norm.pow 2
        |>.intervalIntegrable_of_Icc hT)).symm
  have hlim_rhs := tendsto_modeDuhamel_forcing_inner ν hν j hT hf (fun k ↦ (hg_cl k).1)
    hg_int hu_unif herr_lim hg_err hB_nn hB_u hB_un ns hns_mono
  exact ⟨hae_h1.mono fun s hs ↦ hs.1, hint_grad,
    tendsto_nhds_unique (hlim_T.add (tendsto_const_nhds.mul hlim_grad))
      ((hlim_w.add (tendsto_const_nhds.mul hlim_rhs)).congr fun k ↦ ((hcl (ns k)).2.2.2).symm)⟩

theorem ae_memModeH1_modeDuhamel (ν : ℝ) (hν : 0 < ν) (j : ℤ) {T : ℝ} (hT : 0 ≤ T)
    (w₀ : ModeL2) {f : ℝ → ModeL2} (hf : IntegrableOn f (Set.Ioc 0 T) volume) :
    ∀ᵐ s ∂volume.restrict (Set.Ioc 0 T), MemModeH1 (modeDuhamel ν hν j w₀ f s) :=
  (ae_memModeH1_and_energy_modeDuhamel ν hν j hT w₀ hf).1

theorem integrableOn_modeGradNormSq_modeDuhamel (ν : ℝ) (hν : 0 < ν) (j : ℤ) {T : ℝ} (hT : 0 ≤ T)
    (w₀ : ModeL2) {f : ℝ → ModeL2} (hf : IntegrableOn f (Set.Ioc 0 T) volume) :
    IntegrableOn (fun s : ℝ ↦ modeGradNormSq j (modeDuhamel ν hν j w₀ f s))
      (Set.Ioc 0 T) volume :=
  (ae_memModeH1_and_energy_modeDuhamel ν hν j hT w₀ hf).2.1

theorem norm_modeDuhamel_sq_add_integral_eq (ν : ℝ) (hν : 0 < ν) (j : ℤ) {T : ℝ} (hT : 0 ≤ T)
    (w₀ : ModeL2) {f : ℝ → ModeL2} (hf : IntegrableOn f (Set.Ioc 0 T) volume) :
    ‖modeDuhamel ν hν j w₀ f T‖ ^ 2 +
        2 * ν * ∫ s in (0 : ℝ)..T, modeGradNormSq j (modeDuhamel ν hν j w₀ f s) =
      ‖w₀‖ ^ 2 + 2 * ∫ s in (0 : ℝ)..T, (⟪f s, modeDuhamel ν hν j w₀ f s⟫_ℂ).re :=
  (ae_memModeH1_and_energy_modeDuhamel ν hν j hT w₀ hf).2.2

/-! ### 5. Strip-Level `duhamelMild` $L^2_t H^1$ Regularity and Energy Identities -/

private lemma finset_sum_stripModeCLM_mul_le (F : Finset ℤ) (x y : StripL2) :
    ∑ j ∈ F, ‖stripModeCLM j x‖ * ‖stripModeCLM j y‖ ≤
      (2 * Real.pi)⁻¹ * ‖x‖ * ‖y‖ := by
  have hcs : ∑ j ∈ F, ‖stripModeCLM j x‖ * ‖stripModeCLM j y‖ ≤
      Real.sqrt (∑ j ∈ F, ‖stripModeCLM j x‖ ^ 2) *
        Real.sqrt (∑ j ∈ F, ‖stripModeCLM j y‖ ^ 2) := by
    rw [← Real.sqrt_mul (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
    exact Real.le_sqrt_of_sq_le (Finset.sum_mul_sq_le_sq_mul_sq F _ _)
  have hsq : ∀ z : StripL2,
      Real.sqrt (∑ j ∈ F, ‖stripModeCLM j z‖ ^ 2) ≤ (Real.sqrt (2 * Real.pi))⁻¹ * ‖z‖ :=
    fun z ↦ by
      have hle : ∑ j ∈ F, ‖stripModeCLM j z‖ ^ 2 ≤ (2 * Real.pi)⁻¹ * ‖z‖ ^ 2 := by
        have h1 := (summable_norm_stripModeCLM_sq z).sum_le_tsum F (fun _ _ ↦ sq_nonneg _)
        rw [norm_stripL2_sq_eq_tsum z]
        exact h1.trans_eq (by field_simp [Real.pi_ne_zero])
      exact (Real.sqrt_le_sqrt hle).trans_eq (by
        rw [Real.sqrt_mul (by positivity), Real.sqrt_inv, Real.sqrt_sq (norm_nonneg _)])
  refine (hcs.trans (mul_le_mul (hsq x) (hsq y) (Real.sqrt_nonneg _) (by positivity))).trans_eq ?_
  calc ((Real.sqrt (2 * Real.pi))⁻¹ * ‖x‖) * ((Real.sqrt (2 * Real.pi))⁻¹ * ‖y‖)
      = ((Real.sqrt (2 * Real.pi))⁻¹ * (Real.sqrt (2 * Real.pi))⁻¹) * ‖x‖ * ‖y‖ := by ring
    _ = (2 * Real.pi)⁻¹ * ‖x‖ * ‖y‖ := by rw [← mul_inv, Real.mul_self_sqrt (by positivity)]

private lemma summable_norm_stripModeCLM_mul_and_inner_integral (ν : ℝ) (hν : 0 < ν)
    {T : ℝ} (hT : 0 ≤ T) (ω₀ : StripL2) {f : ℝ → StripL2}
    (hf : IntegrableOn f (Set.Ioc 0 T) volume) :
    (∀ j : ℤ, IntegrableOn
        (fun s : ℝ ↦ ‖stripModeCLM j (f s)‖ * ‖stripModeCLM j (duhamelMild ν hν ω₀ f s)‖)
        (Set.Ioc 0 T) volume) ∧
      (∀ j : ℤ, IntegrableOn
        (fun s : ℝ ↦ (⟪stripModeCLM j (f s), stripModeCLM j (duhamelMild ν hν ω₀ f s)⟫_ℂ).re)
        (Set.Ioc 0 T) volume) ∧
      Summable (fun j : ℤ ↦ ∫ s in Set.Ioc 0 T,
        ‖stripModeCLM j (f s)‖ * ‖stripModeCLM j (duhamelMild ν hν ω₀ f s)‖) ∧
      Summable (fun j : ℤ ↦ ∫ s in Set.Ioc 0 T,
        (⟪stripModeCLM j (f s), stripModeCLM j (duhamelMild ν hν ω₀ f s)⟫_ℂ).re) ∧
      2 * Real.pi * ∑' j : ℤ, ∫ s in Set.Ioc 0 T,
          (⟪stripModeCLM j (f s), stripModeCLM j (duhamelMild ν hν ω₀ f s)⟫_ℂ).re =
        ∫ s in Set.Ioc 0 T, ⟪f s, duhamelMild ν hν ω₀ f s⟫_ℝ := by
  let u := duhamelMild ν hν ω₀ f
  let μ := volume.restrict (Set.Ioc 0 T)
  let M : ℝ := ‖ω₀‖ + ∫ s in Set.Ioc 0 T, ‖f s‖
  have hu_meas : AEStronglyMeasurable u μ :=
    ((continuousOn_duhamelMild_Icc ν hν ω₀ hT hf).mono
      Set.Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc
  have hu_bd : ∀ s ∈ Set.Ioc 0 T, ‖u s‖ ≤ M := fun s hs ↦
    (norm_duhamelMild_le ν hν ω₀ (hf.mono_set (Set.Ioc_subset_Ioc_right hs.2))).trans
      (add_le_add le_rfl (integral_norm_Ioc_le hf hs.2))
  let a : ℤ → ℝ → ℝ := fun j s ↦ ‖stripModeCLM j (f s)‖ * ‖stripModeCLM j (u s)‖
  have ha_int : ∀ j : ℤ, Integrable (a j) μ := fun j ↦ by
    have hf_j := (stripModeCLM j).integrable_comp hf
    have hu_j := (stripModeCLM j).continuous.comp_aestronglyMeasurable hu_meas
    refine (hf_j.norm.const_mul ((Real.sqrt (2 * Real.pi))⁻¹ * M)).mono'
      (hf_j.norm.aestronglyMeasurable.mul hu_j.norm) ?_
    rw [ae_restrict_iff' measurableSet_Ioc]; filter_upwards with s hs
    rw [Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _)),
      mul_comm ‖stripModeCLM j (f s)‖]
    exact mul_le_mul_of_nonneg_right ((norm_stripModeCLM_le j (u s)).trans
      (mul_le_mul_of_nonneg_left (hu_bd s hs) (by positivity))) (norm_nonneg _)
  have ha_pw : ∀ s : ℝ, Summable (fun j : ℤ ↦ a j s) ∧
      ∑' j : ℤ, a j s ≤ (2 * Real.pi)⁻¹ * ‖f s‖ * ‖u s‖ := fun s ↦ by
    have hfin : ∀ F : Finset ℤ, ∑ j ∈ F, a j s ≤ (2 * Real.pi)⁻¹ * ‖f s‖ * ‖u s‖ :=
      fun F ↦ finset_sum_stripModeCLM_mul_le F (f s) (u s)
    have hsum := summable_of_sum_le (fun j ↦ mul_nonneg (norm_nonneg _) (norm_nonneg _)) hfin
    exact ⟨hsum, hsum.tsum_le_of_sum_le hfin⟩
  have hlint_sum : ∑' j : ℤ, ∫⁻ s, ENNReal.ofReal (a j s) ∂μ ≤
      ENNReal.ofReal ((2 * Real.pi)⁻¹ * M * ∫ s in Set.Ioc 0 T, ‖f s‖) := by
    rw [← lintegral_tsum (fun j ↦ (ha_int j).aemeasurable.ennreal_ofReal)]
    have hle_major : ∫⁻ s, (∑' j : ℤ, ENNReal.ofReal (a j s)) ∂μ ≤
        ∫⁻ s, ENNReal.ofReal ((2 * Real.pi)⁻¹ * M * ‖f s‖) ∂μ := by
      refine lintegral_mono_ae ?_; rw [ae_restrict_iff' measurableSet_Ioc]
      filter_upwards with s hs
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun j ↦ mul_nonneg (norm_nonneg _) (norm_nonneg _))
        (ha_pw s).1]
      refine ENNReal.ofReal_le_ofReal ?_
      calc ∑' j : ℤ, a j s ≤ (2 * Real.pi)⁻¹ * ‖f s‖ * ‖u s‖ := (ha_pw s).2
        _ ≤ (2 * Real.pi)⁻¹ * ‖f s‖ * M := by gcongr; exact hu_bd s hs
        _ = (2 * Real.pi)⁻¹ * M * ‖f s‖ := by ring
    refine hle_major.trans ?_
    rw [← ofReal_integral_eq_lintegral_ofReal (hf.norm.const_mul ((2 * Real.pi)⁻¹ * M))
      (ae_of_all _ fun s ↦ mul_nonneg (by positivity) (norm_nonneg _)), integral_const_mul]
  have ha_ofReal_eq : ∀ j : ℤ,
      ENNReal.ofReal (∫ s, a j s ∂μ) = ∫⁻ s, ENNReal.ofReal (a j s) ∂μ := fun j ↦
    ofReal_integral_eq_lintegral_ofReal (ha_int j)
      (ae_of_all _ fun _ ↦ mul_nonneg (norm_nonneg _) (norm_nonneg _))
  have ha_sum : Summable (fun j : ℤ ↦ ∫ s, a j s ∂μ) := by
    have hne : ∑' j : ℤ, ENNReal.ofReal (∫ s, a j s ∂μ) ≠ ⊤ := by
      simp_rw [ha_ofReal_eq]; exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top hlint_sum
    exact (ENNReal.summable_toReal hne).congr fun j ↦
      ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ mul_nonneg (norm_nonneg _) (norm_nonneg _))
  let b : ℤ → ℝ → ℝ := fun j s ↦ (⟪stripModeCLM j (f s), stripModeCLM j (u s)⟫_ℂ).re
  have hb_int : ∀ j : ℤ, Integrable (b j) μ := fun j ↦ by
    refine (ha_int j).mono' ((Complex.continuous_re.comp continuous_inner).comp_aestronglyMeasurable
      (((stripModeCLM j).integrable_comp hf).aestronglyMeasurable.prodMk
        ((stripModeCLM j).continuous.comp_aestronglyMeasurable hu_meas))) ?_
    filter_upwards with s; dsimp only [b, a]
    rw [Real.norm_eq_abs, ← mode_re_inner_eq]; exact abs_real_inner_le_norm _ _
  have hb_norm_sum : Summable (fun j : ℤ ↦ ∫ s, ‖b j s‖ ∂μ) :=
    Summable.of_nonneg_of_le (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _) (fun j ↦
      integral_mono (hb_int j).norm (ha_int j) fun s ↦ by
        dsimp only [b, a]; rw [Real.norm_eq_abs,
          ← mode_re_inner_eq]; exact abs_real_inner_le_norm _ _)
      ha_sum
  refine ⟨ha_int, hb_int, ha_sum, Summable.of_norm_bounded hb_norm_sum
    fun j ↦ norm_integral_le_integral_norm _, ?_⟩
  rw [MeasureTheory.integral_tsum_of_summable_integral_norm hb_int hb_norm_sum,
    ← integral_const_mul]
  exact integral_congr_ae (ae_of_all _ fun s ↦ (inner_stripL2_eq_tsum (f s) (u s)).symm)

theorem ae_memStripH1_and_energy_duhamelMild (ν : ℝ) (hν : 0 < ν) {T : ℝ} (hT : 0 ≤ T)
    (ω₀ : StripL2) {f : ℝ → StripL2} (hf : IntegrableOn f (Set.Ioc 0 T) volume) :
    (∀ᵐ s ∂volume.restrict (Set.Ioc 0 T), MemStripH1 (duhamelMild ν hν ω₀ f s)) ∧
      IntegrableOn (fun s : ℝ ↦ stripGradNormSq (duhamelMild ν hν ω₀ f s))
        (Set.Ioc 0 T) volume ∧
      ‖duhamelMild ν hν ω₀ f T‖ ^ 2 +
          2 * ν * ∫ τ in (0 : ℝ)..T, stripGradNormSq (duhamelMild ν hν ω₀ f τ) =
        ‖ω₀‖ ^ 2 + 2 * ∫ τ in (0 : ℝ)..T, ⟪f τ, duhamelMild ν hν ω₀ f τ⟫_ℝ := by
  let u := duhamelMild ν hν ω₀ f
  let μ := volume.restrict (Set.Ioc 0 T)
  have hf_j : ∀ j : ℤ, IntegrableOn (fun s : ℝ ↦ stripModeCLM j (f s)) (Set.Ioc 0 T) volume :=
    fun j ↦ (stripModeCLM j).integrable_comp hf
  have hmode : ∀ j : ℤ,
      (∀ᵐ s ∂μ, MemModeH1 (stripModeCLM j (u s))) ∧
      IntegrableOn (fun s : ℝ ↦ modeGradNormSq j (stripModeCLM j (u s))) (Set.Ioc 0 T) volume ∧
      ‖stripModeCLM j (u T)‖ ^ 2 +
          2 * ν * ∫ s in (0 : ℝ)..T, modeGradNormSq j (stripModeCLM j (u s)) =
        ‖stripModeCLM j ω₀‖ ^ 2 +
          2 * ∫ s in (0 : ℝ)..T, (⟪stripModeCLM j (f s), stripModeCLM j (u s)⟫_ℂ).re := fun j ↦ by
    have hpack := ae_memModeH1_and_energy_modeDuhamel ν hν j hT (stripModeCLM j ω₀) (hf_j j)
    have hcongr : ∀ s ∈ Set.Ioc 0 T, stripModeCLM j (u s) =
        modeDuhamel ν hν j (stripModeCLM j ω₀) (fun r ↦ stripModeCLM j (f r)) s := fun s hs ↦
      stripModeCLM_duhamelMild ν hν j ω₀ (hf.mono_set (Set.Ioc_subset_Ioc_right hs.2))
    refine ⟨?_, ?_, ?_⟩
    · filter_upwards [ae_restrict_mem measurableSet_Ioc, hpack.1] with s hs h1; rwa [hcongr s hs]
    · exact MeasureTheory.Integrable.congr hpack.2.1
        ((ae_restrict_mem measurableSet_Ioc).mono fun s hs ↦ by dsimp only; rw [← hcongr s hs])
    · rw [stripModeCLM_duhamelMild ν hν j ω₀ hf,
        show ∫ s in (0 : ℝ)..T, modeGradNormSq j (stripModeCLM j (u s)) = ∫ s in (0 : ℝ)..T,
          modeGradNormSq j (modeDuhamel ν hν j (stripModeCLM j ω₀)
            (fun r ↦ stripModeCLM j (f r)) s) by
          rw [intervalIntegral.integral_of_le hT, intervalIntegral.integral_of_le hT]
          exact setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ by rw [hcongr s hs],
        show ∫ s in (0 : ℝ)..T, (⟪stripModeCLM j (f s), stripModeCLM j (u s)⟫_ℂ).re =
          ∫ s in (0 : ℝ)..T, (⟪stripModeCLM j (f s),
            modeDuhamel ν hν j (stripModeCLM j ω₀) (fun r ↦ stripModeCLM j (f r)) s⟫_ℂ).re by
          rw [intervalIntegral.integral_of_le hT, intervalIntegral.integral_of_le hT]
          exact setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ by rw [hcongr s hs]]
      exact hpack.2.2
  obtain ⟨ha_int, hb_int, ha_sum, hb_sum, h_inner_sum⟩ :=
    summable_norm_stripModeCLM_mul_and_inner_integral ν hν hT ω₀ hf
  let G : ℤ → ℝ → ℝ := fun j s ↦ modeGradNormSq j (stripModeCLM j (u s))
  have hG_nn : ∀ j s, 0 ≤ G j s := fun j s ↦ modeGradNormSq_nonneg j _
  have hG_int : ∀ j : ℤ, Integrable (G j) μ := fun j ↦ (hmode j).2.1
  have hG_sum : Summable (fun j : ℤ ↦ ∫ s, G j s ∂μ) := by
    refine Summable.of_nonneg_of_le (fun j ↦ integral_nonneg fun s ↦ hG_nn j s) (fun j ↦ ?_)
      (Summable.add (Summable.div_const (summable_norm_stripModeCLM_sq ω₀) (2 * ν))
        (Summable.mul_left ν⁻¹ ha_sum))
    have h2 := (hmode j).2.2
    rw [intervalIntegral.integral_of_le hT, intervalIntegral.integral_of_le hT] at h2
    have hre_le : ∫ s, (⟪stripModeCLM j (f s), stripModeCLM j (u s)⟫_ℂ).re ∂μ ≤
        ∫ s, ‖stripModeCLM j (f s)‖ * ‖stripModeCLM j (u s)‖ ∂μ :=
      integral_mono (hb_int j) (ha_int j) fun s ↦ by
        rw [← mode_re_inner_eq]; exact (le_abs_self _).trans (abs_real_inner_le_norm _ _)
    have hbound : 2 * ν * ∫ s, G j s ∂μ ≤ ‖stripModeCLM j ω₀‖ ^ 2 +
        2 * ∫ s, ‖stripModeCLM j (f s)‖ * ‖stripModeCLM j (u s)‖ ∂μ := by
      change ‖stripModeCLM j (u T)‖ ^ 2 + 2 * ν * ∫ s, G j s ∂μ = _ at h2
      linarith [sq_nonneg ‖stripModeCLM j (u T)‖]
    calc ∫ s, G j s ∂μ = (2 * ν)⁻¹ * (2 * ν * ∫ s, G j s ∂μ) := by field_simp [hν.ne']
      _ ≤ (2 * ν)⁻¹ * (‖stripModeCLM j ω₀‖ ^ 2 +
            2 * ∫ s, ‖stripModeCLM j (f s)‖ * ‖stripModeCLM j (u s)‖ ∂μ) :=
          mul_le_mul_of_nonneg_left hbound (by positivity)
      _ = ‖stripModeCLM j ω₀‖ ^ 2 / (2 * ν) +
            ν⁻¹ * ∫ s, ‖stripModeCLM j (f s)‖ * ‖stripModeCLM j (u s)‖ ∂μ := by
          field_simp [hν.ne']
  have hG_lint : ∑' j : ℤ, ∫⁻ s, ENNReal.ofReal (G j s) ∂μ ≠ ⊤ := by
    rw [show (fun j : ℤ ↦ ∫⁻ s, ENNReal.ofReal (G j s) ∂μ) =
        fun j : ℤ ↦ ENNReal.ofReal (∫ s, G j s ∂μ) from funext fun j ↦
      (ofReal_integral_eq_lintegral_ofReal (hG_int j) (ae_of_all _ fun s ↦ hG_nn j s)).symm,
      ← ENNReal.ofReal_tsum_of_nonneg (fun j ↦ integral_nonneg fun s ↦ hG_nn j s) hG_sum]
    exact ENNReal.ofReal_ne_top
  have hG_lint_int : ∫⁻ s, ∑' j : ℤ, ENNReal.ofReal (G j s) ∂μ ≠ ⊤ := by
    rw [lintegral_tsum (fun j ↦ (hG_int j).aemeasurable.ennreal_ofReal)]
    exact hG_lint
  have hG_tsum_meas : AEMeasurable (fun s : ℝ ↦ ∑' j : ℤ, ENNReal.ofReal (G j s)) μ := by
    rw [show (fun s : ℝ ↦ ∑' j : ℤ, ENNReal.ofReal (G j s)) =
      fun s : ℝ ↦ ⨆ F : Finset ℤ, ∑ j ∈ F, ENNReal.ofReal (G j s) from
      funext fun _ ↦ tsum_eq_iSup_sum]
    refine AEMeasurable.iSup fun F ↦ ?_
    induction F using Finset.induction_on with
    | empty => simp only [Finset.sum_empty]; exact aemeasurable_const
    | @insert a s ha ih =>
      simp only [Finset.sum_insert ha]
      exact (hG_int a).aemeasurable.ennreal_ofReal.add ih
  have hae_lt : ∀ᵐ s ∂μ, ∑' j : ℤ, ENNReal.ofReal (G j s) < ⊤ :=
    ae_lt_top' hG_tsum_meas hG_lint_int
  have hae_strip_h1 : ∀ᵐ s ∂μ, MemStripH1 (u s) := by
    filter_upwards [ae_all_iff.mpr fun j ↦ (hmode j).1, hae_lt] with s hs_h1 hs_lt
    rw [memStripH1_iff]
    refine ⟨hs_h1, (ENNReal.summable_toReal hs_lt.ne).congr fun j ↦ ?_⟩
    rw [ENNReal.toReal_ofReal (hG_nn j s)]; dsimp only [G]; rw [modeGradNormSq_def]
  have hae_grad_eq : ∀ᵐ s ∂μ, stripGradNormSq (u s) = 2 * Real.pi * ∑' j : ℤ, G j s := by
    filter_upwards [hae_strip_h1] with s hs
    rw [stripGradNormSq_eq_tsum hs]
    exact congrArg (2 * Real.pi * ·) (tsum_congr fun j ↦ (modeGradNormSq_def j _).symm)
  have htsum_int : Integrable (fun s : ℝ ↦ ∑' j : ℤ, G j s) μ :=
    (MeasureTheory.integrable_toReal_of_lintegral_ne_top hG_tsum_meas hG_lint_int).congr
      (hae_lt.mono fun s _ ↦ by
        dsimp only; rw [ENNReal.tsum_toReal_eq (fun _ ↦ ENNReal.ofReal_ne_top)]
        exact tsum_congr fun j ↦ ENNReal.toReal_ofReal (hG_nn j s))
  have h_strip_grad_tsum :
      ∫ τ in (0 : ℝ)..T, stripGradNormSq (u τ) =
        2 * Real.pi * ∑' j : ℤ, ∫ s in (0 : ℝ)..T, G j s := by
    rw [intervalIntegral.integral_of_le hT, integral_congr_ae hae_grad_eq, integral_const_mul,
      ← MeasureTheory.integral_tsum_of_summable_integral_norm hG_int
        (hG_sum.congr fun j ↦ integral_congr_ae
          (ae_of_all _ fun s ↦ (Real.norm_of_nonneg (hG_nn j s)).symm))]
    exact congrArg (2 * Real.pi * ·) (tsum_congr fun j ↦ (intervalIntegral.integral_of_le hT).symm)
  have heq_sum :
      2 * Real.pi * ∑' j : ℤ, (‖stripModeCLM j (u T)‖ ^ 2 + 2 * ν * ∫ s in (0 : ℝ)..T, G j s) =
        2 * Real.pi * ∑' j : ℤ, (‖stripModeCLM j ω₀‖ ^ 2 +
          2 * ∫ s in (0 : ℝ)..T, (⟪stripModeCLM j (f s), stripModeCLM j (u s)⟫_ℂ).re) :=
    congrArg (2 * Real.pi * ·) (tsum_congr fun j ↦ (hmode j).2.2)
  rw [Summable.tsum_add (summable_norm_stripModeCLM_sq (u T))
      (Summable.mul_left (2 * ν) (hG_sum.congr fun j ↦ (intervalIntegral.integral_of_le hT).symm)),
    Summable.tsum_add (summable_norm_stripModeCLM_sq ω₀)
      (Summable.mul_left 2 (hb_sum.congr fun j ↦ (intervalIntegral.integral_of_le hT).symm)),
    mul_add, mul_add, ← norm_stripL2_sq_eq_tsum (u T), ← norm_stripL2_sq_eq_tsum ω₀,
    tsum_mul_left, tsum_mul_left] at heq_sum
  have hleft : 2 * Real.pi * (2 * ν * ∑' j : ℤ, ∫ s in (0 : ℝ)..T, G j s) =
      2 * ν * ∫ τ in (0 : ℝ)..T, stripGradNormSq (u τ) := by rw [h_strip_grad_tsum]; ring
  have hright : 2 * Real.pi *
      (2 * ∑' j : ℤ, ∫ s in (0 : ℝ)..T, (⟪stripModeCLM j (f s), stripModeCLM j (u s)⟫_ℂ).re) =
      2 * ∫ τ in (0 : ℝ)..T, ⟪f τ, u τ⟫_ℝ := by
    rw [intervalIntegral.integral_of_le hT, ← h_inner_sum]
    simp_rw [intervalIntegral.integral_of_le hT]; ring
  rw [hleft, hright] at heq_sum
  exact ⟨hae_strip_h1, (htsum_int.const_mul (2 * Real.pi)).congr
    (hae_grad_eq.mono fun s hs ↦ hs.symm), heq_sum⟩

theorem ae_memStripH1_duhamelMild (ν : ℝ) (hν : 0 < ν) {T : ℝ} (hT : 0 ≤ T) (ω₀ : StripL2)
    {f : ℝ → StripL2} (hf : IntegrableOn f (Set.Ioc 0 T) volume) :
    ∀ᵐ s ∂volume.restrict (Set.Ioc 0 T), MemStripH1 (duhamelMild ν hν ω₀ f s) :=
  (ae_memStripH1_and_energy_duhamelMild ν hν hT ω₀ hf).1

theorem integrableOn_stripGradNormSq_duhamelMild (ν : ℝ) (hν : 0 < ν) {T : ℝ} (hT : 0 ≤ T)
    (ω₀ : StripL2) {f : ℝ → StripL2} (hf : IntegrableOn f (Set.Ioc 0 T) volume) :
    IntegrableOn (fun s : ℝ ↦ stripGradNormSq (duhamelMild ν hν ω₀ f s))
      (Set.Ioc 0 T) volume :=
  (ae_memStripH1_and_energy_duhamelMild ν hν hT ω₀ hf).2.1

theorem duhamelMild_energy_eq_zero (ν : ℝ) (hν : 0 < ν) {T : ℝ} (hT : 0 ≤ T) (ω₀ : StripL2)
    {f : ℝ → StripL2} (hf : IntegrableOn f (Set.Ioc 0 T) volume) :
    ‖duhamelMild ν hν ω₀ f T‖ ^ 2 +
        2 * ν * ∫ τ in (0 : ℝ)..T, stripGradNormSq (duhamelMild ν hν ω₀ f τ) =
      ‖ω₀‖ ^ 2 + 2 * ∫ τ in (0 : ℝ)..T, ⟪f τ, duhamelMild ν hν ω₀ f τ⟫_ℝ :=
  (ae_memStripH1_and_energy_duhamelMild ν hν hT ω₀ hf).2.2

theorem duhamelMild_energy_eq (ν : ℝ) (hν : 0 < ν) (ω₀ : StripL2) {f : ℝ → StripL2}
    {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) (hf : IntegrableOn f (Set.Ioc 0 t) volume) :
    ‖duhamelMild ν hν ω₀ f t‖ ^ 2 +
        2 * ν * ∫ τ in s..t, stripGradNormSq (duhamelMild ν hν ω₀ f τ) =
      ‖duhamelMild ν hν ω₀ f s‖ ^ 2 +
        2 * ∫ τ in s..t, ⟪f τ, duhamelMild ν hν ω₀ f τ⟫_ℝ := by
  have ht : 0 ≤ t := hs.trans hst
  have heq_t := duhamelMild_energy_eq_zero ν hν ht ω₀ hf
  have heq_s := duhamelMild_energy_eq_zero ν hν hs ω₀ (hf.mono_set (Set.Ioc_subset_Ioc_right hst))
  have hg_t : IntervalIntegrable (fun τ ↦ stripGradNormSq (duhamelMild ν hν ω₀ f τ))
      volume 0 t :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le ht).mpr
      (integrableOn_stripGradNormSq_duhamelMild ν hν ht ω₀ hf)
  have hi_t : IntervalIntegrable (fun τ ↦ ⟪f τ, duhamelMild ν hν ω₀ f τ⟫_ℝ) volume 0 t :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le ht).mpr
      (integrableOn_inner_duhamelMild ν hν ω₀ ht hf)
  rw [← intervalIntegral.integral_add_adjacent_intervals
      (hg_t.mono_set (Set.uIcc_subset_uIcc_left (Set.mem_uIcc_of_le hs hst)))
      (hg_t.mono_set (Set.uIcc_subset_uIcc_right (Set.mem_uIcc_of_le hs hst))),
    ← intervalIntegral.integral_add_adjacent_intervals
      (hi_t.mono_set (Set.uIcc_subset_uIcc_left (Set.mem_uIcc_of_le hs hst)))
      (hi_t.mono_set (Set.uIcc_subset_uIcc_right (Set.mem_uIcc_of_le hs hst)))] at heq_t
  linarith

theorem duhamelMild_energy_le (ν : ℝ) (hν : 0 < ν) (ω₀ : StripL2) {f : ℝ → StripL2}
    {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) (hf : IntegrableOn f (Set.Ioc 0 t) volume) :
    ‖duhamelMild ν hν ω₀ f t‖ ^ 2 +
        2 * ν * ∫ τ in s..t, stripGradNormSq (duhamelMild ν hν ω₀ f τ) ≤
      2 * (‖duhamelMild ν hν ω₀ f s‖ + ∫ τ in s..t, ‖f τ‖) ^ 2 := by
  have ht : 0 ≤ t := hs.trans hst
  have heq := duhamelMild_energy_eq ν hν ω₀ hs hst hf
  let M : ℝ := ‖duhamelMild ν hν ω₀ f s‖ + ∫ τ in s..t, ‖f τ‖
  have hM_nn : 0 ≤ M := add_nonneg (norm_nonneg _)
    (intervalIntegral.integral_nonneg hst fun _ _ ↦ norm_nonneg _)
  have h_inner_le : ∫ τ in s..t, ⟪f τ, duhamelMild ν hν ω₀ f τ⟫_ℝ ≤ M * ∫ τ in s..t, ‖f τ‖ := by
    rw [intervalIntegral.integral_of_le hst, intervalIntegral.integral_of_le hst,
      ← integral_const_mul]
    refine setIntegral_mono_on
      ((integrableOn_inner_duhamelMild ν hν ω₀ ht hf).mono_set (Set.Ioc_subset_Ioc_left hs))
      ((hf.mono_set (Set.Ioc_subset_Ioc_left hs)).norm.const_mul M) measurableSet_Ioc
      fun τ hτ ↦ ?_
    have hτ_le : ‖duhamelMild ν hν ω₀ f τ‖ ≤ M := by
      have h1 := norm_duhamelMild_le_of_le ν hν ω₀ hs hτ.1.le
        (hf.mono_set (Set.Ioc_subset_Ioc_right hτ.2))
      have h2 : ∫ r in s..τ, ‖f r‖ ≤ ∫ r in s..t, ‖f r‖ := by
        rw [intervalIntegral.integral_of_le hτ.1.le, intervalIntegral.integral_of_le hst]
        exact setIntegral_mono_set (hf.mono_set (Set.Ioc_subset_Ioc_left hs)).norm
          (ae_of_all _ fun _ ↦ norm_nonneg _)
          (Eventually.of_forall fun _ h ↦ Set.Ioc_subset_Ioc_right hτ.2 h)
      linarith
    exact ((le_abs_self _).trans (abs_real_inner_le_norm (f τ)
      (duhamelMild ν hν ω₀ f τ))).trans
      ((mul_le_mul_of_nonneg_left hτ_le (norm_nonneg (f τ))).trans_eq (mul_comm _ _))
  have ha : ‖duhamelMild ν hν ω₀ f s‖ ≤ M := le_add_of_nonneg_right
    (intervalIntegral.integral_nonneg hst fun _ _ ↦ norm_nonneg _)
  have hb : ∫ τ in s..t, ‖f τ‖ ≤ M := le_add_of_nonneg_left (norm_nonneg _)
  nlinarith [sq_nonneg M, sq_nonneg ‖duhamelMild ν hν ω₀ f s‖]

theorem duhamelMild_energy_le_of_inner_nonpos (ν : ℝ) (hν : 0 < ν) (ω₀ : StripL2)
    {f : ℝ → StripL2} {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t)
    (hf : IntegrableOn f (Set.Ioc 0 t) volume)
    (hinner : ∀ᵐ τ ∂volume.restrict (Set.Ioc s t),
      ⟪f τ, duhamelMild ν hν ω₀ f τ⟫_ℝ ≤ 0) :
    ‖duhamelMild ν hν ω₀ f t‖ ^ 2 +
        2 * ν * ∫ τ in s..t, stripGradNormSq (duhamelMild ν hν ω₀ f τ) ≤
      ‖duhamelMild ν hν ω₀ f s‖ ^ 2 := by
  have heq := duhamelMild_energy_eq ν hν ω₀ hs hst hf
  have hint_nonpos : ∫ τ in s..t, ⟪f τ, duhamelMild ν hν ω₀ f τ⟫_ℝ ≤ 0 := by
    rw [intervalIntegral.integral_of_le hst]; exact integral_nonpos_of_ae hinner
  linarith

theorem sqrt_integral_stripGradNormSq_duhamelMild_le (ν : ℝ) (hν : 0 < ν) {T : ℝ} (hT : 0 ≤ T)
    (ω₀ : StripL2) {f : ℝ → StripL2} (hf : IntegrableOn f (Set.Ioc 0 T) volume) :
    Real.sqrt (∫ τ in (0 : ℝ)..T, stripGradNormSq (duhamelMild ν hν ω₀ f τ)) ≤
      (Real.sqrt ν)⁻¹ * (‖ω₀‖ + ∫ τ in (0 : ℝ)..T, ‖f τ‖) := by
  have hle := duhamelMild_energy_le ν hν ω₀ le_rfl hT hf
  rw [duhamelMild_zero] at hle
  have h_int_le : ∫ τ in (0 : ℝ)..T, stripGradNormSq (duhamelMild ν hν ω₀ f τ) ≤
      ν⁻¹ * (‖ω₀‖ + ∫ τ in (0 : ℝ)..T, ‖f τ‖) ^ 2 := by
    have h2 : 2 * ν * ∫ τ in (0 : ℝ)..T, stripGradNormSq (duhamelMild ν hν ω₀ f τ) ≤
        2 * (‖ω₀‖ + ∫ τ in (0 : ℝ)..T, ‖f τ‖) ^ 2 := by
          linarith [sq_nonneg ‖duhamelMild ν hν ω₀ f T‖]
    calc ∫ τ in (0 : ℝ)..T, stripGradNormSq (duhamelMild ν hν ω₀ f τ)
        = (2 * ν)⁻¹ * (2 * ν * ∫ τ in (0 : ℝ)..T, stripGradNormSq (duhamelMild ν hν ω₀ f τ)) :=
          by field_simp [hν.ne']
      _ ≤ (2 * ν)⁻¹ * (2 * (‖ω₀‖ + ∫ τ in (0 : ℝ)..T, ‖f τ‖) ^ 2) :=
          mul_le_mul_of_nonneg_left h2 (by positivity)
      _ = ν⁻¹ * (‖ω₀‖ + ∫ τ in (0 : ℝ)..T, ‖f τ‖) ^ 2 := by field_simp [hν.ne']
  have hr_nn : 0 ≤ ‖ω₀‖ + ∫ τ in (0 : ℝ)..T, ‖f τ‖ :=
    add_nonneg (norm_nonneg _) (intervalIntegral.integral_nonneg hT fun _ _ ↦ norm_nonneg _)
  exact (Real.sqrt_le_sqrt h_int_le).trans_eq (by
    rw [Real.sqrt_mul (by positivity), Real.sqrt_inv, Real.sqrt_sq hr_nn])

end Papers.arxiv_2108_11602

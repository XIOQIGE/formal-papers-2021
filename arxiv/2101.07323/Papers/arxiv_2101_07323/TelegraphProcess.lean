module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Francisco Alegría, Juan C. Pozo, "Non-local
   in time telegraph equations and very slowly growing variances", arXiv:2101.07323 (v1),
   https://arxiv.org/abs/2101.07323, DOI: https://doi.org/10.1090/proc/15390.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2101_07323.KacTelegraphCharFun
public import Papers.arxiv_2101_07323.PCSubordinator

import PaperLib.Analysis.LaplaceTransform.LerchLaplaceUniqueness
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.CompletelyMonotone.Bernstein.Exponential.Measure
import TauCeti.Analysis.CompletelyMonotone.Bernstein.Kernel
import TauCeti.Analysis.CompletelyMonotone.Laplace.Representation
import TauCeti.MeasureTheory.Integral.Bind
import TauCeti.Probability.Distributions.Exponential.Basic
import TauCeti.Probability.Moments.Mixture

/-!
# Non-Local Telegraph Fundamental Solution Law, Variance, and Fourier PDE

Properties of the subordinated non-local telegraph fundamental solution law
`telegraphFundamentalLaw η ν ℓ t`, its genuine spatial variance `telegraphVariance η ν ℓ t`, and
the spatial Fourier-mode non-local telegraph PDE `IsTelegraphFundamentalCharFun` for
`arXiv:2101.07323v1`, proved under standard Lean axioms:

- Measurability of `pcSubordinatorLaw ℓ` and `kacTelegraphLaw η ν`, probability measure property,
  spatial reflection invariance, $L^2$-integrability, and zero mean of `telegraphFundamentalLaw`.
- Exact variance formula $\mathrm{Var}[X(t)] = 2\nu (1 * \ell * r_\eta)(t)$, Volterra equation
  $\mathrm{Var}[X(t)] + \eta (\ell * \mathrm{Var}[X(\cdot)])(t) = 2\nu (1 * \ell * \ell)(t)$,
  continuity, interval non-vanishing for $(\mathcal{PC})$ pairs, strict monotonicity and strict
  positivity on $(0, \infty)$, and exact Laplace transform
  $\widehat{\mathrm{Var}[X(\cdot)]}(s) = \frac{2\nu}{s} \frac{\widehat{\ell}(s)^2}
  {1 + \eta \widehat{\ell}(s)}$.
- Verification that $(t, \xi) \mapsto \mathrm{charFun}(\mathrm{telegraphFundamentalLaw}\;\eta\;\nu\;
  \ell\;t)\;\xi$ solves the non-local in time telegraph Fourier-mode problem
  `IsTelegraphFundamentalCharFun η ν k`.

## Main declarations

- `Papers.arxiv_2101_07323.IsPCKernelPair.measurable_pcSubordinatorLaw`,
  `Papers.arxiv_2101_07323.measurable_kacTelegraphLaw`,
  `Papers.arxiv_2101_07323.IsPCKernelPair.isProbabilityMeasure_telegraphFundamentalLaw`,
  `Papers.arxiv_2101_07323.IsPCKernelPair.telegraphFundamentalLaw_map_neg`,
  `Papers.arxiv_2101_07323.IsPCKernelPair.memLp_id_two_telegraphFundamentalLaw`,
  `Papers.arxiv_2101_07323.IsPCKernelPair.integral_id_telegraphFundamentalLaw`
- `Papers.arxiv_2101_07323.telegraphVariance_nonneg`,
  `Papers.arxiv_2101_07323.telegraphVariance_eq_zero_of_nonpos`,
  `Papers.arxiv_2101_07323.IsPCKernelPair.telegraphVariance_eq_two_mul_nu_conv`,
  `Papers.arxiv_2101_07323.IsPCKernelPair.volterra_eq_telegraphVariance`,
  `Papers.arxiv_2101_07323.IsPCKernelPair.continuousOn_telegraphVariance`,
  `Papers.arxiv_2101_07323.IsPCKernelPair.strictMonoOn_telegraphVariance`,
  `Papers.arxiv_2101_07323.IsPCKernelPair.monotoneOn_telegraphVariance`,
  `Papers.arxiv_2101_07323.IsPCKernelPair.monotoneOn_Ioi_telegraphVariance`,
  `Papers.arxiv_2101_07323.IsPCKernelPair.telegraphVariance_pos`,
  `Papers.arxiv_2101_07323.IsPCKernelPair.integrableOn_exp_mul_telegraphVariance`,
  `Papers.arxiv_2101_07323.IsPCKernelPair.realLaplaceTransform_telegraphVariance`
- `Papers.arxiv_2101_07323.IsPCKernelPair.isTelegraphFundamentalCharFun_telegraphFundamentalLaw`

## Source correspondence

In `Non-local-Tele-_Alegria-Pozo_-Accepted-Version.tex`
(`arXiv:2101.07323v1`):

- Section 1 (``, ``, ``):
  subordinated fundamental solution law and non-local Fourier-mode PDE.
- Section 3 (``, ``, L229–237, L255–258): Volterra
  equation, positivity, monotonicity, convolution formula, and Laplace transform of the variance.

## Formalization Notes

None in this module.
-/

public section
noncomputable section

namespace Papers.arxiv_2101_07323

open Asymptotics Filter LaplaceTransform MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

/-! ### 1. Measurability and Common Integral/Laplace Helpers -/

private lemma locallyIntegrableOn_Ici_iff {E : Type*} [NormedAddCommGroup E] {f : ℝ → E} :
    LocallyIntegrableOn f (Ici (0 : ℝ)) volume ↔
      ∀ T ≥ (0 : ℝ), IntegrableOn f (Icc 0 T) volume := by
  refine ⟨fun hf T _ ↦ hf.integrableOn_compact_subset Icc_subset_Ici_self isCompact_Icc,
    fun hf x hx ↦ ?_⟩
  refine ⟨Icc 0 (x + 1), ?_, hf (x + 1) (by linarith [mem_Ici.mp hx])⟩
  rw [mem_nhdsWithin_iff_exists_mem_nhds_inter]
  exact ⟨Iio (x + 1), Iio_mem_nhds (by linarith), fun y hy ↦ ⟨hy.2, hy.1.le⟩⟩

private lemma exists_nonneg_measurable_ae_eq_Ici {f : ℝ → ℝ}
    (hf : LocallyIntegrableOn f (Ici 0) volume)
    (hnn : ∀ᵐ t ∂(volume.restrict (Ioi 0)), 0 ≤ f t) :
    ∃ g : ℝ → ℝ, Measurable g ∧ (∀ t, 0 ≤ g t) ∧ g =ᵐ[volume.restrict (Ici 0)] f := by
  have haesm : AEStronglyMeasurable f (volume.restrict (Ici (0 : ℝ))) := hf.aestronglyMeasurable
  let g₀ : ℝ → ℝ := (Ici (0 : ℝ)).indicator (haesm.mk f)
  have hg₀_m : Measurable g₀ :=
    haesm.stronglyMeasurable_mk.measurable.indicator measurableSet_Ici
  have hg₀_ae : g₀ =ᵐ[volume.restrict (Ici 0)] f := by
    filter_upwards [ae_restrict_mem measurableSet_Ici, haesm.ae_eq_mk] with t ht hmk
    simp [g₀, indicator_of_mem ht, hmk]
  have hnn_Ici : ∀ᵐ t ∂(volume.restrict (Ici 0)), 0 ≤ f t := by
    rw [← Measure.restrict_congr_set Ioi_ae_eq_Ici]; exact hnn
  refine ⟨fun t ↦ max (g₀ t) 0, hg₀_m.max measurable_const, fun t ↦ le_max_right _ _, ?_⟩
  filter_upwards [hg₀_ae, hnn_Ici] with t ht hft
  rw [ht, max_eq_left hft]

private lemma measurable_ae_eq_Ici_of_exp_neg {f : ℝ → ℝ} {s : ℝ}
    (hf : IntegrableOn (fun t ↦ Real.exp (-s * t) * f t) (Ioi 0) volume) :
    ∃ g : ℝ → ℝ, Measurable g ∧ g =ᵐ[volume.restrict (Ici 0)] f := by
  have hfa : AEStronglyMeasurable f (volume.restrict (Ioi (0 : ℝ))) := by
    have hm : AEStronglyMeasurable (fun t : ℝ ↦ Real.exp (s * t) * (Real.exp (-s * t) * f t))
        (volume.restrict (Ioi (0 : ℝ))) :=
      (by fun_prop : Continuous fun t : ℝ ↦ Real.exp (s * t)).aestronglyMeasurable.mul
        hf.aestronglyMeasurable
    refine hm.congr (Eventually.of_forall fun t ↦ ?_)
    dsimp only
    rw [← mul_assoc, ← Real.exp_add, show s * t + -s * t = 0 by ring, Real.exp_zero, one_mul]
  let g : ℝ → ℝ := (Ioi (0 : ℝ)).indicator (hfa.mk f)
  refine ⟨g, hfa.stronglyMeasurable_mk.measurable.indicator measurableSet_Ioi, ?_⟩
  rw [← Measure.restrict_congr_set Ioi_ae_eq_Ici]
  filter_upwards [ae_restrict_mem measurableSet_Ioi, hfa.ae_eq_mk] with t ht hmk
  simp [g, indicator_of_mem ht, hmk]

private lemma integrableOn_exp_neg_mul_halfLineConv {f g : ℝ → ℝ} {s : ℝ}
    (hf : IntegrableOn (fun t ↦ Real.exp (-s * t) * f t) (Ioi 0) volume)
    (hg : IntegrableOn (fun t ↦ Real.exp (-s * t) * g t) (Ioi 0) volume) :
    IntegrableOn (fun t ↦ Real.exp (-s * t) * halfLineConv f g t) (Ioi 0) volume := by
  rcases measurable_ae_eq_Ici_of_exp_neg hf with ⟨f_m, hf_m, hf_ae⟩
  rcases measurable_ae_eq_Ici_of_exp_neg hg with ⟨g_m, hg_m, hg_ae⟩
  let u : ℝ → ℝ := fun t ↦ Real.exp (-s * t) * f_m t
  let v : ℝ → ℝ := fun t ↦ Real.exp (-s * t) * g_m t
  have hu_m : Measurable u := (by fun_prop : Measurable fun t ↦ Real.exp (-s * t)).mul hf_m
  have hv_m : Measurable v := (by fun_prop : Measurable fun t ↦ Real.exp (-s * t)).mul hg_m
  have hu_i : IntegrableOn u (Ici 0) := by
    rw [IntegrableOn, ← Measure.restrict_congr_set Ioi_ae_eq_Ici]
    exact hf.congr_fun_ae <| (ae_restrict_of_ae_restrict_of_subset Ioi_subset_Ici_self
      hf_ae.symm).mono fun t ht ↦ by dsimp only [u]; rw [ht]
  have hv_i : IntegrableOn v (Ici 0) := by
    rw [IntegrableOn, ← Measure.restrict_congr_set Ioi_ae_eq_Ici]
    exact hg.congr_fun_ae <| (ae_restrict_of_ae_restrict_of_subset Ioi_subset_Ici_self
      hg_ae.symm).mono fun t ht ↦ by dsimp only [v]; rw [ht]
  have hconv := integrableOn_halfLineConv_Ici_of_signed hu_m hv_m hu_i hv_i
  refine (hconv.mono_set Ioi_subset_Ici_self).congr_fun (fun t _ ↦ ?_) measurableSet_Ioi
  dsimp only [u, v]
  rw [← exp_mul_halfLineConv f_m g_m s t, halfLineConv_congr_ae_Ici hf_ae hg_ae t]

private lemma realLaplaceTransform_halfLineConv {f g : ℝ → ℝ} {s : ℝ}
    (hf : IntegrableOn (fun t ↦ Real.exp (-s * t) * f t) (Ioi 0) volume)
    (hg : IntegrableOn (fun t ↦ Real.exp (-s * t) * g t) (Ioi 0) volume) :
    realLaplaceTransform (halfLineConv f g) s =
      realLaplaceTransform f s * realLaplaceTransform g s := by
  rcases measurable_ae_eq_Ici_of_exp_neg hf with ⟨f_m, hf_m, hf_ae⟩
  rcases measurable_ae_eq_Ici_of_exp_neg hg with ⟨g_m, hg_m, hg_ae⟩
  let u : ℝ → ℝ := fun t ↦ Real.exp (-s * t) * f_m t
  let v : ℝ → ℝ := fun t ↦ Real.exp (-s * t) * g_m t
  have hu_m : Measurable u := (by fun_prop : Measurable fun t ↦ Real.exp (-s * t)).mul hf_m
  have hv_m : Measurable v := (by fun_prop : Measurable fun t ↦ Real.exp (-s * t)).mul hg_m
  have hu_i : IntegrableOn u (Ici 0) := by
    rw [IntegrableOn, ← Measure.restrict_congr_set Ioi_ae_eq_Ici]
    exact hf.congr_fun_ae <| (ae_restrict_of_ae_restrict_of_subset Ioi_subset_Ici_self
      hf_ae.symm).mono fun t ht ↦ by dsimp only [u]; rw [ht]
  have hv_i : IntegrableOn v (Ici 0) := by
    rw [IntegrableOn, ← Measure.restrict_congr_set Ioi_ae_eq_Ici]
    exact hg.congr_fun_ae <| (ae_restrict_of_ae_restrict_of_subset Ioi_subset_Ici_self
      hg_ae.symm).mono fun t ht ↦ by dsimp only [v]; rw [ht]
  have hmul := setIntegral_Ici_halfLineConv_of_signed hu_m hv_m hu_i hv_i
  have hu_eq : ∫ t in Ici 0, u t = realLaplaceTransform f s := by
    rw [realLaplaceTransform_def, ← Measure.restrict_congr_set Ioi_ae_eq_Ici]
    exact integral_congr_ae <| (ae_restrict_of_ae_restrict_of_subset Ioi_subset_Ici_self
      hf_ae).mono fun t ht ↦ by dsimp only [u]; rw [ht]
  have hv_eq : ∫ t in Ici 0, v t = realLaplaceTransform g s := by
    rw [realLaplaceTransform_def, ← Measure.restrict_congr_set Ioi_ae_eq_Ici]
    exact integral_congr_ae <| (ae_restrict_of_ae_restrict_of_subset Ioi_subset_Ici_self
      hg_ae).mono fun t ht ↦ by dsimp only [v]; rw [ht]
  have hconv_eq : ∫ t in Ici 0, halfLineConv u v t =
      realLaplaceTransform (halfLineConv f g) s := by
    rw [realLaplaceTransform_def, ← Measure.restrict_congr_set Ioi_ae_eq_Ici]
    refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
    dsimp only [u, v]
    rw [← exp_mul_halfLineConv f_m g_m s t, halfLineConv_congr_ae_Ici hf_ae hg_ae t]
  rw [hconv_eq, hu_eq, hv_eq] at hmul
  exact hmul

private lemma realLaplaceTransform_one {s : ℝ} (hs : 0 < s) :
    realLaplaceTransform (1 : ℝ → ℝ) s = s⁻¹ := by
  rw [realLaplaceTransform_def]
  simp only [Pi.one_apply, mul_one, integral_exp_mul_Ioi (neg_lt_zero.mpr hs) 0, mul_zero,
    Real.exp_zero, neg_div_neg_eq, one_div]

private lemma integrableOn_exp_neg_mul_one {s : ℝ} (hs : 0 < s) :
    IntegrableOn (fun t : ℝ ↦ Real.exp (-s * t) * (1 : ℝ → ℝ) t) (Ioi 0) volume := by
  simpa only [Pi.one_apply, mul_one] using integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hs) 0

private lemma continuousOn_of_Ioi_to_measurable_ite {f : ℝ → ℝ} (c : ℝ)
    (hf : ContinuousOn f (Ici 0)) :
    Measurable (fun t : ℝ ↦ if 0 < t then f t else c) := by
  have hc_exp : Continuous (fun y : ℝ ↦ f (Real.exp y)) :=
    hf.comp_continuous Real.continuous_exp fun y ↦ (Real.exp_pos y).le
  have heq : (fun t : ℝ ↦ if 0 < t then f t else c) =
      fun t : ℝ ↦ if t ∈ Ioi (0 : ℝ) then f (Real.exp (Real.log t)) else c := by
    ext t
    by_cases ht : t ∈ Ioi (0 : ℝ)
    · have ht' : 0 < t := ht
      rw [ite_eq_left ht', ite_eq_left ht, Real.exp_log ht']
    · have ht' : ¬ 0 < t := ht
      rw [ite_eq_right ht', ite_eq_right ht]
  rw [heq]
  exact Measurable.ite measurableSet_Ioi (hc_exp.measurable.comp Real.measurable_log)
    measurable_const

/-- Measurability of the $(\mathcal{PC})$ operational-time law `pcSubordinatorLaw ℓ`. -/
theorem IsPCKernelPair.measurable_pcSubordinatorLaw {k ℓ : ℝ → ℝ} (h : IsPCKernelPair k ℓ) :
    Measurable (pcSubordinatorLaw ℓ) := by
  let F : ℝ → ℝ → ℝ := fun t s ↦
    if 0 < t then pcSubordinatorLaplace ℓ t s else pcSubordinatorLaplace ℓ 1 s
  have hF_cm : ∀ t : ℝ, TauCeti.IsContinuousCompletelyMonotoneOnIoi (F t) := fun t ↦ by
    dsimp only [F]
    split_ifs with ht
    · exact h.isContinuousCompletelyMonotoneOnIoi_pcSubordinatorLaplace ht
    · exact h.isContinuousCompletelyMonotoneOnIoi_pcSubordinatorLaplace zero_lt_one
  have hF_meas : ∀ n : ℕ, Measurable fun t : ℝ ↦ F t (n : ℝ) := fun n ↦
    continuousOn_of_Ioi_to_measurable_ite (pcSubordinatorLaplace ℓ 1 (n : ℝ))
      (h.continuousOn_pcSubordinatorLaplace_t (n : ℝ))
  have hbern : Measurable fun t : ℝ ↦ TauCeti.bernsteinMeasure (F t) :=
    TauCeti.measurable_bernsteinMeasure hF_cm hF_meas
  have heq : pcSubordinatorLaw ℓ =
      fun t : ℝ ↦ if t ∈ Iic (0 : ℝ) then Measure.dirac 0 else TauCeti.bernsteinMeasure (F t) := by
    ext t s
    by_cases ht : t ∈ Iic (0 : ℝ)
    · have ht' : t ≤ 0 := ht
      rw [ite_eq_left ht, pcSubordinatorLaw_of_nonpos ℓ ht']
    · have ht' : 0 < t := not_le.mp ht
      rw [ite_eq_right ht, pcSubordinatorLaw_of_pos ℓ ht']
      congr 2
      dsimp only [F]
      ext u
      exact (ite_eq_left ht').symm
  rw [heq]
  exact Measurable.ite measurableSet_Iic measurable_const hbern

/-- Measurability of the classical Goldstein–Kac Markov kernel `kacTelegraphLaw η ν`. -/
theorem measurable_kacTelegraphLaw (η ν : ℝ) :
    Measurable (kacTelegraphLaw η ν) := by
  refine Measure.measurable_of_measurable_coe _ fun s hs ↦ ?_
  classical
  let T : ℝ≥0 → ℝ → ℝ := fun τ x ↦ Real.sqrt ν * (τ : ℝ) * x
  let G : ℝ≥0 × ℝ → ℝ≥0∞ := fun p ↦
    if T p.1 p.2 ∈ s then ENNReal.ofReal (kacUnitKernel (η * (p.1 : ℝ) / 2) p.2) else 0
  have hT_cont : Continuous (fun p : ℝ≥0 × ℝ ↦ T p.1 p.2) := by
    dsimp only [T]; fun_prop
  have hS_m : MeasurableSet {p : ℝ≥0 × ℝ | T p.1 p.2 ∈ s} := hT_cont.measurable hs
  have hK_m : Measurable fun p : ℝ≥0 × ℝ ↦
      ENNReal.ofReal (kacUnitKernel (η * (p.1 : ℝ) / 2) p.2) :=
    ENNReal.measurable_ofReal.comp
      (continuous_kacUnitKernel_prod.comp
        (((continuous_const.mul NNReal.continuous_coe).div_const 2).comp continuous_fst
          |>.prodMk continuous_snd)).measurable
  have hG_m : Measurable (Function.uncurry fun τ x ↦ G (τ, x)) :=
    Measurable.ite hS_m hK_m measurable_const
  have hμ_fin : IsFiniteMeasure (volume.restrict (Ioo (-1 : ℝ) 1)) :=
    ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioo]; exact ENNReal.ofReal_lt_top⟩
  have hton : Measurable fun τ : ℝ≥0 ↦
      ∫⁻ x, G (τ, x) ∂(volume.restrict (Ioo (-1 : ℝ) 1)) :=
    hG_m.lintegral_prod_right'
  have hdir1 : Measurable fun τ : ℝ≥0 ↦ s.indicator (1 : ℝ → ℝ≥0∞) (T τ (-1)) :=
    (measurable_const.indicator hs).comp (by dsimp only [T]; fun_prop)
  have hdir2 : Measurable fun τ : ℝ≥0 ↦ s.indicator (1 : ℝ → ℝ≥0∞) (T τ 1) :=
    (measurable_const.indicator hs).comp (by dsimp only [T]; fun_prop)
  have hpre : Measurable fun τ : ℝ≥0 ↦
      ENNReal.ofReal (Real.exp (-(η * (τ : ℝ) / 2)) / 2) := by
    fun_prop
  have heq : (fun τ : ℝ≥0 ↦ kacTelegraphLaw η ν τ s) = fun τ : ℝ≥0 ↦
      ENNReal.ofReal (Real.exp (-(η * (τ : ℝ) / 2)) / 2) *
          (s.indicator (1 : ℝ → ℝ≥0∞) (T τ (-1)) + s.indicator (1 : ℝ → ℝ≥0∞) (T τ 1)) +
        ∫⁻ x, G (τ, x) ∂(volume.restrict (Ioo (-1 : ℝ) 1)) := by
    ext τ
    have hTτ_m : Measurable (T τ) := by dsimp only [T]; fun_prop
    rw [kacTelegraphLaw_def, Measure.map_apply hTτ_m hs, kacUnitLaw_def,
      add_apply, smul_apply, smul_eq_mul, add_apply,
      Measure.dirac_apply' _ (hTτ_m hs), Measure.dirac_apply' _ (hTτ_m hs),
      withDensity_apply _ (hTτ_m hs), ← lintegral_indicator (hTτ_m hs)]
    have hind (x : ℝ) : (T τ ⁻¹' s).indicator (1 : ℝ → ℝ≥0∞) x =
        s.indicator (1 : ℝ → ℝ≥0∞) (T τ x) := by
      by_cases hx : T τ x ∈ s <;> simp [hx]
    have hlint : ∫⁻ x, (T τ ⁻¹' s).indicator
          (fun x ↦ ENNReal.ofReal (kacUnitKernel (η * (τ : ℝ) / 2) x)) x
          ∂(volume.restrict (Ioo (-1 : ℝ) 1)) =
        ∫⁻ x, G (τ, x) ∂(volume.restrict (Ioo (-1 : ℝ) 1)) := by
      refine lintegral_congr fun x ↦ ?_
      dsimp only [G]
      by_cases hx : T τ x ∈ s <;> simp [hx]
    rw [hind (-1), hind 1, hlint]
  rw [heq]
  exact (hpre.mul (hdir1.add hdir2)).add hton

/-! ### 2. Probability Law, Symmetry, $L^2$-Integrability, and Mean -/

/-- For $(k, \ell) \in (\mathcal{PC})$ and $\eta \ge 0$, `telegraphFundamentalLaw η ν ℓ t` is a
probability measure on $\mathbb{R}$. -/
theorem IsPCKernelPair.isProbabilityMeasure_telegraphFundamentalLaw {k ℓ : ℝ → ℝ}
    (h : IsPCKernelPair k ℓ) {η : ℝ} (hη : 0 ≤ η) (ν t : ℝ) :
    IsProbabilityMeasure (telegraphFundamentalLaw η ν ℓ t) := by
  have hsub : IsProbabilityMeasure (pcSubordinatorLaw ℓ t) :=
    h.isProbabilityMeasure_pcSubordinatorLaw t
  rw [telegraphFundamentalLaw_def]
  exact isProbabilityMeasure_bind (measurable_kacTelegraphLaw η ν).aemeasurable
    (Eventually.of_forall fun τ ↦ isProbabilityMeasure_kacTelegraphLaw hη ν τ)

/-- Spatial reflection invariance `(telegraphFundamentalLaw η ν ℓ t).map Neg.neg =
telegraphFundamentalLaw η ν ℓ t`. -/
theorem IsPCKernelPair.telegraphFundamentalLaw_map_neg {k ℓ : ℝ → ℝ}
    (_h : IsPCKernelPair k ℓ) (η ν t : ℝ) :
    (telegraphFundamentalLaw η ν ℓ t).map Neg.neg = telegraphFundamentalLaw η ν ℓ t := by
  rw [telegraphFundamentalLaw_def,
    Measure.map_bind (measurable_kacTelegraphLaw η ν).aemeasurable measurable_neg.aemeasurable]
  simp_rw [kacTelegraphLaw_map_neg]

/-- Square integrability `MemLp id 2 (telegraphFundamentalLaw η ν ℓ t)` for $t \ge 0$. -/
theorem IsPCKernelPair.memLp_id_two_telegraphFundamentalLaw {k ℓ : ℝ → ℝ}
    (h : IsPCKernelPair k ℓ) {η ν : ℝ} (hη : 0 < η) (hν : 0 ≤ ν) {t : ℝ} (ht : 0 ≤ t) :
    MemLp id 2 (telegraphFundamentalLaw η ν ℓ t) := by
  rw [telegraphFundamentalLaw_def,
    Measure.memLp_two_bind_iff (measurable_kacTelegraphLaw η ν) aestronglyMeasurable_id]
  refine ⟨Eventually.of_forall fun τ ↦ memLp_id_two_kacTelegraphLaw hη.le ν τ, ?_⟩
  have hval : (fun τ : ℝ≥0 ↦ ∫ z : ℝ, ‖id z‖ ^ 2 ∂(kacTelegraphLaw η ν τ)) =
      fun τ : ℝ≥0 ↦ (2 * ν / η) * ((τ : ℝ) - (1 - Real.exp (-η * (τ : ℝ))) / η) := by
    ext τ
    have hprob := isProbabilityMeasure_kacTelegraphLaw hη.le ν τ
    have hmem := memLp_id_two_kacTelegraphLaw hη.le ν τ
    have hvar := variance_of_integral_eq_zero measurable_id.aemeasurable
      (integral_id_kacTelegraphLaw η ν τ)
    simp only [id_eq] at hvar ⊢
    rw [show (fun z : ℝ ↦ ‖z‖ ^ 2) = fun z : ℝ ↦ z ^ 2 from
      funext fun z ↦ by rw [Real.norm_eq_abs, sq_abs], ← hvar,
      variance_id_kacTelegraphLaw hη hν τ]
  rw [hval]
  have hint_coe := h.integrable_coe_pcSubordinatorLaw ht
  have hcont : Continuous fun τ : ℝ≥0 ↦
      (2 * ν / η) * ((τ : ℝ) - (1 - Real.exp (-η * (τ : ℝ))) / η) := by
    fun_prop
  refine (hint_coe.const_mul (2 * ν / η)).mono' hcont.aestronglyMeasurable ?_
  refine Eventually.of_forall fun τ : ℝ≥0 ↦ ?_
  have hexp_le : Real.exp (-η * (τ : ℝ)) ≤ 1 :=
    Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hη.le) τ.2)
  have hrem_nn : 0 ≤ (1 - Real.exp (-η * (τ : ℝ))) / η :=
    div_nonneg (sub_nonneg.mpr hexp_le) hη.le
  have hrem_le : (1 - Real.exp (-η * (τ : ℝ))) / η ≤ (τ : ℝ) := by
    rw [div_le_iff₀ hη]
    linarith [Real.add_one_le_exp (-η * (τ : ℝ))]
  rw [Real.norm_of_nonneg (mul_nonneg (by positivity) (sub_nonneg.mpr hrem_le))]
  exact mul_le_mul_of_nonneg_left (sub_le_self (τ : ℝ) hrem_nn) (by positivity)

/-- Zero mean $\int z\,\mathrm{d}(\mathrm{telegraphFundamentalLaw}\;\eta\;\nu\;\ell\;t)(z) = 0$. -/
theorem IsPCKernelPair.integral_id_telegraphFundamentalLaw {k ℓ : ℝ → ℝ}
    (h : IsPCKernelPair k ℓ) {η ν : ℝ} (_hη : 0 < η) (_hν : 0 ≤ ν) {t : ℝ} (_ht : 0 ≤ t) :
    ∫ z : ℝ, z ∂(telegraphFundamentalLaw η ν ℓ t) = 0 := by
  have hsymm : ∫ z : ℝ, z ∂(telegraphFundamentalLaw η ν ℓ t) =
      ∫ z : ℝ, z ∂((telegraphFundamentalLaw η ν ℓ t).map Neg.neg) := by
    rw [h.telegraphFundamentalLaw_map_neg]
  rw [integral_map (f := fun z : ℝ ↦ z) measurable_neg.aemeasurable (by fun_prop)] at hsymm
  have hsymm' : ∫ z : ℝ, z ∂(telegraphFundamentalLaw η ν ℓ t) =
      ∫ z : ℝ, -z ∂(telegraphFundamentalLaw η ν ℓ t) := hsymm
  rw [integral_neg] at hsymm'
  linarith

/-! ### 3. Variance Representation, Volterra Equation, Monotonicity, and Laplace Transform -/

/-- Nonnegativity of `telegraphVariance η ν ℓ t` for all $t \in \mathbb{R}$. -/
theorem telegraphVariance_nonneg (η ν : ℝ) (ℓ : ℝ → ℝ) (t : ℝ) :
    0 ≤ telegraphVariance η ν ℓ t := by
  rw [telegraphVariance_apply]
  exact variance_nonneg _ _

/-- For $t \le 0$ and $\eta \ge 0$, `telegraphVariance η ν ℓ t = 0`. -/
theorem telegraphVariance_eq_zero_of_nonpos {η : ℝ} (hη : 0 ≤ η) (ν : ℝ) (ℓ : ℝ → ℝ)
    {t : ℝ} (ht : t ≤ 0) :
    telegraphVariance η ν ℓ t = 0 := by
  rw [telegraphVariance_apply, telegraphFundamentalLaw_def, pcSubordinatorLaw_of_nonpos ℓ ht,
    Measure.dirac_bind (measurable_kacTelegraphLaw η ν), kacTelegraphLaw_def]
  have hfn : (fun x : ℝ ↦ Real.sqrt ν * ((0 : ℝ≥0) : ℝ) * x) = fun _ ↦ (0 : ℝ) := by
    ext x; simp
  have hunit := isProbabilityMeasure_kacUnitLaw (by positivity : 0 ≤ η * ((0 : ℝ≥0) : ℝ) / 2)
  rw [hfn, Measure.map_const, measure_univ, one_smul, variance_dirac]

private lemma integrable_exp_neg_mul_nnreal {μ : Measure ℝ≥0} [IsFiniteMeasure μ]
    {s : ℝ} (hs : 0 ≤ s) :
    Integrable (fun τ : ℝ≥0 ↦ Real.exp (-s * (τ : ℝ))) μ :=
  Integrable.of_bound
    ((Real.continuous_exp.comp (continuous_const.mul NNReal.continuous_coe)).aestronglyMeasurable)
    1 (Eventually.of_forall fun τ ↦ by
      rw [Real.norm_of_nonneg (Real.exp_pos _).le]
      exact Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hs) τ.2))

/-- Exact convolution representation of the non-local telegraph variance:
$\mathrm{Var}[X(t)] = 2\nu (1 * \ell * r_\eta)(t)$ for $t \ge 0$. -/
theorem IsPCKernelPair.telegraphVariance_eq_two_mul_nu_conv {k ℓ : ℝ → ℝ}
    (h : IsPCKernelPair k ℓ) {η ν : ℝ} (hη : 0 < η) (hν : 0 ≤ ν) {t : ℝ} (ht : 0 ≤ t) :
    telegraphVariance η ν ℓ t =
      2 * ν * halfLineConv 1 (halfLineConv ℓ (scalarResolvent η ℓ)) t := by
  have hsub_prob : IsProbabilityMeasure (pcSubordinatorLaw ℓ t) :=
    h.isProbabilityMeasure_pcSubordinatorLaw t
  rw [telegraphVariance_apply, telegraphFundamentalLaw_def,
    TauCeti.Probability.variance_bind (measurable_kacTelegraphLaw η ν)
      (Eventually.of_forall fun τ ↦ isProbabilityMeasure_kacTelegraphLaw hη.le ν τ)
      (by simpa only [← telegraphFundamentalLaw_def] using
        h.memLp_id_two_telegraphFundamentalLaw hη hν ht)]
  have hmean_zero : (fun τ : ℝ≥0 ↦ ∫ z : ℝ, id z ∂(kacTelegraphLaw η ν τ)) = 0 := by
    ext τ; exact integral_id_kacTelegraphLaw η ν τ
  rw [hmean_zero, variance_zero, add_zero]
  have hvar_eq : (fun τ : ℝ≥0 ↦ variance id (kacTelegraphLaw η ν τ)) =
      fun τ : ℝ≥0 ↦ (2 * ν / η) * ((τ : ℝ) - (1 - Real.exp (-η * (τ : ℝ))) / η) := by
    ext τ; exact variance_id_kacTelegraphLaw hη hν τ
  have hint_coe := h.integrable_coe_pcSubordinatorLaw ht
  have hexp_i := integrable_exp_neg_mul_nnreal (μ := pcSubordinatorLaw ℓ t) hη.le
  have hsub_i : Integrable (fun τ : ℝ≥0 ↦ (1 - Real.exp (-η * (τ : ℝ))) / η)
      (pcSubordinatorLaw ℓ t) :=
    ((integrable_const (1 : ℝ)).sub hexp_i).div_const η
  rw [hvar_eq, integral_const_mul, integral_sub hint_coe hsub_i, integral_div,
    integral_sub (integrable_const (1 : ℝ)) hexp_i, integral_const, smul_eq_mul,
    Measure.real, measure_univ, ENNReal.toReal_one, one_mul,
    h.integral_coe_pcSubordinatorLaw ht, h.integral_exp_neg_mul_pcSubordinatorLaw ht hη.le,
    pcSubordinatorLaplace_apply]
  have h1_res := halfLineConv_one_scalarResolvent_sub 0 η h.locIntegrable_right t
  have h0_eq : EqOn (scalarResolvent 0 ℓ) ℓ (Ici 0) :=
    fun u hu ↦ scalarResolvent_zero_eta ℓ hu
  rw [halfLineConv_congr (fun _ _ ↦ rfl) h0_eq t,
    halfLineConv_congr (fun _ _ ↦ rfl) (fun u _ ↦
      halfLineConv_congr h0_eq (fun _ _ ↦ rfl) u) t] at h1_res
  have hη_ne : η ≠ 0 := hη.ne'
  calc (2 * ν / η) *
        (halfLineConv 1 ℓ t - (1 - (1 - η * halfLineConv 1 (scalarResolvent η ℓ) t)) / η)
    _ = (2 * ν / η) * (halfLineConv 1 ℓ t - halfLineConv 1 (scalarResolvent η ℓ) t) := by
        field_simp; ring
    _ = (2 * ν / η) * (η * halfLineConv 1 (halfLineConv ℓ (scalarResolvent η ℓ)) t) := by
        rw [h1_res]; ring
    _ = 2 * ν * halfLineConv 1 (halfLineConv ℓ (scalarResolvent η ℓ)) t := by
        field_simp

private lemma integrableOn_Icc_one_mul_sub {f : ℝ → ℝ}
    (hf : LocallyIntegrableOn f (Ici 0) volume) {t : ℝ} (ht : 0 ≤ t) :
    IntegrableOn (fun y ↦ (1 : ℝ → ℝ) y * f (t - y)) (Icc 0 t) := by
  have hloc := locallyIntegrableOn_Ici_iff.mp hf t ht
  have hsub := (((intervalIntegrable_iff_integrableOn_Ioc_of_le ht).mpr
    (hloc.mono_set Ioc_subset_Icc_self)).comp_sub_left t eNorm_lt_top.ne).symm
  rw [sub_self, sub_zero, intervalIntegrable_iff_integrableOn_Ioc_of_le ht,
    ← integrableOn_Icc_iff_integrableOn_Ioc eNorm_lt_top.ne] at hsub
  exact hsub.congr_fun (fun _ _ ↦ by simp) measurableSet_Icc

/-- Volterra integral equation satisfied by the non-local telegraph variance:
$\mathrm{Var}[X(t)] + \eta (\ell * \mathrm{Var}[X(\cdot)])(t) = 2\nu (1 * \ell * \ell)(t)$ for
$t \ge 0$. -/
theorem IsPCKernelPair.volterra_eq_telegraphVariance {k ℓ : ℝ → ℝ}
    (h : IsPCKernelPair k ℓ) {η ν : ℝ} (hη : 0 < η) (hν : 0 ≤ ν) {t : ℝ} (ht : 0 ≤ t) :
    telegraphVariance η ν ℓ t + η * halfLineConv ℓ (telegraphVariance η ν ℓ) t =
      2 * ν * halfLineConv 1 (halfLineConv ℓ ℓ) t := by
  have hℓ := h.locIntegrable_right
  have hr := locallyIntegrableOn_scalarResolvent η hℓ
  have hV_eq : EqOn (telegraphVariance η ν ℓ)
      (fun s ↦ 2 * ν * halfLineConv 1 (halfLineConv ℓ (scalarResolvent η ℓ)) s) (Ici 0) :=
    fun _ hs ↦ h.telegraphVariance_eq_two_mul_nu_conv hη hν hs
  have hconv_V : halfLineConv ℓ (telegraphVariance η ν ℓ) t =
      2 * ν * halfLineConv 1 (halfLineConv ℓ (halfLineConv ℓ (scalarResolvent η ℓ))) t := by
    rw [halfLineConv_congr (fun _ _ ↦ rfl) hV_eq t, halfLineConv_mul_const,
      halfLineConv_comm ℓ _ t,
      ← halfLineConv_one_assoc (locallyIntegrableOn_halfLineConv hℓ hr) hℓ t]
    congr 1
    refine halfLineConv_congr_ae_Ici (Eventually.of_forall fun _ ↦ rfl) ?_ t
    filter_upwards [ae_halfLineConv_assoc_loc hℓ hr hℓ] with u hu
    rw [hu]
    exact halfLineConv_congr (fun _ _ ↦ rfl) (fun v _ ↦ halfLineConv_comm _ ℓ v) u
  have h1 := integrableOn_Icc_one_mul_sub (locallyIntegrableOn_halfLineConv hℓ hr) ht
  have h2 : IntegrableOn (fun y ↦
      (1 : ℝ → ℝ) y * (η * halfLineConv ℓ (halfLineConv ℓ (scalarResolvent η ℓ)) (t - y)))
      (Icc 0 t) :=
    IntegrableOn.congr_fun
      ((integrableOn_Icc_one_mul_sub
        (locallyIntegrableOn_halfLineConv hℓ (locallyIntegrableOn_halfLineConv hℓ hr))
        ht).const_mul η)
      (fun y _ ↦ by dsimp only [Pi.one_apply]; ring) measurableSet_Icc
  have hℓℓ_ae : (halfLineConv ℓ (scalarResolvent η ℓ) +
      fun s ↦ η * halfLineConv ℓ (halfLineConv ℓ (scalarResolvent η ℓ)) s)
      =ᵐ[volume.restrict (Ici 0)] halfLineConv ℓ ℓ := by
    have hmul_loc : LocallyIntegrableOn
        (fun s ↦ η * halfLineConv ℓ (scalarResolvent η ℓ) s) (Ici 0) volume :=
      locallyIntegrableOn_Ici_iff.mpr fun T hT ↦
        (locallyIntegrableOn_Ici_iff.mp (locallyIntegrableOn_halfLineConv hℓ hr) T hT).const_mul η
    filter_upwards [ae_halfLineConv_add_right_loc hℓ hr hmul_loc] with s hs
    have hlin : halfLineConv ℓ (fun y ↦ η * halfLineConv ℓ (scalarResolvent η ℓ) y) s =
        η * halfLineConv ℓ (halfLineConv ℓ (scalarResolvent η ℓ)) s :=
      halfLineConv_mul_const η ℓ _ s
    have hadd' : halfLineConv ℓ (scalarResolvent η ℓ) s +
        η * halfLineConv ℓ (halfLineConv ℓ (scalarResolvent η ℓ)) s =
        halfLineConv ℓ
          (scalarResolvent η ℓ + fun y ↦ η * halfLineConv ℓ (scalarResolvent η ℓ) y) s := by
      simp only [Pi.add_apply] at hs; rw [hs, hlin]
    simp only [Pi.add_apply] at hadd' ⊢
    rw [hadd']
    refine halfLineConv_congr_ae_Ici (Eventually.of_forall fun _ ↦ rfl) ?_ s
    filter_upwards [ae_scalarResolvent_add_conv_comm_eq η hℓ] with y hy
    simpa only [Pi.add_apply] using hy
  rw [h.telegraphVariance_eq_two_mul_nu_conv hη hν ht, hconv_V,
    show 2 * ν * halfLineConv 1 (halfLineConv ℓ (scalarResolvent η ℓ)) t +
        η * (2 * ν * halfLineConv 1 (halfLineConv ℓ (halfLineConv ℓ (scalarResolvent η ℓ))) t) =
      2 * ν * (halfLineConv 1 (halfLineConv ℓ (scalarResolvent η ℓ)) t +
        halfLineConv 1 (fun s ↦ η * halfLineConv ℓ (halfLineConv ℓ (scalarResolvent η ℓ)) s) t) by
      rw [halfLineConv_mul_const]; ring,
    ← halfLineConv_add_right h1 h2,
    halfLineConv_congr_ae_Ici (Eventually.of_forall fun _ ↦ rfl) hℓℓ_ae t]

/-- Continuity of `telegraphVariance η ν ℓ` on $[0, \infty)$. -/
theorem IsPCKernelPair.continuousOn_telegraphVariance {k ℓ : ℝ → ℝ}
    (h : IsPCKernelPair k ℓ) {η ν : ℝ} (hη : 0 < η) (hν : 0 ≤ ν) :
    ContinuousOn (telegraphVariance η ν ℓ) (Ici 0) := by
  have hcont : ContinuousOn
      (fun t ↦ 2 * ν * halfLineConv 1 (halfLineConv ℓ (scalarResolvent η ℓ)) t) (Ici 0) :=
    continuousOn_const.mul (continuousOn_halfLineConv_of_continuousOn_left continuousOn_const
      (locallyIntegrableOn_halfLineConv h.locIntegrable_right
        (locallyIntegrableOn_scalarResolvent η h.locIntegrable_right)))
  exact hcont.congr fun _ ht ↦ h.telegraphVariance_eq_two_mul_nu_conv hη hν ht

private lemma IsPCKernelPair.setIntegral_Ioo_pos_right {k ℓ : ℝ → ℝ}
    (h : IsPCKernelPair k ℓ) {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) :
    0 < ∫ t in Ioo a b, ℓ t := by
  rcases exists_nonneg_measurable_ae_eq_Ici h.locIntegrable_right h.ae_nonneg_right with
    ⟨ℓ_p, hℓ_m, hℓ_nn, hℓ_ae⟩
  have hsub_ab : Ioo a b ⊆ Ici 0 := fun _ hx ↦ ha.trans hx.1.le
  rw [integral_congr_ae (ae_restrict_of_ae_restrict_of_subset hsub_ab hℓ_ae.symm)]
  have hℓp_int : ∀ x ∈ Icc 0 b, IntegrableOn ℓ_p (Ioo x b) volume := fun x hx ↦
    ((locallyIntegrableOn_Ici_iff.mp h.locIntegrable_right b (hx.1.trans hx.2)).congr_fun_ae
      (ae_restrict_of_ae_restrict_of_subset Icc_subset_Ici_self hℓ_ae.symm)).mono_set
      fun _ hy ↦ ⟨hx.1.trans hy.1.le, hy.2.le⟩
  have hnn_int : 0 ≤ ∫ t in Ioo a b, ℓ_p t :=
    setIntegral_nonneg measurableSet_Ioo fun t _ ↦ hℓ_nn t
  rcases lt_or_eq_of_le hnn_int with hpos | h0
  · exact hpos
  · exfalso
    have hae_ab : ℓ_p =ᵐ[volume.restrict (Ioo a b)] 0 :=
      (setIntegral_eq_zero_iff_of_nonneg_ae (Eventually.of_forall fun _ ↦ hℓ_nn _)
        (hℓp_int a ⟨ha, hab.le⟩)).mp h0.symm
    let S : Set ℝ := {x ∈ Icc 0 b | ℓ_p =ᵐ[volume.restrict (Ioo x b)] 0}
    have haS : a ∈ S := ⟨⟨ha, hab.le⟩, hae_ab⟩
    let a₀ : ℝ := sInf S
    have hbdd : BddBelow S := ⟨0, fun _ hx ↦ hx.1.1⟩
    have ha₀_nn : 0 ≤ a₀ := le_csInf ⟨a, haS⟩ fun _ hx ↦ hx.1.1
    have ha₀_le : a₀ ≤ a := csInf_le hbdd haS
    have ha₀_lt : a₀ < b := ha₀_le.trans_lt hab
    have ha₀_ae : ℓ_p =ᵐ[volume.restrict (Ioo a₀ b)] 0 := by
      have hseq : ∀ n : ℕ, ∃ x ∈ S, x < a₀ + 1 / ((n : ℝ) + 1) := fun n ↦
        exists_lt_of_csInf_lt ⟨a, haS⟩ (lt_add_of_pos_right a₀ (by positivity))
      choose x hxS hxlt using hseq
      have hcov : {t : ℝ | t ∈ Ioo a₀ b ∧ ℓ_p t ≠ 0} ⊆
          ⋃ n : ℕ, {t : ℝ | t ∈ Ioo (x n) b ∧ ℓ_p t ≠ 0} := by
        intro t ⟨⟨ht1, ht2⟩, hne⟩
        obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.mpr ht1)
        refine mem_iUnion.mpr ⟨n, ⟨?_, ht2⟩, hne⟩
        linarith [hxlt n]
      have hnull : volume {t : ℝ | t ∈ Ioo a₀ b ∧ ℓ_p t ≠ 0} = 0 := by
        refine measure_mono_null hcov (measure_iUnion_null fun n ↦ ?_)
        have hxn := (hxS n).2
        rw [Filter.EventuallyEq, ae_iff, Measure.restrict_apply' measurableSet_Ioo] at hxn
        have hsub_n : {t : ℝ | t ∈ Ioo (x n) b ∧ ℓ_p t ≠ 0} ⊆ {a | ℓ_p a ≠ 0} ∩ Ioo (x n) b :=
          fun t ht ↦ ⟨ht.2, ht.1⟩
        exact measure_mono_null hsub_n hxn
      rw [Filter.EventuallyEq, ae_iff, Measure.restrict_apply' measurableSet_Ioo]
      have hsub_a₀ : {a : ℝ | ℓ_p a ≠ 0} ∩ Ioo a₀ b ⊆ {t : ℝ | t ∈ Ioo a₀ b ∧ ℓ_p t ≠ 0} :=
        fun t ht ↦ ⟨ht.2, ht.1⟩
      exact measure_mono_null hsub_a₀ hnull
    have ha₀_pos : 0 < a₀ := by
      refine lt_of_le_of_ne ha₀_nn (fun h0' ↦ ?_)
      have h0_eq : a₀ = 0 := h0'.symm
      rw [h0_eq] at ha₀_ae
      have hsub_0b : Ioo 0 b ⊆ Ici 0 := fun _ ht ↦ ht.1.le
      have hℓ_b : ℓ =ᵐ[volume.restrict (Icc 0 b)] 0 := by
        rw [← Measure.restrict_congr_set Ioo_ae_eq_Icc]
        exact EventuallyEq.trans (ae_restrict_of_ae_restrict_of_subset hsub_0b hℓ_ae.symm) ha₀_ae
      have hconv := h.conv_eq_one (ha₀_nn.trans_lt ha₀_lt)
      rw [halfLineConv_comm, halfLineConv_apply] at hconv
      have hzero : ∫ s in Icc 0 b, ℓ s * k (b - s) = 0 := by
        refine integral_eq_zero_of_ae ?_
        filter_upwards [hℓ_b] with s hs
        simp [hs]
      linarith
    have hδ_pos : ∀ δ : ℝ, 0 < δ → δ < a₀ → 0 < ∫ s in Ioo (a₀ - δ) a₀, ℓ_p s := by
      intro δ hδ hδ_lt
      have hsub_nn : 0 ≤ a₀ - δ := sub_nonneg.mpr hδ_lt.le
      have hnot_ae : ¬ (ℓ_p =ᵐ[volume.restrict (Ioo (a₀ - δ) b)] 0) :=
        fun h1 ↦ (by linarith [csInf_le hbdd ⟨⟨hsub_nn, by linarith⟩, h1⟩] : False)
      have hnot_sub : ¬ (ℓ_p =ᵐ[volume.restrict (Ioo (a₀ - δ) a₀)] 0) := by
        intro h1
        apply hnot_ae
        rw [Filter.EventuallyEq, ae_iff, Measure.restrict_apply' measurableSet_Ioo] at h1 ⊢
        rw [Filter.EventuallyEq, ae_iff, Measure.restrict_apply' measurableSet_Ioo] at ha₀_ae
        refine measure_mono_null (fun s (hs : s ∈ {s | ℓ_p s ≠ 0} ∩ Ioo (a₀ - δ) b) ↦ ?_)
          (measure_union_null h1 (measure_union_null (Real.volume_singleton (a := a₀)) ha₀_ae))
        rcases lt_trichotomy s a₀ with hlt | rfl | hgt
        · exact Or.inl ⟨hs.1, hs.2.1, hlt⟩
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr ⟨hs.1, hgt, hs.2.2⟩)
      have hnn' : 0 ≤ ∫ s in Ioo (a₀ - δ) a₀, ℓ_p s :=
        setIntegral_nonneg measurableSet_Ioo fun _ _ ↦ hℓ_nn _
      rcases lt_or_eq_of_le hnn' with hp | h0'
      · exact hp
      · exfalso
        exact hnot_sub ((setIntegral_eq_zero_iff_of_nonneg_ae
          (Eventually.of_forall fun _ ↦ hℓ_nn _)
          ((hℓp_int (a₀ - δ) ⟨hsub_nn, by linarith⟩).mono_set
            (Ioo_subset_Ioo_right ha₀_lt.le))).mp h0'.symm)
    let t₂ : ℝ := (a₀ + b) / 2
    have ht₂_gt : a₀ < t₂ := by dsimp only [t₂]; linarith
    have ht₂_lt : t₂ < b := by dsimp only [t₂]; linarith
    have hconv_Ioo (u : ℝ) (hu0 : 0 < u) (hau : a₀ ≤ u) (hub : u ≤ b) :
        1 = ∫ s in Ioo 0 a₀, ℓ_p s * k (u - s) := by
      have hc := h.conv_eq_one hu0
      rw [halfLineConv_comm, halfLineConv_congr_ae_Ici hℓ_ae.symm
        (Eventually.of_forall fun _ ↦ rfl) u, halfLineConv_apply] at hc
      have hint : IntegrableOn (fun s ↦ ℓ_p s * k (u - s)) (Ioc 0 u) :=
        IntegrableOn.congr_set_ae
          (not_not.mp fun hni ↦ zero_ne_one ((integral_undef hni).symm.trans hc))
          Ioc_ae_eq_Icc
      rw [← Measure.restrict_congr_set Ioc_ae_eq_Icc] at hc
      have hsplit : ∫ s in Ioc 0 u, ℓ_p s * k (u - s) =
          (∫ s in Ioc 0 a₀, ℓ_p s * k (u - s)) + ∫ s in Ioc a₀ u, ℓ_p s * k (u - s) := by
        rw [← Ioc_union_Ioc_eq_Ioc ha₀_pos.le hau]
        exact setIntegral_union (Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc
          (hint.mono_set (Ioc_subset_Ioc_right hau))
          (hint.mono_set (Ioc_subset_Ioc_left ha₀_pos.le))
      have htail : ∫ s in Ioc a₀ u, ℓ_p s * k (u - s) = 0 := by
        refine integral_eq_zero_of_ae ?_
        rw [← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
        filter_upwards [ae_restrict_of_ae_restrict_of_subset
          (Ioo_subset_Ioo_right hub) ha₀_ae] with s hs
        simp [hs]
      rw [← Measure.restrict_congr_set Ioo_ae_eq_Ioc] at hc
      rw [← Measure.restrict_congr_set (Ioo_ae_eq_Ioc (a := 0) (b := u)),
        ← Measure.restrict_congr_set (Ioo_ae_eq_Ioc (a := 0) (b := a₀))] at hsplit
      linarith
    have hk_const : ∀ t ∈ Ioo (0 : ℝ) (min (2 * a₀) ((b - a₀) / 2)),
        k t = k ((b - a₀) / 2) := by
      intro t ht
      let δ : ℝ := t / 2
      have hδ_pos' : 0 < δ := half_pos ht.1
      have hδ_a₀ : δ < a₀ := by dsimp only [δ]; linarith [ht.2.trans_le (min_le_left _ _)]
      have hδ_b : δ < (b - a₀) / 4 := by dsimp only [δ]; linarith [ht.2.trans_le (min_le_right _ _)]
      let t₁ : ℝ := a₀ + δ
      have ht₁_pos : 0 < t₁ := by positivity
      have ht₁_lt : t₁ < t₂ := by dsimp only [t₁, t₂]; linarith
      have hconv1 := hconv_Ioo t₁ ht₁_pos (by dsimp only [t₁]; linarith) (ht₁_lt.trans ht₂_lt).le
      have hconv2 := hconv_Ioo t₂ (ha₀_pos.trans ht₂_gt) ht₂_gt.le ht₂_lt.le
      have hint1 : IntegrableOn (fun s ↦ ℓ_p s * k (t₁ - s)) (Ioo 0 a₀) :=
        not_not.mp fun hni ↦ zero_ne_one ((integral_undef hni).symm.trans hconv1.symm)
      have hint2 : IntegrableOn (fun s ↦ ℓ_p s * k (t₂ - s)) (Ioo 0 a₀) :=
        not_not.mp fun hni ↦ zero_ne_one ((integral_undef hni).symm.trans hconv2.symm)
      have hdiff0 : ∫ s in Ioo 0 a₀, (ℓ_p s * k (t₁ - s) - ℓ_p s * k (t₂ - s)) = 0 := by
        rw [integral_sub hint1 hint2, ← hconv1, ← hconv2, sub_self]
      have hdiff_nn : 0 ≤ᵐ[volume.restrict (Ioo 0 a₀)]
          fun s ↦ ℓ_p s * k (t₁ - s) - ℓ_p s * k (t₂ - s) := by
        filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
        have hs1 : 0 < t₁ - s := by dsimp only [t₁]; linarith [hs.2]
        have hs2 : 0 < t₂ - s := by linarith [hs.2, ht₂_gt]
        have hanti := h.antitoneOn_left hs1 hs2 (by dsimp only [t₁]; linarith [ht₁_lt])
        dsimp only [Pi.zero_apply]
        linarith [mul_le_mul_of_nonneg_left hanti (hℓ_nn s)]
      have hae_sub : ∀ᵐ s ∂(volume.restrict (Ioo (a₀ - δ) a₀)),
          ℓ_p s * k (t₁ - s) - ℓ_p s * k (t₂ - s) = 0 :=
        ae_restrict_of_ae_restrict_of_subset (Ioo_subset_Ioo_left (sub_nonneg.mpr hδ_a₀.le))
          ((setIntegral_eq_zero_iff_of_nonneg_ae hdiff_nn (hint1.sub hint2)).mp hdiff0)
      have hnot_ℓ0 : ¬ (∀ᵐ s ∂(volume.restrict (Ioo (a₀ - δ) a₀)), ℓ_p s = 0) := fun h0' ↦ by
        linarith [integral_eq_zero_of_ae h0', hδ_pos δ hδ_pos' hδ_a₀]
      have hex : ∃ s ∈ Ioo (a₀ - δ) a₀,
          ℓ_p s ≠ 0 ∧ ℓ_p s * k (t₁ - s) - ℓ_p s * k (t₂ - s) = 0 := by
        by_contra hnone
        push Not at hnone
        apply hnot_ℓ0
        filter_upwards [ae_restrict_mem measurableSet_Ioo, hae_sub] with s hs heq
        by_contra hne
        exact hnone s hs hne heq
      rcases hex with ⟨s, hs, hℓne, heq⟩
      have hk_eq : k (t₁ - s) = k (t₂ - s) := mul_left_cancel₀ hℓne (by linarith)
      have ht1s_pos : 0 < t₁ - s := by dsimp only [t₁]; linarith [hs.2]
      have ht1s_le : t₁ - s ≤ t := by dsimp only [t₁, δ] at *; linarith [hs.1]
      have ht_mem : t ∈ Ioo (0 : ℝ) (min (2 * a₀) ((b - a₀) / 2)) := ht
      have ht_le_b : t ≤ (b - a₀) / 2 := (ht_mem.2.trans_le (min_le_right _ _)).le
      have hb_le_t2s : (b - a₀) / 2 ≤ t₂ - s := by dsimp only [t₂]; linarith [hs.2]
      have h1 := h.antitoneOn_left (by linarith : 0 < (b - a₀) / 2)
        (by linarith : 0 < t₂ - s) hb_le_t2s
      have h2 := h.antitoneOn_left ht_mem.1 (by linarith : 0 < (b - a₀) / 2) ht_le_b
      have h3 := h.antitoneOn_left ht1s_pos ht_mem.1 ht1s_le
      linarith
    let ε₀ : ℝ := min (2 * a₀) ((b - a₀) / 2)
    have hε₀ : 0 < ε₀ := lt_min (by positivity) (by linarith)
    let M : ℝ := k ((b - a₀) / 2)
    have heq_conv : ∀ t ∈ Ioo 0 ε₀, 1 = M * halfLineConv 1 ℓ t := fun t ht ↦ by
      have hc := h.conv_eq_one ht.1
      rw [halfLineConv_apply, ← Measure.restrict_congr_set Ioo_ae_eq_Icc] at hc
      have hcongr : ∫ s in Ioo 0 t, k s * ℓ (t - s) = ∫ s in Ioo 0 t, M * ℓ (t - s) :=
        setIntegral_congr_fun measurableSet_Ioo fun s hs ↦ by
          rw [hk_const s ⟨hs.1, hs.2.trans ht.2⟩]
      rw [hcongr, integral_const_mul, ← Measure.restrict_congr_set Ioo_ae_eq_Icc.symm] at hc
      have hc1 : ∫ s in Icc 0 t, ℓ (t - s) = halfLineConv 1 ℓ t := by
        rw [halfLineConv_comm, halfLineConv_apply]
        simp only [Pi.one_apply, mul_one]
        rw [← integral_indicator measurableSet_Icc, ← integral_indicator measurableSet_Icc,
          ← integral_sub_left_eq_self _ volume t]
        refine integral_congr_ae (Eventually.of_forall fun s ↦ ?_)
        dsimp only
        by_cases hs : s ∈ Icc 0 t
        · rw [indicator_of_mem hs,
            indicator_of_mem (mem_Icc.mpr ⟨sub_nonneg.mpr hs.2, sub_le_self t hs.1⟩),
            sub_sub_cancel]
        · have hnot : t - s ∉ Icc 0 t := fun h' ↦ hs ⟨by linarith [h'.2], by linarith [h'.1]⟩
          rw [indicator_of_notMem hs, indicator_of_notMem hnot]
      rw [hc1] at hc
      exact hc.symm
    have hlim_zero : Tendsto (fun t ↦ M * halfLineConv 1 ℓ t) (𝓝[>] 0) (𝓝 (M * 0)) := by
      have hcont := (continuousOn_halfLineConv_of_continuousOn_left (continuousOn_const (c := 1))
        h.locIntegrable_right 0 le_rfl).tendsto
      rw [halfLineConv_eq_zero_of_nonpos le_rfl] at hcont
      exact (hcont.mono_left (nhdsWithin_mono 0 Ioi_subset_Ici_self)).const_mul M
    rw [mul_zero] at hlim_zero
    have hlim_one : Tendsto (fun t ↦ M * halfLineConv 1 ℓ t) (𝓝[>] 0) (𝓝 1) :=
      tendsto_const_nhds.congr' (Filter.mem_of_superset (Ioo_mem_nhdsGT hε₀) heq_conv)
    exact one_ne_zero (tendsto_nhds_unique hlim_one hlim_zero)

private lemma IsPCKernelPair.setIntegral_Ioo_conv_pos {k ℓ : ℝ → ℝ}
    (h : IsPCKernelPair k ℓ) {η t₁ t₂ : ℝ} (hη : 0 ≤ η) (ht₁ : 0 ≤ t₁) (ht₁₂ : t₁ < t₂) :
    0 < ∫ u in Ioo t₁ t₂, halfLineConv ℓ (scalarResolvent η ℓ) u := by
  have hℓ := h.locIntegrable_right
  have hr := locallyIntegrableOn_scalarResolvent η hℓ
  rcases exists_nonneg_measurable_ae_eq_Ici hℓ h.ae_nonneg_right with
    ⟨ℓ_p, hℓ_m, hℓ_nn, hℓ_ae⟩
  rcases exists_nonneg_measurable_ae_eq_Ici hr (h.ae_nonneg_scalarResolvent hη) with
    ⟨r_p, hr_m, hr_nn, hr_ae⟩
  have hℓ_p_int : IntegrableOn ((Icc 0 t₂).indicator ℓ_p) (Ici 0) :=
    ((integrable_indicator_iff measurableSet_Icc).mpr
      ((locallyIntegrableOn_Ici_iff.mp hℓ t₂ (ht₁.trans ht₁₂.le)).congr_fun_ae
        (ae_restrict_of_ae_restrict_of_subset Icc_subset_Ici_self hℓ_ae.symm))).integrableOn
  have hr_p_int : IntegrableOn ((Icc 0 t₂).indicator r_p) (Ici 0) :=
    ((integrable_indicator_iff measurableSet_Icc).mpr
      ((locallyIntegrableOn_Ici_iff.mp hr t₂ (ht₁.trans ht₁₂.le)).congr_fun_ae
        (ae_restrict_of_ae_restrict_of_subset Icc_subset_Ici_self hr_ae.symm))).integrableOn
  let L_p : ℝ → ℝ≥0∞ := fun x ↦ ENNReal.ofReal (ℓ_p x)
  let R_p : ℝ → ℝ≥0∞ := fun x ↦ ENNReal.ofReal (r_p x)
  have hL_m : Measurable L_p := ENNReal.measurable_ofReal.comp hℓ_m
  have hR_m : Measurable R_p := ENNReal.measurable_ofReal.comp hr_m
  have hae_enn : ∀ᵐ u ∂(volume.restrict (Ioo t₁ t₂)),
      ENNReal.ofReal (halfLineConv ℓ (scalarResolvent η ℓ) u) = halfLineConvENN L_p R_p u := by
    have hsub_Ici : Ioo t₁ t₂ ⊆ Ici 0 := fun _ hu ↦ ht₁.trans hu.1.le
    filter_upwards [ae_restrict_mem measurableSet_Ioo,
      ae_restrict_of_ae_restrict_of_subset hsub_Ici
        (ae_integrableOn_Icc_mul_sub_of_signed (hℓ_m.indicator measurableSet_Icc)
          (hr_m.indicator measurableSet_Icc) hℓ_p_int hr_p_int)] with u hu hi
    have hconv_eq : halfLineConv ℓ (scalarResolvent η ℓ) u =
        halfLineConv ((Icc 0 t₂).indicator ℓ_p) ((Icc 0 t₂).indicator r_p) u := by
      rw [halfLineConv_indicator_Icc hu.2.le, halfLineConv_congr_ae_Ici hℓ_ae hr_ae u]
    have hnn_int : 0 ≤ᵐ[volume.restrict (Icc 0 u)] fun s ↦
        (Icc 0 t₂).indicator ℓ_p s * (Icc 0 t₂).indicator r_p (u - s) :=
      Eventually.of_forall fun s ↦ mul_nonneg
        (indicator_nonneg (fun _ _ ↦ hℓ_nn _) _)
        (indicator_nonneg (fun _ _ ↦ hr_nn _) _)
    rw [hconv_eq, halfLineConv_apply, ofReal_integral_eq_lintegral_ofReal hi hnn_int,
      halfLineConvENN_apply]
    refine setLIntegral_congr_fun measurableSet_Icc fun s hs ↦ ?_
    have hs_t₂ : s ∈ Icc 0 t₂ := ⟨hs.1, hs.2.trans hu.2.le⟩
    have hus_t₂ : u - s ∈ Icc 0 t₂ := ⟨sub_nonneg.mpr hs.2, (sub_le_self u hs.1).trans hu.2.le⟩
    simp only [L_p, R_p, indicator_of_mem hs_t₂, indicator_of_mem hus_t₂,
      ENNReal.ofReal_mul (hℓ_nn s)]
  let δ : ℝ := (t₂ - t₁) / 3
  have hδ : 0 < δ := by dsimp only [δ]; linarith
  have ht₁₂' : t₁ < t₂ - δ := by dsimp only [δ]; linarith
  let Φ : ℝ → ℝ → ℝ≥0∞ := fun s u ↦
    (Ioo 0 δ).indicator (fun s ↦ (Ioo t₁ (t₂ - δ)).indicator (fun v ↦ L_p s * R_p v) (u - s)) s
  have hΦ_m : Measurable (Function.uncurry Φ) := by
    have h1 : Measurable fun p : ℝ × ℝ ↦ L_p p.1 * R_p (p.2 - p.1) :=
      (hL_m.comp measurable_fst).mul (hR_m.comp (measurable_snd.sub measurable_fst))
    have h2 : Measurable fun p : ℝ × ℝ ↦
        (Ioo t₁ (t₂ - δ)).indicator (fun v ↦ L_p p.1 * R_p v) (p.2 - p.1) := by
      have heq : (fun p : ℝ × ℝ ↦
          (Ioo t₁ (t₂ - δ)).indicator (fun v ↦ L_p p.1 * R_p v) (p.2 - p.1)) =
          ((fun p : ℝ × ℝ ↦ p.2 - p.1) ⁻¹' Ioo t₁ (t₂ - δ)).indicator
            (fun p : ℝ × ℝ ↦ L_p p.1 * R_p (p.2 - p.1)) := by
        ext ⟨s, u⟩; by_cases hmem : u - s ∈ Ioo t₁ (t₂ - δ) <;> simp [hmem]
      rw [heq]
      exact h1.indicator (measurableSet_Ioo.preimage (measurable_snd.sub measurable_fst))
    have heq : Function.uncurry Φ =
        ((fun p : ℝ × ℝ ↦ p.1) ⁻¹' Ioo 0 δ).indicator
          (fun p : ℝ × ℝ ↦ (Ioo t₁ (t₂ - δ)).indicator (fun v ↦ L_p p.1 * R_p v) (p.2 - p.1)) := by
      ext ⟨s, u⟩; dsimp only [Φ, Function.uncurry]
      by_cases hmem : s ∈ Ioo 0 δ <;> simp [hmem]
    rw [heq]
    exact h2.indicator (measurableSet_Ioo.preimage measurable_fst)
  have hle_ton : (∫⁻ s in Ioo 0 δ, L_p s) * (∫⁻ v in Ioo t₁ (t₂ - δ), R_p v) ≤
      ∫⁻ u in Ioo t₁ t₂, halfLineConvENN L_p R_p u := by
    have hprod : (∫⁻ s in Ioo 0 δ, L_p s) * (∫⁻ v in Ioo t₁ (t₂ - δ), R_p v) =
        ∫⁻ s, ∫⁻ u, Φ s u := by
      rw [← lintegral_indicator measurableSet_Ioo,
        ← lintegral_mul_const _ (hL_m.indicator measurableSet_Ioo)]
      refine lintegral_congr fun s ↦ ?_
      by_cases hs : s ∈ Ioo 0 δ
      · rw [indicator_of_mem hs, ← lintegral_indicator measurableSet_Ioo,
          ← lintegral_const_mul _ (hR_m.indicator measurableSet_Ioo)]
        conv_rhs => rw [← lintegral_add_left_eq_self _ s]
        refine lintegral_congr fun v ↦ ?_
        have hsub : s + v - s = v := by ring
        dsimp only [Φ]
        rw [indicator_of_mem hs, hsub]
        by_cases hv : v ∈ Ioo t₁ (t₂ - δ)
        · rw [indicator_of_mem hv, indicator_of_mem hv]
        · rw [indicator_of_notMem hv, indicator_of_notMem hv, mul_zero]
      · rw [indicator_of_notMem hs, zero_mul]
        symm
        exact (lintegral_congr fun u ↦ by
          dsimp only [Φ]; rw [indicator_of_notMem hs]).trans lintegral_zero
    have hswap : ∫⁻ s, ∫⁻ u, Φ s u = ∫⁻ u, ∫⁻ s, Φ s u :=
      lintegral_lintegral_swap hΦ_m.aemeasurable
    have hle_u : ∫⁻ u, ∫⁻ s, Φ s u ≤ ∫⁻ u in Ioo t₁ t₂, halfLineConvENN L_p R_p u := by
      rw [← lintegral_indicator measurableSet_Ioo]
      refine lintegral_mono fun u ↦ ?_
      by_cases hu : u ∈ Ioo t₁ t₂
      · rw [indicator_of_mem hu, halfLineConvENN_apply, ← lintegral_indicator measurableSet_Icc]
        refine lintegral_mono fun s ↦ ?_
        by_cases hs : s ∈ Ioo 0 δ
        · by_cases hus : u - s ∈ Ioo t₁ (t₂ - δ)
          · have hsu : s ∈ Icc 0 u := ⟨hs.1.le, by linarith [hus.1]⟩
            simp [Φ, indicator_of_mem hs, indicator_of_mem hus, indicator_of_mem hsu]
          · simp [Φ, indicator_of_mem hs, indicator_of_notMem hus]
        · simp [Φ, indicator_of_notMem hs]
      · rw [indicator_of_notMem hu]
        refine le_of_eq ((lintegral_congr fun s ↦ ?_).trans lintegral_zero)
        by_cases hs : s ∈ Ioo 0 δ
        · by_cases hus : u - s ∈ Ioo t₁ (t₂ - δ)
          · exfalso; exact hu ⟨by linarith [hs.1, hus.1], by linarith [hs.2, hus.2]⟩
          · simp [Φ, indicator_of_mem hs, indicator_of_notMem hus]
        · simp [Φ, indicator_of_notMem hs]
    exact (hprod.trans hswap).trans_le hle_u
  have hint_L : IntegrableOn ℓ_p (Ioo 0 δ) :=
    ((locallyIntegrableOn_Ici_iff.mp hℓ δ hδ.le).congr_fun_ae
      (ae_restrict_of_ae_restrict_of_subset Icc_subset_Ici_self hℓ_ae.symm)).mono_set
      Ioo_subset_Icc_self
  have hint_R : IntegrableOn r_p (Ioo t₁ (t₂ - δ)) :=
    ((locallyIntegrableOn_Ici_iff.mp hr (t₂ - δ) (ht₁.trans ht₁₂'.le)).congr_fun_ae
      (ae_restrict_of_ae_restrict_of_subset Icc_subset_Ici_self hr_ae.symm)).mono_set
      fun _ hy ↦ ⟨ht₁.trans hy.1.le, hy.2.le⟩
  have hint_g : IntegrableOn (halfLineConv ℓ (scalarResolvent η ℓ)) (Ioo t₁ t₂) :=
    (locallyIntegrableOn_Ici_iff.mp (locallyIntegrableOn_halfLineConv hℓ hr) t₂
      (ht₁.trans ht₁₂.le)).mono_set fun _ hy ↦ ⟨ht₁.trans hy.1.le, hy.2.le⟩
  have hg_nn : 0 ≤ᵐ[volume.restrict (Ioo t₁ t₂)] halfLineConv ℓ (scalarResolvent η ℓ) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with u _
    rw [← halfLineConv_congr_ae_Ici hℓ_ae hr_ae u]
    exact halfLineConv_nonneg (fun _ _ ↦ hℓ_nn _) (fun _ _ ↦ hr_nn _) u
  have h1_pos : 0 < ∫ s in Ioo 0 δ, ℓ_p s := by
    have hsub : Ioo 0 δ ⊆ Ici 0 := fun _ (hs : _ ∈ Ioo 0 δ) ↦ hs.1.le
    rw [integral_congr_ae (ae_restrict_of_ae_restrict_of_subset hsub hℓ_ae)]
    exact h.setIntegral_Ioo_pos_right le_rfl hδ
  have h2_pos : 0 < ∫ v in Ioo t₁ (t₂ - δ), r_p v := by
    have hsub : Ioo t₁ (t₂ - δ) ⊆ Ici 0 := fun _ (hv : _ ∈ Ioo t₁ (t₂ - δ)) ↦ ht₁.trans hv.1.le
    rw [integral_congr_ae (ae_restrict_of_ae_restrict_of_subset hsub hr_ae)]
    exact (h.add_const_scalarResolvent hη).setIntegral_Ioo_pos_right ht₁ ht₁₂'
  have henn_L : ∫⁻ s in Ioo 0 δ, L_p s = ENNReal.ofReal (∫ s in Ioo 0 δ, ℓ_p s) :=
    (ofReal_integral_eq_lintegral_ofReal hint_L (Eventually.of_forall fun _ ↦ hℓ_nn _)).symm
  have henn_R : ∫⁻ v in Ioo t₁ (t₂ - δ), R_p v =
      ENNReal.ofReal (∫ v in Ioo t₁ (t₂ - δ), r_p v) :=
    (ofReal_integral_eq_lintegral_ofReal hint_R (Eventually.of_forall fun _ ↦ hr_nn _)).symm
  have henn_g : ∫⁻ u in Ioo t₁ t₂, halfLineConvENN L_p R_p u =
      ENNReal.ofReal (∫ u in Ioo t₁ t₂, halfLineConv ℓ (scalarResolvent η ℓ) u) := by
    rw [← lintegral_congr_ae hae_enn, ← ofReal_integral_eq_lintegral_ofReal hint_g hg_nn]
  rw [henn_L, henn_R, henn_g, ← ENNReal.ofReal_mul h1_pos.le] at hle_ton
  exact lt_of_lt_of_le (mul_pos h1_pos h2_pos)
    ((ENNReal.ofReal_le_ofReal_iff (setIntegral_nonneg measurableSet_Ioo fun u _ ↦ by
      rw [← halfLineConv_congr_ae_Ici hℓ_ae hr_ae u]
      exact halfLineConv_nonneg (fun _ _ ↦ hℓ_nn _) (fun _ _ ↦ hr_nn _) u)).mp hle_ton)

/-- Strict monotonicity of `telegraphVariance η ν ℓ` on $[0, \infty)$ when $\eta, \nu > 0$. -/
theorem IsPCKernelPair.strictMonoOn_telegraphVariance {k ℓ : ℝ → ℝ}
    (h : IsPCKernelPair k ℓ) {η ν : ℝ} (hη : 0 < η) (hν : 0 < ν) :
    StrictMonoOn (telegraphVariance η ν ℓ) (Ici 0) := by
  intro t₁ ht₁ t₂ ht₂ ht₁₂
  rw [h.telegraphVariance_eq_two_mul_nu_conv hη hν.le ht₁,
    h.telegraphVariance_eq_two_mul_nu_conv hη hν.le ht₂]
  refine mul_lt_mul_of_pos_left ?_ (by positivity)
  let g := halfLineConv ℓ (scalarResolvent η ℓ)
  have hg_loc := locallyIntegrableOn_halfLineConv h.locIntegrable_right
    (locallyIntegrableOn_scalarResolvent η h.locIntegrable_right)
  have hconv_eq : ∀ t ≥ (0 : ℝ), halfLineConv 1 g t = ∫ u in Ioc 0 t, g u := fun t _ ↦ by
    rw [halfLineConv_comm, halfLineConv_apply, ← Measure.restrict_congr_set Ioc_ae_eq_Icc]
    simp only [Pi.one_apply, mul_one]
  rw [hconv_eq t₁ ht₁, hconv_eq t₂ ht₂]
  have hint2 : IntegrableOn g (Ioc 0 t₂) :=
    (locallyIntegrableOn_Ici_iff.mp hg_loc t₂ ht₂).mono_set Ioc_subset_Icc_self
  have hsplit : ∫ u in Ioc 0 t₂, g u = (∫ u in Ioc 0 t₁, g u) + ∫ u in Ioc t₁ t₂, g u := by
    rw [← Ioc_union_Ioc_eq_Ioc ht₁ ht₁₂.le]
    exact setIntegral_union (Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc
      (hint2.mono_set (Ioc_subset_Ioc_right ht₁₂.le))
      (hint2.mono_set (Ioc_subset_Ioc_left ht₁))
  have hpos_int := h.setIntegral_Ioo_conv_pos hη.le ht₁ ht₁₂
  rw [Measure.restrict_congr_set Ioo_ae_eq_Ioc] at hpos_int
  rw [hsplit]
  exact lt_add_of_pos_right _ hpos_int

/-- Monotonicity of `telegraphVariance η ν ℓ` on $[0, \infty)$ for $\eta > 0$ and $\nu \ge 0$. -/
theorem IsPCKernelPair.monotoneOn_telegraphVariance {k ℓ : ℝ → ℝ}
    (h : IsPCKernelPair k ℓ) {η ν : ℝ} (hη : 0 < η) (hν : 0 ≤ ν) :
    MonotoneOn (telegraphVariance η ν ℓ) (Ici 0) := by
  rcases eq_or_lt_of_le hν with rfl | hν_pos
  · intro t₁ ht₁ t₂ ht₂ _
    rw [h.telegraphVariance_eq_two_mul_nu_conv hη le_rfl ht₁,
      h.telegraphVariance_eq_two_mul_nu_conv hη le_rfl ht₂]
    simp
  · exact (h.strictMonoOn_telegraphVariance hη hν_pos).monotoneOn

/-- Monotonicity of `telegraphVariance η ν ℓ` on $(0, \infty)$ for $\eta > 0$ and $\nu \ge 0$. -/
theorem IsPCKernelPair.monotoneOn_Ioi_telegraphVariance {k ℓ : ℝ → ℝ}
    (h : IsPCKernelPair k ℓ) {η ν : ℝ} (hη : 0 < η) (hν : 0 ≤ ν) :
    MonotoneOn (telegraphVariance η ν ℓ) (Ioi 0) :=
  (h.monotoneOn_telegraphVariance hη hν).mono Ioi_subset_Ici_self

/-- Strict positivity $\mathrm{Var}[X(t)] > 0$ for all $t > 0$ when $\eta, \nu > 0$. -/
theorem IsPCKernelPair.telegraphVariance_pos {k ℓ : ℝ → ℝ}
    (h : IsPCKernelPair k ℓ) {η ν t : ℝ} (hη : 0 < η) (hν : 0 < ν) (ht : 0 < t) :
    0 < telegraphVariance η ν ℓ t := by
  rw [← telegraphVariance_eq_zero_of_nonpos hη.le ν ℓ le_rfl]
  exact h.strictMonoOn_telegraphVariance hη hν le_rfl ht.le ht

/-- Exponentially damped $L^1(0, \infty)$ integrability of `telegraphVariance η ν ℓ` for
$\eta > 0$, $\nu \ge 0$, and $s > 0$. -/
theorem IsPCKernelPair.integrableOn_exp_mul_telegraphVariance {k ℓ : ℝ → ℝ}
    (h : IsPCKernelPair k ℓ) {η ν s : ℝ} (hη : 0 < η) (hν : 0 ≤ ν) (hs : 0 < s) :
    IntegrableOn (fun t ↦ Real.exp (-s * t) * telegraphVariance η ν ℓ t) (Ioi 0) volume := by
  have hint_conv : IntegrableOn
      (fun t ↦ Real.exp (-s * t) *
        halfLineConv 1 (halfLineConv ℓ (scalarResolvent η ℓ)) t) (Ioi 0) volume :=
    integrableOn_exp_neg_mul_halfLineConv (integrableOn_exp_neg_mul_one hs)
      (integrableOn_exp_neg_mul_halfLineConv (h.integrableOn_exp_mul_right hs)
        (h.integrableOn_exp_mul_scalarResolvent hη.le hs))
  refine IntegrableOn.congr_fun (hint_conv.const_mul (2 * ν)) (fun t (ht : 0 < t) ↦ ?_)
    measurableSet_Ioi
  rw [h.telegraphVariance_eq_two_mul_nu_conv hη hν ht.le]
  ring

/-- Exact Laplace transform of the non-local telegraph variance:
$\widehat{\mathrm{Var}[X(\cdot)]}(s) = \frac{2\nu}{s}
\frac{\widehat{\ell}(s)^2}{1 + \eta \widehat{\ell}(s)}$ for $s > 0$. -/
theorem IsPCKernelPair.realLaplaceTransform_telegraphVariance {k ℓ : ℝ → ℝ}
    (h : IsPCKernelPair k ℓ) {η ν s : ℝ} (hη : 0 < η) (hν : 0 ≤ ν) (hs : 0 < s) :
    realLaplaceTransform (telegraphVariance η ν ℓ) s =
      (2 * ν / s) * (realLaplaceTransform ℓ s ^ 2 / (1 + η * realLaplaceTransform ℓ s)) := by
  have hcongr : realLaplaceTransform (telegraphVariance η ν ℓ) s =
      2 * ν * realLaplaceTransform (halfLineConv 1 (halfLineConv ℓ (scalarResolvent η ℓ))) s := by
    rw [realLaplaceTransform_def, realLaplaceTransform_def, ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun t (ht : 0 < t) ↦ ?_
    rw [h.telegraphVariance_eq_two_mul_nu_conv hη hν ht.le]
    ring
  rw [hcongr,
    realLaplaceTransform_halfLineConv (integrableOn_exp_neg_mul_one hs)
      (integrableOn_exp_neg_mul_halfLineConv (h.integrableOn_exp_mul_right hs)
        (h.integrableOn_exp_mul_scalarResolvent hη.le hs)),
    realLaplaceTransform_halfLineConv (h.integrableOn_exp_mul_right hs)
      (h.integrableOn_exp_mul_scalarResolvent hη.le hs),
    realLaplaceTransform_one hs, h.realLaplaceTransform_scalarResolvent hη.le hs]
  ring

/-! ### 4. Non-Local Telegraph Fourier-Mode PDE -/

private lemma exp_subordinator_bind_eq {k ℓ : ℝ → ℝ} (h : IsPCKernelPair k ℓ)
    {s : ℝ} (hs : 0 < s) :
    (TauCeti.Probability.nnrealExpMeasure s).bind (fun t : ℝ≥0 ↦ pcSubordinatorLaw ℓ (t : ℝ)) =
      TauCeti.Probability.nnrealExpMeasure (realLaplaceTransform ℓ s)⁻¹ := by
  let r : ℝ := (realLaplaceTransform ℓ s)⁻¹
  have hr : 0 < r := inv_pos.mpr (h.realLaplaceTransform_right_pos hs)
  have hsub_m : Measurable (fun t : ℝ≥0 ↦ pcSubordinatorLaw ℓ (t : ℝ)) :=
    h.measurable_pcSubordinatorLaw.comp NNReal.continuous_coe.measurable
  have hprob_s := TauCeti.Probability.isProbabilityMeasure_nnrealExpMeasure hs
  have hprob₁ : IsProbabilityMeasure
      ((TauCeti.Probability.nnrealExpMeasure s).bind (fun t : ℝ≥0 ↦ pcSubordinatorLaw ℓ (t : ℝ))) :=
    isProbabilityMeasure_bind hsub_m.aemeasurable
      (Eventually.of_forall fun t ↦ h.isProbabilityMeasure_pcSubordinatorLaw (t : ℝ))
  have hprob₂ : IsProbabilityMeasure (TauCeti.Probability.nnrealExpMeasure r) :=
    TauCeti.Probability.isProbabilityMeasure_nnrealExpMeasure hr
  refine TauCeti.Measure.ext_of_forall_laplaceTransform_natCast_eq fun n ↦ ?_
  rw [TauCeti.laplaceTransform_apply]
  have hint_exp : Integrable (fun τ : ℝ≥0 ↦ Real.exp (-((n : ℝ) * (τ : ℝ))))
      ((TauCeti.Probability.nnrealExpMeasure s).bind
        (fun t : ℝ≥0 ↦ pcSubordinatorLaw ℓ (t : ℝ))) := by
    simpa only [neg_mul] using integrable_exp_neg_mul_nnreal
      (μ := (TauCeti.Probability.nnrealExpMeasure s).bind
        (fun t : ℝ≥0 ↦ pcSubordinatorLaw ℓ (t : ℝ))) (Nat.cast_nonneg n)
  rw [Measure.integral_bind hsub_m.aemeasurable hint_exp]
  have hin_eq : (fun t : ℝ≥0 ↦
      ∫ τ : ℝ≥0, Real.exp (-((n : ℝ) * (τ : ℝ))) ∂(pcSubordinatorLaw ℓ (t : ℝ))) =
      fun t : ℝ≥0 ↦ pcSubordinatorLaplace ℓ (t : ℝ) (n : ℝ) := by
    ext t
    simp_rw [← neg_mul]
    exact h.integral_exp_neg_mul_pcSubordinatorLaw t.coe_nonneg (Nat.cast_nonneg n)
  rw [hin_eq]
  have hcont_lap : Continuous (fun t : ℝ≥0 ↦ pcSubordinatorLaplace ℓ (t : ℝ) (n : ℝ)) :=
    (h.continuousOn_pcSubordinatorLaplace_t (n : ℝ)).comp_continuous NNReal.continuous_coe
      fun t ↦ t.coe_nonneg
  rw [TauCeti.Probability.nnrealExpMeasure_def,
    integral_map measurable_real_toNNReal.aemeasurable hcont_lap.aestronglyMeasurable]
  have hae_pos :
      (fun t : ℝ ↦ pcSubordinatorLaplace ℓ (t.toNNReal : ℝ) (n : ℝ)) =ᵐ[expMeasure s]
      fun t : ℝ ↦ pcSubordinatorLaplace ℓ t (n : ℝ) := by
    filter_upwards [TauCeti.Probability.ae_pos_expMeasure s] with t ht
    rw [Real.coe_toNNReal t ht.le]
  rw [integral_congr_ae hae_pos, TauCeti.Probability.integral_expMeasure_eq_integral_Ioi hs]
  simp only [smul_eq_mul]
  have hpull : ∫ t in Ioi (0 : ℝ), s * Real.exp (-(s * t)) * pcSubordinatorLaplace ℓ t (n : ℝ) =
      s * realLaplaceTransform (fun t ↦ pcSubordinatorLaplace ℓ t (n : ℝ)) s := by
    rw [realLaplaceTransform_def, ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
    rw [neg_mul]; ring
  rw [hpull, h.realLaplaceTransform_pcSubordinatorLaplace (Nat.cast_nonneg n) hs,
    TauCeti.laplaceTransform_nnrealExpMeasure hr (by linarith : -r < (n : ℝ))]
  have hℓ_pos := h.realLaplaceTransform_right_pos hs
  have hℓ_nn : 0 ≤ realLaplaceTransform ℓ s := hℓ_pos.le
  have hℓ_ne : realLaplaceTransform ℓ s ≠ 0 := hℓ_pos.ne'
  have hden1 : 1 + (n : ℝ) * realLaplaceTransform ℓ s ≠ 0 := by positivity
  have hden2 : r + (n : ℝ) ≠ 0 := by positivity
  dsimp only [r]
  field_simp [hs.ne', hℓ_ne, hden1, hden2]

private lemma integral_exp_I_mul_of_map_neg {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hneg : μ.map Neg.neg = μ) (ξ : ℝ) :
    ∫ z : ℝ, Complex.exp (Complex.I * (ξ : ℂ) * (z : ℂ)) ∂μ =
      ((∫ z : ℝ, Real.cos (ξ * z) ∂μ : ℝ) : ℂ) := by
  have hc : Continuous fun z : ℝ ↦ Complex.exp (Complex.I * (ξ : ℂ) * (z : ℂ)) := by fun_prop
  have hint : Integrable (fun z : ℝ ↦ Complex.exp (Complex.I * (ξ : ℂ) * (z : ℂ))) μ := by
    refine Integrable.of_bound hc.aestronglyMeasurable 1 (Eventually.of_forall fun z ↦ ?_)
    rw [show Complex.I * (ξ : ℂ) * (z : ℂ) = ((ξ * z : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I]
  have hconj : starRingEnd ℂ (∫ z : ℝ, Complex.exp (Complex.I * (ξ : ℂ) * (z : ℂ)) ∂μ) =
      ∫ z : ℝ, Complex.exp (Complex.I * (ξ : ℂ) * (z : ℂ)) ∂μ := by
    rw [← integral_conj]
    have hpt : (fun z : ℝ ↦ starRingEnd ℂ (Complex.exp (Complex.I * (ξ : ℂ) * (z : ℂ)))) =
        fun z : ℝ ↦ Complex.exp (Complex.I * (ξ : ℂ) * ((-z : ℝ) : ℂ)) := by
      ext z
      rw [← Complex.exp_conj]
      congr 1
      simp only [map_mul, Complex.conj_I, Complex.conj_ofReal, Complex.ofReal_neg]
      ring
    rw [hpt, ← integral_map (f := fun z : ℝ ↦ Complex.exp (Complex.I * (ξ : ℂ) * (z : ℂ)))
      measurable_neg.aemeasurable hc.aestronglyMeasurable, hneg]
  refine Complex.ext ?_ (by simpa using Complex.conj_eq_iff_im.mp hconj)
  rw [Complex.ofReal_re]
  change Complex.reCLM (∫ z : ℝ, Complex.exp (Complex.I * (ξ : ℂ) * (z : ℂ)) ∂μ) = _
  rw [← Complex.reCLM.integral_comp_comm hint]
  refine integral_congr_ae (Eventually.of_forall fun z ↦ ?_)
  dsimp only
  rw [Complex.reCLM_apply,
    show Complex.I * (ξ : ℂ) * (z : ℂ) = ((ξ * z : ℝ) : ℂ) * Complex.I by push_cast; ring,
    Complex.exp_ofReal_mul_I_re]

private lemma eq_of_laplace_eq_of_continuousOn_neg_mul {f g : ℝ → ℝ} {s₀ : ℝ}
    (hf_cont : ContinuousOn f (Ioi 0)) (hg_cont : ContinuousOn g (Ioi 0))
    (hf_int : IntegrableOn (fun t ↦ Real.exp (-s₀ * t) * f t) (Ioi 0) volume)
    (hg_int : IntegrableOn (fun t ↦ Real.exp (-s₀ * t) * g t) (Ioi 0) volume)
    (hlap : ∀ s ≥ s₀, realLaplaceTransform f s = realLaplaceTransform g s) :
    EqOn f g (Ioi 0) := by
  refine eq_of_laplace_eq_of_continuousOn hf_cont hg_cont
    (hf_int.congr_fun (fun _ _ ↦ by dsimp only; rw [← neg_mul]) measurableSet_Ioi)
    (hg_int.congr_fun (fun _ _ ↦ by dsimp only; rw [← neg_mul]) measurableSet_Ioi)
    fun s hs ↦ ?_
  have hL (h : ℝ → ℝ) : ∫ t in Ioi 0, Real.exp (-(s * t)) * h t = realLaplaceTransform h s := by
    rw [realLaplaceTransform_def]
    exact setIntegral_congr_fun measurableSet_Ioi fun _ _ ↦ by rw [neg_mul]
  rw [hL f, hL g, hlap s hs]

private lemma hasDerivAt_halfLineConv_one {g f : ℝ → ℝ}
    (hf_cont : ContinuousOn f (Ici 0)) (hf0 : f 0 = 0)
    (hg_nonpos : ∀ t ≤ (0 : ℝ), g t = 0)
    (hg_pos : ∀ t > (0 : ℝ), g t = halfLineConv 1 f t) :
    ∀ t : ℝ, HasDerivAt g (if 0 ≤ t then f t else 0) t := by
  let f_ext : ℝ → ℝ := fun t ↦ if 0 ≤ t then f t else 0
  have hf_ext_cont : Continuous f_ext :=
    continuous_if_le continuous_const continuous_id hf_cont continuousOn_const
      fun t ht ↦ by rw [← ht, hf0]
  have hg_eq : ∀ t : ℝ, g t = ∫ s in (0 : ℝ)..t, f_ext s := fun t ↦ by
    rcases le_or_gt t 0 with ht | ht
    · rw [hg_nonpos t ht, intervalIntegral.integral_of_ge ht]
      symm
      rw [neg_eq_zero]
      refine integral_eq_zero_of_ae ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
      rcases eq_or_lt_of_le hs.2 with rfl | hlt
      · simp [f_ext, hf0]
      · exact ite_eq_right (not_le.mpr hlt)
    · rw [hg_pos t ht, halfLineConv_comm, halfLineConv_eq_intervalIntegral _ _ ht.le]
      simp only [Pi.one_apply, mul_one]
      refine intervalIntegral.integral_congr fun s hs ↦ ?_
      rw [uIcc_of_le ht.le] at hs
      exact (ite_eq_left hs.1).symm
  intro t
  have hftc := intervalIntegral.integral_hasStrictDerivAt_right
    (hf_ext_cont.intervalIntegrable 0 t) (hf_ext_cont.stronglyMeasurableAtFilter _ _)
    hf_ext_cont.continuousAt
  have heq : (fun x ↦ ∫ s in (0 : ℝ)..x, f_ext s) = g := funext fun x ↦ (hg_eq x).symm
  rw [heq] at hftc
  exact hftc.hasDerivAt

/-- Verification that $(t, \xi) \mapsto \mathrm{charFun}(\mathrm{telegraphFundamentalLaw}\;
\eta\;\nu\;\ell\;t)\;\xi$ solves the non-local in time telegraph Fourier-mode PDE
`IsTelegraphFundamentalCharFun η ν k`. -/
theorem IsPCKernelPair.isTelegraphFundamentalCharFun_telegraphFundamentalLaw {k ℓ : ℝ → ℝ}
    (h : IsPCKernelPair k ℓ) {η ν : ℝ} (hη : 0 < η) (hν : 0 ≤ ν) :
    IsTelegraphFundamentalCharFun η ν k
      (fun t ξ ↦ charFun (telegraphFundamentalLaw η ν ℓ t) ξ) := by
  rw [isTelegraphFundamentalCharFun_def]
  intro ξ
  let φ : ℝ → ℂ := fun t ↦ charFun (telegraphFundamentalLaw η ν ℓ t) ξ
  let u : ℝ → ℝ := fun t ↦ ∫ z : ℝ, Real.cos (ξ * z) ∂(telegraphFundamentalLaw η ν ℓ t)
  have hu_prob : ∀ t : ℝ, IsProbabilityMeasure (telegraphFundamentalLaw η ν ℓ t) :=
    fun t ↦ h.isProbabilityMeasure_telegraphFundamentalLaw hη.le ν t
  have hφ_eq : ∀ t : ℝ, φ t = (u t : ℂ) := fun t ↦ by
    have _ := hu_prob t
    have hcf : φ t = ∫ z : ℝ, Complex.exp (Complex.I * (ξ : ℂ) * (z : ℂ))
        ∂(telegraphFundamentalLaw η ν ℓ t) := by
      dsimp only [φ]
      rw [charFun_apply_real]
      refine integral_congr_ae (Eventually.of_forall fun z ↦ ?_)
      ring_nf
    rw [hcf, integral_exp_I_mul_of_map_neg (h.telegraphFundamentalLaw_map_neg η ν t)]
  have hu_bdd : ∀ t : ℝ, |u t| ≤ 1 := fun t ↦ by
    have _ := hu_prob t
    have hle : ‖φ t‖ ≤ 1 := norm_charFun_le_one ξ
    rwa [hφ_eq t, Complex.norm_real, Real.norm_eq_abs] at hle
  have hu_zero : u 0 = 1 := by
    have h0 : φ 0 = 1 := by
      dsimp only [φ]
      rw [telegraphFundamentalLaw_def, pcSubordinatorLaw_of_nonpos ℓ le_rfl,
        Measure.dirac_bind (measurable_kacTelegraphLaw η ν), kacTelegraphLaw_def]
      have hfn : (fun x : ℝ ↦ Real.sqrt ν * ((0 : ℝ≥0) : ℝ) * x) = fun _ ↦ (0 : ℝ) := by
        ext x; simp
      have _ := isProbabilityMeasure_kacUnitLaw (by positivity : 0 ≤ η * ((0 : ℝ≥0) : ℝ) / 2)
      rw [hfn, Measure.map_const, measure_univ, one_smul, charFun_dirac]
      simp
    exact Complex.ofReal_inj.mp ((hφ_eq 0).symm.trans h0)
  let G_kac : ℝ≥0 → ℝ := fun τ ↦ ∫ z : ℝ, Real.cos (ξ * z) ∂(kacTelegraphLaw η ν τ)
  have hG_kac_eq : ∀ τ : ℝ≥0,
      ∫ z : ℝ, Complex.exp (Complex.I * (ξ : ℂ) * (z : ℂ)) ∂(kacTelegraphLaw η ν τ) =
        (G_kac τ : ℂ) := fun τ ↦ by
    have _ := isProbabilityMeasure_kacTelegraphLaw hη.le ν τ
    exact integral_exp_I_mul_of_map_neg (kacTelegraphLaw_map_neg η ν τ) ξ
  have hG_kac_cont : Continuous G_kac := by
    have heq : G_kac = fun τ : ℝ≥0 ↦
        (∫ z : ℝ, Complex.exp (Complex.I * (ξ : ℂ) * (z : ℂ)) ∂(kacTelegraphLaw η ν τ)).re := by
      ext τ; rw [hG_kac_eq τ, Complex.ofReal_re]
    rw [heq]
    exact Complex.continuous_re.comp (continuous_kacCharFun hη.le ν ξ)
  have hG_kac_bdd : ∀ τ : ℝ≥0, ‖G_kac τ‖ ≤ 1 := fun τ ↦ by
    have h1 := norm_kacCharFun_le_one hη.le ν ξ τ
    rwa [hG_kac_eq τ, Complex.norm_real] at h1
  have hu_bind : ∀ t : ℝ, u t = ∫ τ : ℝ≥0, G_kac τ ∂(pcSubordinatorLaw ℓ t) := fun t ↦ by
    have _ := hu_prob t
    have hint_cos : Integrable (fun z : ℝ ↦ Real.cos (ξ * z))
        (telegraphFundamentalLaw η ν ℓ t) :=
      Integrable.of_bound (Continuous.aestronglyMeasurable (by fun_prop)) 1
        (Eventually.of_forall fun z ↦ by rw [Real.norm_eq_abs]; exact Real.abs_cos_le_one _)
    rw [telegraphFundamentalLaw_def] at hint_cos
    dsimp only [u]
    rw [telegraphFundamentalLaw_def,
      Measure.integral_bind (measurable_kacTelegraphLaw η ν).aemeasurable hint_cos]
  have hu_cont : ContinuousOn u (Ici 0) := by
    rw [show u = fun t : ℝ ↦ ∫ τ : ℝ≥0, G_kac τ ∂(pcSubordinatorLaw ℓ t) from funext hu_bind]
    exact h.continuousOn_integral_pcSubordinatorLaw hG_kac_cont ⟨1, hG_kac_bdd⟩
  have hφ_cont : ContinuousOn φ (Ici 0) :=
    (Complex.continuous_ofReal.continuousOn.comp hu_cont (fun _ _ ↦ mem_univ _)).congr
      fun t _ ↦ hφ_eq t
  have hu_loc : LocallyIntegrableOn u (Ici 0) volume :=
    hu_cont.locallyIntegrableOn measurableSet_Ici
  have hu_sub_cont : ContinuousOn (fun t ↦ u t - 1) (Ici 0) :=
    hu_cont.sub continuousOn_const
  have hu_sub_loc : LocallyIntegrableOn (fun t ↦ u t - 1) (Ici 0) volume :=
    hu_sub_cont.locallyIntegrableOn measurableSet_Ici
  have hu_int : ∀ s > (0 : ℝ),
      IntegrableOn (fun t ↦ Real.exp (-s * t) * u t) (Ioi 0) volume := fun s hs ↦
    (integrableOn_exp_neg_mul_one hs).mono'
      ((by fun_prop : Continuous fun t : ℝ ↦ Real.exp (-s * t)).aestronglyMeasurable.mul
        ((hu_cont.mono Ioi_subset_Ici_self).aestronglyMeasurable measurableSet_Ioi))
      (Eventually.of_forall fun t ↦ by
        rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _), Pi.one_apply, mul_one]
        exact mul_le_of_le_one_right (Real.exp_pos _).le (hu_bdd t))
  have hu_sub_int : ∀ s > (0 : ℝ),
      IntegrableOn (fun t ↦ Real.exp (-s * t) * (u t - 1)) (Ioi 0) volume := fun s hs ↦
    IntegrableOn.congr_fun ((hu_int s hs).sub (integrableOn_exp_neg_mul_one hs))
      (fun t _ ↦ by dsimp only [Pi.sub_apply, Pi.one_apply]; ring) measurableSet_Ioi
  have hinv_tend : Tendsto (fun s ↦ (realLaplaceTransform ℓ s)⁻¹) atTop atTop :=
    Tendsto.inv_tendsto_nhdsGT_zero <| tendsto_nhdsWithin_iff.mpr
      ⟨h.tendsto_realLaplaceTransform_right_atTop, (eventually_gt_atTop (0 : ℝ)).mono fun s hs ↦
        h.realLaplaceTransform_right_pos hs⟩
  obtain ⟨s₁, hs₁⟩ := eventually_atTop.mp
    (((tendsto_pow_atTop (two_ne_zero : 2 ≠ 0)).comp hinv_tend).eventually_gt_atTop (ν * ξ ^ 2))
  let s₀ : ℝ := max 1 s₁
  have hs₀_pos : 0 < s₀ := lt_of_lt_of_le zero_lt_one (le_max_left 1 s₁)
  have hu_lap_eq : ∀ s ≥ s₀,
      let σ := (realLaplaceTransform ℓ s)⁻¹
      (σ ^ 2 + η * σ) * (realLaplaceTransform u s - s⁻¹) +
        ν * ξ ^ 2 * realLaplaceTransform u s = 0 := fun s hs ↦ by
    have hs_pos : 0 < s := hs₀_pos.trans_le hs
    let σ : ℝ := (realLaplaceTransform ℓ s)⁻¹
    have hσ_pos : 0 < σ := inv_pos.mpr (h.realLaplaceTransform_right_pos hs_pos)
    have hbound : ν * ξ ^ 2 < σ ^ 2 := hs₁ s ((le_max_right 1 s₁).trans hs)
    have hsub_m : Measurable (fun t : ℝ≥0 ↦ pcSubordinatorLaw ℓ (t : ℝ)) :=
      h.measurable_pcSubordinatorLaw.comp NNReal.continuous_coe.measurable
    have hbind_eq := exp_subordinator_bind_eq h hs_pos
    have hprob_bind : IsProbabilityMeasure
        ((TauCeti.Probability.nnrealExpMeasure s).bind
          (fun t : ℝ≥0 ↦ pcSubordinatorLaw ℓ (t : ℝ))) := by
      rw [hbind_eq]
      exact TauCeti.Probability.isProbabilityMeasure_nnrealExpMeasure hσ_pos
    have hG_int_bind : Integrable G_kac
        ((TauCeti.Probability.nnrealExpMeasure s).bind
          (fun t : ℝ≥0 ↦ pcSubordinatorLaw ℓ (t : ℝ))) :=
      Integrable.of_bound hG_kac_cont.aestronglyMeasurable 1 (Eventually.of_forall hG_kac_bdd)
    have hLHS : ∫ t : ℝ≥0, (∫ τ : ℝ≥0, G_kac τ ∂(pcSubordinatorLaw ℓ (t : ℝ)))
        ∂(TauCeti.Probability.nnrealExpMeasure s) = s * realLaplaceTransform u s := by
      simp_rw [← hu_bind]
      have hu_cont_nn : Continuous (fun t : ℝ≥0 ↦ u (t : ℝ)) :=
        hu_cont.comp_continuous NNReal.continuous_coe fun t ↦ t.coe_nonneg
      rw [TauCeti.Probability.nnrealExpMeasure_def,
        integral_map measurable_real_toNNReal.aemeasurable hu_cont_nn.aestronglyMeasurable]
      have hae_pos : (fun t : ℝ ↦ u (t.toNNReal : ℝ)) =ᵐ[expMeasure s] u := by
        filter_upwards [TauCeti.Probability.ae_pos_expMeasure s] with t ht
        rw [Real.coe_toNNReal t ht.le]
      rw [integral_congr_ae hae_pos, TauCeti.Probability.integral_expMeasure_eq_integral_Ioi hs_pos,
        realLaplaceTransform_def, ← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
      simp only [smul_eq_mul, neg_mul]; ring
    have hRHS : ∫ τ : ℝ≥0, G_kac τ ∂(TauCeti.Probability.nnrealExpMeasure σ) =
        σ * ((σ + η) / (σ ^ 2 + η * σ + ν * ξ ^ 2)) := by
      rw [TauCeti.Probability.nnrealExpMeasure_def,
        integral_map measurable_real_toNNReal.aemeasurable hG_kac_cont.aestronglyMeasurable,
        TauCeti.Probability.integral_expMeasure_eq_integral_Ioi hσ_pos,
        ← integral_exp_neg_mul_re_kacCharFun hη hν hσ_pos hbound, ← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioi fun τ _ ↦ ?_
      simp only [smul_eq_mul, neg_mul, G_kac]; ring
    have hbind_int := Measure.integral_bind hsub_m.aemeasurable hG_int_bind
    rw [hbind_eq] at hbind_int
    have hmain : s * realLaplaceTransform u s =
        σ * ((σ + η) / (σ ^ 2 + η * σ + ν * ξ ^ 2)) := by
      rw [← hLHS, ← hRHS, hbind_int]
    have hden_pos : 0 < σ ^ 2 + η * σ + ν * ξ ^ 2 := by positivity
    have hcross := (eq_div_iff hden_pos.ne').mp (by linear_combination hmain :
      s * realLaplaceTransform u s = σ * (σ + η) / (σ ^ 2 + η * σ + ν * ξ ^ 2))
    have hcross' : (σ ^ 2 + η * σ) * (s * realLaplaceTransform u s - 1) +
        ν * ξ ^ 2 * (s * realLaplaceTransform u s) = 0 := by
      linear_combination hcross
    have hs_ne : s ≠ 0 := hs_pos.ne'
    calc (σ ^ 2 + η * σ) * (realLaplaceTransform u s - s⁻¹) +
          ν * ξ ^ 2 * realLaplaceTransform u s
      _ = s⁻¹ * ((σ ^ 2 + η * σ) * (s * realLaplaceTransform u s - 1) +
            ν * ξ ^ 2 * (s * realLaplaceTransform u s)) := by field_simp
      _ = 0 := by rw [hcross', mul_zero]
  let G : ℝ → ℝ := halfLineConv k (fun t ↦ u t - 1)
  let F : ℝ → ℝ := halfLineConv k G
  let q_in : ℝ → ℝ := fun t ↦ -η * (u t - 1) - ν * ξ ^ 2 * halfLineConv ℓ u t
  let q : ℝ → ℝ := halfLineConv 1 q_in
  let H_in : ℝ → ℝ := fun t ↦ -η * G t - ν * ξ ^ 2 * halfLineConv 1 u t
  let H_rhs : ℝ → ℝ := halfLineConv 1 H_in
  have hG_cont : ContinuousOn G (Ici 0) :=
    (continuousOn_halfLineConv_of_continuousOn_left hu_sub_cont h.locIntegrable_left).congr
      fun t _ ↦ (halfLineConv_comm (fun s ↦ u s - 1) k t).symm
  have hG_loc : LocallyIntegrableOn G (Ici 0) volume :=
    hG_cont.locallyIntegrableOn measurableSet_Ici
  have hF_cont : ContinuousOn F (Ici 0) :=
    (continuousOn_halfLineConv_of_continuousOn_left hG_cont h.locIntegrable_left).congr
      fun t _ ↦ (halfLineConv_comm G k t).symm
  have hℓu_cont : ContinuousOn (halfLineConv ℓ u) (Ici 0) :=
    (continuousOn_halfLineConv_of_continuousOn_left hu_cont h.locIntegrable_right).congr
      fun t _ ↦ (halfLineConv_comm u ℓ t).symm
  have h1u_cont : ContinuousOn (halfLineConv 1 u) (Ici 0) :=
    continuousOn_halfLineConv_of_continuousOn_left continuousOn_const hu_loc
  have hq_in_cont : ContinuousOn q_in (Ici 0) :=
    (continuousOn_const.mul hu_sub_cont).sub (continuousOn_const.mul hℓu_cont)
  have hH_in_cont : ContinuousOn H_in (Ici 0) :=
    (continuousOn_const.mul hG_cont).sub (continuousOn_const.mul h1u_cont)
  have hq_cont : ContinuousOn q (Ici 0) :=
    continuousOn_halfLineConv_of_continuousOn_left continuousOn_const
      (hq_in_cont.locallyIntegrableOn measurableSet_Ici)
  have hH_rhs_cont : ContinuousOn H_rhs (Ici 0) :=
    continuousOn_halfLineConv_of_continuousOn_left continuousOn_const
      (hH_in_cont.locallyIntegrableOn measurableSet_Ici)
  have hG_int (s : ℝ) (hs : 0 < s) :
      IntegrableOn (fun t ↦ Real.exp (-s * t) * G t) (Ioi 0) volume :=
    integrableOn_exp_neg_mul_halfLineConv (h.integrableOn_exp_mul_left hs) (hu_sub_int s hs)
  have hF_int (s : ℝ) (hs : 0 < s) :
      IntegrableOn (fun t ↦ Real.exp (-s * t) * F t) (Ioi 0) volume :=
    integrableOn_exp_neg_mul_halfLineConv (h.integrableOn_exp_mul_left hs) (hG_int s hs)
  have hq_in_int (s : ℝ) (hs : 0 < s) :
      IntegrableOn (fun t ↦ Real.exp (-s * t) * q_in t) (Ioi 0) volume :=
    IntegrableOn.congr_fun
      (((hu_sub_int s hs).const_mul (-η)).sub
        ((integrableOn_exp_neg_mul_halfLineConv (h.integrableOn_exp_mul_right hs)
          (hu_int s hs)).const_mul (ν * ξ ^ 2)))
      (fun t _ ↦ by dsimp only [Pi.sub_apply, q_in]; ring) measurableSet_Ioi
  have hH_in_int (s : ℝ) (hs : 0 < s) :
      IntegrableOn (fun t ↦ Real.exp (-s * t) * H_in t) (Ioi 0) volume :=
    IntegrableOn.congr_fun
      (((hG_int s hs).const_mul (-η)).sub
        ((integrableOn_exp_neg_mul_halfLineConv (integrableOn_exp_neg_mul_one hs)
          (hu_int s hs)).const_mul (ν * ξ ^ 2)))
      (fun t _ ↦ by dsimp only [Pi.sub_apply, H_in]; ring) measurableSet_Ioi
  have husub_lap (s : ℝ) (hs : 0 < s) :
      realLaplaceTransform (fun t ↦ u t - 1) s = realLaplaceTransform u s - s⁻¹ := by
    rw [realLaplaceTransform_def, realLaplaceTransform_def, ← realLaplaceTransform_one hs,
      realLaplaceTransform_def,
      ← integral_sub (hu_int s hs) (integrableOn_exp_neg_mul_one hs)]
    refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
    simp only [Pi.one_apply]; ring
  have hk_lap (s : ℝ) (hs : 0 < s) :
      realLaplaceTransform k s = (s * realLaplaceTransform ℓ s)⁻¹ :=
    eq_inv_of_mul_eq_one_right (by linarith [h.realLaplaceTransform_left_mul_right hs])
  have hG_eq_q_Ioi : EqOn G q (Ioi 0) := by
    refine eq_of_laplace_eq_of_continuousOn_neg_mul (hG_cont.mono Ioi_subset_Ici_self)
      (hq_cont.mono Ioi_subset_Ici_self) (hG_int s₀ hs₀_pos)
      (integrableOn_exp_neg_mul_halfLineConv (integrableOn_exp_neg_mul_one hs₀_pos)
        (hq_in_int s₀ hs₀_pos)) fun s hs ↦ ?_
    have hs_pos : 0 < s := hs₀_pos.trans_le hs
    have hq_in_lap : realLaplaceTransform q_in s =
        -η * (realLaplaceTransform u s - s⁻¹) -
          ν * ξ ^ 2 * (realLaplaceTransform ℓ s * realLaplaceTransform u s) := by
      have h1 := (hu_sub_int s hs_pos).const_mul (-η)
      have h2 := (integrableOn_exp_neg_mul_halfLineConv (h.integrableOn_exp_mul_right hs_pos)
        (hu_int s hs_pos)).const_mul (ν * ξ ^ 2)
      rw [realLaplaceTransform_def,
        show (fun t ↦ Real.exp (-s * t) * q_in t) =
          fun t ↦ -η * (Real.exp (-s * t) * (u t - 1)) -
            ν * ξ ^ 2 * (Real.exp (-s * t) * halfLineConv ℓ u t) by
          ext t; simp only [q_in]; ring,
        integral_sub h1 h2, integral_const_mul, integral_const_mul, ← realLaplaceTransform_def,
        ← realLaplaceTransform_def, husub_lap s hs_pos,
        realLaplaceTransform_halfLineConv (h.integrableOn_exp_mul_right hs_pos) (hu_int s hs_pos)]
    rw [realLaplaceTransform_halfLineConv (h.integrableOn_exp_mul_left hs_pos)
        (hu_sub_int s hs_pos),
      realLaplaceTransform_halfLineConv (integrableOn_exp_neg_mul_one hs_pos) (hq_in_int s hs_pos),
      realLaplaceTransform_one hs_pos, husub_lap s hs_pos, hk_lap s hs_pos, hq_in_lap]
    have hℓ_ne : realLaplaceTransform ℓ s ≠ 0 := (h.realLaplaceTransform_right_pos hs_pos).ne'
    have hs_ne : s ≠ 0 := hs_pos.ne'
    have halg := hu_lap_eq s hs
    dsimp only at halg
    have hmul_id : (s * realLaplaceTransform ℓ s)⁻¹ * (realLaplaceTransform u s - s⁻¹) -
        s⁻¹ * (-η * (realLaplaceTransform u s - s⁻¹) -
          ν * ξ ^ 2 * (realLaplaceTransform ℓ s * realLaplaceTransform u s)) =
        (s * (realLaplaceTransform ℓ s)⁻¹)⁻¹ *
          (((realLaplaceTransform ℓ s)⁻¹ ^ 2 + η * (realLaplaceTransform ℓ s)⁻¹) *
            (realLaplaceTransform u s - s⁻¹) + ν * ξ ^ 2 * realLaplaceTransform u s) := by
      field_simp [hs_ne, hℓ_ne]; ring
    exact sub_eq_zero.mp (by rw [hmul_id, halg, mul_zero])
  have hF_eq_H_Ioi : EqOn F H_rhs (Ioi 0) := by
    refine eq_of_laplace_eq_of_continuousOn_neg_mul (hF_cont.mono Ioi_subset_Ici_self)
      (hH_rhs_cont.mono Ioi_subset_Ici_self) (hF_int s₀ hs₀_pos)
      (integrableOn_exp_neg_mul_halfLineConv (integrableOn_exp_neg_mul_one hs₀_pos)
        (hH_in_int s₀ hs₀_pos)) fun s hs ↦ ?_
    have hs_pos : 0 < s := hs₀_pos.trans_le hs
    have hH_in_lap : realLaplaceTransform H_in s =
        -η * ((s * realLaplaceTransform ℓ s)⁻¹ * (realLaplaceTransform u s - s⁻¹)) -
          ν * ξ ^ 2 * (s⁻¹ * realLaplaceTransform u s) := by
      have h1 := (hG_int s hs_pos).const_mul (-η)
      have h2 := (integrableOn_exp_neg_mul_halfLineConv (integrableOn_exp_neg_mul_one hs_pos)
        (hu_int s hs_pos)).const_mul (ν * ξ ^ 2)
      rw [realLaplaceTransform_def,
        show (fun t ↦ Real.exp (-s * t) * H_in t) =
          fun t ↦ -η * (Real.exp (-s * t) * G t) -
            ν * ξ ^ 2 * (Real.exp (-s * t) * halfLineConv 1 u t) by
          ext t; simp only [H_in]; ring,
        integral_sub h1 h2, integral_const_mul, integral_const_mul, ← realLaplaceTransform_def,
        ← realLaplaceTransform_def,
        realLaplaceTransform_halfLineConv (h.integrableOn_exp_mul_left hs_pos)
          (hu_sub_int s hs_pos),
        realLaplaceTransform_halfLineConv (integrableOn_exp_neg_mul_one hs_pos) (hu_int s hs_pos),
        realLaplaceTransform_one hs_pos, husub_lap s hs_pos, hk_lap s hs_pos]
    rw [realLaplaceTransform_halfLineConv (h.integrableOn_exp_mul_left hs_pos) (hG_int s hs_pos),
      realLaplaceTransform_halfLineConv (h.integrableOn_exp_mul_left hs_pos)
        (hu_sub_int s hs_pos),
      realLaplaceTransform_halfLineConv (integrableOn_exp_neg_mul_one hs_pos) (hH_in_int s hs_pos),
      realLaplaceTransform_one hs_pos, husub_lap s hs_pos, hk_lap s hs_pos, hH_in_lap]
    have hℓ_ne : realLaplaceTransform ℓ s ≠ 0 := (h.realLaplaceTransform_right_pos hs_pos).ne'
    have hs_ne : s ≠ 0 := hs_pos.ne'
    have halg := hu_lap_eq s hs
    dsimp only at halg
    have hmul_id : (s * realLaplaceTransform ℓ s)⁻¹ *
          ((s * realLaplaceTransform ℓ s)⁻¹ * (realLaplaceTransform u s - s⁻¹)) -
        s⁻¹ * (-η * ((s * realLaplaceTransform ℓ s)⁻¹ * (realLaplaceTransform u s - s⁻¹)) -
          ν * ξ ^ 2 * (s⁻¹ * realLaplaceTransform u s)) =
        (s ^ 2)⁻¹ *
          (((realLaplaceTransform ℓ s)⁻¹ ^ 2 + η * (realLaplaceTransform ℓ s)⁻¹) *
            (realLaplaceTransform u s - s⁻¹) + ν * ξ ^ 2 * realLaplaceTransform u s) := by
      field_simp [hs_ne, hℓ_ne]; ring
    exact sub_eq_zero.mp (by rw [hmul_id, halg, mul_zero])
  have hq_in_zero : q_in 0 = 0 := by
    dsimp only [q_in]; rw [hu_zero, halfLineConv_eq_zero_of_nonpos le_rfl]; ring
  have hH_in_zero : H_in 0 = 0 := by
    dsimp only [H_in, G]
    rw [halfLineConv_eq_zero_of_nonpos le_rfl, halfLineConv_eq_zero_of_nonpos le_rfl]; ring
  have hG_deriv := hasDerivAt_halfLineConv_one hq_in_cont hq_in_zero
    (fun _ ht ↦ halfLineConv_eq_zero_of_nonpos ht) hG_eq_q_Ioi
  have hF_deriv := hasDerivAt_halfLineConv_one hH_in_cont hH_in_zero
    (fun _ ht ↦ halfLineConv_eq_zero_of_nonpos ht) hF_eq_H_Ioi
  let u_ext : ℝ → ℝ := fun t ↦ if 0 ≤ t then u t else 1
  have hu_ext_cont : Continuous u_ext :=
    continuous_if_le continuous_const continuous_id hu_cont continuousOn_const
      fun t ht ↦ by rw [← ht, hu_zero]
  let U_ext : ℝ → ℝ := fun t ↦ ∫ s in (0 : ℝ)..t, u_ext s
  have hU_ext_eq : ∀ t ≥ (0 : ℝ), U_ext t = halfLineConv 1 u t := fun t ht ↦ by
    rw [halfLineConv_comm, halfLineConv_eq_intervalIntegral _ _ ht]
    simp only [Pi.one_apply, mul_one]
    refine intervalIntegral.integral_congr fun s hs ↦ ?_
    rw [uIcc_of_le ht] at hs
    exact ite_eq_left hs.1
  have hU_ext_deriv : ∀ t : ℝ, HasDerivAt U_ext (u_ext t) t := fun t ↦
    (intervalIntegral.integral_hasStrictDerivAt_right
      (hu_ext_cont.intervalIntegrable 0 t) (hu_ext_cont.stronglyMeasurableAtFilter _ _)
      hu_ext_cont.continuousAt).hasDerivAt
  let G_c : ℝ → ℂ := complexHalfLineConv (fun s ↦ (k s : ℂ)) (fun s ↦ φ s - 1)
  let F_c : ℝ → ℂ := complexHalfLineConv (fun s ↦ (k s : ℂ)) G_c
  have hG_c_eq : G_c = fun t ↦ (G t : ℂ) := by
    ext t
    dsimp only [G_c, G]
    rw [complexHalfLineConv_apply, halfLineConv_apply, ← integral_complex_ofReal]
    refine setIntegral_congr_fun measurableSet_Icc fun s _ ↦ ?_
    rw [hφ_eq (t - s)]; push_cast; ring
  have hF_c_eq : F_c = fun t ↦ (F t : ℂ) := by
    ext t
    dsimp only [F_c, F]
    rw [hG_c_eq, complexHalfLineConv_apply, halfLineConv_apply, ← integral_complex_ofReal]
    refine setIntegral_congr_fun measurableSet_Icc fun s _ ↦ ?_
    push_cast; ring
  have hφ_zero : φ 0 = 1 := by rw [hφ_eq 0, hu_zero, Complex.ofReal_one]
  have hint_mul {f : ℝ → ℝ} (hf : ContinuousOn f (Ici 0)) {t : ℝ} (ht : 0 < t) :
      IntegrableOn (fun s ↦ (k s : ℂ) * (f (t - s) : ℂ)) (Icc 0 t) volume := by
    refine IntegrableOn.mul_continuousOn (g := fun s ↦ (k s : ℂ)) ?_ ?_ isCompact_Icc
    · exact Complex.ofRealCLM.integrable_comp
        (locallyIntegrableOn_Ici_iff.mp h.locIntegrable_left t ht.le)
    · exact Complex.continuous_ofReal.comp_continuousOn
        (hf.comp (continuousOn_const.sub continuousOn_id) fun _ hs ↦ sub_nonneg.mpr hs.2)
  have hint_φ : ∀ t > (0 : ℝ), IntegrableOn (fun s ↦ (k s : ℂ) * (φ (t - s) - 1))
      (Icc 0 t) volume := fun t ht ↦ (hint_mul hu_sub_cont ht).congr_fun
    (fun s _ ↦ by dsimp only; rw [hφ_eq (t - s)]; push_cast; ring) measurableSet_Icc
  have hG_c_cont : ContinuousOn G_c (Ici 0) :=
    hG_c_eq ▸ Complex.continuous_ofReal.continuousOn.comp hG_cont (fun _ _ ↦ mem_univ _)
  have hG_c_zero : G_c 0 = 0 := by
    rw [hG_c_eq]; dsimp only
    rw [show G 0 = 0 from halfLineConv_eq_zero_of_nonpos le_rfl, Complex.ofReal_zero]
  have hG_c_tend : Tendsto G_c (𝓝[>] 0) (𝓝 0) :=
    hG_c_zero ▸ ((hG_c_cont 0 (mem_Ici.mpr le_rfl)).mono Ioi_subset_Ici_self).tendsto
  have hint_G : ∀ t > (0 : ℝ), IntegrableOn (fun s ↦ (k s : ℂ) * G_c (t - s)) (Icc 0 t) volume :=
    fun t ht ↦ (hint_mul hG_cont ht).congr_fun (fun s _ ↦ by dsimp only; rw [hG_c_eq])
      measurableSet_Icc
  have hF_c_cont : ContinuousOn F_c (Ici 0) :=
    hF_c_eq ▸ Complex.continuous_ofReal.continuousOn.comp hF_cont (fun _ _ ↦ mem_univ _)
  have hF_c_zero : F_c 0 = 0 := by
    rw [hF_c_eq]; dsimp only
    rw [show F 0 = 0 from halfLineConv_eq_zero_of_nonpos le_rfl, Complex.ofReal_zero]
  have hF_c_tend : Tendsto F_c (𝓝[>] 0) (𝓝 0) :=
    hF_c_zero ▸ ((hF_c_cont 0 (mem_Ici.mpr le_rfl)).mono Ioi_subset_Ici_self).tendsto
  have hF_c_deriv : ∀ t : ℝ, HasDerivAt F_c (if 0 ≤ t then H_in t else 0 : ℝ) t := fun t ↦ by
    rw [hF_c_eq]; exact (hF_deriv t).ofReal_comp
  have hF_c_deriv_zero : HasDerivAt F_c 0 0 :=
    (show ((if 0 ≤ (0 : ℝ) then H_in 0 else 0 : ℝ) : ℂ) = 0 by
      rw [ite_eq_left le_rfl, hH_in_zero, Complex.ofReal_zero]) ▸ hF_c_deriv 0
  have hpde : ∀ t > (0 : ℝ), DifferentiableAt ℝ G_c t ∧ DifferentiableAt ℝ F_c t ∧
      DifferentiableAt ℝ (deriv F_c) t ∧
      iteratedDeriv 2 F_c t + (η : ℂ) * deriv G_c t + (ν * ξ ^ 2 : ℂ) * φ t = 0 := fun t ht ↦ by
    have hdG : HasDerivAt G_c (if 0 ≤ t then q_in t else 0 : ℝ) t := by
      rw [hG_c_eq]; exact (hG_deriv t).ofReal_comp
    have hderiv_Fc : deriv F_c = fun s ↦ ((if 0 ≤ s then H_in s else 0 : ℝ) : ℂ) :=
      funext fun s ↦ (hF_c_deriv s).deriv
    have hH_ev : (fun s ↦ if 0 ≤ s then H_in s else 0) =ᶠ[𝓝 t]
        fun s ↦ -η * G s - ν * ξ ^ 2 * U_ext s := by
      filter_upwards [Ioi_mem_nhds ht] with s (hs : 0 < s)
      rw [ite_eq_left hs.le, hU_ext_eq s hs.le]
    have hH_deriv : HasDerivAt (fun s ↦ if 0 ≤ s then H_in s else 0)
        (-η * (if 0 ≤ t then q_in t else 0) - ν * ξ ^ 2 * u t) t := by
      have h1 := ((hG_deriv t).const_mul (-η)).sub ((hU_ext_deriv t).const_mul (ν * ξ ^ 2))
      rw [show u_ext t = u t from ite_eq_left ht.le] at h1
      exact h1.congr_of_eventuallyEq hH_ev
    have hd2F : HasDerivAt (deriv F_c)
        ((-η * (if 0 ≤ t then q_in t else 0) - ν * ξ ^ 2 * u t : ℝ) : ℂ) t := by
      rw [hderiv_Fc]; exact hH_deriv.ofReal_comp
    refine ⟨hdG.differentiableAt, (hF_c_deriv t).differentiableAt, hd2F.differentiableAt, ?_⟩
    rw [iteratedDeriv_succ, iteratedDeriv_one, hd2F.deriv, hdG.deriv, hφ_eq t]
    push_cast; ring
  exact ⟨hφ_cont, hφ_zero, hint_φ, hG_c_cont, hG_c_tend, hint_G, hF_c_cont, hF_c_tend,
    hF_c_deriv_zero, hpde⟩

end Papers.arxiv_2101_07323

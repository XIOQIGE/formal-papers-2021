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

public import Papers.arxiv_2101_07323.Defs

import PaperLib.Analysis.LaplaceTransform.LerchLaplaceUniqueness
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import TauCeti.Analysis.CompletelyMonotone.Power
import TauCeti.Analysis.CompletelyMonotone.Stieltjes.CompleteBernstein
import TauCeti.Analysis.CompletelyMonotone.Stieltjes.CompletelyMonotone
import TauCeti.Analysis.CompletelyMonotone.Stieltjes.Holomorphic
import TauCeti.Analysis.CompletelyMonotone.Stieltjes.Inversion
import TauCeti.Analysis.CompletelyMonotone.Stieltjes.Laplace
import TauCeti.Analysis.CompletelyMonotone.Stieltjes.Pick
import TauCeti.Analysis.CompletelyMonotone.Stieltjes.Reciprocal
import TauCeti.Analysis.CompletelyMonotone.Stieltjes.Uniqueness
import TauCeti.MeasureTheory.Integral.Bochner.Basic

/-!
# Completely Monotone Sonine Kernels, Resolvents, and Laplace Composition

Completely monotone Volterra kernel theory for `arXiv:2101.07323v1`, proved under standard Lean
axioms:

- Unilateral Laplace transform integrability, positivity, high-frequency decay, causal half-line
  convolution continuity on $(0, \infty)$, convolution multiplicativity, and Lerch uniqueness
  bridges for $(\mathcal{CM}) \cap L^1_{\mathrm{loc}}([0, \infty))$ kernels.
- Existence and symmetry of completely monotone $(\mathcal{PC})$ Sonine kernel pairs and complete
  monotonicity of the scalar Volterra resolvent $r_\eta$ for $\eta > 0$.
- Complete monotonicity, local integrability, Laplace transform, and classical Sonine pairing of
  the Riemann–Liouville fractional power kernel $g_\beta(t) = t^{\beta - 1} / \Gamma(\beta)$.
- Nonlinear Laplace composition $\widehat{h}(\lambda) = \widehat{f}(\lambda)\,
  \widehat{g}(\widehat{f}(\lambda))$ on $(\mathcal{CM}) \cap L^1_{\mathrm{loc}}([0, \infty))$
  under $\lim_{t \to \infty} g(t) = 0$, together with an explicit counterexample showing the
  necessity of vanishing at infinity.

## Main declarations

- `Papers.arxiv_2101_07323.integrableOn_exp_neg_mul_of_antitoneOn`,
  `Papers.arxiv_2101_07323.realLaplaceTransform_pos_of_antitoneOn`,
  `Papers.arxiv_2101_07323.continuousOn_halfLineConv_Ioi`,
  `Papers.arxiv_2101_07323.realLaplaceTransform_halfLineConv`,
  `Papers.arxiv_2101_07323.isPCKernelPair_of_cm_laplace_mul_eq`
- `Papers.arxiv_2101_07323.exists_cm_pcKernelPair_of_tendsto_mul_laplace_atTop`,
  `Papers.arxiv_2101_07323.exists_cm_pcKernelPair_of_tendsto_nhdsGT_atTop`,
  `Papers.arxiv_2101_07323.isCompletelyMonotoneOnIoi_of_cm_laplace_mul_eq`,
  `Papers.arxiv_2101_07323.isCompletelyMonotoneOnIoi_of_cm_conv_eq_one`,
  `Papers.arxiv_2101_07323.exists_cm_scalarResolvent_of_cm`
- `Papers.arxiv_2101_07323.isCompletelyMonotoneOnIoi_rlKernel`,
  `Papers.arxiv_2101_07323.locallyIntegrableOn_rlKernel`,
  `Papers.arxiv_2101_07323.realLaplaceTransform_rlKernel`,
  `Papers.arxiv_2101_07323.isPCKernelPair_rlKernel`
- `Papers.arxiv_2101_07323.exists_cm_laplace_comp_of_tendsto_zero`,
  `Papers.arxiv_2101_07323.not_exists_laplace_comp_exp_const_one`

## Source correspondence

In `Non-local-Tele-_Alegria-Pozo_-Accepted-Version.tex`
(`arXiv:2101.07323v1`):

- Section 2 (``, ``, ``, lines 165–196):
  completely monotone Laplace/Stieltjes bridges, Sonine $(\mathcal{PC})$ kernel existence and
  symmetry, and complete monotonicity of $r_\eta$ (`exists_cm_scalarResolvent_of_cm`).
- Section 3 (``, lines 409–427):
  `exists_cm_laplace_comp_of_tendsto_zero` and `not_exists_laplace_comp_exp_const_one`.

## Formalization Notes

In Lemma 3.9 (``, `arXiv:2101.07323v1`, lines 409–426), when $c = 1 * g$
has positive linear growth at infinity ($\lim_{t \to \infty} g(t) > 0$), the composed Bernstein
function $e$ acquires a positive drift term, so $\mathrm{d}e$ carries an atom at $0$ omitted by
its density on $(0, \infty)$. For $f(t) = \mathrm{e}^{-t}$ and $g(t) = 1$, both belong to
$(\mathcal{CM}) \cap L^1_{\mathrm{loc}}([0, \infty))$, yet $\widehat{f}(\lambda)\,
\widehat{g}(\widehat{f}(\lambda)) = 1$ for all $\lambda > 0$, which cannot equal
$\widehat{h}(\lambda)$ for any $h \colon \mathbb{R} \to \mathbb{R}$
(`not_exists_laplace_comp_exp_const_one`). Adding $\lim_{t \to \infty} g(t) = 0$ removes the
drift (`exists_cm_laplace_comp_of_tendsto_zero`), covering every application in the paper
($g = g_{1 - \delta}$ for $\delta \in (0, 1)$). See `Papers/arxiv_2101_07323/README.md`
(`## Formalization Notes`).
-/

public section
noncomputable section

namespace Papers.arxiv_2101_07323

open Complex Filter LaplaceTransform MeasureTheory Set
open scoped ENNReal NNReal Topology ContDiff

/-! ### 1. Laplace Transform and Convolution Bridges on $(\mathcal{CM})$ -/

/-- Every function completely monotone on $(0, \infty)$ is nonincreasing on $(0, \infty)$. -/
theorem antitoneOn_of_isCompletelyMonotoneOnIoi {f : ℝ → ℝ}
    (hf : TauCeti.IsCompletelyMonotoneOnIoi f) : AntitoneOn f (Ioi 0) :=
  antitoneOn_of_deriv_nonpos (convex_Ioi 0) hf.contDiffOn.continuousOn
    (by simpa [interior_Ioi] using hf.contDiffOn.differentiableOn (by simp))
    fun _ hx ↦ hf.deriv_nonpos (by simpa [interior_Ioi] using hx)

private lemma integrableOn_Icc_of_locallyIntegrableOn_Ici {f : ℝ → ℝ}
    (hf : LocallyIntegrableOn f (Ici 0) volume) {T : ℝ} :
    IntegrableOn f (Icc 0 T) volume := by
  by_cases hT : 0 ≤ T
  · exact hf.integrableOn_compact_subset Icc_subset_Ici_self isCompact_Icc
  · rw [Icc_eq_empty_of_lt (not_le.mp hT)]; exact integrableOn_empty

private lemma locallyIntegrableOn_Ici_of_forall_Ioc {f : ℝ → ℝ}
    (hf : ∀ T > 0, IntegrableOn f (Ioc 0 T) volume) :
    LocallyIntegrableOn f (Ici 0) volume := fun x hx ↦
  ⟨Icc 0 (x + 1), (Ici_inter_Iic (a := (0 : ℝ)) (b := x + 1)).symm ▸
    inter_mem self_mem_nhdsWithin (nhdsWithin_le_nhds (Iic_mem_nhds (by linarith))),
    (hf (x + 1) (by linarith [mem_Ici.mp hx])).congr_set_ae Ioc_ae_eq_Icc.symm⟩

/-- If $f \in L^1_{\mathrm{loc}}([0, \infty))$ is nonnegative and nonincreasing on $(0, \infty)$,
then $t \mapsto \mathrm{e}^{-s t} f(t)$ is integrable on $(0, \infty)$ for every $s > 0$. -/
theorem integrableOn_exp_neg_mul_of_antitoneOn {f : ℝ → ℝ}
    (hf_loc : LocallyIntegrableOn f (Ici 0) volume) (hf_nonneg : ∀ t > 0, 0 ≤ f t)
    (hf_anti : AntitoneOn f (Ioi 0)) {s : ℝ} (hs : 0 < s) :
    IntegrableOn (fun t ↦ Real.exp (-s * t) * f t) (Ioi 0) volume := by
  rw [← Ioc_union_Ioi_eq_Ioi (zero_le_one' ℝ)]
  have hexp_c : Continuous fun t : ℝ ↦ Real.exp (-s * t) := by fun_prop
  refine IntegrableOn.union ?_ ?_
  · refine ((integrableOn_Icc_of_locallyIntegrableOn_Ici hf_loc).mono_set
        Ioc_subset_Icc_self).bdd_mul (c := 1)
      (hexp_c.continuousOn.aestronglyMeasurable measurableSet_Ioc)
      (ae_restrict_of_forall_mem measurableSet_Ioc fun t ht ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    exact Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (by linarith) ht.1.le)
  · refine (((integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hs) 0).mono_set
        (Ioi_subset_Ioi zero_le_one)).mul_const (f 1)).mono'
      ((hexp_c.continuousOn.aestronglyMeasurable measurableSet_Ioi).mul
        (hf_loc.aestronglyMeasurable.mono_set
          ((Ioi_subset_Ioi zero_le_one).trans Ioi_subset_Ici_self)))
      (ae_restrict_of_forall_mem measurableSet_Ioi fun t ht ↦ ?_)
    have ht0 : 0 < t := zero_lt_one.trans ht
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (Real.exp_pos _).le (hf_nonneg t ht0))]
    exact mul_le_mul_of_nonneg_left
      (hf_anti (mem_Ioi.mpr zero_lt_one) (mem_Ioi.mpr ht0) ht.le) (Real.exp_pos _).le

/-- Nonnegativity of `realLaplaceTransform f s` when $f \ge 0$ on $(0, \infty)$. -/
theorem realLaplaceTransform_nonneg_of_nonneg {f : ℝ → ℝ} (hf : ∀ t > 0, 0 ≤ f t) (s : ℝ) :
    0 ≤ realLaplaceTransform f s := by
  rw [realLaplaceTransform_def]
  exact setIntegral_nonneg measurableSet_Ioi fun t ht ↦
    mul_nonneg (Real.exp_pos _).le (hf t ht)

/-- Dominated-convergence high-frequency vanishing of `realLaplaceTransform f s` as $s \to \infty$
whenever $t \mapsto \mathrm{e}^{-s_0 t} f(t)$ is integrable on $(0, \infty)$ for some $s_0$. -/
theorem tendsto_realLaplaceTransform_atTop_zero_of_integrableOn {f : ℝ → ℝ} {s₀ : ℝ}
    (hint : IntegrableOn (fun t ↦ Real.exp (-s₀ * t) * f t) (Ioi 0) volume) :
    Tendsto (realLaplaceTransform f) atTop (𝓝 0) := by
  have hlim : Tendsto (fun s : ℝ ↦ ∫ t in Ioi 0, Real.exp (-s * t) * f t) atTop
      (𝓝 (∫ _ : ℝ in Ioi 0, (0 : ℝ))) :=
    tendsto_integral_filter_of_dominated_convergence (fun t ↦ ‖Real.exp (-s₀ * t) * f t‖)
      (by
        filter_upwards [eventually_ge_atTop s₀] with s _
        have hfac : (fun t ↦ Real.exp (-s * t) * f t) =
            fun t ↦ Real.exp (-(s - s₀) * t) * (Real.exp (-s₀ * t) * f t) := by
          ext t; rw [← mul_assoc, ← Real.exp_add]; congr 2; ring
        exact hfac ▸ ((Continuous.continuousOn (by fun_prop)).aestronglyMeasurable
          measurableSet_Ioi).mul hint.1)
      (by
        filter_upwards [eventually_ge_atTop s₀] with s hs
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 0 < t)
        rw [norm_mul, norm_mul, Real.norm_of_nonneg (Real.exp_pos _).le,
          Real.norm_of_nonneg (Real.exp_pos _).le]
        exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (by nlinarith)) (norm_nonneg _))
      hint.norm
      (by
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 0 < t)
        simpa only [Function.comp_apply, zero_mul] using
          (Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.atBot_mul_const ht)).mul_const
            (f t))
  rw [integral_zero] at hlim
  exact hlim.congr fun s ↦ (realLaplaceTransform_def f s).symm

/-- For $f \in L^1_{\mathrm{loc}}([0, \infty))$ nonnegative and nonincreasing on $(0, \infty)$,
$\lim_{s \to \infty} \mathcal{L}_{\mathbb{R}}\{f\}(s) = 0$. -/
theorem tendsto_realLaplaceTransform_atTop_zero_of_antitoneOn {f : ℝ → ℝ}
    (hf_loc : LocallyIntegrableOn f (Ici 0) volume) (hf_nonneg : ∀ t > 0, 0 ≤ f t)
    (hf_anti : AntitoneOn f (Ioi 0)) :
    Tendsto (realLaplaceTransform f) atTop (𝓝 0) :=
  tendsto_realLaplaceTransform_atTop_zero_of_integrableOn
    (integrableOn_exp_neg_mul_of_antitoneOn hf_loc hf_nonneg hf_anti zero_lt_one)

private lemma mul_exp_le_realLaplaceTransform_of_forall_Ioc {f : ℝ → ℝ} {s δ c : ℝ}
    (hint : IntegrableOn (fun t ↦ Real.exp (-s * t) * f t) (Ioi 0) volume)
    (hf_nn : ∀ t > 0, 0 ≤ f t) (hs : 0 < s) (hδ : 0 < δ) (hc : 0 ≤ c)
    (hlow : ∀ t ∈ Ioc 0 δ, c ≤ f t) :
    δ * (Real.exp (-s * δ) * c) ≤ realLaplaceTransform f s := by
  have hsub : ∫ t in Ioc 0 δ, Real.exp (-s * t) * f t ≤ realLaplaceTransform f s := by
    rw [realLaplaceTransform_def]
    exact setIntegral_mono_set hint
      (ae_restrict_of_forall_mem measurableSet_Ioi fun t ht ↦
        mul_nonneg (Real.exp_pos _).le (hf_nn t ht)) Ioc_subset_Ioi_self.eventuallySubset
  have hconst : ∫ _ in Ioc 0 δ, Real.exp (-s * δ) * c = δ * (Real.exp (-s * δ) * c) := by
    rw [← intervalIntegral.integral_of_le hδ.le, intervalIntegral.integral_const, sub_zero,
      smul_eq_mul]
  refine (hconst ▸ setIntegral_mono_on (integrableOn_const (by simp [Real.volume_Ioc]))
    (hint.mono_set Ioc_subset_Ioi_self) measurableSet_Ioc fun t ht ↦ ?_).trans hsub
  exact mul_le_mul (Real.exp_le_exp.mpr (by nlinarith [ht.2])) (hlow t ht) hc (Real.exp_pos _).le

/-- Strict positivity of `realLaplaceTransform f s` for $s > 0$ when $f \in L^1_{\mathrm{loc}}$ is
nonnegative, nonincreasing on $(0, \infty)$, and strictly positive at some $t_0 > 0$. -/
theorem realLaplaceTransform_pos_of_antitoneOn {f : ℝ → ℝ}
    (hf_loc : LocallyIntegrableOn f (Ici 0) volume) (hf_nonneg : ∀ t > 0, 0 ≤ f t)
    (hf_anti : AntitoneOn f (Ioi 0)) (hf_pos : ∃ t > 0, 0 < f t) {s : ℝ} (hs : 0 < s) :
    0 < realLaplaceTransform f s := by
  rcases hf_pos with ⟨t₀, ht₀, hft₀⟩
  exact lt_of_lt_of_le (by positivity) (mul_exp_le_realLaplaceTransform_of_forall_Ioc
    (integrableOn_exp_neg_mul_of_antitoneOn hf_loc hf_nonneg hf_anti hs) hf_nonneg hs ht₀
    hft₀.le fun t ht ↦ hf_anti ht.1 ht₀ ht.2)

private lemma integrableOn_Ioc_half_mul_sub {f g : ℝ → ℝ}
    (hf_loc : LocallyIntegrableOn f (Ici 0) volume) (hg_cont : ContinuousOn g (Ioi 0))
    {t : ℝ} (ht : 0 < t) :
    IntegrableOn (fun u ↦ f u * g (t - u)) (Ioc 0 (t / 2)) volume := by
  have hf_int := (integrableOn_Icc_of_locallyIntegrableOn_Ici hf_loc).mono_set
    (Ioc_subset_Icc_self (a := 0) (b := t / 2))
  have hg_c : ContinuousOn (fun u ↦ g (t - u)) (Icc 0 (t / 2)) :=
    hg_cont.comp (by fun_prop) fun u hu ↦ mem_Ioi.mpr (by linarith [hu.2])
  rcases isCompact_Icc.exists_bound_of_continuousOn hg_c with ⟨M, hM⟩
  refine (hf_int.mul_const (max M 0)).norm.mono'
    (hf_int.1.mul ((hg_c.mono Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc)) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
  rw [norm_mul, norm_mul, Real.norm_of_nonneg (le_max_right M 0)]
  exact mul_le_mul_of_nonneg_left
    ((hM u (Ioc_subset_Icc_self hu)).trans (le_max_left M 0)) (norm_nonneg _)

private lemma integrableOn_Ioc_mul_sub_of_continuousOn {f g : ℝ → ℝ}
    (hf_loc : LocallyIntegrableOn f (Ici 0) volume)
    (hg_loc : LocallyIntegrableOn g (Ici 0) volume)
    (hf_cont : ContinuousOn f (Ioi 0)) (hg_cont : ContinuousOn g (Ioi 0))
    {t : ℝ} (ht : 0 < t) :
    IntegrableOn (fun u ↦ f u * g (t - u)) (Ioc 0 t) volume ∧
      IntegrableOn (fun u ↦ f u * g (t - u)) (Ioc (t / 2) t) volume := by
  have h1 := integrableOn_Ioc_half_mul_sub hf_loc hg_cont ht
  have h2_raw := integrableOn_Ioc_half_mul_sub hg_loc hf_cont ht
  have h2_ind : Integrable ((Ico (t / 2) t).indicator (fun u ↦ f u * g (t - u))) volume := by
    refine (((integrable_indicator_iff measurableSet_Ioc).mpr h2_raw).comp_sub_left t).congr
      (Eventually.of_forall fun u ↦ ?_)
    by_cases hu : u ∈ Ico (t / 2) t
    · simp only [indicator_of_mem (show t - u ∈ Ioc 0 (t / 2) from ⟨by linarith [hu.2],
        by linarith [hu.1]⟩), indicator_of_mem hu, sub_sub_cancel, mul_comm]
    · simp only [indicator_of_notMem (show t - u ∉ Ioc 0 (t / 2) from fun h ↦
        hu ⟨by linarith [h.2], by linarith [h.1]⟩), indicator_of_notMem hu]
  have h2 : IntegrableOn (fun u ↦ f u * g (t - u)) (Ioc (t / 2) t) volume :=
    ((integrable_indicator_iff measurableSet_Ico).mp h2_ind).congr_set_ae Ico_ae_eq_Ioc.symm
  rw [← Ioc_union_Ioc_eq_Ioc (by linarith : (0 : ℝ) ≤ t / 2) (by linarith : t / 2 ≤ t)]
  exact ⟨h1.union h2, h2⟩

private lemma continuousAt_setIntegral_Ioc_half {f g : ℝ → ℝ}
    (hf_loc : LocallyIntegrableOn f (Ici 0) volume) (hg_cont : ContinuousOn g (Ioi 0))
    {t₀ : ℝ} (ht₀ : 0 < t₀) :
    ContinuousAt (fun t ↦ ∫ u in Ioc 0 (t / 2), f u * g (t - u)) t₀ := by
  let μ : Measure ℝ := volume.restrict (Ioc 0 t₀)
  rcases isCompact_Icc.exists_bound_of_continuousOn
    (hg_cont.mono fun w (hw : w ∈ Icc (t₀ / 4) (2 * t₀)) ↦
      mem_Ioi.mpr (by linarith [hw.1])) with ⟨M, hM⟩
  let F : ℝ → ℝ → ℝ := fun t u ↦ (Ioc 0 (t / 2)).indicator (fun u ↦ f u * g (t - u)) u
  have hnhds := Ioo_mem_nhds (by linarith : t₀ / 2 < t₀) (by linarith : t₀ < 2 * t₀)
  have heq : (fun t ↦ ∫ u in Ioc 0 (t / 2), f u * g (t - u)) =ᶠ[𝓝 t₀]
      fun t ↦ ∫ u, F t u ∂μ := by
    filter_upwards [hnhds] with t ht
    dsimp only [F, μ]
    rw [integral_indicator measurableSet_Ioc, Measure.restrict_restrict measurableSet_Ioc,
      inter_eq_left.mpr (Ioc_subset_Ioc_right (by linarith [ht.2]))]
  rw [continuousAt_congr heq]
  refine tendsto_integral_filter_of_dominated_convergence (fun u ↦ ‖f u‖ * max M 0) ?_ ?_
    (((integrableOn_Icc_of_locallyIntegrableOn_Ici hf_loc).mono_set
      Ioc_subset_Icc_self).norm.mul_const (max M 0)) ?_
  · filter_upwards [hnhds] with t ht
    have h_ind : IntegrableOn (F t) (Ioc 0 t₀) volume := by
      dsimp only [F]
      rw [IntegrableOn, integrable_indicator_iff measurableSet_Ioc, IntegrableOn,
        Measure.restrict_restrict measurableSet_Ioc,
        inter_eq_left.mpr (Ioc_subset_Ioc_right (by linarith [ht.2]))]
      exact integrableOn_Ioc_half_mul_sub hf_loc hg_cont (by linarith [ht.1] : 0 < t)
    exact h_ind.1
  · filter_upwards [hnhds] with t ht
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with u _
    by_cases hu : u ∈ Ioc 0 (t / 2)
    · rw [show F t u = f u * g (t - u) from indicator_of_mem hu _, norm_mul]
      exact mul_le_mul_of_nonneg_left
        ((hM (t - u) ⟨by linarith [ht.1, hu.2], by linarith [ht.2, hu.1]⟩).trans
          (le_max_left M 0)) (norm_nonneg _)
    · rw [show F t u = 0 from indicator_of_notMem hu _, norm_zero]
      exact mul_nonneg (norm_nonneg _) (le_max_right M 0)
  · have hne : ∀ᵐ u ∂μ, u ≠ t₀ / 2 := by
      rw [ae_iff, Measure.restrict_apply' measurableSet_Ioc]
      exact measure_mono_null inter_subset_left (by simp)
    filter_upwards [ae_restrict_mem measurableSet_Ioc, hne] with u hu hune
    rcases lt_or_gt_of_ne hune with hlt | hgt
    · have hev : (fun t ↦ F t u) =ᶠ[𝓝 t₀] fun t ↦ f u * g (t - u) := by
        filter_upwards [lt_mem_nhds (by linarith : 2 * u < t₀)] with t ht
        exact indicator_of_mem (s := Ioc 0 (t / 2)) ⟨hu.1, by linarith⟩ _
      rw [tendsto_congr' hev, show F t₀ u = f u * g (t₀ - u) from
        indicator_of_mem (s := Ioc 0 (t₀ / 2)) ⟨hu.1, hlt.le⟩ _]
      exact ((hg_cont.continuousAt (isOpen_Ioi.mem_nhds (mem_Ioi.mpr (by linarith)))).comp
        (by fun_prop : ContinuousAt (fun t ↦ t - u) t₀)).const_mul (f u)
    · have hev : (fun t ↦ F t u) =ᶠ[𝓝 t₀] fun _ ↦ 0 := by
        filter_upwards [gt_mem_nhds (by linarith : t₀ < 2 * u)] with t ht
        exact indicator_of_notMem (s := Ioc 0 (t / 2)) (fun h ↦ by linarith [h.2]) _
      rw [tendsto_congr' hev, show F t₀ u = 0 from
        indicator_of_notMem (s := Ioc 0 (t₀ / 2)) (fun h ↦ by linarith [h.2]) _]
      exact tendsto_const_nhds

/-- If $f, g \in L^1_{\mathrm{loc}}([0, \infty))$ are continuous on $(0, \infty)$, then their
causal half-line convolution $f * g$ is continuous on $(0, \infty)$. -/
theorem continuousOn_halfLineConv_Ioi {f g : ℝ → ℝ}
    (hf_loc : LocallyIntegrableOn f (Ici 0) volume)
    (hg_loc : LocallyIntegrableOn g (Ici 0) volume)
    (hf_cont : ContinuousOn f (Ioi 0)) (hg_cont : ContinuousOn g (Ioi 0)) :
    ContinuousOn (halfLineConv f g) (Ioi 0) := by
  refine ContinuousOn.congr (f := fun t ↦ (∫ u in Ioc 0 (t / 2), f u * g (t - u)) +
      ∫ u in Ioc 0 (t / 2), g u * f (t - u))
    (fun t₀ ht₀ ↦ ((continuousAt_setIntegral_Ioc_half hf_loc hg_cont ht₀).add
      (continuousAt_setIntegral_Ioc_half hg_loc hf_cont ht₀)).continuousWithinAt)
    fun t (ht : 0 < t) ↦ ?_
  rw [halfLineConv_eq_setIntegral_Ioc,
    ← Ioc_union_Ioc_eq_Ioc (by linarith : (0 : ℝ) ≤ t / 2) (by linarith : t / 2 ≤ t),
    setIntegral_union (Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc
      (integrableOn_Ioc_half_mul_sub hf_loc hg_cont ht)
      (integrableOn_Ioc_mul_sub_of_continuousOn hf_loc hg_loc hf_cont hg_cont ht).2]
  congr 1
  rw [Measure.restrict_congr_set Ico_ae_eq_Ioc.symm, ← integral_indicator measurableSet_Ico,
    ← integral_indicator measurableSet_Ioc, ← integral_sub_left_eq_self _ volume t]
  refine integral_congr_ae (Eventually.of_forall fun u ↦ ?_)
  by_cases hu : u ∈ Ioc 0 (t / 2)
  · simp [indicator_of_mem hu, indicator_of_mem (show t - u ∈ Ico (t / 2) t from
      ⟨by linarith [hu.2], by linarith [hu.1]⟩), mul_comm]
  · simp [indicator_of_notMem hu, indicator_of_notMem (show t - u ∉ Ico (t / 2) t from
      fun h ↦ hu ⟨by linarith [h.2], by linarith [h.1]⟩)]

/-- Causal convolution of two locally integrable completely monotone functions is continuous on
$(0, \infty)$. -/
theorem continuousOn_halfLineConv_Ioi_of_cm {f g : ℝ → ℝ}
    (hf_loc : LocallyIntegrableOn f (Ici 0) volume)
    (hg_loc : LocallyIntegrableOn g (Ici 0) volume)
    (hf_cm : TauCeti.IsCompletelyMonotoneOnIoi f)
    (hg_cm : TauCeti.IsCompletelyMonotoneOnIoi g) :
    ContinuousOn (halfLineConv f g) (Ioi 0) :=
  continuousOn_halfLineConv_Ioi hf_loc hg_loc hf_cm.contDiffOn.continuousOn
    hg_cm.contDiffOn.continuousOn

private lemma halfLineConv_congr_ae_Ioi {f₁ f₂ g₁ g₂ : ℝ → ℝ}
    (hf : f₁ =ᵐ[volume.restrict (Ioi 0)] f₂) (hg : g₁ =ᵐ[volume.restrict (Ioi 0)] g₂) (x : ℝ) :
    halfLineConv f₁ g₁ x = halfLineConv f₂ g₂ x := by
  by_cases hx : x ≤ 0
  · rw [halfLineConv_eq_zero_of_nonpos hx, halfLineConv_eq_zero_of_nonpos hx]
  · push Not at hx
    rw [halfLineConv_apply, halfLineConv_apply, Measure.restrict_congr_set Ioo_ae_eq_Icc.symm]
    refine integral_congr_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo,
      ae_restrict_of_ae ((ae_restrict_iff' measurableSet_Ioi).mp hf),
      ae_restrict_of_ae (((volume : Measure ℝ).measurePreserving_sub_left
        x).quasiMeasurePreserving.ae ((ae_restrict_iff' measurableSet_Ioi).mp hg))]
      with y hy hfy hgy
    rw [hfy hy.1, hgy (sub_pos.mpr hy.2)]

private lemma exists_measurable_ae_eq_Ioi_of_integrableOn {h : ℝ → ℝ}
    (hh : IntegrableOn h (Ioi 0) volume) :
    ∃ h₀ : ℝ → ℝ, Measurable h₀ ∧ IntegrableOn h₀ (Ici 0) volume ∧
      h =ᵐ[volume.restrict (Ioi 0)] h₀ ∧ ∫ t in Ici (0 : ℝ), h₀ t = ∫ t in Ioi (0 : ℝ), h t := by
  have hH : Integrable ((Ioi (0 : ℝ)).indicator h) volume :=
    (integrable_indicator_iff measurableSet_Ioi).mpr hh
  have hh_ae : h =ᵐ[volume.restrict (Ioi 0)] hH.1.mk ((Ioi (0 : ℝ)).indicator h) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi, ae_restrict_of_ae hH.1.ae_eq_mk]
      with t ht hHt
    simpa [indicator_of_mem ht] using hHt
  refine ⟨_, hH.1.stronglyMeasurable_mk.measurable, (hH.congr hH.1.ae_eq_mk).integrableOn,
    hh_ae, ?_⟩
  rw [← Measure.restrict_congr_set Ioi_ae_eq_Ici]
  exact integral_congr_ae hh_ae.symm

/-- Exponentially damped $L^1(0, \infty)$ integrability of `halfLineConv f g` when both damped
factors are integrable on $(0, \infty)$. -/
theorem integrableOn_exp_neg_mul_halfLineConv {f g : ℝ → ℝ} {s : ℝ}
    (hf : IntegrableOn (fun t ↦ Real.exp (-s * t) * f t) (Ioi 0) volume)
    (hg : IntegrableOn (fun t ↦ Real.exp (-s * t) * g t) (Ioi 0) volume) :
    IntegrableOn (fun t ↦ Real.exp (-s * t) * halfLineConv f g t) (Ioi 0) volume := by
  rcases exists_measurable_ae_eq_Ioi_of_integrableOn hf with ⟨F₀, hF₀_m, hF₀_i, hF₀_ae, -⟩
  rcases exists_measurable_ae_eq_Ioi_of_integrableOn hg with ⟨G₀, hG₀_m, hG₀_i, hG₀_ae, -⟩
  refine ((integrableOn_halfLineConv_Ici_of_signed hF₀_m hG₀_m hF₀_i hG₀_i).mono_set
    Ioi_subset_Ici_self).congr_fun (fun t _ ↦ ?_) measurableSet_Ioi
  rw [exp_mul_halfLineConv]
  exact (halfLineConv_congr_ae_Ioi hF₀_ae hG₀_ae t).symm

/-- Convolution theorem for `realLaplaceTransform`: if $t \mapsto \mathrm{e}^{-s t} f(t)$ and
$t \mapsto \mathrm{e}^{-s t} g(t)$ are integrable on $(0, \infty)$, then
$\mathcal{L}_{\mathbb{R}}\{f * g\}(s) = \mathcal{L}_{\mathbb{R}}\{f\}(s)\,
\mathcal{L}_{\mathbb{R}}\{g\}(s)$. -/
theorem realLaplaceTransform_halfLineConv {f g : ℝ → ℝ} {s : ℝ}
    (hf : IntegrableOn (fun t ↦ Real.exp (-s * t) * f t) (Ioi 0) volume)
    (hg : IntegrableOn (fun t ↦ Real.exp (-s * t) * g t) (Ioi 0) volume) :
    realLaplaceTransform (halfLineConv f g) s =
      realLaplaceTransform f s * realLaplaceTransform g s := by
  rcases exists_measurable_ae_eq_Ioi_of_integrableOn hf with ⟨F₀, hF₀_m, hF₀_i, hF₀_ae, hF₀_int⟩
  rcases exists_measurable_ae_eq_Ioi_of_integrableOn hg with ⟨G₀, hG₀_m, hG₀_i, hG₀_ae, hG₀_int⟩
  rw [realLaplaceTransform_def, realLaplaceTransform_def, realLaplaceTransform_def,
    ← hF₀_int, ← hG₀_int, ← setIntegral_Ici_halfLineConv_of_signed hF₀_m hG₀_m hF₀_i hG₀_i,
    ← Measure.restrict_congr_set Ioi_ae_eq_Ici]
  exact setIntegral_congr_fun measurableSet_Ioi fun t _ ↦
    (exp_mul_halfLineConv ..).trans (halfLineConv_congr_ae_Ioi hF₀_ae hG₀_ae t)

/-- Unilateral real Laplace transform $\mathcal{L}_{\mathbb{R}}\{1\}(s) = 1 / s$ for $s > 0$. -/
theorem realLaplaceTransform_const_one {s : ℝ} (hs : 0 < s) :
    realLaplaceTransform (fun _ ↦ (1 : ℝ)) s = 1 / s := by
  rw [realLaplaceTransform_def]
  simp_rw [mul_one]
  rw [integral_exp_mul_Ioi (neg_lt_zero.mpr hs) 0]
  simp [one_div]

private lemma eqOn_Ioi_of_realLaplaceTransform_eq {f g : ℝ → ℝ}
    (hf_cont : ContinuousOn f (Ioi 0)) (hg_cont : ContinuousOn g (Ioi 0))
    (hf_int : IntegrableOn (fun t ↦ Real.exp (-1 * t) * f t) (Ioi 0) volume)
    (hg_int : IntegrableOn (fun t ↦ Real.exp (-1 * t) * g t) (Ioi 0) volume)
    (heq : ∀ s ≥ 1, realLaplaceTransform f s = realLaplaceTransform g s) :
    EqOn f g (Ioi 0) :=
  have hf1 : IntegrableOn (fun t ↦ Real.exp (-(1 * t)) * f t) (Ioi 0) volume :=
    hf_int.congr_fun (fun _ _ ↦ by simp) measurableSet_Ioi
  have hg1 : IntegrableOn (fun t ↦ Real.exp (-(1 * t)) * g t) (Ioi 0) volume :=
    hg_int.congr_fun (fun _ _ ↦ by simp) measurableSet_Ioi
  eq_of_laplace_eq_of_continuousOn hf_cont hg_cont hf1 hg1 fun s hs ↦ by
    have hL (u : ℝ → ℝ) : (∫ t in Ioi 0, Real.exp (-(s * t)) * u t) = realLaplaceTransform u s :=
      setIntegral_congr_fun measurableSet_Ioi fun _ _ ↦ by simp [neg_mul]
    rw [hL f, hL g, heq s hs]

/-- Two locally integrable completely monotone kernels whose unilateral Laplace transforms
multiply to $1 / s$ on $(0, \infty)$ form a $(\mathcal{PC})$ Sonine kernel pair. -/
theorem isPCKernelPair_of_cm_laplace_mul_eq {k ℓ : ℝ → ℝ}
    (hk_cm : TauCeti.IsCompletelyMonotoneOnIoi k) (hℓ_cm : TauCeti.IsCompletelyMonotoneOnIoi ℓ)
    (hk_loc : LocallyIntegrableOn k (Ici 0) volume)
    (hℓ_loc : LocallyIntegrableOn ℓ (Ici 0) volume)
    (hmul : ∀ s > 0, realLaplaceTransform k s * realLaplaceTransform ℓ s = 1 / s) :
    IsPCKernelPair k ℓ := by
  have hk_anti := antitoneOn_of_isCompletelyMonotoneOnIoi hk_cm
  have hℓ_anti := antitoneOn_of_isCompletelyMonotoneOnIoi hℓ_cm
  refine isPCKernelPair_iff.mpr ⟨hk_loc, fun _ ht ↦ hk_cm.nonneg ht, hk_anti, hℓ_loc, fun t ht ↦
    eqOn_Ioi_of_realLaplaceTransform_eq
      (continuousOn_halfLineConv_Ioi_of_cm hk_loc hℓ_loc hk_cm hℓ_cm) continuousOn_const
      (integrableOn_exp_neg_mul_halfLineConv
        (integrableOn_exp_neg_mul_of_antitoneOn hk_loc (fun _ h ↦ hk_cm.nonneg h)
          hk_anti zero_lt_one)
        (integrableOn_exp_neg_mul_of_antitoneOn hℓ_loc (fun _ h ↦ hℓ_cm.nonneg h)
          hℓ_anti zero_lt_one))
      ((integrableOn_exp_mul_Ioi (by norm_num : (-1 : ℝ) < 0) 0).mul_const 1)
      (fun s hs ↦ ?_) ht⟩
  have hs0 : 0 < s := zero_lt_one.trans_le hs
  rw [realLaplaceTransform_halfLineConv
    (integrableOn_exp_neg_mul_of_antitoneOn hk_loc (fun _ h ↦ hk_cm.nonneg h) hk_anti hs0)
    (integrableOn_exp_neg_mul_of_antitoneOn hℓ_loc (fun _ h ↦ hℓ_cm.nonneg h) hℓ_anti hs0),
    hmul s hs0, realLaplaceTransform_const_one hs0]

/-! ### 2. Completely Monotone Sonine Pairs and Scalar Resolvents -/

private lemma realLaplaceTransform_eq_zero_of_forall_Ioi {f : ℝ → ℝ}
    (hf : ∀ t > 0, f t = 0) (s : ℝ) : realLaplaceTransform f s = 0 := by
  rw [realLaplaceTransform_def]
  exact setIntegral_eq_zero_of_forall_eq_zero fun t ht ↦ by simp [hf t ht]

private lemma isStieltjesFunction_realLaplaceTransform_of_cm {f : ℝ → ℝ}
    (hf_cm : TauCeti.IsCompletelyMonotoneOnIoi f)
    (hf_loc : LocallyIntegrableOn f (Ici 0) volume) :
    TauCeti.IsStieltjesFunction (realLaplaceTransform f) := by
  have hf_anti := antitoneOn_of_isCompletelyMonotoneOnIoi hf_cm
  refine (TauCeti.isStieltjesFunction_const_add_integral_exp_neg_mul 0 hf_cm fun s hs ↦
    (integrableOn_exp_neg_mul_of_antitoneOn hf_loc (fun _ ht ↦ hf_cm.nonneg ht)
      hf_anti hs).congr_fun (fun _ _ ↦ by simp [neg_mul]) measurableSet_Ioi).congr fun _ _ ↦ ?_
  simp only [realLaplaceTransform_def, NNReal.coe_zero, zero_add, neg_mul]

private lemma locallyIntegrableOn_of_continuousOn_integrableOn_exp {g : ℝ → ℝ}
    (hg_cont : ContinuousOn g (Ioi 0)) (hg_nn : ∀ t > 0, 0 ≤ g t)
    (hint : IntegrableOn (fun t ↦ Real.exp (-1 * t) * g t) (Ioi 0) volume) :
    LocallyIntegrableOn g (Ici 0) volume := by
  refine locallyIntegrableOn_Ici_of_forall_Ioc fun T _ ↦
    ((hint.mono_set Ioc_subset_Ioi_self).const_mul (Real.exp T)).mono'
      ((hg_cont.mono Ioc_subset_Ioi_self).aestronglyMeasurable measurableSet_Ioc) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
  rw [Real.norm_eq_abs, abs_of_nonneg (hg_nn t ht.1), ← mul_assoc, ← Real.exp_add]
  exact le_mul_of_one_le_left (hg_nn t ht.1) (Real.one_le_exp (by linarith [ht.2]))

private lemma representsStieltjes_const_eq_zero_of_tendsto_zero {μ : Measure ℝ≥0} {a b : ℝ≥0}
    {S : ℝ → ℝ} (hrep : TauCeti.RepresentsStieltjes μ a b S) (h0 : Tendsto S atTop (𝓝 0)) :
    b = 0 := by
  have hlim_rhs : Tendsto (fun s : ℝ ↦ (a : ℝ) / s + (b : ℝ) + ∫ x : ℝ≥0, (s + (x : ℝ))⁻¹ ∂μ)
      atTop (𝓝 (b : ℝ)) := by
    simpa using ((tendsto_const_nhds.div_atTop tendsto_id).add
      (tendsto_const_nhds (x := (b : ℝ)))).add
      (TauCeti.tendsto_integral_inv_add_atTop_nhds_zero hrep.integrable_weight)
  exact NNReal.coe_eq_zero.mp (tendsto_nhds_unique (hlim_rhs.congr' (by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with s hs
    exact (hrep.eq_div_add_add_integral_inv_add hs).symm)) h0)

private lemma exists_cm_laplace_of_isStieltjesFunction_tendsto_zero {S : ℝ → ℝ}
    (hS : TauCeti.IsStieltjesFunction S) (h0 : Tendsto S atTop (𝓝 0)) :
    ∃ h : ℝ → ℝ, TauCeti.IsCompletelyMonotoneOnIoi h ∧
      LocallyIntegrableOn h (Ici 0) volume ∧
      (∀ s > 0, IntegrableOn (fun t ↦ Real.exp (-s * t) * h t) (Ioi 0) volume) ∧
      ∀ s > 0, realLaplaceTransform h s = S s := by
  obtain ⟨a, b, μ, hrep⟩ := TauCeti.isStieltjesFunction_iff.mp hS
  obtain rfl := representsStieltjes_const_eq_zero_of_tendsto_zero hrep h0
  obtain ⟨h, hh_cm, hh_int, hh_eq⟩ := hrep.exists_isCompletelyMonotoneOnIoi
  have hh_int' : ∀ s > 0, IntegrableOn (fun t ↦ Real.exp (-s * t) * h t) (Ioi 0) volume :=
    fun s hs ↦ (hh_int s hs).congr_fun (fun _ _ ↦ by simp [neg_mul]) measurableSet_Ioi
  refine ⟨h, hh_cm, locallyIntegrableOn_of_continuousOn_integrableOn_exp
    hh_cm.contDiffOn.continuousOn (fun _ ht ↦ hh_cm.nonneg ht) (hh_int' 1 zero_lt_one),
    hh_int', fun s hs ↦ ?_⟩
  rw [hh_eq s hs, NNReal.coe_zero, zero_add, realLaplaceTransform_def]
  exact setIntegral_congr_fun measurableSet_Ioi fun _ _ ↦ by simp [neg_mul]

/-- Abelian divergence $\lim_{s \to \infty} s \widehat{k}(s) = \infty$ for a locally integrable
completely monotone kernel blowing up at $0^+$. -/
theorem tendsto_mul_realLaplaceTransform_atTop_of_tendsto_nhdsGT_atTop {k : ℝ → ℝ}
    (hk_cm : TauCeti.IsCompletelyMonotoneOnIoi k)
    (hk_loc : LocallyIntegrableOn k (Ici 0) volume)
    (hk_zero : Tendsto k (𝓝[>] 0) atTop) :
    Tendsto (fun s ↦ s * realLaplaceTransform k s) atTop atTop := by
  refine Filter.tendsto_atTop.mpr fun M ↦ ?_
  let C : ℝ := Real.exp 1 * max M 0
  rcases Metric.eventually_nhds_iff.mp
    (eventually_nhdsWithin_iff.mp (hk_zero.eventually_ge_atTop C)) with ⟨δ, hδ, hball⟩
  filter_upwards [eventually_gt_atTop (max (2 / δ) 1)] with s hs
  have hs0 : 0 < s := (lt_max_of_lt_right zero_lt_one).trans hs
  have h_inv_lt : 1 / s < δ := by
    have hsδ : 2 / δ < s := (le_max_left _ _).trans_lt hs
    have h1 : 1 / s < δ / 2 := by
      rw [div_lt_iff₀ hs0, mul_comm, ← div_lt_iff₀ (by positivity : (0 : ℝ) < δ / 2)]
      linarith [show 1 / (δ / 2) = 2 / δ by ring]
    linarith
  have hlow := mul_exp_le_realLaplaceTransform_of_forall_Ioc
    (integrableOn_exp_neg_mul_of_antitoneOn hk_loc (fun _ ht ↦ hk_cm.nonneg ht)
      (antitoneOn_of_isCompletelyMonotoneOnIoi hk_cm) hs0)
    (fun _ ht ↦ hk_cm.nonneg ht) hs0 (one_div_pos.mpr hs0) (by positivity : 0 ≤ C) fun t ht ↦
      hball (by rw [Real.dist_eq, sub_zero, abs_of_pos ht.1]; exact ht.2.trans_lt h_inv_lt) ht.1
  have h1 := mul_le_mul_of_nonneg_left hlow hs0.le
  have hcancel : s * ((1 / s) * (Real.exp (-s * (1 / s)) * C)) = max M 0 := by
    dsimp only [C]
    rw [neg_mul, mul_one_div_cancel hs0.ne', ← mul_assoc, mul_one_div_cancel hs0.ne', one_mul,
      ← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]
  exact (le_max_left M 0).trans (hcancel ▸ h1)

private lemma isStieltjesFunction_inv_mul_of_isStieltjesFunction {F : ℝ → ℝ}
    (hF : TauCeti.IsStieltjesFunction F) :
    TauCeti.IsStieltjesFunction (fun s ↦ 1 / (s * F s)) := by
  obtain ⟨g, hg, hgf⟩ :=
    TauCeti.isStieltjesFunction_iff_exists_isCompleteBernsteinFunction_eqOn_mul.mp hF
  obtain ⟨g_conj, hg_conj, hgc⟩ := hg.exists_isCompleteBernsteinFunction_eqOn_div
  refine hg_conj.isStieltjesFunction_div.congr fun s (hs : 0 < s) ↦ ?_
  change 1 / (s * F s) = g_conj s / s
  rw [hgc hs]; dsimp only; rw [hgf hs]; dsimp only; field_simp [hs.ne']

/-- Existence of a completely monotone conjugate Sonine kernel: if $k \in (\mathcal{CM}) \cap
L^1_{\mathrm{loc}}([0, \infty))$ satisfies $\lim_{s \to \infty} s \widehat{k}(s) = \infty$, then
there exists $\ell \in (\mathcal{CM}) \cap L^1_{\mathrm{loc}}([0, \infty))$ with
$(k, \ell) \in (\mathcal{PC})$ and $\widehat{\ell}(s) = 1 / (s \widehat{k}(s))$ for $s > 0$. -/
theorem exists_cm_pcKernelPair_of_tendsto_mul_laplace_atTop {k : ℝ → ℝ}
    (hk_cm : TauCeti.IsCompletelyMonotoneOnIoi k)
    (hk_loc : LocallyIntegrableOn k (Ici 0) volume)
    (htend : Tendsto (fun s ↦ s * realLaplaceTransform k s) atTop atTop) :
    ∃ ℓ : ℝ → ℝ, TauCeti.IsCompletelyMonotoneOnIoi ℓ ∧
      LocallyIntegrableOn ℓ (Ici 0) volume ∧ IsPCKernelPair k ℓ ∧
      ∀ s > 0, realLaplaceTransform ℓ s = 1 / (s * realLaplaceTransform k s) := by
  have hk_pos : ∃ t > 0, 0 < k t := by
    by_contra hno; push Not at hno
    rcases ((htend.eventually_ge_atTop 1).and (eventually_gt_atTop (0 : ℝ))).exists with
      ⟨s₁, hs₁_ge, _⟩
    rw [realLaplaceTransform_eq_zero_of_forall_Ioi
      (fun t ht ↦ le_antisymm (hno t ht) (hk_cm.nonneg ht)) s₁, mul_zero] at hs₁_ge
    linarith
  obtain ⟨ℓ, hℓ_cm, hℓ_loc, -, hℓ_lap⟩ := exists_cm_laplace_of_isStieltjesFunction_tendsto_zero
    (isStieltjesFunction_inv_mul_of_isStieltjesFunction
      (isStieltjesFunction_realLaplaceTransform_of_cm hk_cm hk_loc))
    (tendsto_const_nhds.div_atTop htend)
  refine ⟨ℓ, hℓ_cm, hℓ_loc, isPCKernelPair_of_cm_laplace_mul_eq hk_cm hℓ_cm hk_loc hℓ_loc ?_,
    hℓ_lap⟩
  intro s hs
  have hk_s_pos := realLaplaceTransform_pos_of_antitoneOn hk_loc (fun _ ht ↦ hk_cm.nonneg ht)
    (antitoneOn_of_isCompletelyMonotoneOnIoi hk_cm) hk_pos hs
  rw [hℓ_lap s hs]; field_simp [hs.ne', hk_s_pos.ne']

/-- Time-domain singular criterion for existence of a completely monotone conjugate Sonine kernel:
if $k \in (\mathcal{CM}) \cap L^1_{\mathrm{loc}}([0, \infty))$ satisfies
$\lim_{t \to 0^+} k(t) = \infty$, then there exists $\ell \in (\mathcal{CM}) \cap
L^1_{\mathrm{loc}}([0, \infty))$ with $(k, \ell) \in (\mathcal{PC})$ and
$\widehat{\ell}(s) = 1 / (s \widehat{k}(s))$ for all $s > 0$. -/
theorem exists_cm_pcKernelPair_of_tendsto_nhdsGT_atTop {k : ℝ → ℝ}
    (hk_cm : TauCeti.IsCompletelyMonotoneOnIoi k)
    (hk_loc : LocallyIntegrableOn k (Ici 0) volume)
    (hk_zero : Tendsto k (𝓝[>] 0) atTop) :
    ∃ ℓ : ℝ → ℝ, TauCeti.IsCompletelyMonotoneOnIoi ℓ ∧
      LocallyIntegrableOn ℓ (Ici 0) volume ∧ IsPCKernelPair k ℓ ∧
      ∀ s > 0, realLaplaceTransform ℓ s = 1 / (s * realLaplaceTransform k s) :=
  exists_cm_pcKernelPair_of_tendsto_mul_laplace_atTop hk_cm hk_loc
    (tendsto_mul_realLaplaceTransform_atTop_of_tendsto_nhdsGT_atTop hk_cm hk_loc hk_zero)

private lemma integrableOn_of_realLaplaceTransform_ne_zero {f : ℝ → ℝ} {s : ℝ}
    (hne : realLaplaceTransform f s ≠ 0) :
    IntegrableOn (fun t ↦ Real.exp (-s * t) * f t) (Ioi 0) volume := by
  by_contra hni
  exact hne (by rw [realLaplaceTransform_def]; exact integral_undef hni)

/-- Symmetry of completely monotone Sonine pairs in Laplace form: if $k$ is continuous on
$(0, \infty)$, $\ell \in (\mathcal{CM}) \cap L^1_{\mathrm{loc}}([0, \infty))$, and
$\widehat{k}(s)\,\widehat{\ell}(s) = 1 / s$ for all $s > 0$, then $k$ is completely monotone on
$(0, \infty)$. -/
theorem isCompletelyMonotoneOnIoi_of_cm_laplace_mul_eq {k ℓ : ℝ → ℝ}
    (hk_cont : ContinuousOn k (Ioi 0))
    (hℓ_cm : TauCeti.IsCompletelyMonotoneOnIoi ℓ)
    (hℓ_loc : LocallyIntegrableOn ℓ (Ici 0) volume)
    (hmul : ∀ s > 0, realLaplaceTransform k s * realLaplaceTransform ℓ s = 1 / s) :
    TauCeti.IsCompletelyMonotoneOnIoi k := by
  have hk_ne : ∀ s > 0, realLaplaceTransform k s ≠ 0 := fun s hs h0 ↦ by
    have hm := hmul s hs; rw [h0, zero_mul] at hm; exact (one_div_pos.mpr hs).ne' hm.symm
  have hℓ_ne : ∀ s > 0, realLaplaceTransform ℓ s ≠ 0 := fun s hs h0 ↦ by
    have hm := hmul s hs; rw [h0, mul_zero] at hm; exact (one_div_pos.mpr hs).ne' hm.symm
  have hk_int1 := integrableOn_of_realLaplaceTransform_ne_zero (hk_ne 1 zero_lt_one)
  have hSk_eq : ∀ s > 0, realLaplaceTransform k s = 1 / (s * realLaplaceTransform ℓ s) := by
    intro s hs; have hm := hmul s hs; have hne := hℓ_ne s hs
    field_simp [hs.ne', hne] at hm ⊢; linarith
  obtain ⟨k_cm, hk_cm_prop, -, hk_cm_int, hk_cm_lap⟩ :=
    exists_cm_laplace_of_isStieltjesFunction_tendsto_zero
      (isStieltjesFunction_inv_mul_of_isStieltjesFunction
        (isStieltjesFunction_realLaplaceTransform_of_cm hℓ_cm hℓ_loc))
      ((tendsto_realLaplaceTransform_atTop_zero_of_integrableOn hk_int1).congr'
        ((eventually_gt_atTop (0 : ℝ)).mono fun s hs ↦ hSk_eq s hs))
  refine hk_cm_prop.congr (eqOn_Ioi_of_realLaplaceTransform_eq hk_cont
    hk_cm_prop.contDiffOn.continuousOn hk_int1 (hk_cm_int 1 zero_lt_one) fun s hs ↦ ?_)
  have hs0 : 0 < s := zero_lt_one.trans_le hs
  rw [hSk_eq s hs0, hk_cm_lap s hs0]

private lemma measurable_indicator_Ioi_of_continuousOn {f : ℝ → ℝ}
    (hf : ContinuousOn f (Ioi 0)) : Measurable ((Ioi (0 : ℝ)).indicator f) := by
  classical
  refine measurable_of_isOpen fun U hU ↦ ?_
  have hpre : (Ioi (0 : ℝ)).indicator f ⁻¹' U =
      (Ioi (0 : ℝ) ∩ f ⁻¹' U) ∪ (if (0 : ℝ) ∈ U then (Ioi (0 : ℝ))ᶜ else ∅) := by
    ext x
    by_cases hx : x ∈ Ioi (0 : ℝ)
    · simp [mem_Ioi.mp hx, not_le.mpr (mem_Ioi.mp hx)]
    · simp [hx, not_lt.mp (show ¬ 0 < x from hx)]
  rw [hpre]
  refine (hf.isOpen_inter_preimage isOpen_Ioi hU).measurableSet.union ?_
  split_ifs
  · exact measurableSet_Ioi.compl
  · exact MeasurableSet.empty

/-- Symmetry of completely monotone Sonine pairs in convolution form: if
$k, \ell \in L^1_{\mathrm{loc}}([0, \infty))$ satisfy $k$ continuous and nonnegative on
$(0, \infty)$, $\ell \in (\mathcal{CM})$, and $(k * \ell)(t) = 1$ for all $t > 0$, then
$k \in (\mathcal{CM})$. -/
theorem isCompletelyMonotoneOnIoi_of_cm_conv_eq_one {k ℓ : ℝ → ℝ}
    (hk_loc : LocallyIntegrableOn k (Ici 0) volume)
    (hℓ_loc : LocallyIntegrableOn ℓ (Ici 0) volume)
    (hk_cont : ContinuousOn k (Ioi 0)) (hk_nonneg : ∀ t > 0, 0 ≤ k t)
    (hℓ_cm : TauCeti.IsCompletelyMonotoneOnIoi ℓ)
    (hconv : ∀ t > 0, halfLineConv k ℓ t = 1) :
    TauCeti.IsCompletelyMonotoneOnIoi k := by
  refine isCompletelyMonotoneOnIoi_of_cm_laplace_mul_eq hk_cont hℓ_cm hℓ_loc fun s hs ↦ ?_
  let K₀ : ℝ → ℝ := (Ioi 0).indicator k
  let L₀ : ℝ → ℝ := (Ioi 0).indicator ℓ
  have hK₀_m : Measurable K₀ := measurable_indicator_Ioi_of_continuousOn hk_cont
  have hL₀_m : Measurable L₀ :=
    measurable_indicator_Ioi_of_continuousOn hℓ_cm.contDiffOn.continuousOn
  have hK₀_nn : ∀ t, 0 ≤ K₀ t := fun t ↦ by
    by_cases ht : t ∈ Ioi (0 : ℝ)
    · simpa [K₀, ht] using hk_nonneg t ht
    · simp [K₀, ht]
  have hL₀_nn : ∀ t, 0 ≤ L₀ t := fun t ↦ by
    by_cases ht : t ∈ Ioi (0 : ℝ)
    · simpa [L₀, ht] using hℓ_cm.nonneg ht
    · simp [L₀, ht]
  have hℓ_pos : ∃ t₀ > 0, 0 < ℓ t₀ := by
    by_contra hno; push Not at hno
    have h0 : halfLineConv k ℓ 1 = 0 := by
      rw [halfLineConv_apply, Measure.restrict_congr_set Ioo_ae_eq_Icc.symm]
      exact setIntegral_eq_zero_of_forall_eq_zero fun y hy ↦ by
        simp [le_antisymm (hno (1 - y) (sub_pos.mpr hy.2)) (hℓ_cm.nonneg (sub_pos.mpr hy.2))]
    linarith [hconv 1 zero_lt_one]
  have hℓ_int := integrableOn_exp_neg_mul_of_antitoneOn hℓ_loc (fun _ ht ↦ hℓ_cm.nonneg ht)
    (antitoneOn_of_isCompletelyMonotoneOnIoi hℓ_cm) hs
  have hℓ_lap_pos := realLaplaceTransform_pos_of_antitoneOn hℓ_loc (fun _ ht ↦ hℓ_cm.nonneg ht)
    (antitoneOn_of_isCompletelyMonotoneOnIoi hℓ_cm) hℓ_pos hs
  let F_enn : ℝ → ℝ≥0∞ := fun y ↦ ENNReal.ofReal (Real.exp (-s * y) * K₀ y)
  let G_enn : ℝ → ℝ≥0∞ := fun y ↦ ENNReal.ofReal (Real.exp (-s * y) * L₀ y)
  have htonelli := lintegral_Ici_halfLineConvENN (F := F_enn) (G := G_enn)
    (by fun_prop) (by fun_prop)
  have hLHS_enn : ∫⁻ x in Ici (0 : ℝ), halfLineConvENN F_enn G_enn x =
      ENNReal.ofReal (1 / s) := by
    rw [← Measure.restrict_congr_set Ioi_ae_eq_Ici]
    have hpt : ∀ x ∈ Ioi (0 : ℝ), halfLineConvENN F_enn G_enn x =
        ENNReal.ofReal (Real.exp (-s * x) * 1) := by
      intro x hx
      have hslice_i : IntegrableOn (fun y ↦ K₀ y * L₀ (x - y)) (Icc 0 x) volume :=
        (((integrableOn_Ioc_mul_sub_of_continuousOn hk_loc hℓ_loc hk_cont
          hℓ_cm.contDiffOn.continuousOn hx).1.congr_set_ae Ioo_ae_eq_Ioc).congr_fun
          (fun y hy ↦ by
            dsimp only [K₀, L₀]
            rw [indicator_of_mem (mem_Ioi.mpr hy.1),
              indicator_of_mem (mem_Ioi.mpr (sub_pos.mpr hy.2))])
          measurableSet_Ioo).congr_set_ae Ioo_ae_eq_Icc.symm
      have hconv_K₀L₀ : halfLineConv K₀ L₀ x = 1 :=
        (halfLineConv_congr_ae_Ioi
          (by filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy; simp [K₀, hy])
          (by filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy; simp [L₀, hy])
          x).trans (hconv x hx)
      have hexp_i : IntegrableOn (fun y ↦ (Real.exp (-s * y) * K₀ y) *
          (Real.exp (-s * (x - y)) * L₀ (x - y))) (Icc 0 x) volume := by
        refine IntegrableOn.congr_fun (hslice_i.const_mul (Real.exp (-s * x)))
          (fun y _ ↦ ?_) measurableSet_Icc
        have he : Real.exp (-s * x) = Real.exp (-s * y) * Real.exp (-s * (x - y)) := by
          rw [← Real.exp_add]; congr 1; ring
        linear_combination (K₀ y * L₀ (x - y)) * he
      rw [← hconv_K₀L₀, exp_mul_halfLineConv, halfLineConv_apply,
        ofReal_integral_eq_lintegral_ofReal hexp_i
          (ae_restrict_of_forall_mem measurableSet_Icc fun y _ ↦
            mul_nonneg (mul_nonneg (Real.exp_pos _).le (hK₀_nn y))
              (mul_nonneg (Real.exp_pos _).le (hL₀_nn (x - y)))),
        halfLineConvENN_apply]
      exact setLIntegral_congr_fun measurableSet_Icc fun y _ ↦
        (ENNReal.ofReal_mul (mul_nonneg (Real.exp_pos _).le (hK₀_nn y))).symm
    rw [setLIntegral_congr_fun measurableSet_Ioi hpt,
      ← ofReal_integral_eq_lintegral_ofReal
        ((integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hs) 0).mul_const 1)
        (ae_restrict_of_forall_mem measurableSet_Ioi fun _ _ ↦ by positivity)]
    exact congrArg ENNReal.ofReal (realLaplaceTransform_const_one hs)
  have hG_enn : ∫⁻ z in Ici (0 : ℝ), G_enn z = ENNReal.ofReal (realLaplaceTransform ℓ s) := by
    rw [← Measure.restrict_congr_set Ioi_ae_eq_Ici, realLaplaceTransform_def,
      ofReal_integral_eq_lintegral_ofReal hℓ_int
        (ae_restrict_of_forall_mem measurableSet_Ioi fun z hz ↦
          mul_nonneg (Real.exp_pos _).le (hℓ_cm.nonneg hz))]
    exact setLIntegral_congr_fun measurableSet_Ioi fun z hz ↦ by simp [G_enn, L₀, hz]
  rw [hLHS_enn, hG_enn] at htonelli
  have hk_int : IntegrableOn (fun t ↦ Real.exp (-s * t) * k t) (Ioi 0) volume := by
    refine ⟨((Continuous.continuousOn (by fun_prop)).mul hk_cont).aestronglyMeasurable
      measurableSet_Ioi, ?_⟩
    rw [HasFiniteIntegral, ← Measure.restrict_congr_set Ioi_ae_eq_Ici.symm]
    have heq_f : ∫⁻ y in Ioi (0 : ℝ), ‖Real.exp (-s * y) * k y‖ₑ =
        ∫⁻ y in Ici (0 : ℝ), F_enn y := by
      rw [← Measure.restrict_congr_set Ioi_ae_eq_Ici]
      exact setLIntegral_congr_fun measurableSet_Ioi fun y hy ↦ by
        rw [Real.eNorm_eq_ofReal (mul_nonneg (Real.exp_pos _).le (hk_nonneg y hy))]
        simp [F_enn, K₀, hy]
    rw [Measure.restrict_congr_set Ioi_ae_eq_Ici.symm, heq_f]
    by_contra htop; rw [not_lt, top_le_iff] at htop
    rw [htop, ENNReal.top_mul (ENNReal.ofReal_pos.mpr hℓ_lap_pos).ne'] at htonelli
    exact ENNReal.ofReal_ne_top htonelli
  rw [← realLaplaceTransform_halfLineConv hk_int hℓ_int, ← realLaplaceTransform_const_one hs,
    realLaplaceTransform_def, realLaplaceTransform_def]
  exact setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ by rw [hconv t ht]

private lemma halfLineConvIter_const_mul (η : ℝ) (ℓ : ℝ → ℝ) :
    ∀ (n : ℕ) (t : ℝ),
      halfLineConvIter (fun s ↦ η * ℓ s) n t = η ^ (n + 1) * halfLineConvIter ℓ n t
  | 0, t => by by_cases ht : t ∈ Ici (0 : ℝ) <;> simp [halfLineConvIter_zero, ht]
  | n + 1, t => by
    simp only [halfLineConvIter_succ]
    rw [halfLineConv_congr (fun s _ ↦ halfLineConvIter_const_mul η ℓ n s) (fun _ _ ↦ rfl) t,
      halfLineConv_const_mul, halfLineConv_mul_const, ← mul_assoc, ← pow_succ]

private lemma halfLineDeconv_const_mul (η : ℝ) (ℓ : ℝ → ℝ) (t : ℝ) :
    halfLineDeconv (fun s ↦ η * ℓ s) t = η * scalarResolvent η ℓ t := by
  rw [halfLineDeconv_apply, scalarResolvent_apply, ← tsum_mul_left]
  refine tsum_congr fun n ↦ ?_
  have hp : (-1 : ℝ) ^ n * η ^ (n + 1) = η * (-η) ^ n := by
    rw [pow_succ', ← mul_assoc, mul_comm ((-1 : ℝ) ^ n) η, mul_assoc, ← mul_pow, neg_one_mul]
  rw [halfLineConvIter_const_mul]
  linear_combination hp * halfLineConvIter ℓ n t

private lemma halfLineConvIter_congr_Ioi {f₁ f₂ : ℝ → ℝ} (hf : EqOn f₁ f₂ (Ioi 0)) :
    ∀ n : ℕ, ∀ t > 0, halfLineConvIter f₁ n t = halfLineConvIter f₂ n t
  | 0, t, ht => by simp [halfLineConvIter_zero, indicator_of_mem (mem_Ici.mpr ht.le), hf ht]
  | n + 1, t, _ => by
    simp only [halfLineConvIter_succ]
    exact halfLineConv_congr_ae_Ioi
      (by filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
          exact halfLineConvIter_congr_Ioi hf n s hs)
      (by filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs; exact hf hs) t

private lemma integrableOn_Icc_const_mul_indicator_Ioi {f : ℝ → ℝ}
    (hf_loc : LocallyIntegrableOn f (Ici 0) volume) (η : ℝ) {T : ℝ} :
    IntegrableOn (fun s ↦ η * (Ioi 0).indicator f s) (Icc 0 T) volume :=
  ((((integrableOn_Icc_of_locallyIntegrableOn_Ici hf_loc).congr_set_ae Ioc_ae_eq_Icc).congr_fun
    (fun _ hs ↦ (indicator_of_mem (mem_Ioi.mpr hs.1) f).symm)
    measurableSet_Ioc).congr_set_ae Ioc_ae_eq_Icc.symm).const_mul η

private lemma ae_eq_scalarResolvent_of_volterra_Ioi {η : ℝ} (hη : 0 < η) {ℓ r : ℝ → ℝ}
    (hℓ_loc : LocallyIntegrableOn ℓ (Ici 0) volume)
    (hr_loc : LocallyIntegrableOn r (Ici 0) volume)
    (hℓ_cont : ContinuousOn ℓ (Ioi 0)) (hr_cont : ContinuousOn r (Ioi 0))
    (hvol : ∀ t > 0, r t + η * halfLineConv r ℓ t = ℓ t) :
    r =ᵐ[volume.restrict (Ici 0)] scalarResolvent η ℓ := by
  let L₀ : ℝ → ℝ := (Ioi 0).indicator ℓ
  let R₀ : ℝ → ℝ := (Ioi 0).indicator r
  let F : ℝ → ℝ := fun s ↦ η * L₀ s
  let G : ℝ → ℝ := fun s ↦ η * R₀ s
  have hF_m : Measurable F :=
    measurable_const.mul (measurable_indicator_Ioi_of_continuousOn hℓ_cont)
  have hG_m : Measurable G :=
    measurable_const.mul (measurable_indicator_Ioi_of_continuousOn hr_cont)
  have hF_i : ∀ T ≥ 0, IntegrableOn F (Icc 0 T) :=
    fun _ _ ↦ integrableOn_Icc_const_mul_indicator_Ioi hℓ_loc η
  have hG_i : ∀ T ≥ 0, IntegrableOn G (Icc 0 T) :=
    fun _ _ ↦ integrableOn_Icc_const_mul_indicator_Ioi hr_loc η
  have hGF : ∀ᵐ t ∂(volume.restrict (Ici 0)), G t + halfLineConv F G t = F t := by
    rw [← Measure.restrict_congr_set Ioi_ae_eq_Ici]
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have hconv_eq : halfLineConv F G t = η * (η * halfLineConv r ℓ t) := by
      rw [halfLineConv_comm, halfLineConv_const_mul, halfLineConv_mul_const]
      exact congrArg (fun x ↦ η * (η * x)) (halfLineConv_congr_ae_Ioi
        (by filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs; simp [R₀, hs])
        (by filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs; simp [L₀, hs]) t)
    rw [hconv_eq]; dsimp only [G, F, R₀, L₀]
    rw [indicator_of_mem ht, indicator_of_mem ht]
    linear_combination η * hvol t ht
  have huniq := ae_eq_sub_halfLineConv_halfLineDeconv hF_m hF_i hG_m hG_i hGF
  have hdeconv := ae_halfLineDeconv_add_conv_eq hF_m hF_i
  rw [← Measure.restrict_congr_set Ioi_ae_eq_Ici] at huniq hdeconv ⊢
  filter_upwards [ae_restrict_mem measurableSet_Ioi, huniq, hdeconv] with t ht hu hd
  have hG_eq : G t = halfLineDeconv F t := by linarith
  have hres_eq : scalarResolvent η L₀ t = scalarResolvent η ℓ t := by
    rw [scalarResolvent_apply, scalarResolvent_apply]
    exact tsum_congr fun n ↦ congrArg ((-η) ^ n * ·)
      (halfLineConvIter_congr_Ioi (fun _ hs ↦ indicator_of_mem hs ℓ) n t ht)
  rw [show G t = η * r t by simp [G, R₀, ht], halfLineDeconv_const_mul η L₀ t, hres_eq] at hG_eq
  exact mul_left_cancel₀ hη.ne' hG_eq

/-- For $\ell \in (\mathcal{CM}) \cap L^1_{\mathrm{loc}}([0, \infty))$ and $\eta > 0$, there is a
completely monotone representative $r \in (\mathcal{CM}) \cap L^1_{\mathrm{loc}}([0, \infty))$ of
`scalarResolvent η ℓ` solving $r(t) + \eta (r * \ell)(t) = \ell(t)$ for all $t > 0$, with
$\widehat{r}(s) = \widehat{\ell}(s) / (1 + \eta \widehat{\ell}(s))$ for all $s > 0$. -/
theorem exists_cm_scalarResolvent_of_cm {ℓ : ℝ → ℝ}
    (hℓ_cm : TauCeti.IsCompletelyMonotoneOnIoi ℓ)
    (hℓ_loc : LocallyIntegrableOn ℓ (Ici 0) volume) {η : ℝ} (hη : 0 < η) :
    ∃ r : ℝ → ℝ, TauCeti.IsCompletelyMonotoneOnIoi r ∧
      LocallyIntegrableOn r (Ici 0) volume ∧
      (∀ t > 0, r t + η * halfLineConv r ℓ t = ℓ t) ∧
      (r =ᵐ[volume.restrict (Ici 0)] scalarResolvent η ℓ) ∧
      ∀ s > 0, realLaplaceTransform r s =
        realLaplaceTransform ℓ s / (1 + η * realLaplaceTransform ℓ s) := by
  by_cases hzero : ∀ t > 0, ℓ t = 0
  · exact ⟨0, (TauCeti.isCompletelyMonotone_const le_rfl).isCompletelyMonotoneOnIoi,
      locallyIntegrableOn_const 0, fun t ht ↦ by simp [hzero t ht],
      ae_eq_scalarResolvent_of_volterra_Ioi hη hℓ_loc (locallyIntegrableOn_const 0)
        hℓ_cm.contDiffOn.continuousOn continuousOn_const fun t ht ↦ by simp [hzero t ht],
      fun s _ ↦ by simp [realLaplaceTransform_eq_zero_of_forall_Ioi hzero s]⟩
  push Not at hzero
  rcases hzero with ⟨t₀, ht₀, hne⟩
  have hℓ_pos : ∃ t > 0, 0 < ℓ t := ⟨t₀, ht₀, lt_of_le_of_ne (hℓ_cm.nonneg ht₀) (Ne.symm hne)⟩
  have hℓ_anti := antitoneOn_of_isCompletelyMonotoneOnIoi hℓ_cm
  obtain ⟨g, hg, hg_eq⟩ :=
    TauCeti.isStieltjesFunction_iff_exists_isCompleteBernsteinFunction_eqOn_inv.mp
      (isStieltjesFunction_realLaplaceTransform_of_cm hℓ_cm hℓ_loc)
  have hS_res : TauCeti.IsStieltjesFunction
      (fun s ↦ realLaplaceTransform ℓ s / (1 + η * realLaplaceTransform ℓ s)) := by
    refine ((TauCeti.isCompleteBernsteinFunction_const hη.le).add
      hg).isStieltjesFunction_inv.congr fun s (hs : 0 < s) ↦ ?_
    have hpos_s := realLaplaceTransform_pos_of_antitoneOn hℓ_loc
      (fun _ ht ↦ hℓ_cm.nonneg ht) hℓ_anti hℓ_pos hs
    have hden : 0 < 1 + η * realLaplaceTransform ℓ s := by positivity
    dsimp only [Pi.add_apply]; rw [hg_eq hs]; field_simp [hpos_s.ne', hden.ne']; ring
  have hℓ_zero := tendsto_realLaplaceTransform_atTop_zero_of_antitoneOn hℓ_loc
    (fun _ ht ↦ hℓ_cm.nonneg ht) hℓ_anti
  have hS_res0 : Tendsto (fun s ↦ realLaplaceTransform ℓ s / (1 + η * realLaplaceTransform ℓ s))
      atTop (𝓝 0) := by
    have hdiv := hℓ_zero.div (tendsto_const_nhds.add (hℓ_zero.const_mul η) :
      Tendsto (fun s ↦ 1 + η * realLaplaceTransform ℓ s) atTop (𝓝 (1 + η * 0))) (by norm_num)
    rw [zero_div] at hdiv; exact hdiv
  obtain ⟨r, hr_cm, hr_loc, hr_int, hr_lap⟩ :=
    exists_cm_laplace_of_isStieltjesFunction_tendsto_zero hS_res hS_res0
  have hℓ_int := fun {s : ℝ} (hs : 0 < s) ↦ integrableOn_exp_neg_mul_of_antitoneOn hℓ_loc
    (fun _ ht ↦ hℓ_cm.nonneg ht) hℓ_anti hs
  have hvol : ∀ t > 0, r t + η * halfLineConv r ℓ t = ℓ t := fun t ht ↦
    eqOn_Ioi_of_realLaplaceTransform_eq (f := fun t ↦ r t + η * halfLineConv r ℓ t)
      (hr_cm.contDiffOn.continuousOn.add
        (continuousOn_const.mul (continuousOn_halfLineConv_Ioi_of_cm hr_loc hℓ_loc hr_cm hℓ_cm)))
      hℓ_cm.contDiffOn.continuousOn
      (IntegrableOn.congr_fun
        ((hr_int 1 zero_lt_one).add ((integrableOn_exp_neg_mul_halfLineConv (hr_int 1 zero_lt_one)
          (hℓ_int zero_lt_one)).const_mul η))
        (fun _ _ ↦ by dsimp only [Pi.add_apply]; ring) measurableSet_Ioi)
      (hℓ_int zero_lt_one) (fun s hs ↦ by
        have hs0 : 0 < s := zero_lt_one.trans_le hs
        have hrs := hr_int s hs0
        have hℓs := hℓ_int hs0
        have hLHS : realLaplaceTransform (fun t ↦ r t + η * halfLineConv r ℓ t) s =
            realLaplaceTransform r s + η * realLaplaceTransform (halfLineConv r ℓ) s := by
          have hfn : (fun t ↦ Real.exp (-s * t) * (r t + η * halfLineConv r ℓ t)) =
              fun t ↦ Real.exp (-s * t) * r t + η * (Real.exp (-s * t) * halfLineConv r ℓ t) := by
            ext; ring
          rw [realLaplaceTransform_def, hfn,
            integral_add hrs ((integrableOn_exp_neg_mul_halfLineConv hrs hℓs).const_mul η),
            integral_const_mul, realLaplaceTransform_def, realLaplaceTransform_def]
        have hpos_s := realLaplaceTransform_pos_of_antitoneOn hℓ_loc
          (fun _ h ↦ hℓ_cm.nonneg h) hℓ_anti hℓ_pos hs0
        have hden : 1 + η * realLaplaceTransform ℓ s ≠ 0 := by positivity
        rw [hLHS, realLaplaceTransform_halfLineConv hrs hℓs, hr_lap s hs0]; field_simp [hden]) ht
  exact ⟨r, hr_cm, hr_loc, hvol, ae_eq_scalarResolvent_of_volterra_Ioi hη hℓ_loc hr_loc
    hℓ_cm.contDiffOn.continuousOn hr_cm.contDiffOn.continuousOn hvol, hr_lap⟩

/-! ### 3. Riemann–Liouville Fractional Power Kernel $g_\beta$ -/

/-- Strict positivity of $g_\beta(t)$ for $\beta > 0$ and $t > 0$. -/
theorem rlKernel_pos {β t : ℝ} (hβ : 0 < β) (ht : 0 < t) : 0 < rlKernel β t := by
  rw [rlKernel_apply]
  exact div_pos (Real.rpow_pos_of_pos ht _) (Real.Gamma_pos_of_pos hβ)

/-- Nonnegativity of $g_\beta(t)$ for $\beta > 0$ and $t > 0$. -/
theorem rlKernel_nonneg {β t : ℝ} (hβ : 0 < β) (ht : 0 < t) : 0 ≤ rlKernel β t :=
  (rlKernel_pos hβ ht).le

/-- Complete monotonicity of the Riemann–Liouville kernel $g_\beta$ on $(0, \infty)$ for
$0 < \beta \le 1$. -/
theorem isCompletelyMonotoneOnIoi_rlKernel {β : ℝ} (hβ₀ : 0 < β) (hβ₁ : β ≤ 1) :
    TauCeti.IsCompletelyMonotoneOnIoi (rlKernel β) :=
  ((TauCeti.isCompletelyMonotoneOnIoi_rpow_neg (sub_nonneg.mpr hβ₁)).smul
    (inv_nonneg.mpr (Real.Gamma_pos_of_pos hβ₀).le)).congr fun _ _ ↦ by
      simp only [Pi.smul_apply, smul_eq_mul, rlKernel_apply, neg_sub]; ring

/-- For $\beta < 1$, $\lim_{t \to \infty} g_\beta(t) = 0$. -/
theorem tendsto_rlKernel_atTop_zero {β : ℝ} (hβ₁ : β < 1) :
    Tendsto (rlKernel β) atTop (𝓝 0) := by
  rw [rlKernel_def]
  simpa using (tendsto_rpow_neg_atTop (sub_pos.mpr hβ₁)).div_const (Real.Gamma β)

/-- Exponentially damped $L^1(0, \infty)$ integrability of $g_\beta$ for $\beta, s > 0$. -/
theorem integrableOn_exp_neg_mul_rlKernel {β s : ℝ} (hβ : 0 < β) (hs : 0 < s) :
    IntegrableOn (fun t ↦ Real.exp (-s * t) * rlKernel β t) (Ioi 0) volume := by
  have hscale : IntegrableOn (fun t : ℝ ↦ Real.exp (-s * t) * (s * t) ^ (β - 1)) (Ioi 0) :=
    ((integrableOn_Ioi_comp_mul_left_iff (fun u : ℝ ↦ Real.exp (-u) * u ^ (β - 1)) 0 hs).mpr
      (by simpa [mul_zero] using Real.GammaIntegral_convergent hβ)).congr_fun
      (fun _ _ ↦ by dsimp only; rw [neg_mul]) measurableSet_Ioi
  refine IntegrableOn.congr_fun (hscale.const_mul (s ^ (-(β - 1)) / Real.Gamma β))
    (fun t ht ↦ ?_) measurableSet_Ioi
  have hs_c : s ^ (-(β - 1)) * s ^ (β - 1) = 1 := by
    rw [← Real.rpow_add hs, neg_add_cancel, Real.rpow_zero]
  rw [rlKernel_apply, Real.mul_rpow hs.le (mem_Ioi.mp ht).le]
  linear_combination (Real.exp (-s * t) * t ^ (β - 1) / Real.Gamma β) * hs_c

/-- Local integrability of $g_\beta$ on $[0, \infty)$ for all $\beta > 0$. -/
theorem locallyIntegrableOn_rlKernel {β : ℝ} (hβ : 0 < β) :
    LocallyIntegrableOn (rlKernel β) (Ici 0) volume :=
  locallyIntegrableOn_of_continuousOn_integrableOn_exp
    (by rw [rlKernel_def]
        exact (ContinuousOn.rpow_const continuousOn_id
          fun _ (ht : _ ∈ Ioi (0 : ℝ)) ↦ Or.inl ht.ne').div_const _)
    (fun _ ht ↦ rlKernel_nonneg hβ ht) (integrableOn_exp_neg_mul_rlKernel hβ zero_lt_one)

/-- Unilateral real Laplace transform $\mathcal{L}_{\mathbb{R}}\{g_\beta\}(s) = s^{-\beta}$ for
$\beta > 0$ and $s > 0$. -/
theorem realLaplaceTransform_rlKernel {β s : ℝ} (hβ : 0 < β) (hs : 0 < s) :
    realLaplaceTransform (rlKernel β) s = s ^ (-β) := by
  have heq : (fun t : ℝ ↦ Real.exp (-s * t) * rlKernel β t) =
      fun t ↦ (Real.Gamma β)⁻¹ * (t ^ (β - 1) * Real.exp (-(s * t))) := by
    ext t; rw [rlKernel_apply, neg_mul]; ring
  rw [realLaplaceTransform_def, heq, integral_const_mul,
    Real.integral_rpow_mul_exp_neg_mul_Ioi hβ hs, one_div, Real.inv_rpow hs.le,
    Real.rpow_neg hs.le]
  have hG : Real.Gamma β ≠ 0 := (Real.Gamma_pos_of_pos hβ).ne'
  field_simp [hG]

/-- Classical Abel–Sonine pair $(g_{1 - \alpha}, g_\alpha) \in (\mathcal{PC})$ for
$0 < \alpha < 1$. -/
theorem isPCKernelPair_rlKernel {α : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1) :
    IsPCKernelPair (rlKernel (1 - α)) (rlKernel α) := by
  have h1α : 0 < 1 - α := sub_pos.mpr hα₁
  refine isPCKernelPair_of_cm_laplace_mul_eq
    (isCompletelyMonotoneOnIoi_rlKernel h1α (by linarith))
    (isCompletelyMonotoneOnIoi_rlKernel hα₀ hα₁.le)
    (locallyIntegrableOn_rlKernel h1α) (locallyIntegrableOn_rlKernel hα₀) fun s hs ↦ ?_
  rw [realLaplaceTransform_rlKernel h1α hs, realLaplaceTransform_rlKernel hα₀ hs,
    ← Real.rpow_add hs, show -(1 - α) + -α = -1 by ring, Real.rpow_neg_one, one_div]

/-- For $0 < \alpha < 1$, $g_{1 - \alpha}$ is a $(\mathcal{PC})$ kernel. -/
theorem isPCKernel_rlKernel {α : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1) :
    IsPCKernel (rlKernel (1 - α)) :=
  isPCKernel_iff.mpr ⟨rlKernel α, isPCKernelPair_rlKernel hα₀ hα₁⟩

/-! ### 4. Nonlinear Laplace Composition Lemma and Counterexample -/

/-- Low-frequency Abelian vanishing $\lim_{\mu \to 0^+} \mu \widehat{g}(\mu) = 0$ for
$g \in L^1_{\mathrm{loc}}([0, \infty))$ nonnegative and nonincreasing on $(0, \infty)$ with
$\lim_{t \to \infty} g(t) = 0$. -/
theorem tendsto_mul_realLaplaceTransform_nhdsGT_zero_of_tendsto_zero {g : ℝ → ℝ}
    (hg_loc : LocallyIntegrableOn g (Ici 0) volume) (hg_nonneg : ∀ t > 0, 0 ≤ g t)
    (hg_anti : AntitoneOn g (Ioi 0)) (hg_zero : Tendsto g atTop (𝓝 0)) :
    Tendsto (fun μ ↦ μ * realLaplaceTransform g μ) (𝓝[>] 0) (𝓝 0) := by
  refine Metric.tendsto_nhds.mpr fun ε hε ↦ ?_
  rcases eventually_atTop.mp (Metric.tendsto_nhds.mp hg_zero (ε / 2) (half_pos hε)) with ⟨T₀, hT₀⟩
  let T : ℝ := max T₀ 1
  have hT_pos : 0 < T := lt_of_lt_of_le zero_lt_one (le_max_right T₀ 1)
  have hg_le : ∀ t ∈ Ioi T, g t ≤ ε / 2 := fun t ht ↦ by
    have hd := hT₀ t ((le_max_left T₀ 1).trans ht.le)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (hg_nonneg t (hT_pos.trans ht))] at hd
    exact hd.le
  let IT : ℝ := ∫ t in Ioc 0 T, g t
  have hIT_nn : 0 ≤ IT := setIntegral_nonneg measurableSet_Ioc fun t ht ↦ hg_nonneg t ht.1
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff]
  refine ⟨ε / (2 * (IT + 1)), by positivity, fun μ hμ_dist (hμ : 0 < μ) ↦ ?_⟩
  rw [Real.dist_eq, sub_zero, abs_of_pos hμ] at hμ_dist
  have hint := integrableOn_exp_neg_mul_of_antitoneOn hg_loc hg_nonneg hg_anti hμ
  have hsplit : realLaplaceTransform g μ =
      (∫ t in Ioc 0 T, Real.exp (-μ * t) * g t) + ∫ t in Ioi T, Real.exp (-μ * t) * g t := by
    rw [realLaplaceTransform_def, ← Ioc_union_Ioi_eq_Ioi hT_pos.le]
    exact setIntegral_union (Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi
      (hint.mono_set Ioc_subset_Ioi_self) (hint.mono_set (Ioi_subset_Ioi hT_pos.le))
  have hpart1 : ∫ t in Ioc 0 T, Real.exp (-μ * t) * g t ≤ IT :=
    setIntegral_mono_on (hint.mono_set Ioc_subset_Ioi_self)
      ((integrableOn_Icc_of_locallyIntegrableOn_Ici hg_loc).mono_set Ioc_subset_Icc_self)
      measurableSet_Ioc fun t ht ↦ mul_le_of_le_one_left (hg_nonneg t ht.1)
        (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (by linarith) ht.1.le))
  have hpart2 : ∫ t in Ioi T, Real.exp (-μ * t) * g t ≤ (ε / 2) / μ := by
    have hexp_i : IntegrableOn (fun t ↦ Real.exp (-μ * t) * (ε / 2)) (Ioi 0) volume :=
      (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hμ) 0).mul_const (ε / 2)
    have hval : ∫ t in Ioi 0, Real.exp (-μ * t) * (ε / 2) = (ε / 2) / μ := by
      rw [integral_mul_const, integral_exp_mul_Ioi (neg_lt_zero.mpr hμ) 0]
      simp only [mul_zero, Real.exp_zero]; field_simp [hμ.ne']
    exact ((setIntegral_mono_on (hint.mono_set (Ioi_subset_Ioi hT_pos.le))
      (hexp_i.mono_set (Ioi_subset_Ioi hT_pos.le)) measurableSet_Ioi fun t ht ↦
        mul_le_mul_of_nonneg_left (hg_le t ht) (Real.exp_pos _).le).trans
      (setIntegral_mono_set hexp_i
        (ae_restrict_of_forall_mem measurableSet_Ioi fun _ _ ↦ by positivity)
        (Eventually.of_forall fun _ hx ↦ hT_pos.trans hx))).trans_eq hval
  have hnn : 0 ≤ μ * realLaplaceTransform g μ :=
    mul_nonneg hμ.le (realLaplaceTransform_nonneg_of_nonneg hg_nonneg μ)
  have hbound : μ * realLaplaceTransform g μ ≤ μ * IT + ε / 2 :=
    (mul_le_mul_of_nonneg_left
      (by linarith [hsplit, hpart1, hpart2] : realLaplaceTransform g μ ≤ IT + (ε / 2) / μ)
      hμ.le).trans_eq (by field_simp [hμ.ne'])
  have hμIT : μ * IT < ε / 2 := by
    nlinarith [(lt_div_iff₀ (by positivity : (0 : ℝ) < 2 * (IT + 1))).mp hμ_dist]
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hnn]
  linarith

private lemma im_stieltjesExtension_zero_const_ne_zero {μ : Measure ℝ≥0} {a : ℝ≥0}
    (hμ : Integrable TauCeti.stieltjesWeight μ) (hdata : ¬ (a = 0 ∧ μ = 0))
    {z : ℂ} (hz : z ∈ slitPlane) (him : z.im ≠ 0) :
    (TauCeti.stieltjesExtension μ a 0 z).im ≠ 0 := fun h0 ↦ hdata <| by
  have hz0 : normSq z ≠ 0 := normSq_eq_zero.not.mpr (slitPlane_ne_zero hz)
  have hpos (x : ℝ≥0) : 0 < (normSq (z + ((x : ℝ) : ℂ)))⁻¹ :=
    inv_pos.mpr ((normSq_nonneg _).lt_of_ne' fun hzx ↦
      him (by simpa using congrArg Complex.im (normSq_eq_zero.mp hzx)))
  have hint : Integrable (fun x : ℝ≥0 ↦ (normSq (z + ((x : ℝ) : ℂ)))⁻¹) μ :=
    ((TauCeti.integrable_inv_add_of_mem_slitPlane hμ hz).im.const_mul (-z.im⁻¹)).congr
      (Eventually.of_forall fun _ ↦ by
        simp only [RCLike.im_to_complex, inv_im, add_im, ofReal_im, add_zero]; field_simp)
  rw [TauCeti.im_stieltjesExtension hμ, mul_eq_zero, neg_eq_zero, or_iff_right him] at h0
  have hI := integral_nonneg (μ := μ) fun x ↦ (hpos x).le
  have ha : 0 ≤ (a : ℝ) / normSq z := div_nonneg a.coe_nonneg (normSq_nonneg z)
  refine ⟨?_, TauCeti.MeasureTheory.measure_eq_zero_of_integral_eq_zero_of_ae_pos
    (Eventually.of_forall hpos) hint (by linarith)⟩
  have ha0 : (a : ℝ) / normSq z = 0 := by linarith
  rw [div_eq_zero_iff, or_iff_left hz0] at ha0
  exact_mod_cast ha0

private lemma representsStieltjes_not_zero_of_pos {μ : Measure ℝ≥0} {a b : ℝ≥0} {S : ℝ → ℝ}
    (hrep : TauCeti.RepresentsStieltjes μ a b S) (hpos : 0 < S 1) :
    ¬ (a = 0 ∧ b = 0 ∧ μ = 0) := by
  rintro ⟨rfl, rfl, rfl⟩
  have h1 := hrep.stieltjesExtension_ofReal zero_lt_one
  rw [(TauCeti.stieltjesExtension_eq_zero_iff hrep.integrable_weight
    (ofReal_mem_slitPlane.mpr zero_lt_one)).mpr ⟨rfl, rfl, rfl⟩] at h1
  exact hpos.ne' (ofReal_eq_zero.mp h1.symm)

private lemma isStieltjesFunction_mul_comp_of_isStieltjesFunction {Sf Sg : ℝ → ℝ}
    (hSf_st : TauCeti.IsStieltjesFunction Sf) (hSg_st : TauCeti.IsStieltjesFunction Sg)
    (hSf_zero : Tendsto Sf atTop (𝓝 0))
    (hSf_pos : ∀ s > 0, 0 < Sf s) (hSg_pos : ∀ s > 0, 0 < Sg s) :
    TauCeti.IsStieltjesFunction (fun s ↦ Sf s * Sg (Sf s)) := by
  obtain ⟨af, bf, μf, hrep_f⟩ := TauCeti.isStieltjesFunction_iff.mp hSf_st
  obtain rfl := representsStieltjes_const_eq_zero_of_tendsto_zero hrep_f hSf_zero
  have hμf := hrep_f.integrable_weight
  have hdata_f : ¬ (af = 0 ∧ μf = 0) := fun ⟨ha, hμ⟩ ↦
    representsStieltjes_not_zero_of_pos hrep_f (hSf_pos 1 zero_lt_one) ⟨ha, rfl, hμ⟩
  let Ef : ℂ → ℂ := TauCeti.stieltjesExtension μf af 0
  have hEf_ne : ∀ z ∈ slitPlane, Ef z ≠ 0 := fun z hz h0 ↦
    let ⟨ha, _, hμ0⟩ := (TauCeti.stieltjesExtension_eq_zero_iff hμf hz).mp h0; hdata_f ⟨ha, hμ0⟩
  let Φ₁ : ℂ → ℂ := fun z ↦ (Ef z)⁻¹
  have hΦ₁_maps : MapsTo Φ₁ slitPlane slitPlane := fun z hz ↦ by
    rcases eq_or_ne z.im 0 with him0 | him_ne
    · have hz_re : 0 < z.re := (mem_slitPlane_iff.mp hz).resolve_right (not_not.mpr him0)
      have hEf_z : Ef z = (Sf z.re : ℂ) :=
        (ext rfl (by simpa using him0) : z = (z.re : ℂ)) ▸ hrep_f.stieltjesExtension_ofReal hz_re
      dsimp only [Φ₁]; rw [hEf_z, ← ofReal_inv]
      exact ofReal_mem_slitPlane.mpr (inv_pos.mpr (hSf_pos z.re hz_re))
    · refine mem_slitPlane_iff.mpr (Or.inr ?_)
      dsimp only [Φ₁]; rw [inv_im]
      exact div_ne_zero (neg_ne_zero.mpr (im_stieltjesExtension_zero_const_ne_zero hμf hdata_f
        hz him_ne)) (normSq_eq_zero.not.mpr (hEf_ne z hz))
  have hΦ₁_uhp : ∀ z ∈ UpperHalfPlane.upperHalfPlaneSet,
      Φ₁ z ∈ UpperHalfPlane.upperHalfPlaneSet := fun z hz ↦ by
    have hz_im : 0 < z.im := hz
    have hz_slit : z ∈ slitPlane := mem_slitPlane_iff.mpr (Or.inr hz_im.ne')
    have hEf_lt : (Ef z).im < 0 := lt_of_le_of_ne
      (nonpos_of_mul_nonpos_right
        (TauCeti.im_mul_im_stieltjesExtension_nonpos μf af 0 z) hz_im)
      (im_stieltjesExtension_zero_const_ne_zero hμf hdata_f hz_slit hz_im.ne')
    change 0 < (Φ₁ z).im; dsimp only [Φ₁]; rw [inv_im]
    exact div_pos (neg_pos.mpr hEf_lt) (normSq_pos.mpr (hEf_ne z hz_slit))
  obtain ⟨aH, bH, μH, hrep_H⟩ := TauCeti.isStieltjesFunction_iff.mp hSg_st.comp_inv_div
  have hμH := hrep_H.integrable_weight
  have hdata_H := representsStieltjes_not_zero_of_pos hrep_H
    (by simpa using hSg_pos 1 zero_lt_one)
  let Ψ : ℂ → ℂ := TauCeti.stieltjesExtension μH aH bH
  let F : ℂ → ℂ := fun z ↦ (Ψ (Φ₁ z))⁻¹
  have hF_an : AnalyticOnNhd ℂ F slitPlane :=
    ((TauCeti.analyticOnNhd_stieltjesExtension).comp
      ((TauCeti.analyticOnNhd_stieltjesExtension).inv hEf_ne) hΦ₁_maps).inv fun z hz ↦
      fun h0 ↦ hdata_H ((TauCeti.stieltjesExtension_eq_zero_iff hμH (hΦ₁_maps hz)).mp h0)
  let φ_real : ℝ → ℝ := fun s ↦ (Sf s * Sg (Sf s))⁻¹
  have hF_real : ∀ s : ℝ, 0 < s → F s = (φ_real s : ℂ) := fun s hs ↦ by
    have hΦs : Φ₁ s = (((Sf s)⁻¹ : ℝ) : ℂ) := by
      dsimp only [Φ₁, Ef]; rw [hrep_f.stieltjesExtension_ofReal hs, ← ofReal_inv]
    dsimp only [F, φ_real, Ψ]
    rw [hΦs, hrep_H.stieltjesExtension_ofReal (inv_pos.mpr (hSf_pos s hs)), ← ofReal_inv]
    congr 1; change (Sg ((Sf s)⁻¹)⁻¹ / (Sf s)⁻¹)⁻¹ = (Sf s * Sg (Sf s))⁻¹
    rw [inv_inv, div_inv_eq_mul, mul_comm]
  have hF_im : ∀ z ∈ UpperHalfPlane.upperHalfPlaneSet, 0 ≤ (F z).im := fun z hz ↦ by
    have hw_uhp : 0 < (Φ₁ z).im := hΦ₁_uhp z hz
    have hΨ_le : (Ψ (Φ₁ z)).im ≤ 0 := nonpos_of_mul_nonpos_right
      (TauCeti.im_mul_im_stieltjesExtension_nonpos μH aH bH (Φ₁ z)) hw_uhp
    dsimp only [F]; rw [inv_im]; exact div_nonneg (neg_nonneg.mpr hΨ_le) (normSq_nonneg _)
  obtain ⟨B, hB_cbf, hB_eq⟩ := TauCeti.exists_isCompleteBernsteinFunction_eqOn_of_analyticOnNhd
    hF_an hF_real hF_im fun s hs ↦
      inv_nonneg.mpr (mul_nonneg (hSf_pos s hs).le (hSg_pos (Sf s) (hSf_pos s hs)).le)
  refine hB_cbf.isStieltjesFunction_inv.congr fun s (hs : 0 < s) ↦ ?_
  dsimp only; rw [hB_eq hs]; dsimp only [φ_real]; rw [inv_inv]

/-- Nonlinear Laplace composition on $(\mathcal{CM}) \cap L^1_{\mathrm{loc}}([0, \infty))$: if
$f, g \in (\mathcal{CM}) \cap L^1_{\mathrm{loc}}([0, \infty))$ and $\lim_{t \to \infty} g(t) = 0$,
then there exists $h \in (\mathcal{CM}) \cap L^1_{\mathrm{loc}}([0, \infty))$ such that
$\widehat{h}(s) = \widehat{f}(s)\,\widehat{g}(\widehat{f}(s))$ for all $s > 0$. -/
theorem exists_cm_laplace_comp_of_tendsto_zero {f g : ℝ → ℝ}
    (hf_loc : LocallyIntegrableOn f (Ici 0) volume)
    (hg_loc : LocallyIntegrableOn g (Ici 0) volume)
    (hf_cm : TauCeti.IsCompletelyMonotoneOnIoi f)
    (hg_cm : TauCeti.IsCompletelyMonotoneOnIoi g)
    (hg_zero : Tendsto g atTop (𝓝 0)) :
    ∃ h : ℝ → ℝ, LocallyIntegrableOn h (Ici 0) volume ∧
      TauCeti.IsCompletelyMonotoneOnIoi h ∧
      ∀ s > 0, realLaplaceTransform h s =
        realLaplaceTransform f s * realLaplaceTransform g (realLaplaceTransform f s) := by
  by_cases hf0 : ∀ t > 0, f t = 0
  · exact ⟨0, locallyIntegrableOn_const 0,
      (TauCeti.isCompletelyMonotone_const le_rfl).isCompletelyMonotoneOnIoi,
      fun s _ ↦ by simp [realLaplaceTransform_eq_zero_of_forall_Ioi hf0 s]⟩
  by_cases hg0 : ∀ t > 0, g t = 0
  · exact ⟨0, locallyIntegrableOn_const 0,
      (TauCeti.isCompletelyMonotone_const le_rfl).isCompletelyMonotoneOnIoi, fun s _ ↦ by
        simp [realLaplaceTransform_eq_zero_of_forall_Ioi hg0 (realLaplaceTransform f s)]⟩
  push Not at hf0 hg0
  rcases hf0 with ⟨tf, htf, hftf⟩
  rcases hg0 with ⟨tg, htg, hgtg⟩
  have hf_anti := antitoneOn_of_isCompletelyMonotoneOnIoi hf_cm
  have hg_anti := antitoneOn_of_isCompletelyMonotoneOnIoi hg_cm
  have hSf_pos : ∀ s > 0, 0 < realLaplaceTransform f s := fun s hs ↦
    realLaplaceTransform_pos_of_antitoneOn hf_loc (fun _ ht ↦ hf_cm.nonneg ht) hf_anti
      ⟨tf, htf, lt_of_le_of_ne (hf_cm.nonneg htf) (Ne.symm hftf)⟩ hs
  have hSg_pos : ∀ s > 0, 0 < realLaplaceTransform g s := fun s hs ↦
    realLaplaceTransform_pos_of_antitoneOn hg_loc (fun _ ht ↦ hg_cm.nonneg ht) hg_anti
      ⟨tg, htg, lt_of_le_of_ne (hg_cm.nonneg htg) (Ne.symm hgtg)⟩ hs
  have hSf_zero := tendsto_realLaplaceTransform_atTop_zero_of_antitoneOn hf_loc
    (fun _ ht ↦ hf_cm.nonneg ht) hf_anti
  obtain ⟨h, hh_cm, hh_loc, -, hh_lap⟩ := exists_cm_laplace_of_isStieltjesFunction_tendsto_zero
    (isStieltjesFunction_mul_comp_of_isStieltjesFunction
      (isStieltjesFunction_realLaplaceTransform_of_cm hf_cm hf_loc)
      (isStieltjesFunction_realLaplaceTransform_of_cm hg_cm hg_loc) hSf_zero hSf_pos hSg_pos)
    ((tendsto_mul_realLaplaceTransform_nhdsGT_zero_of_tendsto_zero hg_loc
      (fun _ ht ↦ hg_cm.nonneg ht) hg_anti hg_zero).comp
      (tendsto_nhdsWithin_iff.mpr ⟨hSf_zero, (eventually_gt_atTop 0).mono hSf_pos⟩))
  exact ⟨h, hh_loc, hh_cm, hh_lap⟩

/-- Unilateral real Laplace transform $\mathcal{L}_{\mathbb{R}}\{\mathrm{e}^{-\cdot}\}(s) =
1 / (s + 1)$ for $s > -1$. -/
theorem realLaplaceTransform_exp_neg {s : ℝ} (hs : -1 < s) :
    realLaplaceTransform (fun t ↦ Real.exp (-t)) s = 1 / (s + 1) := by
  have heq : (fun t : ℝ ↦ Real.exp (-s * t) * Real.exp (-t)) =
      fun t ↦ Real.exp (-(s + 1) * t) := by
    ext t; rw [← Real.exp_add]; congr 1; ring
  rw [realLaplaceTransform_def, heq, integral_exp_mul_Ioi (by linarith : -(s + 1) < 0) 0]
  have h1 : s + 1 ≠ 0 := by linarith
  have h2 : -(s + 1) ≠ 0 := by linarith
  simp only [mul_zero, Real.exp_zero]; field_simp [h1, h2]

/-- Counterexample when $\lim_{t \to \infty} g(t) \ne 0$: $f(t) = \mathrm{e}^{-t}$ and
$g(t) = 1$ both lie in $(\mathcal{CM}) \cap L^1_{\mathrm{loc}}([0, \infty))$, yet there is no
function $h \colon \mathbb{R} \to \mathbb{R}$ (in particular no $h \in (\mathcal{CM})$) satisfying
$\widehat{h}(s) = \widehat{f}(s)\,\widehat{g}(\widehat{f}(s))$ for all $s > 0$. -/
theorem not_exists_laplace_comp_exp_const_one :
    LocallyIntegrableOn (fun t : ℝ ↦ Real.exp (-t)) (Ici 0) volume ∧
      LocallyIntegrableOn (fun _ : ℝ ↦ (1 : ℝ)) (Ici 0) volume ∧
      TauCeti.IsCompletelyMonotoneOnIoi (fun t : ℝ ↦ Real.exp (-t)) ∧
      TauCeti.IsCompletelyMonotoneOnIoi (fun _ : ℝ ↦ (1 : ℝ)) ∧
      (¬ ∃ h : ℝ → ℝ, ∀ s > 0, realLaplaceTransform h s =
        realLaplaceTransform (fun t ↦ Real.exp (-t)) s *
          realLaplaceTransform (fun _ ↦ (1 : ℝ))
            (realLaplaceTransform (fun t ↦ Real.exp (-t)) s)) ∧
      (¬ ∃ h : ℝ → ℝ, TauCeti.IsCompletelyMonotoneOnIoi h ∧
        ∀ s > 0, realLaplaceTransform h s =
          realLaplaceTransform (fun t ↦ Real.exp (-t)) s *
            realLaplaceTransform (fun _ ↦ (1 : ℝ))
              (realLaplaceTransform (fun t ↦ Real.exp (-t)) s)) := by
  have hno : ¬ ∃ h : ℝ → ℝ, ∀ s > 0, realLaplaceTransform h s =
      realLaplaceTransform (fun t ↦ Real.exp (-t)) s *
        realLaplaceTransform (fun _ ↦ (1 : ℝ))
          (realLaplaceTransform (fun t ↦ Real.exp (-t)) s) := by
    rintro ⟨h, hh⟩
    have h_eq1 : ∀ s > 0, realLaplaceTransform h s = 1 := fun s hs ↦ by
      rw [hh s hs, realLaplaceTransform_exp_neg (by linarith : (-1 : ℝ) < s),
        realLaplaceTransform_const_one (by positivity : (0 : ℝ) < 1 / (s + 1))]
      field_simp [(by linarith : s + 1 ≠ 0)]
    have hlim0 := tendsto_realLaplaceTransform_atTop_zero_of_integrableOn
      (integrableOn_of_realLaplaceTransform_ne_zero
        (s := 1) (by rw [h_eq1 1 zero_lt_one]; exact one_ne_zero))
    exact zero_ne_one (tendsto_nhds_unique hlim0 (tendsto_const_nhds.congr'
      ((eventually_gt_atTop (0 : ℝ)).mono fun s hs ↦ (h_eq1 s hs).symm)))
  exact ⟨(Continuous.continuousOn (by fun_prop)).locallyIntegrableOn measurableSet_Ici,
    locallyIntegrableOn_const 1,
    by simpa using
      (TauCeti.isCompletelyMonotone_exp_neg_mul zero_le_one).isCompletelyMonotoneOnIoi,
    (TauCeti.isCompletelyMonotone_const zero_le_one).isCompletelyMonotoneOnIoi,
    hno, fun ⟨h, _, hh⟩ ↦ hno ⟨h, hh⟩⟩

end Papers.arxiv_2101_07323

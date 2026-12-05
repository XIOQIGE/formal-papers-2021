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

public import Papers.arxiv_2101_07323.UltraslowKernels
public import PaperLib.Analysis.SpecialFunctions.MittagLeffler

import PaperLib.Analysis.LaplaceTransform.LerchLaplaceUniqueness
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod
import Papers.arxiv_2101_07323.PCKernelLaplace

/-!
# Classical $(\mathcal{PC})$ Kernel Examples and Mittag-Leffler Identities

Explicit $(\mathcal{PC})$ Sonine kernel families, Laplace transforms, regular variation, and
counterexamples from Section 1 and Examples 3.4–3.5 of `arXiv:2101.07323v1`, proved under standard
Lean axioms:

- Exact Mittag-Leffler closed form $2\nu (1 * g_\alpha * r_\eta)(t) =
  2\nu t^{2\alpha} E_{\alpha, 2\alpha + 1}(-\eta t^\alpha)$ for the time-fractional telegraph
  kernel $k = g_{1-\alpha}$.
- Stieltjes integral representation `kochubeiConj_eq_integral` for Kochubei's conjugate $\zeta_1$.
- Example 3.4 two-term fractional kernel $k = g_{1-\alpha} + g_{1-\beta}$ ($0 < \alpha < \beta < 1$)
  and the asymptotic regimes of its completely monotone conjugate $\ell$.
- Example 3.5 Mittag-Leffler weighted kernel `mlWeightKernel α β ω` with explicit conjugate
  $g_{1-\beta} + \omega g_{1+\alpha-\beta}$ for $0 < \alpha \le \beta < 1$, $\omega > 0$,
  together with the counterexample showing that the omitted condition $\alpha \le \beta$ is
  necessary (`not_isPCKernel_mlWeightKernel_counterexample`).

## Main declarations

- `Papers.arxiv_2101_07323.halfLineConv_one_rlKernel_scalarResolvent`,
  `Papers.arxiv_2101_07323.two_mul_nu_conv_rlKernel_scalarResolvent`,
  `Papers.arxiv_2101_07323.two_mul_nu_conv_scalarResolvent_rlKernel`
- `Papers.arxiv_2101_07323.kochubeiConj_eq_integral`
- `Papers.arxiv_2101_07323.twoFracConj`, `Papers.arxiv_2101_07323.ex_two_frac_pair`
- `Papers.arxiv_2101_07323.mlWeightKernel`, `Papers.arxiv_2101_07323.mlWeightConj`,
  `Papers.arxiv_2101_07323.isPCKernelPair_mlWeightKernel`,
  `Papers.arxiv_2101_07323.not_isPCKernel_mlWeightKernel_of_lt`,
  `Papers.arxiv_2101_07323.not_isPCKernel_mlWeightKernel_counterexample`

## Source correspondence

In `Non-local-Tele-_Alegria-Pozo_-Accepted-Version.tex`
(`arXiv:2101.07323v1`):

- Section 1 (lines 118–144): fractional telegraph variance formula and Kochubei kernel pair.
- Section 3, Example 3.4 (``, lines 300–308): `twoFracConj`, `ex_two_frac_pair`.
- Section 3, Example 3.5 (``, lines 312–321): `mlWeightKernel`, `mlWeightConj`,
  `isPCKernelPair_mlWeightKernel`, `not_isPCKernel_mlWeightKernel_counterexample`.

## Formalization Notes

- Example 3.5 (``, line 312) assumes only $0 < \alpha, \beta < 1$, $\omega > 0$,
  omitting $\alpha \le \beta$; when $\alpha > \beta$ the kernel need not satisfy condition
  $(\mathcal{PC})$ (`not_isPCKernel_mlWeightKernel_counterexample`). See
  `Papers/arxiv_2101_07323/README.md` (`## Formalization Notes`).
-/

public section
noncomputable section

namespace Papers.arxiv_2101_07323

open Asymptotics Filter LaplaceTransform MeasureTheory Set
open scoped ENNReal NNReal Topology

/-! ### 1. Common Continuity, Integrability, and Laplace Helpers -/

private lemma locallyIntegrableOn_of_continuousOn_integrableOn_exp {g : ℝ → ℝ}
    (hg_cont : ContinuousOn g (Ioi 0)) (hg_nn : ∀ t > 0, 0 ≤ g t)
    (hint : IntegrableOn (fun t ↦ Real.exp (-1 * t) * g t) (Ioi 0) volume) :
    LocallyIntegrableOn g (Ici 0) volume := fun x _ ↦ by
  refine ⟨Icc 0 (x + 1), (Ici_inter_Iic (a := (0 : ℝ)) (b := x + 1)).symm ▸
    inter_mem self_mem_nhdsWithin (nhdsWithin_le_nhds (Iic_mem_nhds (by linarith))), ?_⟩
  refine IntegrableOn.congr_set_ae ?_ Ioc_ae_eq_Icc.symm
  refine ((hint.mono_set Ioc_subset_Ioi_self).const_mul (Real.exp (x + 1))).mono'
    ((hg_cont.mono Ioc_subset_Ioi_self).aestronglyMeasurable measurableSet_Ioc) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
  rw [Real.norm_eq_abs, abs_of_nonneg (hg_nn t ht.1), ← mul_assoc, ← Real.exp_add]
  exact le_mul_of_one_le_left (hg_nn t ht.1) (Real.one_le_exp (by linarith [ht.2]))

private lemma locallyIntegrableOn_of_eqOn_Ioi {f g : ℝ → ℝ}
    (hg : LocallyIntegrableOn g (Ici 0) volume) (heq : EqOn f g (Ioi 0)) :
    LocallyIntegrableOn f (Ici 0) volume := fun x _ ↦ by
  refine ⟨Icc 0 (x + 1), (Ici_inter_Iic (a := (0 : ℝ)) (b := x + 1)).symm ▸
    inter_mem self_mem_nhdsWithin (nhdsWithin_le_nhds (Iic_mem_nhds (by linarith))), ?_⟩
  refine IntegrableOn.congr_set_ae ?_ Ioc_ae_eq_Icc.symm
  exact ((hg.integrableOn_compact_subset Icc_subset_Ici_self isCompact_Icc).mono_set
    Ioc_subset_Icc_self).congr_fun (fun t ht ↦ (heq ht.1).symm) measurableSet_Ioc

private lemma eqOn_Ioi_of_realLaplaceTransform_eq {f g : ℝ → ℝ} {s₀ : ℝ}
    (hf_cont : ContinuousOn f (Ioi 0)) (hg_cont : ContinuousOn g (Ioi 0))
    (hf_int : IntegrableOn (fun t ↦ Real.exp (-s₀ * t) * f t) (Ioi 0) volume)
    (hg_int : IntegrableOn (fun t ↦ Real.exp (-s₀ * t) * g t) (Ioi 0) volume)
    (heq : ∀ s ≥ s₀, realLaplaceTransform f s = realLaplaceTransform g s) :
    EqOn f g (Ioi 0) :=
  eq_of_laplace_eq_of_continuousOn hf_cont hg_cont
    (hf_int.congr_fun (fun _ _ ↦ by dsimp only; rw [← neg_mul]) measurableSet_Ioi)
    (hg_int.congr_fun (fun _ _ ↦ by dsimp only; rw [← neg_mul]) measurableSet_Ioi) fun s hs ↦ by
      have hL (u : ℝ → ℝ) :
          (∫ t in Ioi 0, Real.exp (-(s * t)) * u t) = realLaplaceTransform u s :=
        setIntegral_congr_fun measurableSet_Ioi fun _ _ ↦ by rw [neg_mul]
      rw [hL f, hL g, heq s hs]


private lemma not_integrableOn_Ioi_of_tendsto_laplace_inv_atTop {f : ℝ → ℝ}
    (hf_nn : ∀ t > 0, 0 ≤ f t)
    (hlim : Tendsto (fun t ↦ realLaplaceTransform f t⁻¹) atTop atTop) :
    ¬ IntegrableOn f (Ioi 0) volume := fun hf_int ↦ by
  have hle : ∀ t > 0, realLaplaceTransform f t⁻¹ ≤ ∫ u in Ioi 0, f u := fun t ht ↦ by
    have h1 (u : ℝ) (hu : 0 < u) : Real.exp (-t⁻¹ * u) ≤ 1 := Real.exp_le_one_iff.mpr
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (inv_pos.mpr ht).le) hu.le)
    have hbdd : IntegrableOn (fun u ↦ Real.exp (-t⁻¹ * u) * f u) (Ioi 0) volume :=
      hf_int.bdd_mul (c := 1)
        ((Continuous.continuousOn (by fun_prop)).aestronglyMeasurable measurableSet_Ioi)
        (ae_restrict_of_forall_mem measurableSet_Ioi fun u hu ↦ by
          rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]; exact h1 u hu)
    rw [realLaplaceTransform_def]
    exact setIntegral_mono_on hbdd hf_int measurableSet_Ioi fun u hu ↦
      mul_le_of_le_one_left (hf_nn u hu) (h1 u hu)
  obtain ⟨t, ht1, htC⟩ :=
    ((eventually_gt_atTop (0 : ℝ)).and (hlim.eventually_gt_atTop (∫ u in Ioi 0, f u))).exists
  linarith [hle t ht1]

private lemma realLaplaceTransform_congr_Ioi {f g : ℝ → ℝ} (heq : EqOn f g (Ioi 0)) (s : ℝ) :
    realLaplaceTransform f s = realLaplaceTransform g s := by
  rw [realLaplaceTransform_def, realLaplaceTransform_def]
  exact setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ by rw [heq ht]

private lemma integrableOn_exp_neg_mul_one {s : ℝ} (hs : 0 < s) :
    IntegrableOn (fun t ↦ Real.exp (-s * t) * (1 : ℝ → ℝ) t) (Ioi 0) volume :=
  (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hs) 0).congr_fun
    (fun _ _ ↦ by simp) measurableSet_Ioi

private lemma realLaplaceTransform_add {f g : ℝ → ℝ} {s : ℝ}
    (hf : IntegrableOn (fun t ↦ Real.exp (-s * t) * f t) (Ioi 0) volume)
    (hg : IntegrableOn (fun t ↦ Real.exp (-s * t) * g t) (Ioi 0) volume) :
    realLaplaceTransform (fun t ↦ f t + g t) s =
      realLaplaceTransform f s + realLaplaceTransform g s := by
  rw [realLaplaceTransform_def, realLaplaceTransform_def, realLaplaceTransform_def,
    ← integral_add hf hg]
  exact setIntegral_congr_fun measurableSet_Ioi fun _ _ ↦ by ring

private lemma realLaplaceTransform_const_mul (c : ℝ) (f : ℝ → ℝ) (s : ℝ) :
    realLaplaceTransform (fun t ↦ c * f t) s = c * realLaplaceTransform f s := by
  rw [realLaplaceTransform_def, realLaplaceTransform_def, ← integral_const_mul]
  exact setIntegral_congr_fun measurableSet_Ioi fun _ _ ↦ by ring

private lemma s_mul_rpow_sub_one {s r : ℝ} (hs : 0 < s) : s * s ^ (r - 1) = s ^ r := by
  conv_lhs => lhs; rw [← Real.rpow_one s]
  rw [← Real.rpow_add hs, add_sub_cancel]

private lemma s_mul_rpow_neg {s x : ℝ} (hs : 0 < s) : s * s ^ (-x) = s ^ (1 - x) := by
  rw [show -x = (1 - x) - 1 by ring, s_mul_rpow_sub_one hs]

private lemma abs_neg_lt_rpow_of_ge {α c s : ℝ} (hα : 0 < α) (hc : 0 ≤ c)
    (hs : max 1 ((c + 1) ^ α⁻¹) ≤ s) : |-c| < s ^ α := by
  have hpow : c + 1 ≤ s ^ α := calc
    c + 1 = ((c + 1) ^ α⁻¹) ^ α := by
          rw [← Real.rpow_mul (by linarith), inv_mul_cancel₀ hα.ne', Real.rpow_one]
    _ ≤ s ^ α :=
        Real.rpow_le_rpow (Real.rpow_nonneg (by linarith) _) ((le_max_right _ _).trans hs) hα.le
  rw [abs_neg, abs_of_nonneg hc]; linarith


/-! ### 2. Mittag-Leffler Fractional Telegraph Variance Formula (Section 1) -/

/-- Exact Mittag-Leffler representation
$(1 * g_\alpha * r_\eta)(t) = t^{2\alpha} E_{\alpha, 2\alpha + 1}(-\eta t^\alpha)$ for
$0 < \alpha < 1$, $\eta \ge 0$, and $t \ge 0$, where $r_\eta$ is the scalar Volterra resolvent of
$g_\alpha$. -/
theorem halfLineConv_one_rlKernel_scalarResolvent {α η : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1)
    (hη : 0 ≤ η) {t : ℝ} (ht : 0 ≤ t) :
    halfLineConv 1 (halfLineConv (rlKernel α) (scalarResolvent η (rlKernel α))) t =
      t ^ (2 * α) * Real.mittagLeffler α (2 * α + 1) (-η * t ^ α) := by
  rcases ht.eq_or_lt with rfl | ht_pos
  · rw [halfLineConv_eq_zero_of_nonpos le_rfl, Real.zero_rpow (by positivity), zero_mul]
  have hpair := isPCKernelPair_rlKernel hα₀ hα₁
  let f : ℝ → ℝ :=
    fun u ↦ halfLineConv 1 (halfLineConv (rlKernel α) (scalarResolvent η (rlKernel α))) u
  let g : ℝ → ℝ := fun u ↦ u ^ (2 * α) * Real.mittagLeffler α (2 * α + 1) (-η * u ^ α)
  let s₀ : ℝ := max 1 ((η + 1) ^ α⁻¹)
  have hs₀ : 0 < s₀ := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hloc_rl : LocallyIntegrableOn (rlKernel α) (Ici 0) volume := locallyIntegrableOn_rlKernel hα₀
  have hloc_res : LocallyIntegrableOn (scalarResolvent η (rlKernel α)) (Ici 0) volume :=
    locallyIntegrableOn_scalarResolvent η hloc_rl
  have hf_cont : ContinuousOn f (Ioi 0) :=
    (continuousOn_halfLineConv_of_continuousOn_left continuousOn_const
      (locallyIntegrableOn_halfLineConv hloc_rl hloc_res)).mono Ioi_subset_Ici_self
  have hg_cont : ContinuousOn g (Ioi 0) :=
    (ContinuousOn.rpow_const continuousOn_id fun _ hu ↦ Or.inl (mem_Ioi.mp hu).ne').mul
      ((Real.contDiff_mittagLeffler hα₀ (2 * α + 1)).continuous.comp_continuousOn
        (continuousOn_const.mul
          (ContinuousOn.rpow_const continuousOn_id fun _ hu ↦ Or.inl (mem_Ioi.mp hu).ne')))
  have hf_int : IntegrableOn (fun u ↦ Real.exp (-s₀ * u) * f u) (Ioi 0) volume :=
    integrableOn_exp_neg_mul_halfLineConv (integrableOn_exp_neg_mul_one hs₀)
      (integrableOn_exp_neg_mul_halfLineConv (integrableOn_exp_neg_mul_rlKernel hα₀ hs₀)
        (hpair.integrableOn_exp_mul_scalarResolvent hη hs₀))
  have hg_int : IntegrableOn (fun u ↦ Real.exp (-s₀ * u) * g u) (Ioi 0) volume :=
    (Real.integrableOn_exp_neg_mul_rpow_mul_mittagLeffler hα₀ (by positivity : 0 < 2 * α + 1)
      hs₀ (abs_neg_lt_rpow_of_ge hα₀ hη le_rfl)).congr_fun
      (fun _ _ ↦ by dsimp only [g]; rw [add_sub_cancel_right]) measurableSet_Ioi
  refine eqOn_Ioi_of_realLaplaceTransform_eq hf_cont hg_cont hf_int hg_int (fun s hs ↦ ?_) ht_pos
  have hs0 : 0 < s := hs₀.trans_le hs
  have hLHS : realLaplaceTransform f s = s⁻¹ * (s ^ (-α) * (s ^ (-α) / (1 + η * s ^ (-α)))) := by
    dsimp only [f]
    rw [realLaplaceTransform_halfLineConv (integrableOn_exp_neg_mul_one hs0)
        (integrableOn_exp_neg_mul_halfLineConv (integrableOn_exp_neg_mul_rlKernel hα₀ hs0)
          (hpair.integrableOn_exp_mul_scalarResolvent hη hs0)),
      realLaplaceTransform_halfLineConv (integrableOn_exp_neg_mul_rlKernel hα₀ hs0)
        (hpair.integrableOn_exp_mul_scalarResolvent hη hs0),
      show (1 : ℝ → ℝ) = fun _ ↦ 1 from rfl, realLaplaceTransform_const_one hs0, one_div,
      hpair.realLaplaceTransform_scalarResolvent hη hs0, realLaplaceTransform_rlKernel hα₀ hs0]
  have hRHS : realLaplaceTransform g s = s ^ (α - (2 * α + 1)) / (s ^ α - (-η)) := by
    rw [show g = fun u ↦ u ^ (2 * α + 1 - 1) * Real.mittagLeffler α (2 * α + 1) (-η * u ^ α)
      from funext fun _ ↦ by dsimp only [g]; rw [add_sub_cancel_right]]
    exact LaplaceTransform.realLaplaceTransform_rpow_mul_mittagLeffler hα₀ (by positivity) hs0
      (abs_neg_lt_rpow_of_ge hα₀ hη hs)
  rw [hLHS, hRHS, Real.rpow_neg hs0.le α,
    show α - (2 * α + 1) = -1 + -α by ring, Real.rpow_add hs0, Real.rpow_neg_one,
    Real.rpow_neg hs0.le α, sub_neg_eq_add]
  have hsa_pos : 0 < s ^ α := Real.rpow_pos_of_pos hs0 α
  field_simp [hs0.ne', hsa_pos.ne', (by positivity : 1 + η * (s ^ α)⁻¹ ≠ 0),
    (by positivity : s ^ α + η ≠ 0)]

/-- Exact Mittag-Leffler fractional telegraph variance formula:
$2\nu (1 * g_\alpha * r_\eta)(t) = 2\nu t^{2\alpha} E_{\alpha, 2\alpha + 1}(-\eta t^\alpha)$
for $0 < \alpha < 1$, $\eta \ge 0$, and $t \ge 0$. -/
theorem two_mul_nu_conv_rlKernel_scalarResolvent {α η ν : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1)
    (hη : 0 ≤ η) {t : ℝ} (ht : 0 ≤ t) :
    2 * ν * halfLineConv 1 (halfLineConv (rlKernel α) (scalarResolvent η (rlKernel α))) t =
      2 * ν * t ^ (2 * α) * Real.mittagLeffler α (2 * α + 1) (-η * t ^ α) := by
  rw [halfLineConv_one_rlKernel_scalarResolvent hα₀ hα₁ hη ht]; ring

/-- Commuted Mittag-Leffler fractional telegraph variance formula:
$2\nu (1 * r_\eta * g_\alpha)(t) = 2\nu t^{2\alpha} E_{\alpha, 2\alpha + 1}(-\eta t^\alpha)$
for $0 < \alpha < 1$, $\eta \ge 0$, and $t \ge 0$. -/
theorem two_mul_nu_conv_scalarResolvent_rlKernel {α η ν : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1)
    (hη : 0 ≤ η) {t : ℝ} (ht : 0 ≤ t) :
    2 * ν * halfLineConv 1 (halfLineConv (scalarResolvent η (rlKernel α)) (rlKernel α)) t =
      2 * ν * t ^ (2 * α) * Real.mittagLeffler α (2 * α + 1) (-η * t ^ α) := by
  rw [show halfLineConv (scalarResolvent η (rlKernel α)) (rlKernel α) =
    halfLineConv (rlKernel α) (scalarResolvent η (rlKernel α)) from
      funext (halfLineConv_comm _ _), two_mul_nu_conv_rlKernel_scalarResolvent hα₀ hα₁ hη ht]

/-! ### 3. Kochubei Stieltjes Integral Representation (``) -/

/-- Exact Stieltjes integral representation of the Kochubei conjugate kernel
$\zeta_1(t) = \int_0^\infty \frac{\mathrm{e}^{-s t}}{1 + s}\,\mathrm{d}s$ for $t > 0$. -/
theorem kochubeiConj_eq_integral {t : ℝ} (ht : 0 < t) :
    kochubeiConj t = ∫ s in Ioi (0 : ℝ), Real.exp (-s * t) / (1 + s) := by
  let g : ℝ → ℝ := fun u ↦ ∫ s in Ioi (0 : ℝ), Real.exp (-s * u) / (1 + s)
  have hfac (lam s u : ℝ) :
      Real.exp (-lam * u) * (Real.exp (-s * u) / (1 + s)) =
        (1 + s)⁻¹ * Real.exp (-(lam + s) * u) := by
    rw [div_eq_inv_mul, mul_left_comm, ← Real.exp_add]; congr 2; ring
  have hg_cont : ContinuousOn g (Ioi 0) := fun t₀ (ht₀ : 0 < t₀) ↦ by
    refine ContinuousAt.continuousWithinAt <|
      continuousAt_of_dominated (bound := fun s ↦ Real.exp (-(t₀ / 2) * s)) ?_ ?_
        (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr (half_pos ht₀)) 0) ?_
    · filter_upwards [Ioi_mem_nhds (half_lt_self ht₀)] with u _
      exact ((Continuous.continuousOn (by fun_prop)).div (Continuous.continuousOn (by fun_prop))
        fun s (hs : 0 < s) ↦ by linarith).aestronglyMeasurable measurableSet_Ioi
    · filter_upwards [Ioi_mem_nhds (half_lt_self ht₀)] with u (hu : t₀ / 2 < u)
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with s (hs : 0 < s)
      rw [Real.norm_eq_abs, abs_of_pos (div_pos (Real.exp_pos _) (by linarith))]
      exact (div_le_self (Real.exp_pos _).le (by linarith)).trans
        (Real.exp_le_exp.mpr (by nlinarith))
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with s _
      exact (by fun_prop : Continuous fun u ↦ Real.exp (-s * u) / (1 + s)).continuousAt
  have hprod_int : ∀ {lam : ℝ}, 1 ≤ lam →
      Integrable (fun p : ℝ × ℝ ↦ Real.exp (-lam * p.1) * (Real.exp (-p.2 * p.1) / (1 + p.2)))
        ((volume.restrict (Ioi 0)).prod (volume.restrict (Ioi 0))) := fun {lam} hlam ↦ by
    let F : ℝ × ℝ → ℝ := fun p ↦ Real.exp (-lam * p.1) * (Real.exp (-p.2 * p.1) / (1 + p.2))
    have haesm : AEStronglyMeasurable F
        ((volume.restrict (Ioi 0)).prod (volume.restrict (Ioi 0))) := by
      rw [Measure.prod_restrict]
      exact ((Continuous.continuousOn (by fun_prop)).mul
        ((Continuous.continuousOn (by fun_prop)).div (Continuous.continuousOn (by fun_prop))
          fun p (hp : p ∈ Ioi 0 ×ˢ Ioi 0) ↦ by
            have hp2 : 0 < p.2 := hp.2; linarith)).aestronglyMeasurable
        (measurableSet_Ioi.prod measurableSet_Ioi)
    refine (integrable_prod_iff' haesm).mpr ⟨?_, ?_⟩
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with s (hs : 0 < s)
      exact IntegrableOn.congr_fun
        ((integrableOn_exp_mul_Ioi (by linarith : -(lam + s) < 0) 0).const_mul _)
        (fun u _ ↦ (hfac lam s u).symm) measurableSet_Ioi
    · refine (integrableOn_add_rpow_Ioi_of_lt (a := -2) (c := 0) (m := 1)
        (by norm_num) (by norm_num)).mono' ((haesm.prod_swap).norm.integral_prod_right') ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with s (hs : 0 < s)
      have heq_s : (∫ u in Ioi 0, ‖F (u, s)‖) = ((1 + s) * (lam + s))⁻¹ := by
        rw [setIntegral_congr_fun measurableSet_Ioi fun u _ ↦ by
              rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_pos _).le
                (div_nonneg (Real.exp_pos _).le (by linarith))), hfac lam s u],
          integral_const_mul, integral_exp_mul_Ioi (by linarith : -(lam + s) < 0) 0]
        simp only [mul_zero, Real.exp_zero]
        field_simp [(by linarith : 1 + s ≠ 0), (by linarith : lam + s ≠ 0)]
      rw [Real.norm_of_nonneg (setIntegral_nonneg measurableSet_Ioi fun _ _ ↦ norm_nonneg _), heq_s,
        show (s + 1) ^ (-2 : ℝ) = ((1 + s) * (1 + s))⁻¹ by
          rw [show (-2 : ℝ) = -(2 : ℕ) by norm_num, Real.rpow_neg (by linarith), Real.rpow_natCast,
            sq, add_comm s 1]]
      exact inv_anti₀ (mul_pos (by linarith) (by linarith))
        (mul_le_mul_of_nonneg_left (by linarith) (by linarith))
  have hg_int : IntegrableOn (fun u ↦ Real.exp (-1 * u) * g u) (Ioi 0) volume :=
    (hprod_int (lam := 1) le_rfl).integral_prod_left.congr
      (ae_restrict_of_ae (Eventually.of_forall fun _ ↦ by
        dsimp only [g]; rw [← integral_const_mul]))
  have hkoch_int : IntegrableOn (fun u ↦ Real.exp (-1 * u) * kochubeiConj u) (Ioi 0) volume :=
    integrableOn_exp_neg_mul_of_antitoneOn locallyIntegrableOn_kochubeiConj
      (fun _ hu ↦ isCompletelyMonotoneOnIoi_kochubeiConj.nonneg hu)
      (antitoneOn_of_isCompletelyMonotoneOnIoi isCompletelyMonotoneOnIoi_kochubeiConj) zero_lt_one
  refine eqOn_Ioi_of_realLaplaceTransform_eq
    isCompletelyMonotoneOnIoi_kochubeiConj.contDiffOn.continuousOn hg_cont hkoch_int hg_int
    (fun lam hlam ↦ ?_) ht
  have hprod := hprod_int hlam
  have hfub : realLaplaceTransform g lam = ∫ s in Ioi (0 : ℝ), ((1 + s) * (lam + s))⁻¹ := by
    have h1 : (∫ u in Ioi 0, Real.exp (-lam * u) * g u) =
        ∫ u in Ioi 0, ∫ s in Ioi 0, Real.exp (-lam * u) * (Real.exp (-s * u) / (1 + s)) :=
      setIntegral_congr_fun measurableSet_Ioi fun u _ ↦ by dsimp only [g]; rw [← integral_const_mul]
    rw [realLaplaceTransform_def, h1, ← MeasureTheory.integral_prod _ hprod,
      MeasureTheory.integral_prod_symm _ hprod]
    refine setIntegral_congr_fun measurableSet_Ioi fun s (hs : 0 < s) ↦ ?_
    rw [setIntegral_congr_fun measurableSet_Ioi fun u _ ↦ hfac lam s u, integral_const_mul,
      integral_exp_mul_Ioi (by linarith : -(lam + s) < 0) 0]
    simp only [mul_zero, Real.exp_zero]
    field_simp [(by linarith : 1 + s ≠ 0), (by linarith : lam + s ≠ 0)]
  rw [realLaplaceTransform_kochubeiConj (zero_lt_one.trans_le hlam), hfub]
  rcases eq_or_lt_of_le hlam with rfl | hlam1
  · rw [ite_eq_left_iff.mpr (fun h ↦ absurd rfl h)]
    have hd : ∀ s ∈ Ici (0 : ℝ), HasDerivAt (fun x ↦ -(1 + x)⁻¹) ((1 + s) * (1 + s))⁻¹ s :=
      fun s hs ↦ by
        have hs0 : (0 : ℝ) ≤ s := hs
        have hd1 : HasDerivAt (fun x : ℝ ↦ 1 + x) 1 s := (hasDerivAt_id s).const_add 1
        exact (hd1.inv (by linarith)).neg.congr_deriv (by
          rw [neg_div, neg_neg, one_div, sq])
    have hlim : Tendsto (fun x : ℝ ↦ -(1 + x)⁻¹) atTop (𝓝 0) := by
      simpa using (tendsto_inv_atTop_zero.comp
        (tendsto_atTop_add_const_left atTop (1 : ℝ) tendsto_id)).neg
    rw [integral_Ioi_of_hasDerivAt_of_nonneg' hd (fun s (hs : 0 < s) ↦ by positivity) hlim]; simp
  · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hlam1.ne')]
    have hd : ∀ s ∈ Ici (0 : ℝ),
        HasDerivAt (fun x ↦ (lam - 1)⁻¹ * Real.log ((1 + x) / (lam + x)))
          ((1 + s) * (lam + s))⁻¹ s := fun s hs ↦ by
      have hs0 : (0 : ℝ) ≤ s := hs
      have hq : HasDerivAt (fun x : ℝ ↦ (1 + x) / (lam + x))
          ((1 * (lam + s) - (1 + s) * 1) / (lam + s) ^ 2) s :=
        ((hasDerivAt_id s).const_add 1).div ((hasDerivAt_id s).const_add lam) (by linarith)
      refine ((hq.log (div_pos (by linarith) (by linarith)).ne').const_mul
        (lam - 1)⁻¹).congr_deriv ?_
      field_simp [(by linarith : 1 + s ≠ 0), (by linarith : lam + s ≠ 0),
        (sub_pos.mpr hlam1).ne']; ring
    have hlim :
        Tendsto (fun x : ℝ ↦ (lam - 1)⁻¹ * Real.log ((1 + x) / (lam + x))) atTop (𝓝 0) := by
      have hdiv : Tendsto (fun x : ℝ ↦ (1 + x) / (lam + x)) atTop (𝓝 1) := by
        have h1 : Tendsto (fun x : ℝ ↦ (x⁻¹ + 1) / (lam * x⁻¹ + 1)) atTop
            (𝓝 ((0 + 1) / (lam * 0 + 1))) :=
          ((tendsto_inv_atTop_zero.add tendsto_const_nhds).div
            ((tendsto_const_nhds.mul tendsto_inv_atTop_zero).add tendsto_const_nhds)) (by norm_num)
        rw [zero_add, mul_zero, zero_add, div_one] at h1
        exact h1.congr' ((eventually_gt_atTop (0 : ℝ)).mono fun x hx ↦ by field_simp [hx.ne'])
      simpa [Real.log_one] using
        ((Real.continuousAt_log one_ne_zero).tendsto.comp hdiv).const_mul (lam - 1)⁻¹
    rw [integral_Ioi_of_hasDerivAt_of_nonneg' hd
      (fun s (hs : 0 < s) ↦ inv_nonneg.mpr (mul_nonneg (by linarith) (by linarith))) hlim,
      zero_sub, add_zero, add_zero, one_div, Real.log_inv]
    ring

/-! ### 4. Example 3.4: Sum of Two Fractional Derivatives (``) -/

private lemma twoFracLeft_laplace {α β s : ℝ} (hαβ : α < β) (hβ₁ : β < 1) (hs : 0 < s) :
    realLaplaceTransform (fun t ↦ rlKernel (1 - α) t + rlKernel (1 - β) t) s =
      s ^ (α - 1) + s ^ (β - 1) := by
  rw [realLaplaceTransform_add (integrableOn_exp_neg_mul_rlKernel (by linarith) hs)
    (integrableOn_exp_neg_mul_rlKernel (by linarith) hs),
    realLaplaceTransform_rlKernel (by linarith) hs,
    realLaplaceTransform_rlKernel (by linarith) hs, neg_sub, neg_sub]

private lemma exists_twoFracConj {α β : ℝ} (hα₀ : 0 < α) (hαβ : α < β) (hβ₁ : β < 1) :
    ∃ ℓ : ℝ → ℝ, TauCeti.IsCompletelyMonotoneOnIoi ℓ ∧
      LocallyIntegrableOn ℓ (Ici 0) volume ∧
      IsPCKernelPair (fun t ↦ rlKernel (1 - α) t + rlKernel (1 - β) t) ℓ ∧
      ∀ s > 0, realLaplaceTransform ℓ s = (s ^ α + s ^ β)⁻¹ := by
  have hcm : TauCeti.IsCompletelyMonotoneOnIoi (fun t ↦ rlKernel (1 - α) t + rlKernel (1 - β) t) :=
    (isCompletelyMonotoneOnIoi_rlKernel (by linarith : 0 < 1 - α) (by linarith)).add
      (isCompletelyMonotoneOnIoi_rlKernel (by linarith : 0 < 1 - β) (by linarith))
  have hloc : LocallyIntegrableOn (fun t ↦ rlKernel (1 - α) t + rlKernel (1 - β) t)
      (Ici 0) volume :=
    (locallyIntegrableOn_rlKernel (by linarith : 0 < 1 - α)).add
      (locallyIntegrableOn_rlKernel (by linarith : 0 < 1 - β))
  have htend : Tendsto (fun s ↦ s * realLaplaceTransform
      (fun t ↦ rlKernel (1 - α) t + rlKernel (1 - β) t) s) atTop atTop := by
    refine tendsto_atTop_mono' atTop ?_ (tendsto_rpow_atTop hα₀)
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with s hs
    rw [twoFracLeft_laplace hαβ hβ₁ hs, mul_add, s_mul_rpow_sub_one hs]
    exact le_add_of_nonneg_right (mul_nonneg hs.le (Real.rpow_nonneg hs.le _))
  obtain ⟨ℓ, hℓ_cm, hℓ_loc, hpc, hlap⟩ :=
    exists_cm_pcKernelPair_of_tendsto_mul_laplace_atTop hcm hloc htend
  refine ⟨ℓ, hℓ_cm, hℓ_loc, hpc, fun s hs ↦ ?_⟩
  rw [hlap s hs, twoFracLeft_laplace hαβ hβ₁ hs, mul_add, s_mul_rpow_sub_one hs,
    s_mul_rpow_sub_one hs, one_div]

/-- Canonical completely monotone conjugate kernel $\ell$ paired with
$k = g_{1 - \alpha} + g_{1 - \beta}$ in Example 3.4 (``) for
$0 < \alpha < \beta < 1$. -/
def twoFracConj (α β : ℝ) : ℝ → ℝ :=
  if h : 0 < α ∧ α < β ∧ β < 1 then Classical.choose (exists_twoFracConj h.1 h.2.1 h.2.2) else 0

private lemma twoFracConj_spec {α β : ℝ} (hα₀ : 0 < α) (hαβ : α < β) (hβ₁ : β < 1) :
    TauCeti.IsCompletelyMonotoneOnIoi (twoFracConj α β) ∧
      LocallyIntegrableOn (twoFracConj α β) (Ici 0) volume ∧
      IsPCKernelPair (fun t ↦ rlKernel (1 - α) t + rlKernel (1 - β) t) (twoFracConj α β) ∧
      ∀ s > 0, realLaplaceTransform (twoFracConj α β) s = (s ^ α + s ^ β)⁻¹ := by
  rw [twoFracConj, dite_eq_left ⟨hα₀, hαβ, hβ₁⟩]
  exact Classical.choose_spec (exists_twoFracConj hα₀ hαβ hβ₁)

/-- Example 3.4 (``): for $0 < \alpha < \beta < 1$, the kernel
$k = g_{1 - \alpha} + g_{1 - \beta}$ pairs with the completely monotone conjugate `twoFracConj α β`
with Laplace transform $(s^\alpha + s^\beta)^{-1}$, exact asymptotic regimes at $\infty$ and
$0^+$, regular variation indices $-\beta$ and $\alpha$, and $\ell \notin L^1(0, \infty)$. -/
theorem ex_two_frac_pair {α β : ℝ} (hα₀ : 0 < α) (hαβ : α < β) (hβ₁ : β < 1) :
    TauCeti.IsCompletelyMonotoneOnIoi (twoFracConj α β) ∧
      LocallyIntegrableOn (twoFracConj α β) (Ici 0) volume ∧
      IsPCKernelPair (fun t ↦ rlKernel (1 - α) t + rlKernel (1 - β) t) (twoFracConj α β) ∧
      (∀ s > 0, realLaplaceTransform (twoFracConj α β) s = (s ^ α + s ^ β)⁻¹) ∧
      (realLaplaceTransform (twoFracConj α β) ~[atTop] fun s ↦ s ^ (-β)) ∧
      ((fun t ↦ realLaplaceTransform (twoFracConj α β) t⁻¹) ~[𝓝[>] 0] fun t ↦ t ^ β) ∧
      ((fun t ↦ realLaplaceTransform (twoFracConj α β) t⁻¹) ~[atTop] fun t ↦ t ^ α) ∧
      IsRegularlyVarying (realLaplaceTransform (twoFracConj α β)) (-β) ∧
      IsRegularlyVarying (fun t ↦ realLaplaceTransform (twoFracConj α β) t⁻¹) α ∧
      ¬ IntegrableOn (twoFracConj α β) (Ioi 0) volume := by
  obtain ⟨hcm, hloc, hpc, hlap⟩ := twoFracConj_spec hα₀ hαβ hβ₁
  have hneg_lim : Tendsto (fun s : ℝ ↦ (s ^ (α - β) + 1)⁻¹) atTop (𝓝 1) := by
    simpa using ((tendsto_rpow_neg_atTop (sub_pos.mpr hαβ)).congr (fun _ ↦ by
      simp only [neg_sub])).add tendsto_const_nhds |>.inv₀ (by norm_num : (0 : ℝ) + 1 ≠ 0)
  have hasymp_s : realLaplaceTransform (twoFracConj α β) ~[atTop] fun s ↦ s ^ (-β) := by
    refine (isEquivalent_iff_tendsto_one ((eventually_gt_atTop (0 : ℝ)).mono fun s hs ↦
      (Real.rpow_pos_of_pos hs (-β)).ne')).mpr
      (hneg_lim.congr' ((eventually_gt_atTop (0 : ℝ)).mono fun s hs ↦ ?_))
    rw [Pi.div_apply, hlap s hs, div_eq_mul_inv, Real.rpow_neg hs.le, inv_inv]
    have hmul : s ^ β * (s ^ (α - β) + 1) = s ^ α + s ^ β := by
      rw [mul_add, ← Real.rpow_add hs, add_sub_cancel, mul_one]
    field_simp [(Real.rpow_pos_of_pos hs β).ne',
      (add_pos (Real.rpow_pos_of_pos hs α) (Real.rpow_pos_of_pos hs β)).ne']
    linarith [hmul]
  have hasymp_zero :
      (fun t ↦ realLaplaceTransform (twoFracConj α β) t⁻¹) ~[𝓝[>] 0] fun t ↦ t ^ β :=
    (hasymp_s.comp_tendsto tendsto_inv_nhdsGT_zero).congr_right
      (eventually_mem_nhdsWithin.mono fun t (ht : 0 < t) ↦ by
        simp only [Function.comp_apply, Real.inv_rpow ht.le, ← Real.rpow_neg ht.le, neg_neg])
  have hasymp_top :
      (fun t ↦ realLaplaceTransform (twoFracConj α β) t⁻¹) ~[atTop] fun t ↦ t ^ α := by
    refine (isEquivalent_iff_tendsto_one ((eventually_gt_atTop (0 : ℝ)).mono fun t ht ↦
      (Real.rpow_pos_of_pos ht α).ne')).mpr ?_
    have hlim : Tendsto (fun t : ℝ ↦ (1 + t ^ (α - β))⁻¹) atTop (𝓝 1) := by
      simpa using (tendsto_const_nhds.add ((tendsto_rpow_neg_atTop (sub_pos.mpr hαβ)).congr
        (fun _ ↦ by simp only [neg_sub]))).inv₀ (by norm_num : (1 : ℝ) + 0 ≠ 0)
    refine hlim.congr' ((eventually_gt_atTop (0 : ℝ)).mono fun t ht ↦ ?_)
    rw [Pi.div_apply, hlap t⁻¹ (inv_pos.mpr ht), Real.inv_rpow ht.le, Real.inv_rpow ht.le,
      ← Real.rpow_neg ht.le, ← Real.rpow_neg ht.le]
    have hmul : t ^ (-α) * (1 + t ^ (α - β)) = t ^ (-α) + t ^ (-β) := by
      rw [mul_add, mul_one, ← Real.rpow_add ht, show -α + (α - β) = -β by ring]
    rw [div_eq_mul_inv, show (t ^ α)⁻¹ = t ^ (-α) from (Real.rpow_neg ht.le α).symm, ← hmul]
    field_simp [(Real.rpow_pos_of_pos ht (-α)).ne',
      (add_pos (Real.rpow_pos_of_pos ht (-α)) (Real.rpow_pos_of_pos ht (-β))).ne']
  exact ⟨hcm, hloc, hpc, hlap, hasymp_s, hasymp_zero, hasymp_top,
    (isRegularlyVarying_rpow (-β)).of_isEquivalent hasymp_s,
    (isRegularlyVarying_rpow α).of_isEquivalent hasymp_top,
    not_integrableOn_Ioi_of_tendsto_laplace_inv_atTop (fun _ ht ↦ hcm.nonneg ht)
      (hasymp_top.symm.tendsto_atTop (tendsto_rpow_atTop hα₀))⟩

/-! ### 5. Example 3.5: Mittag-Leffler Weight (``) -/

/-- Weighted Mittag-Leffler kernel $k(t) = t^{\beta - 1} E_{\alpha, \beta}(-\omega t^\alpha)$
from Example 3.5 (``). -/
def mlWeightKernel (α β ω t : ℝ) : ℝ :=
  t ^ (β - 1) * Real.mittagLeffler α β (-ω * t ^ α)

theorem mlWeightKernel_def (α β ω : ℝ) :
    mlWeightKernel α β ω = fun t ↦ t ^ (β - 1) * Real.mittagLeffler α β (-ω * t ^ α) := by rfl

@[simp, grind =]
theorem mlWeightKernel_apply (α β ω t : ℝ) :
    mlWeightKernel α β ω t = t ^ (β - 1) * Real.mittagLeffler α β (-ω * t ^ α) := by rfl

/-- Explicit conjugate kernel $\ell(t) = g_{1 - \beta}(t) + \omega g_{1 + \alpha - \beta}(t)$
associated with `mlWeightKernel α β ω` when $0 < \alpha \le \beta < 1$ and $\omega > 0$. -/
def mlWeightConj (α β ω t : ℝ) : ℝ :=
  rlKernel (1 - β) t + ω * rlKernel (1 + α - β) t

theorem mlWeightConj_def (α β ω : ℝ) :
    mlWeightConj α β ω = fun t ↦ rlKernel (1 - β) t + ω * rlKernel (1 + α - β) t := by rfl

@[simp, grind =]
theorem mlWeightConj_apply (α β ω t : ℝ) :
    mlWeightConj α β ω t = rlKernel (1 - β) t + ω * rlKernel (1 + α - β) t := by rfl

private lemma mlWeightConj_laplace {α β ω s : ℝ} (hα₀ : 0 < α) (hβ₁ : β < 1) (hs : 0 < s) :
    realLaplaceTransform (mlWeightConj α β ω) s = s ^ (β - 1) + ω * s ^ (β - α - 1) := by
  have h1β : 0 < 1 - β := sub_pos.mpr hβ₁
  have h1αβ : 0 < 1 + α - β := by linarith
  have h_cm : IntegrableOn (fun t ↦ ω * (Real.exp (-s * t) * rlKernel (1 + α - β) t))
      (Ioi 0) volume := (integrableOn_exp_neg_mul_rlKernel h1αβ hs).const_mul ω
  have h_int2 : IntegrableOn (fun t ↦ Real.exp (-s * t) * (ω * rlKernel (1 + α - β) t))
      (Ioi 0) volume := h_cm.congr_fun (fun _ _ ↦ by ring) measurableSet_Ioi
  rw [mlWeightConj_def, realLaplaceTransform_add (integrableOn_exp_neg_mul_rlKernel h1β hs) h_int2,
    realLaplaceTransform_const_mul, realLaplaceTransform_rlKernel h1β hs,
    realLaplaceTransform_rlKernel h1αβ hs, neg_sub, show -(1 + α - β) = β - α - 1 by ring]

private lemma mlWeightConj_loc {α β ω : ℝ} (hα₀ : 0 < α) (hβ₁ : β < 1) :
    LocallyIntegrableOn (mlWeightConj α β ω) (Ici 0) volume := by
  rw [mlWeightConj_def]
  exact (locallyIntegrableOn_rlKernel (sub_pos.mpr hβ₁)).add
    ((locallyIntegrableOn_rlKernel (by linarith)).smul ω)

private lemma mlWeightConj_exp_int {α β ω s : ℝ} (hα₀ : 0 < α) (hβ₁ : β < 1) (hs : 0 < s) :
    IntegrableOn (fun t ↦ Real.exp (-s * t) * mlWeightConj α β ω t) (Ioi 0) volume := by
  have heq : (fun t ↦ Real.exp (-s * t) * mlWeightConj α β ω t) = fun t ↦
      Real.exp (-s * t) * rlKernel (1 - β) t +
        ω * (Real.exp (-s * t) * rlKernel (1 + α - β) t) := by
    ext t; rw [mlWeightConj_apply]; ring
  rw [heq]
  exact (integrableOn_exp_neg_mul_rlKernel (by linarith) hs).add
    ((integrableOn_exp_neg_mul_rlKernel (by linarith) hs).const_mul ω)

private lemma mlWeightKernel_laplace_ge {α β ω s : ℝ} (hα₀ : 0 < α) (hβ₀ : 0 < β) (hω : 0 ≤ ω)
    (hs : max 1 ((ω + 1) ^ α⁻¹) ≤ s) :
    realLaplaceTransform (mlWeightKernel α β ω) s = s ^ (α - β) / (s ^ α + ω) := by
  rw [mlWeightKernel_def, LaplaceTransform.realLaplaceTransform_rpow_mul_mittagLeffler hα₀ hβ₀
    (lt_of_lt_of_le zero_lt_one ((le_max_left _ _).trans hs))
    (abs_neg_lt_rpow_of_ge hα₀ hω hs), sub_neg_eq_add]

private lemma mlWeightConj_mul_laplace {α β ω s : ℝ} (hα₀ : 0 < α) (hβ₁ : β < 1) (hω : 0 ≤ ω)
    (hs : 0 < s) :
    s * (s ^ (α - β) / (s ^ α + ω)) * realLaplaceTransform (mlWeightConj α β ω) s = 1 := by
  rw [mlWeightConj_laplace hα₀ hβ₁ hs]
  have h1 : s * s ^ (α - β) * (s ^ (β - 1) + ω * s ^ (β - α - 1)) = s ^ α + ω := by
    rw [mul_add, mul_assoc s (s ^ (α - β)), ← Real.rpow_add hs,
      show α - β + (β - 1) = α - 1 by ring, s_mul_rpow_sub_one hs, mul_comm ω, ← mul_assoc,
      mul_assoc s (s ^ (α - β)), ← Real.rpow_add hs, show α - β + (β - α - 1) = -1 by ring,
      Real.rpow_neg_one, mul_inv_cancel₀ hs.ne', one_mul]
  rw [mul_div_assoc', div_mul_eq_mul_div,
    div_eq_one_iff_eq (add_pos_of_pos_of_nonneg (Real.rpow_pos_of_pos hs α) hω).ne']
  exact h1

/-- Example 3.5 (``): under $0 < \alpha \le \beta < 1$ and $\omega > 0$,
`mlWeightKernel α β ω` and `mlWeightConj α β ω` form a completely monotone $(\mathcal{PC})$ pair
with exact Laplace transforms, asymptotic regimes, regular variation indices, and
$\ell \notin L^1(0, \infty)$. -/
theorem isPCKernelPair_mlWeightKernel {α β ω : ℝ} (hα₀ : 0 < α) (hαβ : α ≤ β) (hβ₁ : β < 1)
    (hω : 0 < ω) :
    TauCeti.IsCompletelyMonotoneOnIoi (mlWeightKernel α β ω) ∧
      TauCeti.IsCompletelyMonotoneOnIoi (mlWeightConj α β ω) ∧
      LocallyIntegrableOn (mlWeightKernel α β ω) (Ici 0) volume ∧
      LocallyIntegrableOn (mlWeightConj α β ω) (Ici 0) volume ∧
      IsPCKernelPair (mlWeightKernel α β ω) (mlWeightConj α β ω) ∧
      (∀ s > 0, realLaplaceTransform (mlWeightKernel α β ω) s = s ^ (α - β) / (s ^ α + ω)) ∧
      (∀ s > 0, realLaplaceTransform (mlWeightConj α β ω) s = s ^ (β - 1) + ω * s ^ (β - α - 1)) ∧
      (realLaplaceTransform (mlWeightConj α β ω) ~[atTop] fun s ↦ s ^ (β - 1)) ∧
      ((fun t ↦ realLaplaceTransform (mlWeightConj α β ω) t⁻¹) ~[𝓝[>] 0] fun t ↦ t ^ (1 - β)) ∧
      ((fun t ↦ realLaplaceTransform (mlWeightConj α β ω) t⁻¹) ~[atTop]
        fun t ↦ ω * t ^ (1 + α - β)) ∧
      IsRegularlyVarying (realLaplaceTransform (mlWeightConj α β ω)) (β - 1) ∧
      IsRegularlyVarying (fun t ↦ realLaplaceTransform (mlWeightConj α β ω) t⁻¹) (1 + α - β) ∧
      ¬ IntegrableOn (mlWeightConj α β ω) (Ioi 0) volume := by
  have hβ₀ : 0 < β := hα₀.trans_le hαβ
  have hℓ_cm : TauCeti.IsCompletelyMonotoneOnIoi (mlWeightConj α β ω) := by
    rw [mlWeightConj_def]
    exact (isCompletelyMonotoneOnIoi_rlKernel (by linarith) (by linarith)).add
      ((isCompletelyMonotoneOnIoi_rlKernel (by linarith) (by linarith)).smul hω.le)
  have hℓ_loc := mlWeightConj_loc (ω := ω) hα₀ hβ₁
  have hℓ_tend : Tendsto (fun s ↦ s * realLaplaceTransform (mlWeightConj α β ω) s) atTop atTop := by
    refine tendsto_atTop_mono' atTop ?_ (tendsto_rpow_atTop hβ₀)
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with s hs
    rw [mlWeightConj_laplace hα₀ hβ₁ hs, mul_add, s_mul_rpow_sub_one hs]
    exact le_add_of_nonneg_right (mul_nonneg hs.le (mul_nonneg hω.le (Real.rpow_nonneg hs.le _)))
  obtain ⟨k_cm, hk_cm, hk_loc, -, hk_lap⟩ :=
    exists_cm_pcKernelPair_of_tendsto_mul_laplace_atTop hℓ_cm hℓ_loc hℓ_tend
  have hk_cm_eq : ∀ s > 0, realLaplaceTransform k_cm s = s ^ (α - β) / (s ^ α + ω) := fun s hs ↦ by
    have hmul := mlWeightConj_mul_laplace hα₀ hβ₁ hω.le hs
    rw [hk_lap s hs, one_div]
    exact (eq_inv_of_mul_eq_one_right (by linear_combination hmul)).symm
  let s₀ : ℝ := max 1 ((ω + 1) ^ α⁻¹)
  have hs₀ : 0 < s₀ := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hk_ml_cont : ContinuousOn (mlWeightKernel α β ω) (Ioi 0) := by
    rw [mlWeightKernel_def]
    exact (ContinuousOn.rpow_const continuousOn_id fun _ (ht : _ ∈ Ioi (0 : ℝ)) ↦
      Or.inl ht.ne').mul ((Real.contDiff_mittagLeffler hα₀ β).continuous.comp_continuousOn
        (continuousOn_const.mul (ContinuousOn.rpow_const continuousOn_id
          fun _ (ht : _ ∈ Ioi (0 : ℝ)) ↦ Or.inl ht.ne')))
  have hk_ml_int :
      IntegrableOn (fun t ↦ Real.exp (-s₀ * t) * mlWeightKernel α β ω t) (Ioi 0) volume :=
    Real.integrableOn_exp_neg_mul_rpow_mul_mittagLeffler hα₀ hβ₀ hs₀
      (abs_neg_lt_rpow_of_ge hα₀ hω.le le_rfl)
  have hk_cm_int : IntegrableOn (fun t ↦ Real.exp (-s₀ * t) * k_cm t) (Ioi 0) volume :=
    integrableOn_exp_neg_mul_of_antitoneOn hk_loc (fun _ ht ↦ hk_cm.nonneg ht)
      (antitoneOn_of_isCompletelyMonotoneOnIoi hk_cm) hs₀
  have heq_Ioi : EqOn (mlWeightKernel α β ω) k_cm (Ioi 0) :=
    eqOn_Ioi_of_realLaplaceTransform_eq hk_ml_cont hk_cm.contDiffOn.continuousOn hk_ml_int
      hk_cm_int fun s hs ↦
        (mlWeightKernel_laplace_ge hα₀ hβ₀ hω.le hs).trans (hk_cm_eq s (hs₀.trans_le hs)).symm
  have hml_cm : TauCeti.IsCompletelyMonotoneOnIoi (mlWeightKernel α β ω) := hk_cm.congr heq_Ioi
  have hml_loc : LocallyIntegrableOn (mlWeightKernel α β ω) (Ici 0) volume :=
    locallyIntegrableOn_of_eqOn_Ioi hk_loc heq_Ioi
  have hml_lap :
      ∀ s > 0, realLaplaceTransform (mlWeightKernel α β ω) s = s ^ (α - β) / (s ^ α + ω) :=
    fun s hs ↦ (realLaplaceTransform_congr_Ioi heq_Ioi s).trans (hk_cm_eq s hs)
  have hpc : IsPCKernelPair (mlWeightKernel α β ω) (mlWeightConj α β ω) :=
    isPCKernelPair_of_cm_laplace_mul_eq hml_cm hℓ_cm hml_loc hℓ_loc fun s hs ↦ by
      rw [hml_lap s hs, one_div]
      exact eq_inv_of_mul_eq_one_left
        (by linear_combination mlWeightConj_mul_laplace hα₀ hβ₁ hω.le hs)
  have hasymp_s : realLaplaceTransform (mlWeightConj α β ω) ~[atTop] fun s ↦ s ^ (β - 1) := by
    refine (isEquivalent_iff_tendsto_one ((eventually_gt_atTop (0 : ℝ)).mono fun s hs ↦
      (Real.rpow_pos_of_pos hs _).ne')).mpr ?_
    have hlim : Tendsto (fun s : ℝ ↦ 1 + ω * s ^ (-α)) atTop (𝓝 1) := by
      simpa using tendsto_const_nhds.add ((tendsto_rpow_neg_atTop hα₀).const_mul ω)
    refine hlim.congr' ((eventually_gt_atTop (0 : ℝ)).mono fun s hs ↦ ?_)
    rw [Pi.div_apply, mlWeightConj_laplace hα₀ hβ₁ hs, add_div,
      div_self (Real.rpow_pos_of_pos hs _).ne', mul_div_assoc, ← Real.rpow_sub hs,
      show β - α - 1 - (β - 1) = -α by ring]
  have hasymp_zero :
      (fun t ↦ realLaplaceTransform (mlWeightConj α β ω) t⁻¹) ~[𝓝[>] 0] fun t ↦ t ^ (1 - β) :=
    (hasymp_s.comp_tendsto tendsto_inv_nhdsGT_zero).congr_right
      (eventually_mem_nhdsWithin.mono fun t (ht : 0 < t) ↦ by
        simp only [Function.comp_apply, Real.inv_rpow ht.le, ← Real.rpow_neg ht.le, neg_sub])
  have hasymp_top :
      (fun t ↦ realLaplaceTransform (mlWeightConj α β ω) t⁻¹) ~[atTop]
        fun t ↦ ω * t ^ (1 + α - β) := by
    refine (isEquivalent_iff_tendsto_one ((eventually_gt_atTop (0 : ℝ)).mono fun t ht ↦
      (mul_pos hω (Real.rpow_pos_of_pos ht _)).ne')).mpr ?_
    have hlim : Tendsto (fun t : ℝ ↦ ω⁻¹ * t ^ (-α) + 1) atTop (𝓝 1) := by
      simpa using ((tendsto_rpow_neg_atTop hα₀).const_mul ω⁻¹).add tendsto_const_nhds
    refine hlim.congr' ((eventually_gt_atTop (0 : ℝ)).mono fun t ht ↦ ?_)
    rw [Pi.div_apply, mlWeightConj_laplace hα₀ hβ₁ (inv_pos.mpr ht),
      Real.inv_rpow ht.le, Real.inv_rpow ht.le, ← Real.rpow_neg ht.le, ← Real.rpow_neg ht.le,
      neg_sub, show -(β - α - 1) = 1 + α - β by ring, add_div,
      div_self (mul_pos hω (Real.rpow_pos_of_pos ht _)).ne', mul_comm ω _, ← div_div,
      ← Real.rpow_sub ht, show 1 - β - (1 + α - β) = -α by ring, div_eq_mul_inv, mul_comm _ ω⁻¹]
  exact ⟨hml_cm, hℓ_cm, hml_loc, hℓ_loc, hpc, hml_lap, fun _ hs ↦ mlWeightConj_laplace hα₀ hβ₁ hs,
    hasymp_s, hasymp_zero, hasymp_top,
    (isRegularlyVarying_rpow (β - 1)).of_isEquivalent hasymp_s,
    (((isSlowlyVarying_const hω).rpow_mul (1 + α - β)).congr
      (Eventually.of_forall fun _ ↦ mul_comm _ ω)).of_isEquivalent hasymp_top,
    not_integrableOn_Ioi_of_tendsto_laplace_inv_atTop (fun _ ht ↦ hℓ_cm.nonneg ht)
      (hasymp_top.symm.tendsto_atTop ((tendsto_rpow_atTop (by linarith)).const_mul_atTop hω))⟩

/-- Counterexample lemma for Example 3.5 (``): when $0 < \beta < \alpha < 1$
and $\omega > 0$, `mlWeightKernel α β ω` fails condition $(\mathcal{PC})$. -/
theorem not_isPCKernel_mlWeightKernel_of_lt {α β ω : ℝ} (hβ₀ : 0 < β) (hβα : β < α)
    (hα₁ : α < 1) (hω : 0 < ω) : ¬ IsPCKernel (mlWeightKernel α β ω) := fun hk ↦ by
  obtain ⟨ℓ, hpair⟩ := isPCKernel_iff.mp hk
  have hα₀ : 0 < α := hβ₀.trans hβα
  have hβ₁ : β < 1 := hβα.trans hα₁
  let k := mlWeightKernel α β ω
  let ℓ₀ := mlWeightConj α β ω
  let s₀ : ℝ := max 1 ((ω + 1) ^ α⁻¹)
  have hs₀ : 0 < s₀ := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hℓ_eq_ge : ∀ s ≥ s₀, realLaplaceTransform ℓ s = realLaplaceTransform ℓ₀ s := fun s hs ↦ by
    have hs0 : 0 < s := hs₀.trans_le hs
    have hk_s := mlWeightKernel_laplace_ge (β := β) hα₀ hβ₀ hω.le hs
    have hpos : s * realLaplaceTransform k s ≠ 0 := by
      rw [hk_s]; exact (mul_pos hs0 (div_pos (Real.rpow_pos_of_pos hs0 _) (by positivity))).ne'
    exact mul_left_cancel₀ hpos ((hpair.realLaplaceTransform_left_mul_right hs0).trans
      ((hk_s ▸ mlWeightConj_mul_laplace hα₀ hβ₁ hω.le hs0).symm))
  have heq_conv : EqOn (halfLineConv 1 ℓ) (halfLineConv 1 ℓ₀) (Ioi 0) :=
    eqOn_Ioi_of_realLaplaceTransform_eq
      ((continuousOn_halfLineConv_of_continuousOn_left
        (continuousOn_const : ContinuousOn (1 : ℝ → ℝ) (Ici 0)) hpair.locIntegrable_right).mono
          Ioi_subset_Ici_self)
      ((continuousOn_halfLineConv_of_continuousOn_left
        (continuousOn_const : ContinuousOn (1 : ℝ → ℝ) (Ici 0)) (mlWeightConj_loc hα₀ hβ₁)).mono
          Ioi_subset_Ici_self)
      (integrableOn_exp_neg_mul_halfLineConv (integrableOn_exp_neg_mul_one hs₀)
        (hpair.integrableOn_exp_mul_right hs₀))
      (integrableOn_exp_neg_mul_halfLineConv (integrableOn_exp_neg_mul_one hs₀)
        (mlWeightConj_exp_int hα₀ hβ₁ hs₀))
      fun s hs ↦ by
        have hs0 : 0 < s := hs₀.trans_le hs
        rw [realLaplaceTransform_halfLineConv (integrableOn_exp_neg_mul_one hs0)
            (hpair.integrableOn_exp_mul_right hs0),
          realLaplaceTransform_halfLineConv (integrableOn_exp_neg_mul_one hs0)
            (mlWeightConj_exp_int hα₀ hβ₁ hs0), hℓ_eq_ge s hs]
  have hk_all : ∀ s > 0, realLaplaceTransform k s = s ^ (α - β) / (s ^ α + ω) := fun s hs ↦ by
    have hconv := realLaplaceTransform_congr_Ioi heq_conv s
    rw [realLaplaceTransform_halfLineConv (integrableOn_exp_neg_mul_one hs)
        (hpair.integrableOn_exp_mul_right hs),
      realLaplaceTransform_halfLineConv (integrableOn_exp_neg_mul_one hs)
        (mlWeightConj_exp_int hα₀ hβ₁ hs),
      show (1 : ℝ → ℝ) = fun _ ↦ 1 from rfl, realLaplaceTransform_const_one hs] at hconv
    have hℓ_all := mul_left_cancel₀ (one_div_pos.mpr hs).ne' hconv
    have hmul := hpair.realLaplaceTransform_left_mul_right hs
    rw [hℓ_all] at hmul
    have hℓ₀_pos : 0 < realLaplaceTransform ℓ₀ s := by
      rw [mlWeightConj_laplace hα₀ hβ₁ hs]
      exact add_pos (Real.rpow_pos_of_pos hs _) (mul_pos hω (Real.rpow_pos_of_pos hs _))
    exact mul_left_cancel₀ hs.ne' (mul_right_cancel₀ hℓ₀_pos.ne'
      (hmul.trans (mlWeightConj_mul_laplace (ω := ω) hα₀ hβ₁ hω.le hs).symm))
  have hk_anti : ∀ {s₁ s₂ : ℝ}, 0 < s₁ → s₁ ≤ s₂ →
      realLaplaceTransform k s₂ ≤ realLaplaceTransform k s₁ := fun {s₁ s₂} hs₁ hs₁₂ ↦ by
    rw [realLaplaceTransform_def, realLaplaceTransform_def]
    exact setIntegral_mono_on (hpair.integrableOn_exp_mul_left (hs₁.trans_le hs₁₂))
      (hpair.integrableOn_exp_mul_left hs₁) measurableSet_Ioi fun t (ht : 0 < t) ↦
        mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (by nlinarith)) (hpair.nonneg_left ht)
  let s₁ : ℝ := min 1 ((ω / (2 * (1 + ω))) ^ (α - β)⁻¹)
  have hs₁_pos : 0 < s₁ := lt_min zero_lt_one (Real.rpow_pos_of_pos (by positivity) _)
  have h1_le : (1 + ω)⁻¹ ≤ realLaplaceTransform k s₁ := by
    have h1 := hk_anti hs₁_pos (min_le_left _ _)
    rwa [hk_all 1 zero_lt_one, Real.one_rpow, Real.one_rpow, one_div] at h1
  have hs₁_pow : s₁ ^ (α - β) ≤ ω / (2 * (1 + ω)) := calc
    s₁ ^ (α - β) ≤ ((ω / (2 * (1 + ω))) ^ (α - β)⁻¹) ^ (α - β) :=
        Real.rpow_le_rpow hs₁_pos.le (min_le_right _ _) (sub_pos.mpr hβα).le
    _ = ω / (2 * (1 + ω)) := by
        rw [← Real.rpow_mul (by positivity), inv_mul_cancel₀ (sub_pos.mpr hβα).ne', Real.rpow_one]
  have h_upper : realLaplaceTransform k s₁ < (1 + ω)⁻¹ := by
    rw [hk_all s₁ hs₁_pos]
    calc s₁ ^ (α - β) / (s₁ ^ α + ω)
        < s₁ ^ (α - β) / ω := div_lt_div_of_pos_left (Real.rpow_pos_of_pos hs₁_pos _) hω
          (lt_add_of_pos_left ω (Real.rpow_pos_of_pos hs₁_pos α))
      _ ≤ (ω / (2 * (1 + ω))) / ω := div_le_div_of_nonneg_right hs₁_pow hω.le
      _ = (2 * (1 + ω))⁻¹ := by field_simp [hω.ne']
      _ < (1 + ω)⁻¹ := inv_strictAnti₀ (by positivity) (by linarith)
  linarith

/-- Explicit counterexample to Example 3.5 (``) without the omitted
$\alpha \le \beta$ hypothesis: taking $\alpha = 1/2$, $\beta = 1/4$, $\omega = 1$,
`mlWeightKernel (1/2) (1/4) 1` is not a $(\mathcal{PC})$ kernel. -/
theorem not_isPCKernel_mlWeightKernel_counterexample :
    ∃ α β ω : ℝ, 0 < α ∧ α < 1 ∧ 0 < β ∧ β < 1 ∧ 0 < ω ∧ ¬ IsPCKernel (mlWeightKernel α β ω) :=
  ⟨1 / 2, 1 / 4, 1, by norm_num, by norm_num, by norm_num, by norm_num, zero_lt_one,
    not_isPCKernel_mlWeightKernel_of_lt (by norm_num) (by norm_num) (by norm_num) zero_lt_one⟩


end Papers.arxiv_2101_07323

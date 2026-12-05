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

public import Papers.arxiv_2101_07323.CompletelyMonotoneKernels

import Mathlib.Analysis.Analytic.OfScalars
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.SpecialFunctions.Gamma.Deriv
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.CompletelyMonotone.Stieltjes.CompleteBernstein
import TauCeti.Analysis.CompletelyMonotone.Stieltjes.CompletelyMonotone
import TauCeti.Analysis.CompletelyMonotone.Stieltjes.Holomorphic
import TauCeti.Analysis.CompletelyMonotone.Stieltjes.Laplace
import TauCeti.Analysis.CompletelyMonotone.Stieltjes.Pick
import TauCeti.Analysis.CompletelyMonotone.Stieltjes.Reciprocal
import TauCeti.Analysis.CompletelyMonotone.Stieltjes.Uniqueness
import TauCeti.Analysis.Complex.SlitPlane
import TauCeti.MeasureTheory.Integral.Bochner.Basic

/-!
# Ultraslow Iterated-Logarithm and Fractional-Logarithmic $(\mathcal{PC})$ Kernel Pairs

Construction, Laplace transforms, regular variation, and asymptotic behavior of the
distributed-order Kochubei pair $(\theta_1, \zeta_1)$, fractional-logarithmic pairs
$(\phi_1^\delta, \psi_1^\delta)$, iterated-logarithm pairs $(\phi_n, \psi_n)$, and fractional
iterated-logarithm pairs $(\phi_n^\delta, \psi_n^\delta)$ in `arXiv:2101.07323v1`, proved under
standard Lean axioms.

## Main declarations

- `Papers.arxiv_2101_07323.isCompletelyMonotoneOnIoi_thetaKernel_one`,
  `Papers.arxiv_2101_07323.locallyIntegrableOn_thetaKernel_one`,
  `Papers.arxiv_2101_07323.realLaplaceTransform_thetaKernel_one`,
  `Papers.arxiv_2101_07323.kochubeiConj`, `Papers.arxiv_2101_07323.kochubeiPair`
- `Papers.arxiv_2101_07323.tendsto_iterLog_atTop`,
  `Papers.arxiv_2101_07323.isSlowlyVarying_iterLog`,
  `Papers.arxiv_2101_07323.ultraslowPair`, `Papers.arxiv_2101_07323.ultraslowKernel`,
  `Papers.arxiv_2101_07323.ultraslowConj`, `Papers.arxiv_2101_07323.coro_phi_psi_n`,
  `Papers.arxiv_2101_07323.not_integrableOn_ultraslowConj`
- `Papers.arxiv_2101_07323.ultraslowPowerPair`,
  `Papers.arxiv_2101_07323.ultraslowPowerKernel`,
  `Papers.arxiv_2101_07323.ultraslowPowerConj`,
  `Papers.arxiv_2101_07323.coro_phi_psi_n_delta`
- `Papers.arxiv_2101_07323.ultraslowBasePair`,
  `Papers.arxiv_2101_07323.ultraslowBaseKernel`,
  `Papers.arxiv_2101_07323.ultraslowBaseConj`, `Papers.arxiv_2101_07323.coro_phi_delta`,
  `Papers.arxiv_2101_07323.not_integrableOn_ultraslowBaseConj`

## Source correspondence

In `Non-local-Tele-_Alegria-Pozo_-Accepted-Version.tex`
(`arXiv:2101.07323v1`):

- Section 3 (``, Remark 3.11, lines 430–483):
  `ultraslowBasePair`, `coro_phi_delta`, `not_integrableOn_ultraslowBaseConj`.
- Section 3 (``, ``, lines 517–595):
  `ultraslowPair`, `coro_phi_psi_n`, `not_integrableOn_ultraslowConj`.
- Section 3 (``, lines 637–666):
  `ultraslowPowerPair`, `coro_phi_psi_n_delta`.

## Formalization Notes

- In Corollary 3.10 (line 456) and Corollary 3.16 (line 658), the proof labels
  $h_{1\delta}, h_{2\delta}$ (resp. $h_{1n}^\delta, h_{2n}^\delta$) are swapped relative to lines
  460 and 662.
- In Corollary 3.16, line 643 writes $\widehat{\psi_n}(t^{-1})$ for
  $\widehat{\psi_n^\delta}(t^{-1})$, and line 662 writes
  $\lambda^{-1}(\widehat{\phi_n}(\lambda))^\delta$ in place of
  $\lambda^{\delta - 1}(\widehat{\phi_n}(\lambda))^\delta$ (needed for
  $\widehat{\phi_n^\delta}(\lambda)\,\widehat{\psi_n^\delta}(\lambda) = \lambda^{-1}$).
- In Corollary 3.13 proof, line 552 writes $\psi_{n+1} * \varphi_{n+1} = 1$ for
  $\psi_{n+1} * \phi_{n+1} = 1$.
-/

public section
noncomputable section

namespace Papers.arxiv_2101_07323

open Asymptotics Complex Filter LaplaceTransform MeasureTheory Set
open scoped ENNReal NNReal Topology ContDiff

/-! ### 1. Common Asymptotic, Integrability, and Stieltjes–Pick Helpers -/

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

private lemma representsStieltjes_const_eq_zero_of_tendsto_zero {μ : Measure ℝ≥0} {a b : ℝ≥0}
    {S : ℝ → ℝ} (hrep : TauCeti.RepresentsStieltjes μ a b S) (h0 : Tendsto S atTop (𝓝 0)) :
    b = 0 := by
  have hlim : Tendsto (fun s : ℝ ↦ (a : ℝ) / s + (b : ℝ) + ∫ x : ℝ≥0, (s + (x : ℝ))⁻¹ ∂μ)
      atTop (𝓝 (b : ℝ)) := by
    simpa using ((tendsto_const_nhds.div_atTop tendsto_id).add
      (tendsto_const_nhds (x := (b : ℝ)))).add
      (TauCeti.tendsto_integral_inv_add_atTop_nhds_zero hrep.integrable_weight)
  exact NNReal.coe_eq_zero.mp (tendsto_nhds_unique
    (hlim.congr' ((eventually_gt_atTop (0 : ℝ)).mono
      fun s hs ↦ (hrep.eq_div_add_add_integral_inv_add hs).symm)) h0)

private lemma exists_cm_laplace_of_isStieltjesFunction_tendsto_zero {S : ℝ → ℝ}
    (hS : TauCeti.IsStieltjesFunction S) (h0 : Tendsto S atTop (𝓝 0)) :
    ∃ h : ℝ → ℝ, TauCeti.IsCompletelyMonotoneOnIoi h ∧
      LocallyIntegrableOn h (Ici 0) volume ∧
      ∀ s > 0, realLaplaceTransform h s = S s := by
  obtain ⟨a, b, μ, hrep⟩ := TauCeti.isStieltjesFunction_iff.mp hS
  obtain rfl := representsStieltjes_const_eq_zero_of_tendsto_zero hrep h0
  obtain ⟨h, hh_cm, hh_int, hh_eq⟩ := hrep.exists_isCompletelyMonotoneOnIoi
  have hh_int' : ∀ s > 0, IntegrableOn (fun t ↦ Real.exp (-s * t) * h t) (Ioi 0) volume :=
    fun s hs ↦ (hh_int s hs).congr_fun (fun _ _ ↦ by simp [neg_mul]) measurableSet_Ioi
  refine ⟨h, hh_cm, locallyIntegrableOn_of_continuousOn_integrableOn_exp
    hh_cm.contDiffOn.continuousOn (fun _ ht ↦ hh_cm.nonneg ht) (hh_int' 1 zero_lt_one),
    fun s hs ↦ ?_⟩
  rw [hh_eq s hs, NNReal.coe_zero, zero_add, realLaplaceTransform_def]
  exact setIntegral_congr_fun measurableSet_Ioi fun _ _ ↦ by simp [neg_mul]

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
  have ha0 : (a : ℝ) / normSq z = 0 := by linarith
  rw [div_eq_zero_iff, or_iff_left hz0] at ha0
  exact ⟨by exact_mod_cast ha0,
    TauCeti.MeasureTheory.measure_eq_zero_of_integral_eq_zero_of_ae_pos
      (Eventually.of_forall hpos) hint (by linarith)⟩

private lemma representsStieltjes_not_zero_of_pos {μ : Measure ℝ≥0} {a b : ℝ≥0} {S : ℝ → ℝ}
    (hrep : TauCeti.RepresentsStieltjes μ a b S) (hpos : 0 < S 1) :
    ¬ (a = 0 ∧ b = 0 ∧ μ = 0) := by
  rintro ⟨rfl, rfl, rfl⟩
  have h1 := hrep.stieltjesExtension_ofReal zero_lt_one
  rw [(TauCeti.stieltjesExtension_eq_zero_iff hrep.integrable_weight
    (ofReal_mem_slitPlane.mpr zero_lt_one)).mpr ⟨rfl, rfl, rfl⟩] at h1
  exact hpos.ne' (ofReal_eq_zero.mp h1.symm)

private lemma not_integrableOn_Ioi_of_tendsto_laplace_inv_atTop {f : ℝ → ℝ}
    (hf_nn : ∀ t > 0, 0 ≤ f t)
    (hlim : Tendsto (fun t ↦ realLaplaceTransform f t⁻¹) atTop atTop) :
    ¬ IntegrableOn f (Ioi 0) volume := by
  intro hf_int
  let C : ℝ := ∫ u in Ioi 0, f u
  have hle : ∀ t > 0, realLaplaceTransform f t⁻¹ ≤ C := fun t ht ↦ by
    have hbdd : IntegrableOn (fun u ↦ Real.exp (-t⁻¹ * u) * f u) (Ioi 0) volume := by
      refine hf_int.bdd_mul (c := 1)
        ((Continuous.continuousOn (by fun_prop)).aestronglyMeasurable measurableSet_Ioi) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with u (hu : 0 < u)
      rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      exact Real.exp_le_one_iff.mpr
        (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (inv_pos.mpr ht).le) hu.le)
    rw [realLaplaceTransform_def]
    refine setIntegral_mono_on hbdd hf_int measurableSet_Ioi fun u hu ↦
      mul_le_of_le_one_left (hf_nn u hu)
        (Real.exp_le_one_iff.mpr
          (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (inv_pos.mpr ht).le) hu.le))
  obtain ⟨t, ht1, htC⟩ := ((eventually_gt_atTop (0 : ℝ)).and (hlim.eventually_gt_atTop C)).exists
  linarith [hle t ht1]

private lemma isEquivalent_rpow {α : Type*} {F : Filter α} {f g : α → ℝ}
    (hfg : f ~[F] g) (hg_pos : ∀ᶠ x in F, 0 < g x) (δ : ℝ) :
    (fun x ↦ f x ^ δ) ~[F] (fun x ↦ g x ^ δ) := by
  have hdiv : Tendsto (fun x ↦ f x / g x) F (𝓝 1) :=
    (isEquivalent_iff_tendsto_one (hg_pos.mono fun _ h ↦ h.ne')).mp hfg
  have hf_pos : ∀ᶠ x in F, 0 < f x := by
    filter_upwards [hg_pos, hdiv.eventually (lt_mem_nhds zero_lt_one)] with x hgx hx
    exact (div_pos_iff_of_pos_right hgx).mp hx
  have hpow : Tendsto (fun x ↦ (f x / g x) ^ δ) F (𝓝 1) := by
    simpa only [Real.one_rpow] using hdiv.rpow_const (p := δ) (Or.inl one_ne_zero)
  refine (isEquivalent_iff_tendsto_one (hg_pos.mono fun _ h ↦
    (Real.rpow_pos_of_pos h δ).ne')).mpr (hpow.congr' ?_)
  filter_upwards [hf_pos, hg_pos] with x hfx hgx
  rw [Pi.div_apply]; exact Real.div_rpow hfx.le hgx.le δ

private lemma log_div_sub_one_pos {s : ℝ} (hs : 0 < s) (hs1 : s ≠ 1) :
    0 < Real.log s / (s - 1) := by
  rcases lt_or_gt_of_ne hs1 with hlt | hgt
  · exact div_pos_of_neg_of_neg (Real.log_neg hs hlt) (sub_neg.mpr hlt)
  · exact div_pos (Real.log_pos hgt) (sub_pos.mpr hgt)

private lemma exists_rpow_pcKernelPair {f g : ℝ → ℝ}
    (hf_cm : TauCeti.IsCompletelyMonotoneOnIoi f) (hg_cm : TauCeti.IsCompletelyMonotoneOnIoi g)
    (hf_loc : LocallyIntegrableOn f (Ici 0) volume)
    (hg_loc : LocallyIntegrableOn g (Ici 0) volume)
    (hmul_fg : ∀ s > 0, realLaplaceTransform f s * realLaplaceTransform g s = 1 / s)
    {δ : ℝ} (hδ₀ : 0 < δ) (hδ₁ : δ < 1) :
    ∃ φ ψ : ℝ → ℝ, TauCeti.IsCompletelyMonotoneOnIoi φ ∧ TauCeti.IsCompletelyMonotoneOnIoi ψ ∧
      LocallyIntegrableOn φ (Ici 0) volume ∧ LocallyIntegrableOn ψ (Ici 0) volume ∧
      IsPCKernelPair φ ψ ∧
      (∀ s > 0, realLaplaceTransform φ s = s ^ (δ - 1) * realLaplaceTransform f s ^ δ) ∧
      (∀ s > 0, realLaplaceTransform ψ s = realLaplaceTransform g s ^ δ) := by
  have h1δ₀ : 0 < 1 - δ := sub_pos.mpr hδ₁
  have h1δ_lt : 1 - δ < 1 := by linarith
  have hpos_of : ∀ {h₁ h₂ : ℝ → ℝ}, TauCeti.IsCompletelyMonotoneOnIoi h₁ →
      (∀ s > 0, realLaplaceTransform h₁ s * realLaplaceTransform h₂ s = 1 / s) →
      ∀ s > 0, 0 < realLaplaceTransform h₁ s := fun {h₁ _} hcm hm s hs ↦
    lt_of_le_of_ne (realLaplaceTransform_nonneg_of_nonneg (fun _ ht ↦ hcm.nonneg ht) s)
      fun h0 ↦ by
        have h := hm s hs; rw [← h0, zero_mul] at h; exact (one_div_pos.mpr hs).ne' h.symm
  have hf_pos := hpos_of hf_cm hmul_fg
  have hg_pos := hpos_of hg_cm fun s hs ↦ by rw [mul_comm]; exact hmul_fg s hs
  obtain ⟨h₁, hh₁_loc, hh₁_cm, hh₁_lap⟩ := exists_cm_laplace_comp_of_tendsto_zero
    hf_loc (locallyIntegrableOn_rlKernel h1δ₀) hf_cm
    (isCompletelyMonotoneOnIoi_rlKernel h1δ₀ h1δ_lt.le) (tendsto_rlKernel_atTop_zero h1δ_lt)
  obtain ⟨h₂, hh₂_loc, hh₂_cm, hh₂_lap⟩ := exists_cm_laplace_comp_of_tendsto_zero
    hg_loc (locallyIntegrableOn_rlKernel h1δ₀) hg_cm
    (isCompletelyMonotoneOnIoi_rlKernel h1δ₀ h1δ_lt.le) (tendsto_rlKernel_atTop_zero h1δ_lt)
  let φ : ℝ → ℝ := halfLineConv (rlKernel (1 - δ)) h₁
  have hφ_cont : ContinuousOn φ (Ioi 0) := continuousOn_halfLineConv_Ioi_of_cm
    (locallyIntegrableOn_rlKernel h1δ₀) hh₁_loc
    (isCompletelyMonotoneOnIoi_rlKernel h1δ₀ h1δ_lt.le) hh₁_cm
  have hφ_nn : ∀ t > 0, 0 ≤ φ t := fun t _ ↦ by
    dsimp only [φ]
    rw [halfLineConv_apply, Measure.restrict_congr_set Ioo_ae_eq_Icc.symm]
    exact setIntegral_nonneg measurableSet_Ioo fun u hu ↦
      mul_nonneg (rlKernel_nonneg h1δ₀ hu.1) (hh₁_cm.nonneg (sub_pos.mpr hu.2))
  have hφ_int : ∀ s > 0, IntegrableOn (fun t ↦ Real.exp (-s * t) * φ t) (Ioi 0) volume :=
    fun s hs ↦ integrableOn_exp_neg_mul_halfLineConv (integrableOn_exp_neg_mul_rlKernel h1δ₀ hs)
      (integrableOn_exp_neg_mul_of_antitoneOn hh₁_loc (fun _ ht ↦ hh₁_cm.nonneg ht)
        (antitoneOn_of_isCompletelyMonotoneOnIoi hh₁_cm) hs)
  have hφ_loc : LocallyIntegrableOn φ (Ici 0) volume :=
    locallyIntegrableOn_of_continuousOn_integrableOn_exp hφ_cont hφ_nn (hφ_int 1 zero_lt_one)
  have mul_rl (u : ℝ) (hu : 0 < u) : u * realLaplaceTransform (rlKernel (1 - δ)) u = u ^ δ := by
    rw [realLaplaceTransform_rlKernel h1δ₀ hu]; conv_lhs => lhs; rw [← Real.rpow_one u]
    rw [← Real.rpow_add hu]; congr 1; ring
  have hφ_lap : ∀ s > 0, realLaplaceTransform φ s = s ^ (δ - 1) * realLaplaceTransform f s ^ δ :=
    fun s hs ↦ by
      dsimp only [φ]
      rw [realLaplaceTransform_halfLineConv (integrableOn_exp_neg_mul_rlKernel h1δ₀ hs)
        (integrableOn_exp_neg_mul_of_antitoneOn hh₁_loc (fun _ ht ↦ hh₁_cm.nonneg ht)
          (antitoneOn_of_isCompletelyMonotoneOnIoi hh₁_cm) hs),
        realLaplaceTransform_rlKernel h1δ₀ hs, hh₁_lap s hs, mul_rl _ (hf_pos s hs), neg_sub]
  have hh₂_eq : ∀ s > 0, realLaplaceTransform h₂ s = realLaplaceTransform g s ^ δ :=
    fun s hs ↦ by rw [hh₂_lap s hs, mul_rl _ (hg_pos s hs)]
  have hmul : ∀ s > 0, realLaplaceTransform φ s * realLaplaceTransform h₂ s = 1 / s :=
    fun s hs ↦ by
      rw [hφ_lap s hs, hh₂_eq s hs, mul_assoc,
        ← Real.mul_rpow (hf_pos s hs).le (hg_pos s hs).le, hmul_fg s hs, one_div,
        Real.inv_rpow hs.le, ← Real.rpow_neg hs.le, ← Real.rpow_add hs,
        show (δ - 1) + -δ = -1 by ring, Real.rpow_neg_one]
  have hφ_cm : TauCeti.IsCompletelyMonotoneOnIoi φ :=
    isCompletelyMonotoneOnIoi_of_cm_laplace_mul_eq hφ_cont hh₂_cm hh₂_loc hmul
  exact ⟨φ, h₂, hφ_cm, hh₂_cm, hφ_loc, hh₂_loc,
    isPCKernelPair_of_cm_laplace_mul_eq hφ_cm hh₂_cm hφ_loc hh₂_loc hmul, hφ_lap, hh₂_eq⟩

private noncomputable def entireE (w : ℂ) : ℂ :=
  ∑' k : ℕ, (-w) ^ k / ((k + 1).factorial : ℂ)

private lemma summable_entireE (w : ℂ) :
    Summable (fun k : ℕ ↦ (-w) ^ k / ((k + 1).factorial : ℂ)) := by
  refine (Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun k ↦ ?_)
    (NormedSpace.norm_expSeries_div_summable (-w))).of_norm
  simp only [norm_div, Complex.norm_natCast]
  exact div_le_div_of_nonneg_left (norm_nonneg _) (by positivity)
    (by exact_mod_cast Nat.factorial_le (Nat.le_succ k))

private lemma mul_entireE (w : ℂ) : w * entireE w = 1 - Complex.exp (-w) := by
  have hexp : Complex.exp (-w) = ∑' k : ℕ, (-w) ^ k / (k.factorial : ℂ) := by
    rw [Complex.exp_eq_exp_ℂ, NormedSpace.exp_eq_tsum_div]
  have hsplit := (NormedSpace.expSeries_div_summable (-w)).tsum_eq_zero_add
  rw [← hexp] at hsplit
  have htail : (∑' k : ℕ, (-w) ^ (k + 1) / ((k + 1).factorial : ℂ)) = -w * entireE w := by
    rw [entireE, ← tsum_mul_left]
    exact tsum_congr fun k ↦ by rw [pow_succ', mul_div_assoc]
  rw [show (-w) ^ 0 / ((0 : ℕ).factorial : ℂ) = 1 by simp, htail] at hsplit
  rw [hsplit]; ring

private lemma entireE_eq_div {w : ℂ} (hw : w ≠ 0) : entireE w = (1 - Complex.exp (-w)) / w := by
  rw [← mul_entireE, mul_div_cancel_left₀ _ hw]

private lemma analyticOnNhd_entireE : AnalyticOnNhd ℂ entireE univ := fun w _ ↦ by
  by_cases hw : w = 0
  · subst hw
    let c : ℕ → ℂ := fun k ↦ (-1 : ℂ) ^ k / ((k + 1).factorial : ℂ)
    let p := FormalMultilinearSeries.ofScalars ℂ c
    have hp_rad : (1 : ℝ≥0∞) ≤ p.radius := by
      refine FormalMultilinearSeries.le_radius_of_summable_norm p (r := 1) ?_
      refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun k ↦ ?_)
        (NormedSpace.norm_expSeries_div_summable (1 : ℂ))
      simp only [p, FormalMultilinearSeries.ofScalars_norm, c, NNReal.coe_one, one_pow, mul_one,
        norm_div, norm_pow, norm_neg, norm_one, Complex.norm_natCast]
      exact div_le_div_of_nonneg_left zero_le_one (by positivity)
        (by exact_mod_cast Nat.factorial_le (Nat.le_succ k))
    have hball : HasFPowerSeriesOnBall entireE p 0 1 :=
      { r_le := hp_rad, r_pos := zero_lt_one, hasSum := fun {y} _ ↦ by
          rw [zero_add, show (fun k : ℕ ↦ p k (fun _ ↦ y)) =
            fun k ↦ (-y) ^ k / ((k + 1).factorial : ℂ) from funext fun k ↦ by
              rw [FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul]
              simp only [c, neg_eq_neg_one_mul y, mul_pow, div_mul_eq_mul_div]]
          exact (summable_entireE y).hasSum }
    exact hball.analyticAt
  · exact ((analyticAt_const.sub analyticAt_id.neg.cexp).div analyticAt_id hw).congr
      (Filter.eventuallyEq_iff_exists_mem.mpr ⟨{0}ᶜ, isOpen_ne.mem_nhds hw,
        fun z hz ↦ (entireE_eq_div hz).symm⟩)

private lemma entireE_eq_intervalIntegral (w : ℂ) :
    entireE w = ∫ δ in (0 : ℝ)..1, Complex.exp (-(δ : ℂ) * w) := by
  by_cases hw : w = 0
  · subst hw; rw [entireE, (summable_entireE 0).tsum_eq_zero_add]; simp
  · have hint : ∀ δ ∈ uIcc (0 : ℝ) 1,
        HasDerivAt (fun x : ℝ ↦ (-w)⁻¹ * Complex.exp (-(x : ℂ) * w))
          (Complex.exp (-(δ : ℂ) * w)) δ := fun δ _ ↦ by
      have hd := (Complex.hasDerivAt_exp (-(δ : ℂ) * w)).comp δ
        ((hasDerivAt_id δ).ofReal_comp.neg.mul_const w)
      refine (hd.const_mul (-w)⁻¹).congr_deriv ?_
      simp only [Complex.ofReal_one]; field_simp [hw]
    have hcont : IntervalIntegrable (fun δ : ℝ ↦ Complex.exp (-(δ : ℂ) * w)) volume 0 1 :=
      (Complex.continuous_exp.comp
        ((Complex.continuous_ofReal.neg).mul continuous_const)).intervalIntegrable 0 1
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hint hcont, entireE_eq_div hw]
    simp only [Complex.ofReal_one, neg_mul, Complex.ofReal_zero, neg_zero, zero_mul,
      Complex.exp_zero, mul_one]
    field_simp [hw]; ring

private lemma exists_next_conj_of_cm {ψ : ℝ → ℝ}
    (hψ_cm : TauCeti.IsCompletelyMonotoneOnIoi ψ) (hψ_loc : LocallyIntegrableOn ψ (Ici 0) volume)
    (hψ_pos : ∀ s > 0, 0 < realLaplaceTransform ψ s) :
    ∃ ψ' : ℝ → ℝ, TauCeti.IsCompletelyMonotoneOnIoi ψ' ∧
      LocallyIntegrableOn ψ' (Ici 0) volume ∧
      ∀ s > 0, realLaplaceTransform ψ' s =
        if realLaplaceTransform ψ s = 1 then 1
        else realLaplaceTransform ψ s * Real.log (realLaplaceTransform ψ s) /
          (realLaplaceTransform ψ s - 1) := by
  let S : ℝ → ℝ := realLaplaceTransform ψ
  have hψ_anti := antitoneOn_of_isCompletelyMonotoneOnIoi hψ_cm
  have hS_st : TauCeti.IsStieltjesFunction S := by
    refine (TauCeti.isStieltjesFunction_const_add_integral_exp_neg_mul 0 hψ_cm fun s hs ↦
      (integrableOn_exp_neg_mul_of_antitoneOn hψ_loc (fun _ ht ↦ hψ_cm.nonneg ht)
        hψ_anti hs).congr_fun (fun _ _ ↦ by simp [neg_mul]) measurableSet_Ioi).congr
      fun _ _ ↦ by simp only [S, realLaplaceTransform_def, NNReal.coe_zero, zero_add, neg_mul]
  have hS_zero : Tendsto S atTop (𝓝 0) :=
    tendsto_realLaplaceTransform_atTop_zero_of_antitoneOn hψ_loc (fun _ ht ↦ hψ_cm.nonneg ht)
      hψ_anti
  obtain ⟨a, b, μ, hrep⟩ := TauCeti.isStieltjesFunction_iff.mp hS_st
  obtain rfl := representsStieltjes_const_eq_zero_of_tendsto_zero hrep hS_zero
  have hμ := hrep.integrable_weight
  have hdata : ¬ (a = 0 ∧ μ = 0) := fun ⟨ha, hμ0⟩ ↦
    representsStieltjes_not_zero_of_pos hrep (hψ_pos 1 zero_lt_one) ⟨ha, rfl, hμ0⟩
  let F : ℂ → ℂ := TauCeti.stieltjesExtension μ a 0
  have hF_slit : ∀ z ∈ slitPlane, F z ∈ slitPlane := fun z hz ↦ by
    rcases eq_or_ne z.im 0 with him0 | him_ne
    · have hz_re : 0 < z.re := (mem_slitPlane_iff.mp hz).resolve_right (not_not.mpr him0)
      have hFz : F z = (S z.re : ℂ) :=
        (Complex.ext rfl (by simpa using him0) : z = (z.re : ℂ)) ▸
          hrep.stieltjesExtension_ofReal hz_re
      exact hFz ▸ ofReal_mem_slitPlane.mpr (hψ_pos z.re hz_re)
    · exact mem_slitPlane_iff.mpr (Or.inr (im_stieltjesExtension_zero_const_ne_zero hμ hdata
        hz him_ne))
  let G : ℂ → ℂ := fun z ↦ entireE (Complex.log (F z))
  have hG_an : AnalyticOnNhd ℂ G slitPlane := fun z hz ↦
    AnalyticAt.comp (g := entireE) (f := fun w ↦ Complex.log (F w))
      (analyticOnNhd_entireE (Complex.log (F z)) (mem_univ _))
      ((TauCeti.analyticOnNhd_stieltjesExtension z hz).clog (hF_slit z hz))
  let g_real : ℝ → ℝ := fun s ↦ if S s = 1 then 1 else (S s - 1) / (S s * Real.log (S s))
  have hg_pos : ∀ s : ℝ, 0 < s → 0 < g_real s := fun s hs ↦ by
    dsimp only [g_real]
    by_cases hs1 : S s = 1
    · simp [hs1]
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hs1)]
      exact div_pos_iff.mpr (by
        rcases lt_or_gt_of_ne hs1 with hlt | hgt
        · right; exact ⟨sub_neg.mpr hlt, mul_neg_of_pos_of_neg (hψ_pos s hs)
            (Real.log_neg (hψ_pos s hs) hlt)⟩
        · left; exact ⟨sub_pos.mpr hgt, mul_pos (hψ_pos s hs) (Real.log_pos hgt)⟩)
  have hG_real : ∀ s : ℝ, 0 < s → G s = (g_real s : ℂ) := fun s hs ↦ by
    have hlog : Complex.log (F s) = (Real.log (S s) : ℂ) := by
      dsimp only [F]
      rw [hrep.stieltjesExtension_ofReal hs, ← Complex.ofReal_log (hψ_pos s hs).le]
    dsimp only [G]; rw [hlog]
    by_cases hs1 : S s = 1
    · simp only [g_real, hs1, ↓reduceIte, Real.log_one, Complex.ofReal_zero, Complex.ofReal_one]
      rw [entireE, (summable_entireE 0).tsum_eq_zero_add]; simp
    · have hlog_ne : Real.log (S s) ≠ 0 :=
        Real.log_ne_zero_of_pos_of_ne_one (hψ_pos s hs) hs1
      rw [entireE_eq_div (ofReal_ne_zero.mpr hlog_ne), ← Complex.ofReal_neg,
        ← Complex.ofReal_exp, Real.exp_neg, Real.exp_log (hψ_pos s hs)]
      dsimp only [g_real]; rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hs1)]
      dsimp only [S] at *
      push_cast; field_simp [(hψ_pos s hs).ne', hlog_ne]
  have hG_im : ∀ z ∈ UpperHalfPlane.upperHalfPlaneSet, 0 ≤ (G z).im := fun z hz ↦ by
    have hz_im : 0 < z.im := hz
    have hz_slit : z ∈ slitPlane := mem_slitPlane_iff.mpr (Or.inr hz_im.ne')
    have hF_lt : (F z).im < 0 := lt_of_le_of_ne
      (nonpos_of_mul_nonpos_right
        (TauCeti.im_mul_im_stieltjesExtension_nonpos μ a 0 z) hz_im)
      (im_stieltjesExtension_zero_const_ne_zero hμ hdata hz_slit hz_im.ne')
    have harg_neg : Complex.arg (F z) < 0 := Complex.arg_neg_iff.mpr hF_lt
    have harg_pi : -Real.pi < Complex.arg (F z) := Complex.neg_pi_lt_arg (F z)
    let w : ℂ := Complex.log (F z)
    have hint : IntervalIntegrable (fun δ : ℝ ↦ Complex.exp (-(δ : ℂ) * w)) volume 0 1 :=
      (Complex.continuous_exp.comp
        ((Complex.continuous_ofReal.neg).mul continuous_const)).intervalIntegrable 0 1
    change 0 ≤ Complex.imCLM (entireE w)
    rw [entireE_eq_intervalIntegral,
      ← ContinuousLinearMap.intervalIntegral_comp_comm Complex.imCLM hint]
    refine intervalIntegral.integral_nonneg zero_le_one fun δ hδ ↦ ?_
    change 0 ≤ (Complex.exp (-(δ : ℂ) * w)).im
    rw [Complex.exp_im, show (-(δ : ℂ) * w).im = -δ * Complex.arg (F z) by
      simp [w, Complex.log_im]]
    exact mul_nonneg (Real.exp_pos _).le (Real.sin_nonneg_of_nonneg_of_le_pi
      (by nlinarith [hδ.1, harg_neg])
      (by have : δ * (-Complex.arg (F z)) ≤ 1 * (-Complex.arg (F z)) :=
            mul_le_mul_of_nonneg_right hδ.2 (neg_nonneg.mpr harg_neg.le)
          linarith))
  obtain ⟨B, hB_cbf, hB_eq⟩ := TauCeti.exists_isCompleteBernsteinFunction_eqOn_of_analyticOnNhd
    hG_an hG_real hG_im fun s hs ↦ (hg_pos s hs).le
  have hB_inv_zero : Tendsto (fun s ↦ (B s)⁻¹) atTop (𝓝 0) := by
    have hmul_log_zero : Tendsto (fun x : ℝ ↦ x * Real.log x) (𝓝[>] 0) (𝓝 0) :=
      (tendsto_log_mul_rpow_nhdsGT_zero zero_lt_one).congr'
        (eventually_mem_nhdsWithin.mono fun x _ ↦ by rw [Real.rpow_one, mul_comm])
    have hS_mul_log : Tendsto (fun s ↦ S s * Real.log (S s)) atTop (𝓝 0) :=
      hmul_log_zero.comp
        (tendsto_nhdsWithin_iff.mpr ⟨hS_zero, (eventually_gt_atTop (0 : ℝ)).mono hψ_pos⟩)
    have hquot : Tendsto (fun s ↦ S s * Real.log (S s) / (S s - 1)) atTop (𝓝 0) := by
      have h := hS_mul_log.div (hS_zero.sub tendsto_const_nhds) (by norm_num : (0 : ℝ) - 1 ≠ 0)
      rw [zero_div] at h
      exact h.congr (fun _ ↦ rfl)
    refine hquot.congr' ((eventually_gt_atTop (0 : ℝ)).and
      (hS_zero.eventually (Iio_mem_nhds zero_lt_one)) |>.mono fun s ⟨hs, hs1⟩ ↦ ?_)
    dsimp only; rw [hB_eq hs]; dsimp only [g_real]
    rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hs1.ne), inv_div]
  obtain ⟨ψ', hψ'_cm, hψ'_loc, hψ'_lap⟩ :=
    exists_cm_laplace_of_isStieltjesFunction_tendsto_zero
      hB_cbf.isStieltjesFunction_inv hB_inv_zero
  refine ⟨ψ', hψ'_cm, hψ'_loc, fun s hs ↦ ?_⟩
  rw [hψ'_lap s hs, hB_eq hs]; dsimp only [g_real]
  by_cases hs1 : realLaplaceTransform ψ s = 1
  · have hSs : S s = 1 := hs1
    simp [hs1, hSs]
  · have hSs : S s ≠ 1 := hs1
    rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hSs),
      ite_eq_right_iff.mpr (fun h ↦ absurd h hs1), inv_div]

/-! ### 2. Distributed-Order Kernel `thetaKernel 1` and Kochubei Conjugate $\zeta_1$ -/

private noncomputable def thetaIntegrand (t α : ℝ) : ℝ :=
  t ^ (α - 1) * (α / Real.Gamma (α + 1))

private lemma rlKernel_eq_thetaIntegrand {t α : ℝ} (hα : 0 ≤ α) :
    rlKernel α t = thetaIntegrand t α := by
  rcases eq_or_lt_of_le hα with rfl | hpos
  · simp [rlKernel_apply, thetaIntegrand]
  · rw [rlKernel_apply, thetaIntegrand, Real.Gamma_add_one hpos.ne']
    field_simp [hpos.ne', (Real.Gamma_pos_of_pos hpos).ne']

private lemma continuousOn_thetaIntegrand_prod {a b : ℝ} (ha : 0 < a) :
    ContinuousOn (fun p : ℝ × ℝ ↦ thetaIntegrand p.1 p.2) (Icc a b ×ˢ Icc 0 1) := by
  have hpow : ContinuousOn (fun p : ℝ × ℝ ↦ p.1 ^ (p.2 - 1)) (Icc a b ×ˢ Icc 0 1) :=
    ContinuousOn.rpow continuousOn_fst (continuousOn_snd.sub continuousOn_const)
      fun p hp ↦ Or.inl (ha.trans_le hp.1.1).ne'
  have hgam : ContinuousOn (fun p : ℝ × ℝ ↦ Real.Gamma (p.2 + 1)) (Icc a b ×ˢ Icc 0 1) :=
    fun p hp ↦ ((Real.differentiableAt_Gamma fun m h ↦ by
      have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
      change p.2 + 1 = -↑m at h; linarith [hp.2.1]).continuousAt.comp
        (continuousAt_snd.add continuousAt_const)).continuousWithinAt
  exact hpow.mul (continuousOn_snd.div hgam fun p hp ↦
    (Real.Gamma_pos_of_pos (by linarith [hp.2.1])).ne')

private lemma continuousOn_thetaIntegrand_Icc {t : ℝ} (ht : 0 < t) :
    ContinuousOn (thetaIntegrand t) (Icc 0 1) :=
  (continuousOn_thetaIntegrand_prod (a := t) (b := t) ht).comp
    (continuousOn_const.prodMk continuousOn_id) fun _ hα ↦ ⟨⟨le_rfl, le_rfl⟩, hα⟩

/-- Strict positivity of $\theta_1(t) = \int_0^1 g_\alpha(t)\,\mathrm{d}\alpha$ for $t > 0$. -/
theorem thetaKernel_one_pos {t : ℝ} (ht : 0 < t) : 0 < thetaKernel 1 t := by
  rw [thetaKernel_apply, iterDistKernel_one,
    intervalIntegral.integral_congr (g := thetaIntegrand t) fun α hα ↦ by
      rw [uIcc_of_le zero_le_one] at hα; exact rlKernel_eq_thetaIntegrand hα.1]
  refine intervalIntegral.integral_pos zero_lt_one (continuousOn_thetaIntegrand_Icc ht)
    (fun α hα ↦ mul_nonneg (Real.rpow_pos_of_pos ht _).le
      (div_nonneg hα.1.le (Real.Gamma_pos_of_pos (by linarith [hα.1])).le))
    ⟨1, ⟨zero_le_one, le_rfl⟩, by simp [thetaIntegrand, Real.Gamma_add_one]⟩

private lemma continuousOn_thetaKernel_one : ContinuousOn (thetaKernel 1) (Ioi 0) := by
  have heq : thetaKernel 1 = fun t ↦ ∫ α in (0 : ℝ)..1, thetaIntegrand t α := funext fun t ↦ by
    rw [thetaKernel_apply, iterDistKernel_one]
    exact intervalIntegral.integral_congr (g := thetaIntegrand t) fun α hα ↦ by
      rw [uIcc_of_le zero_le_one] at hα; exact rlKernel_eq_thetaIntegrand hα.1
  rw [heq]
  intro t₀ (ht₀ : 0 < t₀)
  refine ContinuousAt.continuousWithinAt ?_
  obtain ⟨C, hC⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn
    (continuousOn_thetaIntegrand_prod (a := t₀ / 2) (b := 2 * t₀) (half_pos ht₀))
  have hnhds : Ioo (t₀ / 2) (2 * t₀) ∈ 𝓝 t₀ :=
    Ioo_mem_nhds (half_lt_self ht₀) (by linarith)
  refine intervalIntegral.continuousAt_of_dominated_interval (bound := fun _ ↦ C) ?_ ?_
    intervalIntegrable_const ?_
  · filter_upwards [hnhds] with t ht
    exact ((continuousOn_thetaIntegrand_Icc (by linarith [ht.1])).mono (by
      rw [uIoc_of_le zero_le_one]; exact Ioc_subset_Icc_self)).aestronglyMeasurable
      measurableSet_uIoc
  · filter_upwards [hnhds] with t ht
    filter_upwards with α hα
    rw [uIoc_of_le zero_le_one] at hα
    exact hC (t, α) ⟨⟨ht.1.le, ht.2.le⟩, Ioc_subset_Icc_self hα⟩
  · filter_upwards with α _
    have hcont_pow : ContinuousAt (fun t : ℝ ↦ t ^ (α - 1)) t₀ :=
      ContinuousAt.rpow continuousAt_id continuousAt_const (Or.inl ht₀.ne')
    exact hcont_pow.mul continuousAt_const

private lemma integrableOn_prod_thetaIntegrand {s : ℝ} (hs : 0 < s) :
    Integrable (fun p : ℝ × ℝ ↦ Real.exp (-s * p.1) * thetaIntegrand p.1 p.2)
      ((volume.restrict (Ioi 0)).prod (volume.restrict (Ioc 0 1))) := by
  let F : ℝ × ℝ → ℝ := fun p ↦ Real.exp (-s * p.1) * thetaIntegrand p.1 p.2
  have hcont : ContinuousOn F (Ioi 0 ×ˢ Ioc 0 1) := by
    have hgam : ContinuousOn (fun p : ℝ × ℝ ↦ Real.Gamma (p.2 + 1)) (Ioi 0 ×ˢ Ioc 0 1) :=
      fun p hp ↦ ((Real.differentiableAt_Gamma fun m h ↦ by
        have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
        change p.2 + 1 = -↑m at h; linarith [hp.2.1]).continuousAt.comp
          (continuousAt_snd.add continuousAt_const)).continuousWithinAt
    have hpow : ContinuousOn (fun p : ℝ × ℝ ↦ p.1 ^ (p.2 - 1)) (Ioi 0 ×ˢ Ioc 0 1) :=
      ContinuousOn.rpow continuousOn_fst (continuousOn_snd.sub continuousOn_const)
        fun _ hp ↦ Or.inl hp.1.ne'
    exact (Continuous.continuousOn (by fun_prop)).mul
      (hpow.mul (continuousOn_snd.div hgam fun p hp ↦
        (Real.Gamma_pos_of_pos (by linarith [hp.2.1])).ne'))
  have haesm :
      AEStronglyMeasurable F ((volume.restrict (Ioi 0)).prod (volume.restrict (Ioc 0 1))) := by
    rw [Measure.prod_restrict]
    exact hcont.aestronglyMeasurable (measurableSet_Ioi.prod measurableSet_Ioc)
  refine (integrable_prod_iff' haesm).mpr ⟨?_, ?_⟩
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with α hα
    exact (integrableOn_exp_neg_mul_rlKernel hα.1 hs).congr_fun
      (fun _ _ ↦ by simp only [F, rlKernel_eq_thetaIntegrand hα.1.le]) measurableSet_Ioi
  · have h_int : IntegrableOn (fun α : ℝ ↦ s ^ (-α)) (Ioc 0 1) volume :=
      ((Continuous.rpow continuous_const continuous_neg fun _ ↦
        Or.inl hs.ne').continuousOn.integrableOn_compact isCompact_Icc).mono_set
        Ioc_subset_Icc_self
    refine h_int.congr_fun (fun α hα ↦ ?_) measurableSet_Ioc
    have heq : ∫ t in Ioi 0, ‖F (t, α)‖ = realLaplaceTransform (rlKernel α) s := by
      rw [realLaplaceTransform_def]
      refine setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ ?_
      dsimp only [F]
      rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_pos _).le (by
        dsimp only [thetaIntegrand]
        exact mul_nonneg (Real.rpow_pos_of_pos ht _).le
          (div_nonneg hα.1.le (Real.Gamma_pos_of_pos (by linarith [hα.1])).le))),
        rlKernel_eq_thetaIntegrand hα.1.le]
    rw [heq, realLaplaceTransform_rlKernel hα.1 hs]

/-- Exponentially damped integrability of $\theta_1$ on $(0, \infty)$ for every $s > 0$. -/
theorem integrableOn_exp_neg_mul_thetaKernel_one {s : ℝ} (hs : 0 < s) :
    IntegrableOn (fun t ↦ Real.exp (-s * t) * thetaKernel 1 t) (Ioi 0) volume := by
  refine (integrableOn_prod_thetaIntegrand hs).integral_prod_left.congr
    (ae_restrict_of_ae (Eventually.of_forall fun t ↦ ?_))
  dsimp only
  rw [thetaKernel_apply, iterDistKernel_one, ← intervalIntegral.integral_const_mul,
    intervalIntegral.integral_of_le zero_le_one]
  exact setIntegral_congr_fun measurableSet_Ioc fun α hα ↦ by
    rw [rlKernel_eq_thetaIntegrand hα.1.le]

/-- Exact unilateral real Laplace transform of $\theta_1$ for $\lambda > 0$. -/
theorem realLaplaceTransform_thetaKernel_one {s : ℝ} (hs : 0 < s) :
    realLaplaceTransform (thetaKernel 1) s =
      if s = 1 then 1 else (s - 1) / (s * Real.log s) := by
  have hprod := integrableOn_prod_thetaIntegrand hs
  have hLHS : realLaplaceTransform (thetaKernel 1) s =
      ∫ t in Ioi 0, ∫ α in Ioc 0 1, Real.exp (-s * t) * thetaIntegrand t α := by
    rw [realLaplaceTransform_def]
    refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
    rw [thetaKernel_apply, iterDistKernel_one, ← intervalIntegral.integral_const_mul,
      intervalIntegral.integral_of_le zero_le_one]
    exact setIntegral_congr_fun measurableSet_Ioc fun α hα ↦ by
      rw [rlKernel_eq_thetaIntegrand hα.1.le]
  have hfub : ∫ t in Ioi 0, ∫ α in Ioc 0 1, Real.exp (-s * t) * thetaIntegrand t α =
      ∫ α in Ioc 0 1, ∫ t in Ioi 0, Real.exp (-s * t) * thetaIntegrand t α := by
    rw [← MeasureTheory.integral_prod _ hprod, MeasureTheory.integral_prod_symm _ hprod]
  have hRHS : ∫ α in Ioc 0 1, ∫ t in Ioi 0, Real.exp (-s * t) * thetaIntegrand t α =
      ∫ α in (0 : ℝ)..1, s ^ (-α) := by
    rw [intervalIntegral.integral_of_le zero_le_one]
    refine setIntegral_congr_fun measurableSet_Ioc fun α hα ↦ ?_
    have heq : ∫ t in Ioi 0, Real.exp (-s * t) * thetaIntegrand t α =
        realLaplaceTransform (rlKernel α) s := by
      rw [realLaplaceTransform_def]
      exact setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ by
        rw [rlKernel_eq_thetaIntegrand hα.1.le]
    rw [heq, realLaplaceTransform_rlKernel hα.1 hs]
  rw [hLHS, hfub, hRHS]
  by_cases hs1 : s = 1
  · subst hs1; simp
  · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hs1)]
    have hlog : Real.log s ≠ 0 := Real.log_ne_zero_of_pos_of_ne_one hs hs1
    have hint : ∀ α ∈ uIcc (0 : ℝ) 1,
        HasDerivAt (fun x : ℝ ↦ (-Real.log s)⁻¹ * Real.exp (-Real.log s * x)) (s ^ (-α)) α :=
      fun α _ ↦ by
        have hd : HasDerivAt (fun x : ℝ ↦ (-Real.log s)⁻¹ * Real.exp (-Real.log s * x))
            ((-Real.log s)⁻¹ * (Real.exp (-Real.log s * α) * (-Real.log s))) α := by
          simpa [mul_comm] using
            (((hasDerivAt_id α).const_mul (-Real.log s)).exp).const_mul (-Real.log s)⁻¹
        have hs_eq : (-Real.log s)⁻¹ * (Real.exp (-Real.log s * α) * (-Real.log s)) =
            s ^ (-α) := by
          rw [mul_comm (Real.exp _) (-Real.log s), ← mul_assoc,
            inv_mul_cancel₀ (neg_ne_zero.mpr hlog), one_mul, Real.rpow_def_of_pos hs, neg_mul,
            mul_comm]
          ring_nf
        exact hs_eq ▸ hd
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hint
      ((Continuous.rpow continuous_const continuous_neg fun _ ↦ Or.inl hs.ne').intervalIntegrable
        0 1)
    rw [hftc, mul_one, mul_zero, Real.exp_zero, Real.exp_neg, Real.exp_log hs]
    field_simp [hs.ne', hlog]; ring

/-- Local integrability of $\theta_1$ on $[0, \infty)$. -/
theorem locallyIntegrableOn_thetaKernel_one :
    LocallyIntegrableOn (thetaKernel 1) (Ici 0) volume :=
  locallyIntegrableOn_of_continuousOn_integrableOn_exp continuousOn_thetaKernel_one
    (fun _ ht ↦ (thetaKernel_one_pos ht).le)
    (integrableOn_exp_neg_mul_thetaKernel_one zero_lt_one)

private lemma exists_kochubeiConj :
    ∃ ζ : ℝ → ℝ, TauCeti.IsCompletelyMonotoneOnIoi ζ ∧ LocallyIntegrableOn ζ (Ici 0) volume ∧
      ∀ s > 0, realLaplaceTransform ζ s = if s = 1 then 1 else Real.log s / (s - 1) := by
  obtain ⟨ζ, hcm, hloc, hlap⟩ := exists_next_conj_of_cm
    (TauCeti.isCompletelyMonotone_const zero_le_one).isCompletelyMonotoneOnIoi
    (locallyIntegrableOn_const 1) fun s hs ↦ by
      rw [realLaplaceTransform_const_one hs]; exact one_div_pos.mpr hs
  refine ⟨ζ, hcm, hloc, fun s hs ↦ ?_⟩
  rw [hlap s hs, realLaplaceTransform_const_one hs]
  by_cases hs1 : s = 1
  · subst hs1; simp
  · have hinv1 : (1 : ℝ) / s ≠ 1 := fun h ↦ hs1 (by rw [one_div, inv_eq_one] at h; exact h)
    rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hinv1),
      ite_eq_right_iff.mpr (fun h ↦ absurd h hs1), one_div, Real.log_inv]
    field_simp [hs.ne', sub_ne_zero.mpr hs1]; ring

/-- Canonical Kochubei conjugate kernel $\zeta_1 \in (\mathcal{CM}) \cap
L^1_{\mathrm{loc}}([0, \infty))$ paired with $\theta_1$. -/
def kochubeiConj : ℝ → ℝ := Classical.choose exists_kochubeiConj

/-- Canonical Kochubei $(\mathcal{PC})$ pair $(\theta_1, \zeta_1)$. -/
def kochubeiPair : (ℝ → ℝ) × (ℝ → ℝ) := (thetaKernel 1, kochubeiConj)

theorem kochubeiPair_def : kochubeiPair = (thetaKernel 1, kochubeiConj) := by rfl
@[simp, grind =] theorem kochubeiPair_fst : kochubeiPair.1 = thetaKernel 1 := by rfl
@[simp, grind =] theorem kochubeiPair_snd : kochubeiPair.2 = kochubeiConj := by rfl

theorem isCompletelyMonotoneOnIoi_kochubeiConj :
    TauCeti.IsCompletelyMonotoneOnIoi kochubeiConj :=
  (Classical.choose_spec exists_kochubeiConj).1

theorem locallyIntegrableOn_kochubeiConj : LocallyIntegrableOn kochubeiConj (Ici 0) volume :=
  (Classical.choose_spec exists_kochubeiConj).2.1

theorem realLaplaceTransform_kochubeiConj {s : ℝ} (hs : 0 < s) :
    realLaplaceTransform kochubeiConj s = if s = 1 then 1 else Real.log s / (s - 1) :=
  (Classical.choose_spec exists_kochubeiConj).2.2 s hs

theorem realLaplaceTransform_kochubeiPair_mul {s : ℝ} (hs : 0 < s) :
    realLaplaceTransform (thetaKernel 1) s * realLaplaceTransform kochubeiConj s = 1 / s := by
  rw [realLaplaceTransform_thetaKernel_one hs, realLaplaceTransform_kochubeiConj hs]
  by_cases hs1 : s = 1
  · subst hs1; simp
  · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hs1), ite_eq_right_iff.mpr (fun h ↦ absurd h hs1)]
    have hlog : Real.log s ≠ 0 := Real.log_ne_zero_of_pos_of_ne_one hs hs1
    field_simp [hs.ne', hlog, sub_ne_zero.mpr hs1]

/-- Complete monotonicity of $\theta_1$ on $(0, \infty)$. -/
theorem isCompletelyMonotoneOnIoi_thetaKernel_one :
    TauCeti.IsCompletelyMonotoneOnIoi (thetaKernel 1) :=
  isCompletelyMonotoneOnIoi_of_cm_laplace_mul_eq continuousOn_thetaKernel_one
    isCompletelyMonotoneOnIoi_kochubeiConj locallyIntegrableOn_kochubeiConj
    fun _ hs ↦ realLaplaceTransform_kochubeiPair_mul hs

theorem isPCKernelPair_kochubeiPair : IsPCKernelPair (thetaKernel 1) kochubeiConj :=
  isPCKernelPair_of_cm_laplace_mul_eq isCompletelyMonotoneOnIoi_thetaKernel_one
    isCompletelyMonotoneOnIoi_kochubeiConj locallyIntegrableOn_thetaKernel_one
    locallyIntegrableOn_kochubeiConj fun _ hs ↦ realLaplaceTransform_kochubeiPair_mul hs

private lemma isEquivalent_laplace_kochubeiConj_atTop :
    (fun t ↦ realLaplaceTransform kochubeiConj t⁻¹) ~[atTop] iterLog 1 := by
  refine (isEquivalent_iff_tendsto_one ((eventually_gt_atTop (1 : ℝ)).mono fun t ht ↦ by
    rw [iterLog_one]; exact (Real.log_pos ht).ne')).mpr ?_
  have hlim : Tendsto (fun t : ℝ ↦ (1 - t⁻¹)⁻¹) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds.sub tendsto_inv_atTop_zero).inv₀
      (by norm_num : (1 : ℝ) - 0 ≠ 0)
  refine hlim.congr' ((eventually_gt_atTop (1 : ℝ)).mono fun t ht ↦ ?_)
  have ht0 : 0 < t := zero_lt_one.trans ht
  have hinv_lt : t⁻¹ < 1 := inv_lt_one_of_one_lt₀ ht
  rw [Pi.div_apply, realLaplaceTransform_kochubeiConj (inv_pos.mpr ht0),
    ite_eq_right_iff.mpr (fun h ↦ absurd h hinv_lt.ne), iterLog_one, Real.log_inv]
  field_simp [(Real.log_pos ht).ne', ht0.ne', (sub_pos.mpr hinv_lt).ne',
    (sub_lt_zero.mpr ht).ne]; ring

private lemma isEquivalent_laplace_kochubeiConj_nhdsGT_zero :
    (fun t ↦ realLaplaceTransform kochubeiConj t⁻¹) ~[𝓝[>] 0] fun t ↦ t * Real.log t⁻¹ ^ 1 := by
  have hmem : Ioo (0 : ℝ) 1 ∈ 𝓝[>] (0 : ℝ) := Ioo_mem_nhdsGT zero_lt_one
  have hpos : ∀ᶠ t in 𝓝[>] (0 : ℝ), t * Real.log t⁻¹ ^ 1 ≠ 0 :=
    mem_of_superset hmem fun t ht ↦ (mul_pos ht.1 (pow_pos (Real.log_pos
      (by rw [← one_div, lt_div_iff₀ ht.1]; linarith [ht.2])) 1)).ne'
  refine (isEquivalent_iff_tendsto_one hpos).mpr ?_
  have hlim : Tendsto (fun t : ℝ ↦ (1 - t)⁻¹) (𝓝[>] 0) (𝓝 1) := by
    simpa using (continuousWithinAt_const.sub continuousWithinAt_id).tendsto.inv₀
      (by norm_num : (1 : ℝ) - 0 ≠ 0)
  refine hlim.congr' (mem_of_superset hmem fun t ht ↦ ?_)
  have hinv_gt : 1 < t⁻¹ := by rw [← one_div, lt_div_iff₀ ht.1]; linarith [ht.2]
  simp only [mem_ofPred_eq]
  rw [Pi.div_apply, realLaplaceTransform_kochubeiConj (inv_pos.mpr ht.1),
    ite_eq_right_iff.mpr (fun h ↦ absurd h hinv_gt.ne'), pow_one]
  field_simp [ht.1.ne', (Real.log_pos hinv_gt).ne', (sub_pos.mpr ht.2).ne',
    sub_ne_zero.mpr ht.2.ne']
  rw [one_div, div_self (Real.log_pos hinv_gt).ne']

private lemma isRegularlyVarying_laplace_kochubeiConj :
    IsRegularlyVarying (realLaplaceTransform kochubeiConj) (-1) := by
  have hSV : IsSlowlyVarying (fun s ↦ Real.log s / (1 - s⁻¹)) := by
    refine isSlowlyVarying_log.of_isEquivalent ((isEquivalent_iff_tendsto_one
      ((eventually_gt_atTop (1 : ℝ)).mono fun s hs ↦ (Real.log_pos hs).ne')).mpr ?_)
    have hlim : Tendsto (fun s : ℝ ↦ (1 - s⁻¹)⁻¹) atTop (𝓝 1) := by
      simpa using (tendsto_const_nhds.sub tendsto_inv_atTop_zero).inv₀
        (by norm_num : (1 : ℝ) - 0 ≠ 0)
    refine hlim.congr' ((eventually_gt_atTop (1 : ℝ)).mono fun s hs ↦ ?_)
    rw [Pi.div_apply, div_div_cancel_left₀ (Real.log_pos hs).ne']
  refine (hSV.rpow_mul (-1)).congr ((eventually_gt_atTop (1 : ℝ)).mono fun s hs ↦ ?_)
  have hs0 : 0 < s := zero_lt_one.trans hs
  dsimp only
  rw [realLaplaceTransform_kochubeiConj hs0, ite_eq_right_iff.mpr (fun h ↦ absurd h hs.ne'),
    Real.rpow_neg_one]
  field_simp [hs0.ne']

/-! ### 3. Corollary 3.13 and Remark 3.14: Iterated-Logarithm Pairs $(\phi_n, \psi_n)$ -/

/-- The $n$-fold iterated logarithm $\log^{[n]}(t)$ diverges to $+\infty$ as $t \to +\infty$. -/
theorem tendsto_iterLog_atTop (n : ℕ) : Tendsto (iterLog n) atTop atTop := by
  induction n with
  | zero => simpa [iterLog_def] using tendsto_id
  | succ n ih =>
    exact (Real.tendsto_log_atTop.comp ih).congr fun t ↦ (iterLog_succ_apply n t).symm

/-- For every $n \ge 1$, the $n$-fold iterated logarithm $\log^{[n]}$ is slowly varying at
$+\infty$. -/
theorem isSlowlyVarying_iterLog {n : ℕ} (hn : 1 ≤ n) : IsSlowlyVarying (iterLog n) := by
  induction n with
  | zero => omega
  | succ n ih =>
    rcases eq_or_lt_of_le hn with h1 | hgt
    · cases h1; simpa [iterLog_def] using isSlowlyVarying_log
    · have ih' := ih (Nat.le_of_lt_succ hgt)
      refine ⟨((tendsto_iterLog_atTop n).eventually_gt_atTop 1).mono fun x hx ↦ by
        rw [iterLog_succ_apply]; exact Real.log_pos hx, fun c hc ↦ ?_⟩
      have hlog_div : Tendsto (fun x ↦ Real.log (iterLog n (c * x) / iterLog n x)) atTop (𝓝 0) :=
        (Real.log_one ▸ (Real.continuousAt_log one_ne_zero).tendsto).comp (ih'.tendsto_div hc)
      have hlim : Tendsto
          (fun x ↦ 1 + Real.log (iterLog n (c * x) / iterLog n x) / Real.log (iterLog n x))
          atTop (𝓝 1) := by
        simpa using tendsto_const_nhds.add
          (hlog_div.div_atTop (Real.tendsto_log_atTop.comp (tendsto_iterLog_atTop n)))
      refine hlim.congr' ?_
      filter_upwards [(tendsto_iterLog_atTop n).eventually_gt_atTop 1,
        (tendsto_id.const_mul_atTop hc).eventually ih'.eventually_pos] with x hxn hcx
      dsimp only [id_eq] at hcx
      have hlog0 : Real.log (iterLog n x) ≠ 0 := (Real.log_pos hxn).ne'
      rw [iterLog_succ_apply, iterLog_succ_apply,
        Real.log_div hcx.ne' (zero_lt_one.trans hxn).ne', sub_div, div_self hlog0, add_sub_cancel]

private lemma isEquivalent_log_iterLog {f : ℝ → ℝ} {n : ℕ} (hn : 1 ≤ n)
    (hf : f ~[atTop] iterLog n) : (fun t ↦ Real.log (f t)) ~[atTop] iterLog (n + 1) := by
  have hSV := isSlowlyVarying_iterLog hn
  have hdiv : Tendsto (fun t ↦ f t / iterLog n t) atTop (𝓝 1) :=
    (isEquivalent_iff_tendsto_one hSV.eventually_ne_zero).mp hf
  have hlog_div : Tendsto (fun t ↦ Real.log (f t / iterLog n t)) atTop (𝓝 0) :=
    (Real.log_one ▸ (Real.continuousAt_log one_ne_zero).tendsto).comp hdiv
  have hlim : Tendsto
      (fun t ↦ 1 + Real.log (f t / iterLog n t) / Real.log (iterLog n t)) atTop (𝓝 1) := by
    simpa using tendsto_const_nhds.add
      (hlog_div.div_atTop (Real.tendsto_log_atTop.comp (tendsto_iterLog_atTop n)))
  refine (isEquivalent_iff_tendsto_one
    (((tendsto_iterLog_atTop n).eventually_gt_atTop 1).mono fun t ht ↦ by
      rw [iterLog_succ_apply]; exact (Real.log_pos ht).ne')).mpr (hlim.congr' ?_)
  filter_upwards [(tendsto_iterLog_atTop n).eventually_gt_atTop 1,
    (hSV.of_isEquivalent hf).eventually_pos] with t htn hft
  have hlog0 : Real.log (iterLog n t) ≠ 0 := (Real.log_pos htn).ne'
  rw [Pi.div_apply, iterLog_succ_apply, Real.log_div hft.ne' (zero_lt_one.trans htn).ne', sub_div,
    div_self hlog0, add_sub_cancel]

private lemma isEquivalent_neg_log_of_asymptotic {S : ℝ → ℝ} {n : ℕ}
    (hS_pos : ∀ s > 0, 0 < S s) (hS_atTop : S ~[atTop] fun s ↦ s⁻¹ * Real.log s ^ n) :
    (fun s ↦ -Real.log (S s)) ~[atTop] Real.log := by
  refine (isEquivalent_iff_tendsto_one ((eventually_gt_atTop (1 : ℝ)).mono fun s hs ↦
    (Real.log_pos hs).ne')).mpr ?_
  let r : ℝ → ℝ := fun s ↦ S s / (s⁻¹ * Real.log s ^ n)
  have hr_lim : Tendsto r atTop (𝓝 1) :=
    (isEquivalent_iff_tendsto_one ((eventually_gt_atTop (1 : ℝ)).mono fun s hs ↦
      (mul_pos (inv_pos.mpr (zero_lt_one.trans hs)) (pow_pos (Real.log_pos hs) n)).ne')).mp
      hS_atTop
  have hlog_r : Tendsto (fun s ↦ Real.log (r s)) atTop (𝓝 0) :=
    (Real.log_one ▸ (Real.continuousAt_log one_ne_zero).tendsto).comp hr_lim
  have hlim : Tendsto (fun s : ℝ ↦ 1 - Real.log (r s) / Real.log s -
      (n : ℝ) * (Real.log (Real.log s) / Real.log s)) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds.sub (hlog_r.div_atTop Real.tendsto_log_atTop)).sub
      (tendsto_const_nhds.mul (Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp
        Real.tendsto_log_atTop))
  refine hlim.congr' ((eventually_gt_atTop (1 : ℝ)).mono fun s hs ↦ ?_)
  have hs0 : 0 < s := zero_lt_one.trans hs
  have hlog_s : 0 < Real.log s := Real.log_pos hs
  have hr_pos : 0 < r s := div_pos (hS_pos s hs0) (mul_pos (inv_pos.mpr hs0) (pow_pos hlog_s n))
  have hSs_eq : S s = r s * (s⁻¹ * Real.log s ^ n) := by
    dsimp only [r]; rw [div_mul_cancel₀ _ (mul_pos (inv_pos.mpr hs0) (pow_pos hlog_s n)).ne']
  rw [Pi.div_apply, hSs_eq,
    Real.log_mul hr_pos.ne' (mul_pos (inv_pos.mpr hs0) (pow_pos hlog_s n)).ne',
    Real.log_mul (inv_pos.mpr hs0).ne' (pow_pos hlog_s n).ne', Real.log_inv, Real.log_pow]
  field_simp [hlog_s.ne']; ring

private noncomputable def NextPairProp (p q : (ℝ → ℝ) × (ℝ → ℝ)) : Prop :=
  TauCeti.IsCompletelyMonotoneOnIoi q.1 ∧ TauCeti.IsCompletelyMonotoneOnIoi q.2 ∧
    LocallyIntegrableOn q.1 (Ici 0) volume ∧ LocallyIntegrableOn q.2 (Ici 0) volume ∧
    IsPCKernelPair q.1 q.2 ∧
    (∀ s > 0, realLaplaceTransform q.1 s * realLaplaceTransform q.2 s = 1 / s) ∧
    (∀ s > 0, realLaplaceTransform q.2 s =
      if realLaplaceTransform p.2 s = 1 then 1
      else realLaplaceTransform p.2 s * Real.log (realLaplaceTransform p.2 s) /
        (realLaplaceTransform p.2 s - 1))

private lemma exists_ultraslowStep {φ ψ : ℝ → ℝ} {n : ℕ} (hn : 1 ≤ n)
    (hψ_cm : TauCeti.IsCompletelyMonotoneOnIoi ψ)
    (hψ_loc : LocallyIntegrableOn ψ (Ici 0) volume)
    (hmul : ∀ s > 0, realLaplaceTransform φ s * realLaplaceTransform ψ s = 1 / s)
    (hasymp_top : (fun t ↦ realLaplaceTransform ψ t⁻¹) ~[atTop] iterLog n)
    (hasymp_zero : (fun t ↦ realLaplaceTransform ψ t⁻¹) ~[𝓝[>] 0]
      fun t ↦ t * Real.log t⁻¹ ^ n)
    (hrv : IsRegularlyVarying (realLaplaceTransform ψ) (-1)) :
    ∃ q : (ℝ → ℝ) × (ℝ → ℝ), NextPairProp (φ, ψ) q ∧
      ((fun t ↦ realLaplaceTransform q.2 t⁻¹) ~[atTop] iterLog (n + 1)) ∧
      ((fun t ↦ realLaplaceTransform q.2 t⁻¹) ~[𝓝[>] 0] fun t ↦ t * Real.log t⁻¹ ^ (n + 1)) ∧
      IsRegularlyVarying (realLaplaceTransform q.2) (-1) := by
  let S : ℝ → ℝ := realLaplaceTransform ψ
  have hS_pos : ∀ s > 0, 0 < S s := fun s hs ↦
    lt_of_le_of_ne (realLaplaceTransform_nonneg_of_nonneg (fun _ ht ↦ hψ_cm.nonneg ht) s)
      fun h0 ↦ by
        have hm := hmul s hs; rw [show realLaplaceTransform ψ s = S s from rfl,
          ← h0, mul_zero] at hm; exact (one_div_pos.mpr hs).ne' hm.symm
  obtain ⟨ψ', hψ'_cm, hψ'_loc, hψ'_lap⟩ := exists_next_conj_of_cm hψ_cm hψ_loc hS_pos
  have hS_inv_top : Tendsto (fun t ↦ S t⁻¹) atTop atTop :=
    hasymp_top.symm.tendsto_atTop (tendsto_iterLog_atTop n)
  have hS_atTop : S ~[atTop] fun s ↦ s⁻¹ * Real.log s ^ n :=
    ((hasymp_zero.comp_tendsto tendsto_inv_atTop_nhdsGT_zero).congr_left
      (Eventually.of_forall fun _ ↦ by simp [S])).congr_right
      (Eventually.of_forall fun _ ↦ by simp)
  have h_neg_log_equiv := isEquivalent_neg_log_of_asymptotic hS_pos hS_atTop
  have hS_inv_zero : Tendsto (fun t ↦ S t⁻¹) (𝓝[>] 0) (𝓝 0) :=
    hasymp_zero.symm.tendsto_nhds
      ((Real.isLittleO_pow_log_id_atTop (n := n).tendsto_div_nhds_zero.comp
        tendsto_inv_nhdsGT_zero).congr' (eventually_mem_nhdsWithin.mono fun t (ht : 0 < t) ↦ by
          simp only [Function.comp_apply, id_eq, div_inv_eq_mul, mul_comm]))
  have hasymp_top' : (fun t ↦ realLaplaceTransform ψ' t⁻¹) ~[atTop] iterLog (n + 1) := by
    have hratio : (fun t ↦ S t⁻¹ / (S t⁻¹ - 1)) ~[atTop] fun _ ↦ (1 : ℝ) := by
      refine (isEquivalent_const_iff_tendsto one_ne_zero).mpr ?_
      have h1 : Tendsto (fun t : ℝ ↦ (1 - (S t⁻¹)⁻¹)⁻¹) atTop (𝓝 1) := by
        simpa using (tendsto_const_nhds.sub (tendsto_inv_atTop_zero.comp hS_inv_top)).inv₀
          (by norm_num : (1 : ℝ) - 0 ≠ 0)
      refine h1.congr' ((hS_inv_top.eventually_gt_atTop 1).mono fun t ht ↦ ?_)
      dsimp only; field_simp [(zero_lt_one.trans ht).ne', (sub_pos.mpr ht).ne']
    have hmul_eq : (fun t ↦ (S t⁻¹ / (S t⁻¹ - 1)) * Real.log (S t⁻¹)) ~[atTop] iterLog (n + 1) :=
      (hratio.mul (isEquivalent_log_iterLog hn hasymp_top)).congr_left
        (Eventually.of_forall fun _ ↦ rfl) |>.congr_right
        (Eventually.of_forall fun _ ↦ one_mul _)
    refine hmul_eq.congr_left ((eventually_gt_atTop (0 : ℝ)).and
      (hS_inv_top.eventually_gt_atTop 1) |>.mono fun t ⟨ht0, ht1⟩ ↦ ?_)
    dsimp only
    rw [hψ'_lap t⁻¹ (inv_pos.mpr ht0), ite_eq_right_iff.mpr (fun h ↦ absurd h ht1.ne')]
    dsimp only [S]; ring
  have hasymp_zero' :
      (fun t ↦ realLaplaceTransform ψ' t⁻¹) ~[𝓝[>] 0] fun t ↦ t * Real.log t⁻¹ ^ (n + 1) := by
    have hinv1 : Tendsto (fun t ↦ (1 - S t⁻¹)⁻¹) (𝓝[>] 0) (𝓝 1) := by
      simpa using (tendsto_const_nhds.sub hS_inv_zero).inv₀ (by norm_num : (1 : ℝ) - 0 ≠ 0)
    have hq1 : (fun t ↦ S t⁻¹ / (1 - S t⁻¹)) ~[𝓝[>] 0] fun t ↦ t * Real.log t⁻¹ ^ n :=
      (hasymp_zero.mul ((isEquivalent_const_iff_tendsto one_ne_zero).mpr hinv1)).congr_left
        (Eventually.of_forall fun _ ↦ by simp [S, div_eq_mul_inv]) |>.congr_right
        (Eventually.of_forall fun _ ↦ mul_one _)
    have hq2 : (fun t ↦ -Real.log (S t⁻¹)) ~[𝓝[>] 0] fun t ↦ Real.log t⁻¹ :=
      h_neg_log_equiv.comp_tendsto tendsto_inv_nhdsGT_zero
    refine (hq1.mul hq2).congr_left ?_ |>.congr_right (Eventually.of_forall fun t ↦ by
      simp only [Pi.mul_apply, pow_succ, mul_assoc])
    filter_upwards [eventually_mem_nhdsWithin, hS_inv_zero.eventually (Iio_mem_nhds zero_lt_one)]
      with t (ht0 : 0 < t) ht1
    rw [Pi.mul_apply, hψ'_lap t⁻¹ (inv_pos.mpr ht0), ite_eq_right_iff.mpr (fun h ↦ absurd h ht1.ne)]
    dsimp only [S] at ht1 ⊢
    field_simp [(sub_pos.mpr ht1).ne', sub_ne_zero.mpr ht1.ne]; ring
  have hS_zero_atTop : Tendsto S atTop (𝓝 0) :=
    tendsto_realLaplaceTransform_atTop_zero_of_antitoneOn hψ_loc (fun _ ht ↦ hψ_cm.nonneg ht)
      (antitoneOn_of_isCompletelyMonotoneOnIoi hψ_cm)
  have hrv' : IsRegularlyVarying (realLaplaceTransform ψ') (-1) := by
    have h1 : IsSlowlyVarying (fun s ↦ 1 - S s) :=
      IsSlowlyVarying.of_tendsto_nhds zero_lt_one
        (by simpa using tendsto_const_nhds.sub hS_zero_atTop)
    have h_quot : IsRegularlyVarying (fun s ↦ S s / (1 - S s)) (-1) := by
      simpa only [sub_zero] using hrv.div h1.isRegularlyVarying
    have h_prod : IsRegularlyVarying (fun s ↦ (S s / (1 - S s)) * (-Real.log (S s))) (-1) := by
      simpa only [add_zero] using
        h_quot.mul (isSlowlyVarying_log.of_isEquivalent h_neg_log_equiv).isRegularlyVarying
    refine h_prod.congr ((eventually_gt_atTop (0 : ℝ)).and
      (hS_zero_atTop.eventually (Iio_mem_nhds zero_lt_one)) |>.mono fun s ⟨hs, hs1⟩ ↦ ?_)
    dsimp only
    rw [hψ'_lap s hs, ite_eq_right_iff.mpr (fun h ↦ absurd h hs1.ne)]
    dsimp only [S] at hs1 ⊢
    field_simp [(sub_pos.mpr hs1).ne', sub_ne_zero.mpr hs1.ne]; ring
  have hmul_top : Tendsto (fun s ↦ s * realLaplaceTransform ψ' s) atTop atTop := by
    have heq' : (fun s ↦ s * realLaplaceTransform ψ' s) ~[atTop] fun s ↦ Real.log s ^ (n + 1) := by
      have h1 : (fun s : ℝ ↦ realLaplaceTransform ψ' s) ~[atTop]
          fun s ↦ s⁻¹ * Real.log s ^ (n + 1) :=
        ((hasymp_zero'.comp_tendsto tendsto_inv_atTop_nhdsGT_zero).congr_left
          (Eventually.of_forall fun _ ↦ by simp)).congr_right
          (Eventually.of_forall fun _ ↦ by simp)
      refine (isEquivalent_iff_tendsto_one ((eventually_gt_atTop (1 : ℝ)).mono fun s hs ↦
        (pow_pos (Real.log_pos hs) (n + 1)).ne')).mpr ?_
      have hdiv := (isEquivalent_iff_tendsto_one ((eventually_gt_atTop (1 : ℝ)).mono fun s hs ↦
        (mul_pos (inv_pos.mpr (zero_lt_one.trans hs)) (pow_pos (Real.log_pos hs) (n + 1))).ne')).mp
        h1
      refine hdiv.congr' ((eventually_gt_atTop (1 : ℝ)).mono fun s hs ↦ ?_)
      dsimp only [Pi.div_apply]; field_simp [(zero_lt_one.trans hs).ne']
    exact heq'.symm.tendsto_atTop
      ((tendsto_pow_atTop (Nat.succ_ne_zero n)).comp Real.tendsto_log_atTop)
  obtain ⟨φ', hφ'_cm, hφ'_loc, _, hφ'_lap⟩ :=
    exists_cm_pcKernelPair_of_tendsto_mul_laplace_atTop hψ'_cm hψ'_loc hmul_top
  have hψ'_pos : ∀ s > 0, 0 < realLaplaceTransform ψ' s := by
    have hex : ∃ t > 0, 0 < ψ' t := by
      by_contra hno; push Not at hno
      obtain ⟨s, _, hgt⟩ := ((eventually_gt_atTop (0 : ℝ)).and
        (hmul_top.eventually_gt_atTop 1)).exists
      have h0 : realLaplaceTransform ψ' s = 0 := by
        rw [realLaplaceTransform_def]
        exact setIntegral_eq_zero_of_forall_eq_zero fun t ht ↦ by
          simp [le_antisymm (hno t ht) (hψ'_cm.nonneg ht)]
      rw [h0, mul_zero] at hgt; linarith
    exact fun s hs ↦ realLaplaceTransform_pos_of_antitoneOn hψ'_loc (fun _ ht ↦ hψ'_cm.nonneg ht)
      (antitoneOn_of_isCompletelyMonotoneOnIoi hψ'_cm) hex hs
  have hmul' : ∀ s > 0, realLaplaceTransform φ' s * realLaplaceTransform ψ' s = 1 / s :=
    fun s hs ↦ by rw [hφ'_lap s hs]; field_simp [hs.ne', (hψ'_pos s hs).ne']
  exact ⟨(φ', ψ'), ⟨hφ'_cm, hψ'_cm, hφ'_loc, hψ'_loc,
    isPCKernelPair_of_cm_laplace_mul_eq hφ'_cm hψ'_cm hφ'_loc hψ'_loc hmul', hmul', hψ'_lap⟩,
    hasymp_top', hasymp_zero', hrv'⟩

private noncomputable def ultraslowStepPair (p : (ℝ → ℝ) × (ℝ → ℝ)) : (ℝ → ℝ) × (ℝ → ℝ) :=
  @dite _ (∃ q, NextPairProp p q) (Classical.propDecidable _)
    (fun h ↦ Classical.choose h) (fun _ ↦ p)

private lemma ultraslowStepPair_spec {p : (ℝ → ℝ) × (ℝ → ℝ)} (hex : ∃ q, NextPairProp p q) :
    NextPairProp p (ultraslowStepPair p) := by
  unfold ultraslowStepPair
  rw [dite_eq_left hex]
  exact Classical.choose_spec hex

/-- Canonical iterated-logarithm $(\mathcal{PC})$ pair $(\phi_n, \psi_n)$ for $n \ge 1$,
coinciding with `kochubeiPair` at $n = 1$. -/
def ultraslowPair : ℕ → (ℝ → ℝ) × (ℝ → ℝ)
  | 0 => kochubeiPair
  | 1 => kochubeiPair
  | n + 2 => ultraslowStepPair (ultraslowPair (n + 1))

/-- Left kernel $\phi_n$ of `ultraslowPair n`. -/
def ultraslowKernel (n : ℕ) : ℝ → ℝ := (ultraslowPair n).1

/-- Conjugate kernel $\psi_n$ of `ultraslowPair n`. -/
def ultraslowConj (n : ℕ) : ℝ → ℝ := (ultraslowPair n).2

theorem ultraslowKernel_def (n : ℕ) : ultraslowKernel n = (ultraslowPair n).1 := by rfl
theorem ultraslowConj_def (n : ℕ) : ultraslowConj n = (ultraslowPair n).2 := by rfl
@[simp, grind =] theorem ultraslowPair_fst (n : ℕ) :
    (ultraslowPair n).1 = ultraslowKernel n := by rfl
@[simp, grind =] theorem ultraslowPair_snd (n : ℕ) :
    (ultraslowPair n).2 = ultraslowConj n := by rfl
theorem ultraslowPair_one : ultraslowPair 1 = kochubeiPair := by rfl

private lemma ultraslowPair_all_spec {n : ℕ} (hn : 1 ≤ n) :
    TauCeti.IsCompletelyMonotoneOnIoi (ultraslowKernel n) ∧
      TauCeti.IsCompletelyMonotoneOnIoi (ultraslowConj n) ∧
      LocallyIntegrableOn (ultraslowKernel n) (Ici 0) volume ∧
      LocallyIntegrableOn (ultraslowConj n) (Ici 0) volume ∧
      IsPCKernelPair (ultraslowKernel n) (ultraslowConj n) ∧
      (∀ s > 0, realLaplaceTransform (ultraslowKernel n) s *
        realLaplaceTransform (ultraslowConj n) s = 1 / s) ∧
      ((fun t ↦ realLaplaceTransform (ultraslowConj n) t⁻¹) ~[atTop] iterLog n) ∧
      ((fun t ↦ realLaplaceTransform (ultraslowConj n) t⁻¹) ~[𝓝[>] 0]
        fun t ↦ t * Real.log t⁻¹ ^ n) ∧
      IsRegularlyVarying (realLaplaceTransform (ultraslowConj n)) (-1) := by
  induction n with
  | zero => omega
  | succ m ih =>
    rcases eq_or_lt_of_le hn with h1 | hgt
    · cases h1
      refine ⟨?_, ?_, ?_, ?_, ?_, fun _ hs ↦ ?_, ?_, ?_, ?_⟩
      · rw [ultraslowKernel_def, ultraslowPair_one, kochubeiPair_fst]
        exact isCompletelyMonotoneOnIoi_thetaKernel_one
      · rw [ultraslowConj_def, ultraslowPair_one, kochubeiPair_snd]
        exact isCompletelyMonotoneOnIoi_kochubeiConj
      · rw [ultraslowKernel_def, ultraslowPair_one, kochubeiPair_fst]
        exact locallyIntegrableOn_thetaKernel_one
      · rw [ultraslowConj_def, ultraslowPair_one, kochubeiPair_snd]
        exact locallyIntegrableOn_kochubeiConj
      · rw [ultraslowKernel_def, ultraslowConj_def, ultraslowPair_one, kochubeiPair_fst,
          kochubeiPair_snd]
        exact isPCKernelPair_kochubeiPair
      · rw [ultraslowKernel_def, ultraslowConj_def, ultraslowPair_one, kochubeiPair_fst,
          kochubeiPair_snd]
        exact realLaplaceTransform_kochubeiPair_mul hs
      · rw [ultraslowConj_def, ultraslowPair_one, kochubeiPair_snd]
        exact isEquivalent_laplace_kochubeiConj_atTop
      · rw [ultraslowConj_def, ultraslowPair_one, kochubeiPair_snd]
        exact isEquivalent_laplace_kochubeiConj_nhdsGT_zero
      · rw [ultraslowConj_def, ultraslowPair_one, kochubeiPair_snd]
        exact isRegularlyVarying_laplace_kochubeiConj
    · have hm : 1 ≤ m := Nat.le_of_lt_succ hgt
      obtain ⟨_, hψ_cm, _, hψ_loc, _, hmul, htop, hzero, hrv⟩ := ih hm
      obtain ⟨q, hq_next, htop', hzero', hrv'⟩ :=
        exists_ultraslowStep hm hψ_cm hψ_loc hmul htop hzero hrv
      obtain ⟨k, rfl⟩ :=
        Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt (lt_of_lt_of_le zero_lt_one hm))
      have hstep := ultraslowStepPair_spec (p := ultraslowPair (k + 1)) ⟨q, hq_next⟩
      have hpair : ultraslowPair (k + 2) = ultraslowStepPair (ultraslowPair (k + 1)) := rfl
      have hlap_eq : ∀ s > 0, realLaplaceTransform (ultraslowConj (k + 2)) s =
          realLaplaceTransform q.2 s := fun s hs ↦ by
        rw [ultraslowConj_def, hpair, hstep.2.2.2.2.2.2 s hs, hq_next.2.2.2.2.2.2 s hs]
        rw [ultraslowPair_snd]
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · rw [ultraslowKernel_def, hpair]; exact hstep.1
      · rw [ultraslowConj_def, hpair]; exact hstep.2.1
      · rw [ultraslowKernel_def, hpair]; exact hstep.2.2.1
      · rw [ultraslowConj_def, hpair]; exact hstep.2.2.2.1
      · rw [ultraslowKernel_def, ultraslowConj_def, hpair]; exact hstep.2.2.2.2.1
      · rw [ultraslowKernel_def, ultraslowConj_def, hpair]; exact hstep.2.2.2.2.2.1
      · exact htop'.congr_left ((eventually_gt_atTop (0 : ℝ)).mono fun t ht ↦
          (hlap_eq t⁻¹ (inv_pos.mpr ht)).symm)
      · exact hzero'.congr_left (eventually_mem_nhdsWithin.mono fun t (ht : 0 < t) ↦
          (hlap_eq t⁻¹ (inv_pos.mpr ht)).symm)
      · exact hrv'.congr ((eventually_gt_atTop (0 : ℝ)).mono fun s hs ↦ (hlap_eq s hs).symm)

theorem isCompletelyMonotoneOnIoi_ultraslowKernel {n : ℕ} (hn : 1 ≤ n) :
    TauCeti.IsCompletelyMonotoneOnIoi (ultraslowKernel n) := (ultraslowPair_all_spec hn).1
theorem isCompletelyMonotoneOnIoi_ultraslowConj {n : ℕ} (hn : 1 ≤ n) :
    TauCeti.IsCompletelyMonotoneOnIoi (ultraslowConj n) := (ultraslowPair_all_spec hn).2.1
theorem locallyIntegrableOn_ultraslowKernel {n : ℕ} (hn : 1 ≤ n) :
    LocallyIntegrableOn (ultraslowKernel n) (Ici 0) volume := (ultraslowPair_all_spec hn).2.2.1
theorem locallyIntegrableOn_ultraslowConj {n : ℕ} (hn : 1 ≤ n) :
    LocallyIntegrableOn (ultraslowConj n) (Ici 0) volume := (ultraslowPair_all_spec hn).2.2.2.1
theorem isPCKernelPair_ultraslowPair {n : ℕ} (hn : 1 ≤ n) :
    IsPCKernelPair (ultraslowKernel n) (ultraslowConj n) := (ultraslowPair_all_spec hn).2.2.2.2.1
theorem realLaplaceTransform_ultraslowPair_mul {n : ℕ} (hn : 1 ≤ n) {s : ℝ} (hs : 0 < s) :
    realLaplaceTransform (ultraslowKernel n) s * realLaplaceTransform (ultraslowConj n) s = 1 / s :=
  (ultraslowPair_all_spec hn).2.2.2.2.2.1 s hs

theorem realLaplaceTransform_ultraslowConj_succ {n : ℕ} (hn : 1 ≤ n) {s : ℝ} (hs : 0 < s) :
    realLaplaceTransform (ultraslowConj (n + 1)) s =
      if realLaplaceTransform (ultraslowConj n) s = 1 then 1
      else realLaplaceTransform (ultraslowConj n) s *
        Real.log (realLaplaceTransform (ultraslowConj n) s) /
        (realLaplaceTransform (ultraslowConj n) s - 1) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt (lt_of_lt_of_le zero_lt_one hn))
  obtain ⟨_, h2, _, h4, _, h6, h7, h8, h9⟩ := ultraslowPair_all_spec hn
  obtain ⟨q, hq_next, -⟩ := exists_ultraslowStep hn h2 h4 h6 h7 h8 h9
  have hstep := ultraslowStepPair_spec (p := ultraslowPair (k + 1)) ⟨q, hq_next⟩
  have hpair : ultraslowPair (k + 2) = ultraslowStepPair (ultraslowPair (k + 1)) := rfl
  rw [ultraslowConj_def, hpair]
  exact hstep.2.2.2.2.2.2 s hs

theorem isEquivalent_laplace_ultraslowConj_atTop {n : ℕ} (hn : 1 ≤ n) :
    (fun t ↦ realLaplaceTransform (ultraslowConj n) t⁻¹) ~[atTop] iterLog n :=
  (ultraslowPair_all_spec hn).2.2.2.2.2.2.1

theorem isEquivalent_laplace_ultraslowConj_nhdsGT_zero {n : ℕ} (hn : 1 ≤ n) :
    (fun t ↦ realLaplaceTransform (ultraslowConj n) t⁻¹) ~[𝓝[>] 0]
      fun t ↦ t * Real.log t⁻¹ ^ n :=
  (ultraslowPair_all_spec hn).2.2.2.2.2.2.2.1

theorem isRegularlyVarying_laplace_ultraslowConj {n : ℕ} (hn : 1 ≤ n) :
    IsRegularlyVarying (realLaplaceTransform (ultraslowConj n)) (-1) :=
  (ultraslowPair_all_spec hn).2.2.2.2.2.2.2.2

theorem isSlowlyVarying_laplace_inv_ultraslowConj {n : ℕ} (hn : 1 ≤ n) :
    IsSlowlyVarying (fun t ↦ realLaplaceTransform (ultraslowConj n) t⁻¹) :=
  (isSlowlyVarying_iterLog hn).of_isEquivalent (isEquivalent_laplace_ultraslowConj_atTop hn)

/-- Remark 3.14 (``): For every $n \ge 1$, $\psi_n \notin L^1(0, \infty)$. -/
theorem not_integrableOn_ultraslowConj {n : ℕ} (hn : 1 ≤ n) :
    ¬ IntegrableOn (ultraslowConj n) (Ioi 0) volume :=
  not_integrableOn_Ioi_of_tendsto_laplace_inv_atTop
    (fun _ ht ↦ (isCompletelyMonotoneOnIoi_ultraslowConj hn).nonneg ht)
    ((isEquivalent_laplace_ultraslowConj_atTop hn).symm.tendsto_atTop (tendsto_iterLog_atTop n))

/-- Corollary 3.13 (``): For every $n \ge 1$, there exists a completely
monotone $(\mathcal{PC})$ pair $(\phi_n, \psi_n)$ satisfying $\widehat{\psi_n}(t^{-1}) \sim
\log^{[n]}(t)$ as $t \to \infty$ and $\widehat{\psi_n}(t^{-1}) \sim t (\log(t^{-1}))^n$ as
$t \to 0^+$. -/
theorem coro_phi_psi_n {n : ℕ} (hn : 1 ≤ n) :
    ∃ φ ψ : ℝ → ℝ, TauCeti.IsCompletelyMonotoneOnIoi φ ∧ TauCeti.IsCompletelyMonotoneOnIoi ψ ∧
      LocallyIntegrableOn φ (Ici 0) volume ∧ LocallyIntegrableOn ψ (Ici 0) volume ∧
      IsPCKernelPair φ ψ ∧
      ((fun t ↦ realLaplaceTransform ψ t⁻¹) ~[atTop] iterLog n) ∧
      ((fun t ↦ realLaplaceTransform ψ t⁻¹) ~[𝓝[>] 0] fun t ↦ t * Real.log t⁻¹ ^ n) ∧
      IsRegularlyVarying (realLaplaceTransform ψ) (-1) ∧
      ¬ IntegrableOn ψ (Ioi 0) volume :=
  ⟨ultraslowKernel n, ultraslowConj n, isCompletelyMonotoneOnIoi_ultraslowKernel hn,
    isCompletelyMonotoneOnIoi_ultraslowConj hn, locallyIntegrableOn_ultraslowKernel hn,
    locallyIntegrableOn_ultraslowConj hn, isPCKernelPair_ultraslowPair hn,
    isEquivalent_laplace_ultraslowConj_atTop hn, isEquivalent_laplace_ultraslowConj_nhdsGT_zero hn,
    isRegularlyVarying_laplace_ultraslowConj hn, not_integrableOn_ultraslowConj hn⟩

/-! ### 4. Corollaries 3.10 and 3.16: Fractional Pairs $(\phi_n^\delta, \psi_n^\delta)$ and
$(\phi_1^\delta, \psi_1^\delta)$ -/

/-- Canonical fractional iterated-logarithm $(\mathcal{PC})$ pair $(\phi_n^\delta, \psi_n^\delta)$
for $n \ge 1$ and $\delta \in (0, 1]$, coinciding with `ultraslowPair n` at $\delta = 1$. -/
def ultraslowPowerPair (n : ℕ) (δ : ℝ) : (ℝ → ℝ) × (ℝ → ℝ) :=
  if h : 1 ≤ n ∧ 0 < δ ∧ δ < 1 then
    let p := exists_rpow_pcKernelPair (isCompletelyMonotoneOnIoi_ultraslowKernel h.1)
      (isCompletelyMonotoneOnIoi_ultraslowConj h.1) (locallyIntegrableOn_ultraslowKernel h.1)
      (locallyIntegrableOn_ultraslowConj h.1)
      (fun _ hs ↦ realLaplaceTransform_ultraslowPair_mul h.1 hs) h.2.1 h.2.2
    (Classical.choose p, Classical.choose (Classical.choose_spec p))
  else ultraslowPair n

/-- Left kernel $\phi_n^\delta$ of `ultraslowPowerPair n δ`. -/
def ultraslowPowerKernel (n : ℕ) (δ : ℝ) : ℝ → ℝ := (ultraslowPowerPair n δ).1

/-- Conjugate kernel $\psi_n^\delta$ of `ultraslowPowerPair n δ`. -/
def ultraslowPowerConj (n : ℕ) (δ : ℝ) : ℝ → ℝ := (ultraslowPowerPair n δ).2

theorem ultraslowPowerKernel_def (n : ℕ) (δ : ℝ) :
    ultraslowPowerKernel n δ = (ultraslowPowerPair n δ).1 := by rfl
theorem ultraslowPowerConj_def (n : ℕ) (δ : ℝ) :
    ultraslowPowerConj n δ = (ultraslowPowerPair n δ).2 := by rfl
@[simp, grind =] theorem ultraslowPowerPair_fst (n : ℕ) (δ : ℝ) :
    (ultraslowPowerPair n δ).1 = ultraslowPowerKernel n δ := by rfl
@[simp, grind =] theorem ultraslowPowerPair_snd (n : ℕ) (δ : ℝ) :
    (ultraslowPowerPair n δ).2 = ultraslowPowerConj n δ := by rfl
theorem ultraslowPowerPair_one_right (n : ℕ) : ultraslowPowerPair n 1 = ultraslowPair n := by
  simp [ultraslowPowerPair]

private lemma ultraslowPowerPair_props {n : ℕ} (hn : 1 ≤ n) {δ : ℝ} (hδ₀ : 0 < δ) (hδ₁ : δ ≤ 1) :
    TauCeti.IsCompletelyMonotoneOnIoi (ultraslowPowerKernel n δ) ∧
      TauCeti.IsCompletelyMonotoneOnIoi (ultraslowPowerConj n δ) ∧
      LocallyIntegrableOn (ultraslowPowerKernel n δ) (Ici 0) volume ∧
      LocallyIntegrableOn (ultraslowPowerConj n δ) (Ici 0) volume ∧
      IsPCKernelPair (ultraslowPowerKernel n δ) (ultraslowPowerConj n δ) ∧
      (∀ s > 0, realLaplaceTransform (ultraslowPowerKernel n δ) s =
        s ^ (δ - 1) * realLaplaceTransform (ultraslowKernel n) s ^ δ) ∧
      (∀ s > 0, realLaplaceTransform (ultraslowPowerConj n δ) s =
        realLaplaceTransform (ultraslowConj n) s ^ δ) := by
  rcases hδ₁.eq_or_lt with rfl | hlt
  · refine ⟨?_, ?_, ?_, ?_, ?_, fun _ _ ↦ ?_, fun _ _ ↦ ?_⟩
    · rw [ultraslowPowerKernel_def, ultraslowPowerPair_one_right, ← ultraslowKernel_def]
      exact isCompletelyMonotoneOnIoi_ultraslowKernel hn
    · rw [ultraslowPowerConj_def, ultraslowPowerPair_one_right, ← ultraslowConj_def]
      exact isCompletelyMonotoneOnIoi_ultraslowConj hn
    · rw [ultraslowPowerKernel_def, ultraslowPowerPair_one_right, ← ultraslowKernel_def]
      exact locallyIntegrableOn_ultraslowKernel hn
    · rw [ultraslowPowerConj_def, ultraslowPowerPair_one_right, ← ultraslowConj_def]
      exact locallyIntegrableOn_ultraslowConj hn
    · rw [ultraslowPowerKernel_def, ultraslowPowerConj_def, ultraslowPowerPair_one_right,
        ← ultraslowKernel_def, ← ultraslowConj_def]
      exact isPCKernelPair_ultraslowPair hn
    · rw [ultraslowPowerKernel_def, ultraslowPowerPair_one_right, ← ultraslowKernel_def]
      simp
    · rw [ultraslowPowerConj_def, ultraslowPowerPair_one_right, ← ultraslowConj_def]
      simp
  · let p := exists_rpow_pcKernelPair (isCompletelyMonotoneOnIoi_ultraslowKernel hn)
      (isCompletelyMonotoneOnIoi_ultraslowConj hn) (locallyIntegrableOn_ultraslowKernel hn)
      (locallyIntegrableOn_ultraslowConj hn)
      (fun _ hs ↦ realLaplaceTransform_ultraslowPair_mul hn hs) hδ₀ hlt
    have hpair : ultraslowPowerPair n δ =
        (Classical.choose p, Classical.choose (Classical.choose_spec p)) := by
      rw [ultraslowPowerPair, dite_eq_left ⟨hn, hδ₀, hlt⟩]
    rw [ultraslowPowerKernel_def, ultraslowPowerConj_def, hpair]
    exact Classical.choose_spec (Classical.choose_spec p)

theorem isCompletelyMonotoneOnIoi_ultraslowPowerKernel {n : ℕ} (hn : 1 ≤ n) {δ : ℝ}
    (hδ₀ : 0 < δ) (hδ₁ : δ ≤ 1) : TauCeti.IsCompletelyMonotoneOnIoi (ultraslowPowerKernel n δ) :=
  (ultraslowPowerPair_props hn hδ₀ hδ₁).1
theorem isCompletelyMonotoneOnIoi_ultraslowPowerConj {n : ℕ} (hn : 1 ≤ n) {δ : ℝ}
    (hδ₀ : 0 < δ) (hδ₁ : δ ≤ 1) : TauCeti.IsCompletelyMonotoneOnIoi (ultraslowPowerConj n δ) :=
  (ultraslowPowerPair_props hn hδ₀ hδ₁).2.1
theorem locallyIntegrableOn_ultraslowPowerKernel {n : ℕ} (hn : 1 ≤ n) {δ : ℝ}
    (hδ₀ : 0 < δ) (hδ₁ : δ ≤ 1) : LocallyIntegrableOn (ultraslowPowerKernel n δ) (Ici 0) volume :=
  (ultraslowPowerPair_props hn hδ₀ hδ₁).2.2.1
theorem locallyIntegrableOn_ultraslowPowerConj {n : ℕ} (hn : 1 ≤ n) {δ : ℝ}
    (hδ₀ : 0 < δ) (hδ₁ : δ ≤ 1) : LocallyIntegrableOn (ultraslowPowerConj n δ) (Ici 0) volume :=
  (ultraslowPowerPair_props hn hδ₀ hδ₁).2.2.2.1
theorem isPCKernelPair_ultraslowPowerPair {n : ℕ} (hn : 1 ≤ n) {δ : ℝ} (hδ₀ : 0 < δ)
    (hδ₁ : δ ≤ 1) : IsPCKernelPair (ultraslowPowerKernel n δ) (ultraslowPowerConj n δ) :=
  (ultraslowPowerPair_props hn hδ₀ hδ₁).2.2.2.2.1
theorem realLaplaceTransform_ultraslowPowerKernel {n : ℕ} (hn : 1 ≤ n) {δ : ℝ}
    (hδ₀ : 0 < δ) (hδ₁ : δ ≤ 1) {s : ℝ} (hs : 0 < s) :
    realLaplaceTransform (ultraslowPowerKernel n δ) s =
      s ^ (δ - 1) * realLaplaceTransform (ultraslowKernel n) s ^ δ :=
  (ultraslowPowerPair_props hn hδ₀ hδ₁).2.2.2.2.2.1 s hs
theorem realLaplaceTransform_ultraslowPowerConj {n : ℕ} (hn : 1 ≤ n) {δ : ℝ}
    (hδ₀ : 0 < δ) (hδ₁ : δ ≤ 1) {s : ℝ} (hs : 0 < s) :
    realLaplaceTransform (ultraslowPowerConj n δ) s =
      realLaplaceTransform (ultraslowConj n) s ^ δ :=
  (ultraslowPowerPair_props hn hδ₀ hδ₁).2.2.2.2.2.2 s hs

theorem isEquivalent_laplace_ultraslowPowerConj_atTop {n : ℕ} (hn : 1 ≤ n) {δ : ℝ}
    (hδ₀ : 0 < δ) (hδ₁ : δ ≤ 1) :
    (fun t ↦ realLaplaceTransform (ultraslowPowerConj n δ) t⁻¹) ~[atTop]
      fun t ↦ iterLog n t ^ δ :=
  (isEquivalent_rpow (isEquivalent_laplace_ultraslowConj_atTop hn)
    (isSlowlyVarying_iterLog hn).eventually_pos δ).congr_left
    ((eventually_gt_atTop (0 : ℝ)).mono fun _ ht ↦
      (realLaplaceTransform_ultraslowPowerConj hn hδ₀ hδ₁ (inv_pos.mpr ht)).symm)

theorem isEquivalent_laplace_ultraslowPowerConj_nhdsGT_zero {n : ℕ} (hn : 1 ≤ n) {δ : ℝ}
    (hδ₀ : 0 < δ) (hδ₁ : δ ≤ 1) :
    (fun t ↦ realLaplaceTransform (ultraslowPowerConj n δ) t⁻¹) ~[𝓝[>] 0]
      fun t ↦ t ^ δ * Real.log t⁻¹ ^ (δ * n) := by
  have hmem : Ioo (0 : ℝ) 1 ∈ 𝓝[>] (0 : ℝ) := Ioo_mem_nhdsGT zero_lt_one
  have hpos : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < t * Real.log t⁻¹ ^ n :=
    mem_of_superset hmem fun t ht ↦ mul_pos ht.1 (pow_pos
      (Real.log_pos (by rw [← one_div, lt_div_iff₀ ht.1]; linarith [ht.2])) n)
  refine ((isEquivalent_rpow (isEquivalent_laplace_ultraslowConj_nhdsGT_zero hn)
      hpos δ).congr_left
    (eventually_mem_nhdsWithin.mono fun _ (ht : 0 < _) ↦
      (realLaplaceTransform_ultraslowPowerConj hn hδ₀ hδ₁ (inv_pos.mpr ht)).symm)).congr_right
    (mem_of_superset hmem fun t ht ↦ ?_)
  have hlog : 0 ≤ Real.log t⁻¹ :=
    (Real.log_pos (by rw [← one_div, lt_div_iff₀ ht.1]; linarith [ht.2])).le
  change (t * Real.log t⁻¹ ^ n) ^ δ = t ^ δ * Real.log t⁻¹ ^ (δ * n)
  rw [Real.mul_rpow ht.1.le (pow_nonneg hlog n), ← Real.rpow_natCast (Real.log t⁻¹) n,
    ← Real.rpow_mul hlog, mul_comm (n : ℝ) δ]

theorem isRegularlyVarying_laplace_ultraslowPowerConj {n : ℕ} (hn : 1 ≤ n) {δ : ℝ}
    (hδ₀ : 0 < δ) (hδ₁ : δ ≤ 1) :
    IsRegularlyVarying (realLaplaceTransform (ultraslowPowerConj n δ)) (-δ) := by
  have hrv := (isRegularlyVarying_laplace_ultraslowConj hn).rpow_const δ
  rw [mul_neg_one] at hrv
  exact hrv.congr ((eventually_gt_atTop (0 : ℝ)).mono fun s hs ↦
    (realLaplaceTransform_ultraslowPowerConj hn hδ₀ hδ₁ hs).symm)

theorem isSlowlyVarying_laplace_inv_ultraslowPowerConj {n : ℕ} (hn : 1 ≤ n) {δ : ℝ}
    (hδ₀ : 0 < δ) (hδ₁ : δ ≤ 1) :
    IsSlowlyVarying (fun t ↦ realLaplaceTransform (ultraslowPowerConj n δ) t⁻¹) :=
  ((isSlowlyVarying_iterLog hn).rpow_const δ).of_isEquivalent
    (isEquivalent_laplace_ultraslowPowerConj_atTop hn hδ₀ hδ₁)

theorem not_integrableOn_ultraslowPowerConj {n : ℕ} (hn : 1 ≤ n) {δ : ℝ}
    (hδ₀ : 0 < δ) (hδ₁ : δ ≤ 1) :
    ¬ IntegrableOn (ultraslowPowerConj n δ) (Ioi 0) volume :=
  not_integrableOn_Ioi_of_tendsto_laplace_inv_atTop
    (fun _ ht ↦ (isCompletelyMonotoneOnIoi_ultraslowPowerConj hn hδ₀ hδ₁).nonneg ht)
    ((isEquivalent_laplace_ultraslowPowerConj_atTop hn hδ₀ hδ₁).symm.tendsto_atTop
      ((tendsto_rpow_atTop hδ₀).comp (tendsto_iterLog_atTop n)))

/-- Existence of a completely monotone $(\mathcal{PC})$ pair $(\phi_n^\delta, \psi_n^\delta)$
for all $n \ge 1$ and $\delta \in (0, 1)$, satisfying
$\widehat{\psi_n^\delta}(t^{-1}) \sim (\log^{[n]}(t))^\delta$ as $t \to \infty$ and
$\widehat{\psi_n^\delta}(t^{-1}) \sim t^\delta (\log(t^{-1}))^{\delta n}$ as $t \to 0^+$. -/
theorem coro_phi_psi_n_delta {n : ℕ} (hn : 1 ≤ n) {δ : ℝ} (hδ₀ : 0 < δ) (hδ₁ : δ < 1) :
    ∃ φ ψ : ℝ → ℝ, TauCeti.IsCompletelyMonotoneOnIoi φ ∧ TauCeti.IsCompletelyMonotoneOnIoi ψ ∧
      LocallyIntegrableOn φ (Ici 0) volume ∧ LocallyIntegrableOn ψ (Ici 0) volume ∧
      IsPCKernelPair φ ψ ∧
      ((fun t ↦ realLaplaceTransform ψ t⁻¹) ~[atTop] fun t ↦ iterLog n t ^ δ) ∧
      ((fun t ↦ realLaplaceTransform ψ t⁻¹) ~[𝓝[>] 0]
        fun t ↦ t ^ δ * Real.log t⁻¹ ^ (δ * n)) ∧
      IsRegularlyVarying (realLaplaceTransform ψ) (-δ) ∧
      ¬ IntegrableOn ψ (Ioi 0) volume :=
  ⟨ultraslowPowerKernel n δ, ultraslowPowerConj n δ,
    isCompletelyMonotoneOnIoi_ultraslowPowerKernel hn hδ₀ hδ₁.le,
    isCompletelyMonotoneOnIoi_ultraslowPowerConj hn hδ₀ hδ₁.le,
    locallyIntegrableOn_ultraslowPowerKernel hn hδ₀ hδ₁.le,
    locallyIntegrableOn_ultraslowPowerConj hn hδ₀ hδ₁.le,
    isPCKernelPair_ultraslowPowerPair hn hδ₀ hδ₁.le,
    isEquivalent_laplace_ultraslowPowerConj_atTop hn hδ₀ hδ₁.le,
    isEquivalent_laplace_ultraslowPowerConj_nhdsGT_zero hn hδ₀ hδ₁.le,
    isRegularlyVarying_laplace_ultraslowPowerConj hn hδ₀ hδ₁.le,
    not_integrableOn_ultraslowPowerConj hn hδ₀ hδ₁.le⟩

/-- Canonical fractional-logarithmic $(\mathcal{PC})$ pair $(\phi_1^\delta, \psi_1^\delta)$
for $\delta \in (0, 1]$, defined as `ultraslowPowerPair 1 δ` (coinciding with `kochubeiPair` at
$\delta = 1$). -/
def ultraslowBasePair (δ : ℝ) : (ℝ → ℝ) × (ℝ → ℝ) := ultraslowPowerPair 1 δ

/-- Left kernel $\phi_1^\delta$ of `ultraslowBasePair δ`. -/
def ultraslowBaseKernel (δ : ℝ) : ℝ → ℝ := (ultraslowBasePair δ).1

/-- Conjugate kernel $\psi_1^\delta$ of `ultraslowBasePair δ`. -/
def ultraslowBaseConj (δ : ℝ) : ℝ → ℝ := (ultraslowBasePair δ).2

theorem ultraslowBaseKernel_def (δ : ℝ) :
    ultraslowBaseKernel δ = (ultraslowBasePair δ).1 := by rfl
theorem ultraslowBaseConj_def (δ : ℝ) : ultraslowBaseConj δ = (ultraslowBasePair δ).2 := by rfl
@[simp, grind =] theorem ultraslowBasePair_fst (δ : ℝ) :
    (ultraslowBasePair δ).1 = ultraslowBaseKernel δ := by rfl
@[simp, grind =] theorem ultraslowBasePair_snd (δ : ℝ) :
    (ultraslowBasePair δ).2 = ultraslowBaseConj δ := by rfl
theorem ultraslowBasePair_one : ultraslowBasePair 1 = kochubeiPair := by
  rw [ultraslowBasePair, ultraslowPowerPair_one_right, ultraslowPair_one]

theorem isCompletelyMonotoneOnIoi_ultraslowBaseKernel {δ : ℝ} (hδ₀ : 0 < δ) (hδ₁ : δ ≤ 1) :
    TauCeti.IsCompletelyMonotoneOnIoi (ultraslowBaseKernel δ) :=
  isCompletelyMonotoneOnIoi_ultraslowPowerKernel le_rfl hδ₀ hδ₁
theorem isCompletelyMonotoneOnIoi_ultraslowBaseConj {δ : ℝ} (hδ₀ : 0 < δ) (hδ₁ : δ ≤ 1) :
    TauCeti.IsCompletelyMonotoneOnIoi (ultraslowBaseConj δ) :=
  isCompletelyMonotoneOnIoi_ultraslowPowerConj le_rfl hδ₀ hδ₁
theorem locallyIntegrableOn_ultraslowBaseKernel {δ : ℝ} (hδ₀ : 0 < δ) (hδ₁ : δ ≤ 1) :
    LocallyIntegrableOn (ultraslowBaseKernel δ) (Ici 0) volume :=
  locallyIntegrableOn_ultraslowPowerKernel le_rfl hδ₀ hδ₁
theorem locallyIntegrableOn_ultraslowBaseConj {δ : ℝ} (hδ₀ : 0 < δ) (hδ₁ : δ ≤ 1) :
    LocallyIntegrableOn (ultraslowBaseConj δ) (Ici 0) volume :=
  locallyIntegrableOn_ultraslowPowerConj le_rfl hδ₀ hδ₁
theorem isPCKernelPair_ultraslowBasePair {δ : ℝ} (hδ₀ : 0 < δ) (hδ₁ : δ ≤ 1) :
    IsPCKernelPair (ultraslowBaseKernel δ) (ultraslowBaseConj δ) :=
  isPCKernelPair_ultraslowPowerPair le_rfl hδ₀ hδ₁

theorem realLaplaceTransform_ultraslowBaseKernel {δ : ℝ} (hδ₀ : 0 < δ) (hδ₁ : δ ≤ 1)
    {s : ℝ} (hs : 0 < s) :
    realLaplaceTransform (ultraslowBaseKernel δ) s =
      s⁻¹ * (if s = 1 then 1 else (s - 1) / Real.log s) ^ δ := by
  have h0 := realLaplaceTransform_ultraslowPowerKernel le_rfl hδ₀ hδ₁ hs
  change realLaplaceTransform (ultraslowBaseKernel δ) s = _ at h0
  rw [h0, ultraslowKernel_def, ultraslowPair_one, kochubeiPair_fst,
    realLaplaceTransform_thetaKernel_one hs]
  by_cases hs1 : s = 1
  · subst hs1; simp
  · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hs1), ite_eq_right_iff.mpr (fun h ↦ absurd h hs1)]
    have hpos_q : 0 < (s - 1) / Real.log s := by
      simpa using inv_pos.mpr (log_div_sub_one_pos hs hs1)
    rw [show (s - 1) / (s * Real.log s) = s⁻¹ * ((s - 1) / Real.log s) by ring,
      Real.mul_rpow (inv_pos.mpr hs).le hpos_q.le, Real.inv_rpow hs.le, ← Real.rpow_neg hs.le,
      ← mul_assoc, ← Real.rpow_add hs, show (δ - 1) + -δ = -1 by ring, Real.rpow_neg_one]

theorem realLaplaceTransform_ultraslowBaseConj {δ : ℝ} (hδ₀ : 0 < δ) (hδ₁ : δ ≤ 1)
    {s : ℝ} (hs : 0 < s) :
    realLaplaceTransform (ultraslowBaseConj δ) s =
      (if s = 1 then 1 else Real.log s / (s - 1)) ^ δ := by
  have h0 := realLaplaceTransform_ultraslowPowerConj le_rfl hδ₀ hδ₁ hs
  change realLaplaceTransform (ultraslowBaseConj δ) s = _ at h0
  rw [h0, ultraslowConj_def, ultraslowPair_one, kochubeiPair_snd,
    realLaplaceTransform_kochubeiConj hs]

theorem isEquivalent_laplace_ultraslowBaseConj_atTop {δ : ℝ} (hδ₀ : 0 < δ) (hδ₁ : δ ≤ 1) :
    (fun t ↦ realLaplaceTransform (ultraslowBaseConj δ) t⁻¹) ~[atTop] fun t ↦ Real.log t ^ δ :=
  (isEquivalent_laplace_ultraslowPowerConj_atTop le_rfl hδ₀ hδ₁).congr_right
    (Eventually.of_forall fun _ ↦ by dsimp only; rw [iterLog_one])

theorem isEquivalent_laplace_ultraslowBaseConj_nhdsGT_zero {δ : ℝ} (hδ₀ : 0 < δ) (hδ₁ : δ ≤ 1) :
    (fun t ↦ realLaplaceTransform (ultraslowBaseConj δ) t⁻¹) ~[𝓝[>] 0]
      fun t ↦ (t * Real.log t⁻¹) ^ δ :=
  (isEquivalent_laplace_ultraslowPowerConj_nhdsGT_zero le_rfl hδ₀ hδ₁).congr_right
    (mem_of_superset (Ioo_mem_nhdsGT zero_lt_one) fun t ht ↦ by
      have hlog : 0 ≤ Real.log t⁻¹ :=
        (Real.log_pos (by rw [← one_div, lt_div_iff₀ ht.1]; linarith [ht.2])).le
      simp only [mem_ofPred_eq, Nat.cast_one, mul_one, ← Real.mul_rpow ht.1.le hlog])

theorem isSlowlyVarying_laplace_inv_ultraslowBaseConj {δ : ℝ} (hδ₀ : 0 < δ) (hδ₁ : δ ≤ 1) :
    IsSlowlyVarying (fun t ↦ realLaplaceTransform (ultraslowBaseConj δ) t⁻¹) :=
  isSlowlyVarying_laplace_inv_ultraslowPowerConj le_rfl hδ₀ hδ₁

theorem isRegularlyVarying_laplace_ultraslowBaseConj {δ : ℝ} (hδ₀ : 0 < δ) (hδ₁ : δ ≤ 1) :
    IsRegularlyVarying (realLaplaceTransform (ultraslowBaseConj δ)) (-δ) :=
  isRegularlyVarying_laplace_ultraslowPowerConj le_rfl hδ₀ hδ₁

/-- For every $\delta \in (0, 1]$, the fractional-logarithmic conjugate kernel $\psi_1^\delta$
is not integrable on $(0, \infty)$. -/
theorem not_integrableOn_ultraslowBaseConj {δ : ℝ} (hδ₀ : 0 < δ) (hδ₁ : δ ≤ 1) :
    ¬ IntegrableOn (ultraslowBaseConj δ) (Ioi 0) volume :=
  not_integrableOn_ultraslowPowerConj le_rfl hδ₀ hδ₁

/-- Existence of a completely monotone $(\mathcal{PC})$ pair $(\phi_1^\delta, \psi_1^\delta)$
for $\delta \in (0, 1]$ with $\widehat{\psi_1^\delta}(t^{-1}) \sim (\log t)^\delta$ as
$t \to \infty$ and $\widehat{\psi_1^\delta}(t^{-1}) \sim (t \log(t^{-1}))^\delta$ as
$t \to 0^+$. -/
theorem coro_phi_delta {δ : ℝ} (hδ₀ : 0 < δ) (hδ₁ : δ ≤ 1) :
    ∃ φ ψ : ℝ → ℝ, TauCeti.IsCompletelyMonotoneOnIoi φ ∧ TauCeti.IsCompletelyMonotoneOnIoi ψ ∧
      LocallyIntegrableOn φ (Ici 0) volume ∧ LocallyIntegrableOn ψ (Ici 0) volume ∧
      IsPCKernelPair φ ψ ∧
      (∀ s > 0, realLaplaceTransform φ s =
        s⁻¹ * (if s = 1 then 1 else (s - 1) / Real.log s) ^ δ) ∧
      (∀ s > 0, realLaplaceTransform ψ s =
        (if s = 1 then 1 else Real.log s / (s - 1)) ^ δ) ∧
      ((fun t ↦ realLaplaceTransform ψ t⁻¹) ~[atTop] fun t ↦ Real.log t ^ δ) ∧
      ((fun t ↦ realLaplaceTransform ψ t⁻¹) ~[𝓝[>] 0] fun t ↦ (t * Real.log t⁻¹) ^ δ) ∧
      ¬ IntegrableOn ψ (Ioi 0) volume :=
  ⟨ultraslowBaseKernel δ, ultraslowBaseConj δ,
    isCompletelyMonotoneOnIoi_ultraslowBaseKernel hδ₀ hδ₁,
    isCompletelyMonotoneOnIoi_ultraslowBaseConj hδ₀ hδ₁,
    locallyIntegrableOn_ultraslowBaseKernel hδ₀ hδ₁,
    locallyIntegrableOn_ultraslowBaseConj hδ₀ hδ₁,
    isPCKernelPair_ultraslowBasePair hδ₀ hδ₁,
    fun _ hs ↦ realLaplaceTransform_ultraslowBaseKernel hδ₀ hδ₁ hs,
    fun _ hs ↦ realLaplaceTransform_ultraslowBaseConj hδ₀ hδ₁ hs,
    isEquivalent_laplace_ultraslowBaseConj_atTop hδ₀ hδ₁,
    isEquivalent_laplace_ultraslowBaseConj_nhdsGT_zero hδ₀ hδ₁,
    not_integrableOn_ultraslowBaseConj hδ₀ hδ₁⟩

end Papers.arxiv_2101_07323

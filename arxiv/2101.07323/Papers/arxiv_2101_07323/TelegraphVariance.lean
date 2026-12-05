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

public import PaperLib.Analysis.Asymptotics.Tauberian.KaramataFeller
public import Papers.arxiv_2101_07323.TelegraphProcess

import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Papers.arxiv_2101_07323.CompletelyMonotoneKernels

/-!
# Karamata–Feller Tauberian Theorem and Asymptotic Behavior of Telegraph Variance

Karamata–Feller Tauberian equivalences and the short-time and long-time asymptotic behavior of the
variance `telegraphVariance η ν ℓ` for $(\mathcal{PC})$ kernel pairs $(k, \ell)$ in
`arXiv:2101.07323v1`, proved under standard Lean axioms:

- Theorem 2.5 (``): `karamata_feller_telegraph_atTop_iff` and
  `karamata_feller_telegraph_nhdsGT_zero_iff`, bridging `realLaplaceTransform` with PaperLib's
  Karamata–Feller Tauberian equivalences.
- Theorem 3.2 (``):
  - Short-time asymptotic `IsPCKernelPair.telegraphVariance_asymp_zero` ($\text{Var}[X(t)] \sim
    \frac{2\nu}{\Gamma(1 - 2\varrho_1)} \widehat{\ell}(t^{-1})^2$ as $t \to 0^+$ when
    $\widehat{\ell}$ is regularly varying of index $\varrho_1 < 1/2$).
  - Non-integrability equivalence
    `IsPCKernelPair.not_integrableOn_right_iff_tendsto_laplace_inv_atTop`:
    $\ell \notin L^1(0, \infty)$ if and only if $\lim_{t \to \infty} \widehat{\ell}(t^{-1}) =
    \infty$.
  - Long-time asymptotic `IsPCKernelPair.telegraphVariance_asymp_atTop` ($\text{Var}[X(t)] \sim
    \frac{2\nu}{\eta \Gamma(1 + \varrho_2)} \widehat{\ell}(t^{-1})$ as $t \to \infty$ when
    $\varrho_2 > -1$ and $\ell \notin L^1(0, \infty)$) and automatic positive-index version
    `IsPCKernelPair.telegraphVariance_asymp_atTop_of_pos_index` ($\varrho_2 > 0$).
  - Sharpness counterexample at $\varrho_2 = 0$ with $\ell \in L^1(0, \infty)$:
    `exists_pcKernelPair_regularlyVarying_zero_not_tendsto_telegraphVariance`.

## Main declarations

- `Papers.arxiv_2101_07323.karamata_feller_telegraph_atTop_iff`,
  `Papers.arxiv_2101_07323.karamata_feller_telegraph_nhdsGT_zero_iff`
- `Papers.arxiv_2101_07323.IsPCKernelPair.telegraphVariance_asymp_zero`,
  `Papers.arxiv_2101_07323.IsPCKernelPair.not_integrableOn_right_iff_tendsto_laplace_inv_atTop`,
  `Papers.arxiv_2101_07323.IsPCKernelPair.telegraphVariance_asymp_atTop`,
  `Papers.arxiv_2101_07323.IsPCKernelPair.telegraphVariance_asymp_atTop_of_pos_index`
- `Papers.arxiv_2101_07323` witness:
  `exists_pcKernelPair_regularlyVarying_zero_not_tendsto_telegraphVariance`

## Source correspondence

In `Non-local-Tele-_Alegria-Pozo_-Accepted-Version.tex`
(`arXiv:2101.07323v1`):

- Section 2 (``, lines 210–222): Karamata–Feller Tauberian equivalences.
- Section 3 (``, ``, ``,
  lines 244–283): short-time and long-time variance asymptotics.

## Formalization Notes

In Theorem 3.2 (``, ``, `arXiv:2101.07323v1`,
lines 248–251), the long-time asymptotic relies on $\lim_{\lambda \to 0^+} \widehat{\ell}(\lambda)
= \infty$ (equivalently $\ell \notin L^1(0, \infty)$) to replace $1 + \eta \widehat{\ell}(\lambda)$
by $\eta \widehat{\ell}(\lambda)$. This fails when $\varrho_2 \le 0$ and $\ell \in L^1(0, \infty)$:
for $(k, \ell) = (g_{1/2} + 1, r_1(g_{1/2})) \in (\mathcal{PC})$, $t \mapsto \widehat{\ell}(t^{-1})$
is slowly varying ($\varrho_2 = 0$) with limit $1$, and
$\mathrm{Var}[X(t)] \to \frac{2\nu}{1 + \eta} \ne \frac{2\nu}{\eta}$
(`exists_pcKernelPair_regularlyVarying_zero_not_tendsto_telegraphVariance`).
Adding $\ell \notin L^1(0, \infty)$ (`telegraphVariance_asymp_atTop`) or $\varrho_2 > 0$
(`telegraphVariance_asymp_atTop_of_pos_index`) repairs the statement.
-/

public section
noncomputable section

namespace Papers.arxiv_2101_07323

open Asymptotics Filter LaplaceTransform MeasureTheory Set
open scoped Topology

/-! ### 1. Karamata–Feller Tauberian Theorem for `realLaplaceTransform` -/

/-- Karamata–Feller Tauberian equivalence at $s \to +\infty$ / $t \to 0^+$ expressed using
`realLaplaceTransform`. -/
theorem karamata_feller_telegraph_atTop_iff {L₁ w : ℝ → ℝ} {β : ℝ}
    (hβ : 0 < β) (hL₁ : IsSlowlyVarying L₁)
    (hw_mono : MonotoneOn w (Ioi 0) ∨ AntitoneOn w (Ioi 0))
    (hw_lap : ∀ s : ℝ, 0 < s →
      IntegrableOn (fun t ↦ Real.exp (-s * t) * w t) (Ioi 0) volume) :
    ((fun s : ℝ ↦ realLaplaceTransform w s) ~[atTop] fun s ↦ s ^ (-β) * L₁ s) ↔
      (w ~[𝓝[>] (0 : ℝ)] fun t ↦ (t ^ (β - 1) / Real.Gamma β) * L₁ t⁻¹) := by
  have heq : (fun s : ℝ ↦ realLaplaceTransform w s) =
      fun s : ℝ ↦ ∫ t in Ioi 0, Real.exp (-s * t) * w t :=
    funext (realLaplaceTransform_def w)
  rw [heq]
  exact karamata_feller_atTop_iff_nhdsGT_zero hβ hL₁ hw_mono hw_lap

/-- Karamata–Feller Tauberian equivalence at $s \to 0^+$ / $t \to +\infty$ expressed using
`realLaplaceTransform`. -/
theorem karamata_feller_telegraph_nhdsGT_zero_iff {L₂ w : ℝ → ℝ} {β : ℝ}
    (hβ : 0 < β) (hL₂ : IsSlowlyVarying L₂)
    (hw_mono : MonotoneOn w (Ioi 0) ∨ AntitoneOn w (Ioi 0))
    (hw_lap : ∀ s : ℝ, 0 < s →
      IntegrableOn (fun t ↦ Real.exp (-s * t) * w t) (Ioi 0) volume) :
    ((fun s : ℝ ↦ realLaplaceTransform w s) ~[𝓝[>] (0 : ℝ)] fun s ↦ s ^ (-β) * L₂ s⁻¹) ↔
      (w ~[atTop] fun t ↦ (t ^ (β - 1) / Real.Gamma β) * L₂ t) := by
  have heq : (fun s : ℝ ↦ realLaplaceTransform w s) =
      fun s : ℝ ↦ ∫ t in Ioi 0, Real.exp (-s * t) * w t :=
    funext (realLaplaceTransform_def w)
  rw [heq]
  exact karamata_feller_nhdsGT_zero_iff_atTop hβ hL₂ hw_mono hw_lap

/-! ### 2. Short-Time Asymptotic Behavior of Telegraph Variance -/

/-- Short-time asymptotic behavior of the non-local telegraph variance:
$\mathrm{Var}[X(t)] \sim \frac{2\nu}{\Gamma(1 - 2\varrho_1)} \widehat{\ell}(t^{-1})^2$ as
$t \to 0^+$ when $\widehat{\ell}$ is regularly varying of index $\varrho_1 < 1 / 2$. -/
theorem IsPCKernelPair.telegraphVariance_asymp_zero {k ℓ : ℝ → ℝ} (h : IsPCKernelPair k ℓ)
    {η ν ϱ₁ : ℝ} (hη : 0 < η) (hν : 0 < ν) (hϱ₁ : ϱ₁ < 1 / 2)
    (hlap : IsRegularlyVarying (realLaplaceTransform ℓ) ϱ₁) :
    telegraphVariance η ν ℓ ~[𝓝[>] 0]
      fun t ↦ (2 * ν / Real.Gamma (1 - 2 * ϱ₁)) * (realLaplaceTransform ℓ t⁻¹) ^ 2 := by
  let β : ℝ := 1 - 2 * ϱ₁
  have hβ : 0 < β := by dsimp only [β]; linarith
  let L₁ : ℝ → ℝ := fun s ↦ 2 * ν * (s ^ (-(2 * ϱ₁)) * (realLaplaceTransform ℓ s) ^ 2)
  have hsq_rv : IsRegularlyVarying (fun s ↦ (realLaplaceTransform ℓ s) ^ 2) (2 * ϱ₁) := by
    have hmul := hlap.mul hlap
    rw [show ϱ₁ + ϱ₁ = 2 * ϱ₁ by ring] at hmul
    exact hmul.congr (Eventually.of_forall fun s ↦ (sq (realLaplaceTransform ℓ s)).symm)
  have hL₁ : IsSlowlyVarying L₁ :=
    (isRegularlyVarying_iff_isSlowlyVarying_rpow_neg_mul.mp hsq_rv).const_mul (by positivity)
  have hlap_asymp : (fun s : ℝ ↦ realLaplaceTransform (telegraphVariance η ν ℓ) s) ~[atTop]
      fun s ↦ s ^ (-β) * L₁ s := by
    have hlim_den : Tendsto (fun s : ℝ ↦ (1 + η * realLaplaceTransform ℓ s)⁻¹) atTop (𝓝 1) := by
      have htend := (tendsto_const_nhds.add
        (h.tendsto_realLaplaceTransform_right_atTop.const_mul η) :
          Tendsto (fun s : ℝ ↦ 1 + η * realLaplaceTransform ℓ s) atTop (𝓝 (1 + η * 0)))
      rw [mul_zero, add_zero] at htend
      simpa only [inv_one] using htend.inv₀ one_ne_zero
    have hden_ne : ∀ᶠ s : ℝ in atTop, s ^ (-β) * L₁ s ≠ 0 := by
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with s hs
      have hℓ_pos := h.realLaplaceTransform_right_pos hs
      dsimp only [L₁]
      positivity
    refine isEquivalent_of_tendsto_one (hlim_den.congr' ?_)
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with s hs
    have hℓ_ne := (h.realLaplaceTransform_right_pos hs).ne'
    have hs_ne := hs.ne'
    have hpow : s ^ (-β) * s ^ (-(2 * ϱ₁)) = s⁻¹ := by
      dsimp only [β]
      rw [← Real.rpow_add hs, show -(1 - 2 * ϱ₁) + -(2 * ϱ₁) = -1 by ring, Real.rpow_neg_one]
    rw [Pi.div_apply, h.realLaplaceTransform_telegraphVariance hη hν.le hs]
    dsimp only [L₁]
    rw [show s ^ (-β) * (2 * ν * (s ^ (-(2 * ϱ₁)) * realLaplaceTransform ℓ s ^ 2)) =
        (2 * ν / s) * realLaplaceTransform ℓ s ^ 2 by
      calc s ^ (-β) * (2 * ν * (s ^ (-(2 * ϱ₁)) * realLaplaceTransform ℓ s ^ 2))
          = 2 * ν * (s ^ (-β) * s ^ (-(2 * ϱ₁))) * realLaplaceTransform ℓ s ^ 2 := by ring
        _ = (2 * ν / s) * realLaplaceTransform ℓ s ^ 2 := by rw [hpow]; ring]
    have hden1 : 1 + η * realLaplaceTransform ℓ s ≠ 0 :=
      (add_pos_of_pos_of_nonneg zero_lt_one
        (mul_nonneg hη.le (h.realLaplaceTransform_right_pos hs).le)).ne'
    field_simp [hs_ne, hℓ_ne, hν.ne', hden1]
  have hkf := (karamata_feller_telegraph_atTop_iff hβ hL₁
    (Or.inl (h.monotoneOn_Ioi_telegraphVariance hη hν.le))
    (fun s hs ↦ h.integrableOn_exp_mul_telegraphVariance hη hν.le hs)).mp hlap_asymp
  refine hkf.trans (EventuallyEq.isEquivalent ?_)
  filter_upwards [eventually_mem_nhdsWithin] with t (ht : 0 < t)
  dsimp only [β, L₁]
  have htpow : t ^ (1 - 2 * ϱ₁ - 1) * (t⁻¹) ^ (-(2 * ϱ₁)) = 1 := by
    rw [show (1 - 2 * ϱ₁ - 1 : ℝ) = -(2 * ϱ₁) by ring, Real.inv_rpow ht.le,
      ← Real.rpow_neg ht.le, neg_neg, ← Real.rpow_add ht, neg_add_cancel, Real.rpow_zero]
  calc (t ^ (1 - 2 * ϱ₁ - 1) / Real.Gamma (1 - 2 * ϱ₁)) *
        (2 * ν * ((t⁻¹) ^ (-(2 * ϱ₁)) * realLaplaceTransform ℓ t⁻¹ ^ 2))
      = (2 * ν / Real.Gamma (1 - 2 * ϱ₁)) *
          (t ^ (1 - 2 * ϱ₁ - 1) * (t⁻¹) ^ (-(2 * ϱ₁))) * realLaplaceTransform ℓ t⁻¹ ^ 2 := by ring
    _ = (2 * ν / Real.Gamma (1 - 2 * ϱ₁)) * realLaplaceTransform ℓ t⁻¹ ^ 2 := by
        rw [htpow, mul_one]

/-! ### 3. Non-Integrability Equivalence and Long-Time Asymptotic Behavior -/

private lemma exists_nonneg_measurable_ae_eq_Ioi {f : ℝ → ℝ}
    (hf : LocallyIntegrableOn f (Ici 0) volume)
    (hnn : ∀ᵐ t ∂(volume.restrict (Ioi 0)), 0 ≤ f t) :
    ∃ g : ℝ → ℝ, Measurable g ∧ (∀ t, 0 ≤ g t) ∧ g =ᵐ[volume.restrict (Ioi 0)] f := by
  have haesm : AEStronglyMeasurable f (volume.restrict (Ioi (0 : ℝ))) :=
    (hf.mono_set Ioi_subset_Ici_self).aestronglyMeasurable
  let g₀ : ℝ → ℝ := (Ioi (0 : ℝ)).indicator (haesm.mk f)
  have hg₀_m : Measurable g₀ :=
    haesm.stronglyMeasurable_mk.measurable.indicator measurableSet_Ioi
  have hg₀_ae : g₀ =ᵐ[volume.restrict (Ioi 0)] f := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi, haesm.ae_eq_mk] with t ht hmk
    simp [g₀, indicator_of_mem ht, hmk]
  refine ⟨fun t ↦ max (g₀ t) 0, hg₀_m.max measurable_const, fun _ ↦ le_max_right _ _, ?_⟩
  filter_upwards [hg₀_ae, hnn] with t ht hft
  rw [ht, max_eq_left hft]

/-- For a $(\mathcal{PC})$ kernel pair $(k, \ell)$, $\ell \notin L^1(0, \infty)$ if and only if
$\lim_{t \to \infty} \widehat{\ell}(t^{-1}) = \infty$. -/
theorem IsPCKernelPair.not_integrableOn_right_iff_tendsto_laplace_inv_atTop
    {k ℓ : ℝ → ℝ} (h : IsPCKernelPair k ℓ) :
    ¬ IntegrableOn ℓ (Ioi 0) volume ↔
      Tendsto (fun t ↦ realLaplaceTransform ℓ t⁻¹) atTop atTop := by
  constructor
  · intro hnot
    have hunb : ∀ C : ℝ, ∃ R > (0 : ℝ), C < ∫ s in Ioc 0 R, ℓ s := by
      intro C
      by_contra hbdd
      push Not at hbdd
      rcases exists_nonneg_measurable_ae_eq_Ioi h.locIntegrable_right h.ae_nonneg_right with
        ⟨ℓ_p, hℓ_m, hℓ_nn, hℓ_ae⟩
      have hsub_le : ∀ n : ℕ, ∫⁻ s in Ioc 0 ((n : ℝ) + 1), ENNReal.ofReal (ℓ_p s) ≤
          ENNReal.ofReal (max C 0) := fun n ↦ by
        have hint_n : IntegrableOn ℓ_p (Ioc 0 ((n : ℝ) + 1)) :=
          ((h.locIntegrable_right.integrableOn_compact_subset Icc_subset_Ici_self
            isCompact_Icc).mono_set Ioc_subset_Icc_self).congr_fun_ae
            (ae_restrict_of_ae_restrict_of_subset Ioc_subset_Ioi_self hℓ_ae.symm)
        rw [← ofReal_integral_eq_lintegral_ofReal hint_n (Eventually.of_forall fun _ ↦ hℓ_nn _)]
        refine ENNReal.ofReal_le_ofReal ((le_trans ?_ (hbdd ((n : ℝ) + 1) (by positivity))).trans
          (le_max_left C 0))
        exact le_of_eq (integral_congr_ae
          (ae_restrict_of_ae_restrict_of_subset Ioc_subset_Ioi_self hℓ_ae))
      have hcov : (⋃ n : ℕ, Ioc (0 : ℝ) ((n : ℝ) + 1)) = Ioi (0 : ℝ) := by
        refine Subset.antisymm (iUnion_subset fun n _ hx ↦ hx.1) fun x (hx : 0 < x) ↦ ?_
        exact mem_iUnion.mpr ⟨⌈x⌉₊, hx, by linarith [Nat.le_ceil x]⟩
      have hfin : ∫⁻ s in Ioi (0 : ℝ), ENNReal.ofReal (ℓ_p s) < ⊤ := by
        have hdir : Directed (· ⊆ ·) fun n : ℕ ↦ Ioc (0 : ℝ) ((n : ℝ) + 1) :=
          Monotone.directed_le fun m n hmn ↦
            Ioc_subset_Ioc_right (by exact_mod_cast Nat.add_le_add_right hmn 1)
        rw [← hcov, setLIntegral_iUnion_of_directed _ hdir]
        exact (iSup_le hsub_le).trans_lt ENNReal.ofReal_lt_top
      have hℓp_int : IntegrableOn ℓ_p (Ioi 0) := by
        refine ⟨hℓ_m.aestronglyMeasurable, ?_⟩
        rw [hasFiniteIntegral_iff_eNorm]
        simpa only [Real.eNorm_eq_ofReal (hℓ_nn _)] using hfin
      exact hnot (hℓp_int.congr_fun_ae hℓ_ae)
    rw [tendsto_atTop_atTop]
    intro M
    obtain ⟨R, hR_pos, hR_gt⟩ := hunb (2 * max M 1)
    refine ⟨max 1 (R / Real.log 2), fun t ht ↦ ?_⟩
    have ht_pos : 0 < t := lt_of_lt_of_le zero_lt_one ((le_max_left 1 _).trans ht)
    have ht_log : R / Real.log 2 ≤ t := (le_max_right 1 _).trans ht
    have hhalf_le : ∀ s ∈ Ioc (0 : ℝ) R, 1 / 2 ≤ Real.exp (-t⁻¹ * s) := fun s hs ↦ by
      have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
      have h1 : t⁻¹ * s ≤ t⁻¹ * R := mul_le_mul_of_nonneg_left hs.2 (inv_nonneg.mpr ht_pos.le)
      have h2 : t⁻¹ * R ≤ Real.log 2 := by
        rw [inv_mul_le_iff₀ ht_pos]
        exact (div_le_iff₀ hlog2).mp ht_log
      calc (1 / 2 : ℝ) = Real.exp (-Real.log 2) := by
            rw [Real.exp_neg, Real.exp_log two_pos, one_div]
        _ ≤ Real.exp (-t⁻¹ * s) := Real.exp_le_exp.mpr (by linarith)
    have hint_R : IntegrableOn ℓ (Ioc 0 R) :=
      (h.locIntegrable_right.integrableOn_compact_subset Icc_subset_Ici_self
        isCompact_Icc).mono_set Ioc_subset_Icc_self
    have hint_lap := h.integrableOn_exp_mul_right (inv_pos.mpr ht_pos)
    have hle1 : M ≤ (1 / 2 : ℝ) * ∫ s in Ioc 0 R, ℓ s := by
      have hM : M ≤ max M 1 := le_max_left M 1
      linarith
    have hle2 : (1 / 2 : ℝ) * ∫ s in Ioc 0 R, ℓ s ≤
        ∫ s in Ioc 0 R, Real.exp (-t⁻¹ * s) * ℓ s := by
      rw [← integral_const_mul]
      refine integral_mono_ae (hint_R.const_mul (1 / 2)) (hint_lap.mono_set Ioc_subset_Ioi_self) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioc,
        ae_restrict_of_ae_restrict_of_subset Ioc_subset_Ioi_self h.ae_nonneg_right]
        with s hs hℓs
      exact mul_le_mul_of_nonneg_right (hhalf_le s hs) hℓs
    have hle3 : ∫ s in Ioc 0 R, Real.exp (-t⁻¹ * s) * ℓ s ≤ realLaplaceTransform ℓ t⁻¹ := by
      rw [realLaplaceTransform_def]
      exact setIntegral_mono_set hint_lap
        (h.ae_nonneg_right.mono fun s hs ↦ mul_nonneg (Real.exp_pos _).le hs)
        Ioc_subset_Ioi_self.eventuallySubset
    exact hle1.trans (hle2.trans hle3)
  · intro htend h_int
    let I : ℝ := ∫ s in Ioi (0 : ℝ), ℓ s
    have hbdd : ∀ t > (0 : ℝ), realLaplaceTransform ℓ t⁻¹ ≤ I := fun t ht ↦ by
      rw [realLaplaceTransform_def]
      refine integral_mono_ae (h.integrableOn_exp_mul_right (inv_pos.mpr ht)) h_int ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi, h.ae_nonneg_right] with s (hs : 0 < s) hℓs
      exact mul_le_of_le_one_left hℓs
        (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg
          (neg_nonpos.mpr (inv_nonneg.mpr ht.le)) hs.le))
    obtain ⟨t, ht_ge, ht_gt⟩ :=
      ((eventually_gt_atTop (0 : ℝ)).and (htend.eventually_gt_atTop I)).exists
    linarith [hbdd t ht_ge]

private lemma continuousOn_realLaplaceTransform_Ioi {k ℓ : ℝ → ℝ} (h : IsPCKernelPair k ℓ) :
    ContinuousOn (realLaplaceTransform ℓ) (Ioi 0) := by
  intro s₀ (hs₀ : 0 < s₀)
  have hlim : Tendsto (fun s : ℝ ↦ ∫ t in Ioi 0, Real.exp (-s * t) * ℓ t) (𝓝 s₀)
      (𝓝 (∫ t in Ioi 0, Real.exp (-s₀ * t) * ℓ t)) := by
    refine tendsto_integral_filter_of_dominated_convergence
      (fun t ↦ ‖Real.exp (-(s₀ / 2) * t) * ℓ t‖) ?_ ?_
      (h.integrableOn_exp_mul_right (half_pos hs₀)).norm ?_
    · filter_upwards [lt_mem_nhds (half_lt_self hs₀)] with s hs
      exact (h.integrableOn_exp_mul_right ((half_pos hs₀).trans hs)).aestronglyMeasurable
    · filter_upwards [lt_mem_nhds (half_lt_self hs₀)] with s hs
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 0 < t)
      rw [norm_mul, norm_mul, Real.norm_of_nonneg (Real.exp_pos _).le,
        Real.norm_of_nonneg (Real.exp_pos _).le]
      exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (by nlinarith)) (norm_nonneg _)
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t _
      exact ((Real.continuous_exp.comp (continuous_id.neg.mul continuous_const)).mul_const
        (ℓ t)).continuousAt.tendsto
  have hcont_at : ContinuousAt (realLaplaceTransform ℓ) s₀ := by
    rw [ContinuousAt]
    simpa only [← realLaplaceTransform_def] using hlim
  exact hcont_at.continuousWithinAt

private lemma measurable_ite_pos_of_continuousOn_Ioi {g : ℝ → ℝ} (c : ℝ)
    (hg : ContinuousOn g (Ioi 0)) :
    Measurable fun t : ℝ ↦ if 0 < t then g t else c := by
  have hc_exp : Continuous fun y : ℝ ↦ g (Real.exp y) :=
    hg.comp_continuous Real.continuous_exp fun y ↦ Real.exp_pos y
  have heq : (fun t : ℝ ↦ if 0 < t then g t else c) =
      fun t : ℝ ↦ if t ∈ Ioi (0 : ℝ) then g (Real.exp (Real.log t)) else c := by
    ext t
    by_cases ht : t ∈ Ioi (0 : ℝ)
    · have ht' : 0 < t := ht
      rw [ite_eq_left ht', ite_eq_left ht, Real.exp_log ht']
    · have ht' : ¬ 0 < t := ht
      rw [ite_eq_right ht', ite_eq_right ht]
  rw [heq]
  exact Measurable.ite measurableSet_Ioi
    (hc_exp.measurable.comp Real.measurable_log) measurable_const

/-- Long-time asymptotic behavior of the non-local telegraph variance:
$\mathrm{Var}[X(t)] \sim \frac{2\nu}{\eta \Gamma(1 + \varrho_2)} \widehat{\ell}(t^{-1})$ as
$t \to \infty$ when $t \mapsto \widehat{\ell}(t^{-1})$ is regularly varying of index
$\varrho_2 > -1$ and $\ell \notin L^1(0, \infty)$. -/
theorem IsPCKernelPair.telegraphVariance_asymp_atTop {k ℓ : ℝ → ℝ} (h : IsPCKernelPair k ℓ)
    {η ν ϱ₂ : ℝ} (hη : 0 < η) (hν : 0 < ν) (hϱ₂ : -1 < ϱ₂)
    (hlap : IsRegularlyVarying (fun t ↦ realLaplaceTransform ℓ t⁻¹) ϱ₂)
    (hnot : ¬ IntegrableOn ℓ (Ioi 0) volume) :
    telegraphVariance η ν ℓ ~[atTop]
      fun t ↦ (2 * ν / (η * Real.Gamma (1 + ϱ₂))) * realLaplaceTransform ℓ t⁻¹ := by
  let β : ℝ := 1 + ϱ₂
  have hβ : 0 < β := by dsimp only [β]; linarith
  let L₂ : ℝ → ℝ := fun t ↦ (2 * ν / η) * (t ^ (-ϱ₂) * realLaplaceTransform ℓ t⁻¹)
  have hL₂ : IsSlowlyVarying L₂ :=
    (isRegularlyVarying_iff_isSlowlyVarying_rpow_neg_mul.mp hlap).const_mul (by positivity)
  have hℓ_top : Tendsto (realLaplaceTransform ℓ) (𝓝[>] 0) atTop := by
    have hinv := (h.not_integrableOn_right_iff_tendsto_laplace_inv_atTop.mp hnot).comp
      tendsto_inv_nhdsGT_zero
    exact hinv.congr fun s ↦ by dsimp only [Function.comp_apply]; rw [inv_inv]
  have hlap_asymp : (fun s : ℝ ↦ realLaplaceTransform (telegraphVariance η ν ℓ) s) ~[𝓝[>] (0 : ℝ)]
      fun s ↦ s ^ (-β) * L₂ s⁻¹ := by
    have hfrac : Tendsto (fun x : ℝ ↦ (1 + x⁻¹)⁻¹) atTop (𝓝 1) := by
      have ht := (tendsto_const_nhds.add tendsto_inv_atTop_zero :
        Tendsto (fun x : ℝ ↦ 1 + x⁻¹) atTop (𝓝 (1 + 0)))
      rw [add_zero] at ht
      simpa only [inv_one] using ht.inv₀ one_ne_zero
    have hratio : Tendsto
        (fun s : ℝ ↦ (η * realLaplaceTransform ℓ s) / (1 + η * realLaplaceTransform ℓ s))
        (𝓝[>] 0) (𝓝 1) := by
      refine (hfrac.comp (hℓ_top.const_mul_atTop hη)).congr' ?_
      filter_upwards [eventually_mem_nhdsWithin] with s (hs : 0 < s)
      have hℓ_pos := h.realLaplaceTransform_right_pos hs
      have hx_ne : η * realLaplaceTransform ℓ s ≠ 0 := (mul_pos hη hℓ_pos).ne'
      have hden : 1 + η * realLaplaceTransform ℓ s ≠ 0 := by positivity
      dsimp only [Function.comp_apply]
      field_simp [hx_ne, hden]; ring
    refine isEquivalent_of_tendsto_one (hratio.congr' ?_)
    filter_upwards [eventually_mem_nhdsWithin] with s (hs : 0 < s)
    have hℓ_ne := (h.realLaplaceTransform_right_pos hs).ne'
    have hs_ne := hs.ne'
    have hpow : s ^ (-β) * (s⁻¹) ^ (-ϱ₂) = s⁻¹ := by
      dsimp only [β]
      rw [Real.inv_rpow hs.le, ← Real.rpow_neg hs.le, neg_neg, ← Real.rpow_add hs,
        show -(1 + ϱ₂) + ϱ₂ = -1 by ring, Real.rpow_neg_one]
    rw [Pi.div_apply, h.realLaplaceTransform_telegraphVariance hη hν.le hs]
    dsimp only [L₂]
    rw [inv_inv,
      show s ^ (-β) * ((2 * ν / η) * ((s⁻¹) ^ (-ϱ₂) * realLaplaceTransform ℓ s)) =
          (2 * ν / (η * s)) * realLaplaceTransform ℓ s by
        calc s ^ (-β) * ((2 * ν / η) * ((s⁻¹) ^ (-ϱ₂) * realLaplaceTransform ℓ s))
            = (2 * ν / η) * (s ^ (-β) * (s⁻¹) ^ (-ϱ₂)) * realLaplaceTransform ℓ s := by ring
          _ = (2 * ν / (η * s)) * realLaplaceTransform ℓ s := by rw [hpow]; ring]
    have hden1 : 1 + η * realLaplaceTransform ℓ s ≠ 0 :=
      (add_pos_of_pos_of_nonneg zero_lt_one
        (mul_nonneg hη.le (h.realLaplaceTransform_right_pos hs).le)).ne'
    field_simp [hs_ne, hℓ_ne, hν.ne', hη.ne', hden1]
  have hkf := (karamata_feller_telegraph_nhdsGT_zero_iff hβ hL₂
    (Or.inl (h.monotoneOn_Ioi_telegraphVariance hη hν.le))
    (fun s hs ↦ h.integrableOn_exp_mul_telegraphVariance hη hν.le hs)).mp hlap_asymp
  refine hkf.trans (EventuallyEq.isEquivalent ?_)
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with t (ht : 0 < t)
  dsimp only [β, L₂]
  have htpow : t ^ (1 + ϱ₂ - 1) * t ^ (-ϱ₂) = 1 := by
    rw [show (1 + ϱ₂ - 1 : ℝ) = ϱ₂ by ring, ← Real.rpow_add ht, add_neg_cancel, Real.rpow_zero]
  calc (t ^ (1 + ϱ₂ - 1) / Real.Gamma (1 + ϱ₂)) *
        ((2 * ν / η) * (t ^ (-ϱ₂) * realLaplaceTransform ℓ t⁻¹))
      = (2 * ν / (η * Real.Gamma (1 + ϱ₂))) * (t ^ (1 + ϱ₂ - 1) * t ^ (-ϱ₂)) *
          realLaplaceTransform ℓ t⁻¹ := by ring
    _ = (2 * ν / (η * Real.Gamma (1 + ϱ₂))) * realLaplaceTransform ℓ t⁻¹ := by
        rw [htpow, mul_one]

/-- Long-time asymptotic behavior of the non-local telegraph variance in the positive-index case
$\varrho_2 > 0$, where $\ell \notin L^1(0, \infty)$ holds automatically. -/
theorem IsPCKernelPair.telegraphVariance_asymp_atTop_of_pos_index {k ℓ : ℝ → ℝ}
    (h : IsPCKernelPair k ℓ) {η ν ϱ₂ : ℝ} (hη : 0 < η) (hν : 0 < ν) (hϱ₂ : 0 < ϱ₂)
    (hlap : IsRegularlyVarying (fun t ↦ realLaplaceTransform ℓ t⁻¹) ϱ₂) :
    telegraphVariance η ν ℓ ~[atTop]
      fun t ↦ (2 * ν / (η * Real.Gamma (1 + ϱ₂))) * realLaplaceTransform ℓ t⁻¹ := by
  have hcont_inv : ContinuousOn (fun t : ℝ ↦ realLaplaceTransform ℓ t⁻¹) (Ioi 0) :=
    (continuousOn_realLaplaceTransform_Ioi h).comp
      (continuousOn_id.inv₀ fun _ ht ↦ (mem_Ioi.mp ht).ne') fun _ ht ↦ inv_pos.mpr ht
  let L : ℝ → ℝ := fun t ↦ if 0 < t then t ^ (-ϱ₂) * realLaplaceTransform ℓ t⁻¹ else 1
  have hL_cont : ContinuousOn (fun t : ℝ ↦ t ^ (-ϱ₂) * realLaplaceTransform ℓ t⁻¹) (Ioi 0) :=
    (ContinuousOn.rpow_const continuousOn_id fun _ ht ↦ Or.inl (mem_Ioi.mp ht).ne').mul hcont_inv
  have hL_meas : Measurable L := measurable_ite_pos_of_continuousOn_Ioi 1 hL_cont
  have hL_ev : L =ᶠ[atTop] fun t ↦ t ^ (-ϱ₂) * realLaplaceTransform ℓ t⁻¹ :=
    (eventually_gt_atTop (0 : ℝ)).mono fun _ ht ↦ ite_eq_left ht
  have hL_sv : IsSlowlyVarying L :=
    (isRegularlyVarying_iff_isSlowlyVarying_rpow_neg_mul.mp hlap).congr hL_ev.symm
  have hpow_top : Tendsto (fun t : ℝ ↦ realLaplaceTransform ℓ t⁻¹) atTop atTop := by
    refine (hL_sv.tendsto_rpow_mul_atTop hL_meas hϱ₂).congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with t (ht : 0 < t)
    dsimp only [L]
    rw [ite_eq_left ht, ← mul_assoc, ← Real.rpow_add ht, add_neg_cancel, Real.rpow_zero, one_mul]
  exact h.telegraphVariance_asymp_atTop hη hν (by linarith) hlap
    (h.not_integrableOn_right_iff_tendsto_laplace_inv_atTop.mpr hpow_top)

/-- Sharpness counterexample at index $\varrho_2 = 0$: for any $\eta, \nu > 0$, the $(\mathcal{PC})$
kernel pair $(k, \ell) = (g_{1/2} + 1, r_1(g_{1/2}))$ has $t \mapsto \widehat{\ell}(t^{-1})$
slowly varying ($\varrho_2 = 0$), $\lim_{t \to \infty} \mathrm{Var}[X(t)] = \frac{2\nu}{1 + \eta}$,
and does not satisfy the $\ell \notin L^1(0, \infty)$ asymptotic formula with constant
$\frac{2\nu}{\eta \Gamma(1)}$. -/
theorem exists_pcKernelPair_regularlyVarying_zero_not_tendsto_telegraphVariance
    {η ν : ℝ} (hη : 0 < η) (hν : 0 < ν) :
    ∃ k ℓ : ℝ → ℝ,
      IsPCKernelPair k ℓ ∧
        IsRegularlyVarying (fun t ↦ realLaplaceTransform ℓ t⁻¹) 0 ∧
        Tendsto (telegraphVariance η ν ℓ) atTop (𝓝 (2 * ν / (1 + η))) ∧
        ¬ (telegraphVariance η ν ℓ ~[atTop]
          fun t ↦ (2 * ν / (η * Real.Gamma (1 + 0))) * realLaplaceTransform ℓ t⁻¹) := by
  let k : ℝ → ℝ := fun t ↦ rlKernel (1 / 2) t + 1
  let ℓ : ℝ → ℝ := scalarResolvent 1 (rlKernel (1 / 2))
  have h_half : IsPCKernelPair (rlKernel (1 / 2)) (rlKernel (1 / 2)) := by
    have hpc := isPCKernelPair_rlKernel (by norm_num : (0 : ℝ) < 1 / 2)
      (by norm_num : (1 / 2 : ℝ) < 1)
    rwa [show (1 - 1 / 2 : ℝ) = 1 / 2 by norm_num] at hpc
  have hkℓ : IsPCKernelPair k ℓ := h_half.add_const_scalarResolvent zero_le_one
  have hℓ_formula : ∀ t > (0 : ℝ),
      realLaplaceTransform ℓ t⁻¹ = (1 + t ^ (-(1 / 2 : ℝ)))⁻¹ := fun t ht ↦ by
    have hs : 0 < t⁻¹ := inv_pos.mpr ht
    rw [show ℓ = scalarResolvent 1 (rlKernel (1 / 2)) from rfl,
      h_half.realLaplaceTransform_scalarResolvent zero_le_one hs,
      realLaplaceTransform_rlKernel (by norm_num : (0 : ℝ) < 1 / 2) hs, one_mul,
      Real.inv_rpow ht.le, ← Real.rpow_neg ht.le, neg_neg]
    have hneg_pow : t ^ (1 / 2 : ℝ) * t ^ (-(1 / 2 : ℝ)) = 1 := by
      rw [← Real.rpow_add ht, add_neg_cancel, Real.rpow_zero]
    have hden1 : 1 + t ^ (1 / 2 : ℝ) ≠ 0 := by positivity
    refine eq_inv_of_mul_eq_one_left ?_
    calc (t ^ (1 / 2 : ℝ) / (1 + t ^ (1 / 2 : ℝ))) * (1 + t ^ (-(1 / 2 : ℝ)))
        = (t ^ (1 / 2 : ℝ) + t ^ (1 / 2 : ℝ) * t ^ (-(1 / 2 : ℝ))) /
            (1 + t ^ (1 / 2 : ℝ)) := by ring
      _ = (t ^ (1 / 2 : ℝ) + 1) / (1 + t ^ (1 / 2 : ℝ)) := by rw [hneg_pow]
      _ = 1 := by rw [add_comm (t ^ (1 / 2 : ℝ)) 1, div_self hden1]
  have hℓ_lim1 : Tendsto (fun t : ℝ ↦ realLaplaceTransform ℓ t⁻¹) atTop (𝓝 1) := by
    have ht0 : Tendsto (fun t : ℝ ↦ (1 + t ^ (-(1 / 2 : ℝ)))⁻¹) atTop (𝓝 ((1 + 0)⁻¹)) :=
      (tendsto_const_nhds.add
        (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 2))).inv₀ (by norm_num)
    rw [add_zero, inv_one] at ht0
    exact ht0.congr' ((eventually_gt_atTop (0 : ℝ)).mono fun t ht ↦ (hℓ_formula t ht).symm)
  have hℓ_rv : IsRegularlyVarying (fun t ↦ realLaplaceTransform ℓ t⁻¹) 0 :=
    isRegularlyVarying_zero_iff.mpr (IsSlowlyVarying.of_tendsto_nhds zero_lt_one hℓ_lim1)
  have hℓ_nhds1 : Tendsto (realLaplaceTransform ℓ) (𝓝[>] 0) (𝓝 1) :=
    (hℓ_lim1.comp tendsto_inv_nhdsGT_zero).congr fun s ↦ by
      dsimp only [Function.comp_apply]; rw [inv_inv]
  let L₂ : ℝ → ℝ := fun _ ↦ 2 * ν / (1 + η)
  have hL₂ : IsSlowlyVarying L₂ := isSlowlyVarying_const (by positivity)
  have hlap_asymp : (fun s : ℝ ↦ realLaplaceTransform (telegraphVariance η ν ℓ) s) ~[𝓝[>] (0 : ℝ)]
      fun s ↦ s ^ (-(1 : ℝ)) * L₂ s⁻¹ := by
    have hlim_ratio : Tendsto (fun s : ℝ ↦
        (1 + η) * (realLaplaceTransform ℓ s ^ 2 / (1 + η * realLaplaceTransform ℓ s)))
        (𝓝[>] 0) (𝓝 ((1 + η) * (1 ^ 2 / (1 + η * 1)))) :=
      ((hℓ_nhds1.pow 2).div (tendsto_const_nhds.add (hℓ_nhds1.const_mul η))
        (by linarith)).const_mul (1 + η)
    have hval1 : (1 + η) * (1 ^ 2 / (1 + η * 1)) = 1 := by
      have hden : 1 + η ≠ 0 := by positivity
      field_simp [hden]
    rw [hval1] at hlim_ratio
    refine isEquivalent_of_tendsto_one (hlim_ratio.congr' ?_)
    filter_upwards [eventually_mem_nhdsWithin] with s (hs : 0 < s)
    rw [Pi.div_apply, hkℓ.realLaplaceTransform_telegraphVariance hη hν.le hs]
    dsimp only [L₂]
    have hden1 : 1 + η * realLaplaceTransform ℓ s ≠ 0 :=
      (add_pos_of_pos_of_nonneg zero_lt_one
        (mul_nonneg hη.le (hkℓ.realLaplaceTransform_right_pos hs).le)).ne'
    have hden2 : 1 + η ≠ 0 := by positivity
    rw [Real.rpow_neg_one]
    field_simp [hs.ne', hν.ne', hden1, hden2]
  have hkf := (karamata_feller_telegraph_nhdsGT_zero_iff zero_lt_one hL₂
    (Or.inl (hkℓ.monotoneOn_Ioi_telegraphVariance hη hν.le))
    (fun s hs ↦ hkℓ.integrableOn_exp_mul_telegraphVariance hη hν.le hs)).mp hlap_asymp
  have hV_lim : Tendsto (telegraphVariance η ν ℓ) atTop (𝓝 (2 * ν / (1 + η))) := by
    have hV_eq : telegraphVariance η ν ℓ ~[atTop] fun _ ↦ 2 * ν / (1 + η) :=
      hkf.trans (EventuallyEq.isEquivalent (Eventually.of_forall fun _ ↦ by
        simp [L₂, Real.Gamma_one]))
    exact (isEquivalent_const_iff_tendsto (by positivity : 2 * ν / (1 + η) ≠ 0)).mp hV_eq
  have hnot_asymp : ¬ (telegraphVariance η ν ℓ ~[atTop]
      fun t ↦ (2 * ν / (η * Real.Gamma (1 + 0))) * realLaplaceTransform ℓ t⁻¹) := by
    intro hasymp
    have hg_lim : Tendsto
        (fun t ↦ (2 * ν / (η * Real.Gamma (1 + 0))) * realLaplaceTransform ℓ t⁻¹)
        atTop (𝓝 (2 * ν / η)) := by
      have ht := hℓ_lim1.const_mul (2 * ν / η)
      rw [mul_one] at ht
      simpa only [add_zero, Real.Gamma_one, mul_one] using ht
    have hdiv_lim : Tendsto (fun t ↦ telegraphVariance η ν ℓ t /
        ((2 * ν / (η * Real.Gamma (1 + 0))) * realLaplaceTransform ℓ t⁻¹)) atTop (𝓝 1) := by
      refine (isEquivalent_iff_tendsto_one ?_).mp hasymp
      filter_upwards [hℓ_rv.eventually_ne_zero] with t ht
      have hG : Real.Gamma (1 + 0) = 1 := by simp
      rw [hG]
      positivity
    have hV_lim2 : Tendsto (telegraphVariance η ν ℓ) atTop (𝓝 (2 * ν / η)) := by
      have hmul := hdiv_lim.mul hg_lim
      rw [one_mul] at hmul
      refine hmul.congr' ?_
      filter_upwards [hℓ_rv.eventually_ne_zero] with t ht
      have hden : (2 * ν / (η * Real.Gamma (1 + 0))) * realLaplaceTransform ℓ t⁻¹ ≠ 0 := by
        have hG : Real.Gamma (1 + 0) = 1 := by simp
        rw [hG]
        positivity
      exact div_mul_cancel₀ _ hden
    have heq_lim : 2 * ν / (1 + η) = 2 * ν / η := tendsto_nhds_unique hV_lim hV_lim2
    have hden1 : 1 + η ≠ 0 := by positivity
    field_simp [hη.ne', hden1] at heq_lim
    linarith
  exact ⟨k, ℓ, hkℓ, hℓ_rv, hV_lim, hnot_asymp⟩

end Papers.arxiv_2101_07323

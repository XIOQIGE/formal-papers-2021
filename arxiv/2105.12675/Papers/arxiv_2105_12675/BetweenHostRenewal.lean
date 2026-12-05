module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Beryl Musundi, "An Immuno-epidemiological Model Linking Between-host and Within-host Dynamics of
Cholera", arXiv:2105.12675 (2021-05-26), https://arxiv.org/abs/2105.12675. Original paper
copyright (c) 2021 Beryl Musundi, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 /
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original author is implied.
See README.md. -/

public import Papers.arxiv_2105_12675.BetweenHostEndemic

import PaperLib.MeasureTheory.Integral.MovingBoundaryLeibniz
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Age-Bounded Bacterial Density and Volterra Renewal Reduction

This module formalizes the age-bounded environmental bacterial density and Volterra renewal
equation reduction from Section 3.5 (`\label{sec:3}`, system `\label{3.14}`) of Beryl Musundi's
immuno-epidemiological cholera paper (`arXiv:2105.12675v1`):

1. **Age-bounded bacterial density**: `Cholera.bacteriaAgeDensity` solves
   $(\partial_t + \partial_a) B(t, a) = -\sigma B(t, a)$ with
   $B(t, 0) = \int_0^{\omega_0} \xi(\omega) P(\omega) I(t, \omega)\,\mathrm{d}\omega$, verifying
   $B(t, a) = e^{-\sigma a} \int_0^{\omega_0} \xi(\omega) P(\omega)
     I(t - a, \omega)\,\mathrm{d}\omega$ for $a \le t$.
2. **Volterra infectivity kernels and effective reproduction number**:
   `Cholera.renewalKernelDirect`, `Cholera.renewalKernelEnv`, and `Cholera.renewalKernel` define
   the direct, environmental, and total infectivity kernels on $[0, G(\omega_0) + \bar{a}]$, and
   `Cholera.renewalReproductionNumber` satisfies the exact threshold formula converging to
   `Cholera.reproductionNumber` as $\bar{a} \to \infty$.
3. **Volterra renewal equation reduction**: `Cholera.forceOfInfection_eq_renewal_integral` proves
   that for $t > G(\omega_0) + \bar{a}$, the force of infection satisfies
   $F(t) = \int_0^{G(\omega_0) + \bar{a}} A_{\bar{a}}(\tau) S(t - \tau)
     F(t - \tau)\,\mathrm{d}\tau$.

## Main declarations

- `Cholera.bacteriaAgeDensity`, `Cholera.bacteriaAgeDensity_of_lt`,
  `Cholera.bacteriaAgeDensity_of_le`, `Cholera.bacteriaAgeDensity_zero_age`,
  `Cholera.bacteriaAgeDensity_nonneg`
- `Cholera.renewalKernelDirect`, `Cholera.renewalKernelDirect_nonneg`,
  `Cholera.renewalKernelDirect_eq_zero_of_notMem`, `Cholera.integral_renewalKernelDirect`,
  `Cholera.continuousOn_renewalKernelDirect`
- `Cholera.renewalKernelEnv`, `Cholera.renewalKernelEnv_nonneg`,
  `Cholera.renewalKernelEnv_eq_zero_of_notMem`, `Cholera.integral_renewalKernelEnv`,
  `Cholera.continuousOn_renewalKernelEnv`
- `Cholera.renewalKernel`, `Cholera.renewalKernel_nonneg`,
  `Cholera.renewalKernel_eq_zero_of_notMem`
- `Cholera.renewalReproductionNumber`, `Cholera.renewalReproductionNumber_eq`,
  `Cholera.tendsto_renewalReproductionNumber_atTop`,
  `Cholera.exists_pos_one_lt_renewalReproductionNumber`
- `Cholera.forceOfInfection_eq_renewal_integral`

## Source correspondence

- Source paper: Beryl Musundi, *An Immuno-epidemiological Model Linking Between-host and
  Within-host Dynamics of Cholera*, `arXiv:2105.12675v1`, Section 3.5.
- Age-bounded bacterial system `\label{3.14}` and Volterra renewal reduction:
  `Cholera.bacteriaAgeDensity`, `Cholera.renewalKernelDirect`, `Cholera.renewalKernelEnv`,
  `Cholera.renewalKernel`, `Cholera.renewalReproductionNumber`,
  `Cholera.forceOfInfection_eq_renewal_integral`.

## Formalization Notes

- In `arXiv:2105.12675v1` (`template.tex`, lines 567--595), the derivation of the Volterra renewal
  kernel contains four typographical and algebraic slips:
  1. Line 567 omits the factor $1 / g(\omega')$ inside the survival exponent
     $\exp\bigl(-\int_0^{G^{-1}(\theta - a)}
       \frac{\mu_2(\omega')}{g(\omega')}\,\mathrm{d}\omega'\bigr)$
     when changing variables $\theta = a + G(\omega)$ from line 563.
  2. Line 571 writes $S(t - \omega) F(t - \omega)
       e^{-\int_0^\omega \mu_2(\omega')\,\mathrm{d}\omega'}$
     in the direct transmission integral instead of $S(t - G(\omega)) F(t - G(\omega)) \pi(\omega)$
     with transit-age delay $\tau = G(\omega)$ (`Cholera.renewalKernelDirect`).
  3. Lines 578--579 include a stray factor $S(t - \theta) F(t - \theta)$ and differential
     $\mathrm{d}\theta$ instead of $\mathrm{d}a$ inside the environmental kernel
     $K_e(\theta)$, and omit the upper cap $\min(\bar{a}, \theta)$ on the bacterial age $a$
     (`Cholera.renewalKernelEnv`).
  4. Lines 585--595 write the upper integration limit of the combined renewal equation as
     $\omega_0$ instead of $G(\omega_0) + \bar{a}$ and define $A$ piecewise with overlapping cases
     instead of the additive sum $A(\tau) = K_h(\tau) + K_e(\tau)$ (`Cholera.renewalKernel`).
     Moreover, truncating bacterial age at $\bar{a} < \infty$ lowers the threshold to
     $\mathcal{R}_0(\bar{a}) = \mathcal{R}_{0,h} + (1 - e^{-\sigma \bar{a}})\mathcal{R}_{0,e}$
     (`Cholera.renewalReproductionNumber_eq`), which exceeds $1$ for all sufficiently large
     $\bar{a}$ whenever $\mathcal{R}_0 > 1$
     (`Cholera.exists_pos_one_lt_renewalReproductionNumber`).
-/

@[expose] public section

open Filter Function intervalIntegral MeasureTheory Metric Real Set Topology
open scoped ENNReal Topology

namespace Papers.arxiv_2105_12675.Cholera

noncomputable section

private lemma continuousOn_shift_sub {H : ℝ → ℝ} {s t : Set ℝ} (c : ℝ)
    (hH : ContinuousOn H t) (hmap : ∀ x ∈ s, c - x ∈ t) :
    ContinuousOn (fun x ↦ H (c - x)) s :=
  hH.comp (Continuous.continuousOn (by fun_prop : Continuous fun x : ℝ ↦ c - x)) hmap

/-! ## 1. Age-Bounded Bacterial Density and Renewal Kernels -/

/-- Characteristic solution $B(t, a)$ of $(\partial_t + \partial_a) B(t, a) = -\sigma B(t, a)$
with $B(0, a) = B_0(a)$ and
$B(t, 0) = \int_0^{\omega_0} \xi(\omega) P(\omega) I(t, \omega)\,\mathrm{d}\omega$. -/
def bacteriaAgeDensity (q : BetweenHostParams) (B₀ : ℝ → ℝ) (I : ℝ → ℝ → ℝ) (t a : ℝ) : ℝ :=
  if t < a then B₀ (a - t) * Real.exp (-q.σ * t)
  else Real.exp (-q.σ * a) * ∫ ω in (0 : ℝ)..q.ω₀, q.ξ ω * q.P ω * I (t - a) ω

/-- Evaluation of `bacteriaAgeDensity` on the initial-cohort region `t < a`. -/
theorem bacteriaAgeDensity_of_lt {q : BetweenHostParams} {B₀ : ℝ → ℝ} {I : ℝ → ℝ → ℝ}
    {t a : ℝ} (hlt : t < a) :
    bacteriaAgeDensity q B₀ I t a = B₀ (a - t) * Real.exp (-q.σ * t) := by
  simp only [bacteriaAgeDensity, hlt, ite_true]

/-- Evaluation of `bacteriaAgeDensity` on the newly-shed cohort region `a ≤ t`. -/
theorem bacteriaAgeDensity_of_le {q : BetweenHostParams} {B₀ : ℝ → ℝ} {I : ℝ → ℝ → ℝ}
    {t a : ℝ} (hle : a ≤ t) :
    bacteriaAgeDensity q B₀ I t a =
      Real.exp (-q.σ * a) * ∫ ω in (0 : ℝ)..q.ω₀, q.ξ ω * q.P ω * I (t - a) ω := by
  simp only [bacteriaAgeDensity, not_lt.mpr hle, ite_false]

/-- Boundary shedding identity `B(t, 0) = ∫₀^{ω₀} ξ(ω) P(ω) I(t, ω) dω` for `0 ≤ t`. -/
theorem bacteriaAgeDensity_zero_age {q : BetweenHostParams} {B₀ : ℝ → ℝ} {I : ℝ → ℝ → ℝ}
    {t : ℝ} (ht : 0 ≤ t) :
    bacteriaAgeDensity q B₀ I t 0 = ∫ ω in (0 : ℝ)..q.ω₀, q.ξ ω * q.P ω * I t ω := by
  rw [bacteriaAgeDensity_of_le ht]; simp only [mul_zero, Real.exp_zero, one_mul, sub_zero]

/-- Nonnegativity of `bacteriaAgeDensity` for `0 ≤ t` and `0 ≤ a ≤ aBar`. -/
theorem bacteriaAgeDensity_nonneg {q : BetweenHostParams} (hq : q.IsAdmissible)
    {B₀ : ℝ → ℝ} {I : ℝ → ℝ → ℝ} {aBar t a : ℝ}
    (hB₀ : ∀ x ∈ Icc 0 aBar, 0 ≤ B₀ x) (hI : ∀ s ∈ Ici 0, ∀ ω ∈ Icc 0 q.ω₀, 0 ≤ I s ω)
    (ht : 0 ≤ t) (ha : a ∈ Icc 0 aBar) : 0 ≤ bacteriaAgeDensity q B₀ I t a := by
  by_cases hlt : t < a
  · rw [bacteriaAgeDensity_of_lt hlt]
    exact mul_nonneg (hB₀ _ ⟨sub_nonneg.mpr hlt.le, (sub_le_self _ ht).trans ha.2⟩)
      (Real.exp_pos _).le
  · rw [bacteriaAgeDensity_of_le (le_of_not_gt hlt)]
    exact mul_nonneg (Real.exp_pos _).le (intervalIntegral.integral_nonneg hq.ω₀_pos.le fun ω hω ↦
      mul_nonneg (mul_nonneg (hq.ξ_nonneg hω) (hq.P_nonneg hω))
        (hI _ (sub_nonneg.mpr (le_of_not_gt hlt)) ω hω))

/-- Direct human-to-human infectivity kernel $K_h(\tau)$ supported on $[0, G(\omega_0)]$. -/
def renewalKernelDirect (q : BetweenHostParams) (τ : ℝ) : ℝ :=
  if τ ∈ Icc 0 (maxTransitAge q) then
    q.βh * q.P (charAgeInv q τ) * survivalKernel q (charAgeInv q τ) * q.g (charAgeInv q τ)
  else 0

/-- Nonnegativity of `renewalKernelDirect`. -/
theorem renewalKernelDirect_nonneg {q : BetweenHostParams} (hq : q.IsAdmissible) (τ : ℝ) :
    0 ≤ renewalKernelDirect q τ := by
  dsimp only [renewalKernelDirect]; split_ifs with hτ
  · have hω := charAgeInv_mem_Icc hq hτ
    exact mul_nonneg (mul_nonneg (mul_nonneg hq.βh_nonneg (hq.P_nonneg hω))
      (survivalKernel_pos hq hω).le) (hq.g_pos hω).le
  · exact le_rfl

/-- Vanishing of `renewalKernelDirect` outside `[0, maxTransitAge q]`. -/
theorem renewalKernelDirect_eq_zero_of_notMem {q : BetweenHostParams} {τ : ℝ}
    (hτ : τ ∉ Icc 0 (maxTransitAge q)) : renewalKernelDirect q τ = 0 := by
  simp only [renewalKernelDirect, hτ, ite_false]

/-- Total mass of `renewalKernelDirect` over `[0, maxTransitAge q]`. -/
theorem integral_renewalKernelDirect {q : BetweenHostParams} (hq : q.IsAdmissible) :
    ∫ τ in (0 : ℝ)..(maxTransitAge q), renewalKernelDirect q τ =
      q.βh * ∫ ω in (0 : ℝ)..q.ω₀, q.P ω * survivalKernel q ω := by
  let f : ℝ → ℝ := fun ω ↦ q.βh * q.P ω * survivalKernel q ω
  have hcongr : EqOn (renewalKernelDirect q)
      (fun τ ↦ f (charAgeInv q τ) * q.g (charAgeInv q τ))
      (uIcc 0 (maxTransitAge q)) := fun τ hτ ↦ by
    rw [uIcc_of_le (maxTransitAge_pos hq).le] at hτ
    simp only [renewalKernelDirect, hτ, ite_true, f]
  rw [intervalIntegral.integral_congr hcongr,
    intervalIntegral_comp_charAgeInv (h := f) hq
      ((continuousOn_const.mul hq.P_cont).mul (continuousOn_survivalKernel hq)),
    intervalIntegral.integral_congr (fun _ _ ↦ by dsimp only [f]; ring :
      EqOn f (fun ω ↦ q.βh * (q.P ω * survivalKernel q ω)) (uIcc 0 q.ω₀)),
    intervalIntegral.integral_const_mul]

/-- Environmental bacterial infectivity kernel $K_e(\tau)$ supported on
$[0, G(\omega_0) + \bar{a}]$. -/
def renewalKernelEnv (q : BetweenHostParams) (aBar τ : ℝ) : ℝ :=
  if τ ∈ Icc 0 (maxTransitAge q + aBar) then
    ∫ a in (max 0 (τ - maxTransitAge q))..(min aBar τ),
      q.βe * Real.exp (-q.σ * a) *
        (q.ξ (charAgeInv q (τ - a)) * q.P (charAgeInv q (τ - a)) *
          survivalKernel q (charAgeInv q (τ - a)) * q.g (charAgeInv q (τ - a)))
  else 0

/-- Nonnegativity of `renewalKernelEnv` for `0 ≤ aBar`. -/
theorem renewalKernelEnv_nonneg {q : BetweenHostParams} (hq : q.IsAdmissible)
    {aBar : ℝ} (ha : 0 ≤ aBar) (τ : ℝ) : 0 ≤ renewalKernelEnv q aBar τ := by
  dsimp only [renewalKernelEnv]; split_ifs with hτ
  · have hle : max 0 (τ - maxTransitAge q) ≤ min aBar τ :=
      max_le (le_min ha hτ.1) (le_min (sub_le_iff_le_add'.mpr hτ.2)
        (sub_le_self τ (maxTransitAge_pos hq).le))
    refine intervalIntegral.integral_nonneg hle fun a ha_mem ↦ ?_
    have hω := charAgeInv_mem_Icc hq
      ⟨sub_nonneg.mpr (ha_mem.2.trans (min_le_right aBar τ)),
       sub_le_comm.mp ((le_max_right 0 (τ - maxTransitAge q)).trans ha_mem.1)⟩
    exact mul_nonneg (mul_nonneg hq.βe_nonneg (Real.exp_pos _).le)
      (mul_nonneg (mul_nonneg (mul_nonneg (hq.ξ_nonneg hω) (hq.P_nonneg hω))
        (survivalKernel_pos hq hω).le) (hq.g_pos hω).le)
  · exact le_rfl

/-- Vanishing of `renewalKernelEnv` outside `[0, maxTransitAge q + aBar]`. -/
theorem renewalKernelEnv_eq_zero_of_notMem {q : BetweenHostParams} {aBar τ : ℝ}
    (hτ : τ ∉ Icc 0 (maxTransitAge q + aBar)) : renewalKernelEnv q aBar τ = 0 := by
  simp only [renewalKernelEnv, hτ, ite_false]

/-- Total Volterra renewal infectivity kernel $A_{\bar{a}}(\tau) = K_h(\tau) + K_e(\tau)$. -/
def renewalKernel (q : BetweenHostParams) (aBar τ : ℝ) : ℝ :=
  renewalKernelDirect q τ + renewalKernelEnv q aBar τ

@[simp]
theorem renewalKernel_apply (q : BetweenHostParams) (aBar τ : ℝ) :
    renewalKernel q aBar τ = renewalKernelDirect q τ + renewalKernelEnv q aBar τ := rfl

/-- Nonnegativity of `renewalKernel` for `0 ≤ aBar`. -/
theorem renewalKernel_nonneg {q : BetweenHostParams} (hq : q.IsAdmissible)
    {aBar : ℝ} (ha : 0 ≤ aBar) (τ : ℝ) : 0 ≤ renewalKernel q aBar τ :=
  add_nonneg (renewalKernelDirect_nonneg hq τ) (renewalKernelEnv_nonneg hq ha τ)

/-- Compact support of `renewalKernel` outside `[0, maxTransitAge q + aBar]`. -/
theorem renewalKernel_eq_zero_of_notMem {q : BetweenHostParams} {aBar τ : ℝ}
    (ha : 0 ≤ aBar) (hτ : τ ∉ Icc 0 (maxTransitAge q + aBar)) :
    renewalKernel q aBar τ = 0 := by
  have hdir : τ ∉ Icc 0 (maxTransitAge q) := fun hm ↦ hτ ⟨hm.1, by linarith [hm.2]⟩
  dsimp only [renewalKernel]
  rw [renewalKernelDirect_eq_zero_of_notMem hdir, renewalKernelEnv_eq_zero_of_notMem hτ, add_zero]

private def envTransitDensityExt (q : BetweenHostParams) (u : ℝ) : ℝ :=
  let v := max 0 (min (maxTransitAge q) u)
  q.ξ (charAgeInv q v) * q.P (charAgeInv q v) * survivalKernel q (charAgeInv q v) *
    q.g (charAgeInv q v)

private lemma continuous_envTransitDensityExt {q : BetweenHostParams} (hq : q.IsAdmissible) :
    Continuous (envTransitDensityExt q) := by
  have hclamp : Continuous (fun u : ℝ ↦ max 0 (min (maxTransitAge q) u)) := by fun_prop
  have hmaps : ∀ u : ℝ, max 0 (min (maxTransitAge q) u) ∈ Icc 0 (maxTransitAge q) := fun u ↦
    ⟨le_max_left 0 _, max_le (maxTransitAge_pos hq).le (min_le_left _ _)⟩
  have hinv : Continuous (fun u : ℝ ↦ charAgeInv q (max 0 (min (maxTransitAge q) u))) :=
    (continuousOn_charAgeInv hq).comp_continuous hclamp hmaps
  have hinv_maps : ∀ u : ℝ, charAgeInv q (max 0 (min (maxTransitAge q) u)) ∈ Icc 0 q.ω₀ :=
    fun u ↦ charAgeInv_mem_Icc hq (hmaps u)
  exact (((hq.ξ_cont.comp_continuous hinv hinv_maps).mul
    (hq.P_cont.comp_continuous hinv hinv_maps)).mul
    ((continuousOn_survivalKernel hq).comp_continuous hinv hinv_maps)).mul
    (hq.g_cont.comp_continuous hinv hinv_maps)

private lemma envTransitDensityExt_eq {q : BetweenHostParams} {u : ℝ}
    (hu : u ∈ Icc 0 (maxTransitAge q)) :
    envTransitDensityExt q u =
      q.ξ (charAgeInv q u) * q.P (charAgeInv q u) * survivalKernel q (charAgeInv q u) *
        q.g (charAgeInv q u) := by
  have hcl : max 0 (min (maxTransitAge q) u) = u := by rw [min_eq_right hu.2, max_eq_right hu.1]
  simp only [envTransitDensityExt, hcl]

/-- Continuity of `renewalKernelDirect q` on `[0, maxTransitAge q]`. -/
theorem continuousOn_renewalKernelDirect {q : BetweenHostParams} (hq : q.IsAdmissible) :
    ContinuousOn (renewalKernelDirect q) (Icc 0 (maxTransitAge q)) := by
  have hcont : ContinuousOn
      (fun τ ↦ q.βh * q.P (charAgeInv q τ) * survivalKernel q (charAgeInv q τ) *
        q.g (charAgeInv q τ)) (Icc 0 (maxTransitAge q)) :=
    (((continuousOn_const.mul
      (hq.P_cont.comp (continuousOn_charAgeInv hq) (mapsTo_charAgeInv hq))).mul
      ((continuousOn_survivalKernel hq).comp (continuousOn_charAgeInv hq)
        (mapsTo_charAgeInv hq))).mul
      (hq.g_cont.comp (continuousOn_charAgeInv hq) (mapsTo_charAgeInv hq)))
  exact hcont.congr fun τ hτ ↦ by simp only [renewalKernelDirect, hτ, ite_true]

/-- Continuity of `renewalKernelEnv q aBar` on `[0, maxTransitAge q + aBar]` for `0 ≤ aBar`. -/
theorem continuousOn_renewalKernelEnv {q : BetweenHostParams} (hq : q.IsAdmissible)
    {aBar : ℝ} (ha : 0 ≤ aBar) :
    ContinuousOn (renewalKernelEnv q aBar) (Icc 0 (maxTransitAge q + aBar)) := by
  let B := maxTransitAge q + aBar
  have hG₀ : 0 < maxTransitAge q := maxTransitAge_pos hq
  have hB : 0 ≤ B := by dsimp [B]; linarith
  let F : ℝ → ℝ → ℝ := fun a τ ↦ q.βe * Real.exp (-q.σ * a) * envTransitDensityExt q (τ - a)
  have hF : ContinuousOn (Function.uncurry F) (Icc 0 B ×ˢ Icc 0 B) :=
    ((continuous_const.mul (Real.continuous_exp.comp (continuous_const.mul continuous_fst))).mul
      ((continuous_envTransitDensityExt hq).comp (continuous_snd.sub continuous_fst))).continuousOn
  refine (intervalIntegral.continuousOn_integral_of_continuousOn hF
    (Continuous.continuousOn (by fun_prop : Continuous fun τ : ℝ ↦ max 0 (τ - maxTransitAge q)))
    (Continuous.continuousOn (by fun_prop : Continuous fun τ : ℝ ↦ min aBar τ))
    (fun τ hτ ↦ ⟨le_max_left 0 _, max_le hB (by dsimp [B] at hτ; linarith [hτ.2])⟩)
    (fun τ hτ ↦ ⟨le_min ha hτ.1, (min_le_right aBar τ).trans hτ.2⟩)).congr fun τ hτ ↦ ?_
  simp only [renewalKernelEnv, B, hτ, ite_true]
  refine intervalIntegral.integral_congr (μ := volume) fun a ha_mem ↦ ?_
  have hle : max 0 (τ - maxTransitAge q) ≤ min aBar τ :=
    max_le (le_min ha hτ.1) (le_min (sub_le_iff_le_add'.mpr hτ.2) (sub_le_self τ hG₀.le))
  rw [uIcc_of_le hle] at ha_mem; dsimp only [F]
  rw [envTransitDensityExt_eq ⟨sub_nonneg.mpr (ha_mem.2.trans (min_le_right aBar τ)),
    sub_le_comm.mp ((le_max_right 0 (τ - maxTransitAge q)).trans ha_mem.1)⟩]

private lemma fubini_renewalKernelEnv_conv {q : BetweenHostParams} (hq : q.IsAdmissible)
    {aBar t : ℝ} (ha : 0 < aBar) (ht : maxTransitAge q + aBar < t)
    {H : ℝ → ℝ} (hH : ContinuousOn H (Ici 0)) :
    (∫ a in (0 : ℝ)..aBar, q.βe * Real.exp (-q.σ * a) *
      (∫ θ in (0 : ℝ)..(maxTransitAge q), envTransitDensityExt q θ * H (t - a - θ))) =
      ∫ τ in (0 : ℝ)..(maxTransitAge q + aBar), renewalKernelEnv q aBar τ * H (t - τ) := by
  let B := maxTransitAge q + aBar
  have hG₀ : 0 < maxTransitAge q := maxTransitAge_pos hq
  have hB : 0 < B := add_pos hG₀ ha
  let Hglob : ℝ → ℝ := fun τ ↦ H (max 0 (t - τ))
  have hHglob_cont : Continuous Hglob :=
    hH.comp_continuous (continuous_const.max (continuous_const.sub continuous_id))
      fun _ ↦ le_max_left 0 _
  have hHglob_eq : ∀ τ ≤ t, Hglob τ = H (t - τ) := fun τ hτ ↦ by
    dsimp only [Hglob]; rw [max_eq_right (sub_nonneg.mpr hτ)]
  let G : ℝ → ℝ → ℝ := fun a τ ↦
    q.βe * Real.exp (-q.σ * a) * envTransitDensityExt q (τ - a) * Hglob τ
  have hG_cont : Continuous (Function.uncurry G) :=
    ((continuous_const.mul (Real.continuous_exp.comp
      (continuous_const.mul continuous_fst))).mul
      ((continuous_envTransitDensityExt hq).comp (continuous_snd.sub continuous_fst))).mul
      (hHglob_cont.comp continuous_snd)
  let S : Set (ℝ × ℝ) := {p : ℝ × ℝ | p.1 < p.2 ∧ p.2 ≤ p.1 + maxTransitAge q}
  have hS_meas : MeasurableSet S :=
    (measurableSet_lt measurable_fst measurable_snd).inter
      (measurableSet_le measurable_snd (measurable_fst.add measurable_const))
  let Φ : ℝ → ℝ → ℝ := fun a τ ↦ S.indicator (Function.uncurry G) (a, τ)
  let μA : Measure ℝ := volume.restrict (Ioc 0 aBar)
  let μB : Measure ℝ := volume.restrict (Ioc 0 B)
  have : IsFiniteMeasure μA := ⟨by simp [μA]⟩
  have : IsFiniteMeasure μB := ⟨by simp [μB]⟩
  have hΦ_int : Integrable (Function.uncurry Φ) (μA.prod μB) := by
    obtain ⟨p₀, _, hp₀⟩ := (isCompact_Icc.prod isCompact_Icc).exists_isMaxOn
      ⟨(0, 0), ⟨le_rfl, ha.le⟩, ⟨le_rfl, hB.le⟩⟩ (continuous_norm.comp hG_cont).continuousOn
    refine (integrable_const ‖Function.uncurry G p₀‖).mono'
      (hG_cont.measurable.indicator hS_meas).aestronglyMeasurable ?_
    have hae : ∀ᵐ p ∂(μA.prod μB), p ∈ Ioc 0 aBar ×ˢ Ioc 0 B := by
      rw [Measure.prod_restrict]; exact ae_restrict_mem (measurableSet_Ioc.prod measurableSet_Ioc)
    filter_upwards [hae] with p hp
    change ‖S.indicator (Function.uncurry G) p‖ ≤ ‖Function.uncurry G p₀‖
    by_cases hpS : p ∈ S
    · rw [indicator_of_mem hpS]
      exact isMaxOn_iff.mp hp₀ p ⟨Ioc_subset_Icc_self hp.1, Ioc_subset_Icc_self hp.2⟩
    · rw [indicator_of_notMem hpS, norm_zero]; exact norm_nonneg _
  have hleft : (∫ a in (0 : ℝ)..aBar, q.βe * Real.exp (-q.σ * a) *
      (∫ θ in (0 : ℝ)..(maxTransitAge q), envTransitDensityExt q θ * H (t - a - θ))) =
      ∫ a, ∫ τ, Φ a τ ∂μB ∂μA := by
    rw [intervalIntegral.integral_of_le ha.le]
    refine setIntegral_congr_fun measurableSet_Ioc fun a ha_mem ↦ ?_
    have ha_cc : a ∈ Icc 0 aBar := Ioc_subset_Icc_self ha_mem
    have hshift : (∫ θ in (0 : ℝ)..(maxTransitAge q), envTransitDensityExt q θ * H (t - a - θ)) =
        ∫ τ in a..(a + maxTransitAge q), envTransitDensityExt q (τ - a) * Hglob τ := by
      have hcomp := intervalIntegral.integral_comp_add_left
        (fun τ ↦ envTransitDensityExt q (τ - a) * Hglob τ) a (a := 0) (b := maxTransitAge q)
      simp only [add_zero] at hcomp; rw [← hcomp]
      refine intervalIntegral.integral_congr fun θ hθ ↦ ?_
      rw [uIcc_of_le hG₀.le] at hθ
      rw [add_sub_cancel_left, hHglob_eq (a + θ) (by linarith [ha_cc.2, hθ.2])]
      ring_nf
    rw [hshift, ← intervalIntegral.integral_const_mul,
      intervalIntegral.integral_of_le (by linarith)]
    have hsub : Ioc a (a + maxTransitAge q) ⊆ Ioc 0 B := fun τ hτ ↦
      ⟨ha_mem.1.trans hτ.1, hτ.2.trans (by dsimp [B]; linarith [ha_cc.2])⟩
    have hrew_int : (∫ τ in Ioc a (a + maxTransitAge q),
        q.βe * Real.exp (-q.σ * a) * (envTransitDensityExt q (τ - a) * Hglob τ)) =
        ∫ τ in Ioc a (a + maxTransitAge q), Φ a τ ∂μB := by
      change (∫ τ in Ioc a (a + maxTransitAge q),
          q.βe * Real.exp (-q.σ * a) * (envTransitDensityExt q (τ - a) * Hglob τ)) =
        ∫ τ in Ioc a (a + maxTransitAge q), Φ a τ ∂(volume.restrict (Ioc 0 B))
      rw [Measure.restrict_restrict measurableSet_Ioc, inter_eq_left.mpr hsub]
      refine setIntegral_congr_fun measurableSet_Ioc fun τ hτ ↦ ?_
      dsimp only [Φ]
      rw [indicator_of_mem (⟨hτ.1, hτ.2⟩ : (a, τ) ∈ S)]
      dsimp only [Function.uncurry, G]; ring
    rw [hrew_int, ← setIntegral_univ (μ := μB), ← univ_inter (Ioc a (a + maxTransitAge q))]
    change ∫ τ in univ ∩ Ioc a (a + maxTransitAge q), (Φ a) τ ∂μB = ∫ τ in univ, Φ a τ ∂μB
    rw [← setIntegral_indicator measurableSet_Ioc]
    refine setIntegral_congr_fun MeasurableSet.univ fun τ _ ↦ ?_
    dsimp only [Φ]
    by_cases hτ : τ ∈ Ioc a (a + maxTransitAge q)
    · rw [indicator_of_mem hτ]
    · rw [indicator_of_notMem hτ, indicator_of_notMem (fun hp : (a, τ) ∈ S ↦ hτ ⟨hp.1, hp.2⟩)]
  have hright : (∫ τ in (0 : ℝ)..B, renewalKernelEnv q aBar τ * H (t - τ)) =
      ∫ τ, ∫ a, Φ a τ ∂μA ∂μB := by
    rw [intervalIntegral.integral_of_le hB.le]
    refine setIntegral_congr_fun measurableSet_Ioc fun τ hτ_mem ↦ ?_
    have hτ_cc : τ ∈ Icc 0 B := Ioc_subset_Icc_self hτ_mem
    have hle_cap : max 0 (τ - maxTransitAge q) ≤ min aBar τ :=
      max_le (le_min ha.le hτ_cc.1) (le_min (sub_le_iff_le_add'.mpr hτ_cc.2)
        (sub_le_self τ hG₀.le))
    simp only [renewalKernelEnv, B, hτ_cc, ite_true]
    rw [← intervalIntegral.integral_mul_const, intervalIntegral.integral_of_le hle_cap]
    let E : Set ℝ := Ioc 0 aBar ∩ Ico (τ - maxTransitAge q) τ
    have hae_set : Ioc (max 0 (τ - maxTransitAge q)) (min aBar τ) =ᵐ[volume] E := by
      have h2 : Icc (max 0 (τ - maxTransitAge q)) (min aBar τ) =
          Icc 0 aBar ∩ Icc (τ - maxTransitAge q) τ := by
        ext a; simp only [mem_Icc, mem_inter_iff, max_le_iff, le_min_iff]; tauto
      exact Ioc_ae_eq_Icc.trans (h2 ▸ (Ioc_ae_eq_Icc.symm.inter Ico_ae_eq_Icc.symm))
    rw [setIntegral_congr_set hae_set, ← setIntegral_indicator measurableSet_Ico]
    refine setIntegral_congr_fun measurableSet_Ioc fun a ha_mem ↦ ?_
    dsimp only [Φ]
    by_cases ha_ico : a ∈ Ico (τ - maxTransitAge q) τ
    · rw [indicator_of_mem ha_ico,
        indicator_of_mem (⟨ha_ico.2, by linarith [ha_ico.1]⟩ : (a, τ) ∈ S)]
      dsimp only [Function.uncurry, G]
      rw [envTransitDensityExt_eq ⟨sub_nonneg.mpr ha_ico.2.le, by linarith [ha_ico.1]⟩,
        hHglob_eq τ (hτ_cc.2.trans ht.le)]
    · rw [indicator_of_notMem ha_ico,
        indicator_of_notMem (fun hp : (a, τ) ∈ S ↦ ha_ico ⟨by linarith [hp.2], hp.1⟩)]
  rw [hleft, MeasureTheory.integral_integral_swap hΦ_int, ← hright]

/-- Total mass of `renewalKernelEnv` over `[0, maxTransitAge q + aBar]`. -/
theorem integral_renewalKernelEnv {q : BetweenHostParams} (hq : q.IsAdmissible)
    {aBar : ℝ} (ha : 0 ≤ aBar) :
    ∫ τ in (0 : ℝ)..(maxTransitAge q + aBar), renewalKernelEnv q aBar τ =
      (1 - Real.exp (-q.σ * aBar)) * (q.βe / q.σ) *
        ∫ ω in (0 : ℝ)..q.ω₀, q.ξ ω * q.P ω * survivalKernel q ω := by
  rcases eq_or_lt_of_le ha with rfl | ha_pos
  · have hzero : (∫ τ in (0 : ℝ)..(maxTransitAge q + 0), renewalKernelEnv q 0 τ) = 0 := by
      rw [intervalIntegral.integral_of_le (by linarith [(maxTransitAge_pos hq).le])]
      refine setIntegral_eq_zero_of_forall_eq_zero fun τ hτ ↦ ?_
      have hτ_cc : τ ∈ Icc 0 (maxTransitAge q + 0) := Ioc_subset_Icc_self hτ
      have hsub : τ - maxTransitAge q ≤ 0 := by have := hτ_cc.2; linarith
      simp only [renewalKernelEnv, hτ_cc, ite_true, max_eq_left hsub, min_eq_left hτ_cc.1]
      rw [intervalIntegral.integral_same]
    rw [hzero]; simp only [mul_zero, Real.exp_zero, sub_self, zero_mul]
  · have hfub := fubini_renewalKernelEnv_conv hq ha_pos
      (lt_add_one (maxTransitAge q + aBar)) (H := fun _ ↦ (1 : ℝ)) continuousOn_const
    simp only [mul_one] at hfub; rw [← hfub]
    let f : ℝ → ℝ := fun ω ↦ q.ξ ω * q.P ω * survivalKernel q ω
    have hθ : (∫ θ in (0 : ℝ)..(maxTransitAge q), envTransitDensityExt q θ) =
        ∫ ω in (0 : ℝ)..q.ω₀, f ω := by
      have hcongr : EqOn (envTransitDensityExt q)
          (fun θ ↦ f (charAgeInv q θ) * q.g (charAgeInv q θ))
          (uIcc 0 (maxTransitAge q)) := fun θ hθ ↦ by
        rw [uIcc_of_le (maxTransitAge_pos hq).le] at hθ; exact envTransitDensityExt_eq hθ
      rw [intervalIntegral.integral_congr hcongr,
        intervalIntegral_comp_charAgeInv (h := f) hq
          ((hq.ξ_cont.mul hq.P_cont).mul (continuousOn_survivalKernel hq))]
    simp_rw [hθ]
    rw [intervalIntegral.integral_mul_const, intervalIntegral.integral_const_mul]
    have hexp : (∫ a in (0 : ℝ)..aBar, Real.exp (-q.σ * a)) =
        (1 - Real.exp (-q.σ * aBar)) / q.σ := by
      have hd : ∀ a ∈ uIcc 0 aBar,
          HasDerivAt (fun x ↦ -Real.exp (-q.σ * x) / q.σ) (Real.exp (-q.σ * a)) a := fun a _ ↦
        (((Real.hasDerivAt_exp (-q.σ * a)).comp a
          ((hasDerivAt_id a).const_mul (-q.σ))).neg.div_const q.σ).congr_deriv
          (by simp; field_simp [hq.σ_pos.ne'])
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
        ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).intervalIntegrable 0 aBar)]
      simp only [mul_zero, Real.exp_zero]; ring
    rw [hexp]; dsimp only [f]; field_simp [hq.σ_pos.ne']

/-- Effective basic reproduction number $\mathcal{R}_0(\bar{a})$ of the age-bounded
bacterial renewal system. -/
def renewalReproductionNumber (q : BetweenHostParams) (aBar : ℝ) : ℝ :=
  (q.r / q.μ₁) * ∫ τ in (0 : ℝ)..(maxTransitAge q + aBar), renewalKernel q aBar τ

private lemma intervalIntegrable_piece_mul {A h : ℝ → ℝ} {τ₁ τBar : ℝ}
    (hτ₁ : 0 ≤ τ₁) (hτ₁Bar : τ₁ ≤ τBar)
    (hA_cont : ContinuousOn A (Icc 0 τ₁)) (hA_supp : ∀ s ∈ Ioc τ₁ τBar, A s = 0)
    (hh_cont : ContinuousOn h (Icc 0 τBar)) :
    IntervalIntegrable (fun τ ↦ A τ * h τ) volume 0 τBar := by
  have hi1 : IntervalIntegrable (fun τ ↦ A τ * h τ) volume 0 τ₁ := by
    have hc : ContinuousOn (fun τ ↦ A τ * h τ) (uIcc 0 τ₁) := by
      rw [uIcc_of_le hτ₁]; exact hA_cont.mul (hh_cont.mono (Icc_subset_Icc_right hτ₁Bar))
    exact hc.intervalIntegrable
  have hi2 : IntervalIntegrable (fun τ ↦ A τ * h τ) volume τ₁ τBar :=
    (intervalIntegrable_const (c := (0 : ℝ))).congr fun τ hτ ↦ by
      rw [uIoc_of_le hτ₁Bar] at hτ; rw [hA_supp τ hτ, zero_mul]
  exact hi1.trans hi2

private lemma integral_piece_eq {A h : ℝ → ℝ} {τ₁ τBar : ℝ}
    (hτ₁ : 0 ≤ τ₁) (hτ₁Bar : τ₁ ≤ τBar)
    (hA_cont : ContinuousOn A (Icc 0 τ₁)) (hA_supp : ∀ s ∈ Ioc τ₁ τBar, A s = 0)
    (hh_cont : ContinuousOn h (Icc 0 τBar)) :
    (∫ τ in (0 : ℝ)..τBar, A τ * h τ) = ∫ τ in (0 : ℝ)..τ₁, A τ * h τ := by
  have hi := intervalIntegrable_piece_mul hτ₁ hτ₁Bar hA_cont hA_supp hh_cont
  have h0B : (0 : ℝ) ≤ τBar := hτ₁.trans hτ₁Bar
  have hsub1 : uIcc 0 τ₁ ⊆ uIcc 0 τBar := by
    rw [uIcc_of_le hτ₁, uIcc_of_le h0B]; exact Icc_subset_Icc_right hτ₁Bar
  have hsub2 : uIcc τ₁ τBar ⊆ uIcc 0 τBar := by
    rw [uIcc_of_le hτ₁Bar, uIcc_of_le h0B]; exact Icc_subset_Icc_left hτ₁
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (hi.mono_set hsub1) (hi.mono_set hsub2),
    intervalIntegral.integral_of_le hτ₁Bar,
    setIntegral_eq_zero_of_forall_eq_zero fun τ hτ ↦ by rw [hA_supp τ hτ, zero_mul], add_zero]

/-- Exact threshold decomposition of `renewalReproductionNumber q aBar`. -/
theorem renewalReproductionNumber_eq {q : BetweenHostParams} (hq : q.IsAdmissible)
    {aBar : ℝ} (ha : 0 ≤ aBar) :
    renewalReproductionNumber q aBar =
      (q.r * q.βh / q.μ₁) * (∫ ω in (0 : ℝ)..q.ω₀, q.P ω * survivalKernel q ω) +
        (1 - Real.exp (-q.σ * aBar)) * (q.r * q.βe / (q.μ₁ * q.σ)) *
          (∫ ω in (0 : ℝ)..q.ω₀, q.ξ ω * q.P ω * survivalKernel q ω) := by
  have hG₀ : 0 < maxTransitAge q := maxTransitAge_pos hq
  have hle : maxTransitAge q ≤ maxTransitAge q + aBar := le_add_of_nonneg_right ha
  have hsupp : ∀ s ∈ Ioc (maxTransitAge q) (maxTransitAge q + aBar), renewalKernelDirect q s = 0 :=
    fun s hs ↦ renewalKernelDirect_eq_zero_of_notMem fun hm ↦ not_lt_of_ge hm.2 hs.1
  have hi_dir : IntervalIntegrable (renewalKernelDirect q) volume 0 (maxTransitAge q + aBar) := by
    simpa only [mul_one] using intervalIntegrable_piece_mul (h := fun _ ↦ 1) hG₀.le hle
      (continuousOn_renewalKernelDirect hq) hsupp continuousOn_const
  have hi_env : IntervalIntegrable (renewalKernelEnv q aBar) volume 0 (maxTransitAge q + aBar) := by
    have hc : ContinuousOn (renewalKernelEnv q aBar) (uIcc 0 (maxTransitAge q + aBar)) := by
      rw [uIcc_of_le (by linarith)]; exact continuousOn_renewalKernelEnv hq ha
    exact hc.intervalIntegrable
  have hdir_eq : (∫ τ in (0 : ℝ)..(maxTransitAge q + aBar), renewalKernelDirect q τ) =
      ∫ τ in (0 : ℝ)..(maxTransitAge q), renewalKernelDirect q τ := by
    simpa only [mul_one] using integral_piece_eq (h := fun _ ↦ 1) hG₀.le hle
      (continuousOn_renewalKernelDirect hq) hsupp continuousOn_const
  dsimp only [renewalReproductionNumber]
  have hsum : (∫ τ in (0 : ℝ)..(maxTransitAge q + aBar), renewalKernel q aBar τ) =
      (∫ τ in (0 : ℝ)..(maxTransitAge q + aBar), renewalKernelDirect q τ) +
        ∫ τ in (0 : ℝ)..(maxTransitAge q + aBar), renewalKernelEnv q aBar τ :=
    (intervalIntegral.integral_congr fun _ _ ↦ rfl).trans
      (intervalIntegral.integral_add hi_dir hi_env)
  rw [hsum, hdir_eq, integral_renewalKernelDirect hq, integral_renewalKernelEnv hq ha]
  ring

/-- As `aBar → ∞`, `renewalReproductionNumber q aBar → reproductionNumber q`. -/
theorem tendsto_renewalReproductionNumber_atTop {q : BetweenHostParams} (hq : q.IsAdmissible) :
    Tendsto (renewalReproductionNumber q) atTop (𝓝 (reproductionNumber q)) := by
  let C₁ := (q.r * q.βh / q.μ₁) * (∫ ω in (0 : ℝ)..q.ω₀, q.P ω * survivalKernel q ω)
  let C₂ := (q.r * q.βe / (q.μ₁ * q.σ)) *
    (∫ ω in (0 : ℝ)..q.ω₀, q.ξ ω * q.P ω * survivalKernel q ω)
  have hexp : Tendsto (fun aBar : ℝ ↦ Real.exp (-q.σ * aBar)) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.mpr hq.σ_pos))
  have hlim : Tendsto (fun aBar : ℝ ↦ C₁ + (1 - Real.exp (-q.σ * aBar)) * C₂)
      atTop (𝓝 (C₁ + (1 - 0) * C₂)) :=
    tendsto_const_nhds.add ((tendsto_const_nhds.sub hexp).mul_const C₂)
  rw [sub_zero, one_mul] at hlim
  have hR_eq : C₁ + C₂ = reproductionNumber q := by
    dsimp only [C₁, C₂]; rw [reproductionNumber_def]
  rw [hR_eq] at hlim
  refine hlim.congr' ?_
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with aBar ha
  dsimp only [C₁, C₂]; rw [renewalReproductionNumber_eq hq ha]; ring

/-- Whenever `1 < reproductionNumber q`, there exists `aBar₀ > 0` with
`1 < renewalReproductionNumber q aBar` for all `aBar ≥ aBar₀`. -/
theorem exists_pos_one_lt_renewalReproductionNumber {q : BetweenHostParams}
    (hq : q.IsAdmissible) (hR : 1 < reproductionNumber q) :
    ∃ aBar₀ > 0, ∀ aBar ≥ aBar₀, 1 < renewalReproductionNumber q aBar := by
  obtain ⟨M, hM⟩ := eventually_atTop.mp
    ((tendsto_order.1 (tendsto_renewalReproductionNumber_atTop hq)).1 1 hR)
  exact ⟨max M 1, lt_of_lt_of_le zero_lt_one (le_max_right M 1),
    fun aBar ha ↦ hM aBar ((le_max_left M 1).trans ha)⟩

/-! ## 2. Volterra Renewal Equation Reduction -/

/-- **Volterra renewal equation reduction (Section 3.5)**: for `t > maxTransitAge q + aBar`, the
total force of infection equals
`∫ τ in 0..(maxTransitAge q + aBar), renewalKernel q aBar τ * S (t - τ) * F (t - τ)`. -/
theorem forceOfInfection_eq_renewal_integral {q : BetweenHostParams} (hq : q.IsAdmissible)
    {aBar t : ℝ} (ha : 0 < aBar) (ht : maxTransitAge q + aBar < t)
    {B₀ φ S F : ℝ → ℝ} {I : ℝ → ℝ → ℝ}
    (hS : ContinuousOn S (Ici 0)) (hF : ContinuousOn F (Ici 0))
    (hI : ∀ s ∈ Ici 0, ∀ ω ∈ Icc 0 q.ω₀, I s ω = charDensity q φ (fun u ↦ S u * F u) s ω) :
    (∫ ω in (0 : ℝ)..q.ω₀, q.βh * q.P ω * I t ω) +
        (∫ a in (0 : ℝ)..aBar, q.βe * bacteriaAgeDensity q B₀ I t a) =
      ∫ τ in (0 : ℝ)..(maxTransitAge q + aBar),
        renewalKernel q aBar τ * S (t - τ) * F (t - τ) := by
  let H : ℝ → ℝ := fun s ↦ S s * F s
  have hG₀ : 0 < maxTransitAge q := maxTransitAge_pos hq
  have hB : 0 < maxTransitAge q + aBar := add_pos hG₀ ha
  have hH_cont : ContinuousOn H (Ici 0) := hS.mul hF
  have ht0 : t ∈ Ici 0 := show 0 ≤ t by linarith
  have hHt_cont : ContinuousOn (fun τ ↦ H (t - τ)) (Icc 0 (maxTransitAge q + aBar)) :=
    continuousOn_shift_sub t hH_cont fun τ hτ ↦ show 0 ≤ t - τ by linarith [hτ.2]
  have hsupp : ∀ s ∈ Ioc (maxTransitAge q) (maxTransitAge q + aBar), renewalKernelDirect q s = 0 :=
    fun s hs ↦ renewalKernelDirect_eq_zero_of_notMem fun hm ↦ not_lt_of_ge hm.2 hs.1
  have hi_d : IntervalIntegrable (fun τ ↦ renewalKernelDirect q τ * H (t - τ)) volume
      0 (maxTransitAge q + aBar) :=
    intervalIntegrable_piece_mul hG₀.le (le_add_of_nonneg_right ha.le)
      (continuousOn_renewalKernelDirect hq) hsupp hHt_cont
  have hi_e : IntervalIntegrable (fun τ ↦ renewalKernelEnv q aBar τ * H (t - τ)) volume
      0 (maxTransitAge q + aBar) := by
    have hc : ContinuousOn (fun τ ↦ renewalKernelEnv q aBar τ * H (t - τ))
        (uIcc 0 (maxTransitAge q + aBar)) := by
      rw [uIcc_of_le hB.le]; exact (continuousOn_renewalKernelEnv hq ha.le).mul hHt_cont
    exact hc.intervalIntegrable
  have hdirect : (∫ ω in (0 : ℝ)..q.ω₀, q.βh * q.P ω * I t ω) =
      ∫ τ in (0 : ℝ)..(maxTransitAge q + aBar), renewalKernelDirect q τ * H (t - τ) := by
    let hd : ℝ → ℝ := fun ω ↦ q.βh * q.P ω * survivalKernel q ω * H (t - charAge q ω)
    have hd_cont : ContinuousOn hd (Icc 0 q.ω₀) :=
      (((continuousOn_const.mul hq.P_cont).mul (continuousOn_survivalKernel hq)).mul
        (hH_cont.comp (Continuous.continuousOn (by fun_prop) |>.sub (continuousOn_charAge hq))
          fun ω hω ↦ show 0 ≤ t - charAge q ω by linarith [(mapsTo_charAge hq hω).2]))
    have hω_congr : EqOn (fun ω ↦ q.βh * q.P ω * I t ω) hd (uIcc 0 q.ω₀) := fun ω hω ↦ by
      rw [uIcc_of_le hq.ω₀_pos.le] at hω; dsimp only [hd]
      rw [hI t ht0 ω hω, charDensity_of_le ((mapsTo_charAge hq hω).2.trans (by linarith))]
      dsimp only [H]; ring
    rw [intervalIntegral.integral_congr hω_congr,
      ← intervalIntegral_comp_charAgeInv (h := hd) hq hd_cont,
      intervalIntegral.integral_congr (fun τ hτ ↦ by
        rw [uIcc_of_le hG₀.le] at hτ; dsimp only [hd, renewalKernelDirect]
        simp only [charAge_charAgeInv hq hτ, hτ, ite_true]; ring :
        EqOn (fun τ ↦ hd (charAgeInv q τ) * q.g (charAgeInv q τ))
          (fun τ ↦ renewalKernelDirect q τ * H (t - τ)) (uIcc 0 (maxTransitAge q))),
      ← integral_piece_eq hG₀.le (le_add_of_nonneg_right ha.le)
        (continuousOn_renewalKernelDirect hq) hsupp hHt_cont]
  have henv : (∫ a in (0 : ℝ)..aBar, q.βe * bacteriaAgeDensity q B₀ I t a) =
      ∫ τ in (0 : ℝ)..(maxTransitAge q + aBar), renewalKernelEnv q aBar τ * H (t - τ) := by
    have ha_congr : EqOn (fun a ↦ q.βe * bacteriaAgeDensity q B₀ I t a)
        (fun a ↦ q.βe * Real.exp (-q.σ * a) *
          (∫ θ in (0 : ℝ)..(maxTransitAge q), envTransitDensityExt q θ * H (t - a - θ)))
        (uIcc 0 aBar) := fun a ha_cc ↦ by
      rw [uIcc_of_le ha.le] at ha_cc
      have hle_t : a ≤ t := ha_cc.2.trans (by linarith)
      dsimp only; rw [bacteriaAgeDensity_of_le hle_t]
      let he : ℝ → ℝ := fun ω ↦ q.ξ ω * q.P ω * survivalKernel q ω * H (t - a - charAge q ω)
      have he_cont : ContinuousOn he (Icc 0 q.ω₀) :=
        (((hq.ξ_cont.mul hq.P_cont).mul (continuousOn_survivalKernel hq)).mul
          (hH_cont.comp (Continuous.continuousOn (by fun_prop) |>.sub (continuousOn_charAge hq))
            fun ω hω ↦ show 0 ≤ (t - a) - charAge q ω by
              have := (mapsTo_charAge hq hω).2; linarith [ha_cc.2]))
      have hinner : (∫ ω in (0 : ℝ)..q.ω₀, q.ξ ω * q.P ω * I (t - a) ω) =
          ∫ θ in (0 : ℝ)..(maxTransitAge q), envTransitDensityExt q θ * H (t - a - θ) := by
        rw [intervalIntegral.integral_congr (fun ω hω ↦ by
            rw [uIcc_of_le hq.ω₀_pos.le] at hω; dsimp only [he]
            rw [hI (t - a) (sub_nonneg.mpr hle_t) ω hω,
              charDensity_of_le ((mapsTo_charAge hq hω).2.trans (by linarith [ha_cc.2]))]
            dsimp only [H]; ring :
            EqOn (fun ω ↦ q.ξ ω * q.P ω * I (t - a) ω) he (uIcc 0 q.ω₀)),
          ← intervalIntegral_comp_charAgeInv (h := he) hq he_cont]
        refine intervalIntegral.integral_congr fun θ hθ ↦ ?_
        rw [uIcc_of_le hG₀.le] at hθ; dsimp only [he]
        rw [charAge_charAgeInv hq hθ, envTransitDensityExt_eq hθ]; ring
      rw [hinner]; ring
    rw [intervalIntegral.integral_congr ha_congr, fubini_renewalKernelEnv_conv hq ha ht hH_cont]
  rw [hdirect, henv, ← intervalIntegral.integral_add hi_d hi_e]
  refine intervalIntegral.integral_congr fun τ _ ↦ ?_
  dsimp only [renewalKernel, H]; ring

end

end Papers.arxiv_2105_12675.Cholera

end

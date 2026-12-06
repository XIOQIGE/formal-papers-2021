module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: M. Mania and R. Tevzadze, "Martingale
   Transformations of Brownian Motion with Application to Functional Equations",
   arXiv:2108.06694v1, https://arxiv.org/abs/2108.06694. Original paper copyright (c) 2021
   M. Mania and R. Tevzadze, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (Section 5; see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import PaperLib.Probability.BrownianMotion.HermiteMartingale
public import Mathlib.Topology.Order.Cadlag

import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic
import Papers.arxiv_2108_06694.GaussianHeat
import TauCeti.Probability.BrownianMotion.ExponentialMartingale
import TauCeti.Probability.BrownianMotion.Martingale

/-!
# Section 2: Martingale Transformations of a Brownian Motion

This module formalizes Section 2 of M. Mania and R. Tevzadze, *"Martingale Transformations of
Brownian Motion with Application to Functional Equations"* (`arXiv:2108.06694v1`):

1. **Exponential-combination characterization
   (`martingale_div_integral_and_ae_isRightContinuous_iff`,
   `ae_eq_exp_comb_of_martingale_div_integral`,
   `martingale_div_integral_iff_ae_eq_of_complete`, `martingale_div_integral_iff_ae_eq`)**:
   For a Lebesgue measurable (`AEMeasurable f volume`) strictly positive function `f : ℝ → ℝ`,
   integrability of `f(W_t)` together with the martingale property (and almost-sure right
   continuity) of `f(W_t) / E[f(W_t)]` characterizes
   `f(x) = a * exp (lam * x) + b * exp (-lam * x)` (pointwise everywhere under almost-sure right
   continuity, and Lebesgue almost everywhere without path regularity) for constants `a ≥ 0`,
   `b ≥ 0` with `a + b ≠ 0` and `lam : ℝ`. The `a.e.` forward direction holds unconditionally for
   any `IsFilteredPreBrownianReal ℱ W P`, the full `a.e.` equivalence holds under Lebesgue
   measurability whenever `ℱ` is `P`-complete (`martingale_div_integral_iff_ae_eq_of_complete`),
   and on unaugmented filtrations the `a.e.` equivalence holds under Borel measurability
   (`martingale_div_integral_iff_ae_eq`).
2. **Quadratic characterization (`martingale_sub_integral_and_ae_isRightContinuous_iff`,
   `ae_eq_quadratic_of_martingale_sub_integral`, `martingale_sub_integral_iff_ae_eq_of_complete`,
   `martingale_sub_integral_iff_ae_eq`)**:
   For a Lebesgue measurable (`AEMeasurable f volume`) function `f : ℝ → ℝ` with `f(W_t)`
   integrable for all `t : ℝ≥0`, the martingale property (and almost-sure right continuity) of
   `f(W_t) - E[f(W_t)]` characterizes quadratic polynomials `a * x ^ 2 + b * x + c` (pointwise
   everywhere under almost-sure right continuity, and Lebesgue almost everywhere without path
   regularity), with both complete-filtration Lebesgue-measurable and unaugmented Borel-measurable
   `a.e.` equivalences.
3. **Affine martingale corollary (`eq_affine_of_martingale_and_ae_isRightContinuous`,
   `ae_eq_affine_of_martingale`)**:
   If `f(W_t)` itself is a right-continuous martingale (without any prior measurability assumption
   on `f`), then `f(x) = b * x + c` everywhere; if `f` is Lebesgue measurable (`AEMeasurable f
   volume`) and `f(W_t)` is a martingale relative to `IsFilteredPreBrownianReal ℱ W P`, then
   `f(x) = b * x + c` Lebesgue almost everywhere.
4. **Sharpness counterexample and standard Wiener space witnesses**:
   Demonstrates that the literal `a * b ≠ 0` condition stated in the preprint excludes single
   exponentials on standard Wiener space (`gluedWienerProcess`, `stdWienerInfinitePi`) via
   `f(x) = Real.exp x`, and exhibits concrete positive witnesses for each characterization on
   standard Brownian motion.

## Main declarations

* `Papers.arxiv_2108_06694.martingale_div_integral_and_ae_isRightContinuous_iff`,
  `Papers.arxiv_2108_06694.ae_eq_exp_comb_of_martingale_div_integral`,
  `Papers.arxiv_2108_06694.martingale_div_integral_iff_ae_eq_of_complete`,
  `Papers.arxiv_2108_06694.martingale_div_integral_iff_ae_eq`,
  `Papers.arxiv_2108_06694.martingale_sub_integral_and_ae_isRightContinuous_iff`,
  `Papers.arxiv_2108_06694.ae_eq_quadratic_of_martingale_sub_integral`,
  `Papers.arxiv_2108_06694.martingale_sub_integral_iff_ae_eq_of_complete`,
  `Papers.arxiv_2108_06694.martingale_sub_integral_iff_ae_eq`,
  `Papers.arxiv_2108_06694.eq_affine_of_martingale_and_ae_isRightContinuous`,
  `Papers.arxiv_2108_06694.ae_eq_affine_of_martingale`.
* `Papers.arxiv_2108_06694.exists_martingale_div_integral_not_mul_ne_zero`
* `Papers.arxiv_2108_06694.martingale_div_integral_cosh_gluedWienerProcess`
* `Papers.arxiv_2108_06694.martingale_sub_integral_quadratic_gluedWienerProcess`
* `Papers.arxiv_2108_06694.martingale_affine_gluedWienerProcess`
* `Papers.arxiv_2108_06694.exists_gluedWiener_martingale_transformation_witnesses`

## Source correspondence

* `main.tex` (`arXiv:2108.06694v1`), Section 2:
  * Theorem 1(a)–(b) (Eqs. (4)–(10)):
    `martingale_div_integral_and_ae_isRightContinuous_iff`,
    `ae_eq_exp_comb_of_martingale_div_integral`,
    `martingale_div_integral_iff_ae_eq_of_complete`,
    `martingale_div_integral_iff_ae_eq`.
  * Theorem 2(a)–(b) (Eqs. (11)–(19)):
    `martingale_sub_integral_and_ae_isRightContinuous_iff`,
    `ae_eq_quadratic_of_martingale_sub_integral`,
    `martingale_sub_integral_iff_ae_eq_of_complete`,
    `martingale_sub_integral_iff_ae_eq`.
  * Corollary 1(a)–(b) (Eq. (20)):
    `eq_affine_of_martingale_and_ae_isRightContinuous`,
    `ae_eq_affine_of_martingale`.

## Formalization notes

* In `main.tex` (lines 232, 236, and 306), Theorem 1 states
  `ab \neq 0` on the coefficients in `f(x) = a e^{\lambda x} + b e^{-\lambda x}`. Whenever
  `a \ge 0`, `b \ge 0`, and `a + b \neq 0` (at least one coefficient strictly positive), `f` is
  strictly positive and `f(W_t) / E[f(W_t)]` is a continuous martingale even when `a * b = 0`;
  for example, `f(x) = e^x` (`a = 1, b = 0, \lambda = 1`) yields a continuous martingale while
  failing `a * b \neq 0` both everywhere and Lebesgue almost everywhere
  (`Papers.arxiv_2108_06694.exists_martingale_div_integral_not_mul_ne_zero`). Both parts of
  Theorem 1 hold as exact equivalences with the repaired condition `a + b \neq 0`.
* In Corollary 1 (line 448), the prose reference to "Theorem 1" refers to Theorem 2.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set TauCeti.Probability
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2108_06694


section Helpers

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ}
  {W : ℝ≥0 → Ω → ℝ}

private lemma stronglyMeasurable_of_ae_eq_of_complete {m₀ : MeasurableSpace Ω}
    (hm₀ : ∀ s : Set Ω, P s = 0 → MeasurableSet[m₀] s)
    {h g : Ω → ℝ} (h_ae : h =ᵐ[P] g) (hg : Measurable[m₀] g) :
    StronglyMeasurable[m₀] h := by
  refine Measurable.stronglyMeasurable fun s hs ↦ ?_
  let N : Set Ω := {ω | h ω ≠ g ω}
  have hN : P N = 0 := ae_iff.mp h_ae
  have h1 : MeasurableSet[m₀] (N ∩ (h ⁻¹' s \ g ⁻¹' s)) :=
    hm₀ _ (measure_mono_null Set.inter_subset_left hN)
  have h2 : MeasurableSet[m₀] (N ∩ (g ⁻¹' s \ h ⁻¹' s)) :=
    hm₀ _ (measure_mono_null Set.inter_subset_left hN)
  have heq : h ⁻¹' s = (g ⁻¹' s \ (N ∩ (g ⁻¹' s \ h ⁻¹' s))) ∪ (N ∩ (h ⁻¹' s \ g ⁻¹' s)) := by
    ext ω
    by_cases hω : h ω = g ω
    · simp [N, hω]
    · by_cases h1s : h ω ∈ s <;> by_cases h2s : g ω ∈ s <;> simp [N, hω, h1s, h2s]
  rw [heq]
  exact ((hg hs).diff h2).union h1

private lemma stronglyMeasurable_comp_eval_of_complete
    (hWF : IsFilteredPreBrownianReal ℱ W P)
    (hℱ : ∀ (t : ℝ≥0) (s : Set Ω), P s = 0 → MeasurableSet[ℱ t] s)
    {f : ℝ → ℝ} (hf : AEMeasurable f volume) (t : ℝ≥0) :
    StronglyMeasurable[ℱ t] (fun ω ↦ f (W t ω)) := by
  by_cases ht : t = 0
  · subst ht
    have hae : (fun ω ↦ f (W 0 ω)) =ᵐ[P] fun _ ↦ f 0 :=
      hWF.eval_zero_ae_eq_zero.mono fun ω hω ↦ by simp [hω]
    exact stronglyMeasurable_of_ae_eq_of_complete (hℱ 0) hae measurable_const
  · have hae : (fun ω ↦ f (W t ω)) =ᵐ[P] fun ω ↦ (hf.mk f) (W t ω) :=
      ae_eq_comp_eval_of_ae_eq_volume hWF.toIsPreBrownianReal (pos_iff_ne_zero.mpr ht)
        hf.ae_eq_mk
    exact stronglyMeasurable_of_ae_eq_of_complete (hℱ t) hae
      (hf.measurable_mk.comp (hWF.adapted t))

private lemma integrable_comp_eval_zero (hW : IsPreBrownianReal W P) (f : ℝ → ℝ) :
    Integrable (fun ω ↦ f (W 0 ω)) P := by
  have := hW.isGaussianProcess.isProbabilityMeasure
  refine (integrable_const (f 0)).congr ?_
  filter_upwards [hW.eval_zero_ae_eq_zero] with ω hω
  simp [hω]

private lemma integral_comp_eval_zero (hW : IsPreBrownianReal W P) (f : ℝ → ℝ) :
    ∫ ω, f (W 0 ω) ∂P = f 0 := by
  have := hW.isGaussianProcess.isProbabilityMeasure
  have hae : (fun ω ↦ f (W 0 ω)) =ᵐ[P] fun _ ↦ f 0 := by
    filter_upwards [hW.eval_zero_ae_eq_zero] with ω hω
    simp [hω]
  rw [integral_congr_ae hae, integral_const, probReal_univ, one_smul]

private lemma continuousAt_integral_comp_eval (hW : IsPreBrownianReal W P)
    {f : ℝ → ℝ} (hf : AEMeasurable f volume) (hInt : ∀ t : ℝ≥0, Integrable (fun ω ↦ f (W t ω)) P)
    {t₀ : ℝ≥0} (ht₀ : 0 < t₀) :
    ContinuousAt (fun t : ℝ≥0 ↦ ∫ ω, f (W t ω) ∂P) t₀ := by
  let f₀ : ℝ → ℝ := hf.mk f
  have hf₀_meas : Measurable f₀ := hf.measurable_mk
  let T : ℝ≥0 := t₀ + 1
  have hT : 0 < T := lt_of_lt_of_le ht₀ le_self_add
  have hIntT_f₀ : Integrable (fun ω ↦ f₀ (W T ω)) P :=
    (hInt T).congr (ae_eq_comp_eval_of_ae_eq_volume hW hT hf.ae_eq_mk)
  have hIntT : Integrable f₀ (gaussianReal 0 T) :=
    integrable_gaussianReal_of_integrable_comp_eval hW hf₀_meas hIntT_f₀
  have ht₀_lt : (t₀ : ℝ) < (T : ℝ) := by
    change (t₀ : ℝ) < (t₀ : ℝ) + 1; linarith
  have hr₀_pos : 0 < (T : ℝ) - (t₀ : ℝ) := sub_pos.mpr ht₀_lt
  have hr₀_lt : (T : ℝ) - (t₀ : ℝ) < (T : ℝ) := sub_lt_self _ (NNReal.coe_pos.mpr ht₀)
  have hdiff := differentiableAt_backwardHeatConv_time hT hf₀_meas hIntT hr₀_pos hr₀_lt 0
  let ψ : ℝ → ℝ := fun r ↦ backwardHeatConv f₀ ((T : ℝ) - r) 0
  let φ : ℝ≥0 → ℝ := fun t ↦ backwardHeatConv f₀ ((T : ℝ) - ((T : ℝ) - (t : ℝ))) 0
  have hcomp : φ = ψ ∘ fun t : ℝ≥0 ↦ (T : ℝ) - (t : ℝ) := rfl
  have hsub_cont : Continuous (fun t : ℝ≥0 ↦ (T : ℝ) - (t : ℝ)) :=
    continuous_const.sub NNReal.continuous_coe
  have hψ_cont : ContinuousAt ψ ((T : ℝ) - (t₀ : ℝ)) := hdiff.continuousAt
  have hφ_cont : ContinuousAt φ t₀ := by
    rw [hcomp]
    exact ContinuousAt.comp (f := fun t : ℝ≥0 ↦ (T : ℝ) - (t : ℝ))
      hψ_cont hsub_cont.continuousAt
  have hIoo : Ioo (0 : ℝ≥0) T ∈ 𝓝 t₀ := isOpen_Ioo.mem_nhds ⟨ht₀, lt_add_one t₀⟩
  refine hφ_cont.congr_of_eventuallyEq ?_
  filter_upwards [hIoo] with t ht
  have ht_ne : t ≠ 0 := ht.1.ne'
  have hint_eq : ∫ ω, f (W t ω) ∂P = ∫ ω, f₀ (W t ω) ∂P :=
    integral_congr_ae (ae_eq_comp_eval_of_ae_eq_volume hW ht.1 hf.ae_eq_mk)
  have hlaw : ∫ ω, f₀ (W t ω) ∂P = ∫ y : ℝ, f₀ y ∂(gaussianReal 0 t) :=
    (hW.hasLaw_eval t).integral_comp hf₀_meas.aestronglyMeasurable
  rw [hint_eq, hlaw, integral_gaussianReal_eq_integral_smul ht_ne]
  simp only [φ, backwardHeatConv_apply, smul_eq_mul, sub_sub_cancel, Real.toNNReal_coe]

private lemma condExp_comp_eval_eq_of_martingale_div (hWF : IsFilteredPreBrownianReal ℱ W P)
    {f : ℝ → ℝ} (hf : AEMeasurable f volume) (hf_pos : ∀ x : ℝ, 0 < f x)
    (hInt : ∀ t : ℝ≥0, Integrable (fun ω ↦ f (W t ω)) P)
    (hM : Martingale (fun t ω ↦ f (W t ω) / ∫ ω', f (W t ω') ∂P) ℱ P)
    {t T : ℝ≥0} (ht : 0 < t) (htT : t < T) :
    let f₀ : ℝ → ℝ := fun x ↦ if 0 < hf.mk f x then hf.mk f x else 1
    (fun ω ↦ f₀ (W t ω)) =ᵐ[P]
      fun ω ↦ ((∫ ω', f (W t ω') ∂P) / (∫ ω', f (W T ω') ∂P)) *
        backwardHeatConv f₀ ((T : ℝ) - t) (W t ω) := by
  intro f₀
  have hf₀_meas : Measurable f₀ :=
    Measurable.ite (measurableSet_lt measurable_const hf.measurable_mk)
      hf.measurable_mk measurable_const
  have hae_f₀ : f =ᵐ[volume] f₀ := hf.ae_eq_mk.mono fun x hx ↦ by
    dsimp only [f₀]
    split_ifs with hlt
    · exact hx
    · exact absurd (hx ▸ hf_pos x) hlt
  have hT_pos : 0 < T := lt_trans ht htT
  have hae_Pt : (fun ω ↦ f (W t ω)) =ᵐ[P] fun ω ↦ f₀ (W t ω) :=
    ae_eq_comp_eval_of_ae_eq_volume hWF.toIsPreBrownianReal ht hae_f₀
  have hae_PT : (fun ω ↦ f (W T ω)) =ᵐ[P] fun ω ↦ f₀ (W T ω) :=
    ae_eq_comp_eval_of_ae_eq_volume hWF.toIsPreBrownianReal hT_pos hae_f₀
  have hInt₀_T : Integrable (fun ω ↦ f₀ (W T ω)) P := (hInt T).congr hae_PT
  let g : ℝ≥0 → ℝ := fun s ↦ ∫ ω', f (W s ω') ∂P
  have hg_pos : ∀ s : ℝ≥0, 0 < g s := fun s ↦
    integral_comp_eval_pos hWF.toIsPreBrownianReal hf_pos (hInt s)
  have hce := hM.condExp_ae_eq htT.le
  have hcongr_T : P[fun ω ↦ f (W T ω) / g T | ℱ t] =ᵐ[P]
      P[fun ω ↦ (g T)⁻¹ * f₀ (W T ω) | ℱ t] := by
    refine condExp_congr_ae ?_
    filter_upwards [hae_PT] with ω hω
    rw [hω, div_eq_inv_mul]
  have hpull : P[fun ω ↦ (g T)⁻¹ * f₀ (W T ω) | ℱ t] =ᵐ[P]
      (g T)⁻¹ • P[fun ω ↦ f₀ (W T ω) | ℱ t] :=
    condExp_smul (g T)⁻¹ (fun ω ↦ f₀ (W T ω)) (ℱ t)
  have hmark := condExp_comp_eval_ae_eq_backwardHeatConv hWF hf₀_meas htT hInt₀_T
  filter_upwards [hae_Pt, hce, hcongr_T, hpull, hmark] with ω hωt h1 hcongr h2 h3
  change P[fun ω' ↦ f (W T ω') / g T | ℱ t] ω = f (W t ω) / g t at h1
  change P[fun ω' ↦ f (W T ω') / g T | ℱ t] ω =
    P[fun ω' ↦ (g T)⁻¹ * f₀ (W T ω') | ℱ t] ω at hcongr
  change P[fun ω' ↦ (g T)⁻¹ * f₀ (W T ω') | ℱ t] ω =
    (g T)⁻¹ * P[fun ω' ↦ f₀ (W T ω') | ℱ t] ω at h2
  change P[fun ω' ↦ f₀ (W T ω') | ℱ t] ω = backwardHeatConv f₀ ((T : ℝ) - t) (W t ω) at h3
  have hdiv : f₀ (W t ω) / g t = (g T)⁻¹ * backwardHeatConv f₀ ((T : ℝ) - t) (W t ω) := by
    rw [← hωt, ← h1, hcongr, h2, h3]
  have hgt_ne : g t ≠ 0 := (hg_pos t).ne'
  calc
    f₀ (W t ω) = (f₀ (W t ω) / g t) * g t := by field_simp [hgt_ne]
    _ = ((g T)⁻¹ * backwardHeatConv f₀ ((T : ℝ) - t) (W t ω)) * g t := by rw [hdiv]
    _ = (g t / g T) * backwardHeatConv f₀ ((T : ℝ) - t) (W t ω) := by ring

private lemma exists_exp_comb_of_martingale_div_integral_of_continuous
    (hWF : IsFilteredPreBrownianReal ℱ W P)
    {f : ℝ → ℝ} (hf_cont : Continuous f) (hf_pos : ∀ x : ℝ, 0 < f x)
    (hInt : ∀ t : ℝ≥0, Integrable (fun ω ↦ f (W t ω)) P)
    (hM : Martingale (fun t ω ↦ f (W t ω) / ∫ ω', f (W t ω') ∂P) ℱ P) :
    ∃ a ≥ (0 : ℝ), ∃ b ≥ (0 : ℝ), ∃ lam : ℝ, a + b ≠ 0 ∧
      ∀ x : ℝ, f x = a * Real.exp (lam * x) + b * Real.exp (-lam * x) := by
  let g : ℝ≥0 → ℝ := fun s ↦ ∫ ω', f (W s ω') ∂P
  have hf_meas : Measurable f := hf_cont.measurable
  have hT_pos : (0 : ℝ≥0) < 2 := by norm_num
  have hInt2 : Integrable f (gaussianReal 0 2) :=
    integrable_gaussianReal_of_integrable_comp_eval hWF.toIsPreBrownianReal hf_meas (hInt 2)
  let u : ℝ → ℝ → ℝ := fun s x ↦ backwardHeatConv f ((2 : ℝ) - s) x
  have hfx_eq : ∀ s ∈ Ioo (0 : ℝ) 2, ∀ x : ℝ,
      f x = (g s.toNNReal / g 2) * u s x := by
    intro s hs x
    let s' : ℝ≥0 := s.toNNReal
    have hs'_pos : 0 < s' := Real.toNNReal_pos.mpr hs.1
    have hs'_coe : (s' : ℝ) = s := Real.coe_toNNReal s hs.1.le
    have hs'_lt : s' < 2 := by
      rw [← NNReal.coe_lt_coe, hs'_coe]; exact hs.2
    have hae₀ := condExp_comp_eval_eq_of_martingale_div hWF (hf_meas.aemeasurable (μ := volume))
      hf_pos hInt hM hs'_pos hs'_lt
    let f₀ : ℝ → ℝ := fun x ↦
      if 0 < (hf_meas.aemeasurable (μ := volume)).mk f x then
        (hf_meas.aemeasurable (μ := volume)).mk f x
      else 1
    have hae_f₀ : f =ᵐ[volume] f₀ :=
      (hf_meas.aemeasurable (μ := volume)).ae_eq_mk.mono fun y hy ↦ by
        dsimp only [f₀]
        split_ifs with hlt
        · exact hy
        · exact absurd (hy ▸ hf_pos y) hlt
    have hconv_eq : backwardHeatConv f₀ ((2 : ℝ) - s') = backwardHeatConv f ((2 : ℝ) - s') := by
      ext y; simp only [backwardHeatConv_apply]
      exact integral_congr_ae (hae_f₀.mono fun z hz ↦ by dsimp only; rw [hz])
    have hae : (fun ω ↦ f (W s' ω)) =ᵐ[P]
        fun ω ↦ (g s' / g 2) * backwardHeatConv f ((2 : ℝ) - s') (W s' ω) := by
      filter_upwards [hae₀, ae_eq_comp_eval_of_ae_eq_volume hWF.toIsPreBrownianReal hs'_pos hae_f₀]
        with ω hω₁ hω₂
      simp only [NNReal.coe_ofNat] at hω₁
      exact (hω₂.trans (by simpa only [f₀, g] using hω₁)).trans (by rw [hconv_eq])
    have hcont_rhs : Continuous (fun y ↦ (g s' / g 2) * backwardHeatConv f ((2 : ℝ) - s') y) :=
      continuous_const.mul (continuous_backwardHeatConv_space hT_pos hf_meas hInt2
        (NNReal.coe_pos.mpr hs'_pos) (hs'_coe ▸ hs.2))
    simpa only [u, hs'_coe] using
      eq_of_ae_eq_comp_eval_of_continuous hWF.toIsPreBrownianReal hs'_pos hf_cont hcont_rhs hae x
  have hu_eq : ∀ s ∈ Ioo (0 : ℝ) 2, ∀ x : ℝ, u s x = (u s 0 / f 0) * f x := by
    intro s hs x
    have hu0_pos : 0 < u s 0 := backwardHeatConv_pos hT_pos hf_meas hInt2 hf_pos hs.1 hs.2 0
    have hf0_pos : 0 < f 0 := hf_pos 0
    have h0 := hfx_eq s hs 0
    have hx := hfx_eq s hs x
    have hratio : g s.toNNReal / g 2 = f 0 / u s 0 := by
      rw [h0, mul_div_cancel_right₀ _ hu0_pos.ne']
    rw [hx, hratio]
    have hf0_ne : f 0 ≠ 0 := hf0_pos.ne'
    have hu0_ne : u s 0 ≠ 0 := hu0_pos.ne'
    field_simp [hf0_ne, hu0_ne]
  have h1_mem : (1 : ℝ) ∈ Ioo (0 : ℝ) 2 := ⟨zero_lt_one, by norm_num⟩
  have hu1_pos : 0 < u 1 0 := backwardHeatConv_pos hT_pos hf_meas hInt2 hf_pos zero_lt_one
    (by norm_num) 0
  let k₀ : ℝ := f 0 / u 1 0
  have hf_eq_u1 : f = fun x ↦ k₀ * u 1 x := by
    ext x
    have hx := hu_eq 1 h1_mem x
    have hu1_ne : u 1 0 ≠ 0 := hu1_pos.ne'
    have hf0_ne : f 0 ≠ 0 := (hf_pos 0).ne'
    dsimp only [k₀]
    calc
      f x = (f 0 / u 1 0) * ((u 1 0 / f 0) * f x) := by field_simp [hu1_ne, hf0_ne]
      _ = (f 0 / u 1 0) * u 1 x := by rw [← hx]
  have hu1_smooth : ContDiff ℝ (⊤ : ℕ∞) (u 1) :=
    contDiff_backwardHeatConv_space hT_pos hf_meas hInt2 zero_lt_one (by norm_num)
  have hf_diff : Differentiable ℝ f := by
    rw [hf_eq_u1]
    exact (hu1_smooth.differentiable (by simp)).const_mul k₀
  have hf'_diff : Differentiable ℝ (deriv f) := by
    have hderiv_f : deriv f = fun x ↦ k₀ * deriv (u 1) x := by
      ext x
      conv_lhs => rw [hf_eq_u1]
      exact deriv_const_mul k₀ ((hu1_smooth.differentiable (by simp)) x)
    rw [hderiv_f]
    have hu1'_diff : Differentiable ℝ (deriv (u 1)) :=
      differentiable_deriv_backwardHeatConv_space hT_pos hf_meas hInt2 zero_lt_one (by norm_num)
    exact hu1'_diff.const_mul k₀
  let c : ℝ := -2 * deriv (fun s ↦ u s 0) 1 / u 1 0
  have h'' : ∀ x : ℝ, deriv (deriv f) x = c * f x := fun x ↦ by
    have hIoo_nhds : Ioo (0 : ℝ) 2 ∈ 𝓝 (1 : ℝ) := isOpen_Ioo.mem_nhds h1_mem
    have hev_time : (fun s ↦ u s x) =ᶠ[𝓝 (1 : ℝ)] fun s ↦ (u s 0 / f 0) * f x := by
      filter_upwards [hIoo_nhds] with s hs using hu_eq s hs x
    have hdiff_u0 : DifferentiableAt ℝ (fun s ↦ u s 0) 1 :=
      differentiableAt_backwardHeatConv_time hT_pos hf_meas hInt2 zero_lt_one (by norm_num) 0
    have hderiv_t : deriv (fun s ↦ u s x) 1 = (deriv (fun s ↦ u s 0) 1 / f 0) * f x := by
      rw [hev_time.deriv_eq]
      exact ((hdiff_u0.hasDerivAt.div_const (f 0)).mul_const (f x)).deriv
    have hderiv_xx : deriv (deriv (u 1)) x = (u 1 0 / f 0) * deriv (deriv f) x := by
      let k₁ : ℝ := u 1 0 / f 0
      have hu1_eq : u 1 = fun y ↦ k₁ * f y := funext (hu_eq 1 h1_mem)
      have h1 : deriv (u 1) = fun y ↦ k₁ * deriv f y := by
        ext y
        conv_lhs => rw [hu1_eq]
        exact deriv_const_mul k₁ (hf_diff y)
      rw [h1]
      exact deriv_const_mul k₁ (hf'_diff x)
    have hpde := backwardHeatConv_heat_eq hT_pos hf_meas hInt2 zero_lt_one
      (by norm_num : (1 : ℝ) < 2) x
    change deriv (fun s ↦ u s x) 1 + (1 / 2 : ℝ) * deriv (deriv (u 1)) x = 0 at hpde
    rw [hderiv_t, hderiv_xx] at hpde
    have hf0_ne : f 0 ≠ 0 := (hf_pos 0).ne'
    have hu1_ne : u 1 0 ≠ 0 := hu1_pos.ne'
    dsimp only [c]
    have hpde' : (deriv (fun s ↦ u s 0) 1 * f x +
        (1 / 2 : ℝ) * (u 1 0 * deriv (deriv f) x)) / f 0 = 0 := by
      calc
        (deriv (fun s ↦ u s 0) 1 * f x + (1 / 2 : ℝ) * (u 1 0 * deriv (deriv f) x)) / f 0
            = (deriv (fun s ↦ u s 0) 1 / f 0) * f x +
                (1 / 2 : ℝ) * ((u 1 0 / f 0) * deriv (deriv f) x) := by ring
        _ = 0 := hpde
    have hmul : deriv (fun s ↦ u s 0) 1 * f x + (1 / 2 : ℝ) * (u 1 0 * deriv (deriv f) x) = 0 :=
      (div_eq_zero_iff.mp hpde').resolve_right hf0_ne
    field_simp [hu1_ne]
    linarith
  obtain ⟨_, a, ha, b, hb, hab, hfeq⟩ :=
    exists_exp_comb_of_deriv_deriv_eq_mul_of_pos hf_diff hf'_diff hf_pos h''
  exact ⟨a, ha, b, hb, √c, hab ▸ (hf_pos 0).ne', hfeq⟩

private lemma martingale_div_integral_of_exp_comb (hWF : IsFilteredPreBrownianReal ℱ W P)
    {f : ℝ → ℝ} (hSm : ∀ t : ℝ≥0, StronglyMeasurable[ℱ t] (fun ω ↦ f (W t ω)))
    (hf_pos : ∀ x : ℝ, 0 < f x)
    {a b lam : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b ≠ 0)
    (hae_eq : f =ᵐ[volume] fun x ↦ a * Real.exp (lam * x) + b * Real.exp (-lam * x)) :
    (∀ t : ℝ≥0, Integrable (fun ω ↦ f (W t ω)) P) ∧
      Martingale (fun t ω ↦ f (W t ω) / ∫ ω', f (W t ω') ∂P) ℱ P := by
  have := hWF.isGaussianProcess.isProbabilityMeasure
  let q : ℝ → ℝ := fun x ↦ a * Real.exp (lam * x) + b * Real.exp (-lam * x)
  have hq_int : ∀ t : ℝ≥0, Integrable (fun ω ↦ q (W t ω)) P := fun t ↦
    ((hWF.toIsPreBrownianReal.integrable_exp_mul_eval lam t).const_mul a).add
      ((hWF.toIsPreBrownianReal.integrable_exp_mul_eval (-lam) t).const_mul b |>.congr
        (Eventually.of_forall fun ω ↦ by ring_nf))
  have hae_comp : ∀ {t : ℝ≥0}, 0 < t → (fun ω ↦ f (W t ω)) =ᵐ[P] fun ω ↦ q (W t ω) :=
    fun ht ↦ ae_eq_comp_eval_of_ae_eq_volume hWF.toIsPreBrownianReal ht hae_eq
  have hf_int : ∀ t : ℝ≥0, Integrable (fun ω ↦ f (W t ω)) P := fun t ↦ by
    by_cases ht : t = 0
    · subst ht; exact integrable_comp_eval_zero hWF.toIsPreBrownianReal f
    · exact (hq_int t).congr (hae_comp (pos_iff_ne_zero.mpr ht)).symm
  have hab_pos : 0 < a + b := lt_of_le_of_ne (add_nonneg ha hb) hab.symm
  have hq_mean : ∀ t : ℝ≥0, ∫ ω, q (W t ω) ∂P = (a + b) * Real.exp (lam ^ 2 * (t : ℝ) / 2) := by
    intro t
    have h1 : (fun ω ↦ Real.exp (lam * W t ω)) =
        fun ω ↦ Real.exp (lam ^ 2 * (t : ℝ) / 2) * exponentialMartingale lam W t ω := by
      ext ω; rw [exponentialMartingale_def, ← Real.exp_add]; ring_nf
    have h2 : (fun ω ↦ Real.exp (-lam * W t ω)) =
        fun ω ↦ Real.exp (lam ^ 2 * (t : ℝ) / 2) * exponentialMartingale (-lam) W t ω := by
      ext ω; rw [exponentialMartingale_def, ← Real.exp_add]; ring_nf
    have hint1 : ∫ ω, Real.exp (lam * W t ω) ∂P = Real.exp (lam ^ 2 * (t : ℝ) / 2) := by
      rw [h1, integral_const_mul, hWF.toIsPreBrownianReal.integral_exponentialMartingale, mul_one]
    have hint2 : ∫ ω, Real.exp (-lam * W t ω) ∂P = Real.exp (lam ^ 2 * (t : ℝ) / 2) := by
      rw [h2, integral_const_mul, hWF.toIsPreBrownianReal.integral_exponentialMartingale, mul_one]
    have hia := (hWF.toIsPreBrownianReal.integrable_exp_mul_eval lam t).const_mul a
    have hib : Integrable (fun ω ↦ b * Real.exp (-lam * W t ω)) P := by
      simpa only [neg_mul] using
        (hWF.toIsPreBrownianReal.integrable_exp_mul_eval (-lam) t).const_mul b
    calc
      ∫ ω, q (W t ω) ∂P
          = (∫ ω, a * Real.exp (lam * W t ω) ∂P) + ∫ ω, b * Real.exp (-lam * W t ω) ∂P :=
            integral_add hia hib
      _ = a * (∫ ω, Real.exp (lam * W t ω) ∂P) + b * (∫ ω, Real.exp (-lam * W t ω) ∂P) := by
            rw [integral_const_mul, integral_const_mul]
      _ = (a + b) * Real.exp (lam ^ 2 * (t : ℝ) / 2) := by
            rw [hint1, hint2]; ring
  have hM_q : Martingale (fun t ω ↦ q (W t ω) / ∫ ω', q (W t ω') ∂P) ℱ P := by
    have hcomb := ((hWF.martingale_exponentialMartingale lam).smul (a / (a + b))).add
      ((hWF.martingale_exponentialMartingale (-lam)).smul (b / (a + b)))
    refine hcomb.congr (fun t ↦ ((Measurable.div_const
          ((by fun_prop : Continuous q).measurable.comp (hWF.adapted t)) _)).stronglyMeasurable)
        fun t ↦ Eventually.of_forall fun ω ↦ ?_
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, exponentialMartingale_def, hq_mean t, q]
    have hpos : Real.exp (lam ^ 2 * (t : ℝ) / 2) ≠ 0 := (Real.exp_pos _).ne'
    rw [show lam * W t ω - lam ^ 2 * (t : ℝ) / 2 =
        lam * W t ω + -(lam ^ 2 * (t : ℝ) / 2) by ring,
      show -lam * W t ω - (-lam) ^ 2 * (t : ℝ) / 2 =
        -lam * W t ω + -(lam ^ 2 * (t : ℝ) / 2) by ring,
      Real.exp_add, Real.exp_add, Real.exp_neg]
    field_simp [hab_pos.ne', hpos]
  have hM_f : Martingale (fun t ω ↦ f (W t ω) / ∫ ω', f (W t ω') ∂P) ℱ P := by
    refine hM_q.congr (fun t ↦ ?_) fun t ↦ ?_
    · exact ((hSm t).measurable.div_const _).stronglyMeasurable
    · by_cases ht : t = 0
      · subst ht
        have hf0_ne : f 0 ≠ 0 := (hf_pos 0).ne'
        have hq0_ne : q 0 ≠ 0 := by
          dsimp only [q]; simp only [mul_zero, Real.exp_zero, mul_one]; exact hab_pos.ne'
        have hf0_eq : (fun ω ↦ f (W 0 ω) / ∫ ω', f (W 0 ω') ∂P) =ᵐ[P] fun _ ↦ (1 : ℝ) := by
          rw [integral_comp_eval_zero hWF.toIsPreBrownianReal f]
          filter_upwards [hWF.eval_zero_ae_eq_zero] with ω hω
          simp [hω, div_self hf0_ne]
        have hq0_eq : (fun ω ↦ q (W 0 ω) / ∫ ω', q (W 0 ω') ∂P) =ᵐ[P] fun _ ↦ (1 : ℝ) := by
          rw [integral_comp_eval_zero hWF.toIsPreBrownianReal q]
          filter_upwards [hWF.eval_zero_ae_eq_zero] with ω hω
          simp [hω, div_self hq0_ne]
        exact hq0_eq.trans hf0_eq.symm
      · have hae_t := hae_comp (pos_iff_ne_zero.mpr ht)
        have hint_eq : ∫ ω', f (W t ω') ∂P = ∫ ω', q (W t ω') ∂P := integral_congr_ae hae_t
        rw [hint_eq]
        filter_upwards [hae_t] with ω hω
        rw [hω]
  exact ⟨hf_int, hM_f⟩

private lemma condExp_comp_eval_sub_eq_of_martingale_sub (hWF : IsFilteredPreBrownianReal ℱ W P)
    {f : ℝ → ℝ} (hf : AEMeasurable f volume) (hInt : ∀ t : ℝ≥0, Integrable (fun ω ↦ f (W t ω)) P)
    (hM : Martingale (fun t ω ↦ f (W t ω) - ∫ ω', f (W t ω') ∂P) ℱ P)
    {t T : ℝ≥0} (ht : 0 < t) (htT : t < T) :
    let f₀ : ℝ → ℝ := hf.mk f
    (fun ω ↦ f₀ (W t ω)) =ᵐ[P]
      fun ω ↦ backwardHeatConv f₀ ((T : ℝ) - t) (W t ω) -
        (∫ ω', f (W T ω') ∂P) + (∫ ω', f (W t ω') ∂P) := by
  intro f₀
  have := hWF.isGaussianProcess.isProbabilityMeasure
  have hf₀_meas : Measurable f₀ := hf.measurable_mk
  have hT_pos : 0 < T := lt_trans ht htT
  have hae_Pt : (fun ω ↦ f (W t ω)) =ᵐ[P] fun ω ↦ f₀ (W t ω) :=
    ae_eq_comp_eval_of_ae_eq_volume hWF.toIsPreBrownianReal ht hf.ae_eq_mk
  have hae_PT : (fun ω ↦ f (W T ω)) =ᵐ[P] fun ω ↦ f₀ (W T ω) :=
    ae_eq_comp_eval_of_ae_eq_volume hWF.toIsPreBrownianReal hT_pos hf.ae_eq_mk
  have hInt₀_T : Integrable (fun ω ↦ f₀ (W T ω)) P := (hInt T).congr hae_PT
  let g : ℝ≥0 → ℝ := fun s ↦ ∫ ω', f (W s ω') ∂P
  have hce := hM.condExp_ae_eq htT.le
  have hcongr_T : P[fun ω ↦ f (W T ω) - g T | ℱ t] =ᵐ[P]
      P[fun ω ↦ f₀ (W T ω) - g T | ℱ t] := by
    refine condExp_congr_ae ?_
    filter_upwards [hae_PT] with ω hω
    rw [hω]
  have hlin : P[fun ω ↦ f₀ (W T ω) - g T | ℱ t] =ᵐ[P]
      P[fun ω ↦ f₀ (W T ω) | ℱ t] - fun _ ↦ g T := by
    have hsub := MeasureTheory.condExp_sub hInt₀_T (integrable_const (g T)) (ℱ t)
    simpa only [Pi.sub_def, condExp_const (ℱ.le t) (g T)] using hsub
  have hmark := condExp_comp_eval_ae_eq_backwardHeatConv hWF hf₀_meas htT hInt₀_T
  filter_upwards [hae_Pt, hce, hcongr_T, hlin, hmark] with ω hωt h1 hcongr h2 h3
  change P[fun ω' ↦ f (W T ω') - g T | ℱ t] ω = f (W t ω) - g t at h1
  change P[fun ω' ↦ f (W T ω') - g T | ℱ t] ω =
    P[fun ω' ↦ f₀ (W T ω') - g T | ℱ t] ω at hcongr
  change P[fun ω' ↦ f₀ (W T ω') - g T | ℱ t] ω = P[fun ω' ↦ f₀ (W T ω') | ℱ t] ω - g T at h2
  change P[fun ω' ↦ f₀ (W T ω') | ℱ t] ω = backwardHeatConv f₀ ((T : ℝ) - t) (W t ω) at h3
  have hdiff : f₀ (W t ω) - g t = backwardHeatConv f₀ ((T : ℝ) - t) (W t ω) - g T := by
    rw [← hωt, ← h1, hcongr, h2, h3]
  linarith

private lemma exists_quadratic_of_martingale_sub_integral_of_continuous
    (hWF : IsFilteredPreBrownianReal ℱ W P)
    {f : ℝ → ℝ} (hf_cont : Continuous f)
    (hInt : ∀ t : ℝ≥0, Integrable (fun ω ↦ f (W t ω)) P)
    (hM : Martingale (fun t ω ↦ f (W t ω) - ∫ ω', f (W t ω') ∂P) ℱ P) :
    ∃ a b c : ℝ, ∀ x : ℝ, f x = a * x ^ 2 + b * x + c := by
  let g : ℝ≥0 → ℝ := fun s ↦ ∫ ω', f (W s ω') ∂P
  have hf_meas : Measurable f := hf_cont.measurable
  have hT_pos : (0 : ℝ≥0) < 2 := by norm_num
  have hInt2 : Integrable f (gaussianReal 0 2) :=
    integrable_gaussianReal_of_integrable_comp_eval hWF.toIsPreBrownianReal hf_meas (hInt 2)
  let u : ℝ → ℝ → ℝ := fun s x ↦ backwardHeatConv f ((2 : ℝ) - s) x
  have hfx_eq : ∀ s ∈ Ioo (0 : ℝ) 2, ∀ x : ℝ,
      f x = u s x - g 2 + g s.toNNReal := by
    intro s hs x
    let s' : ℝ≥0 := s.toNNReal
    have hs'_pos : 0 < s' := Real.toNNReal_pos.mpr hs.1
    have hs'_coe : (s' : ℝ) = s := Real.coe_toNNReal s hs.1.le
    have hs'_lt : s' < 2 := by
      rw [← NNReal.coe_lt_coe, hs'_coe]; exact hs.2
    have haem : AEMeasurable f volume := hf_meas.aemeasurable (μ := volume)
    have hae₀ := condExp_comp_eval_sub_eq_of_martingale_sub hWF haem hInt hM
      hs'_pos hs'_lt
    have hconv_eq : backwardHeatConv (haem.mk f) ((2 : ℝ) - s') =
        backwardHeatConv f ((2 : ℝ) - s') := by
      ext y; simp only [backwardHeatConv_apply]
      exact integral_congr_ae (haem.ae_eq_mk.mono fun z hz ↦ by
        dsimp only; rw [hz])
    have hae : (fun ω ↦ f (W s' ω)) =ᵐ[P]
        fun ω ↦ backwardHeatConv f ((2 : ℝ) - s') (W s' ω) - g 2 + g s' := by
      filter_upwards [hae₀, ae_eq_comp_eval_of_ae_eq_volume hWF.toIsPreBrownianReal hs'_pos
        haem.ae_eq_mk] with ω hω₁ hω₂
      simp only [NNReal.coe_ofNat] at hω₁
      exact (hω₂.trans (by simpa only [g] using hω₁)).trans (by rw [hconv_eq])
    have hcont_rhs : Continuous (fun y ↦ backwardHeatConv f ((2 : ℝ) - s') y - g 2 + g s') :=
      ((continuous_backwardHeatConv_space hT_pos hf_meas hInt2
        (NNReal.coe_pos.mpr hs'_pos) (hs'_coe ▸ hs.2)).sub continuous_const).add continuous_const
    simpa only [u, hs'_coe] using
      eq_of_ae_eq_comp_eval_of_continuous hWF.toIsPreBrownianReal hs'_pos hf_cont hcont_rhs hae x
  have hu_eq : ∀ s ∈ Ioo (0 : ℝ) 2, ∀ x : ℝ, u s x = f x + u s 0 - f 0 := by
    intro s hs x
    have h0 := hfx_eq s hs 0
    have hx := hfx_eq s hs x
    linarith
  have h1_mem : (1 : ℝ) ∈ Ioo (0 : ℝ) 2 := ⟨zero_lt_one, by norm_num⟩
  have hf_eq_u1 : f = fun x ↦ u 1 x - u 1 0 + f 0 := by
    ext x; linarith [hu_eq 1 h1_mem x]
  have hu1_smooth : ContDiff ℝ (⊤ : ℕ∞) (u 1) :=
    contDiff_backwardHeatConv_space hT_pos hf_meas hInt2 zero_lt_one (by norm_num)
  have hf_diff : Differentiable ℝ f := by
    rw [hf_eq_u1]
    exact ((hu1_smooth.differentiable (by simp)).sub_const _).add_const _
  have hf'_diff : Differentiable ℝ (deriv f) := by
    have hderiv_f : deriv f = deriv (u 1) := by
      ext x
      rw [hf_eq_u1]
      exact (((hu1_smooth.differentiable (by simp) x).hasDerivAt.sub_const _).add_const _).deriv
    rw [hderiv_f]
    exact differentiable_deriv_backwardHeatConv_space hT_pos hf_meas hInt2 zero_lt_one (by norm_num)
  let a : ℝ := -deriv (fun s ↦ u s 0) 1
  have h'' : ∀ x : ℝ, deriv (deriv f) x = 2 * a := fun x ↦ by
    have hIoo_nhds : Ioo (0 : ℝ) 2 ∈ 𝓝 (1 : ℝ) := isOpen_Ioo.mem_nhds h1_mem
    have hev_time : (fun s ↦ u s x) =ᶠ[𝓝 (1 : ℝ)] fun s ↦ f x + u s 0 - f 0 := by
      filter_upwards [hIoo_nhds] with s hs using hu_eq s hs x
    have hdiff_u0 : DifferentiableAt ℝ (fun s ↦ u s 0) 1 :=
      differentiableAt_backwardHeatConv_time hT_pos hf_meas hInt2 zero_lt_one (by norm_num) 0
    have hderiv_t : deriv (fun s ↦ u s x) 1 = deriv (fun s ↦ u s 0) 1 := by
      rw [hev_time.deriv_eq]
      exact (((hdiff_u0.hasDerivAt.const_add (f x)).sub_const (f 0))).deriv
    have hderiv_xx : deriv (deriv (u 1)) x = deriv (deriv f) x := by
      have hu1_eq : u 1 = fun y ↦ f y + u 1 0 - f 0 := funext (hu_eq 1 h1_mem)
      have h1 : deriv (u 1) = deriv f := by
        ext y; rw [hu1_eq]
        exact (((hf_diff y).hasDerivAt.add_const _).sub_const _).deriv
      rw [h1]
    have hpde := backwardHeatConv_heat_eq hT_pos hf_meas hInt2 zero_lt_one
      (by norm_num : (1 : ℝ) < 2) x
    change deriv (fun s ↦ u s x) 1 + (1 / 2 : ℝ) * deriv (deriv (u 1)) x = 0 at hpde
    rw [hderiv_t, hderiv_xx] at hpde
    dsimp only [a]; linarith
  obtain ⟨b, c, hbc⟩ := exists_quadratic_of_deriv_deriv_eq_const hf_diff hf'_diff h''
  exact ⟨a, b, c, hbc⟩

private lemma integral_quadratic_comp_eval (hWF : IsFilteredPreBrownianReal ℱ W P)
    (a b c : ℝ) (t : ℝ≥0) :
    ∫ ω, (a * W t ω ^ 2 + b * W t ω + c) ∂P = a * (t : ℝ) + c := by
  have := hWF.isGaussianProcess.isProbabilityMeasure
  have hM₂ := hWF.martingale_sq_sub
  have hsq_sub_int : Integrable (fun ω ↦ W t ω ^ 2 - (t : ℝ)) P := hM₂.integrable t
  have hsq_int : Integrable (fun ω ↦ W t ω ^ 2) P :=
    (hsq_sub_int.add (integrable_const (t : ℝ))).congr (Eventually.of_forall fun ω ↦ by simp)
  have hset := hM₂.setIntegral_eq (show (0 : ℝ≥0) ≤ t from bot_le) MeasurableSet.univ
  simp only [Measure.restrict_univ, NNReal.coe_zero, sub_zero] at hset
  have h0_eq : ∫ ω, W 0 ω ^ 2 ∂P = 0 := by
    have hae : (fun ω ↦ W 0 ω ^ 2) =ᵐ[P] fun _ ↦ (0 : ℝ) := by
      filter_upwards [hWF.eval_zero_ae_eq_zero] with ω hω; simp [hω]
    rw [integral_congr_ae hae, integral_zero]
  have hsq_mean : ∫ ω, W t ω ^ 2 ∂P = (t : ℝ) := by
    have hsub : ∫ ω, (W t ω ^ 2 - (t : ℝ)) ∂P =
        (∫ ω, W t ω ^ 2 ∂P) - (t : ℝ) := by
      rw [integral_sub hsq_int (integrable_const (t : ℝ)), integral_const, probReal_univ, one_smul]
    linarith [hset, h0_eq, hsub]
  have hlin_int : Integrable (fun ω ↦ W t ω) P := hWF.integrable_eval t
  have h1 : Integrable (fun ω ↦ a * W t ω ^ 2 + b * W t ω) P :=
    (hsq_int.const_mul a).add (hlin_int.const_mul b)
  rw [integral_add h1 (integrable_const c),
    integral_add (hsq_int.const_mul a) (hlin_int.const_mul b),
    integral_const_mul, integral_const_mul, integral_const, probReal_univ, one_smul,
    hsq_mean, hWF.integral_eval t]
  ring

private lemma martingale_sub_integral_of_quadratic (hWF : IsFilteredPreBrownianReal ℱ W P)
    {f : ℝ → ℝ} (hSm : ∀ t : ℝ≥0, StronglyMeasurable[ℱ t] (fun ω ↦ f (W t ω))) {a b c : ℝ}
    (hae_eq : f =ᵐ[volume] fun x ↦ a * x ^ 2 + b * x + c) :
    Martingale (fun t ω ↦ f (W t ω) - ∫ ω', f (W t ω') ∂P) ℱ P := by
  have := hWF.isGaussianProcess.isProbabilityMeasure
  let q : ℝ → ℝ := fun x ↦ a * x ^ 2 + b * x + c
  have hM_q : Martingale (fun t ω ↦ q (W t ω) - ∫ ω', q (W t ω') ∂P) ℱ P := by
    have hcomb := (hWF.martingale_sq_sub.smul a).add (hWF.martingale.smul b)
    refine hcomb.congr (fun t ↦ ?_) fun t ↦ Eventually.of_forall fun ω ↦ ?_
    · exact (((by fun_prop : Continuous q).measurable.comp (hWF.adapted t)).sub_const
        _).stronglyMeasurable
    · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, q,
        integral_quadratic_comp_eval hWF a b c t]
      ring
  refine hM_q.congr (fun t ↦ ?_) fun t ↦ ?_
  · exact ((hSm t).measurable.sub_const _).stronglyMeasurable
  · by_cases ht : t = 0
    · subst ht
      have hf0_eq : (fun ω ↦ f (W 0 ω) - ∫ ω', f (W 0 ω') ∂P) =ᵐ[P] fun _ ↦ (0 : ℝ) := by
        rw [integral_comp_eval_zero hWF.toIsPreBrownianReal f]
        filter_upwards [hWF.eval_zero_ae_eq_zero] with ω hω
        simp [hω]
      have hq0_eq : (fun ω ↦ q (W 0 ω) - ∫ ω', q (W 0 ω') ∂P) =ᵐ[P] fun _ ↦ (0 : ℝ) := by
        rw [integral_comp_eval_zero hWF.toIsPreBrownianReal q]
        filter_upwards [hWF.eval_zero_ae_eq_zero] with ω hω
        simp [hω]
      exact hq0_eq.trans hf0_eq.symm
    · have hae_t : (fun ω ↦ f (W t ω)) =ᵐ[P] fun ω ↦ q (W t ω) :=
        ae_eq_comp_eval_of_ae_eq_volume hWF.toIsPreBrownianReal (pos_iff_ne_zero.mpr ht) hae_eq
      rw [integral_congr_ae hae_t]
      filter_upwards [hae_t] with ω hω
      rw [hω]

end Helpers

section MainTheorems

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ}
  {W : ℝ≥0 → Ω → ℝ}

/-- **Exponential-combination characterization of multiplicative Brownian martingale
transformations (`a.e.` forward direction)**: for a filtered pre-Brownian motion `W` relative to
`ℱ` under `P` and a Lebesgue measurable (`AEMeasurable f volume`) strictly positive function
`f : ℝ → ℝ`, if `f(W_t)` is integrable for every `t : ℝ≥0` and `t ↦ f(W_t) / E[f(W_t)]` is an
`ℱ`-martingale, then `f =ᵐ[volume] fun x ↦ a * exp (lam * x) + b * exp (-lam * x)` for constants
`a ≥ 0`, `b ≥ 0`, `lam : ℝ` with `a + b ≠ 0`. -/
theorem ae_eq_exp_comb_of_martingale_div_integral (hWF : IsFilteredPreBrownianReal ℱ W P)
    {f : ℝ → ℝ} (hf : AEMeasurable f volume) (hf_pos : ∀ x : ℝ, 0 < f x)
    (hInt : ∀ t : ℝ≥0, Integrable (fun ω ↦ f (W t ω)) P)
    (hM : Martingale (fun t ω ↦ f (W t ω) / ∫ ω', f (W t ω') ∂P) ℱ P) :
    ∃ a ≥ (0 : ℝ), ∃ b ≥ (0 : ℝ), ∃ lam : ℝ, a + b ≠ 0 ∧
      f =ᵐ[volume] fun x ↦ a * Real.exp (lam * x) + b * Real.exp (-lam * x) := by
  have := hWF.isGaussianProcess.isProbabilityMeasure
  let f₀ : ℝ → ℝ := fun x ↦ if 0 < hf.mk f x then hf.mk f x else 1
  have hf₀_meas : Measurable f₀ :=
    Measurable.ite (measurableSet_lt measurable_const hf.measurable_mk)
      hf.measurable_mk measurable_const
  have hf₀_pos : ∀ x : ℝ, 0 < f₀ x := fun x ↦ by
    dsimp only [f₀]; split_ifs with h
    · exact h
    · exact zero_lt_one
  have hae_f₀ : f =ᵐ[volume] f₀ := by
    refine hf.ae_eq_mk.mono fun x hx ↦ ?_
    dsimp only [f₀]
    split_ifs with hlt
    · exact hx
    · exact absurd (hx ▸ hf_pos x) hlt
  let g : ℝ≥0 → ℝ := fun s ↦ ∫ ω', f (W s ω') ∂P
  have hg_pos : ∀ s : ℝ≥0, 0 < g s := fun s ↦
    integral_comp_eval_pos hWF.toIsPreBrownianReal hf_pos (hInt s)
  have hT_pos : (0 : ℝ≥0) < 2 := by norm_num
  have hInt₀_2 : Integrable (fun ω ↦ f₀ (W 2 ω)) P :=
    (hInt 2).congr (ae_eq_comp_eval_of_ae_eq_volume hWF.toIsPreBrownianReal (by norm_num) hae_f₀)
  have hInt2 : Integrable f₀ (gaussianReal 0 2) :=
    integrable_gaussianReal_of_integrable_comp_eval hWF.toIsPreBrownianReal hf₀_meas hInt₀_2
  let f' : ℝ → ℝ := fun x ↦ (g 1 / g 2) * backwardHeatConv f₀ ((2 : ℝ) - 1) x
  have hf'_cont : Continuous f' :=
    continuous_const.mul (continuous_backwardHeatConv_space hT_pos hf₀_meas hInt2 zero_lt_one
      (by norm_num))
  have hf'_pos : ∀ x : ℝ, 0 < f' x := fun x ↦
    mul_pos (div_pos (hg_pos 1) (hg_pos 2))
      (backwardHeatConv_pos hT_pos hf₀_meas hInt2 hf₀_pos zero_lt_one (by norm_num) x)
  have hae_P1 := condExp_comp_eval_eq_of_martingale_div hWF hf hf_pos hInt hM zero_lt_one
    (by norm_num : (1 : ℝ≥0) < 2)
  have hae_vol₀ : f₀ =ᵐ[volume] f' :=
    ae_eq_volume_of_ae_eq_comp_eval hWF.toIsPreBrownianReal zero_lt_one hf₀_meas
      hf'_cont.measurable hae_P1
  have hae_vol : f =ᵐ[volume] f' := hae_f₀.trans hae_vol₀
  have hf'_int : ∀ t : ℝ≥0, Integrable (fun ω ↦ f' (W t ω)) P := fun t ↦ by
    by_cases ht : t = 0
    · subst ht; exact integrable_comp_eval_zero hWF.toIsPreBrownianReal f'
    · exact (hInt t).congr
        (ae_eq_comp_eval_of_ae_eq_volume hWF.toIsPreBrownianReal (pos_iff_ne_zero.mpr ht) hae_vol)
  have hM' : Martingale (fun t ω ↦ f' (W t ω) / ∫ ω', f' (W t ω') ∂P) ℱ P := by
    refine hM.congr (fun t ↦ ?_) fun t ↦ ?_
    · exact ((hf'_cont.measurable.comp (hWF.adapted t)).div_const _).stronglyMeasurable
    · by_cases ht : t = 0
      · subst ht
        have hf0_eq : (fun ω ↦ f (W 0 ω) / ∫ ω', f (W 0 ω') ∂P) =ᵐ[P] fun _ ↦ (1 : ℝ) := by
          rw [integral_comp_eval_zero hWF.toIsPreBrownianReal f]
          filter_upwards [hWF.eval_zero_ae_eq_zero] with ω hω
          simp [hω, div_self (hf_pos 0).ne']
        have hf'0_eq : (fun ω ↦ f' (W 0 ω) / ∫ ω', f' (W 0 ω') ∂P) =ᵐ[P] fun _ ↦ (1 : ℝ) := by
          rw [integral_comp_eval_zero hWF.toIsPreBrownianReal f']
          filter_upwards [hWF.eval_zero_ae_eq_zero] with ω hω
          simp [hω, div_self (hf'_pos 0).ne']
        exact hf0_eq.trans hf'0_eq.symm
      · have hae_t : (fun ω ↦ f (W t ω)) =ᵐ[P] fun ω ↦ f' (W t ω) :=
          ae_eq_comp_eval_of_ae_eq_volume hWF.toIsPreBrownianReal
            (pos_iff_ne_zero.mpr ht) hae_vol
        rw [integral_congr_ae hae_t]
        filter_upwards [hae_t] with ω hω
        rw [hω]
  obtain ⟨a, ha, b, hb, lam, hab, hf'eq⟩ :=
    exists_exp_comb_of_martingale_div_integral_of_continuous hWF hf'_cont hf'_pos hf'_int hM'
  exact ⟨a, ha, b, hb, lam, hab, hae_vol.trans (Eventually.of_forall hf'eq)⟩

/-- **Exponential-combination characterization of multiplicative Brownian martingale
transformations (right-continuous version)**: for a Brownian motion `W` relative to `ℱ` under `P`
and a Lebesgue measurable (`AEMeasurable f volume`) strictly positive function `f : ℝ → ℝ`, `f(W_t)`
is integrable for every `t : ℝ≥0` and `t ↦ f(W_t) / E[f(W_t)]` is a `P`-almost surely
right-continuous `ℱ`-martingale if and only if `f x = a * exp (lam * x) + b * exp (-lam * x)`
everywhere for constants `a ≥ 0`, `b ≥ 0`, `lam : ℝ` with `a + b ≠ 0`. -/
theorem martingale_div_integral_and_ae_isRightContinuous_iff
    (hW : IsBrownianReal W P) (hWF : IsFilteredPreBrownianReal ℱ W P)
    {f : ℝ → ℝ} (hf : AEMeasurable f volume) (hf_pos : ∀ x : ℝ, 0 < f x) :
    ((∀ t : ℝ≥0, Integrable (fun ω ↦ f (W t ω)) P) ∧
      Martingale (fun t ω ↦ f (W t ω) / ∫ ω', f (W t ω') ∂P) ℱ P ∧
      (∀ᵐ ω ∂P, IsRightContinuous (fun t : ℝ≥0 ↦ f (W t ω) / ∫ ω', f (W t ω') ∂P))) ↔
    ∃ a ≥ (0 : ℝ), ∃ b ≥ (0 : ℝ), ∃ lam : ℝ, a + b ≠ 0 ∧
      ∀ x : ℝ, f x = a * Real.exp (lam * x) + b * Real.exp (-lam * x) := by
  constructor
  · rintro ⟨hInt, hM, hrc⟩
    let g : ℝ≥0 → ℝ := fun s ↦ ∫ ω', f (W s ω') ∂P
    have hg_pos : ∀ s : ℝ≥0, 0 < g s := fun s ↦
      integral_comp_eval_pos hWF.toIsPreBrownianReal hf_pos (hInt s)
    have hf_rc : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, 0 < t →
        ContinuousWithinAt (fun s : ℝ≥0 ↦ f (W s ω)) (Set.Ioi t) t := by
      filter_upwards [hrc] with ω hω_rc t ht
      have hg_cont : ContinuousAt g t :=
        continuousAt_integral_comp_eval hWF.toIsPreBrownianReal hf hInt ht
      have hmul := (hω_rc t).mul hg_cont.continuousWithinAt
      refine hmul.congr (fun s _ ↦ ?_) ?_
      · simp only [Pi.mul_apply]; rw [div_mul_cancel₀ _ (hg_pos s).ne']
      · simp only [Pi.mul_apply]; rw [div_mul_cancel₀ _ (hg_pos t).ne']
    obtain ⟨a, ha, b, hb, lam, hab, hae_vol⟩ :=
      ae_eq_exp_comb_of_martingale_div_integral hWF hf hf_pos hInt hM
    have hcont_rhs : Continuous (fun x : ℝ ↦ a * Real.exp (lam * x) + b * Real.exp (-lam * x)) :=
      by fun_prop
    exact ⟨a, ha, b, hb, lam, hab,
      eq_of_ae_eq_of_ae_rightContinuous_comp_pos hW hcont_rhs hae_vol hf_rc⟩
  · rintro ⟨a, ha, b, hb, lam, hab, hfeq⟩
    have hf_cont : Continuous f := by
      rw [show f = fun x ↦ a * Real.exp (lam * x) + b * Real.exp (-lam * x) from funext hfeq]
      fun_prop
    have hae_eq : f =ᵐ[volume] fun x ↦ a * Real.exp (lam * x) + b * Real.exp (-lam * x) :=
      Eventually.of_forall hfeq
    obtain ⟨hInt, hM⟩ := martingale_div_integral_of_exp_comb hWF
      (fun t ↦ (hf_cont.measurable.comp (hWF.adapted t)).stronglyMeasurable)
      hf_pos ha hb hab hae_eq
    refine ⟨hInt, hM, ?_⟩
    have hg_cont : Continuous (fun t : ℝ≥0 ↦ ∫ ω', f (W t ω') ∂P) := by
      have hg_eq : (fun t : ℝ≥0 ↦ ∫ ω', f (W t ω') ∂P) =
          fun t : ℝ≥0 ↦ (a + b) * Real.exp (lam ^ 2 * (t : ℝ) / 2) := by
        ext t
        have h1 : (fun ω ↦ Real.exp (lam * W t ω)) =
            fun ω ↦ Real.exp (lam ^ 2 * (t : ℝ) / 2) * exponentialMartingale lam W t ω := by
          ext ω; rw [exponentialMartingale_def, ← Real.exp_add]; ring_nf
        have h2 : (fun ω ↦ Real.exp (-lam * W t ω)) =
            fun ω ↦ Real.exp (lam ^ 2 * (t : ℝ) / 2) * exponentialMartingale (-lam) W t ω := by
          ext ω; rw [exponentialMartingale_def, ← Real.exp_add]; ring_nf
        have hia := (hWF.toIsPreBrownianReal.integrable_exp_mul_eval lam t).const_mul a
        have hib : Integrable (fun ω ↦ b * Real.exp (-lam * W t ω)) P := by
          simpa only [neg_mul] using
            (hWF.toIsPreBrownianReal.integrable_exp_mul_eval (-lam) t).const_mul b
        simp_rw [hfeq]
        rw [integral_add hia hib, integral_const_mul, integral_const_mul, h1, h2,
          integral_const_mul, integral_const_mul,
          hWF.toIsPreBrownianReal.integral_exponentialMartingale,
          hWF.toIsPreBrownianReal.integral_exponentialMartingale]
        ring
      rw [hg_eq]
      fun_prop
    have hg_ne : ∀ t : ℝ≥0, ∫ ω', f (W t ω') ∂P ≠ 0 := fun t ↦
      (integral_comp_eval_pos hWF.toIsPreBrownianReal hf_pos (hInt t)).ne'
    filter_upwards [hW.cont] with ω hω_cont
    exact ((hf_cont.comp hω_cont).div hg_cont hg_ne).isRightContinuous

/-- **Exponential-combination characterization of multiplicative Brownian martingale
transformations (`a.e.` version on a complete filtration)**: if every `P`-null set is
`ℱ t`-measurable for all `t : ℝ≥0`, `W` is a filtered pre-Brownian motion relative to `ℱ` under `P`,
and `f : ℝ → ℝ` is Lebesgue measurable (`AEMeasurable f volume`) and strictly positive, then
`f(W_t)` is integrable for every `t : ℝ≥0` and `t ↦ f(W_t) / E[f(W_t)]` is an `ℱ`-martingale if
and only if `f =ᵐ[volume] fun x ↦ a * exp (lam * x) + b * exp (-lam * x)` for constants `a ≥ 0`,
`b ≥ 0`, `lam : ℝ` with `a + b ≠ 0`. -/
theorem martingale_div_integral_iff_ae_eq_of_complete
    (hWF : IsFilteredPreBrownianReal ℱ W P)
    (hℱ : ∀ (t : ℝ≥0) (s : Set Ω), P s = 0 → MeasurableSet[ℱ t] s)
    {f : ℝ → ℝ} (hf : AEMeasurable f volume) (hf_pos : ∀ x : ℝ, 0 < f x) :
    ((∀ t : ℝ≥0, Integrable (fun ω ↦ f (W t ω)) P) ∧
      Martingale (fun t ω ↦ f (W t ω) / ∫ ω', f (W t ω') ∂P) ℱ P) ↔
    ∃ a ≥ (0 : ℝ), ∃ b ≥ (0 : ℝ), ∃ lam : ℝ, a + b ≠ 0 ∧
      f =ᵐ[volume] fun x ↦ a * Real.exp (lam * x) + b * Real.exp (-lam * x) := by
  constructor
  · rintro ⟨hInt, hM⟩
    exact ae_eq_exp_comb_of_martingale_div_integral hWF hf hf_pos hInt hM
  · rintro ⟨a, ha, b, hb, lam, hab, hae_eq⟩
    exact martingale_div_integral_of_exp_comb hWF
      (stronglyMeasurable_comp_eval_of_complete hWF hℱ hf) hf_pos ha hb hab hae_eq

/-- **Exponential-combination characterization of multiplicative Brownian martingale
transformations (`a.e.` version on an arbitrary filtration)**: for a filtered pre-Brownian motion
`W` relative to `ℱ` under `P` (not necessarily augmented with `P`-null sets) and a Borel
measurable strictly positive function `f : ℝ → ℝ`, `f(W_t)` is integrable for every `t : ℝ≥0` and
`t ↦ f(W_t) / E[f(W_t)]` is an `ℱ`-martingale if and only if
`f =ᵐ[volume] fun x ↦ a * exp (lam * x) + b * exp (-lam * x)` for constants `a ≥ 0`, `b ≥ 0`,
`lam : ℝ` with `a + b ≠ 0`. -/
theorem martingale_div_integral_iff_ae_eq (hWF : IsFilteredPreBrownianReal ℱ W P)
    {f : ℝ → ℝ} (hf : Measurable f) (hf_pos : ∀ x : ℝ, 0 < f x) :
    ((∀ t : ℝ≥0, Integrable (fun ω ↦ f (W t ω)) P) ∧
      Martingale (fun t ω ↦ f (W t ω) / ∫ ω', f (W t ω') ∂P) ℱ P) ↔
    ∃ a ≥ (0 : ℝ), ∃ b ≥ (0 : ℝ), ∃ lam : ℝ, a + b ≠ 0 ∧
      f =ᵐ[volume] fun x ↦ a * Real.exp (lam * x) + b * Real.exp (-lam * x) := by
  constructor
  · rintro ⟨hInt, hM⟩
    exact ae_eq_exp_comb_of_martingale_div_integral hWF hf.aemeasurable hf_pos hInt hM
  · rintro ⟨a, ha, b, hb, lam, hab, hae_eq⟩
    exact martingale_div_integral_of_exp_comb hWF
      (fun t ↦ (hf.comp (hWF.adapted t)).stronglyMeasurable) hf_pos ha hb hab hae_eq

/-- **Quadratic characterization of additive centered Brownian martingale transformations (`a.e.`
forward direction)**: for a filtered pre-Brownian motion `W` relative to `ℱ` under `P` and a
Lebesgue measurable (`AEMeasurable f volume`) function `f : ℝ → ℝ` with `f(W_t)` integrable for all
`t : ℝ≥0`, if `t ↦ f(W_t) - E[f(W_t)]` is an `ℱ`-martingale, then
`f =ᵐ[volume] fun x ↦ a * x ^ 2 + b * x + c` for constants `a, b, c : ℝ`. -/
theorem ae_eq_quadratic_of_martingale_sub_integral (hWF : IsFilteredPreBrownianReal ℱ W P)
    {f : ℝ → ℝ} (hf : AEMeasurable f volume) (hInt : ∀ t : ℝ≥0, Integrable (fun ω ↦ f (W t ω)) P)
    (hM : Martingale (fun t ω ↦ f (W t ω) - ∫ ω', f (W t ω') ∂P) ℱ P) :
    ∃ a b c : ℝ, f =ᵐ[volume] fun x ↦ a * x ^ 2 + b * x + c := by
  have := hWF.isGaussianProcess.isProbabilityMeasure
  let f₀ : ℝ → ℝ := hf.mk f
  have hf₀_meas : Measurable f₀ := hf.measurable_mk
  have hae_f₀ : f =ᵐ[volume] f₀ := hf.ae_eq_mk
  let g : ℝ≥0 → ℝ := fun s ↦ ∫ ω', f (W s ω') ∂P
  have hT_pos : (0 : ℝ≥0) < 2 := by norm_num
  have hInt₀_2 : Integrable (fun ω ↦ f₀ (W 2 ω)) P :=
    (hInt 2).congr (ae_eq_comp_eval_of_ae_eq_volume hWF.toIsPreBrownianReal (by norm_num) hae_f₀)
  have hInt2 : Integrable f₀ (gaussianReal 0 2) :=
    integrable_gaussianReal_of_integrable_comp_eval hWF.toIsPreBrownianReal hf₀_meas hInt₀_2
  let f' : ℝ → ℝ := fun x ↦ backwardHeatConv f₀ ((2 : ℝ) - 1) x - g 2 + g 1
  have hf'_cont : Continuous f' :=
    ((continuous_backwardHeatConv_space hT_pos hf₀_meas hInt2 zero_lt_one
      (by norm_num)).sub continuous_const).add continuous_const
  have hae_P1 := condExp_comp_eval_sub_eq_of_martingale_sub hWF hf hInt hM zero_lt_one
    (by norm_num : (1 : ℝ≥0) < 2)
  have hae_vol₀ : f₀ =ᵐ[volume] f' :=
    ae_eq_volume_of_ae_eq_comp_eval hWF.toIsPreBrownianReal zero_lt_one hf₀_meas
      hf'_cont.measurable hae_P1
  have hae_vol : f =ᵐ[volume] f' := hae_f₀.trans hae_vol₀
  have hf'_int : ∀ t : ℝ≥0, Integrable (fun ω ↦ f' (W t ω)) P := fun t ↦ by
    by_cases ht : t = 0
    · subst ht; exact integrable_comp_eval_zero hWF.toIsPreBrownianReal f'
    · exact (hInt t).congr
        (ae_eq_comp_eval_of_ae_eq_volume hWF.toIsPreBrownianReal (pos_iff_ne_zero.mpr ht) hae_vol)
  have hM' : Martingale (fun t ω ↦ f' (W t ω) - ∫ ω', f' (W t ω') ∂P) ℱ P := by
    refine hM.congr (fun t ↦ ?_) fun t ↦ ?_
    · exact ((hf'_cont.measurable.comp (hWF.adapted t)).sub_const _).stronglyMeasurable
    · by_cases ht : t = 0
      · subst ht
        have hf0_eq : (fun ω ↦ f (W 0 ω) - ∫ ω', f (W 0 ω') ∂P) =ᵐ[P] fun _ ↦ (0 : ℝ) := by
          rw [integral_comp_eval_zero hWF.toIsPreBrownianReal f]
          filter_upwards [hWF.eval_zero_ae_eq_zero] with ω hω
          simp [hω]
        have hf'0_eq : (fun ω ↦ f' (W 0 ω) - ∫ ω', f' (W 0 ω') ∂P) =ᵐ[P] fun _ ↦ (0 : ℝ) := by
          rw [integral_comp_eval_zero hWF.toIsPreBrownianReal f']
          filter_upwards [hWF.eval_zero_ae_eq_zero] with ω hω
          simp [hω]
        exact hf0_eq.trans hf'0_eq.symm
      · have hae_t : (fun ω ↦ f (W t ω)) =ᵐ[P] fun ω ↦ f' (W t ω) :=
          ae_eq_comp_eval_of_ae_eq_volume hWF.toIsPreBrownianReal
            (pos_iff_ne_zero.mpr ht) hae_vol
        rw [integral_congr_ae hae_t]
        filter_upwards [hae_t] with ω hω
        rw [hω]
  obtain ⟨a, b, c, hf'eq⟩ :=
    exists_quadratic_of_martingale_sub_integral_of_continuous hWF hf'_cont hf'_int hM'
  exact ⟨a, b, c, hae_vol.trans (Eventually.of_forall hf'eq)⟩

/-- **Quadratic characterization of additive centered Brownian martingale transformations
(right-continuous version)**: for a Brownian motion `W` relative to `ℱ` under `P` and a Lebesgue
measurable (`AEMeasurable f volume`) function `f : ℝ → ℝ` with `f(W_t)` integrable for all
`t : ℝ≥0`, the process `t ↦ f(W_t) - E[f(W_t)]` is a `P`-almost surely right-continuous
`ℱ`-martingale if and only if `f x = a * x ^ 2 + b * x + c` everywhere for constants
`a, b, c : ℝ`. -/
theorem martingale_sub_integral_and_ae_isRightContinuous_iff
    (hW : IsBrownianReal W P) (hWF : IsFilteredPreBrownianReal ℱ W P)
    {f : ℝ → ℝ} (hf : AEMeasurable f volume)
    (hInt : ∀ t : ℝ≥0, Integrable (fun ω ↦ f (W t ω)) P) :
    (Martingale (fun t ω ↦ f (W t ω) - ∫ ω', f (W t ω') ∂P) ℱ P ∧
      (∀ᵐ ω ∂P, IsRightContinuous (fun t : ℝ≥0 ↦ f (W t ω) - ∫ ω', f (W t ω') ∂P))) ↔
    ∃ a b c : ℝ, ∀ x : ℝ, f x = a * x ^ 2 + b * x + c := by
  constructor
  · rintro ⟨hM, hrc⟩
    let g : ℝ≥0 → ℝ := fun s ↦ ∫ ω', f (W s ω') ∂P
    have hf_rc : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, 0 < t →
        ContinuousWithinAt (fun s : ℝ≥0 ↦ f (W s ω)) (Set.Ioi t) t := by
      filter_upwards [hrc] with ω hω_rc t ht
      have hg_cont : ContinuousAt g t :=
        continuousAt_integral_comp_eval hWF.toIsPreBrownianReal hf hInt ht
      have hadd := (hω_rc t).add hg_cont.continuousWithinAt
      refine hadd.congr (fun s _ ↦ ?_) ?_
      · simp only [Pi.add_apply]; ring
      · simp only [Pi.add_apply]; ring
    obtain ⟨a, b, c, hae_vol⟩ := ae_eq_quadratic_of_martingale_sub_integral hWF hf hInt hM
    have hcont_rhs : Continuous (fun x : ℝ ↦ a * x ^ 2 + b * x + c) := by fun_prop
    exact ⟨a, b, c, eq_of_ae_eq_of_ae_rightContinuous_comp_pos hW hcont_rhs hae_vol hf_rc⟩
  · rintro ⟨a, b, c, hfeq⟩
    have hf_cont : Continuous f := by
      rw [show f = fun x ↦ a * x ^ 2 + b * x + c from funext hfeq]
      fun_prop
    have hae_eq : f =ᵐ[volume] fun x ↦ a * x ^ 2 + b * x + c := Eventually.of_forall hfeq
    refine ⟨martingale_sub_integral_of_quadratic hWF
      (fun t ↦ (hf_cont.measurable.comp (hWF.adapted t)).stronglyMeasurable) hae_eq, ?_⟩
    have hg_cont : Continuous (fun t : ℝ≥0 ↦ ∫ ω', f (W t ω') ∂P) := by
      have hg_eq : (fun t : ℝ≥0 ↦ ∫ ω', f (W t ω') ∂P) = fun t : ℝ≥0 ↦ a * (t : ℝ) + c := by
        ext t
        simp_rw [hfeq]
        exact integral_quadratic_comp_eval hWF a b c t
      rw [hg_eq]
      fun_prop
    filter_upwards [hW.cont] with ω hω_cont
    exact ((hf_cont.comp hω_cont).sub hg_cont).isRightContinuous

/-- **Quadratic characterization of additive centered Brownian martingale transformations (`a.e.`
version on a complete filtration)**: if every `P`-null set is `ℱ t`-measurable for all `t : ℝ≥0`,
`W` is a filtered pre-Brownian motion relative to `ℱ` under `P`, and `f : ℝ → ℝ` is Lebesgue
measurable (`AEMeasurable f volume`) with `f(W_t)` integrable for all `t : ℝ≥0`, then
`t ↦ f(W_t) - E[f(W_t)]` is an `ℱ`-martingale if and only if
`f =ᵐ[volume] fun x ↦ a * x ^ 2 + b * x + c` for constants `a, b, c : ℝ`. -/
theorem martingale_sub_integral_iff_ae_eq_of_complete
    (hWF : IsFilteredPreBrownianReal ℱ W P)
    (hℱ : ∀ (t : ℝ≥0) (s : Set Ω), P s = 0 → MeasurableSet[ℱ t] s)
    {f : ℝ → ℝ} (hf : AEMeasurable f volume)
    (hInt : ∀ t : ℝ≥0, Integrable (fun ω ↦ f (W t ω)) P) :
    Martingale (fun t ω ↦ f (W t ω) - ∫ ω', f (W t ω') ∂P) ℱ P ↔
    ∃ a b c : ℝ, f =ᵐ[volume] fun x ↦ a * x ^ 2 + b * x + c := by
  constructor
  · exact ae_eq_quadratic_of_martingale_sub_integral hWF hf hInt
  · rintro ⟨a, b, c, hae_eq⟩
    exact martingale_sub_integral_of_quadratic hWF
      (stronglyMeasurable_comp_eval_of_complete hWF hℱ hf) hae_eq

/-- **Quadratic characterization of additive centered Brownian martingale transformations (`a.e.`
version on an arbitrary filtration)**: for a filtered pre-Brownian motion `W` relative to `ℱ` under
`P` (not necessarily augmented with `P`-null sets) and a Borel measurable function `f : ℝ → ℝ` with
`f(W_t)` integrable for all `t : ℝ≥0`, the process `t ↦ f(W_t) - E[f(W_t)]` is an `ℱ`-martingale
if and only if `f =ᵐ[volume] fun x ↦ a * x ^ 2 + b * x + c` for constants `a, b, c : ℝ`. -/
theorem martingale_sub_integral_iff_ae_eq (hWF : IsFilteredPreBrownianReal ℱ W P)
    {f : ℝ → ℝ} (hf : Measurable f) (hInt : ∀ t : ℝ≥0, Integrable (fun ω ↦ f (W t ω)) P) :
    Martingale (fun t ω ↦ f (W t ω) - ∫ ω', f (W t ω') ∂P) ℱ P ↔
    ∃ a b c : ℝ, f =ᵐ[volume] fun x ↦ a * x ^ 2 + b * x + c := by
  constructor
  · exact ae_eq_quadratic_of_martingale_sub_integral hWF hf.aemeasurable hInt
  · rintro ⟨a, b, c, hae_eq⟩
    exact martingale_sub_integral_of_quadratic hWF
      (fun t ↦ (hf.comp (hWF.adapted t)).stronglyMeasurable) hae_eq

/-- **Affine characterization of right-continuous Brownian martingale transformations**: if `W` is
a Brownian motion relative to `ℱ` under `P` and `t ↦ f(W_t)` is a `P`-almost surely
right-continuous `ℱ`-martingale (with no prior measurability hypothesis on `f : ℝ → ℝ`), then
there exist constants `b, c : ℝ` such that `f x = b * x + c` for all `x : ℝ`. -/
theorem eq_affine_of_martingale_and_ae_isRightContinuous
    (hW : IsBrownianReal W P) (hWF : IsFilteredPreBrownianReal ℱ W P)
    {f : ℝ → ℝ} (hM : Martingale (fun t ω ↦ f (W t ω)) ℱ P)
    (hrc : ∀ᵐ ω ∂P, IsRightContinuous (fun t : ℝ≥0 ↦ f (W t ω))) :
    ∃ b c : ℝ, ∀ x : ℝ, f x = b * x + c := by
  have := hW.isGaussianProcess.isProbabilityMeasure
  have hf_meas : Measurable f := measurable_of_ae_isRightContinuous_comp hW hrc
  have hInt : ∀ t : ℝ≥0, Integrable (fun ω ↦ f (W t ω)) P := fun t ↦ hM.integrable t
  have hg_const : ∀ t : ℝ≥0, ∫ ω', f (W t ω') ∂P = ∫ ω', f (W 0 ω') ∂P := fun t ↦ by
    have hset := hM.setIntegral_eq (show (0 : ℝ≥0) ≤ t from bot_le) MeasurableSet.univ
    simpa only [Measure.restrict_univ] using hset.symm
  have hM_sub : Martingale (fun t ω ↦ f (W t ω) - ∫ ω', f (W t ω') ∂P) ℱ P := by
    refine (hM.sub (martingale_const ℱ P (∫ ω', f (W 0 ω') ∂P))).congr
      (fun t ↦ ((hf_meas.comp (hWF.adapted t)).sub_const _).stronglyMeasurable)
      fun t ↦ Eventually.of_forall fun ω ↦ ?_
    simp only [Pi.sub_apply, hg_const t]
  have hrc_sub : ∀ᵐ ω ∂P, IsRightContinuous (fun t : ℝ≥0 ↦ f (W t ω) - ∫ ω', f (W t ω') ∂P) := by
    filter_upwards [hrc] with ω hω
    intro t
    have hsub := (hω t).sub_const (∫ ω', f (W 0 ω') ∂P)
    change ContinuousWithinAt (fun s : ℝ≥0 ↦ f (W s ω) - ∫ ω', f (W 0 ω') ∂P) (Set.Ioi t) t
      at hsub
    simpa only [hg_const] using hsub
  obtain ⟨a, b, c, hfeq⟩ :=
    (martingale_sub_integral_and_ae_isRightContinuous_iff hW hWF hf_meas.aemeasurable hInt).mp
      ⟨hM_sub, hrc_sub⟩
  have h1_eq : ∫ ω', f (W 1 ω') ∂P = a * ((1 : ℝ≥0) : ℝ) + c := by
    simp_rw [hfeq]; exact integral_quadratic_comp_eval hWF a b c 1
  have h0_eq : ∫ ω', f (W 0 ω') ∂P = a * ((0 : ℝ≥0) : ℝ) + c := by
    simp_rw [hfeq]; exact integral_quadratic_comp_eval hWF a b c 0
  have ha0 : a = 0 := by
    have h01 := hg_const 1
    rw [h1_eq, h0_eq, NNReal.coe_one, NNReal.coe_zero] at h01
    linarith
  refine ⟨b, c, fun x ↦ ?_⟩
  rw [hfeq x, ha0]; ring

/-- **Affine characterization of measurable Brownian martingale transformations (`a.e.` version)**:
if `W` is a filtered pre-Brownian motion relative to `ℱ` under `P`, `f : ℝ → ℝ` is Lebesgue
measurable (`AEMeasurable f volume`), and `t ↦ f(W_t)` is an `ℱ`-martingale, then there exist
constants `b, c : ℝ` such that `f =ᵐ[volume] fun x ↦ b * x + c`. -/
theorem ae_eq_affine_of_martingale
    (hWF : IsFilteredPreBrownianReal ℱ W P) {f : ℝ → ℝ} (hf : AEMeasurable f volume)
    (hM : Martingale (fun t ω ↦ f (W t ω)) ℱ P) :
    ∃ b c : ℝ, f =ᵐ[volume] fun x : ℝ ↦ b * x + c := by
  have := hWF.isGaussianProcess.isProbabilityMeasure
  let f₀ : ℝ → ℝ := hf.mk f
  have hf₀_meas : Measurable f₀ := hf.measurable_mk
  have hae_f : f =ᵐ[volume] f₀ := hf.ae_eq_mk
  have hf₀_int : ∀ t : ℝ≥0, Integrable (fun ω ↦ f₀ (W t ω)) P := fun t ↦ by
    by_cases ht : t = 0
    · subst ht; exact integrable_comp_eval_zero hWF.toIsPreBrownianReal f₀
    · exact (hM.integrable t).congr
        (ae_eq_comp_eval_of_ae_eq_volume hWF.toIsPreBrownianReal (pos_iff_ne_zero.mpr ht) hae_f)
  have hg_const : ∀ t : ℝ≥0, ∫ ω', f (W t ω') ∂P = ∫ ω', f (W 0 ω') ∂P := fun t ↦ by
    have hset := hM.setIntegral_eq (show (0 : ℝ≥0) ≤ t from bot_le) MeasurableSet.univ
    simpa only [Measure.restrict_univ] using hset.symm
  have hM_sub : Martingale (fun t ω ↦ f₀ (W t ω) - ∫ ω', f₀ (W t ω') ∂P) ℱ P := by
    have hM_f_sub := hM.sub (martingale_const ℱ P (∫ ω', f (W 0 ω') ∂P))
    refine hM_f_sub.congr
      (fun t ↦ ((hf₀_meas.comp (hWF.adapted t)).sub_const _).stronglyMeasurable)
      fun t ↦ ?_
    by_cases ht : t = 0
    · subst ht
      have hf_eq : (fun ω ↦ f (W 0 ω) - ∫ ω', f (W 0 ω') ∂P) =ᵐ[P] fun _ ↦ (0 : ℝ) := by
        rw [integral_comp_eval_zero hWF.toIsPreBrownianReal f]
        filter_upwards [hWF.eval_zero_ae_eq_zero] with ω hω
        simp [hω]
      have hf₀_eq : (fun ω ↦ f₀ (W 0 ω) - ∫ ω', f₀ (W 0 ω') ∂P) =ᵐ[P] fun _ ↦ (0 : ℝ) := by
        rw [integral_comp_eval_zero hWF.toIsPreBrownianReal f₀]
        filter_upwards [hWF.eval_zero_ae_eq_zero] with ω hω
        simp [hω]
      exact hf_eq.trans hf₀_eq.symm
    · have hae_t : (fun ω ↦ f (W t ω)) =ᵐ[P] fun ω ↦ f₀ (W t ω) :=
        ae_eq_comp_eval_of_ae_eq_volume hWF.toIsPreBrownianReal (pos_iff_ne_zero.mpr ht) hae_f
      rw [integral_congr_ae hae_t.symm]
      filter_upwards [hae_t] with ω hω
      simp only [Pi.sub_apply, hg_const t, hω]
  obtain ⟨a, b, c, hf₀_eq⟩ := (martingale_sub_integral_iff_ae_eq hWF hf₀_meas hf₀_int).mp hM_sub
  have hae_q : f =ᵐ[volume] fun x ↦ a * x ^ 2 + b * x + c := hae_f.trans hf₀_eq
  have h1_eq : ∫ ω', f (W 1 ω') ∂P = a * ((1 : ℝ≥0) : ℝ) + c := by
    have hae1 : (fun ω ↦ f (W 1 ω)) =ᵐ[P] fun ω ↦ a * W 1 ω ^ 2 + b * W 1 ω + c :=
      ae_eq_comp_eval_of_ae_eq_volume hWF.toIsPreBrownianReal zero_lt_one hae_q
    rw [integral_congr_ae hae1]
    exact integral_quadratic_comp_eval hWF a b c 1
  have h2_eq : ∫ ω', f (W 2 ω') ∂P = a * ((2 : ℝ≥0) : ℝ) + c := by
    have hae2 : (fun ω ↦ f (W 2 ω)) =ᵐ[P] fun ω ↦ a * W 2 ω ^ 2 + b * W 2 ω + c :=
      ae_eq_comp_eval_of_ae_eq_volume hWF.toIsPreBrownianReal (by norm_num) hae_q
    rw [integral_congr_ae hae2]
    exact integral_quadratic_comp_eval hWF a b c 2
  have h12 : ∫ ω', f (W 1 ω') ∂P = ∫ ω', f (W 2 ω') ∂P := by
    have hset := hM.setIntegral_eq (by norm_num : (1 : ℝ≥0) ≤ 2) MeasurableSet.univ
    simpa only [Measure.restrict_univ] using hset
  have ha0 : a = 0 := by
    rw [h1_eq, h2_eq, NNReal.coe_one, NNReal.coe_ofNat] at h12
    linarith
  refine ⟨b, c, ?_⟩
  filter_upwards [hae_q] with x hx
  rw [hx, ha0]; ring

end MainTheorems



section ErratumAndWitnesses

open ProbabilityTheory TauCeti.Probability TauCeti.Probability.IsFilteredPreBrownianReal

/-- **Sharpness counterexample on standard Wiener space**: on `ℕ → C(unitInterval, ℝ)` with
`stdWienerInfinitePi` and `gluedWienerProcess`, `f(x) = Real.exp x` is measurable and strictly
positive, `f(W_t)` is integrable for every `t : ℝ≥0`, and `f(W_t) / E[f(W_t)]` is a right-continuous
martingale relative to `gluedWienerNaturalFiltration`, yet there exist no `a ≥ 0`, `b ≥ 0`,
`lam : ℝ` with `a * b ≠ 0` such that `f(x) = a * exp (lam * x) + b * exp (-lam * x)` everywhere or
Lebesgue almost everywhere. -/
theorem exists_martingale_div_integral_not_mul_ne_zero :
    ∃ (f : ℝ → ℝ), Measurable f ∧ (∀ x : ℝ, 0 < f x) ∧
      (∀ t : ℝ≥0, Integrable (fun ω ↦ f (gluedWienerProcess t ω)) stdWienerInfinitePi) ∧
      Martingale (fun t ω ↦ f (gluedWienerProcess t ω) /
        ∫ ω', f (gluedWienerProcess t ω') ∂stdWienerInfinitePi)
        gluedWienerNaturalFiltration stdWienerInfinitePi ∧
      (∀ᵐ ω ∂stdWienerInfinitePi, IsRightContinuous (fun t : ℝ≥0 ↦
        f (gluedWienerProcess t ω) /
          ∫ ω', f (gluedWienerProcess t ω') ∂stdWienerInfinitePi)) ∧
      ¬ (∃ a ≥ (0 : ℝ), ∃ b ≥ (0 : ℝ), ∃ lam : ℝ, a * b ≠ 0 ∧
        ∀ x : ℝ, f x = a * Real.exp (lam * x) + b * Real.exp (-lam * x)) ∧
      ¬ (∃ a ≥ (0 : ℝ), ∃ b ≥ (0 : ℝ), ∃ lam : ℝ, a * b ≠ 0 ∧
        f =ᵐ[volume] fun x ↦ a * Real.exp (lam * x) + b * Real.exp (-lam * x)) := by
  let f : ℝ → ℝ := Real.exp
  have hf_meas : Measurable f := Real.continuous_exp.measurable
  have hf_pos : ∀ x : ℝ, 0 < f x := Real.exp_pos
  have hrep : ∃ a ≥ (0 : ℝ), ∃ b ≥ (0 : ℝ), ∃ lam : ℝ, a + b ≠ 0 ∧
      ∀ x : ℝ, f x = a * Real.exp (lam * x) + b * Real.exp (-lam * x) :=
    ⟨1, zero_le_one, 0, le_rfl, 1, by norm_num, fun x ↦ by simp [f]⟩
  obtain ⟨hInt, hM, hrc⟩ :=
    (martingale_div_integral_and_ae_isRightContinuous_iff
      isBrownianReal_gluedWienerProcess isFilteredPreBrownianReal_gluedWienerProcess
      hf_meas.aemeasurable hf_pos).mpr hrep
  have hno_ae : ¬ (∃ a ≥ (0 : ℝ), ∃ b ≥ (0 : ℝ), ∃ lam : ℝ, a * b ≠ 0 ∧
      f =ᵐ[volume] fun x ↦ a * Real.exp (lam * x) + b * Real.exp (-lam * x)) := by
    rintro ⟨a, _, b, _, lam, hab_ne, hae⟩
    let g : ℝ → ℝ := fun x ↦ a * Real.exp (lam * x) + b * Real.exp (-lam * x)
    have hpt : f = g := Measure.eq_of_ae_eq hae Real.continuous_exp (by fun_prop)
    have h0 : a + b = 1 := by
      have := congrFun hpt 0
      simpa [f, g] using this.symm
    have hg_deriv : ∀ x : ℝ, HasDerivAt g
        (a * lam * Real.exp (lam * x) - b * lam * Real.exp (-lam * x)) x := fun x ↦ by
      have h1 : HasDerivAt (fun z : ℝ ↦ a * Real.exp (lam * z))
          (a * lam * Real.exp (lam * x)) x :=
        ((((hasDerivAt_id' x).const_mul lam).exp).const_mul a).congr_deriv (by ring)
      have h2 : HasDerivAt (fun z : ℝ ↦ b * Real.exp (-lam * z))
          (-(b * lam * Real.exp (-lam * x))) x :=
        ((((hasDerivAt_id' x).const_mul (-lam)).exp).const_mul b).congr_deriv (by ring)
      exact (h1.add h2).congr_deriv (by ring)
    have h1 : a * lam - b * lam = 1 := by
      have hd := (hg_deriv 0).deriv
      rw [← hpt] at hd
      simp only [f, Real.deriv_exp, Real.exp_zero, mul_zero, mul_one] at hd
      exact hd.symm
    have hg'_deriv : HasDerivAt (deriv g) (a * lam ^ 2 + b * lam ^ 2) 0 := by
      have hdg : deriv g = fun x ↦ a * lam * Real.exp (lam * x) - b * lam * Real.exp (-lam * x) :=
        funext fun x ↦ (hg_deriv x).deriv
      rw [hdg]
      have h1' : HasDerivAt (fun z : ℝ ↦ a * lam * Real.exp (lam * z))
          (a * lam ^ 2 * Real.exp (lam * 0)) 0 :=
        ((((hasDerivAt_id' 0).const_mul lam).exp).const_mul (a * lam)).congr_deriv (by ring)
      have h2' : HasDerivAt (fun z : ℝ ↦ b * lam * Real.exp (-lam * z))
          (-(b * lam ^ 2 * Real.exp (-lam * 0))) 0 :=
        ((((hasDerivAt_id' 0).const_mul (-lam)).exp).const_mul (b * lam)).congr_deriv (by ring)
      simpa only [mul_zero, Real.exp_zero, mul_one, sub_neg_eq_add] using h1'.fun_sub h2'
    have h2 : lam ^ 2 = 1 := by
      have hd2 := hg'_deriv.deriv
      rw [← hpt] at hd2
      simp only [f, Real.deriv_exp, Real.exp_zero] at hd2
      calc
        lam ^ 2 = (a + b) * lam ^ 2 := by rw [h0, one_mul]
        _ = a * lam ^ 2 + b * lam ^ 2 := by ring
        _ = 1 := hd2.symm
    have hlam_cases : lam = 1 ∨ lam = -1 := sq_eq_one_iff.mp h2
    rcases hlam_cases with rfl | rfl
    · have hb0 : b = 0 := by linarith
      exact hab_ne (by simp [hb0])
    · have ha0 : a = 0 := by linarith
      exact hab_ne (by simp [ha0])
  have hno_pt : ¬ (∃ a ≥ (0 : ℝ), ∃ b ≥ (0 : ℝ), ∃ lam : ℝ, a * b ≠ 0 ∧
      ∀ x : ℝ, f x = a * Real.exp (lam * x) + b * Real.exp (-lam * x)) := by
    rintro ⟨a, ha, b, hb, lam, hab_ne, hpt⟩
    exact hno_ae ⟨a, ha, b, hb, lam, hab_ne, Eventually.of_forall hpt⟩
  exact ⟨f, hf_meas, hf_pos, hInt, hM, hrc, hno_pt, hno_ae⟩

/-- Positive intended-domain witness on standard Wiener space: `f x = Real.cosh (2 * x)` yields an
integrable, almost-surely right-continuous `gluedWienerNaturalFiltration`-martingale
`f(W_t) / E[f(W_t)]` under `stdWienerInfinitePi`. -/
theorem martingale_div_integral_cosh_gluedWienerProcess :
    (∀ t : ℝ≥0, Integrable (fun ω ↦ Real.cosh (2 * gluedWienerProcess t ω))
      stdWienerInfinitePi) ∧
    Martingale (fun t ω ↦ Real.cosh (2 * gluedWienerProcess t ω) /
      ∫ ω', Real.cosh (2 * gluedWienerProcess t ω') ∂stdWienerInfinitePi)
      gluedWienerNaturalFiltration stdWienerInfinitePi ∧
    (∀ᵐ ω ∂stdWienerInfinitePi, IsRightContinuous (fun t : ℝ≥0 ↦
      Real.cosh (2 * gluedWienerProcess t ω) /
        ∫ ω', Real.cosh (2 * gluedWienerProcess t ω') ∂stdWienerInfinitePi)) := by
  have hf_meas : Measurable (fun x : ℝ ↦ Real.cosh (2 * x)) := by fun_prop
  have hf_pos : ∀ x : ℝ, 0 < Real.cosh (2 * x) := fun x ↦ Real.cosh_pos _
  have hrep : ∃ a ≥ (0 : ℝ), ∃ b ≥ (0 : ℝ), ∃ lam : ℝ, a + b ≠ 0 ∧
      ∀ x : ℝ, Real.cosh (2 * x) = a * Real.exp (lam * x) + b * Real.exp (-lam * x) :=
    ⟨1 / 2, by norm_num, 1 / 2, by norm_num, 2, by norm_num, fun x ↦ by
      rw [Real.cosh_eq, neg_mul]; ring⟩
  exact (martingale_div_integral_and_ae_isRightContinuous_iff
    isBrownianReal_gluedWienerProcess isFilteredPreBrownianReal_gluedWienerProcess
    hf_meas.aemeasurable hf_pos).mpr hrep

/-- Positive intended-domain witness on standard Wiener space: `f x = 3 * x ^ 2 - 5 * x + 1`
yields an integrable, almost-surely right-continuous `gluedWienerNaturalFiltration`-martingale
`f(W_t) - E[f(W_t)]` under `stdWienerInfinitePi`. -/
theorem martingale_sub_integral_quadratic_gluedWienerProcess :
    let f : ℝ → ℝ := fun x ↦ 3 * x ^ 2 - 5 * x + 1
    (∀ t : ℝ≥0, Integrable (fun ω ↦ f (gluedWienerProcess t ω)) stdWienerInfinitePi) ∧
    Martingale (fun t ω ↦ f (gluedWienerProcess t ω) -
      ∫ ω', f (gluedWienerProcess t ω') ∂stdWienerInfinitePi)
      gluedWienerNaturalFiltration stdWienerInfinitePi ∧
    (∀ᵐ ω ∂stdWienerInfinitePi, IsRightContinuous (fun t : ℝ≥0 ↦
      f (gluedWienerProcess t ω) -
        ∫ ω', f (gluedWienerProcess t ω') ∂stdWienerInfinitePi)) := by
  intro f
  have hf_meas : Measurable f := by fun_prop
  have hInt : ∀ t : ℝ≥0, Integrable (fun ω ↦ f (gluedWienerProcess t ω)) stdWienerInfinitePi :=
    fun t ↦ by
      have hM₂ := isFilteredPreBrownianReal_gluedWienerProcess.martingale_sq_sub
      have hsq : Integrable (fun ω ↦ gluedWienerProcess t ω ^ 2) stdWienerInfinitePi :=
        ((hM₂.integrable t).add (integrable_const (t : ℝ))).congr
          (Eventually.of_forall fun ω ↦ by simp)
      have hlin := isPreBrownianReal_gluedWienerProcess.integrable_eval t
      exact (((hsq.const_mul 3).sub (hlin.const_mul 5)).add (integrable_const 1)).congr
        (Eventually.of_forall fun ω ↦ by simp [f])
  obtain ⟨hM, hrc⟩ :=
    (martingale_sub_integral_and_ae_isRightContinuous_iff
      isBrownianReal_gluedWienerProcess isFilteredPreBrownianReal_gluedWienerProcess
      hf_meas.aemeasurable hInt).mpr ⟨3, -5, 1, fun x ↦ by dsimp only [f]; ring⟩
  exact ⟨hInt, hM, hrc⟩

/-- Positive intended-domain witness on standard Wiener space: `f x = 2 * x + 7` yields an
almost-surely right-continuous `gluedWienerNaturalFiltration`-martingale `f(W_t)` under
`stdWienerInfinitePi`. -/
theorem martingale_affine_gluedWienerProcess :
    let f : ℝ → ℝ := fun x ↦ 2 * x + 7
    Martingale (fun t ω ↦ f (gluedWienerProcess t ω))
      gluedWienerNaturalFiltration stdWienerInfinitePi ∧
    (∀ᵐ ω ∂stdWienerInfinitePi, IsRightContinuous (fun t : ℝ≥0 ↦
      f (gluedWienerProcess t ω))) := by
  intro f
  have hM : Martingale (fun t ω ↦ f (gluedWienerProcess t ω))
      gluedWienerNaturalFiltration stdWienerInfinitePi := by
    have hlin :=
      (isFilteredPreBrownianReal_gluedWienerProcess.martingale.smul 2).add
        (martingale_const gluedWienerNaturalFiltration stdWienerInfinitePi 7)
    refine hlin.congr (fun t ↦ ?_) fun t ↦ Eventually.of_forall fun ω ↦ by simp [f]
    exact (((measurable_const_mul 2).add_const 7).comp
      (isFilteredPreBrownianReal_gluedWienerProcess.adapted t)).stronglyMeasurable
  have hrc : ∀ᵐ ω ∂stdWienerInfinitePi, IsRightContinuous (fun t : ℝ≥0 ↦
      f (gluedWienerProcess t ω)) := by
    filter_upwards [isBrownianReal_gluedWienerProcess.cont] with ω hω
    exact ((continuous_const.mul hω).add continuous_const).isRightContinuous
  exact ⟨hM, hrc⟩

/-- Combined `[Nontrivial]` domain-authentic witness on `ℕ → C(unitInterval, ℝ)` under
`stdWienerInfinitePi`: exhibits a filtered standard Brownian motion simultaneously realizing
all hypotheses and conclusions of the exponential, quadratic, and affine martingale transformation
characterizations. -/
theorem exists_gluedWiener_martingale_transformation_witnesses :
    ∃ (Ω : Type) (_ : Nontrivial Ω) (mΩ : MeasurableSpace Ω)
      (P : @Measure Ω mΩ) (_ : @IsProbabilityMeasure Ω mΩ P)
      (ℱ : Filtration ℝ≥0 mΩ) (W : ℝ≥0 → Ω → ℝ),
      @IsBrownianReal Ω mΩ W P ∧
      @IsFilteredPreBrownianReal Ω mΩ ℱ W P ∧
      (@Martingale Ω ℝ ℝ≥0 _ mΩ _ _
        (fun t ω ↦ Real.cosh (2 * W t ω) / ∫ ω', Real.cosh (2 * W t ω') ∂P) ℱ P) ∧
      (@Martingale Ω ℝ ℝ≥0 _ mΩ _ _
        (fun t ω ↦ (3 * W t ω ^ 2 - 5 * W t ω + 1) -
          ∫ ω', (3 * W t ω' ^ 2 - 5 * W t ω' + 1) ∂P) ℱ P) ∧
      (@Martingale Ω ℝ ℝ≥0 _ mΩ _ _ (fun t ω ↦ 2 * W t ω + 7) ℱ P) :=
  ⟨ℕ → C(unitInterval, ℝ), inferInstance, inferInstance, stdWienerInfinitePi, inferInstance,
    gluedWienerNaturalFiltration, gluedWienerProcess, isBrownianReal_gluedWienerProcess,
    isFilteredPreBrownianReal_gluedWienerProcess,
    martingale_div_integral_cosh_gluedWienerProcess.2.1,
    martingale_sub_integral_quadratic_gluedWienerProcess.2.1,
    martingale_affine_gluedWienerProcess.1⟩

end ErratumAndWitnesses

end Papers.arxiv_2108_06694

end

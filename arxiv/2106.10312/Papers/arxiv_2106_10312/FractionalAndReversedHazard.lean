module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Suchandan Kayal, N. Balakrishnan, "Weighted
   fractional generalized cumulative past entropy and its properties", arXiv:2106.10312 (v2),
   https://arxiv.org/abs/2106.10312. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import «Papers».arxiv_2106_10312.Basic
public import «Papers».arxiv_2106_10312.Examples
public import PaperLib.Analysis.FractionalCalculus.PsiHilfer.WeightedSpace
public import PaperLib.Analysis.SpecialFunctions.RiemannLiouville
public import PaperLib.InformationTheory.Entropy.Extropy.PastLifetime

import PaperLib.Analysis.LaplaceTransform.Quadrant.Monomial
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Fractional Integral Representation and Proportional Reversed Hazards Model (Sections 2.3–2.4)

Formalizes Sections 2.3 and 2.4 of *Weighted Fractional Generalized Cumulative Past Entropy*
(`arXiv:2106.10312v2`):
- **Section 2.3** (`manuscript.tex:484-500`, Eqs. 2.15–2.17): left-sided Riemann–Liouville
  fractional integral `J_{a^+; h}^{γ+1} f(t)` via `MeasureTheory.psiRiemannLiouvilleIntegral` with
  respect to `h(x) = ln K(x)` and `f(x) = ψ(x) K(x)² / k(x)` (`HasDerivAt (cdf μ) (k x) x`), and
  its convergence to `CPE_γ^ψ(X)` as `a → 0⁺` and `t → s⁻`.
- **Section 2.4** (`manuscript.tex:501-575`, Eqs. 2.18–2.28): proportional reversed hazard rate
  (PRH) model `K₂(x) = [K₁(x)]^η`, reversed hazard rate proportionality `λ₂(x) = η λ₁(x)`,
  PDF relation `k₂(x) = η [K₁(x)]^{η-1} k₁(x)`, integration-by-parts decomposition (Eq. 2.21),
  **Proposition 2.11** (`\label{prop2.3}`, Eq. 2.24, `manuscript.tex:534-540`), **Example 2.2**
  (`manuscript.tex:542-553`, Eq. 2.25), weight-shifted decomposition (Eq. 2.26,
  `manuscript.tex:556-558`), one-step recurrence (Eq. 2.27, `manuscript.tex:560-563`), and
  **Proposition 2.12** (`\label{prop2.4}`, `manuscript.tex:565-574`, `n`-step recurrence for
  `CPE_{γ+n}^ψ(X₂)`).

## Source correspondence

Corresponds to `manuscript.tex` (`arXiv:2106.10312v2`),
Sections 2.3 (`manuscript.tex:484-500`) and 2.4 (`manuscript.tex:501-575`).

## Formalization notes

- **Formalization note 7 — Eq. (2.17) (`manuscript.tex:497`)**: prints `1 / Γ(γ)` in the
  intermediate display while Eq. (2.16) (`manuscript.tex:491`) defines `J_{a^+; h}^{γ+1}` with
  `1 / Γ(γ + 1)`, yielding `CPE_γ^ψ(X)` on `manuscript.tex:498`; witnessed in
  `eq2_17_gamma_typo_counterexample`.
- **Formalization note 8 — Eq. (2.26) (`manuscript.tex:557`)**: prints `+ η γ⁻¹ CPE_{γ+1}^{ψ₂}(X₂)`
  instead of `+ η CPE_{γ-1}^{ψ₂}(X₂)` for `γ > 1`; repaired in `eq2_26_prh_weight_shift_repaired`
  and refuted in `eq2_26_prh_weight_shift_erratum_counterexample`.
-/

public section

noncomputable section

open Filter Function InformationTheory MeasureTheory PaperLib ProbabilityTheory Set
open scoped ENNReal Topology

namespace Papers.arxiv_2106_10312

/-! ### 1. Left-Sided Riemann–Liouville Fractional Integral Representation (Section 2.3) -/

/-- Left-sided Riemann–Liouville fractional integral `J_{a^+}^γ f(t)` on `[a, b]` (Eq. 2.15). -/
def leftRiemannLiouvilleIntegral (γ a : ℝ) (f : ℝ → ℝ) (t : ℝ) : ℝ :=
  MeasureTheory.riemannLiouvilleIntegral γ a f t

/-- Algebraic reduction of `J_{a^+; ln K}^{γ+1} (ψ K² / k)(t)` via
`MeasureTheory.psiRiemannLiouvilleIntegral` for `0 < a < t` when `HasDerivAt (cdf μ) (k x) x`
on `(a, t)` (Section 2.3). -/
theorem weightedRiemannLiouvilleIntegral_eq_integral {μ : Measure ℝ} {k ψ : ℝ → ℝ}
    {γ a t : ℝ} (hk_pos : ∀ x ∈ Set.Ioo a t, 0 < k x)
    (hcdf_pos : ∀ x ∈ Set.Ioo a t, 0 < cdf μ x)
    (hderiv : ∀ x ∈ Set.Ioo a t, HasDerivAt (cdf μ) (k x) x) :
    MeasureTheory.psiRiemannLiouvilleIntegral (fun x ↦ Real.log (cdf μ x)) (γ + 1) a
        (fun x ↦ ψ x * (cdf μ x) ^ 2 / k x) t =
      (Real.Gamma (γ + 1))⁻¹ *
        ∫ x in Set.Ioo a t, ψ x * cdf μ x * (Real.log (cdf μ t) - Real.log (cdf μ x)) ^ γ := by
  rw [MeasureTheory.psiRiemannLiouvilleIntegral_def, ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioo fun x hx ↦ ?_
  have hk_ne : k x ≠ 0 := (hk_pos x hx).ne'
  have hcdf_ne : cdf μ x ≠ 0 := (hcdf_pos x hx).ne'
  have hlog_deriv : HasDerivAt (fun y ↦ Real.log (cdf μ y)) (k x / cdf μ x) x :=
    (hderiv x hx).log hcdf_ne
  rw [hlog_deriv.deriv, smul_eq_mul, add_sub_cancel_right, div_eq_inv_mul]
  have hnum : (k x / cdf μ x) * (ψ x * (cdf μ x) ^ 2 / k x) = ψ x * cdf μ x := by
    field_simp [hk_ne, hcdf_ne]
  calc (Real.Gamma (γ + 1))⁻¹ *
        ((k x / cdf μ x) * (Real.log (cdf μ t) - Real.log (cdf μ x)) ^ γ) *
        (ψ x * (cdf μ x) ^ 2 / k x)
      = (Real.Gamma (γ + 1))⁻¹ * ((k x / cdf μ x) * (ψ x * (cdf μ x) ^ 2 / k x)) *
          (Real.log (cdf μ t) - Real.log (cdf μ x)) ^ γ := by ring
    _ = (Real.Gamma (γ + 1))⁻¹ * (ψ x * cdf μ x *
          (Real.log (cdf μ t) - Real.log (cdf μ x)) ^ γ) := by rw [hnum]; ring

/-- Section 2.3 limit (`manuscript.tex:496-499`): as `a_n → 0⁺` and `t_n → s⁻` (`0 < a_n, t_n < s`)
with `HasDerivAt (cdf μ) (k x) x` and `0 < k x` on `(0, s)` (making `ln ∘ K` strictly increasing)
and `K(t_n) → 1`, `psiRiemannLiouvilleIntegral (Real.log ∘ cdf μ) (γ + 1) (a n) (ψ K² / k) (t n)`
converges to `CPE_γ^ψ(X)`. -/
theorem tendsto_weightedRiemannLiouvilleIntegral_wfCumPastEntropy {μ : Measure ℝ}
    {k ψ : ℝ → ℝ} {γ s : ℝ} (hs : 0 < s) (hγ : 0 < γ)
    (hψ_meas : AEStronglyMeasurable ψ (volume.restrict (Set.Ioo 0 s)))
    (hψ_nn : ∀ x ∈ Set.Ioo (0 : ℝ) s, 0 ≤ ψ x)
    (hk_pos : ∀ x ∈ Set.Ioo (0 : ℝ) s, 0 < k x)
    (hcdf_pos : ∀ x ∈ Set.Ioo (0 : ℝ) s, 0 < cdf μ x)
    (hderiv : ∀ x ∈ Set.Ioo (0 : ℝ) s, HasDerivAt (cdf μ) (k x) x)
    (hint : IntegrableOn (fun x ↦ ψ x * cdf μ x * (-Real.log (cdf μ x)) ^ γ) (Set.Ioo 0 s))
    {a t : ℕ → ℝ} (ha_pos : ∀ n, 0 < a n) (hts : ∀ n, t n < s)
    (ha_lim : Tendsto a atTop (𝓝 0)) (ht_lim : Tendsto t atTop (𝓝 s))
    (hcdf_t_lim : Tendsto (fun n ↦ cdf μ (t n)) atTop (𝓝 1)) :
    Tendsto (fun n ↦ MeasureTheory.psiRiemannLiouvilleIntegral (fun x ↦ Real.log (cdf μ x))
        (γ + 1) (a n) (fun x ↦ ψ x * (cdf μ x) ^ 2 / k x) (t n))
      atTop (𝓝 (wfCumPastEntropy μ ψ γ (ENNReal.ofReal s))) := by
  rw [wfCumPastEntropy_def, supportInterval_ofReal_of_pos hs]
  have heq_n : ∀ n : ℕ,
      MeasureTheory.psiRiemannLiouvilleIntegral (fun x ↦ Real.log (cdf μ x))
        (γ + 1) (a n) (fun x ↦ ψ x * (cdf μ x) ^ 2 / k x) (t n) =
      (Real.Gamma (γ + 1))⁻¹ *
        ∫ x in Set.Ioo (0 : ℝ) s,
          (Set.Ioo (a n) (t n)).indicator
            (fun x ↦ ψ x * cdf μ x * (Real.log (cdf μ (t n)) - Real.log (cdf μ x)) ^ γ) x := by
    intro n
    have hsub : Set.Ioo (a n) (t n) ⊆ Set.Ioo (0 : ℝ) s := fun x hx ↦
      ⟨(ha_pos n).trans hx.1, hx.2.trans (hts n)⟩
    rw [weightedRiemannLiouvilleIntegral_eq_integral
      (fun x hx ↦ hk_pos x (hsub hx))
      (fun x hx ↦ hcdf_pos x (hsub hx))
      (fun x hx ↦ hderiv x (hsub hx)),
      ← integral_indicator measurableSet_Ioo, ← integral_indicator measurableSet_Ioo]
    have hfun_eq :
        (Set.Ioo (a n) (t n)).indicator
          (fun x ↦ ψ x * cdf μ x * (Real.log (cdf μ (t n)) - Real.log (cdf μ x)) ^ γ) =
        (Set.Ioo 0 s).indicator ((Set.Ioo (a n) (t n)).indicator
          (fun x ↦ ψ x * cdf μ x * (Real.log (cdf μ (t n)) - Real.log (cdf μ x)) ^ γ)) := by
      ext x
      by_cases hx : x ∈ Set.Ioo (a n) (t n)
      · simp [hx, hsub hx]
      · rw [Set.indicator_of_notMem hx]
        symm
        exact Set.indicator_apply_eq_zero.mpr fun _ ↦ Set.indicator_of_notMem hx _
    conv_lhs => rw [hfun_eq]
  simp_rw [heq_n]
  refine tendsto_const_nhds.mul ?_
  refine tendsto_integral_filter_of_dominated_convergence
    (fun x ↦ ψ x * cdf μ x * (-Real.log (cdf μ x)) ^ γ) ?_ ?_ hint ?_
  · refine Eventually.of_forall fun n ↦ ?_
    have hmeas_base : AEStronglyMeasurable
        (fun x ↦ ψ x * cdf μ x * (Real.log (cdf μ (t n)) - Real.log (cdf μ x)) ^ γ)
        (volume.restrict (Set.Ioo 0 s)) :=
      (hψ_meas.mul (monotone_cdf μ).measurable.aestronglyMeasurable).mul
        (((measurable_const.sub (monotone_cdf μ).measurable.log).pow_const γ).aestronglyMeasurable)
    exact hmeas_base.indicator measurableSet_Ioo
  · refine Eventually.of_forall fun n ↦ ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
    by_cases hxn : x ∈ Set.Ioo (a n) (t n)
    · rw [Set.indicator_of_mem hxn, Real.norm_eq_abs, abs_of_nonneg]
      · have hdiff_le : Real.log (cdf μ (t n)) - Real.log (cdf μ x) ≤ -Real.log (cdf μ x) := by
          have hlog_le : Real.log (cdf μ (t n)) ≤ 0 :=
            Real.log_nonpos (cdf_nonneg μ _) (cdf_le_one μ _)
          linarith
        have hdiff_nn : 0 ≤ Real.log (cdf μ (t n)) - Real.log (cdf μ x) :=
          sub_nonneg.mpr (Real.log_le_log (hcdf_pos x hx) (monotone_cdf μ hxn.2.le))
        exact mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow hdiff_nn hdiff_le hγ.le)
          (mul_nonneg (hψ_nn x hx) (cdf_nonneg μ x))
      · exact mul_nonneg (mul_nonneg (hψ_nn x hx) (cdf_nonneg μ x))
          (Real.rpow_nonneg (sub_nonneg.mpr (Real.log_le_log (hcdf_pos x hx)
            (monotone_cdf μ hxn.2.le))) γ)
    · rw [Set.indicator_of_notMem hxn, norm_zero]
      exact mul_nonneg (mul_nonneg (hψ_nn x hx) (cdf_nonneg μ x))
        (Real.rpow_nonneg (InformationTheory.neg_log_cdf_nonneg μ x) γ)
  · filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
    have hev_a : ∀ᶠ n in atTop, a n < x := ha_lim.eventually (eventually_lt_nhds hx.1)
    have hev_t : ∀ᶠ n in atTop, x < t n := ht_lim.eventually (eventually_gt_nhds hx.2)
    have hev_mem : ∀ᶠ n in atTop, x ∈ Set.Ioo (a n) (t n) :=
      hev_a.and hev_t
    have hlog_lim : Tendsto
        (fun n ↦ ψ x * cdf μ x * (Real.log (cdf μ (t n)) - Real.log (cdf μ x)) ^ γ)
        atTop (𝓝 (ψ x * cdf μ x * (-Real.log (cdf μ x)) ^ γ)) := by
      have h1 : Tendsto (fun n ↦ Real.log (cdf μ (t n))) atTop (𝓝 0) := by
        have := (Real.continuousAt_log one_ne_zero).tendsto.comp hcdf_t_lim
        simpa [Function.comp_def] using this
      have h2 : Tendsto (fun n ↦ Real.log (cdf μ (t n)) - Real.log (cdf μ x))
          atTop (𝓝 (-Real.log (cdf μ x))) := by
        simpa using h1.sub tendsto_const_nhds
      have h3 : Tendsto (fun n ↦ (Real.log (cdf μ (t n)) - Real.log (cdf μ x)) ^ γ)
          atTop (𝓝 ((-Real.log (cdf μ x)) ^ γ)) :=
        (Real.continuous_rpow_const hγ.le).continuousAt.tendsto.comp h2
      exact tendsto_const_nhds.mul h3
    exact hlog_lim.congr' (hev_mem.mono fun n hn ↦ (Set.indicator_of_mem hn _).symm)

/-- Counterexample for Eq. (2.17) (Formalization note 7, `manuscript.tex:497`): the intermediate
display prints the prefactor `(Γ(γ))⁻¹` instead of `(Γ(γ + 1))⁻¹`. For `X ~ Unif(0, 1)`, `ψ ≡ 1`,
`k ≡ 1`, `γ = 2`, `a = 1 / 4`, and `t = 1`, `psiRiemannLiouvilleIntegral` differs from
`(Γ(2))⁻¹ * ∫ ...`. -/
theorem eq2_17_gamma_typo_counterexample :
    let μ := TauCeti.Probability.uniformMeasure (0 : ℝ) 1
    MeasureTheory.psiRiemannLiouvilleIntegral (fun x ↦ Real.log (cdf μ x)) (2 + 1) (1 / 4)
        (fun x ↦ (1 : ℝ) * (cdf μ x) ^ 2 / 1) 1 ≠
      (Real.Gamma (2 : ℝ))⁻¹ * ∫ x in Set.Ioo (1 / 4 : ℝ) 1,
        (1 : ℝ) * cdf μ x * (Real.log (cdf μ 1) - Real.log (cdf μ x)) ^ (2 : ℝ) := by
  intro μ
  have hk_pos : ∀ x ∈ Set.Ioo (1 / 4 : ℝ) 1, (0 : ℝ) < 1 := fun _ _ ↦ zero_lt_one
  have hcdf_eq : ∀ x ∈ Set.Ioo (0 : ℝ) 1, cdf μ x = x := fun x hx ↦ by
    rw [TauCeti.Probability.cdf_uniformMeasure zero_lt_one, ite_eq_right (not_le.mpr hx.1),
      ite_eq_right (not_le.mpr hx.2)]
    ring
  have hcdf_pos : ∀ x ∈ Set.Ioo (1 / 4 : ℝ) 1, 0 < cdf μ x := fun x hx ↦ by
    rw [hcdf_eq x ⟨by linarith [hx.1], hx.2⟩]; linarith [hx.1]
  have hderiv : ∀ x ∈ Set.Ioo (1 / 4 : ℝ) 1, HasDerivAt (cdf μ) (1 : ℝ) x := fun x hx ↦
    (hasDerivAt_id x).congr_of_eventuallyEq <| by
      filter_upwards [Ioo_mem_nhds (by linarith [hx.1] : 0 < x) hx.2] with y hy
      exact hcdf_eq y hy
  rw [weightedRiemannLiouvilleIntegral_eq_integral hk_pos hcdf_pos hderiv]
  have hint_pos : 0 < ∫ x in Set.Ioo (1 / 4 : ℝ) 1,
      (1 : ℝ) * cdf μ x * (Real.log (cdf μ 1) - Real.log (cdf μ x)) ^ (2 : ℝ) := by
    have hcdf1 : cdf μ 1 = 1 := by
      rw [TauCeti.Probability.cdf_uniformMeasure zero_lt_one, ite_eq_right (by norm_num),
        ite_eq_left le_rfl]
    have hcongr : ∫ x in Set.Ioo (1 / 4 : ℝ) 1,
          (1 : ℝ) * cdf μ x * (Real.log (cdf μ 1) - Real.log (cdf μ x)) ^ (2 : ℝ) =
        ∫ x in Set.Ioo (1 / 4 : ℝ) 1, x * (-Real.log x) ^ 2 := by
      refine setIntegral_congr_fun measurableSet_Ioo fun x hx ↦ ?_
      rw [hcdf1, Real.log_one, zero_sub, hcdf_eq x ⟨by linarith [hx.1], hx.2⟩, one_mul,
        show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    have hcont : ContinuousOn (fun x : ℝ ↦ x * (-Real.log x) ^ 2) (Set.Icc (1 / 4 : ℝ) 1) :=
      continuousOn_id.mul (((continuousOn_id.log fun x hx ↦
        (by linarith [hx.1] : 0 < x).ne').neg).pow 2)
    have hint_on : IntegrableOn (fun x : ℝ ↦ x * (-Real.log x) ^ 2) (Set.Ioo (1 / 4 : ℝ) 1) :=
      hcont.integrableOn_Icc.mono_set Set.Ioo_subset_Icc_self
    have hsub : IntegrableOn (fun x : ℝ ↦ x * (-Real.log x) ^ 2) (Set.Ioo (1 / 4 : ℝ) (1 / 2)) :=
      hint_on.mono_set (Set.Ioo_subset_Ioo le_rfl (by norm_num))
    have hlow : 0 < ∫ x in Set.Ioo (1 / 4 : ℝ) (1 / 2), (1 / 4 : ℝ) * (Real.log 2) ^ 2 := by
      rw [setIntegral_const, Measure.real_def, Real.volume_Ioo]
      norm_num; exact sq_pos_of_pos (Real.log_pos one_lt_two)
    have hmono : ∫ x in Set.Ioo (1 / 4 : ℝ) (1 / 2), (1 / 4 : ℝ) * (Real.log 2) ^ 2 ≤
        ∫ x in Set.Ioo (1 / 4 : ℝ) (1 / 2), x * (-Real.log x) ^ 2 := by
      refine setIntegral_mono_on (integrableOn_const (hs := measure_Ioo_lt_top.ne)) hsub
        measurableSet_Ioo fun x hx ↦ ?_
      have hx_pos : 0 < x := by linarith [hx.1]
      have hlog_ge : Real.log 2 ≤ -Real.log x := by
        have h1 := Real.log_le_log hx_pos hx.2.le
        rw [one_div, Real.log_inv] at h1; linarith
      have hsq_ge : (Real.log 2) ^ 2 ≤ (-Real.log x) ^ 2 :=
        sq_le_sq.mpr (by rw [abs_of_nonneg (Real.log_pos one_lt_two).le,
          abs_of_nonneg (by linarith [Real.log_pos one_lt_two])]; exact hlog_ge)
      exact mul_le_mul hx.1.le hsq_ge (sq_nonneg _) hx_pos.le
    have hmono2 : ∫ x in Set.Ioo (1 / 4 : ℝ) (1 / 2), x * (-Real.log x) ^ 2 ≤
        ∫ x in Set.Ioo (1 / 4 : ℝ) 1, x * (-Real.log x) ^ 2 :=
      setIntegral_mono_set hint_on (ae_restrict_of_forall_mem measurableSet_Ioo fun x hx ↦
        mul_nonneg (by linarith [hx.1]) (sq_nonneg _))
        (Eventually.of_forall (Set.Ioo_subset_Ioo le_rfl (by norm_num)))
    rw [hcongr]; linarith
  have hg2 : Real.Gamma (2 : ℝ) = 1 := by
    rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.Gamma_add_one one_ne_zero, Real.Gamma_one, mul_one]
  have hg3 : Real.Gamma ((2 : ℝ) + 1) = 2 := by
    rw [Real.Gamma_add_one (by norm_num), hg2, mul_one]
  rw [hg2, hg3]; intro heq; linarith

/-! ### 2. Proportional Reversed Hazards Model and Recurrence Relations (Section 2.4) -/

/-- Proportional reversed hazards model `K₂(x) = [K₁(x)]^η` (`η > 0`, Eq. 2.19). -/
def IsProportionalReversedHazard (μ₁ μ₂ : Measure ℝ) (η : ℝ) : Prop :=
  ∀ x : ℝ, cdf μ₂ x = (cdf μ₁ x) ^ η

/-- Reversed hazard proportionality `λ₂(x) = η λ₁(x)` (Eq. 2.18) from Eq. (2.19) and
`k₂(x) = η [K₁(x)]^{η - 1} k₁(x)` (Eq. 2.20). -/
theorem prh_reversedHazardRate_eq {μ₁ μ₂ : Measure ℝ} {k₁ k₂ : ℝ → ℝ} {η x : ℝ}
    (hprh : IsProportionalReversedHazard μ₁ μ₂ η)
    (hk₂ : k₂ x = η * (cdf μ₁ x) ^ (η - 1) * k₁ x)
    (hcdf_pos : 0 < cdf μ₁ x) :
    InformationTheory.reversedHazardRate μ₂ k₂ x =
      η * InformationTheory.reversedHazardRate μ₁ k₁ x := by
  rw [InformationTheory.reversedHazardRate_def, InformationTheory.reversedHazardRate_def,
    hprh x, hk₂]
  have hpow : (cdf μ₁ x) ^ η = (cdf μ₁ x) ^ (η - 1) * cdf μ₁ x := by
    calc (cdf μ₁ x) ^ η = (cdf μ₁ x) ^ (η - 1 + 1) := by ring_nf
      _ = (cdf μ₁ x) ^ (η - 1) * cdf μ₁ x := by rw [Real.rpow_add hcdf_pos, Real.rpow_one]
  have hpow_ne : (cdf μ₁ x) ^ (η - 1) ≠ 0 := (Real.rpow_pos_of_pos hcdf_pos _).ne'
  rw [hpow]
  field_simp [hpow_ne, hcdf_pos.ne']

/-- First auxiliary expectation `\mathcal{E}_2^η(γ) = (Γ(γ))⁻¹ E[X₂ ψ(X₂) (-ln K₂(X₂))^{γ-1}]`
(Eq. 2.22). -/
def prhExp1 (μ₂ : Measure ℝ) (ψ : ℝ → ℝ) (γ : ℝ) (s : ℝ≥0∞) : ℝ :=
  (Real.Gamma γ)⁻¹ * ∫ x in supportInterval s, x * ψ x * (-Real.log (cdf μ₂ x)) ^ (γ - 1) ∂μ₂

/-- Second auxiliary expectation
`\tilde{\mathcal{E}}_2^η(γ) = (Γ(γ))⁻¹ E[(X₂ ψ'(X₂) / λ₁(X₂)) (-ln K₂(X₂))^{γ-1}]` (Eq. 2.23). -/
def prhExp2 (μ₁ μ₂ : Measure ℝ) (k₁ ψ' : ℝ → ℝ) (γ : ℝ) (s : ℝ≥0∞) : ℝ :=
  (Real.Gamma γ)⁻¹ *
    ∫ x in supportInterval s,
      (x * ψ' x / InformationTheory.reversedHazardRate μ₁ k₁ x) *
        (-Real.log (cdf μ₂ x)) ^ (γ - 1) ∂μ₂

/-- Proposition 2.11 (`\label{prop2.3}`, Eqs. 2.21 and 2.24, `manuscript.tex:534-540`): under the
proportional reversed hazard model `K₂(x) = [K₁(x)]^η` on `(0, s)` (`0 < s < ∞`),
`CPE_γ^ψ(X₂) = \mathcal{E}_2^η(γ) - \mathcal{E}_2^η(γ + 1) - η⁻¹ \tilde{\mathcal{E}}_2^η(γ + 1)`
for `γ > 0`. -/
theorem prop2_3_prh_wfCumPastEntropy {μ₁ μ₂ : Measure ℝ} {k₁ k₂ ψ ψ' : ℝ → ℝ}
    {η γ s : ℝ} (hs : 0 < s) (hη : 0 < η) (hγ : 0 < γ)
    (hprh : IsProportionalReversedHazard μ₁ μ₂ η)
    (hμ₂ : μ₂ =
      volume.withDensity (fun x : ℝ ↦ ENNReal.ofReal ((Set.Ioo (0 : ℝ) s).indicator k₂ x)))
    (hk₂_nn : ∀ x ∈ Set.Ioo (0 : ℝ) s, 0 ≤ k₂ x)
    (hk₂_meas : Measurable k₂)
    (hk₂_eq : ∀ x ∈ Set.Ioo (0 : ℝ) s, k₂ x = η * (cdf μ₁ x) ^ (η - 1) * k₁ x)
    (hk₁_pos : ∀ x ∈ Set.Ioo (0 : ℝ) s, 0 < k₁ x)
    (hcdf₁_pos : ∀ x ∈ Set.Ioo (0 : ℝ) s, 0 < cdf μ₁ x)
    (hcdf₁_lt : ∀ x ∈ Set.Ioo (0 : ℝ) s, cdf μ₁ x < 1)
    (hderiv_K₁ : ∀ x ∈ Set.Ioo (0 : ℝ) s, HasDerivAt (cdf μ₁) (k₁ x) x)
    (hderiv_ψ : ∀ x ∈ Set.Ioo (0 : ℝ) s, HasDerivAt ψ (ψ' x) x)
    (htend_0 : Tendsto
      (fun x : ℝ ↦ x * ψ x * cdf μ₂ x * (-Real.log (cdf μ₂ x)) ^ γ) (𝓝[>] 0) (𝓝 0))
    (htend_s : Tendsto
      (fun x : ℝ ↦ x * ψ x * cdf μ₂ x * (-Real.log (cdf μ₂ x)) ^ γ) (𝓝[<] s) (𝓝 0))
    (hint_deriv : IntervalIntegrable
      (fun x : ℝ ↦
        ψ x * cdf μ₂ x * (-Real.log (cdf μ₂ x)) ^ γ +
        x * ψ' x * cdf μ₂ x * (-Real.log (cdf μ₂ x)) ^ γ +
        x * ψ x * k₂ x * (-Real.log (cdf μ₂ x)) ^ γ -
        γ * x * ψ x * k₂ x * (-Real.log (cdf μ₂ x)) ^ (γ - 1)) volume 0 s)
    (hint_t1 : IntegrableOn (fun x ↦ ψ x * cdf μ₂ x * (-Real.log (cdf μ₂ x)) ^ γ) (Set.Ioo 0 s))
    (hint_t2 : IntegrableOn (fun x ↦ x * ψ' x * cdf μ₂ x * (-Real.log (cdf μ₂ x)) ^ γ)
      (Set.Ioo 0 s))
    (hint_t3 : IntegrableOn (fun x ↦ x * ψ x * k₂ x * (-Real.log (cdf μ₂ x)) ^ γ) (Set.Ioo 0 s))
    (hint_t4 : IntegrableOn (fun x ↦ γ * x * ψ x * k₂ x * (-Real.log (cdf μ₂ x)) ^ (γ - 1))
      (Set.Ioo 0 s)) :
    wfCumPastEntropy μ₂ ψ γ (ENNReal.ofReal s) =
      prhExp1 μ₂ ψ γ (ENNReal.ofReal s) -
        prhExp1 μ₂ ψ (γ + 1) (ENNReal.ofReal s) -
        η⁻¹ * prhExp2 μ₁ μ₂ k₁ ψ' (γ + 1) (ENNReal.ofReal s) := by
  let F : ℝ → ℝ := fun x ↦ x * ψ x * cdf μ₂ x * (-Real.log (cdf μ₂ x)) ^ γ
  let F' : ℝ → ℝ := fun x ↦
    ψ x * cdf μ₂ x * (-Real.log (cdf μ₂ x)) ^ γ +
    x * ψ' x * cdf μ₂ x * (-Real.log (cdf μ₂ x)) ^ γ +
    x * ψ x * k₂ x * (-Real.log (cdf μ₂ x)) ^ γ -
    γ * x * ψ x * k₂ x * (-Real.log (cdf μ₂ x)) ^ (γ - 1)
  have hF_deriv : ∀ x ∈ Set.Ioo (0 : ℝ) s, HasDerivAt F (F' x) x := fun x hx ↦ by
    have hK₁_pos : 0 < cdf μ₁ x := hcdf₁_pos x hx
    have hK₁_lt : cdf μ₁ x < 1 := hcdf₁_lt x hx
    have hK₂_eq : cdf μ₂ x = (cdf μ₁ x) ^ η := hprh x
    have hK₂_pos : 0 < cdf μ₂ x := by rw [hK₂_eq]; exact Real.rpow_pos_of_pos hK₁_pos η
    have hK₂_lt : cdf μ₂ x < 1 := by
      rw [hK₂_eq]; exact Real.rpow_lt_one hK₁_pos.le hK₁_lt hη
    have hlog_pos : 0 < -Real.log (cdf μ₂ x) := neg_pos.mpr (Real.log_neg hK₂_pos hK₂_lt)
    have hd_K₂ : HasDerivAt (cdf μ₂) (k₂ x) x := by
      have h1 : HasDerivAt (fun t ↦ (cdf μ₁ t) ^ η)
          (η * (cdf μ₁ x) ^ (η - 1) * k₁ x) x :=
        ((hderiv_K₁ x hx).rpow_const (p := η) (Or.inl hK₁_pos.ne')).congr_deriv (by ring)
      have heq_fn : cdf μ₂ = fun t ↦ (cdf μ₁ t) ^ η := funext hprh
      rw [heq_fn, hk₂_eq x hx]
      exact h1
    have hd_log : HasDerivAt (fun t ↦ -Real.log (cdf μ₂ t)) (-(k₂ x / cdf μ₂ x)) x :=
      (hd_K₂.log hK₂_pos.ne').neg.congr_deriv (by ring)
    have hd_pow : HasDerivAt (fun t ↦ (-Real.log (cdf μ₂ t)) ^ γ)
        (γ * (-Real.log (cdf μ₂ x)) ^ (γ - 1) * (-(k₂ x / cdf μ₂ x))) x :=
      (hd_log.rpow_const (p := γ) (Or.inl hlog_pos.ne')).congr_deriv (by ring)
    have hd12 : HasDerivAt (fun t ↦ t * ψ t) (1 * ψ x + x * ψ' x) x :=
      (hasDerivAt_id x).mul (hderiv_ψ x hx)
    have hd123 : HasDerivAt (fun t ↦ t * ψ t * cdf μ₂ t)
        ((1 * ψ x + x * ψ' x) * cdf μ₂ x + x * ψ x * k₂ x) x :=
      hd12.mul hd_K₂
    have hd_all := hd123.mul hd_pow
    convert hd_all using 1
    dsimp [F']
    symm
    have hK₂_cancel : cdf μ₂ x * (k₂ x / cdf μ₂ x) = k₂ x := mul_div_cancel₀ _ hK₂_pos.ne'
    calc ((1 * ψ x + x * ψ' x) * cdf μ₂ x + x * ψ x * k₂ x) * (-Real.log (cdf μ₂ x)) ^ γ +
          x * ψ x * cdf μ₂ x * (γ * (-Real.log (cdf μ₂ x)) ^ (γ - 1) * (-(k₂ x / cdf μ₂ x)))
        = ψ x * cdf μ₂ x * (-Real.log (cdf μ₂ x)) ^ γ +
            x * ψ' x * cdf μ₂ x * (-Real.log (cdf μ₂ x)) ^ γ +
            x * ψ x * k₂ x * (-Real.log (cdf μ₂ x)) ^ γ -
            γ * x * ψ x * (cdf μ₂ x * (k₂ x / cdf μ₂ x)) * (-Real.log (cdf μ₂ x)) ^ (γ - 1) := by
              ring
      _ = ψ x * cdf μ₂ x * (-Real.log (cdf μ₂ x)) ^ γ +
            x * ψ' x * cdf μ₂ x * (-Real.log (cdf μ₂ x)) ^ γ +
            x * ψ x * k₂ x * (-Real.log (cdf μ₂ x)) ^ γ -
            γ * x * ψ x * k₂ x * (-Real.log (cdf μ₂ x)) ^ (γ - 1) := by
              rw [hK₂_cancel]
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_tendsto hs hF_deriv
    hint_deriv htend_0 htend_s
  rw [sub_self, intervalIntegral.integral_of_le hs.le,
    integral_Ioc_eq_integral_Ioo] at hftc
  have hsplit : (∫ x in Set.Ioo (0 : ℝ) s, ψ x * cdf μ₂ x * (-Real.log (cdf μ₂ x)) ^ γ) +
      (∫ x in Set.Ioo (0 : ℝ) s, x * ψ' x * cdf μ₂ x * (-Real.log (cdf μ₂ x)) ^ γ) +
      (∫ x in Set.Ioo (0 : ℝ) s, x * ψ x * k₂ x * (-Real.log (cdf μ₂ x)) ^ γ) -
      (∫ x in Set.Ioo (0 : ℝ) s, γ * x * ψ x * k₂ x * (-Real.log (cdf μ₂ x)) ^ (γ - 1)) = 0 := by
    have h12 : Integrable
        (fun x ↦ ψ x * cdf μ₂ x * (-Real.log (cdf μ₂ x)) ^ γ +
          x * ψ' x * cdf μ₂ x * (-Real.log (cdf μ₂ x)) ^ γ)
        (volume.restrict (Set.Ioo 0 s)) := Integrable.add hint_t1 hint_t2
    have h123 : Integrable
        (fun x ↦ ψ x * cdf μ₂ x * (-Real.log (cdf μ₂ x)) ^ γ +
          x * ψ' x * cdf μ₂ x * (-Real.log (cdf μ₂ x)) ^ γ +
          x * ψ x * k₂ x * (-Real.log (cdf μ₂ x)) ^ γ)
        (volume.restrict (Set.Ioo 0 s)) := Integrable.add h12 hint_t3
    rw [← integral_add hint_t1 hint_t2, ← integral_add h12 hint_t3,
      ← integral_sub h123 hint_t4]
    exact hftc
  have h_withDens : ∀ g : ℝ → ℝ,
      ∫ x in Set.Ioo (0 : ℝ) s, g x ∂μ₂ = ∫ x in Set.Ioo (0 : ℝ) s, k₂ x * g x := fun g ↦ by
    rw [hμ₂, restrict_withDensity measurableSet_Ioo,
      integral_withDensity_eq_integral_toReal_smul
        ((hk₂_meas.indicator measurableSet_Ioo).ennreal_ofReal)
        (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
    refine setIntegral_congr_fun measurableSet_Ioo fun x hx ↦ ?_
    simp [hx, smul_eq_mul, ENNReal.toReal_ofReal (hk₂_nn x hx)]
  have hE1_γ : prhExp1 μ₂ ψ γ (ENNReal.ofReal s) =
      (Real.Gamma (γ + 1))⁻¹ *
        ∫ x in Set.Ioo (0 : ℝ) s, γ * x * ψ x * k₂ x * (-Real.log (cdf μ₂ x)) ^ (γ - 1) := by
    rw [prhExp1, supportInterval_ofReal_of_pos hs, h_withDens,
      Real.Gamma_add_one hγ.ne', mul_inv,
      ← integral_const_mul (Real.Gamma γ)⁻¹,
      ← integral_const_mul (γ⁻¹ * (Real.Gamma γ)⁻¹)]
    refine setIntegral_congr_fun measurableSet_Ioo fun x _ ↦ by
      have hgam_ne : Real.Gamma γ ≠ 0 := (Real.Gamma_pos_of_pos hγ).ne'
      field_simp [hγ.ne', hgam_ne]
  have hE1_γ1 : prhExp1 μ₂ ψ (γ + 1) (ENNReal.ofReal s) =
      (Real.Gamma (γ + 1))⁻¹ *
        ∫ x in Set.Ioo (0 : ℝ) s, x * ψ x * k₂ x * (-Real.log (cdf μ₂ x)) ^ γ := by
    rw [prhExp1, supportInterval_ofReal_of_pos hs, h_withDens]
    congr 1
    refine setIntegral_congr_fun measurableSet_Ioo fun x _ ↦ by
      rw [add_sub_cancel_right]; ring
  have hE2_γ1 : η⁻¹ * prhExp2 μ₁ μ₂ k₁ ψ' (γ + 1) (ENNReal.ofReal s) =
      (Real.Gamma (γ + 1))⁻¹ *
        ∫ x in Set.Ioo (0 : ℝ) s, x * ψ' x * cdf μ₂ x * (-Real.log (cdf μ₂ x)) ^ γ := by
    rw [prhExp2, supportInterval_ofReal_of_pos hs, h_withDens,
      ← mul_assoc, mul_comm η⁻¹, mul_assoc, ← integral_const_mul]
    congr 1
    refine setIntegral_congr_fun measurableSet_Ioo fun x hx ↦ ?_
    rw [add_sub_cancel_right, InformationTheory.reversedHazardRate_def, hk₂_eq x hx, hprh x]
    have hK₁_pos : 0 < cdf μ₁ x := hcdf₁_pos x hx
    have hpow : (cdf μ₁ x) ^ η = (cdf μ₁ x) ^ (η - 1) * cdf μ₁ x := by
      calc (cdf μ₁ x) ^ η = (cdf μ₁ x) ^ (η - 1 + 1) := by ring_nf
        _ = (cdf μ₁ x) ^ (η - 1) * cdf μ₁ x := by rw [Real.rpow_add hK₁_pos, Real.rpow_one]
    rw [hpow]
    field_simp [hη.ne', (hk₁_pos x hx).ne', hK₁_pos.ne',
      (Real.rpow_pos_of_pos hK₁_pos (η - 1)).ne']
  rw [wfCumPastEntropy_def, supportInterval_ofReal_of_pos hs, hE1_γ, hE1_γ1, hE2_γ1]
  have hmain : ∫ x in Set.Ioo (0 : ℝ) s, ψ x * cdf μ₂ x * (-Real.log (cdf μ₂ x)) ^ γ =
      (∫ x in Set.Ioo (0 : ℝ) s, γ * x * ψ x * k₂ x * (-Real.log (cdf μ₂ x)) ^ (γ - 1)) -
        (∫ x in Set.Ioo (0 : ℝ) s, x * ψ x * k₂ x * (-Real.log (cdf μ₂ x)) ^ γ) -
        (∫ x in Set.Ioo (0 : ℝ) s, x * ψ' x * cdf μ₂ x * (-Real.log (cdf μ₂ x)) ^ γ) := by
    linarith
  rw [hmain]
  ring

private lemma exp_neg_image_Ioi_prh :
    (fun t : ℝ ↦ Real.exp (-t)) '' Set.Ioi (0 : ℝ) = Set.Ioo (0 : ℝ) 1 := by
  ext u
  simp only [Set.mem_image, Set.mem_Ioi, Set.mem_Ioo]
  constructor
  · rintro ⟨t, ht, rfl⟩
    exact ⟨Real.exp_pos _, Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr ht)⟩
  · rintro ⟨hu0, hu1⟩
    refine ⟨-Real.log u, neg_pos.mpr (Real.log_neg hu0 hu1), ?_⟩
    rw [neg_neg, Real.exp_log hu0]

private lemma integral_Ioo_rpow_mul_neg_log_rpow_gt_neg_one
    {β α : ℝ} (hβ : -1 < β) (hα : -1 < α) :
    ∫ x in Set.Ioo (0 : ℝ) 1,
        x ^ β * (-Real.log x) ^ α =
      Real.Gamma (α + 1) / (β + 1) ^ (α + 1) := by
  have hβ1 : 0 < β + 1 := by linarith
  have hjac : ∫ x in Set.Ioo (0 : ℝ) 1, x ^ β * (-Real.log x) ^ α =
      ∫ t in Set.Ioi (0 : ℝ), Real.exp (-((β + 1) * t)) * t ^ α := by
    rw [← exp_neg_image_Ioi_prh, MeasureTheory.integral_image_eq_integral_abs_deriv_smul
      measurableSet_Ioi (fun t _ ↦ ((hasDerivAt_neg t).exp).hasDerivWithinAt)
      (fun t₁ _ t₂ _ h ↦ neg_inj.mp (Real.exp_injective h))]
    refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
    rw [mul_neg_one, abs_neg, abs_of_pos (Real.exp_pos _), smul_eq_mul, Real.log_exp, neg_neg,
      ← Real.exp_mul, ← mul_assoc, ← Real.exp_add]
    congr 2
    ring
  rw [hjac, integral_exp_neg_mul_rpow_Ioi hα hβ1]

/-- Example 2.2 (`manuscript.tex:542-553`, Eq. 2.25): for baseline `K₁(x) = x` on `(0, 1)`
(`powerMeasure 1 1`) and `K₂(x) = x^c` (`powerMeasure 1 c`, `c > 0`), with `ψ(x) = x`,
`\mathcal{E}_2^c(γ) = (c / (2 + c))^γ = \tilde{\mathcal{E}}_2^c(γ)` and Proposition 2.11 yields
`CPE_γ^x(X₂) = c^γ / (2 + c)^{γ + 1}`. -/
theorem example2_2_prh_power {c γ : ℝ} (hc : 0 < c) (hγ : 0 < γ) :
    prhExp1 (powerMeasure 1 c) (fun x ↦ x) γ ⊤ = (c / (2 + c)) ^ γ ∧
    prhExp2 (powerMeasure 1 1) (powerMeasure 1 c)
        ((Set.Ioo (0 : ℝ) 1).indicator (fun _ ↦ 1)) (fun _ ↦ 1) γ ⊤ =
      (c / (2 + c)) ^ γ ∧
    prhExp1 (powerMeasure 1 c) (fun x ↦ x) γ ⊤ -
      prhExp1 (powerMeasure 1 c) (fun x ↦ x) (γ + 1) ⊤ -
      c⁻¹ * prhExp2 (powerMeasure 1 1) (powerMeasure 1 c)
        ((Set.Ioo (0 : ℝ) 1).indicator (fun _ ↦ 1)) (fun _ ↦ 1) (γ + 1) ⊤ =
      c ^ γ / (2 + c) ^ (γ + 1) := by
  have heval : ∫ x in Set.Ioo (0 : ℝ) 1,
      (c * x ^ (c - 1)) * (x * x * (-Real.log (x ^ c)) ^ (γ - 1)) =
      Real.Gamma γ * (c / (2 + c)) ^ γ := by
    have hcongr : ∫ x in Set.Ioo (0 : ℝ) 1,
        (c * x ^ (c - 1)) * (x * x * (-Real.log (x ^ c)) ^ (γ - 1)) =
        c ^ γ * ∫ x in Set.Ioo (0 : ℝ) 1, x ^ (c + 1) * (-Real.log x) ^ (γ - 1) := by
      rw [← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioo fun x hx ↦ ?_
      have hlog : (-Real.log (x ^ c)) ^ (γ - 1) = c ^ (γ - 1) * (-Real.log x) ^ (γ - 1) := by
        rw [Real.log_rpow hx.1, neg_mul_eq_mul_neg,
          Real.mul_rpow hc.le (neg_nonneg.mpr (Real.log_nonpos hx.1.le hx.2.le))]
      have hpow : x ^ (c - 1) * (x * x) = x ^ (c + 1) := by
        calc x ^ (c - 1) * (x * x)
            = (x ^ (c - 1) * x ^ (1 : ℝ)) * x ^ (1 : ℝ) := by rw [Real.rpow_one]; ring
          _ = x ^ (c - 1 + 1 + 1) := by rw [← Real.rpow_add hx.1, ← Real.rpow_add hx.1]
          _ = x ^ (c + 1) := by ring_nf
      have hc_pow : c * c ^ (γ - 1) = c ^ γ := by
        calc c * c ^ (γ - 1) = c ^ (1 : ℝ) * c ^ (γ - 1) := by rw [Real.rpow_one]
          _ = c ^ (1 + (γ - 1)) := by rw [← Real.rpow_add hc]
          _ = c ^ γ := by ring_nf
      rw [hlog, ← hc_pow, ← hpow]
      ring
    rw [hcongr, integral_Ioo_rpow_mul_neg_log_rpow_gt_neg_one (by linarith) (by linarith),
      sub_add_cancel, show c + 1 + 1 = 2 + c by ring,
      Real.div_rpow hc.le (by linarith : 0 ≤ 2 + c)]
    ring
  have h1 : prhExp1 (powerMeasure 1 c) (fun x ↦ x) γ ⊤ = (c / (2 + c)) ^ γ := by
    rw [prhExp1, supportInterval_top,
      ← setIntegral_congr_set (Ioo_ae_eq_Ioi_powerMeasure hc),
      setIntegral_congr_fun measurableSet_Ioo fun x hx ↦ ?_,
      setIntegral_powerMeasure_Ioo hc, heval,
      inv_mul_cancel_left₀ (Real.Gamma_pos_of_pos hγ).ne']
    rw [cdf_powerMeasure_of_mem_Ioo zero_lt_one hc hx, div_one]
  have h2 : prhExp2 (powerMeasure 1 1) (powerMeasure 1 c)
      ((Set.Ioo (0 : ℝ) 1).indicator (fun _ ↦ 1)) (fun _ ↦ 1) γ ⊤ = (c / (2 + c)) ^ γ := by
    rw [prhExp2, supportInterval_top,
      ← setIntegral_congr_set (Ioo_ae_eq_Ioi_powerMeasure hc),
      setIntegral_congr_fun measurableSet_Ioo fun x hx ↦ ?_,
      setIntegral_powerMeasure_Ioo hc, heval,
      inv_mul_cancel_left₀ (Real.Gamma_pos_of_pos hγ).ne']
    rw [InformationTheory.reversedHazardRate_def, Set.indicator_of_mem hx,
      cdf_powerMeasure_of_mem_Ioo zero_lt_one zero_lt_one hx,
      cdf_powerMeasure_of_mem_Ioo zero_lt_one hc hx,
      div_one, Real.rpow_one]
    have hx_ne : x ≠ 0 := hx.1.ne'
    field_simp [hx_ne]
  have h1' : prhExp1 (powerMeasure 1 c) (fun x ↦ x) (γ + 1) ⊤ = (c / (2 + c)) ^ (γ + 1) :=
    (example2_2_prh_power_aux hc (by linarith : 0 < γ + 1)).1
  have h2' : prhExp2 (powerMeasure 1 1) (powerMeasure 1 c)
      ((Set.Ioo (0 : ℝ) 1).indicator (fun _ ↦ 1)) (fun _ ↦ 1) (γ + 1) ⊤ =
      (c / (2 + c)) ^ (γ + 1) :=
    (example2_2_prh_power_aux hc (by linarith : 0 < γ + 1)).2
  refine ⟨h1, h2, ?_⟩
  rw [h1, h1', h2']
  have hpos2c : 0 < 2 + c := by linarith
  have hsplit : (c / (2 + c)) ^ (γ + 1) = (c / (2 + c)) ^ γ * (c / (2 + c)) := by
    rw [Real.rpow_add (div_pos hc hpos2c), Real.rpow_one]
  rw [hsplit]
  simp only [Real.div_rpow hc.le hpos2c.le]
  have h2c_ne : (2 + c) ^ γ ≠ 0 := (Real.rpow_pos_of_pos hpos2c _).ne'
  field_simp [hc.ne', hpos2c.ne', h2c_ne]
  rw [Real.rpow_add hpos2c, Real.rpow_one]
  ring
where
  Ioo_ae_eq_Ioi_powerMeasure {c : ℝ} (hc : 0 < c) :
      Set.Ioo (0 : ℝ) 1 =ᵐ[powerMeasure 1 c] Set.Ioi (0 : ℝ) := by
    have : IsProbabilityMeasure (powerMeasure 1 c) :=
      isProbabilityMeasure_powerMeasure zero_lt_one hc
    have hdiff : Set.Ioi (0 : ℝ) \ Set.Ioo (0 : ℝ) 1 = Set.Ici (1 : ℝ) := by
      ext x; simp only [Set.mem_sdiff, Set.mem_Ioi, Set.mem_Ioo, Set.mem_Ici]; constructor
      · rintro ⟨hx0, hnot⟩; exact not_lt.mp fun h ↦ hnot ⟨hx0, h⟩
      · intro hx1; exact ⟨zero_lt_one.trans_le hx1, fun h ↦ not_lt.mpr hx1 h.2⟩
    have hnull : powerMeasure 1 c (Set.Ici 1) = 0 := by
      have hc1 := cdf_powerMeasure_of_ge zero_lt_one hc (le_refl (1 : ℝ))
      have h1 : powerMeasure 1 c (Set.Iic 1) = 1 := by
        rw [cdf_eq_real, Measure.real_def] at hc1
        rw [← ENNReal.ofReal_toReal (measure_ne_top (powerMeasure 1 c) (Set.Iic 1)), hc1,
          ENNReal.ofReal_one]
      have hcompl : powerMeasure 1 c (Set.Ioi 1) = 0 := by
        rw [← Set.compl_Iic, measure_compl measurableSet_Iic (measure_ne_top _ _), h1,
          measure_univ, tsub_self]
      have hsing : powerMeasure 1 c {1} = 0 :=
        powerMeasure_absolutelyContinuous 1 c (measure_singleton 1)
      have hunion : Set.Ici (1 : ℝ) = {1} ∪ Set.Ioi (1 : ℝ) := by
        ext x; simp [le_iff_eq_or_lt, eq_comm]
      rw [hunion, measure_union_null hsing hcompl]
    exact ae_eq_set.mpr
      ⟨measure_mono_null (fun _ h ↦ h.2 h.1.1) measure_empty,
        by rw [hdiff]; exact hnull⟩
  example2_2_prh_power_aux {c γ : ℝ} (hc : 0 < c) (hγ : 0 < γ) :
      prhExp1 (powerMeasure 1 c) (fun x ↦ x) γ ⊤ = (c / (2 + c)) ^ γ ∧
      prhExp2 (powerMeasure 1 1) (powerMeasure 1 c)
          ((Set.Ioo (0 : ℝ) 1).indicator (fun _ ↦ 1)) (fun _ ↦ 1) γ ⊤ =
        (c / (2 + c)) ^ γ := by
    have heval : ∫ x in Set.Ioo (0 : ℝ) 1,
        (c * x ^ (c - 1)) * (x * x * (-Real.log (x ^ c)) ^ (γ - 1)) =
        Real.Gamma γ * (c / (2 + c)) ^ γ := by
      have hcongr : ∫ x in Set.Ioo (0 : ℝ) 1,
          (c * x ^ (c - 1)) * (x * x * (-Real.log (x ^ c)) ^ (γ - 1)) =
          c ^ γ * ∫ x in Set.Ioo (0 : ℝ) 1, x ^ (c + 1) * (-Real.log x) ^ (γ - 1) := by
        rw [← integral_const_mul]
        refine setIntegral_congr_fun measurableSet_Ioo fun x hx ↦ ?_
        have hlog : (-Real.log (x ^ c)) ^ (γ - 1) = c ^ (γ - 1) * (-Real.log x) ^ (γ - 1) := by
          rw [Real.log_rpow hx.1, neg_mul_eq_mul_neg,
            Real.mul_rpow hc.le (neg_nonneg.mpr (Real.log_nonpos hx.1.le hx.2.le))]
        have hpow : x ^ (c - 1) * (x * x) = x ^ (c + 1) := by
          calc x ^ (c - 1) * (x * x)
              = (x ^ (c - 1) * x ^ (1 : ℝ)) * x ^ (1 : ℝ) := by rw [Real.rpow_one]; ring
            _ = x ^ (c - 1 + 1 + 1) := by rw [← Real.rpow_add hx.1, ← Real.rpow_add hx.1]
            _ = x ^ (c + 1) := by ring_nf
        have hc_pow : c * c ^ (γ - 1) = c ^ γ := by
          calc c * c ^ (γ - 1) = c ^ (1 : ℝ) * c ^ (γ - 1) := by rw [Real.rpow_one]
            _ = c ^ (1 + (γ - 1)) := by rw [← Real.rpow_add hc]
            _ = c ^ γ := by ring_nf
        rw [hlog, ← hc_pow, ← hpow]
        ring
      rw [hcongr, integral_Ioo_rpow_mul_neg_log_rpow_gt_neg_one (by linarith) (by linarith),
        sub_add_cancel, show c + 1 + 1 = 2 + c by ring,
        Real.div_rpow hc.le (by linarith : 0 ≤ 2 + c)]
      ring
    constructor
    · rw [prhExp1, supportInterval_top,
        ← setIntegral_congr_set (Ioo_ae_eq_Ioi_powerMeasure hc),
        setIntegral_congr_fun measurableSet_Ioo fun x hx ↦ ?_,
        setIntegral_powerMeasure_Ioo hc, heval,
        inv_mul_cancel_left₀ (Real.Gamma_pos_of_pos hγ).ne']
      rw [cdf_powerMeasure_of_mem_Ioo zero_lt_one hc hx, div_one]
    · rw [prhExp2, supportInterval_top,
        ← setIntegral_congr_set (Ioo_ae_eq_Ioi_powerMeasure hc),
        setIntegral_congr_fun measurableSet_Ioo fun x hx ↦ ?_,
        setIntegral_powerMeasure_Ioo hc, heval,
        inv_mul_cancel_left₀ (Real.Gamma_pos_of_pos hγ).ne']
      rw [InformationTheory.reversedHazardRate_def, Set.indicator_of_mem hx,
        cdf_powerMeasure_of_mem_Ioo zero_lt_one zero_lt_one hx,
        cdf_powerMeasure_of_mem_Ioo zero_lt_one hc hx,
        div_one, Real.rpow_one]
      have hx_ne : x ≠ 0 := hx.1.ne'
      field_simp [hx_ne]

/-- Eq. (2.26) (`manuscript.tex:556-558`, repaired): representation of `CPE_γ^ψ(X₂)` under
the proportional reversed hazards model for `γ > 1` in terms of `ψ₁(x) = x ψ'(x)` and
`ψ₂(x) = x ψ(x) λ₁(x)`:
`CPE_γ^ψ(X₂) = -CPE_γ^{ψ₁}(X₂) - η CPE_γ^{ψ₂}(X₂) + η CPE_{γ-1}^{ψ₂}(X₂)`. -/
theorem eq2_26_prh_weight_shift_repaired {μ₁ μ₂ : Measure ℝ} {k₁ k₂ ψ ψ' : ℝ → ℝ}
    {η γ s : ℝ} (hs : 0 < s) (hη : 0 < η) (hγ : 1 < γ)
    (hprh : IsProportionalReversedHazard μ₁ μ₂ η)
    (hμ₂ : μ₂ =
      volume.withDensity (fun x : ℝ ↦ ENNReal.ofReal ((Set.Ioo (0 : ℝ) s).indicator k₂ x)))
    (hk₂_nn : ∀ x ∈ Set.Ioo (0 : ℝ) s, 0 ≤ k₂ x)
    (hk₂_meas : Measurable k₂)
    (hk₂_eq : ∀ x ∈ Set.Ioo (0 : ℝ) s, k₂ x = η * (cdf μ₁ x) ^ (η - 1) * k₁ x)
    (hk₁_pos : ∀ x ∈ Set.Ioo (0 : ℝ) s, 0 < k₁ x)
    (hcdf₁_pos : ∀ x ∈ Set.Ioo (0 : ℝ) s, 0 < cdf μ₁ x)
    (hcdf₁_lt : ∀ x ∈ Set.Ioo (0 : ℝ) s, cdf μ₁ x < 1)
    (hderiv_K₁ : ∀ x ∈ Set.Ioo (0 : ℝ) s, HasDerivAt (cdf μ₁) (k₁ x) x)
    (hderiv_ψ : ∀ x ∈ Set.Ioo (0 : ℝ) s, HasDerivAt ψ (ψ' x) x)
    (htend_0 : Tendsto
      (fun x : ℝ ↦ x * ψ x * cdf μ₂ x * (-Real.log (cdf μ₂ x)) ^ γ) (𝓝[>] 0) (𝓝 0))
    (htend_s : Tendsto
      (fun x : ℝ ↦ x * ψ x * cdf μ₂ x * (-Real.log (cdf μ₂ x)) ^ γ) (𝓝[<] s) (𝓝 0))
    (hint_deriv : IntervalIntegrable
      (fun x : ℝ ↦
        ψ x * cdf μ₂ x * (-Real.log (cdf μ₂ x)) ^ γ +
        x * ψ' x * cdf μ₂ x * (-Real.log (cdf μ₂ x)) ^ γ +
        x * ψ x * k₂ x * (-Real.log (cdf μ₂ x)) ^ γ -
        γ * x * ψ x * k₂ x * (-Real.log (cdf μ₂ x)) ^ (γ - 1)) volume 0 s)
    (hint_t1 : IntegrableOn (fun x ↦ ψ x * cdf μ₂ x * (-Real.log (cdf μ₂ x)) ^ γ) (Set.Ioo 0 s))
    (hint_t2 : IntegrableOn (fun x ↦ x * ψ' x * cdf μ₂ x * (-Real.log (cdf μ₂ x)) ^ γ)
      (Set.Ioo 0 s))
    (hint_t3 : IntegrableOn (fun x ↦ x * ψ x * k₂ x * (-Real.log (cdf μ₂ x)) ^ γ) (Set.Ioo 0 s))
    (hint_t4 : IntegrableOn (fun x ↦ γ * x * ψ x * k₂ x * (-Real.log (cdf μ₂ x)) ^ (γ - 1))
      (Set.Ioo 0 s)) :
    let ψ₁ : ℝ → ℝ := fun x ↦ x * ψ' x
    let ψ₂ : ℝ → ℝ := fun x ↦ x * ψ x * InformationTheory.reversedHazardRate μ₁ k₁ x
    wfCumPastEntropy μ₂ ψ γ (ENNReal.ofReal s) =
      -wfCumPastEntropy μ₂ ψ₁ γ (ENNReal.ofReal s) -
        η * wfCumPastEntropy μ₂ ψ₂ γ (ENNReal.ofReal s) +
        η * wfCumPastEntropy μ₂ ψ₂ (γ - 1) (ENNReal.ofReal s) := by
  intro ψ₁ ψ₂
  have h23 := prop2_3_prh_wfCumPastEntropy hs hη (by linarith : 0 < γ) hprh hμ₂ hk₂_nn
    hk₂_meas hk₂_eq hk₁_pos hcdf₁_pos hcdf₁_lt hderiv_K₁ hderiv_ψ htend_0 htend_s hint_deriv
    hint_t1 hint_t2 hint_t3 hint_t4
  have h_withDens : ∀ g : ℝ → ℝ,
      ∫ x in Set.Ioo (0 : ℝ) s, g x ∂μ₂ = ∫ x in Set.Ioo (0 : ℝ) s, k₂ x * g x := fun g ↦ by
    rw [hμ₂, restrict_withDensity measurableSet_Ioo,
      integral_withDensity_eq_integral_toReal_smul
        ((hk₂_meas.indicator measurableSet_Ioo).ennreal_ofReal)
        (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
    refine setIntegral_congr_fun measurableSet_Ioo fun x hx ↦ ?_
    simp [hx, smul_eq_mul, ENNReal.toReal_ofReal (hk₂_nn x hx)]
  have hk₂_rel : ∀ x ∈ Set.Ioo (0 : ℝ) s,
      k₂ x = η * InformationTheory.reversedHazardRate μ₁ k₁ x * cdf μ₂ x := fun x hx ↦ by
    rw [hk₂_eq x hx, hprh x, InformationTheory.reversedHazardRate_def]
    have hK₁_pos : 0 < cdf μ₁ x := hcdf₁_pos x hx
    have hpow : (cdf μ₁ x) ^ η = (cdf μ₁ x) ^ (η - 1) * cdf μ₁ x := by
      calc (cdf μ₁ x) ^ η = (cdf μ₁ x) ^ (η - 1 + 1) := by ring_nf
        _ = (cdf μ₁ x) ^ (η - 1) * cdf μ₁ x := by rw [Real.rpow_add hK₁_pos, Real.rpow_one]
    rw [hpow]
    field_simp [hK₁_pos.ne']
  have hterm1 : prhExp1 μ₂ ψ γ (ENNReal.ofReal s) =
      η * wfCumPastEntropy μ₂ ψ₂ (γ - 1) (ENNReal.ofReal s) := by
    rw [prhExp1, wfCumPastEntropy_def, supportInterval_ofReal_of_pos hs, h_withDens,
      sub_add_cancel,
      ← integral_const_mul (Real.Gamma γ)⁻¹,
      ← integral_const_mul (Real.Gamma γ)⁻¹,
      ← integral_const_mul η]
    refine setIntegral_congr_fun measurableSet_Ioo fun x hx ↦ ?_
    rw [hk₂_rel x hx]
    dsimp [ψ₂]
    ring
  have hterm2 : prhExp1 μ₂ ψ (γ + 1) (ENNReal.ofReal s) =
      η * wfCumPastEntropy μ₂ ψ₂ γ (ENNReal.ofReal s) := by
    rw [prhExp1, wfCumPastEntropy_def, supportInterval_ofReal_of_pos hs, h_withDens,
      ← integral_const_mul (Real.Gamma (γ + 1))⁻¹,
      ← integral_const_mul (Real.Gamma (γ + 1))⁻¹,
      ← integral_const_mul η]
    refine setIntegral_congr_fun measurableSet_Ioo fun x hx ↦ ?_
    rw [hk₂_rel x hx, add_sub_cancel_right]
    dsimp [ψ₂]
    ring
  have hterm3 : η⁻¹ * prhExp2 μ₁ μ₂ k₁ ψ' (γ + 1) (ENNReal.ofReal s) =
      wfCumPastEntropy μ₂ ψ₁ γ (ENNReal.ofReal s) := by
    rw [prhExp2, wfCumPastEntropy_def, supportInterval_ofReal_of_pos hs, h_withDens,
      ← integral_const_mul (Real.Gamma (γ + 1))⁻¹,
      ← integral_const_mul (Real.Gamma (γ + 1))⁻¹,
      ← integral_const_mul η⁻¹]
    refine setIntegral_congr_fun measurableSet_Ioo fun x hx ↦ ?_
    rw [hk₂_rel x hx, add_sub_cancel_right]
    dsimp [ψ₁]
    have hrhr_ne : InformationTheory.reversedHazardRate μ₁ k₁ x ≠ 0 := by
      rw [InformationTheory.reversedHazardRate_def]
      exact div_ne_zero (hk₁_pos x hx).ne' (hcdf₁_pos x hx).ne'
    field_simp [hη.ne', hrhr_ne]
  rw [h23, hterm1, hterm2, hterm3]
  ring

/-- Counterexample for Eq. (2.26) (Formalization note 8, `manuscript.tex:557`): for
`X₁ = X₂ ~ Unif(0, 1)` (`powerMeasure 1 1`), `η = 1`, `γ = 2`, and `ψ(x) = x` (so
`ψ₁(x) = ψ₂(x) = x`), `CPE_2^x(X) = 1 / 27`, whereas the paper's unshifted last term gives
`-CPE_2^x(X) - CPE_2^x(X) + 2⁻¹ CPE_3^x(X) = -11 / 162 < 0`. -/
theorem eq2_26_prh_weight_shift_erratum_counterexample :
    wfCumPastEntropy (powerMeasure 1 1) (fun x ↦ x) 2 ⊤ ≠
      -wfCumPastEntropy (powerMeasure 1 1) (fun x ↦ x) 2 ⊤ -
        1 * wfCumPastEntropy (powerMeasure 1 1) (fun x ↦ x) 2 ⊤ +
        1 * (2 : ℝ)⁻¹ * wfCumPastEntropy (powerMeasure 1 1) (fun x ↦ x) (2 + 1) ⊤ := by
  have h2 := table1_power_linear (zero_lt_one : (0 : ℝ) < 1)
    (zero_lt_one : (0 : ℝ) < 1) (by norm_num : (0 : ℝ) < 2)
  have h3 := table1_power_linear (zero_lt_one : (0 : ℝ) < 1)
    (zero_lt_one : (0 : ℝ) < 1) (by norm_num : (0 : ℝ) < 2 + 1)
  rw [h2, h3]
  norm_num

/-- Eq. (2.27) (`manuscript.tex:560-563`): one-step recurrence relating `CPE_{γ+1}^ψ(X₂)` and
`CPE_γ^ψ(X₂)` under the proportional reversed hazards model. -/
theorem eq2_27_prh_recurrence_one {μ₁ μ₂ : Measure ℝ} {k₁ k₂ ψ ψ' : ℝ → ℝ}
    {η γ s : ℝ} (hs : 0 < s) (hη : 0 < η) (hγ : 0 < γ)
    (hprh : IsProportionalReversedHazard μ₁ μ₂ η)
    (hμ₂ : μ₂ =
      volume.withDensity (fun x : ℝ ↦ ENNReal.ofReal ((Set.Ioo (0 : ℝ) s).indicator k₂ x)))
    (hk₂_nn : ∀ x ∈ Set.Ioo (0 : ℝ) s, 0 ≤ k₂ x)
    (hk₂_meas : Measurable k₂)
    (hk₂_eq : ∀ x ∈ Set.Ioo (0 : ℝ) s, k₂ x = η * (cdf μ₁ x) ^ (η - 1) * k₁ x)
    (hk₁_pos : ∀ x ∈ Set.Ioo (0 : ℝ) s, 0 < k₁ x)
    (hcdf₁_pos : ∀ x ∈ Set.Ioo (0 : ℝ) s, 0 < cdf μ₁ x)
    (hcdf₁_lt : ∀ x ∈ Set.Ioo (0 : ℝ) s, cdf μ₁ x < 1)
    (hderiv_K₁ : ∀ x ∈ Set.Ioo (0 : ℝ) s, HasDerivAt (cdf μ₁) (k₁ x) x)
    (hderiv_ψ : ∀ x ∈ Set.Ioo (0 : ℝ) s, HasDerivAt ψ (ψ' x) x)
    (htend_0 : ∀ r : ℝ, r = γ ∨ r = γ + 1 →
      Tendsto (fun x : ℝ ↦ x * ψ x * cdf μ₂ x * (-Real.log (cdf μ₂ x)) ^ r) (𝓝[>] 0) (𝓝 0))
    (htend_s : ∀ r : ℝ, r = γ ∨ r = γ + 1 →
      Tendsto (fun x : ℝ ↦ x * ψ x * cdf μ₂ x * (-Real.log (cdf μ₂ x)) ^ r) (𝓝[<] s) (𝓝 0))
    (hint_t1 : ∀ r : ℝ, r = γ ∨ r = γ + 1 →
      IntegrableOn (fun x ↦ ψ x * cdf μ₂ x * (-Real.log (cdf μ₂ x)) ^ r) (Set.Ioo 0 s))
    (hint_t2 : ∀ r : ℝ, r = γ ∨ r = γ + 1 →
      IntegrableOn (fun x ↦ x * ψ' x * cdf μ₂ x * (-Real.log (cdf μ₂ x)) ^ r) (Set.Ioo 0 s))
    (hint_t3 : ∀ r : ℝ, r = γ ∨ r = γ + 1 →
      IntegrableOn (fun x ↦ x * ψ x * k₂ x * (-Real.log (cdf μ₂ x)) ^ r) (Set.Ioo 0 s))
    (hint_t4 : ∀ r : ℝ, r = γ ∨ r = γ + 1 →
      IntegrableOn (fun x ↦ r * x * ψ x * k₂ x * (-Real.log (cdf μ₂ x)) ^ (r - 1))
        (Set.Ioo 0 s)) :
    wfCumPastEntropy μ₂ ψ (γ + 1) (ENNReal.ofReal s) =
      prhExp1 μ₂ ψ γ (ENNReal.ofReal s) - prhExp1 μ₂ ψ (γ + 2) (ENNReal.ofReal s) -
        η⁻¹ * (prhExp2 μ₁ μ₂ k₁ ψ' (γ + 1) (ENNReal.ofReal s) +
          prhExp2 μ₁ μ₂ k₁ ψ' (γ + 2) (ENNReal.ofReal s)) -
        wfCumPastEntropy μ₂ ψ γ (ENNReal.ofReal s) := by
  have hint_d : ∀ r : ℝ, r = γ ∨ r = γ + 1 →
      IntervalIntegrable (fun x : ℝ ↦
        ψ x * cdf μ₂ x * (-Real.log (cdf μ₂ x)) ^ r +
        x * ψ' x * cdf μ₂ x * (-Real.log (cdf μ₂ x)) ^ r +
        x * ψ x * k₂ x * (-Real.log (cdf μ₂ x)) ^ r -
        r * x * ψ x * k₂ x * (-Real.log (cdf μ₂ x)) ^ (r - 1)) volume 0 s := fun r hr ↦
    (intervalIntegrable_iff_integrableOn_Ioo_of_le hs.le).mpr
      ((((hint_t1 r hr).add (hint_t2 r hr)).add (hint_t3 r hr)).sub (hint_t4 r hr))
  have h0 := prop2_3_prh_wfCumPastEntropy hs hη hγ hprh hμ₂ hk₂_nn hk₂_meas hk₂_eq hk₁_pos
    hcdf₁_pos hcdf₁_lt hderiv_K₁ hderiv_ψ
    (htend_0 γ (Or.inl rfl)) (htend_s γ (Or.inl rfl)) (hint_d γ (Or.inl rfl))
    (hint_t1 γ (Or.inl rfl)) (hint_t2 γ (Or.inl rfl)) (hint_t3 γ (Or.inl rfl))
    (hint_t4 γ (Or.inl rfl))
  have h1 := prop2_3_prh_wfCumPastEntropy hs hη (by linarith : 0 < γ + 1) hprh hμ₂ hk₂_nn hk₂_meas
    hk₂_eq hk₁_pos hcdf₁_pos hcdf₁_lt hderiv_K₁ hderiv_ψ
    (htend_0 (γ + 1) (Or.inr rfl)) (htend_s (γ + 1) (Or.inr rfl)) (hint_d (γ + 1) (Or.inr rfl))
    (hint_t1 (γ + 1) (Or.inr rfl)) (hint_t2 (γ + 1) (Or.inr rfl)) (hint_t3 (γ + 1) (Or.inr rfl))
    (hint_t4 (γ + 1) (Or.inr rfl))
  rw [show γ + 1 + 1 = γ + 2 by ring] at h1
  linarith

/-- Proposition 2.12 (`\label{prop2.4}`, `manuscript.tex:565-574`): `n`-step recurrence (`n ≥ 1`)
for `CPE_{γ+n}^ψ(X₂)` under the proportional reversed hazards model. -/
theorem prop2_4_prh_recurrence_nat {μ₁ μ₂ : Measure ℝ} {k₁ k₂ ψ ψ' : ℝ → ℝ}
    {η γ s : ℝ} {n : ℕ} (hn : 1 ≤ n) (hs : 0 < s) (hη : 0 < η) (hγ : 0 < γ)
    (hprh : IsProportionalReversedHazard μ₁ μ₂ η)
    (hμ₂ : μ₂ =
      volume.withDensity (fun x : ℝ ↦ ENNReal.ofReal ((Set.Ioo (0 : ℝ) s).indicator k₂ x)))
    (hk₂_nn : ∀ x ∈ Set.Ioo (0 : ℝ) s, 0 ≤ k₂ x)
    (hk₂_meas : Measurable k₂)
    (hk₂_eq : ∀ x ∈ Set.Ioo (0 : ℝ) s, k₂ x = η * (cdf μ₁ x) ^ (η - 1) * k₁ x)
    (hk₁_pos : ∀ x ∈ Set.Ioo (0 : ℝ) s, 0 < k₁ x)
    (hcdf₁_pos : ∀ x ∈ Set.Ioo (0 : ℝ) s, 0 < cdf μ₁ x)
    (hcdf₁_lt : ∀ x ∈ Set.Ioo (0 : ℝ) s, cdf μ₁ x < 1)
    (hderiv_K₁ : ∀ x ∈ Set.Ioo (0 : ℝ) s, HasDerivAt (cdf μ₁) (k₁ x) x)
    (hderiv_ψ : ∀ x ∈ Set.Ioo (0 : ℝ) s, HasDerivAt ψ (ψ' x) x)
    (htend_0 : ∀ r : ℝ, r = γ ∨ r = γ + (n : ℝ) →
      Tendsto (fun x : ℝ ↦ x * ψ x * cdf μ₂ x * (-Real.log (cdf μ₂ x)) ^ r) (𝓝[>] 0) (𝓝 0))
    (htend_s : ∀ r : ℝ, r = γ ∨ r = γ + (n : ℝ) →
      Tendsto (fun x : ℝ ↦ x * ψ x * cdf μ₂ x * (-Real.log (cdf μ₂ x)) ^ r) (𝓝[<] s) (𝓝 0))
    (hint_t1 : ∀ r : ℝ, r = γ ∨ r = γ + (n : ℝ) →
      IntegrableOn (fun x ↦ ψ x * cdf μ₂ x * (-Real.log (cdf μ₂ x)) ^ r) (Set.Ioo 0 s))
    (hint_t2 : ∀ r : ℝ, r = γ ∨ r = γ + (n : ℝ) →
      IntegrableOn (fun x ↦ x * ψ' x * cdf μ₂ x * (-Real.log (cdf μ₂ x)) ^ r) (Set.Ioo 0 s))
    (hint_t3 : ∀ r : ℝ, r = γ ∨ r = γ + (n : ℝ) →
      IntegrableOn (fun x ↦ x * ψ x * k₂ x * (-Real.log (cdf μ₂ x)) ^ r) (Set.Ioo 0 s))
    (hint_t4 : ∀ r : ℝ, r = γ ∨ r = γ + (n : ℝ) →
      IntegrableOn (fun x ↦ r * x * ψ x * k₂ x * (-Real.log (cdf μ₂ x)) ^ (r - 1))
        (Set.Ioo 0 s)) :
    wfCumPastEntropy μ₂ ψ (γ + (n : ℝ)) (ENNReal.ofReal s) =
      prhExp1 μ₂ ψ (γ + (n : ℝ)) (ENNReal.ofReal s) -
        prhExp1 μ₂ ψ (γ + (n : ℝ) + 1) (ENNReal.ofReal s) +
        (-1 : ℝ) ^ (n - 1) *
          (prhExp1 μ₂ ψ γ (ENNReal.ofReal s) - prhExp1 μ₂ ψ (γ + 1) (ENNReal.ofReal s)) +
        η⁻¹ * ((-1 : ℝ) ^ n * prhExp2 μ₁ μ₂ k₁ ψ' (γ + 1) (ENNReal.ofReal s) -
          prhExp2 μ₁ μ₂ k₁ ψ' (γ + (n : ℝ) + 1) (ENNReal.ofReal s)) +
        (-1 : ℝ) ^ n * wfCumPastEntropy μ₂ ψ γ (ENNReal.ofReal s) := by
  have hint_d : ∀ r : ℝ, r = γ ∨ r = γ + (n : ℝ) →
      IntervalIntegrable (fun x : ℝ ↦
        ψ x * cdf μ₂ x * (-Real.log (cdf μ₂ x)) ^ r +
        x * ψ' x * cdf μ₂ x * (-Real.log (cdf μ₂ x)) ^ r +
        x * ψ x * k₂ x * (-Real.log (cdf μ₂ x)) ^ r -
        r * x * ψ x * k₂ x * (-Real.log (cdf μ₂ x)) ^ (r - 1)) volume 0 s := fun r hr ↦
    (intervalIntegrable_iff_integrableOn_Ioo_of_le hs.le).mpr
      ((((hint_t1 r hr).add (hint_t2 r hr)).add (hint_t3 r hr)).sub (hint_t4 r hr))
  have h0 := prop2_3_prh_wfCumPastEntropy hs hη hγ hprh hμ₂ hk₂_nn hk₂_meas hk₂_eq hk₁_pos
    hcdf₁_pos hcdf₁_lt hderiv_K₁ hderiv_ψ
    (htend_0 γ (Or.inl rfl)) (htend_s γ (Or.inl rfl)) (hint_d γ (Or.inl rfl))
    (hint_t1 γ (Or.inl rfl)) (hint_t2 γ (Or.inl rfl)) (hint_t3 γ (Or.inl rfl))
    (hint_t4 γ (Or.inl rfl))
  have hγn : 0 < γ + (n : ℝ) := add_pos_of_pos_of_nonneg hγ (Nat.cast_nonneg n)
  have hn_eq := prop2_3_prh_wfCumPastEntropy hs hη hγn hprh hμ₂ hk₂_nn hk₂_meas hk₂_eq hk₁_pos
    hcdf₁_pos hcdf₁_lt hderiv_K₁ hderiv_ψ
    (htend_0 (γ + n) (Or.inr rfl)) (htend_s (γ + n) (Or.inr rfl)) (hint_d (γ + n) (Or.inr rfl))
    (hint_t1 (γ + n) (Or.inr rfl)) (hint_t2 (γ + n) (Or.inr rfl)) (hint_t3 (γ + n) (Or.inr rfl))
    (hint_t4 (γ + n) (Or.inr rfl))
  have hsign : (-1 : ℝ) ^ n = -((-1 : ℝ) ^ (n - 1)) := by
    conv_lhs => rw [show n = (n - 1) + 1 by omega, pow_succ]
    ring
  rw [h0, hn_eq, hsign]
  ring

private lemma continuousOn_Icc_const_mul_pow_mul_neg_log_rpow
    (C : ℝ) (m : ℕ) {q : ℝ} (hq : 0 < q) :
    ContinuousOn (fun x : ℝ ↦ C * x ^ m * (x * (-Real.log x) ^ q)) (Set.Icc 0 1) :=
  (continuousOn_const.mul (continuousOn_id.pow m)).mul
    (InformationTheory.continuousOn_mul_neg_log_rpow hq)

private lemma tendsto_nhdsGT_zero_of_eqOn_Ioo {f : ℝ → ℝ} (C : ℝ) {m : ℕ} (hm : 1 ≤ m)
    {q : ℝ} (hq : 0 < q)
    (heq : ∀ x ∈ Set.Ioo (0 : ℝ) 1, f x = C * x ^ m * (x * (-Real.log x) ^ q)) :
    Tendsto f (𝓝[>] 0) (𝓝 0) := by
  let g : ℝ → ℝ := fun x ↦ C * x ^ m * (x * (-Real.log x) ^ q)
  have hg0 : g 0 = 0 := by
    have hm0 : m ≠ 0 := by omega
    simp [g, zero_pow hm0]
  have hcont : ContinuousWithinAt g (Set.Icc 0 1) 0 :=
    continuousOn_Icc_const_mul_pow_mul_neg_log_rpow C m hq 0 (Set.left_mem_Icc.mpr zero_le_one)
  have htend_g0 : Tendsto g (𝓝[Set.Icc 0 1] 0) (𝓝 0) := by
    simpa [hg0] using hcont.tendsto
  have hle : 𝓝[>] (0 : ℝ) ≤ 𝓝[Set.Icc 0 1] 0 := by
    rw [← nhdsWithin_Ioo_eq_nhdsGT zero_lt_one]
    exact nhdsWithin_mono _ Set.Ioo_subset_Icc_self
  have htend_g : Tendsto g (𝓝[>] 0) (𝓝 0) := htend_g0.mono_left hle
  refine htend_g.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with x hx
  exact (heq x hx).symm

private lemma tendsto_nhdsLT_one_of_eqOn_Ioo {f : ℝ → ℝ} (C : ℝ) (m : ℕ)
    {q : ℝ} (hq : 0 < q)
    (heq : ∀ x ∈ Set.Ioo (0 : ℝ) 1, f x = C * x ^ m * (x * (-Real.log x) ^ q)) :
    Tendsto f (𝓝[<] 1) (𝓝 0) := by
  let g : ℝ → ℝ := fun x ↦ C * x ^ m * (x * (-Real.log x) ^ q)
  have hg1 : g 1 = 0 := by
    simp [g, Real.log_one, Real.zero_rpow hq.ne']
  have hcont : ContinuousWithinAt g (Set.Icc 0 1) 1 :=
    continuousOn_Icc_const_mul_pow_mul_neg_log_rpow C m hq 1 (Set.right_mem_Icc.mpr zero_le_one)
  have htend_g1 : Tendsto g (𝓝[Set.Icc 0 1] 1) (𝓝 0) := by
    simpa [hg1] using hcont.tendsto
  have hle : 𝓝[<] (1 : ℝ) ≤ 𝓝[Set.Icc 0 1] 1 := by
    rw [← nhdsWithin_Ioo_eq_nhdsLT zero_lt_one]
    exact nhdsWithin_mono _ Set.Ioo_subset_Icc_self
  have htend_g : Tendsto g (𝓝[<] 1) (𝓝 0) := htend_g1.mono_left hle
  refine htend_g.congr' ?_
  filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with x hx
  exact (heq x hx).symm

private lemma integrableOn_Ioo_of_eqOn_Ioo {f : ℝ → ℝ} (C : ℝ) (m : ℕ)
    {q : ℝ} (hq : 0 < q)
    (heq : ∀ x ∈ Set.Ioo (0 : ℝ) 1, f x = C * x ^ m * (x * (-Real.log x) ^ q)) :
    IntegrableOn f (Set.Ioo 0 1) := by
  have hint_g : IntegrableOn (fun x : ℝ ↦ C * x ^ m * (x * (-Real.log x) ^ q)) (Set.Ioo 0 1) :=
    (continuousOn_Icc_const_mul_pow_mul_neg_log_rpow C m hq).integrableOn_Icc.mono_set
      Set.Ioo_subset_Icc_self
  exact hint_g.congr_fun (fun x hx ↦ (heq x hx).symm) measurableSet_Ioo

/-- Unconditional joint-hypothesis witness for Proposition 2.11, Eq. (2.26), Eq. (2.27), and
Proposition 2.12 (`n = 1`) on the power-distribution proportional reversed hazards model
`K₁(x) = x`, `K₂(x) = x²` on `(0, 1)` with `ψ(x) = x`, `η = 2`, `γ = 2`, and `s = 1`. -/
theorem prop2_3_prh_witness_power :
    let μ₁ : Measure ℝ := powerMeasure 1 1
    let μ₂ : Measure ℝ := powerMeasure 1 2
    let k₁ : ℝ → ℝ := (Set.Ioo (0 : ℝ) 1).indicator (fun _ ↦ (1 : ℝ))
    let k₂ : ℝ → ℝ := (Set.Ioo (0 : ℝ) 1).indicator (fun x : ℝ ↦ 2 * x)
    let ψ : ℝ → ℝ := fun x : ℝ ↦ x
    let ψ' : ℝ → ℝ := fun _ : ℝ ↦ (1 : ℝ)
    IsProportionalReversedHazard μ₁ μ₂ 2 ∧
    μ₂ = volume.withDensity (fun x : ℝ ↦ ENNReal.ofReal ((Set.Ioo (0 : ℝ) 1).indicator k₂ x)) ∧
    (∀ x ∈ Set.Ioo (0 : ℝ) 1, 0 ≤ k₂ x) ∧
    Measurable k₂ ∧
    (∀ x ∈ Set.Ioo (0 : ℝ) 1, k₂ x = 2 * (cdf μ₁ x) ^ ((2 : ℝ) - 1) * k₁ x) ∧
    (∀ x ∈ Set.Ioo (0 : ℝ) 1, 0 < k₁ x) ∧
    (∀ x ∈ Set.Ioo (0 : ℝ) 1, 0 < cdf μ₁ x) ∧
    (∀ x ∈ Set.Ioo (0 : ℝ) 1, cdf μ₁ x < 1) ∧
    (∀ x ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt (cdf μ₁) (k₁ x) x) ∧
    (∀ x ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt ψ (ψ' x) x) ∧
    (∀ r : ℝ, r = 2 ∨ r = 2 + 1 →
      Tendsto (fun x : ℝ ↦ x * ψ x * cdf μ₂ x * (-Real.log (cdf μ₂ x)) ^ r) (𝓝[>] 0) (𝓝 0)) ∧
    (∀ r : ℝ, r = 2 ∨ r = 2 + 1 →
      Tendsto (fun x : ℝ ↦ x * ψ x * cdf μ₂ x * (-Real.log (cdf μ₂ x)) ^ r) (𝓝[<] 1) (𝓝 0)) ∧
    (∀ r : ℝ, r = 2 ∨ r = 2 + 1 →
      IntervalIntegrable
        (fun x : ℝ ↦
          ψ x * cdf μ₂ x * (-Real.log (cdf μ₂ x)) ^ r +
          x * ψ' x * cdf μ₂ x * (-Real.log (cdf μ₂ x)) ^ r +
          x * ψ x * k₂ x * (-Real.log (cdf μ₂ x)) ^ r -
          r * x * ψ x * k₂ x * (-Real.log (cdf μ₂ x)) ^ (r - 1)) volume 0 1) ∧
    (∀ r : ℝ, r = 2 ∨ r = 2 + 1 →
      IntegrableOn (fun x ↦ ψ x * cdf μ₂ x * (-Real.log (cdf μ₂ x)) ^ r) (Set.Ioo 0 1)) ∧
    (∀ r : ℝ, r = 2 ∨ r = 2 + 1 →
      IntegrableOn (fun x ↦ x * ψ' x * cdf μ₂ x * (-Real.log (cdf μ₂ x)) ^ r) (Set.Ioo 0 1)) ∧
    (∀ r : ℝ, r = 2 ∨ r = 2 + 1 →
      IntegrableOn (fun x ↦ x * ψ x * k₂ x * (-Real.log (cdf μ₂ x)) ^ r) (Set.Ioo 0 1)) ∧
    (∀ r : ℝ, r = 2 ∨ r = 2 + 1 →
      IntegrableOn (fun x ↦ r * x * ψ x * k₂ x * (-Real.log (cdf μ₂ x)) ^ (r - 1))
        (Set.Ioo 0 1)) ∧
    (wfCumPastEntropy μ₂ ψ 2 (ENNReal.ofReal 1) =
      prhExp1 μ₂ ψ 2 (ENNReal.ofReal 1) -
        prhExp1 μ₂ ψ (2 + 1) (ENNReal.ofReal 1) -
        (2 : ℝ)⁻¹ * prhExp2 μ₁ μ₂ k₁ ψ' (2 + 1) (ENNReal.ofReal 1)) ∧
    (wfCumPastEntropy μ₂ ψ 2 (ENNReal.ofReal 1) =
      -wfCumPastEntropy μ₂ (fun x ↦ x * ψ' x) 2 (ENNReal.ofReal 1) -
        2 * wfCumPastEntropy μ₂
          (fun x ↦ x * ψ x * InformationTheory.reversedHazardRate μ₁ k₁ x) 2 (ENNReal.ofReal 1) +
        2 * wfCumPastEntropy μ₂
          (fun x ↦ x * ψ x * InformationTheory.reversedHazardRate μ₁ k₁ x) (2 - 1)
          (ENNReal.ofReal 1)) ∧
    (wfCumPastEntropy μ₂ ψ (2 + 1) (ENNReal.ofReal 1) =
      prhExp1 μ₂ ψ 2 (ENNReal.ofReal 1) - prhExp1 μ₂ ψ (2 + 2) (ENNReal.ofReal 1) -
        (2 : ℝ)⁻¹ * (prhExp2 μ₁ μ₂ k₁ ψ' (2 + 1) (ENNReal.ofReal 1) +
          prhExp2 μ₁ μ₂ k₁ ψ' (2 + 2) (ENNReal.ofReal 1)) -
        wfCumPastEntropy μ₂ ψ 2 (ENNReal.ofReal 1)) ∧
    (wfCumPastEntropy μ₂ ψ (2 + ((1 : ℕ) : ℝ)) (ENNReal.ofReal 1) =
      prhExp1 μ₂ ψ (2 + ((1 : ℕ) : ℝ)) (ENNReal.ofReal 1) -
        prhExp1 μ₂ ψ (2 + ((1 : ℕ) : ℝ) + 1) (ENNReal.ofReal 1) +
        (-1 : ℝ) ^ ((1 : ℕ) - 1) *
          (prhExp1 μ₂ ψ 2 (ENNReal.ofReal 1) - prhExp1 μ₂ ψ (2 + 1) (ENNReal.ofReal 1)) +
        (2 : ℝ)⁻¹ * ((-1 : ℝ) ^ (1 : ℕ) * prhExp2 μ₁ μ₂ k₁ ψ' (2 + 1) (ENNReal.ofReal 1) -
          prhExp2 μ₁ μ₂ k₁ ψ' (2 + ((1 : ℕ) : ℝ) + 1) (ENNReal.ofReal 1)) +
        (-1 : ℝ) ^ (1 : ℕ) * wfCumPastEntropy μ₂ ψ 2 (ENNReal.ofReal 1)) := by
  intro μ₁ μ₂ k₁ k₂ ψ ψ'
  have hcdf₁_eq : ∀ x ∈ Set.Ioo (0 : ℝ) 1, cdf μ₁ x = x := fun x hx ↦ by
    rw [cdf_powerMeasure_of_mem_Ioo zero_lt_one zero_lt_one hx, div_one, Real.rpow_one]
  have hcdf₂_eq : ∀ x ∈ Set.Ioo (0 : ℝ) 1, cdf μ₂ x = x ^ 2 := fun x hx ↦ by
    rw [cdf_powerMeasure_of_mem_Ioo zero_lt_one (by norm_num) hx, div_one, Real.rpow_two]
  have hlog₂_eq : ∀ (r : ℝ) (x : ℝ), x ∈ Set.Ioo (0 : ℝ) 1 →
      (-Real.log (cdf μ₂ x)) ^ r = (2 : ℝ) ^ r * (-Real.log x) ^ r := fun r x hx ↦ by
    rw [hcdf₂_eq x hx, ← Real.rpow_two, Real.log_rpow hx.1, neg_mul_eq_mul_neg,
      Real.mul_rpow (by norm_num) (neg_nonneg.mpr (Real.log_nonpos hx.1.le hx.2.le))]
  have hprh : IsProportionalReversedHazard μ₁ μ₂ 2 := fun x ↦ by
    by_cases hx0 : x ≤ 0
    · rw [cdf_powerMeasure_of_le_zero zero_lt_one (by norm_num) hx0,
        cdf_powerMeasure_of_le_zero zero_lt_one zero_lt_one hx0,
        Real.zero_rpow (by norm_num)]
    · by_cases hx1 : 1 ≤ x
      · rw [cdf_powerMeasure_of_ge zero_lt_one (by norm_num) hx1,
          cdf_powerMeasure_of_ge zero_lt_one zero_lt_one hx1,
          Real.one_rpow]
      · have hx : x ∈ Set.Ioo (0 : ℝ) 1 := ⟨not_le.mp hx0, not_le.mp hx1⟩
        rw [hcdf₁_eq x hx, hcdf₂_eq x hx, Real.rpow_two]
  have hμ₂ : μ₂ =
      volume.withDensity (fun x : ℝ ↦ ENNReal.ofReal ((Set.Ioo (0 : ℝ) 1).indicator k₂ x)) := by
    let _ := isProbabilityMeasure_powerMeasure zero_lt_one (by norm_num : (0 : ℝ) < 2)
    have hint_k2 : IntegrableOn (fun x : ℝ ↦ 2 * x) (Set.Ioo 0 1) :=
      (continuous_const.mul continuous_id).integrableOn_Ioc.mono_set Set.Ioo_subset_Ioc_self
    have huniv :
        (volume.withDensity (fun x : ℝ ↦ ENNReal.ofReal ((Set.Ioo (0 : ℝ) 1).indicator k₂ x)))
          Set.univ = 1 := by
      rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
        ← ofReal_integral_eq_lintegral_ofReal
          ((integrableOn_iff_integrable_of_support_subset (fun x hx ↦ by
            by_contra h; simp [k₂, h] at hx)).mp
            (hint_k2.congr_fun (fun x hx ↦ by simp [k₂, hx]) measurableSet_Ioo))
          (ae_of_all _ fun x ↦ by
            by_cases hx : x ∈ Set.Ioo (0 : ℝ) 1
            · simp only [k₂, Set.indicator_of_mem hx]; have := hx.1; positivity
            · simp [k₂, hx]),
        integral_indicator measurableSet_Ioo]
      have hval : ∫ x in Set.Ioo (0 : ℝ) 1, k₂ x = 1 := by
        rw [setIntegral_congr_fun measurableSet_Ioo
              (g := fun x : ℝ ↦ 2 * x) (fun x hx ↦ by simp [k₂, hx]),
          integral_const_mul (2 : ℝ) (fun x : ℝ ↦ x),
          ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one,
          integral_id]
        norm_num
      rw [hval, ENNReal.ofReal_one]
    have hprob' : IsProbabilityMeasure
        (volume.withDensity (fun x : ℝ ↦ ENNReal.ofReal ((Set.Ioo (0 : ℝ) 1).indicator k₂ x))) :=
      ⟨huniv⟩
    apply Measure.eq_of_cdf
    ext x
    rw [cdf_eq_real, cdf_eq_real, measureReal_def, measureReal_def,
      withDensity_apply _ measurableSet_Iic,
      ← ofReal_integral_eq_lintegral_ofReal
        (((integrableOn_iff_integrable_of_support_subset (fun y hy ↦ by
            by_contra h; simp [k₂, h] at hy)).mp
            (hint_k2.congr_fun (fun y hy ↦ by simp [k₂, hy]) measurableSet_Ioo)).integrableOn)
        (ae_of_all _ fun y ↦ by
          by_cases hy : y ∈ Set.Ioo (0 : ℝ) 1
          · simp only [k₂, Set.indicator_of_mem hy]; have := hy.1; positivity
          · simp [k₂, hy]),
      ENNReal.toReal_ofReal (setIntegral_nonneg measurableSet_Iic fun y _ ↦ by
        by_cases hy : y ∈ Set.Ioo (0 : ℝ) 1
        · simp only [k₂, Set.indicator_of_mem hy]; have := hy.1; positivity
        · simp [k₂, hy])]
    by_cases hx0 : x ≤ 0
    · rw [← measureReal_def, ← cdf_eq_real,
        cdf_powerMeasure_of_le_zero zero_lt_one (by norm_num) hx0,
        ← integral_indicator measurableSet_Iic]
      exact (integral_eq_zero_of_ae (ae_of_all _ fun y ↦ by
        by_cases hyx : y ∈ Set.Iic x
        · have hnot : y ∉ Set.Ioo (0 : ℝ) 1 := fun h ↦ not_lt.mpr (hyx.trans hx0) h.1
          simp [hyx, hnot]
        · simp [hyx])).symm
    · push Not at hx0
      by_cases hx1 : 1 ≤ x
      · rw [← measureReal_def, ← cdf_eq_real,
          cdf_powerMeasure_of_ge zero_lt_one (by norm_num) hx1]
        have heq : ∫ y in Set.Iic x, (Set.Ioo (0 : ℝ) 1).indicator k₂ y =
            ∫ y in Set.Ioo (0 : ℝ) 1, 2 * y := by
          rw [← integral_indicator measurableSet_Iic, ← integral_indicator measurableSet_Ioo]
          refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
          by_cases hy : y ∈ Set.Ioo (0 : ℝ) 1
          · have hyx : y ∈ Set.Iic x := le_trans hy.2.le hx1
            simp [k₂, hy, hyx]
          · simp [k₂, hy]
        rw [heq, integral_const_mul (2 : ℝ) (fun y : ℝ ↦ y),
          ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one,
          integral_id]
        norm_num
      · push Not at hx1
        have hx : x ∈ Set.Ioo (0 : ℝ) 1 := ⟨hx0, hx1⟩
        rw [← measureReal_def, ← cdf_eq_real, hcdf₂_eq x hx]
        have heq : ∫ y in Set.Iic x, (Set.Ioo (0 : ℝ) 1).indicator k₂ y =
            ∫ y in Set.Ioc (0 : ℝ) x, 2 * y := by
          rw [← integral_indicator measurableSet_Iic, ← integral_indicator measurableSet_Ioc]
          refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
          by_cases hy : y ∈ Set.Ioc (0 : ℝ) x
          · have hy1 : y ∈ Set.Ioo (0 : ℝ) 1 := ⟨hy.1, lt_of_le_of_lt hy.2 hx1⟩
            have hyx : y ∈ Set.Iic x := hy.2
            simp [k₂, hy, hy1, hyx]
          · simp only [Set.indicator_of_notMem hy]
            by_cases hyx : y ∈ Set.Iic x
            · have hy0 : y ≤ 0 := not_lt.mp fun h ↦ hy ⟨h, hyx⟩
              have hy1 : y ∉ Set.Ioo (0 : ℝ) 1 := fun h ↦ not_lt.mpr hy0 h.1
              simp [k₂, hyx, hy1]
            · simp [hyx]
        rw [heq, integral_const_mul (2 : ℝ) (fun y : ℝ ↦ y),
          ← intervalIntegral.integral_of_le hx0.le, integral_id]
        ring
  have hk₂_nn : ∀ x ∈ Set.Ioo (0 : ℝ) 1, 0 ≤ k₂ x := fun x hx ↦ by
    simp only [k₂, Set.indicator_of_mem hx]
    linarith [hx.1]
  have hk₂_meas : Measurable k₂ :=
    (measurable_const.mul measurable_id).indicator measurableSet_Ioo
  have hk₂_eq : ∀ x ∈ Set.Ioo (0 : ℝ) 1, k₂ x = 2 * (cdf μ₁ x) ^ ((2 : ℝ) - 1) * k₁ x :=
    fun x hx ↦ by
      simp only [k₁, k₂, Set.indicator_of_mem hx, hcdf₁_eq x hx]
      norm_num [Real.rpow_one]
  have hk₁_pos : ∀ x ∈ Set.Ioo (0 : ℝ) 1, 0 < k₁ x := fun x hx ↦ by
    simp only [k₁, Set.indicator_of_mem hx]
    exact zero_lt_one
  have hcdf₁_pos : ∀ x ∈ Set.Ioo (0 : ℝ) 1, 0 < cdf μ₁ x := fun x hx ↦ by
    rw [hcdf₁_eq x hx]
    exact hx.1
  have hcdf₁_lt : ∀ x ∈ Set.Ioo (0 : ℝ) 1, cdf μ₁ x < 1 := fun x hx ↦ by
    rw [hcdf₁_eq x hx]
    exact hx.2
  have hderiv_K₁ : ∀ x ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt (cdf μ₁) (k₁ x) x := fun x hx ↦ by
    simp only [k₁, Set.indicator_of_mem hx]
    refine (hasDerivAt_id x).congr_of_eventuallyEq ?_
    filter_upwards [Ioo_mem_nhds hx.1 hx.2] with y hy
    exact hcdf₁_eq y hy
  have hderiv_ψ : ∀ x ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt ψ (ψ' x) x := fun x _ ↦
    hasDerivAt_id x
  have hr_pos : ∀ r : ℝ, r = 2 ∨ r = 2 + 1 → 0 < r := fun r hr ↦ by
    rcases hr with rfl | rfl <;> norm_num
  have hr_sub_pos : ∀ r : ℝ, r = 2 ∨ r = 2 + 1 → 0 < r - 1 := fun r hr ↦ by
    rcases hr with rfl | rfl <;> norm_num
  have htend_0 : ∀ r : ℝ, r = 2 ∨ r = 2 + 1 →
      Tendsto (fun x : ℝ ↦ x * ψ x * cdf μ₂ x * (-Real.log (cdf μ₂ x)) ^ r) (𝓝[>] 0) (𝓝 0) :=
    fun r hr ↦ tendsto_nhdsGT_zero_of_eqOn_Ioo ((2 : ℝ) ^ r) (m := 3) (by norm_num) (hr_pos r hr)
      fun x hx ↦ by
        dsimp only [ψ]
        rw [hlog₂_eq r x hx, hcdf₂_eq x hx]
        ring
  have htend_s : ∀ r : ℝ, r = 2 ∨ r = 2 + 1 →
      Tendsto (fun x : ℝ ↦ x * ψ x * cdf μ₂ x * (-Real.log (cdf μ₂ x)) ^ r) (𝓝[<] 1) (𝓝 0) :=
    fun r hr ↦ tendsto_nhdsLT_one_of_eqOn_Ioo ((2 : ℝ) ^ r) 3 (hr_pos r hr)
      fun x hx ↦ by
        dsimp only [ψ]
        rw [hlog₂_eq r x hx, hcdf₂_eq x hx]
        ring
  have hint_t1 : ∀ r : ℝ, r = 2 ∨ r = 2 + 1 →
      IntegrableOn (fun x ↦ ψ x * cdf μ₂ x * (-Real.log (cdf μ₂ x)) ^ r) (Set.Ioo 0 1) :=
    fun r hr ↦ integrableOn_Ioo_of_eqOn_Ioo ((2 : ℝ) ^ r) 2 (hr_pos r hr)
      fun x hx ↦ by
        dsimp only [ψ]
        rw [hlog₂_eq r x hx, hcdf₂_eq x hx]
        ring
  have hint_t2 : ∀ r : ℝ, r = 2 ∨ r = 2 + 1 →
      IntegrableOn (fun x ↦ x * ψ' x * cdf μ₂ x * (-Real.log (cdf μ₂ x)) ^ r) (Set.Ioo 0 1) :=
    fun r hr ↦ integrableOn_Ioo_of_eqOn_Ioo ((2 : ℝ) ^ r) 2 (hr_pos r hr)
      fun x hx ↦ by
        dsimp only [ψ']
        rw [hlog₂_eq r x hx, hcdf₂_eq x hx]
        ring
  have hint_t3 : ∀ r : ℝ, r = 2 ∨ r = 2 + 1 →
      IntegrableOn (fun x ↦ x * ψ x * k₂ x * (-Real.log (cdf μ₂ x)) ^ r) (Set.Ioo 0 1) :=
    fun r hr ↦ integrableOn_Ioo_of_eqOn_Ioo (2 * (2 : ℝ) ^ r) 2 (hr_pos r hr)
      fun x hx ↦ by
        dsimp only [ψ, k₂]
        rw [Set.indicator_of_mem hx, hlog₂_eq r x hx]
        ring
  have hint_t4 : ∀ r : ℝ, r = 2 ∨ r = 2 + 1 →
      IntegrableOn (fun x ↦ r * x * ψ x * k₂ x * (-Real.log (cdf μ₂ x)) ^ (r - 1))
        (Set.Ioo 0 1) :=
    fun r hr ↦ integrableOn_Ioo_of_eqOn_Ioo (2 * r * (2 : ℝ) ^ (r - 1)) 2 (hr_sub_pos r hr)
      fun x hx ↦ by
        dsimp only [ψ, k₂]
        rw [Set.indicator_of_mem hx, hlog₂_eq (r - 1) x hx]
        ring
  have hint_deriv : ∀ r : ℝ, r = 2 ∨ r = 2 + 1 →
      IntervalIntegrable
        (fun x : ℝ ↦
          ψ x * cdf μ₂ x * (-Real.log (cdf μ₂ x)) ^ r +
          x * ψ' x * cdf μ₂ x * (-Real.log (cdf μ₂ x)) ^ r +
          x * ψ x * k₂ x * (-Real.log (cdf μ₂ x)) ^ r -
          r * x * ψ x * k₂ x * (-Real.log (cdf μ₂ x)) ^ (r - 1)) volume 0 1 := fun r hr ↦
    (intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mpr
      ((((hint_t1 r hr).add (hint_t2 r hr)).add (hint_t3 r hr)).sub (hint_t4 r hr))
  have h23 := prop2_3_prh_wfCumPastEntropy zero_lt_one (by norm_num) (by norm_num)
    hprh hμ₂ hk₂_nn hk₂_meas hk₂_eq hk₁_pos hcdf₁_pos hcdf₁_lt hderiv_K₁ hderiv_ψ
    (htend_0 2 (Or.inl rfl)) (htend_s 2 (Or.inl rfl)) (hint_deriv 2 (Or.inl rfl))
    (hint_t1 2 (Or.inl rfl)) (hint_t2 2 (Or.inl rfl)) (hint_t3 2 (Or.inl rfl))
    (hint_t4 2 (Or.inl rfl))
  have h26 := eq2_26_prh_weight_shift_repaired zero_lt_one (by norm_num) (by norm_num)
    hprh hμ₂ hk₂_nn hk₂_meas hk₂_eq hk₁_pos hcdf₁_pos hcdf₁_lt hderiv_K₁ hderiv_ψ
    (htend_0 2 (Or.inl rfl)) (htend_s 2 (Or.inl rfl)) (hint_deriv 2 (Or.inl rfl))
    (hint_t1 2 (Or.inl rfl)) (hint_t2 2 (Or.inl rfl)) (hint_t3 2 (Or.inl rfl))
    (hint_t4 2 (Or.inl rfl))
  have h27 := eq2_27_prh_recurrence_one zero_lt_one (by norm_num) (by norm_num)
    hprh hμ₂ hk₂_nn hk₂_meas hk₂_eq hk₁_pos hcdf₁_pos hcdf₁_lt hderiv_K₁ hderiv_ψ
    htend_0 htend_s hint_t1 hint_t2 hint_t3 hint_t4
  have h24 := prop2_4_prh_recurrence_nat (γ := 2) (n := 1) le_rfl zero_lt_one
    (by norm_num) (by norm_num)
    hprh hμ₂ hk₂_nn hk₂_meas hk₂_eq hk₁_pos hcdf₁_pos hcdf₁_lt hderiv_K₁ hderiv_ψ
    (Nat.cast_one (R := ℝ) ▸ htend_0) (Nat.cast_one (R := ℝ) ▸ htend_s)
    (Nat.cast_one (R := ℝ) ▸ hint_t1) (Nat.cast_one (R := ℝ) ▸ hint_t2)
    (Nat.cast_one (R := ℝ) ▸ hint_t3) (Nat.cast_one (R := ℝ) ▸ hint_t4)
  exact ⟨hprh, hμ₂, hk₂_nn, hk₂_meas, hk₂_eq, hk₁_pos, hcdf₁_pos, hcdf₁_lt, hderiv_K₁, hderiv_ψ,
    htend_0, htend_s, hint_deriv, hint_t1, hint_t2, hint_t3, hint_t4, h23, h26, h27, h24⟩

end Papers.arxiv_2106_10312

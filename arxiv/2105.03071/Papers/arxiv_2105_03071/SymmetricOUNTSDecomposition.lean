module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Piergiacomo Sabino, "Normal Tempered Stable Processes and the Pricing of Energy Derivatives",
arXiv:2105.03071 (v1), https://arxiv.org/abs/2105.03071. Original paper copyright (c) 2021 the
author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Mathlib.Probability.Distributions.Gamma
public import Papers.arxiv_2105_03071.SymmetricOUNTSProcess
public import TauCeti.Probability.Distributions.CompoundPoisson.Basic

import Mathlib.Probability.Independence.Integration
import TauCeti.MeasureTheory.Integral.Bind
import TauCeti.Probability.Distributions.CompoundPoisson.Transforms
import TauCeti.Probability.Distributions.Gamma.Basic
import TauCeti.Probability.Distributions.Gamma.PDF

/-!
# Exact Compound-Poisson Decomposition of Symmetric OU-NTS Processes

Formalization of the Cufaro Petroni–Sabino exact distributional decomposition and variance-mixture
representation in Section 3 (`\label{sec:ou:ncts}`, Proposition `\label{prop:rv:ou:sncts}` and
Remark `\label{eq:rem:ou:sncts}`) of Piergiacomo Sabino, *Normal Tempered Stable Processes and the
Pricing of Energy Derivatives* (`arXiv:2105.03071v1`, <https://arxiv.org/abs/2105.03071>), under
standard Lean axioms:

1. **Mixing density, Gamma-mixture jump density, and compound Poisson jump law**:
   `ouSNTSMixingDensity`, `ouSNTSJumpDensity`, `ouSNTSJumpIntensity`, and
   `ouSNTSCompoundPoissonMeasure`, together with nonnegativity, measurability, unit-mass
   integration, strict intensity positivity, Laplace transforms, and hierarchical Gamma-mixture
   representation (`map_bind_gamma_eq_withDensity_ouSNTSJumpDensity`).
2. **Exact decomposition of the OU-SNTS convolution and process**: Laplace transform factorization
   $\tilde{Z}_L(t) \stackrel{d}{=} M_1 + M_2$ (`laplace_subordinator_ou_eq_mul`), two-term
   characteristic function decomposition $Z_Y(t) \stackrel{d}{=} N_1 + N_2$
   (`charFun_ouSNTSIntegral_eq_decomp`), and three-term OU-SNTS decomposition
   $N(t) \stackrel{d}{=} a N_0 + N_1 + N_2$ (`charFun_ouSNTSProcess_eq_decomp`).
3. **Single-Gaussian variance-mixture representation and $\sigma$-omission erratum witness**:
   repaired representation $Z_Y(t) \stackrel{d}{=} \sigma X \sqrt{M_1 + M_2}$
   (`charFun_ouSNTSIntegral_eq_scaled_sum_mix`, `map_scaled_sum_mix_eq_map_ouSNTSIntegral`),
   concrete product-space inhabitation of mutually independent $(M_1, M_2, X)$
   (`exists_indep_ouSNTS_decomp_rv`), and refutation of the unscaled formula
   $X \sqrt{M_1 + M_2}$ when $\sigma^2 \ne 1$
   (`charFun_unscaled_snts_mix_ne_charFun_ouSNTSIntegral`,
   `charFun_unscaled_sum_mix_ne_charFun_ouSNTSIntegral`).

## Main declarations

* `Papers.arxiv_2105_03071.ouSNTSMixingDensity`,
  `Papers.arxiv_2105_03071.integral_ouSNTSMixingDensity_eq_one`.
* `Papers.arxiv_2105_03071.ouSNTSJumpDensity`,
  `Papers.arxiv_2105_03071.integral_exp_mul_ouSNTSJumpDensity`,
  `Papers.arxiv_2105_03071.integral_ouSNTSJumpDensity_eq_one`,
  `Papers.arxiv_2105_03071.isProbabilityMeasure_withDensity_ouSNTSJumpDensity`,
  `Papers.arxiv_2105_03071.map_bind_gamma_eq_withDensity_ouSNTSJumpDensity`.
* `Papers.arxiv_2105_03071.ouSNTSJumpIntensity`,
  `Papers.arxiv_2105_03071.ouSNTSJumpIntensity_pos`,
  `Papers.arxiv_2105_03071.ouSNTSCompoundPoissonMeasure`,
  `Papers.arxiv_2105_03071.isProbabilityMeasure_ouSNTSCompoundPoissonMeasure`,
  `Papers.arxiv_2105_03071.integral_exp_mul_ouSNTSCompoundPoissonMeasure`.
* `Papers.arxiv_2105_03071.laplace_subordinator_ou_eq_mul`,
  `Papers.arxiv_2105_03071.charFun_ouSNTSIntegral_eq_decomp`,
  `Papers.arxiv_2105_03071.charFun_ouSNTSProcess_eq_decomp`,
  `Papers.arxiv_2105_03071.charFun_ouSNTSIntegral_eq_scaled_sum_mix`,
  `Papers.arxiv_2105_03071.map_scaled_sum_mix_eq_map_ouSNTSIntegral`,
  `Papers.arxiv_2105_03071.exists_indep_ouSNTS_decomp_rv`,
  `Papers.arxiv_2105_03071.charFun_unscaled_snts_mix_ne_charFun_ouSNTSIntegral`,
  `Papers.arxiv_2105_03071.charFun_unscaled_sum_mix_ne_charFun_ouSNTSIntegral`.

## Source correspondence

* `Sabino_NCTS.tex` (Section 3 `\label{sec:ou:ncts}`,
  lines 507–599, and Algorithm `\label{alg:sim:ou:sncts}`, lines 688–693):
  * `\label{eq:ou:sncts:mixture:rate}`: `ouSNTSMixingDensity`,
    `integral_ouSNTSMixingDensity_eq_one`.
  * `\label{eq:ouncts:jumps}` and Algorithm `\label{alg:sim:ou:sncts}` (Steps 8–10, lines 688–691):
    `ouSNTSJumpDensity`, `integral_exp_mul_ouSNTSJumpDensity`,
    `integral_ouSNTSJumpDensity_eq_one`, `isProbabilityMeasure_withDensity_ouSNTSJumpDensity`,
    `map_bind_gamma_eq_withDensity_ouSNTSJumpDensity`.
  * `\label{eq:ou:ncts:intensity}`: `ouSNTSJumpIntensity`, `ouSNTSJumpIntensity_pos`.
  * `\label{prop:rv:ou:sncts}`,
    `\label{eq:prop:ou:sncts:n2}`: `ouSNTSCompoundPoissonMeasure`,
    `integral_exp_mul_ouSNTSCompoundPoissonMeasure`, `laplace_subordinator_ou_eq_mul`,
    `charFun_ouSNTSIntegral_eq_decomp`, `charFun_ouSNTSProcess_eq_decomp`.
  * `\label{eq:rem:ou:sncts}` and Algorithm `\label{alg:sim:ou:sncts}` (line 693):
    `charFun_ouSNTSIntegral_eq_scaled_sum_mix`, `map_scaled_sum_mix_eq_map_ouSNTSIntegral`,
    `exists_indep_ouSNTS_decomp_rv`, `charFun_unscaled_snts_mix_ne_charFun_ouSNTSIntegral`,
    `charFun_unscaled_sum_mix_ne_charFun_ouSNTSIntegral`.

## Formalization Notes

* In `Sabino_NCTS.tex` (`\label{eq:rem:ou:sncts}`, line 595) and Algorithm
  `\label{alg:sim:ou:sncts}` (line 693), the volatility factor $\sigma$ is omitted from
  $Z_Y(t) \stackrel{d}{=} \sigma X \sqrt{M_1 + M_2}$: the repaired identity holds for all
  $u \in \mathbb{R}$ (`charFun_ouSNTSIntegral_eq_scaled_sum_mix`), whereas the unscaled mixture
  $X \sqrt{M_1 + M_2}$ differs in characteristic function at $u = 1$ whenever $\sigma^2 \ne 1$
  (`charFun_unscaled_snts_mix_ne_charFun_ouSNTSIntegral`,
  `charFun_unscaled_sum_mix_ne_charFun_ouSNTSIntegral`).
-/

public section

noncomputable section

open Filter Function MeasureTheory ProbabilityTheory Set TopologicalSpace
open scoped ENNReal NNReal ProbabilityTheory Real Topology

namespace Papers.arxiv_2105_03071

/-! ### 1. Mixing Density, Gamma-Mixture Jump Density, and Compound Poisson Jump Law -/

section ExactDecomposition

/-- Mixing probability density
$f_V(v) = \frac{\alpha \omega^\alpha}{1 - \omega^\alpha + \omega^\alpha \log \omega^\alpha}
\frac{v^\alpha - 1}{v}$ supported on $v \in [1, 1/\omega]$ for $0 < \alpha < 1$ and
$0 < \omega < 1$, and extended by $0$ elsewhere. -/
def ouSNTSMixingDensity (α ω v : ℝ) : ℝ :=
  if 0 < α ∧ α < 1 ∧ 0 < ω ∧ ω < 1 ∧ 1 ≤ v ∧ v ≤ 1 / ω then
    (α * ω ^ α / (1 - ω ^ α + ω ^ α * Real.log (ω ^ α))) * ((v ^ α - 1) / v)
  else 0

/-- Defining equation for `ouSNTSMixingDensity`. -/
theorem ouSNTSMixingDensity_def (α ω v : ℝ) :
    ouSNTSMixingDensity α ω v =
      if 0 < α ∧ α < 1 ∧ 0 < ω ∧ ω < 1 ∧ 1 ≤ v ∧ v ≤ 1 / ω then
        (α * ω ^ α / (1 - ω ^ α + ω ^ α * Real.log (ω ^ α))) * ((v ^ α - 1) / v)
      else 0 := by rfl

private lemma one_sub_add_mul_log_pos {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) :
    0 < 1 - x + x * Real.log x := by
  have hlog : Real.log (1 / x) < 1 / x - 1 :=
    Real.log_lt_sub_one_of_pos (one_div_pos.mpr hx0) (ne_of_gt (one_lt_one_div hx0 hx1))
  rw [one_div, Real.log_inv] at hlog
  have hmul : x * (-Real.log x) < x * (x⁻¹ - 1) := mul_lt_mul_of_pos_left hlog hx0
  rw [mul_sub, mul_inv_cancel₀ hx0.ne', mul_one] at hmul
  linarith

/-- Nonnegativity of `ouSNTSMixingDensity`. -/
theorem ouSNTSMixingDensity_nonneg (α ω v : ℝ) : 0 ≤ ouSNTSMixingDensity α ω v := by
  rw [ouSNTSMixingDensity_def]; split_ifs with h
  · rcases h with ⟨hα0, _, hω0, hω1, hv1, _⟩
    have hωα0 : 0 < ω ^ α := Real.rpow_pos_of_pos hω0 α
    have hωα1 : ω ^ α < 1 := Real.rpow_lt_one hω0.le hω1 hα0
    have hden : 0 < 1 - ω ^ α + ω ^ α * Real.log (ω ^ α) := one_sub_add_mul_log_pos hωα0 hωα1
    have hvα : 1 ≤ v ^ α := Real.one_le_rpow hv1 hα0.le
    positivity
  · exact le_rfl

/-- Measurability of `ouSNTSMixingDensity α ω`. -/
@[fun_prop] theorem measurable_ouSNTSMixingDensity (α ω : ℝ) :
    Measurable (ouSNTSMixingDensity α ω) := by
  by_cases hp : 0 < α ∧ α < 1 ∧ 0 < ω ∧ ω < 1
  · have heq : ouSNTSMixingDensity α ω = fun v : ℝ ↦
        if v ∈ Icc (1 : ℝ) (1 / ω) then
          (α * ω ^ α / (1 - ω ^ α + ω ^ α * Real.log (ω ^ α))) * ((v ^ α - 1) / v)
        else 0 := by
      ext v; rw [ouSNTSMixingDensity_def]
      exact if_ctx_congr (by simp [hp]) (fun _ ↦ rfl) (fun _ ↦ rfl)
    rw [heq]; exact Measurable.ite measurableSet_Icc (by fun_prop) measurable_const
  · have heq : ouSNTSMixingDensity α ω = fun _ ↦ 0 := by
      ext v; rw [ouSNTSMixingDensity_def]
      exact ite_eq_right fun h ↦ hp ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1⟩
    rw [heq]; exact measurable_const

private lemma integral_Icc_rpow_sub_one_div {α ω : ℝ} (hα0 : 0 < α) (hω0 : 0 < ω)
    (hω1 : ω < 1) :
    (∫ v in (1 : ℝ)..(1 / ω), (v ^ α - 1) / v) =
      (1 - ω ^ α + ω ^ α * Real.log (ω ^ α)) / (α * ω ^ α) := by
  have h1ω : 1 ≤ 1 / ω := (one_le_div hω0).mpr hω1.le
  have hd : ∀ v ∈ uIcc (1 : ℝ) (1 / ω),
      HasDerivAt (fun u : ℝ ↦ u ^ α / α - Real.log u) ((v ^ α - 1) / v) v := by
    intro v hv; rw [uIcc_of_le h1ω] at hv
    have hv0 : 0 < v := zero_lt_one.trans_le hv.1
    have h1 : HasDerivAt (fun u : ℝ ↦ u ^ α / α) (v ^ (α - 1)) v := by
      convert ((Real.hasDerivAt_rpow_const (Or.inl hv0.ne')).div_const α) using 1
      field_simp [hα0.ne']
    convert h1.sub (Real.hasDerivAt_log hv0.ne') using 1
    have hrpow : v ^ (α - 1) = v ^ α / v := by
      rw [Real.rpow_sub hv0, Real.rpow_one]
    rw [hrpow]; ring
  have hcont : ContinuousOn (fun v : ℝ ↦ (v ^ α - 1) / v) (uIcc (1 : ℝ) (1 / ω)) :=
    ((continuousOn_id.rpow_const fun v hv ↦
      Or.inl (zero_lt_one.trans_le ((uIcc_of_le h1ω ▸ hv).1)).ne').sub continuousOn_const).div
      continuousOn_id fun v hv ↦ (zero_lt_one.trans_le ((uIcc_of_le h1ω ▸ hv).1)).ne'
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hcont.intervalIntegrable]
  have hωα0 : 0 < ω ^ α := Real.rpow_pos_of_pos hω0 α
  rw [Real.one_rpow, Real.log_one, sub_zero, one_div, Real.inv_rpow hω0.le, Real.log_inv,
    Real.log_rpow hω0]
  field_simp [hα0.ne', hωα0.ne']; ring

/-- `ouSNTSMixingDensity α ω` integrates to $1$ on $(0, \infty)$ for $0 < \alpha < 1$ and
$0 < \omega < 1$. -/
theorem integral_ouSNTSMixingDensity_eq_one {α ω : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hω0 : 0 < ω) (hω1 : ω < 1) :
    ∫ v in Set.Ioi (0 : ℝ), ouSNTSMixingDensity α ω v = 1 := by
  have h1ω : 1 ≤ 1 / ω := (one_le_div hω0).mpr hω1.le
  have hωα0 : 0 < ω ^ α := Real.rpow_pos_of_pos hω0 α
  have hωα1 : ω ^ α < 1 := Real.rpow_lt_one hω0.le hω1 hα0
  have hden : 0 < 1 - ω ^ α + ω ^ α * Real.log (ω ^ α) := one_sub_add_mul_log_pos hωα0 hωα1
  let C : ℝ := α * ω ^ α / (1 - ω ^ α + ω ^ α * Real.log (ω ^ α))
  have hcongr : EqOn (ouSNTSMixingDensity α ω)
      ((Ioc (1 : ℝ) (1 / ω)).indicator fun v : ℝ ↦ C * ((v ^ α - 1) / v)) (Ioi (0 : ℝ)) := by
    intro v (_ : 0 < v)
    by_cases hv1 : 1 < v ∧ v ≤ 1 / ω
    · rw [indicator_of_mem hv1, ouSNTSMixingDensity_def,
        ite_eq_left ⟨hα0, hα1, hω0, hω1, hv1.1.le, hv1.2⟩]
    · rw [indicator_of_notMem hv1]
      rcases eq_or_ne v 1 with rfl | hne1
      · rw [ouSNTSMixingDensity_def, ite_eq_left ⟨hα0, hα1, hω0, hω1, le_rfl, h1ω⟩]; simp
      · rw [ouSNTSMixingDensity_def, ite_eq_right]
        intro h; exact hv1 ⟨lt_of_le_of_ne h.2.2.2.2.1 (Ne.symm hne1), h.2.2.2.2.2⟩
  have hsub_ioi : Ioc (1 : ℝ) (1 / ω) ⊆ Ioi (0 : ℝ) := fun _ hx ↦ zero_lt_one.trans hx.1
  rw [setIntegral_congr_fun measurableSet_Ioi hcongr,
    setIntegral_indicator measurableSet_Ioc,
    inter_eq_self_of_subset_right hsub_ioi,
    ← intervalIntegral.integral_of_le h1ω, intervalIntegral.integral_const_mul,
    integral_Icc_rpow_sub_one_div hα0 hω0 hω1]
  dsimp only [C]; field_simp [hα0.ne', hωα0.ne', hden.ne']

/-- Jump size probability density
$f_J(x) = \int_1^{1/\omega} \frac{x^{-\alpha} (\beta v)^{1-\alpha} e^{-\beta v x}}
{\Gamma(1-\alpha)} f_V(v)\,dv$ for $0 < \alpha < 1$, $\beta > 0$, $0 < \omega < 1$, and $x > 0$
(extended by $0$ elsewhere). -/
def ouSNTSJumpDensity (α β ω x : ℝ) : ℝ :=
  if 0 < α ∧ α < 1 ∧ 0 < β ∧ 0 < ω ∧ ω < 1 ∧ 0 < x then
    ∫ v in (1 : ℝ)..(1 / ω),
      gammaPDFReal (1 - α) (β * v) x * ouSNTSMixingDensity α ω v
  else 0

/-- Defining equation for `ouSNTSJumpDensity`. -/
theorem ouSNTSJumpDensity_def (α β ω x : ℝ) :
    ouSNTSJumpDensity α β ω x =
      if 0 < α ∧ α < 1 ∧ 0 < β ∧ 0 < ω ∧ ω < 1 ∧ 0 < x then
        ∫ v in (1 : ℝ)..(1 / ω),
          gammaPDFReal (1 - α) (β * v) x * ouSNTSMixingDensity α ω v
      else 0 := by rfl

/-- Nonnegativity of `ouSNTSJumpDensity`. -/
theorem ouSNTSJumpDensity_nonneg (α β ω x : ℝ) : 0 ≤ ouSNTSJumpDensity α β ω x := by
  rw [ouSNTSJumpDensity_def]; split_ifs with h
  · have h1ω : 1 ≤ 1 / ω := (one_le_div h.2.2.2.1).mpr h.2.2.2.2.1.le
    exact intervalIntegral.integral_nonneg h1ω fun v hv ↦
      mul_nonneg (gammaPDFReal_nonneg (by linarith [h.2.1])
        (mul_pos h.2.2.1 (zero_lt_one.trans_le hv.1)) x) (ouSNTSMixingDensity_nonneg α ω v)
  · exact le_rfl

/-- Measurability of `ouSNTSJumpDensity α β ω`. -/
@[fun_prop] theorem measurable_ouSNTSJumpDensity (α β ω : ℝ) :
    Measurable (ouSNTSJumpDensity α β ω) := by
  by_cases hp : 0 < α ∧ α < 1 ∧ 0 < β ∧ 0 < ω ∧ ω < 1
  · have h1ω : 1 ≤ 1 / ω := (one_le_div hp.2.2.2.1).mpr hp.2.2.2.2.le
    have heq : ouSNTSJumpDensity α β ω = fun x : ℝ ↦
        if 0 < x then
          ∫ v in Ioc (1 : ℝ) (1 / ω),
            ((β * v) ^ (1 - α) / Real.Gamma (1 - α) * x ^ (1 - α - 1) * Real.exp (-(β * v * x))) *
              ouSNTSMixingDensity α ω v
        else 0 := by
      ext x; rw [ouSNTSJumpDensity_def]
      by_cases hx : 0 < x
      · rw [ite_eq_left ⟨hp.1, hp.2.1, hp.2.2.1, hp.2.2.2.1, hp.2.2.2.2, hx⟩, ite_eq_left hx,
          intervalIntegral.integral_of_le h1ω]
        exact setIntegral_congr_fun measurableSet_Ioc fun v _ ↦ by
          rw [TauCeti.Probability.gammaPDFReal_of_nonneg hx.le]
      · rw [ite_eq_right fun h ↦ hx h.2.2.2.2.2, ite_eq_right hx]
    rw [heq]; refine Measurable.ite measurableSet_Ioi ?_ measurable_const
    have hm_pair : Measurable (fun p : ℝ × ℝ ↦
        ((β * p.2) ^ (1 - α) / Real.Gamma (1 - α) * p.1 ^ (1 - α - 1) *
          Real.exp (-(β * p.2 * p.1))) * ouSNTSMixingDensity α ω p.2) :=
      (by fun_prop : Measurable fun p : ℝ × ℝ ↦
        (β * p.2) ^ (1 - α) / Real.Gamma (1 - α) * p.1 ^ (1 - α - 1) *
          Real.exp (-(β * p.2 * p.1))).mul
        ((measurable_ouSNTSMixingDensity α ω).comp measurable_snd)
    exact (hm_pair.stronglyMeasurable.integral_prod_right'
      (ν := volume.restrict (Ioc (1 : ℝ) (1 / ω)))).measurable
  · have heq : ouSNTSJumpDensity α β ω = fun _ ↦ 0 := by
      ext x; rw [ouSNTSJumpDensity_def]
      exact ite_eq_right fun h ↦ hp ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1⟩
    rw [heq]; exact measurable_const

private lemma ouSNTSMixingDensity_le_bound {α ω : ℝ} (hα0 : 0 < α)
    (hω0 : 0 < ω) (hω1 : ω < 1) (v : ℝ) :
    ouSNTSMixingDensity α ω v ≤
      α * ω ^ α / (1 - ω ^ α + ω ^ α * Real.log (ω ^ α)) * (ω ^ (-α)) := by
  rw [ouSNTSMixingDensity_def]; split_ifs with h
  · rcases h with ⟨_, _, _, _, hv1, hvω⟩
    have hωα0 : 0 < ω ^ α := Real.rpow_pos_of_pos hω0 α
    have hωα1 : ω ^ α < 1 := Real.rpow_lt_one hω0.le hω1 hα0
    have hden : 0 < 1 - ω ^ α + ω ^ α * Real.log (ω ^ α) := one_sub_add_mul_log_pos hωα0 hωα1
    have hv0 : 0 < v := zero_lt_one.trans_le hv1
    have hratio : (v ^ α - 1) / v ≤ ω ^ (-α) := by
      have h1 : (v ^ α - 1) / v ≤ v ^ α := by
        rw [div_le_iff₀ hv0]
        nlinarith [Real.one_le_rpow hv1 hα0.le]
      have h2 : v ^ α ≤ (1 / ω) ^ α := Real.rpow_le_rpow hv0.le hvω hα0.le
      rw [one_div, Real.inv_rpow hω0.le, ← Real.rpow_neg hω0.le] at h2
      exact h1.trans h2
    exact mul_le_mul_of_nonneg_left hratio (by positivity)
  · have hωα0 : 0 < ω ^ α := Real.rpow_pos_of_pos hω0 α
    have hωα1 : ω ^ α < 1 := Real.rpow_lt_one hω0.le hω1 hα0
    have hden : 0 < 1 - ω ^ α + ω ^ α * Real.log (ω ^ α) := one_sub_add_mul_log_pos hωα0 hωα1
    positivity

private lemma gammaPDFReal_mul_ouSNTSMixingDensity_le {α β ω x v : ℝ} (hα0 : 0 < α)
    (hα1 : α < 1) (hβ : 0 < β) (hω0 : 0 < ω) (hω1 : ω < 1)
    (hx0 : 0 < x) (hv1 : 1 < v) (hv2 : v ≤ 1 / ω) :
    ProbabilityTheory.gammaPDFReal (1 - α) (β * v) x * ouSNTSMixingDensity α ω v ≤
      (ω ^ (α - 1) *
        (α * ω ^ α / (1 - ω ^ α + ω ^ α * Real.log (ω ^ α)) * (ω ^ (-α)))) *
        ProbabilityTheory.gammaPDFReal (1 - α) β x := by
  have h1α : 0 < 1 - α := by linarith
  have hΓ : 0 < Real.Gamma (1 - α) := Real.Gamma_pos_of_pos h1α
  have hgam_le :
      ProbabilityTheory.gammaPDFReal (1 - α) (β * v) x ≤
        ω ^ (α - 1) * ProbabilityTheory.gammaPDFReal (1 - α) β x := by
    rw [TauCeti.Probability.gammaPDFReal_of_nonneg hx0.le,
      TauCeti.Probability.gammaPDFReal_of_nonneg hx0.le]
    have hbv_le : (β * v) ^ (1 - α) ≤ ω ^ (α - 1) * β ^ (1 - α) := by
      have h1 : β * v ≤ ω⁻¹ * β :=
        (mul_le_mul_of_nonneg_left hv2 hβ.le).trans_eq (by rw [one_div]; ring)
      calc (β * v) ^ (1 - α) ≤ (ω⁻¹ * β) ^ (1 - α) :=
            Real.rpow_le_rpow (by positivity) h1 h1α.le
        _ = ω ^ (α - 1) * β ^ (1 - α) := by
            rw [Real.mul_rpow (inv_nonneg.mpr hω0.le) hβ.le, Real.inv_rpow hω0.le,
              ← Real.rpow_neg hω0.le, show -(1 - α) = α - 1 by ring]
    have hexp_v : Real.exp (-(β * v * x)) ≤ Real.exp (-(β * x)) :=
      Real.exp_le_exp.mpr (neg_le_neg (by
        calc β * x = β * 1 * x := by ring
          _ ≤ β * v * x :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hv1.le hβ.le) hx0.le))
    have hcoef_le : (β * v) ^ (1 - α) / Real.Gamma (1 - α) * x ^ (1 - α - 1) ≤
        (ω ^ (α - 1) * β ^ (1 - α)) / Real.Gamma (1 - α) * x ^ (1 - α - 1) :=
      mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hbv_le hΓ.le)
        (Real.rpow_nonneg hx0.le _)
    calc (β * v) ^ (1 - α) / Real.Gamma (1 - α) * x ^ (1 - α - 1) * Real.exp (-(β * v * x))
      _ ≤ (ω ^ (α - 1) * β ^ (1 - α)) / Real.Gamma (1 - α) * x ^ (1 - α - 1) *
            Real.exp (-(β * x)) :=
          mul_le_mul hcoef_le hexp_v (Real.exp_nonneg _) (by positivity)
      _ = ω ^ (α - 1) * (β ^ (1 - α) / Real.Gamma (1 - α) * x ^ (1 - α - 1) *
            Real.exp (-(β * x))) := by ring
  calc ProbabilityTheory.gammaPDFReal (1 - α) (β * v) x * ouSNTSMixingDensity α ω v
    _ ≤ (ω ^ (α - 1) * ProbabilityTheory.gammaPDFReal (1 - α) β x) *
          (α * ω ^ α / (1 - ω ^ α + ω ^ α * Real.log (ω ^ α)) * (ω ^ (-α))) :=
        mul_le_mul hgam_le (ouSNTSMixingDensity_le_bound hα0 hω0 hω1 v)
          (ouSNTSMixingDensity_nonneg α ω v)
          (mul_nonneg (Real.rpow_nonneg hω0.le _)
            (ProbabilityTheory.gammaPDFReal_nonneg h1α hβ x))
    _ = (ω ^ (α - 1) *
          (α * ω ^ α / (1 - ω ^ α + ω ^ α * Real.log (ω ^ α)) * (ω ^ (-α)))) *
          ProbabilityTheory.gammaPDFReal (1 - α) β x := by ring

/-- Laplace transform of `ouSNTSJumpDensity α β ω` for $\lambda \ge 0$:
$\int_0^\infty e^{-\lambda x} f_J(x)\,dx = \int_1^{1/\omega}
(1 + \frac{\lambda}{\beta v})^{\alpha - 1} f_V(v)\,dv$. -/
theorem integral_exp_mul_ouSNTSJumpDensity {α β ω lam : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hβ : 0 < β) (hω0 : 0 < ω) (hω1 : ω < 1) (hlam : 0 ≤ lam) :
    ∫ x in Set.Ioi (0 : ℝ), Real.exp (-lam * x) * ouSNTSJumpDensity α β ω x =
      ∫ v in (1 : ℝ)..(1 / ω),
        (1 + lam / (β * v)) ^ (α - 1) * ouSNTSMixingDensity α ω v := by
  have h1α : 0 < 1 - α := by linarith
  have h1ω : 1 ≤ 1 / ω := (one_le_div hω0).mpr hω1.le
  let ker (x v : ℝ) : ℝ :=
    Real.exp (-lam * x) *
      ((β * v) ^ (1 - α) / Real.Gamma (1 - α) * x ^ (1 - α - 1) * Real.exp (-(β * v * x))) *
      ouSNTSMixingDensity α ω v
  have hcongr_x : EqOn (fun x : ℝ ↦ Real.exp (-lam * x) * ouSNTSJumpDensity α β ω x)
      (fun x : ℝ ↦ ∫ v in Ioc (1 : ℝ) (1 / ω), ker x v) (Ioi (0 : ℝ)) := by
    intro x (hx : 0 < x); dsimp only [ker]
    rw [ouSNTSJumpDensity_def, ite_eq_left ⟨hα0, hα1, hβ, hω0, hω1, hx⟩,
      intervalIntegral.integral_of_le h1ω, ← integral_const_mul]
    exact setIntegral_congr_fun measurableSet_Ioc fun v _ ↦ by
      rw [TauCeti.Probability.gammaPDFReal_of_nonneg hx.le]; ring
  rw [setIntegral_congr_fun measurableSet_Ioi hcongr_x]
  have hm_pair : Measurable (uncurry ker) :=
    ((by fun_prop : Measurable fun p : ℝ × ℝ ↦
      Real.exp (-lam * p.1) *
        ((β * p.2) ^ (1 - α) / Real.Gamma (1 - α) * p.1 ^ (1 - α - 1) *
          Real.exp (-(β * p.2 * p.1)))).mul
      ((measurable_ouSNTSMixingDensity α ω).comp measurable_snd))
  let M_V : ℝ := α * ω ^ α / (1 - ω ^ α + ω ^ α * Real.log (ω ^ α)) * (ω ^ (-α))
  have hM_V : 0 ≤ M_V := (ouSNTSMixingDensity_nonneg α ω 1).trans
    (ouSNTSMixingDensity_le_bound hα0 hω0 hω1 1)
  have hgam_ioi : IntegrableOn (fun x : ℝ ↦ gammaPDFReal (1 - α) β x) (Ioi 0) :=
    (TauCeti.Probability.integrable_gammaPDFReal h1α hβ).integrableOn
  have hdom_prod : Integrable (uncurry fun x v : ℝ ↦
      (ω ^ (α - 1) * M_V) * gammaPDFReal (1 - α) β x)
      ((volume.restrict (Ioi (0 : ℝ))).prod (volume.restrict (Ioc (1 : ℝ) (1 / ω)))) :=
    ((hgam_ioi.const_mul (ω ^ (α - 1) * M_V)).mul_prod
      (integrableOn_const (hs := measure_Ioc_lt_top.ne) (C := (1 : ℝ)))).congr
      (ae_of_all _ fun ⟨x, _⟩ ↦ by dsimp [uncurry]; ring)
  have hint_prod : Integrable (uncurry ker)
      ((volume.restrict (Ioi (0 : ℝ))).prod (volume.restrict (Ioc (1 : ℝ) (1 / ω)))) := by
    rw [Measure.prod_restrict] at hdom_prod ⊢
    refine hdom_prod.mono' hm_pair.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem (measurableSet_Ioi.prod measurableSet_Ioc)] with ⟨x, v⟩ hmem
    have hx0 : 0 < x := hmem.1
    have hβv : 0 < β * v := mul_pos hβ (zero_lt_one.trans hmem.2.1)
    have hker_eq : ker x v =
        Real.exp (-lam * x) * (gammaPDFReal (1 - α) (β * v) x * ouSNTSMixingDensity α ω v) := by
      dsimp only [ker]; rw [TauCeti.Probability.gammaPDFReal_of_nonneg hx0.le]; ring
    have hnn : 0 ≤ ker x v := by
      rw [hker_eq]
      exact mul_nonneg (Real.exp_nonneg _)
        (mul_nonneg (gammaPDFReal_nonneg h1α hβv x) (ouSNTSMixingDensity_nonneg α ω v))
    rw [uncurry_apply_pair, Real.norm_of_nonneg hnn, hker_eq]
    have hexp1 : Real.exp (-lam * x) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
    calc Real.exp (-lam * x) * (gammaPDFReal (1 - α) (β * v) x * ouSNTSMixingDensity α ω v)
      _ ≤ 1 * ((ω ^ (α - 1) * M_V) * gammaPDFReal (1 - α) β x) :=
          mul_le_mul hexp1
            (gammaPDFReal_mul_ouSNTSMixingDensity_le hα0 hα1 hβ hω0 hω1 hx0 hmem.2.1 hmem.2.2)
            (mul_nonneg (gammaPDFReal_nonneg h1α hβv x) (ouSNTSMixingDensity_nonneg α ω v))
            zero_le_one
      _ = (ω ^ (α - 1) * M_V) * gammaPDFReal (1 - α) β x := by ring
  rw [integral_integral_swap hint_prod]
  have hinner_v : ∀ v ∈ Ioc (1 : ℝ) (1 / ω),
      (∫ x in Ioi (0 : ℝ), ker x v) =
      (1 + lam / (β * v)) ^ (α - 1) * ouSNTSMixingDensity α ω v := by
    intro v hv
    have hv0 : 0 < v := zero_lt_one.trans hv.1
    have hβv : 0 < β * v := mul_pos hβ hv0
    have hcongr_v : EqOn (fun x : ℝ ↦ ker x v)
        (fun x : ℝ ↦ ouSNTSMixingDensity α ω v *
          (gammaPDFReal (1 - α) (β * v) x * Real.exp (-lam * x))) (Ioi 0) :=
      fun x (hx : 0 < x) ↦ by
        dsimp only [ker]; rw [TauCeti.Probability.gammaPDFReal_of_nonneg hx.le]; ring
    rw [setIntegral_congr_fun measurableSet_Ioi hcongr_v, integral_const_mul]
    have hmgf := TauCeti.Probability.mgf_id_gammaMeasure h1α hβv (t := -lam) (by linarith)
    rw [mgf, TauCeti.Probability.integral_gammaMeasure_eq_integral_Ioi h1α hβv] at hmgf
    have hreal_mgf :
        (∫ x in Ioi (0 : ℝ), gammaPDFReal (1 - α) (β * v) x * Real.exp (-lam * x)) =
          (1 + lam / (β * v)) ^ (α - 1) := by
      refine (setIntegral_congr_fun measurableSet_Ioi fun x (hx : 0 < x) ↦ ?_).trans
        (hmgf.trans ?_)
      · rw [TauCeti.Probability.gammaPDFReal_of_nonneg hx.le, smul_eq_mul, id_eq]
      · congr 1 <;> ring
    rw [hreal_mgf, mul_comm]
  rw [setIntegral_congr_fun measurableSet_Ioc hinner_v, ← intervalIntegral.integral_of_le h1ω]

private lemma integral_Ioc_ouSNTSMixingDensity_eq_one {α ω : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hω0 : 0 < ω) (hω1 : ω < 1) :
    ∫ v in Ioc (1 : ℝ) (1 / ω), ouSNTSMixingDensity α ω v = 1 := by
  have h1ω : 1 ≤ 1 / ω := (one_le_div hω0).mpr hω1.le
  have hsub : Ioc (1 : ℝ) (1 / ω) ⊆ Ioi 0 := fun _ hx ↦ zero_lt_one.trans hx.1
  have heq : (∫ v in Ioc (1 : ℝ) (1 / ω), ouSNTSMixingDensity α ω v) =
      ∫ v in Ioi (0 : ℝ), ouSNTSMixingDensity α ω v := by
    rw [← integral_indicator measurableSet_Ioc, ← integral_indicator measurableSet_Ioi]
    refine MeasureTheory.integral_congr_ae (ae_of_all _ fun v ↦ ?_)
    by_cases hv : v ∈ Ioc (1 : ℝ) (1 / ω)
    · rw [indicator_of_mem hv, indicator_of_mem (hsub hv)]
    · rw [indicator_of_notMem hv]
      by_cases hv0 : v ∈ Ioi (0 : ℝ)
      · rw [indicator_of_mem hv0]
        rcases eq_or_ne v 1 with rfl | hne1
        · rw [ouSNTSMixingDensity_def, ite_eq_left ⟨hα0, hα1, hω0, hω1, le_rfl, h1ω⟩]; simp
        · rw [ouSNTSMixingDensity_def, ite_eq_right]
          intro h; exact hv ⟨lt_of_le_of_ne h.2.2.2.2.1 (Ne.symm hne1), h.2.2.2.2.2⟩
      · rw [indicator_of_notMem hv0]
  exact heq.trans (integral_ouSNTSMixingDensity_eq_one hα0 hα1 hω0 hω1)

/-- `ouSNTSJumpDensity α β ω` integrates to $1$ on $(0, \infty)$ for $0 < \alpha < 1$,
$\beta > 0$, and $0 < \omega < 1$. -/
theorem integral_ouSNTSJumpDensity_eq_one {α β ω : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hβ : 0 < β) (hω0 : 0 < ω) (hω1 : ω < 1) :
    ∫ x in Set.Ioi (0 : ℝ), ouSNTSJumpDensity α β ω x = 1 := by
  have h1ω : 1 ≤ 1 / ω := (one_le_div hω0).mpr hω1.le
  have h0 := integral_exp_mul_ouSNTSJumpDensity hα0 hα1 hβ hω0 hω1 le_rfl
  simp only [neg_zero, zero_mul, Real.exp_zero, one_mul, zero_div, add_zero, Real.one_rpow] at h0
  rw [h0, intervalIntegral.integral_of_le h1ω]
  exact integral_Ioc_ouSNTSMixingDensity_eq_one hα0 hα1 hω0 hω1

/-- The jump measure `volume.withDensity (ENNReal.ofReal ∘ ouSNTSJumpDensity α β ω)` is a
probability measure for $0 < \alpha < 1$, $\beta > 0$, and $0 < \omega < 1$. -/
theorem isProbabilityMeasure_withDensity_ouSNTSJumpDensity {α β ω : ℝ} (hα0 : 0 < α)
    (hα1 : α < 1) (hβ : 0 < β) (hω0 : 0 < ω) (hω1 : ω < 1) :
    IsProbabilityMeasure
      (volume.withDensity fun x ↦ ENNReal.ofReal (ouSNTSJumpDensity α β ω x)) := by
  refine ⟨?_⟩
  rw [withDensity_apply _ MeasurableSet.univ]
  have hzero : ∫⁻ x in Iic (0 : ℝ), ENNReal.ofReal (ouSNTSJumpDensity α β ω x) = 0 := by
    rw [setLIntegral_congr_fun measurableSet_Iic fun x hx ↦ by
      rw [ouSNTSJumpDensity_def, ite_eq_right fun h ↦ not_lt_of_ge hx h.2.2.2.2.2,
        ENNReal.ofReal_zero], lintegral_zero]
  have huniv : (univ : Set ℝ) = Iic 0 ∪ Ioi 0 := (Iic_union_Ioi).symm
  rw [huniv, lintegral_union measurableSet_Ioi (Set.Iic_disjoint_Ioi le_rfl), hzero, zero_add]
  have hint : IntegrableOn (ouSNTSJumpDensity α β ω) (Ioi 0) := by
    have hpos : ∫ x in Ioi (0 : ℝ), ouSNTSJumpDensity α β ω x = 1 :=
      integral_ouSNTSJumpDensity_eq_one hα0 hα1 hβ hω0 hω1
    by_contra hnot
    have hundef : ∫ x in Ioi (0 : ℝ), ouSNTSJumpDensity α β ω x = 0 := integral_undef hnot
    linarith
  rw [← ofReal_integral_eq_lintegral_ofReal hint
    (.of_forall fun x ↦ ouSNTSJumpDensity_nonneg α β ω x),
    integral_ouSNTSJumpDensity_eq_one hα0 hα1 hβ hω0 hω1, ENNReal.ofReal_one]

/-- Compound Poisson jump intensity
$\Lambda_\omega = \frac{c \beta^\alpha \Gamma(1 - \alpha)}{2 b \alpha^2 \omega^\alpha}
(1 - \omega^\alpha + \omega^\alpha \log \omega^\alpha)$ with $\omega = e^{-2bt}$. -/
def ouSNTSJumpIntensity (α β c b t : ℝ) : ℝ :=
  let ω : ℝ := Real.exp (-2 * b * t)
  (c * β ^ α * Real.Gamma (1 - α) / (2 * b * α ^ 2 * ω ^ α)) *
    (1 - ω ^ α + ω ^ α * Real.log (ω ^ α))

/-- Defining equation for `ouSNTSJumpIntensity`. -/
theorem ouSNTSJumpIntensity_def (α β c b t : ℝ) :
    ouSNTSJumpIntensity α β c b t =
      let ω : ℝ := Real.exp (-2 * b * t)
      (c * β ^ α * Real.Gamma (1 - α) / (2 * b * α ^ 2 * ω ^ α)) *
        (1 - ω ^ α + ω ^ α * Real.log (ω ^ α)) := by rfl

/-- Strict positivity of `ouSNTSJumpIntensity` for $0 < \alpha < 1$, $\beta > 0$, $c > 0$,
$b > 0$, and $t > 0$. -/
theorem ouSNTSJumpIntensity_pos {α β c b t : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hβ : 0 < β) (hc : 0 < c) (hb : 0 < b) (ht : 0 < t) :
    0 < ouSNTSJumpIntensity α β c b t := by
  rw [ouSNTSJumpIntensity_def]; dsimp only
  let ω : ℝ := Real.exp (-2 * b * t)
  have hω0 : 0 < ω := Real.exp_pos _
  have hω1 : ω < 1 := Real.exp_lt_one_iff.mpr (by nlinarith)
  have hωα0 : 0 < ω ^ α := Real.rpow_pos_of_pos hω0 α
  have hωα1 : ω ^ α < 1 := Real.rpow_lt_one hω0.le hω1 hα0
  have hΓ : 0 < Real.Gamma (1 - α) := Real.Gamma_pos_of_pos (by linarith)
  have hden : 0 < 1 - ω ^ α + ω ^ α * Real.log (ω ^ α) := one_sub_add_mul_log_pos hωα0 hωα1
  positivity

/-- Compound Poisson distribution of $M_2 = \sum_{k=0}^{P_\omega} J_k$ with Poisson rate
`ouSNTSJumpIntensity α β c b t` and jump density `ouSNTSJumpDensity α β (exp (-2 * b * t))`. -/
def ouSNTSCompoundPoissonMeasure (α β c b t : ℝ) : Measure ℝ :=
  TauCeti.Probability.compoundPoissonMeasure (ouSNTSJumpIntensity α β c b t).toNNReal
    (volume.withDensity fun x ↦ ENNReal.ofReal (ouSNTSJumpDensity α β (Real.exp (-2 * b * t)) x))

/-- Defining equation for `ouSNTSCompoundPoissonMeasure`. -/
theorem ouSNTSCompoundPoissonMeasure_def (α β c b t : ℝ) :
    ouSNTSCompoundPoissonMeasure α β c b t =
      TauCeti.Probability.compoundPoissonMeasure (ouSNTSJumpIntensity α β c b t).toNNReal
        (volume.withDensity fun x ↦
          ENNReal.ofReal (ouSNTSJumpDensity α β (Real.exp (-2 * b * t)) x)) := by rfl

/-- `ouSNTSCompoundPoissonMeasure α β c b t` is a probability measure for $0 < \alpha < 1$,
$\beta > 0$, $b > 0$, and $t > 0$. -/
theorem isProbabilityMeasure_ouSNTSCompoundPoissonMeasure {α β c b t : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hβ : 0 < β) (hb : 0 < b) (ht : 0 < t) :
    IsProbabilityMeasure (ouSNTSCompoundPoissonMeasure α β c b t) := by
  have hω0 : 0 < Real.exp (-2 * b * t) := Real.exp_pos _
  have hω1 : Real.exp (-2 * b * t) < 1 := Real.exp_lt_one_iff.mpr (by nlinarith)
  have := isProbabilityMeasure_withDensity_ouSNTSJumpDensity hα0 hα1 hβ hω0 hω1
  rw [ouSNTSCompoundPoissonMeasure_def]; infer_instance

private lemma ouSNTSCompoundPoissonMeasure_Iio_zero (α β c b t : ℝ) :
    ouSNTSCompoundPoissonMeasure α β c b t (Iio 0) = 0 := by
  rw [ouSNTSCompoundPoissonMeasure_def,
    TauCeti.Probability.compoundPoissonMeasure_apply_eq_tsum, tsum_eq_zero_iff]
  intro n
  have hconv : ((volume.withDensity fun x ↦
      ENNReal.ofReal (ouSNTSJumpDensity α β (Real.exp (-2 * b * t)) x)).convolutionPower n)
      (Iio 0) = 0 := by
    induction n with
    | zero => simp [Measure.convolutionPower_zero]
    | succ n ih =>
        rw [Measure.convolutionPower_succ, Measure.conv,
          Measure.map_apply (by fun_prop) measurableSet_Iio]
        have hsub : ((fun p : ℝ × ℝ ↦ p.1 + p.2) ⁻¹' Iio 0) ⊆
            (Iio 0 ×ˢ univ) ∪ (univ ×ˢ Iio 0) := by
          rintro ⟨x, y⟩ (hxy : x + y < 0)
          by_cases hx : x < 0
          · exact Or.inl ⟨hx, mem_univ _⟩
          · push Not at hx
            exact Or.inr ⟨mem_univ _, show y < 0 by linarith⟩
        refine measure_mono_null hsub (measure_union_null ?_ ?_)
        · rw [Measure.prod_prod, ih, zero_mul]
        · rw [Measure.prod_prod, withDensity_apply _ measurableSet_Iio,
            setLIntegral_congr_fun measurableSet_Iio fun x hx ↦ by
              rw [ouSNTSJumpDensity_def, ite_eq_right fun h ↦ not_lt_of_ge (le_of_lt hx)
                h.2.2.2.2.2, ENNReal.ofReal_zero], lintegral_zero, mul_zero]
  rw [hconv, mul_zero]

private lemma continuousOn_inv_base {β ω lam : ℝ} (hβ : 0 < β) (h1ω : 1 ≤ 1 / ω)
    (hlam : 0 ≤ lam) :
    ContinuousOn (fun u : ℝ ↦ 1 + lam / (β * u)) (uIcc 1 (1 / ω)) ∧
      ∀ u ∈ uIcc 1 (1 / ω), 1 + lam / (β * u) ≠ 0 := by
  refine ⟨continuousOn_const.add (continuousOn_const.div (continuousOn_const.mul continuousOn_id)
    fun u hu ↦ mul_ne_zero hβ.ne' (zero_lt_one.trans_le ((uIcc_of_le h1ω ▸ hu).1)).ne'),
    fun u hu ↦ ?_⟩
  have hu0 : 0 < u := zero_lt_one.trans_le ((uIcc_of_le h1ω ▸ hu).1)
  positivity

/-- Laplace transform of `ouSNTSCompoundPoissonMeasure α β c b t` at $\lambda \ge 0$. -/
theorem integral_exp_mul_ouSNTSCompoundPoissonMeasure {α β c b t lam : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hβ : 0 < β) (hc : 0 < c) (hb : 0 < b) (ht : 0 < t)
    (hlam : 0 ≤ lam) :
    ∫ x, Real.exp (-lam * x) ∂(ouSNTSCompoundPoissonMeasure α β c b t) =
      Real.exp (-(c * β ^ α * Real.Gamma (1 - α) / (2 * α * b)) *
        ∫ v in (1 : ℝ)..(1 / Real.exp (-2 * b * t)),
          (1 - (1 + lam / (β * v)) ^ (α - 1)) * ((v ^ α - 1) / v)) := by
  let ω : ℝ := Real.exp (-2 * b * t)
  have hω0 : 0 < ω := Real.exp_pos _
  have hω1 : ω < 1 := Real.exp_lt_one_iff.mpr (by nlinarith)
  have h1ω : 1 ≤ 1 / ω := (one_le_div hω0).mpr hω1.le
  let μJ : Measure ℝ := volume.withDensity fun x ↦ ENNReal.ofReal (ouSNTSJumpDensity α β ω x)
  have : IsProbabilityMeasure μJ :=
    isProbabilityMeasure_withDensity_ouSNTSJumpDensity hα0 hα1 hβ hω0 hω1
  have hΛ_pos : 0 < ouSNTSJumpIntensity α β c b t :=
    ouSNTSJumpIntensity_pos hα0 hα1 hβ hc hb ht
  have hint_J : Integrable (fun x : ℝ ↦ Real.exp (-lam * x)) μJ := by
    refine Integrable.of_bound (by fun_prop) 1 ?_
    have hle0 : μJ (Iic 0) = 0 := by
      rw [withDensity_apply _ measurableSet_Iic,
        setLIntegral_congr_fun measurableSet_Iic fun x hx ↦ by
          rw [ouSNTSJumpDensity_def, ite_eq_right fun h ↦ not_lt_of_ge hx h.2.2.2.2.2,
            ENNReal.ofReal_zero], lintegral_zero]
    filter_upwards [ae_iff.mpr (measure_mono_null
      (fun x (hx : ¬ 0 ≤ x) ↦ le_of_lt (not_le.mp hx)) hle0)] with x hx
    rw [Real.norm_of_nonneg (Real.exp_nonneg _), Real.exp_le_one_iff]; nlinarith
  have hint_cp := TauCeti.Probability.integrable_exp_mul_compoundPoissonMeasure
    (f := AddMonoidHom.id ℝ) (ouSNTSJumpIntensity α β c b t).toNNReal measurable_id
    (t := -lam) hint_J
  have hmgf := TauCeti.Probability.mgf_compoundPoissonMeasure
    (f := AddMonoidHom.id ℝ) (ouSNTSJumpIntensity α β c b t).toNNReal measurable_id (t := -lam)
    hint_cp
  simp only [mgf, AddMonoidHom.id_apply, Real.coe_toNNReal _ hΛ_pos.le] at hmgf
  rw [ouSNTSCompoundPoissonMeasure_def, hmgf]; congr 1
  have hJ_int : (∫ x, Real.exp (-lam * x) ∂μJ) =
      ∫ v in (1 : ℝ)..(1 / ω),
        (1 + lam / (β * v)) ^ (α - 1) * ouSNTSMixingDensity α ω v := by
    have huniv : (univ : Set ℝ) = Iic 0 ∪ Ioi 0 := (Iic_union_Ioi).symm
    have hzero : ∫ x in Iic (0 : ℝ), Real.exp (-lam * x) ∂μJ = 0 := by
      have hμ0 : μJ (Iic 0) = 0 := by
        rw [withDensity_apply _ measurableSet_Iic,
          setLIntegral_congr_fun measurableSet_Iic fun x hx ↦ by
            rw [ouSNTSJumpDensity_def, ite_eq_right fun h ↦ not_lt_of_ge hx h.2.2.2.2.2,
              ENNReal.ofReal_zero], lintegral_zero]
      rw [setIntegral_measure_zero _ hμ0]
    rw [← setIntegral_univ, huniv, setIntegral_union (Set.Iic_disjoint_Ioi le_rfl)
      measurableSet_Ioi hint_J.integrableOn hint_J.integrableOn, hzero, zero_add]
    dsimp only [μJ]
    rw [restrict_withDensity measurableSet_Ioi,
      integral_withDensity_eq_integral_toReal_smul
        (measurable_ouSNTSJumpDensity α β ω).ennreal_ofReal
        (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
    simp_rw [ENNReal.toReal_ofReal (ouSNTSJumpDensity_nonneg α β ω _), smul_eq_mul,
      mul_comm (ouSNTSJumpDensity α β ω _)]
    exact integral_exp_mul_ouSNTSJumpDensity hα0 hα1 hβ hω0 hω1 hlam
  obtain ⟨hinv_c, hinv_ne⟩ := continuousOn_inv_base hβ h1ω hlam
  have hmix_base : ContinuousOn (fun u : ℝ ↦
      (α * ω ^ α / (1 - ω ^ α + ω ^ α * Real.log (ω ^ α))) * ((u ^ α - 1) / u))
      (uIcc 1 (1 / ω)) :=
    continuousOn_const.mul (((continuousOn_id.rpow_const fun u hu ↦
      Or.inl (zero_lt_one.trans_le ((uIcc_of_le h1ω ▸ hu).1)).ne').sub continuousOn_const).div
      continuousOn_id fun u hu ↦ (zero_lt_one.trans_le ((uIcc_of_le h1ω ▸ hu).1)).ne')
  have hmix_cont : ContinuousOn (ouSNTSMixingDensity α ω) (uIcc 1 (1 / ω)) :=
    hmix_base.congr fun u hu ↦ by
      rw [uIcc_of_le h1ω] at hu
      rw [ouSNTSMixingDensity_def, ite_eq_left ⟨hα0, hα1, hω0, hω1, hu.1, hu.2⟩]
  have hint_f1 : IntervalIntegrable (fun v : ℝ ↦
      (1 + lam / (β * v)) ^ (α - 1) * ouSNTSMixingDensity α ω v) volume 1 (1 / ω) :=
    ((hinv_c.rpow_const fun u hu ↦ Or.inl (hinv_ne u hu)).mul hmix_cont).intervalIntegrable
  have hint_f2 : IntervalIntegrable (ouSNTSMixingDensity α ω) volume 1 (1 / ω) :=
    hmix_cont.intervalIntegrable
  have h1_int : ∫ v in (1 : ℝ)..(1 / ω), ouSNTSMixingDensity α ω v = 1 := by
    rw [intervalIntegral.integral_of_le h1ω]
    exact integral_Ioc_ouSNTSMixingDensity_eq_one hα0 hα1 hω0 hω1
  have hdiff_eq : (∫ x, Real.exp (-lam * x) ∂μJ) - 1 =
      ∫ v in (1 : ℝ)..(1 / ω),
        ((1 + lam / (β * v)) ^ (α - 1) * ouSNTSMixingDensity α ω v -
          ouSNTSMixingDensity α ω v) := by
    refine ((intervalIntegral.integral_sub hint_f1 hint_f2).trans ?_).symm
    rw [hJ_int, h1_int]
  rw [hdiff_eq]
  have hcongr_sub : EqOn (fun v : ℝ ↦
      (1 + lam / (β * v)) ^ (α - 1) * ouSNTSMixingDensity α ω v - ouSNTSMixingDensity α ω v)
      (fun v : ℝ ↦ -(α * ω ^ α / (1 - ω ^ α + ω ^ α * Real.log (ω ^ α))) *
        ((1 - (1 + lam / (β * v)) ^ (α - 1)) * ((v ^ α - 1) / v))) (uIcc 1 (1 / ω)) := by
    intro v hv; rw [uIcc_of_le h1ω] at hv; dsimp only
    rw [ouSNTSMixingDensity_def, ite_eq_left ⟨hα0, hα1, hω0, hω1, hv.1, hv.2⟩]; ring
  rw [intervalIntegral.integral_congr hcongr_sub, intervalIntegral.integral_const_mul,
    ouSNTSJumpIntensity_def]
  change (c * β ^ α * Real.Gamma (1 - α) / (2 * b * α ^ 2 * ω ^ α)) *
      (1 - ω ^ α + ω ^ α * Real.log (ω ^ α)) *
      (-(α * ω ^ α / (1 - ω ^ α + ω ^ α * Real.log (ω ^ α))) *
        ∫ v in (1 : ℝ)..(1 / ω), (1 - (1 + lam / (β * v)) ^ (α - 1)) * ((v ^ α - 1) / v)) =
    -(c * β ^ α * Real.Gamma (1 - α) / (2 * α * b)) *
      ∫ v in (1 : ℝ)..(1 / ω), (1 - (1 + lam / (β * v)) ^ (α - 1)) * ((v ^ α - 1) / v)
  have hωα0 : 0 < ω ^ α := Real.rpow_pos_of_pos hω0 α
  have hωα1 : ω ^ α < 1 := Real.rpow_lt_one hω0.le hω1 hα0
  have hden0 : 0 < 1 - ω ^ α + ω ^ α * Real.log (ω ^ α) := one_sub_add_mul_log_pos hωα0 hωα1
  set W : ℝ := ω ^ α
  set D : ℝ := 1 - W + W * Real.log W
  set I : ℝ := ∫ v in (1 : ℝ)..(1 / ω),
    (1 - (1 + lam / (β * v)) ^ (α - 1)) * ((v ^ α - 1) / v)
  field_simp [hb.ne', hα0.ne', hωα0.ne', hden0.ne']

/-! ### 2. Laplace Factorization and Characteristic-Function Decompositions -/

private lemma ibp_temperedStable_ou_laplace {α β ω lam : ℝ} (hα0 : 0 < α)
    (hβ : 0 < β) (hω0 : 0 < ω) (hω1 : ω < 1) (hlam : 0 ≤ lam) :
    (∫ v in (1 : ℝ)..(1 / ω), ((1 + lam / (β * v)) ^ α - 1) / v) =
      ((1 - ω ^ α) / (α * ω ^ α)) * ((1 + ω * lam / β) ^ α - 1) +
        ∫ v in (1 : ℝ)..(1 / ω), (1 - (1 + lam / (β * v)) ^ (α - 1)) * ((v ^ α - 1) / v) := by
  have h1ω : 1 ≤ 1 / ω := (one_le_div hω0).mpr hω1.le
  obtain ⟨hinv_c, hinv_ne⟩ := continuousOn_inv_base hβ h1ω hlam
  have hu_ne : ∀ u ∈ uIcc (1 : ℝ) (1 / ω), u ≠ 0 :=
    fun u hu ↦ (zero_lt_one.trans_le ((uIcc_of_le h1ω ▸ hu).1)).ne'
  let F (v : ℝ) : ℝ := ((1 + lam / (β * v)) ^ α - 1) * ((v ^ α - 1) / α)
  let f1 (v : ℝ) : ℝ := ((1 + lam / (β * v)) ^ α - 1) * v ^ (α - 1)
  let f2 (v : ℝ) : ℝ := -((1 + lam / (β * v)) ^ (α - 1) * (lam / (β * v)) * ((v ^ α - 1) / v))
  have hd : ∀ v ∈ uIcc (1 : ℝ) (1 / ω), HasDerivAt F (f1 v + f2 v) v := by
    intro v hv; rw [uIcc_of_le h1ω] at hv
    have hv0 : 0 < v := zero_lt_one.trans_le hv.1
    have hbase : 0 < 1 + lam / (β * v) := by positivity
    have h1 : HasDerivAt (fun u : ℝ ↦ (1 + lam / (β * u)) ^ α - 1)
        (α * (1 + lam / (β * v)) ^ (α - 1) * (-(lam / (β * v ^ 2)))) v := by
      have hlin : HasDerivAt (fun u : ℝ ↦ 1 + lam / (β * u)) (-(lam / (β * v ^ 2))) v := by
        have hinv : HasDerivAt (fun u : ℝ ↦ (lam / β) * u⁻¹) ((lam / β) * (-(v ^ 2)⁻¹)) v :=
          (hasDerivAt_inv hv0.ne').const_mul (lam / β)
        convert hinv.const_add 1 using 1
        · ext u; ring
        · field_simp [hβ.ne', hv0.ne']
      exact ((hlin.rpow_const (p := α) (Or.inl hbase.ne')).sub_const 1).congr_deriv (by ring)
    have h2 : HasDerivAt (fun u : ℝ ↦ (u ^ α - 1) / α) (v ^ (α - 1)) v := by
      convert (((Real.hasDerivAt_rpow_const (Or.inl hv0.ne')).sub_const 1).div_const α) using 1
      field_simp [hα0.ne']
    convert h1.mul h2 using 1
    dsimp only [F, f1, f2]
    set B : ℝ := (1 + lam / (β * v)) ^ (α - 1)
    set A1 : ℝ := (1 + lam / (β * v)) ^ α
    set V1 : ℝ := v ^ (α - 1)
    set V : ℝ := v ^ α
    field_simp [hα0.ne', hβ.ne', hv0.ne']; ring
  have hf1_cont : ContinuousOn f1 (uIcc 1 (1 / ω)) :=
    ((hinv_c.rpow_const fun u hu ↦ Or.inl (hinv_ne u hu)).sub continuousOn_const).mul
      (continuousOn_id.rpow_const fun u hu ↦ Or.inl (hu_ne u hu))
  have hf2_cont : ContinuousOn f2 (uIcc 1 (1 / ω)) :=
    ((((hinv_c.rpow_const fun u hu ↦ Or.inl (hinv_ne u hu)).mul
      (continuousOn_const.div (continuousOn_const.mul continuousOn_id)
        fun u hu ↦ mul_ne_zero hβ.ne' (hu_ne u hu))).mul
      (((continuousOn_id.rpow_const fun u hu ↦ Or.inl (hu_ne u hu)).sub continuousOn_const).div
        continuousOn_id hu_ne))).neg
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    (hf1_cont.add hf2_cont).intervalIntegrable
  rw [intervalIntegral.integral_add hf1_cont.intervalIntegrable hf2_cont.intervalIntegrable] at hftc
  have hF1 : F 1 = 0 := by simp [F, Real.one_rpow]
  have hF2 : F (1 / ω) = ((1 - ω ^ α) / (α * ω ^ α)) * ((1 + ω * lam / β) ^ α - 1) := by
    dsimp only [F]
    have hωα0 : 0 < ω ^ α := Real.rpow_pos_of_pos hω0 α
    rw [one_div, Real.inv_rpow hω0.le, show lam / (β * ω⁻¹) = ω * lam / β by
      field_simp [hβ.ne', hω0.ne']]
    set B : ℝ := (1 + ω * lam / β) ^ α
    field_simp [hα0.ne', hωα0.ne']
  have halg : ∀ v ∈ uIcc (1 : ℝ) (1 / ω),
      f1 v + f2 v = ((1 + lam / (β * v)) ^ α - 1) / v -
        (1 - (1 + lam / (β * v)) ^ (α - 1)) * ((v ^ α - 1) / v) := by
    intro v hv; rw [uIcc_of_le h1ω] at hv
    have hv0 : 0 < v := zero_lt_one.trans_le hv.1
    have hbase : 0 < 1 + lam / (β * v) := by positivity
    have hrpow_v : v ^ (α - 1) = v ^ α / v := by rw [Real.rpow_sub hv0, Real.rpow_one]
    have hrpow_b : (1 + lam / (β * v)) ^ α =
        (1 + lam / (β * v)) ^ (α - 1) * (1 + lam / (β * v)) := by
      conv_lhs => rw [show α = (α - 1) + 1 by ring, Real.rpow_add hbase, Real.rpow_one]
    dsimp only [f1, f2]; rw [hrpow_v, hrpow_b]
    set B : ℝ := (1 + lam / (β * v)) ^ (α - 1)
    set V : ℝ := v ^ α
    field_simp [hα0.ne', hβ.ne', hv0.ne']; ring
  have hint_g1 : IntervalIntegrable (fun v : ℝ ↦ ((1 + lam / (β * v)) ^ α - 1) / v)
      volume 1 (1 / ω) :=
    (((hinv_c.rpow_const fun u hu ↦ Or.inl (hinv_ne u hu)).sub continuousOn_const).div
      continuousOn_id hu_ne).intervalIntegrable
  have hint_g2 : IntervalIntegrable (fun v : ℝ ↦
      (1 - (1 + lam / (β * v)) ^ (α - 1)) * ((v ^ α - 1) / v)) volume 1 (1 / ω) :=
    ((continuousOn_const.sub (hinv_c.rpow_const fun u hu ↦ Or.inl (hinv_ne u hu))).mul
      (((continuousOn_id.rpow_const fun u hu ↦ Or.inl (hu_ne u hu)).sub continuousOn_const).div
        continuousOn_id hu_ne)).intervalIntegrable
  have hsum_eq : (∫ v in (1 : ℝ)..(1 / ω), f1 v) + (∫ v in (1 : ℝ)..(1 / ω), f2 v) =
      (∫ v in (1 : ℝ)..(1 / ω), ((1 + lam / (β * v)) ^ α - 1) / v) -
        ∫ v in (1 : ℝ)..(1 / ω), (1 - (1 + lam / (β * v)) ^ (α - 1)) * ((v ^ α - 1) / v) := by
    rw [← intervalIntegral.integral_add hf1_cont.intervalIntegrable hf2_cont.intervalIntegrable,
      ← intervalIntegral.integral_sub hint_g1 hint_g2]
    exact intervalIntegral.integral_congr halg
  linarith

private lemma ouSNTS_unitMean_params_pos {α ν b t : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hν : 0 < ν) (hb : 0 < b) (ht : 0 < t) :
    let ω : ℝ := Real.exp (-2 * b * t)
    let β : ℝ := (1 - α) / ν
    let c : ℝ := (1 / Real.Gamma (1 - α)) * β ^ (1 - α)
    0 < 1 - α ∧ 0 < β ∧ 0 < Real.Gamma (1 - α) ∧ 0 < c ∧ 0 < ω ∧ ω < 1 ∧
      0 < c * (1 - ω ^ α) / (2 * α * b) ∧
      IsSubordinatorLevyMeasure
        (temperedStableLevyMeasure α (c * (1 - ω ^ α) / (2 * α * b)) (β / ω)) := by
  intro ω β c
  have h1α : 0 < 1 - α := by linarith
  have hβ : 0 < β := div_pos h1α hν
  have hΓ : 0 < Real.Gamma (1 - α) := Real.Gamma_pos_of_pos h1α
  have hc : 0 < c := by positivity
  have hω0 : 0 < ω := Real.exp_pos _
  have hω1 : ω < 1 := Real.exp_lt_one_iff.mpr (by nlinarith)
  have hωα1 : ω ^ α < 1 := Real.rpow_lt_one hω0.le hω1 hα0
  have hc_sc : 0 < c * (1 - ω ^ α) / (2 * α * b) := by positivity
  exact ⟨h1α, hβ, hΓ, hc, hω0, hω1, hc_sc,
    isSubordinatorLevyMeasure_temperedStableLevyMeasure hα0 hα1 hc_sc (div_pos hβ hω0)⟩

/-- **Cufaro Petroni–Sabino Laplace transform factorization**: for $0 < \alpha < 1$, $\nu > 0$,
$b > 0$, $t > 0$, and $\lambda \ge 0$, with $\omega = e^{-2bt}$, $\beta = (1 - \alpha) / \nu$, and
$c = \beta^{1 - \alpha} / \Gamma(1 - \alpha)$, the Laplace transform of
$\tilde{Z}_L(t) = \int_0^t e^{-2b(t-s)}\,dL(s)$ equals the product of the Laplace transforms of
$M_1 \sim \mathcal{CTS}(\alpha, \beta / \omega, c \frac{1 - \omega^\alpha}{2\alpha b})$ and
$M_2 \sim \mathrm{ouSNTSCompoundPoissonMeasure}\,\alpha\,\beta\,c\,b\,t$. -/
theorem laplace_subordinator_ou_eq_mul {α ν b t lam : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hν : 0 < ν) (hb : 0 < b) (ht : 0 < t) (hlam : 0 ≤ lam) :
    let ω : ℝ := Real.exp (-2 * b * t)
    let β : ℝ := (1 - α) / ν
    let c : ℝ := (1 / Real.Gamma (1 - α)) * β ^ (1 - α)
    (∫ ω₂, Real.exp (-lam *
        ouIntegralProcess (2 * b) (prmSubordinator (ntsSubordinatorMeasure α ν)) t ω₂)
      ∂(((volume.restrict (Set.Ioi (0 : ℝ))).prod
        (ntsSubordinatorMeasure α ν)).poissonLaw)) =
      (∫ x₁, Real.exp (-lam *
          prmSubordinator (temperedStableLevyMeasure α (c * (1 - ω ^ α) / (2 * α * b)) (β / ω))
            1 x₁)
        ∂(((volume.restrict (Set.Ioi (0 : ℝ))).prod
          (temperedStableLevyMeasure α (c * (1 - ω ^ α) / (2 * α * b)) (β / ω))).poissonLaw)) *
      (∫ x₂, Real.exp (-lam * x₂) ∂(ouSNTSCompoundPoissonMeasure α β c b t)) := by
  intro ω β c
  obtain ⟨h1α, hβ, hΓ, hc, hω0, hω1, hc_sc, hQ1⟩ := ouSNTS_unitMean_params_pos hα0 hα1 hν hb ht
  change 0 < β at hβ
  change 0 < ω at hω0
  have hQ := isSubordinatorLevyMeasure_ntsSubordinatorMeasure hα0 hα1 hν
  have hsub := hasZeroDriftSubordinatorLaw_prmSubordinator hQ
  have hsub1 := hasZeroDriftSubordinatorLaw_prmSubordinator hQ1
  rw [laplace_ouIntegralProcess_subordinator (by positivity : 0 < 2 * b) hsub ht.le hlam,
    (hasZeroDriftSubordinatorLaw_iff.mp hsub1).2.2 zero_le_one hlam,
    temperedStableLevyMeasure_laplace hα0 hα1 (div_pos hβ hω0) hc_sc hlam,
    integral_exp_mul_ouSNTSCompoundPoissonMeasure hα0 hα1 hβ hc hb ht hlam, ← Real.exp_add]
  congr 1
  have hsub_var : (∫ r in (0 : ℝ)..t,
      ∫ x in Set.Ioi (0 : ℝ), (1 - Real.exp (-(lam * Real.exp (-(2 * b) * r)) * x))
        ∂(ntsSubordinatorMeasure α ν)) =
      (c * β ^ α * Real.Gamma (1 - α) / (2 * α * b)) *
        ∫ v in (1 : ℝ)..(1 / ω), ((1 + lam / (β * v)) ^ α - 1) / v := by
    have hcongr_r : ∀ r : ℝ,
        (∫ x in Set.Ioi (0 : ℝ), (1 - Real.exp (-(lam * Real.exp (-(2 * b) * r)) * x))
          ∂(ntsSubordinatorMeasure α ν)) =
        ((c * β ^ α * Real.Gamma (1 - α) / (2 * α * b)) *
          (((1 + lam / (β * Real.exp (2 * b * r))) ^ α - 1) / Real.exp (2 * b * r))) *
          (2 * b * Real.exp (2 * b * r)) := by
      intro r
      rw [ntsSubordinator_laplace_exponent hα0 hα1 hν (by positivity)]
      have hexp_pos : 0 < Real.exp (2 * b * r) := Real.exp_pos _
      have hexp_inv : Real.exp (-(2 * b) * r) = (Real.exp (2 * b * r))⁻¹ := by
        rw [← Real.exp_neg]; congr 1; ring
      have hc_id : c * β ^ α * Real.Gamma (1 - α) = β := by
        dsimp only [c]; field_simp [hΓ.ne']
        rw [← Real.rpow_add hβ]; simp
      rw [hc_id, hexp_inv]
      have harg : 1 + ν * (lam * (Real.exp (2 * b * r))⁻¹) / (1 - α) =
          1 + lam / (β * Real.exp (2 * b * r)) := by
        dsimp only [β]; field_simp [h1α.ne', hν.ne', hexp_pos.ne']
      rw [harg]
      set B : ℝ := (1 + lam / (β * Real.exp (2 * b * r))) ^ α
      dsimp only [β]; field_simp [hα0.ne', hν.ne', hb.ne', hexp_pos.ne']
    simp_rw [hcongr_r]
    have hv_pos : ∀ v ∈ (fun r : ℝ ↦ Real.exp (2 * b * r)) '' uIcc 0 t, 0 < v := by
      rintro _ ⟨r, _, rfl⟩; exact Real.exp_pos _
    have hcomp := intervalIntegral.integral_comp_mul_deriv'
      (f := fun r : ℝ ↦ Real.exp (2 * b * r))
      (f' := fun r : ℝ ↦ 2 * b * Real.exp (2 * b * r))
      (g := fun v : ℝ ↦ (c * β ^ α * Real.Gamma (1 - α) / (2 * α * b)) *
        (((1 + lam / (β * v)) ^ α - 1) / v))
      (a := 0) (b := t)
      (fun r _ ↦ (((hasDerivAt_id r).const_mul (2 * b)).exp.congr_deriv
        (by dsimp only [id_eq]; ring)))
      ((by fun_prop : Continuous fun r : ℝ ↦ 2 * b * Real.exp (2 * b * r)).continuousOn)
      (continuousOn_const.mul ((((continuousOn_const.add
        (continuousOn_const.div (continuousOn_const.mul continuousOn_id)
          fun v hv ↦ mul_ne_zero hβ.ne' (hv_pos v hv).ne')).rpow_const
        fun v hv ↦ Or.inl (ne_of_gt (by
          have := hv_pos v hv; change 0 < 1 + lam / (β * v); positivity))).sub
        continuousOn_const).div continuousOn_id
        fun v hv ↦ (hv_pos v hv).ne'))
    have h0 : Real.exp (2 * b * 0) = 1 := by simp
    have ht_eq : Real.exp (2 * b * t) = 1 / ω := by
      dsimp only [ω]; rw [one_div, ← Real.exp_neg]; congr 1; ring
    rw [h0, ht_eq, intervalIntegral.integral_const_mul] at hcomp
    exact hcomp
  rw [hsub_var, ibp_temperedStable_ou_laplace hα0 hβ hω0 hω1 hlam]
  have hpow_div : ((β / ω + lam) ^ α - (β / ω) ^ α) =
      (β ^ α / ω ^ α) * ((1 + ω * lam / β) ^ α - 1) := by
    have h1 : β / ω + lam = (β / ω) * (1 + ω * lam / β) := by
      field_simp [hβ.ne', hω0.ne']
    rw [h1, Real.mul_rpow (by positivity) (by positivity), Real.div_rpow hβ.le hω0.le]
    ring
  rw [hpow_div]; ring

private lemma measurable_ouSNTSIntegral_eval (b σ : ℝ) {α ν t : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hν : 0 < ν) (ht : 0 ≤ t) :
    Measurable (ouSNTSIntegral b σ α ν t) := by
  rw [ouSNTSIntegral_def]
  exact measurable_ouIntegralProcess b (isLevyProcess_ntsProcess 0 σ hα0 hα1 hν) ht

/-- **Two-term characteristic function decomposition of the OU-SNTS convolution**: for
$0 < \alpha < 1$, $\nu > 0$, $b > 0$, $t > 0$, and $u \in \mathbb{R}$, the characteristic function
of $Z_Y(t)$ equals the product of the characteristic functions of
$N_1 \sim \mathcal{SNTS}(\sigma, \alpha, \beta / \omega, c \frac{1 - \omega^\alpha}{2\alpha b})$
and $N_2 = \sigma \sqrt{M_2} X_2$ where
$M_2 \sim \mathrm{ouSNTSCompoundPoissonMeasure}\,\alpha\,\beta\,c\,b\,t$ is independent of
$X_2 \sim \mathcal{N}(0, 1)$. -/
theorem charFun_ouSNTSIntegral_eq_decomp {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'}
    [IsProbabilityMeasure P'] (σ : ℝ) {α ν b t : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hν : 0 < ν) (hb : 0 < b) (ht : 0 < t)
    {M₂ X₂ : Ω' → ℝ} (hM₂X₂ : IndepFun M₂ X₂ P')
    (hM₂_law : HasLaw M₂ (ouSNTSCompoundPoissonMeasure α ((1 - α) / ν)
      ((1 / Real.Gamma (1 - α)) * ((1 - α) / ν) ^ (1 - α)) b t) P')
    (hX₂ : HasLaw X₂ (gaussianReal 0 1) P') (u : ℝ) :
    let ω : ℝ := Real.exp (-2 * b * t)
    let β : ℝ := (1 - α) / ν
    let c : ℝ := (1 / Real.Gamma (1 - α)) * β ^ (1 - α)
    charFun (Measure.map (ouSNTSIntegral b σ α ν t) (ntsLaw α ν)) u =
      charFun (Measure.map (sntsProcess σ α (β / ω) (c * (1 - ω ^ α) / (2 * α * b)) 1)
        (sntsLaw α (β / ω) (c * (1 - ω ^ α) / (2 * α * b)))) u *
      charFun (Measure.map (normalVarianceMeanMix 0 0 σ M₂ X₂) P') u := by
  intro ω β c
  obtain ⟨_, hβ, _, _, hω0, _, hc_sc, hQ1⟩ := ouSNTS_unitMean_params_pos hα0 hα1 hν hb ht
  have hμ₂_nn : ∀ᵐ v ∂(ouSNTSCompoundPoissonMeasure α β c b t), 0 ≤ v := by
    rw [ae_iff]
    exact measure_mono_null (fun x hx ↦ not_le.mp hx)
      (ouSNTSCompoundPoissonMeasure_Iio_zero α β c b t)
  have hmeas_Z : Measurable (ouSNTSIntegral b σ α ν t) :=
    measurable_ouSNTSIntegral_eval b σ hα0 hα1 hν ht.le
  have hmeas_N₁ : Measurable (sntsProcess σ α (β / ω) (c * (1 - ω ^ α) / (2 * α * b)) 1) := by
    rw [sntsProcess_def]
    exact (isLevyProcessInProb_subordinatedBrownianMotion 0 σ
      isBrownianReal_gluedWienerProcess.toIsPreBrownianReal measurable_gluedWienerProcess
      continuous_gluedWienerProcess (isSubordinator_prmSubordinator hQ1)).2.1 zero_le_one
  rw [charFun_apply_real, integral_map hmeas_Z.aemeasurable (by fun_prop),
    charFun_apply_real, integral_map hmeas_N₁.aemeasurable (by fun_prop),
    charFun_normalVarianceMeanMix_of_hasLaw 0 0 σ hM₂_law hμ₂_nn hM₂X₂ hX₂ u]
  simp_rw [show ∀ x : ℝ, (u : ℂ) * (x : ℂ) * Complex.I = Complex.I * (u : ℂ) * (x : ℂ) by
    intro x; ring]
  rw [charFun_ouSNTSIntegral_eq_laplace_subordinator_ou hb σ hα0 hα1 hν ht.le u,
    laplace_subordinator_ou_eq_mul hα0 hα1 hν hb ht (by positivity : 0 ≤ σ ^ 2 * u ^ 2 / 2),
    charFun_sntsProcess σ hα0 hα1 (div_pos hβ hω0)
      (show 0 < c * (1 - ω ^ α) / (2 * α * b) by positivity) zero_le_one u]
  have hN₁_lap : ((∫ x₁, Real.exp (-(σ ^ 2 * u ^ 2 / 2) *
        prmSubordinator (temperedStableLevyMeasure α (c * (1 - ω ^ α) / (2 * α * b)) (β / ω))
          1 x₁)
      ∂(((volume.restrict (Set.Ioi (0 : ℝ))).prod
        (temperedStableLevyMeasure α (c * (1 - ω ^ α) / (2 * α * b)) (β / ω))).poissonLaw) :
      ℝ) : ℂ) =
      Complex.exp (((1 : ℝ) : ℂ) * sntsCharExp σ α (β / ω) (c * (1 - ω ^ α) / (2 * α * b)) u) := by
    have hQ1 := isSubordinatorLevyMeasure_temperedStableLevyMeasure hα0 hα1
      (show 0 < c * (1 - ω ^ α) / (2 * α * b) by positivity) (div_pos hβ hω0)
    rw [(hasZeroDriftSubordinatorLaw_iff.mp
      (hasZeroDriftSubordinatorLaw_prmSubordinator hQ1)).2.2 zero_le_one (by positivity),
      temperedStableLevyMeasure_laplace hα0 hα1 (div_pos hβ hω0)
        (show 0 < c * (1 - ω ^ α) / (2 * α * b) by positivity) (by positivity),
      Complex.ofReal_exp, sntsCharExp_def]
    congr 1
    have hp1 : ((β / ω + σ ^ 2 * u ^ 2 / 2 : ℝ) : ℂ) ^ (α : ℂ) =
        (((β / ω + σ ^ 2 * u ^ 2 / 2) ^ α : ℝ) : ℂ) :=
      (Complex.ofReal_cpow (by positivity) α).symm
    have hp2 : ((β / ω : ℝ) : ℂ) ^ (α : ℂ) = (((β / ω) ^ α : ℝ) : ℂ) :=
      (Complex.ofReal_cpow (by positivity) α).symm
    have hc1 : ((β / ω : ℝ) : ℂ) + (σ : ℂ) ^ 2 * (u : ℂ) ^ 2 / 2 =
        ((β / ω + σ ^ 2 * u ^ 2 / 2 : ℝ) : ℂ) := by push_cast; ring
    rw [hc1, hp1, hp2]
    push_cast; ring
  have hN₂_lap : Complex.exp (Complex.I * (u : ℂ) * ((0 : ℝ) : ℂ)) *
      (∫ v, Complex.exp (Complex.I * (((0 : ℝ) : ℂ) * (u : ℂ) +
        Complex.I * (σ : ℂ) ^ 2 * (u : ℂ) ^ 2 / 2) * (v : ℂ))
        ∂(ouSNTSCompoundPoissonMeasure α β c b t)) =
      ((∫ x₂, Real.exp (-(σ ^ 2 * u ^ 2 / 2) * x₂)
        ∂(ouSNTSCompoundPoissonMeasure α β c b t) : ℝ) : ℂ) := by
    simp only [Complex.ofReal_zero, mul_zero, zero_mul, Complex.exp_zero, one_mul, zero_add]
    have hcongr : (fun v : ℝ ↦ Complex.exp (Complex.I * (Complex.I * (σ : ℂ) ^ 2 *
        (u : ℂ) ^ 2 / 2) * (v : ℂ))) =
        fun v : ℝ ↦ ((Real.exp (-(σ ^ 2 * u ^ 2 / 2) * v) : ℝ) : ℂ) := by
      ext v; rw [Complex.ofReal_exp]; congr 1; push_cast
      linear_combination ((σ : ℂ) ^ 2 * (u : ℂ) ^ 2 / 2 * (v : ℂ)) * Complex.I_sq
    rw [hcongr, integral_complex_ofReal]
  rw [Complex.ofReal_mul, hN₁_lap, ← hN₂_lap]

/-- **Three-term characteristic function decomposition of `ouSNTSProcess`**: for
$N(t) = a N_0 + Z_Y(t)$ ($a = e^{-bt}$) with $N_0$ independent of the driving process,
$\varphi_{N(t)}(u) = \varphi_{N_0}(a u) \, \varphi_{N_1}(u) \, \varphi_{N_2}(u)$. -/
theorem charFun_ouSNTSProcess_eq_decomp {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'}
    [IsProbabilityMeasure P'] (σ : ℝ) {α ν b t : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hν : 0 < ν) (hb : 0 < b) (ht : 0 < t)
    {N₀ : (ℕ → C(unitInterval, ℝ)) × Measure (ℝ × ℝ) → ℝ} (hN₀ : Measurable N₀)
    (hind₀ : IndepFun N₀
      (fun ω (u : ℝ≥0) ↦ ntsProcess 0 σ α ν (u : ℝ) ω) (ntsLaw α ν))
    {M₂ X₂ : Ω' → ℝ} (hM₂X₂ : IndepFun M₂ X₂ P')
    (hM₂_law : HasLaw M₂ (ouSNTSCompoundPoissonMeasure α ((1 - α) / ν)
      ((1 / Real.Gamma (1 - α)) * ((1 - α) / ν) ^ (1 - α)) b t) P')
    (hX₂ : HasLaw X₂ (gaussianReal 0 1) P') (u : ℝ) :
    let a : ℝ := Real.exp (-b * t)
    let ω : ℝ := Real.exp (-2 * b * t)
    let β : ℝ := (1 - α) / ν
    let c : ℝ := (1 / Real.Gamma (1 - α)) * β ^ (1 - α)
    charFun (Measure.map (ouSNTSProcess b σ α ν N₀ t) (ntsLaw α ν)) u =
      charFun (Measure.map N₀ (ntsLaw α ν)) (a * u) *
      charFun (Measure.map (sntsProcess σ α (β / ω) (c * (1 - ω ^ α) / (2 * α * b)) 1)
        (sntsLaw α (β / ω) (c * (1 - ω ^ α) / (2 * α * b)))) u *
      charFun (Measure.map (normalVarianceMeanMix 0 0 σ M₂ X₂) P') u := by
  intro a ω β c
  have hL := isLevyProcess_ntsProcess 0 σ hα0 hα1 hν
  have hcf := fun (s : ℝ) (hs : 0 ≤ s) (v : ℝ) ↦ charFun_ntsProcess 0 σ hα0 hα1 hν hs v
  have hcont := continuous_ntsCharExp 0 σ hα1 hν
  have h1 := charFun_ouProcess_of_indep b hL hN₀ hind₀ hcont hcf ht.le u
  have h0_eq : ouProcess b (fun _ ↦ (0 : ℝ)) (ntsProcess 0 σ α ν) t =
      ouSNTSIntegral b σ α ν t := by
    ext w; simp [ouProcess_def, ouSNTSIntegral_def, ouIntegralProcess_def]
  have h0 := charFun_ouProcess_of_indep b hL measurable_const
    (indepFun_const_left (0 : ℝ) _) hcont hcf ht.le u
  rw [h0_eq, Measure.map_const, measure_univ, one_smul, charFun_dirac] at h0
  simp only [inner_zero_left, Complex.ofReal_zero, zero_mul, Complex.exp_zero, one_mul] at h0
  have hua : u * Real.exp (-b * t) = a * u := mul_comm u a
  rw [ouSNTSProcess_def, h1, ← h0, hua,
    charFun_ouSNTSIntegral_eq_decomp σ hα0 hα1 hν hb ht hM₂X₂ hM₂_law hX₂ u]
  exact (mul_assoc _ _ _).symm

/-! ### 3. Single-Gaussian Variance-Mixture Representation and $\sigma$-Omission Erratum -/

/-- **Single-Gaussian variance-mixture representation of $Z_Y(t)$**: if $M_1$, $M_2$, and $X$
are mutually independent random variables on $(\Omega', P')$ with
$M_1 \sim \mathcal{CTS}(\alpha, \beta / \omega, c \frac{1 - \omega^\alpha}{2\alpha b})$,
$M_2 \sim \mathrm{ouSNTSCompoundPoissonMeasure}\,\alpha\,\beta\,c\,b\,t$, and
$X \sim \mathcal{N}(0, 1)$, then $Z_Y(t) \stackrel{d}{=} \sigma \sqrt{M_1 + M_2} X$ at the level
of characteristic functions for all $u \in \mathbb{R}$. -/
theorem charFun_ouSNTSIntegral_eq_scaled_sum_mix {Ω' : Type*} [MeasurableSpace Ω']
    {P' : Measure Ω'} [IsProbabilityMeasure P'] (σ : ℝ) {α ν b t : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hν : 0 < ν) (hb : 0 < b) (ht : 0 < t)
    {M₁ M₂ X : Ω' → ℝ} (hind : iIndepFun ![M₁, M₂, X] P')
    (hM₁_law : HasLaw M₁ (Measure.map
      (prmSubordinator (temperedStableLevyMeasure α
        (((1 / Real.Gamma (1 - α)) * ((1 - α) / ν) ^ (1 - α)) *
          (1 - (Real.exp (-2 * b * t)) ^ α) / (2 * α * b))
        (((1 - α) / ν) / Real.exp (-2 * b * t))) 1)
      (((volume.restrict (Set.Ioi (0 : ℝ))).prod
        (temperedStableLevyMeasure α
          (((1 / Real.Gamma (1 - α)) * ((1 - α) / ν) ^ (1 - α)) *
            (1 - (Real.exp (-2 * b * t)) ^ α) / (2 * α * b))
          (((1 - α) / ν) / Real.exp (-2 * b * t)))).poissonLaw)) P')
    (hM₂_law : HasLaw M₂ (ouSNTSCompoundPoissonMeasure α ((1 - α) / ν)
      ((1 / Real.Gamma (1 - α)) * ((1 - α) / ν) ^ (1 - α)) b t) P')
    (hX : HasLaw X (gaussianReal 0 1) P') (u : ℝ) :
    charFun (Measure.map (ouSNTSIntegral b σ α ν t) (ntsLaw α ν)) u =
      charFun (Measure.map (normalVarianceMeanMix 0 0 σ (fun w ↦ M₁ w + M₂ w) X) P') u := by
  let ω : ℝ := Real.exp (-2 * b * t)
  let β : ℝ := (1 - α) / ν
  let c : ℝ := (1 / Real.Gamma (1 - α)) * β ^ (1 - α)
  let Q₁ := temperedStableLevyMeasure α (c * (1 - ω ^ α) / (2 * α * b)) (β / ω)
  obtain ⟨_, _, _, _, _, _, _, hQ₁⟩ := ouSNTS_unitMean_params_pos hα0 hα1 hν hb ht
  have hm_prm : Measurable (prmSubordinator Q₁ 1) :=
    (hasZeroDriftSubordinatorLaw_iff.mp
      (hasZeroDriftSubordinatorLaw_prmSubordinator hQ₁)).1.1.measurable_eval zero_le_one
  have hM₁M₂ : IndepFun M₁ M₂ P' := by
    simpa using hind.indepFun (i := (0 : Fin 3)) (j := (1 : Fin 3)) (by decide)
  have haemeas : ∀ i : Fin 3, AEMeasurable (![M₁, M₂, X] i) P' := by
    intro i; fin_cases i
    · exact hM₁_law.aemeasurable
    · exact hM₂_law.aemeasurable
    · exact hX.aemeasurable
  have hVX : IndepFun (fun w ↦ M₁ w + M₂ w) X P' := by
    have hfin := hind.indepFun_finset₀ ({0, 1} : Finset (Fin 3)) ({2} : Finset (Fin 3))
      (by decide) haemeas
    have hmL : Measurable (fun g : ({0, 1} : Finset (Fin 3)) → ℝ ↦
        g ⟨0, by decide⟩ + g ⟨1, by decide⟩) :=
      (measurable_pi_apply _).add (measurable_pi_apply _)
    have hmR : Measurable (fun g : ({2} : Finset (Fin 3)) → ℝ ↦ g ⟨2, by decide⟩) :=
      measurable_pi_apply _
    exact hfin.comp hmL hmR
  have hM₁_nn : ∀ᵐ w ∂P', 0 ≤ M₁ w := by
    refine (ae_map_iff hM₁_law.aemeasurable measurableSet_Ici).mp ?_
    rw [hM₁_law.map_eq]
    exact (ae_map_iff hm_prm.aemeasurable measurableSet_Ici).mpr
      (ae_of_all _ fun x₁ ↦ prmSubordinator_nonneg x₁ 1)
  have hM₂_nn : ∀ᵐ w ∂P', 0 ≤ M₂ w := by
    refine (ae_map_iff hM₂_law.aemeasurable measurableSet_Ici).mp ?_
    rw [hM₂_law.map_eq, ae_iff]
    exact measure_mono_null (fun x hx ↦ not_le.mp hx)
      (ouSNTSCompoundPoissonMeasure_Iio_zero α β c b t)
  have hV_aem : AEMeasurable (fun w ↦ M₁ w + M₂ w) P' :=
    hM₁_law.aemeasurable.add hM₂_law.aemeasurable
  have hV_law : HasLaw (fun w ↦ M₁ w + M₂ w) (Measure.map (fun w ↦ M₁ w + M₂ w) P') P' :=
    ⟨hV_aem, rfl⟩
  have hV_nn : ∀ᵐ v ∂(Measure.map (fun w ↦ M₁ w + M₂ w) P'), 0 ≤ v :=
    (ae_map_iff hV_aem measurableSet_Ici).mpr
      (by filter_upwards [hM₁_nn, hM₂_nn] with w hw₁ hw₂; exact add_nonneg hw₁ hw₂)
  have hmeas_Z : Measurable (ouSNTSIntegral b σ α ν t) :=
    measurable_ouSNTSIntegral_eval b σ hα0 hα1 hν ht.le
  rw [charFun_apply_real, integral_map hmeas_Z.aemeasurable (by fun_prop),
    charFun_normalVarianceMeanMix_of_hasLaw 0 0 σ hV_law hV_nn hVX hX u,
    integral_map hV_aem (by fun_prop)]
  simp_rw [show ∀ x : ℝ, (u : ℂ) * (x : ℂ) * Complex.I = Complex.I * (u : ℂ) * (x : ℂ) by
    intro x; ring]
  rw [charFun_ouSNTSIntegral_eq_laplace_subordinator_ou hb σ hα0 hα1 hν ht.le u,
    laplace_subordinator_ou_eq_mul hα0 hα1 hν hb ht (by positivity : 0 ≤ σ ^ 2 * u ^ 2 / 2)]
  simp only [Complex.ofReal_zero, mul_zero, zero_mul, Complex.exp_zero, one_mul, zero_add]
  let lam : ℝ := σ ^ 2 * u ^ 2 / 2
  have hcongr_c : (fun w : Ω' ↦ Complex.exp (Complex.I * (Complex.I * (σ : ℂ) ^ 2 *
      (u : ℂ) ^ 2 / 2) * ((M₁ w + M₂ w : ℝ) : ℂ))) =
      fun w : Ω' ↦ ((Real.exp (-lam * M₁ w) * Real.exp (-lam * M₂ w) : ℝ) : ℂ) := by
    ext w; rw [← Real.exp_add, Complex.ofReal_exp]; congr 1; dsimp only [lam]; push_cast
    linear_combination ((σ : ℂ) ^ 2 * (u : ℂ) ^ 2 / 2 * ((M₁ w : ℂ) + (M₂ w : ℂ))) * Complex.I_sq
  rw [hcongr_c, integral_complex_ofReal]
  congr 1
  have hexp_meas : Measurable (fun x : ℝ ↦ Real.exp (-lam * x)) := by fun_prop
  have hexp_aesm : ∀ μ : Measure ℝ, AEStronglyMeasurable (fun x : ℝ ↦ Real.exp (-lam * x)) μ :=
    fun _ ↦ hexp_meas.aestronglyMeasurable
  have hfact := (hM₁M₂.comp hexp_meas hexp_meas).integral_fun_mul_eq_mul_integral
    (hexp_meas.comp_aemeasurable hM₁_law.aemeasurable).aestronglyMeasurable
    (hexp_meas.comp_aemeasurable hM₂_law.aemeasurable).aestronglyMeasurable
  have hl1 : (∫ w, Real.exp (-lam * M₁ w) ∂P') =
      ∫ x₁, Real.exp (-lam * prmSubordinator Q₁ 1 x₁)
        ∂(((volume.restrict (Set.Ioi (0 : ℝ))).prod Q₁).poissonLaw) := by
    rw [← integral_map hM₁_law.aemeasurable (hexp_aesm _), hM₁_law.map_eq,
      integral_map hm_prm.aemeasurable (hexp_aesm _)]
  have hl2 : (∫ w, Real.exp (-lam * M₂ w) ∂P') =
      ∫ x₂, Real.exp (-lam * x₂) ∂(ouSNTSCompoundPoissonMeasure α β c b t) := by
    rw [← integral_map hM₂_law.aemeasurable (hexp_aesm _), hM₂_law.map_eq]
  simpa only [Function.comp_apply, hl1, hl2] using hfact.symm

/-- **Concrete product-space inhabitation of mutually independent $(M_1, M_2, X)$**: for any
$0 < \alpha < 1$, $\nu > 0$, $b > 0$, and $t > 0$, the product probability space
$\mathrm{Fin}\,3 \to \mathbb{R}$ carries mutually independent random variables
$(M_1, M_2, X)$ satisfying all hypotheses of `charFun_ouSNTSIntegral_eq_scaled_sum_mix` and
`charFun_ouSNTSIntegral_eq_decomp`. -/
theorem exists_indep_ouSNTS_decomp_rv {α ν b t : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hν : 0 < ν) (hb : 0 < b) (ht : 0 < t) :
    let ω : ℝ := Real.exp (-2 * b * t)
    let β : ℝ := (1 - α) / ν
    let c : ℝ := (1 / Real.Gamma (1 - α)) * β ^ (1 - α)
    let Q₁ := temperedStableLevyMeasure α (c * (1 - ω ^ α) / (2 * α * b)) (β / ω)
    let μ₁ := Measure.map (prmSubordinator Q₁ 1)
      (((volume.restrict (Set.Ioi (0 : ℝ))).prod Q₁).poissonLaw)
    let μ₂ := ouSNTSCompoundPoissonMeasure α β c b t
    ∃ (P' : Measure (Fin 3 → ℝ)) (_ : IsProbabilityMeasure P')
      (M₁ M₂ X : (Fin 3 → ℝ) → ℝ),
      iIndepFun ![M₁, M₂, X] P' ∧ HasLaw M₁ μ₁ P' ∧ HasLaw M₂ μ₂ P' ∧
        HasLaw X (gaussianReal 0 1) P' := by
  intro ω β c Q₁ μ₁ μ₂
  obtain ⟨_, hβ, _, _, _, _, _, hQ₁⟩ := ouSNTS_unitMean_params_pos hα0 hα1 hν hb ht
  have hm_prm : Measurable (prmSubordinator Q₁ 1) :=
    (hasZeroDriftSubordinatorLaw_iff.mp
      (hasZeroDriftSubordinatorLaw_prmSubordinator hQ₁)).1.1.measurable_eval zero_le_one
  have hprob₁ : IsProbabilityMeasure μ₁ :=
    ⟨by rw [Measure.map_apply hm_prm MeasurableSet.univ]; simp⟩
  have hprob₂ : IsProbabilityMeasure μ₂ :=
    isProbabilityMeasure_ouSNTSCompoundPoissonMeasure hα0 hα1 hβ hb ht
  let μ : Fin 3 → Measure ℝ := ![μ₁, μ₂, gaussianReal 0 1]
  have : ∀ i : Fin 3, IsProbabilityMeasure (μ i) := by
    intro i; fin_cases i
    · exact hprob₁
    · exact hprob₂
    · change IsProbabilityMeasure (gaussianReal 0 1); infer_instance
  refine ⟨Measure.pi μ, inferInstance, (fun w ↦ w 0), (fun w ↦ w 1), (fun w ↦ w 2),
    ?_, ?_, ?_, ?_⟩
  · have hfn : (![(fun w : Fin 3 → ℝ ↦ w 0), (fun w ↦ w 1), (fun w ↦ w 2)]) =
        fun i (w : Fin 3 → ℝ) ↦ w i := by
      ext i w; fin_cases i <;> rfl
    rw [hfn]
    exact iIndepFun_pi fun _ ↦ aemeasurable_id
  · exact ⟨(measurable_pi_apply 0).aemeasurable, (measurePreserving_eval μ 0).map_eq⟩
  · exact ⟨(measurable_pi_apply 1).aemeasurable, (measurePreserving_eval μ 1).map_eq⟩
  · exact ⟨(measurable_pi_apply 2).aemeasurable, (measurePreserving_eval μ 2).map_eq⟩

/-- **Erratum witness (unit-volatility mismatch when $\sigma^2 \ne 1$)**: setting $\sigma = 1$ in
`ouSNTSIntegral` produces a strictly different characteristic function at $u = 1$ whenever
$\sigma^2 \ne 1$. -/
theorem charFun_unscaled_snts_mix_ne_charFun_ouSNTSIntegral {σ α ν b t : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hν : 0 < ν) (hb : 0 < b) (ht : 0 < t)
    (hσ : σ ^ 2 ≠ 1) :
    charFun (Measure.map (ouSNTSIntegral b 1 α ν t) (ntsLaw α ν)) 1 ≠
      charFun (Measure.map (ouSNTSIntegral b σ α ν t) (ntsLaw α ν)) 1 := by
  have h1α : 0 < 1 - α := by linarith
  have hQ := isSubordinatorLevyMeasure_ntsSubordinatorMeasure hα0 hα1 hν
  have hsub := hasZeroDriftSubordinatorLaw_prmSubordinator hQ
  have hm1 : Measurable (ouSNTSIntegral b 1 α ν t) :=
    measurable_ouSNTSIntegral_eval b 1 hα0 hα1 hν ht.le
  have hmσ : Measurable (ouSNTSIntegral b σ α ν t) :=
    measurable_ouSNTSIntegral_eval b σ hα0 hα1 hν ht.le
  rw [charFun_apply_real, integral_map hm1.aemeasurable (by fun_prop),
    charFun_apply_real, integral_map hmσ.aemeasurable (by fun_prop)]
  have hmul1 : ∀ x : ℝ, ((1 : ℝ) : ℂ) * (x : ℂ) * Complex.I =
      Complex.I * ((1 : ℝ) : ℂ) * (x : ℂ) := fun x ↦ by ring
  simp_rw [hmul1]
  rw [charFun_ouSNTSIntegral_eq_laplace_subordinator_ou hb 1 hα0 hα1 hν ht.le 1,
    charFun_ouSNTSIntegral_eq_laplace_subordinator_ou hb σ hα0 hα1 hν ht.le 1,
    laplace_ouIntegralProcess_subordinator (by positivity : 0 < 2 * b) hsub ht.le (by positivity),
    laplace_ouIntegralProcess_subordinator (by positivity : 0 < 2 * b) hsub ht.le (by positivity)]
  intro heq
  have hreal := Real.exp_injective (Complex.ofReal_injective heq)
  have heval : ∀ c : ℝ, 0 ≤ c →
      (∫ r in (0 : ℝ)..t, ∫ x in Set.Ioi (0 : ℝ),
        (1 - Real.exp (-(c * Real.exp (-(2 * b) * r)) * x)) ∂(ntsSubordinatorMeasure α ν)) =
      ∫ r in (0 : ℝ)..t, ((1 - α) / (α * ν)) *
        ((1 + ν * (c * Real.exp (-(2 * b) * r)) / (1 - α)) ^ α - 1) :=
    fun c hc ↦ intervalIntegral.integral_congr fun r _ ↦
      ntsSubordinator_laplace_exponent hα0 hα1 hν (by positivity)
  have hint_eq : (∫ r in (0 : ℝ)..t, ((1 - α) / (α * ν)) *
        ((1 + ν * (1 ^ 2 * 1 ^ 2 / 2 * Real.exp (-(2 * b) * r)) / (1 - α)) ^ α - 1)) =
      ∫ r in (0 : ℝ)..t, ((1 - α) / (α * ν)) *
        ((1 + ν * (σ ^ 2 * 1 ^ 2 / 2 * Real.exp (-(2 * b) * r)) / (1 - α)) ^ α - 1) := by
    rw [← heval _ (by positivity), ← heval _ (by positivity)]; linarith
  let φ (c r : ℝ) : ℝ :=
    ((1 - α) / (α * ν)) * ((1 + ν * (c * Real.exp (-(2 * b) * r)) / (1 - α)) ^ α - 1)
  have hcont : ∀ c : ℝ, 0 ≤ c → ContinuousOn (φ c) (Icc 0 t) :=
    fun c hc r _ ↦ (continuousAt_const.mul (((Real.continuousAt_rpow_const _ α
      (Or.inl (by positivity))).comp (by fun_prop)).sub continuousAt_const)).continuousWithinAt
  have hint_ioc : ∀ {g : ℝ → ℝ}, ContinuousOn g (Icc 0 t) → IntegrableOn g (Ioc 0 t) :=
    fun hg ↦ (intervalIntegrable_iff_integrableOn_Ioc_of_le ht.le).mp
      (hg.intervalIntegrable_of_Icc ht.le)
  have hint_diff : (∫ r in Ioc 0 t, (φ (1 ^ 2 * 1 ^ 2 / 2) r - φ (σ ^ 2 * 1 ^ 2 / 2) r)) = 0 := by
    change (∫ r in (0 : ℝ)..t, φ (1 ^ 2 * 1 ^ 2 / 2) r) =
      ∫ r in (0 : ℝ)..t, φ (σ ^ 2 * 1 ^ 2 / 2) r at hint_eq
    rw [intervalIntegral.integral_of_le ht.le, intervalIntegral.integral_of_le ht.le] at hint_eq
    rw [integral_sub (hint_ioc (hcont _ (by positivity))) (hint_ioc (hcont _ (by positivity))),
      hint_eq, sub_self]
  have hsupp_pos : ∀ {g : ℝ → ℝ}, ContinuousOn g (Icc 0 t) →
      (∀ r ∈ Ioc 0 t, 0 < g r) → (∫ r in Ioc 0 t, g r) ≠ 0 := by
    intro g hg_cont hg_pos
    have hgt := (setIntegral_pos_iff_support_of_nonneg_ae
      (ae_restrict_of_forall_mem measurableSet_Ioc fun r hr ↦ (hg_pos r hr).le)
      (hint_ioc hg_cont)).mpr ?_
    · exact hgt.ne'
    · rw [inter_eq_right.mpr fun r hr ↦ ne_of_gt (hg_pos r hr), Real.volume_Ioc]
      exact ENNReal.ofReal_pos.mpr (sub_pos.mpr ht)
  have hc_pos : 0 < (1 - α) / (α * ν) := by positivity
  rcases lt_or_gt_of_ne hσ with hlt | hgt
  · refine hsupp_pos ((hcont _ (by positivity)).sub (hcont _ (by positivity))) (fun r _ ↦ ?_)
      hint_diff
    dsimp only [Pi.sub_apply, φ]
    have hmul : σ ^ 2 * 1 ^ 2 / 2 * Real.exp (-(2 * b) * r) <
        1 ^ 2 * 1 ^ 2 / 2 * Real.exp (-(2 * b) * r) := by
      nlinarith [Real.exp_pos (-(2 * b) * r)]
    have harg : 1 + ν * (σ ^ 2 * 1 ^ 2 / 2 * Real.exp (-(2 * b) * r)) / (1 - α) <
        1 + ν * (1 ^ 2 * 1 ^ 2 / 2 * Real.exp (-(2 * b) * r)) / (1 - α) :=
      (add_lt_add_iff_left 1).mpr
        (div_lt_div_of_pos_right (mul_lt_mul_of_pos_left hmul hν) h1α)
    have hrpow : (1 + ν * (σ ^ 2 * 1 ^ 2 / 2 * Real.exp (-(2 * b) * r)) / (1 - α)) ^ α <
        (1 + ν * (1 ^ 2 * 1 ^ 2 / 2 * Real.exp (-(2 * b) * r)) / (1 - α)) ^ α :=
      Real.rpow_lt_rpow (by positivity) harg hα0
    nlinarith
  · have hint_neg : (∫ r in Ioc 0 t, (φ (σ ^ 2 * 1 ^ 2 / 2) r - φ (1 ^ 2 * 1 ^ 2 / 2) r)) = 0 := by
      have hneg : (fun r ↦ φ (σ ^ 2 * 1 ^ 2 / 2) r - φ (1 ^ 2 * 1 ^ 2 / 2) r) =
          fun r ↦ -(φ (1 ^ 2 * 1 ^ 2 / 2) r - φ (σ ^ 2 * 1 ^ 2 / 2) r) := by ext r; ring
      rw [hneg, integral_neg, hint_diff, neg_zero]
    refine hsupp_pos ((hcont _ (by positivity)).sub (hcont _ (by positivity))) (fun r _ ↦ ?_)
      hint_neg
    dsimp only [Pi.sub_apply, φ]
    have hmul : 1 ^ 2 * 1 ^ 2 / 2 * Real.exp (-(2 * b) * r) <
        σ ^ 2 * 1 ^ 2 / 2 * Real.exp (-(2 * b) * r) := by
      nlinarith [Real.exp_pos (-(2 * b) * r)]
    have harg : 1 + ν * (1 ^ 2 * 1 ^ 2 / 2 * Real.exp (-(2 * b) * r)) / (1 - α) <
        1 + ν * (σ ^ 2 * 1 ^ 2 / 2 * Real.exp (-(2 * b) * r)) / (1 - α) :=
      (add_lt_add_iff_left 1).mpr
        (div_lt_div_of_pos_right (mul_lt_mul_of_pos_left hmul hν) h1α)
    have hrpow : (1 + ν * (1 ^ 2 * 1 ^ 2 / 2 * Real.exp (-(2 * b) * r)) / (1 - α)) ^ α <
        (1 + ν * (σ ^ 2 * 1 ^ 2 / 2 * Real.exp (-(2 * b) * r)) / (1 - α)) ^ α :=
      Real.rpow_lt_rpow (by positivity) harg hα0
    nlinarith

/-- **Erratum witness (unscaled mixture $X \sqrt{M_1 + M_2}$ vs. $Z_Y(t)$)**: omitting $\sigma$
in the mixture $\sigma \sqrt{M_1 + M_2} X$ yields a strictly different characteristic function at
$u = 1$ whenever $\sigma^2 \ne 1$. -/
theorem charFun_unscaled_sum_mix_ne_charFun_ouSNTSIntegral {Ω' : Type*} [MeasurableSpace Ω']
    {P' : Measure Ω'} [IsProbabilityMeasure P'] {σ α ν b t : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hν : 0 < ν) (hb : 0 < b) (ht : 0 < t) (hσ : σ ^ 2 ≠ 1)
    {M₁ M₂ X : Ω' → ℝ} (hind : iIndepFun ![M₁, M₂, X] P')
    (hM₁_law : HasLaw M₁ (Measure.map
      (prmSubordinator (temperedStableLevyMeasure α
        (((1 / Real.Gamma (1 - α)) * ((1 - α) / ν) ^ (1 - α)) *
          (1 - (Real.exp (-2 * b * t)) ^ α) / (2 * α * b))
        (((1 - α) / ν) / Real.exp (-2 * b * t))) 1)
      (((volume.restrict (Set.Ioi (0 : ℝ))).prod
        (temperedStableLevyMeasure α
          (((1 / Real.Gamma (1 - α)) * ((1 - α) / ν) ^ (1 - α)) *
            (1 - (Real.exp (-2 * b * t)) ^ α) / (2 * α * b))
          (((1 - α) / ν) / Real.exp (-2 * b * t)))).poissonLaw)) P')
    (hM₂_law : HasLaw M₂ (ouSNTSCompoundPoissonMeasure α ((1 - α) / ν)
      ((1 / Real.Gamma (1 - α)) * ((1 - α) / ν) ^ (1 - α)) b t) P')
    (hX : HasLaw X (gaussianReal 0 1) P') :
    charFun (Measure.map (normalVarianceMeanMix 0 0 1 (fun w ↦ M₁ w + M₂ w) X) P') 1 ≠
      charFun (Measure.map (ouSNTSIntegral b σ α ν t) (ntsLaw α ν)) 1 := by
  rw [← charFun_ouSNTSIntegral_eq_scaled_sum_mix 1 hα0 hα1 hν hb ht hind hM₁_law hM₂_law hX 1]
  exact charFun_unscaled_snts_mix_ne_charFun_ouSNTSIntegral hα0 hα1 hν hb ht hσ

/-- **Distributional equality for the single-Gaussian variance-mixture representation of
$Z_Y(t)$** (Remark `\label{eq:rem:ou:sncts}`, line 595, and Algorithm `\label{alg:sim:ou:sncts}`,
line 693): under the hypotheses of `charFun_ouSNTSIntegral_eq_scaled_sum_mix`, the pushforward
measure of $\sigma \sqrt{M_1 + M_2} X$ equals that of
$Z_Y(t) = \mathrm{ouSNTSIntegral}\,b\,\sigma\,\alpha\,\nu\,t$. -/
theorem map_scaled_sum_mix_eq_map_ouSNTSIntegral {Ω' : Type*} [MeasurableSpace Ω']
    {P' : Measure Ω'} [IsProbabilityMeasure P'] (σ : ℝ) {α ν b t : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hν : 0 < ν) (hb : 0 < b) (ht : 0 < t)
    {M₁ M₂ X : Ω' → ℝ} (hind : iIndepFun ![M₁, M₂, X] P')
    (hM₁_law : HasLaw M₁ (Measure.map
      (prmSubordinator (temperedStableLevyMeasure α
        (((1 / Real.Gamma (1 - α)) * ((1 - α) / ν) ^ (1 - α)) *
          (1 - (Real.exp (-2 * b * t)) ^ α) / (2 * α * b))
        (((1 - α) / ν) / Real.exp (-2 * b * t))) 1)
      (((volume.restrict (Set.Ioi (0 : ℝ))).prod
        (temperedStableLevyMeasure α
          (((1 / Real.Gamma (1 - α)) * ((1 - α) / ν) ^ (1 - α)) *
            (1 - (Real.exp (-2 * b * t)) ^ α) / (2 * α * b))
          (((1 - α) / ν) / Real.exp (-2 * b * t)))).poissonLaw)) P')
    (hM₂_law : HasLaw M₂ (ouSNTSCompoundPoissonMeasure α ((1 - α) / ν)
      ((1 / Real.Gamma (1 - α)) * ((1 - α) / ν) ^ (1 - α)) b t) P')
    (hX : HasLaw X (gaussianReal 0 1) P') :
    Measure.map (normalVarianceMeanMix 0 0 σ (fun w ↦ M₁ w + M₂ w) X) P' =
      Measure.map (ouSNTSIntegral b σ α ν t) (ntsLaw α ν) :=
  have := Measure.isFiniteMeasure_map P' (normalVarianceMeanMix 0 0 σ (fun w ↦ M₁ w + M₂ w) X)
  have := Measure.isFiniteMeasure_map (ntsLaw α ν) (ouSNTSIntegral b σ α ν t)
  Measure.ext_of_charFun (funext fun u ↦
    (charFun_ouSNTSIntegral_eq_scaled_sum_mix σ hα0 hα1 hν hb ht hind hM₁_law hM₂_law hX u).symm)

/-- **Hierarchical Gamma-mixture representation of the compound Poisson jump law**
(Steps 8–10 of Algorithm `\label{alg:sim:ou:sncts}`, lines 688–691): sampling
$V \sim f_V(v)\,dv$ on $[1, 1/\omega]$ and conditionally
$J \mid V = v \sim \Gamma(1 - \alpha, \beta v)$ produces the jump law $f_J(x)\,dx$. -/
theorem map_bind_gamma_eq_withDensity_ouSNTSJumpDensity {α β ω : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hβ : 0 < β) (hω0 : 0 < ω) (hω1 : ω < 1) :
    (volume.withDensity fun v : ℝ ↦ ENNReal.ofReal (ouSNTSMixingDensity α ω v)).bind
        (fun v : ℝ ↦ gammaMeasure (1 - α) (β * v)) =
      volume.withDensity fun x : ℝ ↦ ENNReal.ofReal (ouSNTSJumpDensity α β ω x) := by
  have h1α : 0 < 1 - α := by linarith
  have h1ω : 1 ≤ 1 / ω := (one_le_div hω0).mpr hω1.le
  let μV : Measure ℝ := volume.withDensity fun v : ℝ ↦ ENNReal.ofReal (ouSNTSMixingDensity α ω v)
  let μJ : Measure ℝ := volume.withDensity fun x : ℝ ↦ ENNReal.ofReal (ouSNTSJumpDensity α β ω x)
  let K : ℝ → Measure ℝ := fun v ↦ gammaMeasure (1 - α) (β * v)
  have hmix_zero_of_notMem : ∀ v ∉ Ioc (1 : ℝ) (1 / ω), ouSNTSMixingDensity α ω v = 0 := by
    intro v hv
    rw [ouSNTSMixingDensity_def]; split_ifs with h
    · have hv1 : v = 1 := le_antisymm (not_lt.mp fun hlt ↦ hv ⟨hlt, h.2.2.2.2.2⟩) h.2.2.2.2.1
      simp [hv1, Real.one_rpow]
    · rfl
  have hμV_compl : μV (Ioc (1 : ℝ) (1 / ω))ᶜ = 0 := by
    rw [withDensity_apply _ measurableSet_Ioc.compl,
      setLIntegral_congr_fun measurableSet_Ioc.compl fun v hv ↦ by
        rw [hmix_zero_of_notMem v hv, ENNReal.ofReal_zero], lintegral_zero]
  have hprob_V : IsProbabilityMeasure μV := by
    refine ⟨?_⟩
    rw [withDensity_apply _ MeasurableSet.univ]
    have hzero : ∫⁻ v in Iic (0 : ℝ), ENNReal.ofReal (ouSNTSMixingDensity α ω v) = 0 := by
      rw [setLIntegral_congr_fun measurableSet_Iic fun v hv ↦ by
        rw [hmix_zero_of_notMem v fun hmem ↦ not_lt_of_ge hv (zero_lt_one.trans hmem.1),
          ENNReal.ofReal_zero], lintegral_zero]
    rw [show (univ : Set ℝ) = Iic 0 ∪ Ioi 0 from (Iic_union_Ioi).symm,
      lintegral_union measurableSet_Ioi (Set.Iic_disjoint_Ioi le_rfl), hzero, zero_add]
    have hint : IntegrableOn (ouSNTSMixingDensity α ω) (Ioi 0) := by
      have hpos := integral_ouSNTSMixingDensity_eq_one hα0 hα1 hω0 hω1
      by_contra hnot
      rw [integral_undef hnot] at hpos
      exact zero_ne_one hpos
    rw [← ofReal_integral_eq_lintegral_ofReal hint
      (.of_forall fun v ↦ ouSNTSMixingDensity_nonneg α ω v),
      integral_ouSNTSMixingDensity_eq_one hα0 hα1 hω0 hω1, ENNReal.ofReal_one]
  have hmeas_K : Measurable K := by
    refine Measure.measurable_of_measurable_coe _ fun s hs ↦ ?_
    have heq : (fun v : ℝ ↦ K v s) = fun v : ℝ ↦
        ∫⁻ x in s, ENNReal.ofReal (ProbabilityTheory.gammaPDFReal (1 - α) (β * v) x) := by
      ext v; dsimp only [K]
      rw [TauCeti.Probability.gammaMeasure_eq_withDensity_ofReal, withDensity_apply _ hs]
    rw [heq]
    have hm_pair :
        Measurable (fun p : ℝ × ℝ ↦ ProbabilityTheory.gammaPDFReal (1 - α) (β * p.1) p.2) := by
      have hfn :
          (fun p : ℝ × ℝ ↦ ProbabilityTheory.gammaPDFReal (1 - α) (β * p.1) p.2) =
            fun p : ℝ × ℝ ↦
              if 0 ≤ p.2 then
                (β * p.1) ^ (1 - α) / Real.Gamma (1 - α) * p.2 ^ (1 - α - 1) *
                  Real.exp (-(β * p.1 * p.2))
              else 0 := by
        ext p; simp [ProbabilityTheory.gammaPDFReal]
      rw [hfn]
      exact Measurable.ite (measurableSet_Ici.preimage measurable_snd)
        (by fun_prop) measurable_const
    exact hm_pair.ennreal_ofReal.lintegral_prod_right'
  have hprob_bind : IsProbabilityMeasure (μV.bind K) := by
    refine isProbabilityMeasure_bind hmeas_K.aemeasurable ?_
    filter_upwards [ae_iff.mpr hμV_compl] with v hv
    exact isProbabilityMeasure_gammaMeasure h1α (mul_pos hβ (zero_lt_one.trans hv.1))
  have hprob_J : IsProbabilityMeasure μJ :=
    isProbabilityMeasure_withDensity_ouSNTSJumpDensity hα0 hα1 hβ hω0 hω1
  refine Measure.ext_of_charFun (funext fun u ↦ ?_)
  let target : ℂ := ∫ v in Ioc (1 : ℝ) (1 / ω),
    (∫ x in Ioi (0 : ℝ),
      Complex.exp ((u * x : ℝ) * Complex.I) *
        ((ProbabilityTheory.gammaPDFReal (1 - α) (β * v) x : ℝ) : ℂ)) *
      ((ouSNTSMixingDensity α ω v : ℝ) : ℂ)
  have hlhs : charFun (μV.bind K) u = target := by
    rw [charFun_apply_real, Measure.integral_bind hmeas_K.aemeasurable
      (Integrable.of_bound (by fun_prop) 1 (ae_of_all _ fun x ↦ by
        rw [← Complex.ofReal_mul, Complex.norm_exp_ofReal_mul_I])),
      ← Measure.restrict_eq_self_of_ae_mem (ae_iff.mpr hμV_compl)]
    dsimp only [μV]
    rw [restrict_withDensity measurableSet_Ioc,
      integral_withDensity_eq_integral_toReal_smul
        (measurable_ouSNTSMixingDensity α ω).ennreal_ofReal
        (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
    refine setIntegral_congr_fun measurableSet_Ioc fun v hv ↦ ?_
    have hv0 : 0 < v := zero_lt_one.trans hv.1
    rw [ENNReal.toReal_ofReal (ouSNTSMixingDensity_nonneg α ω v), Complex.real_smul, mul_comm]
    dsimp only [K]
    rw [TauCeti.Probability.integral_gammaMeasure_eq_integral_Ioi h1α (mul_pos hβ hv0)]
    congr 1
    refine setIntegral_congr_fun measurableSet_Ioi fun x hx ↦ ?_
    rw [TauCeti.Probability.gammaPDFReal_of_nonneg hx.le, Complex.real_smul, mul_comm,
      Complex.ofReal_mul u x]
  have hrhs : charFun μJ u = target := by
    rw [charFun_apply_real]
    have hμJ_compl : μJ (Ioi 0)ᶜ = 0 := by
      rw [compl_Ioi, withDensity_apply _ measurableSet_Iic,
        setLIntegral_congr_fun measurableSet_Iic fun x hx ↦ by
          rw [ouSNTSJumpDensity_def, ite_eq_right fun h ↦ not_lt_of_ge hx h.2.2.2.2.2,
            ENNReal.ofReal_zero], lintegral_zero]
    rw [← Measure.restrict_eq_self_of_ae_mem (ae_iff.mpr hμJ_compl)]
    dsimp only [μJ]
    rw [restrict_withDensity measurableSet_Ioi,
      integral_withDensity_eq_integral_toReal_smul
        (measurable_ouSNTSJumpDensity α β ω).ennreal_ofReal
        (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
    let ker (x v : ℝ) : ℂ :=
      Complex.exp ((u * x : ℝ) * Complex.I) *
        ((ProbabilityTheory.gammaPDFReal (1 - α) (β * v) x : ℝ) : ℂ) *
        ((ouSNTSMixingDensity α ω v : ℝ) : ℂ)
    have hcongr_x : EqOn (fun x : ℝ ↦
        (ENNReal.ofReal (ouSNTSJumpDensity α β ω x)).toReal •
          Complex.exp ((u : ℂ) * (x : ℂ) * Complex.I))
        (fun x : ℝ ↦ ∫ v in Ioc (1 : ℝ) (1 / ω), ker x v) (Ioi 0) := by
      intro x (hx : 0 < x); dsimp only
      rw [ENNReal.toReal_ofReal (ouSNTSJumpDensity_nonneg α β ω x), Complex.real_smul,
        ouSNTSJumpDensity_def, ite_eq_left_iff.mpr fun h ↦ (h ⟨hα0, hα1, hβ, hω0, hω1, hx⟩).elim,
        intervalIntegral.integral_of_le h1ω]
      refine (congrArg (· * _) (integral_ofReal (𝕜 := ℂ)).symm).trans ?_
      rw [← integral_mul_const]; refine setIntegral_congr_fun measurableSet_Ioc fun v _ ↦ ?_
      dsimp only [ker]; push_cast; exact (mul_rotate _ _ _).symm
    rw [setIntegral_congr_fun measurableSet_Ioi hcongr_x]
    let M_V : ℝ := α * ω ^ α / (1 - ω ^ α + ω ^ α * Real.log (ω ^ α)) * (ω ^ (-α))
    have hgam_ioi : IntegrableOn (fun x : ℝ ↦ ProbabilityTheory.gammaPDFReal (1 - α) β x) (Ioi 0) :=
      (TauCeti.Probability.integrable_gammaPDFReal h1α hβ).integrableOn
    have hdom_prod : Integrable (uncurry fun x v : ℝ ↦
        (ω ^ (α - 1) * M_V) * ProbabilityTheory.gammaPDFReal (1 - α) β x)
        ((volume.restrict (Ioi (0 : ℝ))).prod (volume.restrict (Ioc (1 : ℝ) (1 / ω)))) :=
      ((hgam_ioi.const_mul (ω ^ (α - 1) * M_V)).mul_prod
        (integrableOn_const (hs := measure_Ioc_lt_top.ne) (C := (1 : ℝ)))).congr
        (ae_of_all _ fun ⟨x, _⟩ ↦ by dsimp [uncurry]; ring)
    have hm_ker : Measurable (uncurry ker) := by
      have hgam_m :
          Measurable (fun p : ℝ × ℝ ↦ ProbabilityTheory.gammaPDFReal (1 - α) (β * p.2) p.1) := by
        have hfn :
            (fun p : ℝ × ℝ ↦ ProbabilityTheory.gammaPDFReal (1 - α) (β * p.2) p.1) =
              fun p : ℝ × ℝ ↦
                if 0 ≤ p.1 then
                  (β * p.2) ^ (1 - α) / Real.Gamma (1 - α) * p.1 ^ (1 - α - 1) *
                    Real.exp (-(β * p.2 * p.1))
                else 0 := by
          ext p; simp [ProbabilityTheory.gammaPDFReal]
        rw [hfn]
        exact Measurable.ite (measurableSet_Ici.preimage measurable_fst)
          (by fun_prop) measurable_const
      dsimp only [uncurry, ker]
      exact ((by fun_prop : Measurable fun p : ℝ × ℝ ↦
        Complex.exp ((u * p.1 : ℝ) * Complex.I)).mul
        (Complex.continuous_ofReal.measurable.comp hgam_m)).mul
        (Complex.continuous_ofReal.measurable.comp
          ((measurable_ouSNTSMixingDensity α ω).comp measurable_snd))
    have hint_prod : Integrable (uncurry ker)
        ((volume.restrict (Ioi (0 : ℝ))).prod (volume.restrict (Ioc (1 : ℝ) (1 / ω)))) := by
      rw [Measure.prod_restrict] at hdom_prod ⊢
      refine hdom_prod.mono' hm_ker.aestronglyMeasurable ?_
      filter_upwards [ae_restrict_mem (measurableSet_Ioi.prod measurableSet_Ioc)] with ⟨x, v⟩ hmem
      have hβv : 0 < β * v := mul_pos hβ (zero_lt_one.trans hmem.2.1)
      rw [uncurry_apply_pair]
      dsimp only [ker]
      rw [norm_mul, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul,
        Complex.norm_real, Complex.norm_real,
        Real.norm_of_nonneg (ProbabilityTheory.gammaPDFReal_nonneg h1α hβv x),
        Real.norm_of_nonneg (ouSNTSMixingDensity_nonneg α ω v)]
      exact gammaPDFReal_mul_ouSNTSMixingDensity_le hα0 hα1 hβ hω0 hω1 hmem.1 hmem.2.1 hmem.2.2
    rw [integral_integral_swap hint_prod]
    refine setIntegral_congr_fun measurableSet_Ioc fun v _ ↦ ?_
    dsimp only [ker, target]
    rw [integral_mul_const]
  exact hlhs.trans hrhs.symm

end ExactDecomposition

end Papers.arxiv_2105_03071

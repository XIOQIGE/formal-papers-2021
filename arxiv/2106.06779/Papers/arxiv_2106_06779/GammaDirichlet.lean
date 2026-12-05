module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nomvelo Sibisi, "A Cluster Model for Growth
   of Random Trees", arXiv:2106.06779, https://arxiv.org/abs/2106.06779. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2106_06779.SimplexNormalization
public import TauCeti.Probability.Distributions.Dirichlet.Aggregation
public import TauCeti.Probability.Distributions.Dirichlet.Marginal
public import TauCeti.Probability.Distributions.Dirichlet.Moments
public import TauCeti.Probability.Distributions.Gamma.Beta
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import TauCeti.Analysis.SpecialFunctions.Beta.Basic
import TauCeti.Probability.Distributions.Gamma.PDF

/-!
# Gamma Conditioning Distributions and the Dirichlet Specialization

This module formalizes Section 4 (`sec:gamma`) of Nomvelo Karabo Sibisi,
*"A Cluster Model for Growth of Random Trees"* (`arXiv:2106.06779`).

## Main declarations

- `Papers.arxiv_2106_06779.supportPosDensity_gammaPDFReal`, `gammaPDFReal_one_eq`,
  `gammaPDFReal_zero_of_one_lt`, `tendsto_gammaPDFReal_atTop`,
  `tendsto_gammaPDFReal_nhdsWithin_zero_atTop`, and `gammaPDFReal_erlang_eq`: Gamma density,
  shape regimes, and Erlang specialization (`sec:gamma`, `eq:gamma`).
- `Papers.arxiv_2106_06779.laplaceTransformDensity_gammaPDFReal` and
  `hasDerivAt_laplaceTransformDensity_gammaPDFReal`: Gamma Laplace transform and mean via the
  derivative at `0` (`eq:lplcgamma`, `eq:gammamean`).
- `Papers.arxiv_2106_06779.gammaMeasure_conv_gammaClosure`, `laplaceConv_gammaPDFReal`,
  `iterLaplaceConv_gammaPDFReal`, `supportPosDensity_omitLaplaceConv_gammaPDFReal`, and
  `omitLaplaceConv_gammaPDFReal_ae`: additivity of Gamma shapes under convolution
  (`prop:gammaclosure`).
- `Papers.arxiv_2106_06779.normalizedJointLaw_finTwo_gammaPDFReal_map_eval_zero`,
  `normalizedMarginalDensityReal_finTwo_gammaPDFReal`, `mul_betaPDFReal_eq`, and
  `beta_mean_eq_ratio`: two-component Beta specialization and mean (`sec:beta`, `eq:beta`,
  `eq:betamean`).
- `Papers.arxiv_2106_06779.normalizedJointLaw_gammaPDFReal_eq_dirichletMeasure` and
  `normalizedChartDensityReal_gammaPDFReal`: multivariate Dirichlet specialization
  (`sec:dirichlet`).
- `Papers.arxiv_2106_06779.map_eval_normalizedJointLaw_gammaPDFReal`,
  `normalizedMarginalDensityReal_gammaPDFReal`, `integral_eval_normalizedJointLaw_gammaPDFReal`,
  and `one_sub_sum_ne_integral_eval_dirichletMeasure`: Beta marginals and marginal means
  (`sec:margnals`, `eq:betamarginal`, `eq:marginalmean`).
- `Papers.arxiv_2106_06779.dirichletChartPDFReal_const_one`,
  `tendsto_betaPDFReal_nhdsGT_zero_zero`, `tendsto_betaPDFReal_nhdsGT_zero_atTop`,
  `variance_eval_dirichletMeasure_const_mul`,
  `tendsto_variance_eval_dirichletMeasure_const_mul_atTop`,
  `integral_eval_dirichletMeasure_const_mul`, `dirichletMeasure_aggregation_consistent`, and
  `dirichletMeasure_partition_consistent`: uniform case, boundary behavior, concentration around
  the mean, scaling invariance of the mean, and Ferguson partition consistency (`sec:properties`).

## Source correspondence

- `Cluster_Final.tex:835-853` (`sec:gamma`, `eq:gamma`): Gamma regimes and Erlang formula.
- `Cluster_Final.tex:855-863` (`eq:lplcgamma`, `eq:gammamean`): Laplace transform and mean.
- `Cluster_Final.tex:865-873` (`prop:gammaclosure`): Gamma closure under convolution.
- `Cluster_Final.tex:875-908` (`sec:beta`, `eq:beta`, `eq:betamean`): Beta specialization and
  mean.
- `Cluster_Final.tex:910-948` (`sec:dirichlet`): Dirichlet specialization and rate invariance.
- `Cluster_Final.tex:949-966` (`sec:margnals`, `eq:betamarginal`, `eq:marginalmean`): Dirichlet
  marginals and marginal means.
- `Cluster_Final.tex:968-1016` (`sec:properties`): uniform simplex law, boundary concentration,
  variance decay under scaling, mean scaling invariance, and Ferguson partition consistency.

## Formalization Notes

None for Section 4.
-/

public section

namespace Papers.arxiv_2106_06779

open Filter MeasureTheory ProbabilityTheory Set TauCeti TauCeti.Probability
open scoped ENNReal NNReal Topology

/-! ### Gamma conditioning distributions and shape regimes (`sec:gamma`, `eq:gamma`) -/

section GammaRegimes

/-- The positive-support density measure associated to `gammaPDFReal α lam` is Mathlib's
`gammaMeasure α lam`. -/
theorem supportPosDensity_gammaPDFReal (α lam : ℝ) :
    supportPosDensity (gammaPDFReal α lam) = gammaMeasure α lam := by
  rw [supportPosDensity_def, gammaMeasure_eq_withDensity_restrict_Ioi]
  rfl

/-- For positive shape `α` and rate `lam`, `gammaPDFReal α lam` is integrable on `(0, ∞)`. -/
theorem integrableOn_Ioi_gammaPDFReal {α lam : ℝ} (hα : 0 < α) (hlam : 0 < lam) :
    IntegrableOn (gammaPDFReal α lam) (Ioi (0 : ℝ)) :=
  (integrable_gammaPDFReal hα hlam).integrableOn

/-- For positive shape `α` and rate `lam`, `gammaPDFReal α lam` integrates to `1` on `(0, ∞)`. -/
theorem integral_Ioi_gammaPDFReal {α lam : ℝ} (hα : 0 < α) (hlam : 0 < lam) :
    ∫ x in Ioi (0 : ℝ), gammaPDFReal α lam x = 1 := by
  have _ : IsProbabilityMeasure (gammaMeasure α lam) := isProbabilityMeasure_gammaMeasure hα hlam
  have h1 : ∫ x : ℝ, (1 : ℝ) ∂gammaMeasure α lam = 1 := by simp
  rw [integral_gammaMeasure_eq_integral_Ioi hα hlam] at h1
  simp only [smul_eq_mul, mul_one] at h1
  rw [← h1]
  exact setIntegral_congr_fun measurableSet_Ioi fun x hx ↦ gammaPDFReal_of_nonneg hx.le

/-- Exponential specialization (`α = 1`, `eq:gamma`): for `0 ≤ x`,
`gammaPDFReal 1 lam x = lam * Real.exp (-(lam * x))`. -/
theorem gammaPDFReal_one_eq {lam x : ℝ} (hx : 0 ≤ x) :
    gammaPDFReal 1 lam x = lam * Real.exp (-(lam * x)) := by
  rw [gammaPDFReal_of_nonneg hx, Real.rpow_one, Real.Gamma_one, div_one, sub_self, Real.rpow_zero,
    mul_one]

/-- When `1 < α`, the Gamma density vanishes at `0`. -/
theorem gammaPDFReal_zero_of_one_lt {α lam : ℝ} (hα : 1 < α) :
    gammaPDFReal α lam 0 = 0 := by
  rw [gammaPDFReal_of_nonneg le_rfl, Real.zero_rpow (sub_pos.mpr hα).ne', mul_zero, zero_mul]

/-- For positive rate `lam`, `gammaPDFReal α lam x → 0` as `x → +∞`. -/
theorem tendsto_gammaPDFReal_atTop (α : ℝ) {lam : ℝ} (hlam : 0 < lam) :
    Tendsto (gammaPDFReal α lam) atTop (𝓝 0) := by
  have h0 := tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (α - 1) lam hlam
  have h1 : Tendsto (fun x : ℝ ↦ lam ^ α / Real.Gamma α * (x ^ (α - 1) * Real.exp (-lam * x)))
      atTop (𝓝 0) := by
    simpa only [mul_zero] using h0.const_mul (lam ^ α / Real.Gamma α)
  refine h1.congr' ?_
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with x hx
  rw [gammaPDFReal_of_nonneg hx, neg_mul, mul_assoc]

/-- When `0 < α < 1` and `0 < lam`, `gammaPDFReal α lam` diverges to `+∞` as `x → 0⁺`
(`1 / x`-type concentration near the origin). -/
theorem tendsto_gammaPDFReal_nhdsWithin_zero_atTop {α lam : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1)
    (hlam : 0 < lam) :
    Tendsto (gammaPDFReal α lam) (𝓝[>] 0) atTop := by
  have hpow : Tendsto (fun x : ℝ ↦ x ^ (α - 1)) (𝓝[>] 0) atTop :=
    tendsto_rpow_neg_nhdsGT_zero (sub_neg.mpr hα₁)
  have hfac_cont : Continuous (fun x : ℝ ↦ lam ^ α / Real.Gamma α * Real.exp (-(lam * x))) := by
    fun_prop
  have hfac_lim : Tendsto (fun x : ℝ ↦ lam ^ α / Real.Gamma α * Real.exp (-(lam * x)))
      (𝓝[>] 0) (𝓝 (lam ^ α / Real.Gamma α)) := by
    have h0 := (hfac_cont.continuousAt (x := 0)).tendsto.mono_left
      (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
    simpa only [mul_zero, neg_zero, Real.exp_zero, mul_one] using h0
  have hC : 0 < lam ^ α / Real.Gamma α :=
    div_pos (Real.rpow_pos_of_pos hlam α) (Real.Gamma_pos_of_pos hα₀)
  refine (hpow.atTop_mul_pos hC hfac_lim).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with x hx
  rw [gammaPDFReal_of_nonneg (le_of_lt hx)]
  ring

/-- Erlang specialization: for an integer shape `k ≥ 1`, `gammaPDFReal k lam` reduces to the
factorial Erlang density. -/
theorem gammaPDFReal_erlang_eq {k : ℕ} (hk : 1 ≤ k) {lam x : ℝ} (hx : 0 ≤ x) :
    gammaPDFReal k lam x = lam ^ k / (k - 1).factorial * x ^ (k - 1) * Real.exp (-(lam * x)) :=
  gammaPDFReal_nat_eq hk hx

end GammaRegimes

/-! ### Gamma Laplace transform and mean (`eq:lplcgamma`, `eq:gammamean`) -/

section GammaLaplace

/-- **Gamma Laplace transform (`eq:lplcgamma`)**: for `0 < α`, `0 < lam`, and `-lam < s`,
`laplaceTransformDensity (gammaPDFReal α lam) s = (lam / (lam + s)) ^ α`. -/
theorem laplaceTransformDensity_gammaPDFReal {α lam s : ℝ} (hα : 0 < α) (hlam : 0 < lam)
    (hs : -lam < s) :
    laplaceTransformDensity (gammaPDFReal α lam) s = (lam / (lam + s)) ^ α := by
  have hmgf := mgf_id_gammaMeasure hα hlam (t := -s) (by linarith)
  have hlhs : mgf id (gammaMeasure α lam) (-s) =
      laplaceTransformDensity (gammaPDFReal α lam) s := by
    rw [mgf, integral_gammaMeasure_eq_integral_Ioi hα hlam, laplaceTransformDensity_def]
    refine setIntegral_congr_fun measurableSet_Ioi fun x hx ↦ ?_
    simp only [id_eq, smul_eq_mul]
    rw [← gammaPDFReal_of_nonneg hx.le, mul_comm]
  have hden : 0 < lam + s := by linarith
  have hrhs : (1 - (-s) / lam) ^ (-α) = (lam / (lam + s)) ^ α := by
    have hfrac : 1 - (-s) / lam = (lam + s) / lam := by
      field_simp [hlam.ne']
      ring
    rw [hfrac, Real.rpow_neg (div_nonneg hden.le hlam.le),
      ← Real.inv_rpow (div_nonneg hden.le hlam.le), inv_div]
  rw [← hlhs, hmgf, hrhs]

/-- Derivative of the Gamma Laplace transform at `s = 0` (`eq:gammamean`). -/
theorem hasDerivAt_laplaceTransformDensity_gammaPDFReal {α lam : ℝ} (hα : 0 < α)
    (hlam : 0 < lam) :
    HasDerivAt (laplaceTransformDensity (gammaPDFReal α lam)) (-(α / lam)) 0 := by
  have hlin : HasDerivAt (fun s : ℝ ↦ lam + s) 1 0 :=
    (hasDerivAt_id' (0 : ℝ)).const_add lam
  have hdiv : HasDerivAt (fun s : ℝ ↦ lam / (lam + s)) (-(1 / lam)) 0 := by
    have h := (hasDerivAt_const (0 : ℝ) lam).div hlin (by simpa using hlam.ne')
    refine h.congr_deriv ?_
    simp only [add_zero, zero_mul, zero_sub, mul_one]
    field_simp [hlam.ne']
  have hrpow : HasDerivAt (fun s : ℝ ↦ (lam / (lam + s)) ^ α) (-(α / lam)) 0 := by
    have h := hdiv.rpow_const (p := α) (Or.inl (by simp [hlam.ne']))
    refine h.congr_deriv ?_
    simp only [add_zero, div_self hlam.ne', Real.one_rpow, mul_one]
    ring
  refine hrpow.congr_of_eventuallyEq ?_
  filter_upwards [Ioi_mem_nhds (by linarith : (-lam : ℝ) < 0)] with s hs
  exact laplaceTransformDensity_gammaPDFReal hα hlam hs

/-- Mean of the Gamma distribution via `- \widetilde{\gamma}'_{\alpha,\lambda}(0)`
(`eq:gammamean`). -/
theorem neg_deriv_laplaceTransformDensity_gammaPDFReal {α lam : ℝ} (hα : 0 < α) (hlam : 0 < lam) :
    -deriv (laplaceTransformDensity (gammaPDFReal α lam)) 0 = α / lam := by
  rw [(hasDerivAt_laplaceTransformDensity_gammaPDFReal hα hlam).deriv, neg_neg]

/-- The mean of `gammaMeasure α lam` equals `- \widetilde{\gamma}'_{\alpha,\lambda}(0)`
(`eq:gammamean`). -/
theorem mean_gammaMeasure_eq_neg_deriv_laplaceTransformDensity {α lam : ℝ} (hα : 0 < α)
    (hlam : 0 < lam) :
    ∫ x, x ∂gammaMeasure α lam = -deriv (laplaceTransformDensity (gammaPDFReal α lam)) 0 := by
  rw [integral_id_gammaMeasure hα hlam, neg_deriv_laplaceTransformDensity_gammaPDFReal hα hlam]

end GammaLaplace

/-! ### Property 1: Gamma closure under convolution (`prop:gammaclosure`) -/

section GammaClosure

/-- **Property 1 (`prop:gammaclosure`, measure form)**: convolution of Gamma measures with common
rate `lam > 0` adds the shape parameters. -/
theorem gammaMeasure_conv_gammaClosure {α₁ α₂ lam : ℝ} (hα₁ : 0 < α₁) (hα₂ : 0 < α₂)
    (hlam : 0 < lam) :
    gammaMeasure α₁ lam ∗ gammaMeasure α₂ lam = gammaMeasure (α₁ + α₂) lam :=
  gammaMeasure_conv_gammaMeasure hα₁ hα₂ hlam

/-- **Property 1 (`prop:gammaclosure`, Laplace-transform identity)**: multiplying two Gamma
Laplace transforms at common rate `lam` yields the Gamma Laplace transform of shape `α₁ + α₂`. -/
theorem laplaceTransformDensity_gammaPDFReal_mul {α₁ α₂ lam s : ℝ} (hα₁ : 0 < α₁) (hα₂ : 0 < α₂)
    (hlam : 0 < lam) (hs : -lam < s) :
    laplaceTransformDensity (gammaPDFReal α₁ lam) s *
        laplaceTransformDensity (gammaPDFReal α₂ lam) s =
      laplaceTransformDensity (gammaPDFReal (α₁ + α₂) lam) s := by
  rw [laplaceTransformDensity_gammaPDFReal hα₁ hlam hs,
    laplaceTransformDensity_gammaPDFReal hα₂ hlam hs,
    laplaceTransformDensity_gammaPDFReal (add_pos hα₁ hα₂) hlam hs,
    ← Real.rpow_add (div_pos hlam (by linarith))]

/-- **Property 1 (`prop:gammaclosure`, density convolution)**: for `0 < α₁, α₂`, `0 < lam`, and
`0 < x`, the Laplace convolution of `gammaPDFReal α₁ lam` and `gammaPDFReal α₂ lam` equals
`gammaPDFReal (α₁ + α₂) lam` pointwise. -/
theorem laplaceConv_gammaPDFReal {α₁ α₂ lam x : ℝ} (hα₁ : 0 < α₁) (hα₂ : 0 < α₂)
    (hlam : 0 < lam) (hx : 0 < x) :
    laplaceConv (gammaPDFReal α₁ lam) (gammaPDFReal α₂ lam) x =
      gammaPDFReal (α₁ + α₂) lam x := by
  have hstep :
      laplaceConv (gammaPDFReal α₁ lam) (gammaPDFReal α₂ lam) x =
        x * ∫ t in (0 : ℝ)..1,
          gammaPDFReal α₁ lam (x * t) * gammaPDFReal α₂ lam (x * (1 - t)) := by
    rw [laplaceConv_eq_integral_Ioc, ← intervalIntegral.integral_of_le hx.le]
    have hcomp := intervalIntegral.smul_integral_comp_mul_left
      (fun u ↦ gammaPDFReal α₁ lam u * gammaPDFReal α₂ lam (x - u)) x (a := 0) (b := 1)
    rw [mul_zero, mul_one, smul_eq_mul] at hcomp
    rw [← hcomp]
    congr 1
    refine intervalIntegral.integral_congr fun t _ ↦ ?_
    ring_nf
  have hlam_p : lam ^ α₁ * lam ^ α₂ = lam ^ (α₁ + α₂) := (Real.rpow_add hlam _ _).symm
  have hcongr :
      (∫ t in (0 : ℝ)..1, gammaPDFReal α₁ lam (x * t) * gammaPDFReal α₂ lam (x * (1 - t))) =
        ∫ t in (0 : ℝ)..1,
          (lam ^ (α₁ + α₂) / (Real.Gamma α₁ * Real.Gamma α₂) *
            x ^ (α₁ + α₂ - 2) * Real.exp (-(lam * x))) *
            (t ^ (α₁ - 1) * (1 - t) ^ (α₂ - 1)) := by
    rw [intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_of_le zero_le_one,
      integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
    refine setIntegral_congr_fun measurableSet_Ioo fun t ht ↦ ?_
    have ht0 : 0 < t := ht.1
    have ht1 : 0 < 1 - t := sub_pos.mpr ht.2
    rw [gammaPDFReal_of_nonneg (mul_pos hx ht0).le,
      gammaPDFReal_of_nonneg (mul_pos hx ht1).le,
      Real.mul_rpow hx.le ht0.le, Real.mul_rpow hx.le ht1.le]
    have hxp : x ^ (α₁ - 1) * x ^ (α₂ - 1) = x ^ (α₁ + α₂ - 2) := by
      rw [← Real.rpow_add hx]
      congr 1
      ring
    have hexp : Real.exp (-(lam * (x * t))) * Real.exp (-(lam * (x * (1 - t)))) =
        Real.exp (-(lam * x)) := by
      rw [← Real.exp_add]
      congr 1
      ring
    rw [← hlam_p, ← hxp, ← hexp]
    ring
  rw [hstep, hcongr, intervalIntegral.integral_const_mul,
    TauCeti.integral_rpow_mul_one_sub_rpow hα₁ hα₂, ProbabilityTheory.beta,
    gammaPDFReal_of_nonneg hx.le]
  have hxpow : x * x ^ (α₁ + α₂ - 2) = x ^ (α₁ + α₂ - 1) := by
    calc
      x * x ^ (α₁ + α₂ - 2) = x ^ (1 : ℝ) * x ^ (α₁ + α₂ - 2) := by rw [Real.rpow_one]
      _ = x ^ (1 + (α₁ + α₂ - 2)) := (Real.rpow_add hx _ _).symm
      _ = x ^ (α₁ + α₂ - 1) := by congr 1; ring
  have hG1 : Real.Gamma α₁ ≠ 0 := (Real.Gamma_pos_of_pos hα₁).ne'
  have hG2 : Real.Gamma α₂ ≠ 0 := (Real.Gamma_pos_of_pos hα₂).ne'
  have hG12 : Real.Gamma (α₁ + α₂) ≠ 0 := (Real.Gamma_pos_of_pos (add_pos hα₁ hα₂)).ne'
  rw [← hxpow]
  field_simp [hG1, hG2, hG12]

/-- Iterated convolution of Gamma densities with common rate `lam > 0` equals the Gamma density
with summed shape parameter on `(0, ∞)`. -/
theorem iterLaplaceConv_gammaPDFReal {n : ℕ} {a : Fin (n + 1) → ℝ} (ha : ∀ i, 0 < a i)
    {lam : ℝ} (hlam : 0 < lam) {x : ℝ} (hx : 0 < x) :
    iterLaplaceConv (fun i ↦ gammaPDFReal (a i) lam) x =
      gammaPDFReal (∑ i, a i) lam x := by
  induction n generalizing x with
  | zero => simp
  | succ n ih =>
      rw [iterLaplaceConv_succ]
      have hconv_eq :
          laplaceConv (iterLaplaceConv fun i : Fin (n + 1) ↦ gammaPDFReal (a i.castSucc) lam)
              (gammaPDFReal (a (Fin.last (n + 1))) lam) x =
            laplaceConv (gammaPDFReal (∑ i : Fin (n + 1), a i.castSucc) lam)
              (gammaPDFReal (a (Fin.last (n + 1))) lam) x := by
        simp only [laplaceConv_def]
        refine setIntegral_congr_fun measurableSet_Ioo fun u hu ↦ ?_
        rw [ih (fun i ↦ ha i.castSucc) hu.1]
      have hpos : 0 < ∑ i : Fin (n + 1), a i.castSucc :=
        Finset.sum_pos (fun i _ ↦ ha i.castSucc) Finset.univ_nonempty
      rw [hconv_eq, laplaceConv_gammaPDFReal hpos (ha (Fin.last (n + 1))) hlam hx]
      congr 1
      exact (Fin.sum_univ_castSucc a).symm

/-- `(n + 1)`-fold self-convolution of `gammaPDFReal α lam` equals
`gammaPDFReal ((n + 1) * α) lam` on `(0, ∞)`. -/
theorem selfLaplaceConv_gammaPDFReal {α lam : ℝ} (hα : 0 < α) (hlam : 0 < lam) (n : ℕ)
    {x : ℝ} (hx : 0 < x) :
    selfLaplaceConv (gammaPDFReal α lam) n x =
      gammaPDFReal (((n + 1 : ℕ) : ℝ) * α) lam x := by
  induction n generalizing x with
  | zero => simp [selfLaplaceConv_zero]
  | succ n ih =>
      rw [selfLaplaceConv_succ]
      have hconv_eq :
          laplaceConv (selfLaplaceConv (gammaPDFReal α lam) n) (gammaPDFReal α lam) x =
            laplaceConv (gammaPDFReal (((n + 1 : ℕ) : ℝ) * α) lam) (gammaPDFReal α lam) x := by
        simp only [laplaceConv_def]
        refine setIntegral_congr_fun measurableSet_Ioo fun u hu ↦ ?_
        rw [ih hu.1]
      have hpos : 0 < ((n + 1 : ℕ) : ℝ) * α := by positivity
      rw [hconv_eq, laplaceConv_gammaPDFReal hpos hα hlam hx]
      congr 2
      push_cast
      ring

/-- Laplace transform of the leave-one-out Gamma convolution `omitLaplaceConv`. -/
theorem laplaceTransformDensity_omitLaplaceConv_gammaPDFReal {ι : Type*} [Fintype ι]
    [DecidableEq ι] [Nontrivial ι] {a : ι → ℝ} (ha : ∀ i, 0 < a i) {lam s : ℝ}
    (hlam : 0 < lam) (hs : -lam < s) (i₀ : ι) :
    laplaceTransformDensity (omitLaplaceConv (fun i ↦ gammaPDFReal (a i) lam) i₀) s =
      (lam / (lam + s)) ^ (∑ j with j ≠ i₀, a j) := by
  have hint : ∀ i, IntegrableOn (fun x ↦ Real.exp (-s * x) * gammaPDFReal (a i) lam x)
      (Ioi (0 : ℝ)) := by
    intro i
    have hexp := integrable_exp_mul_id_gammaMeasure (ha i) hlam (t := -s) (by linarith)
    rw [integrable_gammaMeasure_iff_integrableOn_Ioi (ha i) hlam] at hexp
    refine hexp.congr_fun (fun x hx ↦ ?_) measurableSet_Ioi
    dsimp only
    rw [smul_eq_mul, ← gammaPDFReal_of_nonneg hx.le, mul_comm]
  rw [laplaceTransformDensity_omitLaplaceConv hint i₀]
  have hprod :
      (∏ j : {j : ι // j ≠ i₀}, laplaceTransformDensity (gammaPDFReal (a j.1) lam) s) =
        ∏ j : {j : ι // j ≠ i₀}, (lam / (lam + s)) ^ (a j.1) :=
    Finset.prod_congr rfl fun j _ ↦ laplaceTransformDensity_gammaPDFReal (ha j.1) hlam hs
  rw [hprod, ← Real.rpow_sum_of_pos (div_pos hlam (by linarith))]
  congr 1
  exact (Finset.sum_subtype (Finset.univ.filter fun j : ι ↦ j ≠ i₀)
    (p := fun j : ι ↦ j ≠ i₀) (fun _ ↦ by simp) a).symm

/-- Measure identity for the leave-one-out Gamma convolution (`sec:margnals`):
`supportPosDensity (omitLaplaceConv (fun i ↦ gammaPDFReal (a i) lam) i₀)` equals
`gammaMeasure (∑ j with j ≠ i₀, a j) lam`. -/
theorem supportPosDensity_omitLaplaceConv_gammaPDFReal {ι : Type*} [Fintype ι] [DecidableEq ι]
    [Nontrivial ι] {a : ι → ℝ} (ha : ∀ i, 0 < a i) {lam : ℝ} (hlam : 0 < lam) (i₀ : ι) :
    supportPosDensity (omitLaplaceConv (fun i ↦ gammaPDFReal (a i) lam) i₀) =
      gammaMeasure (∑ j with j ≠ i₀, a j) lam := by
  let f : ι → ℝ → ℝ := fun i ↦ gammaPDFReal (a i) lam
  let P : Measure (ι → ℝ) := Measure.pi fun i ↦ supportPosDensity (f i)
  have _ (i : ι) : IsProbabilityMeasure (supportPosDensity (f i)) := by
    rw [show supportPosDensity (f i) = gammaMeasure (a i) lam from
      supportPosDensity_gammaPDFReal (a i) lam]
    exact isProbabilityMeasure_gammaMeasure (ha i) hlam
  let X : ι → (ι → ℝ) → ℝ := fun i x ↦ x i
  have hindep : iIndepFun X P := iIndepFun_pi fun _ ↦ aemeasurable_id
  have hlaw_f : ∀ i, HasLaw (X i) (supportPosDensity (f i)) P := fun i ↦
    ⟨(measurable_pi_apply i).aemeasurable, (measurePreserving_eval _ i).map_eq⟩
  have hlaw_g : ∀ i, HasLaw (X i) (gammaMeasure (a i) lam) P := fun i ↦ by
    simpa only [f, supportPosDensity_gammaPDFReal] using hlaw_f i
  have h_omit := hasLaw_sum_omitLaplaceConv hindep
    (fun i ↦ measurable_gammaPDFReal (a i) lam)
    (fun i x _ ↦ gammaPDFReal_nonneg (ha i) hlam x)
    (fun i ↦ integrableOn_Ioi_gammaPDFReal (ha i) hlam) hlaw_f i₀
  obtain ⟨j₁, hj₁⟩ := exists_ne i₀
  have hne : (Finset.univ.filter fun j : ι ↦ j ≠ i₀).Nonempty := ⟨j₁, by simp [hj₁]⟩
  have h_gamma := hindep.hasLaw_sum_gammaMeasure hlam hne (fun i _ ↦ ha i) (fun i _ ↦ hlaw_g i)
  have hfun : (fun x ↦ ∑ j ∈ Finset.univ.filter (fun j : ι ↦ j ≠ i₀), X j x) =
      fun x ↦ ∑ j : {j : ι // j ≠ i₀}, X j.1 x := by
    ext x
    exact Finset.sum_subtype (Finset.univ.filter fun j : ι ↦ j ≠ i₀)
      (p := fun j : ι ↦ j ≠ i₀) (fun _ ↦ by simp) (fun j ↦ X j x)
  rw [hfun] at h_gamma
  exact h_omit.map_eq.symm.trans h_gamma.map_eq

/-- Almost-everywhere identity on `(0, ∞)` for the leave-one-out Gamma convolution
(`sec:margnals`). -/
theorem omitLaplaceConv_gammaPDFReal_ae {ι : Type*} [Fintype ι] [DecidableEq ι] [Nontrivial ι]
    {a : ι → ℝ} (ha : ∀ i, 0 < a i) {lam : ℝ} (hlam : 0 < lam) (i₀ : ι) :
    ∀ᵐ x ∂volume.restrict (Ioi (0 : ℝ)),
      omitLaplaceConv (fun i ↦ gammaPDFReal (a i) lam) i₀ x =
        gammaPDFReal (∑ j with j ≠ i₀, a j) lam x := by
  let g₁ : ℝ → ℝ := omitLaplaceConv (fun i ↦ gammaPDFReal (a i) lam) i₀
  let α' : ℝ := ∑ j with j ≠ i₀, a j
  let g₂ : ℝ → ℝ := gammaPDFReal α' lam
  have hα' : 0 < α' := by
    obtain ⟨j₁, hj₁⟩ := exists_ne i₀
    exact Finset.sum_pos (fun j _ ↦ ha j) ⟨j₁, by simp [hj₁]⟩
  have h_eq : supportPosDensity g₁ = supportPosDensity g₂ := by
    rw [supportPosDensity_gammaPDFReal]
    exact supportPosDensity_omitLaplaceConv_gammaPDFReal ha hlam i₀
  have hm₁ : Measurable fun x : ℝ ↦ ENNReal.ofReal (if 0 < x then g₁ x else 0) :=
    ENNReal.measurable_ofReal.comp
      ((measurable_omitLaplaceConv (fun i ↦ measurable_gammaPDFReal (a i) lam) i₀).ite
        measurableSet_Ioi measurable_const)
  have hm₂ : Measurable fun x : ℝ ↦ ENNReal.ofReal (if 0 < x then g₂ x else 0) :=
    ENNReal.measurable_ofReal.comp
      ((measurable_gammaPDFReal α' lam).ite measurableSet_Ioi measurable_const)
  have h_ae : (fun x ↦ ENNReal.ofReal (if 0 < x then g₁ x else 0)) =ᵐ[volume]
      fun x ↦ ENNReal.ofReal (if 0 < x then g₂ x else 0) := by
    rw [supportPosDensity_eq_withDensity_ite, supportPosDensity_eq_withDensity_ite] at h_eq
    have hr₁ := Measure.rnDeriv_withDensity volume hm₁
    have hr₂ := Measure.rnDeriv_withDensity volume hm₂
    exact hr₁.symm.trans (by simpa [h_eq] using hr₂)
  filter_upwards [ae_restrict_of_ae h_ae, ae_restrict_mem measurableSet_Ioi] with x hx hx0
  have hx0' : 0 < x := hx0
  simp only [hx0', ↓reduceIte] at hx
  have hg₁_nn : 0 ≤ g₁ x :=
    omitLaplaceConv_nonneg (fun i y _ ↦ gammaPDFReal_nonneg (ha i) hlam y) i₀ hx0'
  have hg₂_nn : 0 ≤ g₂ x := gammaPDFReal_nonneg hα' hlam x
  exact (ENNReal.ofReal_eq_ofReal_iff hg₁_nn hg₂_nn).mp hx

end GammaClosure

/-! ### Section 4.2: Dirichlet specialization (`sec:dirichlet`) -/

section DirichletSpecialization

/-- **Dirichlet specialization (`sec:dirichlet`)**: normalizing independent Gamma densities
with common positive rate `lam > 0` yields `dirichletMeasure a`, independent of `lam`. -/
theorem normalizedJointLaw_gammaPDFReal_eq_dirichletMeasure {ι : Type*} [Fintype ι] [Nonempty ι]
    {a : ι → ℝ} (ha : ∀ i, 0 < a i) {lam : ℝ} (hlam : 0 < lam) :
    normalizedJointLaw (fun i ↦ gammaPDFReal (a i) lam) = dirichletMeasure a := by
  have _ (i : ι) : SigmaFinite (gammaMeasure (a i) lam) := inferInstance
  have _ (i : ι) : SigmaFinite ((gammaMeasure (a i) lam).map (lam * ·)) := by
    rw [gammaMeasure_map_const_mul hlam]
    infer_instance
  have hpi_scale :
      Measure.pi (fun i ↦ gammaMeasure (a i) 1) =
        (Measure.pi fun i ↦ gammaMeasure (a i) lam).map (fun x i ↦ lam * x i) := by
    rw [Measure.pi_map_pi (fun i ↦ (measurable_const_mul lam).aemeasurable)]
    congr 1
    ext i
    rw [gammaMeasure_map_const_mul hlam, div_self hlam.ne']
  rw [normalizedJointLaw_def]
  simp_rw [supportPosDensity_gammaPDFReal]
  rw [dirichletMeasure_of_pos ha, hpi_scale,
    Measure.map_map (f := fun x : ι → ℝ ↦ fun i ↦ lam * x i)
      measurable_dirichletNormalize (by fun_prop)]
  refine Measure.map_congr (ae_of_all _ fun x ↦ ?_)
  exact (dirichletNormalize_const_mul hlam.ne' x).symm

/-- Rate-scaling invariance of the normalized Gamma joint law (`sec:dirichlet`): any common
positive rate `lam > 0` gives the same law on the simplex as unit rate `lam = 1`. -/
theorem normalizedJointLaw_gammaPDFReal_rate_invariant {ι : Type*} [Fintype ι] [Nonempty ι]
    {a : ι → ℝ} (ha : ∀ i, 0 < a i) {lam : ℝ} (hlam : 0 < lam) :
    normalizedJointLaw (fun i ↦ gammaPDFReal (a i) lam) =
      normalizedJointLaw (fun i ↦ gammaPDFReal (a i) 1) := by
  rw [normalizedJointLaw_gammaPDFReal_eq_dirichletMeasure ha hlam,
    normalizedJointLaw_gammaPDFReal_eq_dirichletMeasure ha one_pos]

/-- **Dirichlet chart density (`sec:dirichlet`)**: for Gamma conditioning densities with common
rate `lam > 0`, `normalizedChartDensityReal` coincides everywhere with `dirichletChartPDFReal`. -/
theorem normalizedChartDensityReal_gammaPDFReal {ι : Type*} [Fintype ι] [DecidableEq ι]
    {a : ι → ℝ} (ha : ∀ i, 0 < a i) {lam : ℝ} (hlam : 0 < lam) (i₀ : ι)
    (y : {i // i ≠ i₀} → ℝ) :
    normalizedChartDensityReal (fun i ↦ gammaPDFReal (a i) lam) i₀ y =
      dirichletChartPDFReal a i₀ y := by
  by_cases hy : y ∈ dirichletChartRegion i₀
  swap
  · rw [normalizedChartDensityReal_of_notMem _ _ hy, dirichletChartPDFReal_of_notMem _ hy]
  have _ : Nonempty ι := ⟨i₀⟩
  have hA : 0 < ∑ i, a i := Finset.sum_pos (fun i _ ↦ ha i) Finset.univ_nonempty
  have hcard : (Fintype.card {i // i ≠ i₀} : ℝ) + 1 = (Fintype.card ι : ℝ) := by
    have hnat : Fintype.card {i // i ≠ i₀} = Fintype.card ι - 1 := by
      simp [Fintype.card_subtype_compl]
    rw [hnat]
    exact_mod_cast Nat.sub_add_cancel (Fintype.card_pos (α := ι))
  have hint_eq :
      ∀ z ∈ Ioi (0 : ℝ),
        z ^ Fintype.card {i // i ≠ i₀} *
            ∏ i : ι, gammaPDFReal (a i) lam (z * dirichletChart i₀ y i) =
          dirichletChartPDFReal a i₀ y * gammaPDFReal (∑ i, a i) lam z := by
    intro z hz
    have hz0 : 0 < z := hz
    have hpi : ∀ i : ι, 0 < dirichletChart i₀ y i := dirichletChart_pos hy
    have hterm : ∀ i : ι,
        gammaPDFReal (a i) lam (z * dirichletChart i₀ y i) =
          (lam ^ a i / Real.Gamma (a i)) *
            (z ^ (a i - 1) * dirichletChart i₀ y i ^ (a i - 1)) *
            Real.exp (-(lam * (z * dirichletChart i₀ y i))) := by
      intro i
      rw [gammaPDFReal_of_nonneg (mul_pos hz0 (hpi i)).le,
        Real.mul_rpow hz0.le (hpi i).le]
    have hlam_p : ∏ i : ι, lam ^ a i = lam ^ (∑ i, a i) := by
      rw [Real.rpow_sum_of_pos hlam]
    have hz_p : ∏ i : ι, z ^ (a i - 1) = z ^ ((∑ i, a i) - (Fintype.card ι : ℝ)) := by
      rw [← Real.rpow_sum_of_pos hz0]
      congr 1
      simp [Finset.sum_sub_distrib]
    have hexp_p : ∏ i : ι, Real.exp (-(lam * (z * dirichletChart i₀ y i))) =
        Real.exp (-(lam * z)) := by
      rw [← Real.exp_sum, Finset.sum_neg_distrib]
      congr 2
      simp_rw [← mul_assoc, ← Finset.mul_sum, sum_dirichletChart, mul_one]
    have hzp :
        z ^ Fintype.card {i // i ≠ i₀} * z ^ ((∑ i, a i) - (Fintype.card ι : ℝ)) =
          z ^ ((∑ i, a i) - 1) := by
      rw [← Real.rpow_natCast z (Fintype.card {i // i ≠ i₀}), ← Real.rpow_add hz0]
      congr 1
      linarith [hcard]
    have hchart_p :
        (∏ i : ι, dirichletChart i₀ y i ^ (a i - 1)) =
          (∏ j : {i // i ≠ i₀}, y j ^ (a j - 1)) * (1 - ∑ j, y j) ^ (a i₀ - 1) := by
      rw [Fintype.prod_eq_mul_prod_subtype_ne (fun i ↦ dirichletChart i₀ y i ^ (a i - 1)) i₀,
        dirichletChart_apply_self, mul_comm]
      congr 1
      refine Finset.prod_congr rfl fun j _ ↦ ?_
      rw [dirichletChart_apply_coe]
    have hGA : Real.Gamma (∑ i, a i) ≠ 0 := (Real.Gamma_pos_of_pos hA).ne'
    rw [Finset.prod_congr rfl fun i _ ↦ hterm i, Finset.prod_mul_distrib,
      Finset.prod_mul_distrib, Finset.prod_div_distrib, Finset.prod_mul_distrib,
      hlam_p, hz_p, hexp_p, hchart_p, dirichletChartPDFReal_of_mem a hy,
      gammaPDFReal_of_nonneg hz0.le]
    have h_reorder :
        z ^ Fintype.card {i // i ≠ i₀} *
            (lam ^ (∑ i, a i) / (∏ i, Real.Gamma (a i)) *
              (z ^ ((∑ i, a i) - (Fintype.card ι : ℝ)) *
                ((∏ j : {i // i ≠ i₀}, y j ^ (a j - 1)) * (1 - ∑ j, y j) ^ (a i₀ - 1))) *
              Real.exp (-(lam * z))) =
          (lam ^ (∑ i, a i) / (∏ i, Real.Gamma (a i))) *
            (z ^ Fintype.card {i // i ≠ i₀} * z ^ ((∑ i, a i) - (Fintype.card ι : ℝ))) *
            ((∏ j : {i // i ≠ i₀}, y j ^ (a j - 1)) * (1 - ∑ j, y j) ^ (a i₀ - 1)) *
            Real.exp (-(lam * z)) := by ring
    rw [h_reorder, hzp]
    field_simp [hGA]
  rw [normalizedChartDensityReal_of_mem _ _ hy,
    setIntegral_congr_fun measurableSet_Ioi hint_eq,
    integral_const_mul, integral_Ioi_gammaPDFReal hA hlam, mul_one]

end DirichletSpecialization

/-! ### Section 4.1: Beta specialization and mean (`sec:beta`, `eq:beta`, `eq:betamean`) -/

section BetaSpecialization

/-- Explicit Beta-normalization integral (`eq:beta`): for `0 < α₁, α₂`, `0 < lam`, and
`p ∈ (0, 1)`, `\int_0^\infty z \gamma_{\alpha_1,\lambda}(zp)\gamma_{\alpha_2,\lambda}(z(1-p))dz`
equals `betaPDFReal α₁ α₂ p`, independent of `lam`. -/
theorem integral_mul_gammaPDFReal_pair {α₁ α₂ lam p : ℝ} (hα₁ : 0 < α₁) (hα₂ : 0 < α₂)
    (hlam : 0 < lam) (hp : p ∈ Ioo (0 : ℝ) 1) :
    ∫ z in Ioi (0 : ℝ),
        z * gammaPDFReal α₁ lam (z * p) * gammaPDFReal α₂ lam (z * (1 - p)) =
      betaPDFReal α₁ α₂ p := by
  have hp0 : 0 < p := hp.1
  have hp1 : 0 < 1 - p := sub_pos.mpr hp.2
  have h12 : 0 < α₁ + α₂ := add_pos hα₁ hα₂
  have hlam_p : lam ^ α₁ * lam ^ α₂ = lam ^ (α₁ + α₂) := (Real.rpow_add hlam _ _).symm
  have hint_eq :
      ∀ z ∈ Ioi (0 : ℝ),
        z * gammaPDFReal α₁ lam (z * p) * gammaPDFReal α₂ lam (z * (1 - p)) =
          betaPDFReal α₁ α₂ p * gammaPDFReal (α₁ + α₂) lam z := by
    intro z hz
    have hz0 : 0 < z := hz
    rw [gammaPDFReal_of_nonneg (mul_pos hz0 hp0).le,
      gammaPDFReal_of_nonneg (mul_pos hz0 hp1).le,
      gammaPDFReal_of_nonneg hz0.le, ProbabilityTheory.betaPDFReal]
    split_ifs with h
    swap
    · exact absurd ⟨hp.1, hp.2⟩ h
    have hzp : z * z ^ (α₁ - 1) * z ^ (α₂ - 1) = z ^ (α₁ + α₂ - 1) := by
      calc
        z * z ^ (α₁ - 1) * z ^ (α₂ - 1) = z ^ (1 : ℝ) * z ^ (α₁ - 1) * z ^ (α₂ - 1) := by
          rw [Real.rpow_one]
        _ = z ^ (1 + (α₁ - 1)) * z ^ (α₂ - 1) := by rw [← Real.rpow_add hz0]
        _ = z ^ (1 + (α₁ - 1) + (α₂ - 1)) := by rw [← Real.rpow_add hz0]
        _ = z ^ (α₁ + α₂ - 1) := by congr 1; ring
    have hexp : Real.exp (-(lam * (z * p))) * Real.exp (-(lam * (z * (1 - p)))) =
        Real.exp (-(lam * z)) := by
      rw [← Real.exp_add]
      congr 1
      ring
    have hG1 : Real.Gamma α₁ ≠ 0 := (Real.Gamma_pos_of_pos hα₁).ne'
    have hG2 : Real.Gamma α₂ ≠ 0 := (Real.Gamma_pos_of_pos hα₂).ne'
    have hG12 : Real.Gamma (α₁ + α₂) ≠ 0 := (Real.Gamma_pos_of_pos h12).ne'
    rw [ProbabilityTheory.beta, Real.mul_rpow hz0.le hp0.le, Real.mul_rpow hz0.le hp1.le]
    have h_reorder :
        z * (lam ^ α₁ / Real.Gamma α₁ * (z ^ (α₁ - 1) * p ^ (α₁ - 1)) *
              Real.exp (-(lam * (z * p)))) *
            (lam ^ α₂ / Real.Gamma α₂ * (z ^ (α₂ - 1) * (1 - p) ^ (α₂ - 1)) *
              Real.exp (-(lam * (z * (1 - p))))) =
          (lam ^ α₁ * lam ^ α₂) / (Real.Gamma α₁ * Real.Gamma α₂) *
            (z * z ^ (α₁ - 1) * z ^ (α₂ - 1)) * (p ^ (α₁ - 1) * (1 - p) ^ (α₂ - 1)) *
            (Real.exp (-(lam * (z * p))) * Real.exp (-(lam * (z * (1 - p))))) := by ring
    rw [h_reorder, hlam_p, hzp, hexp]
    field_simp [hG1, hG2, hG12]
  rw [setIntegral_congr_fun measurableSet_Ioi hint_eq, integral_const_mul,
    integral_Ioi_gammaPDFReal h12 hlam, mul_one]

/-- **Section 4.1 (`sec:beta`)**: normalizing two independent Gamma variables with common positive
rate `lam > 0` yields the Beta law `betaMeasure (a 0) (a 1)` on the first coordinate. -/
theorem normalizedJointLaw_finTwo_gammaPDFReal_map_eval_zero {a : Fin 2 → ℝ} (ha : ∀ i, 0 < a i)
    {lam : ℝ} (hlam : 0 < lam) :
    (normalizedJointLaw (fun i : Fin 2 ↦ gammaPDFReal (a i) lam)).map (fun p ↦ p 0) =
      betaMeasure (a 0) (a 1) := by
  rw [normalizedJointLaw_gammaPDFReal_eq_dirichletMeasure ha hlam,
    map_eval_zero_dirichletMeasure_fin_two ha]

/-- Helper transferring an `a.e.` equality on `(0, ∞)` through scaling by `c > 0`. -/
private lemma ae_Ioi_comp_mul_right {g₁ g₂ : ℝ → ℝ}
    (h_ae : ∀ᵐ u ∂volume.restrict (Ioi (0 : ℝ)), g₁ u = g₂ u) {c : ℝ} (hc : 0 < c) :
    ∀ᵐ z ∂volume, z ∈ Ioi (0 : ℝ) → g₁ (z * c) = g₂ (z * c) := by
  have hqmp : QuasiMeasurePreserving (fun z : ℝ ↦ c * z) volume volume := by
    refine ⟨(measurable_const_mul c).aemeasurable, fun s hs ↦ ?_⟩
    rw [Real.map_volume_mul_left hc.ne', smul_apply, hs, smul_eq_mul, mul_zero]
  have h_all : ∀ᵐ u ∂volume, u ∈ Ioi (0 : ℝ) → g₁ u = g₂ u :=
    (ae_restrict_iff' measurableSet_Ioi).mp h_ae
  filter_upwards [hqmp.ae h_all] with z hz hz0
  rw [mul_comm z c]
  exact hz (mul_pos hc hz0)

/-- Shape-shift identity (`eq:betamean` integrand step):
`p * betaPDFReal α₁ α₂ p = (α₁ / (α₁ + α₂)) * betaPDFReal (α₁ + 1) α₂ p`. -/
theorem mul_betaPDFReal_eq {α₁ α₂ : ℝ} (hα₁ : 0 < α₁) (hα₂ : 0 < α₂) (p : ℝ) :
    p * betaPDFReal α₁ α₂ p = (α₁ / (α₁ + α₂)) * betaPDFReal (α₁ + 1) α₂ p := by
  have h12 : 0 < α₁ + α₂ := add_pos hα₁ hα₂
  rw [betaPDFReal_add_one_left hα₁.ne' h12.ne' p]
  field_simp [hα₁.ne', h12.ne']

/-- **Beta mean (`eq:betamean`)**: derived explicitly from the shape-shift step
`p * betaPDFReal α₁ α₂ p = (α₁ / (α₁ + α₂)) * betaPDFReal (α₁ + 1) α₂ p`. -/
theorem beta_mean_eq_ratio {α₁ α₂ : ℝ} (hα₁ : 0 < α₁) (hα₂ : 0 < α₂) :
    ∫ p, p ∂betaMeasure α₁ α₂ = α₁ / (α₁ + α₂) := by
  have h_int_one : ∫ p, betaPDFReal (α₁ + 1) α₂ p = 1 := by
    have _ : IsProbabilityMeasure (betaMeasure (α₁ + 1) α₂) :=
      isProbabilityMeasureBeta (by linarith) hα₂
    have h1 := integral_betaMeasure_eq (by linarith : 0 < α₁ + 1) hα₂ (fun _ ↦ (1 : ℝ))
    simp only [smul_eq_mul, mul_one, integral_const, measureReal_def, measure_univ,
      ENNReal.toReal_one] at h1
    exact h1.symm
  rw [integral_betaMeasure_eq hα₁ hα₂]
  simp_rw [smul_eq_mul, mul_comm (betaPDFReal α₁ α₂ _), mul_betaPDFReal_eq hα₁ hα₂,
    integral_const_mul, h_int_one, mul_one]

end BetaSpecialization

/-! ### Section 4.3: Dirichlet marginals (`sec:margnals`, `eq:betamarginal`, `eq:marginalmean`) -/

section DirichletMarginals

/-- **Section 4.3 (`sec:margnals`)**: for Gamma conditioning densities with common positive rate
`lam > 0`, the marginal law of coordinate `i₀` under `normalizedJointLaw` is the Beta law
`betaMeasure (a i₀) (∑ j with j ≠ i₀, a j)`. -/
theorem map_eval_normalizedJointLaw_gammaPDFReal {ι : Type*} [Fintype ι] [DecidableEq ι]
    [Nontrivial ι] {a : ι → ℝ} (ha : ∀ i, 0 < a i) {lam : ℝ} (hlam : 0 < lam) (i₀ : ι) :
    (normalizedJointLaw (fun i ↦ gammaPDFReal (a i) lam)).map (fun p ↦ p i₀) =
      betaMeasure (a i₀) (∑ j with j ≠ i₀, a j) := by
  rw [normalizedJointLaw_gammaPDFReal_eq_dirichletMeasure ha hlam,
    map_eval_dirichletMeasure ha i₀]

/-- **Section 4.3 (`sec:margnals`, `eq:betamarginal`)**: for Gamma conditioning densities with
common positive rate `lam > 0`, `normalizedMarginalDensityReal` equals
`betaPDFReal (a i₀) (∑ j with j ≠ i₀, a j)` for all `p : ℝ`. -/
theorem normalizedMarginalDensityReal_gammaPDFReal {ι : Type*} [Fintype ι] [DecidableEq ι]
    [Nontrivial ι] {a : ι → ℝ} (ha : ∀ i, 0 < a i) {lam : ℝ} (hlam : 0 < lam) (i₀ : ι)
    (p : ℝ) :
    normalizedMarginalDensityReal (fun i ↦ gammaPDFReal (a i) lam) i₀ p =
      betaPDFReal (a i₀) (∑ j with j ≠ i₀, a j) p := by
  by_cases hp : p ∈ Ioo (0 : ℝ) 1
  · have h_ae := ae_Ioi_comp_mul_right (omitLaplaceConv_gammaPDFReal_ae ha hlam i₀)
      (sub_pos.mpr hp.2)
    obtain ⟨j₁, hj₁⟩ := exists_ne i₀
    have hα' : 0 < ∑ j with j ≠ i₀, a j :=
      Finset.sum_pos (fun j _ ↦ ha j) ⟨j₁, by simp [hj₁]⟩
    rw [normalizedMarginalDensityReal_of_mem _ _ hp]
    calc
      ∫ z in Ioi (0 : ℝ), z * gammaPDFReal (a i₀) lam (z * p) *
          omitLaplaceConv (fun i ↦ gammaPDFReal (a i) lam) i₀ (z * (1 - p))
        = ∫ z in Ioi (0 : ℝ), z * gammaPDFReal (a i₀) lam (z * p) *
            gammaPDFReal (∑ j with j ≠ i₀, a j) lam (z * (1 - p)) :=
          setIntegral_congr_ae measurableSet_Ioi (h_ae.mono fun z hz hz0 ↦ by rw [hz hz0])
      _ = betaPDFReal (a i₀) (∑ j with j ≠ i₀, a j) p :=
          integral_mul_gammaPDFReal_pair (ha i₀) hα' hlam hp
  · rw [normalizedMarginalDensityReal_of_notMem _ _ hp, ProbabilityTheory.betaPDFReal]
    split_ifs with h
    · exact absurd ⟨h.1, h.2⟩ hp
    · rfl

/-- **Section 4.1 (`sec:beta`, `eq:beta`)**: for `Fin 2` Gamma conditioning densities with common
positive rate `lam > 0`, `normalizedMarginalDensityReal` equals `betaPDFReal (a 0) (a 1)`
everywhere on `ℝ`. -/
theorem normalizedMarginalDensityReal_finTwo_gammaPDFReal {a : Fin 2 → ℝ} (ha : ∀ i, 0 < a i)
    {lam : ℝ} (hlam : 0 < lam) (p : ℝ) :
    normalizedMarginalDensityReal (fun i : Fin 2 ↦ gammaPDFReal (a i) lam) 0 p =
      betaPDFReal (a 0) (a 1) p := by
  have herase : Finset.univ.erase (0 : Fin 2) = {1} := by decide
  have hsum : (∑ j with j ≠ (0 : Fin 2), a j) = a 1 := by
    rw [Finset.filter_ne', herase, Finset.sum_singleton]
  simpa only [hsum] using normalizedMarginalDensityReal_gammaPDFReal ha hlam 0 p

/-- Marginal mean of `normalizedJointLaw` for Gamma conditioning densities (`eq:marginalmean`). -/
theorem integral_eval_normalizedJointLaw_gammaPDFReal {ι : Type*} [Fintype ι] [Nonempty ι]
    {a : ι → ℝ} (ha : ∀ i, 0 < a i) {lam : ℝ} (hlam : 0 < lam) (i₀ : ι) :
    ∫ p : EuclideanSpace ℝ ι, p i₀ ∂normalizedJointLaw (fun i ↦ gammaPDFReal (a i) lam) =
      a i₀ / ∑ j, a j := by
  rw [normalizedJointLaw_gammaPDFReal_eq_dirichletMeasure ha hlam,
    integral_eval_dirichletMeasure ha i₀]

/-- Omitted-coordinate mean identity (`sec:margnals`, `\mu_n = 1 - \sum_{i \ne n} \mu_i`):
`1 - ∑ j ≠ i₀, E[p_j] = a i₀ / ∑ j, a j`. -/
theorem one_sub_sum_ne_integral_eval_dirichletMeasure {ι : Type*} [Fintype ι] [DecidableEq ι]
    {a : ι → ℝ} (ha : ∀ i, 0 < a i) (i₀ : ι) :
    1 - ∑ j : {j // j ≠ i₀}, ∫ p : EuclideanSpace ℝ ι, p j.1 ∂dirichletMeasure a =
      a i₀ / ∑ j, a j := by
  have _ : Nonempty ι := ⟨i₀⟩
  have hsum_pos : ∑ j, a j ≠ 0 :=
    (Finset.sum_pos (fun j _ ↦ ha j) Finset.univ_nonempty).ne'
  simp_rw [integral_eval_dirichletMeasure ha]
  rw [← Finset.sum_div, one_sub_div hsum_pos]
  congr 1
  have hsplit := Fintype.sum_eq_add_sum_subtype_ne a i₀
  linarith

end DirichletMarginals

/-! ### Section 4.4: Dirichlet properties (`sec:properties`) -/

section DirichletProperties

/-- **Uniform simplex case (`sec:properties`)**: when all shape parameters equal `1`,
`dirichletChartPDFReal` on `dirichletChartRegion i₀` is the constant `(card ι - 1)!`. -/
theorem dirichletChartPDFReal_const_one {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (i₀ : ι) {y : {i // i ≠ i₀} → ℝ} (hy : y ∈ dirichletChartRegion i₀) :
    dirichletChartPDFReal (fun _ ↦ 1) i₀ y = ((Fintype.card ι - 1).factorial : ℝ) := by
  rw [dirichletChartPDFReal_of_mem _ hy]
  have hsum : (∑ _i : ι, (1 : ℝ)) = ((Fintype.card ι - 1 : ℕ) : ℝ) + 1 := by
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
    exact_mod_cast (Nat.sub_add_cancel (Fintype.card_pos (α := ι))).symm
  rw [hsum, Real.Gamma_nat_eq_factorial]
  simp

/-- At `a = fun _ ↦ 1`, the Dirichlet measure is the uniform distribution on the simplex chart
with constant density `(card ι - 1)!`. -/
theorem dirichletMeasure_const_one_eq_uniform {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (i₀ : ι) :
    dirichletMeasure (fun _ ↦ 1) =
      ((volume.restrict (dirichletChartRegion i₀)).withDensity
        fun _ ↦ ENNReal.ofReal ((Fintype.card ι - 1).factorial : ℝ)).map (dirichletChart i₀) := by
  rw [dirichletMeasure_eq_map_withDensity_dirichletChartPDF (fun _ ↦ one_pos) i₀,
    ← withDensity_indicator (measurableSet_dirichletChartRegion i₀)]
  congr 2
  ext y
  by_cases hy : y ∈ dirichletChartRegion i₀
  · rw [indicator_of_mem hy, dirichletChartPDF_eq_ofReal, dirichletChartPDFReal_const_one i₀ hy]
  · rw [indicator_of_notMem hy, dirichletChartPDF_of_notMem _ hy]

/-- The Lebesgue volume of the `(card ι - 1)`-dimensional simplex chart `dirichletChartRegion i₀`
is `1 / (card ι - 1)!`. -/
theorem volume_real_dirichletChartRegion {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (i₀ : ι) :
    (volume : Measure ({i // i ≠ i₀} → ℝ)).real (dirichletChartRegion i₀) =
      (((Fintype.card ι - 1).factorial : ℝ))⁻¹ := by
  have h1 := lintegral_dirichletChartPDF_eq_one (a := fun _ : ι ↦ (1 : ℝ)) (fun _ ↦ one_pos) i₀
  have h_eq : ∫⁻ y, dirichletChartPDF (fun _ : ι ↦ (1 : ℝ)) i₀ y =
      ENNReal.ofReal ((Fintype.card ι - 1).factorial : ℝ) * volume (dirichletChartRegion i₀) := by
    calc
      ∫⁻ y, dirichletChartPDF (fun _ : ι ↦ (1 : ℝ)) i₀ y
        = ∫⁻ y, (dirichletChartRegion i₀).indicator
            (fun _ ↦ ENNReal.ofReal ((Fintype.card ι - 1).factorial : ℝ)) y := by
          refine lintegral_congr fun y ↦ ?_
          by_cases hy : y ∈ dirichletChartRegion i₀
          · rw [indicator_of_mem hy, dirichletChartPDF_eq_ofReal,
              dirichletChartPDFReal_const_one i₀ hy]
          · rw [indicator_of_notMem hy, dirichletChartPDF_of_notMem _ hy]
      _ = ∫⁻ _ in dirichletChartRegion i₀,
            ENNReal.ofReal ((Fintype.card ι - 1).factorial : ℝ) :=
          lintegral_indicator (measurableSet_dirichletChartRegion i₀) _
      _ = ENNReal.ofReal ((Fintype.card ι - 1).factorial : ℝ) *
            volume (dirichletChartRegion i₀) := by
          rw [setLIntegral_const]
  rw [h_eq] at h1
  have hfac_pos : (0 : ℝ) < ((Fintype.card ι - 1).factorial : ℝ) := by positivity
  have hne0 : ENNReal.ofReal ((Fintype.card ι - 1).factorial : ℝ) ≠ 0 :=
    (ENNReal.ofReal_pos.mpr hfac_pos).ne'
  have hne_top : ENNReal.ofReal ((Fintype.card ι - 1).factorial : ℝ) ≠ ⊤ := ENNReal.ofReal_ne_top
  have hvol : volume (dirichletChartRegion i₀) =
      (ENNReal.ofReal ((Fintype.card ι - 1).factorial : ℝ))⁻¹ := by
    have hinv := congrArg ((ENNReal.ofReal ((Fintype.card ι - 1).factorial : ℝ))⁻¹ * ·) h1
    rw [← mul_assoc, ENNReal.inv_mul_cancel hne0 hne_top, one_mul, mul_one] at hinv
    exact hinv
  rw [measureReal_def, hvol, ENNReal.toReal_inv, ENNReal.toReal_ofReal hfac_pos.le]

/-- Boundary behavior (`sec:properties`): when `1 < α`, `betaPDFReal α β p → 0` as `p → 0⁺`,
pushing probability mass away from the boundary `p = 0`. -/
theorem tendsto_betaPDFReal_nhdsGT_zero_zero {α β : ℝ} (hα : 1 < α) :
    Tendsto (betaPDFReal α β) (𝓝[>] 0) (𝓝 0) := by
  have hpow : Continuous fun p : ℝ ↦ p ^ (α - 1) :=
    continuous_id.rpow_const fun _ ↦ Or.inr (sub_pos.mpr hα).le
  have hpow0 : Tendsto (fun p : ℝ ↦ p ^ (α - 1)) (𝓝[>] 0) (𝓝 0) := by
    have h := (hpow.continuousAt (x := 0)).tendsto.mono_left
      (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
    simpa only [Real.zero_rpow (sub_pos.mpr hα).ne'] using h
  have hsub0 : Tendsto (fun p : ℝ ↦ (1 - p) ^ (β - 1)) (𝓝[>] 0) (𝓝 1) := by
    have hcont : ContinuousAt (fun p : ℝ ↦ (1 - p) ^ (β - 1)) 0 :=
      (continuousAt_const.sub continuousAt_id).rpow_const (Or.inl (by norm_num))
    have h := hcont.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
    simpa only [sub_zero, Real.one_rpow] using h
  have hlim : Tendsto (fun p : ℝ ↦ (1 / ProbabilityTheory.beta α β) * p ^ (α - 1) *
      (1 - p) ^ (β - 1)) (𝓝[>] 0) (𝓝 0) := by
    simpa only [mul_zero, zero_mul] using ((hpow0.const_mul (1 / ProbabilityTheory.beta α β)).mul
      hsub0)
  refine hlim.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with p hp
  rw [ProbabilityTheory.betaPDFReal]
  split_ifs with h
  · rfl
  · exact absurd ⟨hp.1, hp.2⟩ h

/-- Boundary behavior (`sec:properties`): when `0 < α < 1`, `betaPDFReal α β p → +∞` as `p → 0⁺`,
pushing probability mass toward the boundary `p = 0`. -/
theorem tendsto_betaPDFReal_nhdsGT_zero_atTop {α β : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1)
    (hβ : 0 < β) :
    Tendsto (betaPDFReal α β) (𝓝[>] 0) atTop := by
  have hpow : Tendsto (fun p : ℝ ↦ p ^ (α - 1)) (𝓝[>] 0) atTop :=
    tendsto_rpow_neg_nhdsGT_zero (sub_neg.mpr hα₁)
  have hsub0 : Tendsto (fun p : ℝ ↦ (1 / ProbabilityTheory.beta α β) * (1 - p) ^ (β - 1))
      (𝓝[>] 0) (𝓝 (1 / ProbabilityTheory.beta α β)) := by
    have hcont : ContinuousAt (fun p : ℝ ↦ (1 - p) ^ (β - 1)) 0 :=
      (continuousAt_const.sub continuousAt_id).rpow_const (Or.inl (by norm_num))
    have h := (hcont.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))).const_mul
      (1 / ProbabilityTheory.beta α β)
    simpa only [sub_zero, Real.one_rpow, mul_one] using h
  have hC : 0 < 1 / ProbabilityTheory.beta α β := one_div_pos.mpr (beta_pos hα₀ hβ)
  refine (hpow.atTop_mul_pos hC hsub0).congr' ?_
  filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with p hp
  rw [ProbabilityTheory.betaPDFReal]
  split_ifs with h
  · ring
  · exact absurd ⟨hp.1, hp.2⟩ h

/-- Boundary decay for a Dirichlet coordinate marginal when `1 < a i₀` (`sec:properties`). -/
theorem tendsto_normalizedMarginalDensityReal_gammaPDFReal_nhdsGT_zero_zero {ι : Type*}
    [Fintype ι] [DecidableEq ι] [Nontrivial ι] {a : ι → ℝ} (ha : ∀ i, 0 < a i)
    {lam : ℝ} (hlam : 0 < lam) {i₀ : ι} (hi₀ : 1 < a i₀) :
    Tendsto (normalizedMarginalDensityReal (fun i ↦ gammaPDFReal (a i) lam) i₀)
      (𝓝[>] 0) (𝓝 0) := by
  rw [show normalizedMarginalDensityReal (fun i ↦ gammaPDFReal (a i) lam) i₀ =
      betaPDFReal (a i₀) (∑ j with j ≠ i₀, a j) from
    funext (normalizedMarginalDensityReal_gammaPDFReal ha hlam i₀)]
  exact tendsto_betaPDFReal_nhdsGT_zero_zero hi₀

/-- Boundary blow-up for a Dirichlet coordinate marginal when `0 < a i₀ < 1`
(`sec:properties`). -/
theorem tendsto_normalizedMarginalDensityReal_gammaPDFReal_nhdsGT_zero_atTop {ι : Type*}
    [Fintype ι] [DecidableEq ι] [Nontrivial ι] {a : ι → ℝ} (ha : ∀ i, 0 < a i)
    {lam : ℝ} (hlam : 0 < lam) {i₀ : ι} (hi₀ : a i₀ < 1) :
    Tendsto (normalizedMarginalDensityReal (fun i ↦ gammaPDFReal (a i) lam) i₀)
      (𝓝[>] 0) atTop := by
  obtain ⟨j₁, hj₁⟩ := exists_ne i₀
  have hα' : 0 < ∑ j with j ≠ i₀, a j :=
    Finset.sum_pos (fun j _ ↦ ha j) ⟨j₁, by simp [hj₁]⟩
  rw [show normalizedMarginalDensityReal (fun i ↦ gammaPDFReal (a i) lam) i₀ =
      betaPDFReal (a i₀) (∑ j with j ≠ i₀, a j) from
    funext (normalizedMarginalDensityReal_gammaPDFReal ha hlam i₀)]
  exact tendsto_betaPDFReal_nhdsGT_zero_atTop (ha i₀) hi₀ hα'

/-- Even when some `a i < 1` pushes mass toward the axes, the coordinate mean still lies strictly
inside `(0, 1)` whenever `Nontrivial ι` (`sec:properties`). -/
theorem integral_eval_dirichletMeasure_mem_Ioo {ι : Type*} [Fintype ι] [Nontrivial ι]
    {a : ι → ℝ} (ha : ∀ i, 0 < a i) (i₀ : ι) :
    ∫ p : EuclideanSpace ℝ ι, p i₀ ∂dirichletMeasure a ∈ Ioo (0 : ℝ) 1 := by
  classical
  rw [integral_eval_dirichletMeasure ha i₀]
  obtain ⟨j₁, hj₁⟩ := exists_ne i₀
  have hrest : 0 < ∑ j : {j // j ≠ i₀}, a j.1 :=
    Finset.sum_pos (fun j _ ↦ ha j.1) ⟨⟨j₁, hj₁⟩, Finset.mem_univ _⟩
  have hsum : a i₀ < ∑ j, a j := by
    rw [Fintype.sum_eq_add_sum_subtype_ne a i₀]
    linarith
  have hpos : 0 < ∑ j, a j := lt_trans (ha i₀) hsum
  exact ⟨div_pos (ha i₀) hpos, (div_lt_one hpos).mpr hsum⟩

/-- Variance of coordinate `i₀` under globally scaled concentration `c • a` (`sec:properties`). -/
theorem variance_eval_dirichletMeasure_const_mul {ι : Type*} [Fintype ι] [DecidableEq ι]
    {a : ι → ℝ} (ha : ∀ i, 0 < a i) (i₀ : ι) {c : ℝ} (hc : 0 < c) :
    variance (fun p : EuclideanSpace ℝ ι ↦ p i₀) (dirichletMeasure (fun j ↦ c * a j)) =
      (a i₀ * ∑ j with j ≠ i₀, a j) / ((∑ j, a j) ^ 2 * (c * ∑ j, a j + 1)) := by
  have _ : Nonempty ι := ⟨i₀⟩
  have hc_pos : ∀ i, 0 < c * a i := fun i ↦ mul_pos hc (ha i)
  have hsum_pos : 0 < ∑ j, a j := Finset.sum_pos (fun j _ ↦ ha j) Finset.univ_nonempty
  have hden : c * ∑ j, a j + 1 ≠ 0 := by positivity
  have htot : (∑ j, a j) - a i₀ = ∑ j with j ≠ i₀, a j := by
    have hsplit := Fintype.sum_eq_add_sum_subtype_ne a i₀
    rw [← Finset.sum_subtype (Finset.univ.filter fun j : ι ↦ j ≠ i₀)
      (p := fun j : ι ↦ j ≠ i₀) (fun _ ↦ by simp) a] at hsplit
    linarith
  rw [TauCeti.Probability.variance_eval_dirichletMeasure hc_pos i₀, ← Finset.mul_sum,
    ← mul_sub, htot]
  field_simp [hc.ne', hsum_pos.ne', hden]

/-- As the scale `c → +∞`, the marginal variance under `dirichletMeasure (fun j ↦ c * a j)`
vanishes (`sec:properties`). -/
theorem tendsto_variance_eval_dirichletMeasure_const_mul_atTop {ι : Type*} [Fintype ι]
    {a : ι → ℝ} (ha : ∀ i, 0 < a i) (i₀ : ι) :
    Tendsto (fun c : ℝ ↦
        variance (fun p : EuclideanSpace ℝ ι ↦ p i₀) (dirichletMeasure (fun j ↦ c * a j)))
      atTop (𝓝 0) := by
  classical
  have _ : Nonempty ι := ⟨i₀⟩
  have hsum_pos : 0 < ∑ j, a j := Finset.sum_pos (fun j _ ↦ ha j) Finset.univ_nonempty
  have hmul : Tendsto (fun c : ℝ ↦ c * ∑ j, a j) atTop atTop := by
    have h := (tendsto_id (α := ℝ)).const_mul_atTop hsum_pos
    simpa only [id_eq, mul_comm (∑ j, a j)] using h
  have hden : Tendsto (fun c : ℝ ↦ (∑ j, a j) ^ 2 * (c * ∑ j, a j + 1)) atTop atTop :=
    (hmul.atTop_add tendsto_const_nhds).const_mul_atTop (sq_pos_of_pos hsum_pos)
  have hlim : Tendsto (fun c : ℝ ↦
      (a i₀ * ∑ j with j ≠ i₀, a j) / ((∑ j, a j) ^ 2 * (c * ∑ j, a j + 1))) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hden
  refine hlim.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with c hc
  exact (variance_eval_dirichletMeasure_const_mul ha i₀ hc).symm

/-- **Concentration around the mean (`sec:properties`)**: for every `ε > 0`, the probability under
`dirichletMeasure (fun j ↦ c * a j)` that `|p i₀ - a i₀ / ∑ j, a j| ≥ ε` tends to `0` as
`c → +∞`. -/
theorem tendsto_prob_eval_dirichletMeasure_const_mul_atTop {ι : Type*} [Fintype ι]
    {a : ι → ℝ} (ha : ∀ i, 0 < a i) (i₀ : ι) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun c : ℝ ↦
        (dirichletMeasure (fun j ↦ c * a j)).real
          {p : EuclideanSpace ℝ ι | ε ≤ |p i₀ - a i₀ / ∑ j, a j|})
      atTop (𝓝 0) := by
  have _ : Nonempty ι := ⟨i₀⟩
  have hvar0 : Tendsto (fun c : ℝ ↦
      variance (fun p : EuclideanSpace ℝ ι ↦ p i₀) (dirichletMeasure (fun j ↦ c * a j)) /
        ε ^ 2) atTop (𝓝 0) := by
    simpa only [zero_div] using
      (tendsto_variance_eval_dirichletMeasure_const_mul_atTop ha i₀).div_const (ε ^ 2)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hvar0
    (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with c hc
  have hca : ∀ i, 0 < c * a i := fun i ↦ mul_pos hc (ha i)
  let μ := dirichletMeasure (fun j ↦ c * a j)
  have _ : IsProbabilityMeasure μ := isProbabilityMeasure_dirichletMeasure hca
  have hbdd : ∀ᵐ p ∂μ, p i₀ ∈ Icc (0 : ℝ) 1 := by
    filter_upwards [ae_pos_dirichletMeasure (a := fun j ↦ c * a j),
      ae_sum_eq_one_dirichletMeasure (a := fun j ↦ c * a j)] with p hpos hsum
    refine ⟨(hpos i₀).le, ?_⟩
    calc p i₀ ≤ ∑ j, p j := Finset.single_le_sum (fun j _ ↦ (hpos j).le) (Finset.mem_univ i₀)
      _ = 1 := hsum
  have heval_meas : Measurable (fun p : EuclideanSpace ℝ ι ↦ p i₀) :=
    (PiLp.continuous_apply 2 (fun _ : ι ↦ ℝ) i₀).measurable
  have hmem : MemLp (fun p : EuclideanSpace ℝ ι ↦ p i₀) 2 μ :=
    memLp_of_bounded hbdd heval_meas.aestronglyMeasurable 2
  have hmean : μ[fun p : EuclideanSpace ℝ ι ↦ p i₀] = a i₀ / ∑ j, a j := by
    rw [integral_eval_dirichletMeasure hca i₀, ← Finset.mul_sum,
      mul_div_mul_left _ _ hc.ne']
  have hcheb := meas_ge_le_variance_div_sq hmem hε
  rw [hmean] at hcheb
  rw [measureReal_def]
  have hto : (μ {p : EuclideanSpace ℝ ι | ε ≤ |p i₀ - a i₀ / ∑ j, a j|}).toReal ≤
      (ENNReal.ofReal (variance (fun p : EuclideanSpace ℝ ι ↦ p i₀) μ / ε ^ 2)).toReal :=
    ENNReal.toReal_mono ENNReal.ofReal_ne_top hcheb
  rwa [ENNReal.toReal_ofReal (div_nonneg (variance_nonneg _ _) (sq_nonneg ε))] at hto

/-- **Scaling invariance of the mean (`sec:properties`)**: multiplying all concentration
parameters by a common `c > 0` leaves the Dirichlet marginal means unchanged. -/
theorem integral_eval_dirichletMeasure_const_mul {ι : Type*} [Fintype ι] {a : ι → ℝ}
    (ha : ∀ i, 0 < a i) (i₀ : ι) {c : ℝ} (hc : 0 < c) :
    ∫ p : EuclideanSpace ℝ ι, p i₀ ∂dirichletMeasure (fun j ↦ c * a j) =
      ∫ p : EuclideanSpace ℝ ι, p i₀ ∂dirichletMeasure a := by
  rw [integral_eval_dirichletMeasure (fun i ↦ mul_pos hc (ha i)) i₀,
    integral_eval_dirichletMeasure ha i₀, ← Finset.mul_sum, mul_div_mul_left _ _ hc.ne']

/-- **Ferguson finite-partition aggregation consistency (`sec:properties`)**: merging coordinates
along a surjection `f : ι → κ` sums the corresponding Dirichlet concentration parameters. -/
theorem dirichletMeasure_aggregation_consistent {ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq κ] {f : ι → κ} (hf : Function.Surjective f) {a : ι → ℝ} (ha : ∀ i, 0 < a i) :
    (dirichletMeasure a).map (euclideanFiberSum f) =
      dirichletMeasure fun j ↦ ∑ i with f i = j, a i :=
  map_euclideanFiberSum_dirichletMeasure hf ha

/-- **Ferguson finite-partition consistency on a measurable space (`sec:properties`)**: given a
finite base measure `α` on `𝒳`, a finite measurable pairwise-disjoint partition `A : ι → Set 𝒳`
with positive cell weights `α.real (A i)`, and a coarsening surjection `f : ι → κ`, aggregating
the Dirichlet proportions along `f` gives the Dirichlet law for the merged cells
`⋃ i with f i = j, A i`. -/
theorem dirichletMeasure_partition_consistent {𝒳 ι κ : Type*} [MeasurableSpace 𝒳]
    [Fintype ι] [Fintype κ] [DecidableEq κ] (α : Measure 𝒳) [IsFiniteMeasure α]
    {A : ι → Set 𝒳} (hA_meas : ∀ i, MeasurableSet (A i))
    (hA_disj : Pairwise fun i j ↦ Disjoint (A i) (A j)) (hA_pos : ∀ i, 0 < α.real (A i))
    {f : ι → κ} (hf : Function.Surjective f) :
    (dirichletMeasure fun i ↦ α.real (A i)).map (euclideanFiberSum f) =
      dirichletMeasure fun j ↦
        α.real (⋃ i ∈ Finset.univ.filter (fun i ↦ f i = j), A i) := by
  rw [dirichletMeasure_aggregation_consistent hf hA_pos]
  congr 1
  ext j
  refine (measureReal_biUnion_finset (s := Finset.univ.filter fun i ↦ f i = j)
    (fun x _ y _ hxy ↦ hA_disj hxy) (fun i _ ↦ hA_meas i)
    (fun i _ ↦ measure_ne_top α (A i))).symm

end DirichletProperties

end Papers.arxiv_2106_06779

end

module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Ross Maller, Sidney Resnick, Soudabeh Shemehsavar, "Exact and Asymptotic Tests for Sufficient
Followup in Censored Survival Data", arXiv:2109.02817, https://arxiv.org/abs/2109.02817. Original
paper copyright (c) 2021 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See README.md. -/

public import Mathlib.Probability.Distributions.Gaussian.Real
public import Papers.arxiv_2109_02817.Setup

import TauCeti.Probability.Distributions.Gaussian.Cdf
import TauCeti.Probability.Distributions.Truncation

/-!
# Power of the `Q_n` Test and SEER Glioma Data Calculations

This module formalizes Section 6 (`\label{Qpower}`, asymptotic power approximation for the $Q_n$
test) and Section 8 (`\label{DA}`, SEER glioma data p-value calculations) of Ross Maller, Sidney
Resnick, and Soudabeh Shemehsavar, *Exact and Asymptotic Tests for Sufficient Followup in Censored
Survival Data* (`arXiv:2109.02817`).

## Main declarations

- `Papers.arxiv_2109_02817.critQuantile95`: null 95th percentile
  $K_{0.95} = \log(1/20) / \log(3/4) - 1$, with $(3/4)^{K_{0.95}+1} = 1/20$, integer rejection
  equivalence `critQuantile95_lt_nat_iff`, and explicit bounds $9.40 < K_{0.95} < 9.42$.
- `Papers.arxiv_2109_02817.nuATrue`, `nuBTrue`, `nuAPaper`, `nuBPaper`: true limiting
  binomial parameters $\nu^A = p \int_{(0, \tau_F]} \overline{G}\,\mathrm{d}F$ and
  $\nu^B = p \int_{(2\tau_F - \tau_G, \tau_F]} \overline{G}\,\mathrm{d}F$, alongside the paper's
  written expressions dividing by $1 - p \overline{G}(\tau_F)$; plus continuity at
  $\tau_G = 2\tau_F$, monotonicity in $\tau_G$, `(0, 1)` bounds, and comparison lemmas.
- `Papers.arxiv_2109_02817.approxPower`: normal power approximation $P(\tau_G; \nu)$,
  with $P = 1/2$ at $n\nu = K_{0.95}$, monotonicity on $(0, 1)$ for $n \ge 19$, and
  $P(\tau_G; \nu) \to 1$ as $n \to \infty$.
- `Papers.arxiv_2109_02817.truncExpMeasure`: truncated exponential survival
  distribution on $(0, b]$, proving `IsNonnegContinuousProb`, right endpoint `b`, and the
  unit-exponential tail bound `(expMeasure 1).real (Set.Ioi 5) < 0.01`.
- `Papers.arxiv_2109_02817.geomOneQuarterTail`: geometric(1/4) tail probability
  $(3/4)^k = \sum_{j=0}^\infty \frac{1}{4}(3/4)^{k+j}$ and SEER glioma calculations for Type 9380
  ($nQ_n = 3$, $\Delta_n = 367$, p-value $\approx 0.42$) and Other glioma types ($nQ_n = 13$,
  p-value $\approx 0.02$).

## Source correspondence

- Eq. (6.1): `critQuantile95`, `three_quarters_rpow_critQuantile95_add_one`,
  `critQuantile95_lt_nat_iff`, `critQuantile95_bounds`.
- Eqs. (6.2)–(6.3): `nuATrue`, `nuBTrue`, `nuAPaper`, `nuBPaper`, `approxPower`,
  `approxPower_eq_half`, `monotoneOn_approxPower`, `tendsto_approxPower_atTop`,
  `nuBTrue_eq_nuATrue`, `monotoneOn_nuBTrue`, `nuATrue_pos`, `nuATrue_lt_one`, `nuBTrue_mem_Ioo`.
- Section 6 (l. 2169): `truncExpMeasure`, `isNonnegContinuousProb_truncExpMeasure`,
  `rightEndpoint_truncExpMeasure`, `expMeasure_one_real_Ioi_five_lt`.
- Section 8 (ll. 2696–2718): `geomOneQuarterTail`, `geomOneQuarterTail_eq_tsum`,
  `glioma9380_delta_eq`, `geomOneQuarterTail_three_eq`, `geomOneQuarterTail_three_bounds`,
  `geomOneQuarterTail_three_gt_point05`, `geomOneQuarterTail_thirteen_bounds`,
  `geomOneQuarterTail_thirteen_lt_point05`, `critQuantile95_lt_thirteen`.
-/

@[expose] public section

noncomputable section

open Filter Function MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal NNReal

namespace Papers.arxiv_2109_02817

/-! ### 1. Null 95th Percentile `K_{0.95}` (`\label{qan}`) -/

section CritQuantile

/-- Asymptotic 95th quantile $K_{0.95} = \log(1/20) / \log(3/4) - 1$ of $n Q_n$ under the
$\mathrm{Geometric}(1/4)$ null limit (`\label{qan}`). -/
def critQuantile95 : ℝ := Real.log (1 / 20) / Real.log (3 / 4) - 1

/-- Definitional unfolding of `critQuantile95`. -/
theorem critQuantile95_def :
    critQuantile95 = Real.log (1 / 20) / Real.log (3 / 4) - 1 := rfl

private lemma log_three_quarters_neg : Real.log (3 / 4) < 0 :=
  Real.log_neg (by norm_num) (by norm_num)

private lemma log_three_quarters_ne_zero : Real.log (3 / 4) ≠ 0 :=
  log_three_quarters_neg.ne

/-- Exact exponential characterization $(3/4)^{K_{0.95} + 1} = 1/20$. -/
theorem three_quarters_rpow_critQuantile95_add_one :
    (3 / 4 : ℝ) ^ (critQuantile95 + 1) = 1 / 20 := by
  rw [critQuantile95_def, sub_add_cancel, Real.rpow_def_of_pos (by norm_num)]
  rw [mul_div_cancel₀ _ log_three_quarters_ne_zero, Real.exp_log (by norm_num)]

/-- An integer $k$ exceeds $K_{0.95}$ if and only if $(3/4)^{k + 1} < 1/20$. -/
theorem critQuantile95_lt_nat_iff (k : ℕ) :
    critQuantile95 < (k : ℝ) ↔ (3 / 4 : ℝ) ^ (k + 1) < 1 / 20 := by
  have h1 : (3 / 4 : ℝ) ^ (k + 1) = (3 / 4 : ℝ) ^ ((k : ℝ) + 1) := by
    rw [← Nat.cast_add_one, Real.rpow_natCast]
  rw [h1, ← three_quarters_rpow_critQuantile95_add_one]
  rw [Real.rpow_lt_rpow_left_iff_of_base_lt_one (by norm_num) (by norm_num)]
  exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

/-- An integer $k$ exceeds $K_{0.95} + 1$ if and only if $(3/4)^k < 1/20$. -/
theorem critQuantile95_add_one_lt_nat_iff (k : ℕ) :
    critQuantile95 + 1 < (k : ℝ) ↔ (3 / 4 : ℝ) ^ k < 1 / 20 := by
  rw [← Real.rpow_natCast (3 / 4 : ℝ) k, ← three_quarters_rpow_critQuantile95_add_one,
    Real.rpow_lt_rpow_left_iff_of_base_lt_one (by norm_num) (by norm_num)]

/-- Rigorous enclosure $9.40 < K_{0.95} < 9.42$ via $3^{52} \cdot 20^5 > 4^{52}$ and
$3^{125} \cdot 20^{12} < 4^{125}$. -/
theorem critQuantile95_bounds :
    (9.40 : ℝ) < critQuantile95 ∧ critQuantile95 < 9.42 := by
  have hlog34 : Real.log (3 / 4) < 0 := log_three_quarters_neg
  have hpow_lo : (1 / 20 : ℝ) ^ 5 < (3 / 4 : ℝ) ^ 52 := by
    have hnat : (4 : ℝ) ^ 52 < 3 ^ 52 * 20 ^ 5 := by norm_num
    rw [div_pow, one_pow, div_pow, div_lt_div_iff₀ (by positivity) (by positivity)]
    linarith
  have hpow_hi : (3 / 4 : ℝ) ^ 125 < (1 / 20 : ℝ) ^ 12 := by
    have hnat : (3 : ℝ) ^ 125 * 20 ^ 12 < 4 ^ 125 := by norm_num
    rw [div_pow, div_pow, one_pow, div_lt_div_iff₀ (by positivity) (by positivity)]
    linarith
  have hlog_lo : 5 * Real.log (1 / 20) < 52 * Real.log (3 / 4) := by
    have h := Real.log_lt_log (by positivity) hpow_lo
    rwa [Real.log_pow, Real.log_pow] at h
  have hlog_hi : 125 * Real.log (3 / 4) < 12 * Real.log (1 / 20) := by
    have h := Real.log_lt_log (by positivity) hpow_hi
    rwa [Real.log_pow, Real.log_pow] at h
  have hneg : 0 < -Real.log (3 / 4) := neg_pos.mpr hlog34
  have hdiv_eq :
      Real.log (1 / 20) / Real.log (3 / 4) = (-Real.log (1 / 20)) / (-Real.log (3 / 4)) :=
    (neg_div_neg_eq _ _).symm
  have hquo_lo : (52 : ℝ) / 5 < Real.log (1 / 20) / Real.log (3 / 4) := by
    rw [hdiv_eq, lt_div_iff₀ hneg]
    linarith
  have hquo_hi : Real.log (1 / 20) / Real.log (3 / 4) < (125 : ℝ) / 12 := by
    rw [hdiv_eq, div_lt_iff₀ hneg]
    linarith
  rw [critQuantile95_def]
  constructor <;> linarith

/-- Positivity of $K_{0.95}$. -/
theorem critQuantile95_pos : 0 < critQuantile95 := by
  linarith [critQuantile95_bounds.1]

end CritQuantile

/-! ### 2. Limiting Parameters `nuATrue`, `nuBTrue`, `nuAPaper`, `nuBPaper` (`\label{q05}`) -/

section NuParameters

/-- True limiting binomial parameter $\nu^A = p \int_{(0, \tau_F]} \overline{G}(y)\,\mathrm{d}F(y)$
for Theorem 5.1 Case 3 ($2\tau_F < \tau_G < \infty$) and Section 6. -/
def nuATrue (μF μG : Measure ℝ) (p τF : ℝ) : ℝ :=
  p * ∫ y in Set.Ioc 0 τF, survivalFun μG y ∂μF

/-- True limiting binomial parameter
$\nu^B = p \int_{(2\tau_F - \tau_G, \tau_F]} \overline{G}(y)\,\mathrm{d}F(y)$ for Theorem 5.1 Case 2
($\tau_F < \tau_G < 2\tau_F$) and Section 6. -/
def nuBTrue (μF μG : Measure ℝ) (p τF τG : ℝ) : ℝ :=
  p * ∫ y in Set.Ioc (2 * τF - τG) τF, survivalFun μG y ∂μF

/-- Paper's written expression for $\nu^A$, dividing by $1 - p \overline{G}(\tau_F)$
(cf. Formalization Notes in `README.md`). -/
def nuAPaper (μF μG : Measure ℝ) (p τF : ℝ) : ℝ :=
  (p * ∫ y in Set.Ioc 0 τF, survivalFun μG y ∂μF) / (1 - p * survivalFun μG τF)

/-- Paper's written expression for $\nu^B$, dividing by $1 - p \overline{G}(\tau_F)$
(cf. Formalization Notes in `README.md`). -/
def nuBPaper (μF μG : Measure ℝ) (p τF τG : ℝ) : ℝ :=
  (p * ∫ y in Set.Ioc (2 * τF - τG) τF, survivalFun μG y ∂μF) / (1 - p * survivalFun μG τF)

/-- Definitional unfolding of `nuATrue`. -/
theorem nuATrue_def (μF μG : Measure ℝ) (p τF : ℝ) :
    nuATrue μF μG p τF = p * ∫ y in Set.Ioc 0 τF, survivalFun μG y ∂μF := rfl

/-- Definitional unfolding of `nuBTrue`. -/
theorem nuBTrue_def (μF μG : Measure ℝ) (p τF τG : ℝ) :
    nuBTrue μF μG p τF τG = p * ∫ y in Set.Ioc (2 * τF - τG) τF, survivalFun μG y ∂μF := rfl

/-- Definitional unfolding of `nuAPaper`. -/
theorem nuAPaper_def (μF μG : Measure ℝ) (p τF : ℝ) :
    nuAPaper μF μG p τF =
      (p * ∫ y in Set.Ioc 0 τF, survivalFun μG y ∂μF) / (1 - p * survivalFun μG τF) := rfl

/-- Definitional unfolding of `nuBPaper`. -/
theorem nuBPaper_def (μF μG : Measure ℝ) (p τF τG : ℝ) :
    nuBPaper μF μG p τF τG =
      (p * ∫ y in Set.Ioc (2 * τF - τG) τF, survivalFun μG y ∂μF) /
        (1 - p * survivalFun μG τF) := rfl

/-- `nuATrue` equals `uncensoredIncrement μF μG p 0 τF` from `Setup.lean`. -/
theorem nuATrue_eq_uncensoredIncrement (μF μG : Measure ℝ) (p τF : ℝ) :
    nuATrue μF μG p τF = uncensoredIncrement μF μG p 0 τF := by
  rw [nuATrue_def, uncensoredIncrement_def]

/-- `nuBTrue` equals `uncensoredIncrement μF μG p (2 * τF - τG) τF` from `Setup.lean`. -/
theorem nuBTrue_eq_uncensoredIncrement (μF μG : Measure ℝ) (p τF τG : ℝ) :
    nuBTrue μF μG p τF τG = uncensoredIncrement μF μG p (2 * τF - τG) τF := by
  rw [nuBTrue_def, uncensoredIncrement_def]

/-- Relationship between `nuAPaper` and `nuATrue`. -/
theorem nuAPaper_eq_nuATrue_div (μF μG : Measure ℝ) (p τF : ℝ) :
    nuAPaper μF μG p τF = nuATrue μF μG p τF / (1 - p * survivalFun μG τF) := by
  rw [nuAPaper_def, nuATrue_def]

/-- Relationship between `nuBPaper` and `nuBTrue`. -/
theorem nuBPaper_eq_nuBTrue_div (μF μG : Measure ℝ) (p τF τG : ℝ) :
    nuBPaper μF μG p τF τG = nuBTrue μF μG p τF τG / (1 - p * survivalFun μG τF) := by
  rw [nuBPaper_def, nuBTrue_def]

private lemma integrable_survivalFun (μF μG : Measure ℝ) [IsFiniteMeasure μF] :
    Integrable (survivalFun μG) μF :=
  Integrable.of_bound (measurable_survivalFun μG).aestronglyMeasurable 1
    (ae_of_all _ fun y ↦ by
      rw [Real.norm_of_nonneg (survivalFun_nonneg μG y)]
      exact survivalFun_le_one μG y)

private lemma integrable_improperSurvival (μF μG : Measure ℝ) [IsFiniteMeasure μG] {p : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    Integrable (improperSurvival μF p) μG :=
  Integrable.of_bound (measurable_const.sub (measurable_const.mul
    (monotone_cdf μF).measurable)).aestronglyMeasurable 1
    (ae_of_all _ fun z ↦ by
      rw [Real.norm_of_nonneg (improperSurvival_nonneg hp1 z)]
      exact improperSurvival_le_one hp0 z)

/-- Continuity at the boundary $\tau_G = 2\tau_F$: `nuBTrue` coincides with `nuATrue`. -/
theorem nuBTrue_eq_nuATrue (μF μG : Measure ℝ) (p τF : ℝ) :
    nuBTrue μF μG p τF (2 * τF) = nuATrue μF μG p τF := by
  rw [nuBTrue_def, nuATrue_def, sub_self]

/-- For $\tau_G \ge 2\tau_F$, `nuBTrue` stays constant at `nuATrue` under
`IsNonnegContinuousProb μF`. -/
theorem nuBTrue_eq_nuATrue_of_two_mul_le (μF μG : Measure ℝ) [IsNonnegContinuousProb μF]
    (p : ℝ) {τF τG : ℝ} (hτ : 2 * τF ≤ τG) :
    nuBTrue μF μG p τF τG = nuATrue μF μG p τF := by
  have ha : 2 * τF - τG ≤ 0 := sub_nonpos.mpr hτ
  have hdiff : Set.Ioc (2 * τF - τG) τF \ Set.Ioc 0 τF ⊆ Set.Iic 0 := by
    intro y hy
    simp only [Set.mem_sdiff, Set.mem_Ioc, not_and] at hy
    by_contra hy0
    exact hy.2 (not_le.mp hy0) hy.1.2
  have hsub : Set.Ioc 0 τF ⊆ Set.Ioc (2 * τF - τG) τF :=
    Set.Ioc_subset_Ioc_left ha
  have hnull : μF (Set.Ioc (2 * τF - τG) τF \ Set.Ioc 0 τF) = 0 :=
    measure_mono_null hdiff (measure_Iic_zero μF)
  have hae : (Set.Ioc (2 * τF - τG) τF : Set ℝ) =ᵐ[μF] Set.Ioc 0 τF :=
    ae_eq_set.mpr ⟨hnull, by rw [Set.sdiff_eq_empty.mpr hsub, measure_empty]⟩
  rw [nuBTrue_def, nuATrue_def, setIntegral_congr_set hae]

/-- `nuBTrue` never exceeds `nuATrue` when $p \ge 0$ and $\mu_F$ is supported on $(0, \infty)$. -/
theorem nuBTrue_le_nuATrue (μF μG : Measure ℝ) [IsNonnegContinuousProb μF] {p : ℝ}
    (hp : 0 ≤ p) (τF τG : ℝ) :
    nuBTrue μF μG p τF τG ≤ nuATrue μF μG p τF := by
  rcases le_or_gt (2 * τF) τG with hτ | hτ
  · exact (nuBTrue_eq_nuATrue_of_two_mul_le μF μG p hτ).le
  · have ha : 0 ≤ 2 * τF - τG := sub_nonneg.mpr hτ.le
    rw [nuBTrue_def, nuATrue_def]
    refine mul_le_mul_of_nonneg_left ?_ hp
    exact setIntegral_mono_set (integrable_survivalFun μF μG).integrableOn
      (Eventually.of_forall fun y ↦ survivalFun_nonneg μG y)
      (Eventually.of_forall (Set.Ioc_subset_Ioc_left ha))

/-- Global monotonicity of $\tau_G \mapsto \nu^B(\tau_G)$ on `ℝ`. -/
theorem monotone_nuBTrue (μF μG : Measure ℝ) [IsFiniteMeasure μF] {p : ℝ} (hp : 0 ≤ p)
    (τF : ℝ) : Monotone (nuBTrue μF μG p τF) := by
  intro τ₁ τ₂ hτ
  rw [nuBTrue_def, nuBTrue_def]
  refine mul_le_mul_of_nonneg_left ?_ hp
  exact setIntegral_mono_set (integrable_survivalFun μF μG).integrableOn
    (Eventually.of_forall fun y ↦ survivalFun_nonneg μG y)
    (Eventually.of_forall (Set.Ioc_subset_Ioc_left (by linarith)))

/-- Restricted monotonicity of $\tau_G \mapsto \nu^B(\tau_G)$ on any set `s : Set ℝ` (e.g.,
`Set.Ioc τF (2 * τF)`). -/
theorem monotoneOn_nuBTrue (μF μG : Measure ℝ) [IsFiniteMeasure μF] {p : ℝ} (hp : 0 ≤ p)
    (τF : ℝ) (s : Set ℝ) : MonotoneOn (nuBTrue μF μG p τF) s :=
  (monotone_nuBTrue μF μG hp τF).monotoneOn s

/-- Nonnegativity of `nuATrue` for $p \ge 0$. -/
theorem nuATrue_nonneg (μF μG : Measure ℝ) {p : ℝ} (hp : 0 ≤ p) (τF : ℝ) :
    0 ≤ nuATrue μF μG p τF := by
  rw [nuATrue_def]
  exact mul_nonneg hp (setIntegral_nonneg measurableSet_Ioc fun y _ ↦ survivalFun_nonneg μG y)

/-- Nonnegativity of `nuBTrue` for $p \ge 0$. -/
theorem nuBTrue_nonneg (μF μG : Measure ℝ) {p : ℝ} (hp : 0 ≤ p) (τF τG : ℝ) :
    0 ≤ nuBTrue μF μG p τF τG := by
  rw [nuBTrue_def]
  exact mul_nonneg hp (setIntegral_nonneg measurableSet_Ioc fun y _ ↦ survivalFun_nonneg μG y)

private lemma tauF_pos_of_rightEndpoint {μF : Measure ℝ} [IsNonnegContinuousProb μF] {τF : ℝ}
    (hF : rightEndpoint μF = (τF : EReal)) : 0 < τF := by
  have hpos := zero_lt_rightEndpoint μF
  change ((0 : ℝ) : EReal) < rightEndpoint μF at hpos
  rw [hF, EReal.coe_lt_coe_iff] at hpos
  exact hpos

private lemma survivalFun_pos_of_lt_rightEndpoint {μG : Measure ℝ} {τF : ℝ}
    (hG : (τF : EReal) < rightEndpoint μG) : 0 < survivalFun μG τF :=
  survivalFun_pos_iff_cdf_lt_one.mpr ((coe_lt_rightEndpoint_iff μG).mp hG)

/-- Strict positivity of `nuATrue` when $p > 0$, $\tau_F$ is the right endpoint of $F$, and
$\tau_F < \tau_G$ (equivalently $\overline{G}(\tau_F) > 0$). -/
theorem nuATrue_pos (μF μG : Measure ℝ) [IsNonnegContinuousProb μF] {p τF : ℝ} (hp : 0 < p)
    (hF : rightEndpoint μF = (τF : EReal)) (hG : (τF : EReal) < rightEndpoint μG) :
    0 < nuATrue μF μG p τF := by
  have hτF : 0 < τF := tauF_pos_of_rightEndpoint hF
  have hcdfF : cdf μF τF = 1 := (rightEndpoint_le_coe_iff μF).mp hF.le
  have hGpos : 0 < survivalFun μG τF := survivalFun_pos_of_lt_rightEndpoint hG
  have hmass : μF.real (Set.Ioc 0 τF) = 1 := by
    rw [μF.measureReal_Ioc_eq_cdf_sub hτF.le, hcdfF, cdf_zero_eq μF, sub_zero]
  have hint_le : survivalFun μG τF ≤ ∫ y in Set.Ioc 0 τF, survivalFun μG y ∂μF := by
    calc survivalFun μG τF
        = survivalFun μG τF * μF.real (Set.Ioc 0 τF) := by rw [hmass, mul_one]
      _ = ∫ _ in Set.Ioc 0 τF, survivalFun μG τF ∂μF := by
          rw [setIntegral_const, smul_eq_mul, mul_comm]
      _ ≤ ∫ y in Set.Ioc 0 τF, survivalFun μG y ∂μF :=
          setIntegral_mono_on (integrableOn_const (hs := measure_ne_top μF _))
            (integrable_survivalFun μF μG).integrableOn measurableSet_Ioc
            fun y hy ↦ antitone_survivalFun μG hy.2
  rw [nuATrue_def]
  exact mul_pos hp (hGpos.trans_le hint_le)

/-- Strict upper bound `nuATrue < 1` under $0 \le p \le 1$, `IsNonnegContinuousProb μF, μG`,
`rightEndpoint μF = τ_F`, and `0 < cdf μG τF` (the hypothesis `0 < cdf μG τF` is needed at
$p = 1$, since otherwise $\overline{G} \equiv 1$ on $[0, \tau_F]$ makes `nuATrue = 1`). -/
theorem nuATrue_lt_one (μF μG : Measure ℝ) [IsNonnegContinuousProb μF] [IsNonnegContinuousProb μG]
    {p τF : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hF : rightEndpoint μF = (τF : EReal))
    (hG0 : 0 < cdf μG τF) :
    nuATrue μF μG p τF < 1 := by
  have hτF : 0 < τF := tauF_pos_of_rightEndpoint hF
  have hobs := obsCdf_eq_uncensored_add_censored μF μG hp0 hp1 hτF.le
  rw [← nuATrue_eq_uncensoredIncrement] at hobs
  have hcens_pos : 0 < censoredIncrement μF μG p 0 τF := by
    rw [censoredIncrement_def]
    have hint : Integrable (improperSurvival μF p) (μG.restrict (Set.Ioc 0 τF)) :=
      (integrable_improperSurvival μF μG hp0 hp1).integrableOn
    rw [integral_pos_iff_support_of_nonneg (improperSurvival_nonneg hp1) hint]
    have hsub : Set.Ioo 0 τF ⊆
        Set.Ioc 0 τF ∩ Function.support (improperSurvival μF p) := by
      intro z hz
      refine ⟨Set.Ioo_subset_Ioc_self hz, ?_⟩
      rw [Function.mem_support, ne_eq]
      have hcz : cdf μF z < 1 :=
        (coe_lt_rightEndpoint_iff μF).mp (hF ▸ EReal.coe_lt_coe_iff.mpr hz.2)
      refine ne_of_gt ?_
      rw [improperSurvival_def, improperCdf_def, sub_pos]
      rcases eq_or_lt_of_le (cdf_nonneg μF z) with hc0 | hcpos
      · rw [← hc0, mul_zero]; exact zero_lt_one
      · exact lt_of_le_of_lt (mul_le_of_le_one_left hcpos.le hp1) hcz
    have hIoo_pos : 0 < μG (Set.Ioo 0 τF) := by
      have hunion : Set.Ioo 0 τF ∪ {τF} = Set.Ioc 0 τF := Set.Ioo_union_right hτF
      have hmeas : μG (Set.Ioo 0 τF) = μG (Set.Ioc 0 τF) := by
        rw [← hunion, measure_union
          (Set.disjoint_singleton_right.mpr fun h ↦ (lt_irrefl τF) (Set.mem_Ioo.mp h).2)
          (measurableSet_singleton τF), measure_singleton, add_zero]
      rw [hmeas]
      refine (ENNReal.toReal_pos_iff.mp ?_).1
      rw [← measureReal_def, μG.measureReal_Ioc_eq_cdf_sub hτF.le, cdf_zero_eq μG, sub_zero]
      exact hG0
    rw [Measure.restrict_apply' measurableSet_Ioc, Set.inter_comm]
    exact hIoo_pos.trans_le (measure_mono hsub)
  have hle : obsCdf μF μG p τF ≤ 1 := obsCdf_le_one μF μG hp1 τF
  linarith

/-- Under $0 \le p < 1$, `nuATrue < 1` holds even without `0 < cdf μG τF`. -/
theorem nuATrue_lt_one_of_lt_one (μF μG : Measure ℝ) [IsProbabilityMeasure μF] {p : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p < 1) (τF : ℝ) :
    nuATrue μF μG p τF < 1 := by
  have hint : ∫ y in Set.Ioc 0 τF, survivalFun μG y ∂μF ≤ 1 := by
    calc ∫ y in Set.Ioc 0 τF, survivalFun μG y ∂μF
        ≤ ∫ _ in Set.Ioc 0 τF, (1 : ℝ) ∂μF :=
          setIntegral_mono_on (integrable_survivalFun μF μG).integrableOn
            (integrableOn_const (hs := measure_ne_top μF _)) measurableSet_Ioc
            fun y _ ↦ survivalFun_le_one μG y
      _ = μF.real (Set.Ioc 0 τF) := by rw [setIntegral_const, smul_eq_mul, mul_one]
      _ ≤ μF.real Set.univ := measureReal_mono (Set.subset_univ _)
      _ = 1 := probReal_univ
  rw [nuATrue_def]
  exact lt_of_le_of_lt (mul_le_of_le_one_right hp0 hint) hp1

/-- Strict `(0, 1)` membership of `nuBTrue` in Case 2 ($\tau_F < \tau_G$). -/
theorem nuBTrue_mem_Ioo (μF μG : Measure ℝ) [IsNonnegContinuousProb μF] [IsNonnegContinuousProb μG]
    {p τF τG : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1) (hF : rightEndpoint μF = (τF : EReal))
    (hτ : τF < τG) (hG : (τF : EReal) < rightEndpoint μG) (hG0 : 0 < cdf μG τF) :
    nuBTrue μF μG p τF τG ∈ Set.Ioo (0 : ℝ) 1 := by
  have hcdfF : cdf μF τF = 1 := (rightEndpoint_le_coe_iff μF).mp hF.le
  have hlt : 2 * τF - τG < τF := by linarith
  have hcdf_a : cdf μF (2 * τF - τG) < 1 :=
    (coe_lt_rightEndpoint_iff μF).mp (hF ▸ EReal.coe_lt_coe_iff.mpr hlt)
  have hmass_pos : 0 < μF.real (Set.Ioc (2 * τF - τG) τF) := by
    rw [μF.measureReal_Ioc_eq_cdf_sub hlt.le, hcdfF]
    exact sub_pos.mpr hcdf_a
  have hGpos : 0 < survivalFun μG τF := survivalFun_pos_of_lt_rightEndpoint hG
  have hint_pos : 0 < ∫ y in Set.Ioc (2 * τF - τG) τF, survivalFun μG y ∂μF := by
    have hle : survivalFun μG τF * μF.real (Set.Ioc (2 * τF - τG) τF) ≤
        ∫ y in Set.Ioc (2 * τF - τG) τF, survivalFun μG y ∂μF := by
      calc survivalFun μG τF * μF.real (Set.Ioc (2 * τF - τG) τF)
          = ∫ _ in Set.Ioc (2 * τF - τG) τF, survivalFun μG τF ∂μF := by
            rw [setIntegral_const, smul_eq_mul, mul_comm]
        _ ≤ ∫ y in Set.Ioc (2 * τF - τG) τF, survivalFun μG y ∂μF :=
            setIntegral_mono_on (integrableOn_const (hs := measure_ne_top μF _))
              (integrable_survivalFun μF μG).integrableOn measurableSet_Ioc
              fun y hy ↦ antitone_survivalFun μG hy.2
    exact lt_of_lt_of_le (mul_pos hGpos hmass_pos) hle
  refine ⟨?_, ?_⟩
  · rw [nuBTrue_def]
    exact mul_pos hp0 hint_pos
  · exact (nuBTrue_le_nuATrue μF μG hp0.le τF τG).trans_lt
      (nuATrue_lt_one μF μG hp0.le hp1 hF hG0)

/-- Specialization of `nuBTrue_mem_Ioo` using `rightEndpoint μG = (τG : EReal)`. -/
theorem nuBTrue_mem_Ioo_of_rightEndpoint (μF μG : Measure ℝ)
    [IsNonnegContinuousProb μF] [IsNonnegContinuousProb μG] {p τF τG : ℝ}
    (hp0 : 0 < p) (hp1 : p ≤ 1) (hF : rightEndpoint μF = (τF : EReal))
    (hG : rightEndpoint μG = (τG : EReal)) (hτ : τF < τG) (hG0 : 0 < cdf μG τF) :
    nuBTrue μF μG p τF τG ∈ Set.Ioo (0 : ℝ) 1 :=
  nuBTrue_mem_Ioo μF μG hp0 hp1 hF hτ (hG ▸ EReal.coe_lt_coe_iff.mpr hτ) hG0

/-- Exact identification `rhoA μF μG p τF τG = nuATrue μF μG p τF` at the right endpoints, showing
how the $(1 - p_c^>(\tau_F, \tau_G))$ factor cancels $H(\tau_F)$ and normalizes the denominator
to `1`. -/
theorem rhoA_at_endpoints_eq_nuATrue (μF μG : Measure ℝ)
    [IsProbabilityMeasure μG] {p τF τG : ℝ}
    (hp0 : 0 < p) (hp1 : p ≤ 1) (hF : rightEndpoint μF = (τF : EReal))
    (hG : rightEndpoint μG = (τG : EReal)) (hτ : τF < τG) :
    rhoA μF μG p τF τG = nuATrue μF μG p τF := by
  have hcdfF : cdf μF τF = 1 := (rightEndpoint_le_coe_iff μF).mp hF.le
  have hcdfG : cdf μG τG = 1 := (rightEndpoint_le_coe_iff μG).mp hG.le
  have hcens : censoredIncrement μF μG p τF τG = (1 - p) * survivalFun μG τF := by
    rw [censoredIncrement_def]
    have hcongr : Set.EqOn (improperSurvival μF p) (fun _ ↦ 1 - p) (Set.Ioc τF τG) := by
      intro z hz
      have hfz : cdf μF z = 1 := le_antisymm (cdf_le_one μF z) (hcdfF ▸ monotone_cdf μF hz.1.le)
      rw [improperSurvival_def, improperCdf_def, hfz, mul_one]
    rw [setIntegral_congr_fun measurableSet_Ioc hcongr, setIntegral_const, smul_eq_mul,
      μG.measureReal_Ioc_eq_cdf_sub hτ.le, hcdfG, ← survivalFun_def, mul_comm]
  have hobs : obsCdf μF μG p τF = 1 - (1 - p) * survivalFun μG τF := by
    rw [obsCdf_def, obsSurvival_def, improperSurvival_def, improperCdf_def, hcdfF, mul_one]
  have hsum : censoredIncrement μF μG p τF τG + obsCdf μF μG p τF = 1 := by
    rw [hcens, hobs]; ring
  have hobs_pos : 0 < obsCdf μF μG p τF := by
    rw [hobs]
    have hle : (1 - p) * survivalFun μG τF ≤ 1 - p :=
      mul_le_of_le_one_right (sub_nonneg.mpr hp1) (survivalFun_le_one μG τF)
    linarith
  have hsub : 1 - censoredIncrement μF μG p τF τG = obsCdf μF μG p τF := by linarith
  rw [rhoA_def, pcGt_def, piA_def, hsum, div_one, nuATrue_def]
  field_simp [hobs_pos.ne']
  rw [hsub]
  ring

/-- Exact identification `rhoB μF μG p τF τG = nuBTrue μF μG p τF τG` at the right endpoints. -/
theorem rhoB_at_endpoints_eq_nuBTrue (μF μG : Measure ℝ)
    [IsProbabilityMeasure μG] {p τF τG : ℝ}
    (hp0 : 0 < p) (hp1 : p ≤ 1) (hF : rightEndpoint μF = (τF : EReal))
    (hG : rightEndpoint μG = (τG : EReal)) (hτ : τF < τG) :
    rhoB μF μG p τF τG = nuBTrue μF μG p τF τG := by
  have hcdfF : cdf μF τF = 1 := (rightEndpoint_le_coe_iff μF).mp hF.le
  have hcdfG : cdf μG τG = 1 := (rightEndpoint_le_coe_iff μG).mp hG.le
  have hcens : censoredIncrement μF μG p τF τG = (1 - p) * survivalFun μG τF := by
    rw [censoredIncrement_def]
    have hcongr : Set.EqOn (improperSurvival μF p) (fun _ ↦ 1 - p) (Set.Ioc τF τG) := by
      intro z hz
      have hfz : cdf μF z = 1 := le_antisymm (cdf_le_one μF z) (hcdfF ▸ monotone_cdf μF hz.1.le)
      rw [improperSurvival_def, improperCdf_def, hfz, mul_one]
    rw [setIntegral_congr_fun measurableSet_Ioc hcongr, setIntegral_const, smul_eq_mul,
      μG.measureReal_Ioc_eq_cdf_sub hτ.le, hcdfG, ← survivalFun_def, mul_comm]
  have hobs : obsCdf μF μG p τF = 1 - (1 - p) * survivalFun μG τF := by
    rw [obsCdf_def, obsSurvival_def, improperSurvival_def, improperCdf_def, hcdfF, mul_one]
  have hsum : censoredIncrement μF μG p τF τG + obsCdf μF μG p τF = 1 := by
    rw [hcens, hobs]; ring
  have hobs_pos : 0 < obsCdf μF μG p τF := by
    rw [hobs]
    have hle : (1 - p) * survivalFun μG τF ≤ 1 - p :=
      mul_le_of_le_one_right (sub_nonneg.mpr hp1) (survivalFun_le_one μG τF)
    linarith
  have hsub : 1 - censoredIncrement μF μG p τF τG = obsCdf μF μG p τF := by linarith
  rw [rhoB_def, pcGt_def, piB_def, hsum, div_one, nuBTrue_def]
  field_simp [hobs_pos.ne']
  rw [hsub]
  ring

/-- Whenever $0 < p \le 1$, $0 < \overline{G}(\tau_F)$, $p \overline{G}(\tau_F) < 1$, and the
integral is positive, `nuATrue` is strictly smaller than `nuAPaper`. -/
theorem nuATrue_lt_nuAPaper (μF μG : Measure ℝ) {p τF : ℝ}
    (hp0 : 0 < p) (hGpos : 0 < survivalFun μG τF) (hden : p * survivalFun μG τF < 1)
    (hnum : 0 < ∫ y in Set.Ioc 0 τF, survivalFun μG y ∂μF) :
    nuATrue μF μG p τF < nuAPaper μF μG p τF := by
  have hnu_pos : 0 < nuATrue μF μG p τF := by rw [nuATrue_def]; exact mul_pos hp0 hnum
  have hden_pos : 0 < 1 - p * survivalFun μG τF := sub_pos.mpr hden
  have hden_lt : 1 - p * survivalFun μG τF < 1 := by linarith [mul_pos hp0 hGpos]
  rw [nuAPaper_eq_nuATrue_div, lt_div_iff₀ hden_pos]
  nlinarith

/-- Discrepancy theorem: `nuATrue ≠ nuAPaper` whenever $0 < p < 1$, $\overline{G}(\tau_F) > 0$,
and the numerator is positive. -/
theorem nuATrue_ne_nuAPaper (μF μG : Measure ℝ) {p τF : ℝ}
    (hp0 : 0 < p) (hp1 : p < 1) (hGpos : 0 < survivalFun μG τF)
    (hnum : 0 < ∫ y in Set.Ioc 0 τF, survivalFun μG y ∂μF) :
    nuATrue μF μG p τF ≠ nuAPaper μF μG p τF := by
  have hden : p * survivalFun μG τF < 1 :=
    lt_of_le_of_lt (mul_le_of_le_one_right hp0.le (survivalFun_le_one μG τF)) hp1
  exact (nuATrue_lt_nuAPaper μF μG hp0 hGpos hden hnum).ne

/-- Whenever $0 < p < 1$, $\overline{G}(\tau_F) > 0$, and the Case 2 integral is positive,
`nuBTrue < nuBPaper`. -/
theorem nuBTrue_lt_nuBPaper (μF μG : Measure ℝ) {p τF τG : ℝ}
    (hp0 : 0 < p) (hp1 : p < 1) (hGpos : 0 < survivalFun μG τF)
    (hnum : 0 < ∫ y in Set.Ioc (2 * τF - τG) τF, survivalFun μG y ∂μF) :
    nuBTrue μF μG p τF τG < nuBPaper μF μG p τF τG := by
  have hnu_pos : 0 < nuBTrue μF μG p τF τG := by rw [nuBTrue_def]; exact mul_pos hp0 hnum
  have hden : p * survivalFun μG τF < 1 :=
    lt_of_le_of_lt (mul_le_of_le_one_right hp0.le (survivalFun_le_one μG τF)) hp1
  have hden_pos : 0 < 1 - p * survivalFun μG τF := sub_pos.mpr hden
  have hden_lt : 1 - p * survivalFun μG τF < 1 := by linarith [mul_pos hp0 hGpos]
  rw [nuBPaper_eq_nuBTrue_div, lt_div_iff₀ hden_pos]
  nlinarith

/-- Discrepancy theorem: `nuBTrue ≠ nuBPaper` under the hypotheses of `nuBTrue_lt_nuBPaper`. -/
theorem nuBTrue_ne_nuBPaper (μF μG : Measure ℝ) {p τF τG : ℝ}
    (hp0 : 0 < p) (hp1 : p < 1) (hGpos : 0 < survivalFun μG τF)
    (hnum : 0 < ∫ y in Set.Ioc (2 * τF - τG) τF, survivalFun μG y ∂μF) :
    nuBTrue μF μG p τF τG ≠ nuBPaper μF μG p τF τG :=
  (nuBTrue_lt_nuBPaper μF μG hp0 hp1 hGpos hnum).ne

end NuParameters

/-! ### 3. Approximate Power Function (`\label{q05}`, `\label{Pdef}`) -/

section PowerApproximation

/-- Normal approximation to the power function of $Q_n$ at level `0.05` (`\label{Pdef}`):
$P(\tau_G; \nu) = 1 - \Phi\big(\min((K_{0.95} - n\nu) / \sqrt{n\nu(1-\nu)}, 1.58)\big)$. -/
def approxPower (n : ℕ) (nu : ℝ) : ℝ :=
  1 - cdf (gaussianReal 0 1)
    (min ((critQuantile95 - (n : ℝ) * nu) / √((n : ℝ) * nu * (1 - nu))) 1.58)

/-- Definitional unfolding of `approxPower`. -/
theorem approxPower_def (n : ℕ) (nu : ℝ) :
    approxPower n nu =
      1 - cdf (gaussianReal 0 1)
        (min ((critQuantile95 - (n : ℝ) * nu) / √((n : ℝ) * nu * (1 - nu))) 1.58) := rfl

/-- `approxPower` takes values in `[0, 1]`. -/
theorem approxPower_nonneg (n : ℕ) (nu : ℝ) : 0 ≤ approxPower n nu := by
  rw [approxPower_def]
  exact sub_nonneg.mpr (cdf_le_one _ _)

/-- `approxPower` is bounded above by `1`. -/
theorem approxPower_le_one (n : ℕ) (nu : ℝ) : approxPower n nu ≤ 1 := by
  rw [approxPower_def]
  exact sub_le_self 1 (cdf_nonneg _ _)

/-- At the critical threshold $n \nu = K_{0.95}$ (with $1 \le n$, $0 < \nu < 1$), the
approximate power equals $1/2$. -/
theorem approxPower_eq_half {n : ℕ} {nu : ℝ} (hn : 1 ≤ n) (hnu0 : 0 < nu) (hnu1 : nu < 1)
    (h : (n : ℝ) * nu = critQuantile95) : approxPower n nu = 1 / 2 := by
  have hden : √((n : ℝ) * nu * (1 - nu)) ≠ 0 :=
    (Real.sqrt_pos.mpr (mul_pos (mul_pos (Nat.cast_pos.mpr hn) hnu0) (sub_pos.mpr hnu1))).ne'
  have hzero : (critQuantile95 - (n : ℝ) * nu) / √((n : ℝ) * nu * (1 - nu)) = 0 := by
    rw [div_eq_iff hden, zero_mul, sub_eq_zero]
    exact h.symm
  rw [approxPower_def, hzero, min_eq_left (by norm_num),
    TauCeti.Probability.cdf_gaussianReal_self 0 one_ne_zero]
  norm_num

private lemma scoreFun_antitoneOn {n : ℕ} (hn : 19 ≤ n) :
    AntitoneOn (fun nu : ℝ ↦ (critQuantile95 - (n : ℝ) * nu) / √((n : ℝ) * nu * (1 - nu)))
      (Set.Ioo (0 : ℝ) 1) := by
  intro ν₁ hν₁ ν₂ hν₂ hle
  rcases eq_or_lt_of_le hle with rfl | hlt
  · exact le_rfl
  have hK0 : 0 < critQuantile95 := critQuantile95_pos
  have hK_hi : critQuantile95 < 9.42 := critQuantile95_bounds.2
  have hnR : (19 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have h2K_lt : 2 * critQuantile95 < (n : ℝ) := by linarith
  have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
  have hν₁_pos : 0 < ν₁ * (1 - ν₁) := mul_pos hν₁.1 (sub_pos.mpr hν₁.2)
  have hν₂_pos : 0 < ν₂ * (1 - ν₂) := mul_pos hν₂.1 (sub_pos.mpr hν₂.2)
  have hd₁ : 0 < √((n : ℝ) * ν₁ * (1 - ν₁)) :=
    Real.sqrt_pos.mpr (by rw [mul_assoc]; exact mul_pos hn_pos hν₁_pos)
  have hd₂ : 0 < √((n : ℝ) * ν₂ * (1 - ν₂)) :=
    Real.sqrt_pos.mpr (by rw [mul_assoc]; exact mul_pos hn_pos hν₂_pos)
  rw [div_le_div_iff₀ hd₂ hd₁]
  by_cases hsign2 : 0 ≤ critQuantile95 - (n : ℝ) * ν₂
  · have hsign1 : critQuantile95 - (n : ℝ) * ν₂ < critQuantile95 - (n : ℝ) * ν₁ := by
      nlinarith
    have hsum : ν₁ + ν₂ < 1 := by
      have hν₂_half : (n : ℝ) * ν₂ ≤ critQuantile95 := by linarith
      nlinarith
    have hprod : ν₁ * (1 - ν₁) < ν₂ * (1 - ν₂) := by
      have : ν₂ * (1 - ν₂) - ν₁ * (1 - ν₁) = (ν₂ - ν₁) * (1 - (ν₁ + ν₂)) := by ring
      nlinarith
    have hsqrt : √((n : ℝ) * ν₁ * (1 - ν₁)) ≤ √((n : ℝ) * ν₂ * (1 - ν₂)) := by
      apply Real.sqrt_le_sqrt
      rw [mul_assoc, mul_assoc]
      exact mul_le_mul_of_nonneg_left hprod.le hn_pos.le
    exact mul_le_mul hsign1.le hsqrt hd₁.le (sub_nonneg.mpr (by linarith))
  · have hneg2 : critQuantile95 - (n : ℝ) * ν₂ < 0 := not_le.mp hsign2
    by_cases hsign1 : 0 ≤ critQuantile95 - (n : ℝ) * ν₁
    · exact (mul_nonpos_of_nonpos_of_nonneg hneg2.le hd₁.le).trans
        (mul_nonneg hsign1 hd₂.le)
    · have hneg1 : critQuantile95 - (n : ℝ) * ν₁ < 0 := not_le.mp hsign1
      have hid : (n : ℝ) *
          (((n : ℝ) * ν₂ - critQuantile95) ^ 2 * (ν₁ * (1 - ν₁)) -
            ((n : ℝ) * ν₁ - critQuantile95) ^ 2 * (ν₂ * (1 - ν₂))) =
          (ν₂ - ν₁) * (critQuantile95 * ((n : ℝ) - critQuantile95) *
              ((n : ℝ) * ν₁ + (n : ℝ) * ν₂ - 2 * critQuantile95) +
            ((n : ℝ) - 2 * critQuantile95) *
              ((n : ℝ) * ν₁ - critQuantile95) * ((n : ℝ) * ν₂ - critQuantile95)) := by
        ring
      have hndiff_pos : 0 < (n : ℝ) *
          (((n : ℝ) * ν₂ - critQuantile95) ^ 2 * (ν₁ * (1 - ν₁)) -
            ((n : ℝ) * ν₁ - critQuantile95) ^ 2 * (ν₂ * (1 - ν₂))) := by
        rw [hid]
        have h1 : 0 < (ν₂ - ν₁) := sub_pos.mpr hlt
        have h2 : 0 < (n : ℝ) * ν₁ - critQuantile95 := by linarith
        have h3 : 0 < (n : ℝ) * ν₂ - critQuantile95 := by linarith
        have h4 : 0 < (n : ℝ) - critQuantile95 := by linarith
        have h5 : 0 < (n : ℝ) * ν₁ + (n : ℝ) * ν₂ - 2 * critQuantile95 := by linarith
        have h6 : 0 < (n : ℝ) - 2 * critQuantile95 := by linarith
        positivity
      have hmul_sq :
          (((n : ℝ) * ν₁ - critQuantile95) * √((n : ℝ) * ν₂ * (1 - ν₂))) ^ 2 ≤
          (((n : ℝ) * ν₂ - critQuantile95) * √((n : ℝ) * ν₁ * (1 - ν₁))) ^ 2 := by
        rw [mul_pow, mul_pow,
          Real.sq_sqrt (by rw [mul_assoc]; exact mul_nonneg hn_pos.le hν₂_pos.le),
          Real.sq_sqrt (by rw [mul_assoc]; exact mul_nonneg hn_pos.le hν₁_pos.le)]
        have heq1 : ((n : ℝ) * ν₂ - critQuantile95) ^ 2 * ((n : ℝ) * ν₁ * (1 - ν₁)) -
            ((n : ℝ) * ν₁ - critQuantile95) ^ 2 * ((n : ℝ) * ν₂ * (1 - ν₂)) =
            (n : ℝ) * (((n : ℝ) * ν₂ - critQuantile95) ^ 2 * (ν₁ * (1 - ν₁)) -
              ((n : ℝ) * ν₁ - critQuantile95) ^ 2 * (ν₂ * (1 - ν₂))) := by ring
        linarith [hndiff_pos]
      have hpos_rhs : 0 ≤ ((n : ℝ) * ν₂ - critQuantile95) * √((n : ℝ) * ν₁ * (1 - ν₁)) :=
        mul_nonneg (by linarith) hd₁.le
      have hle_neg := le_of_sq_le_sq hmul_sq hpos_rhs
      linarith

/-- For $n \ge 19$, `approxPower n` is monotone nondecreasing on $\nu \in (0, 1)$. -/
theorem monotoneOn_approxPower {n : ℕ} (hn : 19 ≤ n) :
    MonotoneOn (approxPower n) (Set.Ioo (0 : ℝ) 1) := by
  intro ν₁ hν₁ ν₂ hν₂ hle
  have hscore := scoreFun_antitoneOn hn hν₁ hν₂ hle
  have hmin : min ((critQuantile95 - (n : ℝ) * ν₂) / √((n : ℝ) * ν₂ * (1 - ν₂))) 1.58 ≤
      min ((critQuantile95 - (n : ℝ) * ν₁) / √((n : ℝ) * ν₁ * (1 - ν₁))) 1.58 :=
    min_le_min_right 1.58 hscore
  rw [approxPower_def, approxPower_def]
  exact sub_le_sub_left (monotone_cdf (gaussianReal 0 1) hmin) 1

/-- As follow-up $\tau_G$ increases, `approxPower n (nuBTrue μF μG p τF τG)` is nondecreasing for
$n \ge 19$ on any interval where `nuBTrue ∈ Set.Ioo 0 1`. -/
theorem monotoneOn_approxPower_nuBTrue (μF μG : Measure ℝ) [IsFiniteMeasure μF]
    {n : ℕ} (hn : 19 ≤ n) {p : ℝ} (hp : 0 ≤ p) (τF : ℝ) {s : Set ℝ}
    (hs : ∀ τG ∈ s, nuBTrue μF μG p τF τG ∈ Set.Ioo (0 : ℝ) 1) :
    MonotoneOn (fun τG ↦ approxPower n (nuBTrue μF μG p τF τG)) s :=
  fun τ₁ h₁ τ₂ h₂ hle ↦
    monotoneOn_approxPower hn (hs τ₁ h₁) (hs τ₂ h₂) (monotoneOn_nuBTrue μF μG hp τF s h₁ h₂ hle)

/-- For fixed $\nu \in (0, 1)$, `approxPower n nu` approaches `1` as $n \to \infty$. -/
theorem tendsto_approxPower_atTop {nu : ℝ} (hnu0 : 0 < nu) (hnu1 : nu < 1) :
    Tendsto (fun n : ℕ ↦ approxPower n nu) atTop (𝓝 1) := by
  have hvar : 0 < nu * (1 - nu) := mul_pos hnu0 (sub_pos.mpr hnu1)
  have hc : 0 < nu / √(nu * (1 - nu)) := div_pos hnu0 (Real.sqrt_pos.mpr hvar)
  have hsqrt_nat : Tendsto (fun n : ℕ ↦ √(n : ℝ)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  have hdenom : Tendsto (fun n : ℕ ↦ √((n : ℝ) * nu * (1 - nu))) atTop atTop := by
    have heq : (fun n : ℕ ↦ √((n : ℝ) * nu * (1 - nu))) =
        fun n : ℕ ↦ √(n : ℝ) * √(nu * (1 - nu)) := by
      ext n
      rw [mul_assoc, Real.sqrt_mul (Nat.cast_nonneg n)]
    rw [heq]
    exact hsqrt_nat.atTop_mul_const (Real.sqrt_pos.mpr hvar)
  have hterm1 :
      Tendsto (fun n : ℕ ↦ critQuantile95 / √((n : ℝ) * nu * (1 - nu))) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hdenom
  have hterm2 :
      Tendsto (fun n : ℕ ↦ ((n : ℝ) * nu) / √((n : ℝ) * nu * (1 - nu))) atTop atTop := by
    have hev : ∀ᶠ n : ℕ in atTop,
        ((n : ℝ) * nu) / √((n : ℝ) * nu * (1 - nu)) = √(n : ℝ) * (nu / √(nu * (1 - nu))) := by
      filter_upwards [eventually_ge_atTop 1] with n hn
      have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
      rw [mul_assoc, Real.sqrt_mul hn_pos.le,
        show (n : ℝ) * nu = (√(n : ℝ) * √(n : ℝ)) * nu by rw [Real.mul_self_sqrt hn_pos.le]]
      field_simp
    exact (hsqrt_nat.atTop_mul_const hc).congr' (hev.mono fun _ h ↦ h.symm)
  have hratio :
      Tendsto (fun n : ℕ ↦ (critQuantile95 - (n : ℝ) * nu) / √((n : ℝ) * nu * (1 - nu)))
        atTop atBot := by
    refine tendsto_atBot.2 fun b ↦ ?_
    filter_upwards [hterm1.eventually (eventually_lt_nhds zero_lt_one),
      tendsto_atTop.1 hterm2 (1 - b)] with n h1 h2
    have heq : (critQuantile95 - (n : ℝ) * nu) / √((n : ℝ) * nu * (1 - nu)) =
        critQuantile95 / √((n : ℝ) * nu * (1 - nu)) -
          ((n : ℝ) * nu) / √((n : ℝ) * nu * (1 - nu)) := by ring
    linarith
  have hmin : Tendsto (fun n : ℕ ↦
      min ((critQuantile95 - (n : ℝ) * nu) / √((n : ℝ) * nu * (1 - nu))) 1.58) atTop atBot := by
    refine tendsto_atBot.2 fun b ↦ ?_
    filter_upwards [tendsto_atBot.1 hratio b] with n hn
    exact (min_le_left _ _).trans hn
  have hcdf : Tendsto (fun n : ℕ ↦ cdf (gaussianReal 0 1)
      (min ((critQuantile95 - (n : ℝ) * nu) / √((n : ℝ) * nu * (1 - nu))) 1.58))
      atTop (𝓝 0) :=
    (tendsto_cdf_atBot (gaussianReal 0 1)).comp hmin
  have hlim : Tendsto (fun n : ℕ ↦ approxPower n nu) atTop (𝓝 (1 - 0)) := by
    simpa only [approxPower_def] using tendsto_const_nhds.sub hcdf
  simpa only [sub_zero] using hlim

end PowerApproximation

/-! ### 4. Truncated Exponential Illustration and Intended-Domain Witnesses (`\label{Qpower}`) -/

section TruncatedExponential

/-- Exponential law of rate `r` conditioned (truncated) on `(0, b]`. -/
def truncExpMeasure (r b : ℝ) : Measure ℝ :=
  cond (expMeasure r) (Set.Ioc 0 b)

/-- Definitional unfolding of `truncExpMeasure`. -/
theorem truncExpMeasure_def (r b : ℝ) :
    truncExpMeasure r b = cond (expMeasure r) (Set.Ioc 0 b) := rfl

private lemma expMeasure_Ioc_pos {r b : ℝ} (hr : 0 < r) (hb : 0 < b) :
    0 < (expMeasure r) (Set.Ioc 0 b) := by
  let _ := isProbabilityMeasure_expMeasure hr
  refine (ENNReal.toReal_pos_iff.mp ?_).1
  rw [← measureReal_def, (expMeasure r).measureReal_Ioc_eq_cdf_sub hb.le, cdf_expMeasure_eq hr 0,
    cdf_expMeasure_eq hr b, ite_eq_left le_rfl, ite_eq_left hb.le]
  simp only [mul_zero, neg_zero, Real.exp_zero, sub_self, sub_zero, sub_pos, Real.exp_lt_one_iff]
  nlinarith

/-- `truncExpMeasure r b` is a nonnegative atomless probability measure for `r > 0` and `b > 0`. -/
theorem isNonnegContinuousProb_truncExpMeasure {r b : ℝ} (hr : 0 < r) (hb : 0 < b) :
    IsNonnegContinuousProb (truncExpMeasure r b) where
  toIsProbabilityMeasure := by
    let _ := isProbabilityMeasure_expMeasure hr
    rw [truncExpMeasure_def]
    exact cond_isProbabilityMeasure (expMeasure_Ioc_pos hr hb).ne'
  toNullSingletonClass := by
    let _ := isProbabilityMeasure_expMeasure hr
    refine ⟨fun x ↦ ?_⟩
    rw [truncExpMeasure_def, cond_apply measurableSet_Ioc,
      measure_mono_null Set.inter_subset_right (measure_singleton x), mul_zero]
  measure_Iio_zero := by
    have hemp : Set.Ioc (0 : ℝ) b ∩ Set.Iio 0 = ∅ := by
      ext y
      simp only [Set.mem_inter_iff, Set.mem_Ioc, Set.mem_Iio, Set.mem_empty_iff_false, iff_false,
        not_and]
      intro ⟨hy0, _⟩ hy_lt
      linarith
    rw [truncExpMeasure_def, cond_apply measurableSet_Ioc, hemp, measure_empty, mul_zero]

/-- Closed-form CDF of `truncExpMeasure r b` for `r > 0` and `b > 0`. -/
theorem cdf_truncExpMeasure {r b : ℝ} (hr : 0 < r) (hb : 0 < b) (x : ℝ) :
    cdf (truncExpMeasure r b) x =
      if x ≤ 0 then 0 else if b ≤ x then 1
        else (1 - Real.exp (-(r * x))) / (1 - Real.exp (-(r * b))) := by
  let _ := isProbabilityMeasure_expMeasure hr
  have h0 : cdf (expMeasure r) 0 = 0 := by
    rw [cdf_expMeasure_eq hr 0, ite_eq_left le_rfl, mul_zero, neg_zero, Real.exp_zero, sub_self]
  have hbcdf : cdf (expMeasure r) b = 1 - Real.exp (-(r * b)) := by
    rw [cdf_expMeasure_eq hr b, ite_eq_left hb.le]
  have h0b : cdf (expMeasure r) 0 < cdf (expMeasure r) b := by
    rw [h0, hbcdf, sub_pos, Real.exp_lt_one_iff]
    nlinarith
  rw [truncExpMeasure_def, Measure.cdf_cond_Ioc (expMeasure r) h0b x, h0, sub_zero, sub_zero,
    max_eq_right (cdf_nonneg _ _)]
  split_ifs with hx0 hbx
  · have hcx : cdf (expMeasure r) x = 0 := by
      rw [cdf_expMeasure_eq hr x]
      split_ifs with hx
      · have hx0' : x = 0 := le_antisymm hx0 hx
        rw [hx0', mul_zero, neg_zero, Real.exp_zero, sub_self]
      · rfl
    rw [hcx, min_eq_right (h0 ▸ h0b.le), zero_div]
  · have hle : cdf (expMeasure r) b ≤ cdf (expMeasure r) x := monotone_cdf (expMeasure r) hbx
    rw [min_eq_left hle, div_self (h0 ▸ h0b).ne']
  · have hxpos : 0 < x := lt_of_not_ge hx0
    have hxb : x < b := lt_of_not_ge hbx
    have hle : cdf (expMeasure r) x ≤ cdf (expMeasure r) b := monotone_cdf (expMeasure r) hxb.le
    rw [min_eq_right hle, hbcdf, cdf_expMeasure_eq hr x, ite_eq_left hxpos.le]

/-- The right endpoint of `truncExpMeasure r b` is `(b : EReal)` for `r > 0` and `b > 0`. -/
theorem rightEndpoint_truncExpMeasure {r b : ℝ} (hr : 0 < r) (hb : 0 < b) :
    rightEndpoint (truncExpMeasure r b) = (b : EReal) := by
  refine rightEndpoint_eq_coe_of_cdf ?_ ?_
  · rw [cdf_truncExpMeasure hr hb b, ite_eq_right hb.not_ge, ite_eq_left le_rfl]
  · intro x hx
    rw [cdf_truncExpMeasure hr hb x]
    split_ifs with hx0 hbx
    · exact zero_lt_one
    · exact (hx.not_ge hbx).elim
    · have hxpos : 0 < x := lt_of_not_ge hx0
      have hden_pos : 0 < 1 - Real.exp (-(r * b)) := by
        rw [sub_pos, Real.exp_lt_one_iff]; nlinarith
      rw [div_lt_one hden_pos, sub_lt_sub_iff_left, Real.exp_lt_exp]
      nlinarith

/-- Unit-exponential tail above `5` is less than `0.01` (`\label{Qpower}`, l. 2170). -/
theorem expMeasure_one_real_Ioi_five_lt : (expMeasure 1).real (Set.Ioi 5) < 0.01 := by
  rw [TauCeti.Probability.measureReal_Ioi_expMeasure one_pos 5, ite_eq_left (by norm_num), one_mul,
    Real.exp_neg]
  have hsum_le : ∑ i ∈ Finset.range 7, (5 : ℝ) ^ i / (i.factorial : ℝ) ≤ Real.exp 5 :=
    Real.sum_le_exp_of_nonneg (by norm_num) 7
  have h100 : (100 : ℝ) < ∑ i ∈ Finset.range 7, (5 : ℝ) ^ i / (i.factorial : ℝ) := by
    norm_num [Finset.sum_range_succ, Nat.factorial]
  have hexp5 : (100 : ℝ) < Real.exp 5 := h100.trans_le hsum_le
  rw [inv_lt_comm₀ (Real.exp_pos 5) (by norm_num)]
  linarith

/-- The right endpoint of `uniformMeasure a b` is `(b : EReal)` for `a < b`. -/
theorem rightEndpoint_uniformMeasure {a b : ℝ} (hab : a < b) :
    rightEndpoint (TauCeti.Probability.uniformMeasure a b) = (b : EReal) := by
  refine rightEndpoint_eq_coe_of_cdf ?_ ?_
  · rw [TauCeti.Probability.cdf_uniformMeasure hab b, ite_eq_right hab.not_ge, ite_eq_left le_rfl]
  · intro x hx
    rw [TauCeti.Probability.cdf_uniformMeasure hab x]
    split_ifs with hxa hbx
    · exact zero_lt_one
    · exact (hx.not_ge hbx).elim
    · rw [div_lt_one (sub_pos.mpr hab)]
      linarith

/-- Intended-domain non-vacuity witness for Section 6 (`\label{Qpower}`, l. 2169): taking
$F = \mathrm{Exp}(1)$ truncated at $\tau_F = 5$ and $G = \mathrm{Uniform}[0, \tau_G]$ with
$\tau_G > 5$, all hypotheses of `nuBTrue_mem_Ioo` and `tendsto_approxPower_atTop` are jointly
satisfied. -/
theorem truncExp_uniform_nuBTrue_mem_Ioo {p τG : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1) (hτ : 5 < τG) :
    nuBTrue (truncExpMeasure 1 5) (TauCeti.Probability.uniformMeasure 0 τG) p 5 τG ∈
      Set.Ioo (0 : ℝ) 1 := by
  have _ := isNonnegContinuousProb_truncExpMeasure one_pos (by norm_num : (0 : ℝ) < 5)
  have _ := isNonnegContinuousProb_uniformMeasure le_rfl (by linarith : (0 : ℝ) < τG)
  have hF : rightEndpoint (truncExpMeasure 1 5) = ((5 : ℝ) : EReal) :=
    rightEndpoint_truncExpMeasure one_pos (by norm_num)
  have hG : rightEndpoint (TauCeti.Probability.uniformMeasure 0 τG) = (τG : EReal) :=
    rightEndpoint_uniformMeasure (by linarith)
  have hG0 : 0 < cdf (TauCeti.Probability.uniformMeasure 0 τG) 5 := by
    rw [TauCeti.Probability.cdf_uniformMeasure (by linarith : (0 : ℝ) < τG) 5,
      ite_eq_right (by norm_num), ite_eq_right (by linarith)]
    exact div_pos (by norm_num) (by linarith)
  exact nuBTrue_mem_Ioo_of_rightEndpoint (truncExpMeasure 1 5)
    (TauCeti.Probability.uniformMeasure 0 τG) hp0 hp1 hF hG hτ hG0

/-- Explicit errata witness (`\label{thQ2}`): for $F = \mathrm{Uniform}[0, 1]$,
$G = \mathrm{Uniform}[1, 3]$, and $p = 4/5$ (a genuine Case 3 model with $2\tau_F < \tau_G$),
`nuATrue = 4 / 5 ∈ (0, 1)` whereas `nuAPaper = 4 > 1`. -/
theorem one_lt_nuAPaper_uniform_example :
    IsNonnegContinuousProb (TauCeti.Probability.uniformMeasure 0 1) ∧
      IsNonnegContinuousProb (TauCeti.Probability.uniformMeasure 1 3) ∧
      rightEndpoint (TauCeti.Probability.uniformMeasure 0 1) = (1 : EReal) ∧
      rightEndpoint (TauCeti.Probability.uniformMeasure 1 3) = (3 : EReal) ∧
      nuATrue (TauCeti.Probability.uniformMeasure 0 1)
        (TauCeti.Probability.uniformMeasure 1 3) (4 / 5) 1 = 4 / 5 ∧
      1 < nuAPaper (TauCeti.Probability.uniformMeasure 0 1)
        (TauCeti.Probability.uniformMeasure 1 3) (4 / 5) 1 := by
  have hF := isNonnegContinuousProb_uniformMeasure le_rfl zero_lt_one
  have hG := isNonnegContinuousProb_uniformMeasure zero_le_one (by norm_num : (1 : ℝ) < 3)
  have hG_surv : ∀ y ∈ Set.Ioc (0 : ℝ) 1,
      survivalFun (TauCeti.Probability.uniformMeasure 1 3) y = 1 := by
    intro y hy
    rw [survivalFun_def, TauCeti.Probability.cdf_uniformMeasure (by norm_num : (1 : ℝ) < 3) y,
      ite_eq_left hy.2, sub_zero]
  have hint : ∫ y in Set.Ioc (0 : ℝ) 1,
      survivalFun (TauCeti.Probability.uniformMeasure 1 3) y ∂
        (TauCeti.Probability.uniformMeasure 0 1) = 1 := by
    rw [setIntegral_congr_fun measurableSet_Ioc hG_surv, setIntegral_const, smul_eq_mul, mul_one,
      (TauCeti.Probability.uniformMeasure 0 1).measureReal_Ioc_eq_cdf_sub zero_le_one,
      TauCeti.Probability.cdf_uniformMeasure zero_lt_one 1,
      TauCeti.Probability.cdf_uniformMeasure zero_lt_one 0,
      ite_eq_right (by norm_num), ite_eq_left le_rfl, ite_eq_left le_rfl, sub_zero]
  have hnu : nuATrue (TauCeti.Probability.uniformMeasure 0 1)
      (TauCeti.Probability.uniformMeasure 1 3) (4 / 5) 1 = 4 / 5 := by
    rw [nuATrue_def, hint, mul_one]
  have hpaper : nuAPaper (TauCeti.Probability.uniformMeasure 0 1)
      (TauCeti.Probability.uniformMeasure 1 3) (4 / 5) 1 = 4 := by
    rw [nuAPaper_eq_nuATrue_div, hnu, hG_surv 1 ⟨zero_lt_one, le_rfl⟩]
    norm_num
  refine ⟨hF, hG, rightEndpoint_uniformMeasure zero_lt_one,
    rightEndpoint_uniformMeasure (by norm_num : (1 : ℝ) < 3), hnu, ?_⟩
  rw [hpaper]
  norm_num

end TruncatedExponential

/-! ### 5. Section 8 SEER Glioma Data Calculations (`\label{DA}`, ll. 2696–2718) -/

section SEERGlioma

/-- Tail probability $P(N \ge k) = (3/4)^k$ of a $\mathrm{Geometric}(1/4)$ random variable. -/
def geomOneQuarterTail (k : ℕ) : ℝ := (3 / 4 : ℝ) ^ k

/-- Definitional unfolding of `geomOneQuarterTail`. -/
theorem geomOneQuarterTail_def (k : ℕ) : geomOneQuarterTail k = (3 / 4 : ℝ) ^ k := rfl

/-- Summation identity $\sum_{j=0}^\infty \frac{1}{4}(3/4)^{k+j} = (3/4)^k$. -/
theorem geomOneQuarterTail_eq_tsum (k : ℕ) :
    ∑' j : ℕ, (1 / 4 : ℝ) * (3 / 4 : ℝ) ^ (k + j) = geomOneQuarterTail k := by
  have heq : (fun j : ℕ ↦ (1 / 4 : ℝ) * (3 / 4 : ℝ) ^ (k + j)) =
      fun j : ℕ ↦ ((1 / 4 : ℝ) * (3 / 4 : ℝ) ^ k) * (3 / 4 : ℝ) ^ j := by
    ext j
    rw [pow_add]
    ring
  rw [heq, tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num),
    geomOneQuarterTail_def]
  ring

/-- Strict monotonicity (decreasing) of `geomOneQuarterTail`. -/
theorem geomOneQuarterTail_strictAnti : StrictAnti geomOneQuarterTail := by
  intro a b hab
  rw [geomOneQuarterTail_def, geomOneQuarterTail_def]
  exact pow_lt_pow_right_of_lt_one₀ (by norm_num) (by norm_num) hab

/-- SEER glioma Type 9380 threshold $\Delta_n = 2 \cdot 435 - 503 = 367$ months (l. 2697). -/
theorem glioma9380_delta_eq : (2 : ℕ) * 435 - 503 = 367 := by norm_num

/-- Exact Type 9380 glioma p-value at $nQ_n = 3$: $(3/4)^3 = 27/64$ (l. 2700). -/
theorem geomOneQuarterTail_three_eq : geomOneQuarterTail 3 = 27 / 64 := by
  norm_num [geomOneQuarterTail_def]

/-- Type 9380 glioma p-value bounds $0.42 < (3/4)^3 < 0.43$ (l. 2700). -/
theorem geomOneQuarterTail_three_bounds :
    (0.42 : ℝ) < geomOneQuarterTail 3 ∧ geomOneQuarterTail 3 < 0.43 := by
  rw [geomOneQuarterTail_three_eq]
  norm_num

/-- Type 9380 glioma p-value exceeds $0.05$ (`0.05 < (3/4)^3`). -/
theorem geomOneQuarterTail_three_gt_point05 : (0.05 : ℝ) < geomOneQuarterTail 3 := by
  linarith [geomOneQuarterTail_three_bounds.1]

/-- For Type 9380 ($nQ_n = 3$), the observed value fails to exceed $K_{0.95}$. -/
theorem three_lt_critQuantile95 : (3 : ℝ) < critQuantile95 := by
  linarith [critQuantile95_bounds.1]

/-- Other glioma types p-value bounds $0.02 < (3/4)^{13} < 0.025$ at $nQ_n = 13$ (l. 2717). -/
theorem geomOneQuarterTail_thirteen_bounds :
    (0.02 : ℝ) < geomOneQuarterTail 13 ∧ geomOneQuarterTail 13 < 0.025 := by
  norm_num [geomOneQuarterTail_def]

/-- Other glioma types p-value is strictly below $0.05$ (`(3/4)^{13} < 0.05`). -/
theorem geomOneQuarterTail_thirteen_lt_point05 : geomOneQuarterTail 13 < 0.05 := by
  linarith [geomOneQuarterTail_thirteen_bounds.2]

/-- For Other glioma types ($nQ_n = 13$), the observed value exceeds $K_{0.95}$, rejecting $H_0$. -/
theorem critQuantile95_lt_thirteen : critQuantile95 < (13 : ℝ) := by
  linarith [critQuantile95_bounds.2]

end SEERGlioma

end Papers.arxiv_2109_02817

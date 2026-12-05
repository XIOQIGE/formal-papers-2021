module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rukuang Huang, "A Phase Transition
   Phenomenon for Ruin Probabilities in a Network of Agents and Objects", arXiv:2104.05041,
   https://arxiv.org/abs/2104.05041. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Probability.CDF
public import Mathlib.Probability.ConditionalProbability
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Papers.arxiv_2104_05041.SteinBerryEsseen
public import Papers.arxiv_2104_05041.StochasticBlockModel

import TauCeti.MeasureTheory.Measure.ProbabilityMeasure.Cdf
import TauCeti.Probability.Distributions.Gaussian.Cdf

/-!
# Normal Mixture Approximation for the Network Pollaczek–Khintchine Parameter

Formalizes Section 3 (``, Theorem 3.1 ``,
`\eqref{thebound}`) of Rukuang Huang, *A Phase Transition Phenomenon for Ruin Probabilities in a
Network of Agents and Objects* (`arXiv:2104.05041`):

1. **Conditional normal mixture law and parameters (`configMean`, `configVar`, `configStd`,
   `normalMixtureLaw`, `normalMixturePosProb`)**: defines the conditional mean
   `∑_{j=1}^d (ξ_j - 1) p(c_j)`, conditional variance
   `σ^2(c) = ∑_{j=1}^d (ξ_j - 1)^2 p(c_j)(1 - p(c_j))`, standard deviation `σ(c) = √(σ^2(c))`,
   the canonical Gaussian mixture probability measure
   `normalMixtureLaw = ∑_c ℙ(C^Q = c) 𝒩(configMean(c), σ^2(c))`, and its tail probability
   `normalMixturePosProb = (normalMixtureLaw).real (0, ∞)`, proving both the nondegenerate CDF sum
   formula (`normalMixturePosProb_eq_sum_cdf`) and the degenerate zero-mean/variance evaluation
   (`normalMixturePosProb_eq_zero_of_mean_var_zero`).
2. **Standardized summand and conditional third moment (`standardizedGroupEdge`,
   `standardizedBernThirdMoment`, `cond_integral_abs_standardizedGroupEdge_cube_eq`)**: defines
   `Z_j(c) = (ξ_j - 1)(I_j - p(c_j)) / σ(c)` on `SBMOmega` and equates its conditional cubic
   absolute moment `𝔼[|Z_j(c)|^3 | C^Q = c]` to the closed-form Bernoulli expression
   `(|ξ_j - 1|^3 / σ(c)^3) (p(c_j)(1 - p(c_j))^3 + (1 - p(c_j)) p(c_j)^3)`.
3. **Mixed normal approximation bound (`abs_prob_networkPKParam_lt_one_sub_normalMixture_le`,
   `abs_prob_networkPKParam_lt_one_sub_normalMixture_le_cond`)**: proves Theorem 3.1
   (`\eqref{thebound}`), bounding `|ℙ(P^Q < 1) - ℙ(N > 0)|` by
   `9.4 * ∑_c ℙ(C^Q = c) ∑_{j=1}^d 𝔼[|Z_j(c)|^3 | C^Q = c]`, handling the `{P^Q < 1}` boundary via
   the sandwich inclusions `{∑_j (ξ_j - 1) I_j > 0} ⊆ {P^Q < 1} ⊆ {∑_j (ξ_j - 1) I_j ≥ 0}` and
   including a concrete 2-object boundary example (`boundary_networkPKParam_lt_one_ne_sum_nonneg`).

## Main declarations

* `Papers.arxiv_2104_05041.configMean`, `Papers.arxiv_2104_05041.configVar`,
  `Papers.arxiv_2104_05041.configStd`, `Papers.arxiv_2104_05041.normalMixtureLaw`,
  `Papers.arxiv_2104_05041.normalMixturePosProb`: conditional normal parameters, canonical
  Gaussian mixture probability measure, and tail probability `ℙ(N > 0)`.
* `Papers.arxiv_2104_05041.normalMixturePosProb_eq_sum_cdf`,
  `Papers.arxiv_2104_05041.normalMixturePosProb_eq_zero_of_mean_var_zero`: evaluation of
  `ℙ(N > 0)` in the strictly positive variance and identically degenerate regimes.
* `Papers.arxiv_2104_05041.standardizedGroupEdge`,
  `Papers.arxiv_2104_05041.standardizedBernThirdMoment`,
  `Papers.arxiv_2104_05041.cond_integral_abs_standardizedGroupEdge_cube_eq`: standardized group
  edge summand on `SBMOmega` and its conditional cubic absolute moment identity.
* `Papers.arxiv_2104_05041.abs_prob_networkPKParam_lt_one_sub_normalMixture_le`,
  `Papers.arxiv_2104_05041.abs_prob_networkPKParam_lt_one_sub_normalMixture_le_cond`: Theorem 3.1
  (`\eqref{thebound}`) in closed-form and conditional-expectation forms.
* `Papers.arxiv_2104_05041.boundary_networkPKParam_lt_one_ne_sum_nonneg`: exact boundary
  comparison between `{P^Q < 1}` and `{∑_j (ξ_j - 1) I_j ≥ 0}`.

## Source correspondence

* `explain_phase_transition.tex`: Theorem 3.1
  (``, `\eqref{thebound}`) and the third-moment formula on line 209.

## Formalization notes

* Line 23 of `explain_phase_transition.tex` writes
  `ℙ(P^Q < 1) = ℙ(∑_{j=1}^d (ξ_j - 1) I_j ≥ 0)`; when `∑_{j=1}^d I_j > 0` and
  `∑_{j=1}^d (ξ_j - 1) I_j = 0` simultaneously occur with positive probability, `P^Q = 1` so the
  left event excludes that boundary while the right includes it
  (`boundary_networkPKParam_lt_one_ne_sum_nonneg`). Theorem 3.1 (`\eqref{thebound}`) remains valid
  unconditionally via the sandwich `{∑_j (ξ_j - 1) I_j > 0} ⊆ {P^Q < 1} ⊆ {∑_j (ξ_j - 1) I_j ≥ 0}`.
  See `Papers/arxiv_2104_05041/README.md` for full formalization notes.
-/

@[expose] public section
noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal NNReal Topology

namespace Papers.arxiv_2104_05041

/-- Conditional mean `∑_{j=1}^d (ξ_j - 1) p(c_j)` of `∑_{j=1}^d (ξ_j - 1) I_j` given `C^Q = c`
(`explain_phase_transition.tex`, line 92). -/
def configMean (params : RiskParams) (Q : Finset (Fin params.q))
    (c : (Q → Fin params.K) × (Fin params.d → Fin params.L)) : ℝ :=
  ∑ j : Fin params.d, (invObjectLoadRatio params j - 1) * condGroupEdgeProb params Q c j

theorem configMean_def (params : RiskParams) (Q : Finset (Fin params.q))
    (c : (Q → Fin params.K) × (Fin params.d → Fin params.L)) :
    configMean params Q c =
      ∑ j : Fin params.d, (invObjectLoadRatio params j - 1) * condGroupEdgeProb params Q c j :=
  rfl

/-- Conditional variance `σ^2(c) = ∑_{j=1}^d (ξ_j - 1)^2 p(c_j) (1 - p(c_j))`
(`explain_phase_transition.tex`, line 44). -/
def configVar (params : RiskParams) (Q : Finset (Fin params.q))
    (c : (Q → Fin params.K) × (Fin params.d → Fin params.L)) : ℝ :=
  ∑ j : Fin params.d,
    (invObjectLoadRatio params j - 1) ^ 2 *
      condGroupEdgeProb params Q c j * (1 - condGroupEdgeProb params Q c j)

theorem configVar_def (params : RiskParams) (Q : Finset (Fin params.q))
    (c : (Q → Fin params.K) × (Fin params.d → Fin params.L)) :
    configVar params Q c =
      ∑ j : Fin params.d,
        (invObjectLoadRatio params j - 1) ^ 2 *
          condGroupEdgeProb params Q c j * (1 - condGroupEdgeProb params Q c j) := rfl

theorem configVar_nonneg (params : RiskParams) (Q : Finset (Fin params.q))
    (c : (Q → Fin params.K) × (Fin params.d → Fin params.L)) :
    0 ≤ configVar params Q c := by
  refine Finset.sum_nonneg fun j _ ↦ ?_
  have hp0 := condGroupEdgeProb_nonneg params Q c j
  have hp1 := condGroupEdgeProb_le_one params Q c j
  exact mul_nonneg (mul_nonneg (sq_nonneg _) hp0) (sub_nonneg.mpr hp1)

/-- Conditional standard deviation `σ(c) = √(σ^2(c))`. -/
def configStd (params : RiskParams) (Q : Finset (Fin params.q))
    (c : (Q → Fin params.K) × (Fin params.d → Fin params.L)) : ℝ :=
  Real.sqrt (configVar params Q c)

theorem configStd_pos_of_configVar_pos {params : RiskParams} {Q : Finset (Fin params.q)}
    {c : (Q → Fin params.K) × (Fin params.d → Fin params.L)} (h : 0 < configVar params Q c) :
    0 < configStd params Q c :=
  Real.sqrt_pos.mpr h

theorem configStd_sq {params : RiskParams} {Q : Finset (Fin params.q)}
    {c : (Q → Fin params.K) × (Fin params.d → Fin params.L)} :
    configStd params Q c ^ 2 = configVar params Q c :=
  Real.sq_sqrt (configVar_nonneg params Q c)

private lemma finset_sum_measure_apply {ι α : Type*} [MeasurableSpace α]
    (s : Finset ι) (μ : ι → Measure α) (A : Set α) :
    (∑ i ∈ s, μ i) A = ∑ i ∈ s, μ i A := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, ih]

/-- Canonical Gaussian mixture law `N ~ ∑_c ℙ(C^Q = c) 𝒩(configMean(c), σ^2(c))`
(`explain_phase_transition.tex`, lines 92, 103). -/
def normalMixtureLaw (params : RiskParams) (Q : Finset (Fin params.q)) : Measure ℝ :=
  ∑ c : (Q → Fin params.K) × (Fin params.d → Fin params.L),
    ENNReal.ofReal (typeConfigQProb params Q c) •
      gaussianReal (configMean params Q c) (Real.toNNReal (configVar params Q c))

theorem normalMixtureLaw_def (params : RiskParams) (Q : Finset (Fin params.q)) :
    normalMixtureLaw params Q =
      ∑ c : (Q → Fin params.K) × (Fin params.d → Fin params.L),
        ENNReal.ofReal (typeConfigQProb params Q c) •
          gaussianReal (configMean params Q c) (Real.toNNReal (configVar params Q c)) := rfl

instance isProbabilityMeasure_normalMixtureLaw (params : RiskParams) (Q : Finset (Fin params.q)) :
    IsProbabilityMeasure (normalMixtureLaw params Q) := by
  constructor
  rw [normalMixtureLaw, finset_sum_measure_apply]
  simp only [smul_apply, measure_univ, smul_eq_mul, mul_one]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun c _ ↦ typeConfigQProb_nonneg params Q c),
    sum_typeConfigQProb, ENNReal.ofReal_one]

private lemma normalMixtureLaw_real_apply (params : RiskParams) (Q : Finset (Fin params.q))
    (A : Set ℝ) :
    (normalMixtureLaw params Q).real A =
      ∑ c : (Q → Fin params.K) × (Fin params.d → Fin params.L),
        typeConfigQProb params Q c *
          (gaussianReal (configMean params Q c) (Real.toNNReal (configVar params Q c))).real A := by
  rw [measureReal_def, normalMixtureLaw, finset_sum_measure_apply]
  simp only [smul_apply, smul_eq_mul]
  rw [ENNReal.toReal_sum (fun c _ ↦ ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _))]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (typeConfigQProb_nonneg params Q c),
    ← measureReal_def]

/-- Normal mixture tail probability `ℙ(N > 0)` under the canonical Gaussian mixture law
`normalMixtureLaw params Q` (`explain_phase_transition.tex`, lines 92, 103). -/
def normalMixturePosProb (params : RiskParams) (Q : Finset (Fin params.q)) : ℝ :=
  (normalMixtureLaw params Q).real (Set.Ioi 0)

theorem normalMixturePosProb_def (params : RiskParams) (Q : Finset (Fin params.q)) :
    normalMixturePosProb params Q = (normalMixtureLaw params Q).real (Set.Ioi 0) := rfl

/-- When every conditional variance `σ^2(c)` is strictly positive, the normal mixture tail
probability evaluates to `∑_c ℙ(C^Q = c) Φ(configMean(c) / σ(c))`. -/
theorem normalMixturePosProb_eq_sum_cdf (params : RiskParams) (Q : Finset (Fin params.q))
    (hvar_pos : ∀ c : (Q → Fin params.K) × (Fin params.d → Fin params.L),
      0 < configVar params Q c) :
    normalMixturePosProb params Q =
      ∑ c : (Q → Fin params.K) × (Fin params.d → Fin params.L),
        typeConfigQProb params Q c *
          cdf (gaussianReal 0 1) (configMean params Q c / configStd params Q c) := by
  rw [normalMixturePosProb, normalMixtureLaw_real_apply]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  have hv : Real.toNNReal (configVar params Q c) ≠ 0 :=
    ne_of_gt (Real.toNNReal_pos.mpr (hvar_pos c))
  rw [TauCeti.Probability.measureReal_Ioi_gaussianReal_eq_cdf _ hv 0,
    Real.coe_toNNReal _ (configVar_nonneg params Q c)]
  simp [configStd]

/-- When every conditional mean and variance vanishes, every mixture component is `δ_0`, so
`ℙ(N > 0) = 0`. -/
theorem normalMixturePosProb_eq_zero_of_mean_var_zero (params : RiskParams)
    (Q : Finset (Fin params.q))
    (hzero : ∀ c : (Q → Fin params.K) × (Fin params.d → Fin params.L),
      configMean params Q c = 0 ∧ configVar params Q c = 0) :
    normalMixturePosProb params Q = 0 := by
  rw [normalMixturePosProb, normalMixtureLaw_real_apply]
  refine Finset.sum_eq_zero fun c _ ↦ ?_
  obtain ⟨hm, hv⟩ := hzero c
  rw [hm, hv, Real.toNNReal_zero, gaussianReal_zero_var, measureReal_def,
    Measure.dirac_apply' _ measurableSet_Ioi]
  simp

/-- Standardized centered group-edge summand
`Z_j(c) = (ξ_j - 1)(I_j - p(c_j)) / σ(c)` on `SBMOmega params`
(`explain_phase_transition.tex`, lines 44–50). -/
def standardizedGroupEdge (params : RiskParams) (Q : Finset (Fin params.q))
    (c : (Q → Fin params.K) × (Fin params.d → Fin params.L)) (j : Fin params.d)
    (ω : SBMOmega params) : ℝ :=
  ((invObjectLoadRatio params j - 1) *
    (groupEdgeInd Q ω.2.2 j - condGroupEdgeProb params Q c j)) / configStd params Q c

theorem standardizedGroupEdge_def (params : RiskParams) (Q : Finset (Fin params.q))
    (c : (Q → Fin params.K) × (Fin params.d → Fin params.L)) (j : Fin params.d)
    (ω : SBMOmega params) :
    standardizedGroupEdge params Q c j ω =
      ((invObjectLoadRatio params j - 1) *
        (groupEdgeInd Q ω.2.2 j - condGroupEdgeProb params Q c j)) / configStd params Q c := rfl

/-- Closed-form third absolute moment `𝔼[|Z_j(c)|^3]` of the standardized centered Bernoulli
summand `Z_j(c) = (ξ_j - 1)(I_j - p(c_j)) / σ(c)` (`explain_phase_transition.tex`, line 209):
`(|ξ_j - 1|^3 / σ(c)^3) (p(c_j)(1 - p(c_j))^3 + (1 - p(c_j)) p(c_j)^3)`. -/
def standardizedBernThirdMoment (params : RiskParams) (Q : Finset (Fin params.q))
    (c : (Q → Fin params.K) × (Fin params.d → Fin params.L)) (j : Fin params.d) : ℝ :=
  (|invObjectLoadRatio params j - 1| ^ 3 / configStd params Q c ^ 3) *
    (condGroupEdgeProb params Q c j * (1 - condGroupEdgeProb params Q c j) ^ 3 +
      (1 - condGroupEdgeProb params Q c j) * condGroupEdgeProb params Q c j ^ 3)

theorem standardizedBernThirdMoment_def (params : RiskParams) (Q : Finset (Fin params.q))
    (c : (Q → Fin params.K) × (Fin params.d → Fin params.L)) (j : Fin params.d) :
    standardizedBernThirdMoment params Q c j =
      (|invObjectLoadRatio params j - 1| ^ 3 / configStd params Q c ^ 3) *
        (condGroupEdgeProb params Q c j * (1 - condGroupEdgeProb params Q c j) ^ 3 +
          (1 - condGroupEdgeProb params Q c j) * condGroupEdgeProb params Q c j ^ 3) := rfl

theorem standardizedBernThirdMoment_nonneg (params : RiskParams) (Q : Finset (Fin params.q))
    (c : (Q → Fin params.K) × (Fin params.d → Fin params.L)) (j : Fin params.d) :
    0 ≤ standardizedBernThirdMoment params Q c j := by
  unfold standardizedBernThirdMoment
  have hp0 := condGroupEdgeProb_nonneg params Q c j
  have hp1 := condGroupEdgeProb_le_one params Q c j
  have hσ0 : 0 ≤ configStd params Q c := Real.sqrt_nonneg _
  positivity

section ConditionalBernoulliModel

private def bernoulliProdPMF {d : ℕ} (p : Fin d → ℝ) (b : Fin d → Bool) : ℝ :=
  ∏ j : Fin d, bernWeight (p j) (b j)

private lemma bernoulliProdPMF_nonneg {d : ℕ} {p : Fin d → ℝ}
    (hp0 : ∀ j, 0 ≤ p j) (hp1 : ∀ j, p j ≤ 1) (b : Fin d → Bool) :
    0 ≤ bernoulliProdPMF p b :=
  Finset.prod_nonneg fun j _ ↦ bernWeight_nonneg (hp0 j) (hp1 j) (b j)

private lemma sum_bernoulliProdPMF {d : ℕ} (p : Fin d → ℝ) :
    ∑ b : Fin d → Bool, bernoulliProdPMF p b = 1 := by
  unfold bernoulliProdPMF
  rw [← Fintype.prod_sum]
  simp

private def bernoulliProdMeasure {d : ℕ} (p : Fin d → ℝ) : Measure (Fin d → Bool) :=
  Measure.sum fun b : Fin d → Bool ↦ ENNReal.ofReal (bernoulliProdPMF p b) • Measure.dirac b

private lemma isProbabilityMeasure_bernoulliProdMeasure {d : ℕ} {p : Fin d → ℝ}
    (hp0 : ∀ j, 0 ≤ p j) (hp1 : ∀ j, p j ≤ 1) :
    IsProbabilityMeasure (bernoulliProdMeasure p) := by
  constructor
  rw [bernoulliProdMeasure, Measure.sum_apply _ MeasurableSet.univ]
  simp only [smul_apply, Measure.dirac_apply' _ MeasurableSet.univ, Set.indicator_of_mem,
    Set.mem_univ, Pi.one_apply, smul_eq_mul, mul_one, tsum_fintype]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun b _ ↦ bernoulliProdPMF_nonneg hp0 hp1 b),
    sum_bernoulliProdPMF, ENNReal.ofReal_one]

private lemma bernoulliProdMeasure_real_apply {d : ℕ} {p : Fin d → ℝ}
    (hp0 : ∀ j, 0 ≤ p j) (hp1 : ∀ j, p j ≤ 1) (A : Set (Fin d → Bool)) :
    (bernoulliProdMeasure p).real A =
      ∑ b : Fin d → Bool, A.indicator (bernoulliProdPMF p) b := by
  classical
  rw [measureReal_def, bernoulliProdMeasure, Measure.sum_apply _ MeasurableSet.of_discrete]
  simp only [smul_apply, Measure.dirac_apply' _ MeasurableSet.of_discrete,
    Set.indicator_apply, Pi.one_apply, smul_eq_mul, mul_ite, mul_one, mul_zero, tsum_fintype]
  rw [ENNReal.toReal_sum (fun b _ ↦ by split_ifs <;> simp)]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  split_ifs with hb
  · exact ENNReal.toReal_ofReal (bernoulliProdPMF_nonneg hp0 hp1 b)
  · simp

private lemma integral_bernoulliProdMeasure {d : ℕ} {p : Fin d → ℝ}
    (hp0 : ∀ j, 0 ≤ p j) (hp1 : ∀ j, p j ≤ 1) (f : (Fin d → Bool) → ℝ) :
    ∫ b, f b ∂bernoulliProdMeasure p = ∑ b : Fin d → Bool, bernoulliProdPMF p b * f b := by
  have : IsFiniteMeasure
      (Measure.sum fun b ↦ ENNReal.ofReal (bernoulliProdPMF p b) • Measure.dirac b) := by
    rw [← bernoulliProdMeasure]
    have := isProbabilityMeasure_bernoulliProdMeasure hp0 hp1
    infer_instance
  rw [bernoulliProdMeasure, integral_sum_measure Integrable.of_finite]
  simp only [tsum_fintype, integral_smul_measure, integral_dirac,
    ENNReal.toReal_ofReal (bernoulliProdPMF_nonneg hp0 hp1 _), smul_eq_mul]

private lemma marginal_bernoulliProdMeasure {d : ℕ} {p : Fin d → ℝ}
    (j : Fin d) (g : Bool → ℝ) :
    (∑ b : Fin d → Bool, bernoulliProdPMF p b * g (b j)) =
      p j * g true + (1 - p j) * g false := by
  have hrewrite :
      (∑ b : Fin d → Bool, bernoulliProdPMF p b * g (b j)) =
      ∑ b : Fin d → Bool, ∏ k : Fin d,
        if k = j then bernWeight (p k) (b k) * g (b k) else bernWeight (p k) (b k) := by
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    unfold bernoulliProdPMF
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j),
      ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j)]
    have hrest :
        (∏ k ∈ Finset.univ.erase j,
          if k = j then bernWeight (p k) (b k) * g (b k) else bernWeight (p k) (b k)) =
        ∏ k ∈ Finset.univ.erase j, bernWeight (p k) (b k) := by
      refine Finset.prod_congr rfl fun k hk ↦ ?_
      simp [(Finset.mem_erase.mp hk).1]
    simp only [↓reduceIte, hrest]
    ring
  rw [hrewrite, ← Fintype.prod_sum (fun (k : Fin d) (bit : Bool) ↦
    if k = j then bernWeight (p k) bit * g bit else bernWeight (p k) bit),
    Finset.prod_eq_single j]
  · simp [bernWeight_def]
  · intro k _ hk
    simp [hk]
  · intro hmem; exact absurd (Finset.mem_univ _) hmem

private lemma iIndepFun_bernoulliProdMeasure {d : ℕ} {p : Fin d → ℝ}
    (hp0 : ∀ j, 0 ≤ p j) (hp1 : ∀ j, p j ≤ 1) {α : Type*} [MeasurableSpace α]
    (h : Fin d → Bool → α) :
    iIndepFun (fun j (b : Fin d → Bool) ↦ h j (b j)) (bernoulliProdMeasure p) := by
  classical
  rw [iIndepFun_iff_measure_inter_preimage_eq_mul]
  intro S sets _
  have hprod_sets :
      (⋂ j ∈ S, (fun b : Fin d → Bool ↦ h j (b j)) ⁻¹' sets j) =
      {b : Fin d → Bool | ∀ j ∈ S, b j ∈ h j ⁻¹' sets j} := by
    ext b; simp
  have hmeas_lhs :
      (bernoulliProdMeasure p).real (⋂ j ∈ S, (fun b : Fin d → Bool ↦ h j (b j)) ⁻¹' sets j) =
      ∏ j ∈ S, (p j * (if true ∈ h j ⁻¹' sets j then (1 : ℝ) else 0) +
        (1 - p j) * (if false ∈ h j ⁻¹' sets j then (1 : ℝ) else 0)) := by
    rw [hprod_sets, bernoulliProdMeasure_real_apply hp0 hp1]
    simp only [Set.indicator_apply]
    have hrewrite :
        (∑ b : Fin d → Bool,
          if b ∈ {b : Fin d → Bool | ∀ j ∈ S, b j ∈ h j ⁻¹' sets j} then
            bernoulliProdPMF p b else 0) =
        ∑ b : Fin d → Bool, ∏ j : Fin d,
          if j ∈ S then (if b j ∈ h j ⁻¹' sets j then bernWeight (p j) (b j) else 0)
          else bernWeight (p j) (b j) := by
      refine Finset.sum_congr rfl fun b _ ↦ ?_
      split_ifs with hb
      · simp only [bernoulliProdPMF]
        refine Finset.prod_congr (M := ℝ) rfl fun j _ ↦ ?_
        by_cases hj : j ∈ S <;> simp [hj, hb j]
      · have hnot : ¬∀ j ∈ S, b j ∈ h j ⁻¹' sets j := hb
        push Not at hnot
        obtain ⟨j₀, hj₀S, hj₀not⟩ := hnot
        symm
        exact Finset.prod_eq_zero (Finset.mem_univ j₀) (by simp [hj₀S, hj₀not])
    convert hrewrite.trans ?_
    rw [← Fintype.prod_sum (fun (j : Fin d) (bit : Bool) ↦
      if j ∈ S then (if bit ∈ h j ⁻¹' sets j then bernWeight (p j) bit else 0)
      else bernWeight (p j) bit), ← Finset.prod_mul_prod_compl S]
    have hcompl : ∏ j ∈ Sᶜ, (∑ bit : Bool,
        if j ∈ S then (if bit ∈ h j ⁻¹' sets j then bernWeight (p j) bit else 0)
        else bernWeight (p j) bit) = 1 := by
      refine Finset.prod_eq_one fun j hj ↦ ?_
      simp [Finset.mem_compl.mp hj]
    rw [hcompl, mul_one]
    refine Finset.prod_congr rfl fun j hj ↦ ?_
    simp only [hj, ↓reduceIte, Fintype.sum_bool, bernWeight_def]
    by_cases ht : true ∈ h j ⁻¹' sets j <;> by_cases hf : false ∈ h j ⁻¹' sets j <;> simp [ht, hf]
  have hmeas_rhs :
      (∏ j ∈ S, (bernoulliProdMeasure p).real ((fun b : Fin d → Bool ↦ h j (b j)) ⁻¹' sets j)) =
      ∏ j ∈ S, (p j * (if true ∈ h j ⁻¹' sets j then (1 : ℝ) else 0) +
        (1 - p j) * (if false ∈ h j ⁻¹' sets j then (1 : ℝ) else 0)) := by
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    rw [bernoulliProdMeasure_real_apply hp0 hp1]
    simp only [Set.indicator_apply]
    have hsum : (∑ b : Fin d → Bool,
        if b ∈ (fun b : Fin d → Bool ↦ h j (b j)) ⁻¹' sets j then
          bernoulliProdPMF p b else 0) =
        ∑ b : Fin d → Bool,
          bernoulliProdPMF p b * (if b j ∈ h j ⁻¹' sets j then (1 : ℝ) else 0) := by
      refine Finset.sum_congr rfl fun b _ ↦ ?_
      simp only [Set.mem_preimage]
      split_ifs <;> ring
    rw [hsum]
    exact marginal_bernoulliProdMeasure j
      (fun bit ↦ if bit ∈ h j ⁻¹' sets j then (1 : ℝ) else 0)
  have h_eq_real :
      (bernoulliProdMeasure p).real (⋂ j ∈ S, (fun b : Fin d → Bool ↦ h j (b j)) ⁻¹' sets j) =
      ∏ j ∈ S, (bernoulliProdMeasure p).real ((fun b : Fin d → Bool ↦ h j (b j)) ⁻¹' sets j) :=
    hmeas_lhs.trans hmeas_rhs.symm
  have := isProbabilityMeasure_bernoulliProdMeasure hp0 hp1
  rw [← ENNReal.ofReal_toReal (measure_ne_top (bernoulliProdMeasure p) _),
    ← measureReal_def, h_eq_real, ENNReal.ofReal_prod_of_nonneg (fun j _ ↦ measureReal_nonneg)]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  rw [measureReal_def, ENNReal.ofReal_toReal (measure_ne_top (bernoulliProdMeasure p) _)]

private lemma bernThirdMoment_algebra (params : RiskParams) (Q : Finset (Fin params.q))
    (c : (Q → Fin params.K) × (Fin params.d → Fin params.L)) (j : Fin params.d)
    (hvar_pos : 0 < configVar params Q c) :
    condGroupEdgeProb params Q c j *
      |((invObjectLoadRatio params j - 1) * (1 - condGroupEdgeProb params Q c j)) /
        configStd params Q c| ^ 3 +
    (1 - condGroupEdgeProb params Q c j) *
      |((invObjectLoadRatio params j - 1) * (0 - condGroupEdgeProb params Q c j)) /
        configStd params Q c| ^ 3 =
    standardizedBernThirdMoment params Q c j := by
  have hp0 := condGroupEdgeProb_nonneg params Q c j
  have hp1 := condGroupEdgeProb_le_one params Q c j
  have hσ_pos : 0 < configStd params Q c := configStd_pos_of_configVar_pos hvar_pos
  have h1p : |1 - condGroupEdgeProb params Q c j| = 1 - condGroupEdgeProb params Q c j :=
    abs_of_nonneg (sub_nonneg.mpr hp1)
  have hp_abs : |condGroupEdgeProb params Q c j| = condGroupEdgeProb params Q c j :=
    abs_of_nonneg hp0
  have hpos : |((invObjectLoadRatio params j - 1) * (1 - condGroupEdgeProb params Q c j)) /
      configStd params Q c| ^ 3 =
      (|invObjectLoadRatio params j - 1| ^ 3 / configStd params Q c ^ 3) *
        (1 - condGroupEdgeProb params Q c j) ^ 3 := by
    rw [abs_div, abs_mul, h1p, abs_of_pos hσ_pos, div_pow, mul_pow]; ring
  have hneg : |((invObjectLoadRatio params j - 1) * (0 - condGroupEdgeProb params Q c j)) /
      configStd params Q c| ^ 3 =
      (|invObjectLoadRatio params j - 1| ^ 3 / configStd params Q c ^ 3) *
        condGroupEdgeProb params Q c j ^ 3 := by
    rw [zero_sub, abs_div, abs_mul, abs_neg, hp_abs, abs_of_pos hσ_pos, div_pow, mul_pow]; ring
  rw [hpos, hneg, standardizedBernThirdMoment]
  ring

private lemma cond_normal_bound_for_config (params : RiskParams) (Q : Finset (Fin params.q))
    (c : (Q → Fin params.K) × (Fin params.d → Fin params.L))
    (hvar_pos : 0 < configVar params Q c) :
    |(bernoulliProdMeasure (condGroupEdgeProb params Q c)).real
        {b : Fin params.d → Bool |
          (∑ j : Fin params.d, if b j then (1 : ℝ) else 0) /
            (∑ j : Fin params.d, invObjectLoadRatio params j * (if b j then (1 : ℝ) else 0)) < 1} -
      cdf (gaussianReal 0 1) (configMean params Q c / configStd params Q c)| ≤
      (47 / 5 : ℝ) * ∑ j : Fin params.d, standardizedBernThirdMoment params Q c j := by
  let p := condGroupEdgeProb params Q c
  have hp0 : ∀ j, 0 ≤ p j := condGroupEdgeProb_nonneg params Q c
  have hp1 : ∀ j, p j ≤ 1 := condGroupEdgeProb_le_one params Q c
  have : IsProbabilityMeasure (bernoulliProdMeasure p) :=
    isProbabilityMeasure_bernoulliProdMeasure hp0 hp1
  let σ : ℝ := configStd params Q c
  have hσ_pos : 0 < σ := configStd_pos_of_configVar_pos hvar_pos
  have hσ_sq : σ ^ 2 = configVar params Q c := configStd_sq
  let Z : Fin params.d → (Fin params.d → Bool) → ℝ := fun j b ↦
    ((invObjectLoadRatio params j - 1) * ((if b j then (1 : ℝ) else 0) - p j)) / σ
  have hindep : iIndepFun Z (bernoulliProdMeasure p) :=
    iIndepFun_bernoulliProdMeasure hp0 hp1 fun j bit ↦
      ((invObjectLoadRatio params j - 1) * ((if bit then (1 : ℝ) else 0) - p j)) / σ
  have hmeas : ∀ j, Measurable (Z j) := fun _ ↦ Measurable.of_discrete
  have hmean : ∀ j, ∫ b, Z j b ∂bernoulliProdMeasure p = 0 := by
    intro j
    rw [integral_bernoulliProdMeasure hp0 hp1]
    dsimp only [Z]
    rw [marginal_bernoulliProdMeasure j
      (fun bit ↦ ((invObjectLoadRatio params j - 1) * ((if bit then (1 : ℝ) else 0) - p j)) / σ)]
    simp only [↓reduceIte, Bool.false_eq_true]
    field_simp [hσ_pos.ne']
    ring
  have h3 : ∀ j, Integrable (fun b ↦ |Z j b| ^ 3) (bernoulliProdMeasure p) :=
    fun _ ↦ Integrable.of_finite
  have hZ2_eval : ∀ j, ∫ b, Z j b ^ 2 ∂bernoulliProdMeasure p =
      ((invObjectLoadRatio params j - 1) ^ 2 * p j * (1 - p j)) / σ ^ 2 := by
    intro j
    rw [integral_bernoulliProdMeasure hp0 hp1]
    dsimp only [Z]
    rw [marginal_bernoulliProdMeasure j
      (fun bit ↦
        (((invObjectLoadRatio params j - 1) * ((if bit then (1 : ℝ) else 0) - p j)) / σ) ^ 2)]
    simp only [↓reduceIte, Bool.false_eq_true]
    field_simp [hσ_pos.ne']
    ring
  have hvar_sum : ∑ j : Fin params.d, ∫ b, Z j b ^ 2 ∂bernoulliProdMeasure p = 1 := by
    simp_rw [hZ2_eval, ← Finset.sum_div]
    change configVar params Q c / σ ^ 2 = 1
    rw [hσ_sq, div_self hvar_pos.ne']
  have hZ3_eval : ∀ j, ∫ b, |Z j b| ^ 3 ∂bernoulliProdMeasure p =
      standardizedBernThirdMoment params Q c j := by
    intro j
    rw [integral_bernoulliProdMeasure hp0 hp1, marginal_bernoulliProdMeasure j
      (fun bit ↦
        |(invObjectLoadRatio params j - 1) * ((if bit then (1 : ℝ) else 0) - p j) / σ| ^ 3)]
    simpa only [↓reduceIte, Bool.false_eq_true, p, σ] using
      bernThirdMoment_algebra params Q c j hvar_pos
  have hbe := chen_goldstein_shao_berryEsseen_le hindep hmeas hmean h3 hvar_sum
  simp_rw [hZ3_eval] at hbe
  let S : (Fin params.d → Bool) → ℝ := fun b ↦
    ∑ j : Fin params.d, (invObjectLoadRatio params j - 1) * (if b j then (1 : ℝ) else 0)
  let μc : ℝ := configMean params Q c
  let z0 : ℝ := -μc / σ
  have hsumZ_eq : ∀ b, (∑ j : Fin params.d, Z j b) = (S b - μc) / σ := by
    intro b
    dsimp only [Z, S, μc, configMean]
    rw [← Finset.sum_div, ← Finset.sum_sub_distrib]
    congr 1
    refine Finset.sum_congr rfl fun j _ ↦ by ring
  have hstrict_low :
      -((47 / 5 : ℝ) * ∑ j : Fin params.d, standardizedBernThirdMoment params Q c j) ≤
        (bernoulliProdMeasure p).real {b | 0 < S b} - cdf (gaussianReal 0 1) (μc / σ) := by
    have hcompl_S :
        (bernoulliProdMeasure p).real {b | 0 < S b} =
          1 - (bernoulliProdMeasure p).real {b | S b ≤ 0} := by
      have hdisj : Disjoint {b : Fin params.d → Bool | S b ≤ 0} {b | 0 < S b} :=
        Set.disjoint_left.mpr fun _ h1 h2 ↦
          not_lt_of_ge (show S _ ≤ 0 from h1) (show 0 < S _ from h2)
      have hunion : ({b : Fin params.d → Bool | S b ≤ 0} ∪ {b | 0 < S b}) = Set.univ := by
        ext b; simp [le_or_gt]
      have hadd := measureReal_union (μ := bernoulliProdMeasure p) hdisj MeasurableSet.of_discrete
      rw [hunion, probReal_univ] at hadd
      linarith
    have hset_z0 : {b : Fin params.d → Bool | S b ≤ 0} = {b | ∑ j : Fin params.d, Z j b ≤ z0} := by
      ext b
      change S b ≤ 0 ↔ ∑ j : Fin params.d, Z j b ≤ z0
      rw [hsumZ_eq b]
      dsimp only [z0]
      rw [div_le_div_iff_of_pos_right hσ_pos]
      constructor <;> intro h <;> linarith
    have hcdf_symm : cdf (gaussianReal 0 1) (μc / σ) = 1 - cdf (gaussianReal 0 1) z0 := by
      have hneg : z0 = -(μc / σ) := by dsimp only [z0]; ring
      rw [hneg, TauCeti.Probability.cdf_gaussianReal_zero_one_neg]
      ring
    rw [hcompl_S, hset_z0, hcdf_symm]
    have hb0 := (abs_le.mp (hbe z0)).2
    linarith
  have hweak_high :
      (bernoulliProdMeasure p).real {b | 0 ≤ S b} - cdf (gaussianReal 0 1) (μc / σ) ≤
        (47 / 5 : ℝ) * ∑ j : Fin params.d, standardizedBernThirdMoment params Q c j := by
    have hcompl_S :
        (bernoulliProdMeasure p).real {b | 0 ≤ S b} =
          1 - (bernoulliProdMeasure p).real {b | S b < 0} := by
      have hdisj : Disjoint {b : Fin params.d → Bool | S b < 0} {b | 0 ≤ S b} :=
        Set.disjoint_left.mpr fun _ h1 h2 ↦
          not_le_of_gt (show S _ < 0 from h1) (show 0 ≤ S _ from h2)
      have hunion : ({b : Fin params.d → Bool | S b < 0} ∪ {b | 0 ≤ S b}) = Set.univ := by
        ext b; simp [lt_or_ge]
      have hadd := measureReal_union (μ := bernoulliProdMeasure p) hdisj MeasurableSet.of_discrete
      rw [hunion, probReal_univ] at hadd
      linarith
    have hcdf_symm : cdf (gaussianReal 0 1) (μc / σ) = 1 - cdf (gaussianReal 0 1) z0 := by
      have hneg : z0 = -(μc / σ) := by dsimp only [z0]; ring
      rw [hneg, TauCeti.Probability.cdf_gaussianReal_zero_one_neg]
      ring
    let D : ℝ := (47 / 5 : ℝ) * ∑ j : Fin params.d, standardizedBernThirdMoment params Q c j
    let seq : ℕ → ℝ := fun n ↦
      1 - cdf (gaussianReal 0 1) ((-(1 / ((n : ℝ) + 1)) - μc) / σ) + D
    have hle_seq : ∀ n : ℕ, (bernoulliProdMeasure p).real {b | 0 ≤ S b} ≤ seq n := by
      intro n
      let δ : ℝ := 1 / ((n : ℝ) + 1)
      have hδ_pos : 0 < δ := by positivity
      let zn : ℝ := (-δ - μc) / σ
      have hsub_n : {b : Fin params.d → Bool | S b ≤ -δ} ⊆ {b | S b < 0} :=
        fun b hb ↦ lt_of_le_of_lt (show S b ≤ -δ from hb) (neg_lt_zero.mpr hδ_pos)
      have hmono_n : (bernoulliProdMeasure p).real {b | S b ≤ -δ} ≤
          (bernoulliProdMeasure p).real {b | S b < 0} :=
        measureReal_mono hsub_n
      have hset_zn : {b : Fin params.d → Bool | S b ≤ -δ} =
          {b | ∑ j : Fin params.d, Z j b ≤ zn} := by
        ext b
        change S b ≤ -δ ↔ ∑ j : Fin params.d, Z j b ≤ zn
        rw [hsumZ_eq b]
        dsimp only [zn]
        rw [div_le_div_iff_of_pos_right hσ_pos]
        constructor <;> intro h <;> linarith
      have hbn := (abs_le.mp (hbe zn)).1
      rw [← hset_zn] at hbn
      dsimp only [seq, zn, δ, D]
      linarith
    have htend : Filter.Tendsto seq Filter.atTop (nhds (1 - cdf (gaussianReal 0 1) z0 + D)) := by
      have hcont : ContinuousAt (cdf (gaussianReal 0 1)) z0 :=
        (TauCeti.Probability.hasDerivAt_cdf_gaussianReal 0 one_ne_zero z0).continuousAt
      have harg : Filter.Tendsto (fun n : ℕ ↦ (-(1 / ((n : ℝ) + 1)) - μc) / σ)
          Filter.atTop (nhds z0) := by
        have h1 : Filter.Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 1)) Filter.atTop (nhds 0) :=
          tendsto_one_div_add_atTop_nhds_zero_nat
        have h2 : Filter.Tendsto (fun n : ℕ ↦ (-(1 / ((n : ℝ) + 1)) - μc) / σ)
            Filter.atTop (nhds ((-0 - μc) / σ)) :=
          ((h1.neg.sub_const μc).div_const σ)
        simpa [z0] using h2
      exact ((tendsto_const_nhds.sub (hcont.tendsto.comp harg)).add tendsto_const_nhds)
    have hlim : (bernoulliProdMeasure p).real {b | 0 ≤ S b} ≤ 1 - cdf (gaussianReal 0 1) z0 + D :=
      ge_of_tendsto' htend hle_seq
    rw [hcdf_symm]
    dsimp only [D] at hlim
    linarith
  let E_pkt : Set (Fin params.d → Bool) :=
    {b : Fin params.d → Bool |
      (∑ j : Fin params.d, if b j then (1 : ℝ) else 0) /
        (∑ j : Fin params.d, invObjectLoadRatio params j * (if b j then (1 : ℝ) else 0)) < 1}
  have hsub1 : {b : Fin params.d → Bool | 0 < S b} ⊆ E_pkt := by
    intro b hb
    change 0 < S b at hb
    change (∑ j : Fin params.d, if b j then (1 : ℝ) else 0) /
        (∑ j : Fin params.d, invObjectLoadRatio params j * (if b j then (1 : ℝ) else 0)) < 1
    by_cases hall : ∀ j : Fin params.d, b j = false
    · simp [S, hall] at hb
    · push Not at hall
      obtain ⟨j₀, hj₀⟩ := hall
      have hden_pos : 0 < ∑ j : Fin params.d,
          invObjectLoadRatio params j * (if b j then (1 : ℝ) else 0) := by
        have hterm0 : 0 < invObjectLoadRatio params j₀ * (if b j₀ then (1 : ℝ) else 0) := by
          simp [hj₀, invObjectLoadRatio_pos params j₀]
        calc (0 : ℝ) < invObjectLoadRatio params j₀ * (if b j₀ then (1 : ℝ) else 0) := hterm0
          _ ≤ ∑ j : Fin params.d,
              invObjectLoadRatio params j * (if b j then (1 : ℝ) else 0) :=
            Finset.single_le_sum
              (f := fun j : Fin params.d ↦
                invObjectLoadRatio params j * (if b j then (1 : ℝ) else 0))
              (fun j _ ↦ by split_ifs <;> simp [(invObjectLoadRatio_pos params j).le])
              (Finset.mem_univ j₀)
      rw [div_lt_one hden_pos]
      have hdiff : S b = (∑ j : Fin params.d,
          invObjectLoadRatio params j * (if b j then (1 : ℝ) else 0)) -
          (∑ j : Fin params.d, if b j then (1 : ℝ) else 0) := by
        dsimp only [S]
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun j _ ↦ by ring
      linarith
  have hsub2 : E_pkt ⊆ {b : Fin params.d → Bool | 0 ≤ S b} := by
    intro b hb
    change (∑ j : Fin params.d, if b j then (1 : ℝ) else 0) /
        (∑ j : Fin params.d, invObjectLoadRatio params j * (if b j then (1 : ℝ) else 0)) < 1 at hb
    change 0 ≤ S b
    by_cases hall : ∀ j : Fin params.d, b j = false
    · simp [S, hall]
    · push Not at hall
      obtain ⟨j₀, hj₀⟩ := hall
      have hden_pos : 0 < ∑ j : Fin params.d,
          invObjectLoadRatio params j * (if b j then (1 : ℝ) else 0) := by
        have hterm0 : 0 < invObjectLoadRatio params j₀ * (if b j₀ then (1 : ℝ) else 0) := by
          simp [hj₀, invObjectLoadRatio_pos params j₀]
        calc (0 : ℝ) < invObjectLoadRatio params j₀ * (if b j₀ then (1 : ℝ) else 0) := hterm0
          _ ≤ ∑ j : Fin params.d,
              invObjectLoadRatio params j * (if b j then (1 : ℝ) else 0) :=
            Finset.single_le_sum
              (f := fun j : Fin params.d ↦
                invObjectLoadRatio params j * (if b j then (1 : ℝ) else 0))
              (fun j _ ↦ by split_ifs <;> simp [(invObjectLoadRatio_pos params j).le])
              (Finset.mem_univ j₀)
      rw [div_lt_one hden_pos] at hb
      have hdiff : S b = (∑ j : Fin params.d,
          invObjectLoadRatio params j * (if b j then (1 : ℝ) else 0)) -
          (∑ j : Fin params.d, if b j then (1 : ℝ) else 0) := by
        dsimp only [S]
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun j _ ↦ by ring
      linarith
  have hm1 : (bernoulliProdMeasure p).real {b | 0 < S b} ≤ (bernoulliProdMeasure p).real E_pkt :=
    measureReal_mono hsub1
  have hm2 : (bernoulliProdMeasure p).real E_pkt ≤ (bernoulliProdMeasure p).real {b | 0 ≤ S b} :=
    measureReal_mono hsub2
  have hlow : -((47 / 5 : ℝ) * ∑ j : Fin params.d, standardizedBernThirdMoment params Q c j) ≤
      (bernoulliProdMeasure p).real E_pkt - cdf (gaussianReal 0 1) (μc / σ) :=
    le_trans hstrict_low (sub_le_sub_right hm1 _)
  have hhigh : (bernoulliProdMeasure p).real E_pkt - cdf (gaussianReal 0 1) (μc / σ) ≤
      (47 / 5 : ℝ) * ∑ j : Fin params.d, standardizedBernThirdMoment params Q c j :=
    le_trans (sub_le_sub_right hm2 _) hweak_high
  exact abs_le.mpr ⟨hlow, hhigh⟩

end ConditionalBernoulliModel

/-- For every type configuration `c` with `0 < ℙ(C^Q = c)` and `0 < σ^2(c)`, the conditional
third absolute moment of `Z_j(c) = (ξ_j - 1)(I_j - p(c_j)) / σ(c)` given `C^Q = c` equals
`standardizedBernThirdMoment params Q c j` (`explain_phase_transition.tex`, line 209). -/
theorem cond_integral_abs_standardizedGroupEdge_cube_eq (params : RiskParams)
    (Q : Finset (Fin params.q))
    (c : (Q → Fin params.K) × (Fin params.d → Fin params.L)) (j : Fin params.d)
    (hc_pos : 0 < typeConfigQProb params Q c) (hvar_pos : 0 < configVar params Q c) :
    ∫ ω, |standardizedGroupEdge params Q c j ω| ^ 3
      ∂(sbmJointMeasure params)[|{ω : SBMOmega params | typeConfigQ Q ω = c}] =
      standardizedBernThirdMoment params Q c j := by
  let s : Set (SBMOmega params) := {ω : SBMOmega params | typeConfigQ Q ω = c}
  let g : Bool → ℝ := fun bit ↦
    |((invObjectLoadRatio params j - 1) *
      ((if bit then (1 : ℝ) else 0) - condGroupEdgeProb params Q c j)) /
        configStd params Q c| ^ 3
  have hint :
      ∫ ω, s.indicator (fun ω ↦ |standardizedGroupEdge params Q c j ω| ^ 3) ω
        ∂sbmJointMeasure params =
      ∑ ω : SBMOmega params,
        sbmJointPMF params ω *
          s.indicator (fun ω ↦ |standardizedGroupEdge params Q c j ω| ^ 3) ω := by
    rw [integral_fintype Integrable.of_finite]
    refine Finset.sum_congr rfl fun ω _ ↦ ?_
    rw [sbmJointMeasure_real_apply, smul_eq_mul]
    simp [Set.indicator_apply]
  have hsum :
      (∑ ω : SBMOmega params,
        sbmJointPMF params ω *
          s.indicator (fun ω ↦ |standardizedGroupEdge params Q c j ω| ^ 3) ω) =
      ∑ b : Fin params.d → Bool,
        g (b j) * (sbmJointMeasure params).real
          {ω : SBMOmega params |
            typeConfigQ Q ω = c ∧ ∀ k, (∃ i ∈ Q, ω.2.2 i k = true) ↔ b k = true} := by
    simp_rw [sbmJointMeasure_real_apply, Finset.mul_sum, Set.indicator_apply, Set.mem_ofPred]
    rw [Finset.sum_comm]
    refine Finset.sum_congr (M := ℝ) rfl fun ω _ ↦ ?_
    let bω : Fin params.d → Bool := fun k ↦ decide (∃ i ∈ Q, ω.2.2 i k = true)
    rw [Finset.sum_eq_single bω]
    · have hbω_iff : ∀ k : Fin params.d, (∃ i ∈ Q, ω.2.2 i k = true) ↔ bω k = true :=
        fun k ↦ by simp [bω]
      by_cases hc : typeConfigQ Q ω = c
      · have hge : groupEdgeInd Q ω.2.2 j = if bω j then (1 : ℝ) else 0 := by
          by_cases h1 : ∃ i ∈ Q, ω.2.2 i j = true <;> simp [bω, groupEdgeInd_def, h1]
        have hmem : ω ∈ s := hc
        simp only [hmem, hc, true_and, hbω_iff, implies_true, ↓reduceIte,
          standardizedGroupEdge_def, hge, g]
        ring
      · have hmem : ω ∉ s := hc
        simp [hmem, hc]
    · intro b _ hb
      split_ifs with h1
      · exfalso; apply hb; ext k; simp [bω, h1.2 k]
      · simp
    · intro hmem; exact absurd (Finset.mem_univ _) hmem
  have hcond :
      ∫ ω, |standardizedGroupEdge params Q c j ω| ^ 3 ∂(sbmJointMeasure params)[|s] =
        (typeConfigQProb params Q c)⁻¹ *
          ∑ ω : SBMOmega params,
            sbmJointPMF params ω *
              s.indicator (fun ω ↦ |standardizedGroupEdge params Q c j ω| ^ 3) ω := by
    rw [ProbabilityTheory.cond, integral_smul_measure, smul_eq_mul, ENNReal.toReal_inv,
      ← measureReal_def, sbm_prob_typeConfigQ, ← integral_indicator MeasurableSet.of_discrete, hint]
  rw [hcond, hsum]
  simp_rw [sbm_prob_typeConfigQ_and_groupEdges]
  have hfactor :
      (∑ b : Fin params.d → Bool,
        g (b j) * (typeConfigQProb params Q c *
          ∏ k : Fin params.d, bernWeight (condGroupEdgeProb params Q c k) (b k))) =
      typeConfigQProb params Q c *
        ∑ b : Fin params.d → Bool,
          bernoulliProdPMF (condGroupEdgeProb params Q c) b * g (b j) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    simp only [bernoulliProdPMF]
    ring
  rw [hfactor, inv_mul_cancel_left₀ hc_pos.ne', marginal_bernoulliProdMeasure j g]
  simpa only [g, ↓reduceIte, Bool.false_eq_true] using
    bernThirdMoment_algebra params Q c j hvar_pos

/-- **Theorem 3.1** (``, `\eqref{thebound}`): under the stochastic block
model with `σ^2(c) > 0` for every type configuration `c` of `C^Q`,
`|ℙ(P^Q < 1) - ℙ(N > 0)| ≤ 9.4 * ∑_c ℙ(C^Q = c) ∑_{j=1}^d 𝔼[|Z_j(c)|^3]`. -/
theorem abs_prob_networkPKParam_lt_one_sub_normalMixture_le (params : RiskParams)
    (Q : Finset (Fin params.q))
    (hvar_pos : ∀ c : (Q → Fin params.K) × (Fin params.d → Fin params.L),
      0 < configVar params Q c) :
    |(sbmJointMeasure params).real
        {ω : SBMOmega params | networkPKParam params Q ω.2.2 < 1} -
      normalMixturePosProb params Q| ≤
      (47 / 5 : ℝ) *
        ∑ c : (Q → Fin params.K) × (Fin params.d → Fin params.L),
          typeConfigQProb params Q c *
            ∑ j : Fin params.d, standardizedBernThirdMoment params Q c j := by
  have hpart :
      (sbmJointMeasure params).real
        {ω : SBMOmega params | networkPKParam params Q ω.2.2 < 1} =
      ∑ c : (Q → Fin params.K) × (Fin params.d → Fin params.L),
        typeConfigQProb params Q c *
          (bernoulliProdMeasure (condGroupEdgeProb params Q c)).real
            {b : Fin params.d → Bool |
              (∑ j : Fin params.d, if b j then (1 : ℝ) else 0) /
                (∑ j : Fin params.d,
                  invObjectLoadRatio params j * (if b j then (1 : ℝ) else 0)) < 1} := by
    have hsplit_c :
        (sbmJointMeasure params).real
          {ω : SBMOmega params | networkPKParam params Q ω.2.2 < 1} =
        ∑ c : (Q → Fin params.K) × (Fin params.d → Fin params.L),
          ∑ b : Fin params.d → Bool,
            if (∑ j : Fin params.d, if b j then (1 : ℝ) else 0) /
                (∑ j : Fin params.d,
                  invObjectLoadRatio params j * (if b j then (1 : ℝ) else 0)) < 1 then
              (sbmJointMeasure params).real
                {ω : SBMOmega params |
                  typeConfigQ Q ω = c ∧ ∀ j, (∃ i ∈ Q, ω.2.2 i j = true) ↔ b j = true}
            else 0 := by
      simp_rw [sbmJointMeasure_real_apply, Set.indicator_apply, Set.mem_ofPred]
      have hpush : ∀ (P : Prop) [Decidable P] (f : SBMOmega params → ℝ),
          (if P then ∑ ω, f ω else 0) = ∑ ω, if P then f ω else 0 := by
        intro P _ f; split_ifs <;> simp
      simp_rw [hpush]
      conv_rhs => rw [Finset.sum_comm]
      conv_rhs => enter [2, b]; rw [Finset.sum_comm]
      conv_rhs => rw [Finset.sum_comm]
      refine Finset.sum_congr (M := ℝ) rfl fun ω _ ↦ ?_
      let bω : Fin params.d → Bool := fun j ↦ decide (∃ i ∈ Q, ω.2.2 i j = true)
      rw [Finset.sum_eq_single bω]
      · rw [Finset.sum_eq_single (typeConfigQ Q ω)]
        · have hb_eq : ∀ j : Fin params.d,
              (if bω j then (1 : ℝ) else 0) = groupEdgeInd Q ω.2.2 j := by
            intro j
            by_cases h1 : ∃ i ∈ Q, ω.2.2 i j = true
            · simp [bω, groupEdgeInd_def, h1]
            · simp [bω, groupEdgeInd_def, h1]
          have hpk : networkPKParam params Q ω.2.2 =
              (∑ j : Fin params.d, if bω j then (1 : ℝ) else 0) /
                (∑ j : Fin params.d,
                  invObjectLoadRatio params j * (if bω j then (1 : ℝ) else 0)) := by
            rw [networkPKParam_eq_sum_invObjectLoadRatio]
            congr 1 <;> refine Finset.sum_congr rfl fun j _ ↦ ?_
            · exact (hb_eq j).symm
            · rw [hb_eq j]
          rw [hpk]
          have hbω_iff : ∀ j : Fin params.d, (∃ i ∈ Q, ω.2.2 i j = true) ↔ bω j = true :=
            fun j ↦ by simp [bω]
          by_cases hcond :
              (∑ j : Fin params.d, if bω j then (1 : ℝ) else 0) /
                (∑ j : Fin params.d,
                  invObjectLoadRatio params j * (if bω j then (1 : ℝ) else 0)) < 1
          · simp only [hcond, true_and, hbω_iff, implies_true, ↓reduceIte]
          · simp only [hcond, ↓reduceIte]
        · intro c _ hc
          split_ifs with h1 h2
          · exact absurd h2.1 hc.symm
          · rfl
          · rfl
        · intro hmem; exact absurd (Finset.mem_univ _) hmem
      · intro b _ hb
        refine Finset.sum_eq_zero fun c _ ↦ ?_
        split_ifs with h1 h2
        · exfalso; apply hb; ext j; simp [bω, h2.2 j]
        · rfl
        · rfl
      · intro hmem; exact absurd (Finset.mem_univ _) hmem
    rw [hsplit_c]
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    have hp0 := condGroupEdgeProb_nonneg params Q c
    have hp1 := condGroupEdgeProb_le_one params Q c
    rw [bernoulliProdMeasure_real_apply hp0 hp1, Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    simp only [sbm_prob_typeConfigQ_and_groupEdges, bernoulliProdPMF, Set.indicator_apply,
      Set.mem_ofPred]
    split_ifs <;> ring
  rw [hpart, normalMixturePosProb_eq_sum_cdf params Q hvar_pos, ← Finset.sum_sub_distrib,
    Finset.mul_sum]
  calc |∑ c : (Q → Fin params.K) × (Fin params.d → Fin params.L),
        (typeConfigQProb params Q c *
          (bernoulliProdMeasure (condGroupEdgeProb params Q c)).real
            {b : Fin params.d → Bool |
              (∑ j : Fin params.d, if b j then (1 : ℝ) else 0) /
                (∑ j : Fin params.d,
                  invObjectLoadRatio params j * (if b j then (1 : ℝ) else 0)) < 1} -
          typeConfigQProb params Q c *
            cdf (gaussianReal 0 1) (configMean params Q c / configStd params Q c))|
      ≤ ∑ c : (Q → Fin params.K) × (Fin params.d → Fin params.L),
          |typeConfigQProb params Q c *
            (bernoulliProdMeasure (condGroupEdgeProb params Q c)).real
              {b : Fin params.d → Bool |
                (∑ j : Fin params.d, if b j then (1 : ℝ) else 0) /
                  (∑ j : Fin params.d,
                    invObjectLoadRatio params j * (if b j then (1 : ℝ) else 0)) < 1} -
            typeConfigQProb params Q c *
              cdf (gaussianReal 0 1) (configMean params Q c / configStd params Q c)| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ c : (Q → Fin params.K) × (Fin params.d → Fin params.L),
          (47 / 5 : ℝ) *
            (typeConfigQProb params Q c *
              ∑ j : Fin params.d, standardizedBernThirdMoment params Q c j) := by
        refine Finset.sum_le_sum fun c _ ↦ ?_
        rw [← mul_sub, abs_mul, abs_of_nonneg (typeConfigQProb_nonneg params Q c)]
        have hstep := cond_normal_bound_for_config params Q c (hvar_pos c)
        calc typeConfigQProb params Q c *
              |(bernoulliProdMeasure (condGroupEdgeProb params Q c)).real _ -
                cdf (gaussianReal 0 1) (configMean params Q c / configStd params Q c)|
            ≤ typeConfigQProb params Q c *
                ((47 / 5 : ℝ) * ∑ j : Fin params.d, standardizedBernThirdMoment params Q c j) :=
              mul_le_mul_of_nonneg_left hstep (typeConfigQProb_nonneg params Q c)
          _ = (47 / 5 : ℝ) *
                (typeConfigQProb params Q c *
                  ∑ j : Fin params.d, standardizedBernThirdMoment params Q c j) := by ring

/-- **Theorem 3.1 (conditional-expectation form)** (``, `\eqref{thebound}`):
under the stochastic block model with `σ^2(c) > 0` for every type configuration `c` of `C^Q`,
`|ℙ(P^Q < 1) - ℙ(N > 0)| ≤ 9.4 * ∑_c ℙ(C^Q = c) ∑_{j=1}^d 𝔼[|Z_j(c)|^3 | C^Q = c]`. -/
theorem abs_prob_networkPKParam_lt_one_sub_normalMixture_le_cond (params : RiskParams)
    (Q : Finset (Fin params.q))
    (hvar_pos : ∀ c : (Q → Fin params.K) × (Fin params.d → Fin params.L),
      0 < configVar params Q c) :
    |(sbmJointMeasure params).real
        {ω : SBMOmega params | networkPKParam params Q ω.2.2 < 1} -
      normalMixturePosProb params Q| ≤
      (47 / 5 : ℝ) *
        ∑ c : (Q → Fin params.K) × (Fin params.d → Fin params.L),
          typeConfigQProb params Q c *
            ∑ j : Fin params.d,
              ∫ ω, |standardizedGroupEdge params Q c j ω| ^ 3
                ∂(sbmJointMeasure params)[|{ω : SBMOmega params | typeConfigQ Q ω = c}] := by
  have hrhs :
      (∑ c : (Q → Fin params.K) × (Fin params.d → Fin params.L),
        typeConfigQProb params Q c *
          ∑ j : Fin params.d, standardizedBernThirdMoment params Q c j) =
      ∑ c : (Q → Fin params.K) × (Fin params.d → Fin params.L),
        typeConfigQProb params Q c *
          ∑ j : Fin params.d,
            ∫ ω, |standardizedGroupEdge params Q c j ω| ^ 3
              ∂(sbmJointMeasure params)[|{ω : SBMOmega params | typeConfigQ Q ω = c}] := by
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    rcases eq_or_lt_of_le (typeConfigQProb_nonneg params Q c) with hc0 | hc_pos
    · simp [← hc0]
    · congr 1
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      exact (cond_integral_abs_standardizedGroupEdge_cube_eq params Q c j hc_pos (hvar_pos c)).symm
  rw [← hrhs]
  exact abs_prob_networkPKParam_lt_one_sub_normalMixture_le params Q hvar_pos

/-- **Boundary example for `{P^Q < 1}` vs `{∑_j (ξ_j - 1) I_j ≥ 0}`**
(`explain_phase_transition.tex`, line 23): for `q = 1, d = 2, Q = {0}, p = 1/2, λ = 1, μ = (1, 1),
c = (1/2, 3/2)` (so `ξ = (1/2, 3/2)`), `ℙ(P^Q < 1) = 1/2` whereas
`ℙ(∑_{j=1}^2 (ξ_j - 1) I_j ≥ 0) = 3/4` because the configuration `(I_0, I_1) = (1, 1)` yields
`P^Q = 1` and `∑_j (ξ_j - 1) I_j = 0`. -/
theorem boundary_networkPKParam_lt_one_ne_sum_nonneg :
    ∃ (params : RiskParams) (Q : Finset (Fin params.q)),
      Q.Nonempty ∧
      (sbmJointMeasure params).real
        {ω : SBMOmega params | networkPKParam params Q ω.2.2 < 1} = 1 / 2 ∧
      (sbmJointMeasure params).real
        {ω : SBMOmega params |
          0 ≤ ∑ j : Fin params.d, (invObjectLoadRatio params j - 1) * groupEdgeInd Q ω.2.2 j} =
        3 / 4 := by
  let params : RiskParams := {
    q := 1
    d := 2
    K := 1
    L := 1
    lam := 1
    hlam := zero_lt_one
    c := ![1 / 2, 3 / 2]
    hc := fun j ↦ by fin_cases j <;> norm_num
    mu := ![1, 1]
    hmu := fun j ↦ by fin_cases j <;> norm_num
    w := ![1]
    hw_nonneg := fun k ↦ by fin_cases k; norm_num
    hw_sum := by simp
    v := ![1]
    hv_nonneg := fun l ↦ by fin_cases l; norm_num
    hv_sum := by simp
    p := fun _ _ ↦ 1 / 2
    hp_nonneg := fun _ _ ↦ by norm_num
    hp_le_one := fun _ _ ↦ by norm_num
  }
  have hsum_g4 (f : (Fin 1 → Fin 2 → Bool) → ℝ) :
      (∑ g : Fin 1 → Fin 2 → Bool, f g) =
        (f (fun _ ↦ ![true, true]) + f (fun _ ↦ ![true, false])) +
        (f (fun _ ↦ ![false, true]) + f (fun _ ↦ ![false, false])) := by
    rw [← (Equiv.piUnique (fun _ : Fin 1 ↦ Fin 2 → Bool)).symm.sum_comp,
      ← (piFinTwoEquiv (fun _ ↦ Bool)).symm.sum_comp, Fintype.sum_prod_type]
    simp only [Fintype.sum_bool]
    refine congr_arg₂ (· + ·) (congr_arg₂ (· + ·) ?_ ?_) (congr_arg₂ (· + ·) ?_ ?_) <;>
      apply congr_arg f <;> ext i j <;> fin_cases i <;> fin_cases j <;> rfl
  have hpk_eval (b0 b1 : Bool) :
      networkPKParam params {0} (fun _ ↦ ![b0, b1]) =
        ((if b0 then (1 : ℝ) else 0) + (if b1 then (1 : ℝ) else 0)) /
          ((if b0 then (1 / 2 : ℝ) else 0) + (if b1 then (3 / 2 : ℝ) else 0)) := by
    rw [networkPKParam_eq_sum_invObjectLoadRatio]
    simp only [groupEdgeInd_def, Finset.mem_singleton, exists_eq_left,
      Matrix.cons_val_zero, Matrix.cons_val_one, Fin.sum_univ_two, invObjectLoadRatio_def, params]
    cases b0 <;> cases b1 <;> norm_num
  have hlin_eval (b0 b1 : Bool) :
      (∑ j : Fin 2,
        (invObjectLoadRatio params j - 1) *
          groupEdgeInd ({0} : Finset (Fin 1)) (fun _ ↦ ![b0, b1]) j) =
        (1 / 2 - 1) * (if b0 then (1 : ℝ) else 0) +
          (3 / 2 - 1) * (if b1 then (1 : ℝ) else 0) := by
    simp [Fin.sum_univ_two, groupEdgeInd_def, invObjectLoadRatio_def, params]
  refine ⟨params, {0}, Finset.singleton_nonempty 0, ?_, ?_⟩
  · rw [sbmJointMeasure_real_apply]
    have hsum : (∑ ω : SBMOmega params,
        {ω : SBMOmega params | networkPKParam params {0} ω.2.2 < 1}.indicator
          (sbmJointPMF params) ω) =
        ∑ g : Fin 1 → Fin 2 → Bool,
          if networkPKParam params {0} g < 1 then
            bernWeight (1 / 2) (g 0 0) * bernWeight (1 / 2) (g 0 1)
          else 0 := by
      rw [Fintype.sum_prod_type (α₁ := Fin params.q → Fin params.K)]
      simp_rw [Fintype.sum_prod_type (α₁ := Fin params.d → Fin params.L)]
      rw [Fintype.sum_unique, Fintype.sum_unique]
      refine Finset.sum_congr (M := ℝ) rfl fun g _ ↦ ?_
      simp [sbmJointPMF_def, params, Fin.prod_univ_two, Set.indicator_apply]
    rw [hsum, hsum_g4, hpk_eval true true, hpk_eval true false,
      hpk_eval false true, hpk_eval false false]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, ↓reduceIte,
      Bool.false_eq_true, bernWeight_def]
    norm_num
  · rw [sbmJointMeasure_real_apply]
    have hsum : (∑ ω : SBMOmega params,
        {ω : SBMOmega params |
          0 ≤ ∑ j : Fin params.d,
            (invObjectLoadRatio params j - 1) * groupEdgeInd {0} ω.2.2 j}.indicator
          (sbmJointPMF params) ω) =
        ∑ g : Fin 1 → Fin 2 → Bool,
          if 0 ≤ ∑ j : Fin 2, (invObjectLoadRatio params j - 1) * groupEdgeInd {0} g j then
            bernWeight (1 / 2) (g 0 0) * bernWeight (1 / 2) (g 0 1)
          else 0 := by
      rw [Fintype.sum_prod_type (α₁ := Fin params.q → Fin params.K)]
      simp_rw [Fintype.sum_prod_type (α₁ := Fin params.d → Fin params.L)]
      rw [Fintype.sum_unique, Fintype.sum_unique]
      refine Finset.sum_congr (M := ℝ) rfl fun g _ ↦ ?_
      simp [sbmJointPMF_def, params, Fin.prod_univ_two, Set.indicator_apply]
    rw [hsum, hsum_g4, hlin_eval true true, hlin_eval true false,
      hlin_eval false true, hlin_eval false false]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, ↓reduceIte,
      Bool.false_eq_true, bernWeight_def]
    norm_num

end Papers.arxiv_2104_05041

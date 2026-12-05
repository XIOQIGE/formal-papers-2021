module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
   Emad-Eldin A. A. Aly and Nadjib Bouzar, "Stationary underdispersed INAR(1) models based on the
   backward approach", arXiv:2103.10471 (v1), https://arxiv.org/abs/2103.10471. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md. -/

public import Papers.arxiv_2103_10471.BernoulliModel

import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.Summable
import TauCeti.Analysis.SpecialFunctions.Log.NegLogOneSub
import TauCeti.MeasureTheory.Function.L1Space.Integrable

/-!
# Stationary INAR(1) Models with Poissonian Binomial and Heine Innovations

Formalization of Sections 6–7 and the Appendix Remark (`main.tex` lines 1024–1464, 1776–1787) of
Emad-Eldin A. A. Aly and Nadjib Bouzar, *Stationary underdispersed INAR(1) models based on the
backward approach* (`arXiv:2103.10471v1`), under standard Lean axioms:

- **Section 6 (`\label{Po_Bin1}`–`\label{cum_P0_Bin}`, lines 1032–1220)**: `convPrefix`, Theorem 7
  series/exponential PGFs, component PMF factorization, 1-step and `k`-step transitions, moments,
  dispersion index, strict underdispersion, `poBinLogPGF`, higher derivatives, factorial moments,
  raw moments, FCGF expansion on `|t| < c⁻¹`, factorial cumulants, cumulants, and counterexample
  to printed `q^n`/`q^{2n}` in lines 1120–1133.
- **Section 7 (`\label{B_inequal}`–`\label{facmom_mom}`, lines 1267–1464)**: `heineBetaPowerSum`,
  `\label{B_inequal}`, Theorem 8 PGFs, component PMFs, `k`-step transitions, mean, true variance,
  dispersion, underdispersion, FCGF expansion on `|t| < (heineBeta lam q 0)⁻¹`, cumulants,
  moments, and counterexamples to `(1 - α)^l` (line 1405), missing `+\alpha \mu_\varepsilon`
  in `\sigma_X^2` (line 1416), FCGF convergence everywhere (line 1435), and `p^j` in
  `\label{cumfaccum}` (line 1446).
- **Appendix Remark (lines 1776–1787)**: Kemp's Poissonian Binomial factorial moments and
  cumulants.
-/

public section

namespace Papers.arxiv_2103_10471
open Filter Finset MeasureTheory ProbabilityTheory TauCeti.Probability
open scoped ContDiff ENNReal NNReal ProbabilityTheory Topology unitInterval
/-! ### Finite iterated convolutions, power-series helpers, and Bernoulli laws -/
section Helpers
/-- Finite iterated additive convolution `μ 0 ∗ μ 1 ∗ ⋯ ∗ μ (n - 1)` on `ℕ`. -/
noncomputable def convPrefix (μ : ℕ → Measure ℕ) : ℕ → Measure ℕ
  | 0 => Measure.dirac 0
  | n + 1 => convPrefix μ n ∗ μ n
@[simp, grind =]
theorem convPrefix_zero (μ : ℕ → Measure ℕ) : convPrefix μ 0 = Measure.dirac 0 := by rw [convPrefix]
@[simp, grind =]
theorem convPrefix_succ (μ : ℕ → Measure ℕ) (n : ℕ) :
    convPrefix μ (n + 1) = convPrefix μ n ∗ μ n := by rw [convPrefix]
/-- `convPrefix μ n` is a probability measure whenever each `μ k` (`k < n`) is. -/
theorem isProbabilityMeasure_convPrefix {μ : ℕ → Measure ℕ} {n : ℕ}
    (hμ : ∀ k < n, IsProbabilityMeasure (μ k)) : IsProbabilityMeasure (convPrefix μ n) := by
  induction n with
  | zero => rw [convPrefix_zero]; infer_instance
  | succ n ih =>
    have _ := ih fun k hk ↦ hμ k (Nat.lt_succ_of_lt hk); have _ := hμ n (Nat.lt_succ_self n)
    rw [convPrefix_succ]; infer_instance
/-- PGF of a finite convolution `convPrefix μ n` on `[-1, 1]`. -/
theorem pgf_convPrefix {μ : ℕ → Measure ℕ} {n : ℕ}
    (hμ : ∀ k < n, IsProbabilityMeasure (μ k)) {z : ℝ} (hz : |z| ≤ 1) :
    pgf id (convPrefix μ n) z = ∏ j ∈ Finset.range n, pgf id (μ j) z := by
  induction n with
  | zero => simp [pgf_def]
  | succ n ih =>
    have hμ' := fun k hk ↦ hμ k (Nat.lt_succ_of_lt hk)
    have _ := isProbabilityMeasure_convPrefix hμ'; have _ := hμ n (Nat.lt_succ_self n)
    rw [convPrefix_succ, Measure.pgf_conv_of_abs_le_one _ _ hz, ih hμ', Finset.prod_range_succ]
/-- `convPrefix` preserves finite `r`-th polynomial moments on `ℕ`. -/
theorem integrable_pow_natCast_convPrefix {μ : ℕ → Measure ℕ} {n r : ℕ}
    (hfin : ∀ k < n, IsProbabilityMeasure (μ k))
    (hμ : ∀ k < n, Integrable (fun x : ℕ ↦ (x : ℝ) ^ r) (μ k)) :
    Integrable (fun x : ℕ ↦ (x : ℝ) ^ r) (convPrefix μ n) := by
  induction n with
  | zero => rw [convPrefix_zero]; exact integrable_dirac (by norm_num)
  | succ n ih =>
    have hfin' := fun k hk ↦ hfin k (Nat.lt_succ_of_lt hk)
    have _ := isProbabilityMeasure_convPrefix hfin'; have _ := hfin n (Nat.lt_succ_self n)
    rw [convPrefix_succ]; exact integrable_pow_natCast_conv
      (ih hfin' fun k hk ↦ hμ k (Nat.lt_succ_of_lt hk)) (hμ n (Nat.lt_succ_self n))
/-- `kStepInnovationLaw α μ k` equals `convPrefix (fun i ↦ (binomialThinKernel (α ^ i)) ∘ₘ μ) k`.
-/
theorem kStepInnovationLaw_eq_convPrefix (α : ℝ) (μ : Measure ℕ) (k : ℕ) :
    kStepInnovationLaw α μ k = convPrefix (fun i ↦ (binomialThinKernel (α ^ i)) ∘ₘ μ) k := by
  induction k with
  | zero => simp [convPrefix_zero]
  | succ k ih => rw [kStepInnovationLaw_succ, convPrefix_succ, ih]
private lemma cumulant_convPrefix (κ : Measure ℕ → ℕ → ℝ) (h0 : ∀ r, κ (Measure.dirac 0) r = 0)
    (hconv : ∀ {μ₁ μ₂ : Measure ℕ} {r : ℕ}, [IsProbabilityMeasure μ₁] → [IsProbabilityMeasure μ₂] →
      Integrable (fun x : ℕ ↦ (x : ℝ) ^ r) μ₁ → Integrable (fun x : ℕ ↦ (x : ℝ) ^ r) μ₂ →
      κ (μ₁ ∗ μ₂) r = κ μ₁ r + κ μ₂ r)
    {μ : ℕ → Measure ℕ} {n r : ℕ} (hprob : ∀ k < n, IsProbabilityMeasure (μ k))
    (hμ : ∀ k < n, Integrable (fun x : ℕ ↦ (x : ℝ) ^ r) (μ k)) :
    κ (convPrefix μ n) r = ∑ k ∈ Finset.range n, κ (μ k) r := by
  induction n with
  | zero => simp [convPrefix_zero, h0]
  | succ n ih =>
    have hprob' := fun k hk ↦ hprob k (Nat.lt_succ_of_lt hk)
    have _ := isProbabilityMeasure_convPrefix hprob'; have _ := hprob n (Nat.lt_succ_self n)
    rw [convPrefix_succ, hconv (integrable_pow_natCast_convPrefix hprob'
        fun k hk ↦ hμ k (Nat.lt_succ_of_lt hk)) (hμ n (Nat.lt_succ_self n)),
      ih hprob' fun k hk ↦ hμ k (Nat.lt_succ_of_lt hk), Finset.sum_range_succ]
/-- Additivity of `factorialCumulant` under `convPrefix`. -/
theorem factorialCumulant_convPrefix {μ : ℕ → Measure ℕ} {n r : ℕ}
    (hprob : ∀ k < n, IsProbabilityMeasure (μ k))
    (hμ : ∀ k < n, Integrable (fun x : ℕ ↦ (x : ℝ) ^ r) (μ k)) :
    factorialCumulant (convPrefix μ n) r = ∑ k ∈ Finset.range n, factorialCumulant (μ k) r :=
  cumulant_convPrefix factorialCumulant (fun _ ↦ by simp) factorialCumulant_conv hprob hμ
/-- Additivity of `countCumulant` under `convPrefix`. -/
theorem countCumulant_convPrefix {μ : ℕ → Measure ℕ} {n r : ℕ}
    (hprob : ∀ k < n, IsProbabilityMeasure (μ k))
    (hμ : ∀ k < n, Integrable (fun x : ℕ ↦ (x : ℝ) ^ r) (μ k)) :
    countCumulant (convPrefix μ n) r = ∑ k ∈ Finset.range n, countCumulant (μ k) r :=
  cumulant_convPrefix countCumulant (fun _ ↦ by simp) countCumulant_conv hprob hμ
/-- Additivity of `countMean` under `convPrefix`. -/
theorem countMean_convPrefix {μ : ℕ → Measure ℕ} {n : ℕ}
    (hprob : ∀ k < n, IsProbabilityMeasure (μ k))
    (hμ : ∀ k < n, Integrable (fun x : ℕ ↦ (x : ℝ)) (μ k)) :
    countMean (convPrefix μ n) = ∑ k ∈ Finset.range n, countMean (μ k) := by
  have _ := isProbabilityMeasure_convPrefix hprob
  have hμ1 : ∀ k < n, Integrable (fun x : ℕ ↦ (x : ℝ) ^ 1) (μ k) := by simpa [pow_one] using hμ
  rw [countMean_eq_countCumulant_one
      (by simpa [pow_one] using integrable_pow_natCast_convPrefix hprob hμ1),
    countCumulant_convPrefix hprob hμ1]
  refine Finset.sum_congr rfl fun k hk ↦ ?_; have _ := hprob k (Finset.mem_range.mp hk)
  exact (countMean_eq_countCumulant_one (hμ k (Finset.mem_range.mp hk))).symm
/-- Additivity of `countVariance` under `convPrefix`. -/
theorem countVariance_convPrefix {μ : ℕ → Measure ℕ} {n : ℕ}
    (hprob : ∀ k < n, IsProbabilityMeasure (μ k))
    (hμ : ∀ k < n, Integrable (fun x : ℕ ↦ (x : ℝ) ^ 2) (μ k)) :
    countVariance (convPrefix μ n) = ∑ k ∈ Finset.range n, countVariance (μ k) := by
  have _ := isProbabilityMeasure_convPrefix hprob
  rw [countVariance_eq_countCumulant_two (integrable_pow_natCast_convPrefix hprob hμ),
    countCumulant_convPrefix hprob hμ]
  refine Finset.sum_congr rfl fun k hk ↦ ?_; have _ := hprob k (Finset.mem_range.mp hk)
  exact (countVariance_eq_countCumulant_two (hμ k (Finset.mem_range.mp hk))).symm
private lemma nat_factorial_eq_mul_pred {r : ℕ} (hr : 1 ≤ r) :
    (r.factorial : ℝ) = (r : ℝ) * ((r - 1).factorial : ℝ) := by
  exact_mod_cast (Nat.mul_factorial_pred (by omega)).symm
private lemma Icc_unit_of_Ioo {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) : x ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨hx0.le, hx1.le⟩
private lemma pow_Icc_unit {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (k : ℕ) :
    α ^ k ∈ Set.Icc (0 : ℝ) 1 := ⟨pow_nonneg hα0.le k, pow_le_one₀ hα0.le hα1.le⟩
private lemma one_sub_le_succ_mul_one_sub_pow {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1) (n : ℕ) :
    1 - α ≤ ((n + 1 : ℕ) : ℝ) * (1 - α ^ (n + 1)) := by
  have : α ^ (n + 1) ≤ α := by
    simpa [pow_one] using pow_le_pow_of_le_one hα0 hα1.le (Nat.le_add_left 1 n)
  have : 1 ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos n
  nlinarith [sub_pos.mpr hα1]
private lemma abs_one_sub_add_mul_le_one {α z : ℝ} (hα : α ∈ Set.Icc (0 : ℝ) 1)
    (hz : z ∈ Set.Icc (-1 : ℝ) 1) : |1 - α + α * z| ≤ 1 :=
  abs_le.mpr ⟨by nlinarith [hα.1, hα.2, hz.1, hz.2], by nlinarith [hα.1, hα.2, hz.1, hz.2]⟩
private lemma integrable_pow_of_integrableExpSet_univ {μ : Measure ℕ}
    (hExp : integrableExpSet id (μ.map (Nat.cast : ℕ → ℝ)) = Set.univ) (r : ℕ) :
    Integrable (fun k : ℕ ↦ (k : ℝ) ^ r) μ := by
  have hm : Measurable (Nat.cast : ℕ → ℝ) := measurable_of_countable _
  have h0 : (0 : ℝ) ∈ interior (integrableExpSet (fun x : ℝ ↦ x) (μ.map (Nat.cast : ℕ → ℝ))) := by
    change 0 ∈ interior (integrableExpSet id (μ.map (Nat.cast : ℕ → ℝ)))
    rw [hExp, interior_univ]; trivial
  simpa [Function.comp_def] using
    (integrable_map_measure (by fun_prop : AEStronglyMeasurable (fun x : ℝ ↦ x ^ r) _)
      hm.aemeasurable).1 (integrable_pow_of_zero_mem_interior_integrableExpSet h0 r)
private lemma hasFPowerSeriesOnBall_of_hasSum_of_summable {f : ℝ → ℝ} {c : ℕ → ℝ} {x₀ : ℝ}
    {r₀ : ℝ≥0} (hr₀ : 0 < r₀) (hs : Summable fun n : ℕ ↦ |c n| * (r₀ : ℝ) ^ n)
    (hf : ∀ x ∈ Metric.ball x₀ (r₀ : ℝ), HasSum (fun n : ℕ ↦ c n * (x - x₀) ^ n) (f x)) :
    HasFPowerSeriesOnBall f (FormalMultilinearSeries.ofScalars ℝ c) x₀ r₀ := by
  refine ⟨FormalMultilinearSeries.le_radius_of_summable_norm _
    (by simpa [FormalMultilinearSeries.ofScalars_norm, Real.norm_eq_abs] using hs),
    ENNReal.coe_pos.mpr hr₀, fun {y} hy ↦ ?_⟩
  rw [Metric.mem_eball, edist_zero_right, Real.eNorm_eq_ofReal_abs, ← ENNReal.ofReal_coe_nnreal,
    ENNReal.ofReal_lt_ofReal_iff (NNReal.coe_pos.mpr hr₀)] at hy
  simpa [FormalMultilinearSeries.ofScalars_apply_eq, add_sub_cancel_left, mul_comm (c _)] using
    hf (x₀ + y) (by rwa [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, Real.norm_eq_abs])
private lemma bernoulliLogPGF_term_le {α p y : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hp0 : 0 ≤ p) (hy0 : 0 ≤ y) (hy1 : y ≤ 1) (n : ℕ) :
    (p ^ (n + 1) / ((n + 1 : ℝ) * (1 - α ^ (n + 1)))) * y ^ (n + 1) ≤ (1 - α)⁻¹ * p ^ (n + 1) :=
  (mul_le_mul (div_le_div_of_nonneg_left (pow_nonneg hp0 _) (sub_pos.mpr hα1)
    (by simpa using one_sub_le_succ_mul_one_sub_pow hα0.le hα1 n)) (pow_le_one₀ hy0 hy1)
    (pow_nonneg hy0 _) (by positivity)).trans_eq (by rw [mul_one, div_eq_inv_mul])
private lemma backwardStationaryLaw_bernoulli_real_singleton {α p : ℝ} (hα0 : 0 < α)
    (hα1 : α < 1) (hp0 : 0 < p) (hp1 : p < 1) (r : ℕ) :
    (backwardStationaryLaw α (ProbabilityTheory.binomial 1 ⟨p, hp0.le, hp1.le⟩)).real {r} =
      ∑' k : ℕ, (-1 : ℝ) ^ (k - r) * (k.choose r : ℝ) * p ^ k * α ^ (k.choose 2) /
        ∏ l ∈ Finset.Icc 1 k, (1 - α ^ l) := by
  let g : ℕ → ℝ := fun k ↦ (-1 : ℝ) ^ (k - r) * (k.choose r : ℝ) * p ^ k * α ^ (k.choose 2) /
    ∏ l ∈ Finset.Icc 1 k, (1 - α ^ l)
  have hs := hasSum_backwardStationaryLaw_binomial_one_real_singleton hα0 hα1 hp0 hp1 r
  have hg_shift : HasSum (fun m : ℕ ↦ g (m + r))
      ((backwardStationaryLaw α (ProbabilityTheory.binomial 1 ⟨p, hp0.le, hp1.le⟩)).real {r}) :=
    hs.congr_fun fun m ↦ by
      dsimp only [g]; rw [add_comm m r, Nat.add_sub_cancel_left]; ring
  have hg : HasSum g
      ((backwardStationaryLaw α (ProbabilityTheory.binomial 1 ⟨p, hp0.le, hp1.le⟩)).real {r}) :=
    (hasSum_nat_add_iff' (f := g) r).mp (by
      rw [Finset.sum_eq_zero fun k hk ↦ by
        simp [g, Nat.choose_eq_zero_of_lt (Finset.mem_range.mp hk)], sub_zero]
      exact hg_shift)
  exact hg.tsum_eq.symm
private lemma hasFPowerSeriesOnBall_tsum_succ {b : ℕ → ℝ} (hb0 : b 0 = 0)
    (hb : Summable fun n : ℕ ↦ |b (n + 1)|) :
    HasFPowerSeriesOnBall (fun y : ℝ ↦ ∑' n : ℕ, b (n + 1) * y ^ (n + 1))
        (FormalMultilinearSeries.ofScalars ℝ b) 0 (1 : ℝ≥0) ∧ (∀ {r : ℕ} {y : ℝ}, 1 ≤ r → |y| < 1 →
        iteratedDeriv r (fun y : ℝ ↦ ∑' n : ℕ, b (n + 1) * y ^ (n + 1)) y =
          ∑' k : ℕ, ((k + r).descFactorial r : ℝ) * b (k + r) * y ^ k) ∧ (∀ {r : ℕ}, 1 ≤ r →
        iteratedDeriv r (fun y : ℝ ↦ ∑' n : ℕ, b (n + 1) * y ^ (n + 1)) 0 =
          (r.factorial : ℝ) * b r) := by
  have hc_sum : Summable fun k : ℕ ↦ |b k| * ((1 : ℝ≥0) : ℝ) ^ k := by
    simp only [NNReal.coe_one, one_pow, mul_one]; rwa [← summable_nat_add_iff 1]
  have hf_series := hasFPowerSeriesOnBall_of_hasSum_of_summable one_pos hc_sum fun y hy ↦ by
    rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at hy; rw [sub_zero]
    have hs : Summable fun k : ℕ ↦ b k * y ^ k := (hc_sum.of_nonneg_of_le (fun _ ↦ abs_nonneg _)
      fun k ↦ (abs_mul (b k) (y ^ k)).trans_le ((abs_pow y k).symm ▸
        (mul_le_of_le_one_right (abs_nonneg (b k)) (pow_le_one₀ (abs_nonneg y) hy.le)).trans_eq
          (by simp))).of_abs
    simpa [hb0, hs.tsum_eq_zero_add] using hs.hasSum
  refine ⟨hf_series, fun {r y} hr hy ↦ ?_, fun {r} _ ↦ ?_⟩
  · rw [hf_series.iteratedDeriv_eq_tsum_descFactorial_mul_pow (by
      rw [Real.eNorm_eq_ofReal_abs, ENNReal.coe_one, ← ENNReal.ofReal_one,
        ENNReal.ofReal_lt_ofReal_iff zero_lt_one]; exact hy) r]
    have hg_shift : Summable fun k : ℕ ↦ ((k + r).descFactorial r : ℝ) * b (k + r) * y ^ k := by
      by_cases hy0 : y = 0
      · subst hy0; exact summable_of_ne_finset_zero (s := {0}) fun k hk ↦ by
          simp [show k ≠ 0 by simpa using hk]
      · have hdom : Summable fun k : ℕ ↦
            ((∑' n : ℕ, |b (n + 1)|) / |y| ^ r) * (((k + r : ℕ) : ℝ) ^ r * |y| ^ (k + r)) :=
          (((summable_pow_mul_geometric_of_norm_lt_one (r := |y|) r
            (by simpa [Real.norm_eq_abs] using hy)).comp_injective
            (add_left_injective r)).mul_left ((∑' n : ℕ, |b (n + 1)|) / |y| ^ r)).congr
            fun k ↦ by simp only [Function.comp_apply]
        have hle : ∀ k : ℕ, |((k + r).descFactorial r : ℝ) * b (k + r) * y ^ k| ≤
            ((∑' n : ℕ, |b (n + 1)|) / |y| ^ r) * ((((k + r : ℕ) : ℝ) ^ r) * |y| ^ (k + r)) := by
          intro k
          have hdesc : ((k + r).descFactorial r : ℝ) ≤ ((k + r : ℕ) : ℝ) ^ r := by
            exact_mod_cast (k + r).descFactorial_le_pow r
          have hb_le : |b (k + r)| ≤ ∑' n : ℕ, |b (n + 1)| := by
            have := hb.le_tsum (k + r - 1) (fun _ _ ↦ abs_nonneg _)
            rwa [show k + r - 1 + 1 = k + r by omega] at this
          have hyr : |y| ^ r ≠ 0 := pow_ne_zero r (abs_ne_zero.mpr hy0)
          rw [abs_mul, abs_mul, Nat.abs_cast, abs_pow,
            show |y| ^ k = |y| ^ (k + r) / |y| ^ r by rw [pow_add, mul_div_cancel_right₀ _ hyr]]
          exact (mul_le_mul_of_nonneg_right (mul_le_mul hdesc hb_le (abs_nonneg _) (by positivity))
            (by positivity)).trans_eq (by ring)
        exact (hdom.of_nonneg_of_le (fun _ ↦ abs_nonneg _) hle).of_abs
    let term : ℕ → ℝ := fun n ↦ (n.descFactorial r : ℝ) * b n * y ^ (n - r)
    have hts := (hasSum_nat_add_iff' (f := term) r).mp (by
      rw [Finset.sum_eq_zero fun j hj ↦ by
        simp [term, Nat.descFactorial_eq_zero_iff_lt.mpr (Finset.mem_range.mp hj)], sub_zero]
      exact (hg_shift.congr fun k ↦ by dsimp [term]; rw [Nat.add_sub_cancel]).hasSum)
    exact hts.tsum_eq.trans (tsum_congr fun k ↦ by dsimp [term]; rw [Nat.add_sub_cancel])
  · rw [hf_series.iteratedDeriv_eq_tsum_descFactorial_mul_pow
      (by simp : ‖(0 : ℝ)‖ₑ < ((1 : ℝ≥0) : ℝ≥0∞)) r, tsum_eq_single r fun k hkr ↦ by
        by_cases hkr' : k < r
        · simp [Nat.descFactorial_eq_zero_iff_lt.mpr hkr']
        · simp [zero_pow (Nat.sub_ne_zero_of_lt (lt_of_le_of_ne (Nat.not_lt.mp hkr') hkr.symm))]]
    simp [Nat.descFactorial_self]
private lemma iteratedDerivWithin_Iic_eq_iteratedDeriv_of_eqOn {f g : ℝ → ℝ}
    (j : ℕ) (hfg : Set.EqOn f g (Set.Icc (-1 / 2 : ℝ) 0)) (hg : AnalyticAt ℝ g 0) :
    iteratedDerivWithin j f (Set.Iic 0) 0 = iteratedDeriv j g 0 := by
  have hsub : Set.Icc (-1 / 2 : ℝ) 0 =ᶠ[𝓝 (0 : ℝ)] Set.Iic 0 := by
    filter_upwards [Ici_mem_nhds (by norm_num : (-1 / 2 : ℝ) < 0)] with t ht
    exact ⟨fun h ↦ h.2, fun h ↦ ⟨ht, h⟩⟩
  simp only [iteratedDerivWithin]
  rw [iteratedFDerivWithin_congr_set hsub.symm,
    iteratedFDerivWithin_congr hfg ⟨by norm_num, le_rfl⟩, iteratedFDerivWithin_congr_set hsub]
  exact iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Iic 0) hg.contDiffAt Set.self_mem_Iic
private lemma factorialCumulant_of_logPGF_eqOn {ν : Measure ℕ}
    {b : ℕ → ℝ} (hb0 : b 0 = 0) (hb : Summable fun n : ℕ ↦ |b (n + 1)|)
    (hcongr : Set.EqOn (fun t : ℝ ↦ Real.log (pgf id ν (1 + t)))
      (fun t : ℝ ↦ ∑' n : ℕ, b (n + 1) * t ^ (n + 1)) (Set.Icc (-1 / 2 : ℝ) 0))
    {r : ℕ} (hr : 1 ≤ r) : factorialCumulant ν r = (r.factorial : ℝ) * b r := by
  obtain ⟨hf_ser, _, hf_zero⟩ := hasFPowerSeriesOnBall_tsum_succ hb0 hb
  rw [factorialCumulant_def,
    iteratedDerivWithin_Iic_eq_iteratedDeriv_of_eqOn r hcongr hf_ser.analyticAt, hf_zero hr]
private lemma logPGF_series_corollaries {ν : Measure ℕ} [IsProbabilityMeasure ν]
    {b : ℕ → ℝ} {phi : ℝ → ℝ} (hb0 : b 0 = 0) (hb : Summable fun n : ℕ ↦ |b (n + 1)|)
    (hphi : ∀ z : ℝ, phi z = ∑' n : ℕ, b (n + 1) * (1 - z) ^ (n + 1))
    (hν : ∀ z ∈ Set.Icc (0 : ℝ) 1, pgf id ν z = Real.exp (-phi z)) :
    (∀ {r : ℕ} {z : ℝ}, 1 ≤ r → z ∈ Set.Ioo (0 : ℝ) 2 →
      iteratedDeriv r phi z = (-1 : ℝ) ^ r * ∑' k : ℕ,
        ((k + r : ℕ) : ℝ) * b (k + r) * (((k + r - 1).factorial : ℝ) / (k.factorial : ℝ)) *
          (1 - z) ^ k) ∧ (∀ {r : ℕ}, 1 ≤ r →
      iteratedDeriv r phi 1 = (-1 : ℝ) ^ r * ((r : ℝ) * b r) * ((r - 1).factorial : ℝ)) ∧
    (∀ {r : ℕ} {z : ℝ}, 1 ≤ r → z ∈ Set.Ioo (0 : ℝ) 1 →
      iteratedDeriv r (pgf id ν) z = -∑ j ∈ Finset.range r, ((r - 1).choose j : ℝ) *
          iteratedDeriv j (pgf id ν) z * iteratedDeriv (r - j) phi z) ∧
    (∀ {r : ℕ}, 1 ≤ r → Integrable (fun k : ℕ ↦ (k : ℝ) ^ r) ν →
      factorialMoment (fun k : ℕ ↦ (k : ℝ)) r ν = -∑ j ∈ Finset.range r, ((r - 1).choose j : ℝ) *
          factorialMoment (fun k : ℕ ↦ (k : ℝ)) j ν * iteratedDeriv (r - j) phi 1) ∧
    (∀ {r : ℕ}, 1 ≤ r → factorialCumulant ν r = (-1 : ℝ) ^ (r + 1) * (r.factorial : ℝ) * b r) := by
  let f : ℝ → ℝ := fun y ↦ ∑' n : ℕ, b (n + 1) * y ^ (n + 1)
  obtain ⟨hf_ser, hf_deriv, hf_zero⟩ := hasFPowerSeriesOnBall_tsum_succ hb0 hb
  have hphi_fun : phi = fun z ↦ f (1 - z) := funext hphi; let Φ : ℝ → ℝ := fun z ↦ Real.exp (-phi z)
  have hphi_an : AnalyticOnNhd ℝ phi (Set.Ioo (0 : ℝ) 2) := fun z hz ↦ by
    rw [hphi_fun]; refine (hf_ser.analyticOnNhd _ ?_).comp (analyticAt_const.sub analyticAt_id)
    rw [Metric.mem_eball, edist_zero_right, Real.eNorm_eq_ofReal_abs, ENNReal.coe_one,
      ← ENNReal.ofReal_one, ENNReal.ofReal_lt_ofReal_iff zero_lt_one]
    exact abs_lt.mpr ⟨by linarith [hz.2], by linarith [hz.1]⟩
  have hΦ_an : AnalyticOnNhd ℝ Φ (Set.Ioo (0 : ℝ) 2) := fun z hz ↦ (hphi_an z hz).neg.rexp
  have hΦ_rec : ∀ {r : ℕ} {z : ℝ}, 1 ≤ r → z ∈ Set.Ioo (0 : ℝ) 2 →
      iteratedDeriv r Φ z = -∑ j ∈ Finset.range r, ((r - 1).choose j : ℝ) *
        iteratedDeriv j Φ z * iteratedDeriv (r - j) phi z := fun {r z} hr hz ↦ by
    obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le' hr
    have hev : deriv Φ =ᶠ[𝓝 z] fun w ↦ -(Φ w * deriv phi w) := by
      filter_upwards [isOpen_Ioo.mem_nhds hz] with w hw
      exact (((hphi_an w hw).differentiableAt.hasDerivAt.neg).exp.deriv).trans (by dsimp [Φ]; ring)
    rw [iteratedDeriv_succ', hev.iteratedDeriv_eq, iteratedDeriv_fun_neg]
    change -(iteratedDeriv s (Φ * deriv phi) z) = _
    rw [iteratedDeriv_mul (hΦ_an z hz).contDiffAt (hphi_an z hz).deriv.contDiffAt]; congr 1
    exact Finset.sum_congr rfl fun j hj ↦ by
      have := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      rw [Nat.add_sub_cancel, show s + 1 - j = (s - j) + 1 by omega, iteratedDeriv_succ']
  refine ⟨fun {r z} hr hz ↦ ?_, fun {r} hr ↦ ?_, fun {r z} hr hz ↦ ?_, fun {r} hr hνr ↦ ?_,
    fun {r} hr ↦ ?_⟩
  · rw [hphi_fun, congrFun (iteratedDeriv_comp_const_sub r f 1) z,
      hf_deriv hr (abs_lt.mpr ⟨by linarith [hz.2], by linarith [hz.1]⟩), smul_eq_mul]; congr 1
    refine tsum_congr fun k ↦ ?_
    have h1 : (k + r).descFactorial r * k.factorial = (k + r).factorial := by
      rw [Nat.descFactorial_eq_factorial_mul_choose]
      have hcm := (k + r).choose_mul_factorial_mul_factorial (Nat.le_add_left r k)
      rw [Nat.add_sub_cancel_right] at hcm; rw [mul_comm r.factorial _, hcm]
    rw [show ((k + r).descFactorial r : ℝ) =
        ((k + r : ℕ) : ℝ) * (((k + r - 1).factorial : ℝ) / (k.factorial : ℝ)) by
      rw [← mul_div_assoc, eq_div_iff (by positivity)]
      exact_mod_cast h1.trans (Nat.mul_factorial_pred (by omega)).symm]; ring
  · rw [hphi_fun, congrFun (iteratedDeriv_comp_const_sub r f 1) 1,
      sub_self, hf_zero hr, smul_eq_mul, nat_factorial_eq_mul_pred hr]; ring
  · have hev : pgf id ν =ᶠ[𝓝 z] Φ := by
      filter_upwards [Ioo_mem_nhds hz.1 hz.2] with w hw; exact hν w ⟨hw.1.le, hw.2.le⟩
    rw [hev.iteratedDeriv_eq, hΦ_rec hr ⟨hz.1, hz.2.trans one_lt_two⟩]; congr 1
    exact Finset.sum_congr rfl fun j _ ↦ by rw [hev.iteratedDeriv_eq]
  · have hfm : ∀ j ≤ r, factorialMoment (fun k : ℕ ↦ (k : ℝ)) j ν = iteratedDeriv j Φ 1 :=
      fun j hj ↦ by rw [← iteratedDerivWithin_pgf_one_add hj hνr,
        iteratedDerivWithin_Iic_eq_iteratedDeriv_of_eqOn j (g := fun t : ℝ ↦ Φ (1 + t))
          (fun t ht ↦ hν (1 + t) ⟨by linarith [ht.1], by linarith [ht.2]⟩)
          ((hΦ_an 1 ⟨zero_lt_one, one_lt_two⟩).comp_of_eq (analyticAt_const.add analyticAt_id)
            (by simp)), congrFun (iteratedDeriv_comp_const_add j Φ 1) 0, add_zero]
    rw [hfm r le_rfl, hΦ_rec hr ⟨zero_lt_one, one_lt_two⟩]; congr 1
    exact Finset.sum_congr rfl fun j hj ↦ by rw [hfm j (Finset.mem_range.mp hj).le]
  · let b' : ℕ → ℝ := fun k ↦ (-1 : ℝ) ^ (k + 1) * b k
    rw [factorialCumulant_of_logPGF_eqOn (b := b') (by simp [b', hb0])
      (hb.congr fun n ↦ by simp [b', abs_mul, abs_pow, abs_neg, abs_one]) (fun t ht ↦ by
        dsimp; rw [hν (1 + t) ⟨by linarith [ht.1], by linarith [ht.2]⟩, Real.log_exp, hphi,
          ← tsum_neg]; exact tsum_congr fun n ↦ by
          dsimp [b']; rw [show 1 - (1 + t) = -t by ring, neg_eq_neg_one_mul t, mul_pow,
            pow_succ (-1 : ℝ) (n + 1)]; ring) hr]; dsimp [b']; ring
private lemma backwardStationaryLaw_countCumulant_eq_sum_of_fc {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    {μ : Measure ℕ} [IsProbabilityMeasure μ] (hμ : ∀ r, Integrable (fun k : ℕ ↦ (k : ℝ) ^ r) μ)
    {f : ℕ → ℝ} (hfc : ∀ j, 1 ≤ j → factorialCumulant (backwardStationaryLaw α μ) j = f j)
    {r : ℕ} (hr : 1 ≤ r) : countCumulant (backwardStationaryLaw α μ) r =
      ∑ j ∈ Finset.Icc 1 r, (Nat.stirlingSecond r j : ℝ) * f j := by
  rw [(theorem_2_factorialCumulant_and_countCumulant hα0 hα1 μ hr (hμ r)).2.2]
  exact Finset.sum_congr rfl fun j hj ↦ by
    have hj1 := (Finset.mem_Icc.mp hj).1
    rw [← (theorem_2_factorialCumulant_and_countCumulant hα0 hα1 μ hj1 (hμ j)).2.1, hfc j hj1]
private lemma integrableExpSet_id_map_cast_backwardStationaryLaw_of_eq_univ {α : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) {μ : Measure ℕ} [IsProbabilityMeasure μ]
    (hExp : integrableExpSet id (μ.map (Nat.cast : ℕ → ℝ)) = Set.univ) :
    integrableExpSet id ((backwardStationaryLaw α μ).map (Nat.cast : ℕ → ℝ)) = Set.univ := by
  have hpow_int : ∀ {w : ℝ}, 0 ≤ w → Integrable (fun k : ℕ ↦ w ^ k) μ := fun {w} hw ↦ by
    rcases eq_or_lt_of_le hw with rfl | hw_pos
    · refine (integrable_const (1 : ℝ)).mono' (by fun_prop) (.of_forall fun k ↦ ?_)
      rw [Real.norm_eq_abs, abs_pow, abs_zero]
      rcases k with _ | k <;> simp
    · have hmem : Real.log w ∈ integrableExpSet id (μ.map (Nat.cast : ℕ → ℝ)) := by
        rw [hExp]; trivial
      simpa [integrableExpSet, Function.comp_def, mul_comm (Real.log w),
        Real.exp_nat_mul, Real.exp_log hw_pos] using
        (integrable_map_measure (f := (Nat.cast : ℕ → ℝ)) (by fun_prop) (by fun_prop)).1 hmem
  have hμ1 : Integrable (fun k : ℕ ↦ (k : ℝ)) μ := by
    simpa [pow_one] using integrable_pow_of_integrableExpSet_univ hExp 1
  have _ : IsProbabilityMeasure (backwardStationaryLaw α μ) :=
    isProbabilityMeasure_backwardStationaryLaw hα0 hα1 μ hμ1
  ext t
  simp only [integrableExpSet, Set.mem_ofPred_eq, Set.mem_univ, iff_true, id_eq]
  rw [(MeasurableEmbedding.natCast (α := ℝ)).integrable_map_iff]
  let R : ℝ := max 1 (Real.exp t)
  have hR1 : 1 ≤ R := le_max_left _ _
  have hR0 : 0 < R := zero_lt_one.trans_le hR1
  have han : AnalyticOnNhd ℝ (pgf id μ) Set.univ :=
    analyticOnNhd_pgf_of_integrableExpSet_eq_univ hExp
  obtain ⟨M₀, hM₀⟩ := isCompact_Icc.exists_bound_of_continuousOn
    ((han.iterated_deriv 1).continuousOn.mono (Set.subset_univ _))
  let M : ℝ := max M₀ 0
  have hM0 : 0 ≤ M := le_max_right _ _
  have hderiv_bd : ∀ x ∈ Set.Icc (1 : ℝ) R, ‖deriv (pgf id μ) x‖ ≤ M := fun x hx ↦ by
    simpa only [Function.iterate_one] using (hM₀ x hx).trans (le_max_left _ _)
  have hpgf_bd : ∀ w ∈ Set.Icc (1 : ℝ) R, pgf id μ w ≤ Real.exp (M * (w - 1)) := fun w hw ↦ by
    have hmv := (convex_Icc (1 : ℝ) R).norm_image_sub_le_of_norm_deriv_le
      (fun x _ ↦ (han x (Set.mem_univ x)).differentiableAt) hderiv_bd ⟨le_rfl, hR1⟩ hw
    rw [pgf_one, probReal_univ, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_nonneg (sub_nonneg.mpr hw.1)] at hmv
    exact ((by linarith [le_abs_self (pgf id μ w - 1)] :
      pgf id μ w ≤ 1 + M * (w - 1))).trans (by linarith [Real.add_one_le_exp (M * (w - 1))])
  have hthin : ∀ {β : ℝ}, β ∈ Set.Icc (0 : ℝ) 1 →
      Integrable (fun k : ℕ ↦ R ^ k) ((binomialThinKernel β) ∘ₘ μ) ∧
        ∫ k : ℕ, R ^ k ∂((binomialThinKernel β) ∘ₘ μ) ≤ Real.exp (M * (R - 1) * β) := by
    intro β hβ
    let w : ℝ := 1 - β + β * R
    have hw_mem : w ∈ Set.Icc (1 : ℝ) R :=
      ⟨by dsimp [w]; nlinarith [hβ.1, hβ.2, hR1], by dsimp [w]; nlinarith [hβ.1, hβ.2, hR1]⟩
    have hw0 : 0 ≤ w := zero_le_one.trans hw_mem.1
    have hconv : (binomialThinKernel β) ∘ₘ μ =
        Measure.sum (fun l : ℕ ↦ μ {l} • ProbabilityTheory.binomial l ⟨β, hβ⟩) := by
      rw [Measure.comp_eq_sum_of_countable]
      exact congrArg Measure.sum (funext fun l ↦ by rw [binomialThinKernel_apply hβ])
    have hint_l : ∀ l : ℕ,
        Integrable (fun k : ℕ ↦ R ^ k) (ProbabilityTheory.binomial l ⟨β, hβ⟩) :=
      fun l ↦ integrable_binomial _
    have hbin_pgf : ∀ l : ℕ,
        ∫ k : ℕ, R ^ k ∂(ProbabilityTheory.binomial l ⟨β, hβ⟩) = w ^ l := fun l ↦ by
      have hp : ∫ k : ℕ, R ^ k ∂(ProbabilityTheory.binomial l ⟨β, hβ⟩) =
          pgf id (ProbabilityTheory.binomial l ⟨β, hβ⟩) R := by simp [pgf_def]
      rw [hp, pgf_binomial]
    have hnorm_l : ∀ l : ℕ,
        ∫ k : ℕ, ‖R ^ k‖ ∂(μ {l} • ProbabilityTheory.binomial l ⟨β, hβ⟩) =
          μ.real {l} * w ^ l := fun l ↦ by
      rw [integral_smul_measure, smul_eq_mul, measureReal_def,
        integral_congr_ae (.of_forall fun k ↦ by rw [Real.norm_eq_abs, abs_of_pos (pow_pos hR0 _)]),
        hbin_pgf]
    have hsum_w : Summable fun l : ℕ ↦ μ.real {l} * w ^ l := by
      simpa only [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg hw0 _)] using
        summable_measureReal_mul_norm_of_integrable (hpow_int hw0)
    have hint_sum : Integrable (fun k : ℕ ↦ R ^ k)
        (Measure.sum fun l : ℕ ↦ μ {l} • ProbabilityTheory.binomial l ⟨β, hβ⟩) :=
      integrable_sum_measure (fun l ↦ (hint_l l).smul_measure (measure_ne_top μ _))
        (by simpa only [hnorm_l] using hsum_w)
    refine ⟨hconv.symm ▸ hint_sum, ?_⟩
    rw [hconv, integral_sum_measure hint_sum]
    have hterm : ∀ l : ℕ,
        ∫ k : ℕ, R ^ k ∂(μ {l} • ProbabilityTheory.binomial l ⟨β, hβ⟩) = μ.real {l} * w ^ l :=
      fun l ↦ by rw [integral_smul_measure, smul_eq_mul, measureReal_def, hbin_pgf]
    simp_rw [hterm]
    have hint_w : ∫ l : ℕ, w ^ l ∂μ = pgf id μ w := by simp [pgf_def]
    rw [← show ∫ l : ℕ, w ^ l ∂μ = ∑' l : ℕ, μ.real {l} * w ^ l from by
      simpa [smul_eq_mul] using integral_countable (hpow_int hw0), hint_w]
    exact (hpgf_bd w hw_mem).trans_eq (by dsimp [w]; ring_nf)
  have hk_bd : ∀ K : ℕ, Integrable (fun k : ℕ ↦ R ^ k) (kStepInnovationLaw α μ K) ∧
      ∫ k : ℕ, R ^ k ∂(kStepInnovationLaw α μ K) ≤
        Real.exp (M * (R - 1) * ∑ i ∈ Finset.range K, α ^ i) := by
    intro K
    induction K with
    | zero =>
      rw [kStepInnovationLaw_zero]
      refine ⟨integrable_dirac (by norm_num), ?_⟩
      simp
    | succ K ih =>
      have hαK : α ^ K ∈ Set.Icc (0 : ℝ) 1 := ⟨pow_nonneg hα0.le K, pow_le_one₀ hα0.le hα1.le⟩
      obtain ⟨ht_int, ht_le⟩ := hthin hαK
      let ν₁ := kStepInnovationLaw α μ K
      let ν₂ := (binomialThinKernel (α ^ K)) ∘ₘ μ
      have _ : IsProbabilityMeasure ν₂ := inferInstance
      have hconv_eq : ν₁ ∗ ν₂ = (ν₁.prod ν₂).map (fun q : ℕ × ℕ ↦ q.1 + q.2) := rfl
      have hprod_int : Integrable (fun q : ℕ × ℕ ↦ R ^ q.1 * R ^ q.2) (ν₁.prod ν₂) :=
        ih.1.mul_prod ht_int
      have hint_conv : Integrable (fun k : ℕ ↦ R ^ k) (ν₁ ∗ ν₂) := by
        rw [hconv_eq, integrable_map_measure .of_discrete .of_discrete]
        simpa [Function.comp_def, pow_add] using hprod_int
      have hval_conv : ∫ k : ℕ, R ^ k ∂(ν₁ ∗ ν₂) =
          (∫ a : ℕ, R ^ a ∂ν₁) * (∫ b : ℕ, R ^ b ∂ν₂) := by
        rw [hconv_eq, integral_map .of_discrete .of_discrete]
        simp_rw [pow_add]
        exact integral_prod_mul (f := fun a : ℕ ↦ R ^ a) (g := fun b : ℕ ↦ R ^ b)
      rw [kStepInnovationLaw_succ]
      refine ⟨hint_conv, hval_conv.symm ▸ (mul_le_mul ih.2 ht_le
        (integral_nonneg fun _ ↦ pow_nonneg hR0.le _) (Real.exp_pos _).le).trans_eq ?_⟩
      rw [← Real.exp_add, Finset.sum_range_succ]; ring_nf
  let C : ℝ := Real.exp (M * (R - 1) * (1 - α)⁻¹)
  have hs_mul : Summable (fun r : ℕ ↦ (backwardStationaryLaw α μ).real {r} * R ^ r) := by
    refine summable_of_sum_range_le (c := C)
      (fun r ↦ mul_nonneg measureReal_nonneg (pow_nonneg hR0.le _)) fun N ↦ ?_
    have hlim : Tendsto
        (fun k : ℕ ↦ ∑ r ∈ Finset.range N, (kStepInnovationLaw α μ k).real {r} * R ^ r)
        atTop (𝓝 (∑ r ∈ Finset.range N, (backwardStationaryLaw α μ).real {r} * R ^ r)) :=
      tendsto_finsetSum (Finset.range N) fun r _ ↦
        (tendsto_kStepInnovationLaw_real_singleton hα0 hα1 μ hμ1 r).mul_const _
    refine le_of_tendsto hlim (Eventually.of_forall fun k ↦ ?_)
    obtain ⟨hk_int, hk_le⟩ := hk_bd k
    have hsum_k : Summable (fun r : ℕ ↦ (kStepInnovationLaw α μ k).real {r} * R ^ r) := by
      simpa only [Real.norm_eq_abs, abs_of_pos (pow_pos hR0 _)] using
        summable_measureReal_mul_norm_of_integrable hk_int
    have hgeom : ∑ i ∈ Finset.range k, α ^ i ≤ (1 - α)⁻¹ :=
      ((summable_geometric_of_lt_one hα0.le hα1).sum_le_tsum _
        fun _ _ ↦ pow_nonneg hα0.le _).trans_eq (tsum_geometric_of_lt_one hα0.le hα1)
    have hC_le : Real.exp (M * (R - 1) * ∑ i ∈ Finset.range k, α ^ i) ≤ C :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hgeom (mul_nonneg hM0 (sub_nonneg.mpr hR1)))
    calc ∑ r ∈ Finset.range N, (kStepInnovationLaw α μ k).real {r} * R ^ r
        ≤ ∑' r : ℕ, (kStepInnovationLaw α μ k).real {r} * R ^ r :=
          hsum_k.sum_le_tsum _ fun _ _ ↦ mul_nonneg measureReal_nonneg (pow_nonneg hR0.le _)
      _ = ∫ r : ℕ, R ^ r ∂(kStepInnovationLaw α μ k) := by
          simpa [smul_eq_mul] using (integral_countable hk_int).symm
      _ ≤ C := hk_le.trans hC_le
  refine ⟨by fun_prop, ?_⟩
  rw [hasFiniteIntegral_iff_eNorm, lintegral_countable']
  have hbd_sum : (∑' r : ℕ, ‖Real.exp (t * (r : ℝ))‖ₑ * backwardStationaryLaw α μ {r}) ≤
      ENNReal.ofReal (∑' r : ℕ, (backwardStationaryLaw α μ).real {r} * R ^ r) := by
    rw [ENNReal.ofReal_tsum_of_nonneg (fun r ↦ mul_nonneg measureReal_nonneg (pow_nonneg hR0.le _))
      hs_mul]
    refine tsum_le_tsum fun r ↦ ?_
    have hle : Real.exp (t * (r : ℝ)) ≤ R ^ r := by
      rw [mul_comm t (r : ℝ), Real.exp_nat_mul]
      exact pow_le_pow_left₀ (Real.exp_pos t).le (le_max_right _ _) r
    rw [Real.eNorm_eq_ofReal_abs, abs_of_pos (Real.exp_pos _), ← ofReal_measureReal, mul_comm,
      ← ENNReal.ofReal_mul measureReal_nonneg]
    exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hle measureReal_nonneg)
  simpa [Function.comp_def] using hbd_sum.trans_lt ENNReal.ofReal_lt_top
private lemma hasSum_log_pgf_one_add_of_logPGF {ν : Measure ℕ}
    (hExp : integrableExpSet id (ν.map (Nat.cast : ℕ → ℝ)) = Set.univ)
    {b : ℕ → ℝ} {phi : ℝ → ℝ} (hb0 : b 0 = 0) {r₀ : ℝ} (hr₀ : 1 < r₀)
    (hb_rad : ∀ r : ℝ, 0 < r → r < r₀ → Summable fun n : ℕ ↦ |b (n + 1)| * r ^ (n + 1))
    (hphi : ∀ z : ℝ, phi z = ∑' n : ℕ, b (n + 1) * (1 - z) ^ (n + 1))
    (hν : ∀ z ∈ Set.Icc (0 : ℝ) 1, pgf id ν z = Real.exp (-phi z)) {t : ℝ} (ht : |t| < r₀) :
    HasSum (fun n : ℕ ↦ ((-1 : ℝ) ^ (n + 2) * ((n + 1).factorial : ℝ) * b (n + 1)) *
        (t ^ (n + 1) / ((n + 1).factorial : ℝ))) (Real.log (pgf id ν (1 + t))) := by
  let r : ℝ := (max 1 |t| + r₀) / 2
  have hr_gt1 : 1 < r := by dsimp [r]; linarith [le_max_left 1 |t|, hr₀]
  have htr : |t| < r := by dsimp [r]; linarith [le_max_right 1 |t|, ht]
  have hrr₀ : r < r₀ := by dsimp [r]; linarith [max_lt hr₀ ht]
  let r_nn : ℝ≥0 := ⟨r, by positivity⟩
  have hb_sum : Summable fun n : ℕ ↦ |b n| * (r_nn : ℝ) ^ n := by
    rw [← summable_nat_add_iff 1]
    exact (hb_rad r (by positivity) hrr₀).congr fun n ↦ rfl
  have hf_ser : HasFPowerSeriesOnBall (fun y : ℝ ↦ ∑' n : ℕ, b (n + 1) * y ^ (n + 1))
      (FormalMultilinearSeries.ofScalars ℝ b) 0 r_nn := by
    refine hasFPowerSeriesOnBall_of_hasSum_of_summable (by exact_mod_cast (by positivity : 0 < r))
      hb_sum fun y hy ↦ ?_
    rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at hy; rw [sub_zero]
    have hs : Summable fun n : ℕ ↦ b n * y ^ n := by
      refine (hb_sum.of_nonneg_of_le (fun _ ↦ abs_nonneg _) fun n ↦ ?_).of_abs
      rw [abs_mul, abs_pow]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) hy.le n) (abs_nonneg _)
    simpa [hb0, hs.tsum_eq_zero_add] using hs.hasSum
  let U : Set ℝ := Set.Ioo (1 - r) (1 + r)
  have h_an_exp : AnalyticOnNhd ℝ (fun z : ℝ ↦ Real.exp (-phi z)) U := by
    intro z hz
    have h1z : 1 - z ∈ Metric.ball (0 : ℝ) (r_nn : ℝ) := by
      rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs]
      change |1 - z| < r
      exact abs_lt.mpr ⟨by linarith [hz.2], by linarith [hz.1]⟩
    have hphi_at : AnalyticAt ℝ phi z := by
      rw [show phi = fun w ↦ (fun y : ℝ ↦ ∑' n : ℕ, b (n + 1) * y ^ (n + 1)) (1 - w) from
        funext hphi]
      exact ((hf_ser.analyticOnNhd _ (by simpa [Metric.mem_ball, Metric.mem_eball] using h1z)).comp
        (analyticAt_const.sub analyticAt_id))
    exact hphi_at.neg.rexp
  have h_an_pgf : AnalyticOnNhd ℝ (pgf id ν) U :=
    (analyticOnNhd_pgf_of_integrableExpSet_eq_univ hExp).mono (Set.subset_univ _)
  have hev : pgf id ν =ᶠ[𝓝 (1 / 2 : ℝ)] fun z ↦ Real.exp (-phi z) := by
    filter_upwards [isOpen_Ioo.mem_nhds (⟨by norm_num, by norm_num⟩ : (1 / 2 : ℝ) ∈ Set.Ioo 0 1)]
      with w hw
    exact hν w ⟨hw.1.le, hw.2.le⟩
  have heq_on := h_an_pgf.eqOn_of_preconnected_of_eventuallyEq h_an_exp isPreconnected_Ioo
    (by constructor <;> linarith : (1 / 2 : ℝ) ∈ U) hev
  have h1t : 1 + t ∈ U := ⟨by linarith [(abs_lt.mp htr).1], by linarith [(abs_lt.mp htr).2]⟩
  rw [heq_on h1t, Real.log_exp, hphi]
  have hs_neg : Summable fun n : ℕ ↦ b (n + 1) * (1 - (1 + t)) ^ (n + 1) := by
    refine ((hb_rad r (by positivity) hrr₀).of_nonneg_of_le (fun _ ↦ abs_nonneg _)
      fun n ↦ ?_).of_abs
    rw [show 1 - (1 + t) = -t by ring, abs_mul, abs_pow, abs_neg]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) htr.le _) (abs_nonneg _)
  refine hs_neg.hasSum.neg.congr_fun fun n ↦ ?_
  have hfn : ((n + 1).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_pos _).ne'
  rw [show 1 - (1 + t) = -t by ring, neg_eq_neg_one_mul t, mul_pow,
    pow_succ (-1 : ℝ) (n + 1)]
  field_simp
end Helpers
/-! ### Section 6: Stationary INAR(1) models with Poissonian Binomial(m, q, c) innovations -/
section PoissonianBinomial
/-- Membership of `c * q ^ j` in `[0, 1]` for `q, c ∈ [0, 1]`. -/
theorem kempProb_mem {q c : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (hc0 : 0 ≤ c) (hc1 : c ≤ 1)
    (j : ℕ) : c * q ^ j ∈ Set.Icc (0 : ℝ) 1 := ⟨mul_nonneg hc0 (pow_nonneg hq0 j),
    (mul_le_of_le_one_left (pow_nonneg hq0 j) hc1).trans (pow_le_one₀ hq0 hq1)⟩
private lemma kempProb_lt_one {q c : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (hc0 : 0 ≤ c) (hc1 : c < 1)
    (j : ℕ) : c * q ^ j < 1 := (mul_le_of_le_one_right hc0 (pow_le_one₀ hq0 hq1)).trans_lt hc1
private lemma integrable_pow_natCast_kempPoissonianBinomialMeasure (m r : ℕ) {q c : ℝ}
    (hq : q ∈ Set.Icc (0 : ℝ) 1) (hc : c ∈ Set.Icc (0 : ℝ) 1) :
    Integrable (fun k : ℕ ↦ (k : ℝ) ^ r) (kempPoissonianBinomialMeasure m q c) := by
  have _ := isProbabilityMeasure_kempPoissonianBinomialMeasure m hq hc
  exact integrable_pow_of_integrableExpSet_univ
    (integrableExpSet_id_map_cast_kempPoissonianBinomialMeasure m q c) r
/-- Global exponential integrability of the real cast of
`backwardStationaryLaw α (kempPoissonianBinomialMeasure m q c)`:
`integrableExpSet id (ν_PB.map Nat.cast) = Set.univ`. -/
@[simp, grind =]
theorem integrableExpSet_id_map_cast_backwardStationaryLaw_kempPoissonianBinomialMeasure
    {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (m : ℕ) {q c : ℝ}
    (hq0 : 0 < q) (hq1 : q < 1) (hc0 : 0 < c) (hc1 : c < 1) :
    integrableExpSet id ((backwardStationaryLaw α
      (kempPoissonianBinomialMeasure m q c)).map (Nat.cast : ℕ → ℝ)) = Set.univ := by
  have _ := isProbabilityMeasure_kempPoissonianBinomialMeasure m
    ⟨hq0.le, hq1.le⟩ ⟨hc0.le, hc1.le⟩
  exact integrableExpSet_id_map_cast_backwardStationaryLaw_of_eq_univ hα0 hα1
    (integrableExpSet_id_map_cast_kempPoissonianBinomialMeasure m q c)
/-- Convolution factorization of the stationary `Poissonian Binomial(m, q, c)` INAR(1) marginal
law into independent `Bernoulli(c * q^j)` backward stationary laws (`\label{pmf_Bo_Bin_inar}`). -/
theorem backwardStationaryLaw_kempPoissonianBinomialMeasure_eq_convPrefix {α : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (m : ℕ) {q c : ℝ}
    (hq0 : 0 < q) (hq1 : q < 1) (hc0 : 0 < c) (hc1 : c < 1) :
    backwardStationaryLaw α (kempPoissonianBinomialMeasure m q c) =
      convPrefix (fun j : ℕ ↦ backwardStationaryLaw α (ProbabilityTheory.binomial 1
        ⟨c * q ^ j, kempProb_mem hq0.le hq1.le hc0.le hc1.le j⟩)) m := by
  let p_j : ℕ → unitInterval := fun j ↦ ⟨c * q ^ j, kempProb_mem hq0.le hq1.le hc0.le hc1.le j⟩
  have hq := Icc_unit_of_Ioo hq0 hq1; have hc := Icc_unit_of_Ioo hc0 hc1
  have _ := isProbabilityMeasure_kempPoissonianBinomialMeasure m hq hc
  have hprob_j : ∀ j : ℕ, IsProbabilityMeasure (backwardStationaryLaw α
      (ProbabilityTheory.binomial 1 (p_j j))) := fun j ↦
    isProbabilityMeasure_backwardStationaryLaw hα0 hα1 _ (integrable_binomial _)
  have _ := isProbabilityMeasure_convPrefix (n := m) fun j _ ↦ hprob_j j
  symm; refine eq_backwardStationaryLaw_of_pgf_eq hα0 hα1 _ _
    (by simpa [pow_one] using integrable_pow_natCast_kempPoissonianBinomialMeasure m 1 hq hc)
    fun z hz ↦ ?_
  have hz_Icc : z ∈ Set.Icc (-1 : ℝ) 1 := ⟨by linarith [hz.1], hz.2⟩
  rw [pgf_convPrefix (fun j _ ↦ hprob_j j) (abs_le.mpr hz_Icc),
    pgf_convPrefix (fun j _ ↦ hprob_j j) (abs_one_sub_add_mul_le_one ⟨hα0.le, hα1.le⟩ hz_Icc)]
  simp_rw [fun j : ℕ ↦ (theorem_1_backwardStationaryLaw hα0 hα1
    (ProbabilityTheory.binomial 1 (p_j j)) (integrable_binomial _)).2.2.2 z hz_Icc,
    Finset.prod_mul_distrib]; congr 1
  rw [pgf_kempPoissonianBinomialMeasure m hq hc z]
  exact Finset.prod_congr rfl fun j _ ↦ by rw [pgf_binomial]; dsimp [p_j]; ring
/-- **Theorem 7(1)** (`\label{Po_Bin1}`): product-of-series representation of the marginal PGF of
the stationary `Poissonian Binomial(m, q, c)` INAR(1) model on `[-1, 1]`. -/
theorem pgf_backwardStationaryLaw_kempPoissonianBinomialMeasure_eq_prod {α : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (m : ℕ) {q c : ℝ}
    (hq0 : 0 < q) (hq1 : q < 1) (hc0 : 0 < c) (hc1 : c < 1) {z : ℝ} (hz : z ∈ Set.Icc (-1 : ℝ) 1) :
    pgf id (backwardStationaryLaw α (kempPoissonianBinomialMeasure m q c)) z =
      ∏ j ∈ Finset.range m, (1 + ∑' n : ℕ,
        (c * q ^ j) ^ (n + 1) * (z - 1) ^ (n + 1) * α ^ ((n + 1).choose 2) /
          ∏ l ∈ Finset.Icc 1 (n + 1), (1 - α ^ l)) := by
  rw [backwardStationaryLaw_kempPoissonianBinomialMeasure_eq_convPrefix hα0 hα1 m hq0 hq1 hc0 hc1,
    pgf_convPrefix (fun j _ ↦ isProbabilityMeasure_backwardStationaryLaw hα0 hα1 _
      (integrable_binomial _)) (abs_le.mpr hz)]
  exact Finset.prod_congr rfl fun j _ ↦ pgf_backwardStationaryLaw_binomial_one_eq_one_add_tsum hα0
    hα1 (mul_pos hc0 (pow_pos hq0 j)) (kempProb_lt_one hq0.le hq1.le hc0.le hc1 j) z
/-- Log-PGF series `\phi_1(z) = -\ln \varphi_X(z)` (`\label{log_Po_Bin}`) for the stationary
`Poissonian Binomial(m, q, c)` INAR(1) model. -/
noncomputable def poBinLogPGF (α : ℝ) (m : ℕ) (q c z : ℝ) : ℝ :=
  ∑' n : ℕ, ((1 - q ^ (m * (n + 1))) / (1 - q ^ (n + 1))) *
    (c ^ (n + 1) / ((n + 1 : ℝ) * (1 - α ^ (n + 1)))) * (1 - z) ^ (n + 1)
theorem poBinLogPGF_def (α : ℝ) (m : ℕ) (q c z : ℝ) :
    poBinLogPGF α m q c z = ∑' n : ℕ, ((1 - q ^ (m * (n + 1))) / (1 - q ^ (n + 1))) *
        (c ^ (n + 1) / ((n + 1 : ℝ) * (1 - α ^ (n + 1)))) * (1 - z) ^ (n + 1) := by rw [poBinLogPGF]
/-- **Theorem 7(2)** (`\label{Po_Bin2}`): exponential representation of the marginal PGF of the
stationary `Poissonian Binomial(m, q, c)` INAR(1) model on `[0, 1]`. -/
theorem pgf_backwardStationaryLaw_kempPoissonianBinomialMeasure_eq_exp {α : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (m : ℕ) {q c : ℝ}
    (hq0 : 0 < q) (hq1 : q < 1) (hc0 : 0 < c) (hc1 : c < 1) {z : ℝ} (hz : z ∈ Set.Icc (0 : ℝ) 1) :
    pgf id (backwardStationaryLaw α (kempPoissonianBinomialMeasure m q c)) z =
      Real.exp (-poBinLogPGF α m q c z) := by
  let p_j : ℕ → unitInterval := fun j ↦ ⟨c * q ^ j, kempProb_mem hq0.le hq1.le hc0.le hc1.le j⟩
  rw [backwardStationaryLaw_kempPoissonianBinomialMeasure_eq_convPrefix hα0 hα1 m hq0 hq1 hc0 hc1,
    pgf_convPrefix (fun j _ ↦ isProbabilityMeasure_backwardStationaryLaw hα0 hα1 _
      (integrable_binomial _)) (abs_le.mpr ⟨by linarith [hz.1], hz.2⟩),
    Finset.prod_congr rfl (fun j _ ↦ pgf_backwardStationaryLaw_binomial_one_eq_exp hα0 hα1
      (mul_pos hc0 (pow_pos hq0 j)) (kempProb_lt_one hq0.le hq1.le hc0.le hc1 j) hz),
    ← Real.exp_sum, Finset.sum_neg_distrib]
  congr 2; let term : ℕ → ℕ → ℝ := fun j n ↦
    ((p_j j : ℝ) ^ (n + 1) / (((n + 1 : ℕ) : ℝ) * (1 - α ^ (n + 1)))) * (1 - z) ^ (n + 1)
  have hsum_j : ∀ j ∈ Finset.range m, Summable (term j) := fun j _ ↦
    (((summable_geometric_of_lt_one (p_j j).2.1
      (kempProb_lt_one hq0.le hq1.le hc0.le hc1 j)).comp_injective Nat.succ_injective).mul_left
      (1 - α)⁻¹).of_nonneg_of_le (fun n ↦ by
        dsimp [term]; have := sub_nonneg.mpr hz.2; have := (p_j j).2.1
        have := sub_pos.mpr (pow_lt_one₀ hα0.le hα1 (Nat.succ_ne_zero n)); positivity)
      (fun n ↦ by
        simpa [term] using bernoulliLogPGF_term_le hα0 hα1 (p_j j).2.1
          (sub_nonneg.mpr hz.2) (sub_le_self 1 hz.1) n)
  rw [← Summable.tsum_finsetSum hsum_j, poBinLogPGF_def]; exact tsum_congr fun n ↦ by
    have hqn_lt : q ^ (n + 1) < 1 := pow_lt_one₀ hq0.le hq1 (Nat.succ_ne_zero n)
    have h1q : 1 - q ^ (n + 1) ≠ 0 := (sub_pos.mpr hqn_lt).ne'
    have hq1_ne : q ^ (n + 1) - 1 ≠ 0 := hqn_lt.ne.imp sub_eq_zero.mp
    simp_rw [term, ← Finset.sum_mul, ← Finset.sum_div,
      show ∀ j : ℕ, (p_j j : ℝ) ^ (n + 1) = c ^ (n + 1) * (q ^ (n + 1)) ^ j by
        intro j; dsimp [p_j]; rw [mul_pow, ← pow_mul, mul_comm j (n + 1), pow_mul],
      ← Finset.mul_sum, geom_sum_eq hqn_lt.ne m, ← pow_mul, mul_comm (n + 1) m]
    push_cast; field_simp; ring
/-- Component Bernoulli stationary PMF `q_r^{(j)}` (`\label{pmf_Bernj}`) and marginal convolution
PMF (`\label{pmf_Bo_Bin_inar}`) of the stationary `Poissonian Binomial(m, q, c)` INAR(1) model. -/
theorem backwardStationaryLaw_kempPoissonianBinomialMeasure_real_singleton {α : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (m : ℕ) {q c : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (hc0 : 0 < c) (hc1 : c < 1) (j r : ℕ) : (backwardStationaryLaw α (ProbabilityTheory.binomial 1
        ⟨c * q ^ j, kempProb_mem hq0.le hq1.le hc0.le hc1.le j⟩)).real {r} =
      (∑' k : ℕ, (-1 : ℝ) ^ (k - r) * (k.choose r : ℝ) * (c * q ^ j) ^ k * α ^ (k.choose 2) /
        ∏ l ∈ Finset.Icc 1 k, (1 - α ^ l)) ∧
    (backwardStationaryLaw α (kempPoissonianBinomialMeasure m q c)).real {r} =
      (convPrefix (fun i : ℕ ↦ backwardStationaryLaw α (ProbabilityTheory.binomial 1
          ⟨c * q ^ i, kempProb_mem hq0.le hq1.le hc0.le hc1.le i⟩)) m).real {r} :=
  ⟨backwardStationaryLaw_bernoulli_real_singleton hα0 hα1 (mul_pos hc0 (pow_pos hq0 j))
    (kempProb_lt_one hq0.le hq1.le hc0.le hc1 j) r, by
    rw [backwardStationaryLaw_kempPoissonianBinomialMeasure_eq_convPrefix
      hα0 hα1 m hq0 hq1 hc0 hc1]⟩
/-- One-step transition probability for the INAR(1) chain with `Poissonian Binomial(m, q, c)`
innovations (`\label{Tran_Po_Bin}`), with lower summation index `k - m = max (k - m) 0` in `ℕ`. -/
theorem inar1Kernel_kempPoissonianBinomialMeasure_real_singleton {α : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (m : ℕ) {q c : ℝ}
    (hq0 : 0 < q) (hq1 : q < 1) (hc0 : 0 < c) (hc1 : c < 1) (l k : ℕ) :
    (inar1Kernel α (kempPoissonianBinomialMeasure m q c) l).real {k} =
      ∑ j ∈ Finset.Icc (k - m) (min l k), (l.choose j : ℝ) * α ^ j * (1 - α) ^ (l - j) *
          (kempPoissonianBinomialMeasure m q c).real {k - j} := by
  have hq := Icc_unit_of_Ioo hq0 hq1; have hc := Icc_unit_of_Ioo hc0 hc1
  have _ := isProbabilityMeasure_kempPoissonianBinomialMeasure m hq hc
  rw [inar1Kernel_real_singleton ⟨hα0.le, hα1.le⟩ _ l k]; symm; refine Finset.sum_subset
    (fun j hj ↦ Finset.mem_Iic.mpr (Finset.mem_Icc.mp hj).2) fun j hj hnot ↦ ?_
  rw [Finset.mem_Iic] at hj; rw [Finset.mem_Icc, not_and_or, not_le, not_le] at hnot
  rcases hnot with hlt | hgt
  · rw [kempPoissonianBinomialMeasure_real_singleton m hq hc hq1 (k - j),
      Finset.Icc_eq_empty_of_lt (by omega : m < k - j), Finset.sum_empty, mul_zero]
  · exact absurd hj (not_le.mpr hgt)
/-- `k`-step conditional PGF and law decomposition (`main.tex` lines 1106–1115) for the INAR(1)
process with `Poissonian Binomial(m, q, c)` innovations. -/
theorem inar1Kernel_pow_kempPoissonianBinomialMeasure {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (m : ℕ) {q c : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (hc0 : 0 < c) (hc1 : c < 1) (k n : ℕ) :
    ((inar1Kernel α (kempPoissonianBinomialMeasure m q c)) ^ k) n =
      ProbabilityTheory.binomial n ⟨α ^ k, ⟨pow_nonneg hα0.le k, pow_le_one₀ hα0.le hα1.le⟩⟩ ∗
        convPrefix (fun j : ℕ ↦ kempPoissonianBinomialMeasure k α (c * q ^ j)) m ∧
    ∀ z ∈ Set.Icc (-1 : ℝ) 1,
      pgf id (((inar1Kernel α (kempPoissonianBinomialMeasure m q c)) ^ k) n) z =
        (1 - α ^ k + α ^ k * z) ^ n *
          ∏ j ∈ Finset.range m, ∏ i ∈ Finset.range k, (1 - c * q ^ j * α ^ i * (1 - z)) := by
  have hα : α ∈ Set.Icc (0 : ℝ) 1 := ⟨hα0.le, hα1.le⟩
  have hq := Icc_unit_of_Ioo hq0 hq1; have hc := Icc_unit_of_Ioo hc0 hc1
  let μ := kempPoissonianBinomialMeasure m q c
  have _ := isProbabilityMeasure_kempPoissonianBinomialMeasure m hq hc
  have hpj := fun j ↦ kempProb_mem hq0.le hq1.le hc0.le hc1.le j
  have hprob_j := fun j ↦ isProbabilityMeasure_kempPoissonianBinomialMeasure k hα (hpj j)
  have _ := isProbabilityMeasure_convPrefix (n := m) fun j _ ↦ hprob_j j
  have hlaw : ((inar1Kernel α μ) ^ k) n =
      ProbabilityTheory.binomial n ⟨α ^ k, pow_Icc_unit hα0 hα1 k⟩ ∗
        convPrefix (fun j : ℕ ↦ kempPoissonianBinomialMeasure k α (c * q ^ j)) m := by
    rw [inar1Kernel_pow_apply hα μ k n, binomialThinKernel_apply (pow_Icc_unit hα0 hα1 k)]
    congr 1; refine measure_eq_of_pgf_eqOn fun z hz ↦ ?_
    have hz1 : |z| ≤ 1 := abs_le.mpr ⟨hz.1.le, hz.2.le⟩
    rw [pgf_kStepInnovationLaw hα μ k hz1, pgf_convPrefix (fun j _ ↦ hprob_j j) hz1,
      Finset.prod_congr rfl fun i _ ↦ pgf_kempPoissonianBinomialMeasure m hq hc _,
      Finset.prod_congr rfl fun j _ ↦ pgf_kempPoissonianBinomialMeasure k hα (hpj j) z,
      Finset.prod_comm]
    exact Finset.prod_congr rfl fun j _ ↦ Finset.prod_congr rfl fun i _ ↦ by ring
  refine ⟨hlaw, fun z hz ↦ ?_⟩
  rw [hlaw, Measure.pgf_conv_of_abs_le_one _ _ (abs_le.mpr hz), pgf_binomial,
    pgf_convPrefix (fun j _ ↦ hprob_j j) (abs_le.mpr hz)]; congr 1
  exact Finset.prod_congr rfl fun j _ ↦ pgf_kempPoissonianBinomialMeasure k hα (hpj j) z
/-- Mean, variance, dispersion index, and strict underdispersion of the stationary `Poissonian
Binomial(m, q, c)` INAR(1) marginal law (`main.tex` lines 1117–1135, where `n` is printed in place
of `m`). -/
theorem mean_variance_dispersion_backwardStationaryLaw_kempPoissonianBinomialMeasure
    {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) {m : ℕ} (hm : 1 ≤ m) {q c : ℝ}
    (hq0 : 0 < q) (hq1 : q < 1) (hc0 : 0 < c) (hc1 : c < 1) :
    let ν := backwardStationaryLaw α (kempPoissonianBinomialMeasure m q c)
    countMean ν = (1 - q ^ m) * c / ((1 - α) * (1 - q)) ∧
    countVariance ν = (1 - q ^ m) * c / ((1 - α) * (1 - q)) -
      (1 - q ^ (2 * m)) * c ^ 2 / ((1 - α ^ 2) * (1 - q ^ 2)) ∧
    dispersionIndex ν = 1 - (1 + q ^ m) * c / ((1 + α) * (1 + q)) ∧ IsUnderdispersed ν := by
  let μ := kempPoissonianBinomialMeasure m q c
  have hq := Icc_unit_of_Ioo hq0 hq1; have hc := Icc_unit_of_Ioo hc0 hc1
  have _ := isProbabilityMeasure_kempPoissonianBinomialMeasure m hq hc
  obtain ⟨hmean_eq, hvar_eq, hund_eq⟩ := remark_3_mean_variance_underdispersed hα0 hα1 μ
    (integrable_pow_natCast_kempPoissonianBinomialMeasure m 2 hq hc)
  have hμ_mean : countMean μ = (1 - q ^ m) * c / (1 - q) :=
    countMean_def μ ▸ integral_natCast_kempPoissonianBinomialMeasure m hq0.le hq1 hc
  have h1α : 1 - α ≠ 0 := (sub_pos.mpr hα1).ne'; have h1q : 1 - q ≠ 0 := (sub_pos.mpr hq1).ne'
  have h1α2 : 1 - α ^ 2 ≠ 0 := (sub_pos.mpr (pow_lt_one₀ hα0.le hα1 two_ne_zero)).ne'
  have h1q2 : 1 - q ^ 2 ≠ 0 := (sub_pos.mpr (pow_lt_one₀ hq0.le hq1 two_ne_zero)).ne'
  have hqm : 1 - q ^ m ≠ 0 := (sub_pos.mpr (pow_lt_one₀ hq0.le hq1 (Nat.ne_of_gt hm))).ne'
  have hmean : countMean (backwardStationaryLaw α μ) = (1 - q ^ m) * c / ((1 - α) * (1 - q)) := by
    rw [hmean_eq, hμ_mean, div_div, mul_comm (1 - q) (1 - α)]
  have hvar : countVariance (backwardStationaryLaw α μ) = (1 - q ^ m) * c / ((1 - α) * (1 - q)) -
      (1 - q ^ (2 * m)) * c ^ 2 / ((1 - α ^ 2) * (1 - q ^ 2)) := by
    rw [hvar_eq, hμ_mean, countVariance_def μ,
      variance_natCast_kempPoissonianBinomialMeasure m hq0.le hq1 hc]; field_simp; ring
  refine ⟨hmean, hvar, ?_, ?_⟩
  · rw [dispersionIndex_def, hmean, hvar,
      show 1 - q ^ (2 * m) = (1 - q ^ m) * (1 + q ^ m) by rw [mul_comm 2 m, pow_mul]; ring,
      show 1 - q ^ 2 = (1 - q) * (1 + q) by ring, show 1 - α ^ 2 = (1 - α) * (1 + α) by ring]
    have : 1 + α ≠ 0 := by linarith
    have : 1 + q ≠ 0 := by linarith
    field_simp
  · rw [hund_eq, isUnderdispersed_def, countVariance_def, countMean_def]
    exact variance_lt_integral_kempPoissonianBinomialMeasure hm hq0 hq1 hc0 hc1.le
/-- Counterexample (`main.tex` lines 1120–1134) at `m = 2`, `n = 1`, `α = 1 / 2`, `q = 1 / 2`,
`c = 1 / 2` showing that all five printed `q^n`/`q^{2n}` formulas for `μ_ε`, `σ_ε^2`, `μ_X`,
`σ_X^2`, and `I_X` fail when the unbound parameter `n` differs from `m`. -/
theorem kempPoissonianBinomial_printed_n_errata_witness :
    let q : ℝ := 1 / 2
    let c : ℝ := 1 / 2
    let α : ℝ := 1 / 2
    let n : ℕ := 1
    let μ := kempPoissonianBinomialMeasure 2 q c
    let ν := backwardStationaryLaw α μ
    countMean μ ≠ (1 - q ^ n) * c / (1 - q) ∧
    countVariance μ ≠ (1 - q ^ n) * c / (1 - q) - (1 - q ^ (2 * n)) * c ^ 2 / (1 - q ^ 2) ∧
    countMean ν ≠ (1 - q ^ n) * c / ((1 - α) * (1 - q)) ∧
    countVariance ν ≠ (1 - q ^ n) * c / ((1 - α) * (1 - q)) -
      (1 - q ^ (2 * n)) * c ^ 2 / ((1 - α ^ 2) * (1 - q ^ 2)) ∧
    dispersionIndex ν ≠ 1 - (1 + q ^ n) * c / ((1 + α) * (1 + q)) := by
  have hq : (1 / 2 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hc : (1 / 2 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hμ_mean : countMean (kempPoissonianBinomialMeasure 2 (1 / 2) (1 / 2)) =
      (1 - (1 / 2 : ℝ) ^ 2) * (1 / 2) / (1 - 1 / 2) := by
    rw [countMean_def]
    exact integral_natCast_kempPoissonianBinomialMeasure 2 (by norm_num) (by norm_num) hc
  have hμ_var : countVariance (kempPoissonianBinomialMeasure 2 (1 / 2) (1 / 2)) =
      (1 - (1 / 2 : ℝ) ^ 2) * (1 / 2) / (1 - 1 / 2) -
        (1 - (1 / 2 : ℝ) ^ (2 * 2)) * (1 / 2) ^ 2 / (1 - (1 / 2) ^ 2) := by
    rw [countVariance_def]
    exact variance_natCast_kempPoissonianBinomialMeasure 2 (by norm_num) (by norm_num) hc
  obtain ⟨hm, hv, hi, _⟩ :=
    mean_variance_dispersion_backwardStationaryLaw_kempPoissonianBinomialMeasure
      (α := 1 / 2) (m := 2) (q := 1 / 2) (c := 1 / 2)
      (by norm_num) (by norm_num) (by decide) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num)
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [hμ_mean]; norm_num
  · rw [hμ_var]; norm_num
  · rw [hm]; norm_num
  · rw [hv]; norm_num
  · rw [hi]; norm_num
private noncomputable def poBinCoeff (α : ℝ) (m : ℕ) (q c : ℝ) (k : ℕ) : ℝ :=
  if k = 0 then 0 else ((1 - q ^ (m * k)) / (1 - q ^ k)) * (c ^ k / ((k : ℝ) * (1 - α ^ k)))
private lemma summable_abs_poBinCoeff {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (m : ℕ)
    {q c r : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (hc0 : 0 < c) (hr0 : 0 ≤ r) (hcr : c * r < 1) :
    Summable fun n : ℕ ↦ |poBinCoeff α m q c (n + 1)| * r ^ (n + 1) := by
  refine (((summable_geometric_of_lt_one (mul_nonneg hc0.le hr0) hcr).comp_injective
    Nat.succ_injective).mul_left ((1 - q) * (1 - α))⁻¹).of_nonneg_of_le (fun _ ↦ by positivity)
    fun n ↦ ?_
  have hq_le : 1 - q ≤ 1 - q ^ (n + 1) := by
    have : q ^ (n + 1) ≤ q := by
      simpa [pow_one] using pow_le_pow_of_le_one hq0.le hq1.le (Nat.le_add_left 1 n)
    linarith
  have h1q : 0 < 1 - q := sub_pos.mpr hq1; have h1α : 0 < 1 - α := sub_pos.mpr hα1
  have hqn_pos : 0 < 1 - q ^ (n + 1) := sub_pos.mpr (pow_lt_one₀ hq0.le hq1 (Nat.succ_ne_zero n))
  have hαn_pos : 0 < 1 - α ^ (n + 1) := sub_pos.mpr (pow_lt_one₀ hα0.le hα1 (Nat.succ_ne_zero n))
  have hqm : 0 ≤ 1 - q ^ (m * (n + 1)) := sub_nonneg.mpr (pow_le_one₀ hq0.le hq1.le)
  simp only [poBinCoeff, Nat.succ_ne_zero, ↓reduceIte, Nat.cast_add, Nat.cast_one]
  rw [abs_of_nonneg (by positivity)]
  have hden_ge : (1 - q) * (1 - α) ≤ (1 - q ^ (n + 1)) * ((n + 1 : ℝ) * (1 - α ^ (n + 1))) :=
    mul_le_mul hq_le (by simpa using one_sub_le_succ_mul_one_sub_pow hα0.le hα1 n)
      h1α.le (by positivity)
  calc (((1 - q ^ (m * (n + 1))) / (1 - q ^ (n + 1))) *
        (c ^ (n + 1) / ((n + 1 : ℝ) * (1 - α ^ (n + 1))))) * r ^ (n + 1)
      = ((1 - q ^ (m * (n + 1))) * (c * r) ^ (n + 1)) /
          ((1 - q ^ (n + 1)) * ((n + 1 : ℝ) * (1 - α ^ (n + 1)))) := by
        rw [div_mul_div_comm, div_mul_eq_mul_div, mul_pow]; ring
    _ ≤ (1 * (c * r) ^ (n + 1)) / ((1 - q) * (1 - α)) :=
        div_le_div₀ (by positivity)
          (mul_le_mul_of_nonneg_right (sub_le_self 1 (pow_nonneg hq0.le _)) (by positivity))
          (by positivity) hden_ge
    _ = ((1 - q) * (1 - α))⁻¹ * (c * r) ^ (n + 1) := by ring
/-- Logarithmic PGF identity `-Real.log (pgf id ν_PB z) = poBinLogPGF α m q c z` on `[0, 1]`
(`log_Po_Bin`), higher-derivative series (`derive_phi_1`) on `(0, 2)`, values at `z = 1`
(`phi_1 at 1`), PGF recursion (`derive-varphi1`), factorial moments (`fact_mom_Po_Bin`), factorial
cumulants (`fact_cum_Po_Bin`), and cumulants (`cum_P0_Bin`) for `Poissonian Binomial(m, q, c)`. -/
theorem poBin_derivatives_moments_and_cumulants {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (m : ℕ) {q c : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (hc0 : 0 < c) (hc1 : c < 1) :
    let ν := backwardStationaryLaw α (kempPoissonianBinomialMeasure m q c)
    (∀ z ∈ Set.Icc (0 : ℝ) 1, -Real.log (pgf id ν z) = poBinLogPGF α m q c z) ∧
    (∀ r : ℕ, 1 ≤ r → ∀ z ∈ Set.Ioo (0 : ℝ) 2, iteratedDeriv r (poBinLogPGF α m q c) z =
      (-1 : ℝ) ^ r * ∑' k : ℕ, ((1 - q ^ (m * (k + r))) / (1 - q ^ (k + r))) *
        (c ^ (k + r) / (1 - α ^ (k + r))) *
        (((k + r - 1).factorial : ℝ) / (k.factorial : ℝ)) * (1 - z) ^ k) ∧
    (∀ r : ℕ, 1 ≤ r → iteratedDeriv r (poBinLogPGF α m q c) 1 =
      (-1 : ℝ) ^ r * ((1 - q ^ (m * r)) * c ^ r / ((1 - q ^ r) * (1 - α ^ r))) *
        ((r - 1).factorial : ℝ)) ∧
    (∀ r : ℕ, 1 ≤ r → ∀ z ∈ Set.Ioo (0 : ℝ) 1, iteratedDeriv r (pgf id ν) z =
      -∑ j ∈ Finset.range r, ((r - 1).choose j : ℝ) *
        iteratedDeriv j (pgf id ν) z * iteratedDeriv (r - j) (poBinLogPGF α m q c) z) ∧
    (∀ r : ℕ, 1 ≤ r → factorialMoment (fun k : ℕ ↦ (k : ℝ)) r ν =
      -∑ j ∈ Finset.range r, ((r - 1).choose j : ℝ) *
        factorialMoment (fun k : ℕ ↦ (k : ℝ)) j ν * iteratedDeriv (r - j) (poBinLogPGF α m q c) 1) ∧
    (∀ r : ℕ, 1 ≤ r → factorialCumulant ν r =
      (-1 : ℝ) ^ (r + 1) * ((r - 1).factorial : ℝ) * (1 - q ^ (m * r)) * c ^ r /
        ((1 - q ^ r) * (1 - α ^ r))) ∧
    (∀ r : ℕ, 1 ≤ r → countCumulant ν r = ∑ j ∈ Finset.Icc 1 r, (Nat.stirlingSecond r j : ℝ) *
      ((-1 : ℝ) ^ (j + 1) * ((j - 1).factorial : ℝ) * (1 - q ^ (m * j)) * c ^ j /
        ((1 - q ^ j) * (1 - α ^ j)))) := by
  let μ := kempPoissonianBinomialMeasure m q c; let ν := backwardStationaryLaw α μ
  have hq := Icc_unit_of_Ioo hq0 hq1; have hc := Icc_unit_of_Ioo hc0 hc1
  have _ := isProbabilityMeasure_kempPoissonianBinomialMeasure m hq hc
  have _ := isProbabilityMeasure_backwardStationaryLaw hα0 hα1 μ
    (by simpa [pow_one] using integrable_pow_natCast_kempPoissonianBinomialMeasure m 1 hq hc)
  have hpgf_exp : ∀ z ∈ Set.Icc (0 : ℝ) 1, pgf id ν z = Real.exp (-poBinLogPGF α m q c z) :=
    fun z hz ↦ pgf_backwardStationaryLaw_kempPoissonianBinomialMeasure_eq_exp
      hα0 hα1 m hq0 hq1 hc0 hc1 hz
  obtain ⟨hd_phi, hd_one, hd_pgf, hfm, hfc⟩ := logPGF_series_corollaries (ν := ν)
    (b := poBinCoeff α m q c) (phi := poBinLogPGF α m q c) (by simp [poBinCoeff])
    ((summable_abs_poBinCoeff hα0 hα1 m hq0 hq1 hc0 zero_le_one (by simpa using hc1)).congr
      fun n ↦ by simp)
    (fun z ↦ by rw [poBinLogPGF_def]; exact tsum_congr fun n ↦ by simp [poBinCoeff]) hpgf_exp
  have hfc_eq : ∀ j : ℕ, 1 ≤ j →
      factorialCumulant ν j = (-1 : ℝ) ^ (j + 1) * ((j - 1).factorial : ℝ) * (1 - q ^ (m * j)) *
        c ^ j / ((1 - q ^ j) * (1 - α ^ j)) := fun j hj ↦ by
    have hj0 : (j : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hj)
    rw [hfc hj]; simp only [poBinCoeff, Nat.ne_of_gt hj, ↓reduceIte, nat_factorial_eq_mul_pred hj]
    field_simp
  refine ⟨fun z hz ↦ by rw [hpgf_exp z hz, Real.log_exp, neg_neg], fun r hr z hz ↦ ?_,
    fun r hr ↦ ?_, fun r hr z hz ↦ hd_pgf hr hz, fun r hr ↦ ?_, hfc_eq, fun r hr ↦ ?_⟩
  · rw [hd_phi hr hz]; congr 1; exact tsum_congr fun k ↦ by
      have hkr_ne : ((k + r : ℕ) : ℝ) ≠ 0 := by positivity
      simp only [poBinCoeff, show k + r ≠ 0 by omega, ↓reduceIte]; field_simp
  · rw [hd_one hr]; simp only [poBinCoeff, Nat.ne_of_gt hr, ↓reduceIte]
    have hr_ne : (r : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hr); field_simp
  · exact hfm hr (integrable_pow_backwardStationaryLaw hα0 hα1 μ hr
      (integrable_pow_natCast_kempPoissonianBinomialMeasure m r hq hc))
  · exact backwardStationaryLaw_countCumulant_eq_sum_of_fc hα0 hα1
      (fun k ↦ integrable_pow_natCast_kempPoissonianBinomialMeasure m k hq hc) hfc_eq hr
/-- Raw moments of the stationary `Poissonian Binomial(m, q, c)` INAR(1) law
(Section 6, lines 1195–1197) for `1 ≤ r`: finiteness (`Integrable`) and Stirling conversion
from factorial moments via `\label{momfacmom}` and `\label{Stirling_2}`. -/
theorem moment_backwardStationaryLaw_kempPoissonianBinomialMeasure {α : ℝ} (hα0 : 0 < α)
    (hα1 : α < 1) (m : ℕ) {q c : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (hc0 : 0 < c) (hc1 : c < 1)
    {r : ℕ} (hr : 1 ≤ r) :
    let ν := backwardStationaryLaw α (kempPoissonianBinomialMeasure m q c)
    Integrable (fun k : ℕ ↦ (k : ℝ) ^ r) ν ∧
    moment (fun k : ℕ ↦ (k : ℝ)) r ν = ∑ j ∈ Finset.Icc 1 r, (Nat.stirlingSecond r j : ℝ) *
      factorialMoment (fun k : ℕ ↦ (k : ℝ)) j ν := by
  let μ := kempPoissonianBinomialMeasure m q c
  have hq := Icc_unit_of_Ioo hq0 hq1; have hc := Icc_unit_of_Ioo hc0 hc1
  have _ := isProbabilityMeasure_kempPoissonianBinomialMeasure m hq hc
  have _ := isProbabilityMeasure_backwardStationaryLaw hα0 hα1 μ
    (by simpa [pow_one] using integrable_pow_natCast_kempPoissonianBinomialMeasure m 1 hq hc)
  have hint := integrable_pow_backwardStationaryLaw hα0 hα1 μ hr
    (integrable_pow_natCast_kempPoissonianBinomialMeasure m r hq hc)
  exact ⟨hint, moment_natCast_eq_sum_stirlingSecond_factorialMoment hr hint⟩
/-- FCGF series representation (Section 6, lines 1199–1203) for the stationary `Poissonian
Binomial(m, q, c)` INAR(1) model, valid on the open disk `|t| < c⁻¹`. -/
theorem hasSum_log_pgf_one_add_backwardStationaryLaw_kempPoissonianBinomialMeasure
    {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (m : ℕ) {q c : ℝ}
    (hq0 : 0 < q) (hq1 : q < 1) (hc0 : 0 < c) (hc1 : c < 1) {t : ℝ} (ht : |t| < c⁻¹) :
    HasSum (fun n : ℕ ↦
        ((-1 : ℝ) ^ (n + 2) * (n.factorial : ℝ) * (1 - q ^ (m * (n + 1))) * c ^ (n + 1) /
          ((1 - q ^ (n + 1)) * (1 - α ^ (n + 1)))) *
          (t ^ (n + 1) / ((n + 1).factorial : ℝ)))
      (Real.log (pgf id
        (backwardStationaryLaw α (kempPoissonianBinomialMeasure m q c)) (1 + t))) := by
  let μ := kempPoissonianBinomialMeasure m q c; let ν := backwardStationaryLaw α μ
  have hq := Icc_unit_of_Ioo hq0 hq1; have hc := Icc_unit_of_Ioo hc0 hc1
  have _ := isProbabilityMeasure_kempPoissonianBinomialMeasure m hq hc
  have _ := isProbabilityMeasure_backwardStationaryLaw hα0 hα1 μ
    (by simpa [pow_one] using integrable_pow_natCast_kempPoissonianBinomialMeasure m 1 hq hc)
  have hs := hasSum_log_pgf_one_add_of_logPGF
    (integrableExpSet_id_map_cast_backwardStationaryLaw_kempPoissonianBinomialMeasure
      hα0 hα1 m hq0 hq1 hc0 hc1)
    (b := poBinCoeff α m q c) (phi := poBinLogPGF α m q c) (by simp [poBinCoeff])
    ((one_lt_inv₀ hc0).mpr hc1) (fun r hr0 hrc ↦ summable_abs_poBinCoeff hα0 hα1 m hq0 hq1 hc0
      hr0.le (by have := mul_lt_mul_of_pos_left hrc hc0; rwa [mul_inv_cancel₀ hc0.ne'] at this))
    (fun z ↦ by rw [poBinLogPGF_def]; exact tsum_congr fun n ↦ by simp [poBinCoeff])
    (fun z hz ↦ pgf_backwardStationaryLaw_kempPoissonianBinomialMeasure_eq_exp
      hα0 hα1 m hq0 hq1 hc0 hc1 hz) ht
  refine hs.congr_fun fun n ↦ ?_
  have hfac : ((n + 1).factorial : ℝ) = ((n + 1 : ℕ) : ℝ) * (n.factorial : ℝ) := by
    exact_mod_cast Nat.factorial_succ n
  have hn1 : ((n + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  simp only [poBinCoeff, Nat.succ_ne_zero, ↓reduceIte]
  rw [hfac]
  push_cast
  field_simp
end PoissonianBinomial
/-! ### Section 7: Stationary INAR(1) processes with Heine(λ, q) innovations -/
section Heine
private lemma heineBeta_pos {lam q : ℝ} (hlam : 0 < lam) (hq0 : 0 < q) (j : ℕ) :
    0 < heineBeta lam q j := by rw [heineBeta_def]; positivity
private lemma heineBeta_lt_one {lam q : ℝ} (hlam : 0 < lam) (hq0 : 0 < q) (j : ℕ) :
    heineBeta lam q j < 1 := by
  rw [heineBeta_def, div_lt_one (by positivity)]; linarith [mul_pos hlam (pow_pos hq0 j)]
/-- Membership of `heineBeta lam q j` in `[0, 1]` for `lam > 0` and `q > 0`. -/
theorem heineBeta_mem {lam q : ℝ} (hlam : 0 < lam) (hq0 : 0 < q) (j : ℕ) :
    heineBeta lam q j ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨(heineBeta_pos hlam hq0 j).le, (heineBeta_lt_one hlam hq0 j).le⟩
private lemma heineBeta_le_mul_pow {lam q : ℝ} (hlam : 0 < lam) (hq0 : 0 < q) (j : ℕ) :
    heineBeta lam q j ≤ lam * q ^ j := by
  rw [heineBeta_def]; exact div_le_self (by positivity) (by linarith [mul_pos hlam (pow_pos hq0 j)])
private lemma heineBeta_le_zero {lam q : ℝ} (hlam : 0 < lam) (hq0 : 0 < q) (hq1 : q < 1) (j : ℕ) :
    heineBeta lam q j ≤ heineBeta lam q 0 := by
  rw [heineBeta_def, heineBeta_def, pow_zero, mul_one,
    div_le_div_iff₀ (by positivity) (by positivity)]
  have : q ^ j ≤ 1 := pow_le_one₀ hq0.le hq1.le; nlinarith [mul_pos hlam (pow_pos hq0 j)]
/-- Power sum `B_n = ∑_{j=0}^∞ β_j^n` of the Heine Bernoulli parameters (`main.tex` line 1286). -/
noncomputable def heineBetaPowerSum (lam q : ℝ) (n : ℕ) : ℝ := ∑' j : ℕ, (heineBeta lam q j) ^ n
theorem heineBetaPowerSum_def (lam q : ℝ) (n : ℕ) :
    heineBetaPowerSum lam q n = ∑' j : ℕ, (heineBeta lam q j) ^ n := by rw [heineBetaPowerSum]
/-- Summability and geometric upper bound `B_n ≤ λ^n / (1 - q^n)` (`\label{B_inequal}`). -/
theorem summable_and_heineBetaPowerSum_le {lam q : ℝ} (hlam : 0 < lam) (hq0 : 0 < q) (hq1 : q < 1)
    {n : ℕ} (hn : 1 ≤ n) : Summable (fun j : ℕ ↦ (heineBeta lam q j) ^ n) ∧
      heineBetaPowerSum lam q n ≤ lam ^ n / (1 - q ^ n) := by
  have hqn : q ^ n < 1 := pow_lt_one₀ hq0.le hq1 (Nat.ne_of_gt hn)
  have hdom := (summable_geometric_of_lt_one (pow_nonneg hq0.le n) hqn).mul_left (lam ^ n)
  have hle : ∀ j : ℕ, (heineBeta lam q j) ^ n ≤ lam ^ n * (q ^ n) ^ j := fun j ↦
    (pow_le_pow_left₀ (heineBeta_pos hlam hq0 j).le (heineBeta_le_mul_pow hlam hq0 j) n).trans_eq
      (by rw [mul_pow, ← pow_mul, mul_comm j n, pow_mul])
  have hs := hdom.of_nonneg_of_le (fun j ↦ pow_nonneg (heineBeta_pos hlam hq0 j).le n) hle
  refine ⟨hs, ?_⟩; rw [heineBetaPowerSum_def]; exact (hs.tsum_le_tsum hle hdom).trans_eq
    (by rw [tsum_mul_left, tsum_geometric_of_lt_one (pow_nonneg hq0.le n) hqn, div_eq_mul_inv])
private lemma summable_abs_heineBetaPowerSum_succ {lam q r : ℝ} (hlam : 0 < lam) (hq0 : 0 < q)
    (hq1 : q < 1) (hr0 : 0 ≤ r) (hr : heineBeta lam q 0 * r < 1) :
    Summable fun n : ℕ ↦ |heineBetaPowerSum lam q (n + 1)| * r ^ (n + 1) := by
  refine ((summable_geometric_of_lt_one (mul_nonneg (heineBeta_pos hlam hq0 0).le hr0)
    hr).mul_left (lam / (1 - q) * r)).of_nonneg_of_le (fun _ ↦ by positivity) fun n ↦ ?_
  rw [heineBetaPowerSum_def,
    abs_of_nonneg (tsum_nonneg fun j ↦ pow_nonneg (heineBeta_pos hlam hq0 j).le _)]
  have hdom := ((summable_geometric_of_lt_one hq0.le hq1).mul_left lam).mul_left
    ((heineBeta lam q 0) ^ n)
  have hB : ∑' j : ℕ, (heineBeta lam q j) ^ (n + 1) ≤ (heineBeta lam q 0) ^ n * (lam / (1 - q)) :=
    ((summable_and_heineBetaPowerSum_le hlam hq0 hq1 (Nat.succ_pos n)).1.tsum_le_tsum
      (fun j ↦ (pow_succ (heineBeta lam q j) n).symm ▸ mul_le_mul (pow_le_pow_left₀
        (heineBeta_pos hlam hq0 j).le (heineBeta_le_zero hlam hq0 hq1 j) n)
        (heineBeta_le_mul_pow hlam hq0 j) (heineBeta_pos hlam hq0 j).le
        (pow_nonneg (heineBeta_pos hlam hq0 0).le n)) hdom).trans_eq
      (by rw [tsum_mul_left, tsum_mul_left, tsum_geometric_of_lt_one hq0.le hq1, div_eq_mul_inv])
  calc (∑' j : ℕ, (heineBeta lam q j) ^ (n + 1)) * r ^ (n + 1)
      ≤ ((heineBeta lam q 0) ^ n * (lam / (1 - q))) * r ^ (n + 1) := by gcongr
    _ = (lam / (1 - q) * r) * (heineBeta lam q 0 * r) ^ n := by rw [pow_succ', mul_pow]; ring
/-- Log-PGF series `-\ln \varphi_X(z)` (`\label{Heine2}`) for the stationary `Heine(lam, q)`
INAR(1) model. -/
noncomputable def heineLogPGF (α lam q z : ℝ) : ℝ :=
  ∑' n : ℕ, (heineBetaPowerSum lam q (n + 1) / ((n + 1 : ℝ) * (1 - α ^ (n + 1)))) *
    (1 - z) ^ (n + 1)
theorem heineLogPGF_def (α lam q z : ℝ) :
    heineLogPGF α lam q z = ∑' n : ℕ,
      (heineBetaPowerSum lam q (n + 1) / ((n + 1 : ℝ) * (1 - α ^ (n + 1)))) *
        (1 - z) ^ (n + 1) := by rw [heineLogPGF]
private lemma summable_abs_heineDoubleTerm {α lam q z : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hlam : 0 < lam) (hq0 : 0 < q) (hq1 : q < 1) (hz : z ∈ Set.Icc (-1 : ℝ) 1) :
    Summable fun p : ℕ × ℕ ↦ |-heineBeta lam q p.2 * α ^ p.1 * (1 - z)| := by
  refine (((summable_geometric_of_lt_one hα0.le hα1).mul_of_nonneg
    (summable_geometric_of_lt_one hq0.le hq1) (fun _ ↦ pow_nonneg hα0.le _)
    (fun _ ↦ pow_nonneg hq0.le _)).mul_left (2 * lam)).of_nonneg_of_le (fun _ ↦ abs_nonneg _)
    fun p ↦ ?_
  have h1z : |1 - z| ≤ 2 := abs_le.mpr ⟨by linarith [hz.2], by linarith [hz.1]⟩
  rw [abs_mul, abs_mul, abs_neg, abs_of_pos (heineBeta_pos hlam hq0 p.2),
    abs_of_nonneg (pow_nonneg hα0.le p.1)]
  exact (mul_le_mul (mul_le_mul_of_nonneg_right (heineBeta_le_mul_pow hlam hq0 p.2)
    (pow_nonneg hα0.le _)) h1z (abs_nonneg _) (by positivity)).trans_eq (by ring)
private lemma integrable_pow_natCast_heineMeasure {lam q : ℝ} (hlam : 0 < lam) (hq0 : 0 < q)
    (hq1 : q < 1) (r : ℕ) : Integrable (fun k : ℕ ↦ (k : ℝ) ^ r) (heineMeasure lam q) :=
  integrable_pow_of_integrableExpSet_univ (integrableExpSet_id_map_cast_heineMeasure hlam hq0 hq1) r
/-- Global exponential integrability of the real cast of
`backwardStationaryLaw α (heineMeasure lam q)`:
`integrableExpSet id (ν_Heine.map Nat.cast) = Set.univ`. -/
@[simp, grind =]
theorem integrableExpSet_id_map_cast_backwardStationaryLaw_heineMeasure {α : ℝ} (hα0 : 0 < α)
    (hα1 : α < 1) {lam q : ℝ} (hlam : 0 < lam) (hq0 : 0 < q) (hq1 : q < 1) :
    integrableExpSet id ((backwardStationaryLaw α
      (heineMeasure lam q)).map (Nat.cast : ℕ → ℝ)) = Set.univ := by
  have _ := isProbabilityMeasure_heineMeasure hlam hq0 hq1
  exact integrableExpSet_id_map_cast_backwardStationaryLaw_of_eq_univ hα0 hα1
    (integrableExpSet_id_map_cast_heineMeasure hlam hq0 hq1)
/-- **Theorem 8(1)** (`\label{Heine3}`, `\label{Heine1}`): double-product and Bernoulli-series
infinite product representations of the marginal PGF of the stationary `Heine(lam, q)` INAR(1)
model on `[-1, 1]`. -/
theorem pgf_backwardStationaryLaw_heineMeasure_eq_prod {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    {lam q : ℝ} (hlam : 0 < lam) (hq0 : 0 < q) (hq1 : q < 1) {z : ℝ} (hz : z ∈ Set.Icc (-1 : ℝ) 1) :
    HasProd (fun i : ℕ ↦ ∏' j : ℕ, (1 - heineBeta lam q j * α ^ i * (1 - z)))
      (pgf id (backwardStationaryLaw α (heineMeasure lam q)) z) ∧ HasProd (fun j : ℕ ↦ 1 + ∑' n : ℕ,
        (heineBeta lam q j) ^ (n + 1) * (z - 1) ^ (n + 1) * α ^ ((n + 1).choose 2) /
          ∏ l ∈ Finset.Icc 1 (n + 1), (1 - α ^ l))
      (pgf id (backwardStationaryLaw α (heineMeasure lam q)) z) := by
  let μ := heineMeasure lam q; have _ := isProbabilityMeasure_heineMeasure hlam hq0 hq1
  have hμ1 : Integrable (fun k : ℕ ↦ (k : ℝ)) μ := by
    simpa [pow_one] using integrable_pow_natCast_heineMeasure hlam hq0 hq1 1
  let a : ℕ → ℕ → ℝ := fun i j ↦ -heineBeta lam q j * α ^ i * (1 - z)
  have ha := summable_abs_heineDoubleTerm hα0 hα1 hlam hq0 hq1 hz
  have hprod_left := (hasProd_tprod_one_add_left_of_summable_abs (a := a) ha).2
  have hdouble_eq : (∏' p : ℕ × ℕ, (1 + a p.1 p.2)) = pgf id (backwardStationaryLaw α μ) z :=
    (hprod_left.congr_fun fun i ↦ by
      rw [← (hasProd_heineBeta_pgf_heineMeasure hlam hq0 hq1 (1 - α ^ i + α ^ i * z)).tprod_eq]
      exact tprod_congr fun j ↦ by dsimp [a]; ring).unique
      ((theorem_1_backwardStationaryLaw hα0 hα1 μ hμ1).2.2.1 z hz)
  refine ⟨hdouble_eq ▸ hprod_left.congr_fun fun i ↦ tprod_congr fun j ↦ by dsimp [a]; ring, ?_⟩
  obtain ⟨_, hprod_right⟩ := hasProd_tprod_one_add_right_of_summable_abs (a := a) ha
  rw [hdouble_eq] at hprod_right; refine hprod_right.congr_fun fun j ↦ ?_
  let p : ℝ := heineBeta lam q j
  have hqp := hasProd_one_add_mul_pow (-p) (by rwa [Real.norm_of_nonneg hα0.le]) (1 - z)
  rw [show (fun i : ℕ ↦ 1 + -p * α ^ i * (1 - z)) = fun i ↦ 1 + a i j by rfl,
    show -(-p) * (1 - z) = p * (1 - z) by ring] at hqp
  rw [hqp.tprod_eq]
  exact (pgf_backwardStationaryLaw_binomial_one_eq_one_add_tsum hα0 hα1
    (heineBeta_pos hlam hq0 j) (heineBeta_lt_one hlam hq0 j) z).symm.trans
    (pgf_backwardStationaryLaw_binomial_one_eq_qPochhammerInf hα0 hα1
      (heineBeta_pos hlam hq0 j) (heineBeta_lt_one hlam hq0 j) z)
/-- **Theorem 8(2)** (`\label{Heine5}`, `\label{Heine2}`): iterated-log exponential and
`B_n`-series exponential representations of the marginal PGF of the stationary `Heine(lam, q)`
INAR(1) model on `[0, 1]`. -/
theorem pgf_backwardStationaryLaw_heineMeasure_eq_exp {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    {lam q : ℝ} (hlam : 0 < lam) (hq0 : 0 < q) (hq1 : q < 1) {z : ℝ} (hz : z ∈ Set.Icc (0 : ℝ) 1) :
    pgf id (backwardStationaryLaw α (heineMeasure lam q)) z = Real.exp (-∑' j : ℕ, ∑' n : ℕ,
        ((heineBeta lam q j) ^ (n + 1) / ((n + 1 : ℝ) * (1 - α ^ (n + 1)))) * (1 - z) ^ (n + 1)) ∧
    pgf id (backwardStationaryLaw α (heineMeasure lam q)) z =
      Real.exp (-heineLogPGF α lam q z) := by
  have hz_Icc : z ∈ Set.Icc (-1 : ℝ) 1 := ⟨by linarith [hz.1], hz.2⟩
  let g : ℕ × ℕ → ℝ := fun q' ↦
    ((heineBeta lam q q'.1) ^ (q'.2 + 1) / ((q'.2 + 1 : ℝ) * (1 - α ^ (q'.2 + 1)))) *
      (1 - z) ^ (q'.2 + 1)
  have hg_nn : ∀ q', 0 ≤ g q' := fun q' ↦ by
    dsimp [g]; have := (heineBeta_pos hlam hq0 q'.1).le; have := sub_nonneg.mpr hz.2
    have := sub_pos.mpr (pow_lt_one₀ hα0.le hα1 (Nat.succ_ne_zero q'.2)); positivity
  have hg_sum : Summable g := (((summable_geometric_of_lt_one hq0.le hq1).mul_of_nonneg
    (summable_geometric_of_lt_one (heineBeta_pos hlam hq0 0).le (heineBeta_lt_one hlam hq0 0))
    (fun _ ↦ pow_nonneg hq0.le _) (fun _ ↦ pow_nonneg (heineBeta_pos hlam hq0 0).le _)).mul_left
    ((1 - α)⁻¹ * lam)).of_nonneg_of_le hg_nn fun q' ↦ by
      have hβ_pow : (heineBeta lam q q'.1) ^ (q'.2 + 1) ≤
          lam * (q ^ q'.1 * (heineBeta lam q 0) ^ q'.2) := by
        rw [pow_succ]; exact (mul_le_mul (pow_le_pow_left₀ (heineBeta_pos hlam hq0 q'.1).le
          (heineBeta_le_zero hlam hq0 hq1 q'.1) q'.2) (heineBeta_le_mul_pow hlam hq0 q'.1)
          (heineBeta_pos hlam hq0 q'.1).le (pow_nonneg (heineBeta_pos hlam hq0 0).le q'.2)).trans_eq
          (by ring)
      exact (bernoulliLogPGF_term_le hα0 hα1 (heineBeta_pos hlam hq0 q'.1).le
        (sub_nonneg.mpr hz.2) (sub_le_self 1 hz.1) q'.2).trans ((mul_le_mul_of_nonneg_left hβ_pow
          (inv_nonneg.mpr (sub_pos.mpr hα1).le)).trans_eq (by ring))
  have hexp_j : ∀ j : ℕ, Real.exp (-∑' n : ℕ, g (j, n)) =
      1 + ∑' n : ℕ, (heineBeta lam q j) ^ (n + 1) * (z - 1) ^ (n + 1) * α ^ ((n + 1).choose 2) /
        ∏ l ∈ Finset.Icc 1 (n + 1), (1 - α ^ l) := fun j ↦ by
    have h1 := pgf_backwardStationaryLaw_binomial_one_eq_exp hα0 hα1
      (heineBeta_pos hlam hq0 j) (heineBeta_lt_one hlam hq0 j) hz
    have h2 := pgf_backwardStationaryLaw_binomial_one_eq_one_add_tsum hα0 hα1
      (heineBeta_pos hlam hq0 j) (heineBeta_lt_one hlam hq0 j) z
    simpa [g] using h1.symm.trans h2
  have hHeine5 := tendsto_nhds_unique (((pgf_backwardStationaryLaw_heineMeasure_eq_prod hα0 hα1
    hlam hq0 hq1 hz_Icc).2.tendsto_prod_nat).congr fun N ↦ Finset.prod_congr rfl fun j _ ↦
      (hexp_j j).symm) (((Real.continuous_exp.tendsto _).comp
        ((summable_prod_of_nonneg hg_nn).mp hg_sum).2.hasSum.tendsto_sum_nat.neg).congr fun N ↦ by
          dsimp; rw [← Finset.sum_neg_distrib, Real.exp_sum])
  refine ⟨hHeine5, ?_⟩; rw [hHeine5, ← Summable.tsum_comm (f := fun j n ↦ g (j, n)) hg_sum,
    heineLogPGF_def]; congr 2; exact tsum_congr fun n ↦ by
      dsimp [g]; rw [tsum_mul_right, tsum_div_const, heineBetaPowerSum_def]
/-- Component Bernoulli stationary PMF `p_r^{(j)}` (`\label{pmf_Bernj1}`) and finite-convolution
PMF convergence (`\label{pmf_Heine_inar}`) for the stationary `Heine(lam, q)` INAR(1) model. -/
theorem backwardStationaryLaw_heineMeasure_real_singleton {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    {lam q : ℝ} (hlam : 0 < lam) (hq0 : 0 < q) (hq1 : q < 1) :
    (∀ j r : ℕ, (backwardStationaryLaw α (ProbabilityTheory.binomial 1
          ⟨heineBeta lam q j, heineBeta_mem hlam hq0 j⟩)).real {r} =
        ∑' k : ℕ, (-1 : ℝ) ^ (k - r) * (k.choose r : ℝ) * (heineBeta lam q j) ^ k *
          α ^ (k.choose 2) / ∏ l ∈ Finset.Icc 1 k, (1 - α ^ l)) ∧ (∀ r : ℕ,
      Tendsto (fun J : ℕ ↦ (convPrefix (fun j : ℕ ↦ backwardStationaryLaw α
          (ProbabilityTheory.binomial 1
            ⟨heineBeta lam q j, heineBeta_mem hlam hq0 j⟩)) (J + 1)).real {r})
        atTop (𝓝 ((backwardStationaryLaw α (heineMeasure lam q)).real {r}))) := by
  refine ⟨fun j r ↦ backwardStationaryLaw_bernoulli_real_singleton hα0 hα1
    (heineBeta_pos hlam hq0 j) (heineBeta_lt_one hlam hq0 j) r, fun r ↦ ?_⟩
  have _ := isProbabilityMeasure_heineMeasure hlam hq0 hq1
  have _ := isProbabilityMeasure_backwardStationaryLaw hα0 hα1 (heineMeasure lam q)
    (by simpa [pow_one] using integrable_pow_natCast_heineMeasure hlam hq0 hq1 1)
  have hprob_j : ∀ j : ℕ, IsProbabilityMeasure (backwardStationaryLaw α
      (ProbabilityTheory.binomial 1 ⟨heineBeta lam q j, heineBeta_mem hlam hq0 j⟩)) := fun j ↦
    isProbabilityMeasure_backwardStationaryLaw hα0 hα1 _ (integrable_binomial _)
  have : ∀ J : ℕ, IsProbabilityMeasure (convPrefix (fun j ↦ backwardStationaryLaw α
      (ProbabilityTheory.binomial 1 ⟨heineBeta lam q j, heineBeta_mem hlam hq0 j⟩)) (J + 1)) :=
    fun J ↦ isProbabilityMeasure_convPrefix fun j _ ↦ hprob_j j
  refine ProbabilityTheory.tendsto_real_singleton_of_tendsto_pgf_Ioo (C := 1)
    (Eventually.of_forall fun J ↦ by rw [probReal_univ])
    ⟨1 / 2, ⟨by norm_num, by norm_num⟩, fun t ht ↦ ?_⟩ r
  have ht_Icc : t ∈ Set.Icc (-1 : ℝ) 1 := ⟨by linarith [ht.1], ht.2.le.trans (by norm_num)⟩
  refine ((pgf_backwardStationaryLaw_heineMeasure_eq_prod hα0 hα1 hlam hq0 hq1
    ht_Icc).2.tendsto_prod_nat.comp (tendsto_add_atTop_nat 1)).congr fun J ↦ ?_
  dsimp; rw [pgf_convPrefix (fun j _ ↦ hprob_j j) (abs_le.mpr ht_Icc)]
  exact Finset.prod_congr rfl fun j _ ↦
    (pgf_backwardStationaryLaw_binomial_one_eq_one_add_tsum hα0 hα1
      (heineBeta_pos hlam hq0 j) (heineBeta_lt_one hlam hq0 j) t).symm
/-- `k`-step conditional law decomposition and exact thinned innovation PMF `g_r^{(i)}`
(`main.tex` lines 1400–1409, repairing `(1 - α)^l` to `(1 - α^i)^l`) for `Heine(lam, q)`. -/
theorem inar1Kernel_pow_heineMeasure {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    {lam q : ℝ} (hlam : 0 < lam) (hq0 : 0 < q) (hq1 : q < 1) :
    (∀ k n : ℕ, ((inar1Kernel α (heineMeasure lam q)) ^ k) n =
      ProbabilityTheory.binomial n ⟨α ^ k, ⟨pow_nonneg hα0.le k, pow_le_one₀ hα0.le hα1.le⟩⟩ ∗
        kStepInnovationLaw α (heineMeasure lam q) k) ∧ (∀ i r : ℕ,
      ((binomialThinKernel (α ^ i)) ∘ₘ (heineMeasure lam q)).real {r} = α ^ (i * r) * ∑' l : ℕ,
          ((r + l).choose r : ℝ) * (1 - α ^ i) ^ l * (heineMeasure lam q).real {r + l}) := by
  have _ := isProbabilityMeasure_heineMeasure hlam hq0 hq1
  refine ⟨fun k n ↦ by rw [inar1Kernel_pow_apply ⟨hα0.le, hα1.le⟩ _ k n,
        binomialThinKernel_apply (pow_Icc_unit hα0 hα1 k)], fun i r ↦ ?_⟩
  have hαi := pow_Icc_unit hα0 hα1 i
  rw [comp_binomialThinKernel_real_singleton hαi (heineMeasure lam q) r, ← pow_mul]; congr 1
  have hs : Summable fun n : ℕ ↦
      (n.choose r : ℝ) * (1 - α ^ i) ^ (n - r) * (heineMeasure lam q).real {n} :=
    (summable_measureReal_mul_norm_of_integrable
      (integrable_pow_natCast_heineMeasure hlam hq0 hq1 r)).of_nonneg_of_le
      (fun _ ↦ mul_nonneg (mul_nonneg (Nat.cast_nonneg _)
        (pow_nonneg (sub_nonneg.mpr hαi.2) _)) measureReal_nonneg) fun n ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg (Nat.cast_nonneg n) r), mul_comm]
        exact mul_le_mul_of_nonneg_left ((mul_le_of_le_one_right (Nat.cast_nonneg _)
          (pow_le_one₀ (sub_nonneg.mpr hαi.2) (sub_le_self 1 hαi.1))).trans
          (by exact_mod_cast n.choose_le_pow r)) measureReal_nonneg
  have hshift := (hasSum_nat_add_iff' r).mpr hs.hasSum; rw [Finset.sum_eq_zero fun j hj ↦ by
      rw [Nat.choose_eq_zero_of_lt (Finset.mem_range.mp hj)]; simp, sub_zero] at hshift
  rw [← hshift.tsum_eq]; exact tsum_congr fun l ↦ by rw [Nat.add_sub_cancel, add_comm l r]
/-- Counterexample (`main.tex` line 1405) at `α = 1 / 2`, `lam = 1 / 2`, `q = 1 / 2`, `i = 0`, `r
= 0` showing that the printed thinned component formula with `(1 - α)^l` in place of `(1 - α^i)^l`
fails to equal `((binomialThinKernel (α ^ i)) ∘ₘ (heineMeasure lam q)).real {r}`. -/
theorem heine_kStep_printed_thinning_pmf_counterexample :
    ((binomialThinKernel ((1 / 2 : ℝ) ^ 0)) ∘ₘ (heineMeasure (1 / 2) (1 / 2))).real {0} ≠
      (1 / 2 : ℝ) ^ (0 * 0) * ∑' l : ℕ, ((0 + l).choose 0 : ℝ) * (1 - (1 / 2 : ℝ)) ^ l *
          (heineMeasure (1 / 2) (1 / 2)).real {0 + l} := by
  let μ := heineMeasure (1 / 2) (1 / 2)
  have _ := isProbabilityMeasure_heineMeasure (lam := 1 / 2) (q := 1 / 2)
    (by norm_num) (by norm_num) (by norm_num)
  have hlhs : ((binomialThinKernel ((1 / 2 : ℝ) ^ 0)) ∘ₘ μ).real {0} = μ.real {0} := by
    rw [pow_zero, comp_binomialThinKernel_real_singleton ⟨zero_le_one, le_rfl⟩ μ 0, one_pow,
      one_mul, tsum_eq_single 0 fun k hk ↦ by
        rw [sub_self, zero_pow (by omega : 0 < k - 0).ne', mul_zero, zero_mul]]; simp
  have hf0_pos : 0 < μ.real {0} := by
    rw [heineMeasure_real_singleton (by norm_num) (by norm_num) (by norm_num),
      heineWeightReal_zero, heineZeroMass_def, inv_pos]
    have hp := hasProd_one_add_mul_pow (1 / 2 : ℝ) (by norm_num : ‖(1 / 2 : ℝ)‖ < 1) 1
    rw [mul_one] at hp; exact lt_of_le_of_ne
      (ge_of_tendsto' hp.tendsto_prod_nat fun n ↦ Finset.prod_nonneg fun j _ ↦ by positivity)
      (TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one (by norm_num)
        (by norm_num : ‖-(1 / 2 : ℝ)‖ < 1)).symm
  have hf1_eq : μ.real {1} = μ.real {0} := by
    rw [heineMeasure_real_singleton (by norm_num) (by norm_num) (by norm_num),
      heineMeasure_real_singleton (by norm_num) (by norm_num) (by norm_num),
      heineWeightReal_def, heineWeightReal_zero, Finset.Icc_self, Finset.prod_singleton]; norm_num
  have hsum_μ : Summable fun l : ℕ ↦ μ.real {l} := by
    simpa using summable_measureReal_mul_norm_of_integrable (integrable_const (μ := μ) (1 : ℝ))
  have hsum_w : Summable fun l : ℕ ↦ (1 - (1 / 2 : ℝ)) ^ l * μ.real {l} :=
    hsum_μ.of_nonneg_of_le (fun _ ↦ by positivity) fun l ↦ mul_le_of_le_one_left
      measureReal_nonneg (pow_le_one₀ (by norm_num) (by norm_num : (1 - (1 / 2 : ℝ)) ≤ 1))
  have h2 := hsum_w.sum_le_tsum (Finset.range 2) fun _ _ ↦ by positivity
  rw [hlhs]; simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add,
    Nat.choose_zero_right, Nat.cast_one, pow_zero, one_mul, pow_one] at h2 ⊢; linarith
/-- Mean, true variance (`main.tex` line 1416 repaired to include `+\alpha \mu_\varepsilon`),
dispersion index (`main.tex` line 1420), and strict underdispersion of the stationary `Heine(lam,
q)` INAR(1) model. -/
theorem mean_variance_dispersion_backwardStationaryLaw_heineMeasure {α : ℝ} (hα0 : 0 < α)
    (hα1 : α < 1) {lam q : ℝ} (hlam : 0 < lam) (hq0 : 0 < q) (hq1 : q < 1) :
    let ν := backwardStationaryLaw α (heineMeasure lam q)
    countMean ν = (1 - α)⁻¹ * ∑' r : ℕ, lam * q ^ r / (1 + lam * q ^ r) ∧
    countVariance ν = (1 - α ^ 2)⁻¹ * ∑' r : ℕ,
      (lam * q ^ r / (1 + lam * q ^ r)) * ((1 + lam * q ^ r)⁻¹ + α) ∧
    dispersionIndex ν = (∑' r : ℕ, (lam * q ^ r / (1 + lam * q ^ r)) * ((1 + lam * q ^ r)⁻¹ + α)) /
      ((1 + α) * ∑' r : ℕ, lam * q ^ r / (1 + lam * q ^ r)) ∧ IsUnderdispersed ν := by
  let μ := heineMeasure lam q; have _ := isProbabilityMeasure_heineMeasure hlam hq0 hq1
  obtain ⟨hmean_eq, hvar_eq, hund_eq⟩ := remark_3_mean_variance_underdispersed hα0 hα1 μ
    (integrable_pow_natCast_heineMeasure hlam hq0 hq1 2)
  have hμ_mean : countMean μ = ∑' r : ℕ, lam * q ^ r / (1 + lam * q ^ r) :=
    countMean_def μ ▸ integral_natCast_heineMeasure hlam hq0 hq1
  have hmean : countMean (backwardStationaryLaw α μ) =
      (1 - α)⁻¹ * ∑' r : ℕ, lam * q ^ r / (1 + lam * q ^ r) := by
    rw [hmean_eq, hμ_mean, div_eq_inv_mul]
  have hvar : countVariance (backwardStationaryLaw α μ) =
      (1 - α ^ 2)⁻¹ * ∑' r : ℕ, (lam * q ^ r / (1 + lam * q ^ r)) * ((1 + lam * q ^ r)⁻¹ + α) := by
    rw [hvar_eq, countVariance_def μ, variance_natCast_heineMeasure hlam hq0 hq1, hμ_mean,
      div_eq_inv_mul, ← tsum_mul_left, ← (summable_heineVar_term hlam.le hq0.le hq1).tsum_add
        ((summable_heineMean_term hlam.le hq0.le hq1).mul_left α)]
    congr 1; exact tsum_congr fun r ↦ by
      have : 1 + lam * q ^ r ≠ 0 := by positivity
      field_simp
  have h1α : 1 - α ≠ 0 := (sub_pos.mpr hα1).ne'; have h1αp : 1 + α ≠ 0 := by linarith
  have h1α2 : 1 - α ^ 2 ≠ 0 := (sub_pos.mpr (pow_lt_one₀ hα0.le hα1 two_ne_zero)).ne'
  refine ⟨hmean, hvar, ?_, ?_⟩
  · rw [dispersionIndex_def, hvar, hmean, show 1 - α ^ 2 = (1 - α) * (1 + α) by ring, mul_inv]
    field_simp
  · rw [hund_eq, isUnderdispersed_def, countVariance_def, countMean_def]
    exact variance_lt_integral_heineMeasure hlam hq0 hq1
private noncomputable def heineCoeff (α lam q : ℝ) (k : ℕ) : ℝ :=
  if k = 0 then 0 else heineBetaPowerSum lam q k / ((k : ℝ) * (1 - α ^ k))
private lemma summable_abs_heineCoeff {α lam q r : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hlam : 0 < lam) (hq0 : 0 < q) (hq1 : q < 1) (hr0 : 0 ≤ r) (hr : heineBeta lam q 0 * r < 1) :
    Summable fun n : ℕ ↦ |heineCoeff α lam q (n + 1)| * r ^ (n + 1) :=
  ((summable_abs_heineBetaPowerSum_succ hlam hq0 hq1 hr0 hr).mul_left (1 - α)⁻¹).of_nonneg_of_le
    (fun _ ↦ by positivity) fun n ↦ by
      have hB_nn : 0 ≤ heineBetaPowerSum lam q (n + 1) :=
        tsum_nonneg fun j ↦ pow_nonneg (heineBeta_pos hlam hq0 j).le _
      have : 0 < 1 - α ^ (n + 1) := sub_pos.mpr (pow_lt_one₀ hα0.le hα1 (Nat.succ_ne_zero n))
      simp only [heineCoeff, Nat.succ_ne_zero, ↓reduceIte]
      rw [abs_of_nonneg (by positivity), abs_of_nonneg hB_nn, div_eq_mul_inv]
      calc heineBetaPowerSum lam q (n + 1) * (((n + 1 : ℕ) : ℝ) * (1 - α ^ (n + 1)))⁻¹ *
            r ^ (n + 1)
          ≤ heineBetaPowerSum lam q (n + 1) * (1 - α)⁻¹ * r ^ (n + 1) := by
              gcongr; exact one_sub_le_succ_mul_one_sub_pow hα0.le hα1 n
        _ = (1 - α)⁻¹ * (heineBetaPowerSum lam q (n + 1) * r ^ (n + 1)) := by ring
/-- Counterexample (`main.tex` line 1416) at `α = 1 / 2`, `lam = 1`, `q = 1 / 2` showing that the
printed variance `(1 - α^2)⁻¹ * ∑_{r=0}^∞ λ q^r / (1 + λ q^r)^2` omits the strictly positive
numerator term `+\alpha \mu_\varepsilon`. -/
theorem heine_printed_variance_counterexample :
    countVariance (backwardStationaryLaw (1 / 2) (heineMeasure 1 (1 / 2))) ≠
      (1 - (1 / 2 : ℝ) ^ 2)⁻¹ * ∑' r : ℕ, (1 : ℝ) * (1 / 2) ^ r / (1 + 1 * (1 / 2) ^ r) ^ 2 := by
  let μ := heineMeasure 1 (1 / 2)
  have _ := isProbabilityMeasure_heineMeasure (lam := 1) (q := 1 / 2)
    zero_lt_one (by norm_num) (by norm_num)
  obtain ⟨_, hvar, _⟩ := remark_3_mean_variance_underdispersed (by norm_num : (0 : ℝ) < 1 / 2)
    (by norm_num) μ (integrable_pow_natCast_heineMeasure zero_lt_one (by norm_num) (by norm_num) 2)
  rw [hvar, countVariance_def, countMean_def,
    variance_natCast_heineMeasure zero_lt_one (by norm_num) (by norm_num),
    integral_natCast_heineMeasure zero_lt_one (by norm_num) (by norm_num), div_eq_inv_mul]
  have h0 := (summable_heineMean_term zero_le_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num)).le_tsum 0 (fun _ _ ↦ by positivity)
  norm_num at h0; simp only [one_mul] at *; nlinarith
/-- FCGF expansion (`\label{fcgf_Heine}`) on the open convergence disk `|t| < (heineBeta lam q
0)⁻¹`, factorial cumulants (`\label{fact_cum_Heine}`), repaired cumulants (`\label{cumfaccum}`,
with `heineBetaPowerSum lam q j` in place of `p^j`), moments (`\label{mom_cum}`), and factorial
moments (`\label{facmom_mom}`) for the stationary `Heine(lam, q)` INAR(1) model. -/
theorem heine_cumulants_and_moments {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    {lam q : ℝ} (hlam : 0 < lam) (hq0 : 0 < q) (hq1 : q < 1) :
    let ν := backwardStationaryLaw α (heineMeasure lam q)
    (∀ t : ℝ, |t| < (heineBeta lam q 0)⁻¹ →
      HasSum (fun n : ℕ ↦ ((-1 : ℝ) ^ (n + 2) * (n.factorial : ℝ) *
          heineBetaPowerSum lam q (n + 1) / (1 - α ^ (n + 1))) *
          (t ^ (n + 1) / ((n + 1).factorial : ℝ)))
        (Real.log (pgf id ν (1 + t)))) ∧
    (∀ r : ℕ, 1 ≤ r → factorialCumulant ν r =
      (-1 : ℝ) ^ (r + 1) * ((r - 1).factorial : ℝ) * heineBetaPowerSum lam q r / (1 - α ^ r)) ∧
    (∀ r : ℕ, 1 ≤ r → countCumulant ν r = ∑ j ∈ Finset.Icc 1 r, (Nat.stirlingSecond r j : ℝ) *
      ((-1 : ℝ) ^ (j + 1) * ((j - 1).factorial : ℝ) * heineBetaPowerSum lam q j / (1 - α ^ j))) ∧
    (∀ r : ℕ, 1 ≤ r → moment (fun k : ℕ ↦ (k : ℝ)) r ν =
      ∑ j ∈ Finset.range r, ((r - 1).choose j : ℝ) * countCumulant ν (r - j) *
        moment (fun k : ℕ ↦ (k : ℝ)) j ν) ∧ (∀ r : ℕ, 1 ≤ r →
      factorialMoment (fun k : ℕ ↦ (k : ℝ)) r ν = ∑ j ∈ Finset.range (r + 1),
        (Nat.signedStirlingFirst r j : ℝ) * moment (fun k : ℕ ↦ (k : ℝ)) j ν) := by
  let μ := heineMeasure lam q; let ν := backwardStationaryLaw α μ
  have _ := isProbabilityMeasure_heineMeasure hlam hq0 hq1
  have hμ_mom := integrable_pow_natCast_heineMeasure hlam hq0 hq1
  have _ := isProbabilityMeasure_backwardStationaryLaw hα0 hα1 μ (by simpa [pow_one] using hμ_mom 1)
  have hpgf_exp : ∀ z ∈ Set.Icc (0 : ℝ) 1, pgf id ν z = Real.exp (-heineLogPGF α lam q z) :=
    fun z hz ↦ (pgf_backwardStationaryLaw_heineMeasure_eq_exp hα0 hα1 hlam hq0 hq1 hz).2
  have hβ0_pos : 0 < heineBeta lam q 0 := heineBeta_pos hlam hq0 0
  have hβ0_lt : heineBeta lam q 0 < 1 := heineBeta_lt_one hlam hq0 0
  obtain ⟨_, _, _, _, hfc⟩ := logPGF_series_corollaries (ν := ν)
    (b := heineCoeff α lam q) (phi := heineLogPGF α lam q) (by simp [heineCoeff])
    ((summable_abs_heineCoeff hα0 hα1 hlam hq0 hq1 zero_le_one (by simpa using hβ0_lt)).congr
      fun n ↦ by simp)
    (fun z ↦ by rw [heineLogPGF_def]; exact tsum_congr fun n ↦ by simp [heineCoeff]) hpgf_exp
  have hfc_eq : ∀ j : ℕ, 1 ≤ j →
      factorialCumulant ν j = (-1 : ℝ) ^ (j + 1) * ((j - 1).factorial : ℝ) *
        heineBetaPowerSum lam q j / (1 - α ^ j) := fun j hj ↦ by
    have hj0 : (j : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hj)
    rw [hfc hj]; simp only [heineCoeff, Nat.ne_of_gt hj, ↓reduceIte, nat_factorial_eq_mul_pred hj]
    field_simp
  refine ⟨fun t ht ↦ ?_, hfc_eq,
    fun r hr ↦ backwardStationaryLaw_countCumulant_eq_sum_of_fc hα0 hα1 hμ_mom hfc_eq hr,
    fun r hr ↦ moment_natCast_eq_sum_choose_countCumulant hr
      (integrable_pow_backwardStationaryLaw hα0 hα1 μ hr (hμ_mom r)),
    fun r hr ↦ factorialMoment_natCast_eq_sum_signedStirlingFirst_moment
      (integrable_pow_backwardStationaryLaw hα0 hα1 μ hr (hμ_mom r))⟩
  have hs := hasSum_log_pgf_one_add_of_logPGF
    (integrableExpSet_id_map_cast_backwardStationaryLaw_heineMeasure hα0 hα1 hlam hq0 hq1)
    (b := heineCoeff α lam q) (phi := heineLogPGF α lam q) (by simp [heineCoeff])
    ((one_lt_inv₀ hβ0_pos).mpr hβ0_lt)
    (fun r hr0 hrr ↦ summable_abs_heineCoeff hα0 hα1 hlam hq0 hq1 hr0.le
      (by have := mul_lt_mul_of_pos_left hrr hβ0_pos; rwa [mul_inv_cancel₀ hβ0_pos.ne'] at this))
    (fun z ↦ by rw [heineLogPGF_def]; exact tsum_congr fun n ↦ by simp [heineCoeff]) hpgf_exp ht
  refine hs.congr_fun fun n ↦ ?_
  have hfac : ((n + 1).factorial : ℝ) = ((n + 1 : ℕ) : ℝ) * (n.factorial : ℝ) := by
    exact_mod_cast Nat.factorial_succ n
  have hn1 : ((n + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  simp only [heineCoeff, Nat.succ_ne_zero, ↓reduceIte]
  rw [hfac]
  push_cast
  field_simp
/-- Counterexample (`main.tex` line 1446, `\label{cumfaccum}`) at `α = 1 / 2`, `lam = 1`, `q = 1 /
2` showing that there does not exist any `p : ℝ` making the printed cumulant formula (with `p^j`
in place of `B_j = heineBetaPowerSum lam q j`) hold simultaneously for `r = 1, 2`. -/
theorem heine_printed_cumulant_counterexample :
    ¬ ∃ p : ℝ, ∀ r : ℕ, 1 ≤ r →
      countCumulant (backwardStationaryLaw (1 / 2) (heineMeasure 1 (1 / 2))) r =
        ∑ j ∈ Finset.Icc 1 r, (Nat.stirlingSecond r j : ℝ) *
          ((-1 : ℝ) ^ (j + 1) * ((j - 1).factorial : ℝ) * p ^ j / (1 - (1 / 2 : ℝ) ^ j)) := by
  rintro ⟨p, hp⟩
  obtain ⟨_, _, hcnt, _, _⟩ := heine_cumulants_and_moments (by norm_num : (0 : ℝ) < 1 / 2)
    (by norm_num) (zero_lt_one : (0 : ℝ) < 1) (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
  have h1 := (hcnt 1 le_rfl).symm.trans (hp 1 le_rfl)
  have h2 := (hcnt 2 (by decide)).symm.trans (hp 2 (by decide))
  rw [Finset.Icc_self, Finset.sum_singleton, Finset.sum_singleton] at h1
  rw [show Finset.Icc 1 2 = {1, 2} by decide, Finset.sum_pair (by decide : (1 : ℕ) ≠ 2),
    Finset.sum_pair (by decide : (1 : ℕ) ≠ 2)] at h2
  simp only [show Nat.stirlingSecond 1 1 = 1 from rfl, show Nat.stirlingSecond 2 1 = 1 from rfl,
    show Nat.stirlingSecond 2 2 = 1 from rfl, Nat.cast_one, one_mul, Nat.sub_self,
    Nat.factorial_zero, pow_one, show (2 : ℕ) - 1 = 1 from rfl, Nat.factorial_one] at h1 h2
  norm_num at h1 h2
  have hp_eq : p = heineBetaPowerSum 1 (1 / 2) 1 := by linarith
  have hp2_eq : p ^ 2 = heineBetaPowerSum 1 (1 / 2) 2 := by
    rw [hp_eq] at h2; ring_nf at h2; rw [hp_eq]; linarith
  have hB1_ge : (5 / 6 : ℝ) ≤ heineBetaPowerSum 1 (1 / 2) 1 := by
    have hsum := (summable_and_heineBetaPowerSum_le (zero_lt_one : (0 : ℝ) < 1)
      (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num) (le_rfl : 1 ≤ 1)).1.sum_le_tsum
      (Finset.range 2) (fun j _ ↦ pow_nonneg (heineBeta_pos zero_lt_one (by norm_num) j).le 1)
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_one, heineBeta_def,
      pow_zero, mul_one] at hsum
    rw [heineBetaPowerSum_def]; simp only [pow_one, heineBeta_def, one_mul]; norm_num at hsum
    linarith
  have hB2_le : heineBetaPowerSum 1 (1 / 2) 2 ≤ 7 / 12 := by
    have hs2 := (summable_and_heineBetaPowerSum_le (zero_lt_one : (0 : ℝ) < 1)
      (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num) (by decide : 1 ≤ 2)).1
    rw [heineBetaPowerSum_def, hs2.tsum_eq_zero_add]
    have h0 : (heineBeta 1 (1 / 2) 0) ^ 2 = 1 / 4 := by rw [heineBeta_def]; norm_num
    have htail : ∑' k : ℕ, (heineBeta 1 (1 / 2) (k + 1)) ^ 2 ≤ 1 / 3 :=
      (((summable_nat_add_iff 1).mpr hs2).tsum_le_tsum
        (fun k ↦ (pow_le_pow_left₀ (heineBeta_pos zero_lt_one (by norm_num) _).le
          ((heineBeta_le_mul_pow zero_lt_one (by norm_num) (k + 1)).trans_eq
            (by rw [one_mul, pow_succ'])) 2).trans_eq
          (by rw [mul_pow, ← pow_mul, mul_comm k 2, pow_mul]; norm_num [one_div]))
        ((summable_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 4)
          (by norm_num)).mul_left (1 / 4 : ℝ))).trans_eq
        (by rw [tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]; norm_num)
    linarith
  nlinarith

/-- Witness to the convergence-radius misstatement on `main.tex` line 1435: at
`t = -(heineBeta lam q 0)⁻¹`, the Heine FCGF series
`∑ (-1)^{r+1} (r-1)! B_r / (1 - α^r) * (t^r / r!)` diverges. -/
theorem not_summable_fcgf_heine_neg_inv {α lam q : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hlam : 0 < lam) (hq0 : 0 < q) (hq1 : q < 1) : ¬ Summable fun n : ℕ ↦
      ((-1 : ℝ) ^ (n + 2) * (n.factorial : ℝ) * heineBetaPowerSum lam q (n + 1) /
        (1 - α ^ (n + 1))) * ((-(heineBeta lam q 0)⁻¹) ^ (n + 1) / ((n + 1).factorial : ℝ)) := by
  intro hs
  refine Real.not_summable_natCast_inv ((summable_nat_add_iff 1).mp
    (hs.neg.of_nonneg_of_le (fun _ ↦ by positivity) fun n ↦ ?_))
  have hβ0 : 0 < heineBeta lam q 0 := heineBeta_pos hlam hq0 0
  have hβ_le : (heineBeta lam q 0) ^ (n + 1) ≤ heineBetaPowerSum lam q (n + 1) :=
    (summable_and_heineBetaPowerSum_le hlam hq0 hq1 (Nat.succ_pos n)).1.le_tsum 0
      fun _ _ ↦ pow_nonneg (heineBeta_pos hlam hq0 _).le _
  have h1α : 0 < 1 - α ^ (n + 1) := sub_pos.mpr (pow_lt_one₀ hα0.le hα1 (Nat.succ_ne_zero n))
  have h1α1 : 1 - α ^ (n + 1) ≤ 1 := sub_le_self 1 (pow_nonneg hα0.le _)
  have hfac : ((n + 1).factorial : ℝ) = ((n + 1 : ℕ) : ℝ) * (n.factorial : ℝ) := by
    exact_mod_cast Nat.factorial_succ n
  have hsign : ((-1 : ℝ) ^ (n + 1)) ^ 2 = 1 := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
  have hneg_eq : -(((-1 : ℝ) ^ (n + 2) * (n.factorial : ℝ) * heineBetaPowerSum lam q (n + 1) /
      (1 - α ^ (n + 1))) * ((-(heineBeta lam q 0)⁻¹) ^ (n + 1) / ((n + 1).factorial : ℝ))) =
      heineBetaPowerSum lam q (n + 1) / ((heineBeta lam q 0) ^ (n + 1) *
        (((n + 1 : ℕ) : ℝ) * (1 - α ^ (n + 1)))) := by
    have hnf : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_pos n).ne'
    have hne : heineBeta lam q 0 ≠ 0 := hβ0.ne'
    have hn1 : ((n + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    rw [neg_eq_neg_one_mul (heineBeta lam q 0)⁻¹, mul_pow, inv_pow,
      pow_succ (-1 : ℝ) (n + 1), hfac]
    field_simp; rw [hsign, one_mul]
  rw [hneg_eq, le_div_iff₀ (mul_pos (pow_pos hβ0 _) (mul_pos (by positivity) h1α))]
  calc ((n + 1 : ℕ) : ℝ)⁻¹ * ((heineBeta lam q 0) ^ (n + 1) * (((n + 1 : ℕ) : ℝ) *
        (1 - α ^ (n + 1)))) = (heineBeta lam q 0) ^ (n + 1) * (1 - α ^ (n + 1)) := by field_simp
    _ ≤ heineBetaPowerSum lam q (n + 1) * 1 :=
        mul_le_mul hβ_le h1α1 h1α.le ((pow_pos hβ0 _).le.trans hβ_le)
    _ = heineBetaPowerSum lam q (n + 1) := mul_one _
end Heine
/-! ### Appendix Remark: Factorial moments and cumulants of Kemp's Poissonian Binomial(m, q, c) -/
section AppendixRemark
/-- Factorial moments and factorial cumulants of Kemp's `Poissonian Binomial(m, q, c)`
distribution (`main.tex` lines 1783–1787, Remark in the Appendix). -/
theorem kempPoissonianBinomialMeasure_factorialMoment_and_factorialCumulant
    (m : ℕ) {q c : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (hc0 : 0 < c) (hc1 : c < 1) :
    (∀ {r : ℕ}, 1 ≤ r → r ≤ m →
      factorialMoment (fun k : ℕ ↦ (k : ℝ)) r (kempPoissonianBinomialMeasure m q c) =
        (r.factorial : ℝ) * c ^ r * q ^ (r.choose 2) *
          ∏ l ∈ Finset.range r, (1 - q ^ (m - l)) / (1 - q ^ (l + 1))) ∧ (∀ {r : ℕ}, 1 ≤ r →
      factorialCumulant (kempPoissonianBinomialMeasure m q c) r =
        (-1 : ℝ) ^ (r + 1) * ((r - 1).factorial : ℝ) * (1 - q ^ (m * r)) * c ^ r /
          (1 - q ^ r)) := by
  let μ := kempPoissonianBinomialMeasure m q c
  have hq := Icc_unit_of_Ioo hq0 hq1; have hc := Icc_unit_of_Ioo hc0 hc1
  have _ := isProbabilityMeasure_kempPoissonianBinomialMeasure m hq hc
  refine ⟨fun {r} hr hrm ↦ ?_, fun {r} hr ↦ ?_⟩
  · let b : ℕ → ℝ := fun k ↦ if k ∈ Finset.Icc 1 m then
      c ^ k * q ^ (k.choose 2) * ∏ l ∈ Finset.range k, (1 - q ^ (m - l)) / (1 - q ^ (l + 1)) else 0
    have hb0 : ∀ n ∉ Finset.range m, b (n + 1) = 0 := fun n hn ↦ by
      rw [Finset.mem_range, not_lt] at hn; dsimp only [b]
      exact ite_eq_right_iff.mpr fun h ↦ absurd (Finset.mem_Icc.mp h).2 (by omega)
    have hb_zero : b 0 = 0 := by simp [b]
    obtain ⟨hf_ser, _, hf_zero⟩ := hasFPowerSeriesOnBall_tsum_succ (b := b) hb_zero
      (summable_of_ne_finset_zero (s := Finset.range m) fun n hn ↦ by rw [hb0 n hn, abs_zero])
    have hIcc : Finset.Icc 1 m = (Finset.range m).image (· + 1) := by
      ext k; simp only [Finset.mem_Icc, Finset.mem_image, Finset.mem_range]
      exact ⟨fun ⟨hk1, hkm⟩ ↦ ⟨k - 1, by omega, by omega⟩, fun ⟨a, ham, h⟩ ↦ by omega⟩
    have hpgf_eq : Set.EqOn (fun t : ℝ ↦ pgf id μ (1 + t))
        (fun t : ℝ ↦ 1 + ∑' n : ℕ, b (n + 1) * t ^ (n + 1)) (Set.Icc (-1 / 2 : ℝ) 0) := fun t _ ↦ by
      dsimp; rw [pgf_kempPoissonianBinomialMeasure_eq_sum m hq hc hq1.ne (1 + t),
        add_sub_cancel_left,
        tsum_eq_sum (s := Finset.range m) fun n hn ↦ by rw [hb0 n hn, zero_mul],
        hIcc, Finset.sum_image (fun _ _ _ _ h ↦ Nat.succ.inj h)]
      congr 1; exact Finset.sum_congr rfl fun n hn ↦ by
        have hm' := Finset.mem_range.mp hn; dsimp only [b]
        rw [ite_eq_left_iff.mpr fun h ↦ absurd (Finset.mem_Icc.mpr ⟨Nat.succ_pos n, by omega⟩) h]
        simp only [Nat.succ_eq_add_one, add_comm n 1]; ring
    rw [← iteratedDerivWithin_pgf_one_add le_rfl
        (integrable_pow_natCast_kempPoissonianBinomialMeasure m r hq hc),
      iteratedDerivWithin_Iic_eq_iteratedDeriv_of_eqOn r hpgf_eq
        (analyticAt_const.add hf_ser.analyticAt),
      iteratedDeriv_const_add (by omega : 0 < r), hf_zero hr]
    dsimp only [b]; rw [ite_eq_left_iff.mpr fun h ↦ absurd (Finset.mem_Icc.mpr ⟨hr, hrm⟩) h]; ring
  · have h12 : (1 : ℝ) - (1 / 2 : ℝ) ^ r ≠ 0 :=
      (sub_pos.mpr (pow_lt_one₀ (by norm_num) (by norm_num) (Nat.ne_of_gt hr))).ne'
    have hpo := (poBin_derivatives_moments_and_cumulants
      (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num) m hq0 hq1 hc0 hc1).2.2.2.2.2.1 r hr
    rw [(theorem_2_factorialCumulant_and_countCumulant
      (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num) μ hr
      (integrable_pow_natCast_kempPoissonianBinomialMeasure m r hq hc)).2.1, div_eq_iff h12] at hpo
    exact hpo.trans (by field_simp)
end AppendixRemark
end Papers.arxiv_2103_10471

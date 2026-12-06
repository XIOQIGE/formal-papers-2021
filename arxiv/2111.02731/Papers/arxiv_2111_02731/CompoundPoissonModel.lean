module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Emanuele Dolera, Stefano Favaro, "A
   compound Poisson perspective of Ewens-Pitman sampling model", arXiv:2111.02731,
   https://arxiv.org/abs/2111.02731. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Probability.ConditionalProbability
public import Mathlib.RingTheory.Binomial
public import Papers.arxiv_2111_02731.SamplingModels

import Mathlib.Analysis.Analytic.Binomial
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Compound Poisson Conditioning Constructions for LS-CPSM and NB-CPSM (`arXiv:2111.02731v1`)

This module formalizes the underlying compound Poisson population models and conditioning
derivations in Dolera and Favaro (`arXiv:2111.02731v1`, Section 1 & Section 2.1, Eqs. (2)–(5)):

1. **Log-series type distribution (`logSeriesPMF`)**:
   $$\Pr[N_1 = x] = -\frac{1}{x \log(1 - q)} q^x \qquad (x \ge 1,\ q \in (0, 1)).$$
2. **Negative-binomial / Sibuya-tilted type distribution (`nbTypePMF`)**:
   $$\Pr[N_1 = x] = -\frac{1}{1 - (1 - q)^\alpha} \binom{\alpha}{x} (-q)^x
     \qquad (x \ge 1,\ q \in (0, 1))$$
   for either $\alpha \in (0, 1)$ or $\alpha < 0$.
3. **Compound Poisson population model (`cpJointProb`, `cpSampleMeasure`, `cpTotalSize`,
   `cpFreqVec`)** on `Σ k : ℕ, (Fin k → ℕ)` with Poisson block count
   $K \sim \mathrm{Poisson}(\lambda)$ and i.i.d. block sizes $N_1, \dots, N_K$.
4. **Conditioning theorems**:
   - `lsCompoundPoisson_cond_eq_lsCompoundPoissonProb` and
     `cond_cpSampleMeasure_map_cpFreqVec_ls`: conditioning on $S = n$ yields
     `lsCompoundPoissonProb z n` and `epSamplingMeasure 0 z n` (Eqs. (2)–(3)).
   - `nbCompoundPoisson_cond_eq_nbSamplingProb` and
     `cond_cpSampleMeasure_map_cpFreqVec_nb`: conditioning on $S = n$ yields
     `nbSamplingProb α z n` and `nbSamplingMeasure α z n` in both parameter regimes (Eqs. (4)–(5)).
-/

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Topology Nat

namespace Papers.arxiv_2111_02731

public section

/-! ### 1. Log-Series Type Distribution (Eq. (2)) -/

/-- Probability mass function of the logarithmic series distribution (`main.tex`, Eq. (2)):
for $q \in (0, 1)$, $\Pr[N_1 = x] = -\frac{1}{x \log(1 - q)} q^x$ for $x \ge 1$ and $0$ for
$x = 0$. -/
@[expose, nolint defsWithUnderscore] noncomputable def logSeriesPMF (q : ℝ) (x : ℕ) : ℝ :=
  if 1 ≤ x then -(1 / ((x : ℝ) * Real.log (1 - q))) * q ^ x else 0

lemma logSeriesPMF_def (q : ℝ) (x : ℕ) :
    logSeriesPMF q x =
      if 1 ≤ x then -(1 / ((x : ℝ) * Real.log (1 - q))) * q ^ x else 0 := rfl

@[simp]
lemma logSeriesPMF_zero (q : ℝ) : logSeriesPMF q 0 = 0 := by
  simp [logSeriesPMF]

lemma logSeriesPMF_nonneg {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (x : ℕ) :
    0 ≤ logSeriesPMF q x := by
  unfold logSeriesPMF
  split_ifs with hx
  · have hlog_neg : Real.log (1 - q) < 0 := Real.log_neg (by linarith) (by linarith)
    have hx_pos : (0 : ℝ) < (x : ℝ) := Nat.cast_pos.mpr (by omega)
    have hden_neg : (x : ℝ) * Real.log (1 - q) < 0 := mul_neg_of_pos_of_neg hx_pos hlog_neg
    have hcoef_pos : 0 < -(1 / ((x : ℝ) * Real.log (1 - q))) :=
      neg_pos.mpr (div_neg_of_pos_of_neg one_pos hden_neg)
    exact mul_nonneg hcoef_pos.le (pow_nonneg hq0.le x)
  · exact le_rfl

/-- Normalization of `logSeriesPMF q` on `ℕ` for $q \in (0, 1)$. -/
theorem hasSum_logSeriesPMF {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
    HasSum (logSeriesPMF q) 1 := by
  rw [← hasSum_nat_add_iff' 1]
  simp only [Finset.sum_range_one, logSeriesPMF_zero, sub_zero]
  have hlog_ne : Real.log (1 - q) ≠ 0 := (Real.log_neg (by linarith) (by linarith)).ne
  have hbase := (Real.hasSum_pow_div_log_of_abs_lt_one (abs_lt.mpr ⟨by linarith, hq1⟩)).mul_left
    (-(Real.log (1 - q))⁻¹)
  have hval : -(Real.log (1 - q))⁻¹ * -Real.log (1 - q) = 1 := by
    field_simp [hlog_ne]
  rw [hval] at hbase
  refine hbase.congr_fun fun m ↦ ?_
  rw [logSeriesPMF, ite_eq_left (by omega : 1 ≤ m + 1)]
  push_cast
  field_simp [hlog_ne]

/-! ### 2. Negative-Binomial / Sibuya-Tilted Type Distribution (Eq. (4)) -/

/-- Probability mass function of the NB-CPSM block-size distribution (`main.tex`, Eq. (4)):
$$\Pr[N_1 = x] = -\frac{1}{1 - (1 - q)^\alpha} \binom{\alpha}{x} (-q)^x$$
for $x \ge 1$ and $0$ for $x = 0$. -/
@[expose, nolint defsWithUnderscore] noncomputable def nbTypePMF (α q : ℝ) (x : ℕ) : ℝ :=
  if 1 ≤ x then -(1 / (1 - (1 - q) ^ α)) * Ring.choose α x * (-q) ^ x else 0

lemma nbTypePMF_def (α q : ℝ) (x : ℕ) :
    nbTypePMF α q x =
      if 1 ≤ x then -(1 / (1 - (1 - q) ^ α)) * Ring.choose α x * (-q) ^ x else 0 := rfl

@[simp]
lemma nbTypePMF_zero (α q : ℝ) : nbTypePMF α q 0 = 0 := by
  simp [nbTypePMF]

private lemma ring_choose_eq_neg_one_pow_mul_ascPochhammer (α : ℝ) {x : ℕ} (hx : 1 ≤ x) :
    Ring.choose α x * (-1 : ℝ) ^ x =
      -(α * (ascPochhammer ℝ (x - 1)).eval (1 - α) / (x ! : ℝ)) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : x ≠ 0)
  rw [Nat.succ_sub_one, Ring.choose_eq_smul, Polynomial.descPochhammer_smeval_eq_ascPochhammer,
    Polynomial.ascPochhammer_smeval_eq_eval, smul_eq_mul]
  have hind : ∀ k : ℕ,
      (ascPochhammer ℝ (k + 1)).eval (α - (k : ℝ)) * (-1 : ℝ) ^ (k + 1) =
        -(α * (ascPochhammer ℝ k).eval (1 - α)) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [ascPochhammer_succ_left, Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_comp,
        Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_one]
      have harg : α - ((k + 1 : ℕ) : ℝ) + 1 = α - (k : ℝ) := by push_cast; ring
      rw [harg, pow_succ (-1 : ℝ) (k + 1)]
      calc
        (α - ((k + 1 : ℕ) : ℝ)) * (ascPochhammer ℝ (k + 1)).eval (α - (k : ℝ)) *
            ((-1 : ℝ) ^ (k + 1) * (-1))
          = (-(α - ((k + 1 : ℕ) : ℝ))) *
              ((ascPochhammer ℝ (k + 1)).eval (α - (k : ℝ)) * (-1 : ℝ) ^ (k + 1)) := by ring
        _ = (1 - α + (k : ℝ)) * (-(α * (ascPochhammer ℝ k).eval (1 - α))) := by
              rw [ih]; push_cast; ring_nf
        _ = -(α * ((ascPochhammer ℝ k).eval (1 - α) * (1 - α + (k : ℝ)))) := by ring
        _ = -(α * (ascPochhammer ℝ (k + 1)).eval (1 - α)) := by rw [ascPochhammer_succ_eval]
  have harg_m : α - ((m + 1 : ℕ) : ℝ) + 1 = α - (m : ℝ) := by push_cast; ring
  rw [harg_m]
  have hm := hind m
  calc
    (((m + 1)! : ℝ))⁻¹ * (ascPochhammer ℝ (m + 1)).eval (α - (m : ℝ)) * (-1 : ℝ) ^ (m + 1)
      = (((m + 1)! : ℝ))⁻¹ *
          ((ascPochhammer ℝ (m + 1)).eval (α - (m : ℝ)) * (-1 : ℝ) ^ (m + 1)) := by ring
    _ = (((m + 1)! : ℝ))⁻¹ * (-(α * (ascPochhammer ℝ m).eval (1 - α))) := by rw [hm]
    _ = -(α * (ascPochhammer ℝ m).eval (1 - α) / ((m + 1)! : ℝ)) := by ring

/-- Ascending-Pochhammer closed form of `nbTypePMF α q x` for `1 ≤ x`. -/
theorem nbTypePMF_eq_ascPochhammer (α q : ℝ) {x : ℕ} (hx : 1 ≤ x) :
    nbTypePMF α q x =
      (1 / (1 - (1 - q) ^ α)) *
        (α * (ascPochhammer ℝ (x - 1)).eval (1 - α) / (x ! : ℝ)) * q ^ x := by
  rw [nbTypePMF, ite_eq_left hx, show (-q) ^ x = (-1 : ℝ) ^ x * q ^ x by rw [← mul_pow]; ring]
  have h := ring_choose_eq_neg_one_pow_mul_ascPochhammer α hx
  calc
    -(1 / (1 - (1 - q) ^ α)) * Ring.choose α x * ((-1 : ℝ) ^ x * q ^ x)
      = -(1 / (1 - (1 - q) ^ α)) * (Ring.choose α x * (-1 : ℝ) ^ x) * q ^ x := by ring
    _ = (1 / (1 - (1 - q) ^ α)) *
          (α * (ascPochhammer ℝ (x - 1)).eval (1 - α) / (x ! : ℝ)) * q ^ x := by
          rw [h]; ring

lemma nbTypePMF_nonneg_of_pos {α q : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hq0 : 0 < q) (hq1 : q < 1)
    (x : ℕ) :
    0 ≤ nbTypePMF α q x := by
  by_cases hx : 1 ≤ x
  · rw [nbTypePMF_eq_ascPochhammer α q hx]
    have hpow_lt : (1 - q) ^ α < 1 := Real.rpow_lt_one (by linarith) (by linarith) hα0
    have hpoch_nn : 0 ≤ (ascPochhammer ℝ (x - 1)).eval (1 - α) := by
      induction (x - 1) with
      | zero => simp
      | succ m ih => rw [ascPochhammer_succ_eval]; exact mul_nonneg ih (by linarith)
    have hden_pos : 0 < 1 - (1 - q) ^ α := sub_pos.mpr hpow_lt
    positivity
  · have hx0 : x = 0 := by omega
    subst hx0
    simp

lemma nbTypePMF_nonneg_of_neg {α q : ℝ} (hα : α < 0) (hq0 : 0 < q) (hq1 : q < 1) (x : ℕ) :
    0 ≤ nbTypePMF α q x := by
  by_cases hx : 1 ≤ x
  · rw [nbTypePMF_eq_ascPochhammer α q hx]
    have h1q_pos : 0 < 1 - q := by linarith
    have hpow_gt : 1 < (1 - q) ^ α := by
      have h1 : (1 - q) ^ (-α) < 1 := Real.rpow_lt_one h1q_pos.le (by linarith) (neg_pos.mpr hα)
      rw [Real.rpow_neg h1q_pos.le] at h1
      exact (inv_lt_one₀ (Real.rpow_pos_of_pos h1q_pos α)).mp h1
    have hden_neg : 1 - (1 - q) ^ α < 0 := sub_neg.mpr hpow_gt
    have hpoch_pos : 0 < (ascPochhammer ℝ (x - 1)).eval (1 - α) := by
      induction (x - 1) with
      | zero => simp
      | succ m ih => rw [ascPochhammer_succ_eval]; exact mul_pos ih (by linarith)
    have h1 :
        1 / (1 - (1 - q) ^ α) * (α * (ascPochhammer ℝ (x - 1)).eval (1 - α) / (x ! : ℝ)) =
        (-(1 / (1 - (1 - q) ^ α))) *
          ((-α) * (ascPochhammer ℝ (x - 1)).eval (1 - α) / (x ! : ℝ)) := by
      ring
    rw [h1]
    have hneg1 : 0 < -(1 / (1 - (1 - q) ^ α)) :=
      neg_pos.mpr (div_neg_of_pos_of_neg one_pos hden_neg)
    have hneg2 : 0 < (-α) * (ascPochhammer ℝ (x - 1)).eval (1 - α) / (x ! : ℝ) := by
      have hna : 0 < -α := neg_pos.mpr hα
      positivity
    exact mul_nonneg (mul_pos hneg1 hneg2).le (pow_nonneg hq0.le x)
  · have hx0 : x = 0 := by omega
    subst hx0
    simp

/-- Normalization of `nbTypePMF α q` on `ℕ` for $q \in (0, 1)$ whenever $1 - (1 - q)^\alpha \ne 0$.
-/
theorem hasSum_nbTypePMF {α q : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (hden : 1 - (1 - q) ^ α ≠ 0) :
    HasSum (nbTypePMF α q) 1 := by
  have hball : (-q : ℝ) ∈ Metric.eball (0 : ℝ) 1 := by
    rw [Metric.mem_eball, edist_dist, dist_zero_right, Real.norm_eq_abs, abs_neg,
      abs_of_pos hq0, ENNReal.ofReal_lt_one]
    exact hq1
  have hps := (Real.one_add_rpow_hasFPowerSeriesOnBall_zero (a := α)).hasSum hball
  simp only [binomialSeries_apply, smul_eq_mul, Fin.prod_ofFn] at hps
  have hps' : HasSum (fun n : ℕ ↦ Ring.choose α n * (-q) ^ n) ((1 - q) ^ α) := by
    convert hps using 1
    · ext n; simp
    · simp [sub_eq_add_neg]
  rw [← hasSum_nat_add_iff' 1] at hps' ⊢
  simp only [Finset.sum_range_one, Ring.choose_zero_right, pow_zero, mul_one,
    nbTypePMF_zero, sub_zero] at hps' ⊢
  have hscaled := hps'.mul_left (-(1 / (1 - (1 - q) ^ α)))
  have hval : -(1 / (1 - (1 - q) ^ α)) * ((1 - q) ^ α - 1) = 1 := by
    field_simp [hden]
    ring
  rw [hval] at hscaled
  refine hscaled.congr_fun fun m ↦ ?_
  rw [nbTypePMF, ite_eq_left (by omega : 1 ≤ m + 1)]
  ring

/-! ### 3. Compound Poisson Population Model and Fiber Counting -/

/-- Joint probability mass function on `Σ k : ℕ, (Fin k → ℕ)` of a compound Poisson population
model with $K \sim \mathrm{Poisson}(\lambda)$ and i.i.d. block sizes $N_1, \dots, N_K \sim p$. -/
@[expose, nolint defsWithUnderscore]
noncomputable def cpJointProb (lam : ℝ) (p : ℕ → ℝ) (s : Σ k : ℕ, (Fin k → ℕ)) : ℝ :=
  Real.exp (-lam) * (lam ^ s.1 / (s.1 ! : ℝ)) * ∏ i : Fin s.1, p (s.2 i)

lemma cpJointProb_nonneg {lam : ℝ} (hlam : 0 ≤ lam) {p : ℕ → ℝ} (hp : ∀ r, 0 ≤ p r)
    (s : Σ k : ℕ, (Fin k → ℕ)) :
    0 ≤ cpJointProb lam p s := by
  unfold cpJointProb
  exact mul_nonneg (mul_nonneg (Real.exp_pos _).le (div_nonneg (pow_nonneg hlam _) (by positivity)))
    (Finset.prod_nonneg fun i _ ↦ hp _)

private lemma hasSum_prod_fin_of_hasSum {p : ℕ → ℝ} (hp_nn : ∀ r, 0 ≤ p r) (hp_sum : HasSum p 1)
    (k : ℕ) :
    HasSum (fun v : Fin k → ℕ ↦ ∏ i : Fin k, p (v i)) 1 := by
  induction k with
  | zero =>
    convert hasSum_fintype (fun v : Fin 0 → ℕ ↦ ∏ i : Fin 0, p (v i))
    simp
  | succ k ih =>
    let e : (ℕ × (Fin k → ℕ)) ≃ (Fin (k + 1) → ℕ) :=
      { toFun := fun q ↦ Fin.cons q.1 q.2
        invFun := fun v ↦ (v 0, fun i ↦ v i.succ)
        left_inv := fun q ↦ by ext <;> simp
        right_inv := fun v ↦ by
          ext i
          refine Fin.cases (by simp) (fun j ↦ by simp) i }
    rw [← e.hasSum_iff]
    have hprod :
        (fun q : ℕ × (Fin k → ℕ) ↦ ∏ i : Fin (k + 1), p ((Fin.cons q.1 q.2 : Fin (k + 1) → ℕ) i)) =
          fun q : ℕ × (Fin k → ℕ) ↦ p q.1 * ∏ i : Fin k, p (q.2 i) := by
      ext q
      rw [Fin.prod_univ_succ]
      simp
    simp only [Function.comp_def, e, Equiv.coe_fn_mk]
    rw [hprod]
    have hsumm : Summable (fun q : ℕ × (Fin k → ℕ) ↦ p q.1 * ∏ i : Fin k, p (q.2 i)) := by
      refine (summable_prod_of_nonneg fun q ↦
        mul_nonneg (hp_nn q.1) (Finset.prod_nonneg fun _ _ ↦ hp_nn _)).2 ⟨fun a ↦ ?_, ?_⟩
      · exact ih.summable.mul_left (p a)
      · simp_rw [tsum_mul_left, ih.tsum_eq, mul_one]
        exact hp_sum.summable
    simpa using hp_sum.mul ih hsumm

/-- Normalization of `cpJointProb lam p` on `Σ k : ℕ, (Fin k → ℕ)` when `0 ≤ lam` and
`HasSum p 1`. -/
theorem hasSum_cpJointProb {lam : ℝ} (hlam : 0 ≤ lam) {p : ℕ → ℝ} (hp_nn : ∀ r, 0 ≤ p r)
    (hp_sum : HasSum p 1) :
    HasSum (cpJointProb lam p) 1 := by
  have hk_sum : ∀ k : ℕ, HasSum (fun v : Fin k → ℕ ↦ cpJointProb lam p ⟨k, v⟩)
      (Real.exp (-lam) * (lam ^ k / (k ! : ℝ))) := fun k ↦ by
    simpa [cpJointProb] using
      (hasSum_prod_fin_of_hasSum hp_nn hp_sum k).mul_left (Real.exp (-lam) * (lam ^ k / (k ! : ℝ)))
  have houter : HasSum (fun k : ℕ ↦ Real.exp (-lam) * (lam ^ k / (k ! : ℝ))) 1 := by
    have hpow := (NormedSpace.expSeries_div_hasSum_exp lam).mul_left (Real.exp (-lam))
    have h1 : Real.exp (-lam) * Real.exp lam = 1 := by
      rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
    rw [← Real.exp_eq_exp_ℝ, h1] at hpow
    exact hpow.congr_fun fun k ↦ by ring
  have hsumm : Summable (cpJointProb lam p) :=
    (summable_sigma_of_nonneg (cpJointProb_nonneg hlam hp_nn)).2
      ⟨fun k ↦ (hk_sum k).summable, houter.summable.congr fun k ↦ (hk_sum k).tsum_eq.symm⟩
  exact houter.sigma_of_hasSum hk_sum hsumm

/-- Discrete probability measure of the compound Poisson population model on
`Σ k : ℕ, (Fin k → ℕ)`. -/
@[expose, nolint defsWithUnderscore]
noncomputable def cpSampleMeasure (lam : ℝ) (p : ℕ → ℝ) :
    Measure (Σ k : ℕ, (Fin k → ℕ)) :=
  Measure.sum fun s ↦ ENNReal.ofReal (cpJointProb lam p s) • Measure.dirac s

lemma cpSampleMeasure_def (lam : ℝ) (p : ℕ → ℝ) :
    cpSampleMeasure lam p =
      Measure.sum fun s ↦ ENNReal.ofReal (cpJointProb lam p s) • Measure.dirac s := rfl

private lemma measurableSet_sigma_nat_fin (A : Set (Σ k : ℕ, (Fin k → ℕ))) :
    MeasurableSet A := by
  rw [MeasurableSpace.measurableSet_iInf]
  intro k
  change MeasurableSet (Sigma.mk k ⁻¹' A)
  exact MeasurableSet.of_discrete

lemma cpSampleMeasure_singleton (lam : ℝ) (p : ℕ → ℝ) (s : Σ k : ℕ, (Fin k → ℕ)) :
    cpSampleMeasure lam p {s} = ENNReal.ofReal (cpJointProb lam p s) := by
  rw [cpSampleMeasure_def, Measure.sum_apply _ (measurableSet_sigma_nat_fin {s}), tsum_eq_single s]
  · simp [smul_apply, Measure.dirac_apply' _ (measurableSet_sigma_nat_fin {s})]
  · intro t ht
    rw [smul_apply, Measure.dirac_apply' _ (measurableSet_sigma_nat_fin {s}),
      Set.indicator_of_notMem ht, smul_zero]

theorem isProbabilityMeasure_cpSampleMeasure {lam : ℝ} (hlam : 0 ≤ lam) {p : ℕ → ℝ}
    (hp_nn : ∀ r, 0 ≤ p r) (hp_sum : HasSum p 1) :
    IsProbabilityMeasure (cpSampleMeasure lam p) where
  measure_univ := by
    rw [cpSampleMeasure_def, Measure.sum_apply _ MeasurableSet.univ]
    simp only [smul_apply, Measure.dirac_apply' _ MeasurableSet.univ,
      Set.indicator_univ, Pi.one_apply, smul_eq_mul, mul_one]
    rw [← ENNReal.ofReal_tsum_of_nonneg (cpJointProb_nonneg hlam hp_nn)
      (hasSum_cpJointProb hlam hp_nn hp_sum).summable,
      (hasSum_cpJointProb hlam hp_nn hp_sum).tsum_eq, ENNReal.ofReal_one]

/-- Total population size $S = \sum_{i=1}^K N_i$ of a compound Poisson sample. -/
@[expose, nolint defsWithUnderscore] def cpTotalSize (s : Σ k : ℕ, (Fin k → ℕ)) : ℕ :=
  ∑ i : Fin s.1, s.2 i

/-- Partition frequency vector $(M_1, \dots, M_n)$ of a compound Poisson sample. -/
@[expose, nolint defsWithUnderscore]
def cpFreqVec (n : ℕ) (s : Σ k : ℕ, (Fin k → ℕ)) : Fin n → ℕ :=
  fun i ↦ Finset.card (Finset.univ.filter fun j : Fin s.1 ↦ s.2 j = i.val + 1)

private lemma fin_univ_eq_biUnion_filter {n k : ℕ} {v : Fin k → ℕ}
    (hv_pos : ∀ j : Fin k, 1 ≤ v j) (hv_le : ∀ j : Fin k, v j ≤ n) :
    (Finset.univ : Finset (Fin k)) = (Finset.univ : Finset (Fin n)).biUnion
      (fun i : Fin n ↦ Finset.univ.filter fun j : Fin k ↦ v j = i.val + 1) := by
  ext j
  simp only [Finset.mem_univ, Finset.mem_biUnion, Finset.mem_filter, true_and, true_iff]
  have hj1 := hv_pos j
  have hjn := hv_le j
  refine ⟨⟨v j - 1, lt_of_lt_of_le (Nat.sub_lt hj1 zero_lt_one) hjn⟩, ?_⟩
  dsimp only
  omega

private lemma pairwiseDisjoint_filter_eq_add_one {n k : ℕ} (v : Fin k → ℕ) :
    PairwiseDisjoint (Finset.univ : Finset (Fin n))
      (fun i : Fin n ↦ Finset.univ.filter fun j : Fin k ↦ v j = i.val + 1) := by
  intro i₁ _ i₂ _ hne
  dsimp [Function.onFun]
  rw [Finset.disjoint_left]
  intro j h1 h2
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
  exact hne (Fin.ext (by omega))

private lemma cpFreqVec_mem_freqVecsWithBlocks {n k : ℕ} {v : Fin k → ℕ}
    (hv_pos : ∀ j : Fin k, 1 ≤ v j) (hv_sum : ∑ j : Fin k, v j = n) :
    cpFreqVec n ⟨k, v⟩ ∈ freqVecsWithBlocks n k := by
  rw [mem_freqVecsWithBlocks_iff]
  have hle : ∀ j : Fin k, v j ≤ n := fun j ↦
    hv_sum ▸ Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ j)
  have huniv := fin_univ_eq_biUnion_filter hv_pos hle
  have hdisj := pairwiseDisjoint_filter_eq_add_one (n := n) v
  constructor
  · rw [totalSize_def]
    calc
      ∑ i : Fin n, (i.val + 1) * cpFreqVec n ⟨k, v⟩ i
        = ∑ i : Fin n, ∑ _j ∈ (Finset.univ.filter fun j : Fin k ↦ v j = i.val + 1),
            (i.val + 1) := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          simp [cpFreqVec, mul_comm]
      _ = ∑ i : Fin n, ∑ j ∈ (Finset.univ.filter fun j : Fin k ↦ v j = i.val + 1), v j := by
          refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j hj ↦ ?_
          exact (Finset.mem_filter.mp hj).2.symm
      _ = ∑ j : Fin k, v j := by
          conv_rhs =>
            rw [huniv, Finset.sum_biUnion (fun i₁ _ i₂ _ hne ↦ hdisj (by simp) (by simp) hne)]
      _ = n := hv_sum
  · rw [blockCount_def]
    calc
      ∑ i : Fin n, cpFreqVec n ⟨k, v⟩ i
        = Finset.card ((Finset.univ : Finset (Fin n)).biUnion
            (fun i : Fin n ↦ Finset.univ.filter fun j : Fin k ↦ v j = i.val + 1)) := by
          rw [Finset.card_biUnion (fun i₁ _ i₂ _ hne ↦ hdisj (by simp) (by simp) hne)]
          rfl
      _ = Finset.card (Finset.univ : Finset (Fin k)) := by rw [← huniv]
      _ = k := Fintype.card_fin k

private lemma cpFreqVec_prod_eq {n k : ℕ} (f : ℕ → ℝ) {v : Fin k → ℕ}
    (hv_pos : ∀ j : Fin k, 1 ≤ v j) (hv_sum : ∑ j : Fin k, v j = n) :
    (∏ j : Fin k, f (v j)) = ∏ i : Fin n, (f (i.val + 1)) ^ (cpFreqVec n ⟨k, v⟩ i) := by
  have hle : ∀ j : Fin k, v j ≤ n := fun j ↦
    hv_sum ▸ Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ j)
  have huniv := fin_univ_eq_biUnion_filter hv_pos hle
  have hdisj := pairwiseDisjoint_filter_eq_add_one (n := n) v
  conv_lhs => rw [huniv, Finset.prod_biUnion (fun i₁ _ i₂ _ hne ↦ hdisj (by simp) (by simp) hne)]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  calc
    ∏ j ∈ (Finset.univ.filter fun j : Fin k ↦ v j = i.val + 1), f (v j)
      = ∏ _j ∈ (Finset.univ.filter fun j : Fin k ↦ v j = i.val + 1), f (i.val + 1) :=
        Finset.prod_congr rfl fun j hj ↦ congrArg f (Finset.mem_filter.mp hj).2
    _ = (f (i.val + 1)) ^ (cpFreqVec n ⟨k, v⟩ i) := by
        rw [Finset.prod_const]
        rfl

private def tupleFinset (n k : ℕ) : Finset (Fin k → ℕ) :=
  Fintype.piFinset fun _ : Fin k ↦ Finset.Icc 1 n

private lemma mem_tupleFinset {n k : ℕ} {v : Fin k → ℕ} :
    v ∈ tupleFinset n k ↔ ∀ j : Fin k, 1 ≤ v j ∧ v j ≤ n := by
  simp [tupleFinset, Fintype.mem_piFinset, Finset.mem_Icc]

private lemma card_tupleFinset_filter_cpFreqVec {n : ℕ} (k : ℕ) (x : Fin n → ℕ)
    (hx : ∑ i : Fin n, x i = k) :
    ((tupleFinset n k).filter (fun v ↦ cpFreqVec n ⟨k, v⟩ = x)).card *
        (∏ i : Fin n, (x i)!) = k ! := by
  induction k generalizing x with
  | zero =>
    have hx0 : x = 0 := by
      ext i
      have hle : x i ≤ ∑ j : Fin n, x j :=
        Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)
      exact Nat.eq_zero_of_le_zero (hx ▸ hle)
    subst hx0
    have hcard : ((tupleFinset n 0).filter (fun v ↦ cpFreqVec n ⟨0, v⟩ = 0)).card = 1 := by
      rw [Finset.card_eq_one]
      refine ⟨fun _ ↦ 0, ?_⟩
      ext v
      simp only [Finset.mem_filter, mem_tupleFinset, Finset.mem_singleton]
      constructor
      · intro _; ext j; exact j.elim0
      · intro hv
        subst hv
        refine ⟨fun j ↦ j.elim0, ?_⟩
        ext i
        simp [cpFreqVec]
    simp [hcard]
  | succ k ih =>
    let F := (tupleFinset n (k + 1)).filter (fun v ↦ cpFreqVec n ⟨k + 1, v⟩ = x)
    have hpart :
        F = (Finset.univ.filter fun i : Fin n ↦ 1 ≤ x i).biUnion
          (fun i : Fin n ↦ F.filter fun v ↦ v (Fin.last k) = i.val + 1) := by
      ext v
      simp only [Finset.mem_biUnion, Finset.mem_filter, F, mem_tupleFinset]
      constructor
      · rintro ⟨hv_bnd, hv_eq⟩
        have h1 : 1 ≤ v (Fin.last k) := (hv_bnd (Fin.last k)).1
        have h2 : v (Fin.last k) ≤ n := (hv_bnd (Fin.last k)).2
        have hsub_lt : v (Fin.last k) - 1 < n := lt_of_lt_of_le (Nat.sub_lt h1 zero_lt_one) h2
        refine ⟨⟨v (Fin.last k) - 1, hsub_lt⟩, ?_, ⟨⟨hv_bnd, hv_eq⟩, ?_⟩⟩
        · refine ⟨Finset.mem_univ _, ?_⟩
          have hxi : x ⟨v (Fin.last k) - 1, hsub_lt⟩ =
              cpFreqVec n ⟨k + 1, v⟩ ⟨v (Fin.last k) - 1, hsub_lt⟩ := by rw [hv_eq]
          rw [hxi, cpFreqVec, Nat.succ_le_iff, Finset.card_pos]
          refine ⟨Fin.last k, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
          exact (Nat.sub_add_cancel h1).symm
        · exact (Nat.sub_add_cancel h1).symm
      · rintro ⟨i, _, ⟨hv, _⟩⟩
        exact hv
    have hdisj :
        PairwiseDisjoint (Finset.univ.filter fun i : Fin n ↦ 1 ≤ x i)
          (fun i : Fin n ↦ F.filter fun v ↦ v (Fin.last k) = i.val + 1) := by
      intro i₁ _ i₂ _ hne
      dsimp [Function.onFun]
      rw [Finset.disjoint_left]
      intro v h1 h2
      have hv1 := (Finset.mem_filter.mp h1).2
      have hv2 := (Finset.mem_filter.mp h2).2
      exact hne (Fin.ext (by omega))
    have hfiber_card : ∀ i : Fin n, 1 ≤ x i →
        (F.filter fun v ↦ v (Fin.last k) = i.val + 1).card =
          ((tupleFinset n k).filter (fun w ↦ cpFreqVec n ⟨k, w⟩ =
            Function.update x i (x i - 1))).card := by
      intro i hxi
      refine Finset.card_bij (fun v _ ↦ fun j : Fin k ↦ v j.castSucc) ?_ ?_ ?_
      · intro v hv
        have hvF := (Finset.mem_filter.mp hv).1
        have hv_last := (Finset.mem_filter.mp hv).2
        have hv_bnd := (Finset.mem_filter.mp hvF).1
        have hv_eq := (Finset.mem_filter.mp hvF).2
        rw [Finset.mem_filter]
        refine ⟨mem_tupleFinset.mpr fun j ↦ (mem_tupleFinset.mp hv_bnd) j.castSucc, ?_⟩
        ext m
        have hm_orig : cpFreqVec n ⟨k + 1, v⟩ m = x m := by rw [hv_eq]
        have hsplit_card :
            cpFreqVec n ⟨k + 1, v⟩ m =
              cpFreqVec n ⟨k, fun j : Fin k ↦ v j.castSucc⟩ m +
                (if v (Fin.last k) = m.val + 1 then 1 else 0) := by
          dsimp only [cpFreqVec]
          let s1 := Finset.univ.filter fun j : Fin (k + 1) ↦ v j = m.val + 1
          let s0 := Finset.univ.filter fun j : Fin k ↦ v j.castSucc = m.val + 1
          have hbij_cast :
              (s1.filter fun j : Fin (k + 1) ↦ j ≠ Fin.last k).card = s0.card := by
            refine Finset.card_bij (fun j hj ↦ ⟨j.val, by
              have hne : j ≠ Fin.last k := (Finset.mem_filter.mp hj).2
              have hlt := j.isLt
              have hval_ne : j.val ≠ k := fun h ↦ hne (Fin.ext h)
              omega⟩) ?_ ?_ ?_
            · intro j hj
              have hj1 := (Finset.mem_filter.mp hj).1
              simp only [s0, Finset.mem_filter, Finset.mem_univ, true_and]
              exact (Finset.mem_filter.mp hj1).2
            · intro j₁ _ j₂ _ heq
              exact Fin.ext (Fin.mk.inj heq)
            · intro j hj
              refine ⟨j.castSucc, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
                ⟨Finset.mem_univ _, (Finset.mem_filter.mp hj).2⟩,
                Fin.castSucc_ne_last j⟩, Fin.ext rfl⟩
          by_cases hlast_eq : v (Fin.last k) = m.val + 1
          · rw [ite_eq_left hlast_eq]
            have hmem_last : Fin.last k ∈ s1 :=
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlast_eq⟩
            have hcard_split := Finset.card_erase_add_one hmem_last
            have herase_eq : s1.erase (Fin.last k) =
                s1.filter fun j : Fin (k + 1) ↦ j ≠ Fin.last k := by
              ext j
              simp [Finset.mem_erase, and_comm]
            rw [herase_eq, hbij_cast] at hcard_split
            exact hcard_split.symm
          · rw [ite_eq_right hlast_eq]
            have hnot_last : Fin.last k ∉ s1 := by
              simp [s1, hlast_eq]
            have hfilt_eq : s1.filter (fun j : Fin (k + 1) ↦ j ≠ Fin.last k) = s1 := by
              ext j
              simp only [Finset.mem_filter, and_iff_left_iff_imp]
              intro hj hcontra
              subst hcontra
              exact hnot_last hj
            rw [hfilt_eq] at hbij_cast
            omega
        by_cases hmi : m = i
        · subst hmi
          rw [Function.update_self, ← hm_orig, hsplit_card, ite_eq_left hv_last]
          omega
        · rw [Function.update_of_ne hmi, ← hm_orig, hsplit_card, hv_last]
          have hne_val : i.val + 1 ≠ m.val + 1 := fun h ↦ hmi (Fin.ext (by omega))
          rw [ite_eq_right hne_val, add_zero]
      · intro v₁ hv₁ v₂ hv₂ heq
        have hv1_last := (Finset.mem_filter.mp hv₁).2
        have hv2_last := (Finset.mem_filter.mp hv₂).2
        ext j
        refine Fin.lastCases (by rw [hv1_last, hv2_last]) (fun j' ↦ ?_) j
        exact congrFun heq j'
      · intro w hw
        have hw_bnd := mem_tupleFinset.mp (Finset.mem_filter.mp hw).1
        have hw_eq := (Finset.mem_filter.mp hw).2
        let v : Fin (k + 1) → ℕ := Fin.snoc w (i.val + 1)
        refine ⟨v, ?_, ?_⟩
        · rw [Finset.mem_filter]
          refine ⟨Finset.mem_filter.mpr ⟨mem_tupleFinset.mpr fun j ↦ ?_, ?_⟩, ?_⟩
          · refine Fin.lastCases ?_ (fun j' ↦ ?_) j
            · simp only [v, Fin.snoc_last]
              exact ⟨by omega, i.isLt⟩
            · simp only [v, Fin.snoc_castSucc]
              exact hw_bnd j'
          · ext m
            have hm_w : cpFreqVec n ⟨k, w⟩ m = Function.update x i (x i - 1) m := by rw [hw_eq]
            have hsplit_card :
                cpFreqVec n ⟨k + 1, v⟩ m =
                  cpFreqVec n ⟨k, w⟩ m + (if i.val + 1 = m.val + 1 then 1 else 0) := by
              dsimp only [cpFreqVec]
              let s1 := Finset.univ.filter fun j : Fin (k + 1) ↦ v j = m.val + 1
              let s0 := Finset.univ.filter fun j : Fin k ↦ w j = m.val + 1
              have hbij_cast :
                  (s1.filter fun j : Fin (k + 1) ↦ j ≠ Fin.last k).card = s0.card := by
                refine Finset.card_bij (fun j hj ↦ ⟨j.val, by
                  have hne : j ≠ Fin.last k := (Finset.mem_filter.mp hj).2
                  have hlt := j.isLt
                  have hval_ne : j.val ≠ k := fun h ↦ hne (Fin.ext h)
                  omega⟩) ?_ ?_ ?_
                · intro j hj
                  have hj1 := (Finset.mem_filter.mp hj).1
                  have hjv := (Finset.mem_filter.mp hj1).2
                  have hne : j ≠ Fin.last k := (Finset.mem_filter.mp hj).2
                  have hlt : j.val < k := Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp j.isLt)
                    (fun h ↦ hne (Fin.ext h))
                  have hcast : j = (⟨j.val, hlt⟩ : Fin k).castSucc := Fin.ext rfl
                  rw [hcast] at hjv
                  simp only [v, Fin.snoc_castSucc] at hjv
                  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hjv⟩
                · intro j₁ _ j₂ _ heq
                  exact Fin.ext (Fin.mk.inj heq)
                · intro j hj
                  refine ⟨j.castSucc, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
                    ⟨Finset.mem_univ _, by simp [v, (Finset.mem_filter.mp hj).2]⟩,
                    Fin.castSucc_ne_last j⟩, Fin.ext rfl⟩
              by_cases him : i.val + 1 = m.val + 1
              · rw [ite_eq_left him]
                have hmem_last : Fin.last k ∈ s1 := by
                  simp [s1, v, him]
                have hcard_split := Finset.card_erase_add_one hmem_last
                have herase_eq : s1.erase (Fin.last k) =
                    s1.filter fun j : Fin (k + 1) ↦ j ≠ Fin.last k := by
                  ext j
                  simp [Finset.mem_erase, and_comm]
                rw [herase_eq, hbij_cast] at hcard_split
                exact hcard_split.symm
              · rw [ite_eq_right him]
                have hnot_last : Fin.last k ∉ s1 := by
                  simp only [s1, Finset.mem_filter, Finset.mem_univ, true_and, v, Fin.snoc_last]
                  exact him
                have hfilt_eq : s1.filter (fun j : Fin (k + 1) ↦ j ≠ Fin.last k) = s1 := by
                  ext j
                  simp only [Finset.mem_filter, and_iff_left_iff_imp]
                  intro hj hcontra
                  subst hcontra
                  exact hnot_last hj
                rw [hfilt_eq] at hbij_cast
                omega
            rw [hsplit_card, hm_w]
            by_cases hmi : m = i
            · subst hmi
              rw [Function.update_self, ite_eq_left rfl]
              omega
            · have hne_val : i.val + 1 ≠ m.val + 1 := fun h ↦ hmi (Fin.ext (by omega))
              rw [Function.update_of_ne hmi, ite_eq_right hne_val, add_zero]
          · simp [v]
        · ext j; simp [v]
    have hcard_sum :
        F.card = ∑ i ∈ (Finset.univ.filter fun i : Fin n ↦ 1 ≤ x i),
          ((tupleFinset n k).filter (fun w ↦ cpFreqVec n ⟨k, w⟩ =
            Function.update x i (x i - 1))).card := by
      conv_lhs => rw [hpart, Finset.card_biUnion (fun i₁ hi₁ i₂ hi₂ hne ↦ hdisj hi₁ hi₂ hne)]
      refine Finset.sum_congr rfl fun i hi ↦ hfiber_card i (Finset.mem_filter.mp hi).2
    rw [show ((tupleFinset n (k + 1)).filter (fun v ↦ cpFreqVec n ⟨k + 1, v⟩ = x)) = F from rfl,
      hcard_sum, Finset.sum_mul]
    have hterm_eq : ∀ i ∈ (Finset.univ.filter fun i : Fin n ↦ 1 ≤ x i),
        ((tupleFinset n k).filter (fun w ↦ cpFreqVec n ⟨k, w⟩ =
            Function.update x i (x i - 1))).card * (∏ j : Fin n, (x j)!) =
          x i * k ! := by
      intro i hi
      have hxi : 1 ≤ x i := (Finset.mem_filter.mp hi).2
      have hsum_upd : ∑ j : Fin n, Function.update x i (x i - 1) j = k := by
        have h1 := Finset.add_sum_erase (Finset.univ : Finset (Fin n))
          (Function.update x i (x i - 1)) (Finset.mem_univ i)
        have h2 := Finset.add_sum_erase (Finset.univ : Finset (Fin n)) x (Finset.mem_univ i)
        have hcongr : ∑ j ∈ Finset.univ.erase i, Function.update x i (x i - 1) j =
            ∑ j ∈ Finset.univ.erase i, x j :=
          Finset.sum_congr rfl fun j hj ↦ Function.update_of_ne (Finset.ne_of_mem_erase hj) _ _
        rw [Function.update_self, hcongr] at h1
        omega
      have ih_i := ih (Function.update x i (x i - 1)) hsum_upd
      have hprod_upd : (∏ j : Fin n, (x j)!) =
          x i * ∏ j : Fin n, (Function.update x i (x i - 1) j)! := by
        have h1 := Finset.mul_prod_erase (Finset.univ : Finset (Fin n))
          (fun j ↦ (x j)!) (Finset.mem_univ i)
        have h2 := Finset.mul_prod_erase (Finset.univ : Finset (Fin n))
          (fun j ↦ (Function.update x i (x i - 1) j)!) (Finset.mem_univ i)
        have hcongr :
            (∏ j ∈ Finset.univ.erase i, (Function.update x i (x i - 1) j)!) =
              ∏ j ∈ Finset.univ.erase i, (x j)! :=
          Finset.prod_congr rfl fun j hj ↦ by
            rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
        rw [Function.update_self, hcongr] at h2
        have hfac : (x i)! = x i * (x i - 1)! := by
          obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : x i ≠ 0)
          rw [hm, Nat.succ_sub_one, Nat.factorial_succ]
        rw [← h1, ← h2, hfac, mul_assoc]
      rw [hprod_upd, ← mul_assoc, mul_comm _ (x i), mul_assoc, ih_i, mul_comm]
    rw [Finset.sum_congr rfl hterm_eq, ← Finset.sum_mul, Finset.sum_filter]
    have hsum_x : ∑ i : Fin n, (if 1 ≤ x i then x i else 0) = k + 1 := by
      rw [← hx]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      split_ifs with h
      · rfl
      · omega
    rw [hsum_x, Nat.factorial_succ]

/-! ### 4. Conditioning Theorems for LS-CPSM and NB-CPSM (Eqs. (2)–(5)) -/

private lemma cpSampleMeasure_totalSize_freqVec_eq {lam : ℝ} (hlam : 0 ≤ lam)
    {p : ℕ → ℝ} (hp_nn : ∀ r, 0 ≤ p r) (hp0 : p 0 = 0) (hp_sum : HasSum p 1)
    {n : ℕ} (_hn : 1 ≤ n) (x : Fin n → ℕ) :
    (cpSampleMeasure lam p).real {s | cpTotalSize s = n ∧ cpFreqVec n s = x} =
      if x ∈ freqVecs n then
        Real.exp (-lam) * ∏ i : Fin n, (lam * p (i.val + 1)) ^ (x i) / ((x i)! : ℝ)
      else 0 := by
  have : IsProbabilityMeasure (cpSampleMeasure lam p) :=
    isProbabilityMeasure_cpSampleMeasure hlam hp_nn hp_sum
  let A : Set (Σ k : ℕ, (Fin k → ℕ)) := {s | cpTotalSize s = n ∧ cpFreqVec n s = x}
  rw [measureReal_def, cpSampleMeasure_def, Measure.sum_apply _ (measurableSet_sigma_nat_fin A)]
  have hterm : ∀ s : Σ k : ℕ, (Fin k → ℕ),
      (ENNReal.ofReal (cpJointProb lam p s) • Measure.dirac s) A =
        ENNReal.ofReal (A.indicator (cpJointProb lam p) s) := by
    intro s
    by_cases hs : s ∈ A
    · simp [smul_apply, Measure.dirac_apply' _ (measurableSet_sigma_nat_fin A), hs]
    · simp [smul_apply, Measure.dirac_apply' _ (measurableSet_sigma_nat_fin A), hs]
  simp_rw [hterm]
  have hsumm := (hasSum_cpJointProb hlam hp_nn hp_sum).summable.indicator A
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun s ↦ indicator_nonneg (fun t _ ↦
      cpJointProb_nonneg hlam hp_nn t) s) hsumm,
    ENNReal.toReal_ofReal (tsum_nonneg fun s ↦ indicator_nonneg (fun t _ ↦
      cpJointProb_nonneg hlam hp_nn t) s)]
  by_cases hx : x ∈ freqVecs n
  · rw [ite_eq_left hx]
    set k : ℕ := blockCount x
    have hk_le : k ≤ n := blockCount_le_of_mem_freqVecs hx
    let F : Finset (Fin k → ℕ) := (tupleFinset n k).filter (fun v ↦ cpFreqVec n ⟨k, v⟩ = x)
    have htsum_eq :
        (∑' s : Σ k' : ℕ, (Fin k' → ℕ), A.indicator (cpJointProb lam p) s) =
          ∑ v ∈ F, cpJointProb lam p ⟨k, v⟩ := by
      have hsupp : ∀ s : Σ k' : ℕ, (Fin k' → ℕ),
          s ∉ F.map ⟨fun v ↦ ⟨k, v⟩, fun v₁ v₂ h ↦ by
            have := Sigma.ext_iff.mp h
            exact eq_of_heq this.2⟩ →
          A.indicator (cpJointProb lam p) s = 0 := by
        intro s hs_not
        by_cases hsA : s ∈ A
        · rw [indicator_of_mem hsA]
          by_cases hpos : ∀ j : Fin s.1, 1 ≤ s.2 j
          · have hsum_s : ∑ j : Fin s.1, s.2 j = n := hsA.1
            have hmem_fvw := cpFreqVec_mem_freqVecsWithBlocks hpos hsum_s
            rw [hsA.2, mem_freqVecsWithBlocks_iff] at hmem_fvw
            have hk_eq : s.1 = k := hmem_fvw.2.symm
            exfalso
            apply hs_not
            rw [Finset.mem_map]
            rcases s with ⟨k', v⟩
            dsimp only at hk_eq
            subst hk_eq
            refine ⟨v, Finset.mem_filter.mpr ⟨mem_tupleFinset.mpr fun j ↦ ⟨hpos j, ?_⟩, hsA.2⟩, rfl⟩
            exact hsum_s ▸ Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ j)
          · push Not at hpos
            obtain ⟨j0, hj0⟩ := hpos
            have hj0_eq : s.2 j0 = 0 := by omega
            unfold cpJointProb
            rw [Finset.prod_eq_zero (Finset.mem_univ j0) (by rw [hj0_eq, hp0]), mul_zero]
        · exact indicator_of_notMem hsA _
      rw [tsum_eq_sum hsupp, Finset.sum_map]
      refine Finset.sum_congr rfl fun v hv ↦ ?_
      have hv_bnd := mem_tupleFinset.mp (Finset.mem_filter.mp hv).1
      have hv_freq : cpFreqVec n ⟨k, v⟩ = x := (Finset.mem_filter.mp hv).2
      have hsum_v : ∑ j : Fin k, v j = n := by
        have hpos : ∀ j : Fin k, 1 ≤ v j := fun j ↦ (hv_bnd j).1
        have hle : ∀ j : Fin k, v j ≤ n := fun j ↦ (hv_bnd j).2
        have huniv := fin_univ_eq_biUnion_filter hpos hle
        have hdisj := pairwiseDisjoint_filter_eq_add_one (n := n) v
        calc
          ∑ j : Fin k, v j
            = ∑ i : Fin n, ∑ j ∈ (Finset.univ.filter fun j : Fin k ↦ v j = i.val + 1), v j := by
              conv_lhs =>
                rw [huniv, Finset.sum_biUnion (fun i₁ _ i₂ _ hne ↦ hdisj (by simp) (by simp) hne)]
          _ = ∑ i : Fin n, (i.val + 1) * cpFreqVec n ⟨k, v⟩ i := by
              refine Finset.sum_congr rfl fun i _ ↦ ?_
              have hc : ∑ j ∈ (Finset.univ.filter fun j : Fin k ↦ v j = i.val + 1), v j =
                  ∑ _j ∈ (Finset.univ.filter fun j : Fin k ↦ v j = i.val + 1), (i.val + 1) :=
                Finset.sum_congr rfl fun j hj ↦ (Finset.mem_filter.mp hj).2
              rw [hc, Finset.sum_const, smul_eq_mul, mul_comm]
              rfl
          _ = totalSize x := by rw [hv_freq, totalSize_def]
          _ = n := mem_freqVecs_iff.mp hx
      have hs_mem : (⟨k, v⟩ : Σ k' : ℕ, (Fin k' → ℕ)) ∈ A := ⟨hsum_v, hv_freq⟩
      exact indicator_of_mem hs_mem _
    rw [htsum_eq]
    have hconst : ∀ v ∈ F,
        cpJointProb lam p ⟨k, v⟩ =
          Real.exp (-lam) * (lam ^ k / (k ! : ℝ)) *
            ∏ i : Fin n, (p (i.val + 1)) ^ (x i) := by
      intro v hv
      have hv_bnd := mem_tupleFinset.mp (Finset.mem_filter.mp hv).1
      have hv_freq : cpFreqVec n ⟨k, v⟩ = x := (Finset.mem_filter.mp hv).2
      have hsum_v : ∑ j : Fin k, v j = n := by
        have hmem_fvw : cpFreqVec n ⟨k, v⟩ ∈ freqVecs n := by rw [hv_freq]; exact hx
        have hpos : ∀ j : Fin k, 1 ≤ v j := fun j ↦ (hv_bnd j).1
        have hle : ∀ j : Fin k, v j ≤ n := fun j ↦ (hv_bnd j).2
        have huniv : (Finset.univ : Finset (Fin k)) = (Finset.univ : Finset (Fin n)).biUnion
            (fun i : Fin n ↦ Finset.univ.filter fun j : Fin k ↦ v j = i.val + 1) := by
          ext j
          simp only [Finset.mem_univ, Finset.mem_biUnion, Finset.mem_filter, true_and, true_iff]
          have hj1 := hpos j
          have hjn := hle j
          refine ⟨⟨v j - 1, lt_of_lt_of_le (Nat.sub_lt hj1 zero_lt_one) hjn⟩, ?_⟩
          dsimp only
          omega
        have hdisj : PairwiseDisjoint (Finset.univ : Finset (Fin n))
            (fun i : Fin n ↦ Finset.univ.filter fun j : Fin k ↦ v j = i.val + 1) := by
          intro i₁ _ i₂ _ hne
          dsimp [Function.onFun]
          rw [Finset.disjoint_left]
          intro j h1 h2
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
          exact hne (Fin.ext (by omega))
        calc
          ∑ j : Fin k, v j
            = ∑ i : Fin n, ∑ j ∈ (Finset.univ.filter fun j : Fin k ↦ v j = i.val + 1), v j := by
              conv_lhs =>
                rw [huniv, Finset.sum_biUnion (fun i₁ _ i₂ _ hne ↦ hdisj (by simp) (by simp) hne)]
          _ = totalSize x := by
              rw [totalSize_def]
              refine Finset.sum_congr rfl fun i _ ↦ ?_
              have hc : ∑ j ∈ (Finset.univ.filter fun j : Fin k ↦ v j = i.val + 1), v j =
                  ∑ _j ∈ (Finset.univ.filter fun j : Fin k ↦ v j = i.val + 1), (i.val + 1) :=
                Finset.sum_congr rfl fun j hj ↦ (Finset.mem_filter.mp hj).2
              rw [hc, Finset.sum_const, smul_eq_mul, mul_comm, ← hv_freq]
              rfl
          _ = n := mem_freqVecs_iff.mp hx
      rw [cpJointProb, cpFreqVec_prod_eq p (fun j ↦ (hv_bnd j).1) hsum_v, hv_freq]
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul]
    have hcard := card_tupleFinset_filter_cpFreqVec k x (by rfl)
    have hcard_real : (F.card : ℝ) * (∏ i : Fin n, ((x i)! : ℝ)) = (k ! : ℝ) := by
      exact_mod_cast hcard
    have hfac_ne : (k ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
    have hprod_fac_ne : (∏ i : Fin n, ((x i)! : ℝ)) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun i _ ↦ Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (x i))
    have hcard_val : (F.card : ℝ) = (k ! : ℝ) / ∏ i : Fin n, ((x i)! : ℝ) :=
      eq_div_of_mul_eq hprod_fac_ne hcard_real
    have hlam_pow : lam ^ k = ∏ i : Fin n, lam ^ (x i) := by
      dsimp only [k]
      rw [blockCount_def, Finset.prod_pow_eq_pow_sum]
    rw [hcard_val, hlam_pow]
    have hprod_mul :
        (∏ i : Fin n, (lam * p (i.val + 1)) ^ (x i) / ((x i)! : ℝ)) =
          ((∏ i : Fin n, lam ^ (x i)) * (∏ i : Fin n, (p (i.val + 1)) ^ (x i))) /
            (∏ i : Fin n, ((x i)! : ℝ)) := by
      simp_rw [mul_pow, Finset.prod_div_distrib, Finset.prod_mul_distrib]
    rw [hprod_mul]
    field_simp [hfac_ne, hprod_fac_ne]
  · rw [ite_eq_right hx]
    have hzero : ∀ s : Σ k : ℕ, (Fin k → ℕ), A.indicator (cpJointProb lam p) s = 0 := by
      intro s
      by_cases hsA : s ∈ A
      · by_cases hpos : ∀ j : Fin s.1, 1 ≤ s.2 j
        · have hmem := cpFreqVec_mem_freqVecsWithBlocks hpos hsA.1
          rw [hsA.2, mem_freqVecsWithBlocks_iff] at hmem
          exact False.elim (hx (mem_freqVecs_iff.mpr hmem.1))
        · push Not at hpos
          obtain ⟨j0, hj0⟩ := hpos
          have hj0_eq : s.2 j0 = 0 := by omega
          rw [indicator_of_mem hsA, cpJointProb,
            Finset.prod_eq_zero (Finset.mem_univ j0) (by rw [hj0_eq, hp0]), mul_zero]
      · exact indicator_of_notMem hsA _
    simp [hzero]

private lemma cpSampleMeasure_totalSize_eq {lam : ℝ} (hlam : 0 ≤ lam)
    {p : ℕ → ℝ} (hp_nn : ∀ r, 0 ≤ p r) (hp0 : p 0 = 0) (hp_sum : HasSum p 1)
    {n : ℕ} (hn : 1 ≤ n) :
    (cpSampleMeasure lam p).real {s | cpTotalSize s = n} =
      ∑ x ∈ freqVecs n,
        Real.exp (-lam) * ∏ i : Fin n, (lam * p (i.val + 1)) ^ (x i) / ((x i)! : ℝ) := by
  have : IsProbabilityMeasure (cpSampleMeasure lam p) :=
    isProbabilityMeasure_cpSampleMeasure hlam hp_nn hp_sum
  have hpart :
      ({s : Σ k : ℕ, (Fin k → ℕ) | cpTotalSize s = n ∧ cpJointProb lam p s ≠ 0}) ⊆
        ⋃ x ∈ freqVecs n, {s | cpTotalSize s = n ∧ cpFreqVec n s = x} := by
    intro s hs
    have hpos : ∀ j : Fin s.1, 1 ≤ s.2 j := by
      intro j
      by_contra hlt
      have hj0 : s.2 j = 0 := by omega
      apply hs.2
      unfold cpJointProb
      rw [Finset.prod_eq_zero (Finset.mem_univ j) (by rw [hj0, hp0]), mul_zero]
    have hmem := cpFreqVec_mem_freqVecsWithBlocks hpos hs.1
    rw [mem_freqVecsWithBlocks_iff] at hmem
    exact Set.mem_biUnion (mem_freqVecs_iff.mpr hmem.1) ⟨hs.1, rfl⟩
  have hmeas_zero :
      (cpSampleMeasure lam p).real {s | cpTotalSize s = n ∧ cpJointProb lam p s = 0} = 0 := by
    let Z : Set (Σ k : ℕ, (Fin k → ℕ)) := {s | cpTotalSize s = n ∧ cpJointProb lam p s = 0}
    rw [measureReal_def, cpSampleMeasure_def, Measure.sum_apply _ (measurableSet_sigma_nat_fin Z)]
    have hterm : ∀ s : Σ k : ℕ, (Fin k → ℕ),
        (ENNReal.ofReal (cpJointProb lam p s) • Measure.dirac s) Z = 0 := by
      intro s
      rw [smul_apply, Measure.dirac_apply' _ (measurableSet_sigma_nat_fin Z)]
      by_cases hs : s ∈ Z
      · have hs2 : cpJointProb lam p s = 0 := hs.2
        simp [hs2]
      · simp [Set.indicator_of_notMem hs]
    simp [Z, hterm]
  have hunion_eq :
      (cpSampleMeasure lam p).real {s | cpTotalSize s = n} =
        (cpSampleMeasure lam p).real
          (⋃ x ∈ freqVecs n, {s | cpTotalSize s = n ∧ cpFreqVec n s = x}) := by
    apply le_antisymm
    · have hsub : {s : Σ k : ℕ, (Fin k → ℕ) | cpTotalSize s = n} ⊆
          (⋃ x ∈ freqVecs n, {s | cpTotalSize s = n ∧ cpFreqVec n s = x}) ∪
            {s | cpTotalSize s = n ∧ cpJointProb lam p s = 0} := by
        intro s hs
        by_cases hpz : cpJointProb lam p s = 0
        · exact Or.inr ⟨hs, hpz⟩
        · exact Or.inl (hpart ⟨hs, hpz⟩)
      calc
        (cpSampleMeasure lam p).real {s | cpTotalSize s = n}
          ≤ (cpSampleMeasure lam p).real
              ((⋃ x ∈ freqVecs n, {s | cpTotalSize s = n ∧ cpFreqVec n s = x}) ∪
                {s | cpTotalSize s = n ∧ cpJointProb lam p s = 0}) :=
              measureReal_mono hsub (measure_ne_top _ _)
        _ ≤ (cpSampleMeasure lam p).real
              (⋃ x ∈ freqVecs n, {s | cpTotalSize s = n ∧ cpFreqVec n s = x}) +
              (cpSampleMeasure lam p).real {s | cpTotalSize s = n ∧ cpJointProb lam p s = 0} :=
              measureReal_union_le _ _
        _ = (cpSampleMeasure lam p).real
              (⋃ x ∈ freqVecs n, {s | cpTotalSize s = n ∧ cpFreqVec n s = x}) := by
              rw [hmeas_zero, add_zero]
    · refine measureReal_mono (Set.iUnion₂_subset fun x _ _ hs ↦ hs.1) (measure_ne_top _ _)
  rw [hunion_eq, measureReal_biUnion_finset]
  · refine Finset.sum_congr rfl fun x hx ↦ ?_
    rw [cpSampleMeasure_totalSize_freqVec_eq hlam hp_nn hp0 hp_sum hn x, ite_eq_left hx]
  · intro x₁ _ x₂ _ hne
    dsimp [Function.onFun]
    rw [Set.disjoint_left]
    intro s h1 h2
    exact hne (h1.2.symm.trans h2.2)
  · intro _ _; exact measurableSet_sigma_nat_fin _

/-- **Log-series compound Poisson conditioning (Eqs. (2)–(3))**: for $q \in (0, 1)$, $z > 0$,
and $n \ge 1$,
$$\Pr[S = n] = (1 - q)^z q^n \frac{(z)_{(n)}}{n!} > 0$$
and for every $x : \mathrm{Fin}\, n \to \mathbb{N}$,
$$\frac{\Pr[S = n,\; (M_1, \dots, M_n) = x]}{\Pr[S = n]} = p_{\mathrm{LS}}(z, n; x).$$ -/
theorem lsCompoundPoisson_cond_eq_lsCompoundPoissonProb {q z : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (hz : 0 < z) {n : ℕ} (hn : 1 ≤ n) (x : Fin n → ℕ) :
    let lam := -z * Real.log (1 - q)
    let μ := cpSampleMeasure lam (logSeriesPMF q)
    μ.real {s | cpTotalSize s = n} =
        Real.exp (-lam) * q ^ n * ((ascPochhammer ℝ n).eval z / (n ! : ℝ)) ∧
      0 < μ.real {s | cpTotalSize s = n} ∧
      μ.real {s | cpTotalSize s = n ∧ cpFreqVec n s = x} / μ.real {s | cpTotalSize s = n} =
        lsCompoundPoissonProb z n x := by
  intro lam μ
  have hlog_neg : Real.log (1 - q) < 0 := Real.log_neg (by linarith) (by linarith)
  have hlam_pos : 0 < lam := mul_pos_of_neg_of_neg (neg_neg_of_pos hz) hlog_neg
  have hterm_id : ∀ y ∈ freqVecs n,
      Real.exp (-lam) * ∏ i : Fin n, (lam * logSeriesPMF q (i.val + 1)) ^ (y i) / ((y i)! : ℝ) =
        Real.exp (-lam) * q ^ n *
          (z ^ (blockCount y) * epBlockWeightOne 0 y) := by
    intro y hy
    have hlog_ne : Real.log (1 - q) ≠ 0 := hlog_neg.ne
    have hprod_eq :
        (∏ i : Fin n, (lam * logSeriesPMF q (i.val + 1)) ^ (y i) / ((y i)! : ℝ)) =
          q ^ n * (z ^ (blockCount y) * epBlockWeightOne 0 y) := by
      rw [epBlockWeightOne_zero, blockCount_def, ← Finset.prod_pow_eq_pow_sum,
        ← Finset.prod_mul_distrib]
      have hqn : q ^ n = ∏ i : Fin n, q ^ ((i.val + 1) * y i) := by
        rw [Finset.prod_pow_eq_pow_sum]
        congr 1
        exact (mem_freqVecs_iff.mp hy).symm
      rw [hqn, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      rw [logSeriesPMF, ite_eq_left (by omega : 1 ≤ i.val + 1)]
      have hlam_mul : lam * (-(1 / (((i.val + 1 : ℕ) : ℝ) * Real.log (1 - q))) * q ^ (i.val + 1)) =
          (z / ((i.val + 1 : ℕ) : ℝ)) * q ^ (i.val + 1) := by
        dsimp only [lam]
        push_cast
        field_simp [hlog_ne]
      rw [hlam_mul, mul_pow, pow_mul]
      push_cast
      ring
    rw [hprod_eq]
    ring
  have hjoint :
      μ.real {s | cpTotalSize s = n ∧ cpFreqVec n s = x} =
        if x ∈ freqVecs n then
          Real.exp (-lam) * q ^ n * (z ^ (blockCount x) * epBlockWeightOne 0 x)
        else 0 := by
    rw [cpSampleMeasure_totalSize_freqVec_eq hlam_pos.le (logSeriesPMF_nonneg hq0 hq1)
      (logSeriesPMF_zero q) (hasSum_logSeriesPMF hq0 hq1) hn x]
    split_ifs with hx
    · exact hterm_id x hx
    · rfl
  have hS :
      μ.real {s | cpTotalSize s = n} =
        Real.exp (-lam) * q ^ n * ((ascPochhammer ℝ n).eval z / (n ! : ℝ)) := by
    rw [cpSampleMeasure_totalSize_eq hlam_pos.le (logSeriesPMF_nonneg hq0 hq1)
      (logSeriesPMF_zero q) (hasSum_logSeriesPMF hq0 hq1) hn, Finset.sum_congr rfl hterm_id,
      ← Finset.mul_sum]
    have hnorm := sum_freqVecs_epAscendingProd_mul_epBlockWeightOne n 0 z
    simp only [epAscendingProd_zero] at hnorm
    rw [hnorm]
  have hpoch_pos : 0 < (ascPochhammer ℝ n).eval z := by
    have hpos : ∀ m : ℕ, 0 < (ascPochhammer ℝ m).eval z := by
      intro m
      induction m with
      | zero => simp
      | succ m ih => rw [ascPochhammer_succ_eval]; exact mul_pos ih (by positivity)
    exact hpos n
  have hS_pos : 0 < μ.real {s | cpTotalSize s = n} := by
    rw [hS]
    positivity
  refine ⟨hS, hS_pos, ?_⟩
  rw [hjoint, hS]
  by_cases hx : x ∈ freqVecs n
  · rw [ite_eq_left hx, lsCompoundPoissonProb_def, ite_eq_left hx]
    have hprod_ep : z ^ (blockCount x) * epBlockWeightOne 0 x =
        ∏ i : Fin n, ((z / ((i.val + 1 : ℕ) : ℝ)) ^ (x i) / ((x i)! : ℝ)) := by
      rw [epBlockWeightOne_zero, blockCount_def, ← Finset.prod_pow_eq_pow_sum,
        ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      rw [div_eq_mul_inv (z : ℝ), one_div, mul_pow]
      ring
    rw [hprod_ep]
    have hexp_ne : Real.exp (-lam) ≠ 0 := Real.exp_ne_zero _
    have hqn_ne : q ^ n ≠ 0 := pow_ne_zero n hq0.ne'
    have hfac_ne : (n ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
    have hpoch_ne : (ascPochhammer ℝ n).eval z ≠ 0 := hpoch_pos.ne'
    field_simp [hexp_ne, hqn_ne, hfac_ne, hpoch_ne]
  · rw [ite_eq_right hx, lsCompoundPoissonProb_def, ite_eq_right hx, zero_div]

/-- Measure-level conditioning form of **Eqs. (2)–(3)**: pushing forward the conditional
compound Poisson measure given `cpTotalSize = n` by `cpFreqVec n` equals `epSamplingMeasure 0 z n`.
-/
theorem cond_cpSampleMeasure_map_cpFreqVec_ls {q z : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (hz : 0 < z) {n : ℕ} (hn : 1 ≤ n) :
    ((cpSampleMeasure (-z * Real.log (1 - q)) (logSeriesPMF q))[| {s | cpTotalSize s = n}]).map
        (cpFreqVec n) =
      epSamplingMeasure 0 z n := by
  let lam := -z * Real.log (1 - q)
  let μ := cpSampleMeasure lam (logSeriesPMF q)
  have hlog_neg : Real.log (1 - q) < 0 := Real.log_neg (by linarith) (by linarith)
  have hlam_pos : 0 < lam := mul_pos_of_neg_of_neg (neg_neg_of_pos hz) hlog_neg
  have : IsProbabilityMeasure μ :=
    isProbabilityMeasure_cpSampleMeasure hlam_pos.le (logSeriesPMF_nonneg hq0 hq1)
      (hasSum_logSeriesPMF hq0 hq1)
  have hS_pos : 0 < μ.real {s | cpTotalSize s = n} :=
    (lsCompoundPoisson_cond_eq_lsCompoundPoissonProb hq0 hq1 hz hn 0).2.1
  have hS_ne0 : μ {s | cpTotalSize s = n} ≠ 0 := by
    intro h0
    rw [measureReal_def, h0, ENNReal.toReal_zero] at hS_pos
    exact lt_irrefl 0 hS_pos
  have hmeas_freq : Measurable (cpFreqVec n) := fun _ _ ↦ measurableSet_sigma_nat_fin _
  refine Measure.ext_of_singleton fun x ↦ ?_
  rw [Measure.map_apply hmeas_freq (measurableSet_singleton x),
    epSamplingMeasure_singleton, ← lsCompoundPoissonProb_eq_epSamplingProb_zero hz hn x,
    ← (lsCompoundPoisson_cond_eq_lsCompoundPoissonProb hq0 hq1 hz hn x).2.2]
  rw [cond_apply (measurableSet_sigma_nat_fin _), measureReal_def, measureReal_def,
    ← ENNReal.toReal_div, ENNReal.ofReal_toReal (ENNReal.div_ne_top (measure_ne_top _ _) hS_ne0),
    div_eq_mul_inv, mul_comm]
  rfl

private lemma nbCompoundPoisson_joint_eq {α q z : ℝ} (hq0 : 0 < q) (_hq1 : q < 1)
    (hden : 1 - (1 - q) ^ α ≠ 0) (hlam : 0 ≤ z * (1 - (1 - q) ^ α))
    (hp_nn : ∀ r, 0 ≤ nbTypePMF α q r) (hp_sum : HasSum (nbTypePMF α q) 1)
    {n : ℕ} (hn : 1 ≤ n) (x : Fin n → ℕ) :
    let lam := z * (1 - (1 - q) ^ α)
    let μ := cpSampleMeasure lam (nbTypePMF α q)
    μ.real {s | cpTotalSize s = n ∧ cpFreqVec n s = x} =
      if x ∈ freqVecs n then
        Real.exp (-lam) * q ^ n * (z ^ (blockCount x) * epBlockWeight α x)
      else 0 := by
  intro lam μ
  rw [cpSampleMeasure_totalSize_freqVec_eq hlam hp_nn (nbTypePMF_zero α q) hp_sum hn x]
  split_ifs with hx
  · have hqn : q ^ n = ∏ i : Fin n, q ^ ((i.val + 1) * x i) := by
      rw [Finset.prod_pow_eq_pow_sum]
      congr 1
      exact (mem_freqVecs_iff.mp hx).symm
    have hprod_eq :
        (∏ i : Fin n, (lam * nbTypePMF α q (i.val + 1)) ^ (x i) / ((x i)! : ℝ)) =
          q ^ n * (z ^ (blockCount x) * epBlockWeight α x) := by
      rw [hqn, epBlockWeight_def, blockCount_def, ← Finset.prod_pow_eq_pow_sum,
        ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      rw [nbTypePMF_eq_ascPochhammer α q (by omega : 1 ≤ i.val + 1), Nat.add_sub_cancel]
      have hlam_mul :
          lam * (1 / (1 - (1 - q) ^ α) *
              (α * (ascPochhammer ℝ i.val).eval (1 - α) / (((i.val + 1)! : ℝ))) *
              q ^ (i.val + 1)) =
            z * (α * (ascPochhammer ℝ i.val).eval (1 - α) / (((i.val + 1)! : ℝ))) *
              q ^ (i.val + 1) := by
        dsimp only [lam]
        field_simp [hden]
      rw [hlam_mul, mul_pow, mul_pow, pow_mul]
      ring
    rw [hprod_eq]
    ring
  · rfl

/-- **Negative binomial compound Poisson conditioning (Eqs. (4)–(5))**: for $q \in (0, 1)$,
$n \ge 1$, and either ($\alpha \in (0, 1), z > 0$) or ($\alpha < 0, z < 0$),
$$\Pr[S = n] = e^{-z(1 - (1 - q)^\alpha)} q^n \frac{B_n(\alpha, z)}{n!} > 0$$
and for every $x : \mathrm{Fin}\, n \to \mathbb{N}$,
$$\frac{\Pr[S = n,\; (M_1, \dots, M_n) = x]}{\Pr[S = n]} = p_{\mathrm{NB}}(\alpha, z, n; x).$$ -/
theorem nbCompoundPoisson_cond_eq_nbSamplingProb {α q z : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (hreg : (0 < α ∧ α < 1 ∧ 0 < z) ∨ (α < 0 ∧ z < 0)) {n : ℕ} (hn : 1 ≤ n)
    (x : Fin n → ℕ) :
    let lam := z * (1 - (1 - q) ^ α)
    let μ := cpSampleMeasure lam (nbTypePMF α q)
    μ.real {s | cpTotalSize s = n} =
        Real.exp (-lam) * q ^ n * (nbNormalizer α z n / (n ! : ℝ)) ∧
      0 < μ.real {s | cpTotalSize s = n} ∧
      μ.real {s | cpTotalSize s = n ∧ cpFreqVec n s = x} / μ.real {s | cpTotalSize s = n} =
        nbSamplingProb α z n x := by
  intro lam μ
  have h1q_pos : 0 < 1 - q := by linarith
  have hden : 1 - (1 - q) ^ α ≠ 0 := by
    rcases hreg with ⟨hα0, _, _⟩ | ⟨hα, _⟩
    · exact (sub_pos.mpr (Real.rpow_lt_one h1q_pos.le (by linarith) hα0)).ne'
    · have hpow_gt : 1 < (1 - q) ^ α := by
        have h1 : (1 - q) ^ (-α) < 1 := Real.rpow_lt_one h1q_pos.le (by linarith) (neg_pos.mpr hα)
        rw [Real.rpow_neg h1q_pos.le] at h1
        exact (inv_lt_one₀ (Real.rpow_pos_of_pos h1q_pos α)).mp h1
      exact (sub_neg.mpr hpow_gt).ne
  have hlam_pos : 0 < lam := by
    rcases hreg with ⟨hα0, _, hz⟩ | ⟨hα, hz⟩
    · exact mul_pos hz (sub_pos.mpr (Real.rpow_lt_one h1q_pos.le (by linarith) hα0))
    · have hpow_gt : 1 < (1 - q) ^ α := by
        have h1 : (1 - q) ^ (-α) < 1 := Real.rpow_lt_one h1q_pos.le (by linarith) (neg_pos.mpr hα)
        rw [Real.rpow_neg h1q_pos.le] at h1
        exact (inv_lt_one₀ (Real.rpow_pos_of_pos h1q_pos α)).mp h1
      exact mul_pos_of_neg_of_neg hz (sub_neg.mpr hpow_gt)
  have hp_nn : ∀ r, 0 ≤ nbTypePMF α q r := by
    rcases hreg with ⟨hα0, hα1, _⟩ | ⟨hα, _⟩
    · exact nbTypePMF_nonneg_of_pos hα0 hα1 hq0 hq1
    · exact nbTypePMF_nonneg_of_neg hα hq0 hq1
  have hp_sum : HasSum (nbTypePMF α q) 1 := hasSum_nbTypePMF hq0 hq1 hden
  have hB_pos : 0 < nbNormalizer α z n := by
    rcases hreg with ⟨hα0, hα1, hz⟩ | ⟨hα, hz⟩
    · exact nbNormalizer_pos_of_pos hα0 hα1 hz hn
    · exact nbNormalizer_pos_of_neg hα hz hn
  have hjoint := nbCompoundPoisson_joint_eq hq0 hq1 hden hlam_pos.le hp_nn hp_sum hn x
  dsimp only at hjoint
  have hS :
      μ.real {s | cpTotalSize s = n} =
        Real.exp (-lam) * q ^ n * (nbNormalizer α z n / (n ! : ℝ)) := by
    rw [cpSampleMeasure_totalSize_eq hlam_pos.le hp_nn (nbTypePMF_zero α q) hp_sum hn]
    have hterm : ∀ y ∈ freqVecs n,
        Real.exp (-lam) *
            ∏ i : Fin n, (lam * nbTypePMF α q (i.val + 1)) ^ (y i) / ((y i)! : ℝ) =
          Real.exp (-lam) * q ^ n * (z ^ (blockCount y) * epBlockWeight α y) := by
      intro y hy
      have h := nbCompoundPoisson_joint_eq hq0 hq1 hden hlam_pos.le hp_nn hp_sum hn y
      dsimp only at h
      rw [cpSampleMeasure_totalSize_freqVec_eq hlam_pos.le hp_nn (nbTypePMF_zero α q) hp_sum hn y,
        ite_eq_left hy, ite_eq_left hy] at h
      exact h
    rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, sum_freqVecs_pow_mul_epBlockWeight]
  have hS_pos : 0 < μ.real {s | cpTotalSize s = n} := by
    rw [hS]
    positivity
  refine ⟨hS, hS_pos, ?_⟩
  rw [hjoint, hS]
  by_cases hx : x ∈ freqVecs n
  · rw [ite_eq_left hx, nbSamplingProb_def, ite_eq_left hx]
    have hexp_ne : Real.exp (-lam) ≠ 0 := Real.exp_ne_zero _
    have hqn_ne : q ^ n ≠ 0 := pow_ne_zero n hq0.ne'
    have hfac_ne : (n ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
    have hB_ne : nbNormalizer α z n ≠ 0 := hB_pos.ne'
    dsimp only [lam]
    field_simp [hexp_ne, hqn_ne, hfac_ne, hB_ne]
  · rw [ite_eq_right hx, nbSamplingProb_of_not_mem hx, zero_div]

/-- Measure-level conditioning form of **Eqs. (4)–(5)**: pushing forward the conditional
compound Poisson measure given `cpTotalSize = n` by `cpFreqVec n` equals `nbSamplingMeasure α z n`.
-/
theorem cond_cpSampleMeasure_map_cpFreqVec_nb {α q z : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (hreg : (0 < α ∧ α < 1 ∧ 0 < z) ∨ (α < 0 ∧ z < 0)) {n : ℕ} (hn : 1 ≤ n) :
    ((cpSampleMeasure (z * (1 - (1 - q) ^ α)) (nbTypePMF α q))[| {s | cpTotalSize s = n}]).map
        (cpFreqVec n) =
      nbSamplingMeasure α z n := by
  let lam := z * (1 - (1 - q) ^ α)
  let μ := cpSampleMeasure lam (nbTypePMF α q)
  have h1q_pos : 0 < 1 - q := by linarith
  have hden : 1 - (1 - q) ^ α ≠ 0 := by
    rcases hreg with ⟨hα0, _, _⟩ | ⟨hα, _⟩
    · exact (sub_pos.mpr (Real.rpow_lt_one h1q_pos.le (by linarith) hα0)).ne'
    · have hpow_gt : 1 < (1 - q) ^ α := by
        have h1 : (1 - q) ^ (-α) < 1 := Real.rpow_lt_one h1q_pos.le (by linarith) (neg_pos.mpr hα)
        rw [Real.rpow_neg h1q_pos.le] at h1
        exact (inv_lt_one₀ (Real.rpow_pos_of_pos h1q_pos α)).mp h1
      exact (sub_neg.mpr hpow_gt).ne
  have hlam_pos : 0 < lam := by
    rcases hreg with ⟨hα0, _, hz⟩ | ⟨hα, hz⟩
    · exact mul_pos hz (sub_pos.mpr (Real.rpow_lt_one h1q_pos.le (by linarith) hα0))
    · have hpow_gt : 1 < (1 - q) ^ α := by
        have h1 : (1 - q) ^ (-α) < 1 := Real.rpow_lt_one h1q_pos.le (by linarith) (neg_pos.mpr hα)
        rw [Real.rpow_neg h1q_pos.le] at h1
        exact (inv_lt_one₀ (Real.rpow_pos_of_pos h1q_pos α)).mp h1
      exact mul_pos_of_neg_of_neg hz (sub_neg.mpr hpow_gt)
  have hp_nn : ∀ r, 0 ≤ nbTypePMF α q r := by
    rcases hreg with ⟨hα0, hα1, _⟩ | ⟨hα, _⟩
    · exact nbTypePMF_nonneg_of_pos hα0 hα1 hq0 hq1
    · exact nbTypePMF_nonneg_of_neg hα hq0 hq1
  have : IsProbabilityMeasure μ :=
    isProbabilityMeasure_cpSampleMeasure hlam_pos.le hp_nn (hasSum_nbTypePMF hq0 hq1 hden)
  have hS_pos : 0 < μ.real {s | cpTotalSize s = n} :=
    (nbCompoundPoisson_cond_eq_nbSamplingProb hq0 hq1 hreg hn 0).2.1
  have hS_ne0 : μ {s | cpTotalSize s = n} ≠ 0 := by
    intro h0
    rw [measureReal_def, h0, ENNReal.toReal_zero] at hS_pos
    exact lt_irrefl 0 hS_pos
  have hmeas_freq : Measurable (cpFreqVec n) := fun _ _ ↦ measurableSet_sigma_nat_fin _
  refine Measure.ext_of_singleton fun x ↦ ?_
  rw [Measure.map_apply hmeas_freq (measurableSet_singleton x),
    nbSamplingMeasure_singleton,
    ← (nbCompoundPoisson_cond_eq_nbSamplingProb hq0 hq1 hreg hn x).2.2]
  rw [cond_apply (measurableSet_sigma_nat_fin _), measureReal_def, measureReal_def,
    ← ENNReal.toReal_div, ENNReal.ofReal_toReal (ENNReal.div_ne_top (measure_ne_top _ _) hS_ne0),
    div_eq_mul_inv, mul_comm]
  rfl

end

end Papers.arxiv_2111_02731

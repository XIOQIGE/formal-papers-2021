module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Emad-Eldin AA Aly, Nadjib Bouzar,
   "Stationary underdispersed INAR(1) models based on the backward approach",
   arXiv:2103.10471 (v1), https://arxiv.org/abs/2103.10471. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2103_10471.Foundations
public import Papers.arxiv_2103_10471.InnovationLaws

import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.Summable
import TauCeti.Analysis.Analytic.OfScalars
import TauCeti.Probability.Distributions.Binomial.ConvolutionPower

/-!
# Stationary INAR(1) Model with Bernoulli($p$) Innovations (Section 4 & Appendix)

Formalization of Section 4 and the Appendix proof of Theorem 5 (`main.tex` lines 658–837 and
1619–1774) together with shared Binomial innovation prerequisites from Emad-Eldin A. A. Aly and
Nadjib Bouzar, *Stationary underdispersed INAR(1) models based on the backward approach*
(`arXiv:2103.10471v1`), under standard Lean axioms.

## Main declarations

- **Innovation properties and analyticity**: `analyticOnNhd_pgf_of_integrableExpSet_eq_univ`,
  `integrable_pow_natCast_binomial`, `countMean_binomial`, `countVariance_binomial`,
  `isUnderdispersed_binomial`, `factorialCumulant_binomial_one`, `factorialCumulant_binomial`,
  `kStepInnovationLaw_binomial_one`, `kStepInnovationLaw_binomial`.
- **Bernoulli($p$) INAR(1) model (Section 4 & Appendix, Theorem 5)**: `bernLogPGF`, `bernPCPDLam`,
  `bernPCPDWeight`, `summable_bernLogPGF_term`, `bernPCPDLam_pos`,
  `tendsto_kempPoissonianBinomialMeasure_real_singleton`,
  `tendsto_kempPoissonianBinomialMeasure_probabilityMeasure`,
  `hasSum_backwardStationaryLaw_binomial_one_real_singleton`,
  `hasSum_tailProb_backwardStationaryLaw_binomial_one`,
  `integrableExpSet_id_map_cast_backwardStationaryLaw_binomial_one`,
  `pgf_backwardStationaryLaw_binomial_one_eq_qPochhammerInf`,
  `pgf_backwardStationaryLaw_binomial_one_eq_one_add_tsum`,
  `hasSum_pgf_backwardStationaryLaw_binomial_one_sub_one`,
  `pgf_backwardStationaryLaw_binomial_one_eq_exp_neg_bernLogPGF`,
  `pgf_backwardStationaryLaw_binomial_one_eq_exp`,
  `hasSum_log_pgf_one_add_backwardStationaryLaw_binomial_one`,
  `not_summable_fcgf_binomial_one_neg_inv`,
  `isPCPD_backwardStationaryLaw_binomial_one`,
  `inar1Kernel_binomial_one_real_singleton`, `inar1Kernel_binomial_one_pow_apply`,
  `pgf_inar1Kernel_binomial_one_pow_apply`, `countMean_backwardStationaryLaw_binomial_one`,
  `countVariance_backwardStationaryLaw_binomial_one`,
  `dispersionIndex_backwardStationaryLaw_binomial_one`,
  `isUnderdispersed_backwardStationaryLaw_binomial_one`,
  `factorialMoment_backwardStationaryLaw_binomial_one`,
  `moment_backwardStationaryLaw_binomial_one`,
  `factorialCumulant_backwardStationaryLaw_binomial_one`,
  `countCumulant_backwardStationaryLaw_binomial_one`.

## Source correspondence

- `main.tex` (`arXiv:2103.10471v1`):
  - Section 4 & Appendix, Theorem 5 (`\label{pmf_Bern}`, `\label{tail_Bern}`, `\label{Bern1}`,
    `\label{Bern2}`, `\label{Bern3}`, `\label{pcpd_2}`, lines 686–734 & 1619–1774).
  - Section 4 properties (`\label{tranber}`, `\label{fact_mom_Bern}`, `\label{facmom}`,
    `\label{mom_Bern}`, `\label{fact_cum_Bern}`, `\label{cumfaccum_Bern}`, lines 735–836).

## Source notes

- `\label{tranber}` (line 746) writes $\alpha^{k-1}$ and $\binom{l}{k-1}$ for $k \le l$; at $k = 0$
  the value is $(1 - p)(1 - \alpha)^l$ under $\binom{l}{-1} = 0$.
- `\label{cumfaccum_Bern}` (line 816) starts the printed sum at $j = 0$, where $S(r, 0) = 0$ for
  $r \ge 1$ makes the $j = 0$ term vanish.
- Line 771 writes $(\mu_{[r]}, n \ge 1)$ for $r \ge 1$; line 804 states the FCGF series converges
  everywhere, whereas its radius of convergence is $p^{-1} > 1$; line 1745 writes
  $(-1)^{n+1} a_n(p, \alpha)$ before using $a_n(p, \alpha)$ in line 1755.
-/

public section

namespace Papers.arxiv_2103_10471

open Filter Finset MeasureTheory ProbabilityTheory TauCeti.Probability
open scoped ENNReal NNReal ProbabilityTheory Topology unitInterval

/-! ### Auxiliary $q$-Pochhammer, analyticity, and Binomial innovation lemmas -/

section HelpersAndInnovations

private noncomputable def eulerWeight (α p : ℝ) (k : ℕ) : ℝ :=
  p ^ k * α ^ (k.choose 2) / ∏ l ∈ Finset.Icc 1 k, (1 - α ^ l)

private def sigmaFinEquivProd : (n : ℕ) × Fin (n + 1) ≃ ℕ × ℕ where
  toFun s := (s.2.1, s.1 - s.2.1)
  invFun km := ⟨km.1 + km.2, ⟨km.1, by omega⟩⟩
  left_inv := fun ⟨n, ⟨j, hj⟩⟩ ↦ by
    have hn : j + (n - j) = n := Nat.add_sub_of_le (Nat.lt_succ_iff.mp hj)
    exact Sigma.ext hn ((Fin.heq_ext_iff (congrArg (· + 1) hn)).mpr rfl)
  right_inv := fun ⟨j, m⟩ ↦ by simp

private lemma prod_Icc_one_sub_eq_qPochhammer (α : ℝ) (r : ℕ) :
    (∏ l ∈ Finset.Icc 1 r, (1 - α ^ l)) = TauCeti.qPochhammer α α r := by
  rw [TauCeti.qPochhammer_def]
  symm
  refine Finset.prod_bij (fun k _ ↦ k + 1) ?_ ?_ ?_ ?_
  · intro k hk; rw [Finset.mem_range] at hk; rw [Finset.mem_Icc]; omega
  · intro k₁ _ k₂ _ h; omega
  · intro l hl; rw [Finset.mem_Icc] at hl; exact ⟨l - 1, Finset.mem_range.mpr (by omega), by omega⟩
  · intro k _; rw [← pow_succ']

private lemma prod_Icc_one_sub_pos {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (r : ℕ) :
    0 < ∏ l ∈ Finset.Icc 1 r, (1 - α ^ l) := by
  rw [prod_Icc_one_sub_eq_qPochhammer]
  exact TauCeti.qPochhammer_pos hα1 hα0.le hα1.le r

private lemma eulerWeight_nonneg {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) {c : ℝ} (hc : 0 ≤ c)
    (k : ℕ) : 0 ≤ eulerWeight α c k :=
  div_nonneg (mul_nonneg (pow_nonneg hc _) (pow_nonneg hα0.le _))
    (prod_Icc_one_sub_pos hα0 hα1 k).le

private lemma summable_eulerWeight {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (r : ℕ) (c : ℝ) :
    Summable fun m : ℕ ↦ eulerWeight α |c| (r + m) := by
  have hq : ‖α‖ < 1 := by rwa [Real.norm_of_nonneg hα0.le]
  have hs := (summable_nat_add_iff r).mpr (QCalculus.summable_norm_euler_qPochhammerInf hq |c|)
  refine hs.congr fun m ↦ ?_
  rw [norm_div, norm_mul, norm_mul, norm_pow, norm_pow, norm_pow, norm_neg, norm_one, one_pow,
    one_mul, Real.norm_of_nonneg hα0.le, Real.norm_eq_abs, abs_abs,
    ← prod_Icc_one_sub_eq_qPochhammer, Real.norm_of_nonneg (prod_Icc_one_sub_pos hα0 hα1 _).le,
    add_comm m r]
  dsimp only [eulerWeight]; ring

private lemma summable_choose_mul_eulerWeight {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (r : ℕ)
    (c : ℝ) :
    Summable fun m : ℕ ↦ ((r + m).choose r : ℝ) * eulerWeight α |c| (r + m) := by
  refine (summable_eulerWeight hα0 hα1 r (2 * |c|)).of_nonneg_of_le
    (fun m ↦ mul_nonneg (Nat.cast_nonneg _) (eulerWeight_nonneg hα0 hα1 (abs_nonneg c) _))
    fun m ↦ ?_
  dsimp only [eulerWeight]
  rw [abs_of_nonneg (by positivity : 0 ≤ 2 * |c|), mul_pow, ← mul_div_assoc]
  refine div_le_div_of_nonneg_right ?_ (prod_Icc_one_sub_pos hα0 hα1 (r + m)).le
  have hch : (r + m).choose r ≤ ∑ j ∈ Finset.range (r + m + 1), (r + m).choose j :=
    Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_range.mpr (by omega))
  rw [Nat.sum_range_choose] at hch
  have hch_r : ((r + m).choose r : ℝ) ≤ (2 : ℝ) ^ (r + m) := by exact_mod_cast hch
  rw [mul_assoc ((2 : ℝ) ^ (r + m))]
  exact mul_le_mul_of_nonneg_right hch_r
    (mul_nonneg (pow_nonneg (abs_nonneg c) _) (pow_nonneg hα0.le _))

/-- If the exponential integrability set of the real pushforward `ν.map Nat.cast` is `Set.univ`,
then `pgf id ν` is real-analytic everywhere on `ℝ`. -/
theorem analyticOnNhd_pgf_of_integrableExpSet_eq_univ {ν : Measure ℕ}
    (hExp : integrableExpSet id (ν.map (Nat.cast : ℕ → ℝ)) = Set.univ) :
    AnalyticOnNhd ℝ (pgf id ν) Set.univ := by
  intro z _
  let t : ℝ := |z| + 1
  have ht_mem : t ∈ integrableExpSet id (ν.map (Nat.cast : ℕ → ℝ)) := by rw [hExp]; trivial
  have ht_int : Integrable (fun k : ℕ ↦ Real.exp (t * (k : ℝ))) ν := by
    simpa [integrableExpSet, Function.comp_def] using
      (integrable_map_measure (f := (Nat.cast : ℕ → ℝ)) (by fun_prop) (by fun_prop)).1 ht_mem
  have hz_ball : z ∈ Metric.eball (0 : ℝ) (ENNReal.ofReal (Real.exp t)) := by
    rw [Metric.mem_eball, edist_zero_right, Real.eNorm_eq_ofReal_abs,
      ENNReal.ofReal_lt_ofReal_iff (Real.exp_pos t)]
    linarith [Real.add_one_le_exp t]
  exact (hasFPowerSeriesOnBall_pgf_of_integrable_exp_mul_natCast ht_int).analyticAt_of_mem hz_ball

/-- Every polynomial moment of `ProbabilityTheory.binomial m ⟨p, hp⟩` is finite. -/
theorem integrable_pow_natCast_binomial (m r : ℕ) (p : unitInterval) :
    Integrable (fun k : ℕ ↦ (k : ℝ) ^ r) (ProbabilityTheory.binomial m p) :=
  integrable_binomial _

/-- Mean of `ProbabilityTheory.binomial m ⟨p, hp⟩`: `countMean (binomial m ⟨p, hp⟩) = m * p`. -/
theorem countMean_binomial (m : ℕ) {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1) :
    countMean (ProbabilityTheory.binomial m ⟨p, hp⟩) = (m : ℝ) * p := by
  rw [countMean_def]
  have h := integral_of_hasLaw_binomial (HasLaw.id (μ := Bin(ℝ, m, ⟨p, hp⟩)))
  rw [integral_map Measurable.of_discrete.aemeasurable continuous_id.aestronglyMeasurable] at h
  dsimp only [id_eq] at h; rw [h, mul_comm]

/-- Variance of `ProbabilityTheory.binomial m ⟨p, hp⟩`:
`countVariance (binomial m ⟨p, hp⟩) = m * p * (1 - p)`. -/
theorem countVariance_binomial (m : ℕ) {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1) :
    countVariance (ProbabilityTheory.binomial m ⟨p, hp⟩) = (m : ℝ) * p * (1 - p) := by
  rw [countVariance_def]
  have h := variance_id_map_cast_binomial m ⟨p, hp⟩
  rw [variance_id_map Measurable.of_discrete.aemeasurable] at h
  dsimp only at h; rw [h]; ring

/-- `ProbabilityTheory.binomial m ⟨p, hp⟩` is strictly underdispersed for `1 ≤ m` and
`p ∈ (0, 1)`. -/
theorem isUnderdispersed_binomial {m : ℕ} (hm : 1 ≤ m) {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    IsUnderdispersed (ProbabilityTheory.binomial m ⟨p, hp0.le, hp1.le⟩) := by
  have hp : p ∈ Set.Icc (0 : ℝ) 1 := ⟨hp0.le, hp1.le⟩
  rw [isUnderdispersed_iff, countVariance_binomial m hp, countMean_binomial m hp]
  have hsq : 0 < (m : ℝ) * p ^ 2 := mul_pos (Nat.cast_pos.mpr hm) (sq_pos_of_pos hp0)
  linarith

private lemma iteratedDeriv_log_one_add_mul {p : ℝ} (hp0 : 0 < p) (k : ℕ) :
    ∀ t : ℝ, -(p⁻¹) < t → iteratedDeriv (k + 1) (fun u : ℝ ↦ Real.log (1 + p * u)) t =
      (-1 : ℝ) ^ k * p ^ (k + 1) * (k.factorial : ℝ) / (1 + p * t) ^ (k + 1) := by
  induction k with
  | zero =>
    intro t ht
    have hpos : 0 < 1 + p * t := by
      have := mul_lt_mul_of_pos_left ht hp0; rw [mul_neg, mul_inv_cancel₀ hp0.ne'] at this; linarith
    have hd : HasDerivAt (fun u : ℝ ↦ Real.log (1 + p * u)) (p / (1 + p * t)) t :=
      (by simpa using ((hasDerivAt_id t).const_mul p).const_add 1 :
        HasDerivAt (fun u : ℝ ↦ 1 + p * u) p t).log hpos.ne'
    simpa [iteratedDeriv_one] using hd.deriv
  | succ k ih =>
    intro t ht
    have hev : iteratedDeriv (k + 1) (fun u : ℝ ↦ Real.log (1 + p * u)) =ᶠ[𝓝 t]
        fun u ↦ (-1 : ℝ) ^ k * p ^ (k + 1) * (k.factorial : ℝ) *
          ((1 + p * u) ^ (k + 1))⁻¹ := by
      filter_upwards [Ioi_mem_nhds ht] with u hu; rw [ih u hu, div_eq_mul_inv]
    have hpos : 0 < 1 + p * t := by
      have := mul_lt_mul_of_pos_left ht hp0; rw [mul_neg, mul_inv_cancel₀ hp0.ne'] at this; linarith
    have hpow : HasDerivAt (fun u : ℝ ↦ (1 + p * u) ^ (k + 1))
        ((k + 1 : ℕ) * (1 + p * t) ^ k * p) t :=
      (by simpa using ((hasDerivAt_id t).const_mul p).const_add 1 :
        HasDerivAt (fun u : ℝ ↦ 1 + p * u) p t).pow (k + 1)
    have hinv : HasDerivAt (fun u : ℝ ↦ (-1 : ℝ) ^ k * p ^ (k + 1) * (k.factorial : ℝ) *
          ((1 + p * u) ^ (k + 1))⁻¹)
        ((-1 : ℝ) ^ k * p ^ (k + 1) * (k.factorial : ℝ) *
          (-((k + 1 : ℕ) * (1 + p * t) ^ k * p) / ((1 + p * t) ^ (k + 1)) ^ 2)) t :=
      (HasDerivAt.inv hpow (pow_ne_zero (k + 1) hpos.ne')).const_mul _
    rw [iteratedDeriv_succ, hev.deriv_eq, hinv.deriv]
    have h1pt : 1 + p * t ≠ 0 := hpos.ne'
    rw [Nat.factorial_succ, pow_succ (-1 : ℝ) k, pow_succ p (k + 1), pow_succ (1 + p * t) (k + 1)]
    push_cast; field_simp; ring

/-- Factorial cumulants of the `Bernoulli(p)` law `binomial 1 ⟨p, hp⟩` for `p ∈ (0, 1)` and
`1 ≤ r`: `κ_{[r]} = (-1)^{r+1} (r - 1)! p^r`. -/
theorem factorialCumulant_binomial_one {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) {r : ℕ}
    (hr : 1 ≤ r) :
    factorialCumulant (ProbabilityTheory.binomial 1 ⟨p, hp0.le, hp1.le⟩) r =
      (-1 : ℝ) ^ (r + 1) * ((r - 1).factorial : ℝ) * p ^ r := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hr
  have hp : p ∈ Set.Icc (0 : ℝ) 1 := ⟨hp0.le, hp1.le⟩
  have h1_lt : (1 : ℝ) < p⁻¹ := (one_lt_inv₀ hp0).mpr hp1
  have h0_mem : (0 : ℝ) ∈ Set.Ioo (-(p⁻¹)) 1 := ⟨by linarith, zero_lt_one⟩
  have hpgf : ∀ t ∈ Set.Ioo (-(p⁻¹)) 1,
      pgf id (ProbabilityTheory.binomial 1 ⟨p, hp⟩) (1 + t) = 1 + p * t := fun t _ ↦ by
    rw [pgf_binomial]; dsimp only; ring
  have hev : (fun t : ℝ ↦ Real.log (pgf id (ProbabilityTheory.binomial 1 ⟨p, hp⟩) (1 + t))) =ᶠ[𝓝 0]
      fun t : ℝ ↦ Real.log (1 + p * t) := by
    filter_upwards [isOpen_Ioo.mem_nhds h0_mem] with t ht; rw [hpgf t ht]
  have hcd : ContDiffAt ℝ (k + 1) (fun t : ℝ ↦ Real.log (1 + p * t)) 0 :=
    ContDiffAt.log (by fun_prop) (by norm_num : (1 + p * (0 : ℝ)) ≠ 0)
  rw [factorialCumulant_def,
    (hev.filter_mono nhdsWithin_le_nhds).iteratedDerivWithin_eq (by rw [hpgf 0 h0_mem]),
    iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Iic 0) hcd Set.self_mem_Iic,
    iteratedDeriv_log_one_add_mul hp0 k 0 (by linarith)]
  simp only [mul_zero, add_zero, one_pow, div_one, Nat.add_sub_cancel]
  rw [show (-1 : ℝ) ^ (k + 1 + 1) = (-1 : ℝ) ^ k * (-1 : ℝ) ^ 2 by rw [← pow_add]]
  norm_num; ring

/-- Factorial cumulants of `binomial m ⟨p, hp⟩` for `p ∈ (0, 1)` and `1 ≤ r`:
`κ_{[r]} = (-1)^{r+1} m (r - 1)! p^r`. -/
theorem factorialCumulant_binomial (m : ℕ) {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) {r : ℕ}
    (hr : 1 ≤ r) :
    factorialCumulant (ProbabilityTheory.binomial m ⟨p, hp0.le, hp1.le⟩) r =
      (-1 : ℝ) ^ (r + 1) * (m : ℝ) * ((r - 1).factorial : ℝ) * p ^ r := by
  have hp : p ∈ Set.Icc (0 : ℝ) 1 := ⟨hp0.le, hp1.le⟩
  have hbin : ProbabilityTheory.binomial m ⟨p, hp⟩ =
      (ProbabilityTheory.binomial 1 ⟨p, hp⟩).convolutionPower m := by
    rw [binomial_one_eq_bernoulliMeasure, bernoulliMeasure_convolutionPower]
  rw [hbin, factorialCumulant_convolutionPower (integrable_pow_natCast_binomial 1 r ⟨p, hp⟩) m,
    factorialCumulant_binomial_one hp0 hp1 hr]
  ring

/-- For `α, p ∈ [0, 1]`, the $n$-step accumulated innovation law for `Bernoulli(p)` equals
Kemp's Poissonian Binomial$(n, α, p)$ distribution. -/
theorem kStepInnovationLaw_binomial_one {α p : ℝ} (hα : α ∈ Set.Icc (0 : ℝ) 1)
    (hp : p ∈ Set.Icc (0 : ℝ) 1) (n : ℕ) :
    kStepInnovationLaw α (ProbabilityTheory.binomial 1 ⟨p, hp⟩) n =
      kempPoissonianBinomialMeasure n α p := by
  have _ : IsProbabilityMeasure (kempPoissonianBinomialMeasure n α p) :=
    isProbabilityMeasure_kempPoissonianBinomialMeasure n hα hp
  refine measure_eq_of_pgf_eqOn fun z hz ↦ ?_
  rw [pgf_kStepInnovationLaw hα _ n (abs_le.mpr ⟨hz.1.le, hz.2.le⟩),
    pgf_kempPoissonianBinomialMeasure n hα hp z]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [pgf_binomial]; dsimp only; ring

/-- For `α, p ∈ [0, 1]`, the $k$-step accumulated innovation law for `Binomial(m, p)` equals the
$m$-fold convolution power of Kemp's Poissonian Binomial$(k, α, p)$ distribution. -/
theorem kStepInnovationLaw_binomial (m : ℕ) {α p : ℝ} (hα : α ∈ Set.Icc (0 : ℝ) 1)
    (hp : p ∈ Set.Icc (0 : ℝ) 1) (k : ℕ) :
    kStepInnovationLaw α (ProbabilityTheory.binomial m ⟨p, hp⟩) k =
      (kempPoissonianBinomialMeasure k α p).convolutionPower m := by
  have _ : IsProbabilityMeasure (kempPoissonianBinomialMeasure k α p) :=
    isProbabilityMeasure_kempPoissonianBinomialMeasure k hα hp
  have hz_eq : ∀ z ∈ Set.Ioo (-1 : ℝ) 1, |z| ≤ 1 := fun z hz ↦ abs_le.mpr ⟨hz.1.le, hz.2.le⟩
  refine measure_eq_of_pgf_eqOn fun z hz ↦ ?_
  rw [pgf_kStepInnovationLaw hα _ k (hz_eq z hz),
    Measure.pgf_convolutionPower_of_abs_le_one _ m (hz_eq z hz),
    pgf_kempPoissonianBinomialMeasure k hα hp z, ← Finset.prod_pow]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [pgf_binomial]; dsimp only; congr 1; ring

end HelpersAndInnovations

/-! ### Stationary Bernoulli($p$) INAR(1) model: Theorem 5 and properties (Section 4) -/

section BernoulliModel

/-- Minus logarithm of the stationary Bernoulli($p$) INAR(1) PGF (`\label{log_Bern}`):
`bernLogPGF α p z = ∑' n : ℕ, (p^(n+1) / ((n+1) * (1 - α^(n+1)))) * (1 - z)^(n+1)`. -/
noncomputable def bernLogPGF (α p z : ℝ) : ℝ :=
  ∑' n : ℕ, (p ^ (n + 1) / (((n + 1 : ℕ) : ℝ) * (1 - α ^ (n + 1)))) * (1 - z) ^ (n + 1)

theorem bernLogPGF_def (α p z : ℝ) :
    bernLogPGF α p z =
      ∑' n : ℕ, (p ^ (n + 1) / (((n + 1 : ℕ) : ℝ) * (1 - α ^ (n + 1)))) * (1 - z) ^ (n + 1) := by
  unfold bernLogPGF; rfl

@[simp, grind =]
theorem bernLogPGF_one (α p : ℝ) : bernLogPGF α p 1 = 0 := by simp [bernLogPGF_def]

/-- PCPD rate parameter (`\label{pcpd_2}`): `λ = ∑_{n=1}^\infty p^n / (n (1 - α^n))`. -/
noncomputable def bernPCPDLam (α p : ℝ) : ℝ :=
  ∑' n : ℕ, p ^ (n + 1) / (((n + 1 : ℕ) : ℝ) * (1 - α ^ (n + 1)))

theorem bernPCPDLam_def (α p : ℝ) :
    bernPCPDLam α p = ∑' n : ℕ, p ^ (n + 1) / (((n + 1 : ℕ) : ℝ) * (1 - α ^ (n + 1))) := by
  unfold bernPCPDLam; rfl

theorem bernPCPDLam_eq_bernLogPGF_zero (α p : ℝ) : bernPCPDLam α p = bernLogPGF α p 0 := by
  simp [bernPCPDLam_def, bernLogPGF_def]

/-- PCPD pseudo-jump weights (`\label{pcpd_2}`): `0` at `n = 0` and
`((-1)^{n+1} / λ) ∑_{j=n}^\infty \binom{j}{n} p^j / (j (1 - α^j))` for `n ≥ 1`. -/
noncomputable def bernPCPDWeight (α p : ℝ) (n : ℕ) : ℝ :=
  if n = 0 then 0 else
    ((-1 : ℝ) ^ (n + 1) / bernPCPDLam α p) *
      ∑' m : ℕ, ((n + m).choose n : ℝ) *
        (p ^ (n + m) / (((n + m : ℕ) : ℝ) * (1 - α ^ (n + m))))

theorem bernPCPDWeight_def (α p : ℝ) (n : ℕ) :
    bernPCPDWeight α p n =
      if n = 0 then 0 else
        ((-1 : ℝ) ^ (n + 1) / bernPCPDLam α p) *
          ∑' m : ℕ, ((n + m).choose n : ℝ) *
            (p ^ (n + m) / (((n + m : ℕ) : ℝ) * (1 - α ^ (n + m)))) := by
  unfold bernPCPDWeight; rfl

@[simp, grind =]
theorem bernPCPDWeight_zero (α p : ℝ) : bernPCPDWeight α p 0 = 0 := by simp [bernPCPDWeight_def]

@[simp, grind =]
theorem bernPCPDWeight_succ (α p : ℝ) (k : ℕ) :
    bernPCPDWeight α p (k + 1) =
      ((-1 : ℝ) ^ (k + 2) / bernPCPDLam α p) *
        ∑' m : ℕ, ((k + 1 + m).choose (k + 1) : ℝ) *
          (p ^ (k + 1 + m) / (((k + 1 + m : ℕ) : ℝ) * (1 - α ^ (k + 1 + m)))) := by
  rw [bernPCPDWeight_def]; simp

/-- Absolute summability of the series defining `bernLogPGF α p z` on the open disk
`|1 - z| < p⁻¹` for `α ∈ (0, 1)` and `0 < p`. -/
theorem summable_bernLogPGF_term {α p : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hp0 : 0 < p)
    {z : ℝ} (hz : |1 - z| < p⁻¹) :
    Summable fun n : ℕ ↦
      (p ^ (n + 1) / (((n + 1 : ℕ) : ℝ) * (1 - α ^ (n + 1)))) * (1 - z) ^ (n + 1) := by
  have hpz : p * |1 - z| < 1 := by
    have := mul_lt_mul_of_pos_left hz hp0; rwa [mul_inv_cancel₀ hp0.ne'] at this
  have hgeom : Summable fun n : ℕ ↦ (1 - α)⁻¹ * (p * |1 - z|) ^ (n + 1) :=
    ((summable_geometric_of_lt_one (mul_nonneg hp0.le (abs_nonneg _)) hpz).comp_injective
      Nat.succ_injective).mul_left _
  refine hgeom.of_norm_bounded fun n ↦ ?_
  have h1αn : 1 - α ≤ 1 - α ^ (n + 1) := by
    have hpow := pow_le_pow_of_le_one hα0.le hα1.le (by omega : 1 ≤ n + 1)
    rw [pow_one] at hpow; linarith
  have h1α_pos : 0 < 1 - α := sub_pos.mpr hα1
  have hden : 1 - α ≤ ((n + 1 : ℕ) : ℝ) * (1 - α ^ (n + 1)) := by
    calc 1 - α ≤ 1 - α ^ (n + 1) := h1αn
      _ = 1 * (1 - α ^ (n + 1)) := (one_mul _).symm
      _ ≤ ((n + 1 : ℕ) : ℝ) * (1 - α ^ (n + 1)) := by
          gcongr
          · exact sub_nonneg.mpr (pow_le_one₀ hα0.le hα1.le)
          · exact_mod_cast Nat.succ_pos n
  rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_div, abs_of_nonneg (pow_nonneg hp0.le _),
    abs_of_pos (mul_pos (Nat.cast_pos.mpr (Nat.succ_pos n))
      (sub_pos.mpr (pow_lt_one₀ hα0.le hα1 (Nat.succ_ne_zero n))))]
  calc p ^ (n + 1) / (((n + 1 : ℕ) : ℝ) * (1 - α ^ (n + 1))) * |1 - z| ^ (n + 1)
      ≤ p ^ (n + 1) / (1 - α) * |1 - z| ^ (n + 1) := by gcongr
    _ = (1 - α)⁻¹ * (p * |1 - z|) ^ (n + 1) := by rw [div_eq_mul_inv, mul_pow]; ring

/-- Positivity of `bernPCPDLam α p` for `α, p ∈ (0, 1)`. -/
theorem bernPCPDLam_pos {α p : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hp0 : 0 < p) (hp1 : p < 1) :
    0 < bernPCPDLam α p := by
  have hs : Summable fun n : ℕ ↦ p ^ (n + 1) / (((n + 1 : ℕ) : ℝ) * (1 - α ^ (n + 1))) := by
    simpa [bernLogPGF_def] using
      summable_bernLogPGF_term hα0 hα1 hp0 (z := 0) (by simpa using (one_lt_inv₀ hp0).mpr hp1)
  rw [bernPCPDLam_def]
  refine hs.tsum_pos (fun n ↦ ?_) 0 ?_
  · have h1α : 0 < 1 - α ^ (n + 1) := sub_pos.mpr (pow_lt_one₀ hα0.le hα1 (Nat.succ_ne_zero n))
    positivity
  · have h1α : 0 < 1 - α ^ 1 := by simpa using sub_pos.mpr hα1
    positivity

/-- **Theorem 5(1)** (`\label{pmf_Bern}` limit): the Poissonian Binomial$(n, α, p)$ PMF
converges pointwise to the stationary `Bernoulli(p)` INAR(1) PMF as `n → ∞`. -/
theorem tendsto_kempPoissonianBinomialMeasure_real_singleton {α p : ℝ} (hα0 : 0 < α)
    (hα1 : α < 1) (hp0 : 0 < p) (hp1 : p < 1) (r : ℕ) :
    Tendsto (fun n : ℕ ↦ (kempPoissonianBinomialMeasure n α p).real {r}) atTop
      (𝓝 ((backwardStationaryLaw α
        (ProbabilityTheory.binomial 1 ⟨p, hp0.le, hp1.le⟩)).real {r})) := by
  have ht := tendsto_kStepInnovationLaw_real_singleton hα0 hα1
    (ProbabilityTheory.binomial 1 ⟨p, hp0.le, hp1.le⟩) (integrable_binomial _) r
  exact ht.congr fun n ↦ by rw [kStepInnovationLaw_binomial_one ⟨hα0.le, hα1.le⟩ ⟨hp0.le, hp1.le⟩ n]

/-- **Theorem 5(1)** (`\label{pmf_Bern}` weak convergence): `kempPoissonianBinomialMeasure n α p`
converges weakly in `ProbabilityMeasure ℕ` to `backwardStationaryLaw α (binomial 1 ⟨p, hp⟩)`. -/
theorem tendsto_kempPoissonianBinomialMeasure_probabilityMeasure {α p : ℝ} (hα0 : 0 < α)
    (hα1 : α < 1) (hp0 : 0 < p) (hp1 : p < 1) :
    Tendsto
      (fun n : ℕ ↦ @Measure.toProbabilityMeasure ℕ _ (kempPoissonianBinomialMeasure n α p)
        (isProbabilityMeasure_kempPoissonianBinomialMeasure n ⟨hα0.le, hα1.le⟩ ⟨hp0.le, hp1.le⟩))
      atTop
      (𝓝 (@Measure.toProbabilityMeasure ℕ _
        (backwardStationaryLaw α (ProbabilityTheory.binomial 1 ⟨p, hp0.le, hp1.le⟩))
        (isProbabilityMeasure_backwardStationaryLaw hα0 hα1 _ (integrable_binomial _)))) := by
  rw [tendsto_iff_forall_tendsto_singleton_anyFilter]
  intro r
  simpa only [Measure.coe_toProbabilityMeasure] using
    tendsto_kempPoissonianBinomialMeasure_real_singleton hα0 hα1 hp0 hp1 r

/-- **Theorem 5(1)** (`\label{pmf_Bern}` series): exact alternating series for the stationary
`Bernoulli(p)` INAR(1) marginal probability mass at `r : ℕ`, proved via dominated convergence. -/
theorem hasSum_backwardStationaryLaw_binomial_one_real_singleton {α p : ℝ} (hα0 : 0 < α)
    (hα1 : α < 1) (hp0 : 0 < p) (hp1 : p < 1) (r : ℕ) :
    HasSum (fun m : ℕ ↦ (-1 : ℝ) ^ m * ((r + m).choose r : ℝ) *
        (p ^ (r + m) * α ^ ((r + m).choose 2) / ∏ l ∈ Finset.Icc 1 (r + m), (1 - α ^ l)))
      ((backwardStationaryLaw α
        (ProbabilityTheory.binomial 1 ⟨p, hp0.le, hp1.le⟩)).real {r}) := by
  have hα : α ∈ Set.Icc (0 : ℝ) 1 := ⟨hα0.le, hα1.le⟩
  have hp : p ∈ Set.Icc (0 : ℝ) 1 := ⟨hp0.le, hp1.le⟩
  let F : ℕ → ℕ → ℝ := fun n m ↦ if r + m ≤ n then (-1 : ℝ) ^ m * ((r + m).choose r : ℝ) *
    (∏ l ∈ Finset.range (r + m), (1 - α ^ (n - l))) * eulerWeight α p (r + m) else 0
  let g : ℕ → ℝ := fun m ↦ (-1 : ℝ) ^ m * ((r + m).choose r : ℝ) * eulerWeight α p (r + m)
  let bound : ℕ → ℝ := fun m ↦ ((r + m).choose r : ℝ) * eulerWeight α p (r + m)
  have hbound_sum : Summable bound := by
    simpa only [bound, abs_of_pos hp0] using summable_choose_mul_eulerWeight hα0 hα1 r p
  have hF_lim : ∀ m : ℕ, Tendsto (fun n : ℕ ↦ F n m) atTop (𝓝 (g m)) := fun m ↦ by
    have hprod_lim : Tendsto (fun n : ℕ ↦ ∏ l ∈ Finset.range (r + m), (1 - α ^ (n - l)))
        atTop (𝓝 1) := by
      have h1 : (1 : ℝ) = ∏ _l ∈ Finset.range (r + m), (1 : ℝ) := by simp
      rw [h1]
      refine tendsto_finsetProd (Finset.range (r + m)) fun l _ ↦ ?_
      have hpow := (tendsto_pow_atTop_nhds_zero_of_lt_one hα0.le hα1).comp
        (tendsto_atTop_atTop_of_monotone (fun a b h ↦ Nat.sub_le_sub_right h l)
          fun b ↦ ⟨b + l, by omega⟩)
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hpow
    have hlim : Tendsto (fun n : ℕ ↦ (-1 : ℝ) ^ m * ((r + m).choose r : ℝ) *
        (∏ l ∈ Finset.range (r + m), (1 - α ^ (n - l))) * eulerWeight α p (r + m))
        atTop (𝓝 (((-1 : ℝ) ^ m * ((r + m).choose r : ℝ) * 1) * eulerWeight α p (r + m))) :=
      (tendsto_const_nhds.mul hprod_lim).mul_const (eulerWeight α p (r + m))
    rw [mul_one] at hlim
    refine hlim.congr' ?_
    filter_upwards [eventually_ge_atTop (r + m)] with n hn
    simp [F, hn]
  have hF_bound : ∀ n m : ℕ, ‖F n m‖ ≤ bound m := fun n m ↦ by
    have hwnn : 0 ≤ eulerWeight α p (r + m) := eulerWeight_nonneg hα0 hα1 hp0.le _
    dsimp only [F, bound]
    split_ifs with hrm
    · rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow,
        one_mul, abs_of_nonneg (Nat.cast_nonneg _), abs_of_nonneg hwnn]
      have hprod_abs : |∏ l ∈ Finset.range (r + m), (1 - α ^ (n - l))| ≤ 1 := by
        rw [Finset.abs_prod]
        refine Finset.prod_le_one₀ (fun _ _ ↦ abs_nonneg _) fun l _ ↦ ?_
        have h1 : 0 ≤ α ^ (n - l) := pow_nonneg hα0.le _
        have h2 : α ^ (n - l) ≤ 1 := pow_le_one₀ hα0.le hα1.le
        rw [abs_of_nonneg (sub_nonneg.mpr h2)]; linarith
      calc ((r + m).choose r : ℝ) * |∏ l ∈ Finset.range (r + m), (1 - α ^ (n - l))| *
              eulerWeight α p (r + m)
          ≤ ((r + m).choose r : ℝ) * 1 * eulerWeight α p (r + m) := by gcongr
        _ = ((r + m).choose r : ℝ) * eulerWeight α p (r + m) := by ring
    · rw [norm_zero]; exact mul_nonneg (Nat.cast_nonneg _) hwnn
  have htsum_eq : ∀ᶠ n : ℕ in atTop,
      ∑' m : ℕ, F n m = (kempPoissonianBinomialMeasure n α p).real {r} := by
    filter_upwards [eventually_ge_atTop r] with n hrn
    rw [kempPoissonianBinomialMeasure_real_singleton n hα hp hα1 r,
      tsum_eq_sum (s := Finset.range (n + 1 - r))]
    · have hIcc : Finset.Icc r n =
          (Finset.range (n + 1 - r)).map ⟨(r + ·), add_right_injective r⟩ := by
        ext k; simp only [Finset.mem_Icc, Finset.mem_map, Finset.mem_range,
          Function.Embedding.coeFn_mk]
        exact ⟨fun ⟨h1, h2⟩ ↦ ⟨k - r, by omega, by omega⟩, fun ⟨m, hm, hkm⟩ ↦ by omega⟩
      rw [hIcc, Finset.sum_map]
      refine Finset.sum_congr rfl fun m hm ↦ ?_
      have hm_lt : m < n + 1 - r := Finset.mem_range.mp hm
      have hrm : r + m ≤ n := by omega
      simp only [Function.Embedding.coeFn_mk, F, hrm, ↓reduceIte, Nat.add_sub_cancel_left]
      have hq_prod : TauCeti.qPochhammer α α (r + m) =
          ∏ l ∈ Finset.range (r + m), (1 - α ^ (l + 1)) := by
        rw [TauCeti.qPochhammer_def]
        exact Finset.prod_congr rfl fun l _ ↦ by rw [← pow_succ']
      rw [Finset.prod_div_distrib, ← hq_prod, ← prod_Icc_one_sub_eq_qPochhammer]
      dsimp only [eulerWeight]; ring
    · intro m hm; rw [Finset.mem_range, not_lt] at hm; simp [F, show ¬ (r + m ≤ n) by omega]
  have heq := tendsto_nhds_unique
    (tendsto_kempPoissonianBinomialMeasure_real_singleton hα0 hα1 hp0 hp1 r)
    ((tendsto_tsum_of_dominated_convergence hbound_sum hF_lim
      (Eventually.of_forall hF_bound)).congr' htsum_eq)
  have hg_sum : Summable g := hbound_sum.of_norm_bounded fun m ↦ by
    dsimp only [g, bound]
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
      abs_of_nonneg (Nat.cast_nonneg _), abs_of_nonneg (eulerWeight_nonneg hα0 hα1 hp0.le _)]
  rw [heq]; exact hg_sum.hasSum

private lemma sum_neg_one_pow_choose_range {r n : ℕ} (hr : 1 ≤ r) :
    (∑ j ∈ Finset.range (n + 1), (-1 : ℝ) ^ (n - j) * ((r + n).choose (r + j) : ℝ)) =
      (-1 : ℝ) ^ n * ((r + n - 1).choose (r - 1) : ℝ) := by
  cases n with
  | zero => simp
  | succ n =>
    have hpas : ∀ j ∈ Finset.range (n + 2),
        (-1 : ℝ) ^ (n + 1 - j) * ((r + (n + 1)).choose (r + j) : ℝ) =
          (-1 : ℝ) ^ (n + 1 - j) * ((r + n).choose (r + j - 1) : ℝ) +
          (-1 : ℝ) ^ (n + 1 - j) * ((r + n).choose (r + j) : ℝ) := fun j _ ↦ by
      obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le' (by omega : 1 ≤ r + j)
      rw [show r + (n + 1) = (r + n) + 1 by omega, hk, Nat.choose_succ_succ',
        show k + 1 - 1 = k by omega]
      push_cast; ring
    rw [Finset.sum_congr rfl hpas, Finset.sum_add_distrib]
    have hs1 : (∑ j ∈ Finset.range (n + 2),
          (-1 : ℝ) ^ (n + 1 - j) * ((r + n).choose (r + j - 1) : ℝ)) =
        (-1 : ℝ) ^ (n + 1) * ((r + n).choose (r - 1) : ℝ) +
          ∑ j ∈ Finset.range (n + 1), (-1 : ℝ) ^ (n - j) * ((r + n).choose (r + j) : ℝ) := by
      rw [Finset.sum_range_succ' _ (n + 1)]; simp only [Nat.sub_zero, Nat.add_zero]; rw [add_comm]
      congr 1; refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Nat.succ_sub_succ_eq_sub, show r + (j + 1) - 1 = r + j by omega]
    have hs2 : (∑ j ∈ Finset.range (n + 2),
          (-1 : ℝ) ^ (n + 1 - j) * ((r + n).choose (r + j) : ℝ)) =
        - ∑ j ∈ Finset.range (n + 1), (-1 : ℝ) ^ (n - j) * ((r + n).choose (r + j) : ℝ) := by
      rw [Finset.sum_range_succ _ (n + 1),
        Nat.choose_eq_zero_of_lt (by omega : r + n < r + (n + 1)), Nat.cast_zero, mul_zero,
        add_zero, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hjn : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      rw [show n + 1 - j = (n - j) + 1 by omega, pow_succ]; ring
    rw [hs1, hs2, show r + (n + 1) - 1 = r + n by omega, pow_succ]; ring

/-- **Theorem 5(2)** (`\label{tail_Bern}`): tail probabilities `tailProb ν_Bern (r - 1) = P(X ≥ r)`
for `1 ≤ r`. -/
theorem hasSum_tailProb_backwardStationaryLaw_binomial_one {α p : ℝ} (hα0 : 0 < α)
    (hα1 : α < 1) (hp0 : 0 < p) (hp1 : p < 1) {r : ℕ} (hr : 1 ≤ r) :
    HasSum (fun m : ℕ ↦ (-1 : ℝ) ^ m * ((r + m - 1).choose (r - 1) : ℝ) *
        (p ^ (r + m) * α ^ ((r + m).choose 2) / ∏ l ∈ Finset.Icc 1 (r + m), (1 - α ^ l)))
      (tailProb (backwardStationaryLaw α
        (ProbabilityTheory.binomial 1 ⟨p, hp0.le, hp1.le⟩)) (r - 1)) := by
  let ν := backwardStationaryLaw α (ProbabilityTheory.binomial 1 ⟨p, hp0.le, hp1.le⟩)
  have _ : IsProbabilityMeasure ν :=
    isProbabilityMeasure_backwardStationaryLaw hα0 hα1 _ (integrable_binomial _)
  let F : ℕ × ℕ → ℝ := fun jm ↦
    (-1 : ℝ) ^ jm.2 * ((r + jm.1 + jm.2).choose (r + jm.1) : ℝ) * eulerWeight α p (r + jm.1 + jm.2)
  let G : (n : ℕ) × Fin (n + 1) → ℝ := fun s ↦ F (s.2.1, s.1 - s.2.1)
  have hG_sum : Summable (fun s : (n : ℕ) × Fin (n + 1) ↦ ‖G s‖) := by
    refine (summable_sigma_of_nonneg (fun _ ↦ norm_nonneg _)).mpr
      ⟨fun _ ↦ (hasSum_fintype _).summable, ?_⟩
    have hdom : Summable fun n : ℕ ↦ (2 : ℝ) ^ (r + n) * eulerWeight α p (r + n) := by
      refine (summable_eulerWeight hα0 hα1 r (2 * p)).congr fun n ↦ ?_
      dsimp only [eulerWeight]
      rw [abs_of_nonneg (by linarith : 0 ≤ 2 * p), mul_pow]; ring
    refine hdom.of_nonneg_of_le (fun _ ↦ tsum_nonneg fun _ ↦ norm_nonneg _) fun n ↦ ?_
    rw [tsum_fintype]
    have hrow : ∑ j : Fin (n + 1), ‖G ⟨n, j⟩‖ =
        ∑ j : Fin (n + 1), ((r + n).choose (r + j.1) : ℝ) * eulerWeight α p (r + n) := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hjn : j.1 ≤ n := Nat.lt_succ_iff.mp j.2
      dsimp only [G, F]
      rw [show r + j.1 + (n - j.1) = r + n by omega, Real.norm_eq_abs, abs_mul, abs_mul,
        abs_pow, abs_neg, abs_one, one_pow, one_mul, abs_of_nonneg (Nat.cast_nonneg _),
        abs_of_nonneg (eulerWeight_nonneg hα0 hα1 hp0.le _)]
    rw [hrow, Fin.sum_univ_eq_sum_range
      (fun j ↦ ((r + n).choose (r + j) : ℝ) * eulerWeight α p (r + n)), ← Finset.sum_mul]
    refine mul_le_mul_of_nonneg_right ?_ (eulerWeight_nonneg hα0 hα1 hp0.le _)
    have hsub : (Finset.range (n + 1)).image (r + ·) ⊆ Finset.range (r + n + 1) := by
      intro k hk; obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hk
      exact Finset.mem_range.mpr (by rw [Finset.mem_range] at hj; omega)
    have hle : ∑ j ∈ Finset.range (n + 1), (r + n).choose (r + j) ≤
        ∑ k ∈ Finset.range (r + n + 1), (r + n).choose k := by
      calc ∑ j ∈ Finset.range (n + 1), (r + n).choose (r + j)
          = ∑ k ∈ (Finset.range (n + 1)).image (r + ·), (r + n).choose k :=
            (Finset.sum_image fun _ _ _ _ h ↦ add_left_cancel h).symm
        _ ≤ ∑ k ∈ Finset.range (r + n + 1), (r + n).choose k := Finset.sum_le_sum_of_subset hsub
    rw [Nat.sum_range_choose] at hle; exact_mod_cast hle
  have hF_sum : Summable F :=
    ((sigmaFinEquivProd.symm.summable_iff).mpr hG_sum.of_norm).congr fun ⟨j, m⟩ ↦ by
      simp [G, sigmaFinEquivProd]
  have htail_eq : tailProb ν (r - 1) = ∑' j : ℕ, ∑' m : ℕ, F (j, m) := by
    rw [tailProb_eq_tsum ν (r - 1)]
    refine tsum_congr fun j ↦ ?_
    rw [show r - 1 + 1 + j = r + j by omega]
    exact (hasSum_backwardStationaryLaw_binomial_one_real_singleton hα0 hα1 hp0 hp1
      (r + j)).tsum_eq.symm
  have hFG : (∑' q : ℕ × ℕ, F q) = ∑' s : (n : ℕ) × Fin (n + 1), G s := by
    calc (∑' q : ℕ × ℕ, F q)
        = ∑' km : ℕ × ℕ, G (sigmaFinEquivProd.symm km) :=
          tsum_congr fun ⟨j, m⟩ ↦ by simp [G, sigmaFinEquivProd]
      _ = ∑' s : (n : ℕ) × Fin (n + 1), G s := sigmaFinEquivProd.symm.tsum_eq G
  have hcomm : (∑' j : ℕ, ∑' m : ℕ, F (j, m)) = ∑' n : ℕ, ∑ j : Fin (n + 1), G ⟨n, j⟩ := by
    rw [← hF_sum.tsum_prod' (fun j ↦ hF_sum.comp_injective fun _ _ h ↦ (Prod.ext_iff.mp h).2), hFG,
      hG_sum.of_norm.tsum_sigma' (fun _ ↦ (hasSum_fintype _).summable)]
    exact tsum_congr fun n ↦ tsum_fintype _
  have hterm_eq : ∀ n : ℕ, (∑ j : Fin (n + 1), G ⟨n, j⟩) =
      (-1 : ℝ) ^ n * ((r + n - 1).choose (r - 1) : ℝ) * eulerWeight α p (r + n) := fun n ↦ by
    have hcongr : (∑ j : Fin (n + 1), G ⟨n, j⟩) =
        ∑ j : Fin (n + 1), (-1 : ℝ) ^ (n - j.1) * ((r + n).choose (r + j.1) : ℝ) *
          eulerWeight α p (r + n) := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hjn : j.1 ≤ n := Nat.lt_succ_iff.mp j.2
      dsimp only [G, F]; rw [show r + j.1 + (n - j.1) = r + n by omega]
    rw [hcongr, Fin.sum_univ_eq_sum_range (fun j ↦ (-1 : ℝ) ^ (n - j) *
      ((r + n).choose (r + j) : ℝ) * eulerWeight α p (r + n)), ← Finset.sum_mul,
      sum_neg_one_pow_choose_range hr]
  rw [htail_eq, hcomm]
  simp_rw [hterm_eq]
  exact (hG_sum.of_norm.sigma.congr fun n ↦ (tsum_fintype _).trans (hterm_eq n)).hasSum

private lemma qPochhammerInf_eq_euler_tsum {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (p z : ℝ) :
    TauCeti.qPochhammerInf (p * (1 - z)) α =
      1 + ∑' m : ℕ, p ^ (m + 1) * (z - 1) ^ (m + 1) * α ^ ((m + 1).choose 2) /
        ∏ l ∈ Finset.Icc 1 (m + 1), (1 - α ^ l) := by
  have hq : ‖α‖ < 1 := by rwa [Real.norm_of_nonneg hα0.le]
  have hs := QCalculus.hasSum_euler_qPochhammerInf hq (p * (1 - z))
  have h0 : (-1 : ℝ) ^ 0 * α ^ ((0 : ℕ).choose 2) * (p * (1 - z)) ^ 0 /
      TauCeti.qPochhammer α α 0 = 1 := by simp
  rw [← hs.tsum_eq, hs.summable.tsum_eq_zero_add, h0]
  congr 1
  refine tsum_congr fun m ↦ ?_
  rw [← prod_Icc_one_sub_eq_qPochhammer]
  have hpow : (-1 : ℝ) ^ (m + 1) * (p * (1 - z)) ^ (m + 1) = p ^ (m + 1) * (z - 1) ^ (m + 1) := by
    rw [mul_pow, mul_left_comm, ← mul_pow]; congr 2; ring
  calc (-1 : ℝ) ^ (m + 1) * α ^ ((m + 1).choose 2) * (p * (1 - z)) ^ (m + 1) /
        ∏ l ∈ Finset.Icc 1 (m + 1), (1 - α ^ l)
      = ((-1 : ℝ) ^ (m + 1) * (p * (1 - z)) ^ (m + 1)) * α ^ ((m + 1).choose 2) /
          ∏ l ∈ Finset.Icc 1 (m + 1), (1 - α ^ l) := by ring
    _ = p ^ (m + 1) * (z - 1) ^ (m + 1) * α ^ ((m + 1).choose 2) /
          ∏ l ∈ Finset.Icc 1 (m + 1), (1 - α ^ l) := by rw [hpow]

/-- For every `z ∈ [-1, 1]`, the stationary `Bernoulli(p)` INAR(1) PGF equals `(p (1 - z); α)_∞`. -/
theorem pgf_backwardStationaryLaw_binomial_one_eq_qPochhammerInf_of_mem_Icc {α p : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hp0 : 0 < p) (hp1 : p < 1) {z : ℝ}
    (hz : z ∈ Set.Icc (-1 : ℝ) 1) :
    pgf id (backwardStationaryLaw α (ProbabilityTheory.binomial 1 ⟨p, hp0.le, hp1.le⟩)) z =
      TauCeti.qPochhammerInf (p * (1 - z)) α := by
  obtain ⟨_, _, hprod, _⟩ := theorem_1_backwardStationaryLaw hα0 hα1
    (ProbabilityTheory.binomial 1 ⟨p, hp0.le, hp1.le⟩) (integrable_binomial _)
  have hq : ‖α‖ < 1 := by rwa [Real.norm_of_nonneg hα0.le]
  have h1 : HasProd (fun i : ℕ ↦ 1 - p * α ^ i * (1 - z))
      (pgf id (backwardStationaryLaw α (ProbabilityTheory.binomial 1 ⟨p, hp0.le, hp1.le⟩)) z) :=
    (hprod z hz).congr_fun fun i ↦ by rw [pgf_binomial]; dsimp only; simp only [pow_one]; ring
  have h2 : HasProd (fun i : ℕ ↦ 1 - p * α ^ i * (1 - z))
      (TauCeti.qPochhammerInf (p * (1 - z)) α) := by
    have hp2 := hasProd_one_add_mul_pow (-p * (1 - z)) hq 1
    rw [show -(-p * (1 - z)) * 1 = p * (1 - z) by ring] at hp2
    exact hp2.congr_fun fun i ↦ by simp only [mul_one]; ring
  exact h1.unique h2

/-- Global exponential integrability of the real cast of
`backwardStationaryLaw α (binomial 1 ⟨p, hp⟩)`:
`integrableExpSet id (ν_Bern.map Nat.cast) = Set.univ`. -/
@[grind =]
theorem integrableExpSet_id_map_cast_backwardStationaryLaw_binomial_one {α p : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hp0 : 0 < p) (hp1 : p < 1) :
    integrableExpSet id ((backwardStationaryLaw α
      (ProbabilityTheory.binomial 1 ⟨p, hp0.le, hp1.le⟩)).map (Nat.cast : ℕ → ℝ)) = Set.univ := by
  let ν := backwardStationaryLaw α (ProbabilityTheory.binomial 1 ⟨p, hp0.le, hp1.le⟩)
  ext t
  simp only [integrableExpSet, Set.mem_ofPred_eq, Set.mem_univ, iff_true, id_eq]
  rw [(MeasurableEmbedding.natCast (α := ℝ)).integrable_map_iff]
  refine ⟨by fun_prop, ?_⟩
  have hbd : ∀ k : ℕ, ν.real {k} ≤ ∑' m : ℕ, ((k + m).choose k : ℝ) * eulerWeight α p (k + m) := by
    intro k
    have hsum := hasSum_backwardStationaryLaw_binomial_one_real_singleton hα0 hα1 hp0 hp1 k
    have hdom := summable_choose_mul_eulerWeight hα0 hα1 k p
    rw [← hsum.tsum_eq]
    refine hsum.summable.tsum_le_tsum (fun m ↦ ?_)
      (hdom.congr fun m ↦ by simp only [eulerWeight, abs_of_pos hp0])
    have hnn : 0 ≤ ((k + m).choose k : ℝ) * eulerWeight α p (k + m) :=
      mul_nonneg (Nat.cast_nonneg _) (eulerWeight_nonneg hα0 hα1 hp0.le _)
    have hm1 : (-1 : ℝ) ^ m ≤ 1 := by rcases neg_one_pow_eq_or ℝ m with h | h <;> linarith
    calc (-1 : ℝ) ^ m * ((k + m).choose k : ℝ) *
          (p ^ (k + m) * α ^ ((k + m).choose 2) / ∏ l ∈ Finset.Icc 1 (k + m), (1 - α ^ l))
        = (-1 : ℝ) ^ m * (((k + m).choose k : ℝ) * eulerWeight α p (k + m)) := by
          dsimp only [eulerWeight]; ring
      _ ≤ 1 * (((k + m).choose k : ℝ) * eulerWeight α p (k + m)) :=
          mul_le_mul_of_nonneg_right hm1 hnn
      _ = ((k + m).choose k : ℝ) * eulerWeight α p (k + m) := one_mul _
  let R : ℝ := Real.exp t
  have hR : 0 ≤ R := (Real.exp_pos t).le
  let G : (n : ℕ) × Fin (n + 1) → ℝ := fun s ↦
    (s.1.choose s.2.1 : ℝ) * R ^ s.2.1 * eulerWeight α p s.1
  have hG_sum : Summable G := by
    refine (summable_sigma_of_nonneg (fun s ↦ mul_nonneg
      (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hR _))
      (eulerWeight_nonneg hα0 hα1 hp0.le _))).mpr ⟨fun _ ↦ (hasSum_fintype _).summable, ?_⟩
    have hsum_row : ∀ n : ℕ, (∑' j : Fin (n + 1), G ⟨n, j⟩) = (R + 1) ^ n * eulerWeight α p n := by
      intro n
      rw [tsum_fintype, Fin.sum_univ_eq_sum_range (fun j ↦ (n.choose j : ℝ) * R ^ j *
        eulerWeight α p n), ← Finset.sum_mul, add_pow R 1 n]
      congr 1; refine Finset.sum_congr rfl fun j _ ↦ by simp; ring
    refine (summable_eulerWeight hα0 hα1 0 (p * (R + 1))).congr fun n ↦ ?_
    have h_lhs : eulerWeight α |p * (R + 1)| (0 + n) = (R + 1) ^ n * eulerWeight α p n := by
      dsimp only [eulerWeight]
      rw [zero_add, abs_of_nonneg (mul_nonneg hp0.le (by linarith)), mul_pow]
      ring
    exact h_lhs.trans (by simpa [G] using (hsum_row n).symm)
  have hF_sum : Summable (fun km : ℕ × ℕ ↦
      ((km.1 + km.2).choose km.1 : ℝ) * R ^ km.1 * eulerWeight α p (km.1 + km.2)) :=
    ((sigmaFinEquivProd.symm.summable_iff).mpr hG_sum).congr fun ⟨j, m⟩ ↦ by
      simp [G, sigmaFinEquivProd]
  have hsum_k : Summable (fun k : ℕ ↦ ν.real {k} * Real.exp (t * (k : ℝ))) := by
    refine hF_sum.prod.of_nonneg_of_le
      (fun k ↦ mul_nonneg measureReal_nonneg (Real.exp_pos _).le) fun k ↦ ?_
    simp only [mul_comm t (k : ℝ), Real.exp_nat_mul]
    calc ν.real {k} * R ^ k
        ≤ (∑' m : ℕ, ((k + m).choose k : ℝ) * eulerWeight α p (k + m)) * R ^ k := by
          gcongr; exact hbd k
      _ = ∑' m : ℕ, ((k + m).choose k : ℝ) * R ^ k * eulerWeight α p (k + m) := by
          rw [mul_comm, ← tsum_mul_left]; exact tsum_congr fun m ↦ by ring
  rw [hasFiniteIntegral_iff_eNorm, lintegral_countable']
  have _ : IsProbabilityMeasure ν :=
    isProbabilityMeasure_backwardStationaryLaw hα0 hα1 _ (integrable_binomial _)
  have htsum_eq : (∑' k : ℕ, ‖((fun ω : ℝ ↦ Real.exp (t * ω)) ∘ Nat.cast) k‖ₑ * ν {k}) =
      ENNReal.ofReal (∑' k : ℕ, ν.real {k} * Real.exp (t * (k : ℝ))) := by
    rw [ENNReal.ofReal_tsum_of_nonneg (fun k ↦ mul_nonneg measureReal_nonneg (Real.exp_pos _).le)
      hsum_k]
    refine tsum_congr fun k ↦ ?_
    simp only [Function.comp_apply]
    rw [Real.eNorm_eq_ofReal_abs, abs_of_pos (Real.exp_pos _), ← ofReal_measureReal,
      ← ENNReal.ofReal_mul (Real.exp_pos _).le, mul_comm]
  exact lt_of_eq_of_lt htsum_eq ENNReal.ofReal_lt_top

private lemma hasFPowerSeriesOnBall_qPochhammerInf_neg_mul {α p : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hp0 : 0 < p) :
    HasFPowerSeriesOnBall (fun t : ℝ ↦ TauCeti.qPochhammerInf (-p * t) α)
      (FormalMultilinearSeries.ofScalars ℝ (eulerWeight α p)) 0 ⊤ := by
  have hq : ‖α‖ < 1 := by rwa [Real.norm_of_nonneg hα0.le]
  have hrad : (FormalMultilinearSeries.ofScalars ℝ (eulerWeight α p)).radius = ⊤ := by
    refine FormalMultilinearSeries.radius_eq_top_of_summable_norm _ fun r ↦ ?_
    refine (summable_eulerWeight hα0 hα1 0 (p * (r : ℝ))).congr fun m ↦ ?_
    simp only [FormalMultilinearSeries.ofScalars_norm, Real.norm_eq_abs, zero_add, eulerWeight,
      abs_of_nonneg (div_nonneg (mul_nonneg (pow_nonneg hp0.le _) (pow_nonneg hα0.le _))
        (prod_Icc_one_sub_pos hα0 hα1 _).le),
      abs_of_nonneg (mul_nonneg hp0.le r.coe_nonneg), mul_pow]
    ring
  have hs := (FormalMultilinearSeries.ofScalars ℝ (eulerWeight α p)).hasFPowerSeriesOnBall
    (by rw [hrad]; exact ENNReal.zero_lt_top)
  rw [hrad] at hs
  refine hs.congr fun t _ ↦ ?_
  have h_euler : HasSum (fun m : ℕ ↦ eulerWeight α p m * t ^ m)
      (TauCeti.qPochhammerInf (-p * t) α) := by
    refine (QCalculus.hasSum_euler_qPochhammerInf hq (-p * t)).congr_fun fun m ↦ ?_
    rw [← prod_Icc_one_sub_eq_qPochhammer]
    have hsign : (-1 : ℝ) ^ m * (-p * t) ^ m = (p * t) ^ m := by
      rw [← mul_pow]; congr 1; ring
    dsimp only [eulerWeight]
    symm
    calc (-1 : ℝ) ^ m * α ^ (m.choose 2) * (-p * t) ^ m / ∏ l ∈ Finset.Icc 1 m, (1 - α ^ l)
        = ((-1 : ℝ) ^ m * (-p * t) ^ m) * α ^ (m.choose 2) /
            ∏ l ∈ Finset.Icc 1 m, (1 - α ^ l) := by ring
      _ = (p * t) ^ m * α ^ (m.choose 2) / ∏ l ∈ Finset.Icc 1 m, (1 - α ^ l) := by rw [hsign]
      _ = p ^ m * α ^ (m.choose 2) / (∏ l ∈ Finset.Icc 1 m, (1 - α ^ l)) * t ^ m := by
            rw [mul_pow]; ring
  have h_series := (FormalMultilinearSeries.ofScalars ℝ (eulerWeight α p)).hasSum (x := t)
    (Metric.mem_eball.mpr (by rw [hrad]; exact edist_lt_top _ _))
  exact h_series.unique (h_euler.congr_fun fun m ↦ by
    rw [FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul])

/-- Global $q$-Pochhammer identity for the stationary `Bernoulli(p)` INAR(1) PGF, valid for all
`z : ℝ`: `pgf id ν_Bern z = (p (1 - z); α)_∞` (`\label{Bern3}`). -/
theorem pgf_backwardStationaryLaw_binomial_one_eq_qPochhammerInf {α p : ℝ} (hα0 : 0 < α)
    (hα1 : α < 1) (hp0 : 0 < p) (hp1 : p < 1) (z : ℝ) :
    pgf id (backwardStationaryLaw α (ProbabilityTheory.binomial 1 ⟨p, hp0.le, hp1.le⟩)) z =
      TauCeti.qPochhammerInf (p * (1 - z)) α := by
  let ν := backwardStationaryLaw α (ProbabilityTheory.binomial 1 ⟨p, hp0.le, hp1.le⟩)
  have h_an_pgf : AnalyticOnNhd ℝ (pgf id ν) Set.univ :=
    analyticOnNhd_pgf_of_integrableExpSet_eq_univ
      (integrableExpSet_id_map_cast_backwardStationaryLaw_binomial_one hα0 hα1 hp0 hp1)
  have h_an_q : AnalyticOnNhd ℝ (fun w : ℝ ↦ TauCeti.qPochhammerInf (p * (1 - w)) α) Set.univ := by
    have h1 := (hasFPowerSeriesOnBall_qPochhammerInf_neg_mul hα0 hα1 hp0).analyticOnNhd
    rw [Metric.eball_top] at h1
    intro w _
    have hc : AnalyticAt ℝ (fun u : ℝ ↦ TauCeti.qPochhammerInf (-p * (u - 1)) α) w :=
      AnalyticAt.comp (g := fun t ↦ TauCeti.qPochhammerInf (-p * t) α) (f := fun u : ℝ ↦ u - 1)
        (h1 (w - 1) (Set.mem_univ _)) (analyticAt_id.sub analyticAt_const)
    exact hc.congr (Eventually.of_forall fun u ↦ by
      dsimp only; rw [show -p * (u - 1) = p * (1 - u) by ring])
  have hev : pgf id ν =ᶠ[𝓝 (0 : ℝ)] fun w : ℝ ↦ TauCeti.qPochhammerInf (p * (1 - w)) α := by
    filter_upwards [isOpen_Ioo.mem_nhds (⟨by norm_num, by norm_num⟩ : (0 : ℝ) ∈ Set.Ioo (-1) 1)]
      with w hw
    exact pgf_backwardStationaryLaw_binomial_one_eq_qPochhammerInf_of_mem_Icc hα0 hα1 hp0 hp1
      ⟨hw.1.le, hw.2.le⟩
  exact congrFun (h_an_pgf.eq_of_eventuallyEq h_an_q hev) z

/-- **Theorem 5(3)** (`\label{Bern1}`): series expansion of the stationary `Bernoulli(p)` INAR(1)
PGF around `z = 1`, valid for all `z : ℝ`. -/
theorem pgf_backwardStationaryLaw_binomial_one_eq_one_add_tsum {α p : ℝ} (hα0 : 0 < α)
    (hα1 : α < 1) (hp0 : 0 < p) (hp1 : p < 1) (z : ℝ) :
    pgf id (backwardStationaryLaw α (ProbabilityTheory.binomial 1 ⟨p, hp0.le, hp1.le⟩)) z =
      1 + ∑' m : ℕ, p ^ (m + 1) * (z - 1) ^ (m + 1) * α ^ ((m + 1).choose 2) /
        ∏ l ∈ Finset.Icc 1 (m + 1), (1 - α ^ l) := by
  rw [pgf_backwardStationaryLaw_binomial_one_eq_qPochhammerInf hα0 hα1 hp0 hp1 z,
    qPochhammerInf_eq_euler_tsum hα0 hα1 p z]

/-- **Theorem 5(3)** (`\label{Bern1}` `HasSum` form): convergent series for
`pgf id ν_Bern z - 1`. -/
theorem hasSum_pgf_backwardStationaryLaw_binomial_one_sub_one {α p : ℝ} (hα0 : 0 < α)
    (hα1 : α < 1) (hp0 : 0 < p) (hp1 : p < 1) (z : ℝ) :
    HasSum (fun m : ℕ ↦ p ^ (m + 1) * (z - 1) ^ (m + 1) * α ^ ((m + 1).choose 2) /
        ∏ l ∈ Finset.Icc 1 (m + 1), (1 - α ^ l))
      (pgf id (backwardStationaryLaw α
        (ProbabilityTheory.binomial 1 ⟨p, hp0.le, hp1.le⟩)) z - 1) := by
  have hs := (hasFPowerSeriesOnBall_qPochhammerInf_neg_mul hα0 hα1 hp0).hasSum
    (y := z - 1) (Metric.mem_eball.mpr (edist_lt_top _ _))
  have hsum_all : HasSum (fun m : ℕ ↦ eulerWeight α p m * (z - 1) ^ m)
      (pgf id (backwardStationaryLaw α
        (ProbabilityTheory.binomial 1 ⟨p, hp0.le, hp1.le⟩)) z) := by
    rw [pgf_backwardStationaryLaw_binomial_one_eq_qPochhammerInf hα0 hα1 hp0 hp1 z,
      show p * (1 - z) = -p * (0 + (z - 1)) by ring]
    exact hs.congr_fun fun m ↦ by
      rw [FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul, mul_comm]
  have hshift := (hasSum_nat_add_iff' 1).mpr hsum_all
  have he0 : eulerWeight α p 0 * (z - 1) ^ 0 = 1 := by norm_num [eulerWeight]
  rw [Finset.sum_range_one, he0] at hshift
  refine hshift.congr_fun fun m ↦ ?_
  dsimp only [eulerWeight]; rw [add_comm m 1]; ring

/-- **Theorem 5(3)** (`\label{Bern2}` via `bernLogPGF`): `pgf id ν_Bern z = exp (-bernLogPGF α p z)`
for all `z` in the open disk `|1 - z| < p⁻¹` (which contains `[0, 1]`). -/
theorem pgf_backwardStationaryLaw_binomial_one_eq_exp_neg_bernLogPGF {α p : ℝ} (hα0 : 0 < α)
    (hα1 : α < 1) (hp0 : 0 < p) (hp1 : p < 1) {z : ℝ} (hz : |1 - z| < p⁻¹) :
    pgf id (backwardStationaryLaw α (ProbabilityTheory.binomial 1 ⟨p, hp0.le, hp1.le⟩)) z =
      Real.exp (-bernLogPGF α p z) := by
  have hpz : p * |1 - z| < 1 := by
    have := mul_lt_mul_of_pos_left hz hp0; rwa [mul_inv_cancel₀ hp0.ne'] at this
  let f : ℕ → ℝ := fun i ↦ 1 - p * α ^ i * (1 - z)
  have hf_bound : ∀ i : ℕ, |p * α ^ i * (1 - z)| < 1 := fun i ↦ by
    have hαi : α ^ i ≤ 1 := pow_le_one₀ hα0.le hα1.le
    rw [abs_mul, abs_mul, abs_of_pos hp0, abs_of_nonneg (pow_nonneg hα0.le i)]
    calc p * α ^ i * |1 - z| = p * |1 - z| * α ^ i := by ring
      _ ≤ p * |1 - z| * 1 := by gcongr
      _ < 1 := by linarith
  have hf_pos : ∀ i : ℕ, 0 < f i := fun i ↦ by
    have := (abs_lt.mp (hf_bound i)).2; dsimp only [f]; linarith
  let T : ℕ → ℕ → ℝ := fun i n ↦ (p * α ^ i * (1 - z)) ^ (n + 1) / ((n + 1 : ℕ) : ℝ)
  have hT_dom : Summable fun p_in : ℕ × ℕ ↦ α ^ p_in.1 * (p * |1 - z|) ^ (p_in.2 + 1) :=
    (summable_geometric_of_lt_one hα0.le hα1).mul_of_nonneg
      ((summable_geometric_of_lt_one (mul_nonneg hp0.le (abs_nonneg _)) hpz).comp_injective
        Nat.succ_injective) (fun _ ↦ pow_nonneg hα0.le _)
      (fun _ ↦ pow_nonneg (mul_nonneg hp0.le (abs_nonneg _)) _)
  have hT_sum : Summable (Function.uncurry T) := by
    refine hT_dom.of_norm_bounded fun ⟨i, n⟩ ↦ ?_
    dsimp only [Function.uncurry, T]
    rw [Real.norm_eq_abs, abs_div, abs_of_pos (a := ((n + 1 : ℕ) : ℝ)) (by positivity), abs_pow,
      abs_mul, abs_mul, abs_of_pos hp0, abs_of_nonneg (pow_nonneg hα0.le i)]
    have hn1 : (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos n
    have hα_le : (α ^ i) ^ (n + 1) ≤ α ^ i := by
      rw [← pow_mul]
      exact pow_le_pow_of_le_one hα0.le hα1.le (Nat.le_mul_of_pos_right i (Nat.succ_pos n))
    calc (p * α ^ i * |1 - z|) ^ (n + 1) / ((n + 1 : ℕ) : ℝ)
        ≤ (p * α ^ i * |1 - z|) ^ (n + 1) / 1 := by gcongr
      _ = (α ^ i) ^ (n + 1) * (p * |1 - z|) ^ (n + 1) := by rw [div_one, mul_pow, mul_pow]; ring
      _ ≤ α ^ i * (p * |1 - z|) ^ (n + 1) := by gcongr
  have hlog_i : ∀ i : ℕ, Real.log (f i) = - ∑' n : ℕ, T i n := fun i ↦ by
    have h1 := (Real.hasSum_pow_div_log_of_abs_lt_one (hf_bound i)).tsum_eq
    dsimp only [f, T]; push_cast at h1 ⊢; linarith
  have hlog_sum : Summable fun i : ℕ ↦ Real.log (f i) := by
    simp_rw [hlog_i]; exact hT_sum.prod.neg
  have hsum_swap : (∑' i : ℕ, Real.log (f i)) = - bernLogPGF α p z := by
    simp_rw [hlog_i]
    rw [tsum_neg, ← hT_sum.tsum_comm]
    congr 1; rw [bernLogPGF_def]
    refine tsum_congr fun n ↦ ?_
    have hterm : ∀ i : ℕ, T i n =
        (p ^ (n + 1) * (1 - z) ^ (n + 1) / ((n + 1 : ℕ) : ℝ)) * (α ^ (n + 1)) ^ i := fun i ↦ by
      dsimp only [T]
      rw [mul_pow, mul_pow, ← pow_mul, ← pow_mul, mul_comm i (n + 1), div_mul_eq_mul_div]; ring
    simp_rw [hterm, tsum_mul_left,
      tsum_geometric_of_lt_one (pow_nonneg hα0.le _) (pow_lt_one₀ hα0.le hα1 (Nat.succ_ne_zero n))]
    simp only [Nat.succ_eq_add_one, div_eq_mul_inv, mul_inv, pow_succ]; ring
  have hq : ‖α‖ < 1 := by rwa [Real.norm_of_nonneg hα0.le]
  have hp_prod : HasProd f (TauCeti.qPochhammerInf (p * (1 - z)) α) := by
    have h0 := hasProd_one_add_mul_pow (-p * (1 - z)) hq 1
    rw [show -(-p * (1 - z)) * 1 = p * (1 - z) by ring] at h0
    exact h0.congr_fun fun i ↦ by dsimp only [f]; ring
  rw [pgf_backwardStationaryLaw_binomial_one_eq_qPochhammerInf hα0 hα1 hp0 hp1 z,
    ← hp_prod.tprod_eq, ← Real.rexp_tsum_eq_tprod hf_pos hlog_sum, hsum_swap]

/-- **Theorem 5(3)** (`\label{Bern2}`): explicit exponential representation of `pgf id ν_Bern z`
for `z ∈ [0, 1]`. -/
theorem pgf_backwardStationaryLaw_binomial_one_eq_exp {α p : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hp0 : 0 < p) (hp1 : p < 1) {z : ℝ} (hz : z ∈ Set.Icc (0 : ℝ) 1) :
    pgf id (backwardStationaryLaw α (ProbabilityTheory.binomial 1 ⟨p, hp0.le, hp1.le⟩)) z =
      Real.exp (-∑' n : ℕ, (p ^ (n + 1) / (((n + 1 : ℕ) : ℝ) * (1 - α ^ (n + 1)))) *
        (1 - z) ^ (n + 1)) := by
  have hz_abs : |1 - z| < p⁻¹ := by
    rw [abs_of_nonneg (sub_nonneg.mpr hz.2)]
    exact (by linarith [hz.1] : 1 - z ≤ 1).trans_lt ((one_lt_inv₀ hp0).mpr hp1)
  rw [pgf_backwardStationaryLaw_binomial_one_eq_exp_neg_bernLogPGF hα0 hα1 hp0 hp1 hz_abs,
    bernLogPGF_def]

/-- FCGF series representation (Section 4, lines 800–803), valid on the open disk `|t| < p⁻¹`. -/
theorem hasSum_log_pgf_one_add_backwardStationaryLaw_binomial_one {α p : ℝ} (hα0 : 0 < α)
    (hα1 : α < 1) (hp0 : 0 < p) (hp1 : p < 1) {t : ℝ} (ht : |t| < p⁻¹) :
    HasSum (fun n : ℕ ↦
        ((-1 : ℝ) ^ (n + 2) * (n.factorial : ℝ) * p ^ (n + 1) / (1 - α ^ (n + 1))) *
          (t ^ (n + 1) / ((n + 1).factorial : ℝ)))
      (Real.log (pgf id (backwardStationaryLaw α
        (ProbabilityTheory.binomial 1 ⟨p, hp0.le, hp1.le⟩)) (1 + t))) := by
  have hz : |1 - (1 + t)| < p⁻¹ := by simpa [abs_neg] using ht
  rw [pgf_backwardStationaryLaw_binomial_one_eq_exp_neg_bernLogPGF hα0 hα1 hp0 hp1 hz,
    Real.log_exp, bernLogPGF_def, ← tsum_neg]
  have hs := (summable_bernLogPGF_term hα0 hα1 hp0 hz).neg.hasSum
  refine hs.congr_fun fun n ↦ ?_
  have hfac : ((n + 1).factorial : ℝ) = ((n + 1 : ℕ) : ℝ) * (n.factorial : ℝ) := by
    exact_mod_cast Nat.factorial_succ n
  have hn1 : ((n + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  have hnf : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_pos n).ne'
  have h1α : 1 - α ^ (n + 1) ≠ 0 := (sub_pos.mpr (pow_lt_one₀ hα0.le hα1 (Nat.succ_ne_zero n))).ne'
  rw [show 1 - (1 + t) = -t by ring, neg_eq_neg_one_mul t, mul_pow,
    pow_succ (-1 : ℝ) (n + 1), hfac]
  field_simp

/-- Witness to the convergence-radius misstatement on `main.tex` line 804: at `t = -p⁻¹`, the
FCGF series `∑ (-1)^{r+1} (r-1)! p^r / (1 - α^r) * (t^r / r!)` diverges. -/
theorem not_summable_fcgf_binomial_one_neg_inv {α p : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hp0 : 0 < p) :
    ¬ Summable (fun n : ℕ ↦
      ((-1 : ℝ) ^ (n + 2) * (n.factorial : ℝ) * p ^ (n + 1) / (1 - α ^ (n + 1))) *
        ((-(p⁻¹)) ^ (n + 1) / ((n + 1).factorial : ℝ))) := by
  intro hs
  have hneg : Summable (fun n : ℕ ↦ (((n + 1 : ℕ) : ℝ) * (1 - α ^ (n + 1)))⁻¹) := by
    refine hs.neg.congr fun n ↦ ?_
    have hfac : ((n + 1).factorial : ℝ) = ((n + 1 : ℕ) : ℝ) * (n.factorial : ℝ) := by
      exact_mod_cast Nat.factorial_succ n
    have hn1 : ((n + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    have hnf : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_pos n).ne'
    have h1α : 1 - α ^ (n + 1) ≠ 0 :=
      (sub_pos.mpr (pow_lt_one₀ hα0.le hα1 (Nat.succ_ne_zero n))).ne'
    have hsign : ((-1 : ℝ) ^ (n + 1)) ^ 2 = 1 := by
      rw [← pow_mul, mul_comm, pow_mul]; norm_num
    rw [neg_eq_neg_one_mul (p⁻¹), mul_pow, inv_pow, pow_succ (-1 : ℝ) (n + 1), hfac]
    field_simp; rw [hsign]
  have hge : Summable (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ)⁻¹) := by
    refine hneg.of_nonneg_of_le (fun _ ↦ by positivity) fun n ↦ ?_
    have h1α_pos : 0 < 1 - α ^ (n + 1) := sub_pos.mpr (pow_lt_one₀ hα0.le hα1 (Nat.succ_ne_zero n))
    have h1α_le : 1 - α ^ (n + 1) ≤ 1 := sub_le_self 1 (pow_nonneg hα0.le _)
    have hn1_pos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
    exact inv_anti₀ (mul_pos hn1_pos h1α_pos) (mul_le_of_le_one_right hn1_pos.le h1α_le)
  exact Real.not_summable_natCast_inv ((summable_nat_add_iff 1).mp hge)

private lemma summable_pcpd_double {α p : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hp0 : 0 < p)
    (hp_half : p < 1 / 2) :
    Summable fun s : (n : ℕ) × Fin (n + 1) ↦
      ((s.1 + 1).choose (s.2.1 + 1) : ℝ) *
        (p ^ (s.1 + 1) / (((s.1 + 1 : ℕ) : ℝ) * (1 - α ^ (s.1 + 1)))) := by
  let c : ℕ → ℝ := fun j ↦ p ^ j / ((j : ℝ) * (1 - α ^ j))
  have hc_nn : ∀ n : ℕ, 0 ≤ c (n + 1) := fun n ↦ by
    have h1 : 0 < 1 - α ^ (n + 1) := sub_pos.mpr (pow_lt_one₀ hα0.le hα1 (Nat.succ_ne_zero n))
    dsimp only [c]; positivity
  refine (summable_sigma_of_nonneg (fun s ↦ mul_nonneg (Nat.cast_nonneg _)
    (hc_nn s.1))).mpr ⟨fun _ ↦ (hasSum_fintype _).summable, ?_⟩
  have hdom : Summable fun n : ℕ ↦ (1 - α)⁻¹ * (2 * p) ^ (n + 1) := by
    have hg := summable_geometric_of_lt_one (by linarith : 0 ≤ 2 * p) (by linarith : 2 * p < 1)
    exact (hg.comp_injective Nat.succ_injective).mul_left _
  refine hdom.of_nonneg_of_le (fun _ ↦ tsum_nonneg fun _ ↦
    mul_nonneg (Nat.cast_nonneg _) (hc_nn _)) fun n ↦ ?_
  rw [tsum_fintype, Fin.sum_univ_eq_sum_range (fun j ↦ ((n + 1).choose (j + 1) : ℝ) * c (n + 1)),
    ← Finset.sum_mul]
  have hsum_ch : (∑ j ∈ Finset.range (n + 1), ((n + 1).choose (j + 1) : ℝ)) ≤
      (2 : ℝ) ^ (n + 1) := by
    have hch := Nat.sum_range_choose (n + 1)
    rw [Finset.sum_range_succ'] at hch; simp only [Nat.choose_zero_right] at hch
    have hch_r : (∑ i ∈ Finset.range (n + 1), ((n + 1).choose (i + 1) : ℝ)) + 1 =
        (2 : ℝ) ^ (n + 1) := by exact_mod_cast hch
    linarith
  have h1αn : 1 - α ≤ 1 - α ^ (n + 1) := by
    have hpow := pow_le_pow_of_le_one hα0.le hα1.le (by omega : 1 ≤ n + 1)
    rw [pow_one] at hpow; linarith
  have h1α_pos : 0 < 1 - α := sub_pos.mpr hα1
  have h1αn_nn : 0 ≤ 1 - α ^ (n + 1) := sub_nonneg.mpr (pow_le_one₀ hα0.le hα1.le)
  have hden : 1 - α ≤ ((n + 1 : ℕ) : ℝ) * (1 - α ^ (n + 1)) := by
    calc 1 - α ≤ 1 - α ^ (n + 1) := h1αn
      _ = 1 * (1 - α ^ (n + 1)) := (one_mul _).symm
      _ ≤ ((n + 1 : ℕ) : ℝ) * (1 - α ^ (n + 1)) :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.succ_pos n) h1αn_nn
  have hc_le : c (n + 1) ≤ (1 - α)⁻¹ * p ^ (n + 1) := by
    dsimp only [c]; rw [div_eq_mul_inv, mul_comm (p ^ (n + 1))]
    exact mul_le_mul_of_nonneg_right (inv_anti₀ h1α_pos hden) (pow_nonneg hp0.le _)
  calc (∑ j ∈ Finset.range (n + 1), ((n + 1).choose (j + 1) : ℝ)) * c (n + 1)
      ≤ (2 : ℝ) ^ (n + 1) * ((1 - α)⁻¹ * p ^ (n + 1)) :=
        mul_le_mul hsum_ch hc_le (hc_nn n) (by positivity)
    _ = (1 - α)⁻¹ * (2 * p) ^ (n + 1) := by rw [mul_pow]; ring

/-- **Theorem 5(4)** (`\label{pcpd_2}`): when `p < 1 / 2`, the stationary `Bernoulli(p)` INAR(1)
law is `PCPD(bernPCPDLam α p, bernPCPDWeight α p)`. -/
theorem isPCPD_backwardStationaryLaw_binomial_one {α p : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hp0 : 0 < p) (hp_half : p < 1 / 2) :
    IsPCPD (backwardStationaryLaw α (ProbabilityTheory.binomial 1 ⟨p, hp0.le, by linarith⟩))
      (bernPCPDLam α p) (bernPCPDWeight α p) := by
  have hp1 : p < 1 := by linarith
  have hlam : 0 < bernPCPDLam α p := bernPCPDLam_pos hα0 hα1 hp0 hp1
  let c : ℕ → ℝ := fun j ↦ p ^ j / ((j : ℝ) * (1 - α ^ j))
  have hc_nn : ∀ n : ℕ, 0 ≤ c (n + 1) := fun n ↦ by
    have h1 : 0 < 1 - α ^ (n + 1) := sub_pos.mpr (pow_lt_one₀ hα0.le hα1 (Nat.succ_ne_zero n))
    dsimp only [c]; positivity
  let G : (n : ℕ) × Fin (n + 1) → ℝ := fun s ↦ ((s.1 + 1).choose (s.2.1 + 1) : ℝ) * c (s.1 + 1)
  have hG_sum : Summable G := summable_pcpd_double hα0 hα1 hp0 hp_half
  have h_double : ∀ {z : ℝ}, |z| ≤ 1 →
      HasSum (fun k : ℕ ↦ bernPCPDWeight α p (k + 1) * z ^ (k + 1))
        (1 - bernLogPGF α p z / bernPCPDLam α p) := by
    intro z hz
    let F_pcpd : ℕ × ℕ → ℝ := fun km ↦ (-1 : ℝ) ^ (km.1 + 2) *
      ((km.1 + 1 + km.2).choose (km.1 + 1) : ℝ) * c (km.1 + 1 + km.2) * z ^ (km.1 + 1)
    let H : (n : ℕ) × Fin (n + 1) → ℝ := fun s ↦ (-1 : ℝ) ^ (s.2.1 + 2) * G s * z ^ (s.2.1 + 1)
    have hH_sum : Summable H := hG_sum.of_norm_bounded fun s ↦ by
      dsimp only [H, G]
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
        abs_of_nonneg (mul_nonneg (Nat.cast_nonneg _) (hc_nn s.1)), abs_pow]
      exact mul_le_of_le_one_right (mul_nonneg (Nat.cast_nonneg _) (hc_nn s.1))
        (pow_le_one₀ (abs_nonneg z) hz)
    have hHF_sum : Summable F_pcpd :=
      ((sigmaFinEquivProd.symm.summable_iff).mpr hH_sum).congr fun ⟨k, m⟩ ↦ by
        dsimp [sigmaFinEquivProd, F_pcpd, H, G]
        rw [show k + m + 1 = k + 1 + m by omega]
        ring
    have hrow : ∀ n : ℕ, (∑ j : Fin (n + 1), H ⟨n, j⟩) =
        c (n + 1) * (1 - (1 - z) ^ (n + 1)) := fun n ↦ by
      rw [Fin.sum_univ_eq_sum_range (fun j ↦ (-1 : ℝ) ^ (j + 2) *
        (((n + 1).choose (j + 1) : ℝ) * c (n + 1)) * z ^ (j + 1))]
      have hfac : (∑ j ∈ Finset.range (n + 1), (-1 : ℝ) ^ (j + 2) *
            (((n + 1).choose (j + 1) : ℝ) * c (n + 1)) * z ^ (j + 1)) =
          c (n + 1) * (- ∑ j ∈ Finset.range (n + 1),
            ((n + 1).choose (j + 1) : ℝ) * (-z) ^ (j + 1)) := by
        rw [← Finset.sum_neg_distrib, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [neg_eq_neg_one_mul z, mul_pow, pow_succ (-1 : ℝ) (j + 1)]; ring
      have hbin : (1 : ℝ) + ∑ j ∈ Finset.range (n + 1),
            ((n + 1).choose (j + 1) : ℝ) * (-z) ^ (j + 1) = (1 - z) ^ (n + 1) := by
        have hp_bin := add_pow (-z) (1 : ℝ) (n + 1)
        rw [add_comm (-z) 1, ← sub_eq_add_neg, Finset.sum_range_succ'] at hp_bin
        simp only [one_pow, mul_one, pow_zero, Nat.choose_zero_right, Nat.cast_one] at hp_bin
        simp_rw [mul_comm ((-z) ^ (_ + 1))] at hp_bin
        linarith
      rw [hfac, show - ∑ j ∈ Finset.range (n + 1),
        ((n + 1).choose (j + 1) : ℝ) * (-z) ^ (j + 1) = 1 - (1 - z) ^ (n + 1) by linarith]
    have hFH : (∑' q : ℕ × ℕ, F_pcpd q) = ∑' s : (n : ℕ) × Fin (n + 1), H s := by
      calc (∑' q : ℕ × ℕ, F_pcpd q)
          = ∑' km : ℕ × ℕ, H (sigmaFinEquivProd.symm km) :=
            tsum_congr fun ⟨k, m⟩ ↦ by
              dsimp [sigmaFinEquivProd, F_pcpd, H, G]
              rw [show k + m + 1 = k + 1 + m by omega]
              ring
        _ = ∑' s : (n : ℕ) × Fin (n + 1), H s := sigmaFinEquivProd.symm.tsum_eq H
    have hsum_val : (∑' k : ℕ, ∑' m : ℕ, F_pcpd (k, m)) =
        bernPCPDLam α p - bernLogPGF α p z := by
      have heq1 : (∑' k : ℕ, ∑' m : ℕ, F_pcpd (k, m)) =
          ∑' n : ℕ, c (n + 1) * (1 - (1 - z) ^ (n + 1)) := by
        rw [← hHF_sum.tsum_prod' (fun k ↦ hHF_sum.comp_injective fun _ _ h ↦ (Prod.ext_iff.mp h).2),
          hFH, hH_sum.tsum_sigma' (fun _ ↦ (hasSum_fintype _).summable)]
        exact tsum_congr fun n ↦ (tsum_fintype _).trans (hrow n)
      have hs_lam : Summable fun n : ℕ ↦ c (n + 1) := by
        simpa [c] using summable_bernLogPGF_term hα0 hα1 hp0
          (z := 0) (by simpa using (one_lt_inv₀ hp0).mpr hp1)
      have hs_log : Summable fun n : ℕ ↦ c (n + 1) * (1 - z) ^ (n + 1) := by
        have hz_b : |1 - z| < p⁻¹ := by
          have hle2 : |1 - z| ≤ 2 := by
            rcases abs_le.mp hz with ⟨h1, h2⟩; exact abs_le.mpr ⟨by linarith, by linarith⟩
          exact hle2.trans_lt ((lt_inv_comm₀ (by norm_num) hp0).mpr (by linarith : p < (2 : ℝ)⁻¹))
        simpa [c] using summable_bernLogPGF_term hα0 hα1 hp0 hz_b
      rw [heq1]; simp_rw [mul_sub, mul_one]; rw [hs_lam.tsum_sub hs_log, bernPCPDLam_def,
        bernLogPGF_def]
    have hdiv := hHF_sum.prod.hasSum.div_const (bernPCPDLam α p)
    have hterm_eq : ∀ k : ℕ, (∑' m : ℕ, F_pcpd (k, m)) / bernPCPDLam α p =
        bernPCPDWeight α p (k + 1) * z ^ (k + 1) := fun k ↦ by
      have hfactor : ∀ m : ℕ, F_pcpd (k, m) =
          ((-1 : ℝ) ^ (k + 2) * z ^ (k + 1)) *
            (((k + 1 + m).choose (k + 1) : ℝ) * c (k + 1 + m)) := fun m ↦ by
        dsimp only [F_pcpd]; ring
      simp_rw [hfactor, tsum_mul_left]
      rw [bernPCPDWeight_succ]
      dsimp only [c]; ring
    simp_rw [hterm_eq] at hdiv
    rwa [hsum_val, sub_div, div_self hlam.ne'] at hdiv
  refine ⟨hlam, ?_, ?_, fun z hz ↦ ?_⟩
  · have hG_prod : Summable fun km : ℕ × ℕ ↦
        ((km.1 + 1 + km.2).choose (km.1 + 1) : ℝ) * c (km.1 + 1 + km.2) :=
      ((sigmaFinEquivProd.symm.summable_iff).mpr hG_sum).congr fun ⟨k, m⟩ ↦ by
        dsimp [sigmaFinEquivProd, G]
        rw [show k + m + 1 = k + 1 + m by omega]
    have hsum_pos : Summable fun k : ℕ ↦ ∑' m : ℕ,
        ((k + 1 + m).choose (k + 1) : ℝ) * c (k + 1 + m) := hG_prod.prod
    refine (hsum_pos.mul_left (bernPCPDLam α p)⁻¹).congr fun k ↦ ?_
    have hts_nn : 0 ≤ ∑' m : ℕ, ((k + 1 + m).choose (k + 1) : ℝ) *
        (p ^ (k + 1 + m) / (((k + 1 + m : ℕ) : ℝ) * (1 - α ^ (k + 1 + m)))) :=
      tsum_nonneg fun m ↦ mul_nonneg (Nat.cast_nonneg _)
        (by rw [show k + 1 + m = k + m + 1 by omega]; exact hc_nn (k + m))
    rw [bernPCPDWeight_succ, abs_mul, abs_div, abs_pow, abs_neg, abs_one, one_pow,
      abs_of_pos hlam, one_div, abs_of_nonneg hts_nn]
  · simpa using h_double (z := 1) (by norm_num)
  · have hz_abs : |z| ≤ 1 := abs_le.mpr ⟨by linarith [hz.1], hz.2⟩
    have h1 := h_double hz_abs
    have h0 := h_double (z := 1) (by norm_num)
    simp only [one_pow, mul_one, bernLogPGF_one, zero_div, sub_zero] at h0
    have hsub : HasSum (fun k : ℕ ↦ bernPCPDWeight α p (k + 1) * (z ^ (k + 1) - 1))
        ((1 - bernLogPGF α p z / bernPCPDLam α p) - 1) :=
      (h1.sub h0).congr_fun fun k ↦ by ring
    have hz_disk : |1 - z| < p⁻¹ := by
      rw [abs_of_nonneg (sub_nonneg.mpr hz.2)]
      exact (by linarith [hz.1] : 1 - z ≤ 1).trans_lt ((one_lt_inv₀ hp0).mpr hp1)
    rw [pgf_backwardStationaryLaw_binomial_one_eq_exp_neg_bernLogPGF hα0 hα1 hp0 hp1 hz_disk,
      hsub.tsum_eq]
    congr 1; field_simp; ring

/-! #### Additional properties of the stationary Bernoulli($p$) INAR(1) model -/

/-- First branch of `\label{tranber}` (`k > l + 1`): 1-step transition probability vanishes. -/
theorem inar1Kernel_binomial_one_real_singleton_of_lt {α p : ℝ} (hα : α ∈ Set.Icc (0 : ℝ) 1)
    (hp : p ∈ Set.Icc (0 : ℝ) 1) {l k : ℕ} (hlk : l + 1 < k) :
    (inar1Kernel α (ProbabilityTheory.binomial 1 ⟨p, hp⟩) l).real {k} = 0 := by
  rw [inar1Kernel_real_singleton hα _ l k]
  refine Finset.sum_eq_zero fun j hj ↦ ?_
  have hjl : j ≤ l := (Finset.mem_Iic.mp hj).trans (min_le_left l k)
  rw [binomial_real_singleton, Nat.choose_eq_zero_of_lt (by omega : 1 < k - j)]; simp

/-- Second branch of `\label{tranber}` (`k = l + 1`): `P(X_t = l + 1 | X_{t-1} = l) = p α^l`. -/
theorem inar1Kernel_binomial_one_real_singleton_succ {α p : ℝ} (hα : α ∈ Set.Icc (0 : ℝ) 1)
    (hp : p ∈ Set.Icc (0 : ℝ) 1) (l : ℕ) :
    (inar1Kernel α (ProbabilityTheory.binomial 1 ⟨p, hp⟩) l).real {l + 1} = p * α ^ l := by
  rw [inar1Kernel_real_singleton hα _ l (l + 1), min_eq_left (Nat.le_succ l),
    Finset.sum_eq_single l]
  · simp [mul_comm]
  · intro j hj _; have hjl : j ≤ l := Finset.mem_Iic.mp hj
    rw [binomial_real_singleton, Nat.choose_eq_zero_of_lt (by omega : 1 < l + 1 - j)]; simp
  · intro hnot; exact absurd (Finset.mem_Iic.mpr le_rfl) hnot

/-- Boundary case `k = 0` of `\label{tranber}`:
`P(X_t = 0 | X_{t-1} = l) = (1 - p) (1 - α)^l`. -/
theorem inar1Kernel_binomial_one_real_singleton_zero {α p : ℝ} (hα : α ∈ Set.Icc (0 : ℝ) 1)
    (hp : p ∈ Set.Icc (0 : ℝ) 1) (l : ℕ) :
    (inar1Kernel α (ProbabilityTheory.binomial 1 ⟨p, hp⟩) l).real {0} =
      (1 - p) * (1 - α) ^ l := by
  rw [inar1Kernel_real_singleton hα _ l 0, min_eq_right (Nat.zero_le l),
    show Finset.Iic (0 : ℕ) = {0} by decide, Finset.sum_singleton]
  simp; ring

/-- Third branch of `\label{tranber}` (`1 ≤ k ≤ l`):
`P(X_t = k | X_{t-1} = l)` equals
`α^{k-1} (1 - α)^{l-k} (p * choose l (k - 1) * (1 - α) + (1 - p) * choose l k * α)`. -/
theorem inar1Kernel_binomial_one_real_singleton_of_one_le_of_le {α p : ℝ}
    (hα : α ∈ Set.Icc (0 : ℝ) 1) (hp : p ∈ Set.Icc (0 : ℝ) 1) {l k : ℕ} (hk1 : 1 ≤ k)
    (hkl : k ≤ l) :
    (inar1Kernel α (ProbabilityTheory.binomial 1 ⟨p, hp⟩) l).real {k} =
      α ^ (k - 1) * (1 - α) ^ (l - k) *
        (p * (l.choose (k - 1) : ℝ) * (1 - α) + (1 - p) * (l.choose k : ℝ) * α) := by
  rw [inar1Kernel_real_singleton hα _ l k, min_eq_right hkl]
  have hsub : ({k - 1, k} : Finset ℕ) ⊆ Finset.Iic k := fun j hj ↦ by
    rw [Finset.mem_insert, Finset.mem_singleton] at hj; rw [Finset.mem_Iic]; omega
  rw [← Finset.sum_subset hsub]
  · rw [Finset.sum_pair (by omega : k - 1 ≠ k)]
    have hb1 : (Bin(1, ⟨p, hp⟩) : Measure ℕ).real {k - (k - 1)} = p := by
      rw [show k - (k - 1) = 1 by omega, binomial_real_singleton]; simp
    have hb0 : (Bin(1, ⟨p, hp⟩) : Measure ℕ).real {k - k} = 1 - p := by
      rw [Nat.sub_self, binomial_real_singleton]; simp
    rw [hb1, hb0, show l - (k - 1) = (l - k) + 1 by omega, pow_succ (1 - α) (l - k),
      show k = (k - 1) + 1 by omega, pow_succ α (k - 1), show (k - 1 + 1 - 1) = k - 1 by omega]
    ring
  · intro j hj hnot
    rw [Finset.mem_Iic] at hj; rw [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
    rw [binomial_real_singleton, Nat.choose_eq_zero_of_lt (by omega : 1 < k - j)]; simp

/-- Unified 1-step transition probability formula for the `Bernoulli(p)` INAR(1) Markov chain
(`\label{tranber}`). -/
theorem inar1Kernel_binomial_one_real_singleton {α p : ℝ} (hα : α ∈ Set.Icc (0 : ℝ) 1)
    (hp : p ∈ Set.Icc (0 : ℝ) 1) (l k : ℕ) :
    (inar1Kernel α (ProbabilityTheory.binomial 1 ⟨p, hp⟩) l).real {k} =
      if l + 1 < k then 0
      else if k = l + 1 then p * α ^ l
      else if k = 0 then (1 - p) * (1 - α) ^ l
      else α ^ (k - 1) * (1 - α) ^ (l - k) *
        (p * (l.choose (k - 1) : ℝ) * (1 - α) + (1 - p) * (l.choose k : ℝ) * α) := by
  split_ifs with h1 h2 h3
  · exact inar1Kernel_binomial_one_real_singleton_of_lt hα hp h1
  · subst h2; exact inar1Kernel_binomial_one_real_singleton_succ hα hp l
  · subst h3; exact inar1Kernel_binomial_one_real_singleton_zero hα hp l
  · exact inar1Kernel_binomial_one_real_singleton_of_one_le_of_le hα hp (by omega) (by omega)

/-- $k$-step conditional distribution of the `Bernoulli(p)` INAR(1) chain given `X_t = n`
(Section 4, lines 759–761): `Bin(n, α^k) ∗ kempPoissonianBinomialMeasure k α p`. -/
theorem inar1Kernel_binomial_one_pow_apply {α p : ℝ} (hα : α ∈ Set.Icc (0 : ℝ) 1)
    (hp : p ∈ Set.Icc (0 : ℝ) 1) (k n : ℕ) :
    ((inar1Kernel α (ProbabilityTheory.binomial 1 ⟨p, hp⟩)) ^ k) n =
      (binomialThinKernel (α ^ k) n) ∗ kempPoissonianBinomialMeasure k α p := by
  rw [inar1Kernel_pow_apply hα _ k n, kStepInnovationLaw_binomial_one hα hp k]

/-- $k$-step conditional PGF of the `Bernoulli(p)` INAR(1) chain given `X_t = n` (lines 755–758). -/
theorem pgf_inar1Kernel_binomial_one_pow_apply {α p : ℝ} (hα : α ∈ Set.Icc (0 : ℝ) 1)
    (hp : p ∈ Set.Icc (0 : ℝ) 1) (k n : ℕ) {z : ℝ} (hz : |z| ≤ 1) :
    pgf id (((inar1Kernel α (ProbabilityTheory.binomial 1 ⟨p, hp⟩)) ^ k) n) z =
      (1 - α ^ k + α ^ k * z) ^ n * ∏ i ∈ Finset.range k, (1 - p * α ^ i * (1 - z)) := by
  rw [pgf_inar1Kernel_pow_apply hα _ k n hz]
  congr 1; refine Finset.prod_congr rfl fun i _ ↦ ?_; rw [pgf_binomial]; dsimp only; ring

/-- Mean of the stationary `Bernoulli(p)` INAR(1) law (Section 4, line 766): `μ_X = p / (1 - α)`. -/
theorem countMean_backwardStationaryLaw_binomial_one {α p : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hp0 : 0 < p) (hp1 : p < 1) :
    countMean (backwardStationaryLaw α (ProbabilityTheory.binomial 1 ⟨p, hp0.le, hp1.le⟩)) =
      p / (1 - α) := by
  rw [(remark_3_mean_variance_underdispersed hα0 hα1 _ (integrable_binomial _)).1,
    countMean_binomial 1 ⟨hp0.le, hp1.le⟩, Nat.cast_one, one_mul]

/-- Variance of the stationary `Bernoulli(p)` INAR(1) law (Section 4, lines 766–767):
`σ_X^2 = (p (1 - p) + α p) / (1 - α^2)`. -/
theorem countVariance_backwardStationaryLaw_binomial_one {α p : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hp0 : 0 < p) (hp1 : p < 1) :
    countVariance (backwardStationaryLaw α (ProbabilityTheory.binomial 1 ⟨p, hp0.le, hp1.le⟩)) =
      (p * (1 - p) + α * p) / (1 - α ^ 2) := by
  rw [(remark_3_mean_variance_underdispersed hα0 hα1 _ (integrable_binomial _)).2.1,
    countVariance_binomial 1 ⟨hp0.le, hp1.le⟩, countMean_binomial 1 ⟨hp0.le, hp1.le⟩,
    Nat.cast_one, one_mul]

/-- Dispersion index of the stationary `Bernoulli(p)` INAR(1) law (Section 4, line 767):
`I_X = 1 - p / (1 + α)`. -/
theorem dispersionIndex_backwardStationaryLaw_binomial_one {α p : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hp0 : 0 < p) (hp1 : p < 1) :
    dispersionIndex (backwardStationaryLaw α (ProbabilityTheory.binomial 1 ⟨p, hp0.le, hp1.le⟩)) =
      1 - p / (1 + α) := by
  rw [dispersionIndex_def, countVariance_backwardStationaryLaw_binomial_one hα0 hα1 hp0 hp1,
    countMean_backwardStationaryLaw_binomial_one hα0 hα1 hp0 hp1]
  have h1α : 1 - α ≠ 0 := (sub_pos.mpr hα1).ne'
  have h1pα : 1 + α ≠ 0 := by linarith
  rw [show 1 - α ^ 2 = (1 - α) * (1 + α) by ring]; field_simp; ring

/-- Strict underdispersion of the stationary `Bernoulli(p)` INAR(1) law (Section 4, line 769). -/
theorem isUnderdispersed_backwardStationaryLaw_binomial_one {α p : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hp0 : 0 < p) (hp1 : p < 1) :
    IsUnderdispersed
      (backwardStationaryLaw α (ProbabilityTheory.binomial 1 ⟨p, hp0.le, hp1.le⟩)) :=
  (remark_3_mean_variance_underdispersed hα0 hα1 _ (integrable_binomial _)).2.2.mpr
    (isUnderdispersed_binomial le_rfl hp0 hp1)

/-- Factorial moments (`\label{fact_mom_Bern}`, lines 773–782) of the stationary `Bernoulli(p)`
INAR(1) law: `μ_{[r]} = r! p^r α^{\binom{r}{2}} / ∏_{i=1}^r (1 - α^i)`. -/
theorem factorialMoment_backwardStationaryLaw_binomial_one {α p : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hp0 : 0 < p) (hp1 : p < 1) (r : ℕ) :
    factorialMoment (fun k : ℕ ↦ (k : ℝ)) r
        (backwardStationaryLaw α (ProbabilityTheory.binomial 1 ⟨p, hp0.le, hp1.le⟩)) =
      (r.factorial : ℝ) * p ^ r * α ^ (r.choose 2) / ∏ i ∈ Finset.Icc 1 r, (1 - α ^ i) := by
  let ν := backwardStationaryLaw α (ProbabilityTheory.binomial 1 ⟨p, hp0.le, hp1.le⟩)
  have hmem : (1 : ℝ) ∈ integrableExpSet id (ν.map (Nat.cast : ℕ → ℝ)) := by
    rw [integrableExpSet_id_map_cast_backwardStationaryLaw_binomial_one hα0 hα1 hp0 hp1]; trivial
  have hint : Integrable (fun k : ℕ ↦ Real.exp ((1 : ℝ) * (k : ℝ))) ν := by
    simpa [integrableExpSet, Function.comp_def] using
      (integrable_map_measure (f := (Nat.cast : ℕ → ℝ)) (by fun_prop) (by fun_prop)).1 hmem
  have hps := hasFPowerSeriesOnBall_qPochhammerInf_neg_mul hα0 hα1 hp0
  have hfun : (fun t : ℝ ↦ pgf id ν (1 + t)) = FormalMultilinearSeries.ofScalarsSum
      (eulerWeight α p) := by
    ext t
    rw [FormalMultilinearSeries.ofScalars_sum_eq]
    have hs := hps.hasSum (y := t) (Metric.mem_eball.mpr (edist_lt_top _ _))
    rw [pgf_backwardStationaryLaw_binomial_one_eq_qPochhammerInf hα0 hα1 hp0 hp1,
      show p * (1 - (1 + t)) = -p * (0 + t) by ring]
    exact (hs.congr_fun fun m ↦ by
      rw [FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul, mul_comm]).tsum_eq.symm
  have hrad_pos : 0 < (FormalMultilinearSeries.ofScalars ℝ (eulerWeight α p)).radius :=
    hps.r_pos.trans_le hps.r_le
  have hcomp : iteratedDeriv r (fun t : ℝ ↦ pgf id ν (1 + t)) 0 = iteratedDeriv r (pgf id ν) 1 := by
    rw [iteratedDeriv_comp_const_add]; simp
  rw [factorialMoment_natCast, ← iteratedDeriv_pgf_one zero_lt_one hint r, ← hcomp, hfun,
    FormalMultilinearSeries.iteratedDeriv_ofScalarsSum_zero _ hrad_pos r]
  dsimp only [eulerWeight]; ring

/-- Explicit first factorial moment (`\label{facmom}`, line 785): `μ_{[1]} = p / (1 - α)`. -/
theorem factorialMoment_backwardStationaryLaw_binomial_one_one {α p : ℝ} (hα0 : 0 < α)
    (hα1 : α < 1) (hp0 : 0 < p) (hp1 : p < 1) :
    factorialMoment (fun k : ℕ ↦ (k : ℝ)) 1
        (backwardStationaryLaw α (ProbabilityTheory.binomial 1 ⟨p, hp0.le, hp1.le⟩)) =
      p / (1 - α) := by
  rw [factorialMoment_backwardStationaryLaw_binomial_one hα0 hα1 hp0 hp1 1]
  norm_num [Finset.Icc_self]

/-- Explicit second factorial moment (`\label{facmom}`, line 785):
`μ_{[2]} = 2 α p^2 / ((1 - α)(1 - α^2))`. -/
theorem factorialMoment_backwardStationaryLaw_binomial_one_two {α p : ℝ} (hα0 : 0 < α)
    (hα1 : α < 1) (hp0 : 0 < p) (hp1 : p < 1) :
    factorialMoment (fun k : ℕ ↦ (k : ℝ)) 2
        (backwardStationaryLaw α (ProbabilityTheory.binomial 1 ⟨p, hp0.le, hp1.le⟩)) =
      2 * α * p ^ 2 / ((1 - α) * (1 - α ^ 2)) := by
  rw [factorialMoment_backwardStationaryLaw_binomial_one hα0 hα1 hp0 hp1 2,
    show Finset.Icc 1 2 = {1, 2} by decide, Finset.prod_pair (by decide)]
  norm_num; ring

/-- Raw moments (`\label{mom_Bern}`, lines 794–795) of the stationary `Bernoulli(p)` INAR(1) law
for `1 ≤ r`. -/
theorem moment_backwardStationaryLaw_binomial_one {α p : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hp0 : 0 < p) (hp1 : p < 1) {r : ℕ} (hr : 1 ≤ r) :
    moment (fun k : ℕ ↦ (k : ℝ)) r
        (backwardStationaryLaw α (ProbabilityTheory.binomial 1 ⟨p, hp0.le, hp1.le⟩)) =
      ∑ j ∈ Finset.Icc 1 r, (Nat.stirlingSecond r j : ℝ) *
        ((j.factorial : ℝ) * p ^ j * α ^ (j.choose 2) / ∏ i ∈ Finset.Icc 1 j, (1 - α ^ i)) := by
  have _ : IsProbabilityMeasure
      (backwardStationaryLaw α (ProbabilityTheory.binomial 1 ⟨p, hp0.le, hp1.le⟩)) :=
    isProbabilityMeasure_backwardStationaryLaw hα0 hα1 _ (integrable_binomial _)
  rw [moment_natCast_eq_sum_stirlingSecond_factorialMoment hr
    (integrable_pow_backwardStationaryLaw hα0 hα1 _ hr (integrable_binomial _))]
  exact Finset.sum_congr rfl fun j _ ↦ by
    rw [factorialMoment_backwardStationaryLaw_binomial_one hα0 hα1 hp0 hp1 j]

/-- Factorial cumulants (`\label{fact_cum_Bern}`, lines 806–808) of the stationary `Bernoulli(p)`
INAR(1) law for `1 ≤ r`: `κ_{[r]} = (-1)^{r+1} (r - 1)! p^r / (1 - α^r)`. -/
theorem factorialCumulant_backwardStationaryLaw_binomial_one {α p : ℝ} (hα0 : 0 < α)
    (hα1 : α < 1) (hp0 : 0 < p) (hp1 : p < 1) {r : ℕ} (hr : 1 ≤ r) :
    factorialCumulant
        (backwardStationaryLaw α (ProbabilityTheory.binomial 1 ⟨p, hp0.le, hp1.le⟩)) r =
      (-1 : ℝ) ^ (r + 1) * ((r - 1).factorial : ℝ) * p ^ r / (1 - α ^ r) := by
  rw [(theorem_2_factorialCumulant_and_countCumulant hα0 hα1 _ hr (integrable_binomial _)).2.1,
    factorialCumulant_binomial_one hp0 hp1 hr]

/-- Cumulants (`\label{cumfaccum_Bern}`, lines 815–817) of the stationary `Bernoulli(p)` INAR(1)
law for `1 ≤ r`, indexed over `Finset.Icc 1 r`. -/
theorem countCumulant_backwardStationaryLaw_binomial_one {α p : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hp0 : 0 < p) (hp1 : p < 1) {r : ℕ} (hr : 1 ≤ r) :
    countCumulant (backwardStationaryLaw α (ProbabilityTheory.binomial 1 ⟨p, hp0.le, hp1.le⟩)) r =
      ∑ j ∈ Finset.Icc 1 r, (Nat.stirlingSecond r j : ℝ) *
        ((-1 : ℝ) ^ (j + 1) * ((j - 1).factorial : ℝ) * p ^ j / (1 - α ^ j)) := by
  rw [(theorem_2_factorialCumulant_and_countCumulant hα0 hα1 _ hr (integrable_binomial _)).2.2]
  exact Finset.sum_congr rfl fun j hj ↦ by
    rw [factorialCumulant_binomial_one hp0 hp1 (Finset.mem_Icc.mp hj).1]

/-- Printed `j = 0 .. r` indexing of `\label{cumfaccum_Bern}` (line 816), equivalent since
`Nat.stirlingSecond r 0 = 0` for `1 ≤ r`. -/
theorem countCumulant_backwardStationaryLaw_binomial_one_range {α p : ℝ} (hα0 : 0 < α)
    (hα1 : α < 1) (hp0 : 0 < p) (hp1 : p < 1) {r : ℕ} (hr : 1 ≤ r) :
    countCumulant (backwardStationaryLaw α (ProbabilityTheory.binomial 1 ⟨p, hp0.le, hp1.le⟩)) r =
      ∑ j ∈ Finset.range (r + 1), (Nat.stirlingSecond r j : ℝ) *
        ((-1 : ℝ) ^ (j + 1) * ((j - 1).factorial : ℝ) * p ^ j / (1 - α ^ j)) := by
  rw [countCumulant_backwardStationaryLaw_binomial_one hα0 hα1 hp0 hp1 hr, Finset.range_eq_Ico,
    Finset.sum_eq_sum_Ico_succ_bot (Nat.succ_pos r), stirlingSecond_of_one_le_zero hr,
    Nat.cast_zero, zero_mul, zero_add]
  rfl

/-- Explicit first cumulant `κ_1` of the stationary `Bernoulli(p)` INAR(1) law
(Section 4, line 823). -/
theorem countCumulant_backwardStationaryLaw_binomial_one_one {α p : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hp0 : 0 < p) (hp1 : p < 1) :
    countCumulant (backwardStationaryLaw α (ProbabilityTheory.binomial 1 ⟨p, hp0.le, hp1.le⟩)) 1 =
      p / (1 - α) := by
  rw [countCumulant_backwardStationaryLaw_binomial_one hα0 hα1 hp0 hp1 le_rfl]
  norm_num [Finset.Icc_self, Nat.stirlingSecond]

/-- Explicit second cumulant `κ_2` of the stationary `Bernoulli(p)` INAR(1) law
(Section 4, line 826). -/
theorem countCumulant_backwardStationaryLaw_binomial_one_two {α p : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hp0 : 0 < p) (hp1 : p < 1) :
    countCumulant (backwardStationaryLaw α (ProbabilityTheory.binomial 1 ⟨p, hp0.le, hp1.le⟩)) 2 =
      -(p ^ 2 / (1 - α ^ 2)) + p / (1 - α) := by
  rw [countCumulant_backwardStationaryLaw_binomial_one hα0 hα1 hp0 hp1 (by decide),
    show Finset.Icc 1 2 = {1, 2} by decide, Finset.sum_pair (by decide)]
  norm_num [Nat.stirlingSecond]; ring

/-- Explicit third cumulant `κ_3` of the stationary `Bernoulli(p)` INAR(1) law
(Section 4, line 829). -/
theorem countCumulant_backwardStationaryLaw_binomial_one_three {α p : ℝ} (hα0 : 0 < α)
    (hα1 : α < 1) (hp0 : 0 < p) (hp1 : p < 1) :
    countCumulant (backwardStationaryLaw α (ProbabilityTheory.binomial 1 ⟨p, hp0.le, hp1.le⟩)) 3 =
      2 * (p ^ 3 / (1 - α ^ 3)) - 3 * (p ^ 2 / (1 - α ^ 2)) + p / (1 - α) := by
  rw [countCumulant_backwardStationaryLaw_binomial_one hα0 hα1 hp0 hp1 (by decide),
    show Finset.Icc 1 3 = insert 1 {2, 3} by decide,
    Finset.sum_insert (by decide), Finset.sum_pair (by decide)]
  norm_num [Nat.stirlingSecond]; ring

/-- Explicit fourth cumulant `κ_4` of the stationary `Bernoulli(p)` INAR(1) law
(Section 4, line 834). -/
theorem countCumulant_backwardStationaryLaw_binomial_one_four {α p : ℝ} (hα0 : 0 < α)
    (hα1 : α < 1) (hp0 : 0 < p) (hp1 : p < 1) :
    countCumulant (backwardStationaryLaw α (ProbabilityTheory.binomial 1 ⟨p, hp0.le, hp1.le⟩)) 4 =
      -6 * (p ^ 4 / (1 - α ^ 4)) + 12 * (p ^ 3 / (1 - α ^ 3)) -
        7 * (p ^ 2 / (1 - α ^ 2)) + p / (1 - α) := by
  rw [countCumulant_backwardStationaryLaw_binomial_one hα0 hα1 hp0 hp1 (by decide),
    show Finset.Icc 1 4 = insert 1 (insert 2 {3, 4}) by decide,
    Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_pair (by decide)]
  norm_num [Nat.stirlingSecond]; ring

end BernoulliModel

end Papers.arxiv_2103_10471

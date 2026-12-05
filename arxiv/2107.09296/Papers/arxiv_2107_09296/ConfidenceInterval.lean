module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eitan Greenshtein, Ya'acov Ritov,
   "Generalized maximum likelihood estimation of the mean of parameters of mixtures, with
   applications to sampling", arXiv:2107.09296, https://arxiv.org/abs/2107.09296. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2107_09296.Defs
public import PaperLib.Statistics.GoodnessOfFit.PearsonChiSquared

import PaperLib.Probability.CentralLimitTheorem.PolyaSlutsky
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.MeasureTheory.Measure.Portmanteau
import Mathlib.Probability.Moments.Variance
import TauCeti.Probability.Distributions.Multinomial.Moments

/-!
# Confidence Interval for $\eta_G$ (`arXiv:2107.09296`, Section 5)

This module formalizes Section 5 of Eitan Greenshtein and Ya'acov Ritov, *Generalized maximum
likelihood estimation of the mean of parameters of mixtures, with applications to sampling*
(`arXiv:2107.09296`), under standard Lean axioms.

Given a discrete cell variable with finitely many outcomes indexed by `ι`, observed cell counts
`N : ι → ℕ` summing to `n`, and cell probability kernel `cellProb : ι → Θ → ℝ`, the multinomial
Wilks likelihood ratio statistic
$$2 \left( \sum_j N_j \log \hat{p}_j - \sum_j N_j \log p_G^j \right)$$
converges in distribution to $\chi^2_{|\iota| - 1}$ under the multinomial law
`multinomialMeasure n p_G`. Inverting this test yields the convex confidence region `gammaAlpha`
of mixing distributions, and minimizing/maximizing the affine functional `etaFunctional η` over
`gammaAlpha` produces an asymptotically conservative level-$(1 - \alpha)$ confidence interval
$[\eta^L, \eta^U]$ for $\eta_G = E_G[\eta(\theta)]$.

## Main Definitions and Results

* `empProp`, `cellLogLik`, `multinomialWilksStat`: empirical cell proportions, multinomial
  log-likelihood, and the Wilks multinomial $G$-test statistic.
* `multinomialWilksStat_eq_two_mul_sum_log_div` and `multinomialWilksStat_nonneg`: log-ratio
  form and non-negativity via Gibbs' inequality.
* `gammaAlpha`, `etaLower`, `etaUpper`: likelihood-ratio confidence set $\Gamma_\alpha$ and
  extreme endpoints $\eta^L, \eta^U$.
* `convexComb_mem_gammaAlpha`: convexity of $\Gamma_\alpha$ (by concavity of $\log$ and
  linearity of mixture cell probabilities).
* `mem_Icc_etaLower_etaUpper_of_mem`: inclusion $\eta^*(G) \in [\eta^L, \eta^U]$ whenever
  $G \in \Gamma_\alpha$ and $\eta$ is bounded.
* `tendstoInDistribution_multinomialWilksStat_multinomialMeasure`: multinomial Wilks' theorem,
  proved from Pearson's chi-squared limit via a third-order Taylor remainder bound and Slutsky's
  theorem.
* `liminf_coverage_ge_of_wilks`: asymptotic conservative $(1 - \alpha)$ coverage guarantee for
  $[\eta^L, \eta^U]$.
-/

public section

namespace Papers.arxiv_2107_09296

open MeasureTheory ProbabilityTheory Filter Set Topology
open TauCeti.Probability Statistics Convexity
open scoped NNReal ENNReal BigOperators

/-! ### Empirical Proportions, Multinomial Log-Likelihood, and Wilks Statistic -/

/-- Empirical cell proportion $\hat{p}_j = N_j / n$ for cell `j` given cell counts `N` and total
sample size `n`. -/
noncomputable def empProp {ι : Type*} (n : ℕ) (N : ι → ℕ) (j : ι) : ℝ :=
  (N j : ℝ) / (n : ℝ)

lemma empProp_def {ι : Type*} (n : ℕ) (N : ι → ℕ) :
    empProp n N = fun j ↦ (N j : ℝ) / (n : ℝ) := by
  rfl

@[simp]
lemma empProp_apply {ι : Type*} (n : ℕ) (N : ι → ℕ) (j : ι) :
    empProp n N j = (N j : ℝ) / (n : ℝ) := by
  rfl

lemma empProp_nonneg {ι : Type*} (n : ℕ) (N : ι → ℕ) (j : ι) :
    0 ≤ empProp n N j := by
  rw [empProp_apply]
  positivity

lemma empProp_pos {ι : Type*} {n : ℕ} {N : ι → ℕ} {j : ι} (hn : n ≠ 0) (hNj : 0 < N j) :
    0 < empProp n N j := by
  rw [empProp_apply]
  exact div_pos (Nat.cast_pos.mpr hNj) (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn))

lemma sum_empProp_eq_one {ι : Type*} [Fintype ι] {n : ℕ} {N : ι → ℕ}
    (hn : n ≠ 0) (hN : ∑ j, N j = n) :
    ∑ j, empProp n N j = 1 := by
  simp_rw [empProp_apply]
  rw [← Finset.sum_div]
  have hcast : (∑ j, (N j : ℝ)) = (n : ℝ) := by exact_mod_cast hN
  rw [hcast, div_self (Nat.cast_ne_zero.mpr hn)]

/-- Multinomial cell log-likelihood $\sum_j N_j \log p_j$. -/
noncomputable def cellLogLik {ι : Type*} [Fintype ι] (N : ι → ℕ) (p : ι → ℝ) : ℝ :=
  ∑ j, (N j : ℝ) * Real.log (p j)

lemma cellLogLik_def {ι : Type*} [Fintype ι] (N : ι → ℕ) :
    cellLogLik N = fun p ↦ ∑ j, (N j : ℝ) * Real.log (p j) := by
  rfl

@[simp]
lemma cellLogLik_apply {ι : Type*} [Fintype ι] (N : ι → ℕ) (p : ι → ℝ) :
    cellLogLik N p = ∑ j, (N j : ℝ) * Real.log (p j) := by
  rfl

/-- Multinomial Wilks likelihood ratio ($G$-test) statistic
$2 \left(\sum_j N_j \log \hat{p}_j - \sum_j N_j \log p_j\right)$. -/
noncomputable def multinomialWilksStat {ι : Type*} [Fintype ι] (n : ℕ) (N : ι → ℕ)
    (p : ι → ℝ) : ℝ :=
  2 * (cellLogLik N (empProp n N) - cellLogLik N p)

lemma multinomialWilksStat_def {ι : Type*} [Fintype ι] (n : ℕ) (N : ι → ℕ) :
    multinomialWilksStat n N = fun p ↦ 2 * (cellLogLik N (empProp n N) - cellLogLik N p) := by
  rfl

@[simp]
lemma multinomialWilksStat_apply {ι : Type*} [Fintype ι] (n : ℕ) (N : ι → ℕ) (p : ι → ℝ) :
    multinomialWilksStat n N p = 2 * (cellLogLik N (empProp n N) - cellLogLik N p) := by
  rfl

/-- On cells with positive observed counts, the multinomial Wilks statistic equals twice the sum
of $N_j \log(\hat{p}_j / p_j)$. -/
theorem multinomialWilksStat_eq_two_mul_sum_log_div {ι : Type*} [Fintype ι]
    {n : ℕ} {N : ι → ℕ} {p : ι → ℝ} (hn : n ≠ 0) (hp : ∀ j, 0 < N j → 0 < p j) :
    multinomialWilksStat n N p =
      2 * ∑ j ∈ Finset.univ.filter (fun j ↦ 0 < N j),
        (N j : ℝ) * Real.log (empProp n N j / p j) := by
  rw [multinomialWilksStat_apply, cellLogLik_apply, cellLogLik_apply, ← Finset.sum_sub_distrib]
  congr 1
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun j ↦ 0 < N j)]
  have hzero :
      ∑ j ∈ Finset.univ.filter (fun j ↦ ¬ 0 < N j),
        ((N j : ℝ) * Real.log (empProp n N j) - (N j : ℝ) * Real.log (p j)) = 0 := by
    refine Finset.sum_eq_zero fun j hj ↦ ?_
    have hNj : N j = 0 := Nat.eq_zero_of_not_pos (Finset.mem_filter.mp hj).2
    simp [hNj]
  rw [hzero, add_zero]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hNj : 0 < N j := (Finset.mem_filter.mp hj).2
  rw [← mul_sub, Real.log_div (empProp_pos hn hNj).ne' (hp j hNj).ne']

/-- Non-negativity of the multinomial Wilks statistic by Gibbs' inequality. -/
theorem multinomialWilksStat_nonneg {ι : Type*} [Fintype ι]
    {n : ℕ} {N : ι → ℕ} {p : ι → ℝ} (hN : ∑ j, N j = n)
    (hp_nn : ∀ j, 0 ≤ p j) (hp_pos : ∀ j, 0 < N j → 0 < p j) (hp_sum : ∑ j, p j ≤ 1) :
    0 ≤ multinomialWilksStat n N p := by
  by_cases hn : n = 0
  · subst hn
    have hNj : ∀ j, N j = 0 := fun j ↦
      Nat.eq_zero_of_le_zero ((Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _)
        (Finset.mem_univ j)).trans hN.le)
    simp [multinomialWilksStat_apply, cellLogLik_apply, hNj]
  · rw [multinomialWilksStat_eq_two_mul_sum_log_div hn hp_pos]
    refine mul_nonneg (by norm_num) ?_
    have hneg :
        ∑ j ∈ Finset.univ.filter (fun j ↦ 0 < N j),
          (N j : ℝ) * Real.log (p j / empProp n N j) ≤ 0 := by
      have hterm : ∀ j ∈ Finset.univ.filter (fun j ↦ 0 < N j),
          (N j : ℝ) * Real.log (p j / empProp n N j) ≤ (n : ℝ) * p j - (N j : ℝ) := by
        intro j hj
        have hNj : 0 < N j := (Finset.mem_filter.mp hj).2
        have hNj_pos : (0 : ℝ) < (N j : ℝ) := Nat.cast_pos.mpr hNj
        have hq_pos : 0 < p j / empProp n N j := div_pos (hp_pos j hNj) (empProp_pos hn hNj)
        have hlog : Real.log (p j / empProp n N j) ≤ p j / empProp n N j - 1 :=
          Real.log_le_sub_one_of_pos hq_pos
        calc
          (N j : ℝ) * Real.log (p j / empProp n N j)
              ≤ (N j : ℝ) * (p j / empProp n N j - 1) :=
                mul_le_mul_of_nonneg_left hlog hNj_pos.le
          _ = (n : ℝ) * p j - (N j : ℝ) := by
                rw [empProp_apply]
                have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn
                field_simp [hNj_pos.ne', hn_ne]
      have hsum_N :
          ∑ j ∈ Finset.univ.filter (fun j ↦ 0 < N j), (N j : ℝ) = (n : ℝ) := by
        have h1 : ∑ j ∈ Finset.univ.filter (fun j ↦ 0 < N j), N j = ∑ j, N j := by
          rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun j ↦ 0 < N j)]
          have h0 : ∑ j ∈ Finset.univ.filter (fun j ↦ ¬ 0 < N j), N j = 0 :=
            Finset.sum_eq_zero fun j hj ↦ Nat.eq_zero_of_not_pos (Finset.mem_filter.mp hj).2
          omega
        exact_mod_cast h1.trans hN
      have hsum_p :
          ∑ j ∈ Finset.univ.filter (fun j ↦ 0 < N j), p j ≤ 1 :=
        (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
          fun j _ _ ↦ hp_nn j).trans hp_sum
      calc
        ∑ j ∈ Finset.univ.filter (fun j ↦ 0 < N j),
            (N j : ℝ) * Real.log (p j / empProp n N j)
            ≤ ∑ j ∈ Finset.univ.filter (fun j ↦ 0 < N j), ((n : ℝ) * p j - (N j : ℝ)) :=
              Finset.sum_le_sum hterm
        _ = (n : ℝ) * (∑ j ∈ Finset.univ.filter (fun j ↦ 0 < N j), p j) -
              ∑ j ∈ Finset.univ.filter (fun j ↦ 0 < N j), (N j : ℝ) := by
              rw [Finset.sum_sub_distrib, Finset.mul_sum]
        _ ≤ (n : ℝ) * 1 - (n : ℝ) := by
              rw [hsum_N]
              exact sub_le_sub_right (mul_le_mul_of_nonneg_left hsum_p (Nat.cast_nonneg n)) _
        _ = 0 := by ring
    have heq :
        ∑ j ∈ Finset.univ.filter (fun j ↦ 0 < N j),
          (N j : ℝ) * Real.log (empProp n N j / p j) =
        -(∑ j ∈ Finset.univ.filter (fun j ↦ 0 < N j),
          (N j : ℝ) * Real.log (p j / empProp n N j)) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hNj : 0 < N j := (Finset.mem_filter.mp hj).2
      rw [Real.log_div (empProp_pos hn hNj).ne' (hp_pos j hNj).ne',
        Real.log_div (hp_pos j hNj).ne' (empProp_pos hn hNj).ne']
      ring
    linarith

/-! ### Confidence Set $\Gamma_\alpha$, Convexity, and Interval Endpoints -/

/-- Likelihood-ratio confidence set $\Gamma_\alpha$ of mixing distributions whose induced cell
probabilities are strictly positive on every observed cell and satisfy the multinomial Wilks
log-likelihood threshold. -/
def gammaAlpha {Θ ι : Type*} [MeasurableSpace Θ] [Fintype ι]
    (cellProb : ι → Θ → ℝ) (n : ℕ) (N : ι → ℕ) (c : ℝ) :
    Set (ProbabilityMeasure Θ) :=
  {G | (∀ j, 0 < N j → 0 < mixingDensity cellProb G j) ∧
    cellLogLik N (empProp n N) - c / 2 ≤
      cellLogLik N (fun j ↦ mixingDensity cellProb G j)}

lemma gammaAlpha_def {Θ ι : Type*} [MeasurableSpace Θ] [Fintype ι]
    (cellProb : ι → Θ → ℝ) (n : ℕ) (N : ι → ℕ) (c : ℝ) :
    gammaAlpha cellProb n N c =
      {G | (∀ j, 0 < N j → 0 < mixingDensity cellProb G j) ∧
        cellLogLik N (empProp n N) - c / 2 ≤
          cellLogLik N (fun j ↦ mixingDensity cellProb G j)} := by
  rfl

@[simp]
lemma mem_gammaAlpha_iff {Θ ι : Type*} [MeasurableSpace Θ] [Fintype ι]
    {cellProb : ι → Θ → ℝ} {n : ℕ} {N : ι → ℕ} {c : ℝ} {G : ProbabilityMeasure Θ} :
    G ∈ gammaAlpha cellProb n N c ↔
      (∀ j, 0 < N j → 0 < mixingDensity cellProb G j) ∧
      cellLogLik N (empProp n N) - c / 2 ≤
        cellLogLik N (fun j ↦ mixingDensity cellProb G j) := by
  rfl

/-- Membership in `gammaAlpha` is equivalent to positivity on observed cells together with the
multinomial Wilks statistic being at most the critical value `c`. -/
theorem mem_gammaAlpha_iff_wilks_le {Θ ι : Type*} [MeasurableSpace Θ] [Fintype ι]
    {cellProb : ι → Θ → ℝ} {n : ℕ} {N : ι → ℕ} {c : ℝ} {G : ProbabilityMeasure Θ} :
    G ∈ gammaAlpha cellProb n N c ↔
      (∀ j, 0 < N j → 0 < mixingDensity cellProb G j) ∧
      multinomialWilksStat n N (fun j ↦ mixingDensity cellProb G j) ≤ c := by
  rw [mem_gammaAlpha_iff, multinomialWilksStat_apply]
  constructor <;> rintro ⟨hpos, hineq⟩ <;> exact ⟨hpos, by linarith⟩

/-- Lower endpoint $\eta^L = \inf_{G \in \Gamma} \eta^*(G)$ of the confidence interval. -/
noncomputable def etaLower {Θ : Type*} [MeasurableSpace Θ]
    (η : Θ → ℝ) (Γ : Set (ProbabilityMeasure Θ)) : ℝ :=
  sInf (etaFunctional η '' Γ)

lemma etaLower_def {Θ : Type*} [MeasurableSpace Θ]
    (η : Θ → ℝ) (Γ : Set (ProbabilityMeasure Θ)) :
    etaLower η Γ = sInf (etaFunctional η '' Γ) := by
  rfl

/-- Upper endpoint $\eta^U = \sup_{G \in \Gamma} \eta^*(G)$ of the confidence interval. -/
noncomputable def etaUpper {Θ : Type*} [MeasurableSpace Θ]
    (η : Θ → ℝ) (Γ : Set (ProbabilityMeasure Θ)) : ℝ :=
  sSup (etaFunctional η '' Γ)

lemma etaUpper_def {Θ : Type*} [MeasurableSpace Θ]
    (η : Θ → ℝ) (Γ : Set (ProbabilityMeasure Θ)) :
    etaUpper η Γ = sSup (etaFunctional η '' Γ) := by
  rfl

/-- Convexity of the likelihood-ratio confidence set $\Gamma_\alpha$: any convex combination of
two mixing distributions in $\Gamma_\alpha$ (for which the cell probability kernels are integrable)
again lies in $\Gamma_\alpha$. -/
theorem convexComb_mem_gammaAlpha {Θ ι : Type*} [MeasurableSpace Θ] [Fintype ι]
    {cellProb : ι → Θ → ℝ} {n : ℕ} {N : ι → ℕ} {c : ℝ}
    {G₁ G₂ : ProbabilityMeasure Θ} {a b : ℝ≥0∞} (hab : a + b = 1)
    (h₁_int : ∀ j, Integrable (cellProb j) (G₁ : Measure Θ))
    (h₂_int : ∀ j, Integrable (cellProb j) (G₂ : Measure Θ))
    (h₁ : G₁ ∈ gammaAlpha cellProb n N c)
    (h₂ : G₂ ∈ gammaAlpha cellProb n N c) :
    G₁.convexComb hab G₂ ∈ gammaAlpha cellProb n N c := by
  have ha_ne : a ≠ ∞ := by
    intro ha
    have : (∞ : ℝ≥0∞) + b = 1 := ha ▸ hab
    simp at this
  have hb_ne : b ≠ ∞ := by
    intro hb
    have : a + (∞ : ℝ≥0∞) = 1 := hb ▸ hab
    simp at this
  have hab_real : a.toReal + b.toReal = 1 := by
    rw [← ENNReal.toReal_add ha_ne hb_ne, hab, ENNReal.toReal_one]
  have ha_nn : 0 ≤ a.toReal := ENNReal.toReal_nonneg
  have hb_nn : 0 ≤ b.toReal := ENNReal.toReal_nonneg
  rw [mem_gammaAlpha_iff] at h₁ h₂ ⊢
  refine ⟨?_, ?_⟩
  · intro j hNj
    rw [mixingDensity_convexComb hab (h₁_int j) (h₂_int j)]
    have hp₁ : 0 < mixingDensity cellProb G₁ j := h₁.1 j hNj
    have hp₂ : 0 < mixingDensity cellProb G₂ j := h₂.1 j hNj
    by_cases ha0 : a.toReal = 0
    · have hb1 : b.toReal = 1 := by linarith
      rw [ha0, hb1]
      linarith
    · have ha_pos : 0 < a.toReal := lt_of_le_of_ne ha_nn (Ne.symm ha0)
      nlinarith
  · have hconc :
        a.toReal * cellLogLik N (fun j ↦ mixingDensity cellProb G₁ j) +
        b.toReal * cellLogLik N (fun j ↦ mixingDensity cellProb G₂ j) ≤
          cellLogLik N (fun j ↦ mixingDensity cellProb (G₁.convexComb hab G₂) j) := by
      simp_rw [cellLogLik_apply, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun j _ ↦ ?_
      by_cases hNj : N j = 0
      · simp [hNj]
      · have hNj_pos : 0 < N j := Nat.pos_of_ne_zero hNj
        rw [mixingDensity_convexComb hab (h₁_int j) (h₂_int j)]
        have hlog := strictConcaveOn_log_Ioi.concaveOn.2
          (show mixingDensity cellProb G₁ j ∈ Set.Ioi 0 from h₁.1 j hNj_pos)
          (show mixingDensity cellProb G₂ j ∈ Set.Ioi 0 from h₂.1 j hNj_pos)
          ha_nn hb_nn hab_real
        simp only [smul_eq_mul] at hlog
        have hmul := mul_le_mul_of_nonneg_left hlog (Nat.cast_nonneg (N j))
        linarith
    calc
      cellLogLik N (empProp n N) - c / 2
          = a.toReal * (cellLogLik N (empProp n N) - c / 2) +
            b.toReal * (cellLogLik N (empProp n N) - c / 2) := by
              rw [← add_mul, hab_real, one_mul]
      _ ≤ a.toReal * cellLogLik N (fun j ↦ mixingDensity cellProb G₁ j) +
          b.toReal * cellLogLik N (fun j ↦ mixingDensity cellProb G₂ j) :=
            add_le_add (mul_le_mul_of_nonneg_left h₁.2 ha_nn)
              (mul_le_mul_of_nonneg_left h₂.2 hb_nn)
      _ ≤ cellLogLik N (fun j ↦ mixingDensity cellProb (G₁.convexComb hab G₂) j) := hconc

/-- Exact coverage inclusion: if `G ∈ Γ` and `η` is uniformly bounded, then `η^*(G)` lies in
`[etaLower η Γ, etaUpper η Γ]`. -/
theorem mem_Icc_etaLower_etaUpper_of_mem {Θ : Type*} [MeasurableSpace Θ]
    {η : Θ → ℝ} {Γ : Set (ProbabilityMeasure Θ)} {G : ProbabilityMeasure Θ}
    (hG : G ∈ Γ) (hη_bdd : ∃ M : ℝ, ∀ θ, |η θ| ≤ M) :
    etaLower η Γ ≤ etaFunctional η G ∧ etaFunctional η G ≤ etaUpper η Γ := by
  obtain ⟨M, hM⟩ := hη_bdd
  have hbound : ∀ H : ProbabilityMeasure Θ, |etaFunctional η H| ≤ M := fun H ↦ by
    rw [etaFunctional_apply, ← Real.norm_eq_abs]
    have hnorm := norm_integral_le_of_norm_le_const (μ := (H : Measure Θ)) (f := η) (C := M)
      (ae_of_all _ fun θ ↦ by simpa only [Real.norm_eq_abs] using hM θ)
    simpa [probReal_univ] using hnorm
  have hbelow : BddBelow (etaFunctional η '' Γ) :=
    ⟨-M, by rintro _ ⟨H, _, rfl⟩; exact (abs_le.mp (hbound H)).1⟩
  have habove : BddAbove (etaFunctional η '' Γ) :=
    ⟨M, by rintro _ ⟨H, _, rfl⟩; exact (abs_le.mp (hbound H)).2⟩
  exact ⟨csInf_le hbelow ⟨G, hG, rfl⟩, le_csSup habove ⟨G, hG, rfl⟩⟩

/-! ### Multinomial Wilks' Theorem -/

/-- Elementary third-order Taylor bound for the scalar Wilks discrepancy function
$g(\delta) = 2(1+\delta)\log(1+\delta) - 2\delta - \delta^2$ on $[-1/2, 1/2]$. -/
private lemma abs_wilksTerm_sub_sq_le {δ : ℝ} (hδ : |δ| ≤ 1 / 2) :
    |2 * (1 + δ) * Real.log (1 + δ) - 2 * δ - δ ^ 2| ≤ |δ| ^ 3 := by
  have hmem : δ ∈ Icc (-1 / 2 : ℝ) (1 / 2) := by
    have := abs_le.mp hδ
    exact ⟨by linarith, by linarith⟩
  have h1_pos : ∀ t ∈ Icc (-1 / 2 : ℝ) (1 / 2), 0 < 1 + t := fun t ht ↦ by linarith [ht.1]
  let u : ℝ → ℝ := fun t ↦ Real.log (1 + t) - t + t ^ 2
  have hu_deriv : ∀ t ∈ Icc (-1 / 2 : ℝ) (1 / 2),
      HasDerivAt u ((1 + t)⁻¹ - 1 + 2 * t) t := fun t ht ↦ by
    have hpos : 0 < 1 + t := h1_pos t ht
    have h1 : HasDerivAt (fun s : ℝ ↦ 1 + s) 1 t := by
      simpa using (hasDerivAt_const t (1 : ℝ)).fun_add (hasDerivAt_id t)
    have hlog : HasDerivAt (fun s : ℝ ↦ Real.log (1 + s)) (1 / (1 + t)) t :=
      h1.log hpos.ne'
    have hsq : HasDerivAt (fun s : ℝ ↦ s ^ 2) (2 * t) t := by
      simpa using hasDerivAt_pow 2 t
    simpa [u, one_div] using (hlog.fun_sub (hasDerivAt_id t)).fun_add hsq
  have hu_nonneg : ∀ t ∈ Icc (-1 / 2 : ℝ) (1 / 2), 0 ≤ u t := by
    intro t ht
    rcases le_total 0 t with ht0 | ht0
    · have hmono : MonotoneOn u (Icc 0 (1 / 2)) := by
        refine monotoneOn_of_deriv_nonneg (convex_Icc 0 (1 / 2)) ?_ ?_ ?_
        · intro x hx
          exact (hu_deriv x ⟨by linarith [hx.1], hx.2⟩).continuousAt.continuousWithinAt
        · intro x hx
          rw [interior_Icc] at hx
          exact (hu_deriv x ⟨by linarith [hx.1], hx.2.le⟩).differentiableAt.differentiableWithinAt
        · intro x hx
          rw [interior_Icc] at hx
          have hx_mem : x ∈ Icc (-1 / 2 : ℝ) (1 / 2) := ⟨by linarith [hx.1], hx.2.le⟩
          rw [(hu_deriv x hx_mem).deriv]
          have hpos : 0 < 1 + x := h1_pos x hx_mem
          have hrew : (1 + x)⁻¹ - 1 + 2 * x = x * (2 * x + 1) / (1 + x) := by
            field_simp [hpos.ne']
            ring
          rw [hrew]
          exact div_nonneg (mul_nonneg hx.1.le (by linarith [hx.1])) hpos.le
      have h0 : u 0 = 0 := by simp [u]
      rw [← h0]
      exact hmono ⟨le_rfl, by norm_num⟩ ⟨ht0, ht.2⟩ ht0
    · have hanti : AntitoneOn u (Icc (-1 / 2) 0) := by
        refine antitoneOn_of_deriv_nonpos (convex_Icc (-1 / 2) 0) ?_ ?_ ?_
        · intro x hx
          exact (hu_deriv x ⟨hx.1, by linarith [hx.2]⟩).continuousAt.continuousWithinAt
        · intro x hx
          rw [interior_Icc] at hx
          exact (hu_deriv x ⟨hx.1.le, by linarith [hx.2]⟩).differentiableAt.differentiableWithinAt
        · intro x hx
          rw [interior_Icc] at hx
          have hx_mem : x ∈ Icc (-1 / 2 : ℝ) (1 / 2) := ⟨hx.1.le, by linarith [hx.2]⟩
          rw [(hu_deriv x hx_mem).deriv]
          have hpos : 0 < 1 + x := h1_pos x hx_mem
          have hrew : (1 + x)⁻¹ - 1 + 2 * x = x * (2 * x + 1) / (1 + x) := by
            field_simp [hpos.ne']
            ring
          rw [hrew]
          exact div_nonpos_of_nonpos_of_nonneg
            (mul_nonpos_of_nonpos_of_nonneg hx.2.le (by linarith [hx.1])) hpos.le
      have h0 : u 0 = 0 := by simp [u]
      rw [← h0]
      exact hanti ⟨ht.1, ht0⟩ ⟨by norm_num, le_rfl⟩ ht0
  let g : ℝ → ℝ := fun t ↦ 2 * (1 + t) * Real.log (1 + t) - 2 * t - t ^ 2
  have hg_deriv : ∀ t ∈ Icc (-1 / 2 : ℝ) (1 / 2),
      HasDerivAt g (2 * (Real.log (1 + t) - t)) t := fun t ht ↦ by
    have hpos : 0 < 1 + t := h1_pos t ht
    have h1 : HasDerivAt (fun s : ℝ ↦ 2 * (1 + s)) 2 t := by
      simpa using ((hasDerivAt_const t (1 : ℝ)).fun_add (hasDerivAt_id t)).const_mul (2 : ℝ)
    have hlog : HasDerivAt (fun s : ℝ ↦ Real.log (1 + s)) (1 / (1 + t)) t := by
      have h1' : HasDerivAt (fun s : ℝ ↦ 1 + s) 1 t := by
        simpa using (hasDerivAt_const t (1 : ℝ)).fun_add (hasDerivAt_id t)
      exact h1'.log hpos.ne'
    have hprod := h1.fun_mul hlog
    have h2t : HasDerivAt (fun s : ℝ ↦ 2 * s) 2 t := by
      simpa using (hasDerivAt_id t).const_mul (2 : ℝ)
    have hsq : HasDerivAt (fun s : ℝ ↦ s ^ 2) (2 * t) t := by
      simpa using hasDerivAt_pow 2 t
    have hsub := (hprod.fun_sub h2t).fun_sub hsq
    convert hsub using 1
    field_simp [hpos.ne']
    ring
  have hg_anti : AntitoneOn g (Icc (-1 / 2) (1 / 2)) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc (-1 / 2) (1 / 2)) ?_ ?_ ?_
    · intro x hx
      exact (hg_deriv x hx).continuousAt.continuousWithinAt
    · intro x hx
      rw [interior_Icc] at hx
      exact (hg_deriv x ⟨hx.1.le, hx.2.le⟩).differentiableAt.differentiableWithinAt
    · intro x hx
      rw [interior_Icc] at hx
      have hx_mem : x ∈ Icc (-1 / 2 : ℝ) (1 / 2) := ⟨hx.1.le, hx.2.le⟩
      rw [(hg_deriv x hx_mem).deriv]
      have hlog : Real.log (1 + x) ≤ x := by
        simpa using Real.log_le_sub_one_of_pos (h1_pos x hx_mem)
      linarith
  let v : ℝ → ℝ := fun t ↦ g t + (2 / 3 : ℝ) * t ^ 3
  have hv_deriv : ∀ t ∈ Icc (-1 / 2 : ℝ) (1 / 2), HasDerivAt v (2 * u t) t := fun t ht ↦ by
    have hcube : HasDerivAt (fun s : ℝ ↦ (2 / 3 : ℝ) * s ^ 3) (2 * t ^ 2) t := by
      have h3 := (hasDerivAt_pow 3 t).const_mul (2 / 3 : ℝ)
      convert h3 using 1
      ring
    have hadd := (hg_deriv t ht).fun_add hcube
    convert hadd using 1
    dsimp [u]
    ring
  have hv_mono : MonotoneOn v (Icc (-1 / 2) (1 / 2)) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc (-1 / 2) (1 / 2)) ?_ ?_ ?_
    · intro x hx
      exact (hv_deriv x hx).continuousAt.continuousWithinAt
    · intro x hx
      rw [interior_Icc] at hx
      exact (hv_deriv x ⟨hx.1.le, hx.2.le⟩).differentiableAt.differentiableWithinAt
    · intro x hx
      rw [interior_Icc] at hx
      have hx_mem : x ∈ Icc (-1 / 2 : ℝ) (1 / 2) := ⟨hx.1.le, hx.2.le⟩
      rw [(hv_deriv x hx_mem).deriv]
      linarith [hu_nonneg x hx_mem]
  have h0_mem : (0 : ℝ) ∈ Icc (-1 / 2 : ℝ) (1 / 2) := ⟨by norm_num, by norm_num⟩
  have hg0 : g 0 = 0 := by simp [g]
  have hv0 : v 0 = 0 := by simp [v, g]
  change |g δ| ≤ |δ| ^ 3
  rcases le_total 0 δ with hδ0 | hδ0
  · have hg_le : g δ ≤ 0 := by rw [← hg0]; exact hg_anti h0_mem hmem hδ0
    have hv_ge : 0 ≤ v δ := by rw [← hv0]; exact hv_mono h0_mem hmem hδ0
    have hcube : 0 ≤ δ ^ 3 := pow_nonneg hδ0 3
    rw [abs_of_nonpos hg_le, abs_of_nonneg hδ0]
    dsimp [v] at hv_ge
    linarith
  · have hg_ge : 0 ≤ g δ := by rw [← hg0]; exact hg_anti hmem h0_mem hδ0
    have hv_le : v δ ≤ 0 := by rw [← hv0]; exact hv_mono hmem h0_mem hδ0
    have hcube : 0 ≤ (-δ) ^ 3 := pow_nonneg (neg_nonneg.mpr hδ0) 3
    rw [abs_of_nonneg hg_ge, abs_of_nonpos hδ0]
    dsimp [v] at hv_le
    have : (-δ) ^ 3 = -(δ ^ 3) := by ring
    linarith

/-- Total relative cell deviation $\sum_j |N_j / (n p_j) - 1|$ used to control the Wilks–Pearson
approximation error. -/
private noncomputable def relDev {ι : Type*} [Fintype ι] (n : ℕ) (p : ι → ℝ) (N : ι → ℕ) : ℝ :=
  ∑ j, |(N j : ℝ) / ((n : ℝ) * p j) - 1|

private lemma relDev_nonneg {ι : Type*} [Fintype ι] (n : ℕ) (p : ι → ℝ) (N : ι → ℕ) :
    0 ≤ relDev n p N :=
  Finset.sum_nonneg fun _ _ ↦ abs_nonneg _

/-- Deterministic Wilks–Pearson comparison on the event `relDev n p N ≤ 1 / 2`: the difference
between `multinomialWilksStat` and `pearsonChiSquaredStat` is bounded by `relDev * pearson`. -/
private lemma abs_multinomialWilksStat_sub_pearson_le {ι : Type*} [Fintype ι]
    {n : ℕ} {N : ι → ℕ} {p : ι → ℝ} (hn : n ≠ 0) (hN : ∑ j, N j = n)
    (hp : ∀ j, 0 < p j) (hp_sum : ∑ j, p j = 1) (hrel : relDev n p N ≤ 1 / 2) :
    |multinomialWilksStat n N p - pearsonChiSquaredStat n N p| ≤
      relDev n p N * pearsonChiSquaredStat n N p := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
  let δ : ι → ℝ := fun j ↦ (N j : ℝ) / ((n : ℝ) * p j) - 1
  have hδ_le : ∀ j, |δ j| ≤ relDev n p N := fun j ↦
    Finset.single_le_sum (fun i _ ↦ abs_nonneg (δ i)) (Finset.mem_univ j)
  have hδ_half : ∀ j, |δ j| ≤ 1 / 2 := fun j ↦ (hδ_le j).trans hrel
  have hNj_pos : ∀ j, 0 < N j := fun j ↦ by
    have hge : 1 / 2 ≤ (N j : ℝ) / ((n : ℝ) * p j) := by
      have := (abs_le.mp (hδ_half j)).1
      dsimp [δ] at this
      linarith
    have hpos : (0 : ℝ) < (N j : ℝ) / ((n : ℝ) * p j) := by linarith
    have hcast : (0 : ℝ) < (N j : ℝ) := by
      have hnp : 0 < (n : ℝ) * p j := mul_pos hn_pos (hp j)
      exact (div_pos_iff_of_pos_right hnp).mp hpos
    exact Nat.cast_pos.mp hcast
  have hwilks :
      multinomialWilksStat n N p =
        ∑ j, ((n : ℝ) * p j) * (2 * (1 + δ j) * Real.log (1 + δ j)) := by
    rw [multinomialWilksStat_eq_two_mul_sum_log_div hn (fun j _ ↦ hp j)]
    have hfilt : Finset.univ.filter (fun j ↦ 0 < N j) = Finset.univ :=
      Finset.filter_true_of_mem fun j _ ↦ hNj_pos j
    rw [hfilt, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have h1δ : 1 + δ j = (N j : ℝ) / ((n : ℝ) * p j) := by dsimp [δ]; ring
    have hdiv : empProp n N j / p j = 1 + δ j := by
      rw [h1δ, empProp_apply, div_div]
    rw [hdiv, h1δ]
    field_simp [hn_pos.ne', (hp j).ne']
  have hlin : ∑ j, ((n : ℝ) * p j) * (2 * δ j) = 0 := by
    have hterm : ∀ j, ((n : ℝ) * p j) * (2 * δ j) = 2 * ((N j : ℝ) - (n : ℝ) * p j) := fun j ↦ by
      dsimp [δ]
      field_simp [hn_pos.ne', (hp j).ne']
    simp_rw [hterm, ← Finset.mul_sum, Finset.sum_sub_distrib, ← Finset.mul_sum]
    have hN_real : ∑ j, (N j : ℝ) = (n : ℝ) := by exact_mod_cast hN
    rw [hN_real, hp_sum]
    ring
  have hpear :
      pearsonChiSquaredStat n N p = ∑ j, ((n : ℝ) * p j) * (δ j) ^ 2 := by
    rw [pearsonChiSquaredStat_def]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    dsimp [δ]
    field_simp [hn_pos.ne', (hp j).ne']
  have hdiff :
      multinomialWilksStat n N p - pearsonChiSquaredStat n N p =
        ∑ j, ((n : ℝ) * p j) * (2 * (1 + δ j) * Real.log (1 + δ j) - 2 * δ j - (δ j) ^ 2) := by
    rw [hwilks, hpear]
    have : ∑ j, ((n : ℝ) * p j) * (2 * (1 + δ j) * Real.log (1 + δ j)) -
        ∑ j, ((n : ℝ) * p j) * (δ j) ^ 2 =
        (∑ j, ((n : ℝ) * p j) * (2 * (1 + δ j) * Real.log (1 + δ j)) -
          ∑ j, ((n : ℝ) * p j) * (2 * δ j)) -
        ∑ j, ((n : ℝ) * p j) * (δ j) ^ 2 := by
      rw [hlin, sub_zero]
    rw [this, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hdiff]
  calc
    |∑ j, ((n : ℝ) * p j) * (2 * (1 + δ j) * Real.log (1 + δ j) - 2 * δ j - (δ j) ^ 2)|
        ≤ ∑ j, |((n : ℝ) * p j) *
            (2 * (1 + δ j) * Real.log (1 + δ j) - 2 * δ j - (δ j) ^ 2)| :=
          Finset.abs_sum_le_sum_abs _ _
    _ = ∑ j, ((n : ℝ) * p j) *
          |2 * (1 + δ j) * Real.log (1 + δ j) - 2 * δ j - (δ j) ^ 2| := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [abs_mul, abs_of_pos (mul_pos hn_pos (hp j))]
    _ ≤ ∑ j, ((n : ℝ) * p j) * |δ j| ^ 3 :=
          Finset.sum_le_sum fun j _ ↦
            mul_le_mul_of_nonneg_left (abs_wilksTerm_sub_sq_le (hδ_half j))
              (mul_pos hn_pos (hp j)).le
    _ = ∑ j, |δ j| * (((n : ℝ) * p j) * (δ j) ^ 2) := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          have h3 : |δ j| ^ 3 = |δ j| * (δ j) ^ 2 := by
            rw [pow_succ', sq_abs]
          rw [h3]
          ring
    _ ≤ ∑ j, relDev n p N * (((n : ℝ) * p j) * (δ j) ^ 2) :=
          Finset.sum_le_sum fun j _ ↦
            mul_le_mul_of_nonneg_right (hδ_le j)
              (mul_nonneg (mul_pos hn_pos (hp j)).le (sq_nonneg _))
    _ = relDev n p N * pearsonChiSquaredStat n N p := by
          rw [← Finset.mul_sum, hpear]

private lemma measurable_natCast_apply {ι : Type*} (j : ι) :
    Measurable (fun N : ι → ℕ ↦ (N j : ℝ)) :=
  measurable_from_top.comp (measurable_pi_apply j)

private lemma measurable_multinomialWilksStat {ι : Type*} [Fintype ι] (n : ℕ) (p : ι → ℝ) :
    Measurable (fun N : ι → ℕ ↦ multinomialWilksStat n N p) := by
  have h1 : Measurable (fun N : ι → ℕ ↦ cellLogLik N (empProp n N)) := by
    simp_rw [cellLogLik_apply, empProp_apply]
    refine Finset.measurable_sum Finset.univ fun j _ ↦ ?_
    exact (measurable_natCast_apply j).mul
      (Real.measurable_log.comp ((measurable_natCast_apply j).div_const _))
  have h2 : Measurable (fun N : ι → ℕ ↦ cellLogLik N p) := by
    simp_rw [cellLogLik_apply]
    refine Finset.measurable_sum Finset.univ fun j _ ↦ ?_
    exact (measurable_natCast_apply j).mul measurable_const
  have hdiff : Measurable (fun N : ι → ℕ ↦ cellLogLik N (empProp n N) - cellLogLik N p) :=
    continuous_sub.measurable.comp (h1.prodMk h2)
  exact (continuous_const_mul (2 : ℝ)).measurable.comp hdiff

private lemma measurable_relDev {ι : Type*} [Fintype ι] (n : ℕ) (p : ι → ℝ) :
    Measurable (fun N : ι → ℕ ↦ relDev n p N) := by
  simp_rw [relDev]
  refine Finset.measurable_sum Finset.univ fun j _ ↦ ?_
  exact continuous_abs.measurable.comp
    (((measurable_natCast_apply j).div_const _).sub measurable_const)

private lemma tendsto_measureReal_coord_relDev_ge {ι : Type*} [Fintype ι]
    (p : StdSimplex ℝ≥0 ι) (hp : ∀ j, 0 < p.weights j) (j : ι) {δ : ℝ} (hδ : 0 < δ) :
    Tendsto
      (fun n : ℕ ↦
        (multinomialMeasure n p).real
          {N : ι → ℕ | δ ≤ |(N j : ℝ) / ((n : ℝ) * (p.weights j : ℝ)) - 1|})
      atTop (𝓝 0) := by
  have hpj : 0 < (p.weights j : ℝ) := NNReal.coe_pos.mpr (hp j)
  have hbound :
      ∀ᶠ n : ℕ in atTop,
        (multinomialMeasure n p).real
          {N : ι → ℕ | δ ≤ |(N j : ℝ) / ((n : ℝ) * (p.weights j : ℝ)) - 1|} ≤
        1 / (δ ^ 2 * (p.weights j : ℝ) * (n : ℝ)) := by
    filter_upwards [eventually_ge_atTop 1] with n hn1
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (by omega))
    have hnp_pos : 0 < (n : ℝ) * (p.weights j : ℝ) := mul_pos hn_pos hpj
    let _ : IsProbabilityMeasure (multinomialMeasure n p) :=
      isProbabilityMeasure_multinomialMeasure n p
    let X : (ι → ℕ) → ℝ := fun N ↦ (N j : ℝ)
    have hX_memLp : MemLp X 2 (multinomialMeasure n p) := by
      rw [memLp_two_iff_integrable_sq (measurable_natCast_apply j).aestronglyMeasurable]
      exact integrable_multinomialMeasure (fun N ↦ (X N) ^ 2) n p
    have hmean : (multinomialMeasure n p)[X] = (n : ℝ) * (p.weights j : ℝ) :=
      integral_cast_apply_multinomialMeasure n p j
    have hvar : Var[X; multinomialMeasure n p] =
        (n : ℝ) * ((p.weights j : ℝ) - (p.weights j : ℝ) * (p.weights j : ℝ)) := by
      have hcov := covariance_cast_apply_multinomialMeasure n p j j
      simp only [↓reduceIte] at hcov
      rw [covariance_self (measurable_natCast_apply j).aemeasurable] at hcov
      exact hcov
    have hset :
        {N : ι → ℕ | δ ≤ |(N j : ℝ) / ((n : ℝ) * (p.weights j : ℝ)) - 1|} =
        {N : ι → ℕ | δ * ((n : ℝ) * (p.weights j : ℝ)) ≤
          |X N - (multinomialMeasure n p)[X]|} := by
      ext N
      simp only [Set.mem_ofPred_eq, hmean, X]
      have hrew : |(N j : ℝ) / ((n : ℝ) * (p.weights j : ℝ)) - 1| =
          |(N j : ℝ) - (n : ℝ) * (p.weights j : ℝ)| / ((n : ℝ) * (p.weights j : ℝ)) := by
        have hfrac : (N j : ℝ) / ((n : ℝ) * (p.weights j : ℝ)) - 1 =
            ((N j : ℝ) - (n : ℝ) * (p.weights j : ℝ)) / ((n : ℝ) * (p.weights j : ℝ)) := by
          rw [sub_div, div_self hnp_pos.ne']
        rw [hfrac, abs_div, abs_of_pos hnp_pos]
      rw [hrew, le_div_iff₀ hnp_pos]
    rw [hset]
    have hcheb := ProbabilityTheory.meas_ge_le_variance_div_sq hX_memLp
      (mul_pos hδ hnp_pos)
    have hvar_nn : 0 ≤ Var[X; multinomialMeasure n p] /
        (δ * ((n : ℝ) * (p.weights j : ℝ))) ^ 2 :=
      div_nonneg (variance_nonneg X (multinomialMeasure n p)) (sq_nonneg _)
    have hreal :
        (multinomialMeasure n p).real
          {N : ι → ℕ | δ * ((n : ℝ) * (p.weights j : ℝ)) ≤
            |X N - (multinomialMeasure n p)[X]|} ≤
        Var[X; multinomialMeasure n p] / (δ * ((n : ℝ) * (p.weights j : ℝ))) ^ 2 := by
      rw [Measure.real, ← ENNReal.toReal_ofReal hvar_nn]
      exact ENNReal.toReal_mono ENNReal.ofReal_ne_top hcheb
    refine hreal.trans ?_
    rw [hvar]
    have hnum_le :
        (n : ℝ) * ((p.weights j : ℝ) - (p.weights j : ℝ) * (p.weights j : ℝ)) ≤
          (n : ℝ) * (p.weights j : ℝ) := by
      nlinarith [sq_nonneg (p.weights j : ℝ)]
    have hden_pos : 0 < (δ * ((n : ℝ) * (p.weights j : ℝ))) ^ 2 :=
      sq_pos_of_pos (mul_pos hδ hnp_pos)
    calc
      (n : ℝ) * ((p.weights j : ℝ) - (p.weights j : ℝ) * (p.weights j : ℝ)) /
          (δ * ((n : ℝ) * (p.weights j : ℝ))) ^ 2
          ≤ (n : ℝ) * (p.weights j : ℝ) / (δ * ((n : ℝ) * (p.weights j : ℝ))) ^ 2 :=
            div_le_div_of_nonneg_right hnum_le hden_pos.le
      _ = 1 / (δ ^ 2 * (p.weights j : ℝ) * (n : ℝ)) := by
            field_simp [hδ.ne', hpj.ne', hn_pos.ne']
  have hlim : Tendsto (fun n : ℕ ↦ 1 / (δ ^ 2 * (p.weights j : ℝ) * (n : ℝ))) atTop (𝓝 0) := by
    have hmul : Tendsto (fun n : ℕ ↦ δ ^ 2 * (p.weights j : ℝ) * (n : ℝ)) atTop atTop :=
      Filter.Tendsto.const_mul_atTop (mul_pos (sq_pos_of_pos hδ) hpj) tendsto_natCast_atTop_atTop
    simpa only [one_div, Function.comp_def] using tendsto_inv_atTop_zero.comp hmul
  exact squeeze_zero' (Eventually.of_forall fun _ ↦ measureReal_nonneg) hbound hlim

private lemma tendsto_measureReal_relDev_ge {ι : Type*} [Fintype ι]
    (p : StdSimplex ℝ≥0 ι) (hp : ∀ j, 0 < p.weights j) {ε : ℝ} (hε : 0 < ε) :
    Tendsto
      (fun n : ℕ ↦
        (multinomialMeasure n p).real
          {N : ι → ℕ | ε ≤ relDev n (fun j ↦ (p.weights j : ℝ)) N})
      atTop (𝓝 0) := by
  have : Nonempty ι := p.nonempty
  have hcard_pos : (0 : ℝ) < (Fintype.card ι : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hδ : 0 < ε / (Fintype.card ι : ℝ) := div_pos hε hcard_pos
  have hle : ∀ n : ℕ,
      (multinomialMeasure n p).real
        {N : ι → ℕ | ε ≤ relDev n (fun j ↦ (p.weights j : ℝ)) N} ≤
      ∑ j : ι, (multinomialMeasure n p).real
        {N : ι → ℕ | ε / (Fintype.card ι : ℝ) ≤
          |(N j : ℝ) / ((n : ℝ) * (p.weights j : ℝ)) - 1|} := fun n ↦ by
    let _ : IsProbabilityMeasure (multinomialMeasure n p) :=
      isProbabilityMeasure_multinomialMeasure n p
    have hsub :
        {N : ι → ℕ | ε ≤ relDev n (fun j ↦ (p.weights j : ℝ)) N} ⊆
        ⋃ j ∈ (Finset.univ : Finset ι),
          {N : ι → ℕ | ε / (Fintype.card ι : ℝ) ≤
            |(N j : ℝ) / ((n : ℝ) * (p.weights j : ℝ)) - 1|} := by
      intro N hN
      simp only [Set.mem_ofPred_eq, Set.mem_iUnion] at hN ⊢
      by_contra! hlt
      have hsum_lt :
          relDev n (fun j ↦ (p.weights j : ℝ)) N <
            ∑ _j : ι, ε / (Fintype.card ι : ℝ) :=
        Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun j hj ↦ hlt j hj
      have hsum_eq : ∑ _j : ι, ε / (Fintype.card ι : ℝ) = ε := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
          mul_div_cancel₀ _ hcard_pos.ne']
      linarith
    exact (measureReal_mono hsub (measure_ne_top _ _)).trans (measureReal_biUnion_finset_le _ _)
  have hsum_tendsto :
      Tendsto
        (fun n : ℕ ↦ ∑ j : ι, (multinomialMeasure n p).real
          {N : ι → ℕ | ε / (Fintype.card ι : ℝ) ≤
            |(N j : ℝ) / ((n : ℝ) * (p.weights j : ℝ)) - 1|})
        atTop (𝓝 0) := by
    have haux : ∀ s : Finset ι,
        Tendsto
          (fun n : ℕ ↦ ∑ j ∈ s, (multinomialMeasure n p).real
            {N : ι → ℕ | ε / (Fintype.card ι : ℝ) ≤
              |(N j : ℝ) / ((n : ℝ) * (p.weights j : ℝ)) - 1|})
          atTop (𝓝 0) := by
      classical
      intro s
      refine Finset.induction_on s ?_ ?_
      · simp
      · intro a s ha ih
        simp_rw [Finset.sum_insert ha]
        simpa using (tendsto_measureReal_coord_relDev_ge p hp a hδ).add ih
    exact haux Finset.univ
  exact squeeze_zero (fun _ ↦ measureReal_nonneg) hle hsum_tendsto

/-- **Multinomial Wilks' theorem**: for any finite cell index type `ι` and strictly positive null
cell probabilities `p : StdSimplex ℝ≥0 ι`, the multinomial Wilks likelihood ratio statistic
`multinomialWilksStat n N (fun j ↦ (p.weights j : ℝ))` under `multinomialMeasure n p` converges in
distribution to `chiSquaredMeasure ((Fintype.card ι : ℝ) - 1)`. -/
theorem tendstoInDistribution_multinomialWilksStat_multinomialMeasure
    {ι : Type*} [Fintype ι] (p : StdSimplex ℝ≥0 ι) (hp : ∀ j, 0 < p.weights j) :
    let _ (n : ℕ) : IsProbabilityMeasure (multinomialMeasure n p) :=
      isProbabilityMeasure_multinomialMeasure n p
    let _ : IsProbabilityMeasure (chiSquaredMeasure ((Fintype.card ι : ℝ) - 1)) :=
      isProbabilityMeasure_chiSquaredMeasure
        (sub_nonneg.mpr (by exact_mod_cast Fintype.card_pos_iff.mpr p.nonempty))
    TendstoInDistribution
      (fun (n : ℕ) (N : ι → ℕ) ↦ multinomialWilksStat n N (fun j ↦ (p.weights j : ℝ)))
      atTop (id : ℝ → ℝ) (fun n ↦ multinomialMeasure n p)
      (chiSquaredMeasure ((Fintype.card ι : ℝ) - 1)) := by
  let _ (n : ℕ) : IsProbabilityMeasure (multinomialMeasure n p) :=
    isProbabilityMeasure_multinomialMeasure n p
  let _ : IsProbabilityMeasure (chiSquaredMeasure ((Fintype.card ι : ℝ) - 1)) :=
    isProbabilityMeasure_chiSquaredMeasure
      (sub_nonneg.mpr (by exact_mod_cast Fintype.card_pos_iff.mpr p.nonempty))
  let pR : ι → ℝ := fun j ↦ (p.weights j : ℝ)
  have hpR_pos : ∀ j, 0 < pR j := fun j ↦ NNReal.coe_pos.mpr (hp j)
  have hpR_sum : ∑ j, pR j = 1 := by
    have hsum : ∑ j, p.weights j = 1 := by simp
    have hcoe : (∑ j, (p.weights j : ℝ)) = 1 := by exact_mod_cast hsum
    exact hcoe
  have hX :
      TendstoInDistribution
        (fun (n : ℕ) (N : ι → ℕ) ↦ pearsonChiSquaredStat n N pR)
        atTop (id : ℝ → ℝ) (fun n ↦ multinomialMeasure n p)
        (chiSquaredMeasure ((Fintype.card ι : ℝ) - 1)) :=
    tendstoInDistribution_pearsonChiSquaredStat_multinomialMeasure p hp
  have hW_prob : ∀ ε : ℝ, 0 < ε →
      Tendsto
        (fun n : ℕ ↦ (multinomialMeasure n p).real {N | ε ≤ dist (relDev n pR N) 0})
        atTop (𝓝 0) := fun ε hε ↦ by
    refine (tendsto_measureReal_relDev_ge p hp hε).congr fun n ↦ ?_
    congr 1
    ext N
    dsimp only [pR]
    simp [abs_of_nonneg (relDev_nonneg n (fun j ↦ (p.weights j : ℝ)) N)]
  have hWX :
      TendstoInDistribution
        (fun (n : ℕ) (N : ι → ℕ) ↦ relDev n pR N * pearsonChiSquaredStat n N pR)
        atTop (fun x : ℝ ↦ (0 : ℝ) * x) (fun n ↦ multinomialMeasure n p)
        (chiSquaredMeasure ((Fintype.card ι : ℝ) - 1)) :=
    hX.continuous_comp_prodMk_of_tendsto_measure_dist_ge (c := (0 : ℝ))
      (g := fun q : ℝ × ℝ ↦ q.2 * q.1) (continuous_snd.mul continuous_fst)
      (fun n ↦ (measurable_relDev n pR).aemeasurable) hW_prob
  have hWX_prob : ∀ ε : ℝ, 0 < ε →
      Tendsto
        (fun n : ℕ ↦
          (multinomialMeasure n p).real
            {N | ε ≤ relDev n pR N * pearsonChiSquaredStat n N pR})
        atTop (𝓝 0) := fun ε hε ↦ by
    have hlimsup :
        atTop.limsup
          (fun n : ℕ ↦
            ((multinomialMeasure n p).map
              (fun N ↦ relDev n pR N * pearsonChiSquaredStat n N pR)) (Ici ε)) ≤
        ((chiSquaredMeasure ((Fintype.card ι : ℝ) - 1)).map (fun x : ℝ ↦ (0 : ℝ) * x))
          (Ici ε) := by
      simpa only [ProbabilityMeasure.coe_mk] using
        ProbabilityMeasure.limsup_measure_closed_le_of_tendsto hWX.tendsto isClosed_Ici
    have hlim0 :
        ((chiSquaredMeasure ((Fintype.card ι : ℝ) - 1)).map (fun x : ℝ ↦ (0 : ℝ) * x))
          (Ici ε) = 0 := by
      rw [Measure.map_apply (continuous_const_mul (0 : ℝ)).measurable measurableSet_Ici]
      have hemp : (fun x : ℝ ↦ (0 : ℝ) * x) ⁻¹' Ici ε = ∅ := by
        ext x
        simp only [Set.mem_preimage, zero_mul, Set.mem_Ici, Set.mem_empty_iff_false, iff_false,
          not_le]
        exact hε
      rw [hemp, measure_empty]
    rw [hlim0] at hlimsup
    have htendsto_enn :
        Tendsto
          (fun n : ℕ ↦
            (multinomialMeasure n p)
              {N | ε ≤ relDev n pR N * pearsonChiSquaredStat n N pR})
          atTop (𝓝 0) := by
      have hmeas_WX : ∀ n : ℕ,
          Measurable (fun N : ι → ℕ ↦ relDev n pR N * pearsonChiSquaredStat n N pR) := fun n ↦ by
        refine (measurable_relDev n pR).mul ?_
        simp_rw [pearsonChiSquaredStat_def]
        refine Finset.measurable_sum Finset.univ fun j _ ↦ ?_
        exact (((measurable_natCast_apply j).sub measurable_const).pow_const 2).div_const _
      have heq :
          (fun n : ℕ ↦
            ((multinomialMeasure n p).map
              (fun N ↦ relDev n pR N * pearsonChiSquaredStat n N pR)) (Ici ε)) =
          (fun n : ℕ ↦
            (multinomialMeasure n p)
              {N | ε ≤ relDev n pR N * pearsonChiSquaredStat n N pR}) := by
        funext n
        rw [Measure.map_apply (hmeas_WX n) measurableSet_Ici]
        rfl
      rw [heq] at hlimsup
      exact tendsto_of_le_liminf_of_limsup_le bot_le hlimsup
    simpa only [Measure.real, Function.comp_def, ENNReal.toReal_zero] using
      (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp htendsto_enn
  refine tendstoInDistribution_of_tendsto_measure_dist_ge hX
    (fun n ↦ (measurable_multinomialWilksStat n pR).aemeasurable) fun ε hε ↦ ?_
  have hle :
      ∀ᶠ n : ℕ in atTop,
        (multinomialMeasure n p).real
          {N | ε ≤ dist (multinomialWilksStat n N pR) (pearsonChiSquaredStat n N pR)} ≤
        (multinomialMeasure n p).real {N | (1 / 2 : ℝ) ≤ relDev n pR N} +
        (multinomialMeasure n p).real
          {N | ε ≤ relDev n pR N * pearsonChiSquaredStat n N pR} := by
    filter_upwards [eventually_ge_atTop 1] with n hn1
    have hn : n ≠ 0 := by omega
    have hsum_compl : (multinomialMeasure n p).real {N | ∑ j, N j ≠ n} = 0 := by
      have h1 : (multinomialMeasure n p) {N | ∑ j, N j = n} = 1 :=
        multinomialMeasure_sum_eq n p
      have h0 : (multinomialMeasure n p) {N | ∑ j, N j ≠ n} = 0 := by
        have hcompl : {N : ι → ℕ | ∑ j, N j ≠ n} = {N : ι → ℕ | ∑ j, N j = n}ᶜ := by
          ext N; simp
        rw [hcompl, prob_compl_eq_zero_iff (by
          exact isClosed_singleton.measurableSet.preimage
            (Finset.measurable_sum Finset.univ fun j _ ↦ measurable_pi_apply j))]
        exact h1
      simp [Measure.real, h0]
    have hsub :
        {N : ι → ℕ | ε ≤ dist (multinomialWilksStat n N pR) (pearsonChiSquaredStat n N pR)} ⊆
        {N : ι → ℕ | ∑ j, N j ≠ n} ∪
        ({N : ι → ℕ | (1 / 2 : ℝ) ≤ relDev n pR N} ∪
          {N : ι → ℕ | ε ≤ relDev n pR N * pearsonChiSquaredStat n N pR}) := by
      intro N hN
      simp only [Set.mem_ofPred_eq, Real.dist_eq, Set.mem_union] at hN ⊢
      by_cases hsum : ∑ j, N j = n
      · right
        by_cases hrel : relDev n pR N ≤ 1 / 2
        · right
          exact hN.trans
            (abs_multinomialWilksStat_sub_pearson_le hn hsum hpR_pos hpR_sum hrel)
        · left
          linarith
      · left
        exact hsum
    calc
      (multinomialMeasure n p).real
          {N | ε ≤ dist (multinomialWilksStat n N pR) (pearsonChiSquaredStat n N pR)}
          ≤ (multinomialMeasure n p).real
              ({N | ∑ j, N j ≠ n} ∪
                ({N | (1 / 2 : ℝ) ≤ relDev n pR N} ∪
                  {N | ε ≤ relDev n pR N * pearsonChiSquaredStat n N pR})) :=
            measureReal_mono hsub
      _ ≤ (multinomialMeasure n p).real {N | ∑ j, N j ≠ n} +
          (multinomialMeasure n p).real
            ({N | (1 / 2 : ℝ) ≤ relDev n pR N} ∪
              {N | ε ≤ relDev n pR N * pearsonChiSquaredStat n N pR}) :=
            measureReal_union_le _ _
      _ ≤ 0 + ((multinomialMeasure n p).real {N | (1 / 2 : ℝ) ≤ relDev n pR N} +
            (multinomialMeasure n p).real
              {N | ε ≤ relDev n pR N * pearsonChiSquaredStat n N pR}) := by
            rw [hsum_compl]
            exact add_le_add le_rfl (measureReal_union_le _ _)
      _ = (multinomialMeasure n p).real {N | (1 / 2 : ℝ) ≤ relDev n pR N} +
          (multinomialMeasure n p).real
            {N | ε ≤ relDev n pR N * pearsonChiSquaredStat n N pR} := zero_add _
  have hsum_lim :
      Tendsto
        (fun n : ℕ ↦
          (multinomialMeasure n p).real {N | (1 / 2 : ℝ) ≤ relDev n pR N} +
          (multinomialMeasure n p).real
            {N | ε ≤ relDev n pR N * pearsonChiSquaredStat n N pR})
        atTop (𝓝 0) := by
    simpa using (tendsto_measureReal_relDev_ge p hp (by norm_num : (0 : ℝ) < 1 / 2)).add
      (hWX_prob ε hε)
  exact squeeze_zero' (Eventually.of_forall fun _ ↦ measureReal_nonneg) hle hsum_lim

/-! ### Asymptotic Conservative Coverage of $[\eta^L, \eta^U]$ -/

/-- Exact asymptotic acceptance probability for the multinomial Wilks statistic at any positive
threshold `c > 0`. -/
theorem tendsto_multinomialMeasure_wilksStat_le
    {ι : Type*} [Fintype ι] (p : StdSimplex ℝ≥0 ι) (hp : ∀ j, 0 < p.weights j)
    {c : ℝ} (hc : 0 < c) :
    Tendsto
      (fun n : ℕ ↦
        multinomialMeasure n p
          {N | multinomialWilksStat n N (fun j ↦ (p.weights j : ℝ)) ≤ c})
      atTop (𝓝 (chiSquaredMeasure ((Fintype.card ι : ℝ) - 1) (Iic c))) := by
  let _ (n : ℕ) : IsProbabilityMeasure (multinomialMeasure n p) :=
    isProbabilityMeasure_multinomialMeasure n p
  let _ : IsProbabilityMeasure (chiSquaredMeasure ((Fintype.card ι : ℝ) - 1)) :=
    isProbabilityMeasure_chiSquaredMeasure
      (sub_nonneg.mpr (by exact_mod_cast Fintype.card_pos_iff.mpr p.nonempty))
  have hwilks := tendstoInDistribution_multinomialWilksStat_multinomialMeasure p hp
  have hnull_sing : chiSquaredMeasure ((Fintype.card ι : ℝ) - 1) {c} = 0 := by
    have hcard_ge : 1 ≤ Fintype.card ι := Fintype.card_pos_iff.mpr p.nonempty
    by_cases h1 : Fintype.card ι = 1
    · rw [h1]
      have h0 : ((1 : ℕ) : ℝ) - 1 = 0 := by norm_num
      rw [h0, chiSquaredMeasure_zero, Measure.dirac_apply' _ (measurableSet_singleton c)]
      simp [hc.ne]
    · have hk_pos : 0 < (Fintype.card ι : ℝ) - 1 := by
        have h2 : 2 ≤ Fintype.card ι := by omega
        have : (2 : ℝ) ≤ (Fintype.card ι : ℝ) := by exact_mod_cast h2
        linarith
      exact chiSquaredMeasure_singleton hk_pos c
  have hnull_fr : chiSquaredMeasure ((Fintype.card ι : ℝ) - 1) (frontier (Iic c)) = 0 :=
    measure_mono_null (frontier_Iic_subset c) hnull_sing
  have hport :=
    ProbabilityMeasure.tendsto_measure_of_null_frontier_of_tendsto' hwilks.tendsto
      (E := Iic c) (by simpa [ProbabilityMeasure.coe_mk] using hnull_fr)
  simp only [ProbabilityMeasure.coe_mk, Measure.map_id] at hport
  refine hport.congr fun n ↦ ?_
  rw [Measure.map_apply (measurable_multinomialWilksStat n _) measurableSet_Iic]
  rfl

/-- **Asymptotic conservative coverage of $[\eta^L, \eta^U]$**: for any mixing distribution `G`
whose induced cell probabilities `p_G` are strictly positive, any uniformly bounded functional
`η`, and any positive critical value `c > 0` with $\chi^2_{|\iota|-1}((-\infty, c]) = 1 - \alpha$,
the asymptotic coverage probability of $[\eta^L, \eta^U]$ is at least $1 - \alpha$. -/
theorem liminf_coverage_ge_of_wilks {Θ ι : Type*} [MeasurableSpace Θ] [Fintype ι]
    (cellProb : ι → Θ → ℝ) (η : Θ → ℝ) (G : ProbabilityMeasure Θ)
    (p_G : StdSimplex ℝ≥0 ι)
    (hp_eq : ∀ j, (p_G.weights j : ℝ) = mixingDensity cellProb G j)
    (hp_pos : ∀ j, 0 < p_G.weights j)
    (hη_bdd : ∃ M : ℝ, ∀ θ, |η θ| ≤ M)
    {c α : ℝ} (hc : 0 < c)
    (hquant : chiSquaredMeasure ((Fintype.card ι : ℝ) - 1) (Iic c) = ENNReal.ofReal (1 - α)) :
    ENNReal.ofReal (1 - α) ≤
      Filter.liminf
        (fun n ↦ multinomialMeasure n p_G
          {N | etaLower η (gammaAlpha cellProb n N c) ≤ etaFunctional η G ∧
            etaFunctional η G ≤ etaUpper η (gammaAlpha cellProb n N c)})
        Filter.atTop := by
  have hsub : ∀ n : ℕ,
      multinomialMeasure n p_G
        {N | multinomialWilksStat n N (fun j ↦ (p_G.weights j : ℝ)) ≤ c} ≤
      multinomialMeasure n p_G
        {N | etaLower η (gammaAlpha cellProb n N c) ≤ etaFunctional η G ∧
          etaFunctional η G ≤ etaUpper η (gammaAlpha cellProb n N c)} := fun n ↦ by
    refine measure_mono fun N hN ↦ ?_
    simp only [Set.mem_ofPred_eq] at hN ⊢
    have hmem : G ∈ gammaAlpha cellProb n N c := by
      rw [mem_gammaAlpha_iff_wilks_le]
      refine ⟨fun j _ ↦ ?_, ?_⟩
      · rw [← hp_eq j]
        exact NNReal.coe_pos.mpr (hp_pos j)
      · simpa only [← hp_eq] using hN
    exact mem_Icc_etaLower_etaUpper_of_mem hmem hη_bdd
  have hlim :
      Tendsto
        (fun n : ℕ ↦
          multinomialMeasure n p_G
            {N | multinomialWilksStat n N (fun j ↦ (p_G.weights j : ℝ)) ≤ c})
        atTop (𝓝 (ENNReal.ofReal (1 - α))) := by
    rw [← hquant]
    exact tendsto_multinomialMeasure_wilksStat_le p_G hp_pos hc
  rw [← hlim.liminf_eq]
  exact Filter.liminf_le_liminf (Eventually.of_forall hsub)

end Papers.arxiv_2107_09296

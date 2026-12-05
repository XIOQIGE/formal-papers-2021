module

/-
Source paper attribution (adapted work):
* Authors: Evan T. R. Rosenman, Santiago Olivella
* Title: Recalibration of Predictive Models as Approximate Probabilistic Updates
* Source: arXiv:2112.06674 (v1), https://arxiv.org/abs/2112.06674
* Copyright: Copyright © 2021 Evan T. R. Rosenman, Santiago Olivella. Retained under CC BY 4.0.
* License: Creative Commons Attribution 4.0 International (CC BY 4.0)
  https://creativecommons.org/licenses/by/4.0/
  https://creativecommons.org/licenses/by/4.0/legalcode
* Disclaimer of warranties: Provided "as-is" without warranty under Section 5 of CC BY 4.0.
* Modification notice: Lean 4 formalization adapted from the arXiv preprint above.
* Non-endorsement: The original authors do not endorse this adaptation.
-/

public import PaperLib.Probability.AntiConcentration.PoissonBinomialCurvature
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Papers.arxiv_2112_06674.ErrorBounds

/-!
# Asymptotic Error Bounds, Exponential Tilting, and Tail Counterexamples (`arXiv:2112.06674v1`)

This module formalizes the asymptotic recalibration theory in Section 3.2 (Theorem 3
`\label{thm:boundsOnError}`) and Appendix D (`\label{sec:prfThm3}`, Equation (8)
`\label{boundOnAlpha}`) of Rosenman and Olivella (`arXiv:2112.06674v1`), together with exact
homogeneous calibration identities, non-vacuity witnesses, and extreme-tail counterexamples.

## Main definitions and results

* `Papers.arxiv_2112_06674.gaussianPDFReal_sq_div_sub_one_mul_add_one`,
  `Papers.arxiv_2112_06674.normalDensityPsi`,
  `Papers.arxiv_2112_06674.normalDensityPsi_sq_div_sub_one_mul_add_one`,
  `Papers.arxiv_2112_06674.bounds_on_error_gaussian_isBigO`:
  the Normal density $\psi(d) = \mathcal{N}(\mu, \sigma^2)(d)$ via Mathlib's
  `ProbabilityTheory.gaussianPDFReal`, the exact Gaussian curvature identity
  $\psi(D)^2 / (\psi(D - 1)\,\psi(D + 1)) - 1 = \exp(1 / \sigma^2) - 1$ in Equation (8)
  (`\label{boundOnAlpha}`, lines 369–373), and its `Asymptotics.IsBigO` decay as
  $\sigma^2 \to \infty$.
* `Papers.arxiv_2112_06674.poissonBinomialMeasure_real_singleton_logitShiftScoreUnit`,
  `Papers.arxiv_2112_06674.poissonBinomialMeasure_ratio_gap_logitShiftScoreUnit`:
  exponential tilting invariance showing that the logit-shifted probability vector
  $\tilde p_i = f(p_i, \alpha)$ tilts Poisson–Binomial point masses by
  $\alpha^{|\mathcal{V}| - d} / Z(\alpha)$ and preserves the consecutive-mass curvature ratio gap
  identically while centering the mean at $\sum_i \tilde p_i = D$.
* `Papers.arxiv_2112_06674.abs_logitShiftScore_sub_posteriorScore_le_div_tilted_var`,
  `Papers.arxiv_2112_06674.bounds_on_error_isBigO_tilted`,
  `Papers.arxiv_2112_06674.bounds_on_error_isBigO_of_var_isBigO`,
  `Papers.arxiv_2112_06674.bounds_on_error_isBigO_of_sum_eq`:
  non-asymptotic and asymptotic forms of Theorem 3 (`\label{thm:boundsOnError}`, lines 202–205)
  proved via Fourier anti-concentration and log-concavity at the tilted mean $D$ without any
  unproved discrete curvature bridge hypothesis.
* `Papers.arxiv_2112_06674.logitShiftScore_eq_posteriorScore_of_const`,
  `Papers.arxiv_2112_06674.bounds_on_error_isBigO_of_const`,
  `Papers.arxiv_2112_06674.isBigO_central_fairCoin_ratio_gap`,
  `Papers.arxiv_2112_06674.heterogeneousCentral_bounds_on_error_witness`:
  exact homogeneous calibration $\tilde p_i = p_i^\star = D / |\iota|$ (including at the
  variance-maximizing point $p_j = 1/2$), central fair-coin curvature decay, and a heterogeneous
  non-vacuity witness on $\mathrm{Fin}(3000)$ with $D = 1500$.
* `Papers.arxiv_2112_06674.not_isBigO_poissonBinomial_ratio_gap_tail`,
  `Papers.arxiv_2112_06674.not_isBigO_logitShiftScore_sub_posteriorScore_tail`,
  `Papers.arxiv_2112_06674.benchmarkParams_joint_theorems`:
  extreme-tail counterexamples at $D_n = 1$ refuting the unguarded discrete-to-Gaussian ratio
  approximation in Equation (8) and the unguarded asymptotic statement of Theorem 3, alongside a
  three-voter heterogeneous benchmark jointly instantiating the paper's sound theorems.
-/

public section

open scoped BigOperators ENNReal NNReal Real unitInterval
open MeasureTheory ProbabilityTheory Set Asymptotics Filter

namespace Papers.arxiv_2112_06674

/-! ### 1. Gaussian density curvature identity Equation (8) -/

section GaussianCurvature

/-- **Exact second-difference ratio identity for the Gaussian density
`ProbabilityTheory.gaussianPDFReal` (Appendix D, Equation (8) `\label{boundOnAlpha}`,
lines 370–371).**
For any mean $\mu \in \mathbb{R}$, positive variance $v \in \mathbb{R}_{\ge 0}$ ($v \ne 0$), and
evaluation point $d \in \mathbb{R}$, the Normal density $\psi(d) = \mathcal{N}(\mu, v)(d)$
satisfies
$$\frac{\psi(d)^2}{\psi(d - 1)\,\psi(d + 1)} = \exp\left(\frac{1}{v}\right).$$ -/
theorem gaussianPDFReal_sq_div_sub_one_mul_add_one (μ : ℝ) {v : ℝ≥0} (hv : v ≠ 0) (d : ℝ) :
    ProbabilityTheory.gaussianPDFReal μ v d ^ 2 /
        (ProbabilityTheory.gaussianPDFReal μ v (d - 1) *
          ProbabilityTheory.gaussianPDFReal μ v (d + 1)) =
      Real.exp (1 / (v : ℝ)) := by
  have hv_pos : (0 : ℝ) < (v : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hv)
  have hc_ne : (√(2 * Real.pi * (v : ℝ)))⁻¹ ≠ 0 :=
    inv_ne_zero (Real.sqrt_ne_zero'.mpr (by positivity))
  simp only [ProbabilityTheory.gaussianPDFReal]
  rw [mul_pow, mul_mul_mul_comm, ← sq ((√(2 * Real.pi * (v : ℝ)))⁻¹),
    mul_div_mul_left _ _ (pow_ne_zero 2 hc_ne), ← Real.exp_nat_mul, Nat.cast_ofNat,
    ← Real.exp_add, ← Real.exp_sub]
  congr 1
  field_simp [hv_pos.ne']
  ring

variable {ι : Type*} [Fintype ι]

/-- The Normal density $\psi(d)$ of $\mathcal{N}(\mu, \sigma^2)$ with mean
$\mu = \sum_{j \in \mathcal{V}} p_j$ and variance
$\sigma^2 = \sum_{j \in \mathcal{V}} p_j (1 - p_j)$ from Appendix D (line 367), defined via
Mathlib's canonical `ProbabilityTheory.gaussianPDFReal`. -/
@[expose] noncomputable def normalDensityPsi (p : ι → unitInterval) (d : ℝ) : ℝ :=
  ProbabilityTheory.gaussianPDFReal (poissonBinomialMean p)
    (Real.toNNReal (ProbabilityTheory.poissonBinomialVar p)) d

/-- Unfolding formula for `normalDensityPsi`. -/
lemma normalDensityPsi_def (p : ι → unitInterval) (d : ℝ) :
    normalDensityPsi p d =
      ProbabilityTheory.gaussianPDFReal (poissonBinomialMean p)
        (Real.toNNReal (ProbabilityTheory.poissonBinomialVar p)) d :=
  rfl

/-- **Equation (8) (`\label{boundOnAlpha}`, Appendix D, lines 370–371): Gaussian density ratio
identity for $\psi(D)^2 / (\psi(D - 1)\,\psi(D + 1)) - 1$.**
For any non-empty index set $\iota$, interior probability vector $p : \iota \to (0, 1)$, and
$d \in \mathbb{R}$:
$$\frac{\psi(d)^2}{\psi(d - 1)\,\psi(d + 1)} - 1 =
\exp\left(\frac{1}{\sum_{j \in \mathcal{V}} p_j (1 - p_j)}\right) - 1.$$ -/
theorem normalDensityPsi_sq_div_sub_one_mul_add_one [Nonempty ι] {p : ι → unitInterval}
    (hp : ∀ j, (p j : ℝ) ∈ Ioo (0 : ℝ) 1) (d : ℝ) :
    normalDensityPsi p d ^ 2 /
        (normalDensityPsi p (d - 1) * normalDensityPsi p (d + 1)) - 1 =
      Real.exp (1 / ProbabilityTheory.poissonBinomialVar p) - 1 := by
  have hvar_pos : 0 < ProbabilityTheory.poissonBinomialVar p := by
    rw [ProbabilityTheory.poissonBinomialVar_pos_iff]
    obtain ⟨j₀⟩ := ‹Nonempty ι›
    exact ⟨j₀, mul_pos (hp j₀).1 (sub_pos.mpr (hp j₀).2)⟩
  have hv_ne : Real.toNNReal (ProbabilityTheory.poissonBinomialVar p) ≠ 0 :=
    (Real.toNNReal_pos.mpr hvar_pos).ne'
  rw [normalDensityPsi_def, normalDensityPsi_def, normalDensityPsi_def,
    gaussianPDFReal_sq_div_sub_one_mul_add_one _ hv_ne d,
    Real.coe_toNNReal _ hvar_pos.le]

/-- Elementary non-asymptotic upper bound $\exp(x) - 1 \le 2 x$ for $0 \le x \le 1/2$, proved from
$1 - x \le \exp(-x)$. -/
theorem exp_sub_one_le_two_mul {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1 / 2) :
    Real.exp x - 1 ≤ 2 * x := by
  have hneg := Real.add_one_le_exp (-x)
  rw [Real.exp_neg] at hneg
  have hexp_pos : 0 < Real.exp x := Real.exp_pos x
  have hexp_ge : 1 ≤ Real.exp x := Real.one_le_exp hx0
  have hmul : (1 - x) * Real.exp x ≤ 1 := by
    have h := mul_le_mul_of_nonneg_right hneg hexp_pos.le
    rw [inv_mul_cancel₀ hexp_pos.ne'] at h
    linarith
  nlinarith

/-- Non-asymptotic linear bound on $\exp(1 / \sigma^2) - 1$ for $\sigma^2 \ge 2$:
$\exp(1 / \sigma^2) - 1 \le 2 / \sigma^2$. -/
theorem exp_one_div_sub_one_le_two_div {v : ℝ} (hv : 2 ≤ v) :
    Real.exp (1 / v) - 1 ≤ 2 / v := by
  have hx0 : 0 ≤ 1 / v := by positivity
  have hx1 : 1 / v ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hv
  have h := exp_sub_one_le_two_mul hx0 hx1
  linarith [show 2 * (1 / v) = 2 / v by ring]

/-- **Asymptotic `IsBigO` bound in Equation (8) (`\label{boundOnAlpha}`, line 371).**
As the variance $v = \sigma^2 \to \infty$ along `Filter.atTop`,
$\exp(1 / v) - 1 = \mathcal{O}(1 / v)$. -/
theorem isBigO_exp_one_div_sub_one_atTop :
    (fun v : ℝ ↦ Real.exp (1 / v) - 1) =O[atTop] (fun v : ℝ ↦ 1 / v) := by
  refine IsBigO.of_bound 2 (eventually_atTop.mpr ⟨2, fun v hv ↦ ?_⟩)
  have hv_pos : 0 < v := by linarith
  have hnonneg : 0 ≤ Real.exp (1 / v) - 1 := by
    linarith [Real.one_le_exp (by positivity : (0 : ℝ) ≤ 1 / v)]
  rw [Real.norm_of_nonneg hnonneg, Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / v)]
  have h := exp_one_div_sub_one_le_two_div hv
  linarith [show 2 * (1 / v) = 2 / v by ring]

/-- **Gaussian-density curvature `IsBigO` bound from Appendix D (`\label{sec:prfThm3}`,
Equation (8) `\label{boundOnAlpha}`, lines 370–372).**
Along any sequence of calibration models indexed by $n$ whose Poisson–Binomial variance
$\sigma_n^2 = \sum_{j \in \mathcal{V}_n} p_{n,j}(1 - p_{n,j})$ tends to $+\infty$, the
Gaussian second-difference ratio gap satisfies
$$\frac{1}{4}\left(\frac{\psi_n(D_n)^2}{\psi_n(D_n - 1)\,\psi_n(D_n + 1)} - 1\right) =
\mathcal{O}\left(\frac{1}{\sum_{j \in \mathcal{V}_n} p_{n,j}(1 - p_{n,j})}\right).$$ -/
theorem bounds_on_error_gaussian_isBigO {ι : ℕ → Type*} [∀ n, Fintype (ι n)]
    [∀ n, Nonempty (ι n)] (p : ∀ n, ι n → unitInterval)
    (hp : ∀ n j, (p n j : ℝ) ∈ Ioo (0 : ℝ) 1) (D : ℕ → ℝ)
    (hvar : Tendsto (fun n ↦ ProbabilityTheory.poissonBinomialVar (p n)) atTop atTop) :
    (fun n ↦
        (1 / 4 : ℝ) *
          (normalDensityPsi (p n) (D n) ^ 2 /
            (normalDensityPsi (p n) (D n - 1) * normalDensityPsi (p n) (D n + 1)) - 1))
      =O[atTop]
      (fun n ↦ 1 / ∑ j : ι n, (p n j : ℝ) * (1 - (p n j : ℝ))) := by
  have heq :
      (fun n ↦
          (1 / 4 : ℝ) *
            (normalDensityPsi (p n) (D n) ^ 2 /
              (normalDensityPsi (p n) (D n - 1) * normalDensityPsi (p n) (D n + 1)) - 1)) =
        fun n ↦ (1 / 4 : ℝ) * (Real.exp (1 / ProbabilityTheory.poissonBinomialVar (p n)) - 1) := by
    funext n
    rw [normalDensityPsi_sq_div_sub_one_mul_add_one (hp n) (D n)]
  have hvar_eq :
      (fun n ↦ 1 / ∑ j : ι n, (p n j : ℝ) * (1 - (p n j : ℝ))) =
        fun n ↦ 1 / ProbabilityTheory.poissonBinomialVar (p n) := by
    funext n
    rw [ProbabilityTheory.poissonBinomialVar_def]
  rw [heq, hvar_eq]
  exact (isBigO_exp_one_div_sub_one_atTop.comp_tendsto hvar).const_mul_left (1 / 4 : ℝ)

end GaussianCurvature

/-! ### 2. Exponential tilting invariance & Theorem 3 -/

section ExponentialTiltingAndTheorem3

variable {ι : Type*} [Fintype ι]

/-- **Exponential tilting formula for Poisson–Binomial singleton masses.**
Replacing $p$ by the logit-shifted probability vector $\tilde p =
\mathrm{logitShiftScoreUnit}\,p\,D$
multiplies the probability of every tally $d \in \mathbb{N}$ by
$$\frac{\alpha^{|\iota| - d}}{\prod_{k \in \iota} (p_k + (1 - p_k)\alpha)},$$
where $\alpha = \mathrm{logitShiftAlpha}\,p\,D$. -/
theorem poissonBinomialMeasure_real_singleton_logitShiftScoreUnit {p : ι → unitInterval}
    (hp : ∀ j, (p j : ℝ) ∈ Ioo (0 : ℝ) 1) {D : ℕ} (hD1 : 1 ≤ D) (hD2 : D < Fintype.card ι)
    (d : ℕ) :
    (TauCeti.Probability.poissonBinomialMeasure (logitShiftScoreUnit p (D : ℝ))).real {d} =
      (logitShiftAlpha (fun j ↦ (p j : ℝ)) (D : ℝ) ^ (Fintype.card ι - d) /
        ∏ k : ι, ((p k : ℝ) + (1 - (p k : ℝ)) * logitShiftAlpha (fun j ↦ (p j : ℝ)) (D : ℝ))) *
        (TauCeti.Probability.poissonBinomialMeasure p).real {d} := by
  classical
  by_cases hd : d ≤ Fintype.card ι
  · let q : ι → unitInterval := logitShiftScoreUnit p (D : ℝ)
    let α : ℝ := logitShiftAlpha (fun j ↦ (p j : ℝ)) (D : ℝ)
    have hα_pos : 0 < α := logitShiftAlpha_pos _ _
    have hterm : ∀ A ∈ (Finset.univ : Finset ι).powersetCard d,
        (TauCeti.Probability.poissonBinomialWeight q A : ℝ) =
          (α ^ (Fintype.card ι - d) /
              ∏ k : ι, ((p k : ℝ) + (1 - (p k : ℝ)) * α)) *
            (TauCeti.Probability.poissonBinomialWeight p A : ℝ) := by
      intro A hA
      have hA_card : A.card = d := (Finset.mem_powersetCard.mp hA).2
      have hAc_card : Aᶜ.card = Fintype.card ι - d := by
        rw [Finset.card_compl, hA_card]
      have hprodA :
          ∏ k ∈ A, (q k : ℝ) =
            (∏ k ∈ A, (p k : ℝ)) / ∏ k ∈ A, ((p k : ℝ) + (1 - (p k : ℝ)) * α) := by
        rw [← Finset.prod_div_distrib]
        refine Finset.prod_congr rfl fun k _ ↦ ?_
        dsimp [q, α]
        rw [coe_logitShiftScoreUnit hp (D : ℝ) k, logitShiftScore_def,
          logitShiftUnit_eq_div (hp k).1.ne']
      have hprodAc :
          ∏ k ∈ Aᶜ, (1 - (q k : ℝ)) =
            ((∏ k ∈ Aᶜ, (1 - (p k : ℝ))) * α ^ (Fintype.card ι - d)) /
              ∏ k ∈ Aᶜ, ((p k : ℝ) + (1 - (p k : ℝ)) * α) := by
        have hstep :
            ∏ k ∈ Aᶜ, (1 - (q k : ℝ)) =
              (∏ k ∈ Aᶜ, ((1 - (p k : ℝ)) * α)) /
                ∏ k ∈ Aᶜ, ((p k : ℝ) + (1 - (p k : ℝ)) * α) := by
          rw [← Finset.prod_div_distrib]
          refine Finset.prod_congr rfl fun k _ ↦ ?_
          dsimp [q, α]
          rw [coe_logitShiftScoreUnit hp (D : ℝ) k, logitShiftScore_def,
            one_sub_logitShiftUnit (hp k).1 (hp k).2 hα_pos.le]
        rw [hstep, Finset.prod_mul_distrib, Finset.prod_const, hAc_card]
      have hdenom :
          (∏ k ∈ A, ((p k : ℝ) + (1 - (p k : ℝ)) * α)) *
              (∏ k ∈ Aᶜ, ((p k : ℝ) + (1 - (p k : ℝ)) * α)) =
            ∏ k : ι, ((p k : ℝ) + (1 - (p k : ℝ)) * α) :=
        Finset.prod_mul_prod_compl A (fun k : ι ↦ (p k : ℝ) + (1 - (p k : ℝ)) * α)
      simp only [TauCeti.Probability.poissonBinomialWeight_def, NNReal.coe_mul, NNReal.coe_prod,
        unitInterval.coe_toNNReal, unitInterval.coe_symm_eq]
      rw [hprodA, hprodAc, div_mul_div_comm, hdenom]
      ring
    rw [TauCeti.Probability.poissonBinomialMeasure_real_singleton,
      TauCeti.Probability.poissonBinomialMeasure_real_singleton,
      Finset.sum_congr rfl hterm, ← Finset.mul_sum]
  · have hpos : 0 < Fintype.card ι :=
      lt_of_lt_of_le (Nat.lt_of_lt_of_le Nat.zero_lt_one hD1) hD2.le
    have hlt : Fintype.card ι < d := by
      rw [← Nat.sub_add_cancel hpos] at hd ⊢
      exact Nat.lt_of_not_le hd
    rw [measureReal_def, measureReal_def,
      TauCeti.Probability.poissonBinomialMeasure_singleton_eq_zero _ hlt,
      TauCeti.Probability.poissonBinomialMeasure_singleton_eq_zero _ hlt,
      ENNReal.toReal_zero, mul_zero]

/-- **Exponential tilting invariance of the consecutive-mass curvature ratio gap.**
Because the tilting factor $\alpha^{|\iota| - d} / Z(\alpha)$ is geometric in $d$, the quadratic
scaling $\alpha^{2(|\iota| - D)} = \alpha^{|\iota| - (D - 1)} \alpha^{|\iota| - (D + 1)}$
cancels identically between numerator and denominator, so the tilted Poisson–Binomial measure
has the exact same consecutive-mass curvature ratio gap as the original measure. -/
theorem poissonBinomialMeasure_ratio_gap_logitShiftScoreUnit {p : ι → unitInterval}
    (hp : ∀ j, (p j : ℝ) ∈ Ioo (0 : ℝ) 1) {D : ℕ} (hD1 : 1 ≤ D) (hD2 : D < Fintype.card ι) :
    (TauCeti.Probability.poissonBinomialMeasure (logitShiftScoreUnit p (D : ℝ))).real {D} ^ 2 /
        ((TauCeti.Probability.poissonBinomialMeasure (logitShiftScoreUnit p (D : ℝ))).real {D - 1} *
          (TauCeti.Probability.poissonBinomialMeasure (logitShiftScoreUnit p (D : ℝ))).real {D +
            1}) - 1 =
      (TauCeti.Probability.poissonBinomialMeasure p).real {D} ^ 2 /
        ((TauCeti.Probability.poissonBinomialMeasure p).real {D - 1} *
          (TauCeti.Probability.poissonBinomialMeasure p).real {D + 1}) - 1 := by
  let α : ℝ := logitShiftAlpha (fun j ↦ (p j : ℝ)) (D : ℝ)
  let Z : ℝ := ∏ k : ι, ((p k : ℝ) + (1 - (p k : ℝ)) * α)
  have hα_pos : 0 < α := logitShiftAlpha_pos _ _
  have hZ_ne : Z ≠ 0 := Finset.prod_ne_zero_iff.mpr fun k _ ↦
    (add_one_sub_mul_pos (hp k).1 (hp k).2 hα_pos.le).ne'
  have hPm_ne : (TauCeti.Probability.poissonBinomialMeasure p).real {D - 1} ≠ 0 :=
    (poissonBinomialMeasure_real_singleton_pos hp (by omega)).ne'
  have hPp_ne : (TauCeti.Probability.poissonBinomialMeasure p).real {D + 1} ≠ 0 :=
    (poissonBinomialMeasure_real_singleton_pos hp (by omega)).ne'
  have h0 := poissonBinomialMeasure_real_singleton_logitShiftScoreUnit hp hD1 hD2 D
  have hm := poissonBinomialMeasure_real_singleton_logitShiftScoreUnit hp hD1 hD2 (D - 1)
  have hp' := poissonBinomialMeasure_real_singleton_logitShiftScoreUnit hp hD1 hD2 (D + 1)
  have hexp :
      (α ^ (Fintype.card ι - D)) ^ 2 =
        α ^ (Fintype.card ι - (D - 1)) * α ^ (Fintype.card ι - (D + 1)) := by
    rw [← pow_mul, ← pow_add]
    congr 1
    omega
  rw [h0, hm, hp']
  dsimp only [α, Z] at hα_pos hZ_ne hexp ⊢
  field_simp [hα_pos.ne', hZ_ne, hPm_ne, hPp_ne]
  have hcomm :
      ∏ x : ι, ((p x : ℝ) + logitShiftAlpha (fun j ↦ (p j : ℝ)) (D : ℝ) * (1 - (p x : ℝ))) =
        ∏ x : ι, ((p x : ℝ) + (1 - (p x : ℝ)) * logitShiftAlpha (fun j ↦ (p j : ℝ)) (D : ℝ)) :=
    Finset.prod_congr rfl fun x _ ↦ by ring
  rw [hcomm]
  linear_combination
    ((TauCeti.Probability.poissonBinomialMeasure p).real {D} ^ 2 * Z ^ 2) * hexp

/-- **Non-asymptotic finite-sample bound on $|\tilde p_i - p_i^\star|$ via tilted variance.**
Combining `abs_logitShiftScore_sub_posteriorScore_le_quarter_mul_ratio_gap`, exponential tilting
invariance (`poissonBinomialMeasure_ratio_gap_logitShiftScoreUnit`), and the Fourier curvature bound
at an integer mean (`ProbabilityTheory.poissonBinomialMeasure_ratio_gap_le_of_sum_eq`), whenever
the tilted variance satisfies $\tilde\sigma^2 \ge 534$,
$$|\tilde p_i - p_i^\star| \le
\frac{400}{3 \sum_{j \in \mathcal{V}} \tilde p_j (1 - \tilde p_j)}.$$ -/
theorem abs_logitShiftScore_sub_posteriorScore_le_div_tilted_var [DecidableEq ι]
    {p : ι → unitInterval} (hp : ∀ j, (p j : ℝ) ∈ Ioo (0 : ℝ) 1) {D : ℕ} (hD1 : 1 ≤ D)
    (hD2 : D < Fintype.card ι)
    (hv : 534 ≤ ProbabilityTheory.poissonBinomialVar (logitShiftScoreUnit p (D : ℝ))) (i : ι) :
    |logitShiftScore (fun j ↦ (p j : ℝ)) (D : ℝ) i - posteriorScore p D i| ≤
      400 / (3 * ProbabilityTheory.poissonBinomialVar (logitShiftScoreUnit p (D : ℝ))) := by
  let p_tilt : ι → unitInterval := logitShiftScoreUnit p (D : ℝ)
  have hp_tilt : ∀ j, (p_tilt j : ℝ) ∈ Ioo (0 : ℝ) 1 := fun j ↦ by
    dsimp [p_tilt]
    rw [coe_logitShiftScoreUnit hp (D : ℝ) j]
    exact logitShiftScore_mem_Ioo hp (D : ℝ) j
  have hsum_tilt : ∑ j : ι, (p_tilt j : ℝ) = (D : ℝ) := by
    have heq : ∑ j : ι, (p_tilt j : ℝ) =
        ∑ j : ι, logitShiftScore (fun k ↦ (p k : ℝ)) (D : ℝ) j :=
      Finset.sum_congr rfl fun j _ ↦ coe_logitShiftScoreUnit hp (D : ℝ) j
    rw [heq]
    exact sum_logitShiftScore hp (by exact_mod_cast hD1) (by exact_mod_cast hD2)
  have hgap_tilt :=
    ProbabilityTheory.poissonBinomialMeasure_ratio_gap_le_of_sum_eq hp_tilt hD1 hD2 hsum_tilt hv
  have hgap :
      (TauCeti.Probability.poissonBinomialMeasure p).real {D} ^ 2 /
          ((TauCeti.Probability.poissonBinomialMeasure p).real {D - 1} *
            (TauCeti.Probability.poissonBinomialMeasure p).real {D + 1}) - 1 ≤
        1600 / (3 * ProbabilityTheory.poissonBinomialVar p_tilt) := by
    rw [← poissonBinomialMeasure_ratio_gap_logitShiftScoreUnit hp hD1 hD2]
    exact hgap_tilt
  have hq := abs_logitShiftScore_sub_posteriorScore_le_quarter_mul_ratio_gap hp hD1 hD2 i
  calc
    |logitShiftScore (fun j ↦ (p j : ℝ)) (D : ℝ) i - posteriorScore p D i|
      ≤ (1 / 4 : ℝ) *
          ((TauCeti.Probability.poissonBinomialMeasure p).real {D} ^ 2 /
            ((TauCeti.Probability.poissonBinomialMeasure p).real {D - 1} *
              (TauCeti.Probability.poissonBinomialMeasure p).real {D + 1}) - 1) := hq
    _ ≤ (1 / 4 : ℝ) * (1600 / (3 * ProbabilityTheory.poissonBinomialVar p_tilt)) :=
        mul_le_mul_of_nonneg_left hgap (by norm_num)
    _ = 400 / (3 * ProbabilityTheory.poissonBinomialVar p_tilt) := by ring

/-- **Theorem 3 (`\label{thm:boundsOnError}`, tilted-variance form, Section 3.2 lines 202–205).**
Along any sequence of calibration models $(\mathcal{V}_n, p_n, D_n, i_n)$ with
$p_{n,j} \in (0, 1)$ and $1 \le D_n < |\mathcal{V}_n|$ whose tilted variance
$\tilde\sigma_n^2 = \sum_{j \in \mathcal{V}_n} \tilde p_{n,j}(1 - \tilde p_{n,j})$ tends to
$+\infty$,
$$\tilde p_{n,i_n} - p_{n,i_n}^\star =
\mathcal{O}\left(\frac{1}{\sum_{j \in \mathcal{V}_n} \tilde p_{n,j}(1 - \tilde p_{n,j})}\right)$$
without any unproved discrete curvature hypothesis. -/
theorem bounds_on_error_isBigO_tilted {ι : ℕ → Type*} [∀ n, Fintype (ι n)]
    [∀ n, DecidableEq (ι n)] (p : ∀ n, ι n → unitInterval)
    (hp : ∀ n j, (p n j : ℝ) ∈ Ioo (0 : ℝ) 1) (D : ℕ → ℕ) (hD1 : ∀ n, 1 ≤ D n)
    (hD2 : ∀ n, D n < Fintype.card (ι n)) (i : ∀ n, ι n)
    (hv_tilt : Tendsto
      (fun n ↦ ProbabilityTheory.poissonBinomialVar (logitShiftScoreUnit (p n) (D n : ℝ)))
      atTop atTop) :
    (fun n ↦
        logitShiftScore (fun j ↦ (p n j : ℝ)) (D n : ℝ) (i n) -
          posteriorScore (p n) (D n) (i n))
      =O[atTop]
      (fun n ↦ 1 / ProbabilityTheory.poissonBinomialVar (logitShiftScoreUnit (p n) (D n : ℝ))) := by
  rcases eventually_atTop.mp (hv_tilt.eventually (eventually_ge_atTop (534 : ℝ))) with ⟨N, hN⟩
  refine IsBigO.of_bound (400 / 3 : ℝ) (eventually_atTop.mpr ⟨N, fun n hn ↦ ?_⟩)
  have hv := hN n hn
  have hv_pos :
      0 < ProbabilityTheory.poissonBinomialVar (logitShiftScoreUnit (p n) (D n : ℝ)) := by
    linarith
  have hle :=
    abs_logitShiftScore_sub_posteriorScore_le_div_tilted_var (hp n) (hD1 n) (hD2 n) hv (i n)
  rw [Real.norm_eq_abs, Real.norm_of_nonneg (one_div_nonneg.mpr hv_pos.le)]
  calc
    |logitShiftScore (fun j ↦ (p n j : ℝ)) (D n : ℝ) (i n) -
        posteriorScore (p n) (D n) (i n)|
      ≤ 400 / (3 * ProbabilityTheory.poissonBinomialVar (logitShiftScoreUnit (p n) (D n : ℝ))) :=
        hle
    _ = (400 / 3 : ℝ) *
          (1 / ProbabilityTheory.poissonBinomialVar (logitShiftScoreUnit (p n) (D n : ℝ))) := by
        ring

/-- **Theorem 3 (`\label{thm:boundsOnError}`, comparable-variance form,
Section 3.2 lines 202–205).**
Whenever the tilted variance $\tilde\sigma_n^2 \to \infty$ and the prior variance satisfies
$\sigma_n^2 = \mathcal{O}(\tilde\sigma_n^2)$,
$$\tilde p_{n,i_n} - p_{n,i_n}^\star =
\mathcal{O}\left(\frac{1}{\sum_{j \in \mathcal{V}_n} p_{n,j}(1 - p_{n,j})}\right).$$ -/
theorem bounds_on_error_isBigO_of_var_isBigO {ι : ℕ → Type*} [∀ n, Fintype (ι n)]
    [∀ n, DecidableEq (ι n)] (p : ∀ n, ι n → unitInterval)
    (hp : ∀ n j, (p n j : ℝ) ∈ Ioo (0 : ℝ) 1) (D : ℕ → ℕ) (hD1 : ∀ n, 1 ≤ D n)
    (hD2 : ∀ n, D n < Fintype.card (ι n)) (i : ∀ n, ι n)
    (hv_tilt : Tendsto
      (fun n ↦ ProbabilityTheory.poissonBinomialVar (logitShiftScoreUnit (p n) (D n : ℝ)))
      atTop atTop)
    (hvar_comp :
      (fun n ↦ ProbabilityTheory.poissonBinomialVar (p n)) =O[atTop]
        (fun n ↦ ProbabilityTheory.poissonBinomialVar (logitShiftScoreUnit (p n) (D n : ℝ)))) :
    (fun n ↦
        logitShiftScore (fun j ↦ (p n j : ℝ)) (D n : ℝ) (i n) -
          posteriorScore (p n) (D n) (i n))
      =O[atTop]
      (fun n ↦ 1 / ∑ j : ι n, (p n j : ℝ) * (1 - (p n j : ℝ))) := by
  have hinv :
      (fun n ↦ 1 / ProbabilityTheory.poissonBinomialVar (logitShiftScoreUnit (p n) (D n : ℝ)))
        =O[atTop]
        (fun n ↦ 1 / ProbabilityTheory.poissonBinomialVar (p n)) := by
    rcases hvar_comp.bound with ⟨C, hC⟩
    rcases eventually_atTop.mp hC with ⟨N, hN⟩
    refine IsBigO.of_bound C (eventually_atTop.mpr ⟨N, fun n hn ↦ ?_⟩)
    have hD1n : 1 ≤ D n := hD1 n
    have hcard_pos : 0 < Fintype.card (ι n) := lt_of_lt_of_le (by omega : 0 < D n) (hD2 n).le
    obtain ⟨j₀⟩ : Nonempty (ι n) := Fintype.card_pos_iff.mp hcard_pos
    have hv_pos : 0 < ProbabilityTheory.poissonBinomialVar (p n) := by
      rw [ProbabilityTheory.poissonBinomialVar_pos_iff]
      exact ⟨j₀, mul_pos (hp n j₀).1 (sub_pos.mpr (hp n j₀).2)⟩
    have hvt_pos :
        0 < ProbabilityTheory.poissonBinomialVar (logitShiftScoreUnit (p n) (D n : ℝ)) := by
      rw [ProbabilityTheory.poissonBinomialVar_pos_iff]
      refine ⟨j₀, ?_⟩
      have hj₀ := coe_logitShiftScoreUnit (hp n) (D n : ℝ) j₀ ▸
        logitShiftScore_mem_Ioo (hp n) (D n : ℝ) j₀
      exact mul_pos hj₀.1 (sub_pos.mpr hj₀.2)
    have hb := hN n hn
    rw [Real.norm_of_nonneg hv_pos.le, Real.norm_of_nonneg hvt_pos.le] at hb
    have hC_pos : 0 < C := by
      by_contra hC_le
      push Not at hC_le
      have : C * ProbabilityTheory.poissonBinomialVar (logitShiftScoreUnit (p n) (D n : ℝ)) ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg hC_le hvt_pos.le
      linarith
    rw [Real.norm_of_nonneg (one_div_nonneg.mpr hvt_pos.le),
      Real.norm_of_nonneg (one_div_nonneg.mpr hv_pos.le),
      one_div_le hvt_pos (by positivity)]
    calc
      1 / (C * (1 / ProbabilityTheory.poissonBinomialVar (p n)))
        = 1 / C * ProbabilityTheory.poissonBinomialVar (p n) := by
          field_simp [hC_pos.ne', hv_pos.ne']
      _ ≤ 1 / C *
            (C * ProbabilityTheory.poissonBinomialVar (logitShiftScoreUnit (p n) (D n : ℝ))) :=
          mul_le_mul_of_nonneg_left hb (by positivity)
      _ = ProbabilityTheory.poissonBinomialVar (logitShiftScoreUnit (p n) (D n : ℝ)) := by
          field_simp [hC_pos.ne']
  have hvar_eq :
      (fun n ↦ 1 / ∑ j : ι n, (p n j : ℝ) * (1 - (p n j : ℝ))) =
        fun n ↦ 1 / ProbabilityTheory.poissonBinomialVar (p n) := by
    funext n
    rw [ProbabilityTheory.poissonBinomialVar_def]
  rw [hvar_eq]
  exact (bounds_on_error_isBigO_tilted p hp D hD1 hD2 i hv_tilt).trans hinv

/-- **Theorem 3 (`\label{thm:boundsOnError}`, calibrated-mean form, Section 3.2 lines 202–205).**
When the prior mean equals the observed tally ($\sum_{j \in \mathcal{V}_n} p_{n,j} = D_n$) and the
Poisson–Binomial variance $\sigma_n^2 = \sum_{j \in \mathcal{V}_n} p_{n,j}(1 - p_{n,j}) \to \infty$,
$$\tilde p_{n,i_n} - p_{n,i_n}^\star =
\mathcal{O}\left(\frac{1}{\sum_{j \in \mathcal{V}_n} p_{n,j}(1 - p_{n,j})}\right)$$
unconditionally. -/
theorem bounds_on_error_isBigO_of_sum_eq {ι : ℕ → Type*} [∀ n, Fintype (ι n)]
    [∀ n, DecidableEq (ι n)] (p : ∀ n, ι n → unitInterval)
    (hp : ∀ n j, (p n j : ℝ) ∈ Ioo (0 : ℝ) 1) (D : ℕ → ℕ) (hD1 : ∀ n, 1 ≤ D n)
    (hD2 : ∀ n, D n < Fintype.card (ι n)) (i : ∀ n, ι n)
    (hsum : ∀ n, ∑ j : ι n, (p n j : ℝ) = (D n : ℝ))
    (hvar : Tendsto (fun n ↦ ProbabilityTheory.poissonBinomialVar (p n)) atTop atTop) :
    (fun n ↦
        logitShiftScore (fun j ↦ (p n j : ℝ)) (D n : ℝ) (i n) -
          posteriorScore (p n) (D n) (i n))
      =O[atTop]
      (fun n ↦ 1 / ∑ j : ι n, (p n j : ℝ) * (1 - (p n j : ℝ))) := by
  have htilt_eq : ∀ n, logitShiftScoreUnit (p n) (D n : ℝ) = p n := by
    intro n
    have hsum1 : logitShiftSum (fun j ↦ (p n j : ℝ)) 1 = (D n : ℝ) := by
      rw [logitShiftSum_def]
      have h1 :
          ∑ j : ι n, logitShiftUnit (p n j : ℝ) 1 = ∑ j : ι n, (p n j : ℝ) :=
        Finset.sum_congr rfl fun j _ ↦ logitShiftUnit_one (hp n j).1.ne'
      rw [h1, hsum n]
    have hα1 : (1 : ℝ) = logitShiftAlpha (fun j ↦ (p n j : ℝ)) (D n : ℝ) :=
      eq_logitShiftAlpha_of_logitShiftSum_eq (hp n)
        (by exact_mod_cast hD1 n) (by exact_mod_cast hD2 n) zero_lt_one hsum1
    funext j
    apply Subtype.ext
    rw [coe_logitShiftScoreUnit (hp n) (D n : ℝ) j, logitShiftScore_def, ← hα1,
      logitShiftUnit_one (hp n j).1.ne']
  have hv_tilt :
      Tendsto
        (fun n ↦ ProbabilityTheory.poissonBinomialVar (logitShiftScoreUnit (p n) (D n : ℝ)))
        atTop atTop := by
    simpa only [htilt_eq] using hvar
  have hvar_comp :
      (fun n ↦ ProbabilityTheory.poissonBinomialVar (p n)) =O[atTop]
        (fun n ↦ ProbabilityTheory.poissonBinomialVar (logitShiftScoreUnit (p n) (D n : ℝ))) := by
    simp only [htilt_eq]
    exact isBigO_refl _ _
  exact bounds_on_error_isBigO_of_var_isBigO p hp D hD1 hD2 i hv_tilt hvar_comp

end ExponentialTiltingAndTheorem3

/-! ### 3. Exact homogeneous calibration, non-vacuity witnesses, and tail counterexamples -/

section HomogeneousWitnessesAndCounterexamples

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- In a homogeneous population where all prior probabilities equal $q \in (0, 1)$ (including the
variance-maximizing fair-coin point $q = 1/2$ discussed after Theorem 3 on line 237), the
logit-shift approximation $\tilde p_i$ and the exact posterior score $p_i^\star$ both equal
$D / |\iota|$, so the approximation error vanishes identically ($\tilde p_i = p_i^\star$). -/
theorem logitShiftScore_eq_posteriorScore_of_const {p : ι → unitInterval} {q : unitInterval}
    (hq : (q : ℝ) ∈ Ioo (0 : ℝ) 1) (hp_const : ∀ j : ι, p j = q) {D : ℕ} (hD1 : 1 ≤ D)
    (hD2 : D < Fintype.card ι) (i : ι) :
    logitShiftScore (fun j ↦ (p j : ℝ)) (D : ℝ) i = posteriorScore p D i ∧
      posteriorScore p D i = (D : ℝ) / (Fintype.card ι : ℝ) := by
  have hp : ∀ j : ι, (p j : ℝ) ∈ Ioo (0 : ℝ) 1 := fun j ↦ by rw [hp_const j]; exact hq
  have hcard_pos : (0 : ℝ) < (Fintype.card ι : ℝ) := Nat.cast_pos.mpr (by omega)
  have hD0_real : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD1
  have hD1_real : (D : ℝ) < (Fintype.card ι : ℝ) := by exact_mod_cast hD2
  have hlogit_const : ∀ j : ι,
      logitShiftScore (fun k ↦ (p k : ℝ)) (D : ℝ) j =
        logitShiftScore (fun k ↦ (p k : ℝ)) (D : ℝ) i := fun j ↦ by
    simp only [logitShiftScore_def, hp_const j, hp_const i]
  have hpost_const : ∀ j : ι, posteriorScore p D j = posteriorScore p D i := fun j ↦ by
    have h1 : (p j : ℝ) ≤ (p i : ℝ) := by rw [hp_const j, hp_const i]
    have h2 : (p i : ℝ) ≤ (p j : ℝ) := by rw [hp_const j, hp_const i]
    exact le_antisymm
      ((posteriorScore_le_posteriorScore_iff hp hD1 hD2 j i).mpr h1)
      ((posteriorScore_le_posteriorScore_iff hp hD1 hD2 i j).mpr h2)
  have hsum_logit := sum_logitShiftScore hp hD0_real hD1_real
  have hsum_post :=
    sum_posteriorScore p D (poissonBinomialMeasure_real_singleton_pos hp hD2.le).ne'
  have hlogit_eq : logitShiftScore (fun k ↦ (p k : ℝ)) (D : ℝ) i =
      (D : ℝ) / (Fintype.card ι : ℝ) := by
    have : ∑ j : ι, logitShiftScore (fun k ↦ (p k : ℝ)) (D : ℝ) j =
        (Fintype.card ι : ℝ) * logitShiftScore (fun k ↦ (p k : ℝ)) (D : ℝ) i := by
      rw [Finset.sum_congr rfl fun j _ ↦ hlogit_const j, Finset.sum_const, Finset.card_univ,
        nsmul_eq_mul]
    rw [this] at hsum_logit
    exact eq_div_of_mul_eq hcard_pos.ne' (by linarith)
  have hpost_eq : posteriorScore p D i = (D : ℝ) / (Fintype.card ι : ℝ) := by
    have : ∑ j : ι, posteriorScore p D j = (Fintype.card ι : ℝ) * posteriorScore p D i := by
      rw [Finset.sum_congr rfl fun j _ ↦ hpost_const j, Finset.sum_const, Finset.card_univ,
        nsmul_eq_mul]
    rw [this] at hsum_post
    exact eq_div_of_mul_eq hcard_pos.ne' (by linarith)
  exact ⟨hlogit_eq.trans hpost_eq.symm, hpost_eq⟩

/-- Unconditional Theorem 3 for any sequence of homogeneous
populations ($p_{n,j} = q_n \in (0, 1)$): the recalibration error vanishes identically and hence is
$\mathcal{O}(1 / \sum_{j \in \mathcal{V}_n} p_{n,j}(1 - p_{n,j}))$ for all
$1 \le D_n < |\iota_n|$. -/
theorem bounds_on_error_isBigO_of_const {ι : ℕ → Type*} [∀ n, Fintype (ι n)]
    [∀ n, DecidableEq (ι n)] (p : ∀ n, ι n → unitInterval) (q : ℕ → unitInterval)
    (hq : ∀ n, (q n : ℝ) ∈ Ioo (0 : ℝ) 1) (hp_const : ∀ n j, p n j = q n)
    (D : ℕ → ℕ) (hD1 : ∀ n, 1 ≤ D n) (hD2 : ∀ n, D n < Fintype.card (ι n))
    (i : ∀ n, ι n) :
    (fun n ↦
        logitShiftScore (fun j ↦ (p n j : ℝ)) (D n : ℝ) (i n) -
          posteriorScore (p n) (D n) (i n))
      =O[atTop]
      (fun n ↦ 1 / ∑ j : ι n, (p n j : ℝ) * (1 - (p n j : ℝ))) := by
  refine IsBigO.of_bound 0 (Filter.Eventually.of_forall fun n ↦ ?_)
  have heq := (logitShiftScore_eq_posteriorScore_of_const (hq n) (hp_const n)
    (hD1 n) (hD2 n) (i n)).1
  simp [heq]

omit [DecidableEq ι] in
/-- Exact Binomial singleton mass formula for `poissonBinomialMeasure` when every trial probability
equals $1/2$: $\mathbb{P}(S = d) = \binom{|\iota|}{d} (1/2)^{|\iota|}$. -/
theorem poissonBinomialMeasure_real_singleton_of_half {p : ι → unitInterval}
    (hp : ∀ j : ι, (p j : ℝ) = 1 / 2) (d : ℕ) :
    (TauCeti.Probability.poissonBinomialMeasure p).real {d} =
      ((Fintype.card ι).choose d : ℝ) * (1 / 2 : ℝ) ^ Fintype.card ι := by
  classical
  rw [TauCeti.Probability.poissonBinomialMeasure_real_singleton]
  have hterm : ∀ A ∈ (Finset.univ : Finset ι).powersetCard d,
      (TauCeti.Probability.poissonBinomialWeight p A : ℝ) =
        (1 / 2 : ℝ) ^ Fintype.card ι := by
    intro A _
    simp only [TauCeti.Probability.poissonBinomialWeight_def, NNReal.coe_mul, NNReal.coe_prod,
      unitInterval.coe_toNNReal, unitInterval.coe_symm_eq]
    have h1 : (∏ k ∈ A, (p k : ℝ)) = (1 / 2 : ℝ) ^ A.card := by
      simp [hp]
    have h2 : (∏ k ∈ Aᶜ, (1 - (p k : ℝ))) = (1 / 2 : ℝ) ^ Aᶜ.card := by
      have hsub : ∀ k ∈ Aᶜ, (1 - (p k : ℝ)) = 1 / 2 := fun k _ ↦ by rw [hp k]; norm_num
      rw [Finset.prod_congr rfl hsub, Finset.prod_const]
    rw [h1, h2, ← pow_add, Finset.card_add_card_compl]
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_powersetCard,
    Finset.card_univ, nsmul_eq_mul]

/-- The fair-coin parameter vector $p_j = 1/2$ on `Fin m`. -/
@[expose] noncomputable def fairCoinParams (m : ℕ) : Fin m → unitInterval :=
  fun _ ↦ ⟨1 / 2, by constructor <;> norm_num⟩

/-- Every coordinate of `fairCoinParams m` equals $1/2$. -/
@[simp]
theorem fairCoinParams_coe (m : ℕ) (j : Fin m) : (fairCoinParams m j : ℝ) = 1 / 2 :=
  rfl

/-- Every coordinate of `fairCoinParams m` lies in $(0, 1)$. -/
theorem fairCoinParams_mem_Ioo (m : ℕ) (j : Fin m) :
    (fairCoinParams m j : ℝ) ∈ Ioo (0 : ℝ) 1 := by
  simp [fairCoinParams]
  norm_num

/-- The Poisson–Binomial variance of `fairCoinParams m` is $m / 4$. -/
theorem poissonBinomialVar_fairCoinParams (m : ℕ) :
    ProbabilityTheory.poissonBinomialVar (fairCoinParams m) = (m : ℝ) / 4 := by
  rw [(poissonBinomialVar_eq_card_div_four_iff (fairCoinParams m)).mpr (fairCoinParams_coe m),
    Fintype.card_fin]

/-- **Central fair-coin discrete curvature decay.**
At the central tally $D_n = n + 1$ of the fair-coin population `fairCoinParams (2 * (n + 1))` on
$\mathrm{Fin}(2n + 2)$, the discrete Poisson–Binomial consecutive-mass ratio gap equals
$\frac{2n + 3}{(n + 1)^2}$ and satisfies
$$\frac{\mathbb{P}(S_n = n + 1)^2}{\mathbb{P}(S_n = n)\,\mathbb{P}(S_n = n + 2)} - 1 =
\mathcal{O}\left(\frac{1}{\sum_{j \in \mathrm{Fin}(2n + 2)} p_{n,j}(1 - p_{n,j})}\right).$$ -/
theorem isBigO_central_fairCoin_ratio_gap :
    (fun n : ℕ ↦
        (TauCeti.Probability.poissonBinomialMeasure (fairCoinParams (2 * (n + 1)))).real
            {n + 1} ^ 2 /
          ((TauCeti.Probability.poissonBinomialMeasure (fairCoinParams (2 * (n + 1)))).real {n} *
            (TauCeti.Probability.poissonBinomialMeasure (fairCoinParams (2 * (n + 1)))).real
              {n + 2}) - 1)
      =O[atTop]
      (fun n : ℕ ↦
        1 / ∑ j : Fin (2 * (n + 1)),
          (fairCoinParams (2 * (n + 1)) j : ℝ) *
            (1 - (fairCoinParams (2 * (n + 1)) j : ℝ))) := by
  refine IsBigO.of_bound (3 / 2 : ℝ) (Filter.Eventually.of_forall fun n ↦ ?_)
  have h0 := poissonBinomialMeasure_real_singleton_of_half
    (fairCoinParams_coe (2 * (n + 1))) n
  have h1 := poissonBinomialMeasure_real_singleton_of_half
    (fairCoinParams_coe (2 * (n + 1))) (n + 1)
  have h2 := poissonBinomialMeasure_real_singleton_of_half
    (fairCoinParams_coe (2 * (n + 1))) (n + 2)
  rw [Fintype.card_fin] at h0 h1 h2
  have hc1_nat := Nat.choose_succ_right_eq (2 * (n + 1)) n
  have hsub1 : 2 * (n + 1) - n = n + 2 := by omega
  rw [hsub1] at hc1_nat
  have hc2_nat := Nat.choose_succ_right_eq (2 * (n + 1)) (n + 1)
  have hsub2 : 2 * (n + 1) - (n + 1) = n + 1 := by omega
  rw [hsub2] at hc2_nat
  have hc1 : (((2 * (n + 1)).choose (n + 1) : ℕ) : ℝ) * ((n : ℝ) + 1) =
      (((2 * (n + 1)).choose n : ℕ) : ℝ) * ((n : ℝ) + 2) := by
    exact_mod_cast hc1_nat
  have hc2 : (((2 * (n + 1)).choose (n + 2) : ℕ) : ℝ) * ((n : ℝ) + 2) =
      (((2 * (n + 1)).choose (n + 1) : ℕ) : ℝ) * ((n : ℝ) + 1) := by
    exact_mod_cast hc2_nat
  have hch0_pos : (0 : ℝ) < (((2 * (n + 1)).choose n : ℕ) : ℝ) :=
    Nat.cast_pos.mpr (Nat.choose_pos (by omega))
  have hch2_pos : (0 : ℝ) < (((2 * (n + 1)).choose (n + 2) : ℕ) : ℝ) :=
    Nat.cast_pos.mpr (Nat.choose_pos (by omega))
  have hpow_pos : (0 : ℝ) < (1 / 2 : ℝ) ^ (2 * (n + 1)) := by positivity
  have hn1_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hn2_pos : (0 : ℝ) < (n : ℝ) + 2 := by positivity
  have hratio :
      (TauCeti.Probability.poissonBinomialMeasure (fairCoinParams (2 * (n + 1)))).real
          {n + 1} ^ 2 /
        ((TauCeti.Probability.poissonBinomialMeasure (fairCoinParams (2 * (n + 1)))).real {n} *
          (TauCeti.Probability.poissonBinomialMeasure (fairCoinParams (2 * (n + 1)))).real
            {n + 2}) - 1 =
        (2 * (n : ℝ) + 3) / ((n : ℝ) + 1) ^ 2 := by
    rw [h0, h1, h2]
    have hprod :
        (((2 * (n + 1)).choose (n + 1) : ℕ) : ℝ) ^ 2 * ((n : ℝ) + 1) ^ 2 =
          (((2 * (n + 1)).choose n : ℕ) : ℝ) *
            (((2 * (n + 1)).choose (n + 2) : ℕ) : ℝ) * ((n : ℝ) + 2) ^ 2 := by
      have hmul := congrArg₂ (· * ·) hc1 hc2.symm
      linarith [hmul]
    field_simp [hch0_pos.ne', hch2_pos.ne', hpow_pos.ne', hn1_pos.ne']
    nlinarith [hprod]
  have hvar :
      (∑ j : Fin (2 * (n + 1)),
        (fairCoinParams (2 * (n + 1)) j : ℝ) *
          (1 - (fairCoinParams (2 * (n + 1)) j : ℝ))) =
        ((n : ℝ) + 1) / 2 := by
    have h := poissonBinomialVar_fairCoinParams (2 * (n + 1))
    rw [ProbabilityTheory.poissonBinomialVar_def, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_add,
      Nat.cast_one] at h
    linarith
  rw [hratio, hvar, Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
  rw [one_div_div, div_le_iff₀ (sq_pos_of_pos hn1_pos)]
  have : (3 / 2 : ℝ) * (2 / ((n : ℝ) + 1)) * ((n : ℝ) + 1) ^ 2 = 3 * ((n : ℝ) + 1) := by
    field_simp [hn1_pos.ne']
  linarith

/-- **Heterogeneous non-vacuity witness for
`abs_logitShiftScore_sub_posteriorScore_le_div_tilted_var`.**
Using `ProbabilityTheory.poissonBinomialCurvature_heterogeneous_witness`, there exists a
non-constant probability profile $p : \mathrm{Fin}(3000) \to (0, 1)$ with mean $D = 1500$ and
tilted variance $\tilde\sigma^2 \ge 534$ satisfying
$$|\tilde p_i - p_i^\star| \le \frac{400}{3\tilde\sigma^2}$$
for every unit $i \in \mathrm{Fin}(3000)$. -/
theorem heterogeneousCentral_bounds_on_error_witness :
    ∃ p : Fin (2 * 1500) → unitInterval,
      (∀ j : Fin (2 * 1500), (p j : ℝ) ∈ Ioo (0 : ℝ) 1) ∧
      (∃ i j : Fin (2 * 1500), (p i : ℝ) ≠ (p j : ℝ)) ∧
      (∑ j : Fin (2 * 1500), (p j : ℝ) = (1500 : ℝ)) ∧
      534 ≤ ProbabilityTheory.poissonBinomialVar
        (logitShiftScoreUnit p ((1500 : ℕ) : ℝ)) ∧
      ∀ i : Fin (2 * 1500),
        |logitShiftScore (fun j ↦ (p j : ℝ)) ((1500 : ℕ) : ℝ) i -
            posteriorScore p 1500 i| ≤
          400 / (3 * ProbabilityTheory.poissonBinomialVar
            (logitShiftScoreUnit p ((1500 : ℕ) : ℝ))) := by
  obtain ⟨p, hp, hhet, hsum, hv, _, _⟩ :=
    ProbabilityTheory.poissonBinomialCurvature_heterogeneous_witness
  have hsum1 : logitShiftSum (fun j ↦ (p j : ℝ)) 1 = ((1500 : ℕ) : ℝ) := by
    rw [logitShiftSum_def]
    have h1 :
        ∑ j : Fin (2 * 1500), logitShiftUnit (p j : ℝ) 1 =
          ∑ j : Fin (2 * 1500), (p j : ℝ) :=
      Finset.sum_congr rfl fun j _ ↦ logitShiftUnit_one (hp j).1.ne'
    rw [h1, hsum]
    norm_num
  have hα1 : (1 : ℝ) = logitShiftAlpha (fun j ↦ (p j : ℝ)) ((1500 : ℕ) : ℝ) :=
    eq_logitShiftAlpha_of_logitShiftSum_eq hp
      (by norm_num : (0 : ℝ) < ((1500 : ℕ) : ℝ))
      (by simp; norm_num : ((1500 : ℕ) : ℝ) < (Fintype.card (Fin (2 * 1500)) : ℝ))
      zero_lt_one hsum1
  have htilt_eq : logitShiftScoreUnit p ((1500 : ℕ) : ℝ) = p := by
    funext j
    apply Subtype.ext
    rw [coe_logitShiftScoreUnit hp ((1500 : ℕ) : ℝ) j, logitShiftScore_def, ← hα1,
      logitShiftUnit_one (hp j).1.ne']
  have hv_tilt :
      534 ≤ ProbabilityTheory.poissonBinomialVar (logitShiftScoreUnit p ((1500 : ℕ) : ℝ)) := by
    rwa [htilt_eq]
  exact ⟨p, hp, hhet, hsum, hv_tilt, fun i ↦
    abs_logitShiftScore_sub_posteriorScore_le_div_tilted_var hp
      (by omega : 1 ≤ 1500) (by simp : 1500 < Fintype.card (Fin (2 * 1500))) hv_tilt i⟩

private lemma nat_choose_two_cast (m : ℕ) :
    (m.choose 2 : ℝ) = (m : ℝ) * ((m : ℝ) - 1) / 2 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.choose_succ_succ, Nat.choose_one_right, Nat.cast_add, ih, Nat.cast_succ]
    ring

/-- **Counterexample to the unguarded discrete-to-Gaussian ratio bound in Appendix D,
Equation (8) (`\label{boundOnAlpha}`, `arXiv:2112.06674v1`, lines 367–373).**
On the homogeneous fair-coin model `fairCoinParams (n + 3)` ($p_{n,j} = 1/2 \in (0, 1)$,
$\sigma_n^2 = (n + 3)/4 \to \infty$) at the tail tally $D_n = 1$, the discrete Poisson–Binomial
consecutive-mass ratio gap equals $\frac{n + 4}{n + 2} \ge 1$ for every $n \in \mathbb{N}$ and
therefore is **not** $\mathcal{O}(1 / \sum_j p_{n,j}(1 - p_{n,j}))$. -/
theorem not_isBigO_poissonBinomial_ratio_gap_tail :
    ¬ ((fun n : ℕ ↦
        (TauCeti.Probability.poissonBinomialMeasure (fairCoinParams (n + 3))).real {1} ^ 2 /
          ((TauCeti.Probability.poissonBinomialMeasure (fairCoinParams (n + 3))).real {0} *
            (TauCeti.Probability.poissonBinomialMeasure (fairCoinParams (n + 3))).real {2}) - 1)
      =O[atTop]
      (fun n : ℕ ↦
        1 / ∑ j : Fin (n + 3),
          (fairCoinParams (n + 3) j : ℝ) * (1 - (fairCoinParams (n + 3) j : ℝ)))) := by
  have hgap_eq : ∀ n : ℕ,
      (TauCeti.Probability.poissonBinomialMeasure (fairCoinParams (n + 3))).real {1} ^ 2 /
        ((TauCeti.Probability.poissonBinomialMeasure (fairCoinParams (n + 3))).real {0} *
          (TauCeti.Probability.poissonBinomialMeasure (fairCoinParams (n + 3))).real {2}) - 1 =
        ((n : ℝ) + 4) / ((n : ℝ) + 2) := by
    intro n
    have h0 := poissonBinomialMeasure_real_singleton_of_half (fairCoinParams_coe (n + 3)) 0
    have h1 := poissonBinomialMeasure_real_singleton_of_half (fairCoinParams_coe (n + 3)) 1
    have h2 := poissonBinomialMeasure_real_singleton_of_half (fairCoinParams_coe (n + 3)) 2
    rw [Fintype.card_fin, Nat.choose_zero_right, Nat.cast_one, one_mul] at h0
    rw [Fintype.card_fin, Nat.choose_one_right, Nat.cast_add, Nat.cast_ofNat] at h1
    rw [Fintype.card_fin, nat_choose_two_cast (n + 3), Nat.cast_add, Nat.cast_ofNat] at h2
    have h2_simp : ((n : ℝ) + 3) * ((n : ℝ) + 3 - 1) / 2 =
        ((n : ℝ) + 3) * ((n : ℝ) + 2) / 2 := by ring
    rw [h2_simp] at h2
    have hpow_pos : (0 : ℝ) < (1 / 2 : ℝ) ^ (n + 3) := by positivity
    have hn2_pos : (0 : ℝ) < (n : ℝ) + 2 := by positivity
    have hn3_pos : (0 : ℝ) < (n : ℝ) + 3 := by positivity
    rw [h0, h1, h2]
    field_simp [hpow_pos.ne', hn2_pos.ne', hn3_pos.ne']
    ring
  intro hbigO
  rcases hbigO.bound with ⟨C, hC⟩
  rcases eventually_atTop.mp hC with ⟨N, hN⟩
  let n := max N (Nat.ceil (4 * |C|) + 1)
  have hnN : N ≤ n := le_max_left _ _
  have hnC : 4 * |C| < (n : ℝ) + 3 := by
    have hceil : 4 * |C| ≤ (Nat.ceil (4 * |C|) : ℝ) := Nat.le_ceil (4 * |C|)
    have hle : (Nat.ceil (4 * |C|) + 1 : ℝ) ≤ (n : ℝ) := by
      exact_mod_cast le_max_right N (Nat.ceil (4 * |C|) + 1)
    linarith
  have hbound := hN n hnN
  have hvar :
      (∑ j : Fin (n + 3),
        (fairCoinParams (n + 3) j : ℝ) * (1 - (fairCoinParams (n + 3) j : ℝ))) =
        ((n : ℝ) + 3) / 4 := by
    have h := poissonBinomialVar_fairCoinParams (n + 3)
    rw [ProbabilityTheory.poissonBinomialVar_def, Nat.cast_add, Nat.cast_ofNat] at h
    exact h
  rw [hgap_eq n, hvar, one_div_div,
    Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)] at hbound
  have hge1 : 1 ≤ ((n : ℝ) + 4) / ((n : ℝ) + 2) := by
    rw [le_div_iff₀ (by positivity)]
    linarith
  have hle_abs : C * (4 / ((n : ℝ) + 3)) ≤ |C| * (4 / ((n : ℝ) + 3)) :=
    mul_le_mul_of_nonneg_right (le_abs_self C) (by positivity)
  have hlt1 : |C| * (4 / ((n : ℝ) + 3)) < 1 := by
    rw [mul_div_assoc', div_lt_iff₀ (by positivity)]
    linarith
  linarith

/-- Heterogeneous probability profile on `Fin (n + 3)` for the tail counterexample to the unguarded
asymptotic statement of Theorem 3:
$p_{n,0} = \frac{n + 1}{n + 2} \in (0, 1)$ and $p_{n,j} = \frac{1}{2} \in (0, 1)$ for $j \ne 0$. -/
noncomputable def tailCounterexampleParams (n : ℕ) (j : Fin (n + 3)) : unitInterval :=
  if j = 0 then
    ⟨((n : ℝ) + 1) / ((n : ℝ) + 2), by
      constructor
      · positivity
      · exact div_le_one_of_le₀ (by linarith) (by positivity)⟩
  else
    ⟨1 / 2, by constructor <;> norm_num⟩

/-- Every coordinate of `tailCounterexampleParams n` lies strictly in $(0, 1)$. -/
theorem tailCounterexampleParams_mem_Ioo (n : ℕ) (j : Fin (n + 3)) :
    (tailCounterexampleParams n j : ℝ) ∈ Ioo (0 : ℝ) 1 := by
  dsimp [tailCounterexampleParams]
  split_ifs
  · refine ⟨by positivity, ?_⟩
    rw [div_lt_iff₀ (by positivity)]
    linarith
  · constructor <;> norm_num

/-- The Poisson–Binomial variance of `tailCounterexampleParams n` is at least $(n + 2) / 4$ and
therefore diverges to $+\infty$ as $n \to \infty$. -/
theorem poissonBinomialVar_tailCounterexampleParams_ge (n : ℕ) :
    ((n : ℝ) + 2) / 4 ≤ ProbabilityTheory.poissonBinomialVar (tailCounterexampleParams n) := by
  rw [ProbabilityTheory.poissonBinomialVar_def,
    ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (0 : Fin (n + 3)))]
  have h0_nonneg :
      0 ≤ (tailCounterexampleParams n 0 : ℝ) * (1 - (tailCounterexampleParams n 0 : ℝ)) :=
    mul_nonneg (tailCounterexampleParams n 0).2.1
      (sub_nonneg.mpr (tailCounterexampleParams n 0).2.2)
  have herase :
      ∑ j ∈ (Finset.univ : Finset (Fin (n + 3))).erase 0,
          (tailCounterexampleParams n j : ℝ) * (1 - (tailCounterexampleParams n j : ℝ)) =
        ((n : ℝ) + 2) / 4 := by
    have hterm : ∀ j ∈ (Finset.univ : Finset (Fin (n + 3))).erase 0,
        (tailCounterexampleParams n j : ℝ) * (1 - (tailCounterexampleParams n j : ℝ)) =
          (1 / 4 : ℝ) := by
      intro j hj
      have hj0 : j ≠ 0 := Finset.ne_of_mem_erase hj
      simp [tailCounterexampleParams, hj0]
      norm_num
    have hsub : n + 3 - 1 = n + 2 := by omega
    rw [Finset.sum_congr rfl hterm, Finset.sum_const,
      Finset.card_erase_of_mem (Finset.mem_univ (0 : Fin (n + 3))), Finset.card_univ,
      Fintype.card_fin, hsub, nsmul_eq_mul, Nat.cast_add, Nat.cast_ofNat]
    ring
  linarith

/-- For unit $i = 0$ at tally $D = 1$, the leave-one-out ratio of `tailCounterexampleParams n` is
$\phi_{n,0} = n + 2$. -/
theorem leaveOneOutRatioPhi_tailCounterexampleParams (n : ℕ) :
    leaveOneOutRatioPhi (tailCounterexampleParams n) 1 0 = (n : ℝ) + 2 := by
  have hleave_half : ∀ j : {j : Fin (n + 3) // j ≠ 0},
      (leaveOneOutParams (tailCounterexampleParams n) 0 j : ℝ) = 1 / 2 := by
    intro j
    simp [tailCounterexampleParams, j.2]
  have hcard : Fintype.card {j : Fin (n + 3) // j ≠ 0} = n + 2 := by
    simp
  have h1 := poissonBinomialMeasure_real_singleton_of_half hleave_half 1
  have h0 := poissonBinomialMeasure_real_singleton_of_half hleave_half 0
  rw [hcard, Nat.choose_one_right, Nat.cast_add, Nat.cast_ofNat] at h1
  rw [hcard, Nat.choose_zero_right, Nat.cast_one, one_mul] at h0
  rw [leaveOneOutRatioPhi_def, Nat.sub_self, h1, h0,
    mul_div_cancel_right₀ _ (by positivity)]

/-- For unit $i = 0$ at tally $D = 1$, the exact posterior score of `tailCounterexampleParams n`
equals $p_{n,0}^\star = \frac{n + 1}{2n + 3}$. -/
theorem posteriorScore_tailCounterexampleParams (n : ℕ) :
    posteriorScore (tailCounterexampleParams n) 1 0 =
      ((n : ℝ) + 1) / (2 * (n : ℝ) + 3) := by
  have hp := tailCounterexampleParams_mem_Ioo n
  have hD1 : 1 ≤ (1 : ℕ) := le_rfl
  have hD2 : (1 : ℕ) ≤ Fintype.card (Fin (n + 3)) := by
    rw [Fintype.card_fin]
    omega
  rw [← logitShiftUnit_leaveOneOutRatioPhi hp hD1 hD2 0,
    leaveOneOutRatioPhi_tailCounterexampleParams n,
    logitShiftUnit_eq_div (hp 0).1.ne']
  have hp0 : (tailCounterexampleParams n 0 : ℝ) = ((n : ℝ) + 1) / ((n : ℝ) + 2) := by
    simp [tailCounterexampleParams]
  rw [hp0]
  have hn1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hn2 : (0 : ℝ) < (n : ℝ) + 2 := by positivity
  have hn3 : (0 : ℝ) < 2 * (n : ℝ) + 3 := by positivity
  have hden : ((n : ℝ) + 1) / ((n : ℝ) + 2) +
      (1 - ((n : ℝ) + 1) / ((n : ℝ) + 2)) * ((n : ℝ) + 2) =
      (2 * (n : ℝ) + 3) / ((n : ℝ) + 2) := by
    field_simp [hn2.ne']
    ring
  rw [hden]
  field_simp [hn2.ne', hn3.ne']

/-- For unit $i = 0$ at tally $D = 1$, the logit-shift score of `tailCounterexampleParams n`
satisfies $\tilde p_{n,0} < 2 / 5$ for every $n \in \mathbb{N}$. -/
theorem logitShiftScore_tailCounterexampleParams_lt (n : ℕ) :
    logitShiftScore (fun j ↦ (tailCounterexampleParams n j : ℝ)) (1 : ℝ) 0 < 2 / 5 := by
  have hp := tailCounterexampleParams_mem_Ioo n
  have hD0 : (0 : ℝ) < (1 : ℝ) := by norm_num
  have hD1 : (1 : ℝ) < (Fintype.card (Fin (n + 3)) : ℝ) := by
    rw [Fintype.card_fin, Nat.cast_add, Nat.cast_ofNat]
    linarith
  let α_star : ℝ := (3 / 2 : ℝ) * ((n : ℝ) + 1)
  have hα_star_pos : 0 < α_star := by positivity
  have hn1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hn2 : (0 : ℝ) < (n : ℝ) + 2 := by positivity
  have h3n5 : (0 : ℝ) < 3 * (n : ℝ) + 5 := by positivity
  have hunit0 :
      logitShiftUnit (tailCounterexampleParams n 0 : ℝ) α_star = 2 / 5 := by
    have hp0 : (tailCounterexampleParams n 0 : ℝ) = ((n : ℝ) + 1) / ((n : ℝ) + 2) := by
      simp [tailCounterexampleParams]
    rw [hp0, logitShiftUnit_def]
    dsimp [α_star]
    field_simp [hn1.ne', hn2.ne']
    ring
  have hsum_gt :
      (1 : ℝ) < logitShiftSum (fun j ↦ (tailCounterexampleParams n j : ℝ)) α_star := by
    rw [logitShiftSum_def,
      ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (0 : Fin (n + 3))), hunit0]
    have herase :
        ∑ j ∈ (Finset.univ : Finset (Fin (n + 3))).erase 0,
            logitShiftUnit (tailCounterexampleParams n j : ℝ) α_star =
          2 * ((n : ℝ) + 2) / (3 * (n : ℝ) + 5) := by
      have hterm : ∀ j ∈ (Finset.univ : Finset (Fin (n + 3))).erase 0,
          logitShiftUnit (tailCounterexampleParams n j : ℝ) α_star =
            2 / (3 * (n : ℝ) + 5) := by
        intro j hj
        have hj0 : j ≠ 0 := Finset.ne_of_mem_erase hj
        have hpj : (tailCounterexampleParams n j : ℝ) = 1 / 2 := by
          simp [tailCounterexampleParams, hj0]
        rw [hpj, logitShiftUnit_def]
        dsimp [α_star]
        field_simp [h3n5.ne']
        ring
      have hsub : n + 3 - 1 = n + 2 := by omega
      rw [Finset.sum_congr rfl hterm, Finset.sum_const,
        Finset.card_erase_of_mem (Finset.mem_univ (0 : Fin (n + 3))), Finset.card_univ,
        Fintype.card_fin, hsub, nsmul_eq_mul, Nat.cast_add, Nat.cast_ofNat]
      ring
    rw [herase]
    have : (1 : ℝ) < 2 / 5 + 2 * ((n : ℝ) + 2) / (3 * (n : ℝ) + 5) := by
      rw [← sub_pos]
      have hdiff :
          2 / 5 + 2 * ((n : ℝ) + 2) / (3 * (n : ℝ) + 5) - 1 =
            ((n : ℝ) + 5) / (5 * (3 * (n : ℝ) + 5)) := by
        field_simp [h3n5.ne']
        ring
      rw [hdiff]
      positivity
    exact this
  let α_n := logitShiftAlpha (fun j ↦ (tailCounterexampleParams n j : ℝ)) (1 : ℝ)
  have hα_n_pos : 0 < α_n := logitShiftAlpha_pos _ _
  have hα_n_eq :
      logitShiftSum (fun j ↦ (tailCounterexampleParams n j : ℝ)) α_n = 1 :=
    logitShiftSum_logitShiftAlpha hp hD0 hD1
  have hα_lt : α_star < α_n := by
    by_contra! hle
    have hanti := (antitoneOn_logitShiftSum hp) hα_n_pos.le hα_star_pos.le hle
    linarith
  rw [logitShiftScore_def, ← hunit0]
  exact strictAntiOn_logitShiftUnit_right (hp 0).1 (hp 0).2 hα_star_pos.le hα_n_pos.le hα_lt

/-- **Counterexample to the unguarded asymptotic statement of Theorem 3
(`\label{thm:boundsOnError}`, `arXiv:2112.06674v1`, Section 3.2, lines 202–205).**
On the sequence of calibration models `tailCounterexampleParams n` on $\mathrm{Fin}(n + 3)$ with
observed tally $D_n = 1$, every standing assumption of `arXiv:2112.06674v1` holds
($p_{n,j} \in (0, 1)$, $1 \le D_n < |\mathcal{V}_n|$, and
$\sigma_n^2 = \sum_j p_{n,j}(1 - p_{n,j}) \ge (n + 2)/4 \to \infty$), yet for unit $i = 0$ we have
$|\tilde p_{n,0} - p_{n,0}^\star| > 2 / 45$ for all $n \ge 3$, so
$\tilde p_{n,0} - p_{n,0}^\star \ne \mathcal{O}(1 / \sum_j p_{n,j}(1 - p_{n,j}))$. -/
theorem not_isBigO_logitShiftScore_sub_posteriorScore_tail :
    ¬ ((fun n : ℕ ↦
        logitShiftScore (fun j ↦ (tailCounterexampleParams n j : ℝ)) (1 : ℝ) 0 -
          posteriorScore (tailCounterexampleParams n) 1 0)
      =O[atTop]
      (fun n : ℕ ↦
        1 / ∑ j : Fin (n + 3),
          (tailCounterexampleParams n j : ℝ) *
            (1 - (tailCounterexampleParams n j : ℝ)))) := by
  intro hbigO
  rcases hbigO.bound with ⟨C, hC⟩
  rcases eventually_atTop.mp hC with ⟨N, hN⟩
  let n := max (max N 3) (Nat.ceil (180 * |C|) + 1)
  have hnN : N ≤ n := (le_max_left N 3).trans (le_max_left _ _)
  have hn3 : 3 ≤ n := (le_max_right N 3).trans (le_max_left _ _)
  have hnC : 180 * |C| < (n : ℝ) + 2 := by
    have hceil : 180 * |C| ≤ (Nat.ceil (180 * |C|) : ℝ) := Nat.le_ceil (180 * |C|)
    have hle : (Nat.ceil (180 * |C|) + 1 : ℝ) ≤ (n : ℝ) := by
      exact_mod_cast le_max_right (max N 3) (Nat.ceil (180 * |C|) + 1)
    linarith
  have hbound := hN n hnN
  have hpost := posteriorScore_tailCounterexampleParams n
  have hpost_ge : (4 / 9 : ℝ) ≤ posteriorScore (tailCounterexampleParams n) 1 0 := by
    rw [hpost, le_div_iff₀ (by positivity)]
    have hn3_real : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn3
    linarith
  have hlogit_lt := logitShiftScore_tailCounterexampleParams_lt n
  have hdiff_ge :
      (2 / 45 : ℝ) ≤
        ‖logitShiftScore (fun j ↦ (tailCounterexampleParams n j : ℝ)) (1 : ℝ) 0 -
          posteriorScore (tailCounterexampleParams n) 1 0‖ := by
    rw [Real.norm_eq_abs, abs_sub_comm,
      abs_of_pos (by linarith : 0 < posteriorScore (tailCounterexampleParams n) 1 0 -
        logitShiftScore (fun j ↦ (tailCounterexampleParams n j : ℝ)) (1 : ℝ) 0)]
    linarith
  have hvar_ge := poissonBinomialVar_tailCounterexampleParams_ge n
  rw [ProbabilityTheory.poissonBinomialVar_def] at hvar_ge
  have hinv_le :
      ‖1 / ∑ j : Fin (n + 3),
          (tailCounterexampleParams n j : ℝ) * (1 - (tailCounterexampleParams n j : ℝ))‖ ≤
        4 / ((n : ℝ) + 2) := by
    have hvar_pos : (0 : ℝ) < ((n : ℝ) + 2) / 4 := by positivity
    rw [Real.norm_of_nonneg (one_div_nonneg.mpr (hvar_pos.le.trans hvar_ge))]
    have := one_div_le_one_div_of_le hvar_pos hvar_ge
    rwa [one_div_div] at this
  have hC_upper :
      C * ‖1 / ∑ j : Fin (n + 3),
          (tailCounterexampleParams n j : ℝ) * (1 - (tailCounterexampleParams n j : ℝ))‖ ≤
        |C| * (4 / ((n : ℝ) + 2)) := by
    calc
      C * ‖1 / ∑ j : Fin (n + 3),
            (tailCounterexampleParams n j : ℝ) * (1 - (tailCounterexampleParams n j : ℝ))‖
        ≤ |C| * ‖1 / ∑ j : Fin (n + 3),
            (tailCounterexampleParams n j : ℝ) * (1 - (tailCounterexampleParams n j : ℝ))‖ :=
          mul_le_mul_of_nonneg_right (le_abs_self C) (norm_nonneg _)
      _ ≤ |C| * (4 / ((n : ℝ) + 2)) :=
          mul_le_mul_of_nonneg_left hinv_le (abs_nonneg C)
  have hlt : |C| * (4 / ((n : ℝ) + 2)) < 2 / 45 := by
    rw [mul_div_assoc', div_lt_iff₀ (by positivity)]
    linarith
  linarith

/-- Concrete heterogeneous three-voter probability vector $p = (1/4, 1/2, 3/4)$ on `Fin 3` from the
paper's electoral recalibration domain. -/
noncomputable def benchmarkParams : Fin 3 → unitInterval
  | ⟨0, _⟩ => ⟨1 / 4, by constructor <;> norm_num⟩
  | ⟨1, _⟩ => ⟨1 / 2, by constructor <;> norm_num⟩
  | ⟨2, _⟩ => ⟨3 / 4, by constructor <;> norm_num⟩

/-- Every coordinate of `benchmarkParams` lies strictly in the open interval $(0, 1)$. -/
theorem benchmarkParams_mem_Ioo (j : Fin 3) :
    (benchmarkParams j : ℝ) ∈ Ioo (0 : ℝ) 1 := by
  fin_cases j <;> simp [benchmarkParams] <;> norm_num

/-- On the heterogeneous three-voter benchmark `benchmarkParams` with observed total $D = 2$,
Slater interior feasibility (`slater_condition_optProb`), KL divergence optimality
(`klDiv_bernoulliProdMeasure_le_of_sum_eq`), Theorem 1 (`bounds_on_alpha`), Theorem 2
(`bounds_on_phi`), Inequality (4) (`double_bounds_alpha_and_phi`), strict order preservation
(`logitShiftScore_lt_logitShiftScore_iff` and `posteriorScore_lt_posteriorScore_iff`), and the
finite-sample error bound (`abs_logitShiftScore_sub_posteriorScore_le_quarter_mul_ratio_gap`) are
jointly satisfied. -/
theorem benchmarkParams_joint_theorems :
    (∃ x : Fin 3 → ℝ, (∀ i, x i ∈ Ioo (0 : ℝ) 1) ∧ ∑ i : Fin 3, x i = (2 : ℝ)) ∧
      (∀ x : Fin 3 → unitInterval, ∑ i : Fin 3, (x i : ℝ) = (2 : ℝ) →
        InformationTheory.klDiv
            (Optimization.CrossEntropy.bernoulliProdMeasure
              (logitShiftScoreUnit benchmarkParams (2 : ℝ)))
            (Optimization.CrossEntropy.bernoulliProdMeasure benchmarkParams) ≤
          InformationTheory.klDiv
            (Optimization.CrossEntropy.bernoulliProdMeasure x)
            (Optimization.CrossEntropy.bernoulliProdMeasure benchmarkParams)) ∧
      lowerRatioBound benchmarkParams 2 ≤
        Finset.univ.inf' Finset.univ_nonempty (leaveOneOutRatioPhi benchmarkParams 2) ∧
      Finset.univ.inf' Finset.univ_nonempty (leaveOneOutRatioPhi benchmarkParams 2) ≤
        logitShiftAlpha (fun i : Fin 3 ↦ (benchmarkParams i : ℝ)) (2 : ℝ) ∧
      logitShiftAlpha (fun i : Fin 3 ↦ (benchmarkParams i : ℝ)) (2 : ℝ) ≤
        Finset.univ.sup' Finset.univ_nonempty (leaveOneOutRatioPhi benchmarkParams 2) ∧
      Finset.univ.sup' Finset.univ_nonempty (leaveOneOutRatioPhi benchmarkParams 2) ≤
        upperRatioBound benchmarkParams 2 ∧
      logitShiftScore (fun i : Fin 3 ↦ (benchmarkParams i : ℝ)) (2 : ℝ) 0 <
        logitShiftScore (fun i : Fin 3 ↦ (benchmarkParams i : ℝ)) (2 : ℝ) 1 ∧
      logitShiftScore (fun i : Fin 3 ↦ (benchmarkParams i : ℝ)) (2 : ℝ) 1 <
        logitShiftScore (fun i : Fin 3 ↦ (benchmarkParams i : ℝ)) (2 : ℝ) 2 ∧
      posteriorScore benchmarkParams 2 0 < posteriorScore benchmarkParams 2 1 ∧
      posteriorScore benchmarkParams 2 1 < posteriorScore benchmarkParams 2 2 ∧
      (∀ i : Fin 3,
        |logitShiftScore (fun j : Fin 3 ↦ (benchmarkParams j : ℝ)) (2 : ℝ) i -
            posteriorScore benchmarkParams 2 i| ≤
          (1 / 4 : ℝ) *
            ((TauCeti.Probability.poissonBinomialMeasure benchmarkParams).real {2} ^ 2 /
              ((TauCeti.Probability.poissonBinomialMeasure benchmarkParams).real {1} *
                (TauCeti.Probability.poissonBinomialMeasure benchmarkParams).real {3}) - 1)) := by
  have hp := benchmarkParams_mem_Ioo
  have hD1 : 1 ≤ (2 : ℕ) := by decide
  have hD2 : (2 : ℕ) < Fintype.card (Fin 3) := by simp
  have hD0_real : (0 : ℝ) < (2 : ℝ) := by norm_num
  have hD2_real : (2 : ℝ) < (Fintype.card (Fin 3) : ℝ) := by simp; norm_num
  rcases double_bounds_alpha_and_phi hp hD1 hD2 with ⟨h1, h2, h3, h4⟩
  have hlt01 : (benchmarkParams 0 : ℝ) < (benchmarkParams 1 : ℝ) := by
    simp [benchmarkParams]; norm_num
  have hlt12 : (benchmarkParams 1 : ℝ) < (benchmarkParams 2 : ℝ) := by
    simp [benchmarkParams]; norm_num
  refine ⟨slater_condition_optProb hD0_real hD2_real,
    fun x hx ↦ klDiv_bernoulliProdMeasure_le_of_sum_eq hp hD0_real hD2_real hx,
    h1, h2, h3, h4,
    (logitShiftScore_lt_logitShiftScore_iff hp (2 : ℝ) 0 1).mpr hlt01,
    (logitShiftScore_lt_logitShiftScore_iff hp (2 : ℝ) 1 2).mpr hlt12,
    (posteriorScore_lt_posteriorScore_iff hp hD1 hD2 0 1).mpr hlt01,
    (posteriorScore_lt_posteriorScore_iff hp hD1 hD2 1 2).mpr hlt12,
    fun i ↦ abs_logitShiftScore_sub_posteriorScore_le_quarter_mul_ratio_gap hp hD1 hD2 i⟩

end HomogeneousWitnessesAndCounterexamples

end Papers.arxiv_2112_06674

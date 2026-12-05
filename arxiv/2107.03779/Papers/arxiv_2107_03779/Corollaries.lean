module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Vyacheslav Kungurtsev and Vladimir Shikhman, "Regularized quasi-monotone method for stochastic
optimization", arXiv:2107.03779v1, https://arxiv.org/abs/2107.03779v1. Original paper copyright
(c) 2021 the authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Mathlib.Probability.Distributions.Bernoulli
public import Papers.arxiv_2107_03779.HuberL1Example
public import Papers.arxiv_2107_03779.IIDExecution
public import Papers.arxiv_2107_03779.RateBounds

import PaperLib.Optimization.FirstOrder.BregmanProximal

/-!
# Convergence Corollaries and Concrete Multi-Dimensional Huber Stochastic Realizations

This module establishes the explicit $O((k + 1)^{-1/2})$ and $O(\ln(2k + 3) / (k + 1))$ expected
convergence rate corollaries for the Regularized Quasi-Monotone (RQM) method and instantiates them
on two multi-dimensional stochastic regression problems:

1. **Nonsmooth $O((k + 1)^{-1/2})$ rate** (Corollary 1, Eq. (20)): with
   control parameters $a_k = 1$ (`cpar1Weights`) and $\gamma_k = \sqrt{k + 1}$ (`cpar1Gamma`) and
   bounded dual-norm second moments $\mathbb{E}[\|w(x_\ell, \xi_\ell)\|_*^2] \le G^2$,
   $$0 \le \mathbb{E}[F(x_k)] - F(x_*) \le \left(\Psi(x_*) + \frac{G^2}{\beta}\right)
     \frac{1}{\sqrt{k + 1}},$$
   established in comparator form (`cor_conv1_of_mem`), two-sided optimality-gap form (`cor_conv1`),
   and directly from the domain-level bound $\sup_{x \in D} \mathbb{E}[\|w(x, \xi)\|_*^2] \le G^2$
   on finite discrete i.i.d. sample spaces (`cor_conv1_of_finiteIID`).
2. **Strongly convex $O(\ln(2k + 3) / (k + 1))$ rate** (Corollary 2,
   Eq. (22)): with control parameters $a_k = 1$ (`cpar2Weights`),
   $\gamma_k = \ln(2k + 3)$ (`cpar2Gamma`), strong convexity $\sigma > 0$ of $g$, and bounded
   dual-norm second moments,
   $$0 \le \mathbb{E}[F(x_k)] - F(x_*) \le \left(\Psi(x_*) + \frac{G^2}{2\sigma}\right)
     \frac{\ln(2k + 3)}{k + 1} \le \left(\Psi(x_*) + \frac{G^2}{\sigma}\right)
     \frac{\ln(2k + 3)}{k + 1},$$
   established in comparator, two-sided optimality-gap, and finite-sample i.i.d. forms
   (`cor_conv2_sharp_of_mem`, `cor_conv2_sharp`, `cor_conv2_of_mem`, `cor_conv2`,
   `cor_conv2_sharp_of_finiteIID`, `cor_conv2_of_finiteIID`).
3. **Multi-dimensional Huber-$\ell_1$ and Huber-elastic-net stochastic witnesses**: we construct
   concrete non-degenerate `StochasticProblem` and filtered `StochasticRun` instances on
   `EuclideanSpace ℝ (Fin 2)` over an infinite-product symmetric Bernoulli probability space both
   for $\ell_1$-regularized Huber regression ($\sigma = 0$, giving $0 \le \mathbb{E}[F(x_k)] -
   F(0) \le (k + 1)^{-1/2}$) and for strongly convex elastic-net Huber regression ($\sigma = 1 > 0$,
   giving $0 \le \mathbb{E}[F(x_k)] - F(0) \le \ln(2k + 3) / (k + 1)$).

## Main declarations

* `Papers.arxiv_2107_03779.cumWeight_const_one`,
  `Papers.arxiv_2107_03779.cumWeight_cpar1Weights`,
  `Papers.arxiv_2107_03779.cumWeight_cpar2Weights`: cumulative weight identities $A_k = k + 1$ for
  unit
  step weights.
* `Papers.arxiv_2107_03779.cor_conv1_of_mem`, `Papers.arxiv_2107_03779.cor_conv1`,
  `Papers.arxiv_2107_03779.cor_conv1_of_finiteIID`: $O((k + 1)^{-1/2})$ comparator, two-sided
  optimality-gap, and finite-sample i.i.d. rate bounds (Corollary 1, Eq. (20)).
* `Papers.arxiv_2107_03779.cor_conv2_sharp_of_mem`, `Papers.arxiv_2107_03779.cor_conv2_sharp`,
  `Papers.arxiv_2107_03779.cor_conv2_of_mem`, `Papers.arxiv_2107_03779.cor_conv2`,
  `Papers.arxiv_2107_03779.cor_conv2_sharp_of_finiteIID`,
  `Papers.arxiv_2107_03779.cor_conv2_of_finiteIID`:
  sharp and stated $O(\ln(2k + 3) / (k + 1))$ comparator, two-sided optimality-gap, and
  finite-sample i.i.d. rate bounds (Corollary 2, Eq. (22)).
* `Papers.arxiv_2107_03779.huberL1ConcreteProblem`,
  `Papers.arxiv_2107_03779.huberL1ConcretePathMeasure`,
  `Papers.arxiv_2107_03779.huberL1ConcreteRun`,
  `Papers.arxiv_2107_03779.huberL1Concrete_zero_isMinOn`,
  `Papers.arxiv_2107_03779.huberL1Concrete_cor_conv1`,
  `Papers.arxiv_2107_03779.huberL1Concrete_supermartingale`,
  `Papers.arxiv_2107_03779.huberL1Concrete_problem_nonvacuous`: 2D Huber-$\ell_1$ ($\sigma = 0$)
  stochastic optimization witness on an i.i.d. symmetric Bernoulli product space.
* `Papers.arxiv_2107_03779.huberElasticNetConcreteProblem`,
  `Papers.arxiv_2107_03779.huberElasticNetConcreteRun`,
  `Papers.arxiv_2107_03779.huberElasticNetConcrete_zero_isMinOn`,
  `Papers.arxiv_2107_03779.huberElasticNetConcrete_cor_conv2`,
  `Papers.arxiv_2107_03779.huberElasticNetConcrete_supermartingale`: 2D strongly convex ($\sigma =
  1 > 0$)
  Huber-elastic-net stochastic optimization witness on an i.i.d. symmetric Bernoulli product space.

## Source correspondence

Corresponds to `rqm1.tex` (`arXiv:2107.03779v1`, Sections 3–4):
* Corollary 1 (Eqs. (18), (19), (20)):
  `cumWeight_const_one`, `cumWeight_cpar1Weights`, `cor_conv1_of_mem`, `cor_conv1`,
  `cor_conv1_of_finiteIID`.
* Corollary 2 (Eqs. (19), (21), (22)):
  `cumWeight_cpar2Weights`, `cor_conv2_sharp_of_mem`, `cor_conv2_sharp`, `cor_conv2_of_mem`,
  `cor_conv2`, `cor_conv2_sharp_of_finiteIID`, `cor_conv2_of_finiteIID`.
* Section 4 (Huber-$\ell_1$ objective and Huber loss $L_\delta$): `concreteSampleLoss`,
  `concreteSubgrad`, `concreteSampleMeasure`, `concreteSampleLoss_convex`,
  `concreteSubgrad_norm_le_one`, `concreteSubgrad_sq_integral_le_one`, `huberL1ConcreteProblem`,
  `huberL1Concrete_zero_isMinOn`, `huberL1ConcretePathMeasure`, `huberL1Concrete_unbiased`,
  `huberL1ConcreteRun`, `huberL1Concrete_cor_conv1`, `huberL1Concrete_supermartingale`,
  `huberL1Concrete_problem_nonvacuous`, `huberElasticNetConcreteProblem`,
  `huberElasticNetConcrete_zero_isMinOn`, `huberElasticNetConcrete_unbiased`,
  `huberElasticNetConcreteRun`, `huberElasticNetConcrete_cor_conv2`,
  `huberElasticNetConcrete_supermartingale`.

## Formalization notes

See `README.md#formalization-notes` regarding Equation (19) (line 434 of `rqm1.tex`), where the
surrounding prose specifies uniformly bounded second moments while the displayed formula omits the
exponent $2$ on $\|w(x, \xi)\|_*$ and $G$, and line 502 in the proof of Corollary 2, where omitting
a factor of $1 / 2$ relaxes $G^2 / (2\sigma)$ to $G^2 / \sigma$.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set
open scoped BigOperators InnerProductSpace ENNReal

namespace Papers.arxiv_2107_03779

/-! ### 1. Nonsmooth and strongly convex expected rate bounds -/

section Corollaries

/-- Cumulative weight $A_k = k + 1$ for the constant unit weight sequence `fun _ ↦ 1`. -/
@[simp, grind =]
theorem cumWeight_const_one (k : ℕ) : cumWeight (fun _ ↦ (1 : ℝ)) k = (k : ℝ) + 1 := by
  simp [cumWeight_def, Finset.sum_const, Finset.card_range]

/-- Cumulative weight $A_k = k + 1$ for `cpar1Weights`. -/
@[simp, grind =]
theorem cumWeight_cpar1Weights (k : ℕ) : cumWeight cpar1Weights k = (k : ℝ) + 1 := by
  rw [cpar1Weights_def]
  exact cumWeight_const_one k

/-- Cumulative weight $A_k = k + 1$ for `cpar2Weights`. -/
@[simp, grind =]
theorem cumWeight_cpar2Weights (k : ℕ) : cumWeight cpar2Weights k = (k : ℝ) + 1 := by
  rw [cpar2Weights_def]
  exact cumWeight_const_one k

/-- Comparator regret bound for `cpar1Weights` ($a_k = 1$) and `cpar1Gamma`
($\gamma_k = \sqrt{k + 1}$) relative to any feasible point `xStar ∈ P.D` under uniformly bounded
trajectory subgradient second moments $\mathbb{E}[q(w(x_\ell, \xi_\ell))^2] \le G^2$:
$$\mathbb{E}[F(x_k)] - F(x_*) \le \left(\Psi(x_*) + \frac{G^2}{\beta}\right)
  \frac{1}{\sqrt{k + 1}}.$$ -/
theorem cor_conv1_of_mem {E Ξ Ω : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] [MeasurableSpace Ξ] {μΞ : Measure Ξ} {P : StochasticProblem E Ξ μΞ}
    [mΩ : MeasurableSpace Ω] {ℱ : Filtration ℕ mΩ} {PProb : Measure Ω}
    [IsProbabilityMeasure PProb] (ha : P.a = cpar1Weights) (hγ : P.γ = cpar1Gamma)
    (R : StochasticRun P ℱ PProb) {xStar : E} (hxStar : xStar ∈ P.D) {G : ℝ}
    (hG : ∀ l : ℕ, ∫ ω, (P.q (P.w ((R.T ω).x l) (R.ξ l ω))) ^ 2 ∂PProb ≤ G ^ 2) (k : ℕ) :
    (∫ ω, P.F ((R.T ω).x k) ∂PProb) - P.F xStar ≤
      (P.Ψ xStar + G ^ 2 / P.β) * (1 / Real.sqrt ((k : ℝ) + 1)) := by
  have hthm := thm_conv_of_mem R hxStar k
  have hAk : cumWeight P.a k = (k : ℝ) + 1 := by
    rw [ha]
    exact cumWeight_cpar1Weights k
  have hAk_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  have hγk : P.γ k / cumWeight P.a k = 1 / Real.sqrt ((k : ℝ) + 1) := by
    rw [hγ, cpar1Gamma_def, hAk]
    have hs : Real.sqrt ((k : ℝ) + 1) ≠ 0 := (Real.sqrt_pos.mpr hAk_pos).ne'
    have hsq : Real.sqrt ((k : ℝ) + 1) * Real.sqrt ((k : ℝ) + 1) = (k : ℝ) + 1 :=
      Real.mul_self_sqrt hAk_pos.le
    field_simp [hs]
    linarith
  have hB_bound : R.B k / cumWeight P.a k ≤ (G ^ 2 / P.β) * (1 / Real.sqrt ((k : ℝ) + 1)) := by
    rw [StochasticRun.B_def, secondMomentSum_def, hAk]
    have hterm : ∀ l ∈ Finset.range (k + 1),
        (P.a l ^ 2 / strongParam P.a P.γ P.σ P.β l) *
          ∫ ω, (P.q (P.w ((R.T ω).x l) (R.ξ l ω))) ^ 2 ∂PProb ≤
        (G ^ 2 / P.β) * (Real.sqrt ((l : ℝ) + 1))⁻¹ := fun l _ ↦ by
      have ha_l : P.a l = 1 := by rw [ha, cpar1Weights_apply]
      have hγ_l : P.γ l = Real.sqrt ((l : ℝ) + 1) := by rw [hγ, cpar1Gamma_def]
      have hμ_ge : Real.sqrt ((l : ℝ) + 1) * P.β ≤ strongParam P.a P.γ P.σ P.β l := by
        simpa only [hγ_l] using
          mul_le_strongParam_right (γ := P.γ) (β := P.β) P.a_pos P.σ_nonneg l
      have hμ_pos : 0 < strongParam P.a P.γ P.σ P.β l := P.mu_pos l
      have hl_pos : (0 : ℝ) < (l : ℝ) + 1 := by positivity
      have hs_pos : 0 < Real.sqrt ((l : ℝ) + 1) := Real.sqrt_pos.mpr hl_pos
      have hdenom_pos : 0 < Real.sqrt ((l : ℝ) + 1) * P.β := mul_pos hs_pos P.β_pos
      have hinv : (strongParam P.a P.γ P.σ P.β l)⁻¹ ≤
          (Real.sqrt ((l : ℝ) + 1) * P.β)⁻¹ :=
        (inv_le_inv₀ hμ_pos hdenom_pos).mpr hμ_ge
      have hint_nn : 0 ≤ ∫ ω, (P.q (P.w ((R.T ω).x l) (R.ξ l ω))) ^ 2 ∂PProb :=
        integral_nonneg fun _ ↦ sq_nonneg _
      calc (P.a l ^ 2 / strongParam P.a P.γ P.σ P.β l) *
            ∫ ω, (P.q (P.w ((R.T ω).x l) (R.ξ l ω))) ^ 2 ∂PProb
          = (strongParam P.a P.γ P.σ P.β l)⁻¹ *
              ∫ ω, (P.q (P.w ((R.T ω).x l) (R.ξ l ω))) ^ 2 ∂PProb := by
            rw [ha_l, one_pow, one_div]
        _ ≤ (Real.sqrt ((l : ℝ) + 1) * P.β)⁻¹ * G ^ 2 :=
            mul_le_mul hinv (hG l) hint_nn (by positivity)
        _ = (G ^ 2 / P.β) * (Real.sqrt ((l : ℝ) + 1))⁻¹ := by
            rw [mul_inv]; ring
    have hsum_le : ∑ l ∈ Finset.range (k + 1),
        (P.a l ^ 2 / strongParam P.a P.γ P.σ P.β l) *
          ∫ ω, (P.q (P.w ((R.T ω).x l) (R.ξ l ω))) ^ 2 ∂PProb ≤
        (G ^ 2 / P.β) * ∑ l ∈ Finset.range (k + 1), (Real.sqrt ((l : ℝ) + 1))⁻¹ := by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum hterm
    have hcoeff_nn : 0 ≤ 1 / (2 * ((k : ℝ) + 1)) := by positivity
    have hrate := half_div_sum_inv_sqrt_le k
    calc ((1 / 2 : ℝ) * ∑ l ∈ Finset.range (k + 1),
            (P.a l ^ 2 / strongParam P.a P.γ P.σ P.β l) *
              ∫ ω, (P.q (P.w ((R.T ω).x l) (R.ξ l ω))) ^ 2 ∂PProb) / ((k : ℝ) + 1)
        = (1 / (2 * ((k : ℝ) + 1))) * ∑ l ∈ Finset.range (k + 1),
            (P.a l ^ 2 / strongParam P.a P.γ P.σ P.β l) *
              ∫ ω, (P.q (P.w ((R.T ω).x l) (R.ξ l ω))) ^ 2 ∂PProb := by
            field_simp [hAk_pos.ne']
      _ ≤ (1 / (2 * ((k : ℝ) + 1))) *
            ((G ^ 2 / P.β) * ∑ l ∈ Finset.range (k + 1), (Real.sqrt ((l : ℝ) + 1))⁻¹) :=
          mul_le_mul_of_nonneg_left hsum_le hcoeff_nn
      _ = (G ^ 2 / P.β) *
            ((1 / (2 * ((k : ℝ) + 1))) *
              ∑ l ∈ Finset.range (k + 1), (Real.sqrt ((l : ℝ) + 1))⁻¹) := by ring
      _ ≤ (G ^ 2 / P.β) * (1 / Real.sqrt ((k : ℝ) + 1)) :=
          mul_le_mul_of_nonneg_left hrate (div_nonneg (sq_nonneg G) P.β_pos.le)
  rw [hγk] at hthm
  linarith

/-- Two-sided $O((k + 1)^{-1/2})$ expected optimality-gap bound at a minimizer `xStar ∈ P.D` of
`P.F` on `P.D` with `cpar1Weights` ($a_k = 1$), `cpar1Gamma` ($\gamma_k = \sqrt{k + 1}$), and
uniformly bounded trajectory subgradient second moments
$\mathbb{E}[q(w(x_\ell, \xi_\ell))^2] \le G^2$:
$$0 \le \mathbb{E}[F(x_k)] - F(x_*) \le \left(\Psi(x_*) + \frac{G^2}{\beta}\right)
  \frac{1}{\sqrt{k + 1}}.$$ -/
theorem cor_conv1 {E Ξ Ω : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [MeasurableSpace Ξ] {μΞ : Measure Ξ} {P : StochasticProblem E Ξ μΞ}
    [mΩ : MeasurableSpace Ω] {ℱ : Filtration ℕ mΩ} {PProb : Measure Ω}
    [IsProbabilityMeasure PProb] (ha : P.a = cpar1Weights) (hγ : P.γ = cpar1Gamma)
    (R : StochasticRun P ℱ PProb) {xStar : E} (hxStar : xStar ∈ P.D)
    (hmin : IsMinOn P.F P.D xStar) {G : ℝ}
    (hG : ∀ l : ℕ, ∫ ω, (P.q (P.w ((R.T ω).x l) (R.ξ l ω))) ^ 2 ∂PProb ≤ G ^ 2) (k : ℕ) :
    0 ≤ (∫ ω, P.F ((R.T ω).x k) ∂PProb) - P.F xStar ∧
      (∫ ω, P.F ((R.T ω).x k) ∂PProb) - P.F xStar ≤
        (P.Ψ xStar + G ^ 2 / P.β) * (1 / Real.sqrt ((k : ℝ) + 1)) :=
  ⟨(thm_conv R hxStar hmin k).1, cor_conv1_of_mem ha hγ R hxStar hG k⟩

/-- Two-sided $O((k + 1)^{-1/2})$ expected optimality-gap bound along
`mkStochasticRunOfFiniteIID P hξ hw_unbiased` at a minimizer `xStar ∈ P.D` of `P.F` on `P.D`
directly from the domain-level uniform second-moment bound
`∀ x ∈ P.D, ∫ z, (P.q (P.w x z)) ^ 2 ∂μΞ ≤ G ^ 2`. -/
theorem cor_conv1_of_finiteIID {E Ξ Ω : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] [MeasurableSpace Ξ] [Finite Ξ] [MeasurableSingletonClass Ξ]
    {μΞ : Measure Ξ} (P : StochasticProblem E Ξ μΞ) (ha : P.a = cpar1Weights)
    (hγ : P.γ = cpar1Gamma) [mΩ : MeasurableSpace Ω] {PProb : Measure Ω} {ξ : ℕ → Ω → Ξ}
    (hξ : ProbabilityTheory.IsIIDSample ξ μΞ PProb)
    (hw_unbiased : ∀ x ∈ P.D, ∫ z, P.w x z ∂μΞ = P.fBarSubgrad x)
    {xStar : E} (hxStar : xStar ∈ P.D) (hmin : IsMinOn P.F P.D xStar) {G : ℝ}
    (hG : ∀ x ∈ P.D, ∫ z, (P.q (P.w x z)) ^ 2 ∂μΞ ≤ G ^ 2) (k : ℕ) :
    0 ≤ (∫ ω, P.F (((mkStochasticRunOfFiniteIID P hξ hw_unbiased).T ω).x k) ∂PProb) -
        P.F xStar ∧
      (∫ ω, P.F (((mkStochasticRunOfFiniteIID P hξ hw_unbiased).T ω).x k) ∂PProb) -
        P.F xStar ≤
        (P.Ψ xStar + G ^ 2 / P.β) * (1 / Real.sqrt ((k : ℝ) + 1)) := by
  have : IsProbabilityMeasure PProb := hξ.isProbabilityMeasure_left
  exact cor_conv1 ha hγ (mkStochasticRunOfFiniteIID P hξ hw_unbiased) hxStar hmin
    (fun l ↦ sampleFiltration_q_w_sq_integral_le P hξ hw_unbiased hG l) k

/-- Sharp comparator regret bound for `cpar2Weights` ($a_k = 1$), `cpar2Gamma`
($\gamma_k = \ln(2k + 3)$), and strong convexity modulus $\sigma > 0$ relative to any feasible
point `xStar ∈ P.D` under $\mathbb{E}[q(w(x_\ell, \xi_\ell))^2] \le G^2$:
$$\mathbb{E}[F(x_k)] - F(x_*) \le \left(\Psi(x_*) + \frac{G^2}{2\sigma}\right)
  \frac{\ln(2k + 3)}{k + 1}.$$ -/
theorem cor_conv2_sharp_of_mem {E Ξ Ω : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] [MeasurableSpace Ξ] {μΞ : Measure Ξ} {P : StochasticProblem E Ξ μΞ}
    [mΩ : MeasurableSpace Ω] {ℱ : Filtration ℕ mΩ} {PProb : Measure Ω}
    [IsProbabilityMeasure PProb] (ha : P.a = cpar2Weights) (hγ : P.γ = cpar2Gamma) (hσ : 0 < P.σ)
    (R : StochasticRun P ℱ PProb) {xStar : E} (hxStar : xStar ∈ P.D) {G : ℝ}
    (hG : ∀ l : ℕ, ∫ ω, (P.q (P.w ((R.T ω).x l) (R.ξ l ω))) ^ 2 ∂PProb ≤ G ^ 2) (k : ℕ) :
    (∫ ω, P.F ((R.T ω).x k) ∂PProb) - P.F xStar ≤
      (P.Ψ xStar + G ^ 2 / (2 * P.σ)) * (Real.log (2 * (k : ℝ) + 3) / ((k : ℝ) + 1)) := by
  have hthm := thm_conv_of_mem R hxStar k
  have hAk : cumWeight P.a k = (k : ℝ) + 1 := by
    rw [ha]
    exact cumWeight_cpar2Weights k
  have hk_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  have hγk : P.γ k / cumWeight P.a k = Real.log (2 * (k : ℝ) + 3) / ((k : ℝ) + 1) := by
    rw [hγ, cpar2Gamma_def, hAk]
  have hB_bound : R.B k / cumWeight P.a k ≤
      (G ^ 2 / (2 * P.σ)) * (Real.log (2 * (k : ℝ) + 3) / ((k : ℝ) + 1)) := by
    rw [StochasticRun.B_def, secondMomentSum_def, hAk]
    have hterm : ∀ l ∈ Finset.range (k + 1),
        (P.a l ^ 2 / strongParam P.a P.γ P.σ P.β l) *
          ∫ ω, (P.q (P.w ((R.T ω).x l) (R.ξ l ω))) ^ 2 ∂PProb ≤
        (G ^ 2 / P.σ) * ((l : ℝ) + 1)⁻¹ := fun l _ ↦ by
      have ha_l : P.a l = 1 := by rw [ha, cpar2Weights_apply]
      have hAk_l : cumWeight P.a l = (l : ℝ) + 1 := by
        rw [ha]
        exact cumWeight_cpar2Weights l
      have hμ_ge : ((l : ℝ) + 1) * P.σ ≤ strongParam P.a P.γ P.σ P.β l := by
        simpa only [hAk_l] using
          mul_le_strongParam_left (a := P.a) (σ := P.σ) P.γ_pos P.β_pos l
      have hμ_pos : 0 < strongParam P.a P.γ P.σ P.β l := P.mu_pos l
      have hl_pos : (0 : ℝ) < (l : ℝ) + 1 := by positivity
      have hdenom_pos : 0 < ((l : ℝ) + 1) * P.σ := mul_pos hl_pos hσ
      have hinv : (strongParam P.a P.γ P.σ P.β l)⁻¹ ≤ (((l : ℝ) + 1) * P.σ)⁻¹ :=
        (inv_le_inv₀ hμ_pos hdenom_pos).mpr hμ_ge
      have hint_nn : 0 ≤ ∫ ω, (P.q (P.w ((R.T ω).x l) (R.ξ l ω))) ^ 2 ∂PProb :=
        integral_nonneg fun _ ↦ sq_nonneg _
      calc (P.a l ^ 2 / strongParam P.a P.γ P.σ P.β l) *
            ∫ ω, (P.q (P.w ((R.T ω).x l) (R.ξ l ω))) ^ 2 ∂PProb
          = (strongParam P.a P.γ P.σ P.β l)⁻¹ *
              ∫ ω, (P.q (P.w ((R.T ω).x l) (R.ξ l ω))) ^ 2 ∂PProb := by
            rw [ha_l, one_pow, one_div]
        _ ≤ (((l : ℝ) + 1) * P.σ)⁻¹ * G ^ 2 :=
            mul_le_mul hinv (hG l) hint_nn (by positivity)
        _ = (G ^ 2 / P.σ) * ((l : ℝ) + 1)⁻¹ := by
            rw [mul_inv]; ring
    have hsum_le : ∑ l ∈ Finset.range (k + 1),
        (P.a l ^ 2 / strongParam P.a P.γ P.σ P.β l) *
          ∫ ω, (P.q (P.w ((R.T ω).x l) (R.ξ l ω))) ^ 2 ∂PProb ≤
        (G ^ 2 / P.σ) * ∑ l ∈ Finset.range (k + 1), ((l : ℝ) + 1)⁻¹ := by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum hterm
    have hcoeff_nn : 0 ≤ 1 / (2 * ((k : ℝ) + 1)) := by positivity
    have hrate := half_div_sum_inv_succ_le_half_log k
    calc ((1 / 2 : ℝ) * ∑ l ∈ Finset.range (k + 1),
            (P.a l ^ 2 / strongParam P.a P.γ P.σ P.β l) *
              ∫ ω, (P.q (P.w ((R.T ω).x l) (R.ξ l ω))) ^ 2 ∂PProb) / ((k : ℝ) + 1)
        = (1 / (2 * ((k : ℝ) + 1))) * ∑ l ∈ Finset.range (k + 1),
            (P.a l ^ 2 / strongParam P.a P.γ P.σ P.β l) *
              ∫ ω, (P.q (P.w ((R.T ω).x l) (R.ξ l ω))) ^ 2 ∂PProb := by
            field_simp [hk_pos.ne']
      _ ≤ (1 / (2 * ((k : ℝ) + 1))) *
            ((G ^ 2 / P.σ) * ∑ l ∈ Finset.range (k + 1), ((l : ℝ) + 1)⁻¹) :=
          mul_le_mul_of_nonneg_left hsum_le hcoeff_nn
      _ = (G ^ 2 / P.σ) *
            ((1 / (2 * ((k : ℝ) + 1))) * ∑ l ∈ Finset.range (k + 1), ((l : ℝ) + 1)⁻¹) := by ring
      _ ≤ (G ^ 2 / P.σ) * (Real.log (2 * (k : ℝ) + 3) / (2 * ((k : ℝ) + 1))) :=
          mul_le_mul_of_nonneg_left hrate (div_nonneg (sq_nonneg G) hσ.le)
      _ = (G ^ 2 / (2 * P.σ)) * (Real.log (2 * (k : ℝ) + 3) / ((k : ℝ) + 1)) := by
            field_simp [hσ.ne', hk_pos.ne']
  rw [hγk] at hthm
  linarith

/-- Sharp two-sided $O(\ln(2k + 3) / (k + 1))$ expected optimality-gap bound at a minimizer
`xStar ∈ P.D` of `P.F` on `P.D` with `cpar2Weights`, `cpar2Gamma`, $\sigma > 0$, and
$\mathbb{E}[q(w(x_\ell, \xi_\ell))^2] \le G^2$, retaining the factor $G^2 / (2\sigma)$:
$$0 \le \mathbb{E}[F(x_k)] - F(x_*) \le \left(\Psi(x_*) + \frac{G^2}{2\sigma}\right)
  \frac{\ln(2k + 3)}{k + 1}.$$ -/
theorem cor_conv2_sharp {E Ξ Ω : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] [MeasurableSpace Ξ] {μΞ : Measure Ξ} {P : StochasticProblem E Ξ μΞ}
    [mΩ : MeasurableSpace Ω] {ℱ : Filtration ℕ mΩ} {PProb : Measure Ω}
    [IsProbabilityMeasure PProb] (ha : P.a = cpar2Weights) (hγ : P.γ = cpar2Gamma) (hσ : 0 < P.σ)
    (R : StochasticRun P ℱ PProb) {xStar : E} (hxStar : xStar ∈ P.D)
    (hmin : IsMinOn P.F P.D xStar) {G : ℝ}
    (hG : ∀ l : ℕ, ∫ ω, (P.q (P.w ((R.T ω).x l) (R.ξ l ω))) ^ 2 ∂PProb ≤ G ^ 2) (k : ℕ) :
    0 ≤ (∫ ω, P.F ((R.T ω).x k) ∂PProb) - P.F xStar ∧
      (∫ ω, P.F ((R.T ω).x k) ∂PProb) - P.F xStar ≤
        (P.Ψ xStar + G ^ 2 / (2 * P.σ)) * (Real.log (2 * (k : ℝ) + 3) / ((k : ℝ) + 1)) :=
  ⟨(thm_conv R hxStar hmin k).1, cor_conv2_sharp_of_mem ha hγ hσ R hxStar hG k⟩

/-- Comparator regret bound for `cpar2Weights` ($a_k = 1$), `cpar2Gamma`
($\gamma_k = \ln(2k + 3)$), and strong convexity modulus $\sigma > 0$ relative to any feasible
point `xStar ∈ P.D` under $\mathbb{E}[q(w(x_\ell, \xi_\ell))^2] \le G^2$:
$$\mathbb{E}[F(x_k)] - F(x_*) \le \left(\Psi(x_*) + \frac{G^2}{\sigma}\right)
  \frac{\ln(2k + 3)}{k + 1}.$$ -/
theorem cor_conv2_of_mem {E Ξ Ω : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] [MeasurableSpace Ξ] {μΞ : Measure Ξ} {P : StochasticProblem E Ξ μΞ}
    [mΩ : MeasurableSpace Ω] {ℱ : Filtration ℕ mΩ} {PProb : Measure Ω}
    [IsProbabilityMeasure PProb] (ha : P.a = cpar2Weights) (hγ : P.γ = cpar2Gamma) (hσ : 0 < P.σ)
    (R : StochasticRun P ℱ PProb) {xStar : E} (hxStar : xStar ∈ P.D) {G : ℝ}
    (hG : ∀ l : ℕ, ∫ ω, (P.q (P.w ((R.T ω).x l) (R.ξ l ω))) ^ 2 ∂PProb ≤ G ^ 2) (k : ℕ) :
    (∫ ω, P.F ((R.T ω).x k) ∂PProb) - P.F xStar ≤
      (P.Ψ xStar + G ^ 2 / P.σ) * (Real.log (2 * (k : ℝ) + 3) / ((k : ℝ) + 1)) := by
  have hsharp := cor_conv2_sharp_of_mem ha hγ hσ R hxStar hG k
  have hlog_pos := log_two_mul_add_three_pos k
  have hk_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  have hfrac_nn : 0 ≤ Real.log (2 * (k : ℝ) + 3) / ((k : ℝ) + 1) :=
    div_nonneg hlog_pos.le hk_pos.le
  have hcoeff : G ^ 2 / (2 * P.σ) ≤ G ^ 2 / P.σ := by
    rw [div_le_div_iff₀ (by positivity) hσ]
    nlinarith [sq_nonneg G]
  nlinarith

/-- Two-sided $O(\ln(2k + 3) / (k + 1))$ expected optimality-gap bound at a minimizer
`xStar ∈ P.D` of `P.F` on `P.D` with `cpar2Weights` ($a_k = 1$), `cpar2Gamma`
($\gamma_k = \ln(2k + 3)$), strong convexity $\sigma > 0$, and uniformly bounded trajectory
subgradient second moments $\mathbb{E}[q(w(x_\ell, \xi_\ell))^2] \le G^2$:
$$0 \le \mathbb{E}[F(x_k)] - F(x_*) \le \left(\Psi(x_*) + \frac{G^2}{\sigma}\right)
  \frac{\ln(2k + 3)}{k + 1}.$$ -/
theorem cor_conv2 {E Ξ Ω : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [MeasurableSpace Ξ] {μΞ : Measure Ξ} {P : StochasticProblem E Ξ μΞ}
    [mΩ : MeasurableSpace Ω] {ℱ : Filtration ℕ mΩ} {PProb : Measure Ω}
    [IsProbabilityMeasure PProb] (ha : P.a = cpar2Weights) (hγ : P.γ = cpar2Gamma) (hσ : 0 < P.σ)
    (R : StochasticRun P ℱ PProb) {xStar : E} (hxStar : xStar ∈ P.D)
    (hmin : IsMinOn P.F P.D xStar) {G : ℝ}
    (hG : ∀ l : ℕ, ∫ ω, (P.q (P.w ((R.T ω).x l) (R.ξ l ω))) ^ 2 ∂PProb ≤ G ^ 2) (k : ℕ) :
    0 ≤ (∫ ω, P.F ((R.T ω).x k) ∂PProb) - P.F xStar ∧
      (∫ ω, P.F ((R.T ω).x k) ∂PProb) - P.F xStar ≤
        (P.Ψ xStar + G ^ 2 / P.σ) * (Real.log (2 * (k : ℝ) + 3) / ((k : ℝ) + 1)) :=
  ⟨(thm_conv R hxStar hmin k).1, cor_conv2_of_mem ha hγ hσ R hxStar hG k⟩

/-- Sharp two-sided $O(\ln(2k + 3) / (k + 1))$ expected optimality-gap bound along
`mkStochasticRunOfFiniteIID P hξ hw_unbiased` at a minimizer `xStar ∈ P.D` of `P.F` on `P.D`
with $\sigma > 0$, derived directly from the domain-level uniform second-moment bound
`∀ x ∈ P.D, ∫ z, (P.q (P.w x z)) ^ 2 ∂μΞ ≤ G ^ 2`. -/
theorem cor_conv2_sharp_of_finiteIID {E Ξ Ω : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] [MeasurableSpace Ξ] [Finite Ξ] [MeasurableSingletonClass Ξ]
    {μΞ : Measure Ξ} (P : StochasticProblem E Ξ μΞ) (ha : P.a = cpar2Weights)
    (hγ : P.γ = cpar2Gamma) (hσ : 0 < P.σ) [mΩ : MeasurableSpace Ω] {PProb : Measure Ω}
    {ξ : ℕ → Ω → Ξ} (hξ : ProbabilityTheory.IsIIDSample ξ μΞ PProb)
    (hw_unbiased : ∀ x ∈ P.D, ∫ z, P.w x z ∂μΞ = P.fBarSubgrad x)
    {xStar : E} (hxStar : xStar ∈ P.D) (hmin : IsMinOn P.F P.D xStar) {G : ℝ}
    (hG : ∀ x ∈ P.D, ∫ z, (P.q (P.w x z)) ^ 2 ∂μΞ ≤ G ^ 2) (k : ℕ) :
    0 ≤ (∫ ω, P.F (((mkStochasticRunOfFiniteIID P hξ hw_unbiased).T ω).x k) ∂PProb) -
        P.F xStar ∧
      (∫ ω, P.F (((mkStochasticRunOfFiniteIID P hξ hw_unbiased).T ω).x k) ∂PProb) -
        P.F xStar ≤
        (P.Ψ xStar + G ^ 2 / (2 * P.σ)) * (Real.log (2 * (k : ℝ) + 3) / ((k : ℝ) + 1)) := by
  have : IsProbabilityMeasure PProb := hξ.isProbabilityMeasure_left
  exact cor_conv2_sharp ha hγ hσ (mkStochasticRunOfFiniteIID P hξ hw_unbiased) hxStar hmin
    (fun l ↦ sampleFiltration_q_w_sq_integral_le P hξ hw_unbiased hG l) k

/-- Two-sided $O(\ln(2k + 3) / (k + 1))$ expected optimality-gap bound along
`mkStochasticRunOfFiniteIID P hξ hw_unbiased` at a minimizer `xStar ∈ P.D` of `P.F` on `P.D`
with $\sigma > 0$, derived directly from the domain-level uniform second-moment bound
`∀ x ∈ P.D, ∫ z, (P.q (P.w x z)) ^ 2 ∂μΞ ≤ G ^ 2`. -/
theorem cor_conv2_of_finiteIID {E Ξ Ω : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] [MeasurableSpace Ξ] [Finite Ξ] [MeasurableSingletonClass Ξ]
    {μΞ : Measure Ξ} (P : StochasticProblem E Ξ μΞ) (ha : P.a = cpar2Weights)
    (hγ : P.γ = cpar2Gamma) (hσ : 0 < P.σ) [mΩ : MeasurableSpace Ω] {PProb : Measure Ω}
    {ξ : ℕ → Ω → Ξ} (hξ : ProbabilityTheory.IsIIDSample ξ μΞ PProb)
    (hw_unbiased : ∀ x ∈ P.D, ∫ z, P.w x z ∂μΞ = P.fBarSubgrad x)
    {xStar : E} (hxStar : xStar ∈ P.D) (hmin : IsMinOn P.F P.D xStar) {G : ℝ}
    (hG : ∀ x ∈ P.D, ∫ z, (P.q (P.w x z)) ^ 2 ∂μΞ ≤ G ^ 2) (k : ℕ) :
    0 ≤ (∫ ω, P.F (((mkStochasticRunOfFiniteIID P hξ hw_unbiased).T ω).x k) ∂PProb) -
        P.F xStar ∧
      (∫ ω, P.F (((mkStochasticRunOfFiniteIID P hξ hw_unbiased).T ω).x k) ∂PProb) -
        P.F xStar ≤
        (P.Ψ xStar + G ^ 2 / P.σ) * (Real.log (2 * (k : ℝ) + 3) / ((k : ℝ) + 1)) := by
  have : IsProbabilityMeasure PProb := hξ.isProbabilityMeasure_left
  exact cor_conv2 ha hγ hσ (mkStochasticRunOfFiniteIID P hξ hw_unbiased) hxStar hmin
    (fun l ↦ sampleFiltration_q_w_sq_integral_le P hξ hw_unbiased hG l) k

end Corollaries

/-! ### 2. Multi-dimensional Huber-$\ell_1$ and Huber-elastic-net stochastic witnesses -/

section ConcreteWitness

/-- Sample Huber loss $f(x, \xi) = L_1(\langle x, e_0 \rangle - y(\xi))$ on
`EuclideanSpace ℝ (Fin 2)` with threshold $\delta = 1$, where $\xi \in \mathrm{Bool}$ encodes the
two symmetric observations $\{-2, 2\}$. -/
def concreteSampleLoss (x : EuclideanSpace ℝ (Fin 2)) (ξ : Bool) : ℝ :=
  huberLossScaled 1 (x.ofLp 0 - if ξ then 2 else -2)

/-- Sample subgradient $w(x, \xi)$ of `concreteSampleLoss` on `EuclideanSpace ℝ (Fin 2)`. -/
def concreteSubgrad (x : EuclideanSpace ℝ (Fin 2)) (ξ : Bool) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 (fun i ↦
    if i = 0 then huberLossScaledDeriv 1 (x.ofLp 0 - if ξ then 2 else -2) else 0)

/-- Symmetric Bernoulli probability measure on `Bool` assigning mass $1 / 2$ to each outcome via
`ProbabilityTheory.bernoulliMeasure`. -/
def concreteSampleMeasure : Measure Bool :=
  bernoulliMeasure true false (⟨1 / 2, by norm_num⟩ : unitInterval)

/-- Probability-measure instance for `concreteSampleMeasure`. -/
instance instIsProbabilityMeasureConcreteSample :
    IsProbabilityMeasure concreteSampleMeasure := by
  dsimp [concreteSampleMeasure]
  infer_instance

private lemma integral_concreteSampleMeasure {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (φ : Bool → E) :
    ∫ ξ, φ ξ ∂concreteSampleMeasure = (1 / 2 : ℝ) • φ true + (1 / 2 : ℝ) • φ false := by
  rw [concreteSampleMeasure, integral_bernoulliMeasure]
  norm_num

/-- Convexity of `fun x ↦ concreteSampleLoss x ξ` on `Set.univ` for each sample `ξ : Bool`. -/
theorem concreteSampleLoss_convex (ξ : Bool) :
    ConvexOn ℝ Set.univ (fun x ↦ concreteSampleLoss x ξ) := by
  refine ⟨convex_univ, fun u _ v _ a b ha hb hab ↦ ?_⟩
  simp only [concreteSampleLoss, smul_eq_mul]
  have hc : (a • u + b • v).ofLp 0 - (if ξ then (2 : ℝ) else -2) =
      a * (u.ofLp 0 - if ξ then 2 else -2) + b * (v.ofLp 0 - if ξ then 2 else -2) := by
    simp only [WithLp.ofLp_add, WithLp.ofLp_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    linear_combination (if ξ then (2 : ℝ) else -2) * hab
  rw [hc]
  simpa only [smul_eq_mul] using
    (convexOn_huberLossScaled zero_le_one).2 (mem_univ _) (mem_univ _) ha hb hab

private lemma concreteSubgrad_spec (x y : EuclideanSpace ℝ (Fin 2)) (ξ : Bool) :
    concreteSampleLoss x ξ + ⟪concreteSubgrad x ξ, y - x⟫_ℝ ≤ concreteSampleLoss y ξ := by
  have hinner : ⟪concreteSubgrad x ξ, y - x⟫_ℝ =
      huberLossScaledDeriv 1 (x.ofLp 0 - if ξ then 2 else -2) * (y.ofLp 0 - x.ofLp 0) := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct]
    simp only [Fin.sum_univ_two, concreteSubgrad, WithLp.ofLp_sub,
      Pi.sub_apply, ↓reduceIte, Fin.isValue]
    simp only [Fin.reduceEq, ↓reduceIte]
    ring
  rw [hinner, concreteSampleLoss, concreteSampleLoss]
  have hsub := huberLossScaled_subgrad_le zero_le_one
    (x.ofLp 0 - if ξ then 2 else -2) (y.ofLp 0 - if ξ then 2 else -2)
  have hdiff : (y.ofLp 0 - if ξ then (2 : ℝ) else -2) - (x.ofLp 0 - if ξ then 2 else -2) =
      y.ofLp 0 - x.ofLp 0 := by ring
  linarith

/-- Uniform Euclidean norm bound `‖concreteSubgrad x ξ‖ ≤ 1` for all `x` and `ξ`. -/
theorem concreteSubgrad_norm_le_one (x : EuclideanSpace ℝ (Fin 2)) (ξ : Bool) :
    ‖concreteSubgrad x ξ‖ ≤ 1 := by
  have hnorm_sq : ‖concreteSubgrad x ξ‖ ^ 2 =
      (huberLossScaledDeriv 1 (x.ofLp 0 - if ξ then 2 else -2)) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp [concreteSubgrad]
  have habs := abs_huberLossScaledDeriv_le zero_le_one (x.ofLp 0 - if ξ then 2 else -2)
  have hsq : ‖concreteSubgrad x ξ‖ ^ 2 ≤ 1 ^ 2 := by
    rw [hnorm_sq, ← sq_abs]
    have hnn : 0 ≤ |huberLossScaledDeriv 1 (x.ofLp 0 - if ξ then 2 else -2)| := abs_nonneg _
    exact sq_le_sq' (by linarith) habs
  nlinarith [norm_nonneg (concreteSubgrad x ξ)]

/-- Domain-wide second-moment bound `∫ z, ‖concreteSubgrad x z‖ ^ 2 ∂concreteSampleMeasure ≤ 1 ^ 2`
for every `x : EuclideanSpace ℝ (Fin 2)`. -/
theorem concreteSubgrad_sq_integral_le_one (x : EuclideanSpace ℝ (Fin 2)) :
    ∫ z, ‖concreteSubgrad x z‖ ^ 2 ∂concreteSampleMeasure ≤ 1 ^ 2 := by
  rw [integral_concreteSampleMeasure]
  have ht : ‖concreteSubgrad x true‖ ^ 2 ≤ 1 ^ 2 :=
    sq_le_sq' (by linarith [norm_nonneg (concreteSubgrad x true)])
      (concreteSubgrad_norm_le_one x true)
  have hf : ‖concreteSubgrad x false‖ ^ 2 ≤ 1 ^ 2 :=
    sq_le_sq' (by linarith [norm_nonneg (concreteSubgrad x false)])
      (concreteSubgrad_norm_le_one x false)
  simp only [smul_eq_mul]
  linarith

/-- Concrete $\ell_1$-regularized Huber stochastic optimization problem on
`EuclideanSpace ℝ (Fin 2)` with regularizer $g(x) = \|x\|_1$ ($\sigma = 0$), prox-function
$\Psi(x) = \frac{1}{2} \|x\|_2^2$ ($\beta = 1$), $a_k = 1$, and $\gamma_k = \sqrt{k + 1}$. -/
def huberL1ConcreteProblem :
    StochasticProblem (EuclideanSpace ℝ (Fin 2)) Bool concreteSampleMeasure where
  D := Set.univ
  f := concreteSampleLoss
  g := l1Norm
  Ψ := fun x ↦ (1 / 2 : ℝ) * ‖x‖ ^ 2
  p := norm
  q := norm
  a := cpar1Weights
  γ := cpar1Gamma
  σ := 0
  β := 1
  fBarSubgrad := fun x ↦
    (1 / 2 : ℝ) • concreteSubgrad x true + (1 / 2 : ℝ) • concreteSubgrad x false
  w := concreteSubgrad
  D_convex := convex_univ
  D_closed := isClosed_univ
  f_integrable := fun _ _ ↦ Integrable.of_finite
  f_convex_ae := Eventually.of_forall concreteSampleLoss_convex
  fBarSubgrad_spec := fun x _ y _ ↦ by
    simp only [meanLoss_def, integral_concreteSampleMeasure, inner_add_left, inner_smul_left,
      RCLike.conj_to_real, smul_eq_mul]
    have h1 := concreteSubgrad_spec x y true
    have h2 := concreteSubgrad_spec x y false
    linarith
  Ψ_nonneg := fun x _ ↦ by positivity
  dualNormPair := TauCeti.isDualNormPair_norm
  σ_nonneg := le_rfl
  β_pos := zero_lt_one
  g_strongConvex := by
    rw [TauCeti.isStronglyConvexWrt_zero_iff]
    exact convexOn_l1Norm
  Ψ_strongConvex := by
    rw [TauCeti.isStronglyConvexWrt_norm_iff]
    exact Optimization.strongConvexOn_half_norm_sq convex_univ
  a_pos := cpar1Weights_pos
  γ_pos := cpar1Gamma_pos
  γ_mono := cpar1Gamma_mono
  subproblem_has_min := fun k s ↦ by
    let tau : ℝ := cumWeight cpar1Weights k * 1 / cpar1Gamma k
    let xHat : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 fun i ↦
      softThresholdSignForm tau (-s.ofLp i / cpar1Gamma k)
    refine ⟨xHat, mem_univ _, ?_⟩
    have hA : 0 ≤ cumWeight cpar1Weights k := (cumWeight_pos cpar1Weights_pos k).le
    have hγ : 0 < cpar1Gamma k := cpar1Gamma_pos k
    have hiff := rqmL1Subproblem_argmin_iff (ι := Fin 2) hA zero_le_one hγ s xHat
    intro y _
    change proxObjective l1Norm (fun x ↦ (1 / 2 : ℝ) * ‖x‖ ^ 2)
        (cumWeight cpar1Weights k) (cpar1Gamma k) s xHat ≤
      proxObjective l1Norm (fun x ↦ (1 / 2 : ℝ) * ‖x‖ ^ 2)
        (cumWeight cpar1Weights k) (cpar1Gamma k) s y
    have hmin := (hiff.mpr fun _ ↦ rfl) (mem_univ y)
    change ⟪s, xHat⟫_ℝ + cumWeight cpar1Weights k * 1 * l1Norm xHat +
        (cpar1Gamma k / 2) * ‖xHat‖ ^ 2 ≤
      ⟪s, y⟫_ℝ + cumWeight cpar1Weights k * 1 * l1Norm y + (cpar1Gamma k / 2) * ‖y‖ ^ 2 at hmin
    dsimp only [proxObjective_def]
    linarith [hmin]

/-- Global optimality of the origin `0` for `huberL1ConcreteProblem.F` on
`huberL1ConcreteProblem.D`. -/
theorem huberL1Concrete_zero_isMinOn :
    IsMinOn huberL1ConcreteProblem.F huberL1ConcreteProblem.D 0 := by
  change IsMinOn huberL1ConcreteProblem.F Set.univ 0
  rw [isMinOn_univ_iff]
  intro y
  change meanLoss concreteSampleMeasure concreteSampleLoss 0 +
      l1Norm (0 : EuclideanSpace ℝ (Fin 2)) ≤
    meanLoss concreteSampleMeasure concreteSampleLoss y + l1Norm y
  rw [meanLoss_def, meanLoss_def, integral_concreteSampleMeasure, integral_concreteSampleMeasure]
  simp only [concreteSampleLoss, WithLp.ofLp_zero, Pi.zero_apply, zero_sub, smul_eq_mul]
  have hl1 : 0 ≤ l1Norm y := by
    rw [l1Norm_def]
    exact Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  have hl1_zero : l1Norm (0 : EuclideanSpace ℝ (Fin 2)) = 0 := by
    simp [l1Norm_def]
  have hsum_huber :
      huberLossScaled 1 (-2 : ℝ) + huberLossScaled 1 (2 : ℝ) ≤
        huberLossScaled 1 (y.ofLp 0 - 2) + huberLossScaled 1 (y.ofLp 0 - -2) := by
    have h1 := huberLossScaled_subgrad_le zero_le_one (-2 : ℝ) (y.ofLp 0 - 2)
    have h2 := huberLossScaled_subgrad_le zero_le_one (2 : ℝ) (y.ofLp 0 - -2)
    have hd1 : huberLossScaledDeriv 1 (-2 : ℝ) = -1 := by
      rw [huberLossScaledDeriv_of_lt_abs (by norm_num), realSign_of_neg (by norm_num)]
      ring
    have hd2 : huberLossScaledDeriv 1 (2 : ℝ) = 1 := by
      rw [huberLossScaledDeriv_of_lt_abs (by norm_num), realSign_of_pos (by norm_num)]
      ring
    rw [hd1] at h1
    rw [hd2] at h2
    linarith
  have hy_eval : (if false = true then (2 : ℝ) else -2) = -2 := rfl
  simp only [↓reduceIte, hy_eval] at *
  rw [hl1_zero, add_zero]
  linarith [hsum_huber, hl1]

/-- Infinite-product symmetric Bernoulli probability measure on `ℕ → Bool` realizing an i.i.d.
sample stream for concrete 2D Huber stochastic optimization runs. -/
def huberL1ConcretePathMeasure : Measure (ℕ → Bool) :=
  Measure.infinitePi (Function.const ℕ concreteSampleMeasure)

/-- Probability-measure instance for `huberL1ConcretePathMeasure`. -/
instance instIsProbabilityMeasureHuberL1ConcretePath :
    IsProbabilityMeasure huberL1ConcretePathMeasure :=
  (isIIDSample_eval_infinitePi concreteSampleMeasure).isProbabilityMeasure_left

/-- Unbiasedness of `huberL1ConcreteProblem.w` under `concreteSampleMeasure` at every point
`x : EuclideanSpace ℝ (Fin 2)`. -/
theorem huberL1Concrete_unbiased (x : EuclideanSpace ℝ (Fin 2)) :
    ∫ z, huberL1ConcreteProblem.w x z ∂concreteSampleMeasure =
      huberL1ConcreteProblem.fBarSubgrad x := by
  change ∫ z, concreteSubgrad x z ∂concreteSampleMeasure =
    (1 / 2 : ℝ) • concreteSubgrad x true + (1 / 2 : ℝ) • concreteSubgrad x false
  exact integral_concreteSampleMeasure (concreteSubgrad x)

/-- Canonical filtered `StochasticRun` of `huberL1ConcreteProblem` on the infinite-product
Bernoulli probability space `(ℕ → Bool, huberL1ConcretePathMeasure)`. -/
def huberL1ConcreteRun :
    StochasticRun huberL1ConcreteProblem
      (sampleFiltration (fun (k : ℕ) (ω : ℕ → Bool) ↦ ω k)
        (isIIDSample_eval_infinitePi concreteSampleMeasure).measurable)
      huberL1ConcretePathMeasure :=
  mkStochasticRunOfFiniteIID huberL1ConcreteProblem
    (isIIDSample_eval_infinitePi concreteSampleMeasure)
    (fun x _ ↦ huberL1Concrete_unbiased x)

/-- Explicit two-sided $O((k + 1)^{-1/2})$ optimality-gap bound
`0 ≤ E[F(x_k)] - F(0) ≤ 1 / √(k + 1)` for `huberL1ConcreteRun` at the minimizer `xStar = 0`. -/
theorem huberL1Concrete_cor_conv1 (k : ℕ) :
    0 ≤ (∫ ω, huberL1ConcreteProblem.F ((huberL1ConcreteRun.T ω).x k)
        ∂huberL1ConcretePathMeasure) - huberL1ConcreteProblem.F 0 ∧
      (∫ ω, huberL1ConcreteProblem.F ((huberL1ConcreteRun.T ω).x k)
        ∂huberL1ConcretePathMeasure) - huberL1ConcreteProblem.F 0 ≤
        1 / Real.sqrt ((k : ℝ) + 1) := by
  have hx0 : (0 : EuclideanSpace ℝ (Fin 2)) ∈ huberL1ConcreteProblem.D := mem_univ _
  have hcor := cor_conv1_of_finiteIID huberL1ConcreteProblem rfl rfl
    (isIIDSample_eval_infinitePi concreteSampleMeasure)
    (fun x _ ↦ huberL1Concrete_unbiased x) hx0 huberL1Concrete_zero_isMinOn (G := 1)
    (fun x _ ↦ concreteSubgrad_sq_integral_le_one x) k
  have hΨ0 : huberL1ConcreteProblem.Ψ 0 = 0 := by
    change (1 / 2 : ℝ) * ‖(0 : EuclideanSpace ℝ (Fin 2))‖ ^ 2 = 0
    simp
  have hβ : huberL1ConcreteProblem.β = 1 := rfl
  change 0 ≤ (∫ ω, huberL1ConcreteProblem.F ((huberL1ConcreteRun.T ω).x k)
        ∂huberL1ConcretePathMeasure) - huberL1ConcreteProblem.F 0 ∧
      (∫ ω, huberL1ConcreteProblem.F ((huberL1ConcreteRun.T ω).x k)
        ∂huberL1ConcretePathMeasure) - huberL1ConcreteProblem.F 0 ≤
        (huberL1ConcreteProblem.Ψ 0 + 1 ^ 2 / huberL1ConcreteProblem.β) *
          (1 / Real.sqrt ((k : ℝ) + 1)) at hcor
  rw [hΨ0, hβ] at hcor
  simpa using hcor

/-- The predictable-compensator Lyapunov process `condV 0` on `huberL1ConcreteRun` is a
`MeasureTheory.Supermartingale` with respect to `sampleFiltration` and
`huberL1ConcretePathMeasure`. -/
theorem huberL1Concrete_supermartingale :
    Supermartingale (huberL1ConcreteRun.condV 0)
      (sampleFiltration (fun (k : ℕ) (ω : ℕ → Bool) ↦ ω k)
        (isIIDSample_eval_infinitePi concreteSampleMeasure).measurable)
      huberL1ConcretePathMeasure :=
  supermartingale_condV_mkStochasticRunOfFiniteIID huberL1ConcreteProblem
    (isIIDSample_eval_infinitePi concreteSampleMeasure)
    (fun x _ ↦ huberL1Concrete_unbiased x)
    (mem_univ (0 : EuclideanSpace ℝ (Fin 2)) :
      (0 : EuclideanSpace ℝ (Fin 2)) ∈ huberL1ConcreteProblem.D)

/-- Joint non-vacuity summary for `huberL1ConcreteProblem` on `EuclideanSpace ℝ (Fin 2)`:
inhabited `StochasticProblem`, global optimality of `0`, uniform subgradient norm bound `≤ 1`, and
the supermartingale property of `huberL1ConcreteRun.condV 0`. -/
theorem huberL1Concrete_problem_nonvacuous :
    Nonempty (StochasticProblem (EuclideanSpace ℝ (Fin 2)) Bool concreteSampleMeasure) ∧
      IsMinOn huberL1ConcreteProblem.F huberL1ConcreteProblem.D 0 ∧
      (∀ x ξ, ‖concreteSubgrad x ξ‖ ≤ 1) ∧
      Supermartingale (huberL1ConcreteRun.condV 0)
        (sampleFiltration (fun (k : ℕ) (ω : ℕ → Bool) ↦ ω k)
          (isIIDSample_eval_infinitePi concreteSampleMeasure).measurable)
        huberL1ConcretePathMeasure :=
  ⟨⟨huberL1ConcreteProblem⟩, huberL1Concrete_zero_isMinOn, concreteSubgrad_norm_le_one,
    huberL1Concrete_supermartingale⟩

/-- Concrete strongly convex elastic-net Huber stochastic optimization problem on
`EuclideanSpace ℝ (Fin 2)` with regularizer $g(x) = \|x\|_1 + \frac{1}{2} \|x\|_2^2$
($\sigma = 1 > 0$), prox-function $\Psi(x) = \frac{1}{2} \|x\|_2^2$ ($\beta = 1$), $a_k = 1$
(`cpar2Weights`), and $\gamma_k = \ln(2k + 3)$ (`cpar2Gamma`). -/
def huberElasticNetConcreteProblem :
    StochasticProblem (EuclideanSpace ℝ (Fin 2)) Bool concreteSampleMeasure where
  D := Set.univ
  f := concreteSampleLoss
  g := fun x ↦ l1Norm x + (1 / 2 : ℝ) * ‖x‖ ^ 2
  Ψ := fun x ↦ (1 / 2 : ℝ) * ‖x‖ ^ 2
  p := norm
  q := norm
  a := cpar2Weights
  γ := cpar2Gamma
  σ := 1
  β := 1
  fBarSubgrad := fun x ↦
    (1 / 2 : ℝ) • concreteSubgrad x true + (1 / 2 : ℝ) • concreteSubgrad x false
  w := concreteSubgrad
  D_convex := convex_univ
  D_closed := isClosed_univ
  f_integrable := fun _ _ ↦ Integrable.of_finite
  f_convex_ae := Eventually.of_forall concreteSampleLoss_convex
  fBarSubgrad_spec := fun x _ y _ ↦ by
    simp only [meanLoss_def, integral_concreteSampleMeasure, inner_add_left, inner_smul_left,
      RCLike.conj_to_real, smul_eq_mul]
    have h1 := concreteSubgrad_spec x y true
    have h2 := concreteSubgrad_spec x y false
    linarith
  Ψ_nonneg := fun x _ ↦ by positivity
  dualNormPair := TauCeti.isDualNormPair_norm
  σ_nonneg := zero_le_one
  β_pos := zero_lt_one
  g_strongConvex := by
    have h1 : TauCeti.IsStronglyConvexWrt Set.univ norm 0
        (l1Norm (ι := Fin 2)) :=
      TauCeti.isStronglyConvexWrt_zero_iff.mpr convexOn_l1Norm
    have h2 : TauCeti.IsStronglyConvexWrt Set.univ norm 1
        (fun x : EuclideanSpace ℝ (Fin 2) ↦ (1 / 2 : ℝ) * ‖x‖ ^ 2) :=
      TauCeti.isStronglyConvexWrt_norm_iff.mpr
        (Optimization.strongConvexOn_half_norm_sq convex_univ)
    simpa only [zero_add] using h1.add h2
  Ψ_strongConvex := by
    rw [TauCeti.isStronglyConvexWrt_norm_iff]
    exact Optimization.strongConvexOn_half_norm_sq convex_univ
  a_pos := cpar2Weights_pos
  γ_pos := cpar2Gamma_pos
  γ_mono := cpar2Gamma_mono
  subproblem_has_min := fun k s ↦ by
    let γ' : ℝ := cumWeight cpar2Weights k + cpar2Gamma k
    let tau : ℝ := cumWeight cpar2Weights k * 1 / γ'
    let xHat : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 fun i ↦
      softThresholdSignForm tau (-s.ofLp i / γ')
    refine ⟨xHat, mem_univ _, ?_⟩
    have hA_pos : 0 < cumWeight cpar2Weights k := cumWeight_pos cpar2Weights_pos k
    have hγ'_pos : 0 < γ' := add_pos hA_pos (cpar2Gamma_pos k)
    have hiff := rqmL1Subproblem_argmin_iff (ι := Fin 2) hA_pos.le zero_le_one hγ'_pos s xHat
    intro y _
    change proxObjective (fun x ↦ l1Norm x + (1 / 2 : ℝ) * ‖x‖ ^ 2)
        (fun x ↦ (1 / 2 : ℝ) * ‖x‖ ^ 2) (cumWeight cpar2Weights k) (cpar2Gamma k) s xHat ≤
      proxObjective (fun x ↦ l1Norm x + (1 / 2 : ℝ) * ‖x‖ ^ 2)
        (fun x ↦ (1 / 2 : ℝ) * ‖x‖ ^ 2) (cumWeight cpar2Weights k) (cpar2Gamma k) s y
    have hmin := (hiff.mpr fun _ ↦ rfl) (mem_univ y)
    change ⟪s, xHat⟫_ℝ + cumWeight cpar2Weights k * 1 * l1Norm xHat + (γ' / 2) * ‖xHat‖ ^ 2 ≤
      ⟪s, y⟫_ℝ + cumWeight cpar2Weights k * 1 * l1Norm y + (γ' / 2) * ‖y‖ ^ 2 at hmin
    dsimp only [proxObjective_def, γ'] at hmin ⊢
    linarith [hmin]

/-- Global optimality of the origin `0` for `huberElasticNetConcreteProblem.F` on
`huberElasticNetConcreteProblem.D`. -/
theorem huberElasticNetConcrete_zero_isMinOn :
    IsMinOn huberElasticNetConcreteProblem.F huberElasticNetConcreteProblem.D 0 := by
  change IsMinOn huberElasticNetConcreteProblem.F Set.univ 0
  rw [isMinOn_univ_iff]
  intro y
  have hmin_l1 : huberL1ConcreteProblem.F 0 ≤ huberL1ConcreteProblem.F y :=
    huberL1Concrete_zero_isMinOn (mem_univ y)
  rw [StochasticProblem.F_def, StochasticProblem.F_def] at hmin_l1 ⊢
  change meanLoss concreteSampleMeasure concreteSampleLoss 0 +
      l1Norm (0 : EuclideanSpace ℝ (Fin 2)) ≤
    meanLoss concreteSampleMeasure concreteSampleLoss y + l1Norm y at hmin_l1
  change meanLoss concreteSampleMeasure concreteSampleLoss 0 +
      (l1Norm (0 : EuclideanSpace ℝ (Fin 2)) +
        (1 / 2 : ℝ) * ‖(0 : EuclideanSpace ℝ (Fin 2))‖ ^ 2) ≤
    meanLoss concreteSampleMeasure concreteSampleLoss y +
      (l1Norm y + (1 / 2 : ℝ) * ‖y‖ ^ 2)
  have hnorm0 : ‖(0 : EuclideanSpace ℝ (Fin 2))‖ ^ 2 = 0 := by simp
  have hnorm_nn : 0 ≤ (1 / 2 : ℝ) * ‖y‖ ^ 2 := by positivity
  linarith

/-- Unbiasedness of `huberElasticNetConcreteProblem.w` under `concreteSampleMeasure` at every
point `x : EuclideanSpace ℝ (Fin 2)`. -/
theorem huberElasticNetConcrete_unbiased (x : EuclideanSpace ℝ (Fin 2)) :
    ∫ z, huberElasticNetConcreteProblem.w x z ∂concreteSampleMeasure =
      huberElasticNetConcreteProblem.fBarSubgrad x := by
  change ∫ z, concreteSubgrad x z ∂concreteSampleMeasure =
    (1 / 2 : ℝ) • concreteSubgrad x true + (1 / 2 : ℝ) • concreteSubgrad x false
  exact integral_concreteSampleMeasure (concreteSubgrad x)

/-- Canonical filtered `StochasticRun` of `huberElasticNetConcreteProblem` on the infinite-product
Bernoulli probability space `(ℕ → Bool, huberL1ConcretePathMeasure)`. -/
def huberElasticNetConcreteRun :
    StochasticRun huberElasticNetConcreteProblem
      (sampleFiltration (fun (k : ℕ) (ω : ℕ → Bool) ↦ ω k)
        (isIIDSample_eval_infinitePi concreteSampleMeasure).measurable)
      huberL1ConcretePathMeasure :=
  mkStochasticRunOfFiniteIID huberElasticNetConcreteProblem
    (isIIDSample_eval_infinitePi concreteSampleMeasure)
    (fun x _ ↦ huberElasticNetConcrete_unbiased x)

/-- Explicit two-sided $O(\ln(2k + 3) / (k + 1))$ optimality-gap bound
`0 ≤ E[F(x_k)] - F(0) ≤ log(2 * k + 3) / (k + 1)` for `huberElasticNetConcreteRun` at the
minimizer `xStar = 0`. -/
theorem huberElasticNetConcrete_cor_conv2 (k : ℕ) :
    0 ≤ (∫ ω, huberElasticNetConcreteProblem.F ((huberElasticNetConcreteRun.T ω).x k)
        ∂huberL1ConcretePathMeasure) - huberElasticNetConcreteProblem.F 0 ∧
      (∫ ω, huberElasticNetConcreteProblem.F ((huberElasticNetConcreteRun.T ω).x k)
        ∂huberL1ConcretePathMeasure) - huberElasticNetConcreteProblem.F 0 ≤
        Real.log (2 * (k : ℝ) + 3) / ((k : ℝ) + 1) := by
  have hx0 : (0 : EuclideanSpace ℝ (Fin 2)) ∈ huberElasticNetConcreteProblem.D := mem_univ _
  have hσ : 0 < huberElasticNetConcreteProblem.σ := zero_lt_one
  have hcor := cor_conv2_of_finiteIID huberElasticNetConcreteProblem rfl rfl hσ
    (isIIDSample_eval_infinitePi concreteSampleMeasure)
    (fun x _ ↦ huberElasticNetConcrete_unbiased x) hx0 huberElasticNetConcrete_zero_isMinOn
    (G := 1) (fun x _ ↦ concreteSubgrad_sq_integral_le_one x) k
  have hΨ0 : huberElasticNetConcreteProblem.Ψ 0 = 0 := by
    change (1 / 2 : ℝ) * ‖(0 : EuclideanSpace ℝ (Fin 2))‖ ^ 2 = 0
    simp
  have hσ_eq : huberElasticNetConcreteProblem.σ = 1 := rfl
  change 0 ≤ (∫ ω, huberElasticNetConcreteProblem.F ((huberElasticNetConcreteRun.T ω).x k)
        ∂huberL1ConcretePathMeasure) - huberElasticNetConcreteProblem.F 0 ∧
      (∫ ω, huberElasticNetConcreteProblem.F ((huberElasticNetConcreteRun.T ω).x k)
        ∂huberL1ConcretePathMeasure) - huberElasticNetConcreteProblem.F 0 ≤
        (huberElasticNetConcreteProblem.Ψ 0 + 1 ^ 2 / huberElasticNetConcreteProblem.σ) *
          (Real.log (2 * (k : ℝ) + 3) / ((k : ℝ) + 1)) at hcor
  rw [hΨ0, hσ_eq] at hcor
  simpa using hcor

/-- The predictable-compensator Lyapunov process `condV 0` on `huberElasticNetConcreteRun` is a
`MeasureTheory.Supermartingale` with respect to `sampleFiltration` and
`huberL1ConcretePathMeasure`. -/
theorem huberElasticNetConcrete_supermartingale :
    Supermartingale (huberElasticNetConcreteRun.condV 0)
      (sampleFiltration (fun (k : ℕ) (ω : ℕ → Bool) ↦ ω k)
        (isIIDSample_eval_infinitePi concreteSampleMeasure).measurable)
      huberL1ConcretePathMeasure :=
  supermartingale_condV_mkStochasticRunOfFiniteIID huberElasticNetConcreteProblem
    (isIIDSample_eval_infinitePi concreteSampleMeasure)
    (fun x _ ↦ huberElasticNetConcrete_unbiased x)
    (mem_univ (0 : EuclideanSpace ℝ (Fin 2)) :
      (0 : EuclideanSpace ℝ (Fin 2)) ∈ huberElasticNetConcreteProblem.D)

end ConcreteWitness

end Papers.arxiv_2107_03779

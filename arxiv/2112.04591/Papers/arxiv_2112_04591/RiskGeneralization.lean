module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Martin Burger, "Variational Regularization in Inverse Problems and Machine Learning",
arXiv:2112.04591 (v1), https://arxiv.org/abs/2112.04591. Original paper copyright (c) 2021
Martin Burger, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original author is implied. See README.md. -/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Function.LpSpace.Indicator
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Papers.arxiv_2112_04591.RegularizationBasics
public import Papers.arxiv_2112_04591.VariationalWellPosedness
public import TauCeti.Analysis.Convex.Subdifferential
public import TauCeti.Analysis.Normed.Lp.Basic

/-!
# Regularized Risk Minimization and Generalization Estimates

This module formalizes Section 4.3 of Martin Burger, *"Variational Regularization in Inverse
Problems and Machine Learning"* (`arXiv:2112.04591v1`, `main.tex`,
lines 534--558):

1. **Regularized risk functionals and operators (lines 536--545)**:
   - Variationally regularized risk functional
     $D_\alpha(\theta) = \mathbb{E}_{(x,y)\sim\mu}(\frac{1}{2}\|(F\theta)(x) - y\|^2) +
     \alpha J(\theta)$ (`Papers.arxiv_2112_04591.riskRegFunctional`), the regularization
     operator $\Phi_\alpha(\mu)$ (`Papers.arxiv_2112_04591.riskRegArgMin`, Eq. (4.1)),
     and the risk generalization error $G(\theta)$
     (`Papers.arxiv_2112_04591.riskGeneralizationError`).
2. **First-order optimality conditions (lines 539, 547)**:
   - Population-risk optimality characterization
     $\mathbb{E}_{(x,y)\sim\mathbb{P}}(\langle (F\theta^*)(x) - y, (F\theta')(x) \rangle) = 0$
     (`Papers.arxiv_2112_04591.isMinOn_risk_iff_inner_eq_zero`).
   - Empirical subdifferential optimality condition
     $\mathbb{E}_{(x,y)\sim\mathbb{P}_{\mathrm{emp}}}(\langle (F\theta_\alpha)(x) - y,
     (F\theta')(x) \rangle) + \alpha p_\alpha(\theta') = 0$
     (`Papers.arxiv_2112_04591.exists_subdifferential_of_mem_riskRegArgMin`,
     `Papers.arxiv_2112_04591.exists_subdifferential_of_mem_riskRegArgMin_empirical`,
     `Papers.arxiv_2112_04591.exists_subdifferential_of_mem_riskRegArgMin_of_Lp`).
3. **Generalization-error Bregman estimates and counterexample (Theorem 4.1, lines 550--557)**:
   - Repaired Theorem 4.1
     (`Papers.arxiv_2112_04591.risk_generalization_bregman_estimate_of_subdifferential`,
     `Papers.arxiv_2112_04591.risk_generalization_bregman_estimate`,
     `Papers.arxiv_2112_04591.risk_generalization_bregman_estimate_empirical`) with coefficient
     $1$ on $G(\theta_\alpha)$, a compiling counterexample
     (`Papers.arxiv_2112_04591.erratum_thm41_factor_half_counterexample`) for the printed
     $\frac{1}{2} G(\theta_\alpha)$ factor in `main.tex` line 553, and an infinite-dimensional
     $\ell^2(\mathbb{N}, \mathbb{R})$ intended-domain witness
     (`Papers.arxiv_2112_04591.l2_risk_generalization_witness`).

## Main declarations

- `Papers.arxiv_2112_04591.riskRegFunctional`, `Papers.arxiv_2112_04591.riskRegArgMin`,
  `Papers.arxiv_2112_04591.riskRegArgMin_coe_eq_regRiskArgMinParam`,
  `Papers.arxiv_2112_04591.riskGeneralizationError`,
  `Papers.arxiv_2112_04591.riskGeneralizationError_empiricalMeasure_eq`.
- `Papers.arxiv_2112_04591.isMinOn_risk_iff_inner_eq_zero`,
  `Papers.arxiv_2112_04591.exists_subdifferential_of_mem_riskRegArgMin`,
  `Papers.arxiv_2112_04591.exists_subdifferential_of_mem_riskRegArgMin_empirical`,
  `Papers.arxiv_2112_04591.exists_subdifferential_of_mem_riskRegArgMin_of_Lp`.
- `Papers.arxiv_2112_04591.risk_generalization_bregman_estimate_of_subdifferential`,
  `Papers.arxiv_2112_04591.risk_generalization_bregman_estimate`,
  `Papers.arxiv_2112_04591.risk_generalization_bregman_estimate_empirical`,
  `Papers.arxiv_2112_04591.erratum_thm41_factor_half_counterexample`,
  `Papers.arxiv_2112_04591.l2_risk_generalization_witness`.

## Source correspondence

From `main.tex` (Section 4.3, lines 534--558):
- Regularized risk minimization operator Eq. (4.1), source condition Eq. (4.2),
  and optimality conditions (lines 538--548):
  `riskRegFunctional`, `riskRegArgMin`, `isMinOn_risk_iff_inner_eq_zero`,
  `exists_subdifferential_of_mem_riskRegArgMin`,
  `exists_subdifferential_of_mem_riskRegArgMin_empirical`,
  `exists_subdifferential_of_mem_riskRegArgMin_of_Lp`.
- Theorem 4.1 and generalization error $G(\theta_\alpha)$ (lines 550--557):
  `riskGeneralizationError`, `risk_generalization_bregman_estimate_of_subdifferential`,
  `risk_generalization_bregman_estimate`, `risk_generalization_bregman_estimate_empirical`,
  `erratum_thm41_factor_half_counterexample`.

## Formalization notes

One statement discrepancy in Section 4.3 of `arXiv:2112.04591v1` is repaired and documented:
- **Factor of $1/2$ in front of $G(\theta_\alpha)$ in Theorem 4.1 (`main.tex` line 553)**:
  Because $G(\theta_\alpha)$ in line 556 is defined with the factor $\frac{1}{2}$ already inside
  both squared-norm expectations, the optimality expansion yields $1 \cdot G(\theta_\alpha)$
  rather than $\frac{1}{2} G(\theta_\alpha)$. On $\Theta = \mathbb{R}^2$, $\mathcal{X} = \{0, 1\}$,
  $\mathcal{Y} = \mathbb{R}$, $F(\theta)(x) = \theta_x$, $\mathbb{P} = \delta_{(1, 2)}$,
  $\mathbb{P}^1 = \delta_{(0, 0)}$, $J(\theta) = \frac{1}{4}(\theta_1 - 2)^2 + \theta_1$,
  $\alpha = 1$, $\theta^* = (0, 2)$, $\theta_\alpha = (0, 0)$, and $z^* \equiv 1$, every
  hypothesis of Theorem 4.1 holds, yet for every $p_\alpha \in \partial J(\theta_\alpha)$ the
  left-hand side equals $3$ while the printed right-hand side equals $2$.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Topology
open scoped ENNReal NNReal

namespace Papers.arxiv_2112_04591

/-! ### Section 4.3: Regularized Risk Minimization Problems -/

section RegularizedRiskMinimization

/-- Variationally regularized empirical risk functional
$D_\alpha(\theta) = \mathbb{E}_{(x,y)\sim\mu}(\frac{1}{2}\|(F\theta)(x) - y\|^2) + \alpha J(\theta)$
associated with a linear predictor model $F : \Theta \to \mathcal{X} \to \mathcal{Y}$ and penalty
$J : \Theta \to \mathbb{R} \cup \{+\infty\}$ (`main.tex` line 542). -/
noncomputable def riskRegFunctional {𝒳 𝒴 Θ : Type*} [MeasurableSpace 𝒳] [MeasurableSpace 𝒴]
    [NormedAddCommGroup 𝒴] (F : Θ → 𝒳 → 𝒴) (J : Θ → EReal) (α : ℝ)
    (μ : MeasureTheory.Measure (𝒳 × 𝒴)) (θ : Θ) : EReal :=
  (((1 / 2 : ℝ) * ∫ p : 𝒳 × 𝒴, ‖F θ p.1 - p.2‖ ^ 2 ∂μ : ℝ) : EReal) + (α : EReal) * J θ

/-- Definitional unfolding of `Papers.arxiv_2112_04591.riskRegFunctional`. -/
lemma riskRegFunctional_def {𝒳 𝒴 Θ : Type*} [MeasurableSpace 𝒳] [MeasurableSpace 𝒴]
    [NormedAddCommGroup 𝒴] (F : Θ → 𝒳 → 𝒴) (J : Θ → EReal) (α : ℝ)
    (μ : MeasureTheory.Measure (𝒳 × 𝒴)) :
    riskRegFunctional F J α μ = fun θ ↦
      (((1 / 2 : ℝ) * ∫ p : 𝒳 × 𝒴, ‖F θ p.1 - p.2‖ ^ 2 ∂μ : ℝ) : EReal) +
        (α : EReal) * J θ := rfl

/-- Pointwise evaluation of `Papers.arxiv_2112_04591.riskRegFunctional`. -/
@[simp, grind =]
lemma riskRegFunctional_apply {𝒳 𝒴 Θ : Type*} [MeasurableSpace 𝒳] [MeasurableSpace 𝒴]
    [NormedAddCommGroup 𝒴] (F : Θ → 𝒳 → 𝒴) (J : Θ → EReal) (α : ℝ)
    (μ : MeasureTheory.Measure (𝒳 × 𝒴)) (θ : Θ) :
    riskRegFunctional F J α μ θ =
      (((1 / 2 : ℝ) * ∫ p : 𝒳 × 𝒴, ‖F θ p.1 - p.2‖ ^ 2 ∂μ : ℝ) : EReal) +
        (α : EReal) * J θ := rfl

/-- Risk-minimization regularization operator
$\Phi_\alpha(\mu) = \arg\min_\theta \mathbb{E}_{(x,y)\sim\mu}(\frac{1}{2}\|(F\theta)(x) - y\|^2 +
\alpha J(\theta))$ (Eq. (4.1), `main.tex` line 542). -/
def riskRegArgMin {𝒳 𝒴 Θ : Type*} [MeasurableSpace 𝒳] [MeasurableSpace 𝒴]
    [NormedAddCommGroup 𝒴] (F : Θ → 𝒳 → 𝒴) (J : Θ → EReal) (α : ℝ)
    (μ : MeasureTheory.Measure (𝒳 × 𝒴)) : Set Θ :=
  {θ : Θ | IsMinOn (riskRegFunctional F J α μ) Set.univ θ}

/-- Definitional unfolding of `Papers.arxiv_2112_04591.riskRegArgMin`. -/
lemma riskRegArgMin_def {𝒳 𝒴 Θ : Type*} [MeasurableSpace 𝒳] [MeasurableSpace 𝒴]
    [NormedAddCommGroup 𝒴] (F : Θ → 𝒳 → 𝒴) (J : Θ → EReal) (α : ℝ)
    (μ : MeasureTheory.Measure (𝒳 × 𝒴)) :
    riskRegArgMin F J α μ = {θ : Θ | IsMinOn (riskRegFunctional F J α μ) Set.univ θ} := rfl

/-- Membership characterization for `Papers.arxiv_2112_04591.riskRegArgMin`. -/
@[simp, grind =]
lemma mem_riskRegArgMin_iff {𝒳 𝒴 Θ : Type*} [MeasurableSpace 𝒳] [MeasurableSpace 𝒴]
    [NormedAddCommGroup 𝒴] {F : Θ → 𝒳 → 𝒴} {J : Θ → EReal} {α : ℝ}
    {μ : MeasureTheory.Measure (𝒳 × 𝒴)} {θ : Θ} :
    θ ∈ riskRegArgMin F J α μ ↔
      ∀ θ' : Θ, riskRegFunctional F J α μ θ ≤ riskRegFunctional F J α μ θ' :=
  isMinOn_univ_iff

/-- For a real-valued regularization functional $J : \Theta \to \mathbb{R}$,
`Papers.arxiv_2112_04591.riskRegArgMin` coincides with
`Papers.arxiv_2112_04591.regRiskArgMinParam` under the half squared-norm loss. -/
theorem riskRegArgMin_coe_eq_regRiskArgMinParam {𝒳 𝒴 Θ : Type*} [MeasurableSpace 𝒳]
    [MeasurableSpace 𝒴] [NormedAddCommGroup 𝒴] (F : Θ → 𝒳 → 𝒴) (J : Θ → ℝ) (α : ℝ)
    (μ : MeasureTheory.Measure (𝒳 × 𝒴)) :
    riskRegArgMin F (fun θ ↦ (J θ : EReal)) α μ =
      regRiskArgMinParam (fun y₁ y₂ : 𝒴 ↦ (1 / 2 : ℝ) * ‖y₁ - y₂‖ ^ 2) F J α μ := by
  ext θ
  simp only [mem_riskRegArgMin_iff, riskRegFunctional_apply, mem_regRiskArgMinParam_iff,
    populationRisk_apply, ← EReal.coe_mul, ← EReal.coe_add, EReal.coe_le_coe_iff,
    MeasureTheory.integral_const_mul]

/-- Risk generalization error
$G(\theta) = \mathbb{E}_{(x,y)\sim\mathbb{P}}(\frac{1}{2}\|(F\theta)(x) - y\|^2) -
\mathbb{E}_{(x,y)\sim\mathbb{P}_{\mathrm{emp}}}(\frac{1}{2}\|(F\theta)(x) - y\|^2)$
(`main.tex` line 556). -/
noncomputable def riskGeneralizationError {𝒳 𝒴 Θ : Type*} [MeasurableSpace 𝒳] [MeasurableSpace 𝒴]
    [NormedAddCommGroup 𝒴] (F : Θ → 𝒳 → 𝒴)
    (ℙ ℙ_emp : MeasureTheory.Measure (𝒳 × 𝒴)) (θ : Θ) : ℝ :=
  ((1 / 2 : ℝ) * ∫ p : 𝒳 × 𝒴, ‖F θ p.1 - p.2‖ ^ 2 ∂ℙ) -
    ((1 / 2 : ℝ) * ∫ p : 𝒳 × 𝒴, ‖F θ p.1 - p.2‖ ^ 2 ∂ℙ_emp)

/-- Definitional unfolding of `Papers.arxiv_2112_04591.riskGeneralizationError`. -/
lemma riskGeneralizationError_def {𝒳 𝒴 Θ : Type*} [MeasurableSpace 𝒳] [MeasurableSpace 𝒴]
    [NormedAddCommGroup 𝒴] (F : Θ → 𝒳 → 𝒴) (ℙ ℙ_emp : MeasureTheory.Measure (𝒳 × 𝒴)) :
    riskGeneralizationError F ℙ ℙ_emp = fun θ ↦
      ((1 / 2 : ℝ) * ∫ p : 𝒳 × 𝒴, ‖F θ p.1 - p.2‖ ^ 2 ∂ℙ) -
        ((1 / 2 : ℝ) * ∫ p : 𝒳 × 𝒴, ‖F θ p.1 - p.2‖ ^ 2 ∂ℙ_emp) := rfl

/-- Pointwise evaluation of `Papers.arxiv_2112_04591.riskGeneralizationError`. -/
@[simp, grind =]
lemma riskGeneralizationError_apply {𝒳 𝒴 Θ : Type*} [MeasurableSpace 𝒳] [MeasurableSpace 𝒴]
    [NormedAddCommGroup 𝒴] (F : Θ → 𝒳 → 𝒴)
    (ℙ ℙ_emp : MeasureTheory.Measure (𝒳 × 𝒴)) (θ : Θ) :
    riskGeneralizationError F ℙ ℙ_emp θ =
      ((1 / 2 : ℝ) * ∫ p : 𝒳 × 𝒴, ‖F θ p.1 - p.2‖ ^ 2 ∂ℙ) -
        ((1 / 2 : ℝ) * ∫ p : 𝒳 × 𝒴, ‖F θ p.1 - p.2‖ ^ 2 ∂ℙ_emp) := rfl

/-- Evaluating `Papers.arxiv_2112_04591.riskGeneralizationError` at `empiricalMeasure x y`
recovers `Papers.arxiv_2112_04591.generalizationError` for the half squared-norm loss. -/
theorem riskGeneralizationError_empiricalMeasure_eq {𝒳 𝒴 Θ : Type*} [MeasurableSpace 𝒳]
    [MeasurableSpace 𝒴] [MeasurableSingletonClass 𝒳] [MeasurableSingletonClass 𝒴]
    [NormedAddCommGroup 𝒴] {N : ℕ} (F : Θ → 𝒳 → 𝒴)
    (ℙ : MeasureTheory.Measure (𝒳 × 𝒴)) (x : Fin N → 𝒳) (y : Fin N → 𝒴) (θ : Θ) :
    riskGeneralizationError F ℙ (empiricalMeasure x y) θ =
      generalizationError (fun y₁ y₂ : 𝒴 ↦ (1 / 2 : ℝ) * ‖y₁ - y₂‖ ^ 2) F ℙ x y θ := by
  rw [riskGeneralizationError_apply, generalizationError_eq_populationRisk_sub_empiricalMeasure,
    populationRisk_apply, populationRisk_apply, MeasureTheory.integral_const_mul,
    MeasureTheory.integral_const_mul]

private lemma integrable_inner_risk {𝒳 𝒴 Θ : Type*} [MeasurableSpace 𝒳] [MeasurableSpace 𝒴]
    [AddCommGroup Θ] [Module ℝ Θ] [NormedAddCommGroup 𝒴] [InnerProductSpace ℝ 𝒴]
    {F : Θ →ₗ[ℝ] (𝒳 → 𝒴)} {μ : MeasureTheory.Measure (𝒳 × 𝒴)}
    (h_int : ∀ θ : Θ, MeasureTheory.Integrable (fun p : 𝒳 × 𝒴 ↦ ‖F θ p.1 - p.2‖ ^ 2) μ)
    (θ θ' : Θ) :
    MeasureTheory.Integrable
      (fun p : 𝒳 × 𝒴 ↦ inner ℝ (F θ p.1 - p.2) (F θ' p.1)) μ := by
  have heq : (fun p : 𝒳 × 𝒴 ↦ inner ℝ (F θ p.1 - p.2) (F θ' p.1)) =
      fun p : 𝒳 × 𝒴 ↦ (1 / 4 : ℝ) *
        (‖F (θ + θ') p.1 - p.2‖ ^ 2 - ‖F (θ - θ') p.1 - p.2‖ ^ 2) := by
    ext p
    have hplus : F (θ + θ') p.1 - p.2 = (F θ p.1 - p.2) + F θ' p.1 := by
      rw [map_add, Pi.add_apply]
      abel
    have hminus : F (θ - θ') p.1 - p.2 = (F θ p.1 - p.2) - F θ' p.1 := by
      rw [map_sub, Pi.sub_apply]
      abel
    have h1 : ‖F (θ + θ') p.1 - p.2‖ ^ 2 = ‖F θ p.1 - p.2‖ ^ 2 +
        2 * inner ℝ (F θ p.1 - p.2) (F θ' p.1) + ‖F θ' p.1‖ ^ 2 := by
      rw [hplus, norm_add_sq_real]
    have h2 : ‖F (θ - θ') p.1 - p.2‖ ^ 2 = ‖F θ p.1 - p.2‖ ^ 2 -
        2 * inner ℝ (F θ p.1 - p.2) (F θ' p.1) + ‖F θ' p.1‖ ^ 2 := by
      rw [hminus, norm_sub_sq_real]
    rw [h1, h2]
    ring
  rw [heq]
  exact ((h_int (θ + θ')).sub (h_int (θ - θ'))).const_mul (1 / 4 : ℝ)

private lemma integrable_norm_sq_risk {𝒳 𝒴 Θ : Type*} [MeasurableSpace 𝒳] [MeasurableSpace 𝒴]
    [AddCommGroup Θ] [Module ℝ Θ] [NormedAddCommGroup 𝒴] [InnerProductSpace ℝ 𝒴]
    {F : Θ →ₗ[ℝ] (𝒳 → 𝒴)} {μ : MeasureTheory.Measure (𝒳 × 𝒴)}
    (h_int : ∀ θ : Θ, MeasureTheory.Integrable (fun p : 𝒳 × 𝒴 ↦ ‖F θ p.1 - p.2‖ ^ 2) μ)
    (θ' : Θ) :
    MeasureTheory.Integrable (fun p : 𝒳 × 𝒴 ↦ ‖F θ' p.1‖ ^ 2) μ := by
  have heq : (fun p : 𝒳 × 𝒴 ↦ ‖F θ' p.1‖ ^ 2) =
      fun p : 𝒳 × 𝒴 ↦ (1 / 2 : ℝ) *
        (‖F θ' p.1 - p.2‖ ^ 2 + ‖F (-θ') p.1 - p.2‖ ^ 2) - ‖F 0 p.1 - p.2‖ ^ 2 := by
    ext p
    have h0 : F 0 p.1 - p.2 = -p.2 := by simp
    have hpos : F θ' p.1 - p.2 = -p.2 + F θ' p.1 := by abel
    have hneg : F (-θ') p.1 - p.2 = -p.2 - F θ' p.1 := by
      rw [map_neg, Pi.neg_apply]
      abel
    rw [h0, hpos, hneg, norm_add_sq_real, norm_sub_sq_real]
    ring
  rw [heq]
  exact (((h_int θ').add (h_int (-θ'))).const_mul (1 / 2 : ℝ)).sub (h_int 0)

private lemma integrable_empiricalMeasure {𝒳 𝒴 : Type*} [MeasurableSpace 𝒳] [MeasurableSpace 𝒴]
    [MeasurableSingletonClass 𝒳] [MeasurableSingletonClass 𝒴] {N : ℕ}
    (x : Fin N → 𝒳) (y : Fin N → 𝒴) (g : 𝒳 × 𝒴 → ℝ) :
    MeasureTheory.Integrable g (empiricalMeasure x y) := by
  by_cases hN : N = 0
  · subst hN
    simp [empiricalMeasure_def]
  · rw [empiricalMeasure_def]
    refine MeasureTheory.Integrable.smul_measure ?_
      (ENNReal.div_ne_top ENNReal.one_ne_top (Nat.cast_ne_zero.mpr hN))
    have hsum : ∀ s : Finset (Fin N),
        MeasureTheory.Integrable g (∑ i ∈ s, MeasureTheory.Measure.dirac (x i, y i)) := by
      intro s
      refine Finset.induction_on s MeasureTheory.integrable_zero_measure ?_
      intro a s' ha ih
      rw [Finset.sum_insert ha]
      exact (MeasureTheory.integrable_dirac (by simp)).add_measure ih
    exact hsum Finset.univ

private lemma risk_quad_expand {𝒳 𝒴 Θ : Type*} [MeasurableSpace 𝒳] [MeasurableSpace 𝒴]
    [AddCommGroup Θ] [Module ℝ Θ] [NormedAddCommGroup 𝒴] [InnerProductSpace ℝ 𝒴]
    {F : Θ →ₗ[ℝ] (𝒳 → 𝒴)} {μ : MeasureTheory.Measure (𝒳 × 𝒴)}
    (h_int : ∀ θ : Θ, MeasureTheory.Integrable (fun p : 𝒳 × 𝒴 ↦ ‖F θ p.1 - p.2‖ ^ 2) μ)
    (θ₀ δ : Θ) (t : ℝ) :
    ∫ p : 𝒳 × 𝒴, ‖F (θ₀ + t • δ) p.1 - p.2‖ ^ 2 ∂μ =
      (∫ p : 𝒳 × 𝒴, ‖F θ₀ p.1 - p.2‖ ^ 2 ∂μ) +
        (2 * t) * (∫ p : 𝒳 × 𝒴, inner ℝ (F θ₀ p.1 - p.2) (F δ p.1) ∂μ) +
        t ^ 2 * (∫ p : 𝒳 × 𝒴, ‖F δ p.1‖ ^ 2 ∂μ) := by
  have h1 : (fun p : 𝒳 × 𝒴 ↦ ‖F (θ₀ + t • δ) p.1 - p.2‖ ^ 2) =
      fun p : 𝒳 × 𝒴 ↦ (‖F θ₀ p.1 - p.2‖ ^ 2 +
        (2 * t) * inner ℝ (F θ₀ p.1 - p.2) (F δ p.1)) +
        t ^ 2 * ‖F δ p.1‖ ^ 2 := by
    ext p
    have hvec : F (θ₀ + t • δ) p.1 - p.2 = (F θ₀ p.1 - p.2) + t • F δ p.1 := by
      rw [map_add, map_smul, Pi.add_apply, Pi.smul_apply]
      abel
    rw [hvec, norm_add_sq_real, inner_smul_right, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
    ring
  have hint_a : MeasureTheory.Integrable
      (fun p : 𝒳 × 𝒴 ↦ ‖F θ₀ p.1 - p.2‖ ^ 2 + (2 * t) * inner ℝ (F θ₀ p.1 - p.2) (F δ p.1)) μ :=
    (h_int θ₀).add ((integrable_inner_risk h_int θ₀ δ).const_mul (2 * t))
  have hint_b : MeasureTheory.Integrable (fun p : 𝒳 × 𝒴 ↦ t ^ 2 * ‖F δ p.1‖ ^ 2) μ :=
    (integrable_norm_sq_risk h_int δ).const_mul (t ^ 2)
  rw [h1, integral_add hint_a hint_b,
    integral_add (h_int θ₀) ((integrable_inner_risk h_int θ₀ δ).const_mul (2 * t)),
    integral_const_mul, integral_const_mul]

/-- First-order optimality condition for population-risk minimization (`main.tex` line 539):
for a linear model $F : \Theta \to \mathcal{X} \to \mathcal{Y}$, $\theta^*$ minimizes
$R(\theta) = \mathbb{E}_{(x,y)\sim\mathbb{P}}(\|(F\theta)(x) - y\|^2)$ over $\Theta$ if and only
if $\mathbb{E}_{(x,y)\sim\mathbb{P}}(\langle (F\theta^*)(x) - y, (F\theta')(x) \rangle) = 0$ for
all $\theta' \in \Theta$. -/
theorem isMinOn_risk_iff_inner_eq_zero {𝒳 𝒴 Θ : Type*} [MeasurableSpace 𝒳] [MeasurableSpace 𝒴]
    [AddCommGroup Θ] [Module ℝ Θ] [NormedAddCommGroup 𝒴] [InnerProductSpace ℝ 𝒴]
    {F : Θ →ₗ[ℝ] (𝒳 → 𝒴)} {ℙ : MeasureTheory.Measure (𝒳 × 𝒴)}
    (h_int : ∀ θ : Θ, MeasureTheory.Integrable (fun p : 𝒳 × 𝒴 ↦ ‖F θ p.1 - p.2‖ ^ 2) ℙ)
    (θ_star : Θ) :
    IsMinOn (fun θ : Θ ↦ ∫ p : 𝒳 × 𝒴, ‖F θ p.1 - p.2‖ ^ 2 ∂ℙ) Set.univ θ_star ↔
      ∀ θ' : Θ, ∫ p : 𝒳 × 𝒴, inner ℝ (F θ_star p.1 - p.2) (F θ' p.1) ∂ℙ = 0 := by
  rw [isMinOn_univ_iff]
  refine ⟨fun hmin θ' ↦ ?_, fun horth θ ↦ ?_⟩
  · have hge : ∀ θ'' : Θ, 0 ≤ ∫ p : 𝒳 × 𝒴, inner ℝ (F θ_star p.1 - p.2) (F θ'' p.1) ∂ℙ := by
      intro θ''
      have hseq : ∀ n : ℕ, 0 ≤
          2 * (∫ p : 𝒳 × 𝒴, inner ℝ (F θ_star p.1 - p.2) (F θ'' p.1) ∂ℙ) +
            (1 / ((n : ℝ) + 1)) * (∫ p : 𝒳 × 𝒴, ‖F θ'' p.1‖ ^ 2 ∂ℙ) := by
        intro n
        let t : ℝ := 1 / ((n : ℝ) + 1)
        have ht0 : 0 < t := by positivity
        have hle := hmin (θ_star + t • θ'')
        rw [risk_quad_expand h_int θ_star θ'' t] at hle
        have hcomb : 0 ≤ t * (2 * (∫ p : 𝒳 × 𝒴, inner ℝ (F θ_star p.1 - p.2) (F θ'' p.1) ∂ℙ) +
            t * (∫ p : 𝒳 × 𝒴, ‖F θ'' p.1‖ ^ 2 ∂ℙ)) := by linarith
        exact nonneg_of_mul_nonneg_right hcomb ht0
      have htend : Tendsto
          (fun n : ℕ ↦ 2 * (∫ p : 𝒳 × 𝒴, inner ℝ (F θ_star p.1 - p.2) (F θ'' p.1) ∂ℙ) +
            (1 / ((n : ℝ) + 1)) * (∫ p : 𝒳 × 𝒴, ‖F θ'' p.1‖ ^ 2 ∂ℙ))
          atTop (𝓝 (2 * (∫ p : 𝒳 × 𝒴, inner ℝ (F θ_star p.1 - p.2) (F θ'' p.1) ∂ℙ))) := by
        simpa using tendsto_const_nhds.add
          (tendsto_one_div_add_atTop_nhds_zero_nat.mul_const
            (∫ p : 𝒳 × 𝒴, ‖F θ'' p.1‖ ^ 2 ∂ℙ))
      have hlim := ge_of_tendsto' htend hseq
      linarith
    have h1 := hge θ'
    have h2 := hge (-θ')
    have hneg : (fun p : 𝒳 × 𝒴 ↦ inner ℝ (F θ_star p.1 - p.2) (F (-θ') p.1)) =
        fun p : 𝒳 × 𝒴 ↦ -inner ℝ (F θ_star p.1 - p.2) (F θ' p.1) := by
      ext p
      rw [map_neg, Pi.neg_apply, inner_neg_right]
    rw [hneg, integral_neg] at h2
    linarith
  · have hθ : θ = θ_star + (1 : ℝ) • (θ - θ_star) := by simp
    conv_rhs => rw [hθ]
    rw [risk_quad_expand h_int θ_star (θ - θ_star) 1, horth (θ - θ_star), mul_zero, add_zero,
      one_pow, one_mul]
    have hnn : 0 ≤ ∫ p : 𝒳 × 𝒴, ‖F (θ - θ_star) p.1‖ ^ 2 ∂ℙ :=
      MeasureTheory.integral_nonneg (μ := ℙ) (fun p ↦ sq_nonneg ‖F (θ - θ_star) p.1‖)
    linarith

/-- Subdifferential optimality condition for
$\theta_\alpha \in \Phi_\alpha(\mathbb{P}_{\mathrm{emp}})$ (`main.tex` line 547): when
$\alpha > 0$, $J$ is convex and proper, and the empirical directional derivative is continuous on
$\Theta$, there exists $p_\alpha \in \partial J(\theta_\alpha)$ such that
$\mathbb{E}_{(x,y)\sim\mathbb{P}_{\mathrm{emp}}}(\langle (F\theta_\alpha)(x) - y,
(F\theta')(x) \rangle) + \alpha p_\alpha(\theta') = 0$ for all $\theta' \in \Theta$. -/
theorem exists_subdifferential_of_mem_riskRegArgMin {𝒳 𝒴 Θ : Type*} [MeasurableSpace 𝒳]
    [MeasurableSpace 𝒴] [NormedAddCommGroup Θ] [NormedSpace ℝ Θ] [NormedAddCommGroup 𝒴]
    [InnerProductSpace ℝ 𝒴] {F : Θ →ₗ[ℝ] (𝒳 → 𝒴)} {J : Θ → EReal}
    (hJ_conv : Convex ℝ {p : Θ × ℝ | J p.1 ≤ (p.2 : EReal)})
    (hJ_bot : ∀ θ : Θ, J θ ≠ ⊥) (hJ_top : ∃ θ₀ : Θ, J θ₀ ≠ ⊤)
    {α : ℝ} (hα : 0 < α) {ℙ_emp : MeasureTheory.Measure (𝒳 × 𝒴)}
    (h_int_emp : ∀ θ : Θ, MeasureTheory.Integrable (fun p : 𝒳 × 𝒴 ↦ ‖F θ p.1 - p.2‖ ^ 2) ℙ_emp)
    {θ_alpha : Θ}
    (hL_cont : Continuous
      (fun θ' : Θ ↦ ∫ p : 𝒳 × 𝒴, inner ℝ (F θ_alpha p.1 - p.2) (F θ' p.1) ∂ℙ_emp))
    (hθ : θ_alpha ∈ riskRegArgMin F J α ℙ_emp) :
    ∃ p_alpha ∈ TauCeti.subdifferential (topDualPairing ℝ Θ).flip J θ_alpha,
      ∀ θ' : Θ,
        (∫ p : 𝒳 × 𝒴, inner ℝ (F θ_alpha p.1 - p.2) (F θ' p.1) ∂ℙ_emp) + α * p_alpha θ' = 0 := by
  rw [mem_riskRegArgMin_iff] at hθ
  have hθ_top : J θ_alpha ≠ ⊤ := by
    rcases hJ_top with ⟨θ₀, hθ₀⟩
    have hle := hθ θ₀
    intro htop
    rw [riskRegFunctional_apply, htop, EReal.coe_mul_top_of_pos hα, EReal.coe_add_top,
      top_le_iff] at hle
    have hθ₀_top : riskRegFunctional F J α ℙ_emp θ₀ ≠ ⊤ := by
      rw [riskRegFunctional_apply, ← EReal.coe_toReal hθ₀ (hJ_bot θ₀), ← EReal.coe_mul,
        ← EReal.coe_add]
      exact EReal.coe_ne_top _
    exact hθ₀_top hle
  let L_lin : Θ →ₗ[ℝ] ℝ :=
    { toFun := fun θ' ↦ ∫ p : 𝒳 × 𝒴, inner ℝ (F θ_alpha p.1 - p.2) (F θ' p.1) ∂ℙ_emp
      map_add' := fun θ₁ θ₂ ↦ by
        have hfun : (fun p : 𝒳 × 𝒴 ↦ inner ℝ (F θ_alpha p.1 - p.2) (F (θ₁ + θ₂) p.1)) =
            fun p : 𝒳 × 𝒴 ↦ inner ℝ (F θ_alpha p.1 - p.2) (F θ₁ p.1) +
              inner ℝ (F θ_alpha p.1 - p.2) (F θ₂ p.1) := by
          ext p
          rw [map_add, Pi.add_apply, inner_add_right]
        rw [hfun, integral_add (integrable_inner_risk h_int_emp θ_alpha θ₁)
          (integrable_inner_risk h_int_emp θ_alpha θ₂)]
      map_smul' := fun c θ₁ ↦ by
        have hfun : (fun p : 𝒳 × 𝒴 ↦ inner ℝ (F θ_alpha p.1 - p.2) (F (c • θ₁) p.1)) =
            fun p : 𝒳 × 𝒴 ↦ c * inner ℝ (F θ_alpha p.1 - p.2) (F θ₁ p.1) := by
          ext p
          rw [map_smul, Pi.smul_apply, inner_smul_right]
        rw [hfun, integral_const_mul, RingHom.id_apply, smul_eq_mul] }
  let L : StrongDual ℝ Θ :=
    { toLinearMap := L_lin
      cont := hL_cont }
  let p_alpha : StrongDual ℝ Θ := (-α⁻¹) • L
  have hopt : ∀ θ' : Θ,
      (∫ p : 𝒳 × 𝒴, inner ℝ (F θ_alpha p.1 - p.2) (F θ' p.1) ∂ℙ_emp) + α * p_alpha θ' = 0 := by
    intro θ'
    have hα0 : α ≠ 0 := hα.ne'
    change L θ' + α * ((-α⁻¹) * L θ') = 0
    field_simp [hα0]
    ring
  refine ⟨p_alpha, ?_, hopt⟩
  rw [TauCeti.mem_subdifferential_iff_forall_toReal_add_le _ hJ_bot hθ_top]
  intro θ' hθ't
  rw [LinearMap.flip_apply, topDualPairing_apply]
  have hseq : ∀ n : ℕ, 0 ≤
      (∫ p : 𝒳 × 𝒴, inner ℝ (F θ_alpha p.1 - p.2) (F (θ' - θ_alpha) p.1) ∂ℙ_emp) +
        (1 / (2 * ((n : ℝ) + 2))) * (∫ p : 𝒳 × 𝒴, ‖F (θ' - θ_alpha) p.1‖ ^ 2 ∂ℙ_emp) +
        α * ((J θ').toReal - (J θ_alpha).toReal) := by
    intro n
    let t : ℝ := 1 / ((n : ℝ) + 2)
    have ht0 : 0 < t := by positivity
    have ht1 : t < 1 := by
      rw [div_lt_one (by positivity)]
      linarith
    have h1t : 0 ≤ 1 - t := sub_nonneg.mpr ht1.le
    let θ_t : Θ := (1 - t) • θ_alpha + t • θ'
    have hconv_mem : (θ_t, (1 - t) * (J θ_alpha).toReal + t * (J θ').toReal) ∈
        {q : Θ × ℝ | J q.1 ≤ (q.2 : EReal)} := by
      have hp1 : (θ_alpha, (J θ_alpha).toReal) ∈ {q : Θ × ℝ | J q.1 ≤ (q.2 : EReal)} := by
        simp [EReal.coe_toReal hθ_top (hJ_bot θ_alpha)]
      have hp2 : (θ', (J θ').toReal) ∈ {q : Θ × ℝ | J q.1 ≤ (q.2 : EReal)} := by
        simp [EReal.coe_toReal hθ't (hJ_bot θ')]
      simpa [θ_t, Prod.smul_mk] using hJ_conv hp1 hp2 h1t ht0.le (sub_add_cancel 1 t)
    have hJθt_le : J θ_t ≤ (((1 - t) * (J θ_alpha).toReal + t * (J θ').toReal : ℝ) : EReal) :=
      hconv_mem
    have hJθt_top : J θ_t ≠ ⊤ := ne_top_of_le_ne_top (EReal.coe_ne_top _) hJθt_le
    have hJθt_real : (J θ_t).toReal ≤ (1 - t) * (J θ_alpha).toReal + t * (J θ').toReal := by
      have htr := EReal.toReal_le_toReal hJθt_le (hJ_bot θ_t) (EReal.coe_ne_top _)
      rwa [EReal.toReal_coe] at htr
    have hmin_θt := hθ θ_t
    simp only [riskRegFunctional_apply] at hmin_θt
    rw [← EReal.coe_toReal hθ_top (hJ_bot θ_alpha), ← EReal.coe_toReal hJθt_top (hJ_bot θ_t),
      ← EReal.coe_mul, ← EReal.coe_mul, ← EReal.coe_add, ← EReal.coe_add,
      EReal.coe_le_coe_iff] at hmin_θt
    have hvec : θ_t = θ_alpha + t • (θ' - θ_alpha) := by
      simp only [θ_t, sub_smul, one_smul, smul_sub]
      abel
    rw [hvec, risk_quad_expand h_int_emp θ_alpha (θ' - θ_alpha) t, ← hvec] at hmin_θt
    have hJα := mul_le_mul_of_nonneg_left hJθt_real hα.le
    have hcomb : 0 ≤ t * ((∫ p : 𝒳 × 𝒴, inner ℝ (F θ_alpha p.1 - p.2) (F (θ' - θ_alpha) p.1)
        ∂ℙ_emp) + (t / 2) * (∫ p : 𝒳 × 𝒴, ‖F (θ' - θ_alpha) p.1‖ ^ 2 ∂ℙ_emp) +
        α * ((J θ').toReal - (J θ_alpha).toReal)) := by linarith
    have hpos := nonneg_of_mul_nonneg_right hcomb ht0
    have ht_half : t / 2 = 1 / (2 * ((n : ℝ) + 2)) := by
      dsimp only [t]
      have hn0 : (n : ℝ) + 2 ≠ 0 := by positivity
      field_simp [hn0]
    rwa [← ht_half]
  have htend : Tendsto
      (fun n : ℕ ↦
        (∫ p : 𝒳 × 𝒴, inner ℝ (F θ_alpha p.1 - p.2) (F (θ' - θ_alpha) p.1) ∂ℙ_emp) +
          (1 / (2 * ((n : ℝ) + 2))) * (∫ p : 𝒳 × 𝒴, ‖F (θ' - θ_alpha) p.1‖ ^ 2 ∂ℙ_emp) +
          α * ((J θ').toReal - (J θ_alpha).toReal))
      atTop
      (𝓝 ((∫ p : 𝒳 × 𝒴, inner ℝ (F θ_alpha p.1 - p.2) (F (θ' - θ_alpha) p.1) ∂ℙ_emp) +
        α * ((J θ').toReal - (J θ_alpha).toReal))) := by
    have h0 : Tendsto (fun n : ℕ ↦ 1 / (2 * ((n : ℝ) + 2))) atTop (𝓝 0) := by
      have h1 : (fun n : ℕ ↦ 1 / (2 * ((n : ℝ) + 2))) =
          fun n : ℕ ↦ (1 / 2 : ℝ) * (1 / ((↑(n + 1) : ℝ) + 1)) := by
        ext n
        push_cast
        have hn0 : (n : ℝ) + 2 ≠ 0 := by positivity
        field_simp [hn0]
        ring
      rw [h1]
      simpa using (tendsto_one_div_add_atTop_nhds_zero_nat.comp
        (tendsto_add_atTop_nat 1)).const_mul (1 / 2 : ℝ)
    simpa using (tendsto_const_nhds.add (h0.mul_const
      (∫ p : 𝒳 × 𝒴, ‖F (θ' - θ_alpha) p.1‖ ^ 2 ∂ℙ_emp))).add tendsto_const_nhds
  have hlim := ge_of_tendsto' htend hseq
  have hα0 : α ≠ 0 := hα.ne'
  have hp_eval : p_alpha (θ' - θ_alpha) =
      (-α⁻¹) * (∫ p : 𝒳 × 𝒴, inner ℝ (F θ_alpha p.1 - p.2) (F (θ' - θ_alpha) p.1) ∂ℙ_emp) := rfl
  rw [hp_eval]
  have hdiv := mul_le_mul_of_nonneg_left hlim (inv_nonneg.mpr hα.le)
  have hmul : α⁻¹ * ((∫ p : 𝒳 × 𝒴, inner ℝ (F θ_alpha p.1 - p.2) (F (θ' - θ_alpha) p.1) ∂ℙ_emp) +
      α * ((J θ').toReal - (J θ_alpha).toReal)) =
      (J θ').toReal - (J θ_alpha).toReal -
        (-α⁻¹) * (∫ p : 𝒳 × 𝒴, inner ℝ (F θ_alpha p.1 - p.2) (F (θ' - θ_alpha) p.1) ∂ℙ_emp) := by
    field_simp [hα0]
    ring
  linarith

/-- Empirical-measure specialization of
`Papers.arxiv_2112_04591.exists_subdifferential_of_mem_riskRegArgMin`: when
$\mathbb{P}^N = \frac{1}{N} \sum_{i=1}^N \delta_{(x_i, y_i)}$ and point evaluation
$\theta \mapsto (F\theta)(x)$ is continuous on $\Theta$ for each $x \in \mathcal{X}$, both the
integrability and continuity hypotheses are satisfied automatically. -/
theorem exists_subdifferential_of_mem_riskRegArgMin_empirical {𝒳 𝒴 Θ : Type*}
    [MeasurableSpace 𝒳] [MeasurableSpace 𝒴] [MeasurableSingletonClass 𝒳]
    [MeasurableSingletonClass 𝒴] [NormedAddCommGroup Θ] [NormedSpace ℝ Θ]
    [NormedAddCommGroup 𝒴] [InnerProductSpace ℝ 𝒴] {N : ℕ}
    {F : Θ →ₗ[ℝ] (𝒳 → 𝒴)} (hF_cont : ∀ x : 𝒳, Continuous (fun θ : Θ ↦ F θ x))
    {J : Θ → EReal}
    (hJ_conv : Convex ℝ {p : Θ × ℝ | J p.1 ≤ (p.2 : EReal)})
    (hJ_bot : ∀ θ : Θ, J θ ≠ ⊥) (hJ_top : ∃ θ₀ : Θ, J θ₀ ≠ ⊤)
    {α : ℝ} (hα : 0 < α) (x : Fin N → 𝒳) (y : Fin N → 𝒴) {θ_alpha : Θ}
    (hθ : θ_alpha ∈ riskRegArgMin F J α (empiricalMeasure x y)) :
    ∃ p_alpha ∈ TauCeti.subdifferential (topDualPairing ℝ Θ).flip J θ_alpha,
      ∀ θ' : Θ,
        (∫ p : 𝒳 × 𝒴, inner ℝ (F θ_alpha p.1 - p.2) (F θ' p.1) ∂empiricalMeasure x y) +
          α * p_alpha θ' = 0 := by
  have hint_emp : ∀ θ : Θ,
      MeasureTheory.Integrable (fun p : 𝒳 × 𝒴 ↦ ‖F θ p.1 - p.2‖ ^ 2) (empiricalMeasure x y) :=
    fun θ ↦ integrable_empiricalMeasure x y _
  have hsum_cont : ∀ s : Finset (Fin N), Continuous (fun θ' : Θ ↦
      ∑ i ∈ s, inner ℝ (F θ_alpha (x i) - y i) (F θ' (x i))) := by
    intro s
    refine Finset.induction_on s continuous_const ?_
    intro a s' ha ih
    have hfun : (fun θ' : Θ ↦ ∑ i ∈ insert a s', inner ℝ (F θ_alpha (x i) - y i) (F θ' (x i))) =
        fun θ' : Θ ↦ inner ℝ (F θ_alpha (x a) - y a) (F θ' (x a)) +
          ∑ i ∈ s', inner ℝ (F θ_alpha (x i) - y i) (F θ' (x i)) := by
      ext θ'
      exact Finset.sum_insert ha
    rw [hfun]
    exact (continuous_const.inner (hF_cont (x a))).add ih
  have hL_cont : Continuous (fun θ' : Θ ↦
      ∫ p : 𝒳 × 𝒴, inner ℝ (F θ_alpha p.1 - p.2) (F θ' p.1) ∂empiricalMeasure x y) := by
    have heq : (fun θ' : Θ ↦
        ∫ p : 𝒳 × 𝒴, inner ℝ (F θ_alpha p.1 - p.2) (F θ' p.1) ∂empiricalMeasure x y) =
        fun θ' : Θ ↦ (1 / (N : ℝ)) *
          ∑ i : Fin N, inner ℝ (F θ_alpha (x i) - y i) (F θ' (x i)) := by
      ext θ'
      rw [integral_empiricalMeasure]
    rw [heq]
    exact continuous_const.mul (hsum_cont Finset.univ)
  exact exists_subdifferential_of_mem_riskRegArgMin hJ_conv hJ_bot hJ_top hα hint_emp hL_cont hθ

/-- $L^2(\mathbb{P}_{\mathrm{emp}})$-bounded specialization of
`Papers.arxiv_2112_04591.exists_subdifferential_of_mem_riskRegArgMin`: when $F$ extends to a
bounded linear operator $F_{\mathrm{emp}} : \Theta \toL[\mathbb{R}] L^2(\mathbb{P}_{\mathrm{emp}})$,
the empirical directional derivative is continuous on $\Theta$. -/
theorem exists_subdifferential_of_mem_riskRegArgMin_of_Lp {𝒳 𝒴 Θ : Type*} [MeasurableSpace 𝒳]
    [MeasurableSpace 𝒴] [NormedAddCommGroup Θ] [NormedSpace ℝ Θ] [NormedAddCommGroup 𝒴]
    [InnerProductSpace ℝ 𝒴] {F : Θ →ₗ[ℝ] (𝒳 → 𝒴)}
    {ℙ_emp : MeasureTheory.Measure (𝒳 × 𝒴)}
    (F_emp : Θ →L[ℝ] MeasureTheory.Lp 𝒴 2 ℙ_emp)
    (hF_emp : ∀ θ : Θ, (F_emp θ : 𝒳 × 𝒴 → 𝒴) =ᵐ[ℙ_emp] fun p ↦ F θ p.1)
    {J : Θ → EReal}
    (hJ_conv : Convex ℝ {p : Θ × ℝ | J p.1 ≤ (p.2 : EReal)})
    (hJ_bot : ∀ θ : Θ, J θ ≠ ⊥) (hJ_top : ∃ θ₀ : Θ, J θ₀ ≠ ⊤)
    {α : ℝ} (hα : 0 < α)
    (h_int_emp : ∀ θ : Θ, MeasureTheory.Integrable (fun p : 𝒳 × 𝒴 ↦ ‖F θ p.1 - p.2‖ ^ 2) ℙ_emp)
    {θ_alpha : Θ}
    (hθ : θ_alpha ∈ riskRegArgMin F J α ℙ_emp) :
    ∃ p_alpha ∈ TauCeti.subdifferential (topDualPairing ℝ Θ).flip J θ_alpha,
      ∀ θ' : Θ,
        (∫ p : 𝒳 × 𝒴, inner ℝ (F θ_alpha p.1 - p.2) (F θ' p.1) ∂ℙ_emp) + α * p_alpha θ' = 0 := by
  let L_lin : Θ →ₗ[ℝ] ℝ :=
    { toFun := fun θ' ↦ ∫ p : 𝒳 × 𝒴, inner ℝ (F θ_alpha p.1 - p.2) (F θ' p.1) ∂ℙ_emp
      map_add' := fun θ₁ θ₂ ↦ by
        have hfun : (fun p : 𝒳 × 𝒴 ↦ inner ℝ (F θ_alpha p.1 - p.2) (F (θ₁ + θ₂) p.1)) =
            fun p : 𝒳 × 𝒴 ↦ inner ℝ (F θ_alpha p.1 - p.2) (F θ₁ p.1) +
              inner ℝ (F θ_alpha p.1 - p.2) (F θ₂ p.1) := by
          ext p
          rw [map_add, Pi.add_apply, inner_add_right]
        rw [hfun, integral_add (integrable_inner_risk h_int_emp θ_alpha θ₁)
          (integrable_inner_risk h_int_emp θ_alpha θ₂)]
      map_smul' := fun c θ₁ ↦ by
        have hfun : (fun p : 𝒳 × 𝒴 ↦ inner ℝ (F θ_alpha p.1 - p.2) (F (c • θ₁) p.1)) =
            fun p : 𝒳 × 𝒴 ↦ c * inner ℝ (F θ_alpha p.1 - p.2) (F θ₁ p.1) := by
          ext p
          rw [map_smul, Pi.smul_apply, inner_smul_right]
        rw [hfun, integral_const_mul, RingHom.id_apply, smul_eq_mul] }
  let M : ℝ := (1 / 2 : ℝ) * (∫ p : 𝒳 × 𝒴, ‖F θ_alpha p.1 - p.2‖ ^ 2 ∂ℙ_emp) +
    (1 / 2 : ℝ) * ‖F_emp‖ ^ 2
  have hunit : ∀ u : Θ, ‖u‖ = 1 → |L_lin u| ≤ M := by
    intro u hu
    have hnorm_u : ∫ p : 𝒳 × 𝒴, ‖F u p.1‖ ^ 2 ∂ℙ_emp ≤ ‖F_emp‖ ^ 2 := by
      have hae : (fun p : 𝒳 × 𝒴 ↦ ‖F u p.1‖ ^ 2) =ᵐ[ℙ_emp] fun p : 𝒳 × 𝒴 ↦ ‖F_emp u p‖ ^ 2 :=
        (hF_emp u).mono fun p hp ↦ by simp [hp]
      have hL2 : ∫ p : 𝒳 × 𝒴, ‖F_emp u p‖ ^ 2 ∂ℙ_emp = ‖F_emp u‖ ^ 2 := by
        rw [← real_inner_self_eq_norm_sq, MeasureTheory.L2.inner_def]
        exact integral_congr_ae (Eventually.of_forall fun p ↦ (real_inner_self_eq_norm_sq _).symm)
      rw [integral_congr_ae hae, hL2]
      have hle : ‖F_emp u‖ ≤ ‖F_emp‖ := by
        simpa [hu] using F_emp.le_opNorm u
      nlinarith [norm_nonneg (F_emp u), norm_nonneg F_emp]
    have hpt : ∀ p : 𝒳 × 𝒴,
        ‖inner ℝ (F θ_alpha p.1 - p.2) (F u p.1)‖ ≤
          (1 / 2 : ℝ) * ‖F θ_alpha p.1 - p.2‖ ^ 2 + (1 / 2 : ℝ) * ‖F u p.1‖ ^ 2 := by
      intro p
      rw [Real.norm_eq_abs]
      have hcs : |inner ℝ (F θ_alpha p.1 - p.2) (F u p.1)| ≤
          ‖F θ_alpha p.1 - p.2‖ * ‖F u p.1‖ := abs_real_inner_le_norm _ _
      nlinarith [sq_nonneg (‖F θ_alpha p.1 - p.2‖ - ‖F u p.1‖)]
    have hint_rhs : MeasureTheory.Integrable
        (fun p : 𝒳 × 𝒴 ↦ (1 / 2 : ℝ) * ‖F θ_alpha p.1 - p.2‖ ^ 2 +
          (1 / 2 : ℝ) * ‖F u p.1‖ ^ 2) ℙ_emp :=
      ((h_int_emp θ_alpha).const_mul (1 / 2 : ℝ)).add
        ((integrable_norm_sq_risk h_int_emp u).const_mul (1 / 2 : ℝ))
    have hbound : ‖L_lin u‖ ≤ ∫ p : 𝒳 × 𝒴,
        ((1 / 2 : ℝ) * ‖F θ_alpha p.1 - p.2‖ ^ 2 + (1 / 2 : ℝ) * ‖F u p.1‖ ^ 2) ∂ℙ_emp :=
      norm_integral_le_of_norm_le hint_rhs (Eventually.of_forall hpt)
    rw [Real.norm_eq_abs, integral_add ((h_int_emp θ_alpha).const_mul (1 / 2 : ℝ))
      ((integrable_norm_sq_risk h_int_emp u).const_mul (1 / 2 : ℝ)), integral_const_mul,
      integral_const_mul] at hbound
    dsimp only [M]
    linarith
  have hM_nonneg : 0 ≤ M := by
    dsimp only [M]
    have h1 : 0 ≤ ∫ p : 𝒳 × 𝒴, ‖F θ_alpha p.1 - p.2‖ ^ 2 ∂ℙ_emp :=
      MeasureTheory.integral_nonneg (μ := ℙ_emp) (fun p ↦ sq_nonneg _)
    positivity
  have hL_cont : Continuous (fun θ' : Θ ↦
      ∫ p : 𝒳 × 𝒴, inner ℝ (F θ_alpha p.1 - p.2) (F θ' p.1) ∂ℙ_emp) := by
    refine AddMonoidHomClass.continuous_of_bound L_lin M fun θ' ↦ ?_
    rw [Real.norm_eq_abs]
    by_cases hθ'0 : θ' = 0
    · rw [hθ'0, map_zero, abs_zero, norm_zero, mul_zero]
    · have hnorm_pos : 0 < ‖θ'‖ := norm_pos_iff.mpr hθ'0
      let u : Θ := ‖θ'‖⁻¹ • θ'
      have hu_norm : ‖u‖ = 1 := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hnorm_pos),
          inv_mul_cancel₀ hnorm_pos.ne']
      have hu_bound := hunit u hu_norm
      have hLu : L_lin u = ‖θ'‖⁻¹ * L_lin θ' := by
        simp [u, map_smul, smul_eq_mul]
      rw [hLu, abs_mul, abs_of_pos (inv_pos.mpr hnorm_pos)] at hu_bound
      have hmul := mul_le_mul_of_nonneg_left hu_bound hnorm_pos.le
      have hcancel : ‖θ'‖ * (‖θ'‖⁻¹ * |L_lin θ'|) = |L_lin θ'| := by
        field_simp [hnorm_pos.ne']
      linarith
  exact exists_subdifferential_of_mem_riskRegArgMin hJ_conv hJ_bot hJ_top hα h_int_emp hL_cont hθ

/-- Subdifferential form of the regularized risk generalization estimate (`main.tex` line 553):
if $\theta^*$ minimizes the population risk $R(\theta)$, $\theta_\alpha$ satisfies the empirical
subdifferential optimality condition with $p_\alpha \in \partial J(\theta_\alpha)$, and
$p^* = F_{L^2}^* z^* \in \partial J(\theta^*)$ for
$z^* \in L^2_{\mathbb{P}_X}(\mathcal{X}; \mathcal{Y})$, then
$$\frac{1}{4}\mathbb{E}_{\mathbb{P}}(\|(F\theta_\alpha)(x) - (F\theta^*)(x)\|^2) +
\alpha d_J^{p_\alpha, p^*}(\theta_\alpha, \theta^*) \le G(\theta_\alpha) + \alpha^2 \|z^*\|^2 +
\frac{1}{2}\mathbb{E}_{\mathbb{P}_{\mathrm{emp}}}(\|(F\theta^*)(x) - y\|^2).$$ -/
theorem risk_generalization_bregman_estimate_of_subdifferential {𝒳 𝒴 Θ : Type*}
    [MeasurableSpace 𝒳] [MeasurableSpace 𝒴] [NormedAddCommGroup Θ] [NormedSpace ℝ Θ]
    [NormedAddCommGroup 𝒴] [InnerProductSpace ℝ 𝒴]
    (F : Θ →ₗ[ℝ] (𝒳 → 𝒴))
    {ℙ ℙ_emp : MeasureTheory.Measure (𝒳 × 𝒴)}
    (F_L2 : Θ →L[ℝ] MeasureTheory.Lp 𝒴 2 (ℙ.map Prod.fst))
    (hF_ae : ∀ θ : Θ, (F_L2 θ : 𝒳 → 𝒴) =ᵐ[ℙ.map Prod.fst] F θ)
    (h_int_P : ∀ θ : Θ, MeasureTheory.Integrable (fun p : 𝒳 × 𝒴 ↦ ‖F θ p.1 - p.2‖ ^ 2) ℙ)
    (h_int_emp : ∀ θ : Θ, MeasureTheory.Integrable (fun p : 𝒳 × 𝒴 ↦ ‖F θ p.1 - p.2‖ ^ 2) ℙ_emp)
    {α : ℝ} {θ_alpha θ_star : Θ} {p_alpha : StrongDual ℝ Θ}
    (z_star : MeasureTheory.Lp 𝒴 2 (ℙ.map Prod.fst))
    (h_opt_star : IsMinOn (fun θ : Θ ↦ ∫ p : 𝒳 × 𝒴, ‖F θ p.1 - p.2‖ ^ 2 ∂ℙ) Set.univ θ_star)
    (h_opt_alpha : ∀ θ' : Θ,
      (∫ p : 𝒳 × 𝒴, inner ℝ (F θ_alpha p.1 - p.2) (F θ' p.1) ∂ℙ_emp) + α * p_alpha θ' = 0) :
    (1 / 4 : ℝ) * (∫ p : 𝒳 × 𝒴, ‖F θ_alpha p.1 - F θ_star p.1‖ ^ 2 ∂ℙ) +
        α * symBregmanDist p_alpha (hilbertBanachAdjoint F_L2 z_star) θ_alpha θ_star ≤
      riskGeneralizationError F ℙ ℙ_emp θ_alpha + α ^ 2 * ‖z_star‖ ^ 2 +
        (1 / 2 : ℝ) * (∫ p : 𝒳 × 𝒴, ‖F θ_star p.1 - p.2‖ ^ 2 ∂ℙ_emp) := by
  let δ : Θ := θ_alpha - θ_star
  have h_orth : ∫ p : 𝒳 × 𝒴, inner ℝ (F θ_star p.1 - p.2) (F δ p.1) ∂ℙ = 0 :=
    (isMinOn_risk_iff_inner_eq_zero h_int_P θ_star).mp h_opt_star δ
  have hP_diff : ∫ p : 𝒳 × 𝒴, ‖F δ p.1‖ ^ 2 ∂ℙ =
      (∫ p : 𝒳 × 𝒴, ‖F θ_alpha p.1 - p.2‖ ^ 2 ∂ℙ) -
        (∫ p : 𝒳 × 𝒴, ‖F θ_star p.1 - p.2‖ ^ 2 ∂ℙ) := by
    have hα_eq : θ_alpha = θ_star + (1 : ℝ) • δ := by simp [δ]
    have hq := risk_quad_expand h_int_P θ_star δ 1
    rw [← hα_eq, h_orth, mul_zero, add_zero, one_pow, one_mul] at hq
    linarith
  have hemp_inner : ∫ p : 𝒳 × 𝒴, inner ℝ (F θ_alpha p.1 - p.2) (F δ p.1) ∂ℙ_emp =
      (1 / 2 : ℝ) * (∫ p : 𝒳 × 𝒴, ‖F θ_alpha p.1 - p.2‖ ^ 2 ∂ℙ_emp) -
        (1 / 2 : ℝ) * (∫ p : 𝒳 × 𝒴, ‖F θ_star p.1 - p.2‖ ^ 2 ∂ℙ_emp) +
        (1 / 2 : ℝ) * (∫ p : 𝒳 × 𝒴, ‖F δ p.1‖ ^ 2 ∂ℙ_emp) := by
    have hst_eq : θ_star = θ_alpha + (-1 : ℝ) • δ := by
      simp only [δ, neg_smul, one_smul]
      abel
    have hq := risk_quad_expand h_int_emp θ_alpha δ (-1)
    rw [← hst_eq] at hq
    linarith
  have hFL2_norm : ‖F_L2 δ‖ ^ 2 = ∫ p : 𝒳 × 𝒴, ‖F δ p.1‖ ^ 2 ∂ℙ := by
    have hL2 : ‖F_L2 δ‖ ^ 2 = ∫ x : 𝒳, ‖F_L2 δ x‖ ^ 2 ∂(ℙ.map Prod.fst) := by
      rw [← real_inner_self_eq_norm_sq, MeasureTheory.L2.inner_def]
      refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
      change inner ℝ (F_L2 δ x) (F_L2 δ x) = ‖F_L2 δ x‖ ^ 2
      exact real_inner_self_eq_norm_sq _
    have hae_norm : (fun x : 𝒳 ↦ ‖F_L2 δ x‖ ^ 2) =ᵐ[ℙ.map Prod.fst] fun x : 𝒳 ↦ ‖F δ x‖ ^ 2 :=
      (hF_ae δ).mono fun x hx ↦ by simp [hx]
    have hasm : AEStronglyMeasurable (fun x : 𝒳 ↦ ‖F δ x‖ ^ 2) (ℙ.map Prod.fst) := by
      have h1 : AEStronglyMeasurable (fun x : 𝒳 ↦ ‖F_L2 δ x‖ ^ 2) (ℙ.map Prod.fst) :=
        (MeasureTheory.Lp.aestronglyMeasurable (F_L2 δ)).norm.pow 2
      exact h1.congr hae_norm
    rw [hL2, integral_congr_ae hae_norm, integral_map measurable_fst.aemeasurable hasm]
  have hp_star_bound : -(α * hilbertBanachAdjoint F_L2 z_star δ) ≤
      (1 / 4 : ℝ) * (∫ p : 𝒳 × 𝒴, ‖F δ p.1‖ ^ 2 ∂ℙ) + α ^ 2 * ‖z_star‖ ^ 2 := by
    rw [hilbertBanachAdjoint_apply_apply]
    have hcs : |inner ℝ (F_L2 δ) z_star| ≤ ‖F_L2 δ‖ * ‖z_star‖ := abs_real_inner_le_norm _ _
    have habs : -(α * inner ℝ (F_L2 δ) z_star) ≤ |α| * (‖F_L2 δ‖ * ‖z_star‖) := by
      calc -(α * inner ℝ (F_L2 δ) z_star)
          ≤ |-(α * inner ℝ (F_L2 δ) z_star)| := le_abs_self _
        _ = |α| * |inner ℝ (F_L2 δ) z_star| := by rw [abs_neg, abs_mul]
        _ ≤ |α| * (‖F_L2 δ‖ * ‖z_star‖) := mul_le_mul_of_nonneg_left hcs (abs_nonneg α)
    have hyoung : |α| * (‖F_L2 δ‖ * ‖z_star‖) ≤
        (1 / 4 : ℝ) * ‖F_L2 δ‖ ^ 2 + α ^ 2 * ‖z_star‖ ^ 2 := by
      have hsq : 0 ≤ ((1 / 2 : ℝ) * ‖F_L2 δ‖ - |α| * ‖z_star‖) ^ 2 := sq_nonneg _
      have ha2 : |α| ^ 2 = α ^ 2 := sq_abs α
      nlinarith
    rw [hFL2_norm] at hyoung
    exact habs.trans hyoung
  have hopt_δ := h_opt_alpha δ
  rw [hemp_inner] at hopt_δ
  have hP_nonneg : 0 ≤ ∫ p : 𝒳 × 𝒴, ‖F θ_star p.1 - p.2‖ ^ 2 ∂ℙ :=
    MeasureTheory.integral_nonneg (μ := ℙ) (fun p ↦ sq_nonneg _)
  have hemp_nonneg : 0 ≤ ∫ p : 𝒳 × 𝒴, ‖F δ p.1‖ ^ 2 ∂ℙ_emp :=
    MeasureTheory.integral_nonneg (μ := ℙ_emp) (fun p ↦ sq_nonneg _)
  have hFδ_eq : (∫ p : 𝒳 × 𝒴, ‖F θ_alpha p.1 - F θ_star p.1‖ ^ 2 ∂ℙ) =
      ∫ p : 𝒳 × 𝒴, ‖F δ p.1‖ ^ 2 ∂ℙ := by
    congr 1
    ext p
    simp [δ, map_sub]
  rw [hFδ_eq, symBregmanDist_apply, sub_apply, riskGeneralizationError_apply]
  change (1 / 4 : ℝ) * (∫ p : 𝒳 × 𝒴, ‖F δ p.1‖ ^ 2 ∂ℙ) +
      α * (p_alpha δ - hilbertBanachAdjoint F_L2 z_star δ) ≤
    ((1 / 2 : ℝ) * ∫ p : 𝒳 × 𝒴, ‖F θ_alpha p.1 - p.2‖ ^ 2 ∂ℙ) -
      ((1 / 2 : ℝ) * ∫ p : 𝒳 × 𝒴, ‖F θ_alpha p.1 - p.2‖ ^ 2 ∂ℙ_emp) +
      α ^ 2 * ‖z_star‖ ^ 2 + (1 / 2 : ℝ) * (∫ p : 𝒳 × 𝒴, ‖F θ_star p.1 - p.2‖ ^ 2 ∂ℙ_emp)
  linarith

/-- Variational regularized risk generalization estimate (`main.tex` line 553): given
$\theta_\alpha \in \Phi_\alpha(\mathbb{P}_{\mathrm{emp}})$, population-risk optimality of
$\theta^*$, and the source condition $p^* = F_{L^2}^* z^* \in \partial J(\theta^*)$, there exists
$p_\alpha \in \partial J(\theta_\alpha)$ with $d_J^{p_\alpha, p^*}(\theta_\alpha, \theta^*) \ge 0$
satisfying the generalization-error Bregman bound. -/
theorem risk_generalization_bregman_estimate {𝒳 𝒴 Θ : Type*} [MeasurableSpace 𝒳]
    [MeasurableSpace 𝒴] [NormedAddCommGroup Θ] [NormedSpace ℝ Θ] [NormedAddCommGroup 𝒴]
    [InnerProductSpace ℝ 𝒴]
    (F : Θ →ₗ[ℝ] (𝒳 → 𝒴))
    {ℙ ℙ_emp : MeasureTheory.Measure (𝒳 × 𝒴)}
    (F_L2 : Θ →L[ℝ] MeasureTheory.Lp 𝒴 2 (ℙ.map Prod.fst))
    (hF_ae : ∀ θ : Θ, (F_L2 θ : 𝒳 → 𝒴) =ᵐ[ℙ.map Prod.fst] F θ)
    (F_emp : Θ →L[ℝ] MeasureTheory.Lp 𝒴 2 ℙ_emp)
    (hF_emp : ∀ θ : Θ, (F_emp θ : 𝒳 × 𝒴 → 𝒴) =ᵐ[ℙ_emp] fun p ↦ F θ p.1)
    {J : Θ → EReal}
    (hJ_conv : Convex ℝ {p : Θ × ℝ | J p.1 ≤ (p.2 : EReal)})
    (hJ_bot : ∀ θ : Θ, J θ ≠ ⊥) (hJ_top : ∃ θ₀ : Θ, J θ₀ ≠ ⊤)
    {α : ℝ} (hα : 0 < α)
    (h_int_P : ∀ θ : Θ, MeasureTheory.Integrable (fun p : 𝒳 × 𝒴 ↦ ‖F θ p.1 - p.2‖ ^ 2) ℙ)
    (h_int_emp : ∀ θ : Θ, MeasureTheory.Integrable (fun p : 𝒳 × 𝒴 ↦ ‖F θ p.1 - p.2‖ ^ 2) ℙ_emp)
    {θ_alpha θ_star : Θ} {z_star : MeasureTheory.Lp 𝒴 2 (ℙ.map Prod.fst)}
    (h_opt_star : IsMinOn (fun θ : Θ ↦ ∫ p : 𝒳 × 𝒴, ‖F θ p.1 - p.2‖ ^ 2 ∂ℙ) Set.univ θ_star)
    (h_opt_alpha : θ_alpha ∈ riskRegArgMin F J α ℙ_emp)
    (hz : hilbertBanachAdjoint F_L2 z_star ∈
      TauCeti.subdifferential (topDualPairing ℝ Θ).flip J θ_star) :
    ∃ p_alpha ∈ TauCeti.subdifferential (topDualPairing ℝ Θ).flip J θ_alpha,
      0 ≤ symBregmanDist p_alpha (hilbertBanachAdjoint F_L2 z_star) θ_alpha θ_star ∧
      (1 / 4 : ℝ) * (∫ p : 𝒳 × 𝒴, ‖F θ_alpha p.1 - F θ_star p.1‖ ^ 2 ∂ℙ) +
          α * symBregmanDist p_alpha (hilbertBanachAdjoint F_L2 z_star) θ_alpha θ_star ≤
        riskGeneralizationError F ℙ ℙ_emp θ_alpha + α ^ 2 * ‖z_star‖ ^ 2 +
          (1 / 2 : ℝ) * (∫ p : 𝒳 × 𝒴, ‖F θ_star p.1 - p.2‖ ^ 2 ∂ℙ_emp) ∧
      (1 / 4 : ℝ) * (∫ p : 𝒳 × 𝒴, ‖F θ_alpha p.1 - F θ_star p.1‖ ^ 2 ∂ℙ) +
          α * symBregmanDist p_alpha (hilbertBanachAdjoint F_L2 z_star) θ_alpha θ_star ≤
        riskGeneralizationError F ℙ ℙ_emp θ_alpha + α ^ 2 * ‖z_star‖ ^ 2 +
          (∫ p : 𝒳 × 𝒴, ‖F θ_star p.1 - p.2‖ ^ 2 ∂ℙ_emp) := by
  obtain ⟨p_alpha, hp_alpha, hopt⟩ :=
    exists_subdifferential_of_mem_riskRegArgMin_of_Lp F_emp hF_emp hJ_conv hJ_bot hJ_top hα
      h_int_emp h_opt_alpha
  have hest := risk_generalization_bregman_estimate_of_subdifferential F F_L2 hF_ae h_int_P
    h_int_emp z_star h_opt_star hopt
  have hemp_nonneg : 0 ≤ ∫ p : 𝒳 × 𝒴, ‖F θ_star p.1 - p.2‖ ^ 2 ∂ℙ_emp :=
    MeasureTheory.integral_nonneg (μ := ℙ_emp) (fun p ↦ sq_nonneg _)
  exact ⟨p_alpha, hp_alpha, symBregmanDist_nonneg hz hp_alpha, hest, by linarith⟩

/-- Empirical-sample specialization of
`Papers.arxiv_2112_04591.risk_generalization_bregman_estimate` for
$\mathbb{P}^N = \frac{1}{N} \sum_{i=1}^N \delta_{(x_i, y_i)}$ (`main.tex` line 553). -/
theorem risk_generalization_bregman_estimate_empirical {𝒳 𝒴 Θ : Type*} [MeasurableSpace 𝒳]
    [MeasurableSpace 𝒴] [MeasurableSingletonClass 𝒳] [MeasurableSingletonClass 𝒴]
    [NormedAddCommGroup Θ] [NormedSpace ℝ Θ] [NormedAddCommGroup 𝒴] [InnerProductSpace ℝ 𝒴]
    {N : ℕ} (F : Θ →ₗ[ℝ] (𝒳 → 𝒴))
    (hF_cont : ∀ x : 𝒳, Continuous (fun θ : Θ ↦ F θ x))
    {ℙ : MeasureTheory.Measure (𝒳 × 𝒴)}
    (F_L2 : Θ →L[ℝ] MeasureTheory.Lp 𝒴 2 (ℙ.map Prod.fst))
    (hF_ae : ∀ θ : Θ, (F_L2 θ : 𝒳 → 𝒴) =ᵐ[ℙ.map Prod.fst] F θ)
    {J : Θ → EReal}
    (hJ_conv : Convex ℝ {p : Θ × ℝ | J p.1 ≤ (p.2 : EReal)})
    (hJ_bot : ∀ θ : Θ, J θ ≠ ⊥) (hJ_top : ∃ θ₀ : Θ, J θ₀ ≠ ⊤)
    {α : ℝ} (hα : 0 < α)
    (h_int_P : ∀ θ : Θ, MeasureTheory.Integrable (fun p : 𝒳 × 𝒴 ↦ ‖F θ p.1 - p.2‖ ^ 2) ℙ)
    (x : Fin N → 𝒳) (y : Fin N → 𝒴)
    {θ_alpha θ_star : Θ} {z_star : MeasureTheory.Lp 𝒴 2 (ℙ.map Prod.fst)}
    (h_opt_star : IsMinOn (fun θ : Θ ↦ ∫ p : 𝒳 × 𝒴, ‖F θ p.1 - p.2‖ ^ 2 ∂ℙ) Set.univ θ_star)
    (h_opt_alpha : θ_alpha ∈ riskRegArgMin F J α (empiricalMeasure x y))
    (hz : hilbertBanachAdjoint F_L2 z_star ∈
      TauCeti.subdifferential (topDualPairing ℝ Θ).flip J θ_star) :
    ∃ p_alpha ∈ TauCeti.subdifferential (topDualPairing ℝ Θ).flip J θ_alpha,
      0 ≤ symBregmanDist p_alpha (hilbertBanachAdjoint F_L2 z_star) θ_alpha θ_star ∧
      (1 / 4 : ℝ) * (∫ p : 𝒳 × 𝒴, ‖F θ_alpha p.1 - F θ_star p.1‖ ^ 2 ∂ℙ) +
          α * symBregmanDist p_alpha (hilbertBanachAdjoint F_L2 z_star) θ_alpha θ_star ≤
        riskGeneralizationError F ℙ (empiricalMeasure x y) θ_alpha + α ^ 2 * ‖z_star‖ ^ 2 +
          (1 / 2 : ℝ) * (∫ p : 𝒳 × 𝒴, ‖F θ_star p.1 - p.2‖ ^ 2 ∂empiricalMeasure x y) := by
  have hint_emp : ∀ θ : Θ,
      MeasureTheory.Integrable (fun p : 𝒳 × 𝒴 ↦ ‖F θ p.1 - p.2‖ ^ 2) (empiricalMeasure x y) :=
    fun θ ↦ integrable_empiricalMeasure x y _
  obtain ⟨p_alpha, hp_alpha, hopt⟩ :=
    exists_subdifferential_of_mem_riskRegArgMin_empirical hF_cont hJ_conv hJ_bot hJ_top hα
      x y h_opt_alpha
  exact ⟨p_alpha, hp_alpha, symBregmanDist_nonneg hz hp_alpha,
    risk_generalization_bregman_estimate_of_subdifferential F F_L2 hF_ae
      h_int_P hint_emp z_star h_opt_star hopt⟩

/-- Counterexample probability measure $\mathbb{P} = \delta_{(1, 2)}$ on
$\{0, 1\} \times \mathbb{R}$ used in
`Papers.arxiv_2112_04591.erratum_thm41_factor_half_counterexample`. -/
noncomputable def cexMeasureP : MeasureTheory.Measure (Fin 2 × ℝ) :=
  MeasureTheory.Measure.dirac ((1 : Fin 2), (2 : ℝ))

private lemma cexMeasureP_map_fst :
    cexMeasureP.map Prod.fst = MeasureTheory.Measure.dirac (1 : Fin 2) :=
  MeasureTheory.Measure.map_dirac ((1 : Fin 2), (2 : ℝ))

/-- Measure-finiteness proof for `cexMeasureP.map Prod.fst`. -/
lemma cexMeasureP_map_fst_ne_top : cexMeasureP.map Prod.fst Set.univ ≠ ⊤ := by
  rw [cexMeasureP_map_fst]
  exact MeasureTheory.measure_ne_top _ _

/-- Constant unit function in $L^2(\mathbb{P}_X)$ for
`Papers.arxiv_2112_04591.erratum_thm41_factor_half_counterexample`. -/
noncomputable def cexUnitLp :
    MeasureTheory.Lp ℝ 2 (cexMeasureP.map Prod.fst) :=
  MeasureTheory.indicatorConstLp 2 MeasurableSet.univ cexMeasureP_map_fst_ne_top (1 : ℝ)

/-- Bounded $L^2(\mathbb{P}_X)$ evaluation operator $\theta \mapsto \theta_1 \cdot \mathbf{1}$
used in `Papers.arxiv_2112_04591.erratum_thm41_factor_half_counterexample`. -/
noncomputable def cexFL2 :
    EuclideanSpace ℝ (Fin 2) →L[ℝ] MeasureTheory.Lp ℝ 2 (cexMeasureP.map Prod.fst) :=
  { toLinearMap :=
      { toFun := fun θ ↦ (θ 1) • cexUnitLp
        map_add' := fun θ₁ θ₂ ↦ by
          change (θ₁ 1 + θ₂ 1) • cexUnitLp = θ₁ 1 • cexUnitLp + θ₂ 1 • cexUnitLp
          exact add_smul _ _ _
        map_smul' := fun c θ ↦ by
          change (c * θ 1) • cexUnitLp = c • (θ 1 • cexUnitLp)
          exact mul_smul _ _ _ }
    cont := (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 1).smul continuous_const }

/-- Counterexample showing that the factor $\frac{1}{2}$ in front of $G(\theta_\alpha)$ in
the regularized risk generalization inequality (`main.tex` line 553) must be $1$: on
$\Theta = \mathbb{R}^2$, $\mathcal{X} = \{0, 1\}$, $\mathcal{Y} = \mathbb{R}$,
$F(\theta)(x) = \theta_x$, $\mathbb{P} = \delta_{(1, 2)}$, $\mathbb{P}^1 = \delta_{(0, 0)}$,
$J(\theta) = \frac{1}{4}(\theta_1 - 2)^2 + \theta_1$, $\alpha = 1$, $\theta^* = (0, 2)$,
$\theta_\alpha = (0, 0)$, and $z^* \equiv 1$, every hypothesis holds, yet for every
$p_\alpha \in \partial J(\theta_\alpha)$, the left-hand side equals $3$ whereas the printed
right-hand side equals $2$. -/
theorem erratum_thm41_factor_half_counterexample :
    let Θ := EuclideanSpace ℝ (Fin 2)
    let F : Θ →ₗ[ℝ] (Fin 2 → ℝ) :=
      { toFun := fun θ x ↦ θ x
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl }
    let x_samp : Fin 1 → Fin 2 := fun _ ↦ 0
    let y_samp : Fin 1 → ℝ := fun _ ↦ 0
    let ℙ_emp : MeasureTheory.Measure (Fin 2 × ℝ) := empiricalMeasure x_samp y_samp
    let J : Θ → EReal := fun θ ↦ (((1 / 4 : ℝ) * (θ 1 - 2) ^ 2 + θ 1 : ℝ) : EReal)
    let θ_star : Θ := !₂[(0 : ℝ), 2]
    let θ_alpha : Θ := 0
    (∀ θ : Θ, (cexFL2 θ : Fin 2 → ℝ) =ᵐ[cexMeasureP.map Prod.fst] F θ) ∧
      Convex ℝ {p : Θ × ℝ | J p.1 ≤ (p.2 : EReal)} ∧
      (∀ θ : Θ, J θ ≠ ⊥) ∧ (∃ θ₀ : Θ, J θ₀ ≠ ⊤) ∧
      IsMinOn (fun θ : Θ ↦ ∫ p : Fin 2 × ℝ, ‖F θ p.1 - p.2‖ ^ 2 ∂cexMeasureP) Set.univ θ_star ∧
      θ_alpha ∈ riskRegArgMin F J 1 ℙ_emp ∧
      hilbertBanachAdjoint cexFL2 cexUnitLp ∈
        TauCeti.subdifferential (topDualPairing ℝ Θ).flip J θ_star ∧
      ∀ p_alpha ∈ TauCeti.subdifferential (topDualPairing ℝ Θ).flip J θ_alpha,
        ¬ ((1 / 4 : ℝ) * (∫ p : Fin 2 × ℝ, ‖F θ_alpha p.1 - F θ_star p.1‖ ^ 2 ∂cexMeasureP) +
            (1 : ℝ) *
              symBregmanDist p_alpha (hilbertBanachAdjoint cexFL2 cexUnitLp) θ_alpha θ_star ≤
          (1 / 2 : ℝ) * riskGeneralizationError F cexMeasureP ℙ_emp θ_alpha +
            (1 : ℝ) ^ 2 * ‖cexUnitLp‖ ^ 2 +
            (∫ p : Fin 2 × ℝ, ‖F θ_star p.1 - p.2‖ ^ 2 ∂ℙ_emp)) := by
  dsimp only
  let Θ := EuclideanSpace ℝ (Fin 2)
  let F : Θ →ₗ[ℝ] (Fin 2 → ℝ) :=
    { toFun := fun θ x ↦ θ x
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  let x_samp : Fin 1 → Fin 2 := fun _ ↦ 0
  let y_samp : Fin 1 → ℝ := fun _ ↦ 0
  let ℙ_emp : MeasureTheory.Measure (Fin 2 × ℝ) := empiricalMeasure x_samp y_samp
  let J : Θ → EReal := fun θ ↦ (((1 / 4 : ℝ) * (θ 1 - 2) ^ 2 + θ 1 : ℝ) : EReal)
  let θ_star : Θ := !₂[(0 : ℝ), 2]
  let θ_alpha : Θ := 0
  have hmap : cexMeasureP.map Prod.fst = MeasureTheory.Measure.dirac (1 : Fin 2) :=
    cexMeasureP_map_fst
  have he_ae : (cexUnitLp : Fin 2 → ℝ) =ᵐ[cexMeasureP.map Prod.fst] fun _ ↦ (1 : ℝ) := by
    refine (MeasureTheory.indicatorConstLp_coeFn).trans ?_
    exact Eventually.of_forall fun _ ↦ by simp
  have hF_ae : ∀ θ : Θ, (cexFL2 θ : Fin 2 → ℝ) =ᵐ[cexMeasureP.map Prod.fst] F θ := by
    intro θ
    have hsmul : (cexFL2 θ : Fin 2 → ℝ) =ᵐ[cexMeasureP.map Prod.fst]
        (θ 1) • (cexUnitLp : Fin 2 → ℝ) :=
      MeasureTheory.Lp.coeFn_smul (θ 1) cexUnitLp
    have h_ev : ((θ 1) • (cexUnitLp : Fin 2 → ℝ)) =ᵐ[cexMeasureP.map Prod.fst]
        fun x : Fin 2 ↦ (θ 1) * 1 := by
      filter_upwards [he_ae] with x hx
      simp [hx]
    have h_dirac : (fun x : Fin 2 ↦ (θ 1) * (1 : ℝ)) =ᵐ[MeasureTheory.Measure.dirac (1 : Fin 2)]
        F θ := by
      rw [Filter.EventuallyEq, MeasureTheory.ae_dirac_iff MeasurableSet.of_discrete]
      change θ 1 * 1 = θ 1
      rw [mul_one]
    exact hsmul.trans (h_ev.trans (by rwa [hmap]))
  have hJ_eq : ∀ θ : Θ, J θ = (((1 / 4 : ℝ) * (θ 1) ^ 2 + 1 : ℝ) : EReal) := by
    intro θ
    simp only [J, EReal.coe_eq_coe_iff]
    ring
  have hconv : Convex ℝ {p : Θ × ℝ | J p.1 ≤ (p.2 : EReal)} := by
    intro p hp q hq a b ha hb hab
    simp only [Set.mem_ofPred_eq, hJ_eq, EReal.coe_le_coe_iff] at hp hq ⊢
    change (1 / 4 : ℝ) * ((a • p.1 + b • q.1) 1) ^ 2 + 1 ≤ a * p.2 + b * q.2
    have hcoord : (a • p.1 + b • q.1) 1 = a * p.1 1 + b * q.1 1 := rfl
    rw [hcoord]
    have hsq : 0 ≤ a * b * (p.1 1 - q.1 1) ^ 2 := by positivity
    have h_alg : (1 / 4 : ℝ) * (a * p.1 1 + b * q.1 1) ^ 2 + 1 =
        (a * ((1 / 4 : ℝ) * (p.1 1) ^ 2 + 1) + b * ((1 / 4 : ℝ) * (q.1 1) ^ 2 + 1)) -
          (1 / 4 : ℝ) * (a * b * (p.1 1 - q.1 1) ^ 2) := by
      have ha_sq : a ^ 2 = a - a * b := by nlinarith
      have hb_sq : b ^ 2 = b - a * b := by nlinarith
      nlinarith
    nlinarith
  have h_opt_star :
      IsMinOn (fun θ : Θ ↦ ∫ p : Fin 2 × ℝ, ‖F θ p.1 - p.2‖ ^ 2 ∂cexMeasureP) Set.univ θ_star := by
    intro θ _
    change (∫ p : Fin 2 × ℝ, ‖F θ_star p.1 - p.2‖ ^ 2 ∂cexMeasureP) ≤
      ∫ p : Fin 2 × ℝ, ‖F θ p.1 - p.2‖ ^ 2 ∂cexMeasureP
    simp only [cexMeasureP, integral_dirac, F]
    have hstar : θ_star 1 = 2 := by simp [θ_star]
    change ‖θ_star 1 - 2‖ ^ 2 ≤ ‖θ 1 - 2‖ ^ 2
    rw [hstar, sub_self, norm_zero, zero_pow (by norm_num : 2 ≠ 0)]
    exact sq_nonneg _
  have h_opt_alpha : θ_alpha ∈ riskRegArgMin F J 1 ℙ_emp := by
    rw [mem_riskRegArgMin_iff]
    intro θ
    simp only [riskRegFunctional_apply, ℙ_emp, integral_empiricalMeasure, F, x_samp, y_samp,
      θ_alpha, hJ_eq]
    rw [← EReal.coe_mul, ← EReal.coe_mul, ← EReal.coe_add, ← EReal.coe_add, EReal.coe_le_coe_iff]
    simp only [Finset.univ_unique, Fin.default_eq_zero, Fin.isValue, Finset.sum_singleton]
    have h_lhs :
        (1 / 2 : ℝ) * (1 / ((1 : ℕ) : ℝ) * ‖F (0 : Θ) 0 - 0‖ ^ 2) +
          1 * ((1 / 4 : ℝ) * (0 : Θ) 1 ^ 2 + 1) = 1 := by
      have hF0 : F (0 : Θ) 0 = 0 := rfl
      have h01 : (0 : Θ) 1 = 0 := rfl
      rw [hF0, h01]
      norm_num
    have h_le1 : 1 ≤
        (1 / 2 : ℝ) * (1 / ((1 : ℕ) : ℝ) * ‖F θ 0 - 0‖ ^ 2) +
          1 * ((1 / 4 : ℝ) * θ 1 ^ 2 + 1) := by
      have h1 : 0 ≤ (1 / 2 : ℝ) * (1 / ((1 : ℕ) : ℝ) * ‖F θ 0 - 0‖ ^ 2) := by positivity
      have h2 : 0 ≤ (1 / 4 : ℝ) * θ 1 ^ 2 := by positivity
      linarith
    exact h_lhs.symm ▸ h_le1
  have h_adj_eval : ∀ θ' : Θ, hilbertBanachAdjoint cexFL2 cexUnitLp θ' = θ' 1 := by
    intro θ'
    rw [hilbertBanachAdjoint_apply_apply]
    change inner ℝ ((θ' 1) • cexUnitLp) cexUnitLp = θ' 1
    rw [inner_smul_left, RCLike.conj_to_real, MeasureTheory.L2.inner_def]
    have hae : (fun x : Fin 2 ↦ inner ℝ (cexUnitLp x) (cexUnitLp x)) =ᵐ[cexMeasureP.map Prod.fst]
        fun _ ↦ (1 : ℝ) := he_ae.mono fun x hx ↦ by simp [hx]
    rw [integral_congr_ae hae, integral_const, hmap]
    simp
  have hz_star : hilbertBanachAdjoint cexFL2 cexUnitLp ∈
      TauCeti.subdifferential (topDualPairing ℝ Θ).flip J θ_star := by
    rw [TauCeti.mem_subdifferential_iff_forall_toReal_add_le _ (fun _ ↦ EReal.coe_ne_bot _)
      (EReal.coe_ne_top _)]
    intro θ _
    rw [LinearMap.flip_apply, topDualPairing_apply, h_adj_eval]
    simp only [EReal.toReal_coe]
    have hstar : θ_star 1 = 2 := by simp [θ_star]
    have hcoord : (θ - θ_star) 1 = θ 1 - 2 := by
      change θ 1 - θ_star 1 = θ 1 - 2
      rw [hstar]
    rw [hstar, hcoord]
    nlinarith [sq_nonneg (θ 1 - 2)]
  refine ⟨hF_ae, hconv, fun _ ↦ EReal.coe_ne_bot _, ⟨0, EReal.coe_ne_top _⟩, h_opt_star,
    h_opt_alpha, hz_star, fun p_alpha hp_alpha hle ↦ ?_⟩
  rw [TauCeti.mem_subdifferential_iff_forall_toReal_add_le _ (fun _ ↦ EReal.coe_ne_bot _)
    (EReal.coe_ne_top _)] at hp_alpha
  have hp_le_zero : ∀ v : Θ, p_alpha v ≤ 0 := by
    intro v
    have hpos : ∀ n : ℕ, p_alpha v - (1 / (4 * ((n : ℝ) + 1))) * (v 1) ^ 2 ≤ 0 := by
      intro n
      let t : ℝ := 1 / ((n : ℝ) + 1)
      have ht : 0 < t := by positivity
      have h1 := hp_alpha (t • v) (EReal.coe_ne_top _)
      simp only [LinearMap.flip_apply, topDualPairing_apply, sub_zero,
        EReal.toReal_coe] at h1
      have hJ0 : (1 / 4 : ℝ) * ((0 : Θ).ofLp 1 - 2) ^ 2 + (0 : Θ).ofLp 1 = 1 := by
        have h01 : (0 : Θ).ofLp 1 = 0 := rfl
        rw [h01]
        norm_num
      have hJt : (1 / 4 : ℝ) * ((t • v).ofLp 1 - 2) ^ 2 + (t • v).ofLp 1 =
          (1 / 4 : ℝ) * (t * v 1) ^ 2 + 1 := by
        have hcoord : (t • v).ofLp 1 = t * v 1 := rfl
        rw [hcoord]
        ring
      change (1 / 4 : ℝ) * ((0 : Θ).ofLp 1 - 2) ^ 2 + (0 : Θ).ofLp 1 + p_alpha (t • v) ≤
          (1 / 4 : ℝ) * ((t • v).ofLp 1 - 2) ^ 2 + (t • v).ofLp 1 at h1
      rw [hJ0, hJt, map_smul, smul_eq_mul] at h1
      have hcomb : t * p_alpha v ≤ t * ((t / 4) * (v 1) ^ 2) := by linarith
      have hdiv := le_of_mul_le_mul_left hcomb ht
      have ht4 : (t / 4) * (v 1) ^ 2 = (1 / (4 * ((n : ℝ) + 1))) * (v 1) ^ 2 := by
        dsimp only [t]
        have hn0 : (n : ℝ) + 1 ≠ 0 := by positivity
        field_simp [hn0]
      linarith
    have htend : Tendsto (fun n : ℕ ↦ p_alpha v - (1 / (4 * ((n : ℝ) + 1))) * (v 1) ^ 2)
        atTop (𝓝 (p_alpha v)) := by
      have h0 : (fun n : ℕ ↦ (1 / (4 * ((n : ℝ) + 1))) * (v 1) ^ 2) =
          fun n : ℕ ↦ (1 / ((n : ℝ) + 1)) * ((1 / 4 : ℝ) * (v 1) ^ 2) := by
        ext n
        have hn0 : (n : ℝ) + 1 ≠ 0 := by positivity
        field_simp [hn0]
      have hlim0 : Tendsto (fun n : ℕ ↦ (1 / (4 * ((n : ℝ) + 1))) * (v 1) ^ 2) atTop (𝓝 0) := by
        rw [h0]
        simpa using tendsto_one_div_add_atTop_nhds_zero_nat.mul_const ((1 / 4 : ℝ) * (v 1) ^ 2)
      simpa using tendsto_const_nhds.sub hlim0
    exact le_of_tendsto htend (Eventually.of_forall hpos)
  have hp_zero : ∀ w : Θ, p_alpha w = 0 := by
    intro w
    have h1 := hp_le_zero w
    have h2 := hp_le_zero (-w)
    rw [map_neg] at h2
    linarith
  have hz_norm : ‖cexUnitLp‖ ^ 2 = 1 := by
    rw [← real_inner_self_eq_norm_sq, MeasureTheory.L2.inner_def]
    have hae : (fun x : Fin 2 ↦ inner ℝ (cexUnitLp x) (cexUnitLp x)) =ᵐ[cexMeasureP.map Prod.fst]
        fun _ ↦ (1 : ℝ) := he_ae.mono fun x hx ↦ by simp [hx]
    rw [integral_congr_ae hae, integral_const, hmap]
    simp
  have hsym :
      symBregmanDist p_alpha (hilbertBanachAdjoint cexFL2 cexUnitLp) θ_alpha θ_star = 2 := by
    rw [symBregmanDist_apply, sub_apply, hp_zero, zero_sub, h_adj_eval]
    have hcoord : (θ_alpha - θ_star) 1 = -2 := by
      change (0 : Θ) 1 - θ_star 1 = -2
      have hstar : θ_star 1 = 2 := by simp [θ_star]
      simp [hstar]
    rw [hcoord]
    ring
  rw [hsym, hz_norm, riskGeneralizationError_apply] at hle
  simp only [cexMeasureP, integral_dirac, integral_empiricalMeasure,
    Finset.univ_unique, Fin.default_eq_zero, Fin.isValue, Finset.sum_singleton] at hle
  have hF00 : F (0 : Θ) 0 = 0 := rfl
  have hF01 : F (0 : Θ) 1 = 0 := rfl
  have hs0 : F θ_star 0 = 0 := by
    have h1 : F θ_star 0 = θ_star.ofLp 0 := rfl
    rw [h1]
    simp [θ_star]
  have hs1 : F θ_star 1 = 2 := by
    have h1 : F θ_star 1 = θ_star.ofLp 1 := rfl
    rw [h1]
    simp [θ_star]
  have h_eval_lhs :
      (1 / 4 : ℝ) * ‖F (0 : Θ) 1 - F θ_star 1‖ ^ 2 + (1 : ℝ) * 2 = 3 := by
    rw [hF01, hs1]
    norm_num
  have h_eval_rhs :
      (1 / 2 : ℝ) * ((1 / 2 : ℝ) * ‖F (0 : Θ) 1 - 2‖ ^ 2 -
        (1 / 2 : ℝ) * ((1 / ((1 : ℕ) : ℝ)) * ‖F (0 : Θ) 0 - 0‖ ^ 2)) +
      (1 : ℝ) ^ 2 * 1 + (1 / ((1 : ℕ) : ℝ)) * ‖F θ_star 0 - 0‖ ^ 2 = 2 := by
    rw [hF00, hF01, hs0]
    norm_num
  have hle_eval : (3 : ℝ) ≤ 2 := by
    calc (3 : ℝ)
        = (1 / 4 : ℝ) * ‖F (0 : Θ) 1 - F θ_star 1‖ ^ 2 + (1 : ℝ) * 2 := h_eval_lhs.symm
      _ ≤ (1 / 2 : ℝ) * ((1 / 2 : ℝ) * ‖F (0 : Θ) 1 - 2‖ ^ 2 -
            (1 / 2 : ℝ) * ((1 / ((1 : ℕ) : ℝ)) * ‖F (0 : Θ) 0 - 0‖ ^ 2)) +
          (1 : ℝ) ^ 2 * 1 + (1 / ((1 : ℕ) : ℝ)) * ‖F θ_star 0 - 0‖ ^ 2 := hle
      _ = 2 := h_eval_rhs
  norm_num at hle_eval

/-! ### Infinite-Dimensional Intended-Domain Witness -/

section InfiniteDimensionalWitness

/-- Probability measure $\mathbb{P} = \delta_{(0, 1)}$ on $\mathbb{N} \times \mathbb{R}$ used in
`Papers.arxiv_2112_04591.l2_risk_generalization_witness`. -/
noncomputable def witMeasureP : MeasureTheory.Measure (ℕ × ℝ) :=
  MeasureTheory.Measure.dirac ((0 : ℕ), (1 : ℝ))

private lemma witMeasureP_map_fst :
    witMeasureP.map Prod.fst = MeasureTheory.Measure.dirac (0 : ℕ) :=
  MeasureTheory.Measure.map_dirac ((0 : ℕ), (1 : ℝ))

/-- Measure-finiteness proof for `witMeasureP.map Prod.fst`. -/
lemma witMeasureP_map_fst_ne_top : witMeasureP.map Prod.fst Set.univ ≠ ⊤ := by
  rw [witMeasureP_map_fst]
  exact MeasureTheory.measure_ne_top _ _

/-- Constant unit function in $L^2(\mathbb{P}_X)$ for
`Papers.arxiv_2112_04591.l2_risk_generalization_witness`. -/
noncomputable def witUnitLp :
    MeasureTheory.Lp ℝ 2 (witMeasureP.map Prod.fst) :=
  MeasureTheory.indicatorConstLp 2 MeasurableSet.univ witMeasureP_map_fst_ne_top (1 : ℝ)

/-- Bounded $L^2(\mathbb{P}_X)$ diagonal evaluation operator $\theta \mapsto \theta_0 \cdot
\mathbf{1}$ used in `Papers.arxiv_2112_04591.l2_risk_generalization_witness`. -/
noncomputable def witFL2 :
    lp (fun _ : ℕ ↦ ℝ) 2 →L[ℝ] MeasureTheory.Lp ℝ 2 (witMeasureP.map Prod.fst) :=
  { toLinearMap :=
      { toFun := fun θ ↦ (lp.evalCLM ℝ (fun _ : ℕ ↦ ℝ) 2 0 θ) • witUnitLp
        map_add' := fun θ₁ θ₂ ↦ by simp [add_smul]
        map_smul' := fun c θ ↦ by simp [mul_smul] }
    cont := (lp.evalCLM ℝ (fun _ : ℕ ↦ ℝ) 2 0).continuous.smul continuous_const }

/-- Intended-domain witness on the infinite-dimensional Hilbert parameter space
$\Theta = \ell^2(\mathbb{N}, \mathbb{R})$ with compact diagonal forward model
$(F\theta)(k) = \frac{1}{k+1} \theta_k$, quadratic penalty $J(\theta) = \frac{1}{2}\|\theta\|^2$,
and source solution $\theta^* = e_0$: verifies that the hypotheses of
`Papers.arxiv_2112_04591.risk_generalization_bregman_estimate_empirical` are jointly inhabited
in infinite dimensions. -/
theorem l2_risk_generalization_witness :
    let Θ := lp (fun _ : ℕ ↦ ℝ) 2
    let F : Θ →ₗ[ℝ] (ℕ → ℝ) :=
      { toFun := fun θ k ↦ (1 / ((k : ℝ) + 1)) * θ k
        map_add' := fun θ₁ θ₂ ↦ by
          ext k
          change (1 / ((k : ℝ) + 1)) * (θ₁ k + θ₂ k) =
            (1 / ((k : ℝ) + 1)) * θ₁ k + (1 / ((k : ℝ) + 1)) * θ₂ k
          ring
        map_smul' := fun c θ ↦ by
          ext k
          change (1 / ((k : ℝ) + 1)) * (c * θ k) = c * ((1 / ((k : ℝ) + 1)) * θ k)
          ring }
    let J : Θ → EReal := fun θ ↦ (((1 / 2 : ℝ) * ‖θ‖ ^ 2 : ℝ) : EReal)
    let x_samp : Fin 1 → ℕ := fun _ ↦ 0
    let y_samp : Fin 1 → ℝ := fun _ ↦ 0
    let θ_star : Θ := lp.single 2 0 (1 : ℝ)
    let θ_alpha : Θ := 0
    (∀ k : ℕ, Continuous (fun θ : Θ ↦ F θ k)) ∧
      (∀ θ : Θ, (witFL2 θ : ℕ → ℝ) =ᵐ[witMeasureP.map Prod.fst] F θ) ∧
      Convex ℝ {p : Θ × ℝ | J p.1 ≤ (p.2 : EReal)} ∧
      (∀ θ : Θ, J θ ≠ ⊥) ∧ (∃ θ₀ : Θ, J θ₀ ≠ ⊤) ∧
      (∀ θ : Θ, MeasureTheory.Integrable (fun p : ℕ × ℝ ↦ ‖F θ p.1 - p.2‖ ^ 2) witMeasureP) ∧
      IsMinOn (fun θ : Θ ↦ ∫ p : ℕ × ℝ, ‖F θ p.1 - p.2‖ ^ 2 ∂witMeasureP) Set.univ θ_star ∧
      θ_alpha ∈ riskRegArgMin F J 1 (empiricalMeasure x_samp y_samp) ∧
      hilbertBanachAdjoint witFL2 witUnitLp ∈
        TauCeti.subdifferential (topDualPairing ℝ Θ).flip J θ_star := by
  dsimp only
  let Θ := lp (fun _ : ℕ ↦ ℝ) 2
  let F : Θ →ₗ[ℝ] (ℕ → ℝ) :=
    { toFun := fun θ k ↦ (1 / ((k : ℝ) + 1)) * θ k
      map_add' := fun θ₁ θ₂ ↦ by
        ext k
        change (1 / ((k : ℝ) + 1)) * (θ₁ k + θ₂ k) =
          (1 / ((k : ℝ) + 1)) * θ₁ k + (1 / ((k : ℝ) + 1)) * θ₂ k
        ring
      map_smul' := fun c θ ↦ by
        ext k
        change (1 / ((k : ℝ) + 1)) * (c * θ k) = c * ((1 / ((k : ℝ) + 1)) * θ k)
        ring }
  let J : Θ → EReal := fun θ ↦ (((1 / 2 : ℝ) * ‖θ‖ ^ 2 : ℝ) : EReal)
  let x_samp : Fin 1 → ℕ := fun _ ↦ 0
  let y_samp : Fin 1 → ℝ := fun _ ↦ 0
  let θ_star : Θ := lp.single 2 0 (1 : ℝ)
  let θ_alpha : Θ := 0
  have hmap : witMeasureP.map Prod.fst = MeasureTheory.Measure.dirac (0 : ℕ) :=
    witMeasureP_map_fst
  have he_ae : (witUnitLp : ℕ → ℝ) =ᵐ[witMeasureP.map Prod.fst] fun _ ↦ (1 : ℝ) := by
    refine (MeasureTheory.indicatorConstLp_coeFn).trans ?_
    exact Eventually.of_forall fun _ ↦ by simp
  have hF_cont : ∀ k : ℕ, Continuous (fun θ : Θ ↦ F θ k) := fun k ↦
    continuous_const.mul (lp.evalCLM ℝ (fun _ : ℕ ↦ ℝ) 2 k).continuous
  have hF_ae : ∀ θ : Θ, (witFL2 θ : ℕ → ℝ) =ᵐ[witMeasureP.map Prod.fst] F θ := by
    intro θ
    have hsmul : (witFL2 θ : ℕ → ℝ) =ᵐ[witMeasureP.map Prod.fst]
        (lp.evalCLM ℝ (fun _ : ℕ ↦ ℝ) 2 0 θ) • (witUnitLp : ℕ → ℝ) :=
      MeasureTheory.Lp.coeFn_smul _ witUnitLp
    have h_ev : ((lp.evalCLM ℝ (fun _ : ℕ ↦ ℝ) 2 0 θ) • (witUnitLp : ℕ → ℝ)) =ᵐ[
        witMeasureP.map Prod.fst] fun _ : ℕ ↦ (lp.evalCLM ℝ (fun _ : ℕ ↦ ℝ) 2 0 θ) * 1 := by
      filter_upwards [he_ae] with k hk
      simp [hk]
    have h_dirac : (fun k : ℕ ↦ (lp.evalCLM ℝ (fun _ : ℕ ↦ ℝ) 2 0 θ) * (1 : ℝ)) =ᵐ[
        MeasureTheory.Measure.dirac (0 : ℕ)] F θ := by
      rw [Filter.EventuallyEq, MeasureTheory.ae_dirac_iff MeasurableSet.of_discrete]
      simp [F, lp.evalCLM_apply]
    exact hsmul.trans (h_ev.trans (by rwa [hmap]))
  have hconv : Convex ℝ {p : Θ × ℝ | J p.1 ≤ (p.2 : EReal)} := by
    intro p hp q hq a b ha hb hab
    simp only [Set.mem_ofPred_eq, J, EReal.coe_le_coe_iff] at hp hq ⊢
    have htri : ‖a • p.1 + b • q.1‖ ≤ a * ‖p.1‖ + b * ‖q.1‖ :=
      (norm_add_le _ _).trans (by rw [norm_smul, norm_smul, Real.norm_of_nonneg ha,
        Real.norm_of_nonneg hb])
    have hsq : ‖a • p.1 + b • q.1‖ ^ 2 ≤ (a * ‖p.1‖ + b * ‖q.1‖) ^ 2 := by
      nlinarith [norm_nonneg (a • p.1 + b • q.1)]
    have hlin : (a * ‖p.1‖ + b * ‖q.1‖) ^ 2 ≤ a * ‖p.1‖ ^ 2 + b * ‖q.1‖ ^ 2 := by
      have h1 : a * b * (‖p.1‖ - ‖q.1‖) ^ 2 ≥ 0 := by positivity
      calc (a * ‖p.1‖ + b * ‖q.1‖) ^ 2
          = (a + b) * (a * ‖p.1‖ ^ 2 + b * ‖q.1‖ ^ 2) - a * b * (‖p.1‖ - ‖q.1‖) ^ 2 := by ring
        _ = a * ‖p.1‖ ^ 2 + b * ‖q.1‖ ^ 2 - a * b * (‖p.1‖ - ‖q.1‖) ^ 2 := by rw [hab, one_mul]
        _ ≤ a * ‖p.1‖ ^ 2 + b * ‖q.1‖ ^ 2 := by linarith
    change (1 / 2 : ℝ) * ‖a • p.1 + b • q.1‖ ^ 2 ≤ a * p.2 + b * q.2
    nlinarith
  have h_int_P : ∀ θ : Θ,
      MeasureTheory.Integrable (fun p : ℕ × ℝ ↦ ‖F θ p.1 - p.2‖ ^ 2) witMeasureP :=
    fun _ ↦ MeasureTheory.integrable_dirac (by simp)
  have h_opt_star :
      IsMinOn (fun θ : Θ ↦ ∫ p : ℕ × ℝ, ‖F θ p.1 - p.2‖ ^ 2 ∂witMeasureP) Set.univ θ_star := by
    intro θ _
    change (∫ p : ℕ × ℝ, ‖F θ_star p.1 - p.2‖ ^ 2 ∂witMeasureP) ≤
      ∫ p : ℕ × ℝ, ‖F θ p.1 - p.2‖ ^ 2 ∂witMeasureP
    simp only [witMeasureP, integral_dirac]
    have hFs : F θ_star 0 = 1 := by
      change (1 / (((0 : ℕ) : ℝ) + 1)) * (lp.single (E := fun _ : ℕ ↦ ℝ) 2 (0 : ℕ) (1 : ℝ)) 0 = 1
      rw [lp.single_apply_self]
      norm_num
    rw [hFs, sub_self, norm_zero, zero_pow (by norm_num : 2 ≠ 0)]
    exact sq_nonneg _
  have h_opt_alpha : θ_alpha ∈ riskRegArgMin F J 1 (empiricalMeasure x_samp y_samp) := by
    rw [mem_riskRegArgMin_iff]
    intro θ
    simp only [riskRegFunctional_apply, integral_empiricalMeasure, x_samp, y_samp, θ_alpha, J]
    rw [← EReal.coe_mul, ← EReal.coe_mul, ← EReal.coe_add, ← EReal.coe_add, EReal.coe_le_coe_iff]
    simp only [Finset.univ_unique, Fin.default_eq_zero, Fin.isValue, Finset.sum_singleton]
    have hF0 : F (0 : Θ) 0 = 0 := by simp [F]
    have hJ0 : (1 / 2 : ℝ) * ‖(0 : Θ)‖ ^ 2 = 0 := by simp
    have h_lhs :
        (1 / 2 : ℝ) * (1 / ((1 : ℕ) : ℝ) * ‖F (0 : Θ) 0 - 0‖ ^ 2) +
          1 * ((1 / 2 : ℝ) * ‖(0 : Θ)‖ ^ 2) = 0 := by
      rw [hF0, hJ0]
      norm_num
    rw [h_lhs]
    positivity
  have hsrc : hilbertBanachAdjoint witFL2 witUnitLp ∈
      TauCeti.subdifferential (topDualPairing ℝ Θ).flip J θ_star := by
    rw [TauCeti.mem_subdifferential_coe_iff]
    intro w
    rw [LinearMap.flip_apply, topDualPairing_apply, hilbertBanachAdjoint_apply_apply]
    have hinner : inner ℝ (witFL2 (w - θ_star)) witUnitLp = inner ℝ θ_star (w - θ_star) := by
      change inner ℝ ((lp.evalCLM ℝ (fun _ : ℕ ↦ ℝ) 2 0 (w - θ_star)) • witUnitLp) witUnitLp =
        inner ℝ θ_star (w - θ_star)
      rw [inner_smul_left, RCLike.conj_to_real, MeasureTheory.L2.inner_def]
      have hae : (fun k : ℕ ↦ inner ℝ (witUnitLp k) (witUnitLp k)) =ᵐ[witMeasureP.map Prod.fst]
          fun _ ↦ (1 : ℝ) := he_ae.mono fun k hk ↦ by simp [hk]
      rw [integral_congr_ae hae, integral_const, hmap, probReal_univ, one_smul, mul_one,
        lp.inner_single_left]
      simp [lp.evalCLM_apply]
    rw [hinner, inner_sub_right, real_inner_self_eq_norm_sq]
    have hcs : inner ℝ θ_star w ≤ ‖θ_star‖ * ‖w‖ := real_inner_le_norm θ_star w
    nlinarith [sq_nonneg (‖w‖ - ‖θ_star‖)]
  exact ⟨hF_cont, hF_ae, hconv, fun _ ↦ EReal.coe_ne_bot _, ⟨0, EReal.coe_ne_top _⟩, h_int_P,
    h_opt_star, h_opt_alpha, hsrc⟩

end InfiniteDimensionalWitness

end RegularizedRiskMinimization

end Papers.arxiv_2112_04591

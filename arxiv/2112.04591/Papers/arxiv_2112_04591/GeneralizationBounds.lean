module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Martin Burger, "Variational Regularization in Inverse Problems and Machine Learning",
arXiv:2112.04591 (v1), https://arxiv.org/abs/2112.04591. Original paper copyright (c) 2021
Martin Burger, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original author is implied. See README.md. -/

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Papers.arxiv_2112_04591.RegularizationBasics
public import Papers.arxiv_2112_04591.VariationalWellPosedness
public import TauCeti.Analysis.Convex.Subdifferential

/-!
# Error Decomposition and Operator-Error Generalization Bounds

This module formalizes Sections 4.1 and 4.2 of Martin Burger, *"Variational Regularization in
Inverse Problems and Machine Learning"* (`arXiv:2112.04591v1`,
`main.tex`, lines 478--533):

1. **Error decomposition and generalization error (Section 4.1, lines 484--513)**:
   - Excess population risk as the zero-subgradient Bregman distance
     $d_{R^*}^0(f(\cdot, \theta), f^*) = R^*(f(\cdot, \theta)) - R^*(f^*)$
     (`Papers.arxiv_2112_04591.functionBregmanAtZero`,
     `Papers.arxiv_2112_04591.zero_mem_subdifferential_iff_isMinOn`,
     `Papers.arxiv_2112_04591.bregmanDist_zero_functionRisk_eq`).
   - Three-term decomposition into generalization error, empirical excess risk (approximation
     term), and sampling error (`Papers.arxiv_2112_04591.functionBregmanAtZero_eq_measure_decomp`,
     `Papers.arxiv_2112_04591.functionBregmanAtZero_eq_error_decomp`,
     `Papers.arxiv_2112_04591.functionBregmanAtZero_param_eq_error_decomp`).
   - Nonpositivity of empirical excess risk under zero empirical risk
     (`Papers.arxiv_2112_04591.empiricalExcessRisk_nonpos_of_zero_risk`) and vanishing
     expectation of the sampling error for identically distributed samples
     (`Papers.arxiv_2112_04591.integral_samplingError_eq_zero`).
2. **Estimates with operator errors and generalization (Section 4.2, lines 514--532)**:
   - Operator generalization error $G(u) = \|Fu - v\|^2 - \|\tilde{F}u - \tilde{v}\|^2$ across
     distinct Hilbert data spaces (`Papers.arxiv_2112_04591.opGeneralizationError`).
   - Optimality identities (`Papers.arxiv_2112_04591.op_error_optimality_identity`,
     `Papers.arxiv_2112_04591.op_error_optimality_identity_general`), the noiseless-data
     Bregman error estimate (`Papers.arxiv_2112_04591.op_error_bregman_estimate`,
     `Papers.arxiv_2112_04591.op_error_bregman_le_of_consistent`), the general noisy-data
     estimate (`Papers.arxiv_2112_04591.op_error_bregman_estimate_noisy`), and a compiling
     counterexample (`Papers.arxiv_2112_04591.erratum_op_error_noiseless_counterexample`)
     for the omitted noiseless hypothesis $v = F u^*$ in `main.tex` lines 520--530.

## Main declarations

- `Papers.arxiv_2112_04591.functionBregmanAtZero`,
  `Papers.arxiv_2112_04591.zero_mem_subdifferential_iff_isMinOn`,
  `Papers.arxiv_2112_04591.bregmanDist_zero_functionRisk_eq`,
  `Papers.arxiv_2112_04591.functionBregmanAtZero_eq_measure_decomp`,
  `Papers.arxiv_2112_04591.functionBregmanAtZero_eq_error_decomp`,
  `Papers.arxiv_2112_04591.functionBregmanAtZero_param_eq_error_decomp`,
  `Papers.arxiv_2112_04591.empiricalExcessRisk_nonpos_of_zero_risk`,
  `Papers.arxiv_2112_04591.integral_samplingError_eq_zero`.
- `Papers.arxiv_2112_04591.opGeneralizationError`,
  `Papers.arxiv_2112_04591.op_error_optimality_identity_general`,
  `Papers.arxiv_2112_04591.op_error_optimality_identity`,
  `Papers.arxiv_2112_04591.op_error_bregman_estimate_of_optimality`,
  `Papers.arxiv_2112_04591.op_error_bregman_estimate`,
  `Papers.arxiv_2112_04591.op_error_bregman_le_of_consistent`,
  `Papers.arxiv_2112_04591.op_error_bregman_estimate_noisy`,
  `Papers.arxiv_2112_04591.erratum_op_error_noiseless_counterexample`.

## Source correspondence

From `main.tex` (Sections 4.1--4.2, lines 478--533):
- Section 4.1 (zero-subgradient Bregman excess risk, three-term error decomposition, and
  vanishing expected sampling error, lines 497--513):
  `functionBregmanAtZero`, `zero_mem_subdifferential_iff_isMinOn`,
  `bregmanDist_zero_functionRisk_eq`, `functionBregmanAtZero_eq_measure_decomp`,
  `functionBregmanAtZero_eq_error_decomp`, `empiricalExcessRisk_nonpos_of_zero_risk`,
  `integral_samplingError_eq_zero`.
- Section 4.2 (operator generalization error, optimality rewrite, Bregman error bounds, and
  consistent-data specialization, lines 520--532):
  `opGeneralizationError`, `op_error_optimality_identity`, `op_error_bregman_estimate`,
  `op_error_bregman_le_of_consistent`, `op_error_bregman_estimate_noisy`,
  `erratum_op_error_noiseless_counterexample`.

## Formalization notes

One statement discrepancy in Section 4.2 of `arXiv:2112.04591v1` is repaired and documented:
- **Unstated noiseless-data hypothesis $v = F u^*$ in Section 4.2 (`main.tex` lines 520--530)**:
  The compiled presentation defines $G(u) = \|Fu - v\|^2 - \|\tilde{F}u - \tilde{v}\|^2$ and
  derives $F^* F(u_\alpha - u^*) + \alpha(p_\alpha - p^*) = F^*(Fu_\alpha - v) -
  \tilde{F}^*(\tilde{F}u_\alpha - \tilde{v}) - \alpha F^* z^*$ and the resulting Bregman bound
  without stating $v = F u^*$. On $\mathcal{U} = \mathcal{V} = \tilde{\mathcal{V}} = \mathbb{R}$
  with $F = \mathrm{id}$, $\tilde{F} = 0$, $J(u) = \frac{1}{2}u^2$ (convex, proper, nonnegative,
  with bounded sublevel sets), $u^* = 1$, $v = 0$, $\tilde{v} = 0$, $u_\alpha = 0$, $z^* = 1$,
  and $\alpha = 1$, all compiled hypotheses hold, yet the left-hand side equals $5/4$ while the
  right-hand side equals $1$. Adding $v = F u^*$ (or including the data-error term
  $\frac{3}{2}\|F u^* - v\|^2$ in `op_error_bregman_estimate_noisy`) restores validity.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Topology

namespace Papers.arxiv_2112_04591

/-! ### Section 4.1: Error Decomposition and Generalization Error -/

section ErrorDecomposition

/-- Excess function-space population risk $d_{R^*}^0(g, f^*) = R^*(g) - R^*(f^*)$ relative to
an ideal population-risk minimizer $f^*$. -/
noncomputable def functionBregmanAtZero {𝒳 𝒴 : Type*} [MeasurableSpace 𝒳] [MeasurableSpace 𝒴]
    (ℓ : 𝒴 → 𝒴 → ℝ) (ℙ : MeasureTheory.Measure (𝒳 × 𝒴)) (g f_star : 𝒳 → 𝒴) : ℝ :=
  functionRisk ℓ ℙ g - functionRisk ℓ ℙ f_star

/-- Definitional unfolding of `Papers.arxiv_2112_04591.functionBregmanAtZero`. -/
lemma functionBregmanAtZero_def {𝒳 𝒴 : Type*} [MeasurableSpace 𝒳] [MeasurableSpace 𝒴]
    (ℓ : 𝒴 → 𝒴 → ℝ) (ℙ : MeasureTheory.Measure (𝒳 × 𝒴)) (g f_star : 𝒳 → 𝒴) :
    functionBregmanAtZero ℓ ℙ g f_star = functionRisk ℓ ℙ g - functionRisk ℓ ℙ f_star := rfl

/-- Pointwise evaluation of `Papers.arxiv_2112_04591.functionBregmanAtZero`. -/
@[simp, grind =]
lemma functionBregmanAtZero_apply {𝒳 𝒴 : Type*} [MeasurableSpace 𝒳] [MeasurableSpace 𝒴]
    (ℓ : 𝒴 → 𝒴 → ℝ) (ℙ : MeasureTheory.Measure (𝒳 × 𝒴)) (g f_star : 𝒳 → 𝒴) :
    functionBregmanAtZero ℓ ℙ g f_star = functionRisk ℓ ℙ g - functionRisk ℓ ℙ f_star := rfl

/-- When $f^*$ is a global minimizer of the population risk $R^*$, the excess risk
$d_{R^*}^0(g, f^*)$ is nonnegative. -/
theorem functionBregmanAtZero_nonneg_of_isMinOn {𝒳 𝒴 : Type*} [MeasurableSpace 𝒳]
    [MeasurableSpace 𝒴] {ℓ : 𝒴 → 𝒴 → ℝ} {ℙ : MeasureTheory.Measure (𝒳 × 𝒴)}
    {f_star : 𝒳 → 𝒴} (hf : IsMinOn (functionRisk ℓ ℙ) Set.univ f_star) (g : 𝒳 → 𝒴) :
    0 ≤ functionBregmanAtZero ℓ ℙ g f_star :=
  sub_nonneg.mpr (hf (Set.mem_univ g))

/-- Characterization of zero subgradient membership: for any real-valued functional
$S : \mathcal{F} \to \mathbb{R}$ on a real normed space, $0 \in \partial S(f^*)$ if and only if
$f^*$ is a global minimizer of $S$. -/
theorem zero_mem_subdifferential_iff_isMinOn {ℱ : Type*} [NormedAddCommGroup ℱ] [NormedSpace ℝ ℱ]
    (S : ℱ → ℝ) (f_star : ℱ) :
    (0 : StrongDual ℝ ℱ) ∈
        TauCeti.subdifferential (topDualPairing ℝ ℱ).flip (fun g : ℱ ↦ (S g : EReal)) f_star ↔
      IsMinOn S Set.univ f_star := by
  rw [TauCeti.mem_subdifferential_coe_iff]
  simp only [LinearMap.flip_apply, topDualPairing_apply, zero_apply, add_zero, isMinOn_univ_iff]

/-- The generalized Bregman distance $d_S^0(g, f^*)$ at the zero subgradient $0 \in \partial S(f^*)$
equals the excess value $S(g) - S(f^*)$. -/
theorem bregmanDist_zero_eq_coe_sub {ℱ : Type*} [NormedAddCommGroup ℱ] [NormedSpace ℝ ℱ]
    (S : ℱ → ℝ) (g f_star : ℱ) :
    bregmanDist (fun h : ℱ ↦ (S h : EReal)) 0 g f_star = ((S g - S f_star : ℝ) : EReal) := by
  simp [bregmanDist_apply, ← EReal.coe_sub]

/-- On a normed function space $\mathcal{F}$ mapped into $\mathcal{X} \to \mathcal{Y}$, the
generalized Bregman distance $d_{R^*}^0(g, f^*)$ at $0 \in \partial R^*(f^*)$ coincides with
`Papers.arxiv_2112_04591.functionBregmanAtZero`. -/
theorem bregmanDist_zero_functionRisk_eq {𝒳 𝒴 ℱ : Type*} [MeasurableSpace 𝒳] [MeasurableSpace 𝒴]
    [NormedAddCommGroup ℱ] [NormedSpace ℝ ℱ] (ℓ : 𝒴 → 𝒴 → ℝ)
    (ℙ : MeasureTheory.Measure (𝒳 × 𝒴)) (toFun : ℱ → 𝒳 → 𝒴) (g f_star : ℱ) :
    bregmanDist (fun h : ℱ ↦ (functionRisk ℓ ℙ (toFun h) : EReal)) 0 g f_star =
      ((functionBregmanAtZero ℓ ℙ (toFun g) (toFun f_star) : ℝ) : EReal) := by
  rw [bregmanDist_zero_eq_coe_sub, functionBregmanAtZero_apply]

/-- Measure-level three-term error decomposition: for any empirical or perturbed distribution
$\mathbb{P}_{\mathrm{emp}}$, $d_{R^*}^0(g, f^*)$ decomposes into the generalization gap, the
empirical excess risk, and the sampling error at $f^*$. -/
theorem functionBregmanAtZero_eq_measure_decomp {𝒳 𝒴 : Type*} [MeasurableSpace 𝒳]
    [MeasurableSpace 𝒴] (ℓ : 𝒴 → 𝒴 → ℝ) (ℙ ℙ_emp : MeasureTheory.Measure (𝒳 × 𝒴))
    (g f_star : 𝒳 → 𝒴) :
    functionBregmanAtZero ℓ ℙ g f_star =
      (functionRisk ℓ ℙ g - functionRisk ℓ ℙ_emp g) +
        (functionRisk ℓ ℙ_emp g - functionRisk ℓ ℙ_emp f_star) +
        (functionRisk ℓ ℙ_emp f_star - functionRisk ℓ ℙ f_star) := by
  simp only [functionBregmanAtZero_apply]
  ring

/-- Sample-level three-term error decomposition for a parametrized predictor $f_\theta$ and finite
sample $(x_i, y_i)_{i=1}^N$. -/
theorem functionBregmanAtZero_eq_error_decomp {𝒳 𝒴 Θ : Type*} [MeasurableSpace 𝒳]
    [MeasurableSpace 𝒴] [MeasurableSingletonClass 𝒳] [MeasurableSingletonClass 𝒴] {N : ℕ}
    (ℓ : 𝒴 → 𝒴 → ℝ) (f : Θ → 𝒳 → 𝒴) (ℙ : MeasureTheory.Measure (𝒳 × 𝒴))
    (x : Fin N → 𝒳) (y : Fin N → 𝒴) (θ : Θ) (f_star : 𝒳 → 𝒴) :
    functionBregmanAtZero ℓ ℙ (f θ) f_star =
      generalizationError ℓ f ℙ x y θ +
        (empiricalRisk ℓ f x y θ - (1 / (N : ℝ)) * ∑ i : Fin N, ℓ (f_star (x i)) (y i)) +
        ((1 / (N : ℝ)) * ∑ i : Fin N, ℓ (f_star (x i)) (y i) - functionRisk ℓ ℙ f_star) := by
  have heval1 : functionRisk ℓ (empiricalMeasure x y) (f θ) = empiricalRisk ℓ f x y θ := by
    rw [functionRisk_apply, integral_empiricalMeasure, empiricalRisk_apply]
  have heval2 : functionRisk ℓ (empiricalMeasure x y) f_star =
      (1 / (N : ℝ)) * ∑ i : Fin N, ℓ (f_star (x i)) (y i) := by
    rw [functionRisk_apply, integral_empiricalMeasure]
  rw [functionBregmanAtZero_eq_measure_decomp ℓ ℙ (empiricalMeasure x y) (f θ) f_star,
    heval1, heval2, ← populationRisk_eq_functionRisk, ← generalizationError_apply]

/-- Parametric three-term error decomposition when the ideal predictor $f^* = f_{\theta^*}$ lies
in the model class. -/
theorem functionBregmanAtZero_param_eq_error_decomp {𝒳 𝒴 Θ : Type*} [MeasurableSpace 𝒳]
    [MeasurableSpace 𝒴] [MeasurableSingletonClass 𝒳] [MeasurableSingletonClass 𝒴] {N : ℕ}
    (ℓ : 𝒴 → 𝒴 → ℝ) (f : Θ → 𝒳 → 𝒴) (ℙ : MeasureTheory.Measure (𝒳 × 𝒴))
    (x : Fin N → 𝒳) (y : Fin N → 𝒴) (θ θ_star : Θ) :
    functionBregmanAtZero ℓ ℙ (f θ) (f θ_star) =
      generalizationError ℓ f ℙ x y θ +
        (empiricalRisk ℓ f x y θ - empiricalRisk ℓ f x y θ_star) +
        (empiricalRisk ℓ f x y θ_star - populationRisk ℓ f ℙ θ_star) := by
  rw [functionBregmanAtZero_eq_error_decomp ℓ f ℙ x y θ (f θ_star), ← empiricalRisk_apply,
    ← populationRisk_eq_functionRisk]

/-- Nonpositivity of the empirical excess risk whenever $g$ achieves empirical risk at most that
of $f^*$. -/
theorem empiricalExcessRisk_nonpos_of_le {𝒳 𝒴 : Type*} [MeasurableSpace 𝒳] [MeasurableSpace 𝒴]
    {ℓ : 𝒴 → 𝒴 → ℝ} {ℙ_emp : MeasureTheory.Measure (𝒳 × 𝒴)} {g f_star : 𝒳 → 𝒴}
    (hle : functionRisk ℓ ℙ_emp g ≤ functionRisk ℓ ℙ_emp f_star) :
    functionRisk ℓ ℙ_emp g - functionRisk ℓ ℙ_emp f_star ≤ 0 :=
  sub_nonpos.mpr hle

/-- In an interpolating regime with zero empirical risk on $g$ and nonnegative loss at $f^*$, the
empirical excess risk is nonpositive. -/
theorem empiricalExcessRisk_nonpos_of_zero_risk {𝒳 𝒴 : Type*} [MeasurableSpace 𝒳]
    [MeasurableSpace 𝒴] {ℓ : 𝒴 → 𝒴 → ℝ} {ℙ_emp : MeasureTheory.Measure (𝒳 × 𝒴)}
    {g f_star : 𝒳 → 𝒴} (hzero : functionRisk ℓ ℙ_emp g = 0)
    (hnonneg : ∀ p : 𝒳 × 𝒴, 0 ≤ ℓ (f_star p.1) p.2) :
    functionRisk ℓ ℙ_emp g - functionRisk ℓ ℙ_emp f_star ≤ 0 := by
  refine empiricalExcessRisk_nonpos_of_le ?_
  rw [hzero, functionRisk_apply]
  exact integral_nonneg hnonneg

/-- Vanishing expectation of the sampling error: for any $N \ge 1$ identically distributed sample
pairs $Z_i : \Omega \to \mathcal{X} \times \mathcal{Y}$ with marginal distribution $\mathbb{P}$,
the expectation of $\mathbb{E}_{(x,y)\sim\mathbb{P}^N}(\ell(f^*(x), y)) -
\mathbb{E}_{(x,y)\sim\mathbb{P}}(\ell(f^*(x), y))$ over the random draw vanishes. -/
theorem integral_samplingError_eq_zero {𝒳 𝒴 Ω : Type*} [MeasurableSpace 𝒳] [MeasurableSpace 𝒴]
    [MeasurableSingletonClass 𝒳] [MeasurableSingletonClass 𝒴] [MeasureTheory.MeasureSpace Ω]
    [MeasureTheory.IsProbabilityMeasure (MeasureTheory.volume : MeasureTheory.Measure Ω)]
    {N : ℕ} [NeZero N] (ℓ : 𝒴 → 𝒴 → ℝ) (ℙ : MeasureTheory.Measure (𝒳 × 𝒴))
    (f_star : 𝒳 → 𝒴) (Z : Fin N → Ω → 𝒳 × 𝒴)
    (hmeas : ∀ i : Fin N, Measurable (Z i))
    (hdist : ∀ i : Fin N, MeasureTheory.Measure.map (Z i) MeasureTheory.volume = ℙ)
    (hint : MeasureTheory.Integrable (fun p : 𝒳 × 𝒴 ↦ ℓ (f_star p.1) p.2) ℙ) :
    ∫ ω : Ω,
      (functionRisk ℓ (empiricalMeasure (fun i ↦ (Z i ω).1) (fun i ↦ (Z i ω).2)) f_star -
        functionRisk ℓ ℙ f_star) ∂MeasureTheory.volume = 0 := by
  let φ : 𝒳 × 𝒴 → ℝ := fun p ↦ ℓ (f_star p.1) p.2
  have hint_i : ∀ i : Fin N, MeasureTheory.Integrable (fun ω : Ω ↦ φ (Z i ω))
      MeasureTheory.volume := by
    intro i
    have h1 : MeasureTheory.Integrable φ
        (MeasureTheory.Measure.map (Z i) MeasureTheory.volume) := by
      rwa [hdist i]
    exact (integrable_map_measure h1.aestronglyMeasurable (hmeas i).aemeasurable).mp h1
  have h_eval : ∀ ω : Ω,
      functionRisk ℓ (empiricalMeasure (fun i ↦ (Z i ω).1) (fun i ↦ (Z i ω).2)) f_star =
        (1 / (N : ℝ)) * ∑ i : Fin N, φ (Z i ω) := by
    intro ω
    rw [functionRisk_apply, integral_empiricalMeasure]
  have hint_sum : MeasureTheory.Integrable (fun ω : Ω ↦ ∑ i : Fin N, φ (Z i ω))
      MeasureTheory.volume := by
    have h_ind : ∀ s : Finset (Fin N),
        MeasureTheory.Integrable (fun ω : Ω ↦ ∑ i ∈ s, φ (Z i ω)) MeasureTheory.volume := by
      intro s
      refine Finset.induction_on s (integrable_zero _ _ _) ?_
      intro a s' ha ih
      have hfun : (fun ω : Ω ↦ ∑ i ∈ insert a s', φ (Z i ω)) =
          fun ω : Ω ↦ φ (Z a ω) + ∑ i ∈ s', φ (Z i ω) := by
        ext ω
        exact Finset.sum_insert ha
      rw [hfun]
      exact (hint_i a).add ih
    exact h_ind Finset.univ
  have h_sum_int :
      MeasureTheory.Integrable (fun ω : Ω ↦ (1 / (N : ℝ)) * ∑ i : Fin N, φ (Z i ω))
        MeasureTheory.volume := hint_sum.const_mul (1 / (N : ℝ))
  have h_int_i : ∀ i : Fin N,
      ∫ ω : Ω, φ (Z i ω) ∂MeasureTheory.volume = functionRisk ℓ ℙ f_star := by
    intro i
    have hasm : AEStronglyMeasurable φ
        (MeasureTheory.Measure.map (Z i) MeasureTheory.volume) := by
      rw [hdist i]
      exact hint.aestronglyMeasurable
    rw [← integral_map (hmeas i).aemeasurable hasm, hdist i, functionRisk_apply]
  have h_int_sum : ∫ ω : Ω, (∑ i : Fin N, φ (Z i ω)) ∂MeasureTheory.volume =
      ∑ i : Fin N, ∫ ω : Ω, φ (Z i ω) ∂MeasureTheory.volume := by
    have h_ind : ∀ s : Finset (Fin N),
        (∀ i ∈ s, MeasureTheory.Integrable (fun ω : Ω ↦ φ (Z i ω)) MeasureTheory.volume) →
        ∫ ω : Ω, (∑ i ∈ s, φ (Z i ω)) ∂MeasureTheory.volume =
          ∑ i ∈ s, ∫ ω : Ω, φ (Z i ω) ∂MeasureTheory.volume := by
      intro s
      refine Finset.induction_on s (fun _ ↦ by simp) ?_
      intro a s' ha ih hs
      have hfun : (fun ω : Ω ↦ ∑ i ∈ insert a s', φ (Z i ω)) =
          fun ω : Ω ↦ φ (Z a ω) + ∑ i ∈ s', φ (Z i ω) := by
        ext ω
        exact Finset.sum_insert ha
      have ha_int : MeasureTheory.Integrable (fun ω : Ω ↦ φ (Z a ω)) MeasureTheory.volume :=
        hs a (Finset.mem_insert_self a s')
      have hs'_int : MeasureTheory.Integrable (fun ω : Ω ↦ ∑ i ∈ s', φ (Z i ω))
          MeasureTheory.volume := by
        clear ih
        refine Finset.induction_on s' (integrable_zero _ _ _) ?_
        intro b t hb iht
        have hf : (fun ω : Ω ↦ ∑ i ∈ insert b t, φ (Z i ω)) =
            fun ω : Ω ↦ φ (Z b ω) + ∑ i ∈ t, φ (Z i ω) := by
          ext ω
          exact Finset.sum_insert hb
        rw [hf]
        exact (hint_i b).add iht
      rw [hfun, integral_add ha_int hs'_int, Finset.sum_insert ha,
        ih (fun i hi ↦ hs i (Finset.mem_insert_of_mem hi))]
    exact h_ind Finset.univ (fun i _ ↦ hint_i i)
  simp_rw [h_eval]
  rw [integral_sub h_sum_int (integrable_const _), integral_const_mul, h_int_sum]
  simp_rw [h_int_i]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    integral_const, probReal_univ, one_smul]
  have hN : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  field_simp [hN]
  ring

end ErrorDecomposition

/-! ### Section 4.2: Estimates with Operator Errors and Generalization -/

section OperatorErrors

/-- Operator generalization error $G(u) = \|F u - v\|^2 - \|\tilde{F} u - \tilde{v}\|^2$
comparing forward predictions under $F : \mathcal{U} \toL[\mathbb{R}] \mathcal{V}$ and
$\tilde{F} : \mathcal{U} \toL[\mathbb{R}] \tilde{\mathcal{V}}$ across possibly distinct Hilbert
spaces $\mathcal{V}$ and $\tilde{\mathcal{V}}$. -/
def opGeneralizationError {𝒰 𝒱 𝒱_tilde : Type*} [NormedAddCommGroup 𝒰] [NormedSpace ℝ 𝒰]
    [NormedAddCommGroup 𝒱] [InnerProductSpace ℝ 𝒱]
    [NormedAddCommGroup 𝒱_tilde] [InnerProductSpace ℝ 𝒱_tilde]
    (F : 𝒰 →L[ℝ] 𝒱) (v : 𝒱) (F_tilde : 𝒰 →L[ℝ] 𝒱_tilde) (v_tilde : 𝒱_tilde) (u : 𝒰) : ℝ :=
  ‖F u - v‖ ^ 2 - ‖F_tilde u - v_tilde‖ ^ 2

/-- Definitional unfolding of `Papers.arxiv_2112_04591.opGeneralizationError`. -/
lemma opGeneralizationError_def {𝒰 𝒱 𝒱_tilde : Type*} [NormedAddCommGroup 𝒰] [NormedSpace ℝ 𝒰]
    [NormedAddCommGroup 𝒱] [InnerProductSpace ℝ 𝒱]
    [NormedAddCommGroup 𝒱_tilde] [InnerProductSpace ℝ 𝒱_tilde]
    (F : 𝒰 →L[ℝ] 𝒱) (v : 𝒱) (F_tilde : 𝒰 →L[ℝ] 𝒱_tilde) (v_tilde : 𝒱_tilde) :
    opGeneralizationError F v F_tilde v_tilde =
      fun u ↦ ‖F u - v‖ ^ 2 - ‖F_tilde u - v_tilde‖ ^ 2 := rfl

/-- Pointwise evaluation of `Papers.arxiv_2112_04591.opGeneralizationError`. -/
@[simp, grind =]
lemma opGeneralizationError_apply {𝒰 𝒱 𝒱_tilde : Type*} [NormedAddCommGroup 𝒰] [NormedSpace ℝ 𝒰]
    [NormedAddCommGroup 𝒱] [InnerProductSpace ℝ 𝒱]
    [NormedAddCommGroup 𝒱_tilde] [InnerProductSpace ℝ 𝒱_tilde]
    (F : 𝒰 →L[ℝ] 𝒱) (v : 𝒱) (F_tilde : 𝒰 →L[ℝ] 𝒱_tilde) (v_tilde : 𝒱_tilde) (u : 𝒰) :
    opGeneralizationError F v F_tilde v_tilde u =
      ‖F u - v‖ ^ 2 - ‖F_tilde u - v_tilde‖ ^ 2 := rfl

/-- General operator-error optimality identity without assuming $v = F u^*$: when
$\tilde{F}^*(\tilde{F} u_\alpha - \tilde{v}) + \alpha p_\alpha = 0$ and $p^* = F^* z^*$,
$F^* F(u_\alpha - u^*) + \alpha(p_\alpha - p^*) = F^*(F u_\alpha - v) -
\tilde{F}^*(\tilde{F} u_\alpha - \tilde{v}) - \alpha F^* z^* - F^*(F u^* - v)$. -/
theorem op_error_optimality_identity_general {𝒰 𝒱 𝒱_tilde : Type*} [NormedAddCommGroup 𝒰]
    [NormedSpace ℝ 𝒰] [NormedAddCommGroup 𝒱] [InnerProductSpace ℝ 𝒱]
    [NormedAddCommGroup 𝒱_tilde] [InnerProductSpace ℝ 𝒱_tilde]
    (F : 𝒰 →L[ℝ] 𝒱) (v : 𝒱) (F_tilde : 𝒰 →L[ℝ] 𝒱_tilde) (v_tilde : 𝒱_tilde)
    {α : ℝ} {u_alpha u_star : 𝒰} {p_alpha : StrongDual ℝ 𝒰} (z_star : 𝒱)
    (hopt : hilbertBanachAdjoint F_tilde (F_tilde u_alpha - v_tilde) + α • p_alpha = 0) :
    (hilbertBanachAdjoint F).comp F (u_alpha - u_star) +
        α • (p_alpha - hilbertBanachAdjoint F z_star) =
      hilbertBanachAdjoint F (F u_alpha - v) -
        hilbertBanachAdjoint F_tilde (F_tilde u_alpha - v_tilde) -
        α • hilbertBanachAdjoint F z_star -
        hilbertBanachAdjoint F (F u_star - v) := by
  have hp : α • p_alpha = -hilbertBanachAdjoint F_tilde (F_tilde u_alpha - v_tilde) :=
    eq_neg_of_add_eq_zero_right hopt
  ext w
  simp only [ContinuousLinearMap.comp_apply, add_apply, sub_apply, smul_apply, smul_eq_mul,
    hilbertBanachAdjoint_apply_apply]
  have hp_w : α * p_alpha w = -inner ℝ (F_tilde w) (F_tilde u_alpha - v_tilde) := by
    have h1 := DFunLike.congr_fun hp w
    rw [smul_apply, neg_apply, hilbertBanachAdjoint_apply_apply, smul_eq_mul] at h1
    exact h1
  have hdiff : F (u_alpha - u_star) = (F u_alpha - v) - (F u_star - v) := by
    rw [map_sub]
    abel
  have hp_w' : α * (p_alpha w - inner ℝ (F w) z_star) =
      -inner ℝ (F_tilde w) (F_tilde u_alpha - v_tilde) - α * inner ℝ (F w) z_star := by
    linarith [hp_w]
  rw [hp_w', hdiff, inner_sub_right]
  ring

/-- Operator-error optimality identity under exact ideal data $v = F u^*$:
$F^* F(u_\alpha - u^*) + \alpha(p_\alpha - p^*) = F^*(F u_\alpha - v) -
\tilde{F}^*(\tilde{F} u_\alpha - \tilde{v}) - \alpha F^* z^*$. -/
theorem op_error_optimality_identity {𝒰 𝒱 𝒱_tilde : Type*} [NormedAddCommGroup 𝒰]
    [NormedSpace ℝ 𝒰] [NormedAddCommGroup 𝒱] [InnerProductSpace ℝ 𝒱]
    [NormedAddCommGroup 𝒱_tilde] [InnerProductSpace ℝ 𝒱_tilde]
    (F : 𝒰 →L[ℝ] 𝒱) {v : 𝒱} (F_tilde : 𝒰 →L[ℝ] 𝒱_tilde) (v_tilde : 𝒱_tilde)
    {α : ℝ} {u_alpha u_star : 𝒰} {p_alpha : StrongDual ℝ 𝒰} (z_star : 𝒱)
    (hv : F u_star = v)
    (hopt : hilbertBanachAdjoint F_tilde (F_tilde u_alpha - v_tilde) + α • p_alpha = 0) :
    (hilbertBanachAdjoint F).comp F (u_alpha - u_star) +
        α • (p_alpha - hilbertBanachAdjoint F z_star) =
      hilbertBanachAdjoint F (F u_alpha - v) -
        hilbertBanachAdjoint F_tilde (F_tilde u_alpha - v_tilde) -
        α • hilbertBanachAdjoint F z_star := by
  rw [op_error_optimality_identity_general F v F_tilde v_tilde z_star hopt, hv, sub_self, map_zero,
    sub_zero]

private lemma op_tilde_inner_bound {𝒰 𝒱_tilde : Type*} [NormedAddCommGroup 𝒰] [NormedSpace ℝ 𝒰]
    [NormedAddCommGroup 𝒱_tilde] [InnerProductSpace ℝ 𝒱_tilde]
    (F_tilde : 𝒰 →L[ℝ] 𝒱_tilde) (v_tilde : 𝒱_tilde) (u_alpha u_star : 𝒰) :
    -inner ℝ (F_tilde (u_alpha - u_star)) (F_tilde u_alpha - v_tilde) ≤
      -(1 / 2 : ℝ) * ‖F_tilde u_alpha - v_tilde‖ ^ 2 +
        (1 / 2 : ℝ) * ‖F_tilde u_star - v_tilde‖ ^ 2 := by
  have hdiff : F_tilde (u_alpha - u_star) =
      (F_tilde u_alpha - v_tilde) - (F_tilde u_star - v_tilde) := by
    rw [map_sub]
    abel
  have hcs : inner ℝ (F_tilde u_star - v_tilde) (F_tilde u_alpha - v_tilde) ≤
      ‖F_tilde u_star - v_tilde‖ * ‖F_tilde u_alpha - v_tilde‖ := real_inner_le_norm _ _
  rw [hdiff, inner_sub_left, real_inner_self_eq_norm_sq]
  nlinarith [sq_nonneg (‖F_tilde u_alpha - v_tilde‖ - ‖F_tilde u_star - v_tilde‖)]

private lemma op_source_inner_bound {𝒰 𝒱 : Type*} [NormedAddCommGroup 𝒰] [NormedSpace ℝ 𝒰]
    [NormedAddCommGroup 𝒱] [InnerProductSpace ℝ 𝒱]
    (F : 𝒰 →L[ℝ] 𝒱) (α c : ℝ) (hc : 0 < c) (u_alpha u_star : 𝒰) (z_star : 𝒱) :
    -(α * inner ℝ (F (u_alpha - u_star)) z_star) ≤
      (1 / c) * α ^ 2 * ‖z_star‖ ^ 2 + (c / 4) * ‖F (u_alpha - u_star)‖ ^ 2 := by
  have hcs : |inner ℝ (F (u_alpha - u_star)) z_star| ≤ ‖F (u_alpha - u_star)‖ * ‖z_star‖ :=
    abs_real_inner_le_norm _ _
  have habs : -(α * inner ℝ (F (u_alpha - u_star)) z_star) ≤
      |α| * (‖F (u_alpha - u_star)‖ * ‖z_star‖) := by
    calc -(α * inner ℝ (F (u_alpha - u_star)) z_star)
        ≤ |-(α * inner ℝ (F (u_alpha - u_star)) z_star)| := le_abs_self _
      _ = |α| * |inner ℝ (F (u_alpha - u_star)) z_star| := by rw [abs_neg, abs_mul]
      _ ≤ |α| * (‖F (u_alpha - u_star)‖ * ‖z_star‖) :=
          mul_le_mul_of_nonneg_left hcs (abs_nonneg α)
  have hsq : 0 ≤ (|α| * ‖z_star‖ - (c / 2) * ‖F (u_alpha - u_star)‖) ^ 2 := sq_nonneg _
  have ha2 : |α| ^ 2 = α ^ 2 := sq_abs α
  have hyoung : c * (|α| * (‖F (u_alpha - u_star)‖ * ‖z_star‖)) ≤
      α ^ 2 * ‖z_star‖ ^ 2 + (c ^ 2 / 4) * ‖F (u_alpha - u_star)‖ ^ 2 := by nlinarith
  have hdiv := mul_le_mul_of_nonneg_left hyoung (inv_nonneg.mpr hc.le)
  have hc0 : c ≠ 0 := hc.ne'
  have hlhs : c⁻¹ * (c * (|α| * (‖F (u_alpha - u_star)‖ * ‖z_star‖))) =
      |α| * (‖F (u_alpha - u_star)‖ * ‖z_star‖) := by field_simp [hc0]
  have hrhs : c⁻¹ * (α ^ 2 * ‖z_star‖ ^ 2 + (c ^ 2 / 4) * ‖F (u_alpha - u_star)‖ ^ 2) =
      (1 / c) * α ^ 2 * ‖z_star‖ ^ 2 + (c / 4) * ‖F (u_alpha - u_star)‖ ^ 2 := by field_simp [hc0]
  linarith

/-- Operator-error Bregman distance estimate from the subgradient optimality condition under
$v = F u^*$:
$\frac{1}{4}\|F(u_\alpha - u^*)\|^2 + \alpha d_J^{p_\alpha, p^*}(u_\alpha, u^*) \le
\alpha^2 \|z^*\|^2 + \|\tilde{F} u^* - \tilde{v}\|^2 + \frac{1}{2} G(u_\alpha)$. -/
theorem op_error_bregman_estimate_of_optimality {𝒰 𝒱 𝒱_tilde : Type*} [NormedAddCommGroup 𝒰]
    [NormedSpace ℝ 𝒰] [NormedAddCommGroup 𝒱] [InnerProductSpace ℝ 𝒱]
    [NormedAddCommGroup 𝒱_tilde] [InnerProductSpace ℝ 𝒱_tilde]
    (F : 𝒰 →L[ℝ] 𝒱) {v : 𝒱} (F_tilde : 𝒰 →L[ℝ] 𝒱_tilde) (v_tilde : 𝒱_tilde)
    {α : ℝ} {u_alpha u_star : 𝒰} {p_alpha : StrongDual ℝ 𝒰} (z_star : 𝒱)
    (hv : F u_star = v)
    (hopt : hilbertBanachAdjoint F_tilde (F_tilde u_alpha - v_tilde) + α • p_alpha = 0) :
    (1 / 4 : ℝ) * ‖F (u_alpha - u_star)‖ ^ 2 +
        α * symBregmanDist p_alpha (hilbertBanachAdjoint F z_star) u_alpha u_star ≤
      α ^ 2 * ‖z_star‖ ^ 2 + ‖F_tilde u_star - v_tilde‖ ^ 2 +
        (1 / 2 : ℝ) * opGeneralizationError F v F_tilde v_tilde u_alpha := by
  have hid := DFunLike.congr_fun
    (op_error_optimality_identity F F_tilde v_tilde z_star hv hopt) (u_alpha - u_star)
  simp only [ContinuousLinearMap.comp_apply, add_apply, sub_apply, smul_apply, smul_eq_mul,
    hilbertBanachAdjoint_apply_apply, real_inner_self_eq_norm_sq] at hid
  have h1 : inner ℝ (F (u_alpha - u_star)) (F u_alpha - v) =
      (1 / 2 : ℝ) * ‖F u_alpha - v‖ ^ 2 + (1 / 2 : ℝ) * ‖F (u_alpha - u_star)‖ ^ 2 := by
    have hdiff : F u_alpha - v = F (u_alpha - u_star) := by
      rw [map_sub, hv]
    rw [hdiff, real_inner_self_eq_norm_sq]
    ring
  have h2 := op_tilde_inner_bound F_tilde v_tilde u_alpha u_star
  have h3 : -(α * inner ℝ (F (u_alpha - u_star)) z_star) ≤
      α ^ 2 * ‖z_star‖ ^ 2 + (1 / 4 : ℝ) * ‖F (u_alpha - u_star)‖ ^ 2 := by
    simpa using op_source_inner_bound F α 1 zero_lt_one u_alpha u_star z_star
  rw [symBregmanDist_apply, sub_apply, opGeneralizationError_apply]
  change 1 / 4 * ‖F (u_alpha - u_star)‖ ^ 2 +
      α * (p_alpha (u_alpha - u_star) - hilbertBanachAdjoint F z_star (u_alpha - u_star)) ≤
    α ^ 2 * ‖z_star‖ ^ 2 + ‖F_tilde u_star - v_tilde‖ ^ 2 +
      1 / 2 * (‖F u_alpha - v‖ ^ 2 - ‖F_tilde u_alpha - v_tilde‖ ^ 2)
  rw [hilbertBanachAdjoint_apply_apply]
  nlinarith [sq_nonneg ‖F_tilde u_star - v_tilde‖]

/-- Operator-error Bregman distance estimate directly from regularized minimizer membership
$u_\alpha \in \Phi_\alpha(\tilde{v})$, exact ideal data $v = F u^*$, and the source condition
$p^* = F^* z^* \in \partial J(u^*)$. -/
theorem op_error_bregman_estimate {𝒰 𝒱 𝒱_tilde : Type*} [NormedAddCommGroup 𝒰]
    [NormedSpace ℝ 𝒰] [NormedAddCommGroup 𝒱] [InnerProductSpace ℝ 𝒱]
    [NormedAddCommGroup 𝒱_tilde] [InnerProductSpace ℝ 𝒱_tilde]
    {F : 𝒰 →L[ℝ] 𝒱} {v : 𝒱} {F_tilde : 𝒰 →L[ℝ] 𝒱_tilde} {v_tilde : 𝒱_tilde}
    {J : 𝒰 → EReal}
    (hJ_conv : Convex ℝ {p : 𝒰 × ℝ | J p.1 ≤ (p.2 : EReal)})
    (hJ_bot : ∀ w : 𝒰, J w ≠ ⊥) (hJ_top : ∃ u₀ : 𝒰, J u₀ ≠ ⊤)
    {α : ℝ} (hα : 0 < α) {u_alpha u_star : 𝒰} {z_star : 𝒱}
    (hv : F u_star = v)
    (hu_alpha : u_alpha ∈ tikhonovArgMin F_tilde J α v_tilde)
    (hz : hilbertBanachAdjoint F z_star ∈
      TauCeti.subdifferential (topDualPairing ℝ 𝒰).flip J u_star) :
    ∃ p_alpha ∈ TauCeti.subdifferential (topDualPairing ℝ 𝒰).flip J u_alpha,
      0 ≤ symBregmanDist p_alpha (hilbertBanachAdjoint F z_star) u_alpha u_star ∧
      (1 / 4 : ℝ) * ‖F (u_alpha - u_star)‖ ^ 2 +
          α * symBregmanDist p_alpha (hilbertBanachAdjoint F z_star) u_alpha u_star ≤
        α ^ 2 * ‖z_star‖ ^ 2 + ‖F_tilde u_star - v_tilde‖ ^ 2 +
          (1 / 2 : ℝ) * opGeneralizationError F v F_tilde v_tilde u_alpha := by
  obtain ⟨p_alpha, hp_alpha, hopt⟩ :=
    exists_subdifferential_of_mem_tikhonovArgMin hJ_conv hJ_bot hJ_top hα hu_alpha
  exact ⟨p_alpha, hp_alpha, symBregmanDist_nonneg hz hp_alpha,
    op_error_bregman_estimate_of_optimality F F_tilde v_tilde z_star hv hopt⟩

/-- Consistent-data specialization: when $v = F u^*$, $\tilde{v} = \tilde{F} u^*$, and
$\alpha > 0$,
$d_J^{p_\alpha, p^*}(u_\alpha, u^*) \le \alpha \|z^*\|^2 + \frac{1}{2\alpha} G(u_\alpha)$. -/
theorem op_error_bregman_le_of_consistent {𝒰 𝒱 𝒱_tilde : Type*} [NormedAddCommGroup 𝒰]
    [NormedSpace ℝ 𝒰] [NormedAddCommGroup 𝒱] [InnerProductSpace ℝ 𝒱]
    [NormedAddCommGroup 𝒱_tilde] [InnerProductSpace ℝ 𝒱_tilde]
    (F : 𝒰 →L[ℝ] 𝒱) {v : 𝒱} (F_tilde : 𝒰 →L[ℝ] 𝒱_tilde) {v_tilde : 𝒱_tilde}
    {α : ℝ} (hα : 0 < α) {u_alpha u_star : 𝒰} {p_alpha : StrongDual ℝ 𝒰} (z_star : 𝒱)
    (hv : F u_star = v) (hv_tilde : F_tilde u_star = v_tilde)
    (hopt : hilbertBanachAdjoint F_tilde (F_tilde u_alpha - v_tilde) + α • p_alpha = 0) :
    symBregmanDist p_alpha (hilbertBanachAdjoint F z_star) u_alpha u_star ≤
      α * ‖z_star‖ ^ 2 + (1 / (2 * α)) * opGeneralizationError F v F_tilde v_tilde u_alpha := by
  have hest := op_error_bregman_estimate_of_optimality F F_tilde v_tilde z_star hv hopt
  rw [hv_tilde, sub_self, norm_zero, sq_eq_zero_iff.mpr rfl, add_zero] at hest
  have h1 : α * symBregmanDist p_alpha (hilbertBanachAdjoint F z_star) u_alpha u_star ≤
      α ^ 2 * ‖z_star‖ ^ 2 +
        (1 / 2 : ℝ) * opGeneralizationError F v F_tilde v_tilde u_alpha := by
    nlinarith [sq_nonneg ‖F (u_alpha - u_star)‖]
  have hα0 : α ≠ 0 := hα.ne'
  have hdiv := mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr hα.le)
  have hlhs : α⁻¹ * (α * symBregmanDist p_alpha (hilbertBanachAdjoint F z_star) u_alpha u_star) =
      symBregmanDist p_alpha (hilbertBanachAdjoint F z_star) u_alpha u_star := by
    field_simp [hα0]
  have hrhs : α⁻¹ * (α ^ 2 * ‖z_star‖ ^ 2 +
      (1 / 2 : ℝ) * opGeneralizationError F v F_tilde v_tilde u_alpha) =
      α * ‖z_star‖ ^ 2 + (1 / (2 * α)) * opGeneralizationError F v F_tilde v_tilde u_alpha := by
    field_simp [hα0]
  linarith

/-- General noisy-data operator-error estimate without assuming $v = F u^*$: when $v$ may carry
additional data error $F u^* - v$, the Bregman bound holds with an extra data-error term
$\frac{3}{2}\|F u^* - v\|^2$. -/
theorem op_error_bregman_estimate_noisy {𝒰 𝒱 𝒱_tilde : Type*} [NormedAddCommGroup 𝒰]
    [NormedSpace ℝ 𝒰] [NormedAddCommGroup 𝒱] [InnerProductSpace ℝ 𝒱]
    [NormedAddCommGroup 𝒱_tilde] [InnerProductSpace ℝ 𝒱_tilde]
    (F : 𝒰 →L[ℝ] 𝒱) (v : 𝒱) (F_tilde : 𝒰 →L[ℝ] 𝒱_tilde) (v_tilde : 𝒱_tilde)
    {α : ℝ} {u_alpha u_star : 𝒰} {p_alpha : StrongDual ℝ 𝒰} (z_star : 𝒱)
    (hopt : hilbertBanachAdjoint F_tilde (F_tilde u_alpha - v_tilde) + α • p_alpha = 0) :
    (1 / 4 : ℝ) * ‖F (u_alpha - u_star)‖ ^ 2 +
        α * symBregmanDist p_alpha (hilbertBanachAdjoint F z_star) u_alpha u_star ≤
      2 * α ^ 2 * ‖z_star‖ ^ 2 + (1 / 2 : ℝ) * ‖F_tilde u_star - v_tilde‖ ^ 2 +
        (1 / 2 : ℝ) * opGeneralizationError F v F_tilde v_tilde u_alpha +
        (3 / 2 : ℝ) * ‖F u_star - v‖ ^ 2 := by
  have hid := DFunLike.congr_fun
    (op_error_optimality_identity_general (u_star := u_star) F v F_tilde v_tilde z_star hopt)
    (u_alpha - u_star)
  simp only [ContinuousLinearMap.comp_apply, add_apply, sub_apply, smul_apply, smul_eq_mul,
    hilbertBanachAdjoint_apply_apply, real_inner_self_eq_norm_sq] at hid
  have h1_eq :
      inner ℝ (F (u_alpha - u_star)) (F u_alpha - v) =
        (1 / 2 : ℝ) * ‖F u_alpha - v‖ ^ 2 + (1 / 2 : ℝ) * ‖F (u_alpha - u_star)‖ ^ 2 -
          (1 / 2 : ℝ) * ‖F u_star - v‖ ^ 2 := by
    have hsum : F u_alpha - v = F (u_alpha - u_star) + (F u_star - v) := by
      rw [map_sub]
      abel
    rw [hsum, inner_add_right, real_inner_self_eq_norm_sq, norm_add_sq_real]
    ring
  have h_err_bound :
      -inner ℝ (F (u_alpha - u_star)) (F u_star - v) ≤
        (1 / 8 : ℝ) * ‖F (u_alpha - u_star)‖ ^ 2 + 2 * ‖F u_star - v‖ ^ 2 := by
    have hcs : |inner ℝ (F (u_alpha - u_star)) (F u_star - v)| ≤
        ‖F (u_alpha - u_star)‖ * ‖F u_star - v‖ := abs_real_inner_le_norm _ _
    have hneg : -inner ℝ (F (u_alpha - u_star)) (F u_star - v) ≤
        |inner ℝ (F (u_alpha - u_star)) (F u_star - v)| := neg_le_abs _
    nlinarith [sq_nonneg (‖F (u_alpha - u_star)‖ - 4 * ‖F u_star - v‖)]
  have h2 := op_tilde_inner_bound F_tilde v_tilde u_alpha u_star
  have h3 : -(α * inner ℝ (F (u_alpha - u_star)) z_star) ≤
      2 * α ^ 2 * ‖z_star‖ ^ 2 + (1 / 8 : ℝ) * ‖F (u_alpha - u_star)‖ ^ 2 := by
    have h3' := op_source_inner_bound F α (1 / 2 : ℝ) (by norm_num) u_alpha u_star z_star
    have hc1 : (1 / (1 / 2 : ℝ)) = 2 := by norm_num
    have hc2 : ((1 / 2 : ℝ) / 4) = (1 / 8 : ℝ) := by norm_num
    rw [hc1, hc2] at h3'
    exact h3'
  rw [symBregmanDist_apply, sub_apply, hilbertBanachAdjoint_apply_apply,
    opGeneralizationError_apply]
  change (1 / 4 : ℝ) * ‖F (u_alpha - u_star)‖ ^ 2 +
      α * (p_alpha (u_alpha - u_star) - inner ℝ (F (u_alpha - u_star)) z_star) ≤
    2 * α ^ 2 * ‖z_star‖ ^ 2 + (1 / 2 : ℝ) * ‖F_tilde u_star - v_tilde‖ ^ 2 +
      (1 / 2 : ℝ) * (‖F u_alpha - v‖ ^ 2 - ‖F_tilde u_alpha - v_tilde‖ ^ 2) +
      (3 / 2 : ℝ) * ‖F u_star - v‖ ^ 2
  linarith [hid, h1_eq, h_err_bound, h2, h3]

/-- Counterexample showing that the unstated noiseless hypothesis $v = F u^*$ in the operator-error
generalization estimate cannot be omitted while satisfying all standing regularity, predual,
nonnegativity, and coercivity assumptions: on $\mathcal{U} = \mathcal{V} = \tilde{\mathcal{V}} =
\mathbb{R}$ with $F = \mathrm{id}$, $\tilde{F} = 0$, $J(u) = \frac{1}{2} u^2 = H^\star(u)$
(nonnegative with bounded sublevel sets), $u^* = 1$, $v = 0$, $\tilde{v} = 0$, $u_\alpha = 0$,
$z^* = 1$, and $\alpha = 1$, all compiled hypotheses hold, yet the left-hand side equals $5/4$
while the right-hand side equals $1$. -/
theorem erratum_op_error_noiseless_counterexample :
    let E : ℝ →L[ℝ] ℝ := ContinuousLinearMap.id ℝ ℝ
    let F : StrongDual ℝ ℝ →L[ℝ] ℝ := adjointFromPredual E
    let F_tilde : StrongDual ℝ ℝ →L[ℝ] ℝ := 0
    let H : ℝ → ℝ := fun w ↦ (1 / 2 : ℝ) * w ^ 2
    let J := fenchelConjugatePredual H
    let u_star : StrongDual ℝ ℝ := ContinuousLinearMap.id ℝ ℝ
    let v : ℝ := 0
    let v_tilde : ℝ := 0
    let u_alpha : StrongDual ℝ ℝ := 0
    let z_star : ℝ := 1
    let α : ℝ := 1
    (0 < α) ∧
      Convex ℝ {p : StrongDual ℝ ℝ × ℝ | J p.1 ≤ (p.2 : EReal)} ∧
      (∀ u : StrongDual ℝ ℝ, 0 ≤ J u) ∧
      (∀ C : ℝ, 0 < C → Bornology.IsBounded {u : StrongDual ℝ ℝ | J u ≤ (C : EReal)}) ∧
      (∃ u₀ : StrongDual ℝ ℝ, J u₀ ≠ ⊤) ∧
      u_alpha ∈ tikhonovArgMin F_tilde J α v_tilde ∧
      hilbertBanachAdjoint F z_star ∈
        TauCeti.subdifferential (topDualPairing ℝ (StrongDual ℝ ℝ)).flip J u_star ∧
      ∀ p_alpha ∈ TauCeti.subdifferential (topDualPairing ℝ (StrongDual ℝ ℝ)).flip J u_alpha,
        ¬ ((1 / 4 : ℝ) * ‖F (u_alpha - u_star)‖ ^ 2 +
            α * symBregmanDist p_alpha (hilbertBanachAdjoint F z_star) u_alpha u_star ≤
          α ^ 2 * ‖z_star‖ ^ 2 + ‖F_tilde u_star - v_tilde‖ ^ 2 +
            (1 / 2 : ℝ) * opGeneralizationError F v F_tilde v_tilde u_alpha) := by
  dsimp only
  let E : ℝ →L[ℝ] ℝ := ContinuousLinearMap.id ℝ ℝ
  let F : StrongDual ℝ ℝ →L[ℝ] ℝ := adjointFromPredual E
  let F_tilde : StrongDual ℝ ℝ →L[ℝ] ℝ := 0
  let H : ℝ → ℝ := fun w ↦ (1 / 2 : ℝ) * w ^ 2
  let J := fenchelConjugatePredual H
  let u_star : StrongDual ℝ ℝ := ContinuousLinearMap.id ℝ ℝ
  let z_star : ℝ := 1
  have hJ_eq : ∀ u : StrongDual ℝ ℝ, J u = (((1 / 2 : ℝ) * (u (1 : ℝ)) ^ 2 : ℝ) : EReal) := by
    intro u
    refine le_antisymm ?_ ?_
    · dsimp only [J]
      rw [fenchelConjugatePredual_apply]
      refine iSup_le fun w ↦ ?_
      rw [← EReal.coe_sub, EReal.coe_le_coe_iff]
      have hw : u w = w * u (1 : ℝ) := by
        conv_lhs => rw [show w = w • (1 : ℝ) by simp, map_smul, smul_eq_mul]
      rw [hw]
      dsimp only [H]
      nlinarith [sq_nonneg (w - u (1 : ℝ))]
    · dsimp only [J]
      refine (TauCeti.sub_le_fenchelConjugate (topDualPairing ℝ ℝ).flip
        (fun w : ℝ ↦ (H w : EReal)) (u (1 : ℝ)) u).trans_eq' ?_
      have huu : u (u (1 : ℝ)) = u (1 : ℝ) * u (1 : ℝ) := by
        conv_lhs => rw [show u (1 : ℝ) = u (1 : ℝ) • (1 : ℝ) by simp, map_smul, smul_eq_mul]
      rw [LinearMap.flip_apply, topDualPairing_apply, huu]
      simp only [H, ← EReal.coe_sub, EReal.coe_eq_coe_iff]
      ring
  have hF_eval : ∀ u : StrongDual ℝ ℝ, F u = u (1 : ℝ) := by
    intro u
    have hu_mul : ∀ x : ℝ, u x = x * u (1 : ℝ) := by
      intro x
      conv_lhs => rw [show x = x • (1 : ℝ) by simp, map_smul, smul_eq_mul]
    have h0 : inner ℝ (F u - u (1 : ℝ)) (F u - u (1 : ℝ)) = 0 := by
      rw [inner_sub_left, inner_adjointFromPredual, hu_mul]
      dsimp only [E]
      simp only [ContinuousLinearMap.id_apply, RCLike.inner_apply, conj_trivial]
      ring
    exact sub_eq_zero.mp (inner_self_eq_zero.mp h0)
  have hconv : Convex ℝ {p : StrongDual ℝ ℝ × ℝ | J p.1 ≤ (p.2 : EReal)} :=
    convex_epigraph_fenchelConjugatePredual H
  have hnonneg : ∀ u : StrongDual ℝ ℝ, 0 ≤ J u :=
    fenchelConjugatePredual_nonneg_of_apply_zero_nonpos (H := H) (by simp [H])
  have hcoerc : ∀ C : ℝ, 0 < C →
      Bornology.IsBounded {u : StrongDual ℝ ℝ | J u ≤ (C : EReal)} := by
    intro C hC
    refine (Metric.isBounded_iff_subset_closedBall (0 : StrongDual ℝ ℝ)).mpr ⟨2 * C + 1, ?_⟩
    intro u hu
    have hu' : J u ≤ (C : EReal) := hu
    rw [hJ_eq u, EReal.coe_le_coe_iff] at hu'
    rw [mem_closedBall_zero_iff]
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun x ↦ ?_
    have hx : u x = x * u (1 : ℝ) := by
      conv_lhs => rw [show x = x • (1 : ℝ) by simp, map_smul, smul_eq_mul]
    rw [hx, Real.norm_eq_abs, Real.norm_eq_abs, abs_mul]
    have hu1 : |u (1 : ℝ)| ≤ 2 * C + 1 := by
      nlinarith [sq_abs (u (1 : ℝ)), sq_nonneg (|u (1 : ℝ)| - 1)]
    calc |x| * |u (1 : ℝ)|
        ≤ |x| * (2 * C + 1) := mul_le_mul_of_nonneg_left hu1 (abs_nonneg x)
      _ = (2 * C + 1) * |x| := mul_comm _ _
  have hu_alpha : (0 : StrongDual ℝ ℝ) ∈ tikhonovArgMin F_tilde J 1 (0 : ℝ) := by
    rw [mem_tikhonovArgMin_iff]
    intro w
    dsimp only [F_tilde]
    simp only [tikhonovFunctional_apply, zero_apply, sub_zero, norm_zero, ne_eq,
      OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, EReal.coe_zero, zero_add,
      EReal.coe_one, one_mul, hJ_eq]
    exact EReal.coe_nonneg.mpr (by positivity)
  have hz_star : hilbertBanachAdjoint F z_star ∈
      TauCeti.subdifferential (topDualPairing ℝ (StrongDual ℝ ℝ)).flip J u_star := by
    have hsub_iff :
        hilbertBanachAdjoint F z_star ∈
          TauCeti.subdifferential (topDualPairing ℝ (StrongDual ℝ ℝ)).flip
            (fun u : StrongDual ℝ ℝ ↦ (((1 / 2 : ℝ) * (u (1 : ℝ)) ^ 2 : ℝ) : EReal)) u_star := by
      rw [TauCeti.mem_subdifferential_coe_iff]
      intro w
      rw [LinearMap.flip_apply, topDualPairing_apply, hilbertBanachAdjoint_apply_apply]
      rw [map_sub, hF_eval w, hF_eval u_star]
      have hu1 : u_star (1 : ℝ) = 1 := rfl
      rw [hu1]
      change (1 / 2 : ℝ) * 1 ^ 2 + inner ℝ (w 1 - 1) 1 ≤ (1 / 2 : ℝ) * (w 1) ^ 2
      simp only [RCLike.inner_apply, conj_trivial]
      nlinarith [sq_nonneg (w 1 - 1)]
    have hJe : J = fun u : StrongDual ℝ ℝ ↦ (((1 / 2 : ℝ) * (u (1 : ℝ)) ^ 2 : ℝ) : EReal) :=
      funext hJ_eq
    rwa [hJe]
  refine ⟨zero_lt_one, hconv, hnonneg, hcoerc,
    ⟨0, by change J 0 ≠ ⊤; rw [hJ_eq]; exact EReal.coe_ne_top _⟩,
    hu_alpha, hz_star, fun p_alpha hp_alpha hle ↦ ?_⟩
  have hJe : J = fun u : StrongDual ℝ ℝ ↦ (((1 / 2 : ℝ) * (u (1 : ℝ)) ^ 2 : ℝ) : EReal) :=
    funext hJ_eq
  have hp_alpha' : p_alpha ∈
      TauCeti.subdifferential (topDualPairing ℝ (StrongDual ℝ ℝ)).flip
        (fun u : StrongDual ℝ ℝ ↦ (((1 / 2 : ℝ) * (u (1 : ℝ)) ^ 2 : ℝ) : EReal))
        (0 : StrongDual ℝ ℝ) := by
    change p_alpha ∈
      TauCeti.subdifferential (topDualPairing ℝ (StrongDual ℝ ℝ)).flip J 0 at hp_alpha
    rwa [hJe] at hp_alpha
  rw [TauCeti.mem_subdifferential_coe_iff] at hp_alpha'
  have hp_le_zero : ∀ w : StrongDual ℝ ℝ, p_alpha w ≤ 0 := by
    intro w
    have hpos : ∀ n : ℕ, p_alpha w - (1 / (2 * ((n : ℝ) + 1))) * (w (1 : ℝ)) ^ 2 ≤ 0 := by
      intro n
      let t : ℝ := 1 / ((n : ℝ) + 1)
      have ht : 0 < t := by positivity
      have h1 := hp_alpha' (t • w)
      simp only [sub_zero, zero_apply, zero_pow (by norm_num : 2 ≠ 0), mul_zero, zero_add,
        map_smul, smul_apply, smul_eq_mul] at h1
      change t * p_alpha w ≤ 1 / 2 * (t * w 1) ^ 2 at h1
      have hsq : (1 / 2 : ℝ) * (t * w 1) ^ 2 = t * ((t / 2) * (w 1) ^ 2) := by ring
      have hcomb : t * p_alpha w ≤ t * ((t / 2) * (w 1) ^ 2) := by linarith
      have hdiv := le_of_mul_le_mul_left hcomb ht
      have ht2 : (t / 2) * (w 1) ^ 2 = (1 / (2 * ((n : ℝ) + 1))) * (w 1) ^ 2 := by
        dsimp only [t]
        have hn0 : (n : ℝ) + 1 ≠ 0 := by positivity
        field_simp [hn0]
      linarith
    have htend : Tendsto (fun n : ℕ ↦ p_alpha w - (1 / (2 * ((n : ℝ) + 1))) * (w (1 : ℝ)) ^ 2)
        atTop (𝓝 (p_alpha w)) := by
      have h0 : (fun n : ℕ ↦ (1 / (2 * ((n : ℝ) + 1))) * (w 1) ^ 2) =
          fun n : ℕ ↦ (1 / ((n : ℝ) + 1)) * ((1 / 2 : ℝ) * (w 1) ^ 2) := by
        ext n
        have hn0 : (n : ℝ) + 1 ≠ 0 := by positivity
        field_simp [hn0]
      have hlim0 : Tendsto (fun n : ℕ ↦ (1 / (2 * ((n : ℝ) + 1))) * (w 1) ^ 2) atTop (𝓝 0) := by
        rw [h0]
        simpa using tendsto_one_div_add_atTop_nhds_zero_nat.mul_const ((1 / 2 : ℝ) * (w 1) ^ 2)
      simpa using tendsto_const_nhds.sub hlim0
    exact le_of_tendsto htend (Eventually.of_forall hpos)
  have hp_zero : ∀ w : StrongDual ℝ ℝ, p_alpha w = 0 := by
    intro w
    have h1 := hp_le_zero w
    have h2 := hp_le_zero (-w)
    rw [map_neg] at h2
    linarith
  have hsym : symBregmanDist p_alpha (hilbertBanachAdjoint F z_star) (0 : StrongDual ℝ ℝ) u_star =
      1 := by
    rw [symBregmanDist_apply, sub_apply, hp_zero, zero_sub, hilbertBanachAdjoint_apply_apply,
      map_sub, map_zero, zero_sub, hF_eval u_star]
    have hu1 : u_star (1 : ℝ) = 1 := rfl
    rw [hu1]
    simp [z_star]
  rw [hsym, opGeneralizationError_apply] at hle
  have hF0 : F ((0 : StrongDual ℝ ℝ) - u_star) = -1 := by
    rw [map_sub, hF_eval 0, hF_eval u_star]
    have h01 : (0 : StrongDual ℝ ℝ) 1 = 0 := rfl
    have hu1 : u_star (1 : ℝ) = 1 := rfl
    rw [h01, hu1]
    norm_num
  have hF0_0 : F (0 : StrongDual ℝ ℝ) = 0 := by rw [map_zero]
  rw [hF0, hF0_0] at hle
  simp only [zero_apply, sub_self, norm_zero, norm_neg, norm_one, one_pow, mul_one, mul_zero,
    ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero] at hle
  norm_num at hle

end OperatorErrors

end Papers.arxiv_2112_04591

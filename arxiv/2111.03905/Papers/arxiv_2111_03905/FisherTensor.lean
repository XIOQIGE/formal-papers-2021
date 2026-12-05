module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexandre L. M. Levada, "Geodesic curves in
   Gaussian random field manifolds", arXiv:2111.03905 (v1), https://arxiv.org/abs/2111.03905.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2111_03905.Defs

import PaperLib.Probability.Moments.Isserlis
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import TauCeti.Probability.Distributions.Gaussian.MixedMoments
import TauCeti.Probability.Distributions.Gaussian.Multivariate
import TauCeti.Probability.Distributions.Gaussian.OddMoments

/-!
# Fisher Metric Tensor, Score Derivatives, and Gaussian Moments

This module formalizes Section 3.3–3.4 of Alexandre L. M. Levada's
*Geodesic curves in Gaussian random field manifolds* (`arXiv:2111.03905v1`):

1. **Score derivatives (`Section 3.3`)**:
   - Exact derivatives `gmrfScoreMu`, `gmrfScoreVar`, `gmrfScoreBeta`, and `gmrfScoreVec` of
     `gmrfLogLocalDensity` and `gmrfLocalDensity` with respect to `μ`, `σ²`, and `β`.
2. **Gaussian expectations via Isserlis' theorem (`Section 3.3–3.4`)**:
   - Integrability, vanishing score expectation, all 9 Fisher information integrals matching
     `gmrfFisherMatrix`, and explicit Kronecker and coordinate-sum expansions.

All declarations live under `Papers.arxiv_2111_03905` and use standard Lean axioms.

## Main declarations

- `Papers.arxiv_2111_03905.gmrfScoreMu`, `gmrfScoreVar`, `gmrfScoreBeta`, `gmrfScoreVec`:
  exact log-likelihood score components and vector.
- `Papers.arxiv_2111_03905.hasDerivAt_gmrfLogLocalDensity_mu`,
  `hasDerivAt_gmrfLogLocalDensity_var`, `hasDerivAt_gmrfLogLocalDensity_beta`: pointwise score
  derivative theorems.
- `Papers.arxiv_2111_03905.integrable_gmrfScore`, `integrable_gmrfScore_mul`,
  `integral_gmrfScoreVar`, `integral_gmrfScoreBeta`, `fisherIntegralMatrix_eq_gmrfFisherMatrix`:
  Isserlis-based integrability, vanishing score expectations, and Fisher matrix identification.
- `Papers.arxiv_2111_03905.gmrfFisher22_kronecker`, `gmrfFisher23_kronecker`,
  `gmrfFisher33_kronecker`, `gmrfFisher22_eq_sum`, `gmrfFisher23_eq_sum`,
  `gmrfFisher33_eq_sum`: Kronecker tensorial and coordinate-sum expansions.

## Source correspondence

- Section 3.3–3.4 (`elsarticle-template.tex:195-393`, ``, ``,
  ``, ``, ``,
  ``–``).

## Formalization Notes

- Compiled `g₂₂` in `elsarticle-template.tex:294,381` omits the factor `1 / 4` on the `β⁴` term;
  `fisherIntegralMatrix_eq_gmrfFisherMatrix`, `gmrfFisher22_kronecker`, and `gmrfFisher22_eq_sum`
  prove the exact `+(3 / 4) * β⁴` expression.
-/

public section

open Matrix Real MeasureTheory ProbabilityTheory
open scoped BigOperators Kronecker Topology

namespace Papers.arxiv_2111_03905

/-! ### 1. Score functions and derivatives of the local conditional density -/

section ScoreDerivatives

/-- Score component `\partial_\mu \log p(x_i \mid \eta_i, \theta)` for neighborhood size
`Δ : ℕ` (with `Δ = Fintype.card η`). -/
noncomputable def gmrfScoreMu {η : Type*} [Fintype η] (Δ : ℕ) (θ : Fin 3 → ℝ)
    (xc : ℝ) (xn : η → ℝ) : ℝ :=
  ((1 - θ 2 * (Δ : ℝ)) / θ 1) * gmrfLocalResidual (θ 0) (θ 2) xc xn

/-- Definitional unfolding of `gmrfScoreMu`. -/
lemma gmrfScoreMu_def {η : Type*} [Fintype η] (Δ : ℕ) (θ : Fin 3 → ℝ)
    (xc : ℝ) (xn : η → ℝ) :
    gmrfScoreMu Δ θ xc xn =
      ((1 - θ 2 * (Δ : ℝ)) / θ 1) * gmrfLocalResidual (θ 0) (θ 2) xc xn := by rfl

/-- Score component `\partial_{\sigma^2} \log p(x_i \mid \eta_i, \theta)`. -/
noncomputable def gmrfScoreVar {η : Type*} [Fintype η] (θ : Fin 3 → ℝ)
    (xc : ℝ) (xn : η → ℝ) : ℝ :=
  -(1 / (2 * θ 1)) + (gmrfLocalResidual (θ 0) (θ 2) xc xn) ^ 2 / (2 * (θ 1) ^ 2)

/-- Definitional unfolding of `gmrfScoreVar`. -/
lemma gmrfScoreVar_def {η : Type*} [Fintype η] (θ : Fin 3 → ℝ) (xc : ℝ) (xn : η → ℝ) :
    gmrfScoreVar θ xc xn =
      -(1 / (2 * θ 1)) + (gmrfLocalResidual (θ 0) (θ 2) xc xn) ^ 2 / (2 * (θ 1) ^ 2) := by rfl

/-- Score component `\partial_\beta \log p(x_i \mid \eta_i, \theta)`. -/
noncomputable def gmrfScoreBeta {η : Type*} [Fintype η] (θ : Fin 3 → ℝ)
    (xc : ℝ) (xn : η → ℝ) : ℝ :=
  (gmrfLocalResidual (θ 0) (θ 2) xc xn * ∑ j : η, (xn j - θ 0)) / θ 1

/-- Definitional unfolding of `gmrfScoreBeta`. -/
lemma gmrfScoreBeta_def {η : Type*} [Fintype η] (θ : Fin 3 → ℝ) (xc : ℝ) (xn : η → ℝ) :
    gmrfScoreBeta θ xc xn =
      (gmrfLocalResidual (θ 0) (θ 2) xc xn * ∑ j : η, (xn j - θ 0)) / θ 1 := by rfl

/-- Combined 3-vector of log-likelihood score components `(s_\mu, s_{\sigma^2}, s_\beta)`. -/
noncomputable def gmrfScoreVec {η : Type*} [Fintype η] (Δ : ℕ) (θ : Fin 3 → ℝ)
    (xc : ℝ) (xn : η → ℝ) : Fin 3 → ℝ :=
  ![gmrfScoreMu Δ θ xc xn, gmrfScoreVar θ xc xn, gmrfScoreBeta θ xc xn]

/-- Definitional unfolding of `gmrfScoreVec`. -/
lemma gmrfScoreVec_def {η : Type*} [Fintype η] (Δ : ℕ) (θ : Fin 3 → ℝ)
    (xc : ℝ) (xn : η → ℝ) :
    gmrfScoreVec Δ θ xc xn =
      ![gmrfScoreMu Δ θ xc xn, gmrfScoreVar θ xc xn, gmrfScoreBeta θ xc xn] := by rfl

/-- Coordinate evaluations of `gmrfScoreVec`. -/
@[simp, grind =] lemma gmrfScoreVec_zero {η : Type*} [Fintype η] (Δ : ℕ) (θ : Fin 3 → ℝ)
    (xc : ℝ) (xn : η → ℝ) : gmrfScoreVec Δ θ xc xn 0 = gmrfScoreMu Δ θ xc xn := by rfl

@[simp, grind =] lemma gmrfScoreVec_one {η : Type*} [Fintype η] (Δ : ℕ) (θ : Fin 3 → ℝ)
    (xc : ℝ) (xn : η → ℝ) : gmrfScoreVec Δ θ xc xn 1 = gmrfScoreVar θ xc xn := by rfl

@[simp, grind =] lemma gmrfScoreVec_two {η : Type*} [Fintype η] (Δ : ℕ) (θ : Fin 3 → ℝ)
    (xc : ℝ) (xn : η → ℝ) : gmrfScoreVec Δ θ xc xn 2 = gmrfScoreBeta θ xc xn := by rfl

private lemma hasDerivAt_gmrfLocalResidual_mu {η : Type*} [Fintype η]
    (μ β xc : ℝ) (xn : η → ℝ) :
    HasDerivAt (fun m : ℝ ↦ gmrfLocalResidual m β xc xn)
      (-(1 - β * (Fintype.card η : ℝ))) μ := by
  have hfn : (fun m : ℝ ↦ gmrfLocalResidual m β xc xn) =
      fun m ↦ (xc - m) - β * ∑ j : η, (xn j - m) := by
    ext m
    rw [gmrfLocalResidual_def]
  rw [hfn]
  have h1 : HasDerivAt (fun m : ℝ ↦ xc - m) (-1) μ := by
    simpa using (hasDerivAt_const μ xc).fun_sub (hasDerivAt_id μ)
  have hsum : HasDerivAt (fun m : ℝ ↦ ∑ j : η, (xn j - m)) (∑ _j : η, (-1 : ℝ)) μ :=
    HasDerivAt.fun_sum fun j _ ↦ by
      simpa using (hasDerivAt_const μ (xn j)).fun_sub (hasDerivAt_id μ)
  have h2 : HasDerivAt (fun m : ℝ ↦ β * ∑ j : η, (xn j - m)) (β * ∑ _j : η, (-1 : ℝ)) μ :=
    hsum.const_mul β
  convert h1.fun_sub h2 using 1
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  ring

private lemma hasDerivAt_gmrfLocalResidual_beta {η : Type*} [Fintype η]
    (μ β xc : ℝ) (xn : η → ℝ) :
    HasDerivAt (fun b : ℝ ↦ gmrfLocalResidual μ b xc xn) (-(∑ j : η, (xn j - μ))) β := by
  have hfn : (fun b : ℝ ↦ gmrfLocalResidual μ b xc xn) =
      fun b ↦ (xc - μ) - b * ∑ j : η, (xn j - μ) := by
    ext b
    rw [gmrfLocalResidual_def]
  rw [hfn]
  have h1 : HasDerivAt (fun _ : ℝ ↦ xc - μ) 0 β := hasDerivAt_const β _
  have h2 : HasDerivAt (fun b : ℝ ↦ b * ∑ j : η, (xn j - μ)) (∑ j : η, (xn j - μ)) β := by
    simpa using (hasDerivAt_id β).mul_const (∑ j : η, (xn j - μ))
  convert h1.fun_sub h2 using 1
  ring

/-- Derivative of `gmrfLogLocalDensity` with respect to the mean `μ`. -/
theorem hasDerivAt_gmrfLogLocalDensity_mu {η : Type*} [Fintype η]
    (μ σ2 β xc : ℝ) (xn : η → ℝ) :
    HasDerivAt (fun m : ℝ ↦ gmrfLogLocalDensity (gmrfParamVec m σ2 β) xc xn)
      (gmrfScoreMu (Fintype.card η) (gmrfParamVec μ σ2 β) xc xn) μ := by
  have hfn : (fun m : ℝ ↦ gmrfLogLocalDensity (gmrfParamVec m σ2 β) xc xn) =
      fun m ↦ -(1 / 2 : ℝ) * Real.log (2 * Real.pi * σ2) -
        (gmrfLocalResidual m β xc xn) ^ 2 / (2 * σ2) := by
    ext m
    rw [gmrfLogLocalDensity_def, gmrfParamVec_zero, gmrfParamVec_one, gmrfParamVec_two]
  rw [hfn, gmrfScoreMu_def, gmrfParamVec_zero, gmrfParamVec_one, gmrfParamVec_two]
  have hU := hasDerivAt_gmrfLocalResidual_mu μ β xc xn
  have hU2 : HasDerivAt (fun m : ℝ ↦ (gmrfLocalResidual m β xc xn) ^ 2)
      (2 * gmrfLocalResidual μ β xc xn * -(1 - β * (Fintype.card η : ℝ))) μ := by
    simpa [pow_one] using hU.fun_pow 2
  have hdiv := hU2.div_const (2 * σ2)
  have hfull := (hasDerivAt_const μ (-(1 / 2 : ℝ) * Real.log (2 * Real.pi * σ2))).fun_sub hdiv
  convert hfull using 1
  by_cases hs : σ2 = 0
  · simp [hs]
  · field_simp [hs]
    ring

/-- Derivative of `gmrfLogLocalDensity` with respect to the variance `σ²` when `0 < σ²`. -/
theorem hasDerivAt_gmrfLogLocalDensity_var {η : Type*} [Fintype η]
    {σ2 : ℝ} (hvar : 0 < σ2) (μ β xc : ℝ) (xn : η → ℝ) :
    HasDerivAt (fun s : ℝ ↦ gmrfLogLocalDensity (gmrfParamVec μ s β) xc xn)
      (gmrfScoreVar (gmrfParamVec μ σ2 β) xc xn) σ2 := by
  have hfn : (fun s : ℝ ↦ gmrfLogLocalDensity (gmrfParamVec μ s β) xc xn) =
      fun s ↦ -(1 / 2 : ℝ) * Real.log (2 * Real.pi * s) -
        (gmrfLocalResidual μ β xc xn) ^ 2 / (2 * s) := by
    ext s
    rw [gmrfLogLocalDensity_def, gmrfParamVec_zero, gmrfParamVec_one, gmrfParamVec_two]
  rw [hfn, gmrfScoreVar_def, gmrfParamVec_zero, gmrfParamVec_one, gmrfParamVec_two]
  have hpi : 0 < 2 * Real.pi := by positivity
  have hmul : HasDerivAt (fun s : ℝ ↦ 2 * Real.pi * s) (2 * Real.pi) σ2 := by
    simpa using (hasDerivAt_id σ2).const_mul (2 * Real.pi)
  have hlog : HasDerivAt (fun s : ℝ ↦ Real.log (2 * Real.pi * s))
      ((2 * Real.pi) / (2 * Real.pi * σ2)) σ2 :=
    hmul.log (by positivity)
  have hterm1 : HasDerivAt (fun s : ℝ ↦ -(1 / 2 : ℝ) * Real.log (2 * Real.pi * s))
      (-(1 / 2 : ℝ) * ((2 * Real.pi) / (2 * Real.pi * σ2))) σ2 :=
    hlog.const_mul _
  have h2s : HasDerivAt (fun s : ℝ ↦ 2 * s) 2 σ2 := by
    simpa using (hasDerivAt_id σ2).const_mul (2 : ℝ)
  have hinv : HasDerivAt (fun s : ℝ ↦ (2 * s)⁻¹) (-(2 : ℝ) / (2 * σ2) ^ 2) σ2 :=
    h2s.inv (by positivity)
  have hterm2 : HasDerivAt (fun s : ℝ ↦ (gmrfLocalResidual μ β xc xn) ^ 2 / (2 * s))
      ((gmrfLocalResidual μ β xc xn) ^ 2 * (-(2 : ℝ) / (2 * σ2) ^ 2)) σ2 := by
    simpa [div_eq_mul_inv] using hinv.const_mul ((gmrfLocalResidual μ β xc xn) ^ 2)
  convert hterm1.fun_sub hterm2 using 1
  field_simp [hvar.ne', Real.pi_ne_zero]
  ring

/-- Derivative of `gmrfLogLocalDensity` with respect to the inverse temperature `β`. -/
theorem hasDerivAt_gmrfLogLocalDensity_beta {η : Type*} [Fintype η]
    (μ σ2 β xc : ℝ) (xn : η → ℝ) :
    HasDerivAt (fun b : ℝ ↦ gmrfLogLocalDensity (gmrfParamVec μ σ2 b) xc xn)
      (gmrfScoreBeta (gmrfParamVec μ σ2 β) xc xn) β := by
  have hfn : (fun b : ℝ ↦ gmrfLogLocalDensity (gmrfParamVec μ σ2 b) xc xn) =
      fun b ↦ -(1 / 2 : ℝ) * Real.log (2 * Real.pi * σ2) -
        (gmrfLocalResidual μ b xc xn) ^ 2 / (2 * σ2) := by
    ext b
    rw [gmrfLogLocalDensity_def, gmrfParamVec_zero, gmrfParamVec_one, gmrfParamVec_two]
  rw [hfn, gmrfScoreBeta_def, gmrfParamVec_zero, gmrfParamVec_one, gmrfParamVec_two]
  have hU := hasDerivAt_gmrfLocalResidual_beta μ β xc xn
  have hU2 : HasDerivAt (fun b : ℝ ↦ (gmrfLocalResidual μ b xc xn) ^ 2)
      (2 * gmrfLocalResidual μ β xc xn * -(∑ j : η, (xn j - μ))) β := by
    simpa [pow_one] using hU.fun_pow 2
  have hfull := (hasDerivAt_const β (-(1 / 2 : ℝ) * Real.log (2 * Real.pi * σ2))).fun_sub
    (hU2.div_const (2 * σ2))
  convert hfull using 1
  by_cases hs : σ2 = 0
  · simp [hs]
  · field_simp [hs]
    ring

/-- Derivative of `gmrfLocalDensity` with respect to the mean `μ` when `0 < σ²`. -/
theorem hasDerivAt_gmrfLocalDensity_mu {η : Type*} [Fintype η]
    {σ2 : ℝ} (hvar : 0 < σ2) (μ β xc : ℝ) (xn : η → ℝ) :
    HasDerivAt (fun m : ℝ ↦ gmrfLocalDensity (gmrfParamVec m σ2 β) xc xn)
      (gmrfLocalDensity (gmrfParamVec μ σ2 β) xc xn *
        gmrfScoreMu (Fintype.card η) (gmrfParamVec μ σ2 β) xc xn) μ := by
  have heq : (fun m : ℝ ↦ gmrfLocalDensity (gmrfParamVec m σ2 β) xc xn) =
      fun m ↦ Real.exp (gmrfLogLocalDensity (gmrfParamVec m σ2 β) xc xn) := by
    ext m
    rw [← log_gmrfLocalDensity (by simpa using hvar),
      Real.exp_log (gmrfLocalDensity_pos (by simpa using hvar) _ _)]
  rw [heq]
  convert (hasDerivAt_gmrfLogLocalDensity_mu μ σ2 β xc xn).exp using 1
  rw [← log_gmrfLocalDensity (by simpa using hvar),
    Real.exp_log (gmrfLocalDensity_pos (by simpa using hvar) _ _)]

/-- Derivative of `gmrfLocalDensity` with respect to the variance `σ²` when `0 < σ²`. -/
theorem hasDerivAt_gmrfLocalDensity_var {η : Type*} [Fintype η]
    {σ2 : ℝ} (hvar : 0 < σ2) (μ β xc : ℝ) (xn : η → ℝ) :
    HasDerivAt (fun s : ℝ ↦ gmrfLocalDensity (gmrfParamVec μ s β) xc xn)
      (gmrfLocalDensity (gmrfParamVec μ σ2 β) xc xn *
        gmrfScoreVar (gmrfParamVec μ σ2 β) xc xn) σ2 := by
  have hexp := (hasDerivAt_gmrfLogLocalDensity_var hvar μ β xc xn).exp
  have hev : (fun s : ℝ ↦ gmrfLocalDensity (gmrfParamVec μ s β) xc xn) =ᶠ[𝓝 σ2]
      fun s ↦ Real.exp (gmrfLogLocalDensity (gmrfParamVec μ s β) xc xn) := by
    filter_upwards [Ioi_mem_nhds hvar] with s hs
    have hs' : 0 < (gmrfParamVec μ s β) 1 := by simpa using hs
    rw [← log_gmrfLocalDensity hs', Real.exp_log (gmrfLocalDensity_pos hs' _ _)]
  refine hexp.congr_of_eventuallyEq hev |>.congr_deriv ?_
  rw [← log_gmrfLocalDensity (by simpa using hvar),
    Real.exp_log (gmrfLocalDensity_pos (by simpa using hvar) _ _)]

/-- Derivative of `gmrfLocalDensity` with respect to the inverse temperature `β` when `0 < σ²`. -/
theorem hasDerivAt_gmrfLocalDensity_beta {η : Type*} [Fintype η]
    {σ2 : ℝ} (hvar : 0 < σ2) (μ β xc : ℝ) (xn : η → ℝ) :
    HasDerivAt (fun b : ℝ ↦ gmrfLocalDensity (gmrfParamVec μ σ2 b) xc xn)
      (gmrfLocalDensity (gmrfParamVec μ σ2 β) xc xn *
        gmrfScoreBeta (gmrfParamVec μ σ2 β) xc xn) β := by
  have heq : (fun b : ℝ ↦ gmrfLocalDensity (gmrfParamVec μ σ2 b) xc xn) =
      fun b ↦ Real.exp (gmrfLogLocalDensity (gmrfParamVec μ σ2 b) xc xn) := by
    ext b
    rw [← log_gmrfLocalDensity (by simpa using hvar),
      Real.exp_log (gmrfLocalDensity_pos (by simpa using hvar) _ _)]
  rw [heq]
  convert (hasDerivAt_gmrfLogLocalDensity_beta μ σ2 β xc xn).exp using 1
  rw [← log_gmrfLocalDensity (by simpa using hvar),
    Real.exp_log (gmrfLocalDensity_pos (by simpa using hvar) _ _)]

end ScoreDerivatives

/-! ### 2. Gaussian moments, score integrability & Fisher information integrals -/

section GaussianMomentsAndFisher

/-- Continuous linear functional evaluating the sum of neighbor deviations
`∑ j : η, x (Sum.inr j)` on `EuclideanSpace ℝ (Unit ⊕ η)`. -/
noncomputable def gmrfNbrSumDual {η : Type*} [Fintype η] :
    StrongDual ℝ (EuclideanSpace ℝ (Unit ⊕ η)) :=
  ∑ j : η, EuclideanSpace.proj (𝕜 := ℝ) (Sum.inr j)

/-- Definitional unfolding of `gmrfNbrSumDual`. -/
lemma gmrfNbrSumDual_def {η : Type*} [Fintype η] :
    (gmrfNbrSumDual : StrongDual ℝ (EuclideanSpace ℝ (Unit ⊕ η))) =
      ∑ j : η, EuclideanSpace.proj (𝕜 := ℝ) (Sum.inr j) := by rfl

/-- Pointwise evaluation of `gmrfNbrSumDual`. -/
@[simp, grind =] lemma gmrfNbrSumDual_apply {η : Type*} [Fintype η]
    (x : EuclideanSpace ℝ (Unit ⊕ η)) :
    gmrfNbrSumDual x = ∑ j : η, x (Sum.inr j) := by
  simp [gmrfNbrSumDual_def]

/-- Continuous linear functional evaluating the linear residual form
`x (Sum.inl ()) - β * ∑ j : η, x (Sum.inr j)` on `EuclideanSpace ℝ (Unit ⊕ η)`. -/
noncomputable def gmrfResidualDual {η : Type*} [Fintype η] (β : ℝ) :
    StrongDual ℝ (EuclideanSpace ℝ (Unit ⊕ η)) :=
  EuclideanSpace.proj (𝕜 := ℝ) (Sum.inl ()) - β • gmrfNbrSumDual

/-- Definitional unfolding of `gmrfResidualDual`. -/
lemma gmrfResidualDual_def {η : Type*} [Fintype η] (β : ℝ) :
    (gmrfResidualDual β : StrongDual ℝ (EuclideanSpace ℝ (Unit ⊕ η))) =
      EuclideanSpace.proj (𝕜 := ℝ) (Sum.inl ()) - β • gmrfNbrSumDual := by rfl

/-- Pointwise evaluation of `gmrfResidualDual`. -/
@[simp, grind =] lemma gmrfResidualDual_apply {η : Type*} [Fintype η] (β : ℝ)
    (x : EuclideanSpace ℝ (Unit ⊕ η)) :
    gmrfResidualDual β x = x (Sum.inl ()) - β * ∑ j : η, x (Sum.inr j) := by
  simp [gmrfResidualDual_def, smul_eq_mul]

private lemma gmrfNbrSumDual_sub_const {η : Type*} [Fintype η] (μ : ℝ)
    (x : EuclideanSpace ℝ (Unit ⊕ η)) :
    gmrfNbrSumDual (x - WithLp.toLp 2 (fun _ : Unit ⊕ η ↦ μ)) =
      ∑ j : η, (x (Sum.inr j) - μ) := by
  simp [gmrfNbrSumDual_apply]

private lemma gmrfResidualDual_sub_const {η : Type*} [Fintype η] (μ β : ℝ)
    (x : EuclideanSpace ℝ (Unit ⊕ η)) :
    gmrfResidualDual β (x - WithLp.toLp 2 (fun _ : Unit ⊕ η ↦ μ)) =
      gmrfLocalResidual μ β (x (Sum.inl ())) (fun j ↦ x (Sum.inr j)) := by
  rw [gmrfResidualDual_apply, gmrfLocalResidual_def]
  simp

private lemma covarianceBilinDual_proj_patch {η : Type*} [Fintype η] [DecidableEq η]
    (θ : Fin 3 → ℝ) (ρ : η → ℝ) (sigmaM : Matrix η η ℝ)
    (hS : (patchCovMatrix (θ 1) ρ sigmaM).PosSemidef) (i j : Unit ⊕ η) :
    covarianceBilinDual
        (multivariateGaussian (WithLp.toLp 2 fun _ : Unit ⊕ η ↦ θ 0)
          (patchCovMatrix (θ 1) ρ sigmaM))
        (EuclideanSpace.proj (𝕜 := ℝ) i) (EuclideanSpace.proj (𝕜 := ℝ) j) =
      patchCovMatrix (θ 1) ρ sigmaM i j := by
  rw [covarianceBilinDual_eq_covariance IsGaussian.memLp_two_id]
  simpa only [EuclideanSpace.coe_proj] using covariance_eval_multivariateGaussian hS i j

/-- Covariance of `gmrfNbrSumDual` with itself under the patch Gaussian `N(μ 1, Σ_p)`. -/
theorem covarianceBilinDual_gmrfNbrSumDual {η : Type*} [Fintype η] [DecidableEq η]
    (θ : Fin 3 → ℝ) (ρ : η → ℝ) (sigmaM : Matrix η η ℝ)
    (hS : (patchCovMatrix (θ 1) ρ sigmaM).PosSemidef) :
    covarianceBilinDual
        (multivariateGaussian (WithLp.toLp 2 fun _ : Unit ⊕ η ↦ θ 0)
          (patchCovMatrix (θ 1) ρ sigmaM))
        gmrfNbrSumDual gmrfNbrSumDual =
      matEntrySum sigmaM := by
  rw [gmrfNbrSumDual_def, map_sum, matEntrySum_def]
  simp only [sum_apply, map_sum]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
  rw [covarianceBilinDual_proj_patch θ ρ sigmaM hS, patchCovMatrix_inr_inr]
  simpa [patchCovMatrix_inr_inr] using hS.isHermitian.apply (Sum.inr j) (Sum.inr k)

/-- Cross-covariance between `gmrfResidualDual (θ 2)` and `gmrfNbrSumDual` under `N(μ 1, Σ_p)`. -/
theorem covarianceBilinDual_gmrfResidualDual_gmrfNbrSumDual {η : Type*} [Fintype η] [DecidableEq η]
    (θ : Fin 3 → ℝ) (ρ : η → ℝ) (sigmaM : Matrix η η ℝ)
    (hS : (patchCovMatrix (θ 1) ρ sigmaM).PosSemidef) :
    covarianceBilinDual
        (multivariateGaussian (WithLp.toLp 2 fun _ : Unit ⊕ η ↦ θ 0)
          (patchCovMatrix (θ 1) ρ sigmaM))
        (gmrfResidualDual (θ 2)) gmrfNbrSumDual =
      vecEntrySum ρ - θ 2 * matEntrySum sigmaM := by
  rw [gmrfResidualDual_def, map_sub, map_smul, sub_apply, smul_apply, smul_eq_mul,
    covarianceBilinDual_gmrfNbrSumDual θ ρ sigmaM hS, gmrfNbrSumDual_def, map_sum, vecEntrySum_def]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [covarianceBilinDual_proj_patch θ ρ sigmaM hS, patchCovMatrix_inl_inr]

/-- Variance of `gmrfResidualDual (θ 2)` under the patch Gaussian `N(μ 1, Σ_p)`. -/
theorem covarianceBilinDual_gmrfResidualDual {η : Type*} [Fintype η] [DecidableEq η]
    (θ : Fin 3 → ℝ) (ρ : η → ℝ) (sigmaM : Matrix η η ℝ)
    (hS : (patchCovMatrix (θ 1) ρ sigmaM).PosSemidef) :
    covarianceBilinDual
        (multivariateGaussian (WithLp.toLp 2 fun _ : Unit ⊕ η ↦ θ 0)
          (patchCovMatrix (θ 1) ρ sigmaM))
        (gmrfResidualDual (θ 2)) (gmrfResidualDual (θ 2)) =
      θ 1 - 2 * θ 2 * vecEntrySum ρ + (θ 2) ^ 2 * matEntrySum sigmaM := by
  set P := multivariateGaussian (WithLp.toLp 2 fun _ : Unit ⊕ η ↦ θ 0)
    (patchCovMatrix (θ 1) ρ sigmaM)
  have hWW : covarianceBilinDual P gmrfNbrSumDual gmrfNbrSumDual = matEntrySum sigmaM :=
    covarianceBilinDual_gmrfNbrSumDual θ ρ sigmaM hS
  have hUW : covarianceBilinDual P (EuclideanSpace.proj (𝕜 := ℝ) (Sum.inl ()))
      gmrfNbrSumDual = vecEntrySum ρ := by
    rw [gmrfNbrSumDual_def, map_sum, vecEntrySum_def]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [covarianceBilinDual_proj_patch θ ρ sigmaM hS, patchCovMatrix_inl_inr]
  have hWU : covarianceBilinDual P gmrfNbrSumDual
      (EuclideanSpace.proj (𝕜 := ℝ) (Sum.inl ())) = vecEntrySum ρ := by
    rw [covarianceBilinDual_comm, hUW]
  have hUU : covarianceBilinDual P (EuclideanSpace.proj (𝕜 := ℝ) (Sum.inl ()))
      (EuclideanSpace.proj (𝕜 := ℝ) (Sum.inl ())) = θ 1 := by
    rw [covarianceBilinDual_proj_patch θ ρ sigmaM hS, patchCovMatrix_inl_inl]
  simp only [gmrfResidualDual_def, map_sub, map_smul, sub_apply, smul_apply, smul_eq_mul,
    hUU, hUW, hWU, hWW]
  ring

private lemma integrable_gmrfResidual_pow_mul_nbrSum_pow {η : Type*} [Fintype η] [DecidableEq η]
    (m : EuclideanSpace ℝ (Unit ⊕ η)) (S : Matrix (Unit ⊕ η) (Unit ⊕ η) ℝ)
    (β : ℝ) (k l : ℕ) :
    Integrable
      (fun x : EuclideanSpace ℝ (Unit ⊕ η) ↦
        gmrfResidualDual β (x - m) ^ k * gmrfNbrSumDual (x - m) ^ l)
      (multivariateGaussian m S) := by
  let L : Fin k ⊕ Fin l → StrongDual ℝ (EuclideanSpace ℝ (Unit ⊕ η)) :=
    Sum.elim (fun _ ↦ gmrfResidualDual β) (fun _ ↦ gmrfNbrSumDual)
  let c : Fin k ⊕ Fin l → ℝ :=
    Sum.elim (fun _ ↦ -gmrfResidualDual β m) (fun _ ↦ -gmrfNbrSumDual m)
  have hint := IsGaussian.integrable_prod_clm (multivariateGaussian m S)
    (Finset.univ : Finset (Fin k ⊕ Fin l)) L c
  refine hint.congr (ae_of_all _ fun x ↦ ?_)
  have hU : gmrfResidualDual β x + -gmrfResidualDual β m = gmrfResidualDual β (x - m) := by
    rw [map_sub, sub_eq_add_neg]
  have hW : gmrfNbrSumDual x + -gmrfNbrSumDual m = gmrfNbrSumDual (x - m) := by
    rw [map_sub, sub_eq_add_neg]
  simp only [L, c, Fintype.prod_sum_type, Sum.elim_inl, Sum.elim_inr,
    Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [hU, hW]

private lemma scoreMu_eq_dual {η : Type*} [Fintype η] (Δ : ℕ) (θ : Fin 3 → ℝ)
    (x : EuclideanSpace ℝ (Unit ⊕ η)) :
    gmrfScoreMu Δ θ (x (Sum.inl ())) (fun j ↦ x (Sum.inr j)) =
      ((1 - θ 2 * (Δ : ℝ)) / θ 1) *
        gmrfResidualDual (θ 2) (x - WithLp.toLp 2 fun _ : Unit ⊕ η ↦ θ 0) := by
  rw [gmrfScoreMu_def, gmrfResidualDual_sub_const]

private lemma scoreVar_eq_dual {η : Type*} [Fintype η] (θ : Fin 3 → ℝ)
    (x : EuclideanSpace ℝ (Unit ⊕ η)) :
    gmrfScoreVar θ (x (Sum.inl ())) (fun j ↦ x (Sum.inr j)) =
      -(1 / (2 * θ 1)) +
        gmrfResidualDual (θ 2) (x - WithLp.toLp 2 fun _ : Unit ⊕ η ↦ θ 0) ^ 2 /
          (2 * (θ 1) ^ 2) := by
  rw [gmrfScoreVar_def, gmrfResidualDual_sub_const]

private lemma scoreBeta_eq_dual {η : Type*} [Fintype η] (θ : Fin 3 → ℝ)
    (x : EuclideanSpace ℝ (Unit ⊕ η)) :
    gmrfScoreBeta θ (x (Sum.inl ())) (fun j ↦ x (Sum.inr j)) =
      (gmrfResidualDual (θ 2) (x - WithLp.toLp 2 fun _ : Unit ⊕ η ↦ θ 0) *
        gmrfNbrSumDual (x - WithLp.toLp 2 fun _ : Unit ⊕ η ↦ θ 0)) / θ 1 := by
  rw [gmrfScoreBeta_def, gmrfResidualDual_sub_const, gmrfNbrSumDual_sub_const]

private lemma fin3_cases (a : Fin 3) : a = 0 ∨ a = 1 ∨ a = 2 := by
  fin_cases a <;> simp

/-- Each component of `gmrfScoreVec` is integrable under the patch Gaussian `N(μ 1, Σ_p)`. -/
theorem integrable_gmrfScore {η : Type*} [Fintype η] [DecidableEq η]
    (Δ : ℕ) (θ : Fin 3 → ℝ) (ρ : η → ℝ) (sigmaM : Matrix η η ℝ) (a : Fin 3) :
    Integrable
      (fun x : EuclideanSpace ℝ (Unit ⊕ η) ↦
        gmrfScoreVec Δ θ (x (Sum.inl ())) (fun j ↦ x (Sum.inr j)) a)
      (multivariateGaussian (WithLp.toLp 2 fun _ : Unit ⊕ η ↦ θ 0)
        (patchCovMatrix (θ 1) ρ sigmaM)) := by
  set m : EuclideanSpace ℝ (Unit ⊕ η) := WithLp.toLp 2 fun _ ↦ θ 0
  set P := multivariateGaussian m (patchCovMatrix (θ 1) ρ sigmaM)
  have hint (k l : ℕ) :
      Integrable (fun x ↦ gmrfResidualDual (θ 2) (x - m) ^ k * gmrfNbrSumDual (x - m) ^ l) P :=
    integrable_gmrfResidual_pow_mul_nbrSum_pow m _ (θ 2) k l
  rcases fin3_cases a with rfl | rfl | rfl
  · refine ((hint 1 0).const_mul ((1 - θ 2 * (Δ : ℝ)) / θ 1)).congr
      (ae_of_all _ fun x ↦ ?_)
    dsimp only [m]; rw [gmrfScoreVec_zero, scoreMu_eq_dual]; simp only [pow_zero, pow_one, mul_one]
  · refine ((integrable_const (-(1 / (2 * θ 1))) (μ := P)).add
      ((hint 2 0).div_const (2 * (θ 1) ^ 2))).congr (ae_of_all _ fun x ↦ ?_)
    dsimp only [m, Pi.add_apply]; rw [gmrfScoreVec_one, scoreVar_eq_dual]
    simp only [pow_zero, mul_one]
  · refine ((hint 1 1).div_const (θ 1)).congr (ae_of_all _ fun x ↦ ?_)
    dsimp only [m]; rw [gmrfScoreVec_two, scoreBeta_eq_dual]; simp only [pow_one]

/-- Every product of two score components is integrable under the patch Gaussian `N(μ 1, Σ_p)`. -/
theorem integrable_gmrfScore_mul {η : Type*} [Fintype η] [DecidableEq η]
    (Δ : ℕ) (θ : Fin 3 → ℝ) (ρ : η → ℝ) (sigmaM : Matrix η η ℝ) (a b : Fin 3) :
    Integrable
      (fun x : EuclideanSpace ℝ (Unit ⊕ η) ↦
        gmrfScoreVec Δ θ (x (Sum.inl ())) (fun j ↦ x (Sum.inr j)) a *
          gmrfScoreVec Δ θ (x (Sum.inl ())) (fun j ↦ x (Sum.inr j)) b)
      (multivariateGaussian (WithLp.toLp 2 fun _ : Unit ⊕ η ↦ θ 0)
        (patchCovMatrix (θ 1) ρ sigmaM)) := by
  set m : EuclideanSpace ℝ (Unit ⊕ η) := WithLp.toLp 2 fun _ ↦ θ 0
  set S := patchCovMatrix (θ 1) ρ sigmaM
  set P := multivariateGaussian m S
  have hint (k l : ℕ) :
      Integrable (fun x ↦ gmrfResidualDual (θ 2) (x - m) ^ k * gmrfNbrSumDual (x - m) ^ l) P :=
    integrable_gmrfResidual_pow_mul_nbrSum_pow m S (θ 2) k l
  have h01 : Integrable (fun x : EuclideanSpace ℝ (Unit ⊕ η) ↦
      gmrfScoreMu Δ θ (x (Sum.inl ())) (fun j ↦ x (Sum.inr j)) *
        gmrfScoreVar θ (x (Sum.inl ())) (fun j ↦ x (Sum.inr j))) P := by
    refine (((hint 1 0).const_mul (-((1 - θ 2 * (Δ : ℝ)) / (2 * (θ 1) ^ 2)))).add
      ((hint 3 0).const_mul ((1 - θ 2 * (Δ : ℝ)) / (2 * (θ 1) ^ 3)))).congr
      (ae_of_all _ fun x ↦ ?_)
    dsimp only [m, Pi.add_apply]; rw [scoreMu_eq_dual, scoreVar_eq_dual]
    simp only [pow_zero, pow_one, mul_one]
    by_cases hs : θ 1 = 0
    · simp [hs]
    · field_simp [hs]
  have h02 : Integrable (fun x : EuclideanSpace ℝ (Unit ⊕ η) ↦
      gmrfScoreMu Δ θ (x (Sum.inl ())) (fun j ↦ x (Sum.inr j)) *
        gmrfScoreBeta θ (x (Sum.inl ())) (fun j ↦ x (Sum.inr j))) P := by
    refine ((hint 2 1).const_mul ((1 - θ 2 * (Δ : ℝ)) / (θ 1) ^ 2)).congr
      (ae_of_all _ fun x ↦ ?_)
    dsimp only [m]; rw [scoreMu_eq_dual, scoreBeta_eq_dual]; simp only [pow_one]
    by_cases hs : θ 1 = 0
    · simp [hs]
    · field_simp [hs]
  have h12 : Integrable (fun x : EuclideanSpace ℝ (Unit ⊕ η) ↦
      gmrfScoreVar θ (x (Sum.inl ())) (fun j ↦ x (Sum.inr j)) *
        gmrfScoreBeta θ (x (Sum.inl ())) (fun j ↦ x (Sum.inr j))) P := by
    refine (((hint 1 1).const_mul (-(1 / (2 * (θ 1) ^ 2)))).add
      ((hint 3 1).const_mul (1 / (2 * (θ 1) ^ 3)))).congr (ae_of_all _ fun x ↦ ?_)
    dsimp only [m, Pi.add_apply]; rw [scoreVar_eq_dual, scoreBeta_eq_dual]
    simp only [pow_one]
    by_cases hs : θ 1 = 0
    · simp [hs]
    · field_simp [hs]
  rcases fin3_cases a with rfl | rfl | rfl <;> rcases fin3_cases b with rfl | rfl | rfl
  · refine ((hint 2 0).const_mul (((1 - θ 2 * (Δ : ℝ)) / θ 1) ^ 2)).congr
      (ae_of_all _ fun x ↦ ?_)
    dsimp only [m]; rw [gmrfScoreVec_zero, scoreMu_eq_dual]; simp only [pow_zero, mul_one]; ring
  · exact h01
  · exact h02
  · simpa only [gmrfScoreVec_one, gmrfScoreVec_zero, mul_comm] using h01
  · refine (((integrable_const (1 / (4 * (θ 1) ^ 2)) (μ := P)).add
      ((hint 2 0).const_mul (-(1 / (2 * (θ 1) ^ 3))))).add
      ((hint 4 0).const_mul (1 / (4 * (θ 1) ^ 4)))).congr (ae_of_all _ fun x ↦ ?_)
    dsimp only [m, Pi.add_apply]; rw [gmrfScoreVec_one, scoreVar_eq_dual]
    simp only [pow_zero, mul_one]
    by_cases hs : θ 1 = 0
    · simp [hs]
    · field_simp [hs]; ring
  · exact h12
  · simpa only [gmrfScoreVec_two, gmrfScoreVec_zero, mul_comm] using h02
  · simpa only [gmrfScoreVec_two, gmrfScoreVec_one, mul_comm] using h12
  · refine ((hint 2 2).div_const ((θ 1) ^ 2)).congr (ae_of_all _ fun x ↦ ?_)
    dsimp only [m]; rw [gmrfScoreVec_two, scoreBeta_eq_dual]
    by_cases hs : θ 1 = 0
    · simp [hs]
    · field_simp [hs]

private lemma integral_dual_sub_const_eq_zero {η : Type*} [Fintype η] [DecidableEq η]
    (m : EuclideanSpace ℝ (Unit ⊕ η)) (S : Matrix (Unit ⊕ η) (Unit ⊕ η) ℝ)
    (L : StrongDual ℝ (EuclideanSpace ℝ (Unit ⊕ η))) :
    ∫ x, L (x - m) ∂multivariateGaussian m S = 0 := by
  have hL : (multivariateGaussian m S)[L] = L m := by
    rw [IsGaussian.integral_dual, integral_id_multivariateGaussian]
  have hsub : (fun x ↦ L (x - m)) = fun x ↦ L x - (multivariateGaussian m S)[L] := by
    ext x
    rw [map_sub, hL]
  rw [hsub, integral_sub (IsGaussian.integrable_dual _ L) (integrable_const _)]
  simp [hL]

private lemma integral_dual_mul_dual_sub_const {η : Type*} [Fintype η] [DecidableEq η]
    (m : EuclideanSpace ℝ (Unit ⊕ η)) (S : Matrix (Unit ⊕ η) (Unit ⊕ η) ℝ)
    (L₁ L₂ : StrongDual ℝ (EuclideanSpace ℝ (Unit ⊕ η))) :
    ∫ x, L₁ (x - m) * L₂ (x - m) ∂multivariateGaussian m S =
      covarianceBilinDual (multivariateGaussian m S) L₁ L₂ := by
  rw [covarianceBilinDual_apply' IsGaussian.memLp_two_id, integral_id_multivariateGaussian']

private lemma integral_three_dual_sub_const_eq_zero {η : Type*} [Fintype η] [DecidableEq η]
    (m : EuclideanSpace ℝ (Unit ⊕ η)) (S : Matrix (Unit ⊕ η) (Unit ⊕ η) ℝ)
    (L₁ L₂ L₃ : StrongDual ℝ (EuclideanSpace ℝ (Unit ⊕ η))) :
    ∫ x, L₁ (x - m) * L₂ (x - m) * L₃ (x - m) ∂multivariateGaussian m S = 0 := by
  let L : Fin 3 → StrongDual ℝ (EuclideanSpace ℝ (Unit ⊕ η)) := ![L₁, L₂, L₃]
  have hodd := IsGaussian.integral_prod_sub_dual_eq_zero_of_odd
    (multivariateGaussian m S) (Finset.univ : Finset (Fin 3)) L (by decide)
  have hmean (i : Fin 3) : (multivariateGaussian m S)[L i] = L i m := by
    rw [IsGaussian.integral_dual, integral_id_multivariateGaussian]
  refine Eq.trans ?_ hodd
  refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
  simp [L, Fin.prod_univ_three, hmean, map_sub, mul_assoc]

private lemma integral_four_dual_sub_const {η : Type*} [Fintype η] [DecidableEq η]
    (m : EuclideanSpace ℝ (Unit ⊕ η)) (S : Matrix (Unit ⊕ η) (Unit ⊕ η) ℝ)
    (L₁ L₂ L₃ L₄ : StrongDual ℝ (EuclideanSpace ℝ (Unit ⊕ η))) :
    ∫ x, L₁ (x - m) * L₂ (x - m) * L₃ (x - m) * L₄ (x - m) ∂multivariateGaussian m S =
      covarianceBilinDual (multivariateGaussian m S) L₁ L₂ *
        covarianceBilinDual (multivariateGaussian m S) L₃ L₄ +
      covarianceBilinDual (multivariateGaussian m S) L₁ L₃ *
        covarianceBilinDual (multivariateGaussian m S) L₂ L₄ +
      covarianceBilinDual (multivariateGaussian m S) L₁ L₄ *
        covarianceBilinDual (multivariateGaussian m S) L₂ L₃ := by
  simpa only [integral_id_multivariateGaussian'] using
    IsGaussian.integral_mul_mul_mul_sub_dual (multivariateGaussian m S) L₁ L₂ L₃ L₄

/-- The local residual `(x_i - μ) - β ∑_j (x_j - μ)` has zero mean under `N(μ 1, Σ_p)`. -/
theorem integral_gmrfLocalResidual_eq_zero {η : Type*} [Fintype η] [DecidableEq η]
    (θ : Fin 3 → ℝ) (ρ : η → ℝ) (sigmaM : Matrix η η ℝ) :
    ∫ x : EuclideanSpace ℝ (Unit ⊕ η),
        gmrfLocalResidual (θ 0) (θ 2) (x (Sum.inl ())) (fun j ↦ x (Sum.inr j))
      ∂multivariateGaussian (WithLp.toLp 2 fun _ : Unit ⊕ η ↦ θ 0)
        (patchCovMatrix (θ 1) ρ sigmaM) = 0 := by
  have heq : (fun x : EuclideanSpace ℝ (Unit ⊕ η) ↦
      gmrfLocalResidual (θ 0) (θ 2) (x (Sum.inl ())) (fun j ↦ x (Sum.inr j))) =
      fun x ↦ gmrfResidualDual (θ 2) (x - WithLp.toLp 2 fun _ : Unit ⊕ η ↦ θ 0) := by
    ext x
    rw [gmrfResidualDual_sub_const]
  rw [heq]
  exact integral_dual_sub_const_eq_zero _ _ _

/-- The mean score component `gmrfScoreMu` has expectation zero under `N(μ 1, Σ_p)`. -/
theorem integral_gmrfScoreMu_eq_zero {η : Type*} [Fintype η] [DecidableEq η]
    (Δ : ℕ) (θ : Fin 3 → ℝ) (ρ : η → ℝ) (sigmaM : Matrix η η ℝ) :
    ∫ x : EuclideanSpace ℝ (Unit ⊕ η),
        gmrfScoreMu Δ θ (x (Sum.inl ())) (fun j ↦ x (Sum.inr j))
      ∂multivariateGaussian (WithLp.toLp 2 fun _ : Unit ⊕ η ↦ θ 0)
        (patchCovMatrix (θ 1) ρ sigmaM) = 0 := by
  simp_rw [gmrfScoreMu_def, integral_const_mul, integral_gmrfLocalResidual_eq_zero, mul_zero]

/-- Expectation of `gmrfScoreVar` under `N(μ 1, Σ_p)` (vanishing whenever `β = 0`). -/
theorem integral_gmrfScoreVar {η : Type*} [Fintype η] [DecidableEq η]
    (θ : Fin 3 → ℝ) (ρ : η → ℝ) (sigmaM : Matrix η η ℝ)
    (hvar : 0 < θ 1) (hS : (patchCovMatrix (θ 1) ρ sigmaM).PosSemidef) :
    ∫ x : EuclideanSpace ℝ (Unit ⊕ η),
        gmrfScoreVar θ (x (Sum.inl ())) (fun j ↦ x (Sum.inr j))
      ∂multivariateGaussian (WithLp.toLp 2 fun _ : Unit ⊕ η ↦ θ 0)
        (patchCovMatrix (θ 1) ρ sigmaM) =
      -(2 * θ 2 * vecEntrySum ρ - (θ 2) ^ 2 * matEntrySum sigmaM) / (2 * (θ 1) ^ 2) := by
  set m : EuclideanSpace ℝ (Unit ⊕ η) := WithLp.toLp 2 fun _ ↦ θ 0
  set S := patchCovMatrix (θ 1) ρ sigmaM
  set P := multivariateGaussian m S
  set L : StrongDual ℝ (EuclideanSpace ℝ (Unit ⊕ η)) := gmrfResidualDual (θ 2)
  have hint : Integrable (fun x ↦ L (x - m) ^ 2 / (2 * (θ 1) ^ 2)) P :=
    (integrable_gmrfResidual_pow_mul_nbrSum_pow m S (θ 2) 2 0).congr
      (ae_of_all _ fun x ↦ by simp [L]) |>.div_const _
  have heq : (fun x : EuclideanSpace ℝ (Unit ⊕ η) ↦
      gmrfScoreVar θ (x (Sum.inl ())) (fun j ↦ x (Sum.inr j))) =
      fun x ↦ -(1 / (2 * θ 1)) + L (x - m) ^ 2 / (2 * (θ 1) ^ 2) := by
    ext x
    exact scoreVar_eq_dual θ x
  rw [heq, integral_add (integrable_const _) hint, integral_const, probReal_univ, one_smul,
    integral_div]
  have hsq : ∫ x, L (x - m) ^ 2 ∂P =
      θ 1 - 2 * θ 2 * vecEntrySum ρ + (θ 2) ^ 2 * matEntrySum sigmaM := by
    trans ∫ x, L (x - m) * L (x - m) ∂P
    · exact integral_congr_ae (ae_of_all _ fun x ↦ sq _)
    · rw [integral_dual_mul_dual_sub_const]
      exact covarianceBilinDual_gmrfResidualDual θ ρ sigmaM hS
  rw [hsq]
  field_simp [hvar.ne']
  ring

/-- At `β = 0`, `gmrfScoreVar` has expectation zero under `N(μ 1, Σ_p)`. -/
theorem integral_gmrfScoreVar_beta_zero {η : Type*} [Fintype η] [DecidableEq η]
    (μ σ2 : ℝ) (ρ : η → ℝ) (sigmaM : Matrix η η ℝ)
    (hvar : 0 < σ2) (hS : (patchCovMatrix σ2 ρ sigmaM).PosSemidef) :
    ∫ x : EuclideanSpace ℝ (Unit ⊕ η),
        gmrfScoreVar (gmrfParamVec μ σ2 0) (x (Sum.inl ())) (fun j ↦ x (Sum.inr j))
      ∂multivariateGaussian (WithLp.toLp 2 fun _ : Unit ⊕ η ↦ μ)
        (patchCovMatrix σ2 ρ sigmaM) = 0 := by
  have h := integral_gmrfScoreVar (gmrfParamVec μ σ2 0) ρ sigmaM
    (by simpa using hvar) (by simpa using hS)
  simpa using h

/-- Expectation of `gmrfScoreBeta` under `N(μ 1, Σ_p)`. -/
theorem integral_gmrfScoreBeta {η : Type*} [Fintype η] [DecidableEq η]
    (θ : Fin 3 → ℝ) (ρ : η → ℝ) (sigmaM : Matrix η η ℝ)
    (hS : (patchCovMatrix (θ 1) ρ sigmaM).PosSemidef) :
    ∫ x : EuclideanSpace ℝ (Unit ⊕ η),
        gmrfScoreBeta θ (x (Sum.inl ())) (fun j ↦ x (Sum.inr j))
      ∂multivariateGaussian (WithLp.toLp 2 fun _ : Unit ⊕ η ↦ θ 0)
        (patchCovMatrix (θ 1) ρ sigmaM) =
      (vecEntrySum ρ - θ 2 * matEntrySum sigmaM) / θ 1 := by
  set m : EuclideanSpace ℝ (Unit ⊕ η) := WithLp.toLp 2 fun _ ↦ θ 0
  have heq : (fun x : EuclideanSpace ℝ (Unit ⊕ η) ↦
      gmrfScoreBeta θ (x (Sum.inl ())) (fun j ↦ x (Sum.inr j))) =
      fun x ↦ (gmrfResidualDual (θ 2) (x - m) * gmrfNbrSumDual (x - m)) / θ 1 := by
    ext x
    exact scoreBeta_eq_dual θ x
  rw [heq, integral_div, integral_dual_mul_dual_sub_const,
    covarianceBilinDual_gmrfResidualDual_gmrfNbrSumDual θ ρ sigmaM hS]

/-- `(0, 0)` Fisher expectation `E[(∂_μ log p)²] = g₁₁(θ)`. -/
theorem integral_gmrfScore_00 {η : Type*} [Fintype η] [DecidableEq η]
    (θ : Fin 3 → ℝ) (ρ : η → ℝ) (sigmaM : Matrix η η ℝ)
    (hvar : 0 < θ 1) (hS : (patchCovMatrix (θ 1) ρ sigmaM).PosSemidef) :
    ∫ x : EuclideanSpace ℝ (Unit ⊕ η),
        gmrfScoreVec (Fintype.card η) θ (x (Sum.inl ())) (fun j ↦ x (Sum.inr j)) 0 *
          gmrfScoreVec (Fintype.card η) θ (x (Sum.inl ())) (fun j ↦ x (Sum.inr j)) 0
      ∂multivariateGaussian (WithLp.toLp 2 fun _ : Unit ⊕ η ↦ θ 0)
        (patchCovMatrix (θ 1) ρ sigmaM) =
      gmrfFisher11 (Fintype.card η) (vecEntrySum ρ) (matEntrySum sigmaM) θ := by
  set m : EuclideanSpace ℝ (Unit ⊕ η) := WithLp.toLp 2 fun _ ↦ θ 0
  set L : StrongDual ℝ (EuclideanSpace ℝ (Unit ⊕ η)) := gmrfResidualDual (θ 2)
  set c := (1 - θ 2 * (Fintype.card η : ℝ)) / θ 1
  have heq : (fun x : EuclideanSpace ℝ (Unit ⊕ η) ↦
      gmrfScoreVec (Fintype.card η) θ (x (Sum.inl ())) (fun j ↦ x (Sum.inr j)) 0 *
        gmrfScoreVec (Fintype.card η) θ (x (Sum.inl ())) (fun j ↦ x (Sum.inr j)) 0) =
      fun x ↦ c ^ 2 * (L (x - m) * L (x - m)) := by
    ext x
    rw [gmrfScoreVec_zero, scoreMu_eq_dual]
    dsimp only [c, L]
    ring
  rw [heq, integral_const_mul, integral_dual_mul_dual_sub_const,
    covarianceBilinDual_gmrfResidualDual θ ρ sigmaM hS, gmrfFisher11_def]
  dsimp [c]
  field_simp [hvar.ne']
  ring

/-- `(0, 1)` Fisher expectation `E[(∂_μ log p)(∂_{σ²} log p)] = 0`. -/
theorem integral_gmrfScore_01 {η : Type*} [Fintype η] [DecidableEq η]
    (Δ : ℕ) (θ : Fin 3 → ℝ) (ρ : η → ℝ) (sigmaM : Matrix η η ℝ) :
    ∫ x : EuclideanSpace ℝ (Unit ⊕ η),
        gmrfScoreVec Δ θ (x (Sum.inl ())) (fun j ↦ x (Sum.inr j)) 0 *
          gmrfScoreVec Δ θ (x (Sum.inl ())) (fun j ↦ x (Sum.inr j)) 1
      ∂multivariateGaussian (WithLp.toLp 2 fun _ : Unit ⊕ η ↦ θ 0)
        (patchCovMatrix (θ 1) ρ sigmaM) = 0 := by
  set m : EuclideanSpace ℝ (Unit ⊕ η) := WithLp.toLp 2 fun _ ↦ θ 0
  set S := patchCovMatrix (θ 1) ρ sigmaM
  set P := multivariateGaussian m S
  set L : StrongDual ℝ (EuclideanSpace ℝ (Unit ⊕ η)) := gmrfResidualDual (θ 2)
  set c1 : ℝ := -((1 - θ 2 * (Δ : ℝ)) / (2 * (θ 1) ^ 2))
  set c3 : ℝ := (1 - θ 2 * (Δ : ℝ)) / (2 * (θ 1) ^ 3)
  have heq : (fun x : EuclideanSpace ℝ (Unit ⊕ η) ↦
      gmrfScoreVec Δ θ (x (Sum.inl ())) (fun j ↦ x (Sum.inr j)) 0 *
        gmrfScoreVec Δ θ (x (Sum.inl ())) (fun j ↦ x (Sum.inr j)) 1) =
      fun x ↦ c1 * L (x - m) + c3 * (L (x - m) * L (x - m) * L (x - m)) := by
    ext x
    rw [gmrfScoreVec_zero, gmrfScoreVec_one, scoreMu_eq_dual, scoreVar_eq_dual]
    dsimp only [c1, c3, L]
    by_cases hs : θ 1 = 0
    · simp [hs]
    · field_simp [hs]; ring
  have hint1 : Integrable (fun x ↦ c1 * L (x - m)) P :=
    (integrable_gmrfResidual_pow_mul_nbrSum_pow m S (θ 2) 1 0).congr
      (ae_of_all _ fun x ↦ by simp [L]) |>.const_mul c1
  have hint3 : Integrable (fun x ↦ c3 * (L (x - m) * L (x - m) * L (x - m))) P :=
    (integrable_gmrfResidual_pow_mul_nbrSum_pow m S (θ 2) 3 0).congr
      (ae_of_all _ fun x ↦ by simp [L]; ring) |>.const_mul c3
  rw [heq, integral_add hint1 hint3, integral_const_mul, integral_const_mul,
    integral_dual_sub_const_eq_zero, integral_three_dual_sub_const_eq_zero]
  ring

/-- `(0, 2)` Fisher expectation `E[(∂_μ log p)(∂_β log p)] = 0`. -/
theorem integral_gmrfScore_02 {η : Type*} [Fintype η] [DecidableEq η]
    (Δ : ℕ) (θ : Fin 3 → ℝ) (ρ : η → ℝ) (sigmaM : Matrix η η ℝ) :
    ∫ x : EuclideanSpace ℝ (Unit ⊕ η),
        gmrfScoreVec Δ θ (x (Sum.inl ())) (fun j ↦ x (Sum.inr j)) 0 *
          gmrfScoreVec Δ θ (x (Sum.inl ())) (fun j ↦ x (Sum.inr j)) 2
      ∂multivariateGaussian (WithLp.toLp 2 fun _ : Unit ⊕ η ↦ θ 0)
        (patchCovMatrix (θ 1) ρ sigmaM) = 0 := by
  set m : EuclideanSpace ℝ (Unit ⊕ η) := WithLp.toLp 2 fun _ ↦ θ 0
  set L : StrongDual ℝ (EuclideanSpace ℝ (Unit ⊕ η)) := gmrfResidualDual (θ 2)
  set W : StrongDual ℝ (EuclideanSpace ℝ (Unit ⊕ η)) := gmrfNbrSumDual
  set c : ℝ := (1 - θ 2 * (Δ : ℝ)) / (θ 1) ^ 2
  have heq : (fun x : EuclideanSpace ℝ (Unit ⊕ η) ↦
      gmrfScoreVec Δ θ (x (Sum.inl ())) (fun j ↦ x (Sum.inr j)) 0 *
        gmrfScoreVec Δ θ (x (Sum.inl ())) (fun j ↦ x (Sum.inr j)) 2) =
      fun x ↦ c * (L (x - m) * L (x - m) * W (x - m)) := by
    ext x
    rw [gmrfScoreVec_zero, gmrfScoreVec_two, scoreMu_eq_dual, scoreBeta_eq_dual]
    dsimp only [c, L, W]
    by_cases hs : θ 1 = 0
    · simp [hs]
    · field_simp [hs]; ring
  rw [heq, integral_const_mul, integral_three_dual_sub_const_eq_zero, mul_zero]

/-- `(1, 1)` Fisher expectation `E[(∂_{σ²} log p)²] = g₂₂(θ)` (exact `+(3/4) * β⁴` term). -/
theorem integral_gmrfScore_11 {η : Type*} [Fintype η] [DecidableEq η]
    (θ : Fin 3 → ℝ) (ρ : η → ℝ) (sigmaM : Matrix η η ℝ)
    (hvar : 0 < θ 1) (hS : (patchCovMatrix (θ 1) ρ sigmaM).PosSemidef) :
    ∫ x : EuclideanSpace ℝ (Unit ⊕ η),
        gmrfScoreVec (Fintype.card η) θ (x (Sum.inl ())) (fun j ↦ x (Sum.inr j)) 1 *
          gmrfScoreVec (Fintype.card η) θ (x (Sum.inl ())) (fun j ↦ x (Sum.inr j)) 1
      ∂multivariateGaussian (WithLp.toLp 2 fun _ : Unit ⊕ η ↦ θ 0)
        (patchCovMatrix (θ 1) ρ sigmaM) =
      gmrfFisher22 (vecEntrySum ρ) (matEntrySum sigmaM) θ := by
  set m : EuclideanSpace ℝ (Unit ⊕ η) := WithLp.toLp 2 fun _ ↦ θ 0
  set S := patchCovMatrix (θ 1) ρ sigmaM
  set P := multivariateGaussian m S
  set L : StrongDual ℝ (EuclideanSpace ℝ (Unit ⊕ η)) := gmrfResidualDual (θ 2)
  have hint0 : Integrable (fun _ : EuclideanSpace ℝ (Unit ⊕ η) ↦ 1 / (4 * (θ 1) ^ 2)) P :=
    integrable_const _
  have hint2 : Integrable (fun x ↦ -(1 / (2 * (θ 1) ^ 3)) * (L (x - m) * L (x - m))) P :=
    (integrable_gmrfResidual_pow_mul_nbrSum_pow m S (θ 2) 2 0).congr
      (ae_of_all _ fun x ↦ by simp [L, sq]) |>.const_mul _
  have hint02 : Integrable
      (fun x ↦ 1 / (4 * (θ 1) ^ 2) + -(1 / (2 * (θ 1) ^ 3)) * (L (x - m) * L (x - m))) P :=
    hint0.add hint2
  have hint4 : Integrable
      (fun x ↦ (1 / (4 * (θ 1) ^ 4)) * (L (x - m) * L (x - m) * L (x - m) * L (x - m))) P :=
    (integrable_gmrfResidual_pow_mul_nbrSum_pow m S (θ 2) 4 0).congr
      (ae_of_all _ fun x ↦ by dsimp only [L]; ring) |>.const_mul _
  have heq : (fun x : EuclideanSpace ℝ (Unit ⊕ η) ↦
      gmrfScoreVec (Fintype.card η) θ (x (Sum.inl ())) (fun j ↦ x (Sum.inr j)) 1 *
        gmrfScoreVec (Fintype.card η) θ (x (Sum.inl ())) (fun j ↦ x (Sum.inr j)) 1) =
      fun x ↦ (1 / (4 * (θ 1) ^ 2) + -(1 / (2 * (θ 1) ^ 3)) * (L (x - m) * L (x - m))) +
        (1 / (4 * (θ 1) ^ 4)) * (L (x - m) * L (x - m) * L (x - m) * L (x - m)) := by
    ext x
    rw [gmrfScoreVec_one, scoreVar_eq_dual]
    dsimp only [L]
    field_simp [hvar.ne']; ring
  rw [heq, integral_add hint02 hint4, integral_add hint0 hint2,
    integral_const, probReal_univ, one_smul, integral_const_mul, integral_const_mul,
    integral_dual_mul_dual_sub_const, integral_four_dual_sub_const,
    covarianceBilinDual_gmrfResidualDual θ ρ sigmaM hS, gmrfFisher22_def]
  field_simp [hvar.ne']
  ring

/-- `(1, 2)` Fisher expectation `E[(∂_{σ²} log p)(∂_β log p)] = g₂₃(θ)`. -/
theorem integral_gmrfScore_12 {η : Type*} [Fintype η] [DecidableEq η]
    (θ : Fin 3 → ℝ) (ρ : η → ℝ) (sigmaM : Matrix η η ℝ)
    (hvar : 0 < θ 1) (hS : (patchCovMatrix (θ 1) ρ sigmaM).PosSemidef) :
    ∫ x : EuclideanSpace ℝ (Unit ⊕ η),
        gmrfScoreVec (Fintype.card η) θ (x (Sum.inl ())) (fun j ↦ x (Sum.inr j)) 1 *
          gmrfScoreVec (Fintype.card η) θ (x (Sum.inl ())) (fun j ↦ x (Sum.inr j)) 2
      ∂multivariateGaussian (WithLp.toLp 2 fun _ : Unit ⊕ η ↦ θ 0)
        (patchCovMatrix (θ 1) ρ sigmaM) =
      gmrfFisher23 (vecEntrySum ρ) (matEntrySum sigmaM) θ := by
  set m : EuclideanSpace ℝ (Unit ⊕ η) := WithLp.toLp 2 fun _ ↦ θ 0
  set S := patchCovMatrix (θ 1) ρ sigmaM
  set P := multivariateGaussian m S
  set L : StrongDual ℝ (EuclideanSpace ℝ (Unit ⊕ η)) := gmrfResidualDual (θ 2)
  set W : StrongDual ℝ (EuclideanSpace ℝ (Unit ⊕ η)) := gmrfNbrSumDual
  have hint2 : Integrable (fun x ↦ -(1 / (2 * (θ 1) ^ 2)) * (L (x - m) * W (x - m))) P :=
    (integrable_gmrfResidual_pow_mul_nbrSum_pow m S (θ 2) 1 1).congr
      (ae_of_all _ fun x ↦ by dsimp only [L, W]; ring) |>.const_mul _
  have hint4 : Integrable
      (fun x ↦ (1 / (2 * (θ 1) ^ 3)) * (L (x - m) * L (x - m) * L (x - m) * W (x - m))) P :=
    (integrable_gmrfResidual_pow_mul_nbrSum_pow m S (θ 2) 3 1).congr
      (ae_of_all _ fun x ↦ by dsimp only [L, W]; ring) |>.const_mul _
  have heq : (fun x : EuclideanSpace ℝ (Unit ⊕ η) ↦
      gmrfScoreVec (Fintype.card η) θ (x (Sum.inl ())) (fun j ↦ x (Sum.inr j)) 1 *
        gmrfScoreVec (Fintype.card η) θ (x (Sum.inl ())) (fun j ↦ x (Sum.inr j)) 2) =
      fun x ↦ -(1 / (2 * (θ 1) ^ 2)) * (L (x - m) * W (x - m)) +
        (1 / (2 * (θ 1) ^ 3)) * (L (x - m) * L (x - m) * L (x - m) * W (x - m)) := by
    ext x
    rw [gmrfScoreVec_one, gmrfScoreVec_two, scoreVar_eq_dual, scoreBeta_eq_dual]
    dsimp only [L, W]
    field_simp [hvar.ne']; ring
  rw [heq, integral_add hint2 hint4, integral_const_mul, integral_const_mul,
    integral_dual_mul_dual_sub_const, integral_four_dual_sub_const,
    covarianceBilinDual_gmrfResidualDual θ ρ sigmaM hS,
    covarianceBilinDual_gmrfResidualDual_gmrfNbrSumDual θ ρ sigmaM hS, gmrfFisher23_def]
  field_simp [hvar.ne']
  ring

/-- `(2, 2)` Fisher expectation `E[(∂_β log p)²] = g₃₃(θ)`. -/
theorem integral_gmrfScore_22 {η : Type*} [Fintype η] [DecidableEq η]
    (θ : Fin 3 → ℝ) (ρ : η → ℝ) (sigmaM : Matrix η η ℝ)
    (hvar : 0 < θ 1) (hS : (patchCovMatrix (θ 1) ρ sigmaM).PosSemidef) :
    ∫ x : EuclideanSpace ℝ (Unit ⊕ η),
        gmrfScoreVec (Fintype.card η) θ (x (Sum.inl ())) (fun j ↦ x (Sum.inr j)) 2 *
          gmrfScoreVec (Fintype.card η) θ (x (Sum.inl ())) (fun j ↦ x (Sum.inr j)) 2
      ∂multivariateGaussian (WithLp.toLp 2 fun _ : Unit ⊕ η ↦ θ 0)
        (patchCovMatrix (θ 1) ρ sigmaM) =
      gmrfFisher33 (vecEntrySum ρ) (matEntrySum sigmaM) θ := by
  set m : EuclideanSpace ℝ (Unit ⊕ η) := WithLp.toLp 2 fun _ ↦ θ 0
  set L : StrongDual ℝ (EuclideanSpace ℝ (Unit ⊕ η)) := gmrfResidualDual (θ 2)
  set W : StrongDual ℝ (EuclideanSpace ℝ (Unit ⊕ η)) := gmrfNbrSumDual
  have heq : (fun x : EuclideanSpace ℝ (Unit ⊕ η) ↦
      gmrfScoreVec (Fintype.card η) θ (x (Sum.inl ())) (fun j ↦ x (Sum.inr j)) 2 *
        gmrfScoreVec (Fintype.card η) θ (x (Sum.inl ())) (fun j ↦ x (Sum.inr j)) 2) =
      fun x ↦ (1 / (θ 1) ^ 2) * (L (x - m) * L (x - m) * W (x - m) * W (x - m)) := by
    ext x
    rw [gmrfScoreVec_two, scoreBeta_eq_dual]
    dsimp only [L, W]
    field_simp [hvar.ne']; ring
  rw [heq, integral_const_mul, integral_four_dual_sub_const,
    covarianceBilinDual_gmrfResidualDual θ ρ sigmaM hS,
    covarianceBilinDual_gmrfResidualDual_gmrfNbrSumDual θ ρ sigmaM hS,
    covarianceBilinDual_gmrfNbrSumDual θ ρ sigmaM hS, gmrfFisher33_def]
  field_simp [hvar.ne']
  ring

/-- Complete `3 × 3` Fisher information matrix integral identity: for all `a, b : Fin 3`,
`∫ (∂_a log p)(∂_b log p) ∂N(μ 1, Σ_p) = gmrfFisherMatrix (card η) ‖ρ‖₊ ‖Σ_p⁻‖₊ θ a b`. -/
theorem fisherIntegralMatrix_eq_gmrfFisherMatrix {η : Type*} [Fintype η] [DecidableEq η]
    (θ : Fin 3 → ℝ) (ρ : η → ℝ) (sigmaM : Matrix η η ℝ)
    (hvar : 0 < θ 1) (hS : (patchCovMatrix (θ 1) ρ sigmaM).PosSemidef) (a b : Fin 3) :
    ∫ x : EuclideanSpace ℝ (Unit ⊕ η),
        gmrfScoreVec (Fintype.card η) θ (x (Sum.inl ())) (fun j ↦ x (Sum.inr j)) a *
          gmrfScoreVec (Fintype.card η) θ (x (Sum.inl ())) (fun j ↦ x (Sum.inr j)) b
      ∂multivariateGaussian (WithLp.toLp 2 fun _ : Unit ⊕ η ↦ θ 0)
        (patchCovMatrix (θ 1) ρ sigmaM) =
      gmrfFisherMatrix (Fintype.card η) (vecEntrySum ρ) (matEntrySum sigmaM) θ a b := by
  rcases fin3_cases a with rfl | rfl | rfl <;> rcases fin3_cases b with rfl | rfl | rfl <;>
    simp only [gmrfFisherMatrix_00, gmrfFisherMatrix_01, gmrfFisherMatrix_02,
      gmrfFisherMatrix_10, gmrfFisherMatrix_11, gmrfFisherMatrix_12,
      gmrfFisherMatrix_20, gmrfFisherMatrix_21, gmrfFisherMatrix_22]
  · exact integral_gmrfScore_00 θ ρ sigmaM hvar hS
  · exact integral_gmrfScore_01 (Fintype.card η) θ ρ sigmaM
  · exact integral_gmrfScore_02 (Fintype.card η) θ ρ sigmaM
  · simp_rw [mul_comm (gmrfScoreVec _ _ _ _ 1)]
    exact integral_gmrfScore_01 (Fintype.card η) θ ρ sigmaM
  · exact integral_gmrfScore_11 θ ρ sigmaM hvar hS
  · exact integral_gmrfScore_12 θ ρ sigmaM hvar hS
  · simp_rw [mul_comm (gmrfScoreVec _ _ _ _ 2)]
    exact integral_gmrfScore_02 (Fintype.card η) θ ρ sigmaM
  · simp_rw [mul_comm (gmrfScoreVec _ _ _ _ 2)]
    exact integral_gmrfScore_12 θ ρ sigmaM hvar hS
  · exact integral_gmrfScore_22 θ ρ sigmaM hvar hS

/-! ### 2a. Explicit coordinate-sum and Kronecker expansions -/

private lemma sum_triple_symm_eq {η : Type*} [Fintype η]
    (ρ : η → ℝ) (sigmaM : Matrix η η ℝ) :
    (∑ j : η, ∑ k : η, ∑ l : η,
        (ρ j * sigmaM k l + ρ k * sigmaM j l + ρ l * sigmaM j k)) =
      3 * vecEntrySum ρ * matEntrySum sigmaM := by
  have h1 : (∑ j : η, ∑ k : η, ∑ l : η, ρ j * sigmaM k l) =
      vecEntrySum ρ * matEntrySum sigmaM := by
    rw [vecEntrySum_def, matEntrySum_def, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp_rw [← Finset.mul_sum]
  have h2 : (∑ j : η, ∑ k : η, ∑ l : η, ρ k * sigmaM j l) =
      vecEntrySum ρ * matEntrySum sigmaM := by
    calc (∑ j : η, ∑ k : η, ∑ l : η, ρ k * sigmaM j l)
        = ∑ j : η, ∑ l : η, ∑ k : η, ρ k * sigmaM j l :=
          Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
      _ = ∑ j : η, ∑ l : η, vecEntrySum ρ * sigmaM j l := by
          refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
          rw [vecEntrySum_def, Finset.sum_mul]
      _ = vecEntrySum ρ * matEntrySum sigmaM := by
          rw [matEntrySum_def, Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [← Finset.mul_sum]
  have h3 : (∑ j : η, ∑ k : η, ∑ l : η, ρ l * sigmaM j k) =
      vecEntrySum ρ * matEntrySum sigmaM := by
    calc (∑ j : η, ∑ k : η, ∑ l : η, ρ l * sigmaM j k)
        = ∑ j : η, ∑ k : η, vecEntrySum ρ * sigmaM j k := by
          refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
          rw [vecEntrySum_def, Finset.sum_mul]
      _ = vecEntrySum ρ * matEntrySum sigmaM := by
          rw [matEntrySum_def, Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [← Finset.mul_sum]
  simp only [Finset.sum_add_distrib, h1, h2, h3]
  ring

private lemma sum_quad_symm_eq {η : Type*} [Fintype η] (sigmaM : Matrix η η ℝ) :
    (∑ j : η, ∑ k : η, ∑ l : η, ∑ m : η,
        (sigmaM j k * sigmaM l m + sigmaM j l * sigmaM k m + sigmaM j m * sigmaM k l)) =
      3 * (matEntrySum sigmaM) ^ 2 := by
  have h1 : (∑ j : η, ∑ k : η, ∑ l : η, ∑ m : η, sigmaM j k * sigmaM l m) =
      (matEntrySum sigmaM) ^ 2 := by
    rw [matEntrySum_def, sq, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp_rw [← Finset.mul_sum]
  have h2 : (∑ j : η, ∑ k : η, ∑ l : η, ∑ m : η, sigmaM j l * sigmaM k m) =
      (matEntrySum sigmaM) ^ 2 := by
    calc (∑ j : η, ∑ k : η, ∑ l : η, ∑ m : η, sigmaM j l * sigmaM k m)
        = ∑ j : η, ∑ l : η, ∑ k : η, ∑ m : η, sigmaM j l * sigmaM k m :=
          Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
      _ = (matEntrySum sigmaM) ^ 2 := by
          rw [matEntrySum_def, sq, Finset.sum_mul]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun l _ ↦ ?_
          simp_rw [← Finset.mul_sum]
  have h3 : (∑ j : η, ∑ k : η, ∑ l : η, ∑ m : η, sigmaM j m * sigmaM k l) =
      (matEntrySum sigmaM) ^ 2 := by
    calc (∑ j : η, ∑ k : η, ∑ l : η, ∑ m : η, sigmaM j m * sigmaM k l)
        = ∑ j : η, ∑ k : η, ∑ m : η, ∑ l : η, sigmaM j m * sigmaM k l :=
          Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
      _ = ∑ j : η, ∑ m : η, ∑ k : η, ∑ l : η, sigmaM j m * sigmaM k l :=
          Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
      _ = (matEntrySum sigmaM) ^ 2 := by
          rw [matEntrySum_def, sq, Finset.sum_mul]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun m _ ↦ ?_
          simp_rw [← Finset.mul_sum]
  simp only [Finset.sum_add_distrib, h1, h2, h3]
  ring

private lemma sum_pair_rho_eq {η : Type*} [Fintype η] (ρ : η → ℝ) :
    (∑ j : η, ∑ k : η, ρ j * ρ k) = (vecEntrySum ρ) ^ 2 := by
  rw [vecEntrySum_def, sq, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [← Finset.mul_sum]

/-- Kronecker tensorial expansion for `g₂₂` (with exact `3/4` coefficient on `β⁴`). -/
theorem gmrfFisher22_kronecker {η : Type*} [Fintype η] (ρ : η → ℝ)
    (sigmaM : Matrix η η ℝ) (θ : Fin 3 → ℝ) :
    gmrfFisher22 (vecEntrySum ρ) (matEntrySum sigmaM) θ =
      1 / (2 * (θ 1) ^ 2) - (2 * θ 2 * vecEntrySum ρ - (θ 2) ^ 2 * matEntrySum sigmaM) /
          (θ 1) ^ 3 +
        (3 * (θ 2) ^ 2 *
              matEntrySum (Matrix.replicateRow Unit ρ ⊗ₖ Matrix.replicateRow Unit ρ) -
            3 * (θ 2) ^ 3 * matEntrySum (Matrix.replicateRow Unit ρ ⊗ₖ sigmaM) +
          (3 / 4 : ℝ) * (θ 2) ^ 4 * matEntrySum (sigmaM ⊗ₖ sigmaM)) /
          (θ 1) ^ 4 := by
  rw [gmrfFisher22_def, matEntrySum_replicateRow_kronecker_replicateRow,
    matEntrySum_replicateRow_kronecker, matEntrySum_kronecker]
  ring

/-- Kronecker tensorial expansion for `g₂₃`. -/
theorem gmrfFisher23_kronecker {η : Type*} [Fintype η] (ρ : η → ℝ)
    (sigmaM : Matrix η η ℝ) (θ : Fin 3 → ℝ) :
    gmrfFisher23 (vecEntrySum ρ) (matEntrySum sigmaM) θ =
      (vecEntrySum ρ - θ 2 * matEntrySum sigmaM) / (θ 1) ^ 2 -
        (6 * θ 2 *
              matEntrySum (Matrix.replicateRow Unit ρ ⊗ₖ Matrix.replicateRow Unit ρ) -
            9 * (θ 2) ^ 2 * matEntrySum (Matrix.replicateRow Unit ρ ⊗ₖ sigmaM) +
          3 * (θ 2) ^ 3 * matEntrySum (sigmaM ⊗ₖ sigmaM)) /
          (2 * (θ 1) ^ 3) := by
  rw [gmrfFisher23_def, matEntrySum_replicateRow_kronecker_replicateRow,
    matEntrySum_replicateRow_kronecker, matEntrySum_kronecker]
  ring

/-- Kronecker tensorial expansion for `g₃₃`. -/
theorem gmrfFisher33_kronecker {η : Type*} [Fintype η] (ρ : η → ℝ)
    (sigmaM : Matrix η η ℝ) (θ : Fin 3 → ℝ) :
    gmrfFisher33 (vecEntrySum ρ) (matEntrySum sigmaM) θ =
      matEntrySum sigmaM / θ 1 +
        (2 * matEntrySum (Matrix.replicateRow Unit ρ ⊗ₖ Matrix.replicateRow Unit ρ) -
            6 * θ 2 * matEntrySum (Matrix.replicateRow Unit ρ ⊗ₖ sigmaM) +
          3 * (θ 2) ^ 2 * matEntrySum (sigmaM ⊗ₖ sigmaM)) /
          (θ 1) ^ 2 := by
  rw [gmrfFisher33_def, matEntrySum_replicateRow_kronecker_replicateRow,
    matEntrySum_replicateRow_kronecker, matEntrySum_kronecker]
  ring

/-- Explicit coordinate-sum expansion of `g₂₂` (with exact `(1/4)` factor on the `β⁴` quadruple
sum). -/
theorem gmrfFisher22_eq_sum {η : Type*} [Fintype η] (ρ : η → ℝ)
    (sigmaM : Matrix η η ℝ) (θ : Fin 3 → ℝ) :
    gmrfFisher22 (vecEntrySum ρ) (matEntrySum sigmaM) θ =
      1 / (2 * (θ 1) ^ 2) -
        (2 * θ 2 * ∑ j : η, ρ j - (θ 2) ^ 2 * ∑ j : η, ∑ k : η, sigmaM j k) / (θ 1) ^ 3 +
        (3 * (θ 2) ^ 2 * ∑ j : η, ∑ k : η, ρ j * ρ k -
            (θ 2) ^ 3 * ∑ j : η, ∑ k : η, ∑ l : η,
              (ρ j * sigmaM k l + ρ k * sigmaM j l + ρ l * sigmaM j k) +
          (1 / 4 : ℝ) * (θ 2) ^ 4 * ∑ j : η, ∑ k : η, ∑ l : η, ∑ m : η,
            (sigmaM j k * sigmaM l m + sigmaM j l * sigmaM k m +
              sigmaM j m * sigmaM k l)) /
          (θ 1) ^ 4 := by
  rw [gmrfFisher22_def, sum_pair_rho_eq, sum_triple_symm_eq, sum_quad_symm_eq,
    vecEntrySum_def, matEntrySum_def]
  ring

/-- Explicit coordinate-sum expansion of `g₂₃`. -/
theorem gmrfFisher23_eq_sum {η : Type*} [Fintype η] (ρ : η → ℝ)
    (sigmaM : Matrix η η ℝ) (θ : Fin 3 → ℝ) :
    gmrfFisher23 (vecEntrySum ρ) (matEntrySum sigmaM) θ =
      ((∑ j : η, ρ j) - θ 2 * ∑ j : η, ∑ k : η, sigmaM j k) / (θ 1) ^ 2 -
        (6 * θ 2 * ∑ j : η, ∑ k : η, ρ j * ρ k -
            3 * (θ 2) ^ 2 * ∑ j : η, ∑ k : η, ∑ l : η,
              (ρ j * sigmaM k l + ρ k * sigmaM j l + ρ l * sigmaM j k) +
          (θ 2) ^ 3 * ∑ j : η, ∑ k : η, ∑ l : η, ∑ m : η,
            (sigmaM j k * sigmaM l m + sigmaM j l * sigmaM k m +
              sigmaM j m * sigmaM k l)) /
          (2 * (θ 1) ^ 3) := by
  rw [gmrfFisher23_def, sum_pair_rho_eq, sum_triple_symm_eq, sum_quad_symm_eq,
    vecEntrySum_def, matEntrySum_def]
  ring

/-- Explicit coordinate-sum expansion of `g₃₃`. -/
theorem gmrfFisher33_eq_sum {η : Type*} [Fintype η] (ρ : η → ℝ)
    (sigmaM : Matrix η η ℝ) (θ : Fin 3 → ℝ) :
    gmrfFisher33 (vecEntrySum ρ) (matEntrySum sigmaM) θ =
      (∑ j : η, ∑ k : η, sigmaM j k) / θ 1 +
        (2 * ∑ j : η, ∑ k : η, ρ j * ρ k -
            2 * θ 2 * ∑ j : η, ∑ k : η, ∑ l : η,
              (ρ j * sigmaM k l + ρ k * sigmaM j l + ρ l * sigmaM j k) +
          (θ 2) ^ 2 * ∑ j : η, ∑ k : η, ∑ l : η, ∑ m : η,
            (sigmaM j k * sigmaM l m + sigmaM j l * sigmaM k m +
              sigmaM j m * sigmaM k l)) /
          (θ 1) ^ 2 := by
  rw [gmrfFisher33_def, sum_pair_rho_eq, sum_triple_symm_eq, sum_quad_symm_eq,
    vecEntrySum_def, matEntrySum_def]
  ring

end GaussianMomentsAndFisher

end Papers.arxiv_2111_03905

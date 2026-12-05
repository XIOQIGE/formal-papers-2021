module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Cira E. G. Otiniano, Roberto Vila, Pedro C.
   Brom, Marcelo Bourguignon, "On the bimodal Gumbel model with application to environmental
   data", arXiv:2106.10398 (v1), https://arxiv.org/abs/2106.10398. Original paper copyright (c)
   2021 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Papers.arxiv_2106_10398.Basic

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.NumberTheory.Harmonic.EulerMascheroni

/-!
# Log-Likelihood, Score Vector, and Hessian Calculus of the BG Distribution

This module formalizes the first half of Section 5 (`Maximum likelihood estimation`,
lines 1363–1547) of `arXiv:2106.10398v1` ("On the bimodal Gumbel model with application to
environmental data" by Cira E. G. Otiniano, Roberto Vila, Pedro C. Brom, and Marcelo
Bourguignon), covering the log-likelihood function, first- and second-order partial derivatives
of `partitionZ` and the log-likelihood, the `D_{u,v}` Fisher tensor, the auxiliary functions
`F₁`–`F₄`, the log-likelihood Hessian `bgHessian`, and explicit counterexamples documenting the
Section 5 derivative and `D_{u,v}` misprints.

## Main declarations

* `Papers.arxiv_2106_10398.bgLogLik`, `Papers.arxiv_2106_10398.bgLogLik₁`,
  `Papers.arxiv_2106_10398.bgLogLik_eq_log_bgPDFReal`: log-likelihood function `\eqref{fv2}`.
* `Papers.arxiv_2106_10398.dZdMu`, `dZdSigma`, `dZdDelta`, `hasDerivAt_partitionZ_mu`,
  `hasDerivAt_partitionZ_sigma`, `hasDerivAt_partitionZ_delta`: first-order partial derivatives of
  `partitionZ`.
* `Papers.arxiv_2106_10398.scoreMu`, `scoreSigma`, `scoreDelta`, `bgScoreVec`,
  `hasDerivAt_bgLogLik_mu`, `hasDerivAt_bgLogLik_sigma`, `hasDerivAt_bgLogLik_delta`: score
  components and log-likelihood derivatives.
* `Papers.arxiv_2106_10398.d2ZdMu2`–`d2ZdSigmaDelta`, `fisherD`, `fisherD_symm`:
  second-order partial derivatives of `partitionZ` and the `D_{u,v}` tensor `\eqref{D-def}`.
* `Papers.arxiv_2106_10398.bgF1`–`bgF4`, `bgHessian`, `bgHessian_isSymm`,
  `hasDerivAt_scoreMu_mu`–`hasDerivAt_scoreDelta_delta`: auxiliary functions and all nine
  second-order log-likelihood derivatives.

## Source correspondence

* Section 5 (`\eqref{fv2}`, lines 1371–1382): `bgLogLik`, `bgLogLik₁`,
  `bgLogLik_eq_log_bgPDFReal`, `bgLogLik₁_eq_log_bgPDFReal`, `bgLogLik_delta_zero`.
* Section 5 (lines 1384–1404): `dZdMu`, `dZdSigma`, `dZdDelta`, `hasDerivAt_partitionZ_mu`,
  `hasDerivAt_partitionZ_sigma`, `hasDerivAt_partitionZ_delta`, `dZdSigmaPrinted`,
  `dZdDeltaPrinted`.
* Section 5 (lines 1406–1431): `scoreMu`, `scoreSigma`, `scoreDelta`, `hasDerivAt_bgLogLik_mu`,
  `hasDerivAt_bgLogLik_sigma`, `hasDerivAt_bgLogLik_delta`, `scoreSigmaPrinted`.
* Section 5 (lines 1441–1474): `d2ZdMu2`–`d2ZdSigmaDelta`, `d2ZdSigma2Printed`,
  `d2ZdDelta2Printed`, `d2ZdMuDeltaPrinted`, `d2ZdSigmaDeltaPrinted`.
* Section 5 (`\eqref{D-def}`, lines 1476–1547): `fisherD`, `fisherD_symm`, `bgHessian`,
  `d2BgLogLikMu2`–`d2BgLogLikSigmaDelta`, `d2BgLogLikSigma2Printed`, `fisherDPrinted`.

## Formalization Notes

* Line 1394 (`\partial Z_\delta / \partial \sigma`): printed `\sigma \delta \pi^2 / 3` instead of
  `\sigma \delta^2 \pi^2 / 3` (`dZdSigmaPrinted_ne_deriv`).
* Line 1401 (`\partial Z_\delta / \partial \delta`): printed `\sigma \delta \pi^2 / 3` instead of
  `\sigma^2 \delta \pi^2 / 3` (`dZdDeltaPrinted_ne_deriv`).
* Line 1417 (`\partial \ell / \partial \sigma`): printed `- (1 / \sigma^2) \sum ...` instead of
  `+ (1 / \sigma^2) \sum ...` (`scoreSigmaPrinted_ne_deriv`).
* Line 1449 (`\partial^2 Z_\delta / \partial \sigma^2`): printed `\delta \pi^2 / 3` instead of
  `\delta^2 \pi^2 / 3` (`d2ZdSigma2Printed_ne_deriv`).
* Line 1453 (`\partial^2 Z_\delta / \partial \delta^2`): printed `\sigma \pi^2 / 3` instead of
  `\sigma^2 \pi^2 / 3` (`d2ZdDelta2Printed_ne_deriv`).
* Line 1466 (`\partial^2 Z_\delta / \partial \mu \partial \delta`): printed
  `4\delta(\mu + \sigma\gamma)` omitting `- 2` (`d2ZdMuDeltaPrinted_ne_deriv`).
* Line 1472 (`\partial^2 Z_\delta / \partial \sigma \partial \delta`): printed `\sigma \pi^2 / 3 +
  4\delta\gamma(\mu + \sigma\gamma)` instead of `2\sigma\delta\pi^2 / 3 +
  4\delta\gamma(\mu + \sigma\gamma) - 2\gamma` (`d2ZdSigmaDeltaPrinted_ne_deriv`).
* Line 1492 (`\partial^2 \ell / \partial \sigma^2`): printed `+ (1 / \sigma^3) \sum F_3(x_i)`
  instead of `- (1 / \sigma^3) \sum F_3(x_i)` (`d2BgLogLikSigma2Printed_ne_deriv`).
* Line 1543 (`D_{u,v}(\Theta; n)`): plugging printed `Z_\delta` partials into `\eqref{D-def}`
  corrupts all five entries except `D_{\mu,\mu}` (`fisherDPrinted_01_ne`–`fisherDPrinted_22_ne`).
-/

public section

noncomputable section

open Filter Real
open scoped Matrix Topology

namespace Papers.arxiv_2106_10398

/-! ### Log-likelihood function -/

/-- Log-likelihood function of the bimodal Gumbel sample `(x₁, ..., xₙ)` at `(μ, σ, δ)`. -/
@[expose] def bgLogLik (n : ℕ) (x : Fin n → ℝ) (μ σ δ : ℝ) : ℝ :=
  -(n : ℝ) * Real.log (partitionZ μ σ δ) - (n : ℝ) * Real.log σ +
    ∑ i : Fin n,
      (Real.log ((1 - δ * x i) ^ 2 + 1) - (x i - μ) / σ - Real.exp (-((x i - μ) / σ)))

/-- Unfolding lemma for `bgLogLik`. -/
theorem bgLogLik_def (n : ℕ) (x : Fin n → ℝ) (μ σ δ : ℝ) :
    bgLogLik n x μ σ δ =
      -(n : ℝ) * Real.log (partitionZ μ σ δ) - (n : ℝ) * Real.log σ +
        ∑ i : Fin n,
          (Real.log ((1 - δ * x i) ^ 2 + 1) - (x i - μ) / σ - Real.exp (-((x i - μ) / σ))) := rfl

/-- Single-observation log-likelihood function at `x` for parameters `(μ, σ, δ)`. -/
@[expose] def bgLogLik₁ (x μ σ δ : ℝ) : ℝ :=
  bgLogLik 1 (fun _ ↦ x) μ σ δ

/-- Unfolding lemma for `bgLogLik₁`. -/
theorem bgLogLik₁_def (x μ σ δ : ℝ) : bgLogLik₁ x μ σ δ = bgLogLik 1 (fun _ ↦ x) μ σ δ := rfl

/-- Expanded formula for the single-observation log-likelihood `bgLogLik₁`. -/
theorem bgLogLik₁_eq (x μ σ δ : ℝ) :
    bgLogLik₁ x μ σ δ =
      -Real.log (partitionZ μ σ δ) - Real.log σ +
        Real.log ((1 - δ * x) ^ 2 + 1) - (x - μ) / σ - Real.exp (-((x - μ) / σ)) := by
  rw [bgLogLik₁_def, bgLogLik_def]
  simp only [Nat.cast_one, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton]
  ring

/-- Additive decomposition of `bgLogLik` into single-observation terms `bgLogLik₁`. -/
theorem bgLogLik_eq_sum_bgLogLik₁ (n : ℕ) (x : Fin n → ℝ) (μ σ δ : ℝ) :
    bgLogLik n x μ σ δ = ∑ i : Fin n, bgLogLik₁ (x i) μ σ δ := by
  rw [bgLogLik_def]
  simp_rw [bgLogLik₁_eq, Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const,
    Finset.card_fin, nsmul_eq_mul]
  ring

/-- When `0 < σ`, `bgLogLik n x μ σ δ` equals the sum of `Real.log (bgPDFReal μ σ δ (x i))`. -/
theorem bgLogLik_eq_log_bgPDFReal {σ : ℝ} (hσ : 0 < σ) (n : ℕ) (x : Fin n → ℝ) (μ δ : ℝ) :
    bgLogLik n x μ σ δ = ∑ i : Fin n, Real.log (bgPDFReal μ σ δ (x i)) := by
  have hZ : 0 < partitionZ μ σ δ := partitionZ_pos μ σ δ
  have hterm (i : Fin n) :
      Real.log (bgPDFReal μ σ δ (x i)) =
        -Real.log (partitionZ μ σ δ) - Real.log σ +
          Real.log ((1 - δ * x i) ^ 2 + 1) - (x i - μ) / σ - Real.exp (-((x i - μ) / σ)) := by
    have hq : 0 < (1 - δ * x i) ^ 2 + 1 := by positivity
    have he1 : 0 < Real.exp (-((x i - μ) / σ)) := Real.exp_pos _
    have he2 : 0 < Real.exp (-Real.exp (-((x i - μ) / σ))) := Real.exp_pos _
    rw [bgPDFReal_of_pos hσ, TauCeti.Probability.gumbelPDFReal_of_pos hσ,
      Real.log_div (by positivity) hZ.ne', Real.log_mul hq.ne' (by positivity),
      Real.log_div (mul_pos he1 he2).ne' hσ.ne', Real.log_mul he1.ne' he2.ne',
      Real.log_exp, Real.log_exp]
    ring
  simp_rw [hterm, ← bgLogLik₁_eq, bgLogLik_eq_sum_bgLogLik₁]

/-- For `0 < σ`, `bgLogLik₁ x μ σ δ` equals `Real.log (bgPDFReal μ σ δ x)`. -/
theorem bgLogLik₁_eq_log_bgPDFReal {σ : ℝ} (hσ : 0 < σ) (x μ δ : ℝ) :
    bgLogLik₁ x μ σ δ = Real.log (bgPDFReal μ σ δ x) := by
  rw [bgLogLik₁_def, bgLogLik_eq_log_bgPDFReal hσ]
  simp

/-- At `δ = 0`, `bgLogLik` reduces to the standard Gumbel log-likelihood. -/
theorem bgLogLik_delta_zero {σ : ℝ} (hσ : 0 < σ) (n : ℕ) (x : Fin n → ℝ) (μ : ℝ) :
    bgLogLik n x μ σ 0 =
      ∑ i : Fin n, Real.log (TauCeti.Probability.gumbelPDFReal μ σ (x i)) := by
  rw [bgLogLik_eq_log_bgPDFReal hσ]
  simp [bgPDFReal_delta_zero]

/-! ### First-order partial derivatives of `partitionZ` and source discrepancies -/

/-- Exact partial derivative `∂Z_δ / ∂μ = 2δ(δ(μ + σγ) - 1)`. -/
@[expose] def dZdMu (μ σ δ : ℝ) : ℝ :=
  2 * δ * (δ * (μ + σ * Real.eulerMascheroniConstant) - 1)

/-- Unfolding lemma for `dZdMu`. -/
theorem dZdMu_def (μ σ δ : ℝ) :
    dZdMu μ σ δ = 2 * δ * (δ * (μ + σ * Real.eulerMascheroniConstant) - 1) := rfl

/-- Exact partial derivative `∂Z_δ / ∂σ = σδ²π²/3 + 2δγ(δ(μ + σγ) - 1)`. -/
@[expose] def dZdSigma (μ σ δ : ℝ) : ℝ :=
  σ * δ ^ 2 * Real.pi ^ 2 / 3 +
    2 * δ * Real.eulerMascheroniConstant * (δ * (μ + σ * Real.eulerMascheroniConstant) - 1)

/-- Unfolding lemma for `dZdSigma`. -/
theorem dZdSigma_def (μ σ δ : ℝ) :
    dZdSigma μ σ δ =
      σ * δ ^ 2 * Real.pi ^ 2 / 3 +
        2 * δ * Real.eulerMascheroniConstant * (δ * (μ + σ * Real.eulerMascheroniConstant) - 1) :=
  rfl

/-- Exact partial derivative `∂Z_δ / ∂δ = σ²δπ²/3 + 2(δ(μ + σγ) - 1)(μ + σγ)`. -/
@[expose] def dZdDelta (μ σ δ : ℝ) : ℝ :=
  σ ^ 2 * δ * Real.pi ^ 2 / 3 +
    2 * (δ * (μ + σ * Real.eulerMascheroniConstant) - 1) * (μ + σ * Real.eulerMascheroniConstant)

/-- Unfolding lemma for `dZdDelta`. -/
theorem dZdDelta_def (μ σ δ : ℝ) :
    dZdDelta μ σ δ =
      σ ^ 2 * δ * Real.pi ^ 2 / 3 +
        2 * (δ * (μ + σ * Real.eulerMascheroniConstant) - 1) *
          (μ + σ * Real.eulerMascheroniConstant) :=
  rfl

@[simp, grind =] theorem dZdMu_delta_zero (μ σ : ℝ) : dZdMu μ σ 0 = 0 := by simp [dZdMu_def]
@[simp, grind =] theorem dZdSigma_delta_zero (μ σ : ℝ) : dZdSigma μ σ 0 = 0 := by
  simp [dZdSigma_def]
@[simp, grind =] theorem dZdDelta_delta_zero (μ σ : ℝ) :
    dZdDelta μ σ 0 = -2 * (μ + σ * Real.eulerMascheroniConstant) := by
  rw [dZdDelta_def]; ring

/-- Exact partial derivative `HasDerivAt` of `partitionZ` with respect to `μ`. -/
theorem hasDerivAt_partitionZ_mu (μ σ δ : ℝ) :
    HasDerivAt (fun m ↦ partitionZ m σ δ) (dZdMu μ σ δ) μ := by
  have hlin : HasDerivAt (fun m ↦ δ * m + δ * σ * Real.eulerMascheroniConstant - 1) δ μ := by
    simpa using (((hasDerivAt_id' μ).const_mul δ).add_const
      (δ * σ * Real.eulerMascheroniConstant)).sub_const 1
  refine (((hasDerivAt_const μ (1 + δ ^ 2 * σ ^ 2 * (Real.pi ^ 2 / 6))).fun_add
    (hlin.fun_pow 2)).congr_of_eventuallyEq
    (Eventually.of_forall fun m ↦ (partitionZ_def m σ δ).symm)).congr_deriv ?_
  rw [dZdMu_def]; ring

/-- Exact partial derivative `HasDerivAt` of `partitionZ` with respect to `σ`. -/
theorem hasDerivAt_partitionZ_sigma (μ σ δ : ℝ) :
    HasDerivAt (fun s ↦ partitionZ μ s δ) (dZdSigma μ σ δ) σ := by
  have h1 := (((hasDerivAt_id' σ).fun_pow 2).const_mul (δ ^ 2)).mul_const (Real.pi ^ 2 / 6)
  have hlin : HasDerivAt (fun s ↦ δ * μ + δ * s * Real.eulerMascheroniConstant - 1)
      (δ * Real.eulerMascheroniConstant) σ := by
    simpa using (((hasDerivAt_const σ (δ * μ)).fun_add
      (((hasDerivAt_id' σ).const_mul δ).mul_const Real.eulerMascheroniConstant)).sub_const 1)
  refine ((((hasDerivAt_const σ (1 : ℝ)).fun_add h1).fun_add
    (hlin.fun_pow 2)).congr_of_eventuallyEq
    (Eventually.of_forall fun s ↦ (partitionZ_def μ s δ).symm)).congr_deriv ?_
  rw [dZdSigma_def]; ring

/-- Exact partial derivative `HasDerivAt` of `partitionZ` with respect to `δ`. -/
theorem hasDerivAt_partitionZ_delta (μ σ δ : ℝ) :
    HasDerivAt (fun d ↦ partitionZ μ σ d) (dZdDelta μ σ δ) δ := by
  have h1 := (((hasDerivAt_id' δ).fun_pow 2).mul_const (σ ^ 2)).mul_const (Real.pi ^ 2 / 6)
  have hlin : HasDerivAt (fun d ↦ d * μ + d * σ * Real.eulerMascheroniConstant - 1)
      (μ + σ * Real.eulerMascheroniConstant) δ := by
    simpa using ((((hasDerivAt_id' δ).mul_const μ).fun_add
      (((hasDerivAt_id' δ).mul_const σ).mul_const Real.eulerMascheroniConstant)).sub_const 1)
  refine ((((hasDerivAt_const δ (1 : ℝ)).fun_add h1).fun_add
    (hlin.fun_pow 2)).congr_of_eventuallyEq
    (Eventually.of_forall fun d ↦ (partitionZ_def μ σ d).symm)).congr_deriv ?_
  rw [dZdDelta_def]; ring

/-- Derivative `deriv` of `partitionZ` with respect to `μ`. -/
theorem deriv_partitionZ_mu (μ σ δ : ℝ) :
    deriv (fun m ↦ partitionZ m σ δ) μ = dZdMu μ σ δ :=
  (hasDerivAt_partitionZ_mu μ σ δ).deriv

/-- Derivative `deriv` of `partitionZ` with respect to `σ`. -/
theorem deriv_partitionZ_sigma (μ σ δ : ℝ) :
    deriv (fun s ↦ partitionZ μ s δ) σ = dZdSigma μ σ δ :=
  (hasDerivAt_partitionZ_sigma μ σ δ).deriv

/-- Derivative `deriv` of `partitionZ` with respect to `δ`. -/
theorem deriv_partitionZ_delta (μ σ δ : ℝ) :
    deriv (fun d ↦ partitionZ μ σ d) δ = dZdDelta μ σ δ :=
  (hasDerivAt_partitionZ_delta μ σ δ).deriv

/-- Printed `∂Z_δ / ∂σ` (omitting one factor of `δ` in the first term). -/
@[expose] def dZdSigmaPrinted (μ σ δ : ℝ) : ℝ :=
  σ * δ * Real.pi ^ 2 / 3 +
    2 * δ * Real.eulerMascheroniConstant * (δ * (μ + σ * Real.eulerMascheroniConstant) - 1)

theorem dZdSigmaPrinted_def (μ σ δ : ℝ) :
    dZdSigmaPrinted μ σ δ =
      σ * δ * Real.pi ^ 2 / 3 +
        2 * δ * Real.eulerMascheroniConstant * (δ * (μ + σ * Real.eulerMascheroniConstant) - 1) :=
  rfl

/-- Printed `∂Z_δ / ∂δ` (omitting one factor of `σ` in the first term). -/
@[expose] def dZdDeltaPrinted (μ σ δ : ℝ) : ℝ :=
  σ * δ * Real.pi ^ 2 / 3 +
    2 * (δ * (μ + σ * Real.eulerMascheroniConstant) - 1) * (μ + σ * Real.eulerMascheroniConstant)

theorem dZdDeltaPrinted_def (μ σ δ : ℝ) :
    dZdDeltaPrinted μ σ δ =
      σ * δ * Real.pi ^ 2 / 3 +
        2 * (δ * (μ + σ * Real.eulerMascheroniConstant) - 1) *
          (μ + σ * Real.eulerMascheroniConstant) :=
  rfl

/-- Exact discrepancy between `dZdSigmaPrinted` and `dZdSigma`. -/
theorem dZdSigmaPrinted_sub (μ σ δ : ℝ) :
    dZdSigmaPrinted μ σ δ - dZdSigma μ σ δ = σ * δ * (1 - δ) * Real.pi ^ 2 / 3 := by
  rw [dZdSigmaPrinted_def, dZdSigma_def]; ring

/-- Exact discrepancy between `dZdDeltaPrinted` and `dZdDelta`. -/
theorem dZdDeltaPrinted_sub (μ σ δ : ℝ) :
    dZdDeltaPrinted μ σ δ - dZdDelta μ σ δ = σ * (1 - σ) * δ * Real.pi ^ 2 / 3 := by
  rw [dZdDeltaPrinted_def, dZdDelta_def]; ring

/-- Strict inequality separating `dZdSigmaPrinted 0 1 2` from the true `σ`-derivative. -/
theorem dZdSigmaPrinted_lt_deriv :
    dZdSigmaPrinted 0 1 2 < deriv (fun s ↦ partitionZ 0 s 2) 1 := by
  rw [deriv_partitionZ_sigma]
  linarith [dZdSigmaPrinted_sub 0 1 2, sq_pos_of_pos Real.pi_pos]

/-- Counterexample showing `dZdSigmaPrinted 0 1 2 ≠ deriv (fun s ↦ partitionZ 0 s 2) 1`. -/
theorem dZdSigmaPrinted_ne_deriv :
    dZdSigmaPrinted 0 1 2 ≠ deriv (fun s ↦ partitionZ 0 s 2) 1 :=
  dZdSigmaPrinted_lt_deriv.ne

/-- Strict inequality separating `dZdDeltaPrinted 0 2 1` from the true `δ`-derivative. -/
theorem dZdDeltaPrinted_lt_deriv :
    dZdDeltaPrinted 0 2 1 < deriv (fun d ↦ partitionZ 0 2 d) 1 := by
  rw [deriv_partitionZ_delta]
  linarith [dZdDeltaPrinted_sub 0 2 1, sq_pos_of_pos Real.pi_pos]

/-- Counterexample showing `dZdDeltaPrinted 0 2 1 ≠ deriv (fun d ↦ partitionZ 0 2 d) 1`. -/
theorem dZdDeltaPrinted_ne_deriv :
    dZdDeltaPrinted 0 2 1 ≠ deriv (fun d ↦ partitionZ 0 2 d) 1 :=
  dZdDeltaPrinted_lt_deriv.ne

/-! ### Score functions and log-likelihood derivatives -/

/-- Score component `∂ℓ / ∂μ` for sample `(n, x)` at `(μ, σ, δ)`. -/
@[expose] def scoreMu (n : ℕ) (x : Fin n → ℝ) (μ σ δ : ℝ) : ℝ :=
  -(n : ℝ) / partitionZ μ σ δ * dZdMu μ σ δ + (n : ℝ) / σ -
    (1 / σ) * ∑ i : Fin n, Real.exp (-((x i - μ) / σ))

theorem scoreMu_def (n : ℕ) (x : Fin n → ℝ) (μ σ δ : ℝ) :
    scoreMu n x μ σ δ =
      -(n : ℝ) / partitionZ μ σ δ * dZdMu μ σ δ + (n : ℝ) / σ -
        (1 / σ) * ∑ i : Fin n, Real.exp (-((x i - μ) / σ)) := rfl

/-- Score component `∂ℓ / ∂σ` for sample `(n, x)` at `(μ, σ, δ)`. -/
@[expose] def scoreSigma (n : ℕ) (x : Fin n → ℝ) (μ σ δ : ℝ) : ℝ :=
  -(n : ℝ) / partitionZ μ σ δ * dZdSigma μ σ δ - (n : ℝ) / σ +
    (1 / σ ^ 2) * ∑ i : Fin n, (x i - μ) * (1 - Real.exp (-((x i - μ) / σ)))

theorem scoreSigma_def (n : ℕ) (x : Fin n → ℝ) (μ σ δ : ℝ) :
    scoreSigma n x μ σ δ =
      -(n : ℝ) / partitionZ μ σ δ * dZdSigma μ σ δ - (n : ℝ) / σ +
        (1 / σ ^ 2) * ∑ i : Fin n, (x i - μ) * (1 - Real.exp (-((x i - μ) / σ))) := rfl

/-- Score component `∂ℓ / ∂δ` for sample `(n, x)` at `(μ, σ, δ)`. -/
@[expose] def scoreDelta (n : ℕ) (x : Fin n → ℝ) (μ σ δ : ℝ) : ℝ :=
  -(n : ℝ) / partitionZ μ σ δ * dZdDelta μ σ δ -
    2 * ∑ i : Fin n, x i * (1 - δ * x i) / ((1 - δ * x i) ^ 2 + 1)

theorem scoreDelta_def (n : ℕ) (x : Fin n → ℝ) (μ σ δ : ℝ) :
    scoreDelta n x μ σ δ =
      -(n : ℝ) / partitionZ μ σ δ * dZdDelta μ σ δ -
        2 * ∑ i : Fin n, x i * (1 - δ * x i) / ((1 - δ * x i) ^ 2 + 1) := rfl

/-- Single-observation score vector `(∂ℓ₁/∂μ, ∂ℓ₁/∂σ, ∂ℓ₁/∂δ)` at observation `x`. -/
@[expose] def bgScoreVec (μ σ δ x : ℝ) : Fin 3 → ℝ :=
  ![scoreMu 1 (fun _ ↦ x) μ σ δ, scoreSigma 1 (fun _ ↦ x) μ σ δ, scoreDelta 1 (fun _ ↦ x) μ σ δ]

@[simp] theorem bgScoreVec_zero (μ σ δ x : ℝ) :
    bgScoreVec μ σ δ x 0 = scoreMu 1 (fun _ ↦ x) μ σ δ := rfl
@[simp] theorem bgScoreVec_one (μ σ δ x : ℝ) :
    bgScoreVec μ σ δ x 1 = scoreSigma 1 (fun _ ↦ x) μ σ δ := rfl
@[simp] theorem bgScoreVec_two (μ σ δ x : ℝ) :
    bgScoreVec μ σ δ x 2 = scoreDelta 1 (fun _ ↦ x) μ σ δ := rfl

private lemma hasDerivAt_neg_u_mu (y μ σ : ℝ) :
    HasDerivAt (fun m ↦ -((y - m) / σ)) (1 / σ) μ := by
  have h0 := ((hasDerivAt_id' μ).sub_const y).div_const σ
  exact (h0.congr_of_eventuallyEq (Eventually.of_forall fun m ↦ by ring)).congr_deriv (by ring)

private lemma hasDerivAt_neg_u_sigma {σ : ℝ} (hσ : 0 < σ) (y μ : ℝ) :
    HasDerivAt (fun s ↦ -((y - μ) / s)) ((y - μ) / σ ^ 2) σ := by
  have h0 := (hasDerivAt_inv hσ.ne').const_mul (-(y - μ))
  exact (h0.congr_of_eventuallyEq (Eventually.of_forall fun s ↦ by ring)).congr_deriv (by ring)

/-- Partial derivative of `bgLogLik` with respect to `μ` equals `scoreMu`. -/
theorem hasDerivAt_bgLogLik_mu (n : ℕ) (x : Fin n → ℝ) (μ σ δ : ℝ) :
    HasDerivAt (fun m ↦ bgLogLik n x m σ δ) (scoreMu n x μ σ δ) μ := by
  have hZ := (Real.hasDerivAt_log (partitionZ_pos μ σ δ).ne').comp μ
    (hasDerivAt_partitionZ_mu μ σ δ)
  have hhead := (hZ.const_mul (-(n : ℝ))).sub_const ((n : ℝ) * Real.log σ)
  have hterm (i : Fin n) (_ : i ∈ Finset.univ) :
      HasDerivAt
        (fun m ↦ Real.log ((1 - δ * x i) ^ 2 + 1) - (x i - m) / σ - Real.exp (-((x i - m) / σ)))
        (1 / σ - (1 / σ) * Real.exp (-((x i - μ) / σ))) μ := by
    have hlin := hasDerivAt_neg_u_mu (x i) μ σ
    have hexp := (Real.hasDerivAt_exp _).comp μ hlin
    have hall := ((hasDerivAt_const μ (Real.log ((1 - δ * x i) ^ 2 + 1))).fun_add
      hlin).fun_sub hexp
    exact (hall.congr_of_eventuallyEq (Eventually.of_forall fun m ↦ by
      dsimp only [Function.comp_apply]; ring)).congr_deriv (by ring)
  refine ((hhead.fun_add (HasDerivAt.fun_sum hterm)).congr_of_eventuallyEq
    (Eventually.of_forall fun m ↦ by
      dsimp only [Function.comp_apply]; rw [bgLogLik_def])).congr_deriv ?_
  simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_fin, nsmul_eq_mul,
    ← Finset.mul_sum, scoreMu_def]
  ring

/-- For `0 < σ`, the partial derivative of `bgLogLik` with respect to `σ` equals `scoreSigma`. -/
theorem hasDerivAt_bgLogLik_sigma {σ : ℝ} (hσ : 0 < σ) (n : ℕ) (x : Fin n → ℝ) (μ δ : ℝ) :
    HasDerivAt (fun s ↦ bgLogLik n x μ s δ) (scoreSigma n x μ σ δ) σ := by
  have hZ := (Real.hasDerivAt_log (partitionZ_pos μ σ δ).ne').comp σ
    (hasDerivAt_partitionZ_sigma μ σ δ)
  have hhead := (hZ.const_mul (-(n : ℝ))).fun_sub ((Real.hasDerivAt_log hσ.ne').const_mul (n : ℝ))
  have hterm (i : Fin n) (_ : i ∈ Finset.univ) :
      HasDerivAt
        (fun s ↦ Real.log ((1 - δ * x i) ^ 2 + 1) - (x i - μ) / s - Real.exp (-((x i - μ) / s)))
        ((1 / σ ^ 2) * ((x i - μ) * (1 - Real.exp (-((x i - μ) / σ))))) σ := by
    have hneg := hasDerivAt_neg_u_sigma hσ (x i) μ
    have hexp := (Real.hasDerivAt_exp _).comp σ hneg
    have hall := ((hasDerivAt_const σ (Real.log ((1 - δ * x i) ^ 2 + 1))).fun_add
      hneg).fun_sub hexp
    exact (hall.congr_of_eventuallyEq (Eventually.of_forall fun s ↦ by
      dsimp only [Function.comp_apply]; ring)).congr_deriv (by ring)
  refine ((hhead.fun_add (HasDerivAt.fun_sum hterm)).congr_of_eventuallyEq
    (Eventually.of_forall fun s ↦ by
      dsimp only [Function.comp_apply]; rw [bgLogLik_def])).congr_deriv ?_
  simp only [← Finset.mul_sum, scoreSigma_def]
  ring

/-- Partial derivative of `bgLogLik` with respect to `δ` equals `scoreDelta`. -/
theorem hasDerivAt_bgLogLik_delta (n : ℕ) (x : Fin n → ℝ) (μ σ δ : ℝ) :
    HasDerivAt (fun d ↦ bgLogLik n x μ σ d) (scoreDelta n x μ σ δ) δ := by
  have hZ := (Real.hasDerivAt_log (partitionZ_pos μ σ δ).ne').comp δ
    (hasDerivAt_partitionZ_delta μ σ δ)
  have hhead := (hZ.const_mul (-(n : ℝ))).sub_const ((n : ℝ) * Real.log σ)
  have hterm (i : Fin n) (_ : i ∈ Finset.univ) :
      HasDerivAt
        (fun d ↦ Real.log ((1 - d * x i) ^ 2 + 1) - (x i - μ) / σ - Real.exp (-((x i - μ) / σ)))
        (-2 * (x i * (1 - δ * x i) / ((1 - δ * x i) ^ 2 + 1))) δ := by
    have hlin : HasDerivAt (fun d ↦ 1 - d * x i) (-x i) δ := by
      simpa using (hasDerivAt_const δ (1 : ℝ)).fun_sub ((hasDerivAt_id' δ).mul_const (x i))
    have hquad : HasDerivAt (fun d ↦ (1 - d * x i) ^ 2 + 1) (2 * (1 - δ * x i) * (-x i)) δ := by
      simpa using (hlin.fun_pow 2).add_const 1
    have hlog := (Real.hasDerivAt_log (by positivity : (1 - δ * x i) ^ 2 + 1 ≠ 0)).comp δ hquad
    have hall := (hlog.sub_const ((x i - μ) / σ)).sub_const (Real.exp (-((x i - μ) / σ)))
    exact (hall.congr_of_eventuallyEq (Eventually.of_forall fun d ↦ rfl)).congr_deriv (by ring)
  refine ((hhead.fun_add (HasDerivAt.fun_sum hterm)).congr_of_eventuallyEq
    (Eventually.of_forall fun d ↦ by
      dsimp only [Function.comp_apply]; rw [bgLogLik_def])).congr_deriv ?_
  simp only [← Finset.mul_sum, scoreDelta_def]
  ring

/-- Printed score for `∂ℓ / ∂σ` (using `- (1 / σ²) ∑ ...` instead of `+`). -/
@[expose] def scoreSigmaPrinted (n : ℕ) (x : Fin n → ℝ) (μ σ δ : ℝ) : ℝ :=
  -(n : ℝ) / partitionZ μ σ δ * dZdSigma μ σ δ - (n : ℝ) / σ -
    (1 / σ ^ 2) * ∑ i : Fin n, (x i - μ) * (1 - Real.exp (-((x i - μ) / σ)))

/-- Printed score for `∂ℓ / ∂σ` also substituting `dZdSigmaPrinted`. -/
@[expose] def scoreSigmaPrintedWithDZ (n : ℕ) (x : Fin n → ℝ) (μ σ δ : ℝ) : ℝ :=
  -(n : ℝ) / partitionZ μ σ δ * dZdSigmaPrinted μ σ δ - (n : ℝ) / σ -
    (1 / σ ^ 2) * ∑ i : Fin n, (x i - μ) * (1 - Real.exp (-((x i - μ) / σ)))

/-- Printed score for `∂ℓ / ∂δ` substituting `dZdDeltaPrinted`. -/
@[expose] def scoreDeltaPrinted (n : ℕ) (x : Fin n → ℝ) (μ σ δ : ℝ) : ℝ :=
  -(n : ℝ) / partitionZ μ σ δ * dZdDeltaPrinted μ σ δ -
    2 * ∑ i : Fin n, x i * (1 - δ * x i) / ((1 - δ * x i) ^ 2 + 1)

/-- Strict inequality separating `scoreSigmaPrinted` from `deriv (fun s ↦ bgLogLik ... s 0) 1`. -/
theorem scoreSigmaPrinted_lt_deriv :
    scoreSigmaPrinted 1 (fun _ ↦ 1) 0 1 0 <
      deriv (fun s ↦ bgLogLik 1 (fun _ ↦ 1) 0 s 0) 1 := by
  rw [(hasDerivAt_bgLogLik_sigma zero_lt_one 1 (fun _ ↦ 1) 0 0).deriv,
    scoreSigmaPrinted, scoreSigma_def]
  simp only [Nat.cast_one, dZdSigma_delta_zero, mul_zero, zero_sub, div_one, one_pow, one_mul,
    Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, sub_zero, neg_div]
  linarith [Real.exp_lt_one_iff.mpr (by norm_num : (-1 : ℝ) < 0)]

/-- Counterexample showing `scoreSigmaPrinted` differs from the true `σ`-derivative. -/
theorem scoreSigmaPrinted_ne_deriv :
    scoreSigmaPrinted 1 (fun _ ↦ 1) 0 1 0 ≠
      deriv (fun s ↦ bgLogLik 1 (fun _ ↦ 1) 0 s 0) 1 :=
  scoreSigmaPrinted_lt_deriv.ne

/-- Counterexample showing `scoreSigmaPrintedWithDZ` differs from the true `σ`-derivative. -/
theorem scoreSigmaPrintedWithDZ_ne_deriv :
    scoreSigmaPrintedWithDZ 1 (fun _ ↦ 1) 0 1 0 ≠
      deriv (fun s ↦ bgLogLik 1 (fun _ ↦ 1) 0 s 0) 1 := by
  have h : scoreSigmaPrintedWithDZ 1 (fun _ ↦ 1) 0 1 0 = scoreSigmaPrinted 1 (fun _ ↦ 1) 0 1 0 := by
    simp [scoreSigmaPrintedWithDZ, scoreSigmaPrinted, dZdSigmaPrinted_def, dZdSigma_def]
  rw [h]
  exact scoreSigmaPrinted_ne_deriv

/-- Counterexample showing `scoreDeltaPrinted` differs from the true `δ`-derivative at `(0, 2, 1)`.
-/
theorem scoreDeltaPrinted_ne_deriv :
    scoreDeltaPrinted 1 (fun _ ↦ 0) 0 2 1 ≠
      deriv (fun d ↦ bgLogLik 1 (fun _ ↦ 0) 0 2 d) 1 := by
  rw [(hasDerivAt_bgLogLik_delta 1 (fun _ ↦ 0) 0 2 1).deriv, scoreDeltaPrinted, scoreDelta_def]
  simp only [Nat.cast_one, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton,
    zero_mul, zero_div, mul_zero, sub_zero]
  intro h
  have hne : -(1 : ℝ) / partitionZ 0 2 1 ≠ 0 :=
    div_ne_zero (by norm_num) (partitionZ_pos 0 2 1).ne'
  have h1 := mul_left_cancel₀ hne h
  linarith [dZdDeltaPrinted_sub 0 2 1, sq_pos_of_pos Real.pi_pos]

/-! ### Second-order partial derivatives of `partitionZ`, `D_{u,v}`, and discrepancies -/

/-- Second-order partial derivative `∂²Z_δ / ∂μ² = 2δ²` of `partitionZ`. -/
@[expose] def d2ZdMu2 (_μ _σ δ : ℝ) : ℝ := 2 * δ ^ 2

/-- Second-order partial derivative `∂²Z_δ / ∂σ² = δ²π²/3 + 2δ²γ²` of `partitionZ`. -/
@[expose] def d2ZdSigma2 (_μ _σ δ : ℝ) : ℝ :=
  δ ^ 2 * Real.pi ^ 2 / 3 + 2 * δ ^ 2 * Real.eulerMascheroniConstant ^ 2

/-- Second-order partial derivative `∂²Z_δ / ∂δ² = σ²π²/3 + 2(μ + σγ)²` of `partitionZ`. -/
@[expose] def d2ZdDelta2 (μ σ _δ : ℝ) : ℝ :=
  σ ^ 2 * Real.pi ^ 2 / 3 + 2 * (μ + σ * Real.eulerMascheroniConstant) ^ 2

/-- Mixed second-order partial derivative `∂²Z_δ / ∂μ∂σ = 2δ²γ` of `partitionZ`. -/
@[expose] def d2ZdMuSigma (_μ _σ δ : ℝ) : ℝ :=
  2 * δ ^ 2 * Real.eulerMascheroniConstant

/-- Mixed second-order partial derivative `∂²Z_δ / ∂μ∂δ = 4δ(μ + σγ) - 2` of `partitionZ`. -/
@[expose] def d2ZdMuDelta (μ σ δ : ℝ) : ℝ :=
  4 * δ * (μ + σ * Real.eulerMascheroniConstant) - 2

/-- Mixed second-order partial derivative `∂²Z_δ / ∂σ∂δ` of `partitionZ`. -/
@[expose] def d2ZdSigmaDelta (μ σ δ : ℝ) : ℝ :=
  2 * σ * δ * Real.pi ^ 2 / 3 +
    4 * δ * Real.eulerMascheroniConstant * (μ + σ * Real.eulerMascheroniConstant) -
    2 * Real.eulerMascheroniConstant

theorem d2ZdMu2_def (μ σ δ : ℝ) : d2ZdMu2 μ σ δ = 2 * δ ^ 2 := rfl
theorem d2ZdSigma2_def (μ σ δ : ℝ) :
    d2ZdSigma2 μ σ δ = δ ^ 2 * Real.pi ^ 2 / 3 + 2 * δ ^ 2 * Real.eulerMascheroniConstant ^ 2 :=
  rfl
theorem d2ZdDelta2_def (μ σ δ : ℝ) :
    d2ZdDelta2 μ σ δ =
      σ ^ 2 * Real.pi ^ 2 / 3 + 2 * (μ + σ * Real.eulerMascheroniConstant) ^ 2 := rfl
theorem d2ZdMuSigma_def (μ σ δ : ℝ) :
    d2ZdMuSigma μ σ δ = 2 * δ ^ 2 * Real.eulerMascheroniConstant := rfl
theorem d2ZdMuDelta_def (μ σ δ : ℝ) :
    d2ZdMuDelta μ σ δ = 4 * δ * (μ + σ * Real.eulerMascheroniConstant) - 2 := rfl
theorem d2ZdSigmaDelta_def (μ σ δ : ℝ) :
    d2ZdSigmaDelta μ σ δ =
      2 * σ * δ * Real.pi ^ 2 / 3 +
        4 * δ * Real.eulerMascheroniConstant * (μ + σ * Real.eulerMascheroniConstant) -
        2 * Real.eulerMascheroniConstant := rfl

/-- Exact second partial derivative of `partitionZ` with respect to `μ` twice. -/
theorem hasDerivAt_dZdMu_mu (μ σ δ : ℝ) :
    HasDerivAt (fun m ↦ dZdMu m σ δ) (d2ZdMu2 μ σ δ) μ := by
  have h := (((hasDerivAt_id' μ).add_const (σ * Real.eulerMascheroniConstant)).const_mul
    δ).sub_const 1 |>.const_mul (2 * δ)
  refine (h.congr_of_eventuallyEq (Eventually.of_forall fun m ↦ by
    rw [dZdMu_def])).congr_deriv (by simp [d2ZdMu2_def]; ring)

/-- Exact mixed partial derivative `∂(∂Z_δ / ∂μ) / ∂σ`. -/
theorem hasDerivAt_dZdMu_sigma (μ σ δ : ℝ) :
    HasDerivAt (fun s ↦ dZdMu μ s δ) (d2ZdMuSigma μ σ δ) σ := by
  have h := (((((hasDerivAt_id' σ).mul_const Real.eulerMascheroniConstant).const_add μ).const_mul
    δ).sub_const 1).const_mul (2 * δ)
  refine (h.congr_of_eventuallyEq (Eventually.of_forall fun s ↦ by
    rw [dZdMu_def])).congr_deriv (by simp [d2ZdMuSigma_def]; ring)

/-- Exact mixed partial derivative `∂(∂Z_δ / ∂μ) / ∂δ`. -/
theorem hasDerivAt_dZdMu_delta (μ σ δ : ℝ) :
    HasDerivAt (fun d ↦ dZdMu μ σ d) (d2ZdMuDelta μ σ δ) δ := by
  have h := ((hasDerivAt_id' δ).const_mul (2 : ℝ)).fun_mul
    (((hasDerivAt_id' δ).mul_const (μ + σ * Real.eulerMascheroniConstant)).sub_const 1)
  refine (h.congr_of_eventuallyEq (Eventually.of_forall fun d ↦ by
    rw [dZdMu_def])).congr_deriv (by simp [d2ZdMuDelta_def]; ring)

/-- Exact mixed partial derivative `∂(∂Z_δ / ∂σ) / ∂μ`. -/
theorem hasDerivAt_dZdSigma_mu (μ σ δ : ℝ) :
    HasDerivAt (fun m ↦ dZdSigma m σ δ) (d2ZdMuSigma μ σ δ) μ := by
  have h := ((((hasDerivAt_id' μ).add_const (σ * Real.eulerMascheroniConstant)).const_mul
    δ).sub_const 1).const_mul (2 * δ * Real.eulerMascheroniConstant) |>.const_add
    (σ * δ ^ 2 * Real.pi ^ 2 / 3)
  refine (h.congr_of_eventuallyEq (Eventually.of_forall fun m ↦ by
    rw [dZdSigma_def])).congr_deriv (by simp [d2ZdMuSigma_def]; ring)

/-- Exact second partial derivative of `partitionZ` with respect to `σ` twice. -/
theorem hasDerivAt_dZdSigma_sigma (μ σ δ : ℝ) :
    HasDerivAt (fun s ↦ dZdSigma μ s δ) (d2ZdSigma2 μ σ δ) σ := by
  have h1 := (((hasDerivAt_id' σ).mul_const (δ ^ 2)).mul_const (Real.pi ^ 2)).div_const 3
  have h2 := (((((hasDerivAt_id' σ).mul_const Real.eulerMascheroniConstant).const_add μ).const_mul
    δ).sub_const 1).const_mul (2 * δ * Real.eulerMascheroniConstant)
  refine ((h1.fun_add h2).congr_of_eventuallyEq (Eventually.of_forall fun s ↦ by
    rw [dZdSigma_def])).congr_deriv (by simp [d2ZdSigma2_def]; ring)

/-- Exact mixed partial derivative `∂(∂Z_δ / ∂σ) / ∂δ`. -/
theorem hasDerivAt_dZdSigma_delta (μ σ δ : ℝ) :
    HasDerivAt (fun d ↦ dZdSigma μ σ d) (d2ZdSigmaDelta μ σ δ) δ := by
  have h1 := (((hasDerivAt_id' δ).fun_pow 2).const_mul σ |>.mul_const (Real.pi ^ 2)).div_const 3
  have h2 := ((hasDerivAt_id' δ).const_mul (2 * Real.eulerMascheroniConstant)).fun_mul
    (((hasDerivAt_id' δ).mul_const (μ + σ * Real.eulerMascheroniConstant)).sub_const 1)
  refine ((h1.fun_add h2).congr_of_eventuallyEq (Eventually.of_forall fun d ↦ by
    rw [dZdSigma_def]; ring)).congr_deriv (by simp [d2ZdSigmaDelta_def]; ring)

/-- Exact mixed partial derivative `∂(∂Z_δ / ∂δ) / ∂μ`. -/
theorem hasDerivAt_dZdDelta_mu (μ σ δ : ℝ) :
    HasDerivAt (fun m ↦ dZdDelta m σ δ) (d2ZdMuDelta μ σ δ) μ := by
  have hm : HasDerivAt (fun m ↦ m + σ * Real.eulerMascheroniConstant) 1 μ := by
    simpa using (hasDerivAt_id' μ).add_const (σ * Real.eulerMascheroniConstant)
  have h := (((hm.const_mul δ).sub_const 1 |>.const_mul 2).fun_mul hm).const_add
    (σ ^ 2 * δ * Real.pi ^ 2 / 3)
  refine (h.congr_of_eventuallyEq (Eventually.of_forall fun m ↦ by
    rw [dZdDelta_def])).congr_deriv (by simp [d2ZdMuDelta_def]; ring)

/-- Exact mixed partial derivative `∂(∂Z_δ / ∂δ) / ∂σ`. -/
theorem hasDerivAt_dZdDelta_sigma (μ σ δ : ℝ) :
    HasDerivAt (fun s ↦ dZdDelta μ s δ) (d2ZdSigmaDelta μ σ δ) σ := by
  have h1 := (((hasDerivAt_id' σ).fun_pow 2).mul_const δ |>.mul_const (Real.pi ^ 2)).div_const 3
  have hs : HasDerivAt (fun s ↦ μ + s * Real.eulerMascheroniConstant)
      Real.eulerMascheroniConstant σ := by
    simpa using ((hasDerivAt_id' σ).mul_const Real.eulerMascheroniConstant).const_add μ
  have h2 := ((hs.const_mul δ).sub_const 1 |>.const_mul 2).fun_mul hs
  refine ((h1.fun_add h2).congr_of_eventuallyEq (Eventually.of_forall fun s ↦ by
    rw [dZdDelta_def])).congr_deriv (by simp [d2ZdSigmaDelta_def]; ring)

/-- Exact second partial derivative of `partitionZ` with respect to `δ` twice. -/
theorem hasDerivAt_dZdDelta_delta (μ σ δ : ℝ) :
    HasDerivAt (fun d ↦ dZdDelta μ σ d) (d2ZdDelta2 μ σ δ) δ := by
  have h1 := (((hasDerivAt_id' δ).const_mul (σ ^ 2)).mul_const (Real.pi ^ 2)).div_const 3
  have h2 := (((hasDerivAt_id' δ).mul_const (μ + σ * Real.eulerMascheroniConstant)).sub_const 1
    |>.const_mul 2).mul_const (μ + σ * Real.eulerMascheroniConstant)
  refine ((h1.fun_add h2).congr_of_eventuallyEq (Eventually.of_forall fun d ↦ by
    rw [dZdDelta_def])).congr_deriv (by simp [d2ZdDelta2_def]; ring)

/-- Symmetry of mixed second partial derivatives of `partitionZ` in `μ` and `σ`. -/
theorem deriv_dZdMu_sigma_symm (μ σ δ : ℝ) :
    deriv (fun s ↦ deriv (fun m ↦ partitionZ m s δ) μ) σ =
      deriv (fun m ↦ deriv (fun s ↦ partitionZ m s δ) σ) μ := by
  simp_rw [deriv_partitionZ_mu, deriv_partitionZ_sigma]
  rw [(hasDerivAt_dZdMu_sigma μ σ δ).deriv, (hasDerivAt_dZdSigma_mu μ σ δ).deriv]

/-- Symmetry of mixed second partial derivatives of `partitionZ` in `μ` and `δ`. -/
theorem deriv_dZdMu_delta_symm (μ σ δ : ℝ) :
    deriv (fun d ↦ deriv (fun m ↦ partitionZ m σ d) μ) δ =
      deriv (fun m ↦ deriv (fun d ↦ partitionZ m σ d) δ) μ := by
  simp_rw [deriv_partitionZ_mu, deriv_partitionZ_delta]
  rw [(hasDerivAt_dZdMu_delta μ σ δ).deriv, (hasDerivAt_dZdDelta_mu μ σ δ).deriv]

/-- Symmetry of mixed second partial derivatives of `partitionZ` in `σ` and `δ`. -/
theorem deriv_dZdSigma_delta_symm (μ σ δ : ℝ) :
    deriv (fun d ↦ deriv (fun s ↦ partitionZ μ s d) σ) δ =
      deriv (fun s ↦ deriv (fun d ↦ partitionZ μ s d) δ) σ := by
  simp_rw [deriv_partitionZ_sigma, deriv_partitionZ_delta]
  rw [(hasDerivAt_dZdSigma_delta μ σ δ).deriv, (hasDerivAt_dZdDelta_sigma μ σ δ).deriv]

/-- Printed `∂²Z_δ / ∂σ²` expression (with `δ` in the first term instead of `δ²`). -/
@[expose] def d2ZdSigma2Printed (_μ _σ δ : ℝ) : ℝ :=
  δ * Real.pi ^ 2 / 3 + 2 * δ ^ 2 * Real.eulerMascheroniConstant ^ 2

/-- Printed `∂²Z_δ / ∂δ²` expression (with `σ` in the first term instead of `σ²`). -/
@[expose] def d2ZdDelta2Printed (μ σ _δ : ℝ) : ℝ :=
  σ * Real.pi ^ 2 / 3 + 2 * (μ + σ * Real.eulerMascheroniConstant) ^ 2

/-- Printed `∂²Z_δ / ∂μ∂δ` expression (omitting `- 2`). -/
@[expose] def d2ZdMuDeltaPrinted (μ σ δ : ℝ) : ℝ :=
  4 * δ * (μ + σ * Real.eulerMascheroniConstant)

/-- Printed `∂²Z_δ / ∂σ∂δ` expression (missing factor `2δ` in the first term and `- 2γ`). -/
@[expose] def d2ZdSigmaDeltaPrinted (μ σ δ : ℝ) : ℝ :=
  σ * Real.pi ^ 2 / 3 +
    4 * δ * Real.eulerMascheroniConstant * (μ + σ * Real.eulerMascheroniConstant)

theorem d2ZdSigma2Printed_def (μ σ δ : ℝ) :
    d2ZdSigma2Printed μ σ δ =
      δ * Real.pi ^ 2 / 3 + 2 * δ ^ 2 * Real.eulerMascheroniConstant ^ 2 := rfl
theorem d2ZdDelta2Printed_def (μ σ δ : ℝ) :
    d2ZdDelta2Printed μ σ δ =
      σ * Real.pi ^ 2 / 3 + 2 * (μ + σ * Real.eulerMascheroniConstant) ^ 2 := rfl
theorem d2ZdMuDeltaPrinted_def (μ σ δ : ℝ) :
    d2ZdMuDeltaPrinted μ σ δ = 4 * δ * (μ + σ * Real.eulerMascheroniConstant) := rfl
theorem d2ZdSigmaDeltaPrinted_def (μ σ δ : ℝ) :
    d2ZdSigmaDeltaPrinted μ σ δ =
      σ * Real.pi ^ 2 / 3 +
        4 * δ * Real.eulerMascheroniConstant * (μ + σ * Real.eulerMascheroniConstant) := rfl

/-- Strict inequality separating `d2ZdSigma2Printed 0 1 2` from the true derivative. -/
theorem d2ZdSigma2Printed_lt_deriv :
    d2ZdSigma2Printed 0 1 2 < deriv (fun s ↦ dZdSigma 0 s 2) 1 := by
  rw [(hasDerivAt_dZdSigma_sigma 0 1 2).deriv, d2ZdSigma2Printed_def, d2ZdSigma2_def]
  linarith [sq_pos_of_pos Real.pi_pos]

/-- Counterexample showing `d2ZdSigma2Printed 0 1 2 ≠ deriv (fun s ↦ dZdSigma 0 s 2) 1`. -/
theorem d2ZdSigma2Printed_ne_deriv :
    d2ZdSigma2Printed 0 1 2 ≠ deriv (fun s ↦ dZdSigma 0 s 2) 1 :=
  d2ZdSigma2Printed_lt_deriv.ne

/-- Strict inequality separating `d2ZdDelta2Printed 0 2 0` from the true derivative. -/
theorem d2ZdDelta2Printed_lt_deriv :
    d2ZdDelta2Printed 0 2 0 < deriv (fun d ↦ dZdDelta 0 2 d) 0 := by
  rw [(hasDerivAt_dZdDelta_delta 0 2 0).deriv, d2ZdDelta2Printed_def, d2ZdDelta2_def]
  linarith [sq_pos_of_pos Real.pi_pos]

/-- Counterexample showing `d2ZdDelta2Printed 0 2 0 ≠ deriv (fun d ↦ dZdDelta 0 2 d) 0`. -/
theorem d2ZdDelta2Printed_ne_deriv :
    d2ZdDelta2Printed 0 2 0 ≠ deriv (fun d ↦ dZdDelta 0 2 d) 0 :=
  d2ZdDelta2Printed_lt_deriv.ne

/-- Strict inequality separating `d2ZdMuDeltaPrinted 0 1 0` from the true derivative. -/
theorem d2ZdMuDeltaPrinted_gt_deriv :
    deriv (fun d ↦ dZdMu 0 1 d) 0 < d2ZdMuDeltaPrinted 0 1 0 := by
  rw [(hasDerivAt_dZdMu_delta 0 1 0).deriv, d2ZdMuDeltaPrinted_def, d2ZdMuDelta_def]
  norm_num

/-- Counterexample showing `d2ZdMuDeltaPrinted 0 1 0 ≠ deriv (fun d ↦ dZdMu 0 1 d) 0`. -/
theorem d2ZdMuDeltaPrinted_ne_deriv :
    d2ZdMuDeltaPrinted 0 1 0 ≠ deriv (fun d ↦ dZdMu 0 1 d) 0 :=
  d2ZdMuDeltaPrinted_gt_deriv.ne'

/-- Strict inequality separating `d2ZdSigmaDeltaPrinted 0 1 0` from the true derivative. -/
theorem d2ZdSigmaDeltaPrinted_gt_deriv :
    deriv (fun d ↦ dZdSigma 0 1 d) 0 < d2ZdSigmaDeltaPrinted 0 1 0 := by
  rw [(hasDerivAt_dZdSigma_delta 0 1 0).deriv, d2ZdSigmaDeltaPrinted_def, d2ZdSigmaDelta_def]
  linarith [sq_pos_of_pos Real.pi_pos, Real.one_half_lt_eulerMascheroniConstant]

/-- Counterexample showing `d2ZdSigmaDeltaPrinted 0 1 0 ≠ deriv (fun d ↦ dZdSigma 0 1 d) 0`. -/
theorem d2ZdSigmaDeltaPrinted_ne_deriv :
    d2ZdSigmaDeltaPrinted 0 1 0 ≠ deriv (fun d ↦ dZdSigma 0 1 d) 0 :=
  d2ZdSigmaDeltaPrinted_gt_deriv.ne'

/-- Gradient vector `(∂Z_δ/∂μ, ∂Z_δ/∂σ, ∂Z_δ/∂δ)` of `partitionZ`. -/
@[expose] def dZVec (μ σ δ : ℝ) : Fin 3 → ℝ :=
  ![dZdMu μ σ δ, dZdSigma μ σ δ, dZdDelta μ σ δ]

@[simp] theorem dZVec_zero (μ σ δ : ℝ) : dZVec μ σ δ 0 = dZdMu μ σ δ := rfl
@[simp] theorem dZVec_one (μ σ δ : ℝ) : dZVec μ σ δ 1 = dZdSigma μ σ δ := rfl
@[simp] theorem dZVec_two (μ σ δ : ℝ) : dZVec μ σ δ 2 = dZdDelta μ σ δ := rfl

/-- Hessian matrix of `partitionZ` with respect to `(μ, σ, δ)`. -/
@[expose] def d2ZMat (μ σ δ : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  ![![d2ZdMu2 μ σ δ, d2ZdMuSigma μ σ δ, d2ZdMuDelta μ σ δ],
    ![d2ZdMuSigma μ σ δ, d2ZdSigma2 μ σ δ, d2ZdSigmaDelta μ σ δ],
    ![d2ZdMuDelta μ σ δ, d2ZdSigmaDelta μ σ δ, d2ZdDelta2 μ σ δ]]

@[simp] theorem d2ZMat_00 (μ σ δ : ℝ) : d2ZMat μ σ δ 0 0 = d2ZdMu2 μ σ δ := rfl
@[simp] theorem d2ZMat_01 (μ σ δ : ℝ) : d2ZMat μ σ δ 0 1 = d2ZdMuSigma μ σ δ := rfl
@[simp] theorem d2ZMat_02 (μ σ δ : ℝ) : d2ZMat μ σ δ 0 2 = d2ZdMuDelta μ σ δ := rfl
@[simp] theorem d2ZMat_10 (μ σ δ : ℝ) : d2ZMat μ σ δ 1 0 = d2ZdMuSigma μ σ δ := rfl
@[simp] theorem d2ZMat_11 (μ σ δ : ℝ) : d2ZMat μ σ δ 1 1 = d2ZdSigma2 μ σ δ := rfl
@[simp] theorem d2ZMat_12 (μ σ δ : ℝ) : d2ZMat μ σ δ 1 2 = d2ZdSigmaDelta μ σ δ := rfl
@[simp] theorem d2ZMat_20 (μ σ δ : ℝ) : d2ZMat μ σ δ 2 0 = d2ZdMuDelta μ σ δ := rfl
@[simp] theorem d2ZMat_21 (μ σ δ : ℝ) : d2ZMat μ σ δ 2 1 = d2ZdSigmaDelta μ σ δ := rfl
@[simp] theorem d2ZMat_22 (μ σ δ : ℝ) : d2ZMat μ σ δ 2 2 = d2ZdDelta2 μ σ δ := rfl

/-- The Fisher tensor `D_{u,v}(Θ; n) = (n / Z) * (∂²Z / ∂u∂v - (1 / Z) (∂Z / ∂u)(∂Z / ∂v))`. -/
@[expose] def fisherD (u v : Fin 3) (μ σ δ : ℝ) (n : ℕ) : ℝ :=
  (n : ℝ) / partitionZ μ σ δ *
    (d2ZMat μ σ δ u v - (1 / partitionZ μ σ δ) * dZVec μ σ δ u * dZVec μ σ δ v)

theorem fisherD_def (u v : Fin 3) (μ σ δ : ℝ) (n : ℕ) :
    fisherD u v μ σ δ n =
      (n : ℝ) / partitionZ μ σ δ *
        (d2ZMat μ σ δ u v - (1 / partitionZ μ σ δ) * dZVec μ σ δ u * dZVec μ σ δ v) := rfl

/-- Symmetry of the `D_{u,v}` tensor in its coordinate indices `u` and `v`. -/
theorem fisherD_symm (u v : Fin 3) (μ σ δ : ℝ) (n : ℕ) :
    fisherD u v μ σ δ n = fisherD v u μ σ δ n := by
  have h : d2ZMat μ σ δ u v = d2ZMat μ σ δ v u := by fin_cases u <;> fin_cases v <;> rfl
  rw [fisherD_def, fisherD_def, h]; ring

private lemma hasDerivAt_div_Z_mul_dZ_core {f g : ℝ → ℝ} {θ f' g' : ℝ}
    (hf : HasDerivAt f f' θ) (hg : HasDerivAt g g' θ) (hpos : 0 < f θ) (n : ℕ) :
    HasDerivAt (fun t ↦ (n : ℝ) / f t * g t)
      ((n : ℝ) / f θ * (g' - (1 / f θ) * f' * g θ)) θ := by
  refine (((hf.inv hpos.ne').const_mul (n : ℝ)).fun_mul hg |>.congr_of_eventuallyEq
    (Eventually.of_forall fun t ↦ by simp only [Pi.inv_apply]; ring)).congr_deriv ?_
  have hfne : f θ ≠ 0 := hpos.ne'
  simp only [Pi.inv_apply]; field_simp [hfne]; ring

/-- Derivative of `(n / Z_δ) * (∂Z_δ / ∂μ)` with respect to `μ` equals `fisherD 0 0 μ σ δ n`. -/
theorem hasDerivAt_div_Z_dmu_mu (μ σ δ : ℝ) (n : ℕ) :
    HasDerivAt (fun m ↦ (n : ℝ) / partitionZ m σ δ * dZdMu m σ δ) (fisherD 0 0 μ σ δ n) μ := by
  simpa [fisherD_def] using hasDerivAt_div_Z_mul_dZ_core
    (hasDerivAt_partitionZ_mu μ σ δ) (hasDerivAt_dZdMu_mu μ σ δ) (partitionZ_pos μ σ δ) n

/-- Derivative of `(n / Z_δ) * (∂Z_δ / ∂μ)` with respect to `σ` equals `fisherD 1 0 μ σ δ n`. -/
theorem hasDerivAt_div_Z_dmu_sigma (μ σ δ : ℝ) (n : ℕ) :
    HasDerivAt (fun s ↦ (n : ℝ) / partitionZ μ s δ * dZdMu μ s δ) (fisherD 1 0 μ σ δ n) σ := by
  simpa [fisherD_def] using hasDerivAt_div_Z_mul_dZ_core
    (hasDerivAt_partitionZ_sigma μ σ δ) (hasDerivAt_dZdMu_sigma μ σ δ) (partitionZ_pos μ σ δ) n

/-- Derivative of `(n / Z_δ) * (∂Z_δ / ∂μ)` with respect to `δ` equals `fisherD 2 0 μ σ δ n`. -/
theorem hasDerivAt_div_Z_dmu_delta (μ σ δ : ℝ) (n : ℕ) :
    HasDerivAt (fun d ↦ (n : ℝ) / partitionZ μ σ d * dZdMu μ σ d) (fisherD 2 0 μ σ δ n) δ := by
  simpa [fisherD_def] using hasDerivAt_div_Z_mul_dZ_core
    (hasDerivAt_partitionZ_delta μ σ δ) (hasDerivAt_dZdMu_delta μ σ δ) (partitionZ_pos μ σ δ) n

/-- Derivative of `(n / Z_δ) * (∂Z_δ / ∂σ)` with respect to `μ` equals `fisherD 0 1 μ σ δ n`. -/
theorem hasDerivAt_div_Z_dsigma_mu (μ σ δ : ℝ) (n : ℕ) :
    HasDerivAt (fun m ↦ (n : ℝ) / partitionZ m σ δ * dZdSigma m σ δ) (fisherD 0 1 μ σ δ n) μ := by
  simpa [fisherD_def] using hasDerivAt_div_Z_mul_dZ_core
    (hasDerivAt_partitionZ_mu μ σ δ) (hasDerivAt_dZdSigma_mu μ σ δ) (partitionZ_pos μ σ δ) n

/-- Derivative of `(n / Z_δ) * (∂Z_δ / ∂σ)` with respect to `σ` equals `fisherD 1 1 μ σ δ n`. -/
theorem hasDerivAt_div_Z_dsigma_sigma (μ σ δ : ℝ) (n : ℕ) :
    HasDerivAt (fun s ↦ (n : ℝ) / partitionZ μ s δ * dZdSigma μ s δ) (fisherD 1 1 μ σ δ n) σ := by
  simpa [fisherD_def] using hasDerivAt_div_Z_mul_dZ_core
    (hasDerivAt_partitionZ_sigma μ σ δ) (hasDerivAt_dZdSigma_sigma μ σ δ) (partitionZ_pos μ σ δ) n

/-- Derivative of `(n / Z_δ) * (∂Z_δ / ∂σ)` with respect to `δ` equals `fisherD 2 1 μ σ δ n`. -/
theorem hasDerivAt_div_Z_dsigma_delta (μ σ δ : ℝ) (n : ℕ) :
    HasDerivAt (fun d ↦ (n : ℝ) / partitionZ μ σ d * dZdSigma μ σ d) (fisherD 2 1 μ σ δ n) δ := by
  simpa [fisherD_def] using hasDerivAt_div_Z_mul_dZ_core
    (hasDerivAt_partitionZ_delta μ σ δ) (hasDerivAt_dZdSigma_delta μ σ δ) (partitionZ_pos μ σ δ) n

/-- Derivative of `(n / Z_δ) * (∂Z_δ / ∂δ)` with respect to `μ` equals `fisherD 0 2 μ σ δ n`. -/
theorem hasDerivAt_div_Z_ddelta_mu (μ σ δ : ℝ) (n : ℕ) :
    HasDerivAt (fun m ↦ (n : ℝ) / partitionZ m σ δ * dZdDelta m σ δ) (fisherD 0 2 μ σ δ n) μ := by
  simpa [fisherD_def] using hasDerivAt_div_Z_mul_dZ_core
    (hasDerivAt_partitionZ_mu μ σ δ) (hasDerivAt_dZdDelta_mu μ σ δ) (partitionZ_pos μ σ δ) n

/-- Derivative of `(n / Z_δ) * (∂Z_δ / ∂δ)` with respect to `σ` equals `fisherD 1 2 μ σ δ n`. -/
theorem hasDerivAt_div_Z_ddelta_sigma (μ σ δ : ℝ) (n : ℕ) :
    HasDerivAt (fun s ↦ (n : ℝ) / partitionZ μ s δ * dZdDelta μ s δ) (fisherD 1 2 μ σ δ n) σ := by
  simpa [fisherD_def] using hasDerivAt_div_Z_mul_dZ_core
    (hasDerivAt_partitionZ_sigma μ σ δ) (hasDerivAt_dZdDelta_sigma μ σ δ) (partitionZ_pos μ σ δ) n

/-- Derivative of `(n / Z_δ) * (∂Z_δ / ∂δ)` with respect to `δ` equals `fisherD 2 2 μ σ δ n`. -/
theorem hasDerivAt_div_Z_ddelta_delta (μ σ δ : ℝ) (n : ℕ) :
    HasDerivAt (fun d ↦ (n : ℝ) / partitionZ μ σ d * dZdDelta μ σ d) (fisherD 2 2 μ σ δ n) δ := by
  simpa [fisherD_def] using hasDerivAt_div_Z_mul_dZ_core
    (hasDerivAt_partitionZ_delta μ σ δ) (hasDerivAt_dZdDelta_delta μ σ δ) (partitionZ_pos μ σ δ) n

/-- Printed gradient vector of `partitionZ` using `dZdSigmaPrinted` and `dZdDeltaPrinted`. -/
@[expose] def dZVecPrinted (μ σ δ : ℝ) : Fin 3 → ℝ :=
  ![dZdMu μ σ δ, dZdSigmaPrinted μ σ δ, dZdDeltaPrinted μ σ δ]

@[simp] theorem dZVecPrinted_zero (μ σ δ : ℝ) : dZVecPrinted μ σ δ 0 = dZdMu μ σ δ := rfl
@[simp] theorem dZVecPrinted_one (μ σ δ : ℝ) :
    dZVecPrinted μ σ δ 1 = dZdSigmaPrinted μ σ δ := rfl
@[simp] theorem dZVecPrinted_two (μ σ δ : ℝ) :
    dZVecPrinted μ σ δ 2 = dZdDeltaPrinted μ σ δ := rfl

/-- Printed Hessian matrix of `partitionZ` using the printed second-order partial formulas. -/
@[expose] def d2ZMatPrinted (μ σ δ : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  ![![d2ZdMu2 μ σ δ, d2ZdMuSigma μ σ δ, d2ZdMuDeltaPrinted μ σ δ],
    ![d2ZdMuSigma μ σ δ, d2ZdSigma2Printed μ σ δ, d2ZdSigmaDeltaPrinted μ σ δ],
    ![d2ZdMuDeltaPrinted μ σ δ, d2ZdSigmaDeltaPrinted μ σ δ, d2ZdDelta2Printed μ σ δ]]

@[simp] theorem d2ZMatPrinted_11 (μ σ δ : ℝ) :
    d2ZMatPrinted μ σ δ 1 1 = d2ZdSigma2Printed μ σ δ := rfl

/-- Printed `D_{u,v}(Θ; n)` obtained by substituting the printed `∂Z_δ` and `∂²Z_δ` formulas. -/
@[expose] def fisherDPrinted (u v : Fin 3) (μ σ δ : ℝ) (n : ℕ) : ℝ :=
  (n : ℝ) / partitionZ μ σ δ *
    (d2ZMatPrinted μ σ δ u v -
      (1 / partitionZ μ σ δ) * dZVecPrinted μ σ δ u * dZVecPrinted μ σ δ v)

theorem fisherDPrinted_def (u v : Fin 3) (μ σ δ : ℝ) (n : ℕ) :
    fisherDPrinted u v μ σ δ n =
      (n : ℝ) / partitionZ μ σ δ *
        (d2ZMatPrinted μ σ δ u v -
          (1 / partitionZ μ σ δ) * dZVecPrinted μ σ δ u * dZVecPrinted μ σ δ v) := rfl

/-- Counterexample showing `fisherDPrinted 0 1 0 1 2 1 ≠ fisherD 0 1 0 1 2 1`. -/
theorem fisherDPrinted_01_ne :
    fisherDPrinted 0 1 0 1 2 1 ≠ fisherD 0 1 0 1 2 1 := by
  simp only [fisherDPrinted_def, fisherD_def, d2ZMatPrinted, d2ZMat, dZVecPrinted, dZVec,
    Matrix.cons_val_zero, Matrix.cons_val_one, Nat.cast_one]
  have hZ : 0 < partitionZ 0 1 2 := partitionZ_pos 0 1 2
  have hmu : 0 < dZdMu 0 1 2 := by
    rw [dZdMu_def]; linarith [Real.one_half_lt_eulerMascheroniConstant]
  have hsub : dZdSigmaPrinted 0 1 2 < dZdSigma 0 1 2 := by
    linarith [dZdSigmaPrinted_sub 0 1 2, sq_pos_of_pos Real.pi_pos]
  have hdiff := mul_lt_mul_of_pos_left hsub (mul_pos (one_div_pos.mpr hZ) hmu)
  exact (mul_lt_mul_of_pos_left (sub_lt_sub_left hdiff _) (one_div_pos.mpr hZ)).ne'

/-- Counterexample showing `fisherDPrinted 0 2 0 1 0 1 ≠ fisherD 0 2 0 1 0 1`. -/
theorem fisherDPrinted_02_ne :
    fisherDPrinted 0 2 0 1 0 1 ≠ fisherD 0 2 0 1 0 1 := by
  simp [fisherDPrinted_def, fisherD_def, d2ZMatPrinted, d2ZMat, dZVecPrinted, dZVec,
    d2ZdMuDeltaPrinted_def, d2ZdMuDelta_def, dZdMu_delta_zero]

/-- Counterexample showing `fisherDPrinted 1 1 0 1 2 1 ≠ fisherD 1 1 0 1 2 1`. -/
theorem fisherDPrinted_11_ne :
    fisherDPrinted 1 1 0 1 2 1 ≠ fisherD 1 1 0 1 2 1 := by
  simp only [fisherDPrinted_def, fisherD_def, d2ZMatPrinted_11, d2ZMat_11, dZVecPrinted_one,
    dZVec_one, Nat.cast_one]
  have hZ : 0 < partitionZ 0 1 2 := partitionZ_pos 0 1 2
  have hg1 := Real.one_half_lt_eulerMascheroniConstant
  have hg2 := Real.eulerMascheroniConstant_lt_two_thirds
  have hp1 := Real.pi_gt_d2
  have hp2 := Real.pi_lt_d2
  have hp2_lo : (9.85 : ℝ) < Real.pi ^ 2 := by nlinarith
  have hp2_hi : Real.pi ^ 2 < 9.93 := by nlinarith
  let γ := Real.eulerMascheroniConstant
  let Z := partitionZ 0 1 2
  have hZeq : Z = 1 + 4 * Real.pi ^ 2 / 6 + (2 * γ - 1) ^ 2 := by
    simp only [Z, partitionZ_def, γ]; ring
  have htrue : Z * d2ZdSigma2 0 1 2 < dZdSigma 0 1 2 * dZdSigma 0 1 2 := by
    rw [hZeq, d2ZdSigma2_def, dZdSigma_def]
    change (1 + 4 * Real.pi ^ 2 / 6 + (2 * γ - 1) ^ 2) *
        (2 ^ 2 * Real.pi ^ 2 / 3 + 2 * 2 ^ 2 * γ ^ 2) <
      (1 * 2 ^ 2 * Real.pi ^ 2 / 3 + 2 * 2 * γ * (2 * (0 + 1 * γ) - 1)) *
        (1 * 2 ^ 2 * Real.pi ^ 2 / 3 + 2 * 2 * γ * (2 * (0 + 1 * γ) - 1))
    nlinarith [sq_nonneg γ]
  have hpr : dZdSigmaPrinted 0 1 2 * dZdSigmaPrinted 0 1 2 < Z * d2ZdSigma2Printed 0 1 2 := by
    rw [hZeq, d2ZdSigma2Printed_def, dZdSigmaPrinted_def, ← sub_pos]
    have hdiff :
        (1 + 4 * Real.pi ^ 2 / 6 + (2 * γ - 1) ^ 2) *
            (2 * Real.pi ^ 2 / 3 + 2 * 2 ^ 2 * γ ^ 2) -
          (1 * 2 * Real.pi ^ 2 / 3 + 2 * 2 * γ * (2 * (0 + 1 * γ) - 1)) *
            (1 * 2 * Real.pi ^ 2 / 3 + 2 * 2 * γ * (2 * (0 + 1 * γ) - 1)) =
          (2 / 3 * Real.pi ^ 2) * (2 + 4 * γ - 4 * γ ^ 2) +
            8 * γ ^ 2 * (1 - (2 * γ - 1) ^ 2) := by ring
    rw [hdiff]
    have ha : 0 < 2 + 4 * γ - 4 * γ ^ 2 := by nlinarith
    have hb : 0 < 1 - (2 * γ - 1) ^ 2 := by nlinarith
    have h1 : 0 < (2 / 3 * Real.pi ^ 2) * (2 + 4 * γ - 4 * γ ^ 2) := by positivity
    have h2 : 0 < 8 * γ ^ 2 * (1 - (2 * γ - 1) ^ 2) := by
      have hg_pos : 0 < γ := by linarith
      positivity
    linarith
  have h1 : 1 / Z * (d2ZdSigma2 0 1 2 - 1 / Z * dZdSigma 0 1 2 * dZdSigma 0 1 2) < 0 := by
    refine mul_neg_of_pos_of_neg (one_div_pos.mpr hZ) ?_
    rw [show 1 / Z * dZdSigma 0 1 2 * dZdSigma 0 1 2 =
        (dZdSigma 0 1 2 * dZdSigma 0 1 2) / Z by ring, sub_lt_zero, lt_div_iff₀ hZ, mul_comm _ Z]
    exact htrue
  have h2 : 0 < 1 / Z * (d2ZdSigma2Printed 0 1 2 -
      1 / Z * dZdSigmaPrinted 0 1 2 * dZdSigmaPrinted 0 1 2) := by
    refine mul_pos (one_div_pos.mpr hZ) ?_
    rw [show 1 / Z * dZdSigmaPrinted 0 1 2 * dZdSigmaPrinted 0 1 2 =
        (dZdSigmaPrinted 0 1 2 * dZdSigmaPrinted 0 1 2) / Z by ring, sub_pos,
      div_lt_iff₀ hZ, mul_comm _ Z]
    exact hpr
  exact (h1.trans h2).ne'

/-- Counterexample showing `fisherDPrinted 1 2 0 1 0 1 ≠ fisherD 1 2 0 1 0 1`. -/
theorem fisherDPrinted_12_ne :
    fisherDPrinted 1 2 0 1 0 1 ≠ fisherD 1 2 0 1 0 1 := by
  simp only [fisherDPrinted_def, fisherD_def, d2ZMatPrinted, d2ZMat, dZVecPrinted, dZVec,
    Matrix.cons_val_one, Matrix.cons_val_zero, Matrix.cons_val_two, Matrix.tail_cons,
    Matrix.head_cons, Nat.cast_one, dZdSigmaPrinted_def, dZdSigma_delta_zero, mul_zero,
    zero_mul, sub_zero, d2ZdSigmaDeltaPrinted_def, d2ZdSigmaDelta_def, partitionZ_delta_zero]
  intro h
  linarith [sq_pos_of_pos Real.pi_pos, Real.one_half_lt_eulerMascheroniConstant]

/-- Counterexample showing `fisherDPrinted 2 2 0 2 0 1 ≠ fisherD 2 2 0 2 0 1`. -/
theorem fisherDPrinted_22_ne :
    fisherDPrinted 2 2 0 2 0 1 ≠ fisherD 2 2 0 2 0 1 := by
  simp only [fisherDPrinted_def, fisherD_def, d2ZMatPrinted, d2ZMat, dZVecPrinted, dZVec,
    Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, Nat.cast_one,
    d2ZdDelta2Printed_def, d2ZdDelta2_def, dZdDeltaPrinted_def, dZdDelta_delta_zero,
    partitionZ_delta_zero]
  intro h
  linarith [sq_pos_of_pos Real.pi_pos]

/-! ### Auxiliary functions `F₁`–`F₄` and second-order derivatives of `bgLogLik` -/

/-- Auxiliary function `F₁(x; μ, σ) = exp(-((x - μ) / σ))`. -/
@[expose] def bgF1 (μ σ x : ℝ) : ℝ := Real.exp (-((x - μ) / σ))

/-- Auxiliary function `F₂(x; μ, σ) = (1 - (x - μ) / σ) exp(-((x - μ) / σ))`. -/
@[expose] def bgF2 (μ σ x : ℝ) : ℝ := (1 - (x - μ) / σ) * Real.exp (-((x - μ) / σ))

/-- Auxiliary function `F₃(x; μ, σ) = (x - μ)(2 - (2 - (x - μ) / σ) exp(-((x - μ) / σ)))`. -/
@[expose] def bgF3 (μ σ x : ℝ) : ℝ :=
  (x - μ) * (2 - (2 - (x - μ) / σ) * Real.exp (-((x - μ) / σ)))

/-- Auxiliary function `F₄(x; δ) = x²((1 - δx)² - 1) / ((1 - δx)² + 1)²`. -/
@[expose] def bgF4 (δ x : ℝ) : ℝ :=
  x ^ 2 * ((1 - δ * x) ^ 2 - 1) / ((1 - δ * x) ^ 2 + 1) ^ 2

theorem bgF1_def (μ σ x : ℝ) : bgF1 μ σ x = Real.exp (-((x - μ) / σ)) := rfl
theorem bgF2_def (μ σ x : ℝ) :
    bgF2 μ σ x = (1 - (x - μ) / σ) * Real.exp (-((x - μ) / σ)) := rfl
theorem bgF3_def (μ σ x : ℝ) :
    bgF3 μ σ x = (x - μ) * (2 - (2 - (x - μ) / σ) * Real.exp (-((x - μ) / σ))) := rfl
theorem bgF4_def (δ x : ℝ) :
    bgF4 δ x = x ^ 2 * ((1 - δ * x) ^ 2 - 1) / ((1 - δ * x) ^ 2 + 1) ^ 2 := rfl

/-- Second-order log-likelihood derivative `∂²ℓ / ∂μ²` at `(n, x)` and `(μ, σ, δ)`. -/
@[expose] def d2BgLogLikMu2 (n : ℕ) (x : Fin n → ℝ) (μ σ δ : ℝ) : ℝ :=
  -fisherD 0 0 μ σ δ n - (1 / σ ^ 2) * ∑ i : Fin n, bgF1 μ σ (x i)

/-- Second-order log-likelihood derivative `∂²ℓ / ∂σ²` at `(n, x)` and `(μ, σ, δ)`. -/
@[expose] def d2BgLogLikSigma2 (n : ℕ) (x : Fin n → ℝ) (μ σ δ : ℝ) : ℝ :=
  -fisherD 1 1 μ σ δ n + (n : ℝ) / σ ^ 2 - (1 / σ ^ 3) * ∑ i : Fin n, bgF3 μ σ (x i)

/-- Second-order log-likelihood derivative `∂²ℓ / ∂δ²` at `(n, x)` and `(μ, σ, δ)`. -/
@[expose] def d2BgLogLikDelta2 (n : ℕ) (x : Fin n → ℝ) (μ σ δ : ℝ) : ℝ :=
  -fisherD 2 2 μ σ δ n - 2 * ∑ i : Fin n, bgF4 δ (x i)

/-- Mixed second-order log-likelihood derivative `∂²ℓ / ∂μ∂σ` at `(n, x)` and `(μ, σ, δ)`. -/
@[expose] def d2BgLogLikMuSigma (n : ℕ) (x : Fin n → ℝ) (μ σ δ : ℝ) : ℝ :=
  -fisherD 0 1 μ σ δ n - (n : ℝ) / σ ^ 2 + (1 / σ ^ 2) * ∑ i : Fin n, bgF2 μ σ (x i)

/-- Mixed second-order log-likelihood derivative `∂²ℓ / ∂μ∂δ` at `(n, x)` and `(μ, σ, δ)`. -/
@[expose] def d2BgLogLikMuDelta (n : ℕ) (_x : Fin n → ℝ) (μ σ δ : ℝ) : ℝ :=
  -fisherD 0 2 μ σ δ n

/-- Mixed second-order log-likelihood derivative `∂²ℓ / ∂σ∂δ` at `(n, x)` and `(μ, σ, δ)`. -/
@[expose] def d2BgLogLikSigmaDelta (n : ℕ) (_x : Fin n → ℝ) (μ σ δ : ℝ) : ℝ :=
  -fisherD 1 2 μ σ δ n

theorem d2BgLogLikMu2_def (n : ℕ) (x : Fin n → ℝ) (μ σ δ : ℝ) :
    d2BgLogLikMu2 n x μ σ δ =
      -fisherD 0 0 μ σ δ n - (1 / σ ^ 2) * ∑ i : Fin n, bgF1 μ σ (x i) := rfl
theorem d2BgLogLikSigma2_def (n : ℕ) (x : Fin n → ℝ) (μ σ δ : ℝ) :
    d2BgLogLikSigma2 n x μ σ δ =
      -fisherD 1 1 μ σ δ n + (n : ℝ) / σ ^ 2 - (1 / σ ^ 3) * ∑ i : Fin n, bgF3 μ σ (x i) := rfl
theorem d2BgLogLikDelta2_def (n : ℕ) (x : Fin n → ℝ) (μ σ δ : ℝ) :
    d2BgLogLikDelta2 n x μ σ δ = -fisherD 2 2 μ σ δ n - 2 * ∑ i : Fin n, bgF4 δ (x i) := rfl
theorem d2BgLogLikMuSigma_def (n : ℕ) (x : Fin n → ℝ) (μ σ δ : ℝ) :
    d2BgLogLikMuSigma n x μ σ δ =
      -fisherD 0 1 μ σ δ n - (n : ℝ) / σ ^ 2 + (1 / σ ^ 2) * ∑ i : Fin n, bgF2 μ σ (x i) := rfl
theorem d2BgLogLikMuDelta_def (n : ℕ) (x : Fin n → ℝ) (μ σ δ : ℝ) :
    d2BgLogLikMuDelta n x μ σ δ = -fisherD 0 2 μ σ δ n := rfl
theorem d2BgLogLikSigmaDelta_def (n : ℕ) (x : Fin n → ℝ) (μ σ δ : ℝ) :
    d2BgLogLikSigmaDelta n x μ σ δ = -fisherD 1 2 μ σ δ n := rfl

/-- Hessian matrix of `bgLogLik n x` with respect to `(μ, σ, δ)`. -/
@[expose] def bgHessian (n : ℕ) (x : Fin n → ℝ) (μ σ δ : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  ![![d2BgLogLikMu2 n x μ σ δ, d2BgLogLikMuSigma n x μ σ δ, d2BgLogLikMuDelta n x μ σ δ],
    ![d2BgLogLikMuSigma n x μ σ δ, d2BgLogLikSigma2 n x μ σ δ, d2BgLogLikSigmaDelta n x μ σ δ],
    ![d2BgLogLikMuDelta n x μ σ δ, d2BgLogLikSigmaDelta n x μ σ δ, d2BgLogLikDelta2 n x μ σ δ]]

@[simp] theorem bgHessian_00 (n : ℕ) (x : Fin n → ℝ) (μ σ δ : ℝ) :
    bgHessian n x μ σ δ 0 0 = d2BgLogLikMu2 n x μ σ δ := rfl
@[simp] theorem bgHessian_01 (n : ℕ) (x : Fin n → ℝ) (μ σ δ : ℝ) :
    bgHessian n x μ σ δ 0 1 = d2BgLogLikMuSigma n x μ σ δ := rfl
@[simp] theorem bgHessian_02 (n : ℕ) (x : Fin n → ℝ) (μ σ δ : ℝ) :
    bgHessian n x μ σ δ 0 2 = d2BgLogLikMuDelta n x μ σ δ := rfl
@[simp] theorem bgHessian_10 (n : ℕ) (x : Fin n → ℝ) (μ σ δ : ℝ) :
    bgHessian n x μ σ δ 1 0 = d2BgLogLikMuSigma n x μ σ δ := rfl
@[simp] theorem bgHessian_11 (n : ℕ) (x : Fin n → ℝ) (μ σ δ : ℝ) :
    bgHessian n x μ σ δ 1 1 = d2BgLogLikSigma2 n x μ σ δ := rfl
@[simp] theorem bgHessian_12 (n : ℕ) (x : Fin n → ℝ) (μ σ δ : ℝ) :
    bgHessian n x μ σ δ 1 2 = d2BgLogLikSigmaDelta n x μ σ δ := rfl
@[simp] theorem bgHessian_20 (n : ℕ) (x : Fin n → ℝ) (μ σ δ : ℝ) :
    bgHessian n x μ σ δ 2 0 = d2BgLogLikMuDelta n x μ σ δ := rfl
@[simp] theorem bgHessian_21 (n : ℕ) (x : Fin n → ℝ) (μ σ δ : ℝ) :
    bgHessian n x μ σ δ 2 1 = d2BgLogLikSigmaDelta n x μ σ δ := rfl
@[simp] theorem bgHessian_22 (n : ℕ) (x : Fin n → ℝ) (μ σ δ : ℝ) :
    bgHessian n x μ σ δ 2 2 = d2BgLogLikDelta2 n x μ σ δ := rfl

/-- Symmetry of the log-likelihood Hessian matrix `bgHessian n x μ σ δ`. -/
theorem bgHessian_isSymm (n : ℕ) (x : Fin n → ℝ) (μ σ δ : ℝ) :
    (bgHessian n x μ σ δ).IsSymm := by
  ext i j; fin_cases i <;> fin_cases j <;> rfl

/-- Derivative of `scoreMu` with respect to `μ` equals `d2BgLogLikMu2`. -/
theorem hasDerivAt_scoreMu_mu (n : ℕ) (x : Fin n → ℝ) (μ σ δ : ℝ) :
    HasDerivAt (fun m ↦ scoreMu n x m σ δ) (d2BgLogLikMu2 n x μ σ δ) μ := by
  have h1 := (hasDerivAt_div_Z_dmu_mu μ σ δ n).fun_neg
  have hterm (i : Fin n) (_ : i ∈ Finset.univ) :
      HasDerivAt (fun m ↦ Real.exp (-((x i - m) / σ))) ((1 / σ) * bgF1 μ σ (x i)) μ :=
    ((Real.hasDerivAt_exp _).comp μ (hasDerivAt_neg_u_mu (x i) μ σ)).congr_deriv
      (by rw [bgF1_def]; ring)
  refine (((h1.add_const ((n : ℝ) / σ)).fun_sub
    ((HasDerivAt.fun_sum hterm).const_mul (1 / σ))).congr_of_eventuallyEq
    (Eventually.of_forall fun m ↦ by rw [scoreMu_def]; ring)).congr_deriv ?_
  simp only [← Finset.mul_sum, d2BgLogLikMu2_def]; ring

/-- For `0 < σ`, derivative of `scoreMu` with respect to `σ` equals `d2BgLogLikMuSigma`. -/
theorem hasDerivAt_scoreMu_sigma {σ : ℝ} (hσ : 0 < σ) (n : ℕ) (x : Fin n → ℝ) (μ δ : ℝ) :
    HasDerivAt (fun s ↦ scoreMu n x μ s δ) (d2BgLogLikMuSigma n x μ σ δ) σ := by
  have h1 := (hasDerivAt_div_Z_dmu_sigma μ σ δ n).fun_neg
  have h2 := (hasDerivAt_inv hσ.ne').const_mul (n : ℝ)
  have hterm (i : Fin n) (_ : i ∈ Finset.univ) :
      HasDerivAt (fun s ↦ s⁻¹ * Real.exp (-((x i - μ) / s)))
        (-(1 / σ ^ 2) * bgF2 μ σ (x i)) σ := by
    have hinv := hasDerivAt_inv hσ.ne'
    have hexp := (Real.hasDerivAt_exp _).comp σ (hasDerivAt_neg_u_sigma hσ (x i) μ)
    refine (hinv.fun_mul hexp).congr_deriv ?_
    dsimp only [Function.comp_apply]; rw [bgF2_def]; field_simp [hσ.ne']; ring
  refine (((h1.fun_add h2).fun_sub (HasDerivAt.fun_sum hterm)).congr_of_eventuallyEq
    (Eventually.of_forall fun s ↦ by
      simp only [scoreMu_def, div_eq_mul_inv, one_mul, Finset.mul_sum]; ring)).congr_deriv ?_
  simp only [← Finset.mul_sum, d2BgLogLikMuSigma_def, fisherD_symm 1 0]; ring

/-- Derivative of `scoreMu` with respect to `δ` equals `d2BgLogLikMuDelta`. -/
theorem hasDerivAt_scoreMu_delta (n : ℕ) (x : Fin n → ℝ) (μ σ δ : ℝ) :
    HasDerivAt (fun d ↦ scoreMu n x μ σ d) (d2BgLogLikMuDelta n x μ σ δ) δ := by
  have h1 := (hasDerivAt_div_Z_dmu_delta μ σ δ n).fun_neg
  refine (((h1.add_const ((n : ℝ) / σ)).sub_const
    ((1 / σ) * ∑ i : Fin n, Real.exp (-((x i - μ) / σ)))).congr_of_eventuallyEq
    (Eventually.of_forall fun d ↦ by rw [scoreMu_def]; ring)).congr_deriv ?_
  rw [d2BgLogLikMuDelta_def, fisherD_symm 2 0]

/-- For `0 < σ`, derivative of `scoreSigma` with respect to `μ` equals `d2BgLogLikMuSigma`. -/
theorem hasDerivAt_scoreSigma_mu {σ : ℝ} (hσ : 0 < σ) (n : ℕ) (x : Fin n → ℝ) (μ δ : ℝ) :
    HasDerivAt (fun m ↦ scoreSigma n x m σ δ) (d2BgLogLikMuSigma n x μ σ δ) μ := by
  have h1 := (hasDerivAt_div_Z_dsigma_mu μ σ δ n).fun_neg
  have hterm (i : Fin n) (_ : i ∈ Finset.univ) :
      HasDerivAt (fun m ↦ (x i - m) * (1 - Real.exp (-((x i - m) / σ))))
        (bgF2 μ σ (x i) - 1) μ := by
    have hxm : HasDerivAt (fun m ↦ x i - m) (-1) μ := by
      simpa using (hasDerivAt_const μ (x i)).fun_sub (hasDerivAt_id' μ)
    have hexp := (hasDerivAt_const μ (1 : ℝ)).fun_sub
      ((Real.hasDerivAt_exp _).comp μ (hasDerivAt_neg_u_mu (x i) μ σ))
    refine (hxm.fun_mul hexp).congr_deriv ?_
    dsimp only [Function.comp_apply]; rw [bgF2_def]; field_simp [hσ.ne']; ring
  refine (((h1.sub_const ((n : ℝ) / σ)).fun_add
    ((HasDerivAt.fun_sum hterm).const_mul (1 / σ ^ 2))).congr_of_eventuallyEq
    (Eventually.of_forall fun m ↦ by rw [scoreSigma_def]; ring)).congr_deriv ?_
  simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_fin, nsmul_eq_mul, mul_one,
    d2BgLogLikMuSigma_def]
  ring

/-- For `0 < σ`, derivative of `scoreSigma` with respect to `σ` equals `d2BgLogLikSigma2`. -/
theorem hasDerivAt_scoreSigma_sigma {σ : ℝ} (hσ : 0 < σ) (n : ℕ) (x : Fin n → ℝ) (μ δ : ℝ) :
    HasDerivAt (fun s ↦ scoreSigma n x μ s δ) (d2BgLogLikSigma2 n x μ σ δ) σ := by
  have h1 := (hasDerivAt_div_Z_dsigma_sigma μ σ δ n).fun_neg
  have h2 := (hasDerivAt_inv hσ.ne').const_mul (n : ℝ)
  have hterm (i : Fin n) (_ : i ∈ Finset.univ) :
      HasDerivAt (fun s ↦ s⁻¹ ^ 2 * ((x i - μ) * (1 - Real.exp (-((x i - μ) / s)))))
        (-(1 / σ ^ 3) * bgF3 μ σ (x i)) σ := by
    have hinv2 := (hasDerivAt_inv hσ.ne').fun_pow 2
    have hfac := ((hasDerivAt_const σ (1 : ℝ)).fun_sub
      ((Real.hasDerivAt_exp _).comp σ (hasDerivAt_neg_u_sigma hσ (x i) μ))).const_mul (x i - μ)
    refine (hinv2.fun_mul hfac).congr_deriv ?_
    dsimp only [Function.comp_apply]; rw [bgF3_def]; norm_num; field_simp [hσ.ne']; ring
  refine (((h1.fun_sub h2).fun_add (HasDerivAt.fun_sum hterm)).congr_of_eventuallyEq
    (Eventually.of_forall fun s ↦ by
      dsimp only
      rw [scoreSigma_def, Finset.mul_sum, show (1 : ℝ) / s ^ 2 = s⁻¹ ^ 2 by rw [one_div, inv_pow],
        div_eq_mul_inv (n : ℝ) s, neg_div, neg_mul])).congr_deriv ?_
  simp only [← Finset.mul_sum, d2BgLogLikSigma2_def]; ring

/-- Derivative of `scoreSigma` with respect to `δ` equals `d2BgLogLikSigmaDelta`. -/
theorem hasDerivAt_scoreSigma_delta (n : ℕ) (x : Fin n → ℝ) (μ σ δ : ℝ) :
    HasDerivAt (fun d ↦ scoreSigma n x μ σ d) (d2BgLogLikSigmaDelta n x μ σ δ) δ := by
  have h1 := (hasDerivAt_div_Z_dsigma_delta μ σ δ n).fun_neg
  refine (((h1.sub_const ((n : ℝ) / σ)).add_const ((1 / σ ^ 2) *
      ∑ i : Fin n, (x i - μ) * (1 - Real.exp (-((x i - μ) / σ))))).congr_of_eventuallyEq
    (Eventually.of_forall fun d ↦ by rw [scoreSigma_def]; ring)).congr_deriv ?_
  rw [d2BgLogLikSigmaDelta_def, fisherD_symm 2 1]

/-- Derivative of `scoreDelta` with respect to `μ` equals `d2BgLogLikMuDelta`. -/
theorem hasDerivAt_scoreDelta_mu (n : ℕ) (x : Fin n → ℝ) (μ σ δ : ℝ) :
    HasDerivAt (fun m ↦ scoreDelta n x m σ δ) (d2BgLogLikMuDelta n x μ σ δ) μ := by
  refine (((hasDerivAt_div_Z_ddelta_mu μ σ δ n).fun_neg.sub_const
    (2 * ∑ i : Fin n, x i * (1 - δ * x i) / ((1 - δ * x i) ^ 2 + 1))).congr_of_eventuallyEq
    (Eventually.of_forall fun m ↦ by rw [scoreDelta_def]; ring)).congr_deriv rfl

/-- Derivative of `scoreDelta` with respect to `σ` equals `d2BgLogLikSigmaDelta`. -/
theorem hasDerivAt_scoreDelta_sigma (n : ℕ) (x : Fin n → ℝ) (μ σ δ : ℝ) :
    HasDerivAt (fun s ↦ scoreDelta n x μ s δ) (d2BgLogLikSigmaDelta n x μ σ δ) σ := by
  refine (((hasDerivAt_div_Z_ddelta_sigma μ σ δ n).fun_neg.sub_const
    (2 * ∑ i : Fin n, x i * (1 - δ * x i) / ((1 - δ * x i) ^ 2 + 1))).congr_of_eventuallyEq
    (Eventually.of_forall fun s ↦ by rw [scoreDelta_def]; ring)).congr_deriv rfl

/-- Derivative of `scoreDelta` with respect to `δ` equals `d2BgLogLikDelta2`. -/
theorem hasDerivAt_scoreDelta_delta (n : ℕ) (x : Fin n → ℝ) (μ σ δ : ℝ) :
    HasDerivAt (fun d ↦ scoreDelta n x μ σ d) (d2BgLogLikDelta2 n x μ σ δ) δ := by
  have h1 := (hasDerivAt_div_Z_ddelta_delta μ σ δ n).fun_neg
  have hterm (i : Fin n) (_ : i ∈ Finset.univ) :
      HasDerivAt (fun d ↦ x i * (1 - d * x i) / ((1 - d * x i) ^ 2 + 1)) (bgF4 δ (x i)) δ := by
    have hlin : HasDerivAt (fun d ↦ 1 - d * x i) (-x i) δ := by
      simpa using (hasDerivAt_const δ (1 : ℝ)).fun_sub ((hasDerivAt_id' δ).mul_const (x i))
    have hden : HasDerivAt (fun d ↦ (1 - d * x i) ^ 2 + 1) (2 * (1 - δ * x i) * (-x i)) δ := by
      simpa using (hlin.fun_pow 2).add_const 1
    refine ((hlin.const_mul (x i)).fun_div hden
      (by positivity : (1 - δ * x i) ^ 2 + 1 ≠ 0)).congr_deriv ?_
    rw [bgF4_def]; ring
  refine ((h1.fun_sub ((HasDerivAt.fun_sum hterm).const_mul 2)).congr_of_eventuallyEq
    (Eventually.of_forall fun d ↦ by rw [scoreDelta_def]; ring)).congr_deriv rfl

/-- Printed `∂²ℓ / ∂σ²` expression carrying `+ (1 / σ^3) ∑ F₃` instead of `-`. -/
@[expose] def d2BgLogLikSigma2Printed (n : ℕ) (x : Fin n → ℝ) (μ σ δ : ℝ) : ℝ :=
  -fisherD 1 1 μ σ δ n + (n : ℝ) / σ ^ 2 + (1 / σ ^ 3) * ∑ i : Fin n, bgF3 μ σ (x i)

/-- Strict inequality separating `d2BgLogLikSigma2Printed` from the true `σ`-derivative of
`scoreSigma` at `(n = 1, x = (1), μ = 0, σ = 1, δ = 0)`. -/
theorem d2BgLogLikSigma2Printed_gt_deriv :
    deriv (fun s ↦ scoreSigma 1 (fun _ ↦ 1) 0 s 0) 1 <
      d2BgLogLikSigma2Printed 1 (fun _ ↦ 1) 0 1 0 := by
  rw [(hasDerivAt_scoreSigma_sigma zero_lt_one 1 (fun _ ↦ 1) 0 0).deriv,
    d2BgLogLikSigma2Printed, d2BgLogLikSigma2_def]
  simp only [Nat.cast_one, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton,
    bgF3_def, sub_zero, div_one, one_pow, one_mul]
  linarith [Real.exp_lt_one_iff.mpr (by norm_num : (-1 : ℝ) < 0)]

/-- Counterexample showing `d2BgLogLikSigma2Printed` differs from the true second derivative of
`bgLogLik` with respect to `σ` at `(n = 1, x = (1), μ = 0, σ = 1, δ = 0)`. -/
theorem d2BgLogLikSigma2Printed_ne_deriv :
    d2BgLogLikSigma2Printed 1 (fun _ ↦ 1) 0 1 0 ≠
      deriv (fun s ↦ scoreSigma 1 (fun _ ↦ 1) 0 s 0) 1 :=
  d2BgLogLikSigma2Printed_gt_deriv.ne'

end Papers.arxiv_2106_10398
end

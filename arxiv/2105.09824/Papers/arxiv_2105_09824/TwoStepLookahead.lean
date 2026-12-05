module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: S. Ashwin Renganathan, Jeffrey Larson,
   Stefan M. Wild, "Lookahead Acquisition Functions for Finite-Horizon Time-Dependent Bayesian
   Optimization and Application to Quantum Optimal Control", arXiv:2105.09824 (v1),
   https://arxiv.org/abs/2105.09824. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2105_09824.GaussianProcess
public import PaperLib.Analysis.ODE.ParametricLinear
public import PaperLib.Optimization.Minimax.DanskinEnvelope
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.MeasureTheory.Constructions.Pi


/-!
# Two-Step Lookahead Acquisition Functions, `2LEY` Gradient Calculus, and One-Shot Optimization

This module formalizes Section 3 and the one-shot optimization equivalence in Section 5.4 of
Renganathan, Larson, and Wild (`arXiv:2105.09824v1`):

1. **Two-step lookahead acquisition function (``, ``,
   ``)**:
   $\alpha_2(\mathbf{x}, t_{n+1}) = \mathbb{E}_n\bigl[\sup_{\tilde{\mathbf{x}} \in \mathcal{X}}
   \upsilon_{n,1}(\tilde{\mathbf{x}}, T; \boldsymbol{\omega}) \mid \mathcal{D}_{n,1}\bigr]$,
   its identification with the $r = 0$ ($m = 2$) base case of `mStepLookaheadAcq`, and its integral
   representation against the predictive Gaussian density $p(y_{n+1} \mid \mathcal{D}_n)$.
2. **Concrete two-step lookahead acquisitions (``, ``)**:
   `acq2LEY`, `acq2LEI`, `acq2LPI`, and `acq2LUCB`, with exact reductions of their inner
   target-horizon value functions to `gpPosteriorMean₀`, `myopicEI`, `myopicPI`, and `myopicUCB`.
3. **Monte Carlo acquisition and gradient estimators (``,
   ``, ``, ``)**:
   $N$-sample estimators `mcTwoStepLookaheadAcq` and `mcTwoStepLookaheadGrad`, with genuine
   $N$-draw unbiasedness for any $N$ standard normal draws (including i.i.d. draws on the product
   Gaussian space $\mathbb{R}^N$).
4. **Analytical gradient of $\mu_{n,1}^*$ (``), envelope theorems, and
   counterexample**:
   unconditional differentiation of $\mu^*(s) = \mathbf{k}(s)^\top \mathbf{K}(s)^{-1} \mathbf{y}$
   via `Matrix.hasFDerivAt_inv_of_isUnit` yielding the repaired `-`-sign formula, a strengthened
   counterexample on a genuine 2-point squared-exponential GP showing the repaired formula is the
   exact derivative and the literal `+`-sign formula in equation (3.9) (`main.tex`, line 776) is
   not, an interior critical-point envelope theorem, and the general boundary-valid Danskin
   envelope theorem via `Optimization.hasFDerivAt_sSup_of_isMaxOn`.
5. **One-shot fantasy optimization equivalence (Section 5.4, Algorithm 2 ``)**:
   joint maximization of `oneShotLookaheadObj` over $\mathcal{X} \times \mathcal{X}^N$ implies both
   outer maximization of `mcTwoStepLookaheadAcq` and inner maximization of every fantasy value
   function, yielding the exact existential equivalence `exists_isMaxOn_oneShotLookaheadObj_iff`.

## Source correspondence

* ``, ``, ``, ``,
  ``, `` in
  `main.tex` (`arXiv:2105.09824v1`):
  `maxHorizonValue`, `twoStepLookaheadAcq`, `mStepLookaheadAcq_zero_eq_twoStepLookaheadAcq`,
  `twoStepLookaheadAcq_eq_integral_gaussianPDFReal`, `mcTwoStepLookaheadAcq`,
  `mcTwoStepLookaheadGrad`, `integral_mcTwoStepLookaheadAcq_eq`,
  `integral_mcTwoStepLookaheadAcq_pi_gaussianReal`.
* ``, ``, ``, ``,
  ``, ``, `` in
  `main.tex` (`arXiv:2105.09824v1`):
  `acq2LEY`, `acq2LEI`, `acq2LPI`, `acq2LUCB`, `bilinearInvForm`, `repairedBilinearInvDeriv`,
  `paperLiteralBilinearInvDeriv`, `hasDerivAt_bilinearInvForm`,
  `exists_gp_2LEY_grad_plus_sign_counterexample`, `hasDerivAt_envelope_critical_point`,
  `hasFDerivAt_maxHorizonValue_of_isMaxOn`, `oneShotLookaheadObj`,
  `isMaxOn_oneShotLookaheadObj_imp`, `exists_isMaxOn_oneShotLookaheadObj_iff`.
-/

public section

namespace Papers.arxiv_2105_09824

open Filter MeasureTheory Matrix ProbabilityTheory Set
open scoped Topology Real Matrix

/-! ### 1. Generalized Two-Step Lookahead Acquisition Function -/

section TwoStepDefs

variable {E τ : Type*} {n : ℕ}

/-- Target-horizon maximum value function
$\nu(y_{n+1}) = \sup_{\tilde{\mathbf{x}} \in \mathcal{X}}
\upsilon_{n,1}(\tilde{\mathbf{x}}, T \mid \mathcal{D}_n \cup \{(\mathbf{x}, t_{n+1}), y_{n+1}\})$
after augmenting $\mathcal{D}_n$ with a simulated observation $y_{n+1}$ at $(\mathbf{x}, t_{n+1})$
(``). -/
noncomputable def maxHorizonValue
    (k : (E × τ) → (E × τ) → ℝ) (X : Set E) (T : τ) (σNoise : ℝ) (h : ℝ → ℝ)
    (z : Fin n → E × τ) (y : Fin n → ℝ) (x : E) (tNext : τ) (yNext : ℝ) : ℝ :=
  sSup ((fun xT ↦
    gpValueFunction k (appendObsPoint z (x, tNext)) (appendObsVal y yNext) σNoise h (xT, T)) '' X)

/-- Unfolding equation for `maxHorizonValue`. -/
lemma maxHorizonValue_def
    (k : (E × τ) → (E × τ) → ℝ) (X : Set E) (T : τ) (σNoise : ℝ) (h : ℝ → ℝ)
    (z : Fin n → E × τ) (y : Fin n → ℝ) (x : E) (tNext : τ) (yNext : ℝ) :
    maxHorizonValue k X T σNoise h z y x tNext yNext =
      sSup ((fun xT ↦
        gpValueFunction k (appendObsPoint z (x, tNext)) (appendObsVal y yNext)
          σNoise h (xT, T)) '' X) := by
  rfl

/-- Generalized two-step lookahead acquisition function
$\alpha_2(\mathbf{x}, t_{n+1}) = \mathbb{E}_n\bigl[\sup_{\tilde{\mathbf{x}} \in \mathcal{X}}
\upsilon_{n,1}(\tilde{\mathbf{x}}, T) \mid \mathcal{D}_{n,1}\bigr]$ (``,
``). -/
noncomputable def twoStepLookaheadAcq
    (k : (E × τ) → (E × τ) → ℝ) (X : Set E) (T : τ) (σNoise : ℝ) (h : ℝ → ℝ)
    (z : Fin n → E × τ) (y : Fin n → ℝ) (x : E) (tNext : τ) : ℝ :=
  let μ := gpPosteriorMean₀ k z y σNoise (x, tNext)
  let σ := gpPosteriorStd₀ k z σNoise (x, tNext)
  ∫ γ : ℝ, maxHorizonValue k X T σNoise h z y x tNext (μ + σ * γ) * gaussianPDFReal 0 1 γ

/-- Unfolding equation for `twoStepLookaheadAcq`. -/
lemma twoStepLookaheadAcq_def
    (k : (E × τ) → (E × τ) → ℝ) (X : Set E) (T : τ) (σNoise : ℝ) (h : ℝ → ℝ)
    (z : Fin n → E × τ) (y : Fin n → ℝ) (x : E) (tNext : τ) :
    twoStepLookaheadAcq k X T σNoise h z y x tNext =
      ∫ γ : ℝ,
        maxHorizonValue k X T σNoise h z y x tNext
          (gpPosteriorMean₀ k z y σNoise (x, tNext) +
            gpPosteriorStd₀ k z σNoise (x, tNext) * γ) *
          gaussianPDFReal 0 1 γ := by
  rfl

/-- The $r = 0$ ($m = 2$) base case of the recursive $m$-step lookahead operator
`mStepLookaheadAcq` coincides identically with `twoStepLookaheadAcq`. -/
theorem mStepLookaheadAcq_zero_eq_twoStepLookaheadAcq [MeasureSpace E]
    (k : (E × τ) → (E × τ) → ℝ) (X : Set E) (T : τ) (σNoise : ℝ) (h : ℝ → ℝ)
    (policy : ∀ {m : ℕ}, (Fin m → E × τ) → (Fin m → ℝ) → τ → E → ℝ)
    (z : Fin n → E × τ) (y : Fin n → ℝ) (tSched : Fin 0 → τ)
    (x : E) (tNext : τ) :
    mStepLookaheadAcq k X T σNoise h policy 0 z y tSched x tNext =
      twoStepLookaheadAcq k X T σNoise h z y x tNext := by
  simp only [mStepLookaheadAcq_zero, twoStepLookaheadAcq_def, maxHorizonValue_def]

/-- When the predictive standard deviation $\sigma_n(\mathbf{x}, t_{n+1}) > 0$, the reparameterized
two-step lookahead acquisition function `` equals the integral against the
Gaussian posterior predictive density $p(y_{n+1} \mid \mathcal{D}_n) =
\mathcal{N}(y_{n+1}; \mu_n(\mathbf{x}, t_{n+1}), \sigma_n^2(\mathbf{x}, t_{n+1}))$ in
``. -/
theorem twoStepLookaheadAcq_eq_integral_gaussianPDFReal
    (k : (E × τ) → (E × τ) → ℝ) (X : Set E) (T : τ) (σNoise : ℝ) (h : ℝ → ℝ)
    (z : Fin n → E × τ) (y : Fin n → ℝ) (x : E) (tNext : τ)
    (hσ : 0 < gpPosteriorStd₀ k z σNoise (x, tNext)) :
    twoStepLookaheadAcq k X T σNoise h z y x tNext =
      ∫ yNext : ℝ,
        maxHorizonValue k X T σNoise h z y x tNext yNext *
          gaussianPDFReal (gpPosteriorMean₀ k z y σNoise (x, tNext))
            (Real.toNNReal (gpPosteriorStd₀ k z σNoise (x, tNext) ^ 2)) yNext := by
  set μ := gpPosteriorMean₀ k z y σNoise (x, tNext)
  set σ := gpPosteriorStd₀ k z σNoise (x, tNext)
  set F : ℝ → ℝ := maxHorizonValue k X T σNoise h z y x tNext
  have hσ2 : 0 ≤ σ ^ 2 := sq_nonneg σ
  have hpdf : ∀ γ : ℝ,
      σ * gaussianPDFReal μ (Real.toNNReal (σ ^ 2)) (μ + σ * γ) = gaussianPDFReal 0 1 γ := by
    intro γ
    rw [gaussianPDFReal_def, gaussianPDFReal_def]
    dsimp only
    rw [Real.coe_toNNReal _ hσ2, add_sub_cancel_left, Real.sqrt_mul (by positivity),
      Real.sqrt_sq hσ.le]
    simp only [NNReal.coe_one, mul_one, sub_zero]
    have h1 : -(σ * γ) ^ 2 / (2 * σ ^ 2) = -γ ^ 2 / 2 := by
      field_simp [hσ.ne']
    rw [h1]
    field_simp [hσ.ne']
  let g : ℝ → ℝ := fun yNext ↦ F yNext * gaussianPDFReal μ (Real.toNNReal (σ ^ 2)) yNext
  have hshift : ∫ yNext : ℝ, g yNext = ∫ u : ℝ, g (μ + u) :=
    (integral_add_left_eq_self g μ).symm
  have hscale := Measure.integral_comp_mul_left (fun u ↦ g (μ + u)) σ
  rw [abs_inv, abs_of_pos hσ, smul_eq_mul, eq_inv_mul_iff_mul_eq₀ hσ.ne',
    ← integral_const_mul] at hscale
  rw [twoStepLookaheadAcq_def]
  change (∫ γ : ℝ, F (μ + σ * γ) * gaussianPDFReal 0 1 γ) = ∫ yNext : ℝ, g yNext
  rw [hshift, ← hscale]
  refine integral_congr_ae (ae_of_all _ fun γ ↦ ?_)
  dsimp only [g]
  rw [← hpdf γ]
  ring

end TwoStepDefs

/-! ### 2. Specializations: `2LEY`, `2LEI`, `2LPI`, and `2LUCB` -/

section ConcreteTwoStepAcquisitions

variable {E τ : Type*} {n : ℕ}

/-- Two-step lookahead expected oracle value acquisition function (`2LEY`, ``),
obtained by setting the utility $h$ to the identity function $h(y) = y$. -/
noncomputable def acq2LEY
    (k : (E × τ) → (E × τ) → ℝ) (X : Set E) (T : τ) (σNoise : ℝ)
    (z : Fin n → E × τ) (y : Fin n → ℝ) (x : E) (tNext : τ) : ℝ :=
  twoStepLookaheadAcq k X T σNoise (fun yVal ↦ yVal) z y x tNext

/-- Unfolding equation for `acq2LEY`. -/
lemma acq2LEY_def
    (k : (E × τ) → (E × τ) → ℝ) (X : Set E) (T : τ) (σNoise : ℝ)
    (z : Fin n → E × τ) (y : Fin n → ℝ) (x : E) (tNext : τ) :
    acq2LEY k X T σNoise z y x tNext =
      twoStepLookaheadAcq k X T σNoise (fun yVal ↦ yVal) z y x tNext := by
  rfl

private lemma twoStepLookaheadAcq_eq_integral_of_reparam
    (k : (E × τ) → (E × τ) → ℝ) (X : Set E) (T : τ) (σNoise : ℝ)
    (h : ℝ → ℝ) (αMyopic : ℝ → ℝ → ℝ)
    (z : Fin n → E × τ) (y : Fin n → ℝ) (x : E) (tNext : τ)
    (h_eq : ∀ xT ∈ X, ∀ μT : ℝ,
      reparamValueFunction h μT
        (gpPosteriorStd₀ k (appendObsPoint z (x, tNext)) σNoise (xT, T)) =
        αMyopic μT (gpPosteriorStd₀ k (appendObsPoint z (x, tNext)) σNoise (xT, T))) :
    twoStepLookaheadAcq k X T σNoise h z y x tNext =
      ∫ γ : ℝ,
        sSup ((fun xT ↦
          αMyopic
            (gpPosteriorMean₀ k (appendObsPoint z (x, tNext))
              (appendObsVal y
                (gpPosteriorMean₀ k z y σNoise (x, tNext) +
                  gpPosteriorStd₀ k z σNoise (x, tNext) * γ)) σNoise (xT, T))
            (gpPosteriorStd₀ k (appendObsPoint z (x, tNext)) σNoise (xT, T))) '' X) *
          gaussianPDFReal 0 1 γ := by
  simp only [twoStepLookaheadAcq_def, maxHorizonValue_def, gpValueFunction_def]
  refine integral_congr_ae (ae_of_all _ fun γ ↦ ?_)
  dsimp only
  congr 2
  exact image_congr fun xT hxT ↦ h_eq xT hxT _

/-- Exact reduction of `acq2LEY` to the Gaussian expectation of the maximum updated posterior mean
$\mu_{n,1}^*(\mathbf{x}_{n+1}^t, T) = \sup_{\tilde{\mathbf{x}} \in \mathcal{X}}
\mu_{n,1}(\tilde{\mathbf{x}}, T)$ (``). -/
theorem acq2LEY_eq_integral_sup_gpPosteriorMean₀
    (k : (E × τ) → (E × τ) → ℝ) (X : Set E) (T : τ) (σNoise : ℝ)
    (z : Fin n → E × τ) (y : Fin n → ℝ) (x : E) (tNext : τ) :
    acq2LEY k X T σNoise z y x tNext =
      ∫ γ : ℝ,
        sSup ((fun xT ↦
          gpPosteriorMean₀ k (appendObsPoint z (x, tNext))
            (appendObsVal y
              (gpPosteriorMean₀ k z y σNoise (x, tNext) +
                gpPosteriorStd₀ k z σNoise (x, tNext) * γ)) σNoise (xT, T)) '' X) *
          gaussianPDFReal 0 1 γ := by
  simp only [acq2LEY_def, twoStepLookaheadAcq_def, maxHorizonValue_def, gpValueFunction_def,
    reparamValueFunction_id]

/-- Two-step lookahead expected improvement acquisition function (`2LEI`, Section 3, line 801),
obtained by setting the utility $h(y; \xi) = \max(y - \xi, 0)$. -/
noncomputable def acq2LEI
    (k : (E × τ) → (E × τ) → ℝ) (X : Set E) (T : τ) (σNoise ξ : ℝ)
    (z : Fin n → E × τ) (y : Fin n → ℝ) (x : E) (tNext : τ) : ℝ :=
  twoStepLookaheadAcq k X T σNoise (fun yVal ↦ max (yVal - ξ) 0) z y x tNext

/-- Unfolding equation for `acq2LEI`. -/
lemma acq2LEI_def
    (k : (E × τ) → (E × τ) → ℝ) (X : Set E) (T : τ) (σNoise ξ : ℝ)
    (z : Fin n → E × τ) (y : Fin n → ℝ) (x : E) (tNext : τ) :
    acq2LEI k X T σNoise ξ z y x tNext =
      twoStepLookaheadAcq k X T σNoise (fun yVal ↦ max (yVal - ξ) 0) z y x tNext := by
  rfl

/-- Exact reduction of `acq2LEI` to the Gaussian expectation of the maximum target-horizon expected
improvement $\sup_{\tilde{\mathbf{x}} \in \mathcal{X}}
\alpha_{\mathrm{EI}, n, 1}(\tilde{\mathbf{x}}, T; \xi)$ (Section 3, line 800). -/
theorem acq2LEI_eq_integral_sup_myopicEI
    (k : (E × τ) → (E × τ) → ℝ) (X : Set E) (T : τ) (σNoise ξ : ℝ)
    (z : Fin n → E × τ) (y : Fin n → ℝ) (x : E) (tNext : τ) :
    acq2LEI k X T σNoise ξ z y x tNext =
      ∫ γ : ℝ,
        sSup ((fun xT ↦
          myopicEI
            (gpPosteriorMean₀ k (appendObsPoint z (x, tNext))
              (appendObsVal y
                (gpPosteriorMean₀ k z y σNoise (x, tNext) +
                  gpPosteriorStd₀ k z σNoise (x, tNext) * γ)) σNoise (xT, T))
            (gpPosteriorStd₀ k (appendObsPoint z (x, tNext)) σNoise (xT, T))
            ξ) '' X) *
          gaussianPDFReal 0 1 γ :=
  twoStepLookaheadAcq_eq_integral_of_reparam k X T σNoise _ (fun μT σT ↦ myopicEI μT σT ξ)
    z y x tNext fun xT _ μT ↦
      reparamValueFunction_ei μT (gpPosteriorStd_nonneg k _ σNoise (xT, T)) ξ

/-- Two-step lookahead probability of improvement acquisition function (`2LPI`, Section 3,
line 801), defined using the repaired indicator utility $h_{\mathrm{PI}}(y; \xi) =
\mathbf{1}_{[\xi, \infty)}(y)$. -/
noncomputable def acq2LPI
    (k : (E × τ) → (E × τ) → ℝ) (X : Set E) (T : τ) (σNoise ξ : ℝ)
    (z : Fin n → E × τ) (y : Fin n → ℝ) (x : E) (tNext : τ) : ℝ :=
  twoStepLookaheadAcq k X T σNoise (indicatorImprovement ξ) z y x tNext

/-- Unfolding equation for `acq2LPI`. -/
lemma acq2LPI_def
    (k : (E × τ) → (E × τ) → ℝ) (X : Set E) (T : τ) (σNoise ξ : ℝ)
    (z : Fin n → E × τ) (y : Fin n → ℝ) (x : E) (tNext : τ) :
    acq2LPI k X T σNoise ξ z y x tNext =
      twoStepLookaheadAcq k X T σNoise (indicatorImprovement ξ) z y x tNext := by
  rfl

/-- When the one-step updated predictive standard deviation at horizon $T$ is strictly positive on
$\mathcal{X}$, `acq2LPI` reduces to the Gaussian expectation of the maximum target-horizon
probability of improvement
$\sup_{\tilde{\mathbf{x}} \in \mathcal{X}} \alpha_{\mathrm{PI}, n, 1}(\tilde{\mathbf{x}}, T; \xi)$
(Section 3, line 800). -/
theorem acq2LPI_eq_integral_sup_myopicPI
    (k : (E × τ) → (E × τ) → ℝ) (X : Set E) (T : τ) (σNoise ξ : ℝ)
    (z : Fin n → E × τ) (y : Fin n → ℝ) (x : E) (tNext : τ)
    (hσT : ∀ xT ∈ X, 0 < gpPosteriorStd₀ k (appendObsPoint z (x, tNext)) σNoise (xT, T)) :
    acq2LPI k X T σNoise ξ z y x tNext =
      ∫ γ : ℝ,
        sSup ((fun xT ↦
          myopicPI
            (gpPosteriorMean₀ k (appendObsPoint z (x, tNext))
              (appendObsVal y
                (gpPosteriorMean₀ k z y σNoise (x, tNext) +
                  gpPosteriorStd₀ k z σNoise (x, tNext) * γ)) σNoise (xT, T))
            (gpPosteriorStd₀ k (appendObsPoint z (x, tNext)) σNoise (xT, T))
            ξ) '' X) *
          gaussianPDFReal 0 1 γ :=
  twoStepLookaheadAcq_eq_integral_of_reparam k X T σNoise _ (fun μT σT ↦ myopicPI μT σT ξ)
    z y x tNext fun xT hxT μT ↦
      reparamValueFunction_indicatorPI μT (hσT xT hxT) ξ

/-- Unconditional `2LPI` reduction for `productSEKernel` whenever $\theta_{\mathbf{x}} \ne 0$,
$\theta_t \ne 0$, and $\sigma_\epsilon \ne 0$, automatically discharging strict positivity of the
updated predictive standard deviation. -/
theorem acq2LPI_productSEKernel_eq_integral_sup_myopicPI
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {θx θt σNoise : ℝ} (hθx : θx ≠ 0) (hθt : θt ≠ 0) (hσ : σNoise ≠ 0)
    (X : Set E) (T ξ : ℝ) (z : Fin n → E × ℝ) (y : Fin n → ℝ) (x : E) (tNext : ℝ) :
    acq2LPI (productSEKernel θx θt) X T σNoise ξ z y x tNext =
      ∫ γ : ℝ,
        sSup ((fun xT ↦
          myopicPI
            (gpPosteriorMean₀ (productSEKernel θx θt) (appendObsPoint z (x, tNext))
              (appendObsVal y
                (gpPosteriorMean₀ (productSEKernel θx θt) z y σNoise (x, tNext) +
                  gpPosteriorStd₀ (productSEKernel θx θt) z σNoise (x, tNext) * γ))
              σNoise (xT, T))
            (gpPosteriorStd₀ (productSEKernel θx θt) (appendObsPoint z (x, tNext)) σNoise (xT, T))
            ξ) '' X) *
          gaussianPDFReal 0 1 γ :=
  acq2LPI_eq_integral_sup_myopicPI (productSEKernel θx θt) X T σNoise ξ z y x tNext fun xT _ ↦
    gpPosteriorStd₀_productSEKernel_pos hθx hθt hσ (appendObsPoint z (x, tNext)) (xT, T)

/-- Two-step lookahead upper confidence bound acquisition function (`2LUCB`, Section 3, line 801),
with target-horizon value function $\alpha_{\mathrm{UCB}, n, 1}(\tilde{\mathbf{x}}, T) =
\mu_{n,1}(\tilde{\mathbf{x}}, T) + \beta^{1/2}\sigma_{n,1}(\tilde{\mathbf{x}}, T)$. -/
noncomputable def acq2LUCB
    (k : (E × τ) → (E × τ) → ℝ) (X : Set E) (T : τ) (σNoise β : ℝ)
    (z : Fin n → E × τ) (y : Fin n → ℝ) (x : E) (tNext : τ) : ℝ :=
  ∫ γ : ℝ,
    sSup ((fun xT ↦
      myopicUCB
        (gpPosteriorMean₀ k (appendObsPoint z (x, tNext))
          (appendObsVal y
            (gpPosteriorMean₀ k z y σNoise (x, tNext) +
              gpPosteriorStd₀ k z σNoise (x, tNext) * γ)) σNoise (xT, T))
        (gpPosteriorStd₀ k (appendObsPoint z (x, tNext)) σNoise (xT, T))
        β) '' X) *
      gaussianPDFReal 0 1 γ

/-- Unfolding equation for `acq2LUCB`. -/
lemma acq2LUCB_def
    (k : (E × τ) → (E × τ) → ℝ) (X : Set E) (T : τ) (σNoise β : ℝ)
    (z : Fin n → E × τ) (y : Fin n → ℝ) (x : E) (tNext : τ) :
    acq2LUCB k X T σNoise β z y x tNext =
      ∫ γ : ℝ,
        sSup ((fun xT ↦
          myopicUCB
            (gpPosteriorMean₀ k (appendObsPoint z (x, tNext))
              (appendObsVal y
                (gpPosteriorMean₀ k z y σNoise (x, tNext) +
                  gpPosteriorStd₀ k z σNoise (x, tNext) * γ)) σNoise (xT, T))
            (gpPosteriorStd₀ k (appendObsPoint z (x, tNext)) σNoise (xT, T))
            β) '' X) *
          gaussianPDFReal 0 1 γ := by
  rfl

/-- At confidence parameter $\beta = 0$, `acq2LUCB` reduces to `acq2LEY`. -/
@[simp, grind =]
theorem acq2LUCB_zero_beta
    (k : (E × τ) → (E × τ) → ℝ) (X : Set E) (T : τ) (σNoise : ℝ)
    (z : Fin n → E × τ) (y : Fin n → ℝ) (x : E) (tNext : τ) :
    acq2LUCB k X T σNoise 0 z y x tNext = acq2LEY k X T σNoise z y x tNext := by
  rw [acq2LUCB_def, acq2LEY_eq_integral_sup_gpPosteriorMean₀]
  simp [myopicUCB_def]

end ConcreteTwoStepAcquisitions

/-! ### 3. Monte Carlo Acquisition and Gradient Estimators -/

section MonteCarloEstimators

variable {E τ : Type*} {n N : ℕ}

/-- $N$-sample Monte Carlo approximation of the two-step lookahead acquisition function
$\hat{\alpha}_2(\mathbf{x}, t_{n+1}) = \frac{1}{N} \sum_{j=1}^N
\sup_{\tilde{\mathbf{x}} \in \mathcal{X}} \upsilon_{n,1}^{T, j}$ given $N$ simulated observations
$y_{n+1}^1, \dots, y_{n+1}^N$ (``). -/
noncomputable def mcTwoStepLookaheadAcq
    (k : (E × τ) → (E × τ) → ℝ) (X : Set E) (T : τ) (σNoise : ℝ) (h : ℝ → ℝ)
    (z : Fin n → E × τ) (y : Fin n → ℝ) (x : E) (tNext : τ)
    (ySamples : Fin N → ℝ) : ℝ :=
  (N : ℝ)⁻¹ * ∑ j : Fin N, maxHorizonValue k X T σNoise h z y x tNext (ySamples j)

/-- Unfolding equation for `mcTwoStepLookaheadAcq`. -/
lemma mcTwoStepLookaheadAcq_def
    (k : (E × τ) → (E × τ) → ℝ) (X : Set E) (T : τ) (σNoise : ℝ) (h : ℝ → ℝ)
    (z : Fin n → E × τ) (y : Fin n → ℝ) (x : E) (tNext : τ)
    (ySamples : Fin N → ℝ) :
    mcTwoStepLookaheadAcq k X T σNoise h z y x tNext ySamples =
      (N : ℝ)⁻¹ * ∑ j : Fin N, maxHorizonValue k X T σNoise h z y x tNext (ySamples j) := by
  rfl

/-- $N$-sample Monte Carlo gradient estimator
$\tilde{\nabla}_{\mathbf{x}}\alpha_2(\mathbf{x}, t_{n+1}) = \frac{1}{N} \sum_{i=1}^N d\nu^i$
in a normed vector space $F$ (``, ``). -/
noncomputable def mcTwoStepLookaheadGrad {F : Type*} [AddCommMonoid F] [Module ℝ F]
    (dν : Fin N → F) : F :=
  (N : ℝ)⁻¹ • ∑ i : Fin N, dν i

/-- Unfolding equation for `mcTwoStepLookaheadGrad`. -/
lemma mcTwoStepLookaheadGrad_def {F : Type*} [AddCommMonoid F] [Module ℝ F]
    (dν : Fin N → F) :
    mcTwoStepLookaheadGrad dν = (N : ℝ)⁻¹ • ∑ i : Fin N, dν i := by
  rfl

private lemma integral_finset_sum_real {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (s : Finset ι) {f : ι → Ω → ℝ} (hf : ∀ i ∈ s, Integrable (f i) P) :
    (∫ ω : Ω, ∑ i ∈ s, f i ω ∂P) = ∑ i ∈ s, ∫ ω : Ω, f i ω ∂P := by
  classical
  suffices h : Integrable (fun ω ↦ ∑ i ∈ s, f i ω) P ∧
      (∫ ω : Ω, ∑ i ∈ s, f i ω ∂P) = ∑ i ∈ s, ∫ ω : Ω, f i ω ∂P from h.2
  induction s using Finset.induction_on with
  | empty => exact ⟨integrable_zero _ _ _, by simp⟩
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    have ha_int : Integrable (f a) P := hf a (Finset.mem_insert_self a s)
    obtain ⟨hs_int, hs_eq⟩ := ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    exact ⟨ha_int.add hs_int, by rw [integral_add ha_int hs_int, hs_eq]⟩

/-- Genuine $N$-sample unbiasedness of the Monte Carlo two-step lookahead estimator
(``, ``): for any probability space $(\Omega, P)$ and any
$N \ge 1$ standard normal reparameterization draws $\gamma_1, \dots, \gamma_N : \Omega \to
\mathbb{R}$ (with marginal law $\mathcal{N}(0, 1)$), the expectation of
$\hat{\alpha}_2(\mathbf{x}, t_{n+1}; (\mu_n + \sigma_n \gamma_j)_{j=1}^N)$ equals the exact
two-step lookahead acquisition value $\alpha_2(\mathbf{x}, t_{n+1})$. -/
theorem integral_mcTwoStepLookaheadAcq_eq
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (k : (E × τ) → (E × τ) → ℝ) (X : Set E) (T : τ) (σNoise : ℝ) (h : ℝ → ℝ)
    (z : Fin n → E × τ) (y : Fin n → ℝ) (x : E) (tNext : τ)
    (hN : N ≠ 0)
    (γSamples : Fin N → Ω → ℝ)
    (hmeas : ∀ j : Fin N, AEMeasurable (γSamples j) P)
    (hlaw : ∀ j : Fin N, P.map (γSamples j) = gaussianReal 0 1)
    (hint : Integrable
      (fun γ : ℝ ↦
        maxHorizonValue k X T σNoise h z y x tNext
          (gpPosteriorMean₀ k z y σNoise (x, tNext) +
            gpPosteriorStd₀ k z σNoise (x, tNext) * γ))
      (gaussianReal 0 1)) :
    (∫ ω : Ω,
      mcTwoStepLookaheadAcq k X T σNoise h z y x tNext
        (fun j ↦
          gpPosteriorMean₀ k z y σNoise (x, tNext) +
            gpPosteriorStd₀ k z σNoise (x, tNext) * γSamples j ω) ∂P) =
      twoStepLookaheadAcq k X T σNoise h z y x tNext := by
  set F : ℝ → ℝ := fun γ ↦
    maxHorizonValue k X T σNoise h z y x tNext
      (gpPosteriorMean₀ k z y σNoise (x, tNext) +
        gpPosteriorStd₀ k z σNoise (x, tNext) * γ)
  have hterm_int : ∀ j : Fin N, Integrable (fun ω : Ω ↦ F (γSamples j ω)) P := by
    intro j
    have hint_map : Integrable F (P.map (γSamples j)) := by
      rwa [hlaw j]
    exact hint_map.comp_aemeasurable (hmeas j)
  have hterm_eq : ∀ j : Fin N,
      (∫ ω : Ω, F (γSamples j ω) ∂P) = twoStepLookaheadAcq k X T σNoise h z y x tNext := by
    intro j
    have hmap : ∫ γ : ℝ, F γ ∂(P.map (γSamples j)) = ∫ ω : Ω, F (γSamples j ω) ∂P :=
      integral_map (hmeas j) (by rw [hlaw j]; exact hint.aestronglyMeasurable)
    rw [← hmap, hlaw j, integral_gaussianReal_eq_integral_smul one_ne_zero, twoStepLookaheadAcq_def]
    refine integral_congr_ae (ae_of_all _ fun γ ↦ ?_)
    simp [F, smul_eq_mul, mul_comm]
  simp only [mcTwoStepLookaheadAcq_def]
  rw [integral_const_mul, integral_finset_sum_real Finset.univ (fun j _ ↦ hterm_int j)]
  simp_rw [hterm_eq]
  have hN' : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN
  simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_assoc,
    inv_mul_cancel₀ hN']

/-- Concrete i.i.d. product-measure specialization of `integral_mcTwoStepLookaheadAcq_eq` on
$(\mathbb{R}^N, \mathcal{N}(0, 1)^{\otimes N})$ (``, ``). -/
theorem integral_mcTwoStepLookaheadAcq_pi_gaussianReal
    (k : (E × τ) → (E × τ) → ℝ) (X : Set E) (T : τ) (σNoise : ℝ) (h : ℝ → ℝ)
    (z : Fin n → E × τ) (y : Fin n → ℝ) (x : E) (tNext : τ)
    (hN : N ≠ 0)
    (hint : Integrable
      (fun γ : ℝ ↦
        maxHorizonValue k X T σNoise h z y x tNext
          (gpPosteriorMean₀ k z y σNoise (x, tNext) +
            gpPosteriorStd₀ k z σNoise (x, tNext) * γ))
      (gaussianReal 0 1)) :
    (∫ γVec : Fin N → ℝ,
      mcTwoStepLookaheadAcq k X T σNoise h z y x tNext
        (fun j ↦
          gpPosteriorMean₀ k z y σNoise (x, tNext) +
            gpPosteriorStd₀ k z σNoise (x, tNext) * γVec j)
        ∂Measure.pi (fun _ : Fin N ↦ gaussianReal 0 1)) =
      twoStepLookaheadAcq k X T σNoise h z y x tNext :=
  integral_mcTwoStepLookaheadAcq_eq k X T σNoise h z y x tNext hN
    (fun j (γVec : Fin N → ℝ) ↦ γVec j)
    (fun j ↦ (measurable_pi_apply j).aemeasurable)
    (fun j ↦ (measurePreserving_eval (fun _ : Fin N ↦ gaussianReal 0 1) j).map_eq)
    hint

end MonteCarloEstimators

/-! ### 4. Analytical Gradient of $\mu_{n,1}^*$, Envelope Theorems, and Counterexample -/

section GradientAndEnvelope

variable {m : Type*} [Fintype m]

/-- Parameterized bilinear-inverse posterior mean form
$\mu^*(s) = \mathbf{k}(s)^\top \mathbf{K}(s)^{-1} \mathbf{y}$ representing
$\mu_{n,1}^*(\mathbf{x}_{n+1}^t, T) = \mathbf{k}_{n+1}^\top \mathbf{K}_{n+1}^{-1}
[\mathbf{y}_n^\top, y_{n+1}]^\top$ along a differentiable coordinate or directional ray
$s \in \mathbb{R}$ (``). -/
noncomputable def bilinearInvForm [DecidableEq m]
    (kVec : ℝ → m → ℝ) (KMat : ℝ → Matrix m m ℝ) (yVec : m → ℝ) (s : ℝ) : ℝ :=
  dotProduct (kVec s) ((KMat s)⁻¹ *ᵥ yVec)

/-- Unfolding equation for `bilinearInvForm`. -/
lemma bilinearInvForm_def [DecidableEq m]
    (kVec : ℝ → m → ℝ) (KMat : ℝ → Matrix m m ℝ) (yVec : m → ℝ) (s : ℝ) :
    bilinearInvForm kVec KMat yVec s = dotProduct (kVec s) ((KMat s)⁻¹ *ᵥ yVec) := by
  rfl

/-- Repaired derivative formula for $\mu_{n,1}^*(\mathbf{x}_{n+1}^t, T) =
\mathbf{k}_{n+1}^\top \mathbf{K}_{n+1}^{-1} \mathbf{y}_{n+1}$ (``):
$$\frac{\partial \mu_{n,1}^*}{\partial s} =
\frac{\partial \mathbf{k}_{n+1}^\top}{\partial s} \mathbf{K}_{n+1}^{-1} \mathbf{y}_{n+1} -
\mathbf{k}_{n+1}^\top \mathbf{K}_{n+1}^{-1} \frac{\partial \mathbf{K}_{n+1}}{\partial s}
\mathbf{K}_{n+1}^{-1} \mathbf{y}_{n+1}.$$ -/
noncomputable def repairedBilinearInvDeriv [DecidableEq m]
    (k₀ k' : m → ℝ) (K₀ K' : Matrix m m ℝ) (yVec : m → ℝ) : ℝ :=
  dotProduct k' (K₀⁻¹ *ᵥ yVec) -
    dotProduct k₀ (K₀⁻¹ *ᵥ (K' *ᵥ (K₀⁻¹ *ᵥ yVec)))

/-- Unfolding equation for `repairedBilinearInvDeriv`. -/
lemma repairedBilinearInvDeriv_def [DecidableEq m]
    (k₀ k' : m → ℝ) (K₀ K' : Matrix m m ℝ) (yVec : m → ℝ) :
    repairedBilinearInvDeriv k₀ k' K₀ K' yVec =
      dotProduct k' (K₀⁻¹ *ᵥ yVec) -
        dotProduct k₀ (K₀⁻¹ *ᵥ (K' *ᵥ (K₀⁻¹ *ᵥ yVec))) := by
  rfl

/-- Literal `+`-sign formula from equation (3.9) (``, line 776 of `main.tex`
in `arXiv:2105.09824v1`), applied to the observation vector $\mathbf{y}_{n+1}$:
$$\frac{\partial \mathbf{k}_{n+1}^\top}{\partial s} \mathbf{K}_{n+1}^{-1} \mathbf{y}_{n+1} +
\mathbf{k}_{n+1}^\top \mathbf{K}_{n+1}^{-1} \frac{\partial \mathbf{K}_{n+1}}{\partial s}
\mathbf{K}_{n+1}^{-1} \mathbf{y}_{n+1}.$$ -/
noncomputable def paperLiteralBilinearInvDeriv [DecidableEq m]
    (k₀ k' : m → ℝ) (K₀ K' : Matrix m m ℝ) (yVec : m → ℝ) : ℝ :=
  dotProduct k' (K₀⁻¹ *ᵥ yVec) +
    dotProduct k₀ (K₀⁻¹ *ᵥ (K' *ᵥ (K₀⁻¹ *ᵥ yVec)))

/-- Unfolding equation for `paperLiteralBilinearInvDeriv`. -/
lemma paperLiteralBilinearInvDeriv_def [DecidableEq m]
    (k₀ k' : m → ℝ) (K₀ K' : Matrix m m ℝ) (yVec : m → ℝ) :
    paperLiteralBilinearInvDeriv k₀ k' K₀ K' yVec =
      dotProduct k' (K₀⁻¹ *ᵥ yVec) +
        dotProduct k₀ (K₀⁻¹ *ᵥ (K' *ᵥ (K₀⁻¹ *ᵥ yVec))) := by
  rfl

/-- Exact difference between the literal `+`-sign formula in equation (3.9) and the repaired
derivative formula: they agree if and only if
$\mathbf{k}_0^\top \mathbf{K}_0^{-1} \mathbf{K}' \mathbf{K}_0^{-1} \mathbf{y} = 0$. -/
theorem paperLiteralBilinearInvDeriv_sub_repairedBilinearInvDeriv [DecidableEq m]
    (k₀ k' : m → ℝ) (K₀ K' : Matrix m m ℝ) (yVec : m → ℝ) :
    paperLiteralBilinearInvDeriv k₀ k' K₀ K' yVec -
        repairedBilinearInvDeriv k₀ k' K₀ K' yVec =
      2 * dotProduct k₀ (K₀⁻¹ *ᵥ (K' *ᵥ (K₀⁻¹ *ᵥ yVec))) := by
  rw [paperLiteralBilinearInvDeriv_def, repairedBilinearInvDeriv_def]
  ring

private lemma hasDerivAt_dotProduct_vec
    {u v : ℝ → m → ℝ} {u' v' : m → ℝ} {s₀ : ℝ}
    (hu : ∀ i : m, HasDerivAt (fun s ↦ u s i) (u' i) s₀)
    (hv : ∀ i : m, HasDerivAt (fun s ↦ v s i) (v' i) s₀) :
    HasDerivAt (fun s ↦ dotProduct (u s) (v s))
      (dotProduct u' (v s₀) + dotProduct (u s₀) v') s₀ := by
  simp only [dotProduct]
  have hsum : HasDerivAt (fun s ↦ ∑ i : m, u s i * v s i)
      (∑ i : m, (u' i * v s₀ i + u s₀ i * v' i)) s₀ :=
    HasDerivAt.fun_sum fun i _ ↦ (hu i).mul (hv i)
  rw [Finset.sum_add_distrib] at hsum
  exact hsum

open scoped Matrix.Norms.Operator in
private lemma hasDerivAt_matrix_inv_mulVec [DecidableEq m]
    {KMat : ℝ → Matrix m m ℝ} {K' : Matrix m m ℝ} (yVec : m → ℝ) {s₀ : ℝ}
    (hK₀ : IsUnit (KMat s₀).det)
    (hK : ∀ i j : m, HasDerivAt (fun s ↦ KMat s i j) (K' i j) s₀) (i : m) :
    HasDerivAt (fun s ↦ ((KMat s)⁻¹ *ᵥ yVec) i)
      (-((KMat s₀)⁻¹ *ᵥ (K' *ᵥ ((KMat s₀)⁻¹ *ᵥ yVec))) i) s₀ := by
  let _ : TopologicalSpace (Matrix m m ℝ) :=
    Matrix.linftyOpNormedAddCommGroup.toUniformSpace.toTopologicalSpace
  let Eij : m → m → Matrix m m ℝ := fun p q ↦
    Matrix.of fun a b ↦ if a = p ∧ b = q then (1 : ℝ) else 0
  have hdecomp : ∀ A : Matrix m m ℝ, A = ∑ p : m, ∑ q : m, A p q • Eij p q := by
    intro A
    ext a b
    simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Eij, Matrix.of_apply]
    rw [Finset.sum_eq_single a]
    · rw [Finset.sum_eq_single b]
      · simp
      · intro q _ hqb
        simp [hqb.symm]
      · intro hb
        exact absurd (Finset.mem_univ b) hb
    · intro p _ hpa
      refine Finset.sum_eq_zero fun q _ ↦ ?_
      simp [hpa.symm]
    · intro ha
      exact absurd (Finset.mem_univ a) ha
  have hK_mat : HasDerivAt KMat K' s₀ := by
    have hsum : HasDerivAt
        (fun s ↦ ∑ p : m, ∑ q : m, KMat s p q • Eij p q)
        (∑ p : m, ∑ q : m, K' p q • Eij p q) s₀ :=
      HasDerivAt.fun_sum fun p _ ↦ HasDerivAt.fun_sum fun q _ ↦ (hK p q).smul_const (Eij p q)
    have hfun : (fun s ↦ ∑ p : m, ∑ q : m, KMat s p q • Eij p q) = KMat :=
      funext fun s ↦ (hdecomp (KMat s)).symm
    rw [hfun, ← hdecomp K'] at hsum
    exact hsum
  have hK_unit : IsUnit (KMat s₀) := (Matrix.isUnit_iff_isUnit_det _).mpr hK₀
  have hinv := (Matrix.hasFDerivAt_inv_of_isUnit hK_unit).comp_hasDerivAt s₀ hK_mat
  let L : Matrix m m ℝ →ₗ[ℝ] ℝ :=
    { toFun := fun A ↦ (A *ᵥ yVec) i
      map_add' := fun A B ↦ by simp [Matrix.add_mulVec]
      map_smul' := fun c A ↦ by simp [Matrix.smul_mulVec] }
  let Lc : Matrix m m ℝ →L[ℝ] ℝ :=
    L.mkContinuous ‖yVec‖ fun A ↦ by
      have h1 : ‖(A *ᵥ yVec) i‖ ≤ ‖A *ᵥ yVec‖ := norm_le_pi_norm (A *ᵥ yVec) i
      have h2 : ‖A *ᵥ yVec‖ ≤ ‖A‖ * ‖yVec‖ := Matrix.linfty_opNorm_mulVec A yVec
      have h3 : ‖A‖ * ‖yVec‖ = ‖yVec‖ * ‖A‖ := mul_comm _ _
      exact (h1.trans h2).trans_eq h3
  have hL := Lc.hasFDerivAt.comp_hasDerivAt s₀ hinv
  refine hL.congr_deriv ?_
  change ((-((KMat s₀)⁻¹ * K' * (KMat s₀)⁻¹)) *ᵥ yVec) i =
    -((KMat s₀)⁻¹ *ᵥ (K' *ᵥ ((KMat s₀)⁻¹ *ᵥ yVec))) i
  rw [Matrix.neg_mulVec, Pi.neg_apply, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]

/-- Exact differentiation of the bilinear-inverse posterior mean form
$\mu^*(s) = \mathbf{k}(s)^\top \mathbf{K}(s)^{-1} \mathbf{y}$ (repaired ``):
assuming only invertibility $\det \mathbf{K}(s_0) \ne 0$ and entrywise differentiability of
$\mathbf{k}(s)$ and $\mathbf{K}(s)$ at $s_0$, the matrix inverse derivative
$\frac{d}{ds} \mathbf{K}(s)^{-1} = -\mathbf{K}(s_0)^{-1} \mathbf{K}' \mathbf{K}(s_0)^{-1}$ is
deduced directly via `Matrix.hasFDerivAt_inv_of_isUnit`, yielding `repairedBilinearInvDeriv`. -/
theorem hasDerivAt_bilinearInvForm [DecidableEq m]
    {kVec : ℝ → m → ℝ} {k' : m → ℝ}
    {KMat : ℝ → Matrix m m ℝ} {K' : Matrix m m ℝ}
    (yVec : m → ℝ) {s₀ : ℝ}
    (hK₀ : IsUnit (KMat s₀).det)
    (hk : ∀ i : m, HasDerivAt (fun s ↦ kVec s i) (k' i) s₀)
    (hK : ∀ i j : m, HasDerivAt (fun s ↦ KMat s i j) (K' i j) s₀) :
    HasDerivAt (bilinearInvForm kVec KMat yVec)
      (repairedBilinearInvDeriv (kVec s₀) k' (KMat s₀) K' yVec) s₀ := by
  have hw := hasDerivAt_matrix_inv_mulVec yVec hK₀ hK
  have hprod := hasDerivAt_dotProduct_vec hk hw
  have hneg : dotProduct (kVec s₀) (fun i ↦ -((KMat s₀)⁻¹ *ᵥ (K' *ᵥ ((KMat s₀)⁻¹ *ᵥ yVec))) i) =
      -dotProduct (kVec s₀) ((KMat s₀)⁻¹ *ᵥ (K' *ᵥ ((KMat s₀)⁻¹ *ᵥ yVec))) :=
    dotProduct_neg _ _
  rw [hneg, ← sub_eq_add_neg, ← repairedBilinearInvDeriv_def] at hprod
  exact hprod

/-- Explicit 1D scalar realization ($m = \mathrm{Fin}\,1$) of `hasDerivAt_bilinearInvForm`:
for differentiable scalar kernel $k(s)$ and covariance $K(s) \ne 0$,
$\frac{d}{ds}\bigl(k(s) K(s)^{-1} y\bigr) = k'(s_0) K(s_0)^{-1} y -
k(s_0) K(s_0)^{-1} K'(s_0) K(s_0)^{-1} y$. -/
theorem hasDerivAt_scalar_bilinearInv
    {kFun KFun : ℝ → ℝ} {k' K' : ℝ} (yVal : ℝ) {s₀ : ℝ}
    (hK₀ : KFun s₀ ≠ 0)
    (hk : HasDerivAt kFun k' s₀) (hK : HasDerivAt KFun K' s₀) :
    HasDerivAt (fun s ↦ kFun s * (KFun s)⁻¹ * yVal)
      (k' * (KFun s₀)⁻¹ * yVal -
        kFun s₀ * (KFun s₀)⁻¹ * K' * (KFun s₀)⁻¹ * yVal) s₀ := by
  have hinv : HasDerivAt (fun s ↦ (KFun s)⁻¹) (-K' / KFun s₀ ^ 2) s₀ :=
    hK.inv hK₀
  have hmul : HasDerivAt (fun s ↦ (kFun s * (KFun s)⁻¹) * yVal)
      ((k' * (KFun s₀)⁻¹ + kFun s₀ * (-K' / KFun s₀ ^ 2)) * yVal) s₀ :=
    (hk.mul hinv).mul_const yVal
  refine hmul.congr_deriv ?_
  field_simp [hK₀]
  ring

private lemma hasDerivAt_temporalSEKernel_zero_one :
    HasDerivAt (fun s : ℝ ↦ temporalSEKernel 1 0 s) (-Real.exp (-1 / 2)) 1 := by
  have h_inner : HasDerivAt (fun s : ℝ ↦ -(0 - s) ^ 2 / (2 * (1 : ℝ) ^ 2)) (-1) 1 := by
    have h1 :=
      (((hasDerivAt_const (1 : ℝ) (0 : ℝ)).sub (hasDerivAt_id (1 : ℝ))).pow 2).neg.div_const
        (2 * (1 : ℝ) ^ 2)
    exact h1.congr_deriv (by simp)
  have h_exp := h_inner.exp
  have hfun : (fun s : ℝ ↦ temporalSEKernel 1 0 s) =
      fun s ↦ Real.exp (-(0 - s) ^ 2 / (2 * (1 : ℝ) ^ 2)) := by
    ext s
    exact temporalSEKernel_eq_exp 1 0 s
  rw [hfun]
  refine h_exp.congr_deriv ?_
  have h_eval : -(0 - (1 : ℝ)) ^ 2 / (2 * (1 : ℝ) ^ 2) = -1 / 2 := by ring
  rw [h_eval]
  ring

private lemma hasDerivAt_temporalSEKernel_two_one :
    HasDerivAt (fun s : ℝ ↦ temporalSEKernel 1 2 s) (Real.exp (-1 / 2)) 1 := by
  have h_inner : HasDerivAt (fun s : ℝ ↦ -(2 - s) ^ 2 / (2 * (1 : ℝ) ^ 2)) 1 1 := by
    have h1 :=
      (((hasDerivAt_const (1 : ℝ) (2 : ℝ)).sub (hasDerivAt_id (1 : ℝ))).pow 2).neg.div_const
        (2 * (1 : ℝ) ^ 2)
    exact h1.congr_deriv (by norm_num)
  have h_exp := h_inner.exp
  have hfun : (fun s : ℝ ↦ temporalSEKernel 1 2 s) =
      fun s ↦ Real.exp (-(2 - s) ^ 2 / (2 * (1 : ℝ) ^ 2)) := by
    ext s
    exact temporalSEKernel_eq_exp 1 2 s
  rw [hfun]
  refine h_exp.congr_deriv ?_
  have h_eval : -(2 - (1 : ℝ)) ^ 2 / (2 * (1 : ℝ) ^ 2) = -1 / 2 := by ring
  rw [h_eval]
  ring

/-- Counterexample to the `+` sign in equation (3.9) (``, lines 772–779 of
`main.tex` in `arXiv:2105.09824v1`) on a genuine 2-observation ($n = 1, n + 1 = 2$)
squared-exponential Gaussian process with noise $\sigma_\epsilon = 1 > 0$: for the schedule
$z(s) = (0, s)$ evaluated at $s_0 = 1$ with future target horizon $T = 2$ (satisfying the standing
ordering $t_1 = 0 < t_2 = 1 < T = 2$) and observation vector $\mathbf{y}_2 = [1, 0]^\top$, the
regularized Gram matrix $\mathbf{K}_0$ is positive definite, the repaired `-`-sign formula is the
exact derivative of `bilinearInvForm` at $s_0 = 1$, and the literal `+`-sign formula from
equation (3.9) is strictly unequal to the true derivative. -/
theorem exists_gp_2LEY_grad_plus_sign_counterexample :
    ∃ (k₀ k' : Fin 2 → ℝ) (K₀ K' : Matrix (Fin 2) (Fin 2) ℝ) (yVec : Fin 2 → ℝ),
      K₀.PosDef ∧
      (∀ i, k₀ i = temporalSEKernel 1 2 (![0, 1] i)) ∧
      (∀ i, HasDerivAt (fun s ↦ temporalSEKernel 1 2 (![0, s] i)) (k' i) 1) ∧
      (∀ i j, K₀ i j = temporalSEKernel 1 (![0, 1] i) (![0, 1] j) + if i = j then 1 else 0) ∧
      (∀ i j,
        HasDerivAt
          (fun s ↦ temporalSEKernel 1 (![0, s] i) (![0, s] j) + if i = j then 1 else 0)
          (K' i j) 1) ∧
      HasDerivAt
        (bilinearInvForm (fun s i ↦ temporalSEKernel 1 2 (![0, s] i))
          (fun s ↦ Matrix.of fun i j ↦
            temporalSEKernel 1 (![0, s] i) (![0, s] j) + if i = j then 1 else 0)
          yVec)
        (repairedBilinearInvDeriv k₀ k' K₀ K' yVec) 1 ∧
      ¬ HasDerivAt
        (bilinearInvForm (fun s i ↦ temporalSEKernel 1 2 (![0, s] i))
          (fun s ↦ Matrix.of fun i j ↦
            temporalSEKernel 1 (![0, s] i) (![0, s] j) + if i = j then 1 else 0)
          yVec)
        (paperLiteralBilinearInvDeriv k₀ k' K₀ K' yVec) 1 ∧
      repairedBilinearInvDeriv k₀ k' K₀ K' yVec ≠
        paperLiteralBilinearInvDeriv k₀ k' K₀ K' yVec := by
  let e : ℝ := Real.exp (-1 / 2)
  have he_pos : 0 < e := Real.exp_pos _
  let k₀ : Fin 2 → ℝ := ![e ^ 4, e]
  let k' : Fin 2 → ℝ := ![0, e]
  let K₀ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![2, e], ![e, 2]]
  let K' : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![0, -e], ![-e, 0]]
  let yVec : Fin 2 → ℝ := ![1, 0]
  have hk₀_eq : ∀ i, k₀ i = temporalSEKernel 1 2 (![0, 1] i) := by
    intro i
    fin_cases i
    · simp only [Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero, k₀, e, temporalSEKernel_eq_exp,
        ← Real.exp_nat_mul]
      congr 1; norm_num
    · simp only [Fin.mk_one, Fin.isValue, Matrix.cons_val_one, k₀, e, temporalSEKernel_eq_exp]
      norm_num
  have hk'_eq : ∀ i, HasDerivAt (fun s ↦ temporalSEKernel 1 2 (![0, s] i)) (k' i) 1 := by
    intro i
    fin_cases i
    · simp only [Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero, k']
      exact hasDerivAt_const (1 : ℝ) (temporalSEKernel 1 2 0)
    · simp only [Fin.mk_one, Fin.isValue, Matrix.cons_val_one, k', e]
      exact hasDerivAt_temporalSEKernel_two_one
  have hK₀_eq : ∀ i j,
      K₀ i j = temporalSEKernel 1 (![0, 1] i) (![0, 1] j) + if i = j then 1 else 0 := by
    intro i j
    fin_cases i <;> fin_cases j
    · simp [K₀]
      norm_num
    · simp [K₀, e, temporalSEKernel_eq_exp]
    · simp [K₀, e, temporalSEKernel_eq_exp]
    · simp [K₀]
      norm_num
  have hK'_eq : ∀ i j,
      HasDerivAt
        (fun s ↦ temporalSEKernel 1 (![0, s] i) (![0, s] j) + if i = j then 1 else 0)
        (K' i j) 1 := by
    intro i j
    fin_cases i <;> fin_cases j
    · simp only [Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero, temporalSEKernel_eq_exp,
        sub_self, sq, mul_zero, zero_div, neg_zero, Real.exp_zero, ↓reduceIte, K', Matrix.of_apply]
      exact hasDerivAt_const (1 : ℝ) ((1 : ℝ) + 1)
    · simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
        Fin.reduceEq, ↓reduceIte, add_zero, K', Matrix.of_apply, e]
      exact hasDerivAt_temporalSEKernel_zero_one
    · simp only [Fin.mk_one, Fin.zero_eta, Fin.isValue, Matrix.cons_val_one, Matrix.cons_val_zero,
        Fin.reduceEq, ↓reduceIte, add_zero, K', Matrix.of_apply, e]
      have hsymm : (fun s : ℝ ↦ temporalSEKernel 1 s 0) = fun s ↦ temporalSEKernel 1 0 s := by
        ext s
        exact PaperLib.ProbabilityTheory.squaredExpKernel_comm 1 1 s 0
      rw [hsymm]
      exact hasDerivAt_temporalSEKernel_zero_one
    · simp only [Fin.mk_one, Fin.isValue, Matrix.cons_val_one, temporalSEKernel_eq_exp,
        sub_self, sq, mul_zero, zero_div, neg_zero, Real.exp_zero, ↓reduceIte, K', Matrix.of_apply]
      exact hasDerivAt_const (1 : ℝ) ((1 : ℝ) + 1)
  have hK₀_posDef : K₀.PosDef := by
    rw [Matrix.posDef_iff_dotProduct_mulVec]
    refine ⟨?_, ?_⟩
    · ext i j
      fin_cases i <;> fin_cases j <;> rfl
    · intro v hv
      have hv0 : v 0 ≠ 0 ∨ v 1 ≠ 0 := by
        by_contra hnot
        push Not at hnot
        apply hv
        ext i
        fin_cases i
        · exact hnot.1
        · exact hnot.2
      have hquad : star v ⬝ᵥ (K₀ *ᵥ v) =
          (v 0 + e * v 1) ^ 2 + (2 - e ^ 2) * v 1 ^ 2 + v 0 ^ 2 := by
        simp only [K₀, star_trivial, dotProduct, mulVec, Fin.sum_univ_two, Matrix.of_apply,
          Matrix.cons_val_zero, Matrix.cons_val_one]
        ring
      rw [hquad]
      have h1 : 0 ≤ (v 0 + e * v 1) ^ 2 := sq_nonneg _
      have h2 : 0 < 2 - e ^ 2 := by
        have he_lt : e < 1 := by
          dsimp [e]
          rw [Real.exp_lt_one_iff]
          norm_num
        nlinarith
      rcases hv0 with h0 | h1v
      · have h0_pos : 0 < v 0 ^ 2 := sq_pos_of_ne_zero h0
        have h1_nonneg : 0 ≤ (2 - e ^ 2) * v 1 ^ 2 := mul_nonneg h2.le (sq_nonneg _)
        linarith
      · have h1_pos : 0 < (2 - e ^ 2) * v 1 ^ 2 := mul_pos h2 (sq_pos_of_ne_zero h1v)
        have h0_nonneg : 0 ≤ v 0 ^ 2 := sq_nonneg _
        linarith
  have hdet : K₀.det = 4 - e ^ 2 := by
    rw [Matrix.det_fin_two]
    simp only [K₀, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
    ring
  have he_lt : e < 1 := by
    dsimp [e]
    rw [Real.exp_lt_one_iff]
    norm_num
  have hdet_pos : 0 < 4 - e ^ 2 := by nlinarith
  have hne : repairedBilinearInvDeriv k₀ k' K₀ K' yVec ≠
      paperLiteralBilinearInvDeriv k₀ k' K₀ K' yVec := by
    intro heq
    have hdiff := paperLiteralBilinearInvDeriv_sub_repairedBilinearInvDeriv k₀ k' K₀ K' yVec
    rw [heq, sub_self] at hdiff
    have hK₀_inv : K₀⁻¹ = (4 - e ^ 2)⁻¹ • Matrix.of ![![2, -e], ![-e, 2]] := by
      rw [Matrix.inv_def, hdet, Ring.inverse_eq_inv']
      ext i j
      fin_cases i <;> fin_cases j <;> simp [K₀, Matrix.adjugate_fin_two]
    have hterm : dotProduct k₀ (K₀⁻¹ *ᵥ (K' *ᵥ (K₀⁻¹ *ᵥ yVec))) =
        (4 - e ^ 2)⁻¹ ^ 2 * e ^ 2 * (4 * e ^ 4 - e ^ 2 - 4) := by
      rw [hK₀_inv]
      simp only [k₀, K', yVec, dotProduct, mulVec, Fin.sum_univ_two, Matrix.smul_apply,
        Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, smul_eq_mul]
      ring
    rw [hterm] at hdiff
    have hfactor_pos : 0 < (4 - e ^ 2)⁻¹ ^ 2 * e ^ 2 := by
      have hinv_pos : 0 < (4 - e ^ 2)⁻¹ := inv_pos.mpr hdet_pos
      positivity
    have he2_lt : e ^ 2 < 1 := by nlinarith
    have he4_lt : e ^ 4 < 1 := by nlinarith [sq_nonneg e]
    have hneg : 4 * e ^ 4 - e ^ 2 - 4 < 0 := by nlinarith [sq_pos_of_pos he_pos]
    have hprod_neg : (4 - e ^ 2)⁻¹ ^ 2 * e ^ 2 * (4 * e ^ 4 - e ^ 2 - 4) < 0 :=
      mul_neg_of_pos_of_neg hfactor_pos hneg
    linarith
  let kFun : ℝ → Fin 2 → ℝ := fun s i ↦ temporalSEKernel 1 2 (![0, s] i)
  let KFun : ℝ → Matrix (Fin 2) (Fin 2) ℝ := fun s ↦
    Matrix.of fun i j ↦ temporalSEKernel 1 (![0, s] i) (![0, s] j) + if i = j then 1 else 0
  have hK_at_one : KFun 1 = K₀ := by
    ext i j
    exact (hK₀_eq i j).symm
  have hk_at_one : kFun 1 = k₀ :=
    funext fun i ↦ (hk₀_eq i).symm
  have hderiv_repaired : HasDerivAt (bilinearInvForm kFun KFun yVec)
      (repairedBilinearInvDeriv k₀ k' K₀ K' yVec) 1 := by
    have hunit : IsUnit (KFun 1).det := by
      rw [hK_at_one, hdet]
      exact isUnit_iff_ne_zero.mpr hdet_pos.ne'
    have hd := hasDerivAt_bilinearInvForm (kVec := kFun) (k' := k') (KMat := KFun) (K' := K')
      yVec hunit hk'_eq hK'_eq
    rwa [hk_at_one, hK_at_one] at hd
  refine ⟨k₀, k', K₀, K', yVec, hK₀_posDef, hk₀_eq, hk'_eq, hK₀_eq, hK'_eq, hderiv_repaired, ?_,
    hne⟩
  intro hlit
  exact hne (hderiv_repaired.unique hlit)

/-- Envelope theorem for the maximized value function
$g^*(s) = \upsilon_{n,1}(x^*(s), T; s)$ along a parameter ray $s \in \mathbb{R}$:
if $(x, s) \mapsto F(x, s)$ has total Fréchet derivative $dF$ at $(x^*(s_0), s_0)$, the maximizer
trajectory $s \mapsto x^*(s)$ has derivative $x'^*$ at $s_0$, and $x^*(s_0)$ is a critical point of
$x \mapsto F(x, s_0)$ ($\partial_x F(x^*(s_0), s_0) = 0$), then the derivative of
$s \mapsto F(x^*(s), s)$ at $s_0$ equals the partial derivative $\partial_s F(x^*(s_0), s_0)$
holding $x^* = x^*(s_0)$ fixed. -/
theorem hasDerivAt_envelope_critical_point
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : E × ℝ → ℝ} {dF : E × ℝ →L[ℝ] ℝ} {xStar : ℝ → E} {xStar' : E} {s₀ : ℝ}
    (hF : HasFDerivAt F dF (xStar s₀, s₀))
    (hx : HasDerivAt xStar xStar' s₀)
    (hcrit : ∀ v : E, dF (v, 0) = 0) :
    HasDerivAt (fun s ↦ F (xStar s, s)) (dF (0, 1)) s₀ := by
  have hpair : HasDerivAt (fun s : ℝ ↦ (xStar s, s)) (xStar', (1 : ℝ)) s₀ :=
    hx.prodMk (hasDerivAt_id s₀)
  have hcomp : HasDerivAt (fun s : ℝ ↦ F (xStar s, s)) (dF (xStar', 1)) s₀ :=
    HasFDerivAt.comp_hasDerivAt (x := s₀) hF hpair
  have hsplit : (xStar', (1 : ℝ)) = (xStar', (0 : ℝ)) + ((0 : E), (1 : ℝ)) := by
    ext <;> simp
  have hval : dF (xStar', 1) = dF (0, 1) := by
    rw [hsplit, map_add, hcrit xStar', zero_add]
  rwa [hval] at hcomp

/-- General multidimensional Danskin envelope theorem for `maxHorizonValue` (valid even when the
inner maximizer $\mathbf{x}^*(\mathbf{x}_0)$ lies on the boundary of $\mathcal{X} = [0, 1]^d$,
Section 3 & Remark 4.1), instantiated from `Optimization.hasFDerivAt_sSup_of_isMaxOn`. -/
theorem hasFDerivAt_maxHorizonValue_of_isMaxOn
    {E τ : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {n : ℕ}
    (k : (E × τ) → (E × τ) → ℝ) (X : Set E) (T : τ) (σNoise : ℝ) (h : ℝ → ℝ)
    (z : Fin n → E × τ) (y : Fin n → ℝ) (tNext : τ) (yNext : ℝ)
    {dx : E → E → (E →L[ℝ] ℝ)} {xStar : E → E} {x₀ : E}
    (hmax : ∀ᶠ x in 𝓝 x₀, xStar x ∈ X ∧
      IsMaxOn (fun xT ↦
        gpValueFunction k (appendObsPoint z (x, tNext)) (appendObsVal y yNext) σNoise h (xT, T))
        X (xStar x))
    (hcont : ContinuousAt xStar x₀)
    (hdiff : ∀ᶠ p in 𝓝 (x₀, xStar x₀),
      HasFDerivAt (fun x ↦
        gpValueFunction k (appendObsPoint z (x, tNext)) (appendObsVal y yNext) σNoise h (p.2, T))
        (dx p.1 p.2) p.1)
    (hdx_cont : ContinuousAt (fun p : E × E ↦ dx p.1 p.2) (x₀, xStar x₀)) :
    HasFDerivAt (fun x ↦ maxHorizonValue k X T σNoise h z y x tNext yNext)
      (dx x₀ (xStar x₀)) x₀ :=
  Optimization.hasFDerivAt_sSup_of_isMaxOn hmax hcont hdiff hdx_cont

end GradientAndEnvelope

/-! ### 5. One-Shot Fantasy Optimization Equivalence (Section 5.4, Algorithm 2) -/

section OneShotOptimization

variable {E τ : Type*} {n N : ℕ}

/-- Deterministic one-shot fantasy lookahead objective on $\mathcal{X} \times \mathcal{X}^N$
(Section 5.4, lines 2064–2069):
$$\Phi_{\mathrm{oneShot}}(\mathbf{x}, \mathbf{x}'_1, \dots, \mathbf{x}'_N) =
\frac{1}{N} \sum_{j=1}^N \upsilon_{n,1}\bigl(\mathbf{x}'_j, T \;\big|\;
\mathcal{D}_n \cup \{(\mathbf{x}, t_{n+1}), y_{n+1}^j(\mathbf{x})\}\bigr).$$ -/
noncomputable def oneShotLookaheadObj
    (k : (E × τ) → (E × τ) → ℝ) (T : τ) (σNoise : ℝ) (h : ℝ → ℝ)
    (z : Fin n → E × τ) (y : Fin n → ℝ) (tNext : τ)
    (yFantasy : E → Fin N → ℝ)
    (x : E) (xFantasy : Fin N → E) : ℝ :=
  (N : ℝ)⁻¹ * ∑ j : Fin N,
    gpValueFunction k (appendObsPoint z (x, tNext)) (appendObsVal y (yFantasy x j))
      σNoise h (xFantasy j, T)

/-- Unfolding equation for `oneShotLookaheadObj`. -/
lemma oneShotLookaheadObj_def
    (k : (E × τ) → (E × τ) → ℝ) (T : τ) (σNoise : ℝ) (h : ℝ → ℝ)
    (z : Fin n → E × τ) (y : Fin n → ℝ) (tNext : τ)
    (yFantasy : E → Fin N → ℝ)
    (x : E) (xFantasy : Fin N → E) :
    oneShotLookaheadObj k T σNoise h z y tNext yFantasy x xFantasy =
      (N : ℝ)⁻¹ * ∑ j : Fin N,
        gpValueFunction k (appendObsPoint z (x, tNext)) (appendObsVal y (yFantasy x j))
          σNoise h (xFantasy j, T) := by
  rfl

/-- When each fantasy value function $x_T \mapsto \upsilon_{n,1}(x_T, T \mid y_{n+1}^j(x))$ is
bounded above on $\mathcal{X}$, the one-shot objective evaluated at any fantasy tuple
$\mathbf{x}' \in \mathcal{X}^N$ is bounded above by the Monte Carlo two-step lookahead acquisition
function $\hat{\alpha}_2(\mathbf{x}, t_{n+1})$. -/
theorem oneShotLookaheadObj_le_mcTwoStepLookaheadAcq
    (k : (E × τ) → (E × τ) → ℝ) (X : Set E) (T : τ) (σNoise : ℝ) (h : ℝ → ℝ)
    (z : Fin n → E × τ) (y : Fin n → ℝ) (tNext : τ)
    (yFantasy : E → Fin N → ℝ)
    {x : E} {xFantasy : Fin N → E} (hxF : ∀ j : Fin N, xFantasy j ∈ X)
    (hbdd : ∀ j : Fin N, BddAbove ((fun xT ↦
      gpValueFunction k (appendObsPoint z (x, tNext)) (appendObsVal y (yFantasy x j))
        σNoise h (xT, T)) '' X)) :
    oneShotLookaheadObj k T σNoise h z y tNext yFantasy x xFantasy ≤
      mcTwoStepLookaheadAcq k X T σNoise h z y x tNext (yFantasy x) := by
  rw [oneShotLookaheadObj_def, mcTwoStepLookaheadAcq_def]
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ ↦ ?_) (by positivity)
  rw [maxHorizonValue_def]
  exact le_csSup (hbdd j) (mem_image_of_mem _ (hxF j))

/-- If $\mathbf{x}'^*_j \in \mathcal{X}$ maximizes the $j$-th fantasy value function on
$\mathcal{X}$ for each $j \in \mathrm{Fin}\,N$, then the one-shot objective at
$(\mathbf{x}, \mathbf{x}'^*)$ equals the Monte Carlo two-step lookahead acquisition function
$\hat{\alpha}_2(\mathbf{x}, t_{n+1})$. -/
theorem oneShotLookaheadObj_eq_mcTwoStepLookaheadAcq_of_isMaxOn
    (k : (E × τ) → (E × τ) → ℝ) (X : Set E) (T : τ) (σNoise : ℝ) (h : ℝ → ℝ)
    (z : Fin n → E × τ) (y : Fin n → ℝ) (tNext : τ)
    (yFantasy : E → Fin N → ℝ)
    (x : E) {xFantasy : Fin N → E}
    (hxF : ∀ j : Fin N, xFantasy j ∈ X)
    (hmax : ∀ j : Fin N, IsMaxOn (fun xT ↦
      gpValueFunction k (appendObsPoint z (x, tNext)) (appendObsVal y (yFantasy x j))
        σNoise h (xT, T)) X (xFantasy j)) :
    oneShotLookaheadObj k T σNoise h z y tNext yFantasy x xFantasy =
      mcTwoStepLookaheadAcq k X T σNoise h z y x tNext (yFantasy x) := by
  rw [oneShotLookaheadObj_def, mcTwoStepLookaheadAcq_def]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [maxHorizonValue_def]
  let φ : E → ℝ := fun xT ↦
    gpValueFunction k (appendObsPoint z (x, tNext)) (appendObsVal y (yFantasy x j))
      σNoise h (xT, T)
  change φ (xFantasy j) = sSup (φ '' X)
  refine (IsGreatest.csSup_eq ⟨mem_image_of_mem φ (hxF j), ?_⟩).symm
  rintro _ ⟨xT, hxT, rfl⟩
  exact hmax j hxT

/-- Forward implication of one-shot fantasy optimization (Section 5.4, lines 2064–2069) without
assuming inner optimality a priori: for $N \ge 1$, if $(\mathbf{x}^*, \mathbf{x}'^*) \in
\mathcal{X} \times \mathcal{X}^N$ maximizes the one-shot objective over
$\mathcal{X} \times \mathcal{X}^N$, then every $\mathbf{x}'^*_j$ maximizes the $j$-th fantasy value
function on $\mathcal{X}$, and $\mathbf{x}^*$ maximizes $\hat{\alpha}_2$ over $\mathcal{X}$. -/
theorem isMaxOn_oneShotLookaheadObj_imp
    (k : (E × τ) → (E × τ) → ℝ) (X : Set E) (T : τ) (σNoise : ℝ) (h : ℝ → ℝ)
    (z : Fin n → E × τ) (y : Fin n → ℝ) (tNext : τ)
    (yFantasy : E → Fin N → ℝ)
    {xStar : E} {xFantasyStar : Fin N → E}
    (hN : N ≠ 0) (hxStar : xStar ∈ X) (hxFantasyStar : ∀ j : Fin N, xFantasyStar j ∈ X)
    (hAttain : ∀ x ∈ X, ∃ xF : Fin N → E, (∀ j, xF j ∈ X) ∧
      ∀ j, IsMaxOn (fun xT ↦
        gpValueFunction k (appendObsPoint z (x, tNext)) (appendObsVal y (yFantasy x j))
          σNoise h (xT, T)) X (xF j))
    (hOneShot : IsMaxOn (fun p : E × (Fin N → E) ↦
        oneShotLookaheadObj k T σNoise h z y tNext yFantasy p.1 p.2)
      (X ×ˢ {xF : Fin N → E | ∀ j, xF j ∈ X}) (xStar, xFantasyStar)) :
    (∀ j : Fin N, IsMaxOn (fun xT ↦
        gpValueFunction k (appendObsPoint z (xStar, tNext)) (appendObsVal y (yFantasy xStar j))
          σNoise h (xT, T)) X (xFantasyStar j)) ∧
      IsMaxOn (fun x ↦ mcTwoStepLookaheadAcq k X T σNoise h z y x tNext (yFantasy x))
        X xStar := by
  have hNpos : (0 : ℝ) < (N : ℝ)⁻¹ := inv_pos.mpr (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hN))
  have hInner : ∀ j : Fin N, IsMaxOn (fun xT ↦
      gpValueFunction k (appendObsPoint z (xStar, tNext)) (appendObsVal y (yFantasy xStar j))
        σNoise h (xT, T)) X (xFantasyStar j) := by
    intro j xT hxT
    classical
    let xF' : Fin N → E := Function.update xFantasyStar j xT
    have hxF'_mem : ∀ i : Fin N, xF' i ∈ X := by
      intro i
      by_cases hij : i = j
      · subst hij
        simpa [xF'] using hxT
      · simpa [xF', hij] using hxFantasyStar i
    have hle := hOneShot (show (xStar, xF') ∈ X ×ˢ {xF : Fin N → E | ∀ i, xF i ∈ X} from
      ⟨hxStar, hxF'_mem⟩)
    change oneShotLookaheadObj k T σNoise h z y tNext yFantasy xStar xF' ≤
      oneShotLookaheadObj k T σNoise h z y tNext yFantasy xStar xFantasyStar at hle
    rw [oneShotLookaheadObj_def, oneShotLookaheadObj_def] at hle
    have hsum := le_of_mul_le_mul_left hle hNpos
    let g : Fin N → ℝ := fun i ↦
      gpValueFunction k (appendObsPoint z (xStar, tNext)) (appendObsVal y (yFantasy xStar i))
        σNoise h (xFantasyStar i, T)
    let g' : Fin N → ℝ := fun i ↦
      gpValueFunction k (appendObsPoint z (xStar, tNext)) (appendObsVal y (yFantasy xStar i))
        σNoise h (xF' i, T)
    have hsum' : ∑ i : Fin N, g' i ≤ ∑ i : Fin N, g i := hsum
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j),
      ← Finset.add_sum_erase _ _ (Finset.mem_univ j)] at hsum'
    have herase : ∑ i ∈ Finset.univ.erase j, g' i = ∑ i ∈ Finset.univ.erase j, g i := by
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hij : i ≠ j := (Finset.mem_erase.mp hi).1
      simp [g, g', xF', hij]
    rw [herase] at hsum'
    have hgj : g' j ≤ g j := le_of_add_le_add_right hsum'
    simpa [g, g', xF'] using hgj
  refine ⟨hInner, fun x hx ↦ ?_⟩
  have hStarVal := oneShotLookaheadObj_eq_mcTwoStepLookaheadAcq_of_isMaxOn
    k X T σNoise h z y tNext yFantasy xStar hxFantasyStar hInner
  obtain ⟨xF, hxF_mem, hxF_max⟩ := hAttain x hx
  have hxVal := oneShotLookaheadObj_eq_mcTwoStepLookaheadAcq_of_isMaxOn
    k X T σNoise h z y tNext yFantasy x hxF_mem hxF_max
  change mcTwoStepLookaheadAcq k X T σNoise h z y x tNext (yFantasy x) ≤
    mcTwoStepLookaheadAcq k X T σNoise h z y xStar tNext (yFantasy xStar)
  rw [← hxVal, ← hStarVal]
  exact hOneShot (show (x, xF) ∈ X ×ˢ {xF : Fin N → E | ∀ i, xF i ∈ X} from ⟨hx, hxF_mem⟩)

/-- Exact existential equivalence between one-shot fantasy optimization on
$\mathcal{X} \times \mathcal{X}^N$ and Monte Carlo two-step lookahead maximization on $\mathcal{X}$
(Section 5.4, lines 2064–2069): for $N \ge 1$ and $\mathbf{x}^* \in \mathcal{X}$, $\mathbf{x}^*$
maximizes $\hat{\alpha}_2$ over $\mathcal{X}$ if and only if there exists a fantasy tuple
$\mathbf{x}'^* \in \mathcal{X}^N$ such that $(\mathbf{x}^*, \mathbf{x}'^*)$ jointly maximizes the
one-shot objective over $\mathcal{X} \times \mathcal{X}^N$. -/
theorem exists_isMaxOn_oneShotLookaheadObj_iff
    (k : (E × τ) → (E × τ) → ℝ) (X : Set E) (T : τ) (σNoise : ℝ) (h : ℝ → ℝ)
    (z : Fin n → E × τ) (y : Fin n → ℝ) (tNext : τ)
    (yFantasy : E → Fin N → ℝ)
    {xStar : E} (hN : N ≠ 0) (hxStar : xStar ∈ X)
    (hAttain : ∀ x ∈ X, ∃ xF : Fin N → E, (∀ j, xF j ∈ X) ∧
      ∀ j, IsMaxOn (fun xT ↦
        gpValueFunction k (appendObsPoint z (x, tNext)) (appendObsVal y (yFantasy x j))
          σNoise h (xT, T)) X (xF j)) :
    (∃ xFantasyStar : Fin N → E,
        (∀ j : Fin N, xFantasyStar j ∈ X) ∧
        IsMaxOn (fun p : E × (Fin N → E) ↦
            oneShotLookaheadObj k T σNoise h z y tNext yFantasy p.1 p.2)
          (X ×ˢ {xF : Fin N → E | ∀ j, xF j ∈ X}) (xStar, xFantasyStar)) ↔
      IsMaxOn (fun x ↦ mcTwoStepLookaheadAcq k X T σNoise h z y x tNext (yFantasy x))
        X xStar := by
  constructor
  · rintro ⟨xFantasyStar, hxF, hOneShot⟩
    exact (isMaxOn_oneShotLookaheadObj_imp k X T σNoise h z y tNext yFantasy
      hN hxStar hxF hAttain hOneShot).2
  · intro hMC
    obtain ⟨xFantasyStar, hxF_mem, hxF_max⟩ := hAttain xStar hxStar
    refine ⟨xFantasyStar, hxF_mem, fun p hp ↦ ?_⟩
    have hStarVal := oneShotLookaheadObj_eq_mcTwoStepLookaheadAcq_of_isMaxOn
      k X T σNoise h z y tNext yFantasy xStar hxF_mem hxF_max
    obtain ⟨xFMax, _, hxFMax_max⟩ := hAttain p.1 hp.1
    have hbdd : ∀ j : Fin N, BddAbove ((fun xT ↦
        gpValueFunction k (appendObsPoint z (p.1, tNext)) (appendObsVal y (yFantasy p.1 j))
          σNoise h (xT, T)) '' X) := by
      intro j
      refine ⟨gpValueFunction k (appendObsPoint z (p.1, tNext)) (appendObsVal y (yFantasy p.1 j))
        σNoise h (xFMax j, T), ?_⟩
      rintro _ ⟨xT, hxT, rfl⟩
      exact hxFMax_max j hxT
    have hle := oneShotLookaheadObj_le_mcTwoStepLookaheadAcq
      k X T σNoise h z y tNext yFantasy hp.2 hbdd
    change oneShotLookaheadObj k T σNoise h z y tNext yFantasy p.1 p.2 ≤
      oneShotLookaheadObj k T σNoise h z y tNext yFantasy xStar xFantasyStar
    rw [hStarVal]
    exact hle.trans (hMC hp.1)

end OneShotOptimization

end Papers.arxiv_2105_09824

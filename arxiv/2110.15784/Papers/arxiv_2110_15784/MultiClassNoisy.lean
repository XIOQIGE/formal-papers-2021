module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anant Raj, Francis Bach, "Convergence of
   Uncertainty Sampling for Active Learning", arXiv:2110.15784 (v1),
   https://arxiv.org/abs/2110.15784. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2110_15784.MultiClassUpdates

import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.IntegrableOn

/-!
# Multi-Class Noisy Uncertainty-Sampling Active Learning Convergence

This module formalizes the repaired one-step drift recursion, non-asymptotic $O(1/n) + O(\eta)$
convergence guarantees across both small-noise and large-noise regimes, and mistake bounds for
projected uncertainty-sampling active learning in the noisy multi-class setting from Raj and Bach
(2021), *Convergence of Uncertainty Sampling for Active Learning* (`arXiv:2110.15784v1`),
Section 3.3 and Appendix D, under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2110_15784.multiClass_noisy_one_step_bound`: repaired one-step Lyapunov drift
  inequality (`Lemma 4` / `lem:noisy_inter_multi` repaired).
- `Papers.arxiv_2110_15784.multiClass_noisy_convergence_all_eta`: unified $O(1/n) + O(\eta)$
  convergence bound for all $0 \le \eta$.
- `Papers.arxiv_2110_15784.multiClass_noisy_convergence_small_eta_step`: repaired `Theorem 4`
  Part 1 (`thm:noisy_multi`) with small-noise step size and additive $O(\eta)$ floor.
- `Papers.arxiv_2110_15784.multiClass_noisy_convergence_large_eta`: exact `Theorem 4` Part 2
  matching `appendix.tex` `Eq. (63)` (`L454`, and `L459` / `Eq. (64)` at `L460`) for
  $c_2 / (1 + c_2 + R \|\theta_\star\|) \le \eta < 1$.
- `Papers.arxiv_2110_15784.multiClass_noisy_mistake_bound`: noisy top-class misclassification
  probability bound.
- `Papers.arxiv_2110_15784.multiClass_noisy_competitor_mistake_bound`: noisy competitor-margin
  violation probability bound.

## Formalization Notes

- **Section 3.3 / Appendix D noisy multi-class drift (`lem:noisy_inter_multi` and
  `thm:noisy_multi` Part 1, `main_arxiv.tex` `L488`,
  `appendix.tex` `L375-398` and `Eq. (62)` at `L433`)**:
  In `Lemma 4` (`lem:noisy_inter_multi`), conditioning on $(\theta_t, x_t, y_t)$ fixes $y_t$ and
  treats the noise event
  $\{\theta_\star^\top \delta_x(y, y^\star(\theta_\star, x, y)) \le \rho^\star\}$
  as conditionally independent of $\hat{\ell}(x, y, \theta_t)$ with probability $\eta$, yielding a
  multiplicative $\eta (1 + R \|\theta_\star\|) \mathbb{E}[\hat{\ell}(x, y, \theta_t)]$ error term
  and no additive $O(\eta)$ floor in `Theorem 4` Part 1 (`main_arxiv.tex` `L488`). Splitting on
  the noise event and bounding $\hat{\ell}(x, y, \theta_t) \le 1 + B R$ via projection yields the
  valid additive error $2 \gamma (c_2 + (1 + R \|\theta_\star\|)) (1 + B R) \eta$ in
  `multiClass_noisy_one_step_bound`, giving $O(1/n) + O(\eta)$ convergence for all $0 \le \eta$
  (`multiClass_noisy_convergence_all_eta` and `multiClass_noisy_convergence_small_eta_step`) while
  preserving the exact `appendix.tex` `Eqs. (63)-(64)` (`L454, L459-460`) bound in the large-noise
  regime (`multiClass_noisy_convergence_large_eta`).
-/

public section

namespace Papers.arxiv_2110_15784

open MeasureTheory ProbabilityTheory
open scoped InnerProductSpace

section MultiClassNoisy

/-- Repaired one-step Lyapunov drift inequality for multi-class closed-ball projected active
uncertainty-sampling SGD under label noise. -/
theorem multiClass_noisy_one_step_bound
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E]
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    {k : ℕ} (hk : 2 ≤ k) [NeZero k]
    {μ ρStar B R γ η : ℝ} (hμ : 0 < μ) (hρ : 1 < ρStar) (hγ : 0 ≤ γ)
    (θ₁ θStar : MultiClassWeight k E) (hθ₁ : ‖θ₁‖ ≤ B) (hθStar : ‖θStar‖ ≤ B)
    (x : ℕ → Ω → E) (y : ℕ → Ω → Fin k) (z : ℕ → Ω → ℝ)
    (xTest : Ω → E) (yTest : Ω → Fin k)
    (hx : ∀ t, Measurable (x t)) (hy : ∀ t, Measurable (y t)) (hz : ∀ t, Measurable (z t))
    (hxTest : Measurable xTest) (hyTest : Measurable yTest)
    (hz_ae : ∀ t, ∀ᵐ ω ∂P, z t ω = 0 ∨ z t ω = 1)
    (hz_cond : ∀ t,
      P[z t | MeasurableSpace.comap
        (fun ω => (x t ω, y t ω, multiClassProjectedActiveIterate hk B γ θ₁ x y z t ω))
        inferInstance] =ᵐ[P]
      fun ω => multiClassSamplingProb hk μ
        (multiClassProjectedActiveIterate hk B γ θ₁ x y z t ω) (x t ω))
    (hInd_step : ∀ t,
      (multiClassProjectedActiveIterate hk B γ θ₁ x y z t) ⟂ᵢ[P] (fun ω => (x t ω, y t ω)))
    (hIdent : ∀ t, IdentDistrib (fun ω => (x t ω, y t ω)) (fun ω => (xTest ω, yTest ω)) P P)
    (hR : ∀ᵐ ω ∂P, ∀ i j : Fin k, i ≠ j → ‖multiClassDelta (xTest ω) i j‖ ≤ R)
    (hNoise : P.real {ω |
      ⟪θStar, multiClassDelta (xTest ω) (yTest ω)
        (multiClassCompetitor hk θStar (xTest ω) (yTest ω))⟫_ℝ ≤ ρStar} ≤ η)
    (t : ℕ) :
    ∫ ω, ‖multiClassProjectedActiveIterate hk B γ θ₁ x y z (t + 1) ω - θStar‖ ^ 2 ∂P ≤
      ∫ ω, ‖multiClassProjectedActiveIterate hk B γ θ₁ x y z t ω - θStar‖ ^ 2 ∂P -
        (2 * γ * min (1 / μ) ((ρStar - 1) / (1 + μ)) - γ ^ 2 * R ^ 2 * (1 + B * R)) *
          ∫ ω, multiClassHingeLoss hk (x t ω) (y t ω)
            (multiClassProjectedActiveIterate hk B γ θ₁ x y z t ω) ∂P +
        2 * γ * (min (1 / μ) ((ρStar - 1) / (1 + μ)) + (1 + R * ‖θStar‖)) * (1 + B * R) * η := by
  have hsub : {ω |
      ⟪θStar, multiClassDelta (xTest ω) (yTest ω)
        (multiClassCompetitor hk θStar (xTest ω) (yTest ω))⟫_ℝ < ρStar} ⊆
      {ω |
      ⟪θStar, multiClassDelta (xTest ω) (yTest ω)
        (multiClassCompetitor hk θStar (xTest ω) (yTest ω))⟫_ℝ ≤ ρStar} := by
    intro ω h
    change ⟪θStar, multiClassDelta (xTest ω) (yTest ω)
      (multiClassCompetitor hk θStar (xTest ω) (yTest ω))⟫_ℝ < ρStar at h
    change ⟪θStar, multiClassDelta (xTest ω) (yTest ω)
      (multiClassCompetitor hk θStar (xTest ω) (yTest ω))⟫_ℝ ≤ ρStar
    exact le_of_lt h
  exact multiClass_one_step_drift_lt P hk hμ hρ hγ θ₁ θStar hθ₁ hθStar x y z xTest yTest
    hx hy hz hxTest hyTest hz_ae hz_cond hInd_step hIdent hR
    ((measureReal_mono hsub).trans hNoise) t

private lemma multiClass_noisy_telescoping {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E]
    [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E]
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    {k : ℕ} (hk : 2 ≤ k) [NeZero k]
    {μ ρStar B R η : ℝ} (γ : ℝ) (hμ : 0 < μ) (hρ : 1 < ρStar) (hγ_nn : 0 ≤ γ)
    (θ₁ θStar : MultiClassWeight k E) (hθ₁ : ‖θ₁‖ ≤ B) (hθStar : ‖θStar‖ ≤ B)
    (x : ℕ → Ω → E) (y : ℕ → Ω → Fin k) (z : ℕ → Ω → ℝ)
    (xTest : Ω → E) (yTest : Ω → Fin k)
    (hx : ∀ t, Measurable (x t)) (hy : ∀ t, Measurable (y t)) (hz : ∀ t, Measurable (z t))
    (hxTest : Measurable xTest) (hyTest : Measurable yTest)
    (hz_ae : ∀ t, ∀ᵐ ω ∂P, z t ω = 0 ∨ z t ω = 1)
    (hz_cond : ∀ t,
      P[z t | MeasurableSpace.comap
        (fun ω => (x t ω, y t ω, multiClassProjectedActiveIterate hk B γ θ₁ x y z t ω))
        inferInstance] =ᵐ[P]
      fun ω => multiClassSamplingProb hk μ
        (multiClassProjectedActiveIterate hk B γ θ₁ x y z t ω) (x t ω))
    (hInd_step : ∀ t,
      (multiClassProjectedActiveIterate hk B γ θ₁ x y z t) ⟂ᵢ[P] (fun ω => (x t ω, y t ω)))
    (hInd_test : ∀ t,
      (multiClassProjectedActiveIterate hk B γ θ₁ x y z t) ⟂ᵢ[P] (fun ω => (xTest ω, yTest ω)))
    (hIdent : ∀ t, IdentDistrib (fun ω => (x t ω, y t ω)) (fun ω => (xTest ω, yTest ω)) P P)
    (hR : ∀ᵐ ω ∂P, ∀ i j : Fin k, i ≠ j → ‖multiClassDelta (xTest ω) i j‖ ≤ R)
    (hNoise : P.real {ω |
      ⟪θStar, multiClassDelta (xTest ω) (yTest ω)
        (multiClassCompetitor hk θStar (xTest ω) (yTest ω))⟫_ℝ ≤ ρStar} ≤ η)
    (n : ℕ) (hn : 0 < n)
    (hA : 0 < 2 * γ * min (1 / μ) ((ρStar - 1) / (1 + μ)) - γ ^ 2 * R ^ 2 * (1 + B * R)) :
    let c₂ := min (1 / μ) ((ρStar - 1) / (1 + μ))
    let A := 2 * γ * c₂ - γ ^ 2 * R ^ 2 * (1 + B * R)
    ∫ ω, multiClassHingeLoss hk (xTest ω) (yTest ω)
        (averagedIterate (multiClassProjectedActiveIterate hk B γ θ₁ x y z) n ω) ∂P ≤
      ‖θ₁ - θStar‖ ^ 2 / (A * n) +
        (2 * γ * (c₂ + (1 + R * ‖θStar‖)) * (1 + B * R) * η) / A := by
  refine multiClass_telescoping_of_drift P hk γ θ₁ θStar hθ₁ x y z xTest yTest
    hx hy hz hxTest hyTest hInd_step hInd_test hIdent hR n hn hA (fun t _ => ?_)
  exact multiClass_noisy_one_step_bound P hk hμ hρ hγ_nn θ₁ θStar hθ₁ hθStar
    x y z xTest yTest hx hy hz hxTest hyTest hz_ae hz_cond hInd_step hIdent hR hNoise t

/-- Unified $O(1/n) + O(\eta)$ expected hinge-loss convergence for multi-class closed-ball
projected active uncertainty-sampling SGD under label noise, valid for all noise levels $\eta$ with
step size $\gamma = c_2 / (R^2 (1 + B R))$. -/
theorem multiClass_noisy_convergence_all_eta
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E]
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    {k : ℕ} (hk : 2 ≤ k) [NeZero k]
    {μ ρStar B R η : ℝ} (hμ : 0 < μ) (hρ : 1 < ρStar)
    (θ₁ θStar : MultiClassWeight k E) (hθ₁ : ‖θ₁‖ ≤ B) (hθStar : ‖θStar‖ ≤ B)
    (x : ℕ → Ω → E) (y : ℕ → Ω → Fin k) (z : ℕ → Ω → ℝ)
    (xTest : Ω → E) (yTest : Ω → Fin k)
    (hx : ∀ t, Measurable (x t)) (hy : ∀ t, Measurable (y t)) (hz : ∀ t, Measurable (z t))
    (hxTest : Measurable xTest) (hyTest : Measurable yTest)
    (hR : ∀ᵐ ω ∂P, ∀ i j : Fin k, i ≠ j → ‖multiClassDelta (xTest ω) i j‖ ≤ R)
    (hNoise : P.real {ω |
      ⟪θStar, multiClassDelta (xTest ω) (yTest ω)
        (multiClassCompetitor hk θStar (xTest ω) (yTest ω))⟫_ℝ ≤ ρStar} ≤ η)
    (n : ℕ) (hn : 0 < n)
    (hz_ae : ∀ t, ∀ᵐ ω ∂P, z t ω = 0 ∨ z t ω = 1)
    (hz_cond : ∀ t,
      let γ : ℝ := min (1 / μ) ((ρStar - 1) / (1 + μ)) / (R ^ 2 * (1 + B * R))
      P[z t | MeasurableSpace.comap
        (fun ω => (x t ω, y t ω, multiClassProjectedActiveIterate hk B γ θ₁ x y z t ω))
        inferInstance] =ᵐ[P]
      fun ω => multiClassSamplingProb hk μ
        (multiClassProjectedActiveIterate hk B γ θ₁ x y z t ω) (x t ω))
    (hInd_step : ∀ t,
      let γ : ℝ := min (1 / μ) ((ρStar - 1) / (1 + μ)) / (R ^ 2 * (1 + B * R))
      (multiClassProjectedActiveIterate hk B γ θ₁ x y z t) ⟂ᵢ[P] (fun ω => (x t ω, y t ω)))
    (hInd_test : ∀ t,
      let γ : ℝ := min (1 / μ) ((ρStar - 1) / (1 + μ)) / (R ^ 2 * (1 + B * R))
      (multiClassProjectedActiveIterate hk B γ θ₁ x y z t) ⟂ᵢ[P] (fun ω => (xTest ω, yTest ω)))
    (hIdent : ∀ t, IdentDistrib (fun ω => (x t ω, y t ω)) (fun ω => (xTest ω, yTest ω)) P P) :
    let γ : ℝ := min (1 / μ) ((ρStar - 1) / (1 + μ)) / (R ^ 2 * (1 + B * R))
    ∫ ω, multiClassHingeLoss hk (xTest ω) (yTest ω)
        (averagedIterate (multiClassProjectedActiveIterate hk B γ θ₁ x y z) n ω) ∂P ≤
      (R ^ 2 * (1 + B * R) * ‖θ₁ - θStar‖ ^ 2) /
        (min (1 / μ) ((ρStar - 1) / (1 + μ)) ^ 2 * n) +
      (2 * (min (1 / μ) ((ρStar - 1) / (1 + μ)) + (1 + R * ‖θStar‖)) * (1 + B * R) /
        min (1 / μ) ((ρStar - 1) / (1 + μ))) * η := by
  intro γ
  have hη : 0 ≤ η := measureReal_nonneg.trans hNoise
  have hB : 0 ≤ B := le_trans (norm_nonneg θ₁) hθ₁
  have hR_nn : 0 ≤ R := nonneg_R_of_ae_delta P hk xTest hR
  set c₂ : ℝ := min (1 / μ) ((ρStar - 1) / (1 + μ))
  have hc₂_pos : 0 < c₂ := lt_min (by positivity) (div_pos (by linarith) (by positivity))
  rcases eq_or_lt_of_le hR_nn with rfl | hR_pos
  · have hη1 : 1 ≤ η := by
      by_contra hlt
      exact absurd (pos_R_of_multiClass_noise_lt_one P hk θStar hρ (lt_of_not_ge hlt)
        xTest yTest hxTest hyTest hR hNoise) (lt_irrefl 0)
    have hθ_meas := measurable_multiClassProjectedActiveIterate hk B γ θ₁ x y z hx hy hz
    have hθ_norm := norm_multiClassProjectedActiveIterate_le hk γ hθ₁ x y z
    have hInt_avg := integrable_multiClassHingeLoss_comp P hk hxTest hyTest
      (measurable_averagedIterate _ n hθ_meas)
      (norm_averagedIterate_multiClass_le hB _ hθ_norm n) hR
    have hint_le_one :
        ∫ ω, multiClassHingeLoss hk (xTest ω) (yTest ω)
          (averagedIterate (multiClassProjectedActiveIterate hk B γ θ₁ x y z) n ω) ∂P ≤ 1 := by
      have hpt : ∀ᵐ ω ∂P, multiClassHingeLoss hk (xTest ω) (yTest ω)
          (averagedIterate (multiClassProjectedActiveIterate hk B γ θ₁ x y z) n ω) ≤ 1 := by
        filter_upwards [hR] with ω hδ
        have h1 := multiClassHingeLoss_le_one_add_mul hk (yTest ω)
          (norm_averagedIterate_multiClass_le hB _ hθ_norm n ω) hδ
        linarith
      calc ∫ ω, multiClassHingeLoss hk (xTest ω) (yTest ω)
            (averagedIterate (multiClassProjectedActiveIterate hk B γ θ₁ x y z) n ω) ∂P
          ≤ ∫ _ω, (1 : ℝ) ∂P := integral_mono_ae hInt_avg (integrable_const 1) hpt
        _ = 1 := by simp [measureReal_def, measure_univ]
    have hrhs_ge : (1 : ℝ) ≤
        (0 ^ 2 * (1 + B * 0) * ‖θ₁ - θStar‖ ^ 2) / (c₂ ^ 2 * n) +
          (2 * (c₂ + (1 + 0 * ‖θStar‖)) * (1 + B * 0) / c₂) * η := by
      have h0 : (0 ^ 2 * (1 + B * 0) * ‖θ₁ - θStar‖ ^ 2) / (c₂ ^ 2 * n) = 0 := by simp
      have h1 : 2 * (c₂ + (1 + 0 * ‖θStar‖)) * (1 + B * 0) / c₂ = 2 + 2 / c₂ := by
        field_simp
        ring
      have h2 : 0 ≤ 2 / c₂ := by positivity
      rw [h0, h1, zero_add]
      nlinarith
    exact le_trans hint_le_one hrhs_ge
  · have hden_pos : 0 < R ^ 2 * (1 + B * R) := by positivity
    have hA_eq : 2 * γ * c₂ - γ ^ 2 * R ^ 2 * (1 + B * R) =
        c₂ ^ 2 / (R ^ 2 * (1 + B * R)) := by
      dsimp only [γ, c₂]
      field_simp
      ring
    have hA : 0 < 2 * γ * c₂ - γ ^ 2 * R ^ 2 * (1 + B * R) := by
      rw [hA_eq]
      positivity
    have hTel := multiClass_noisy_telescoping P hk γ hμ hρ (div_pos hc₂_pos hden_pos).le
      θ₁ θStar hθ₁ hθStar x y z xTest yTest hx hy hz hxTest hyTest hz_ae hz_cond
      hInd_step hInd_test hIdent hR hNoise n hn hA
    have ht1 : ‖θ₁ - θStar‖ ^ 2 / ((2 * γ * c₂ - γ ^ 2 * R ^ 2 * (1 + B * R)) * n) =
        (R ^ 2 * (1 + B * R) * ‖θ₁ - θStar‖ ^ 2) / (c₂ ^ 2 * n) := by
      rw [hA_eq]
      field_simp
    have ht2 : (2 * γ * (c₂ + (1 + R * ‖θStar‖)) * (1 + B * R) * η) /
        (2 * γ * c₂ - γ ^ 2 * R ^ 2 * (1 + B * R)) =
        (2 * (c₂ + (1 + R * ‖θStar‖)) * (1 + B * R) / c₂) * η := by
      rw [hA_eq]
      dsimp only [γ, c₂]
      field_simp
    dsimp only [c₂] at ht1 ht2 ⊢
    linarith

/-- Small-noise convergence guarantee for multi-class closed-ball projected uncertainty-sampling SGD
using step size `γ = ((1 - η) * c₂ - η * (1 + R * ‖θStar‖)) / (R ^ 2 * (1 + B * R))` in the
regime `η < c₂ / (1 + c₂ + R * ‖θStar‖)`. -/
theorem multiClass_noisy_convergence_small_eta_step
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E]
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    {k : ℕ} (hk : 2 ≤ k) [NeZero k]
    {μ ρStar B R η : ℝ} (hμ : 0 < μ) (hρ : 1 < ρStar)
    (θ₁ θStar : MultiClassWeight k E) (hθ₁ : ‖θ₁‖ ≤ B) (hθStar : ‖θStar‖ ≤ B)
    (hη_lt : η < min (1 / μ) ((ρStar - 1) / (1 + μ)) /
      (1 + min (1 / μ) ((ρStar - 1) / (1 + μ)) + R * ‖θStar‖))
    (x : ℕ → Ω → E) (y : ℕ → Ω → Fin k) (z : ℕ → Ω → ℝ)
    (xTest : Ω → E) (yTest : Ω → Fin k)
    (hx : ∀ t, Measurable (x t)) (hy : ∀ t, Measurable (y t)) (hz : ∀ t, Measurable (z t))
    (hxTest : Measurable xTest) (hyTest : Measurable yTest)
    (hR : ∀ᵐ ω ∂P, ∀ i j : Fin k, i ≠ j → ‖multiClassDelta (xTest ω) i j‖ ≤ R)
    (hNoise : P.real {ω |
      ⟪θStar, multiClassDelta (xTest ω) (yTest ω)
        (multiClassCompetitor hk θStar (xTest ω) (yTest ω))⟫_ℝ ≤ ρStar} ≤ η)
    (n : ℕ) (hn : 0 < n)
    (hz_ae : ∀ t, ∀ᵐ ω ∂P, z t ω = 0 ∨ z t ω = 1)
    (hz_cond : ∀ t,
      let γ : ℝ := ((1 - η) * min (1 / μ) ((ρStar - 1) / (1 + μ)) - η * (1 + R * ‖θStar‖)) /
        (R ^ 2 * (1 + B * R))
      P[z t | MeasurableSpace.comap
        (fun ω => (x t ω, y t ω, multiClassProjectedActiveIterate hk B γ θ₁ x y z t ω))
        inferInstance] =ᵐ[P]
      fun ω => multiClassSamplingProb hk μ
        (multiClassProjectedActiveIterate hk B γ θ₁ x y z t ω) (x t ω))
    (hInd_step : ∀ t,
      let γ : ℝ := ((1 - η) * min (1 / μ) ((ρStar - 1) / (1 + μ)) - η * (1 + R * ‖θStar‖)) /
        (R ^ 2 * (1 + B * R))
      (multiClassProjectedActiveIterate hk B γ θ₁ x y z t) ⟂ᵢ[P] (fun ω => (x t ω, y t ω)))
    (hInd_test : ∀ t,
      let γ : ℝ := ((1 - η) * min (1 / μ) ((ρStar - 1) / (1 + μ)) - η * (1 + R * ‖θStar‖)) /
        (R ^ 2 * (1 + B * R))
      (multiClassProjectedActiveIterate hk B γ θ₁ x y z t) ⟂ᵢ[P] (fun ω => (xTest ω, yTest ω)))
    (hIdent : ∀ t, IdentDistrib (fun ω => (x t ω, y t ω)) (fun ω => (xTest ω, yTest ω)) P P) :
    let γ : ℝ := ((1 - η) * min (1 / μ) ((ρStar - 1) / (1 + μ)) - η * (1 + R * ‖θStar‖)) /
      (R ^ 2 * (1 + B * R))
    ∫ ω, multiClassHingeLoss hk (xTest ω) (yTest ω)
        (averagedIterate (multiClassProjectedActiveIterate hk B γ θ₁ x y z) n ω) ∂P ≤
      (R ^ 2 * (1 + B * R) * ‖θ₁ - θStar‖ ^ 2) /
        (((1 - η) * min (1 / μ) ((ρStar - 1) / (1 + μ)) - η * (1 + R * ‖θStar‖)) ^ 2 * n) +
      (2 * (min (1 / μ) ((ρStar - 1) / (1 + μ)) + (1 + R * ‖θStar‖)) * (1 + B * R) /
        min (1 / μ) ((ρStar - 1) / (1 + μ))) * η := by
  intro γ
  have hη_nn : 0 ≤ η := measureReal_nonneg.trans hNoise
  have hB : 0 ≤ B := le_trans (norm_nonneg θ₁) hθ₁
  have hR_nn : 0 ≤ R := nonneg_R_of_ae_delta P hk xTest hR
  set c₂ : ℝ := min (1 / μ) ((ρStar - 1) / (1 + μ))
  have hc₂_pos : 0 < c₂ := lt_min (by positivity) (div_pos (by linarith) (by positivity))
  have hden_η : 0 < 1 + c₂ + R * ‖θStar‖ := by positivity
  have hη1 : η < 1 :=
    lt_trans hη_lt ((div_lt_one hden_η).mpr (by linarith [mul_nonneg hR_nn (norm_nonneg θStar)]))
  have hR_pos : 0 < R :=
    pos_R_of_multiClass_noise_lt_one P hk θStar hρ hη1 xTest yTest hxTest hyTest hR hNoise
  set Γ : ℝ := (1 - η) * c₂ - η * (1 + R * ‖θStar‖)
  have hΓ_pos : 0 < Γ := by
    have h1 := (lt_div_iff₀ hden_η).mp hη_lt
    dsimp [Γ]
    linarith
  have hΓ_le : Γ ≤ c₂ := by
    have h1 : 0 ≤ η * (c₂ + (1 + R * ‖θStar‖)) := by positivity
    dsimp [Γ]
    linarith
  have hden_pos : 0 < R ^ 2 * (1 + B * R) := by positivity
  have hγ_def : γ = Γ / (R ^ 2 * (1 + B * R)) := rfl
  have hA_eq : 2 * γ * c₂ - γ ^ 2 * R ^ 2 * (1 + B * R) =
      Γ * (2 * c₂ - Γ) / (R ^ 2 * (1 + B * R)) := by
    rw [hγ_def]
    field_simp
  have h2c_pos : 0 < 2 * c₂ - Γ := by linarith
  have hA : 0 < 2 * γ * c₂ - γ ^ 2 * R ^ 2 * (1 + B * R) := by
    rw [hA_eq]
    positivity
  have hTel := multiClass_noisy_telescoping P hk γ hμ hρ (div_pos hΓ_pos hden_pos).le
    θ₁ θStar hθ₁ hθStar x y z xTest yTest hx hy hz hxTest hyTest hz_ae hz_cond
    hInd_step hInd_test hIdent hR hNoise n hn hA
  have ht1_eq : ‖θ₁ - θStar‖ ^ 2 / ((2 * γ * c₂ - γ ^ 2 * R ^ 2 * (1 + B * R)) * n) =
      (R ^ 2 * (1 + B * R) * ‖θ₁ - θStar‖ ^ 2) / (Γ * (2 * c₂ - Γ) * n) := by
    rw [hA_eq]
    field_simp
  have ht1_le : (R ^ 2 * (1 + B * R) * ‖θ₁ - θStar‖ ^ 2) / (Γ * (2 * c₂ - Γ) * n) ≤
      (R ^ 2 * (1 + B * R) * ‖θ₁ - θStar‖ ^ 2) / (Γ ^ 2 * n) := by
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    have hsq : Γ ^ 2 ≤ Γ * (2 * c₂ - Γ) := by
      have h1 : Γ ≤ 2 * c₂ - Γ := by linarith
      nlinarith
    exact div_le_div_of_nonneg_left (by positivity) (by positivity)
      (mul_le_mul_of_nonneg_right hsq hn_pos.le)
  have ht2_eq : (2 * γ * (c₂ + (1 + R * ‖θStar‖)) * (1 + B * R) * η) /
      (2 * γ * c₂ - γ ^ 2 * R ^ 2 * (1 + B * R)) =
      (2 * (c₂ + (1 + R * ‖θStar‖)) * (1 + B * R) / (2 * c₂ - Γ)) * η := by
    rw [hA_eq, hγ_def]
    field_simp
  have ht2_le : (2 * (c₂ + (1 + R * ‖θStar‖)) * (1 + B * R) / (2 * c₂ - Γ)) * η ≤
      (2 * (c₂ + (1 + R * ‖θStar‖)) * (1 + B * R) / c₂) * η := by
    have hdiv : 2 * (c₂ + (1 + R * ‖θStar‖)) * (1 + B * R) / (2 * c₂ - Γ) ≤
        2 * (c₂ + (1 + R * ‖θStar‖)) * (1 + B * R) / c₂ :=
      div_le_div_of_nonneg_left (by positivity) hc₂_pos (by linarith)
    exact mul_le_mul_of_nonneg_right hdiv hη_nn
  dsimp only [Γ, c₂] at ht1_eq ht1_le ht2_eq ht2_le ⊢
  linarith

/-- Large-noise convergence guarantee for multi-class closed-ball projected uncertainty-sampling SGD
for `c₂ / (1 + c₂ + R * ‖θStar‖) ≤ η < 1` with step size
`γ = (1 - η) * c₂ / (R ^ 2 * (1 + B * R))`. -/
theorem multiClass_noisy_convergence_large_eta
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E]
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    {k : ℕ} (hk : 2 ≤ k) [NeZero k]
    {μ ρStar B R η : ℝ} (hμ : 0 < μ) (hρ : 1 < ρStar)
    (θ₁ θStar : MultiClassWeight k E) (hθ₁ : ‖θ₁‖ ≤ B) (hθStar : ‖θStar‖ ≤ B)
    (hη_ge : min (1 / μ) ((ρStar - 1) / (1 + μ)) /
      (1 + min (1 / μ) ((ρStar - 1) / (1 + μ)) + R * ‖θStar‖) ≤ η)
    (hη_lt : η < 1)
    (x : ℕ → Ω → E) (y : ℕ → Ω → Fin k) (z : ℕ → Ω → ℝ)
    (xTest : Ω → E) (yTest : Ω → Fin k)
    (hx : ∀ t, Measurable (x t)) (hy : ∀ t, Measurable (y t)) (hz : ∀ t, Measurable (z t))
    (hxTest : Measurable xTest) (hyTest : Measurable yTest)
    (hR : ∀ᵐ ω ∂P, ∀ i j : Fin k, i ≠ j → ‖multiClassDelta (xTest ω) i j‖ ≤ R)
    (hNoise : P.real {ω |
      ⟪θStar, multiClassDelta (xTest ω) (yTest ω)
        (multiClassCompetitor hk θStar (xTest ω) (yTest ω))⟫_ℝ ≤ ρStar} ≤ η)
    (n : ℕ) (hn : 0 < n)
    (hz_ae : ∀ t, ∀ᵐ ω ∂P, z t ω = 0 ∨ z t ω = 1)
    (hz_cond : ∀ t,
      let γ : ℝ := (1 - η) * min (1 / μ) ((ρStar - 1) / (1 + μ)) / (R ^ 2 * (1 + B * R))
      P[z t | MeasurableSpace.comap
        (fun ω => (x t ω, y t ω, multiClassProjectedActiveIterate hk B γ θ₁ x y z t ω))
        inferInstance] =ᵐ[P]
      fun ω => multiClassSamplingProb hk μ
        (multiClassProjectedActiveIterate hk B γ θ₁ x y z t ω) (x t ω))
    (hInd_step : ∀ t,
      let γ : ℝ := (1 - η) * min (1 / μ) ((ρStar - 1) / (1 + μ)) / (R ^ 2 * (1 + B * R))
      (multiClassProjectedActiveIterate hk B γ θ₁ x y z t) ⟂ᵢ[P] (fun ω => (x t ω, y t ω)))
    (hInd_test : ∀ t,
      let γ : ℝ := (1 - η) * min (1 / μ) ((ρStar - 1) / (1 + μ)) / (R ^ 2 * (1 + B * R))
      (multiClassProjectedActiveIterate hk B γ θ₁ x y z t) ⟂ᵢ[P] (fun ω => (xTest ω, yTest ω)))
    (hIdent : ∀ t, IdentDistrib (fun ω => (x t ω, y t ω)) (fun ω => (xTest ω, yTest ω)) P P) :
    let γ : ℝ := (1 - η) * min (1 / μ) ((ρStar - 1) / (1 + μ)) / (R ^ 2 * (1 + B * R))
    ∫ ω, multiClassHingeLoss hk (xTest ω) (yTest ω)
        (averagedIterate (multiClassProjectedActiveIterate hk B γ θ₁ x y z) n ω) ∂P ≤
      (R ^ 2 * (1 + B * R) * ‖θ₁ - θStar‖ ^ 2) /
        ((1 - η) ^ 2 * min (1 / μ) ((ρStar - 1) / (1 + μ)) ^ 2 * n) +
      (2 * (1 + R * ‖θStar‖) * (1 + B * R) /
        ((1 - η) * min (1 / μ) ((ρStar - 1) / (1 + μ)))) * η := by
  intro γ
  have hB : 0 ≤ B := le_trans (norm_nonneg θ₁) hθ₁
  have hR_nn : 0 ≤ R := nonneg_R_of_ae_delta P hk xTest hR
  set c₂ : ℝ := min (1 / μ) ((ρStar - 1) / (1 + μ))
  have hc₂_pos : 0 < c₂ := lt_min (by positivity) (div_pos (by linarith) (by positivity))
  have hden_η : 0 < 1 + c₂ + R * ‖θStar‖ := by positivity
  have hη_nn : 0 ≤ η := le_trans (div_nonneg hc₂_pos.le hden_η.le) hη_ge
  have hR_pos : 0 < R :=
    pos_R_of_multiClass_noise_lt_one P hk θStar hρ hη_lt xTest yTest hxTest hyTest hR hNoise
  have hden_pos : 0 < R ^ 2 * (1 + B * R) := by positivity
  have h1η_pos : 0 < 1 - η := by linarith
  have h1pη_pos : 0 < 1 + η := by linarith
  have hA_eq : 2 * γ * c₂ - γ ^ 2 * R ^ 2 * (1 + B * R) =
      (1 - η) * (1 + η) * c₂ ^ 2 / (R ^ 2 * (1 + B * R)) := by
    dsimp only [γ, c₂]
    field_simp
    ring
  have hA : 0 < 2 * γ * c₂ - γ ^ 2 * R ^ 2 * (1 + B * R) := by
    rw [hA_eq]
    positivity
  have hTel := multiClass_noisy_telescoping P hk γ hμ hρ (by positivity)
    θ₁ θStar hθ₁ hθStar x y z xTest yTest hx hy hz hxTest hyTest hz_ae hz_cond
    hInd_step hInd_test hIdent hR hNoise n hn hA
  have ht1_eq : ‖θ₁ - θStar‖ ^ 2 / ((2 * γ * c₂ - γ ^ 2 * R ^ 2 * (1 + B * R)) * n) =
      (R ^ 2 * (1 + B * R) * ‖θ₁ - θStar‖ ^ 2) / ((1 - η) * (1 + η) * c₂ ^ 2 * n) := by
    rw [hA_eq]
    field_simp
  have ht1_le : (R ^ 2 * (1 + B * R) * ‖θ₁ - θStar‖ ^ 2) / ((1 - η) * (1 + η) * c₂ ^ 2 * n) ≤
      (R ^ 2 * (1 + B * R) * ‖θ₁ - θStar‖ ^ 2) / ((1 - η) ^ 2 * c₂ ^ 2 * n) := by
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    have hsq : (1 - η) ^ 2 ≤ (1 - η) * (1 + η) := by
      have h1 : 1 - η ≤ 1 + η := by linarith
      nlinarith
    exact div_le_div_of_nonneg_left (by positivity) (by positivity)
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hsq (sq_nonneg c₂)) hn_pos.le)
  have ht2_eq : (2 * γ * (c₂ + (1 + R * ‖θStar‖)) * (1 + B * R) * η) /
      (2 * γ * c₂ - γ ^ 2 * R ^ 2 * (1 + B * R)) =
      (2 * (c₂ + (1 + R * ‖θStar‖)) * (1 + B * R) / ((1 + η) * c₂)) * η := by
    rw [hA_eq]
    dsimp only [γ, c₂]
    field_simp
  have hfrac_le : (c₂ + (1 + R * ‖θStar‖)) / (1 + η) ≤ (1 + R * ‖θStar‖) / (1 - η) := by
    rw [div_le_div_iff₀ h1pη_pos h1η_pos]
    have hc₂_le : c₂ ≤ η * (1 + c₂ + R * ‖θStar‖) := (div_le_iff₀ hden_η).mp hη_ge
    have h1ηc : (1 - η) * c₂ ≤ η * (1 + R * ‖θStar‖) := by linarith
    have hM_nn : 0 ≤ 1 + R * ‖θStar‖ := by positivity
    nlinarith
  have ht2_le : (2 * (c₂ + (1 + R * ‖θStar‖)) * (1 + B * R) / ((1 + η) * c₂)) * η ≤
      (2 * (1 + R * ‖θStar‖) * (1 + B * R) / ((1 - η) * c₂)) * η := by
    have hrew1 : 2 * (c₂ + (1 + R * ‖θStar‖)) * (1 + B * R) / ((1 + η) * c₂) =
        (2 * (1 + B * R) / c₂) * ((c₂ + (1 + R * ‖θStar‖)) / (1 + η)) := by
      field_simp
    have hrew2 : 2 * (1 + R * ‖θStar‖) * (1 + B * R) / ((1 - η) * c₂) =
        (2 * (1 + B * R) / c₂) * ((1 + R * ‖θStar‖) / (1 - η)) := by
      field_simp
    rw [hrew1, hrew2]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hfrac_le (by positivity)) hη_nn
  dsimp only [c₂] at ht1_eq ht1_le ht2_eq ht2_le ⊢
  linarith

/-- Multi-class top-class misclassification probability bound in the noisy regime for all
`0 ≤ η`. -/
theorem multiClass_noisy_mistake_bound
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E]
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    {k : ℕ} (hk : 2 ≤ k) [NeZero k]
    {μ ρStar B R η : ℝ} (hμ : 0 < μ) (hρ : 1 < ρStar)
    (θ₁ θStar : MultiClassWeight k E) (hθ₁ : ‖θ₁‖ ≤ B) (hθStar : ‖θStar‖ ≤ B)
    (x : ℕ → Ω → E) (y : ℕ → Ω → Fin k) (z : ℕ → Ω → ℝ)
    (xTest : Ω → E) (yTest : Ω → Fin k)
    (hx : ∀ t, Measurable (x t)) (hy : ∀ t, Measurable (y t)) (hz : ∀ t, Measurable (z t))
    (hxTest : Measurable xTest) (hyTest : Measurable yTest)
    (hR : ∀ᵐ ω ∂P, ∀ i j : Fin k, i ≠ j → ‖multiClassDelta (xTest ω) i j‖ ≤ R)
    (hNoise : P.real {ω |
      ⟪θStar, multiClassDelta (xTest ω) (yTest ω)
        (multiClassCompetitor hk θStar (xTest ω) (yTest ω))⟫_ℝ ≤ ρStar} ≤ η)
    (n : ℕ) (hn : 0 < n)
    (hz_ae : ∀ t, ∀ᵐ ω ∂P, z t ω = 0 ∨ z t ω = 1)
    (hz_cond : ∀ t,
      let γ : ℝ := min (1 / μ) ((ρStar - 1) / (1 + μ)) / (R ^ 2 * (1 + B * R))
      P[z t | MeasurableSpace.comap
        (fun ω => (x t ω, y t ω, multiClassProjectedActiveIterate hk B γ θ₁ x y z t ω))
        inferInstance] =ᵐ[P]
      fun ω => multiClassSamplingProb hk μ
        (multiClassProjectedActiveIterate hk B γ θ₁ x y z t ω) (x t ω))
    (hInd_step : ∀ t,
      let γ : ℝ := min (1 / μ) ((ρStar - 1) / (1 + μ)) / (R ^ 2 * (1 + B * R))
      (multiClassProjectedActiveIterate hk B γ θ₁ x y z t) ⟂ᵢ[P] (fun ω => (x t ω, y t ω)))
    (hInd_test : ∀ t,
      let γ : ℝ := min (1 / μ) ((ρStar - 1) / (1 + μ)) / (R ^ 2 * (1 + B * R))
      (multiClassProjectedActiveIterate hk B γ θ₁ x y z t) ⟂ᵢ[P] (fun ω => (xTest ω, yTest ω)))
    (hIdent : ∀ t, IdentDistrib (fun ω => (x t ω, y t ω)) (fun ω => (xTest ω, yTest ω)) P P) :
    let γ : ℝ := min (1 / μ) ((ρStar - 1) / (1 + μ)) / (R ^ 2 * (1 + B * R))
    let θBar := averagedIterate (multiClassProjectedActiveIterate hk B γ θ₁ x y z) n
    P.real {ω | ⟪θBar ω (yTest ω), xTest ω⟫_ℝ -
        ⟪θBar ω (multiClassTopClass (θBar ω) (xTest ω)), xTest ω⟫_ℝ < 0} ≤
      (R ^ 2 * (1 + B * R) * ‖θ₁ - θStar‖ ^ 2) /
        (min (1 / μ) ((ρStar - 1) / (1 + μ)) ^ 2 * n) +
      (2 * (min (1 / μ) ((ρStar - 1) / (1 + μ)) + (1 + R * ‖θStar‖)) * (1 + B * R) /
        min (1 / μ) ((ρStar - 1) / (1 + μ))) * η := by
  intro γ θBar
  exact (measureReal_multiClass_misclassify_iterate_le P hk γ θ₁ hθ₁ x y z xTest yTest
    hx hy hz hxTest hyTest hR n).trans
    (multiClass_noisy_convergence_all_eta P hk hμ hρ θ₁ θStar hθ₁ hθStar x y z xTest yTest
      hx hy hz hxTest hyTest hR hNoise n hn hz_ae hz_cond hInd_step hInd_test hIdent)

/-- Multi-class competitor-margin violation probability bound in the noisy regime for all
`0 ≤ η`. -/
theorem multiClass_noisy_competitor_mistake_bound
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E]
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    {k : ℕ} (hk : 2 ≤ k) [NeZero k]
    {μ ρStar B R η : ℝ} (hμ : 0 < μ) (hρ : 1 < ρStar)
    (θ₁ θStar : MultiClassWeight k E) (hθ₁ : ‖θ₁‖ ≤ B) (hθStar : ‖θStar‖ ≤ B)
    (x : ℕ → Ω → E) (y : ℕ → Ω → Fin k) (z : ℕ → Ω → ℝ)
    (xTest : Ω → E) (yTest : Ω → Fin k)
    (hx : ∀ t, Measurable (x t)) (hy : ∀ t, Measurable (y t)) (hz : ∀ t, Measurable (z t))
    (hxTest : Measurable xTest) (hyTest : Measurable yTest)
    (hR : ∀ᵐ ω ∂P, ∀ i j : Fin k, i ≠ j → ‖multiClassDelta (xTest ω) i j‖ ≤ R)
    (hNoise : P.real {ω |
      ⟪θStar, multiClassDelta (xTest ω) (yTest ω)
        (multiClassCompetitor hk θStar (xTest ω) (yTest ω))⟫_ℝ ≤ ρStar} ≤ η)
    (n : ℕ) (hn : 0 < n)
    (hz_ae : ∀ t, ∀ᵐ ω ∂P, z t ω = 0 ∨ z t ω = 1)
    (hz_cond : ∀ t,
      let γ : ℝ := min (1 / μ) ((ρStar - 1) / (1 + μ)) / (R ^ 2 * (1 + B * R))
      P[z t | MeasurableSpace.comap
        (fun ω => (x t ω, y t ω, multiClassProjectedActiveIterate hk B γ θ₁ x y z t ω))
        inferInstance] =ᵐ[P]
      fun ω => multiClassSamplingProb hk μ
        (multiClassProjectedActiveIterate hk B γ θ₁ x y z t ω) (x t ω))
    (hInd_step : ∀ t,
      let γ : ℝ := min (1 / μ) ((ρStar - 1) / (1 + μ)) / (R ^ 2 * (1 + B * R))
      (multiClassProjectedActiveIterate hk B γ θ₁ x y z t) ⟂ᵢ[P] (fun ω => (x t ω, y t ω)))
    (hInd_test : ∀ t,
      let γ : ℝ := min (1 / μ) ((ρStar - 1) / (1 + μ)) / (R ^ 2 * (1 + B * R))
      (multiClassProjectedActiveIterate hk B γ θ₁ x y z t) ⟂ᵢ[P] (fun ω => (xTest ω, yTest ω)))
    (hIdent : ∀ t, IdentDistrib (fun ω => (x t ω, y t ω)) (fun ω => (xTest ω, yTest ω)) P P) :
    let γ : ℝ := min (1 / μ) ((ρStar - 1) / (1 + μ)) / (R ^ 2 * (1 + B * R))
    let θBar := averagedIterate (multiClassProjectedActiveIterate hk B γ θ₁ x y z) n
    P.real {ω | ⟪θBar ω, multiClassDelta (xTest ω) (yTest ω)
        (multiClassCompetitor hk (θBar ω) (xTest ω) (yTest ω))⟫_ℝ ≤ 0} ≤
      (R ^ 2 * (1 + B * R) * ‖θ₁ - θStar‖ ^ 2) /
        (min (1 / μ) ((ρStar - 1) / (1 + μ)) ^ 2 * n) +
      (2 * (min (1 / μ) ((ρStar - 1) / (1 + μ)) + (1 + R * ‖θStar‖)) * (1 + B * R) /
        min (1 / μ) ((ρStar - 1) / (1 + μ))) * η := by
  intro γ θBar
  exact (measureReal_multiClass_competitorMisclassify_iterate_le P hk γ θ₁ hθ₁ x y z xTest yTest
    hx hy hz hxTest hyTest hR n).trans
    (multiClass_noisy_convergence_all_eta P hk hμ hρ θ₁ θStar hθ₁ hθStar x y z xTest yTest
      hx hy hz hxTest hyTest hR hNoise n hn hz_ae hz_cond hInd_step hInd_test hIdent)

end MultiClassNoisy

end Papers.arxiv_2110_15784

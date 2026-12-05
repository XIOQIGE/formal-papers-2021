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
# Multi-Class Separable Uncertainty-Sampling Active Learning Convergence

This module formalizes the non-asymptotic $O(1/n)$ convergence guarantees and mistake bounds for
projected uncertainty-sampling active learning in the separable multi-class regime from Raj and
Bach (2021), *Convergence of Uncertainty Sampling for Active Learning* (`arXiv:2110.15784v1`),
Section 3.2 and Appendix B, under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2110_15784.multiClass_separable_convergence_general_step`: general step-size
  $O(1/n)$ convergence bound in the separable regime.
- `Papers.arxiv_2110_15784.multiClass_separable_convergence`: `Theorem 2` (`thm:no_noise_multi`,
  `Eq. (12)` at `main_arxiv.tex` `L406` / `appendix.tex` `Eq. (35)` at `L168`) with Appendix step
  size $\gamma = c_2 / (R^2 (1 + B R))$.
- `Papers.arxiv_2110_15784.multiClass_separable_convergence_half_step`: `Theorem 2` with
  main-text `L408` half step size $\gamma = c_2 / (2 R^2 (1 + B R))$ and constant factor `4 / 3`.
- `Papers.arxiv_2110_15784.multiClass_separable_mistake_bound`: strict top-class
  misclassification probability bound (`main_arxiv.tex` `L438-439`).
- `Papers.arxiv_2110_15784.multiClass_separable_competitor_mistake_bound`: competitor-margin
  violation probability bound (`main_arxiv.tex` `L438-439`).

## Formalization Notes

- **Section 3.2 proof sketch and mistake bounds (`main_arxiv.tex`, `L429-440`)**:
  In the proof sketch of `Theorem 2`, the constant $c_2$ is written as
  $\frac{\rho^\star - 1}{1 + \mu}$, omitting $\frac{1}{\mu}$ inside
  $c_2 = \min\left\{\frac{1}{\mu}, \frac{\rho^\star - 1}{1 + \mu}\right\}$ (whereas `Eq. (12)`
  at `L406` and `Lemma 2` retain the minimum). Moreover, the second inequality at `L439` uses
  non-strict $\le 0$ against
  $y^\star(\bar{\theta}_n, x, y) = \arg\max_{z \ne y} \bar{\theta}_n(z)^\top x$
  (matching `multiClass_separable_competitor_mistake_bound`, while top-class misclassification
  `multiClass_separable_mistake_bound` requires strict $< 0$ against $y_{(1)}^\star$).
-/

public section

namespace Papers.arxiv_2110_15784

open MeasureTheory ProbabilityTheory
open scoped InnerProductSpace

section MultiClassSeparable

/-- General step-size convergence bound for multi-class active learning in the separable
regime. -/
theorem multiClass_separable_convergence_general_step
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E]
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    {k : ℕ} (hk : 2 ≤ k) [NeZero k]
    {μ ρStar B R γ : ℝ} (hμ : 0 < μ) (hρ : 1 < ρStar)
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
    (hSep : ∀ᵐ ω ∂P, ρStar ≤ ⟪θStar, multiClassDelta (xTest ω) (yTest ω)
      (multiClassCompetitor hk θStar (xTest ω) (yTest ω))⟫_ℝ)
    (hγ_pos : 0 < γ)
    (hγ_lt : γ * R ^ 2 * (1 + B * R) < 2 * min (1 / μ) ((ρStar - 1) / (1 + μ)))
    (n : ℕ) (hn : 0 < n) :
    ∫ ω, multiClassHingeLoss hk (xTest ω) (yTest ω)
        (averagedIterate (multiClassProjectedActiveIterate hk B γ θ₁ x y z) n ω) ∂P ≤
      ‖θ₁ - θStar‖ ^ 2 /
        ((2 * γ * min (1 / μ) ((ρStar - 1) / (1 + μ)) - γ ^ 2 * R ^ 2 * (1 + B * R)) * n) := by
  set c₂ : ℝ := min (1 / μ) ((ρStar - 1) / (1 + μ))
  have hNoise0 : P.real {ω |
      ⟪θStar, multiClassDelta (xTest ω) (yTest ω)
        (multiClassCompetitor hk θStar (xTest ω) (yTest ω))⟫_ℝ < ρStar} ≤ 0 := by
    have hsub : {ω |
        ⟪θStar, multiClassDelta (xTest ω) (yTest ω)
          (multiClassCompetitor hk θStar (xTest ω) (yTest ω))⟫_ℝ < ρStar} ⊆
        {ω | ¬(ρStar ≤ ⟪θStar, multiClassDelta (xTest ω) (yTest ω)
          (multiClassCompetitor hk θStar (xTest ω) (yTest ω))⟫_ℝ)} := by
      intro ω h
      change _ < ρStar at h
      change ¬(ρStar ≤ _)
      linarith
    have h0 : P {ω |
        ⟪θStar, multiClassDelta (xTest ω) (yTest ω)
          (multiClassCompetitor hk θStar (xTest ω) (yTest ω))⟫_ℝ < ρStar} = 0 :=
      measure_mono_null hsub (ae_iff.mp hSep)
    rw [measureReal_def, h0]
    simp
  set A : ℝ := 2 * γ * c₂ - γ ^ 2 * R ^ 2 * (1 + B * R)
  have hA : 0 < A := by
    have h1 : 0 < 2 * c₂ - γ * R ^ 2 * (1 + B * R) := by linarith
    have h2 : A = γ * (2 * c₂ - γ * R ^ 2 * (1 + B * R)) := by ring
    rw [h2]
    exact mul_pos hγ_pos h1
  have hRec : ∀ t < n,
      ∫ ω, ‖multiClassProjectedActiveIterate hk B γ θ₁ x y z (t + 1) ω - θStar‖ ^ 2 ∂P ≤
        ∫ ω, ‖multiClassProjectedActiveIterate hk B γ θ₁ x y z t ω - θStar‖ ^ 2 ∂P -
          A * ∫ ω, multiClassHingeLoss hk (x t ω) (y t ω)
            (multiClassProjectedActiveIterate hk B γ θ₁ x y z t ω) ∂P + 0 := by
    intro t _
    have h1 := multiClass_one_step_drift_lt P hk hμ hρ hγ_pos.le θ₁ θStar hθ₁ hθStar
      x y z xTest yTest hx hy hz hxTest hyTest hz_ae hz_cond hInd_step hIdent hR hNoise0 t
    simpa [A, c₂] using h1
  have hTel := multiClass_telescoping_of_drift P hk γ θ₁ θStar hθ₁ x y z xTest yTest
    hx hy hz hxTest hyTest hInd_step hInd_test hIdent hR n hn hA hRec
  simpa [A, c₂] using hTel

/-- Non-asymptotic $O(1/n)$ expected hinge-loss convergence of the Cesàro averaged iterate for
projected multi-class uncertainty-sampling SGD in the separable regime with step size
$\gamma = c_2 / (R^2 (1 + B R))$. -/
theorem multiClass_separable_convergence
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E]
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    {k : ℕ} (hk : 2 ≤ k) [NeZero k]
    {μ ρStar B R : ℝ} (hμ : 0 < μ) (hρ : 1 < ρStar)
    (θ₁ θStar : MultiClassWeight k E) (hθ₁ : ‖θ₁‖ ≤ B) (hθStar : ‖θStar‖ ≤ B)
    (x : ℕ → Ω → E) (y : ℕ → Ω → Fin k) (z : ℕ → Ω → ℝ)
    (xTest : Ω → E) (yTest : Ω → Fin k)
    (hx : ∀ t, Measurable (x t)) (hy : ∀ t, Measurable (y t)) (hz : ∀ t, Measurable (z t))
    (hxTest : Measurable xTest) (hyTest : Measurable yTest)
    (hR : ∀ᵐ ω ∂P, ∀ i j : Fin k, i ≠ j → ‖multiClassDelta (xTest ω) i j‖ ≤ R)
    (hSep : ∀ᵐ ω ∂P, ρStar ≤ ⟪θStar, multiClassDelta (xTest ω) (yTest ω)
      (multiClassCompetitor hk θStar (xTest ω) (yTest ω))⟫_ℝ)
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
        (min (1 / μ) ((ρStar - 1) / (1 + μ)) ^ 2 * n) := by
  intro γ
  have hB : 0 ≤ B := le_trans (norm_nonneg θ₁) hθ₁
  have hR_pos : 0 < R := pos_R_of_multiClass_sep P hk θStar hρ xTest yTest hR hSep
  set c₂ : ℝ := min (1 / μ) ((ρStar - 1) / (1 + μ))
  have hc₂_pos : 0 < c₂ := lt_min (by positivity) (div_pos (by linarith) (by positivity))
  have hden_pos : 0 < R ^ 2 * (1 + B * R) := by positivity
  have hγ_pos : 0 < γ := div_pos hc₂_pos hden_pos
  have hγ_lt : γ * R ^ 2 * (1 + B * R) < 2 * c₂ := by
    have heq : γ * R ^ 2 * (1 + B * R) = c₂ := by
      dsimp only [γ, c₂]
      field_simp
    linarith
  have hgen := multiClass_separable_convergence_general_step P hk hμ hρ θ₁ θStar hθ₁ hθStar
    x y z xTest yTest hx hy hz hxTest hyTest hz_ae hz_cond hInd_step hInd_test hIdent
    hR hSep hγ_pos hγ_lt n hn
  have hrhs :
      ‖θ₁ - θStar‖ ^ 2 / ((2 * γ * c₂ - γ ^ 2 * R ^ 2 * (1 + B * R)) * n) =
        (R ^ 2 * (1 + B * R) * ‖θ₁ - θStar‖ ^ 2) / (c₂ ^ 2 * n) := by
    dsimp only [γ, c₂]
    field_simp
    ring
  dsimp only [c₂] at hrhs ⊢
  exact hgen.trans_eq hrhs

/-- Non-asymptotic $O(1/n)$ expected hinge-loss convergence of the Cesàro averaged iterate for
projected multi-class uncertainty-sampling SGD in the separable regime with half step size
$\gamma = c_2 / (2 R^2 (1 + B R))$, yielding constant factor `4 / 3`. -/
theorem multiClass_separable_convergence_half_step
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E]
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    {k : ℕ} (hk : 2 ≤ k) [NeZero k]
    {μ ρStar B R : ℝ} (hμ : 0 < μ) (hρ : 1 < ρStar)
    (θ₁ θStar : MultiClassWeight k E) (hθ₁ : ‖θ₁‖ ≤ B) (hθStar : ‖θStar‖ ≤ B)
    (x : ℕ → Ω → E) (y : ℕ → Ω → Fin k) (z : ℕ → Ω → ℝ)
    (xTest : Ω → E) (yTest : Ω → Fin k)
    (hx : ∀ t, Measurable (x t)) (hy : ∀ t, Measurable (y t)) (hz : ∀ t, Measurable (z t))
    (hxTest : Measurable xTest) (hyTest : Measurable yTest)
    (hR : ∀ᵐ ω ∂P, ∀ i j : Fin k, i ≠ j → ‖multiClassDelta (xTest ω) i j‖ ≤ R)
    (hSep : ∀ᵐ ω ∂P, ρStar ≤ ⟪θStar, multiClassDelta (xTest ω) (yTest ω)
      (multiClassCompetitor hk θStar (xTest ω) (yTest ω))⟫_ℝ)
    (n : ℕ) (hn : 0 < n)
    (hz_ae : ∀ t, ∀ᵐ ω ∂P, z t ω = 0 ∨ z t ω = 1)
    (hz_cond : ∀ t,
      let γ : ℝ := min (1 / μ) ((ρStar - 1) / (1 + μ)) / (2 * R ^ 2 * (1 + B * R))
      P[z t | MeasurableSpace.comap
        (fun ω => (x t ω, y t ω, multiClassProjectedActiveIterate hk B γ θ₁ x y z t ω))
        inferInstance] =ᵐ[P]
      fun ω => multiClassSamplingProb hk μ
        (multiClassProjectedActiveIterate hk B γ θ₁ x y z t ω) (x t ω))
    (hInd_step : ∀ t,
      let γ : ℝ := min (1 / μ) ((ρStar - 1) / (1 + μ)) / (2 * R ^ 2 * (1 + B * R))
      (multiClassProjectedActiveIterate hk B γ θ₁ x y z t) ⟂ᵢ[P] (fun ω => (x t ω, y t ω)))
    (hInd_test : ∀ t,
      let γ : ℝ := min (1 / μ) ((ρStar - 1) / (1 + μ)) / (2 * R ^ 2 * (1 + B * R))
      (multiClassProjectedActiveIterate hk B γ θ₁ x y z t) ⟂ᵢ[P] (fun ω => (xTest ω, yTest ω)))
    (hIdent : ∀ t, IdentDistrib (fun ω => (x t ω, y t ω)) (fun ω => (xTest ω, yTest ω)) P P) :
    let γ : ℝ := min (1 / μ) ((ρStar - 1) / (1 + μ)) / (2 * R ^ 2 * (1 + B * R))
    ∫ ω, multiClassHingeLoss hk (xTest ω) (yTest ω)
        (averagedIterate (multiClassProjectedActiveIterate hk B γ θ₁ x y z) n ω) ∂P ≤
      (4 / 3) * ((R ^ 2 * (1 + B * R) * ‖θ₁ - θStar‖ ^ 2) /
        (min (1 / μ) ((ρStar - 1) / (1 + μ)) ^ 2 * n)) := by
  intro γ
  have hB : 0 ≤ B := le_trans (norm_nonneg θ₁) hθ₁
  have hR_pos : 0 < R := pos_R_of_multiClass_sep P hk θStar hρ xTest yTest hR hSep
  set c₂ : ℝ := min (1 / μ) ((ρStar - 1) / (1 + μ))
  have hc₂_pos : 0 < c₂ := lt_min (by positivity) (div_pos (by linarith) (by positivity))
  have hden_pos : 0 < 2 * R ^ 2 * (1 + B * R) := by positivity
  have hγ_pos : 0 < γ := div_pos hc₂_pos hden_pos
  have hγ_lt : γ * R ^ 2 * (1 + B * R) < 2 * c₂ := by
    have heq : γ * R ^ 2 * (1 + B * R) = c₂ / 2 := by
      dsimp only [γ, c₂]
      field_simp
    linarith
  have hgen := multiClass_separable_convergence_general_step P hk hμ hρ θ₁ θStar hθ₁ hθStar
    x y z xTest yTest hx hy hz hxTest hyTest hz_ae hz_cond hInd_step hInd_test hIdent
    hR hSep hγ_pos hγ_lt n hn
  have hrhs :
      ‖θ₁ - θStar‖ ^ 2 / ((2 * γ * c₂ - γ ^ 2 * R ^ 2 * (1 + B * R)) * n) =
        (4 / 3) * ((R ^ 2 * (1 + B * R) * ‖θ₁ - θStar‖ ^ 2) / (c₂ ^ 2 * n)) := by
    dsimp only [γ, c₂]
    field_simp
    ring
  dsimp only [c₂] at hrhs ⊢
  exact hgen.trans_eq hrhs

/-- Strict top-class misclassification probability bound for the Cesàro averaged iterate in the
separable multi-class active learning regime, retaining `1 / μ` inside
`c₂ = min (1 / μ) ((ρStar - 1) / (1 + μ))`. -/
theorem multiClass_separable_mistake_bound
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E]
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    {k : ℕ} (hk : 2 ≤ k) [NeZero k]
    {μ ρStar B R : ℝ} (hμ : 0 < μ) (hρ : 1 < ρStar)
    (θ₁ θStar : MultiClassWeight k E) (hθ₁ : ‖θ₁‖ ≤ B) (hθStar : ‖θStar‖ ≤ B)
    (x : ℕ → Ω → E) (y : ℕ → Ω → Fin k) (z : ℕ → Ω → ℝ)
    (xTest : Ω → E) (yTest : Ω → Fin k)
    (hx : ∀ t, Measurable (x t)) (hy : ∀ t, Measurable (y t)) (hz : ∀ t, Measurable (z t))
    (hxTest : Measurable xTest) (hyTest : Measurable yTest)
    (hR : ∀ᵐ ω ∂P, ∀ i j : Fin k, i ≠ j → ‖multiClassDelta (xTest ω) i j‖ ≤ R)
    (hSep : ∀ᵐ ω ∂P, ρStar ≤ ⟪θStar, multiClassDelta (xTest ω) (yTest ω)
      (multiClassCompetitor hk θStar (xTest ω) (yTest ω))⟫_ℝ)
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
        (min (1 / μ) ((ρStar - 1) / (1 + μ)) ^ 2 * n) := by
  intro γ θBar
  exact (measureReal_multiClass_misclassify_iterate_le P hk γ θ₁ hθ₁ x y z xTest yTest
    hx hy hz hxTest hyTest hR n).trans
    (multiClass_separable_convergence P hk hμ hρ θ₁ θStar hθ₁ hθStar x y z xTest yTest
      hx hy hz hxTest hyTest hR hSep n hn hz_ae hz_cond hInd_step hInd_test hIdent)

/-- Competitor-margin violation probability bound against `multiClassCompetitor` in the separable
multi-class active learning regime, retaining `1 / μ` inside
`c₂ = min (1 / μ) ((ρStar - 1) / (1 + μ))`. -/
theorem multiClass_separable_competitor_mistake_bound
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E]
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    {k : ℕ} (hk : 2 ≤ k) [NeZero k]
    {μ ρStar B R : ℝ} (hμ : 0 < μ) (hρ : 1 < ρStar)
    (θ₁ θStar : MultiClassWeight k E) (hθ₁ : ‖θ₁‖ ≤ B) (hθStar : ‖θStar‖ ≤ B)
    (x : ℕ → Ω → E) (y : ℕ → Ω → Fin k) (z : ℕ → Ω → ℝ)
    (xTest : Ω → E) (yTest : Ω → Fin k)
    (hx : ∀ t, Measurable (x t)) (hy : ∀ t, Measurable (y t)) (hz : ∀ t, Measurable (z t))
    (hxTest : Measurable xTest) (hyTest : Measurable yTest)
    (hR : ∀ᵐ ω ∂P, ∀ i j : Fin k, i ≠ j → ‖multiClassDelta (xTest ω) i j‖ ≤ R)
    (hSep : ∀ᵐ ω ∂P, ρStar ≤ ⟪θStar, multiClassDelta (xTest ω) (yTest ω)
      (multiClassCompetitor hk θStar (xTest ω) (yTest ω))⟫_ℝ)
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
        (min (1 / μ) ((ρStar - 1) / (1 + μ)) ^ 2 * n) := by
  intro γ θBar
  exact (measureReal_multiClass_competitorMisclassify_iterate_le P hk γ θ₁ hθ₁ x y z xTest yTest
    hx hy hz hxTest hyTest hR n).trans
    (multiClass_separable_convergence P hk hμ hρ θ₁ θStar hθ₁ hθStar x y z xTest yTest
      hx hy hz hxTest hyTest hR hSep n hn hz_ae hz_cond hInd_step hInd_test hIdent)

end MultiClassSeparable

end Papers.arxiv_2110_15784

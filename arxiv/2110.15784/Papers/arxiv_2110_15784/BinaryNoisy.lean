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

public import Papers.arxiv_2110_15784.BinaryUpdates

import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.IntegrableOn

/-!
# Convergence of Uncertainty Sampling for Inseparable (Noisy) Binary Classification

This module formalizes the one-step expected Lyapunov drift inequality (`Lemma 3`), the unified
$O(1/n) + O(\eta)$ convergence rate, the repaired small-$\eta$ and exact large-$\eta$
convergence guarantees (`Theorem 3`, `appendix.tex` `Eq. (52)` at `L335`), and the noisy
misclassification probability bound for ball-projected binary uncertainty-sampling SGD (`Eq. (19)`)
via `Optimization.metricProj`, from Raj and Bach (2021), *Convergence of Uncertainty Sampling for
Active Learning* (`arXiv:2110.15784v1`), Section 3.3 and Appendix C, under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2110_15784.binary_noisy_one_step_bound`: repaired `Lemma 3`
  (`lem:noisy_inter_bin`), one-step expected Lyapunov drift inequality for projected binary active
  SGD via pointwise clean/noisy event splitting.
- `Papers.arxiv_2110_15784.binary_noisy_convergence_all_eta`: unified $O(1/n) + O(\eta)$
  convergence rate for all `0 ≤ η`.
- `Papers.arxiv_2110_15784.binary_noisy_convergence_small_eta_step`: repaired `Theorem 3` Part 1
  with closed-ball projection and additive $O(\eta)$ floor.
- `Papers.arxiv_2110_15784.binary_noisy_convergence_large_eta`: `Theorem 3` Part 2 matching the
  exact `appendix.tex` `Eq. (52)` (`L335`) constant for `c₂ / (M_noise + c₂) ≤ η < 1`.
- `Papers.arxiv_2110_15784.binary_noisy_mistake_bound`: noisy misclassification probability
  bound.

## Formalization Notes

- **Conditioning and small-noise residual in Theorem 3 (`appendix.tex`, Appendix C,
  `lem:noisy_inter_bin` and `thm:noisy_binary`)**: The proof of `Lemma 3` conditions on
  $(\theta_t, x_t, y_t)$ and pulls the marginal noise probability $\eta$ outside the expectation
  of $(1 - y_t \theta_t^\top x_t)_+$, omitting the additive $O(\eta)$ error term in Part 1
  (`main_arxiv.tex` `L469`) and stating Part 1 for unprojected SGD (`Eq. (4)`). Decomposing
  pointwise into clean ($\rho^\star < y \langle \theta_\star, x \rangle$) and noisy
  ($y \langle \theta_\star, x \rangle \le \rho^\star$) events for projected SGD (`Eq. (19)`)
  yields the repaired one-step drift bound (`binary_noisy_one_step_bound`), the unified
  $O(1/n) + O(\eta)$ bound (`binary_noisy_convergence_all_eta`), the repaired small-$\eta$
  step-size bound (`binary_noisy_convergence_small_eta_step`), and the exact Part 2 bound of
  `appendix.tex` `Eq. (52)` (`binary_noisy_convergence_large_eta`).
-/

public section

namespace Papers.arxiv_2110_15784

open MeasureTheory ProbabilityTheory
open scoped InnerProductSpace

section NoisyPointwiseHelper

private lemma binarySamplingProb_mul_stepQuadCoeff_noisy_le {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {B γ μ ρStar R : ℝ} (hγ : 0 ≤ γ) (hμ : 0 < μ) (hρ : 1 < ρStar)
    {x : E} {y : ℝ} (hy : y = 1 ∨ y = -1) (hx : ‖x‖ ≤ R) {θ : E} (hθ : ‖θ‖ ≤ B)
    (θStar : E) :
    binarySamplingProb μ θ x * binaryStepQuadCoeff γ θ θStar x y ≤
      -(2 * γ * min (1 / μ) ((ρStar - 1) / (1 + μ)) -
        γ ^ 2 * R ^ 2 * max 1 (1 / μ)) * binaryHingeLoss x y θ +
      if y * ⟪θStar, x⟫_ℝ ≤ ρStar then
        2 * γ * (min (1 / μ) ((ρStar - 1) / (1 + μ)) +
          max ((1 + R * ‖θStar‖) / (1 + μ)) (R * ‖θStar‖)) * (1 + B * R)
      else 0 := by
  split_ifs with hnoisy
  · set c₁ : ℝ := max 1 (1 / μ)
    set c₂ : ℝ := min (1 / μ) ((ρStar - 1) / (1 + μ))
    set M_noise : ℝ := max ((1 + R * ‖θStar‖) / (1 + μ)) (R * ‖θStar‖)
    set ℓ : ℝ := binaryHingeLoss x y θ
    have hℓ : 0 ≤ ℓ := binaryHingeLoss_nonneg x y θ
    have hdrift : binarySamplingProb μ θ x * ℓ * (y * ⟪θ, x⟫_ℝ - y * ⟪θStar, x⟫_ℝ) ≤
        M_noise * ℓ :=
      binarySamplingProb_noisy_drift_le hμ hy hx θ θStar
    have hquad : binarySamplingProb μ θ x * ℓ ≤ c₁ :=
      binarySamplingProb_mul_hinge_le hμ hy θ
    have hx2 : ‖x‖ ^ 2 ≤ R ^ 2 :=
      (sq_le_sq₀ (norm_nonneg x) (le_trans (norm_nonneg x) hx)).mpr hx
    have h1 : 2 * γ * (binarySamplingProb μ θ x * ℓ * (y * ⟪θ, x⟫_ℝ - y * ⟪θStar, x⟫_ℝ)) ≤
        2 * γ * (M_noise * ℓ) :=
      mul_le_mul_of_nonneg_left hdrift (by positivity)
    have h2 : γ ^ 2 * ‖x‖ ^ 2 * (binarySamplingProb μ θ x * ℓ) * ℓ ≤
        γ ^ 2 * R ^ 2 * c₁ * ℓ := by
      have hmul : ‖x‖ ^ 2 * (binarySamplingProb μ θ x * ℓ) ≤ R ^ 2 * c₁ :=
        mul_le_mul hx2 hquad
          (mul_nonneg (binarySamplingProb_pos hμ.le θ x).le hℓ) (sq_nonneg R)
      have hmul2 : γ ^ 2 * (‖x‖ ^ 2 * (binarySamplingProb μ θ x * ℓ)) * ℓ ≤
          γ ^ 2 * (R ^ 2 * c₁) * ℓ :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hmul (sq_nonneg γ)) hℓ
      linarith
    have hℓ_bound : ℓ ≤ 1 + B * R := by
      have hle := binaryHingeLoss_le_one_add_mul (x := x) (θ := θ) hy
      have hBR : ‖θ‖ * ‖x‖ ≤ B * R :=
        mul_le_mul hθ hx (norm_nonneg x) (le_trans (norm_nonneg θ) hθ)
      linarith
    have hc₂_nonneg : 0 ≤ c₂ :=
      le_min (by positivity) (div_nonneg (by linarith) (by positivity))
    have hM_nonneg : 0 ≤ M_noise :=
      le_trans (mul_nonneg (le_trans (norm_nonneg x) hx) (norm_nonneg θStar)) (le_max_right _ _)
    have herr : 2 * γ * (c₂ + M_noise) * ℓ ≤ 2 * γ * (c₂ + M_noise) * (1 + B * R) :=
      mul_le_mul_of_nonneg_left hℓ_bound (by positivity)
    have hid : binarySamplingProb μ θ x * binaryStepQuadCoeff γ θ θStar x y =
        2 * γ * (binarySamplingProb μ θ x * ℓ * (y * ⟪θ, x⟫_ℝ - y * ⟪θStar, x⟫_ℝ)) +
          γ ^ 2 * ‖x‖ ^ 2 * (binarySamplingProb μ θ x * ℓ) * ℓ := by
      rw [binaryStepQuadCoeff_def]
      simp only [ℓ]
      ring
    linarith
  · rw [add_zero]
    exact binarySamplingProb_mul_stepQuadCoeff_clean_le hγ hμ hρ hy hx θ θStar
      (le_of_not_ge hnoisy)

end NoisyPointwiseHelper

section NoisyBinary

variable {Ω : Type*} [mΩ : MeasurableSpace Ω]

/-- One-step expected Lyapunov drift inequality for ball-projected binary uncertainty-sampling
SGD in the inseparable (noisy) regime via pointwise clean/noisy event splitting. -/
theorem binary_noisy_one_step_bound
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E]
    (P : Measure Ω) [IsProbabilityMeasure P]
    {B γ μ ρStar R η : ℝ} (hγ : 0 ≤ γ) (hμ : 0 < μ) (hρ : 1 < ρStar)
    {θ₁ θStar : E} (hθ₁ : ‖θ₁‖ ≤ B) (hθStar : ‖θStar‖ ≤ B)
    (x : ℕ → Ω → E) (y z : ℕ → Ω → ℝ)
    (xTest : Ω → E) (yTest : Ω → ℝ)
    (hx : ∀ s, Measurable (x s)) (hy : ∀ s, Measurable (y s)) (hz : ∀ s, Measurable (z s))
    (hxTest : Measurable xTest) (hyTest : Measurable yTest)
    (hxTest_bound : ∀ᵐ ω ∂P, ‖xTest ω‖ ≤ R)
    (hyTest_bin : ∀ᵐ ω ∂P, yTest ω = 1 ∨ yTest ω = -1)
    (hNoisy : P.real {ω | yTest ω * ⟪θStar, xTest ω⟫_ℝ ≤ ρStar} ≤ η)
    (t : ℕ)
    (hz_bin : ∀ᵐ ω ∂P, z t ω = 0 ∨ z t ω = 1)
    (hz_cond :
      let θ := binaryProjectedActiveIterate B γ θ₁ x y z
      P[z t | MeasurableSpace.comap (fun ω => (θ t ω, x t ω, y t ω)) inferInstance] =ᵐ[P]
        fun ω => binarySamplingProb μ (θ t ω) (x t ω))
    (hInd : binaryProjectedActiveIterate B γ θ₁ x y z t ⟂ᵢ[P] fun ω => (x t ω, y t ω))
    (hIdent : IdentDistrib (fun ω => (x t ω, y t ω)) (fun ω => (xTest ω, yTest ω)) P P) :
    let c₁ : ℝ := max 1 (1 / μ)
    let c₂ : ℝ := min (1 / μ) ((ρStar - 1) / (1 + μ))
    let M_noise : ℝ := max ((1 + R * ‖θStar‖) / (1 + μ)) (R * ‖θStar‖)
    let θ := binaryProjectedActiveIterate B γ θ₁ x y z
    ∫ ω, ‖θ (t + 1) ω - θStar‖ ^ 2 ∂P ≤
      ∫ ω, ‖θ t ω - θStar‖ ^ 2 ∂P -
        (2 * γ * c₂ - γ ^ 2 * R ^ 2 * c₁) *
          ∫ ω, binaryHingeLoss (x t ω) (y t ω) (θ t ω) ∂P +
        2 * γ * (c₂ + M_noise) * (1 + B * R) * η := by
  intro c₁ c₂ M_noise θ
  have hWTest : Measurable (fun ω => (xTest ω, yTest ω)) := hxTest.prodMk hyTest
  have hWt : Measurable (fun ω => (x t ω, y t ω)) := (hx t).prodMk (hy t)
  have hx_t : ∀ᵐ ω ∂P, ‖x t ω‖ ≤ R :=
    binary_ae_of_identDistrib hWt hWTest hIdent
      (isClosed_le (continuous_norm.comp continuous_fst) continuous_const).measurableSet
      hxTest_bound
  have hy_t : ∀ᵐ ω ∂P, y t ω = 1 ∨ y t ω = -1 :=
    binary_ae_of_identDistrib hWt hWTest hIdent
      ((isClosed_eq continuous_snd continuous_const).union
        (isClosed_eq continuous_snd continuous_const)).measurableSet
      hyTest_bin
  have hR_nonneg : 0 ≤ R := nonneg_R_of_binary_ae_bound P hxTest_bound
  have hθ_meas : ∀ s, Measurable (θ s) :=
    measurable_binaryProjectedActiveIterate B γ θ₁ x y z hx hy hz
  have hθ_bound : ∀ s, ∃ M : ℝ, 0 ≤ M ∧ ∀ᵐ ω ∂P, ‖θ s ω‖ ≤ M := fun s =>
    ⟨B, le_trans (norm_nonneg θ₁) hθ₁,
      ae_of_all P fun ω => norm_binaryProjectedActiveIterate_le γ hθ₁ x y z s ω⟩
  have hS_meas : MeasurableSet {u : E | ‖u‖ ≤ B} :=
    (isClosed_le continuous_norm continuous_const).measurableSet
  have hθS : ∀ᵐ ω ∂P, θ t ω ∈ {u : E | ‖u‖ ≤ B} :=
    ae_of_all P fun ω => norm_binaryProjectedActiveIterate_le γ hθ₁ x y z t ω
  refine binary_one_step_drift_general P hμ θStar θ x y z hθ_meas hx hy hz hθ_bound t
    hx_t hy_t hz_bin
    (fun ω hyω hzω => by
      dsimp only [θ]
      rw [binaryProjectedActiveIterate_succ]
      exact norm_binaryProjectedActiveStep_sub_sq_le γ (θ t ω) θStar (x t ω) hθStar hyω hzω)
    hz_cond hInd {u : E | ‖u‖ ≤ B} hS_meas hθS fun u hu => ?_
  have hu_bound : ∀ᵐ ω ∂P, ‖(fun _ : Ω => u) ω‖ ≤ ‖u‖ := ae_of_all P fun _ => le_rfl
  have hL_u : Integrable (fun ω => binaryHingeLoss (x t ω) (y t ω) u) P :=
    integrable_binaryHinge_of_bound P measurable_const (hx t) (hy t) hu_bound hx_t hy_t
  have hq_u : Integrable (fun ω => binaryStepQuadCoeff γ u θStar (x t ω) (y t ω)) P :=
    integrable_binaryStepQuadCoeff P γ θStar measurable_const (hx t) (hy t) hu_bound hx_t hy_t
  have hΦ_u : Integrable
      (fun ω => binarySamplingProb μ u (x t ω) *
        binaryStepQuadCoeff γ u θStar (x t ω) (y t ω)) P := by
    have hm_Φ : Measurable
        (fun ω => binarySamplingProb μ u (x t ω) *
          binaryStepQuadCoeff γ u θStar (x t ω) (y t ω)) :=
      ((measurable_binarySamplingProb hμ.le).comp (measurable_const.prodMk (hx t))).mul
        ((continuous_binaryStepQuadCoeff γ θStar).measurable.comp
          (measurable_const.prodMk ((hx t).prodMk (hy t))))
    refine hq_u.abs.mono' hm_Φ.aestronglyMeasurable (ae_of_all P fun ω => ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (binarySamplingProb_pos hμ.le _ _).le]
    exact mul_le_of_le_one_left (abs_nonneg _) (binarySamplingProb_le_one hμ.le _ _)
  let A : ℝ := 2 * γ * c₂ - γ ^ 2 * R ^ 2 * c₁
  let C_err : ℝ := 2 * γ * (c₂ + M_noise) * (1 + B * R)
  let E_noisy : Set Ω := {ω | y t ω * ⟪θStar, x t ω⟫_ℝ ≤ ρStar}
  have hE_meas : MeasurableSet E_noisy :=
    measurableSet_le
      ((hy t).mul (continuous_inner.measurable.comp (measurable_const.prodMk (hx t))))
      measurable_const
  have hInd_int : Integrable (fun ω => C_err * Set.indicator E_noisy 1 ω) P :=
    ((integrable_const (1 : ℝ)).indicator hE_meas).const_mul C_err
  have hae : ∀ᵐ ω ∂P,
      binarySamplingProb μ u (x t ω) * binaryStepQuadCoeff γ u θStar (x t ω) (y t ω) ≤
        -A * binaryHingeLoss (x t ω) (y t ω) u +
          C_err * Set.indicator E_noisy 1 ω := by
    filter_upwards [hx_t, hy_t] with ω hxω hyω
    have hpt := binarySamplingProb_mul_stepQuadCoeff_noisy_le hγ hμ hρ hyω hxω hu θStar
    by_cases hmem : y t ω * ⟪θStar, x t ω⟫_ℝ ≤ ρStar
    · have hmem' : ω ∈ E_noisy := hmem
      simp only [hmem, ↓reduceIte, Set.indicator_of_mem hmem', Pi.one_apply, mul_one] at hpt ⊢
      exact hpt
    · have hmem' : ω ∉ E_noisy := hmem
      simp only [hmem, ↓reduceIte, Set.indicator_of_notMem hmem', mul_zero] at hpt ⊢
      exact hpt
  have hint := (integral_mono_ae hΦ_u ((hL_u.const_mul (-A)).add hInd_int) hae).trans_eq
    (integral_add (hL_u.const_mul (-A)) hInd_int)
  rw [integral_const_mul, integral_const_mul, integral_indicator_one hE_meas] at hint
  have hPreal_eq : P.real E_noisy = P.real {ω | yTest ω * ⟪θStar, xTest ω⟫_ℝ ≤ ρStar} :=
    binary_measureReal_eq_of_identDistrib hWt hWTest hIdent
      (isClosed_le (continuous_snd.mul (continuous_const.inner continuous_fst))
        continuous_const).measurableSet
  have hc₂_nonneg : 0 ≤ c₂ :=
    le_min (by positivity) (div_nonneg (by linarith) (by positivity))
  have hM_nonneg : 0 ≤ M_noise :=
    le_trans (mul_nonneg hR_nonneg (norm_nonneg θStar)) (le_max_right _ _)
  have hB : 0 ≤ B := le_trans (norm_nonneg θ₁) hθ₁
  have hC_nonneg : 0 ≤ C_err := by positivity
  have hErr_le : C_err * P.real E_noisy ≤ C_err * η :=
    mul_le_mul_of_nonneg_left (hPreal_eq ▸ hNoisy) hC_nonneg
  linarith

private lemma binary_noisy_convergence_of_step
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E]
    (P : Measure Ω) [IsProbabilityMeasure P]
    {B γ μ ρStar R η : ℝ} (hγ : 0 ≤ γ) (hμ : 0 < μ) (hρ : 1 < ρStar)
    {θ₁ θStar : E} (hθ₁ : ‖θ₁‖ ≤ B) (hθStar : ‖θStar‖ ≤ B)
    (x : ℕ → Ω → E) (y z : ℕ → Ω → ℝ)
    (xTest : Ω → E) (yTest : Ω → ℝ)
    (hx : ∀ t, Measurable (x t)) (hy : ∀ t, Measurable (y t)) (hz : ∀ t, Measurable (z t))
    (hxTest : Measurable xTest) (hyTest : Measurable yTest)
    (hxTest_bound : ∀ᵐ ω ∂P, ‖xTest ω‖ ≤ R)
    (hyTest_bin : ∀ᵐ ω ∂P, yTest ω = 1 ∨ yTest ω = -1)
    (hNoisy : P.real {ω | yTest ω * ⟪θStar, xTest ω⟫_ℝ ≤ ρStar} ≤ η)
    (hz_bin : ∀ t, ∀ᵐ ω ∂P, z t ω = 0 ∨ z t ω = 1)
    (hz_cond : ∀ t,
      let θ := binaryProjectedActiveIterate B γ θ₁ x y z
      P[z t | MeasurableSpace.comap (fun ω => (θ t ω, x t ω, y t ω)) inferInstance] =ᵐ[P]
        fun ω => binarySamplingProb μ (θ t ω) (x t ω))
    (hInd_step : ∀ t,
      binaryProjectedActiveIterate B γ θ₁ x y z t ⟂ᵢ[P] fun ω => (x t ω, y t ω))
    (hInd_test : ∀ t,
      binaryProjectedActiveIterate B γ θ₁ x y z t ⟂ᵢ[P] fun ω => (xTest ω, yTest ω))
    (hIdent : ∀ t,
      IdentDistrib (fun ω => (x t ω, y t ω)) (fun ω => (xTest ω, yTest ω)) P P)
    {n : ℕ} (hn : 0 < n)
    (hA_pos : 0 < 2 * γ * min (1 / μ) ((ρStar - 1) / (1 + μ)) -
      γ ^ 2 * R ^ 2 * max 1 (1 / μ)) :
    let c₁ : ℝ := max 1 (1 / μ)
    let c₂ : ℝ := min (1 / μ) ((ρStar - 1) / (1 + μ))
    let M_noise : ℝ := max ((1 + R * ‖θStar‖) / (1 + μ)) (R * ‖θStar‖)
    let A : ℝ := 2 * γ * c₂ - γ ^ 2 * R ^ 2 * c₁
    ∫ ω, binaryHingeLoss (xTest ω) (yTest ω)
      (averagedIterate (binaryProjectedActiveIterate B γ θ₁ x y z) n ω) ∂P ≤
      ‖θ₁ - θStar‖ ^ 2 / (A * n) + (2 * γ * (c₂ + M_noise) * (1 + B * R) * η) / A := by
  intro c₁ c₂ M_noise A
  have hB : 0 ≤ B := le_trans (norm_nonneg θ₁) hθ₁
  let θ := binaryProjectedActiveIterate B γ θ₁ x y z
  have hθ_meas : ∀ t, Measurable (θ t) :=
    measurable_binaryProjectedActiveIterate B γ θ₁ x y z hx hy hz
  have hWTest : Measurable (fun ω => (xTest ω, yTest ω)) := hxTest.prodMk hyTest
  have hW : ∀ t, Measurable (fun ω => (x t ω, y t ω)) := fun t => (hx t).prodMk (hy t)
  have hx_bound : ∀ t, ∀ᵐ ω ∂P, ‖x t ω‖ ≤ R :=
    binary_x_bound_of_identDistrib hx hy hxTest hyTest hIdent hxTest_bound
  have hy_bin : ∀ t, ∀ᵐ ω ∂P, y t ω = 1 ∨ y t ω = -1 :=
    binary_y_bin_of_identDistrib hx hy hxTest hyTest hIdent hyTest_bin
  have hθ_bound : ∀ t, ∃ M : ℝ, 0 ≤ M ∧ ∀ᵐ ω ∂P, ‖θ t ω‖ ≤ M := fun t =>
    ⟨B, hB, ae_of_all P fun ω => norm_binaryProjectedActiveIterate_le γ hθ₁ x y z t ω⟩
  have hInt_avg : Integrable
      (fun ω => binaryHingeLoss (xTest ω) (yTest ω) (averagedIterate θ n ω)) P :=
    integrable_binaryHinge_averagedIterate P θ hθ_meas hθ_bound xTest yTest hxTest hyTest
      hxTest_bound hyTest_bin n
  have hInt_step : ∀ t < n,
      Integrable (fun ω => binaryHingeLoss (x t ω) (y t ω) (θ t ω)) P := fun t _ =>
    integrable_binaryHinge_of_bound P (hθ_meas t) (hx t) (hy t)
      (ae_of_all P fun ω => norm_binaryProjectedActiveIterate_le γ hθ₁ x y z t ω)
      (hx_bound t) (hy_bin t)
  have hLoss_conv :
      ∀ s : E × ℝ, ConvexOn ℝ Set.univ (fun u : E => binaryHingeLoss s.1 s.2 u) :=
    fun s => convexOn_binaryHingeLoss s.1 s.2
  let D : ℕ → ℝ := fun t => ∫ ω, ‖θ t ω - θStar‖ ^ 2 ∂P
  have hD_nonneg : 0 ≤ D n := integral_nonneg fun _ => sq_nonneg _
  have hRec : ∀ t < n,
      D (t + 1) ≤ D t - A * (∫ ω, binaryHingeLoss (x t ω) (y t ω) (θ t ω) ∂P) +
        2 * γ * (c₂ + M_noise) * (1 + B * R) * η := fun t _ =>
    binary_noisy_one_step_bound P hγ hμ hρ hθ₁ hθStar x y z xTest yTest hx hy hz
      hxTest hyTest hxTest_bound hyTest_bin hNoisy t (hz_bin t) (hz_cond t)
      (hInd_step t) (hIdent t)
  have hTel := telescoping_averaged_loss_bound P θ (fun t ω => (x t ω, y t ω))
    (fun ω => (xTest ω, yTest ω)) hθ_meas hW hWTest hInd_step hInd_test hIdent
    (fun u s => binaryHingeLoss s.1 s.2 u) measurable_binaryHingeLoss_swap hLoss_conv n hn
    hInt_avg hInt_step D hD_nonneg hA_pos hRec
  have hD0 : D 0 = ‖θ₁ - θStar‖ ^ 2 := by
    simp [D, θ]
  rwa [hD0] at hTel

/-- Unified repaired convergence rate `O(1 / n) + O(η)` for ball-projected binary
uncertainty-sampling SGD valid for all noise levels `0 ≤ η`, handling `0 < R` and `R = 0`
automatically without an extra `0 < R` hypothesis. -/
theorem binary_noisy_convergence_all_eta
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E]
    (P : Measure Ω) [IsProbabilityMeasure P]
    {B μ ρStar R η : ℝ} (hμ : 0 < μ) (hρ : 1 < ρStar)
    {θ₁ θStar : E} (hθ₁ : ‖θ₁‖ ≤ B) (hθStar : ‖θStar‖ ≤ B)
    (x : ℕ → Ω → E) (y z : ℕ → Ω → ℝ)
    (xTest : Ω → E) (yTest : Ω → ℝ)
    (hx : ∀ t, Measurable (x t)) (hy : ∀ t, Measurable (y t)) (hz : ∀ t, Measurable (z t))
    (hxTest : Measurable xTest) (hyTest : Measurable yTest)
    (hxTest_bound : ∀ᵐ ω ∂P, ‖xTest ω‖ ≤ R)
    (hyTest_bin : ∀ᵐ ω ∂P, yTest ω = 1 ∨ yTest ω = -1)
    (hNoisy : P.real {ω | yTest ω * ⟪θStar, xTest ω⟫_ℝ ≤ ρStar} ≤ η)
    (hz_bin : ∀ t, ∀ᵐ ω ∂P, z t ω = 0 ∨ z t ω = 1)
    (hz_cond : ∀ t,
      let γ : ℝ := min (1 / μ) ((ρStar - 1) / (1 + μ)) / (R ^ 2 * max 1 (1 / μ))
      let θ := binaryProjectedActiveIterate B γ θ₁ x y z
      P[z t | MeasurableSpace.comap (fun ω => (θ t ω, x t ω, y t ω)) inferInstance] =ᵐ[P]
        fun ω => binarySamplingProb μ (θ t ω) (x t ω))
    (hInd_step : ∀ t,
      let γ : ℝ := min (1 / μ) ((ρStar - 1) / (1 + μ)) / (R ^ 2 * max 1 (1 / μ))
      binaryProjectedActiveIterate B γ θ₁ x y z t ⟂ᵢ[P] fun ω => (x t ω, y t ω))
    (hInd_test : ∀ t,
      let γ : ℝ := min (1 / μ) ((ρStar - 1) / (1 + μ)) / (R ^ 2 * max 1 (1 / μ))
      binaryProjectedActiveIterate B γ θ₁ x y z t ⟂ᵢ[P] fun ω => (xTest ω, yTest ω))
    (hIdent : ∀ t,
      IdentDistrib (fun ω => (x t ω, y t ω)) (fun ω => (xTest ω, yTest ω)) P P)
    {n : ℕ} (hn : 0 < n) :
    let c₁ : ℝ := max 1 (1 / μ)
    let c₂ : ℝ := min (1 / μ) ((ρStar - 1) / (1 + μ))
    let M_noise : ℝ := max ((1 + R * ‖θStar‖) / (1 + μ)) (R * ‖θStar‖)
    let γ : ℝ := c₂ / (R ^ 2 * c₁)
    ∫ ω, binaryHingeLoss (xTest ω) (yTest ω)
      (averagedIterate (binaryProjectedActiveIterate B γ θ₁ x y z) n ω) ∂P ≤
      (R ^ 2 * c₁ * ‖θ₁ - θStar‖ ^ 2) / (c₂ ^ 2 * n) +
        (2 * (c₂ + M_noise) * (1 + B * R) / c₂) * η := by
  intro c₁ c₂ M_noise γ
  have hR0 : 0 ≤ R := nonneg_R_of_binary_ae_bound P hxTest_bound
  have hc₁ : 0 < c₁ := lt_of_lt_of_le zero_lt_one (le_max_left 1 (1 / μ))
  have hc₂ : 0 < c₂ := lt_min (by positivity) (div_pos (by linarith) (by positivity))
  rcases lt_or_eq_of_le hR0 with hR | rfl
  · have hγ : 0 ≤ γ := by positivity
    have hA_eq : 2 * γ * c₂ - γ ^ 2 * R ^ 2 * c₁ = c₂ ^ 2 / (R ^ 2 * c₁) := by
      simp only [γ]
      field_simp
      ring
    have hA_pos : 0 < 2 * γ * c₂ - γ ^ 2 * R ^ 2 * c₁ := by
      rw [hA_eq]
      positivity
    have hConv := binary_noisy_convergence_of_step P hγ hμ hρ hθ₁ hθStar x y z xTest yTest
      hx hy hz hxTest hyTest hxTest_bound hyTest_bin hNoisy hz_bin hz_cond hInd_step hInd_test
      hIdent hn hA_pos
    have hRHS :
        ‖θ₁ - θStar‖ ^ 2 / ((2 * γ * c₂ - γ ^ 2 * R ^ 2 * c₁) * n) +
          (2 * γ * (c₂ + M_noise) * (1 + B * R) * η) / (2 * γ * c₂ - γ ^ 2 * R ^ 2 * c₁) =
        (R ^ 2 * c₁ * ‖θ₁ - θStar‖ ^ 2) / (c₂ ^ 2 * n) +
          (2 * (c₂ + M_noise) * (1 + B * R) / c₂) * η := by
      rw [hA_eq]
      simp only [γ]
      field_simp
    exact hConv.trans_eq hRHS
  · have hη1 : 1 ≤ η := by
      by_contra hlt
      push Not at hlt
      have hpos := pos_R_of_binary_noise_lt_one P (by linarith) hlt θStar hxTest_bound hNoisy
      exact lt_irrefl 0 hpos
    have hB : 0 ≤ B := le_trans (norm_nonneg θ₁) hθ₁
    have hLHS :
        ∫ ω, binaryHingeLoss (xTest ω) (yTest ω)
          (averagedIterate (binaryProjectedActiveIterate B γ θ₁ x y z) n ω) ∂P = 1 := by
      have hae : (fun ω => binaryHingeLoss (xTest ω) (yTest ω)
          (averagedIterate (binaryProjectedActiveIterate B γ θ₁ x y z) n ω)) =ᵐ[P]
          fun _ => (1 : ℝ) := by
        filter_upwards [hxTest_bound] with ω hxω
        have hx0 : ‖xTest ω‖ = 0 := le_antisymm hxω (norm_nonneg _)
        rw [norm_eq_zero.mp hx0, binaryHingeLoss_def, inner_zero_right, mul_zero, sub_zero]
        norm_num
      rw [integral_congr_ae hae, integral_const, Measure.real_def, measure_univ,
        ENNReal.toReal_one, smul_eq_mul, mul_one]
    have hM_nonneg : 0 ≤ M_noise :=
      le_trans (mul_nonneg le_rfl (norm_nonneg θStar)) (le_max_right _ _)
    have hdiv_ge : 1 ≤ (c₂ + M_noise) / c₂ :=
      (one_le_div hc₂).mpr (le_add_of_nonneg_right hM_nonneg)
    have hRHS_ge : 2 ≤ (0 ^ 2 * c₁ * ‖θ₁ - θStar‖ ^ 2) / (c₂ ^ 2 * n) +
        (2 * (c₂ + M_noise) * (1 + B * 0) / c₂) * η := by
      have h1 : 2 ≤ 2 * (c₂ + M_noise) * (1 + B * 0) / c₂ := by
        have : 2 * (c₂ + M_noise) * (1 + B * 0) / c₂ = 2 * ((c₂ + M_noise) / c₂) := by ring
        rw [this]
        linarith
      have h2 : 2 * 1 ≤ (2 * (c₂ + M_noise) * (1 + B * 0) / c₂) * η :=
        mul_le_mul h1 hη1 zero_le_one (by linarith)
      simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_mul, zero_div,
        zero_add]
      linarith
    linarith

/-- Small-noise convergence guarantee for ball-projected binary uncertainty-sampling SGD with
additive `O(η)` floor using step size `((1 - η) * c₂ - η * M_noise) / (R ^ 2 * c₁)`, deriving
`0 < R` automatically when `η < c₂ / (M_noise + c₂)`. -/
theorem binary_noisy_convergence_small_eta_step
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E]
    (P : Measure Ω) [IsProbabilityMeasure P]
    {B μ ρStar R η : ℝ} (hμ : 0 < μ) (hρ : 1 < ρStar)
    {θ₁ θStar : E} (hθ₁ : ‖θ₁‖ ≤ B) (hθStar : ‖θStar‖ ≤ B)
    (x : ℕ → Ω → E) (y z : ℕ → Ω → ℝ)
    (xTest : Ω → E) (yTest : Ω → ℝ)
    (hx : ∀ t, Measurable (x t)) (hy : ∀ t, Measurable (y t)) (hz : ∀ t, Measurable (z t))
    (hxTest : Measurable xTest) (hyTest : Measurable yTest)
    (hxTest_bound : ∀ᵐ ω ∂P, ‖xTest ω‖ ≤ R)
    (hyTest_bin : ∀ᵐ ω ∂P, yTest ω = 1 ∨ yTest ω = -1)
    (hNoisy : P.real {ω | yTest ω * ⟪θStar, xTest ω⟫_ℝ ≤ ρStar} ≤ η)
    (hη :
      let c₂ : ℝ := min (1 / μ) ((ρStar - 1) / (1 + μ))
      let M_noise : ℝ := max ((1 + R * ‖θStar‖) / (1 + μ)) (R * ‖θStar‖)
      η < c₂ / (M_noise + c₂))
    (hz_bin : ∀ t, ∀ᵐ ω ∂P, z t ω = 0 ∨ z t ω = 1)
    (hz_cond : ∀ t,
      let c₁ : ℝ := max 1 (1 / μ)
      let c₂ : ℝ := min (1 / μ) ((ρStar - 1) / (1 + μ))
      let M_noise : ℝ := max ((1 + R * ‖θStar‖) / (1 + μ)) (R * ‖θStar‖)
      let γ : ℝ := ((1 - η) * c₂ - η * M_noise) / (R ^ 2 * c₁)
      let θ := binaryProjectedActiveIterate B γ θ₁ x y z
      P[z t | MeasurableSpace.comap (fun ω => (θ t ω, x t ω, y t ω)) inferInstance] =ᵐ[P]
        fun ω => binarySamplingProb μ (θ t ω) (x t ω))
    (hInd_step : ∀ t,
      let c₁ : ℝ := max 1 (1 / μ)
      let c₂ : ℝ := min (1 / μ) ((ρStar - 1) / (1 + μ))
      let M_noise : ℝ := max ((1 + R * ‖θStar‖) / (1 + μ)) (R * ‖θStar‖)
      let γ : ℝ := ((1 - η) * c₂ - η * M_noise) / (R ^ 2 * c₁)
      binaryProjectedActiveIterate B γ θ₁ x y z t ⟂ᵢ[P] fun ω => (x t ω, y t ω))
    (hInd_test : ∀ t,
      let c₁ : ℝ := max 1 (1 / μ)
      let c₂ : ℝ := min (1 / μ) ((ρStar - 1) / (1 + μ))
      let M_noise : ℝ := max ((1 + R * ‖θStar‖) / (1 + μ)) (R * ‖θStar‖)
      let γ : ℝ := ((1 - η) * c₂ - η * M_noise) / (R ^ 2 * c₁)
      binaryProjectedActiveIterate B γ θ₁ x y z t ⟂ᵢ[P] fun ω => (xTest ω, yTest ω))
    (hIdent : ∀ t,
      IdentDistrib (fun ω => (x t ω, y t ω)) (fun ω => (xTest ω, yTest ω)) P P)
    {n : ℕ} (hn : 0 < n) :
    let c₁ : ℝ := max 1 (1 / μ)
    let c₂ : ℝ := min (1 / μ) ((ρStar - 1) / (1 + μ))
    let M_noise : ℝ := max ((1 + R * ‖θStar‖) / (1 + μ)) (R * ‖θStar‖)
    let γ : ℝ := ((1 - η) * c₂ - η * M_noise) / (R ^ 2 * c₁)
    ∫ ω, binaryHingeLoss (xTest ω) (yTest ω)
      (averagedIterate (binaryProjectedActiveIterate B γ θ₁ x y z) n ω) ∂P ≤
      (R ^ 2 * c₁ * ‖θ₁ - θStar‖ ^ 2) / (((1 - η) * c₂ - η * M_noise) ^ 2 * n) +
        (2 * (c₂ + M_noise) * (1 + B * R) / c₂) * η := by
  intro c₁ c₂ M_noise γ
  have hB : 0 ≤ B := le_trans (norm_nonneg θ₁) hθ₁
  have hc₁ : 0 < c₁ := lt_of_lt_of_le zero_lt_one (le_max_left 1 (1 / μ))
  have hc₂ : 0 < c₂ := lt_min (by positivity) (div_pos (by linarith) (by positivity))
  have hR0 : 0 ≤ R := nonneg_R_of_binary_ae_bound P hxTest_bound
  have hM_nonneg : 0 ≤ M_noise :=
    le_trans (mul_nonneg hR0 (norm_nonneg θStar)) (le_max_right _ _)
  have hsum_pos : 0 < M_noise + c₂ := by positivity
  have hη_lt_one : η < 1 :=
    lt_of_lt_of_le hη (div_le_one_of_le₀ (le_add_of_nonneg_left hM_nonneg) hsum_pos.le)
  have hR : 0 < R :=
    pos_R_of_binary_noise_lt_one P (by linarith) hη_lt_one θStar hxTest_bound hNoisy
  have hη0 : 0 ≤ η := le_trans measureReal_nonneg hNoisy
  set Γ : ℝ := (1 - η) * c₂ - η * M_noise
  have hΓ_pos : 0 < Γ := by
    have hmul : η * (M_noise + c₂) < c₂ := (lt_div_iff₀ hsum_pos).mp hη
    linarith
  have hΓ_le : Γ ≤ c₂ := by
    have h1 : 0 ≤ η * c₂ := mul_nonneg hη0 hc₂.le
    have h2 : 0 ≤ η * M_noise := mul_nonneg hη0 hM_nonneg
    linarith
  have hγ : 0 ≤ γ := by positivity
  have hA_eq : 2 * γ * c₂ - γ ^ 2 * R ^ 2 * c₁ = Γ * (2 * c₂ - Γ) / (R ^ 2 * c₁) := by
    simp only [γ, Γ]
    field_simp
  have h2cΓ : c₂ ≤ 2 * c₂ - Γ := by linarith
  have hA_pos : 0 < 2 * γ * c₂ - γ ^ 2 * R ^ 2 * c₁ := by
    rw [hA_eq]
    have h2pos : 0 < 2 * c₂ - Γ := lt_of_lt_of_le hc₂ h2cΓ
    positivity
  have hConv := binary_noisy_convergence_of_step P hγ hμ hρ hθ₁ hθStar x y z xTest yTest
    hx hy hz hxTest hyTest hxTest_bound hyTest_bin hNoisy hz_bin hz_cond hInd_step hInd_test
    hIdent hn hA_pos
  have hA_ge1 : Γ ^ 2 / (R ^ 2 * c₁) ≤ 2 * γ * c₂ - γ ^ 2 * R ^ 2 * c₁ := by
    rw [hA_eq]
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    have hΓ2 : Γ * Γ ≤ Γ * (2 * c₂ - Γ) :=
      mul_le_mul_of_nonneg_left (le_trans hΓ_le h2cΓ) hΓ_pos.le
    linarith
  have hA_ge2 : Γ * c₂ / (R ^ 2 * c₁) ≤ 2 * γ * c₂ - γ ^ 2 * R ^ 2 * c₁ := by
    rw [hA_eq]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left h2cΓ hΓ_pos.le) (by positivity)
  have hterm1 :
      ‖θ₁ - θStar‖ ^ 2 / ((2 * γ * c₂ - γ ^ 2 * R ^ 2 * c₁) * n) ≤
        (R ^ 2 * c₁ * ‖θ₁ - θStar‖ ^ 2) / (Γ ^ 2 * n) := by
    have hden_pos : 0 < Γ ^ 2 / (R ^ 2 * c₁) * n := by positivity
    have hdiv := div_le_div_of_nonneg_left (sq_nonneg ‖θ₁ - θStar‖) hden_pos
      (mul_le_mul_of_nonneg_right hA_ge1 (Nat.cast_nonneg n))
    have heq : ‖θ₁ - θStar‖ ^ 2 / (Γ ^ 2 / (R ^ 2 * c₁) * n) =
        (R ^ 2 * c₁ * ‖θ₁ - θStar‖ ^ 2) / (Γ ^ 2 * n) := by
      field_simp
    exact hdiv.trans_eq heq
  have hterm2 :
      (2 * γ * (c₂ + M_noise) * (1 + B * R) * η) / (2 * γ * c₂ - γ ^ 2 * R ^ 2 * c₁) ≤
        (2 * (c₂ + M_noise) * (1 + B * R) / c₂) * η := by
    have hnum_nonneg : 0 ≤ 2 * γ * (c₂ + M_noise) * (1 + B * R) * η := by positivity
    have hden_pos : 0 < Γ * c₂ / (R ^ 2 * c₁) := by positivity
    have hdiv := div_le_div_of_nonneg_left hnum_nonneg hden_pos hA_ge2
    have hΓ_ne : (1 - η) * c₂ - η * M_noise ≠ 0 := hΓ_pos.ne'
    have heq : (2 * γ * (c₂ + M_noise) * (1 + B * R) * η) / (Γ * c₂ / (R ^ 2 * c₁)) =
        (2 * (c₂ + M_noise) * (1 + B * R) / c₂) * η := by
      simp only [γ, Γ]
      field_simp
    exact hdiv.trans_eq heq
  exact le_trans hConv (add_le_add hterm1 hterm2)

/-- Large-noise convergence guarantee for ball-projected binary uncertainty-sampling SGD in the
regime `c₂ / (M_noise + c₂) ≤ η < 1` with step size `(1 - η) * c₂ / (R ^ 2 * c₁)`, deriving
`0 < R` automatically from `η < 1`. -/
theorem binary_noisy_convergence_large_eta
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E]
    (P : Measure Ω) [IsProbabilityMeasure P]
    {B μ ρStar R η : ℝ} (hμ : 0 < μ) (hρ : 1 < ρStar)
    {θ₁ θStar : E} (hθ₁ : ‖θ₁‖ ≤ B) (hθStar : ‖θStar‖ ≤ B)
    (x : ℕ → Ω → E) (y z : ℕ → Ω → ℝ)
    (xTest : Ω → E) (yTest : Ω → ℝ)
    (hx : ∀ t, Measurable (x t)) (hy : ∀ t, Measurable (y t)) (hz : ∀ t, Measurable (z t))
    (hxTest : Measurable xTest) (hyTest : Measurable yTest)
    (hxTest_bound : ∀ᵐ ω ∂P, ‖xTest ω‖ ≤ R)
    (hyTest_bin : ∀ᵐ ω ∂P, yTest ω = 1 ∨ yTest ω = -1)
    (hNoisy : P.real {ω | yTest ω * ⟪θStar, xTest ω⟫_ℝ ≤ ρStar} ≤ η)
    (hη_low :
      let c₂ : ℝ := min (1 / μ) ((ρStar - 1) / (1 + μ))
      let M_noise : ℝ := max ((1 + R * ‖θStar‖) / (1 + μ)) (R * ‖θStar‖)
      c₂ / (M_noise + c₂) ≤ η)
    (hη_high : η < 1)
    (hz_bin : ∀ t, ∀ᵐ ω ∂P, z t ω = 0 ∨ z t ω = 1)
    (hz_cond : ∀ t,
      let c₁ : ℝ := max 1 (1 / μ)
      let c₂ : ℝ := min (1 / μ) ((ρStar - 1) / (1 + μ))
      let γ : ℝ := (1 - η) * c₂ / (R ^ 2 * c₁)
      let θ := binaryProjectedActiveIterate B γ θ₁ x y z
      P[z t | MeasurableSpace.comap (fun ω => (θ t ω, x t ω, y t ω)) inferInstance] =ᵐ[P]
        fun ω => binarySamplingProb μ (θ t ω) (x t ω))
    (hInd_step : ∀ t,
      let c₁ : ℝ := max 1 (1 / μ)
      let c₂ : ℝ := min (1 / μ) ((ρStar - 1) / (1 + μ))
      let γ : ℝ := (1 - η) * c₂ / (R ^ 2 * c₁)
      binaryProjectedActiveIterate B γ θ₁ x y z t ⟂ᵢ[P] fun ω => (x t ω, y t ω))
    (hInd_test : ∀ t,
      let c₁ : ℝ := max 1 (1 / μ)
      let c₂ : ℝ := min (1 / μ) ((ρStar - 1) / (1 + μ))
      let γ : ℝ := (1 - η) * c₂ / (R ^ 2 * c₁)
      binaryProjectedActiveIterate B γ θ₁ x y z t ⟂ᵢ[P] fun ω => (xTest ω, yTest ω))
    (hIdent : ∀ t,
      IdentDistrib (fun ω => (x t ω, y t ω)) (fun ω => (xTest ω, yTest ω)) P P)
    {n : ℕ} (hn : 0 < n) :
    let c₁ : ℝ := max 1 (1 / μ)
    let c₂ : ℝ := min (1 / μ) ((ρStar - 1) / (1 + μ))
    let M_noise : ℝ := max ((1 + R * ‖θStar‖) / (1 + μ)) (R * ‖θStar‖)
    let γ : ℝ := (1 - η) * c₂ / (R ^ 2 * c₁)
    ∫ ω, binaryHingeLoss (xTest ω) (yTest ω)
      (averagedIterate (binaryProjectedActiveIterate B γ θ₁ x y z) n ω) ∂P ≤
      (R ^ 2 * c₁ * ‖θ₁ - θStar‖ ^ 2) / ((1 - η) ^ 2 * c₂ ^ 2 * n) +
        (2 * (1 + B * R) * M_noise / ((1 - η) * c₂)) * η := by
  intro c₁ c₂ M_noise γ
  have hR : 0 < R :=
    pos_R_of_binary_noise_lt_one P (by linarith) hη_high θStar hxTest_bound hNoisy
  have hB : 0 ≤ B := le_trans (norm_nonneg θ₁) hθ₁
  have hc₁ : 0 < c₁ := lt_of_lt_of_le zero_lt_one (le_max_left 1 (1 / μ))
  have hc₂ : 0 < c₂ := lt_min (by positivity) (div_pos (by linarith) (by positivity))
  have hM_nonneg : 0 ≤ M_noise :=
    le_trans (mul_nonneg hR.le (norm_nonneg θStar)) (le_max_right _ _)
  have hη0 : 0 ≤ η := le_trans measureReal_nonneg hNoisy
  have h1η : 0 < 1 - η := sub_pos.mpr hη_high
  have hγ : 0 ≤ γ := by positivity
  have hA_eq :
      2 * γ * c₂ - γ ^ 2 * R ^ 2 * c₁ = (1 - η) * (1 + η) * c₂ ^ 2 / (R ^ 2 * c₁) := by
    simp only [γ]
    field_simp
    ring
  have hA_pos : 0 < 2 * γ * c₂ - γ ^ 2 * R ^ 2 * c₁ := by
    rw [hA_eq]
    positivity
  have hConv := binary_noisy_convergence_of_step P hγ hμ hρ hθ₁ hθStar x y z xTest yTest
    hx hy hz hxTest hyTest hxTest_bound hyTest_bin hNoisy hz_bin hz_cond hInd_step hInd_test
    hIdent hn hA_pos
  have hterm1 :
      ‖θ₁ - θStar‖ ^ 2 / ((2 * γ * c₂ - γ ^ 2 * R ^ 2 * c₁) * n) ≤
        (R ^ 2 * c₁ * ‖θ₁ - θStar‖ ^ 2) / ((1 - η) ^ 2 * c₂ ^ 2 * n) := by
    have hA_ge : (1 - η) ^ 2 * c₂ ^ 2 / (R ^ 2 * c₁) ≤ 2 * γ * c₂ - γ ^ 2 * R ^ 2 * c₁ := by
      rw [hA_eq]
      refine div_le_div_of_nonneg_right ?_ (by positivity)
      have hle : (1 - η) ^ 2 ≤ (1 - η) * (1 + η) := by nlinarith
      exact mul_le_mul_of_nonneg_right hle (sq_nonneg c₂)
    have hden_pos : 0 < (1 - η) ^ 2 * c₂ ^ 2 / (R ^ 2 * c₁) * n := by positivity
    have hdiv := div_le_div_of_nonneg_left (sq_nonneg ‖θ₁ - θStar‖) hden_pos
      (mul_le_mul_of_nonneg_right hA_ge (Nat.cast_nonneg n))
    have heq : ‖θ₁ - θStar‖ ^ 2 / ((1 - η) ^ 2 * c₂ ^ 2 / (R ^ 2 * c₁) * n) =
        (R ^ 2 * c₁ * ‖θ₁ - θStar‖ ^ 2) / ((1 - η) ^ 2 * c₂ ^ 2 * n) := by
      field_simp
    exact hdiv.trans_eq heq
  have hterm2 :
      (2 * γ * (c₂ + M_noise) * (1 + B * R) * η) / (2 * γ * c₂ - γ ^ 2 * R ^ 2 * c₁) ≤
        (2 * (1 + B * R) * M_noise / ((1 - η) * c₂)) * η := by
    have hsum_pos : 0 < M_noise + c₂ := by positivity
    have hcross : c₂ ≤ η * (M_noise + c₂) := (div_le_iff₀ hsum_pos).mp hη_low
    have hnum_le : (1 - η) * (c₂ + M_noise) ≤ (1 + η) * M_noise := by nlinarith
    have heq1 :
        (2 * γ * (c₂ + M_noise) * (1 + B * R) * η) / (2 * γ * c₂ - γ ^ 2 * R ^ 2 * c₁) =
          (2 * (1 + B * R) * ((1 - η) * (c₂ + M_noise))) / ((1 + η) * (1 - η) * c₂) * η := by
      rw [hA_eq]
      simp only [γ]
      field_simp
    have heq2 :
        (2 * (1 + B * R) * ((1 + η) * M_noise)) / ((1 + η) * (1 - η) * c₂) * η =
          (2 * (1 + B * R) * M_noise / ((1 - η) * c₂)) * η := by
      field_simp
    rw [heq1, ← heq2]
    have hpre : 2 * (1 + B * R) * ((1 - η) * (c₂ + M_noise)) ≤
        2 * (1 + B * R) * ((1 + η) * M_noise) :=
      mul_le_mul_of_nonneg_left hnum_le (by positivity)
    exact mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right hpre (by positivity)) hη0
  exact le_trans hConv (add_le_add hterm1 hterm2)

/-- Misclassification probability bound for the Cesàro averaged iterate in the inseparable
(noisy) binary active learning regime, valid for all `0 ≤ η`. -/
theorem binary_noisy_mistake_bound
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E]
    (P : Measure Ω) [IsProbabilityMeasure P]
    {B μ ρStar R η : ℝ} (hμ : 0 < μ) (hρ : 1 < ρStar)
    {θ₁ θStar : E} (hθ₁ : ‖θ₁‖ ≤ B) (hθStar : ‖θStar‖ ≤ B)
    (x : ℕ → Ω → E) (y z : ℕ → Ω → ℝ)
    (xTest : Ω → E) (yTest : Ω → ℝ)
    (hx : ∀ t, Measurable (x t)) (hy : ∀ t, Measurable (y t)) (hz : ∀ t, Measurable (z t))
    (hxTest : Measurable xTest) (hyTest : Measurable yTest)
    (hxTest_bound : ∀ᵐ ω ∂P, ‖xTest ω‖ ≤ R)
    (hyTest_bin : ∀ᵐ ω ∂P, yTest ω = 1 ∨ yTest ω = -1)
    (hNoisy : P.real {ω | yTest ω * ⟪θStar, xTest ω⟫_ℝ ≤ ρStar} ≤ η)
    (hz_bin : ∀ t, ∀ᵐ ω ∂P, z t ω = 0 ∨ z t ω = 1)
    (hz_cond : ∀ t,
      let γ : ℝ := min (1 / μ) ((ρStar - 1) / (1 + μ)) / (R ^ 2 * max 1 (1 / μ))
      let θ := binaryProjectedActiveIterate B γ θ₁ x y z
      P[z t | MeasurableSpace.comap (fun ω => (θ t ω, x t ω, y t ω)) inferInstance] =ᵐ[P]
        fun ω => binarySamplingProb μ (θ t ω) (x t ω))
    (hInd_step : ∀ t,
      let γ : ℝ := min (1 / μ) ((ρStar - 1) / (1 + μ)) / (R ^ 2 * max 1 (1 / μ))
      binaryProjectedActiveIterate B γ θ₁ x y z t ⟂ᵢ[P] fun ω => (x t ω, y t ω))
    (hInd_test : ∀ t,
      let γ : ℝ := min (1 / μ) ((ρStar - 1) / (1 + μ)) / (R ^ 2 * max 1 (1 / μ))
      binaryProjectedActiveIterate B γ θ₁ x y z t ⟂ᵢ[P] fun ω => (xTest ω, yTest ω))
    (hIdent : ∀ t,
      IdentDistrib (fun ω => (x t ω, y t ω)) (fun ω => (xTest ω, yTest ω)) P P)
    {n : ℕ} (hn : 0 < n) :
    let c₁ : ℝ := max 1 (1 / μ)
    let c₂ : ℝ := min (1 / μ) ((ρStar - 1) / (1 + μ))
    let M_noise : ℝ := max ((1 + R * ‖θStar‖) / (1 + μ)) (R * ‖θStar‖)
    let γ : ℝ := c₂ / (R ^ 2 * c₁)
    let θBar := averagedIterate (binaryProjectedActiveIterate B γ θ₁ x y z) n
    P.real {ω | yTest ω * ⟪θBar ω, xTest ω⟫_ℝ ≤ 0} ≤
      (R ^ 2 * c₁ * ‖θ₁ - θStar‖ ^ 2) / (c₂ ^ 2 * n) +
        (2 * (c₂ + M_noise) * (1 + B * R) / c₂) * η := by
  intro c₁ c₂ M_noise γ θBar
  have hB : 0 ≤ B := le_trans (norm_nonneg θ₁) hθ₁
  have hθ_meas : ∀ t, Measurable (binaryProjectedActiveIterate B γ θ₁ x y z t) :=
    measurable_binaryProjectedActiveIterate B γ θ₁ x y z hx hy hz
  have hθ_bound : ∀ t, ∃ M : ℝ, 0 ≤ M ∧
      ∀ᵐ ω ∂P, ‖binaryProjectedActiveIterate B γ θ₁ x y z t ω‖ ≤ M := fun t =>
    ⟨B, hB, ae_of_all P fun ω => norm_binaryProjectedActiveIterate_le γ hθ₁ x y z t ω⟩
  have hInt_avg : Integrable (fun ω => binaryHingeLoss (xTest ω) (yTest ω) (θBar ω)) P :=
    integrable_binaryHinge_averagedIterate P (binaryProjectedActiveIterate B γ θ₁ x y z)
      hθ_meas hθ_bound xTest yTest hxTest hyTest hxTest_bound hyTest_bin n
  have hMistake := measureReal_misclassify_le_integral_binaryHingeLoss_random P xTest yTest θBar
    hxTest hyTest (measurable_averagedIterate _ n hθ_meas) hInt_avg
  have hConv := binary_noisy_convergence_all_eta P hμ hρ hθ₁ hθStar x y z xTest yTest
    hx hy hz hxTest hyTest hxTest_bound hyTest_bin hNoisy hz_bin hz_cond hInd_step hInd_test
    hIdent hn
  exact le_trans hMistake hConv

end NoisyBinary

end Papers.arxiv_2110_15784

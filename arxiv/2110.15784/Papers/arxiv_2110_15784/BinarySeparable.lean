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
# Convergence of Uncertainty Sampling for Linearly Separable Binary Classification

This module formalizes the non-asymptotic $O(1/n)$ convergence guarantees and misclassification
probability bound for unprojected binary uncertainty-sampling SGD (`Algorithm 1` and `Eq. (4)`)
in the linearly separable regime from Raj and Bach (2021), *Convergence of Uncertainty Sampling
for Active Learning* (`arXiv:2110.15784v1`), Section 3.1 and Appendix A, in Lean with standard
axioms.

## Main declarations

- `Papers.arxiv_2110_15784.binary_separable_convergence_general_step`: non-asymptotic
  $O(1/n)$ expected hinge-loss convergence for any step size `0 < γ` satisfying
  `γ * R ^ 2 * max 1 (1 / μ) < 2 * min (1 / μ) ((ρStar - 1) / (1 + μ))`.
- `Papers.arxiv_2110_15784.binary_separable_convergence`: `Theorem 1` (`thm:no_noise_binary`,
  `Eq. (5)` repaired to the Cesàro averaged iterate `averagedIterate`) at the optimal step size
  $\gamma = c_2 / (R^2 c_1)$, with `0 < R` derived automatically from positive margin separation.
- `Papers.arxiv_2110_15784.binary_separable_mistake_bound`: misclassification probability
  bound (`Eq. (9)`).

## Formalization Notes

- **Averaged iterate in Theorem 1 (`main_arxiv.tex`, Section 3.1, `Eq. (5)`)**: The displayed
  bound in `Theorem 1` (`thm:no_noise_binary`) writes $\theta_t$ in place of the Cesàro averaged
  iterate $\bar{\theta}_n$, whereas `Algorithm 1`, the proof sketch (`main_arxiv.tex`, p. 5), and
  the mistake bound (`Eq. (9)`) apply Jensen's inequality to $\bar{\theta}_n$.
-/

public section

namespace Papers.arxiv_2110_15784

open MeasureTheory ProbabilityTheory
open scoped InnerProductSpace

section SeparableBinary

variable {Ω : Type*} [mΩ : MeasurableSpace Ω]

/-- Non-asymptotic `O(1 / n)` expected hinge-loss convergence of the Cesàro averaged iterate
for binary uncertainty-sampling SGD in the linearly separable regime for any admissible step size
`0 < γ` with `γ * R ^ 2 * max 1 (1 / μ) < 2 * min (1 / μ) ((ρStar - 1) / (1 + μ))`. -/
theorem binary_separable_convergence_general_step
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E]
    (P : Measure Ω) [IsProbabilityMeasure P]
    {γ μ ρStar R : ℝ} (hγ : 0 < γ) (hμ : 0 < μ) (hρ : 1 < ρStar)
    (hγ_upper : γ * R ^ 2 * max 1 (1 / μ) < 2 * min (1 / μ) ((ρStar - 1) / (1 + μ)))
    (θ₁ θStar : E)
    (x : ℕ → Ω → E) (y z : ℕ → Ω → ℝ)
    (xTest : Ω → E) (yTest : Ω → ℝ)
    (hx : ∀ t, Measurable (x t)) (hy : ∀ t, Measurable (y t)) (hz : ∀ t, Measurable (z t))
    (hxTest : Measurable xTest) (hyTest : Measurable yTest)
    (hxTest_bound : ∀ᵐ ω ∂P, ‖xTest ω‖ ≤ R)
    (hyTest_bin : ∀ᵐ ω ∂P, yTest ω = 1 ∨ yTest ω = -1)
    (hSep : ∀ᵐ ω ∂P, ρStar ≤ yTest ω * ⟪θStar, xTest ω⟫_ℝ)
    (hz_bin : ∀ t, ∀ᵐ ω ∂P, z t ω = 0 ∨ z t ω = 1)
    (hz_cond : ∀ t,
      let θ := binaryActiveIterate γ θ₁ x y z
      P[z t | MeasurableSpace.comap (fun ω => (θ t ω, x t ω, y t ω)) inferInstance] =ᵐ[P]
        fun ω => binarySamplingProb μ (θ t ω) (x t ω))
    (hInd_step : ∀ t, binaryActiveIterate γ θ₁ x y z t ⟂ᵢ[P] fun ω => (x t ω, y t ω))
    (hInd_test : ∀ t, binaryActiveIterate γ θ₁ x y z t ⟂ᵢ[P] fun ω => (xTest ω, yTest ω))
    (hIdent : ∀ t,
      IdentDistrib (fun ω => (x t ω, y t ω)) (fun ω => (xTest ω, yTest ω)) P P)
    {n : ℕ} (hn : 0 < n) :
    let c₁ : ℝ := max 1 (1 / μ)
    let c₂ : ℝ := min (1 / μ) ((ρStar - 1) / (1 + μ))
    ∫ ω, binaryHingeLoss (xTest ω) (yTest ω)
      (averagedIterate (binaryActiveIterate γ θ₁ x y z) n ω) ∂P ≤
      ‖θ₁ - θStar‖ ^ 2 / ((2 * γ * c₂ - γ ^ 2 * R ^ 2 * c₁) * n) := by
  intro c₁ c₂
  let θ := binaryActiveIterate γ θ₁ x y z
  have hWTest : Measurable (fun ω => (xTest ω, yTest ω)) := hxTest.prodMk hyTest
  have hW : ∀ t, Measurable (fun ω => (x t ω, y t ω)) := fun t => (hx t).prodMk (hy t)
  have hx_bound : ∀ t, ∀ᵐ ω ∂P, ‖x t ω‖ ≤ R :=
    binary_x_bound_of_identDistrib hx hy hxTest hyTest hIdent hxTest_bound
  have hy_bin : ∀ t, ∀ᵐ ω ∂P, y t ω = 1 ∨ y t ω = -1 :=
    binary_y_bin_of_identDistrib hx hy hxTest hyTest hIdent hyTest_bin
  have hSep_t : ∀ t, ∀ᵐ ω ∂P, ρStar ≤ y t ω * ⟪θStar, x t ω⟫_ℝ := fun t =>
    binary_ae_of_identDistrib (hW t) hWTest (hIdent t)
      (isClosed_le continuous_const
        (continuous_snd.mul (continuous_const.inner continuous_fst))).measurableSet
      hSep
  have hθ_meas : ∀ t, Measurable (θ t) := measurable_binaryActiveIterate γ θ₁ x y z hx hy hz
  have hθ_bound : ∀ t, ∃ M : ℝ, 0 ≤ M ∧ ∀ᵐ ω ∂P, ‖θ t ω‖ ≤ M :=
    norm_binaryActiveIterate_ae_bound P γ θ₁ x y z hx_bound hy_bin hz_bin
  have hInt_avg : Integrable
      (fun ω => binaryHingeLoss (xTest ω) (yTest ω) (averagedIterate θ n ω)) P :=
    integrable_binaryHinge_averagedIterate P θ hθ_meas hθ_bound xTest yTest hxTest hyTest
      hxTest_bound hyTest_bin n
  have hInt_step : ∀ t < n,
      Integrable (fun ω => binaryHingeLoss (x t ω) (y t ω) (θ t ω)) P := by
    intro t _
    obtain ⟨M, _, hM⟩ := hθ_bound t
    exact integrable_binaryHinge_of_bound P (hθ_meas t) (hx t) (hy t) hM (hx_bound t)
      (hy_bin t)
  have hLoss_conv :
      ∀ s : E × ℝ, ConvexOn ℝ Set.univ (fun u : E => binaryHingeLoss s.1 s.2 u) :=
    fun s => convexOn_binaryHingeLoss s.1 s.2
  let D : ℕ → ℝ := fun t => ∫ ω, ‖θ t ω - θStar‖ ^ 2 ∂P
  have hD_nonneg : 0 ≤ D n := integral_nonneg fun _ => sq_nonneg _
  let A : ℝ := 2 * γ * c₂ - γ ^ 2 * R ^ 2 * c₁
  have hA_eq : A = γ * (2 * c₂ - γ * R ^ 2 * c₁) := by
    simp only [A]
    ring
  have hA_pos : 0 < A := by
    rw [hA_eq]
    exact mul_pos hγ (sub_pos.mpr hγ_upper)
  have hRec : ∀ t < n,
      D (t + 1) ≤ D t - A * (∫ ω, binaryHingeLoss (x t ω) (y t ω) (θ t ω) ∂P) + 0 := by
    intro t _
    refine binary_one_step_drift_general P hμ θStar θ x y z hθ_meas hx hy hz hθ_bound t
      (hx_bound t) (hy_bin t) (hz_bin t)
      (fun ω hyω hzω => by
        dsimp only [θ]
        rw [binaryActiveIterate_succ]
        exact le_of_eq (norm_binaryActiveStep_sub_sq γ (θ t ω) θStar (x t ω) hyω hzω))
      (hz_cond t) (hInd_step t) Set.univ MeasurableSet.univ (ae_of_all P fun _ => Set.mem_univ _)
      fun u _ => ?_
    have hu_bound : ∀ᵐ ω ∂P, ‖(fun _ : Ω => u) ω‖ ≤ ‖u‖ := ae_of_all P fun _ => le_rfl
    have hL_u : Integrable (fun ω => binaryHingeLoss (x t ω) (y t ω) u) P :=
      integrable_binaryHinge_of_bound P measurable_const (hx t) (hy t) hu_bound (hx_bound t)
        (hy_bin t)
    have hq_u : Integrable (fun ω => binaryStepQuadCoeff γ u θStar (x t ω) (y t ω)) P :=
      integrable_binaryStepQuadCoeff P γ θStar measurable_const (hx t) (hy t) hu_bound
        (hx_bound t) (hy_bin t)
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
    have hae : ∀ᵐ ω ∂P,
        binarySamplingProb μ u (x t ω) * binaryStepQuadCoeff γ u θStar (x t ω) (y t ω) ≤
          -A * binaryHingeLoss (x t ω) (y t ω) u := by
      filter_upwards [hx_bound t, hy_bin t, hSep_t t] with ω hxω hyω hsepω
      exact binarySamplingProb_mul_stepQuadCoeff_clean_le hγ.le hμ hρ hyω hxω u θStar hsepω
    have hint := integral_mono_ae hΦ_u (hL_u.const_mul (-A)) hae
    rw [integral_const_mul] at hint
    linarith
  have hTel := telescoping_averaged_loss_bound P θ (fun t ω => (x t ω, y t ω))
    (fun ω => (xTest ω, yTest ω)) hθ_meas hW hWTest hInd_step hInd_test hIdent
    (fun u s => binaryHingeLoss s.1 s.2 u) measurable_binaryHingeLoss_swap hLoss_conv n hn
    hInt_avg hInt_step D hD_nonneg hA_pos hRec
  have hD0 : D 0 = ‖θ₁ - θStar‖ ^ 2 := by
    simp [D, θ]
  rw [hD0, zero_div, add_zero] at hTel
  exact hTel

/-- Non-asymptotic `O(1 / n)` expected hinge-loss convergence of the Cesàro averaged iterate
for binary uncertainty-sampling SGD in the linearly separable regime with step size
`γ = min (1 / μ) ((ρStar - 1) / (1 + μ)) / (R ^ 2 * max 1 (1 / μ))`. -/
theorem binary_separable_convergence
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E]
    (P : Measure Ω) [IsProbabilityMeasure P]
    {μ ρStar R : ℝ} (hμ : 0 < μ) (hρ : 1 < ρStar)
    (θ₁ θStar : E)
    (x : ℕ → Ω → E) (y z : ℕ → Ω → ℝ)
    (xTest : Ω → E) (yTest : Ω → ℝ)
    (hx : ∀ t, Measurable (x t)) (hy : ∀ t, Measurable (y t)) (hz : ∀ t, Measurable (z t))
    (hxTest : Measurable xTest) (hyTest : Measurable yTest)
    (hxTest_bound : ∀ᵐ ω ∂P, ‖xTest ω‖ ≤ R)
    (hyTest_bin : ∀ᵐ ω ∂P, yTest ω = 1 ∨ yTest ω = -1)
    (hSep : ∀ᵐ ω ∂P, ρStar ≤ yTest ω * ⟪θStar, xTest ω⟫_ℝ)
    (hz_bin : ∀ t, ∀ᵐ ω ∂P, z t ω = 0 ∨ z t ω = 1)
    (hz_cond : ∀ t,
      let γ : ℝ := min (1 / μ) ((ρStar - 1) / (1 + μ)) / (R ^ 2 * max 1 (1 / μ))
      let θ := binaryActiveIterate γ θ₁ x y z
      P[z t | MeasurableSpace.comap (fun ω => (θ t ω, x t ω, y t ω)) inferInstance] =ᵐ[P]
        fun ω => binarySamplingProb μ (θ t ω) (x t ω))
    (hInd_step : ∀ t,
      let γ : ℝ := min (1 / μ) ((ρStar - 1) / (1 + μ)) / (R ^ 2 * max 1 (1 / μ))
      binaryActiveIterate γ θ₁ x y z t ⟂ᵢ[P] fun ω => (x t ω, y t ω))
    (hInd_test : ∀ t,
      let γ : ℝ := min (1 / μ) ((ρStar - 1) / (1 + μ)) / (R ^ 2 * max 1 (1 / μ))
      binaryActiveIterate γ θ₁ x y z t ⟂ᵢ[P] fun ω => (xTest ω, yTest ω))
    (hIdent : ∀ t,
      IdentDistrib (fun ω => (x t ω, y t ω)) (fun ω => (xTest ω, yTest ω)) P P)
    {n : ℕ} (hn : 0 < n) :
    let c₁ : ℝ := max 1 (1 / μ)
    let c₂ : ℝ := min (1 / μ) ((ρStar - 1) / (1 + μ))
    let γ : ℝ := c₂ / (R ^ 2 * c₁)
    ∫ ω, binaryHingeLoss (xTest ω) (yTest ω)
      (averagedIterate (binaryActiveIterate γ θ₁ x y z) n ω) ∂P ≤
      (R ^ 2 * c₁ * ‖θ₁ - θStar‖ ^ 2) / (c₂ ^ 2 * n) := by
  intro c₁ c₂ γ
  have hR : 0 < R := pos_R_of_binary_sep P (zero_lt_one.trans hρ) θStar hxTest_bound hSep
  have hc₁ : 0 < c₁ := lt_of_lt_of_le zero_lt_one (le_max_left 1 (1 / μ))
  have hc₂ : 0 < c₂ := lt_min (by positivity) (div_pos (by linarith) (by positivity))
  have hγ : 0 < γ := by positivity
  have hγ_upper : γ * R ^ 2 * c₁ < 2 * c₂ := by
    have hmul : γ * R ^ 2 * c₁ = c₂ := by
      simp only [γ]
      field_simp
    linarith
  have hGen := binary_separable_convergence_general_step P hγ hμ hρ hγ_upper θ₁ θStar
    x y z xTest yTest hx hy hz hxTest hyTest hxTest_bound hyTest_bin hSep hz_bin
    hz_cond hInd_step hInd_test hIdent hn
  have hRHS : ‖θ₁ - θStar‖ ^ 2 / ((2 * γ * c₂ - γ ^ 2 * R ^ 2 * c₁) * n) =
      (R ^ 2 * c₁ * ‖θ₁ - θStar‖ ^ 2) / (c₂ ^ 2 * n) := by
    simp only [γ]
    field_simp
    ring
  exact hGen.trans_eq hRHS

/-- Misclassification probability bound for the Cesàro averaged iterate in the linearly
separable binary active learning regime. -/
theorem binary_separable_mistake_bound
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E]
    (P : Measure Ω) [IsProbabilityMeasure P]
    {μ ρStar R : ℝ} (hμ : 0 < μ) (hρ : 1 < ρStar)
    (θ₁ θStar : E)
    (x : ℕ → Ω → E) (y z : ℕ → Ω → ℝ)
    (xTest : Ω → E) (yTest : Ω → ℝ)
    (hx : ∀ t, Measurable (x t)) (hy : ∀ t, Measurable (y t)) (hz : ∀ t, Measurable (z t))
    (hxTest : Measurable xTest) (hyTest : Measurable yTest)
    (hxTest_bound : ∀ᵐ ω ∂P, ‖xTest ω‖ ≤ R)
    (hyTest_bin : ∀ᵐ ω ∂P, yTest ω = 1 ∨ yTest ω = -1)
    (hSep : ∀ᵐ ω ∂P, ρStar ≤ yTest ω * ⟪θStar, xTest ω⟫_ℝ)
    (hz_bin : ∀ t, ∀ᵐ ω ∂P, z t ω = 0 ∨ z t ω = 1)
    (hz_cond : ∀ t,
      let γ : ℝ := min (1 / μ) ((ρStar - 1) / (1 + μ)) / (R ^ 2 * max 1 (1 / μ))
      let θ := binaryActiveIterate γ θ₁ x y z
      P[z t | MeasurableSpace.comap (fun ω => (θ t ω, x t ω, y t ω)) inferInstance] =ᵐ[P]
        fun ω => binarySamplingProb μ (θ t ω) (x t ω))
    (hInd_step : ∀ t,
      let γ : ℝ := min (1 / μ) ((ρStar - 1) / (1 + μ)) / (R ^ 2 * max 1 (1 / μ))
      binaryActiveIterate γ θ₁ x y z t ⟂ᵢ[P] fun ω => (x t ω, y t ω))
    (hInd_test : ∀ t,
      let γ : ℝ := min (1 / μ) ((ρStar - 1) / (1 + μ)) / (R ^ 2 * max 1 (1 / μ))
      binaryActiveIterate γ θ₁ x y z t ⟂ᵢ[P] fun ω => (xTest ω, yTest ω))
    (hIdent : ∀ t,
      IdentDistrib (fun ω => (x t ω, y t ω)) (fun ω => (xTest ω, yTest ω)) P P)
    {n : ℕ} (hn : 0 < n) :
    let c₁ : ℝ := max 1 (1 / μ)
    let c₂ : ℝ := min (1 / μ) ((ρStar - 1) / (1 + μ))
    let γ : ℝ := c₂ / (R ^ 2 * c₁)
    let θBar := averagedIterate (binaryActiveIterate γ θ₁ x y z) n
    P.real {ω | yTest ω * ⟪θBar ω, xTest ω⟫_ℝ ≤ 0} ≤
      (R ^ 2 * c₁ * ‖θ₁ - θStar‖ ^ 2) / (c₂ ^ 2 * n) := by
  intro c₁ c₂ γ θBar
  have hx_bound : ∀ t, ∀ᵐ ω ∂P, ‖x t ω‖ ≤ R :=
    binary_x_bound_of_identDistrib hx hy hxTest hyTest hIdent hxTest_bound
  have hy_bin : ∀ t, ∀ᵐ ω ∂P, y t ω = 1 ∨ y t ω = -1 :=
    binary_y_bin_of_identDistrib hx hy hxTest hyTest hIdent hyTest_bin
  have hθ_meas : ∀ t, Measurable (binaryActiveIterate γ θ₁ x y z t) :=
    measurable_binaryActiveIterate γ θ₁ x y z hx hy hz
  have hθ_bound : ∀ t, ∃ M : ℝ, 0 ≤ M ∧
      ∀ᵐ ω ∂P, ‖binaryActiveIterate γ θ₁ x y z t ω‖ ≤ M :=
    norm_binaryActiveIterate_ae_bound P γ θ₁ x y z hx_bound hy_bin hz_bin
  have hInt_avg : Integrable (fun ω => binaryHingeLoss (xTest ω) (yTest ω) (θBar ω)) P :=
    integrable_binaryHinge_averagedIterate P (binaryActiveIterate γ θ₁ x y z) hθ_meas
      hθ_bound xTest yTest hxTest hyTest hxTest_bound hyTest_bin n
  have hMistake := measureReal_misclassify_le_integral_binaryHingeLoss_random P xTest yTest θBar
    hxTest hyTest (measurable_averagedIterate _ n hθ_meas) hInt_avg
  have hConv := binary_separable_convergence P hμ hρ θ₁ θStar x y z xTest yTest
    hx hy hz hxTest hyTest hxTest_bound hyTest_bin hSep hz_bin hz_cond hInd_step hInd_test
    hIdent hn
  exact le_trans hMistake hConv

end SeparableBinary

end Papers.arxiv_2110_15784

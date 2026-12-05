module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Arka Adhikari, Christian Brennecke, Per von
   Soosten, Horng-Tzer Yau, "Dynamical Approach to the TAP Equations for the
   Sherrington–Kirkpatrick Model", arXiv:2102.10178, https://arxiv.org/abs/2102.10178, DOI:
   https://doi.org/10.1007/s10955-021-02773-7. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Probability.Distributions.Gaussian.Real
public import TauCeti.Analysis.SpecialFunctions.Hyperbolic
public import TauCeti.Probability.Distributions.Gaussian.IntegrationByParts
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Topology.Order.IntermediateValue

/-!
# TAP Overlap Fixed Point Equation and Hyperbolic Secant Moment Bounds

Existence, uniqueness, Lipschitz contraction, and derivative identities for the
Sherrington–Kirkpatrick (SK) Thouless–Anderson–Palmer (TAP) overlap fixed point equation
$q = \mathbb{E}_Z[\tanh^2(h + \sqrt{t q}\, Z)]$ ($Z \sim \mathcal{N}(0, 1)$,
$0 \le t < 1$), together with the Lipschitz continuity and Almeida–Thouless non-degeneracy of
$x \mapsto \mathbb{E}_Z[\mathrm{sech}^4(h + \sqrt{t x}\, Z)]$.

## Main declarations

- **Parametric Gaussian overlap and fourth hyperbolic secant functionals**:
  `Papers.arxiv_2102_10178.skTapOverlapFn`, `Papers.arxiv_2102_10178.skSech4Mean`,
  `Papers.arxiv_2102_10178.skTapOverlapFn_def`, `Papers.arxiv_2102_10178.skSech4Mean_def`,
  `Papers.arxiv_2102_10178.skTapOverlapFn_zero`,
  `Papers.arxiv_2102_10178.skTapOverlapFn_nonneg`,
  `Papers.arxiv_2102_10178.skTapOverlapFn_le_one`, `Papers.arxiv_2102_10178.skSech4Mean_nonneg`,
  `Papers.arxiv_2102_10178.skSech4Mean_le_one`,
  `Papers.arxiv_2102_10178.skSech4Mean_eq_one_sub_tanh_sq`.
- **Smoothness, derivatives, and Lipschitz contractions**:
  `Papers.arxiv_2102_10178.continuous_skTapOverlapFn`,
  `Papers.arxiv_2102_10178.hasDerivAt_skTapOverlapFn`,
  `Papers.arxiv_2102_10178.abs_deriv_skTapOverlapFn_le`,
  `Papers.arxiv_2102_10178.abs_skTapOverlapFn_sub_le`,
  `Papers.arxiv_2102_10178.continuous_skSech4Mean`,
  `Papers.arxiv_2102_10178.abs_skSech4Mean_sub_le`.
- **Canonical fixed point and Almeida–Thouless denominator**:
  `Papers.arxiv_2102_10178.existsUnique_skTapOverlapFn_fixedPoint`,
  `Papers.arxiv_2102_10178.skTapOverlap`, `Papers.arxiv_2102_10178.skTapOverlap_spec`,
  `Papers.arxiv_2102_10178.skTapOverlap_eq`, `Papers.arxiv_2102_10178.skTapOverlap_mem_Icc`,
  `Papers.arxiv_2102_10178.one_sub_mul_skSech4Mean_pos`.

## Source correspondence

In `main.tex`:
- Section 1 & Section 6 (`prop:concentration`, lines 755–764 & 822–825):
  `skTapOverlapFn`, `hasDerivAt_skTapOverlapFn`, `abs_deriv_skTapOverlapFn_le`,
  `abs_skTapOverlapFn_sub_le`, `existsUnique_skTapOverlapFn_fixedPoint`, `skTapOverlap`.
- Section 1 & Section 6 (`prop:mij2norm`, lines 884–889): `skSech4Mean`,
  `abs_skSech4Mean_sub_le`, `one_sub_mul_skSech4Mean_pos`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2102_10178

open ProbabilityTheory MeasureTheory Filter
open scoped Topology

section OverlapDefinitions

/-- Parametric Gaussian overlap map
$x \mapsto \mathbb{E}_Z[\tanh^2(h + \sqrt{t x}\, Z)]$ for $Z \sim \mathcal{N}(0, 1)$. -/
noncomputable def skTapOverlapFn (t h x : ℝ) : ℝ :=
  ∫ z, Real.tanh (h + √(t * x) * z) ^ 2 ∂gaussianReal 0 1

/-- Definitional unfolding of `Papers.arxiv_2102_10178.skTapOverlapFn`. -/
theorem skTapOverlapFn_def (t h x : ℝ) :
    skTapOverlapFn t h x =
      ∫ z, Real.tanh (h + √(t * x) * z) ^ 2 ∂gaussianReal 0 1 := rfl

/-- Parametric Gaussian fourth hyperbolic secant mean
$x \mapsto \mathbb{E}_Z[\cosh^{-4}(h + \sqrt{t x}\, Z)]$ for $Z \sim \mathcal{N}(0, 1)$. -/
noncomputable def skSech4Mean (t h x : ℝ) : ℝ :=
  ∫ z, 1 / Real.cosh (h + √(t * x) * z) ^ 4 ∂gaussianReal 0 1

/-- Definitional unfolding of `Papers.arxiv_2102_10178.skSech4Mean`. -/
theorem skSech4Mean_def (t h x : ℝ) :
    skSech4Mean t h x =
      ∫ z, 1 / Real.cosh (h + √(t * x) * z) ^ 4 ∂gaussianReal 0 1 := rfl

/-- Alternative expression for `skSech4Mean` via `(1 - tanh^2)^2`. -/
theorem skSech4Mean_eq_one_sub_tanh_sq (t h x : ℝ) :
    skSech4Mean t h x =
      ∫ z, (1 - Real.tanh (h + √(t * x) * z) ^ 2) ^ 2 ∂gaussianReal 0 1 := by
  rw [skSech4Mean_def]
  refine integral_congr_ae (ae_of_all _ fun z ↦ ?_)
  dsimp only
  have h1 := Real.one_sub_tanh_sq (h + √(t * x) * z)
  calc 1 / Real.cosh (h + √(t * x) * z) ^ 4
      = (1 / Real.cosh (h + √(t * x) * z) ^ 2) ^ 2 := by rw [div_pow, one_pow, ← pow_mul]
    _ = (1 - Real.tanh (h + √(t * x) * z) ^ 2) ^ 2 := by rw [← h1]

/-- When `t * x ≤ 0`, `skTapOverlapFn t h x` evaluates to `Real.tanh h ^ 2`. -/
theorem skTapOverlapFn_of_mul_nonpos {t x : ℝ} (htx : t * x ≤ 0) (h : ℝ) :
    skTapOverlapFn t h x = Real.tanh h ^ 2 := by
  rw [skTapOverlapFn_def, Real.sqrt_eq_zero'.mpr htx]
  simp [measureReal_def]

/-- At `x = 0`, `skTapOverlapFn t h 0` equals `Real.tanh h ^ 2`. -/
@[simp]
theorem skTapOverlapFn_zero (t h : ℝ) : skTapOverlapFn t h 0 = Real.tanh h ^ 2 :=
  skTapOverlapFn_of_mul_nonpos (by simp) h

/-- `skTapOverlapFn t h x` is always nonnegative. -/
theorem skTapOverlapFn_nonneg (t h x : ℝ) : 0 ≤ skTapOverlapFn t h x := by
  rw [skTapOverlapFn_def]
  exact integral_nonneg fun z ↦ sq_nonneg _

/-- `skTapOverlapFn t h x` is always at most `1`. -/
theorem skTapOverlapFn_le_one (t h x : ℝ) : skTapOverlapFn t h x ≤ 1 := by
  rw [skTapOverlapFn_def]
  have hint : Integrable (fun z ↦ Real.tanh (h + √(t * x) * z) ^ 2) (gaussianReal 0 1) := by
    refine (integrable_const (1 : ℝ)).mono' ?_ (ae_of_all _ fun z ↦ ?_)
    · exact ((Real.continuous_tanh.comp (continuous_const.add
        (continuous_const.mul continuous_id))).pow 2).measurable.aestronglyMeasurable
    · rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      have hlt := abs_lt.mp (show |Real.tanh (h + √(t * x) * z)| < 1 from
        abs_lt.mpr ⟨Real.neg_one_lt_tanh _, Real.tanh_lt_one _⟩)
      nlinarith
  have hle : Integrable (fun _ : ℝ ↦ (1 : ℝ)) (gaussianReal 0 1) := integrable_const 1
  calc ∫ z, Real.tanh (h + √(t * x) * z) ^ 2 ∂gaussianReal 0 1
      ≤ ∫ _ : ℝ, (1 : ℝ) ∂gaussianReal 0 1 :=
        integral_mono hint hle fun z ↦ by
          have hlt := abs_lt.mp (show |Real.tanh (h + √(t * x) * z)| < 1 from
            abs_lt.mpr ⟨Real.neg_one_lt_tanh _, Real.tanh_lt_one _⟩)
          nlinarith
    _ = 1 := by simp [measureReal_def]

/-- `skTapOverlapFn t h x` always lies in `[0, 1]`. -/
theorem skTapOverlapFn_mem_Icc (t h x : ℝ) : skTapOverlapFn t h x ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨skTapOverlapFn_nonneg t h x, skTapOverlapFn_le_one t h x⟩

/-- `skSech4Mean t h x` is always nonnegative. -/
theorem skSech4Mean_nonneg (t h x : ℝ) : 0 ≤ skSech4Mean t h x := by
  rw [skSech4Mean_def]
  exact integral_nonneg fun z ↦ by positivity

/-- `skSech4Mean t h x` is always at most `1`. -/
theorem skSech4Mean_le_one (t h x : ℝ) : skSech4Mean t h x ≤ 1 := by
  rw [skSech4Mean_def]
  have hint : Integrable (fun z ↦ 1 / Real.cosh (h + √(t * x) * z) ^ 4)
      (gaussianReal 0 1) := by
    refine (integrable_const (1 : ℝ)).mono' ?_ (ae_of_all _ fun z ↦ ?_)
    · have hcont : Continuous (fun z : ℝ ↦ 1 / Real.cosh (h + √(t * x) * z) ^ 4) :=
        continuous_const.div ((Real.continuous_cosh.comp (continuous_const.add
          (continuous_const.mul continuous_id))).pow 4)
          fun z ↦ pow_ne_zero 4 (Real.cosh_pos _).ne'
      exact hcont.measurable.aestronglyMeasurable
    · rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      have h1 : (1 : ℝ) ≤ Real.cosh (h + √(t * x) * z) ^ 4 :=
        one_le_pow₀ (Real.one_le_cosh _)
      exact div_le_one_of_le₀ h1 (by positivity)
  have hle : Integrable (fun _ : ℝ ↦ (1 : ℝ)) (gaussianReal 0 1) := integrable_const 1
  calc ∫ z, 1 / Real.cosh (h + √(t * x) * z) ^ 4 ∂gaussianReal 0 1
      ≤ ∫ _ : ℝ, (1 : ℝ) ∂gaussianReal 0 1 :=
        integral_mono hint hle fun z ↦ by
          have h1 : (1 : ℝ) ≤ Real.cosh (h + √(t * x) * z) ^ 4 :=
            one_le_pow₀ (Real.one_le_cosh _)
          exact div_le_one_of_le₀ h1 (by positivity)
    _ = 1 := by simp [measureReal_def]

/-- `skSech4Mean t h x` always lies in `[0, 1]`. -/
theorem skSech4Mean_mem_Icc (t h x : ℝ) : skSech4Mean t h x ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨skSech4Mean_nonneg t h x, skSech4Mean_le_one t h x⟩

end OverlapDefinitions

section ParametricGaussianCalculus

private lemma continuous_integral_sqrt_gaussianReal {φ : ℝ → ℝ} (hφc : Continuous φ)
    {M₀ : ℝ} (hM₀ : ∀ y, |φ y| ≤ M₀) (t h : ℝ) :
    Continuous (fun x : ℝ ↦ ∫ z, φ (h + √(t * x) * z) ∂gaussianReal 0 1) := by
  refine continuous_of_dominated
    (bound := fun _ ↦ M₀)
    (fun x ↦ (hφc.comp (continuous_const.add
      (continuous_const.mul continuous_id))).measurable.aestronglyMeasurable)
    (fun x ↦ ae_of_all _ fun z ↦ by simpa only [Real.norm_eq_abs] using hM₀ _)
    (integrable_const M₀)
    (ae_of_all _ fun z ↦ ?_)
  exact hφc.comp (continuous_const.add
    (((continuous_const.mul continuous_id).sqrt).mul continuous_const))

private lemma hasDerivAt_integral_sqrt_gaussianReal {φ : ℝ → ℝ} (hφ : ContDiff ℝ 2 φ)
    {M₀ M₁ M₂ : ℝ} (hM₀ : ∀ y, |φ y| ≤ M₀) (hM₁ : ∀ y, |deriv φ y| ≤ M₁)
    (hM₂ : ∀ y, |deriv (deriv φ) y| ≤ M₂)
    {t : ℝ} (ht : 0 < t) (h : ℝ) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (fun x' ↦ ∫ z, φ (h + √(t * x') * z) ∂gaussianReal 0 1)
      ((t / 2) * ∫ z, deriv (deriv φ) (h + √(t * x) * z) ∂gaussianReal 0 1) x := by
  have hM₁_nonneg : 0 ≤ M₁ := (abs_nonneg _).trans (hM₁ 0)
  let F : ℝ → ℝ → ℝ := fun x' z ↦ φ (h + √(t * x') * z)
  let F' : ℝ → ℝ → ℝ := fun x' z ↦
    (t / (2 * √(t * x'))) * (z * deriv φ (h + √(t * x') * z))
  let bound : ℝ → ℝ := fun z ↦ (t / (2 * √(t * (x / 2)))) * (M₁ * |z|)
  have hs_nhds : Metric.ball x (x / 2) ∈ 𝓝 x := Metric.ball_mem_nhds x (half_pos hx)
  have hF_meas : ∀ᶠ x' in 𝓝 x, AEStronglyMeasurable (F x') (gaussianReal 0 1) :=
    Filter.Eventually.of_forall fun x' ↦
      (hφ.continuous.comp (continuous_const.add
        (continuous_const.mul continuous_id))).measurable.aestronglyMeasurable
  have hF_int : Integrable (F x) (gaussianReal 0 1) :=
    (integrable_const M₀).mono'
      ((hφ.continuous.comp (continuous_const.add
        (continuous_const.mul continuous_id))).measurable.aestronglyMeasurable)
      (ae_of_all _ fun z ↦ by simpa only [Real.norm_eq_abs] using hM₀ _)
  have hφ_cd1 : ContDiff ℝ 1 (deriv φ) := by
    have h1 := hφ.fderiv_right (m := 1) le_rfl
    have heq : deriv φ = fun y ↦ fderiv ℝ φ y (1 : ℝ) := funext fun y ↦ by simp
    rw [heq]
    exact h1.clm_apply contDiff_const
  have hF'_meas : AEStronglyMeasurable (F' x) (gaussianReal 0 1) :=
    (continuous_const.mul (continuous_id.mul (hφ_cd1.continuous.comp (continuous_const.add
      (continuous_const.mul continuous_id))))).measurable.aestronglyMeasurable
  have hball_pos : ∀ {x' : ℝ}, x' ∈ Metric.ball x (x / 2) → x / 2 < x' := fun {x'} hx' ↦ by
    have hd := Metric.mem_ball.mp hx'
    rw [Real.dist_eq] at hd
    linarith [abs_lt.mp hd]
  have h_bound : ∀ᵐ z ∂gaussianReal 0 1, ∀ x' ∈ Metric.ball x (x / 2),
      ‖F' x' z‖ ≤ bound z := ae_of_all _ fun z x' hx' ↦ by
    have hx'gt : x / 2 < x' := hball_pos hx'
    have hsqrt_le : √(t * (x / 2)) ≤ √(t * x') :=
      Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hx'gt.le ht.le)
    have hsqrt_pos : 0 < √(t * (x / 2)) := Real.sqrt_pos.mpr (mul_pos ht (half_pos hx))
    have hcoef_le : t / (2 * √(t * x')) ≤ t / (2 * √(t * (x / 2))) :=
      div_le_div_of_nonneg_left ht.le (by positivity) (by linarith)
    have hcoef_nonneg : 0 ≤ t / (2 * √(t * x')) := by positivity
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hcoef_nonneg, abs_mul]
    calc
      (t / (2 * √(t * x'))) * (|z| * |deriv φ (h + √(t * x') * z)|)
          ≤ (t / (2 * √(t * (x / 2)))) * (|z| * M₁) :=
            mul_le_mul hcoef_le (mul_le_mul_of_nonneg_left (hM₁ _) (abs_nonneg _))
              (by positivity) (by positivity)
      _ = bound z := by dsimp [bound]; ring
  have hbound_int : Integrable bound (gaussianReal 0 1) :=
    ((TauCeti.Probability.integrable_abs_gaussianReal 0 1).const_mul M₁).const_mul
      (t / (2 * √(t * (x / 2)))) |>.congr (ae_of_all _ fun z ↦ by dsimp [bound])
  have h_diff : ∀ᵐ z ∂gaussianReal 0 1, ∀ x' ∈ Metric.ball x (x / 2),
      HasDerivAt (F · z) (F' x' z) x' := ae_of_all _ fun z x' hx' ↦ by
    have hx'gt : 0 < x' := (half_pos hx).trans (hball_pos hx')
    have hmul : HasDerivAt (fun u : ℝ ↦ t * u) t x' := by
      simpa using (hasDerivAt_id x').const_mul t
    have hsqrt : HasDerivAt (fun u : ℝ ↦ √(t * u)) (t / (2 * √(t * x'))) x' := by
      refine (hmul.sqrt (mul_pos ht hx'gt).ne').congr_deriv ?_
      ring
    have harg : HasDerivAt (fun u : ℝ ↦ h + √(t * u) * z)
        ((t / (2 * √(t * x'))) * z) x' := (hsqrt.mul_const z).const_add h
    have hdφ : HasDerivAt φ (deriv φ (h + √(t * x') * z)) (h + √(t * x') * z) :=
      (hφ.differentiable two_ne_zero _).hasDerivAt
    refine (hdφ.comp x' harg).congr_deriv ?_
    dsimp [F']
    ring
  have hmain := (hasDerivAt_integral_of_dominated_loc_of_deriv_le hs_nhds hF_meas hF_int hF'_meas
    h_bound hbound_int h_diff).2
  refine hmain.congr_deriv ?_
  have hibp := TauCeti.Probability.integral_mul_comp_affine_gaussianReal hφ_cd1 hM₁ hM₂ h √(t * x)
  have hsqrt_ne : √(t * x) ≠ 0 := (Real.sqrt_pos.mpr (mul_pos ht hx)).ne'
  dsimp [F']
  rw [integral_const_mul, hibp]
  field_simp [hsqrt_ne]

private lemma abs_integral_sqrt_gaussianReal_sub_le {φ : ℝ → ℝ} (hφ : ContDiff ℝ 2 φ)
    {M₀ M₁ M₂ : ℝ} (hM₀ : ∀ y, |φ y| ≤ M₀) (hM₁ : ∀ y, |deriv φ y| ≤ M₁)
    (hM₂ : ∀ y, |deriv (deriv φ) y| ≤ M₂)
    {t : ℝ} (ht : 0 ≤ t) (h : ℝ) {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    |∫ z, φ (h + √(t * x) * z) ∂gaussianReal 0 1 -
        ∫ z, φ (h + √(t * y) * z) ∂gaussianReal 0 1| ≤
      (t / 2 * M₂) * |x - y| := by
  have hM₂_nonneg : 0 ≤ M₂ := (abs_nonneg _).trans (hM₂ 0)
  rcases eq_or_lt_of_le ht with rfl | ht_pos
  · simp
  · let Φ : ℝ → ℝ := fun u ↦ ∫ z, φ (h + √(t * u) * z) ∂gaussianReal 0 1
    have hcont : Continuous Φ := continuous_integral_sqrt_gaussianReal hφ.continuous hM₀ t h
    have hderiv_bd : ∀ u : ℝ, 0 < u →
        |((t / 2) * ∫ z, deriv (deriv φ) (h + √(t * u) * z) ∂gaussianReal 0 1)| ≤
          t / 2 * M₂ := fun u _ ↦ by
      have hint : Integrable (fun z ↦ deriv (deriv φ) (h + √(t * u) * z))
          (gaussianReal 0 1) := by
        have hφ_cd1 : ContDiff ℝ 1 (deriv φ) := by
          have h1 := hφ.fderiv_right (m := 1) le_rfl
          have heq : deriv φ = fun w ↦ fderiv ℝ φ w (1 : ℝ) := funext fun w ↦ by simp
          rw [heq]
          exact h1.clm_apply contDiff_const
        have hφ_cont2 : Continuous (deriv (deriv φ)) := by
          have h1 := hφ_cd1.fderiv_right (m := 0) le_rfl
          have heq : deriv (deriv φ) = fun w ↦ fderiv ℝ (deriv φ) w (1 : ℝ) :=
            funext fun w ↦ by simp
          rw [heq]
          exact (h1.continuous).clm_apply continuous_const
        refine (integrable_const M₂).mono' ?_ (ae_of_all _ fun z ↦ by
          simpa only [Real.norm_eq_abs] using hM₂ _)
        exact (hφ_cont2.comp (continuous_const.add
          (continuous_const.mul continuous_id))).measurable.aestronglyMeasurable
      have hle : |∫ z, deriv (deriv φ) (h + √(t * u) * z) ∂gaussianReal 0 1| ≤ M₂ := by
        calc
          |∫ z, deriv (deriv φ) (h + √(t * u) * z) ∂gaussianReal 0 1|
              ≤ ∫ z, |deriv (deriv φ) (h + √(t * u) * z)| ∂gaussianReal 0 1 :=
                abs_integral_le_integral_abs
          _ ≤ ∫ _ : ℝ, M₂ ∂gaussianReal 0 1 :=
              integral_mono hint.abs (integrable_const M₂) fun z ↦ hM₂ _
          _ = M₂ := by simp [measureReal_def]
      rw [abs_mul, abs_of_nonneg (by positivity)]
      exact mul_le_mul_of_nonneg_left hle (by positivity)
    rcases lt_trichotomy x y with hxy | rfl | hyx
    · obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope Φ _ hxy hcont.continuousOn
        fun u hu ↦ hasDerivAt_integral_sqrt_gaussianReal hφ hM₀ hM₁ hM₂ ht_pos h (hx.trans_lt hu.1)
      have hbd := hderiv_bd c (hx.trans_lt hc.1)
      have hpos : 0 < y - x := sub_pos.mpr hxy
      rw [hslope, abs_div, abs_of_pos hpos, div_le_iff₀ hpos] at hbd
      rw [abs_sub_comm (Φ x) (Φ y), abs_sub_comm x y, abs_of_pos hpos]
      exact hbd
    · simp
    · obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope Φ _ hyx hcont.continuousOn
        fun u hu ↦ hasDerivAt_integral_sqrt_gaussianReal hφ hM₀ hM₁ hM₂ ht_pos h (hy.trans_lt hu.1)
      have hbd := hderiv_bd c (hy.trans_lt hc.1)
      have hpos : 0 < x - y := sub_pos.mpr hyx
      rw [hslope, abs_div, abs_of_pos hpos, div_le_iff₀ hpos] at hbd
      rw [abs_of_pos hpos]
      exact hbd

end ParametricGaussianCalculus

section TanhSqAndSech4Estimates

private lemma contDiff_tanh_sq : ContDiff ℝ 2 (fun y : ℝ ↦ Real.tanh y ^ 2) :=
  Real.contDiff_tanh.pow 2

private lemma abs_tanh_sq_le_one (y : ℝ) : |Real.tanh y ^ 2| ≤ 1 := by
  rw [abs_of_nonneg (sq_nonneg _)]
  have hlt := abs_lt.mp (show |Real.tanh y| < 1 from
    abs_lt.mpr ⟨Real.neg_one_lt_tanh y, Real.tanh_lt_one y⟩)
  nlinarith

private lemma deriv_tanh_sq_eq (y : ℝ) :
    deriv (fun u : ℝ ↦ Real.tanh u ^ 2) y = 2 * Real.tanh y - 2 * Real.tanh y ^ 3 := by
  have hd : HasDerivAt (fun u : ℝ ↦ Real.tanh u ^ 2)
      (2 * Real.tanh y ^ 1 * (1 / Real.cosh y ^ 2)) y :=
    (Real.hasDerivAt_tanh y).pow 2
  rw [hd.deriv, ← Real.one_sub_tanh_sq y]
  ring

private lemma abs_deriv_tanh_sq_le (y : ℝ) :
    |deriv (fun u : ℝ ↦ Real.tanh u ^ 2) y| ≤ 2 := by
  rw [deriv_tanh_sq_eq]
  have hlt := abs_lt.mp (show |Real.tanh y| < 1 from
    abs_lt.mpr ⟨Real.neg_one_lt_tanh y, Real.tanh_lt_one y⟩)
  have hfactor : 2 * Real.tanh y - 2 * Real.tanh y ^ 3 =
      2 * Real.tanh y * (1 - Real.tanh y ^ 2) := by ring
  rw [hfactor, abs_mul, abs_mul, abs_of_nonneg zero_le_two]
  have h1m : |1 - Real.tanh y ^ 2| ≤ 1 := by rw [abs_le]; constructor <;> nlinarith
  have ht : |Real.tanh y| ≤ 1 := abs_le.mpr ⟨hlt.1.le, hlt.2.le⟩
  calc 2 * |Real.tanh y| * |1 - Real.tanh y ^ 2| ≤ (2 * 1) * 1 :=
        mul_le_mul (mul_le_mul_of_nonneg_left ht zero_le_two) h1m (abs_nonneg _) (by positivity)
    _ = 2 := by norm_num

private lemma deriv_deriv_tanh_sq_eq (y : ℝ) :
    deriv (deriv (fun u : ℝ ↦ Real.tanh u ^ 2)) y =
      2 * ((1 - 2 * Real.sinh y ^ 2) / Real.cosh y ^ 4) := by
  have h1 : deriv (fun u : ℝ ↦ Real.tanh u ^ 2) = fun u ↦ 2 * Real.tanh u - 2 * Real.tanh u ^ 3 :=
    funext deriv_tanh_sq_eq
  have hd : HasDerivAt (fun u : ℝ ↦ 2 * Real.tanh u - 2 * Real.tanh u ^ 3)
      (2 * (1 / Real.cosh y ^ 2) - 2 * (3 * Real.tanh y ^ 2 * (1 / Real.cosh y ^ 2))) y := by
    have ha := (Real.hasDerivAt_tanh y).const_mul 2
    have hb := ((Real.hasDerivAt_tanh y).pow 3).const_mul 2
    simpa [Nat.cast_ofNat] using ha.fun_sub hb
  rw [h1, hd.deriv]
  have hc : Real.cosh y ≠ 0 := (Real.cosh_pos y).ne'
  have hcs := Real.cosh_sq_sub_sinh_sq y
  rw [Real.tanh_eq_sinh_div_cosh]
  field_simp
  linear_combination hcs

private lemma abs_one_sub_two_sinh_sq_div_cosh_pow_four_le_one (y : ℝ) :
    |(1 - 2 * Real.sinh y ^ 2) / Real.cosh y ^ 4| ≤ 1 := by
  have hc4 : 0 < Real.cosh y ^ 4 := pow_pos (Real.cosh_pos y) 4
  have hcs := Real.cosh_sq_sub_sinh_sq y
  have hs2 : 0 ≤ Real.sinh y ^ 2 := sq_nonneg _
  rw [abs_div, abs_of_pos hc4, div_le_one hc4, abs_le]
  have hcosh4 : Real.cosh y ^ 4 = (1 + Real.sinh y ^ 2) ^ 2 := by
    have h2 : Real.cosh y ^ 2 = 1 + Real.sinh y ^ 2 := by linarith
    calc Real.cosh y ^ 4 = (Real.cosh y ^ 2) ^ 2 := by ring
      _ = (1 + Real.sinh y ^ 2) ^ 2 := by rw [h2]
  rw [hcosh4]
  constructor <;> nlinarith

private lemma abs_deriv_deriv_tanh_sq_le (y : ℝ) :
    |deriv (deriv (fun u : ℝ ↦ Real.tanh u ^ 2)) y| ≤ 2 := by
  rw [deriv_deriv_tanh_sq_eq, abs_mul, abs_of_nonneg zero_le_two]
  linarith [abs_one_sub_two_sinh_sq_div_cosh_pow_four_le_one y]

/-- `skTapOverlapFn t h` is continuous on `ℝ` for every `t, h : ℝ`. -/
theorem continuous_skTapOverlapFn (t h : ℝ) : Continuous (skTapOverlapFn t h) := by
  rw [show skTapOverlapFn t h = fun x ↦ ∫ z, Real.tanh (h + √(t * x) * z) ^ 2 ∂gaussianReal 0 1
    from rfl]
  exact continuous_integral_sqrt_gaussianReal contDiff_tanh_sq.continuous abs_tanh_sq_le_one t h

/-- Exact derivative formula for `skTapOverlapFn t h` at `x > 0` (`t > 0`):
$f'(x) = t\, \mathbb{E}_Z\left[(1 - 2\sinh^2(h + \sqrt{t x}\, Z)) /
\cosh^4(h + \sqrt{t x}\, Z)\right]$. -/
theorem hasDerivAt_skTapOverlapFn {t : ℝ} (ht : 0 < t) (h : ℝ) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (skTapOverlapFn t h)
      (t * ∫ z, (1 - 2 * Real.sinh (h + √(t * x) * z) ^ 2) /
        Real.cosh (h + √(t * x) * z) ^ 4 ∂gaussianReal 0 1) x := by
  have hd := hasDerivAt_integral_sqrt_gaussianReal contDiff_tanh_sq abs_tanh_sq_le_one
    abs_deriv_tanh_sq_le abs_deriv_deriv_tanh_sq_le ht h hx
  change HasDerivAt (skTapOverlapFn t h) _ x at hd
  refine hd.congr_deriv ?_
  simp_rw [deriv_deriv_tanh_sq_eq, integral_const_mul]
  ring

/-- Uniform derivative bound `|deriv (skTapOverlapFn t h) x| ≤ t` for `0 ≤ t` and `0 < x`. -/
theorem abs_deriv_skTapOverlapFn_le {t : ℝ} (ht : 0 ≤ t) (h : ℝ) {x : ℝ} (hx : 0 < x) :
    |deriv (skTapOverlapFn t h) x| ≤ t := by
  rcases eq_or_lt_of_le ht with rfl | ht_pos
  · have hfn : skTapOverlapFn 0 h = fun _ ↦ Real.tanh h ^ 2 := by
      ext y; simp [skTapOverlapFn_of_mul_nonpos]
    simp [hfn]
  · rw [(hasDerivAt_skTapOverlapFn ht_pos h hx).deriv, abs_mul, abs_of_nonneg ht_pos.le]
    have hint : Integrable (fun z ↦ (1 - 2 * Real.sinh (h + √(t * x) * z) ^ 2) /
        Real.cosh (h + √(t * x) * z) ^ 4) (gaussianReal 0 1) := by
      refine (integrable_const (1 : ℝ)).mono' ?_ (ae_of_all _ fun z ↦ ?_)
      · have hc : Continuous (fun z ↦ (1 - 2 * Real.sinh (h + √(t * x) * z) ^ 2) /
            Real.cosh (h + √(t * x) * z) ^ 4) :=
          (continuous_const.sub (continuous_const.mul ((Real.continuous_sinh.comp
            (continuous_const.add (continuous_const.mul continuous_id))).pow 2))).div
            ((Real.continuous_cosh.comp (continuous_const.add
              (continuous_const.mul continuous_id))).pow 4)
            fun z ↦ pow_ne_zero 4 (Real.cosh_pos _).ne'
        exact hc.measurable.aestronglyMeasurable
      · simpa only [Real.norm_eq_abs] using abs_one_sub_two_sinh_sq_div_cosh_pow_four_le_one _
    have hle : |∫ z, (1 - 2 * Real.sinh (h + √(t * x) * z) ^ 2) /
        Real.cosh (h + √(t * x) * z) ^ 4 ∂gaussianReal 0 1| ≤ 1 := by
      calc
        |∫ z, (1 - 2 * Real.sinh (h + √(t * x) * z) ^ 2) /
            Real.cosh (h + √(t * x) * z) ^ 4 ∂gaussianReal 0 1|
            ≤ ∫ z, |(1 - 2 * Real.sinh (h + √(t * x) * z) ^ 2) /
                Real.cosh (h + √(t * x) * z) ^ 4| ∂gaussianReal 0 1 :=
              abs_integral_le_integral_abs
        _ ≤ ∫ _ : ℝ, (1 : ℝ) ∂gaussianReal 0 1 :=
            integral_mono hint.abs (integrable_const 1) fun z ↦
              abs_one_sub_two_sinh_sq_div_cosh_pow_four_le_one _
        _ = 1 := by simp [measureReal_def]
    simpa using mul_le_mul_of_nonneg_left hle ht_pos.le

/-- Global `t`-Lipschitz continuity of `skTapOverlapFn t h` on `[0, ∞)` (`0 ≤ t`):
`|skTapOverlapFn t h x - skTapOverlapFn t h y| ≤ t * |x - y|`. -/
theorem abs_skTapOverlapFn_sub_le {t : ℝ} (ht : 0 ≤ t) (h : ℝ) {x y : ℝ}
    (hx : 0 ≤ x) (hy : 0 ≤ y) :
    |skTapOverlapFn t h x - skTapOverlapFn t h y| ≤ t * |x - y| := by
  have key := abs_integral_sqrt_gaussianReal_sub_le contDiff_tanh_sq abs_tanh_sq_le_one
    abs_deriv_tanh_sq_le abs_deriv_deriv_tanh_sq_le ht h hx hy
  simpa [skTapOverlapFn_def, show t / 2 * 2 = t by ring] using key

private lemma contDiff_sech4 : ContDiff ℝ 2 (fun y : ℝ ↦ 1 / Real.cosh y ^ 4) :=
  contDiff_const.div (Real.contDiff_cosh.pow 4) fun y ↦ pow_ne_zero 4 (Real.cosh_pos y).ne'

private lemma abs_sech4_le_one (y : ℝ) : |1 / Real.cosh y ^ 4| ≤ 1 := by
  rw [abs_of_nonneg (by positivity)]
  exact div_le_one_of_le₀ (one_le_pow₀ (Real.one_le_cosh y)) (by positivity)

private lemma deriv_sech4_eq (y : ℝ) :
    deriv (fun u : ℝ ↦ 1 / Real.cosh u ^ 4) y = -4 * Real.sinh y / Real.cosh y ^ 5 := by
  have hd := (hasDerivAt_const y (1 : ℝ)).fun_div ((Real.hasDerivAt_cosh y).pow 4)
    (pow_ne_zero 4 (Real.cosh_pos y).ne')
  simp only [Pi.pow_apply, Nat.cast_ofNat] at hd
  change HasDerivAt (fun u : ℝ ↦ 1 / Real.cosh u ^ 4) _ y at hd
  rw [hd.deriv]
  have hc : Real.cosh y ≠ 0 := (Real.cosh_pos y).ne'
  norm_num
  field_simp

private lemma abs_deriv_sech4_le (y : ℝ) :
    |deriv (fun u : ℝ ↦ 1 / Real.cosh u ^ 4) y| ≤ 4 := by
  rw [deriv_sech4_eq]
  have hc : 0 < Real.cosh y := Real.cosh_pos y
  have hc1 : 1 ≤ Real.cosh y := Real.one_le_cosh y
  have hc4 : 1 ≤ Real.cosh y ^ 4 := one_le_pow₀ hc1
  have ht : |Real.tanh y| ≤ 1 := by
    have hlt := abs_lt.mp (show |Real.tanh y| < 1 from
      abs_lt.mpr ⟨Real.neg_one_lt_tanh y, Real.tanh_lt_one y⟩)
    exact abs_le.mpr ⟨hlt.1.le, hlt.2.le⟩
  have hfac : -4 * Real.sinh y / Real.cosh y ^ 5 = -4 * Real.tanh y * (1 / Real.cosh y ^ 4) := by
    rw [Real.tanh_eq_sinh_div_cosh]
    field_simp [hc.ne']
  have hc4pos : 0 ≤ 1 / Real.cosh y ^ 4 := by positivity
  rw [hfac, abs_mul, abs_mul, abs_of_nonpos (by norm_num : (-4 : ℝ) ≤ 0), neg_neg,
    abs_of_nonneg hc4pos]
  have hinv : 1 / Real.cosh y ^ 4 ≤ 1 := div_le_one_of_le₀ hc4 (by positivity)
  calc 4 * |Real.tanh y| * (1 / Real.cosh y ^ 4) ≤ (4 * 1) * 1 :=
        mul_le_mul (mul_le_mul_of_nonneg_left ht (by positivity)) hinv hc4pos (by positivity)
    _ = 4 := by norm_num

private lemma deriv_deriv_sech4_eq (y : ℝ) :
    deriv (deriv (fun u : ℝ ↦ 1 / Real.cosh u ^ 4)) y =
      (16 * Real.sinh y ^ 2 - 4) / Real.cosh y ^ 6 := by
  have h1 : deriv (fun u : ℝ ↦ 1 / Real.cosh u ^ 4) =
      fun u ↦ -4 * Real.sinh u / Real.cosh u ^ 5 := funext deriv_sech4_eq
  have hd := ((Real.hasDerivAt_sinh y).const_mul (-4)).fun_div
    ((Real.hasDerivAt_cosh y).pow 5) (pow_ne_zero 5 (Real.cosh_pos y).ne')
  simp only [Pi.pow_apply, Nat.cast_ofNat] at hd
  change HasDerivAt (fun u : ℝ ↦ -4 * Real.sinh u / Real.cosh u ^ 5) _ y at hd
  rw [h1, hd.deriv]
  have hc : Real.cosh y ≠ 0 := (Real.cosh_pos y).ne'
  have hcs := Real.cosh_sq_sub_sinh_sq y
  field_simp
  linear_combination -4 * Real.cosh y ^ 4 * hcs

private lemma abs_deriv_deriv_sech4_le (y : ℝ) :
    |deriv (deriv (fun u : ℝ ↦ 1 / Real.cosh u ^ 4)) y| ≤ 16 := by
  rw [deriv_deriv_sech4_eq]
  have hc6 : 0 < Real.cosh y ^ 6 := pow_pos (Real.cosh_pos y) 6
  have hcs := Real.cosh_sq_sub_sinh_sq y
  have hcosh6 : Real.cosh y ^ 6 = (1 + Real.sinh y ^ 2) ^ 3 := by
    have h2 : Real.cosh y ^ 2 = 1 + Real.sinh y ^ 2 := by linarith
    calc Real.cosh y ^ 6 = (Real.cosh y ^ 2) ^ 3 := by ring
      _ = (1 + Real.sinh y ^ 2) ^ 3 := by rw [h2]
  rw [abs_div, abs_of_pos hc6, div_le_iff₀ hc6, abs_le, hcosh6]
  have hs2 : 0 ≤ Real.sinh y ^ 2 := sq_nonneg _
  constructor <;> nlinarith [sq_nonneg (Real.sinh y ^ 2)]

/-- `skSech4Mean t h` is continuous on `ℝ` for every `t, h : ℝ`. -/
theorem continuous_skSech4Mean (t h : ℝ) : Continuous (skSech4Mean t h) := by
  rw [show skSech4Mean t h = fun x ↦ ∫ z, 1 / Real.cosh (h + √(t * x) * z) ^ 4 ∂gaussianReal 0 1
    from rfl]
  exact continuous_integral_sqrt_gaussianReal contDiff_sech4.continuous abs_sech4_le_one t h

/-- Global `(8 * t)`-Lipschitz continuity of `skSech4Mean t h` on `[0, ∞)` (`0 ≤ t`):
`|skSech4Mean t h x - skSech4Mean t h y| ≤ 8 * t * |x - y|`. -/
theorem abs_skSech4Mean_sub_le {t : ℝ} (ht : 0 ≤ t) (h : ℝ) {x y : ℝ}
    (hx : 0 ≤ x) (hy : 0 ≤ y) :
    |skSech4Mean t h x - skSech4Mean t h y| ≤ 8 * t * |x - y| := by
  have key := abs_integral_sqrt_gaussianReal_sub_le contDiff_sech4 abs_sech4_le_one
    abs_deriv_sech4_le abs_deriv_deriv_sech4_le ht h hx hy
  simpa [skSech4Mean_def, show t / 2 * 16 = 8 * t by ring] using key

end TanhSqAndSech4Estimates

section OverlapFixedPoint

/-- Existence and uniqueness of the fixed point `q : ℝ` solving
$q = \mathbb{E}_Z[\tanh^2(h + \sqrt{t q}\, Z)]$ for $0 \le t < 1$ and $h \in \mathbb{R}$. -/
theorem existsUnique_skTapOverlapFn_fixedPoint {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < 1) (h : ℝ) :
    ∃! q : ℝ, skTapOverlapFn t h q = q := by
  have hcont : ContinuousOn (skTapOverlapFn t h) (Set.uIcc 0 1) :=
    (continuous_skTapOverlapFn t h).continuousOn
  have h0 : (0 : ℝ) ≤ skTapOverlapFn t h 0 := skTapOverlapFn_nonneg t h 0
  have h1 : skTapOverlapFn t h 1 ≤ 1 := skTapOverlapFn_le_one t h 1
  obtain ⟨q, -, hq_fix⟩ := exists_mem_uIcc_isFixedPt hcont h0 h1
  refine ⟨q, hq_fix, fun q' hq' ↦ ?_⟩
  have hq_mem : q ∈ Set.Icc (0 : ℝ) 1 := hq_fix ▸ skTapOverlapFn_mem_Icc t h q
  have hq'_mem : q' ∈ Set.Icc (0 : ℝ) 1 := hq' ▸ skTapOverlapFn_mem_Icc t h q'
  have hlip := abs_skTapOverlapFn_sub_le ht0 h hq'_mem.1 hq_mem.1
  rw [hq', hq_fix] at hlip
  have hsub : (1 - t) * |q' - q| ≤ 0 := by linarith
  have habs0 : |q' - q| ≤ 0 := nonpos_of_mul_nonpos_right hsub (sub_pos.mpr ht1)
  exact sub_eq_zero.mp (abs_nonpos_iff.mp habs0)

/-- Unique fixed point $q(t, h) \in [0, 1]$ solving
$q = \mathbb{E}_Z[\tanh^2(h + \sqrt{t q}\, Z)]$ when $0 \le t < 1$ (defaulting to `0` outside). -/
noncomputable def skTapOverlap (t h : ℝ) : ℝ :=
  if ht : 0 ≤ t ∧ t < 1 then (existsUnique_skTapOverlapFn_fixedPoint ht.1 ht.2 h).choose else 0

/-- For `0 ≤ t < 1`, `skTapOverlap t h` satisfies the fixed-point equation
`skTapOverlapFn t h (skTapOverlap t h) = skTapOverlap t h`. -/
theorem skTapOverlap_spec {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < 1) (h : ℝ) :
    skTapOverlapFn t h (skTapOverlap t h) = skTapOverlap t h := by
  simp only [skTapOverlap]
  split_ifs with ht
  · exact (existsUnique_skTapOverlapFn_fixedPoint ht.1 ht.2 h).choose_spec.1
  · exact absurd ⟨ht0, ht1⟩ ht

/-- Any real solution `q` to `q = ∫ z, Real.tanh (h + √(t * q) * z) ^ 2 ∂gaussianReal 0 1`
equals `skTapOverlap t h` whenever `0 ≤ t < 1`. -/
theorem skTapOverlap_eq {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < 1) {h q : ℝ}
    (hq : skTapOverlapFn t h q = q) : q = skTapOverlap t h := by
  have hu := existsUnique_skTapOverlapFn_fixedPoint ht0 ht1 h
  calc q = hu.choose := hu.unique hq hu.choose_spec.1
    _ = skTapOverlap t h := by
        simp only [skTapOverlap]
        split_ifs with ht
        · rfl
        · exact absurd ⟨ht0, ht1⟩ ht

/-- For `0 ≤ t < 1`, `skTapOverlap t h` lies in `[0, 1]`. -/
theorem skTapOverlap_mem_Icc {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < 1) (h : ℝ) :
    skTapOverlap t h ∈ Set.Icc (0 : ℝ) 1 := by
  rw [← skTapOverlap_spec ht0 ht1 h]
  exact skTapOverlapFn_mem_Icc t h _

/-- For `0 ≤ t < 1`, the Almeida–Thouless denominator `1 - t * skSech4Mean t h x` is bounded
below by `1 - t > 0`. -/
theorem one_sub_mul_skSech4Mean_pos {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < 1) (h x : ℝ) :
    0 < 1 - t * skSech4Mean t h x := by
  have hle : t * skSech4Mean t h x ≤ t := mul_le_of_le_one_right ht0 (skSech4Mean_le_one t h x)
  linarith

end OverlapFixedPoint

end Papers.arxiv_2102_10178

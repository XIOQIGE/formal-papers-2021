module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Mingxi Yin, Bingli Jiao, Dongsheng Zheng, and Yuli Yang, "A Practical Consideration on Convex
Mutual Information", arXiv:2105.11272 (v1), https://arxiv.org/abs/2105.11272. Original paper
copyright (c) 2021 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
README.md. -/

public import PaperLib.InformationTheory.FisherInformation.ConstellationAWGN
public import PaperLib.InformationTheory.GaussianChannel

import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Independence
import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Affine
import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Modulus

/-!
# Complex AWGN Channel and Coherent Repetition Transmission

This module formalizes the one-dimensional circularly symmetric complex additive white Gaussian
noise (AWGN) channel model and coherent $M$-repetition transmission analysis from Section I and
Section II-A of Mingxi Yin, Bingli Jiao, Dongsheng Zheng, and Yuli Yang, *A Practical Consideration
on Convex Mutual Information* (`arXiv:2105.11272v1`).

## Main declarations

- `Papers.arxiv_2105_11272.complexGaussian1DPDFReal`,
  `Papers.arxiv_2105_11272.complexGaussian1DPDFReal_eq_complexAWGNKernelDensity`,
  `Papers.arxiv_2105_11272.complexGaussian1DPDF`: planar Lebesgue density for the canonical 1D
  circularly symmetric complex Gaussian distribution
  `InformationTheory.complexGaussian1D m (σ ^ 2)` via
  `InformationTheory.complexAWGNKernelDensity`.
- `Papers.arxiv_2105_11272.complexGaussian1D_sq_eq_withDensity`,
  `Papers.arxiv_2105_11272.integral_complexGaussian1DPDFReal_eq_one`,
  `Papers.arxiv_2105_11272.integrable_complexGaussian1DPDFReal`,
  `Papers.arxiv_2105_11272.integral_complexGaussian1D_sq_eq`,
  `Papers.arxiv_2105_11272.integral_complexGaussian1DPDFReal_mul_shift`,
  `Papers.arxiv_2105_11272.integrable_norm_complexGaussian1D_sq`: density, expectation,
  shift-of-variable, and first-moment integrability identities for $\mathcal{CN}(m, \sigma^2)$.
- `Papers.arxiv_2105_11272.map_add_complexGaussian1D_sq`,
  `Papers.arxiv_2105_11272.map_real_smul_complexGaussian1D_sq`,
  `Papers.arxiv_2105_11272.map_ofReal_mul_complexGaussian1D_sq`,
  `Papers.arxiv_2105_11272.map_re_im_complexGaussian1D_sq`: affine equivariance and
  real-imaginary coordinate factorization.
- `Papers.arxiv_2105_11272.repetitionNoiseMeasure`, `Papers.arxiv_2105_11272.repetitionCombine`,
  `Papers.arxiv_2105_11272.repetitionNormalized`, `Papers.arxiv_2105_11272.repetitionSymbol`,
  `Papers.arxiv_2105_11272.repetitionPerUseSNR`, `Papers.arxiv_2105_11272.repetitionRate`,
  `Papers.arxiv_2105_11272.repetitionBlockNoiseMeasure`,
  `Papers.arxiv_2105_11272.repetitionBlockNormalized`: single-symbol and $N$-symbol block
  $M$-fold coherent repetition channel quantities.
- `Papers.arxiv_2105_11272.repetitionNoiseMeasure_eq_properComplexGaussianMeasure`,
  `Papers.arxiv_2105_11272.repetitionNormalized_hasLaw_singleUse`,
  `Papers.arxiv_2105_11272.repetitionCombine_hasLaw`,
  `Papers.arxiv_2105_11272.repetition_errorProb_eq`,
  `Papers.arxiv_2105_11272.repetitionCombine_errorProb_eq`,
  `Papers.arxiv_2105_11272.repetitionBlock_hasLaw`,
  `Papers.arxiv_2105_11272.repetitionBlock_errorProb_eq`,
  `Papers.arxiv_2105_11272.repetition_combinedSNR_eq`,
  `Papers.arxiv_2105_11272.repetitionRate_eq_mul`: exact distributional equivalences, single-use
  and block error-probability invariance, SNR invariance, and linear rate-SNR scaling under
  $M$-fold repetition.

## Source correspondence

* `convex-09.tex` (`arXiv:2105.11272v1`):
  * Section I, Eq. ``: `InformationTheory.complexGaussian1D`,
    `Papers.arxiv_2105_11272.complexGaussian1DPDFReal`,
    `Papers.arxiv_2105_11272.complexGaussian1D_sq_eq_withDensity`.
  * Section II-A, Lemma 1 (``), Eqs. ``, ``,
    ``: `Papers.arxiv_2105_11272.repetitionNoiseMeasure`,
    `Papers.arxiv_2105_11272.repetitionCombine`,
    `Papers.arxiv_2105_11272.repetitionNormalized`,
    `Papers.arxiv_2105_11272.repetitionSymbol`,
    `Papers.arxiv_2105_11272.repetitionCombine_hasLaw`,
    `Papers.arxiv_2105_11272.repetitionNormalized_hasLaw_singleUse`,
    `Papers.arxiv_2105_11272.repetition_errorProb_eq`,
    `Papers.arxiv_2105_11272.repetitionCombine_errorProb_eq`,
    `Papers.arxiv_2105_11272.repetitionBlock_hasLaw`,
    `Papers.arxiv_2105_11272.repetitionBlock_errorProb_eq`,
    `Papers.arxiv_2105_11272.repetition_combinedSNR_eq`,
    `Papers.arxiv_2105_11272.repetitionRate_eq_mul`.

## Formalization notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2105_11272

open InformationTheory MeasureTheory ProbabilityTheory TauCeti TauCeti.Probability
open scoped ComplexOrder ENNReal Matrix

/-! ### 1D Circularly Symmetric Complex AWGN Density and Properties -/

/-- Real-valued density of $\mathcal{CN}(m, \sigma^2)$ with respect to planar Lebesgue measure. -/
def complexGaussian1DPDFReal (m : ℂ) (σ : ℝ) (y : ℂ) : ℝ :=
  InformationTheory.complexAWGNKernelDensity (σ ^ 2) (y - m)

/-- Bridge equating `complexGaussian1DPDFReal` with
`InformationTheory.complexAWGNKernelDensity`. -/
theorem complexGaussian1DPDFReal_eq_complexAWGNKernelDensity (m : ℂ) (σ : ℝ) (y : ℂ) :
    complexGaussian1DPDFReal m σ y =
      InformationTheory.complexAWGNKernelDensity (σ ^ 2) (y - m) := by rfl

/-- Definitional unfolding of `complexGaussian1DPDFReal`. -/
theorem complexGaussian1DPDFReal_def (m : ℂ) (σ : ℝ) (y : ℂ) :
    complexGaussian1DPDFReal m σ y =
      (1 / (Real.pi * σ ^ 2)) * Real.exp (-‖y - m‖ ^ 2 / σ ^ 2) := by
  rw [complexGaussian1DPDFReal_eq_complexAWGNKernelDensity,
    InformationTheory.complexAWGNKernelDensity_apply, one_div, Complex.sq_norm]

/-- Extended nonnegative density of $\mathcal{CN}(m, \sigma^2)$ with respect to planar Lebesgue
measure. -/
def complexGaussian1DPDF (m : ℂ) (σ : ℝ) (y : ℂ) : ℝ≥0∞ :=
  ENNReal.ofReal (complexGaussian1DPDFReal m σ y)

/-- Definitional unfolding of `complexGaussian1DPDF`. -/
theorem complexGaussian1DPDF_def (m : ℂ) (σ : ℝ) (y : ℂ) :
    complexGaussian1DPDF m σ y = ENNReal.ofReal (complexGaussian1DPDFReal m σ y) := by rfl

@[fun_prop]
theorem measurable_complexGaussian1DPDFReal (m : ℂ) (σ : ℝ) :
    Measurable (complexGaussian1DPDFReal m σ) := by
  have heq : complexGaussian1DPDFReal m σ =
      fun y ↦ (1 / (Real.pi * σ ^ 2)) * Real.exp (-‖y - m‖ ^ 2 / σ ^ 2) :=
    funext (complexGaussian1DPDFReal_def m σ)
  rw [heq]
  fun_prop

@[fun_prop]
theorem measurable_complexGaussian1DPDF (m : ℂ) (σ : ℝ) :
    Measurable (complexGaussian1DPDF m σ) :=
  (measurable_complexGaussian1DPDFReal m σ).ennreal_ofReal

/-- The real density `complexGaussian1DPDFReal m σ y` is strictly positive for $\sigma \ne 0$. -/
theorem complexGaussian1DPDFReal_pos (m : ℂ) {σ : ℝ} (hσ : σ ≠ 0) (y : ℂ) :
    0 < complexGaussian1DPDFReal m σ y := by
  rw [complexGaussian1DPDFReal_def]
  positivity

/-- The real density `complexGaussian1DPDFReal m σ y` is nonnegative for all parameters. -/
theorem complexGaussian1DPDFReal_nonneg (m : ℂ) (σ : ℝ) (y : ℂ) :
    0 ≤ complexGaussian1DPDFReal m σ y := by
  rw [complexGaussian1DPDFReal_def]
  positivity

private lemma unitCov_posSemidef {σ : ℝ} (hσ : 0 ≤ σ) :
    (Matrix.of fun _ _ : Unit ↦ ((σ ^ 2 : ℝ) : ℂ)).PosSemidef := by
  have heq : (Matrix.of fun _ _ : Unit ↦ ((σ ^ 2 : ℝ) : ℂ)) =
      Matrix.diagonal fun _ : Unit ↦ ((σ * σ : ℝ) : ℂ) := by
    ext ⟨⟩ ⟨⟩
    simp [sq]
  rw [heq, Matrix.posSemidef_diagonal_iff]
  intro _
  exact Complex.zero_le_real.mpr (mul_nonneg hσ hσ)

/-- For $\sigma > 0$, `InformationTheory.complexGaussian1D m (σ ^ 2)` equals planar Lebesgue
measure weighted by `complexGaussian1DPDF m σ`. -/
theorem complexGaussian1D_sq_eq_withDensity (m : ℂ) {σ : ℝ} (hσ : 0 < σ) :
    complexGaussian1D m (σ ^ 2) = volume.withDensity (complexGaussian1DPDF m σ) := by
  exact InformationTheory.complexGaussian1D_eq_withDensity m (sq_pos_of_pos hσ)

/-- For $\sigma > 0$, `complexGaussian1DPDFReal m σ` integrates to `1` over `ℂ`. -/
theorem integral_complexGaussian1DPDFReal_eq_one (m : ℂ) {σ : ℝ} (hσ : 0 < σ) :
    ∫ y : ℂ, complexGaussian1DPDFReal m σ y = 1 := by
  exact InformationTheory.integral_complexAWGNKernelDensity (sq_pos_of_pos hσ) m

/-- For $\sigma > 0$, `complexGaussian1DPDFReal m σ` is integrable with respect to planar
Lebesgue measure on `ℂ`. -/
theorem integrable_complexGaussian1DPDFReal (m : ℂ) {σ : ℝ} (hσ : 0 < σ) :
    Integrable (complexGaussian1DPDFReal m σ) := by
  exact InformationTheory.integrable_complexAWGNKernelDensity (sq_pos_of_pos hσ) m

/-- For $\sigma > 0$ and any `f : ℂ → ℝ`, integration against
`InformationTheory.complexGaussian1D m (σ ^ 2)` equals Lebesgue integration weighted by
`complexGaussian1DPDFReal m σ`. -/
theorem integral_complexGaussian1D_sq_eq (m : ℂ) {σ : ℝ} (hσ : 0 < σ) (f : ℂ → ℝ) :
    ∫ y, f y ∂complexGaussian1D m (σ ^ 2) = ∫ y, complexGaussian1DPDFReal m σ y * f y := by
  simp_rw [complexGaussian1DPDFReal_eq_complexAWGNKernelDensity]
  simpa only [smul_eq_mul] using InformationTheory.integral_complexGaussian1D m (sq_pos_of_pos hσ) f

/-- Translation of a 1D circularly symmetric complex Gaussian shifts its mean by `c`. -/
theorem map_add_complexGaussian1D_sq (m : ℂ) {σ : ℝ} (hσ : 0 ≤ σ) (c : ℂ) :
    (complexGaussian1D m (σ ^ 2)).map (fun z ↦ z + c) = complexGaussian1D (m + c) (σ ^ 2) := by
  let m₀ : Unit → ℂ := fun _ ↦ m
  let c₀ : Unit → ℂ := fun _ ↦ c
  let C : Matrix Unit Unit ℂ := Matrix.of fun _ _ : Unit ↦ ((σ ^ 2 : ℝ) : ℂ)
  have hm : Measurable (fun z : Unit → ℂ ↦ z ()) := measurable_pi_apply ()
  have haff := map_affine_properComplexGaussianMeasure m₀ (unitCov_posSemidef hσ)
    (1 : Matrix Unit Unit ℂ) c₀
  have hmap := congrArg (Measure.map (fun z : Unit → ℂ ↦ z ())) haff
  rw [Measure.map_map hm (by fun_prop)] at hmap
  have hcomp : (fun z : Unit → ℂ ↦ z ()) ∘
      (fun z : Unit → ℂ ↦ (1 : Matrix Unit Unit ℂ) *ᵥ z + c₀) =
      (fun z : ℂ ↦ z + c) ∘ (fun z : Unit → ℂ ↦ z ()) := by
    funext z
    simp [c₀]
  rw [hcomp, ← Measure.map_map (by fun_prop) hm] at hmap
  have hmean : (1 : Matrix Unit Unit ℂ) *ᵥ m₀ + c₀ = fun _ : Unit ↦ m + c := by
    ext ⟨⟩
    simp [m₀, c₀]
  have hcov : (1 : Matrix Unit Unit ℂ) * C * (1 : Matrix Unit Unit ℂ)ᴴ = C := by
    simp
  rw [hmean, hcov] at hmap
  simpa only [complexGaussian1D_def] using hmap

/-- Scaling a 1D circularly symmetric complex Gaussian by `(a : ℂ)` with `a ≥ 0` scales both
its mean and standard deviation by `a`. -/
theorem map_ofReal_mul_complexGaussian1D_sq (m : ℂ) {σ : ℝ} (hσ : 0 ≤ σ) {a : ℝ} (ha : 0 ≤ a) :
    (complexGaussian1D m (σ ^ 2)).map (fun z ↦ (a : ℂ) * z) =
      complexGaussian1D ((a : ℂ) * m) ((a * σ) ^ 2) := by
  have h := map_const_mul_complexGaussian1D (a : ℂ) m (pow_nonneg hσ 2)
  rw [Complex.norm_of_nonneg ha] at h
  have hv : σ ^ 2 * a ^ 2 = (a * σ) ^ 2 := by ring
  simpa only [hv] using h

/-- Scaling a 1D circularly symmetric complex Gaussian by `a ≥ 0` scales both its mean and
standard deviation by `a`. -/
theorem map_real_smul_complexGaussian1D_sq (m : ℂ) {σ : ℝ} (hσ : 0 ≤ σ) {a : ℝ} (ha : 0 ≤ a) :
    (complexGaussian1D m (σ ^ 2)).map (fun z ↦ a • z) =
      complexGaussian1D (a • m) ((a * σ) ^ 2) := by
  simpa only [Complex.real_smul] using map_ofReal_mul_complexGaussian1D_sq m hσ ha

/-- Centered real and imaginary parts of `InformationTheory.complexGaussian1D m (σ ^ 2)` are
independent real Gaussians each with variance $\sigma^2 / 2$. -/
theorem map_re_im_complexGaussian1D_sq (m : ℂ) {σ : ℝ} (hσ : 0 ≤ σ) :
    (complexGaussian1D m (σ ^ 2)).map (fun z ↦ (z.re - m.re, z.im - m.im)) =
      (gaussianReal 0 ((σ ^ 2 / 2 : ℝ).toNNReal)).prod
        (gaussianReal 0 ((σ ^ 2 / 2 : ℝ).toNNReal)) := by
  let m₀ : Unit → ℂ := fun _ ↦ m
  have hm : Measurable (fun z : Unit → ℂ ↦ z ()) := measurable_pi_apply ()
  have hreim := map_re_im_sub_eval_properComplexGaussianMeasure m₀ (unitCov_posSemidef hσ) ()
  rw [Matrix.of_apply, Complex.ofReal_re] at hreim
  rw [complexGaussian1D_def, Measure.map_map (by fun_prop) hm]
  simpa [m₀, Function.comp_def] using hreim

private lemma map_shift_complexGaussian1D_zero_one (q : ℂ) {σ : ℝ} (hσ : 0 ≤ σ) :
    (complexGaussian1D 0 1).map (fun W : ℂ ↦ (σ : ℂ) * W + q) =
      complexGaussian1D q (σ ^ 2) := by
  have hcomp : (fun W : ℂ ↦ (σ : ℂ) * W + q) =
      (fun z : ℂ ↦ z + q) ∘ (fun W : ℂ ↦ (σ : ℂ) * W) := rfl
  rw [hcomp, ← Measure.map_map (by fun_prop) (by fun_prop)]
  have h1 : (1 : ℝ) = (1 : ℝ) ^ 2 := by norm_num
  rw [h1, map_ofReal_mul_complexGaussian1D_sq 0 zero_le_one hσ, mul_zero, mul_one,
    map_add_complexGaussian1D_sq 0 hσ q, zero_add]

/-- Change-of-variables expectation identity for `complexGaussian1DPDFReal q σ`: integrating
`complexGaussian1DPDFReal q σ y * H y` over `ℂ` equals the expectation of `H (σ * W + q)` under
the standard circularly symmetric complex Gaussian `InformationTheory.complexGaussian1D 0 1`. -/
theorem integral_complexGaussian1DPDFReal_mul_shift (q : ℂ) {σ : ℝ} (hσ : 0 < σ)
    {H : ℂ → ℝ} (hH : Measurable H) :
    ∫ y : ℂ, complexGaussian1DPDFReal q σ y * H y =
      ∫ W : ℂ, H ((σ : ℂ) * W + q) ∂complexGaussian1D 0 1 := by
  rw [← integral_complexGaussian1D_sq_eq q hσ H,
    ← map_shift_complexGaussian1D_zero_one q hσ.le,
    integral_map (by fun_prop) hH.aestronglyMeasurable]

/-- The complex modulus `y ↦ ‖y‖` is integrable under
`InformationTheory.complexGaussian1D q (σ ^ 2)` for $\sigma > 0$. -/
theorem integrable_norm_complexGaussian1D_sq (q : ℂ) {σ : ℝ} (hσ : 0 < σ) :
    Integrable (fun y : ℂ ↦ ‖y‖) (complexGaussian1D q (σ ^ 2)) := by
  rw [← map_shift_complexGaussian1D_zero_one q hσ.le,
    integrable_map_measure (by fun_prop) (by fun_prop)]
  have hid : Integrable (fun W : ℂ ↦ W) (complexGaussian1D 0 1) :=
    (memLp_id_complexGaussian1D 0 1 1 (by simp)).integrable le_rfl
  exact ((hid.const_mul (σ : ℂ)).add (integrable_const q)).norm

/-! ### Coherent $M$-Repetition AWGN Transmission -/

/-- Product noise measure on `Fin M → ℂ` for $M$ independent complex AWGN uses with per-use
noise law `InformationTheory.complexGaussian1D 0 (σ ^ 2)`. -/
def repetitionNoiseMeasure (M : ℕ) (σ : ℝ) : Measure (Fin M → ℂ) :=
  Measure.pi fun _ : Fin M ↦ complexGaussian1D 0 (σ ^ 2)

/-- Definitional unfolding of `repetitionNoiseMeasure`. -/
theorem repetitionNoiseMeasure_def (M : ℕ) (σ : ℝ) :
    repetitionNoiseMeasure M σ = Measure.pi fun _ : Fin M ↦ complexGaussian1D 0 (σ ^ 2) := by rfl

instance isProbabilityMeasure_repetitionNoiseMeasure (M : ℕ) (σ : ℝ) :
    IsProbabilityMeasure (repetitionNoiseMeasure M σ) := by
  rw [repetitionNoiseMeasure_def]
  infer_instance

/-- Coherent summation across $M$ repeated channel outputs: $y' = \sum_m y'_m$. -/
def repetitionCombine (M : ℕ) (y : Fin M → ℂ) : ℂ := ∑ m : Fin M, y m

/-- Definitional unfolding of `repetitionCombine`. -/
theorem repetitionCombine_def (M : ℕ) (y : Fin M → ℂ) :
    repetitionCombine M y = ∑ m : Fin M, y m := by rfl

/-- Normalized coherent sum $(1 / \sqrt{M}) \sum_m y'_m$ across $M$ repeated channel uses. -/
def repetitionNormalized (M : ℕ) (y : Fin M → ℂ) : ℂ :=
  (1 / Real.sqrt M : ℝ) • ∑ m : Fin M, y m

/-- Definitional unfolding of `repetitionNormalized`. -/
theorem repetitionNormalized_def (M : ℕ) (y : Fin M → ℂ) :
    repetitionNormalized M y = (1 / Real.sqrt M : ℝ) • ∑ m : Fin M, y m := by rfl

/-- `repetitionNormalized` is the $1 / \sqrt{M}$-scaled coherent sum `repetitionCombine`. -/
theorem repetitionNormalized_eq_smul_repetitionCombine (M : ℕ) (y : Fin M → ℂ) :
    repetitionNormalized M y = (1 / Real.sqrt M : ℝ) • repetitionCombine M y := by rfl

/-- Per-use transmitted symbol $x' = x / \sqrt{M}$ in $M$-fold coherent repetition. -/
def repetitionSymbol (M : ℕ) (x : ℂ) : ℂ := (1 / Real.sqrt M : ℝ) • x

/-- Definitional unfolding of `repetitionSymbol`. -/
theorem repetitionSymbol_def (M : ℕ) (x : ℂ) :
    repetitionSymbol M x = (1 / Real.sqrt M : ℝ) • x := by rfl

/-- Per-use SNR $\gamma = \gamma_1 / M$ under $M$-fold repetition. -/
def repetitionPerUseSNR (γ₁ : ℝ) (M : ℕ) : ℝ := γ₁ / M

/-- Definitional unfolding of `repetitionPerUseSNR`. -/
theorem repetitionPerUseSNR_def (γ₁ : ℝ) (M : ℕ) :
    repetitionPerUseSNR γ₁ M = γ₁ / M := by rfl

/-- Effective bit rate $R_1 / M$ under $M$-fold repetition. -/
def repetitionRate (R₁ : ℝ) (M : ℕ) : ℝ := R₁ / M

/-- Definitional unfolding of `repetitionRate`. -/
theorem repetitionRate_def (R₁ : ℝ) (M : ℕ) :
    repetitionRate R₁ M = R₁ / M := by rfl

@[fun_prop]
theorem measurable_repetitionCombine (M : ℕ) : Measurable (repetitionCombine M) := by
  have heq : repetitionCombine M = fun y ↦ ∑ m : Fin M, y m := funext (repetitionCombine_def M)
  rw [heq]
  fun_prop

@[fun_prop]
theorem measurable_repetitionNormalized (M : ℕ) : Measurable (repetitionNormalized M) := by
  have heq : repetitionNormalized M = fun y ↦ (1 / Real.sqrt M : ℝ) • ∑ m : Fin M, y m :=
    funext (repetitionNormalized_def M)
  rw [heq]
  fun_prop

@[simp]
theorem repetitionCombine_add (M : ℕ) (y₁ y₂ : Fin M → ℂ) :
    repetitionCombine M (y₁ + y₂) = repetitionCombine M y₁ + repetitionCombine M y₂ := by
  simp [repetitionCombine_def, Finset.sum_add_distrib]

@[simp]
theorem repetitionCombine_const (M : ℕ) (c : ℂ) :
    repetitionCombine M (fun _ ↦ c) = (M : ℝ) • c := by
  simp [repetitionCombine_def]

@[simp]
theorem repetitionNormalized_add (M : ℕ) (y₁ y₂ : Fin M → ℂ) :
    repetitionNormalized M (y₁ + y₂) = repetitionNormalized M y₁ + repetitionNormalized M y₂ := by
  simp [repetitionNormalized_def, Finset.sum_add_distrib, smul_add]

@[simp]
theorem repetitionNormalized_const_symbol {M : ℕ} (hM : 0 < M) (x : ℂ) :
    repetitionNormalized M (fun _ ↦ repetitionSymbol M x) = x := by
  rw [repetitionNormalized_def, repetitionSymbol_def, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℝ M, smul_smul, smul_smul]
  have hM0 : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hM.ne'
  have hsq : (1 / Real.sqrt M) * (M : ℝ) * (1 / Real.sqrt M) = 1 := by
    calc
      (1 / Real.sqrt M) * (M : ℝ) * (1 / Real.sqrt M) =
          (M : ℝ) * (Real.sqrt M * Real.sqrt M)⁻¹ := by ring
      _ = (M : ℝ) * (M : ℝ)⁻¹ := by rw [Real.mul_self_sqrt (Nat.cast_nonneg M)]
      _ = 1 := mul_inv_cancel₀ hM0
  rw [hsq, one_smul]

/-- For $\sigma \ge 0$, the product AWGN measure `repetitionNoiseMeasure M σ` equals the
multivariate proper complex Gaussian measure on `Fin M → ℂ` with mean `0` and scalar covariance
$\sigma^2 I_M$. -/
theorem repetitionNoiseMeasure_eq_properComplexGaussianMeasure (M : ℕ) {σ : ℝ} (hσ : 0 ≤ σ) :
    repetitionNoiseMeasure M σ =
      properComplexGaussianMeasure (0 : Fin M → ℂ)
        (((σ ^ 2 : ℝ) : ℂ) • (1 : Matrix (Fin M) (Fin M) ℂ)) := by
  let C : Matrix (Fin M) (Fin M) ℂ := ((σ ^ 2 : ℝ) : ℂ) • (1 : Matrix (Fin M) (Fin M) ℂ)
  have hC : C.PosSemidef := by
    have heq : C = Matrix.diagonal fun _ : Fin M ↦ ((σ * σ : ℝ) : ℂ) := by
      ext i j
      by_cases hij : i = j <;> simp [C, hij, sq]
    rw [heq, Matrix.posSemidef_diagonal_iff]
    intro _
    exact Complex.zero_le_real.mpr (mul_nonneg hσ hσ)
  let μ : Measure (Fin M → ℂ) := properComplexGaussianMeasure (0 : Fin M → ℂ) C
  let ν : Measure (EuclideanSpace ℝ (Fin M ⊕ Fin M)) :=
    multivariateGaussian 0 (complexGaussianRealCovariance C)
  have hS : (complexGaussianRealCovariance C).PosSemidef :=
    (posSemidef_complexGaussianRealCovariance_iff C).2 hC
  let X : Fin M → Fin 2 → EuclideanSpace ℝ (Fin M ⊕ Fin M) → ℝ :=
    fun m k x ↦ if k = 0 then x (Sum.inl m) else x (Sum.inr m)
  let L : EuclideanSpace ℝ (Fin M ⊕ Fin M) →L[ℝ] (Fin M → Fin 2 → ℝ) :=
    ContinuousLinearMap.pi fun m ↦ ContinuousLinearMap.pi fun k ↦
      if k = 0 then EuclideanSpace.proj (Sum.inl m) else EuclideanSpace.proj (Sum.inr m)
  have hGauss : HasGaussianLaw (fun x m k ↦ X m k x) ν := by
    have hL : (fun x m k ↦ X m k x) = L := by
      ext x m k
      fin_cases k <;> rfl
    rw [hL]
    exact (IsGaussian.hasGaussianLaw_id (μ := ν)).map_fun L
  have hcov : ∀ m₁ m₂ : Fin M, m₁ ≠ m₂ → ∀ k₁ k₂ : Fin 2, cov[X m₁ k₁, X m₂ k₂; ν] = 0 := by
    intro m₁ m₂ hm k₁ k₂
    have h1 : X m₁ k₁ = fun x : EuclideanSpace ℝ (Fin M ⊕ Fin M) ↦
        x (if k₁ = 0 then Sum.inl m₁ else Sum.inr m₁) := by
      ext x
      fin_cases k₁ <;> rfl
    have h2 : X m₂ k₂ = fun x : EuclideanSpace ℝ (Fin M ⊕ Fin M) ↦
        x (if k₂ = 0 then Sum.inl m₂ else Sum.inr m₂) := by
      ext x
      fin_cases k₂ <;> rfl
    rw [h1, h2, covariance_eval_multivariateGaussian (μ := 0) hS]
    fin_cases k₁ <;> fin_cases k₂ <;> simp [C, hm]
  have hindep₀ : iIndepFun (fun m x k ↦ X m k x) ν :=
    hGauss.iIndepFun_of_covariance_eval hcov
  let g : (Fin 2 → ℝ) → ℂ := fun v ↦ (v 0 : ℂ) + (v 1 : ℂ) * Complex.I
  have hg : Measurable g := by fun_prop
  have hindep : iIndepFun (fun m x ↦ g (fun k ↦ X m k x)) ν :=
    hindep₀.comp (fun _ ↦ g) (fun _ ↦ hg)
  have hXmeas : ∀ m k, Measurable (X m k) := by
    intro m k
    fin_cases k <;> fun_prop
  have hmeas : ∀ m : Fin M, Measurable (fun x ↦ g (fun k ↦ X m k x)) :=
    fun m ↦ hg.comp (Measurable.of_eval (hXmeas m))
  have hpi := hindep.map_fun_eq_pi_map (fun m ↦ (hmeas m).aemeasurable)
  have hfun : (fun x m ↦ g (fun k ↦ X m k x)) = (complexToRealEuclidean (Fin M)).symm := by
    ext x m
    simp [g, X, complexToRealEuclidean_symm_apply]
  have hν : ν = multivariateGaussian (complexToRealEuclidean (Fin M) 0)
      (complexGaussianRealCovariance C) := by
    simp [ν]
  have hmap_lhs : ν.map (fun x m ↦ g (fun k ↦ X m k x)) = μ := by
    rw [hfun, hν, ← properComplexGaussianMeasure_def]
  have hmap_marg :
      ∀ m : Fin M, ν.map (fun x ↦ g (fun k ↦ X m k x)) = complexGaussian1D 0 (σ ^ 2) := by
    intro m
    have hcoord : (fun x ↦ g (fun k ↦ X m k x)) =
        (fun z : Fin M → ℂ ↦ z m) ∘ (complexToRealEuclidean (Fin M)).symm := by
      ext x
      exact congrArg (fun F : EuclideanSpace ℝ (Fin M ⊕ Fin M) → Fin M → ℂ ↦ F x m) hfun
    rw [hcoord, ← Measure.map_map (measurable_pi_apply m) (by fun_prop), hν,
      ← properComplexGaussianMeasure_def]
    let f : Unit → Fin M := fun _ ↦ m
    have hsub := map_comp_properComplexGaussianMeasure (0 : Fin M → ℂ) hC f
    have hunit := congrArg (Measure.map (fun z : Unit → ℂ ↦ z ())) hsub
    rw [Measure.map_map (measurable_pi_apply ()) (by fun_prop)] at hunit
    have hcomp : (fun z : Unit → ℂ ↦ z ()) ∘ (fun z : Fin M → ℂ ↦ z ∘ f) =
        fun z : Fin M → ℂ ↦ z m := by
      funext z
      rfl
    rw [hcomp] at hunit
    refine hunit.trans ?_
    have hm0 : (0 : Fin M → ℂ) ∘ f = fun _ : Unit ↦ 0 := rfl
    have hC0 : C.submatrix f f = Matrix.of fun _ _ : Unit ↦ ((σ ^ 2 : ℝ) : ℂ) := by
      ext ⟨⟩ ⟨⟩
      simp [C, f]
    rw [hm0, hC0, ← complexGaussian1D_def]
  rw [hmap_lhs] at hpi
  rw [repetitionNoiseMeasure_def]
  change _ = μ
  rw [hpi]
  congr 1
  funext m
  exact (hmap_marg m).symm

private lemma measurable_repetitionNormalized_add_symbol (M : ℕ) (x : ℂ) :
    Measurable (fun n : Fin M → ℂ ↦ repetitionNormalized M (fun m ↦ repetitionSymbol M x + n m)) :=
  (measurable_repetitionNormalized M).comp
    (Measurable.of_eval fun m ↦ measurable_const.add (measurable_pi_apply m))

private lemma map_repetitionNormalized_repetitionNoiseMeasure {M : ℕ} (hM : 0 < M) (x : ℂ)
    {σ : ℝ} (hσ : 0 < σ) :
    (repetitionNoiseMeasure M σ).map
        (fun n : Fin M → ℂ ↦ repetitionNormalized M (fun m ↦ repetitionSymbol M x + n m)) =
      complexGaussian1D x (σ ^ 2) := by
  let C : Matrix (Fin M) (Fin M) ℂ := ((σ ^ 2 : ℝ) : ℂ) • (1 : Matrix (Fin M) (Fin M) ℂ)
  have hC : C.PosSemidef := by
    have heq : C = Matrix.diagonal fun _ : Fin M ↦ ((σ * σ : ℝ) : ℂ) := by
      ext i j
      by_cases hij : i = j <;> simp [C, hij, sq]
    rw [heq, Matrix.posSemidef_diagonal_iff]
    intro _
    exact Complex.zero_le_real.mpr (mul_nonneg hσ.le hσ.le)
  let L : Matrix Unit (Fin M) ℂ :=
    Matrix.of fun (_ : Unit) (_ : Fin M) ↦ ((1 / Real.sqrt M : ℝ) : ℂ)
  let c : Unit → ℂ := fun _ ↦ x
  have haff := map_affine_properComplexGaussianMeasure (0 : Fin M → ℂ) hC L c
  have hmap := congrArg (Measure.map (fun z : Unit → ℂ ↦ z ())) haff
  rw [Measure.map_map (measurable_pi_apply ()) (by fun_prop),
    ← repetitionNoiseMeasure_eq_properComplexGaussianMeasure M hσ.le] at hmap
  have hfun : (fun z : Unit → ℂ ↦ z ()) ∘ (fun n : Fin M → ℂ ↦ L *ᵥ n + c) =
      fun n : Fin M → ℂ ↦ repetitionNormalized M (fun m ↦ repetitionSymbol M x + n m) := by
    funext n
    have hadd : (fun m : Fin M ↦ repetitionSymbol M x + n m) =
        (fun _ : Fin M ↦ repetitionSymbol M x) + n := rfl
    rw [hadd, repetitionNormalized_add, repetitionNormalized_const_symbol hM x]
    simp only [Function.comp_apply, Pi.add_apply, Matrix.mulVec, dotProduct, L, c, Matrix.of_apply,
      repetitionNormalized_def, Complex.real_smul, Finset.mul_sum]
    ring
  rw [hfun] at hmap
  have hmean : L *ᵥ (0 : Fin M → ℂ) + c = fun _ : Unit ↦ x := by
    ext ⟨⟩
    simp [c]
  have hcov : L * C * Lᴴ = Matrix.of fun _ _ : Unit ↦ ((σ ^ 2 : ℝ) : ℂ) := by
    ext ⟨⟩ ⟨⟩
    simp only [L, C, Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul,
      mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
      Matrix.conjTranspose_apply, Matrix.of_apply, Complex.star_def, Complex.conj_ofReal,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hM0 : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hM.ne'
    have hsq : (M : ℝ) * ((1 / Real.sqrt M) * σ ^ 2 * (1 / Real.sqrt M)) = σ ^ 2 := by
      calc
        (M : ℝ) * ((1 / Real.sqrt M) * σ ^ 2 * (1 / Real.sqrt M)) =
            σ ^ 2 * ((M : ℝ) * (Real.sqrt M * Real.sqrt M)⁻¹) := by ring
        _ = σ ^ 2 * ((M : ℝ) * (M : ℝ)⁻¹) := by rw [Real.mul_self_sqrt (Nat.cast_nonneg M)]
        _ = σ ^ 2 := by rw [mul_inv_cancel₀ hM0, mul_one]
    exact_mod_cast hsq
  rw [hmean, hcov, ← complexGaussian1D_def] at hmap
  exact hmap

/-- Core distributional equivalence of coherent $M$-repetition transmission: for $M > 0$ and
$\sigma > 0$, when $n$ has product noise law `repetitionNoiseMeasure M σ`, the normalized
coherent receiver sum `fun n ↦ repetitionNormalized M (fun m ↦ repetitionSymbol M x + n m)` has
exact law `InformationTheory.complexGaussian1D x (σ ^ 2)`. -/
theorem repetitionNormalized_hasLaw_singleUse {M : ℕ} (hM : 0 < M) (x : ℂ)
    {σ : ℝ} (hσ : 0 < σ) :
    HasLaw (fun n : Fin M → ℂ ↦ repetitionNormalized M (fun m ↦ repetitionSymbol M x + n m))
      (complexGaussian1D x (σ ^ 2)) (repetitionNoiseMeasure M σ) :=
  HasLaw.mk (measurable_repetitionNormalized_add_symbol M x).aemeasurable
    (map_repetitionNormalized_repetitionNoiseMeasure hM x hσ)

/-- Distributional law of the unnormalized coherent sum $y' = M x' + \sum_m n'_m$ in Lemma 1
(Eq. ``): for $M > 0$ and $\sigma > 0$, it has law
$\mathcal{CN}(M x', M \sigma^2)$. -/
theorem repetitionCombine_hasLaw {M : ℕ} (hM : 0 < M) (x : ℂ) {σ : ℝ} (hσ : 0 < σ) :
    HasLaw (fun n : Fin M → ℂ ↦ repetitionCombine M (fun m ↦ repetitionSymbol M x + n m))
      (complexGaussian1D ((M : ℝ) • repetitionSymbol M x) ((Real.sqrt M * σ) ^ 2))
      (repetitionNoiseMeasure M σ) := by
  have hM_nonneg : (0 : ℝ) ≤ M := Nat.cast_nonneg M
  have hsqrt_ne : Real.sqrt M ≠ 0 := Real.sqrt_ne_zero'.mpr (Nat.cast_pos.mpr hM)
  have hmeas_comb :
      Measurable
        (fun n : Fin M → ℂ ↦ repetitionCombine M (fun m ↦ repetitionSymbol M x + n m)) :=
    (measurable_repetitionCombine M).comp
      (Measurable.of_eval fun m ↦ measurable_const.add (measurable_pi_apply m))
  have hscale :
      (fun n : Fin M → ℂ ↦ repetitionCombine M (fun m ↦ repetitionSymbol M x + n m)) =
        (fun z : ℂ ↦ Real.sqrt M • z) ∘
          (fun n : Fin M → ℂ ↦ repetitionNormalized M (fun m ↦ repetitionSymbol M x + n m)) := by
    funext n
    simp only [Function.comp_apply, repetitionNormalized_eq_smul_repetitionCombine, smul_smul,
      one_div, mul_inv_cancel₀ hsqrt_ne, one_smul]
  have hmean : Real.sqrt M • x = (M : ℝ) • repetitionSymbol M x := by
    rw [repetitionSymbol_def, smul_smul, one_div]
    congr 1
    calc
      Real.sqrt M = Real.sqrt M * (Real.sqrt M * (Real.sqrt M)⁻¹) := by
        rw [mul_inv_cancel₀ hsqrt_ne, mul_one]
      _ = (Real.sqrt M * Real.sqrt M) * (Real.sqrt M)⁻¹ := by ring
      _ = (M : ℝ) * (Real.sqrt M)⁻¹ := by rw [Real.mul_self_sqrt hM_nonneg]
  refine HasLaw.mk hmeas_comb.aemeasurable ?_
  rw [hscale, ← Measure.map_map (by fun_prop) (measurable_repetitionNormalized_add_symbol M x),
    (repetitionNormalized_hasLaw_singleUse hM x hσ).map_eq,
    map_real_smul_complexGaussian1D_sq x hσ.le (Real.sqrt_nonneg M), hmean]

/-- Pushforward version of coherent $M$-repetition distributional equivalence for any random
noise vector `n : Ω → Fin M → ℂ` with law `repetitionNoiseMeasure M σ`. -/
theorem HasLaw.repetitionNormalized_singleUse {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {M : ℕ} (hM : 0 < M) (x : ℂ) {σ : ℝ} (hσ : 0 < σ)
    {n : Ω → Fin M → ℂ} (hn : HasLaw n (repetitionNoiseMeasure M σ) P) :
    HasLaw (fun ω ↦ repetitionNormalized M (fun m ↦ repetitionSymbol M x + n ω m))
      (complexGaussian1D x (σ ^ 2)) P :=
  (repetitionNormalized_hasLaw_singleUse hM x hσ).comp hn

/-- Exact error-probability invariance under coherent $M$-repetition: for $M > 0$, $\sigma > 0$,
and any measurable decision/error set `E : Set ℂ`, the $M$-repetition error probability equals the
single-use error probability under `InformationTheory.complexGaussian1D x (σ ^ 2)`. -/
theorem repetition_errorProb_eq {M : ℕ} (hM : 0 < M) (x : ℂ) {σ : ℝ} (hσ : 0 < σ)
    {E : Set ℂ} (hE : MeasurableSet E) :
    repetitionNoiseMeasure M σ
        {n | repetitionNormalized M (fun m ↦ repetitionSymbol M x + n m) ∈ E} =
      complexGaussian1D x (σ ^ 2) E := by
  have hlaw := repetitionNormalized_hasLaw_singleUse hM x hσ
  rw [← hlaw.map_eq, Measure.map_apply (measurable_repetitionNormalized_add_symbol M x) hE]
  rfl

/-- Exact error-probability invariance for the unnormalized coherent sum $y' = \sum_m y'_m$: for
$M > 0$, $\sigma > 0$, and any measurable decision/error set `E : Set ℂ`, the probability that the
unnormalized coherent sum lies in the $\sqrt{M}$-scaled set `((Real.sqrt M : ℝ) • ·) '' E` equals
the single-use error probability under `InformationTheory.complexGaussian1D x (σ ^ 2)`. -/
theorem repetitionCombine_errorProb_eq {M : ℕ} (hM : 0 < M) (x : ℂ) {σ : ℝ} (hσ : 0 < σ)
    {E : Set ℂ} (hE : MeasurableSet E) :
    repetitionNoiseMeasure M σ
        {n | repetitionCombine M (fun m ↦ repetitionSymbol M x + n m) ∈
          ((Real.sqrt M : ℝ) • ·) '' E} =
      complexGaussian1D x (σ ^ 2) E := by
  have hsqrt : Real.sqrt M ≠ 0 := Real.sqrt_ne_zero'.mpr (Nat.cast_pos.mpr hM)
  have hset :
      {n : Fin M → ℂ | repetitionCombine M (fun m ↦ repetitionSymbol M x + n m) ∈
          ((Real.sqrt M : ℝ) • ·) '' E} =
        {n : Fin M → ℂ | repetitionNormalized M (fun m ↦ repetitionSymbol M x + n m) ∈ E} := by
    ext n
    simp only [Set.mem_ofPred_eq, Set.mem_image, repetitionNormalized_eq_smul_repetitionCombine]
    constructor
    · rintro ⟨z, hzE, hz⟩
      have hinv : (1 / Real.sqrt M : ℝ) •
          repetitionCombine M (fun m ↦ repetitionSymbol M x + n m) = z := by
        rw [← hz, smul_smul, one_div, inv_mul_cancel₀ hsqrt, one_smul]
      rwa [hinv]
    · intro hn
      refine ⟨(1 / Real.sqrt M : ℝ) • repetitionCombine M (fun m ↦ repetitionSymbol M x + n m),
        hn, ?_⟩
      rw [smul_smul, one_div, mul_inv_cancel₀ hsqrt, one_smul]
  rw [hset]
  exact repetition_errorProb_eq hM x hσ hE

/-- Product noise measure on `Fin N → Fin M → ℂ` for $N$ independent $M$-repetition blocks. -/
def repetitionBlockNoiseMeasure (N M : ℕ) (σ : ℝ) : Measure (Fin N → Fin M → ℂ) :=
  Measure.pi fun _ : Fin N ↦ repetitionNoiseMeasure M σ

/-- Definitional unfolding of `repetitionBlockNoiseMeasure`. -/
theorem repetitionBlockNoiseMeasure_def (N M : ℕ) (σ : ℝ) :
    repetitionBlockNoiseMeasure N M σ =
      Measure.pi fun _ : Fin N ↦ repetitionNoiseMeasure M σ := by rfl

instance isProbabilityMeasure_repetitionBlockNoiseMeasure (N M : ℕ) (σ : ℝ) :
    IsProbabilityMeasure (repetitionBlockNoiseMeasure N M σ) := by
  rw [repetitionBlockNoiseMeasure_def]
  infer_instance

/-- Blockwise normalized coherent receiver output across $N$ symbols, each repeated $M$ times. -/
def repetitionBlockNormalized (N M : ℕ) (y : Fin N → Fin M → ℂ) (i : Fin N) : ℂ :=
  repetitionNormalized M (y i)

/-- Definitional unfolding of `repetitionBlockNormalized`. -/
theorem repetitionBlockNormalized_def (N M : ℕ) (y : Fin N → Fin M → ℂ) (i : Fin N) :
    repetitionBlockNormalized N M y i = repetitionNormalized M (y i) := by rfl

private lemma measurable_repetitionBlockNormalized_add_symbol (N M : ℕ) (x : Fin N → ℂ) :
    Measurable
      (fun n : Fin N → Fin M → ℂ ↦
        fun i : Fin N ↦ repetitionNormalized M (fun m ↦ repetitionSymbol M (x i) + n i m)) :=
  Measurable.of_eval fun i ↦
    (measurable_repetitionNormalized_add_symbol M (x i)).comp (measurable_pi_apply i)

/-- Joint distributional law across an $N$-symbol block under coherent $M$-repetition: for $M > 0$
and $\sigma > 0$, the blockwise normalized coherent receiver outputs have product complex Gaussian
law `Measure.pi fun i ↦ InformationTheory.complexGaussian1D (x i) (σ ^ 2)`. -/
theorem repetitionBlock_hasLaw {N M : ℕ} (hM : 0 < M) (x : Fin N → ℂ) {σ : ℝ} (hσ : 0 < σ) :
    HasLaw
      (fun n : Fin N → Fin M → ℂ ↦
        fun i : Fin N ↦ repetitionNormalized M (fun m ↦ repetitionSymbol M (x i) + n i m))
      (Measure.pi fun i : Fin N ↦ complexGaussian1D (x i) (σ ^ 2))
      (repetitionBlockNoiseMeasure N M σ) := by
  let f : (i : Fin N) → (Fin M → ℂ) → ℂ :=
    fun i n_i ↦ repetitionNormalized M (fun m ↦ repetitionSymbol M (x i) + n_i m)
  have hf_meas : ∀ i : Fin N, Measurable (f i) :=
    fun i ↦ measurable_repetitionNormalized_add_symbol M (x i)
  have hf_law : ∀ i : Fin N,
      (repetitionNoiseMeasure M σ).map (f i) = complexGaussian1D (x i) (σ ^ 2) :=
    fun i ↦ (repetitionNormalized_hasLaw_singleUse hM (x i) hσ).map_eq
  have hsigma : ∀ i : Fin N, SigmaFinite ((repetitionNoiseMeasure M σ).map (f i)) := by
    intro i
    rw [hf_law i]
    infer_instance
  refine HasLaw.mk (measurable_repetitionBlockNormalized_add_symbol N M x).aemeasurable ?_
  rw [repetitionBlockNoiseMeasure_def, Measure.pi_map_pi fun i ↦ (hf_meas i).aemeasurable]
  congr 1
  funext i
  exact hf_law i

/-- Block error-probability invariance under coherent $M$-repetition (Lemma 1): for $M > 0$,
$\sigma > 0$, and any measurable $N$-symbol decision/error region `E : Set (Fin N → ℂ)`, the
$M$-repetition block error probability equals the unrepeated product complex Gaussian error
probability `(Measure.pi fun i : Fin N ↦ InformationTheory.complexGaussian1D (x i) (σ ^ 2)) E`. -/
theorem repetitionBlock_errorProb_eq {N M : ℕ} (hM : 0 < M) (x : Fin N → ℂ)
    {σ : ℝ} (hσ : 0 < σ) {E : Set (Fin N → ℂ)} (hE : MeasurableSet E) :
    repetitionBlockNoiseMeasure N M σ
        {n | (fun i : Fin N ↦
          repetitionNormalized M (fun m ↦ repetitionSymbol M (x i) + n i m)) ∈ E} =
      (Measure.pi fun i : Fin N ↦ complexGaussian1D (x i) (σ ^ 2)) E := by
  have hlaw := repetitionBlock_hasLaw (N := N) hM x hσ
  rw [← hlaw.map_eq,
    Measure.map_apply (measurable_repetitionBlockNormalized_add_symbol N M x) hE]
  rfl

/-- SNR invariance under coherent $M$-repetition: if $P = \|x\|^2$, $\sigma > 0$, $M > 0$, and
$\gamma_1 = P / \sigma^2$, then the per-use SNR is $\gamma_1 / M$ and the post-combining SNR is
$\gamma_1$. -/
theorem repetition_combinedSNR_eq (x : ℂ) {P σ : ℝ} (hP : P = ‖x‖ ^ 2) (hσ : 0 < σ)
    {M : ℕ} (hM : 0 < M) {γ₁ : ℝ} (hγ₁ : γ₁ = P / σ ^ 2) :
    ‖repetitionSymbol M x‖ ^ 2 / σ ^ 2 = repetitionPerUseSNR γ₁ M ∧
      ‖(M : ℝ) • repetitionSymbol M x‖ ^ 2 / ((M : ℝ) * σ ^ 2) = γ₁ := by
  have hM0 : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hM.ne'
  have hσ0 : σ ≠ 0 := hσ.ne'
  have hsqrt_nonneg : 0 ≤ 1 / Real.sqrt M := by positivity
  have hsqrt_sq : Real.sqrt M ^ 2 = (M : ℝ) := Real.sq_sqrt (Nat.cast_nonneg M)
  constructor
  · rw [hγ₁, hP, repetitionPerUseSNR_def, repetitionSymbol_def, norm_smul,
      Real.norm_of_nonneg hsqrt_nonneg, mul_pow, one_div, inv_pow, hsqrt_sq]
    field_simp [hσ0, hM0]
  · rw [hγ₁, hP, repetitionSymbol_def, smul_smul, norm_smul,
      Real.norm_of_nonneg (mul_nonneg (Nat.cast_nonneg M) hsqrt_nonneg), mul_pow, mul_pow,
      one_div, inv_pow, hsqrt_sq]
    field_simp [hσ0, hM0]

/-- Linear rate scaling under coherent $M$-repetition: for $\gamma_1 > 0$ and $M > 0$, setting
$\gamma = \gamma_1 / M$ and $\kappa = R_1 / \gamma_1$ gives `repetitionRate R₁ M = κ * γ`. -/
theorem repetitionRate_eq_mul (R₁ : ℝ) {γ₁ : ℝ} (hγ₁ : 0 < γ₁) {M : ℕ} (hM : 0 < M)
    {γ κ : ℝ} (hγ : γ = repetitionPerUseSNR γ₁ M) (hκ : κ = R₁ / γ₁) :
    repetitionRate R₁ M = κ * γ := by
  have hγ₁0 : γ₁ ≠ 0 := hγ₁.ne'
  have hM0 : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hM.ne'
  rw [repetitionRate_def, hγ, repetitionPerUseSNR_def, hκ]
  field_simp [hγ₁0, hM0]

end Papers.arxiv_2105_11272

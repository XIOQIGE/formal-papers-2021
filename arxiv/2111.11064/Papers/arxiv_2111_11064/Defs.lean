module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael Koller, Benedikt Fesl, Nurettin
   Turan, Wolfgang Utschick, "An Asymptotically Optimal Approximation of the Conditional Mean
   Channel Estimator based on Gaussian Mixture Models", arXiv:2111.11064 (v1),
   https://arxiv.org/abs/2111.11064. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import TauCeti.Probability.Distributions.Gaussian.ProperComplex.PDF
public import TauCeti.Analysis.Convolution.Basic
import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Moments
import TauCeti.Probability.Density

/-!
# Signal Model, Conditional Mean Channel Estimator, and MSE Optimality

This module formalizes the additive complex Gaussian single-input multiple-output (SIMO) receive
signal model `y = h + n` on `ℂ^N`, the marginal receive-signal probability density `f_y` as the
convolution of the channel density `f_h` and the proper complex Gaussian noise density `f_n`, the
posterior channel density `f_{h|y}`, the conditional mean channel estimator `ĥ(y) = E[h | y]`, and
its exact mean-square error (MSE) Pythagorean decomposition and optimality under standard Lean
axioms.

## Main declarations

* `Papers.arxiv_2111_11064.norm_toLp_two_eq_norm_complexToRealEuclidean`: Euclidean `L²` norm
  identity on `ℂ^N`.
* `Papers.arxiv_2111_11064.noisePDF`: zero-mean proper complex Gaussian noise density `f_n` with
  covariance matrix `S`.
* `Papers.arxiv_2111_11064.channelMeasure`: channel law on `ℂ^N` induced by density `f_h`.
* `Papers.arxiv_2111_11064.channelObsJointMeasure`: joint law of `(h, y)` with `y = h + n` and
  independent proper complex Gaussian noise `n ~ 𝒩_ℂ(0, S)`.
* `Papers.arxiv_2111_11064.obsPDF`: marginal receive-signal density `f_y(y) = (f_h * f_n)(y)`.
* `Papers.arxiv_2111_11064.condChannelPDF`: posterior channel density `f_{h|y}(h | y)`.
* `Papers.arxiv_2111_11064.condMeanEstimator`: conditional mean channel estimator `ĥ(y)`.
* `Papers.arxiv_2111_11064.channelMSE`: mean-square Euclidean error `E[‖h - g(y)‖₂²]`.
* `Papers.arxiv_2111_11064.channelMSE_eq_add` and
  `Papers.arxiv_2111_11064.channelMSE_condMeanEstimator_le`: MSE Pythagorean identity and
  optimality of `condMeanEstimator`.

## Source correspondence

* `arXiv:2111.11064v1`, Section 2 (``, ``,
  ``) and Section 3.2 (convolution representation of `f_y`, lines 287–288).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2111_11064

open MeasureTheory ProbabilityTheory Matrix Filter Set
open scoped ComplexOrder Convolution Matrix ENNReal
open TauCeti TauCeti.Probability

/-! ### Euclidean `L²` Norm on `ℂ^N` -/

private lemma norm_toLp_two_sq {N : ℕ} (z : Fin N → ℂ) :
    ‖WithLp.toLp 2 z‖ ^ 2 = ∑ i : Fin N, ‖z i‖ ^ 2 :=
  EuclideanSpace.norm_sq_eq (WithLp.toLp 2 z)

/-- The complex Euclidean `L²` norm on `ℂ^N` equals the norm of its `ℝ^(2N)` coordinate image. -/
theorem norm_toLp_two_eq_norm_complexToRealEuclidean {N : ℕ} (z : Fin N → ℂ) :
    ‖WithLp.toLp 2 z‖ = ‖complexToRealEuclidean (Fin N) z‖ := by
  refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [norm_toLp_two_sq, EuclideanSpace.norm_sq_eq, Fintype.sum_sum_type, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [complexToRealEuclidean_apply, Sum.elim_inl, Sum.elim_inr, Real.norm_eq_abs, sq_abs]
  rw [Complex.sq_norm, Complex.normSq_apply]; ring

private lemma norm_le_norm_toLp_two {N : ℕ} (z : Fin N → ℂ) : ‖z‖ ≤ ‖WithLp.toLp 2 z‖ :=
  (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun i ↦ PiLp.norm_apply_le (WithLp.toLp 2 z) i
private lemma continuous_toLp_two {N : ℕ} :
    Continuous (WithLp.toLp 2 : (Fin N → ℂ) → EuclideanSpace ℂ (Fin N)) :=
  (EuclideanSpace.equiv (Fin N) ℂ).symm.continuous
private lemma norm_sub_toLp_sq_le {N : ℕ} (a b : Fin N → ℂ) :
    ‖WithLp.toLp 2 (a - b)‖ ^ 2 ≤ 2 * ‖WithLp.toLp 2 a‖ ^ 2 + 2 * ‖WithLp.toLp 2 b‖ ^ 2 := by
  have htri : ‖WithLp.toLp 2 (a - b)‖ ≤ ‖WithLp.toLp 2 a‖ + ‖WithLp.toLp 2 b‖ :=
    norm_sub_le (WithLp.toLp 2 a) (WithLp.toLp 2 b)
  have h1 := pow_le_pow_left₀ (norm_nonneg _) htri 2
  nlinarith [sq_nonneg (‖WithLp.toLp 2 a‖ - ‖WithLp.toLp 2 b‖)]

/-- Any integrable density `f_h` with finite second Euclidean moment has finite first moment. -/
theorem integrable_firstMoment_of_secondMoment {N : ℕ} {f_h : (Fin N → ℂ) → ℝ}
    (hf : Integrable f_h volume)
    (hf_mom2 : Integrable (fun h ↦ ‖WithLp.toLp 2 h‖ ^ 2 * f_h h) volume) :
    Integrable (fun h ↦ ‖WithLp.toLp 2 h‖ * f_h h) volume := by
  have hsm : AEStronglyMeasurable (fun h : Fin N → ℂ ↦ ‖WithLp.toLp 2 h‖ * f_h h) volume :=
    (continuous_norm.comp continuous_toLp_two).aestronglyMeasurable.mul hf.aestronglyMeasurable
  refine (hf.norm.add hf_mom2.norm).mono' hsm (Filter.Eventually.of_forall fun h ↦ ?_)
  dsimp only [Pi.add_apply]; simp only [Real.norm_eq_abs, abs_mul, abs_pow,
    abs_of_nonneg (norm_nonneg _)]
  have h1 : ‖WithLp.toLp 2 h‖ ≤ 1 + ‖WithLp.toLp 2 h‖ ^ 2 := by
    nlinarith [sq_nonneg (‖WithLp.toLp 2 h‖ - 1)]
  nlinarith [abs_nonneg (f_h h)]

/-! ### Additive Proper Complex Gaussian Noise PDF `f_n` -/

/-- Zero-mean proper complex Gaussian receiver noise density `f_n(z) = 𝒩_ℂ(z; 0, S)`. -/
noncomputable def noisePDF {N : ℕ} (S : Matrix (Fin N) (Fin N) ℂ) (z : Fin N → ℂ) : ℝ :=
  properComplexGaussianPDFReal 0 S z
theorem noisePDF_def {N : ℕ} (S : Matrix (Fin N) (Fin N) ℂ) :
    noisePDF S = properComplexGaussianPDFReal 0 S := by rfl
@[simp] theorem noisePDF_apply {N : ℕ} (S : Matrix (Fin N) (Fin N) ℂ) (z : Fin N → ℂ) :
    noisePDF S z = properComplexGaussianPDFReal 0 S z := by rfl

/-- Explicit exponential quadratic-form formula for `noisePDF` when `S` is positive definite. -/
theorem noisePDF_of_posDef {N : ℕ} {S : Matrix (Fin N) (Fin N) ℂ} (hS : S.PosDef)
    (z : Fin N → ℂ) :
    noisePDF S z = Real.exp (-(star z ⬝ᵥ S⁻¹ *ᵥ z).re) / (Real.pi ^ N * S.det.re) := by
  rw [noisePDF_apply, properComplexGaussianPDFReal_of_posDef 0 z hS]; simp

/-- At positive-definite covariance `S`, `noisePDF S` is strictly positive everywhere on `ℂ^N`. -/
theorem noisePDF_pos {N : ℕ} {S : Matrix (Fin N) (Fin N) ℂ} (hS : S.PosDef) (z : Fin N → ℂ) :
    0 < noisePDF S z := properComplexGaussianPDFReal_pos 0 z hS

/-- The Gaussian noise density `noisePDF S` is everywhere nonnegative. -/
theorem noisePDF_nonneg {N : ℕ} (S : Matrix (Fin N) (Fin N) ℂ) (z : Fin N → ℂ) :
    0 ≤ noisePDF S z := properComplexGaussianPDFReal_nonneg 0 S z

/-- The Gaussian noise density `noisePDF S` is continuous on `ℂ^N`. -/
@[fun_prop]
theorem continuous_noisePDF {N : ℕ} (S : Matrix (Fin N) (Fin N) ℂ) : Continuous (noisePDF S) := by
  by_cases hS : S.PosDef
  · rw [funext (noisePDF_of_posDef hS)]; simp only [dotProduct, mulVec]; fun_prop
  · rw [show noisePDF S = fun _ ↦ 0 from
      funext fun z ↦ by simp [properComplexGaussianPDFReal_of_not_posDef 0 z hS]]
    exact continuous_const

/-- Pointwise upper bound `noisePDF S z ≤ (π^N det S)⁻¹` when `S` is positive definite. -/
theorem noisePDF_le {N : ℕ} {S : Matrix (Fin N) (Fin N) ℂ} (hS : S.PosDef) (z : Fin N → ℂ) :
    noisePDF S z ≤ (Real.pi ^ N * S.det.re)⁻¹ := by
  rw [noisePDF_of_posDef hS z]
  have hdet : 0 < S.det.re := (Complex.pos_iff.mp hS.det_pos).1
  have hexp : Real.exp (-(star z ⬝ᵥ S⁻¹ *ᵥ z).re) ≤ 1 :=
    Real.exp_le_one_iff.mpr (neg_nonpos.mpr (hS.inv.posSemidef.re_dotProduct_nonneg z))
  exact (div_le_div_of_nonneg_right hexp (by positivity)).trans_eq (one_div _)

/-- Global strict positive upper bound on `noisePDF S` when `S` is positive definite. -/
theorem bddAbove_range_noisePDF {N : ℕ} {S : Matrix (Fin N) (Fin N) ℂ} (hS : S.PosDef) :
    ∃ B > 0, ∀ z, noisePDF S z ≤ B := by
  have hdet : 0 < S.det.re := (Complex.pos_iff.mp hS.det_pos).1
  exact ⟨(Real.pi ^ N * S.det.re)⁻¹, by positivity, noisePDF_le hS⟩

/-- The Gaussian noise density `noisePDF S` is integrable with respect to Lebesgue measure. -/
theorem integrable_noisePDF {N : ℕ} (S : Matrix (Fin N) (Fin N) ℂ) :
    Integrable (noisePDF S) volume := integrable_properComplexGaussianPDFReal 0 S

/-- The Gaussian noise density `noisePDF S` integrates to `1` when `S` is positive definite. -/
theorem integral_noisePDF_eq_one {N : ℕ} {S : Matrix (Fin N) (Fin N) ℂ} (hS : S.PosDef) :
    ∫ z, noisePDF S z = 1 := integral_properComplexGaussianPDFReal_eq_one 0 hS

/-- For every `y`, the shifted noise kernel `h ↦ noisePDF S (y - h)` integrates to `1`. -/
theorem integral_noisePDF_sub_eq_one {N : ℕ} {S : Matrix (Fin N) (Fin N) ℂ} (hS : S.PosDef)
    (y : Fin N → ℂ) : ∫ h, noisePDF S (y - h) = 1 := by
  rw [integral_sub_left_eq_self (noisePDF S) volume y, integral_noisePDF_eq_one hS]

private lemma integrable_norm_toLp_sq_mul_noisePDF {N : ℕ} {S : Matrix (Fin N) (Fin N) ℂ}
    (hS : S.PosDef) :
    Integrable (fun z : Fin N → ℂ ↦ ‖WithLp.toLp 2 z‖ ^ 2 * noisePDF S z) volume := by
  have hcoord : ∀ i : Fin N,
      Integrable (fun z : Fin N → ℂ ↦ ‖z i‖ ^ 2 * noisePDF S z) volume := fun i ↦ by
    have hm := integrable_norm_sq_sub_eval_properComplexGaussianMeasure 0 S i
    simp only [Pi.zero_apply, sub_zero, properComplexGaussianMeasure_eq_withDensity 0 hS,
      properComplexGaussianPDF_eq_ofReal] at hm
    simpa only [noisePDF_apply, smul_eq_mul, mul_comm] using (integrable_withDensity_ofReal_iff
      (measurable_properComplexGaussianPDFReal 0 S).aemeasurable
      (Filter.Eventually.of_forall (properComplexGaussianPDFReal_nonneg 0 S))).mp hm
  have hsum : Integrable (fun z : Fin N → ℂ ↦ ∑ i : Fin N, ‖z i‖ ^ 2 * noisePDF S z) volume := by
    classical
    refine Finset.induction_on Finset.univ (by simp) fun i s hi ih ↦
      ((hcoord i).add ih).congr
        (Filter.Eventually.of_forall fun z ↦ by simp [Finset.sum_insert hi])
  exact hsum.congr (Filter.Eventually.of_forall fun z ↦ by
    dsimp only; rw [← Finset.sum_mul, norm_toLp_two_sq])

/-- Finite second Euclidean moment of `h ↦ noisePDF S (y - h)` for every `y ∈ ℂ^N`. -/
theorem integrable_norm_toLp_sq_mul_noisePDF_sub {N : ℕ} {S : Matrix (Fin N) (Fin N) ℂ}
    (hS : S.PosDef) (y : Fin N → ℂ) :
    Integrable (fun h : Fin N → ℂ ↦ ‖WithLp.toLp 2 h‖ ^ 2 * noisePDF S (y - h)) volume := by
  have hunshift :
      Integrable (fun z : Fin N → ℂ ↦ ‖WithLp.toLp 2 (y - z)‖ ^ 2 * noisePDF S z) volume := by
    have hc : Continuous (fun z : Fin N → ℂ ↦ ‖WithLp.toLp 2 (y - z)‖ ^ 2 * noisePDF S z) :=
      ((continuous_norm.comp (continuous_toLp_two.comp (by fun_prop))).pow 2).mul
        (continuous_noisePDF S)
    refine (((integrable_noisePDF S).const_mul (2 * ‖WithLp.toLp 2 y‖ ^ 2)).add
      ((integrable_norm_toLp_sq_mul_noisePDF hS).const_mul 2)).mono' hc.aestronglyMeasurable
      (Filter.Eventually.of_forall fun z ↦ ?_)
    dsimp only [Pi.add_apply]
    have hnn := noisePDF_nonneg S z; have hsq := norm_sub_toLp_sq_le y z
    rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) hnn)]; nlinarith
  exact (hunshift.comp_sub_left y).congr (Filter.Eventually.of_forall fun h ↦ by
    dsimp only [Function.comp_def]; simp [sub_sub_cancel])

/-- Finite first Euclidean moment of `h ↦ noisePDF S (y - h)` for every `y ∈ ℂ^N`. -/
theorem integrable_norm_toLp_mul_noisePDF_sub {N : ℕ} {S : Matrix (Fin N) (Fin N) ℂ}
    (hS : S.PosDef) (y : Fin N → ℂ) :
    Integrable (fun h : Fin N → ℂ ↦ ‖WithLp.toLp 2 h‖ * noisePDF S (y - h)) volume :=
  integrable_firstMoment_of_secondMoment ((integrable_noisePDF S).comp_sub_left y)
    (integrable_norm_toLp_sq_mul_noisePDF_sub hS y)

/-! ### Signal Model `y = h + n`, Joint Law, and Marginal Receive-Signal PDF `f_y` -/

/-- Channel distribution on `ℂ^N` with Lebesgue density `f_h`. -/
noncomputable def channelMeasure {N : ℕ} (f_h : (Fin N → ℂ) → ℝ) : Measure (Fin N → ℂ) :=
  volume.withDensity (fun h ↦ ENNReal.ofReal (f_h h))
theorem channelMeasure_def {N : ℕ} (f_h : (Fin N → ℂ) → ℝ) :
    channelMeasure f_h = volume.withDensity (fun h ↦ ENNReal.ofReal (f_h h)) := by rfl

/-- When `f_h ≥ 0` and `∫ f_h = 1`, `channelMeasure f_h` is a probability measure. -/
theorem isProbabilityMeasure_channelMeasure {N : ℕ} {f_h : (Fin N → ℂ) → ℝ}
    (hf_nn : ∀ h, 0 ≤ f_h h) (hf_int : ∫ h, f_h h = 1) :
    IsProbabilityMeasure (channelMeasure f_h) := by
  constructor
  rw [channelMeasure_def, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal (integrable_of_integral_eq_one hf_int)
      (Filter.Eventually.of_forall hf_nn), hf_int, ENNReal.ofReal_one]

/-- Joint law of `(h, y)` under `y = h + n` with independent noise `n ~ 𝒩_ℂ(0, S)`. -/
noncomputable def channelObsJointMeasure {N : ℕ} (S : Matrix (Fin N) (Fin N) ℂ)
    (f_h : (Fin N → ℂ) → ℝ) : Measure ((Fin N → ℂ) × (Fin N → ℂ)) :=
  ((channelMeasure f_h).prod (properComplexGaussianMeasure 0 S)).map
    (fun hn ↦ (hn.1, hn.1 + hn.2))
theorem channelObsJointMeasure_def {N : ℕ} (S : Matrix (Fin N) (Fin N) ℂ)
    (f_h : (Fin N → ℂ) → ℝ) : channelObsJointMeasure S f_h =
      ((channelMeasure f_h).prod (properComplexGaussianMeasure 0 S)).map
        (fun hn ↦ (hn.1, hn.1 + hn.2)) := by rfl

/-- Marginal receive-signal probability density `f_y(y) = ∫ f_n(y - h) f_h(h) dh`. -/
noncomputable def obsPDF {N : ℕ} (S : Matrix (Fin N) (Fin N) ℂ) (f_h : (Fin N → ℂ) → ℝ)
    (y : Fin N → ℂ) : ℝ := ∫ h, noisePDF S (y - h) * f_h h
theorem obsPDF_def {N : ℕ} (S : Matrix (Fin N) (Fin N) ℂ) (f_h : (Fin N → ℂ) → ℝ) :
    obsPDF S f_h = fun y ↦ ∫ h, noisePDF S (y - h) * f_h h := by rfl
theorem obsPDF_apply {N : ℕ} (S : Matrix (Fin N) (Fin N) ℂ) (f_h : (Fin N → ℂ) → ℝ)
    (y : Fin N → ℂ) : obsPDF S f_h y = ∫ h, noisePDF S (y - h) * f_h h := by rfl

/-- Convolution representation `f_y = f_h * f_n` of the marginal receive-signal density. -/
theorem obsPDF_eq_convolution {N : ℕ} (S : Matrix (Fin N) (Fin N) ℂ) (f_h : (Fin N → ℂ) → ℝ) :
    obsPDF S f_h = f_h ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] noisePDF S := by
  ext y; rw [obsPDF_apply, MeasureTheory.convolution_def]; congr 1 with h; simp [mul_comm]

/-- For any integrable `f_h`, the integrand `h ↦ noisePDF S (y - h) * f_h h` of `obsPDF` is
integrable for every `y ∈ ℂ^N`. -/
theorem integrable_noisePDF_sub_mul {N : ℕ} (S : Matrix (Fin N) (Fin N) ℂ) {f_h : (Fin N → ℂ) → ℝ}
    (hf : Integrable f_h volume) (y : Fin N → ℂ) :
    Integrable (fun h ↦ noisePDF S (y - h) * f_h h) volume := by
  by_cases hS : S.PosDef
  · obtain ⟨B, _, hB⟩ := bddAbove_range_noisePDF hS
    have hc : Continuous (fun h : Fin N → ℂ ↦ noisePDF S (y - h)) := by fun_prop
    exact hf.bdd_mul hc.aestronglyMeasurable (Filter.Eventually.of_forall fun h ↦ by
      rw [Real.norm_of_nonneg (noisePDF_nonneg S (y - h))]; exact hB (y - h))
  · rw [show (fun h ↦ noisePDF S (y - h) * f_h h) = 0 from funext fun h ↦ by
      simp [properComplexGaussianPDFReal_of_not_posDef 0 (y - h) hS]]
    exact integrable_zero _ _ _

/-- Nonnegativity of `obsPDF S f_h` whenever `f_h` is nonnegative. -/
theorem obsPDF_nonneg {N : ℕ} (S : Matrix (Fin N) (Fin N) ℂ) {f_h : (Fin N → ℂ) → ℝ}
    (hf_nn : ∀ h, 0 ≤ f_h h) (y : Fin N → ℂ) : 0 ≤ obsPDF S f_h y :=
  integral_nonneg fun h ↦ mul_nonneg (noisePDF_nonneg S (y - h)) (hf_nn h)

/-- Strict positivity everywhere of the marginal receive-signal density `f_y(y) > 0` for any
positive-definite noise covariance `S` and continuous channel density `f_h`. -/
theorem obsPDF_pos {N : ℕ} {S : Matrix (Fin N) (Fin N) ℂ} {f_h : (Fin N → ℂ) → ℝ}
    (hS : S.PosDef) (hf_cont : Continuous f_h) (hf_nn : ∀ h, 0 ≤ f_h h)
    (hf_int : ∫ h, f_h h = 1) (y : Fin N → ℂ) : 0 < obsPDF S f_h y := by
  have hex : ∃ h₀ : Fin N → ℂ, 0 < f_h h₀ := by
    by_contra! hall
    have hzero : f_h = 0 := funext fun h ↦ le_antisymm (hall h) (hf_nn h)
    simp [hzero] at hf_int
  obtain ⟨h₀, hh₀⟩ := hex
  let φ : (Fin N → ℂ) → ℝ := fun h ↦ noisePDF S (y - h) * f_h h
  have hφ_cont : Continuous φ := by fun_prop
  have hφ_nn : ∀ h, 0 ≤ φ h := fun h ↦ mul_nonneg (noisePDF_nonneg S (y - h)) (hf_nn h)
  have hφ_int : Integrable φ volume :=
    integrable_noisePDF_sub_mul S (integrable_of_integral_eq_one hf_int) y
  rw [obsPDF_apply, integral_pos_iff_support_of_nonneg hφ_nn hφ_int]
  exact ((isOpen_lt continuous_const hφ_cont).measure_pos volume
    ⟨h₀, mul_pos (noisePDF_pos hS (y - h₀)) hh₀⟩).trans_le (measure_mono fun _ hh ↦ ne_of_gt hh)

/-- Joint Lebesgue-integral identity for `channelObsJointMeasure S f_h` against any nonnegative
measurable test function `φ`. -/
theorem lintegral_channelObsJointMeasure {N : ℕ} {S : Matrix (Fin N) (Fin N) ℂ}
    {f_h : (Fin N → ℂ) → ℝ} (hS : S.PosDef) (hf_meas : Measurable f_h) (hf_nn : ∀ h, 0 ≤ f_h h)
    {φ : (Fin N → ℂ) × (Fin N → ℂ) → ℝ≥0∞} (hφ : Measurable φ) :
    ∫⁻ p, φ p ∂channelObsJointMeasure S f_h =
      ∫⁻ y, ∫⁻ h, ENNReal.ofReal (noisePDF S (y - h) * f_h h) * φ (h, y) := by
  have hmap_meas : Measurable (fun hn : (Fin N → ℂ) × (Fin N → ℂ) ↦ (hn.1, hn.1 + hn.2)) := by
    fun_prop
  rw [channelObsJointMeasure_def, lintegral_map hφ hmap_meas,
    lintegral_prod (fun hn ↦ φ (hn.1, hn.1 + hn.2)) (hφ.comp hmap_meas).aemeasurable]
  have hinner : ∀ h : Fin N → ℂ, ∫⁻ n, φ (h, h + n) ∂properComplexGaussianMeasure 0 S =
      ∫⁻ y, ENNReal.ofReal (noisePDF S (y - h)) * φ (h, y) := fun h ↦ by
    have hφh : Measurable (fun n : Fin N → ℂ ↦ φ (h, h + n)) := by fun_prop
    rw [properComplexGaussianMeasure_eq_withDensity 0 hS, properComplexGaussianPDF_eq_ofReal,
      lintegral_withDensity_eq_lintegral_mul volume
        (measurable_properComplexGaussianPDFReal 0 S).ennreal_ofReal hφh]
    let ψ : (Fin N → ℂ) → ℝ≥0∞ := fun y ↦ ENNReal.ofReal (noisePDF S (y - h)) * φ (h, y)
    simpa only [ψ, Pi.mul_apply, noisePDF_apply, add_sub_cancel_left] using
      lintegral_add_left_eq_self (μ := volume) ψ h
  simp_rw [hinner, channelMeasure_def]
  have hjoint : Measurable (fun hy : (Fin N → ℂ) × (Fin N → ℂ) ↦
      ENNReal.ofReal (noisePDF S (hy.2 - hy.1)) * φ hy) := by fun_prop
  rw [lintegral_withDensity_eq_lintegral_mul volume hf_meas.ennreal_ofReal
    hjoint.lintegral_prod_right']
  dsimp only [Pi.mul_apply]
  have hmul : ∀ h : Fin N → ℂ,
      ENNReal.ofReal (f_h h) * (∫⁻ y, ENNReal.ofReal (noisePDF S (y - h)) * φ (h, y)) =
        ∫⁻ y, ENNReal.ofReal (noisePDF S (y - h) * f_h h) * φ (h, y) := fun h ↦ by
    have hmy : Measurable (fun y : Fin N → ℂ ↦ ENNReal.ofReal (noisePDF S (y - h)) * φ (h, y)) :=
      by fun_prop
    rw [← lintegral_const_mul _ hmy]
    exact lintegral_congr fun y ↦ by
      rw [← mul_assoc, ← ENNReal.ofReal_mul (hf_nn h), mul_comm (f_h h)]
  simp_rw [hmul]
  have hm : Measurable (fun hy : (Fin N → ℂ) × (Fin N → ℂ) ↦
      ENNReal.ofReal (noisePDF S (hy.2 - hy.1) * f_h hy.1) * φ hy) := by fun_prop
  exact lintegral_lintegral_swap hm.aemeasurable

/-- Density representation of `channelObsJointMeasure S f_h` with respect to product Lebesgue
measure on `ℂ^N × ℂ^N`. -/
theorem channelObsJointMeasure_eq_withDensity {N : ℕ} {S : Matrix (Fin N) (Fin N) ℂ}
    {f_h : (Fin N → ℂ) → ℝ} (hS : S.PosDef) (hf_meas : Measurable f_h) (hf_nn : ∀ h, 0 ≤ f_h h) :
    channelObsJointMeasure S f_h =
      (volume : Measure ((Fin N → ℂ) × (Fin N → ℂ))).withDensity
        (fun p ↦ ENNReal.ofReal (noisePDF S (p.2 - p.1) * f_h p.1)) := by
  ext s hs
  have hdens_meas : Measurable
      (fun p : (Fin N → ℂ) × (Fin N → ℂ) ↦ ENNReal.ofReal (noisePDF S (p.2 - p.1) * f_h p.1)) :=
    by fun_prop
  rw [← lintegral_indicator_one hs,
    lintegral_channelObsJointMeasure hS hf_meas hf_nn (measurable_one.indicator hs),
    withDensity_apply _ hs, ← lintegral_indicator hs, Measure.volume_eq_prod,
    lintegral_prod_symm _ (hdens_meas.indicator hs).aemeasurable]
  refine lintegral_congr fun y ↦ lintegral_congr fun h ↦ ?_
  by_cases hmem : (h, y) ∈ s <;> simp [hmem]

/-- For any integrable `f_h`, the marginal receive-signal density `obsPDF S f_h` is integrable. -/
theorem integrable_obsPDF {N : ℕ} (S : Matrix (Fin N) (Fin N) ℂ) {f_h : (Fin N → ℂ) → ℝ}
    (hf : Integrable f_h volume) : Integrable (obsPDF S f_h) volume := by
  rw [obsPDF_eq_convolution]
  exact hf.integrable_convolution (ContinuousLinearMap.lsmul ℝ ℝ) (integrable_noisePDF S)

/-- Continuity of `obsPDF S f_h` whenever `f_h` is integrable. -/
theorem continuous_obsPDF {N : ℕ} (S : Matrix (Fin N) (Fin N) ℂ) {f_h : (Fin N → ℂ) → ℝ}
    (hf : Integrable f_h volume) : Continuous (obsPDF S f_h) := by
  by_cases hS : S.PosDef
  · rw [obsPDF_eq_convolution]
    obtain ⟨B, _, hB⟩ := bddAbove_range_noisePDF hS
    have hbdd : BddAbove (range fun z : Fin N → ℂ ↦ ‖noisePDF S z‖) := ⟨B, by
      rintro _ ⟨z, rfl⟩; dsimp only; rw [Real.norm_of_nonneg (noisePDF_nonneg S z)]; exact hB z⟩
    exact hbdd.continuous_convolution_right_of_integrable (ContinuousLinearMap.lsmul ℝ ℝ) hf
      (continuous_noisePDF S)
  · rw [show obsPDF S f_h = fun _ ↦ 0 from funext fun y ↦ by
      simp [obsPDF_apply, properComplexGaussianPDFReal_of_not_posDef 0 _ hS]]
    exact continuous_const

/-- When `S` is positive definite and `∫ f_h = 1`, `obsPDF S f_h` integrates to `1`. -/
theorem integral_obsPDF_eq_one {N : ℕ} {S : Matrix (Fin N) (Fin N) ℂ} {f_h : (Fin N → ℂ) → ℝ}
    (hS : S.PosDef) (hf_int : ∫ h, f_h h = 1) : ∫ y, obsPDF S f_h y = 1 := by
  have hf := integrable_of_integral_eq_one hf_int
  have hconv : ∫ y, obsPDF S f_h y =
      ∫ y, (f_h ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] noisePDF S) y := by
    simp_rw [obsPDF_eq_convolution]
  rw [hconv,
    MeasureTheory.integral_convolution (ContinuousLinearMap.lsmul ℝ ℝ) hf (integrable_noisePDF S)]
  simp [hf_int, integral_properComplexGaussianPDFReal_eq_one 0 hS]

/-- The second marginal of `channelObsJointMeasure S f_h` has Lebesgue density `obsPDF S f_h`. -/
theorem map_snd_channelObsJointMeasure {N : ℕ} {S : Matrix (Fin N) (Fin N) ℂ}
    {f_h : (Fin N → ℂ) → ℝ} (hS : S.PosDef) (hf_meas : Measurable f_h)
    (hf_nn : ∀ h, 0 ≤ f_h h) (hf_int : ∫ h, f_h h = 1) :
    (channelObsJointMeasure S f_h).map Prod.snd =
      volume.withDensity (fun y ↦ ENNReal.ofReal (obsPDF S f_h y)) := by
  have hf := integrable_of_integral_eq_one hf_int
  ext s hs
  rw [Measure.map_apply measurable_snd hs, ← lintegral_indicator_one (measurable_snd hs),
    lintegral_channelObsJointMeasure hS hf_meas hf_nn
      (measurable_one.indicator (measurable_snd hs)),
    withDensity_apply _ hs, ← lintegral_indicator hs]
  refine lintegral_congr fun y ↦ ?_
  by_cases hy : y ∈ s
  · simp only [Set.mem_preimage, hy, Set.indicator_of_mem, Pi.one_apply, mul_one]
    exact (ofReal_integral_eq_lintegral_ofReal (integrable_noisePDF_sub_mul S hf y)
      (Filter.Eventually.of_forall fun h ↦
        mul_nonneg (noisePDF_nonneg S (y - h)) (hf_nn h))).symm
  · simp [hy]

/-- Measurability of `obsPDF S f_h` whenever `f_h` is measurable. -/
theorem measurable_obsPDF {N : ℕ} (S : Matrix (Fin N) (Fin N) ℂ) {f_h : (Fin N → ℂ) → ℝ}
    (hf_meas : Measurable f_h) : Measurable (obsPDF S f_h) := by
  have hm : Measurable
      (fun yh : (Fin N → ℂ) × (Fin N → ℂ) ↦ noisePDF S (yh.1 - yh.2) * f_h yh.2) := by fun_prop
  exact (hm.stronglyMeasurable.integral_prod_right' (ν := volume)).measurable

/-! ### Posterior Channel PDF `f_{h|y}` -/

/-- Conditional channel probability density `f_{h|y}(h | y) = f_n(y - h) f_h(h) / f_y(y)`. -/
noncomputable def condChannelPDF {N : ℕ} (S : Matrix (Fin N) (Fin N) ℂ) (f_h : (Fin N → ℂ) → ℝ)
    (h y : Fin N → ℂ) : ℝ := noisePDF S (y - h) * f_h h / obsPDF S f_h y
theorem condChannelPDF_def {N : ℕ} (S : Matrix (Fin N) (Fin N) ℂ) (f_h : (Fin N → ℂ) → ℝ) :
    condChannelPDF S f_h = fun h y ↦ noisePDF S (y - h) * f_h h / obsPDF S f_h y := by rfl
theorem condChannelPDF_apply {N : ℕ} (S : Matrix (Fin N) (Fin N) ℂ) (f_h : (Fin N → ℂ) → ℝ)
    (h y : Fin N → ℂ) :
    condChannelPDF S f_h h y = noisePDF S (y - h) * f_h h / obsPDF S f_h y := by rfl

/-- Nonnegativity of `condChannelPDF S f_h h y` when `f_h ≥ 0`. -/
theorem condChannelPDF_nonneg {N : ℕ} (S : Matrix (Fin N) (Fin N) ℂ) {f_h : (Fin N → ℂ) → ℝ}
    (hf_nn : ∀ h, 0 ≤ f_h h) (h y : Fin N → ℂ) : 0 ≤ condChannelPDF S f_h h y :=
  div_nonneg (mul_nonneg (noisePDF_nonneg S (y - h)) (hf_nn h)) (obsPDF_nonneg S hf_nn y)

/-- Integrability of `h ↦ condChannelPDF S f_h h y` for every `y ∈ ℂ^N` when `f_h` is
integrable. -/
theorem integrable_condChannelPDF {N : ℕ} (S : Matrix (Fin N) (Fin N) ℂ) {f_h : (Fin N → ℂ) → ℝ}
    (hf : Integrable f_h volume) (y : Fin N → ℂ) :
    Integrable (fun h ↦ condChannelPDF S f_h h y) volume :=
  (integrable_noisePDF_sub_mul S hf y).div_const (obsPDF S f_h y)

/-- For every `y ∈ ℂ^N`, `h ↦ condChannelPDF S f_h h y` integrates to `1`. -/
theorem integral_condChannelPDF_eq_one {N : ℕ} {S : Matrix (Fin N) (Fin N) ℂ}
    {f_h : (Fin N → ℂ) → ℝ} (hS : S.PosDef) (hf_cont : Continuous f_h)
    (hf_nn : ∀ h, 0 ≤ f_h h) (hf_int : ∫ h, f_h h = 1) (y : Fin N → ℂ) :
    ∫ h, condChannelPDF S f_h h y = 1 := by
  simp only [condChannelPDF_apply, div_eq_mul_inv]
  rw [integral_mul_const, ← obsPDF_apply,
    mul_inv_cancel₀ (obsPDF_pos hS hf_cont hf_nn hf_int y).ne']

/-! ### Conditional Mean Channel Estimator `ĥ` and MSE Optimality -/

/-- Conditional mean channel estimator `ĥ(y) = ∫ f_{h|y}(h | y) • h dh`. -/
noncomputable def condMeanEstimator {N : ℕ} (S : Matrix (Fin N) (Fin N) ℂ) (f_h : (Fin N → ℂ) → ℝ)
    (y : Fin N → ℂ) : Fin N → ℂ := ∫ h, condChannelPDF S f_h h y • h
theorem condMeanEstimator_def {N : ℕ} (S : Matrix (Fin N) (Fin N) ℂ) (f_h : (Fin N → ℂ) → ℝ) :
    condMeanEstimator S f_h = fun y ↦ ∫ h, condChannelPDF S f_h h y • h := by rfl
theorem condMeanEstimator_apply {N : ℕ} (S : Matrix (Fin N) (Fin N) ℂ) (f_h : (Fin N → ℂ) → ℝ)
    (y : Fin N → ℂ) : condMeanEstimator S f_h y = ∫ h, condChannelPDF S f_h h y • h := by rfl

/-- Measurability of `condMeanEstimator S f_h` whenever `f_h` is measurable. -/
theorem measurable_condMeanEstimator {N : ℕ} (S : Matrix (Fin N) (Fin N) ℂ)
    {f_h : (Fin N → ℂ) → ℝ} (hf_meas : Measurable f_h) :
    Measurable (condMeanEstimator S f_h) := by
  have hobs := measurable_obsPDF S hf_meas
  have hcond : Measurable (fun yh : (Fin N → ℂ) × (Fin N → ℂ) ↦
      condChannelPDF S f_h yh.2 yh.1 • yh.2) := by simp only [condChannelPDF_apply]; fun_prop
  exact (hcond.stronglyMeasurable.integral_prod_right' (ν := volume)).measurable

/-- Integrability of `h ↦ condChannelPDF S f_h h y • h` when `S` is positive definite and `f_h` is
a.e. strongly measurable and globally bounded. -/
theorem integrable_condChannelPDF_smul_of_bdd {N : ℕ} {S : Matrix (Fin N) (Fin N) ℂ}
    {f_h : (Fin N → ℂ) → ℝ} (hS : S.PosDef) (hf_meas : AEStronglyMeasurable f_h volume)
    (hf_bdd : ∃ M, ∀ h, |f_h h| ≤ M) (y : Fin N → ℂ) :
    Integrable (fun h ↦ condChannelPDF S f_h h y • h) volume := by
  obtain ⟨M, hM⟩ := hf_bdd; let M' : ℝ := max M 0
  have hc_noise : Continuous (fun h : Fin N → ℂ ↦ noisePDF S (y - h)) := by fun_prop
  have hcoef : AEStronglyMeasurable (fun h : Fin N → ℂ ↦ condChannelPDF S f_h h y) volume := by
    simp_rw [condChannelPDF_apply, div_eq_mul_inv]
    exact (hc_noise.aestronglyMeasurable.mul hf_meas).mul_const _
  refine ((integrable_norm_toLp_mul_noisePDF_sub hS y).const_mul (M' / |obsPDF S f_h y|)).mono'
    (hcoef.smul continuous_id.aestronglyMeasurable) (Filter.Eventually.of_forall fun h ↦ ?_)
  rw [norm_smul, condChannelPDF_apply, Real.norm_eq_abs, abs_div, abs_mul,
    abs_of_nonneg (noisePDF_nonneg S (y - h))]
  have h1 : noisePDF S (y - h) * |f_h h| / |obsPDF S f_h y| ≤
      noisePDF S (y - h) * M' / |obsPDF S f_h y| :=
    div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left ((hM h).trans (le_max_left M 0))
      (noisePDF_nonneg S (y - h))) (abs_nonneg _)
  have h3 : 0 ≤ noisePDF S (y - h) * M' / |obsPDF S f_h y| :=
    div_nonneg (mul_nonneg (noisePDF_nonneg S (y - h)) (le_max_right M 0)) (abs_nonneg _)
  exact (mul_le_mul h1 (norm_le_norm_toLp_two h) (norm_nonneg _) h3).trans_eq (by ring)

/-- Integrability of `h ↦ condChannelPDF S f_h h y • h` under finite first Euclidean moment. -/
theorem integrable_condChannelPDF_smul_of_firstMoment {N : ℕ} (S : Matrix (Fin N) (Fin N) ℂ)
    {f_h : (Fin N → ℂ) → ℝ}
    (hf_mom1 : Integrable (fun h ↦ ‖WithLp.toLp 2 h‖ * f_h h) volume) (y : Fin N → ℂ) :
    Integrable (fun h ↦ condChannelPDF S f_h h y • h) volume := by
  by_cases hS : S.PosDef
  · obtain ⟨B, hB_pos, hB⟩ := bddAbove_range_noisePDF hS
    have hunit_meas : Measurable (fun h : Fin N → ℂ ↦ ‖WithLp.toLp 2 h‖⁻¹ • h) :=
      (((continuous_norm.comp continuous_toLp_two).measurable).inv).smul measurable_id
    have hc_noise : Continuous (fun h : Fin N → ℂ ↦ noisePDF S (y - h) / obsPDF S f_h y) := by
      fun_prop
    have hsm : AEStronglyMeasurable
        (fun h : Fin N → ℂ ↦ condChannelPDF S f_h h y • h) volume := by
      have heq : (fun h : Fin N → ℂ ↦ condChannelPDF S f_h h y • h) =
          fun h ↦ (noisePDF S (y - h) / obsPDF S f_h y) •
            ((‖WithLp.toLp 2 h‖ * f_h h) • (‖WithLp.toLp 2 h‖⁻¹ • h)) := funext fun h ↦ by
        by_cases hh : h = 0
        · subst hh; simp
        · have hnz : ‖WithLp.toLp 2 h‖ ≠ 0 :=
            norm_ne_zero_iff.mpr fun h0 ↦ hh (congrArg WithLp.ofLp h0)
          have hscal : condChannelPDF S f_h h y = (noisePDF S (y - h) / obsPDF S f_h y) *
              ((‖WithLp.toLp 2 h‖ * f_h h) * ‖WithLp.toLp 2 h‖⁻¹) := by
            rw [condChannelPDF_apply]; field_simp [hnz]
          rw [hscal, ← smul_smul, ← smul_smul]
      rw [heq]; exact hc_noise.aestronglyMeasurable.smul
        (hf_mom1.aestronglyMeasurable.smul hunit_meas.aestronglyMeasurable)
    refine (hf_mom1.norm.const_mul (B / |obsPDF S f_h y|)).mono' hsm
      (Filter.Eventually.of_forall fun h ↦ ?_)
    rw [norm_smul, condChannelPDF_apply, Real.norm_eq_abs, abs_div, abs_mul,
      abs_of_nonneg (noisePDF_nonneg S (y - h)), Real.norm_eq_abs, abs_mul,
      abs_of_nonneg (norm_nonneg _)]
    have h1 := div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (hB (y - h)) (abs_nonneg (f_h h))) (abs_nonneg (obsPDF S f_h y))
    exact (mul_le_mul h1 (norm_le_norm_toLp_two h) (norm_nonneg _) (by positivity)).trans_eq
      (by ring)
  · rw [show (fun h : Fin N → ℂ ↦ condChannelPDF S f_h h y • h) = 0 from funext fun h ↦ by
      rw [condChannelPDF_apply, noisePDF_apply,
        properComplexGaussianPDFReal_of_not_posDef 0 (y - h) hS, zero_mul, zero_div, zero_smul]
      rfl]
    exact integrable_zero _ _ _

/-- Mean-square Euclidean estimation error `E[‖h - g(y)‖₂²]` of a channel estimator `g`. -/
noncomputable def channelMSE {N : ℕ} (S : Matrix (Fin N) (Fin N) ℂ) (f_h : (Fin N → ℂ) → ℝ)
    (g : (Fin N → ℂ) → (Fin N → ℂ)) : ℝ :=
  ∫ p, ‖WithLp.toLp 2 (p.1 - g p.2)‖ ^ 2 ∂channelObsJointMeasure S f_h
theorem channelMSE_def {N : ℕ} (S : Matrix (Fin N) (Fin N) ℂ) (f_h : (Fin N → ℂ) → ℝ) :
    channelMSE S f_h =
      fun g ↦ ∫ p, ‖WithLp.toLp 2 (p.1 - g p.2)‖ ^ 2 ∂channelObsJointMeasure S f_h := by rfl
theorem channelMSE_apply {N : ℕ} (S : Matrix (Fin N) (Fin N) ℂ) (f_h : (Fin N → ℂ) → ℝ)
    (g : (Fin N → ℂ) → (Fin N → ℂ)) : channelMSE S f_h g =
      ∫ p, ‖WithLp.toLp 2 (p.1 - g p.2)‖ ^ 2 ∂channelObsJointMeasure S f_h := by rfl

/-- Nonnegativity of `channelMSE`. -/
theorem channelMSE_nonneg {N : ℕ} (S : Matrix (Fin N) (Fin N) ℂ) (f_h : (Fin N → ℂ) → ℝ)
    (g : (Fin N → ℂ) → (Fin N → ℂ)) : 0 ≤ channelMSE S f_h g :=
  integral_nonneg fun _ ↦ sq_nonneg _

private lemma integrable_fst_norm_sq_channelObsJointMeasure {N : ℕ} (S : Matrix (Fin N) (Fin N) ℂ)
    {f_h : (Fin N → ℂ) → ℝ} (hf_meas : Measurable f_h) (hf_nn : ∀ h, 0 ≤ f_h h)
    (hf_mom2 : Integrable (fun h ↦ ‖WithLp.toLp 2 h‖ ^ 2 * f_h h) volume) :
    Integrable (fun p ↦ ‖WithLp.toLp 2 p.1‖ ^ 2) (channelObsJointMeasure S f_h) := by
  have hfst : (channelObsJointMeasure S f_h).map Prod.fst = channelMeasure f_h := by
    rw [channelObsJointMeasure_def, Measure.map_map measurable_fst (by fun_prop)]
    exact Measure.fst_prod
  have h1 : Integrable (fun h : Fin N → ℂ ↦ ‖WithLp.toLp 2 h‖ ^ 2) (channelMeasure f_h) := by
    rw [channelMeasure_def, integrable_withDensity_ofReal_iff hf_meas.aemeasurable
      (Filter.Eventually.of_forall hf_nn)]
    simpa only [smul_eq_mul, mul_comm] using hf_mom2
  rw [← hfst] at h1
  exact (integrable_map_measure
    ((continuous_norm.comp continuous_toLp_two).pow 2).aestronglyMeasurable
    measurable_fst.aemeasurable).mp h1

private lemma norm_condMeanEstimator_sq_mul_obsPDF_le {N : ℕ} {S : Matrix (Fin N) (Fin N) ℂ}
    {f_h : (Fin N → ℂ) → ℝ} (hS : S.PosDef) (hf_cont : Continuous f_h) (hf_nn : ∀ h, 0 ≤ f_h h)
    (hf_int : ∫ h, f_h h = 1)
    (hf_mom2 : Integrable (fun h ↦ ‖WithLp.toLp 2 h‖ ^ 2 * f_h h) volume) (y : Fin N → ℂ) :
    ‖WithLp.toLp 2 (condMeanEstimator S f_h y)‖ ^ 2 * obsPDF S f_h y ≤
      ∫ h, noisePDF S (y - h) * f_h h * ‖WithLp.toLp 2 h‖ ^ 2 := by
  have hf := integrable_of_integral_eq_one hf_int
  have hsmul_int := integrable_condChannelPDF_smul_of_firstMoment S
    (integrable_firstMoment_of_secondMoment hf hf_mom2) y
  let e : (Fin N → ℂ) →L[ℝ] EuclideanSpace ℂ (Fin N) :=
    (EuclideanSpace.equiv (Fin N) ℂ).symm.toContinuousLinearMap.restrictScalars ℝ
  have he : WithLp.toLp 2 (condMeanEstimator S f_h y) =
      ∫ h, condChannelPDF S f_h h y • WithLp.toLp 2 h := (e.integral_comp_comm hsmul_int).symm
  have hw0_int := integrable_condChannelPDF S hf y
  have hw1_int : Integrable (fun h ↦ condChannelPDF S f_h h y * ‖WithLp.toLp 2 h‖) volume :=
    (e.integrable_comp hsmul_int).norm.congr (Filter.Eventually.of_forall fun h ↦ by
      dsimp only
      rw [map_smul, norm_smul, Real.norm_of_nonneg (condChannelPDF_nonneg S hf_nn h y)]; rfl)
  have hw2_int :
      Integrable (fun h ↦ condChannelPDF S f_h h y * ‖WithLp.toLp 2 h‖ ^ 2) volume := by
    obtain ⟨B, _, hB⟩ := bddAbove_range_noisePDF hS
    have hc : Continuous (fun h : Fin N → ℂ ↦ noisePDF S (y - h)) := by fun_prop
    have hnum := hf_mom2.bdd_mul hc.aestronglyMeasurable (Filter.Eventually.of_forall fun h ↦ by
      rw [Real.norm_of_nonneg (noisePDF_nonneg S (y - h))]; exact hB (y - h))
    exact (hnum.div_const (obsPDF S f_h y)).congr (Filter.Eventually.of_forall fun h ↦ by
      dsimp only; rw [condChannelPDF_apply]; ring)
  let c : ℝ := ∫ h, condChannelPDF S f_h h y * ‖WithLp.toLp 2 h‖
  have hnorm_le : ‖WithLp.toLp 2 (condMeanEstimator S f_h y)‖ ≤ c := by
    rw [he]; refine (norm_integral_le_integral_norm _).trans_eq
      (integral_congr_ae (Filter.Eventually.of_forall fun h ↦ ?_))
    dsimp only; rw [norm_smul, Real.norm_of_nonneg (condChannelPDF_nonneg S hf_nn h y)]
  have hjensen : c ^ 2 ≤ ∫ h, condChannelPDF S f_h h y * ‖WithLp.toLp 2 h‖ ^ 2 := by
    have hsq_nn : 0 ≤ ∫ h, condChannelPDF S f_h h y * (‖WithLp.toLp 2 h‖ - c) ^ 2 :=
      integral_nonneg fun h ↦ mul_nonneg (condChannelPDF_nonneg S hf_nn h y) (sq_nonneg _)
    have h_add :=
      integral_add (hw2_int.sub (hw1_int.const_mul (2 * c))) (hw0_int.const_mul (c ^ 2))
    have h_sub := integral_sub hw2_int (hw1_int.const_mul (2 * c))
    dsimp only [Pi.add_apply, Pi.sub_apply] at h_add h_sub
    have hexp : ∫ h, condChannelPDF S f_h h y * (‖WithLp.toLp 2 h‖ - c) ^ 2 =
        ∫ h, ((condChannelPDF S f_h h y * ‖WithLp.toLp 2 h‖ ^ 2 -
          (2 * c) * (condChannelPDF S f_h h y * ‖WithLp.toLp 2 h‖)) +
          c ^ 2 * condChannelPDF S f_h h y) :=
      integral_congr_ae (Filter.Eventually.of_forall fun h ↦ by dsimp only; ring)
    rw [hexp, h_add, h_sub, integral_const_mul, integral_const_mul,
      integral_condChannelPDF_eq_one hS hf_cont hf_nn hf_int y] at hsq_nn
    change 0 ≤ (∫ h, condChannelPDF S f_h h y * ‖WithLp.toLp 2 h‖ ^ 2) - 2 * c * c + c ^ 2 * 1
      at hsq_nn
    linarith
  have hy_pos := obsPDF_pos hS hf_cont hf_nn hf_int y
  refine (mul_le_mul_of_nonneg_right
    ((pow_le_pow_left₀ (norm_nonneg _) hnorm_le 2).trans hjensen) hy_pos.le).trans_eq ?_
  rw [← integral_mul_const]
  exact integral_congr_ae (Filter.Eventually.of_forall fun h ↦ by
    dsimp only; rw [condChannelPDF_apply]; field_simp [hy_pos.ne'])

private lemma integrable_condMeanEstimator_norm_sq_channelObsJointMeasure {N : ℕ}
    {S : Matrix (Fin N) (Fin N) ℂ} {f_h : (Fin N → ℂ) → ℝ} (hS : S.PosDef)
    (hf_cont : Continuous f_h) (hf_nn : ∀ h, 0 ≤ f_h h) (hf_int : ∫ h, f_h h = 1)
    (hf_mom2 : Integrable (fun h ↦ ‖WithLp.toLp 2 h‖ ^ 2 * f_h h) volume) :
    Integrable (fun p ↦ ‖WithLp.toLp 2 (condMeanEstimator S f_h p.2)‖ ^ 2)
      (channelObsJointMeasure S f_h) := by
  have hp1 := integrable_fst_norm_sq_channelObsJointMeasure S hf_cont.measurable hf_nn hf_mom2
  have hdens_meas : Measurable
      (fun p : (Fin N → ℂ) × (Fin N → ℂ) ↦ noisePDF S (p.2 - p.1) * f_h p.1) := by fun_prop
  rw [channelObsJointMeasure_eq_withDensity hS hf_cont.measurable hf_nn, Measure.volume_eq_prod,
    integrable_withDensity_ofReal_iff hdens_meas.aemeasurable
      (Filter.Eventually.of_forall fun p ↦ mul_nonneg (noisePDF_nonneg S _) (hf_nn p.1))] at hp1
  have hmeas_est : Measurable (fun y : Fin N → ℂ ↦
      ‖WithLp.toLp 2 (condMeanEstimator S f_h y)‖ ^ 2) :=
    ((continuous_norm.comp continuous_toLp_two).pow 2).measurable.comp
      (measurable_condMeanEstimator S hf_cont.measurable)
  have hy_int : Integrable (fun y : Fin N → ℂ ↦
      obsPDF S f_h y * ‖WithLp.toLp 2 (condMeanEstimator S f_h y)‖ ^ 2) volume :=
    hp1.integral_prod_right.mono'
      ((measurable_obsPDF S hf_cont.measurable).mul hmeas_est).aestronglyMeasurable
      (Filter.Eventually.of_forall fun y ↦ by
        rw [Real.norm_of_nonneg (mul_nonneg (obsPDF_nonneg S hf_nn y) (sq_nonneg _)), mul_comm]
        exact norm_condMeanEstimator_sq_mul_obsPDF_le hS hf_cont hf_nn hf_int hf_mom2 y)
  have hsnd : Integrable (fun y : Fin N → ℂ ↦ ‖WithLp.toLp 2 (condMeanEstimator S f_h y)‖ ^ 2)
      ((channelObsJointMeasure S f_h).map Prod.snd) := by
    rw [map_snd_channelObsJointMeasure hS hf_cont.measurable hf_nn hf_int,
      integrable_withDensity_ofReal_iff (measurable_obsPDF S hf_cont.measurable).aemeasurable
        (Filter.Eventually.of_forall (obsPDF_nonneg S hf_nn))]
    exact hy_int
  exact (integrable_map_measure hmeas_est.aestronglyMeasurable
    measurable_snd.aemeasurable).mp hsnd

private lemma integral_condChannelPDF_inner_sub_eq_zero {N : ℕ} {S : Matrix (Fin N) (Fin N) ℂ}
    {f_h : (Fin N → ℂ) → ℝ} (hS : S.PosDef) (hf_cont : Continuous f_h) (hf_nn : ∀ h, 0 ≤ f_h h)
    (hf_int : ∫ h, f_h h = 1)
    (hf_mom2 : Integrable (fun h ↦ ‖WithLp.toLp 2 h‖ ^ 2 * f_h h) volume) (y w : Fin N → ℂ) :
    ∫ h, noisePDF S (y - h) * f_h h *
      (inner ℂ (WithLp.toLp 2 (h - condMeanEstimator S f_h y)) (WithLp.toLp 2 w)).re = 0 := by
  have hf := integrable_of_integral_eq_one hf_int
  let m := condMeanEstimator S f_h y
  have hsmul_int := integrable_condChannelPDF_smul_of_firstMoment S
    (integrable_firstMoment_of_secondMoment hf hf_mom2) y
  have hw0_int := integrable_condChannelPDF S hf y
  have heq_sub : (fun h ↦ condChannelPDF S f_h h y • (h - m)) =
      fun h ↦ condChannelPDF S f_h h y • h - condChannelPDF S f_h h y • m := by
    ext h i; simp [smul_sub]
  have hdiff_int : Integrable (fun h ↦ condChannelPDF S f_h h y • (h - m)) volume :=
    heq_sub ▸ hsmul_int.sub (hw0_int.smul_const m)
  have hdiff_zero : ∫ h, condChannelPDF S f_h h y • (h - m) = 0 := by
    rw [heq_sub, integral_sub hsmul_int (hw0_int.smul_const m), integral_smul_const,
      integral_condChannelPDF_eq_one hS hf_cont hf_nn hf_int y, one_smul]
    exact sub_self m
  let e : (Fin N → ℂ) →L[ℝ] EuclideanSpace ℂ (Fin N) :=
    (EuclideanSpace.equiv (Fin N) ℂ).symm.toContinuousLinearMap.restrictScalars ℝ
  let L : (Fin N → ℂ) →L[ℝ] ℝ :=
    Complex.reCLM.comp (((innerSL ℂ (WithLp.toLp 2 w)).restrictScalars ℝ).comp e)
  have hL_zero : ∫ h, L (condChannelPDF S f_h h y • (h - m)) = 0 := by
    rw [L.integral_comp_comm hdiff_int, hdiff_zero, map_zero]
  have hy_pos := obsPDF_pos hS hf_cont hf_nn hf_int y
  have hcongr : (fun h ↦ noisePDF S (y - h) * f_h h *
      (inner ℂ (WithLp.toLp 2 (h - m)) (WithLp.toLp 2 w)).re) =
      fun h ↦ obsPDF S f_h y * L (condChannelPDF S f_h h y • (h - m)) := funext fun h ↦ by
    have hL_apply : L (condChannelPDF S f_h h y • (h - m)) =
        condChannelPDF S f_h h y * (inner ℂ (WithLp.toLp 2 w) (WithLp.toLp 2 (h - m))).re := by
      rw [map_smul, smul_eq_mul]; rfl
    have hsymm : (inner ℂ (WithLp.toLp 2 (h - m)) (WithLp.toLp 2 w)).re =
        (inner ℂ (WithLp.toLp 2 w) (WithLp.toLp 2 (h - m))).re := by
      rw [← inner_conj_symm]; exact Complex.conj_re _
    rw [hL_apply, ← hsymm, condChannelPDF_apply]; field_simp [hy_pos.ne']
  rw [hcongr, integral_const_mul, hL_zero, mul_zero]

/-- Exact MSE Pythagorean decomposition: for any measurable channel estimator `g` with finite
second moment, its MSE equals the MSE of `condMeanEstimator S f_h` plus
`∫ ‖ĥ(y) - g(y)‖₂² f_y(y) dy`. -/
theorem channelMSE_eq_add {N : ℕ} {S : Matrix (Fin N) (Fin N) ℂ} {f_h : (Fin N → ℂ) → ℝ}
    (hS : S.PosDef) (hf_cont : Continuous f_h) (hf_nn : ∀ h, 0 ≤ f_h h) (hf_int : ∫ h, f_h h = 1)
    (hf_mom2 : Integrable (fun h ↦ ‖WithLp.toLp 2 h‖ ^ 2 * f_h h) volume)
    {g : (Fin N → ℂ) → (Fin N → ℂ)} (hg_meas : Measurable g)
    (hg_mom2 : Integrable (fun p ↦ ‖WithLp.toLp 2 (g p.2)‖ ^ 2) (channelObsJointMeasure S f_h)) :
    channelMSE S f_h g = channelMSE S f_h (condMeanEstimator S f_h) +
        ∫ y, ‖WithLp.toLp 2 (condMeanEstimator S f_h y - g y)‖ ^ 2 * obsPDF S f_h y := by
  let μ := channelObsJointMeasure S f_h
  let m := condMeanEstimator S f_h
  have hm_meas := measurable_condMeanEstimator S hf_cont.measurable
  have hp1_mom2 :=
    integrable_fst_norm_sq_channelObsJointMeasure S hf_cont.measurable hf_nn hf_mom2
  have hm_mom2 :=
    integrable_condMeanEstimator_norm_sq_channelObsJointMeasure hS hf_cont hf_nn hf_int hf_mom2
  have hsub_int : ∀ {a b : (Fin N → ℂ) × (Fin N → ℂ) → (Fin N → ℂ)}, Measurable a → Measurable b →
      Integrable (fun p ↦ ‖WithLp.toLp 2 (a p)‖ ^ 2) μ →
      Integrable (fun p ↦ ‖WithLp.toLp 2 (b p)‖ ^ 2) μ →
      Integrable (fun p ↦ ‖WithLp.toLp 2 (a p - b p)‖ ^ 2) μ := by
    intro a b ha hb ha2 hb2
    have hm_ab := ((continuous_norm.comp continuous_toLp_two).pow 2).measurable.comp (ha.sub hb)
    refine ((ha2.const_mul 2).add (hb2.const_mul 2)).mono' hm_ab.aestronglyMeasurable
      (Filter.Eventually.of_forall fun p ↦ ?_)
    dsimp only [Pi.add_apply]; rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact norm_sub_toLp_sq_le (a p) (b p)
  have hu_int : Integrable (fun p ↦ ‖WithLp.toLp 2 (p.1 - m p.2)‖ ^ 2) μ :=
    hsub_int measurable_fst (hm_meas.comp measurable_snd) hp1_mom2 hm_mom2
  have hv_int : Integrable (fun p ↦ ‖WithLp.toLp 2 (m p.2 - g p.2)‖ ^ 2) μ :=
    hsub_int (hm_meas.comp measurable_snd) (hg_meas.comp measurable_snd) hm_mom2 hg_mom2
  have htoLp_meas := continuous_toLp_two (N := N).measurable
  have hcross_meas : Measurable (fun p : (Fin N → ℂ) × (Fin N → ℂ) ↦
      (inner ℂ (WithLp.toLp 2 (p.1 - m p.2)) (WithLp.toLp 2 (m p.2 - g p.2))).re) :=
    Complex.continuous_re.measurable.comp (continuous_inner.measurable.comp
      ((htoLp_meas.comp (measurable_fst.sub (hm_meas.comp measurable_snd))).prodMk
        (htoLp_meas.comp ((hm_meas.comp measurable_snd).sub (hg_meas.comp measurable_snd)))))
  have hcross_int : Integrable (fun p : (Fin N → ℂ) × (Fin N → ℂ) ↦
      (inner ℂ (WithLp.toLp 2 (p.1 - m p.2)) (WithLp.toLp 2 (m p.2 - g p.2))).re) μ := by
    refine (hu_int.add hv_int).mono' hcross_meas.aestronglyMeasurable
      (Filter.Eventually.of_forall fun p ↦ ?_)
    dsimp only [Pi.add_apply]; rw [Real.norm_eq_abs]
    have hcs := (Complex.abs_re_le_norm _).trans
      (norm_inner_le_norm (WithLp.toLp 2 (p.1 - m p.2)) (WithLp.toLp 2 (m p.2 - g p.2)))
    nlinarith [sq_nonneg (‖WithLp.toLp 2 (p.1 - m p.2)‖ - ‖WithLp.toLp 2 (m p.2 - g p.2)‖)]
  have hpyth : (fun p : (Fin N → ℂ) × (Fin N → ℂ) ↦ ‖WithLp.toLp 2 (p.1 - g p.2)‖ ^ 2) =
      fun p ↦ (‖WithLp.toLp 2 (p.1 - m p.2)‖ ^ 2 +
        2 * (inner ℂ (WithLp.toLp 2 (p.1 - m p.2)) (WithLp.toLp 2 (m p.2 - g p.2))).re) +
        ‖WithLp.toLp 2 (m p.2 - g p.2)‖ ^ 2 := funext fun p ↦ by
    have huv : WithLp.toLp 2 (p.1 - g p.2) =
        WithLp.toLp 2 (p.1 - m p.2) + WithLp.toLp 2 (m p.2 - g p.2) := by ext i; simp
    rw [huv, @norm_add_sq ℂ]; simp
  rw [channelMSE_apply, channelMSE_apply]
  change ∫ p, ‖WithLp.toLp 2 (p.1 - g p.2)‖ ^ 2 ∂μ = (∫ p, ‖WithLp.toLp 2 (p.1 - m p.2)‖ ^ 2 ∂μ) +
    ∫ y, ‖WithLp.toLp 2 (m y - g y)‖ ^ 2 * obsPDF S f_h y
  have h_add1 := integral_add (hu_int.add (hcross_int.const_mul 2)) hv_int
  have h_add2 := integral_add hu_int (hcross_int.const_mul 2)
  dsimp only [Pi.add_apply] at h_add1 h_add2
  rw [hpyth, h_add1, h_add2, integral_const_mul]
  have hdens_meas : Measurable
      (fun p : (Fin N → ℂ) × (Fin N → ℂ) ↦ noisePDF S (p.2 - p.1) * f_h p.1) := by fun_prop
  have hcross_zero :
      ∫ p, (inner ℂ (WithLp.toLp 2 (p.1 - m p.2)) (WithLp.toLp 2 (m p.2 - g p.2))).re ∂μ = 0 := by
    have hprod_int : Integrable
        (fun p : (Fin N → ℂ) × (Fin N → ℂ) ↦ (noisePDF S (p.2 - p.1) * f_h p.1) *
          (inner ℂ (WithLp.toLp 2 (p.1 - m p.2)) (WithLp.toLp 2 (m p.2 - g p.2))).re)
        (volume.prod volume) := by
      rw [← Measure.volume_eq_prod]
      exact (integrable_withDensity_ofReal_iff hdens_meas.aemeasurable
        (Filter.Eventually.of_forall fun p ↦ mul_nonneg (noisePDF_nonneg S _) (hf_nn p.1))).mp
        (channelObsJointMeasure_eq_withDensity hS hf_cont.measurable hf_nn ▸ hcross_int)
    rw [show μ = _ from channelObsJointMeasure_eq_withDensity hS hf_cont.measurable hf_nn,
      integral_withDensity_ofReal hdens_meas.aemeasurable
        (Filter.Eventually.of_forall fun p ↦ mul_nonneg (noisePDF_nonneg S _) (hf_nn p.1)),
      Measure.volume_eq_prod]
    simp only [smul_eq_mul]; rw [integral_prod_symm _ hprod_int]
    have hy0 : ∀ y : Fin N → ℂ, ∫ h, noisePDF S (y - h) * f_h h *
        (inner ℂ (WithLp.toLp 2 (h - m y)) (WithLp.toLp 2 (m y - g y))).re = 0 := fun y ↦
      integral_condChannelPDF_inner_sub_eq_zero hS hf_cont hf_nn hf_int hf_mom2 y (m y - g y)
    simp_rw [hy0]; exact integral_zero _ _
  have hv_eq : ∫ p, ‖WithLp.toLp 2 (m p.2 - g p.2)‖ ^ 2 ∂μ =
      ∫ y, ‖WithLp.toLp 2 (m y - g y)‖ ^ 2 * obsPDF S f_h y := by
    have hvy_meas : Measurable (fun y : Fin N → ℂ ↦ ‖WithLp.toLp 2 (m y - g y)‖ ^ 2) :=
      ((continuous_norm.comp continuous_toLp_two).pow 2).measurable.comp (hm_meas.sub hg_meas)
    rw [← integral_map measurable_snd.aemeasurable hvy_meas.aestronglyMeasurable,
      show μ.map Prod.snd = _ from
        map_snd_channelObsJointMeasure hS hf_cont.measurable hf_nn hf_int,
      integral_withDensity_ofReal (measurable_obsPDF S hf_cont.measurable).aemeasurable
        (Filter.Eventually.of_forall (obsPDF_nonneg S hf_nn))]
    exact integral_congr_ae (Filter.Eventually.of_forall fun y ↦ by simp [mul_comm])
  rw [hcross_zero, hv_eq]; ring

/-- MSE optimality of the conditional mean channel estimator `ĥ`: for any measurable channel
estimator `g` with finite second moment, `channelMSE S f_h ĥ ≤ channelMSE S f_h g`. -/
theorem channelMSE_condMeanEstimator_le {N : ℕ} {S : Matrix (Fin N) (Fin N) ℂ}
    {f_h : (Fin N → ℂ) → ℝ} (hS : S.PosDef) (hf_cont : Continuous f_h)
    (hf_nn : ∀ h, 0 ≤ f_h h) (hf_int : ∫ h, f_h h = 1)
    (hf_mom2 : Integrable (fun h ↦ ‖WithLp.toLp 2 h‖ ^ 2 * f_h h) volume)
    {g : (Fin N → ℂ) → (Fin N → ℂ)} (hg_meas : Measurable g)
    (hg_mom2 : Integrable (fun p ↦ ‖WithLp.toLp 2 (g p.2)‖ ^ 2) (channelObsJointMeasure S f_h)) :
    channelMSE S f_h (condMeanEstimator S f_h) ≤ channelMSE S f_h g := by
  rw [channelMSE_eq_add hS hf_cont hf_nn hf_int hf_mom2 hg_meas hg_mom2]
  have hrem_nn : 0 ≤
      ∫ y, ‖WithLp.toLp 2 (condMeanEstimator S f_h y - g y)‖ ^ 2 * obsPDF S f_h y :=
    integral_nonneg fun y ↦ mul_nonneg (sq_nonneg _) (obsPDF_nonneg S hf_nn y)
  linarith

end Papers.arxiv_2111_11064
end

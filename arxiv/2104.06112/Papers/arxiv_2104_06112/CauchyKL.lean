module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuichi Akaoka, Kazuki Okamura, Yoshiki
   Otobe, "Bahadur efficiency of the maximum likelihood estimator and one-step estimator for
   quasi-arithmetic means of the Cauchy distribution", arXiv:2104.06112 (v2),
   https://arxiv.org/abs/2104.06112, DOI: https://doi.org/10.1007/s10463-021-00818-y. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Complex.UpperHalfPlane.MoebiusAction
public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.Independence.Basic
public import Papers.arxiv_2104_06112.Defs
import Mathlib.Analysis.Calculus.DiffContOnCl
import Mathlib.Analysis.Complex.MeanValue
import Mathlib.Analysis.SpecialFunctions.Integrals.PosLog
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Probability.Moments.SubGaussian
import TauCeti.InformationTheory.KullbackLeibler.ChangeOfReference
import TauCeti.InformationTheory.KullbackLeibler.Variational
import TauCeti.MeasureTheory.Measure.WithDensity
import TauCeti.Probability.Density
import TauCeti.Probability.Distributions.Cauchy.Basic

/-!
# Cauchy Kullback-Leibler Divergence, Möbius Equivariance, and Cayley Tail Bounds

This module establishes the analytical, Möbius-equivariant, and information-theoretic properties
of upper-half-plane Cauchy distributions `cauchyUHP θ` in `arXiv:2104.06112v2` under standard
Lean axioms:

* Pullback of `cauchyUHP θ` to uniform measure on the unit circle via `cayleyKernel`, yielding
  `E^θ[h(X, t)] = h(θ, t)`, `E^θ[h(X, t)] = 0 ↔ t = θ`, vanishing self-moments
  `E^θ[h(X, θ)^k] = 0` for `k ≥ 1`, and sub-Gaussian Cramér-Chernoff concentration bounds for
  bounded complex random variables and Cayley kernel empirical averages.
* Closed-form Chyzak-Nielsen Kullback-Leibler divergence formula for `cauchyUHP`, invariance of
  the maximal hyperbolic invariant and `klDiv` under `SL(2, ℝ)`, Möbius pushforward of
  `cauchyUHP`, and `SL(2, ℝ)` invariance plus strict Donsker-Varadhan upper bound for
  `arconesRate`.

## Main declarations

* `Papers.«arxiv-2104.06112».integral_cayleyKernel_cauchyUHP`
* `Papers.«arxiv-2104.06112».cayleyKernel_expectation_eq_zero_iff`
* `Papers.«arxiv-2104.06112».integral_cayleyKernel_pow_self_eq_zero`
* `Papers.«arxiv-2104.06112».measureReal_norm_mean_gt_le_of_iIndepFun`
* `Papers.«arxiv-2104.06112».measureReal_norm_sum_cayleyKernel_gt_le`
* `Papers.«arxiv-2104.06112».measureReal_norm_sum_cayleyKernel_sq_gt_le`
* `Papers.«arxiv-2104.06112».klDiv_cauchyUHP`
* `Papers.«arxiv-2104.06112».cauchyMaximalInvariant_smul`
* `Papers.«arxiv-2104.06112».klDiv_cauchyUHP_smul`
* `Papers.«arxiv-2104.06112».map_moebius_cauchyUHP`
* `Papers.«arxiv-2104.06112».arconesRate_smul`
* `Papers.«arxiv-2104.06112».arconesRate_le_klDiv`
* `Papers.«arxiv-2104.06112».arconesRate_lt_klDiv_of_ne`

## Source correspondence

* Section 3 (`2-LDP-GM-revision.tex`, lines 213–309): Proposition 3.1 (`\label{CN}`, Eq. (3.1)
  `\label{KL}`), `SL(2, ℝ)` invariance (lines 226–231), and Arcones MGF rate `I_θ(γ)` properties
  (lines 283–309).
* Section 6.2 (`2-LDP-GM-revision.tex`, lines 489–494, 776–788): Cayley kernel expectation
  `H(t) = h(θ, t)` and Cramér-Chernoff tail bounds Eqs. (6.7)–(6.8) (`\label{tail-Cayley-1}`,
  `\label{tail-Cayley-2}`).
-/

public section

namespace Papers.arxiv_2104_06112

open MeasureTheory ProbabilityTheory Complex UpperHalfPlane Filter Topology Set
open scoped ENNReal NNReal Real

/-! ### Section 1: Unit-circle pullback, Cayley kernel expectations, and sub-Gaussian tails -/

private noncomputable def cauchyTanMap (θ : ℍ) (s : ℝ) : ℝ :=
  θ.re + θ.im * Real.tan (s / 2)

private theorem cos_half_pos_of_mem_Ioo {s : ℝ} (hs : s ∈ Ioo (-Real.pi) Real.pi) :
    0 < Real.cos (s / 2) := by
  apply Real.cos_pos_of_mem_Ioo
  constructor <;> linarith [hs.1, hs.2]

private theorem hasDerivAt_cauchyTanMap (θ : ℍ) {s : ℝ} (hs : s ∈ Ioo (-Real.pi) Real.pi) :
    HasDerivAt (cauchyTanMap θ) (θ.im / (2 * Real.cos (s / 2) ^ 2)) s := by
  have hcos : Real.cos (s / 2) ≠ 0 := (cos_half_pos_of_mem_Ioo hs).ne'
  have h1 : HasDerivAt (fun t : ℝ ↦ t / 2) (1 / 2 : ℝ) s := by
    simpa using (hasDerivAt_id s).div_const (2 : ℝ)
  have h2 : HasDerivAt (Real.tan ∘ fun t : ℝ ↦ t / 2)
      ((1 / Real.cos (s / 2) ^ 2) * (1 / 2)) s :=
    HasDerivAt.comp s (Real.hasDerivAt_tan hcos) h1
  have h3 := (h2.const_mul θ.im).const_add θ.re
  convert h3 using 1
  · ext t
    simp [cauchyTanMap, div_eq_mul_inv]
  · ring

private theorem injOn_cauchyTanMap (θ : ℍ) :
    InjOn (cauchyTanMap θ) (Ioo (-Real.pi) Real.pi) := by
  intro s₁ hs₁ s₂ hs₂ heq
  have htan : Real.tan (s₁ / 2) = Real.tan (s₂ / 2) := by
    dsimp [cauchyTanMap] at heq
    have him : θ.im ≠ 0 := θ.im_pos.ne'
    exact mul_left_cancel₀ him (by linarith)
  have hmem₁ : s₁ / 2 ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2) := by
    constructor <;> linarith [hs₁.1, hs₁.2]
  have hmem₂ : s₂ / 2 ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2) := by
    constructor <;> linarith [hs₂.1, hs₂.2]
  have hhalf : s₁ / 2 = s₂ / 2 := Real.strictMonoOn_tan.injOn hmem₁ hmem₂ htan
  linarith

private theorem image_cauchyTanMap (θ : ℍ) :
    cauchyTanMap θ '' Ioo (-Real.pi) Real.pi = univ := by
  ext y
  simp only [mem_image, mem_Ioo, mem_univ, iff_true]
  refine ⟨2 * Real.arctan ((y - θ.re) / θ.im), ?_, ?_⟩
  · have h1 := Real.neg_pi_div_two_lt_arctan ((y - θ.re) / θ.im)
    have h2 := Real.arctan_lt_pi_div_two ((y - θ.re) / θ.im)
    constructor <;> linarith
  · dsimp [cauchyTanMap]
    have him : θ.im ≠ 0 := θ.im_pos.ne'
    have hdiv : 2 * Real.arctan ((y - θ.re) / θ.im) / 2 = Real.arctan ((y - θ.re) / θ.im) := by
      ring
    rw [hdiv, Real.tan_arctan]
    field_simp [him]
    ring

private theorem abs_deriv_mul_cauchyUHPPDFReal (θ : ℍ) {s : ℝ}
    (hs : s ∈ Ioo (-Real.pi) Real.pi) :
    |θ.im / (2 * Real.cos (s / 2) ^ 2)| * cauchyUHPPDFReal θ (cauchyTanMap θ s) =
      (2 * Real.pi)⁻¹ := by
  have hcos : Real.cos (s / 2) ≠ 0 := (cos_half_pos_of_mem_Ioo hs).ne'
  have him_pos : 0 < θ.im := θ.im_pos
  have hpos : 0 < θ.im / (2 * Real.cos (s / 2) ^ 2) :=
    div_pos him_pos (mul_pos two_pos (sq_pos_of_ne_zero hcos))
  rw [abs_of_pos hpos, cauchyUHPPDFReal_apply]
  dsimp [cauchyTanMap]
  have htan : (θ.re + θ.im * Real.tan (s / 2) - θ.re) ^ 2 + θ.im ^ 2 =
      θ.im ^ 2 / Real.cos (s / 2) ^ 2 := by
    rw [Real.tan_eq_sin_div_cos]
    have hsq := Real.sin_sq_add_cos_sq (s / 2)
    field_simp [hcos]
    linear_combination θ.im ^ 2 * hsq
  rw [htan]
  have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'
  have him : θ.im ≠ 0 := him_pos.ne'
  field_simp [hcos, hpi, him]

private theorem map_cauchyTanMap_eq_cauchyUHP (θ : ℍ) :
    Measure.map (cauchyTanMap θ)
      ((volume.restrict (Ioo (-Real.pi) Real.pi)).withDensity
        (fun _ ↦ ENNReal.ofReal (2 * Real.pi)⁻¹)) = cauchyUHP θ := by
  have hcongr :
      (volume.restrict (Ioo (-Real.pi) Real.pi)).withDensity
        (fun _ ↦ ENNReal.ofReal (2 * Real.pi)⁻¹) =
      (volume.restrict (Ioo (-Real.pi) Real.pi)).withDensity
        (fun s ↦ ENNReal.ofReal |θ.im / (2 * Real.cos (s / 2) ^ 2)| *
          cauchyUHPPDF θ (cauchyTanMap θ s)) := by
    refine withDensity_congr_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
    rw [cauchyUHPPDF_apply, ← ENNReal.ofReal_mul (abs_nonneg _),
      abs_deriv_mul_cauchyUHPPDFReal θ hs]
  rw [hcongr]
  have hmap := TauCeti.MeasureTheory.map_withDensity_abs_deriv_mul
    (f := cauchyUHPPDF θ) measurableSet_Ioo
    (fun s hs ↦ (hasDerivAt_cauchyTanMap θ hs).hasDerivWithinAt)
    (injOn_cauchyTanMap θ)
  rw [hmap, image_cauchyTanMap θ, Measure.restrict_univ, ← cauchyUHP_eq_withDensity]

private theorem cayleyKernel_cauchyTanMap (θ : ℍ) {s : ℝ} (hs : s ∈ Ioo (-Real.pi) Real.pi) :
    cayleyKernel (cauchyTanMap θ s : ℂ) θ = circleMap 0 1 (s + Real.pi) := by
  have hcos_real : Real.cos (s / 2) ≠ 0 := (cos_half_pos_of_mem_Ioo hs).ne'
  let u : ℂ := (Real.sin (s / 2) : ℂ)
  let v : ℂ := (Real.cos (s / 2) : ℂ)
  have hv : v ≠ 0 := Complex.ofReal_ne_zero.mpr hcos_real
  have him : (θ.im : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr θ.im_pos.ne'
  have hsq : u ^ 2 + v ^ 2 = 1 := by
    dsimp [u, v]
    exact_mod_cast Real.sin_sq_add_cos_sq (s / 2)
  have hsc : s = 2 * (s / 2) := by ring
  have hcircle : circleMap 0 1 (s + Real.pi) = -(v ^ 2 - u ^ 2 + 2 * u * v * Complex.I) := by
    have h1 : circleMap 0 1 (s + Real.pi) =
        -((Real.cos s : ℂ) + (Real.sin s : ℂ) * Complex.I) := by
      simp [circleMap, add_mul, Complex.exp_add, Complex.exp_mul_I]
    rw [h1, hsc, Real.cos_two_mul', Real.sin_two_mul]
    dsimp [u, v]
    push_cast
    ring
  have ht : (Real.tan (s / 2) : ℂ) = u / v := by
    dsimp [u, v]; rw [Real.tan_eq_sin_div_cos]; push_cast; rfl
  have hnum_eq : (cauchyTanMap θ s : ℂ) - (θ : ℂ) = (θ.im : ℂ) * (u / v - Complex.I) := by
    rw [← ht]
    apply Complex.ext <;> simp [cauchyTanMap]; ring
  have hden_eq :
      (cauchyTanMap θ s : ℂ) - starRingEnd ℂ (θ : ℂ) = (θ.im : ℂ) * (u / v + Complex.I) := by
    rw [← ht]
    apply Complex.ext <;> simp [cauchyTanMap]; ring
  have hden : u / v + Complex.I ≠ 0 := by
    intro h0
    have := ofReal_sub_conj_ne_zero (cauchyTanMap θ s) θ
    rw [hden_eq, h0, mul_zero] at this
    exact this rfl
  rw [hcircle, cayleyKernel_apply, hnum_eq, hden_eq, mul_div_mul_left _ _ him, div_eq_iff hden]
  field_simp [hv]
  linear_combination (-(u - Complex.I * v)) * hsq + 2 * u * v ^ 2 * Complex.I_sq

/-- Continuity of `x ↦ cayleyKernel (x : ℂ) t` along the real axis. -/
theorem continuous_cayleyKernel_ofReal (t : ℍ) :
    Continuous (fun x : ℝ ↦ cayleyKernel (x : ℂ) t) := by
  simp only [cayleyKernel_apply]
  refine Continuous.div (Complex.continuous_ofReal.sub continuous_const)
    (Complex.continuous_ofReal.sub continuous_const) (fun x ↦ ofReal_sub_conj_ne_zero x t)

private theorem integral_comp_cayleyKernel_eq_circleAverage
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (θ : ℍ) {G : ℂ → E} (hG : ContinuousOn G (Metric.sphere 0 1)) :
    ∫ x : ℝ, G (cayleyKernel (x : ℂ) θ) ∂cauchyUHP θ = Real.circleAverage G 0 1 := by
  have hmaps : MapsTo (fun x : ℝ ↦ cayleyKernel (x : ℂ) θ) univ (Metric.sphere 0 1) := by
    intro x _
    simp [norm_cayleyKernel_ofReal]
  have hcont_comp : Continuous (fun x : ℝ ↦ G (cayleyKernel (x : ℂ) θ)) :=
    hG.comp_continuous (continuous_cayleyKernel_ofReal θ) (fun x ↦ hmaps (mem_univ x))
  have hm_tan : Measurable (cauchyTanMap θ) := by
    have htan : Measurable Real.tan := by
      rw [show Real.tan = fun x ↦ Real.sin x / Real.cos x by
        ext x; exact Real.tan_eq_sin_div_cos x]
      exact Real.continuous_sin.measurable.div Real.continuous_cos.measurable
    exact measurable_const.add (measurable_const.mul (htan.comp (measurable_id.div_const 2)))
  rw [← map_cauchyTanMap_eq_cauchyUHP θ,
    integral_map hm_tan.aemeasurable hcont_comp.aestronglyMeasurable,
    TauCeti.Probability.integral_withDensity_ofReal measurable_const.aemeasurable
      (Filter.Eventually.of_forall fun _ ↦ by positivity)]
  have hcongr :
      ∫ s in Ioo (-Real.pi) Real.pi,
        (2 * Real.pi)⁻¹ • G (cayleyKernel (cauchyTanMap θ s : ℂ) θ) =
      ∫ s in Ioo (-Real.pi) Real.pi,
        (2 * Real.pi)⁻¹ • G (circleMap 0 1 (s + Real.pi)) := by
    refine setIntegral_congr_fun measurableSet_Ioo fun s hs ↦ ?_
    rw [cayleyKernel_cauchyTanMap θ hs]
  rw [hcongr, integral_smul, ← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le (by linarith [Real.pi_pos]),
    intervalIntegral.integral_comp_add_right (fun u ↦ G (circleMap 0 1 u)) Real.pi]
  rw [Real.circleAverage_def]
  congr 2
  · ring
  · ring

private theorem norm_cayleyKernel_lt_one (z t : ℍ) :
    ‖cayleyKernel (z : ℂ) t‖ < 1 := by
  rw [cayleyKernel_apply, norm_div]
  have hden_pos : 0 < ‖(z : ℂ) - starRingEnd ℂ (t : ℂ)‖ :=
    norm_pos_iff.mpr (sub_conj_ne_zero_of_im_nonneg z.im_pos.le t)
  rw [div_lt_one hden_pos, ← sq_lt_sq₀ (norm_nonneg _) hden_pos.le,
    Complex.sq_norm, Complex.sq_norm]
  simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
    Complex.conj_re, Complex.conj_im, UpperHalfPlane.coe_re, UpperHalfPlane.coe_im,
    sub_neg_eq_add]
  nlinarith [z.im_pos, t.im_pos]

/-- Under `cauchyUHP θ`, the expectation of the Cayley kernel `h(X, t)` equals `h(θ, t)` for all
`θ, t ∈ ℍ`. -/
theorem integral_cayleyKernel_cauchyUHP (θ t : ℍ) :
    ∫ x : ℝ, cayleyKernel (x : ℂ) t ∂cauchyUHP θ = cayleyKernel (θ : ℂ) t := by
  let G : ℂ → ℂ := fun z ↦
    (((θ : ℂ) - (t : ℂ)) + ((t : ℂ) - starRingEnd ℂ (θ : ℂ)) * z) /
      (((θ : ℂ) - starRingEnd ℂ (t : ℂ)) +
        (starRingEnd ℂ (t : ℂ) - starRingEnd ℂ (θ : ℂ)) * z)
  have hden_ne : ∀ z ∈ Metric.closedBall (0 : ℂ) 1,
      ((θ : ℂ) - starRingEnd ℂ (t : ℂ)) +
        (starRingEnd ℂ (t : ℂ) - starRingEnd ℂ (θ : ℂ)) * z ≠ 0 := by
    intro z hz h0
    have hz_norm : ‖z‖ ≤ 1 := by simpa using hz
    have hlt : ‖(t : ℂ) - (θ : ℂ)‖ < ‖(θ : ℂ) - starRingEnd ℂ (t : ℂ)‖ := by
      have h1 := norm_cayleyKernel_lt_one θ t
      rw [cayleyKernel_apply, norm_div,
        div_lt_one (norm_pos_iff.mpr (sub_conj_ne_zero_of_im_nonneg θ.im_pos.le t)),
        norm_sub_rev] at h1
      exact h1
    have hle : ‖(θ : ℂ) - starRingEnd ℂ (t : ℂ)‖ ≤ ‖(t : ℂ) - (θ : ℂ)‖ := by
      have heq : (θ : ℂ) - starRingEnd ℂ (t : ℂ) =
          -(starRingEnd ℂ ((t : ℂ) - (θ : ℂ)) * z) := by
        rw [map_sub]
        linear_combination h0
      rw [heq, norm_neg, norm_mul, Complex.norm_conj]
      exact mul_le_of_le_one_right (norm_nonneg _) hz_norm
    exact lt_irrefl _ (hlt.trans_le hle)
  have hdiff : DifferentiableOn ℂ G (Metric.closedBall (0 : ℂ) 1) := by
    refine DifferentiableOn.div ?_ ?_ hden_ne
    · exact (differentiableOn_const _).add ((differentiableOn_const _).mul differentiableOn_id)
    · exact (differentiableOn_const _).add ((differentiableOn_const _).mul differentiableOn_id)
  have hpt : ∀ x : ℝ, cayleyKernel (x : ℂ) t = G (cayleyKernel (x : ℂ) θ) := by
    intro x
    dsimp [G]
    simp only [cayleyKernel_apply]
    have hxθ : (x : ℂ) - starRingEnd ℂ (θ : ℂ) ≠ 0 := ofReal_sub_conj_ne_zero x θ
    have hxt : (x : ℂ) - starRingEnd ℂ (t : ℂ) ≠ 0 := ofReal_sub_conj_ne_zero x t
    have hθ_conj : (θ : ℂ) - starRingEnd ℂ (θ : ℂ) ≠ 0 :=
      sub_conj_ne_zero_of_im_nonneg θ.im_pos.le θ
    have h2 : ((x : ℂ) - starRingEnd ℂ (θ : ℂ)) * ((θ : ℂ) - starRingEnd ℂ (t : ℂ)) +
        ((x : ℂ) - (θ : ℂ)) * (starRingEnd ℂ (t : ℂ) - starRingEnd ℂ (θ : ℂ)) =
        ((θ : ℂ) - starRingEnd ℂ (θ : ℂ)) * ((x : ℂ) - starRingEnd ℂ (t : ℂ)) := by ring
    field_simp [hxθ, hxt]
    rw [h2]
    field_simp [hθ_conj, hxt]
    ring
  simp_rw [hpt]
  rw [integral_comp_cayleyKernel_eq_circleAverage θ
    (hdiff.continuousOn.mono Metric.sphere_subset_closedBall)]
  have hdc : DiffContOnCl ℂ G (Metric.ball (0 : ℂ) |1|) := by
    refine DifferentiableOn.diffContOnCl ?_
    simpa [closure_ball (0 : ℂ) one_ne_zero] using hdiff
  rw [hdc.circleAverage]
  simp [G, cayleyKernel_apply]

/-- The Cayley kernel expectation `∫ x, h(x, t) ∂P_θ` vanishes if and only if `t = θ`. -/
theorem cayleyKernel_expectation_eq_zero_iff (θ t : ℍ) :
    (∫ x : ℝ, cayleyKernel (x : ℂ) t ∂cauchyUHP θ = 0) ↔ t = θ := by
  rw [integral_cayleyKernel_cauchyUHP, cayleyKernel_apply,
    div_eq_zero_iff]
  have hden : (θ : ℂ) - starRingEnd ℂ (t : ℂ) ≠ 0 :=
    sub_conj_ne_zero_of_im_nonneg θ.im_pos.le t
  simp only [hden, or_false, sub_eq_zero, UpperHalfPlane.ext_iff, eq_comm]

/-- For every `θ ∈ ℍ` and integer `k ≥ 1`, the `k`-th self-moment `E^θ[h(X, θ)^k]` vanishes. -/
theorem integral_cayleyKernel_pow_self_eq_zero (θ : ℍ) {k : ℕ} (hk : 1 ≤ k) :
    ∫ x : ℝ, cayleyKernel (x : ℂ) θ ^ k ∂cauchyUHP θ = 0 := by
  have h := integral_comp_cayleyKernel_eq_circleAverage θ
    (G := fun z : ℂ ↦ z ^ k) (continuous_pow k).continuousOn
  rw [h, (differentiable_id.pow k).diffContOnCl.circleAverage]
  exact zero_pow (by omega)

/-- Sub-Gaussian Cramér-Chernoff tail bound for the empirical mean of independent mean-zero
complex random variables bounded almost surely in norm by `1`. -/
theorem measureReal_norm_mean_gt_le_of_iIndepFun
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {n : ℕ} (hn : 1 ≤ n) {U : Fin n → Ω → ℂ}
    (hindep : iIndepFun U P)
    (hmeas : ∀ j, AEMeasurable (U j) P)
    (hbound : ∀ j, ∀ᵐ ω ∂P, ‖U j ω‖ ≤ 1)
    (hmean : ∀ j, ∫ ω, U j ω ∂P = 0)
    {η : ℝ} (hη : 0 < η) :
    P.real {ω | η < ‖(n : ℂ)⁻¹ * ∑ j : Fin n, U j ω‖} ≤
      4 * Real.exp (-(n : ℝ) * η ^ 2 / 8) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  let ε : ℝ := (n : ℝ) * η / 2
  have hε_nonneg : 0 ≤ ε := by positivity
  have hint_U : ∀ j, Integrable (U j) P := fun j ↦
    Integrable.of_bound (hmeas j).aestronglyMeasurable 1 (hbound j)
  have hc : ((‖(1 : ℝ) - (-1 : ℝ)‖₊ / 2) ^ 2 : ℝ≥0) = 1 := by ext; norm_num
  have hexp_eq : -ε ^ 2 / (2 * ↑(∑ _j ∈ (Finset.univ : Finset (Fin n)), (1 : ℝ≥0))) =
      -(n : ℝ) * η ^ 2 / 8 := by
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one,
      NNReal.coe_natCast, ε]
    field_simp [hn_pos.ne']
    ring
  let bnd : ℝ := Real.exp (-(n : ℝ) * η ^ 2 / 8)
  have htail_clm : ∀ L : ℂ →L[ℝ] ℝ, (∀ z : ℂ, |L z| ≤ ‖z‖) →
      P.real {ω | ε ≤ ∑ j : Fin n, L (U j ω)} ≤ bnd := by
    intro L hL
    have hindL : iIndepFun (fun j ω ↦ L (U j ω)) P :=
      hindep.comp (fun _ ↦ L) (fun _ ↦ L.continuous.measurable)
    have hsubL : ∀ j ∈ (Finset.univ : Finset (Fin n)),
        HasSubgaussianMGF (fun ω ↦ L (U j ω)) 1 P := by
      intro j _
      rw [← hc]
      refine ProbabilityTheory.hasSubgaussianMGF_of_mem_Icc_of_integral_eq_zero
        (L.continuous.measurable.comp_aemeasurable (hmeas j)) ?_
        (by simpa [hmean j] using L.integral_comp_comm (hint_U j))
      filter_upwards [hbound j] with ω hω
      exact abs_le.mp ((hL _).trans hω)
    simpa only [hexp_eq] using
      HasSubgaussianMGF.measure_sum_ge_le_of_iIndepFun hindL hsubL hε_nonneg
  have htail₁ := htail_clm Complex.reCLM Complex.abs_re_le_norm
  have htail₂ := htail_clm (-Complex.reCLM) (fun z ↦ by simpa using Complex.abs_re_le_norm z)
  have htail₃ := htail_clm Complex.imCLM Complex.abs_im_le_norm
  have htail₄ := htail_clm (-Complex.imCLM) (fun z ↦ by simpa using Complex.abs_im_le_norm z)
  simp only [neg_apply, Complex.reCLM_apply, Complex.imCLM_apply]
    at htail₁ htail₂ htail₃ htail₄
  let E₁ : Set Ω := {ω | ε ≤ ∑ j : Fin n, (U j ω).re}
  let E₂ : Set Ω := {ω | ε ≤ ∑ j : Fin n, -(U j ω).re}
  let E₃ : Set Ω := {ω | ε ≤ ∑ j : Fin n, (U j ω).im}
  let E₄ : Set Ω := {ω | ε ≤ ∑ j : Fin n, -(U j ω).im}
  have hsub : {ω | η < ‖(n : ℂ)⁻¹ * ∑ j : Fin n, U j ω‖} ⊆ (E₁ ∪ E₂) ∪ (E₃ ∪ E₄) := by
    intro ω hω
    change η < ‖(n : ℂ)⁻¹ * ∑ j : Fin n, U j ω‖ at hω
    rw [norm_mul, norm_inv, Complex.norm_natCast] at hω
    have hnη : (n : ℝ) * η < ‖∑ j : Fin n, U j ω‖ := by
      have hmul := mul_lt_mul_of_pos_left hω hn_pos
      rwa [← mul_assoc, mul_inv_cancel₀ hn_pos.ne', one_mul] at hmul
    have hsum_le : ‖∑ j : Fin n, U j ω‖ ≤
        |(∑ j : Fin n, U j ω).re| + |(∑ j : Fin n, U j ω).im| :=
      Complex.norm_le_abs_re_add_abs_im _
    have hor : ε ≤ |(∑ j : Fin n, U j ω).re| ∨ ε ≤ |(∑ j : Fin n, U j ω).im| := by
      by_contra! hlt
      linarith [show 2 * ε = (n : ℝ) * η by dsimp [ε]; ring]
    rcases hor with hre | him
    · left
      rw [Complex.re_sum] at hre
      rcases le_abs.mp hre with hpos | hneg
      · exact Or.inl hpos
      · right
        change ε ≤ ∑ j : Fin n, -(U j ω).re
        rwa [Finset.sum_neg_distrib]
    · right
      rw [Complex.im_sum] at him
      rcases le_abs.mp him with hpos | hneg
      · exact Or.inl hpos
      · right
        change ε ≤ ∑ j : Fin n, -(U j ω).im
        rwa [Finset.sum_neg_distrib]
  have hreal_union : ∀ A B : Set Ω, P.real (A ∪ B) ≤ P.real A + P.real B := by
    intro A B
    simp only [Measure.real]
    calc
      (P (A ∪ B)).toReal ≤ (P A + P B).toReal :=
        ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨measure_ne_top P A, measure_ne_top P B⟩)
          (measure_union_le A B)
      _ = (P A).toReal + (P B).toReal :=
        ENNReal.toReal_add (measure_ne_top P A) (measure_ne_top P B)
  have hmono : P.real {ω | η < ‖(n : ℂ)⁻¹ * ∑ j : Fin n, U j ω‖} ≤
      P.real ((E₁ ∪ E₂) ∪ (E₃ ∪ E₄)) := by
    simp only [Measure.real]
    exact ENNReal.toReal_mono (measure_ne_top P _) (measure_mono hsub)
  calc
    P.real {ω | η < ‖(n : ℂ)⁻¹ * ∑ j : Fin n, U j ω‖}
      ≤ P.real ((E₁ ∪ E₂) ∪ (E₃ ∪ E₄)) := hmono
    _ ≤ P.real (E₁ ∪ E₂) + P.real (E₃ ∪ E₄) := hreal_union _ _
    _ ≤ (P.real E₁ + P.real E₂) + (P.real E₃ + P.real E₄) :=
      add_le_add (hreal_union _ _) (hreal_union _ _)
    _ ≤ (bnd + bnd) + (bnd + bnd) := add_le_add (add_le_add htail₁ htail₂)
      (add_le_add htail₃ htail₄)
    _ = 4 * Real.exp (-(n : ℝ) * η ^ 2 / 8) := by dsimp [bnd]; ring

/-- Sub-Gaussian Cramér-Chernoff tail bound for empirical means of positive powers `h(X_j, θ)^k`
of the Cayley kernel on independent `cauchyUHP θ` observations indexed by `Fin n`. -/
theorem measureReal_norm_mean_cayleyKernel_pow_gt_le_fin
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} (θ : ℍ)
    {n : ℕ} (hn : 1 ≤ n) {k : ℕ} (hk : 1 ≤ k) {X : Fin n → Ω → ℝ}
    (hindep : iIndepFun X P) (hlaw : ∀ j, HasLaw (X j) (cauchyUHP θ) P)
    {η : ℝ} (hη : 0 < η) :
    P.real {ω | η < ‖(n : ℂ)⁻¹ * ∑ j : Fin n, cayleyKernel (X j ω : ℂ) θ ^ k‖} ≤
      4 * Real.exp (-(n : ℝ) * η ^ 2 / 8) := by
  have hprob : IsProbabilityMeasure P := (hlaw ⟨0, by omega⟩).isProbabilityMeasure
  let g : ℝ → ℂ := fun x ↦ cayleyKernel (x : ℂ) θ ^ k
  have hg_cont : Continuous g := (continuous_cayleyKernel_ofReal θ).pow k
  refine measureReal_norm_mean_gt_le_of_iIndepFun hn
    (hindep.comp (fun _ ↦ g) (fun _ ↦ hg_cont.measurable))
    (fun j ↦ hg_cont.measurable.comp_aemeasurable (hlaw j).aemeasurable)
    (fun j ↦ Filter.Eventually.of_forall fun ω ↦ by
      simp [g, norm_cayleyKernel_ofReal])
    (fun j ↦ ?_) hη
  have hint := (hlaw j).integral_comp (f := g) hg_cont.aestronglyMeasurable
  exact hint.trans (integral_cayleyKernel_pow_self_eq_zero θ hk)

/-- Sub-Gaussian Cramér-Chernoff tail bound for `(1 / n) ∑_{j < n} h(X_j, θ)` on an independent
`cauchyUHP θ` sequence `X : ℕ → Ω → ℝ`. -/
theorem measureReal_norm_sum_cayleyKernel_gt_le
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} (θ : ℍ)
    {n : ℕ} (hn : 1 ≤ n) {X : ℕ → Ω → ℝ}
    (hindep : iIndepFun X P) (hlaw : ∀ j, HasLaw (X j) (cauchyUHP θ) P)
    {η : ℝ} (hη : 0 < η) :
    P.real {ω | η < ‖(n : ℂ)⁻¹ * ∑ j : Fin n, cayleyKernel (X j ω : ℂ) θ‖} ≤
      4 * Real.exp (-(n : ℝ) * η ^ 2 / 8) := by
  have h := measureReal_norm_mean_cayleyKernel_pow_gt_le_fin θ hn le_rfl
    (hindep.precomp Fin.val_injective) (fun j ↦ hlaw j) hη
  simpa only [pow_one] using h

/-- Sub-Gaussian Cramér-Chernoff tail bound for `(1 / n) ∑_{j < n} h(X_j, θ)^2` on an independent
`cauchyUHP θ` sequence `X : ℕ → Ω → ℝ`. -/
theorem measureReal_norm_sum_cayleyKernel_sq_gt_le
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} (θ : ℍ)
    {n : ℕ} (hn : 1 ≤ n) {X : ℕ → Ω → ℝ}
    (hindep : iIndepFun X P) (hlaw : ∀ j, HasLaw (X j) (cauchyUHP θ) P)
    {η : ℝ} (hη : 0 < η) :
    P.real {ω | η < ‖(n : ℂ)⁻¹ * ∑ j : Fin n, cayleyKernel (X j ω : ℂ) θ ^ 2‖} ≤
      4 * Real.exp (-(n : ℝ) * η ^ 2 / 8) :=
  measureReal_norm_mean_cayleyKernel_pow_gt_le_fin θ hn (by omega)
    (hindep.precomp Fin.val_injective) (fun j ↦ hlaw j) hη

/-! ### Section 2: Cauchy KL divergence, `SL(2, ℝ)` invariance, and Arcones MGF rate -/

private theorem cauchyUHP_absolutelyContinuous (θ' θ : ℍ) :
    cauchyUHP θ' ≪ cauchyUHP θ := by
  have h1 : cauchyUHP θ' ≪ volume := by
    rw [cauchyUHP_eq_withDensity]
    exact withDensity_absolutelyContinuous volume _
  have h2 : volume ≪ cauchyUHP θ := by
    rw [cauchyUHP_eq_withDensity]
    have hcongr : volume.withDensity (cauchyUHPPDF θ) =
        volume.withDensity (fun x ↦ ENNReal.ofReal (cauchyUHPPDFReal θ x)) :=
      withDensity_congr_ae (Filter.Eventually.of_forall fun x ↦ cauchyUHPPDF_apply θ x)
    rw [hcongr]
    exact MeasureTheory.absolutelyContinuous_withDensity_ofReal
      (by rw [cauchyUHPPDFReal_def]
          exact (ProbabilityTheory.measurable_cauchyPDFReal _ _).aemeasurable)
      (Filter.Eventually.of_forall (cauchyUHPPDFReal_pos θ))
  exact h1.trans h2

/-- Continuity of the Cauchy density `cauchyUHPPDFReal θ` on `ℝ`. -/
theorem continuous_cauchyUHPPDFReal (θ : ℍ) : Continuous (cauchyUHPPDFReal θ) := by
  rw [cauchyUHPPDFReal_def]
  exact TauCeti.Probability.contDiff_cauchyPDFReal θ.re (cauchyScale θ) (n := 0) |>.continuous

/-- Change-of-measure identity expressing `cauchyUHP θ'` via its density ratio against
`cauchyUHP θ`. -/
theorem withDensity_ratio_cauchyUHP (θ' θ : ℍ) :
    (cauchyUHP θ).withDensity
      (fun x : ℝ ↦ ENNReal.ofReal (cauchyUHPPDFReal θ' x / cauchyUHPPDFReal θ x)) =
      cauchyUHP θ' := by
  rw [cauchyUHP_eq_withDensity θ, cauchyUHP_eq_withDensity θ']
  have hm₁ : Measurable (cauchyUHPPDF θ) := by
    rw [cauchyUHPPDF_def]
    exact ProbabilityTheory.measurable_cauchyPDF _ _
  have hm₂ : Measurable
      (fun x : ℝ ↦ ENNReal.ofReal (cauchyUHPPDFReal θ' x / cauchyUHPPDFReal θ x)) :=
    ((continuous_cauchyUHPPDFReal θ').div (continuous_cauchyUHPPDFReal θ)
      fun x ↦ (cauchyUHPPDFReal_pos θ x).ne').measurable.ennreal_ofReal
  rw [← withDensity_mul volume hm₁ hm₂]
  refine withDensity_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
  have hp : 0 < cauchyUHPPDFReal θ x := cauchyUHPPDFReal_pos θ x
  rw [Pi.mul_apply, cauchyUHPPDF_apply, cauchyUHPPDF_apply, ← ENNReal.ofReal_mul hp.le,
    mul_div_cancel₀ _ hp.ne']

private theorem norm_sub_conj_sq_eq (θ θ' : ℍ) :
    ‖(θ : ℂ) - starRingEnd ℂ (θ' : ℂ)‖ ^ 2 =
      ‖(θ : ℂ) - (θ' : ℂ)‖ ^ 2 + 4 * θ.im * θ'.im := by
  rw [Complex.sq_norm, Complex.sq_norm]
  simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
    Complex.conj_re, Complex.conj_im, UpperHalfPlane.coe_re, UpperHalfPlane.coe_im,
    sub_neg_eq_add]
  ring

private theorem pdf_ratio_eq_norm_cayley_sq (θ' θ : ℍ) (x : ℝ) :
    cauchyUHPPDFReal θ' x / cauchyUHPPDFReal θ x =
      (1 + ‖(θ : ℂ) - (θ' : ℂ)‖ ^ 2 / (4 * θ.im * θ'.im)) *
        ‖cayleyKernel (x : ℂ) θ' - cayleyKernel (θ : ℂ) θ'‖ ^ 2 := by
  rw [cauchyUHPPDFReal_eq_div_norm_sq θ' x, cauchyUHPPDFReal_eq_div_norm_sq θ x]
  have hxθ' : (x : ℂ) - starRingEnd ℂ (θ' : ℂ) ≠ 0 := ofReal_sub_conj_ne_zero x θ'
  have hθθ' : (θ : ℂ) - starRingEnd ℂ (θ' : ℂ) ≠ 0 :=
    sub_conj_ne_zero_of_im_nonneg θ.im_pos.le θ'
  have hdiff : cayleyKernel (x : ℂ) θ' - cayleyKernel (θ : ℂ) θ' =
      (((θ' : ℂ) - starRingEnd ℂ (θ' : ℂ)) * ((x : ℂ) - (θ : ℂ))) /
        (((x : ℂ) - starRingEnd ℂ (θ' : ℂ)) * ((θ : ℂ) - starRingEnd ℂ (θ' : ℂ))) := by
    simp only [cayleyKernel_apply]
    field_simp [hxθ', hθθ']
    ring
  have hnorm_θ' : ‖(θ' : ℂ) - starRingEnd ℂ (θ' : ℂ)‖ = 2 * θ'.im := by
    have hsub : (θ' : ℂ) - starRingEnd ℂ (θ' : ℂ) = (2 * θ'.im : ℝ) * Complex.I := by
      apply Complex.ext <;> simp; ring
    rw [hsub, norm_mul, Complex.norm_I, mul_one, Complex.norm_real,
      Real.norm_of_nonneg (by linarith [θ'.im_pos])]
  rw [hdiff, norm_div, norm_mul, norm_mul, hnorm_θ', norm_ofReal_sub_conj x θ']
  have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'
  have him : θ.im ≠ 0 := θ.im_pos.ne'
  have him' : θ'.im ≠ 0 := θ'.im_pos.ne'
  have hnx : ‖(x : ℂ) - (θ' : ℂ)‖ ≠ 0 :=
    norm_ne_zero_iff.mpr (sub_ne_zero.mpr (θ'.ne_ofReal x).symm)
  have hnθ : ‖(x : ℂ) - (θ : ℂ)‖ ≠ 0 :=
    norm_ne_zero_iff.mpr (sub_ne_zero.mpr (θ.ne_ofReal x).symm)
  have hnc : ‖(θ : ℂ) - starRingEnd ℂ (θ' : ℂ)‖ ≠ 0 := norm_ne_zero_iff.mpr hθθ'
  have hsq_eq := norm_sub_conj_sq_eq θ θ'
  field_simp [hpi, him, him', hnx, hnθ, hnc]
  rw [hsq_eq]
  ring

/-- Chyzak-Nielsen closed-form formula for the Kullback-Leibler divergence between two Cauchy
distributions parameterized on the upper half-plane `ℍ`. -/
theorem klDiv_cauchyUHP (θ' θ : ℍ) :
    InformationTheory.klDiv (cauchyUHP θ') (cauchyUHP θ) =
      ENNReal.ofReal
        (Real.log (1 + ‖(θ : ℂ) - (θ' : ℂ)‖ ^ 2 / (4 * θ.im * θ'.im))) := by
  let a : ℂ := cayleyKernel (θ : ℂ) θ'
  have ha : ‖a‖ < 1 := norm_cayleyKernel_lt_one θ θ'
  let c : ℝ := 1 + ‖(θ : ℂ) - (θ' : ℂ)‖ ^ 2 / (4 * θ.im * θ'.im)
  have hc_pos : 0 < c := by
    dsimp [c]
    have hpos : 0 < 4 * θ.im * θ'.im := by linarith [mul_pos θ.im_pos θ'.im_pos]
    positivity
  let f : ℝ → ℝ := fun x ↦ Real.log (cauchyUHPPDFReal θ' x / cauchyUHPPDFReal θ x)
  have hf_cont : Continuous f :=
    Continuous.log
      ((continuous_cauchyUHPPDFReal θ').div (continuous_cauchyUHPPDFReal θ)
        fun x ↦ (cauchyUHPPDFReal_pos θ x).ne')
      fun x ↦ (div_pos (cauchyUHPPDFReal_pos θ' x) (cauchyUHPPDFReal_pos θ x)).ne'
  let G : ℂ → ℝ := fun z ↦ Real.log c + 2 * Real.log ‖z - a‖
  have hza_pos : ∀ z ∈ Metric.sphere (0 : ℂ) 1, 0 < ‖z - a‖ := by
    intro z hz
    have hzn : ‖z‖ = 1 := by simpa using hz
    have htri := norm_sub_norm_le z a
    linarith
  have hG_cont : ContinuousOn G (Metric.sphere (0 : ℂ) 1) := by
    refine continuousOn_const.add (continuousOn_const.mul ?_)
    exact ContinuousOn.log (continuous_id.sub continuous_const).norm.continuousOn
      fun z hz ↦ (hza_pos z hz).ne'
  have hf_eq : ∀ x : ℝ, f x = G (cayleyKernel (x : ℂ) θ') := by
    intro x
    dsimp [f, G]
    rw [pdf_ratio_eq_norm_cayley_sq θ' θ x]
    have hz_mem : cayleyKernel (x : ℂ) θ' ∈ Metric.sphere (0 : ℂ) 1 := by
      simp [norm_cayleyKernel_ofReal]
    have hpos_z : 0 < ‖cayleyKernel (x : ℂ) θ' - a‖ := hza_pos _ hz_mem
    rw [Real.log_mul hc_pos.ne' (sq_pos_of_pos hpos_z).ne', Real.log_pow, Nat.cast_ofNat]
  have hf_bdd : ∃ M : ℝ, ∀ x : ℝ, |f x| ≤ M := by
    have hcomp : IsCompact (G '' Metric.sphere (0 : ℂ) 1) :=
      (isCompact_sphere (0 : ℂ) 1).image_of_continuousOn hG_cont
    obtain ⟨M, hM⟩ := hcomp.isBounded.subset_closedBall 0
    refine ⟨M, fun x ↦ ?_⟩
    rw [hf_eq x]
    have hmem : G (cayleyKernel (x : ℂ) θ') ∈ G '' Metric.sphere (0 : ℂ) 1 :=
      ⟨cayleyKernel (x : ℂ) θ', by simp [norm_cayleyKernel_ofReal], rfl⟩
    simpa [Real.dist_0_eq_abs] using hM hmem
  obtain ⟨M, hM⟩ := hf_bdd
  have hint_f : Integrable f (cauchyUHP θ') :=
    Integrable.of_bound hf_cont.aestronglyMeasurable M (Filter.Eventually.of_forall hM)
  have hwd : cauchyUHP θ' =
      (cauchyUHP θ).withDensity (fun x ↦ ENNReal.ofReal (Real.exp (f x))) := by
    rw [← withDensity_ratio_cauchyUHP θ' θ]
    refine withDensity_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
    dsimp [f]
    rw [Real.exp_log (div_pos (cauchyUHPPDFReal_pos θ' x) (cauchyUHPPDFReal_pos θ x))]
  have hllr_θ : llr (cauchyUHP θ') (cauchyUHP θ) =ᵐ[cauchyUHP θ] f := by
    conv_lhs => rw [hwd]
    exact TauCeti.llr_withDensity_exp hf_cont.measurable.aemeasurable
  have hac : cauchyUHP θ' ≪ cauchyUHP θ := cauchyUHP_absolutelyContinuous θ' θ
  have hllr_θ' : llr (cauchyUHP θ') (cauchyUHP θ) =ᵐ[cauchyUHP θ'] f := hac.ae_eq hllr_θ
  have hint_llr : Integrable (llr (cauchyUHP θ') (cauchyUHP θ)) (cauchyUHP θ') :=
    hint_f.congr hllr_θ'.symm
  rw [InformationTheory.klDiv_of_ac_of_integrable hac hint_llr]
  simp only [probReal_univ, add_sub_cancel_right]
  rw [integral_congr_ae hllr_θ']
  simp_rw [hf_eq]
  rw [integral_comp_cayleyKernel_eq_circleAverage θ' hG_cont]
  have hci₁ : CircleIntegrable (fun _ : ℂ ↦ Real.log c) 0 1 :=
    continuousOn_const.circleIntegrable'
  have hci₂ : CircleIntegrable (fun z : ℂ ↦ 2 * Real.log ‖z - a‖) 0 1 := by
    refine ContinuousOn.circleIntegrable' (continuousOn_const.mul ?_)
    refine ContinuousOn.log (continuous_id.sub continuous_const).norm.continuousOn fun z hz ↦ ?_
    exact (hza_pos z (by simpa using hz)).ne'
  have hca : Real.circleAverage G 0 1 = Real.log c := by
    dsimp [G]
    rw [Real.circleAverage_fun_add hci₁ hci₂, Real.circleAverage_const]
    change Real.log c + Real.circleAverage (fun z : ℂ ↦ (2 : ℝ) • Real.log ‖z - a‖) 0 1 =
      Real.log c
    rw [Real.circleAverage_fun_smul, circleAverage_log_norm_sub_const₀ ha, smul_zero, add_zero]
  rw [hca]

private theorem sl2_det_eq_one (A : Matrix.SpecialLinearGroup (Fin 2) ℝ) :
    A 0 0 * A 1 1 - A 0 1 * A 1 0 = 1 := by
  have hdet : Matrix.det A.1 = 1 := A.prop
  rwa [Matrix.det_fin_two] at hdet

private theorem sl2_denom_ne_zero (A : Matrix.SpecialLinearGroup (Fin 2) ℝ) (z : ℍ) :
    (A 1 0 : ℂ) * (z : ℂ) + (A 1 1 : ℂ) ≠ 0 := by
  have had := sl2_det_eq_one A
  have hcd : (![A 1 0, A 1 1] : Fin 2 → ℝ) ≠ 0 := by
    intro h0
    have hc0 : A 1 0 = 0 := congrFun h0 0
    have hd0 : A 1 1 = 0 := congrFun h0 1
    rw [hc0, hd0] at had
    norm_num at had
  simpa using UpperHalfPlane.linear_ne_zero z hcd

private theorem sl2_coe_smul (A : Matrix.SpecialLinearGroup (Fin 2) ℝ) (z : ℍ) :
    ((A • z : ℍ) : ℂ) =
      ((A 0 0 : ℂ) * (z : ℂ) + (A 0 1 : ℂ)) / ((A 1 0 : ℂ) * (z : ℂ) + (A 1 1 : ℂ)) := by
  simpa using UpperHalfPlane.coe_specialLinearGroup_apply A z

private theorem sl2_im_smul (A : Matrix.SpecialLinearGroup (Fin 2) ℝ) (z : ℍ) :
    (A • z).im = z.im / ‖(A 1 0 : ℂ) * (z : ℂ) + (A 1 1 : ℂ)‖ ^ 2 := by
  have had := sl2_det_eq_one A
  have hnz : Complex.normSq ((A 1 0 : ℂ) * (z : ℂ) + (A 1 1 : ℂ)) ≠ 0 :=
    (Complex.normSq_pos.mpr (sl2_denom_ne_zero A z)).ne'
  rw [← UpperHalfPlane.coe_im, sl2_coe_smul A z, Complex.div_im, Complex.sq_norm]
  simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
    Complex.ofReal_re, Complex.ofReal_im, UpperHalfPlane.coe_re, UpperHalfPlane.coe_im,
    zero_mul, sub_zero, add_zero]
  rw [div_sub_div_same, div_eq_div_iff hnz hnz]
  linear_combination z.im * Complex.normSq ((A 1 0 : ℂ) * (z : ℂ) + (A 1 1 : ℂ)) * had

private theorem sl2_affine_zero_null {p q : ℝ} (hpq : ¬(p = 0 ∧ q = 0)) :
    volume {x : ℝ | ¬(p * x + q ≠ 0)} = 0 := by
  refine Set.Subsingleton.measure_zero ?_ volume
  intro x₁ hx₁ x₂ hx₂
  simp only [mem_ofPred_eq, not_not] at hx₁ hx₂
  by_cases hp0 : p = 0
  · exfalso
    apply hpq
    refine ⟨hp0, ?_⟩
    simpa [hp0] using hx₁
  · exact mul_left_cancel₀ hp0 (by linarith)

/-- Invariance of the maximal hyperbolic invariant `‖θ - θ'‖² / (4 Im(θ) Im(θ'))` under the
diagonal Möbius action of `SL(2, ℝ)` on `ℍ × ℍ`. -/
theorem cauchyMaximalInvariant_smul (A : Matrix.SpecialLinearGroup (Fin 2) ℝ) (θ' θ : ℍ) :
    ‖((A • θ : ℍ) : ℂ) - ((A • θ' : ℍ) : ℂ)‖ ^ 2 / (4 * (A • θ).im * (A • θ').im) =
      ‖(θ : ℂ) - (θ' : ℂ)‖ ^ 2 / (4 * θ.im * θ'.im) := by
  have had_c : (A 0 0 : ℂ) * (A 1 1 : ℂ) - (A 0 1 : ℂ) * (A 1 0 : ℂ) = 1 := by
    exact_mod_cast sl2_det_eq_one A
  have hd1 := sl2_denom_ne_zero A θ
  have hd2 := sl2_denom_ne_zero A θ'
  have hsub : ((A • θ : ℍ) : ℂ) - ((A • θ' : ℍ) : ℂ) =
      ((θ : ℂ) - (θ' : ℂ)) /
        (((A 1 0 : ℂ) * (θ : ℂ) + (A 1 1 : ℂ)) *
          ((A 1 0 : ℂ) * (θ' : ℂ) + (A 1 1 : ℂ))) := by
    rw [sl2_coe_smul A θ, sl2_coe_smul A θ', div_sub_div _ _ hd1 hd2,
      div_eq_div_iff (mul_ne_zero hd1 hd2) (mul_ne_zero hd1 hd2)]
    linear_combination ((θ : ℂ) - (θ' : ℂ)) *
      (((A 1 0 : ℂ) * (θ : ℂ) + (A 1 1 : ℂ)) * ((A 1 0 : ℂ) * (θ' : ℂ) + (A 1 1 : ℂ))) * had_c
  rw [hsub, norm_div, norm_mul, div_pow, mul_pow, sl2_im_smul A θ, sl2_im_smul A θ']
  generalize hn1_eq : ‖(A 1 0 : ℂ) * (θ : ℂ) + (A 1 1 : ℂ)‖ = n₁
  generalize hn2_eq : ‖(A 1 0 : ℂ) * (θ' : ℂ) + (A 1 1 : ℂ)‖ = n₂
  have hn1 : n₁ ≠ 0 := hn1_eq ▸ norm_ne_zero_iff.mpr hd1
  have hn2 : n₂ ≠ 0 := hn2_eq ▸ norm_ne_zero_iff.mpr hd2
  have him1 : θ.im ≠ 0 := θ.im_pos.ne'
  have him2 : θ'.im ≠ 0 := θ'.im_pos.ne'
  field_simp [hn1, hn2, him1, him2]

/-- Invariance of the Kullback-Leibler divergence `klDiv (cauchyUHP θ') (cauchyUHP θ)` under the
Möbius action of `SL(2, ℝ)` on `ℍ`. -/
theorem klDiv_cauchyUHP_smul (A : Matrix.SpecialLinearGroup (Fin 2) ℝ) (θ' θ : ℍ) :
    InformationTheory.klDiv (cauchyUHP (A • θ')) (cauchyUHP (A • θ)) =
      InformationTheory.klDiv (cauchyUHP θ') (cauchyUHP θ) := by
  rw [klDiv_cauchyUHP, klDiv_cauchyUHP, cauchyMaximalInvariant_smul]

/-- Pushforward of `cauchyUHP θ` under a real fractional-linear transformation from `SL(2, ℝ)`
equals `cauchyUHP (A • θ)`. -/
theorem map_moebius_cauchyUHP (A : Matrix.SpecialLinearGroup (Fin 2) ℝ) (θ : ℍ) :
    (cauchyUHP θ).map (fun x : ℝ ↦ (A 0 0 * x + A 0 1) / (A 1 0 * x + A 1 1)) =
      cauchyUHP (A • θ) := by
  have had := sl2_det_eq_one A
  let f : ℝ → ℝ := fun x ↦ (A 0 0 * x + A 0 1) / (A 1 0 * x + A 1 1)
  let s : Set ℝ := {x : ℝ | A 1 0 * x + A 1 1 ≠ 0}
  let t : Set ℝ := {y : ℝ | -(A 1 0) * y + A 0 0 ≠ 0}
  have hs_meas : MeasurableSet s :=
    (isOpen_ne_fun (continuous_const.mul continuous_id |>.add continuous_const)
      continuous_const).measurableSet
  have hrestr_s : volume.restrict s = volume := by
    refine Measure.restrict_eq_self_of_ae_mem (ae_iff.mpr ?_)
    exact sl2_affine_zero_null fun ⟨hc, hd⟩ ↦ by rw [hc, hd] at had; norm_num at had
  have hrestr_t : volume.restrict t = volume := by
    refine Measure.restrict_eq_self_of_ae_mem (ae_iff.mpr ?_)
    exact sl2_affine_zero_null fun ⟨hc, ha⟩ ↦ by
      have hc' : A 1 0 = 0 := neg_eq_zero.mp hc
      rw [hc', ha] at had
      norm_num at had
  have hinj : InjOn f s := by
    intro x₁ hx₁ x₂ hx₂ heq
    change A 1 0 * x₁ + A 1 1 ≠ 0 at hx₁
    change A 1 0 * x₂ + A 1 1 ≠ 0 at hx₂
    dsimp [f] at heq
    rw [div_eq_div_iff hx₁ hx₂] at heq
    have hdiff : (A 0 0 * A 1 1 - A 0 1 * A 1 0) * (x₁ - x₂) = 0 := by linear_combination heq
    rw [had, one_mul] at hdiff
    linarith
  have himg : f '' s = t := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      change A 1 0 * x + A 1 1 ≠ 0 at hx
      change -(A 1 0) * ((A 0 0 * x + A 0 1) / (A 1 0 * x + A 1 1)) + A 0 0 ≠ 0
      intro h0
      have h1 : (-(A 1 0) * (A 0 0 * x + A 0 1) + A 0 0 * (A 1 0 * x + A 1 1)) = 0 := by
        have := congrArg (· * (A 1 0 * x + A 1 1)) h0
        field_simp [hx] at this
        linarith
      linarith [show -(A 1 0) * (A 0 0 * x + A 0 1) + A 0 0 * (A 1 0 * x + A 1 1) =
        A 0 0 * A 1 1 - A 0 1 * A 1 0 by ring]
    · intro hy
      change -(A 1 0) * y + A 0 0 ≠ 0 at hy
      have hcx_eq :
          A 1 0 * ((A 1 1 * y - A 0 1) / (-(A 1 0) * y + A 0 0)) + A 1 1 =
            1 / (-(A 1 0) * y + A 0 0) := by
        rw [mul_div_assoc', div_add' _ _ _ hy, div_eq_div_iff hy hy]
        linear_combination (-(A 1 0) * y + A 0 0) * had
      have hcx : A 1 0 * ((A 1 1 * y - A 0 1) / (-(A 1 0) * y + A 0 0)) + A 1 1 ≠ 0 := by
        rw [hcx_eq]
        exact one_div_ne_zero hy
      refine ⟨(A 1 1 * y - A 0 1) / (-(A 1 0) * y + A 0 0), hcx, ?_⟩
      dsimp [f]
      rw [hcx_eq, div_eq_iff (one_div_ne_zero hy)]
      have hnum_eq :
          A 0 0 * ((A 1 1 * y - A 0 1) / (-(A 1 0) * y + A 0 0)) + A 0 1 =
            y / (-(A 1 0) * y + A 0 0) := by
        rw [mul_div_assoc', div_add' _ _ _ hy, div_eq_div_iff hy hy]
        linear_combination y * (-(A 1 0) * y + A 0 0) * had
      rw [hnum_eq]
      ring
  have hderiv : ∀ x ∈ s, HasDerivWithinAt f (1 / (A 1 0 * x + A 1 1) ^ 2) s x := by
    intro x hx
    change A 1 0 * x + A 1 1 ≠ 0 at hx
    have hnum : HasDerivAt (fun z : ℝ ↦ A 0 0 * z + A 0 1) (A 0 0) x := by
      simpa using ((hasDerivAt_id x).const_mul (A 0 0)).add_const (A 0 1)
    have hden : HasDerivAt (fun z : ℝ ↦ A 1 0 * z + A 1 1) (A 1 0) x := by
      simpa using ((hasDerivAt_id x).const_mul (A 1 0)).add_const (A 1 1)
    have hq := hnum.div hden hx
    have hval :
        (A 0 0 * (A 1 0 * x + A 1 1) - (A 0 0 * x + A 0 1) * A 1 0) /
          (A 1 0 * x + A 1 1) ^ 2 = 1 / (A 1 0 * x + A 1 1) ^ 2 := by
      congr 1
      linear_combination had
    rw [hval] at hq
    exact hq.hasDerivWithinAt
  have hd_θ := sl2_denom_ne_zero A θ
  have hjac : ∀ x ∈ s,
      |1 / (A 1 0 * x + A 1 1) ^ 2| * cauchyUHPPDFReal (A • θ) (f x) = cauchyUHPPDFReal θ x := by
    intro x hx
    change A 1 0 * x + A 1 1 ≠ 0 at hx
    have hx_c : (A 1 0 : ℂ) * (x : ℂ) + (A 1 1 : ℂ) ≠ 0 := by exact_mod_cast hx
    have hpos : 0 < 1 / (A 1 0 * x + A 1 1) ^ 2 := one_div_pos.mpr (sq_pos_of_ne_zero hx)
    rw [abs_of_pos hpos, cauchyUHPPDFReal_eq_div_norm_sq, cauchyUHPPDFReal_eq_div_norm_sq,
      sl2_im_smul A θ]
    have hdiff_c : (f x : ℂ) - ((A • θ : ℍ) : ℂ) =
        ((x : ℂ) - (θ : ℂ)) /
          (((A 1 0 : ℂ) * (x : ℂ) + (A 1 1 : ℂ)) * ((A 1 0 : ℂ) * (θ : ℂ) + (A 1 1 : ℂ))) := by
      rw [sl2_coe_smul A θ]
      dsimp [f]
      push_cast
      have had_c : (A 0 0 : ℂ) * (A 1 1 : ℂ) - (A 0 1 : ℂ) * (A 1 0 : ℂ) = 1 := by
        exact_mod_cast had
      rw [div_sub_div _ _ hx_c hd_θ,
        div_eq_div_iff (mul_ne_zero hx_c hd_θ) (mul_ne_zero hx_c hd_θ)]
      linear_combination ((x : ℂ) - (θ : ℂ)) *
        (((A 1 0 : ℂ) * (x : ℂ) + (A 1 1 : ℂ)) * ((A 1 0 : ℂ) * (θ : ℂ) + (A 1 1 : ℂ))) * had_c
    rw [hdiff_c, norm_div, norm_mul, div_pow, mul_pow]
    have hnorm_x : ‖(A 1 0 : ℂ) * (x : ℂ) + (A 1 1 : ℂ)‖ ^ 2 = (A 1 0 * x + A 1 1) ^ 2 := by
      have hreal : (A 1 0 : ℂ) * (x : ℂ) + (A 1 1 : ℂ) = ((A 1 0 * x + A 1 1 : ℝ) : ℂ) := by
        push_cast; ring
      rw [hreal, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    rw [hnorm_x]
    have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'
    have hn_θ : ‖(A 1 0 : ℂ) * (θ : ℂ) + (A 1 1 : ℂ)‖ ≠ 0 := norm_ne_zero_iff.mpr hd_θ
    have hnx : ‖(x : ℂ) - (θ : ℂ)‖ ≠ 0 :=
      norm_ne_zero_iff.mpr (sub_ne_zero.mpr (θ.ne_ofReal x).symm)
    field_simp [hx, hpi, hn_θ, hnx]
  have hwd_eq :
      (volume.restrict s).withDensity
        (fun x ↦ ENNReal.ofReal |1 / (A 1 0 * x + A 1 1) ^ 2| * cauchyUHPPDF (A • θ) (f x)) =
      cauchyUHP θ := by
    have h1 :
        (volume.restrict s).withDensity
          (fun x ↦ ENNReal.ofReal |1 / (A 1 0 * x + A 1 1) ^ 2| * cauchyUHPPDF (A • θ) (f x)) =
        (volume.restrict s).withDensity (cauchyUHPPDF θ) := by
      refine withDensity_congr_ae ?_
      filter_upwards [ae_restrict_mem hs_meas] with x hx
      rw [cauchyUHPPDF_apply, cauchyUHPPDF_apply, ← ENNReal.ofReal_mul (abs_nonneg _),
        hjac x hx]
    rw [h1, hrestr_s, ← cauchyUHP_eq_withDensity]
  have hmap := TauCeti.MeasureTheory.map_withDensity_abs_deriv_mul
    (f := cauchyUHPPDF (A • θ)) hs_meas hderiv hinj
  rw [hwd_eq, himg, hrestr_t, ← cauchyUHP_eq_withDensity] at hmap
  exact hmap

private theorem arconesRate_smul_le (A : Matrix.SpecialLinearGroup (Fin 2) ℝ) (θ γ : ℍ) :
    arconesRate (A • θ) (A • γ) ≤ arconesRate θ γ := by
  rw [arconesRate_def, arconesRate_def]
  refine iSup₂_le fun a₁ b₁ ↦ ?_
  have had := sl2_det_eq_one A
  let f : ℝ → ℝ := fun x ↦ (A 0 0 * x + A 0 1) / (A 1 0 * x + A 1 1)
  have hf_meas : Measurable f :=
    ((measurable_const.mul measurable_id).add measurable_const).div
      ((measurable_const.mul measurable_id).add measurable_const)
  have hd_γ := sl2_denom_ne_zero A γ
  let u : ℂ := starRingEnd ℂ ((A 1 0 : ℂ) * (γ : ℂ) + (A 1 1 : ℂ)) /
    ((A 1 0 : ℂ) * (γ : ℂ) + (A 1 1 : ℂ))
  let w : ℂ := (a₁ : ℂ) + (b₁ : ℂ) * Complex.I
  let w' : ℂ := starRingEnd ℂ u * w
  have hae_ne : ∀ᵐ x ∂cauchyUHP θ, A 1 0 * x + A 1 1 ≠ 0 := by
    have hs_null : volume {x : ℝ | ¬(A 1 0 * x + A 1 1 ≠ 0)} = 0 :=
      sl2_affine_zero_null fun ⟨hc, hd⟩ ↦ by rw [hc, hd] at had; norm_num at had
    have hac : cauchyUHP θ ≪ volume := by
      rw [cauchyUHP_eq_withDensity]
      exact withDensity_absolutelyContinuous volume _
    exact ae_iff.mpr (hac hs_null)
  have hkernel_rot : ∀ x : ℝ, A 1 0 * x + A 1 1 ≠ 0 →
      cayleyKernel (f x : ℂ) (A • γ) = u * cayleyKernel (x : ℂ) γ := by
    intro x hx
    have hx_c : (A 1 0 : ℂ) * (x : ℂ) + (A 1 1 : ℂ) ≠ 0 := by exact_mod_cast hx
    have hd_γ_conj : starRingEnd ℂ ((A 1 0 : ℂ) * (γ : ℂ) + (A 1 1 : ℂ)) ≠ 0 :=
      map_ne_zero_iff (starRingEnd ℂ) (RingHom.injective _) |>.mpr hd_γ
    have hxγ : (x : ℂ) - starRingEnd ℂ (γ : ℂ) ≠ 0 := ofReal_sub_conj_ne_zero x γ
    have had_c : (A 0 0 : ℂ) * (A 1 1 : ℂ) - (A 0 1 : ℂ) * (A 1 0 : ℂ) = 1 := by
      exact_mod_cast had
    have hnum_sub : (f x : ℂ) - ((A • γ : ℍ) : ℂ) =
        ((x : ℂ) - (γ : ℂ)) /
          (((A 1 0 : ℂ) * (x : ℂ) + (A 1 1 : ℂ)) * ((A 1 0 : ℂ) * (γ : ℂ) + (A 1 1 : ℂ))) := by
      rw [sl2_coe_smul A γ]
      dsimp [f]; push_cast
      rw [div_sub_div _ _ hx_c hd_γ,
        div_eq_div_iff (mul_ne_zero hx_c hd_γ) (mul_ne_zero hx_c hd_γ)]
      linear_combination ((x : ℂ) - (γ : ℂ)) *
        (((A 1 0 : ℂ) * (x : ℂ) + (A 1 1 : ℂ)) * ((A 1 0 : ℂ) * (γ : ℂ) + (A 1 1 : ℂ))) * had_c
    have hden_sub : (f x : ℂ) - starRingEnd ℂ ((A • γ : ℍ) : ℂ) =
        ((x : ℂ) - starRingEnd ℂ (γ : ℂ)) /
          (((A 1 0 : ℂ) * (x : ℂ) + (A 1 1 : ℂ)) *
            starRingEnd ℂ ((A 1 0 : ℂ) * (γ : ℂ) + (A 1 1 : ℂ))) := by
      rw [sl2_coe_smul A γ, map_div₀]
      dsimp [f]; push_cast
      rw [div_sub_div _ _ hx_c hd_γ_conj,
        div_eq_div_iff (mul_ne_zero hx_c hd_γ_conj) (mul_ne_zero hx_c hd_γ_conj)]
      simp only [map_add, map_mul, Complex.conj_ofReal]
      linear_combination ((x : ℂ) - starRingEnd ℂ (γ : ℂ)) *
        (((A 1 0 : ℂ) * (x : ℂ) + (A 1 1 : ℂ)) *
          ((A 1 0 : ℂ) * starRingEnd ℂ (γ : ℂ) + (A 1 1 : ℂ))) * had_c
    dsimp [u]
    rw [cayleyKernel_apply, cayleyKernel_apply, hnum_sub, hden_sub]
    generalize hdx : (A 1 0 : ℂ) * (x : ℂ) + (A 1 1 : ℂ) = dx
    generalize hdγ : (A 1 0 : ℂ) * (γ : ℂ) + (A 1 1 : ℂ) = dγ
    generalize hdγc : starRingEnd ℂ dγ = dγc
    have hdx0 : dx ≠ 0 := hdx ▸ hx_c
    have hdγ0 : dγ ≠ 0 := hdγ ▸ hd_γ
    have hdγc0 : dγc ≠ 0 := hdγc ▸ hdγ ▸ hd_γ_conj
    field_simp [hdx0, hdγ0, hdγc0, hxγ]
  have hint_eq :
      ∫ y : ℝ, Real.exp (a₁ * cayleyKernelRe y (A • γ) + b₁ * cayleyKernelIm y (A • γ))
        ∂cauchyUHP (A • θ) =
      ∫ x : ℝ, Real.exp (w'.re * cayleyKernelRe x γ + w'.im * cayleyKernelIm x γ)
        ∂cauchyUHP θ := by
    have hcont_g : Continuous (fun y : ℝ ↦
        Real.exp (a₁ * cayleyKernelRe y (A • γ) + b₁ * cayleyKernelIm y (A • γ))) := by
      simp only [cayleyKernelRe_apply, cayleyKernelIm_apply]
      exact Real.continuous_exp.comp
        ((continuous_const.mul
          (Complex.continuous_re.comp (continuous_cayleyKernel_ofReal _))).add
          (continuous_const.mul (Complex.continuous_im.comp (continuous_cayleyKernel_ofReal _))))
    rw [← map_moebius_cauchyUHP A θ,
      integral_map hf_meas.aemeasurable hcont_g.aestronglyMeasurable]
    refine integral_congr_ae ?_
    filter_upwards [hae_ne] with x hx
    simp only [cayleyKernelRe_apply, cayleyKernelIm_apply]
    rw [hkernel_rot x hx]
    congr 1
    dsimp [w', w]
    simp only [Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
      Complex.conj_re, Complex.conj_im]
    ring
  rw [hint_eq]
  refine le_trans (le_iSup (fun b : ℝ ↦ ENNReal.ofReal (-Real.log (∫ x : ℝ,
      Real.exp (w'.re * cayleyKernelRe x γ + b * cayleyKernelIm x γ) ∂cauchyUHP θ))) w'.im) ?_
  exact le_iSup (fun a : ℝ ↦ ⨆ b : ℝ, ENNReal.ofReal (-Real.log (∫ x : ℝ,
      Real.exp (a * cayleyKernelRe x γ + b * cayleyKernelIm x γ) ∂cauchyUHP θ))) w'.re

/-- Invariance of the Arcones MGF rate `arconesRate θ γ` under simultaneous Möbius action of
`SL(2, ℝ)` on `θ` and `γ`. -/
theorem arconesRate_smul (A : Matrix.SpecialLinearGroup (Fin 2) ℝ) (θ γ : ℍ) :
    arconesRate (A • θ) (A • γ) = arconesRate θ γ := by
  refine le_antisymm (arconesRate_smul_le A θ γ) ?_
  simpa [inv_smul_smul] using arconesRate_smul_le A⁻¹ (A • θ) (A • γ)

private theorem abs_arconesLin_le (x : ℝ) (γ : ℍ) (a b : ℝ) :
    |a * cayleyKernelRe x γ + b * cayleyKernelIm x γ| ≤ |a| + |b| := by
  calc
    |a * cayleyKernelRe x γ + b * cayleyKernelIm x γ|
      ≤ |a * cayleyKernelRe x γ| + |b * cayleyKernelIm x γ| := abs_add_le _ _
    _ = |a| * |cayleyKernelRe x γ| + |b| * |cayleyKernelIm x γ| := by simp [abs_mul]
    _ ≤ |a| * 1 + |b| * 1 := add_le_add
      (mul_le_mul_of_nonneg_left (abs_cayleyKernelRe_le_one x γ) (abs_nonneg a))
      (mul_le_mul_of_nonneg_left (abs_cayleyKernelIm_le_one x γ) (abs_nonneg b))
    _ = |a| + |b| := by ring

private theorem continuous_arconesLin (γ : ℍ) (a b : ℝ) :
    Continuous (fun x : ℝ ↦ a * cayleyKernelRe x γ + b * cayleyKernelIm x γ) := by
  simp only [cayleyKernelRe_apply, cayleyKernelIm_apply]
  exact (continuous_const.mul
    (Complex.continuous_re.comp (continuous_cayleyKernel_ofReal γ))).add
    (continuous_const.mul (Complex.continuous_im.comp (continuous_cayleyKernel_ofReal γ)))

private theorem integrable_arconesLin (θ γ : ℍ) (a b : ℝ) :
    Integrable (fun x : ℝ ↦ a * cayleyKernelRe x γ + b * cayleyKernelIm x γ) (cauchyUHP θ) :=
  Integrable.of_bound (continuous_arconesLin γ a b).aestronglyMeasurable (|a| + |b|)
    (Filter.Eventually.of_forall fun x ↦ by
      rw [Real.norm_eq_abs]; exact abs_arconesLin_le x γ a b)

private theorem integrable_exp_arconesLin (θ γ : ℍ) (a b : ℝ) :
    Integrable (fun x : ℝ ↦ Real.exp (a * cayleyKernelRe x γ + b * cayleyKernelIm x γ))
      (cauchyUHP θ) :=
  Integrable.of_bound
    (Real.continuous_exp.comp (continuous_arconesLin γ a b)).aestronglyMeasurable
    (Real.exp (|a| + |b|))
    (Filter.Eventually.of_forall fun x ↦ by
      rw [Real.norm_of_nonneg (Real.exp_pos _).le]
      exact Real.exp_le_exp.mpr ((le_abs_self _).trans (abs_arconesLin_le x γ a b)))

private theorem integral_arconesLin_self_eq_zero (γ : ℍ) (a b : ℝ) :
    ∫ x : ℝ, (a * cayleyKernelRe x γ + b * cayleyKernelIm x γ) ∂cauchyUHP γ = 0 := by
  have hint_c : Integrable (fun x : ℝ ↦ cayleyKernel (x : ℂ) γ) (cauchyUHP γ) :=
    Integrable.of_bound (continuous_cayleyKernel_ofReal γ).aestronglyMeasurable 1
      (Filter.Eventually.of_forall fun x ↦ by simp [norm_cayleyKernel_ofReal])
  have h0 : ∫ x : ℝ, cayleyKernel (x : ℂ) γ ∂cauchyUHP γ = 0 := by
    simpa using integral_cayleyKernel_pow_self_eq_zero γ le_rfl
  have hre : ∫ x : ℝ, cayleyKernelRe x γ ∂cauchyUHP γ = 0 := by
    simp only [cayleyKernelRe_apply]; simpa [h0] using Complex.reCLM.integral_comp_comm hint_c
  have him : ∫ x : ℝ, cayleyKernelIm x γ ∂cauchyUHP γ = 0 := by
    simp only [cayleyKernelIm_apply]; simpa [h0] using Complex.imCLM.integral_comp_comm hint_c
  have hint_re : Integrable (fun x : ℝ ↦ a * cayleyKernelRe x γ) (cauchyUHP γ) :=
    integrable_arconesLin γ γ a 0 |>.congr (Filter.Eventually.of_forall fun x ↦ by simp)
  have hint_im : Integrable (fun x : ℝ ↦ b * cayleyKernelIm x γ) (cauchyUHP γ) :=
    integrable_arconesLin γ γ 0 b |>.congr (Filter.Eventually.of_forall fun x ↦ by simp)
  rw [integral_add hint_re hint_im, integral_const_mul, integral_const_mul, hre, him]
  ring

/-- The Arcones MGF rate `arconesRate θ γ` is bounded above by the Kullback-Leibler divergence
`klDiv (cauchyUHP γ) (cauchyUHP θ)` for all `θ, γ ∈ ℍ`. -/
theorem arconesRate_le_klDiv (θ γ : ℍ) :
    arconesRate θ γ ≤ InformationTheory.klDiv (cauchyUHP γ) (cauchyUHP θ) := by
  rw [arconesRate_def]
  refine iSup₂_le fun a b ↦ ?_
  have hdv := TauCeti.ofReal_integral_sub_log_integral_exp_le_klDiv
    (μ := cauchyUHP γ) (ν := cauchyUHP θ)
    (integrable_arconesLin γ γ a b) (integrable_exp_arconesLin θ γ a b)
  rwa [integral_arconesLin_self_eq_zero γ a b, zero_sub] at hdv

/-- Rational formula for the real part `cayleyKernelRe x θ` on `ℝ × ℍ`. -/
theorem cayleyKernelRe_eq (x : ℝ) (θ : ℍ) :
    cayleyKernelRe x θ = ((x - θ.re) ^ 2 - θ.im ^ 2) / ((x - θ.re) ^ 2 + θ.im ^ 2) := by
  have hns : Complex.normSq ((x : ℂ) - starRingEnd ℂ (θ : ℂ)) = (x - θ.re) ^ 2 + θ.im ^ 2 := by
    simp [Complex.normSq_apply, sq]
  rw [cayleyKernelRe_apply, cayleyKernel_apply, Complex.div_re, hns]
  simp only [Complex.sub_re, Complex.sub_im, Complex.conj_re, Complex.conj_im,
    Complex.ofReal_re, Complex.ofReal_im, UpperHalfPlane.coe_re, UpperHalfPlane.coe_im,
    sub_neg_eq_add, zero_sub]
  ring

/-- Rational formula for the imaginary part `cayleyKernelIm x θ` on `ℝ × ℍ`. -/
theorem cayleyKernelIm_eq (x : ℝ) (θ : ℍ) :
    cayleyKernelIm x θ = -2 * (x - θ.re) * θ.im / ((x - θ.re) ^ 2 + θ.im ^ 2) := by
  have hns : Complex.normSq ((x : ℂ) - starRingEnd ℂ (θ : ℂ)) = (x - θ.re) ^ 2 + θ.im ^ 2 := by
    simp [Complex.normSq_apply, sq]
  rw [cayleyKernelIm_apply, cayleyKernel_apply, Complex.div_im, hns]
  simp only [Complex.sub_re, Complex.sub_im, Complex.conj_re, Complex.conj_im,
    Complex.ofReal_re, Complex.ofReal_im, UpperHalfPlane.coe_re, UpperHalfPlane.coe_im,
    sub_neg_eq_add, zero_sub]
  ring

private theorem arcones_no_equality_at_I {θ : ℍ} (hθ : θ ≠ UpperHalfPlane.I) (a b c : ℝ) :
    ¬(∀ x : ℝ,
      cauchyUHPPDFReal UpperHalfPlane.I x =
        cauchyUHPPDFReal θ x *
          Real.exp (a * cayleyKernelRe x UpperHalfPlane.I +
            b * cayleyKernelIm x UpperHalfPlane.I - c)) := by
  intro hall
  let μ : ℝ := θ.re
  let σ : ℝ := θ.im
  have hσ : 0 < σ := θ.im_pos
  have hrat : ∀ x : ℝ,
      ((x - μ) ^ 2 + σ ^ 2) / (σ * (x ^ 2 + 1)) =
        Real.exp (-c) *
          Real.exp (a * ((x ^ 2 - 1) / (x ^ 2 + 1)) + b * (-2 * x / (x ^ 2 + 1))) := by
    intro x
    have hx := hall x
    rw [cayleyKernelRe_eq, cayleyKernelIm_eq, cauchyUHPPDFReal_apply,
      cauchyUHPPDFReal_apply] at hx
    simp only [UpperHalfPlane.I_re, UpperHalfPlane.I_im, sub_zero, one_pow, mul_one] at hx
    have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'
    have hx1 : x ^ 2 + 1 ≠ 0 := by positivity
    have hxθ : (x - μ) ^ 2 + σ ^ 2 ≠ 0 := by positivity
    have hexp :
        Real.exp (a * ((x ^ 2 - 1) / (x ^ 2 + 1)) + b * (-2 * x / (x ^ 2 + 1)) - c) =
          Real.exp (-c) *
            Real.exp (a * ((x ^ 2 - 1) / (x ^ 2 + 1)) + b * (-2 * x / (x ^ 2 + 1))) := by
      rw [← Real.exp_add]; congr 1; ring
    change Real.pi⁻¹ * (x ^ 2 + 1)⁻¹ =
      Real.pi⁻¹ * σ * ((x - μ) ^ 2 + σ ^ 2)⁻¹ * _ at hx
    rw [hexp] at hx
    field_simp [hpi, hx1, hxθ, hσ.ne'] at hx ⊢
    linear_combination hx
  let K : ℝ := Real.exp (-c)
  let t : ℝ := Real.exp a
  let S : ℝ := μ ^ 2 + σ ^ 2
  have hS : 0 < S := by positivity
  have hquad : ∀ u : ℝ, 0 ≤ u →
      ((u + S) ^ 2 - 4 * u * μ ^ 2) =
        σ ^ 2 * K ^ 2 * (u + 1) ^ 2 * Real.exp (2 * a * ((u - 1) / (u + 1))) := by
    intro u hu
    let x : ℝ := Real.sqrt u
    have hx2 : x ^ 2 = u := Real.sq_sqrt hu
    have hmul := congrArg₂ (· * ·) (hrat x) (hrat (-x))
    have hlhs :
        (((x - μ) ^ 2 + σ ^ 2) / (σ * (x ^ 2 + 1))) *
          (((-x - μ) ^ 2 + σ ^ 2) / (σ * ((-x) ^ 2 + 1))) =
          ((u + S) ^ 2 - 4 * u * μ ^ 2) / (σ ^ 2 * (u + 1) ^ 2) := by
      dsimp [S]
      rw [show (-x) ^ 2 = x ^ 2 by ring, div_mul_div_comm]
      have hnum : ((x - μ) ^ 2 + σ ^ 2) * ((-x - μ) ^ 2 + σ ^ 2) =
          (x ^ 2 + (μ ^ 2 + σ ^ 2)) ^ 2 - 4 * x ^ 2 * μ ^ 2 := by ring
      have hden : (σ * (x ^ 2 + 1)) * (σ * (x ^ 2 + 1)) = σ ^ 2 * (x ^ 2 + 1) ^ 2 := by ring
      rw [hnum, hden, hx2]
    have hrhs :
        (K * Real.exp (a * ((x ^ 2 - 1) / (x ^ 2 + 1)) + b * (-2 * x / (x ^ 2 + 1)))) *
          (K * Real.exp (a * (((-x) ^ 2 - 1) / ((-x) ^ 2 + 1)) +
            b * (-2 * (-x) / ((-x) ^ 2 + 1)))) =
          K ^ 2 * Real.exp (2 * a * ((u - 1) / (u + 1))) := by
      have hsum :
          (a * ((x ^ 2 - 1) / (x ^ 2 + 1)) + b * (-2 * x / (x ^ 2 + 1))) +
            (a * (((-x) ^ 2 - 1) / ((-x) ^ 2 + 1)) + b * (-2 * (-x) / ((-x) ^ 2 + 1))) =
            2 * a * ((u - 1) / (u + 1)) := by
        rw [show (-x) ^ 2 = x ^ 2 by ring, hx2]; ring
      rw [mul_mul_mul_comm, ← sq, ← Real.exp_add, hsum]
    change (((x - μ) ^ 2 + σ ^ 2) / (σ * (x ^ 2 + 1))) *
        (((-x - μ) ^ 2 + σ ^ 2) / (σ * ((-x) ^ 2 + 1))) =
      (K * Real.exp _) * (K * Real.exp _) at hmul
    rw [hlhs, hrhs] at hmul
    have hden_pos : σ ^ 2 * (u + 1) ^ 2 ≠ 0 := by positivity
    rw [div_eq_iff hden_pos] at hmul
    linear_combination hmul
  have q0 := hquad 0 le_rfl
  have qm := hquad (1 / 3) (by norm_num)
  have q1 := hquad 1 (by norm_num)
  have qp := hquad 3 (by norm_num)
  clear hall hrat hquad
  have he0 : Real.exp (2 * a * (((0 : ℝ) - 1) / (0 + 1))) * t ^ 2 = 1 := by
    dsimp [t]; rw [← Real.exp_nat_mul, ← Real.exp_add]
    rw [show 2 * a * (((0 : ℝ) - 1) / (0 + 1)) + (2 : ℕ) * a = 0 by push_cast; ring,
      Real.exp_zero]
  have hem : Real.exp (2 * a * (((1 / 3 : ℝ) - 1) / (1 / 3 + 1))) * t = 1 := by
    dsimp [t]; rw [← Real.exp_add]
    rw [show 2 * a * (((1 / 3 : ℝ) - 1) / (1 / 3 + 1)) + a = 0 by ring, Real.exp_zero]
  have he1 : Real.exp (2 * a * (((1 : ℝ) - 1) / (1 + 1))) = 1 := by
    rw [show 2 * a * (((1 : ℝ) - 1) / (1 + 1)) = 0 by ring, Real.exp_zero]
  have hep : Real.exp (2 * a * (((3 : ℝ) - 1) / (3 + 1))) = t := by dsimp [t]; congr 1; ring
  have hSK : σ ^ 2 * K ^ 2 = S ^ 2 * t ^ 2 := by
    linear_combination -(t ^ 2) * q0 - σ ^ 2 * K ^ 2 * he0
  have eq_m : (1 + 3 * S) ^ 2 - 12 * μ ^ 2 = 16 * S ^ 2 * t := by
    have qm' : (1 / 3 + S) ^ 2 - 4 * (1 / 3) * μ ^ 2 =
        S ^ 2 * t ^ 2 * (1 / 3 + 1) ^ 2 *
          Real.exp (2 * a * (((1 / 3 : ℝ) - 1) / (1 / 3 + 1))) := by
      have qm0 : (1 / 3 + S) ^ 2 - 4 * (1 / 3) * μ ^ 2 = (σ ^ 2 * K ^ 2) * (1 / 3 + 1) ^ 2 *
          Real.exp (2 * a * (((1 / 3 : ℝ) - 1) / (1 / 3 + 1))) := by linear_combination qm
      rwa [hSK] at qm0
    linear_combination 9 * qm' + 16 * S ^ 2 * t * hem
  have eq_0 : 4 * (1 + S) ^ 2 - 16 * μ ^ 2 = 16 * S ^ 2 * t ^ 2 := by
    rw [he1] at q1
    have q1' : (1 + S) ^ 2 - 4 * μ ^ 2 = (σ ^ 2 * K ^ 2) * 4 := by linear_combination q1
    rw [hSK] at q1'; linear_combination 4 * q1'
  have eq_p : (3 + S) ^ 2 - 12 * μ ^ 2 = 16 * S ^ 2 * t ^ 3 := by
    rw [hep] at qp
    have qp' : (3 + S) ^ 2 - 12 * μ ^ 2 = (σ ^ 2 * K ^ 2) * 16 * t := by linear_combination qp
    rw [hSK] at qp'; linear_combination qp'
  have hcube : S ^ 2 * (t - 1) ^ 3 = 0 := by
    linear_combination -(1 / 16) * eq_p + (3 / 16) * eq_0 - (3 / 16) * eq_m
  have ht1 : t = 1 := by
    have hpow : (t - 1) ^ 3 = 0 := (mul_eq_zero.mp hcube).resolve_left (pow_ne_zero 2 hS.ne')
    linarith only [(pow_eq_zero_iff (by norm_num)).mp hpow]
  have hS1 : S = 1 := by
    rw [ht1] at eq_p eq_m
    have hS2 : S ^ 2 = 1 := by linarith only [eq_p, eq_m]
    nlinarith only [hS2, hS]
  have hμ0 : μ = 0 := by
    rw [ht1, hS1] at eq_0
    exact (pow_eq_zero_iff (by norm_num)).mp (show μ ^ 2 = 0 by linarith only [eq_0])
  have hσ1 : σ = 1 := by
    change μ ^ 2 + σ ^ 2 = 1 at hS1
    rw [hμ0] at hS1
    nlinarith only [hS1, hσ]
  apply hθ
  ext
  simp [Complex.ext_iff, μ, σ, hμ0, hσ1]

private theorem arcones_coercive_at_I (θ : ℍ) :
    ∃ R₀ : ℝ, 0 ≤ R₀ ∧ ∀ a b : ℝ, R₀ ≤ max |a| |b| →
      1 ≤ ∫ x : ℝ, Real.exp (a * cayleyKernelRe x UpperHalfPlane.I +
        b * cayleyKernelIm x UpperHalfPlane.I) ∂cauchyUHP θ := by
  obtain ⟨x₀, _, hx₀_min⟩ :=
    isCompact_Icc.exists_isMinOn (⟨0, by norm_num⟩ : (Icc (-5 : ℝ) 5).Nonempty)
      (continuous_cauchyUHPPDFReal θ).continuousOn
  let p₀ : ℝ := cauchyUHPPDFReal θ x₀
  have hp₀ : 0 < p₀ := cauchyUHPPDFReal_pos θ x₀
  let R₀ : ℝ := 4 * max 0 (-Real.log (p₀ / 2))
  refine ⟨R₀, by positivity, fun a b hR ↦ ?_⟩
  let M : ℝ := max |a| |b|
  have hsub_int : ∀ u v : ℝ, -5 ≤ u → v ≤ 5 → u + 1 / 2 ≤ v →
      (∀ x ∈ Icc u v, M / 4 * (x ^ 2 + 1) ≤ a * (x ^ 2 - 1) + b * (-2 * x)) →
      (p₀ / 2) * Real.exp (M / 4) ≤
        ∫ x : ℝ, Real.exp (a * cayleyKernelRe x UpperHalfPlane.I +
          b * cayleyKernelIm x UpperHalfPlane.I) ∂cauchyUHP θ := by
    intro u v hu hv huv hlow
    have hle_iv : u ≤ v := by linarith only [huv]
    have hint_g := integrable_exp_arconesLin θ UpperHalfPlane.I a b
    rw [cauchyUHP_def, TauCeti.Probability.integral_cauchyMeasure_eq _ (cauchyScale_ne_zero θ)]
    have hint_prod : Integrable (fun x : ℝ ↦ cauchyUHPPDFReal θ x *
        Real.exp (a * cayleyKernelRe x UpperHalfPlane.I +
          b * cayleyKernelIm x UpperHalfPlane.I)) volume := by
      rw [cauchyUHP_def,
        TauCeti.Probability.integrable_cauchyMeasure_iff _ (cauchyScale_ne_zero θ)] at hint_g
      simpa [cauchyUHPPDFReal_def, smul_eq_mul] using hint_g
    have hset_le :
        ∫ x in Icc u v, cauchyUHPPDFReal θ x *
          Real.exp (a * cayleyKernelRe x UpperHalfPlane.I +
            b * cayleyKernelIm x UpperHalfPlane.I) ≤
        ∫ x : ℝ, ProbabilityTheory.cauchyPDFReal θ.re (cauchyScale θ) x •
          Real.exp (a * cayleyKernelRe x UpperHalfPlane.I +
            b * cayleyKernelIm x UpperHalfPlane.I) := by
      simp only [← cauchyUHPPDFReal_def, smul_eq_mul]
      exact setIntegral_le_integral hint_prod
        (Filter.Eventually.of_forall fun x ↦
          mul_nonneg (cauchyUHPPDFReal_nonneg θ x) (Real.exp_pos _).le)
    have hconst_le :
        ∫ _x in Icc u v, p₀ * Real.exp (M / 4) ≤
          ∫ x in Icc u v, cauchyUHPPDFReal θ x *
            Real.exp (a * cayleyKernelRe x UpperHalfPlane.I +
              b * cayleyKernelIm x UpperHalfPlane.I) := by
      refine setIntegral_mono_on (integrableOn_const (by simp)) hint_prod.integrableOn
        measurableSet_Icc fun x hx ↦ ?_
      have hx5 : x ∈ Icc (-5 : ℝ) 5 := ⟨by linarith only [hu, hx.1], by linarith only [hv, hx.2]⟩
      have hlow' : M / 4 ≤
          a * cayleyKernelRe x UpperHalfPlane.I + b * cayleyKernelIm x UpperHalfPlane.I := by
        rw [cayleyKernelRe_eq, cayleyKernelIm_eq]
        simp only [UpperHalfPlane.I_re, UpperHalfPlane.I_im, sub_zero, one_pow, mul_one]
        have hx2 : 0 < x ^ 2 + 1 := by positivity
        rw [← sub_nonneg]
        have hrat_eq :
            a * ((x ^ 2 - 1) / (x ^ 2 + 1)) + b * (-2 * x / (x ^ 2 + 1)) - M / 4 =
              (a * (x ^ 2 - 1) + b * (-2 * x) - M / 4 * (x ^ 2 + 1)) / (x ^ 2 + 1) := by
          field_simp [hx2.ne']
        rw [hrat_eq]
        exact div_nonneg (sub_nonneg.mpr (hlow x hx)) hx2.le
      exact mul_le_mul (hx₀_min hx5) (Real.exp_le_exp.mpr hlow')
        (Real.exp_pos _).le (cauchyUHPPDFReal_nonneg θ x)
    have hval : ∫ _x in Icc u v, p₀ * Real.exp (M / 4) = (v - u) * (p₀ * Real.exp (M / 4)) := by
      simp [Real.volume_real_Icc_of_le hle_iv]
    have hlen : (p₀ / 2) * Real.exp (M / 4) ≤ (v - u) * (p₀ * Real.exp (M / 4)) := by
      have h12 : (1 / 2 : ℝ) ≤ v - u := by linarith only [huv]
      have hpos : 0 ≤ p₀ * Real.exp (M / 4) := mul_nonneg hp₀.le (Real.exp_pos _).le
      nlinarith only [h12, hpos]
    linarith only [hset_le, hconst_le, hval, hlen]
  have hexp_ge : 1 ≤ (p₀ / 2) * Real.exp (M / 4) := by
    have hlog : -Real.log (p₀ / 2) ≤ M / 4 := by
      have h1 : 4 * (-Real.log (p₀ / 2)) ≤ R₀ :=
        mul_le_mul_of_nonneg_left (le_max_right 0 _) (by norm_num)
      linarith only [h1, hR]
    have hp2 : 0 < p₀ / 2 := half_pos hp₀
    calc
      (1 : ℝ) = (p₀ / 2) * Real.exp (-Real.log (p₀ / 2)) := by
        rw [Real.exp_neg, Real.exp_log hp2, mul_inv_cancel₀ hp2.ne']
      _ ≤ (p₀ / 2) * Real.exp (M / 4) :=
        mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hlog) hp2.le
  suffices h : (p₀ / 2) * Real.exp (M / 4) ≤
      ∫ x : ℝ, Real.exp (a * cayleyKernelRe x UpperHalfPlane.I +
        b * cayleyKernelIm x UpperHalfPlane.I) ∂cauchyUHP θ by
    linarith only [hexp_ge, h]
  rcases le_total |b| |a| with hab | hba
  · have hM_eq : M = |a| := max_eq_left hab
    rcases le_total 0 a with ha0 | ha0
    · apply hsub_int 4 5 (by norm_num) (by norm_num) (by norm_num)
      intro x hx
      rw [abs_of_nonneg ha0] at hM_eq hab
      obtain ⟨_, hb2⟩ := abs_le.mp hab
      rw [hM_eq]
      have hx1 : 3 / 4 * (x ^ 2 + 1) ≤ x ^ 2 - 1 := by nlinarith only [hx.1]
      have hx2 : 2 * x ≤ 1 / 2 * (x ^ 2 + 1) := by nlinarith only [hx.1]
      have hterm1 : 3 / 4 * a * (x ^ 2 + 1) ≤ a * (x ^ 2 - 1) := by nlinarith only [ha0, hx1]
      have hterm2 : -(1 / 2 * a * (x ^ 2 + 1)) ≤ b * (-2 * x) := by
        nlinarith only [ha0, hb2, hx.1, hx2]
      linarith only [hterm1, hterm2]
    · apply hsub_int (-1 / 4) (1 / 4) (by norm_num) (by norm_num) (by norm_num)
      intro x hx
      rw [abs_of_nonpos ha0] at hM_eq hab
      obtain ⟨hb1, hb2⟩ := abs_le.mp hab
      rw [hM_eq]
      have hx1 : 3 / 4 * (x ^ 2 + 1) ≤ 1 - x ^ 2 := by nlinarith only [hx.1, hx.2]
      have hterm1 : 3 / 4 * (-a) * (x ^ 2 + 1) ≤ a * (x ^ 2 - 1) := by nlinarith only [ha0, hx1]
      have hterm2 : -(1 / 2 * (-a) * (x ^ 2 + 1)) ≤ b * (-2 * x) := by
        rcases le_total 0 x with hx0 | hx0
        · have h2x : 2 * x ≤ 1 / 2 * (x ^ 2 + 1) := by nlinarith only [hx.2]
          nlinarith only [ha0, hb2, hx0, h2x]
        · have h2x : -2 * x ≤ 1 / 2 * (x ^ 2 + 1) := by nlinarith only [hx.1]
          nlinarith only [ha0, hb1, hx0, h2x]
      linarith only [hterm1, hterm2]
  · have hM_eq : M = |b| := max_eq_right hba
    rcases le_total 0 b with hb0 | hb0
    · apply hsub_int (-3 / 2) (-2 / 3) (by norm_num) (by norm_num) (by norm_num)
      intro x hx
      rw [abs_of_nonneg hb0] at hM_eq hba
      obtain ⟨ha1, ha2⟩ := abs_le.mp hba
      rw [hM_eq]
      have hx1 : 3 / 4 * (x ^ 2 + 1) ≤ -2 * x := by nlinarith only [hx.1, hx.2]
      have hx2 : -(1 / 2 * (x ^ 2 + 1)) ≤ x ^ 2 - 1 := by nlinarith only [hx.2]
      have hx3 : x ^ 2 - 1 ≤ 1 / 2 * (x ^ 2 + 1) := by nlinarith only [hx.1, hx.2]
      have hterm1 : 3 / 4 * b * (x ^ 2 + 1) ≤ b * (-2 * x) := by nlinarith only [hb0, hx1]
      have hterm2 : -(1 / 2 * b * (x ^ 2 + 1)) ≤ a * (x ^ 2 - 1) := by
        rcases le_total 0 a with ha0 | ha0
        · nlinarith only [hb0, ha0, ha2, hx2]
        · nlinarith only [hb0, ha0, ha1, hx3]
      linarith only [hterm1, hterm2]
    · apply hsub_int (2 / 3) (3 / 2) (by norm_num) (by norm_num) (by norm_num)
      intro x hx
      rw [abs_of_nonpos hb0] at hM_eq hba
      obtain ⟨ha1, ha2⟩ := abs_le.mp hba
      rw [hM_eq]
      have hx1 : 3 / 4 * (x ^ 2 + 1) ≤ 2 * x := by nlinarith only [hx.1, hx.2]
      have hx2 : -(1 / 2 * (x ^ 2 + 1)) ≤ x ^ 2 - 1 := by nlinarith only [hx.1]
      have hx3 : x ^ 2 - 1 ≤ 1 / 2 * (x ^ 2 + 1) := by nlinarith only [hx.1, hx.2]
      have hterm1 : 3 / 4 * (-b) * (x ^ 2 + 1) ≤ b * (-2 * x) := by nlinarith only [hb0, hx1]
      have hterm2 : -(1 / 2 * (-b) * (x ^ 2 + 1)) ≤ a * (x ^ 2 - 1) := by
        rcases le_total 0 a with ha0 | ha0
        · nlinarith only [hb0, ha0, ha2, hx2]
        · nlinarith only [hb0, ha0, ha1, hx3]
      linarith only [hterm1, hterm2]

private theorem arconesRate_lt_klDiv_at_I {θ : ℍ} (hθ : θ ≠ UpperHalfPlane.I) :
    arconesRate θ UpperHalfPlane.I <
      InformationTheory.klDiv (cauchyUHP UpperHalfPlane.I) (cauchyUHP θ) := by
  let K : ℝ := Real.log (1 + ‖(θ : ℂ) - (UpperHalfPlane.I : ℂ)‖ ^ 2 /
    (4 * θ.im * UpperHalfPlane.I.im))
  have hkl : InformationTheory.klDiv (cauchyUHP UpperHalfPlane.I) (cauchyUHP θ) =
      ENNReal.ofReal K := klDiv_cauchyUHP UpperHalfPlane.I θ
  have hK_pos : 0 < K := by
    dsimp [K]
    have hne : (θ : ℂ) - (UpperHalfPlane.I : ℂ) ≠ 0 :=
      sub_ne_zero.mpr (mt UpperHalfPlane.ext hθ)
    have hsq : 0 < ‖(θ : ℂ) - (UpperHalfPlane.I : ℂ)‖ ^ 2 :=
      sq_pos_of_pos (norm_pos_iff.mpr hne)
    have hden : 0 < 4 * θ.im * UpperHalfPlane.I.im :=
      mul_pos (mul_pos (by norm_num) θ.im_pos) UpperHalfPlane.I.im_pos
    exact Real.log_pos (lt_add_of_pos_right 1 (div_pos hsq hden))
  have hkl_fin : InformationTheory.klDiv (cauchyUHP UpperHalfPlane.I) (cauchyUHP θ) ≠ ∞ := by
    rw [hkl]; exact ENNReal.ofReal_ne_top
  have hkl_toReal :
      (InformationTheory.klDiv (cauchyUHP UpperHalfPlane.I) (cauchyUHP θ)).toReal = K := by
    rw [hkl, ENNReal.toReal_ofReal hK_pos.le]
  let Z : ℝ × ℝ → ℝ := fun p ↦
    ∫ x : ℝ, Real.exp (p.1 * cayleyKernelRe x UpperHalfPlane.I +
      p.2 * cayleyKernelIm x UpperHalfPlane.I) ∂cauchyUHP θ
  have hZ_pos : ∀ p : ℝ × ℝ, 0 < Z p := by
    intro p
    have hlow : ∀ x : ℝ, Real.exp (-(|p.1| + |p.2|)) ≤
        Real.exp (p.1 * cayleyKernelRe x UpperHalfPlane.I +
          p.2 * cayleyKernelIm x UpperHalfPlane.I) := fun x ↦ by
      refine Real.exp_le_exp.mpr ?_
      have h1 := neg_abs_le (p.1 * cayleyKernelRe x UpperHalfPlane.I +
        p.2 * cayleyKernelIm x UpperHalfPlane.I)
      have h2 := abs_arconesLin_le x UpperHalfPlane.I p.1 p.2
      linarith only [h1, h2]
    have hmono := integral_mono (integrable_const _)
      (integrable_exp_arconesLin θ UpperHalfPlane.I p.1 p.2) hlow
    simp only [integral_const, probReal_univ, one_smul] at hmono
    exact (Real.exp_pos _).trans_le hmono
  let Φ : ℝ × ℝ → ℝ := fun p ↦ -Real.log (Z p)
  have hΦ_lt : ∀ p : ℝ × ℝ, Φ p < K := by
    intro p
    have hle_enn : ENNReal.ofReal (Φ p) ≤ ENNReal.ofReal K := by
      rw [← hkl]
      have hdv := TauCeti.ofReal_integral_sub_log_integral_exp_le_klDiv
        (μ := cauchyUHP UpperHalfPlane.I) (ν := cauchyUHP θ)
        (integrable_arconesLin UpperHalfPlane.I UpperHalfPlane.I p.1 p.2)
        (integrable_exp_arconesLin θ UpperHalfPlane.I p.1 p.2)
      rwa [integral_arconesLin_self_eq_zero UpperHalfPlane.I p.1 p.2, zero_sub] at hdv
    refine lt_of_le_of_ne ((ENNReal.ofReal_le_ofReal_iff hK_pos.le).mp hle_enn) fun heq ↦ ?_
    let c : ℝ := Real.log (Z p)
    let g : ℝ → ℝ := fun x ↦
      p.1 * cayleyKernelRe x UpperHalfPlane.I + p.2 * cayleyKernelIm x UpperHalfPlane.I - c
    have hg_cont : Continuous g := (continuous_arconesLin UpperHalfPlane.I p.1 p.2).sub
      continuous_const
    have hg_int : Integrable g (cauchyUHP UpperHalfPlane.I) :=
      (integrable_arconesLin UpperHalfPlane.I UpperHalfPlane.I p.1 p.2).sub (integrable_const c)
    have heg_eq : (fun x : ℝ ↦ Real.exp (g x)) =
        fun x ↦ Real.exp (p.1 * cayleyKernelRe x UpperHalfPlane.I +
          p.2 * cayleyKernelIm x UpperHalfPlane.I) / Z p := by
      ext x; dsimp [g, c]; rw [Real.exp_sub, Real.exp_log (hZ_pos p)]
    have heg_int : Integrable (univ.indicator fun x ↦ Real.exp (g x)) (cauchyUHP θ) := by
      rw [indicator_univ, heg_eq]
      exact (integrable_exp_arconesLin θ UpperHalfPlane.I p.1 p.2).div_const (Z p)
    have hint_diff :
        ∫ x, g x ∂cauchyUHP UpperHalfPlane.I -
          ∫ x, (univ.indicator (fun x ↦ Real.exp (g x)) x - 1) ∂cauchyUHP θ =
          (InformationTheory.klDiv (cauchyUHP UpperHalfPlane.I) (cauchyUHP θ)).toReal := by
      rw [indicator_univ, integral_sub
        (integrable_arconesLin UpperHalfPlane.I UpperHalfPlane.I p.1 p.2) (integrable_const c),
        integral_arconesLin_self_eq_zero, integral_const, probReal_univ, one_smul,
        integral_sub (by rwa [indicator_univ] at heg_int) (integrable_const 1),
        heg_eq, integral_div]
      change 0 - c - (Z p / Z p - ∫ _ : ℝ, (1 : ℝ) ∂cauchyUHP θ) = _
      rw [div_self (hZ_pos p).ne', integral_const, probReal_univ, one_smul, sub_self,
        sub_zero, zero_sub, hkl_toReal]
      exact heq
    have hmeas_eq := (TauCeti.integral_sub_integral_indicator_exp_sub_one_eq_toReal_klDiv_iff
      (Filter.Eventually.of_forall fun _ ↦ mem_univ _) hg_int heg_int hkl_fin).mp hint_diff
    rw [indicator_univ] at hmeas_eq
    have hwd_lhs : cauchyUHP UpperHalfPlane.I =
        volume.withDensity (fun x ↦ ENNReal.ofReal (cauchyUHPPDFReal UpperHalfPlane.I x)) := by
      rw [cauchyUHP_eq_withDensity]
      exact withDensity_congr_ae (Filter.Eventually.of_forall fun x ↦ cauchyUHPPDF_apply _ x)
    have hwd_rhs : (cauchyUHP θ).withDensity (fun x ↦ ENNReal.ofReal (Real.exp (g x))) =
        volume.withDensity
          (fun x ↦ ENNReal.ofReal (cauchyUHPPDFReal θ x * Real.exp (g x))) := by
      rw [cauchyUHP_eq_withDensity]
      have hm1 : Measurable (cauchyUHPPDF θ) := by
        rw [cauchyUHPPDF_def]; exact ProbabilityTheory.measurable_cauchyPDF _ _
      have hm2 : Measurable (fun x ↦ ENNReal.ofReal (Real.exp (g x))) :=
        (Real.continuous_exp.comp hg_cont).measurable.ennreal_ofReal
      rw [← withDensity_mul volume hm1 hm2]
      refine withDensity_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
      rw [Pi.mul_apply, cauchyUHPPDF_apply,
        ← ENNReal.ofReal_mul (cauchyUHPPDFReal_nonneg θ x)]
    rw [hwd_lhs, hwd_rhs] at hmeas_eq
    have hpt_eq : ∀ x : ℝ, cauchyUHPPDFReal UpperHalfPlane.I x =
        cauchyUHPPDFReal θ x * Real.exp (g x) :=
      congrFun <| MeasureTheory.continuous_eq_of_withDensity_ofReal_eq
        (continuous_cauchyUHPPDFReal UpperHalfPlane.I)
        ((continuous_cauchyUHPPDFReal θ).mul (Real.continuous_exp.comp hg_cont))
        (fun x ↦ cauchyUHPPDFReal_nonneg _ x)
        (fun x ↦ mul_nonneg (cauchyUHPPDFReal_nonneg θ x) (Real.exp_pos _).le)
        hmeas_eq
    exact arcones_no_equality_at_I hθ p.1 p.2 c hpt_eq
  obtain ⟨R₀, hR₀, hcoerc⟩ := arcones_coercive_at_I θ
  let B : Set (ℝ × ℝ) := Metric.closedBall 0 R₀
  have hZ_cont : ContinuousOn Z B := by
    rw [continuousOn_iff_continuous_domRestrict]
    refine MeasureTheory.continuous_of_dominated
      (bound := fun _ : ℝ ↦ Real.exp (2 * R₀))
      (fun q ↦ (integrable_exp_arconesLin θ UpperHalfPlane.I q.1.1 q.1.2).aestronglyMeasurable)
      (fun q ↦ ?_) (integrable_const _) ?_
    · have hq : dist q.1 0 ≤ R₀ := Metric.mem_closedBall.mp q.2
      rw [Prod.dist_eq] at hq
      simp only [Prod.fst_zero, Prod.snd_zero, Real.dist_0_eq_abs] at hq
      have hq1 : |q.1.1| ≤ R₀ := (le_max_left _ _).trans hq
      have hq2 : |q.1.2| ≤ R₀ := (le_max_right _ _).trans hq
      refine Filter.Eventually.of_forall fun x ↦ ?_
      rw [Real.norm_of_nonneg (Real.exp_pos _).le]
      have hle1 := (le_abs_self _).trans (abs_arconesLin_le x UpperHalfPlane.I q.1.1 q.1.2)
      exact Real.exp_le_exp.mpr (by linarith only [hle1, hq1, hq2])
    · refine Filter.Eventually.of_forall fun x ↦ ?_
      exact Real.continuous_exp.comp
        ((continuous_fst.comp continuous_subtype_val |>.mul continuous_const).add
          (continuous_snd.comp continuous_subtype_val |>.mul continuous_const))
  have hΦ_cont : ContinuousOn Φ B :=
    (ContinuousOn.log hZ_cont fun p _ ↦ (hZ_pos p).ne').neg
  obtain ⟨p_max, _, hp_max⟩ :=
    (isCompact_closedBall (0 : ℝ × ℝ) R₀).exists_isMaxOn ⟨0, Metric.mem_closedBall_self hR₀⟩
      hΦ_cont
  let M_sup : ℝ := max 0 (Φ p_max)
  have hM_lt : M_sup < K := max_lt hK_pos (hΦ_lt p_max)
  have hM_nn : 0 ≤ M_sup := le_max_left 0 _
  have hall_le : ∀ a b : ℝ, Φ (a, b) ≤ M_sup := by
    intro a b
    by_cases hmem : (a, b) ∈ B
    · exact (hp_max hmem).trans (le_max_right 0 _)
    · have hgt : R₀ < max |a| |b| := by
        rw [Metric.mem_closedBall, Prod.dist_eq, not_le] at hmem
        simpa [Real.dist_0_eq_abs] using hmem
      have hΦ0 : Φ (a, b) ≤ 0 := by
        dsimp [Φ]; linarith [Real.log_nonneg (hcoerc a b hgt.le)]
      exact hΦ0.trans hM_nn
  have hle_sup : arconesRate θ UpperHalfPlane.I ≤ ENNReal.ofReal M_sup := by
    rw [arconesRate_def]
    exact iSup₂_le fun a b ↦ ENNReal.ofReal_le_ofReal (hall_le a b)
  rw [hkl]
  exact hle_sup.trans_lt (ENNReal.ofReal_lt_ofReal_iff hK_pos |>.mpr hM_lt)

/-- For distinct parameters `γ ≠ θ` in `ℍ`, the Arcones MGF rate `arconesRate θ γ` is strictly
smaller than the Kullback-Leibler divergence `klDiv (cauchyUHP γ) (cauchyUHP θ)`. -/
theorem arconesRate_lt_klDiv_of_ne (θ : ℍ) {γ : ℍ} (hγ : γ ≠ θ) :
    arconesRate θ γ < InformationTheory.klDiv (cauchyUHP γ) (cauchyUHP θ) := by
  let A : Matrix.SpecialLinearGroup (Fin 2) ℝ := (γ.toSL2R)⁻¹
  have hAγ : A • γ = UpperHalfPlane.I := by
    dsimp [A]
    have h := congrArg ((γ.toSL2R)⁻¹ • ·) (UpperHalfPlane.toSL2R_smul_I γ).symm
    rwa [inv_smul_smul] at h
  have hAθ_ne : A • θ ≠ UpperHalfPlane.I := by
    intro heq
    apply hγ
    calc
      γ = A⁻¹ • UpperHalfPlane.I := by rw [← hAγ, inv_smul_smul]
      _ = A⁻¹ • (A • θ) := by rw [heq]
      _ = θ := inv_smul_smul A θ
  rw [← arconesRate_smul A θ γ, ← klDiv_cauchyUHP_smul A γ θ, hAγ]
  exact arconesRate_lt_klDiv_at_I hAθ_ne

end Papers.arxiv_2104_06112

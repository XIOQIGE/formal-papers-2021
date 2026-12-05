module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Philipp Grohs, Lukas Liehr, "Stable Gabor
   phase retrieval in Gaussian shift-invariant spaces via biorthogonality", arXiv:2109.02494v4,
   https://arxiv.org/abs/2109.02494, DOI: https://doi.org/10.1007/s00365-023-09629-1. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2109_02494.DualGenerator

import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.Analysis.SpecialFunctions.Gaussian.PoissonSummation
import Papers.arxiv_2109_02494.ExplicitDecay
import Papers.arxiv_2109_02494.ThetaReciprocal

/-!
# Gaussian Shift-Invariant Riesz Bases, Explicit Dual Generators, and Biorthogonal Expansions

Formalization of Section 2.2 (`cor:gaussian_sispace`, `prop:V_2_V_inf`), Appendix B, and the
tensor-Gaussian Riesz basis and dual generator (`cor:tensor_stability`, **Corollary 3.7**, and
`eq:Lambda`, **Equation (22)**) of Grohs–Liehr (*Constr. Approx.* 59 (2024), 61–111,
`arXiv:2109.02494v4`).

## Main declarations
`integrable_gaussianPhi`, `memLp_two_gaussianPhi`, `fourierTransform_gaussianPhi`,
`phiPeriodization_gaussianPhi`, `psiPeriodization_gaussianPhi`, `gaussianRieszLowerBound`,
`gaussianRieszUpperBound`, `cor_gaussian_sispace_rieszBasis`, `dualGaussianPhi_memLp_two`,
`dualGaussianPhi_toLp_eq_dualGeneratorLp`, `dualGaussianPhi_eq_tsum`,
`dualGaussianPhi_im_eq_zero`, `dualTensorGaussian_im_eq_zero`, `gaussianPhi_mul_shift`,
`tensorProd_gaussianPhi`, `tensorGaussianRieszLowerBound`, `tensorGaussianRieszUpperBound`,
`isRieszBasis_tensorProd_gaussianPhi`, `dualTensorGaussian_toLp_eq_dualGeneratorLp`,
`prop_V_2_V_inf`, `hasSum_biorthogonal_gaussianPhi_of_inShiftSpace`,
`hasSum_biorthogonal_tensorProd_gaussianPhi`.

## Source correspondence
Section 2.2 (`subsection:gaussian_generators`: **Corollary 2.4** `cor:gaussian_sispace`,
**Proposition 2.5** `prop:V_2_V_inf`), Section 3.1 (**Equation (22)** `eq:Lambda`),
Section 3.2 (**Corollary 3.7** `cor:tensor_stability`), and Section 5.2 (`appendix:B`).
-/

@[expose] public section

noncomputable section

open MeasureTheory Complex Filter Set InnerProductSpace
open scoped ENNReal FourierTransform ComplexConjugate Real Topology

namespace Papers.arxiv_2109_02494

/-! ### 1. Gaussian Window Integrability, Fourier Transform, and Periodizations -/

/-- Continuity of the centered Gaussian window `gaussianPhi σ`. -/
theorem continuous_gaussianPhi (σ : ℝ) : Continuous (gaussianPhi σ) := by
  rw [funext (gaussianPhi_def σ)]; fun_prop

/-- Lebesgue integrability of `gaussianPhi σ` for `σ > 0`. -/
theorem integrable_gaussianPhi {σ : ℝ} (hσ : 0 < σ) : Integrable (gaussianPhi σ) volume := by
  have heq : gaussianPhi σ = fun t : ℝ ↦ ((Real.exp (-(1 / (2 * σ ^ 2)) * t ^ 2) : ℝ) : ℂ) := by
    funext t; rw [gaussianPhi_apply]; congr 2; ring
  rw [heq]; exact (integrable_exp_neg_mul_sq (by positivity)).ofReal

/-- Square-integrability of `gaussianPhi σ` for `σ > 0`. -/
theorem memLp_two_gaussianPhi {σ : ℝ} (hσ : 0 < σ) : MemLp (gaussianPhi σ) 2 volume := by
  refine (memLp_two_iff_integrable_sq_norm (continuous_gaussianPhi σ).aestronglyMeasurable).2 ?_
  have heq : (fun t : ℝ ↦ ‖gaussianPhi σ t‖ ^ 2) =
      fun t : ℝ ↦ Real.exp (-(1 / σ ^ 2) * t ^ 2) := by
    funext t; rw [norm_gaussianPhi, ← Real.exp_nat_mul]; congr 1; push_cast; ring
  rw [heq]; exact integrable_exp_neg_mul_sq (by positivity)

/-- Fourier transform of the centered Gaussian window:
`𝓕 (gaussianPhi σ) ω = σ * √(2π) * exp (-2π² σ² ω²)`. -/
theorem fourierTransform_gaussianPhi {σ : ℝ} (hσ : 0 < σ) (ω : ℝ) :
    𝓕 (gaussianPhi σ) ω =
      ((σ * Real.sqrt (2 * Real.pi) : ℝ) : ℂ) *
        Complex.exp (-(2 * Real.pi ^ 2 * σ ^ 2 * ω ^ 2 : ℝ)) := by
  set b : ℝ := 1 / (2 * Real.pi * σ ^ 2)
  have hb : (0 : ℝ) < ((b : ℝ) : ℂ).re := by rw [Complex.ofReal_re]; dsimp only [b]; positivity
  have hfun : gaussianPhi σ = fun t : ℝ ↦
      Complex.exp (-Real.pi * (b : ℂ) * (t : ℂ) ^ 2 + 2 * Real.pi * 0 * (t : ℂ)) := by
    funext t; rw [gaussianPhi_apply, Complex.ofReal_exp]; congr 1
    dsimp only [b]; push_cast
    field_simp [Complex.ofReal_ne_zero.mpr Real.pi_ne_zero, Complex.ofReal_ne_zero.mpr hσ.ne']
    ring
  have hcpow : ((b : ℝ) : ℂ) ^ (1 / 2 : ℂ) = (((σ * Real.sqrt (2 * Real.pi))⁻¹ : ℝ) : ℂ) := by
    rw [show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by push_cast; rfl,
      ← Complex.ofReal_cpow (by positivity), ← Real.sqrt_eq_rpow]
    congr 1; dsimp only [b]; rw [one_div, Real.sqrt_inv, Real.sqrt_mul (by positivity),
      Real.sqrt_sq hσ.le, mul_comm]
  rw [hfun, congrFun (fourier_gaussian_pi' hb 0) ω, hcpow, one_div, ← Complex.ofReal_inv, inv_inv]
  congr 2; dsimp only [b]; push_cast
  field_simp [Complex.ofReal_ne_zero.mpr Real.pi_ne_zero, Complex.ofReal_ne_zero.mpr hσ.ne']
  ring

private lemma exp_neg_sq_lt_one {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    Real.exp (-a ^ 2 / b) < 1 :=
  Real.exp_lt_one_iff.mpr (div_neg_of_neg_of_pos (neg_lt_zero.mpr (sq_pos_of_pos ha)) hb)

/-- Real-valued formula for the $1$-periodization $\Phi_\beta(\varphi^\sigma)(t)$. -/
theorem phiPeriodization_gaussianPhi_real {σ β : ℝ} (hσ : 0 < σ) (hβ : 0 < β) (t : ℝ) :
    phiPeriodization β (gaussianPhi σ) t =
      σ * β * Real.sqrt Real.pi *
        (jacobiTheta3 ((Real.pi * t : ℝ) : ℂ) (Real.exp (-β ^ 2 / (4 * σ ^ 2)))).re := by
  set c : ℝ := Real.exp (-β ^ 2 / (4 * σ ^ 2))
  have hc0 : 0 < c := Real.exp_pos _
  have hc1 : c < 1 := exp_neg_sq_lt_one hβ (by positivity)
  have hlog : -Real.log c = β ^ 2 / (4 * σ ^ 2) := by dsimp only [c]; rw [Real.log_exp]; ring
  have hth := congrArg Complex.re (jacobiTheta3_eq_gaussianLatticeSum hc0 hc1 (Real.pi * t))
  rw [Complex.ofReal_re] at hth
  have hpi_t : Real.pi * t / Real.pi = t := mul_div_cancel_left₀ t Real.pi_ne_zero
  have hlat : Real.gaussianLatticeSum t (Real.sqrt (-Real.log c / (2 * Real.pi ^ 2))) =
      (2 * Real.pi * σ ^ 2)⁻¹ * phiPeriodization β (gaussianPhi σ) t := by
    rw [Real.gaussianLatticeSum_def, ← (Equiv.neg ℤ).tsum_eq, phiPeriodization_def,
      ← tsum_mul_left]
    refine tsum_congr fun n ↦ ?_
    simp only [Equiv.neg_apply, Int.cast_neg]
    rw [fourierTransform_gaussianPhi hσ, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (by positivity), ← Complex.ofReal_neg, ← Complex.ofReal_exp,
      Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le, mul_pow,
      mul_pow σ (Real.sqrt (2 * Real.pi)), hlog,
      Real.sq_sqrt (by positivity : 0 ≤ 2 * Real.pi),
      ← Real.exp_nat_mul,
      Real.sq_sqrt (by positivity : 0 ≤ (β ^ 2 / (4 * σ ^ 2)) / (2 * Real.pi ^ 2))]
    have hcoeff : (2 * Real.pi * σ ^ 2)⁻¹ * (σ ^ 2 * (2 * Real.pi)) = 1 := by
      field_simp [Real.pi_ne_zero, hσ.ne']
    rw [← mul_assoc, hcoeff, one_mul]; congr 1
    push_cast; field_simp [Real.pi_ne_zero, hσ.ne', hβ.ne']; ring
  have hsqrt : Real.sqrt (Real.pi / -Real.log c) = 2 * Real.sqrt Real.pi * σ / β := by
    rw [hlog, show Real.pi / (β ^ 2 / (4 * σ ^ 2)) = (2 * Real.sqrt Real.pi * σ / β) ^ 2 by
      field_simp [hσ.ne', hβ.ne']; rw [Real.sq_sqrt Real.pi_pos.le]; ring,
      Real.sqrt_sq (by positivity)]
  rw [hth, hpi_t, hlat, hsqrt]; field_simp [Real.pi_ne_zero, hσ.ne', hβ.ne']
  rw [Real.sq_sqrt Real.pi_pos.le]

/-- $1$-periodization $\Phi_\beta(\varphi^\sigma)(t) = \sigma \beta \sqrt{\pi}
\vartheta_3(\pi t, e^{-\beta^2/(4\sigma^2)})$. -/
theorem phiPeriodization_gaussianPhi {σ β : ℝ} (hσ : 0 < σ) (hβ : 0 < β) (t : ℝ) :
    ((phiPeriodization β (gaussianPhi σ) t : ℝ) : ℂ) =
      ((σ * β * Real.sqrt Real.pi : ℝ) : ℂ) *
        jacobiTheta3 ((Real.pi * t : ℝ) : ℂ) (Real.exp (-β ^ 2 / (4 * σ ^ 2))) := by
  have hc0 : 0 < Real.exp (-β ^ 2 / (4 * σ ^ 2)) := Real.exp_pos _
  have hc1 : Real.exp (-β ^ 2 / (4 * σ ^ 2)) < 1 := exp_neg_sq_lt_one hβ (by positivity)
  refine Complex.ext ?_ ?_
  · rw [Complex.ofReal_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      jacobiTheta3_real_im hc0 hc1, mul_zero, sub_zero]
    exact phiPeriodization_gaussianPhi_real hσ hβ t
  · rw [Complex.ofReal_im, Complex.mul_im, Complex.ofReal_im, jacobiTheta3_real_im hc0 hc1,
      mul_zero, zero_mul, add_zero]

/-- Real-valued formula for the $(1/\beta)$-periodization $\Psi_\beta(\varphi^\sigma)(\omega)$. -/
theorem psiPeriodization_gaussianPhi_real {σ β : ℝ} (hσ : 0 < σ) (hβ : 0 < β) (ω : ℝ) :
    psiPeriodization β (gaussianPhi σ) ω =
      σ * β * Real.sqrt Real.pi *
        (jacobiTheta3 ((Real.pi * β * ω : ℝ) : ℂ) (Real.exp (-β ^ 2 / (4 * σ ^ 2)))).re := by
  have hshift : psiPeriodization β (gaussianPhi σ) ω =
      phiPeriodization β (gaussianPhi σ) (β * ω) := by
    rw [psiPeriodization_def, phiPeriodization_def]
    exact tsum_congr fun n ↦ by congr 2; field_simp [hβ.ne']
  rw [hshift, phiPeriodization_gaussianPhi_real hσ hβ (β * ω), ← mul_assoc]

/-- $(1/\beta)$-periodization $\Psi_\beta(\varphi^\sigma)(\omega) = \sigma \beta \sqrt{\pi}
\vartheta_3(\pi \beta \omega, e^{-\beta^2/(4\sigma^2)})$. -/
theorem psiPeriodization_gaussianPhi {σ β : ℝ} (hσ : 0 < σ) (hβ : 0 < β) (ω : ℝ) :
    ((psiPeriodization β (gaussianPhi σ) ω : ℝ) : ℂ) =
      ((σ * β * Real.sqrt Real.pi : ℝ) : ℂ) *
        jacobiTheta3 ((Real.pi * β * ω : ℝ) : ℂ) (Real.exp (-β ^ 2 / (4 * σ ^ 2))) := by
  have hshift : psiPeriodization β (gaussianPhi σ) ω =
      phiPeriodization β (gaussianPhi σ) (β * ω) := by
    rw [psiPeriodization_def, phiPeriodization_def]
    exact tsum_congr fun n ↦ by congr 2; field_simp [hβ.ne']
  rw [hshift, phiPeriodization_gaussianPhi hσ hβ (β * ω), ← mul_assoc]

/-- Nonvanishing of $\Psi_\beta(\varphi^\sigma)(\omega)$ for $\sigma, \beta > 0$. -/
theorem psiPeriodization_gaussianPhi_ne_zero {σ β : ℝ} (hσ : 0 < σ) (hβ : 0 < β) (ω : ℝ) :
    psiPeriodization β (gaussianPhi σ) ω ≠ 0 := by
  rw [psiPeriodization_gaussianPhi_real hσ hβ ω]
  exact mul_ne_zero (by positivity)
    (jacobiTheta3_real_re_pos (Real.exp_pos _) (exp_neg_sq_lt_one hβ (by positivity)) _).ne'

/-! ### 2. Gaussian Riesz Basis and Explicit Dual Generator -/

/-- Lower Riesz bound $A(\sigma, \beta) = \sigma \sqrt{\pi}
\vartheta_3(\pi/2, e^{-\beta^2/(4\sigma^2)})$. -/
def gaussianRieszLowerBound (σ β : ℝ) : ℝ :=
  σ * Real.sqrt Real.pi *
    (jacobiTheta3 ((Real.pi / 2 : ℝ) : ℂ) (Real.exp (-β ^ 2 / (4 * σ ^ 2)))).re

theorem gaussianRieszLowerBound_def (σ β : ℝ) :
    gaussianRieszLowerBound σ β =
      σ * Real.sqrt Real.pi *
        (jacobiTheta3 ((Real.pi / 2 : ℝ) : ℂ) (Real.exp (-β ^ 2 / (4 * σ ^ 2)))).re := rfl

/-- Upper Riesz bound $B(\sigma, \beta) = \sigma \sqrt{\pi}
\vartheta_3(0, e^{-\beta^2/(4\sigma^2)})$. -/
def gaussianRieszUpperBound (σ β : ℝ) : ℝ :=
  σ * Real.sqrt Real.pi *
    (jacobiTheta3 0 (Real.exp (-β ^ 2 / (4 * σ ^ 2)))).re

theorem gaussianRieszUpperBound_def (σ β : ℝ) :
    gaussianRieszUpperBound σ β =
      σ * Real.sqrt Real.pi *
        (jacobiTheta3 0 (Real.exp (-β ^ 2 / (4 * σ ^ 2)))).re := rfl

/-- Positivity of `gaussianRieszLowerBound σ β` for `σ, β > 0`. -/
theorem gaussianRieszLowerBound_pos {σ β : ℝ} (hσ : 0 < σ) (hβ : 0 < β) :
    0 < gaussianRieszLowerBound σ β :=
  mul_pos (by positivity) (jacobiTheta3_real_re_pos (Real.exp_pos _)
    (exp_neg_sq_lt_one hβ (by positivity)) (Real.pi / 2))

/-- Ordering `gaussianRieszLowerBound σ β ≤ gaussianRieszUpperBound σ β` for `σ, β > 0`. -/
theorem gaussianRieszLowerBound_le_upperBound {σ β : ℝ} (hσ : 0 < σ) (hβ : 0 < β) :
    gaussianRieszLowerBound σ β ≤ gaussianRieszUpperBound σ β := by
  set c : ℝ := Real.exp (-β ^ 2 / (4 * σ ^ 2))
  have hc0 : 0 < c := Real.exp_pos _
  have hc1 : c < 1 := exp_neg_sq_lt_one hβ (by positivity : 0 < 4 * σ ^ 2)
  have hmm := jacobiTheta3_real_min_max hc0 hc1 0
  rw [Complex.ofReal_zero] at hmm
  exact mul_le_mul_of_nonneg_left (hmm.1.trans hmm.2) (by positivity)

/-- For $\sigma, \beta > 0$, $(T_{\beta n}\varphi^\sigma)_{n \in \mathbb{Z}}$ is a Riesz basis for
$V_\beta^2(\varphi^\sigma)$ with bounds `gaussianRieszLowerBound σ β` and
`gaussianRieszUpperBound σ β`. -/
theorem cor_gaussian_sispace_rieszBasis {σ β : ℝ} (hσ : 0 < σ) (hβ : 0 < β) :
    IsRieszBasis ℂ (shiftBasisLp β (memLp_two_gaussianPhi hσ))
      (gaussianRieszLowerBound σ β) (gaussianRieszUpperBound σ β) := by
  set c : ℝ := Real.exp (-β ^ 2 / (4 * σ ^ 2))
  have hc0 : 0 < c := Real.exp_pos _
  have hc1 : c < 1 := exp_neg_sq_lt_one hβ (by positivity : 0 < 4 * σ ^ 2)
  have hmm_t : ∀ t : ℝ, (jacobiTheta3 ((Real.pi / 2 : ℝ) : ℂ) c).re ≤
      (jacobiTheta3 ((Real.pi * t : ℝ) : ℂ) c).re ∧
      (jacobiTheta3 ((Real.pi * t : ℝ) : ℂ) c).re ≤ (jacobiTheta3 0 c).re := fun t ↦
    jacobiTheta3_real_min_max hc0 hc1 (Real.pi * t)
  refine thm_riesz_basis_characterization_of_integrable hβ
    (gaussianRieszLowerBound_pos hσ hβ) (gaussianRieszLowerBound_le_upperBound hσ hβ)
    (integrable_gaussianPhi hσ) (memLp_two_gaussianPhi hσ) (Eventually.of_forall fun t ↦ ?_)
  rw [phiPeriodization_gaussianPhi_real hσ hβ t]
  exact ⟨(by dsimp only [gaussianRieszLowerBound]; ring :
      β * gaussianRieszLowerBound σ β =
        (σ * β * Real.sqrt Real.pi) * (jacobiTheta3 ((Real.pi / 2 : ℝ) : ℂ) c).re).trans_le
      (mul_le_mul_of_nonneg_left (hmm_t t).1 (by positivity)),
    (mul_le_mul_of_nonneg_left (hmm_t t).2 (by positivity)).trans_eq
      (by dsimp only [gaussianRieszUpperBound]; ring)⟩

private lemma integrable_exp_neg_mul_abs_local {a : ℝ} (ha : 0 < a) :
    Integrable (fun t : ℝ ↦ Real.exp (-a * |t|)) volume := by
  have hIoi : IntegrableOn (fun t : ℝ ↦ Real.exp (-a * t)) (Set.Ioi 0) volume := by
    refine integrableOn_Ioi_of_intervalIntegral_norm_tendsto (1 / a) 0
      (fun _ : ℕ ↦ Continuous.integrableOn_Ioc (by fun_prop))
      tendsto_natCast_atTop_atTop ?_
    have heq : (fun n : ℕ ↦ ∫ x in (0 : ℝ)..(n : ℝ), ‖Real.exp (-a * x)‖) =
        fun n : ℕ ↦ (1 - Real.exp (-a * (n : ℝ))) / a := funext fun n ↦ by
      have hderiv : ∀ x ∈ Set.uIcc (0 : ℝ) (n : ℝ),
          HasDerivAt (fun y : ℝ ↦ (-a)⁻¹ * Real.exp (-a * y)) (Real.exp (-a * x)) x :=
        fun x _ ↦ by
          have hd := (((hasDerivAt_id' x).const_mul (-a)).exp).const_mul (-a)⁻¹
          convert hd using 1; field_simp [ha.ne']
      simp_rw [Real.norm_of_nonneg (Real.exp_pos _).le]
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
        (Continuous.intervalIntegrable (by fun_prop) _ _)]
      simp only [mul_zero, Real.exp_zero]; field_simp [ha.ne']; ring
    rw [heq]
    have hlim : Tendsto (fun n : ℕ ↦ Real.exp (-a * (n : ℝ))) atTop (𝓝 0) := by
      rw [show (fun n : ℕ ↦ Real.exp (-a * (n : ℝ))) = fun n : ℕ ↦ (Real.exp (-a)) ^ n from
        funext fun n ↦ by rw [← Real.exp_nat_mul]; congr 1; ring]
      exact tendsto_pow_atTop_nhds_zero_of_lt_one (Real.exp_nonneg _)
        (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr ha))
    simpa only [sub_zero] using (tendsto_const_nhds.sub hlim).div_const a
  have hIio : IntegrableOn (fun t : ℝ ↦ Real.exp (a * t)) (Set.Iio 0) volume := by
    have hmp := Measure.measurePreserving_neg (volume : Measure ℝ)
    have hcomp := (hmp.integrableOn_comp_preimage
      (MeasurableEquiv.neg ℝ).measurableEmbedding).2 hIoi
    rw [show Neg.neg ⁻¹' Set.Ioi (0 : ℝ) = Set.Iio 0 by ext x; simp] at hcomp
    exact hcomp.congr_fun (fun x _ ↦ by simp [Function.comp_apply]) measurableSet_Iio
  have hsum := (hIoi.integrable_indicator measurableSet_Ioi).add
    (hIio.integrable_indicator measurableSet_Iio)
  refine hsum.congr ?_
  have hne0 : ∀ᵐ t : ℝ ∂volume, t ≠ 0 := by
    rw [ae_iff]; simp
  filter_upwards [hne0] with t ht
  rcases lt_or_gt_of_ne ht with hneg | hpos
  · simp [hneg, abs_of_neg hneg, not_lt.mpr hneg.le]
  · simp [hpos, abs_of_pos hpos, not_lt.mpr hpos.le]

private lemma memLp_two_of_exp_decay_local {g : ℝ → ℂ} (hg_cont : Continuous g) {K ν : ℝ}
    (hν : 0 < ν) (hbound : ∀ t : ℝ, ‖g t‖ ≤ K * Real.exp (-ν * |t|)) :
    MemLp g 2 volume := by
  refine (memLp_two_iff_integrable_sq_norm hg_cont.aestronglyMeasurable).2 ?_
  refine ((integrable_exp_neg_mul_abs_local (by positivity : 0 < 2 * ν)).const_mul (K ^ 2)).mono'
    (hg_cont.norm.pow 2).aestronglyMeasurable (Eventually.of_forall fun t ↦ ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  exact (pow_le_pow_left₀ (norm_nonneg _) (hbound t) 2).trans_eq
    (by rw [mul_pow, ← Real.exp_nat_mul]; congr 2; push_cast; ring)

/-- Continuity of `dualGaussianPhi σ β` on `ℝ` for `σ, β > 0`. -/
theorem continuous_dualGaussianPhi {σ β : ℝ} (hσ : 0 < σ) (hβ : 0 < β) :
    Continuous (dualGaussianPhi σ β) := by
  rw [funext (dualGaussianPhi_def σ β)]
  exact continuous_const.mul (integrable_dualLambda hσ hβ).continuous_fourierInv

/-- Qualitative exponential decay of `dualGaussianPhi σ β` for `σ, β > 0`. -/
theorem exists_exp_decay_dualGaussianPhi {σ β : ℝ} (hσ : 0 < σ) (hβ : 0 < β) :
    ∃ K > 0, ∃ ν > 0, ∀ t : ℝ, ‖dualGaussianPhi σ β t‖ ≤ K * Real.exp (-ν * |t|) := by
  obtain ⟨K, hK, ν, hν, hbd⟩ := exists_exp_decay_fourierInv_dualLambda hσ hβ
  refine ⟨Real.sqrt 2 * K, by positivity, ν, hν, fun t ↦ ?_⟩
  rw [dualGaussianPhi_def, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg (Real.sqrt_nonneg 2), mul_assoc]
  exact mul_le_mul_of_nonneg_left (hbd t) (Real.sqrt_nonneg 2)

/-- Square-integrability of `dualGaussianPhi σ β` for `σ, β > 0`. -/
theorem dualGaussianPhi_memLp_two {σ β : ℝ} (hσ : 0 < σ) (hβ : 0 < β) :
    MemLp (dualGaussianPhi σ β) 2 volume := by
  obtain ⟨_, _, ν, hν, hbd⟩ := exists_exp_decay_dualGaussianPhi hσ hβ
  exact memLp_two_of_exp_decay_local (continuous_dualGaussianPhi hσ hβ) hν hbd

/-- `dualGaussianPhi σ β` represents `dualGeneratorLp` in $L^2(\mathbb{R})$. -/
theorem dualGaussianPhi_toLp_eq_dualGeneratorLp {σ β : ℝ} (hσ : 0 < σ) (hβ : 0 < β) :
    (dualGaussianPhi_memLp_two hσ hβ).toLp (dualGaussianPhi σ β) =
      dualGeneratorLp β (memLp_two_gaussianPhi hσ) hβ
        (cor_gaussian_sispace_rieszBasis hσ hβ) := by
  apply (Lp.fourierTransformₗᵢ ℝ ℂ).injective
  rw [fourierTransform_dualGeneratorLp]
  apply Lp.ext_iff.mpr
  let sym : ℝ → ℂ := fun ω ↦ ((Real.sqrt 2 : ℝ) : ℂ) * dualLambda σ β ω
  have hsym_int : Integrable sym volume := (integrable_dualLambda hσ hβ).const_mul _
  have hdual_eq : ∀ t : ℝ, dualGaussianPhi σ β t = 𝓕⁻ sym t := fun t ↦ by
    rw [dualGaussianPhi_def, Real.fourierInv_eq', Real.fourierInv_eq', ← integral_const_mul]
    exact integral_congr_ae (Eventually.of_forall fun ω ↦ by
      dsimp only [sym]; simp only [smul_eq_mul]; ring)
  have hft_ae := coeFn_fourier_eq_of_ae_eq_fourierInv hsym_int
    ((dualGaussianPhi_memLp_two hσ hβ).coeFn_toLp.trans (Eventually.of_forall hdual_eq))
  have hgen_ae := thm_dual_generator_of_integrable β (integrable_gaussianPhi hσ)
    (memLp_two_gaussianPhi hσ) hβ (cor_gaussian_sispace_rieszBasis hσ hβ)
  filter_upwards [hft_ae, hgen_ae] with ω h1 h2
  rw [h1, h2]; dsimp only [sym]
  split_ifs with h0
  · exact absurd h0 (psiPeriodization_gaussianPhi_ne_zero hσ hβ ω)
  rw [fourierTransform_gaussianPhi hσ ω, psiPeriodization_gaussianPhi hσ hβ ω, dualLambda_def]
  have hσ_ne : (σ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hσ.ne'
  have hβ_ne : (β : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hβ.ne'
  have hpi_ne : ((Real.sqrt Real.pi : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr Real.pi_pos).ne'
  rw [show ((σ * Real.sqrt (2 * Real.pi) : ℝ) : ℂ) =
    (σ : ℂ) * ((Real.sqrt 2 : ℝ) : ℂ) * ((Real.sqrt Real.pi : ℝ) : ℂ) by
      rw [Real.sqrt_mul zero_le_two]; push_cast; ring]
  push_cast; field_simp [hσ_ne, hβ_ne, hpi_ne]

/-- Series expansion of the dual Gaussian generator:
$\widetilde{\varphi^\sigma}(t) = \frac{1}{\sigma\sqrt{\pi}} \sum_{n \in \mathbb{Z}}
a_n T_{-\beta n}\varphi^\sigma(t)$. -/
theorem dualGaussianPhi_eq_tsum {σ β : ℝ} (hσ : 0 < σ) (hβ : 0 < β) (t : ℝ) :
    dualGaussianPhi σ β t =
      ((σ * Real.sqrt Real.pi : ℝ) : ℂ)⁻¹ *
        ∑' n : ℤ, ((thetaReciprocalCoeff (Real.exp (-β ^ 2 / (4 * σ ^ 2))) n : ℝ) : ℂ) *
          Gabor.translateFun (-(β * n)) (gaussianPhi σ) t := by
  rw [dualGaussianPhi_def, fourierInv_dualLambda_eq hσ hβ t, ← mul_assoc]
  congr 1
  · rw [show ((Real.sqrt 2 * σ * Real.sqrt Real.pi : ℝ) : ℂ) =
      ((Real.sqrt 2 : ℝ) : ℂ) * ((σ * Real.sqrt Real.pi : ℝ) : ℂ) by push_cast; ring,
      mul_inv, mul_inv_cancel_left₀
        (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr zero_lt_two).ne')]
  · refine tsum_congr fun n ↦ ?_
    rw [Gabor.translateFun_apply, gaussianPhi_apply, Complex.ofReal_exp]
    congr 2; push_cast; ring

/-- Reality of `𝓕⁻ (tensorDualLambda σ β)` on `ℝ` for `σ, β > 0`. -/
theorem fourierInv_tensorDualLambda_im_eq_zero {σ β : ℝ} (hσ : 0 < σ) (hβ : 0 < β) (t : ℝ) :
    (𝓕⁻ (tensorDualLambda σ β) t).im = 0 := by
  rw [fourierInv_tensorDualLambda_eq hσ hβ t]
  have hreal : ∀ n : ℤ,
      ((thetaReciprocalCoeff (Real.exp (-β ^ 2 / (8 * σ ^ 2))) n : ℝ) : ℂ) *
        Complex.exp (-(t + β / 2 * n) ^ 2 / σ ^ 2 : ℝ) =
      ((thetaReciprocalCoeff (Real.exp (-β ^ 2 / (8 * σ ^ 2))) n *
        Real.exp (-(t + β / 2 * n) ^ 2 / σ ^ 2) : ℝ) : ℂ) := fun n ↦ by
    rw [← Complex.ofReal_exp, ← Complex.ofReal_mul]
  simp_rw [hreal, ← Complex.ofReal_tsum, ← Complex.ofReal_inv, ← Complex.ofReal_mul,
    Complex.ofReal_im]

/-- Reality of the dual tensor Gaussian generator $\widetilde{\varphi_\omega}(t)$ on `ℝ`. -/
theorem dualTensorGaussian_im_eq_zero {σ β : ℝ} (hσ : 0 < σ) (hβ : 0 < β) (ω t : ℝ) :
    (dualTensorGaussian σ β ω t).im = 0 := by
  rw [dualTensorGaussian_def, Gabor.translateFun_apply, Complex.mul_im, Complex.ofReal_im,
    fourierInv_tensorDualLambda_im_eq_zero hσ hβ (t - ω / 2), mul_zero, zero_mul, add_zero]

/-- Reality of the dual Gaussian generator $\widetilde{\varphi^\sigma}(t)$ on `ℝ`. -/
theorem dualGaussianPhi_im_eq_zero {σ β : ℝ} (hσ : 0 < σ) (hβ : 0 < β) (t : ℝ) :
    (dualGaussianPhi σ β t).im = 0 := by
  rw [dualGaussianPhi_def, Complex.mul_im, Complex.ofReal_im, zero_mul, add_zero,
    funext (dualLambda_eq_tensorDualLambda σ β)]
  exact mul_eq_zero.mpr (Or.inr (fourierInv_tensorDualLambda_im_eq_zero
    (mul_pos (Real.sqrt_pos.mpr zero_lt_two) hσ) (mul_pos zero_lt_two hβ) t))

/-! ### 3. Tensor Gaussian Riesz Basis and Explicit Dual Generator -/

/-- Gaussian product formula:
$\varphi^\sigma(t - a)\varphi^\sigma(t - b) = e^{-(a - b)^2 / (4\sigma^2)}
\varphi^{\sigma/\sqrt{2}}(t - \frac{a+b}{2})$. -/
theorem gaussianPhi_mul_shift {σ : ℝ} (hσ : σ ≠ 0) (a b t : ℝ) :
    gaussianPhi σ (t - a) * gaussianPhi σ (t - b) =
      ((Real.exp (-(a - b) ^ 2 / (4 * σ ^ 2)) : ℝ) : ℂ) *
        gaussianPhi (σ / Real.sqrt 2) (t - (a + b) / 2) := by
  rw [gaussianPhi_apply, gaussianPhi_apply, gaussianPhi_apply, ← Complex.ofReal_mul,
    ← Complex.ofReal_mul, ← Real.exp_add, ← Real.exp_add]
  congr 2; rw [div_pow, Real.sq_sqrt zero_le_two]; field_simp [hσ]; ring

/-- Formula for $\varphi^\sigma_\omega = (T_\omega \varphi^\sigma)\overline{\varphi^\sigma}$:
$\varphi^\sigma_\omega(t) = e^{-\omega^2/(4\sigma^2)}
T_{\omega/2} \varphi^{\sigma/\sqrt{2}}(t)$. -/
theorem tensorProd_gaussianPhi {σ : ℝ} (hσ : σ ≠ 0) (ω t : ℝ) :
    tensorProd (gaussianPhi σ) ω t =
      ((Real.exp (-ω ^ 2 / (4 * σ ^ 2)) : ℝ) : ℂ) *
        Gabor.translateFun (ω / 2) (gaussianPhi (σ / Real.sqrt 2)) t := by
  rw [tensorProd_apply, star_gaussianPhi, Gabor.translateFun_apply,
    show gaussianPhi σ t = gaussianPhi σ (t - 0) by ring_nf, gaussianPhi_mul_shift hσ ω 0 t]
  simp only [sub_zero, add_zero]

/-- Square-integrability of `tensorProd (gaussianPhi σ) ω` for `σ > 0`. -/
theorem memLp_two_tensorProd_gaussianPhi {σ : ℝ} (hσ : 0 < σ) (ω : ℝ) :
    MemLp (tensorProd (gaussianPhi σ) ω) 2 volume := by
  have hσ' : 0 < σ / Real.sqrt 2 := div_pos hσ (Real.sqrt_pos.mpr zero_lt_two)
  have htr : MemLp (fun t : ℝ ↦ gaussianPhi (σ / Real.sqrt 2) (t - ω / 2)) 2 volume :=
    (memLp_two_gaussianPhi hσ').comp_measurePreserving (measurePreserving_sub_right volume (ω / 2))
  refine (htr.const_mul ((Real.exp (-ω ^ 2 / (4 * σ ^ 2)) : ℝ) : ℂ)).ae_eq
    (Eventually.of_forall fun t ↦ ?_)
  rw [tensorProd_gaussianPhi hσ.ne' ω t, Gabor.translateFun_apply]

/-- Lower Riesz bound $A(\sigma, \beta, \omega) = \frac{\sigma\sqrt{\pi}}{\sqrt{2}}
\varphi^\sigma(\omega) \vartheta_3(\pi/2, e^{-\beta^2/(8\sigma^2)})$. -/
def tensorGaussianRieszLowerBound (σ β ω : ℝ) : ℝ :=
  (σ * Real.sqrt Real.pi / Real.sqrt 2) * (gaussianPhi σ ω).re *
    (jacobiTheta3 ((Real.pi / 2 : ℝ) : ℂ) (Real.exp (-β ^ 2 / (8 * σ ^ 2)))).re

theorem tensorGaussianRieszLowerBound_def (σ β ω : ℝ) :
    tensorGaussianRieszLowerBound σ β ω =
      (σ * Real.sqrt Real.pi / Real.sqrt 2) * (gaussianPhi σ ω).re *
        (jacobiTheta3 ((Real.pi / 2 : ℝ) : ℂ) (Real.exp (-β ^ 2 / (8 * σ ^ 2)))).re := rfl

/-- Upper Riesz bound $B(\sigma, \beta, \omega) = \frac{\sigma\sqrt{\pi}}{\sqrt{2}}
\varphi^\sigma(\omega) \vartheta_3(0, e^{-\beta^2/(8\sigma^2)})$. -/
def tensorGaussianRieszUpperBound (σ β ω : ℝ) : ℝ :=
  (σ * Real.sqrt Real.pi / Real.sqrt 2) * (gaussianPhi σ ω).re *
    (jacobiTheta3 0 (Real.exp (-β ^ 2 / (8 * σ ^ 2)))).re

theorem tensorGaussianRieszUpperBound_def (σ β ω : ℝ) :
    tensorGaussianRieszUpperBound σ β ω =
      (σ * Real.sqrt Real.pi / Real.sqrt 2) * (gaussianPhi σ ω).re *
        (jacobiTheta3 0 (Real.exp (-β ^ 2 / (8 * σ ^ 2)))).re := rfl

private lemma tensorGaussianRieszLowerBound_eq (σ β ω : ℝ) :
    tensorGaussianRieszLowerBound σ β ω =
      (gaussianPhi σ ω).re * gaussianRieszLowerBound (σ / Real.sqrt 2) (β / 2) := by
  dsimp only [tensorGaussianRieszLowerBound, gaussianRieszLowerBound]
  rw [div_pow σ (Real.sqrt 2) 2, Real.sq_sqrt zero_le_two,
    show -(β / 2) ^ 2 / (4 * (σ ^ 2 / 2)) = -β ^ 2 / (8 * σ ^ 2) by ring]; ring

private lemma tensorGaussianRieszUpperBound_eq (σ β ω : ℝ) :
    tensorGaussianRieszUpperBound σ β ω =
      (gaussianPhi σ ω).re * gaussianRieszUpperBound (σ / Real.sqrt 2) (β / 2) := by
  dsimp only [tensorGaussianRieszUpperBound, gaussianRieszUpperBound]
  rw [div_pow σ (Real.sqrt 2) 2, Real.sq_sqrt zero_le_two,
    show -(β / 2) ^ 2 / (4 * (σ ^ 2 / 2)) = -β ^ 2 / (8 * σ ^ 2) by ring]; ring

private lemma phiPeriodization_tensorProd_gaussianPhi {σ β : ℝ} (hσ : 0 < σ) (ω t : ℝ) :
    phiPeriodization (β / 2) (tensorProd (gaussianPhi σ) ω) t =
      (gaussianPhi σ ω).re * phiPeriodization (β / 2) (gaussianPhi (σ / Real.sqrt 2)) t := by
  rw [phiPeriodization_def, phiPeriodization_def, ← tsum_mul_left]
  refine tsum_congr fun n ↦ ?_
  have hfun : tensorProd (gaussianPhi σ) ω = fun x ↦
      ((Real.exp (-ω ^ 2 / (4 * σ ^ 2)) : ℝ) : ℂ) *
        Gabor.translateFun (ω / 2) (gaussianPhi (σ / Real.sqrt 2)) x :=
    funext (tensorProd_gaussianPhi hσ.ne' ω)
  have hft_eq : 𝓕 (tensorProd (gaussianPhi σ) ω) ((t + (n : ℝ)) / (β / 2)) =
      ((Real.exp (-ω ^ 2 / (4 * σ ^ 2)) : ℝ) : ℂ) *
        𝓕 (Gabor.translateFun (ω / 2) (gaussianPhi (σ / Real.sqrt 2)))
          ((t + (n : ℝ)) / (β / 2)) := by
    rw [hfun, Real.fourier_eq', Real.fourier_eq', ← integral_const_mul]
    exact integral_congr_ae (Eventually.of_forall fun x ↦ by
      simp only [smul_eq_mul, RCLike.inner_apply, conj_trivial]; ring)
  rw [hft_eq, Gabor.fourier_translateFun, norm_mul, norm_mul,
    show -2 * Real.pi * Complex.I * (ω / 2 : ℝ) * (((t + (n : ℝ)) / (β / 2) : ℝ) : ℂ) =
      ((-2 * Real.pi * (ω / 2) * ((t + (n : ℝ)) / (β / 2)) : ℝ) : ℂ) * Complex.I by
      push_cast; ring,
    Complex.norm_exp_ofReal_mul_I, one_mul, mul_pow, Complex.norm_real,
    Real.norm_of_nonneg (Real.exp_pos _).le, ← Real.exp_nat_mul, gaussianPhi_re]
  congr 2; push_cast; ring

/-- For $\sigma, \beta > 0$ and $\omega \in \mathbb{R}$,
$(T_{(\beta/2)n}\varphi^\sigma_\omega)_{n \in \mathbb{Z}}$ is a Riesz basis for
$V_{\beta/2}^2(\varphi^\sigma_\omega)$ with bounds `tensorGaussianRieszLowerBound σ β ω` and
`tensorGaussianRieszUpperBound σ β ω`. -/
theorem isRieszBasis_tensorProd_gaussianPhi {σ β : ℝ} (hσ : 0 < σ) (hβ : 0 < β) (ω : ℝ) :
    IsRieszBasis ℂ (shiftBasisLp (β / 2) (memLp_two_tensorProd_gaussianPhi hσ ω))
      (tensorGaussianRieszLowerBound σ β ω) (tensorGaussianRieszUpperBound σ β ω) := by
  have hσ' : 0 < σ / Real.sqrt 2 := div_pos hσ (Real.sqrt_pos.mpr zero_lt_two)
  have hβ' : 0 < β / 2 := half_pos hβ
  have hA : 0 < tensorGaussianRieszLowerBound σ β ω := by
    rw [tensorGaussianRieszLowerBound_eq]
    exact mul_pos (gaussianPhi_re_pos σ ω) (gaussianRieszLowerBound_pos hσ' hβ')
  have hAB : tensorGaussianRieszLowerBound σ β ω ≤ tensorGaussianRieszUpperBound σ β ω := by
    rw [tensorGaussianRieszLowerBound_eq, tensorGaussianRieszUpperBound_eq]
    exact mul_le_mul_of_nonneg_left (gaussianRieszLowerBound_le_upperBound hσ' hβ')
      (gaussianPhi_re_pos σ ω).le
  have hint : Integrable (tensorProd (gaussianPhi σ) ω) volume := by
    rw [show tensorProd (gaussianPhi σ) ω = fun t ↦
      ((Real.exp (-ω ^ 2 / (4 * σ ^ 2)) : ℝ) : ℂ) *
        gaussianPhi (σ / Real.sqrt 2) (t - ω / 2) from
      funext fun t ↦ by rw [tensorProd_gaussianPhi hσ.ne' ω t, Gabor.translateFun_apply]]
    exact ((integrable_gaussianPhi hσ').comp_sub_right (ω / 2)).const_mul _
  refine thm_riesz_basis_characterization_of_integrable hβ' hA hAB hint
    (memLp_two_tensorProd_gaussianPhi hσ ω) (Eventually.of_forall fun t ↦ ?_)
  rw [phiPeriodization_tensorProd_gaussianPhi hσ ω t, phiPeriodization_gaussianPhi_real hσ' hβ' t,
    tensorGaussianRieszLowerBound_eq, tensorGaussianRieszUpperBound_eq]
  set c' : ℝ := Real.exp (-(β / 2) ^ 2 / (4 * (σ / Real.sqrt 2) ^ 2))
  have hc'0 : 0 < c' := Real.exp_pos _
  have hc'1 : c' < 1 := exp_neg_sq_lt_one hβ' (by positivity : 0 < 4 * (σ / Real.sqrt 2) ^ 2)
  have hmm := jacobiTheta3_real_min_max hc'0 hc'1 (Real.pi * t)
  refine ⟨?_, ?_⟩
  · calc β / 2 * ((gaussianPhi σ ω).re * gaussianRieszLowerBound (σ / Real.sqrt 2) (β / 2))
        = (gaussianPhi σ ω).re * ((σ / Real.sqrt 2 * (β / 2) * Real.sqrt Real.pi) *
            (jacobiTheta3 ((Real.pi / 2 : ℝ) : ℂ) c').re) := by
          dsimp only [gaussianRieszLowerBound, c']; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left hmm.1 (by positivity)) (gaussianPhi_re_pos σ ω).le
  · calc (gaussianPhi σ ω).re * (σ / Real.sqrt 2 * (β / 2) * Real.sqrt Real.pi *
            (jacobiTheta3 ((Real.pi * t : ℝ) : ℂ) c').re)
        ≤ (gaussianPhi σ ω).re * (σ / Real.sqrt 2 * (β / 2) * Real.sqrt Real.pi *
            (jacobiTheta3 0 c').re) := mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left hmm.2 (by positivity)) (gaussianPhi_re_pos σ ω).le
      _ = β / 2 * ((gaussianPhi σ ω).re * gaussianRieszUpperBound (σ / Real.sqrt 2) (β / 2)) := by
          dsimp only [gaussianRieszUpperBound, c']; ring

/-- Square-integrability of `dualTensorGaussian σ β ω` for `σ, β > 0`. -/
theorem dualTensorGaussian_memLp_two {σ β : ℝ} (hσ : 0 < σ) (hβ : 0 < β) (ω : ℝ) :
    MemLp (dualTensorGaussian σ β ω) 2 volume := by
  obtain ⟨_, _, ν, hν, hbd⟩ := exists_exp_decay_fourierInv_tensorDualLambda hσ hβ
  have hmem := memLp_two_of_exp_decay_local (continuous_fourierInv_tensorDualLambda hσ hβ) hν hbd
  have htr : MemLp (fun t : ℝ ↦ 𝓕⁻ (tensorDualLambda σ β) (t - ω / 2)) 2 volume :=
    hmem.comp_measurePreserving (measurePreserving_sub_right volume (ω / 2))
  refine (htr.const_mul ((Real.sqrt 2 * Real.exp (ω ^ 2 / (4 * σ ^ 2)) : ℝ) : ℂ)).ae_eq
    (Eventually.of_forall fun t ↦ ?_)
  rw [dualTensorGaussian_def, Gabor.translateFun_apply]

/-- `dualTensorGaussian σ β ω` represents `dualGeneratorLp` for
$(T_{(\beta/2)n}\varphi^\sigma_\omega)_{n \in \mathbb{Z}}$. -/
theorem dualTensorGaussian_toLp_eq_dualGeneratorLp {σ β : ℝ} (hσ : 0 < σ) (hβ : 0 < β) (ω : ℝ) :
    (dualTensorGaussian_memLp_two hσ hβ ω).toLp (dualTensorGaussian σ β ω) =
      dualGeneratorLp (β / 2) (memLp_two_tensorProd_gaussianPhi hσ ω) (half_pos hβ)
        (isRieszBasis_tensorProd_gaussianPhi hσ hβ ω) := by
  have hσ' : 0 < σ / Real.sqrt 2 := div_pos hσ (Real.sqrt_pos.mpr zero_lt_two)
  have hβ' : 0 < β / 2 := half_pos hβ
  apply (Lp.fourierTransformₗᵢ ℝ ℂ).injective
  rw [fourierTransform_dualGeneratorLp]
  apply Lp.ext_iff.mpr
  let κ : ℂ := ((Real.exp (-ω ^ 2 / (4 * σ ^ 2)) : ℝ) : ℂ)
  let c₀ : ℂ := ((Real.sqrt 2 * Real.exp (ω ^ 2 / (4 * σ ^ 2)) : ℝ) : ℂ)
  let sym : ℝ → ℂ := fun ξ ↦
    c₀ * Complex.exp (-2 * Real.pi * Complex.I * (ω / 2 : ℝ) * (ξ : ℂ)) * tensorDualLambda σ β ξ
  have hsym_int : Integrable sym volume := by
    refine ((integrable_tensorDualLambda hσ hβ).norm.const_mul ‖c₀‖).mono'
      ((continuous_const.mul (Complex.continuous_exp.comp
        (continuous_const.mul Complex.continuous_ofReal))).mul
        (continuous_tensorDualLambda hσ hβ)).aestronglyMeasurable (Eventually.of_forall fun ξ ↦ ?_)
    dsimp only [sym]; rw [norm_mul, norm_mul,
      show -2 * Real.pi * Complex.I * (ω / 2 : ℝ) * (ξ : ℂ) =
        ((-2 * Real.pi * (ω / 2) * ξ : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I, mul_one]
  have hdual_eq : ∀ t : ℝ, dualTensorGaussian σ β ω t = 𝓕⁻ sym t := fun t ↦ by
    rw [dualTensorGaussian_def, Gabor.translateFun_apply, Real.fourierInv_eq',
      Real.fourierInv_eq', ← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun ξ ↦ ?_)
    dsimp only [sym, c₀]; simp only [smul_eq_mul, RCLike.inner_apply, conj_trivial]
    have hexp_prod : Complex.exp (((2 * Real.pi * ((t - ω / 2) * ξ) : ℝ) : ℂ) * Complex.I) =
        Complex.exp (((2 * Real.pi * (t * ξ) : ℝ) : ℂ) * Complex.I) *
          Complex.exp (-2 * Real.pi * Complex.I * (ω / 2 : ℝ) * (ξ : ℂ)) := by
      rw [← Complex.exp_add]; congr 1; push_cast; ring
    rw [hexp_prod]; ring
  have hft_ae := coeFn_fourier_eq_of_ae_eq_fourierInv hsym_int
    ((dualTensorGaussian_memLp_two hσ hβ ω).coeFn_toLp.trans (Eventually.of_forall hdual_eq))
  have hint_tp : Integrable (tensorProd (gaussianPhi σ) ω) volume := by
    rw [show tensorProd (gaussianPhi σ) ω = fun t ↦
      κ * gaussianPhi (σ / Real.sqrt 2) (t - ω / 2) from
      funext fun t ↦ by rw [tensorProd_gaussianPhi hσ.ne' ω t, Gabor.translateFun_apply]]
    exact ((integrable_gaussianPhi hσ').comp_sub_right (ω / 2)).const_mul _
  have hgen_ae := thm_dual_generator_of_integrable (β / 2) hint_tp
    (memLp_two_tensorProd_gaussianPhi hσ ω) hβ' (isRieszBasis_tensorProd_gaussianPhi hσ hβ ω)
  filter_upwards [hft_ae, hgen_ae] with ξ h1 h2
  have hΨ_tp : ((psiPeriodization (β / 2) (tensorProd (gaussianPhi σ) ω) ξ : ℝ) : ℂ) =
      ((gaussianPhi σ ω).re : ℂ) * ((σ / Real.sqrt 2 * (β / 2) * Real.sqrt Real.pi : ℝ) : ℂ) *
        jacobiTheta3 ((β / 2 * Real.pi * ξ : ℝ) : ℂ) (Real.exp (-β ^ 2 / (8 * σ ^ 2))) := by
    have hshift : psiPeriodization (β / 2) (tensorProd (gaussianPhi σ) ω) ξ =
        (gaussianPhi σ ω).re *
          phiPeriodization (β / 2) (gaussianPhi (σ / Real.sqrt 2)) (β / 2 * ξ) := by
      have hp : psiPeriodization (β / 2) (tensorProd (gaussianPhi σ) ω) ξ =
          phiPeriodization (β / 2) (tensorProd (gaussianPhi σ) ω) (β / 2 * ξ) := by
        rw [psiPeriodization_def, phiPeriodization_def]
        exact tsum_congr fun n ↦ by congr 2; field_simp [hβ'.ne']
      rw [hp, phiPeriodization_tensorProd_gaussianPhi hσ ω (β / 2 * ξ)]
    rw [hshift, Complex.ofReal_mul, phiPeriodization_gaussianPhi hσ' hβ' (β / 2 * ξ),
      div_pow σ (Real.sqrt 2) 2, Real.sq_sqrt zero_le_two,
      show -(β / 2) ^ 2 / (4 * (σ ^ 2 / 2)) = -β ^ 2 / (8 * σ ^ 2) by ring,
      show ((Real.pi * (β / 2 * ξ) : ℝ) : ℂ) = ((β / 2 * Real.pi * ξ : ℝ) : ℂ) by
        push_cast; ring]
    ring
  have hth_ne : jacobiTheta3 ((β / 2 * Real.pi * ξ : ℝ) : ℂ)
      (Real.exp (-β ^ 2 / (8 * σ ^ 2))) ≠ 0 :=
    jacobiTheta3_real_ne_zero (Real.exp_pos _) (exp_neg_sq_lt_one hβ (by positivity)) _
  have hΨ_ne : psiPeriodization (β / 2) (tensorProd (gaussianPhi σ) ω) ξ ≠ 0 := by
    intro h0; rw [h0, Complex.ofReal_zero] at hΨ_tp
    exact mul_ne_zero (mul_ne_zero (Complex.ofReal_ne_zero.mpr (gaussianPhi_re_pos σ ω).ne')
      (Complex.ofReal_ne_zero.mpr (by positivity))) hth_ne hΨ_tp.symm
  have hft_tp : 𝓕 (tensorProd (gaussianPhi σ) ω) ξ =
      κ * Complex.exp (-2 * Real.pi * Complex.I * (ω / 2 : ℝ) * (ξ : ℂ)) *
        ((σ * Real.sqrt Real.pi : ℝ) : ℂ) *
        Complex.exp (-(Real.pi ^ 2 * σ ^ 2 * ξ ^ 2 : ℝ)) := by
    have hfun : tensorProd (gaussianPhi σ) ω = fun t ↦
        κ * Gabor.translateFun (ω / 2) (gaussianPhi (σ / Real.sqrt 2)) t :=
      funext (tensorProd_gaussianPhi hσ.ne' ω)
    have hsqrt_simpl : σ / Real.sqrt 2 * Real.sqrt (2 * Real.pi) = σ * Real.sqrt Real.pi := by
      rw [Real.sqrt_mul zero_le_two, div_mul_eq_mul_div, mul_comm (Real.sqrt 2), ← mul_assoc,
        mul_div_cancel_right₀ _ (Real.sqrt_pos.mpr zero_lt_two).ne']
    rw [hfun, show 𝓕 (fun t ↦ κ * Gabor.translateFun (ω / 2) (gaussianPhi (σ / Real.sqrt 2)) t) ξ =
        κ * 𝓕 (Gabor.translateFun (ω / 2) (gaussianPhi (σ / Real.sqrt 2))) ξ from by
        rw [Real.fourier_eq', Real.fourier_eq', ← integral_const_mul]
        exact integral_congr_ae (Eventually.of_forall fun t ↦ by
          simp only [smul_eq_mul, RCLike.inner_apply, conj_trivial]; ring),
      Gabor.fourier_translateFun, fourierTransform_gaussianPhi hσ' ξ, hsqrt_simpl,
      div_pow σ (Real.sqrt 2) 2, Real.sq_sqrt zero_le_two,
      show 2 * Real.pi ^ 2 * (σ ^ 2 / 2) * ξ ^ 2 = Real.pi ^ 2 * σ ^ 2 * ξ ^ 2 by ring]
    ring
  rw [h1, h2]; split_ifs with h0
  · exact absurd h0 hΨ_ne
  rw [hft_tp, hΨ_tp]
  dsimp only [sym, c₀, κ]
  rw [tensorDualLambda_def, gaussianPhi_re]
  have hκ_div : ((Real.exp (-ω ^ 2 / (4 * σ ^ 2)) : ℝ) : ℂ) /
      ((Real.exp (-ω ^ 2 / (2 * σ ^ 2)) : ℝ) : ℂ) =
      ((Real.exp (ω ^ 2 / (4 * σ ^ 2)) : ℝ) : ℂ) := by
    rw [← Complex.ofReal_div, ← Real.exp_sub]; congr 2; ring
  have hσ_ne : (σ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hσ.ne'
  have hβ_half_ne : ((β / 2 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hβ'.ne'
  have hpi_ne : ((Real.sqrt Real.pi : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr Real.pi_pos).ne'
  have h2_ne : ((Real.sqrt 2 : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr zero_lt_two).ne'
  have hprod1 : ((σ * Real.sqrt Real.pi : ℝ) : ℂ) = (σ : ℂ) * ((Real.sqrt Real.pi : ℝ) : ℂ) :=
    Complex.ofReal_mul _ _
  have hprod2 : ((σ / Real.sqrt 2 * (β / 2) * Real.sqrt Real.pi : ℝ) : ℂ) =
      (σ : ℂ) / ((Real.sqrt 2 : ℝ) : ℂ) * ((β / 2 : ℝ) : ℂ) *
        ((Real.sqrt Real.pi : ℝ) : ℂ) := by push_cast; ring
  have hprod3 : ((Real.sqrt 2 * Real.exp (ω ^ 2 / (4 * σ ^ 2)) : ℝ) : ℂ) =
      ((Real.sqrt 2 : ℝ) : ℂ) * ((Real.exp (ω ^ 2 / (4 * σ ^ 2)) : ℝ) : ℂ) :=
    Complex.ofReal_mul _ _
  rw [hprod1, hprod2, hprod3]
  refine (calc (((β / 2 : ℝ) : ℂ) * (((Real.exp (-ω ^ 2 / (4 * σ ^ 2)) : ℝ) : ℂ) *
        Complex.exp (-2 * Real.pi * Complex.I * (ω / 2 : ℝ) * (ξ : ℂ)) *
        ((σ : ℂ) * ((Real.sqrt Real.pi : ℝ) : ℂ)) *
        Complex.exp (-(Real.pi ^ 2 * σ ^ 2 * ξ ^ 2 : ℝ)))) /
      (((Real.exp (-ω ^ 2 / (2 * σ ^ 2)) : ℝ) : ℂ) *
        ((σ : ℂ) / ((Real.sqrt 2 : ℝ) : ℂ) * ((β / 2 : ℝ) : ℂ) *
          ((Real.sqrt Real.pi : ℝ) : ℂ)) *
        jacobiTheta3 ((β / 2 * Real.pi * ξ : ℝ) : ℂ) (Real.exp (-β ^ 2 / (8 * σ ^ 2))))
    _ = ((Real.sqrt 2 : ℝ) : ℂ) * (((Real.exp (-ω ^ 2 / (4 * σ ^ 2)) : ℝ) : ℂ) /
          ((Real.exp (-ω ^ 2 / (2 * σ ^ 2)) : ℝ) : ℂ)) *
        Complex.exp (-2 * Real.pi * Complex.I * (ω / 2 : ℝ) * (ξ : ℂ)) *
        (Complex.exp (-(Real.pi ^ 2 * σ ^ 2 * ξ ^ 2 : ℝ)) /
          jacobiTheta3 ((β / 2 * Real.pi * ξ : ℝ) : ℂ) (Real.exp (-β ^ 2 / (8 * σ ^ 2)))) := by
        field_simp [hσ_ne, hβ_half_ne, hpi_ne, h2_ne, hth_ne]
    _ = _ := by rw [hκ_div]).symm

/-! ### 4. Biorthogonal Expansion on $V_\beta^\infty(\varphi^\sigma)$ (`prop:V_2_V_inf`) -/

private lemma tsum_int_split_Icc {g : ℤ → ℂ} (hg : Summable g) (L : ℕ) :
    ∑' n : ℤ, g n =
      (∑ n ∈ Finset.Icc (-(L : ℤ)) (L : ℤ), g n) +
        ((∑' m : ℕ, g ((L : ℤ) + 1 + m)) + ∑' m : ℕ, g (-(L : ℤ) - 1 - m)) := by
  have hnat : Summable fun m : ℕ ↦ g (m : ℤ) := hg.comp_injective Nat.cast_injective
  have hneg : Summable fun m : ℕ ↦ g (-(m + 1 : ℤ)) := hg.comp_injective fun _ _ h ↦ by omega
  have hfin : (∑ m ∈ Finset.range (L + 1), g (m : ℤ)) +
      ∑ m ∈ Finset.range L, g (-(m + 1 : ℤ)) = ∑ n ∈ Finset.Icc (-(L : ℤ)) (L : ℤ), g n := by
    induction L with
    | zero => simp
    | succ k ih =>
      have hIcc : Finset.Icc (-((k + 1 : ℕ) : ℤ)) ((k + 1 : ℕ) : ℤ) =
          insert (-((k + 1 : ℕ) : ℤ))
            (insert (((k + 1 : ℕ) : ℤ)) (Finset.Icc (-(k : ℤ)) (k : ℤ))) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hIcc, Finset.sum_insert (by simp; omega), Finset.sum_insert (by simp), ← ih,
        Finset.sum_range_succ (fun m : ℕ ↦ g (m : ℤ)) (k + 1),
        Finset.sum_range_succ (fun m : ℕ ↦ g (-(m + 1 : ℤ))) k,
        show (-((k + 1 : ℕ) : ℤ)) = -((k : ℤ) + 1) by push_cast; ring]
      ring
  have hpos_split := (hnat.sum_add_tsum_nat_add (L + 1)).symm
  have hneg_split := (hneg.sum_add_tsum_nat_add L).symm
  rw [tsum_of_nat_of_neg_add_one hnat hneg, hpos_split, hneg_split]
  have h1 : (∑' i : ℕ, g (((i + (L + 1) : ℕ) : ℤ))) = ∑' m : ℕ, g ((L : ℤ) + 1 + m) :=
    tsum_congr fun m ↦ by congr 1; push_cast; ring
  have h2 : (∑' i : ℕ, g (-(((i + L : ℕ) : ℤ) + 1))) = ∑' m : ℕ, g (-(L : ℤ) - 1 - m) :=
    tsum_congr fun m ↦ by congr 1; push_cast; ring
  rw [h1, h2, ← hfin]
  ring

private lemma norm_tsum_sub_Icc_le_geom {g : ℤ → ℂ} {C r : ℝ} {hr0 : 0 ≤ r}
    (hr1 : r < 1) (hbd : ∀ n : ℤ, ‖g n‖ ≤ C * r ^ n.natAbs) (L : ℕ) :
    ‖(∑' n : ℤ, g n) - ∑ n ∈ Finset.Icc (-(L : ℤ)) (L : ℤ), g n‖ ≤
      2 * (C * r ^ (L + 1) / (1 - r)) := by
  have hN := (summable_geometric_of_lt_one hr0 hr1).mul_left C
  have hgeom_Z : Summable fun n : ℤ ↦ C * r ^ n.natAbs :=
    summable_int_iff_summable_nat_and_neg.mpr
      ⟨by simpa only [Int.natAbs_natCast] using hN,
        by simpa only [Int.natAbs_neg, Int.natAbs_natCast] using hN⟩
  have hg : Summable g := hgeom_Z.of_norm_bounded hbd
  have htail : ∀ (s : ℕ → ℤ) (hs : ∀ m : ℕ, (s m).natAbs = L + 1 + m),
      ‖∑' m : ℕ, g (s m)‖ ≤ C * r ^ (L + 1) / (1 - r) := fun s hs ↦ by
    have hmaj := (summable_geometric_of_lt_one hr0 hr1).mul_left (C * r ^ (L + 1))
    have hle : ∀ m : ℕ, ‖g (s m)‖ ≤ (C * r ^ (L + 1)) * r ^ m := fun m ↦
      (hbd (s m)).trans_eq (by rw [hs m, pow_add]; ring)
    have hs_sum := hmaj.of_norm_bounded hle
    exact (norm_tsum_le_tsum_norm hs_sum.norm).trans
      ((hs_sum.norm.tsum_le_tsum hle hmaj).trans_eq (by
        rw [tsum_mul_left, tsum_geometric_of_lt_one hr0 hr1, div_eq_mul_inv]))
  rw [tsum_int_split_Icc hg L, add_sub_cancel_left]
  exact (norm_add_le _ _).trans (by
    linarith [htail (fun m : ℕ ↦ (L : ℤ) + 1 + m) (fun _ ↦ by omega),
      htail (fun m : ℕ ↦ -(L : ℤ) - 1 - m) (fun _ ↦ by omega)])

private lemma tendsto_geom_tail_zero (W : ℝ) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    Tendsto (fun L : ℕ ↦ 2 * (W * r ^ (L + 1) / (1 - r))) atTop (𝓝 0) := by
  have hp : Tendsto (fun L : ℕ ↦ r ^ (L + 1)) atTop (𝓝 0) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one hr0 hr1).comp (tendsto_add_atTop_nat 1)
  simpa using ((hp.const_mul W).div_const (1 - r)).const_mul 2

private lemma exp_decay_shift_on_Icc {g : ℝ → ℂ} {K ν β s : ℝ} (hK : 0 ≤ K) (hν : 0 < ν)
    (hβ : 0 < β) (hbd : ∀ t : ℝ, ‖g t‖ ≤ K * Real.exp (-ν * |t|)) {t : ℝ}
    (ht : t ∈ Set.Icc (-s) s) (n : ℤ) :
    ‖Gabor.translateFun (β * n) g t‖ ≤
      (K * Real.exp (ν * s)) * (Real.exp (-ν * β)) ^ n.natAbs := by
  rw [Gabor.translateFun_apply, ← Real.exp_nat_mul]
  refine (hbd (t - β * n)).trans ?_
  rw [mul_assoc K, ← Real.exp_add]
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hK
  have hn : (n.natAbs : ℝ) = |(n : ℝ)| := by
    rw [← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs]
  have htri : β * |(n : ℝ)| ≤ |t - β * n| + |t| := by
    have h0 := abs_add_le (β * (n : ℝ) - t) t
    rw [sub_add_cancel, abs_mul, abs_of_pos hβ, abs_sub_comm] at h0
    exact h0
  have hts : |t| ≤ s := abs_le.mpr ⟨ht.1, ht.2⟩
  rw [hn]; nlinarith

private lemma norm_gaussianPhi_le_exp {σ : ℝ} (hσ : 0 < σ) (t : ℝ) :
    ‖gaussianPhi σ t‖ ≤ Real.exp (σ ^ 2 / 2) * Real.exp (-1 * |t|) := by
  rw [norm_gaussianPhi, ← Real.exp_add]; refine Real.exp_le_exp.mpr ?_
  rw [neg_div]
  have hsq : 0 ≤ (|t| - σ ^ 2) ^ 2 := sq_nonneg _
  have habs : |t| ^ 2 = t ^ 2 := sq_abs t
  have hdiff : σ ^ 2 / 2 + -1 * |t| - -(t ^ 2 / (2 * σ ^ 2)) =
      (|t| - σ ^ 2) ^ 2 / (2 * σ ^ 2) := by
    field_simp [hσ.ne']; linarith
  have hnonneg : 0 ≤ (|t| - σ ^ 2) ^ 2 / (2 * σ ^ 2) := div_nonneg hsq (by positivity)
  linarith

private lemma continuous_sum_shift_gaussianPhi (σ β : ℝ) (s : Finset ℤ) (c : ℤ → ℂ) :
    Continuous fun t : ℝ ↦ ∑ m ∈ s, c m * Gabor.translateFun (β * m) (gaussianPhi σ) t := by
  simp_rw [Gabor.translateFun_apply]
  induction s using Finset.cons_induction with
  | empty => simp only [Finset.sum_empty]; exact continuous_const
  | cons a s' _ ih =>
    simp only [Finset.sum_cons]
    have h1 : Continuous fun t : ℝ ↦ c a * gaussianPhi σ (t - β * (a : ℝ)) :=
      continuous_const.mul ((continuous_gaussianPhi σ).comp (continuous_id.sub continuous_const))
    exact h1.add ih

private lemma coeFn_sum_translateLp (β : ℝ) {g : ℝ → ℂ} (hg : MemLp g 2 volume) (s : Finset ℤ)
    (c : ℤ → ℂ) :
    (⇑(∑ m ∈ s, c m • Gabor.translateLp (β * m) (hg.toLp g)) : ℝ → ℂ) =ᵐ[volume]
      fun t ↦ ∑ m ∈ s, c m * Gabor.translateFun (β * m) g t := by
  induction s using Finset.cons_induction with
  | empty => simp only [Finset.sum_empty]; exact Lp.coeFn_zero ℂ 2 volume
  | cons a s' _ ih =>
    simp only [Finset.sum_cons]
    filter_upwards [Lp.coeFn_add (c a • Gabor.translateLp (β * a) (hg.toLp g))
      (∑ m ∈ s', c m • Gabor.translateLp (β * m) (hg.toLp g)),
      Lp.coeFn_smul (c a) (Gabor.translateLp (β * a) (hg.toLp g)),
      Gabor.coeFn_translateLp_toLp (β * a) hg, ih] with u h1 h2 h3 h4
    rw [h1, Pi.add_apply, h2, Pi.smul_apply, smul_eq_mul, h3, h4]

private lemma tendsto_partial_gaussianPhi {σ β C₀ : ℝ} (hσ : 0 < σ) (hβ : 0 < β) (hC₀ : 0 ≤ C₀)
    {c : ℤ → ℂ} (hc_bd : ∀ n : ℤ, ‖c n‖ ≤ C₀) {f : ℝ → ℂ}
    (hsum_f : ∀ u : ℝ, HasSum (fun n : ℤ ↦ c n * gaussianPhi σ (u - β * n)) (f u)) (u : ℝ) :
    Tendsto (fun M : ℕ ↦ ∑ m ∈ Finset.Icc (-(M : ℤ)) (M : ℤ),
      c m * Gabor.translateFun (β * m) (gaussianPhi σ) u) atTop (𝓝 (f u)) := by
  let W : ℝ := C₀ * (Real.exp (σ ^ 2 / 2) * Real.exp (1 * |u|))
  let r : ℝ := Real.exp (-1 * β)
  have hr0 : 0 ≤ r := (Real.exp_pos _).le
  have hr1 : r < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hbd_u : ∀ m : ℤ, ‖c m * Gabor.translateFun (β * m) (gaussianPhi σ) u‖ ≤
      W * r ^ m.natAbs := fun m ↦ by
    rw [norm_mul]
    exact (mul_le_mul (hc_bd m)
      (exp_decay_shift_on_Icc (Real.exp_pos _).le zero_lt_one hβ (norm_gaussianPhi_le_exp hσ)
        (Set.mem_Icc.mpr ⟨neg_abs_le u, le_abs_self u⟩) m) (norm_nonneg _) hC₀).trans_eq
      (by dsimp only [W, r]; ring)
  have hsum_tr : HasSum (fun n : ℤ ↦ c n * Gabor.translateFun (β * n) (gaussianPhi σ) u) (f u) :=
    (hsum_f u).congr_fun fun n ↦ by rw [Gabor.translateFun_apply]
  rw [tendsto_iff_dist_tendsto_zero]
  refine squeeze_zero (fun _ ↦ dist_nonneg) (fun M ↦ ?_) (tendsto_geom_tail_zero W hr0 hr1)
  rw [dist_comm, dist_eq_norm, ← hsum_tr.tsum_eq]
  exact norm_tsum_sub_Icc_le_geom (hr0 := hr0) hr1 hbd_u M

private lemma exists_inShiftSpace_top_bounds {σ β : ℝ} (hσ : 0 < σ) (hβ : 0 < β) {f : ℝ → ℂ}
    (hf : InShiftSpace ⊤ β (gaussianPhi σ) f) :
    ∃ (c : ℤ → ℂ) (C₀ Mφ : ℝ), 0 ≤ C₀ ∧ 0 ≤ Mφ ∧
      (∀ n : ℤ, ‖c n‖ ≤ C₀) ∧
      (∀ u : ℝ, HasSum (fun n : ℤ ↦ c n * gaussianPhi σ (u - β * n)) (f u)) ∧
      AEStronglyMeasurable f volume ∧
      (∀ u : ℝ, ‖f u‖ ≤ C₀ * Mφ) ∧
      (∀ (M : ℕ) (u : ℝ),
        ‖∑ m ∈ Finset.Icc (-(M : ℤ)) (M : ℤ),
          c m * Gabor.translateFun (β * m) (gaussianPhi σ) u‖ ≤ C₀ * Mφ) := by
  obtain ⟨c, hc_inf, hsum_f⟩ := hf
  obtain ⟨C_raw, hC_raw⟩ := hc_inf.bddAbove
  set C₀ : ℝ := max C_raw 0
  have hC₀ : 0 ≤ C₀ := le_max_right _ _
  have hc_bd : ∀ n : ℤ, ‖c n‖ ≤ C₀ := fun n ↦ le_max_of_le_left (hC_raw ⟨n, rfl⟩)
  have hφ_w : Gabor.MemWienerShiftSpace (gaussianPhi σ) :=
    Gabor.memWienerShiftSpace_of_exp_decay (continuous_gaussianPhi σ).aestronglyMeasurable
      zero_lt_one (Real.exp_pos _).le (norm_gaussianPhi_le_exp hσ)
  obtain ⟨Mφ, hMφ0, hMφ⟩ := hφ_w.summable_shift_scaled hβ
  have hmaj_sum : ∀ u : ℝ, Summable (fun m : ℤ ↦ C₀ * ‖gaussianPhi σ (u - β * m)‖) ∧
      (∑' m : ℤ, C₀ * ‖gaussianPhi σ (u - β * m)‖) ≤ C₀ * Mφ := fun u ↦ by
    have hcomp : ((fun k : ℤ ↦ ‖gaussianPhi σ (u + β * (k : ℝ))‖) ∘ Equiv.neg ℤ) =
        fun m : ℤ ↦ ‖gaussianPhi σ (u - β * (m : ℝ))‖ := by
      funext m; simp [Function.comp_apply, sub_eq_add_neg]
    have hs : Summable fun m : ℤ ↦ ‖gaussianPhi σ (u - β * (m : ℝ))‖ := by
      rw [← hcomp]; exact (Equiv.neg ℤ).summable_iff.mpr (hMφ u).1
    have ht : (∑' m : ℤ, ‖gaussianPhi σ (u - β * (m : ℝ))‖) =
        ∑' k : ℤ, ‖gaussianPhi σ (u + β * (k : ℝ))‖ := by
      rw [← (Equiv.neg ℤ).tsum_eq (fun k : ℤ ↦ ‖gaussianPhi σ (u + β * (k : ℝ))‖)]
      exact tsum_congr fun m ↦ by simp [sub_eq_add_neg]
    exact ⟨hs.mul_left C₀, tsum_mul_left.trans_le (mul_le_mul_of_nonneg_left (ht ▸ (hMφ u).2) hC₀)⟩
  refine ⟨c, C₀, Mφ, hC₀, hMφ0, hc_bd, hsum_f, ?_, ?_, ?_⟩
  · exact aestronglyMeasurable_of_tendsto_ae atTop
      (fun M ↦ (continuous_sum_shift_gaussianPhi σ β _ c).aestronglyMeasurable)
      (Eventually.of_forall (tendsto_partial_gaussianPhi hσ hβ hC₀ hc_bd hsum_f))
  · intro u
    rw [← (hsum_f u).tsum_eq]
    exact (norm_tsum_le_tsum_norm (hsum_f u).summable.norm).trans
      (((hsum_f u).summable.norm.tsum_le_tsum (fun m ↦ by
        rw [norm_mul]; exact mul_le_mul_of_nonneg_right (hc_bd m) (norm_nonneg _))
        (hmaj_sum u).1).trans (hmaj_sum u).2)
  · intro M u
    exact ((norm_sum_le _ _).trans (Finset.sum_le_sum fun m _ ↦ by
      rw [norm_mul, Gabor.translateFun_apply]
      exact mul_le_mul_of_nonneg_right (hc_bd m) (norm_nonneg _))).trans
      (((hmaj_sum u).1.sum_le_tsum _ fun _ _ ↦ by positivity).trans (hmaj_sum u).2)

private lemma continuous_star_translate_gaussianPhi (σ β : ℝ) (n : ℤ) :
    Continuous fun u : ℝ ↦ star (Gabor.translateFun (β * n) (gaussianPhi σ) u) := by
  simp_rw [Gabor.translateFun_apply]
  exact continuous_star.comp ((continuous_gaussianPhi σ).comp (continuous_id.sub continuous_const))

private lemma norm_inner_gaussianPhi_le {σ B : ℝ} (β : ℝ) (hσ : 0 < σ) {h : ℝ → ℂ}
    (hh_meas : AEStronglyMeasurable h volume) (hh_bd : ∀ u : ℝ, ‖h u‖ ≤ B) (n : ℤ) :
    ‖∫ u : ℝ, h u * star (Gabor.translateFun (β * n) (gaussianPhi σ) u)‖ ≤
      B * ∫ u : ℝ, ‖gaussianPhi σ u‖ := by
  refine (norm_integral_le_integral_norm _).trans ?_
  have hint : Integrable (fun u : ℝ ↦ B * ‖gaussianPhi σ (u - β * n)‖) volume :=
    ((integrable_gaussianPhi hσ).norm.comp_sub_right (β * n)).const_mul _
  have hle : ∀ u : ℝ, ‖h u * star (Gabor.translateFun (β * n) (gaussianPhi σ) u)‖ ≤
      B * ‖gaussianPhi σ (u - β * n)‖ := fun u ↦ by
    rw [norm_mul, norm_star, Gabor.translateFun_apply]
    exact mul_le_mul_of_nonneg_right (hh_bd u) (norm_nonneg _)
  have hmeas_star := continuous_star_translate_gaussianPhi σ β n
  have hint_lhs := hint.mono' (hh_meas.mul hmeas_star.aestronglyMeasurable).norm
    (Eventually.of_forall fun u ↦ by rw [Real.norm_of_nonneg (norm_nonneg _)]; exact hle u)
  exact (integral_mono hint_lhs hint hle).trans_eq (by
    rw [integral_const_mul,
      integral_sub_right_eq_self (fun u : ℝ ↦ ‖gaussianPhi σ u‖) (β * n)])

private lemma finset_eventually_all {α : Type*} (s : Finset α)
    {P : α → ℕ → Prop} (h : ∀ a ∈ s, ∀ᶠ M : ℕ in atTop, P a M) :
    ∀ᶠ M : ℕ in atTop, ∀ a ∈ s, P a M := by
  classical
  induction s using Finset.induction_on with
  | empty => exact Eventually.of_forall fun _ _ ha ↦ absurd ha (Finset.notMem_empty _)
  | @insert a s' _ ih =>
    filter_upwards [h a (Finset.mem_insert_self a s'),
      ih (fun x hx ↦ h x (Finset.mem_insert_of_mem hx))] with M ha hs' x hx
    rcases Finset.mem_insert.1 hx with rfl | hx'
    · exact ha
    · exact hs' x hx'

/-- Uniform compact-interval convergence: for every $f \in V_\beta^\infty(\varphi^\sigma)$,
its biorthogonal series $\sum_{n \in \mathbb{Z}} \langle f, T_{\beta n}\varphi^\sigma \rangle
T_{\beta n}\widetilde{\varphi^\sigma}$ converges uniformly to $f$ on every compact interval
$[-s, s]$. -/
theorem prop_V_2_V_inf {σ β : ℝ} (hσ : 0 < σ) (hβ : 0 < β) {f : ℝ → ℂ}
    (hf : InShiftSpace ⊤ β (gaussianPhi σ) f) (s : ℝ) :
    ∀ ε > 0, ∃ L₀ : ℕ, ∀ L ≥ L₀, ∀ t ∈ Set.Icc (-s) s,
      ‖f t - ∑ n ∈ Finset.Icc (-(L : ℤ)) (L : ℤ),
        (∫ u : ℝ, f u * star (Gabor.translateFun (β * n) (gaussianPhi σ) u)) *
          Gabor.translateFun (β * n) (dualGaussianPhi σ β) t‖ ≤ ε := by
  obtain ⟨c, C₀, Mφ, hC₀, hMφ0, hc_bd, hsum_f, _, _, hgM_unif⟩ :=
    exists_inShiftSpace_top_bounds hσ hβ hf
  obtain ⟨Kd, hKd, νd, hνd, hd_decay⟩ := exists_exp_decay_dualGaussianPhi hσ hβ
  let gM : ℕ → ℝ → ℂ := fun M t ↦
    ∑ m ∈ Finset.Icc (-(M : ℤ)) (M : ℤ), c m * Gabor.translateFun (β * m) (gaussianPhi σ) t
  let Iφ : ℝ := ∫ u : ℝ, ‖gaussianPhi σ u‖
  have hIφ : 0 ≤ Iφ := integral_nonneg fun _ ↦ norm_nonneg _
  have hgM_cont : ∀ M : ℕ, Continuous (gM M) := fun M ↦ continuous_sum_shift_gaussianPhi σ β _ c
  have hgM_bio : ∀ (M : ℕ) (t : ℝ), gM M t =
      ∑' n : ℤ, (∫ u : ℝ, gM M u * star (Gabor.translateFun (β * n) (gaussianPhi σ) u)) *
        Gabor.translateFun (β * n) (dualGaussianPhi σ β) t := fun M ↦ by
    let φLp := (memLp_two_gaussianPhi hσ).toLp (gaussianPhi σ)
    let φtildeLp := (dualGaussianPhi_memLp_two hσ hβ).toLp (dualGaussianPhi σ β)
    let gMLp : Lp ℂ 2 (volume : Measure ℝ) :=
      ∑ m ∈ Finset.Icc (-(M : ℤ)) (M : ℤ), c m • Gabor.translateLp (β * m) φLp
    have hgMLp_ae := coeFn_sum_translateLp β (memLp_two_gaussianPhi hσ)
      (Finset.Icc (-(M : ℤ)) (M : ℤ)) c
    have hgMLp_mem : gMLp ∈ shiftInvariantSubspaceLp β (memLp_two_gaussianPhi hσ) :=
      Submodule.sum_mem _ fun m _ ↦ Submodule.smul_mem _ _
        (Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨m, rfl⟩))
    let α : ℤ → ℂ := fun n ↦
      ∫ u : ℝ, gM M u * star (Gabor.translateFun (β * n) (gaussianPhi σ) u)
    have hα_eq : ∀ n : ℤ, ⟪Gabor.translateLp (β * n) φLp, gMLp⟫_ℂ = α n := fun n ↦ by
      rw [L2.inner_def]; refine integral_congr_ae ?_
      filter_upwards [Gabor.coeFn_translateLp_toLp (β * n) (memLp_two_gaussianPhi hσ),
        hgMLp_ae] with u h1 h2
      rw [h1, h2, RCLike.inner_apply, starRingEnd_apply, mul_comm]
    have hhas_lp : HasSum (fun n : ℤ ↦ α n • Gabor.translateLp (β * n) φtildeLp) gMLp := by
      have h0 := hasSum_inner_phi_dualGeneratorLp β (memLp_two_gaussianPhi hσ) hβ
        (cor_gaussian_sispace_rieszBasis hσ hβ) hgMLp_mem
      rw [← dualGaussianPhi_toLp_eq_dualGeneratorLp hσ hβ] at h0
      exact h0.congr_fun fun n ↦ by rw [hα_eq n]
    let SL_Lp : ℕ → Lp ℂ 2 (volume : Measure ℝ) := fun L ↦
      ∑ n ∈ Finset.Icc (-(L : ℤ)) (L : ℤ), α n • Gabor.translateLp (β * n) φtildeLp
    have hSL_tendsto : Tendsto SL_Lp atTop (𝓝 gMLp) := by
      rw [Metric.tendsto_atTop]
      intro δ hδ; obtain ⟨s₀, hs₀⟩ := Metric.tendsto_atTop.1 hhas_lp δ hδ
      refine ⟨s₀.sup Int.natAbs, fun L hL ↦ hs₀ _ fun n hn ↦ ?_⟩
      have hle : n.natAbs ≤ L := (Finset.le_sup hn).trans hL
      exact Finset.mem_Icc.mpr (by omega)
    obtain ⟨ns, hns_mono, hns_ae⟩ :=
      (tendstoInMeasure_of_tendsto_Lp hSL_tendsto).exists_seq_tendsto_ae
    let H : ℝ → ℂ := fun t ↦
      ∑' n : ℤ, α n * Gabor.translateFun (β * n) (dualGaussianPhi σ β) t
    have hα_bd : ∀ n : ℤ, ‖α n‖ ≤ C₀ * Mφ * Iφ := fun n ↦
      norm_inner_gaussianPhi_le β hσ (hgM_cont M).aestronglyMeasurable (hgM_unif M) n
    have hH_ae : H =ᵐ[volume] gM M := by
      filter_upwards [hns_ae, hgMLp_ae, ae_all_iff.2 fun k ↦
        coeFn_sum_translateLp β (dualGaussianPhi_memLp_two hσ hβ)
          (Finset.Icc (-((ns k : ℤ))) (ns k : ℤ)) α] with t hlim hg_t h_sl
      have hbd_t : ∀ n : ℤ, ‖α n * Gabor.translateFun (β * n) (dualGaussianPhi σ β) t‖ ≤
          ((C₀ * Mφ * Iφ) * (Kd * Real.exp (νd * |t|))) * (Real.exp (-νd * β)) ^ n.natAbs :=
        fun n ↦ by
          rw [norm_mul]
          exact (mul_le_mul (hα_bd n) (exp_decay_shift_on_Icc hKd.le hνd hβ hd_decay
            (Set.mem_Icc.mpr ⟨neg_abs_le t, le_abs_self t⟩) n) (norm_nonneg _)
            (by positivity)).trans_eq (by ring)
      have hpt_lim : Tendsto (fun L : ℕ ↦ ∑ n ∈ Finset.Icc (-(L : ℤ)) (L : ℤ),
          α n * Gabor.translateFun (β * n) (dualGaussianPhi σ β) t) atTop (𝓝 (H t)) := by
        rw [tendsto_iff_dist_tendsto_zero]
        have hr_lt : Real.exp (-νd * β) < 1 :=
          Real.exp_lt_one_iff.mpr (mul_neg_of_neg_of_pos (neg_lt_zero.mpr hνd) hβ)
        refine squeeze_zero (fun _ ↦ dist_nonneg) (fun L ↦ ?_)
          (tendsto_geom_tail_zero ((C₀ * Mφ * Iφ) * (Kd * Real.exp (νd * |t|)))
            (Real.exp_pos _).le hr_lt)
        rw [dist_comm, dist_eq_norm]
        exact norm_tsum_sub_Icc_le_geom (hr0 := (Real.exp_pos _).le) hr_lt hbd_t L
      have hgMLp_t : (gMLp : ℝ → ℂ) t = gM M t := hg_t
      exact tendsto_nhds_unique (hpt_lim.comp hns_mono.tendsto_atTop)
        (by rw [← hgMLp_t]; exact hlim.congr fun k ↦ h_sl k)
    have hH_cont : Continuous H := by
      rw [continuous_iff_continuousAt]; intro t₀
      let R : ℝ := |t₀| + 1
      have hr_lt : Real.exp (-νd * β) < 1 :=
        Real.exp_lt_one_iff.mpr (mul_neg_of_neg_of_pos (neg_lt_zero.mpr hνd) hβ)
      have hN := (summable_geometric_of_lt_one (Real.exp_pos _).le hr_lt).mul_left
        ((C₀ * Mφ * Iφ) * (Kd * Real.exp (νd * R)))
      have hu_sum : Summable fun n : ℤ ↦
          ((C₀ * Mφ * Iφ) * (Kd * Real.exp (νd * R))) * (Real.exp (-νd * β)) ^ n.natAbs :=
        summable_int_iff_summable_nat_and_neg.mpr
          ⟨by simpa only [Int.natAbs_natCast] using hN,
            by simpa only [Int.natAbs_neg, Int.natAbs_natCast] using hN⟩
      have hterm_cont : ∀ n : ℤ, ContinuousOn
          (fun t : ℝ ↦ α n * Gabor.translateFun (β * n) (dualGaussianPhi σ β) t)
          (Set.Ioo (t₀ - 1) (t₀ + 1)) := fun n ↦ by
        simp_rw [Gabor.translateFun_apply]
        have hc : Continuous fun t : ℝ ↦ α n * dualGaussianPhi σ β (t - β * (n : ℝ)) :=
          continuous_const.mul ((continuous_dualGaussianPhi hσ hβ).comp
            (continuous_id.sub continuous_const))
        exact hc.continuousOn
      have hmem_nhds : Set.Ioo (t₀ - 1) (t₀ + 1) ∈ 𝓝 t₀ :=
        isOpen_Ioo.mem_nhds ⟨by linarith, by linarith⟩
      refine (continuousOn_tsum hterm_cont hu_sum fun n t ht ↦ ?_).continuousAt hmem_nhds
      rw [norm_mul]
      exact (mul_le_mul (hα_bd n) (exp_decay_shift_on_Icc (s := R) hKd.le hνd hβ hd_decay
        ⟨by linarith [ht.1, neg_abs_le t₀], by linarith [ht.2, le_abs_self t₀]⟩ n)
        (norm_nonneg _) (by positivity)).trans_eq (by ring)
    exact congrFun (((hgM_cont M).ae_eq_iff_eq (μ := volume) hH_cont).mp hH_ae.symm)
  intro ε hε
  let W_tail : ℝ := (C₀ * Mφ * Iφ) * (Kd * Real.exp (νd * s))
  let rd : ℝ := Real.exp (-νd * β)
  have hrd1 : rd < 1 := Real.exp_lt_one_iff.mpr (by nlinarith)
  have hev_tail : ∀ᶠ L : ℕ in atTop, 2 * (W_tail * rd ^ (L + 1) / (1 - rd)) ≤ ε / 3 := by
    have h0 := (tendsto_geom_tail_zero W_tail (Real.exp_pos _).le hrd1).eventually
      (gt_mem_nhds (by positivity : 0 < ε / 3))
    exact h0.mono fun _ h ↦ h.le
  obtain ⟨L₀, hL₀⟩ := eventually_atTop.1 hev_tail
  refine ⟨L₀, fun L hL ↦ ?_⟩
  have htail_bound : 2 * (W_tail * rd ^ (L + 1) / (1 - rd)) ≤ ε / 3 := hL₀ L hL
  let W_f : ℝ := C₀ * (Real.exp (σ ^ 2 / 2) * Real.exp (1 * s))
  let rf : ℝ := Real.exp (-1 * β)
  have hrf1 : rf < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hev_f : ∀ᶠ M : ℕ in atTop, 2 * (W_f * rf ^ (M + 1) / (1 - rf)) ≤ ε / 3 := by
    have h0 := (tendsto_geom_tail_zero W_f (Real.exp_pos _).le hrf1).eventually
      (gt_mem_nhds (by positivity : 0 < ε / 3))
    exact h0.mono fun _ h ↦ h.le
  let N_card : ℝ := ((Finset.Icc (-(L : ℤ)) (L : ℤ)).card : ℝ)
  have hN_nonneg : 0 ≤ N_card := Nat.cast_nonneg _
  have hcard_pos : 0 < N_card + 1 := add_pos_of_nonneg_of_pos hN_nonneg zero_lt_one
  have hKd_pos : 0 < Kd + 1 := add_pos hKd zero_lt_one
  have hdenom_pos : 0 < 3 * (N_card + 1) * (Kd + 1) :=
    mul_pos (mul_pos (by norm_num) hcard_pos) hKd_pos
  let δ_fin : ℝ := ε / (3 * (N_card + 1) * (Kd + 1))
  have hδ_fin : 0 < δ_fin := div_pos hε hdenom_pos
  have hev_n : ∀ n ∈ Finset.Icc (-(L : ℤ)) (L : ℤ), ∀ᶠ M : ℕ in atTop,
      ‖(∫ u : ℝ, gM M u * star (Gabor.translateFun (β * n) (gaussianPhi σ) u)) -
        (∫ u : ℝ, f u * star (Gabor.translateFun (β * n) (gaussianPhi σ) u))‖ ≤ δ_fin := by
    intro n _
    have hstar_cont := continuous_star_translate_gaussianPhi σ β n
    have htend := tendsto_integral_of_dominated_convergence
      (fun u : ℝ ↦ (C₀ * Mφ) * ‖gaussianPhi σ (u - β * n)‖)
      (fun M ↦ ((hgM_cont M).mul hstar_cont).aestronglyMeasurable)
      (((integrable_gaussianPhi hσ).norm.comp_sub_right (β * n)).const_mul _)
      (fun M ↦ Eventually.of_forall fun u ↦ by
        rw [Pi.mul_apply, norm_mul, norm_star, Gabor.translateFun_apply]
        exact mul_le_mul_of_nonneg_right (hgM_unif M u) (norm_nonneg _))
      (Eventually.of_forall fun u ↦
        (tendsto_partial_gaussianPhi hσ hβ hC₀ hc_bd hsum_f u).mul_const _)
    obtain ⟨M₀, hM₀⟩ := (Metric.tendsto_atTop.1 htend) δ_fin hδ_fin
    exact eventually_atTop.2 ⟨M₀, fun M hM ↦ by
      have h0 := hM₀ M hM; rw [dist_eq_norm] at h0; exact h0.le⟩
  obtain ⟨M, hM_f, hM_n⟩ :=
    (hev_f.and (finset_eventually_all (Finset.Icc (-(L : ℤ)) (L : ℤ)) hev_n)).exists
  intro t ht
  let S_g : ℂ := ∑ n ∈ Finset.Icc (-(L : ℤ)) (L : ℤ),
    (∫ u : ℝ, gM M u * star (Gabor.translateFun (β * n) (gaussianPhi σ) u)) *
      Gabor.translateFun (β * n) (dualGaussianPhi σ β) t
  let S_f : ℂ := ∑ n ∈ Finset.Icc (-(L : ℤ)) (L : ℤ),
    (∫ u : ℝ, f u * star (Gabor.translateFun (β * n) (gaussianPhi σ) u)) *
      Gabor.translateFun (β * n) (dualGaussianPhi σ β) t
  have hterm1 : ‖f t - gM M t‖ ≤ ε / 3 := by
    have hsum_tr : HasSum (fun m : ℤ ↦ c m * Gabor.translateFun (β * m) (gaussianPhi σ) t)
        (f t) := (hsum_f t).congr_fun fun m ↦ by rw [Gabor.translateFun_apply]
    rw [← hsum_tr.tsum_eq]
    have hbd1 : ∀ m : ℤ,
        ‖c m * Gabor.translateFun (β * m) (gaussianPhi σ) t‖ ≤ W_f * rf ^ m.natAbs := fun m ↦ by
      rw [norm_mul]
      exact (mul_le_mul (hc_bd m)
        (exp_decay_shift_on_Icc (Real.exp_pos _).le zero_lt_one hβ (norm_gaussianPhi_le_exp hσ)
          ht m) (norm_nonneg _) hC₀).trans_eq (by dsimp only [W_f, rf]; ring)
    exact (norm_tsum_sub_Icc_le_geom (hr0 := (Real.exp_pos _).le) hrf1 hbd1 M).trans hM_f
  have hterm2 : ‖gM M t - S_g‖ ≤ ε / 3 := by
    dsimp only [S_g]; rw [hgM_bio M t]
    have hbd2 : ∀ n : ℤ,
        ‖(∫ u : ℝ, gM M u * star (Gabor.translateFun (β * n) (gaussianPhi σ) u)) *
          Gabor.translateFun (β * n) (dualGaussianPhi σ β) t‖ ≤ W_tail * rd ^ n.natAbs :=
      fun n ↦ by
        rw [norm_mul]
        exact (mul_le_mul
          (norm_inner_gaussianPhi_le β hσ (hgM_cont M).aestronglyMeasurable (hgM_unif M) n)
          (exp_decay_shift_on_Icc hKd.le hνd hβ hd_decay ht n)
          (norm_nonneg _) (by positivity)).trans_eq (by dsimp only [W_tail, rd]; ring)
    exact (norm_tsum_sub_Icc_le_geom (hr0 := (Real.exp_pos _).le) hrd1 hbd2 L).trans htail_bound
  have hterm3 : ‖S_g - S_f‖ ≤ ε / 3 := by
    dsimp only [S_g, S_f]; rw [← Finset.sum_sub_distrib]
    refine (norm_sum_le _ _).trans ?_
    have hd_sup : ∀ n : ℤ, ‖Gabor.translateFun (β * n) (dualGaussianPhi σ β) t‖ ≤ Kd + 1 :=
      fun n ↦ by
        rw [Gabor.translateFun_apply]
        have hexp1 : Real.exp (-νd * |t - β * n|) ≤ 1 := Real.exp_le_one_iff.mpr
          (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hνd.le) (abs_nonneg _))
        nlinarith [hd_decay (t - β * n), mul_le_of_le_one_right hKd.le hexp1]
    have hsum_le : (∑ n ∈ Finset.Icc (-(L : ℤ)) (L : ℤ),
          ‖(∫ u : ℝ, gM M u * star (Gabor.translateFun (β * n) (gaussianPhi σ) u)) *
              Gabor.translateFun (β * n) (dualGaussianPhi σ β) t -
            (∫ u : ℝ, f u * star (Gabor.translateFun (β * n) (gaussianPhi σ) u)) *
              Gabor.translateFun (β * n) (dualGaussianPhi σ β) t‖) ≤
        N_card * (δ_fin * (Kd + 1)) := by
      have h1 : (∑ n ∈ Finset.Icc (-(L : ℤ)) (L : ℤ),
            ‖(∫ u : ℝ, gM M u * star (Gabor.translateFun (β * n) (gaussianPhi σ) u)) *
                Gabor.translateFun (β * n) (dualGaussianPhi σ β) t -
              (∫ u : ℝ, f u * star (Gabor.translateFun (β * n) (gaussianPhi σ) u)) *
                Gabor.translateFun (β * n) (dualGaussianPhi σ β) t‖) ≤
          ∑ _n ∈ Finset.Icc (-(L : ℤ)) (L : ℤ), δ_fin * (Kd + 1) :=
        Finset.sum_le_sum fun n hn ↦ by
          rw [← sub_mul, norm_mul]
          exact mul_le_mul (hM_n n hn) (hd_sup n) (norm_nonneg _) hδ_fin.le
      exact h1.trans_eq (by rw [Finset.sum_const, nsmul_eq_mul])
    have hprod_eq : (N_card + 1) * (δ_fin * (Kd + 1)) = ε / 3 := by
      dsimp only [δ_fin]
      have h1 := hcard_pos.ne'
      have h2 := hKd_pos.ne'
      calc (N_card + 1) * (ε / (3 * (N_card + 1) * (Kd + 1)) * (Kd + 1))
          = ε * ((N_card + 1) * (Kd + 1)) / (3 * ((N_card + 1) * (Kd + 1))) := by ring
        _ = ε / 3 := by
            rw [mul_div_mul_right _ _ (mul_ne_zero h1 h2)]
    exact hsum_le.trans
      ((mul_le_mul_of_nonneg_right (by linarith) (mul_nonneg hδ_fin.le hKd_pos.le)).trans_eq
        hprod_eq)
  have htri1 := norm_sub_le_norm_sub_add_norm_sub (f t) (gM M t) S_f
  have htri2 := norm_sub_le_norm_sub_add_norm_sub (gM M t) S_g S_f
  change ‖f t - S_f‖ ≤ ε
  linarith

/-- Pointwise biorthogonal series expansion for every $f \in V_\beta^\infty(\varphi^\sigma)$. -/
theorem hasSum_biorthogonal_gaussianPhi_of_inShiftSpace {σ β : ℝ} (hσ : 0 < σ) (hβ : 0 < β)
    {f : ℝ → ℂ} (hf : InShiftSpace ⊤ β (gaussianPhi σ) f) (t : ℝ) :
    HasSum (fun n : ℤ ↦
        (∫ u : ℝ, f u * star (Gabor.translateFun (β * n) (gaussianPhi σ) u)) *
          Gabor.translateFun (β * n) (dualGaussianPhi σ β) t)
      (f t) := by
  obtain ⟨_, C₀, Mφ, hC₀, hMφ0, _, _, hf_meas, hf_unif, _⟩ :=
    exists_inShiftSpace_top_bounds hσ hβ hf
  obtain ⟨Kd, hKd, νd, hνd, hd_decay⟩ := exists_exp_decay_dualGaussianPhi hσ hβ
  let W : ℝ := (C₀ * Mφ * ∫ u : ℝ, ‖gaussianPhi σ u‖) * (Kd * Real.exp (νd * |t|))
  let rd : ℝ := Real.exp (-νd * β)
  have hrd1 : rd < 1 := Real.exp_lt_one_iff.mpr (by nlinarith)
  have hbd_n : ∀ n : ℤ,
      ‖(∫ u : ℝ, f u * star (Gabor.translateFun (β * n) (gaussianPhi σ) u)) *
        Gabor.translateFun (β * n) (dualGaussianPhi σ β) t‖ ≤ W * rd ^ n.natAbs := fun n ↦ by
    rw [norm_mul]
    exact (mul_le_mul (norm_inner_gaussianPhi_le β hσ hf_meas hf_unif n)
      (exp_decay_shift_on_Icc hKd.le hνd hβ hd_decay
        (Set.mem_Icc.mpr ⟨neg_abs_le t, le_abs_self t⟩) n)
      (norm_nonneg _)
      (mul_nonneg (mul_nonneg hC₀ hMφ0) (integral_nonneg fun _ ↦ norm_nonneg _))).trans_eq
      (by dsimp only [W, rd]; ring)
  have hN := (summable_geometric_of_lt_one (Real.exp_pos _).le hrd1).mul_left W
  have hsum_term : Summable fun n : ℤ ↦
      (∫ u : ℝ, f u * star (Gabor.translateFun (β * n) (gaussianPhi σ) u)) *
        Gabor.translateFun (β * n) (dualGaussianPhi σ β) t :=
    (summable_int_iff_summable_nat_and_neg.mpr
      ⟨by simpa only [Int.natAbs_natCast] using hN,
        by simpa only [Int.natAbs_neg, Int.natAbs_natCast] using hN⟩).of_norm_bounded hbd_n
  refine hsum_term.hasSum_iff.mpr ?_
  have hunif := prop_V_2_V_inf hσ hβ hf (|t| + 1)
  have hlim_sub : Tendsto (fun L : ℕ ↦ ∑ n ∈ Finset.Icc (-(L : ℤ)) (L : ℤ),
      (∫ u : ℝ, f u * star (Gabor.translateFun (β * n) (gaussianPhi σ) u)) *
        Gabor.translateFun (β * n) (dualGaussianPhi σ β) t) atTop (𝓝 (f t)) := by
    rw [Metric.tendsto_atTop]; intro ε hε
    obtain ⟨L₀, hL₀⟩ := hunif (ε / 2) (half_pos hε)
    refine ⟨L₀, fun L hL ↦ ?_⟩; rw [dist_comm, dist_eq_norm]
    exact (hL₀ L hL t ⟨by linarith [neg_abs_le t], by linarith [le_abs_self t]⟩).trans_lt
      (half_lt_self hε)
  have hlim_tsum : Tendsto (fun L : ℕ ↦ ∑ n ∈ Finset.Icc (-(L : ℤ)) (L : ℤ),
      (∫ u : ℝ, f u * star (Gabor.translateFun (β * n) (gaussianPhi σ) u)) *
        Gabor.translateFun (β * n) (dualGaussianPhi σ β) t) atTop
      (𝓝 (∑' n : ℤ, (∫ u : ℝ, f u * star (Gabor.translateFun (β * n) (gaussianPhi σ) u)) *
        Gabor.translateFun (β * n) (dualGaussianPhi σ β) t)) := by
    rw [tendsto_iff_dist_tendsto_zero]
    refine squeeze_zero (fun _ ↦ dist_nonneg) (fun L ↦ ?_)
      (tendsto_geom_tail_zero W (Real.exp_pos _).le hrd1)
    rw [dist_comm, dist_eq_norm]
    exact norm_tsum_sub_Icc_le_geom (hr0 := (Real.exp_pos _).le) hrd1 hbd_n L
  exact tendsto_nhds_unique hlim_tsum hlim_sub

/-- Pointwise biorthogonal series expansion in $V_{\beta/2}^\infty(\varphi^\sigma_\omega)$ using
the explicit tensor dual generator `dualTensorGaussian σ β ω`. -/
theorem hasSum_biorthogonal_tensorProd_gaussianPhi {σ β : ℝ} (hσ : 0 < σ) (hβ : 0 < β) (ω : ℝ)
    {g : ℝ → ℂ} (hg : InShiftSpace ⊤ (β / 2) (tensorProd (gaussianPhi σ) ω) g) (t : ℝ) :
    HasSum (fun n : ℤ ↦
        (∫ u : ℝ, g u * star (Gabor.translateFun (β / 2 * n) (tensorProd (gaussianPhi σ) ω) u)) *
          Gabor.translateFun (β / 2 * n) (dualTensorGaussian σ β ω) t)
      (g t) := by
  have hσ' : 0 < σ / Real.sqrt 2 := div_pos hσ (Real.sqrt_pos.mpr zero_lt_two)
  have hβ' : 0 < β / 2 := half_pos hβ
  let κ : ℂ := ((Real.exp (-ω ^ 2 / (4 * σ ^ 2)) : ℝ) : ℂ)
  let κ_inv : ℂ := ((Real.exp (ω ^ 2 / (4 * σ ^ 2)) : ℝ) : ℂ)
  have hκ_mul : κ * κ_inv = 1 := by
    dsimp only [κ, κ_inv]
    rw [← Complex.ofReal_mul, ← Real.exp_add, neg_div, neg_add_cancel, Real.exp_zero,
      Complex.ofReal_one]
  let f : ℝ → ℂ := fun u ↦ κ_inv * g (u + ω / 2)
  have hf : InShiftSpace ⊤ (β / 2) (gaussianPhi (σ / Real.sqrt 2)) f := by
    obtain ⟨c, hc_inf, hsum_g⟩ := hg
    refine ⟨c, hc_inf, fun u ↦ ?_⟩
    have h0 := (hsum_g (u + ω / 2)).mul_left κ_inv
    refine h0.congr_fun fun n ↦ ?_
    rw [tensorProd_gaussianPhi hσ.ne' ω, Gabor.translateFun_apply,
      show u + ω / 2 - β / 2 * (n : ℝ) - ω / 2 = u - β / 2 * (n : ℝ) by ring]
    rw [mul_left_comm κ_inv (c n), ← mul_assoc κ_inv κ, mul_comm κ_inv κ, hκ_mul, one_mul]
  have hmul := (hasSum_biorthogonal_gaussianPhi_of_inShiftSpace hσ' hβ' hf (t - ω / 2)).mul_left κ
  rw [show κ * f (t - ω / 2) = g t by
    dsimp only [f]; rw [sub_add_cancel, ← mul_assoc, hκ_mul, one_mul]] at hmul
  refine hmul.congr_fun fun n ↦ ?_
  have hdual_shift : Gabor.translateFun (β / 2 * n) (dualTensorGaussian σ β ω) t =
      κ_inv * Gabor.translateFun (β / 2 * n)
        (dualGaussianPhi (σ / Real.sqrt 2) (β / 2)) (t - ω / 2) := by
    rw [Gabor.translateFun_apply, Gabor.translateFun_apply, dualTensorGaussian_def,
      dualGaussianPhi_def, Gabor.translateFun_apply,
      show dualLambda (σ / Real.sqrt 2) (β / 2) = tensorDualLambda σ β by
        funext x; rw [dualLambda_eq_tensorDualLambda]; congr 1
        · rw [mul_div_cancel₀ _ (Real.sqrt_pos.mpr zero_lt_two).ne']
        · ring,
      Complex.ofReal_mul, show t - β / 2 * (n : ℝ) - ω / 2 = t - ω / 2 - β / 2 * (n : ℝ) by ring]
    dsimp only [κ_inv]; ring
  have hint_rel : (∫ u : ℝ, g u *
        star (Gabor.translateFun (β / 2 * n) (tensorProd (gaussianPhi σ) ω) u)) =
      (κ * star κ) * ∫ u : ℝ, f u *
        star (Gabor.translateFun (β / 2 * n) (gaussianPhi (σ / Real.sqrt 2)) u) := by
    rw [← integral_add_right_eq_self _ (ω / 2), ← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun u ↦ ?_)
    dsimp only
    have hg_u : g (u + ω / 2) = κ * f u := by
      dsimp only [f]; rw [← mul_assoc, hκ_mul, one_mul]
    rw [hg_u, Gabor.translateFun_apply, Gabor.translateFun_apply,
      tensorProd_gaussianPhi hσ.ne' ω (u + ω / 2 - β / 2 * n), Gabor.translateFun_apply,
      star_mul', show u + ω / 2 - β / 2 * (n : ℝ) - ω / 2 = u - β / 2 * (n : ℝ) by ring]
    dsimp only [κ]; ring
  have hstar_κ : star κ = κ := by dsimp only [κ]; rw [Complex.star_def, Complex.conj_ofReal]
  rw [hint_rel, hdual_shift, hstar_κ]
  calc (κ * κ * ∫ u : ℝ, f u *
        star (Gabor.translateFun (β / 2 * n) (gaussianPhi (σ / Real.sqrt 2)) u)) *
        (κ_inv * Gabor.translateFun (β / 2 * n)
          (dualGaussianPhi (σ / Real.sqrt 2) (β / 2)) (t - ω / 2))
      = (κ * κ_inv) * (κ * ((∫ u : ℝ, f u *
          star (Gabor.translateFun (β / 2 * n) (gaussianPhi (σ / Real.sqrt 2)) u)) *
          Gabor.translateFun (β / 2 * n)
            (dualGaussianPhi (σ / Real.sqrt 2) (β / 2)) (t - ω / 2))) := by ring
    _ = _ := by rw [hκ_mul, one_mul]

end Papers.arxiv_2109_02494
end

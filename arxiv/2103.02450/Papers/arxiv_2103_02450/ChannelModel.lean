module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chao Zhang, Wenqiang Yi, Yuanwei Liu, Qiang
   Wang, "Multi-cell NOMA: Coherent Reconfigurable Intelligent Surfaces Model With Stochastic
   Geometry", arXiv:2103.02450 (v1), https://arxiv.org/abs/2103.02450. Original paper copyright
   (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.Independence.Integration
public import Papers.arxiv_2103_02450.SystemModel
public import TauCeti.Analysis.SpecialFunctions.Erf.Basic

import Mathlib.Analysis.Convolution
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Convolution.Density
import TauCeti.Probability.Independence.ConvolutionPower

/-!
# RIS-Aided Coherent Channel Model: Exact Laplace Transform and Gamma Fit

This module formalizes Section III and Appendix A of `arXiv:2103.02450v1` (*Multi-cell NOMA:
Coherent Reconfigurable Intelligent Surfaces Model With Stochastic Geometry*):

1. **Coherent RIS-aided channel model** (Section III, Eqs. (13)–(14)):
   - Equivalent complex channel `equivalentChannelBU` ($g_{BU} = \sqrt{C_t d_t^{-\alpha_t}} f_{BU}$)
     and small-scale fading `smallScaleFadingBU` ($f_{BU}$).
   - Exact coherent power formula `norm_sq_equivalentChannelBU_coherent` (Eq. (14)): under passive
     beamforming phase alignment $\vartheta_i + \theta_{BR,i} = \theta_{BU} = \theta$,
     $\|g_{BU}\|^2 = C_t d_t^{-\alpha_t} \left(\sum_{i=1}^n A\beta_i c_{BR,i} + c_{BU}\right)^2$.
   - Passive beamforming optimality `norm_sq_equivalentChannelBU_le_coherentChannelPower`: coherent
     phase alignment maximizes $\|g_{BU}\|^2$ over all phase configurations.
2. **Exact power-domain channel distribution via Laplace transform** (Theorem 1, ``,
   Eq. (15) and Appendix A, Eqs. (A.1)–(A.4)):
   - Special case of Tricomi's confluent hypergeometric function `tricomiPsiOneHalf`
     ($\Psi(1, 1/2; z) = 2 - 2\exp(z)\sqrt{\pi}\sqrt{z}\mathrm{erfc}(\sqrt{z})$), proved equal to
     Tricomi's canonical integral representation in `tricomiPsiOneHalf_eq_integral`.
   - Parabolic cylinder function `parabolicCylinderNegTwo` ($D_{-2}$) defined via Whittaker's
     canonical integral representation, with closed-form evaluation
     `parabolicCylinderNegTwo_eq_half_exp_tricomiPsiOneHalf` and
     `parabolicCylinderNegTwo_div_sqrt_two`.
   - Closed-form Laplace transform of the Rayleigh fading PDF and measure
     `laplace_rayleighPdf_eq_half_tricomiPsiOneHalf`, `integral_exp_neg_rayleighMeasure`, and
     `laplace_rayleighPdf_eq_gamma_two_mul_parabolicCylinderNegTwo` (Eqs. (A.3)–(A.4)).
   - $K$-fold product Laplace transform `laplace_sum_iid_rayleigh_eq` for the sum
     $S_K = \sum_{k=1}^K c_k$ of $K = n + 1$ i.i.d. Rayleigh fading amplitudes (Eq. (A.2)).
   - Nonnegative-support Rayleigh amplitude PDF `rayleighPdfPos` defined as
     `ProbabilityTheory.rayleighPDFReal (1 / Real.sqrt 2)` (matching the canonical law
     `rayleighMeasure = ProbabilityTheory.rayleighMeasure (1 / Real.sqrt 2)` from
     `PaperLib.Probability.Distributions.Rayleigh`), explicit $K$-fold convolution density
     `rayleighSumPdf` of $S_K$, its law identification `map_sum_iid_rayleighMeasure` and Laplace
     transform `laplace_rayleighSumPdf_eq`, the power-domain quadratic transformation density
     `channelPowerPdfFromSumPdf`, and the unified Theorem 1 CDF/law results
     `theorem1_channelPower_cdf_eq_integral` and `hasLaw_channelPower_density` (Eq. (15)).
3. **Gamma distribution model for small-scale RIS fading power** (Corollary 1, ``,
   Eqs. (16)–(17) and Section V):
   - Small-scale fading power PDF `fadingPowerGammaPdf` (Eq. (16)) and CDF `fadingPowerGammaCdf`
     (Eq. (17)), bridged to `ProbabilityTheory.gammaPDFReal a b⁻¹`,
     `TauCeti.regularizedGamma a (x / b)`, and `ProbabilityTheory.gammaMeasure a b⁻¹`.
   - Derivative, integral, normalization, moment-generating/Laplace transform
     `laplace_fadingPowerGammaPdf` ($\int_0^\infty f_{|f_{BU}|^2}(x) e^{-sx}\,dx = (1 + bs)^{-a}$),
     and Section V monotonicity properties in the threshold $x$, scale $b$, and shape $a$.

## Main declarations

* `Papers.arxiv_2103_02450.smallScaleFadingBU`, `Papers.arxiv_2103_02450.equivalentChannelBU`,
  `Papers.arxiv_2103_02450.coherentFadingAmplitude`,
  `Papers.arxiv_2103_02450.coherentChannelPower`,
  `Papers.arxiv_2103_02450.norm_sq_equivalentChannelBU_coherent`,
  `Papers.arxiv_2103_02450.norm_sq_equivalentChannelBU_le_coherentChannelPower`.
* `Papers.arxiv_2103_02450.channelScaleLambda`, `Papers.arxiv_2103_02450.tricomiPsiOneHalf`,
  `Papers.arxiv_2103_02450.tricomiPsiOneHalf_eq_integral`,
  `Papers.arxiv_2103_02450.parabolicCylinderNegTwo`,
  `Papers.arxiv_2103_02450.parabolicCylinderNegTwo_eq_half_exp_tricomiPsiOneHalf`,
  `Papers.arxiv_2103_02450.rayleighSumLaplaceTransform`,
  `Papers.arxiv_2103_02450.rayleighPdfPos`, `Papers.arxiv_2103_02450.rayleighSumPdf`,
  `Papers.arxiv_2103_02450.channelPowerPdfFromSumPdf`.
* `Papers.arxiv_2103_02450.laplace_rayleighPdf_eq_half_tricomiPsiOneHalf`,
  `Papers.arxiv_2103_02450.integral_exp_neg_rayleighMeasure`,
  `Papers.arxiv_2103_02450.laplace_rayleighPdf_eq_gamma_two_mul_parabolicCylinderNegTwo`,
  `Papers.arxiv_2103_02450.laplace_sum_iid_rayleigh_eq`,
  `Papers.arxiv_2103_02450.map_sum_iid_rayleighMeasure`,
  `Papers.arxiv_2103_02450.laplace_rayleighSumPdf_eq`,
  `Papers.arxiv_2103_02450.theorem1_channelPower_cdf_eq_integral`,
  `Papers.arxiv_2103_02450.hasLaw_channelPower_density`,
  `Papers.arxiv_2103_02450.hasDerivAt_channelPowerCdfFromSumCdf`,
  `Papers.arxiv_2103_02450.integral_channelPowerPdfFromSumPdf`.
* `Papers.arxiv_2103_02450.fadingPowerGammaPdf`, `Papers.arxiv_2103_02450.fadingPowerGammaCdf`,
  `Papers.arxiv_2103_02450.fadingPowerGammaPdf_eq_gammaPDFReal`,
  `Papers.arxiv_2103_02450.fadingPowerGammaCdf_eq_cdf_gammaMeasure`,
  `Papers.arxiv_2103_02450.hasDerivAt_fadingPowerGammaCdf`,
  `Papers.arxiv_2103_02450.integral_fadingPowerGammaPdf`,
  `Papers.arxiv_2103_02450.laplace_fadingPowerGammaPdf`,
  `Papers.arxiv_2103_02450.fadingPowerGammaCdf_strictAntiOn_scale`,
  `Papers.arxiv_2103_02450.fadingPowerGammaCdf_add_one_lt`.

## Source correspondence

* `double.tex` (Section III, lines 185–223, and Appendix A, lines
  366–393):
  - Eq. (13) (lines 191–194): `smallScaleFadingBU`, `equivalentChannelBU`.
  - Eq. (14) (line 199): `coherentFadingAmplitude`, `coherentChannelPower`,
    `norm_sq_equivalentChannelBU_coherent`, `norm_sq_equivalentChannelBU_le_coherentChannelPower`.
  - Theorem 1 (``, Eq. (15), lines 202–211) and Appendix A (lines 366–393):
    `channelScaleLambda`, `tricomiPsiOneHalf`, `tricomiPsiOneHalf_eq_integral`,
    `parabolicCylinderNegTwo`, `parabolicCylinderNegTwo_eq_half_exp_tricomiPsiOneHalf`,
    `rayleighSumLaplaceTransform`, `rayleighPdfPos`, `rayleighSumPdf`, `channelPowerPdfFromSumPdf`,
    `laplace_rayleighPdf_eq_half_tricomiPsiOneHalf`, `integral_exp_neg_rayleighMeasure`,
    `laplace_rayleighPdf_eq_gamma_two_mul_parabolicCylinderNegTwo`,
    `laplace_sum_iid_rayleigh_eq`, `map_sum_iid_rayleighMeasure`, `laplace_rayleighSumPdf_eq`,
    `theorem1_channelPower_cdf_eq_integral`, `hasLaw_channelPower_density`,
    `hasDerivAt_channelPowerCdfFromSumCdf`, `integral_channelPowerPdfFromSumPdf`.
  - Corollary 1 (``, Eqs. (16)–(17), lines 215–222) and Section V (line 353):
    `fadingPowerGammaPdf`, `fadingPowerGammaCdf`, `fadingPowerGammaPdf_eq_gammaPDFReal`,
    `fadingPowerGammaCdf_eq_cdf_gammaMeasure`, `hasDerivAt_fadingPowerGammaCdf`,
    `integral_fadingPowerGammaPdf`, `laplace_fadingPowerGammaPdf`,
    `fadingPowerGammaCdf_strictAntiOn_scale`, `fadingPowerGammaCdf_add_one_lt`.

## Formalization notes

None in Section III or Appendix A (in Appendix A Eq. (A.1), factoring $A\beta$ out of the direct
link $c_{BU}$ is an explicit large-$n$ approximation that holds with exact equality when
$A\beta = 1$).
-/

public section

noncomputable section

open Filter Finset MeasureTheory ProbabilityTheory Real Set
open scoped Convolution ENNReal ProbabilityTheory Topology

namespace Papers.arxiv_2103_02450

/-! ### 1. Coherent RIS-Aided Equivalent Channel Model -/

/-- Small-scale complex fading $f_{BU} = A \sum_{i=1}^n \beta_i c_{BR,i}
\exp(-j(\vartheta_i + \theta_{BR,i})) + c_{BU}\exp(-j\theta_{BU})$ for the RIS-aided channel
(Eq. (13)). -/
def smallScaleFadingBU {n : ℕ} (A : ℝ) (β c_BR ϑ θ_BR : Fin n → ℝ) (c_BU θ_BU : ℝ) : ℂ :=
  (A : ℂ) *
      (∑ i : Fin n,
        (β i * c_BR i : ℂ) * Complex.exp (-Complex.I * ((ϑ i + θ_BR i : ℝ) : ℂ))) +
    (c_BU : ℂ) * Complex.exp (-Complex.I * (θ_BU : ℂ))

theorem smallScaleFadingBU_def {n : ℕ} (A : ℝ) (β c_BR ϑ θ_BR : Fin n → ℝ) (c_BU θ_BU : ℝ) :
    smallScaleFadingBU A β c_BR ϑ θ_BR c_BU θ_BU =
      (A : ℂ) *
          (∑ i : Fin n,
            (β i * c_BR i : ℂ) * Complex.exp (-Complex.I * ((ϑ i + θ_BR i : ℝ) : ℂ))) +
        (c_BU : ℂ) * Complex.exp (-Complex.I * (θ_BU : ℂ)) := by
  rfl

/-- Equivalent complex channel $g_{BU} = \sqrt{C_t d_t^{-\alpha_t}} f_{BU}$ between the typical
user and its associated base station (Eq. (13)). -/
def equivalentChannelBU {n : ℕ} (C_t d_t α_t A : ℝ) (β c_BR ϑ θ_BR : Fin n → ℝ)
    (c_BU θ_BU : ℝ) : ℂ :=
  (Real.sqrt (C_t * d_t ^ (-α_t)) : ℂ) * smallScaleFadingBU A β c_BR ϑ θ_BR c_BU θ_BU

theorem equivalentChannelBU_def {n : ℕ} (C_t d_t α_t A : ℝ) (β c_BR ϑ θ_BR : Fin n → ℝ)
    (c_BU θ_BU : ℝ) :
    equivalentChannelBU C_t d_t α_t A β c_BR ϑ θ_BR c_BU θ_BU =
      (Real.sqrt (C_t * d_t ^ (-α_t)) : ℂ) * smallScaleFadingBU A β c_BR ϑ θ_BR c_BU θ_BU := by
  rfl

/-- Coherent small-scale fading amplitude $\sum_{i=1}^n A \beta_i c_{BR,i} + c_{BU}$ achieved when
all reflected and direct links are aligned to a common phase. -/
def coherentFadingAmplitude {n : ℕ} (A : ℝ) (β c_BR : Fin n → ℝ) (c_BU : ℝ) : ℝ :=
  (∑ i : Fin n, A * β i * c_BR i) + c_BU

theorem coherentFadingAmplitude_def {n : ℕ} (A : ℝ) (β c_BR : Fin n → ℝ) (c_BU : ℝ) :
    coherentFadingAmplitude A β c_BR c_BU = (∑ i : Fin n, A * β i * c_BR i) + c_BU := by
  rfl

/-- Equivalent channel power gain $|g_{BU}|^2 = C_t d_t^{-\alpha_t}\left(\sum_{i=1}^n A\beta_i
c_{BR,i} + c_{BU}\right)^2$ in the perfectly coherent scenario (Eq. (14)). -/
def coherentChannelPower {n : ℕ} (C_t d_t α_t A : ℝ) (β c_BR : Fin n → ℝ) (c_BU : ℝ) : ℝ :=
  C_t * d_t ^ (-α_t) * (coherentFadingAmplitude A β c_BR c_BU) ^ 2

theorem coherentChannelPower_def {n : ℕ} (C_t d_t α_t A : ℝ) (β c_BR : Fin n → ℝ)
    (c_BU : ℝ) :
    coherentChannelPower C_t d_t α_t A β c_BR c_BU =
      C_t * d_t ^ (-α_t) * (coherentFadingAmplitude A β c_BR c_BU) ^ 2 := by
  rfl

/-- Under coherent phase alignment $\vartheta_i + \theta_{BR,i} = \theta_{BU} = \theta$, the
small-scale complex fading factors as `coherentFadingAmplitude` times $\exp(-j\theta)$. -/
theorem smallScaleFadingBU_coherent {n : ℕ} (A : ℝ) (β c_BR ϑ θ_BR : Fin n → ℝ)
    (c_BU θ_BU θ : ℝ) (hφ : ∀ i : Fin n, ϑ i + θ_BR i = θ) (hθ : θ_BU = θ) :
    smallScaleFadingBU A β c_BR ϑ θ_BR c_BU θ_BU =
      (coherentFadingAmplitude A β c_BR c_BU : ℂ) * Complex.exp (-Complex.I * (θ : ℂ)) := by
  rw [smallScaleFadingBU_def, coherentFadingAmplitude_def, hθ]
  have hsum : (∑ i : Fin n,
        (β i * c_BR i : ℂ) * Complex.exp (-Complex.I * ((ϑ i + θ_BR i : ℝ) : ℂ))) =
      (∑ i : Fin n, (β i * c_BR i : ℂ)) * Complex.exp (-Complex.I * (θ : ℂ)) := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [hφ i]
  rw [hsum]
  simp only [Complex.ofReal_add, Complex.ofReal_sum, Complex.ofReal_mul]
  rw [← mul_assoc (A : ℂ), Finset.mul_sum]
  have hfactor : (∑ x : Fin n, (A : ℂ) * ((β x : ℂ) * (c_BR x : ℂ))) =
      ∑ x : Fin n, (A : ℂ) * (β x : ℂ) * (c_BR x : ℂ) :=
    Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hfactor]
  ring

/-- Under coherent phase alignment $\vartheta_i + \theta_{BR,i} = \theta_{BU} = \theta$, the squared
norm $\|f_{BU}\|^2$ equals `(coherentFadingAmplitude A β c_BR c_BU) ^ 2`. -/
theorem norm_sq_smallScaleFadingBU_coherent {n : ℕ} (A : ℝ) (β c_BR ϑ θ_BR : Fin n → ℝ)
    (c_BU θ_BU θ : ℝ) (hφ : ∀ i : Fin n, ϑ i + θ_BR i = θ) (hθ : θ_BU = θ) :
    ‖smallScaleFadingBU A β c_BR ϑ θ_BR c_BU θ_BU‖ ^ 2 =
      (coherentFadingAmplitude A β c_BR c_BU) ^ 2 := by
  rw [smallScaleFadingBU_coherent A β c_BR ϑ θ_BR c_BU θ_BU θ hφ hθ, norm_mul,
    show -Complex.I * (θ : ℂ) = ((-θ : ℝ) : ℂ) * Complex.I by push_cast; ring,
    Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real, Real.norm_eq_abs, sq_abs]

/-- **Coherent channel power identity (Eq. (14))**: when all RIS-reflected links and the direct link
are aligned to a common phase $\vartheta_i + \theta_{BR,i} = \theta_{BU} = \theta$,
$\|g_{BU}\|^2 = C_t d_t^{-\alpha_t}\left(\sum_{i=1}^n A\beta_i c_{BR,i} + c_{BU}\right)^2$. -/
theorem norm_sq_equivalentChannelBU_coherent {n : ℕ} {C_t d_t : ℝ} (hCt : 0 ≤ C_t)
    (hdt : 0 < d_t) (α_t A : ℝ) (β c_BR ϑ θ_BR : Fin n → ℝ) (c_BU θ_BU θ : ℝ)
    (hφ : ∀ i : Fin n, ϑ i + θ_BR i = θ) (hθ : θ_BU = θ) :
    ‖equivalentChannelBU C_t d_t α_t A β c_BR ϑ θ_BR c_BU θ_BU‖ ^ 2 =
      coherentChannelPower C_t d_t α_t A β c_BR c_BU := by
  have hpl : 0 ≤ C_t * d_t ^ (-α_t) := mul_nonneg hCt (Real.rpow_nonneg hdt.le _)
  rw [equivalentChannelBU_def, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs,
    Real.sq_sqrt hpl, norm_sq_smallScaleFadingBU_coherent A β c_BR ϑ θ_BR c_BU θ_BU θ hφ hθ,
    coherentChannelPower_def]

/-- **Passive beamforming optimality**: for arbitrary phases $\vartheta_i, \theta_{BR,i},
\theta_{BU}$ and nonnegative amplitudes, $\|g_{BU}\|^2$ is bounded above by the coherent channel
power `coherentChannelPower`. -/
theorem norm_sq_equivalentChannelBU_le_coherentChannelPower {n : ℕ} {C_t d_t : ℝ}
    (hCt : 0 ≤ C_t) (hdt : 0 < d_t) (α_t : ℝ) {A : ℝ} (hA : 0 ≤ A) {β c_BR : Fin n → ℝ}
    (hβ : ∀ i, 0 ≤ β i) (hcBR : ∀ i, 0 ≤ c_BR i) (ϑ θ_BR : Fin n → ℝ) {c_BU : ℝ}
    (hcBU : 0 ≤ c_BU) (θ_BU : ℝ) :
    ‖equivalentChannelBU C_t d_t α_t A β c_BR ϑ θ_BR c_BU θ_BU‖ ^ 2 ≤
      coherentChannelPower C_t d_t α_t A β c_BR c_BU := by
  have hpl : 0 ≤ C_t * d_t ^ (-α_t) := mul_nonneg hCt (Real.rpow_nonneg hdt.le _)
  rw [equivalentChannelBU_def, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs,
    Real.sq_sqrt hpl, coherentChannelPower_def]
  gcongr
  rw [smallScaleFadingBU_def, coherentFadingAmplitude_def]
  calc ‖(A : ℂ) *
          (∑ i : Fin n,
            (β i * c_BR i : ℂ) * Complex.exp (-Complex.I * ((ϑ i + θ_BR i : ℝ) : ℂ))) +
        (c_BU : ℂ) * Complex.exp (-Complex.I * (θ_BU : ℂ))‖
      ≤ ‖(A : ℂ) *
          (∑ i : Fin n,
            (β i * c_BR i : ℂ) * Complex.exp (-Complex.I * ((ϑ i + θ_BR i : ℝ) : ℂ)))‖ +
        ‖(c_BU : ℂ) * Complex.exp (-Complex.I * (θ_BU : ℂ))‖ := norm_add_le _ _
    _ ≤ A * (∑ i : Fin n, β i * c_BR i) + c_BU := by
      have h1 : ‖(c_BU : ℂ) * Complex.exp (-Complex.I * (θ_BU : ℂ))‖ = c_BU := by
        rw [norm_mul, show -Complex.I * (θ_BU : ℂ) = ((-θ_BU : ℝ) : ℂ) * Complex.I by
          push_cast; ring, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
          Real.norm_of_nonneg hcBU]
      have h2 : ‖(A : ℂ) *
          (∑ i : Fin n,
            (β i * c_BR i : ℂ) * Complex.exp (-Complex.I * ((ϑ i + θ_BR i : ℝ) : ℂ)))‖ ≤
          A * (∑ i : Fin n, β i * c_BR i) := by
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hA]
        gcongr
        refine (norm_sum_le _ _).trans (le_of_eq ?_)
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [← Complex.ofReal_mul, norm_mul,
          show -Complex.I * ((ϑ i + θ_BR i : ℝ) : ℂ) =
            ((-(ϑ i + θ_BR i) : ℝ) : ℂ) * Complex.I by push_cast; ring,
          Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
          Real.norm_of_nonneg (mul_nonneg (hβ i) (hcBR i))]
      linarith
    _ = (∑ i : Fin n, A * β i * c_BR i) + c_BU := by
      rw [Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun i _ ↦ by ring

/-! ### 2. Theorem 1 and Appendix A: Exact Channel Distribution via Laplace Transform -/

/-- Scale parameter $\Lambda = C_t d_t^{-\alpha_t} (A\beta)^2$ from Theorem 1 (line 207). -/
def channelScaleLambda (C_t d_t α_t A β : ℝ) : ℝ :=
  C_t * d_t ^ (-α_t) * (A * β) ^ 2

theorem channelScaleLambda_def (C_t d_t α_t A β : ℝ) :
    channelScaleLambda C_t d_t α_t A β = C_t * d_t ^ (-α_t) * (A * β) ^ 2 := by
  rfl

/-- Under uniform RIS reflection coefficients $\beta_i = \beta$ and $A\beta = 1$ (or when all
$K = n + 1$ sub-links carry weight $A\beta$ as in Appendix A Eq. (A.1)), the coherent channel
power factors as $\Lambda S_K^2$. -/
theorem coherentChannelPower_eq_channelScaleLambda_mul_sq {n : ℕ} (C_t d_t α_t A β : ℝ)
    (c_BR : Fin n → ℝ) (c_BU : ℝ) (hAβ : A * β = 1) :
    coherentChannelPower C_t d_t α_t A (fun _ ↦ β) c_BR c_BU =
      channelScaleLambda C_t d_t α_t A β * ((∑ i : Fin n, c_BR i) + c_BU) ^ 2 := by
  simp only [coherentChannelPower_def, coherentFadingAmplitude_def, channelScaleLambda_def, hAβ,
    one_mul, one_pow, mul_one]

/-- Special case of Tricomi's confluent hypergeometric function
$\Psi\left(1, \frac{1}{2}; z\right) = 2 - 2\exp(z)\sqrt{\pi}\sqrt{z}\mathrm{erfc}(\sqrt{z})$
from Theorem 1. -/
def tricomiPsiOneHalf (z : ℝ) : ℝ :=
  2 - 2 * Real.exp z * Real.sqrt Real.pi * Real.sqrt z * TauCeti.Real.erfc (Real.sqrt z)

theorem tricomiPsiOneHalf_def (z : ℝ) :
    tricomiPsiOneHalf z =
      2 - 2 * Real.exp z * Real.sqrt Real.pi * Real.sqrt z * TauCeti.Real.erfc (Real.sqrt z) := by
  rfl

@[simp, grind =]
theorem tricomiPsiOneHalf_zero : tricomiPsiOneHalf 0 = 2 := by
  simp [tricomiPsiOneHalf_def]

/-- Antiderivative of $t \mapsto \exp(-zt)(1 + t)^{-3/2}$ on $(0, \infty)$ for $z > 0$:
$H(t) = -2(1 + t)^{-1/2}\exp(-zt) - 2\sqrt{\pi}\sqrt{z}\exp(z)\mathrm{erf}(\sqrt{z(1 + t)})$. -/
private def tricomiPsiPrimitive (z t : ℝ) : ℝ :=
  -2 * (1 + t) ^ (-(1 / 2 : ℝ)) * Real.exp (-z * t) -
    2 * Real.sqrt Real.pi * Real.sqrt z * Real.exp z *
      TauCeti.Real.erf (Real.sqrt (z * (1 + t)))

private lemma hasDerivAt_tricomiPsiPrimitive {z t : ℝ} (hz : 0 < z) (ht : 0 < t) :
    HasDerivAt (tricomiPsiPrimitive z)
      (Real.exp (-z * t) * (1 + t) ^ (-(3 / 2 : ℝ))) t := by
  have h1t : 0 < 1 + t := by linarith
  have hz1t : 0 < z * (1 + t) := mul_pos hz h1t
  have hadd : HasDerivAt (fun x : ℝ ↦ 1 + x) 1 t := (hasDerivAt_id t).const_add 1
  have hpow : HasDerivAt (fun x : ℝ ↦ (1 + x) ^ (-(1 / 2 : ℝ)))
      (1 * (-(1 / 2 : ℝ)) * (1 + t) ^ (-(1 / 2 : ℝ) - 1)) t :=
    hadd.rpow_const (Or.inl h1t.ne')
  have hexp : HasDerivAt (fun x : ℝ ↦ Real.exp (-z * x))
      (Real.exp (-z * t) * (-z * 1)) t := by
    have hmul : HasDerivAt (fun x : ℝ ↦ -z * x) (-z * 1) t :=
      (hasDerivAt_id t).const_mul (-z)
    simpa [mul_comm] using hmul.exp
  have hA : HasDerivAt (fun x : ℝ ↦ -2 * (1 + x) ^ (-(1 / 2 : ℝ)) * Real.exp (-z * x))
      (-2 * (1 * (-(1 / 2 : ℝ)) * (1 + t) ^ (-(1 / 2 : ℝ) - 1)) * Real.exp (-z * t) +
        -2 * (1 + t) ^ (-(1 / 2 : ℝ)) * (Real.exp (-z * t) * (-z * 1))) t :=
    (hpow.const_mul (-2)).mul hexp
  have hlin : HasDerivAt (fun x : ℝ ↦ z * (1 + x)) (z * 1) t := hadd.const_mul z
  have hsq : HasDerivAt (fun x : ℝ ↦ Real.sqrt (z * (1 + x)))
      ((z * 1) / (2 * Real.sqrt (z * (1 + t)))) t :=
    HasDerivAt.sqrt hlin hz1t.ne'
  have herf : HasDerivAt (fun x : ℝ ↦ TauCeti.Real.erf (Real.sqrt (z * (1 + x))))
      (2 / Real.sqrt Real.pi * Real.exp (-(Real.sqrt (z * (1 + t))) ^ 2) *
        ((z * 1) / (2 * Real.sqrt (z * (1 + t))))) t :=
    HasDerivAt.comp t (TauCeti.Real.hasDerivAt_erf (Real.sqrt (z * (1 + t)))) hsq
  have hB := herf.const_mul (2 * Real.sqrt Real.pi * Real.sqrt z * Real.exp z)
  refine (hA.sub hB).congr_deriv ?_
  have hpi : Real.sqrt Real.pi ≠ 0 := Real.sqrt_ne_zero'.mpr Real.pi_pos
  have hz_sqrt : Real.sqrt z ≠ 0 := Real.sqrt_ne_zero'.mpr hz
  have h1t_sqrt : Real.sqrt (1 + t) ≠ 0 := Real.sqrt_ne_zero'.mpr h1t
  have hsqrt_mul : Real.sqrt (z * (1 + t)) = Real.sqrt z * Real.sqrt (1 + t) :=
    Real.sqrt_mul hz.le (1 + t)
  have hsq_eq : (Real.sqrt (z * (1 + t))) ^ 2 = z * (1 + t) := Real.sq_sqrt hz1t.le
  have hexp_comb : Real.exp z * Real.exp (-(z * (1 + t))) = Real.exp (-z * t) := by
    rw [← Real.exp_add]
    congr 1
    ring
  have hrpow_half : (1 + t) ^ (-(1 / 2 : ℝ)) = (Real.sqrt (1 + t))⁻¹ := by
    rw [Real.rpow_neg h1t.le, ← Real.sqrt_eq_rpow]
  have hexp_arg : -(1 / 2 : ℝ) - 1 = -(3 / 2 : ℝ) := by norm_num
  have hB_simp :
      2 * Real.sqrt Real.pi * Real.sqrt z * Real.exp z *
        (2 / Real.sqrt Real.pi * Real.exp (-(Real.sqrt (z * (1 + t))) ^ 2) *
          (z * 1 / (2 * Real.sqrt (z * (1 + t))))) =
      2 * z * (1 + t) ^ (-(1 / 2 : ℝ)) * Real.exp (-z * t) := by
    rw [hsq_eq, hsqrt_mul, hrpow_half]
    calc 2 * Real.sqrt Real.pi * Real.sqrt z * Real.exp z *
            (2 / Real.sqrt Real.pi * Real.exp (-(z * (1 + t))) *
              (z * 1 / (2 * (Real.sqrt z * Real.sqrt (1 + t)))))
        = 2 * z * (Real.sqrt (1 + t))⁻¹ * (Real.exp z * Real.exp (-(z * (1 + t)))) *
            ((Real.sqrt Real.pi / Real.sqrt Real.pi) * (Real.sqrt z / Real.sqrt z)) := by
            field_simp [hpi, hz_sqrt, h1t_sqrt]
      _ = 2 * z * (Real.sqrt (1 + t))⁻¹ * Real.exp (-z * t) := by
            rw [hexp_comb, div_self hpi, div_self hz_sqrt, mul_one, mul_one]
  rw [hB_simp, hexp_arg]
  ring

/-- **Tricomi's canonical integral representation** (DLMF 13.4.4 at $a = 1, b = 1/2$): for all
$z \ge 0$, $\Psi\left(1, \frac{1}{2}; z\right) = \int_0^\infty e^{-zt}(1 + t)^{-3/2}\,dt$. -/
theorem tricomiPsiOneHalf_eq_integral {z : ℝ} (hz : 0 ≤ z) :
    tricomiPsiOneHalf z =
      ∫ t in Ioi (0 : ℝ), Real.exp (-z * t) * (1 + t) ^ (-(3 / 2 : ℝ)) := by
  rcases hz.eq_or_lt with rfl | hz_pos
  · simp only [tricomiPsiOneHalf_zero, neg_zero, zero_mul, Real.exp_zero, one_mul]
    have hcont : ContinuousWithinAt (fun t : ℝ ↦ -2 * (1 + t) ^ (-(1 / 2 : ℝ))) (Ici 0) 0 := by
      have hne : (1 + (0 : ℝ)) ≠ 0 := by norm_num
      exact (((continuousAt_const.add continuousAt_id).rpow_const (Or.inl hne)).const_mul
        (-2)).continuousWithinAt
    have hderiv : ∀ t ∈ Ioi (0 : ℝ),
        HasDerivAt (fun x : ℝ ↦ -2 * (1 + x) ^ (-(1 / 2 : ℝ))) ((1 + t) ^ (-(3 / 2 : ℝ))) t := by
      intro t ht
      have h1t : 0 < 1 + t := by linarith [mem_Ioi.mp ht]
      have hadd : HasDerivAt (fun x : ℝ ↦ 1 + x) 1 t := (hasDerivAt_id t).const_add 1
      have hpow : HasDerivAt (fun x : ℝ ↦ (1 + x) ^ (-(1 / 2 : ℝ)))
          (1 * (-(1 / 2 : ℝ)) * (1 + t) ^ (-(1 / 2 : ℝ) - 1)) t :=
        hadd.rpow_const (Or.inl h1t.ne')
      refine (hpow.const_mul (-2)).congr_deriv ?_
      have hexp : -(1 / 2 : ℝ) - 1 = -(3 / 2 : ℝ) := by norm_num
      rw [hexp]
      ring
    have hnonneg : ∀ t ∈ Ioi (0 : ℝ), 0 ≤ (1 + t) ^ (-(3 / 2 : ℝ)) :=
      fun t ht ↦ Real.rpow_nonneg (by linarith [mem_Ioi.mp ht]) _
    have hlim : Tendsto (fun t : ℝ ↦ -2 * (1 + t) ^ (-(1 / 2 : ℝ))) atTop (𝓝 0) := by
      have h1t_top : Tendsto (fun t : ℝ ↦ 1 + t) atTop atTop :=
        tendsto_const_nhds.add_atTop tendsto_id
      have hrpow : Tendsto (fun t : ℝ ↦ (1 + t) ^ (-(1 / 2 : ℝ))) atTop (𝓝 0) :=
        (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 2)).comp h1t_top
      simpa using hrpow.const_mul (-2)
    have hint := integral_Ioi_of_hasDerivAt_of_nonneg hcont hderiv hnonneg hlim
    rw [hint]
    norm_num
  · have hcont : ContinuousWithinAt (tricomiPsiPrimitive z) (Ici 0) 0 := by
      unfold tricomiPsiPrimitive
      have hne : (1 + (0 : ℝ)) ≠ 0 := by norm_num
      have h1 : ContinuousAt (fun t : ℝ ↦ -2 * (1 + t) ^ (-(1 / 2 : ℝ)) * Real.exp (-z * t)) 0 :=
        (((continuousAt_const.add continuousAt_id).rpow_const (Or.inl hne)).const_mul
          (-2)).mul (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousAt
      have h2 : ContinuousAt (fun t : ℝ ↦
          2 * Real.sqrt Real.pi * Real.sqrt z * Real.exp z *
            TauCeti.Real.erf (Real.sqrt (z * (1 + t)))) 0 := by
        have hcomp : Continuous (fun t : ℝ ↦
            2 * Real.sqrt Real.pi * Real.sqrt z * Real.exp z *
              TauCeti.Real.erf (Real.sqrt (z * (1 + t)))) := by
          fun_prop
        exact hcomp.continuousAt
      exact (h1.sub h2).continuousWithinAt
    have hderiv : ∀ t ∈ Ioi (0 : ℝ),
        HasDerivAt (tricomiPsiPrimitive z)
          (Real.exp (-z * t) * (1 + t) ^ (-(3 / 2 : ℝ))) t :=
      fun t ht ↦ hasDerivAt_tricomiPsiPrimitive hz_pos ht
    have hnonneg : ∀ t ∈ Ioi (0 : ℝ), 0 ≤ Real.exp (-z * t) * (1 + t) ^ (-(3 / 2 : ℝ)) :=
      fun t ht ↦ mul_nonneg (Real.exp_pos _).le (Real.rpow_nonneg (by linarith [mem_Ioi.mp ht]) _)
    have hlim : Tendsto (tricomiPsiPrimitive z) atTop
        (𝓝 (-(2 * Real.sqrt Real.pi * Real.sqrt z * Real.exp z))) := by
      have h1t_top : Tendsto (fun t : ℝ ↦ 1 + t) atTop atTop :=
        tendsto_const_nhds.add_atTop tendsto_id
      have h1 : Tendsto (fun t : ℝ ↦ -2 * (1 + t) ^ (-(1 / 2 : ℝ)) * Real.exp (-z * t))
          atTop (𝓝 0) := by
        have hrpow : Tendsto (fun t : ℝ ↦ (1 + t) ^ (-(1 / 2 : ℝ))) atTop (𝓝 0) :=
          (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 2)).comp h1t_top
        have hexp : Tendsto (fun t : ℝ ↦ Real.exp (-z * t)) atTop (𝓝 0) := by
          have hneg : Tendsto (fun t : ℝ ↦ -z * t) atTop atBot := by
            have hzt : Tendsto (fun t : ℝ ↦ z * t) atTop atTop :=
              tendsto_id.const_mul_atTop hz_pos
            have hneg_zt : Tendsto (fun t : ℝ ↦ -(z * t)) atTop atBot :=
              tendsto_neg_atTop_atBot.comp hzt
            simpa [neg_mul] using hneg_zt
          exact Real.tendsto_exp_atBot.comp hneg
        simpa using (hrpow.const_mul (-2)).mul hexp
      have h2 : Tendsto (fun t : ℝ ↦ TauCeti.Real.erf (Real.sqrt (z * (1 + t)))) atTop (𝓝 1) := by
        have hmul : Tendsto (fun t : ℝ ↦ z * (1 + t)) atTop atTop :=
          h1t_top.const_mul_atTop hz_pos
        have hsqrt : Tendsto (fun t : ℝ ↦ Real.sqrt (z * (1 + t))) atTop atTop :=
          (tendsto_atTop_atTop.mpr fun b ↦ ⟨max 0 b ^ 2, fun x hx ↦
            (le_max_right 0 b).trans <| by
              rw [← Real.sqrt_sq (le_max_left 0 b)]
              exact Real.sqrt_le_sqrt hx⟩).comp hmul
        exact TauCeti.Real.tendsto_erf_atTop.comp hsqrt
      have hcomb := h1.sub (h2.const_mul (2 * Real.sqrt Real.pi * Real.sqrt z * Real.exp z))
      rw [zero_sub, mul_one] at hcomb
      exact hcomb
    have hint := integral_Ioi_of_hasDerivAt_of_nonneg hcont hderiv hnonneg hlim
    rw [hint]
    simp only [tricomiPsiPrimitive, add_zero, Real.one_rpow, mul_one, mul_zero, Real.exp_zero,
      tricomiPsiOneHalf_def, TauCeti.Real.erfc_def]
    ring

/-- Parabolic cylinder function $D_{-2}(u)$ defined via Whittaker's canonical integral
representation (DLMF 12.5.1 / Gradshteyn–Ryzhik 9.241.2 at $\nu = 2$):
$D_{-2}(u) = \exp(-u^2/4) \int_0^\infty t \exp(-u t - t^2/2)\,dt$. -/
def parabolicCylinderNegTwo (u : ℝ) : ℝ :=
  Real.exp (-u ^ 2 / 4) * ∫ t in Ioi (0 : ℝ), t * Real.exp (-u * t - t ^ 2 / 2)

theorem parabolicCylinderNegTwo_def (u : ℝ) :
    parabolicCylinderNegTwo u =
      Real.exp (-u ^ 2 / 4) * ∫ t in Ioi (0 : ℝ), t * Real.exp (-u * t - t ^ 2 / 2) := by
  rfl

/-- Laplace transform $\mathcal{L}_{S_K}(s) = \left(\frac{1}{2}\Psi\left(1, \frac{1}{2};
\frac{s^2}{4}\right)\right)^K$ of the sum $S_K = \sum_{k=1}^K c_k$ of $K = n + 1$ independent
Rayleigh fading amplitudes (Theorem 1 and Appendix A). -/
def rayleighSumLaplaceTransform (K : ℕ) (s : ℝ) : ℝ :=
  ((1 / 2 : ℝ) * tricomiPsiOneHalf (s ^ 2 / 4)) ^ K

theorem rayleighSumLaplaceTransform_def (K : ℕ) (s : ℝ) :
    rayleighSumLaplaceTransform K s = ((1 / 2 : ℝ) * tricomiPsiOneHalf (s ^ 2 / 4)) ^ K := by
  rfl

@[simp, grind =]
theorem rayleighSumLaplaceTransform_zero_right (K : ℕ) :
    rayleighSumLaplaceTransform K 0 = 1 := by
  simp [rayleighSumLaplaceTransform_def]

/-- Power-domain density formula $f_{|g_{BU}|^2}(x) = \frac{1}{2\Lambda \sqrt{x/\Lambda}}
f_{S_K}\left(\sqrt{\frac{x}{\Lambda}}\right)$ from Theorem 1 and Appendix A expressing the
density of $|g_{BU}|^2 = \Lambda S_K^2$ in terms of the density $f_{S_K}$ of $S_K$. -/
def channelPowerPdfFromSumPdf (Λ : ℝ) (f_SK : ℝ → ℝ) (x : ℝ) : ℝ :=
  1 / (2 * Λ * Real.sqrt (x / Λ)) * f_SK (Real.sqrt (x / Λ))

theorem channelPowerPdfFromSumPdf_def (Λ : ℝ) (f_SK : ℝ → ℝ) (x : ℝ) :
    channelPowerPdfFromSumPdf Λ f_SK x =
      1 / (2 * Λ * Real.sqrt (x / Λ)) * f_SK (Real.sqrt (x / Λ)) := by
  rfl

/-- Antiderivative of $x \mapsto \mathrm{rayleighPdf}(x)\exp(-sx)$ on $\mathbb{R}$:
$G(x) = -\exp(-x^2 - sx) - s \exp(s^2/4) \frac{\sqrt{\pi}}{2} \mathrm{erf}(x + s/2)$. -/
private def rayleighLaplacePrimitive (s x : ℝ) : ℝ :=
  -Real.exp (-x ^ 2 - s * x) -
    s * Real.exp (s ^ 2 / 4) * (Real.sqrt Real.pi / 2) * TauCeti.Real.erf (x + s / 2)

private lemma hasDerivAt_rayleighLaplacePrimitive (s x : ℝ) :
    HasDerivAt (rayleighLaplacePrimitive s) (rayleighPdf x * Real.exp (-s * x)) x := by
  have h1 : HasDerivAt (fun t : ℝ ↦ -t ^ 2 - s * t) (-(2 * x ^ (2 - 1)) - s * 1) x :=
    (hasDerivAt_pow 2 x).neg.sub ((hasDerivAt_id x).const_mul s)
  have hexp : HasDerivAt (fun t : ℝ ↦ -Real.exp (-t ^ 2 - s * t))
      ((2 * x + s) * Real.exp (-x ^ 2 - s * x)) x := by
    refine h1.exp.neg.congr_deriv ?_
    ring
  have hshift : HasDerivAt (fun t : ℝ ↦ t + s / 2) 1 x :=
    (hasDerivAt_id x).add_const (s / 2)
  have herf : HasDerivAt (fun t : ℝ ↦ TauCeti.Real.erf (t + s / 2))
      (2 / Real.sqrt Real.pi * Real.exp (-(x + s / 2) ^ 2) * 1) x :=
    HasDerivAt.comp x (TauCeti.Real.hasDerivAt_erf (x + s / 2)) hshift
  have h2 := herf.const_mul (s * Real.exp (s ^ 2 / 4) * (Real.sqrt Real.pi / 2))
  refine (hexp.sub h2).congr_deriv ?_
  have hpi : Real.sqrt Real.pi ≠ 0 := Real.sqrt_ne_zero'.mpr Real.pi_pos
  have hsq : s ^ 2 / 4 + -(x + s / 2) ^ 2 = -x ^ 2 - s * x := by ring
  have hexp_eq : Real.exp (s ^ 2 / 4) * Real.exp (-(x + s / 2) ^ 2) =
      Real.exp (-x ^ 2 - s * x) := by
    rw [← Real.exp_add, hsq]
  calc (2 * x + s) * Real.exp (-x ^ 2 - s * x) -
        s * Real.exp (s ^ 2 / 4) * (Real.sqrt Real.pi / 2) *
          (2 / Real.sqrt Real.pi * Real.exp (-(x + s / 2) ^ 2) * 1)
      = (2 * x + s) * Real.exp (-x ^ 2 - s * x) -
          s * (Real.exp (s ^ 2 / 4) * Real.exp (-(x + s / 2) ^ 2)) *
            ((Real.sqrt Real.pi / 2) * (2 / Real.sqrt Real.pi)) := by ring
    _ = (2 * x + s) * Real.exp (-x ^ 2 - s * x) - s * Real.exp (-x ^ 2 - s * x) := by
        rw [hexp_eq]
        field_simp [hpi]
    _ = rayleighPdf x * Real.exp (-s * x) := by
        rw [rayleighPdf_def, mul_assoc, ← Real.exp_add]
        ring_nf

/-- **Exact Laplace transform of the Rayleigh fading PDF** (Appendix A, Prudnikov–Brychkov–Marichev
Eq. [2.3.15.1]): for all $s \ge 0$,
$\int_0^\infty 2x \exp(-x^2)\exp(-sx)\,dx = \frac{1}{2}\Psi\left(1, \frac{1}{2};
\frac{s^2}{4}\right)$. -/
theorem laplace_rayleighPdf_eq_half_tricomiPsiOneHalf {s : ℝ} (hs : 0 ≤ s) :
    ∫ x in Ioi (0 : ℝ), rayleighPdf x * Real.exp (-s * x) =
      (1 / 2 : ℝ) * tricomiPsiOneHalf (s ^ 2 / 4) := by
  have hcont : ContinuousWithinAt (rayleighLaplacePrimitive s) (Ici 0) 0 := by
    unfold rayleighLaplacePrimitive
    fun_prop
  have hderiv : ∀ x ∈ Ioi (0 : ℝ),
      HasDerivAt (rayleighLaplacePrimitive s) (rayleighPdf x * Real.exp (-s * x)) x :=
    fun x _ ↦ hasDerivAt_rayleighLaplacePrimitive s x
  have hnonneg : ∀ x ∈ Ioi (0 : ℝ), 0 ≤ rayleighPdf x * Real.exp (-s * x) :=
    fun x hx ↦ mul_nonneg (rayleighPdf_nonneg hx.le) (Real.exp_pos _).le
  have hlim : Tendsto (rayleighLaplacePrimitive s) atTop
      (𝓝 (-(s * Real.exp (s ^ 2 / 4) * (Real.sqrt Real.pi / 2)))) := by
    have h1 : Tendsto (fun x : ℝ ↦ -Real.exp (-x ^ 2 - s * x)) atTop (𝓝 0) := by
      have hquad : Tendsto (fun x : ℝ ↦ -x ^ 2 - s * x) atTop atBot := by
        have hmono : ∀ᶠ x : ℝ in atTop, -x ^ 2 - s * x ≤ -x ^ 2 := by
          filter_upwards [eventually_ge_atTop (0 : ℝ)] with x hx
          have : 0 ≤ s * x := mul_nonneg hs hx
          linarith
        exact tendsto_atBot_mono' atTop hmono
          (tendsto_neg_atTop_atBot.comp (tendsto_pow_atTop (by norm_num : 2 ≠ 0)))
      have hexp0 : Tendsto (fun x : ℝ ↦ Real.exp (-x ^ 2 - s * x)) atTop (𝓝 0) :=
        Real.tendsto_exp_atBot.comp hquad
      have hneg := hexp0.neg
      rw [neg_zero] at hneg
      exact hneg
    have h2 : Tendsto (fun x : ℝ ↦ TauCeti.Real.erf (x + s / 2)) atTop (𝓝 1) :=
      TauCeti.Real.tendsto_erf_atTop.comp (tendsto_id.atTop_add tendsto_const_nhds)
    have hcomb := h1.sub (h2.const_mul (s * Real.exp (s ^ 2 / 4) * (Real.sqrt Real.pi / 2)))
    rw [zero_sub, mul_one] at hcomb
    exact hcomb
  have hint := integral_Ioi_of_hasDerivAt_of_nonneg hcont hderiv hnonneg hlim
  rw [hint]
  have hsqrt : Real.sqrt (s ^ 2 / 4) = s / 2 := by
    rw [Real.sqrt_div (sq_nonneg s), Real.sqrt_sq hs, show Real.sqrt 4 = 2 by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two]]
  simp only [rayleighLaplacePrimitive, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    neg_zero, mul_zero, sub_self, Real.exp_zero, zero_add, tricomiPsiOneHalf_def, hsqrt,
    TauCeti.Real.erfc_def]
  ring

/-- Closed-form evaluation of Whittaker's integral representation of $D_{-2}(u)$ in terms of
Tricomi's confluent hypergeometric function: for all $u \ge 0$,
$D_{-2}(u) = \frac{1}{2}\exp(-u^2/4)\Psi(1, 1/2; u^2/2)$. -/
theorem parabolicCylinderNegTwo_eq_half_exp_tricomiPsiOneHalf {u : ℝ} (hu : 0 ≤ u) :
    parabolicCylinderNegTwo u =
      (1 / 2 : ℝ) * Real.exp (-u ^ 2 / 4) * tricomiPsiOneHalf (u ^ 2 / 2) := by
  rw [parabolicCylinderNegTwo_def]
  have hsq2_pos : (0 : ℝ) < Real.sqrt 2 := Real.sqrt_pos.mpr zero_lt_two
  have hsubst := MeasureTheory.integral_comp_mul_left_Ioi'
    (fun t : ℝ ↦ t * Real.exp (-u * t - t ^ 2 / 2)) 0 hsq2_pos
  rw [mul_zero, smul_eq_mul, ← MeasureTheory.integral_const_mul] at hsubst
  have hint_eq : (∫ t in Ioi (0 : ℝ), t * Real.exp (-u * t - t ^ 2 / 2)) =
      ∫ x in Ioi (0 : ℝ), rayleighPdf x * Real.exp (-(u * Real.sqrt 2) * x) := by
    rw [← hsubst]
    refine setIntegral_congr_fun measurableSet_Ioi fun x _ ↦ ?_
    rw [rayleighPdf_def, mul_assoc (2 * x), ← Real.exp_add]
    have hmul : Real.sqrt 2 * (Real.sqrt 2 * x) = 2 * x := by
      rw [← mul_assoc, Real.mul_self_sqrt zero_le_two]
    have hexp_arg : -u * (Real.sqrt 2 * x) - (Real.sqrt 2 * x) ^ 2 / 2 =
        -x ^ 2 + -(u * Real.sqrt 2) * x := by
      rw [mul_pow, Real.sq_sqrt zero_le_two]
      ring
    rw [hexp_arg, ← mul_assoc, hmul]
  rw [hint_eq, laplace_rayleighPdf_eq_half_tricomiPsiOneHalf (mul_nonneg hu hsq2_pos.le)]
  have harg : (u * Real.sqrt 2) ^ 2 / 4 = u ^ 2 / 2 := by
    rw [mul_pow, Real.sq_sqrt zero_le_two]
    ring
  rw [harg]
  ring

/-- Evaluation of `parabolicCylinderNegTwo (s / √2)` matching Appendix A: for all $s \ge 0$,
$D_{-2}(s/\sqrt{2}) = \frac{1}{2}\exp(-s^2/8)\Psi(1, 1/2; s^2/4)$. -/
theorem parabolicCylinderNegTwo_div_sqrt_two {s : ℝ} (hs : 0 ≤ s) :
    parabolicCylinderNegTwo (s / Real.sqrt 2) =
      (1 / 2 : ℝ) * Real.exp (-s ^ 2 / 8) * tricomiPsiOneHalf (s ^ 2 / 4) := by
  have hu : 0 ≤ s / Real.sqrt 2 := div_nonneg hs (Real.sqrt_nonneg 2)
  rw [parabolicCylinderNegTwo_eq_half_exp_tricomiPsiOneHalf hu, div_pow,
    Real.sq_sqrt zero_le_two]
  have h1 : -(s ^ 2 / 2) / 4 = -s ^ 2 / 8 := by ring
  have h2 : s ^ 2 / 2 / 2 = s ^ 2 / 4 := by ring
  rw [h1, h2]

/-- **Parabolic-cylinder representation of the Rayleigh Laplace transform** (Appendix A): for all
$s \ge 0$, $\int_0^\infty 2x \exp(-x^2)\exp(-sx)\,dx = \Gamma(2)\exp\left(\frac{s^2}{8}\right)
D_{-2}\left(\frac{s}{\sqrt{2}}\right)$. -/
theorem laplace_rayleighPdf_eq_gamma_two_mul_parabolicCylinderNegTwo {s : ℝ} (hs : 0 ≤ s) :
    ∫ x in Ioi (0 : ℝ), rayleighPdf x * Real.exp (-s * x) =
      Real.Gamma 2 * Real.exp (s ^ 2 / 8) * parabolicCylinderNegTwo (s / Real.sqrt 2) := by
  rw [laplace_rayleighPdf_eq_half_tricomiPsiOneHalf hs, parabolicCylinderNegTwo_div_sqrt_two hs,
    Real.Gamma_two, one_mul, ← mul_assoc, ← mul_assoc,
    show Real.exp (s ^ 2 / 8) * (1 / 2) * Real.exp (-s ^ 2 / 8) =
      (1 / 2) * (Real.exp (s ^ 2 / 8) * Real.exp (-s ^ 2 / 8)) by ring,
    ← Real.exp_add, show s ^ 2 / 8 + -s ^ 2 / 8 = 0 by ring, Real.exp_zero, mul_one]

/-- Laplace transform of the canonical Rayleigh probability measure `rayleighMeasure`: for all
$s \ge 0$, $\int x, \exp(-sx)\,d\mathrm{rayleighMeasure}(x) = \frac{1}{2}\Psi(1, 1/2; s^2/4)$. -/
theorem integral_exp_neg_rayleighMeasure {s : ℝ} (hs : 0 ≤ s) :
    ∫ x, Real.exp (-s * x) ∂rayleighMeasure =
      (1 / 2 : ℝ) * tricomiPsiOneHalf (s ^ 2 / 4) := by
  rw [integral_rayleighMeasure_eq_Ioi, laplace_rayleighPdf_eq_half_tricomiPsiOneHalf hs]

/-- **Laplace transform of the sum of $K$ i.i.d. Rayleigh random variables** (Appendix A): if
$c_1, \dots, c_K : \Omega \to \mathbb{R}$ are independent random variables on a probability space
$(\Omega, \mu)$ each having law `rayleighMeasure`, then the Laplace transform of their sum
$S_K = \sum_{k=1}^K c_k$ is $\left(\frac{1}{2}\Psi\left(1, \frac{1}{2};
\frac{s^2}{4}\right)\right)^K$. -/
theorem laplace_sum_iid_rayleigh_eq {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {K : ℕ} {c : Fin K → Ω → ℝ} {s : ℝ} (hs : 0 ≤ s)
    (hindep : iIndepFun c μ) (hlaw : ∀ k : Fin K, HasLaw (c k) rayleighMeasure μ) :
    ∫ ω, Real.exp (-s * ∑ k : Fin K, c k ω) ∂μ = rayleighSumLaplaceTransform K s := by
  have hexp_prod : (fun ω ↦ Real.exp (-s * ∑ k : Fin K, c k ω)) =
      ∏ k : Fin K, (fun ω ↦ Real.exp (-s * c k ω)) := by
    ext ω
    rw [Finset.prod_apply, Finset.mul_sum, Real.exp_sum]
  have hcont_exp : Continuous (fun x : ℝ ↦ Real.exp (-s * x)) := by fun_prop
  have hindep_exp : iIndepFun (fun k ω ↦ Real.exp (-s * c k ω)) μ :=
    hindep.comp (fun _ x ↦ Real.exp (-s * x)) (fun _ ↦ hcont_exp.measurable)
  have hmeas_exp : ∀ k : Fin K,
      AEStronglyMeasurable (fun ω ↦ Real.exp (-s * c k ω)) μ :=
    fun k ↦ (hcont_exp.measurable.comp_aemeasurable (hlaw k).aemeasurable).aestronglyMeasurable
  have hlap : ∀ k : Fin K,
      ∫ ω, Real.exp (-s * c k ω) ∂μ = (1 / 2 : ℝ) * tricomiPsiOneHalf (s ^ 2 / 4) := by
    intro k
    have hcomp := (hlaw k).integral_comp hcont_exp.aestronglyMeasurable
    change ∫ ω, Real.exp (-s * c k ω) ∂μ = ∫ x, Real.exp (-s * x) ∂rayleighMeasure at hcomp
    rw [hcomp, integral_exp_neg_rayleighMeasure hs]
  rw [hexp_prod, iIndepFun.integral_prod_eq_prod_integral hindep_exp hmeas_exp]
  simp_rw [hlap, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    rayleighSumLaplaceTransform_def]

/-! #### Explicit $K$-fold Rayleigh Sum Density and Unified Theorem 1 -/

/-- Nonnegative-support Rayleigh amplitude PDF extended by $0$ on $(-\infty, 0]$, defined as the
specialization `ProbabilityTheory.rayleighPDFReal (1 / Real.sqrt 2)` from
`PaperLib.Probability.Distributions.Rayleigh`. -/
abbrev rayleighPdfPos (x : ℝ) : ℝ :=
  ProbabilityTheory.rayleighPDFReal (1 / Real.sqrt 2) x

theorem rayleighPdfPos_def (x : ℝ) :
    rayleighPdfPos x = ProbabilityTheory.rayleighPDFReal (1 / Real.sqrt 2) x := by
  rfl

theorem rayleighPdfPos_eq_ite (x : ℝ) :
    rayleighPdfPos x = if 0 < x then rayleighPdf x else 0 :=
  rayleighPDFReal_eq_ite x

theorem rayleighPdfPos_of_pos {x : ℝ} (hx : 0 < x) : rayleighPdfPos x = rayleighPdf x :=
  rayleighPDFReal_eq_rayleighPdf hx

theorem rayleighPdfPos_of_nonpos {x : ℝ} (hx : x ≤ 0) : rayleighPdfPos x = 0 :=
  ProbabilityTheory.rayleighPDFReal_of_nonpos hx

theorem rayleighPdfPos_nonneg (x : ℝ) : 0 ≤ rayleighPdfPos x :=
  ProbabilityTheory.rayleighPDFReal_nonneg (1 / Real.sqrt 2) x

/-- `rayleighPdfPos` is continuous on all of $\mathbb{R}$. -/
theorem continuous_rayleighPdfPos : Continuous rayleighPdfPos :=
  ProbabilityTheory.continuous_rayleighPDFReal (1 / Real.sqrt 2)

/-- `rayleighPdfPos` is Lebesgue integrable on $\mathbb{R}$. -/
theorem integrable_rayleighPdfPos : Integrable rayleighPdfPos volume :=
  ProbabilityTheory.integrable_rayleighPDFReal (1 / Real.sqrt 2)

/-- `rayleighMeasure` equals Lebesgue measure weighted by `rayleighPdfPos`. -/
theorem rayleighMeasure_eq_withDensity_rayleighPdfPos :
    rayleighMeasure = volume.withDensity (fun x ↦ ENNReal.ofReal (rayleighPdfPos x)) := by
  rw [rayleighMeasure_def, ProbabilityTheory.rayleighMeasure_def,
    funext (ProbabilityTheory.rayleighPDF_eq_ofReal (1 / Real.sqrt 2))]

/-- Explicit probability density $f_{S_K}$ of the sum $S_K = \sum_{k=1}^K c_k$ of $K \ge 1$
i.i.d. Rayleigh random variables, defined recursively by $K$-fold Lebesgue convolution of
`rayleighPdfPos` (with `rayleighSumPdf 0 _ = 0`). -/
def rayleighSumPdf : ℕ → ℝ → ℝ
  | 0, _ => 0
  | 1, x => rayleighPdfPos x
  | k + 2, x => ∫ y, rayleighSumPdf (k + 1) y * rayleighPdfPos (x - y)

@[simp, grind =]
theorem rayleighSumPdf_zero (x : ℝ) : rayleighSumPdf 0 x = 0 := by rfl

@[simp, grind =]
theorem rayleighSumPdf_one (x : ℝ) : rayleighSumPdf 1 x = rayleighPdfPos x := by rfl

theorem rayleighSumPdf_succ_succ (k : ℕ) (x : ℝ) :
    rayleighSumPdf (k + 2) x = ∫ y, rayleighSumPdf (k + 1) y * rayleighPdfPos (x - y) := by rfl

private lemma rayleighSumPdf_succ_succ_eq_conv (k : ℕ) :
    rayleighSumPdf (k + 2) =
      rayleighSumPdf (k + 1) ⋆[ContinuousLinearMap.mul ℝ ℝ, volume] rayleighPdfPos := by
  ext x
  rw [rayleighSumPdf_succ_succ, MeasureTheory.convolution_def]
  rfl

/-- `rayleighSumPdf K` is nonnegative everywhere on $\mathbb{R}$. -/
theorem rayleighSumPdf_nonneg (K : ℕ) (x : ℝ) : 0 ≤ rayleighSumPdf K x := by
  induction K generalizing x with
  | zero => exact le_rfl
  | succ m ih =>
    cases m with
    | zero => exact rayleighPdfPos_nonneg x
    | succ k =>
      rw [rayleighSumPdf_succ_succ]
      exact integral_nonneg fun y ↦ mul_nonneg (ih y) (rayleighPdfPos_nonneg (x - y))

/-- `rayleighSumPdf K` vanishes on $(-\infty, 0]$. -/
theorem rayleighSumPdf_of_nonpos (K : ℕ) {x : ℝ} (hx : x ≤ 0) : rayleighSumPdf K x = 0 := by
  induction K generalizing x with
  | zero => rfl
  | succ m ih =>
    cases m with
    | zero => exact rayleighPdfPos_of_nonpos hx
    | succ k =>
      rw [rayleighSumPdf_succ_succ]
      have hzero : (fun y : ℝ ↦ rayleighSumPdf (k + 1) y * rayleighPdfPos (x - y)) =
          fun _ ↦ (0 : ℝ) := by
        ext y
        by_cases hy : y ≤ 0
        · simp [ih hy]
        · push Not at hy
          have hxy : x - y ≤ 0 := by linarith
          simp [rayleighPdfPos_of_nonpos hxy]
      rw [hzero, integral_zero]

/-- `rayleighSumPdf K` is Lebesgue integrable on $\mathbb{R}$ for every $K \in \mathbb{N}$. -/
theorem integrable_rayleighSumPdf (K : ℕ) : Integrable (rayleighSumPdf K) volume := by
  induction K with
  | zero => exact integrable_zero _ _ _
  | succ m ih =>
    cases m with
    | zero => exact integrable_rayleighPdfPos
    | succ k =>
      rw [rayleighSumPdf_succ_succ_eq_conv]
      exact ih.integrable_convolution (ContinuousLinearMap.mul ℝ ℝ) integrable_rayleighPdfPos

/-- `rayleighSumPdf K` is continuous on $\mathbb{R}$ for every $K \in \mathbb{N}$. -/
theorem continuous_rayleighSumPdf (K : ℕ) : Continuous (rayleighSumPdf K) := by
  induction K with
  | zero => exact continuous_const
  | succ m _ =>
    cases m with
    | zero => exact continuous_rayleighPdfPos
    | succ k =>
      have hint : Integrable (rayleighSumPdf (k + 1)) volume := integrable_rayleighSumPdf (k + 1)
      have hfun : rayleighSumPdf (k + 2) =
          fun x : ℝ ↦ ∫ y, rayleighSumPdf (k + 1) y * rayleighPdfPos (x - y) :=
        funext (rayleighSumPdf_succ_succ k)
      rw [hfun]
      refine MeasureTheory.continuous_of_dominated
        (bound := fun y : ℝ ↦ rayleighPdfPos (1 / Real.sqrt 2) * ‖rayleighSumPdf (k + 1) y‖)
        ?_ ?_ (hint.norm.const_mul _) ?_
      · intro x
        have hg : Continuous (fun y : ℝ ↦ rayleighPdfPos (x - y)) :=
          continuous_rayleighPdfPos.comp (continuous_const.sub continuous_id)
        exact hint.aestronglyMeasurable.mul hg.aestronglyMeasurable
      · intro x
        refine ae_of_all _ fun y ↦ ?_
        rw [norm_mul, Real.norm_of_nonneg (rayleighPdfPos_nonneg _), mul_comm]
        exact mul_le_mul_of_nonneg_right
          (ProbabilityTheory.rayleighPDFReal_le_self (by positivity) _) (norm_nonneg _)
      · refine ae_of_all _ fun y ↦ ?_
        exact continuous_const.mul
          (continuous_rayleighPdfPos.comp (continuous_id.sub continuous_const))

private lemma convolutionPower_rayleighMeasure_eq_withDensity {K : ℕ} (hK : 1 ≤ K) :
    rayleighMeasure.convolutionPower K =
      volume.withDensity (fun x ↦ ENNReal.ofReal (rayleighSumPdf K x)) := by
  let _ : IsProbabilityMeasure rayleighMeasure := isProbabilityMeasure_rayleighMeasure
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hK
  clear hK
  induction m with
  | zero =>
    rw [zero_add, Measure.convolutionPower_one, rayleighMeasure_eq_withDensity_rayleighPdfPos]
    rfl
  | succ k ih =>
    rw [Measure.convolutionPower_succ, ih, rayleighMeasure_eq_withDensity_rayleighPdfPos]
    have hmeas1 : Measurable (rayleighSumPdf (k + 1)) :=
      (continuous_rayleighSumPdf (k + 1)).measurable
    have hmeas2 : Measurable rayleighPdfPos := continuous_rayleighPdfPos.measurable
    have hnn1 : 0 ≤ rayleighSumPdf (k + 1) := rayleighSumPdf_nonneg (k + 1)
    have hnn2 : 0 ≤ rayleighPdfPos := rayleighPdfPos_nonneg
    have hbd : ∀ᵐ t ∂volume, ‖rayleighPdfPos t‖ ≤ rayleighPdfPos (1 / Real.sqrt 2) :=
      ae_of_all _ fun t ↦ by
        rw [Real.norm_of_nonneg (rayleighPdfPos_nonneg t)]
        exact ProbabilityTheory.rayleighPDFReal_le_self (by positivity) t
    have hex : ∀ᵐ x ∂volume,
        ConvolutionExistsAt (rayleighSumPdf (k + 1)) rayleighPdfPos x
          (ContinuousLinearMap.mul ℝ ℝ) volume :=
      ae_of_all _ (MeasureTheory.convolutionExists_of_integrable_of_ae_norm_le
        (ContinuousLinearMap.mul ℝ ℝ) (integrable_rayleighSumPdf (k + 1))
        continuous_rayleighPdfPos.aestronglyMeasurable hbd)
    rw [MeasureTheory.conv_withDensity_ofReal_eq_withDensity_convolution
      hmeas1 hmeas2 hnn1 hnn2 hex, ← rayleighSumPdf_succ_succ_eq_conv]

/-- **Exact law of the sum of $K \ge 1$ i.i.d. Rayleigh random variables**: if $c_1, \dots, c_K$
are independent with law `rayleighMeasure`, then the pushforward law of $S_K = \sum_{k=1}^K c_k$
is `volume.withDensity (fun x ↦ ENNReal.ofReal (rayleighSumPdf K x))`. -/
theorem map_sum_iid_rayleighMeasure {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {K : ℕ} (hK : 1 ≤ K) {c : Fin K → Ω → ℝ}
    (hindep : iIndepFun c μ) (hlaw : ∀ k : Fin K, HasLaw (c k) rayleighMeasure μ) :
    μ.map (fun ω ↦ ∑ k : Fin K, c k ω) =
      volume.withDensity (fun x ↦ ENNReal.ofReal (rayleighSumPdf K x)) := by
  let _ : IsProbabilityMeasure rayleighMeasure := isProbabilityMeasure_rayleighMeasure
  have hsum := hindep.hasLaw_sum_convolutionPower hlaw
  have hfun : (∑ k : Fin K, c k) = fun ω ↦ ∑ k : Fin K, c k ω := by
    ext ω
    exact Finset.sum_apply ω Finset.univ c
  rw [hfun, Fintype.card_fin] at hsum
  rw [hsum.map_eq, convolutionPower_rayleighMeasure_eq_withDensity hK]

/-- **Laplace transform characterization of `rayleighSumPdf`** (Theorem 1 and Appendix A): for
all $K \ge 1$ and $s \ge 0$,
$\int_0^\infty f_{S_K}(x) \exp(-sx)\,dx = \left(\frac{1}{2}\Psi\left(1, \frac{1}{2};
\frac{s^2}{4}\right)\right)^K$. -/
theorem laplace_rayleighSumPdf_eq {K : ℕ} (hK : 1 ≤ K) {s : ℝ} (hs : 0 ≤ s) :
    ∫ x in Ioi (0 : ℝ), rayleighSumPdf K x * Real.exp (-s * x) =
      rayleighSumLaplaceTransform K s := by
  let _ : IsProbabilityMeasure rayleighMeasure := isProbabilityMeasure_rayleighMeasure
  let P : Measure (Fin K → ℝ) := Measure.pi (fun _ : Fin K ↦ rayleighMeasure)
  let _ : IsProbabilityMeasure P := inferInstance
  have hindep : iIndepFun (fun k (ω : Fin K → ℝ) ↦ ω k) P :=
    ProbabilityTheory.iIndepFun_pi (fun _ ↦ aemeasurable_id)
  have hlaw : ∀ k : Fin K, HasLaw (fun ω : Fin K → ℝ ↦ ω k) rayleighMeasure P := fun k ↦
    ⟨(measurable_pi_apply k).aemeasurable,
      (MeasureTheory.measurePreserving_eval (fun _ : Fin K ↦ rayleighMeasure) k).map_eq⟩
  have hlap := laplace_sum_iid_rayleigh_eq hs hindep hlaw
  have hmap := map_sum_iid_rayleighMeasure hK hindep hlaw
  have hS_meas : AEMeasurable (fun ω : Fin K → ℝ ↦ ∑ k : Fin K, ω k) P :=
    (Finset.measurable_sum Finset.univ fun k _ ↦ measurable_pi_apply k).aemeasurable
  have hcont_exp : Continuous (fun x : ℝ ↦ Real.exp (-s * x)) := by fun_prop
  have hint_map := MeasureTheory.integral_map hS_meas hcont_exp.aestronglyMeasurable
  rw [hmap] at hint_map
  have hd_meas : Measurable (fun x : ℝ ↦ ENNReal.ofReal (rayleighSumPdf K x)) :=
    (continuous_rayleighSumPdf K).measurable.ennreal_ofReal
  rw [← hlap, ← hint_map,
    integral_withDensity_eq_integral_toReal_smul hd_meas
      (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
  have heq_all : (∫ x, (ENNReal.ofReal (rayleighSumPdf K x)).toReal • Real.exp (-s * x)) =
      ∫ x, (Ioi (0 : ℝ)).indicator (fun t ↦ rayleighSumPdf K t * Real.exp (-s * t)) x := by
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    dsimp only
    rw [ENNReal.toReal_ofReal (rayleighSumPdf_nonneg K x), smul_eq_mul, Set.indicator_apply]
    split_ifs with hx
    · rfl
    · rw [rayleighSumPdf_of_nonpos K (not_lt.mp hx), zero_mul]
  rw [heq_all, integral_indicator measurableSet_Ioi]

/-- **Power-domain derivative identity (Theorem 1 & Appendix A)**: if $F_{S_K}$ has derivative
$f_{S_K}$ at $\sqrt{x/\Lambda}$ ($x > 0, \Lambda > 0$), then the cumulative distribution function
$x \mapsto F_{S_K}(\sqrt{x/\Lambda})$ of $|g_{BU}|^2 = \Lambda S_K^2$ has derivative
`channelPowerPdfFromSumPdf Λ f_SK x` at $x$. -/
theorem hasDerivAt_channelPowerCdfFromSumCdf {Λ x : ℝ} (hΛ : 0 < Λ) (hx : 0 < x)
    {F_SK f_SK : ℝ → ℝ} (hF : HasDerivAt F_SK (f_SK (Real.sqrt (x / Λ))) (Real.sqrt (x / Λ))) :
    HasDerivAt (fun y : ℝ ↦ F_SK (Real.sqrt (y / Λ)))
      (channelPowerPdfFromSumPdf Λ f_SK x) x := by
  have hxΛ : 0 < x / Λ := div_pos hx hΛ
  have hdiv : HasDerivAt (fun y : ℝ ↦ y / Λ) (1 / Λ) x :=
    (hasDerivAt_id x).div_const Λ
  have hinner : HasDerivAt (fun y : ℝ ↦ Real.sqrt (y / Λ))
      ((1 / Λ) / (2 * Real.sqrt (x / Λ))) x :=
    HasDerivAt.sqrt hdiv hxΛ.ne'
  refine (HasDerivAt.comp x hF hinner).congr_deriv ?_
  rw [channelPowerPdfFromSumPdf_def]
  ring

private lemma intervalIntegrable_channelPowerPdfFromSumPdf {Λ y : ℝ} (hΛ : 0 < Λ) (hy : 0 ≤ y)
    {f_SK : ℝ → ℝ} (hf : Continuous f_SK) :
    IntervalIntegrable (channelPowerPdfFromSumPdf Λ f_SK) volume 0 y := by
  obtain ⟨C, hC⟩ :=
    (isCompact_Icc (a := (0 : ℝ)) (b := Real.sqrt (y / Λ))).exists_bound_of_continuousOn
      hf.continuousOn
  have hbase : IntervalIntegrable (fun x : ℝ ↦ (C / (2 * Real.sqrt Λ)) * x ^ (-(1 / 2 : ℝ)))
      volume 0 y :=
    (intervalIntegral.intervalIntegrable_rpow' (by norm_num : (-1 : ℝ) < -(1 / 2))).const_mul _
  have hmeas : AEStronglyMeasurable (channelPowerPdfFromSumPdf Λ f_SK)
      (volume.restrict (uIoc 0 y)) := by
    have hfun : channelPowerPdfFromSumPdf Λ f_SK =
        fun x : ℝ ↦ 1 / (2 * Λ * Real.sqrt (x / Λ)) * f_SK (Real.sqrt (x / Λ)) :=
      funext (channelPowerPdfFromSumPdf_def Λ f_SK)
    rw [hfun]
    have hsqrt : Measurable (fun x : ℝ ↦ Real.sqrt (x / Λ)) :=
      (Real.continuous_sqrt.comp (continuous_id.div_const Λ)).measurable
    exact ((measurable_const.div (measurable_const.mul hsqrt)).mul
      (hf.measurable.comp hsqrt)).aestronglyMeasurable
  refine hbase.mono_fun' hmeas ?_
  rw [uIoc_of_le hy]
  refine (ae_restrict_iff' measurableSet_Ioc).mpr (Eventually.of_forall fun x hx ↦ ?_)
  dsimp only
  have hx0 : 0 < x := hx.1
  have hmem : Real.sqrt (x / Λ) ∈ Icc 0 (Real.sqrt (y / Λ)) :=
    ⟨Real.sqrt_nonneg _, Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hx.2 hΛ.le)⟩
  have hf_le : ‖f_SK (Real.sqrt (x / Λ))‖ ≤ C := hC _ hmem
  have hdenom : 2 * Λ * Real.sqrt (x / Λ) = 2 * Real.sqrt Λ * x ^ (1 / 2 : ℝ) := by
    rw [Real.sqrt_div hx0.le, Real.sqrt_eq_rpow x]
    have hΛs : Real.sqrt Λ ≠ 0 := Real.sqrt_ne_zero'.mpr hΛ
    have hsq : Real.sqrt Λ * Real.sqrt Λ = Λ := Real.mul_self_sqrt hΛ.le
    calc 2 * Λ * (x ^ (1 / 2 : ℝ) / Real.sqrt Λ)
        = 2 * (Real.sqrt Λ * Real.sqrt Λ) * (x ^ (1 / 2 : ℝ) / Real.sqrt Λ) := by rw [hsq]
      _ = 2 * Real.sqrt Λ * x ^ (1 / 2 : ℝ) := by field_simp [hΛs]
  have hrpow_inv : (x ^ (1 / 2 : ℝ))⁻¹ = x ^ (-(1 / 2 : ℝ)) :=
    (Real.rpow_neg hx0.le (1 / 2)).symm
  rw [channelPowerPdfFromSumPdf_def, norm_mul, norm_div, norm_one,
    Real.norm_of_nonneg (by positivity), hdenom, div_eq_inv_mul, mul_one, mul_inv, ← hrpow_inv]
  calc (2 * Real.sqrt Λ)⁻¹ * (x ^ (1 / 2 : ℝ))⁻¹ * ‖f_SK (Real.sqrt (x / Λ))‖
      ≤ (2 * Real.sqrt Λ)⁻¹ * (x ^ (1 / 2 : ℝ))⁻¹ * C := by gcongr
    _ = C / (2 * Real.sqrt Λ) * (x ^ (1 / 2 : ℝ))⁻¹ := by ring

/-- **Power-domain integral identity (Theorem 1 & Appendix A)**: for $\Lambda > 0$, $y \ge 0$, and
any continuous density $f_{S_K} : \mathbb{R} \to \mathbb{R}$, integrating
`channelPowerPdfFromSumPdf Λ f_SK` over $[0, y]$ recovers
$\int_0^{\sqrt{y/\Lambda}} f_{S_K}(u)\,du$. -/
theorem integral_channelPowerPdfFromSumPdf {Λ y : ℝ} (hΛ : 0 < Λ) (hy : 0 ≤ y)
    {f_SK : ℝ → ℝ} (hf : Continuous f_SK) :
    ∫ x in (0 : ℝ)..y, channelPowerPdfFromSumPdf Λ f_SK x =
      ∫ u in (0 : ℝ)..Real.sqrt (y / Λ), f_SK u := by
  let F_SK : ℝ → ℝ := fun u ↦ ∫ t in (0 : ℝ)..u, f_SK t
  have hF_deriv : ∀ u : ℝ, HasDerivAt F_SK (f_SK u) u :=
    fun u ↦ intervalIntegral.integral_hasDerivAt_right (hf.intervalIntegrable 0 u)
      (hf.stronglyMeasurableAtFilter volume (𝓝 u)) hf.continuousAt
  have hcont_cdf : ContinuousOn (fun x : ℝ ↦ F_SK (Real.sqrt (x / Λ))) (Icc 0 y) := by
    have hF_cont : Continuous F_SK :=
      (fun u ↦ (hF_deriv u).differentiableAt) |> Differentiable.continuous
    exact (hF_cont.comp (Real.continuous_sqrt.comp (continuous_id.div_const Λ))).continuousOn
  have hderiv : ∀ x ∈ Ioo 0 y,
      HasDerivAt (fun z : ℝ ↦ F_SK (Real.sqrt (z / Λ)))
        (channelPowerPdfFromSumPdf Λ f_SK x) x :=
    fun x hx ↦ hasDerivAt_channelPowerCdfFromSumCdf hΛ hx.1 (hF_deriv (Real.sqrt (x / Λ)))
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hy hcont_cdf hderiv
    (intervalIntegrable_channelPowerPdfFromSumPdf hΛ hy hf)
  simpa [F_SK] using hftc

/-- **Unified Theorem 1 (CDF form)**: for $K \ge 1$ i.i.d. Rayleigh random variables
$c_1, \dots, c_K$ on $(\Omega, \mu)$, scale $\Lambda > 0$, and any threshold $y \ge 0$,
$\mathbb{P}(\Lambda S_K^2 \le y) = \int_0^y \frac{1}{2\Lambda\sqrt{x/\Lambda}}
f_{S_K}(\sqrt{x/\Lambda})\,dx$, where $f_{S_K} = \mathrm{rayleighSumPdf}\,K$ has Laplace
transform `rayleighSumLaplaceTransform K` (`laplace_rayleighSumPdf_eq`). -/
theorem theorem1_channelPower_cdf_eq_integral {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {K : ℕ} (hK : 1 ≤ K) {Λ y : ℝ} (hΛ : 0 < Λ) (hy : 0 ≤ y)
    {c : Fin K → Ω → ℝ} (hindep : iIndepFun c μ)
    (hlaw : ∀ k : Fin K, HasLaw (c k) rayleighMeasure μ) :
    μ.real {ω | Λ * (∑ k : Fin K, c k ω) ^ 2 ≤ y} =
      ∫ x in (0 : ℝ)..y, channelPowerPdfFromSumPdf Λ (rayleighSumPdf K) x := by
  let S : Ω → ℝ := fun ω ↦ ∑ k : Fin K, c k ω
  have hS_eq : (∑ k : Fin K, c k) = S := by
    ext ω
    exact Finset.sum_apply ω Finset.univ c
  have hS_meas : AEMeasurable S μ := by
    rw [← hS_eq]
    exact Finset.aemeasurable_sum Finset.univ fun k _ ↦ (hlaw k).aemeasurable
  have hmap : μ.map S = volume.withDensity (fun u ↦ ENNReal.ofReal (rayleighSumPdf K u)) :=
    map_sum_iid_rayleighMeasure hK hindep hlaw
  have hS_nonneg : ∀ᵐ ω ∂μ, 0 ≤ S ω := by
    have hall : ∀ k : Fin K, ∀ᵐ ω ∂μ, 0 < c k ω := fun k ↦ by
      have hpos := ae_pos_rayleighMeasure
      rw [← (hlaw k).map_eq] at hpos
      exact ae_of_ae_map (hlaw k).aemeasurable hpos
    rw [← ae_all_iff] at hall
    filter_upwards [hall] with ω hω
    exact Finset.sum_nonneg fun k _ ↦ (hω k).le
  have hset_ae : ({ω | Λ * (S ω) ^ 2 ≤ y} : Set Ω) =ᵐ[μ] S ⁻¹' Iic (Real.sqrt (y / Λ)) := by
    filter_upwards [hS_nonneg] with ω hω
    simp only [Set.mem_preimage, Set.mem_Iic]
    refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
    · exact Real.le_sqrt_of_sq_le ((le_div_iff₀' hΛ).mpr h)
    · have hsq : (S ω) ^ 2 ≤ y / Λ := by
        have := mul_self_le_mul_self hω h
        simpa [sq, Real.mul_self_sqrt (div_nonneg hy hΛ.le)] using this
      exact (le_div_iff₀' hΛ).mp hsq
  rw [measureReal_congr hset_ae, measureReal_def,
    ← Measure.map_apply_of_aemeasurable hS_meas measurableSet_Iic, hmap,
    withDensity_apply _ measurableSet_Iic]
  have hlint : (∫⁻ u in Iic (Real.sqrt (y / Λ)), ENNReal.ofReal (rayleighSumPdf K u)) =
      ∫⁻ u in Ioc 0 (Real.sqrt (y / Λ)), ENNReal.ofReal (rayleighSumPdf K u) := by
    rw [← lintegral_indicator measurableSet_Iic, ← lintegral_indicator measurableSet_Ioc]
    refine lintegral_congr fun u ↦ ?_
    simp only [Set.indicator_apply, Set.mem_Iic, Set.mem_Ioc]
    by_cases hu : 0 < u
    · simp [hu]
    · simp [hu, rayleighSumPdf_of_nonpos K (not_lt.mp hu)]
  rw [hlint]
  have hint_Ioc : IntegrableOn (rayleighSumPdf K) (Ioc 0 (Real.sqrt (y / Λ))) :=
    (continuous_rayleighSumPdf K).integrableOn_Ioc
  have hnn_Ioc : ∀ᵐ u ∂(volume.restrict (Ioc 0 (Real.sqrt (y / Λ)))), 0 ≤ rayleighSumPdf K u :=
    ae_of_all _ fun u ↦ rayleighSumPdf_nonneg K u
  rw [← ofReal_integral_eq_lintegral_ofReal hint_Ioc hnn_Ioc,
    ← intervalIntegral.integral_of_le (Real.sqrt_nonneg _),
    ENNReal.toReal_ofReal (intervalIntegral.integral_nonneg (Real.sqrt_nonneg _)
      fun u _ ↦ rayleighSumPdf_nonneg K u),
    integral_channelPowerPdfFromSumPdf hΛ hy (continuous_rayleighSumPdf K)]

private lemma channelPowerPdfFromSumPdf_rayleighSumPdf_nonneg {K : ℕ} {Λ : ℝ} (hΛ : 0 < Λ)
    (x : ℝ) : 0 ≤ channelPowerPdfFromSumPdf Λ (rayleighSumPdf K) x := by
  rw [channelPowerPdfFromSumPdf_def]
  exact mul_nonneg (by positivity) (rayleighSumPdf_nonneg K _)

private lemma channelPowerPdfFromSumPdf_rayleighSumPdf_of_nonpos {K : ℕ} {Λ x : ℝ}
    (hΛ : 0 < Λ) (hx : x ≤ 0) : channelPowerPdfFromSumPdf Λ (rayleighSumPdf K) x = 0 := by
  rw [channelPowerPdfFromSumPdf_def, Real.sqrt_eq_zero'.mpr (div_nonpos_of_nonpos_of_nonneg hx
    hΛ.le), rayleighSumPdf_of_nonpos K le_rfl, mul_zero]

private lemma measurable_channelPowerPdfFromSumPdf_rayleighSumPdf (K : ℕ) (Λ : ℝ) :
    Measurable (channelPowerPdfFromSumPdf Λ (rayleighSumPdf K)) := by
  have hfun : channelPowerPdfFromSumPdf Λ (rayleighSumPdf K) =
      fun x : ℝ ↦ 1 / (2 * Λ * Real.sqrt (x / Λ)) * rayleighSumPdf K (Real.sqrt (x / Λ)) :=
    funext (channelPowerPdfFromSumPdf_def Λ (rayleighSumPdf K))
  rw [hfun]
  have hsqrt : Measurable (fun x : ℝ ↦ Real.sqrt (x / Λ)) :=
    (Real.continuous_sqrt.comp (continuous_id.div_const Λ)).measurable
  exact (measurable_const.div (measurable_const.mul hsqrt)).mul
    ((continuous_rayleighSumPdf K).measurable.comp hsqrt)

/-- **Unified Theorem 1 (measure/density law form)**: for $K \ge 1$ i.i.d. Rayleigh random
variables $c_1, \dots, c_K$ on $(\Omega, \mu)$ and scale $\Lambda > 0$, the channel power
$\Lambda S_K^2 = \Lambda (\sum_{k=1}^K c_k)^2$ has Lebesgue probability density
`channelPowerPdfFromSumPdf Λ (rayleighSumPdf K)`, where `rayleighSumPdf K` has Laplace transform
`rayleighSumLaplaceTransform K` (`laplace_rayleighSumPdf_eq`). -/
theorem hasLaw_channelPower_density {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {K : ℕ} (hK : 1 ≤ K) {Λ : ℝ} (hΛ : 0 < Λ)
    {c : Fin K → Ω → ℝ} (hindep : iIndepFun c μ)
    (hlaw : ∀ k : Fin K, HasLaw (c k) rayleighMeasure μ) :
    HasLaw (fun ω ↦ Λ * (∑ k : Fin K, c k ω) ^ 2)
      (volume.withDensity (fun x ↦
        ENNReal.ofReal (channelPowerPdfFromSumPdf Λ (rayleighSumPdf K) x))) μ := by
  let Y : Ω → ℝ := fun ω ↦ Λ * (∑ k : Fin K, c k ω) ^ 2
  let f : ℝ → ℝ := channelPowerPdfFromSumPdf Λ (rayleighSumPdf K)
  let ν : Measure ℝ := volume.withDensity (fun x ↦ ENNReal.ofReal (f x))
  have hS_meas : AEMeasurable (fun ω ↦ ∑ k : Fin K, c k ω) μ := by
    have hfun : (∑ k : Fin K, c k) = fun ω ↦ ∑ k : Fin K, c k ω := by
      ext ω
      exact Finset.sum_apply ω Finset.univ c
    rw [← hfun]
    exact Finset.aemeasurable_sum Finset.univ fun k _ ↦ (hlaw k).aemeasurable
  have hY_meas : AEMeasurable Y μ := (hS_meas.pow_const 2).const_mul Λ
  refine ⟨hY_meas, ?_⟩
  have hIic_eq : ∀ y : ℝ, (μ.map Y) (Iic y) = ν (Iic y) := by
    intro y
    rw [Measure.map_apply_of_aemeasurable hY_meas measurableSet_Iic]
    by_cases hy : 0 ≤ y
    · have hcdf := theorem1_channelPower_cdf_eq_integral hK hΛ hy hindep hlaw
      have hfin : μ (Y ⁻¹' Iic y) ≠ ⊤ := measure_ne_top _ _
      rw [← ENNReal.ofReal_toReal hfin, ← measureReal_def]
      change ENNReal.ofReal (μ.real {ω | Λ * (∑ k : Fin K, c k ω) ^ 2 ≤ y}) = ν (Iic y)
      rw [hcdf, show ν (Iic y) = ∫⁻ x in Iic y, ENNReal.ofReal (f x) from
        withDensity_apply _ measurableSet_Iic]
      have hlint : (∫⁻ x in Iic y, ENNReal.ofReal (f x)) =
          ∫⁻ x in Ioc 0 y, ENNReal.ofReal (f x) := by
        rw [← lintegral_indicator measurableSet_Iic, ← lintegral_indicator measurableSet_Ioc]
        refine lintegral_congr fun x ↦ ?_
        simp only [Set.indicator_apply, Set.mem_Iic, Set.mem_Ioc]
        by_cases hx : 0 < x
        · simp [hx]
        · simp [f, hx, channelPowerPdfFromSumPdf_rayleighSumPdf_of_nonpos hΛ (not_lt.mp hx)]
      rw [hlint]
      have hint_Ioc : IntegrableOn f (Ioc 0 y) :=
        (intervalIntegrable_iff_integrableOn_Ioc_of_le hy).mp
          (intervalIntegrable_channelPowerPdfFromSumPdf hΛ hy (continuous_rayleighSumPdf K))
      have hnn_Ioc : ∀ᵐ x ∂(volume.restrict (Ioc 0 y)), 0 ≤ f x :=
        ae_of_all _ fun x ↦ channelPowerPdfFromSumPdf_rayleighSumPdf_nonneg hΛ x
      rw [← ofReal_integral_eq_lintegral_ofReal hint_Ioc hnn_Ioc,
        ← intervalIntegral.integral_of_le hy]
    · push Not at hy
      have hempty : Y ⁻¹' Iic y = ∅ := by
        ext ω
        simp only [Set.mem_preimage, Set.mem_Iic, Set.mem_empty_iff_false, iff_false, not_le]
        exact hy.trans_le (mul_nonneg hΛ.le (sq_nonneg _))
      rw [hempty, measure_empty, show ν (Iic y) = ∫⁻ x in Iic y, ENNReal.ofReal (f x) from
        withDensity_apply _ measurableSet_Iic]
      symm
      rw [lintegral_eq_zero_iff
        (measurable_channelPowerPdfFromSumPdf_rayleighSumPdf K Λ).ennreal_ofReal]
      refine (ae_restrict_iff' measurableSet_Iic).mpr (ae_of_all _ fun x hx ↦ ?_)
      simp [channelPowerPdfFromSumPdf_rayleighSumPdf_of_nonpos hΛ (hx.trans hy.le)]
  let _ : IsProbabilityMeasure (μ.map Y) :=
    ⟨by
      rw [Measure.map_apply_of_aemeasurable hY_meas MeasurableSet.univ, Set.preimage_univ,
        measure_univ]⟩
  let _ : IsProbabilityMeasure ν := by
    constructor
    have hunion : (⋃ n : ℕ, Iic (n : ℝ)) = Set.univ := by
      ext x
      simp only [Set.mem_iUnion, Set.mem_Iic, Set.mem_univ, iff_true]
      exact exists_nat_ge x
    have hmono : Monotone (fun n : ℕ ↦ Iic (n : ℝ)) :=
      fun _ _ h ↦ Iic_subset_Iic.mpr (Nat.cast_le.mpr h)
    rw [← hunion, hmono.measure_iUnion]
    simp_rw [← hIic_eq]
    rw [← hmono.measure_iUnion, hunion, measure_univ]
  exact Measure.ext_of_Iic _ _ hIic_eq

/-! ### 3. Corollary 1: Gamma Model for Small-Scale RIS Fading Power -/

/-- Gamma probability density function $f_{|f_{BU}|^2}(x) = \frac{x^{a-1}}{\Gamma(a) b^a}
\exp\left(-\frac{x}{b}\right)$ for the RIS-aided small-scale fading power $|f_{BU}|^2$ with shape
coefficient $a$ and scale coefficient $b$ (Corollary 1, Eq. (16), line 218). -/
def fadingPowerGammaPdf (a b x : ℝ) : ℝ :=
  x ^ (a - 1) / (Real.Gamma a * b ^ a) * Real.exp (-x / b)

theorem fadingPowerGammaPdf_def (a b x : ℝ) :
    fadingPowerGammaPdf a b x = x ^ (a - 1) / (Real.Gamma a * b ^ a) * Real.exp (-x / b) := by
  rfl

/-- Gamma cumulative distribution function $F_{|f_{BU}|^2}(x) = \frac{\gamma(a, x/b)}{\Gamma(a)}$
for the RIS-aided small-scale fading power $|f_{BU}|^2$ (Corollary 1, Eq. (17), line 219). -/
def fadingPowerGammaCdf (a b x : ℝ) : ℝ :=
  TauCeti.lowerIncompleteGamma a (x / b) / Real.Gamma a

theorem fadingPowerGammaCdf_def (a b x : ℝ) :
    fadingPowerGammaCdf a b x = TauCeti.lowerIncompleteGamma a (x / b) / Real.Gamma a := by
  rfl

/-- Bridge from `fadingPowerGammaPdf a b x` ($x \ge 0, b > 0$) to Mathlib's canonical
`ProbabilityTheory.gammaPDFReal a b⁻¹ x`. -/
theorem fadingPowerGammaPdf_eq_gammaPDFReal (a : ℝ) {b x : ℝ} (hb : 0 < b) (hx : 0 ≤ x) :
    fadingPowerGammaPdf a b x = ProbabilityTheory.gammaPDFReal a b⁻¹ x := by
  rw [TauCeti.Probability.gammaPDFReal_of_nonneg hx, fadingPowerGammaPdf_def,
    Real.inv_rpow hb.le, neg_div, inv_mul_eq_div]
  ring

/-- Bridge from `fadingPowerGammaCdf a b x` to `TauCeti.regularizedGamma a (x / b)`. -/
@[simp, grind =]
theorem fadingPowerGammaCdf_eq_regularizedGamma (a b x : ℝ) :
    fadingPowerGammaCdf a b x = TauCeti.regularizedGamma a (x / b) := by
  rw [fadingPowerGammaCdf_def, TauCeti.regularizedGamma_eq_div]

/-- Bridge from `fadingPowerGammaCdf a b x` ($a > 0, b > 0$) to the cumulative distribution
function of Mathlib's canonical Gamma measure `ProbabilityTheory.gammaMeasure a b⁻¹`. -/
theorem fadingPowerGammaCdf_eq_cdf_gammaMeasure {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (x : ℝ) :
    fadingPowerGammaCdf a b x = ProbabilityTheory.cdf (ProbabilityTheory.gammaMeasure a b⁻¹) x := by
  rw [fadingPowerGammaCdf_eq_regularizedGamma,
    TauCeti.Probability.cdf_gammaMeasure_eq ha (inv_pos.mpr hb) x, inv_mul_eq_div]

/-- For $a > 0, b > 0, x > 0$, the derivative of `fadingPowerGammaCdf a b` at $x$ is
`fadingPowerGammaPdf a b x`. -/
theorem hasDerivAt_fadingPowerGammaCdf {a b x : ℝ} (ha : 0 < a) (hb : 0 < b) (hx : 0 < x) :
    HasDerivAt (fadingPowerGammaCdf a b) (fadingPowerGammaPdf a b x) x := by
  have hfun : fadingPowerGammaCdf a b = fun y ↦ TauCeti.regularizedGamma a (y / b) :=
    funext (fadingPowerGammaCdf_eq_regularizedGamma a b)
  rw [hfun]
  have houter := TauCeti.hasDerivAt_regularizedGamma ha (div_pos hx hb)
  have hinner : HasDerivAt (fun y : ℝ ↦ y / b) (1 / b) x :=
    (hasDerivAt_id x).div_const b
  refine (houter.comp x hinner).congr_deriv ?_
  rw [fadingPowerGammaPdf_def, Real.div_rpow hx.le hb.le]
  have hb_pow : b ^ (a - 1) * b = b ^ a := by
    nth_rw 2 [← Real.rpow_one b]
    rw [← Real.rpow_add hb, sub_add_cancel]
  have hGa : Real.Gamma a ≠ 0 := (Real.Gamma_pos_of_pos ha).ne'
  have hb1 : b ^ (a - 1) ≠ 0 := (Real.rpow_pos_of_pos hb (a - 1)).ne'
  rw [← hb_pow, neg_div]
  field_simp [hGa, hb.ne', hb1]

/-- For $a > 0, b > 0, x \ge 0$, the definite integral of `fadingPowerGammaPdf a b` over $[0, x]$
equals `fadingPowerGammaCdf a b x`. -/
theorem integral_fadingPowerGammaPdf {a b x : ℝ} (ha : 0 < a) (hb : 0 < b) (hx : 0 ≤ x) :
    ∫ t in (0 : ℝ)..x, fadingPowerGammaPdf a b t = fadingPowerGammaCdf a b x := by
  have hsubst := intervalIntegral.integral_comp_div (a := (0 : ℝ)) (b := x) (c := b)
    (fun u : ℝ ↦ u ^ (a - 1) * Real.exp (-u)) hb.ne'
  rw [zero_div, smul_eq_mul] at hsubst
  have hsubst' : (∫ u in (0 : ℝ)..x / b, u ^ (a - 1) * Real.exp (-u)) =
      b⁻¹ * ∫ t in (0 : ℝ)..x, (t / b) ^ (a - 1) * Real.exp (-(t / b)) := by
    rw [hsubst, inv_mul_cancel_left₀ hb.ne']
  rw [fadingPowerGammaCdf_def, TauCeti.lowerIncompleteGamma_eq_integral (div_nonneg hx hb.le),
    hsubst', ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_div]
  refine intervalIntegral.integral_congr fun t ht ↦ ?_
  rw [uIcc_of_le hx] at ht
  rw [fadingPowerGammaPdf_def, Real.div_rpow ht.1 hb.le, neg_div]
  have hb_pow : b * b ^ (a - 1) = b ^ a := by
    nth_rw 1 [← Real.rpow_one b]
    rw [← Real.rpow_add hb, add_sub_cancel]
  have hGa : Real.Gamma a ≠ 0 := (Real.Gamma_pos_of_pos ha).ne'
  have hb1 : b ^ (a - 1) ≠ 0 := (Real.rpow_pos_of_pos hb (a - 1)).ne'
  rw [← hb_pow]
  field_simp [hGa, hb.ne', hb1]

/-- The Gamma fading power PDF integrates to $1$ over $(0, \infty)$ for $a > 0, b > 0$. -/
theorem integral_fadingPowerGammaPdf_Ioi {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    ∫ x in Ioi (0 : ℝ), fadingPowerGammaPdf a b x = 1 := by
  have h := TauCeti.Probability.mgf_id_gammaMeasure (a := a) (r := b⁻¹) ha (inv_pos.mpr hb)
    (t := 0) (inv_pos.mpr hb)
  rw [ProbabilityTheory.mgf, TauCeti.Probability.integral_gammaMeasure_eq_integral_Ioi ha
    (inv_pos.mpr hb)] at h
  simp only [id_eq, zero_mul, Real.exp_zero, smul_eq_mul, mul_one, zero_div, sub_zero,
    Real.one_rpow] at h
  rw [← h]
  refine setIntegral_congr_fun measurableSet_Ioi fun _ _ ↦ ?_
  rw [fadingPowerGammaPdf_def, Real.inv_rpow hb.le, neg_div, inv_mul_eq_div]
  ring

/-- **Laplace transform of the Gamma small-scale fading power distribution** (used in Appendix B
Eq. (B.1) and (B.3)): for $a > 0, b > 0, s \ge 0$,
$\int_0^\infty f_{|f_{BU}|^2}(x) \exp(-sx)\,dx = (1 + b s)^{-a}$. -/
theorem laplace_fadingPowerGammaPdf {a b s : ℝ} (ha : 0 < a) (hb : 0 < b) (hs : 0 ≤ s) :
    ∫ x in Ioi (0 : ℝ), fadingPowerGammaPdf a b x * Real.exp (-s * x) = (1 + b * s) ^ (-a) := by
  have ht : -s < b⁻¹ := lt_of_le_of_lt (neg_nonpos.mpr hs) (inv_pos.mpr hb)
  have h := TauCeti.Probability.mgf_id_gammaMeasure (a := a) (r := b⁻¹) ha (inv_pos.mpr hb) ht
  rw [ProbabilityTheory.mgf, TauCeti.Probability.integral_gammaMeasure_eq_integral_Ioi ha
    (inv_pos.mpr hb)] at h
  simp only [id_eq, smul_eq_mul, div_inv_eq_mul, neg_mul, sub_neg_eq_add] at h
  rw [mul_comm s b] at h
  rw [← h]
  refine setIntegral_congr_fun measurableSet_Ioi fun _ _ ↦ ?_
  rw [fadingPowerGammaPdf_def, Real.inv_rpow hb.le, neg_div, inv_mul_eq_div, neg_mul]
  ring

/-- For $a > 0$ and $b > 0$, `fadingPowerGammaCdf a b` is strictly increasing on $[0, \infty)$. -/
theorem strictMonoOn_fadingPowerGammaCdf {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    StrictMonoOn (fadingPowerGammaCdf a b) (Ici 0) := by
  intro x hx y hy hxy
  rw [fadingPowerGammaCdf_eq_regularizedGamma, fadingPowerGammaCdf_eq_regularizedGamma]
  exact TauCeti.strictMonoOn_regularizedGamma ha (div_nonneg hx hb.le) (div_nonneg hy hb.le)
    (div_lt_div_of_pos_right hxy hb)

/-- **Section V scale-monotonicity observation (line 353)**: for fixed shape $a > 0$ and threshold
$x > 0$, a smaller scale parameter $0 < b_1 < b_2$ (corresponding to a lower RIS reflection
coefficient $\beta$) strictly increases the CDF $F_{|f_{BU}|^2}(x)$ (i.e., stochastically smaller
channel power). -/
theorem fadingPowerGammaCdf_strictAntiOn_scale {a x b₁ b₂ : ℝ} (ha : 0 < a) (hx : 0 < x)
    (hb₁ : 0 < b₁) (hb : b₁ < b₂) :
    fadingPowerGammaCdf a b₂ x < fadingPowerGammaCdf a b₁ x := by
  have hb₂ : 0 < b₂ := hb₁.trans hb
  rw [fadingPowerGammaCdf_eq_regularizedGamma, fadingPowerGammaCdf_eq_regularizedGamma]
  exact TauCeti.strictMonoOn_regularizedGamma ha (div_pos hx hb₂).le (div_pos hx hb₁).le
    (div_lt_div_of_pos_left hx hb₁ hb)

/-- **Section V element-number observation (line 353)**: for fixed scale $b > 0$ and threshold
$x > 0$, increasing the shape parameter from $a > 0$ to $a + 1$ strictly decreases the CDF
$F_{|f_{BU}|^2}(x)$ (i.e., stochastically larger channel power with more RIS elements). -/
theorem fadingPowerGammaCdf_add_one_lt {a b x : ℝ} (ha : 0 < a) (hb : 0 < b) (hx : 0 < x) :
    fadingPowerGammaCdf (a + 1) b x < fadingPowerGammaCdf a b x := by
  have hxb : 0 < x / b := div_pos hx hb
  rw [fadingPowerGammaCdf_eq_regularizedGamma, fadingPowerGammaCdf_eq_regularizedGamma,
    TauCeti.regularizedGamma_add_one ha hxb.le, sub_lt_self_iff]
  have hGa1 : 0 < Real.Gamma (a + 1) := Real.Gamma_pos_of_pos (by linarith)
  positivity

end Papers.arxiv_2103_02450

end

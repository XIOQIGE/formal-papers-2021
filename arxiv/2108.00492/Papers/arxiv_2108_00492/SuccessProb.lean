module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jinming Wen, Xiao Wen Chang, "On the
   Success Probability of Three Detectors for the Box-Constrained Integer Linear Model",
   arXiv:2108.00492 (v1), https://arxiv.org/abs/2108.00492. Public domain dedication under CC0
   1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Mathlib.Probability.Distributions.Gaussian.Real
public import TauCeti.Analysis.SpecialFunctions.Erf.Basic
public import Papers.arxiv_2108_00492.Defs

import TauCeti.MeasureTheory.Measure.PiWithDensity
import TauCeti.Probability.Cdf.Density
import TauCeti.Probability.Density
import TauCeti.Probability.Distributions.Gaussian.Cdf
import TauCeti.Probability.Distributions.Uniform.Finite

/-!
# Gaussian Noise Measure, Success Probabilities, and `\phi_\sigma(\zeta)`

This module formalizes the isotropic Gaussian noise law `\mathcal{N}(0, \sigma^2 I_n)`, the nine
success probabilities of Table I (`\label{t:symbol}`), the uniform-prior total probability
decomposition (`\eqref{e:PBRR}` / `\eqref{e:PBLR}`), and the Gaussian error-function integral
`\phi_\sigma(\zeta)` (`\eqref{e:varphi}`) for Jinming Wen and Xiao-Wen Chang, *"On the Success
Probability of Three Detectors for the Box-Constrained Integer Linear Model"*
(`arXiv:2108.00492v1`).

## Main declarations

* `Papers.arxiv_2108_00492.gaussianVecMeasure`,
  `Papers.arxiv_2108_00492.gaussianVecMeasure_real_eq_integral`: isotropic Gaussian noise measure
  `\mathcal{N}(0, \sigma^2 I_n)` and its density integral formula.
* `Papers.arxiv_2108_00492.detDetectorSuccessProb`,
  `Papers.arxiv_2108_00492.randDetectorSuccessProb`,
  `Papers.arxiv_2108_00492.randDetectorSuccessProb_eq_sum_detDetectorSuccessProb`: deterministic
  and random-parameter detector success probabilities and the law of total probability over
  `\mathcal{B}`.
* `Papers.arxiv_2108_00492.detBoxRoundingSuccessProb`,
  `Papers.arxiv_2108_00492.randBoxRoundingSuccessProb`,
  `Papers.arxiv_2108_00492.ordRoundingSuccessProb`,
  `Papers.arxiv_2108_00492.detBoxBabaiSuccessProb`,
  `Papers.arxiv_2108_00492.randBoxBabaiSuccessProb`,
  `Papers.arxiv_2108_00492.ordBabaiSuccessProb`,
  `Papers.arxiv_2108_00492.detBILSSuccessProb`,
  `Papers.arxiv_2108_00492.randBILSSuccessProb`,
  `Papers.arxiv_2108_00492.ordILSSuccessProb`: the nine success probabilities listed in Table I
  (`\label{t:symbol}`).
* `Papers.arxiv_2108_00492.phiSigma`,
  `Papers.arxiv_2108_00492.phiSigma_eq_intervalIntegral_zero`,
  `Papers.arxiv_2108_00492.phiSigma_eq_intervalIntegral_half`,
  `Papers.arxiv_2108_00492.gaussianReal_real_Iic_half`,
  `Papers.arxiv_2108_00492.gaussianReal_real_Ioi_neg_half`,
  `Papers.arxiv_2108_00492.gaussianReal_real_Ioc_half`,
  `Papers.arxiv_2108_00492.gaussianReal_real_Icc_half`: the Gaussian integral function
  `\phi_\sigma(\zeta)` (`\eqref{e:varphi}`) and its 1D Gaussian interval-mass identities.

## Source correspondence

* Section I (`\label{s:introduction}`), `\eqref{e:model}`, Table I (`\label{t:symbol}`).
* Section II-C, `\eqref{e:varphi}`.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set Real Matrix
open scoped Topology ENNReal NNReal

namespace Papers.arxiv_2108_00492

/-- Local typeclass helper so `gaussianReal μ ⟨r, hr⟩` is recognized as a probability measure. -/
local instance instIsProbabilityMeasureGaussianRealMk (μ : ℝ) (r : ℝ) (hr : 0 ≤ r) :
    IsProbabilityMeasure (gaussianReal μ ⟨r, hr⟩) :=
  instIsProbabilityMeasureGaussianReal μ (⟨r, hr⟩ : ℝ≥0)

/-- The `n`-dimensional isotropic Gaussian noise measure `\mathcal{N}(0, \sigma^2 I_n)`. -/
def gaussianVecMeasure (n : ℕ) (σ : ℝ) : Measure (Fin n → ℝ) :=
  Measure.pi fun _ : Fin n => gaussianReal 0 ⟨σ ^ 2, sq_nonneg σ⟩

theorem gaussianVecMeasure_def (n : ℕ) (σ : ℝ) :
    gaussianVecMeasure n σ = Measure.pi fun _ : Fin n => gaussianReal 0 ⟨σ ^ 2, sq_nonneg σ⟩ := rfl

/-- `gaussianVecMeasure n σ` is a probability measure for every dimension `n` and scale `σ`. -/
instance isProbabilityMeasure_gaussianVecMeasure (n : ℕ) (σ : ℝ) :
    IsProbabilityMeasure (gaussianVecMeasure n σ) := by
  rw [gaussianVecMeasure_def]; infer_instance

private abbrev gaussVar (σ : ℝ) : ℝ≥0 := ⟨σ ^ 2, sq_nonneg σ⟩

private theorem gaussVar_ne_zero {σ : ℝ} (hσ : 0 < σ) : gaussVar σ ≠ 0 :=
  fun h => pow_ne_zero 2 hσ.ne' (congrArg NNReal.toReal h)

private theorem sqrt_two_mul_gaussVar {σ : ℝ} (hσ : 0 < σ) :
    Real.sqrt (2 * (gaussVar σ : ℝ)) = Real.sqrt 2 * σ := by
  change Real.sqrt (2 * σ ^ 2) = _; rw [Real.sqrt_mul zero_le_two, Real.sqrt_sq hσ.le]

private theorem sqrt_two_pi_mul_gaussVar {σ : ℝ} (hσ : 0 < σ) :
    Real.sqrt (2 * Real.pi * (gaussVar σ : ℝ)) = Real.sqrt (2 * Real.pi) * σ := by
  change Real.sqrt (2 * Real.pi * σ ^ 2) = _
  rw [Real.sqrt_mul (by positivity), Real.sqrt_sq hσ.le]

private theorem prod_gaussianPDFReal_zero_sq {n : ℕ} {σ : ℝ} (hσ : 0 < σ) (ξ : Fin n → ℝ) :
    ∏ i : Fin n, gaussianPDFReal 0 (gaussVar σ) (ξ i) =
      ((Real.sqrt (2 * Real.pi) * σ) ^ n)⁻¹ *
        Real.exp (-‖WithLp.toLp 2 ξ‖ ^ 2 / (2 * σ ^ 2)) := by
  have hterm : ∀ i : Fin n, gaussianPDFReal 0 (gaussVar σ) (ξ i) =
      (Real.sqrt (2 * Real.pi) * σ)⁻¹ * Real.exp (-(ξ i) ^ 2 / (2 * σ ^ 2)) := fun i => by
    rw [gaussianPDFReal_def]; dsimp only; rw [sub_zero, sqrt_two_pi_mul_gaussVar hσ]; rfl
  simp only [hterm, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    inv_pow, ← Real.exp_sum]
  congr 2; rw [PiLp.norm_sq_eq_of_L2]; simp only [Real.norm_eq_abs, sq_abs]
  rw [← Finset.sum_div]; simp_rw [neg_div]; rw [Finset.sum_neg_distrib, neg_div]

private theorem gaussianVecMeasure_eq_withDensity {n : ℕ} {σ : ℝ} (hσ : 0 < σ) :
    gaussianVecMeasure n σ =
      (volume : Measure (Fin n → ℝ)).withDensity fun ξ =>
        ENNReal.ofReal (∏ i : Fin n, gaussianPDFReal 0 (gaussVar σ) (ξ i)) := by
  have h1D : (gaussianReal 0 (gaussVar σ) : Measure ℝ) =
      volume.withDensity fun x => ENNReal.ofReal (gaussianPDFReal 0 (gaussVar σ) x) := by
    rw [gaussianReal_of_var_ne_zero 0 (gaussVar_ne_zero hσ), gaussianPDF_def]
  have : IsProbabilityMeasure
      (volume.withDensity fun x => ENNReal.ofReal (gaussianPDFReal 0 (gaussVar σ) x)) := by
    rw [← h1D]; infer_instance
  change (Measure.pi fun _ : Fin n => gaussianReal 0 (gaussVar σ)) = _
  rw [show (fun _ : Fin n => (gaussianReal 0 (gaussVar σ) : Measure ℝ)) =
      fun _ : Fin n => volume.withDensity fun x => ENNReal.ofReal (gaussianPDFReal 0 (gaussVar σ) x)
      from funext fun _ => h1D,
    TauCeti.pi_withDensity (fun _ : Fin n => (volume : Measure ℝ)) fun _ =>
      (measurable_gaussianPDFReal 0 (gaussVar σ)).ennreal_ofReal]
  change (volume : Measure (Fin n → ℝ)).withDensity _ = _
  exact withDensity_congr_ae (Filter.Eventually.of_forall fun ξ =>
    (ENNReal.ofReal_prod_of_nonneg fun i _ => gaussianPDFReal_nonneg 0 (gaussVar σ) (ξ i)).symm)

/-- For `0 < σ`, `(gaussianVecMeasure n σ).real s` equals the integral of the Gaussian density. -/
theorem gaussianVecMeasure_real_eq_integral {n : ℕ} {σ : ℝ} (hσ : 0 < σ)
    (s : Set (Fin n → ℝ)) :
    (gaussianVecMeasure n σ).real s =
      ((Real.sqrt (2 * Real.pi) * σ) ^ n)⁻¹ *
        ∫ ξ in s, Real.exp (-‖WithLp.toLp 2 ξ‖ ^ 2 / (2 * σ ^ 2)) := by
  let ρ : (Fin n → ℝ) → ℝ := fun ξ => ∏ i : Fin n, gaussianPDFReal 0 (gaussVar σ) (ξ i)
  have hρ_meas : Measurable ρ := Finset.measurable_prod _ fun i _ =>
    (measurable_gaussianPDFReal 0 (gaussVar σ)).comp (measurable_pi_apply i)
  have hρ_nn : ∀ ξ, 0 ≤ ρ ξ := fun ξ =>
    Finset.prod_nonneg fun i _ => gaussianPDFReal_nonneg 0 (gaussVar σ) (ξ i)
  have hdens := gaussianVecMeasure_eq_withDensity (n := n) hσ
  have hρ_int : Integrable ρ (volume : Measure (Fin n → ℝ)) :=
    TauCeti.Probability.integrable_of_eq_withDensity hdens
      hρ_meas.aemeasurable (ae_of_all _ hρ_nn)
  have happly : gaussianVecMeasure n σ s = ENNReal.ofReal (∫ ξ in s, ρ ξ) := by
    rw [hdens, withDensity_apply' _ s,
      ofReal_integral_eq_lintegral_ofReal hρ_int.restrict (ae_of_all _ hρ_nn)]
  rw [measureReal_def, happly, ENNReal.toReal_ofReal (integral_nonneg hρ_nn)]
  simp_rw [ρ, prod_gaussianPDFReal_zero_sq hσ, integral_const_mul]

/-- Deterministic success probability `\Pr(D(R \hat{x} + \tilde{v}) = \hat{x})` under
`\tilde{v} \sim \mathcal{N}(0, \sigma^2 I_n)`. -/
def detDetectorSuccessProb {n : ℕ} (R : Matrix (Fin n) (Fin n) ℝ) (σ : ℝ)
    (D : (Fin n → ℝ) → (Fin n → ℤ)) (xhat : Fin n → ℤ) : ℝ :=
  (gaussianVecMeasure n σ).real {v : Fin n → ℝ | D (R *ᵥ intVecToReal xhat + v) = xhat}

theorem detDetectorSuccessProb_def {n : ℕ} (R : Matrix (Fin n) (Fin n) ℝ) (σ : ℝ)
    (D : (Fin n → ℝ) → (Fin n → ℤ)) (xhat : Fin n → ℤ) :
    detDetectorSuccessProb R σ D xhat =
      (gaussianVecMeasure n σ).real {v : Fin n → ℝ | D (R *ᵥ intVecToReal xhat + v) = xhat} := rfl

/-- Random-parameter success probability `\Pr(D(R \hat{x} + \tilde{v}) = \hat{x})` for `\hat{x}`
uniform on `\mathcal{B}` independent of `\tilde{v} \sim \mathcal{N}(0, \sigma^2 I_n)`. -/
def randDetectorSuccessProb {n : ℕ} (ℓ u : Fin n → ℤ) (R : Matrix (Fin n) (Fin n) ℝ) (σ : ℝ)
    (D : (Fin n → ℝ) → (Fin n → ℤ)) : ℝ :=
  ((uniformOn (bilsBox ℓ u)).prod (gaussianVecMeasure n σ)).real
    {p : (Fin n → ℤ) × (Fin n → ℝ) | D (R *ᵥ intVecToReal p.1 + p.2) = p.1}

theorem randDetectorSuccessProb_def {n : ℕ} (ℓ u : Fin n → ℤ) (R : Matrix (Fin n) (Fin n) ℝ)
    (σ : ℝ) (D : (Fin n → ℝ) → (Fin n → ℤ)) :
    randDetectorSuccessProb ℓ u R σ D =
      ((uniformOn (bilsBox ℓ u)).prod (gaussianVecMeasure n σ)).real
        {p : (Fin n → ℤ) × (Fin n → ℝ) | D (R *ᵥ intVecToReal p.1 + p.2) = p.1} := rfl

/-- Law of total probability for a measurable detector `D` when `\hat{x}` is uniform on
`\mathcal{B}` and independent of `\tilde{v} \sim \mathcal{N}(0, \sigma^2 I_n)`. -/
theorem randDetectorSuccessProb_eq_sum_detDetectorSuccessProb {n : ℕ} {ℓ u : Fin n → ℤ}
    (hlu : ∀ i, ℓ i ≤ u i) (R : Matrix (Fin n) (Fin n) ℝ) (σ : ℝ)
    {D : (Fin n → ℝ) → (Fin n → ℤ)} (hD : Measurable D) :
    randDetectorSuccessProb ℓ u R σ D =
      (∏ i : Fin n, ((u i - ℓ i + 1 : ℤ) : ℝ))⁻¹ *
        ∑ xbar ∈ bilsFinbox ℓ u, detDetectorSuccessProb R σ D xbar := by
  let S : Set ((Fin n → ℤ) × (Fin n → ℝ)) := {p | D (R *ᵥ intVecToReal p.1 + p.2) = p.1}
  have hS : MeasurableSet S := by
    have hmul : Measurable fun p : (Fin n → ℤ) × (Fin n → ℝ) => R *ᵥ intVecToReal p.1 :=
      (Measurable.of_discrete (f := fun x : Fin n → ℤ => R *ᵥ intVecToReal x)).comp measurable_fst
    exact measurableSet_eq_fun (hD.comp (hmul.add measurable_snd)) measurable_fst
  have hunif : uniformOn (bilsBox ℓ u) = Measure.uniformOfFinset (bilsFinbox ℓ u) := by
    rw [← coe_bilsFinbox, Finset.uniformOn_coe_finset_eq_uniformOfFinset]
  rw [randDetectorSuccessProb_def, measureReal_def, Measure.prod_apply hS, hunif,
    Measure.uniformOfFinset, lintegral_finsetSum_measure]
  have hdirac : ∀ xbar ∈ bilsFinbox ℓ u,
      ∫⁻ x, gaussianVecMeasure n σ (Prod.mk x ⁻¹' S) ∂
          ((bilsFinbox ℓ u).card : ℝ≥0∞)⁻¹ • Measure.dirac xbar =
        ((bilsFinbox ℓ u).card : ℝ≥0∞)⁻¹ *
          gaussianVecMeasure n σ {v : Fin n → ℝ | D (R *ᵥ intVecToReal xbar + v) = xbar} := by
    intro xbar _; rw [lintegral_smul_measure, lintegral_dirac, smul_eq_mul]; rfl
  rw [Finset.sum_congr rfl hdirac, ← Finset.mul_sum,
    ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_natCast,
    card_bilsFinbox_eq_prod hlu,
    ENNReal.toReal_sum (fun xbar _ => measure_ne_top (gaussianVecMeasure n σ) _)]
  rfl

/-- Success probability `P_{\mathrm{D}}^{\mathrm{BR}}(\hat{x})` (Table I, `\label{t:symbol}`). -/
def detBoxRoundingSuccessProb {n : ℕ} (ℓ u : Fin n → ℤ) (R : Matrix (Fin n) (Fin n) ℝ)
    (σ : ℝ) (xhat : Fin n → ℤ) : ℝ :=
  detDetectorSuccessProb R σ (boxRoundingDetector ℓ u R) xhat

theorem detBoxRoundingSuccessProb_def {n : ℕ} (ℓ u : Fin n → ℤ) (R : Matrix (Fin n) (Fin n) ℝ)
    (σ : ℝ) (xhat : Fin n → ℤ) :
    detBoxRoundingSuccessProb ℓ u R σ xhat =
      detDetectorSuccessProb R σ (boxRoundingDetector ℓ u R) xhat := rfl

/-- Success probability `P_{\mathrm{R}}^{\mathrm{BR}}` (Table I, `\label{t:symbol}`). -/
def randBoxRoundingSuccessProb {n : ℕ} (ℓ u : Fin n → ℤ) (R : Matrix (Fin n) (Fin n) ℝ)
    (σ : ℝ) : ℝ := randDetectorSuccessProb ℓ u R σ (boxRoundingDetector ℓ u R)

theorem randBoxRoundingSuccessProb_def {n : ℕ} (ℓ u : Fin n → ℤ) (R : Matrix (Fin n) (Fin n) ℝ)
    (σ : ℝ) :
    randBoxRoundingSuccessProb ℓ u R σ =
      randDetectorSuccessProb ℓ u R σ (boxRoundingDetector ℓ u R) := rfl

/-- Success probability `P^{\mathrm{OR}}` of ordinary rounding (Table I, `\label{t:symbol}`). -/
def ordRoundingSuccessProb {n : ℕ} (R : Matrix (Fin n) (Fin n) ℝ) (σ : ℝ) : ℝ :=
  detDetectorSuccessProb R σ (ordRoundingDetector R) 0

theorem ordRoundingSuccessProb_def {n : ℕ} (R : Matrix (Fin n) (Fin n) ℝ) (σ : ℝ) :
    ordRoundingSuccessProb R σ = detDetectorSuccessProb R σ (ordRoundingDetector R) 0 := rfl

/-- For nonsingular `R`, ordinary rounding success probability is independent of `\hat{x}`. -/
theorem detDetectorSuccessProb_ordRoundingDetector_eq {n : ℕ} {R : Matrix (Fin n) (Fin n) ℝ}
    (hR : IsUnit R.det) (σ : ℝ) (xhat : Fin n → ℤ) :
    detDetectorSuccessProb R σ (ordRoundingDetector R) xhat = ordRoundingSuccessProb R σ := by
  rw [ordRoundingSuccessProb_def, detDetectorSuccessProb_def, detDetectorSuccessProb_def]
  congr 1; ext v; simp only [Set.mem_ofPred_eq, ordRoundingDetector_eq_iff hR]

/-- Success probability `P_{\mathrm{D}}^{\mathrm{BB}}(\hat{x})` (Table I, `\label{t:symbol}`). -/
def detBoxBabaiSuccessProb {n : ℕ} (ℓ u : Fin n → ℤ) (R : Matrix (Fin n) (Fin n) ℝ)
    (σ : ℝ) (xhat : Fin n → ℤ) : ℝ :=
  detDetectorSuccessProb R σ (boxBabaiDetector ℓ u R) xhat

theorem detBoxBabaiSuccessProb_def {n : ℕ} (ℓ u : Fin n → ℤ) (R : Matrix (Fin n) (Fin n) ℝ)
    (σ : ℝ) (xhat : Fin n → ℤ) :
    detBoxBabaiSuccessProb ℓ u R σ xhat =
      detDetectorSuccessProb R σ (boxBabaiDetector ℓ u R) xhat := rfl

/-- Success probability `P_{\mathrm{R}}^{\mathrm{BB}}` (Table I, `\label{t:symbol}`). -/
def randBoxBabaiSuccessProb {n : ℕ} (ℓ u : Fin n → ℤ) (R : Matrix (Fin n) (Fin n) ℝ)
    (σ : ℝ) : ℝ := randDetectorSuccessProb ℓ u R σ (boxBabaiDetector ℓ u R)

theorem randBoxBabaiSuccessProb_def {n : ℕ} (ℓ u : Fin n → ℤ) (R : Matrix (Fin n) (Fin n) ℝ)
    (σ : ℝ) :
    randBoxBabaiSuccessProb ℓ u R σ =
      randDetectorSuccessProb ℓ u R σ (boxBabaiDetector ℓ u R) := rfl

/-- Success probability `P^{\mathrm{OB}}` of ordinary Babai (Table I, `\label{t:symbol}`). -/
def ordBabaiSuccessProb {n : ℕ} (R : Matrix (Fin n) (Fin n) ℝ) (σ : ℝ) : ℝ :=
  detDetectorSuccessProb R σ (ordBabaiDetector R) 0

theorem ordBabaiSuccessProb_def {n : ℕ} (R : Matrix (Fin n) (Fin n) ℝ) (σ : ℝ) :
    ordBabaiSuccessProb R σ = detDetectorSuccessProb R σ (ordBabaiDetector R) 0 := rfl

/-- For upper triangular `R` with positive diagonal entries, ordinary Babai success probability
is independent of `\hat{x}`. -/
theorem detDetectorSuccessProb_ordBabaiDetector_eq {n : ℕ} {R : Matrix (Fin n) (Fin n) ℝ}
    (hR : R.BlockTriangular id) (hR_pos : ∀ i, 0 < R i i) (σ : ℝ) (xhat : Fin n → ℤ) :
    detDetectorSuccessProb R σ (ordBabaiDetector R) xhat = ordBabaiSuccessProb R σ := by
  rw [ordBabaiSuccessProb_def, detDetectorSuccessProb_def, detDetectorSuccessProb_def]
  congr 1; ext v; simp only [Set.mem_ofPred_eq, ordBabaiDetector_eq_iff hR hR_pos]

/-- Success probability `P_{\mathrm{D}}^{\mathrm{BL}}(\hat{x})` (Table I, `\label{t:symbol}`). -/
def detBILSSuccessProb {n : ℕ} (R : Matrix (Fin n) (Fin n) ℝ) (σ : ℝ)
    (xBL : (Fin n → ℝ) → (Fin n → ℤ)) (xhat : Fin n → ℤ) : ℝ :=
  detDetectorSuccessProb R σ xBL xhat

theorem detBILSSuccessProb_def {n : ℕ} (R : Matrix (Fin n) (Fin n) ℝ) (σ : ℝ)
    (xBL : (Fin n → ℝ) → (Fin n → ℤ)) (xhat : Fin n → ℤ) :
    detBILSSuccessProb R σ xBL xhat = detDetectorSuccessProb R σ xBL xhat := rfl

/-- Success probability `P_{\mathrm{R}}^{\mathrm{BL}}` (Table I, `\label{t:symbol}`). -/
def randBILSSuccessProb {n : ℕ} (ℓ u : Fin n → ℤ) (R : Matrix (Fin n) (Fin n) ℝ) (σ : ℝ)
    (xBL : (Fin n → ℝ) → (Fin n → ℤ)) : ℝ := randDetectorSuccessProb ℓ u R σ xBL

theorem randBILSSuccessProb_def {n : ℕ} (ℓ u : Fin n → ℤ) (R : Matrix (Fin n) (Fin n) ℝ)
    (σ : ℝ) (xBL : (Fin n → ℝ) → (Fin n → ℤ)) :
    randBILSSuccessProb ℓ u R σ xBL = randDetectorSuccessProb ℓ u R σ xBL := rfl

/-- Success probability `P^{\mathrm{OL}}` of an OILS detector (Table I, `\label{t:symbol}`). -/
def ordILSSuccessProb {n : ℕ} (R : Matrix (Fin n) (Fin n) ℝ) (σ : ℝ)
    (xOL : (Fin n → ℝ) → (Fin n → ℤ)) (xhat : Fin n → ℤ) : ℝ :=
  detDetectorSuccessProb R σ xOL xhat

theorem ordILSSuccessProb_def {n : ℕ} (R : Matrix (Fin n) (Fin n) ℝ) (σ : ℝ)
    (xOL : (Fin n → ℝ) → (Fin n → ℤ)) (xhat : Fin n → ℤ) :
    ordILSSuccessProb R σ xOL xhat = detDetectorSuccessProb R σ xOL xhat := rfl

/-- The Gaussian integral function `\phi_\sigma(\zeta) = \mathrm{erf}(\zeta / (2\sqrt{2}\sigma))`
from `\eqref{e:varphi}`. -/
def phiSigma (σ ζ : ℝ) : ℝ := TauCeti.Real.erf (ζ / (2 * Real.sqrt 2 * σ))

theorem phiSigma_def (σ ζ : ℝ) :
    phiSigma σ ζ = TauCeti.Real.erf (ζ / (2 * Real.sqrt 2 * σ)) := rfl

@[simp] theorem phiSigma_zero (σ : ℝ) : phiSigma σ 0 = 0 := by simp [phiSigma_def]

@[simp] theorem phiSigma_neg (σ ζ : ℝ) : phiSigma σ (-ζ) = -phiSigma σ ζ := by
  rw [phiSigma_def, phiSigma_def, neg_div, TauCeti.Real.erf_neg]

/-- For `0 < σ` and `0 < ζ`, `\phi_\sigma(\zeta) > 0`. -/
theorem phiSigma_pos {σ ζ : ℝ} (hσ : 0 < σ) (hζ : 0 < ζ) : 0 < phiSigma σ ζ := by
  rw [phiSigma_def]; exact TauCeti.Real.erf_pos (by positivity)

/-- For `0 < σ` and `0 ≤ ζ`, `0 ≤ \phi_\sigma(\zeta)`. -/
theorem phiSigma_nonneg {σ ζ : ℝ} (hσ : 0 < σ) (hζ : 0 ≤ ζ) : 0 ≤ phiSigma σ ζ := by
  rw [phiSigma_def]; exact TauCeti.Real.erf_nonneg (by positivity)

/-- `\phi_\sigma(\zeta) < 1` for all `σ` and `ζ`. -/
theorem phiSigma_lt_one (σ ζ : ℝ) : phiSigma σ ζ < 1 := TauCeti.Real.erf_lt_one _

/-- `-1 < \phi_\sigma(\zeta)` for all `σ` and `ζ`. -/
theorem neg_one_lt_phiSigma (σ ζ : ℝ) : -1 < phiSigma σ ζ := TauCeti.Real.neg_one_lt_erf _

/-- For `0 < σ`, `\zeta \mapsto \phi_\sigma(\zeta)` is strictly increasing on `ℝ`. -/
theorem strictMono_phiSigma {σ : ℝ} (hσ : 0 < σ) : StrictMono (phiSigma σ) := fun _ _ hab => by
  rw [phiSigma_def, phiSigma_def]
  exact TauCeti.Real.strictMono_erf ((div_lt_div_iff_of_pos_right (by positivity)).mpr hab)

/-- First integral identity in `\eqref{e:varphi}`:
`\phi_\sigma(\zeta) = \frac{2}{\sqrt{2\pi}} \int_0^{\zeta/(2\sigma)} \exp(-\frac{1}{2} t^2)\,dt`. -/
theorem phiSigma_eq_intervalIntegral_zero {σ : ℝ} (hσ : 0 < σ) (ζ : ℝ) :
    phiSigma σ ζ =
      2 / Real.sqrt (2 * Real.pi) *
        ∫ t in (0 : ℝ)..(ζ / (2 * σ)), Real.exp (-(1 / 2 : ℝ) * t ^ 2) := by
  have h := TauCeti.Probability.intervalIntegral_gaussianPDFReal 0 (v := gaussVar σ) 0 (ζ / 2)
  rw [sqrt_two_mul_gaussVar hσ, sub_zero, sub_zero, zero_div, TauCeti.Real.erf_zero, sub_zero,
    show ζ / 2 / (Real.sqrt 2 * σ) = ζ / (2 * Real.sqrt 2 * σ) by ring, ← phiSigma_def] at h
  have hint : (∫ t in (0 : ℝ)..(ζ / 2), gaussianPDFReal 0 (gaussVar σ) t) =
      (Real.sqrt (2 * Real.pi))⁻¹ *
        ∫ u in (0 : ℝ)..(ζ / (2 * σ)), Real.exp (-(1 / 2 : ℝ) * u ^ 2) := by
    have hpdf : ∀ t : ℝ, gaussianPDFReal 0 (gaussVar σ) t =
        (Real.sqrt (2 * Real.pi) * σ)⁻¹ * Real.exp (-(1 / 2 : ℝ) * (t / σ) ^ 2) := fun t => by
      rw [gaussianPDFReal_def]; dsimp only; rw [sub_zero, sqrt_two_pi_mul_gaussVar hσ]
      congr 2; change -t ^ 2 / (2 * σ ^ 2) = _; field_simp
    simp_rw [hpdf]
    rw [intervalIntegral.integral_const_mul,
      intervalIntegral.integral_comp_div (fun u : ℝ => Real.exp (-(1 / 2 : ℝ) * u ^ 2)) hσ.ne',
      zero_div, div_div, smul_eq_mul]
    have hσne : σ ≠ 0 := hσ.ne'; field_simp
  rw [h, div_eq_iff (by norm_num : (2 : ℝ) ≠ 0)] at hint
  rw [hint]; ring

/-- Second integral identity in `\eqref{e:varphi}`:
`\phi_\sigma(\zeta) = \frac{\zeta}{\sqrt{2\pi}\sigma}
\int_{-1/2}^{1/2} \exp(-\frac{\zeta^2}{2\sigma^2} t^2)\,dt`. -/
theorem phiSigma_eq_intervalIntegral_half {σ : ℝ} (hσ : 0 < σ) (ζ : ℝ) :
    phiSigma σ ζ =
      ζ / (Real.sqrt (2 * Real.pi) * σ) *
        ∫ t in (-1 / 2 : ℝ)..(1 / 2 : ℝ), Real.exp (-(ζ ^ 2 / (2 * σ ^ 2)) * t ^ 2) := by
  by_cases hζ : ζ = 0
  · subst hζ; simp
  · have h := TauCeti.Probability.intervalIntegral_gaussianPDFReal 0
      (v := gaussVar σ) (-ζ / 2) (ζ / 2)
    rw [sqrt_two_mul_gaussVar hσ, sub_zero, sub_zero,
      show ζ / 2 / (Real.sqrt 2 * σ) = ζ / (2 * Real.sqrt 2 * σ) by ring,
      show -ζ / 2 / (Real.sqrt 2 * σ) = -(ζ / (2 * Real.sqrt 2 * σ)) by ring,
      TauCeti.Real.erf_neg, ← phiSigma_def,
      show (phiSigma σ ζ - -phiSigma σ ζ) / 2 = phiSigma σ ζ by ring] at h
    rw [← h]
    have hpdf : ∀ u : ℝ, gaussianPDFReal 0 (gaussVar σ) u =
        (Real.sqrt (2 * Real.pi) * σ)⁻¹ * Real.exp (-(1 / (2 * σ ^ 2)) * u ^ 2) := fun u => by
      rw [gaussianPDFReal_def]; dsimp only; rw [sub_zero, sqrt_two_pi_mul_gaussVar hσ]
      congr 2; change -u ^ 2 / (2 * σ ^ 2) = _; ring
    have hcomp := intervalIntegral.integral_comp_mul_left
      (f := fun u : ℝ => Real.exp (-(1 / (2 * σ ^ 2)) * u ^ 2))
      (a := (-1 / 2 : ℝ)) (b := (1 / 2 : ℝ)) hζ
    simp only [smul_eq_mul,
      show ζ * (-1 / 2 : ℝ) = -ζ / 2 by ring, show ζ * (1 / 2 : ℝ) = ζ / 2 by ring,
      show ∀ x : ℝ, -(1 / (2 * σ ^ 2)) * (ζ * x) ^ 2 = -(ζ ^ 2 / (2 * σ ^ 2)) * x ^ 2 from
        fun x => by ring] at hcomp
    simp_rw [hpdf]; rw [intervalIntegral.integral_const_mul, hcomp]
    have hσne : σ ≠ 0 := hσ.ne'
    have hπne : Real.sqrt (2 * Real.pi) ≠ 0 := by positivity
    field_simp

/-- Set-integral form of `\eqref{e:varphi}` over `[-1/2, 1/2]`. -/
theorem phiSigma_eq_setIntegral_Icc_half {σ : ℝ} (hσ : 0 < σ) (ζ : ℝ) :
    phiSigma σ ζ =
      ζ / (Real.sqrt (2 * Real.pi) * σ) *
        ∫ t in Set.Icc (-1 / 2 : ℝ) (1 / 2 : ℝ), Real.exp (-(ζ ^ 2 / (2 * σ ^ 2)) * t ^ 2) := by
  rw [phiSigma_eq_intervalIntegral_half hσ ζ,
    intervalIntegral.integral_of_le (by norm_num : (-1 / 2 : ℝ) ≤ 1 / 2),
    MeasureTheory.integral_Icc_eq_integral_Ioc]

/-- Set-integral form of `\eqref{e:varphi}` over `(-1/2, 1/2]`. -/
theorem phiSigma_eq_setIntegral_Ioc_half {σ : ℝ} (hσ : 0 < σ) (ζ : ℝ) :
    phiSigma σ ζ =
      ζ / (Real.sqrt (2 * Real.pi) * σ) *
        ∫ t in Set.Ioc (-1 / 2 : ℝ) (1 / 2 : ℝ), Real.exp (-(ζ ^ 2 / (2 * σ ^ 2)) * t ^ 2) := by
  rw [phiSigma_eq_setIntegral_Icc_half hσ ζ, MeasureTheory.integral_Icc_eq_integral_Ioc]

/-- Under `N(0, \sigma^2)` with `0 < σ`, the mass of `(-\infty, r / 2]` is
`(1 + \phi_\sigma(r)) / 2`. -/
theorem gaussianReal_real_Iic_half {σ : ℝ} (hσ : 0 < σ) (r : ℝ) :
    (gaussianReal 0 ⟨σ ^ 2, sq_nonneg σ⟩).real (Set.Iic (r / 2)) =
      (1 + phiSigma σ r) / 2 := by
  change (gaussianReal 0 (gaussVar σ)).real (Set.Iic (r / 2)) = _
  rw [← cdf_eq_real, TauCeti.Probability.cdf_gaussianReal_eq 0 (gaussVar_ne_zero hσ) (r / 2),
    sqrt_two_mul_gaussVar hσ, sub_zero,
    show r / 2 / (Real.sqrt 2 * σ) = r / (2 * Real.sqrt 2 * σ) by ring, ← phiSigma_def]

/-- Under `N(0, \sigma^2)` with `0 < σ`, the mass of `(-r / 2, \infty)` is
`(1 + \phi_\sigma(r)) / 2`. -/
theorem gaussianReal_real_Ioi_neg_half {σ : ℝ} (hσ : 0 < σ) (r : ℝ) :
    (gaussianReal 0 ⟨σ ^ 2, sq_nonneg σ⟩).real (Set.Ioi (-r / 2)) =
      (1 + phiSigma σ r) / 2 := by
  change (gaussianReal 0 (gaussVar σ)).real (Set.Ioi (-r / 2)) = _
  rw [TauCeti.Probability.measureReal_Ioi_gaussianReal 0 (gaussVar_ne_zero hσ) (-r / 2),
    sqrt_two_mul_gaussVar hσ, sub_zero, TauCeti.Real.erfc_def,
    show -r / 2 / (Real.sqrt 2 * σ) = -(r / (2 * Real.sqrt 2 * σ)) by ring,
    TauCeti.Real.erf_neg, ← phiSigma_def, sub_neg_eq_add]

/-- Under `N(0, \sigma^2)` with `0 < σ` and `0 ≤ r`, the mass of `(-r / 2, r / 2]` is
`\phi_\sigma(r)`. -/
theorem gaussianReal_real_Ioc_half {σ r : ℝ} (hσ : 0 < σ) (hr : 0 ≤ r) :
    (gaussianReal 0 ⟨σ ^ 2, sq_nonneg σ⟩).real (Set.Ioc (-r / 2) (r / 2)) =
      phiSigma σ r := by
  have hle : -r / 2 ≤ r / 2 := by linarith
  change (gaussianReal 0 (gaussVar σ)).real (Set.Ioc (-r / 2) (r / 2)) = _
  rw [← Iic_sdiff_Iic,
    measureReal_sdiff (Iic_subset_Iic.mpr hle) measurableSet_Iic (measure_ne_top _ _)]
  change (gaussianReal 0 ⟨σ ^ 2, sq_nonneg σ⟩).real (Set.Iic (r / 2)) -
      (gaussianReal 0 ⟨σ ^ 2, sq_nonneg σ⟩).real (Set.Iic (-r / 2)) = _
  rw [gaussianReal_real_Iic_half hσ r,
    show (-r / 2 : ℝ) = (-r) / 2 by ring,
    gaussianReal_real_Iic_half hσ (-r), phiSigma_neg]; ring

/-- Under `N(0, \sigma^2)` with `0 < σ` and `0 ≤ r`, the mass of `[-r / 2, r / 2]` is
`\phi_\sigma(r)`. -/
theorem gaussianReal_real_Icc_half {σ r : ℝ} (hσ : 0 < σ) (hr : 0 ≤ r) :
    (gaussianReal 0 ⟨σ ^ 2, sq_nonneg σ⟩).real (Set.Icc (-r / 2) (r / 2)) =
      phiSigma σ r := by
  have hv : gaussVar σ ≠ 0 := gaussVar_ne_zero hσ
  have hle : -r / 2 ≤ r / 2 := by linarith
  have hIcc := TauCeti.Probability.measureReal_gaussianReal_eq_cdf_zero_one 0 hv hle
    (s := Set.Icc (-r / 2) (r / 2)) Ioo_subset_Icc_self Subset.rfl
  have hIoc := TauCeti.Probability.measureReal_gaussianReal_eq_cdf_zero_one 0 hv hle
    (s := Set.Ioc (-r / 2) (r / 2)) Ioo_subset_Ioc_self Ioc_subset_Icc_self
  change (gaussianReal 0 (gaussVar σ)).real (Set.Icc (-r / 2) (r / 2)) = _
  rw [hIcc, ← hIoc]
  exact gaussianReal_real_Ioc_half hσ hr

end Papers.arxiv_2108_00492

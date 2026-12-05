module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Doheon Kim, Myeong-Su Lee, Seok-Bae Yun,
   "Entropy production estimate for the ES-BGK model with the correct Prandtl number",
   arXiv:2104.14328, https://arxiv.org/abs/2104.14328, DOI:
   https://doi.org/10.1016/j.jmaa.2022.126323. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.Entropy.GaussianBoltzmann
public import Papers.arxiv_2104_14328.ThreeVarReduction

import PaperLib.InformationTheory.KullbackLeibler.Gaussian
import Mathlib.Probability.Distributions.Gaussian.Fernique
import TauCeti.InformationTheory.KullbackLeibler.Convex

/-!
# Cercignani-Type Entropy Production Estimate for the ES-BGK Model

This module completes the formalization of the optimal entropy-entropy production estimate for the
ellipsoidal BGK (ES-BGK) model across the full Prandtl parameter range $-1/2 \le \nu < 1$,
connecting the variational constant $C_\nu$ (`optConst ν` from `OneDimOpt` and `ThreeVarReduction`)
with the kinetic Boltzmann entropy and multivariate Gaussian infrastructure from
`PaperLib.InformationTheory.Entropy.GaussianBoltzmann`:

1. **Physical functionals and Maxwellian bridges**: defines the kinetic temperature `temp`,
   temperature tensor `tempTensor`, collision frequency `collisionFreq` (for all real exponents
   `α, β : ℝ`, strictly generalizing `α, β ≥ 0`), ellipsoidal Gaussian `ellipsoidalGaussian`,
   Boltzmann H-functional `boltzmannEntropy`, relative entropy `relBoltzmannEntropy`, and ES-BGK
   entropy production `entropyProduction`, together with positivity, integrability, and explicit
   formulas for `ν = 0` and `ν = 1`.
2. **Moment conservation and Yun determinant-ratio identities**: establishes conservation of mass,
   momentum, and kinetic energy against `ellipsoidalGaussian ν f - f`, and expresses
   `H(M_0) - H(M_ν)` and `H(M_0) - H(M_1)` in terms of `threeVarNum` and `threeVarDen` at the
   eigenvalues of `densityCovMatrix f`.
3. **Comparison lemma, ALPP ordering, and relaxation dissipation**: proves the Maxwellian entropy
   comparison (`H(M_ν) - H(M_0) ≤ C_ν (H(M_1) - H(M_0))`, ``), the ALPP ordering
   `H(M_0) ≤ H(M_ν) ≤ H(M_1) ≤ H(f)`, and nonpositivity of the relaxation dissipation integral
   `∫ (M_ν - f) log f ≤ 0`.
4. **Main theorem and Gaussian lower-bound corollary**: proves the Cercignani-type entropy
   production estimate `D_ν(f) ≤ -(1 - C_ν) A_ν H(f | M_0)` and its explicit polynomial upper bound,
   as well as the velocity-slice integrability criterion and estimate under a Gaussian lower bound.
5. **Intended-domain non-vacuity and sharpness witnesses**: exhibits an explicit strictly positive
   anisotropic bimodal Gaussian mixture satisfying every hypothesis jointly with strict inequalities
   across all `-1/2 ≤ ν < 1` and `α, β : ℝ`, and a compactly supported uniform 3D cube density
   demonstrating sharpness of the a.e. strict positivity hypothesis `∀ᵐ v, 0 < f v`.

## Main declarations

- **Physical functionals and API**:
  `Papers.arxiv_2104_14328.temp`, `Papers.arxiv_2104_14328.tempTensor`,
  `Papers.arxiv_2104_14328.collisionFreq`, `Papers.arxiv_2104_14328.ellipsoidalGaussian`,
  `Papers.arxiv_2104_14328.boltzmannEntropy`, `Papers.arxiv_2104_14328.relBoltzmannEntropy`,
  `Papers.arxiv_2104_14328.entropyProduction`,
  `temp_def`, `tempTensor_def`, `collisionFreq_def`, `ellipsoidalGaussian_def`,
  `boltzmannEntropy_def`, `relBoltzmannEntropy_def`, `entropyProduction_def`,
  `temp_eq_trace_densityCovMatrix_div_three`, `tempTensor_eq_isotropicBlend`,
  `tempTensor_zero_eq`, `tempTensor_one`, `temp_pos`, `posDef_tempTensor`, `collisionFreq_pos`,
  `ellipsoidalGaussian_pos`, `ellipsoidalGaussian_eq_isotropicBlend`, `ellipsoidalGaussian_one`,
  `ellipsoidalGaussian_zero_eq`, `ellipsoidalGaussian_one_eq`, `integrable_ellipsoidalGaussian`,
  `integral_ellipsoidalGaussian`, `integrable_ellipsoidalGaussian_mul_log`,
  `relBoltzmannEntropy_ellipsoidalGaussian_zero_eq_sub`,
  `relBoltzmannEntropy_ellipsoidalGaussian_zero_nonneg`.
- **Moment conservation and Yun entropy formulas**:
  `moment_conservation_ellipsoidalGaussian`, `boltzmannEntropy_ellipsoidalGaussian_zero_sub`,
  `boltzmannEntropy_ellipsoidalGaussian_zero_sub_one`.
- **Comparison lemma, ALPP ordering, and dissipation**:
  `boltzmannEntropy_ellipsoidalGaussian_sub_le`, `boltzmannEntropy_ellipsoidalGaussian_zero_le_one`,
  `boltzmannEntropy_ellipsoidalGaussian_one_le`, `boltzmannEntropy_ellipsoidalGaussian_le_one`,
  `boltzmannEntropy_ellipsoidalGaussian_zero_le`, `integral_ellipsoidalGaussian_sub_mul_log_nonpos`.
- **Main theorem and Gaussian lower-bound corollary**:
  `entropyProduction_le`, `entropyProduction_le_upperBound`,
  `integrable_esbgk_of_gaussian_lower_bound`, `entropyProduction_le_of_gaussian_lower_bound`.
- **Non-vacuity and sharpness witnesses**:
  `exists_anisotropic_bimodal_entropyProduction_witness`,
  `exists_compact_support_entropyProduction_gt`.

## Source correspondence

Formalization of `Entropy_production_optimal.tex`:
- Kinetic functionals and Maxwellians (lines 69–93, `` lines 116–122):
  `temp`, `tempTensor`, `collisionFreq`, `ellipsoidalGaussian`, `boltzmannEntropy`,
  `relBoltzmannEntropy`, `entropyProduction`, `ellipsoidalGaussian_zero_eq`,
  `ellipsoidalGaussian_one_eq`.
- Moment conservation (lines 94–98): `moment_conservation_ellipsoidalGaussian`.
- Relaxation dissipation (lines 99–103):
  `integral_ellipsoidalGaussian_sub_mul_log_nonpos`.
- Yun determinant-ratio identities (lines 330–333):
  `boltzmannEntropy_ellipsoidalGaussian_zero_sub`,
  `boltzmannEntropy_ellipsoidalGaussian_zero_sub_one`.
- Maxwellian entropy comparison (``, lines 270–276):
  `boltzmannEntropy_ellipsoidalGaussian_sub_le`.
- ALPP ordering (line 301):
  `boltzmannEntropy_ellipsoidalGaussian_zero_le_one`,
  `boltzmannEntropy_ellipsoidalGaussian_one_le`,
  `boltzmannEntropy_ellipsoidalGaussian_le_one`,
  `boltzmannEntropy_ellipsoidalGaussian_zero_le`.
- Main Cercignani-type entropy production estimate (``(2), lines 130–144,
  281–307): `entropyProduction_le`, `entropyProduction_le_upperBound`.
- Gaussian lower-bound integrability remark (lines 145–148):
  `integrable_esbgk_of_gaussian_lower_bound`, `entropyProduction_le_of_gaussian_lower_bound`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2104_14328

open InformationTheory MeasureTheory ProbabilityTheory Real Set TauCeti.Probability
open scoped ENNReal NNReal RealInnerProductSpace

/-! ### Physical definitions and basic API -/

section PhysicalDefinitions

/-- Local kinetic temperature `T = (3 ρ)⁻¹ ∫ ‖v - U‖² f(v) dv` of a velocity distribution `f` on
`EuclideanSpace ℝ (Fin 3)`. -/
noncomputable def temp (f : EuclideanSpace ℝ (Fin 3) → ℝ) : ℝ :=
  (3 * ∫ v, f v)⁻¹ * ∫ v, ‖v - TauCeti.Probability.densityMean f‖ ^ 2 * f v

/-- ES-BGK temperature tensor `T_ν = (1 - ν) T I + ν Θ`, blending the isotropic temperature
matrix `T I` with the stress tensor `Θ = densityCovMatrix f`. -/
noncomputable def tempTensor (ν : ℝ) (f : EuclideanSpace ℝ (Fin 3) → ℝ) :
    Matrix (Fin 3) (Fin 3) ℝ :=
  ((1 - ν) * temp f) • (1 : Matrix (Fin 3) (Fin 3) ℝ) +
    ν • TauCeti.Probability.densityCovMatrix f

/-- ES-BGK collision frequency `A_ν = ρ^α T^β / (1 - ν)` for real exponents `α, β : ℝ` and
Prandtl parameter `ν`. -/
noncomputable def collisionFreq (ν α β : ℝ) (f : EuclideanSpace ℝ (Fin 3) → ℝ) : ℝ :=
  (∫ v, f v) ^ α * temp f ^ β / (1 - ν)

/-- Ellipsoidal Gaussian `M_ν(f)` with total mass `∫ w, f w`, mean `densityMean f`, and
temperature tensor `tempTensor ν f`. -/
noncomputable def ellipsoidalGaussian (ν : ℝ) (f : EuclideanSpace ℝ (Fin 3) → ℝ)
    (v : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  (∫ w, f w) *
    multivariateGaussianPDFReal (TauCeti.Probability.densityMean f) (tempTensor ν f) v

/-- Kinetic Boltzmann H-functional `H(f) = ∫ f(v) log f(v) dv`. -/
noncomputable def boltzmannEntropy (f : EuclideanSpace ℝ (Fin 3) → ℝ) : ℝ :=
  ∫ v, f v * Real.log (f v)

/-- Relative Boltzmann entropy `H(f | g) = ∫ f(v) log (f(v) / g(v)) dv`. -/
noncomputable def relBoltzmannEntropy (f g : EuclideanSpace ℝ (Fin 3) → ℝ) : ℝ :=
  ∫ v, f v * Real.log (f v / g v)

/-- ES-BGK entropy production functional `D_ν(f) = ∫ A_ν (M_ν(f)(v) - f(v)) log f(v) dv`. -/
noncomputable def entropyProduction (ν α β : ℝ) (f : EuclideanSpace ℝ (Fin 3) → ℝ) : ℝ :=
  ∫ v, collisionFreq ν α β f * (ellipsoidalGaussian ν f v - f v) * Real.log (f v)

/-- Definitional unfolding of `temp`. -/
theorem temp_def (f : EuclideanSpace ℝ (Fin 3) → ℝ) :
    temp f = (3 * ∫ v, f v)⁻¹ * ∫ v, ‖v - TauCeti.Probability.densityMean f‖ ^ 2 * f v := rfl

/-- Definitional unfolding of `tempTensor`. -/
theorem tempTensor_def (ν : ℝ) (f : EuclideanSpace ℝ (Fin 3) → ℝ) :
    tempTensor ν f =
      ((1 - ν) * temp f) • (1 : Matrix (Fin 3) (Fin 3) ℝ) +
        ν • TauCeti.Probability.densityCovMatrix f := rfl

/-- Definitional unfolding of `collisionFreq`. -/
theorem collisionFreq_def (ν α β : ℝ) (f : EuclideanSpace ℝ (Fin 3) → ℝ) :
    collisionFreq ν α β f = (∫ v, f v) ^ α * temp f ^ β / (1 - ν) := rfl

/-- Definitional unfolding of `ellipsoidalGaussian`. -/
theorem ellipsoidalGaussian_def (ν : ℝ) (f : EuclideanSpace ℝ (Fin 3) → ℝ)
    (v : EuclideanSpace ℝ (Fin 3)) :
    ellipsoidalGaussian ν f v =
      (∫ w, f w) *
        multivariateGaussianPDFReal (TauCeti.Probability.densityMean f) (tempTensor ν f) v := rfl

/-- Definitional unfolding of `boltzmannEntropy`. -/
theorem boltzmannEntropy_def (f : EuclideanSpace ℝ (Fin 3) → ℝ) :
    boltzmannEntropy f = ∫ v, f v * Real.log (f v) := rfl

/-- Definitional unfolding of `relBoltzmannEntropy`. -/
theorem relBoltzmannEntropy_def (f g : EuclideanSpace ℝ (Fin 3) → ℝ) :
    relBoltzmannEntropy f g = ∫ v, f v * Real.log (f v / g v) := rfl

/-- Definitional unfolding of `entropyProduction`. -/
theorem entropyProduction_def (ν α β : ℝ) (f : EuclideanSpace ℝ (Fin 3) → ℝ) :
    entropyProduction ν α β f =
      ∫ v, collisionFreq ν α β f * (ellipsoidalGaussian ν f v - f v) * Real.log (f v) := rfl

/-- Under finite kinetic moments and positive mass, `temp f` equals
`(densityCovMatrix f).trace / 3`. -/
theorem temp_eq_trace_densityCovMatrix_div_three {f : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hnn : ∀ᵐ v, 0 ≤ f v) (hf : Integrable f) (h2 : Integrable (fun v ↦ ‖v‖ ^ 2 * f v))
    (hpos : 0 < ∫ v, f v) :
    temp f = (TauCeti.Probability.densityCovMatrix f).trace / 3 := by
  rw [temp_def, TauCeti.Probability.trace_densityCovMatrix_eq_integral_norm_sub_sq hnn hf h2 hpos,
    mul_inv]
  ring

/-- Under finite kinetic moments and positive mass, `tempTensor ν f` coincides with
`Matrix.isotropicBlend ν (densityCovMatrix f)`. -/
theorem tempTensor_eq_isotropicBlend (ν : ℝ) {f : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hnn : ∀ᵐ v, 0 ≤ f v) (hf : Integrable f) (h2 : Integrable (fun v ↦ ‖v‖ ^ 2 * f v))
    (hpos : 0 < ∫ v, f v) :
    tempTensor ν f = Matrix.isotropicBlend ν (TauCeti.Probability.densityCovMatrix f) := by
  rw [tempTensor_def, Matrix.isotropicBlend_def, Fintype.card_fin, Nat.cast_ofNat,
    temp_eq_trace_densityCovMatrix_div_three hnn hf h2 hpos]

/-- At `ν = 0`, `tempTensor 0 f` reduces unconditionally to the scalar matrix `temp f • 1`. -/
@[simp, grind =]
theorem tempTensor_zero_eq (f : EuclideanSpace ℝ (Fin 3) → ℝ) :
    tempTensor 0 f = temp f • (1 : Matrix (Fin 3) (Fin 3) ℝ) := by
  simp [tempTensor_def]

/-- At `ν = 1`, `tempTensor 1 f` recovers the stress tensor `densityCovMatrix f`. -/
@[simp, grind =]
theorem tempTensor_one (f : EuclideanSpace ℝ (Fin 3) → ℝ) :
    tempTensor 1 f = TauCeti.Probability.densityCovMatrix f := by
  simp [tempTensor_def]

/-- For a nonnegative density with finite second moment and positive mass, `temp f` is strictly
positive. -/
theorem temp_pos {f : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hnn : ∀ᵐ v, 0 ≤ f v) (hf : Integrable f) (h2 : Integrable (fun v ↦ ‖v‖ ^ 2 * f v))
    (hpos : 0 < ∫ v, f v) :
    0 < temp f := by
  rw [temp_eq_trace_densityCovMatrix_div_three hnn hf h2 hpos]
  exact div_pos (TauCeti.Probability.posDef_densityCovMatrix hnn hf h2 hpos).trace_pos
    (by norm_num)

/-- Across `-1 / 2 ≤ ν ≤ 1`, the temperature tensor `tempTensor ν f` is positive definite for any
nonnegative density with finite second moment and positive mass. -/
theorem posDef_tempTensor {ν : ℝ} (hν0 : -1 / 2 ≤ ν) (hν1 : ν ≤ 1)
    {f : EuclideanSpace ℝ (Fin 3) → ℝ} (hnn : ∀ᵐ v, 0 ≤ f v) (hf : Integrable f)
    (h2 : Integrable (fun v ↦ ‖v‖ ^ 2 * f v)) (hpos : 0 < ∫ v, f v) :
    (tempTensor ν f).PosDef := by
  rw [tempTensor_eq_isotropicBlend ν hnn hf h2 hpos]
  refine (TauCeti.Probability.posDef_densityCovMatrix hnn hf h2 hpos).isotropicBlend ?_ hν1
  right
  rw [Fintype.card_fin]
  norm_num
  linarith

/-- For `ν < 1` and arbitrary real exponents `α, β : ℝ` (strictly generalizing `α, β ≥ 0`), the
collision frequency `collisionFreq ν α β f` is strictly positive whenever `f` has positive mass,
nonnegativity a.e., and finite second moment. -/
theorem collisionFreq_pos {ν : ℝ} (α β : ℝ) (hν1 : ν < 1) {f : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hnn : ∀ᵐ v, 0 ≤ f v) (hf : Integrable f) (h2 : Integrable (fun v ↦ ‖v‖ ^ 2 * f v))
    (hpos : 0 < ∫ v, f v) :
    0 < collisionFreq ν α β f := by
  rw [collisionFreq_def]
  exact div_pos
    (mul_pos (Real.rpow_pos_of_pos hpos α) (Real.rpow_pos_of_pos (temp_pos hnn hf h2 hpos) β))
    (sub_pos.mpr hν1)

/-- For `-1 / 2 ≤ ν ≤ 1`, the ellipsoidal Gaussian `ellipsoidalGaussian ν f` is strictly positive
everywhere on `EuclideanSpace ℝ (Fin 3)`. -/
theorem ellipsoidalGaussian_pos {ν : ℝ} (hν0 : -1 / 2 ≤ ν) (hν1 : ν ≤ 1)
    {f : EuclideanSpace ℝ (Fin 3) → ℝ} (hnn : ∀ᵐ v, 0 ≤ f v) (hf : Integrable f)
    (h2 : Integrable (fun v ↦ ‖v‖ ^ 2 * f v)) (hpos : 0 < ∫ v, f v)
    (v : EuclideanSpace ℝ (Fin 3)) :
    0 < ellipsoidalGaussian ν f v := by
  rw [ellipsoidalGaussian_def]
  exact mul_pos hpos
    (TauCeti.Probability.multivariateGaussianPDFReal_pos
      (posDef_tempTensor hν0 hν1 hnn hf h2 hpos).det_pos _ v)

/-- Under finite kinetic moments and positive mass, `ellipsoidalGaussian ν f` equals the scaled
Gaussian density with covariance `Matrix.isotropicBlend ν (densityCovMatrix f)`. -/
theorem ellipsoidalGaussian_eq_isotropicBlend (ν : ℝ) {f : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hnn : ∀ᵐ v, 0 ≤ f v) (hf : Integrable f) (h2 : Integrable (fun v ↦ ‖v‖ ^ 2 * f v))
    (hpos : 0 < ∫ v, f v) (v : EuclideanSpace ℝ (Fin 3)) :
    ellipsoidalGaussian ν f v =
      (∫ w, f w) *
        multivariateGaussianPDFReal (TauCeti.Probability.densityMean f)
          (Matrix.isotropicBlend ν (TauCeti.Probability.densityCovMatrix f)) v := by
  rw [ellipsoidalGaussian_def, tempTensor_eq_isotropicBlend ν hnn hf h2 hpos]

/-- At `ν = 1`, `ellipsoidalGaussian 1 f` is the scaled Gaussian with covariance
`densityCovMatrix f`. -/
@[simp, grind =]
theorem ellipsoidalGaussian_one (f : EuclideanSpace ℝ (Fin 3) → ℝ)
    (v : EuclideanSpace ℝ (Fin 3)) :
    ellipsoidalGaussian 1 f v =
      (∫ w, f w) *
        multivariateGaussianPDFReal (TauCeti.Probability.densityMean f)
          (TauCeti.Probability.densityCovMatrix f) v := by
  rw [ellipsoidalGaussian_def, tempTensor_one]

/-- Explicit Maxwellian formula for `ellipsoidalGaussian 0 f`:
`ρ / √((2 π T)^3) * exp (-‖v - U‖² / (2 T))`, assuming nonnegative `f` with finite second moment
and positive mass. -/
theorem ellipsoidalGaussian_zero_eq {f : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hnn : ∀ᵐ v, 0 ≤ f v) (hf : Integrable f) (h2 : Integrable (fun v ↦ ‖v‖ ^ 2 * f v))
    (hpos : 0 < ∫ v, f v) (v : EuclideanSpace ℝ (Fin 3)) :
    ellipsoidalGaussian 0 f v =
      (∫ w, f w) / Real.sqrt ((2 * Real.pi * temp f) ^ 3) *
        Real.exp (-‖v - TauCeti.Probability.densityMean f‖ ^ 2 / (2 * temp f)) := by
  have hT : 0 < temp f := temp_pos hnn hf h2 hpos
  have h2πT : 0 < 2 * Real.pi * temp f := by positivity
  have hinv : (temp f • (1 : Matrix (Fin 3) (Fin 3) ℝ))⁻¹ =
      (temp f)⁻¹ • (1 : Matrix (Fin 3) (Fin 3) ℝ) :=
    Matrix.inv_eq_right_inv (by
      rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul,
        mul_inv_cancel₀ hT.ne', one_smul])
  have hlin : ((temp f)⁻¹ • (1 : Matrix (Fin 3) (Fin 3) ℝ)).toEuclideanLin
      (v - TauCeti.Probability.densityMean f) =
      (temp f)⁻¹ • (v - TauCeti.Probability.densityMean f) := by
    ext i
    simp [Matrix.toEuclideanLin]
  have hnorm : -⟪v - TauCeti.Probability.densityMean f,
      (temp f • (1 : Matrix (Fin 3) (Fin 3) ℝ))⁻¹.toEuclideanLin
        (v - TauCeti.Probability.densityMean f)⟫ / 2 =
      -‖v - TauCeti.Probability.densityMean f‖ ^ 2 / (2 * temp f) := by
    rw [hinv, hlin, real_inner_smul_right, real_inner_self_eq_norm_sq]
    field_simp [hT.ne']
  have hdet : (temp f • (1 : Matrix (Fin 3) (Fin 3) ℝ)).det = temp f ^ 3 := by
    rw [Matrix.det_smul, Fintype.card_fin, Matrix.det_one, mul_one]
  have hsqrt : (Real.sqrt ((2 * Real.pi * temp f) ^ 3))⁻¹ =
      (2 * Real.pi) ^ (-(3 : ℝ) / 2) * (temp f ^ 3) ^ (-(1 : ℝ) / 2) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast (2 * Real.pi * temp f) 3,
      ← Real.rpow_mul h2πT.le, ← Real.rpow_neg h2πT.le,
      Real.mul_rpow (by positivity) hT.le,
      ← Real.rpow_natCast (temp f) 3, ← Real.rpow_mul hT.le]
    congr 2 <;> ring
  rw [ellipsoidalGaussian_def, tempTensor_zero_eq,
    TauCeti.Probability.multivariateGaussianPDFReal_def]
  dsimp only
  rw [Fintype.card_fin, Nat.cast_ofNat, hdet, hnorm, ← hsqrt, div_eq_mul_inv]
  ring

/-- Explicit anisotropic Gaussian formula for `ellipsoidalGaussian 1 f`:
`ρ / √(det(2 π Θ)) * exp (-⟪v - U, Θ⁻¹ (v - U)⟫ / 2)`, assuming nonnegative `f` with finite
second moment and positive mass. -/
theorem ellipsoidalGaussian_one_eq {f : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hnn : ∀ᵐ v, 0 ≤ f v) (hf : Integrable f) (h2 : Integrable (fun v ↦ ‖v‖ ^ 2 * f v))
    (hpos : 0 < ∫ v, f v) (v : EuclideanSpace ℝ (Fin 3)) :
    ellipsoidalGaussian 1 f v =
      (∫ w, f w) / Real.sqrt (((2 * Real.pi) • TauCeti.Probability.densityCovMatrix f).det) *
        Real.exp (-⟪v - TauCeti.Probability.densityMean f,
          (TauCeti.Probability.densityCovMatrix f)⁻¹.toEuclideanLin
            (v - TauCeti.Probability.densityMean f)⟫ / 2) := by
  have hΘ := TauCeti.Probability.posDef_densityCovMatrix hnn hf h2 hpos
  have hdet_pos : 0 < (TauCeti.Probability.densityCovMatrix f).det := hΘ.det_pos
  have hdet_smul : ((2 * Real.pi) • TauCeti.Probability.densityCovMatrix f).det =
      (2 * Real.pi) ^ 3 * (TauCeti.Probability.densityCovMatrix f).det := by
    rw [Matrix.det_smul, Fintype.card_fin]
  have hsqrt : (Real.sqrt (((2 * Real.pi) • TauCeti.Probability.densityCovMatrix f).det))⁻¹ =
      (2 * Real.pi) ^ (-(3 : ℝ) / 2) *
        (TauCeti.Probability.densityCovMatrix f).det ^ (-(1 : ℝ) / 2) := by
    rw [hdet_smul, Real.sqrt_eq_rpow,
      Real.mul_rpow (by positivity) hdet_pos.le,
      ← Real.rpow_natCast (2 * Real.pi) 3, ← Real.rpow_mul (by positivity),
      mul_inv, ← Real.rpow_neg (by positivity), ← Real.rpow_neg hdet_pos.le]
    norm_num
  rw [ellipsoidalGaussian_one, TauCeti.Probability.multivariateGaussianPDFReal_def]
  dsimp only
  rw [Fintype.card_fin, Nat.cast_ofNat, ← hsqrt, div_eq_mul_inv]
  ring

/-- For `-1 / 2 ≤ ν ≤ 1`, `ellipsoidalGaussian ν f` is Lebesgue integrable. -/
theorem integrable_ellipsoidalGaussian {ν : ℝ} (hν0 : -1 / 2 ≤ ν) (hν1 : ν ≤ 1)
    {f : EuclideanSpace ℝ (Fin 3) → ℝ} (hnn : ∀ᵐ v, 0 ≤ f v) (hf : Integrable f)
    (h2 : Integrable (fun v ↦ ‖v‖ ^ 2 * f v)) (hpos : 0 < ∫ v, f v) :
    Integrable (ellipsoidalGaussian ν f) := by
  rw [show ellipsoidalGaussian ν f = fun v ↦ (∫ w, f w) *
      multivariateGaussianPDFReal (TauCeti.Probability.densityMean f) (tempTensor ν f) v from
    funext (ellipsoidalGaussian_def ν f)]
  exact InformationTheory.integrable_mul_multivariateGaussianPDFReal
    (TauCeti.Probability.densityMean f) (posDef_tempTensor hν0 hν1 hnn hf h2 hpos) (∫ w, f w)

/-- For `-1 / 2 ≤ ν ≤ 1`, `ellipsoidalGaussian ν f` has the same total mass as `f`. -/
theorem integral_ellipsoidalGaussian {ν : ℝ} (hν0 : -1 / 2 ≤ ν) (hν1 : ν ≤ 1)
    {f : EuclideanSpace ℝ (Fin 3) → ℝ} (hnn : ∀ᵐ v, 0 ≤ f v) (hf : Integrable f)
    (h2 : Integrable (fun v ↦ ‖v‖ ^ 2 * f v)) (hpos : 0 < ∫ v, f v) :
    ∫ v, ellipsoidalGaussian ν f v = ∫ v, f v := by
  simpa only [ellipsoidalGaussian_def] using
    InformationTheory.integral_mul_multivariateGaussianPDFReal
      (TauCeti.Probability.densityMean f) (posDef_tempTensor hν0 hν1 hnn hf h2 hpos) (∫ w, f w)

/-- For `-1 / 2 ≤ ν ≤ 1`, `v ↦ M_ν(f)(v) * log (M_ν(f)(v))` is Lebesgue integrable. -/
theorem integrable_ellipsoidalGaussian_mul_log {ν : ℝ} (hν0 : -1 / 2 ≤ ν) (hν1 : ν ≤ 1)
    {f : EuclideanSpace ℝ (Fin 3) → ℝ} (hnn : ∀ᵐ v, 0 ≤ f v) (hf : Integrable f)
    (h2 : Integrable (fun v ↦ ‖v‖ ^ 2 * f v)) (hpos : 0 < ∫ v, f v) :
    Integrable (fun v ↦ ellipsoidalGaussian ν f v * Real.log (ellipsoidalGaussian ν f v)) := by
  simpa only [ellipsoidalGaussian_def] using
    InformationTheory.integrable_smul_multivariateGaussianPDFReal_mul_log
      (∫ w, f w) (TauCeti.Probability.densityMean f) (posDef_tempTensor hν0 hν1 hnn hf h2 hpos)

/-- Relative Boltzmann entropy against the isotropic Maxwellian `ellipsoidalGaussian 0 f`
equals `boltzmannEntropy f - boltzmannEntropy (ellipsoidalGaussian 0 f)`. -/
theorem relBoltzmannEntropy_ellipsoidalGaussian_zero_eq_sub {f : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hnn : ∀ᵐ v, 0 ≤ f v) (hf : Integrable f) (h2 : Integrable (fun v ↦ ‖v‖ ^ 2 * f v))
    (hflog : Integrable (fun v ↦ f v * Real.log (f v))) (hpos : 0 < ∫ v, f v) :
    relBoltzmannEntropy f (ellipsoidalGaussian 0 f) =
      boltzmannEntropy f - boltzmannEntropy (ellipsoidalGaussian 0 f) := by
  simp_rw [relBoltzmannEntropy_def, boltzmannEntropy_def,
    ellipsoidalGaussian_eq_isotropicBlend 0 hnn hf h2 hpos]
  exact InformationTheory.integral_mul_log_div_multivariateGaussianPDFReal_eq_sub_iso
    hnn hf h2 hflog hpos

/-- Nonnegativity of the relative Boltzmann entropy
`relBoltzmannEntropy f (ellipsoidalGaussian 0 f)`. -/
theorem relBoltzmannEntropy_ellipsoidalGaussian_zero_nonneg {f : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hnn : ∀ᵐ v, 0 ≤ f v) (hf : Integrable f) (h2 : Integrable (fun v ↦ ‖v‖ ^ 2 * f v))
    (hflog : Integrable (fun v ↦ f v * Real.log (f v))) (hpos : 0 < ∫ v, f v) :
    0 ≤ relBoltzmannEntropy f (ellipsoidalGaussian 0 f) := by
  rw [relBoltzmannEntropy_def]
  simp_rw [ellipsoidalGaussian_eq_isotropicBlend 0 hnn hf h2 hpos]
  exact InformationTheory.integral_mul_log_div_multivariateGaussianPDFReal_nonneg
    hnn hf h2 hflog hpos (TauCeti.Probability.densityMean f)
    ((TauCeti.Probability.posDef_densityCovMatrix hnn hf h2 hpos).isotropicBlend
      (Or.inr (by norm_num)) (by norm_num))

end PhysicalDefinitions

/-! ### Moment conservation and Yun determinant-ratio formulas -/

section MomentConservationAndYun

/-- Moment conservation: for `-1 / 2 ≤ ν ≤ 1` and nonnegative `f` with finite second moment and
positive total mass, `ellipsoidalGaussian ν f - f` has vanishing mass, momentum, and kinetic
energy moments. -/
theorem moment_conservation_ellipsoidalGaussian {ν : ℝ} (hν0 : -1 / 2 ≤ ν) (hν1 : ν ≤ 1)
    {f : EuclideanSpace ℝ (Fin 3) → ℝ} (hnn : ∀ᵐ v, 0 ≤ f v) (hf : Integrable f)
    (h2 : Integrable (fun v ↦ ‖v‖ ^ 2 * f v)) (hpos : 0 < ∫ v, f v) :
    (∫ v, (ellipsoidalGaussian ν f v - f v) = 0) ∧
    (∫ v, (ellipsoidalGaussian ν f v - f v) • v = 0) ∧
    (∫ v, ‖v‖ ^ 2 * (ellipsoidalGaussian ν f v - f v) = 0) := by
  have htr : (tempTensor ν f).trace = (TauCeti.Probability.densityCovMatrix f).trace := by
    rw [tempTensor_eq_isotropicBlend ν hnn hf h2 hpos, Matrix.trace_isotropicBlend]
  obtain ⟨hm1, hm2, hm3⟩ :=
    InformationTheory.integral_sub_multivariateGaussianPDFReal_eq_zero
      hnn hf h2 rfl hpos rfl (posDef_tempTensor hν0 hν1 hnn hf h2 hpos) htr
  simp_rw [← ellipsoidalGaussian_def] at hm1 hm2 hm3
  refine ⟨?_, ?_, ?_⟩
  · have heq : (fun v ↦ ellipsoidalGaussian ν f v - f v) =
        fun v ↦ -(f v - ellipsoidalGaussian ν f v) := funext fun v ↦ by ring
    rw [heq, integral_neg, hm1, neg_zero]
  · have heq : (fun v ↦ (ellipsoidalGaussian ν f v - f v) • v) =
        fun v ↦ -((f v - ellipsoidalGaussian ν f v) • v) := funext fun v ↦ by
      rw [← neg_smul, neg_sub]
    rw [heq, integral_neg, hm2, neg_zero]
  · have heq : (fun v ↦ ‖v‖ ^ 2 * (ellipsoidalGaussian ν f v - f v)) =
        fun v ↦ -(‖v‖ ^ 2 * (f v - ellipsoidalGaussian ν f v)) := funext fun v ↦ by ring
    rw [heq, integral_neg, hm3, neg_zero]

/-- Determinant-ratio Boltzmann entropy identity: for `-1 / 2 ≤ ν ≤ 1`,
`boltzmannEntropy (ellipsoidalGaussian 0 f) - boltzmannEntropy (ellipsoidalGaussian ν f) =`
`-((∫ v, f v) / 2 * threeVarNum ν (θ 0) (θ 1) (θ 2))`, where `θ` are the eigenvalues of
`densityCovMatrix f`. -/
theorem boltzmannEntropy_ellipsoidalGaussian_zero_sub {ν : ℝ} (hν0 : -1 / 2 ≤ ν) (hν1 : ν ≤ 1)
    {f : EuclideanSpace ℝ (Fin 3) → ℝ} (hnn : ∀ᵐ v, 0 ≤ f v) (hf : Integrable f)
    (h2 : Integrable (fun v ↦ ‖v‖ ^ 2 * f v)) (hpos : 0 < ∫ v, f v) :
    let θ := (TauCeti.Probability.posDef_densityCovMatrix hnn hf h2 hpos).1.eigenvalues
    boltzmannEntropy (ellipsoidalGaussian 0 f) - boltzmannEntropy (ellipsoidalGaussian ν f) =
      -((∫ v, f v) / 2 * threeVarNum ν (θ 0) (θ 1) (θ 2)) := by
  intro θ
  have hΘ := TauCeti.Probability.posDef_densityCovMatrix hnn hf h2 hpos
  have hS₀ : (tempTensor 0 f).PosDef := posDef_tempTensor (by norm_num) (by norm_num) hnn hf h2 hpos
  have hSν : (tempTensor ν f).PosDef := posDef_tempTensor hν0 hν1 hnn hf h2 hpos
  have hsub := InformationTheory.integral_smul_mul_log_multivariateGaussian_sub hpos.le
    (TauCeti.Probability.densityMean f) (TauCeti.Probability.densityMean f) hS₀ hSν
  have htr : (TauCeti.Probability.densityCovMatrix f).trace = θ 0 + θ 1 + θ 2 := by
    simp only [hΘ.1.trace_eq_sum_eigenvalues, Fin.sum_univ_three]
    rfl
  have hdet0 : (tempTensor 0 f).det = ((θ 0 + θ 1 + θ 2) / 3) ^ 3 := by
    rw [tempTensor_eq_isotropicBlend 0 hnn hf h2 hpos, Matrix.isotropicBlend_zero,
      Matrix.det_smul, Fintype.card_fin, Nat.cast_ofNat, Matrix.det_one, mul_one, htr]
  have hdetν : (tempTensor ν f).det =
      ((1 - ν) * ((θ 0 + θ 1 + θ 2) / 3) + ν * θ 0) *
        ((1 - ν) * ((θ 0 + θ 1 + θ 2) / 3) + ν * θ 1) *
        ((1 - ν) * ((θ 0 + θ 1 + θ 2) / 3) + ν * θ 2) := by
    rw [tempTensor_eq_isotropicBlend ν hnn hf h2 hpos, Matrix.det_isotropicBlend hΘ.1 ν,
      Fin.prod_univ_three, Fintype.card_fin, Nat.cast_ofNat, htr]
  have hlog : Real.log ((tempTensor ν f).det / (tempTensor 0 f).det) =
      -threeVarNum ν (θ 0) (θ 1) (θ 2) := by
    rw [Real.log_div hSν.det_pos.ne' hS₀.det_pos.ne', hdet0, hdetν,
      Real.log_pow, Nat.cast_ofNat, threeVarNum_def]
    ring
  rw [boltzmannEntropy_def, boltzmannEntropy_def]
  simp_rw [ellipsoidalGaussian_def]
  rw [hsub, hlog]
  ring

/-- Determinant-ratio Boltzmann entropy identity at `ν = 1`:
`boltzmannEntropy (ellipsoidalGaussian 0 f) - boltzmannEntropy (ellipsoidalGaussian 1 f) =`
`-((∫ v, f v) / 2 * threeVarDen (θ 0) (θ 1) (θ 2))`, where `θ` are the eigenvalues of
`densityCovMatrix f`. -/
theorem boltzmannEntropy_ellipsoidalGaussian_zero_sub_one {f : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hnn : ∀ᵐ v, 0 ≤ f v) (hf : Integrable f) (h2 : Integrable (fun v ↦ ‖v‖ ^ 2 * f v))
    (hpos : 0 < ∫ v, f v) :
    let θ := (TauCeti.Probability.posDef_densityCovMatrix hnn hf h2 hpos).1.eigenvalues
    boltzmannEntropy (ellipsoidalGaussian 0 f) - boltzmannEntropy (ellipsoidalGaussian 1 f) =
      -((∫ v, f v) / 2 * threeVarDen (θ 0) (θ 1) (θ 2)) := by
  intro θ
  have h := boltzmannEntropy_ellipsoidalGaussian_zero_sub (ν := 1) (by norm_num) le_rfl
    hnn hf h2 hpos
  dsimp only at h
  rwa [threeVarNum_one] at h

end MomentConservationAndYun

/-! ### Comparison lemma, ALPP ordering, and relaxation dissipation -/

section LemmaAndALPP

/-- Variational comparison between Maxwellian entropies: for `-1 / 2 ≤ ν < 1` and nonnegative `f`
with finite second moment and positive total mass,
`H(M_ν) - H(M_0) ≤ optConst ν * (H(M_1) - H(M_0))`. -/
theorem boltzmannEntropy_ellipsoidalGaussian_sub_le {ν : ℝ} (hν0 : -1 / 2 ≤ ν) (hν1 : ν < 1)
    {f : EuclideanSpace ℝ (Fin 3) → ℝ} (hnn : ∀ᵐ v, 0 ≤ f v) (hf : Integrable f)
    (h2 : Integrable (fun v ↦ ‖v‖ ^ 2 * f v)) (hpos : 0 < ∫ v, f v) :
    boltzmannEntropy (ellipsoidalGaussian ν f) - boltzmannEntropy (ellipsoidalGaussian 0 f) ≤
      optConst ν *
        (boltzmannEntropy (ellipsoidalGaussian 1 f) -
          boltzmannEntropy (ellipsoidalGaussian 0 f)) := by
  have hΘ := TauCeti.Probability.posDef_densityCovMatrix hnn hf h2 hpos
  let θ := hΘ.1.eigenvalues
  have hsubν := boltzmannEntropy_ellipsoidalGaussian_zero_sub hν0 hν1.le hnn hf h2 hpos
  have hsub1 := boltzmannEntropy_ellipsoidalGaussian_zero_sub_one hnn hf h2 hpos
  dsimp only at hsubν hsub1
  have hnum := threeVarNum_le_optConst_mul_threeVarDen hν0 hν1
    (hΘ.eigenvalues_pos 0) (hΘ.eigenvalues_pos 1) (hΘ.eigenvalues_pos 2)
  have hmul := mul_le_mul_of_nonneg_left hnum (by positivity : 0 ≤ (∫ v, f v) / 2)
  have h1 :
      boltzmannEntropy (ellipsoidalGaussian ν f) - boltzmannEntropy (ellipsoidalGaussian 0 f) =
        (∫ v, f v) / 2 * threeVarNum ν (θ 0) (θ 1) (θ 2) := by linarith
  have h2' :
      boltzmannEntropy (ellipsoidalGaussian 1 f) - boltzmannEntropy (ellipsoidalGaussian 0 f) =
        (∫ v, f v) / 2 * threeVarDen (θ 0) (θ 1) (θ 2) := by linarith
  rw [h1, h2']
  linarith

/-- Boltzmann entropy ordering `H(M_0) ≤ H(M_1)` between the isotropic Maxwellian
`ellipsoidalGaussian 0 f` and the anisotropic ellipsoidal Maxwellian `ellipsoidalGaussian 1 f`. -/
theorem boltzmannEntropy_ellipsoidalGaussian_zero_le_one {f : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hnn : ∀ᵐ v, 0 ≤ f v) (hf : Integrable f) (h2 : Integrable (fun v ↦ ‖v‖ ^ 2 * f v))
    (hpos : 0 < ∫ v, f v) :
    boltzmannEntropy (ellipsoidalGaussian 0 f) ≤ boltzmannEntropy (ellipsoidalGaussian 1 f) := by
  rw [boltzmannEntropy_def, boltzmannEntropy_def]
  simp_rw [ellipsoidalGaussian_eq_isotropicBlend 0 hnn hf h2 hpos, ellipsoidalGaussian_one]
  exact InformationTheory.integral_smul_multivariateGaussian_iso_le hnn hf h2 hpos

/-- Boltzmann entropy ordering `H(M_1) ≤ H(f)` between the anisotropic ellipsoidal Maxwellian
`ellipsoidalGaussian 1 f` and the kinetic density `f`. -/
theorem boltzmannEntropy_ellipsoidalGaussian_one_le {f : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hnn : ∀ᵐ v, 0 ≤ f v) (hf : Integrable f) (h2 : Integrable (fun v ↦ ‖v‖ ^ 2 * f v))
    (hflog : Integrable (fun v ↦ f v * Real.log (f v))) (hpos : 0 < ∫ v, f v) :
    boltzmannEntropy (ellipsoidalGaussian 1 f) ≤ boltzmannEntropy f := by
  rw [boltzmannEntropy_def, boltzmannEntropy_def]
  simp_rw [ellipsoidalGaussian_one]
  exact InformationTheory.integral_smul_multivariateGaussian_cov_le_integral_mul_log
    hnn hf h2 hflog hpos

/-- Across `-1 / 2 ≤ ν ≤ 1`, `H(M_ν) ≤ H(M_1)`. -/
theorem boltzmannEntropy_ellipsoidalGaussian_le_one {ν : ℝ} (hν0 : -1 / 2 ≤ ν) (hν1 : ν ≤ 1)
    {f : EuclideanSpace ℝ (Fin 3) → ℝ} (hnn : ∀ᵐ v, 0 ≤ f v) (hf : Integrable f)
    (h2 : Integrable (fun v ↦ ‖v‖ ^ 2 * f v)) (hpos : 0 < ∫ v, f v) :
    boltzmannEntropy (ellipsoidalGaussian ν f) ≤ boltzmannEntropy (ellipsoidalGaussian 1 f) := by
  rcases hν1.eq_or_lt with rfl | hν_lt
  · exact le_rfl
  · have hsub := boltzmannEntropy_ellipsoidalGaussian_sub_le hν0 hν_lt hnn hf h2 hpos
    have h01 := boltzmannEntropy_ellipsoidalGaussian_zero_le_one hnn hf h2 hpos
    have hopt := (optConst_lt_one hν0 hν_lt).le
    nlinarith

/-- Across `-1 / 2 ≤ ν ≤ 1`, `H(M_0) ≤ H(M_ν)`. -/
theorem boltzmannEntropy_ellipsoidalGaussian_zero_le {ν : ℝ} (hν0 : -1 / 2 ≤ ν) (hν1 : ν ≤ 1)
    {f : EuclideanSpace ℝ (Fin 3) → ℝ} (hnn : ∀ᵐ v, 0 ≤ f v) (hf : Integrable f)
    (h2 : Integrable (fun v ↦ ‖v‖ ^ 2 * f v)) (hpos : 0 < ∫ v, f v) :
    boltzmannEntropy (ellipsoidalGaussian 0 f) ≤ boltzmannEntropy (ellipsoidalGaussian ν f) := by
  have hΘ := TauCeti.Probability.posDef_densityCovMatrix hnn hf h2 hpos
  have hsub := boltzmannEntropy_ellipsoidalGaussian_zero_sub hν0 hν1 hnn hf h2 hpos
  dsimp only at hsub
  have hnn_num := threeVarNum_nonneg hν0 hν1
    (hΘ.eigenvalues_pos 0) (hΘ.eigenvalues_pos 1) (hΘ.eigenvalues_pos 2)
  nlinarith

/-- Relaxation dissipation inequality: for `-1 / 2 ≤ ν < 1` and a.e. strictly positive `f` with
finite second moment, positive total mass, and integrable `f * log f` and `(M_ν(f) - f) * log f`,
one has `∫ v, (ellipsoidalGaussian ν f v - f v) * Real.log (f v) ≤ 0`. -/
theorem integral_ellipsoidalGaussian_sub_mul_log_nonpos {ν : ℝ} (hν0 : -1 / 2 ≤ ν) (hν1 : ν < 1)
    {f : EuclideanSpace ℝ (Fin 3) → ℝ} (hf_pos : ∀ᵐ v, 0 < f v) (hf : Integrable f)
    (h2 : Integrable (fun v ↦ ‖v‖ ^ 2 * f v))
    (hflog : Integrable (fun v ↦ f v * Real.log (f v)))
    (hprod : Integrable (fun v ↦ (ellipsoidalGaussian ν f v - f v) * Real.log (f v)))
    (hpos : 0 < ∫ v, f v) :
    ∫ v, (ellipsoidalGaussian ν f v - f v) * Real.log (f v) ≤ 0 := by
  have hnn : ∀ᵐ v, 0 ≤ f v := hf_pos.mono fun _ hv ↦ hv.le
  have hM_nn : ∀ᵐ v, 0 ≤ ellipsoidalGaussian ν f v :=
    .of_forall fun v ↦ (ellipsoidalGaussian_pos hν0 hν1.le hnn hf h2 hpos v).le
  have hsup := InformationTheory.integral_sub_mul_log_le hM_nn hf_pos
    (integrable_ellipsoidalGaussian hν0 hν1.le hnn hf h2 hpos) hf
    (integrable_ellipsoidalGaussian_mul_log hν0 hν1.le hnn hf h2 hpos) hflog hprod
    (integral_ellipsoidalGaussian hν0 hν1.le hnn hf h2 hpos)
  rw [← boltzmannEntropy_def, ← boltzmannEntropy_def] at hsup
  have hν_le := boltzmannEntropy_ellipsoidalGaussian_le_one hν0 hν1.le hnn hf h2 hpos
  have h1_le := boltzmannEntropy_ellipsoidalGaussian_one_le hnn hf h2 hflog hpos
  linarith

end LemmaAndALPP

/-! ### Main theorem and Gaussian lower-bound corollary -/

section MainTheorem

/-- Optimal Cercignani-type entropy production estimate: for `-1 / 2 ≤ ν < 1`, arbitrary real
exponents `α, β : ℝ`, and a.e. strictly positive `f` with positive total mass and integrable `f`,
`‖v‖ ^ 2 * f`, `f * log f`, and `(M_ν(f) - f) * log f`,
`entropyProduction ν α β f ≤ -(1 - optConst ν) * collisionFreq ν α β f * H(f | M_0)`. -/
theorem entropyProduction_le {ν α β : ℝ} (hν0 : -1 / 2 ≤ ν) (hν1 : ν < 1)
    {f : EuclideanSpace ℝ (Fin 3) → ℝ} (hf_pos : ∀ᵐ v, 0 < f v) (hf : Integrable f)
    (h2 : Integrable (fun v ↦ ‖v‖ ^ 2 * f v))
    (hflog : Integrable (fun v ↦ f v * Real.log (f v)))
    (hprod : Integrable (fun v ↦ (ellipsoidalGaussian ν f v - f v) * Real.log (f v)))
    (hpos : 0 < ∫ v, f v) :
    entropyProduction ν α β f ≤
      -(1 - optConst ν) * collisionFreq ν α β f *
        relBoltzmannEntropy f (ellipsoidalGaussian 0 f) := by
  have hnn : ∀ᵐ v, 0 ≤ f v := hf_pos.mono fun _ hv ↦ hv.le
  have hM_nn : ∀ᵐ v, 0 ≤ ellipsoidalGaussian ν f v :=
    .of_forall fun v ↦ (ellipsoidalGaussian_pos hν0 hν1.le hnn hf h2 hpos v).le
  have hsup := InformationTheory.integral_sub_mul_log_le hM_nn hf_pos
    (integrable_ellipsoidalGaussian hν0 hν1.le hnn hf h2 hpos) hf
    (integrable_ellipsoidalGaussian_mul_log hν0 hν1.le hnn hf h2 hpos) hflog hprod
    (integral_ellipsoidalGaussian hν0 hν1.le hnn hf h2 hpos)
  rw [← boltzmannEntropy_def, ← boltzmannEntropy_def] at hsup
  have hlem := boltzmannEntropy_ellipsoidalGaussian_sub_le hν0 hν1 hnn hf h2 hpos
  have h1_le := boltzmannEntropy_ellipsoidalGaussian_one_le hnn hf h2 hflog hpos
  have hrel := relBoltzmannEntropy_ellipsoidalGaussian_zero_eq_sub hnn hf h2 hflog hpos
  have hopt_nn := optConst_nonneg hν0 hν1
  have hgap : boltzmannEntropy (ellipsoidalGaussian ν f) - boltzmannEntropy f ≤
      -(1 - optConst ν) * relBoltzmannEntropy f (ellipsoidalGaussian 0 f) := by
    have hdiff1 : optConst ν *
        (boltzmannEntropy (ellipsoidalGaussian 1 f) -
          boltzmannEntropy (ellipsoidalGaussian 0 f)) ≤
        optConst ν * relBoltzmannEntropy f (ellipsoidalGaussian 0 f) := by
      rw [hrel]
      exact mul_le_mul_of_nonneg_left (by linarith) hopt_nn
    have hlin : -(1 - optConst ν) * relBoltzmannEntropy f (ellipsoidalGaussian 0 f) =
        -relBoltzmannEntropy f (ellipsoidalGaussian 0 f) +
          optConst ν * relBoltzmannEntropy f (ellipsoidalGaussian 0 f) := by ring
    linarith
  have hA := collisionFreq_pos α β hν1 hnn hf h2 hpos
  have hprod_le : collisionFreq ν α β f *
      ∫ v, (ellipsoidalGaussian ν f v - f v) * Real.log (f v) ≤
      collisionFreq ν α β f *
        (-(1 - optConst ν) * relBoltzmannEntropy f (ellipsoidalGaussian 0 f)) :=
    mul_le_mul_of_nonneg_left (hsup.trans hgap) hA.le
  rw [entropyProduction_def]
  simp_rw [mul_assoc]
  rw [integral_const_mul]
  linarith

/-- Explicit polynomial upper-bound version of `entropyProduction_le` using
`optConst ν ≤ 1 / 3 * ν ^ 2 * (5 - 2 * ν)` across `-1 / 2 ≤ ν < 1` and `α, β : ℝ`:
`D_ν(f) ≤ -(1 - 1 / 3 * ν ^ 2 * (5 - 2 * ν)) * A_ν * H(f | M_0)`. -/
theorem entropyProduction_le_upperBound {ν α β : ℝ} (hν0 : -1 / 2 ≤ ν) (hν1 : ν < 1)
    {f : EuclideanSpace ℝ (Fin 3) → ℝ} (hf_pos : ∀ᵐ v, 0 < f v) (hf : Integrable f)
    (h2 : Integrable (fun v ↦ ‖v‖ ^ 2 * f v))
    (hflog : Integrable (fun v ↦ f v * Real.log (f v)))
    (hprod : Integrable (fun v ↦ (ellipsoidalGaussian ν f v - f v) * Real.log (f v)))
    (hpos : 0 < ∫ v, f v) :
    entropyProduction ν α β f ≤
      -(1 - 1 / 3 * ν ^ 2 * (5 - 2 * ν)) * collisionFreq ν α β f *
        relBoltzmannEntropy f (ellipsoidalGaussian 0 f) := by
  have hmain := entropyProduction_le (α := α) (β := β) hν0 hν1 hf_pos hf h2 hflog hprod hpos
  have hnn : ∀ᵐ v, 0 ≤ f v := hf_pos.mono fun _ hv ↦ hv.le
  have hA := collisionFreq_pos α β hν1 hnn hf h2 hpos
  have hrel := relBoltzmannEntropy_ellipsoidalGaussian_zero_nonneg hnn hf h2 hflog hpos
  have hopt := optConst_le_upperBound hν0 hν1
  have hcoeff : -(1 - optConst ν) ≤ -(1 - 1 / 3 * ν ^ 2 * (5 - 2 * ν)) := by linarith
  have hrhs : -(1 - optConst ν) * collisionFreq ν α β f *
        relBoltzmannEntropy f (ellipsoidalGaussian 0 f) ≤
      -(1 - 1 / 3 * ν ^ 2 * (5 - 2 * ν)) * collisionFreq ν α β f *
        relBoltzmannEntropy f (ellipsoidalGaussian 0 f) :=
    mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hcoeff hA.le) hrel
  exact hmain.trans hrhs

/-- Gaussian lower-bound velocity-slice integrability criterion: if `a * exp (-b * ‖v‖²) ≤ f v`
for `a, b > 0` and `f * (1 + ‖v‖² + |log f|)` is integrable on `EuclideanSpace ℝ (Fin 3)`, then
every positivity and integrability hypothesis needed for `entropyProduction_le` holds. -/
theorem integrable_esbgk_of_gaussian_lower_bound {ν a b : ℝ} (hν0 : -1 / 2 ≤ ν) (hν1 : ν ≤ 1)
    (ha : 0 < a) (hb : 0 < b) {f : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hlow : ∀ v, a * Real.exp (-b * ‖v‖ ^ 2) ≤ f v)
    (hint : Integrable (fun v ↦ f v * (1 + ‖v‖ ^ 2 + |Real.log (f v)|))) :
    (∀ v, 0 < f v) ∧ (0 < ∫ v, f v) ∧ Integrable f ∧ Integrable (fun v ↦ ‖v‖ ^ 2 * f v) ∧
      Integrable (fun v ↦ f v • v) ∧ Integrable (fun v ↦ f v * Real.log (f v)) ∧
      Integrable (fun v ↦ (ellipsoidalGaussian ν f v - f v) * Real.log (f v)) ∧
      Integrable (fun v ↦ f v * Real.log (f v / ellipsoidalGaussian 0 f v)) := by
  obtain ⟨hf_pos, hpos, hf_int, h2_int, hid_int, hflog_int, hprod_all, hkl_all⟩ :=
    InformationTheory.integrable_kinetic_moments_of_gaussian_lower_bound ha hb hlow hint
  have hnn : ∀ᵐ v, 0 ≤ f v := .of_forall fun v ↦ (hf_pos v).le
  have hSν : (tempTensor ν f).PosDef := posDef_tempTensor hν0 hν1 hnn hf_int h2_int hpos
  have hS0 : (tempTensor 0 f).PosDef :=
    posDef_tempTensor (by norm_num) (by norm_num) hnn hf_int h2_int hpos
  refine ⟨hf_pos, hpos, hf_int, h2_int, hid_int, hflog_int, ?_, ?_⟩
  · simpa only [ellipsoidalGaussian_def] using
      hprod_all (TauCeti.Probability.densityMean f) (tempTensor ν f) hSν
  · simpa only [ellipsoidalGaussian_def] using
      hkl_all (TauCeti.Probability.densityMean f) (tempTensor 0 f) hS0

/-- Entropy production estimate under a Gaussian lower bound: if `a * exp (-b * ‖v‖²) ≤ f v` for
constants `a, b > 0` and `f * (1 + ‖v‖² + |log f|)` is integrable on `EuclideanSpace ℝ (Fin 3)`,
then `entropyProduction_le` holds unconditionally for all `-1 / 2 ≤ ν < 1` and `α, β : ℝ`. -/
theorem entropyProduction_le_of_gaussian_lower_bound {ν a b α β : ℝ}
    (hν0 : -1 / 2 ≤ ν) (hν1 : ν < 1) (ha : 0 < a) (hb : 0 < b)
    {f : EuclideanSpace ℝ (Fin 3) → ℝ} (hlow : ∀ v, a * Real.exp (-b * ‖v‖ ^ 2) ≤ f v)
    (hint : Integrable (fun v ↦ f v * (1 + ‖v‖ ^ 2 + |Real.log (f v)|))) :
    entropyProduction ν α β f ≤
      -(1 - optConst ν) * collisionFreq ν α β f *
        relBoltzmannEntropy f (ellipsoidalGaussian 0 f) := by
  obtain ⟨hf_pos, hpos, hf_int, h2_int, -, hflog_int, hprod_int, -⟩ :=
    integrable_esbgk_of_gaussian_lower_bound hν0 hν1.le ha hb hlow hint
  exact entropyProduction_le hν0 hν1 (.of_forall hf_pos) hf_int h2_int hflog_int hprod_int hpos

end MainTheorem

/-! ### Joint intended-domain non-vacuity and sharpness witnesses -/

section Witnesses

private noncomputable def bimodalE0 : EuclideanSpace ℝ (Fin 3) :=
  EuclideanSpace.single 0 1

private noncomputable def bimodalWitness (v : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  2⁻¹ * multivariateGaussianPDFReal bimodalE0 1 v +
    2⁻¹ * multivariateGaussianPDFReal (-bimodalE0) 1 v

private noncomputable def bimodalTargetCov : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.diagonal fun i : Fin 3 ↦ if i = 0 then (2 : ℝ) else 1

private lemma bimodalWitness_gaussian_lower_bound :
    ∃ a b : ℝ, 0 < a ∧ 0 < b ∧ ∀ v, a * Real.exp (-b * ‖v‖ ^ 2) ≤ bimodalWitness v := by
  let c₀ : ℝ := (2 * Real.pi) ^ (-(Fintype.card (Fin 3) : ℝ) / 2) *
    (1 : Matrix (Fin 3) (Fin 3) ℝ).det ^ (-(1 : ℝ) / 2)
  have hc₀ : 0 < c₀ := by
    dsimp only [c₀]
    simp only [Matrix.det_one, Real.one_rpow, mul_one]
    positivity
  refine ⟨2⁻¹ * c₀ * Real.exp (-‖bimodalE0‖ ^ 2), 1, by positivity, one_pos, fun v ↦ ?_⟩
  have hp1 : 2⁻¹ * multivariateGaussianPDFReal bimodalE0 1 v =
      2⁻¹ * c₀ * Real.exp (-‖v - bimodalE0‖ ^ 2 / 2) := by
    rw [TauCeti.Probability.multivariateGaussianPDFReal_def]
    dsimp only [c₀]
    rw [(inv_one : (1 : Matrix (Fin 3) (Fin 3) ℝ)⁻¹ = 1), Matrix.toEuclideanLin,
      Matrix.toLpLin_one, LinearMap.id_apply, real_inner_self_eq_norm_sq]
    ring
  have htri : ‖v - bimodalE0‖ ^ 2 ≤ 2 * ‖v‖ ^ 2 + 2 * ‖bimodalE0‖ ^ 2 := by
    have := pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le v bimodalE0) 2
    nlinarith [sq_nonneg (‖v‖ - ‖bimodalE0‖)]
  have hexp : Real.exp (-‖bimodalE0‖ ^ 2) * Real.exp (-(1 : ℝ) * ‖v‖ ^ 2) ≤
      Real.exp (-‖v - bimodalE0‖ ^ 2 / 2) := by
    rw [← Real.exp_add]
    exact Real.exp_le_exp.mpr (by linarith)
  calc 2⁻¹ * c₀ * Real.exp (-‖bimodalE0‖ ^ 2) * Real.exp (-(1 : ℝ) * ‖v‖ ^ 2)
      = 2⁻¹ * c₀ * (Real.exp (-‖bimodalE0‖ ^ 2) * Real.exp (-(1 : ℝ) * ‖v‖ ^ 2)) := by ring
    _ ≤ 2⁻¹ * c₀ * Real.exp (-‖v - bimodalE0‖ ^ 2 / 2) :=
        mul_le_mul_of_nonneg_left hexp (by positivity)
    _ = 2⁻¹ * multivariateGaussianPDFReal bimodalE0 1 v := hp1.symm
    _ ≤ bimodalWitness v :=
        le_add_of_nonneg_right
          (mul_nonneg (by norm_num) (TauCeti.Probability.multivariateGaussianPDFReal_nonneg _ _ _))

private lemma bimodalWitness_measurable : Measurable bimodalWitness := by
  rw [show bimodalWitness = fun v ↦ 2⁻¹ * multivariateGaussianPDFReal bimodalE0 1 v +
      2⁻¹ * multivariateGaussianPDFReal (-bimodalE0) 1 v from rfl]
  fun_prop

private lemma bimodalWitness_integrable : Integrable bimodalWitness :=
  (InformationTheory.integrable_mul_multivariateGaussianPDFReal bimodalE0 Matrix.PosDef.one 2⁻¹).add
    (InformationTheory.integrable_mul_multivariateGaussianPDFReal
      (-bimodalE0) Matrix.PosDef.one 2⁻¹)

private lemma bimodalWitness_sq_integrable : Integrable (fun v ↦ ‖v‖ ^ 2 * bimodalWitness v) := by
  rw [show (fun v ↦ ‖v‖ ^ 2 * bimodalWitness v) = fun v ↦
      ‖v‖ ^ 2 * (2⁻¹ * multivariateGaussianPDFReal bimodalE0 1 v) +
        ‖v‖ ^ 2 * (2⁻¹ * multivariateGaussianPDFReal (-bimodalE0) 1 v) from funext fun v ↦ by
    rw [show bimodalWitness = fun w ↦ 2⁻¹ * multivariateGaussianPDFReal bimodalE0 1 w +
        2⁻¹ * multivariateGaussianPDFReal (-bimodalE0) 1 w from rfl]
    dsimp only
    ring]
  exact (InformationTheory.integrable_norm_sq_mul_multivariateGaussianPDFReal
      bimodalE0 Matrix.PosDef.one 2⁻¹).add
    (InformationTheory.integrable_norm_sq_mul_multivariateGaussianPDFReal
      (-bimodalE0) Matrix.PosDef.one 2⁻¹)

private lemma bimodalWitness_pos (v : EuclideanSpace ℝ (Fin 3)) : 0 < bimodalWitness v :=
  add_pos
    (mul_pos (by norm_num)
      (TauCeti.Probability.multivariateGaussianPDFReal_pos (by norm_num) _ v))
    (mul_pos (by norm_num)
      (TauCeti.Probability.multivariateGaussianPDFReal_pos (by norm_num) _ v))

private lemma bimodalWitness_integrable_envelope :
    Integrable (fun v ↦ bimodalWitness v * (1 + ‖v‖ ^ 2 + |Real.log (bimodalWitness v)|)) := by
  let c₀ : ℝ := (2 * Real.pi) ^ (-(Fintype.card (Fin 3) : ℝ) / 2) *
    (1 : Matrix (Fin 3) (Fin 3) ℝ).det ^ (-(1 : ℝ) / 2)
  have hc₀ : 0 < c₀ := by
    dsimp only [c₀]
    simp only [Matrix.det_one, Real.one_rpow, mul_one]
    positivity
  have hf_pos : ∀ v, 0 < bimodalWitness v := bimodalWitness_pos
  have hp_le : ∀ m v : EuclideanSpace ℝ (Fin 3), multivariateGaussianPDFReal m 1 v ≤ c₀ := by
    intro m v
    rw [TauCeti.Probability.multivariateGaussianPDFReal_def]
    dsimp only
    have hnn_in : 0 ≤ ⟪v - m, (1 : Matrix (Fin 3) (Fin 3) ℝ)⁻¹.toEuclideanLin (v - m)⟫ := by
      rw [(inv_one : (1 : Matrix (Fin 3) (Fin 3) ℝ)⁻¹ = 1), Matrix.toEuclideanLin,
        Matrix.toLpLin_one, LinearMap.id_apply, real_inner_self_eq_norm_sq]
      exact sq_nonneg _
    exact mul_le_of_le_one_right hc₀.le (Real.exp_le_one_iff.mpr (by linarith))
  have hf_le : ∀ v, bimodalWitness v ≤ c₀ := fun v ↦ by
    change 2⁻¹ * multivariateGaussianPDFReal bimodalE0 1 v +
      2⁻¹ * multivariateGaussianPDFReal (-bimodalE0) 1 v ≤ c₀
    linarith [hp_le bimodalE0 v, hp_le (-bimodalE0) v]
  obtain ⟨a, b, ha, hb, hlow⟩ := bimodalWitness_gaussian_lower_bound
  have hK : ∀ v, |Real.log (bimodalWitness v)| ≤
      |Real.log c₀| + |Real.log a| + b * ‖v‖ ^ 2 := fun v ↦ by
    have hup := Real.log_le_log (hf_pos v) (hf_le v)
    have hdn : Real.log a - b * ‖v‖ ^ 2 ≤ Real.log (bimodalWitness v) := by
      have h := Real.log_le_log (by positivity) (hlow v)
      rw [Real.log_mul ha.ne' (Real.exp_pos _).ne', Real.log_exp] at h
      linarith
    rw [abs_le]
    exact ⟨by linarith [neg_le_abs (Real.log a), abs_nonneg (Real.log c₀)],
      by linarith [le_abs_self (Real.log c₀), abs_nonneg (Real.log a),
        mul_nonneg hb.le (sq_nonneg ‖v‖)]⟩
  have hmeas_env : AEStronglyMeasurable
      (fun v ↦ bimodalWitness v * (1 + ‖v‖ ^ 2 + |Real.log (bimodalWitness v)|)) :=
    (bimodalWitness_measurable.mul
      ((measurable_const.add (continuous_norm.measurable.pow_const 2)).add
        (continuous_abs.measurable.comp
          (Real.measurable_log.comp bimodalWitness_measurable)))).aestronglyMeasurable
  have hdom : Integrable (fun v ↦
      (1 + |Real.log c₀| + |Real.log a|) * bimodalWitness v +
        (1 + b) * (‖v‖ ^ 2 * bimodalWitness v)) :=
    (bimodalWitness_integrable.const_mul _).add (bimodalWitness_sq_integrable.const_mul _)
  refine hdom.mono' hmeas_env (.of_forall fun v ↦ ?_)
  rw [Real.norm_of_nonneg (mul_nonneg (hf_pos v).le (by positivity))]
  have hkv := hK v
  nlinarith [hf_pos v, sq_nonneg ‖v‖]

private lemma bimodalWitness_mass_mean_cov :
    (∫ v, bimodalWitness v = 1) ∧
    TauCeti.Probability.densityMean bimodalWitness = 0 ∧
    TauCeti.Probability.densityCovMatrix bimodalWitness = bimodalTargetCov ∧
    (volume.withDensity fun v ↦ ENNReal.ofReal (bimodalWitness v)) =
      (2⁻¹ : ℝ≥0) • multivariateGaussian bimodalE0 1 +
        (2⁻¹ : ℝ≥0) • multivariateGaussian (-bimodalE0) 1 := by
  have hf_pos : ∀ v, 0 < bimodalWitness v := bimodalWitness_pos
  have hf_nn : ∀ᵐ v, 0 ≤ bimodalWitness v := .of_forall fun v ↦ (hf_pos v).le
  have hf_int : Integrable bimodalWitness := bimodalWitness_integrable
  have h2_int : Integrable (fun v ↦ ‖v‖ ^ 2 * bimodalWitness v) := bimodalWitness_sq_integrable
  have hf_mass : ∫ v, bimodalWitness v = 1 := by
    rw [show bimodalWitness = fun v ↦ 2⁻¹ * multivariateGaussianPDFReal bimodalE0 1 v +
        2⁻¹ * multivariateGaussianPDFReal (-bimodalE0) 1 v from rfl,
      integral_add
        (InformationTheory.integrable_mul_multivariateGaussianPDFReal
          bimodalE0 Matrix.PosDef.one 2⁻¹)
        (InformationTheory.integrable_mul_multivariateGaussianPDFReal
          (-bimodalE0) Matrix.PosDef.one 2⁻¹),
      InformationTheory.integral_mul_multivariateGaussianPDFReal bimodalE0 Matrix.PosDef.one 2⁻¹,
      InformationTheory.integral_mul_multivariateGaussianPDFReal (-bimodalE0) Matrix.PosDef.one 2⁻¹]
    norm_num
  have hpos : 0 < ∫ v, bimodalWitness v := by linarith
  let P : Measure (EuclideanSpace ℝ (Fin 3)) :=
    volume.withDensity fun v ↦ ENNReal.ofReal (bimodalWitness v)
  have hP_eq : P = (2⁻¹ : ℝ≥0) • multivariateGaussian bimodalE0 1 +
      (2⁻¹ : ℝ≥0) • multivariateGaussian (-bimodalE0) 1 := by
    have hhalf : ENNReal.ofReal (2⁻¹ : ℝ) = ((2⁻¹ : ℝ≥0) : ℝ≥0∞) := by
      simp [ENNReal.ofReal_inv_of_pos]
    rw [show P = volume.withDensity fun v ↦ ENNReal.ofReal (bimodalWitness v) from rfl,
      show (fun v ↦ ENNReal.ofReal (bimodalWitness v)) =
          (fun v ↦ ENNReal.ofReal (2⁻¹ * multivariateGaussianPDFReal bimodalE0 1 v)) +
          (fun v ↦ ENNReal.ofReal (2⁻¹ * multivariateGaussianPDFReal (-bimodalE0) 1 v)) from
        funext fun v ↦ ENNReal.ofReal_add
          (mul_nonneg (by norm_num) (TauCeti.Probability.multivariateGaussianPDFReal_nonneg _ _ _))
          (mul_nonneg (by norm_num) (TauCeti.Probability.multivariateGaussianPDFReal_nonneg _ _ _)),
      withDensity_add_left (Measurable.ennreal_ofReal (by fun_prop)),
      TauCeti.Probability.multivariateGaussian_eq_withDensity Matrix.PosDef.one bimodalE0,
      TauCeti.Probability.multivariateGaussian_eq_withDensity Matrix.PosDef.one (-bimodalE0),
      ← Measure.coe_nnreal_smul, ← Measure.coe_nnreal_smul,
      ← withDensity_smul' _ _ ENNReal.coe_ne_top,
      ← withDensity_smul' _ _ ENNReal.coe_ne_top]
    congr 1 <;> refine withDensity_congr_ae (.of_forall fun v ↦ ?_) <;>
      simp [Pi.smul_apply, smul_eq_mul, ← hhalf, ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2⁻¹),
        TauCeti.Probability.multivariateGaussianPDF_def]
  have hmean : TauCeti.Probability.densityMean bimodalWitness = 0 := by
    have hid : ∀ m, Integrable (fun x : EuclideanSpace ℝ (Fin 3) ↦ x)
        (multivariateGaussian m 1) := fun _ ↦ IsGaussian.integrable_id
    have hnorm : (ENNReal.ofReal (∫ w, bimodalWitness w))⁻¹ • P = P := by
      simp [hf_mass]
    rw [TauCeti.Probability.densityMean_eq_integral_withDensity hf_nn hf_int hpos]
    change ∫ v, v ∂((ENNReal.ofReal (∫ w, bimodalWitness w))⁻¹ • P) = 0
    rw [hnorm, hP_eq,
      integral_add_measure (hid _).smul_measure_nnreal (hid _).smul_measure_nnreal,
      integral_smul_nnreal_measure, integral_smul_nnreal_measure,
      integral_id_multivariateGaussian, integral_id_multivariateGaussian]
    simp [NNReal.smul_def]
  have hΘ_eq : TauCeti.Probability.densityCovMatrix bimodalWitness = bimodalTargetCov := by
    have hnorm : (ENNReal.ofReal (∫ w, bimodalWitness w))⁻¹ • P = P := by
      simp [hf_mass]
    rw [TauCeti.Probability.densityCovMatrix_eq_covMatrix_withDensity hf_nn hf_int h2_int hpos]
    change TauCeti.covMatrix ((ENNReal.ofReal (∫ w, bimodalWitness w))⁻¹ • P) = bimodalTargetCov
    rw [hnorm]
    let hprob : IsProbabilityMeasure P := ⟨by
      rw [hP_eq, add_apply, Measure.coe_nnreal_smul_apply, Measure.coe_nnreal_smul_apply,
        measure_univ, measure_univ, mul_one, ← ENNReal.coe_add]
      norm_num⟩
    have hP_mem2 : MemLp id 2 P := by
      rw [memLp_two_iff_integrable_sq_norm aestronglyMeasurable_id, hP_eq]
      have hsq : ∀ m : EuclideanSpace ℝ (Fin 3),
          Integrable (fun x : EuclideanSpace ℝ (Fin 3) ↦ ‖x‖ ^ 2) (multivariateGaussian m 1) :=
        fun _ ↦ (memLp_two_iff_integrable_sq_norm aestronglyMeasurable_id).mp
          IsGaussian.memLp_two_id
      exact (hsq _).smul_measure_nnreal.add_measure (hsq _).smul_measure_nnreal
    ext i j
    have hcoord : ∀ (μ : Measure (EuclideanSpace ℝ (Fin 3))) (hμ : MemLp id 2 μ) (k : Fin 3),
        MemLp (fun x : EuclideanSpace ℝ (Fin 3) ↦ x k) 2 μ := fun μ hμ k ↦ by
      simpa only [id_eq, EuclideanSpace.coe_proj] using
        hμ.continuousLinearMap_comp (𝕜 := ℝ) (EuclideanSpace.proj k)
    have hprod : ∀ m, Integrable (fun x : EuclideanSpace ℝ (Fin 3) ↦ x i * x j)
        (multivariateGaussian m 1) := fun m ↦
      (hcoord _ IsGaussian.memLp_two_id i).integrable_mul (hcoord _ IsGaussian.memLp_two_id j)
    have hmean_k : ∀ k : Fin 3, ∫ x, x k ∂P = 0 := fun k ↦ by
      have hid0 : ∫ x, x ∂P = 0 := by
        have hm := TauCeti.Probability.densityMean_eq_integral_withDensity hf_nn hf_int hpos
        change TauCeti.Probability.densityMean bimodalWitness =
          ∫ x, x ∂((ENNReal.ofReal (∫ w, bimodalWitness w))⁻¹ • P) at hm
        rw [hnorm] at hm
        exact hm.symm.trans hmean
      simpa [hid0] using (eval_integral_piLp (q := 2) (μ := P)
        (fun r ↦ (hcoord P hP_mem2 r).integrable one_le_two) k).symm
    have hcov_comp : ∀ m : EuclideanSpace ℝ (Fin 3),
        ∫ x, x i * x j ∂multivariateGaussian m 1 =
          (1 : Matrix (Fin 3) (Fin 3) ℝ) i j + m i * m j := fun m ↦ by
      have h1 := covariance_eval_multivariateGaussian (μ := m) Matrix.PosDef.one.posSemidef i j
      rw [covariance_eq_sub (hcoord _ IsGaussian.memLp_two_id i)
        (hcoord _ IsGaussian.memLp_two_id j), integral_eval_multivariateGaussian,
        integral_eval_multivariateGaussian] at h1
      simp only [Pi.mul_apply] at h1
      linarith
    rw [TauCeti.covMatrix_apply, covariance_eq_sub (hcoord P hP_mem2 i) (hcoord P hP_mem2 j),
      hmean_k i, hmean_k j, mul_zero, sub_zero]
    simp only [Pi.mul_apply]
    rw [hP_eq, integral_add_measure (hprod _).smul_measure_nnreal (hprod _).smul_measure_nnreal,
      integral_smul_nnreal_measure, integral_smul_nnreal_measure, hcov_comp, hcov_comp]
    simp only [NNReal.smul_def, NNReal.coe_inv, NNReal.coe_ofNat, smul_eq_mul,
      PiLp.neg_apply, Matrix.diagonal_apply, bimodalTargetCov, bimodalE0]
    fin_cases i <;> fin_cases j <;> simp <;> norm_num
  exact ⟨hf_mass, hmean, hΘ_eq, hP_eq⟩

/-- **Joint intended-domain non-vacuity witness**: there exists an everywhere strictly positive,
unit-mass, anisotropic bimodal velocity density `f` on `EuclideanSpace ℝ (Fin 3)` satisfying every
hypothesis of `entropyProduction_le` simultaneously across all `-1 / 2 ≤ ν < 1` and `α, β : ℝ`,
with strict ALPP ordering `H(M_0) < H(M_1) < H(f)`, strictly positive relative entropy
`0 < H(f | M_0)`, and strictly negative entropy-production upper bound. -/
theorem exists_anisotropic_bimodal_entropyProduction_witness :
    ∃ f : EuclideanSpace ℝ (Fin 3) → ℝ,
      (∀ v, 0 < f v) ∧ (∫ v, f v = 1) ∧ (0 < ∫ v, f v) ∧
      Integrable f ∧ Integrable (fun v ↦ ‖v‖ ^ 2 * f v) ∧
      Integrable (fun v ↦ f v * Real.log (f v)) ∧
      TauCeti.Probability.densityMean f = 0 ∧
      TauCeti.Probability.densityCovMatrix f =
        Matrix.diagonal (fun i : Fin 3 ↦ if i = 0 then (2 : ℝ) else 1) ∧
      boltzmannEntropy (ellipsoidalGaussian 0 f) <
        boltzmannEntropy (ellipsoidalGaussian 1 f) ∧
      boltzmannEntropy (ellipsoidalGaussian 1 f) < boltzmannEntropy f ∧
      0 < relBoltzmannEntropy f (ellipsoidalGaussian 0 f) ∧
      (∀ ν, -1 / 2 ≤ ν → ν < 1 →
        Integrable (fun v ↦ (ellipsoidalGaussian ν f v - f v) * Real.log (f v)) ∧
        ∀ α β : ℝ,
          entropyProduction ν α β f ≤
            -(1 - optConst ν) * collisionFreq ν α β f *
              relBoltzmannEntropy f (ellipsoidalGaussian 0 f) ∧
          -(1 - optConst ν) * collisionFreq ν α β f *
            relBoltzmannEntropy f (ellipsoidalGaussian 0 f) < 0) := by
  obtain ⟨a, b, ha, hb, hlow⟩ := bimodalWitness_gaussian_lower_bound
  have hint := bimodalWitness_integrable_envelope
  obtain ⟨hf_pos, hpos, hf_int, h2_int, -, hflog_int, -, -⟩ :=
    integrable_esbgk_of_gaussian_lower_bound (ν := 0) (by norm_num) (by norm_num) ha hb hlow hint
  obtain ⟨hf_mass, hmean, hΘ_eq, hP_eq⟩ := bimodalWitness_mass_mean_cov
  have hf_nn : ∀ᵐ v, 0 ≤ bimodalWitness v := .of_forall fun v ↦ (hf_pos v).le
  have hΘ_pd : bimodalTargetCov.PosDef :=
    Matrix.PosDef.diagonal fun i ↦ by fin_cases i <;> norm_num
  have hS0_pd : (Matrix.isotropicBlend 0 bimodalTargetCov).PosDef :=
    hΘ_pd.isotropicBlend (Or.inr (by rw [Fintype.card_fin]; norm_num)) (by norm_num)
  have hiso_lt : boltzmannEntropy (ellipsoidalGaussian 0 bimodalWitness) <
      boltzmannEntropy (ellipsoidalGaussian 1 bimodalWitness) := by
    rw [boltzmannEntropy_def, boltzmannEntropy_def]
    simp_rw [ellipsoidalGaussian_eq_isotropicBlend 0 hf_nn hf_int h2_int hpos,
      ellipsoidalGaussian_one]
    rw [hf_mass, hmean, hΘ_eq]
    have hsub := InformationTheory.integral_smul_mul_log_multivariateGaussian_sub (ρ := 1)
      (by norm_num) 0 0 hS0_pd hΘ_pd
    have hdet1 : bimodalTargetCov.det = 2 := by
      dsimp only [bimodalTargetCov]
      rw [Matrix.det_diagonal, Fin.prod_univ_three]
      norm_num
    have htr1 : bimodalTargetCov.trace = 4 := by
      dsimp only [bimodalTargetCov]
      rw [Matrix.trace_diagonal, Fin.sum_univ_three]
      norm_num
    have hdet0 : (Matrix.isotropicBlend 0 bimodalTargetCov).det = 64 / 27 := by
      rw [Matrix.isotropicBlend_zero, htr1, Matrix.det_smul, Fintype.card_fin, Matrix.det_one]
      norm_num
    linarith [Real.log_neg
      (by rw [hdet1, hdet0]; norm_num :
        0 < bimodalTargetCov.det / (Matrix.isotropicBlend 0 bimodalTargetCov).det)
      (by rw [hdet1, hdet0]; norm_num)]
  have hcov_lt : boltzmannEntropy (ellipsoidalGaussian 1 bimodalWitness) <
      boltzmannEntropy bimodalWitness := by
    refine lt_of_le_of_ne
      (boltzmannEntropy_ellipsoidalGaussian_one_le hf_nn hf_int h2_int hflog_int hpos)
      fun heq ↦ ?_
    let P : Measure (EuclideanSpace ℝ (Fin 3)) :=
      volume.withDensity fun v ↦ ENNReal.ofReal (bimodalWitness v)
    have hnorm : (ENNReal.ofReal (∫ w, bimodalWitness w))⁻¹ • P = P := by simp [hf_mass]
    have hkl0 : (klDiv P (multivariateGaussian 0 bimodalTargetCov)).toReal = 0 := by
      have h1 := InformationTheory.integral_mul_log_div_multivariateGaussianPDFReal_eq_sub_cov
        hf_nn hf_int h2_int hflog_int hpos
      have h2 := InformationTheory.integral_mul_log_div_multivariateGaussianPDFReal_eq_klDiv
        hf_nn hf_int h2_int hflog_int hpos 0 hΘ_pd
      rw [boltzmannEntropy_def, boltzmannEntropy_def] at heq
      simp_rw [ellipsoidalGaussian_one] at heq
      rw [heq, sub_self, hmean, hΘ_eq] at h1
      rw [h1] at h2
      have hmul : (∫ w, bimodalWitness w) *
          (klDiv P (multivariateGaussian 0 bimodalTargetCov)).toReal = 0 := by
        simpa only [P, hnorm] using h2.symm
      rwa [hf_mass, one_mul] at hmul
    have hkl_ne : klDiv P (multivariateGaussian 0 bimodalTargetCov) ≠ ∞ := by
      have hhalf : (2⁻¹ : ℝ≥0) + 2⁻¹ = 1 := by norm_num
      have hle := TauCeti.klDiv_smul_add_smul_le
        (μ := multivariateGaussian bimodalE0 1) (ν := multivariateGaussian (-bimodalE0) 1)
        (ρ := multivariateGaussian 0 bimodalTargetCov) hhalf
      have hP_eq' : (2⁻¹ : ℝ≥0) • multivariateGaussian bimodalE0 1 +
          (2⁻¹ : ℝ≥0) • multivariateGaussian (-bimodalE0) 1 = P := hP_eq.symm
      rw [hP_eq'] at hle
      refine ne_top_of_le_ne_top ?_ hle
      exact ENNReal.add_ne_top.mpr
        ⟨ENNReal.mul_ne_top ENNReal.coe_ne_top
            (InformationTheory.klDiv_multivariateGaussian_ne_top Matrix.PosDef.one hΘ_pd),
          ENNReal.mul_ne_top ENNReal.coe_ne_top
            (InformationTheory.klDiv_multivariateGaussian_ne_top Matrix.PosDef.one hΘ_pd)⟩
    have hprob : IsProbabilityMeasure P := ⟨by
      change (volume.withDensity fun v ↦ ENNReal.ofReal (bimodalWitness v)) univ = 1
      rw [hP_eq, add_apply, Measure.coe_nnreal_smul_apply, Measure.coe_nnreal_smul_apply,
        measure_univ, measure_univ, mul_one, ← ENNReal.coe_add]
      norm_num⟩
    have hP_G : P = multivariateGaussian 0 bimodalTargetCov := klDiv_eq_zero_iff.mp
      ((ENNReal.toReal_eq_zero_iff _).mp hkl0 |>.resolve_right hkl_ne)
    have hmeas : Measurable (fun x : EuclideanSpace ℝ (Fin 3) ↦ x 0) := by fun_prop
    have hmap_g : ∀ m : EuclideanSpace ℝ (Fin 3),
        (multivariateGaussian m 1).map (fun x : EuclideanSpace ℝ (Fin 3) ↦ x 0) =
          gaussianReal (m 0) 1 := fun m ↦ by
      simpa using (measurePreserving_eval_multivariateGaussian (μ := m)
        (S := (1 : Matrix (Fin 3) (Fin 3) ℝ)) Matrix.PosDef.one.posSemidef (i := 0)).map_eq
    have hleft : P.map (fun x : EuclideanSpace ℝ (Fin 3) ↦ x 0) = symmetricGaussianMixture := by
      change (volume.withDensity fun v ↦ ENNReal.ofReal (bimodalWitness v)).map _ = _
      rw [hP_eq, Measure.map_add _ _ hmeas, Measure.map_smul _ hmeas.aemeasurable,
        Measure.map_smul _ hmeas.aemeasurable, hmap_g bimodalE0, hmap_g (-bimodalE0),
        show bimodalE0 0 = 1 by simp [bimodalE0], show (-bimodalE0) 0 = -1 by simp [bimodalE0],
        add_comm, ← symmetricGaussianMixture_def]
    have hright : (multivariateGaussian 0 bimodalTargetCov).map
        (fun x : EuclideanSpace ℝ (Fin 3) ↦ x 0) = gaussianReal 0 2 := by
      simpa [bimodalTargetCov] using (measurePreserving_eval_multivariateGaussian
        (μ := (0 : EuclideanSpace ℝ (Fin 3))) hΘ_pd.posSemidef (i := 0)).map_eq
    exact symmetricGaussianMixture_ne_gaussianReal
      (hleft.symm.trans ((congrArg (Measure.map fun x : EuclideanSpace ℝ (Fin 3) ↦ x 0) hP_G).trans
        hright))
  have hrel_pos :
      0 < relBoltzmannEntropy bimodalWitness (ellipsoidalGaussian 0 bimodalWitness) := by
    rw [relBoltzmannEntropy_ellipsoidalGaussian_zero_eq_sub hf_nn hf_int h2_int hflog_int hpos]
    linarith
  refine ⟨bimodalWitness, hf_pos, hf_mass, hpos, hf_int, h2_int, hflog_int, hmean, hΘ_eq,
    hiso_lt, hcov_lt, hrel_pos, fun ν hν0 hν1 ↦ ?_⟩
  obtain ⟨-, -, -, -, -, -, hprod_ν, -⟩ :=
    integrable_esbgk_of_gaussian_lower_bound hν0 hν1.le ha hb hlow hint
  refine ⟨hprod_ν, fun α β ↦ ⟨entropyProduction_le hν0 hν1 (.of_forall hf_pos) hf_int h2_int
      hflog_int hprod_ν hpos, ?_⟩⟩
  have h1m : 0 < 1 - optConst ν := sub_pos.mpr (optConst_lt_one hν0 hν1)
  have hA : 0 < collisionFreq ν α β bimodalWitness :=
    collisionFreq_pos α β hν1 hf_nn hf_int h2_int hpos
  have hpos_prod : 0 < (1 - optConst ν) * collisionFreq ν α β bimodalWitness *
      relBoltzmannEntropy bimodalWitness (ellipsoidalGaussian 0 bimodalWitness) :=
    mul_pos (mul_pos h1m hA) hrel_pos
  linarith

/-- **Sharpness counterexample**: the a.e. strict positivity hypothesis `∀ᵐ v, 0 < f v` in
`entropyProduction_le` cannot be weakened to nonnegativity `0 ≤ f` under Mathlib's totalized
`Real.log 0 = 0`. A uniform density on the 3D cube `[0, 4]^3` satisfies every nonnegativity,
positive-mass, moment, and integrability hypothesis at `ν = -1 / 2`, `α = 0`, `β = 0` while
strictly reversing the inequality (`-(1 - C_{-1/2}) A_{-1/2} H(f | M_0) ≤ 0 < D_{-1/2}(f)`). -/
theorem exists_compact_support_entropyProduction_gt :
    ∃ f : EuclideanSpace ℝ (Fin 3) → ℝ,
      (∀ v, 0 ≤ f v) ∧ (∫ v, f v = 1) ∧ (0 < ∫ v, f v) ∧
      Integrable f ∧ Integrable (fun v ↦ ‖v‖ ^ 2 * f v) ∧
      Integrable (fun v ↦ f v * Real.log (f v)) ∧
      Integrable (fun v ↦ (ellipsoidalGaussian (-1 / 2) f v - f v) * Real.log (f v)) ∧
      -(1 - optConst (-1 / 2)) * collisionFreq (-1 / 2) 0 0 f *
          relBoltzmannEntropy f (ellipsoidalGaussian 0 f) ≤ 0 ∧
      0 < entropyProduction (-1 / 2) 0 0 f := by
  let Q0 : Set (Fin 3 → ℝ) := Set.pi Set.univ fun _ : Fin 3 ↦ Set.Icc (0 : ℝ) 4
  let Q : Set (EuclideanSpace ℝ (Fin 3)) := (WithLp.equiv 2 (Fin 3 → ℝ)) ⁻¹' Q0
  let f : EuclideanSpace ℝ (Fin 3) → ℝ := Q.indicator fun _ ↦ (64 : ℝ)⁻¹
  have hQ0_meas : MeasurableSet Q0 :=
    MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc
  have hmeas_equiv : Measurable (WithLp.equiv 2 (Fin 3 → ℝ)) :=
    (PiLp.continuous_ofLp 2 (fun _ : Fin 3 ↦ ℝ)).measurable
  have hQ_meas : MeasurableSet Q := hQ0_meas.preimage hmeas_equiv
  have hvol_Q0 : volume Q0 = ENNReal.ofReal 64 := by
    rw [show Q0 = Set.univ.pi (fun _ : Fin 3 ↦ Set.Icc (0 : ℝ) 4) from rfl,
      MeasureTheory.volume_pi_pi, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      Real.volume_Icc]
    norm_num [← ENNReal.ofReal_pow]
  have hvol_Q : volume Q = ENNReal.ofReal 64 := by
    change volume (WithLp.ofLp ⁻¹' Q0) = ENNReal.ofReal 64
    rw [(PiLp.volume_preserving_ofLp (Fin 3)).measure_preimage hQ0_meas.nullMeasurableSet, hvol_Q0]
  have hvol_lt_top : volume Q < ⊤ := hvol_Q ▸ ENNReal.ofReal_lt_top
  have hind_int : ∀ c : ℝ, Integrable (Q.indicator fun _ ↦ c) := fun c ↦
    (integrableOn_const (C := c) (hs := hvol_lt_top.ne)).integrable_indicator hQ_meas
  have hind_val : ∀ c : ℝ, ∫ v, Q.indicator (fun _ ↦ c) v = 64 * c := fun c ↦ by
    rw [integral_indicator_const _ hQ_meas, measureReal_def, hvol_Q,
      ENNReal.toReal_ofReal (by norm_num), smul_eq_mul]
  have hf_nn : ∀ v, 0 ≤ f v := fun v ↦ indicator_nonneg (fun _ _ ↦ by norm_num) v
  have hf_int : Integrable f := hind_int (64 : ℝ)⁻¹
  have hf_mass : ∫ v, f v = 1 := by
    change ∫ v, Q.indicator (fun _ ↦ (64 : ℝ)⁻¹) v = 1
    rw [hind_val]
    norm_num
  have hpos : 0 < ∫ v, f v := by linarith
  have h2_int : Integrable (fun v ↦ ‖v‖ ^ 2 * f v) := by
    refine (hf_int.const_mul 48).mono' ((continuous_norm.pow 2).aestronglyMeasurable.mul
      (aestronglyMeasurable_const.indicator hQ_meas)) (.of_forall fun v ↦ ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (hf_nn v))]
    by_cases hv : v ∈ Q
    · have hcoord : ∀ i : Fin 3, (v i) ^ 2 ≤ 16 := fun i ↦ by
        have hi : v i ∈ Set.Icc (0 : ℝ) 4 := hv i (Set.mem_univ i)
        nlinarith [hi.1, hi.2]
      have hnorm : ‖v‖ ^ 2 ≤ 48 := by
        rw [EuclideanSpace.norm_sq_eq]
        simp only [Real.norm_eq_abs, sq_abs, Fin.sum_univ_three]
        linarith [hcoord 0, hcoord 1, hcoord 2]
      exact mul_le_mul_of_nonneg_right hnorm (hf_nn v)
    · simp [f, hv]
  have hf_log_eq : (fun v ↦ f v * Real.log (f v)) =
      Q.indicator fun _ ↦ (64 : ℝ)⁻¹ * Real.log ((64 : ℝ)⁻¹) := funext fun v ↦ by
    by_cases hv : v ∈ Q <;> simp [f, hv]
  have hflog_int : Integrable (fun v ↦ f v * Real.log (f v)) :=
    hf_log_eq ▸ hind_int _
  let M : EuclideanSpace ℝ (Fin 3) → ℝ := ellipsoidalGaussian (-1 / 2) f
  have hM_int : Integrable M :=
    integrable_ellipsoidalGaussian (by norm_num) (by norm_num) (.of_forall hf_nn) hf_int h2_int hpos
  have hM_pos : ∀ v, 0 < M v :=
    ellipsoidalGaussian_pos (by norm_num) (by norm_num) (.of_forall hf_nn) hf_int h2_int hpos
  have hM_mass : ∫ v, M v = 1 :=
    (integral_ellipsoidalGaussian (by norm_num) (by norm_num)
      (.of_forall hf_nn) hf_int h2_int hpos).trans hf_mass
  have hprod_eq : (fun v ↦ (M v - f v) * Real.log (f v)) =
      Q.indicator (fun v ↦ (M v - f v) * Real.log ((64 : ℝ)⁻¹)) := funext fun v ↦ by
    by_cases hv : v ∈ Q
    · simp [f, hv]
    · simp [f, hv]
  have hprod_int : Integrable (fun v ↦ (M v - f v) * Real.log (f v)) := by
    rw [hprod_eq]
    exact ((hM_int.sub hf_int).mul_const (Real.log ((64 : ℝ)⁻¹))).indicator hQ_meas
  have hQc_pos : 0 < ∫ v in Qᶜ, M v := by
    let p : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 0 (-2)
    have hp_ball : Metric.ball p 1 ⊆ Qᶜ := fun v hv hQ ↦ by
      have hdist : |v 0 - p 0| < 1 := by
        have h1 : ‖v - p‖ < 1 := Metric.mem_ball.mp hv
        have h2 : |v 0 - p 0| ≤ ‖v - p‖ := by
          simpa only [PiLp.sub_apply, Real.norm_eq_abs] using
            PiLp.norm_apply_le (v - p) 0
        exact h2.trans_lt h1
      have hp0 : p 0 = -2 := by simp [p]
      have hv0 : v 0 ∈ Set.Icc (0 : ℝ) 4 := hQ 0 (Set.mem_univ 0)
      rw [hp0, abs_lt] at hdist
      linarith [hv0.1]
    have hball_pos : 0 < ∫ v in Metric.ball p 1, M v := by
      rw [setIntegral_pos_iff_support_of_nonneg_ae
        (.of_forall fun v ↦ (hM_pos v).le)
        (hM_int.integrableOn)]
      have hsupp : Function.support M ∩ Metric.ball p 1 = Metric.ball p 1 := by
        ext v
        simp [Function.mem_support, (hM_pos v).ne']
      rw [hsupp]
      exact Metric.measure_ball_pos volume p one_pos
    exact hball_pos.trans_le
      (setIntegral_mono_set hM_int.integrableOn (.of_forall fun v ↦ (hM_pos v).le)
        (Filter.Eventually.of_forall hp_ball))
  have hQ_lt : ∫ v in Q, M v < 1 := by
    have hadd := integral_add_compl hQ_meas hM_int
    linarith [hM_mass, hQc_pos]
  have hprod_pos : 0 < ∫ v, (M v - f v) * Real.log (f v) := by
    rw [hprod_eq, integral_indicator hQ_meas, integral_mul_const,
      integral_sub hM_int.integrableOn hf_int.integrableOn]
    have hf_set : ∫ v in Q, f v = 1 := by
      rw [← integral_indicator hQ_meas]
      have hind_f : Q.indicator f = f := funext fun v ↦ by
        by_cases hv : v ∈ Q <;> simp [f, hv]
      rw [hind_f, hf_mass]
    rw [hf_set]
    have hlog_neg : Real.log ((64 : ℝ)⁻¹) < 0 := Real.log_neg (by norm_num) (by norm_num)
    exact mul_pos_of_neg_of_neg (sub_neg.mpr hQ_lt) hlog_neg
  have hA_pos : 0 < collisionFreq (-1 / 2) 0 0 f :=
    collisionFreq_pos 0 0 (by norm_num) (.of_forall hf_nn) hf_int h2_int hpos
  have hD_pos : 0 < entropyProduction (-1 / 2) 0 0 f := by
    rw [entropyProduction_def]
    simp_rw [mul_assoc]
    rw [integral_const_mul]
    exact mul_pos hA_pos hprod_pos
  have hrhs_le : -(1 - optConst (-1 / 2)) * collisionFreq (-1 / 2) 0 0 f *
      relBoltzmannEntropy f (ellipsoidalGaussian 0 f) ≤ 0 := by
    have h1m : 0 ≤ 1 - optConst (-1 / 2) :=
      (sub_pos.mpr (optConst_lt_one (by norm_num) (by norm_num))).le
    have hrel := relBoltzmannEntropy_ellipsoidalGaussian_zero_nonneg (.of_forall hf_nn) hf_int
      h2_int hflog_int hpos
    have hmul := mul_nonneg (mul_nonneg h1m hA_pos.le) hrel
    linarith
  exact ⟨f, hf_nn, hf_mass, hpos, hf_int, h2_int, hflog_int, hprod_int, hrhs_le, hD_pos⟩

end Witnesses

end Papers.arxiv_2104_14328

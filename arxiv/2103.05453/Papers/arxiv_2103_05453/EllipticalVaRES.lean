module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Patrick S. Hagan, Andrew Lesniewski,
   Georgios E. Skoufis, Diana E. Woodward, "Portfolio risk allocation through Shapley value",
   arXiv:2103.05453 (v1), https://arxiv.org/abs/2103.05453, DOI:
   https://doi.org/10.13140/RG.2.2.34681.80484. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Probability.Decision.RiskMeasure
public import PaperLib.Probability.Distributions.Elliptical
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.Moments.Variance

import PaperLib.Probability.GaussianTail.MillsRatio
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Probability.Distributions.Gaussian.Fernique
import TauCeti.Analysis.Matrix.Sqrt
import TauCeti.Probability.Distributions.Gaussian.Basic
import TauCeti.Probability.Distributions.Gaussian.Cdf
import TauCeti.Probability.Distributions.Gaussian.Quantile
import TauCeti.Probability.Quantile.Map

/-!
# Elliptical and Multivariate Gaussian Value-at-Risk and Expected Shortfall

This module formalizes the parametric elliptical and multivariate Gaussian Value-at-Risk (VaR) and
Expected Shortfall (ES) identities of Section 5.1 (Eqs. 44–47) in Hagan,
Lesniewski, Skoufis, and Woodward (2021), *Portfolio risk allocation through Shapley value*
(`arXiv:2103.05453v1`), under standard Lean axioms.

## Main declarations

1. **Gaussian quantile and Expected Shortfall formulas (Eqs. 46–47)**:
   - `valueAtRisk_gaussianReal_one_sub`, `valueAtRisk_gaussianReal`,
     `valueAtRisk_gaussianReal_sub`: reflection symmetry and affine location-scale formulas for
     Gaussian quantiles.
   - `integral_Ioi_mul_gaussianPDFReal`: upper-tail linear expectation
     `∫ u in Ioi z, u * φ(u) = φ(z)`.
   - `expectedShortfall_gaussianReal_zero_one`, `expectedShortfall_gaussianReal`: closed-form
     Gaussian Expected Shortfall identities `m + s * φ(Φ⁻¹(q)) / (1 - q)`.

2. **Elliptical mean, covariance, and linear VaR/ES formulas (Eqs. 44–45)**:
   - `integral_inner_sphericallySymmetric_eq_zero`, `isEllipticalWith_of_posSemidef_sqrt`,
     `integral_inner_isEllipticalWith`, `variance_inner_isEllipticalWith`,
     `variance_inner_isEllipticalWith_mul_inner`, `covariance_inner_isEllipticalWith`,
     `covariance_inner_isEllipticalWith_of_posSemidef_sqrt`: moment and covariance formulas
     `E[X] = m` and `Cov(X) = κ_n Σ` (`Σ = P Pᵀ` or `P = CFC.sqrt Σ` for `Σ.PosSemidef`).
   - `ellipticalVaRCoeff`, `ellipticalESCoeff`: distribution-only tail multipliers `A_q` and `B_q`,
     with direction invariance (`ellipticalVaRCoeff_eq_of_norm_one`,
     `ellipticalESCoeff_eq_of_norm_one`) and standard Gaussian specializations
     (`ellipticalVaRCoeff_stdGaussian`, `ellipticalESCoeff_stdGaussian`).
   - `rvValueAtRisk_inner_isEllipticalWith`, `neg_rvExpectedShortfall_neg_inner_isEllipticalWith`:
     exact linear standard-deviation laws for elliptical VaR and ES.

3. **Multivariate Gaussian specialization, `Fin 2` witness, and literal `μᵀ X` counterexample**:
   - `integral_inner_multivariateGaussian`, `variance_inner_multivariateGaussian`,
     `rvValueAtRisk_inner_multivariateGaussian`,
     `neg_rvExpectedShortfall_neg_inner_multivariateGaussian`: closed-form Gaussian VaR and ES.
   - `finTwo_gaussian_nondegenerate_witness`: concrete `Fin 2` non-degenerate witness with mean
     `(1, 0)` and covariance `diag(4, 1)`.
   - `literal_mean_dot_rv_ne_ae_vaR`, `literal_mean_dot_rv_ne_ae_es`: Lean counterexample
     showing that the literal expression `μᵀ X - A_q σ(X)` in `main.tex:679, 683` is a
     non-constant random variable whenever `μ ≠ 0` and `Σ = I`, hence cannot almost surely equal
     the deterministic risk numbers `VaR_q` or `ES_q`.
-/

public section

noncomputable section

open MeasureTheory Filter Matrix Set
open scoped NNReal ProbabilityTheory InnerProductSpace Topology MatrixOrder

namespace Papers.arxiv_2103_05453

/-! ### 1. Gaussian VaR and ES formulas (Eqs. 46–47) -/

section GaussianVaRES

/-- Complementary-level symmetry of the standard Gaussian quantile:
`VaR_{1 - q}(N(0, 1)) = -VaR_q(N(0, 1))` for `q ∈ (0, 1)`. -/
theorem valueAtRisk_gaussianReal_one_sub {q : ℝ} (hq : q ∈ Set.Ioo (0 : ℝ) 1) :
    ProbabilityTheory.valueAtRisk (ProbabilityTheory.gaussianReal 0 1) (1 - q) =
      -ProbabilityTheory.valueAtRisk (ProbabilityTheory.gaussianReal 0 1) q := by
  have hq' : 1 - q ∈ Set.Ioo (0 : ℝ) 1 := ⟨sub_pos.mpr hq.2, sub_lt_self 1 hq.1⟩
  rw [ProbabilityTheory.valueAtRisk_apply, ProbabilityTheory.valueAtRisk_apply,
    TauCeti.Probability.quantile_gaussianReal_zero_one hq',
    TauCeti.Probability.quantile_gaussianReal_zero_one hq]
  have harg : 2 * (1 - q) - 1 = -(2 * q - 1) := by ring
  rw [harg, Real.erfInv_neg]
  ring

/-- Location-scale identity for the Gaussian quantile at level `q ∈ (0, 1)` and standard deviation
`s ≥ 0`: `VaR_q(N(m, s²)) = m + s * VaR_q(N(0, 1))` (`main.tex:679`, Eq. 46). -/
theorem valueAtRisk_gaussianReal {m s q : ℝ} (hs : 0 ≤ s) (hq : q ∈ Set.Ioo (0 : ℝ) 1) :
    ProbabilityTheory.valueAtRisk
        (ProbabilityTheory.gaussianReal m (Real.toNNReal (s ^ 2))) q =
      m + s * ProbabilityTheory.valueAtRisk (ProbabilityTheory.gaussianReal 0 1) q := by
  rw [ProbabilityTheory.valueAtRisk_apply, ProbabilityTheory.valueAtRisk_apply,
    TauCeti.Probability.quantile_gaussianReal_eq_add_mul m (Real.toNNReal (s ^ 2)) hq,
    Real.coe_toNNReal _ (sq_nonneg s), Real.sqrt_sq hs]

/-- Complementary-level location-scale identity for the Gaussian quantile (`main.tex:679`,
Eq. 46): `VaR_{1 - q}(N(m, s²)) = m - s * VaR_q(N(0, 1))` for `s ≥ 0`, `q ∈ (0, 1)`. -/
theorem valueAtRisk_gaussianReal_sub {m s q : ℝ} (hs : 0 ≤ s)
    (hq : q ∈ Set.Ioo (0 : ℝ) 1) :
    ProbabilityTheory.valueAtRisk
        (ProbabilityTheory.gaussianReal m (Real.toNNReal (s ^ 2))) (1 - q) =
      m - s * ProbabilityTheory.valueAtRisk (ProbabilityTheory.gaussianReal 0 1) q := by
  have hq' : 1 - q ∈ Set.Ioo (0 : ℝ) 1 := ⟨sub_pos.mpr hq.2, sub_lt_self 1 hq.1⟩
  rw [valueAtRisk_gaussianReal hs hq', valueAtRisk_gaussianReal_one_sub hq]
  ring

private lemma hasDerivAt_neg_gaussianPDFReal_zero_one (x : ℝ) :
    HasDerivAt (fun u ↦ -ProbabilityTheory.gaussianPDFReal 0 1 u)
      (x * ProbabilityTheory.gaussianPDFReal 0 1 x) x := by
  refine (TauCeti.Probability.hasDerivAt_gaussianPDFReal 0 1 x).neg.congr_deriv ?_
  simp

private lemma tendsto_neg_gaussianPDFReal_zero_one_atTop :
    Tendsto (fun u ↦ -ProbabilityTheory.gaussianPDFReal 0 1 u) atTop (𝓝 0) := by
  have hmul : Tendsto (fun u : ℝ ↦ u * ProbabilityTheory.gaussianPDFReal 0 1 u) atTop (𝓝 0) :=
    TauCeti.Probability.tendsto_mul_gaussianPDFReal_zero_one_cocompact.mono_left
      atTop_le_cocompact
  have hpdf : Tendsto (ProbabilityTheory.gaussianPDFReal 0 1) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hmul
      (Eventually.of_forall fun u ↦ ProbabilityTheory.gaussianPDFReal_nonneg 0 1 u) ?_
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with u hu
    simpa using mul_le_mul_of_nonneg_right hu (ProbabilityTheory.gaussianPDFReal_nonneg 0 1 u)
  simpa using hpdf.neg

private lemma integrable_mul_gaussianPDFReal_zero_one :
    Integrable (fun u : ℝ ↦ u * ProbabilityTheory.gaussianPDFReal 0 1 u) :=
  ((TauCeti.Probability.integrable_gaussianReal_iff_integrable_gaussianPDFReal_smul
    (μ := 0) one_ne_zero).mp ((ProbabilityTheory.memLp_id_gaussianReal 1).integrable le_rfl)).congr
    (Eventually.of_forall fun u ↦ by simp [smul_eq_mul, mul_comm])

/-- Upper-tail linear expectation identity for the standard Gaussian density (`main.tex:683–685`):
`∫ u in Ioi z, u * φ(u) = φ(z)`. -/
theorem integral_Ioi_mul_gaussianPDFReal (z : ℝ) :
    ∫ u in Set.Ioi z, u * ProbabilityTheory.gaussianPDFReal 0 1 u =
      ProbabilityTheory.gaussianPDFReal 0 1 z := by
  rw [integral_Ioi_of_hasDerivAt_of_tendsto'
    (fun x _ ↦ hasDerivAt_neg_gaussianPDFReal_zero_one x)
    integrable_mul_gaussianPDFReal_zero_one.integrableOn
    tendsto_neg_gaussianPDFReal_zero_one_atTop]
  ring

/-- **Standard Gaussian Expected Shortfall formula** (`main.tex:683`, Eq. 47): for `q ∈ (0, 1)`,
`expectedShortfall (gaussianReal 0 1) q = φ(VaR_q(N(0, 1))) / (1 - q)`. -/
theorem expectedShortfall_gaussianReal_zero_one {q : ℝ} (hq : q ∈ Set.Ioo (0 : ℝ) 1) :
    ProbabilityTheory.expectedShortfall (ProbabilityTheory.gaussianReal 0 1) q =
      ProbabilityTheory.gaussianPDFReal 0 1
          (ProbabilityTheory.valueAtRisk (ProbabilityTheory.gaussianReal 0 1) q) /
        (1 - q) := by
  let μ : Measure ℝ := ProbabilityTheory.gaussianReal 0 1
  let z : ℝ := μ.quantile q
  have hcont : Continuous (ProbabilityTheory.cdf μ) := continuous_iff_continuousAt.mpr fun x ↦
    (TauCeti.Probability.hasDerivAt_cdf_gaussianReal 0 one_ne_zero x).continuousAt
  have hcdf_z : ProbabilityTheory.cdf μ z = q := Measure.cdf_quantile μ hcont hq.1 hq.2
  have hset : Set.Ioo q 1 = μ.quantile ⁻¹' Set.Ioi z ∩ Set.Ioo (0 : ℝ) 1 := by
    ext u
    simp only [Set.mem_Ioo, Set.mem_inter_iff, Set.mem_preimage, Set.mem_Ioi]
    constructor
    · rintro ⟨hqu, hu1⟩
      have hu0 : 0 < u := hq.1.trans hqu
      refine ⟨?_, hu0, hu1⟩
      rw [← not_le, Measure.quantile_le_iff μ hu0 hu1, hcdf_z, not_le]
      exact hqu
    · rintro ⟨hzu, hu0, hu1⟩
      rw [← not_le, Measure.quantile_le_iff μ hu0 hu1, hcdf_z, not_le] at hzu
      exact ⟨hzu, hu1⟩
  have hid_aesm : AEStronglyMeasurable (fun x : ℝ ↦ x) μ :=
    aestronglyMeasurable_id
  have hq_meas : AEMeasurable μ.quantile (volume.restrict (Set.Ioo (0 : ℝ) 1)) :=
    (Measure.measurable_quantile μ).aemeasurable
  have hint_tail :
      ∫ u in Set.Ioo q 1, μ.quantile u = ∫ x in Set.Ioi z, x ∂μ := by
    have hmap :
        ∫ x in Set.Ioi z, x ∂((volume.restrict (Set.Ioo (0 : ℝ) 1)).map μ.quantile) =
          ∫ u in μ.quantile ⁻¹' Set.Ioi z, μ.quantile u
            ∂(volume.restrict (Set.Ioo (0 : ℝ) 1)) :=
      setIntegral_map measurableSet_Ioi
        (by rw [Measure.map_quantile_volume_Ioo μ]; exact hid_aesm) hq_meas
    rw [Measure.map_quantile_volume_Ioo μ,
      Measure.restrict_restrict (measurableSet_Ioi.preimage (Measure.measurable_quantile μ)),
      ← hset] at hmap
    exact hmap.symm
  have hint_pdf :
      ∫ x in Set.Ioi z, x ∂μ =
        ∫ x in Set.Ioi z, x * ProbabilityTheory.gaussianPDFReal 0 1 x := by
    rw [← integral_indicator measurableSet_Ioi,
      ProbabilityTheory.integral_gaussianReal_eq_integral_smul one_ne_zero,
      ← integral_indicator measurableSet_Ioi]
    congr 1
    ext x
    by_cases hx : x ∈ Set.Ioi z
    · simp [hx, smul_eq_mul, mul_comm]
    · simp [hx]
  rw [ProbabilityTheory.expectedShortfall_apply, ProbabilityTheory.valueAtRisk_apply]
  change (1 - q)⁻¹ * ∫ u in Set.Ioo q 1, μ.quantile u =
    ProbabilityTheory.gaussianPDFReal 0 1 z / (1 - q)
  rw [hint_tail, hint_pdf, integral_Ioi_mul_gaussianPDFReal z, div_eq_inv_mul]

private lemma expectedShortfall_of_quantile_eq_add_mul {ν ρ : Measure ℝ}
    [IsProbabilityMeasure ρ] (hρ : Integrable id ρ) {a b q : ℝ}
    (hq : q ∈ Set.Ioo (0 : ℝ) 1)
    (hquant : ∀ u ∈ Set.Ioo q 1, ν.quantile u = a + b * ρ.quantile u) :
    ProbabilityTheory.expectedShortfall ν q =
      a + b * ProbabilityTheory.expectedShortfall ρ q := by
  have h1q_pos : 0 < 1 - q := sub_pos.mpr hq.2
  have hq_int : IntegrableOn ρ.quantile (Set.Ioo q 1) :=
    ((Measure.integrableOn_quantile_iff ρ).mpr hρ).mono_set (Set.Ioo_subset_Ioo hq.1.le le_rfl)
  have hc_int : IntegrableOn (fun _ : ℝ ↦ a) (Set.Ioo q 1) :=
    integrableOn_const (by simp)
  have hint :
      ∫ u in Set.Ioo q 1, ν.quantile u =
        (1 - q) * a + b * ∫ u in Set.Ioo q 1, ρ.quantile u := by
    rw [setIntegral_congr_fun measurableSet_Ioo hquant,
      integral_add hc_int (hq_int.const_mul b), setIntegral_const, Measure.real,
      Real.volume_Ioo, ENNReal.toReal_ofReal h1q_pos.le, smul_eq_mul, integral_const_mul]
  rw [ProbabilityTheory.expectedShortfall_apply, ProbabilityTheory.expectedShortfall_apply, hint,
    mul_add, mul_left_comm, ← mul_assoc, mul_inv_cancel₀ h1q_pos.ne', one_mul]
  ring

/-- **Location-scale Gaussian Expected Shortfall formula** (`main.tex:683`, Eq. 47): for
`s ≥ 0` and `q ∈ (0, 1)`, `expectedShortfall (gaussianReal m (Real.toNNReal (s ^ 2))) q` equals
`m + s * φ(VaR_q(N(0, 1))) / (1 - q)`. -/
theorem expectedShortfall_gaussianReal {m s q : ℝ} (hs : 0 ≤ s)
    (hq : q ∈ Set.Ioo (0 : ℝ) 1) :
    ProbabilityTheory.expectedShortfall
        (ProbabilityTheory.gaussianReal m (Real.toNNReal (s ^ 2))) q =
      m + s * (ProbabilityTheory.gaussianPDFReal 0 1
          (ProbabilityTheory.valueAtRisk (ProbabilityTheory.gaussianReal 0 1) q) /
        (1 - q)) := by
  have hquant : ∀ u ∈ Set.Ioo q 1,
      (ProbabilityTheory.gaussianReal m (Real.toNNReal (s ^ 2))).quantile u =
        m + s * (ProbabilityTheory.gaussianReal 0 1).quantile u := by
    intro u hu
    have hu' : u ∈ Set.Ioo (0 : ℝ) 1 := ⟨hq.1.trans hu.1, hu.2⟩
    rw [TauCeti.Probability.quantile_gaussianReal_eq_add_mul m (Real.toNNReal (s ^ 2)) hu',
      Real.coe_toNNReal _ (sq_nonneg s), Real.sqrt_sq hs]
  have hid : Integrable id (ProbabilityTheory.gaussianReal 0 1) :=
    (ProbabilityTheory.memLp_id_gaussianReal 1).integrable le_rfl
  rw [expectedShortfall_of_quantile_eq_add_mul hid hq hquant,
    expectedShortfall_gaussianReal_zero_one hq]

end GaussianVaRES

/-! ### 2. General Elliptical VaR and ES formulas on `IsEllipticalWith` (Eqs. 44–45) -/

section EllipticalVaRES

/-- Every spherically symmetric Borel measure on a real inner product space has zero mean
along every linear functional `z ↦ ⟪v, z⟫_ℝ`. -/
theorem integral_inner_sphericallySymmetric_eq_zero {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E] {Q : Measure E}
    (hQ : ProbabilityTheory.IsSphericallySymmetric Q) (v : E) :
    ∫ z, ⟪v, z⟫_ℝ ∂Q = 0 := by
  have hneg : ∫ z, ⟪v, z⟫_ℝ ∂Q = -(∫ z, ⟪v, z⟫_ℝ ∂Q) := by
    calc
      ∫ z, ⟪v, z⟫_ℝ ∂Q = ∫ z, ⟪v, z⟫_ℝ ∂(Q.map (fun z : E ↦ -z)) := by
          rw [hQ.map_neg_eq_self]
      _ = ∫ z, ⟪v, -z⟫_ℝ ∂Q :=
          integral_map measurable_neg.aemeasurable (by fun_prop)
      _ = ∫ z, -⟪v, z⟫_ℝ ∂Q := by
          simp only [inner_neg_right]
      _ = -(∫ z, ⟪v, z⟫_ℝ ∂Q) := integral_neg _
  linarith

section EllipticalMoments

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- An elliptical measure `μ` with `IsEllipticalWith m P Q μ` and a probability generator `Q`
is a probability measure. -/
theorem isProbabilityMeasure_of_isEllipticalWith
    {m : EuclideanSpace ℝ ι} {P : Matrix ι ι ℝ}
    {Q μ : Measure (EuclideanSpace ℝ ι)} [IsProbabilityMeasure Q]
    (hμ : ProbabilityTheory.IsEllipticalWith m P Q μ) :
    IsProbabilityMeasure μ := by
  rw [hμ.2]
  exact (Measure.isProbabilityMeasure_map_iff
    (ProbabilityTheory.measurable_ellipticalTransform m P).aemeasurable).mpr inferInstance

omit [DecidableEq ι] in
private lemma memLp_inner_of_isSphericallySymmetric
    {Q : Measure (EuclideanSpace ℝ ι)} (hQ : ProbabilityTheory.IsSphericallySymmetric Q)
    {e : EuclideanSpace ℝ ι} (he : ‖e‖ = 1)
    (hQe : MemLp (fun z ↦ ⟪e, z⟫_ℝ) 2 Q) (v : EuclideanSpace ℝ ι) :
    MemLp (fun z ↦ ⟪v, z⟫_ℝ) 2 Q := by
  have hid_e : MemLp id 2 (Q.map (fun z ↦ ⟪e, z⟫_ℝ)) :=
    (memLp_map_measure_iff aestronglyMeasurable_id (by fun_prop)).mpr hQe
  have hid_v : MemLp id 2 (Q.map (fun z ↦ ⟪v, z⟫_ℝ)) := by
    rw [hQ.map_inner_eq he v]
    exact (memLp_map_measure_iff aestronglyMeasurable_id
      (measurable_const_mul ‖v‖).aemeasurable).mpr (hid_e.const_mul ‖v‖)
  exact (memLp_map_measure_iff aestronglyMeasurable_id (by fun_prop)).mp hid_v

private lemma inner_ellipticalTransform_eq (m w z : EuclideanSpace ℝ ι) (P : Matrix ι ι ℝ) :
    ⟪w, ProbabilityTheory.ellipticalTransform m P z⟫_ℝ =
      ⟪Pᵀ.toEuclideanLin w, z⟫_ℝ + ⟪w, m⟫_ℝ := by
  rw [ProbabilityTheory.ellipticalTransform_apply, inner_add_right]
  congr 1
  symm
  rw [← Matrix.conjTranspose_eq_transpose_of_trivial P,
    Matrix.toEuclideanLin_conjTranspose_eq_adjoint, LinearMap.adjoint_inner_left]

/-- **Mean identity for elliptical distributions** (`main.tex:667`, `E(X) = μ`): for
`IsEllipticalWith m P Q μ` with second-moment generator `Q`, `E[⟪w, Y⟫] = ⟪w, m⟫`. -/
theorem integral_inner_isEllipticalWith
    {m w : EuclideanSpace ℝ ι} {P : Matrix ι ι ℝ}
    {Q μ : Measure (EuclideanSpace ℝ ι)} [IsProbabilityMeasure Q]
    (hμ : ProbabilityTheory.IsEllipticalWith m P Q μ)
    {e : EuclideanSpace ℝ ι} (he : ‖e‖ = 1)
    (hQe : MemLp (fun z ↦ ⟪e, z⟫_ℝ) 2 Q) :
    ∫ y, ⟪w, y⟫_ℝ ∂μ = ⟪w, m⟫_ℝ := by
  have hmeas : AEMeasurable (ProbabilityTheory.ellipticalTransform m P) Q :=
    (ProbabilityTheory.measurable_ellipticalTransform m P).aemeasurable
  have hlin_int : Integrable (fun z ↦ ⟪Pᵀ.toEuclideanLin w, z⟫_ℝ) Q :=
    (memLp_inner_of_isSphericallySymmetric hμ.1 he hQe (Pᵀ.toEuclideanLin w)).integrable
      one_le_two
  rw [hμ.2, integral_map hmeas (by fun_prop)]
  have hsplit :
      (∫ z, ⟪w, ProbabilityTheory.ellipticalTransform m P z⟫_ℝ ∂Q) =
        (∫ z, ⟪Pᵀ.toEuclideanLin w, z⟫_ℝ ∂Q) + ∫ z, ⟪w, m⟫_ℝ ∂Q := by
    simp_rw [inner_ellipticalTransform_eq]
    exact integral_add hlin_int (integrable_const _)
  rw [hsplit, integral_inner_sphericallySymmetric_eq_zero hμ.1, zero_add, integral_const,
    probReal_univ, one_smul]

/-- **Directional variance scaling for elliptical distributions** (`main.tex:667`):
`Var[⟪w, Y⟫; μ] = ‖Pᵀ w‖² * Var[⟪e, Z⟫; Q]`. -/
theorem variance_inner_isEllipticalWith
    {m w : EuclideanSpace ℝ ι} {P : Matrix ι ι ℝ}
    {Q μ : Measure (EuclideanSpace ℝ ι)} [IsProbabilityMeasure Q]
    (hμ : ProbabilityTheory.IsEllipticalWith m P Q μ)
    {e : EuclideanSpace ℝ ι} (he : ‖e‖ = 1) :
    Var[fun y ↦ ⟪w, y⟫_ℝ; μ] =
      ‖Pᵀ.toEuclideanLin w‖ ^ 2 * Var[fun z ↦ ⟪e, z⟫_ℝ; Q] := by
  have hprob_e : IsProbabilityMeasure (Q.map (fun z ↦ ⟪e, z⟫_ℝ)) :=
    (Measure.isProbabilityMeasure_map_iff
      (by fun_prop : AEMeasurable (fun z : EuclideanSpace ℝ ι ↦ ⟪e, z⟫_ℝ) Q)).mpr inferInstance
  have hlaw : μ.map (fun y ↦ ⟪w, y⟫_ℝ) =
      (Q.map (fun z ↦ ⟪e, z⟫_ℝ)).map (fun t ↦ ‖Pᵀ.toEuclideanLin w‖ * t + ⟪w, m⟫_ℝ) := by
    rw [hμ.2]
    exact hμ.1.map_inner_ellipticalTransform m P he w
  rw [← ProbabilityTheory.variance_id_map (by fun_prop), hlaw,
    ProbabilityTheory.variance_map (by fun_prop) (by fun_prop)]
  change Var[fun t ↦ ‖Pᵀ.toEuclideanLin w‖ * t + ⟪w, m⟫_ℝ; Q.map (fun z ↦ ⟪e, z⟫_ℝ)] = _
  rw [ProbabilityTheory.variance_add_const (by fun_prop),
    ProbabilityTheory.variance_const_mul,
    show (fun t : ℝ ↦ t) = id from rfl, ProbabilityTheory.variance_id_map (by fun_prop)]

private lemma norm_sq_transpose_toEuclideanLin (P : Matrix ι ι ℝ) (w : EuclideanSpace ℝ ι) :
    ‖Pᵀ.toEuclideanLin w‖ ^ 2 = ⟪w, (P * Pᵀ).toEuclideanLin w⟫_ℝ := by
  rw [← real_inner_self_eq_norm_sq, ← Matrix.conjTranspose_eq_transpose_of_trivial P,
    Matrix.toEuclideanLin_conjTranspose_eq_adjoint, LinearMap.adjoint_inner_left,
    ← Matrix.toEuclideanLin_conjTranspose_eq_adjoint P,
    ← Matrix.coe_toEuclideanCLM_eq_toEuclideanLin P,
    ← Matrix.coe_toEuclideanCLM_eq_toEuclideanLin Pᴴ,
    ← Matrix.coe_toEuclideanCLM_eq_toEuclideanLin (P * Pᴴ), map_mul,
    ContinuousLinearMap.toLinearMap_mul, mul_apply_eq_comp,
    Matrix.conjTranspose_eq_transpose_of_trivial]

/-- **Elliptical dispersion quadratic form variance** (`main.tex:667`, `Cov(X) = κ_n Σ` with
`Σ = P Pᵀ`): `Var[⟪w, Y⟫; μ] = Var[⟪e, Z⟫; Q] * ⟪w, (P * Pᵀ) w⟫`. -/
theorem variance_inner_isEllipticalWith_mul_inner
    {m w : EuclideanSpace ℝ ι} {P : Matrix ι ι ℝ}
    {Q μ : Measure (EuclideanSpace ℝ ι)} [IsProbabilityMeasure Q]
    (hμ : ProbabilityTheory.IsEllipticalWith m P Q μ)
    {e : EuclideanSpace ℝ ι} (he : ‖e‖ = 1) :
    Var[fun y ↦ ⟪w, y⟫_ℝ; μ] =
      Var[fun z ↦ ⟪e, z⟫_ℝ; Q] * ⟪w, (P * Pᵀ).toEuclideanLin w⟫_ℝ := by
  rw [variance_inner_isEllipticalWith hμ he, norm_sq_transpose_toEuclideanLin, mul_comm]

private lemma memLp_inner_isEllipticalWith
    {m : EuclideanSpace ℝ ι} {P : Matrix ι ι ℝ}
    {Q μ : Measure (EuclideanSpace ℝ ι)} [IsProbabilityMeasure Q]
    (hμ : ProbabilityTheory.IsEllipticalWith m P Q μ)
    {e : EuclideanSpace ℝ ι} (he : ‖e‖ = 1)
    (hQe : MemLp (fun z ↦ ⟪e, z⟫_ℝ) 2 Q) (w : EuclideanSpace ℝ ι) :
    MemLp (fun y ↦ ⟪w, y⟫_ℝ) 2 μ := by
  have hmem_z : MemLp (fun z ↦ ⟪Pᵀ.toEuclideanLin w, z⟫_ℝ + ⟪w, m⟫_ℝ) 2 Q :=
    (memLp_inner_of_isSphericallySymmetric hμ.1 he hQe (Pᵀ.toEuclideanLin w)).add
      (memLp_const ⟪w, m⟫_ℝ)
  rw [hμ.2]
  refine (memLp_map_measure_iff (by fun_prop)
    (ProbabilityTheory.measurable_ellipticalTransform m P).aemeasurable).mpr ?_
  simpa only [Function.comp_def, inner_ellipticalTransform_eq] using hmem_z

/-- **Covariance matrix proportionality for elliptical distributions** (`main.tex:667`,
`Cov(X) = κ_n Σ` with `Σ = P Pᵀ`): for any vectors `u, v`,
`cov[⟪u, Y⟫, ⟪v, Y⟫; μ] = Var[⟪e, Z⟫; Q] * ⟪u, (P * Pᵀ) v⟫`. -/
theorem covariance_inner_isEllipticalWith
    {m u v : EuclideanSpace ℝ ι} {P : Matrix ι ι ℝ}
    {Q μ : Measure (EuclideanSpace ℝ ι)} [IsProbabilityMeasure Q]
    (hμ : ProbabilityTheory.IsEllipticalWith m P Q μ)
    {e : EuclideanSpace ℝ ι} (he : ‖e‖ = 1)
    (hQe : MemLp (fun z ↦ ⟪e, z⟫_ℝ) 2 Q) :
    cov[fun y ↦ ⟪u, y⟫_ℝ, fun y ↦ ⟪v, y⟫_ℝ; μ] =
      Var[fun z ↦ ⟪e, z⟫_ℝ; Q] * ⟪u, (P * Pᵀ).toEuclideanLin v⟫_ℝ := by
  let _ := isProbabilityMeasure_of_isEllipticalWith hμ
  have hu := memLp_inner_isEllipticalWith hμ he hQe u
  have hv := memLp_inner_isEllipticalWith hμ he hQe v
  have huv_fun : (fun y ↦ ⟪u, y⟫_ℝ) + (fun y ↦ ⟪v, y⟫_ℝ) = fun y ↦ ⟪u + v, y⟫_ℝ := by
    ext y
    exact (inner_add_left u v y).symm
  have hvar := ProbabilityTheory.variance_add hu hv
  rw [huv_fun, variance_inner_isEllipticalWith_mul_inner hμ he,
    variance_inner_isEllipticalWith_mul_inner hμ he,
    variance_inner_isEllipticalWith_mul_inner hμ he] at hvar
  have hbilin : ⟪u + v, (P * Pᵀ).toEuclideanLin (u + v)⟫_ℝ =
      ⟪u, (P * Pᵀ).toEuclideanLin u⟫_ℝ + 2 * ⟪u, (P * Pᵀ).toEuclideanLin v⟫_ℝ +
        ⟪v, (P * Pᵀ).toEuclideanLin v⟫_ℝ := by
    have hsym : ⟪v, (P * Pᵀ).toEuclideanLin u⟫_ℝ = ⟪u, (P * Pᵀ).toEuclideanLin v⟫_ℝ := by
      have hH : (P * Pᵀ)ᴴ = P * Pᵀ := by
        simp [Matrix.conjTranspose_eq_transpose_of_trivial]
      conv_lhs =>
        rw [← hH, Matrix.toEuclideanLin_conjTranspose_eq_adjoint, LinearMap.adjoint_inner_right,
          real_inner_comm]
    simp only [map_add, inner_add_left, inner_add_right, hsym]
    ring
  rw [hbilin] at hvar
  linarith

/-- Every positive-semidefinite dispersion matrix `S` (`Σ` in `main.tex:667`) determines an
elliptical representation
`IsEllipticalWith m (CFC.sqrt S) Q (Q.map (ellipticalTransform m (CFC.sqrt S)))`
for any spherically symmetric generator `Q`, with `CFC.sqrt S * (CFC.sqrt S)ᵀ = S`. -/
theorem isEllipticalWith_of_posSemidef_sqrt
    {m : EuclideanSpace ℝ ι} {S : Matrix ι ι ℝ} (hS : S.PosSemidef)
    {Q : Measure (EuclideanSpace ℝ ι)} (hQ : ProbabilityTheory.IsSphericallySymmetric Q) :
    ProbabilityTheory.IsEllipticalWith m (CFC.sqrt S) Q
      (Q.map (ProbabilityTheory.ellipticalTransform m (CFC.sqrt S))) ∧
      CFC.sqrt S * (CFC.sqrt S)ᵀ = S :=
  ⟨⟨hQ, rfl⟩, hS.sqrt_mul_transpose_sqrt⟩

/-- **Elliptical dispersion covariance formula** (`main.tex:667`, `Cov(X) = κ_n Σ`): for a
positive-semidefinite dispersion matrix `S` and `IsEllipticalWith m (CFC.sqrt S) Q μ`,
`cov[⟪u, Y⟫, ⟪v, Y⟫; μ] = Var[⟪e, Z⟫; Q] * ⟪u, S v⟫`. -/
theorem covariance_inner_isEllipticalWith_of_posSemidef_sqrt
    {m u v : EuclideanSpace ℝ ι} {S : Matrix ι ι ℝ} (hS : S.PosSemidef)
    {Q μ : Measure (EuclideanSpace ℝ ι)} [IsProbabilityMeasure Q]
    (hμ : ProbabilityTheory.IsEllipticalWith m (CFC.sqrt S) Q μ)
    {e : EuclideanSpace ℝ ι} (he : ‖e‖ = 1)
    (hQe : MemLp (fun z ↦ ⟪e, z⟫_ℝ) 2 Q) :
    cov[fun y ↦ ⟪u, y⟫_ℝ, fun y ↦ ⟪v, y⟫_ℝ; μ] =
      Var[fun z ↦ ⟪e, z⟫_ℝ; Q] * ⟪u, S.toEuclideanLin v⟫_ℝ := by
  rw [covariance_inner_isEllipticalWith hμ he hQe, hS.sqrt_mul_transpose_sqrt]

end EllipticalMoments

section EllipticalRiskFormulas

variable {ι : Type*} [Fintype ι]

/-- Universal elliptical Value-at-Risk multiplier `A_q` (`main.tex:671`, Eq. 44), depending only
on the spherical generator `Q` (via unit projection `e`) and confidence level `q`:
`A_q = -VaR_{1 - q}(⟪e, Z⟫) / √Var[⟪e, Z⟫; Q]`. -/
def ellipticalVaRCoeff (Q : Measure (EuclideanSpace ℝ ι)) (e : EuclideanSpace ℝ ι)
    (q : ℝ) : ℝ :=
  -ProbabilityTheory.valueAtRisk (Q.map (fun z ↦ ⟪e, z⟫_ℝ)) (1 - q) /
    √(ProbabilityTheory.variance (fun z ↦ ⟪e, z⟫_ℝ) Q)

/-- Definitional equality for `ellipticalVaRCoeff`. -/
theorem ellipticalVaRCoeff_def (Q : Measure (EuclideanSpace ℝ ι)) (e : EuclideanSpace ℝ ι) :
    ellipticalVaRCoeff Q e = fun q ↦
      -ProbabilityTheory.valueAtRisk (Q.map (fun z ↦ ⟪e, z⟫_ℝ)) (1 - q) /
        √(ProbabilityTheory.variance (fun z ↦ ⟪e, z⟫_ℝ) Q) := by
  ext q
  rw [ellipticalVaRCoeff.eq_def]

/-- Pointwise evaluation of `ellipticalVaRCoeff`. -/
@[simp, grind =]
theorem ellipticalVaRCoeff_apply (Q : Measure (EuclideanSpace ℝ ι)) (e : EuclideanSpace ℝ ι)
    (q : ℝ) :
    ellipticalVaRCoeff Q e q =
      -ProbabilityTheory.valueAtRisk (Q.map (fun z ↦ ⟪e, z⟫_ℝ)) (1 - q) /
        √(ProbabilityTheory.variance (fun z ↦ ⟪e, z⟫_ℝ) Q) := by
  rw [ellipticalVaRCoeff.eq_def]

/-- Universal elliptical Expected Shortfall multiplier `B_q` (`main.tex:675`, Eq. 45), depending
only on the spherical generator `Q` (via unit projection `e`) and confidence level `q`:
`B_q = ES_q(⟪e, Z⟫) / √Var[⟪e, Z⟫; Q]`. -/
def ellipticalESCoeff (Q : Measure (EuclideanSpace ℝ ι)) (e : EuclideanSpace ℝ ι)
    (q : ℝ) : ℝ :=
  ProbabilityTheory.expectedShortfall (Q.map (fun z ↦ ⟪e, z⟫_ℝ)) q /
    √(ProbabilityTheory.variance (fun z ↦ ⟪e, z⟫_ℝ) Q)

/-- Definitional equality for `ellipticalESCoeff`. -/
theorem ellipticalESCoeff_def (Q : Measure (EuclideanSpace ℝ ι)) (e : EuclideanSpace ℝ ι) :
    ellipticalESCoeff Q e = fun q ↦
      ProbabilityTheory.expectedShortfall (Q.map (fun z ↦ ⟪e, z⟫_ℝ)) q /
        √(ProbabilityTheory.variance (fun z ↦ ⟪e, z⟫_ℝ) Q) := by
  ext q
  rw [ellipticalESCoeff.eq_def]

/-- Pointwise evaluation of `ellipticalESCoeff`. -/
@[simp, grind =]
theorem ellipticalESCoeff_apply (Q : Measure (EuclideanSpace ℝ ι)) (e : EuclideanSpace ℝ ι)
    (q : ℝ) :
    ellipticalESCoeff Q e q =
      ProbabilityTheory.expectedShortfall (Q.map (fun z ↦ ⟪e, z⟫_ℝ)) q /
        √(ProbabilityTheory.variance (fun z ↦ ⟪e, z⟫_ℝ) Q) := by
  rw [ellipticalESCoeff.eq_def]

private lemma map_inner_eq_of_norm_one
    {Q : Measure (EuclideanSpace ℝ ι)} (hQ : ProbabilityTheory.IsSphericallySymmetric Q)
    {e₁ e₂ : EuclideanSpace ℝ ι} (he₁ : ‖e₁‖ = 1) (he₂ : ‖e₂‖ = 1) :
    Q.map (fun z ↦ ⟪e₂, z⟫_ℝ) = Q.map (fun z ↦ ⟪e₁, z⟫_ℝ) := by
  rw [hQ.map_inner_eq he₁ e₂, he₂]
  simp only [one_mul, Measure.map_id']

/-- Direction invariance of the elliptical Value-at-Risk multiplier `A_q` (`main.tex:671`):
for any spherically symmetric measure `Q` and unit vectors `e₁, e₂`,
`ellipticalVaRCoeff Q e₁ q = ellipticalVaRCoeff Q e₂ q`. -/
theorem ellipticalVaRCoeff_eq_of_norm_one
    {Q : Measure (EuclideanSpace ℝ ι)}
    (hQ : ProbabilityTheory.IsSphericallySymmetric Q)
    {e₁ e₂ : EuclideanSpace ℝ ι} (he₁ : ‖e₁‖ = 1) (he₂ : ‖e₂‖ = 1) (q : ℝ) :
    ellipticalVaRCoeff Q e₁ q = ellipticalVaRCoeff Q e₂ q := by
  have hmap := map_inner_eq_of_norm_one hQ he₁ he₂
  have hvar : Var[fun z ↦ ⟪e₂, z⟫_ℝ; Q] = Var[fun z ↦ ⟪e₁, z⟫_ℝ; Q] := by
    rw [← ProbabilityTheory.variance_id_map (by fun_prop), hmap,
      ProbabilityTheory.variance_id_map (by fun_prop)]
  rw [ellipticalVaRCoeff_apply, ellipticalVaRCoeff_apply, hmap, hvar]

/-- Direction invariance of the elliptical Expected Shortfall multiplier `B_q` (`main.tex:675`):
for any spherically symmetric measure `Q` and unit vectors `e₁, e₂`,
`ellipticalESCoeff Q e₁ q = ellipticalESCoeff Q e₂ q`. -/
theorem ellipticalESCoeff_eq_of_norm_one
    {Q : Measure (EuclideanSpace ℝ ι)}
    (hQ : ProbabilityTheory.IsSphericallySymmetric Q)
    {e₁ e₂ : EuclideanSpace ℝ ι} (he₁ : ‖e₁‖ = 1) (he₂ : ‖e₂‖ = 1) (q : ℝ) :
    ellipticalESCoeff Q e₁ q = ellipticalESCoeff Q e₂ q := by
  have hmap := map_inner_eq_of_norm_one hQ he₁ he₂
  have hvar : Var[fun z ↦ ⟪e₂, z⟫_ℝ; Q] = Var[fun z ↦ ⟪e₁, z⟫_ℝ; Q] := by
    rw [← ProbabilityTheory.variance_id_map (by fun_prop), hmap,
      ProbabilityTheory.variance_id_map (by fun_prop)]
  rw [ellipticalESCoeff_apply, ellipticalESCoeff_apply, hmap, hvar]

private lemma stdGaussian_map_inner
    {e : EuclideanSpace ℝ ι} (he : ‖e‖ = 1) :
    (ProbabilityTheory.stdGaussian (EuclideanSpace ℝ ι)).map (fun z ↦ ⟪e, z⟫_ℝ) =
      ProbabilityTheory.gaussianReal 0 1 := by
  classical
  rw [← ProbabilityTheory.multivariateGaussian_zero_one,
    TauCeti.Probability.map_inner_multivariateGaussian 0 e Matrix.PosSemidef.one]
  simp [inner_zero_right, Matrix.toEuclideanLin, he]

private lemma variance_inner_stdGaussian
    {e : EuclideanSpace ℝ ι} (he : ‖e‖ = 1) :
    Var[fun z ↦ ⟪e, z⟫_ℝ; ProbabilityTheory.stdGaussian (EuclideanSpace ℝ ι)] = 1 := by
  rw [← ProbabilityTheory.variance_id_map (by fun_prop), stdGaussian_map_inner he,
    ProbabilityTheory.variance_id_gaussianReal]
  simp

/-- **Standard Gaussian specialization of `A_q`** (`main.tex:671, 679`, Eqs. 44 and 46): for the
standard Gaussian generator `stdGaussian (EuclideanSpace ℝ ι)` and any unit vector `e` (`‖e‖ = 1`),
`ellipticalVaRCoeff (stdGaussian (EuclideanSpace ℝ ι)) e q = VaR_q(N(0, 1))`. -/
theorem ellipticalVaRCoeff_stdGaussian
    {e : EuclideanSpace ℝ ι} (he : ‖e‖ = 1) {q : ℝ} (hq : q ∈ Set.Ioo (0 : ℝ) 1) :
    ellipticalVaRCoeff (ProbabilityTheory.stdGaussian (EuclideanSpace ℝ ι)) e q =
      ProbabilityTheory.valueAtRisk (ProbabilityTheory.gaussianReal 0 1) q := by
  rw [ellipticalVaRCoeff_apply, stdGaussian_map_inner he, variance_inner_stdGaussian he,
    Real.sqrt_one, div_one, valueAtRisk_gaussianReal_one_sub hq, neg_neg]

/-- **Standard Gaussian specialization of `B_q`** (`main.tex:675, 683`, Eqs. 45 and 47): for the
standard Gaussian generator `stdGaussian (EuclideanSpace ℝ ι)` and any unit vector `e` (`‖e‖ = 1`),
`ellipticalESCoeff (stdGaussian (EuclideanSpace ℝ ι)) e q = φ(VaR_q(N(0, 1))) / (1 - q)`. -/
theorem ellipticalESCoeff_stdGaussian
    {e : EuclideanSpace ℝ ι} (he : ‖e‖ = 1) {q : ℝ} (hq : q ∈ Set.Ioo (0 : ℝ) 1) :
    ellipticalESCoeff (ProbabilityTheory.stdGaussian (EuclideanSpace ℝ ι)) e q =
      ProbabilityTheory.gaussianPDFReal 0 1
          (ProbabilityTheory.valueAtRisk (ProbabilityTheory.gaussianReal 0 1) q) /
        (1 - q) := by
  rw [ellipticalESCoeff_apply, stdGaussian_map_inner he, variance_inner_stdGaussian he,
    Real.sqrt_one, div_one, expectedShortfall_gaussianReal_zero_one hq]

end EllipticalRiskFormulas

section EllipticalVaRESTheorems

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **Elliptical Value-at-Risk formula** (`main.tex:671`, Eq. 44): under an elliptical P&L law
`IsEllipticalWith m P Q μ` with `Var[⟪e, Z⟫; Q] > 0` (`‖e‖ = 1`) and confidence `q ∈ (0, 1)`,
`VaR_{1 - q}(⟪w, Y⟫) = E[⟪w, Y⟫] - A_q √Var[⟪w, Y⟫; μ]`. -/
theorem rvValueAtRisk_inner_isEllipticalWith
    {m w : EuclideanSpace ℝ ι} {P : Matrix ι ι ℝ}
    {Q μ : Measure (EuclideanSpace ℝ ι)} [IsProbabilityMeasure Q]
    (hμ : ProbabilityTheory.IsEllipticalWith m P Q μ)
    {e : EuclideanSpace ℝ ι} (he : ‖e‖ = 1)
    (hvarQ : 0 < Var[fun z ↦ ⟪e, z⟫_ℝ; Q]) {q : ℝ} (hq : q ∈ Set.Ioo (0 : ℝ) 1) :
    ProbabilityTheory.rvValueAtRisk μ (1 - q) (fun y ↦ ⟪w, y⟫_ℝ) =
      (∫ y, ⟪w, y⟫_ℝ ∂μ) -
        ellipticalVaRCoeff Q e q * √(ProbabilityTheory.variance (fun y ↦ ⟪w, y⟫_ℝ) μ) := by
  have hQe : MemLp (fun z ↦ ⟪e, z⟫_ℝ) 2 Q :=
    ProbabilityTheory.memLp_two_of_variance_ne_zero (by fun_prop) hvarQ.ne'
  have hmean := integral_inner_isEllipticalWith (w := w) hμ he hQe
  have hvar := variance_inner_isEllipticalWith (w := w) hμ he
  have hsqrt :
      √(ProbabilityTheory.variance (fun y ↦ ⟪w, y⟫_ℝ) μ) =
        ‖Pᵀ.toEuclideanLin w‖ * √(ProbabilityTheory.variance (fun z ↦ ⟪e, z⟫_ℝ) Q) := by
    rw [hvar, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (norm_nonneg _)]
  have hq' : 1 - q ∈ Set.Ioo (0 : ℝ) 1 := ⟨sub_pos.mpr hq.2, sub_lt_self 1 hq.1⟩
  have hquant :
      ProbabilityTheory.rvValueAtRisk μ (1 - q) (fun y ↦ ⟪w, y⟫_ℝ) =
        ‖Pᵀ.toEuclideanLin w‖ * (Q.map (fun z ↦ ⟪e, z⟫_ℝ)).quantile (1 - q) + ⟪w, m⟫_ℝ := by
    rw [ProbabilityTheory.rvValueAtRisk_apply, ProbabilityTheory.valueAtRisk_apply, hμ.2]
    exact hμ.1.quantile_map_inner_ellipticalTransform m P he w hq'
  have hσ_ne : √(ProbabilityTheory.variance (fun z ↦ ⟪e, z⟫_ℝ) Q) ≠ 0 :=
    (Real.sqrt_pos.mpr hvarQ).ne'
  rw [hquant, hmean, hsqrt, ellipticalVaRCoeff_apply, ProbabilityTheory.valueAtRisk_apply]
  field_simp [hσ_ne]
  ring

/-- **Elliptical Expected Shortfall formula** (`main.tex:675`, Eq. 45): under an elliptical P&L
law `IsEllipticalWith m P Q μ` with `Var[⟪e, Z⟫; Q] > 0` (`‖e‖ = 1`) and confidence `q ∈ (0, 1)`,
`-ES_q(-⟪w, Y⟫) = E[⟪w, Y⟫] - B_q √Var[⟪w, Y⟫; μ]`. -/
theorem neg_rvExpectedShortfall_neg_inner_isEllipticalWith
    {m w : EuclideanSpace ℝ ι} {P : Matrix ι ι ℝ}
    {Q μ : Measure (EuclideanSpace ℝ ι)} [IsProbabilityMeasure Q]
    (hμ : ProbabilityTheory.IsEllipticalWith m P Q μ)
    {e : EuclideanSpace ℝ ι} (he : ‖e‖ = 1)
    (hvarQ : 0 < Var[fun z ↦ ⟪e, z⟫_ℝ; Q]) {q : ℝ} (hq : q ∈ Set.Ioo (0 : ℝ) 1) :
    -ProbabilityTheory.rvExpectedShortfall μ q (fun y ↦ -⟪w, y⟫_ℝ) =
      (∫ y, ⟪w, y⟫_ℝ ∂μ) -
        ellipticalESCoeff Q e q * √(ProbabilityTheory.variance (fun y ↦ ⟪w, y⟫_ℝ) μ) := by
  have hQe : MemLp (fun z ↦ ⟪e, z⟫_ℝ) 2 Q :=
    ProbabilityTheory.memLp_two_of_variance_ne_zero (by fun_prop) hvarQ.ne'
  have hmean := integral_inner_isEllipticalWith (w := w) hμ he hQe
  have hvar := variance_inner_isEllipticalWith (w := w) hμ he
  have hsqrt :
      √(ProbabilityTheory.variance (fun y ↦ ⟪w, y⟫_ℝ) μ) =
        ‖Pᵀ.toEuclideanLin w‖ * √(ProbabilityTheory.variance (fun z ↦ ⟪e, z⟫_ℝ) Q) := by
    rw [hvar, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (norm_nonneg _)]
  have hprob_e : IsProbabilityMeasure (Q.map (fun z ↦ ⟪e, z⟫_ℝ)) :=
    (Measure.isProbabilityMeasure_map_iff
      (by fun_prop : AEMeasurable (fun z : EuclideanSpace ℝ ι ↦ ⟪e, z⟫_ℝ) Q)).mpr inferInstance
  have hid_e : Integrable id (Q.map (fun z ↦ ⟪e, z⟫_ℝ)) :=
    (integrable_map_measure aestronglyMeasurable_id (by fun_prop)).mpr (hQe.integrable one_le_two)
  have hquant : ∀ u ∈ Set.Ioo q 1,
      (μ.map (fun y ↦ -⟪w, y⟫_ℝ)).quantile u =
        -⟪w, m⟫_ℝ + ‖Pᵀ.toEuclideanLin w‖ * (Q.map (fun z ↦ ⟪e, z⟫_ℝ)).quantile u := by
    intro u hu
    have hu' : u ∈ Set.Ioo (0 : ℝ) 1 := ⟨hq.1.trans hu.1, hu.2⟩
    rw [hμ.2, hμ.1.quantile_map_neg_inner_ellipticalTransform m P he w hu']
    ring
  have hes :
      ProbabilityTheory.rvExpectedShortfall μ q (fun y ↦ -⟪w, y⟫_ℝ) =
        -⟪w, m⟫_ℝ +
          ‖Pᵀ.toEuclideanLin w‖ *
            ProbabilityTheory.expectedShortfall (Q.map (fun z ↦ ⟪e, z⟫_ℝ)) q := by
    rw [ProbabilityTheory.rvExpectedShortfall_apply]
    exact expectedShortfall_of_quantile_eq_add_mul hid_e hq hquant
  have hσ_ne : √(ProbabilityTheory.variance (fun z ↦ ⟪e, z⟫_ℝ) Q) ≠ 0 :=
    (Real.sqrt_pos.mpr hvarQ).ne'
  rw [hes, hmean, hsqrt, ellipticalESCoeff_apply]
  field_simp [hσ_ne]
  ring

end EllipticalVaRESTheorems

end EllipticalVaRES

/-! ### 3. Multivariate Gaussian specialization, `Fin 2` witness, and `μᵀ X` counterexample -/

section MultivariateGaussianVaRES

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Mean of a linear portfolio functional `y ↦ ⟪w, y⟫_ℝ` under `multivariateGaussian m S`. -/
theorem integral_inner_multivariateGaussian (m w : EuclideanSpace ℝ ι) (S : Matrix ι ι ℝ) :
    ∫ y, ⟪w, y⟫_ℝ ∂(ProbabilityTheory.multivariateGaussian m S) = ⟪w, m⟫_ℝ := by
  simpa using (innerSL ℝ w).integral_comp_id_comm
    (ProbabilityTheory.IsGaussian.integrable_id
      (μ := ProbabilityTheory.multivariateGaussian m S))

/-- Variance of a linear portfolio functional `y ↦ ⟪w, y⟫_ℝ` under `multivariateGaussian m S`
for positive-semidefinite `S`: `Var[⟪w, Y⟫] = ⟪w, S w⟫`. -/
theorem variance_inner_multivariateGaussian (m w : EuclideanSpace ℝ ι)
    {S : Matrix ι ι ℝ} (hS : S.PosSemidef) :
    Var[fun y ↦ ⟪w, y⟫_ℝ; ProbabilityTheory.multivariateGaussian m S] =
      ⟪w, S.toEuclideanLin w⟫_ℝ := by
  have hnonneg : 0 ≤ ⟪w, S.toEuclideanLin w⟫_ℝ := by
    simpa [EuclideanSpace.inner_eq_star_dotProduct, Matrix.ofLp_toLpLin,
      Matrix.toLin'_apply, dotProduct_comm] using hS.dotProduct_mulVec_nonneg w.ofLp
  rw [← ProbabilityTheory.variance_id_map (by fun_prop),
    TauCeti.Probability.map_inner_multivariateGaussian m w hS,
    ProbabilityTheory.variance_id_gaussianReal, Real.coe_toNNReal _ hnonneg]

/-- **Multivariate Gaussian Value-at-Risk formula** (`main.tex:679`, Eq. 46): for any
positive-semidefinite `S`, portfolio `w`, and `q ∈ (0, 1)`,
`VaR_{1 - q}(⟪w, Y⟫) = ⟪w, m⟫ - Φ⁻¹(q) √Var[⟪w, Y⟫]`. -/
theorem rvValueAtRisk_inner_multivariateGaussian (m w : EuclideanSpace ℝ ι)
    {S : Matrix ι ι ℝ} (hS : S.PosSemidef) {q : ℝ} (hq : q ∈ Set.Ioo (0 : ℝ) 1) :
    ProbabilityTheory.rvValueAtRisk (ProbabilityTheory.multivariateGaussian m S) (1 - q)
        (fun y ↦ ⟪w, y⟫_ℝ) =
      ⟪w, m⟫_ℝ -
        ProbabilityTheory.valueAtRisk (ProbabilityTheory.gaussianReal 0 1) q *
          √(ProbabilityTheory.variance (fun y ↦ ⟪w, y⟫_ℝ)
            (ProbabilityTheory.multivariateGaussian m S)) := by
  have hq' : 1 - q ∈ Set.Ioo (0 : ℝ) 1 := ⟨sub_pos.mpr hq.2, sub_lt_self 1 hq.1⟩
  rw [ProbabilityTheory.rvValueAtRisk_apply, ProbabilityTheory.valueAtRisk_apply,
    EuclideanSpace.quantile_map_inner_multivariateGaussian m w hS hq',
    ← ProbabilityTheory.valueAtRisk_apply (ProbabilityTheory.gaussianReal 0 1) (1 - q),
    valueAtRisk_gaussianReal_one_sub hq, variance_inner_multivariateGaussian m w hS]
  ring

/-- **Multivariate Gaussian Expected Shortfall formula** (`main.tex:683`, Eq. 47): for any
positive-semidefinite `S`, portfolio `w`, and `q ∈ (0, 1)`,
`-ES_q(-⟪w, Y⟫) = ⟪w, m⟫ - (φ(Φ⁻¹(q)) / (1 - q)) √Var[⟪w, Y⟫]`. -/
theorem neg_rvExpectedShortfall_neg_inner_multivariateGaussian (m w : EuclideanSpace ℝ ι)
    {S : Matrix ι ι ℝ} (hS : S.PosSemidef) {q : ℝ} (hq : q ∈ Set.Ioo (0 : ℝ) 1) :
    -ProbabilityTheory.rvExpectedShortfall (ProbabilityTheory.multivariateGaussian m S) q
        (fun y ↦ -⟪w, y⟫_ℝ) =
      ⟪w, m⟫_ℝ -
        (ProbabilityTheory.gaussianPDFReal 0 1
            (ProbabilityTheory.valueAtRisk (ProbabilityTheory.gaussianReal 0 1) q) /
          (1 - q)) *
          √(ProbabilityTheory.variance (fun y ↦ ⟪w, y⟫_ℝ)
            (ProbabilityTheory.multivariateGaussian m S)) := by
  have hneg : (fun y : EuclideanSpace ℝ ι ↦ -⟪w, y⟫_ℝ) = fun y ↦ ⟪-w, y⟫_ℝ := by
    ext y
    rw [inner_neg_left]
  have hnonneg : 0 ≤ ⟪w, S.toEuclideanLin w⟫_ℝ := by
    simpa [EuclideanSpace.inner_eq_star_dotProduct, Matrix.ofLp_toLpLin,
      Matrix.toLin'_apply, dotProduct_comm] using hS.dotProduct_mulVec_nonneg w.ofLp
  have hvar_neg : ⟪-w, S.toEuclideanLin (-w)⟫_ℝ = ⟪w, S.toEuclideanLin w⟫_ℝ := by
    simp only [map_neg, inner_neg_left, inner_neg_right, neg_neg]
  have hnn_eq : (⟪-w, S.toEuclideanLin (-w)⟫_ℝ).toNNReal =
      Real.toNNReal ((√⟪w, S.toEuclideanLin w⟫_ℝ) ^ 2) := by
    rw [hvar_neg, Real.sq_sqrt hnonneg]
  have hes :
      ProbabilityTheory.rvExpectedShortfall (ProbabilityTheory.multivariateGaussian m S) q
          (fun y ↦ -⟪w, y⟫_ℝ) =
        -⟪w, m⟫_ℝ + √⟪w, S.toEuclideanLin w⟫_ℝ *
          (ProbabilityTheory.gaussianPDFReal 0 1
              (ProbabilityTheory.valueAtRisk (ProbabilityTheory.gaussianReal 0 1) q) /
            (1 - q)) := by
    rw [ProbabilityTheory.rvExpectedShortfall_apply, hneg,
      TauCeti.Probability.map_inner_multivariateGaussian m (-w) hS,
      inner_neg_left, hnn_eq]
    exact expectedShortfall_gaussianReal (Real.sqrt_nonneg _) hq
  rw [hes, variance_inner_multivariateGaussian m w hS]
  ring

end MultivariateGaussianVaRES

section WitnessesAndDiscrepancies

/-- Positive-semidefiniteness of `Matrix.diagonal ![4, 1]` on `Fin 2`. -/
private lemma posSemidef_diag_four_one :
    (Matrix.diagonal (![4, 1] : Fin 2 → ℝ)).PosSemidef := by
  refine Matrix.PosSemidef.diagonal fun i ↦ ?_
  fin_cases i <;> norm_num

/-- **Non-degenerate `Fin 2` witness** for Section 5.1: the shifted anisotropic Gaussian
`ν = N((1, 0), diag(4, 1))` is elliptically symmetric and, for the portfolio `w = (1, 1)`, has
mean `1`, strictly positive variance `5`, and exact closed-form Gaussian VaR and ES values. -/
theorem finTwo_gaussian_nondegenerate_witness {q : ℝ} (hq : q ∈ Set.Ioo (0 : ℝ) 1) :
    let m : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single (0 : Fin 2) (1 : ℝ)
    let S : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![4, 1]
    let w : EuclideanSpace ℝ (Fin 2) :=
      EuclideanSpace.single (0 : Fin 2) (1 : ℝ) + EuclideanSpace.single (1 : Fin 2) (1 : ℝ)
    let ν : Measure (EuclideanSpace ℝ (Fin 2)) := ProbabilityTheory.multivariateGaussian m S
    ProbabilityTheory.IsEllipticallySymmetric ν ∧
      (∫ y, ⟪w, y⟫_ℝ ∂ν = 1) ∧
      Var[fun y ↦ ⟪w, y⟫_ℝ; ν] = 5 ∧
      ProbabilityTheory.rvValueAtRisk ν (1 - q) (fun y ↦ ⟪w, y⟫_ℝ) =
        1 - ProbabilityTheory.valueAtRisk (ProbabilityTheory.gaussianReal 0 1) q * √5 ∧
      -ProbabilityTheory.rvExpectedShortfall ν q (fun y ↦ -⟪w, y⟫_ℝ) =
        1 - (ProbabilityTheory.gaussianPDFReal 0 1
            (ProbabilityTheory.valueAtRisk (ProbabilityTheory.gaussianReal 0 1) q) / (1 - q)) *
          √5 := by
  intro m S w ν
  have hwm : ⟪w, m⟫_ℝ = 1 := by
    simp [w, m, inner_add_left, EuclideanSpace.inner_single_left]
  have hwSw : ⟪w, S.toEuclideanLin w⟫_ℝ = 5 := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, Matrix.ofLp_toLpLin, Matrix.toLin'_apply]
    simp [w, S, dotProduct, Fin.sum_univ_two, Matrix.mulVec_diagonal]
    norm_num
  have hmean : ∫ y, ⟪w, y⟫_ℝ ∂ν = 1 := by
    rw [integral_inner_multivariateGaussian, hwm]
  have hvar : Var[fun y ↦ ⟪w, y⟫_ℝ; ν] = 5 := by
    rw [variance_inner_multivariateGaussian m w posSemidef_diag_four_one, hwSw]
  have hvar_eq := rvValueAtRisk_inner_multivariateGaussian m w posSemidef_diag_four_one hq
  have hes_eq :=
    neg_rvExpectedShortfall_neg_inner_multivariateGaussian m w posSemidef_diag_four_one hq
  rw [hwm] at hvar_eq hes_eq
  rw [show √Var[fun y ↦ ⟪w, y⟫_ℝ; ν] = √5 by rw [hvar]] at hvar_eq hes_eq
  exact ⟨ProbabilityTheory.isEllipticallySymmetric_multivariateGaussian_fin_two,
    hmean, hvar, hvar_eq, hes_eq⟩

private lemma not_ae_eq_const_of_variance_ne_zero {Ω : Type*} [MeasurableSpace Ω]
    {ν : Measure Ω} [IsProbabilityMeasure ν] {f : Ω → ℝ} (hvar : Var[f; ν] ≠ 0) (c : ℝ) :
    ¬ (f =ᵐ[ν] fun _ ↦ c) := by
  intro hae
  have hcongr := ProbabilityTheory.variance_congr hae
  have hconst : Var[fun _ : Ω ↦ c; ν] = 0 := by
    have h0 := ProbabilityTheory.variance_add_const
      (X := (0 : Ω → ℝ)) (μ := ν) aestronglyMeasurable_zero c
    simpa [ProbabilityTheory.variance_zero] using h0
  rw [hconst] at hcongr
  exact hvar hcongr

/-- **Source discrepancy witness (`main.tex:679`, Eq. 46)**: on the non-degenerate `Fin 2` Gaussian
`ν = N((1, 0), I₂)`, the literal quantity `x ↦ ⟪m, x⟫_ℝ - Φ⁻¹(q) √Var[⟪w, ·⟫; ν]` written as
`μᵀ X - Φ⁻¹(q) σ(X)` in `main.tex:679` has variance `1 ≠ 0`, so it cannot equal the deterministic
constant `rvValueAtRisk ν (1 - q) (fun x ↦ ⟪w, x⟫_ℝ)` `ν`-almost surely. -/
theorem literal_mean_dot_rv_ne_ae_vaR (w : EuclideanSpace ℝ (Fin 2)) (q : ℝ) :
    let m : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single (0 : Fin 2) (1 : ℝ)
    let ν : Measure (EuclideanSpace ℝ (Fin 2)) :=
      ProbabilityTheory.multivariateGaussian m (1 : Matrix (Fin 2) (Fin 2) ℝ)
    ¬ ((fun x ↦ ⟪m, x⟫_ℝ -
          ProbabilityTheory.valueAtRisk (ProbabilityTheory.gaussianReal 0 1) q *
            √(ProbabilityTheory.variance (fun x ↦ ⟪w, x⟫_ℝ) ν)) =ᵐ[ν]
        fun _ ↦ ProbabilityTheory.rvValueAtRisk ν (1 - q) (fun x ↦ ⟪w, x⟫_ℝ)) := by
  intro m ν
  have hvar : Var[fun x ↦ ⟪m, x⟫_ℝ; ν] = 1 := by
    rw [variance_inner_multivariateGaussian m m Matrix.PosSemidef.one]
    simp [m]
  have hvar_sub :
      Var[fun x ↦ ⟪m, x⟫_ℝ -
          ProbabilityTheory.valueAtRisk (ProbabilityTheory.gaussianReal 0 1) q *
            √(ProbabilityTheory.variance (fun x ↦ ⟪w, x⟫_ℝ) ν); ν] = 1 := by
    rw [ProbabilityTheory.variance_sub_const (by fun_prop), hvar]
  exact not_ae_eq_const_of_variance_ne_zero (by rw [hvar_sub]; exact one_ne_zero) _

/-- **Source discrepancy witness (`main.tex:683`, Eq. 47)**: on the non-degenerate `Fin 2` Gaussian
`ν = N((1, 0), I₂)`, the literal quantity `x ↦ ⟪m, x⟫_ℝ - (φ(Φ⁻¹(q)) / (1 - q)) √Var[⟪w, ·⟫; ν]`
written as `μᵀ X - (φ(Φ⁻¹(q)) / (1 - q)) σ(X)` in `main.tex:683` has variance `1 ≠ 0`, so it
cannot equal the deterministic constant `-rvExpectedShortfall ν q (fun x ↦ -⟪w, x⟫_ℝ)`
`ν`-almost surely. -/
theorem literal_mean_dot_rv_ne_ae_es (w : EuclideanSpace ℝ (Fin 2)) (q : ℝ) :
    let m : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single (0 : Fin 2) (1 : ℝ)
    let ν : Measure (EuclideanSpace ℝ (Fin 2)) :=
      ProbabilityTheory.multivariateGaussian m (1 : Matrix (Fin 2) (Fin 2) ℝ)
    ¬ ((fun x ↦ ⟪m, x⟫_ℝ -
          (ProbabilityTheory.gaussianPDFReal 0 1
              (ProbabilityTheory.valueAtRisk (ProbabilityTheory.gaussianReal 0 1) q) / (1 - q)) *
            √(ProbabilityTheory.variance (fun x ↦ ⟪w, x⟫_ℝ) ν)) =ᵐ[ν]
        fun _ ↦ -ProbabilityTheory.rvExpectedShortfall ν q (fun x ↦ -⟪w, x⟫_ℝ)) := by
  intro m ν
  have hvar : Var[fun x ↦ ⟪m, x⟫_ℝ; ν] = 1 := by
    rw [variance_inner_multivariateGaussian m m Matrix.PosSemidef.one]
    simp [m]
  have hvar_sub :
      Var[fun x ↦ ⟪m, x⟫_ℝ -
          (ProbabilityTheory.gaussianPDFReal 0 1
              (ProbabilityTheory.valueAtRisk (ProbabilityTheory.gaussianReal 0 1) q) / (1 - q)) *
            √(ProbabilityTheory.variance (fun x ↦ ⟪w, x⟫_ℝ) ν); ν] = 1 := by
    rw [ProbabilityTheory.variance_sub_const (by fun_prop), hvar]
  exact not_ae_eq_const_of_variance_ne_zero (by rw [hvar_sub]; exact one_ne_zero) _

end WitnessesAndDiscrepancies

end Papers.arxiv_2103_05453

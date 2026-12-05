module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Riccardo Gatto, "Information theoretic
   results for stationary time series and the Gaussian-generalized von Mises time series",
   arXiv:2101.08529, https://arxiv.org/abs/2101.08529. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2101_08529.StationaryProcess
public import Papers.arxiv_2101_08529.SpectralEntropy
public import PaperLib.InformationTheory.Entropy.Euclidean
public import PaperLib.InformationTheory.KullbackLeibler.MultivariateGaussian
public import TauCeti.Probability.Distributions.Gaussian.Density

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym
import Mathlib.Probability.Distributions.Gaussian.Fernique
import Mathlib.Probability.Moments.Covariance
import TauCeti.Probability.Moments.Covariance

/-!
# Temporal Entropy and Theorem `t200` (Section 2.3)

Formalization of Section 2.3 (`arxiv.tex:866-1116`) of Riccardo Gatto (2021), *Information
theoretic results for stationary time series and the Gaussian-generalized von Mises time series*
(`arXiv:2101.08529`):

- Closed-form Shannon differential entropy of a nondegenerate multivariate Gaussian density
  (`shannonDiffEntropy_multivariateGaussianPDFReal`) and its `2n`-dimensional specialization for
  complex-valued time series (`temporalEntropy_multivariateGaussian_eq`, `arxiv.tex:939-951`,
  eq. `e107`).
- Maximum Shannon differential entropy property of the multivariate Gaussian distribution among all
  densities with prescribed mean and positive-definite covariance matrix, with exact KL-gap
  identity and unique attainment (`shannonDiffEntropy_add_klDiv_eq_gaussian`,
  `shannonDiffEntropy_le_multivariateGaussian`, `shannonDiffEntropy_eq_multivariateGaussian_iff`,
  `shannonDiffEntropy_eq_multivariateGaussian_ae_iff`, `arxiv.tex:952-962`).
- Shift invariance of temporal entropy under strict stationarity
  (`shannonDiffEntropy_eq_of_strictStationary`, `arxiv.tex:935-937`).
- Exact real-block covariance matrix determination for centered, vanishing-pseudo-covariance `L²`
  complex time series (`covMatrix_map_doubleVec_eq_realBlockCovMatrix`, `sigmaK_eq_of_eq_on_lags`,
  `arxiv.tex:881-916, 1075-1090`).
- **Theorem `t200`** (`theorem_t200_part1`, `theorem_t200_part2`, `arxiv.tex:967-1113`): maximal
  Shannon temporal entropy distribution under autocovariance constraints `C_1, ..., C_k`, attained
  by the strictly stationary centered radially symmetric Gaussian time series, with exact maximum
  `T(k) = (1 + log (2π)) (1 + k) + (1/2) log det Σ(k)`.
- Simultaneous spectral and temporal maximum entropy property of the Gaussian-`GvM_k` time series
  (`gaussianGvM_dual_maxEntropy`, `arxiv.tex:1114-1116`) and a non-vacuity witness
  (`theorem_t200_nonvacuous`).
-/

public section

namespace Papers.arxiv_2101_08529

open MeasureTheory ProbabilityTheory InformationTheory Real Filter Set
open scoped Topology ENNReal NNReal ComplexConjugate RealInnerProductSpace Matrix

/-! ### 1. Multivariate Gaussian Differential Entropy and Maximum Entropy Property -/

private theorem log_multivariateGaussianPDFReal {ι : Type*} [Fintype ι] [DecidableEq ι]
    (m : EuclideanSpace ℝ ι) {S : Matrix ι ι ℝ} (hS : S.PosDef) (x : EuclideanSpace ℝ ι) :
    Real.log (TauCeti.Probability.multivariateGaussianPDFReal m S x) =
      -((Fintype.card ι : ℝ) / 2) * Real.log (2 * π) - 2⁻¹ * Real.log S.det -
        2⁻¹ * ⟪x - m, S⁻¹.toEuclideanLin (x - m)⟫ := by
  have hdet : 0 < S.det := hS.det_pos
  rw [TauCeti.Probability.multivariateGaussianPDFReal_def]
  dsimp only
  rw [Real.log_mul (by positivity) (Real.exp_pos _).ne',
    Real.log_mul (by positivity) (Real.rpow_pos_of_pos hdet _).ne',
    Real.log_rpow (by positivity), Real.log_rpow hdet, Real.log_exp]
  ring

private theorem integrable_log_multivariateGaussianPDFReal_of_memLp {ι : Type*} [Fintype ι]
    [DecidableEq ι] {P : Measure (EuclideanSpace ℝ ι)} [IsProbabilityMeasure P]
    (hP : MemLp id 2 P) (m : EuclideanSpace ℝ ι) {S : Matrix ι ι ℝ} (hS : S.PosDef) :
    Integrable (fun x => Real.log (TauCeti.Probability.multivariateGaussianPDFReal m S x)) P := by
  have hfun : (fun x => Real.log (TauCeti.Probability.multivariateGaussianPDFReal m S x)) =
      fun x => (-(Fintype.card ι : ℝ) / 2 * Real.log (2 * π) - 2⁻¹ * Real.log S.det) -
        2⁻¹ * ⟪x - m, S⁻¹.toEuclideanLin (x - m)⟫ := by
    ext x
    rw [log_multivariateGaussianPDFReal m hS x]
    ring
  rw [hfun]
  exact (integrable_const _).sub
    ((InformationTheory.integrable_inner_toEuclideanLin_sub_of_memLp_two hP S⁻¹ m).const_mul _)

private theorem integral_log_multivariateGaussianPDFReal_of_memLp {ι : Type*} [Fintype ι]
    [DecidableEq ι] {P : Measure (EuclideanSpace ℝ ι)} [IsProbabilityMeasure P]
    (hP : MemLp id 2 P) {m : EuclideanSpace ℝ ι} {S : Matrix ι ι ℝ} (hS : S.PosDef)
    (hm : ∫ x, x ∂P = m) (hcov : TauCeti.covMatrix P = S) :
    ∫ x, Real.log (TauCeti.Probability.multivariateGaussianPDFReal m S x) ∂P =
      -(((Fintype.card ι : ℝ) / 2) * (1 + Real.log (2 * π)) + 2⁻¹ * Real.log S.det) := by
  have hfun : (fun x => Real.log (TauCeti.Probability.multivariateGaussianPDFReal m S x)) =
      fun x => (-(Fintype.card ι : ℝ) / 2 * Real.log (2 * π) - 2⁻¹ * Real.log S.det) -
        2⁻¹ * ⟪x - m, S⁻¹.toEuclideanLin (x - m)⟫ := by
    ext x
    rw [log_multivariateGaussianPDFReal m hS x]
    ring
  rw [hfun, integral_sub (integrable_const _)
    ((InformationTheory.integrable_inner_toEuclideanLin_sub_of_memLp_two hP S⁻¹ m).const_mul _),
    integral_const, probReal_univ, one_smul, integral_const_mul,
    InformationTheory.integral_inner_toEuclideanLin_sub_eq_trace_add hP hS.inv.isHermitian m,
    hm, hcov, sub_self, map_zero, inner_zero_right, add_zero]
  have hinv_mul : S⁻¹ * S = (1 : Matrix ι ι ℝ) := Matrix.nonsing_inv_mul S hS.det_pos.ne'.isUnit
  rw [hinv_mul, Matrix.trace_one]
  ring

/-- The entropy integrand `x ↦ g(x) log g(x)` of a nondegenerate multivariate Gaussian density is
Lebesgue-integrable. -/
theorem integrable_mul_log_multivariateGaussianPDFReal {ι : Type*} [Fintype ι] [DecidableEq ι]
    (m : EuclideanSpace ℝ ι) {S : Matrix ι ι ℝ} (hS : S.PosDef) :
    Integrable
      (fun x => TauCeti.Probability.multivariateGaussianPDFReal m S x *
        Real.log (TauCeti.Probability.multivariateGaussianPDFReal m S x)) volume := by
  have hN_eq : multivariateGaussian m S =
      volume.withDensity
        (fun x => ENNReal.ofReal (TauCeti.Probability.multivariateGaussianPDFReal m S x)) := by
    rw [TauCeti.Probability.multivariateGaussian_eq_withDensity hS m,
      TauCeti.Probability.multivariateGaussianPDF_def]
  have hlog_N :
      Integrable (fun x => Real.log (TauCeti.Probability.multivariateGaussianPDFReal m S x))
        (multivariateGaussian m S) :=
    integrable_log_multivariateGaussianPDFReal_of_memLp IsGaussian.memLp_two_id m hS
  rw [hN_eq] at hlog_N
  have hmeas : Measurable
      (fun x => ENNReal.ofReal (TauCeti.Probability.multivariateGaussianPDFReal m S x)) :=
    (TauCeti.Probability.measurable_multivariateGaussianPDFReal m S).ennreal_ofReal
  have hfin : ∀ᵐ x ∂volume,
      ENNReal.ofReal (TauCeti.Probability.multivariateGaussianPDFReal m S x) < ∞ :=
    Eventually.of_forall fun _ => ENNReal.ofReal_lt_top
  have hint := (integrable_withDensity_iff_integrable_smul₀' hmeas.aemeasurable hfin).1 hlog_N
  refine hint.congr (Eventually.of_forall fun x => ?_)
  simp only [smul_eq_mul,
    ENNReal.toReal_ofReal (TauCeti.Probability.multivariateGaussianPDFReal_nonneg m S x)]

/-- **Multivariate Gaussian differential entropy formula** (`arxiv.tex:939-951`):
for a nondegenerate multivariate Gaussian density on `EuclideanSpace ℝ ι` with arbitrary mean `m`
and positive-definite covariance matrix `S`,
`h(N(m, S)) = (card ι / 2) * (1 + log (2π)) + (1/2) * log det S`. -/
theorem shannonDiffEntropy_multivariateGaussianPDFReal {ι : Type*} [Fintype ι] [DecidableEq ι]
    (m : EuclideanSpace ℝ ι) {S : Matrix ι ι ℝ} (hS : S.PosDef) :
    InformationTheory.shannonDiffEntropy (TauCeti.Probability.multivariateGaussianPDFReal m S) =
      ((Fintype.card ι : ℝ) / 2) * (1 + Real.log (2 * π)) + 2⁻¹ * Real.log S.det := by
  have hN_eq : multivariateGaussian m S =
      volume.withDensity
        (fun x => ENNReal.ofReal (TauCeti.Probability.multivariateGaussianPDFReal m S x)) := by
    rw [TauCeti.Probability.multivariateGaussian_eq_withDensity hS m,
      TauCeti.Probability.multivariateGaussianPDF_def]
  have hmeas : Measurable
      (fun x => ENNReal.ofReal (TauCeti.Probability.multivariateGaussianPDFReal m S x)) :=
    (TauCeti.Probability.measurable_multivariateGaussianPDFReal m S).ennreal_ofReal
  have hfin : ∀ᵐ x ∂volume,
      ENNReal.ofReal (TauCeti.Probability.multivariateGaussianPDFReal m S x) < ∞ :=
    Eventually.of_forall fun _ => ENNReal.ofReal_lt_top
  have hint_eq :
      ∫ x, Real.log (TauCeti.Probability.multivariateGaussianPDFReal m S x)
          ∂(multivariateGaussian m S) =
        ∫ x, TauCeti.Probability.multivariateGaussianPDFReal m S x *
          Real.log (TauCeti.Probability.multivariateGaussianPDFReal m S x) := by
    rw [hN_eq, integral_withDensity_eq_integral_toReal_smul hmeas hfin]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    simp only [smul_eq_mul,
      ENNReal.toReal_ofReal (TauCeti.Probability.multivariateGaussianPDFReal_nonneg m S x)]
  rw [InformationTheory.shannonDiffEntropy_def, ← hint_eq,
    integral_log_multivariateGaussianPDFReal_of_memLp IsGaussian.memLp_two_id hS
      integral_id_multivariateGaussian
      (TauCeti.Probability.covMatrix_multivariateGaussian m hS.posSemidef)]
  ring

/-- **Gaussian temporal entropy formula** (`arxiv.tex:947-950`, eq. `e107`):
for a `2n`-dimensional Gaussian density on `EuclideanSpace ℝ (Fin n ⊕ Fin n)` with arbitrary mean
`m` and positive-definite `2n × 2n` covariance matrix `S`,
`T = (1 + log (2π)) * n + (1/2) * log det S`. -/
theorem temporalEntropy_multivariateGaussian_eq {n : ℕ}
    (m : EuclideanSpace ℝ (Fin n ⊕ Fin n))
    {S : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ} (hS : S.PosDef) :
    InformationTheory.shannonDiffEntropy (TauCeti.Probability.multivariateGaussianPDFReal m S) =
      (1 + Real.log (2 * π)) * (n : ℝ) + 2⁻¹ * Real.log S.det := by
  rw [shannonDiffEntropy_multivariateGaussianPDFReal m hS]
  have hcard : (Fintype.card (Fin n ⊕ Fin n) : ℝ) = 2 * (n : ℝ) := by
    simp only [Fintype.card_sum, Fintype.card_fin]
    push_cast
    ring
  rw [hcard]
  ring

private theorem withDensity_ac_multivariateGaussian {ι : Type*} [Fintype ι] [DecidableEq ι]
    (p : EuclideanSpace ℝ ι → ℝ) (m : EuclideanSpace ℝ ι) {S : Matrix ι ι ℝ} (hS : S.PosDef) :
    volume.withDensity (fun x => ENNReal.ofReal (p x)) ≪ multivariateGaussian m S :=
  (withDensity_absolutelyContinuous _ _).trans
    (InformationTheory.volume_absolutelyContinuous_multivariateGaussian m hS)

private theorem rnDeriv_withDensity_of_isProbabilityDensity {ι : Type*} [Fintype ι]
    {p : EuclideanSpace ℝ ι → ℝ} (hp : InformationTheory.IsProbabilityDensity p) :
    (volume.withDensity (fun x => ENNReal.ofReal (p x))).rnDeriv volume =ᵐ[volume]
      fun x => ENNReal.ofReal (p x) := by
  let q := hp.integrable.aemeasurable.mk p
  have hq_meas : Measurable q := hp.integrable.aemeasurable.measurable_mk
  have hpq : p =ᵐ[volume] q := hp.integrable.aemeasurable.ae_eq_mk
  have hwd : volume.withDensity (fun x => ENNReal.ofReal (p x)) =
      volume.withDensity (fun x => ENNReal.ofReal (q x)) :=
    withDensity_congr_ae (hpq.mono fun x hx => congrArg ENNReal.ofReal hx)
  rw [hwd]
  filter_upwards [Measure.rnDeriv_withDensity volume hq_meas.ennreal_ofReal, hpq] with x h1 h2
  rw [h1, h2]

private theorem ae_pos_withDensity {ι : Type*} [Fintype ι]
    {p : EuclideanSpace ℝ ι → ℝ} (hp : InformationTheory.IsProbabilityDensity p) :
    ∀ᵐ x ∂(volume.withDensity (fun x => ENNReal.ofReal (p x))), 0 < p x := by
  set P := volume.withDensity (fun x => ENNReal.ofReal (p x))
  have hP_ac_vol : P ≪ volume := withDensity_absolutelyContinuous _ _
  let q := hp.integrable.aemeasurable.mk p
  have hq_meas : Measurable q := hp.integrable.aemeasurable.measurable_mk
  have hpq_vol : p =ᵐ[volume] q := hp.integrable.aemeasurable.ae_eq_mk
  have hpq_P : p =ᵐ[P] q := hP_ac_vol.ae_le hpq_vol
  have hq_zero : P {x | q x = 0} = 0 := by
    have hms : MeasurableSet {x : EuclideanSpace ℝ ι | q x = 0} :=
      hq_meas (measurableSet_singleton 0)
    rw [withDensity_apply _ hms]
    have hzero : (fun x => ENNReal.ofReal (p x)) =ᵐ[volume.restrict {x | q x = 0}] fun _ => 0 := by
      filter_upwards [ae_restrict_of_ae hpq_vol, ae_restrict_mem hms] with x hx hqx
      change q x = 0 at hqx
      rw [hx, hqx, ENNReal.ofReal_zero]
    rw [lintegral_congr_ae hzero, lintegral_zero]
  have hq_ne : ∀ᵐ x ∂P, q x ≠ 0 := by
    rw [ae_iff]
    simpa [not_not] using hq_zero
  filter_upwards [hpq_P, hq_ne] with x hxp hxq
  have hne : p x ≠ 0 := by rw [hxp]; exact hxq
  exact lt_of_le_of_ne (hp.nonneg x) (Ne.symm hne)

private theorem llr_withDensity_multivariateGaussian_ae {ι : Type*} [Fintype ι] [DecidableEq ι]
    {p : EuclideanSpace ℝ ι → ℝ} (hp : InformationTheory.IsProbabilityDensity p)
    (m : EuclideanSpace ℝ ι) {S : Matrix ι ι ℝ} (hS : S.PosDef) :
    let P := volume.withDensity (fun x => ENNReal.ofReal (p x))
    MeasureTheory.llr P (multivariateGaussian m S) =ᵐ[P]
      fun x => Real.log (p x) -
        Real.log (TauCeti.Probability.multivariateGaussianPDFReal m S x) := by
  intro P
  set g := TauCeti.Probability.multivariateGaussianPDFReal m S
  have hP_ac_vol : P ≪ volume := withDensity_absolutelyContinuous _ _
  have hN_ac_vol : multivariateGaussian m S ≪ volume :=
    InformationTheory.multivariateGaussian_absolutelyContinuous_volume m hS
  have hvol_ac_N : (volume : Measure (EuclideanSpace ℝ ι)) ≪ multivariateGaussian m S :=
    InformationTheory.volume_absolutelyContinuous_multivariateGaussian m hS
  have hp_ae : P.rnDeriv volume =ᵐ[volume] fun x => ENNReal.ofReal (p x) :=
    rnDeriv_withDensity_of_isProbabilityDensity hp
  have hg_ae : (multivariateGaussian m S).rnDeriv volume =ᵐ[volume]
      fun x => ENNReal.ofReal (g x) := by
    simpa [TauCeti.Probability.multivariateGaussianPDF_def] using
      TauCeti.Probability.rnDeriv_multivariateGaussian hS m
  have hdiv_ae : P.rnDeriv (multivariateGaussian m S) =ᵐ[volume]
      fun x => P.rnDeriv volume x / (multivariateGaussian m S).rnDeriv volume x :=
    hvol_ac_N.ae_le (Measure.rnDeriv_eq_div hP_ac_vol hN_ac_vol)
  filter_upwards [hP_ac_vol.ae_le hdiv_ae, hP_ac_vol.ae_le hp_ae, hP_ac_vol.ae_le hg_ae,
    ae_pos_withDensity hp] with x hx hpx hgx hpos
  have hgpos : 0 < g x := TauCeti.Probability.multivariateGaussianPDFReal_pos hS.det_pos m x
  rw [MeasureTheory.llr, hx, hpx, hgx, ENNReal.toReal_div,
    ENNReal.toReal_ofReal (le_of_lt hpos), ENNReal.toReal_ofReal (le_of_lt hgpos),
    Real.log_div hpos.ne' hgpos.ne']

private theorem integrable_llr_withDensity_multivariateGaussian {ι : Type*} [Fintype ι]
    [DecidableEq ι] {p : EuclideanSpace ℝ ι → ℝ} (hp : InformationTheory.IsProbabilityDensity p)
    (hL2 : MemLp id 2 (volume.withDensity (fun x => ENNReal.ofReal (p x))))
    (hlog : Integrable (fun x => p x * Real.log (p x)) volume)
    (m : EuclideanSpace ℝ ι) {S : Matrix ι ι ℝ} (hS : S.PosDef) :
    let P := volume.withDensity (fun x => ENNReal.ofReal (p x))
    Integrable (MeasureTheory.llr P (multivariateGaussian m S)) P := by
  intro P
  have _ : IsProbabilityMeasure P := hp.isProbabilityMeasure_withDensity
  have hfin : ∀ᵐ x ∂volume, ENNReal.ofReal (p x) < ∞ :=
    Eventually.of_forall fun _ => ENNReal.ofReal_lt_top
  have hlogp : Integrable (fun x => Real.log (p x)) P := by
    rw [integrable_withDensity_iff_integrable_smul₀'
      hp.integrable.aemeasurable.ennreal_ofReal hfin]
    refine hlog.congr (Eventually.of_forall fun x => ?_)
    simp only [smul_eq_mul, ENNReal.toReal_ofReal (hp.nonneg x)]
  have hlogg : Integrable
      (fun x => Real.log (TauCeti.Probability.multivariateGaussianPDFReal m S x)) P :=
    integrable_log_multivariateGaussianPDFReal_of_memLp hL2 m hS
  exact (hlogp.sub hlogg).congr (llr_withDensity_multivariateGaussian_ae hp m hS).symm

/-- Finiteness of the KL divergence from a finite-entropy, finite-second-moment density `p` to a
nondegenerate multivariate Gaussian `multivariateGaussian m S`. -/
theorem klDiv_withDensity_multivariateGaussian_ne_top {ι : Type*} [Fintype ι] [DecidableEq ι]
    {p : EuclideanSpace ℝ ι → ℝ} (hp : InformationTheory.IsProbabilityDensity p)
    (hL2 : MemLp id 2 (volume.withDensity (fun x => ENNReal.ofReal (p x))))
    (hlog : Integrable (fun x => p x * Real.log (p x)) volume)
    (m : EuclideanSpace ℝ ι) {S : Matrix ι ι ℝ} (hS : S.PosDef) :
    InformationTheory.klDiv (volume.withDensity (fun x => ENNReal.ofReal (p x)))
      (multivariateGaussian m S) ≠ ∞ := by
  rw [InformationTheory.klDiv_of_ac_of_integrable
    (withDensity_ac_multivariateGaussian p m hS)
    (integrable_llr_withDensity_multivariateGaussian hp hL2 hlog m hS)]
  exact ENNReal.ofReal_ne_top

/-- **Exact KL-gap identity for Shannon differential entropy**: for any probability density `p`
on `EuclideanSpace ℝ ι` with `L²` law `P`, mean `m`, positive-definite covariance matrix `S`, and
integrable `p log p`,
`h(p) + KL(P ‖ N(m, S)) = h(N(m, S))`. -/
theorem shannonDiffEntropy_add_klDiv_eq_gaussian {ι : Type*} [Fintype ι] [DecidableEq ι]
    {p : EuclideanSpace ℝ ι → ℝ} (hp : InformationTheory.IsProbabilityDensity p)
    (hL2 : MemLp id 2 (volume.withDensity (fun x => ENNReal.ofReal (p x))))
    {m : EuclideanSpace ℝ ι} {S : Matrix ι ι ℝ} (hS : S.PosDef)
    (hm : ∫ x, x ∂(volume.withDensity (fun x => ENNReal.ofReal (p x))) = m)
    (hcov : TauCeti.covMatrix (volume.withDensity (fun x => ENNReal.ofReal (p x))) = S)
    (hlog : Integrable (fun x => p x * Real.log (p x)) volume) :
    InformationTheory.shannonDiffEntropy p +
        (InformationTheory.klDiv (volume.withDensity (fun x => ENNReal.ofReal (p x)))
          (multivariateGaussian m S)).toReal =
      InformationTheory.shannonDiffEntropy
        (TauCeti.Probability.multivariateGaussianPDFReal m S) := by
  set P := volume.withDensity (fun x => ENNReal.ofReal (p x))
  have _ : IsProbabilityMeasure P := hp.isProbabilityMeasure_withDensity
  have hfin : ∀ᵐ x ∂volume, ENNReal.ofReal (p x) < ∞ :=
    Eventually.of_forall fun _ => ENNReal.ofReal_lt_top
  have hlogp : Integrable (fun x => Real.log (p x)) P := by
    rw [integrable_withDensity_iff_integrable_smul₀'
      hp.integrable.aemeasurable.ennreal_ofReal hfin]
    refine hlog.congr (Eventually.of_forall fun x => ?_)
    simp only [smul_eq_mul, ENNReal.toReal_ofReal (hp.nonneg x)]
  have hlogg : Integrable
      (fun x => Real.log (TauCeti.Probability.multivariateGaussianPDFReal m S x)) P :=
    integrable_log_multivariateGaussianPDFReal_of_memLp hL2 m hS
  have hkl : (InformationTheory.klDiv P (multivariateGaussian m S)).toReal =
      ∫ x, (Real.log (p x) -
        Real.log (TauCeti.Probability.multivariateGaussianPDFReal m S x)) ∂P := by
    rw [InformationTheory.toReal_klDiv
      (withDensity_ac_multivariateGaussian p m hS)
      (integrable_llr_withDensity_multivariateGaussian hp hL2 hlog m hS),
      probReal_univ, probReal_univ, add_sub_cancel_right]
    exact integral_congr_ae (llr_withDensity_multivariateGaussian_ae hp m hS)
  have hint_logp : ∫ x, Real.log (p x) ∂P = ∫ x, p x * Real.log (p x) := by
    rw [integral_withDensity_eq_integral_toReal_smul₀
      hp.integrable.aemeasurable.ennreal_ofReal hfin]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    simp only [smul_eq_mul, ENNReal.toReal_ofReal (hp.nonneg x)]
  rw [hkl, integral_sub hlogp hlogg, hint_logp,
    integral_log_multivariateGaussianPDFReal_of_memLp hL2 hS hm hcov,
    InformationTheory.shannonDiffEntropy_def,
    shannonDiffEntropy_multivariateGaussianPDFReal m hS]
  ring

/-- **Maximum Shannon entropy property of the multivariate Gaussian distribution**
(`arxiv.tex:952-962`): among all probability densities `p` on `EuclideanSpace ℝ ι` with mean `m`,
positive-definite covariance matrix `S`, and finite differential entropy, the multivariate
Gaussian density `N(m, S)` maximizes Shannon's differential entropy. -/
theorem shannonDiffEntropy_le_multivariateGaussian {ι : Type*} [Fintype ι] [DecidableEq ι]
    {p : EuclideanSpace ℝ ι → ℝ} (hp : InformationTheory.IsProbabilityDensity p)
    (hL2 : MemLp id 2 (volume.withDensity (fun x => ENNReal.ofReal (p x))))
    {m : EuclideanSpace ℝ ι} {S : Matrix ι ι ℝ} (hS : S.PosDef)
    (hm : ∫ x, x ∂(volume.withDensity (fun x => ENNReal.ofReal (p x))) = m)
    (hcov : TauCeti.covMatrix (volume.withDensity (fun x => ENNReal.ofReal (p x))) = S)
    (hlog : Integrable (fun x => p x * Real.log (p x)) volume) :
    InformationTheory.shannonDiffEntropy p ≤
      InformationTheory.shannonDiffEntropy
        (TauCeti.Probability.multivariateGaussianPDFReal m S) := by
  have hgap := shannonDiffEntropy_add_klDiv_eq_gaussian hp hL2 hS hm hcov hlog
  have hnn : 0 ≤ (InformationTheory.klDiv (volume.withDensity (fun x => ENNReal.ofReal (p x)))
      (multivariateGaussian m S)).toReal := ENNReal.toReal_nonneg
  linarith

/-- **Unique attainment of the multivariate Gaussian maximum entropy bound (measure form)**:
equality holds if and only if the probability law equals `multivariateGaussian m S`. -/
theorem shannonDiffEntropy_eq_multivariateGaussian_iff {ι : Type*} [Fintype ι] [DecidableEq ι]
    {p : EuclideanSpace ℝ ι → ℝ} (hp : InformationTheory.IsProbabilityDensity p)
    (hL2 : MemLp id 2 (volume.withDensity (fun x => ENNReal.ofReal (p x))))
    {m : EuclideanSpace ℝ ι} {S : Matrix ι ι ℝ} (hS : S.PosDef)
    (hm : ∫ x, x ∂(volume.withDensity (fun x => ENNReal.ofReal (p x))) = m)
    (hcov : TauCeti.covMatrix (volume.withDensity (fun x => ENNReal.ofReal (p x))) = S)
    (hlog : Integrable (fun x => p x * Real.log (p x)) volume) :
    InformationTheory.shannonDiffEntropy p =
        InformationTheory.shannonDiffEntropy
          (TauCeti.Probability.multivariateGaussianPDFReal m S) ↔
      volume.withDensity (fun x => ENNReal.ofReal (p x)) = multivariateGaussian m S := by
  set P := volume.withDensity (fun x => ENNReal.ofReal (p x))
  have _ : IsProbabilityMeasure P := hp.isProbabilityMeasure_withDensity
  have hgap := shannonDiffEntropy_add_klDiv_eq_gaussian hp hL2 hS hm hcov hlog
  have hne : InformationTheory.klDiv P (multivariateGaussian m S) ≠ ∞ :=
    klDiv_withDensity_multivariateGaussian_ne_top hp hL2 hlog m hS
  constructor
  · intro heq
    have hkl0 : (InformationTheory.klDiv P (multivariateGaussian m S)).toReal = 0 := by linarith
    have hkl_eq0 : InformationTheory.klDiv P (multivariateGaussian m S) = 0 :=
      (ENNReal.toReal_eq_zero_iff _).1 hkl0 |>.resolve_right hne
    exact InformationTheory.klDiv_eq_zero_iff.1 hkl_eq0
  · intro hP
    have hkl0 : InformationTheory.klDiv P (multivariateGaussian m S) = 0 := by
      rw [hP, InformationTheory.klDiv_self]
    rw [hkl0, ENNReal.toReal_zero, add_zero] at hgap
    exact hgap

/-- **Unique attainment of the multivariate Gaussian maximum entropy bound (density a.e. form)**:
equality holds if and only if `p =ᵐ[volume] multivariateGaussianPDFReal m S`. -/
theorem shannonDiffEntropy_eq_multivariateGaussian_ae_iff {ι : Type*} [Fintype ι] [DecidableEq ι]
    {p : EuclideanSpace ℝ ι → ℝ} (hp : InformationTheory.IsProbabilityDensity p)
    (hL2 : MemLp id 2 (volume.withDensity (fun x => ENNReal.ofReal (p x))))
    {m : EuclideanSpace ℝ ι} {S : Matrix ι ι ℝ} (hS : S.PosDef)
    (hm : ∫ x, x ∂(volume.withDensity (fun x => ENNReal.ofReal (p x))) = m)
    (hcov : TauCeti.covMatrix (volume.withDensity (fun x => ENNReal.ofReal (p x))) = S)
    (hlog : Integrable (fun x => p x * Real.log (p x)) volume) :
    InformationTheory.shannonDiffEntropy p =
        InformationTheory.shannonDiffEntropy
          (TauCeti.Probability.multivariateGaussianPDFReal m S) ↔
      p =ᵐ[volume] TauCeti.Probability.multivariateGaussianPDFReal m S := by
  rw [shannonDiffEntropy_eq_multivariateGaussian_iff hp hL2 hS hm hcov hlog]
  set g := TauCeti.Probability.multivariateGaussianPDFReal m S
  constructor
  · intro hP
    have hp_rn : (volume.withDensity (fun x => ENNReal.ofReal (p x))).rnDeriv volume =ᵐ[volume]
        fun x => ENNReal.ofReal (p x) :=
      rnDeriv_withDensity_of_isProbabilityDensity hp
    have hg_rn : (multivariateGaussian m S).rnDeriv volume =ᵐ[volume]
        fun x => ENNReal.ofReal (g x) := by
      simpa [TauCeti.Probability.multivariateGaussianPDF_def] using
        TauCeti.Probability.rnDeriv_multivariateGaussian hS m
    rw [hP] at hp_rn
    filter_upwards [hp_rn, hg_rn] with x h1 h2
    have heq : ENNReal.ofReal (p x) = ENNReal.ofReal (g x) := h1.symm.trans h2
    have hto := congrArg ENNReal.toReal heq
    rwa [ENNReal.toReal_ofReal (hp.nonneg x),
      ENNReal.toReal_ofReal (TauCeti.Probability.multivariateGaussianPDFReal_nonneg m S x)] at hto
  · intro hae
    rw [TauCeti.Probability.multivariateGaussian_eq_withDensity hS m,
      TauCeti.Probability.multivariateGaussianPDF_def]
    exact withDensity_congr_ae (hae.mono fun x hx => congrArg ENNReal.ofReal hx)

/-! ### 2. Shift Invariance of Temporal Entropy and Block Covariance Determination -/

/-- Under strict stationarity, the temporal entropy `T_{j₁,...,jₙ}` is invariant under time shifts
(`arxiv.tex:935-937`). -/
theorem shannonDiffEntropy_eq_of_strictStationary {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X : ℤ → Ω → ℂ} {n : ℕ} (j : Fin n → ℤ) (r : ℤ)
    {p₁ p₂ : EuclideanSpace ℝ (Fin n ⊕ Fin n) → ℝ}
    (hp₁ : InformationTheory.IsProbabilityDensity p₁)
    (hp₂ : InformationTheory.IsProbabilityDensity p₂)
    (hstat : P.map (doubleVec X (fun l => j l + r)) = P.map (doubleVec X j))
    (hlaw₁ : P.map (doubleVec X (fun l => j l + r)) =
      volume.withDensity (fun x => ENNReal.ofReal (p₁ x)))
    (hlaw₂ : P.map (doubleVec X j) =
      volume.withDensity (fun x => ENNReal.ofReal (p₂ x))) :
    p₁ =ᵐ[volume] p₂ ∧
      InformationTheory.shannonDiffEntropy p₁ = InformationTheory.shannonDiffEntropy p₂ := by
  have hwd : volume.withDensity (fun x => ENNReal.ofReal (p₁ x)) =
      volume.withDensity (fun x => ENNReal.ofReal (p₂ x)) := by
    rw [← hlaw₁, ← hlaw₂, hstat]
  have h1 := rnDeriv_withDensity_of_isProbabilityDensity hp₁
  have h2 := rnDeriv_withDensity_of_isProbabilityDensity hp₂
  rw [hwd] at h1
  have hae : p₁ =ᵐ[volume] p₂ := by
    filter_upwards [h1, h2] with x hx1 hx2
    have hto := congrArg ENNReal.toReal (hx1.symm.trans hx2)
    rwa [ENNReal.toReal_ofReal (hp₁.nonneg x), ENNReal.toReal_ofReal (hp₂.nonneg x)] at hto
  refine ⟨hae, ?_⟩
  rw [InformationTheory.shannonDiffEntropy_def, InformationTheory.shannonDiffEntropy_def]
  congr 1
  exact integral_congr_ae (hae.mono fun x hx => by dsimp only; rw [hx])

/-- If each coordinate `X t` belongs to `L²(P)`, then the real double vector `doubleVec X j`
belongs to `L²(P)`. -/
theorem memLp_doubleVec_of_memLp {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : ℤ → Ω → ℂ} (hX_L2 : ∀ t, MemLp (X t) 2 P) {n : ℕ} (j : Fin n → ℤ) :
    MemLp (doubleVec X j) 2 P := by
  have hcoord : ∀ a : Fin n ⊕ Fin n, MemLp (fun ω => doubleVec X j ω a) 2 P := fun a => by
    cases a with
    | inl l =>
      simp_rw [doubleVec_inl]
      exact (hX_L2 (j l)).continuousLinearMap_comp Complex.reCLM
    | inr l =>
      simp_rw [doubleVec_inr]
      exact (hX_L2 (j l)).continuousLinearMap_comp Complex.imCLM
  have hsum :
      doubleVec X j =
        ∑ a : Fin n ⊕ Fin n, fun ω => doubleVec X j ω a • EuclideanSpace.single a (1 : ℝ) := by
    ext ω b
    cases b <;> simp [Finset.sum_apply, Pi.smul_apply, EuclideanSpace.single, Pi.single_apply]
  rw [hsum]
  classical
  have hfin : ∀ s : Finset (Fin n ⊕ Fin n),
      MemLp (∑ a ∈ s, fun ω => doubleVec X j ω a • EuclideanSpace.single a (1 : ℝ)) 2 P := by
    intro s
    refine Finset.induction_on s ?_ ?_
    · simp
    · intro a t hat ht
      rw [Finset.sum_insert hat]
      have ha : MemLp (fun ω => doubleVec X j ω a • EuclideanSpace.single a (1 : ℝ)) 2 P :=
        (hcoord a).continuousLinearMap_comp
          ((ContinuousLinearMap.id ℝ ℝ).smulRight (EuclideanSpace.single a (1 : ℝ)))
      exact ha.add ht
  exact hfin Finset.univ

/-- If each `X t` is centered and `L²(P)`, then the double vector `doubleVec X j` has mean `0`. -/
theorem integral_doubleVec_eq_zero {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : ℤ → Ω → ℂ} (hX_L2 : ∀ t, MemLp (X t) 2 P)
    (hmean : ∀ t, ∫ ω, X t ω ∂P = 0) {n : ℕ} (j : Fin n → ℤ) :
    ∫ ω, doubleVec X j ω ∂P = 0 := by
  have hint_dv : Integrable (doubleVec X j) P :=
    (memLp_doubleVec_of_memLp hX_L2 j).integrable one_le_two
  ext a
  change (EuclideanSpace.proj (𝕜 := ℝ) a) (∫ ω, doubleVec X j ω ∂P) = 0
  rw [← (EuclideanSpace.proj (𝕜 := ℝ) a).integral_comp_comm hint_dv]
  cases a with
  | inl l =>
    have hfun : (fun x => (EuclideanSpace.proj (𝕜 := ℝ) (Sum.inl l)) (doubleVec X j x)) =
        fun ω => Complex.reCLM (X (j l) ω) := by ext ω; simp
    rw [hfun, Complex.reCLM.integral_comp_comm ((hX_L2 (j l)).integrable one_le_two),
      hmean (j l), map_zero]
  | inr l =>
    have hfun : (fun x => (EuclideanSpace.proj (𝕜 := ℝ) (Sum.inr l)) (doubleVec X j x)) =
        fun ω => Complex.imCLM (X (j l) ω) := by ext ω; simp
    rw [hfun, Complex.imCLM.integral_comp_comm ((hX_L2 (j l)).integrable one_le_two),
      hmean (j l), map_zero]

private theorem integrable_re_im_mul {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {f g : Ω → ℂ} (hf : MemLp f 2 P) (hg : MemLp g 2 P) :
    Integrable (fun ω => (f ω).re * (g ω).re) P ∧
    Integrable (fun ω => (f ω).im * (g ω).im) P ∧
    Integrable (fun ω => (f ω).re * (g ω).im) P ∧
    Integrable (fun ω => (f ω).im * (g ω).re) P := by
  have hfr : MemLp (fun ω => (f ω).re) 2 P := hf.continuousLinearMap_comp Complex.reCLM
  have hfi : MemLp (fun ω => (f ω).im) 2 P := hf.continuousLinearMap_comp Complex.imCLM
  have hgr : MemLp (fun ω => (g ω).re) 2 P := hg.continuousLinearMap_comp Complex.reCLM
  have hgi : MemLp (fun ω => (g ω).im) 2 P := hg.continuousLinearMap_comp Complex.imCLM
  exact ⟨hfr.integrable_mul hgr, hfi.integrable_mul hgi,
    hfr.integrable_mul hgi, hfi.integrable_mul hgr⟩

/-- **Real-block covariance matrix determination** (`arxiv.tex:881-916, 1075-1090`):
for ANY centered `L²` complex-valued time series `{X_t}` with autocovariance function `ψ` and
vanishing pseudo-covariances `E[X_t X_s] = 0`, the covariance matrix of the `2n`-dimensional real
double vector `(Re X_{j₁}, ..., Re X_{jₙ}, Im X_{j₁}, ..., Im X_{jₙ})` is uniquely determined by
`ψ` and equals `realBlockCovMatrix ψ j`. -/
theorem covMatrix_map_doubleVec_eq_realBlockCovMatrix {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : ℤ → Ω → ℂ} {ψ : ℤ → ℂ}
    (hX_meas : ∀ t, Measurable (X t)) (hX_L2 : ∀ t, MemLp (X t) 2 P)
    (hmean : ∀ t, ∫ ω, X t ω ∂P = 0)
    (hacvf : ∀ t s, ∫ ω, X t ω * conj (X s ω) ∂P = ψ (t - s))
    (hpseudo : ∀ t s, ∫ ω, X t ω * X s ω ∂P = 0)
    {n : ℕ} (j : Fin n → ℤ) :
    TauCeti.covMatrix (P.map (doubleVec X j)) = realBlockCovMatrix ψ j := by
  have hmeas_dv : Measurable (doubleVec X j) := measurable_doubleVec hX_meas j
  have hre_L2 : ∀ t, MemLp (fun ω => (X t ω).re) 2 P := fun t =>
    (hX_L2 t).continuousLinearMap_comp Complex.reCLM
  have him_L2 : ∀ t, MemLp (fun ω => (X t ω).im) 2 P := fun t =>
    (hX_L2 t).continuousLinearMap_comp Complex.imCLM
  have hmean_re : ∀ t, ∫ ω, (X t ω).re ∂P = 0 := fun t => by
    change ∫ ω, Complex.reCLM (X t ω) ∂P = 0
    rw [Complex.reCLM.integral_comp_comm ((hX_L2 t).integrable one_le_two), hmean t, map_zero]
  have hmean_im : ∀ t, ∫ ω, (X t ω).im ∂P = 0 := fun t => by
    change ∫ ω, Complex.imCLM (X t ω) ∂P = 0
    rw [Complex.imCLM.integral_comp_comm ((hX_L2 t).integrable one_le_two), hmean t, map_zero]
  have hre_acvf : ∀ t s,
      ∫ ω, (X t ω).re * (X s ω).re ∂P + ∫ ω, (X t ω).im * (X s ω).im ∂P = (ψ (t - s)).re := by
    intro t s
    have hmul := (hX_L2 t).integrable_mul
      ((hX_L2 s).continuousLinearMap_comp Complex.conjCLE.toContinuousLinearMap)
    have hre := congrArg Complex.re (hacvf t s)
    have hcomm := Complex.reCLM.integral_comp_comm hmul
    change ∫ ω, (X t ω * conj (X s ω)).re ∂P = (∫ ω, X t ω * conj (X s ω) ∂P).re at hcomm
    rw [hre] at hcomm
    have hsplit : (fun ω => (X t ω * conj (X s ω)).re) =
        fun ω => (X t ω).re * (X s ω).re + (X t ω).im * (X s ω).im := by
      ext ω; simp [Complex.mul_re]
    obtain ⟨h1, h2, _, _⟩ := integrable_re_im_mul (hX_L2 t) (hX_L2 s)
    rw [hsplit, integral_add h1 h2] at hcomm
    exact hcomm
  have him_acvf : ∀ t s,
      ∫ ω, (X t ω).im * (X s ω).re ∂P - ∫ ω, (X t ω).re * (X s ω).im ∂P = (ψ (t - s)).im := by
    intro t s
    have hmul := (hX_L2 t).integrable_mul
      ((hX_L2 s).continuousLinearMap_comp Complex.conjCLE.toContinuousLinearMap)
    have him := congrArg Complex.im (hacvf t s)
    have hcomm := Complex.imCLM.integral_comp_comm hmul
    change ∫ ω, (X t ω * conj (X s ω)).im ∂P = (∫ ω, X t ω * conj (X s ω) ∂P).im at hcomm
    rw [him] at hcomm
    have hsplit : (fun ω => (X t ω * conj (X s ω)).im) =
        fun ω => (X t ω).im * (X s ω).re - (X t ω).re * (X s ω).im := by
      ext ω; simp [Complex.mul_im]; ring
    obtain ⟨_, _, h3, h4⟩ := integrable_re_im_mul (hX_L2 t) (hX_L2 s)
    rw [hsplit, integral_sub h4 h3] at hcomm
    exact hcomm
  have hre_pseudo : ∀ t s,
      ∫ ω, (X t ω).re * (X s ω).re ∂P - ∫ ω, (X t ω).im * (X s ω).im ∂P = 0 := by
    intro t s
    have hmul := (hX_L2 t).integrable_mul (hX_L2 s)
    have hre := congrArg Complex.re (hpseudo t s)
    have hcomm := Complex.reCLM.integral_comp_comm hmul
    change ∫ ω, (X t ω * X s ω).re ∂P = (∫ ω, X t ω * X s ω ∂P).re at hcomm
    rw [hre, Complex.zero_re] at hcomm
    have hsplit : (fun ω => (X t ω * X s ω).re) =
        fun ω => (X t ω).re * (X s ω).re - (X t ω).im * (X s ω).im := by
      ext ω; simp [Complex.mul_re]
    obtain ⟨h1, h2, _, _⟩ := integrable_re_im_mul (hX_L2 t) (hX_L2 s)
    rw [hsplit, integral_sub h1 h2] at hcomm
    exact hcomm
  have him_pseudo : ∀ t s,
      ∫ ω, (X t ω).re * (X s ω).im ∂P + ∫ ω, (X t ω).im * (X s ω).re ∂P = 0 := by
    intro t s
    have hmul := (hX_L2 t).integrable_mul (hX_L2 s)
    have him := congrArg Complex.im (hpseudo t s)
    have hcomm := Complex.imCLM.integral_comp_comm hmul
    change ∫ ω, (X t ω * X s ω).im ∂P = (∫ ω, X t ω * X s ω ∂P).im at hcomm
    rw [him, Complex.zero_im] at hcomm
    have hsplit : (fun ω => (X t ω * X s ω).im) =
        fun ω => (X t ω).re * (X s ω).im + (X t ω).im * (X s ω).re := by
      ext ω; simp [Complex.mul_im]
    obtain ⟨_, _, h3, h4⟩ := integrable_re_im_mul (hX_L2 t) (hX_L2 s)
    rw [hsplit, integral_add h3 h4] at hcomm
    exact hcomm
  ext a b
  rw [TauCeti.covMatrix_apply,
    covariance_map (by fun_prop) (by fun_prop) hmeas_dv.aemeasurable]
  change cov[fun ω => doubleVec X j ω a, fun ω => doubleVec X j ω b; P] =
    realBlockCovMatrix ψ j a b
  cases a with
  | inl l =>
    cases b with
    | inl m =>
      simp only [doubleVec_inl, realBlockCovMatrix_apply, Sum.map_inl, radSymmCovKernel_inl_inl]
      rw [covariance_eq_sub (hre_L2 (j l)) (hre_L2 (j m)),
        hmean_re (j l), hmean_re (j m), mul_zero, sub_zero]
      change ∫ ω, (X (j l) ω).re * (X (j m) ω).re ∂P = (ψ (j l - j m)).re / 2
      linarith [hre_acvf (j l) (j m), hre_pseudo (j l) (j m)]
    | inr m =>
      simp only [doubleVec_inl, doubleVec_inr, realBlockCovMatrix_apply, Sum.map_inl, Sum.map_inr,
        radSymmCovKernel_inl_inr]
      rw [covariance_eq_sub (hre_L2 (j l)) (him_L2 (j m)),
        hmean_re (j l), hmean_im (j m), mul_zero, sub_zero]
      change ∫ ω, (X (j l) ω).re * (X (j m) ω).im ∂P = -(ψ (j l - j m)).im / 2
      linarith [him_acvf (j l) (j m), him_pseudo (j l) (j m)]
  | inr l =>
    cases b with
    | inl m =>
      simp only [doubleVec_inr, doubleVec_inl, realBlockCovMatrix_apply, Sum.map_inr, Sum.map_inl,
        radSymmCovKernel_inr_inl]
      rw [covariance_eq_sub (him_L2 (j l)) (hre_L2 (j m)),
        hmean_im (j l), hmean_re (j m), mul_zero, sub_zero]
      change ∫ ω, (X (j l) ω).im * (X (j m) ω).re ∂P = (ψ (j l - j m)).im / 2
      linarith [him_acvf (j l) (j m), him_pseudo (j l) (j m)]
    | inr m =>
      simp only [doubleVec_inr, realBlockCovMatrix_apply, Sum.map_inr, radSymmCovKernel_inr_inr]
      rw [covariance_eq_sub (him_L2 (j l)) (him_L2 (j m)),
        hmean_im (j l), hmean_im (j m), mul_zero, sub_zero]
      change ∫ ω, (X (j l) ω).im * (X (j m) ω).im ∂P = (ψ (j l - j m)).re / 2
      linarith [hre_acvf (j l) (j m), hre_pseudo (j l) (j m)]

/-- The `2(k+1) × 2(k+1)` matrix `sigmaK ψ k` depends only on the variance `ψ 0` and the first `k`
autocovariance values `ψ 1, ..., ψ k` (for Hermitian `ψ`, `arxiv.tex:1076-1090`). -/
theorem sigmaK_eq_of_eq_on_lags {ψ₁ ψ₂ : ℤ → ℂ} {k : ℕ}
    (hherm₁ : ∀ r : ℤ, ψ₁ (-r) = conj (ψ₁ r))
    (hherm₂ : ∀ r : ℤ, ψ₂ (-r) = conj (ψ₂ r))
    (h0 : ψ₁ 0 = ψ₂ 0)
    (hlags : ∀ r : Fin k, ψ₁ ((r.1 : ℤ) + 1) = ψ₂ ((r.1 : ℤ) + 1)) :
    sigmaK ψ₁ k = sigmaK ψ₂ k := by
  have heq_diff : ∀ l m : Fin (k + 1),
      ψ₁ (((l.1 : ℤ) + 1) - ((m.1 : ℤ) + 1)) = ψ₂ (((l.1 : ℤ) + 1) - ((m.1 : ℤ) + 1)) := by
    intro l m
    have hsimp : ((l.1 : ℤ) + 1) - ((m.1 : ℤ) + 1) = (l.1 : ℤ) - (m.1 : ℤ) := by ring
    rw [hsimp]
    rcases lt_trichotomy l.1 m.1 with hlt | heq | hgt
    · have hpos : 0 < m.1 - l.1 := Nat.sub_pos_of_lt hlt
      have hlt_k : m.1 - l.1 - 1 < k := by omega
      have hcast : (l.1 : ℤ) - (m.1 : ℤ) = -(((m.1 - l.1 - 1 : ℕ) : ℤ) + 1) := by omega
      rw [hcast, hherm₁, hherm₂, hlags ⟨m.1 - l.1 - 1, hlt_k⟩]
    · rw [heq, sub_self, h0]
    · have hlt_k : l.1 - m.1 - 1 < k := by omega
      have hcast : (l.1 : ℤ) - (m.1 : ℤ) = (((l.1 - m.1 - 1 : ℕ) : ℤ) + 1) := by omega
      rw [hcast, hlags ⟨l.1 - m.1 - 1, hlt_k⟩]
  ext a b
  cases a <;> cases b <;>
    simp only [sigmaK_apply, Sum.map_inl, Sum.map_inr, radSymmCovKernel_inl_inl,
      radSymmCovKernel_inl_inr, radSymmCovKernel_inr_inl, radSymmCovKernel_inr_inr, heq_diff]

/-- Hermitian extension of variance `σ²` and prescribed lags `ψ_vals : Fin k → ℂ` to `ℤ`,
determining `Σ(k) = sigmaK (constraintACVF σ ψ_vals) k` solely from `(σ, ψ_vals)`
(`arxiv.tex:975-990, 1076-1090`). -/
def constraintACVF (σ : ℝ) {k : ℕ} (ψ_vals : Fin k → ℂ) (r : ℤ) : ℂ :=
  if r = 0 then (σ ^ 2 : ℂ)
  else if _ : 1 ≤ r ∧ r ≤ k then ψ_vals ⟨(r - 1).toNat, by omega⟩
  else if _ : 1 ≤ -r ∧ -r ≤ k then conj (ψ_vals ⟨((-r) - 1).toNat, by omega⟩)
  else 0

/-- Unfolding lemma for `constraintACVF`. -/
theorem constraintACVF_def (σ : ℝ) {k : ℕ} (ψ_vals : Fin k → ℂ) (r : ℤ) :
    constraintACVF σ ψ_vals r =
      if r = 0 then (σ ^ 2 : ℂ)
      else if _ : 1 ≤ r ∧ r ≤ k then ψ_vals ⟨(r - 1).toNat, by omega⟩
      else if _ : 1 ≤ -r ∧ -r ≤ k then conj (ψ_vals ⟨((-r) - 1).toNat, by omega⟩)
      else 0 := by rfl

/-- For any Hermitian function `ψ : ℤ → ℂ` with `ψ 0 = σ²` and `ψ (r + 1) = ψ_vals r` for
`r : Fin k`, the constraint covariance matrix `sigmaK ψ k` equals
`sigmaK (constraintACVF σ ψ_vals) k` (`arxiv.tex:1076-1090`). -/
theorem sigmaK_eq_constraintACVF {ψ : ℤ → ℂ} {σ : ℝ} {k : ℕ} {ψ_vals : Fin k → ℂ}
    (hherm : ∀ r : ℤ, ψ (-r) = conj (ψ r))
    (hvar : ψ 0 = (σ ^ 2 : ℂ))
    (hcons : ∀ r : Fin k, ψ ((r.1 : ℤ) + 1) = ψ_vals r) :
    sigmaK ψ k = sigmaK (constraintACVF σ ψ_vals) k := by
  have hherm_c : ∀ r : ℤ, constraintACVF σ ψ_vals (-r) = conj (constraintACVF σ ψ_vals r) := by
    intro r
    rcases lt_trichotomy r 0 with hr_neg | rfl | hr_pos
    · have hne1 : (-r : ℤ) ≠ 0 := by omega
      have hne2 : r ≠ 0 := by omega
      have hnot1 : ¬(1 ≤ r ∧ r ≤ k) := by omega
      by_cases hk : -r ≤ k
      · have h1 : 1 ≤ -r ∧ -r ≤ (k : ℤ) := by omega
        rw [constraintACVF_def, ite_eq_right_iff.2 (fun h => absurd h hne1),
          dite_eq_left_of_eq_true (eq_true h1),
          constraintACVF_def, ite_eq_right_iff.2 (fun h => absurd h hne2),
          dite_eq_right_iff.2 (fun h => absurd h hnot1),
          dite_eq_left_of_eq_true (eq_true h1), Complex.conj_conj]
      · have hnot1' : ¬(1 ≤ -r ∧ -r ≤ (k : ℤ)) := by omega
        rw [constraintACVF_def, ite_eq_right_iff.2 (fun h => absurd h hne1),
          dite_eq_right_iff.2 (fun h => absurd h hnot1'),
          dite_eq_right_iff.2 (fun h => absurd h (by omega)),
          constraintACVF_def, ite_eq_right_iff.2 (fun h => absurd h hne2),
          dite_eq_right_iff.2 (fun h => absurd h hnot1),
          dite_eq_right_iff.2 (fun h => absurd h hnot1'), map_zero]
    · simp [constraintACVF_def]
    · have hne1 : (-r : ℤ) ≠ 0 := by omega
      have hne2 : r ≠ 0 := by omega
      have hnot1 : ¬(1 ≤ (-r : ℤ) ∧ (-r : ℤ) ≤ k) := by omega
      by_cases hk : r ≤ k
      · have h1 : 1 ≤ -(-r) ∧ -(-r) ≤ (k : ℤ) := by omega
        have h2 : 1 ≤ r ∧ r ≤ (k : ℤ) := by omega
        rw [constraintACVF_def, ite_eq_right_iff.2 (fun h => absurd h hne1),
          dite_eq_right_iff.2 (fun h => absurd h hnot1),
          dite_eq_left_of_eq_true (eq_true h1),
          constraintACVF_def, ite_eq_right_iff.2 (fun h => absurd h hne2),
          dite_eq_left_of_eq_true (eq_true h2)]
        congr 2
        rw [Fin.ext_iff]
        dsimp only
        omega
      · have hnot1' : ¬(1 ≤ -(-r) ∧ -(-r) ≤ (k : ℤ)) := by omega
        rw [constraintACVF_def, ite_eq_right_iff.2 (fun h => absurd h hne1),
          dite_eq_right_iff.2 (fun h => absurd h hnot1),
          dite_eq_right_iff.2 (fun h => absurd h hnot1'),
          constraintACVF_def, ite_eq_right_iff.2 (fun h => absurd h hne2),
          dite_eq_right_iff.2 (fun h => absurd h (by omega)),
          dite_eq_right_iff.2 (fun h => absurd h (by omega)), map_zero]
  refine sigmaK_eq_of_eq_on_lags hherm hherm_c ?_ fun r => ?_
  · rw [constraintACVF_def, ite_eq_left_iff.2 (fun h => absurd rfl h), hvar]
  · have hne : ((r.1 : ℤ) + 1) ≠ 0 := by omega
    have hle : 1 ≤ (r.1 : ℤ) + 1 ∧ (r.1 : ℤ) + 1 ≤ k := by omega
    rw [constraintACVF_def, ite_eq_right_iff.2 (fun h => absurd h hne),
      dite_eq_left_of_eq_true (eq_true hle), hcons r]
    congr 1
    rw [Fin.ext_iff]
    dsimp only
    omega

/-! ### 3. Theorem `t200` (Maximal Shannon's Temporal Entropy Distribution) -/

/-- **Theorem `t200`, Part 1** (*Maximal Shannon's temporal entropy distribution*,
`arxiv.tex:967-997, 1075-1094`):
among all complex-valued `L²` time series `{X_j}_{j ∈ ℤ}` with mean zero, variance `σ²`, vanishing
pseudo-covariances, autocovariance function `ψ` matching prescribed constraints `ψ(r) = ψ_r` for
`r = 1, ..., k`, and finite-entropy joint density `p` for `(U_1, ..., U_{k+1}, V_1, ..., V_{k+1})`,
when `Σ(k) = sigmaK (constraintACVF σ ψ_vals) k` is positive definite:
1. `sigmaK ψ k = sigmaK (constraintACVF σ ψ_vals) k` and the block covariance entries satisfy
   `ψ_UU(r) = ψ_VV(r) = Re(ψ_r) / 2` and `ψ_UV(r) = ψ_VU(-r) = -Im(ψ_r) / 2` for `r = 1, ..., k`;
2. Shannon's temporal entropy satisfies
   `T_{1,...,k+1}(p) ≤ (1 + log (2π)) * (1 + k) + (1/2) * log det Σ(k)`;
3. equality holds if and only if the double finite-dimensional distribution at `(1, ..., k+1)` is
   the centered Gaussian law `multivariateGaussian 0 Σ(k)`. -/
theorem theorem_t200_part1 {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : ℤ → Ω → ℂ} {ψ : ℤ → ℂ} {σ : ℝ} {k : ℕ}
    {ψ_vals : Fin k → ℂ}
    (hX_meas : ∀ t, Measurable (X t)) (hX_L2 : ∀ t, MemLp (X t) 2 P)
    (hmean : ∀ t, ∫ ω, X t ω ∂P = 0)
    (hacvf : ∀ t s, ∫ ω, X t ω * conj (X s ω) ∂P = ψ (t - s))
    (hpseudo : ∀ t s, ∫ ω, X t ω * X s ω ∂P = 0)
    (hvar : ψ 0 = (σ ^ 2 : ℂ))
    (hcons : ∀ r : Fin k, ψ ((r.1 : ℤ) + 1) = ψ_vals r)
    (hpos : (sigmaK (constraintACVF σ ψ_vals) k).PosDef)
    {p : EuclideanSpace ℝ (Fin (k + 1) ⊕ Fin (k + 1)) → ℝ}
    (hp : InformationTheory.IsProbabilityDensity p)
    (hlaw : P.map (doubleVec X (fun l : Fin (k + 1) => (l.1 : ℤ) + 1)) =
      volume.withDensity (fun x => ENNReal.ofReal (p x)))
    (hlog : Integrable (fun x => p x * Real.log (p x)) volume) :
    sigmaK ψ k = sigmaK (constraintACVF σ ψ_vals) k ∧
    (∀ r : Fin k,
      radSymmCovKernel ψ (Sum.inl ((r.1 : ℤ) + 1)) (Sum.inl 0) = (ψ_vals r).re / 2 ∧
      radSymmCovKernel ψ (Sum.inr ((r.1 : ℤ) + 1)) (Sum.inr 0) = (ψ_vals r).re / 2 ∧
      radSymmCovKernel ψ (Sum.inl ((r.1 : ℤ) + 1)) (Sum.inr 0) = -(ψ_vals r).im / 2 ∧
      radSymmCovKernel ψ (Sum.inr 0) (Sum.inl ((r.1 : ℤ) + 1)) = -(ψ_vals r).im / 2) ∧
    InformationTheory.shannonDiffEntropy p ≤
      (1 + Real.log (2 * π)) * (1 + (k : ℝ)) +
        2⁻¹ * Real.log (sigmaK (constraintACVF σ ψ_vals) k).det ∧
    (InformationTheory.shannonDiffEntropy p =
        (1 + Real.log (2 * π)) * (1 + (k : ℝ)) +
          2⁻¹ * Real.log (sigmaK (constraintACVF σ ψ_vals) k).det ↔
      P.map (doubleVec X (fun l : Fin (k + 1) => (l.1 : ℤ) + 1)) =
        multivariateGaussian 0 (sigmaK (constraintACVF σ ψ_vals) k)) := by
  let j : Fin (k + 1) → ℤ := fun l => (l.1 : ℤ) + 1
  have hherm : ∀ r : ℤ, ψ (-r) = conj (ψ r) := fun r => by
    have h1 := hacvf 0 r
    have h2 := hacvf r 0
    rw [zero_sub] at h1
    rw [sub_zero] at h2
    rw [← h1, ← h2]
    have hmul := (hX_L2 r).integrable_mul
      ((hX_L2 0).continuousLinearMap_comp Complex.conjCLE.toContinuousLinearMap)
    have hconj := Complex.conjCLE.toContinuousLinearMap.integral_comp_comm hmul
    change ∫ ω, conj (X r ω * conj (X 0 ω)) ∂P =
      conj (∫ ω, X r ω * conj (X 0 ω) ∂P) at hconj
    rw [← hconj]
    refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
    dsimp only
    rw [map_mul, Complex.conj_conj, mul_comm]
  have hS_eq : sigmaK ψ k = sigmaK (constraintACVF σ ψ_vals) k :=
    sigmaK_eq_constraintACVF hherm hvar hcons
  have hmeas_dv : Measurable (doubleVec X j) := measurable_doubleVec hX_meas j
  have hL2_dv : MemLp (doubleVec X j) 2 P := memLp_doubleVec_of_memLp hX_L2 j
  have hL2_map : MemLp id 2 (volume.withDensity (fun x => ENNReal.ofReal (p x))) := by
    rw [← hlaw]
    exact (memLp_map_measure_iff aestronglyMeasurable_id hmeas_dv.aemeasurable).2 hL2_dv
  have hm_map : ∫ x, x ∂(volume.withDensity (fun x => ENNReal.ofReal (p x))) = 0 := by
    rw [← hlaw]
    change ∫ x, id x ∂(P.map (doubleVec X j)) = 0
    rw [integral_map hmeas_dv.aemeasurable aestronglyMeasurable_id]
    exact integral_doubleVec_eq_zero hX_L2 hmean j
  have hcov_map : TauCeti.covMatrix (volume.withDensity (fun x => ENNReal.ofReal (p x))) =
      sigmaK (constraintACVF σ ψ_vals) k := by
    rw [← hlaw, ← hS_eq, sigmaK_def]
    exact covMatrix_map_doubleVec_eq_realBlockCovMatrix hX_meas hX_L2 hmean hacvf hpseudo j
  have hgauss_ent :
      InformationTheory.shannonDiffEntropy
          (TauCeti.Probability.multivariateGaussianPDFReal 0
            (sigmaK (constraintACVF σ ψ_vals) k)) =
        (1 + Real.log (2 * π)) * (1 + (k : ℝ)) +
          2⁻¹ * Real.log (sigmaK (constraintACVF σ ψ_vals) k).det := by
    rw [temporalEntropy_multivariateGaussian_eq 0 hpos]
    push_cast
    ring
  refine ⟨hS_eq, ?_, ?_, ?_⟩
  · intro r
    have hneg := hherm ((r.1 : ℤ) + 1)
    refine ⟨?_, ?_, ?_, ?_⟩
    · simp [sub_zero, hcons r]
    · simp [sub_zero, hcons r]
    · simp [sub_zero, hcons r]
    · simp only [radSymmCovKernel_inr_inl, zero_sub, hneg, Complex.conj_im, hcons r]
  · rw [← hgauss_ent]
    exact shannonDiffEntropy_le_multivariateGaussian hp hL2_map hpos hm_map hcov_map hlog
  · rw [← hgauss_ent, hlaw]
    exact shannonDiffEntropy_eq_multivariateGaussian_iff hp hL2_map hpos hm_map hcov_map hlog

/-- **Theorem `t200`, Part 2** (*Existence of the maximizing Gaussian process and exact entropy
value*, `arxiv.tex:967-1074, 1095-1096`):
for any nonnegative definite autocovariance function `ψ : ℤ → ℂ` with `(sigmaK ψ k).PosDef`, the
canonical strictly stationary, centered, radially symmetric complex Gaussian time series
`radSymmGaussianSeries` under `radSymmGaussianLaw ψ hψ` has:
1. mean zero, autocovariance `ψ`, vanishing pseudo-covariance, strict stationarity, and radial
   symmetry;
2. double finite-dimensional distribution at `(1, ..., k+1)` equal to
   `multivariateGaussian 0 (sigmaK ψ k)` with density `multivariateGaussianPDFReal 0 (sigmaK ψ k)`;
3. Shannon temporal entropy
   `T(k) = (1 + log (2π)) * (1 + k) + (1/2) * log det Σ(k)`. -/
theorem theorem_t200_part2 {ψ : ℤ → ℂ} (hψ : TauCeti.IsPositiveDefiniteSub ψ)
    {k : ℕ} (hpos : (sigmaK ψ k).PosDef) :
    let P := radSymmGaussianLaw ψ hψ
    let X := radSymmGaussianSeries
    let p := TauCeti.Probability.multivariateGaussianPDFReal 0 (sigmaK ψ k)
    (∀ t, ∫ ω, X t ω ∂P = 0) ∧
    (∀ t s, ∫ ω, X t ω * conj (X s ω) ∂P = ψ (t - s)) ∧
    (∀ t s, ∫ ω, X t ω * X s ω ∂P = 0) ∧
    (∀ (n : ℕ) (j : Fin n → ℤ) (r : ℤ),
      P.map (doubleVec X (fun l => j l + r)) = P.map (doubleVec X j)) ∧
    (∀ (θ : ℝ) (n : ℕ) (j : Fin n → ℤ),
      P.map (doubleVec (fun l ω => Complex.exp ((θ : ℂ) * Complex.I) * X l ω) j) =
        P.map (doubleVec X j)) ∧
    P.map (doubleVec X (fun l : Fin (k + 1) => (l.1 : ℤ) + 1)) =
      volume.withDensity (fun x => ENNReal.ofReal (p x)) ∧
    InformationTheory.shannonDiffEntropy p =
      (1 + Real.log (2 * π)) * (1 + (k : ℝ)) + 2⁻¹ * Real.log (sigmaK ψ k).det := by
  intro P X p
  refine ⟨integral_radSymmGaussianSeries ψ hψ,
    acvf_radSymmGaussianSeries ψ hψ,
    pseudoCov_radSymmGaussianSeries ψ hψ,
    fun _ j r => strictStationary_radSymmGaussianSeries ψ hψ j r,
    fun θ _ j => radiallySymmetric_radSymmGaussianSeries ψ hψ θ j,
    ?_, ?_⟩
  · have hlaw := hasLaw_doubleVec_radSymmGaussianSeries ψ hψ (fun l : Fin (k + 1) => (l.1 : ℤ) + 1)
    rw [hlaw.map_eq, ← sigmaK_def,
      TauCeti.Probability.multivariateGaussian_eq_withDensity hpos 0,
      TauCeti.Probability.multivariateGaussianPDF_def]
  · rw [temporalEntropy_multivariateGaussian_eq 0 hpos]
    push_cast
    ring

/-! ### 4. Simultaneous Spectral and Temporal Max-Entropy of Gaussian-`GvM_k` and Non-Vacuity -/

/-- **Dual maximum entropy principle for the Gaussian-`GvM_k` time series** (`arxiv.tex:1114-1116`):
for `σ > 0`, `1 ≤ k`, and `μ κ : Fin k → ℝ`, the Gaussian-`GvM_k` time series with spectral density
`f = gvmSpectralDensity σ μ κ` and autocovariance `ψ = acvfOfSpectral f` simultaneously:
1. maximizes Shannon's spectral entropy `S(g)` over all spectral densities `g` of mass `σ²`
   satisfying the first `k` autocovariance constraints `C_1, ..., C_k` (with equality iff
   `g =ᵐ f`);
2. has strictly positive-definite `(2(k+1)) × (2(k+1))` covariance matrix `sigmaK ψ k`;
3. maximizes Shannon's temporal entropy `T_{1,...,k+1}` over all centered, vanishing-pseudo-
   covariance `L²` complex time series with variance `σ²` matching `ψ` on lags `1, ..., k` ONLY
   (arbitrary autocovariance `ψ_X` on lags `> k`), attaining the exact maximum
   `T(k) = (1 + log (2π)) * (1 + k) + (1/2) * log det Σ(k)` with unique attainment
   `P.map (doubleVec X ...) = multivariateGaussian 0 (sigmaK ψ k)`. -/
theorem gaussianGvM_dual_maxEntropy.{u} {σ : ℝ} (hσ : 0 < σ) {k : ℕ} (hk : 1 ≤ k)
    (μ κ : Fin k → ℝ) :
    let f := gvmSpectralDensity σ μ κ
    let hf := isSpectralDensity_gvmSpectralDensity hσ hk μ κ
    let ψ := acvfOfSpectral f
    let hψ := isPositiveDefiniteSub_acvfOfSpectral hf
    let ψ_vals : Fin k → ℂ := fun r => ψ ((r.1 : ℤ) + 1)
    (∀ {g : ℝ → ℝ}, IsSpectralDensity σ g →
      spectralKL g (uniformSpectralDensity σ) ≠ ∞ →
      (∀ r : Fin k, SatisfiesConstraint g (r.1 + 1) (ψ_vals r)) →
      spectralEntropy σ g ≤ spectralEntropy σ f ∧
        (spectralEntropy σ g = spectralEntropy σ f ↔
          g =ᵐ[volume.restrict (Ioc (-π) π)] f)) ∧
    (sigmaK ψ k).PosDef ∧
    ((radSymmGaussianLaw ψ hψ).map
        (doubleVec radSymmGaussianSeries (fun l : Fin (k + 1) => (l.1 : ℤ) + 1)) =
      volume.withDensity (fun x =>
        ENNReal.ofReal (TauCeti.Probability.multivariateGaussianPDFReal 0 (sigmaK ψ k) x))) ∧
    (InformationTheory.shannonDiffEntropy
        (TauCeti.Probability.multivariateGaussianPDFReal 0 (sigmaK ψ k)) =
      (1 + Real.log (2 * π)) * (1 + (k : ℝ)) + 2⁻¹ * Real.log (sigmaK ψ k).det) ∧
    (∀ {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
      {X : ℤ → Ω → ℂ} {ψ_X : ℤ → ℂ},
      (∀ t, Measurable (X t)) → (∀ t, MemLp (X t) 2 P) →
      (∀ t, ∫ ω, X t ω ∂P = 0) →
      (∀ t s, ∫ ω, X t ω * conj (X s ω) ∂P = ψ_X (t - s)) →
      (∀ t s, ∫ ω, X t ω * X s ω ∂P = 0) →
      ψ_X 0 = (σ ^ 2 : ℂ) →
      (∀ r : Fin k, ψ_X ((r.1 : ℤ) + 1) = ψ_vals r) →
      ∀ {p : EuclideanSpace ℝ (Fin (k + 1) ⊕ Fin (k + 1)) → ℝ},
      InformationTheory.IsProbabilityDensity p →
      P.map (doubleVec X (fun l : Fin (k + 1) => (l.1 : ℤ) + 1)) =
        volume.withDensity (fun x => ENNReal.ofReal (p x)) →
      Integrable (fun x => p x * Real.log (p x)) volume →
      InformationTheory.shannonDiffEntropy p ≤
        (1 + Real.log (2 * π)) * (1 + (k : ℝ)) + 2⁻¹ * Real.log (sigmaK ψ k).det ∧
      (InformationTheory.shannonDiffEntropy p =
          (1 + Real.log (2 * π)) * (1 + (k : ℝ)) + 2⁻¹ * Real.log (sigmaK ψ k).det ↔
        P.map (doubleVec X (fun l : Fin (k + 1) => (l.1 : ℤ) + 1)) =
          multivariateGaussian 0 (sigmaK ψ k))) := by
  intro f hf ψ hψ ψ_vals
  have hpos_f : ∀ θ : ℝ, 0 < f θ := fun θ => by
    dsimp only [f]
    rw [gvmSpectralDensity_def]
    exact mul_pos (sq_pos_of_pos hσ) (gvmCircularDensity_pos μ κ θ)
  have hpos_S : (sigmaK ψ k).PosDef := posDef_sigmaK_of_strictPos_spectralDensity hf hpos_f k
  have hcons_f : ∀ r : Fin k, SatisfiesConstraint f (r.1 + 1) (ψ_vals r) := fun r => by
    rw [satisfiesConstraint_def]
    rfl
  have hS_eq : sigmaK ψ k = sigmaK (constraintACVF σ ψ_vals) k :=
    sigmaK_eq_constraintACVF (acvfOfSpectral_neg hf) (acvfOfSpectral_zero hf) fun _ => rfl
  have hpos_C : (sigmaK (constraintACVF σ ψ_vals) k).PosDef := hS_eq ▸ hpos_S
  have h2 := theorem_t200_part2 hψ hpos_S
  refine ⟨?_, hpos_S, h2.2.2.2.2.2.1, h2.2.2.2.2.2.2, ?_⟩
  · intro g hg hfin hgC
    exact (corollary_c22_part1 hσ hk μ κ ψ_vals hcons_f).2.2 g hg hfin hgC
  · intro Ω _ P _ X ψ_X hX_meas hX_L2 hmean hacvf hpseudo hvar hcons p hp hlaw hlog
    have ht1 := theorem_t200_part1 hX_meas hX_L2 hmean hacvf hpseudo hvar hcons hpos_C hp hlaw hlog
    rw [hS_eq]
    exact ⟨ht1.2.2.1, ht1.2.2.2⟩

/-- Non-vacuity witness for Theorem `t200` and `gaussianGvM_dual_maxEntropy` on a non-degenerate
Gaussian-`GvM_1` (von Mises) time series with `σ = 1`, `k = 1`, `μ = ![0]`, `κ = ![1]`. -/
theorem theorem_t200_nonvacuous :
    let σ : ℝ := 1
    let μ : Fin 1 → ℝ := ![0]
    let κ : Fin 1 → ℝ := ![1]
    let f := gvmSpectralDensity σ μ κ
    let ψ := acvfOfSpectral f
    (sigmaK ψ 1).PosDef ∧
      0 < (sigmaK ψ 1).det ∧
      InformationTheory.shannonDiffEntropy
          (TauCeti.Probability.multivariateGaussianPDFReal 0 (sigmaK ψ 1)) =
        2 * (1 + Real.log (2 * π)) + 2⁻¹ * Real.log (sigmaK ψ 1).det := by
  intro σ μ κ f ψ
  have hf := isSpectralDensity_gvmSpectralDensity (by positivity : (0 : ℝ) < σ) le_rfl μ κ
  have hpos_f : ∀ θ : ℝ, 0 < f θ := fun θ => by
    dsimp only [f]
    rw [gvmSpectralDensity_def]
    exact mul_pos (by positivity) (gvmCircularDensity_pos μ κ θ)
  have hpos_S : (sigmaK ψ 1).PosDef := posDef_sigmaK_of_strictPos_spectralDensity hf hpos_f 1
  refine ⟨hpos_S, hpos_S.det_pos, ?_⟩
  rw [temporalEntropy_multivariateGaussian_eq 0 hpos_S]
  push_cast
  ring

/-- Non-vacuity witness for Theorem `t200` (Parts 1 & 2) and `gaussianGvM_dual_maxEntropy` on a
genuinely asymmetric complex Gaussian-`GvM_2` time series with `k = 2`, `σ = 2`,
`μ = ![π / 3, π / 6]`, `κ = ![1, 1 / 2]`, exhibiting a concrete probability space, process,
autocovariance function, positive-definite `(2(k+1)) × (2(k+1))` covariance matrix `sigmaK ψ 2`
with positive determinant, and full satisfaction of the hypotheses of `theorem_t200_part1` and
`theorem_t200_part2`. -/
theorem theorem_t200_nonvacuous_complex :
    let σ : ℝ := 2
    let k : ℕ := 2
    let μ : Fin k → ℝ := ![π / 3, π / 6]
    let κ : Fin k → ℝ := ![1, 1 / 2]
    let f := gvmSpectralDensity σ μ κ
    let hf := isSpectralDensity_gvmSpectralDensity (by norm_num : (0 : ℝ) < σ)
      (by omega : 1 ≤ k) μ κ
    let ψ := acvfOfSpectral f
    let hψ := isPositiveDefiniteSub_acvfOfSpectral hf
    let ψ_vals : Fin k → ℂ := fun r => ψ ((r.1 : ℤ) + 1)
    let P := radSymmGaussianLaw ψ hψ
    let X := radSymmGaussianSeries
    let p := TauCeti.Probability.multivariateGaussianPDFReal 0 (sigmaK ψ k)
    (sigmaK ψ k).PosDef ∧
      0 < (sigmaK ψ k).det ∧
      (sigmaK (constraintACVF σ ψ_vals) k).PosDef ∧
      (∀ t, Measurable (X t)) ∧
      (∀ t, MemLp (X t) 2 P) ∧
      (∀ t, ∫ ω, X t ω ∂P = 0) ∧
      (∀ t s, ∫ ω, X t ω * conj (X s ω) ∂P = ψ (t - s)) ∧
      (∀ t s, ∫ ω, X t ω * X s ω ∂P = 0) ∧
      ψ 0 = (σ ^ 2 : ℂ) ∧
      (∀ r : Fin k, ψ ((r.1 : ℤ) + 1) = ψ_vals r) ∧
      InformationTheory.IsProbabilityDensity p ∧
      P.map (doubleVec X (fun l : Fin (k + 1) => (l.1 : ℤ) + 1)) =
        volume.withDensity (fun x => ENNReal.ofReal (p x)) ∧
      Integrable (fun x => p x * Real.log (p x)) volume ∧
      InformationTheory.shannonDiffEntropy p =
        (1 + Real.log (2 * π)) * (1 + (k : ℝ)) + 2⁻¹ * Real.log (sigmaK ψ k).det := by
  intro σ k μ κ f hf ψ hψ ψ_vals P X p
  have _ : IsProbabilityMeasure P := isProbabilityMeasure_radSymmGaussianLaw ψ hψ
  have hpos_f : ∀ θ : ℝ, 0 < f θ := fun θ => by
    dsimp only [f]
    rw [gvmSpectralDensity_def]
    exact mul_pos (by positivity) (gvmCircularDensity_pos μ κ θ)
  have hpos_S : (sigmaK ψ k).PosDef := posDef_sigmaK_of_strictPos_spectralDensity hf hpos_f k
  have hS_eq : sigmaK ψ k = sigmaK (constraintACVF σ ψ_vals) k :=
    sigmaK_eq_constraintACVF (acvfOfSpectral_neg hf) (acvfOfSpectral_zero hf) fun _ => rfl
  have hpos_C : (sigmaK (constraintACVF σ ψ_vals) k).PosDef := hS_eq ▸ hpos_S
  have h2 := theorem_t200_part2 hψ hpos_S
  have hlaw_eq : P.map (doubleVec X (fun l : Fin (k + 1) => (l.1 : ℤ) + 1)) =
      volume.withDensity (fun x => ENNReal.ofReal (p x)) := h2.2.2.2.2.2.1
  have hp_meas : Measurable p :=
    TauCeti.Probability.measurable_multivariateGaussianPDFReal 0 (sigmaK ψ k)
  have hp_nonneg : ∀ x, 0 ≤ p x :=
    TauCeti.Probability.multivariateGaussianPDFReal_nonneg 0 (sigmaK ψ k)
  have hp_prob : IsProbabilityMeasure (volume.withDensity (fun x => ENNReal.ofReal (p x))) := by
    rw [← hlaw_eq]
    exact (Measure.isProbabilityMeasure_map_iff
      (measurable_doubleVec measurable_radSymmGaussianSeries _).aemeasurable).2 ‹_›
  have hp_lint : ∫⁻ x, ENNReal.ofReal (p x) = 1 := by
    have h1 := hp_prob.measure_univ
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ] at h1
    exact h1
  have hp_int : Integrable p volume := by
    have hone : Integrable (fun _ : EuclideanSpace ℝ (Fin (k + 1) ⊕ Fin (k + 1)) => (1 : ℝ))
        (volume.withDensity (fun x => ENNReal.ofReal (p x))) := integrable_const 1
    rw [integrable_withDensity_iff hp_meas.ennreal_ofReal
      (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)] at hone
    refine hone.congr (Eventually.of_forall fun x => ?_)
    simp [ENNReal.toReal_ofReal (hp_nonneg x)]
  have hp_integral : ∫ x, p x = 1 := by
    rw [← ENNReal.toReal_one, ← hp_lint,
      ← ofReal_integral_eq_lintegral_ofReal hp_int (Eventually.of_forall hp_nonneg),
      ENNReal.toReal_ofReal (integral_nonneg hp_nonneg)]
  have hp_dens : InformationTheory.IsProbabilityDensity p :=
    (InformationTheory.isProbabilityDensity_iff).2 ⟨hp_nonneg, hp_int, hp_integral⟩
  refine ⟨hpos_S, hpos_S.det_pos, hpos_C, measurable_radSymmGaussianSeries,
    memLp_radSymmGaussianSeries ψ hψ, h2.1, h2.2.1, h2.2.2.1,
    acvfOfSpectral_zero hf, fun _ => rfl, hp_dens, hlaw_eq,
    integrable_mul_log_multivariateGaussianPDFReal 0 hpos_S, h2.2.2.2.2.2.2⟩

end Papers.arxiv_2101_08529

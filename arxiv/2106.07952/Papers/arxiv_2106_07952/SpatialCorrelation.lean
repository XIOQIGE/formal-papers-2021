module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Placido Mursia, Italo Atzeni, Laura
   Cottatellucci, David Gesbert, "Enforcing Statistical Orthogonality in Massive MIMO Systems
   via Covariance Shaping", arXiv:2106.07952 (v2), https://arxiv.org/abs/2106.07952. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.GeneralizedRayleigh
public import Papers.arxiv_2106_07952.SystemModel
public import TauCeti.Probability.Distributions.Gaussian.ProperComplex.MixedMoments

import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Distributions.Gaussian.Fernique

/-!
# Inter-UE Interference, Spatial Correlation Metric, and Kronecker Channel Invariance

Formalizes the pairwise inter-UE interference metric `Ω(v_k, v_j)`, its variance `δ(v_k, v_j)`
measuring spatial correlation between covariance-shaped effective channels, the block-covariance
expansion of `δ(v_k, v_j)`, and its invariance under the Kronecker channel model in Section IV of
Mursia, Atzeni, Cottatellucci, and Gesbert (`arXiv:2106.07952v2`):

1. **Inter-UE interference and spatial correlation**: normalized inner product
   `interUEInterference` (`Ω(v_k, v_j)`) and normalized effective-covariance inner product
   `spatialCorrelation` (`δ(v_k, v_j)`).
2. **Exact second-moment derivation**: zero mean (`integral_interUEInterference_prod_eq_zero`) and
   exact variance `Var[Ω(v_k, v_j)] = δ(v_k, v_j)`
   (`integral_norm_sq_interUEInterference_prod_eq_spatialCorrelation`) under independent proper
   complex Gaussian effective channels `CN(0, PhiBar_k(v_k))` and `CN(0, PhiBar_j(v_j))`.
3. **Analytical properties and block decomposition**: `[0, 1]` bounds (`spatialCorrelation_nonneg`,
   `spatialCorrelation_le_one`), exact statistical orthogonality characterization
   `δ(v_k, v_j) = 0 ↔ PhiBar_k(v_k) * PhiBar_j(v_j) = 0` (`spatialCorrelation_eq_zero_iff`),
   symmetry (`spatialCorrelation_symm`), nonzero complex scale invariance (`effCov_smul`,
   `spatialCorrelation_smul_left`, `spatialCorrelation_smul_right`), and block-covariance
   expansion (`trace_effCov_mul_effCov_eq_block_sum`, `spatialCorrelation_eq_block_sum`).
4. **Kronecker channel model invariance**: under `Σ_k = T_kᵀ ⊗ R_k`, the effective covariance
   scales as `PhiBar_k(v_k) = (v_kᴴ R_k v_k) T_k` (`effCov_kroneckerChannelCov`) and
   `δ(v_k, v_j) = tr(T_k T_j) / (tr(T_k) tr(T_j))` is independent of `(v_k, v_j)`
   (`spatialCorrelation_kronecker_eq`).

## Main declarations

- `Papers.arxiv_2106_07952.interUEInterference`,
  `Papers.arxiv_2106_07952.interUEInterference_def`,
  `Papers.arxiv_2106_07952.interUEInterference_eq_of_effChannelHerm`.
- `Papers.arxiv_2106_07952.spatialCorrelation`,
  `Papers.arxiv_2106_07952.spatialCorrelation_def`.
- `Papers.arxiv_2106_07952.integral_interUEInterference_prod_eq_zero`,
  `Papers.arxiv_2106_07952.integral_norm_sq_interUEInterference_prod_eq_spatialCorrelation`.
- `Papers.arxiv_2106_07952.spatialCorrelation_nonneg`,
  `Papers.arxiv_2106_07952.spatialCorrelation_le_one`,
  `Papers.arxiv_2106_07952.spatialCorrelation_eq_zero_iff`,
  `Papers.arxiv_2106_07952.spatialCorrelation_symm`,
  `Papers.arxiv_2106_07952.effCov_smul`,
  `Papers.arxiv_2106_07952.spatialCorrelation_smul_left`,
  `Papers.arxiv_2106_07952.spatialCorrelation_smul_right`,
  `Papers.arxiv_2106_07952.trace_effCov_mul_effCov_eq_block_sum`,
  `Papers.arxiv_2106_07952.spatialCorrelation_eq_block_sum`.
- `Papers.arxiv_2106_07952.kroneckerChannelCov`,
  `Papers.arxiv_2106_07952.kroneckerChannelCov_def`,
  `Papers.arxiv_2106_07952.kroneckerChannelCov_apply`,
  `Papers.arxiv_2106_07952.effCov_kroneckerChannelCov`,
  `Papers.arxiv_2106_07952.spatialCorrelation_kronecker_eq`.

## Source correspondence

`arXiv:2106.07952v2`, Section IV:
- Eq. (20) (`Ω(v_k, v_j)`): `interUEInterference`,
  `interUEInterference_eq_of_effChannelHerm`.
- Eqs. (22)–(26) (`δ(v_k, v_j)`): `spatialCorrelation`, `integral_interUEInterference_prod_eq_zero`,
  `integral_norm_sq_interUEInterference_prod_eq_spatialCorrelation`,
  `trace_effCov_mul_effCov_eq_block_sum`, `spatialCorrelation_eq_block_sum`,
  `spatialCorrelation_eq_zero_iff`.
- Section IV.A ("Kronecker Channel Model", Eqs. (30)–(32)): `kroneckerChannelCov`,
  `effCov_kroneckerChannelCov`, `spatialCorrelation_kronecker_eq`.
-/

public section

open MeasureTheory ProbabilityTheory TauCeti.Probability
open scoped ComplexOrder InnerProductSpace Kronecker Matrix

namespace Papers.arxiv_2106_07952

section InterUEInterferenceAndMetric

variable {M N : ℕ}

/-- Normalized inter-UE interference `Ω(v_k, v_j)` between UEs `k` and `j` after applying
covariance shaping vectors `v_k` and `v_j`. -/
noncomputable def interUEInterference
    (Cov_k Cov_j : Matrix (Fin M × Fin N) (Fin M × Fin N) ℂ)
    (v_k v_j : EuclideanSpace ℂ (Fin N))
    (H_k H_j : Matrix (Fin N) (Fin M) ℂ) : ℂ :=
  (∑ m : Fin M, effChannel v_k H_k m * star (effChannel v_j H_j m)) /
    ((Real.sqrt ((effCov Cov_k v_k).trace.re * (effCov Cov_j v_j).trace.re) : ℝ) : ℂ)

/-- Definitional unfolding of `interUEInterference`. -/
theorem interUEInterference_def
    (Cov_k Cov_j : Matrix (Fin M × Fin N) (Fin M × Fin N) ℂ)
    (v_k v_j : EuclideanSpace ℂ (Fin N))
    (H_k H_j : Matrix (Fin N) (Fin M) ℂ) :
    interUEInterference Cov_k Cov_j v_k v_j H_k H_j =
      (∑ m : Fin M, effChannel v_k H_k m * star (effChannel v_j H_j m)) /
        ((Real.sqrt ((effCov Cov_k v_k).trace.re * (effCov Cov_j v_j).trace.re) : ℝ) : ℂ) := by
  rfl

/-- Representation of `interUEInterference` in terms of the Hermitian-transposed effective
channel vectors `gBarHerm_k m = star (effChannel v_k H_k m)`, which follow
`properComplexGaussianMeasure 0 (effCov Cov_k v_k)`. -/
theorem interUEInterference_eq_of_effChannelHerm
    (Cov_k Cov_j : Matrix (Fin M × Fin N) (Fin M × Fin N) ℂ)
    (v_k v_j : EuclideanSpace ℂ (Fin N))
    (H_k H_j : Matrix (Fin N) (Fin M) ℂ) :
    let gBarHerm_k : Fin M → ℂ := fun m ↦ star (effChannel v_k H_k m)
    let gBarHerm_j : Fin M → ℂ := fun m ↦ star (effChannel v_j H_j m)
    interUEInterference Cov_k Cov_j v_k v_j H_k H_j =
      (∑ m : Fin M, star (gBarHerm_k m) * gBarHerm_j m) /
        ((Real.sqrt ((effCov Cov_k v_k).trace.re * (effCov Cov_j v_j).trace.re) : ℝ) : ℂ) := by
  intro gBarHerm_k gBarHerm_j
  simp only [interUEInterference_def, gBarHerm_k, gBarHerm_j, star_star]

/-- Spatial correlation metric `δ(v_k, v_j) = tr(PhiBar_k(v_k) PhiBar_j(v_j)) /
(tr(PhiBar_k(v_k)) tr(PhiBar_j(v_j)))` measuring the variance of `Ω(v_k, v_j)`. -/
noncomputable def spatialCorrelation
    (Cov_k Cov_j : Matrix (Fin M × Fin N) (Fin M × Fin N) ℂ)
    (v_k v_j : EuclideanSpace ℂ (Fin N)) : ℝ :=
  (effCov Cov_k v_k * effCov Cov_j v_j).trace.re /
    ((effCov Cov_k v_k).trace.re * (effCov Cov_j v_j).trace.re)

/-- Definitional unfolding of `spatialCorrelation`. -/
theorem spatialCorrelation_def
    (Cov_k Cov_j : Matrix (Fin M × Fin N) (Fin M × Fin N) ℂ)
    (v_k v_j : EuclideanSpace ℂ (Fin N)) :
    spatialCorrelation Cov_k Cov_j v_k v_j =
      (effCov Cov_k v_k * effCov Cov_j v_j).trace.re /
        ((effCov Cov_k v_k).trace.re * (effCov Cov_j v_j).trace.re) := by
  rfl

private lemma integrable_eval_properComplexGaussian (C : Matrix (Fin M) (Fin M) ℂ) (m : Fin M) :
    Integrable (fun w : Fin M → ℂ ↦ w m) (properComplexGaussianMeasure 0 C) :=
  (memLp_apply_properComplexGaussianMeasure (0 : Fin M → ℂ) C m 1 ENNReal.one_ne_top).integrable
    le_rfl

private lemma integrable_star_eval_properComplexGaussian (C : Matrix (Fin M) (Fin M) ℂ)
    (m : Fin M) :
    Integrable (fun w : Fin M → ℂ ↦ star (w m)) (properComplexGaussianMeasure 0 C) :=
  ((memLp_apply_properComplexGaussianMeasure (0 : Fin M → ℂ) C m 1
    ENNReal.one_ne_top).star).integrable le_rfl

/-- Under independent zero-mean proper complex Gaussian effective channels, the normalized
inter-UE interference `Ω(v_k, v_j)` has zero mean. -/
theorem integral_interUEInterference_prod_eq_zero
    (Cov_k Cov_j : Matrix (Fin M × Fin N) (Fin M × Fin N) ℂ)
    (v_k v_j : EuclideanSpace ℂ (Fin N)) :
    (∫ p : (Fin M → ℂ) × (Fin M → ℂ),
      (∑ m : Fin M, star (p.1 m) * p.2 m) /
        ((Real.sqrt ((effCov Cov_k v_k).trace.re * (effCov Cov_j v_j).trace.re) : ℝ) : ℂ)
      ∂((properComplexGaussianMeasure (0 : Fin M → ℂ) (effCov Cov_k v_k)).prod
        (properComplexGaussianMeasure (0 : Fin M → ℂ) (effCov Cov_j v_j)))) = 0 := by
  let μk := properComplexGaussianMeasure (0 : Fin M → ℂ) (effCov Cov_k v_k)
  let μj := properComplexGaussianMeasure (0 : Fin M → ℂ) (effCov Cov_j v_j)
  let c : ℂ := ((Real.sqrt ((effCov Cov_k v_k).trace.re * (effCov Cov_j v_j).trace.re) : ℝ) : ℂ)
  change (∫ p : (Fin M → ℂ) × (Fin M → ℂ), (∑ m : Fin M, star (p.1 m) * p.2 m) / c
    ∂(μk.prod μj)) = 0
  have hint_m : ∀ m : Fin M,
      Integrable (fun p : (Fin M → ℂ) × (Fin M → ℂ) ↦ star (p.1 m) * p.2 m) (μk.prod μj) :=
    fun m ↦ (integrable_star_eval_properComplexGaussian (effCov Cov_k v_k) m).mul_prod
      (integrable_eval_properComplexGaussian (effCov Cov_j v_j) m)
  rw [integral_div, integral_finsetSum Finset.univ (fun m _ ↦ hint_m m)]
  have hzero : ∀ m : Fin M,
      (∫ p : (Fin M → ℂ) × (Fin M → ℂ), star (p.1 m) * p.2 m ∂(μk.prod μj)) = 0 := by
    intro m
    rw [integral_prod_mul (f := fun w : Fin M → ℂ ↦ star (w m)) (g := fun w : Fin M → ℂ ↦ w m)]
    have hj : (∫ w : Fin M → ℂ, w m ∂μj) = 0 := by
      let L : (Fin M → ℂ) →L[ℝ] ℂ :=
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin M ↦ ℂ) m
      change ∫ w : Fin M → ℂ, L w ∂μj = 0
      rw [L.integral_comp_id_comm IsGaussian.integrable_id,
        integral_id_properComplexGaussianMeasure]
      rfl
    rw [hj, mul_zero]
  simp_rw [hzero]
  rw [Finset.sum_const_zero, zero_div]

/-- **Exact Variance Identity `Var[Ω(v_k, v_j)] = δ(v_k, v_j)`**: for positive-semidefinite
covariances `Σ_k, Σ_j` with positive normalization denominator, the expected squared modulus of
`Ω(v_k, v_j)` under independent proper complex Gaussian effective channels equals
`spatialCorrelation Cov_k Cov_j v_k v_j`. -/
theorem integral_norm_sq_interUEInterference_prod_eq_spatialCorrelation
    {Cov_k Cov_j : Matrix (Fin M × Fin N) (Fin M × Fin N) ℂ}
    (hCovk : Cov_k.PosSemidef) (hCovj : Cov_j.PosSemidef)
    {v_k v_j : EuclideanSpace ℂ (Fin N)}
    (hden : 0 < (effCov Cov_k v_k).trace.re * (effCov Cov_j v_j).trace.re) :
    (∫ p : (Fin M → ℂ) × (Fin M → ℂ),
      ‖(∑ m : Fin M, star (p.1 m) * p.2 m) /
        ((Real.sqrt ((effCov Cov_k v_k).trace.re * (effCov Cov_j v_j).trace.re) : ℝ) : ℂ)‖ ^ 2
      ∂((properComplexGaussianMeasure (0 : Fin M → ℂ) (effCov Cov_k v_k)).prod
        (properComplexGaussianMeasure (0 : Fin M → ℂ) (effCov Cov_j v_j)))) =
      spatialCorrelation Cov_k Cov_j v_k v_j := by
  let Φk := effCov Cov_k v_k
  let Φj := effCov Cov_j v_j
  let μk := properComplexGaussianMeasure (0 : Fin M → ℂ) Φk
  let μj := properComplexGaussianMeasure (0 : Fin M → ℂ) Φj
  let r : ℝ := Real.sqrt (Φk.trace.re * Φj.trace.re)
  have hr_pos : 0 < r := Real.sqrt_pos.mpr hden
  have hr_sq : r ^ 2 = Φk.trace.re * Φj.trace.re := Real.sq_sqrt hden.le
  have hΦk_psd : Φk.PosSemidef := effCov_posSemidef hCovk v_k
  have hΦj_psd : Φj.PosSemidef := effCov_posSemidef hCovj v_j
  have hpoint : ∀ p : (Fin M → ℂ) × (Fin M → ℂ),
      ‖(∑ m : Fin M, star (p.1 m) * p.2 m) / (r : ℂ)‖ ^ 2 =
        (∑ m : Fin M, ∑ n : Fin M,
          (star (p.1 m) * p.1 n) * (p.2 m * star (p.2 n))).re / r ^ 2 := by
    intro p
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hr_pos.le, div_pow]
    congr 1
    have hnormSq : ‖∑ m : Fin M, star (p.1 m) * p.2 m‖ ^ 2 =
        ((∑ m : Fin M, star (p.1 m) * p.2 m) *
          star (∑ n : Fin M, star (p.1 n) * p.2 n)).re := by
      rw [← Complex.normSq_eq_norm_sq, RCLike.star_def, Complex.mul_conj, Complex.ofReal_re]
    rw [hnormSq]
    congr 1
    simp only [star_sum, star_mul', star_star, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun n _ ↦ ?_
    ring
  have hint_k : ∀ m n : Fin M,
      Integrable (fun w : Fin M → ℂ ↦ star (w m) * w n) μk := by
    intro m n
    have h1 := (integrable_mul_conj_sub_properComplexGaussianMeasure (0 : Fin M → ℂ) Φk n m)
    simpa [mul_comm] using h1
  have hint_j : ∀ m n : Fin M,
      Integrable (fun w : Fin M → ℂ ↦ w m * star (w n)) μj := by
    intro m n
    simpa using integrable_mul_conj_sub_properComplexGaussianMeasure (0 : Fin M → ℂ) Φj m n
  have hint_mn : ∀ m n : Fin M,
      Integrable (fun p : (Fin M → ℂ) × (Fin M → ℂ) ↦
        (star (p.1 m) * p.1 n) * (p.2 m * star (p.2 n))) (μk.prod μj) :=
    fun m n ↦ (hint_k m n).mul_prod (hint_j m n)
  have hint_sum : Integrable (fun p : (Fin M → ℂ) × (Fin M → ℂ) ↦
      ∑ m : Fin M, ∑ n : Fin M, (star (p.1 m) * p.1 n) * (p.2 m * star (p.2 n))) (μk.prod μj) :=
    integrable_finsetSum Finset.univ fun m _ ↦
      integrable_finsetSum Finset.univ fun n _ ↦ hint_mn m n
  change (∫ p : (Fin M → ℂ) × (Fin M → ℂ),
    ‖(∑ m : Fin M, star (p.1 m) * p.2 m) / (r : ℂ)‖ ^ 2 ∂(μk.prod μj)) =
    spatialCorrelation Cov_k Cov_j v_k v_j
  simp_rw [hpoint]
  have hre := Complex.reCLM.integral_comp_comm hint_sum
  simp only [Complex.reCLM_apply] at hre
  rw [integral_div, hre,
    integral_finsetSum Finset.univ (fun m _ ↦
      integrable_finsetSum Finset.univ fun n _ ↦ hint_mn m n)]
  have hterm : ∀ m n : Fin M,
      (∫ p : (Fin M → ℂ) × (Fin M → ℂ),
        (star (p.1 m) * p.1 n) * (p.2 m * star (p.2 n)) ∂(μk.prod μj)) = Φk n m * Φj m n := by
    intro m n
    rw [integral_prod_mul (f := fun w : Fin M → ℂ ↦ star (w m) * w n)
      (g := fun w : Fin M → ℂ ↦ w m * star (w n))]
    have hk_eq : (∫ w : Fin M → ℂ, star (w m) * w n ∂μk) = Φk n m := by
      have h0 := integral_mul_conj_sub_properComplexGaussianMeasure (0 : Fin M → ℂ) hΦk_psd n m
      simpa [mul_comm] using h0
    have hj_eq : (∫ w : Fin M → ℂ, w m * star (w n) ∂μj) = Φj m n := by
      simpa using integral_mul_conj_sub_properComplexGaussianMeasure (0 : Fin M → ℂ) hΦj_psd m n
    rw [hk_eq, hj_eq]
  have hinner : ∀ m : Fin M,
      (∫ p : (Fin M → ℂ) × (Fin M → ℂ),
        ∑ n : Fin M, (star (p.1 m) * p.1 n) * (p.2 m * star (p.2 n)) ∂(μk.prod μj)) =
        ∑ n : Fin M, Φk n m * Φj m n := fun m ↦ by
    rw [integral_finsetSum Finset.univ fun n _ ↦ hint_mn m n]
    simp_rw [hterm]
  simp_rw [hinner]
  have htr_eq : (∑ m : Fin M, ∑ n : Fin M, Φk n m * Φj m n) = (Φk * Φj).trace := by
    rw [Finset.sum_comm]
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
  rw [htr_eq, hr_sq, spatialCorrelation_def]

end InterUEInterferenceAndMetric

section SpatialCorrelationProperties

variable {M N : ℕ}

private lemma effCov_trace_re_nonneg {Cov : Matrix (Fin M × Fin N) (Fin M × Fin N) ℂ}
    (hCov : Cov.PosSemidef) (v : EuclideanSpace ℂ (Fin N)) :
    0 ≤ (effCov Cov v).trace.re := by
  have h := Matrix.PosSemidef.one.re_trace_mul_nonneg (effCov_posSemidef hCov v)
  simpa using h

/-- `spatialCorrelation` is always nonnegative for positive-semidefinite channel covariances. -/
theorem spatialCorrelation_nonneg
    {Cov_k Cov_j : Matrix (Fin M × Fin N) (Fin M × Fin N) ℂ}
    (hCovk : Cov_k.PosSemidef) (hCovj : Cov_j.PosSemidef)
    (v_k v_j : EuclideanSpace ℂ (Fin N)) :
    0 ≤ spatialCorrelation Cov_k Cov_j v_k v_j := by
  rw [spatialCorrelation_def]
  exact div_nonneg ((effCov_posSemidef hCovk v_k).re_trace_mul_nonneg (effCov_posSemidef hCovj v_j))
    (mul_nonneg (effCov_trace_re_nonneg hCovk v_k) (effCov_trace_re_nonneg hCovj v_j))

/-- `spatialCorrelation` is bounded above by `1` for positive-semidefinite channel covariances. -/
theorem spatialCorrelation_le_one
    {Cov_k Cov_j : Matrix (Fin M × Fin N) (Fin M × Fin N) ℂ}
    (hCovk : Cov_k.PosSemidef) (hCovj : Cov_j.PosSemidef)
    (v_k v_j : EuclideanSpace ℂ (Fin N)) :
    spatialCorrelation Cov_k Cov_j v_k v_j ≤ 1 := by
  rw [spatialCorrelation_def]
  have hden_nonneg : 0 ≤ (effCov Cov_k v_k).trace.re * (effCov Cov_j v_j).trace.re :=
    mul_nonneg (effCov_trace_re_nonneg hCovk v_k) (effCov_trace_re_nonneg hCovj v_j)
  rcases eq_or_lt_of_le hden_nonneg with hzero | hpos
  · rw [← hzero, div_zero]; exact zero_le_one
  · rw [div_le_one hpos]
    exact (effCov_posSemidef hCovk v_k).re_trace_mul_le_trace_mul_trace
      (effCov_posSemidef hCovj v_j)

/-- **Statistical Orthogonality Characterization**: when the trace denominator is positive,
`δ(v_k, v_j) = 0` holds if and only if `PhiBar_k(v_k) * PhiBar_j(v_j) = 0`. -/
theorem spatialCorrelation_eq_zero_iff
    {Cov_k Cov_j : Matrix (Fin M × Fin N) (Fin M × Fin N) ℂ}
    (hCovk : Cov_k.PosSemidef) (hCovj : Cov_j.PosSemidef)
    {v_k v_j : EuclideanSpace ℂ (Fin N)}
    (hden : 0 < (effCov Cov_k v_k).trace.re * (effCov Cov_j v_j).trace.re) :
    spatialCorrelation Cov_k Cov_j v_k v_j = 0 ↔ effCov Cov_k v_k * effCov Cov_j v_j = 0 := by
  have hΦk := effCov_posSemidef hCovk v_k
  have hΦj := effCov_posSemidef hCovj v_j
  rw [spatialCorrelation_def, div_eq_zero_iff, or_iff_left hden.ne',
    ← hΦk.trace_eq_zero_iff_mul_eq_zero hΦj]
  refine ⟨fun h ↦ ?_, fun h ↦ by simp [h]⟩
  rw [← hΦk.ofReal_re_trace_mul hΦj]
  simpa [RCLike.re_to_complex] using congrArg ((↑) : ℝ → ℂ) h

/-- Symmetry `δ(v_k, v_j) = δ(v_j, v_k)` of the spatial correlation metric. -/
theorem spatialCorrelation_symm
    (Cov_k Cov_j : Matrix (Fin M × Fin N) (Fin M × Fin N) ℂ)
    (v_k v_j : EuclideanSpace ℂ (Fin N)) :
    spatialCorrelation Cov_k Cov_j v_k v_j = spatialCorrelation Cov_j Cov_k v_j v_k := by
  simp only [spatialCorrelation_def, Matrix.trace_mul_comm (effCov Cov_k v_k) (effCov Cov_j v_j),
    mul_comm (effCov Cov_k v_k).trace.re]

/-- Scaling `v` by a complex scalar `c` scales `effCov Cov v` by `‖c‖ ^ 2`. -/
theorem effCov_smul (Cov : Matrix (Fin M × Fin N) (Fin M × Fin N) ℂ)
    (c : ℂ) (v : EuclideanSpace ℂ (Fin N)) :
    effCov Cov (c • v) = ((‖c‖ ^ 2 : ℝ) : ℂ) • effCov Cov v := by
  ext m n
  simp only [effCov_apply, PiLp.smul_apply, smul_eq_mul, Matrix.smul_apply]
  have hcc : star c * c = ((‖c‖ ^ 2 : ℝ) : ℂ) := by
    rw [mul_comm, RCLike.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [star_mul', ← hcc]
  ring

/-- Left invariance of `spatialCorrelation` under nonzero complex scalar multiplication. -/
theorem spatialCorrelation_smul_left
    (Cov_k Cov_j : Matrix (Fin M × Fin N) (Fin M × Fin N) ℂ)
    {c : ℂ} (hc : c ≠ 0) (v_k v_j : EuclideanSpace ℂ (Fin N)) :
    spatialCorrelation Cov_k Cov_j (c • v_k) v_j = spatialCorrelation Cov_k Cov_j v_k v_j := by
  simp only [spatialCorrelation_def, effCov_smul, Matrix.smul_mul, Matrix.trace_smul,
    smul_eq_mul, Complex.re_ofReal_mul]
  have hsq : ‖c‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hc)
  rw [mul_assoc, mul_div_mul_left _ _ hsq]

/-- Right invariance of `spatialCorrelation` under nonzero complex scalar multiplication. -/
theorem spatialCorrelation_smul_right
    (Cov_k Cov_j : Matrix (Fin M × Fin N) (Fin M × Fin N) ℂ)
    (v_k : EuclideanSpace ℂ (Fin N)) {c : ℂ} (hc : c ≠ 0) (v_j : EuclideanSpace ℂ (Fin N)) :
    spatialCorrelation Cov_k Cov_j v_k (c • v_j) = spatialCorrelation Cov_k Cov_j v_k v_j := by
  rw [spatialCorrelation_symm, spatialCorrelation_smul_left Cov_j Cov_k hc, spatialCorrelation_symm]

/-- Block-covariance trace expansion `tr(PhiBar_k(v_k) PhiBar_j(v_j)) =
∑_{m, n} (v_kᴴ Σ_{k,mn} v_k) (v_jᴴ Σ_{j,mn}ᴴ v_j)` for Hermitian `Σ_j`. -/
theorem trace_effCov_mul_effCov_eq_block_sum
    (Cov_k : Matrix (Fin M × Fin N) (Fin M × Fin N) ℂ)
    {Cov_j : Matrix (Fin M × Fin N) (Fin M × Fin N) ℂ} (hCovj : Cov_j.IsHermitian)
    (v_k v_j : EuclideanSpace ℂ (Fin N)) :
    (effCov Cov_k v_k * effCov Cov_j v_j).trace =
      ∑ m : Fin M, ∑ n : Fin M,
        (star v_k.ofLp ⬝ᵥ covBlock Cov_k m n *ᵥ v_k.ofLp) *
          (star v_j.ofLp ⬝ᵥ (covBlock Cov_j m n)ᴴ *ᵥ v_j.ofLp) := by
  have hentry : ∀ (Cov : Matrix (Fin M × Fin N) (Fin M × Fin N) ℂ)
      (v : EuclideanSpace ℂ (Fin N)) (a b : Fin M),
      effCov Cov v a b = star v.ofLp ⬝ᵥ covBlock Cov b a *ᵥ v.ofLp := by
    intro Cov v a b
    simp only [effCov_apply, dotProduct, Matrix.mulVec, covBlock_apply, Pi.star_apply,
      Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun l _ ↦ by ring
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, hentry]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun n _ ↦ ?_
  rw [covBlock_conjTranspose hCovj m n]

/-- Block-covariance expansion of `spatialCorrelation Cov_k Cov_j v_k v_j` (`eq:delta_kj`). -/
theorem spatialCorrelation_eq_block_sum
    (Cov_k : Matrix (Fin M × Fin N) (Fin M × Fin N) ℂ)
    {Cov_j : Matrix (Fin M × Fin N) (Fin M × Fin N) ℂ} (hCovj : Cov_j.IsHermitian)
    (v_k v_j : EuclideanSpace ℂ (Fin N)) :
    spatialCorrelation Cov_k Cov_j v_k v_j =
      (∑ m : Fin M, ∑ n : Fin M,
        (star v_k.ofLp ⬝ᵥ covBlock Cov_k m n *ᵥ v_k.ofLp) *
          (star v_j.ofLp ⬝ᵥ (covBlock Cov_j m n)ᴴ *ᵥ v_j.ofLp)).re /
        ((star v_k.ofLp ⬝ᵥ ueCovariance Cov_k *ᵥ v_k.ofLp).re *
          (star v_j.ofLp ⬝ᵥ ueCovariance Cov_j *ᵥ v_j.ofLp).re) := by
  rw [spatialCorrelation_def, trace_effCov_mul_effCov_eq_block_sum Cov_k hCovj v_k v_j,
    trace_effCov, trace_effCov]

end SpatialCorrelationProperties

section KroneckerChannelModel

variable {M N : ℕ}

/-- Kronecker-structured channel covariance `Σ_k = T_kᵀ ⊗ R_k` built from BS-side covariance `T`
and UE-side covariance `R`. -/
def kroneckerChannelCov (T : Matrix (Fin M) (Fin M) ℂ) (R : Matrix (Fin N) (Fin N) ℂ) :
    Matrix (Fin M × Fin N) (Fin M × Fin N) ℂ :=
  Tᵀ ⊗ₖ R

/-- Definitional unfolding of `kroneckerChannelCov`. -/
theorem kroneckerChannelCov_def (T : Matrix (Fin M) (Fin M) ℂ) (R : Matrix (Fin N) (Fin N) ℂ) :
    kroneckerChannelCov T R = Tᵀ ⊗ₖ R := by
  rfl

/-- Entrywise evaluation of `kroneckerChannelCov`. -/
@[simp] theorem kroneckerChannelCov_apply (T : Matrix (Fin M) (Fin M) ℂ)
    (R : Matrix (Fin N) (Fin N) ℂ) (m n : Fin M) (i j : Fin N) :
    kroneckerChannelCov T R (m, i) (n, j) = T n m * R i j := by
  simp [kroneckerChannelCov_def]

/-- Under the Kronecker channel covariance `Tᵀ ⊗ R`, the effective channel covariance matrix
satisfies `PhiBar(v) = (vᴴ R v) • T`. -/
theorem effCov_kroneckerChannelCov (T : Matrix (Fin M) (Fin M) ℂ) (R : Matrix (Fin N) (Fin N) ℂ)
    (v : EuclideanSpace ℂ (Fin N)) :
    effCov (kroneckerChannelCov T R) v = (star v.ofLp ⬝ᵥ R *ᵥ v.ofLp) • T := by
  ext m n
  simp only [effCov_apply, kroneckerChannelCov_apply, Matrix.smul_apply, smul_eq_mul,
    dotProduct, Matrix.mulVec, Pi.star_apply, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  ring

private lemma quadForm_isReal_of_isHermitian {R : Matrix (Fin N) (Fin N) ℂ}
    (hR : R.IsHermitian) (v : EuclideanSpace ℂ (Fin N)) :
    ((star v.ofLp ⬝ᵥ R *ᵥ v.ofLp).re : ℂ) = star v.ofLp ⬝ᵥ R *ᵥ v.ofLp := by
  apply Complex.conj_eq_iff_re.mp
  change star (∑ i : Fin N, star (v i) * ∑ j : Fin N, R i j * v j) =
    ∑ i : Fin N, star (v i) * ∑ j : Fin N, R i j * v j
  simp only [star_sum, star_mul', star_star, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  have hRji : star (R j i) = R i j := by
    simpa [Matrix.conjTranspose_apply] using hR.apply i j
  rw [hRji]; ring

/-- **Kronecker Channel Invariance of `δ(v_k, v_j)`**: when `Σ_k = T_kᵀ ⊗ R_k` and
`Σ_j = T_jᵀ ⊗ R_j` with Hermitian `R_k, R_j` and positive quadratic forms `v_kᴴ R_k v_k > 0`,
`v_jᴴ R_j v_j > 0`, the spatial correlation metric simplifies to
`tr(T_k T_j).re / (tr(T_k).re * tr(T_j).re)`, independent of `(v_k, v_j)`. -/
theorem spatialCorrelation_kronecker_eq
    (T_k T_j : Matrix (Fin M) (Fin M) ℂ)
    {R_k R_j : Matrix (Fin N) (Fin N) ℂ}
    (hRk : R_k.IsHermitian) (hRj : R_j.IsHermitian)
    {v_k v_j : EuclideanSpace ℂ (Fin N)}
    (hvk : 0 < (star v_k.ofLp ⬝ᵥ R_k *ᵥ v_k.ofLp).re)
    (hvj : 0 < (star v_j.ofLp ⬝ᵥ R_j *ᵥ v_j.ofLp).re) :
    spatialCorrelation (kroneckerChannelCov T_k R_k) (kroneckerChannelCov T_j R_j) v_k v_j =
      (T_k * T_j).trace.re / (T_k.trace.re * T_j.trace.re) := by
  let rk : ℝ := (star v_k.ofLp ⬝ᵥ R_k *ᵥ v_k.ofLp).re
  let rj : ℝ := (star v_j.ofLp ⬝ᵥ R_j *ᵥ v_j.ofLp).re
  have hrk_coe : (rk : ℂ) = star v_k.ofLp ⬝ᵥ R_k *ᵥ v_k.ofLp :=
    quadForm_isReal_of_isHermitian hRk v_k
  have hrj_coe : (rj : ℂ) = star v_j.ofLp ⬝ᵥ R_j *ᵥ v_j.ofLp :=
    quadForm_isReal_of_isHermitian hRj v_j
  rw [spatialCorrelation_def, effCov_kroneckerChannelCov, effCov_kroneckerChannelCov,
    ← hrk_coe, ← hrj_coe, Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.trace_smul,
    Matrix.trace_smul, Matrix.trace_smul, smul_eq_mul, smul_eq_mul, smul_eq_mul,
    mul_assoc (rk : ℂ) (rj : ℂ), Complex.re_ofReal_mul, Complex.re_ofReal_mul,
    Complex.re_ofReal_mul, Complex.re_ofReal_mul]
  have hmul_ne : rk * rj ≠ 0 := (mul_pos hvk hvj).ne'
  have hnum_eq : rk * (rj * (T_k * T_j).trace.re) = (rk * rj) * (T_k * T_j).trace.re := by ring
  have hden_eq : (rk * T_k.trace.re) * (rj * T_j.trace.re) =
      (rk * rj) * (T_k.trace.re * T_j.trace.re) := by ring
  rw [hnum_eq, hden_eq, mul_div_mul_left _ _ hmul_ne]

end KroneckerChannelModel

end Papers.arxiv_2106_07952

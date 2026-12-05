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

public import PaperLib.Probability.CentralLimitTheorem.MultivariateDelta
public import Mathlib.Probability.IdentDistrib
public import Papers.arxiv_2104_06112.BahadurSlope
public import Papers.arxiv_2104_06112.BenchmarkGenerators
public import Papers.arxiv_2104_06112.Defs

import PaperLib.Probability.CentralLimitTheorem.PolyaSlutsky
import Mathlib.Analysis.Calculus.FDeriv.RestrictScalars
import Mathlib.Probability.Distributions.Gaussian.Fernique
import Mathlib.Probability.Independence.Integration
import Mathlib.Probability.ProductMeasure
import Papers.arxiv_2104_06112.Likelihood
import TauCeti.Probability.Distributions.Gaussian.Affine

/-!
# Quasi-Arithmetic CLT, One-Step Linearization, and Median-Adjusted Equivariance

This module develops shared foundations for the asymptotic normality, asymptotic variance, and
finite-sample equivariance analysis of the quasi-arithmetic and one-step Cauchy estimators in
`arXiv:2104.06112v2` under standard Lean axioms:

* **Complex-Euclidean covariance and measurability API**: Represents complex multiplication on
  `EuclideanSpace ℝ (Fin 2)` via `complexMulMatrix`, relates `TauCeti.covMatrix` trace to
  `complexVariance`, proves the second-moment bias-variance decomposition
  `integral_norm_sub_sq_eq_complexVariance_add`, and establishes Borel measurability of `genInv`,
  `quasiArithEstimator`, `rawCayley`, `oneStepFrom`, and `oneStepEstimator`.
* **Positive affine equivariance of `ProbabilityTheory.centralSampleMedian` and Appendix A law
  invariance (lines 1194–1204)**: On injective tuples of even length `2 * (m + 1)`, the central
  sample median misses all observations and splits centered observations into `m + 1` positive
  and `m + 1` negative values, making `medianAdjustedOneStep uhpLogDomain uhpLog` positive affine
  equivariant and establishing `IdentDistrib` standardization against `cauchyUHP UpperHalfPlane.I`.
* **Central limit theorem for `quasiArithEstimator` (`Y_n`, Section 4, line 350) and
  `oneStepFrom` error bounds**: Proves bivariate Gaussian convergence (`quasiArithGaussianCov`),
  `√n`-consistency, and tightness for `quasiArithEstimator`, together with the local second-order
  Taylor linearization bound `norm_oneStepFrom_sub_linear_le` and the global pointwise bound
  `norm_oneStepFrom_sub_le` across all `y ∈ ℂ`.

## Main declarations

* `Papers.«arxiv-2104.06112».complexMulMatrix`
* `Papers.«arxiv-2104.06112».trace_covMatrix_complexEquivEuclidean`
* `Papers.«arxiv-2104.06112».integral_norm_sub_sq_eq_complexVariance_add`
* `Papers.«arxiv-2104.06112».aemeasurable_oneStepEstimator`
* `Papers.«arxiv-2104.06112».card_lt_and_gt_centralSampleMedian_even`
* `Papers.«arxiv-2104.06112».quasiArithTuple_uhpLog_centered_affine`
* `Papers.«arxiv-2104.06112».oneStepFrom_affine`
* `Papers.«arxiv-2104.06112».medianAdjustedOneStep_uhpLog_affine_of_injective`
* `Papers.«arxiv-2104.06112».identDistrib_medianAdjustedOneStep_uhpLog_standardized`
* `Papers.«arxiv-2104.06112».quasiArithGaussianCov`
* `Papers.«arxiv-2104.06112».integral_norm_sq_quasiArithGaussianCov`
* `Papers.«arxiv-2104.06112».tendstoInDistribution_quasiArithEstimator`
* `Papers.«arxiv-2104.06112».tendsto_quasiArithEstimator_multivariateGaussian`
* `Papers.«arxiv-2104.06112».tendsto_measureReal_quasiArithEstimator_sub_ge`
* `Papers.«arxiv-2104.06112».norm_oneStepFrom_sub_linear_le`
* `Papers.«arxiv-2104.06112».norm_oneStepFrom_sub_le`

## Source correspondence

* Section 4 (`2-LDP-GM-revision.tex`, lines 349–360) & Section 6.3 (lines 872–885):
  `quasiArithEstimator` CLT and `oneStepFrom` linearization and global bounds.
* Appendix A (`2-LDP-GM-revision.tex`, lines 1108–1205):
  `medianAdjustedOneStep_uhpLog_affine_of_injective`,
  `identDistrib_medianAdjustedOneStep_uhpLog_standardized`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2104_06112

open MeasureTheory ProbabilityTheory Complex UpperHalfPlane Filter Topology Set
open scoped ENNReal NNReal Real RealInnerProductSpace

/-! ### Complex-Euclidean Linear Algebra, Variance Identities, and Measurability -/

/-- `2 × 2` real matrix representing complex multiplication `w ↦ c * w` in the standard basis
`complexEquivEuclidean : ℂ ≃L[ℝ] EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def complexMulMatrix (c : ℂ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![c.re, -c.im; c.im, c.re]

theorem complexMulMatrix_def (c : ℂ) :
    complexMulMatrix c = !![c.re, -c.im; c.im, c.re] := by rfl

theorem toEuclideanLin_complexMulMatrix (c w : ℂ) :
    (complexMulMatrix c).toEuclideanLin (complexEquivEuclidean w) =
      complexEquivEuclidean (c * w) := by
  ext i
  fin_cases i <;>
    simp [complexMulMatrix, Matrix.toLpLin_apply, dotProduct, Fin.sum_univ_two] <;>
    ring

theorem complexMulMatrix_mul_transpose (c : ℂ) :
    complexMulMatrix c * (complexMulMatrix c).transpose =
      (‖c‖ ^ 2) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
  have hns : c.re ^ 2 + c.im ^ 2 = ‖c‖ ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]; ring
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [complexMulMatrix, Matrix.mul_apply, Fin.sum_univ_two] <;>
    linarith

/-- Trace of `complexMulMatrix c * S * (complexMulMatrix c)ᵀ` equals `‖c‖² * S.trace`. -/
theorem trace_complexMulMatrix_conj (c : ℂ) (S : Matrix (Fin 2) (Fin 2) ℝ) :
    (complexMulMatrix c * S * (complexMulMatrix c).transpose).trace =
      ‖c‖ ^ 2 * S.trace := by
  rw [Matrix.trace_mul_comm (complexMulMatrix c * S) (complexMulMatrix c).transpose,
    ← Matrix.mul_assoc]
  have htr : (complexMulMatrix c).transpose * complexMulMatrix c =
      (‖c‖ ^ 2) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    have hns : c.re ^ 2 + c.im ^ 2 = ‖c‖ ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]; ring
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [complexMulMatrix, Matrix.mul_apply, Fin.sum_univ_two] <;>
      linarith
  rw [htr, Matrix.smul_mul, Matrix.one_mul, Matrix.trace_smul, smul_eq_mul]

/-- Trace of the Euclidean covariance matrix of `complexEquivEuclidean ∘ Z` equals
`complexVariance Z P`. -/
theorem trace_covMatrix_complexEquivEuclidean {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {Z : Ω → ℂ} (hZ : MemLp Z 2 P) :
    (TauCeti.covMatrix (P.map (fun ω ↦ complexEquivEuclidean (Z ω)))).trace =
      complexVariance Z P := by
  have hE : MemLp (fun ω ↦ complexEquivEuclidean (Z ω)) 2 P :=
    complexEquivEuclidean.toContinuousLinearMap.comp_memLp' hZ
  have hm : AEMeasurable Z P := hZ.aestronglyMeasurable.aemeasurable
  rw [Matrix.trace, Fin.sum_univ_two, Matrix.diag_apply, Matrix.diag_apply,
    ProbabilityTheory.covMatrix_map_apply hE 0 0,
    ProbabilityTheory.covMatrix_map_apply hE 1 1]
  simp only [complexEquivEuclidean_apply_zero, complexEquivEuclidean_apply_one,
    complexVariance_def]
  have hre_self := covariance_self
    (X := fun ω ↦ (Z ω).re) (Complex.continuous_re.measurable.comp_aemeasurable hm)
  have him_self := covariance_self
    (X := fun ω ↦ (Z ω).im) (Complex.continuous_im.measurable.comp_aemeasurable hm)
  rw [hre_self, him_self]

/-- Second-moment decomposition `E[‖Z - c‖²] = complexVariance Z P + ‖E[Z] - c‖²` for any
square-integrable complex random variable `Z` on a probability space. -/
theorem integral_norm_sub_sq_eq_complexVariance_add {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {Z : Ω → ℂ} (hZ : MemLp Z 2 P) (c : ℂ) :
    (∫ ω, ‖Z ω - c‖ ^ 2 ∂P) = complexVariance Z P + ‖(∫ ω, Z ω ∂P) - c‖ ^ 2 := by
  let ZE : Ω → EuclideanSpace ℝ (Fin 2) := fun ω ↦ complexEquivEuclidean (Z ω)
  have hZE : MemLp ZE 2 P := complexEquivEuclidean.toContinuousLinearMap.comp_memLp' hZ
  have hZE_m : AEMeasurable ZE P := hZE.aestronglyMeasurable.aemeasurable
  have hmap_Lp : MemLp id 2 (P.map ZE) :=
    (memLp_map_measure_iff aestronglyMeasurable_id hZE_m).mpr hZE
  have hdec := TauCeti.integral_norm_sub_sq_eq_norm_integral_sub_sq_add_trace_covMatrix
    (P.map ZE) hmap_Lp (complexEquivEuclidean c)
  have hint_lhs : (∫ x, ‖x - complexEquivEuclidean c‖ ^ 2 ∂P.map ZE) =
      ∫ ω, ‖Z ω - c‖ ^ 2 ∂P := by
    have hmap := integral_map (φ := ZE) (f := fun x ↦ ‖x - complexEquivEuclidean c‖ ^ 2)
      hZE_m ((continuous_id.sub continuous_const).norm.pow 2).aestronglyMeasurable
    rw [hmap]
    refine integral_congr_ae (ae_of_all _ fun ω ↦ ?_)
    dsimp [ZE]
    rw [← map_sub, norm_complexEquivEuclidean]
  have hint_mean : (∫ x, x ∂P.map ZE) = complexEquivEuclidean (∫ ω, Z ω ∂P) := by
    have hmap := integral_map (φ := ZE) (f := fun x ↦ x) hZE_m aestronglyMeasurable_id
    rw [hmap]
    exact complexEquivEuclidean.toContinuousLinearMap.integral_comp_comm
      (hZ.integrable one_le_two)
  rw [hint_lhs, hint_mean, ← map_sub, norm_complexEquivEuclidean,
    trace_covMatrix_complexEquivEuclidean hZ] at hdec
  linarith

/-- Scaling law
`complexVariance (fun ω ↦ (r : ℂ) * (Z ω - c)) P = r ^ 2 * complexVariance Z P`. -/
theorem complexVariance_real_mul_sub {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {Z : Ω → ℂ} (hZ : MemLp Z 2 P) (r : ℝ) (c : ℂ) :
    complexVariance (fun ω ↦ (r : ℂ) * (Z ω - c)) P = r ^ 2 * complexVariance Z P := by
  have hre_Lp : MemLp (fun ω ↦ (Z ω).re) 2 P := Complex.reCLM.comp_memLp' hZ
  have him_Lp : MemLp (fun ω ↦ (Z ω).im) 2 P := Complex.imCLM.comp_memLp' hZ
  rw [complexVariance_def, complexVariance_def]
  have hre : (fun ω ↦ ((r : ℂ) * (Z ω - c)).re) = fun ω ↦ r * ((Z ω).re - c.re) := by
    ext ω; simp
  have him : (fun ω ↦ ((r : ℂ) * (Z ω - c)).im) = fun ω ↦ r * ((Z ω).im - c.im) := by
    ext ω; simp
  rw [hre, him, variance_const_mul, variance_const_mul,
    variance_sub_const hre_Lp.aestronglyMeasurable,
    variance_sub_const him_Lp.aestronglyMeasurable, mul_add]

/-- Measurability of `genInv U f` for any quasi-arithmetic generator `f`. -/
theorem IsQuasiArithmeticGenerator.measurable_genInv {α : ℂ} {U : Set ℂ} {f : ℂ → ℂ}
    (hf : IsQuasiArithmeticGenerator α U f) : Measurable (genInv U f) := by
  classical
  let S : Set ℂ := f '' U
  have hopen : IsOpen S := hf.isOpen_image
  have hcont : ContinuousOn (genInv U f) S := hf.continuousOn_genInv
  intro B hB
  have h1 : MeasurableSet (S ∩ genInv U f ⁻¹' B) := by
    refine ((hcont.measurable_piecewise (g := fun _ ↦ (0 : ℂ)) continuousOn_const
      hopen.measurableSet hB).inter hopen.measurableSet).congr ?_
    ext w
    by_cases hw : w ∈ S <;> simp [Set.piecewise, hw, and_comm]
  have h2 : MeasurableSet (Sᶜ ∩ genInv U f ⁻¹' B) := by
    by_cases h0 : (0 : ℂ) ∈ B
    · convert hopen.measurableSet.compl using 1
      ext w; simp only [mem_inter_iff, mem_compl_iff, mem_preimage, and_iff_left_iff_imp]
      intro hw; rw [genInv_of_not_mem_image hw]; exact h0
    · convert MeasurableSet.empty using 1
      ext w; simp only [mem_inter_iff, mem_compl_iff, mem_preimage, mem_empty_iff_false,
        iff_false, not_and]
      intro hw; rw [genInv_of_not_mem_image hw]; exact h0
  have hEq : genInv U f ⁻¹' B = (S ∩ genInv U f ⁻¹' B) ∪ (Sᶜ ∩ genInv U f ⁻¹' B) := by
    ext w; by_cases hw : w ∈ S <;> simp [hw]
  rw [hEq]; exact h1.union h2

/-- Almost-everywhere measurability of `quasiArithEstimator U f X n`. -/
theorem aemeasurable_quasiArithEstimator_of_aemeasurable {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {α : ℂ} {U : Set ℂ} {f : ℂ → ℂ} (hf : IsQuasiArithmeticGenerator α U f)
    {X : ℕ → Ω → ℝ} (hX : ∀ j, AEMeasurable (X j) P) (n : ℕ) :
    AEMeasurable (quasiArithEstimator U f X n) P := by
  have hsum : AEMeasurable (fun ω ↦ ∑ j : Fin n, f (X j.1 ω : ℂ)) P :=
    Finset.aemeasurable_fun_sum Finset.univ fun j _ ↦
      hf.measurable_ofReal.comp_aemeasurable (hX j.1)
  have hmean : AEMeasurable (fun ω ↦ (n : ℂ)⁻¹ * ∑ j : Fin n, f (X j.1 ω : ℂ)) P :=
    hsum.const_mul ((n : ℂ)⁻¹)
  have hfun : quasiArithEstimator U f X n =
      genInv U f ∘ fun ω ↦ (n : ℂ)⁻¹ * ∑ j : Fin n, f (X j.1 ω : ℂ) := by
    ext ω; rw [quasiArithEstimator_apply, Function.comp_apply]
  rw [hfun]
  exact hf.measurable_genInv.comp_aemeasurable hmean

/-- Joint Borel measurability of `rawCayley : ℝ × ℂ → ℂ` (since division by `0` in `ℂ` is
totalized to `0` and the denominator vanishes only on a closed set). -/
theorem measurable_rawCayley_uncurry : Measurable (fun p : ℝ × ℂ ↦ rawCayley p.1 p.2) := by
  have hfun : (fun p : ℝ × ℂ ↦ rawCayley p.1 p.2) =
      fun p : ℝ × ℂ ↦ ((p.1 : ℂ) - p.2) / ((p.1 : ℂ) - starRingEnd ℂ p.2) := by
    ext p; exact rawCayley_apply p.1 p.2
  rw [hfun]
  exact (((Complex.continuous_ofReal.comp continuous_fst).sub continuous_snd).measurable).div
    (((Complex.continuous_ofReal.comp continuous_fst).sub
      (Complex.continuous_conj.comp continuous_snd)).measurable)

/-- Borel measurability of `oneStepFrom` on `(Fin n → ℝ) × ℂ`. -/
theorem measurable_oneStepFrom_uncurry (n : ℕ) :
    Measurable (fun p : (Fin n → ℝ) × ℂ ↦ oneStepFrom p.1 p.2) := by
  have hfun : (fun p : (Fin n → ℝ) × ℂ ↦ oneStepFrom p.1 p.2) =
      fun p ↦ p.2 + (2 * (p.2.im : ℂ) * Complex.I / (n : ℂ)) *
        ∑ j : Fin n, rawCayley (p.1 j) p.2 := by
    ext p; exact oneStepFrom_apply p.1 p.2
  rw [hfun]
  have hsum : Measurable (fun p : (Fin n → ℝ) × ℂ ↦ ∑ j : Fin n, rawCayley (p.1 j) p.2) :=
    Finset.measurable_sum Finset.univ fun j _ ↦ by
      have hpair : Measurable (fun p : (Fin n → ℝ) × ℂ ↦ (p.1 j, p.2)) :=
        ((measurable_pi_apply j).comp measurable_fst).prodMk measurable_snd
      exact measurable_rawCayley_uncurry.comp hpair
  have hcoef : Continuous (fun p : (Fin n → ℝ) × ℂ ↦ 2 * (p.2.im : ℂ) * Complex.I / (n : ℂ)) :=
    ((continuous_const.mul (Complex.continuous_ofReal.comp
      (Complex.continuous_im.comp continuous_snd))).mul continuous_const).div_const (n : ℂ)
  exact continuous_snd.measurable.add (hcoef.measurable.mul hsum)

/-- Almost-everywhere measurability of `oneStepEstimator U f X n`. -/
theorem aemeasurable_oneStepEstimator {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {α : ℂ} {U : Set ℂ} {f : ℂ → ℂ} (hf : IsQuasiArithmeticGenerator α U f)
    {X : ℕ → Ω → ℝ} (hX : ∀ j, AEMeasurable (X j) P) (n : ℕ) :
    AEMeasurable (oneStepEstimator U f X n) P := by
  have htuple : AEMeasurable (fun ω (j : Fin n) ↦ X j ω) P :=
    aemeasurable_pi_iff.mpr fun j ↦ hX j
  have hY := aemeasurable_quasiArithEstimator_of_aemeasurable hf hX n
  have hfun : oneStepEstimator U f X n =
      (fun p : (Fin n → ℝ) × ℂ ↦ oneStepFrom p.1 p.2) ∘
        fun ω ↦ (fun j : Fin n ↦ X j ω, quasiArithEstimator U f X n ω) := by
    ext ω; rw [oneStepEstimator_apply, Function.comp_apply]
  rw [hfun]
  exact (measurable_oneStepFrom_uncurry n).comp_aemeasurable (htuple.prodMk hY)

/-! ### Appendix A: Median-Adjusted Equivariance and Cauchy Standardization Law Invariance -/

/-- For an injective tuple `x : Fin (2 * (m + 1)) → ℝ`, `ProbabilityTheory.centralSampleMedian`
misses all observations and splits `x` into `m + 1` observations strictly below the median and
`m + 1` strictly above. -/
theorem card_lt_and_gt_centralSampleMedian_even {m : ℕ}
    {x : Fin (2 * (m + 1)) → ℝ} (hinj : Function.Injective x) :
    (∀ j, x j ≠ centralSampleMedian x) ∧
      (Finset.univ.filter (fun j : Fin (2 * (m + 1)) ↦
        x j - centralSampleMedian x < 0)).card = m + 1 ∧
      (Finset.univ.filter (fun j : Fin (2 * (m + 1)) ↦
        0 < x j - centralSampleMedian x)).card = m + 1 := by
  let σ := Tuple.sort x
  let s : Fin (2 * (m + 1)) → ℝ := x ∘ σ
  have hs_inj : Function.Injective s := hinj.comp σ.injective
  have hs_strict : StrictMono s :=
    (Tuple.monotone_sort x).strictMono_of_injective hs_inj
  let i₀ : Fin (2 * (m + 1)) := ⟨m, by omega⟩
  let i₁ : Fin (2 * (m + 1)) := ⟨m + 1, by omega⟩
  have hi₀_val : (i₀ : ℕ) = m := rfl
  have hi₁_val : (i₁ : ℕ) = m + 1 := rfl
  have hi_lt : i₀ < i₁ := by rw [Fin.lt_def, hi₀_val, hi₁_val]; omega
  have hs_lt : s i₀ < s i₁ := hs_strict hi_lt
  have hmed_eq : centralSampleMedian x = (s i₀ + s i₁) / 2 := by
    rw [centralSampleMedian_two_mul (m + 1) x, TauCeti.orderStatistic_def,
      TauCeti.orderStatistic_def]
    rfl
  have hlo : s i₀ < centralSampleMedian x := by rw [hmed_eq]; linarith
  have hhi : centralSampleMedian x < s i₁ := by rw [hmed_eq]; linarith
  have hsplit : ∀ k : Fin (2 * (m + 1)),
      (s k < centralSampleMedian x ↔ (k : ℕ) ≤ m) ∧
        (centralSampleMedian x < s k ↔ m + 1 ≤ (k : ℕ)) := by
    intro k
    by_cases hk : (k : ℕ) ≤ m
    · have hki₀ : k ≤ i₀ := by rw [Fin.le_def, hi₀_val]; exact hk
      have hsk : s k ≤ s i₀ := (Tuple.monotone_sort x) hki₀
      exact ⟨⟨fun _ ↦ hk, fun _ ↦ hsk.trans_lt hlo⟩,
        ⟨fun h ↦ absurd (hsk.trans_lt hlo) (not_lt_of_gt h), fun h ↦ by omega⟩⟩
    · have hki₁ : i₁ ≤ k := by rw [Fin.le_def, hi₁_val]; omega
      have hsk : s i₁ ≤ s k := (Tuple.monotone_sort x) hki₁
      exact ⟨⟨fun h ↦ absurd (hhi.trans_le hsk) (not_lt_of_gt h), fun h ↦ by omega⟩,
        ⟨fun _ ↦ by omega, fun _ ↦ hhi.trans_le hsk⟩⟩
  have hne : ∀ j : Fin (2 * (m + 1)), x j ≠ centralSampleMedian x := by
    intro j hj
    let k := σ.symm j
    have hsk : s k = centralSampleMedian x := by
      dsimp [s, k]; rw [σ.apply_symm_apply, hj]
    by_cases hkm : (k : ℕ) ≤ m
    · exact absurd ((hsplit k).1.mpr hkm) (by rw [hsk]; exact lt_irrefl _)
    · exact absurd ((hsplit k).2.mpr (by omega)) (by rw [hsk]; exact lt_irrefl _)
  have hcard_neg :
      (Finset.univ.filter (fun j : Fin (2 * (m + 1)) ↦
        x j - centralSampleMedian x < 0)).card = m + 1 := by
    have hbij :
        (Finset.univ.filter (fun k : Fin (2 * (m + 1)) ↦ s k < centralSampleMedian x)).card =
          (Finset.univ.filter
            (fun j : Fin (2 * (m + 1)) ↦ x j - centralSampleMedian x < 0)).card := by
      refine Finset.card_bij (fun k _ ↦ σ k) (fun k hk ↦ ?_) (fun _ _ _ _ h ↦ σ.injective h)
        fun j hj ↦ ⟨σ.symm j, ?_, σ.apply_symm_apply j⟩
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and, sub_lt_zero] at hk ⊢
        exact hk
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and, sub_lt_zero] at hj ⊢
        simpa [s] using hj
    rw [← hbij]
    have hfilt : Finset.univ.filter (fun k : Fin (2 * (m + 1)) ↦ s k < centralSampleMedian x) =
        Finset.Iic i₀ := by
      ext k
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Iic, Fin.le_def,
        hi₀_val]
      exact (hsplit k).1
    rw [hfilt, Fin.card_Iic, hi₀_val]
  have hcard_pos :
      (Finset.univ.filter (fun j : Fin (2 * (m + 1)) ↦
        0 < x j - centralSampleMedian x)).card = m + 1 := by
    have hdisj : Disjoint
        (Finset.univ.filter (fun j : Fin (2 * (m + 1)) ↦ x j - centralSampleMedian x < 0))
        (Finset.univ.filter (fun j : Fin (2 * (m + 1)) ↦ 0 < x j - centralSampleMedian x)) := by
      rw [Finset.disjoint_filter]
      intro j _ h1 h2
      linarith
    have hunion :
        Finset.univ.filter (fun j : Fin (2 * (m + 1)) ↦ x j - centralSampleMedian x < 0) ∪
          Finset.univ.filter (fun j : Fin (2 * (m + 1)) ↦ 0 < x j - centralSampleMedian x) =
        Finset.univ := by
      ext j
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true,
        sub_lt_zero, sub_pos]
      exact lt_or_gt_of_ne (hne j)
    have hsum := Finset.card_union_of_disjoint hdisj
    rw [hunion, Finset.card_univ, Fintype.card_fin, hcard_neg] at hsum
    omega
  exact ⟨hne, hcard_neg, hcard_pos⟩

/-- Positive scale equivariance and strict upper-half-plane membership of
`quasiArithTuple uhpLogDomain uhpLog` on median-centered injective even-length tuples. -/
theorem quasiArithTuple_uhpLog_centered_affine {m : ℕ}
    {x : Fin (2 * (m + 1)) → ℝ} (hinj : Function.Injective x) {a : ℝ} (ha : 0 < a) :
    let M := centralSampleMedian x
    0 < (quasiArithTuple uhpLogDomain uhpLog (fun j ↦ x j - M)).im ∧
      quasiArithTuple uhpLogDomain uhpLog (fun j ↦ a * x j - a * M) =
        (a : ℂ) * quasiArithTuple uhpLogDomain uhpLog (fun j ↦ x j - M) := by
  intro M
  obtain ⟨hne, hneg, _⟩ := card_lt_and_gt_centralSampleMedian_even hinj
  let n := 2 * (m + 1)
  have hn_pos : (0 : ℝ) < n := by dsimp [n]; positivity
  have hn_c : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by dsimp [n]; omega)
  let d : Fin n → ℝ := fun j ↦ x j - M
  have him_sum : (∑ j : Fin n, uhpLog (d j : ℂ)).im = (m + 1 : ℝ) * Real.pi := by
    rw [Complex.im_sum]
    let Sneg := Finset.univ.filter (fun j : Fin n ↦ d j < 0)
    let Spos := Finset.univ.filter (fun j : Fin n ↦ 0 < d j)
    have hdisj : Disjoint Sneg Spos := by
      rw [Finset.disjoint_filter]; intro j _ h1 h2; linarith
    have hunion : Sneg ∪ Spos = Finset.univ := by
      ext j
      simp only [Sneg, Spos, d, Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
        true_and, iff_true, sub_lt_zero, sub_pos]
      exact lt_or_gt_of_ne (hne j)
    rw [← hunion, Finset.sum_union hdisj]
    have h1 : ∑ j ∈ Sneg, (uhpLog (d j : ℂ)).im = (Sneg.card : ℝ) * Real.pi := by
      have hterm : ∀ j ∈ Sneg, (uhpLog (d j : ℂ)).im = Real.pi := fun j hj ↦ by
        rw [uhpLog_ofReal_of_neg (Finset.mem_filter.mp hj).2]; simp
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul]
    have h2 : ∑ j ∈ Spos, (uhpLog (d j : ℂ)).im = 0 := by
      refine Finset.sum_eq_zero fun j hj ↦ ?_
      rw [uhpLog_ofReal_of_pos (Finset.mem_filter.mp hj).2]; simp
    rw [h1, h2, add_zero, hneg]
    push_cast; rfl
  let μ : ℂ := sampleGenMean uhpLog d
  have hμ_im : μ.im = Real.pi / 2 := by
    dsimp [μ]
    rw [sampleGenMean_apply, show ((n : ℂ)⁻¹ * ∑ j : Fin n, uhpLog (d j : ℂ)).im =
      (n : ℝ)⁻¹ * (∑ j : Fin n, uhpLog (d j : ℂ)).im by
        rw [← Complex.ofReal_natCast, ← Complex.ofReal_inv, Complex.im_ofReal_mul]]
    rw [him_sum]
    have hn_eq : (n : ℝ) = 2 * ((m : ℝ) + 1) := by dsimp [n]; push_cast; ring
    rw [hn_eq]
    have hm1 : ((m : ℝ) + 1) ≠ 0 := by positivity
    field_simp [hm1]
  have hμ_strip : μ.im ∈ Set.Ioo (-Real.pi / 2) (3 * Real.pi / 2) := by
    rw [hμ_im]; exact ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  have hexp_mem : Complex.exp μ ∈ uhpLogDomain := exp_mem_uhpLogDomain hμ_strip
  have hgen_μ : genInv uhpLogDomain uhpLog μ = Complex.exp μ := by
    have h := genInv_apply_image injOn_uhpLog hexp_mem
    rwa [uhpLog_exp hμ_strip] at h
  have hQ_eq : quasiArithTuple uhpLogDomain uhpLog d = Complex.exp μ := by
    rw [quasiArithTuple_apply, hgen_μ]
  have hQ_im_pos : 0 < (quasiArithTuple uhpLogDomain uhpLog d).im := by
    rw [hQ_eq, Complex.exp_im, hμ_im, Real.sin_pi_div_two, mul_one]
    exact Real.exp_pos _
  have hterm_scale : ∀ j : Fin n,
      uhpLog ((a * x j - a * M : ℝ) : ℂ) = (Real.log a : ℂ) + uhpLog (d j : ℂ) := by
    intro j
    have hdj : a * x j - a * M = a * d j := by dsimp [d]; ring
    rw [hdj]
    rcases lt_or_gt_of_ne (sub_ne_zero.mpr (hne j)) with hlt | hgt
    · have hadj : a * d j < 0 := mul_neg_of_pos_of_neg ha hlt
      rw [uhpLog_ofReal_of_neg hadj, uhpLog_ofReal_of_neg hlt]
      have hneg_eq : -(a * d j) = a * (-d j) := by ring
      rw [hneg_eq, Real.log_mul ha.ne' (neg_pos.mpr hlt).ne']
      push_cast; ring
    · have hadj : 0 < a * d j := mul_pos ha hgt
      rw [uhpLog_ofReal_of_pos hadj, uhpLog_ofReal_of_pos hgt, Real.log_mul ha.ne' hgt.ne']
      push_cast; ring
  have hmean_scale : sampleGenMean uhpLog (fun j : Fin n ↦ a * x j - a * M) =
      (Real.log a : ℂ) + μ := by
    rw [sampleGenMean_apply]
    simp_rw [hterm_scale, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    dsimp [μ]
    rw [sampleGenMean_apply]
    field_simp [hn_c]
  have hμa_strip : ((Real.log a : ℂ) + μ).im ∈ Set.Ioo (-Real.pi / 2) (3 * Real.pi / 2) := by
    simpa using hμ_strip
  have hgen_μa : genInv uhpLogDomain uhpLog ((Real.log a : ℂ) + μ) =
      Complex.exp ((Real.log a : ℂ) + μ) := by
    have h := genInv_apply_image injOn_uhpLog (exp_mem_uhpLogDomain hμa_strip)
    rwa [uhpLog_exp hμa_strip] at h
  refine ⟨hQ_im_pos, ?_⟩
  rw [quasiArithTuple_apply, hmean_scale, hgen_μa, Complex.exp_add, ← Complex.ofReal_exp,
    Real.exp_log ha, hQ_eq]

/-- Positive affine equivariance of `oneStepFrom` on `ℂ` (including `y ∈ ℝ`, since complex
division by `0` is totalized to `0` and `a > 0` scales both numerator and denominator). -/
theorem oneStepFrom_affine {n : ℕ} {a : ℝ} (ha : 0 < a) (b : ℝ)
    (x : Fin n → ℝ) (y : ℂ) :
    oneStepFrom (fun j ↦ a * x j + b) ((a : ℂ) * y + (b : ℂ)) =
      (a : ℂ) * oneStepFrom x y + (b : ℂ) := by
  have ha_c : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha.ne'
  have hraw : ∀ j : Fin n,
      rawCayley (a * x j + b) ((a : ℂ) * y + (b : ℂ)) = rawCayley (x j) y := by
    intro j
    rw [rawCayley_apply, rawCayley_apply]
    simp only [Complex.ofReal_add, Complex.ofReal_mul, map_add, map_mul, Complex.conj_ofReal]
    have h1 : (a : ℂ) * (x j : ℂ) + (b : ℂ) - ((a : ℂ) * y + (b : ℂ)) =
        (a : ℂ) * ((x j : ℂ) - y) := by ring
    have h2 : (a : ℂ) * (x j : ℂ) + (b : ℂ) - ((a : ℂ) * starRingEnd ℂ y + (b : ℂ)) =
        (a : ℂ) * ((x j : ℂ) - starRingEnd ℂ y) := by ring
    rw [h1, h2, mul_div_mul_left _ _ ha_c]
  have him_eq : (((a : ℂ) * y + (b : ℂ)).im : ℂ) = (a : ℂ) * (y.im : ℂ) := by
    simp
  rw [oneStepFrom_apply, oneStepFrom_apply, him_eq]
  simp_rw [hraw]
  ring

/-- Samplewise positive affine equivariance of `medianAdjustedOneStep uhpLogDomain uhpLog` on
injective observations of even length `2 * (m + 1)`. -/
theorem medianAdjustedOneStep_uhpLog_affine_of_injective {Ω : Type*}
    {X : ℕ → Ω → ℝ} {m : ℕ} {a : ℝ} (ha : 0 < a) (b : ℝ) {ω : Ω}
    (hinj : Function.Injective (fun j : Fin (2 * (m + 1)) ↦ X j ω)) :
    medianAdjustedOneStep uhpLogDomain uhpLog (fun k ω' ↦ a * X k ω' + b) (2 * (m + 1)) ω =
      (a : ℂ) * medianAdjustedOneStep uhpLogDomain uhpLog X (2 * (m + 1)) ω + (b : ℂ) := by
  let x : Fin (2 * (m + 1)) → ℝ := fun j ↦ X j ω
  have hmed := centralSampleMedian_affine ha.le b x
  obtain ⟨_, hQ_aff⟩ := quasiArithTuple_uhpLog_centered_affine hinj ha
  have hY_aff : medianAdjustedQuasiArith uhpLogDomain uhpLog
        (fun k ω' ↦ a * X k ω' + b) (2 * (m + 1)) ω =
      (a : ℂ) * medianAdjustedQuasiArith uhpLogDomain uhpLog X (2 * (m + 1)) ω + (b : ℂ) := by
    rw [medianAdjustedQuasiArith_apply, medianAdjustedQuasiArith_apply]
    change (centralSampleMedian (fun j ↦ a * x j + b) : ℂ) +
        quasiArithTuple uhpLogDomain uhpLog
          (fun j ↦ a * x j + b - centralSampleMedian (fun k ↦ a * x k + b)) =
      (a : ℂ) * ((centralSampleMedian x : ℂ) +
        quasiArithTuple uhpLogDomain uhpLog (fun j ↦ x j - centralSampleMedian x)) + (b : ℂ)
    rw [hmed]
    have hsub : (fun j : Fin (2 * (m + 1)) ↦ a * x j + b - (a * centralSampleMedian x + b)) =
        fun j ↦ a * x j - a * centralSampleMedian x := by ext j; ring
    rw [hsub, hQ_aff]
    push_cast; ring
  rw [medianAdjustedOneStep_apply, medianAdjustedOneStep_apply, hY_aff]
  exact oneStepFrom_affine ha b x
    (medianAdjustedQuasiArith uhpLogDomain uhpLog X (2 * (m + 1)) ω)

private theorem measurable_medianAdjustedOneStep_uhpLogTuple (n : ℕ) [NeZero n] :
    Measurable (fun x : Fin n → ℝ ↦
      oneStepFrom x ((centralSampleMedian x : ℂ) +
        quasiArithTuple uhpLogDomain uhpLog (fun j ↦ x j - centralSampleMedian x))) := by
  have hdom_eq : shiftedLogDomain 0 = uhpLogDomain := by
    ext z; simp [mem_shiftedLogDomain_iff]
  have hgen_eq : shiftedLogGen 0 = uhpLog := by
    ext z; simp [shiftedLogGen_apply]
  have hf : IsQuasiArithmeticGenerator 0 uhpLogDomain uhpLog := by
    have h0 := isQuasiArithmeticGenerator_shiftedLogGen (γ := 0) (by simp [closedUHP_def])
    rwa [neg_zero, hdom_eq, hgen_eq] at h0
  have hmed_m : Measurable (centralSampleMedian : (Fin n → ℝ) → ℝ) :=
    measurable_centralSampleMedian
  have hsum_m : Measurable (fun x : Fin n → ℝ ↦
      ∑ j : Fin n, uhpLog ((x j - centralSampleMedian x : ℝ) : ℂ)) :=
    Finset.measurable_sum Finset.univ fun j _ ↦
      hf.measurable_ofReal.comp ((measurable_pi_apply j).sub hmed_m)
  have hQ_m : Measurable (fun x : Fin n → ℝ ↦
      quasiArithTuple uhpLogDomain uhpLog (fun j ↦ x j - centralSampleMedian x)) := by
    have hfun : (fun x : Fin n → ℝ ↦
          quasiArithTuple uhpLogDomain uhpLog (fun j ↦ x j - centralSampleMedian x)) =
        genInv uhpLogDomain uhpLog ∘ fun x : Fin n → ℝ ↦
          (n : ℂ)⁻¹ * ∑ j : Fin n, uhpLog ((x j - centralSampleMedian x : ℝ) : ℂ) := by
      ext x; rw [quasiArithTuple_apply, sampleGenMean_apply, Function.comp_apply]
    rw [hfun]
    exact hf.measurable_genInv.comp (hsum_m.const_mul (n : ℂ)⁻¹)
  have hY_m : Measurable (fun x : Fin n → ℝ ↦
      (centralSampleMedian x : ℂ) +
        quasiArithTuple uhpLogDomain uhpLog (fun j ↦ x j - centralSampleMedian x)) :=
    (Complex.continuous_ofReal.measurable.comp hmed_m).add hQ_m
  exact (measurable_oneStepFrom_uncurry n).comp (measurable_id.prodMk hY_m)

private theorem ae_injective_cauchyUHP {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : ℕ → Ω → ℝ} {θ : ℍ} (n : ℕ)
    (hind : iIndepFun X P) (hlaw : ∀ j, HasLaw (X j) (cauchyUHP θ) P) :
    ∀ᵐ ω ∂P, Function.Injective (fun j : Fin n ↦ X j ω) := by
  have : IsProbabilityMeasure P := (hlaw 0).isProbabilityMeasure
  have hpair : ∀ j k : Fin n, j ≠ k → ∀ᵐ ω ∂P, X j ω ≠ X k ω := by
    intro j k hjk
    have hind_jk : IndepFun (X j) (X k) P := hind.indepFun (Fin.val_ne_of_ne hjk)
    have hlaw_prod : HasLaw (fun ω ↦ (X j ω, X k ω)) ((cauchyUHP θ).prod (cauchyUHP θ)) P :=
      hind_jk.hasLaw_prod (hlaw j) (hlaw k)
    let diag : Set (ℝ × ℝ) := {p | p.1 = p.2}
    have hdiag_meas : MeasurableSet diag :=
      (isClosed_eq continuous_fst continuous_snd).measurableSet
    have hdiag_null : ((cauchyUHP θ).prod (cauchyUHP θ)) diag = 0 := by
      rw [Measure.prod_apply hdiag_meas]
      have hsec : ∀ x : ℝ, cauchyUHP θ (Prod.mk x ⁻¹' diag) = 0 := fun x ↦ by
        rw [show Prod.mk x ⁻¹' diag = {x} by ext y; simp [diag, eq_comm], measure_singleton]
      simp [hsec]
    rw [ae_iff]
    rw [show {ω | ¬ X j ω ≠ X k ω} = (fun ω ↦ (X j ω, X k ω)) ⁻¹' diag by ext ω; simp [diag],
      ← Measure.map_apply_of_aemeasurable hlaw_prod.aemeasurable hdiag_meas, hlaw_prod.map_eq]
    exact hdiag_null
  have hall : ∀ᵐ ω ∂P, ∀ j k : Fin n, j ≠ k → X j ω ≠ X k ω := by
    simp_rw [ae_all_iff]; exact hpair
  filter_upwards [hall] with ω hω j k heq
  by_contra hne
  exact hω j k hne heq

/-- **Appendix A Cauchy standardization law invariance for `medianAdjustedOneStep` (lines
1194–1204)**: for even sample sizes `n = 2 * (m + 1)`, if `X` is i.i.d. `cauchyUHP θ` under `P`
and `X₀` is i.i.d. `cauchyUHP UpperHalfPlane.I` under `P₀`, then
`(medianAdjustedOneStep uhpLogDomain uhpLog X (2 * (m + 1)) ω - θ.re) / θ.im` has the same
distribution (`IdentDistrib`) as `medianAdjustedOneStep uhpLogDomain uhpLog X₀ (2 * (m + 1))`. -/
theorem identDistrib_medianAdjustedOneStep_uhpLog_standardized
    {Ω Ω₀ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω₀]
    {P : Measure Ω} {P₀ : Measure Ω₀}
    {X : ℕ → Ω → ℝ} {X₀ : ℕ → Ω₀ → ℝ} (θ : ℍ) (m : ℕ)
    (hind : iIndepFun X P) (hlaw : ∀ j, HasLaw (X j) (cauchyUHP θ) P)
    (hind₀ : iIndepFun X₀ P₀) (hlaw₀ : ∀ j, HasLaw (X₀ j) (cauchyUHP UpperHalfPlane.I) P₀) :
    IdentDistrib
      (fun ω ↦
        (medianAdjustedOneStep uhpLogDomain uhpLog X (2 * (m + 1)) ω - (θ.re : ℂ)) /
          (θ.im : ℂ))
      (medianAdjustedOneStep uhpLogDomain uhpLog X₀ (2 * (m + 1))) P P₀ := by
  have : IsProbabilityMeasure P := (hlaw 0).isProbabilityMeasure
  have : IsProbabilityMeasure P₀ := (hlaw₀ 0).isProbabilityMeasure
  let n := 2 * (m + 1)
  let Y : ℕ → Ω₀ → ℝ := fun j ω₀ ↦ θ.im * X₀ j ω₀ + θ.re
  have hθ_eq : affineUHP θ.im θ.im_pos θ.re UpperHalfPlane.I = θ := by
    ext
    rw [coe_affineUHP]
    change (θ.im : ℂ) * Complex.I + (θ.re : ℂ) = (θ : ℂ)
    rw [add_comm]
    exact Complex.re_add_im (θ : ℂ)
  have hlawY : ∀ j, HasLaw (Y j) (cauchyUHP θ) P₀ := fun j ↦ by
    rw [← hθ_eq]; exact hasLaw_affine_cauchyUHP_I θ.im_pos θ.re (hlaw₀ j)
  have hindY : iIndepFun Y P₀ :=
    hind₀.comp (fun _ z ↦ θ.im * z + θ.re) (fun _ ↦ by fun_prop)
  have hX_fin : HasLaw (fun ω (j : Fin n) ↦ X j ω) (Measure.pi fun _ : Fin n ↦ cauchyUHP θ) P :=
    (hind.precomp Fin.val_injective).hasLaw_pi fun j ↦ hlaw j
  have hY_fin : HasLaw (fun ω₀ (j : Fin n) ↦ Y j ω₀)
      (Measure.pi fun _ : Fin n ↦ cauchyUHP θ) P₀ :=
    (hindY.precomp Fin.val_injective).hasLaw_pi fun j ↦ hlawY j
  have hid_tuples :
      IdentDistrib (fun ω (j : Fin n) ↦ X j ω) (fun ω₀ (j : Fin n) ↦ Y j ω₀) P P₀ :=
    ⟨hX_fin.aemeasurable, hY_fin.aemeasurable, hX_fin.map_eq.trans hY_fin.map_eq.symm⟩
  let T : (Fin (2 * (m + 1)) → ℝ) → ℂ := fun x ↦
    oneStepFrom x ((centralSampleMedian x : ℂ) +
      quasiArithTuple uhpLogDomain uhpLog (fun j ↦ x j - centralSampleMedian x))
  have hT_meas : Measurable T := measurable_medianAdjustedOneStep_uhpLogTuple (2 * (m + 1))
  let Φ : (Fin n → ℝ) → ℂ := fun x ↦ (T x - (θ.re : ℂ)) / (θ.im : ℂ)
  have hΦ_meas : Measurable Φ := (hT_meas.sub measurable_const).div measurable_const
  have hTX : ∀ ω : Ω,
      T (fun j : Fin n ↦ X j ω) =
        medianAdjustedOneStep uhpLogDomain uhpLog X (2 * (m + 1)) ω := fun ω ↦ by
    dsimp [T, n]
    rw [medianAdjustedOneStep_apply, medianAdjustedQuasiArith_apply]
  have hTY : ∀ ω₀ : Ω₀,
      T (fun j : Fin n ↦ Y j ω₀) =
        medianAdjustedOneStep uhpLogDomain uhpLog Y (2 * (m + 1)) ω₀ := fun ω₀ ↦ by
    dsimp [T, n]
    rw [medianAdjustedOneStep_apply, medianAdjustedQuasiArith_apply]
  have hid_Φ : IdentDistrib (Φ ∘ fun ω (j : Fin n) ↦ X j ω)
      (Φ ∘ fun ω₀ (j : Fin n) ↦ Y j ω₀) P P₀ := hid_tuples.comp hΦ_meas
  have hae : (Φ ∘ fun ω₀ (j : Fin n) ↦ Y j ω₀) =ᵐ[P₀]
      medianAdjustedOneStep uhpLogDomain uhpLog X₀ (2 * (m + 1)) := by
    filter_upwards [ae_injective_cauchyUHP n hind₀ hlaw₀] with ω₀ hinj₀
    simp only [Function.comp_apply, Φ]
    rw [hTY ω₀, medianAdjustedOneStep_uhpLog_affine_of_injective θ.im_pos θ.re hinj₀]
    have him_ne : (θ.im : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr θ.im_pos.ne'
    field_simp [him_ne]
    ring
  have hid_res := hid_Φ.trans (IdentDistrib.of_ae_eq hid_Φ.aemeasurable_snd hae)
  have hfunX : (Φ ∘ fun ω (j : Fin n) ↦ X j ω) =
      fun ω ↦
        (medianAdjustedOneStep uhpLogDomain uhpLog X (2 * (m + 1)) ω - (θ.re : ℂ)) /
          (θ.im : ℂ) := by
    ext ω
    simp only [Function.comp_apply, Φ, hTX ω]
  rwa [hfunX] at hid_res

/-! ### Central Limit Theorem for `quasiArithEstimator` and `oneStepFrom` Error Bounds -/

/-- Asymptotic `2 × 2` covariance matrix of `√n • (quasiArithEstimator U f X n - θ)` on
`EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def quasiArithGaussianCov (θ : ℍ) (f : ℂ → ℂ) : Matrix (Fin 2) (Fin 2) ℝ :=
  complexMulMatrix (deriv f (θ : ℂ))⁻¹ *
    TauCeti.covMatrix ((cauchyUHP θ).map (fun x : ℝ ↦ complexEquivEuclidean (f (x : ℂ)))) *
    (complexMulMatrix (deriv f (θ : ℂ))⁻¹).transpose

theorem posSemidef_quasiArithGaussianCov {α : ℂ} {U : Set ℂ} {f : ℂ → ℂ}
    (hf : IsQuasiArithmeticGenerator α U f) (θ : ℍ)
    (hint2 : Integrable (fun x : ℝ ↦ ‖f (x : ℂ)‖ ^ 2) (cauchyUHP θ)) :
    (quasiArithGaussianCov θ f).PosSemidef := by
  have hLp_f : MemLp (fun x : ℝ ↦ f (x : ℂ)) 2 (cauchyUHP θ) :=
    (memLp_two_iff_integrable_sq_norm hf.measurable_ofReal.aestronglyMeasurable).mpr hint2
  have hLp_E : MemLp (fun x : ℝ ↦ complexEquivEuclidean (f (x : ℂ))) 2 (cauchyUHP θ) :=
    complexEquivEuclidean.toContinuousLinearMap.comp_memLp' hLp_f
  exact ProbabilityTheory.posSemidef_mul_mul_transpose
    (ProbabilityTheory.posSemidef_covMatrix_map hLp_E) _

/-- Second moment `∫ z, ‖z‖ ^ 2 ∂multivariateGaussian 0 (quasiArithGaussianCov θ f)` equals
`complexVariance (fun x : ℝ ↦ f (x : ℂ)) (cauchyUHP θ) / ‖deriv f (θ : ℂ)‖ ^ 2`. -/
theorem integral_norm_sq_quasiArithGaussianCov {α : ℂ} {U : Set ℂ} {f : ℂ → ℂ}
    (hf : IsQuasiArithmeticGenerator α U f) (θ : ℍ)
    (hint2 : Integrable (fun x : ℝ ↦ ‖f (x : ℂ)‖ ^ 2) (cauchyUHP θ)) :
    (∫ z : EuclideanSpace ℝ (Fin 2), ‖z‖ ^ 2
        ∂ProbabilityTheory.multivariateGaussian 0 (quasiArithGaussianCov θ f)) =
      complexVariance (fun x : ℝ ↦ f (x : ℂ)) (cauchyUHP θ) / ‖deriv f (θ : ℂ)‖ ^ 2 := by
  let S := quasiArithGaussianCov θ f
  have hS : S.PosSemidef := posSemidef_quasiArithGaussianCov hf θ hint2
  have hLp_f : MemLp (fun x : ℝ ↦ f (x : ℂ)) 2 (cauchyUHP θ) :=
    (memLp_two_iff_integrable_sq_norm hf.measurable_ofReal.aestronglyMeasurable).mpr hint2
  have hdec := TauCeti.integral_norm_sub_sq_eq_norm_integral_sub_sq_add_trace_covMatrix
    (ProbabilityTheory.multivariateGaussian 0 S) IsGaussian.memLp_two_id 0
  simp only [sub_zero, ProbabilityTheory.integral_id_multivariateGaussian, norm_zero,
    ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_add,
    TauCeti.Probability.covMatrix_multivariateGaussian 0 hS] at hdec
  rw [hdec]
  dsimp [S, quasiArithGaussianCov]
  rw [trace_complexMulMatrix_conj, trace_covMatrix_complexEquivEuclidean hLp_f, norm_inv,
    inv_pow, inv_mul_eq_div]

private theorem hasFDerivAt_genInv_euclidean {α : ℂ} {U : Set ℂ} {f : ℂ → ℂ}
    (hf : IsQuasiArithmeticGenerator α U f) (θ : ℍ) :
    HasFDerivAt (fun v : EuclideanSpace ℝ (Fin 2) ↦
        complexEquivEuclidean (genInv U f (complexEquivEuclidean.symm v)))
      (Matrix.toEuclideanCLM (𝕜 := ℝ) (complexMulMatrix (deriv f (θ : ℂ))⁻¹))
      (complexEquivEuclidean (f (θ : ℂ))) := by
  have hθU : (θ : ℂ) ∈ U := hf.coe_mem_domain θ
  have hd_C : HasDerivAt (genInv U f) (deriv f (θ : ℂ))⁻¹ (f (θ : ℂ)) :=
    hf.hasDerivAt_genInv hθU
  have hfd_R : HasFDerivAt (genInv U f)
      (((deriv f (θ : ℂ))⁻¹) • (1 : ℂ →L[ℝ] ℂ)) (f (θ : ℂ)) := by
    have h1 := (hasDerivAt_iff_hasFDerivAt.mp hd_C).restrictScalars ℝ
    rwa [Complex.restrictScalars_toSpanSingleton] at h1
  have hsymm_eq : complexEquivEuclidean.symm (complexEquivEuclidean (f (θ : ℂ))) = f (θ : ℂ) :=
    complexEquivEuclidean.symm_apply_apply _
  have hcomp : HasFDerivAt
      (fun v : EuclideanSpace ℝ (Fin 2) ↦
        complexEquivEuclidean (genInv U f (complexEquivEuclidean.symm v)))
      (complexEquivEuclidean.toContinuousLinearMap.comp
        ((((deriv f (θ : ℂ))⁻¹) • (1 : ℂ →L[ℝ] ℂ)).comp
          complexEquivEuclidean.symm.toContinuousLinearMap))
      (complexEquivEuclidean (f (θ : ℂ))) := by
    refine complexEquivEuclidean.hasFDerivAt.comp (complexEquivEuclidean (f (θ : ℂ))) ?_
    rw [← hsymm_eq] at hfd_R
    exact hfd_R.comp (complexEquivEuclidean (f (θ : ℂ))) complexEquivEuclidean.symm.hasFDerivAt
  refine hcomp.congr_fderiv ?_
  ext v i
  have hlin := toEuclideanLin_complexMulMatrix (deriv f (θ : ℂ))⁻¹ (complexEquivEuclidean.symm v)
  rw [complexEquivEuclidean.apply_symm_apply] at hlin
  change (complexEquivEuclidean ((deriv f (θ : ℂ))⁻¹ * complexEquivEuclidean.symm v)) i =
    ((complexMulMatrix (deriv f (θ : ℂ))⁻¹).toEuclideanLin v) i
  rw [hlin]

/-- **Central limit theorem for `quasiArithEstimator` (`TendstoInDistribution` form, line 350)**:
under `IsQuasiArithmeticGenerator α U f` and
`Integrable (fun x : ℝ ↦ ‖f (x : ℂ)‖ ^ 2) (cauchyUHP θ)`, `√n • (Y_n - θ)` converges in
distribution on `EuclideanSpace ℝ (Fin 2)` to
`multivariateGaussian 0 (quasiArithGaussianCov θ f)`. -/
theorem tendstoInDistribution_quasiArithEstimator {Ω Ω' : Type*} [MeasurableSpace Ω]
    [MeasurableSpace Ω'] {P : Measure Ω} [IsProbabilityMeasure P]
    {P' : Measure Ω'} [IsProbabilityMeasure P']
    {α : ℂ} {U : Set ℂ} {f : ℂ → ℂ} (hf : IsQuasiArithmeticGenerator α U f)
    (θ : ℍ) (hint2 : Integrable (fun x : ℝ ↦ ‖f (x : ℂ)‖ ^ 2) (cauchyUHP θ))
    {X : ℕ → Ω → ℝ} (hind : iIndepFun X P) (hlaw : ∀ j, HasLaw (X j) (cauchyUHP θ) P)
    {Z : Ω' → EuclideanSpace ℝ (Fin 2)}
    (hZ : HasLaw Z (ProbabilityTheory.multivariateGaussian 0 (quasiArithGaussianCov θ f)) P') :
    TendstoInDistribution
      (fun (n : ℕ) ω ↦ complexEquivEuclidean
        (((n : ℝ).sqrt : ℂ) * (quasiArithEstimator U f X n ω - (θ : ℂ))))
      atTop Z (fun _ ↦ P) P' := by
  have hLp_f : MemLp (fun x : ℝ ↦ f (x : ℂ)) 2 (cauchyUHP θ) :=
    (memLp_two_iff_integrable_sq_norm hf.measurable_ofReal.aestronglyMeasurable).mpr hint2
  have hint_f : Integrable (fun x : ℝ ↦ f (x : ℂ)) (cauchyUHP θ) :=
    hLp_f.integrable one_le_two
  have hmean_f : ∫ x : ℝ, f (x : ℂ) ∂cauchyUHP θ = f (θ : ℂ) :=
    integral_generator_cauchyUHP hf θ hint_f
  let V : ℕ → Ω → EuclideanSpace ℝ (Fin 2) :=
    fun k ω ↦ complexEquivEuclidean (f (X k ω : ℂ))
  have hg_meas : Measurable (fun x : ℝ ↦ complexEquivEuclidean (f (x : ℂ))) :=
    complexEquivEuclidean.continuous.measurable.comp hf.measurable_ofReal
  have hV_indep : iIndepFun V P := hind.comp (fun _ x ↦ complexEquivEuclidean (f (x : ℂ)))
    (fun _ ↦ hg_meas)
  have hV_law : ∀ k, HasLaw (V k)
      ((cauchyUHP θ).map (fun x : ℝ ↦ complexEquivEuclidean (f (x : ℂ)))) P := fun k ↦
    ⟨hg_meas.comp_aemeasurable (hlaw k).aemeasurable, by
      change P.map ((fun x : ℝ ↦ complexEquivEuclidean (f (x : ℂ))) ∘ X k) = _
      rw [← AEMeasurable.map_map_of_aemeasurable hg_meas.aemeasurable (hlaw k).aemeasurable,
        (hlaw k).map_eq]⟩
  have hV_ident : ∀ k, IdentDistrib (V k) (V 0) P P := fun k ↦
    ⟨(hV_law k).aemeasurable, (hV_law 0).aemeasurable,
      (hV_law k).map_eq.trans (hV_law 0).map_eq.symm⟩
  have hV0_Lp : MemLp (V 0) 2 P := by
    have hLp_E : MemLp (fun x : ℝ ↦ complexEquivEuclidean (f (x : ℂ))) 2 (cauchyUHP θ) :=
      complexEquivEuclidean.toContinuousLinearMap.comp_memLp' hLp_f
    rw [← (hlaw 0).map_eq] at hLp_E
    exact (memLp_map_measure_iff hLp_E.aestronglyMeasurable (hlaw 0).aemeasurable).mp hLp_E
  have hV0_mean : (∫ ω', V 0 ω' ∂P) = complexEquivEuclidean (f (θ : ℂ)) := by
    have heq : (∫ ω', V 0 ω' ∂P) =
        ∫ x : ℝ, complexEquivEuclidean (f (x : ℂ)) ∂cauchyUHP θ := by
      have hmap := integral_map (φ := X 0) (f := fun x : ℝ ↦ complexEquivEuclidean (f (x : ℂ)))
        (hlaw 0).aemeasurable hg_meas.aestronglyMeasurable
      rw [← (hlaw 0).map_eq, hmap]
    rw [heq]
    have hcomm := complexEquivEuclidean.toContinuousLinearMap.integral_comp_comm hint_f
    change (∫ x : ℝ, complexEquivEuclidean (f (x : ℂ)) ∂cauchyUHP θ) =
      complexEquivEuclidean (∫ x : ℝ, f (x : ℂ) ∂cauchyUHP θ) at hcomm
    rw [hcomm, hmean_f]
  let S₀ := TauCeti.covMatrix ((cauchyUHP θ).map (fun x : ℝ ↦ complexEquivEuclidean (f (x : ℂ))))
  have hS₀_eq : TauCeti.covMatrix (P.map (V 0)) = S₀ := by
    dsimp [S₀]; rw [(hV_law 0).map_eq]
  have hS₀_psd : S₀.PosSemidef := by
    rw [← hS₀_eq]; exact ProbabilityTheory.posSemidef_covMatrix_map hV0_Lp
  let μ₀ := ProbabilityTheory.multivariateGaussian 0 S₀
  have hclt_sum0 :=
    ProbabilityTheory.tendstoInDistribution_inv_sqrt_smul_sum_sub_multivariateGaussian
      (P' := μ₀) (Z := id) hV_indep hV_ident hV0_Lp
      ⟨aemeasurable_id, by rw [Measure.map_id, hS₀_eq]⟩
  let Wbar : ℕ → Ω → EuclideanSpace ℝ (Fin 2) :=
    fun n ω ↦ complexEquivEuclidean (sampleGenMean f (fun j : Fin n ↦ X j ω))
  have hWbar_meas : ∀ n : ℕ, AEMeasurable (Wbar n) P := fun n ↦ by
    have hsum : AEMeasurable (fun ω ↦ ∑ j : Fin n, f (X j.1 ω : ℂ)) P :=
      Finset.aemeasurable_fun_sum Finset.univ fun j _ ↦
        hf.measurable_ofReal.comp_aemeasurable (hlaw j.1).aemeasurable
    have hfun : Wbar n =
        complexEquivEuclidean ∘ fun ω ↦ (n : ℂ)⁻¹ * ∑ j : Fin n, f (X j.1 ω : ℂ) := by
      ext ω i; simp [Wbar, sampleGenMean_apply]
    rw [hfun]
    exact complexEquivEuclidean.continuous.measurable.comp_aemeasurable
      (hsum.const_mul ((n : ℂ)⁻¹))
  have hclt_mean : TendstoInDistribution
      (fun (n : ℕ) ω ↦ (n : ℝ).sqrt • (Wbar n ω - complexEquivEuclidean (f (θ : ℂ))))
      atTop (id : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) (fun _ ↦ P) μ₀ := by
    refine MeasureTheory.tendstoInDistribution_of_tendsto_measure_dist_ge hclt_sum0
      (fun n ↦ (measurable_const_smul (n : ℝ).sqrt).comp_aemeasurable
        ((hWbar_meas n).sub_const _)) fun ε hε ↦ tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    have hsqrt_pos : 0 < (n : ℝ).sqrt := Real.sqrt_pos.mpr hn_pos
    have hpt : ∀ ω : Ω,
        (n : ℝ).sqrt • (Wbar n ω - complexEquivEuclidean (f (θ : ℂ))) =
          ((n : ℝ).sqrt)⁻¹ • (∑ k ∈ Finset.range n, V k ω - (n : ℝ) • ∫ ω', V 0 ω' ∂P) := by
      intro ω
      rw [hV0_mean]
      dsimp [Wbar, V]
      have hsum_eq : ∑ k ∈ Finset.range n, complexEquivEuclidean (f (X k ω : ℂ)) =
          complexEquivEuclidean (∑ j : Fin n, f (X j ω : ℂ)) := by
        rw [map_sum, Fin.sum_univ_eq_sum_range (fun k ↦ complexEquivEuclidean (f (X k ω : ℂ))) n]
      have hmean_smul : sampleGenMean f (fun j : Fin n ↦ X j ω) =
          (n : ℝ)⁻¹ • ∑ j : Fin n, f (X j ω : ℂ) := by
        rw [sampleGenMean_apply, Complex.real_smul, Complex.ofReal_inv, Complex.ofReal_natCast]
      rw [hsum_eq, hmean_smul, map_smul, smul_sub]
      have h1 : (n : ℝ).sqrt • ((n : ℝ)⁻¹ • complexEquivEuclidean (∑ j : Fin n, f (X j ω : ℂ))) =
          ((n : ℝ).sqrt)⁻¹ • complexEquivEuclidean (∑ j : Fin n, f (X j ω : ℂ)) := by
        rw [smul_smul]
        congr 1
        have hsq : (n : ℝ).sqrt * (n : ℝ).sqrt = n := Real.mul_self_sqrt hn_pos.le
        field_simp [hsqrt_pos.ne', hn_pos.ne']
        linarith
      have h2 : ((n : ℝ).sqrt)⁻¹ • ((n : ℝ) • complexEquivEuclidean (f (θ : ℂ))) =
          (n : ℝ).sqrt • complexEquivEuclidean (f (θ : ℂ)) := by
        rw [smul_smul]
        congr 1
        have hsq : (n : ℝ).sqrt * (n : ℝ).sqrt = n := Real.mul_self_sqrt hn_pos.le
        field_simp [hsqrt_pos.ne']
        linarith
      rw [smul_sub, h1, h2]
    rw [Set.eq_empty_of_forall_notMem (s := {ω | ε ≤ dist _ _}) fun ω hge ↦ by
      simp only [mem_ofPred_eq, hpt ω, dist_self] at hge
      linarith, measureReal_empty]
  let g_inv : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
    fun v ↦ complexEquivEuclidean (genInv U f (complexEquivEuclidean.symm v))
  have hg_meas_inv : Measurable g_inv :=
    complexEquivEuclidean.continuous.measurable.comp
      (hf.measurable_genInv.comp complexEquivEuclidean.symm.continuous.measurable)
  have hsqrt_atTop : Tendsto (fun n : ℕ ↦ (n : ℝ).sqrt) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  have hdelta :=
    ProbabilityTheory.tendstoInDistribution_smul_sub_multivariateGaussian_toEuclideanCLM
      hS₀_psd hsqrt_atTop hclt_mean
      ⟨aemeasurable_id, Measure.map_id⟩
      (fun n ↦ hg_meas_inv.comp_aemeasurable (hWbar_meas n))
      (hasFDerivAt_genInv_euclidean hf θ) hZ
  have hg_θ : g_inv (complexEquivEuclidean (f (θ : ℂ))) = complexEquivEuclidean (θ : ℂ) := by
    dsimp [g_inv]
    rw [complexEquivEuclidean.symm_apply_apply, genInv_apply_image hf.injOn (hf.coe_mem_domain θ)]
  refine hdelta.congr (fun n ↦ ae_of_all _ fun ω ↦ ?_) Filter.EventuallyEq.rfl
  change (n : ℝ).sqrt • (g_inv (Wbar n ω) - g_inv (complexEquivEuclidean (f (θ : ℂ)))) =
    complexEquivEuclidean (((n : ℝ).sqrt : ℂ) * (quasiArithEstimator U f X n ω - (θ : ℂ)))
  rw [hg_θ]
  dsimp [g_inv, Wbar]
  rw [complexEquivEuclidean.symm_apply_apply, sampleGenMean_apply, ← quasiArithEstimator_apply,
    ← map_sub, ← map_smul, Complex.real_smul]

/-- Weak-convergence (`ProbabilityMeasure`) formulation of the CLT for `quasiArithEstimator`. -/
theorem tendsto_quasiArithEstimator_multivariateGaussian {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {α : ℂ} {U : Set ℂ} {f : ℂ → ℂ}
    (hf : IsQuasiArithmeticGenerator α U f) (θ : ℍ)
    (hint2 : Integrable (fun x : ℝ ↦ ‖f (x : ℂ)‖ ^ 2) (cauchyUHP θ))
    {X : ℕ → Ω → ℝ} (hind : iIndepFun X P) (hlaw : ∀ j, HasLaw (X j) (cauchyUHP θ) P) :
    Tendsto
      (fun n : ℕ ↦
        @Measure.toProbabilityMeasure _ _
          (P.map (fun ω ↦ complexEquivEuclidean
            (((n : ℝ).sqrt : ℂ) * (quasiArithEstimator U f X n ω - (θ : ℂ)))))
          ((Measure.isProbabilityMeasure_map_iff
            (complexEquivEuclidean.continuous.measurable.comp_aemeasurable
              (((aemeasurable_quasiArithEstimator_of_aemeasurable hf
                (fun j ↦ (hlaw j).aemeasurable) n).sub_const _).const_mul _))).mpr
            inferInstance))
      atTop
      (𝓝 ⟨ProbabilityTheory.multivariateGaussian 0
        (quasiArithGaussianCov θ f), inferInstance⟩) := by
  let μY := ProbabilityTheory.multivariateGaussian 0 (quasiArithGaussianCov θ f)
  have htd := tendstoInDistribution_quasiArithEstimator (P' := μY) (Z := id) hf θ hint2 hind hlaw
    ⟨aemeasurable_id, Measure.map_id⟩
  have ht := htd.tendsto
  have hlim : (⟨μY.map id, inferInstance⟩ : ProbabilityMeasure (EuclideanSpace ℝ (Fin 2))) =
      ⟨μY, inferInstance⟩ := Subtype.ext Measure.map_id
  rw [hlim] at ht
  exact ht.congr fun _ ↦ ProbabilityMeasure.toMeasure_injective rfl

/-- Consistency in probability of `quasiArithEstimator` under square-integrability of `f`. -/
theorem tendsto_measureReal_quasiArithEstimator_sub_ge {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {α : ℂ} {U : Set ℂ} {f : ℂ → ℂ}
    (hf : IsQuasiArithmeticGenerator α U f) (θ : ℍ)
    (hint2 : Integrable (fun x : ℝ ↦ ‖f (x : ℂ)‖ ^ 2) (cauchyUHP θ))
    {X : ℕ → Ω → ℝ} (hind : iIndepFun X P) (hlaw : ∀ j, HasLaw (X j) (cauchyUHP θ) P)
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n : ℕ ↦ P.real {ω | ε ≤ ‖quasiArithEstimator U f X n ω - (θ : ℂ)‖})
      atTop (𝓝 0) := by
  let μY := ProbabilityTheory.multivariateGaussian 0 (quasiArithGaussianCov θ f)
  have htd := tendstoInDistribution_quasiArithEstimator (P' := μY) (Z := id) hf θ hint2 hind hlaw
    ⟨aemeasurable_id, Measure.map_id⟩
  have htd' : TendstoInDistribution
      (fun (n : ℕ) ω ↦ (n : ℝ).sqrt •
        (complexEquivEuclidean (quasiArithEstimator U f X n ω) - complexEquivEuclidean (θ : ℂ)))
      atTop id (fun _ ↦ P) μY := by
    refine htd.congr (fun n ↦ ae_of_all _ fun ω ↦ ?_) Filter.EventuallyEq.rfl
    change complexEquivEuclidean
        (((n : ℝ).sqrt : ℂ) * (quasiArithEstimator U f X n ω - (θ : ℂ))) =
      (n : ℝ).sqrt •
        (complexEquivEuclidean (quasiArithEstimator U f X n ω) - complexEquivEuclidean (θ : ℂ))
    rw [← map_sub, ← map_smul, Complex.real_smul]
  have hc := MeasureTheory.tendsto_measureReal_norm_sub_ge_of_tendstoInDistribution_smul
    (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop) htd' hε
  refine hc.congr fun n ↦ ?_
  congr 1; ext ω
  simp only [mem_ofPred_eq, ← map_sub, norm_complexEquivEuclidean]

/-- Tightness of `√n ‖quasiArithEstimator U f X n - θ‖` under square-integrability of `f`. -/
theorem exists_eventually_measureReal_sqrt_mul_norm_quasiArithEstimator_ge_lt
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {α : ℂ} {U : Set ℂ} {f : ℂ → ℂ} (hf : IsQuasiArithmeticGenerator α U f)
    (θ : ℍ) (hint2 : Integrable (fun x : ℝ ↦ ‖f (x : ℂ)‖ ^ 2) (cauchyUHP θ))
    {X : ℕ → Ω → ℝ} (hind : iIndepFun X P) (hlaw : ∀ j, HasLaw (X j) (cauchyUHP θ) P)
    {η : ℝ} (hη : 0 < η) :
    ∃ R : ℝ, 1 ≤ R ∧ ∀ᶠ n : ℕ in atTop,
      P.real {ω | R ≤ (n : ℝ).sqrt * ‖quasiArithEstimator U f X n ω - (θ : ℂ)‖} < η := by
  let μY := ProbabilityTheory.multivariateGaussian 0 (quasiArithGaussianCov θ f)
  have htd := tendstoInDistribution_quasiArithEstimator (P' := μY) (Z := id) hf θ hint2 hind hlaw
    ⟨aemeasurable_id, Measure.map_id⟩
  let C : ℕ → Set (EuclideanSpace ℝ (Fin 2)) := fun M ↦ {v | ((M : ℝ) + 1) ≤ ‖v‖}
  have hC_closed : ∀ M, IsClosed (C M) := fun _ ↦ isClosed_le continuous_const continuous_norm
  have hC_anti : Antitone C := fun a b hab v hv ↦ by
    change ((a : ℝ) + 1) ≤ ‖v‖
    have hbv : ((b : ℝ) + 1) ≤ ‖v‖ := hv
    have hab' : (a : ℝ) ≤ (b : ℝ) := Nat.cast_le.mpr hab
    linarith
  have hC_inter : (⋂ M : ℕ, C M) = ∅ := by
    ext v; simp only [mem_iInter, mem_empty_iff_false, iff_false, not_forall, C,
      mem_ofPred_eq, not_le]
    obtain ⟨M, hM⟩ := exists_nat_gt ‖v‖
    exact ⟨M, by linarith⟩
  have htend : Tendsto (fun M : ℕ ↦ μY (C M)) atTop (𝓝 0) := by
    simpa only [Function.comp_def, hC_inter, measure_empty] using
      tendsto_measure_iInter_atTop (fun M ↦ (hC_closed M).nullMeasurableSet) hC_anti
        ⟨0, measure_ne_top μY _⟩
  obtain ⟨M, hM⟩ := (htend.eventually (gt_mem_nhds (ENNReal.ofReal_pos.mpr (half_pos hη)))).exists
  let R : ℝ := (M : ℝ) + 1
  have hR1 : 1 ≤ R := le_add_of_nonneg_left (Nat.cast_nonneg M)
  have hlim_id : (⟨μY.map id, inferInstance⟩ : ProbabilityMeasure (EuclideanSpace ℝ (Fin 2))) =
      ⟨μY, inferInstance⟩ := Subtype.ext Measure.map_id
  have hlimsup := ProbabilityMeasure.limsup_measure_closed_le_of_tendsto htd.tendsto (hC_closed M)
  rw [hlim_id] at hlimsup
  have hlt : (atTop.limsup fun n : ℕ ↦
      (P.map (fun ω ↦ complexEquivEuclidean
        (((n : ℝ).sqrt : ℂ) * (quasiArithEstimator U f X n ω - (θ : ℂ))))) (C M)) <
      ENNReal.ofReal η :=
    hlimsup.trans_lt (hM.trans ((ENNReal.ofReal_lt_ofReal_iff hη).mpr (half_lt_self hη)))
  refine ⟨R, hR1, ?_⟩
  filter_upwards [eventually_lt_of_limsup_lt hlt] with n hn
  have hmap : (P.map (fun ω ↦ complexEquivEuclidean
        (((n : ℝ).sqrt : ℂ) * (quasiArithEstimator U f X n ω - (θ : ℂ))))) (C M) =
      P {ω | R ≤ (n : ℝ).sqrt * ‖quasiArithEstimator U f X n ω - (θ : ℂ)‖} := by
    rw [Measure.map_apply_of_aemeasurable (htd.forall_aemeasurable n) (hC_closed M).measurableSet]
    congr 1; ext ω
    simp only [C, R, mem_preimage, mem_ofPred_eq, norm_complexEquivEuclidean, norm_mul,
      Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  rw [hmap] at hn
  exact ENNReal.toReal_lt_of_lt_ofReal hn

private noncomputable def oneStepTaylorRem (θ : ℍ) (y : ℂ) (x : ℝ) : ℂ :=
  let d : ℂ := y - (θ : ℂ)
  let U : ℂ := cayleyKernel (x : ℂ) θ
  rawCayley x y -
    (U - d / (2 * Complex.I * (θ.im : ℂ)) +
      ((d + starRingEnd ℂ d) / (2 * Complex.I * (θ.im : ℂ))) * U -
      (starRingEnd ℂ d / (2 * Complex.I * (θ.im : ℂ))) * U ^ 2)

private theorem norm_oneStepTaylorRem_le (θ : ℍ) {y : ℂ}
    (hy : ‖y - (θ : ℂ)‖ ≤ θ.im / 2) (x : ℝ) :
    ‖oneStepTaylorRem θ y x‖ ≤ 4 * ‖y - (θ : ℂ)‖ ^ 2 / θ.im ^ 2 := by
  have him : 0 < θ.im := θ.im_pos
  let d : ℂ := y - (θ : ℂ)
  have hy_im : θ.im / 2 ≤ y.im := by
    have him_d : |d.im| ≤ ‖d‖ := Complex.abs_im_le_norm d
    have hd_im : d.im = y.im - θ.im := by simp [d]
    linarith [neg_abs_le d.im]
  let t : ℍ := ⟨y, by linarith⟩
  have hxθ : (x : ℂ) - starRingEnd ℂ (θ : ℂ) ≠ 0 := ofReal_sub_conj_ne_zero x θ
  have hxy : (x : ℂ) - starRingEnd ℂ y ≠ 0 := ofReal_sub_conj_ne_zero x t
  have hθ_conj : 2 * Complex.I * (θ.im : ℂ) = (θ : ℂ) - starRingEnd ℂ (θ : ℂ) := by
    apply Complex.ext <;> simp; ring
  have hθ_ne : (θ : ℂ) - starRingEnd ℂ (θ : ℂ) ≠ 0 :=
    sub_conj_ne_zero_of_im_nonneg θ.im_pos.le θ
  have hrem_eq : oneStepTaylorRem θ y x =
      ((starRingEnd ℂ d * cayleyKernel (x : ℂ) θ - d) * starRingEnd ℂ d) /
        (((x : ℂ) - starRingEnd ℂ (θ : ℂ)) * ((x : ℂ) - starRingEnd ℂ y)) := by
    dsimp [oneStepTaylorRem, d]
    rw [hθ_conj, rawCayley_apply, cayleyKernel_apply, map_sub]
    field_simp [hxθ, hxy, hθ_ne]
    ring
  have hxθ_ge : θ.im ≤ ‖(x : ℂ) - starRingEnd ℂ (θ : ℂ)‖ := by
    have heq : ((x : ℂ) - starRingEnd ℂ (θ : ℂ)).im = θ.im := by simp
    exact (le_abs_self θ.im).trans (by rw [← heq]; exact Complex.abs_im_le_norm _)
  have hxy_ge : θ.im / 2 ≤ ‖(x : ℂ) - starRingEnd ℂ y‖ := by
    have heq : ((x : ℂ) - starRingEnd ℂ y).im = y.im := by simp
    exact hy_im.trans ((le_abs_self y.im).trans (by rw [← heq]; exact Complex.abs_im_le_norm _))
  have hnum_le :
      ‖(starRingEnd ℂ d * cayleyKernel (x : ℂ) θ - d) * starRingEnd ℂ d‖ ≤ 2 * ‖d‖ ^ 2 := by
    rw [norm_mul, Complex.norm_conj]
    have h1 : ‖starRingEnd ℂ d * cayleyKernel (x : ℂ) θ - d‖ ≤ 2 * ‖d‖ := by
      calc ‖starRingEnd ℂ d * cayleyKernel (x : ℂ) θ - d‖
        _ ≤ ‖starRingEnd ℂ d * cayleyKernel (x : ℂ) θ‖ + ‖d‖ := norm_sub_le _ _
        _ = 2 * ‖d‖ := by rw [norm_mul, Complex.norm_conj, norm_cayleyKernel_ofReal]; ring
    nlinarith [norm_nonneg d]
  rw [hrem_eq, norm_div, norm_mul ((x : ℂ) - starRingEnd ℂ (θ : ℂ)) ((x : ℂ) - starRingEnd ℂ y)]
  calc ‖(starRingEnd ℂ d * cayleyKernel (x : ℂ) θ - d) * starRingEnd ℂ d‖ /
        (‖(x : ℂ) - starRingEnd ℂ (θ : ℂ)‖ * ‖(x : ℂ) - starRingEnd ℂ y‖)
    _ ≤ (2 * ‖d‖ ^ 2) / (θ.im * (θ.im / 2)) := by
      refine div_le_div₀ (by positivity) hnum_le (by positivity)
        (mul_le_mul hxθ_ge hxy_ge (by positivity) (him.le.trans hxθ_ge))
    _ = 4 * ‖d‖ ^ 2 / θ.im ^ 2 := by field_simp [him.ne']; ring

/-- Local second-order linearization error for `oneStepFrom x y`: whenever `n ≥ 1` and
`‖y - θ‖ ≤ θ.im / 2`, the leading `y - θ` term cancels identically against the Fisher-scoring
step, leaving `(2 * θ.im * I / n) * ∑ cayleyKernel (x j) θ` up to a quadratic/bilinear remainder
bounded by `15 * ‖y - θ‖ ^ 2 / θ.im + 5 * ‖y - θ‖ * (‖meanU‖ + ‖meanU2‖)`. -/
theorem norm_oneStepFrom_sub_linear_le (θ : ℍ) {n : ℕ} (hn : 1 ≤ n) (x : Fin n → ℝ)
    {y : ℂ} (hy : ‖y - (θ : ℂ)‖ ≤ θ.im / 2) :
    ‖oneStepFrom x y - (θ : ℂ) -
        (2 * (θ.im : ℂ) * Complex.I / (n : ℂ)) * ∑ j : Fin n, cayleyKernel (x j : ℂ) θ‖ ≤
      15 * ‖y - (θ : ℂ)‖ ^ 2 / θ.im +
        5 * ‖y - (θ : ℂ)‖ *
          (‖(n : ℂ)⁻¹ * ∑ j : Fin n, cayleyKernel (x j : ℂ) θ‖ +
            ‖(n : ℂ)⁻¹ * ∑ j : Fin n, cayleyKernel (x j : ℂ) θ ^ 2‖) := by
  have him : 0 < θ.im := θ.im_pos
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hn_c : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have him_c : (θ.im : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr him.ne'
  let d : ℂ := y - (θ : ℂ)
  let meanU : ℂ := (n : ℂ)⁻¹ * ∑ j : Fin n, cayleyKernel (x j : ℂ) θ
  let meanU2 : ℂ := (n : ℂ)⁻¹ * ∑ j : Fin n, cayleyKernel (x j : ℂ) θ ^ 2
  let meanRem : ℂ := (n : ℂ)⁻¹ * ∑ j : Fin n, oneStepTaylorRem θ y (x j)
  have hsum_raw : (n : ℂ)⁻¹ * ∑ j : Fin n, rawCayley (x j) y =
      meanU - d / (2 * Complex.I * (θ.im : ℂ)) +
        ((d + starRingEnd ℂ d) / (2 * Complex.I * (θ.im : ℂ))) * meanU -
        (starRingEnd ℂ d / (2 * Complex.I * (θ.im : ℂ))) * meanU2 + meanRem := by
    have hpt : ∀ j : Fin n, rawCayley (x j) y =
        cayleyKernel (x j : ℂ) θ - d / (2 * Complex.I * (θ.im : ℂ)) +
          ((d + starRingEnd ℂ d) / (2 * Complex.I * (θ.im : ℂ))) * cayleyKernel (x j : ℂ) θ -
          (starRingEnd ℂ d / (2 * Complex.I * (θ.im : ℂ))) * cayleyKernel (x j : ℂ) θ ^ 2 +
          oneStepTaylorRem θ y (x j) := fun j ↦ by
      dsimp [oneStepTaylorRem, d]; ring
    simp_rw [hpt, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_add_distrib,
      Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    dsimp [meanU, meanU2, meanRem]
    field_simp [hn_c]
  have hid : oneStepFrom x y - (θ : ℂ) -
        (2 * (θ.im : ℂ) * Complex.I / (n : ℂ)) * ∑ j : Fin n, cayleyKernel (x j : ℂ) θ =
      2 * Complex.I * ((y.im - θ.im : ℝ) : ℂ) * meanU -
        (((y.im - θ.im : ℝ) : ℂ) / (θ.im : ℂ)) * d +
        (((y.im : ℂ) / (θ.im : ℂ)) * (d + starRingEnd ℂ d)) * meanU -
        (((y.im : ℂ) / (θ.im : ℂ)) * starRingEnd ℂ d) * meanU2 +
        (2 * (y.im : ℂ) * Complex.I) * meanRem := by
    rw [oneStepFrom_apply]
    have h1 : (2 * (y.im : ℂ) * Complex.I / (n : ℂ)) * ∑ j : Fin n, rawCayley (x j) y =
        (2 * (y.im : ℂ) * Complex.I) * ((n : ℂ)⁻¹ * ∑ j : Fin n, rawCayley (x j) y) := by ring
    have h2 : (2 * (θ.im : ℂ) * Complex.I / (n : ℂ)) * ∑ j : Fin n, cayleyKernel (x j : ℂ) θ =
        (2 * (θ.im : ℂ) * Complex.I) * meanU := by dsimp [meanU]; ring
    rw [h1, h2, hsum_raw]
    have him_diff : ((y.im - θ.im : ℝ) : ℂ) = (y.im : ℂ) - (θ.im : ℂ) := by push_cast; rfl
    rw [him_diff]
    have hI_ne : (Complex.I : ℂ) ≠ 0 := Complex.I_ne_zero
    field_simp [him_c, hI_ne]
    dsimp [d]
    ring
  have habs_yim_sub : |y.im - θ.im| ≤ ‖d‖ := by
    have hd_im : d.im = y.im - θ.im := by simp [d]
    rw [← hd_im]; exact Complex.abs_im_le_norm d
  have habs_yim : |y.im| ≤ 3 * θ.im / 2 := by
    have h := abs_sub_abs_le_abs_sub y.im θ.im
    rw [abs_of_pos him] at h
    linarith [hy, habs_yim_sub]
  have hyim_div : ‖(y.im : ℂ) / (θ.im : ℂ)‖ ≤ 3 / 2 := by
    rw [norm_div, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
      Real.norm_of_nonneg him.le]
    rw [div_le_div_iff₀ him two_pos]; linarith
  have hrem_le : ‖meanRem‖ ≤ 4 * ‖d‖ ^ 2 / θ.im ^ 2 := by
    dsimp [meanRem]
    rw [norm_mul, norm_inv, Complex.norm_natCast]
    have hn_inv_nn : (0 : ℝ) ≤ (n : ℝ)⁻¹ := inv_nonneg.mpr hn_pos.le
    calc (n : ℝ)⁻¹ * ‖∑ j : Fin n, oneStepTaylorRem θ y (x j)‖
      _ ≤ (n : ℝ)⁻¹ * ∑ j : Fin n, ‖oneStepTaylorRem θ y (x j)‖ :=
        mul_le_mul_of_nonneg_left (norm_sum_le _ _) hn_inv_nn
      _ ≤ (n : ℝ)⁻¹ * ∑ _ : Fin n, (4 * ‖d‖ ^ 2 / θ.im ^ 2) :=
        mul_le_mul_of_nonneg_left
          (Finset.sum_le_sum fun j _ ↦ norm_oneStepTaylorRem_le θ hy (x j)) hn_inv_nn
      _ = 4 * ‖d‖ ^ 2 / θ.im ^ 2 := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        field_simp [hn_pos.ne']
  have ht1 : ‖2 * Complex.I * ((y.im - θ.im : ℝ) : ℂ) * meanU‖ ≤ 2 * ‖d‖ * ‖meanU‖ := by
    rw [norm_mul, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_I, mul_one,
      Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left habs_yim_sub zero_le_two)
      (norm_nonneg _)
  have ht2 : ‖(((y.im - θ.im : ℝ) : ℂ) / (θ.im : ℂ)) * d‖ ≤ ‖d‖ ^ 2 / θ.im := by
    rw [norm_mul, norm_div, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
      Real.norm_of_nonneg him.le, div_mul_eq_mul_div, sq]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right habs_yim_sub (norm_nonneg d))
      him.le
  have ht3 : ‖(((y.im : ℂ) / (θ.im : ℂ)) * (d + starRingEnd ℂ d)) * meanU‖ ≤
      3 * ‖d‖ * ‖meanU‖ := by
    rw [norm_mul, norm_mul]
    have hd2 : ‖d + starRingEnd ℂ d‖ ≤ 2 * ‖d‖ :=
      (norm_add_le _ _).trans_eq (by rw [Complex.norm_conj]; ring)
    have hmul : ‖(y.im : ℂ) / (θ.im : ℂ)‖ * ‖d + starRingEnd ℂ d‖ ≤ 3 * ‖d‖ :=
      (mul_le_mul hyim_div hd2 (norm_nonneg _) (by positivity)).trans_eq (by ring)
    exact mul_le_mul_of_nonneg_right hmul (norm_nonneg _)
  have ht4 : ‖(((y.im : ℂ) / (θ.im : ℂ)) * starRingEnd ℂ d) * meanU2‖ ≤
      2 * ‖d‖ * ‖meanU2‖ := by
    rw [norm_mul, norm_mul, Complex.norm_conj]
    have hmul : ‖(y.im : ℂ) / (θ.im : ℂ)‖ * ‖d‖ ≤ 2 * ‖d‖ :=
      (mul_le_mul_of_nonneg_right hyim_div (norm_nonneg d)).trans
        (by nlinarith [norm_nonneg d])
    exact mul_le_mul_of_nonneg_right hmul (norm_nonneg _)
  have ht5 : ‖(2 * (y.im : ℂ) * Complex.I) * meanRem‖ ≤ 12 * ‖d‖ ^ 2 / θ.im := by
    rw [norm_mul, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real,
      Real.norm_eq_abs, Complex.norm_I, mul_one]
    calc (2 * |y.im|) * ‖meanRem‖
      _ ≤ (2 * (3 * θ.im / 2)) * (4 * ‖d‖ ^ 2 / θ.im ^ 2) :=
        mul_le_mul (mul_le_mul_of_nonneg_left habs_yim zero_le_two) hrem_le
          (norm_nonneg _) (by positivity)
      _ = 12 * ‖d‖ ^ 2 / θ.im := by field_simp [him.ne']; ring
  rw [hid]
  have htri :
      ‖2 * Complex.I * ((y.im - θ.im : ℝ) : ℂ) * meanU -
          (((y.im - θ.im : ℝ) : ℂ) / (θ.im : ℂ)) * d +
          (((y.im : ℂ) / (θ.im : ℂ)) * (d + starRingEnd ℂ d)) * meanU -
          (((y.im : ℂ) / (θ.im : ℂ)) * starRingEnd ℂ d) * meanU2 +
          (2 * (y.im : ℂ) * Complex.I) * meanRem‖ ≤
        ‖2 * Complex.I * ((y.im - θ.im : ℝ) : ℂ) * meanU‖ +
          ‖(((y.im - θ.im : ℝ) : ℂ) / (θ.im : ℂ)) * d‖ +
          ‖(((y.im : ℂ) / (θ.im : ℂ)) * (d + starRingEnd ℂ d)) * meanU‖ +
          ‖(((y.im : ℂ) / (θ.im : ℂ)) * starRingEnd ℂ d) * meanU2‖ +
          ‖(2 * (y.im : ℂ) * Complex.I) * meanRem‖ := by
    calc _ ≤ ‖_ - (((y.im : ℂ) / (θ.im : ℂ)) * starRingEnd ℂ d) * meanU2‖ + _ := norm_add_le _ _
      _ ≤ ‖_ + (((y.im : ℂ) / (θ.im : ℂ)) * (d + starRingEnd ℂ d)) * meanU‖ + _ + _ :=
        add_le_add_left (norm_sub_le _ _) _
      _ ≤ ‖_ - (((y.im - θ.im : ℝ) : ℂ) / (θ.im : ℂ)) * d‖ + _ + _ + _ :=
        add_le_add_left (add_le_add_left (norm_add_le _ _) _) _
      _ ≤ _ := add_le_add_left (add_le_add_left (add_le_add_left (norm_sub_le _ _) _) _) _
  have hsq_le : ‖d‖ ^ 2 / θ.im + 12 * (‖d‖ ^ 2 / θ.im) ≤ 15 * (‖d‖ ^ 2 / θ.im) := by
    have : 0 ≤ ‖d‖ ^ 2 / θ.im := by positivity
    linarith
  have hlin_le : 2 * ‖d‖ * ‖meanU‖ + 3 * ‖d‖ * ‖meanU‖ + 2 * ‖d‖ * ‖meanU2‖ ≤
      5 * ‖d‖ * (‖meanU‖ + ‖meanU2‖) := by
    nlinarith [norm_nonneg d, norm_nonneg meanU, norm_nonneg meanU2]
  have ht5' : ‖(2 * (y.im : ℂ) * Complex.I) * meanRem‖ ≤ 12 * (‖d‖ ^ 2 / θ.im) := by
    simpa [mul_div_assoc] using ht5
  have hrhs : 15 * ‖d‖ ^ 2 / θ.im = 15 * (‖d‖ ^ 2 / θ.im) := by ring
  change _ ≤ 15 * ‖d‖ ^ 2 / θ.im + 5 * ‖d‖ * (‖meanU‖ + ‖meanU2‖)
  linarith [htri, ht1, ht2, ht3, ht4, ht5', hsq_le, hlin_le, hrhs]

/-- Universal pointwise error bound for `oneStepFrom x y` across **all** `y ∈ ℂ` (including
boundary values `y ∈ ℝ` and lower-half-plane values): for `1 ≤ n`,
`‖oneStepFrom x y - θ‖ ≤ 11 * ‖y - θ‖ + 2 * θ.im * ‖n⁻¹ ∑_{j < n} cayleyKernel (x_j) θ‖`. -/
theorem norm_oneStepFrom_sub_le (θ : ℍ) {n : ℕ} (hn : 1 ≤ n) (x : Fin n → ℝ) (y : ℂ) :
    ‖oneStepFrom x y - (θ : ℂ)‖ ≤
      11 * ‖y - (θ : ℂ)‖ +
        2 * θ.im * ‖(n : ℂ)⁻¹ * ∑ j : Fin n, cayleyKernel (x j : ℂ) θ‖ := by
  have him : 0 < θ.im := θ.im_pos
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  let meanU : ℂ := (n : ℂ)⁻¹ * ∑ j : Fin n, cayleyKernel (x j : ℂ) θ
  have him_diff : |y.im - θ.im| ≤ ‖y - (θ : ℂ)‖ := by
    have hd : (y - (θ : ℂ)).im = y.im - θ.im := by simp
    rw [← hd]; exact Complex.abs_im_le_norm _
  rcases lt_trichotomy 0 y.im with hy_pos | hy_zero | hy_neg
  · let s : ℍ := ⟨y, hy_pos⟩
    have hraw_eq : ∀ j : Fin n, rawCayley (x j) y = cayleyKernel (x j : ℂ) s := fun j ↦ by
      rw [rawCayley_apply, cayleyKernel_apply]
    have hid : oneStepFrom x y - (θ : ℂ) =
        (y - (θ : ℂ)) +
          (2 * (y.im : ℂ) * Complex.I / (n : ℂ)) *
            ∑ j : Fin n, (cayleyKernel (x j : ℂ) s - cayleyKernel (x j : ℂ) θ) +
          (2 * ((y.im - θ.im : ℝ) : ℂ) * Complex.I) * meanU +
          (2 * (θ.im : ℂ) * Complex.I) * meanU := by
      rw [oneStepFrom_apply]
      simp_rw [hraw_eq, Finset.sum_sub_distrib]
      dsimp [meanU]
      push_cast
      ring
    have hdiff_sum :
        ‖(2 * (y.im : ℂ) * Complex.I / (n : ℂ)) *
            ∑ j : Fin n, (cayleyKernel (x j : ℂ) s - cayleyKernel (x j : ℂ) θ)‖ ≤
          4 * ‖y - (θ : ℂ)‖ := by
      rw [norm_mul, norm_div, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real,
        Real.norm_of_nonneg hy_pos.le, Complex.norm_I, mul_one, Complex.norm_natCast]
      calc (2 * y.im / (n : ℝ)) *
            ‖∑ j : Fin n, (cayleyKernel (x j : ℂ) s - cayleyKernel (x j : ℂ) θ)‖
        _ ≤ (2 * y.im / (n : ℝ)) *
            ∑ j : Fin n, ‖cayleyKernel (x j : ℂ) s - cayleyKernel (x j : ℂ) θ‖ :=
          mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)
        _ ≤ (2 * y.im / (n : ℝ)) * ∑ _ : Fin n, (2 * ‖(θ : ℂ) - y‖ / y.im) := by
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ ↦ ?_) (by positivity)
          rw [norm_sub_rev]
          exact norm_cayleyKernel_sub_le (x j) θ s
        _ = 4 * ‖y - (θ : ℂ)‖ := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
            norm_sub_rev (θ : ℂ) y]
          field_simp [hn_pos.ne', hy_pos.ne']
          ring
    have h2 : ‖(2 * ((y.im - θ.im : ℝ) : ℂ) * Complex.I) * meanU‖ ≤
        2 * ‖y - (θ : ℂ)‖ := by
      have hu_le : ‖meanU‖ ≤ 1 := by
        dsimp [meanU]
        rw [norm_mul, norm_inv, Complex.norm_natCast]
        calc (n : ℝ)⁻¹ * ‖∑ j : Fin n, cayleyKernel (x j : ℂ) θ‖
          _ ≤ (n : ℝ)⁻¹ * ∑ j : Fin n, ‖cayleyKernel (x j : ℂ) θ‖ :=
            mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)
          _ = 1 := by simp [norm_cayleyKernel_ofReal, hn_pos.ne']
      rw [norm_mul, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real, Real.norm_eq_abs,
        Complex.norm_I, mul_one]
      calc (2 * |y.im - θ.im|) * ‖meanU‖
        _ ≤ (2 * ‖y - (θ : ℂ)‖) * 1 :=
          mul_le_mul (mul_le_mul_of_nonneg_left him_diff zero_le_two) hu_le
            (norm_nonneg _) (by positivity)
        _ = 2 * ‖y - (θ : ℂ)‖ := mul_one _
    have h3 : ‖(2 * (θ.im : ℂ) * Complex.I) * meanU‖ = 2 * θ.im * ‖meanU‖ := by
      rw [norm_mul, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real,
        Real.norm_of_nonneg him.le, Complex.norm_I, mul_one]
    rw [hid]
    calc ‖_ + _ + _ + _‖
      _ ≤ ‖_ + _ + _‖ + ‖(2 * (θ.im : ℂ) * Complex.I) * meanU‖ := norm_add_le _ _
      _ ≤ ‖_ + _‖ + ‖(2 * ((y.im - θ.im : ℝ) : ℂ) * Complex.I) * meanU‖ + _ :=
        add_le_add_left (norm_add_le _ _) _
      _ ≤ ‖y - (θ : ℂ)‖ + _ + _ + _ :=
        add_le_add_left (add_le_add_left (norm_add_le _ _) _) _
      _ ≤ 7 * ‖y - (θ : ℂ)‖ + 2 * θ.im * ‖meanU‖ := by linarith [hdiff_sum, h2, h3]
      _ ≤ 11 * ‖y - (θ : ℂ)‖ + 2 * θ.im * ‖meanU‖ := by linarith [norm_nonneg (y - (θ : ℂ))]
  · rw [oneStepFrom_apply, ← hy_zero]
    simp only [Complex.ofReal_zero, mul_zero, zero_mul, zero_div, add_zero]
    have hnn : 0 ≤ 2 * θ.im * ‖meanU‖ := by positivity
    linarith [norm_nonneg (y - (θ : ℂ))]
  · have hraw_norm : ∀ j : Fin n, ‖rawCayley (x j) y‖ = 1 := fun j ↦ by
      rw [rawCayley_apply, norm_div]
      have hconj : (x j : ℂ) - starRingEnd ℂ y = starRingEnd ℂ ((x j : ℂ) - y) := by simp
      rw [hconj, Complex.norm_conj]
      have hne : ‖(x j : ℂ) - y‖ ≠ 0 := by
        rw [norm_ne_zero_iff, sub_ne_zero]
        intro hEq
        have him0 : ((x j : ℂ)).im = y.im := congrArg Complex.im hEq
        simp only [Complex.ofReal_im] at him0
        linarith
      exact div_self hne
    have hy_abs : |y.im| ≤ ‖y - (θ : ℂ)‖ := by
      rw [abs_of_neg hy_neg]
      have : θ.im - y.im ≤ |y.im - θ.im| := by
        rw [abs_sub_comm]; exact le_abs_self _
      linarith [him_diff]
    rw [oneStepFrom_apply, add_sub_right_comm]
    have hstep_le :
        ‖(2 * (y.im : ℂ) * Complex.I / (n : ℂ)) * ∑ j : Fin n, rawCayley (x j) y‖ ≤
          2 * ‖y - (θ : ℂ)‖ := by
      rw [norm_mul, norm_div, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real,
        Real.norm_eq_abs, Complex.norm_I, mul_one, Complex.norm_natCast]
      calc (2 * |y.im| / (n : ℝ)) * ‖∑ j : Fin n, rawCayley (x j) y‖
        _ ≤ (2 * |y.im| / (n : ℝ)) * ∑ j : Fin n, ‖rawCayley (x j) y‖ :=
          mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)
        _ = 2 * |y.im| := by
          simp only [hraw_norm, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
            nsmul_eq_mul, mul_one]
          field_simp [hn_pos.ne']
        _ ≤ 2 * ‖y - (θ : ℂ)‖ := mul_le_mul_of_nonneg_left hy_abs zero_le_two
    have hnn : 0 ≤ 2 * θ.im * ‖meanU‖ := by positivity
    calc ‖y - (θ : ℂ) + (2 * (y.im : ℂ) * Complex.I / (n : ℂ)) * ∑ j : Fin n, rawCayley (x j) y‖
      _ ≤ ‖y - (θ : ℂ)‖ +
          ‖(2 * (y.im : ℂ) * Complex.I / (n : ℂ)) * ∑ j : Fin n, rawCayley (x j) y‖ :=
        norm_add_le _ _
      _ ≤ 3 * ‖y - (θ : ℂ)‖ := by linarith
      _ ≤ 11 * ‖y - (θ : ℂ)‖ + 2 * θ.im * ‖meanU‖ := by linarith [norm_nonneg (y - (θ : ℂ))]

end Papers.arxiv_2104_06112

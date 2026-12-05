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
public import Papers.arxiv_2104_06112.BahadurSlope
public import Papers.arxiv_2104_06112.BenchmarkGenerators
public import Papers.arxiv_2104_06112.Defs
public import Papers.arxiv_2104_06112.MedianAdjusted

import PaperLib.Probability.CentralLimitTheorem.PolyaSlutsky
import Papers.arxiv_2104_06112.Likelihood
import TauCeti.Probability.Distributions.Gaussian.Affine

/-!
# Asymptotic Normality of the One-Step Cauchy Estimator

This module formalizes the inverse-Fisher central limit theorem (Eq. (4.3)) and consistency in
probability for the one-step Cauchy estimator `oneStepEstimator` (`Z_n`) in `arXiv:2104.06112v2`
under standard Lean axioms:

* **Fisher-step covariance and linear CLT (`covMatrix_fisherStep`,
  `tendstoInDistribution_fisherStepSum`)**: Shows that the normalized Cayley-kernel score
  `(2 * θ.im * I / √n) * ∑_{j < n} cayleyKernel (X_j) θ` converges in distribution on
  `EuclideanSpace ℝ (Fin 2)` to `N(0, 2 Im(θ)² I₂)`.
* **Asymptotic normality of `oneStepEstimator` (Eq. (4.3), `\label{Z-Fisher}`, line 354, and
  Erratum 2b)**: Proves that `√n • (Z_n - θ)` converges in distribution on
  `EuclideanSpace ℝ (Fin 2)` to the inverse-Fisher bivariate normal law `N(0, 2 Im(θ)² I₂)`
  (`tendsto_oneStepEstimator_multivariateGaussian` and `tendstoInDistribution_oneStepEstimator`),
  together with consistency in probability (`tendsto_measureReal_oneStepEstimator_sub_gt`) and the
  non-degeneracy disproof `multivariateGaussian_invFisher_ne_printedFisher` distinguishing
  `(2 Im(I)²) • 1` from the printed reciprocal `(1 / (2 Im(I)²)) • 1`.

## Main declarations

* `Papers.«arxiv-2104.06112».covMatrix_fisherStep`
* `Papers.«arxiv-2104.06112».tendstoInDistribution_fisherStepSum`
* `Papers.«arxiv-2104.06112».tendstoInDistribution_oneStepEstimator`
* `Papers.«arxiv-2104.06112».tendsto_oneStepEstimator_multivariateGaussian`
* `Papers.«arxiv-2104.06112».tendsto_measureReal_oneStepEstimator_sub_gt`
* `Papers.«arxiv-2104.06112».multivariateGaussian_invFisher_ne_printedFisher`

## Source correspondence

* Section 4 (`2-LDP-GM-revision.tex`, lines 349–360) & Section 6.3 (lines 872–885):
  Eq. (4.3) (`\label{Z-Fisher}`).

## Formalization notes

* Formalizes the true inverse-Fisher covariance `(2 * θ.im ^ 2) • 1` in Eq. (4.3)
  (`\label{Z-Fisher}`) and proves `multivariateGaussian_invFisher_ne_printedFisher` refuting the
  un-inverted matrix `(1 / (2 * θ.im ^ 2)) • 1` printed on line 354; see
  `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2104_06112

open MeasureTheory ProbabilityTheory Complex UpperHalfPlane Filter Topology Set
open scoped ENNReal NNReal Real RealInnerProductSpace

/-- Covariance matrix of the Fisher-scoring step
`2 * θ.im * I * cayleyKernel (x : ℂ) θ` under `cauchyUHP θ` equals `(2 * θ.im ^ 2) • 1`. -/
theorem covMatrix_fisherStep (θ : ℍ) :
    TauCeti.covMatrix
        ((cauchyUHP θ).map (fun x : ℝ ↦
          complexEquivEuclidean (2 * (θ.im : ℂ) * Complex.I * cayleyKernel (x : ℂ) θ))) =
      (2 * θ.im ^ 2) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
  let g : ℝ → ℂ := fun x ↦ 2 * (θ.im : ℂ) * Complex.I * cayleyKernel (x : ℂ) θ
  let gE : ℝ → EuclideanSpace ℝ (Fin 2) := fun x ↦ complexEquivEuclidean (g x)
  have hg_cont : Continuous g := by
    refine continuous_const.mul ?_
    have hc : Continuous (fun x : ℝ ↦ ((x : ℂ) - (θ : ℂ)) / ((x : ℂ) - starRingEnd ℂ (θ : ℂ))) :=
      (Complex.continuous_ofReal.sub continuous_const).div
        (Complex.continuous_ofReal.sub continuous_const) fun x ↦ ofReal_sub_conj_ne_zero x θ
    exact hc.congr fun x ↦ (cayleyKernel_apply (x : ℂ) θ).symm
  have hg_bdd : ∀ x : ℝ, ‖g x‖ = 2 * θ.im := fun x ↦ by
    dsimp [g]
    rw [norm_mul, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real,
      Real.norm_of_nonneg θ.im_pos.le, Complex.norm_I, mul_one, norm_cayleyKernel_ofReal, mul_one]
  have hgE_Lp : MemLp gE 2 (cauchyUHP θ) := by
    refine MemLp.of_bound (complexEquivEuclidean.continuous.comp hg_cont).aestronglyMeasurable
      (2 * θ.im) (ae_of_all _ fun x ↦ ?_)
    dsimp [gE]; rw [norm_complexEquivEuclidean, hg_bdd x]
  have hint_g : Integrable g (cauchyUHP θ) :=
    Integrable.of_bound hg_cont.aestronglyMeasurable (2 * θ.im)
      (ae_of_all _ fun x ↦ (hg_bdd x).le)
  have hmean_U : ∫ x : ℝ, cayleyKernel (x : ℂ) θ ∂cauchyUHP θ = 0 := by
    rw [integral_cayleyKernel_cauchyUHP, cayleyKernel_self]
  have hmean_g : ∫ x : ℝ, g x ∂cauchyUHP θ = 0 := by
    dsimp [g]
    rw [integral_const_mul, hmean_U, mul_zero]
  have hmean_re : ∫ x : ℝ, (g x).re ∂cauchyUHP θ = 0 := by
    have hc := Complex.reCLM.integral_comp_comm hint_g
    change (∫ x : ℝ, (g x).re ∂cauchyUHP θ) = (∫ x : ℝ, g x ∂cauchyUHP θ).re at hc
    rw [hc, hmean_g, Complex.zero_re]
  have hmean_im : ∫ x : ℝ, (g x).im ∂cauchyUHP θ = 0 := by
    have hc := Complex.imCLM.integral_comp_comm hint_g
    change (∫ x : ℝ, (g x).im ∂cauchyUHP θ) = (∫ x : ℝ, g x ∂cauchyUHP θ).im at hc
    rw [hc, hmean_g, Complex.zero_im]
  have hg2_eq : ∀ x : ℝ,
      g x ^ 2 = -(4 * (θ.im : ℂ) ^ 2) * cayleyKernel (x : ℂ) θ ^ 2 := fun x ↦ by
    dsimp [g]
    calc (2 * (θ.im : ℂ) * Complex.I * cayleyKernel (x : ℂ) θ) ^ 2
      _ = 4 * (θ.im : ℂ) ^ 2 * Complex.I ^ 2 * cayleyKernel (x : ℂ) θ ^ 2 := by ring
      _ = -(4 * (θ.im : ℂ) ^ 2) * cayleyKernel (x : ℂ) θ ^ 2 := by rw [Complex.I_sq]; ring
  have hint_g2 : Integrable (fun x : ℝ ↦ g x ^ 2) (cauchyUHP θ) :=
    Integrable.of_bound (hg_cont.pow 2).aestronglyMeasurable ((2 * θ.im) ^ 2)
      (ae_of_all _ fun x ↦ by rw [norm_pow, hg_bdd x])
  have hmean_g2 : ∫ x : ℝ, g x ^ 2 ∂cauchyUHP θ = 0 := by
    simp_rw [hg2_eq]
    rw [integral_const_mul, integral_cayleyKernel_pow_self_eq_zero θ (by norm_num : 1 ≤ 2),
      mul_zero]
  have hre_g2 : ∫ x : ℝ, ((g x).re ^ 2 - (g x).im ^ 2) ∂cauchyUHP θ = 0 := by
    have hc := Complex.reCLM.integral_comp_comm hint_g2
    change (∫ x : ℝ, (g x ^ 2).re ∂cauchyUHP θ) = (∫ x : ℝ, g x ^ 2 ∂cauchyUHP θ).re at hc
    have hpt : ∀ x : ℝ, (g x ^ 2).re = (g x).re ^ 2 - (g x).im ^ 2 := fun x ↦ by
      rw [sq, Complex.mul_re]; ring
    simp_rw [hpt] at hc
    rw [hc, hmean_g2, Complex.zero_re]
  have him_g2 : ∫ x : ℝ, (2 * ((g x).re * (g x).im)) ∂cauchyUHP θ = 0 := by
    have hc := Complex.imCLM.integral_comp_comm hint_g2
    change (∫ x : ℝ, (g x ^ 2).im ∂cauchyUHP θ) = (∫ x : ℝ, g x ^ 2 ∂cauchyUHP θ).im at hc
    have hpt : ∀ x : ℝ, (g x ^ 2).im = 2 * ((g x).re * (g x).im) := fun x ↦ by
      rw [sq, Complex.mul_im]; ring
    simp_rw [hpt] at hc
    rw [hc, hmean_g2, Complex.zero_im]
  have hsum_g2 : ∫ x : ℝ, ((g x).re ^ 2 + (g x).im ^ 2) ∂cauchyUHP θ = 4 * θ.im ^ 2 := by
    have hpt : ∀ x : ℝ, (g x).re ^ 2 + (g x).im ^ 2 = 4 * θ.im ^ 2 := fun x ↦ by
      have hns : (g x).re ^ 2 + (g x).im ^ 2 = ‖g x‖ ^ 2 := by
        rw [Complex.sq_norm, Complex.normSq_apply]; ring
      rw [hns, hg_bdd x]; ring
    simp_rw [hpt, integral_const, probReal_univ, one_smul]
  have hre_Lp : MemLp (fun x : ℝ ↦ (g x).re) 2 (cauchyUHP θ) :=
    Complex.reCLM.comp_memLp'
      (MemLp.of_bound hg_cont.aestronglyMeasurable (2 * θ.im)
        (ae_of_all _ fun x ↦ (hg_bdd x).le))
  have him_Lp : MemLp (fun x : ℝ ↦ (g x).im) 2 (cauchyUHP θ) :=
    Complex.imCLM.comp_memLp'
      (MemLp.of_bound hg_cont.aestronglyMeasurable (2 * θ.im)
        (ae_of_all _ fun x ↦ (hg_bdd x).le))
  have hint_re2 : Integrable (fun x : ℝ ↦ (g x).re ^ 2) (cauchyUHP θ) := hre_Lp.integrable_sq
  have hint_im2 : Integrable (fun x : ℝ ↦ (g x).im ^ 2) (cauchyUHP θ) := him_Lp.integrable_sq
  have hint_reim : Integrable (fun x : ℝ ↦ (g x).re * (g x).im) (cauchyUHP θ) :=
    hre_Lp.integrable_mul him_Lp
  have hdiff := integral_sub hint_re2 hint_im2
  have hadd := integral_add hint_re2 hint_im2
  change (∫ x : ℝ, ((g x).re ^ 2 - (g x).im ^ 2) ∂cauchyUHP θ) = _ at hdiff
  change (∫ x : ℝ, ((g x).re ^ 2 + (g x).im ^ 2) ∂cauchyUHP θ) = _ at hadd
  rw [hre_g2] at hdiff
  rw [hsum_g2] at hadd
  have hint_re_val : ∫ x : ℝ, (g x).re ^ 2 ∂cauchyUHP θ = 2 * θ.im ^ 2 := by linarith
  have hint_im_val : ∫ x : ℝ, (g x).im ^ 2 ∂cauchyUHP θ = 2 * θ.im ^ 2 := by linarith
  have hint_prod_val : ∫ x : ℝ, (g x).re * (g x).im ∂cauchyUHP θ = 0 := by
    rw [integral_const_mul] at him_g2
    linarith
  ext i j
  rw [ProbabilityTheory.covMatrix_map_apply hgE_Lp i j]
  fin_cases i <;> fin_cases j
  · simp only [Fin.zero_eta, gE, complexEquivEuclidean_apply_zero, Matrix.smul_apply,
      Matrix.one_apply_eq, smul_eq_mul, mul_one]
    rw [covariance_eq_sub hre_Lp hre_Lp, hmean_re, mul_zero, sub_zero]
    simpa only [sq, Pi.mul_apply] using hint_re_val
  · simp only [Fin.zero_eta, Fin.mk_one, gE, complexEquivEuclidean_apply_zero,
      complexEquivEuclidean_apply_one, Matrix.smul_apply,
      Matrix.one_apply_ne (by decide : (0 : Fin 2) ≠ 1), smul_eq_mul, mul_zero]
    rw [covariance_eq_sub hre_Lp him_Lp, hmean_re, zero_mul, sub_zero]
    exact hint_prod_val
  · simp only [Fin.mk_one, Fin.zero_eta, gE, complexEquivEuclidean_apply_one,
      complexEquivEuclidean_apply_zero, Matrix.smul_apply,
      Matrix.one_apply_ne (by decide : (1 : Fin 2) ≠ 0), smul_eq_mul, mul_zero]
    rw [covariance_comm, covariance_eq_sub hre_Lp him_Lp, hmean_re, zero_mul, sub_zero]
    exact hint_prod_val
  · simp only [Fin.mk_one, gE, complexEquivEuclidean_apply_one, Matrix.smul_apply,
      Matrix.one_apply_eq, smul_eq_mul, mul_one]
    rw [covariance_eq_sub him_Lp him_Lp, hmean_im, mul_zero, sub_zero]
    simpa only [sq, Pi.mul_apply] using hint_im_val

/-- Central limit theorem for the Fisher-scoring score sum
`√n * (2 * θ.im * I / n) * ∑_{j < n} cayleyKernel (X_j) θ`. -/
theorem tendstoInDistribution_fisherStepSum {Ω Ω' : Type*} [MeasurableSpace Ω]
    [MeasurableSpace Ω'] {P : Measure Ω} [IsProbabilityMeasure P]
    {P' : Measure Ω'} [IsProbabilityMeasure P'] (θ : ℍ)
    {X : ℕ → Ω → ℝ} (hind : iIndepFun X P) (hlaw : ∀ j, HasLaw (X j) (cauchyUHP θ) P)
    {Z : Ω' → EuclideanSpace ℝ (Fin 2)}
    (hZ : HasLaw Z
      (ProbabilityTheory.multivariateGaussian 0 ((2 * θ.im ^ 2) • (1 : Matrix (Fin 2) (Fin 2) ℝ)))
      P') :
    TendstoInDistribution
      (fun (n : ℕ) ω ↦ complexEquivEuclidean
        (((n : ℝ).sqrt : ℂ) *
          ((2 * (θ.im : ℂ) * Complex.I / (n : ℂ)) *
            ∑ j : Fin n, cayleyKernel (X j ω : ℂ) θ)))
      atTop Z (fun _ ↦ P) P' := by
  let g : ℝ → ℂ := fun x ↦ 2 * (θ.im : ℂ) * Complex.I * cayleyKernel (x : ℂ) θ
  let gE : ℝ → EuclideanSpace ℝ (Fin 2) := fun x ↦ complexEquivEuclidean (g x)
  have hg_cont : Continuous g := by
    refine continuous_const.mul ?_
    have hc : Continuous (fun x : ℝ ↦ ((x : ℂ) - (θ : ℂ)) / ((x : ℂ) - starRingEnd ℂ (θ : ℂ))) :=
      (Complex.continuous_ofReal.sub continuous_const).div
        (Complex.continuous_ofReal.sub continuous_const) fun x ↦ ofReal_sub_conj_ne_zero x θ
    exact hc.congr fun x ↦ (cayleyKernel_apply (x : ℂ) θ).symm
  have hgE_cont : Continuous gE := complexEquivEuclidean.continuous.comp hg_cont
  let Ustep : ℕ → Ω → EuclideanSpace ℝ (Fin 2) := fun k ω ↦ gE (X k ω)
  have hU_indep : iIndepFun Ustep P := hind.comp (fun _ ↦ gE) (fun _ ↦ hgE_cont.measurable)
  have hU_law : ∀ k, HasLaw (Ustep k) ((cauchyUHP θ).map gE) P := fun k ↦
    ⟨hgE_cont.measurable.comp_aemeasurable (hlaw k).aemeasurable, by
      change P.map (gE ∘ X k) = _
      rw [← AEMeasurable.map_map_of_aemeasurable hgE_cont.measurable.aemeasurable
        (hlaw k).aemeasurable, (hlaw k).map_eq]⟩
  have hU_ident : ∀ k, IdentDistrib (Ustep k) (Ustep 0) P P := fun k ↦
    ⟨(hU_law k).aemeasurable, (hU_law 0).aemeasurable,
      (hU_law k).map_eq.trans (hU_law 0).map_eq.symm⟩
  have hU0_Lp : MemLp (Ustep 0) 2 P := by
    refine MemLp.of_bound (hU_law 0).aemeasurable.aestronglyMeasurable (2 * θ.im)
      (ae_of_all _ fun ω ↦ ?_)
    dsimp [Ustep, gE, g]
    rw [norm_complexEquivEuclidean, norm_mul, norm_mul, norm_mul, Complex.norm_ofNat,
      Complex.norm_real, Real.norm_of_nonneg θ.im_pos.le, Complex.norm_I, mul_one,
      norm_cayleyKernel_ofReal, mul_one]
  have hU0_mean : ∫ ω', Ustep 0 ω' ∂P = 0 := by
    have hmap := integral_map (φ := X 0) (f := gE) (hlaw 0).aemeasurable
      hgE_cont.aestronglyMeasurable
    rw [(hlaw 0).map_eq] at hmap
    rw [← hmap]
    have hg_int : Integrable g (cauchyUHP θ) :=
      Integrable.of_bound hg_cont.aestronglyMeasurable (2 * θ.im)
        (ae_of_all _ fun x ↦ by
          dsimp [g]
          rw [norm_mul, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real,
            Real.norm_of_nonneg θ.im_pos.le, Complex.norm_I, mul_one, norm_cayleyKernel_ofReal,
            mul_one])
    have hc := complexEquivEuclidean.toContinuousLinearMap.integral_comp_comm hg_int
    change (∫ x : ℝ, gE x ∂cauchyUHP θ) = complexEquivEuclidean (∫ x : ℝ, g x ∂cauchyUHP θ) at hc
    dsimp [g] at hc
    rw [hc, integral_const_mul, integral_cayleyKernel_cauchyUHP, cayleyKernel_self, mul_zero,
      map_zero]
  have hcov_eq : TauCeti.covMatrix (P.map (Ustep 0)) =
      (2 * θ.im ^ 2) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    rw [(hU_law 0).map_eq]; exact covMatrix_fisherStep θ
  have hclt :=
    ProbabilityTheory.tendstoInDistribution_inv_sqrt_smul_sum_sub_multivariateGaussian
      hU_indep hU_ident hU0_Lp (by rwa [hcov_eq])
  have hmeas_target : ∀ n : ℕ, AEMeasurable
      (fun ω ↦ complexEquivEuclidean
        (((n : ℝ).sqrt : ℂ) *
          ((2 * (θ.im : ℂ) * Complex.I / (n : ℂ)) *
            ∑ j : Fin n, cayleyKernel (X j ω : ℂ) θ))) P := fun n ↦ by
    have hcay_m : Measurable (fun x : ℝ ↦ cayleyKernel (x : ℂ) θ) := by
      have hc : Continuous (fun x : ℝ ↦
          ((x : ℂ) - (θ : ℂ)) / ((x : ℂ) - starRingEnd ℂ (θ : ℂ))) :=
        (Complex.continuous_ofReal.sub continuous_const).div
          (Complex.continuous_ofReal.sub continuous_const) fun x ↦ ofReal_sub_conj_ne_zero x θ
      exact (hc.congr fun x ↦ (cayleyKernel_apply (x : ℂ) θ).symm).measurable
    have hsum : AEMeasurable (fun ω ↦ ∑ j : Fin n, cayleyKernel (X j.1 ω : ℂ) θ) P :=
      Finset.aemeasurable_fun_sum Finset.univ fun j _ ↦
        hcay_m.comp_aemeasurable (hlaw j.1).aemeasurable
    exact complexEquivEuclidean.continuous.measurable.comp_aemeasurable
      ((hsum.const_mul _).const_mul _)
  refine MeasureTheory.tendstoInDistribution_of_tendsto_measure_dist_ge hclt hmeas_target
    fun ε hε ↦ tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hsqrt_pos : 0 < (n : ℝ).sqrt := Real.sqrt_pos.mpr hn_pos
  have hpt : ∀ ω : Ω,
      complexEquivEuclidean
        (((n : ℝ).sqrt : ℂ) *
          ((2 * (θ.im : ℂ) * Complex.I / (n : ℂ)) *
            ∑ j : Fin n, cayleyKernel (X j ω : ℂ) θ)) =
      ((n : ℝ).sqrt)⁻¹ • (∑ k ∈ Finset.range n, Ustep k ω - (n : ℝ) • ∫ ω', Ustep 0 ω' ∂P) := by
    intro ω
    rw [hU0_mean, smul_zero, sub_zero]
    dsimp [Ustep, gE, g]
    rw [← map_sum, ← Fin.sum_univ_eq_sum_range
      (fun k ↦ 2 * (θ.im : ℂ) * Complex.I * cayleyKernel (X k ω : ℂ) θ) n,
      ← Finset.mul_sum, ← map_smul, Complex.real_smul]
    congr 1
    have hsq : ((n : ℝ).sqrt : ℂ) ^ 2 = (n : ℂ) := by
      rw [sq, ← Complex.ofReal_mul, Real.mul_self_sqrt hn_pos.le, Complex.ofReal_natCast]
    have hsqrt_c : ((n : ℝ).sqrt : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hsqrt_pos.ne'
    have hn_c : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    rw [Complex.ofReal_inv, ← hsq]
    field_simp [hsqrt_c]
  rw [Set.eq_empty_of_forall_notMem (s := {ω | ε ≤ dist _ _}) fun ω hge ↦ by
    simp only [mem_ofPred_eq, hpt ω, dist_self] at hge
    linarith, measureReal_empty]

/-- **Asymptotic normality of `oneStepEstimator` (`TendstoInDistribution` form, Eq. (4.3)
`\label{Z-Fisher}`, line 354)**: for **every** quasi-arithmetic generator `f` with
`Integrable (fun x : ℝ ↦ ‖f (x : ℂ)‖ ^ 2) (cauchyUHP θ)`, `√n • (Z_n - θ)` converges in
distribution on `EuclideanSpace ℝ (Fin 2)` to the inverse-Fisher bivariate Gaussian law
`multivariateGaussian 0 ((2 * θ.im ^ 2) • 1)`. -/
theorem tendstoInDistribution_oneStepEstimator {Ω Ω' : Type*} [MeasurableSpace Ω]
    [MeasurableSpace Ω'] {P : Measure Ω} [IsProbabilityMeasure P]
    {P' : Measure Ω'} [IsProbabilityMeasure P']
    {α : ℂ} {U : Set ℂ} {f : ℂ → ℂ} (hf : IsQuasiArithmeticGenerator α U f)
    (θ : ℍ) (hint2 : Integrable (fun x : ℝ ↦ ‖f (x : ℂ)‖ ^ 2) (cauchyUHP θ))
    {X : ℕ → Ω → ℝ} (hind : iIndepFun X P) (hlaw : ∀ j, HasLaw (X j) (cauchyUHP θ) P)
    {Z : Ω' → EuclideanSpace ℝ (Fin 2)}
    (hZ : HasLaw Z
      (ProbabilityTheory.multivariateGaussian 0 ((2 * θ.im ^ 2) • (1 : Matrix (Fin 2) (Fin 2) ℝ)))
      P') :
    TendstoInDistribution
      (fun (n : ℕ) ω ↦ complexEquivEuclidean
        (((n : ℝ).sqrt : ℂ) * (oneStepEstimator U f X n ω - (θ : ℂ))))
      atTop Z (fun _ ↦ P) P' := by
  have him : 0 < θ.im := θ.im_pos
  have hlin := tendstoInDistribution_fisherStepSum θ hind hlaw hZ
  have hZ_meas : ∀ n : ℕ, AEMeasurable
      (fun ω ↦ complexEquivEuclidean
        (((n : ℝ).sqrt : ℂ) * (oneStepEstimator U f X n ω - (θ : ℂ)))) P := fun n ↦
    complexEquivEuclidean.continuous.measurable.comp_aemeasurable
      (((aemeasurable_oneStepEstimator hf
        (fun j ↦ (hlaw j).aemeasurable) n).sub_const _).const_mul _)
  refine MeasureTheory.tendstoInDistribution_of_tendsto_measure_dist_ge hlin hZ_meas fun ε hε ↦ ?_
  rw [Metric.tendsto_nhds]
  intro δ hδ
  obtain ⟨R, hR1, htight⟩ := exists_eventually_measureReal_sqrt_mul_norm_quasiArithEstimator_ge_lt
    hf θ hint2 hind hlaw (half_pos hδ)
  have hR_pos : 0 < R := zero_lt_one.trans_le hR1
  let η : ℝ := ε / (20 * R)
  have hη_pos : 0 < η := by positivity
  have hexp_zero : Tendsto (fun n : ℕ ↦ 4 * Real.exp (-(n : ℝ) * η ^ 2 / 8)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun n : ℕ ↦ (n : ℝ) * (η ^ 2 / 8)) atTop atTop :=
      tendsto_natCast_atTop_atTop.atTop_mul_const (by positivity)
    have h2 : Tendsto (fun n : ℕ ↦ Real.exp (-(n : ℝ) * η ^ 2 / 8)) atTop (𝓝 0) := by
      refine (Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp h1)).congr fun n ↦ ?_
      dsimp; ring_nf
    simpa using h2.const_mul 4
  have hsqrt_top : Tendsto (fun n : ℕ ↦ (n : ℝ).sqrt) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_ge_atTop 1, htight,
    hsqrt_top.eventually (eventually_gt_atTop (max (2 * R / θ.im) (30 * R ^ 2 / (θ.im * ε)))),
    hexp_zero.eventually (gt_mem_nhds (by positivity : 0 < δ / 8))] with
    n hn htight_n hsqrt_n hexp_n
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hsqrt_pos : 0 < (n : ℝ).sqrt := Real.sqrt_pos.mpr hn_pos
  have hsqrt_gt1 : 2 * R / θ.im < (n : ℝ).sqrt := (le_max_left _ _).trans_lt hsqrt_n
  have hsqrt_gt2 : 30 * R ^ 2 / (θ.im * ε) < (n : ℝ).sqrt := (le_max_right _ _).trans_lt hsqrt_n
  let Bad1 : Set Ω := {ω | R ≤ (n : ℝ).sqrt * ‖quasiArithEstimator U f X n ω - (θ : ℂ)‖}
  let Bad2 : Set Ω := {ω | η < ‖(n : ℂ)⁻¹ * ∑ j : Fin n, cayleyKernel (X j ω : ℂ) θ‖}
  let Bad3 : Set Ω := {ω | η < ‖(n : ℂ)⁻¹ * ∑ j : Fin n, cayleyKernel (X j ω : ℂ) θ ^ 2‖}
  have hsub :
      {ω | ε ≤ dist
        (complexEquivEuclidean (((n : ℝ).sqrt : ℂ) * (oneStepEstimator U f X n ω - (θ : ℂ))))
        (complexEquivEuclidean (((n : ℝ).sqrt : ℂ) *
          ((2 * (θ.im : ℂ) * Complex.I / (n : ℂ)) *
            ∑ j : Fin n, cayleyKernel (X j ω : ℂ) θ)))} ⊆
      Bad1 ∪ (Bad2 ∪ Bad3) := by
    intro ω hω
    by_contra hnot
    simp only [mem_union, not_or, Bad1, Bad2, Bad3, mem_ofPred_eq, not_le, not_lt] at hnot
    rcases hnot with ⟨hY_lt, hU_le, hU2_le⟩
    let d : ℂ := quasiArithEstimator U f X n ω - (θ : ℂ)
    have hd_lt : ‖d‖ ≤ R / (n : ℝ).sqrt := (le_div_iff₀' hsqrt_pos).mpr hY_lt.le
    have hd_half : ‖d‖ ≤ θ.im / 2 := by
      have h1 : R / (n : ℝ).sqrt < θ.im / 2 := by
        rw [div_lt_div_iff₀ hsqrt_pos two_pos]
        have := (div_lt_iff₀ him).mp hsqrt_gt1
        linarith
      exact hd_lt.trans h1.le
    have hdist_eq : dist
        (complexEquivEuclidean (((n : ℝ).sqrt : ℂ) * (oneStepEstimator U f X n ω - (θ : ℂ))))
        (complexEquivEuclidean (((n : ℝ).sqrt : ℂ) *
          ((2 * (θ.im : ℂ) * Complex.I / (n : ℂ)) *
            ∑ j : Fin n, cayleyKernel (X j ω : ℂ) θ))) =
        (n : ℝ).sqrt * ‖oneStepFrom (fun j : Fin n ↦ X j ω) (quasiArithEstimator U f X n ω) -
          (θ : ℂ) -
          (2 * (θ.im : ℂ) * Complex.I / (n : ℂ)) *
            ∑ j : Fin n, cayleyKernel (X j ω : ℂ) θ‖ := by
      rw [dist_eq_norm, ← map_sub, norm_complexEquivEuclidean, ← mul_sub, norm_mul,
        Complex.norm_real, Real.norm_of_nonneg hsqrt_pos.le, oneStepEstimator_apply]
    have hstep := norm_oneStepFrom_sub_linear_le θ hn (fun j : Fin n ↦ X j ω) hd_half
    have h1 : (n : ℝ).sqrt * (15 * ‖d‖ ^ 2 / θ.im) < ε / 2 := by
      have hsq : (n : ℝ).sqrt * (15 * ‖d‖ ^ 2 / θ.im) ≤ 15 * R ^ 2 / (θ.im * (n : ℝ).sqrt) := by
        have hmul : (n : ℝ).sqrt * ‖d‖ ≤ R := hY_lt.le
        have h0 : (n : ℝ).sqrt ^ 2 * ‖d‖ ^ 2 ≤ R ^ 2 := by
          calc (n : ℝ).sqrt ^ 2 * ‖d‖ ^ 2 = ((n : ℝ).sqrt * ‖d‖) ^ 2 := by ring
            _ ≤ R ^ 2 := sq_le_sq' (by linarith [mul_nonneg hsqrt_pos.le (norm_nonneg d)]) hmul
        rw [le_div_iff₀ (mul_pos him hsqrt_pos)]
        calc (n : ℝ).sqrt * (15 * ‖d‖ ^ 2 / θ.im) * (θ.im * (n : ℝ).sqrt)
          _ = 15 * ((n : ℝ).sqrt ^ 2 * ‖d‖ ^ 2) := by field_simp [him.ne']
          _ ≤ 15 * R ^ 2 := by linarith
      refine hsq.trans_lt ?_
      rw [div_lt_div_iff₀ (mul_pos him hsqrt_pos) two_pos]
      have := (div_lt_iff₀ (mul_pos him hε)).mp hsqrt_gt2
      nlinarith
    have h2 : (n : ℝ).sqrt * (5 * ‖d‖ *
        (‖(n : ℂ)⁻¹ * ∑ j : Fin n, cayleyKernel (X j ω : ℂ) θ‖ +
          ‖(n : ℂ)⁻¹ * ∑ j : Fin n, cayleyKernel (X j ω : ℂ) θ ^ 2‖)) ≤ ε / 2 := by
      calc (n : ℝ).sqrt * (5 * ‖d‖ *
          (‖(n : ℂ)⁻¹ * ∑ j : Fin n, cayleyKernel (X j ω : ℂ) θ‖ +
            ‖(n : ℂ)⁻¹ * ∑ j : Fin n, cayleyKernel (X j ω : ℂ) θ ^ 2‖))
        _ = 5 * ((n : ℝ).sqrt * ‖d‖) *
            (‖(n : ℂ)⁻¹ * ∑ j : Fin n, cayleyKernel (X j ω : ℂ) θ‖ +
              ‖(n : ℂ)⁻¹ * ∑ j : Fin n, cayleyKernel (X j ω : ℂ) θ ^ 2‖) := by ring
        _ ≤ 5 * R * (η + η) := by
          refine mul_le_mul (by linarith [hY_lt.le]) (add_le_add hU_le hU2_le)
            (by positivity) (by positivity)
        _ = ε / 2 := by dsimp [η]; field_simp [hR_pos.ne']; ring
    have hlt_eps : dist
        (complexEquivEuclidean (((n : ℝ).sqrt : ℂ) * (oneStepEstimator U f X n ω - (θ : ℂ))))
        (complexEquivEuclidean (((n : ℝ).sqrt : ℂ) *
          ((2 * (θ.im : ℂ) * Complex.I / (n : ℂ)) *
            ∑ j : Fin n, cayleyKernel (X j ω : ℂ) θ))) < ε := by
      rw [hdist_eq]
      have hle := mul_le_mul_of_nonneg_left hstep hsqrt_pos.le
      linarith
    exact not_lt_of_ge hω hlt_eps
  have hreal_union : ∀ A B : Set Ω, P.real (A ∪ B) ≤ P.real A + P.real B := fun A B ↦ by
    simp only [Measure.real]
    exact (ENNReal.toReal_mono
      (ENNReal.add_ne_top.mpr ⟨measure_ne_top P A, measure_ne_top P B⟩)
      (measure_union_le A B)).trans_eq
      (ENNReal.toReal_add (measure_ne_top P A) (measure_ne_top P B))
  have hb2 := (measureReal_norm_sum_cayleyKernel_gt_le θ hn hind hlaw hη_pos).trans_lt
    (by simpa [Real.dist_eq, abs_of_pos (mul_pos four_pos (Real.exp_pos _))] using hexp_n)
  have hb3 := (measureReal_norm_sum_cayleyKernel_sq_gt_le θ hn hind hlaw hη_pos).trans_lt
    (by simpa [Real.dist_eq, abs_of_pos (mul_pos four_pos (Real.exp_pos _))] using hexp_n)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg]
  calc P.real _ ≤ P.real (Bad1 ∪ (Bad2 ∪ Bad3)) := measureReal_mono hsub
    _ ≤ P.real Bad1 + P.real (Bad2 ∪ Bad3) := hreal_union _ _
    _ ≤ P.real Bad1 + (P.real Bad2 + P.real Bad3) := add_le_add_right (hreal_union _ _) _
    _ < δ / 2 + (δ / 8 + δ / 8) := add_lt_add htight_n (add_lt_add hb2 hb3)
    _ < δ := by linarith

/-- **Weak-convergence (`ProbabilityMeasure`) form of Eq. (4.3) (`\label{Z-Fisher}`, line 354)**:
`√n • (oneStepEstimator U f X n - θ)` converges in distribution on `EuclideanSpace ℝ (Fin 2)` to
`multivariateGaussian 0 ((2 * θ.im ^ 2) • 1)`. -/
theorem tendsto_oneStepEstimator_multivariateGaussian {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {α : ℂ} {U : Set ℂ} {f : ℂ → ℂ}
    (hf : IsQuasiArithmeticGenerator α U f) (θ : ℍ)
    (hint2 : Integrable (fun x : ℝ ↦ ‖f (x : ℂ)‖ ^ 2) (cauchyUHP θ))
    {X : ℕ → Ω → ℝ} (hind : iIndepFun X P) (hlaw : ∀ j, HasLaw (X j) (cauchyUHP θ) P) :
    Tendsto
      (fun n : ℕ ↦
        @Measure.toProbabilityMeasure _ _
          (P.map (fun ω ↦ complexEquivEuclidean
            (((n : ℝ).sqrt : ℂ) * (oneStepEstimator U f X n ω - (θ : ℂ)))))
          ((Measure.isProbabilityMeasure_map_iff
            (complexEquivEuclidean.continuous.measurable.comp_aemeasurable
              (((aemeasurable_oneStepEstimator hf
                (fun j ↦ (hlaw j).aemeasurable) n).sub_const _).const_mul _))).mpr
            inferInstance))
      atTop
      (𝓝 ⟨ProbabilityTheory.multivariateGaussian 0
        ((2 * θ.im ^ 2) • (1 : Matrix (Fin 2) (Fin 2) ℝ)), inferInstance⟩) := by
  let μZ := ProbabilityTheory.multivariateGaussian 0
    ((2 * θ.im ^ 2) • (1 : Matrix (Fin 2) (Fin 2) ℝ))
  have htd := tendstoInDistribution_oneStepEstimator (P' := μZ) (Z := id) hf θ hint2 hind hlaw
    ⟨aemeasurable_id, Measure.map_id⟩
  have ht := htd.tendsto
  have hlim : (⟨μZ.map id, inferInstance⟩ : ProbabilityMeasure (EuclideanSpace ℝ (Fin 2))) =
      ⟨μZ, inferInstance⟩ := Subtype.ext Measure.map_id
  rw [hlim] at ht
  exact ht.congr fun _ ↦ ProbabilityMeasure.toMeasure_injective rfl

/-- Consistency in probability of `oneStepEstimator U f X n` under square-integrability of `f`
(needed directly by `CircularCauchy.lean` for Theorem 5.2). -/
theorem tendsto_measureReal_oneStepEstimator_sub_gt {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {α : ℂ} {U : Set ℂ} {f : ℂ → ℂ}
    (hf : IsQuasiArithmeticGenerator α U f) (θ : ℍ)
    (hint2 : Integrable (fun x : ℝ ↦ ‖f (x : ℂ)‖ ^ 2) (cauchyUHP θ))
    {X : ℕ → Ω → ℝ} (hind : iIndepFun X P) (hlaw : ∀ j, HasLaw (X j) (cauchyUHP θ) P)
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n : ℕ ↦ P.real {ω | ε < ‖oneStepEstimator U f X n ω - (θ : ℂ)‖})
      atTop (𝓝 0) := by
  let μZ := ProbabilityTheory.multivariateGaussian 0
    ((2 * θ.im ^ 2) • (1 : Matrix (Fin 2) (Fin 2) ℝ))
  have htd := tendstoInDistribution_oneStepEstimator (P' := μZ) (Z := id) hf θ hint2 hind hlaw
    ⟨aemeasurable_id, Measure.map_id⟩
  have htd' : TendstoInDistribution
      (fun (n : ℕ) ω ↦ (n : ℝ).sqrt •
        (complexEquivEuclidean (oneStepEstimator U f X n ω) - complexEquivEuclidean (θ : ℂ)))
      atTop id (fun _ ↦ P) μZ := by
    refine htd.congr (fun n ↦ ae_of_all _ fun ω ↦ ?_) Filter.EventuallyEq.rfl
    change complexEquivEuclidean
        (((n : ℝ).sqrt : ℂ) * (oneStepEstimator U f X n ω - (θ : ℂ))) =
      (n : ℝ).sqrt •
        (complexEquivEuclidean (oneStepEstimator U f X n ω) - complexEquivEuclidean (θ : ℂ))
    rw [← map_sub, ← map_smul, Complex.real_smul]
  have hc := MeasureTheory.tendsto_measureReal_norm_sub_ge_of_tendstoInDistribution_smul
    (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop) htd' hε
  refine squeeze_zero (fun _ ↦ measureReal_nonneg) (fun n ↦ ?_) hc
  refine measureReal_mono fun ω hω ↦ ?_
  simp only [mem_ofPred_eq, ← map_sub, norm_complexEquivEuclidean] at hω ⊢
  exact hω.le

/-- **Erratum 2b disproof**: at `θ = UpperHalfPlane.I`, the true inverse-Fisher Gaussian limit
`N(0, 2 Im(I)² I₂)` differs from the un-inverted matrix `N(0, (1 / (2 Im(I)²)) I₂)` printed in
Eq. (4.3) (`\label{Z-Fisher}`, line 354). -/
theorem multivariateGaussian_invFisher_ne_printedFisher :
    ProbabilityTheory.multivariateGaussian 0
        ((2 * UpperHalfPlane.I.im ^ 2) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) ≠
      ProbabilityTheory.multivariateGaussian 0
        ((1 / (2 * UpperHalfPlane.I.im ^ 2)) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) := by
  intro hEq
  have hS1 : ((2 * UpperHalfPlane.I.im ^ 2) • (1 : Matrix (Fin 2) (Fin 2) ℝ)).PosSemidef :=
    Matrix.PosSemidef.one.smul (by positivity)
  have hS2 : ((1 / (2 * UpperHalfPlane.I.im ^ 2)) • (1 : Matrix (Fin 2) (Fin 2) ℝ)).PosSemidef :=
    Matrix.PosSemidef.one.smul (by positivity)
  have hv := congrArg
    (fun μ ↦ ProbabilityTheory.variance (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0) μ) hEq
  dsimp only at hv
  rw [ProbabilityTheory.variance_eval_multivariateGaussian hS1 0,
    ProbabilityTheory.variance_eval_multivariateGaussian hS2 0] at hv
  simp only [UpperHalfPlane.I_im, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul] at hv
  norm_num at hv

end Papers.arxiv_2104_06112

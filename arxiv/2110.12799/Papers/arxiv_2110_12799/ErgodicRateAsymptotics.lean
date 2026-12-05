module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jiancheng An, Qingqing Wu, Chau Yuen,
   "Scalable Channel Estimation and Reflection Optimization for Reconfigurable Intelligent
   Surface-Enhanced OFDM Systems", arXiv:2110.12799 (v1), https://arxiv.org/abs/2110.12799.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.CentralLimitTheorem.MultivariateDelta
public import PaperLib.Probability.ExtremeValue.ExponentialMaxima
public import Papers.arxiv_2110_12799.ErgodicRateBounds
public import TauCeti.Probability.Distributions.Exponential.Basic
public import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Basic

import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Independence
import Mathlib.Probability.Independence.Integration
import TauCeti.Analysis.Complex.Euclidean.Matrix
import TauCeti.MeasureTheory.Function.TendstoInDistribution
import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Affine
import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Modulus
import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Moments
import TauCeti.Probability.Moments.Covariance

/-!
# Central Limit Scaling, Multi-Path Rician Model, and Repaired Proposition 1

This module formalizes the multivariate Lindeberg–Lévy central limit theorem (CLT) for proper
complex RIS-reflected vectors, the multi-path Rician covariance model, the Rényi order-statistics
representation for tap-0 power, non-asymptotic energy sandwich bounds, the repaired joint
$(M, Q) \to (\infty, \infty)$ Proposition 1 asymptotic limit, and the Fig. 3(a) ergodic rate upper
bounds of Section IV-B (``, Eqs. (10)–(15), Proposition 1) and Section V
(``, Fig. 3(a) ``) of `arXiv:2110.12799v1`.

## Main declarations

* **Multivariate CLT and reflected-vector moments**:
  `tendstoInDistribution_risReflectedSum_properComplexGaussian`,
  `tendstoInDistribution_risReflectedSum_complex`, `risReflectedVector_moments`.
* **Rician fading tap model and Rényi order statistics**:
  `losTapVariance`, `nlosTapVariance`, `ricianCovMatrix`, `posSemidef_ricianCovMatrix`,
  `hasLaw_finFamilyMax_tapZero_eq_renyiExpSumRev`, `integral_finFamilyMax_tapZero_eq`,
  `integral_tapDecomposedMaxEnergy_eq`, `integral_finFamilyMax_norm_sq_sandwich`,
  `integral_finFamilyMax_norm_sq_pureLos`.
* **Repaired Proposition 1 asymptotics and Fig. 3(a) rate bounds**:
  `propOneHarmonicFormula`, `propOneLogFormula`, `propOneLogFormula_lt_propOneHarmonicFormula`,
  `tendsto_propOneHarmonicFormula_sub_log_atTop`, `tendsto_propOneHarmonicFormula_div_log_atTop`,
  `tendsto_propOne_harmonicDiv_atTop`, `tendsto_propOne_jointDiv_of_tendsto_atTop`,
  `tendsto_propOne_jointDiv_atTop`, `asympRateUpperBound`, `asympRateUpperBound_nonneg`,
  `asympRateUpperBound_mono_M`, `asympRateUpperBound_mono_Q`, `harmonicRateUpperBound`,
  `asympRateUpperBound_lt_harmonicRateUpperBound`,
  `tendsto_harmonicRateUpperBound_sub_asympRateUpperBound`,
  `ergodicAchievableRate_le_harmonicRateUpperBound_of_pureLos`, `section4_ergodicRate_witness`.

## Source correspondence & formalization notes

* `bare_jrnl_comsoc.tex` (`arXiv:2110.12799v1`, Section IV-B
  `` and Section V `` Fig. 3(a) ``).
* **Proposition 1 (compiled Eqs. (10)–(15))**:
  1. *Fixed-$Q$ vs. joint $(M, Q)$ asymptotics (compiled Eq. (10))*: Proposition 1 writes
     $\mathbb{E}[\max_q \|\mathbf{h}_q\|^2] \to (\kappa_d \rho_d^2 + M \kappa_r \rho_r^2)
     (\log Q + C) + (1 - \kappa_d)\rho_d^2 + M(1 - \kappa_r)\rho_r^2$ as $M \to \infty$,
     $\kappa_r \to 1$. Because the right-hand side grows linearly in $M$ (for $\rho_r^2 > 0$) and
     replaces $H_Q = \sum_{j=1}^Q j^{-1}$ with $\log Q + C < H_Q$, neither the difference nor the
     ratio converges for fixed $Q$ (disproved in `WitnessesAndErrata.lean`). For any fixed
     $Q \ge 1$, the ratio to `propOneHarmonicFormula` (retaining $H_Q$) converges to $1$ as
     $M \to \infty$ and $\kappa_r(M) \to 1$ (`tendsto_propOne_harmonicDiv_atTop`), while relative
     convergence to `propOneLogFormula` holds in the joint limit $(M, Q) \to (\infty, \infty)$ with
     $\kappa_r \to 1$ (`tendsto_propOne_jointDiv_atTop`,
     `tendsto_propOne_jointDiv_of_tendsto_atTop`), alongside the exact finite-$Q$ sandwich bounds
     (`integral_finFamilyMax_norm_sq_sandwich`).
  2. *Squared vs. linear LoS proportions in compiled Eqs. (14)–(15) (``)*:
     compiled Eqs. (14)–(15) display $\kappa_d^2 \rho_d^2 + M \kappa_r^2 \rho_r^2$ in place of the
     linear tap-0 variance $\kappa_d \rho_d^2 + M \kappa_r \rho_r^2$ from compiled Eq. (12)
     (repaired in `hasLaw_finFamilyMax_tapZero_eq_renyiExpSumRev` and
     `integral_finFamilyMax_tapZero_eq`; disproved in `WitnessesAndErrata.lean`).
  3. *Harmonic sum vs. $\log Q + C$ and tap decomposition (compiled Eq. (11) ``)*:
     replacing $H_Q$ by $\log Q + C$ holds asymptotically as $Q \to \infty$
     (`tendsto_propOneHarmonicFormula_sub_log_atTop`,
     `tendsto_propOneHarmonicFormula_div_log_atTop`) with strict finite-$Q$ deficit
     $\log Q + C < H_Q$ (`propOneLogFormula_lt_propOneHarmonicFormula`), and compiled Eq. (11)'s
     tap decomposition is a lower bound (`integral_finFamilyMax_norm_sq_sandwich`) exact at
     $\kappa_d = \kappa_r = 1$ (`integral_finFamilyMax_norm_sq_pureLos`).
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Real Set Topology
open scoped BigOperators ComplexOrder ENNReal Matrix NNReal RealInnerProductSpace

namespace Papers.arxiv_2110_12799

/-! ### 1. Multivariate Lindeberg–Lévy CLT and Multi-Path Rician Tap Model -/

section MultivariateCLTAndRicianModel

/-- **Multivariate i.i.d. Lindeberg–Lévy CLT for zero-mean proper complex reflected vectors**:
`(√M)⁻¹ • ∑ m < M, complexToRealEuclidean L_r (Y m)` converges in distribution as `M → ∞` to
`multivariateGaussian 0 (complexGaussianRealCovariance C)`. -/
theorem tendstoInDistribution_risReflectedSum_properComplexGaussian
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] (L_r : ℕ)
    {Y : ℕ → Ω → Fin L_r → ℂ} {C : Matrix (Fin L_r) (Fin L_r) ℂ}
    (hindep : iIndepFun Y P) (hident : ∀ m, IdentDistrib (Y m) (Y 0) P P)
    (hLp : MemLp (Y 0) 2 P) (hmean : ∫ ω, Y 0 ω ∂P = 0)
    (hcov : ∀ a b : Fin L_r, ∫ ω, Y 0 ω a * star (Y 0 ω b) ∂P = C a b)
    (hpcov : ∀ a b : Fin L_r, ∫ ω, Y 0 ω a * Y 0 ω b ∂P = 0) :
    TendstoInDistribution
      (fun (M : ℕ) ω ↦ (√(M : ℝ))⁻¹ •
        ∑ m ∈ Finset.range M, TauCeti.complexToRealEuclidean (Fin L_r) (Y m ω)) atTop
      (id : EuclideanSpace ℝ (Fin L_r ⊕ Fin L_r) → EuclideanSpace ℝ (Fin L_r ⊕ Fin L_r))
      (fun _ ↦ P)
      (multivariateGaussian 0 (TauCeti.Probability.complexGaussianRealCovariance C)) := by
  let e := TauCeti.complexToRealEuclidean (Fin L_r)
  let X : ℕ → Ω → EuclideanSpace ℝ (Fin L_r ⊕ Fin L_r) := fun m ω ↦ e (Y m ω)
  have hindepX : iIndepFun X P := hindep.comp (fun _ ↦ e) (fun _ ↦ e.continuous.measurable)
  have hidentX : ∀ m, IdentDistrib (X m) (X 0) P P :=
    fun m ↦ (hident m).comp e.continuous.measurable
  have hLpX : MemLp (X 0) 2 P := e.toContinuousLinearMap.comp_memLp' hLp
  have hmeanX : ∫ ω, X 0 ω ∂P = 0 := by
    change ∫ ω, e.toContinuousLinearMap (Y 0 ω) ∂P = 0
    rw [e.toContinuousLinearMap.integral_comp_comm (hLp.integrable one_le_two), hmean, map_zero]
  have hcoordX_Lp : ∀ i : Fin L_r ⊕ Fin L_r, MemLp (fun ω ↦ X 0 ω i) 2 P := fun i ↦
    (EuclideanSpace.proj (𝕜 := ℝ) i).comp_memLp' hLpX
  have hcoordX_mean : ∀ i : Fin L_r ⊕ Fin L_r, ∫ ω, X 0 ω i ∂P = 0 := fun i ↦ by
    have h := (EuclideanSpace.proj (𝕜 := ℝ) i).integral_comp_comm (hLpX.integrable one_le_two)
    simpa [hmeanX] using h
  have hcovX :
      TauCeti.covMatrix (P.map (X 0)) = TauCeti.Probability.complexGaussianRealCovariance C := by
    have hcov_mul : ∀ i j : Fin L_r ⊕ Fin L_r,
        TauCeti.covMatrix (P.map (X 0)) i j = ∫ ω, X 0 ω i * X 0 ω j ∂P := fun i j ↦ by
      rw [covMatrix_map_apply hLpX i j, covariance_eq_sub (hcoordX_Lp i) (hcoordX_Lp j),
        hcoordX_mean i, hcoordX_mean j]; simp
    have hblock : ∀ a b : Fin L_r,
        (∫ ω, (Y 0 ω a).re * (Y 0 ω b).re ∂P = (C a b).re / 2) ∧
        (∫ ω, (Y 0 ω a).im * (Y 0 ω b).im ∂P = (C a b).re / 2) ∧
        (∫ ω, (Y 0 ω a).re * (Y 0 ω b).im ∂P = -(C a b).im / 2) ∧
        (∫ ω, (Y 0 ω a).im * (Y 0 ω b).re ∂P = (C a b).im / 2) := by
      intro a b
      have hYa : MemLp (fun ω ↦ Y 0 ω a) 2 P :=
        (ContinuousLinearMap.proj a : (Fin L_r → ℂ) →L[ℝ] ℂ).comp_memLp' hLp
      have hYb : MemLp (fun ω ↦ Y 0 ω b) 2 P :=
        (ContinuousLinearMap.proj b : (Fin L_r → ℂ) →L[ℝ] ℂ).comp_memLp' hLp
      have hint_cs : Integrable (fun ω ↦ Y 0 ω a * star (Y 0 ω b)) P :=
        hYa.integrable_mul (Complex.conjCLE.toContinuousLinearMap.comp_memLp' hYb)
      have hint_cc : Integrable (fun ω ↦ Y 0 ω a * Y 0 ω b) P := hYa.integrable_mul hYb
      have hYa_re : MemLp (fun ω ↦ (Y 0 ω a).re) 2 P := Complex.reCLM.comp_memLp' hYa
      have hYb_re : MemLp (fun ω ↦ (Y 0 ω b).re) 2 P := Complex.reCLM.comp_memLp' hYb
      have hYa_im : MemLp (fun ω ↦ (Y 0 ω a).im) 2 P := Complex.imCLM.comp_memLp' hYa
      have hYb_im : MemLp (fun ω ↦ (Y 0 ω b).im) 2 P := Complex.imCLM.comp_memLp' hYb
      have hur : Integrable (fun ω ↦ (Y 0 ω a).re * (Y 0 ω b).re) P := hYa_re.integrable_mul hYb_re
      have hui : Integrable (fun ω ↦ (Y 0 ω a).im * (Y 0 ω b).im) P := hYa_im.integrable_mul hYb_im
      have huri : Integrable (fun ω ↦ (Y 0 ω a).re * (Y 0 ω b).im) P := hYa_re.integrable_mul hYb_im
      have huir : Integrable (fun ω ↦ (Y 0 ω a).im * (Y 0 ω b).re) P := hYa_im.integrable_mul hYb_re
      have hre1 : (∫ ω, (Y 0 ω a).re * (Y 0 ω b).re ∂P) +
          (∫ ω, (Y 0 ω a).im * (Y 0 ω b).im ∂P) = (C a b).re := by
        have h := congrArg Complex.re (hcov a b)
        rw [← RCLike.re_eq_complex_re, ← integral_re hint_cs, RCLike.re_eq_complex_re] at h
        simp only [Complex.mul_re, Complex.star_def, Complex.conj_re, Complex.conj_im,
          mul_neg, sub_neg_eq_add] at h
        rwa [integral_add hur hui] at h
      have hre2 : (∫ ω, (Y 0 ω a).re * (Y 0 ω b).re ∂P) -
          (∫ ω, (Y 0 ω a).im * (Y 0 ω b).im ∂P) = 0 := by
        have h := congrArg Complex.re (hpcov a b)
        rw [← RCLike.re_eq_complex_re, ← integral_re hint_cc, RCLike.re_eq_complex_re] at h
        simp only [Complex.mul_re, Complex.zero_re] at h; rwa [integral_sub hur hui] at h
      have him1 : (∫ ω, (Y 0 ω a).im * (Y 0 ω b).re ∂P) -
          (∫ ω, (Y 0 ω a).re * (Y 0 ω b).im ∂P) = (C a b).im := by
        have h := congrArg Complex.im (hcov a b)
        rw [← RCLike.im_eq_complex_im, ← integral_im hint_cs, RCLike.im_eq_complex_im] at h
        simp only [Complex.mul_im, Complex.star_def, Complex.conj_re, Complex.conj_im, mul_neg] at h
        have hsub : (fun ω ↦ -((Y 0 ω a).re * (Y 0 ω b).im) + (Y 0 ω a).im * (Y 0 ω b).re) =
            fun ω ↦ (Y 0 ω a).im * (Y 0 ω b).re - (Y 0 ω a).re * (Y 0 ω b).im := by ext ω; ring
        rwa [hsub, integral_sub huir huri] at h
      have him2 : (∫ ω, (Y 0 ω a).im * (Y 0 ω b).re ∂P) +
          (∫ ω, (Y 0 ω a).re * (Y 0 ω b).im ∂P) = 0 := by
        have h := congrArg Complex.im (hpcov a b)
        rw [← RCLike.im_eq_complex_im, ← integral_im hint_cc, RCLike.im_eq_complex_im] at h
        simp only [Complex.mul_im, Complex.zero_im] at h
        have hadd : (fun ω ↦ (Y 0 ω a).re * (Y 0 ω b).im + (Y 0 ω a).im * (Y 0 ω b).re) =
            fun ω ↦ (Y 0 ω a).im * (Y 0 ω b).re + (Y 0 ω a).re * (Y 0 ω b).im := by ext ω; ring
        rwa [hadd, integral_add huir huri] at h
      refine ⟨by linarith, by linarith, by linarith, by linarith⟩
    ext i j; rcases i with a | a <;> rcases j with b | b
    · rw [hcov_mul, TauCeti.Probability.complexGaussianRealCovariance_inl_inl]
      simpa [X, e] using (hblock a b).1
    · rw [hcov_mul, TauCeti.Probability.complexGaussianRealCovariance_inl_inr]
      simpa [X, e] using (hblock a b).2.2.1
    · rw [hcov_mul, TauCeti.Probability.complexGaussianRealCovariance_inr_inl]
      simpa [X, e] using (hblock a b).2.2.2
    · rw [hcov_mul, TauCeti.Probability.complexGaussianRealCovariance_inr_inr]
      simpa [X, e] using (hblock a b).2.1
  have hlaw_id : HasLaw (id : EuclideanSpace ℝ (Fin L_r ⊕ Fin L_r) → _)
      (multivariateGaussian 0 (TauCeti.covMatrix (P.map (X 0))))
      (multivariateGaussian 0 (TauCeti.Probability.complexGaussianRealCovariance C)) :=
    hcovX ▸ HasLaw.id
  refine (tendstoInDistribution_inv_sqrt_smul_sum_sub_multivariateGaussian
    hindepX hidentX hLpX hlaw_id).congr' (fun M ↦ ?_)
    (.of_forall fun M ↦ .of_forall fun ω ↦ ?_) (.of_forall fun _ ↦ rfl)
  · exact (measurable_const_smul (√(M : ℝ))⁻¹).comp_aemeasurable
      (Finset.aemeasurable_fun_sum _ fun m _ ↦ (hidentX m).aemeasurable_fst)
  · simp only [X, hmeanX, smul_zero, sub_zero]; rfl

/-- Complex-vector form of `tendstoInDistribution_risReflectedSum_properComplexGaussian`:
`(√M)⁻¹ • ∑ m < M, Y m` converges in distribution to `properComplexGaussianMeasure 0 C`. -/
theorem tendstoInDistribution_risReflectedSum_complex
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] (L_r : ℕ)
    {Y : ℕ → Ω → Fin L_r → ℂ} {C : Matrix (Fin L_r) (Fin L_r) ℂ}
    (hindep : iIndepFun Y P) (hident : ∀ m, IdentDistrib (Y m) (Y 0) P P)
    (hLp : MemLp (Y 0) 2 P) (hmean : ∫ ω, Y 0 ω ∂P = 0)
    (hcov : ∀ a b : Fin L_r, ∫ ω, Y 0 ω a * star (Y 0 ω b) ∂P = C a b)
    (hpcov : ∀ a b : Fin L_r, ∫ ω, Y 0 ω a * Y 0 ω b ∂P = 0) :
    TendstoInDistribution (fun (M : ℕ) ω ↦ (√(M : ℝ))⁻¹ • ∑ m ∈ Finset.range M, Y m ω)
      atTop (id : (Fin L_r → ℂ) → Fin L_r → ℂ) (fun _ ↦ P)
      (TauCeti.Probability.properComplexGaussianMeasure 0 C) := by
  let e := TauCeti.complexToRealEuclidean (Fin L_r)
  have hclt := (tendstoInDistribution_risReflectedSum_properComplexGaussian
    L_r hindep hident hLp hmean hcov hpcov).continuous_comp e.symm.continuous
  have heq : ∀ M : ℕ,
      (⇑e.symm ∘ fun ω ↦ (√(M : ℝ))⁻¹ • ∑ m ∈ Finset.range M, e (Y m ω)) =
        fun ω ↦ (√(M : ℝ))⁻¹ • ∑ m ∈ Finset.range M, Y m ω := fun M ↦ by
    ext ω n; dsimp only [Function.comp_apply]; rw [map_smul, map_sum]; simp [e]
  have hmap : (multivariateGaussian 0
      (TauCeti.Probability.complexGaussianRealCovariance C)).map (⇑e.symm ∘ id) =
      (TauCeti.Probability.properComplexGaussianMeasure 0 C).map id := by
    rw [Function.comp_id, Measure.map_id, TauCeti.Probability.properComplexGaussianMeasure_def]
    simp [e]
  refine ⟨fun M ↦ ?_, aemeasurable_id, ?_⟩
  · rw [← heq M]; exact hclt.forall_aemeasurable M
  · have hlim : (⟨(multivariateGaussian 0
        (TauCeti.Probability.complexGaussianRealCovariance C)).map (⇑e.symm ∘ id),
        inferInstance⟩ : ProbabilityMeasure (Fin L_r → ℂ)) =
        ⟨(TauCeti.Probability.properComplexGaussianMeasure 0 C).map id, inferInstance⟩ :=
      Subtype.ext hmap
    have ht := hclt.tendsto
    rw [hlim] at ht
    exact ht.congr fun M ↦ Subtype.ext (by rw [heq M])

/-- Uniform random RIS phase shifts `θ ~ Uniform(0, 2π]` applied to an independent square-integrable
channel vector `r` produce a centered proper complex reflected vector. -/
theorem risReflectedVector_moments {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {L_r : ℕ} {r : Ω → Fin L_r → ℂ} {θ : Ω → ℝ}
    (hind : IndepFun θ r P)
    (hθ : HasLaw θ (TauCeti.Probability.uniformMeasure 0 (2 * Real.pi)) P) (hr : MemLp r 2 P) :
    (∫ ω, (fun n ↦ phaseExp (θ ω) * r ω n) ∂P = 0) ∧
    (∀ a b : Fin L_r, ∫ ω, (phaseExp (θ ω) * r ω a) * star (phaseExp (θ ω) * r ω b) ∂P =
        ∫ ω, r ω a * star (r ω b) ∂P) ∧
    (∀ a b : Fin L_r,
      ∫ ω, (phaseExp (θ ω) * r ω a) * (phaseExp (θ ω) * r ω b) ∂P = 0) := by
  have hr_coord : ∀ n : Fin L_r, MemLp (fun ω ↦ r ω n) 2 P := fun n ↦
    (ContinuousLinearMap.proj n : (Fin L_r → ℂ) →L[ℝ] ℂ).comp_memLp' hr
  refine ⟨?_, ?_, ?_⟩
  · change ∫ ω, phaseExp (θ ω) • id (r ω) ∂P = 0
    have hmean_φ : ∫ ω, phaseExp (θ ω) ∂P = 0 := by
      change ∫ ω, (phaseExp ∘ θ) ω ∂P = 0
      rw [hθ.integral_comp continuous_phaseExp.aestronglyMeasurable, integral_phaseExp_uniform]
    rw [hind.integral_fun_comp_smul_comp hθ.aemeasurable
      hr.aestronglyMeasurable.aemeasurable continuous_phaseExp.aestronglyMeasurable
      aestronglyMeasurable_id, hmean_φ, zero_smul]
  · intro a b; refine integral_congr_ae (.of_forall fun ω ↦ ?_)
    calc (phaseExp (θ ω) * r ω a) * star (phaseExp (θ ω) * r ω b)
        = (phaseExp (θ ω) * star (phaseExp (θ ω))) * (r ω a * star (r ω b)) := by
          rw [star_mul]; ring
      _ = r ω a * star (r ω b) := by rw [phaseExp_mul_star, one_mul]
  · intro a b
    have hpt : (fun ω ↦ (phaseExp (θ ω) * r ω a) * (phaseExp (θ ω) * r ω b)) =
        fun ω ↦ phaseExp (θ ω) ^ 2 * (r ω a * r ω b) := by ext ω; ring
    have hmul : ∫ ω, phaseExp (θ ω) ^ 2 * (r ω a * r ω b) ∂P =
        (∫ ω, phaseExp (θ ω) ^ 2 ∂P) * (∫ ω, r ω a * r ω b ∂P) := by
      have hind2 := hind.comp measurable_id
        (by fun_prop : Measurable (fun v : Fin L_r → ℂ ↦ v a * v b))
      simpa using hind2.integral_fun_comp_mul_comp hθ.aemeasurable
        ((hr_coord a).aestronglyMeasurable.mul (hr_coord b).aestronglyMeasurable).aemeasurable
        (continuous_phaseExp.pow 2).aestronglyMeasurable aestronglyMeasurable_id
    have hsq : ∫ ω, phaseExp (θ ω) ^ 2 ∂P = 0 := by
      change ∫ ω, ((phaseExp ^ 2) ∘ θ) ω ∂P = 0
      rw [hθ.integral_comp (continuous_phaseExp.pow 2).aestronglyMeasurable]
      simp only [Pi.pow_apply, integral_phaseExp_sq_uniform]
    rw [hpt, hmul, hsq, zero_mul]

/-- Line-of-sight (LoS) tap-0 variance $\kappa_d \rho_d^2 + M \kappa_r \rho_r^2$. -/
def losTapVariance (M : ℕ) (κ_d κ_r ρ_dSq ρ_rSq : ℝ) : ℝ :=
  κ_d * ρ_dSq + (M : ℝ) * κ_r * ρ_rSq

/-- Definitional formula for `losTapVariance`. -/
theorem losTapVariance_def (M : ℕ) (κ_d κ_r ρ_dSq ρ_rSq : ℝ) :
    losTapVariance M κ_d κ_r ρ_dSq ρ_rSq = κ_d * ρ_dSq + (M : ℝ) * κ_r * ρ_rSq := rfl

/-- Evaluation lemma for `losTapVariance`. -/
@[simp, grind =]
theorem losTapVariance_apply (M : ℕ) (κ_d κ_r ρ_dSq ρ_rSq : ℝ) :
    losTapVariance M κ_d κ_r ρ_dSq ρ_rSq = κ_d * ρ_dSq + (M : ℝ) * κ_r * ρ_rSq := rfl

/-- Nonnegativity of `losTapVariance`. -/
theorem losTapVariance_nonneg (M : ℕ) {κ_d κ_r ρ_dSq ρ_rSq : ℝ}
    (hκd : 0 ≤ κ_d) (hκr : 0 ≤ κ_r) (hρd : 0 ≤ ρ_dSq) (hρr : 0 ≤ ρ_rSq) :
    0 ≤ losTapVariance M κ_d κ_r ρ_dSq ρ_rSq := by rw [losTapVariance_apply]; positivity

/-- Non-line-of-sight (NLoS) per-tap variance for taps $n \in \{1, \dots, L_r - 1\}$. -/
noncomputable def nlosTapVariance (M L_r : ℕ) (κ_d κ_r ρ_dSq ρ_rSq : ℝ) : ℝ :=
  (1 - κ_d) / ((L_r : ℝ) - 1) * ρ_dSq + (M : ℝ) * ((1 - κ_r) / ((L_r : ℝ) - 1)) * ρ_rSq

/-- Definitional formula for `nlosTapVariance`. -/
theorem nlosTapVariance_def (M L_r : ℕ) (κ_d κ_r ρ_dSq ρ_rSq : ℝ) :
    nlosTapVariance M L_r κ_d κ_r ρ_dSq ρ_rSq =
      (1 - κ_d) / ((L_r : ℝ) - 1) * ρ_dSq + (M : ℝ) * ((1 - κ_r) / ((L_r : ℝ) - 1)) * ρ_rSq := rfl

/-- Evaluation lemma for `nlosTapVariance`. -/
@[simp, grind =]
theorem nlosTapVariance_apply (M L_r : ℕ) (κ_d κ_r ρ_dSq ρ_rSq : ℝ) :
    nlosTapVariance M L_r κ_d κ_r ρ_dSq ρ_rSq =
      (1 - κ_d) / ((L_r : ℝ) - 1) * ρ_dSq + (M : ℝ) * ((1 - κ_r) / ((L_r : ℝ) - 1)) * ρ_rSq := rfl

/-- Nonnegativity of `nlosTapVariance` when `1 < L_r`, `κ_d ≤ 1`, `κ_r ≤ 1`. -/
theorem nlosTapVariance_nonneg (M : ℕ) {L_r : ℕ} (hLr : 1 < L_r) {κ_d κ_r ρ_dSq ρ_rSq : ℝ}
    (hκd : κ_d ≤ 1) (hκr : κ_r ≤ 1) (hρd : 0 ≤ ρ_dSq) (hρr : 0 ≤ ρ_rSq) :
    0 ≤ nlosTapVariance M L_r κ_d κ_r ρ_dSq ρ_rSq := by
  rw [nlosTapVariance_apply]
  have hLr1 : (0 : ℝ) < (L_r : ℝ) - 1 := sub_pos.mpr (by exact_mod_cast hLr)
  have h1d : 0 ≤ 1 - κ_d := sub_nonneg.mpr hκd
  have h1r : 0 ≤ 1 - κ_r := sub_nonneg.mpr hκr
  positivity

/-- Diagonal $L_r \times L_r$ complex covariance matrix in the multi-path Rician fading model. -/
noncomputable def ricianCovMatrix (M L_r : ℕ) (κ_d κ_r ρ_dSq ρ_rSq : ℝ) :
    Matrix (Fin L_r) (Fin L_r) ℂ :=
  Matrix.diagonal fun n : Fin L_r ↦
    if (n : ℕ) = 0 then (losTapVariance M κ_d κ_r ρ_dSq ρ_rSq : ℂ)
    else (nlosTapVariance M L_r κ_d κ_r ρ_dSq ρ_rSq : ℂ)

/-- Definitional formula for `ricianCovMatrix`. -/
theorem ricianCovMatrix_def (M L_r : ℕ) (κ_d κ_r ρ_dSq ρ_rSq : ℝ) :
    ricianCovMatrix M L_r κ_d κ_r ρ_dSq ρ_rSq = Matrix.diagonal fun n : Fin L_r ↦
      if (n : ℕ) = 0 then (losTapVariance M κ_d κ_r ρ_dSq ρ_rSq : ℂ)
      else (nlosTapVariance M L_r κ_d κ_r ρ_dSq ρ_rSq : ℂ) := rfl

/-- Entrywise evaluation of `ricianCovMatrix`. -/
@[simp, grind =]
theorem ricianCovMatrix_apply (M L_r : ℕ) (κ_d κ_r ρ_dSq ρ_rSq : ℝ) (i j : Fin L_r) :
    ricianCovMatrix M L_r κ_d κ_r ρ_dSq ρ_rSq i j =
      Matrix.diagonal (fun n : Fin L_r ↦
        if (n : ℕ) = 0 then (losTapVariance M κ_d κ_r ρ_dSq ρ_rSq : ℂ)
        else (nlosTapVariance M L_r κ_d κ_r ρ_dSq ρ_rSq : ℂ)) i j := rfl

/-- `ricianCovMatrix` is Hermitian positive semidefinite for `1 < L_r`, `0 ≤ κ_d, κ_r ≤ 1`. -/
theorem posSemidef_ricianCovMatrix (M : ℕ) {L_r : ℕ} (hLr : 1 < L_r) {κ_d κ_r ρ_dSq ρ_rSq : ℝ}
    (hκd0 : 0 ≤ κ_d) (hκd1 : κ_d ≤ 1) (hκr0 : 0 ≤ κ_r) (hκr1 : κ_r ≤ 1)
    (hρd : 0 ≤ ρ_dSq) (hρr : 0 ≤ ρ_rSq) :
    (ricianCovMatrix M L_r κ_d κ_r ρ_dSq ρ_rSq).PosSemidef := by
  rw [ricianCovMatrix_def]; refine Matrix.PosSemidef.diagonal fun n ↦ ?_; split_ifs
  · exact Complex.zero_le_real.mpr (losTapVariance_nonneg M hκd0 hκr0 hρd hρr)
  · exact Complex.zero_le_real.mpr (nlosTapVariance_nonneg M hLr hκd1 hκr1 hρd hρr)

private lemma ricianCovMatrix_diag_re_zero (M : ℕ) {L_r : ℕ} (hLr : 0 < L_r)
    (κ_d κ_r ρ_dSq ρ_rSq : ℝ) :
    (ricianCovMatrix M L_r κ_d κ_r ρ_dSq ρ_rSq ⟨0, hLr⟩ ⟨0, hLr⟩).re =
      losTapVariance M κ_d κ_r ρ_dSq ρ_rSq := by
  simp only [ricianCovMatrix_apply, Matrix.diagonal_apply_eq, ↓reduceIte, Complex.ofReal_re]

private lemma ricianCovMatrix_diag_re_of_ne_zero (M L_r : ℕ) (κ_d κ_r ρ_dSq ρ_rSq : ℝ)
    {n : Fin L_r} (hn : (n : ℕ) ≠ 0) :
    (ricianCovMatrix M L_r κ_d κ_r ρ_dSq ρ_rSq n n).re =
      nlosTapVariance M L_r κ_d κ_r ρ_dSq ρ_rSq := by
  simp only [ricianCovMatrix_apply, Matrix.diagonal_apply_eq, ite_eq_right hn, Complex.ofReal_re]

private lemma hasLaw_norm_sq_tap_expMeasure {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {h : Ω → ℝ} {v : ℝ} (hv : 0 < v)
    (hh : HasLaw h ((ProbabilityTheory.expMeasure 1).map (fun x ↦ v * x)) P) :
    HasLaw h (ProbabilityTheory.expMeasure v⁻¹) P := by
  have heq : (ProbabilityTheory.expMeasure 1).map (fun x ↦ v * x) =
      ProbabilityTheory.expMeasure v⁻¹ := by
    rw [TauCeti.Probability.expMeasure_map_const_mul hv, one_div]
  rwa [heq] at hh

private lemma ae_eq_zero_of_hasLaw_dirac {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {f : Ω → ℝ} (hf : HasLaw f (Measure.dirac 0) P) : ∀ᵐ ω ∂P, f ω = 0 := by
  refine ae_iff.mpr ?_
  have hset : MeasurableSet ({0}ᶜ : Set ℝ) := (measurableSet_singleton (0 : ℝ)).compl
  change P (f ⁻¹' {0}ᶜ) = 0
  rw [← Measure.map_apply_of_aemeasurable hf.aemeasurable hset, hf.map_eq,
    Measure.dirac_apply' _ hset]
  simp

/-- **Rényi order-statistics representation for tap-0 squared modulus**
(linear $\kappa_d, \kappa_r$). -/
theorem hasLaw_finFamilyMax_tapZero_eq_renyiExpSumRev {Ω Ω' : Type*} [MeasurableSpace Ω]
    [MeasurableSpace Ω'] {P : Measure Ω} [IsProbabilityMeasure P] {P' : Measure Ω'}
    [IsProbabilityMeasure P'] {M L_r Q : ℕ} (hLr : 1 < L_r) [NeZero Q] {κ_d κ_r ρ_dSq ρ_rSq : ℝ}
    (hκd0 : 0 ≤ κ_d) (hκd1 : κ_d ≤ 1) (hκr0 : 0 ≤ κ_r) (hκr1 : κ_r ≤ 1)
    (hρd : 0 ≤ ρ_dSq) (hρr : 0 ≤ ρ_rSq) (hlos : 0 < losTapVariance M κ_d κ_r ρ_dSq ρ_rSq)
    {h : Fin Q → Ω → Fin L_r → ℂ} (hindep : iIndepFun h P)
    (hlaw : ∀ q, HasLaw (h q) (TauCeti.Probability.properComplexGaussianMeasure 0
      (ricianCovMatrix M L_r κ_d κ_r ρ_dSq ρ_rSq)) P)
    {γ : Fin Q → Ω' → ℝ} (hγind : iIndepFun γ P')
    (hγlaw : ∀ j, HasLaw (γ j) (ProbabilityTheory.expMeasure 1) P') :
    HasLaw (ProbabilityTheory.finFamilyMax (fun q ω ↦ ‖h q ω ⟨0, by omega⟩‖ ^ 2))
      (P'.map (fun ω' ↦
        (κ_d * ρ_dSq + (M : ℝ) * κ_r * ρ_rSq) * ProbabilityTheory.renyiExpSumRev γ ω')) P := by
  let n₀ : Fin L_r := ⟨0, Nat.zero_lt_of_lt hLr⟩
  let C := ricianCovMatrix M L_r κ_d κ_r ρ_dSq ρ_rSq
  have hC : C.PosSemidef := posSemidef_ricianCovMatrix M hLr hκd0 hκd1 hκr0 hκr1 hρd hρr
  let X : Fin Q → Ω → ℝ := fun q ω ↦ ‖h q ω n₀‖ ^ 2
  have hXind : iIndepFun X P := hindep.comp (fun _ z ↦ ‖z n₀‖ ^ 2) (fun _ ↦ by fun_prop)
  have hXlaw : ∀ q,
      HasLaw (X q) (ProbabilityTheory.expMeasure (losTapVariance M κ_d κ_r ρ_dSq ρ_rSq)⁻¹) P :=
    fun q ↦ by
      have h1 := (hlaw q).norm_sq_sub_eval_properComplexGaussianMeasure hC n₀
      simp only [Pi.zero_apply, sub_zero] at h1
      rw [ricianCovMatrix_diag_re_zero M (Nat.zero_lt_of_lt hLr) κ_d κ_r ρ_dSq ρ_rSq] at h1
      exact hasLaw_norm_sq_tap_expMeasure hlos h1
  simpa only [inv_inv, losTapVariance_apply] using
    ProbabilityTheory.hasLaw_finFamilyMax_eq_renyiExpSumRev (inv_pos.mpr hlos) hXind hXlaw
      hγind hγlaw

private lemma integral_finFamilyMax_tap_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {L_r Q : ℕ} [NeZero Q] {C : Matrix (Fin L_r) (Fin L_r) ℂ}
    (hC : C.PosSemidef) {h : Fin Q → Ω → Fin L_r → ℂ} (hindep : iIndepFun h P)
    (hlaw : ∀ q, HasLaw (h q) (TauCeti.Probability.properComplexGaussianMeasure 0 C) P)
    (n : Fin L_r) :
    ∫ ω, ProbabilityTheory.finFamilyMax (fun q ω' ↦ ‖h q ω' n‖ ^ 2) ω ∂P =
      (C n n).re * (harmonic Q : ℝ) := by
  have hdiag : 0 ≤ (C n n).re := (RCLike.nonneg_iff.mp hC.diag_nonneg).1
  rcases eq_or_lt_of_le hdiag with h0 | hpos
  · have hae : ProbabilityTheory.finFamilyMax (fun q ω' ↦ ‖h q ω' n‖ ^ 2) =ᵐ[P] 0 := by
      have hae_q : ∀ q : Fin Q, ∀ᵐ ω ∂P, ‖h q ω n‖ ^ 2 = 0 := fun q ↦ by
        have h1 := (hlaw q).norm_sq_sub_eval_properComplexGaussianMeasure hC n
        simp only [Pi.zero_apply, sub_zero, ← h0, zero_mul] at h1
        have _ : IsProbabilityMeasure (ProbabilityTheory.expMeasure (1 : ℝ)) :=
          ProbabilityTheory.isProbabilityMeasure_expMeasure one_pos
        rw [Measure.map_const, measure_univ, one_smul] at h1
        exact ae_eq_zero_of_hasLaw_dirac h1
      rw [← ae_all_iff] at hae_q
      filter_upwards [hae_q] with ω hω; simp [ProbabilityTheory.finFamilyMax_apply, hω]
    rw [integral_congr_ae hae, Pi.zero_def, integral_zero, ← h0, zero_mul]
  · let X : Fin Q → Ω → ℝ := fun q ω ↦ ‖h q ω n‖ ^ 2
    have hXind : iIndepFun X P := hindep.comp (fun _ z ↦ ‖z n‖ ^ 2) (fun _ ↦ by fun_prop)
    have hXlaw : ∀ q, HasLaw (X q) (ProbabilityTheory.expMeasure (C n n).re⁻¹) P := fun q ↦ by
      have h1 := (hlaw q).norm_sq_sub_eval_properComplexGaussianMeasure hC n
      simp only [Pi.zero_apply, sub_zero] at h1; exact hasLaw_norm_sq_tap_expMeasure hpos h1
    simpa only [inv_inv] using
      ProbabilityTheory.integral_finFamilyMax_expMeasure (inv_pos.mpr hpos) hXind hXlaw

/-- Exact harmonic expectation of the maximum tap-0 power across `Q` independent slots. -/
theorem integral_finFamilyMax_tapZero_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {M L_r Q : ℕ} (hLr : 1 < L_r) [NeZero Q] {κ_d κ_r ρ_dSq ρ_rSq : ℝ}
    (hκd0 : 0 ≤ κ_d) (hκd1 : κ_d ≤ 1) (hκr0 : 0 ≤ κ_r) (hκr1 : κ_r ≤ 1)
    (hρd : 0 ≤ ρ_dSq) (hρr : 0 ≤ ρ_rSq) {h : Fin Q → Ω → Fin L_r → ℂ} (hindep : iIndepFun h P)
    (hlaw : ∀ q, HasLaw (h q) (TauCeti.Probability.properComplexGaussianMeasure 0
      (ricianCovMatrix M L_r κ_d κ_r ρ_dSq ρ_rSq)) P) :
    ∫ ω, ProbabilityTheory.finFamilyMax (fun q ω' ↦ ‖h q ω' ⟨0, by omega⟩‖ ^ 2) ω ∂P =
      (κ_d * ρ_dSq + (M : ℝ) * κ_r * ρ_rSq) * (harmonic Q : ℝ) := by
  have hC := posSemidef_ricianCovMatrix M hLr hκd0 hκd1 hκr0 hκr1 hρd hρr
  rw [integral_finFamilyMax_tap_eq hC hindep hlaw ⟨0, Nat.zero_lt_of_lt hLr⟩,
    ricianCovMatrix_diag_re_zero M (Nat.zero_lt_of_lt hLr) κ_d κ_r ρ_dSq ρ_rSq,
    losTapVariance_apply]

private lemma sum_nlos_diag_re (M : ℕ) {L_r : ℕ} (hLr : 1 < L_r) (κ_d κ_r ρ_dSq ρ_rSq : ℝ) :
    ∑ n ∈ Finset.univ.erase (⟨0, Nat.zero_lt_of_lt hLr⟩ : Fin L_r),
        (ricianCovMatrix M L_r κ_d κ_r ρ_dSq ρ_rSq n n).re =
      (1 - κ_d) * ρ_dSq + (M : ℝ) * (1 - κ_r) * ρ_rSq := by
  let n₀ : Fin L_r := ⟨0, Nat.zero_lt_of_lt hLr⟩
  have hterm : ∀ n ∈ Finset.univ.erase n₀,
      (ricianCovMatrix M L_r κ_d κ_r ρ_dSq ρ_rSq n n).re =
        nlosTapVariance M L_r κ_d κ_r ρ_dSq ρ_rSq := fun n hn ↦
    ricianCovMatrix_diag_re_of_ne_zero M L_r κ_d κ_r ρ_dSq ρ_rSq
      (fun hval ↦ (Finset.mem_erase.mp hn).1 (Fin.ext hval))
  rw [Finset.sum_congr rfl hterm, Finset.sum_const,
    Finset.card_erase_of_mem (Finset.mem_univ n₀), Finset.card_fin, nsmul_eq_mul,
    Nat.cast_sub hLr.le, Nat.cast_one, nlosTapVariance_apply]
  have hLr_ne : (L_r : ℝ) - 1 ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hLr.ne')
  field_simp [hLr_ne]

private lemma integral_nlos_taps_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {M L_r : ℕ} (hLr : 1 < L_r) {κ_d κ_r ρ_dSq ρ_rSq : ℝ} (hκd0 : 0 ≤ κ_d) (hκd1 : κ_d ≤ 1)
    (hκr0 : 0 ≤ κ_r) (hκr1 : κ_r ≤ 1) (hρd : 0 ≤ ρ_dSq) (hρr : 0 ≤ ρ_rSq) {hq : Ω → Fin L_r → ℂ}
    (hlaw : HasLaw hq (TauCeti.Probability.properComplexGaussianMeasure 0
      (ricianCovMatrix M L_r κ_d κ_r ρ_dSq ρ_rSq)) P) :
    ∑ n ∈ Finset.univ.erase (⟨0, Nat.zero_lt_of_lt hLr⟩ : Fin L_r), ∫ ω, ‖hq ω n‖ ^ 2 ∂P =
      (1 - κ_d) * ρ_dSq + (M : ℝ) * (1 - κ_r) * ρ_rSq := by
  let n₀ : Fin L_r := ⟨0, Nat.zero_lt_of_lt hLr⟩
  have hC := posSemidef_ricianCovMatrix M hLr hκd0 hκd1 hκr0 hκr1 hρd hρr
  have hterm : ∀ n ∈ Finset.univ.erase n₀,
      ∫ ω, ‖hq ω n‖ ^ 2 ∂P = (ricianCovMatrix M L_r κ_d κ_r ρ_dSq ρ_rSq n n).re := by
    intro n _
    have hint : Integrable (fun z : Fin L_r → ℂ ↦ ‖z n‖ ^ 2)
        (TauCeti.Probability.properComplexGaussianMeasure 0
          (ricianCovMatrix M L_r κ_d κ_r ρ_dSq ρ_rSq)) := by
      simpa using TauCeti.Probability.integrable_norm_sq_sub_eval_properComplexGaussianMeasure
        (0 : Fin L_r → ℂ) (ricianCovMatrix M L_r κ_d κ_r ρ_dSq ρ_rSq) n
    have hval : (∫ z : Fin L_r → ℂ, ‖z n‖ ^ 2 ∂TauCeti.Probability.properComplexGaussianMeasure
        0 (ricianCovMatrix M L_r κ_d κ_r ρ_dSq ρ_rSq)) =
        (ricianCovMatrix M L_r κ_d κ_r ρ_dSq ρ_rSq n n).re := by
      simpa using TauCeti.Probability.integral_norm_sq_sub_eval_properComplexGaussianMeasure 0 hC n
    change ∫ ω, ((fun z : Fin L_r → ℂ ↦ ‖z n‖ ^ 2) ∘ hq) ω ∂P = _
    rw [hlaw.integral_comp hint.aestronglyMeasurable, hval]
  rw [Finset.sum_congr rfl hterm]; exact sum_nlos_diag_re M hLr κ_d κ_r ρ_dSq ρ_rSq

/-- Exact tap-decomposed channel energy expectation for `1 < L_r`, splitting tap `0`'s maximum
across `Q` slots from the remaining `L_r - 1` NLoS taps. -/
theorem integral_tapDecomposedMaxEnergy_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {M L_r Q : ℕ} (hLr : 1 < L_r) [NeZero Q] {κ_d κ_r ρ_dSq ρ_rSq : ℝ}
    (hκd0 : 0 ≤ κ_d) (hκd1 : κ_d ≤ 1) (hκr0 : 0 ≤ κ_r) (hκr1 : κ_r ≤ 1)
    (hρd : 0 ≤ ρ_dSq) (hρr : 0 ≤ ρ_rSq) {h : Fin Q → Ω → Fin L_r → ℂ} (hindep : iIndepFun h P)
    (hlaw : ∀ q, HasLaw (h q) (TauCeti.Probability.properComplexGaussianMeasure 0
      (ricianCovMatrix M L_r κ_d κ_r ρ_dSq ρ_rSq)) P) :
    (∫ ω, ProbabilityTheory.finFamilyMax (fun q ω' ↦ ‖h q ω' ⟨0, by omega⟩‖ ^ 2) ω ∂P) +
        ∑ n ∈ Finset.univ.erase (⟨0, by omega⟩ : Fin L_r), ∫ ω, ‖h 0 ω n‖ ^ 2 ∂P =
      (κ_d * ρ_dSq + (M : ℝ) * κ_r * ρ_rSq) * (harmonic Q : ℝ) +
        (1 - κ_d) * ρ_dSq + (M : ℝ) * (1 - κ_r) * ρ_rSq := by
  have h1 := integral_finFamilyMax_tapZero_eq hLr hκd0 hκd1 hκr0 hκr1 hρd hρr hindep hlaw
  have h2 := integral_nlos_taps_eq hLr hκd0 hκd1 hκr0 hκr1 hρd hρr (hlaw 0)
  convert congrArg₂ (· + ·) h1 h2 using 1; ring

private lemma covariance_eval_indep_gaussian {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Q d : ℕ} {X : Fin Q → Ω → EuclideanSpace ℝ (Fin d ⊕ Fin d)}
    {C : Matrix (Fin d) (Fin d) ℂ} (hC : C.PosSemidef)
    (hX_ind : iIndepFun X P) (hX_gauss : ∀ q, HasGaussianLaw (X q) P)
    (hX_law : ∀ q, HasLaw (X q)
      (multivariateGaussian 0 (TauCeti.Probability.complexGaussianRealCovariance C)) P)
    {q₁ q₂ : Fin Q} {n₁ n₂ : Fin d} (hherm : C n₁ n₂ = 0)
    {i₁ i₂ : Fin d ⊕ Fin d}
    (hi₁ : i₁ = Sum.inl n₁ ∨ i₁ = Sum.inr n₁) (hi₂ : i₂ = Sum.inl n₂ ∨ i₂ = Sum.inr n₂) :
    cov[fun ω ↦ X q₁ ω i₁, fun ω ↦ X q₂ ω i₂; P] = 0 := by
  let p₁ : EuclideanSpace ℝ (Fin d ⊕ Fin d) →L[ℝ] ℝ := EuclideanSpace.proj i₁
  let p₂ : EuclideanSpace ℝ (Fin d ⊕ Fin d) →L[ℝ] ℝ := EuclideanSpace.proj i₂
  have hproj₁ : (fun ω ↦ X q₁ ω i₁) = p₁ ∘ X q₁ := rfl
  have hproj₂ : (fun ω ↦ X q₂ ω i₂) = p₂ ∘ X q₂ := rfl
  by_cases hq : q₁ = q₂
  · subst hq
    have hS : (TauCeti.Probability.complexGaussianRealCovariance C).PosSemidef :=
      (TauCeti.Probability.posSemidef_complexGaussianRealCovariance_iff C).mpr hC
    have heval : ∀ (i : Fin d ⊕ Fin d),
        ⇑(EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin d ⊕ Fin d) i) = fun x ↦ x i := fun _ ↦ rfl
    rw [hproj₁, hproj₂,
      (hX_law q₁).covariance_comp p₁.continuous.aemeasurable p₂.continuous.aemeasurable]
    change cov[⇑(EuclideanSpace.proj (𝕜 := ℝ) i₁), ⇑(EuclideanSpace.proj (𝕜 := ℝ) i₂);
      multivariateGaussian 0 (TauCeti.Probability.complexGaussianRealCovariance C)] = 0
    rw [heval i₁, heval i₂, covariance_eval_multivariateGaussian hS i₁ i₂]
    rcases hi₁ with rfl | rfl <;> rcases hi₂ with rfl | rfl <;>
      simp [TauCeti.Probability.complexGaussianRealCovariance_inl_inl,
        TauCeti.Probability.complexGaussianRealCovariance_inl_inr,
        TauCeti.Probability.complexGaussianRealCovariance_inr_inl,
        TauCeti.Probability.complexGaussianRealCovariance_inr_inr, hherm]
  · have hind : IndepFun (p₁ ∘ X q₁) (p₂ ∘ X q₂) P :=
      (hX_ind.indepFun hq).comp p₁.continuous.measurable p₂.continuous.measurable
    have hL₁ : MemLp (p₁ ∘ X q₁) 2 P := p₁.comp_memLp' (hX_gauss q₁).memLp_two
    have hL₂ : MemLp (p₂ ∘ X q₂) 2 P := p₂.comp_memLp' (hX_gauss q₂).memLp_two
    rw [hproj₁, hproj₂]
    exact hind.covariance_eq_zero hL₁ hL₂

private lemma indepFun_tapZero_nlosTaps {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {M L_r Q : ℕ} (hLr : 1 < L_r) {κ_d κ_r ρ_dSq ρ_rSq : ℝ} (hκd0 : 0 ≤ κ_d)
    (hκd1 : κ_d ≤ 1) (hκr0 : 0 ≤ κ_r) (hκr1 : κ_r ≤ 1) (hρd : 0 ≤ ρ_dSq) (hρr : 0 ≤ ρ_rSq)
    {h : Fin Q → Ω → Fin L_r → ℂ} (hindep : iIndepFun h P)
    (hlaw : ∀ q, HasLaw (h q) (TauCeti.Probability.properComplexGaussianMeasure 0
      (ricianCovMatrix M L_r κ_d κ_r ρ_dSq ρ_rSq)) P) :
    IndepFun (fun ω (q : Fin Q) ↦ h q ω ⟨0, Nat.zero_lt_of_lt hLr⟩)
      (fun ω (p : Fin Q × {n : Fin L_r // n ≠ ⟨0, Nat.zero_lt_of_lt hLr⟩}) ↦ h p.1 ω p.2.1) P := by
  let n₀ : Fin L_r := ⟨0, Nat.zero_lt_of_lt hLr⟩
  let C := ricianCovMatrix M L_r κ_d κ_r ρ_dSq ρ_rSq
  have hC : C.PosSemidef := posSemidef_ricianCovMatrix M hLr hκd0 hκd1 hκr0 hκr1 hρd hρr
  let e := TauCeti.complexToRealEuclidean (Fin L_r)
  let X : Fin Q → Ω → EuclideanSpace ℝ (Fin L_r ⊕ Fin L_r) := fun q ω ↦ e (h q ω)
  have hX_law : ∀ q, HasLaw (X q)
      (multivariateGaussian 0 (TauCeti.Probability.complexGaussianRealCovariance C)) P :=
    fun q ↦ by simpa [X, e] using (hlaw q).complexToRealEuclidean_properComplexGaussianMeasure
  have hX_gauss : ∀ q, HasGaussianLaw (X q) P := fun q ↦
    ⟨(hX_law q).aemeasurable, (hX_law q).map_eq ▸ inferInstance⟩
  have hX_ind : iIndepFun X P := hindep.comp (fun _ ↦ e) (fun _ ↦ e.continuous.measurable)
  let E := Fin Q → EuclideanSpace ℝ (Fin L_r ⊕ Fin L_r)
  let pCoord : Fin Q → (Fin L_r ⊕ Fin L_r) → E →L[ℝ] ℝ := fun q idx ↦
    (EuclideanSpace.proj (𝕜 := ℝ) idx).comp (ContinuousLinearMap.proj q)
  let ι := Fin Q × Bool
  let κ := Fin Q × {n : Fin L_r // n ≠ n₀} × Bool
  let idx₁ : ι → Fin L_r ⊕ Fin L_r := fun i ↦ if i.2 then Sum.inr n₀ else Sum.inl n₀
  let idx₂ : κ → Fin L_r ⊕ Fin L_r := fun j ↦ if j.2.2 then Sum.inr j.2.1.1 else Sum.inl j.2.1.1
  let u : ι → Ω → ℝ := fun i ω ↦ X i.1 ω (idx₁ i)
  let v : κ → Ω → ℝ := fun j ω ↦ X j.1 ω (idx₂ j)
  let L : E →L[ℝ] ((ι → ℝ) × (κ → ℝ)) :=
    (ContinuousLinearMap.pi fun i : ι ↦ pCoord i.1 (idx₁ i)).prod
      (ContinuousLinearMap.pi fun j : κ ↦ pCoord j.1 (idx₂ j))
  have hL_eq : (fun ω ↦ L (fun q ↦ X q ω)) =
      fun ω ↦ (fun i : ι ↦ u i ω, fun j : κ ↦ v j ω) := rfl
  have hXY : HasGaussianLaw (fun ω ↦ (fun i : ι ↦ u i ω, fun j : κ ↦ v j ω)) P :=
    hL_eq ▸ (hX_ind.hasGaussianLaw hX_gauss).map_fun L
  have hcov : ∀ (i : ι) (j : κ), cov[u i, v j; P] = 0 := fun i j ↦ by
    have hn : n₀ ≠ j.2.1.1 := j.2.1.2.symm
    have hC0 : C n₀ j.2.1.1 = 0 := Matrix.diagonal_apply_ne _ hn
    have hi₁ : idx₁ i = Sum.inl n₀ ∨ idx₁ i = Sum.inr n₀ := by
      rcases i.2 <;> simp [idx₁]
    have hj₂ : idx₂ j = Sum.inl j.2.1.1 ∨ idx₂ j = Sum.inr j.2.1.1 := by
      rcases j.2.2 <;> simp [idx₂]
    exact covariance_eval_indep_gaussian hC hX_ind hX_gauss hX_law hC0 hi₁ hj₂
  have hind_UV := hXY.indepFun_of_covariance_eval hcov
  let φ₁ : (ι → ℝ) → (Fin Q → ℂ) := fun f q ↦ (f (q, false) : ℂ) + (f (q, true) : ℂ) * Complex.I
  let φ₂ : (κ → ℝ) → (Fin Q × {n : Fin L_r // n ≠ n₀} → ℂ) :=
    fun f p ↦ (f (p.1, p.2, false) : ℂ) + (f (p.1, p.2, true) : ℂ) * Complex.I
  have heq₁ : (fun ω (q : Fin Q) ↦ h q ω n₀) = φ₁ ∘ (fun ω (i : ι) ↦ u i ω) := by
    ext ω q; apply Complex.ext <;> simp [φ₁, u, idx₁, X, e]
  have heq₂ : (fun ω (p : Fin Q × {n : Fin L_r // n ≠ n₀}) ↦ h p.1 ω p.2.1) =
      φ₂ ∘ (fun ω (j : κ) ↦ v j ω) := by
    ext ω ⟨q, ⟨n, hn⟩⟩; apply Complex.ext <;> simp [φ₂, v, idx₂, X, e]
  rw [heq₁, heq₂]; exact hind_UV.comp (by fun_prop) (by fun_prop)

private lemma exists_first_argmax_fin {Q : ℕ} [NeZero Q] (f : Fin Q → ℝ) :
    ∃ q : Fin Q, (∀ q' < q, f q' < f q) ∧ (∀ q' > q, f q' ≤ f q) := by
  let S : Finset ℝ := Finset.univ.image f
  let Mv : ℝ := S.max' (Finset.univ_nonempty.image _)
  obtain ⟨q₁, _, hq₁⟩ := Finset.mem_image.mp (Finset.max'_mem S _)
  let F : Finset (Fin Q) := Finset.univ.filter (fun q ↦ f q = Mv)
  have hF_ne : F.Nonempty := ⟨q₁, Finset.mem_filter.mpr ⟨Finset.mem_univ q₁, hq₁⟩⟩
  let q : Fin Q := F.min' hF_ne
  have hq_eq : f q = Mv := (Finset.mem_filter.mp (Finset.min'_mem F hF_ne)).2
  refine ⟨q, fun q' hlt ↦ ?_, fun q' hgt ↦ ?_⟩
  · have hle : f q' ≤ Mv := Finset.le_max' S _ (Finset.mem_image.mpr ⟨q', Finset.mem_univ q', rfl⟩)
    refine lt_of_le_of_ne (hle.trans_eq hq_eq.symm) fun heq ↦ ?_
    exact absurd (Finset.min'_le F q' (Finset.mem_filter.mpr ⟨Finset.mem_univ q', heq.trans hq_eq⟩))
      (not_le.mpr hlt)
  · exact (Finset.le_max' S _ (Finset.mem_image.mpr ⟨q', Finset.mem_univ q', rfl⟩)).trans_eq
      hq_eq.symm

private lemma integrable_finFamilyMax_sum_norm_sq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {L_r Q : ℕ} [NeZero Q] {C : Matrix (Fin L_r) (Fin L_r) ℂ}
    {h : Fin Q → Ω → Fin L_r → ℂ}
    (hlaw : ∀ q, HasLaw (h q) (TauCeti.Probability.properComplexGaussianMeasure 0 C) P) :
    Integrable (ProbabilityTheory.finFamilyMax (fun q ω ↦ ∑ n : Fin L_r, ‖h q ω n‖ ^ 2)) P := by
  have hint_tap : ∀ (q : Fin Q) (n : Fin L_r), Integrable (fun ω ↦ ‖h q ω n‖ ^ 2) P := fun q n ↦
    ((hlaw q).integrable_comp
      (TauCeti.Probability.integrable_norm_sq_sub_eval_properComplexGaussianMeasure
        (0 : Fin L_r → ℂ) C n)).congr (.of_forall fun ω ↦ by simp)
  have haemeas :
      AEMeasurable (ProbabilityTheory.finFamilyMax (fun q ω ↦ ∑ n : Fin L_r, ‖h q ω n‖ ^ 2)) P :=
    ProbabilityTheory.aemeasurable_finFamilyMax fun q ↦ Finset.aemeasurable_fun_sum Finset.univ
      fun n _ ↦ ((hlaw q).aemeasurable.eval n).norm.pow_const 2
  refine (integrable_finsetSum Finset.univ fun q _ ↦
    integrable_finsetSum Finset.univ fun n _ ↦ hint_tap q n).mono'
    haemeas.aestronglyMeasurable (.of_forall fun ω ↦ ?_)
  have hnn : 0 ≤ ProbabilityTheory.finFamilyMax (fun q ω ↦ ∑ n : Fin L_r, ‖h q ω n‖ ^ 2) ω :=
    le_trans (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
      (ProbabilityTheory.le_finFamilyMax (fun q ω ↦ ∑ n : Fin L_r, ‖h q ω n‖ ^ 2) ω 0)
  rw [Real.norm_of_nonneg hnn, ProbabilityTheory.finFamilyMax_le_iff]; intro q
  exact Finset.single_le_sum (f := fun q' ↦ ∑ n : Fin L_r, ‖h q' ω n‖ ^ 2)
    (fun q' _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (Finset.mem_univ q)

/-- **Non-asymptotic sandwich bounds on the expected maximum composite channel energy**:
$(\kappa_d \rho_d^2 + M \kappa_r \rho_r^2) H_Q + (1 - \kappa_d)\rho_d^2 + M(1 - \kappa_r)\rho_r^2
\le \mathbb{E}[\max_q \|\mathbf{h}_q\|^2] \le (\rho_d^2 + M \rho_r^2) H_Q$. -/
theorem integral_finFamilyMax_norm_sq_sandwich {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {M L_r Q : ℕ} (hLr : 1 < L_r) [NeZero Q]
    {κ_d κ_r ρ_dSq ρ_rSq : ℝ} (hκd0 : 0 ≤ κ_d) (hκd1 : κ_d ≤ 1) (hκr0 : 0 ≤ κ_r)
    (hκr1 : κ_r ≤ 1) (hρd : 0 ≤ ρ_dSq) (hρr : 0 ≤ ρ_rSq) {h : Fin Q → Ω → Fin L_r → ℂ}
    (hindep : iIndepFun h P) (hlaw : ∀ q, HasLaw (h q)
      (TauCeti.Probability.properComplexGaussianMeasure 0
        (ricianCovMatrix M L_r κ_d κ_r ρ_dSq ρ_rSq)) P) :
    (κ_d * ρ_dSq + (M : ℝ) * κ_r * ρ_rSq) * (harmonic Q : ℝ) +
        (1 - κ_d) * ρ_dSq + (M : ℝ) * (1 - κ_r) * ρ_rSq ≤
      ∫ ω, ProbabilityTheory.finFamilyMax (fun q ω' ↦ ∑ n : Fin L_r, ‖h q ω' n‖ ^ 2) ω ∂P ∧
    ∫ ω, ProbabilityTheory.finFamilyMax (fun q ω' ↦ ∑ n : Fin L_r, ‖h q ω' n‖ ^ 2) ω ∂P ≤
      (ρ_dSq + (M : ℝ) * ρ_rSq) * (harmonic Q : ℝ) := by
  let n₀ : Fin L_r := ⟨0, Nat.zero_lt_of_lt hLr⟩
  let C := ricianCovMatrix M L_r κ_d κ_r ρ_dSq ρ_rSq
  have hC : C.PosSemidef := posSemidef_ricianCovMatrix M hLr hκd0 hκd1 hκr0 hκr1 hρd hρr
  have hint_tap : ∀ (q : Fin Q) (n : Fin L_r), Integrable (fun ω ↦ ‖h q ω n‖ ^ 2) P := fun q n ↦
    ((hlaw q).integrable_comp
      (TauCeti.Probability.integrable_norm_sq_sub_eval_properComplexGaussianMeasure
        (0 : Fin L_r → ℂ) C n)).congr (.of_forall fun ω ↦ by simp)
  have hint_max_tap : ∀ n : Fin L_r,
      Integrable (ProbabilityTheory.finFamilyMax (fun q ω ↦ ‖h q ω n‖ ^ 2)) P := fun n ↦ by
    have haemeas : AEMeasurable (ProbabilityTheory.finFamilyMax (fun q ω ↦ ‖h q ω n‖ ^ 2)) P :=
      ProbabilityTheory.aemeasurable_finFamilyMax fun q ↦
        ((hlaw q).aemeasurable.eval n).norm.pow_const 2
    refine (integrable_finsetSum Finset.univ fun q _ ↦ hint_tap q n).mono'
      haemeas.aestronglyMeasurable (.of_forall fun ω ↦ ?_)
    have hnn : 0 ≤ ProbabilityTheory.finFamilyMax (fun q ω ↦ ‖h q ω n‖ ^ 2) ω :=
      le_trans (sq_nonneg _) (ProbabilityTheory.le_finFamilyMax (fun q ω ↦ ‖h q ω n‖ ^ 2) ω 0)
    rw [Real.norm_of_nonneg hnn, ProbabilityTheory.finFamilyMax_le_iff]; intro q
    exact Finset.single_le_sum (f := fun q' ↦ ‖h q' ω n‖ ^ 2)
      (fun q' _ ↦ sq_nonneg _) (Finset.mem_univ q)
  have hint_total := integrable_finFamilyMax_sum_norm_sq hlaw
  refine ⟨?_, ?_⟩
  · let B : Fin Q → Set (Fin Q → ℂ) := fun q ↦
      {z | (∀ q' : Fin Q, q' < q → ‖z q'‖ ^ 2 < ‖z q‖ ^ 2) ∧
           (∀ q' : Fin Q, q < q' → ‖z q'‖ ^ 2 ≤ ‖z q‖ ^ 2)}
    have hB_meas : ∀ q : Fin Q, MeasurableSet (B q) := fun q ↦ by
      have hB_eq : B q =
          (⋂ q' : Fin Q, ⋂ (_ : q' < q), {z : Fin Q → ℂ | ‖z q'‖ ^ 2 < ‖z q‖ ^ 2}) ∩
          (⋂ q' : Fin Q, ⋂ (_ : q < q'), {z : Fin Q → ℂ | ‖z q'‖ ^ 2 ≤ ‖z q‖ ^ 2}) := by
        ext z; simp [B]
      rw [hB_eq]
      exact MeasurableSet.inter
        (MeasurableSet.iInter fun _ ↦ MeasurableSet.iInter fun _ ↦
          measurableSet_lt (by fun_prop) (by fun_prop))
        (MeasurableSet.iInter fun _ ↦ MeasurableSet.iInter fun _ ↦
          measurableSet_le (by fun_prop) (by fun_prop))
    have hB_disj : PairwiseDisjoint (↑(Finset.univ : Finset (Fin Q))) B := by
      intro q₁ _ q₂ _ hne; dsimp [Function.onFun]; rw [Set.disjoint_left]; intro z h1 h2
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · linarith [h1.2 q₂ hlt, h2.1 q₁ hlt]
      · linarith [h1.1 q₂ hgt, h2.2 q₁ hgt]
    have hB_union : (⋃ q ∈ (Finset.univ : Finset (Fin Q)), B q) = Set.univ := by
      ext z; simp only [Set.mem_iUnion, Finset.mem_univ, exists_true_left, Set.mem_univ, iff_true]
      exact exists_first_argmax_fin fun q ↦ ‖z q‖ ^ 2
    let U : Ω → Fin Q → ℂ := fun ω q ↦ h q ω n₀
    let V : Ω → Fin Q × {n : Fin L_r // n ≠ n₀} → ℂ := fun ω p ↦ h p.1 ω p.2.1
    have hU_meas : AEMeasurable U P := AEMeasurable.of_eval fun q ↦ (hlaw q).aemeasurable.eval n₀
    have hV_meas : AEMeasurable V P :=
      AEMeasurable.of_eval fun p ↦ (hlaw p.1).aemeasurable.eval p.2.1
    have hind_UV : IndepFun U V P :=
      indepFun_tapZero_nlosTaps hLr hκd0 hκd1 hκr0 hκr1 hρd hρr hindep hlaw
    let tail : Fin Q → (Fin Q × {n : Fin L_r // n ≠ n₀} → ℂ) → ℝ := fun q v ↦
      ∑ n : {n : Fin L_r // n ≠ n₀}, ‖v (q, n)‖ ^ 2
    have htail_eq : ∀ (q : Fin Q) (ω : Ω),
        tail q (V ω) = ∑ n ∈ Finset.univ.erase n₀, ‖h q ω n‖ ^ 2 := fun q ω ↦
      (Finset.sum_subtype (Finset.univ.erase n₀)
        (fun n ↦ by simp only [Finset.mem_erase, Finset.mem_univ, and_true])
        (fun n ↦ ‖h q ω n‖ ^ 2)).symm
    have hpt_le : ∀ ω : Ω,
        ProbabilityTheory.finFamilyMax (fun q ω' ↦ ‖h q ω' n₀‖ ^ 2) ω +
          ∑ q : Fin Q, (B q).indicator (1 : (Fin Q → ℂ) → ℝ) (U ω) * tail q (V ω) ≤
        ProbabilityTheory.finFamilyMax (fun q ω' ↦ ∑ n : Fin L_r, ‖h q ω' n‖ ^ 2) ω := by
      intro ω; obtain ⟨q, hq⟩ := exists_first_argmax_fin fun q' ↦ ‖U ω q'‖ ^ 2
      have hmax0 :
          ProbabilityTheory.finFamilyMax (fun q' ω' ↦ ‖h q' ω' n₀‖ ^ 2) ω = ‖h q ω n₀‖ ^ 2 := by
        refine le_antisymm ?_ (ProbabilityTheory.le_finFamilyMax (fun q' ω' ↦ ‖h q' ω' n₀‖ ^ 2) ω q)
        rw [ProbabilityTheory.finFamilyMax_le_iff]; intro q'
        rcases lt_trichotomy q' q with hlt | rfl | hgt
        · exact (hq.1 q' hlt).le
        · exact le_rfl
        · exact hq.2 q' hgt
      have hsum_tail :
          (∑ q' : Fin Q, (B q').indicator (1 : (Fin Q → ℂ) → ℝ) (U ω) * tail q' (V ω)) =
            ∑ n ∈ Finset.univ.erase n₀, ‖h q ω n‖ ^ 2 := by
        rw [Finset.sum_eq_single q]
        · rw [Set.indicator_of_mem hq, Pi.one_apply, one_mul, htail_eq q ω]
        · intro q' _ hne
          rw [Set.indicator_of_notMem (Set.disjoint_left.mp
            (hB_disj (Finset.mem_univ q) (Finset.mem_univ q') hne.symm) hq), zero_mul]
        · intro hq_univ; exact absurd (Finset.mem_univ q) hq_univ
      rw [hmax0, hsum_tail,
        Finset.add_sum_erase Finset.univ (fun n ↦ ‖h q ω n‖ ^ 2) (Finset.mem_univ n₀)]
      exact ProbabilityTheory.le_finFamilyMax (fun q' ω' ↦ ∑ n : Fin L_r, ‖h q' ω' n‖ ^ 2) ω q
    have hmeas_ind : ∀ q : Fin Q, Measurable ((B q).indicator (1 : (Fin Q → ℂ) → ℝ)) := fun q ↦
      measurable_const.indicator (hB_meas q)
    have hmeas_tail : ∀ q : Fin Q, Measurable (tail q) := fun q ↦ by dsimp [tail]; fun_prop
    have hind_term : ∀ q : Fin Q,
        Integrable (fun ω ↦ (B q).indicator (1 : (Fin Q → ℂ) → ℝ) (U ω) * tail q (V ω)) P :=
      fun q ↦ (hind_UV.comp (hmeas_ind q) (hmeas_tail q)).integrable_mul
        (Integrable.of_bound ((hmeas_ind q).comp_aemeasurable hU_meas).aestronglyMeasurable
          1 (.of_forall fun ω ↦ by by_cases hmem : U ω ∈ B q <;> simp [hmem]))
        ((integrable_finsetSum (Finset.univ.erase n₀) fun n _ ↦ hint_tap q n).congr
          (.of_forall fun ω ↦ (htail_eq q ω).symm))
    have hint_tail_sum : Integrable
        (fun ω ↦ ∑ q : Fin Q, (B q).indicator (1 : (Fin Q → ℂ) → ℝ) (U ω) * tail q (V ω)) P :=
      integrable_finsetSum Finset.univ fun q _ ↦ hind_term q
    have hint_lhs : Integrable (fun ω ↦
        ProbabilityTheory.finFamilyMax (fun q ω' ↦ ‖h q ω' n₀‖ ^ 2) ω +
          ∑ q : Fin Q, (B q).indicator (1 : (Fin Q → ℂ) → ℝ) (U ω) * tail q (V ω)) P :=
      (hint_max_tap n₀).add hint_tail_sum
    have hint_le := integral_mono hint_lhs hint_total hpt_le
    rw [integral_add (hint_max_tap n₀) hint_tail_sum,
      integral_finsetSum Finset.univ fun q _ ↦ hind_term q] at hint_le
    have hterm_val : ∀ q : Fin Q,
        (∫ ω, (B q).indicator (1 : (Fin Q → ℂ) → ℝ) (U ω) * tail q (V ω) ∂P) =
          (P.map U).real (B q) * ((1 - κ_d) * ρ_dSq + (M : ℝ) * (1 - κ_r) * ρ_rSq) := by
      intro q
      rw [hind_UV.integral_fun_comp_mul_comp hU_meas hV_meas
        (hmeas_ind q).aestronglyMeasurable (hmeas_tail q).aestronglyMeasurable]
      have hfirst : (∫ ω, (B q).indicator (1 : (Fin Q → ℂ) → ℝ) (U ω) ∂P) =
          (P.map U).real (B q) := by
        rw [← integral_map hU_meas (hmeas_ind q).aestronglyMeasurable,
          integral_indicator_one (hB_meas q)]
      have hsecond : (∫ ω, tail q (V ω) ∂P) =
          (1 - κ_d) * ρ_dSq + (M : ℝ) * (1 - κ_r) * ρ_rSq := by
        rw [integral_congr_ae (.of_forall (htail_eq q)),
          integral_finsetSum (Finset.univ.erase n₀) fun n _ ↦ hint_tap q n]
        exact integral_nlos_taps_eq hLr hκd0 hκd1 hκr0 hκr1 hρd hρr (hlaw q)
      rw [hfirst, hsecond]
    simp_rw [hterm_val, ← Finset.sum_mul] at hint_le
    have _ : IsProbabilityMeasure (P.map U) :=
      (Measure.isProbabilityMeasure_map_iff hU_meas).mpr inferInstance
    have hsum_prob : (∑ q : Fin Q, (P.map U).real (B q)) = 1 := by
      rw [← measureReal_biUnion_finset hB_disj fun q _ ↦ hB_meas q, hB_union, probReal_univ]
    have htap0 : (∫ ω, ProbabilityTheory.finFamilyMax (fun q ω' ↦ ‖h q ω' n₀‖ ^ 2) ω ∂P) =
        (κ_d * ρ_dSq + (M : ℝ) * κ_r * ρ_rSq) * (harmonic Q : ℝ) :=
      integral_finFamilyMax_tapZero_eq hLr hκd0 hκd1 hκr0 hκr1 hρd hρr hindep hlaw
    rw [hsum_prob, one_mul, htap0] at hint_le
    linarith
  · have hpt_le : ∀ ω : Ω,
        ProbabilityTheory.finFamilyMax (fun q ω' ↦ ∑ n : Fin L_r, ‖h q ω' n‖ ^ 2) ω ≤
          ∑ n : Fin L_r, ProbabilityTheory.finFamilyMax (fun q ω' ↦ ‖h q ω' n‖ ^ 2) ω := fun ω ↦ by
      rw [ProbabilityTheory.finFamilyMax_le_iff]; intro q
      exact Finset.sum_le_sum fun n _ ↦
        ProbabilityTheory.le_finFamilyMax (fun q' ω' ↦ ‖h q' ω' n‖ ^ 2) ω q
    have hint_le := integral_mono hint_total
      (integrable_finsetSum Finset.univ fun n _ ↦ hint_max_tap n) hpt_le
    rw [integral_finsetSum Finset.univ fun n _ ↦ hint_max_tap n] at hint_le
    simp_rw [integral_finFamilyMax_tap_eq hC hindep hlaw] at hint_le
    rw [← Finset.sum_mul] at hint_le
    have htrace : (∑ n : Fin L_r, (C n n).re) = ρ_dSq + (M : ℝ) * ρ_rSq := by
      rw [← Finset.add_sum_erase Finset.univ (fun n ↦ (C n n).re) (Finset.mem_univ n₀),
        ricianCovMatrix_diag_re_zero M (Nat.zero_lt_of_lt hLr) κ_d κ_r ρ_dSq ρ_rSq,
        losTapVariance_apply, sum_nlos_diag_re M hLr κ_d κ_r ρ_dSq ρ_rSq]
      ring
    rwa [htrace] at hint_le

/-- Exact non-asymptotic expectation of the maximum composite channel energy in the pure-LoS regime.
-/
theorem integral_finFamilyMax_norm_sq_pureLos {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {M L_r Q : ℕ} (hLr : 1 < L_r) [NeZero Q] {ρ_dSq ρ_rSq : ℝ}
    (hρd : 0 ≤ ρ_dSq) (hρr : 0 ≤ ρ_rSq) {h : Fin Q → Ω → Fin L_r → ℂ} (hindep : iIndepFun h P)
    (hlaw : ∀ q, HasLaw (h q) (TauCeti.Probability.properComplexGaussianMeasure 0
      (ricianCovMatrix M L_r 1 1 ρ_dSq ρ_rSq)) P) :
    ∫ ω, ProbabilityTheory.finFamilyMax (fun q ω' ↦ ∑ n : Fin L_r, ‖h q ω' n‖ ^ 2) ω ∂P =
      (ρ_dSq + (M : ℝ) * ρ_rSq) * (harmonic Q : ℝ) := by
  have hs := integral_finFamilyMax_norm_sq_sandwich hLr zero_le_one le_rfl zero_le_one le_rfl
    hρd hρr hindep hlaw
  have h1 : (1 * ρ_dSq + (M : ℝ) * 1 * ρ_rSq) * (harmonic Q : ℝ) +
      (1 - 1) * ρ_dSq + (M : ℝ) * (1 - 1) * ρ_rSq =
      (ρ_dSq + (M : ℝ) * ρ_rSq) * (harmonic Q : ℝ) := by ring
  rw [h1] at hs; exact le_antisymm hs.2 hs.1

end MultivariateCLTAndRicianModel

/-! ### 2. Repaired Proposition 1 Asymptotics and Fig. 3(a) Rate Upper Bound -/

section PropositionOneAndAsymptoticRate

/-- Finite-$Q$ harmonic expected maximum channel energy formula
$(\kappa_d \rho_d^2 + M \kappa_r \rho_r^2) H_Q + (1 - \kappa_d)\rho_d^2 + M(1 - \kappa_r)\rho_r^2$.
-/
noncomputable def propOneHarmonicFormula (M Q : ℕ) (κ_d κ_r ρ_dSq ρ_rSq : ℝ) : ℝ :=
  (κ_d * ρ_dSq + (M : ℝ) * κ_r * ρ_rSq) * (harmonic Q : ℝ) +
    (1 - κ_d) * ρ_dSq + (M : ℝ) * (1 - κ_r) * ρ_rSq

/-- Definitional formula for `propOneHarmonicFormula`. -/
theorem propOneHarmonicFormula_def (M Q : ℕ) (κ_d κ_r ρ_dSq ρ_rSq : ℝ) :
    propOneHarmonicFormula M Q κ_d κ_r ρ_dSq ρ_rSq =
      (κ_d * ρ_dSq + (M : ℝ) * κ_r * ρ_rSq) * (harmonic Q : ℝ) +
        (1 - κ_d) * ρ_dSq + (M : ℝ) * (1 - κ_r) * ρ_rSq := rfl

/-- Evaluation lemma for `propOneHarmonicFormula`. -/
@[simp, grind =]
theorem propOneHarmonicFormula_apply (M Q : ℕ) (κ_d κ_r ρ_dSq ρ_rSq : ℝ) :
    propOneHarmonicFormula M Q κ_d κ_r ρ_dSq ρ_rSq =
      (κ_d * ρ_dSq + (M : ℝ) * κ_r * ρ_rSq) * (harmonic Q : ℝ) +
        (1 - κ_d) * ρ_dSq + (M : ℝ) * (1 - κ_r) * ρ_rSq := rfl

/-- Logarithmic expected maximum channel energy approximation
$(\kappa_d \rho_d^2 + M \kappa_r \rho_r^2) (\log Q + \gamma_{\mathrm{EM}}) +
(1 - \kappa_d)\rho_d^2 + M(1 - \kappa_r)\rho_r^2$. -/
noncomputable def propOneLogFormula (M Q : ℕ) (κ_d κ_r ρ_dSq ρ_rSq : ℝ) : ℝ :=
  (κ_d * ρ_dSq + (M : ℝ) * κ_r * ρ_rSq) * (Real.log Q + Real.eulerMascheroniConstant) +
    (1 - κ_d) * ρ_dSq + (M : ℝ) * (1 - κ_r) * ρ_rSq

/-- Definitional formula for `propOneLogFormula`. -/
theorem propOneLogFormula_def (M Q : ℕ) (κ_d κ_r ρ_dSq ρ_rSq : ℝ) :
    propOneLogFormula M Q κ_d κ_r ρ_dSq ρ_rSq =
      (κ_d * ρ_dSq + (M : ℝ) * κ_r * ρ_rSq) * (Real.log Q + Real.eulerMascheroniConstant) +
        (1 - κ_d) * ρ_dSq + (M : ℝ) * (1 - κ_r) * ρ_rSq := rfl

/-- Evaluation lemma for `propOneLogFormula`. -/
@[simp, grind =]
theorem propOneLogFormula_apply (M Q : ℕ) (κ_d κ_r ρ_dSq ρ_rSq : ℝ) :
    propOneLogFormula M Q κ_d κ_r ρ_dSq ρ_rSq =
      (κ_d * ρ_dSq + (M : ℝ) * κ_r * ρ_rSq) * (Real.log Q + Real.eulerMascheroniConstant) +
        (1 - κ_d) * ρ_dSq + (M : ℝ) * (1 - κ_r) * ρ_rSq := rfl

/-- Strict finite-$Q$ gap `propOneLogFormula < propOneHarmonicFormula` for all `Q ≥ 1`. -/
theorem propOneLogFormula_lt_propOneHarmonicFormula {M Q : ℕ} (hQ : 1 ≤ Q)
    {κ_d κ_r ρ_dSq ρ_rSq : ℝ} (hlos : 0 < κ_d * ρ_dSq + (M : ℝ) * κ_r * ρ_rSq) :
    propOneLogFormula M Q κ_d κ_r ρ_dSq ρ_rSq <
      propOneHarmonicFormula M Q κ_d κ_r ρ_dSq ρ_rSq := by
  rw [propOneLogFormula_apply, propOneHarmonicFormula_apply]
  have hlt := ProbabilityTheory.lt_const_mul_harmonic_log_eulerMascheroni hQ (inv_pos.mpr hlos)
  rw [inv_inv] at hlt; linarith

/-- Vanishing difference `propOneHarmonicFormula - propOneLogFormula → 0` as `Q → ∞`. -/
theorem tendsto_propOneHarmonicFormula_sub_log_atTop (M : ℕ) (κ_d κ_r ρ_dSq ρ_rSq : ℝ) :
    Tendsto (fun Q : ℕ ↦ propOneHarmonicFormula M Q κ_d κ_r ρ_dSq ρ_rSq -
      propOneLogFormula M Q κ_d κ_r ρ_dSq ρ_rSq) atTop (𝓝 0) := by
  have heq : (fun Q : ℕ ↦ propOneHarmonicFormula M Q κ_d κ_r ρ_dSq ρ_rSq -
      propOneLogFormula M Q κ_d κ_r ρ_dSq ρ_rSq) =
      fun Q : ℕ ↦ (κ_d * ρ_dSq + (M : ℝ) * κ_r * ρ_rSq) *
        ((harmonic Q : ℝ) - (Real.log Q + Real.eulerMascheroniConstant)) := by
    ext Q; rw [propOneHarmonicFormula_apply, propOneLogFormula_apply]; ring
  rw [heq]
  simpa using (tendsto_const_nhds (x := κ_d * ρ_dSq + (M : ℝ) * κ_r * ρ_rSq)).mul
    ProbabilityTheory.tendsto_harmonic_sub_log_eulerMascheroni

/-- Relative asymptotic equivalence `propOneHarmonicFormula / propOneLogFormula → 1` as `Q → ∞`.
-/
theorem tendsto_propOneHarmonicFormula_div_log_atTop (M : ℕ) {κ_d κ_r ρ_dSq ρ_rSq : ℝ}
    (hlos : 0 < κ_d * ρ_dSq + (M : ℝ) * κ_r * ρ_rSq) :
    Tendsto (fun Q : ℕ ↦ propOneHarmonicFormula M Q κ_d κ_r ρ_dSq ρ_rSq /
      propOneLogFormula M Q κ_d κ_r ρ_dSq ρ_rSq) atTop (𝓝 1) := by
  let A : ℝ := κ_d * ρ_dSq + (M : ℝ) * κ_r * ρ_rSq
  let B : ℝ := (1 - κ_d) * ρ_dSq + (M : ℝ) * (1 - κ_r) * ρ_rSq
  have hden_top : Tendsto (fun Q : ℕ ↦ propOneLogFormula M Q κ_d κ_r ρ_dSq ρ_rSq) atTop atTop := by
    have hlog : Tendsto (fun Q : ℕ ↦ Real.log Q + Real.eulerMascheroniConstant) atTop atTop :=
      tendsto_atTop_add_const_right _ Real.eulerMascheroniConstant
        (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
    refine (tendsto_atTop_add_const_right _ B (hlog.const_mul_atTop hlos)).congr fun Q ↦ ?_
    rw [propOneLogFormula_apply]; dsimp [A, B]; ring
  have hrem :=
    (tendsto_propOneHarmonicFormula_sub_log_atTop M κ_d κ_r ρ_dSq ρ_rSq).div_atTop hden_top
  have hlim : Tendsto (fun Q : ℕ ↦ 1 + (propOneHarmonicFormula M Q κ_d κ_r ρ_dSq ρ_rSq -
      propOneLogFormula M Q κ_d κ_r ρ_dSq ρ_rSq) /
      propOneLogFormula M Q κ_d κ_r ρ_dSq ρ_rSq) atTop (𝓝 (1 + 0)) := tendsto_const_nhds.add hrem
  rw [add_zero] at hlim
  refine hlim.congr' ?_
  filter_upwards [hden_top.eventually (eventually_gt_atTop 0)] with Q hQ
  field_simp [hQ.ne']; ring

private lemma propOneLogFormula_nonneg (M : ℕ) {Q : ℕ} (hQ : 1 ≤ Q) {κ_d κ_r ρ_dSq ρ_rSq : ℝ}
    (hκd0 : 0 ≤ κ_d) (hκd1 : κ_d ≤ 1) (hκr0 : 0 ≤ κ_r) (hκr1 : κ_r ≤ 1)
    (hρd : 0 ≤ ρ_dSq) (hρr : 0 ≤ ρ_rSq) :
    0 ≤ propOneLogFormula M Q κ_d κ_r ρ_dSq ρ_rSq := by
  rw [propOneLogFormula_apply]
  have hlog : 0 ≤ Real.log Q + Real.eulerMascheroniConstant := by
    have h1 : 0 ≤ Real.log Q := Real.log_nonneg (by exact_mod_cast hQ)
    linarith [Real.one_half_lt_eulerMascheroniConstant]
  have h1d : 0 ≤ 1 - κ_d := sub_nonneg.mpr hκd1
  have h1r : 0 ≤ 1 - κ_r := sub_nonneg.mpr hκr1
  positivity

/-- Fixed-$Q$ asymptotic ratio convergence of the expected maximum composite channel energy to
`propOneHarmonicFormula` when `κ_r M → 1` (`0 ≤ κ_r M ≤ 1`) and `M → atTop` for any fixed
`Q ≥ 1`. -/
theorem tendsto_propOne_harmonicDiv_atTop
    {Ω : ℕ → Type*} [∀ M, MeasurableSpace (Ω M)]
    {P : (M : ℕ) → Measure (Ω M)} [∀ M, IsProbabilityMeasure (P M)]
    {L_r Q : ℕ} (hLr : 1 < L_r) [NeZero Q] {κ_d ρ_dSq ρ_rSq : ℝ} (hκd0 : 0 ≤ κ_d)
    (hκd1 : κ_d ≤ 1) (hρd : 0 ≤ ρ_dSq) (hρr : 0 < ρ_rSq) {κ_r : ℕ → ℝ} (hκr0 : ∀ M, 0 ≤ κ_r M)
    (hκr1 : ∀ M, κ_r M ≤ 1) (hκr_lim : Tendsto κ_r atTop (𝓝 1))
    {h : (M : ℕ) → Fin Q → Ω M → Fin L_r → ℂ} (hindep : ∀ M, iIndepFun (h M) (P M))
    (hlaw : ∀ M, ∀ q : Fin Q, HasLaw (h M q)
      (TauCeti.Probability.properComplexGaussianMeasure 0
        (ricianCovMatrix M L_r κ_d (κ_r M) ρ_dSq ρ_rSq)) (P M)) :
    Tendsto (fun M : ℕ ↦ (∫ ω, ProbabilityTheory.finFamilyMax
        (fun q ω' ↦ ∑ n : Fin L_r, ‖h M q ω' n‖ ^ 2) ω ∂P M) /
        propOneHarmonicFormula M Q κ_d (κ_r M) ρ_dSq ρ_rSq) atTop (𝓝 1) := by
  have hQ : 1 ≤ Q := Nat.pos_of_ne_zero (NeZero.ne Q)
  have hH_pos : (0 : ℝ) < (harmonic Q : ℝ) := by
    have hlt := ProbabilityTheory.lt_const_mul_harmonic_log_eulerMascheroni hQ one_pos
    simp only [inv_one, one_mul] at hlt
    have hlog_nn : 0 ≤ Real.log Q := Real.log_nonneg (by exact_mod_cast hQ)
    linarith [Real.one_half_lt_eulerMascheroniConstant]
  have hvar_div : Tendsto (fun M : ℕ ↦
      (ρ_dSq + (M : ℝ) * ρ_rSq) / (κ_d * ρ_dSq + (M : ℝ) * κ_r M * ρ_rSq)) atTop (𝓝 1) := by
    have hnum : Tendsto (fun M : ℕ ↦ ρ_dSq / (M : ℝ) + ρ_rSq) atTop (𝓝 (0 + ρ_rSq)) :=
      (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop).add tendsto_const_nhds
    have hden : Tendsto (fun M : ℕ ↦ κ_d * ρ_dSq / (M : ℝ) + κ_r M * ρ_rSq)
        atTop (𝓝 (0 + 1 * ρ_rSq)) :=
      (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop).add
        (hκr_lim.mul tendsto_const_nhds)
    rw [zero_add] at hnum hden; rw [one_mul] at hden
    have hdiv := hnum.div hden hρr.ne'
    rw [div_self hρr.ne'] at hdiv
    refine hdiv.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with M hM
    have hM_ne : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    simp only [Pi.div_apply]
    field_simp [hM_ne]
  have hev : ∀ᶠ M : ℕ in atTop,
      (1 : ℝ) ≤ (∫ ω, ProbabilityTheory.finFamilyMax
          (fun q ω' ↦ ∑ n : Fin L_r, ‖h M q ω' n‖ ^ 2) ω ∂P M) /
          propOneHarmonicFormula M Q κ_d (κ_r M) ρ_dSq ρ_rSq ∧
      (∫ ω, ProbabilityTheory.finFamilyMax
          (fun q ω' ↦ ∑ n : Fin L_r, ‖h M q ω' n‖ ^ 2) ω ∂P M) /
          propOneHarmonicFormula M Q κ_d (κ_r M) ρ_dSq ρ_rSq ≤
        (ρ_dSq + (M : ℝ) * ρ_rSq) / (κ_d * ρ_dSq + (M : ℝ) * κ_r M * ρ_rSq) := by
    filter_upwards [eventually_ge_atTop 1, hκr_lim.eventually (Ioi_mem_nhds zero_lt_one)]
      with M hM hκpos
    have hs := integral_finFamilyMax_norm_sq_sandwich hLr hκd0 hκd1 (hκr0 M) (hκr1 M)
      hρd hρr.le (hindep M) (hlaw M)
    have hM_pos : (0 : ℝ) < M := Nat.cast_pos.mpr hM
    have hlos : 0 < κ_d * ρ_dSq + (M : ℝ) * κ_r M * ρ_rSq := by positivity
    have h1d : 0 ≤ (1 - κ_d) * ρ_dSq := mul_nonneg (sub_nonneg.mpr hκd1) hρd
    have h2r : 0 ≤ (M : ℝ) * (1 - κ_r M) * ρ_rSq :=
      mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (sub_nonneg.mpr (hκr1 M))) hρr.le
    have hden_ge : (κ_d * ρ_dSq + (M : ℝ) * κ_r M * ρ_rSq) * (harmonic Q : ℝ) ≤
        propOneHarmonicFormula M Q κ_d (κ_r M) ρ_dSq ρ_rSq := by
      rw [propOneHarmonicFormula_apply]; linarith
    have hprod_pos : 0 < (κ_d * ρ_dSq + (M : ℝ) * κ_r M * ρ_rSq) * (harmonic Q : ℝ) :=
      mul_pos hlos hH_pos
    have hden_pos : 0 < propOneHarmonicFormula M Q κ_d (κ_r M) ρ_dSq ρ_rSq :=
      lt_of_lt_of_le hprod_pos hden_ge
    refine ⟨?_, ?_⟩
    · rw [le_div_iff₀ hden_pos, one_mul, propOneHarmonicFormula_apply]; exact hs.1
    · have hnum_nn : 0 ≤ (ρ_dSq + (M : ℝ) * ρ_rSq) * (harmonic Q : ℝ) := by positivity
      calc (∫ ω, ProbabilityTheory.finFamilyMax
            (fun q ω' ↦ ∑ n : Fin L_r, ‖h M q ω' n‖ ^ 2) ω ∂P M) /
            propOneHarmonicFormula M Q κ_d (κ_r M) ρ_dSq ρ_rSq
          ≤ ((ρ_dSq + (M : ℝ) * ρ_rSq) * (harmonic Q : ℝ)) /
              propOneHarmonicFormula M Q κ_d (κ_r M) ρ_dSq ρ_rSq :=
            div_le_div_of_nonneg_right hs.2 hden_pos.le
        _ ≤ ((ρ_dSq + (M : ℝ) * ρ_rSq) * (harmonic Q : ℝ)) /
              ((κ_d * ρ_dSq + (M : ℝ) * κ_r M * ρ_rSq) * (harmonic Q : ℝ)) :=
            div_le_div_of_nonneg_left hnum_nn hprod_pos hden_ge
        _ = (ρ_dSq + (M : ℝ) * ρ_rSq) / (κ_d * ρ_dSq + (M : ℝ) * κ_r M * ρ_rSq) :=
            mul_div_mul_right _ _ hH_pos.ne'
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hvar_div
    (hev.mono fun _ h ↦ h.1) (hev.mono fun _ h ↦ h.2)

/-- Joint asymptotic ratio convergence of the expected maximum composite channel energy to
`propOneLogFormula` when `κ_r M → 1` (`0 ≤ κ_r M ≤ 1`) and `(M, Q) → (atTop, atTop)`. -/
theorem tendsto_propOne_jointDiv_of_tendsto_atTop
    {Ω : ℕ → ℕ → Type*} [∀ M Q, MeasurableSpace (Ω M Q)]
    {P : (M Q : ℕ) → Measure (Ω M Q)} [∀ M Q, IsProbabilityMeasure (P M Q)]
    {L_r : ℕ} (hLr : 1 < L_r) {κ_d ρ_dSq ρ_rSq : ℝ} (hκd0 : 0 ≤ κ_d) (hκd1 : κ_d ≤ 1)
    (hρd : 0 ≤ ρ_dSq) (hρr : 0 < ρ_rSq) {κ_r : ℕ → ℝ} (hκr0 : ∀ M, 0 ≤ κ_r M)
    (hκr1 : ∀ M, κ_r M ≤ 1) (hκr_lim : Tendsto κ_r atTop (𝓝 1))
    {h : (M Q : ℕ) → Fin Q → Ω M Q → Fin L_r → ℂ}
    (hindep : ∀ M Q, 1 ≤ Q → iIndepFun (h M Q) (P M Q))
    (hlaw : ∀ M Q, 1 ≤ Q → ∀ q : Fin Q, HasLaw (h M Q q)
      (TauCeti.Probability.properComplexGaussianMeasure 0
        (ricianCovMatrix M L_r κ_d (κ_r M) ρ_dSq ρ_rSq)) (P M Q)) :
    Tendsto (fun p : ℕ × ℕ ↦ (∫ ω, ProbabilityTheory.finFamilyMax
        (fun q ω' ↦ ∑ n : Fin L_r, ‖h p.1 (p.2 + 1) q ω' n‖ ^ 2) ω ∂P p.1 (p.2 + 1)) /
        propOneLogFormula p.1 (p.2 + 1) κ_d (κ_r p.1) ρ_dSq ρ_rSq) (atTop ×ˢ atTop) (𝓝 1) := by
  have hharm_div : Tendsto (fun p : ℕ × ℕ ↦
      (harmonic (p.2 + 1) : ℝ) / (Real.log (p.2 + 1) + Real.eulerMascheroniConstant))
      (atTop ×ˢ atTop) (𝓝 1) := by
    have h1 := ProbabilityTheory.tendsto_const_mul_harmonic_div_log one_pos
    simp only [inv_one, one_mul] at h1
    exact ((h1.comp (tendsto_add_atTop_nat 1)).comp tendsto_snd).congr fun p ↦ by simp
  have hvar_div : Tendsto (fun p : ℕ × ℕ ↦
      (ρ_dSq + (p.1 : ℝ) * ρ_rSq) / (κ_d * ρ_dSq + (p.1 : ℝ) * κ_r p.1 * ρ_rSq))
      (atTop ×ˢ atTop) (𝓝 1) := by
    have hnum : Tendsto (fun M : ℕ ↦ ρ_dSq / (M : ℝ) + ρ_rSq) atTop (𝓝 (0 + ρ_rSq)) :=
      (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop).add tendsto_const_nhds
    have hden : Tendsto (fun M : ℕ ↦ κ_d * ρ_dSq / (M : ℝ) + κ_r M * ρ_rSq)
        atTop (𝓝 (0 + 1 * ρ_rSq)) :=
      (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop).add
        (hκr_lim.mul tendsto_const_nhds)
    rw [zero_add] at hnum hden; rw [one_mul] at hden
    have hdiv := hnum.div hden hρr.ne'
    rw [div_self hρr.ne'] at hdiv
    refine (hdiv.comp tendsto_fst).congr' ?_
    filter_upwards [tendsto_fst (eventually_ge_atTop 1)] with p hp1
    change 1 ≤ p.1 at hp1
    have hM_ne : (p.1 : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    simp only [Function.comp_apply, Pi.div_apply]; field_simp [hM_ne]
  have hupper : Tendsto (fun p : ℕ × ℕ ↦
      ((ρ_dSq + (p.1 : ℝ) * ρ_rSq) / (κ_d * ρ_dSq + (p.1 : ℝ) * κ_r p.1 * ρ_rSq)) *
        ((harmonic (p.2 + 1) : ℝ) / (Real.log (p.2 + 1) + Real.eulerMascheroniConstant)))
      (atTop ×ˢ atTop) (𝓝 1) := by simpa using hvar_div.mul hharm_div
  have hev : ∀ᶠ p : ℕ × ℕ in atTop ×ˢ atTop,
      (1 : ℝ) ≤ (∫ ω, ProbabilityTheory.finFamilyMax
          (fun q ω' ↦ ∑ n : Fin L_r, ‖h p.1 (p.2 + 1) q ω' n‖ ^ 2) ω ∂P p.1 (p.2 + 1)) /
          propOneLogFormula p.1 (p.2 + 1) κ_d (κ_r p.1) ρ_dSq ρ_rSq ∧
      (∫ ω, ProbabilityTheory.finFamilyMax
          (fun q ω' ↦ ∑ n : Fin L_r, ‖h p.1 (p.2 + 1) q ω' n‖ ^ 2) ω ∂P p.1 (p.2 + 1)) /
          propOneLogFormula p.1 (p.2 + 1) κ_d (κ_r p.1) ρ_dSq ρ_rSq ≤
        ((ρ_dSq + (p.1 : ℝ) * ρ_rSq) / (κ_d * ρ_dSq + (p.1 : ℝ) * κ_r p.1 * ρ_rSq)) *
          ((harmonic (p.2 + 1) : ℝ) / (Real.log (p.2 + 1) + Real.eulerMascheroniConstant)) := by
    filter_upwards [tendsto_fst (eventually_ge_atTop 1),
      tendsto_fst (hκr_lim.eventually (Ioi_mem_nhds zero_lt_one))] with p hp1 hκpos
    have hQ : 1 ≤ p.2 + 1 := by omega
    have hs := integral_finFamilyMax_norm_sq_sandwich hLr hκd0 hκd1 (hκr0 p.1) (hκr1 p.1)
      hρd hρr.le (hindep p.1 (p.2 + 1) hQ) (hlaw p.1 (p.2 + 1) hQ)
    have hM_pos : (0 : ℝ) < p.1 := Nat.cast_pos.mpr hp1
    have hκp : 0 < κ_r p.1 := hκpos
    have hlos : 0 < κ_d * ρ_dSq + (p.1 : ℝ) * κ_r p.1 * ρ_rSq := by positivity
    have hlog_pos : 0 < Real.log (p.2 + 1) + Real.eulerMascheroniConstant := by
      have hlog_nn : 0 ≤ Real.log (p.2 + 1) := Real.log_nonneg (by exact_mod_cast hQ)
      linarith [Real.one_half_lt_eulerMascheroniConstant]
    have h1d : 0 ≤ (1 - κ_d) * ρ_dSq := mul_nonneg (sub_nonneg.mpr hκd1) hρd
    have h2r : 0 ≤ (p.1 : ℝ) * (1 - κ_r p.1) * ρ_rSq :=
      mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (sub_nonneg.mpr (hκr1 p.1))) hρr.le
    have hden_ge : (κ_d * ρ_dSq + (p.1 : ℝ) * κ_r p.1 * ρ_rSq) *
        (Real.log (p.2 + 1) + Real.eulerMascheroniConstant) ≤
        propOneLogFormula p.1 (p.2 + 1) κ_d (κ_r p.1) ρ_dSq ρ_rSq := by
      rw [propOneLogFormula_apply]; push_cast; linarith
    have hprod_pos : 0 < (κ_d * ρ_dSq + (p.1 : ℝ) * κ_r p.1 * ρ_rSq) *
        (Real.log (p.2 + 1) + Real.eulerMascheroniConstant) := mul_pos hlos hlog_pos
    have hden_pos : 0 < propOneLogFormula p.1 (p.2 + 1) κ_d (κ_r p.1) ρ_dSq ρ_rSq :=
      lt_of_lt_of_le hprod_pos hden_ge
    have hlt := propOneLogFormula_lt_propOneHarmonicFormula (M := p.1) hQ hlos
    refine ⟨?_, ?_⟩
    · rw [le_div_iff₀ hden_pos, one_mul]
      rw [propOneHarmonicFormula_apply] at hlt; exact hlt.le.trans hs.1
    · have hh_nn : (0 : ℝ) ≤ (harmonic (p.2 + 1) : ℝ) :=
        Rat.cast_nonneg.mpr (by rw [harmonic_eq_sum_Icc]; positivity)
      have hnum_nn : 0 ≤ (ρ_dSq + (p.1 : ℝ) * ρ_rSq) * (harmonic (p.2 + 1) : ℝ) :=
        mul_nonneg (by positivity) hh_nn
      calc (∫ ω, ProbabilityTheory.finFamilyMax
            (fun q ω' ↦ ∑ n : Fin L_r, ‖h p.1 (p.2 + 1) q ω' n‖ ^ 2) ω ∂P p.1 (p.2 + 1)) /
            propOneLogFormula p.1 (p.2 + 1) κ_d (κ_r p.1) ρ_dSq ρ_rSq
          ≤ ((ρ_dSq + (p.1 : ℝ) * ρ_rSq) * (harmonic (p.2 + 1) : ℝ)) /
              propOneLogFormula p.1 (p.2 + 1) κ_d (κ_r p.1) ρ_dSq ρ_rSq :=
            div_le_div_of_nonneg_right hs.2 hden_pos.le
        _ ≤ ((ρ_dSq + (p.1 : ℝ) * ρ_rSq) * (harmonic (p.2 + 1) : ℝ)) /
              ((κ_d * ρ_dSq + (p.1 : ℝ) * κ_r p.1 * ρ_rSq) *
                (Real.log (p.2 + 1) + Real.eulerMascheroniConstant)) :=
            div_le_div_of_nonneg_left hnum_nn hprod_pos hden_ge
        _ = ((ρ_dSq + (p.1 : ℝ) * ρ_rSq) / (κ_d * ρ_dSq + (p.1 : ℝ) * κ_r p.1 * ρ_rSq)) *
              ((harmonic (p.2 + 1) : ℝ) / (Real.log (p.2 + 1) + Real.eulerMascheroniConstant)) := by
            rw [div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv, mul_inv]; ring
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper
    (hev.mono fun _ h ↦ h.1) (hev.mono fun _ h ↦ h.2)

/-- Joint `(M, Q) → (atTop, atTop)` ratio convergence of expected maximum composite channel energy
to `propOneLogFormula` in the pure-LoS reflected regime `κ_r = 1`. -/
theorem tendsto_propOne_jointDiv_atTop
    {Ω : ℕ → ℕ → Type*} [∀ M Q, MeasurableSpace (Ω M Q)]
    {P : (M Q : ℕ) → Measure (Ω M Q)} [∀ M Q, IsProbabilityMeasure (P M Q)]
    {L_r : ℕ} (hLr : 1 < L_r) {κ_d ρ_dSq ρ_rSq : ℝ} (hκd0 : 0 ≤ κ_d) (hκd1 : κ_d ≤ 1)
    (hρd : 0 ≤ ρ_dSq) (hρr : 0 < ρ_rSq) {h : (M Q : ℕ) → Fin Q → Ω M Q → Fin L_r → ℂ}
    (hindep : ∀ M Q, 1 ≤ Q → iIndepFun (h M Q) (P M Q))
    (hlaw : ∀ M Q, 1 ≤ Q → ∀ q : Fin Q, HasLaw (h M Q q)
      (TauCeti.Probability.properComplexGaussianMeasure 0
        (ricianCovMatrix M L_r κ_d 1 ρ_dSq ρ_rSq)) (P M Q)) :
    Tendsto (fun p : ℕ × ℕ ↦ (∫ ω, ProbabilityTheory.finFamilyMax
        (fun q ω' ↦ ∑ n : Fin L_r, ‖h p.1 (p.2 + 1) q ω' n‖ ^ 2) ω ∂P p.1 (p.2 + 1)) /
        propOneLogFormula p.1 (p.2 + 1) κ_d 1 ρ_dSq ρ_rSq) (atTop ×ˢ atTop) (𝓝 1) :=
  tendsto_propOne_jointDiv_of_tendsto_atTop hLr hκd0 hκd1 hρd hρr
    (fun _ ↦ zero_le_one) (fun _ ↦ le_rfl) tendsto_const_nhds hindep hlaw

/-- Asymptotic ergodic achievable rate upper bound obtained by substituting `propOneLogFormula`
into the Jensen bound. -/
noncomputable def asympRateUpperBound (N N_CP M Q : ℕ) (σwSq P_DL κ_d κ_r ρ_dSq ρ_rSq : ℝ) : ℝ :=
  ((N : ℝ) / ((N + N_CP : ℕ) : ℝ)) *
    Real.logb 2 (1 + (P_DL / ((N : ℝ) * σwSq)) * propOneLogFormula M Q κ_d κ_r ρ_dSq ρ_rSq)

/-- Definitional formula for `asympRateUpperBound`. -/
theorem asympRateUpperBound_def (N N_CP M Q : ℕ) (σwSq P_DL κ_d κ_r ρ_dSq ρ_rSq : ℝ) :
    asympRateUpperBound N N_CP M Q σwSq P_DL κ_d κ_r ρ_dSq ρ_rSq =
      ((N : ℝ) / ((N + N_CP : ℕ) : ℝ)) * Real.logb 2
        (1 + (P_DL / ((N : ℝ) * σwSq)) * propOneLogFormula M Q κ_d κ_r ρ_dSq ρ_rSq) := rfl

/-- Evaluation lemma for `asympRateUpperBound`. -/
@[simp, grind =]
theorem asympRateUpperBound_apply (N N_CP M Q : ℕ) (σwSq P_DL κ_d κ_r ρ_dSq ρ_rSq : ℝ) :
    asympRateUpperBound N N_CP M Q σwSq P_DL κ_d κ_r ρ_dSq ρ_rSq =
      ((N : ℝ) / ((N + N_CP : ℕ) : ℝ)) * Real.logb 2
        (1 + (P_DL / ((N : ℝ) * σwSq)) * propOneLogFormula M Q κ_d κ_r ρ_dSq ρ_rSq) := rfl

/-- Nonnegativity of `asympRateUpperBound` for `1 ≤ Q`. -/
theorem asympRateUpperBound_nonneg (N N_CP M : ℕ) {Q : ℕ} (hQ : 1 ≤ Q)
    {σwSq P_DL κ_d κ_r ρ_dSq ρ_rSq : ℝ} (hσ : 0 ≤ σwSq) (hP : 0 ≤ P_DL) (hκd0 : 0 ≤ κ_d)
    (hκd1 : κ_d ≤ 1) (hκr0 : 0 ≤ κ_r) (hκr1 : κ_r ≤ 1) (hρd : 0 ≤ ρ_dSq) (hρr : 0 ≤ ρ_rSq) :
    0 ≤ asympRateUpperBound N N_CP M Q σwSq P_DL κ_d κ_r ρ_dSq ρ_rSq := by
  rw [asympRateUpperBound_apply]
  refine mul_nonneg (by positivity) (Real.logb_nonneg one_lt_two ?_)
  have hprop := propOneLogFormula_nonneg M hQ hκd0 hκd1 hκr0 hκr1 hρd hρr
  exact le_add_of_nonneg_right (mul_nonneg (by positivity) hprop)

/-- Monotonicity of `asympRateUpperBound` in the number of RIS elements `M₁ ≤ M₂`. -/
theorem asympRateUpperBound_mono_M (N N_CP : ℕ) {M₁ M₂ Q : ℕ} (hM : M₁ ≤ M₂) (hQ : 1 ≤ Q)
    {σwSq P_DL κ_d κ_r ρ_dSq ρ_rSq : ℝ} (hσ : 0 < σwSq) (hP : 0 ≤ P_DL) (hκd0 : 0 ≤ κ_d)
    (hκd1 : κ_d ≤ 1) (hκr0 : 0 ≤ κ_r) (hκr1 : κ_r ≤ 1) (hρd : 0 ≤ ρ_dSq) (hρr : 0 ≤ ρ_rSq) :
    asympRateUpperBound N N_CP M₁ Q σwSq P_DL κ_d κ_r ρ_dSq ρ_rSq ≤
      asympRateUpperBound N N_CP M₂ Q σwSq P_DL κ_d κ_r ρ_dSq ρ_rSq := by
  rw [asympRateUpperBound_apply, asympRateUpperBound_apply]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have hp1 := propOneLogFormula_nonneg M₁ hQ hκd0 hκd1 hκr0 hκr1 hρd hρr
  have ha : 0 ≤ P_DL / ((N : ℝ) * σwSq) := by positivity
  refine Real.logb_le_logb_of_le one_lt_two (by positivity) (add_le_add_right ?_ 1)
  refine mul_le_mul_of_nonneg_left ?_ ha
  rw [propOneLogFormula_apply, propOneLogFormula_apply]
  have hlog : 0 ≤ Real.log Q + Real.eulerMascheroniConstant := by
    have h1 : 0 ≤ Real.log Q := Real.log_nonneg (by exact_mod_cast hQ)
    linarith [Real.one_half_lt_eulerMascheroniConstant]
  have hcoeff : 0 ≤ κ_r * ρ_rSq * (Real.log Q + Real.eulerMascheroniConstant) +
      (1 - κ_r) * ρ_rSq := by
    have h1r : 0 ≤ 1 - κ_r := sub_nonneg.mpr hκr1; positivity
  have hmul := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hM) hcoeff
  linarith

/-- Monotonicity of `asympRateUpperBound` in the number of training slots `1 ≤ Q₁ ≤ Q₂`. -/
theorem asympRateUpperBound_mono_Q (N N_CP M : ℕ) {Q₁ Q₂ : ℕ} (hQ₁ : 1 ≤ Q₁) (hQ : Q₁ ≤ Q₂)
    {σwSq P_DL κ_d κ_r ρ_dSq ρ_rSq : ℝ} (hσ : 0 < σwSq) (hP : 0 ≤ P_DL) (hκd0 : 0 ≤ κ_d)
    (hκd1 : κ_d ≤ 1) (hκr0 : 0 ≤ κ_r) (hκr1 : κ_r ≤ 1) (hρd : 0 ≤ ρ_dSq) (hρr : 0 ≤ ρ_rSq) :
    asympRateUpperBound N N_CP M Q₁ σwSq P_DL κ_d κ_r ρ_dSq ρ_rSq ≤
      asympRateUpperBound N N_CP M Q₂ σwSq P_DL κ_d κ_r ρ_dSq ρ_rSq := by
  rw [asympRateUpperBound_apply, asympRateUpperBound_apply]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have hp1 := propOneLogFormula_nonneg M hQ₁ hκd0 hκd1 hκr0 hκr1 hρd hρr
  have ha : 0 ≤ P_DL / ((N : ℝ) * σwSq) := by positivity
  refine Real.logb_le_logb_of_le one_lt_two (by positivity) (add_le_add_right ?_ 1)
  refine mul_le_mul_of_nonneg_left ?_ ha
  rw [propOneLogFormula_apply, propOneLogFormula_apply]
  have hlog : Real.log Q₁ ≤ Real.log Q₂ :=
    Real.log_le_log (Nat.cast_pos.mpr hQ₁) (Nat.cast_le.mpr hQ)
  have hlos : 0 ≤ κ_d * ρ_dSq + (M : ℝ) * κ_r * ρ_rSq := by positivity
  have hmul := mul_le_mul_of_nonneg_left (add_le_add_left hlog Real.eulerMascheroniConstant) hlos
  linarith

/-- Non-asymptotic harmonic rate upper bound using `propOneHarmonicFormula`. -/
noncomputable def harmonicRateUpperBound (N N_CP M Q : ℕ)
    (σwSq P_DL κ_d κ_r ρ_dSq ρ_rSq : ℝ) : ℝ :=
  ((N : ℝ) / ((N + N_CP : ℕ) : ℝ)) *
    Real.logb 2 (1 + (P_DL / ((N : ℝ) * σwSq)) * propOneHarmonicFormula M Q κ_d κ_r ρ_dSq ρ_rSq)

/-- Definitional formula for `harmonicRateUpperBound`. -/
theorem harmonicRateUpperBound_def (N N_CP M Q : ℕ) (σwSq P_DL κ_d κ_r ρ_dSq ρ_rSq : ℝ) :
    harmonicRateUpperBound N N_CP M Q σwSq P_DL κ_d κ_r ρ_dSq ρ_rSq =
      ((N : ℝ) / ((N + N_CP : ℕ) : ℝ)) * Real.logb 2
        (1 + (P_DL / ((N : ℝ) * σwSq)) * propOneHarmonicFormula M Q κ_d κ_r ρ_dSq ρ_rSq) := rfl

/-- Evaluation lemma for `harmonicRateUpperBound`. -/
@[simp, grind =]
theorem harmonicRateUpperBound_apply (N N_CP M Q : ℕ) (σwSq P_DL κ_d κ_r ρ_dSq ρ_rSq : ℝ) :
    harmonicRateUpperBound N N_CP M Q σwSq P_DL κ_d κ_r ρ_dSq ρ_rSq =
      ((N : ℝ) / ((N + N_CP : ℕ) : ℝ)) * Real.logb 2
        (1 + (P_DL / ((N : ℝ) * σwSq)) * propOneHarmonicFormula M Q κ_d κ_r ρ_dSq ρ_rSq) := rfl

/-- Strict finite-$Q$ gap `asympRateUpperBound < harmonicRateUpperBound` for all `1 ≤ Q`. -/
theorem asympRateUpperBound_lt_harmonicRateUpperBound {N : ℕ} (hN : 0 < N) (N_CP M : ℕ)
    {Q : ℕ} (hQ : 1 ≤ Q) {σwSq P_DL κ_d κ_r ρ_dSq ρ_rSq : ℝ} (hσ : 0 < σwSq) (hP : 0 < P_DL)
    (hκd0 : 0 ≤ κ_d) (hκd1 : κ_d ≤ 1) (hκr0 : 0 ≤ κ_r) (hκr1 : κ_r ≤ 1)
    (hρd : 0 ≤ ρ_dSq) (hρr : 0 ≤ ρ_rSq) (hlos : 0 < κ_d * ρ_dSq + (M : ℝ) * κ_r * ρ_rSq) :
    asympRateUpperBound N N_CP M Q σwSq P_DL κ_d κ_r ρ_dSq ρ_rSq <
      harmonicRateUpperBound N N_CP M Q σwSq P_DL κ_d κ_r ρ_dSq ρ_rSq := by
  rw [asympRateUpperBound_apply, harmonicRateUpperBound_apply]
  have hc_pos : (0 : ℝ) < (N : ℝ) / ((N + N_CP : ℕ) : ℝ) := by positivity
  have ha_pos : 0 < P_DL / ((N : ℝ) * σwSq) := by positivity
  have hp1 := propOneLogFormula_nonneg M hQ hκd0 hκd1 hκr0 hκr1 hρd hρr
  have hlt := propOneLogFormula_lt_propOneHarmonicFormula (M := M) hQ hlos
  refine mul_lt_mul_of_pos_left ?_ hc_pos
  refine Real.logb_lt_logb one_lt_two (by positivity) (add_lt_add_right ?_ 1)
  exact mul_lt_mul_of_pos_left hlt ha_pos

/-- Vanishing gap `harmonicRateUpperBound - asympRateUpperBound → 0` as `Q → ∞`. -/
theorem tendsto_harmonicRateUpperBound_sub_asympRateUpperBound (N N_CP M : ℕ)
    {σwSq P_DL κ_d κ_r ρ_dSq ρ_rSq : ℝ} (hσ : 0 < σwSq) (hP : 0 ≤ P_DL) (hκd0 : 0 ≤ κ_d)
    (hκd1 : κ_d ≤ 1) (hκr0 : 0 ≤ κ_r) (hκr1 : κ_r ≤ 1) (hρd : 0 ≤ ρ_dSq) (hρr : 0 ≤ ρ_rSq) :
    Tendsto (fun Q : ℕ ↦ harmonicRateUpperBound N N_CP M Q σwSq P_DL κ_d κ_r ρ_dSq ρ_rSq -
      asympRateUpperBound N N_CP M Q σwSq P_DL κ_d κ_r ρ_dSq ρ_rSq) atTop (𝓝 0) := by
  let a : ℝ := P_DL / ((N : ℝ) * σwSq)
  have ha : 0 ≤ a := by positivity
  let c : ℝ := (N : ℝ) / ((N + N_CP : ℕ) : ℝ)
  have hc : 0 ≤ c := by positivity
  have hdiff := (tendsto_propOneHarmonicFormula_sub_log_atTop M κ_d κ_r ρ_dSq ρ_rSq).const_mul a
  rw [mul_zero] at hdiff
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hbound : ∀ᶠ Q : ℕ in atTop,
      ‖harmonicRateUpperBound N N_CP M Q σwSq P_DL κ_d κ_r ρ_dSq ρ_rSq -
        asympRateUpperBound N N_CP M Q σwSq P_DL κ_d κ_r ρ_dSq ρ_rSq‖ ≤
      (c / Real.log 2) * ‖a * (propOneHarmonicFormula M Q κ_d κ_r ρ_dSq ρ_rSq -
        propOneLogFormula M Q κ_d κ_r ρ_dSq ρ_rSq)‖ := by
    filter_upwards [eventually_ge_atTop 1] with Q hQ
    have hlog_nn : 0 ≤ propOneLogFormula M Q κ_d κ_r ρ_dSq ρ_rSq :=
      propOneLogFormula_nonneg M hQ hκd0 hκd1 hκr0 hκr1 hρd hρr
    have hsub_nn : 0 ≤ propOneHarmonicFormula M Q κ_d κ_r ρ_dSq ρ_rSq -
        propOneLogFormula M Q κ_d κ_r ρ_dSq ρ_rSq := by
      rw [propOneHarmonicFormula_apply, propOneLogFormula_apply]
      have hle := (ProbabilityTheory.lt_const_mul_harmonic_log_eulerMascheroni hQ one_pos).le
      simp only [inv_one, one_mul] at hle
      have hlos : 0 ≤ κ_d * ρ_dSq + (M : ℝ) * κ_r * ρ_rSq := by positivity
      linarith [mul_le_mul_of_nonneg_left hle hlos]
    have hharm_le := sub_nonneg.mp hsub_nn
    have h1 : 0 < 1 + a * propOneLogFormula M Q κ_d κ_r ρ_dSq ρ_rSq := by positivity
    have h2 : 0 < 1 + a * propOneHarmonicFormula M Q κ_d κ_r ρ_dSq ρ_rSq := by
      linarith [mul_le_mul_of_nonneg_left hharm_le ha]
    have hrate_nn : 0 ≤ harmonicRateUpperBound N N_CP M Q σwSq P_DL κ_d κ_r ρ_dSq ρ_rSq -
        asympRateUpperBound N N_CP M Q σwSq P_DL κ_d κ_r ρ_dSq ρ_rSq := by
      rw [harmonicRateUpperBound_apply, asympRateUpperBound_apply, ← mul_sub]
      exact mul_nonneg hc (sub_nonneg.mpr (Real.logb_le_logb_of_le one_lt_two h1
        (add_le_add_right (mul_le_mul_of_nonneg_left hharm_le ha) 1)))
    rw [Real.norm_of_nonneg hrate_nn, Real.norm_of_nonneg (mul_nonneg ha hsub_nn),
      harmonicRateUpperBound_apply, asympRateUpperBound_apply, ← mul_sub]
    have hlog_div : Real.logb 2 (1 + a * propOneHarmonicFormula M Q κ_d κ_r ρ_dSq ρ_rSq) -
        Real.logb 2 (1 + a * propOneLogFormula M Q κ_d κ_r ρ_dSq ρ_rSq) =
        Real.log ((1 + a * propOneHarmonicFormula M Q κ_d κ_r ρ_dSq ρ_rSq) /
          (1 + a * propOneLogFormula M Q κ_d κ_r ρ_dSq ρ_rSq)) / Real.log 2 := by
      simp only [Real.logb, ← sub_div, ← Real.log_div h2.ne' h1.ne']
    rw [hlog_div]
    have hlog_le : Real.log ((1 + a * propOneHarmonicFormula M Q κ_d κ_r ρ_dSq ρ_rSq) /
        (1 + a * propOneLogFormula M Q κ_d κ_r ρ_dSq ρ_rSq)) ≤
        a * (propOneHarmonicFormula M Q κ_d κ_r ρ_dSq ρ_rSq -
          propOneLogFormula M Q κ_d κ_r ρ_dSq ρ_rSq) := by
      refine (Real.log_le_sub_one_of_pos (div_pos h2 h1)).trans ?_
      rw [div_sub_one h1.ne']
      have h1ge : 1 ≤ 1 + a * propOneLogFormula M Q κ_d κ_r ρ_dSq ρ_rSq :=
        le_add_of_nonneg_right (mul_nonneg ha hlog_nn)
      have hnum_eq : (1 + a * propOneHarmonicFormula M Q κ_d κ_r ρ_dSq ρ_rSq) -
          (1 + a * propOneLogFormula M Q κ_d κ_r ρ_dSq ρ_rSq) =
          a * (propOneHarmonicFormula M Q κ_d κ_r ρ_dSq ρ_rSq -
            propOneLogFormula M Q κ_d κ_r ρ_dSq ρ_rSq) := by ring
      rw [hnum_eq]; exact div_le_self (mul_nonneg ha hsub_nn) h1ge
    calc c * (Real.log ((1 + a * propOneHarmonicFormula M Q κ_d κ_r ρ_dSq ρ_rSq) /
            (1 + a * propOneLogFormula M Q κ_d κ_r ρ_dSq ρ_rSq)) / Real.log 2)
        ≤ c * ((a * (propOneHarmonicFormula M Q κ_d κ_r ρ_dSq ρ_rSq -
            propOneLogFormula M Q κ_d κ_r ρ_dSq ρ_rSq)) / Real.log 2) :=
          mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hlog_le hlog2.le) hc
      _ = (c / Real.log 2) * (a * (propOneHarmonicFormula M Q κ_d κ_r ρ_dSq ρ_rSq -
            propOneLogFormula M Q κ_d κ_r ρ_dSq ρ_rSq)) := by ring
  exact squeeze_zero_norm' hbound (by simpa using hdiff.norm.const_mul (c / Real.log 2))

/-- Exact non-asymptotic pure-LoS ergodic rate upper bound. -/
theorem ergodicAchievableRate_le_harmonicRateUpperBound_of_pureLos {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {M L_r N Q : ℕ} (hLr : 1 < L_r) (hLrN : L_r ≤ N)
    [NeZero Q] (N_CP : ℕ) {σwSq P_DL ρ_dSq ρ_rSq : ℝ} (hσ : 0 < σwSq) (hP : 0 ≤ P_DL)
    (hρd : 0 ≤ ρ_dSq) (hρr : 0 ≤ ρ_rSq) (d : Ω → Fin N → ℂ) (R : Ω → Matrix (Fin N) (Fin M) ℂ)
    (Φ : Fin Q → Ω → Fin M → ℂ) {h : Fin Q → Ω → Fin L_r → ℂ} (hindep : iIndepFun h P)
    (hlaw : ∀ q, HasLaw (h q) (TauCeti.Probability.properComplexGaussianMeasure 0
      (ricianCovMatrix M L_r 1 1 ρ_dSq ρ_rSq)) P)
    (hcomp : ∀ ω q, compositeChannel (d ω) (R ω) (Φ q ω) =
      Pi.zeroPadLinearMap ℂ L_r N (h q ω)) :
    ergodicAchievableRate P N N_CP σwSq P_DL d R Φ ≤
      harmonicRateUpperBound N N_CP M Q σwSq P_DL 1 1 ρ_dSq ρ_rSq := by
  have _ : NeZero N := ⟨by omega⟩
  let n₀ : Fin L_r := ⟨0, Nat.zero_lt_of_lt hLr⟩
  let C := ricianCovMatrix M L_r 1 1 ρ_dSq ρ_rSq
  have hC : C.PosSemidef :=
    posSemidef_ricianCovMatrix M hLr zero_le_one le_rfl zero_le_one le_rfl hρd hρr
  have hae_tail : ∀ᵐ ω ∂P, ∀ (q : Fin Q) (n : Fin L_r), (n : ℕ) ≠ 0 → h q ω n = 0 := by
    rw [ae_all_iff]; intro q; rw [ae_all_iff]; intro n
    by_cases hn : (n : ℕ) = 0
    · exact .of_forall fun _ hne ↦ absurd hn hne
    · have h1 := (hlaw q).norm_sq_sub_eval_properComplexGaussianMeasure hC n
      have hdiag0 : (C n n).re = 0 := by
        rw [ricianCovMatrix_diag_re_of_ne_zero M L_r 1 1 ρ_dSq ρ_rSq hn, nlosTapVariance_apply]
        ring
      simp only [Pi.zero_apply, sub_zero] at h1; rw [hdiag0] at h1; simp_rw [zero_mul] at h1
      have _ : IsProbabilityMeasure (ProbabilityTheory.expMeasure (1 : ℝ)) :=
        ProbabilityTheory.isProbabilityMeasure_expMeasure one_pos
      rw [Measure.map_const, measure_univ, one_smul] at h1
      filter_upwards [ae_eq_zero_of_hasLaw_dirac h1] with ω hω _
      simpa using hω
  have hnorm_eq : ∀ ω q,
      (∑ k : Fin N, ‖compositeChannel (d ω) (R ω) (Φ q ω) k‖ ^ 2) =
        ∑ n : Fin L_r, ‖h q ω n‖ ^ 2 := fun ω q ↦ by
    rw [hcomp ω q, Pi.sum_norm_sq_zeroPadLinearMap hLrN (h q ω)]
  have hint_comp : Integrable (fun ω ↦ Finset.univ.sup' Finset.univ_nonempty
      (fun q ↦ ∑ k : Fin N, ‖compositeChannel (d ω) (R ω) (Φ q ω) k‖ ^ 2)) P := by
    change Integrable (ProbabilityTheory.finFamilyMax (fun q ω ↦ ∑ k : Fin N,
      ‖compositeChannel (d ω) (R ω) (Φ q ω) k‖ ^ 2)) P
    simp_rw [hnorm_eq]; exact integrable_finFamilyMax_sum_norm_sq hlaw
  have heq_rate : ergodicAchievableRate P N N_CP σwSq P_DL d R Φ =
      equalPowerApproxMaxRate P N N_CP σwSq P_DL d R Φ := by
    rw [ergodicAchievableRate_apply, equalPowerApproxMaxRate_apply]
    refine integral_congr_ae ?_; filter_upwards [hae_tail] with ω hω
    refine congrArg (Finset.univ.sup' Finset.univ_nonempty) (funext fun q ↦ ?_)
    refine achievableRate_slotWaterfill_eq_log_norm_sq_of_pureLos N_CP hσ hP
      (d ω) (R ω) (Φ q ω) fun n₁ n₂ ↦ ?_
    have hconst : ∀ n : Fin N, subcarrierGain (d ω) (R ω) (Φ q ω) n = ‖h q ω n₀‖ ^ 2 := by
      intro n; let k₀ : Fin N := ⟨0, Nat.lt_of_lt_of_le (Nat.zero_lt_of_lt hLr) hLrN⟩
      rw [subcarrierGain_apply, hcomp ω q, Matrix.mulVec, dotProduct, Finset.sum_eq_single k₀]
      · have hdft : dftMatrix N n k₀ = 1 := by simp [dftMatrix_apply, k₀]
        rw [hdft, one_mul, Pi.zeroPadLinearMap_apply_of_lt (h q ω) (Nat.zero_lt_of_lt hLr)]
      · intro k _ hk
        by_cases hkLr : (k : ℕ) < L_r
        · have hne : (k : ℕ) ≠ 0 := fun hk0 ↦ hk (Fin.ext hk0)
          rw [Pi.zeroPadLinearMap_apply_of_lt (h q ω) hkLr, hω q ⟨k, hkLr⟩ hne, mul_zero]
        · rw [Pi.zeroPadLinearMap_apply_of_le (h q ω) (Nat.not_lt.mp hkLr), mul_zero]
      · intro hk₀; exact absurd (Finset.mem_univ k₀) hk₀
    rw [hconst n₁, hconst n₂]
  have hj := equalPowerApproxMaxRate_le_jensenUpperBoundRate N N_CP hσ hP d R Φ hint_comp
  rw [← heq_rate] at hj
  refine hj.trans ?_
  rw [jensenUpperBoundRate_apply, harmonicRateUpperBound_apply]; simp_rw [hnorm_eq]
  have heq_int : (∫ ω, Finset.univ.sup' Finset.univ_nonempty
      (fun q ↦ ∑ n : Fin L_r, ‖h q ω n‖ ^ 2) ∂P) =
      ∫ ω, ProbabilityTheory.finFamilyMax (fun q ω' ↦ ∑ n : Fin L_r, ‖h q ω' n‖ ^ 2) ω ∂P := rfl
  rw [heq_int, integral_finFamilyMax_norm_sq_pureLos hLr hρd hρr hindep hlaw]
  have hprop : (ρ_dSq + (M : ℝ) * ρ_rSq) * (harmonic Q : ℝ) =
      propOneHarmonicFormula M Q 1 1 ρ_dSq ρ_rSq := by
    rw [propOneHarmonicFormula_apply]; ring
  rw [hprop]

/-- Concrete numerical witness inhabiting the Rician covariance matrix, harmonic vs. logarithmic
gap, and monotonicity of the asymptotic ergodic rate upper bound in `M` and `Q`. -/
theorem section4_ergodicRate_witness :
    ‖phaseExp (Real.pi / 3)‖ = 1 ∧
      losTapVariance 100 (1 / 3) (1 / 3) 9 1 = 109 / 3 ∧
      nlosTapVariance 100 5 (1 / 3) (1 / 3) 9 1 = 109 / 6 ∧
      (ricianCovMatrix 100 5 (1 / 3) (1 / 3) 9 1).PosSemidef ∧
      propOneLogFormula 100 1 (1 / 3) (1 / 3) 9 1 <
        propOneHarmonicFormula 100 1 (1 / 3) (1 / 3) 9 1 ∧
      asympRateUpperBound 128 8 100 1 1 10 (1 / 3) (1 / 3) 9 1 ≤
        asympRateUpperBound 128 8 200 1 1 10 (1 / 3) (1 / 3) 9 1 ∧
      asympRateUpperBound 128 8 100 1 1 10 (1 / 3) (1 / 3) 9 1 ≤
        asympRateUpperBound 128 8 100 20 1 10 (1 / 3) (1 / 3) 9 1 := by
  refine ⟨norm_phaseExp _, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [losTapVariance_apply]; norm_num
  · rw [nlosTapVariance_apply]; norm_num
  · exact posSemidef_ricianCovMatrix 100 (L_r := 5) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact propOneLogFormula_lt_propOneHarmonicFormula (M := 100) (Q := 1) le_rfl (by norm_num)
  · exact asympRateUpperBound_mono_M 128 8 (M₁ := 100) (M₂ := 200) (Q := 1) (by norm_num) le_rfl
      (σwSq := 1) (P_DL := 10) (κ_d := 1 / 3) (κ_r := 1 / 3) (ρ_dSq := 9) (ρ_rSq := 1)
      one_pos (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num)
  · exact asympRateUpperBound_mono_Q 128 8 100 (Q₁ := 1) (Q₂ := 20) le_rfl (by norm_num)
      (σwSq := 1) (P_DL := 10) (κ_d := 1 / 3) (κ_r := 1 / 3) (ρ_dSq := 9) (ρ_rSq := 1)
      one_pos (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num)

end PropositionOneAndAsymptoticRate

end Papers.arxiv_2110_12799

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael Koller, Benedikt Fesl, Nurettin
   Turan, Wolfgang Utschick, "An Asymptotically Optimal Approximation of the Conditional Mean
   Channel Estimator based on Gaussian Mixture Models", arXiv:2111.11064 (v1),
   https://arxiv.org/abs/2111.11064. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2111_11064.ClosedForm
public import PaperLib.Probability.Distributions.GaussianMixture.UniformApproximation
import TauCeti.MeasureTheory.Measure.Lebesgue.Complex
import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Moments

/-!
# Asymptotic Optimality and Universal Approximation of the GMM Channel Estimator

This module formalizes the uniform convolution convergence of GMM observation densities, the
pointwise estimator error bound corresponding to Eqs. (13)–(14) (``),
Theorem 1 (`` / ``) establishing pointwise
convergence of both `gmmCondMeanEstimator` and `gmmClosedFormEstimator` to `condMeanEstimator`
under uniform density convergence, the proper complex `C₀` universal approximation theorem via
`complexToRealEuclidean`, their combined asymptotic optimality theorem, and a joint non-vacuity
witness on `ℂ^2` with a bimodal non-Gaussian `K = 2` GMM channel and non-scalar correlated
Hermitian positive-definite noise covariance under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2111_11064.obsPDF_sub_gmmObsPDF_abs_le`,
  `Papers.arxiv_2111_11064.tendstoUniformly_gmmObsPDF`, and
  `Papers.arxiv_2111_11064.exists_abs_le_of_tendstoUniformly_gmmChannelPDF`: uniform
  convolution contraction and global boundedness under uniform GMM density convergence.
* `Papers.arxiv_2111_11064.tendsto_sup_abs_div_obsPDF_sub_div_gmmObsPDF` and
  `Papers.arxiv_2111_11064.norm_condMeanEstimator_sub_gmmCondMeanEstimator_le`: uniform ratio
  convergence and explicit `L¹`-noise-weighted error bound on `‖ĥ(y) - ĥ^(K)(y)‖₂`.
* `Papers.arxiv_2111_11064.tendsto_gmmCondMeanEstimator_of_tendstoUniformly` and
  `Papers.arxiv_2111_11064.tendsto_gmmClosedFormEstimator_of_tendstoUniformly`: Theorem 1
  pointwise convergence of the GMM conditional mean and closed-form estimators.
* `Papers.arxiv_2111_11064.complexGaussianRealCovariance_two_mul_sq_smul_one`,
  `Papers.arxiv_2111_11064.exists_gmmChannelPDF_uniform_approx`,
  `Papers.arxiv_2111_11064.exists_seq_gmmChannelPDF_tendstoUniformly`,
  `Papers.arxiv_2111_11064.exists_seq_gmmClosedFormEstimator_tendsto`, and
  `Papers.arxiv_2111_11064.exists_seq_nat_gmmClosedFormEstimator_tendsto`: proper complex `C₀`
  universal approximation and combined asymptotic optimality.
* `Papers.arxiv_2111_11064.integrable_norm_toLp_sq_mul_gmmChannelPDF` and
  `Papers.arxiv_2111_11064.witness_joint_satisfiability`: finite second Euclidean moment for
  GMMs and concrete `N = 2`, `K = 2` non-Gaussian bimodal joint satisfiability witness.

## Source correspondence

* `arXiv:2111.11064v1`, Section 2 (`C₀` universal approximation premise) and Section 3.2
  (``, ``, ``,
  lines 222–245 and 281–304).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2111_11064

open Convexity MeasureTheory ProbabilityTheory Matrix Filter Set
open scoped BigOperators ComplexOrder ENNReal Matrix NNReal Topology
open TauCeti TauCeti.Probability

/-! ### Convolution Uniform Convergence -/

/-- Convolution with a probability density contracts uniform (`L^∞`) error: if `f_h` and a GMM
channel density `gmmChannelPDF p μ C` differ by at most `ε` everywhere, then the induced
receive-signal densities `obsPDF S f_h` and `gmmObsPDF S p μ C` differ by at most `ε`
everywhere. -/
theorem obsPDF_sub_gmmObsPDF_abs_le {N K : ℕ} {S : Matrix (Fin N) (Fin N) ℂ}
    {f_h : (Fin N → ℂ) → ℝ} (hS : S.PosDef) (hf : Integrable f_h volume)
    (p : StdSimplex ℝ≥0 (Fin K)) (μ : Fin K → Fin N → ℂ)
    (C : Fin K → Matrix (Fin N) (Fin N) ℂ) {ε : ℝ}
    (hbound : ∀ h, |f_h h - gmmChannelPDF p μ C h| ≤ ε) (y : Fin N → ℂ) :
    |obsPDF S f_h y - gmmObsPDF S p μ C y| ≤ ε := by
  have hint1 : Integrable (fun h ↦ noisePDF S (y - h) * f_h h) volume :=
    integrable_noisePDF_sub_mul S hf y
  have hint2 : Integrable (fun h ↦ noisePDF S (y - h) * gmmChannelPDF p μ C h) volume :=
    integrable_noisePDF_sub_mul S (integrable_gmmChannelPDF p μ C) y
  have hdiff :
      Integrable (fun h ↦ noisePDF S (y - h) * (f_h h - gmmChannelPDF p μ C h)) volume :=
    (hint1.sub hint2).congr (Filter.Eventually.of_forall fun h ↦ by
      dsimp only [Pi.sub_apply]; ring)
  have hrew : obsPDF S f_h y - gmmObsPDF S p μ C y =
      ∫ h, noisePDF S (y - h) * (f_h h - gmmChannelPDF p μ C h) := by
    rw [obsPDF_apply, gmmObsPDF_eq_integral, ← integral_sub hint1 hint2]
    exact integral_congr_ae (Filter.Eventually.of_forall fun h ↦ by dsimp only; ring)
  rw [hrew, ← Real.norm_eq_abs]
  refine (norm_integral_le_integral_norm _).trans ?_
  have hint_dom : Integrable (fun h ↦ noisePDF S (y - h) * ε) volume :=
    ((integrable_noisePDF S).comp_sub_left y).mul_const ε
  refine (integral_mono hdiff.norm hint_dom fun h ↦ ?_).trans_eq ?_
  · rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (noisePDF_nonneg S (y - h))]
    exact mul_le_mul_of_nonneg_left (hbound h) (noisePDF_nonneg S (y - h))
  · rw [integral_mul_const, integral_noisePDF_sub_eq_one hS y, one_mul]

/-- Uniform convergence of GMM channel densities `gmmChannelPDF` to an integrable channel density
`f_h` implies uniform convergence of the induced observation densities `gmmObsPDF` to
`obsPDF S f_h`. -/
theorem tendstoUniformly_gmmObsPDF {N : ℕ} {S : Matrix (Fin N) (Fin N) ℂ}
    {f_h : (Fin N → ℂ) → ℝ} (hS : S.PosDef) (hf : Integrable f_h volume) {K : ℕ → ℕ}
    {p : ∀ n, StdSimplex ℝ≥0 (Fin (K n))} {μ : ∀ n, Fin (K n) → Fin N → ℂ}
    {C : ∀ n, Fin (K n) → Matrix (Fin N) (Fin N) ℂ}
    (hunif : TendstoUniformly (fun n ↦ gmmChannelPDF (p n) (μ n) (C n)) f_h atTop) :
    TendstoUniformly (fun n ↦ gmmObsPDF S (p n) (μ n) (C n)) (obsPDF S f_h) atTop := by
  rw [Metric.tendstoUniformly_iff] at hunif ⊢
  intro ε hε
  filter_upwards [hunif (ε / 2) (half_pos hε)] with n hn y
  rw [Real.dist_eq]
  have hle : ∀ h, |f_h h - gmmChannelPDF (p n) (μ n) (C n) h| ≤ ε / 2 :=
    fun h ↦ (Real.dist_eq _ _ ▸ hn h).le
  exact (obsPDF_sub_gmmObsPDF_abs_le hS hf (p n) (μ n) (C n) hle y).trans_lt (half_lt_self hε)

/-- Any function uniformly approximated by finite GMM channel densities is globally bounded. -/
theorem exists_abs_le_of_tendstoUniformly_gmmChannelPDF {N : ℕ} {f_h : (Fin N → ℂ) → ℝ}
    {K : ℕ → ℕ} {p : ∀ n, StdSimplex ℝ≥0 (Fin (K n))} {μ : ∀ n, Fin (K n) → Fin N → ℂ}
    {C : ∀ n, Fin (K n) → Matrix (Fin N) (Fin N) ℂ}
    (hunif : TendstoUniformly (fun n ↦ gmmChannelPDF (p n) (μ n) (C n)) f_h atTop) :
    ∃ M ≥ 0, ∀ h, |f_h h| ≤ M := by
  obtain ⟨n, hn⟩ := (Metric.tendstoUniformly_iff.mp hunif 1 zero_lt_one).exists
  obtain ⟨M, hM_nn, hM⟩ := exists_abs_gmmChannelPDF_le (p n) (μ n) (C n)
  refine ⟨M + 1, by linarith, fun h ↦ ?_⟩
  have hd : |f_h h - gmmChannelPDF (p n) (μ n) (C n) h| < 1 := Real.dist_eq _ _ ▸ hn h
  have htri := abs_add_le (f_h h - gmmChannelPDF (p n) (μ n) (C n) h)
    (gmmChannelPDF (p n) (μ n) (C n) h)
  rw [sub_add_cancel] at htri
  linarith [hM h]

/-! ### Posterior Density Ratio Convergence and Estimator Error Bound (Eqs. 13–14) -/

/-- Under uniform convergence of `gmmChannelPDF` to a continuous probability density `f_h`, for
every fixed `y ∈ ℂ^N` the posterior-to-noise ratio `f_h^(K)(h) / f_y^(K)(y)` converges uniformly
in `h ∈ ℂ^N` to `f_h(h) / f_y(y)`. -/
theorem tendsto_sup_abs_div_obsPDF_sub_div_gmmObsPDF {N : ℕ} {S : Matrix (Fin N) (Fin N) ℂ}
    {f_h : (Fin N → ℂ) → ℝ} (hS : S.PosDef) (hf_cont : Continuous f_h)
    (hf_nn : ∀ h, 0 ≤ f_h h) (hf_int : ∫ h, f_h h = 1) {K : ℕ → ℕ}
    {p : ∀ n, StdSimplex ℝ≥0 (Fin (K n))} {μ : ∀ n, Fin (K n) → Fin N → ℂ}
    {C : ∀ n, Fin (K n) → Matrix (Fin N) (Fin N) ℂ}
    (hunif : TendstoUniformly (fun n ↦ gmmChannelPDF (p n) (μ n) (C n)) f_h atTop)
    (y : Fin N → ℂ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ h, |f_h h / obsPDF S f_h y -
        gmmChannelPDF (p n) (μ n) (C n) h / gmmObsPDF S (p n) (μ n) (C n) y| ≤ ε := by
  let a : ℝ := obsPDF S f_h y
  have ha_pos : 0 < a := obsPDF_pos hS hf_cont hf_nn hf_int y
  have hf_intble : Integrable f_h volume := integrable_of_integral_eq_one hf_int
  obtain ⟨M, hM_nn, hM⟩ := exists_abs_le_of_tendstoUniformly_gmmChannelPDF hunif
  let δ : ℝ := min (a / 2) (min (ε * a ^ 2 / (4 * (M + 1))) (ε * a / 4))
  have hδ_pos : 0 < δ := lt_min (half_pos ha_pos) (lt_min (by positivity) (by positivity))
  filter_upwards [Metric.tendstoUniformly_iff.mp hunif δ hδ_pos] with n hn h
  have hfn_le : ∀ z, |f_h z - gmmChannelPDF (p n) (μ n) (C n) z| ≤ δ :=
    fun z ↦ (Real.dist_eq _ _ ▸ hn z).le
  have hobs_le : |a - gmmObsPDF S (p n) (μ n) (C n) y| ≤ δ :=
    obsPDF_sub_gmmObsPDF_abs_le hS hf_intble (p n) (μ n) (C n) hfn_le y
  have hδ1 : δ ≤ a / 2 := min_le_left _ _
  have hδ2 : δ ≤ ε * a ^ 2 / (4 * (M + 1)) := (min_le_right _ _).trans (min_le_left _ _)
  have hδ3 : δ ≤ ε * a / 4 := (min_le_right _ _).trans (min_le_right _ _)
  let an : ℝ := gmmObsPDF S (p n) (μ n) (C n) y
  have han_ge : a / 2 ≤ an := by linarith [(abs_le.mp hobs_le).2]
  have han_pos : 0 < an := lt_of_lt_of_le (half_pos ha_pos) han_ge
  have halg : f_h h / a - gmmChannelPDF (p n) (μ n) (C n) h / an =
      f_h h * (an - a) / (a * an) +
        (f_h h - gmmChannelPDF (p n) (μ n) (C n) h) / an := by
    field_simp [ha_pos.ne', han_pos.ne']; ring
  have hterm1 : |f_h h * (an - a) / (a * an)| ≤ ε / 2 := by
    rw [abs_div, abs_mul, abs_of_pos (mul_pos ha_pos han_pos), abs_sub_comm]
    have hnum : |f_h h| * |a - an| ≤ M * (ε * a ^ 2 / (4 * (M + 1))) :=
      mul_le_mul (hM h) (hobs_le.trans hδ2) (abs_nonneg _) hM_nn
    have hden : a * (a / 2) ≤ a * an := mul_le_mul_of_nonneg_left han_ge ha_pos.le
    refine (div_le_div₀ (by positivity) hnum (by positivity) hden).trans ?_
    have heq : M * (ε * a ^ 2 / (4 * (M + 1))) / (a * (a / 2)) = (M / (M + 1)) * (ε / 2) := by
      field_simp [ha_pos.ne', show M + 1 ≠ 0 by linarith]; norm_num
    rw [heq]
    have hm1 : M / (M + 1) ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
    nlinarith
  have hterm2 : |(f_h h - gmmChannelPDF (p n) (μ n) (C n) h) / an| ≤ ε / 2 := by
    rw [abs_div, abs_of_pos han_pos]
    refine (div_le_div₀ (by positivity) ((hfn_le h).trans hδ3) (half_pos ha_pos)
      han_ge).trans_eq ?_
    field_simp [ha_pos.ne']; norm_num
  rw [halg]
  exact (abs_add_le _ _).trans (by linarith)

/-- Pointwise Euclidean `L²`-norm error bound between `condMeanEstimator S f_h y` and
`gmmCondMeanEstimator S p μ C y` in terms of any uniform discrepancy `M_diff` between the
posterior-to-noise ratios and the finite first Euclidean moment `∫ ‖h‖₂ f_n(y - h) dh`. -/
theorem norm_condMeanEstimator_sub_gmmCondMeanEstimator_le {N K : ℕ}
    {S : Matrix (Fin N) (Fin N) ℂ} {f_h : (Fin N → ℂ) → ℝ} (hS : S.PosDef)
    (hf_cont : Continuous f_h) (hf_bdd : ∃ M, ∀ h, |f_h h| ≤ M)
    (p : StdSimplex ℝ≥0 (Fin K)) (μ : Fin K → Fin N → ℂ)
    (C : Fin K → Matrix (Fin N) (Fin N) ℂ) (y : Fin N → ℂ) {M_diff : ℝ}
    (hdiff : ∀ h,
      |f_h h / obsPDF S f_h y - gmmChannelPDF p μ C h / gmmObsPDF S p μ C y| ≤ M_diff) :
    ‖WithLp.toLp 2 (condMeanEstimator S f_h y - gmmCondMeanEstimator S p μ C y)‖ ≤
      M_diff * ∫ h, ‖WithLp.toLp 2 h‖ * noisePDF S (y - h) := by
  have hF1 : Integrable (fun h ↦ condChannelPDF S f_h h y • h) volume :=
    integrable_condChannelPDF_smul_of_bdd hS hf_cont.aestronglyMeasurable hf_bdd y
  have hF2 : Integrable (fun h ↦ gmmCondChannelPDF S p μ C h y • h) volume :=
    integrable_gmmCondChannelPDF_smul hS p μ C y
  let e : (Fin N → ℂ) →L[ℝ] EuclideanSpace ℂ (Fin N) :=
    (EuclideanSpace.equiv (Fin N) ℂ).symm.toContinuousLinearMap.restrictScalars ℝ
  have hsub_int : Integrable (fun h ↦ condChannelPDF S f_h h y • h -
      gmmCondChannelPDF S p μ C h y • h) volume := hF1.sub hF2
  have he_diff : WithLp.toLp 2 (condMeanEstimator S f_h y - gmmCondMeanEstimator S p μ C y) =
      ∫ h, (condChannelPDF S f_h h y - gmmCondChannelPDF S p μ C h y) • WithLp.toLp 2 h := by
    rw [condMeanEstimator_apply, gmmCondMeanEstimator_apply, ← integral_sub hF1 hF2]
    change e (∫ h, (condChannelPDF S f_h h y • h - gmmCondChannelPDF S p μ C h y • h)) = _
    rw [← e.integral_comp_comm hsub_int]
    refine integral_congr_ae (Filter.Eventually.of_forall fun h ↦ ?_)
    dsimp only; rw [← sub_smul, map_smul]; rfl
  have hint_norm : Integrable (fun h ↦ ‖(condChannelPDF S f_h h y -
      gmmCondChannelPDF S p μ C h y) • WithLp.toLp 2 h‖) volume := by
    refine (e.integrable_comp hsub_int).norm.congr (Filter.Eventually.of_forall fun h ↦ ?_)
    dsimp only; rw [← sub_smul, map_smul]; rfl
  have hint_rhs : Integrable (fun h ↦ M_diff * (‖WithLp.toLp 2 h‖ * noisePDF S (y - h))) volume :=
    (integrable_norm_toLp_mul_noisePDF_sub hS y).const_mul M_diff
  rw [he_diff]
  refine (norm_integral_le_integral_norm _).trans ?_
  refine (integral_mono hint_norm hint_rhs fun h ↦ ?_).trans_eq ?_
  · rw [norm_smul, Real.norm_eq_abs]
    have hcdiff : condChannelPDF S f_h h y - gmmCondChannelPDF S p μ C h y =
        noisePDF S (y - h) * (f_h h / obsPDF S f_h y -
          gmmChannelPDF p μ C h / gmmObsPDF S p μ C y) := by
      rw [condChannelPDF_apply, gmmCondChannelPDF_apply]; ring
    rw [hcdiff, abs_mul, abs_of_nonneg (noisePDF_nonneg S (y - h))]
    have hbd := mul_le_mul_of_nonneg_left (hdiff h) (noisePDF_nonneg S (y - h))
    have hbd2 := mul_le_mul_of_nonneg_right hbd (norm_nonneg (WithLp.toLp 2 h))
    exact hbd2.trans_eq (by ring)
  · rw [integral_const_mul]

/-! ### Theorem 1: Convergence of the GMM Conditional Mean and Closed-Form Estimators -/

/-- Pointwise conditional mean estimator convergence: if a sequence of GMM channel densities
`gmmChannelPDF (p n) (μ n) (C n)` converges uniformly to a continuous probability density `f_h`,
then for every observation `y ∈ ℂ^N` the GMM conditional mean estimator converges in Euclidean
`L²` norm to `condMeanEstimator S f_h y`. -/
theorem tendsto_gmmCondMeanEstimator_of_tendstoUniformly {N : ℕ}
    {S : Matrix (Fin N) (Fin N) ℂ} {f_h : (Fin N → ℂ) → ℝ} (hS : S.PosDef)
    (hf_cont : Continuous f_h) (hf_nn : ∀ h, 0 ≤ f_h h) (hf_int : ∫ h, f_h h = 1)
    {K : ℕ → ℕ} {p : ∀ n, StdSimplex ℝ≥0 (Fin (K n))} {μ : ∀ n, Fin (K n) → Fin N → ℂ}
    {C : ∀ n, Fin (K n) → Matrix (Fin N) (Fin N) ℂ}
    (hunif : TendstoUniformly (fun n ↦ gmmChannelPDF (p n) (μ n) (C n)) f_h atTop)
    (y : Fin N → ℂ) :
    Tendsto (fun n ↦ ‖WithLp.toLp 2
        (condMeanEstimator S f_h y - gmmCondMeanEstimator S (p n) (μ n) (C n) y)‖)
      atTop (𝓝 0) := by
  obtain ⟨M, _, hf_bdd⟩ := exists_abs_le_of_tendstoUniformly_gmmChannelPDF hunif
  let I : ℝ := ∫ h, ‖WithLp.toLp 2 h‖ * noisePDF S (y - h)
  have hI_nn : 0 ≤ I :=
    integral_nonneg fun h ↦ mul_nonneg (norm_nonneg _) (noisePDF_nonneg S (y - h))
  rw [Metric.tendsto_atTop]
  intro ε hε
  let ε' : ℝ := ε / (2 * (I + 1))
  have hε'_pos : 0 < ε' := by positivity
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp
    (tendsto_sup_abs_div_obsPDF_sub_div_gmmObsPDF hS hf_cont hf_nn hf_int hunif y hε'_pos)
  refine ⟨N₀, fun n hn ↦ ?_⟩
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)]
  have hbound := norm_condMeanEstimator_sub_gmmCondMeanEstimator_le hS hf_cont ⟨M, hf_bdd⟩
    (p n) (μ n) (C n) y (hN₀ n hn)
  have hle : ε' * I < ε := by
    have hmul : ε' * I ≤ ε' * (I + 1) := mul_le_mul_of_nonneg_left (by linarith) hε'_pos.le
    have heq : ε' * (I + 1) = ε / 2 := by dsimp [ε']; field_simp [show I + 1 ≠ 0 by linarith]
    linarith
  exact hbound.trans_lt hle

/-- Under uniform convergence of GMM channel densities with positive-definite positive-weight
component covariances, the closed-form responsibility-weighted LMMSE estimator
`gmmClosedFormEstimator` converges in `L²` norm to `condMeanEstimator S f_h y` at each `y`. -/
theorem tendsto_gmmClosedFormEstimator_of_tendstoUniformly {N : ℕ}
    {S : Matrix (Fin N) (Fin N) ℂ} {f_h : (Fin N → ℂ) → ℝ} (hS : S.PosDef)
    (hf_cont : Continuous f_h) (hf_nn : ∀ h, 0 ≤ f_h h) (hf_int : ∫ h, f_h h = 1)
    {K : ℕ → ℕ} {p : ∀ n, StdSimplex ℝ≥0 (Fin (K n))} {μ : ∀ n, Fin (K n) → Fin N → ℂ}
    {C : ∀ n, Fin (K n) → Matrix (Fin N) (Fin N) ℂ}
    (hC : ∀ n k, 0 < (p n).weights k → (C n k).PosDef)
    (hunif : TendstoUniformly (fun n ↦ gmmChannelPDF (p n) (μ n) (C n)) f_h atTop)
    (y : Fin N → ℂ) :
    Tendsto (fun n ↦ ‖WithLp.toLp 2
        (condMeanEstimator S f_h y - gmmClosedFormEstimator S (p n) (μ n) (C n) y)‖)
      atTop (𝓝 0) := by
  have heq : (fun n ↦ ‖WithLp.toLp 2
        (condMeanEstimator S f_h y - gmmClosedFormEstimator S (p n) (μ n) (C n) y)‖) =
      fun n ↦ ‖WithLp.toLp 2
        (condMeanEstimator S f_h y - gmmCondMeanEstimator S (p n) (μ n) (C n) y)‖ := by
    ext n; rw [gmmCondMeanEstimator_eq_closedForm (μ n) hS (hC n)]
  rw [heq]
  exact tendsto_gmmCondMeanEstimator_of_tendstoUniformly hS hf_cont hf_nn hf_int hunif y

/-- Vector-space `Tendsto` corollary of `tendsto_gmmClosedFormEstimator_of_tendstoUniformly`. -/
theorem tendsto_gmmClosedFormEstimator_nhds_of_tendstoUniformly {N : ℕ}
    {S : Matrix (Fin N) (Fin N) ℂ} {f_h : (Fin N → ℂ) → ℝ} (hS : S.PosDef)
    (hf_cont : Continuous f_h) (hf_nn : ∀ h, 0 ≤ f_h h) (hf_int : ∫ h, f_h h = 1)
    {K : ℕ → ℕ} {p : ∀ n, StdSimplex ℝ≥0 (Fin (K n))} {μ : ∀ n, Fin (K n) → Fin N → ℂ}
    {C : ∀ n, Fin (K n) → Matrix (Fin N) (Fin N) ℂ}
    (hC : ∀ n k, 0 < (p n).weights k → (C n k).PosDef)
    (hunif : TendstoUniformly (fun n ↦ gmmChannelPDF (p n) (μ n) (C n)) f_h atTop)
    (y : Fin N → ℂ) :
    Tendsto (fun n ↦ gmmClosedFormEstimator S (p n) (μ n) (C n) y) atTop
      (𝓝 (condMeanEstimator S f_h y)) := by
  have hnorm := tendsto_gmmClosedFormEstimator_of_tendstoUniformly hS hf_cont hf_nn hf_int
    hC hunif y
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) hnorm
  rw [norm_sub_rev]
  exact (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun i ↦
    PiLp.norm_apply_le (WithLp.toLp 2
      (condMeanEstimator S f_h y - gmmClosedFormEstimator S (p n) (μ n) (C n) y)) i

/-! ### Proper Complex `C₀` Universal Approximation and Asymptotic Optimality -/

/-- Under `complexGaussianRealCovariance`, the isotropic proper complex covariance `(2 * σ²) • I`
on `ℂ^N` corresponds exactly to the real isotropic covariance `σ² • I` on `ℝ^(2N)`. -/
theorem complexGaussianRealCovariance_two_mul_sq_smul_one {N : ℕ} (σ : ℝ) :
    complexGaussianRealCovariance ((2 * (σ : ℂ) ^ 2) • (1 : Matrix (Fin N) (Fin N) ℂ)) =
      (σ ^ 2) • (1 : Matrix (Fin N ⊕ Fin N) (Fin N ⊕ Fin N) ℝ) := by
  have hre : ((σ : ℂ) ^ 2).re = σ ^ 2 := by rw [← Complex.ofReal_pow, Complex.ofReal_re]
  have him : ((σ : ℂ) ^ 2).im = 0 := by rw [← Complex.ofReal_pow, Complex.ofReal_im]
  ext a b
  rcases a with i | i <;> rcases b with j | j
  · by_cases hij : i = j
    · simp [complexGaussianRealCovariance_inl_inl, hij, hre]
    · simp [complexGaussianRealCovariance_inl_inl, hij]
  · by_cases hij : i = j
    · simp [complexGaussianRealCovariance_inl_inr, hij, him]
    · simp [complexGaussianRealCovariance_inl_inr, hij]
  · by_cases hij : i = j
    · simp [complexGaussianRealCovariance_inr_inl, hij, him]
    · simp [complexGaussianRealCovariance_inr_inl, hij]
  · by_cases hij : i = j
    · simp [complexGaussianRealCovariance_inr_inr, hij, hre]
    · simp [complexGaussianRealCovariance_inr_inr, hij]

/-- Universal uniform approximation on `ℂ^N` (`C₀` density approximation): every continuous
nonnegative probability density `f_h : (Fin N → ℂ) → ℝ` vanishing along `cocompact` can be
uniformly approximated within any `ε > 0` by a finite proper complex Gaussian mixture with
positive-definite component covariances. -/
theorem exists_gmmChannelPDF_uniform_approx {N : ℕ} {f_h : (Fin N → ℂ) → ℝ}
    (hf_cont : Continuous f_h) (hf_nn : ∀ h, 0 ≤ f_h h) (hf_int : ∫ h, f_h h = 1)
    (hf_vanish : Tendsto f_h (cocompact (Fin N → ℂ)) (𝓝 0)) {ε : ℝ} (hε : 0 < ε) :
    ∃ (K : ℕ) (p : StdSimplex ℝ≥0 (Fin (K + 1))) (μ : Fin (K + 1) → Fin N → ℂ)
      (C : Fin (K + 1) → Matrix (Fin N) (Fin N) ℂ),
      (∀ k, (C k).PosDef) ∧ ∀ h, |f_h h - gmmChannelPDF p μ C h| < ε := by
  let ec : (Fin N → ℂ) ≃L[ℝ] EuclideanSpace ℝ (Fin N ⊕ Fin N) := complexToRealEuclidean (Fin N)
  let f : EuclideanSpace ℝ (Fin N ⊕ Fin N) → ℝ := fun x ↦ f_h (ec.symm x)
  have hf_cont' : Continuous f := hf_cont.comp ec.symm.continuous
  have hf_nn' : ∀ x, 0 ≤ f x := fun x ↦ hf_nn (ec.symm x)
  have hf_int' : ∫ x, f x = 1 := by
    have hmp : MeasurePreserving ec volume volume := volume_preserving_complexToRealEuclidean
    rw [← hmp.map_eq, integral_map ec.continuous.measurable.aemeasurable
      hf_cont'.aestronglyMeasurable]
    simpa only [f, ec.symm_apply_apply] using hf_int
  have hf_vanish' : Tendsto f (cocompact (EuclideanSpace ℝ (Fin N ⊕ Fin N))) (𝓝 0) :=
    hf_vanish.comp (isProperMap_iff_tendsto_cocompact.mp ec.symm.toHomeomorph.isProperMap).2
  obtain ⟨K, p, m, σ, hσ_pos, happrox⟩ :=
    exists_multivariateGaussianMixturePDFReal_uniform_approx hf_cont' hf_nn' hf_int' hf_vanish' hε
  let C₀ : Matrix (Fin N) (Fin N) ℂ := (2 * (σ : ℂ) ^ 2) • (1 : Matrix (Fin N) (Fin N) ℂ)
  have hC₀_real : complexGaussianRealCovariance C₀ =
      (σ ^ 2) • (1 : Matrix (Fin N ⊕ Fin N) (Fin N ⊕ Fin N) ℝ) :=
    complexGaussianRealCovariance_two_mul_sq_smul_one σ
  have hC₀_pos : C₀.PosDef := (posDef_complexGaussianRealCovariance_iff C₀).mp
    (hC₀_real ▸ Matrix.PosDef.one.smul (sq_pos_of_pos hσ_pos))
  refine ⟨K, p, fun k ↦ ec.symm (m k), fun _ ↦ C₀, fun _ ↦ hC₀_pos, fun h ↦ ?_⟩
  have heq : gmmChannelPDF p (fun k ↦ ec.symm (m k)) (fun _ ↦ C₀) h =
      multivariateGaussianMixturePDFReal p m
        (fun _ ↦ (σ ^ 2) • (1 : Matrix (Fin N ⊕ Fin N) (Fin N ⊕ Fin N) ℝ)) (ec h) := by
    rw [gmmChannelPDF_eq_properComplexGaussianMixturePDFReal,
      properComplexGaussianMixturePDFReal_eq_multivariateGaussianMixturePDFReal]
    have hm : (fun k ↦ complexToRealEuclidean (Fin N) (ec.symm (m k))) = m :=
      funext fun k ↦ ec.apply_symm_apply (m k)
    have hC' : (fun _ : Fin (K + 1) ↦ complexGaussianRealCovariance C₀) =
        fun _ ↦ (σ ^ 2) • (1 : Matrix (Fin N ⊕ Fin N) (Fin N ⊕ Fin N) ℝ) :=
      funext fun _ ↦ hC₀_real
    rw [hm, hC']
  rw [heq]
  simpa only [f, ec.symm_apply_apply] using happrox (ec h)

/-- Sequential uniform approximation of any continuous nonnegative probability density `f_h`
vanishing along `cocompact` by proper complex GMM densities with positive-definite covariances. -/
theorem exists_seq_gmmChannelPDF_tendstoUniformly {N : ℕ} {f_h : (Fin N → ℂ) → ℝ}
    (hf_cont : Continuous f_h) (hf_nn : ∀ h, 0 ≤ f_h h) (hf_int : ∫ h, f_h h = 1)
    (hf_vanish : Tendsto f_h (cocompact (Fin N → ℂ)) (𝓝 0)) :
    ∃ (K : ℕ → ℕ) (p : ∀ n, StdSimplex ℝ≥0 (Fin (K n)))
      (μ : ∀ n, Fin (K n) → Fin N → ℂ) (C : ∀ n, Fin (K n) → Matrix (Fin N) (Fin N) ℂ),
      (∀ n k, (C n k).PosDef) ∧
        TendstoUniformly (fun n ↦ gmmChannelPDF (p n) (μ n) (C n)) f_h atTop := by
  choose K₀ p μ C hC happrox using fun n : ℕ ↦
    exists_gmmChannelPDF_uniform_approx hf_cont hf_nn hf_int hf_vanish
      (show 0 < 1 / (n + 1 : ℝ) by positivity)
  refine ⟨fun n ↦ K₀ n + 1, p, μ, C, hC, Metric.tendstoUniformly_iff.mpr ?_⟩
  intro ε hε
  obtain ⟨M, hM⟩ := exists_nat_gt (1 / ε)
  refine eventually_atTop.mpr ⟨M, fun n hn h ↦ (Real.dist_eq _ _ ▸ happrox n h).trans ?_⟩
  rw [div_lt_iff₀ (by positivity : 0 < (n + 1 : ℝ))]
  have h1 : 1 < (M : ℝ) * ε := (div_lt_iff₀ hε).mp hM
  have h2 : (M : ℝ) < (n + 1 : ℝ) := by exact_mod_cast Nat.lt_succ_of_le hn
  nlinarith

/-- Combined universal approximation and asymptotic optimality theorem: for any positive-definite
noise covariance `S` and any continuous channel probability density `f_h` vanishing at infinity,
there exists a sequence of positive-definite proper complex GMMs converging uniformly to `f_h`
whose integral conditional mean and closed-form LMMSE estimators converge pointwise on `ℂ^N` to
the MSE-optimal estimator `condMeanEstimator S f_h`. -/
theorem exists_seq_gmmClosedFormEstimator_tendsto {N : ℕ} {S : Matrix (Fin N) (Fin N) ℂ}
    {f_h : (Fin N → ℂ) → ℝ} (hS : S.PosDef) (hf_cont : Continuous f_h)
    (hf_nn : ∀ h, 0 ≤ f_h h) (hf_int : ∫ h, f_h h = 1)
    (hf_vanish : Tendsto f_h (cocompact (Fin N → ℂ)) (𝓝 0)) :
    ∃ (K : ℕ → ℕ) (p : ∀ n, StdSimplex ℝ≥0 (Fin (K n)))
      (μ : ∀ n, Fin (K n) → Fin N → ℂ) (C : ∀ n, Fin (K n) → Matrix (Fin N) (Fin N) ℂ),
      (∀ n k, (C n k).PosDef) ∧
        TendstoUniformly (fun n ↦ gmmChannelPDF (p n) (μ n) (C n)) f_h atTop ∧
        (∀ y : Fin N → ℂ, Tendsto (fun n ↦ ‖WithLp.toLp 2
            (condMeanEstimator S f_h y - gmmCondMeanEstimator S (p n) (μ n) (C n) y)‖)
          atTop (𝓝 0)) ∧
        (∀ y : Fin N → ℂ, Tendsto (fun n ↦ ‖WithLp.toLp 2
            (condMeanEstimator S f_h y - gmmClosedFormEstimator S (p n) (μ n) (C n) y)‖)
          atTop (𝓝 0)) := by
  obtain ⟨K, p, μ, C, hC, hunif⟩ :=
    exists_seq_gmmChannelPDF_tendstoUniformly hf_cont hf_nn hf_int hf_vanish
  exact ⟨K, p, μ, C, hC, hunif,
    fun y ↦ tendsto_gmmCondMeanEstimator_of_tendstoUniformly hS hf_cont hf_nn hf_int hunif y,
    fun y ↦ tendsto_gmmClosedFormEstimator_of_tendstoUniformly hS hf_cont hf_nn hf_int
      (fun n k _ ↦ hC n k) hunif y⟩

private noncomputable def padSimplex {m K : ℕ} (hm : m ≤ K) (p : StdSimplex ℝ≥0 (Fin (m + 1))) :
    StdSimplex ℝ≥0 (Fin (K + 1)) :=
  let w : Fin (K + 1) → ℝ≥0 := fun i ↦ if h : i.val ≤ m then p.weights ⟨i.val, by omega⟩ else 0
  ⟨Finsupp.equivFunOnFinite.symm w, zero_le, by
    rw [Finsupp.sum_fintype _ _ fun _ ↦ rfl]
    change ∑ i : Fin (K + 1), w i = 1
    have hsum : ∑ i : Fin (K + 1), w i = ∑ j : Fin (m + 1), p.weights j := by
      refine (Finset.sum_of_injOn (Fin.castLE (Nat.succ_le_succ hm))
        (Fin.castLE_injective _).injOn (fun _ _ ↦ by simp) (fun i _ hi ↦ ?_)
        (fun j _ ↦ by simp [w, Nat.lt_succ_iff.mp j.isLt])).symm
      have hnot : ¬ i.val ≤ m := fun hle ↦
        hi ⟨⟨i.val, Nat.lt_succ_of_le hle⟩, Finset.mem_coe.mpr (Finset.mem_univ _), rfl⟩
      simp [w, hnot]
    rw [hsum]; simp⟩

private def idxOfBound (B : ℕ → ℕ) (K : ℕ) : ℕ → ℕ
  | 0 => 0
  | n + 1 => if B (n + 1) ≤ K then n + 1 else idxOfBound B K n

private lemma idxOfBound_bound {B : ℕ → ℕ} {K : ℕ} (h0 : B 0 ≤ K) (n : ℕ) :
    B (idxOfBound B K n) ≤ K := by
  induction n with
  | zero => exact h0
  | succ n ih =>
    dsimp [idxOfBound]
    split_ifs with h
    · exact h
    · exact ih

private lemma le_idxOfBound {B : ℕ → ℕ} {K m n : ℕ} (hmn : m ≤ n) (hm : B m ≤ K) :
    m ≤ idxOfBound B K n := by
  induction n with
  | zero => simp [Nat.le_zero.mp hmn]
  | succ n ih =>
    dsimp [idxOfBound]
    split_ifs with h
    · exact hmn
    · refine ih ((Nat.le_or_eq_of_le_succ hmn).resolve_right fun hmeq ↦ ?_)
      subst hmeq; exact h hm

private def seqUpper (K₀ : ℕ → ℕ) : ℕ → ℕ
  | 0 => K₀ 0
  | n + 1 => max (seqUpper K₀ n + 1) (K₀ (n + 1))

private lemma strictMono_seqUpper (K₀ : ℕ → ℕ) : StrictMono (seqUpper K₀) :=
  strictMono_nat_of_lt_succ fun _ ↦
    Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_left _ _)

private lemma le_seqUpper (K₀ : ℕ → ℕ) (m : ℕ) : K₀ m ≤ seqUpper K₀ m := by
  cases m with
  | zero => exact le_rfl
  | succ m => exact le_max_right _ _

/-- Combined universal approximation and asymptotic optimality indexed directly by the number of
GMM components `K + 1`. -/
theorem exists_seq_nat_gmmClosedFormEstimator_tendsto {N : ℕ} {S : Matrix (Fin N) (Fin N) ℂ}
    {f_h : (Fin N → ℂ) → ℝ} (hS : S.PosDef) (hf_cont : Continuous f_h)
    (hf_nn : ∀ h, 0 ≤ f_h h) (hf_int : ∫ h, f_h h = 1)
    (hf_vanish : Tendsto f_h (cocompact (Fin N → ℂ)) (𝓝 0)) :
    ∃ (p : ∀ K : ℕ, StdSimplex ℝ≥0 (Fin (K + 1)))
      (μ : ∀ K : ℕ, Fin (K + 1) → Fin N → ℂ)
      (C : ∀ K : ℕ, Fin (K + 1) → Matrix (Fin N) (Fin N) ℂ),
      (∀ K k, (C K k).PosDef) ∧
        TendstoUniformly (fun K ↦ gmmChannelPDF (p K) (μ K) (C K)) f_h atTop ∧
        (∀ y : Fin N → ℂ, Tendsto (fun K ↦ ‖WithLp.toLp 2
            (condMeanEstimator S f_h y - gmmCondMeanEstimator S (p K) (μ K) (C K) y)‖)
          atTop (𝓝 0)) ∧
        (∀ y : Fin N → ℂ, Tendsto (fun K ↦ ‖WithLp.toLp 2
            (condMeanEstimator S f_h y - gmmClosedFormEstimator S (p K) (μ K) (C K) y)‖)
          atTop (𝓝 0)) := by
  choose K₀ p₀ μ₀ C₀ hC₀ happrox using fun m : ℕ ↦
    exists_gmmChannelPDF_uniform_approx hf_cont hf_nn hf_int hf_vanish
      (show 0 < 1 / (m + 1 : ℝ) by positivity)
  let B : ℕ → ℕ := seqUpper K₀
  have hB_mono : StrictMono B := strictMono_seqUpper K₀
  have hK_le : ∀ m, K₀ m ≤ B m := le_seqUpper K₀
  let idx (K : ℕ) : ℕ := idxOfBound B K K
  have hidx_le : ∀ {K}, B 0 ≤ K → K₀ (idx K) ≤ K := fun hK ↦
    (hK_le _).trans (idxOfBound_bound hK _)
  let p : ∀ K : ℕ, StdSimplex ℝ≥0 (Fin (K + 1)) := fun K ↦
    if hK : B 0 ≤ K then padSimplex (hidx_le hK) (p₀ (idx K)) else StdSimplex.single 0
  let μ : ∀ K : ℕ, Fin (K + 1) → Fin N → ℂ := fun K i ↦
    if hK : B 0 ≤ K then if h : i.val ≤ K₀ (idx K) then μ₀ (idx K) ⟨i.val, by omega⟩ else 0
    else 0
  let C : ∀ K : ℕ, Fin (K + 1) → Matrix (Fin N) (Fin N) ℂ := fun K i ↦
    if hK : B 0 ≤ K then if h : i.val ≤ K₀ (idx K) then C₀ (idx K) ⟨i.val, by omega⟩ else 1
    else 1
  have hC : ∀ K k, (C K k).PosDef := fun K k ↦ by
    dsimp [C]; split_ifs with hK hk
    · exact hC₀ _ _
    · exact Matrix.PosDef.one
    · exact Matrix.PosDef.one
  have hunif : TendstoUniformly (fun K ↦ gmmChannelPDF (p K) (μ K) (C K)) f_h atTop := by
    rw [Metric.tendstoUniformly_iff]; intro ε hε
    obtain ⟨M, hM⟩ := exists_nat_gt (1 / ε)
    refine eventually_atTop.mpr ⟨max (B 0) (B M), fun K hK h ↦ ?_⟩
    have hK0 : B 0 ≤ K := (le_max_left _ _).trans hK
    have hKM : B M ≤ K := (le_max_right _ _).trans hK
    have hm_ge : M ≤ idx K := le_idxOfBound ((hB_mono.id_le M).trans hKM) hKM
    have hpdf : gmmChannelPDF (p K) (μ K) (C K) h =
        gmmChannelPDF (p₀ (idx K)) (μ₀ (idx K)) (C₀ (idx K)) h := by
      rw [gmmChannelPDF_apply, gmmChannelPDF_apply]
      refine (Finset.sum_of_injOn (Fin.castLE (Nat.succ_le_succ (hidx_le hK0)))
        (Fin.castLE_injective _).injOn (fun _ _ ↦ by simp) (fun i _ hi ↦ ?_)
        (fun j _ ↦ ?_)).symm
      · have hnot : ¬ i.val ≤ K₀ (idx K) := fun hle ↦
          hi ⟨⟨i.val, Nat.lt_succ_of_le hle⟩, Finset.mem_coe.mpr (Finset.mem_univ _), rfl⟩
        simp [p, padSimplex, hK0, hnot]
      · simp [p, μ, C, padSimplex, hK0, Nat.lt_succ_iff.mp j.isLt]
    rw [Real.dist_eq, hpdf]
    refine (happrox (idx K) h).trans ?_
    rw [div_lt_iff₀ (by positivity : 0 < (idx K + 1 : ℝ))]
    have h1 : 1 < (M : ℝ) * ε := (div_lt_iff₀ hε).mp hM
    have h2 : (M : ℝ) < (idx K + 1 : ℝ) := by exact_mod_cast Nat.lt_succ_of_le hm_ge
    nlinarith
  exact ⟨p, μ, C, hC, hunif,
    fun y ↦ tendsto_gmmCondMeanEstimator_of_tendstoUniformly hS hf_cont hf_nn hf_int hunif y,
    fun y ↦ tendsto_gmmClosedFormEstimator_of_tendstoUniformly hS hf_cont hf_nn hf_int
      (fun K k _ ↦ hC K k) hunif y⟩

/-! ### Finite Second Euclidean Moment for GMMs and `N = 2` Non-Vacuity Witness -/

private lemma integrable_norm_toLp_sq_mul_properComplexGaussianPDFReal {N : ℕ}
    (m : Fin N → ℂ) (C : Matrix (Fin N) (Fin N) ℂ) :
    Integrable (fun z : Fin N → ℂ ↦
      ‖WithLp.toLp 2 z‖ ^ 2 * properComplexGaussianPDFReal m C z) volume := by
  by_cases hC : C.PosDef
  · have hcoord : ∀ i : Fin N,
        Integrable (fun z : Fin N → ℂ ↦ ‖z i‖ ^ 2 * properComplexGaussianPDFReal m C z) volume :=
      fun i ↦ by
        have hm := integrable_norm_sq_sub_eval_properComplexGaussianMeasure m C i
        have hconst : Integrable (fun _ : Fin N → ℂ ↦ 2 * ‖m i‖ ^ 2)
            (properComplexGaussianMeasure m C) := integrable_const _
        have hzi : Integrable (fun z : Fin N → ℂ ↦ ‖z i‖ ^ 2)
            (properComplexGaussianMeasure m C) := by
          refine ((hm.const_mul 2).add hconst).mono'
            ((continuous_apply i).norm.pow 2).aestronglyMeasurable
            (Filter.Eventually.of_forall fun z ↦ ?_)
          dsimp only [Pi.add_apply]
          rw [Real.norm_of_nonneg (sq_nonneg _)]
          have htri : ‖z i‖ ≤ ‖z i - m i‖ + ‖m i‖ := by
            simpa only [sub_add_cancel] using norm_add_le (z i - m i) (m i)
          have hsq := pow_le_pow_left₀ (norm_nonneg _) htri 2
          nlinarith [sq_nonneg (‖z i - m i‖ - ‖m i‖)]
        rw [properComplexGaussianMeasure_eq_withDensity m hC,
          properComplexGaussianPDF_eq_ofReal] at hzi
        simpa only [smul_eq_mul, mul_comm] using (integrable_withDensity_ofReal_iff
          (measurable_properComplexGaussianPDFReal m C).aemeasurable
          (Filter.Eventually.of_forall (properComplexGaussianPDFReal_nonneg m C))).mp hzi
    have hsum : Integrable (fun z : Fin N → ℂ ↦
        ∑ i : Fin N, ‖z i‖ ^ 2 * properComplexGaussianPDFReal m C z) volume := by
      classical
      refine Finset.induction_on Finset.univ (by simp) fun i s hi ih ↦
        ((hcoord i).add ih).congr
          (Filter.Eventually.of_forall fun z ↦ by simp [Finset.sum_insert hi])
    exact hsum.congr (Filter.Eventually.of_forall fun z ↦ by
      dsimp only; rw [← Finset.sum_mul, EuclideanSpace.norm_sq_eq (WithLp.toLp 2 z)])
  · have hz : (fun z : Fin N → ℂ ↦
        ‖WithLp.toLp 2 z‖ ^ 2 * properComplexGaussianPDFReal m C z) = 0 := funext fun z ↦ by
      simp [properComplexGaussianPDFReal_of_not_posDef m z hC]
    rw [hz]; exact integrable_zero _ _ _

/-- Every finite proper complex GMM channel density `gmmChannelPDF p μ C` has finite second
Euclidean moment `∫ ‖h‖₂² f_h^(K)(h) dh < ∞`. -/
theorem integrable_norm_toLp_sq_mul_gmmChannelPDF {N K : ℕ} (p : StdSimplex ℝ≥0 (Fin K))
    (μ : Fin K → Fin N → ℂ) (C : Fin K → Matrix (Fin N) (Fin N) ℂ) :
    Integrable (fun h ↦ ‖WithLp.toLp 2 h‖ ^ 2 * gmmChannelPDF p μ C h) volume := by
  have heq : (fun h : Fin N → ℂ ↦ ‖WithLp.toLp 2 h‖ ^ 2 * gmmChannelPDF p μ C h) =
      fun h ↦ ∑ k : Fin K, (p.weights k : ℝ) *
        (‖WithLp.toLp 2 h‖ ^ 2 * properComplexGaussianPDFReal (μ k) (C k) h) := by
    ext h; rw [gmmChannelPDF_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ ↦ by ring
  rw [heq]
  classical
  refine Finset.induction_on Finset.univ (by simp) fun k s hk ih ↦
    (((integrable_norm_toLp_sq_mul_properComplexGaussianPDFReal (μ k) (C k)).const_mul
      (p.weights k : ℝ)).add ih).congr
      (Filter.Eventually.of_forall fun h ↦ by simp [Finset.sum_insert hk])

/-- Concrete `N = 2` non-scalar correlated Hermitian noise covariance `[[2, I], [-I, 2]]`. -/
noncomputable def witnessNoiseCov : Matrix (Fin 2) (Fin 2) ℂ :=
  !![2, Complex.I; -Complex.I, 2]

/-- Concrete equal simplex weights `(1/2, 1/2)` for the `K = 2` bimodal GMM witness. -/
noncomputable def witnessWeights : StdSimplex ℝ≥0 (Fin 2) :=
  ⟨Finsupp.equivFunOnFinite.symm (fun _ ↦ 1 / 2), zero_le, by
    rw [Finsupp.sum_fintype _ _ fun _ ↦ rfl]; norm_num⟩

/-- Concrete distinct channel component means `μ₀ = ![2, 0]`, `μ₁ = ![-2, 0]` in `ℂ^2`. -/
noncomputable def witnessMeans : Fin 2 → Fin 2 → ℂ :=
  ![![2, 0], ![-2, 0]]

/-- Concrete distinct non-diagonal Hermitian component covariances on `ℂ^2`. -/
noncomputable def witnessCovs : Fin 2 → Matrix (Fin 2) (Fin 2) ℂ :=
  ![!![2, 1; 1, 2], !![2, -1; -1, 2]]

/-- Concrete `N = 2`, `K = 2` non-Gaussian bimodal proper complex GMM channel density. -/
noncomputable def witnessChannelPDF : (Fin 2 → ℂ) → ℝ :=
  gmmChannelPDF witnessWeights witnessMeans witnessCovs

private lemma posDef_two_diag_of_off {u : ℂ} (hu : ‖u‖ = 1) :
    (!![(2 : ℂ), u; star u, 2] : Matrix (Fin 2) (Fin 2) ℂ).PosDef := by
  let M : Matrix (Fin 2) (Fin 2) ℂ := !![(2 : ℂ), u; star u, 2]
  refine Matrix.posDef_iff_dotProduct_mulVec.mpr ⟨?_, fun x hx ↦ ?_⟩
  · ext i j; fin_cases i <;> fin_cases j <;> simp
  · have hsum : star x ⬝ᵥ M.mulVec x =
        ((‖x 0‖ ^ 2 + ‖x 1‖ ^ 2 + ‖x 0 + u * x 1‖ ^ 2 : ℝ) : ℂ) := by
      have hu2 : (starRingEnd ℂ) u * u = 1 := by
        rw [Complex.conj_mul', hu]; simp
      have hsq : ∀ z : ℂ, ((‖z‖ ^ 2 : ℝ) : ℂ) = (starRingEnd ℂ) z * z := fun z ↦ by
        rw [Complex.conj_mul', Complex.ofReal_pow]
      simp only [M, dotProduct, mulVec, Fin.sum_univ_two, Matrix.of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, Complex.ofReal_add]
      rw [hsq (x 0), hsq (x 1), hsq (x 0 + u * x 1)]
      simp only [Complex.star_def, map_add, map_mul]
      calc (starRingEnd ℂ) (x 0) * (2 * x 0 + u * x 1) +
            (starRingEnd ℂ) (x 1) * ((starRingEnd ℂ) u * x 0 + 2 * x 1)
        _ = (starRingEnd ℂ) (x 0) * x 0 + (starRingEnd ℂ) (x 1) * x 1 +
            ((starRingEnd ℂ) (x 0) * x 0 + (starRingEnd ℂ) (x 0) * (u * x 1) +
              (starRingEnd ℂ) (x 1) * ((starRingEnd ℂ) u * x 0) +
              (starRingEnd ℂ) (x 1) * ((starRingEnd ℂ) u * u) * x 1) := by
          rw [hu2]; ring
        _ = _ := by ring
    have hpos : 0 < ‖x 0‖ ^ 2 + ‖x 1‖ ^ 2 + ‖x 0 + u * x 1‖ ^ 2 := by
      rcases Function.ne_iff.mp hx with ⟨i, hi⟩
      fin_cases i
      · have : 0 < ‖x 0‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hi)
        linarith [sq_nonneg ‖x 1‖, sq_nonneg ‖x 0 + u * x 1‖]
      · have : 0 < ‖x 1‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hi)
        linarith [sq_nonneg ‖x 0‖, sq_nonneg ‖x 0 + u * x 1‖]
    rw [hsum, Complex.pos_iff, Complex.ofReal_re, Complex.ofReal_im]
    exact ⟨hpos, rfl⟩

/-- `witnessNoiseCov` is positive definite and non-scalar (`S 0 1 = I`). -/
theorem witnessNoiseCov_posDef : witnessNoiseCov.PosDef := by
  have heq : witnessNoiseCov = !![(2 : ℂ), Complex.I; star Complex.I, 2] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [witnessNoiseCov]
  rw [heq]
  exact posDef_two_diag_of_off Complex.norm_I

/-- `witnessNoiseCov` is not a scalar multiple of the identity matrix. -/
theorem witnessNoiseCov_nonscalar :
    ∀ c : ℂ, witnessNoiseCov ≠ c • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  intro c h
  have h01 := congrFun (congrFun h 0) 1
  simp [witnessNoiseCov] at h01

/-- Both GMM component covariances `witnessCovs 0` and `witnessCovs 1` are positive definite. -/
theorem witnessCovs_posDef : ∀ k : Fin 2, (witnessCovs k).PosDef := by
  intro k
  fin_cases k <;> dsimp
  · have heq : witnessCovs 0 = !![(2 : ℂ), 1; star 1, 2] := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [witnessCovs]
    rw [heq]; exact posDef_two_diag_of_off (by simp)
  · have heq : witnessCovs 1 = !![(2 : ℂ), -1; star (-1), 2] := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [witnessCovs]
    rw [heq]; exact posDef_two_diag_of_off (by simp)

private lemma witnessCovs_inv_zero_zero (k : Fin 2) :
    ((witnessCovs k)⁻¹ 0 0 : ℂ) = 2 / 3 := by
  fin_cases k <;> dsimp
  · have hdet : (witnessCovs 0).det = 3 := by
      rw [Matrix.det_fin_two]; simp [witnessCovs]; norm_num
    rw [Matrix.inv_def, hdet]
    simp [Matrix.adjugate_fin_two, witnessCovs]
    norm_num
  · have hdet : (witnessCovs 1).det = 3 := by
      rw [Matrix.det_fin_two]; simp [witnessCovs]; norm_num
    rw [Matrix.inv_def, hdet]
    simp [Matrix.adjugate_fin_two, witnessCovs]
    norm_num

private lemma witnessCovs_det_re (k : Fin 2) : (witnessCovs k).det.re = 3 := by
  fin_cases k <;> dsimp <;>
    · rw [Matrix.det_fin_two]; simp [witnessCovs]; norm_num

private lemma properComplexGaussianPDFReal_midpoint_sq_ge {N : ℕ} (m : Fin N → ℂ)
    (M : Matrix (Fin N) (Fin N) ℂ) (a b : Fin N → ℂ) (hab : a + b = 0) :
    properComplexGaussianPDFReal m M a * properComplexGaussianPDFReal m M b ≤
      properComplexGaussianPDFReal m M 0 ^ 2 := by
  by_cases hM : M.PosDef
  · let A := M⁻¹
    let u := a - m
    let v := b - m
    have huv_add : u + v = (2 : ℂ) • (0 - m) := by
      ext i; have hi := congrFun hab i; dsimp [u, v] at *; linear_combination hi
    have hpara : star (u + v) ⬝ᵥ A.mulVec (u + v) + star (u - v) ⬝ᵥ A.mulVec (u - v) =
        2 * (star u ⬝ᵥ A.mulVec u + star v ⬝ᵥ A.mulVec v) := by
      simp only [star_add, star_sub, Matrix.mulVec_add, Matrix.mulVec_sub,
        add_dotProduct, sub_dotProduct, dotProduct_add, dotProduct_sub]
      ring
    have h4 : star (u + v) ⬝ᵥ A.mulVec (u + v) =
        4 * (star (0 - m) ⬝ᵥ A.mulVec (0 - m)) := by
      rw [huv_add]
      simp only [star_smul, Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul]
      norm_num; ring
    have hre_para : (star (u + v) ⬝ᵥ A.mulVec (u + v)).re +
        (star (u - v) ⬝ᵥ A.mulVec (u - v)).re =
        2 * (star u ⬝ᵥ A.mulVec u).re + 2 * (star v ⬝ᵥ A.mulVec v).re := by
      have hre := congrArg Complex.re hpara
      simp only [Complex.add_re, Complex.mul_re, Complex.re_ofNat, Complex.im_ofNat,
        zero_mul, sub_zero] at hre
      linarith
    have hre_4 : (star (u + v) ⬝ᵥ A.mulVec (u + v)).re =
        4 * (star (0 - m) ⬝ᵥ A.mulVec (0 - m)).re := by
      have hre := congrArg Complex.re h4
      simpa using hre
    have hnn_diff : 0 ≤ (star (u - v) ⬝ᵥ A.mulVec (u - v)).re :=
      hM.inv.posSemidef.re_dotProduct_nonneg (u - v)
    have hquad_ineq : 2 * (star (0 - m) ⬝ᵥ A.mulVec (0 - m)).re ≤
        (star u ⬝ᵥ A.mulVec u).re + (star v ⬝ᵥ A.mulVec v).re := by
      linarith
    rw [properComplexGaussianPDFReal_of_posDef m a hM,
      properComplexGaussianPDFReal_of_posDef m b hM,
      properComplexGaussianPDFReal_of_posDef m 0 hM]
    simp only [Fintype.card_fin]
    change (Real.exp (-(star u ⬝ᵥ A.mulVec u).re) / (Real.pi ^ N * M.det.re)) *
        (Real.exp (-(star v ⬝ᵥ A.mulVec v).re) / (Real.pi ^ N * M.det.re)) ≤
      (Real.exp (-(star (0 - m) ⬝ᵥ A.mulVec (0 - m)).re) / (Real.pi ^ N * M.det.re)) ^ 2
    let D : ℝ := Real.pi ^ N * M.det.re
    have hexp : Real.exp (-(star u ⬝ᵥ A.mulVec u).re) *
        Real.exp (-(star v ⬝ᵥ A.mulVec v).re) ≤
        Real.exp (-(star (0 - m) ⬝ᵥ A.mulVec (0 - m)).re) ^ 2 := by
      rw [← Real.exp_add, sq, ← Real.exp_add]
      exact Real.exp_le_exp.mpr (by linarith)
    calc (Real.exp (-(star u ⬝ᵥ A.mulVec u).re) / D) *
          (Real.exp (-(star v ⬝ᵥ A.mulVec v).re) / D)
      _ = (Real.exp (-(star u ⬝ᵥ A.mulVec u).re) *
            Real.exp (-(star v ⬝ᵥ A.mulVec v).re)) / D ^ 2 := by ring
      _ ≤ (Real.exp (-(star (0 - m) ⬝ᵥ A.mulVec (0 - m)).re) ^ 2) / D ^ 2 :=
        div_le_div_of_nonneg_right hexp (sq_nonneg D)
      _ = (Real.exp (-(star (0 - m) ⬝ᵥ A.mulVec (0 - m)).re) / D) ^ 2 := by ring
  · simp [properComplexGaussianPDFReal_of_not_posDef _ _ hM]

/-- The bimodal witness channel density `witnessChannelPDF` is not a single proper complex
Gaussian density for any mean `m` and covariance `M`. -/
theorem witnessChannelPDF_nonGaussian :
    ∀ (m : Fin 2 → ℂ) (M : Matrix (Fin 2) (Fin 2) ℂ),
      witnessChannelPDF ≠ properComplexGaussianPDFReal m M := by
  intro m M heq
  let a : Fin 2 → ℂ := witnessMeans 0
  let b : Fin 2 → ℂ := witnessMeans 1
  have hab : a + b = 0 := by ext i; fin_cases i <;> simp [a, b, witnessMeans]
  have hmid := properComplexGaussianPDFReal_midpoint_sq_ge m M a b hab
  rw [← heq] at hmid
  have hwt : ∀ k : Fin 2, (witnessWeights.weights k : ℝ) = 1 / 2 := by
    intro k; simp [witnessWeights]
  have hhalf : (1 / (6 * Real.pi ^ 2) : ℝ) = (1 / 2) * (1 / (3 * Real.pi ^ 2)) := by ring
  have hf_a : 1 / (6 * Real.pi ^ 2) < witnessChannelPDF a := by
    rw [witnessChannelPDF, gmmChannelPDF_apply, Fin.sum_univ_two, hwt 0, hwt 1]
    have h0 : properComplexGaussianPDFReal (witnessMeans 0) (witnessCovs 0) a =
        1 / (3 * Real.pi ^ 2) := by
      rw [properComplexGaussianPDFReal_of_posDef _ _ (witnessCovs_posDef 0)]
      simp [a, witnessCovs_det_re 0]; ring
    have h1 : 0 < properComplexGaussianPDFReal (witnessMeans 1) (witnessCovs 1) a :=
      properComplexGaussianPDFReal_pos _ _ (witnessCovs_posDef 1)
    rw [h0, hhalf]; linarith
  have hf_b : 1 / (6 * Real.pi ^ 2) < witnessChannelPDF b := by
    rw [witnessChannelPDF, gmmChannelPDF_apply, Fin.sum_univ_two, hwt 0, hwt 1]
    have h1 : properComplexGaussianPDFReal (witnessMeans 1) (witnessCovs 1) b =
        1 / (3 * Real.pi ^ 2) := by
      rw [properComplexGaussianPDFReal_of_posDef _ _ (witnessCovs_posDef 1)]
      simp [b, witnessCovs_det_re 1]; ring
    have h0 : 0 < properComplexGaussianPDFReal (witnessMeans 0) (witnessCovs 0) b :=
      properComplexGaussianPDFReal_pos _ _ (witnessCovs_posDef 0)
    rw [h1, hhalf]; linarith
  have hq0 : ∀ k : Fin 2,
      (star (0 - witnessMeans k) ⬝ᵥ (witnessCovs k)⁻¹ *ᵥ (0 - witnessMeans k)).re = 8 / 3 := by
    intro k
    have hk0 : star (0 - witnessMeans k) ⬝ᵥ (witnessCovs k)⁻¹ *ᵥ (0 - witnessMeans k) =
        4 * (witnessCovs k)⁻¹ 0 0 := by
      fin_cases k <;> dsimp <;>
        · simp [dotProduct, mulVec, Fin.sum_univ_two, witnessMeans, map_ofNat]; ring
    rw [hk0, witnessCovs_inv_zero_zero k]
    norm_num
  have hf_0 : witnessChannelPDF 0 = Real.exp (-8 / 3) / (3 * Real.pi ^ 2) := by
    rw [witnessChannelPDF, gmmChannelPDF_apply, Fin.sum_univ_two, hwt 0, hwt 1,
      properComplexGaussianPDFReal_of_posDef _ _ (witnessCovs_posDef 0),
      properComplexGaussianPDFReal_of_posDef _ _ (witnessCovs_posDef 1),
      hq0 0, hq0 1, witnessCovs_det_re 0, witnessCovs_det_re 1]
    simp only [Fintype.card_fin]
    rw [show (-8 / 3 : ℝ) = -(8 / 3) by ring]
    ring
  have hexp_lt : Real.exp (-8 / 3) < 1 / 2 := by
    have h1 : (2 : ℝ) < Real.exp (8 / 3) := by linarith [Real.add_one_le_exp (8 / 3 : ℝ)]
    rw [show (-8 / 3 : ℝ) = -(8 / 3) by ring, Real.exp_neg, ← one_div]
    exact one_div_lt_one_div_of_lt (by norm_num) h1
  have h0_lt : witnessChannelPDF 0 < 1 / (6 * Real.pi ^ 2) := by
    rw [hf_0]
    have hpi : 0 < 3 * Real.pi ^ 2 := by positivity
    have hmul : Real.exp (-8 / 3) / (3 * Real.pi ^ 2) < (1 / 2) / (3 * Real.pi ^ 2) :=
      div_lt_div_of_pos_right hexp_lt hpi
    exact hmul.trans_eq (by ring)
  have h0_nn : 0 ≤ witnessChannelPDF 0 := gmmChannelPDF_nonneg _ _ _ 0
  have hpi_nn : 0 ≤ 1 / (6 * Real.pi ^ 2) := by positivity
  nlinarith

/-- Joint non-vacuity and intended-domain satisfiability witness on `ℂ^2`: simultaneously
instantiates all hypotheses of `Defs.lean` (`hS`, `hf_cont`, `hf_nn`, `hf_int`, `hf_mom2`),
`ClosedForm.lean` (`hS`, `hC`), and `Convergence.lean` (`hS`, `hf_cont`, `hf_nn`, `hf_int`,
`hf_vanish`), together with non-degeneracy (`witnessNoiseCov` non-scalar, distinct means,
non-diagonal covariances, non-Gaussian bimodal density, MSE optimality against the zero estimator,
and closed-form GMM estimator agreement and universal asymptotic convergence). -/
theorem witness_joint_satisfiability :
    witnessNoiseCov.PosDef ∧
      (∀ c : ℂ, witnessNoiseCov ≠ c • (1 : Matrix (Fin 2) (Fin 2) ℂ)) ∧
      (∀ k : Fin 2, (witnessCovs k).PosDef) ∧
      (∀ k : Fin 2, witnessCovs k 0 1 ≠ 0) ∧
      witnessMeans 0 ≠ witnessMeans 1 ∧
      Continuous witnessChannelPDF ∧
      (∀ h, 0 ≤ witnessChannelPDF h) ∧
      (∫ h, witnessChannelPDF h = 1) ∧
      Integrable (fun h ↦ ‖WithLp.toLp 2 h‖ ^ 2 * witnessChannelPDF h) volume ∧
      Tendsto witnessChannelPDF (cocompact (Fin 2 → ℂ)) (𝓝 0) ∧
      (∀ (m : Fin 2 → ℂ) (M : Matrix (Fin 2) (Fin 2) ℂ),
        witnessChannelPDF ≠ properComplexGaussianPDFReal m M) ∧
      (condMeanEstimator witnessNoiseCov witnessChannelPDF =
        gmmClosedFormEstimator witnessNoiseCov witnessWeights witnessMeans witnessCovs) ∧
      (channelMSE witnessNoiseCov witnessChannelPDF
          (condMeanEstimator witnessNoiseCov witnessChannelPDF) ≤
        channelMSE witnessNoiseCov witnessChannelPDF 0) := by
  have hS := witnessNoiseCov_posDef
  have hC := witnessCovs_posDef
  have hf_cont : Continuous witnessChannelPDF :=
    continuous_gmmChannelPDF witnessWeights witnessMeans witnessCovs
  have hf_nn : ∀ h, 0 ≤ witnessChannelPDF h :=
    gmmChannelPDF_nonneg witnessWeights witnessMeans witnessCovs
  have hf_int : ∫ h, witnessChannelPDF h = 1 :=
    integral_gmmChannelPDF_eq_one witnessMeans (fun k _ ↦ hC k)
  have hf_mom2 : Integrable (fun h ↦ ‖WithLp.toLp 2 h‖ ^ 2 * witnessChannelPDF h) volume :=
    integrable_norm_toLp_sq_mul_gmmChannelPDF witnessWeights witnessMeans witnessCovs
  have hf_vanish : Tendsto witnessChannelPDF (cocompact (Fin 2 → ℂ)) (𝓝 0) :=
    tendsto_gmmChannelPDF_cocompact witnessWeights witnessMeans witnessCovs
  have hcf : condMeanEstimator witnessNoiseCov witnessChannelPDF =
      gmmClosedFormEstimator witnessNoiseCov witnessWeights witnessMeans witnessCovs := by
    rw [witnessChannelPDF, ← gmmCondMeanEstimator_def witnessNoiseCov witnessWeights witnessMeans
      witnessCovs]
    exact gmmCondMeanEstimator_eq_closedForm witnessMeans hS (fun k _ ↦ hC k)
  have hmse : channelMSE witnessNoiseCov witnessChannelPDF
        (condMeanEstimator witnessNoiseCov witnessChannelPDF) ≤
      channelMSE witnessNoiseCov witnessChannelPDF 0 :=
    channelMSE_condMeanEstimator_le hS hf_cont hf_nn hf_int hf_mom2
      (g := fun _ ↦ 0) measurable_const (by simp)
  refine ⟨hS, witnessNoiseCov_nonscalar, hC, ?_, ?_, hf_cont, hf_nn, hf_int, hf_mom2,
    hf_vanish, witnessChannelPDF_nonGaussian, hcf, hmse⟩
  · intro k; fin_cases k <;> simp [witnessCovs]
  · intro h; have h0 := congrFun h 0; simp [witnessMeans] at h0; norm_num at h0

end Papers.arxiv_2111_11064
end

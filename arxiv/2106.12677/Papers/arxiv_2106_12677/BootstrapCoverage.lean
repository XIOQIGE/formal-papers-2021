module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Judith J. Lok, Department of Mathematics,
   Statistics, Boston University, "Optimal estimation of coarse structural nested mean models
   with application to initiating ART in HIV infected patients", arXiv:2106.12677,
   https://arxiv.org/abs/2106.12677. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2106_12677.BootstrapResampling

import PaperLib.Probability.CentralLimitTheorem.MultivariateDelta
import PaperLib.Probability.CentralLimitTheorem.PolyaSlutsky
import PaperLib.Probability.CentralLimitTheorem.RandomWeightLyapunov
import TauCeti.MeasureTheory.Function.TendstoInDistribution
import TauCeti.MeasureTheory.Measure.ProbabilityMeasure.Cdf
import TauCeti.Probability.Distributions.Gaussian.Quantile
import TauCeti.Probability.Distributions.Gaussian.Transforms

/-!
# Efron Percentile Confidence Interval Asymptotic Coverage

Formalization under standard Lean axioms of the asymptotic validity of Efron's percentile
bootstrap confidence interval (`haart_infection_opt_arxiv.tex` Theorem `\ref{bootstrap}`,
`Webapp_opt_arxiv.tex`) for Judith J. Lok, *Optimal estimation of coarse structural nested mean
models with application to initiating ART in HIV infected patients* (`arXiv:2106.12677`).

## Source correspondence
* `haart_infection_opt_arxiv.tex` Theorem `\ref{bootstrap}` (`Webapp_opt_arxiv.tex` proof of
  Theorem `\ref{m-bootstrap}`): `centeredScaledCdf`, `centeredScaledCdf_def`,
  `centeredScaledCdf_apply`, `isCdf_centeredScaledCdf`, `genInvCdf_centeredScaledCdf`,
  `centeredScaledCdf_eq_cdf_map`, `tendsto_prob_efronQuantile_sub_asymmetric`,
  `tendsto_prob_efronQuantile_sub`, `tendsto_prob_efronQuantile_sub_of_pointwise`,
  `tendsto_measureReal_mem_Icc_quantile_efron_asymmetric`,
  `tendsto_measureReal_mem_Icc_quantile_efron`,
  `tendsto_measureReal_mem_Icc_quantile_efron_of_pointwise`,
  `zEstimator_efron_percentile_coverage_of_c1_iid_asymmetric`,
  `zEstimator_efron_percentile_coverage_of_c1_iid`,
  `coarseSNMM_efron_percentile_coverage_linear`, `coarseSNMM_efron_percentile_coverage`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set WithLp
open scoped ENNReal NNReal ProbabilityTheory InnerProductSpace Topology

namespace Papers.arxiv_2106_12677

/-! ### 1. Efron Percentile Confidence Interval Asymptotic Coverage -/

section EfronPercentileCoverage

/-- Centered and scaled cumulative distribution function `x ↦ cdf ν (θ_hat + x / r)`. -/
def centeredScaledCdf (ν : Measure ℝ) (θ_hat r x : ℝ) : ℝ := cdf ν (θ_hat + x / r)

/-- Unapplied function identity for `centeredScaledCdf`. -/
lemma centeredScaledCdf_def (ν : Measure ℝ) (θ_hat r : ℝ) :
    centeredScaledCdf ν θ_hat r = fun x ↦ cdf ν (θ_hat + x / r) := rfl

/-- Pointwise evaluation formula for `centeredScaledCdf`. -/
@[simp, grind =]
lemma centeredScaledCdf_apply (ν : Measure ℝ) (θ_hat r x : ℝ) :
    centeredScaledCdf ν θ_hat r x = cdf ν (θ_hat + x / r) := rfl

private lemma centeredScaledCdf_eq_sub_div (ν : Measure ℝ) (θ_hat : ℝ) {r : ℝ} (hr : 0 < r) :
    centeredScaledCdf ν θ_hat r = fun x ↦ cdf ν ((x - (-(r * θ_hat))) / r) := by
  ext x; rw [centeredScaledCdf_apply]; congr 1; field_simp [hr.ne']; ring

/-- Rescaling by `θ_hat` and `r > 0` preserves `ProbabilityTheory.IsCdf`. -/
lemma isCdf_centeredScaledCdf (ν : Measure ℝ) (θ_hat : ℝ) {r : ℝ} (hr : 0 < r) :
    IsCdf (centeredScaledCdf ν θ_hat r) := by
  rw [centeredScaledCdf_eq_sub_div ν θ_hat hr]; exact (isCdf_cdf ν).comp_sub_div (-(r * θ_hat)) hr

/-- Generalized inverse of `centeredScaledCdf ν θ_hat r` on `(0, 1)` equals
`r * (ν.quantile β - θ_hat)`. -/
lemma genInvCdf_centeredScaledCdf (ν : Measure ℝ) (θ_hat : ℝ) {r β : ℝ}
    (hr : 0 < r) (hβ0 : 0 < β) (hβ1 : β < 1) :
    genInvCdf (centeredScaledCdf ν θ_hat r) β = r * (ν.quantile β - θ_hat) := by
  rw [centeredScaledCdf_eq_sub_div ν θ_hat hr,
    (isCdf_cdf ν).genInvCdf_comp_sub_div (-(r * θ_hat)) hr hβ0 hβ1, genInvCdf_cdf]; ring

/-- For an a.e. measurable real statistic `T` and `r > 0`, `centeredScaledCdf (μ.map T) θ_hat r`
equals `cdf (μ.map fun y ↦ r * (T y - θ_hat))`. -/
lemma centeredScaledCdf_eq_cdf_map {α : Type*} [MeasurableSpace α] (μ : Measure α)
    [IsProbabilityMeasure μ] {T : α → ℝ} (hT : AEMeasurable T μ) (θ_hat : ℝ) {r : ℝ}
    (hr : 0 < r) :
    centeredScaledCdf (μ.map T) θ_hat r = cdf (μ.map fun y ↦ r * (T y - θ_hat)) := by
  ext x; rw [centeredScaledCdf_apply, Measure.cdf_map μ T hT,
    Measure.cdf_map μ (fun y ↦ r * (T y - θ_hat)) ((hT.sub_const θ_hat).const_mul r)]
  congr 1; ext y
  simp only [Set.mem_preimage, Set.mem_Iic, ← sub_le_iff_le_add', le_div_iff₀' hr]

private lemma tendsto_prob_efronQuantile_sub_single {Ω : Type*} [MeasurableSpace Ω]
    (P : ℕ → Measure Ω) [∀ n, IsFiniteMeasure (P n)] {ν : ℕ → Ω → Measure ℝ}
    {θ_hat : ℕ → Ω → ℝ} {r : ℕ → ℝ} (hr : ∀ᶠ n in atTop, 0 < r n) {σ : ℝ} (hσ : 0 < σ)
    (hdist : ∀ δ : ℝ, 0 < δ → Tendsto (fun (n : ℕ) ↦ (P n).real {ω |
      δ < kolmogorovCdfDist (centeredScaledCdf (ν n ω) (θ_hat n ω) (r n))
        (cdf (gaussianReal 0 (NNReal.mk (σ ^ 2) (sq_nonneg σ))))}) atTop (𝓝 0))
    {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun (n : ℕ) ↦ (P n).real {ω |
      ε < |r n * ((ν n ω).quantile β - θ_hat n ω) - σ * stdNormalQuantile β|})
      atTop (𝓝 0) := by
  classical
  let v := NNReal.mk (σ ^ 2) (sq_nonneg σ)
  have hv : v ≠ 0 := NNReal.coe_ne_zero.mp (sq_pos_of_pos hσ).ne'
  have : NullSingletonClass (gaussianReal 0 v) := nullSingletonClass_gaussianReal hv
  let F : ℕ → Ω → ℝ → ℝ := fun n ω ↦
    if 0 < r n then centeredScaledCdf (ν n ω) (θ_hat n ω) (r n) else cdf (gaussianReal 0 v)
  have hq := (isCdf_cdf (gaussianReal 0 v)).tendsto_prob_genInvCdf
    (Measure.continuous_cdf_of_noAtoms _)
    (TauCeti.Probability.strictMono_cdf_gaussianReal 0 hv) P (F := F)
    (fun n ω ↦ by
      by_cases hrn : 0 < r n
      · simp only [F, hrn, ↓reduceIte]; exact isCdf_centeredScaledCdf _ _ hrn
      · simp only [F, hrn, ↓reduceIte]; exact isCdf_cdf _)
    (fun δ hδ ↦ (hdist δ hδ).congr' (hr.mono fun n hrn ↦ by
      dsimp only [F, v]; simp only [hrn, ↓reduceIte]))
    hβ0 hβ1 hε
  refine hq.congr' (hr.mono fun n hrn ↦ measureReal_congr (Eventually.of_forall fun ω ↦ ?_))
  simp only [Set.mem_ofPred_eq, F, hrn, ↓reduceIte, genInvCdf_cdf,
    genInvCdf_centeredScaledCdf (ν n ω) (θ_hat n ω) hrn hβ0 hβ1,
    TauCeti.Probability.quantile_gaussianReal_eq_add_mul 0 v ⟨hβ0, hβ1⟩, zero_add,
    show (v : ℝ) = σ ^ 2 from rfl, Real.sqrt_sq hσ.le, stdNormalQuantile_eq_quantile]

private lemma kolmogorovCdfDist_centeredScaledCdf_tendsto_zero {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsFiniteMeasure P] {ν : ℕ → Ω → Measure ℝ} {θ_hat : ℕ → Ω → ℝ}
    {r : ℕ → ℝ} (hr : ∀ᶠ n in atTop, 0 < r n) {σ : ℝ} (hσ : 0 < σ)
    (hpoint : ∀ x : ℝ, TendstoInMeasure P
      (fun (n : ℕ) ω ↦ centeredScaledCdf (ν n ω) (θ_hat n ω) (r n) x) atTop
      (fun _ ↦ cdf (gaussianReal 0 (NNReal.mk (σ ^ 2) (sq_nonneg σ))) x)) :
    ∀ δ : ℝ, 0 < δ → Tendsto (fun (n : ℕ) ↦ P.real {ω |
      δ < kolmogorovCdfDist (centeredScaledCdf (ν n ω) (θ_hat n ω) (r n))
        (cdf (gaussianReal 0 (NNReal.mk (σ ^ 2) (sq_nonneg σ))))}) atTop (𝓝 0) := by
  classical
  let v := NNReal.mk (σ ^ 2) (sq_nonneg σ)
  have hv : v ≠ 0 := NNReal.coe_ne_zero.mp (sq_pos_of_pos hσ).ne'
  have : NullSingletonClass (gaussianReal 0 v) := nullSingletonClass_gaussianReal hv
  let F : ℕ → Ω → ℝ → ℝ := fun n ω ↦
    if 0 < r n then centeredScaledCdf (ν n ω) (θ_hat n ω) (r n) else cdf (gaussianReal 0 v)
  have hkol := tendstoInMeasure_kolmogorovCdfDist_of_pointwise
    (P := P) (F := F) (H := cdf (gaussianReal 0 v))
    (fun n ω ↦ by
      by_cases hrn : 0 < r n
      · simp only [F, hrn, ↓reduceIte]; exact (isCdf_centeredScaledCdf _ _ hrn).monotone
      · simp only [F, hrn, ↓reduceIte]; exact monotone_cdf _)
    (fun n ω x ↦ by
      by_cases hrn : 0 < r n
      · simp only [F, hrn, ↓reduceIte]; exact (isCdf_centeredScaledCdf _ _ hrn).mem_Icc x
      · simp only [F, hrn, ↓reduceIte]; exact (isCdf_cdf _).mem_Icc x)
    (monotone_cdf _) (Measure.continuous_cdf_of_noAtoms _)
    (tendsto_cdf_atBot _) (tendsto_cdf_atTop _)
    (fun x ↦ tendstoInMeasure_iff_dist.mpr fun δ hδ ↦
      ((tendstoInMeasure_iff_dist.mp (hpoint x)) δ hδ).congr' (hr.mono fun n hrn ↦ by
        dsimp only [F, v]; simp only [hrn, ↓reduceIte]))
  intro δ hδ; refine squeeze_zero' (Eventually.of_forall fun _ ↦ measureReal_nonneg)
    (hr.mono fun n hrn ↦ measureReal_mono fun ω hω ↦ ?_)
    (tendsto_measure_zero_iff_tendsto_measureReal_zero.mp
      ((tendstoInMeasure_iff_dist.mp hkol) δ hδ))
  simp only [Set.mem_ofPred_eq, Real.dist_eq, sub_zero, F, hrn, ↓reduceIte] at hω ⊢
  exact hω.le.trans (le_abs_self _)

/-- Asymmetric Efron percentile quantile endpoint convergence in probability at lower tail `α₁`
and upper tail `α₂` from Kolmogorov bootstrap CDF convergence to `N(0, σ²)`. -/
theorem tendsto_prob_efronQuantile_sub_asymmetric {Ω : Type*} [MeasurableSpace Ω]
    (P : ℕ → Measure Ω) [∀ n, IsFiniteMeasure (P n)] {ν : ℕ → Ω → Measure ℝ}
    {θ_hat : ℕ → Ω → ℝ} {r : ℕ → ℝ} (hr : ∀ᶠ n in atTop, 0 < r n) {σ : ℝ} (hσ : 0 < σ)
    (hdist : ∀ δ : ℝ, 0 < δ → Tendsto (fun (n : ℕ) ↦ (P n).real {ω |
      δ < kolmogorovCdfDist (centeredScaledCdf (ν n ω) (θ_hat n ω) (r n))
        (cdf (gaussianReal 0 (NNReal.mk (σ ^ 2) (sq_nonneg σ))))}) atTop (𝓝 0))
    {α₁ α₂ : ℝ} (hα₁0 : 0 < α₁) (hα₁1 : α₁ < 1) (hα₂0 : 0 < α₂) (hα₂1 : α₂ < 1)
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun (n : ℕ) ↦ (P n).real {ω |
      ε < |r n * ((ν n ω).quantile α₁ - θ_hat n ω) +
        σ * stdNormalQuantile (1 - α₁)|}) atTop (𝓝 0) ∧
    Tendsto (fun (n : ℕ) ↦ (P n).real {ω |
      ε < |r n * ((ν n ω).quantile (1 - α₂) - θ_hat n ω) -
        σ * stdNormalQuantile (1 - α₂)|}) atTop (𝓝 0) :=
  ⟨(tendsto_prob_efronQuantile_sub_single P hr hσ hdist hα₁0 hα₁1 hε).congr
    fun _ ↦ measureReal_congr (Eventually.of_forall fun _ ↦ by
      simp only [Set.mem_ofPred_eq, stdNormalQuantile_one_sub hα₁0 hα₁1]
      ring_nf),
    tendsto_prob_efronQuantile_sub_single P hr hσ hdist (by linarith) (by linarith) hε⟩

/-- Efron percentile quantile endpoint convergence in probability from Kolmogorov bootstrap CDF
convergence to `N(0, σ²)`. -/
theorem tendsto_prob_efronQuantile_sub {Ω : Type*} [MeasurableSpace Ω] (P : ℕ → Measure Ω)
    [∀ n, IsFiniteMeasure (P n)] {ν : ℕ → Ω → Measure ℝ} {θ_hat : ℕ → Ω → ℝ} {r : ℕ → ℝ}
    (hr : ∀ᶠ n in atTop, 0 < r n) {σ : ℝ} (hσ : 0 < σ)
    (hdist : ∀ δ : ℝ, 0 < δ → Tendsto (fun (n : ℕ) ↦ (P n).real {ω |
      δ < kolmogorovCdfDist (centeredScaledCdf (ν n ω) (θ_hat n ω) (r n))
        (cdf (gaussianReal 0 (NNReal.mk (σ ^ 2) (sq_nonneg σ))))}) atTop (𝓝 0))
    {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun (n : ℕ) ↦ (P n).real {ω |
      ε < |r n * ((ν n ω).quantile (α / 2) - θ_hat n ω) +
        σ * stdNormalQuantile (1 - α / 2)|}) atTop (𝓝 0) ∧
    Tendsto (fun (n : ℕ) ↦ (P n).real {ω |
      ε < |r n * ((ν n ω).quantile (1 - α / 2) - θ_hat n ω) -
        σ * stdNormalQuantile (1 - α / 2)|}) atTop (𝓝 0) :=
  tendsto_prob_efronQuantile_sub_asymmetric P hr hσ hdist
    (half_pos hα0) (by linarith) (half_pos hα0) (by linarith) hε

/-- Efron percentile quantile endpoint convergence in probability from pointwise convergence in
`P`-measure of the centered and scaled bootstrap CDFs. -/
theorem tendsto_prob_efronQuantile_sub_of_pointwise {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsFiniteMeasure P] {ν : ℕ → Ω → Measure ℝ} {θ_hat : ℕ → Ω → ℝ}
    {r : ℕ → ℝ} (hr : ∀ᶠ n in atTop, 0 < r n) {σ : ℝ} (hσ : 0 < σ)
    (hpoint : ∀ x : ℝ, TendstoInMeasure P
      (fun (n : ℕ) ω ↦ centeredScaledCdf (ν n ω) (θ_hat n ω) (r n) x) atTop
      (fun _ ↦ cdf (gaussianReal 0 (NNReal.mk (σ ^ 2) (sq_nonneg σ))) x))
    {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun (n : ℕ) ↦ P.real {ω |
      ε < |r n * ((ν n ω).quantile (α / 2) - θ_hat n ω) +
        σ * stdNormalQuantile (1 - α / 2)|}) atTop (𝓝 0) ∧
    Tendsto (fun (n : ℕ) ↦ P.real {ω |
      ε < |r n * ((ν n ω).quantile (1 - α / 2) - θ_hat n ω) -
        σ * stdNormalQuantile (1 - α / 2)|}) atTop (𝓝 0) :=
  tendsto_prob_efronQuantile_sub (fun _ ↦ P) hr hσ
    (kolmogorovCdfDist_centeredScaledCdf_tendsto_zero P hr hσ hpoint) hα0 hα1 hε

/-- Exact `1 - α₁ - α₂` asymptotic coverage of Efron's asymmetric percentile confidence interval
`[(ν n ω).quantile α₁, (ν n ω).quantile (1 - α₂)]` from weak Gaussian convergence of
`r n * (θ_hat n ω - θ₀)` and Kolmogorov bootstrap CDF convergence in probability. -/
theorem tendsto_measureReal_mem_Icc_quantile_efron_asymmetric {Ω : Type*} [MeasurableSpace Ω]
    (P : ℕ → Measure Ω) [∀ n, IsProbabilityMeasure (P n)] {ν : ℕ → Ω → Measure ℝ}
    {θ_hat : ℕ → Ω → ℝ} {r : ℕ → ℝ} (hr : ∀ᶠ n in atTop, 0 < r n) {θ₀ σ : ℝ} (hσ : 0 < σ)
    {α₁ α₂ : ℝ} (hα₁ : 0 < α₁) (hα₂ : 0 < α₂) (hα_sum : α₁ + α₂ < 1)
    (hCLT : TendstoInDistribution (fun (n : ℕ) ω ↦ r n * (θ_hat n ω - θ₀)) atTop (id : ℝ → ℝ) P
      (gaussianReal 0 (NNReal.mk (σ ^ 2) (sq_nonneg σ))))
    (hdist : ∀ δ : ℝ, 0 < δ → Tendsto (fun (n : ℕ) ↦ (P n).real {ω |
      δ < kolmogorovCdfDist (centeredScaledCdf (ν n ω) (θ_hat n ω) (r n))
        (cdf (gaussianReal 0 (NNReal.mk (σ ^ 2) (sq_nonneg σ))))}) atTop (𝓝 0)) :
    Tendsto (fun (n : ℕ) ↦ (P n).real {ω | θ₀ ∈
      Set.Icc ((ν n ω).quantile α₁) ((ν n ω).quantile (1 - α₂))}) atTop (𝓝 (1 - α₁ - α₂)) := by
  let v := NNReal.mk (σ ^ 2) (sq_nonneg σ)
  have hv : v ≠ 0 := NNReal.coe_ne_zero.mp (sq_pos_of_pos hσ).ne'
  have : NullSingletonClass (gaussianReal 0 v) := nullSingletonClass_gaussianReal hv
  let G := cdf (gaussianReal 0 v); let Z : ℕ → Ω → ℝ := fun n ω ↦ r n * (θ_hat n ω - θ₀)
  have hcdf_sup := (tendstoInDistribution_iff_tendsto_sSup_abs_cdf_gaussianReal_sub hv
    hCLT.forall_aemeasurable (HasLaw.id (μ := gaussianReal 0 v))).mp hCLT
  have hcdf_pt (x : ℝ) : Tendsto (fun (n : ℕ) ↦ cdf ((P n).map (Z n)) x) atTop (𝓝 (G x)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) hcdf_sup
    rw [Real.norm_eq_abs, Measure.cdf_map (P n) (Z n) (hCLT.forall_aemeasurable n)]
    have hbdd := bddAbove_range_abs_cdf_sub ((P n).map (Z n)) (gaussianReal 0 v)
    simp_rw [Measure.cdf_map (P n) (Z n) (hCLT.forall_aemeasurable n)] at hbdd
    exact le_csSup hbdd ⟨x, rfl⟩
  have hIoc (a b : ℝ) (hab : a ≤ b) :
      Tendsto (fun (n : ℕ) ↦ (P n).real {ω | Z n ω ∈ Set.Ioc a b}) atTop (𝓝 (G b - G a)) := by
    simp_rw [show ∀ n, (P n).real {ω | Z n ω ∈ Set.Ioc a b} =
        cdf ((P n).map (Z n)) b - cdf ((P n).map (Z n)) a from fun n ↦ by
      rw [← Measure.measureReal_Ioc_eq_cdf_sub _ hab, Measure.real_def, Measure.real_def]
      congr 1; exact (Measure.map_apply_of_aemeasurable (hCLT.forall_aemeasurable n)
        measurableSet_Ioc).symm]
    exact (hcdf_pt b).sub (hcdf_pt a)
  let q₁ : ℝ := σ * stdNormalQuantile (1 - α₁)
  let q₂ : ℝ := σ * stdNormalQuantile (1 - α₂)
  have hq_gap : 0 < q₁ + q₂ := by
    have hlt : stdNormalQuantile α₂ < stdNormalQuantile (1 - α₁) :=
      strictMonoOn_stdNormalQuantile ⟨hα₂, by linarith⟩ ⟨by linarith, by linarith⟩ (by linarith)
    have hsum : 0 < stdNormalQuantile (1 - α₁) + stdNormalQuantile (1 - α₂) := by
      rw [stdNormalQuantile_one_sub hα₂ (by linarith)]; linarith
    dsimp [q₁, q₂]; nlinarith
  have hGnq₂ : G (-q₂) = α₂ := by
    dsimp [G, q₂]; rw [TauCeti.Probability.cdf_gaussianReal_eq_cdf_zero_one 0 hv, sub_zero,
      show (v : ℝ) = σ ^ 2 from rfl, Real.sqrt_sq hσ.le, neg_div,
      mul_div_cancel_left₀ _ hσ.ne', TauCeti.Probability.cdf_gaussianReal_zero_one_neg,
      cdf_gaussianReal_stdNormalQuantile (by linarith) (by linarith)]; ring
  have hGq₁ : G q₁ = 1 - α₁ := by
    dsimp [G, q₁]; rw [TauCeti.Probability.cdf_gaussianReal_eq_cdf_zero_one 0 hv, sub_zero,
      show (v : ℝ) = σ ^ 2 from rfl, Real.sqrt_sq hσ.le, mul_div_cancel_left₀ _ hσ.ne',
      cdf_gaussianReal_stdNormalQuantile (by linarith) (by linarith)]
  have hG_cont : Continuous G := Measure.continuous_cdf_of_noAtoms _
  have ht_hi : Tendsto (fun t : ℝ ↦ G (q₁ + t) - G (-q₂ - t)) (𝓝 0) (𝓝 (1 - α₁ - α₂)) := by
    have h1 : Tendsto (fun t : ℝ ↦ G (q₁ + t)) (𝓝 0) (𝓝 (G q₁)) := by
      have hc : Continuous (fun t : ℝ ↦ G (q₁ + t)) :=
        hG_cont.comp (continuous_const.add continuous_id)
      simpa using hc.tendsto 0
    have h2 : Tendsto (fun t : ℝ ↦ G (-q₂ - t)) (𝓝 0) (𝓝 (G (-q₂))) := by
      have hc : Continuous (fun t : ℝ ↦ G (-q₂ - t)) :=
        hG_cont.comp (continuous_const.sub continuous_id)
      simpa using hc.tendsto 0
    rw [show (1 - α₁ - α₂ : ℝ) = G q₁ - G (-q₂) by rw [hGq₁, hGnq₂]]
    exact h1.sub h2
  have ht_lo : Tendsto (fun t : ℝ ↦ G (q₁ - t) - G (-q₂ + t)) (𝓝 0) (𝓝 (1 - α₁ - α₂)) := by
    have h1 : Tendsto (fun t : ℝ ↦ G (q₁ - t)) (𝓝 0) (𝓝 (G q₁)) := by
      have hc : Continuous (fun t : ℝ ↦ G (q₁ - t)) :=
        hG_cont.comp (continuous_const.sub continuous_id)
      simpa using hc.tendsto 0
    have h2 : Tendsto (fun t : ℝ ↦ G (-q₂ + t)) (𝓝 0) (𝓝 (G (-q₂))) := by
      have hc : Continuous (fun t : ℝ ↦ G (-q₂ + t)) :=
        hG_cont.comp (continuous_const.add continuous_id)
      simpa using hc.tendsto 0
    rw [show (1 - α₁ - α₂ : ℝ) = G q₁ - G (-q₂) by rw [hGq₁, hGnq₂]]
    exact h1.sub h2
  rw [Metric.tendsto_nhds]; intro η hη
  obtain ⟨δ_hi, hδ_hi_pos, hδ_hi⟩ := Metric.tendsto_nhds_nhds.mp ht_hi (η / 2) (half_pos hη)
  obtain ⟨δ_lo, hδ_lo_pos, hδ_lo⟩ := Metric.tendsto_nhds_nhds.mp ht_lo (η / 2) (half_pos hη)
  let ε : ℝ := min ((q₁ + q₂) / 4) (min (δ_hi / 2) (δ_lo / 2))
  have hε_pos : 0 < ε := by positivity
  have hG_hi_lt : G (q₁ + ε) - G (-q₂ - ε) < (1 - α₁ - α₂) + η / 2 := by
    have hd : dist ε 0 < δ_hi := by
      rw [Real.dist_eq, sub_zero, abs_of_pos hε_pos]
      exact (min_le_right _ _).trans_lt ((min_le_left _ _).trans_lt (half_lt_self hδ_hi_pos))
    linarith [(abs_lt.mp (Real.dist_eq _ _ ▸ hδ_hi hd)).2]
  have hG_lo_gt : (1 - α₁ - α₂) - η / 2 < G (q₁ - ε) - G (-q₂ + ε) := by
    have hd : dist ε 0 < δ_lo := by
      rw [Real.dist_eq, sub_zero, abs_of_pos hε_pos]
      exact (min_le_right _ _).trans_lt ((min_le_right _ _).trans_lt (half_lt_self hδ_lo_pos))
    linarith [(abs_lt.mp (Real.dist_eq _ _ ▸ hδ_lo hd)).1]
  obtain ⟨hQ_lo, hQ_hi⟩ := tendsto_prob_efronQuantile_sub_asymmetric P hr hσ hdist
    hα₁ (by linarith) hα₂ (by linarith) (half_pos hε_pos)
  filter_upwards [hr, hQ_lo.eventually (gt_mem_nhds (by positivity : 0 < η / 6)),
    hQ_hi.eventually (gt_mem_nhds (by positivity : 0 < η / 6)),
    (hIoc (-q₂ - ε) (q₁ + ε) (by linarith)).eventually (gt_mem_nhds hG_hi_lt),
    (hIoc (-q₂ + ε) (q₁ - ε)
      (by linarith [min_le_left ((q₁ + q₂) / 4) (min (δ_hi / 2) (δ_lo / 2))])).eventually
      (lt_mem_nhds hG_lo_gt)] with n hrn hA1 hA2 hup hlo
  let L : Ω → ℝ := fun ω ↦ (ν n ω).quantile α₁
  let U : Ω → ℝ := fun ω ↦ (ν n ω).quantile (1 - α₂)
  let A₁ := {ω | ε / 2 < |r n * (L ω - θ_hat n ω) + q₁|}
  let A₂ := {ω | ε / 2 < |r n * (U ω - θ_hat n ω) - q₂|}
  have hsub_up : {ω | θ₀ ∈ Set.Icc (L ω) (U ω)} ⊆
      {ω | Z n ω ∈ Set.Ioc (-q₂ - ε) (q₁ + ε)} ∪ (A₁ ∪ A₂) := by
    intro ω hω
    simp only [Set.mem_ofPred_eq, Set.mem_union, Set.mem_Icc, Set.mem_Ioc, A₁, A₂] at hω ⊢
    by_contra hbad; push Not at hbad; rcases hbad with ⟨hZ, h1, h2⟩
    have hL : r n * (L ω - θ_hat n ω) ≤ -Z n ω := by
      nlinarith [mul_le_mul_of_nonneg_left hω.1 hrn.le]
    have hU : -Z n ω ≤ r n * (U ω - θ_hat n ω) := by
      nlinarith [mul_le_mul_of_nonneg_left hω.2 hrn.le]
    obtain ⟨h1l, _⟩ := abs_le.mp h1; obtain ⟨_, h2r⟩ := abs_le.mp h2
    by_cases hZ1 : -q₂ - ε < Z n ω
    · have := hZ hZ1; linarith
    · linarith
  have hsub_lo : {ω | Z n ω ∈ Set.Ioc (-q₂ + ε) (q₁ - ε)} ⊆
      {ω | θ₀ ∈ Set.Icc (L ω) (U ω)} ∪ (A₁ ∪ A₂) := by
    intro ω hω
    simp only [Set.mem_ofPred_eq, Set.mem_union, Set.mem_Icc, Set.mem_Ioc, A₁, A₂] at hω ⊢
    by_contra hbad; push Not at hbad; rcases hbad with ⟨hIcc, h1, h2⟩
    obtain ⟨_, h1r⟩ := abs_le.mp h1; obtain ⟨h2l, _⟩ := abs_le.mp h2
    have hL0 : L ω ≤ θ₀ := (mul_le_mul_iff_right₀ hrn).mp (by linarith [hω.2])
    have hU0 : θ₀ ≤ U ω := (mul_le_mul_iff_right₀ hrn).mp (by linarith [hω.1])
    linarith [hIcc hL0]
  have hm_up : (P n).real {ω | θ₀ ∈ Set.Icc (L ω) (U ω)} ≤
      (P n).real {ω | Z n ω ∈ Set.Ioc (-q₂ - ε) (q₁ + ε)} + (P n).real A₁ + (P n).real A₂ :=
    (measureReal_mono hsub_up).trans ((measureReal_union_le _ _).trans
      ((add_le_add le_rfl (measureReal_union_le A₁ A₂)).trans_eq (add_assoc _ _ _).symm))
  have hm_lo : (P n).real {ω | Z n ω ∈ Set.Ioc (-q₂ + ε) (q₁ - ε)} ≤
      (P n).real {ω | θ₀ ∈ Set.Icc (L ω) (U ω)} + (P n).real A₁ + (P n).real A₂ :=
    (measureReal_mono hsub_lo).trans ((measureReal_union_le _ _).trans
      ((add_le_add le_rfl (measureReal_union_le A₁ A₂)).trans_eq (add_assoc _ _ _).symm))
  rw [Real.dist_eq, abs_lt]; exact ⟨by linarith, by linarith⟩

/-- Exact `1 - α` asymptotic coverage of Efron's percentile confidence interval
`[(ν n ω).quantile (α / 2), (ν n ω).quantile (1 - α / 2)]` from weak Gaussian convergence of
`r n * (θ_hat n ω - θ₀)` and Kolmogorov bootstrap CDF convergence in probability. -/
theorem tendsto_measureReal_mem_Icc_quantile_efron {Ω : Type*} [MeasurableSpace Ω]
    (P : ℕ → Measure Ω) [∀ n, IsProbabilityMeasure (P n)] {ν : ℕ → Ω → Measure ℝ}
    {θ_hat : ℕ → Ω → ℝ} {r : ℕ → ℝ} (hr : ∀ᶠ n in atTop, 0 < r n) {θ₀ σ : ℝ} (hσ : 0 < σ)
    {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hCLT : TendstoInDistribution (fun (n : ℕ) ω ↦ r n * (θ_hat n ω - θ₀)) atTop (id : ℝ → ℝ) P
      (gaussianReal 0 (NNReal.mk (σ ^ 2) (sq_nonneg σ))))
    (hdist : ∀ δ : ℝ, 0 < δ → Tendsto (fun (n : ℕ) ↦ (P n).real {ω |
      δ < kolmogorovCdfDist (centeredScaledCdf (ν n ω) (θ_hat n ω) (r n))
        (cdf (gaussianReal 0 (NNReal.mk (σ ^ 2) (sq_nonneg σ))))}) atTop (𝓝 0)) :
    Tendsto (fun (n : ℕ) ↦ (P n).real {ω | θ₀ ∈
      Set.Icc ((ν n ω).quantile (α / 2)) ((ν n ω).quantile (1 - α / 2))}) atTop (𝓝 (1 - α)) := by
  rw [show (1 - α : ℝ) = 1 - α / 2 - α / 2 by ring]
  exact tendsto_measureReal_mem_Icc_quantile_efron_asymmetric P hr hσ
    (half_pos hα0) (half_pos hα0) (by linarith) hCLT hdist

/-- Exact `1 - α` asymptotic coverage of Efron's percentile confidence interval from weak Gaussian
convergence of `r n * (θ_hat n ω - θ₀)` and pointwise convergence in `P`-measure of the centered
and scaled bootstrap CDFs. -/
theorem tendsto_measureReal_mem_Icc_quantile_efron_of_pointwise {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] {ν : ℕ → Ω → Measure ℝ} {θ_hat : ℕ → Ω → ℝ}
    {r : ℕ → ℝ} (hr : ∀ᶠ n in atTop, 0 < r n) {θ₀ σ : ℝ} (hσ : 0 < σ)
    {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hCLT : TendstoInDistribution (fun (n : ℕ) ω ↦ r n * (θ_hat n ω - θ₀)) atTop (id : ℝ → ℝ)
      (fun _ ↦ P) (gaussianReal 0 (NNReal.mk (σ ^ 2) (sq_nonneg σ))))
    (hpoint : ∀ x : ℝ, TendstoInMeasure P
      (fun (n : ℕ) ω ↦ centeredScaledCdf (ν n ω) (θ_hat n ω) (r n) x) atTop
      (fun _ ↦ cdf (gaussianReal 0 (NNReal.mk (σ ^ 2) (sq_nonneg σ))) x)) :
    Tendsto (fun (n : ℕ) ↦ P.real {ω | θ₀ ∈
      Set.Icc ((ν n ω).quantile (α / 2)) ((ν n ω).quantile (1 - α / 2))}) atTop (𝓝 (1 - α)) :=
  tendsto_measureReal_mem_Icc_quantile_efron (fun _ ↦ P) hr hσ hα0 hα1 hCLT
    (kolmogorovCdfDist_centeredScaledCdf_tendsto_zero P hr hσ hpoint)

private lemma integrable_of_lip_memLp {Ω E P F : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
    [PseudoMetricSpace P] [NormedAddCommGroup F] [MeasurableSpace F] [BorelSpace F]
    [SecondCountableTopology F] {μ : Measure Ω} {X : Ω → E} {Φ : E → P → F}
    {env : E → ℝ} {S : Set P} {p₀ : P} {B_R : ℝ} (hX : Measurable X)
    (hΦ_m : ∀ p ∈ S, Measurable (fun e ↦ Φ e p)) (hp₀_S : p₀ ∈ S)
    (hdist : ∀ p ∈ S, dist p p₀ ≤ B_R) (henv_nn : ∀ e, 0 ≤ env e)
    (hlip : ∀ e, ∀ p₁ ∈ S, ∀ p₂ ∈ S, ‖Φ e p₁ - Φ e p₂‖ ≤ env e * dist p₁ p₂)
    (hp₀_int : Integrable (fun ω ↦ Φ (X ω) p₀) μ) (henv_int : Integrable (fun ω ↦ env (X ω)) μ) :
    ∀ p ∈ S, Integrable (fun ω ↦ Φ (X ω) p) μ := fun p hp ↦
  (hp₀_int.norm.add (henv_int.mul_const B_R)).mono' ((hΦ_m p hp).comp hX).aestronglyMeasurable
    (Eventually.of_forall fun ω ↦ by
      have htri := norm_sub_norm_le (Φ (X ω) p) (Φ (X ω) p₀)
      have hle := (hlip (X ω) p hp p₀ hp₀_S).trans
        (mul_le_mul_of_nonneg_left (hdist p hp) (henv_nn _))
      change ‖Φ (X ω) p‖ ≤ ‖Φ (X ω) p₀‖ + env (X ω) * B_R; linarith)

private lemma tendstoInDistribution_inner_of_multivariateGaussian {α : ℕ → Type*}
    [∀ n, MeasurableSpace (α n)] {P : ∀ n, Measure (α n)} [∀ n, IsProbabilityMeasure (P n)]
    {d : ℕ} {Y : ∀ n, α n → EuclideanSpace ℝ (Fin d)} {c c' : ℕ → EuclideanSpace ℝ (Fin d)}
    {r : ℕ → ℝ} {q : EuclideanSpace ℝ (Fin d)} {Sigma : Matrix (Fin d) (Fin d) ℝ}
    (hSigma : Sigma.PosSemidef) {σ : ℝ} (hσ : σ ^ 2 = q.ofLp ⬝ᵥ Sigma.mulVec q.ofLp)
    (hY : TendstoInDistribution (fun n z ↦ r n • (Y n z - c n)) atTop id P
      (multivariateGaussian 0 Sigma)) (hc : ∀ n, c' n = c n)
    (hmeas : ∀ n, AEMeasurable (fun z ↦ r n * (⟪q, Y n z⟫_ℝ - ⟪q, c' n⟫_ℝ)) (P n)) :
    TendstoInDistribution (fun n z ↦ r n * (⟪q, Y n z⟫_ℝ - ⟪q, c' n⟫_ℝ)) atTop id P
      (gaussianReal 0 (NNReal.mk (σ ^ 2) (sq_nonneg σ))) := by
  have h1 := hY.continuous_comp (g := fun z ↦ ⟪q, z⟫_ℝ) (continuous_const.inner continuous_id)
  have hq_eq : ⟪q, (Matrix.toEuclideanLin Sigma) q⟫_ℝ = σ ^ 2 := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, Matrix.ofLp_toLpLin,
      Matrix.toLin'_apply, dotProduct_comm, ← hσ]
  have hmap : (multivariateGaussian 0 Sigma).map (fun z ↦ ⟪q, z⟫_ℝ) =
      (gaussianReal 0 (NNReal.mk (σ ^ 2) (sq_nonneg σ))).map id := by
    rw [Measure.map_id, TauCeti.Probability.map_inner_multivariateGaussian 0 q hSigma,
      inner_zero_right]
    congr 1; apply NNReal.coe_injective
    rw [Real.coe_toNNReal _ (by rw [hq_eq]; exact sq_nonneg σ), hq_eq]
    rfl
  refine ⟨hmeas, aemeasurable_id, ?_⟩
  have hpeq : (⟨(multivariateGaussian 0 Sigma).map (fun z ↦ ⟪q, z⟫_ℝ), inferInstance⟩ :
      ProbabilityMeasure ℝ) =
      ⟨(gaussianReal 0 (NNReal.mk (σ ^ 2) (sq_nonneg σ))).map id, inferInstance⟩ :=
    Subtype.ext hmap
  rw [← hpeq]
  exact h1.tendsto.congr fun n ↦
    Subtype.ext (congrArg (fun f ↦ (P n).map f) (funext fun x ↦ by
      simp [Function.comp_apply, inner_smul_right, inner_sub_right, hc n]))

private lemma sampleAvgFin_le_of_tendsto_div {Ω E : Type*} {X : ℕ → Ω → E} {u : ℕ → ℕ}
    (hu : Tendsto (fun j ↦ u j + 1) atTop atTop) {ω : Ω} {g : E → ℝ} {L : ℝ}
    (hg : Tendsto (fun n ↦ (∑ k ∈ Finset.range n, g (X k ω)) / (n : ℝ)) atTop (𝓝 L)) :
    ∀ᶠ j in atTop, sampleAvgFin g (fun i : Fin (u j + 1) ↦ X i.1 ω) ≤ L + 1 :=
  ((hg.comp hu).eventually (ge_mem_nhds (lt_add_one L))).mono fun j hj ↦ by
    simpa only [Function.comp_apply, sampleAvgFin_def, smul_eq_mul, Fintype.card_fin,
      Fin.sum_univ_eq_sum_range (fun k ↦ g (X k ω)), div_eq_inv_mul, mul_comm] using hj

private lemma inv_mul_sampleAvgFin_tendsto_zero {Ω E : Type*} {X : ℕ → Ω → E} {u : ℕ → ℕ}
    (hu : Tendsto (fun j ↦ u j + 1) atTop atTop) {ω : Ω} {g : E → ℝ} {L : ℝ}
    (hg : Tendsto (fun n ↦ (∑ k ∈ Finset.range n, g (X k ω)) / (n : ℝ)) atTop (𝓝 L)) :
    Tendsto (fun j ↦ ((u j + 1 : ℕ) : ℝ)⁻¹ *
      sampleAvgFin g (fun i : Fin (u j + 1) ↦ X i.1 ω)) atTop (𝓝 0) := by
  have h1 : Tendsto (fun j ↦ sampleAvgFin g (fun i : Fin (u j + 1) ↦ X i.1 ω)) atTop (𝓝 L) :=
    (hg.comp hu).congr fun j ↦ by simp [Function.comp_apply, sampleAvgFin_def, smul_eq_mul,
      Fintype.card_fin, Fin.sum_univ_eq_sum_range (fun k ↦ g (X k ω)), div_eq_inv_mul]
  simpa only [Function.comp_apply, zero_mul] using
    (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp hu)).mul h1

private lemma var_sq_bound_of_lip {Ω E P' F' : Type*} [PseudoMetricSpace P']
    [NormedAddCommGroup F'] {X : ℕ → Ω → E} {u : ℕ → ℕ} {ω : Ω} {ψ : E → P' → F'}
    {e_lip : E → ℝ} {S' : Set P'} {p₀ : P'} {B_R : ℝ} (hp₀ : p₀ ∈ S')
    (hlip : ∀ e, ∀ p ∈ S', ∀ p' ∈ S', ‖ψ e p - ψ e p'‖ ≤ e_lip e * dist p p')
    (hdist_bd : ∀ p ∈ S', dist p p₀ ≤ B_R)
    (h0_zero : Tendsto (fun j ↦ ((u j + 1 : ℕ) : ℝ)⁻¹ *
      sampleAvgFin (fun e ↦ ‖ψ e p₀‖ ^ 2) (fun i : Fin (u j + 1) ↦ X i.1 ω)) atTop (𝓝 0))
    (he_zero : Tendsto (fun j ↦ ((u j + 1 : ℕ) : ℝ)⁻¹ *
      sampleAvgFin (fun e ↦ e_lip e ^ 2) (fun i : Fin (u j + 1) ↦ X i.1 ω)) atTop (𝓝 0)) :
    ∀ p ∈ S', Tendsto (fun j ↦ ((u j + 1 : ℕ) : ℝ)⁻¹ *
      sampleAvgFin (fun e ↦ ‖ψ e p‖ ^ 2) (fun i : Fin (u j + 1) ↦ X i.1 ω)) atTop (𝓝 0) := by
  intro p hp
  refine squeeze_zero (fun j ↦ by
      rw [sampleAvgFin_def, smul_eq_mul]
      exact mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))
        (mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))
          (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))) (fun j ↦ ?_)
    (by simpa using (h0_zero.const_mul 2).add (he_zero.const_mul (2 * B_R ^ 2)))
  simp only [sampleAvgFin_def, smul_eq_mul, Fintype.card_fin]
  have hpt (e : E) : ‖ψ e p‖ ^ 2 ≤ 2 * ‖ψ e p₀‖ ^ 2 + 2 * B_R ^ 2 * e_lip e ^ 2 := by
    by_cases hle : ‖ψ e p‖ ≤ ‖ψ e p₀‖
    · nlinarith [norm_nonneg (ψ e p), norm_nonneg (ψ e p₀),
        sq_nonneg ‖ψ e p‖, sq_nonneg ‖ψ e p₀‖, sq_nonneg (B_R * e_lip e)]
    · have hdiff := (norm_sub_norm_le (ψ e p) (ψ e p₀)).trans (hlip e p hp p₀ hp₀)
      have hsq : (e_lip e * dist p p₀) ^ 2 ≤ B_R ^ 2 * e_lip e ^ 2 := by
        rw [mul_pow, mul_comm (B_R ^ 2)]
        exact mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ dist_nonneg (hdist_bd p hp) 2) (sq_nonneg _)
      nlinarith [sq_nonneg (‖ψ e p‖ - ‖ψ e p₀‖ - e_lip e * dist p p₀),
        sq_nonneg (‖ψ e p‖ - 2 * ‖ψ e p₀‖), sq_nonneg ‖ψ e p₀‖]
  calc ((u j + 1 : ℕ) : ℝ)⁻¹ *
        (((u j + 1 : ℕ) : ℝ)⁻¹ * ∑ i : Fin (u j + 1), ‖ψ (X i.1 ω) p‖ ^ 2)
      ≤ ((u j + 1 : ℕ) : ℝ)⁻¹ * (((u j + 1 : ℕ) : ℝ)⁻¹ * ∑ i : Fin (u j + 1),
          (2 * ‖ψ (X i.1 ω) p₀‖ ^ 2 + 2 * B_R ^ 2 * e_lip (X i.1 ω) ^ 2)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
          (Finset.sum_le_sum fun i _ ↦ hpt (X i.1 ω)) (inv_nonneg.mpr (Nat.cast_nonneg _)))
          (inv_nonneg.mpr (Nat.cast_nonneg _))
    _ = _ := by
        simp only [Finset.sum_add_distrib, ← Finset.mul_sum, mul_assoc,
          Nat.cast_add, Nat.cast_one]
        ring

/-- End-to-end `(1 - α₁ - α₂)` asymptotic coverage of Efron's percentile confidence interval
`[q̂_{n, α₁}^*, q̂_{n, 1 - α₂}^*]` for any linear functional `⟪q, η₀⟫` of a `C¹` i.i.d.
Z-estimator on compact `Θ`. -/
theorem zEstimator_efron_percentile_coverage_of_c1_iid_asymmetric {Ω E : Type*}
    [MeasurableSpace Ω] [MeasurableSpace E] {μ : Measure Ω} [IsProbabilityMeasure μ] {d : ℕ}
    {Θ : Set (EuclideanSpace ℝ (Fin d))} {X : ℕ → Ω → E}
    {Φ : E → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {DΦ : E → EuclideanSpace ℝ (Fin d) →
      EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)}
    {env envD : E → ℝ} {Ψ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {DΨ : EuclideanSpace ℝ (Fin d) →
      EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)}
    {η₀ : EuclideanSpace ℝ (Fin d)} {δ₀ : ℝ} (hδ₀ : 0 < δ₀)
    {η_hat : ℕ → Ω → EuclideanSpace ℝ (Fin d)}
    {η_star : ∀ n, Ω → (Fin (n + 1) → E) → EuclideanSpace ℝ (Fin d)}
    {q : EuclideanSpace ℝ (Fin d)} {α₁ α₂ : ℝ} (hα₁ : 0 < α₁) (hα₂ : 0 < α₂)
    (hα_sum : α₁ + α₂ < 1) (hΘ : IsCompact Θ)
    (hη₀ : η₀ ∈ Θ) (hB_sub : Metric.closedBall η₀ δ₀ ⊆ Θ) (hη_mem : ∀ n ω, η_hat n ω ∈ Θ)
    (hη_meas : ∀ n, AEMeasurable (η_hat n) μ) (hη_star_mem : ∀ n ω y, η_star n ω y ∈ Θ)
    (hη_star_meas : ∀ n, Measurable (fun p : Ω × (Fin (n + 1) → E) ↦ η_star n p.1 p.2))
    (hX_meas : ∀ n, Measurable (X n)) (hindep : iIndepFun X μ)
    (hident : ∀ k, IdentDistrib (X k) (X 0) μ μ) (henv_nonneg : ∀ e, 0 ≤ env e)
    (henvD_nonneg : ∀ e, 0 ≤ envD e)
    (hΦ_lip : ∀ e, ∀ η₁ ∈ Θ, ∀ η₂ ∈ Θ, ‖Φ e η₁ - Φ e η₂‖ ≤ env e * dist η₁ η₂)
    (hΦ_meas : ∀ η ∈ Θ, Measurable (fun e ↦ Φ e η)) (henv_meas : Measurable env)
    (hΦ_Lp : MemLp (fun ω ↦ Φ (X 0 ω) η₀) 2 μ) (henv_Lp : MemLp (fun ω ↦ env (X 0 ω)) 2 μ)
    (hdiff_Φ : ∀ e, ∀ η ∈ Metric.closedBall η₀ δ₀, HasFDerivAt (Φ e) (DΦ e η) η)
    (hdiff_Ψ : ∀ η ∈ Metric.closedBall η₀ δ₀, HasFDerivAt Ψ (DΨ η) η)
    (hDΦ_lip : ∀ e, ∀ η₁ ∈ Metric.closedBall η₀ δ₀, ∀ η₂ ∈ Metric.closedBall η₀ δ₀,
      ‖DΦ e η₁ - DΦ e η₂‖ ≤ envD e * dist η₁ η₂)
    (hDΨ_cont : ContinuousOn DΨ (Metric.closedBall η₀ δ₀))
    (hDΦ_meas : ∀ η ∈ Metric.closedBall η₀ δ₀, Measurable (fun e ↦ DΦ e η))
    (henvD_meas : Measurable envD) (hDΦ_Lp : MemLp (fun ω ↦ DΦ (X 0 ω) η₀) 2 μ)
    (henvD_Lp : MemLp (fun ω ↦ envD (X 0 ω)) 2 μ)
    (hΨ_eq : ∀ η ∈ Θ, Ψ η = ∫ ω', Φ (X 0 ω') η ∂μ)
    (hDΨ_eq : ∀ η ∈ Metric.closedBall η₀ δ₀, DΨ η = ∫ ω', DΦ (X 0 ω') η ∂μ)
    (hid : HasIdentifiableZero (fun η : Θ ↦ Ψ η.1) ⟨η₀, hη₀⟩)
    (hV_unit : IsUnit ((Matrix.toEuclideanCLM (𝕜 := ℝ)).symm (DΨ η₀)).det)
    (hZ_rate : IsApproxZEstimatorAtRate atTop (fun _ ↦ μ) (fun (n : ℕ) ↦ √(n : ℝ))
      (fun n ω (η : Θ) ↦ sampleAvgVec (fun e ↦ Φ e η.1) X n ω)
      (fun n ω ↦ ⟨η_hat n ω, hη_mem n ω⟩))
    (hZ_boot : ∀ᵐ ω ∂μ, ∀ ε : ℝ, 0 < ε → Tendsto (fun (n : ℕ) ↦
      (bootstrapSampleLaw (Fin (n + 1)) (fun i : Fin (n + 1) ↦ X i.1 ω)).real
        {y | ε ≤ ‖√((n + 1 : ℕ) : ℝ) •
          sampleAvgFin (fun e ↦ Φ e (η_star n ω y)) y‖}) atTop (𝓝 0))
    (hq_pos :
      let V : Matrix (Fin d) (Fin d) ℝ := (Matrix.toEuclideanCLM (𝕜 := ℝ)).symm (DΨ η₀)
      let S : Matrix (Fin d) (Fin d) ℝ := TauCeti.covMatrix (μ.map (fun ω ↦ Φ (X 0 ω) η₀))
      0 < q.ofLp ⬝ᵥ (V⁻¹ * S * V⁻¹.transpose).mulVec q.ofLp) :
    Tendsto (fun (n : ℕ) ↦ μ.real {ω | ⟪q, η₀⟫_ℝ ∈ Set.Icc
      ((bootstrapLaw (Fin (n + 1)) (fun y ↦ ⟪q, η_star n ω y⟫_ℝ)
        (fun i : Fin (n + 1) ↦ X i.1 ω)).quantile α₁)
      ((bootstrapLaw (Fin (n + 1)) (fun y ↦ ⟪q, η_star n ω y⟫_ℝ)
        (fun i : Fin (n + 1) ↦ X i.1 ω)).quantile (1 - α₂))}) atTop (𝓝 (1 - α₁ - α₂)) := by
  classical
  let V := (Matrix.toEuclideanCLM (𝕜 := ℝ)).symm (DΨ η₀)
  let S := TauCeti.covMatrix (μ.map (fun ω ↦ Φ (X 0 ω) η₀))
  let Sigma := V⁻¹ * S * V⁻¹.transpose
  have hS_psd : S.PosSemidef := posSemidef_covMatrix_map hΦ_Lp
  have hSigma_psd : Sigma.PosSemidef := posSemidef_mul_mul_transpose hS_psd V⁻¹
  have hpair : Pairwise fun i j ↦ IndepFun (X i) (X j) μ := fun _ _ hij ↦ hindep.indepFun hij
  have henv_int := henv_Lp.integrable one_le_two; have henvD_int := henvD_Lp.integrable one_le_two
  obtain ⟨R, hR⟩ := hΘ.isBounded.subset_closedBall η₀
  have hR_le (η : EuclideanSpace ℝ (Fin d)) (hη : η ∈ Θ) : dist η η₀ ≤ max R 0 :=
    (Metric.mem_closedBall.mp (hR hη)).trans (le_max_left _ _)
  have hΦ_int := integrable_of_lip_memLp (hX_meas 0) hΦ_meas hη₀ hR_le henv_nonneg hΦ_lip
    (hΦ_Lp.integrable one_le_two) henv_int
  have hDΦ_int :=
    integrable_of_lip_memLp (hX_meas 0) hDΦ_meas (Metric.mem_closedBall_self hδ₀.le)
    (fun _ hζ ↦ Metric.mem_closedBall.mp hζ) henvD_nonneg hDΦ_lip
    (hDΦ_Lp.integrable one_le_two) henvD_int
  have hmain := zEstimator_bahadur_and_huber_sandwich_of_c1_iid hδ₀ hΘ hη₀ hB_sub hη_mem hη_meas
    hindep hident henv_nonneg henvD_nonneg hΦ_lip hΦ_meas henv_meas hΦ_int henv_int hΦ_Lp
    hdiff_Φ hdiff_Ψ hDΦ_lip hDΨ_cont hDΦ_meas henvD_meas hDΦ_int henvD_int hΨ_eq hDΨ_eq
    hid hV_unit hZ_rate
  let σ := √(NNReal.mk (q.ofLp ⬝ᵥ Sigma.mulVec q.ofLp)
    (hSigma_psd.dotProduct_mulVec_nonneg q.ofLp) : ℝ)
  have hσ_pos : 0 < σ := Real.sqrt_pos.mpr hq_pos
  have hσ_sq : σ ^ 2 = q.ofLp ⬝ᵥ Sigma.mulVec q.ofLp := Real.sq_sqrt hq_pos.le
  have hq_clt := tendstoInDistribution_inner_of_multivariateGaussian hSigma_psd hσ_sq
    (hmain.2.2.comp_tendsto (tendsto_add_atTop_nat 1)) (fun _ ↦ rfl) fun n ↦
    ((continuous_const.inner continuous_id).measurable.comp_aemeasurable
      (hη_meas (n + 1)) |>.sub_const _).const_mul _
  let ν : ℕ → Ω → Measure ℝ := fun n ω ↦
    bootstrapLaw (Fin (n + 1)) (fun y ↦ ⟪q, η_star n ω y⟫_ℝ)
      (fun i : Fin (n + 1) ↦ X i.1 ω)
  let θ_hat : ℕ → Ω → ℝ := fun n ω ↦ ⟪q, η_hat (n + 1) ω⟫_ℝ
  let r : ℕ → ℝ := fun n ↦ √((n + 1 : ℕ) : ℝ)
  have hdist : ∀ δ : ℝ, 0 < δ → Tendsto (fun (n : ℕ) ↦ μ.real {ω |
      δ < kolmogorovCdfDist (centeredScaledCdf (ν n ω) (θ_hat n ω) (r n))
        (cdf (gaussianReal 0 (NNReal.mk (σ ^ 2) (sq_nonneg σ))))}) atTop (𝓝 0) := by
    intro δ hδ; refine Filter.tendsto_of_subseq_tendsto fun s hs ↦ ?_
    obtain ⟨t₁, ht₁_mono, ht₁_ae⟩ := (tendstoInMeasure_iff_dist.mpr fun ε hε ↦
      tendsto_measure_zero_iff_tendsto_measureReal_zero.mpr
        (((hmain.1 ε hε).comp ((tendsto_add_atTop_nat 1).comp hs)).congr fun j ↦
          measureReal_congr (Eventually.of_forall fun ω ↦ by simp [dist_eq_norm]))
      : TendstoInMeasure μ (fun j ω ↦ η_hat (s j + 1) ω) atTop
        (fun _ ↦ η₀)).exists_seq_tendsto_ae
    have hst₁_top := (tendsto_add_atTop_nat 1).comp (hs.comp ht₁_mono.tendsto_atTop)
    obtain ⟨t₂, ht₂_mono, ht₂_ae⟩ := (tendstoInMeasure_iff_dist.mpr fun ε hε ↦
      tendsto_measure_zero_iff_tendsto_measureReal_zero.mpr
        (((hZ_rate.tendsto_measureReal hε).comp hst₁_top).congr fun j ↦
          measureReal_congr (Eventually.of_forall fun ω ↦ by
            simp [dist_eq_norm, norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg _)]))
      : TendstoInMeasure μ (fun j ω ↦ √((s (t₁ j) + 1 : ℕ) : ℝ) •
          sampleAvgVec (fun e ↦ Φ e (η_hat (s (t₁ j) + 1) ω)) X (s (t₁ j) + 1) ω)
          atTop (fun _ ↦ 0)).exists_seq_tendsto_ae
    let ms : ℕ → ℕ := fun j ↦ t₁ (t₂ j); let u : ℕ → ℕ := fun j ↦ s (ms j)
    have hu_top : Tendsto u atTop atTop :=
      hs.comp (ht₁_mono.tendsto_atTop.comp ht₂_mono.tendsto_atTop)
    have hsu_top : Tendsto (fun j ↦ u j + 1) atTop atTop := (tendsto_add_atTop_nat 1).comp hu_top
    let DΦvec := fun e ζ ↦ clmToVecCLM d (DΦ e ζ)
    have hDΦvec_lip : ∀ e, ∀ ζ₁ ∈ Metric.closedBall η₀ δ₀, ∀ ζ₂ ∈ Metric.closedBall η₀ δ₀,
        ‖DΦvec e ζ₁ - DΦvec e ζ₂‖ ≤ ((d : ℝ) * envD e) * dist ζ₁ ζ₂ := fun e ζ₁ h₁ ζ₂ h₂ ↦ by
      rw [show DΦvec e ζ₁ - DΦvec e ζ₂ = clmToVecCLM d (DΦ e ζ₁ - DΦ e ζ₂) from
        (map_sub (clmToVecCLM d) _ _).symm, mul_assoc]
      exact (norm_clmToVecCLM_apply_le d (DΦ e ζ₁ - DΦ e ζ₂)).trans
        (mul_le_mul_of_nonneg_left (hDΦ_lip e ζ₁ h₁ ζ₂ h₂) (Nat.cast_nonneg d))
    let η_hat_m := fun n ↦ (hη_meas n).mk (η_hat n)
    have hpath_ae : ∀ᵐ ω ∂μ, ∀ t : ℝ, Tendsto (fun (j : ℕ) ↦
        cdf (bootstrapLaw (Fin (u j + 1))
          (fun y ↦ √((u j + 1 : ℕ) : ℝ) *
            (⟪q, η_star (u j) ω y⟫_ℝ - ⟪q, η_hat_m (u j + 1) ω⟫_ℝ))
          (fun i : Fin (u j + 1) ↦ X i.1 ω)) t)
        atTop (𝓝 (cdf (gaussianReal 0 (NNReal.mk (σ ^ 2) (sq_nonneg σ))) t)) := by
      filter_upwards [ht₁_ae, ht₂_ae,
        ae_efronBootstrapScore_tendstoInDistribution_of_iid
          (fun i j hij ↦ (hpair hij).comp (hΦ_meas η₀ hη₀) (hΦ_meas η₀ hη₀))
          (fun k ↦ (hident k).comp (hΦ_meas η₀ hη₀))
          (fun k ↦ (hΦ_meas η₀ hη₀).comp (hX_meas k)) hΦ_Lp,
        ae_uniform_tendsto_sampleAvgVec_of_iid hΘ hpair hident henv_nonneg hΦ_lip
          hΦ_meas henv_meas hΦ_int henv_int,
        ae_uniform_tendsto_sampleAvgVec_of_iid (isCompact_closedBall η₀ δ₀) hpair hident
          (Φ := DΦvec) (env := fun e ↦ (d : ℝ) * envD e)
          (fun e ↦ mul_nonneg (Nat.cast_nonneg d) (henvD_nonneg e)) hDΦvec_lip
          (fun ζ hζ ↦ (clmToVecCLM d).continuous.measurable.comp (hDΦ_meas ζ hζ))
          (measurable_const.mul henvD_meas)
          (fun ζ hζ ↦ (clmToVecCLM d).integrable_comp (hDΦ_int ζ hζ)) (henvD_int.const_mul _),
        slln_of_iid hpair hident henv_meas henv_int,
        slln_of_iid hpair hident (henv_meas.pow_const 2) henv_Lp.integrable_sq,
        slln_of_iid hpair hident henvD_meas henvD_int,
        slln_of_iid hpair hident (henvD_meas.pow_const 2) henvD_Lp.integrable_sq,
        slln_of_iid hpair hident ((hΦ_meas η₀ hη₀).norm.pow_const 2) hΦ_Lp.norm.integrable_sq,
        slln_of_iid hpair hident
          ((hDΦ_meas η₀ (Metric.mem_closedBall_self hδ₀.le)).norm.pow_const 2)
          hDΦ_Lp.norm.integrable_sq, hZ_boot,
        ae_all_iff.mpr fun n ↦ ((hη_meas n).ae_eq_mk).symm] with
        ω hηω hZω hscω hUω hDUω he1 he2 heD1 heD2 hP0 hDP0 hZbω hm_eq
      have hsc_u : TendstoInDistribution
          (fun j (y : Fin (u j + 1) → E) ↦ √((u j + 1 : ℕ) : ℝ) •
            (sampleAvgFin (fun e ↦ Φ e η₀) y -
              sampleAvgFin (fun e ↦ Φ e η₀) (fun i : Fin (u j + 1) ↦ X i.1 ω)))
          atTop id (fun j ↦
            have : Nonempty (Fin (u j + 1)) := Fin.pos_iff_nonempty.mp (Nat.succ_pos _)
            bootstrapSampleLaw (Fin (u j + 1)) (fun i : Fin (u j + 1) ↦ X i.1 ω))
          (multivariateGaussian 0 S) := by
        have hsc1 := hscω.comp_tendsto hu_top
        have hsc_meas (j : ℕ) : AEMeasurable
            (fun y : Fin (u j + 1) → E ↦ √((u j + 1 : ℕ) : ℝ) •
              (sampleAvgFin (fun e ↦ Φ e η₀) y -
                sampleAvgFin (fun e ↦ Φ e η₀) (fun i : Fin (u j + 1) ↦ X i.1 ω)))
            (have : Nonempty (Fin (u j + 1)) := Fin.pos_iff_nonempty.mp (Nat.succ_pos _);
              bootstrapSampleLaw (Fin (u j + 1)) (fun i : Fin (u j + 1) ↦ X i.1 ω)) :=
          (((continuous_const_smul (√((u j + 1 : ℕ) : ℝ))).comp
            (continuous_sub_right
              (sampleAvgFin (fun e ↦ Φ e η₀)
                (fun i : Fin (u j + 1) ↦ X i.1 ω)))).measurable.comp
            (measurable_sampleAvgFin (hΦ_meas η₀ hη₀))).aemeasurable
        refine ⟨hsc_meas, hsc1.aemeasurable_limit, hsc1.tendsto.congr fun j ↦ Subtype.ext ?_⟩
        exact (bootstrapSampleLaw_map_comp (fun i : Fin (u j + 1) ↦ X i.1 ω)
          (hΦ_meas η₀ hη₀)
          (((continuous_const_smul (√((u j + 1 : ℕ) : ℝ))).comp
            (continuous_sub_right (sampleAvgFin id fun i : Fin (u j + 1) ↦
              Φ (X i.1 ω) η₀))).measurable.comp
            (measurable_sampleAvgFin (κ := Fin (u j + 1)) measurable_id))).symm.trans
            (congrArg (Measure.map _) (bootstrapSampleLaw_nonempty_congr
              (Fin.pos_iff_nonempty.mp (Nat.succ_pos _)) inferInstance _).symm)
      have hDU_s : ∀ c > 0, ∀ᶠ j in atTop, ∀ ζ ∈ Metric.closedBall η₀ δ₀,
          ‖sampleAvgFin (fun e ↦ DΦ e ζ) (fun i : Fin (u j + 1) ↦ X i.1 ω) - DΨ ζ‖ < c :=
        fun c hc ↦
        (hsu_top.eventually (hDUω (c / ((d * d : ℝ) + 1)) (by positivity))).mono
          fun j hj ζ hζ ↦ clm_opNorm_lt_of_clmToVecCLM_lt (by
            rw [show clmToVecCLM d (sampleAvgFin (fun e ↦ DΦ e ζ)
                  (fun i : Fin (u j + 1) ↦ X i.1 ω) - DΨ ζ) =
                sampleAvgVec (fun e ↦ clmToVecCLM d (DΦ e ζ)) X (u j + 1) ω -
                  ∫ ω', clmToVecCLM d (DΦ (X 0 ω') ζ) ∂μ by
              rw [hDΨ_eq ζ hζ, (clmToVecCLM d).integral_comp_comm (hDΦ_int ζ hζ),
                sampleAvgFin_eq_sampleAvgVec]
              simp [sampleAvgVec_def, map_sub, map_smul, map_sum]]
            exact hj ζ hζ)
      have hboot := bootstrap_zEstimator_huber_sandwich_of_path
        (m := fun j ↦ u j + 1) (k := fun j ↦ u j + 1) (fun _ ↦ Nat.succ_pos _)
        (fun _ ↦ Nat.succ_pos _) hsu_top (fun j i ↦ X i.1 ω)
        (Φ := Φ) (DΦ := DΦ) (Ψ := Ψ) (DΨ := DΨ)
        (M_env := ∫ ω', env (X 0 ω') ∂μ + 1) (M_envD := ∫ ω', envD (X 0 ω') ∂μ + 1)
        hδ₀ hΘ hη₀ hB_sub (fun j ↦ hη_mem (u j + 1) ω) (hηω.comp ht₂_mono.tendsto_atTop)
        (fun j y ↦ hη_star_mem (u j) ω y)
        (fun j ↦ ((hη_star_meas (u j)).comp
          (measurable_const.prodMk measurable_id)).aemeasurable)
        henv_nonneg henvD_nonneg hΦ_lip hΦ_meas henv_meas
        (sampleAvgFin_le_of_tendsto_div hsu_top he1)
        ⟨_, sampleAvgFin_le_of_tendsto_div hsu_top he2⟩
        (var_sq_bound_of_lip (S' := Θ) (p₀ := η₀) (B_R := max R 0) hη₀ hΦ_lip hR_le
          (inv_mul_sampleAvgFin_tendsto_zero hsu_top hP0)
          (inv_mul_sampleAvgFin_tendsto_zero hsu_top he2))
        hdiff_Φ hdiff_Ψ hDΦ_lip hDΨ_cont hDΦ_meas henvD_meas
        (sampleAvgFin_le_of_tendsto_div hsu_top heD1)
        ⟨_, sampleAvgFin_le_of_tendsto_div hsu_top heD2⟩
        (var_sq_bound_of_lip (S' := Metric.closedBall η₀ δ₀) (p₀ := η₀) (B_R := δ₀)
          (Metric.mem_closedBall_self hδ₀.le) hDΦ_lip
          (fun _ hζ ↦ Metric.mem_closedBall.mp hζ)
          (inv_mul_sampleAvgFin_tendsto_zero hsu_top hDP0)
          (inv_mul_sampleAvgFin_tendsto_zero hsu_top heD2))
        (fun c hc ↦ (hsu_top.eventually (hUω c hc)).mono fun j hj η hη ↦ by
          simpa only [sampleAvgFin_eq_sampleAvgVec, ← hΨ_eq η hη] using hj η hη)
        hDU_s hid hV_unit hS_psd hsc_u
        (by simpa only [sampleAvgFin_eq_sampleAvgVec] using hZω)
        (fun ε hε ↦ (hZbω ε hε).comp hu_top)
      have hboot_q' := tendstoInDistribution_inner_of_multivariateGaussian hSigma_psd hσ_sq hboot
        (fun j ↦ hm_eq (u j + 1)) fun j ↦ (measurable_const.mul
          (((continuous_const.inner continuous_id).measurable.comp
            ((hη_star_meas (u j)).comp (measurable_const.prodMk measurable_id))).sub_const
              (⟪q, η_hat_m (u j + 1) ω⟫_ℝ))).aemeasurable
      have : NullSingletonClass ((gaussianReal 0 (NNReal.mk (σ ^ 2) (sq_nonneg σ))).map id) := by
        rw [Measure.map_id]; exact nullSingletonClass_gaussianReal
          (NNReal.coe_ne_zero.mp (sq_pos_of_pos hσ_pos).ne')
      intro t; simpa only [Measure.map_id, bootstrapLaw_def,
        bootstrapSampleLaw_nonempty_congr (Fin.pos_iff_nonempty.mp (Nat.succ_pos _))
          inferInstance _] using
        (tendstoInDistribution_iff_tendsto_cdf hboot_q'.forall_aemeasurable
          aemeasurable_id).mp hboot_q' t
    have hkol_sub := (bootstrap_kolmogorovCdfDist_tendstoInMeasure (P := μ)
      (m := fun j ↦ u j + 1) (k := fun j ↦ u j + 1) (fun _ ↦ Nat.succ_pos _)
      (fun j ω i ↦ X i.1 ω) (fun j ↦ measurable_pi_iff.mpr fun i ↦ hX_meas i.1)
      (fun j ω y ↦ √((u j + 1 : ℕ) : ℝ) *
        (⟪q, η_star (u j) ω y⟫_ℝ - ⟪q, η_hat_m (u j + 1) ω⟫_ℝ))
      (fun j ↦ measurable_const.mul ((((continuous_const.inner continuous_id).measurable.comp
        (hη_star_meas (u j))).sub ((continuous_const.inner continuous_id).measurable.comp
          ((hη_meas (u j + 1)).measurable_mk.comp measurable_fst)))))
      (isCdf_cdf _) (by
        have : NullSingletonClass (gaussianReal 0 (NNReal.mk (σ ^ 2) (sq_nonneg σ))) :=
          nullSingletonClass_gaussianReal (NNReal.coe_ne_zero.mp (sq_pos_of_pos hσ_pos).ne')
        exact Measure.continuous_cdf_of_noAtoms _) hpath_ae).2 δ hδ
    refine ⟨ms, hkol_sub.congr fun j ↦ measureReal_congr ?_⟩
    filter_upwards [(hη_meas (u j + 1)).ae_eq_mk] with ω hω
    have hT_m : Measurable (fun y : Fin (u j + 1) → E ↦ ⟪q, η_star (u j) ω y⟫_ℝ) :=
      (continuous_const.inner continuous_id).measurable.comp
        ((hη_star_meas (u j)).comp (measurable_const.prodMk measurable_id))
    let μb := bootstrapSampleLaw (Fin (u j + 1)) (fun i : Fin (u j + 1) ↦ X i.1 ω)
    have hcdf_eq : cdf (bootstrapLaw (Fin (u j + 1))
        (fun y ↦ √((u j + 1 : ℕ) : ℝ) *
          (⟪q, η_star (u j) ω y⟫_ℝ - ⟪q, η_hat_m (u j + 1) ω⟫_ℝ))
        (fun i : Fin (u j + 1) ↦ X i.1 ω)) =
          centeredScaledCdf (ν (u j) ω) (θ_hat (u j) ω) (r (u j)) := by
      dsimp only [ν, θ_hat, r]
      rw [bootstrapLaw_def, bootstrapLaw_def]
      rw [centeredScaledCdf_eq_cdf_map μb hT_m.aemeasurable (⟪q, η_hat (u j + 1) ω⟫_ℝ)
        (Real.sqrt_pos.mpr (Nat.cast_pos.mpr (Nat.succ_pos _)))]
      have hfn : (fun y : Fin (u j + 1) → E ↦ √((u j + 1 : ℕ) : ℝ) *
          (⟪q, η_star (u j) ω y⟫_ℝ - ⟪q, η_hat_m (u j + 1) ω⟫_ℝ)) =
          (fun y : Fin (u j + 1) → E ↦ √(((u j).succ : ℕ) : ℝ) *
          (⟪q, η_star (u j) ω y⟫_ℝ - ⟪q, η_hat (u j + 1) ω⟫_ℝ)) := by
        ext y; simp [η_hat_m, ← hω]
      rw [hfn]
    dsimp only
    rw [bootstrapLaw_nonempty_congr (Fin.pos_iff_nonempty.mp (Nat.succ_pos _)) inferInstance]
    rw [hcdf_eq]
  exact tendsto_measureReal_mem_Icc_quantile_efron_asymmetric (fun _ ↦ μ)
    (Eventually.of_forall fun n ↦ by positivity) hσ_pos hα₁ hα₂ hα_sum hq_clt hdist

/-- End-to-end Efron percentile confidence interval asymptotic coverage for any linear functional
`⟪q, η₀⟫` of a `C¹` i.i.d. Z-estimator on compact `Θ`. -/
theorem zEstimator_efron_percentile_coverage_of_c1_iid {Ω E : Type*} [MeasurableSpace Ω]
    [MeasurableSpace E] {μ : Measure Ω} [IsProbabilityMeasure μ] {d : ℕ}
    {Θ : Set (EuclideanSpace ℝ (Fin d))} {X : ℕ → Ω → E}
    {Φ : E → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {DΦ : E → EuclideanSpace ℝ (Fin d) →
      EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)}
    {env envD : E → ℝ} {Ψ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {DΨ : EuclideanSpace ℝ (Fin d) →
      EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)}
    {η₀ : EuclideanSpace ℝ (Fin d)} {δ₀ : ℝ} (hδ₀ : 0 < δ₀)
    {η_hat : ℕ → Ω → EuclideanSpace ℝ (Fin d)}
    {η_star : ∀ n, Ω → (Fin (n + 1) → E) → EuclideanSpace ℝ (Fin d)}
    {q : EuclideanSpace ℝ (Fin d)} {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hΘ : IsCompact Θ)
    (hη₀ : η₀ ∈ Θ) (hB_sub : Metric.closedBall η₀ δ₀ ⊆ Θ) (hη_mem : ∀ n ω, η_hat n ω ∈ Θ)
    (hη_meas : ∀ n, AEMeasurable (η_hat n) μ) (hη_star_mem : ∀ n ω y, η_star n ω y ∈ Θ)
    (hη_star_meas : ∀ n, Measurable (fun p : Ω × (Fin (n + 1) → E) ↦ η_star n p.1 p.2))
    (hX_meas : ∀ n, Measurable (X n)) (hindep : iIndepFun X μ)
    (hident : ∀ k, IdentDistrib (X k) (X 0) μ μ) (henv_nonneg : ∀ e, 0 ≤ env e)
    (henvD_nonneg : ∀ e, 0 ≤ envD e)
    (hΦ_lip : ∀ e, ∀ η₁ ∈ Θ, ∀ η₂ ∈ Θ, ‖Φ e η₁ - Φ e η₂‖ ≤ env e * dist η₁ η₂)
    (hΦ_meas : ∀ η ∈ Θ, Measurable (fun e ↦ Φ e η)) (henv_meas : Measurable env)
    (hΦ_Lp : MemLp (fun ω ↦ Φ (X 0 ω) η₀) 2 μ) (henv_Lp : MemLp (fun ω ↦ env (X 0 ω)) 2 μ)
    (hdiff_Φ : ∀ e, ∀ η ∈ Metric.closedBall η₀ δ₀, HasFDerivAt (Φ e) (DΦ e η) η)
    (hdiff_Ψ : ∀ η ∈ Metric.closedBall η₀ δ₀, HasFDerivAt Ψ (DΨ η) η)
    (hDΦ_lip : ∀ e, ∀ η₁ ∈ Metric.closedBall η₀ δ₀, ∀ η₂ ∈ Metric.closedBall η₀ δ₀,
      ‖DΦ e η₁ - DΦ e η₂‖ ≤ envD e * dist η₁ η₂)
    (hDΨ_cont : ContinuousOn DΨ (Metric.closedBall η₀ δ₀))
    (hDΦ_meas : ∀ η ∈ Metric.closedBall η₀ δ₀, Measurable (fun e ↦ DΦ e η))
    (henvD_meas : Measurable envD) (hDΦ_Lp : MemLp (fun ω ↦ DΦ (X 0 ω) η₀) 2 μ)
    (henvD_Lp : MemLp (fun ω ↦ envD (X 0 ω)) 2 μ)
    (hΨ_eq : ∀ η ∈ Θ, Ψ η = ∫ ω', Φ (X 0 ω') η ∂μ)
    (hDΨ_eq : ∀ η ∈ Metric.closedBall η₀ δ₀, DΨ η = ∫ ω', DΦ (X 0 ω') η ∂μ)
    (hid : HasIdentifiableZero (fun η : Θ ↦ Ψ η.1) ⟨η₀, hη₀⟩)
    (hV_unit : IsUnit ((Matrix.toEuclideanCLM (𝕜 := ℝ)).symm (DΨ η₀)).det)
    (hZ_rate : IsApproxZEstimatorAtRate atTop (fun _ ↦ μ) (fun (n : ℕ) ↦ √(n : ℝ))
      (fun n ω (η : Θ) ↦ sampleAvgVec (fun e ↦ Φ e η.1) X n ω)
      (fun n ω ↦ ⟨η_hat n ω, hη_mem n ω⟩))
    (hZ_boot : ∀ᵐ ω ∂μ, ∀ ε : ℝ, 0 < ε → Tendsto (fun (n : ℕ) ↦
      (bootstrapSampleLaw (Fin (n + 1)) (fun i : Fin (n + 1) ↦ X i.1 ω)).real
        {y | ε ≤ ‖√((n + 1 : ℕ) : ℝ) •
          sampleAvgFin (fun e ↦ Φ e (η_star n ω y)) y‖}) atTop (𝓝 0))
    (hq_pos :
      let V : Matrix (Fin d) (Fin d) ℝ := (Matrix.toEuclideanCLM (𝕜 := ℝ)).symm (DΨ η₀)
      let S : Matrix (Fin d) (Fin d) ℝ := TauCeti.covMatrix (μ.map (fun ω ↦ Φ (X 0 ω) η₀))
      0 < q.ofLp ⬝ᵥ (V⁻¹ * S * V⁻¹.transpose).mulVec q.ofLp) :
    Tendsto (fun (n : ℕ) ↦ μ.real {ω | ⟪q, η₀⟫_ℝ ∈ Set.Icc
      ((bootstrapLaw (Fin (n + 1)) (fun y ↦ ⟪q, η_star n ω y⟫_ℝ)
        (fun i : Fin (n + 1) ↦ X i.1 ω)).quantile (α / 2))
      ((bootstrapLaw (Fin (n + 1)) (fun y ↦ ⟪q, η_star n ω y⟫_ℝ)
        (fun i : Fin (n + 1) ↦ X i.1 ω)).quantile (1 - α / 2))}) atTop (𝓝 (1 - α)) := by
  rw [show (1 - α : ℝ) = 1 - α / 2 - α / 2 by ring]
  exact zEstimator_efron_percentile_coverage_of_c1_iid_asymmetric hδ₀
    (half_pos hα0) (half_pos hα0) (by linarith) hΘ hη₀ hB_sub hη_mem hη_meas
    hη_star_mem hη_star_meas hX_meas hindep hident henv_nonneg henvD_nonneg
    hΦ_lip hΦ_meas henv_meas hΦ_Lp henv_Lp hdiff_Φ hdiff_Ψ hDΦ_lip hDΨ_cont
    hDΦ_meas henvD_meas hDΦ_Lp henvD_Lp hΨ_eq hDΨ_eq hid hV_unit hZ_rate hZ_boot hq_pos

private lemma projLeftMatrix_mul_mul_transpose_quad (p m : ℕ)
    (A : Matrix (Fin (p + m)) (Fin (p + m)) ℝ) (q : EuclideanSpace ℝ (Fin p)) :
    q.ofLp ⬝ᵥ (projLeftMatrix p m * A * (projLeftMatrix p m).transpose).mulVec q.ofLp =
      (Fin.append q.ofLp (0 : Fin m → ℝ)) ⬝ᵥ A.mulVec (Fin.append q.ofLp (0 : Fin m → ℝ)) := by
  have htr : (projLeftMatrix p m).transpose.mulVec q.ofLp =
      Fin.append q.ofLp (0 : Fin m → ℝ) := by
    ext j
    refine Fin.addCases (fun i ↦ ?_) (fun k ↦ ?_) j
    · have hentry (r : Fin p) :
          projLeftMatrix p m r (Fin.castAdd m i) = if r = i then 1 else 0 := by
        have hr := projLeftMatrix_mulVec p m
          (toLp 2 fun b ↦ if b = Fin.castAdd m i then (1 : ℝ) else 0) r
        simp only [Matrix.mulVec, dotProduct] at hr
        rw [Finset.sum_eq_single (Fin.castAdd m i)
          (fun b _ hb ↦ by simp [hb]) (by simp)] at hr
        by_cases hri : r = i
        · subst hri; simpa using hr
        · have hne : Fin.castAdd m r ≠ Fin.castAdd m i :=
            fun h ↦ hri (Fin.castAdd_injective p m h)
          simpa [hri, hne] using hr
      simp [Matrix.mulVec, dotProduct, Matrix.transpose_apply, hentry]
    · have hentry (r : Fin p) : projLeftMatrix p m r (Fin.natAdd p k) = 0 := by
        have hr := projLeftMatrix_mulVec p m
          (toLp 2 fun b ↦ if b = Fin.natAdd p k then (1 : ℝ) else 0) r
        simp only [Matrix.mulVec, dotProduct] at hr
        rw [Finset.sum_eq_single (Fin.natAdd p k)
          (fun b _ hb ↦ by simp [hb]) (by simp)] at hr
        have hne : Fin.castAdd m r ≠ Fin.natAdd p k := by
          intro heq
          have hlt : (Fin.castAdd m r).1 < p := r.2
          have hge : p ≤ (Fin.natAdd p k).1 := Nat.le_add_right p k.1
          omega
        simpa [hne] using hr
      simp [Matrix.mulVec, dotProduct, Matrix.transpose_apply, hentry]
  have hdot (v : Fin (p + m) → ℝ) :
      q.ofLp ⬝ᵥ (projLeftMatrix p m).mulVec v =
        (projLeftMatrix p m).transpose.mulVec q.ofLp ⬝ᵥ v := by
    simp only [dotProduct, Matrix.mulVec, Matrix.transpose_apply, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
    ring
  rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hdot, htr]

/-- End-to-end `(1 - α₁ - α₂)` asymptotic coverage of Efron's percentile bootstrap confidence
interval `[q̂_{n, α₁}^*, q̂_{n, 1 - α₂}^*]` for any linear functional `⟪q, ψ_*⟫` of the
coarse-SNMM parameter vector `ψ_*` in the stacked estimating equations `(G^*, nuisanceScore)`. -/
theorem coarseSNMM_efron_percentile_coverage_linear {Ω E : Type*} [MeasurableSpace Ω]
    [MeasurableSpace E] {μ : Measure Ω} [IsProbabilityMeasure μ] {p m : ℕ}
    {Θ : Set (EuclideanSpace ℝ (Fin (p + m)))} {X : ℕ → Ω → E}
    {GStar : E → EuclideanSpace ℝ (Fin (p + m)) → EuclideanSpace ℝ (Fin p)}
    {nuisanceScore : E → EuclideanSpace ℝ (Fin (p + m)) → EuclideanSpace ℝ (Fin m)}
    {DΦ : E → EuclideanSpace ℝ (Fin (p + m)) →
      EuclideanSpace ℝ (Fin (p + m)) →L[ℝ] EuclideanSpace ℝ (Fin (p + m))}
    {env envD : E → ℝ} {Ψ : EuclideanSpace ℝ (Fin (p + m)) → EuclideanSpace ℝ (Fin (p + m))}
    {DΨ : EuclideanSpace ℝ (Fin (p + m)) →
      EuclideanSpace ℝ (Fin (p + m)) →L[ℝ] EuclideanSpace ℝ (Fin (p + m))}
    {η₀ : EuclideanSpace ℝ (Fin (p + m))} {δ₀ : ℝ} (hδ₀ : 0 < δ₀)
    {η_hat : ℕ → Ω → EuclideanSpace ℝ (Fin (p + m))}
    {η_star : ∀ n, Ω → (Fin (n + 1) → E) → EuclideanSpace ℝ (Fin (p + m))}
    (q : EuclideanSpace ℝ (Fin p)) {α₁ α₂ : ℝ} (hα₁ : 0 < α₁) (hα₂ : 0 < α₂)
    (hα_sum : α₁ + α₂ < 1) (hΘ : IsCompact Θ)
    (hη₀ : η₀ ∈ Θ) (hB_sub : Metric.closedBall η₀ δ₀ ⊆ Θ) (hη_mem : ∀ n ω, η_hat n ω ∈ Θ)
    (hη_meas : ∀ n, AEMeasurable (η_hat n) μ) (hη_star_mem : ∀ n ω y, η_star n ω y ∈ Θ)
    (hη_star_meas : ∀ n, Measurable (fun p' : Ω × (Fin (n + 1) → E) ↦ η_star n p'.1 p'.2))
    (hX_meas : ∀ n, Measurable (X n)) (hindep : iIndepFun X μ)
    (hident : ∀ k, IdentDistrib (X k) (X 0) μ μ) (henv_nonneg : ∀ e, 0 ≤ env e)
    (henvD_nonneg : ∀ e, 0 ≤ envD e)
    (hΦ_lip : ∀ e, ∀ η₁ ∈ Θ, ∀ η₂ ∈ Θ,
      ‖toLp 2 (Fin.append (GStar e η₁).ofLp (nuisanceScore e η₁).ofLp) -
        toLp 2 (Fin.append (GStar e η₂).ofLp (nuisanceScore e η₂).ofLp)‖ ≤ env e * dist η₁ η₂)
    (hΦ_meas : ∀ η ∈ Θ, Measurable (fun e ↦
      toLp 2 (Fin.append (GStar e η).ofLp (nuisanceScore e η).ofLp)))
    (henv_meas : Measurable env)
    (hΦ_Lp : MemLp (fun ω ↦
      toLp 2 (Fin.append (GStar (X 0 ω) η₀).ofLp (nuisanceScore (X 0 ω) η₀).ofLp)) 2 μ)
    (henv_Lp : MemLp (fun ω ↦ env (X 0 ω)) 2 μ)
    (hdiff_Φ : ∀ e, ∀ η ∈ Metric.closedBall η₀ δ₀,
      HasFDerivAt (fun η' ↦ toLp 2 (Fin.append (GStar e η').ofLp (nuisanceScore e η').ofLp))
        (DΦ e η) η)
    (hdiff_Ψ : ∀ η ∈ Metric.closedBall η₀ δ₀, HasFDerivAt Ψ (DΨ η) η)
    (hDΦ_lip : ∀ e, ∀ η₁ ∈ Metric.closedBall η₀ δ₀, ∀ η₂ ∈ Metric.closedBall η₀ δ₀,
      ‖DΦ e η₁ - DΦ e η₂‖ ≤ envD e * dist η₁ η₂)
    (hDΨ_cont : ContinuousOn DΨ (Metric.closedBall η₀ δ₀))
    (hDΦ_meas : ∀ η ∈ Metric.closedBall η₀ δ₀, Measurable (fun e ↦ DΦ e η))
    (henvD_meas : Measurable envD) (hDΦ_Lp : MemLp (fun ω ↦ DΦ (X 0 ω) η₀) 2 μ)
    (henvD_Lp : MemLp (fun ω ↦ envD (X 0 ω)) 2 μ)
    (hΨ_eq : ∀ η ∈ Θ, Ψ η = ∫ ω',
      toLp 2 (Fin.append (GStar (X 0 ω') η).ofLp (nuisanceScore (X 0 ω') η).ofLp) ∂μ)
    (hDΨ_eq : ∀ η ∈ Metric.closedBall η₀ δ₀, DΨ η = ∫ ω', DΦ (X 0 ω') η ∂μ)
    (hid : HasIdentifiableZero (fun η : Θ ↦ Ψ η.1) ⟨η₀, hη₀⟩)
    (hV_unit : IsUnit ((Matrix.toEuclideanCLM (𝕜 := ℝ)).symm (DΨ η₀)).det)
    (hZ_rate : IsApproxZEstimatorAtRate atTop (fun _ ↦ μ) (fun (n : ℕ) ↦ √(n : ℝ))
      (fun n ω (η : Θ) ↦ sampleAvgVec (fun e ↦
        toLp 2 (Fin.append (GStar e η.1).ofLp (nuisanceScore e η.1).ofLp)) X n ω)
      (fun n ω ↦ ⟨η_hat n ω, hη_mem n ω⟩))
    (hZ_boot : ∀ᵐ ω ∂μ, ∀ ε : ℝ, 0 < ε → Tendsto (fun (n : ℕ) ↦
      (bootstrapSampleLaw (Fin (n + 1)) (fun i : Fin (n + 1) ↦ X i.1 ω)).real
        {y | ε ≤ ‖√((n + 1 : ℕ) : ℝ) • sampleAvgFin (fun e ↦
          toLp 2 (Fin.append (GStar e (η_star n ω y)).ofLp
            (nuisanceScore e (η_star n ω y)).ofLp)) y‖}) atTop (𝓝 0))
    (havar_pos :
      let Φ : E → EuclideanSpace ℝ (Fin (p + m)) → EuclideanSpace ℝ (Fin (p + m)) :=
        fun e η ↦ toLp 2 (Fin.append (GStar e η).ofLp (nuisanceScore e η).ofLp)
      let V : Matrix (Fin (p + m)) (Fin (p + m)) ℝ :=
        (Matrix.toEuclideanCLM (𝕜 := ℝ)).symm (DΨ η₀)
      let S : Matrix (Fin (p + m)) (Fin (p + m)) ℝ :=
        TauCeti.covMatrix (μ.map (fun ω ↦ Φ (X 0 ω) η₀))
      let SigmaJoint : Matrix (Fin (p + m)) (Fin (p + m)) ℝ := V⁻¹ * S * V⁻¹.transpose
      let D : Matrix (Fin p) (Fin (p + m)) ℝ := projLeftMatrix p m
      0 < q.ofLp ⬝ᵥ (D * SigmaJoint * D.transpose).mulVec q.ofLp) :
    let proj : EuclideanSpace ℝ (Fin (p + m)) → EuclideanSpace ℝ (Fin p) :=
      fun η ↦ toLp 2 (fun i ↦ η (Fin.castAdd m i))
    Tendsto (fun (n : ℕ) ↦ μ.real {ω | ⟪q, proj η₀⟫_ℝ ∈ Set.Icc
      ((bootstrapLaw (Fin (n + 1)) (fun y ↦ ⟪q, proj (η_star n ω y)⟫_ℝ)
        (fun i : Fin (n + 1) ↦ X i.1 ω)).quantile α₁)
      ((bootstrapLaw (Fin (n + 1)) (fun y ↦ ⟪q, proj (η_star n ω y)⟫_ℝ)
        (fun i : Fin (n + 1) ↦ X i.1 ω)).quantile (1 - α₂))}) atTop (𝓝 (1 - α₁ - α₂)) := by
  intro proj
  let Φ : E → EuclideanSpace ℝ (Fin (p + m)) → EuclideanSpace ℝ (Fin (p + m)) :=
    fun e η ↦ toLp 2 (Fin.append (GStar e η).ofLp (nuisanceScore e η).ofLp)
  let q_ext : EuclideanSpace ℝ (Fin (p + m)) := toLp 2 (Fin.append q.ofLp (0 : Fin m → ℝ))
  have hinner (η : EuclideanSpace ℝ (Fin (p + m))) : ⟪q_ext, η⟫_ℝ = ⟪q, proj η⟫_ℝ := by
    simp [q_ext, proj, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_add]
  let V : Matrix (Fin (p + m)) (Fin (p + m)) ℝ := (Matrix.toEuclideanCLM (𝕜 := ℝ)).symm (DΨ η₀)
  let S : Matrix (Fin (p + m)) (Fin (p + m)) ℝ :=
    TauCeti.covMatrix (μ.map (fun ω ↦ Φ (X 0 ω) η₀))
  have hq_pos : 0 < q_ext.ofLp ⬝ᵥ (V⁻¹ * S * V⁻¹.transpose).mulVec q_ext.ofLp := by
    dsimp [q_ext]
    rw [← projLeftMatrix_mul_mul_transpose_quad p m (V⁻¹ * S * V⁻¹.transpose) q]
    exact havar_pos
  have hcov := zEstimator_efron_percentile_coverage_of_c1_iid_asymmetric (Φ := Φ)
    (q := q_ext) hδ₀ hα₁ hα₂ hα_sum hΘ hη₀ hB_sub hη_mem hη_meas hη_star_mem hη_star_meas
    hX_meas hindep hident henv_nonneg henvD_nonneg hΦ_lip hΦ_meas henv_meas hΦ_Lp henv_Lp
    hdiff_Φ hdiff_Ψ hDΦ_lip hDΨ_cont hDΦ_meas henvD_meas hDΦ_Lp henvD_Lp hΨ_eq hDΨ_eq
    hid hV_unit hZ_rate hZ_boot hq_pos
  simpa only [hinner] using hcov

/-- End-to-end Efron percentile confidence interval asymptotic coverage for the `i₀`-th
coordinate of the coarse-SNMM parameter vector `ψ` in the stacked estimating equations
`(G^*, nuisanceScore)`. -/
theorem coarseSNMM_efron_percentile_coverage {Ω E : Type*} [MeasurableSpace Ω]
    [MeasurableSpace E] {μ : Measure Ω} [IsProbabilityMeasure μ] {p m : ℕ}
    {Θ : Set (EuclideanSpace ℝ (Fin (p + m)))} {X : ℕ → Ω → E}
    {GStar : E → EuclideanSpace ℝ (Fin (p + m)) → EuclideanSpace ℝ (Fin p)}
    {nuisanceScore : E → EuclideanSpace ℝ (Fin (p + m)) → EuclideanSpace ℝ (Fin m)}
    {DΦ : E → EuclideanSpace ℝ (Fin (p + m)) →
      EuclideanSpace ℝ (Fin (p + m)) →L[ℝ] EuclideanSpace ℝ (Fin (p + m))}
    {env envD : E → ℝ} {Ψ : EuclideanSpace ℝ (Fin (p + m)) → EuclideanSpace ℝ (Fin (p + m))}
    {DΨ : EuclideanSpace ℝ (Fin (p + m)) →
      EuclideanSpace ℝ (Fin (p + m)) →L[ℝ] EuclideanSpace ℝ (Fin (p + m))}
    {η₀ : EuclideanSpace ℝ (Fin (p + m))} {δ₀ : ℝ} (hδ₀ : 0 < δ₀)
    {η_hat : ℕ → Ω → EuclideanSpace ℝ (Fin (p + m))}
    {η_star : ∀ n, Ω → (Fin (n + 1) → E) → EuclideanSpace ℝ (Fin (p + m))}
    (i₀ : Fin p) {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hΘ : IsCompact Θ)
    (hη₀ : η₀ ∈ Θ) (hB_sub : Metric.closedBall η₀ δ₀ ⊆ Θ) (hη_mem : ∀ n ω, η_hat n ω ∈ Θ)
    (hη_meas : ∀ n, AEMeasurable (η_hat n) μ) (hη_star_mem : ∀ n ω y, η_star n ω y ∈ Θ)
    (hη_star_meas : ∀ n, Measurable (fun p' : Ω × (Fin (n + 1) → E) ↦ η_star n p'.1 p'.2))
    (hX_meas : ∀ n, Measurable (X n)) (hindep : iIndepFun X μ)
    (hident : ∀ k, IdentDistrib (X k) (X 0) μ μ) (henv_nonneg : ∀ e, 0 ≤ env e)
    (henvD_nonneg : ∀ e, 0 ≤ envD e)
    (hΦ_lip : ∀ e, ∀ η₁ ∈ Θ, ∀ η₂ ∈ Θ,
      ‖toLp 2 (Fin.append (GStar e η₁).ofLp (nuisanceScore e η₁).ofLp) -
        toLp 2 (Fin.append (GStar e η₂).ofLp (nuisanceScore e η₂).ofLp)‖ ≤ env e * dist η₁ η₂)
    (hΦ_meas : ∀ η ∈ Θ, Measurable (fun e ↦
      toLp 2 (Fin.append (GStar e η).ofLp (nuisanceScore e η).ofLp)))
    (henv_meas : Measurable env)
    (hΦ_Lp : MemLp (fun ω ↦
      toLp 2 (Fin.append (GStar (X 0 ω) η₀).ofLp (nuisanceScore (X 0 ω) η₀).ofLp)) 2 μ)
    (henv_Lp : MemLp (fun ω ↦ env (X 0 ω)) 2 μ)
    (hdiff_Φ : ∀ e, ∀ η ∈ Metric.closedBall η₀ δ₀,
      HasFDerivAt (fun η' ↦ toLp 2 (Fin.append (GStar e η').ofLp (nuisanceScore e η').ofLp))
        (DΦ e η) η)
    (hdiff_Ψ : ∀ η ∈ Metric.closedBall η₀ δ₀, HasFDerivAt Ψ (DΨ η) η)
    (hDΦ_lip : ∀ e, ∀ η₁ ∈ Metric.closedBall η₀ δ₀, ∀ η₂ ∈ Metric.closedBall η₀ δ₀,
      ‖DΦ e η₁ - DΦ e η₂‖ ≤ envD e * dist η₁ η₂)
    (hDΨ_cont : ContinuousOn DΨ (Metric.closedBall η₀ δ₀))
    (hDΦ_meas : ∀ η ∈ Metric.closedBall η₀ δ₀, Measurable (fun e ↦ DΦ e η))
    (henvD_meas : Measurable envD) (hDΦ_Lp : MemLp (fun ω ↦ DΦ (X 0 ω) η₀) 2 μ)
    (henvD_Lp : MemLp (fun ω ↦ envD (X 0 ω)) 2 μ)
    (hΨ_eq : ∀ η ∈ Θ, Ψ η = ∫ ω',
      toLp 2 (Fin.append (GStar (X 0 ω') η).ofLp (nuisanceScore (X 0 ω') η).ofLp) ∂μ)
    (hDΨ_eq : ∀ η ∈ Metric.closedBall η₀ δ₀, DΨ η = ∫ ω', DΦ (X 0 ω') η ∂μ)
    (hid : HasIdentifiableZero (fun η : Θ ↦ Ψ η.1) ⟨η₀, hη₀⟩)
    (hV_unit : IsUnit ((Matrix.toEuclideanCLM (𝕜 := ℝ)).symm (DΨ η₀)).det)
    (hZ_rate : IsApproxZEstimatorAtRate atTop (fun _ ↦ μ) (fun (n : ℕ) ↦ √(n : ℝ))
      (fun n ω (η : Θ) ↦ sampleAvgVec (fun e ↦
        toLp 2 (Fin.append (GStar e η.1).ofLp (nuisanceScore e η.1).ofLp)) X n ω)
      (fun n ω ↦ ⟨η_hat n ω, hη_mem n ω⟩))
    (hZ_boot : ∀ᵐ ω ∂μ, ∀ ε : ℝ, 0 < ε → Tendsto (fun (n : ℕ) ↦
      (bootstrapSampleLaw (Fin (n + 1)) (fun i : Fin (n + 1) ↦ X i.1 ω)).real
        {y | ε ≤ ‖√((n + 1 : ℕ) : ℝ) • sampleAvgFin (fun e ↦
          toLp 2 (Fin.append (GStar e (η_star n ω y)).ofLp
            (nuisanceScore e (η_star n ω y)).ofLp)) y‖}) atTop (𝓝 0))
    (havar_pos :
      let Φ : E → EuclideanSpace ℝ (Fin (p + m)) → EuclideanSpace ℝ (Fin (p + m)) :=
        fun e η ↦ toLp 2 (Fin.append (GStar e η).ofLp (nuisanceScore e η).ofLp)
      let V : Matrix (Fin (p + m)) (Fin (p + m)) ℝ :=
        (Matrix.toEuclideanCLM (𝕜 := ℝ)).symm (DΨ η₀)
      let S : Matrix (Fin (p + m)) (Fin (p + m)) ℝ :=
        TauCeti.covMatrix (μ.map (fun ω ↦ Φ (X 0 ω) η₀))
      let SigmaJoint : Matrix (Fin (p + m)) (Fin (p + m)) ℝ := V⁻¹ * S * V⁻¹.transpose
      let D : Matrix (Fin p) (Fin (p + m)) ℝ := projLeftMatrix p m
      0 < (D * SigmaJoint * D.transpose) i₀ i₀) :
    Tendsto (fun (n : ℕ) ↦ μ.real {ω | η₀ (Fin.castAdd m i₀) ∈ Set.Icc
      ((bootstrapLaw (Fin (n + 1)) (fun y ↦ η_star n ω y (Fin.castAdd m i₀))
        (fun i : Fin (n + 1) ↦ X i.1 ω)).quantile (α / 2))
      ((bootstrapLaw (Fin (n + 1)) (fun y ↦ η_star n ω y (Fin.castAdd m i₀))
        (fun i : Fin (n + 1) ↦ X i.1 ω)).quantile (1 - α / 2))}) atTop (𝓝 (1 - α)) := by
  let q : EuclideanSpace ℝ (Fin p) := EuclideanSpace.single i₀ 1
  have hinner (η : EuclideanSpace ℝ (Fin (p + m))) :
      ⟪q, toLp 2 (fun i ↦ η (Fin.castAdd m i))⟫_ℝ = η (Fin.castAdd m i₀) := by
    simp [q, EuclideanSpace.inner_single_left]
  have hdiag (M : Matrix (Fin p) (Fin p) ℝ) : q.ofLp ⬝ᵥ M.mulVec q.ofLp = M i₀ i₀ := by
    simp [q, dotProduct, Matrix.mulVec]
  rw [show (1 - α : ℝ) = 1 - α / 2 - α / 2 by ring]
  have hcov := coarseSNMM_efron_percentile_coverage_linear hδ₀ q
    (half_pos hα0) (half_pos hα0) (by linarith) hΘ hη₀ hB_sub hη_mem hη_meas
    hη_star_mem hη_star_meas hX_meas hindep hident henv_nonneg henvD_nonneg
    hΦ_lip hΦ_meas henv_meas hΦ_Lp henv_Lp hdiff_Φ hdiff_Ψ hDΦ_lip hDΨ_cont
    hDΦ_meas henvD_meas hDΦ_Lp henvD_Lp hΨ_eq hDΨ_eq hid hV_unit hZ_rate hZ_boot
    (by dsimp only at havar_pos ⊢; rwa [hdiag])
  simpa only [hinner] using hcov

end EfronPercentileCoverage

end Papers.arxiv_2106_12677

end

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

public import PaperLib.Statistics.Asymptotic.MEstimator
public import PaperLib.Statistics.Asymptotic.UniformSLLN
public import Papers.arxiv_2106_12677.EstimatingEquations
public import TauCeti.Analysis.Matrix.EuclideanLin
public import TauCeti.Probability.Moments.Covariance

import PaperLib.Probability.CentralLimitTheorem.MultivariateDelta
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Probability.StrongLaw

/-!
# Regularity, Bahadur Expansion, and Huber Sandwich Normality for Coarse SNMMs

Formalization under standard Lean axioms of §6.1 (`Eq. (\ref{expansion})`, `Eq. (\ref{asvar})`)
and Theorem `\ref{prelest}` (`haart_infection_opt_arxiv.tex`) for Judith J. Lok,
*Optimal estimation of coarse structural nested mean models with application to initiating ART in
HIV infected patients* (`arXiv:2106.12677`).

## Source correspondence
* `haart_infection_opt_arxiv.tex` §6.1 (`Eq. (\ref{expansion})`, `Eq. (\ref{asvar})`):
  `slln_of_iid`, `ae_uniform_tendsto_sampleAvgVec_of_iid`, `tendsto_measureReal_uniformSup_of_iid`,
  `zEstimator_consistency_of_lipschitz_iid`, `tendsto_stochastic_equicontinuity_of_c1_iid`,
  `zEstimator_bahadur_and_huber_sandwich_of_c1_iid`.
* `haart_infection_opt_arxiv.tex` Theorem `\ref{prelest}`: `norm_exART3Features_le`,
  `exART3Gamma_hasFDerivAt_and_lipschitz`, `norm_exART8Features_le`,
  `abs_mimickingHParam_sub_le_of_inner`, `abs_ipcwWeight_le_of_positivity`,
  `abs_ipcwWeight_sub_le_of_positivity`, `isLipschitzCriterionFamily_estFnGStarModel_of_bounded`,
  `projLeftMatrix`, `projLeftMatrix_mulVec`, `stackedCoarseSNMM_huber_sandwich_and_projection`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set WithLp
open scoped ENNReal NNReal ProbabilityTheory InnerProductSpace Topology

namespace Papers.arxiv_2106_12677

/-! ### 1. Regularity, Lipschitz Uniformity, and Asymptotic Normality -/

section RegularityAndSandwich

/-- Sample average `(n : ℝ)⁻¹ • ∑ k ∈ Finset.range n, Φ (X k ω)` in a real vector space. -/
def sampleAvgVec {Ω E F : Type*} [AddCommMonoid F] [Module ℝ F]
    (Φ : E → F) (X : ℕ → Ω → E) (n : ℕ) (ω : Ω) : F :=
  (n : ℝ)⁻¹ • ∑ k ∈ Finset.range n, Φ (X k ω)

/-- Explicit formula for `sampleAvgVec`. -/
lemma sampleAvgVec_def {Ω E F : Type*} [AddCommMonoid F] [Module ℝ F]
    (Φ : E → F) (X : ℕ → Ω → E) (n : ℕ) (ω : Ω) :
    sampleAvgVec Φ X n ω = (n : ℝ)⁻¹ • ∑ k ∈ Finset.range n, Φ (X k ω) := rfl

/-- Coordinate evaluation of `sampleAvgVec` in `EuclideanSpace` as `sampleAvgCriterion`. -/
lemma sampleAvgVec_apply_coord {Ω E : Type*} {d : ℕ}
    (Φ : E → EuclideanSpace ℝ (Fin d)) (X : ℕ → Ω → E) (n : ℕ) (ω : Ω) (a : Fin d) :
    sampleAvgVec Φ X n ω a =
      sampleAvgCriterion (fun k ω' (_ : Unit) ↦ Φ (X k ω') a) n ω () := by
  simp [sampleAvgVec_def, sampleAvgCriterion_def, PiLp.smul_apply, smul_eq_mul]

/-- Finite-index empirical average `((Fintype.card κ : ℕ) : ℝ)⁻¹ • ∑ i : κ, Φ (x i)`. -/
def sampleAvgFin {κ E F : Type*} [Fintype κ] [AddCommMonoid F] [Module ℝ F]
    (Φ : E → F) (x : κ → E) : F :=
  ((Fintype.card κ : ℕ) : ℝ)⁻¹ • ∑ i : κ, Φ (x i)

/-- Explicit formula for `sampleAvgFin`. -/
lemma sampleAvgFin_def {κ E F : Type*} [Fintype κ] [AddCommMonoid F] [Module ℝ F]
    (Φ : E → F) (x : κ → E) :
    sampleAvgFin Φ x = ((Fintype.card κ : ℕ) : ℝ)⁻¹ • ∑ i : κ, Φ (x i) := rfl

/-- Equivalence between `sampleAvgFin` over `Fin m` and `sampleAvgVec` of length `m`. -/
lemma sampleAvgFin_eq_sampleAvgVec {Ω E F : Type*} [AddCommMonoid F] [Module ℝ F]
    (Φ : E → F) (X : ℕ → Ω → E) (m : ℕ) (ω : Ω) :
    sampleAvgFin Φ (fun i : Fin m ↦ X i.1 ω) = sampleAvgVec Φ X m ω := by
  rw [sampleAvgFin_def, sampleAvgVec_def, Fintype.card_fin,
    Fin.sum_univ_eq_sum_range (fun k ↦ Φ (X k ω)) m]

private lemma abs_coord_le_norm {d : ℕ} (u v : EuclideanSpace ℝ (Fin d)) (a : Fin d) :
    |u a - v a| ≤ ‖u - v‖ := by
  simpa only [PiLp.sub_apply, Real.norm_eq_abs] using PiLp.norm_apply_le (u - v) a

/-- Operator norm of a continuous linear map between finite-dimensional Euclidean spaces bounded
by the sum of norms on standard basis vectors. -/
lemma opNorm_euclideanCLM_le_sum_single {d₁ d₂ : ℕ}
    (T : EuclideanSpace ℝ (Fin d₁) →L[ℝ] EuclideanSpace ℝ (Fin d₂)) :
    ‖T‖ ≤ ∑ j : Fin d₁, ‖T (EuclideanSpace.single j 1)‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)
    fun x ↦ ?_
  have hx : x = ∑ j : Fin d₁, x j • EuclideanSpace.single j (1 : ℝ) := by
    ext i; simp [WithLp.ofLp_sum, Finset.sum_apply, Pi.single_apply]
  rw [show T x = ∑ j : Fin d₁, x j • T (EuclideanSpace.single j 1) by
    conv_lhs => rw [hx]; simp [map_sum, map_smul], Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
  rw [norm_smul, Real.norm_eq_abs, mul_comm]
  exact mul_le_mul_of_nonneg_left
    (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le x j) (norm_nonneg _)

private lemma norm_sampleAvgVec_sub_le {Ω E P F : Type*} [PseudoMetricSpace P]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {Θ : Set P} {X : ℕ → Ω → E} {Φ : E → P → F}
    {env : E → ℝ} (hΦ_lip : ∀ e, ∀ η₁ ∈ Θ, ∀ η₂ ∈ Θ, ‖Φ e η₁ - Φ e η₂‖ ≤ env e * dist η₁ η₂)
    {η₁ η₂ : P} (h₁ : η₁ ∈ Θ) (h₂ : η₂ ∈ Θ) (n : ℕ) (ω : Ω) :
    ‖sampleAvgVec (fun e ↦ Φ e η₁) X n ω - sampleAvgVec (fun e ↦ Φ e η₂) X n ω‖ ≤
      sampleAvgEnvelope (fun k ω' ↦ env (X k ω')) n ω * dist η₁ η₂ := by
  rw [sampleAvgVec_def, sampleAvgVec_def, sampleAvgEnvelope_def, ← smul_sub,
    ← Finset.sum_sub_distrib, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg n)),
    mul_assoc]
  exact mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans
    ((Finset.sum_le_sum fun k _ ↦ hΦ_lip (X k ω) η₁ h₁ η₂ h₂).trans_eq
      (Finset.sum_mul _ _ _).symm)) (inv_nonneg.mpr (Nat.cast_nonneg n))

/-- Pointwise Lipschitz envelope bound for `sampleAvgFin` over a parameter set `Θ`. -/
lemma sampleAvgFin_lip {κ E P F : Type*} [Fintype κ] [PseudoMetricSpace P]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {Θ : Set P} {Φ : E → P → F} {env : E → ℝ}
    (hΦ_lip : ∀ e, ∀ η₁ ∈ Θ, ∀ η₂ ∈ Θ, ‖Φ e η₁ - Φ e η₂‖ ≤ env e * dist η₁ η₂)
    (z : κ → E) {η₁ η₂ : P} (h₁ : η₁ ∈ Θ) (h₂ : η₂ ∈ Θ) :
    ‖sampleAvgFin (fun e ↦ Φ e η₁) z - sampleAvgFin (fun e ↦ Φ e η₂) z‖ ≤
      sampleAvgFin env z * dist η₁ η₂ := by
  rw [sampleAvgFin_def, sampleAvgFin_def, sampleAvgFin_def, ← smul_sub, ← Finset.sum_sub_distrib,
    norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)), smul_eq_mul, mul_assoc]
  exact mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans
    ((Finset.sum_le_sum fun i _ ↦ hΦ_lip (z i) η₁ h₁ η₂ h₂).trans_eq
      (Finset.sum_mul _ _ _).symm)) (inv_nonneg.mpr (Nat.cast_nonneg _))

private lemma norm_integral_sub_le {Ω E P F : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [PseudoMetricSpace P] [NormedAddCommGroup F] [NormedSpace ℝ F] {Θ : Set P} {X0 : Ω → E}
    {Φ : E → P → F} {env : E → ℝ}
    (hΦ_lip : ∀ e, ∀ η₁ ∈ Θ, ∀ η₂ ∈ Θ, ‖Φ e η₁ - Φ e η₂‖ ≤ env e * dist η₁ η₂)
    (hΦ_int : ∀ η ∈ Θ, Integrable (fun ω ↦ Φ (X0 ω) η) μ)
    (henv_int : Integrable (fun ω ↦ env (X0 ω)) μ) {η₁ η₂ : P} (h₁ : η₁ ∈ Θ) (h₂ : η₂ ∈ Θ) :
    ‖∫ ω', Φ (X0 ω') η₁ ∂μ - ∫ ω', Φ (X0 ω') η₂ ∂μ‖ ≤
      (∫ ω', env (X0 ω') ∂μ) * dist η₁ η₂ := by
  rw [← integral_sub (hΦ_int η₁ h₁) (hΦ_int η₂ h₂), ← integral_mul_const]
  exact (norm_integral_le_integral_norm _).trans (integral_mono
    ((hΦ_int η₁ h₁).sub (hΦ_int η₂ h₂)).norm (henv_int.mul_const _)
    fun ω' ↦ hΦ_lip (X0 ω') η₁ h₁ η₂ h₂)

private lemma tendsto_measureReal_norm_ge_of_ae {Ω F : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] [NormedAddCommGroup F] {f : ℕ → Ω → F} {c : F}
    (hf_meas : ∀ n, AEStronglyMeasurable (f n) μ)
    (hf_ae : ∀ᵐ ω ∂μ, Tendsto (fun n ↦ f n ω) atTop (𝓝 c)) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n ↦ μ.real {ω | ε ≤ ‖f n ω - c‖}) atTop (𝓝 0) := by
  have ht := (tendstoInMeasure_iff_dist.mp (tendstoInMeasure_of_tendsto_ae hf_meas hf_ae)) ε hε
  have h0 := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp ht
  rw [ENNReal.toReal_zero] at h0
  exact h0.congr fun _ ↦ by
    rw [Function.comp_apply, ← measureReal_def]
    exact measureReal_congr (Eventually.of_forall fun _ ↦ by simp [dist_eq_norm])

/-- Supremum discrepancy bound over `Θ` via a finite `δ`-net `S` and local oscillation bounds. -/
lemma sSup_norm_sub_le_of_net {P F : Type*} [PseudoMetricSpace P]
    [NormedAddCommGroup F] {Θ S : Set P} (hΘ_ne : Θ.Nonempty) (hS_fin : S.Finite)
    {δ c : ℝ} (hcov : Θ ⊆ ⋃ s ∈ S, Metric.ball s δ) {f g : P → F}
    (hf : ∀ η ∈ Θ, ∀ s ∈ S, dist η s < δ → ‖f η - f s‖ < c / 4)
    (hg : ∀ η ∈ Θ, ∀ s ∈ S, dist η s < δ → ‖g s - g η‖ < c / 4)
    (hnet : ∀ s ∈ hS_fin.toFinset, ‖f s - g s‖ < c / 4) :
    sSup (Set.range fun η : Θ ↦ ‖f η.1 - g η.1‖) ≤ 3 * c / 4 := by
  have : Nonempty Θ := hΘ_ne.to_subtype
  refine csSup_le (Set.range_nonempty _) ?_
  rintro _ ⟨η, rfl⟩
  obtain ⟨s, hsS, hs_ball⟩ := Set.mem_iUnion₂.mp (hcov η.2)
  have hd : dist η.1 s < δ := Metric.mem_ball.mp hs_ball
  linarith [hf η.1 η.2 s hsS hd, hnet s (hS_fin.mem_toFinset.mpr hsS), hg η.1 η.2 s hsS hd,
    norm_sub_le_norm_sub_add_norm_sub (f η.1) (f s) (g η.1),
    norm_sub_le_norm_sub_add_norm_sub (f s) (g s) (g η.1)]

/-- Boundedness above of `‖f η - g η‖` on a bounded set `Θ` under Lipschitz bounds relative to a
basepoint `η₀`. -/
lemma bddAbove_range_norm_sub_of_lip {P F : Type*} [PseudoMetricSpace P]
    [NormedAddCommGroup F] {Θ : Set P} (hΘ : Bornology.IsBounded Θ) {η₀ : P}
    {f g : P → F} {Lf Lg : ℝ} (hLf : 0 ≤ Lf) (hLg : 0 ≤ Lg)
    (hf : ∀ η ∈ Θ, ‖f η - f η₀‖ ≤ Lf * dist η η₀)
    (hg : ∀ η ∈ Θ, ‖g η - g η₀‖ ≤ Lg * dist η η₀) :
    BddAbove (Set.range fun η : Θ ↦ ‖f η.1 - g η.1‖) := by
  obtain ⟨M, hM⟩ := hΘ.subset_closedBall η₀
  refine ⟨‖f η₀ - g η₀‖ + (Lf + Lg) * max M 0, ?_⟩
  rintro _ ⟨η, rfl⟩
  have hd : dist η.1 η₀ ≤ max M 0 := (Metric.mem_closedBall.mp (hM η.2)).trans (le_max_left _ _)
  have h2 := norm_sub_le_norm_sub_add_norm_sub (f η₀) (g η₀) (g η.1)
  rw [norm_sub_rev (g η₀) (g η.1)] at h2
  linarith [norm_sub_le_norm_sub_add_norm_sub (f η.1) (f η₀) (g η.1),
    hf η.1 η.2, hg η.1 η.2, mul_le_mul_of_nonneg_left hd (add_nonneg hLf hLg)]

/-- Coordinatewise convergence implies norm convergence in `EuclideanSpace ℝ (Fin d)`. -/
lemma tendsto_euclidean_of_coord {d : ℕ} {f : ℕ → EuclideanSpace ℝ (Fin d)}
    {c : EuclideanSpace ℝ (Fin d)} (h : ∀ a : Fin d, Tendsto (fun n ↦ f n a) atTop (𝓝 (c a))) :
    Tendsto f atTop (𝓝 c) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  simp_rw [EuclideanSpace.norm_eq, PiLp.sub_apply, Real.norm_eq_abs]
  simpa only [Real.sqrt_zero, Function.comp_def] using
    (Real.continuous_sqrt.tendsto 0).comp <| by
      simpa using tendsto_finsetSum Finset.univ fun a _ ↦ ((h a).sub_const (c a)).abs.pow 2

/-- Almost-sure strong law of large numbers for measurable real functionals of pairwise
independent identically distributed sequences. -/
lemma slln_of_iid {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
    {μ : Measure Ω} {X : ℕ → Ω → E}
    (hp : Pairwise fun i j ↦ IndepFun (X i) (X j) μ)
    (hi : ∀ k, IdentDistrib (X k) (X 0) μ μ) {g : E → ℝ} (hg : Measurable g)
    (hg_int : Integrable (fun ω ↦ g (X 0 ω)) μ) :
    ∀ᵐ ω ∂μ, Tendsto (fun n ↦ (∑ k ∈ Finset.range n, g (X k ω)) / (n : ℝ))
      atTop (𝓝 (∫ ω', g (X 0 ω') ∂μ)) :=
  ProbabilityTheory.strong_law_ae_real (μ := μ) (fun k ω ↦ g (X k ω)) hg_int
    (fun _ _ hij ↦ (hp hij).comp hg hg) (fun k ↦ (hi k).comp hg)

/-- Mean-value Lipschitz criterion family on a convex set `Θ`: if `η ↦ Φ e η` is differentiable
on convex `Θ` with derivative norm bounded by `env e`, then `Φ` is `env e`-Lipschitz on `Θ` and
every Euclidean coordinate forms a `ProbabilityTheory.IsLipschitzCriterionFamily`. -/
theorem isLipschitzCriterionFamily_of_convex_hasFDerivAt {E : Type*} {d₁ d₂ : ℕ}
    {Θ : Set (EuclideanSpace ℝ (Fin d₁))} (hΘ : Convex ℝ Θ)
    {Φ : E → EuclideanSpace ℝ (Fin d₁) → EuclideanSpace ℝ (Fin d₂)}
    {DΦ : E → EuclideanSpace ℝ (Fin d₁) →
      EuclideanSpace ℝ (Fin d₁) →L[ℝ] EuclideanSpace ℝ (Fin d₂)}
    {env : E → ℝ} (henv : ∀ e, 0 ≤ env e)
    (hdiff : ∀ e, ∀ η ∈ Θ, HasFDerivAt (Φ e) (DΦ e η) η)
    (hbd : ∀ e, ∀ η ∈ Θ, ‖DΦ e η‖ ≤ env e) :
    (∀ e, ∀ η₁ ∈ Θ, ∀ η₂ ∈ Θ, ‖Φ e η₁ - Φ e η₂‖ ≤ env e * dist η₁ η₂) ∧
      ∀ a : Fin d₂, IsLipschitzCriterionFamily Θ (fun e η ↦ Φ e η a) env := by
  have hnorm : ∀ e, ∀ η₁ ∈ Θ, ∀ η₂ ∈ Θ, ‖Φ e η₁ - Φ e η₂‖ ≤ env e * dist η₁ η₂ :=
    fun e η₁ h₁ η₂ h₂ ↦ dist_eq_norm η₁ η₂ ▸ hΘ.norm_image_sub_le_of_norm_hasFDerivWithin_le
      (fun η hη ↦ (hdiff e η hη).hasFDerivWithinAt) (hbd e) h₂ h₁
  exact ⟨hnorm, fun a ↦ (isLipschitzCriterionFamily_iff).mpr ⟨henv, fun e η₁ h₁ η₂ h₂ ↦
    (abs_coord_le_norm (Φ e η₁) (Φ e η₂) a).trans (hnorm e η₁ h₁ η₂ h₂)⟩⟩

/-- Almost-sure uniform strong law of large numbers on a compact parameter set `Θ` for
`EuclideanSpace`-valued i.i.d. estimating functions satisfying a Lipschitz envelope condition. -/
theorem ae_uniform_tendsto_sampleAvgVec_of_iid {Ω E P : Type*} [MeasurableSpace Ω]
    [MeasurableSpace E] {μ : Measure Ω} [PseudoMetricSpace P] {Θ : Set P} {d : ℕ}
    {X : ℕ → Ω → E} {Φ : E → P → EuclideanSpace ℝ (Fin d)} {env : E → ℝ}
    (hΘ : IsCompact Θ) (hindep : Pairwise fun i j ↦ IndepFun (X i) (X j) μ)
    (hident : ∀ k, IdentDistrib (X k) (X 0) μ μ) (henv_nonneg : ∀ e, 0 ≤ env e)
    (hΦ_lip : ∀ e, ∀ η₁ ∈ Θ, ∀ η₂ ∈ Θ, ‖Φ e η₁ - Φ e η₂‖ ≤ env e * dist η₁ η₂)
    (hΦ_meas : ∀ η ∈ Θ, Measurable (fun e ↦ Φ e η)) (henv_meas : Measurable env)
    (hΦ_int : ∀ η ∈ Θ, Integrable (fun ω ↦ Φ (X 0 ω) η) μ)
    (henv_int : Integrable (fun ω ↦ env (X 0 ω)) μ) :
    ∀ᵐ ω ∂μ, ∀ ε > 0, ∀ᶠ (n : ℕ) in atTop, ∀ η ∈ Θ,
      ‖sampleAvgVec (fun e ↦ Φ e η) X n ω - ∫ ω', Φ (X 0 ω') η ∂μ‖ < ε := by
  have hcoord (a : Fin d) := ae_uniform_tendsto_sampleAvgCriterion_of_iid (Z := X)
    (f := fun e η ↦ Φ e η a) hΘ hindep hident henv_nonneg
    (fun e η₁ h₁ η₂ h₂ ↦ (abs_coord_le_norm (Φ e η₁) (Φ e η₂) a).trans (hΦ_lip e η₁ h₁ η₂ h₂))
    (fun η hη ↦ (EuclideanSpace.proj (𝕜 := ℝ) a).measurable.comp (hΦ_meas η hη)) henv_meas
    (fun η hη ↦ (EuclideanSpace.proj (𝕜 := ℝ) a).integrable_comp (hΦ_int η hη)) henv_int
  filter_upwards [ae_all_finset Finset.univ fun a _ ↦ hcoord a] with ω hω ε hε
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · exact Eventually.of_forall fun n η _ ↦ by
      rw [Subsingleton.elim (sampleAvgVec (fun e ↦ Φ e η) X n ω - ∫ ω', Φ (X 0 ω') η ∂μ) 0,
        norm_zero]; exact hε
  · have : Nonempty (Fin d) := Fin.pos_iff_nonempty.mp hd
    let δ : ℝ := ε / (√(d : ℝ) + 1); have hδ : 0 < δ := by positivity
    filter_upwards [(Finset.eventually_all Finset.univ).mpr fun a ha ↦ hω a ha δ hδ] with n hn η hη
    have hnorm_sq : ‖sampleAvgVec (fun e ↦ Φ e η) X n ω - ∫ ω', Φ (X 0 ω') η ∂μ‖ ^ 2 <
        (d : ℝ) * δ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      refine (Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty (g := fun _ : Fin d ↦ δ ^ 2)
        fun a _ ↦ ?_).trans_eq
          (by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul])
      have hint_a : (∫ ω', Φ (X 0 ω') η ∂μ).ofLp a = ∫ ω', (Φ (X 0 ω') η).ofLp a ∂μ :=
        ((EuclideanSpace.proj (𝕜 := ℝ) a).integral_comp_comm (hΦ_int η hη)).symm
      have havg_a : (sampleAvgVec (fun e ↦ Φ e η) X n ω).ofLp a =
          sampleAvgCriterion (fun k ω' p ↦ (Φ (X k ω') p).ofLp a) n ω η := by
        simp [sampleAvgVec_def, sampleAvgCriterion_def, PiLp.smul_apply, smul_eq_mul]
      rw [PiLp.sub_apply, Real.norm_eq_abs, hint_a, havg_a]
      exact pow_lt_pow_left₀ (hn a (Finset.mem_univ a) η hη) (abs_nonneg _) two_ne_zero
    have hsd : 0 < √(d : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hd)
    have hlt := Real.sqrt_lt_sqrt (sq_nonneg _) hnorm_sq
    rw [Real.sqrt_sq (norm_nonneg _), Real.sqrt_mul (Nat.cast_nonneg d), Real.sqrt_sq hδ.le] at hlt
    exact hlt.trans ((mul_lt_mul_of_pos_left (div_lt_div_of_pos_left hε hsd (by linarith))
      hsd).trans_eq (mul_div_cancel₀ ε hsd.ne'))

/-- Uniform discrepancy envelope over compact `Θ` tends to `0` in probability under an i.i.d.
Lipschitz family. -/
theorem tendsto_measureReal_uniformSup_of_iid {Ω E P : Type*} [MeasurableSpace Ω]
    [MeasurableSpace E] {μ : Measure Ω} [IsProbabilityMeasure μ] [PseudoMetricSpace P]
    {Θ : Set P} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [MeasurableSpace F]
    [BorelSpace F] [SecondCountableTopology F]
    {X : ℕ → Ω → E} {Φ : E → P → F} {env : E → ℝ} {Ψ : P → F}
    (hΘ : IsCompact Θ) (hΘ_ne : Θ.Nonempty)
    (hindep : Pairwise fun i j ↦ IndepFun (X i) (X j) μ)
    (hident : ∀ k, IdentDistrib (X k) (X 0) μ μ)
    (hΦ_lip : ∀ e, ∀ η₁ ∈ Θ, ∀ η₂ ∈ Θ, ‖Φ e η₁ - Φ e η₂‖ ≤ env e * dist η₁ η₂)
    (hΨ_cont : ContinuousOn Ψ Θ) (hΦ_meas : ∀ η ∈ Θ, Measurable (fun e ↦ Φ e η))
    (henv_meas : Measurable env) (henv_int : Integrable (fun ω ↦ env (X 0 ω)) μ)
    (hpt_slln : ∀ η ∈ Θ, ∀ᵐ ω ∂μ,
      Tendsto (fun (n : ℕ) ↦ sampleAvgVec (fun e ↦ Φ e η) X n ω) atTop (𝓝 (Ψ η))) :
    ∀ c : ℝ, 0 < c → Tendsto (fun (n : ℕ) ↦ μ.real
      {ω | c ≤ sSup (Set.range fun η : Θ ↦
        ‖sampleAvgVec (fun e ↦ Φ e η.1) X n ω - Ψ η.1‖)}) atTop (𝓝 0) := by
  intro c hc
  let Eenv : ℝ := ∫ ω', env (X 0 ω') ∂μ; let L0 : ℝ := max Eenv 0 + 1
  have hL0_pos : 0 < L0 := by positivity
  obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := Metric.uniformContinuousOn_iff.mp
    (hΘ.uniformContinuousOn_of_continuous hΨ_cont) (c / 4) (by positivity)
  let δ : ℝ := min δ₁ (c / (4 * L0)); have hδ_pos : 0 < δ := lt_min hδ₁_pos (by positivity)
  obtain ⟨S, hS_sub, hS_fin, hS_cov⟩ := hΘ.elim_finite_subcover_image
    (fun _ _ ↦ Metric.isOpen_ball) (fun η hη ↦ Set.mem_biUnion hη (Metric.mem_ball_self hδ_pos))
  have hS_prob (η : P) (hη : η ∈ S) : Tendsto (fun (n : ℕ) ↦
      μ.real {ω | c / 4 ≤ ‖sampleAvgVec (fun e ↦ Φ e η) X n ω - Ψ η‖}) atTop (𝓝 0) :=
    tendsto_measureReal_norm_ge_of_ae (fun n ↦ (((Finset.aemeasurable_fun_sum (Finset.range n)
      fun k _ ↦ (hΦ_meas η (hS_sub hη)).comp_aemeasurable
        (hident k).aemeasurable_fst).const_smul (n : ℝ)⁻¹).aestronglyMeasurable))
      (hpt_slln η (hS_sub hη)) (by positivity)
  have henv_meas_n (n : ℕ) :
      AEStronglyMeasurable (fun ω ↦ sampleAvgEnvelope (fun k ω' ↦ env (X k ω')) n ω) μ := by
    simp_rw [sampleAvgEnvelope_def]
    exact ((Finset.aemeasurable_fun_sum (Finset.range n) fun k _ ↦
      henv_meas.comp_aemeasurable (hident k).aemeasurable_fst).const_mul
        (n : ℝ)⁻¹).aestronglyMeasurable
  have henv_ae : ∀ᵐ ω ∂μ,
      Tendsto (fun n ↦ sampleAvgEnvelope (fun k ω' ↦ env (X k ω')) n ω) atTop (𝓝 Eenv) :=
    (slln_of_iid hindep hident henv_meas henv_int).mono fun ω hω ↦ by
      simpa only [sampleAvgEnvelope_def, div_eq_inv_mul] using hω
  have henv_prob : Tendsto (fun (n : ℕ) ↦ μ.real
      {ω | L0 < sampleAvgEnvelope (fun k ω' ↦ env (X k ω')) n ω}) atTop (𝓝 0) := by
    refine squeeze_zero (fun _ ↦ measureReal_nonneg) (fun n ↦ measureReal_mono fun ω hω ↦ ?_)
      (tendsto_measureReal_norm_ge_of_ae henv_meas_n henv_ae (by norm_num : (0 : ℝ) < 1 / 2))
    simp only [Set.mem_ofPred_eq, Real.norm_eq_abs] at hω ⊢
    have h1 : (1 / 2 : ℝ) ≤ L0 - Eenv := by dsimp [L0]; linarith [le_max_left Eenv 0]
    exact h1.trans ((by linarith : L0 - Eenv ≤
      sampleAvgEnvelope (fun k ω' ↦ env (X k ω')) n ω - Eenv).trans (le_abs_self _))
  have hsum_prob : Tendsto (fun n ↦ ∑ η ∈ hS_fin.toFinset,
      μ.real {ω | c / 4 ≤ ‖sampleAvgVec (fun e ↦ Φ e η) X n ω - Ψ η‖}) atTop (𝓝 0) := by
    have h0 := tendsto_finsetSum hS_fin.toFinset fun η hη ↦
      hS_prob η (hS_fin.mem_toFinset.mp hη)
    rwa [Finset.sum_const_zero] at h0
  have hdom_prob : Tendsto (fun n ↦
      μ.real {ω | L0 < sampleAvgEnvelope (fun k ω' ↦ env (X k ω')) n ω} +
        ∑ η ∈ hS_fin.toFinset,
          μ.real {ω | c / 4 ≤ ‖sampleAvgVec (fun e ↦ Φ e η) X n ω - Ψ η‖}) atTop (𝓝 0) := by
    have h0 := henv_prob.add hsum_prob
    rwa [add_zero] at h0
  refine squeeze_zero (fun _ ↦ measureReal_nonneg) (fun n ↦ ?_) hdom_prob
  have hsub : {ω : Ω | c ≤ sSup (Set.range fun η : Θ ↦
        ‖sampleAvgVec (fun e ↦ Φ e η.1) X n ω - Ψ η.1‖)} ⊆
      {ω | L0 < sampleAvgEnvelope (fun k ω' ↦ env (X k ω')) n ω} ∪
        ⋃ η ∈ hS_fin.toFinset, {ω | c / 4 ≤ ‖sampleAvgVec (fun e ↦ Φ e η) X n ω - Ψ η‖} := by
    intro ω hω; simp only [Set.mem_ofPred_eq, Set.mem_union, Set.mem_iUnion] at hω ⊢
    by_contra! hgood
    have hsup := sSup_norm_sub_le_of_net hΘ_ne hS_fin hS_cov
      (fun η hη s hs hd ↦ ((norm_sampleAvgVec_sub_le hΦ_lip hη (hS_sub hs) n ω).trans
        (mul_le_mul_of_nonneg_right hgood.1 dist_nonneg)).trans_lt
        ((mul_lt_mul_of_pos_left (hd.trans_le (min_le_right _ _)) hL0_pos).trans_eq
          (by field_simp [hL0_pos.ne'])))
      (fun η hη s hs hd ↦ by
        rw [← dist_eq_norm]
        exact hδ₁ s (hS_sub hs) η hη (dist_comm η s ▸ hd.trans_le (min_le_left _ _))) hgood.2
    linarith
  exact (measureReal_mono hsub).trans ((measureReal_union_le _ _).trans
    (add_le_add le_rfl (measureReal_biUnion_finset_le _ _)))

/-- Consistency in probability of an approximate Z-estimator over a compact parameter set `Θ`
under i.i.d. Lipschitz estimating equations. -/
theorem zEstimator_consistency_of_lipschitz_iid {Ω E : Type*} [MeasurableSpace Ω]
    [MeasurableSpace E] {μ : Measure Ω} [IsProbabilityMeasure μ] {d₁ d₂ : ℕ}
    {Θ : Set (EuclideanSpace ℝ (Fin d₁))} {X : ℕ → Ω → E}
    {Φ : E → EuclideanSpace ℝ (Fin d₁) → EuclideanSpace ℝ (Fin d₂)}
    {env : E → ℝ} {η₀ : EuclideanSpace ℝ (Fin d₁)}
    {η_hat : ℕ → Ω → EuclideanSpace ℝ (Fin d₁)}
    (hΘ : IsCompact Θ) (hη₀ : η₀ ∈ Θ) (hη_mem : ∀ n ω, η_hat n ω ∈ Θ)
    (hindep : Pairwise fun i j ↦ IndepFun (X i) (X j) μ)
    (hident : ∀ k, IdentDistrib (X k) (X 0) μ μ) (henv_nonneg : ∀ e, 0 ≤ env e)
    (hΦ_lip : ∀ e, ∀ η₁ ∈ Θ, ∀ η₂ ∈ Θ, ‖Φ e η₁ - Φ e η₂‖ ≤ env e * dist η₁ η₂)
    (hΦ_meas : ∀ η ∈ Θ, Measurable (fun e ↦ Φ e η)) (henv_meas : Measurable env)
    (hΦ_int : ∀ η ∈ Θ, Integrable (fun ω ↦ Φ (X 0 ω) η) μ)
    (henv_int : Integrable (fun ω ↦ env (X 0 ω)) μ)
    (hid : HasIdentifiableZero (fun η : Θ ↦ ∫ ω', Φ (X 0 ω') η.1 ∂μ) ⟨η₀, hη₀⟩)
    (hZ : IsApproxZEstimator atTop (fun _ ↦ μ)
      (fun n ω (η : Θ) ↦ sampleAvgVec (fun e ↦ Φ e η.1) X n ω)
      (fun n ω ↦ ⟨η_hat n ω, hη_mem n ω⟩)) :
    ∀ ε : ℝ, 0 < ε → Tendsto (fun (n : ℕ) ↦ μ.real {ω | ε ≤ ‖η_hat n ω - η₀‖}) atTop (𝓝 0) := by
  let Ψ (η : EuclideanSpace ℝ (Fin d₁)) := ∫ ω', Φ (X 0 ω') η ∂μ
  let Eenv : ℝ := ∫ ω', env (X 0 ω') ∂μ
  have hEenv_pos : 0 < Eenv + 1 :=
    add_pos_of_nonneg_of_pos (integral_nonneg fun ω ↦ henv_nonneg (X 0 ω)) zero_lt_one
  have hΨ_cont : ContinuousOn Ψ Θ := Metric.continuousOn_iff.mpr fun η₁ h₁ ε hε ↦
    ⟨ε / (Eenv + 1), div_pos hε hEenv_pos, fun η₂ h₂ hdist ↦ by
      rw [dist_eq_norm]; calc ‖Ψ η₂ - Ψ η₁‖ ≤ Eenv * dist η₂ η₁ :=
          norm_integral_sub_le hΦ_lip hΦ_int henv_int h₂ h₁
        _ ≤ (Eenv + 1) * dist η₂ η₁ := mul_le_mul_of_nonneg_right (by linarith) dist_nonneg
        _ < ε :=
          (mul_lt_mul_of_pos_left hdist hEenv_pos).trans_eq (mul_div_cancel₀ ε hEenv_pos.ne')⟩
  have hslln := ae_uniform_tendsto_sampleAvgVec_of_iid hΘ hindep hident henv_nonneg hΦ_lip
    hΦ_meas henv_meas hΦ_int henv_int
  let U (n : ℕ) (ω : Ω) : ℝ :=
    sSup (Set.range fun η : Θ ↦ ‖sampleAvgVec (fun e ↦ Φ e η.1) X n ω - Ψ η.1‖)
  have hU_bd (n : ℕ) (ω : Ω) (η : Θ) :
      ‖sampleAvgVec (fun e ↦ Φ e η.1) X n ω - Ψ η.1‖ ≤ U n ω := by
    have hLf_nn : 0 ≤ sampleAvgEnvelope (fun k ω' ↦ env (X k ω')) n ω := by
      rw [sampleAvgEnvelope_def]
      exact mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg n))
        (Finset.sum_nonneg fun _ _ ↦ henv_nonneg _)
    exact le_csSup (bddAbove_range_norm_sub_of_lip hΘ.isBounded (η₀ := η₀) hLf_nn
      (integral_nonneg fun ω' ↦ henv_nonneg (X 0 ω'))
      (fun ζ hζ ↦ norm_sampleAvgVec_sub_le hΦ_lip hζ hη₀ n ω)
      (fun ζ hζ ↦ norm_integral_sub_le hΦ_lip hΦ_int henv_int hζ hη₀)) ⟨η, rfl⟩
  have hU_tend : ∀ c : ℝ, 0 < c → Tendsto (fun n ↦ μ.real {ω | c ≤ U n ω}) atTop (𝓝 0) :=
    tendsto_measureReal_uniformSup_of_iid hΘ ⟨η₀, hη₀⟩ hindep hident hΦ_lip hΨ_cont
      hΦ_meas henv_meas henv_int fun η hη ↦ hslln.mono fun ω hω ↦
        tendsto_iff_norm_sub_tendsto_zero.mpr <| Metric.tendsto_nhds.mpr fun δ hδ ↦
          (hω δ hδ).mono fun n hn ↦ by
            simpa [Real.dist_eq, abs_of_nonneg (norm_nonneg _)] using hn η hη
  intro ε hε
  have hres := tendsto_measureReal_dist_ge_of_isApproxZEstimator (ι := ℕ) (Ω := fun _ ↦ Ω)
    (Θ := Θ) (Ψ := fun η : Θ ↦ Ψ η.1)
    (Ψ_est := fun n ω (η : Θ) ↦ sampleAvgVec (fun e ↦ Φ e η.1) X n ω)
    (θ₀ := ⟨η₀, hη₀⟩) (θ_hat := fun n ω ↦ ⟨η_hat n ω, hη_mem n ω⟩) (U := U)
    hid hZ hU_bd hU_tend hε
  exact hres.congr fun _ ↦ measureReal_congr (Eventually.of_forall fun _ ↦ by
    simp [Subtype.dist_eq, dist_eq_norm])

/-- Stochastic equicontinuity on shrinking balls around `η₀` from `C^1` uniform Jacobian SLLN
and the vector mean-value theorem. -/
theorem tendsto_stochastic_equicontinuity_of_c1_iid {Ω E : Type*} [MeasurableSpace Ω]
    [MeasurableSpace E] {μ : Measure Ω} [IsProbabilityMeasure μ] {d₁ d₂ : ℕ}
    {X : ℕ → Ω → E} {Φ : E → EuclideanSpace ℝ (Fin d₁) → EuclideanSpace ℝ (Fin d₂)}
    {DΦ : E → EuclideanSpace ℝ (Fin d₁) →
      EuclideanSpace ℝ (Fin d₁) →L[ℝ] EuclideanSpace ℝ (Fin d₂)}
    {envD : E → ℝ} {Ψ : EuclideanSpace ℝ (Fin d₁) → EuclideanSpace ℝ (Fin d₂)}
    {DΨ : EuclideanSpace ℝ (Fin d₁) →
      EuclideanSpace ℝ (Fin d₁) →L[ℝ] EuclideanSpace ℝ (Fin d₂)}
    {η₀ : EuclideanSpace ℝ (Fin d₁)} {δ₀ : ℝ} (hδ₀ : 0 < δ₀)
    {r : ℕ → ℝ} (hr_pos : ∀ᶠ (n : ℕ) in atTop, 0 < r n)
    {η_hat : ℕ → Ω → EuclideanSpace ℝ (Fin d₁)}
    (hindep : Pairwise fun i j ↦ IndepFun (X i) (X j) μ)
    (hident : ∀ k, IdentDistrib (X k) (X 0) μ μ) (henvD_nonneg : ∀ e, 0 ≤ envD e)
    (hdiff_Φ : ∀ e, ∀ η ∈ Metric.closedBall η₀ δ₀, HasFDerivAt (Φ e) (DΦ e η) η)
    (hdiff_Ψ : ∀ η ∈ Metric.closedBall η₀ δ₀, HasFDerivAt Ψ (DΨ η) η)
    (hDΦ_lip : ∀ e, ∀ η₁ ∈ Metric.closedBall η₀ δ₀, ∀ η₂ ∈ Metric.closedBall η₀ δ₀,
      ‖DΦ e η₁ - DΦ e η₂‖ ≤ envD e * dist η₁ η₂)
    (hDΨ_cont : ContinuousOn DΨ (Metric.closedBall η₀ δ₀))
    (hDΦ_meas : ∀ η ∈ Metric.closedBall η₀ δ₀, Measurable (fun e ↦ DΦ e η))
    (henvD_meas : Measurable envD)
    (hDΦ_int : ∀ η ∈ Metric.closedBall η₀ δ₀, Integrable (fun ω ↦ DΦ (X 0 ω) η) μ)
    (henvD_int : Integrable (fun ω ↦ envD (X 0 ω)) μ)
    (hDΨ_eq : ∀ η ∈ Metric.closedBall η₀ δ₀, DΨ η = ∫ ω', DΦ (X 0 ω') η ∂μ)
    (hη_cons : ∀ ε > 0, Tendsto (fun n ↦ μ.real {ω | ε ≤ ‖η_hat n ω - η₀‖}) atTop (𝓝 0)) :
    ∀ ε : ℝ, 0 < ε → Tendsto (fun (n : ℕ) ↦ μ.real {ω | ε * ((r n)⁻¹ + ‖η_hat n ω - η₀‖) ≤
      ‖(sampleAvgVec (fun e ↦ Φ e (η_hat n ω)) X n ω - Ψ (η_hat n ω)) -
        (sampleAvgVec (fun e ↦ Φ e η₀) X n ω - Ψ η₀)‖}) atTop (𝓝 0) := by
  let B := Metric.closedBall η₀ δ₀; have hB_cmp : IsCompact B := isCompact_closedBall η₀ δ₀
  have hpt_slln : ∀ η ∈ B, ∀ᵐ ω ∂μ,
      Tendsto (fun (n : ℕ) ↦ sampleAvgVec (fun e ↦ DΦ e η) X n ω) atTop (𝓝 (DΨ η)) := by
    intro η hη
    have hcoord (j : Fin d₁) (a : Fin d₂) : ∀ᵐ ω ∂μ,
        Tendsto (fun (n : ℕ) ↦ (sampleAvgVec (fun e ↦ DΦ e η) X n ω)
          (EuclideanSpace.single j 1) a) atTop (𝓝 (DΨ η (EuclideanSpace.single j 1) a)) := by
      let ev : (EuclideanSpace ℝ (Fin d₁) →L[ℝ] EuclideanSpace ℝ (Fin d₂)) →L[ℝ] ℝ :=
        (EuclideanSpace.proj (𝕜 := ℝ) a).comp
          (ContinuousLinearMap.apply ℝ (EuclideanSpace ℝ (Fin d₂)) (EuclideanSpace.single j 1))
      have hss := slln_of_iid hindep hident (ev.continuous.measurable.comp (hDΦ_meas η hη))
        (ev.integrable_comp (hDΦ_int η hη))
      rw [show ∫ ω, (⇑ev ∘ fun e ↦ DΦ e η) (X 0 ω) ∂μ = DΨ η (EuclideanSpace.single j 1) a by
        change ∫ ω, ev (DΦ (X 0 ω) η) ∂μ = ev (DΨ η)
        rw [hDΨ_eq η hη, ev.integral_comp_comm (hDΦ_int η hη)]] at hss
      exact hss.mono fun ω hω ↦ hω.congr fun n ↦ by simp [ev, sampleAvgVec_def, div_eq_inv_mul]
    filter_upwards [ae_all_finset Finset.univ fun j _ ↦
      ae_all_finset Finset.univ fun a _ ↦ hcoord j a] with ω hω
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ opNorm_euclideanCLM_le_sum_single _) ?_
    have hsum0 := tendsto_finsetSum Finset.univ fun j (_ : j ∈ Finset.univ) ↦
      tendsto_iff_norm_sub_tendsto_zero.mp (tendsto_euclidean_of_coord
        (c := DΨ η (EuclideanSpace.single j 1)) fun a ↦
          hω j (Finset.mem_univ j) a (Finset.mem_univ a))
    rwa [Finset.sum_const_zero] at hsum0
  have hsup_prob := tendsto_measureReal_uniformSup_of_iid hB_cmp
    (Metric.nonempty_closedBall.mpr hδ₀.le) hindep hident hDΦ_lip hDΨ_cont
    hDΦ_meas henvD_meas henvD_int hpt_slln
  intro ε hε
  let U (n : ℕ) (ω : Ω) := sSup (Set.range fun η : B ↦
    ‖sampleAvgVec (fun e ↦ DΦ e η.1) X n ω - DΨ η.1‖)
  have hU_bdd (n : ℕ) (ω : Ω) : BddAbove (Set.range fun η : B ↦
      ‖sampleAvgVec (fun e ↦ DΦ e η.1) X n ω - DΨ η.1‖) := by
    obtain ⟨M₀, hM₀⟩ := (hB_cmp.image_of_continuousOn hDΨ_cont.norm).bddAbove
    refine ⟨∑ k ∈ Finset.range n, (n : ℝ)⁻¹ * (‖DΦ (X k ω) η₀‖ + envD (X k ω) * δ₀) + M₀, ?_⟩
    rintro _ ⟨η, rfl⟩
    refine (norm_sub_le _ _).trans (add_le_add ?_ (hM₀ ⟨η.1, η.2, rfl⟩))
    rw [sampleAvgVec_def, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg n))]
    refine (mul_le_mul_of_nonneg_left (norm_sum_le _ _)
      (inv_nonneg.mpr (Nat.cast_nonneg n))).trans ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_left ?_
      (inv_nonneg.mpr (Nat.cast_nonneg n))
    have hdl := hDΦ_lip (X k ω) η.1 η.2 η₀ (Metric.mem_closedBall_self hδ₀.le)
    linarith [norm_sub_norm_le (DΦ (X k ω) η.1) (DΦ (X k ω) η₀),
      mul_le_mul_of_nonneg_left (Metric.mem_closedBall.mp η.2) (henvD_nonneg (X k ω))]
  have hdom_eq : Tendsto (fun n ↦
      μ.real {ω | δ₀ ≤ ‖η_hat n ω - η₀‖} + μ.real {ω | ε ≤ U n ω}) atTop (𝓝 0) := by
    have h0 := (hη_cons δ₀ hδ₀).add (hsup_prob ε hε)
    rwa [add_zero] at h0
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hdom_eq
    (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_
  filter_upwards [hr_pos] with n hrn
  have hsub : {ω | ε * ((r n)⁻¹ + ‖η_hat n ω - η₀‖) ≤
      ‖(sampleAvgVec (fun e ↦ Φ e (η_hat n ω)) X n ω - Ψ (η_hat n ω)) -
        (sampleAvgVec (fun e ↦ Φ e η₀) X n ω - Ψ η₀)‖} ⊆
      {ω | δ₀ ≤ ‖η_hat n ω - η₀‖} ∪ {ω | ε ≤ U n ω} := by
    intro ω hω; simp only [Set.mem_ofPred_eq, Set.mem_union] at hω ⊢; by_contra! hgood
    have hmem_hat : η_hat n ω ∈ B := by
      rw [Metric.mem_closedBall, dist_eq_norm]; exact hgood.1.le
    let G (η : EuclideanSpace ℝ (Fin d₁)) := sampleAvgVec (fun e ↦ Φ e η) X n ω - Ψ η
    have hG_diff : ∀ η ∈ B, HasFDerivAt G (sampleAvgVec (fun e ↦ DΦ e η) X n ω - DΨ η) η :=
      fun η hη ↦ ((by simp_rw [sampleAvgVec_def]; exact (HasFDerivAt.fun_sum fun k _ ↦
        hdiff_Φ (X k ω) η hη).const_smul (n : ℝ)⁻¹ : HasFDerivAt
          (fun η' ↦ sampleAvgVec (fun e ↦ Φ e η') X n ω)
          (sampleAvgVec (fun e ↦ DΦ e η) X n ω) η)).sub (hdiff_Ψ η hη)
    have hmvt := (convex_closedBall η₀ δ₀).norm_image_sub_le_of_norm_hasFDerivWithin_le
      (fun η hη ↦ (hG_diff η hη).hasFDerivWithinAt)
      (fun η hη ↦ le_csSup (hU_bdd n ω) ⟨⟨η, hη⟩, rfl⟩)
      (Metric.mem_closedBall_self hδ₀.le) hmem_hat
    rcases eq_or_lt_of_le (norm_nonneg (η_hat n ω - η₀)) with h0 | hpos
    · rw [sub_eq_zero.mp (norm_eq_zero.mp h0.symm), sub_self, norm_zero, add_zero, sub_self,
        norm_zero] at hω; exact not_lt_of_ge hω (mul_pos hε (inv_pos.mpr hrn))
    · have hle2 : ε * ‖η_hat n ω - η₀‖ ≤ ε * ((r n)⁻¹ + ‖η_hat n ω - η₀‖) :=
        mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (inv_nonneg.mpr hrn.le)) hε.le
      exact not_le_of_gt (hmvt.trans_lt ((mul_lt_mul_of_pos_right hgood.2 hpos).trans_le hle2)) hω
  exact (measureReal_mono hsub).trans (measureReal_union_le _ _)

private lemma isApproxZEstimator_of_atRate_sqrt {Ω Θ F : Type*} [MeasurableSpace Ω]
    [SeminormedAddCommGroup F] {μ : Measure Ω}
    {Ψ_est : ℕ → Ω → Θ → F} {θ_hat : ℕ → Ω → Θ} (h0 : ∀ ω, Ψ_est 0 ω (θ_hat 0 ω) = 0)
    (hZ : IsApproxZEstimatorAtRate atTop (fun _ ↦ μ) (fun (n : ℕ) ↦ √(n : ℝ)) Ψ_est θ_hat) :
    IsApproxZEstimator atTop (fun _ ↦ μ) Ψ_est θ_hat := by
  rw [isApproxZEstimator_iff]
  obtain ⟨η, hη_meas, hη_nn, hη_tend, hη_le⟩ := isApproxZEstimatorAtRate_iff.mp hZ
  refine ⟨η, hη_meas, hη_nn, hη_tend, fun n ω ↦ ?_⟩
  rcases n with _ | n
  · rw [h0, norm_zero]; exact hη_nn 0 ω
  · exact (le_mul_of_one_le_left (norm_nonneg _)
      (Real.sqrt_one ▸ Real.sqrt_le_sqrt (Nat.one_le_cast.mpr (Nat.succ_pos n)))).trans
      (hη_le (n + 1) ω)

private lemma tendstoInDistribution_sqrt_sampleAvgVec_of_iid {Ω E : Type*} [MeasurableSpace Ω]
    [MeasurableSpace E] {μ : Measure Ω} [IsProbabilityMeasure μ] {d : ℕ}
    {X : ℕ → Ω → E} {φ : E → EuclideanSpace ℝ (Fin d)}
    (hindep : iIndepFun X μ) (hident : ∀ k, IdentDistrib (X k) (X 0) μ μ)
    (hφ_meas : Measurable φ) (hφ_Lp : MemLp (fun ω ↦ φ (X 0 ω)) 2 μ)
    (hφ_mean : ∫ ω', φ (X 0 ω') ∂μ = 0) :
    TendstoInDistribution (fun (n : ℕ) ω ↦ √(n : ℝ) • sampleAvgVec φ X n ω) atTop id
      (fun _ ↦ μ) (multivariateGaussian 0 (TauCeti.covMatrix (μ.map (fun ω ↦ φ (X 0 ω))))) := by
  have hclt := tendstoInDistribution_inv_sqrt_smul_sum_sub_multivariateGaussian
    (hindep.comp (fun _ ↦ φ) (fun _ ↦ hφ_meas)) (fun k ↦ (hident k).comp hφ_meas) hφ_Lp
    (HasLaw.id (μ := multivariateGaussian 0 (TauCeti.covMatrix (μ.map (fun ω ↦ φ (X 0 ω))))))
  have heq : (fun (n : ℕ) ω ↦ √(n : ℝ) • sampleAvgVec φ X n ω) =
      fun (n : ℕ) ω ↦ (√(n : ℝ))⁻¹ •
        (∑ k ∈ Finset.range n, (φ ∘ X k) ω - (n : ℝ) • ∫ ω', (φ ∘ X 0) ω' ∂μ) := by
    ext (n : ℕ) ω a
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp [sampleAvgVec_def]
    · have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
      have hsq : √(n : ℝ) * (n : ℝ)⁻¹ = (√(n : ℝ))⁻¹ := by
        have hs : √(n : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hn_pos).ne'
        calc √(n : ℝ) * (n : ℝ)⁻¹ = √(n : ℝ) * (√(n : ℝ) * √(n : ℝ))⁻¹ := by
              rw [Real.mul_self_sqrt hn_pos.le]
          _ = (√(n : ℝ))⁻¹ := by rw [mul_inv, ← mul_assoc, mul_inv_cancel₀ hs, one_mul]
      simp only [Function.comp_apply, hφ_mean, smul_zero, sub_zero, sampleAvgVec_def,
        smul_smul, hsq]
  rwa [heq]

/-- Bahadur linear expansion and Huber sandwich asymptotic normality for `C^1` Z-estimators on a
compact parameter set `Θ` under i.i.d. sampling. -/
theorem zEstimator_bahadur_and_huber_sandwich_of_c1_iid {Ω E : Type*} [MeasurableSpace Ω]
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
    (hΘ : IsCompact Θ) (hη₀ : η₀ ∈ Θ) (hB_sub : Metric.closedBall η₀ δ₀ ⊆ Θ)
    (hη_mem : ∀ n ω, η_hat n ω ∈ Θ) (hη_meas : ∀ n, AEMeasurable (η_hat n) μ)
    (hindep : iIndepFun X μ) (hident : ∀ k, IdentDistrib (X k) (X 0) μ μ)
    (henv_nonneg : ∀ e, 0 ≤ env e) (henvD_nonneg : ∀ e, 0 ≤ envD e)
    (hΦ_lip : ∀ e, ∀ η₁ ∈ Θ, ∀ η₂ ∈ Θ, ‖Φ e η₁ - Φ e η₂‖ ≤ env e * dist η₁ η₂)
    (hΦ_meas : ∀ η ∈ Θ, Measurable (fun e ↦ Φ e η)) (henv_meas : Measurable env)
    (hΦ_int : ∀ η ∈ Θ, Integrable (fun ω ↦ Φ (X 0 ω) η) μ)
    (henv_int : Integrable (fun ω ↦ env (X 0 ω)) μ)
    (hΦ_Lp : MemLp (fun ω ↦ Φ (X 0 ω) η₀) 2 μ)
    (hdiff_Φ : ∀ e, ∀ η ∈ Metric.closedBall η₀ δ₀, HasFDerivAt (Φ e) (DΦ e η) η)
    (hdiff_Ψ : ∀ η ∈ Metric.closedBall η₀ δ₀, HasFDerivAt Ψ (DΨ η) η)
    (hDΦ_lip : ∀ e, ∀ η₁ ∈ Metric.closedBall η₀ δ₀, ∀ η₂ ∈ Metric.closedBall η₀ δ₀,
      ‖DΦ e η₁ - DΦ e η₂‖ ≤ envD e * dist η₁ η₂)
    (hDΨ_cont : ContinuousOn DΨ (Metric.closedBall η₀ δ₀))
    (hDΦ_meas : ∀ η ∈ Metric.closedBall η₀ δ₀, Measurable (fun e ↦ DΦ e η))
    (henvD_meas : Measurable envD)
    (hDΦ_int : ∀ η ∈ Metric.closedBall η₀ δ₀, Integrable (fun ω ↦ DΦ (X 0 ω) η) μ)
    (henvD_int : Integrable (fun ω ↦ envD (X 0 ω)) μ)
    (hΨ_eq : ∀ η ∈ Θ, Ψ η = ∫ ω', Φ (X 0 ω') η ∂μ)
    (hDΨ_eq : ∀ η ∈ Metric.closedBall η₀ δ₀, DΨ η = ∫ ω', DΦ (X 0 ω') η ∂μ)
    (hid : HasIdentifiableZero (fun η : Θ ↦ Ψ η.1) ⟨η₀, hη₀⟩)
    (hV_unit : IsUnit ((Matrix.toEuclideanCLM (𝕜 := ℝ)).symm (DΨ η₀)).det)
    (hZ_rate : IsApproxZEstimatorAtRate atTop (fun _ ↦ μ) (fun (n : ℕ) ↦ √(n : ℝ))
      (fun n ω (η : Θ) ↦ sampleAvgVec (fun e ↦ Φ e η.1) X n ω)
      (fun n ω ↦ ⟨η_hat n ω, hη_mem n ω⟩)) :
    let V : Matrix (Fin d) (Fin d) ℝ := (Matrix.toEuclideanCLM (𝕜 := ℝ)).symm (DΨ η₀)
    let S : Matrix (Fin d) (Fin d) ℝ := TauCeti.covMatrix (μ.map (fun ω ↦ Φ (X 0 ω) η₀))
    (∀ ε : ℝ, 0 < ε →
      Tendsto (fun (n : ℕ) ↦ μ.real {ω | ε ≤ ‖η_hat n ω - η₀‖}) atTop (𝓝 0)) ∧
    (∀ ε : ℝ, 0 < ε → Tendsto (fun (n : ℕ) ↦ μ.real {ω | ε ≤ ‖√(n : ℝ) • (η_hat n ω - η₀) +
      (Matrix.toEuclideanCLE V (isUnit_iff_ne_zero.mp hV_unit)).symm
        (√(n : ℝ) • sampleAvgVec (fun e ↦ Φ e η₀) X n ω)‖}) atTop (𝓝 0)) ∧
    TendstoInDistribution (fun (n : ℕ) ω ↦ √(n : ℝ) • (η_hat n ω - η₀)) atTop id (fun _ ↦ μ)
      (multivariateGaussian 0 (V⁻¹ * S * V⁻¹.transpose)) := by
  classical
  intro V S
  have hη₀_B : η₀ ∈ Metric.closedBall η₀ δ₀ := Metric.mem_closedBall_self hδ₀.le
  have hpair : Pairwise fun i j ↦ IndepFun (X i) (X j) μ := fun _ _ hij ↦ hindep.indepFun hij
  have hid' : HasIdentifiableZero (fun η : Θ ↦ ∫ ω', Φ (X 0 ω') η.1 ∂μ) ⟨η₀, hη₀⟩ := by
    rw [hasIdentifiableZero_iff] at hid ⊢
    refine ⟨(hΨ_eq η₀ (hB_sub hη₀_B)).symm.trans hid.1, fun ε hε ↦ ?_⟩
    obtain ⟨δ, hδ_pos, hδ⟩ := hid.2 ε hε
    exact ⟨δ, hδ_pos, fun η hη ↦ by rw [← hΨ_eq η.1 η.2]; exact hδ η hη⟩
  have hη_cons := zEstimator_consistency_of_lipschitz_iid hΘ hη₀ hη_mem hpair hident henv_nonneg
    hΦ_lip hΦ_meas henv_meas hΦ_int henv_int hid'
    (isApproxZEstimator_of_atRate_sqrt (fun ω ↦ by simp [sampleAvgVec_def]) hZ_rate)
  have hΨ0 : Ψ η₀ = 0 := (hasIdentifiableZero_iff.mp hid).1
  have hΨ_deriv : HasFDerivAt Ψ (Matrix.toEuclideanCLM (𝕜 := ℝ) V) η₀ := by
    dsimp only [V]; rw [(Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ)).apply_symm_apply (DΨ η₀)]
    exact hdiff_Ψ η₀ hη₀_B
  have hr_top : Tendsto (fun (n : ℕ) ↦ √(n : ℝ)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  let V_cle := Matrix.toEuclideanCLE V (isUnit_iff_ne_zero.mp hV_unit)
  have hΨ_d' : HasFDerivAt Ψ (V_cle : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))
      η₀ := by rwa [Matrix.coe_toEuclideanCLE]
  have hZ_app : ∀ ε > 0, Tendsto (fun (n : ℕ) ↦ μ.real
      {ω | ε ≤ ‖√(n : ℝ) • sampleAvgVec (fun e ↦ Φ e (η_hat n ω)) X n ω‖}) atTop (𝓝 0) :=
    fun ε hε ↦ by simpa only [norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg _)] using
      hZ_rate.tendsto_measureReal hε
  have hequicont := tendsto_stochastic_equicontinuity_of_c1_iid hδ₀
    (eventually_atTop.mpr ⟨1, fun n hn ↦ Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn)⟩)
    hpair hident henvD_nonneg hdiff_Φ hdiff_Ψ hDΦ_lip hDΨ_cont hDΦ_meas henvD_meas hDΦ_int
    henvD_int hDΨ_eq hη_cons
  have hCLT_score := tendstoInDistribution_sqrt_sampleAvgVec_of_iid hindep hident
    (hΦ_meas η₀ (hB_sub hη₀_B)) hΦ_Lp ((hΨ_eq η₀ (hB_sub hη₀_B)).symm.trans hΨ0)
  exact ⟨hη_cons,
    fun ε hε ↦ tendsto_bahadur_representation_of_zEstimator (ι := ℕ) (Ω := fun _ ↦ Ω) (V := V_cle)
      (r := fun (n : ℕ) ↦ √(n : ℝ)) (Ψ_est := fun n ω η ↦ sampleAvgVec (fun e ↦ Φ e η) X n ω)
      (θ_hat := η_hat) hr_top hΨ0 hΨ_d' hη_cons hZ_app hequicont hCLT_score hε,
    tendstoInDistribution_huber_sandwich_multivariateGaussian (ι := ℕ)
      (Ω := fun _ ↦ Ω) (r := fun (n : ℕ) ↦ √(n : ℝ))
      (Ψ_est := fun n ω η ↦ sampleAvgVec (fun e ↦ Φ e η) X n ω) (θ_hat := η_hat)
      hV_unit (posSemidef_covMatrix_map hΦ_Lp) hr_top hΨ0 hΨ_deriv hη_meas hη_cons hZ_app
      hequicont hCLT_score (HasLaw.id (μ := multivariateGaussian 0 S))
      (HasLaw.id (μ := multivariateGaussian 0 (V⁻¹ * S * V⁻¹.transpose)))⟩

end RegularityAndSandwich

/-! ### 2. Coarse-SNMM Regularity, Positivity, and Stacked Estimating Equations -/

section CoarseSNMMRegularity

/-- Feature norm bound for the 3-parameter ART treatment-effect model on bounded visits. -/
theorem norm_exART3Features_le {K m k : ℕ} (hm : m ≤ K) (hk : k ≤ K + 1) :
    ‖exART3Features m k‖ ≤ √(((K + 1 : ℝ) ^ 2) * (1 + (K : ℝ) ^ 2 + (K : ℝ) ^ 4)) := by
  rw [exART3Features_def]; split_ifs with hmk
  · have hd : ((k - m : ℕ) : ℝ) ≤ K + 1 := by exact_mod_cast (Nat.sub_le k m).trans hk
    have hm_le : (m : ℝ) ≤ K := Nat.cast_le.mpr hm
    rw [EuclideanSpace.norm_eq]; refine Real.sqrt_le_sqrt ?_
    simp only [Real.norm_eq_abs, sq_abs, Fin.sum_univ_three, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val]
    have h1 := pow_le_pow_left₀ (Nat.cast_nonneg _) hd 2
    have hm2 := pow_le_pow_left₀ (Nat.cast_nonneg _) hm_le 2
    have hm4 := pow_le_pow_left₀ (Nat.cast_nonneg _) hm_le 4
    nlinarith [mul_le_mul hm2 h1 (sq_nonneg _) (sq_nonneg _),
      mul_le_mul hm4 h1 (sq_nonneg _) (pow_nonneg (Nat.cast_nonneg K) 4)]
  · rw [norm_zero]; exact Real.sqrt_nonneg _

/-- Lipschitz bound and Fréchet derivative of `exART3Gamma` in `ψ` for bounded study horizon. -/
theorem exART3Gamma_hasFDerivAt_and_lipschitz {Cov : Type*} {K m k : ℕ}
    (hm : m ≤ K) (hk : k ≤ K + 1) (hl : Fin (m + 1) → Cov) (ψ₁ ψ₂ : EuclideanSpace ℝ (Fin 3)) :
    HasFDerivAt (fun ψ ↦ exART3Gamma ψ m k hl) (innerSL ℝ (exART3Features m k)) ψ₁ ∧
      |exART3Gamma ψ₁ m k hl - exART3Gamma ψ₂ m k hl| ≤
        √(((K + 1 : ℝ) ^ 2) * (1 + (K : ℝ) ^ 2 + (K : ℝ) ^ 4)) * ‖ψ₁ - ψ₂‖ := by
  have hfun : (fun ψ : EuclideanSpace ℝ (Fin 3) ↦ exART3Gamma ψ m k hl) =
      ⇑(innerSL ℝ (exART3Features m k)) := by
    ext ψ; rw [exART3Gamma_def, innerSL_apply_apply, real_inner_comm]
  refine ⟨hfun ▸ (innerSL ℝ (exART3Features m k)).hasFDerivAt, ?_⟩
  rw [exART3Gamma_def, exART3Gamma_def, ← inner_sub_left]
  exact (abs_real_inner_le_norm (ψ₁ - ψ₂) (exART3Features m k)).trans <| by
    rw [mul_comm]; exact mul_le_mul_of_nonneg_right (norm_exART3Features_le hm hk) (norm_nonneg _)

/-- Feature norm bound for the 8-parameter ART treatment-effect model under bounded covariates. -/
theorem norm_exART8Features_le {Cov : Type*} {K m k : ℕ} {lvl : Cov → ℝ} {C_L : ℝ}
    (hlvl : ∀ c, |lvl c| ≤ C_L) (hm : m ≤ K) (hk : k ≤ K + 1)
    (hl : Fin (m + 1) → Cov) :
    ‖exART8Features lvl m k hl‖ ≤
      √((K + 1 : ℝ) ^ 2 + (K : ℝ) ^ 2 * (K + 1 : ℝ) ^ 2 + (K : ℝ) ^ 4 * (K + 1 : ℝ) ^ 2 +
        (K + 1 : ℝ) ^ 4 + (K + 1 : ℝ) ^ 6 + (K + 1 : ℝ) ^ 4 +
        C_L ^ 2 * (K + 1 : ℝ) ^ 2 + C_L ^ 2) := by
  rw [exART8Features_def]; split_ifs with hmk
  · have hd : ((k - m : ℕ) : ℝ) ≤ K + 1 := by exact_mod_cast (Nat.sub_le k m).trans hk
    have hm_le : (m : ℝ) ≤ K := Nat.cast_le.mpr hm
    have hk_le : (k : ℝ) ≤ K + 1 := by exact_mod_cast hk
    have hlv2 : lvl (hl ⟨m, Nat.lt_succ_self m⟩) ^ 2 ≤ C_L ^ 2 :=
      sq_abs (lvl (hl ⟨m, Nat.lt_succ_self m⟩)) ▸ pow_le_pow_left₀ (abs_nonneg _) (hlvl _) 2
    have hd2 := pow_le_pow_left₀ (Nat.cast_nonneg _) hd 2
    have hm2 := pow_le_pow_left₀ (Nat.cast_nonneg _) hm_le 2
    have hm4 := pow_le_pow_left₀ (Nat.cast_nonneg _) hm_le 4
    have hk2 := pow_le_pow_left₀ (Nat.cast_nonneg _) hk_le 2
    have hk4 := pow_le_pow_left₀ (Nat.cast_nonneg _) hk_le 4
    rw [EuclideanSpace.norm_eq]; refine Real.sqrt_le_sqrt ?_
    simp only [Real.norm_eq_abs, sq_abs, Fin.sum_univ_eight, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val, mul_pow, ← pow_mul]
    rw [show (2 : ℕ) * 2 = 4 from rfl]
    linarith [mul_le_mul hm2 hd2 (sq_nonneg _) (by positivity),
      mul_le_mul hm4 hd2 (sq_nonneg _) (by positivity),
      (mul_le_mul hk2 hd2 (sq_nonneg _) (sq_nonneg _)).trans_eq
        (by ring : (K + 1 : ℝ) ^ 2 * (K + 1 : ℝ) ^ 2 = (K + 1 : ℝ) ^ 4),
      (mul_le_mul hk4 hd2 (sq_nonneg _) (by positivity)).trans_eq
        (by ring : (K + 1 : ℝ) ^ 4 * (K + 1 : ℝ) ^ 2 = (K + 1 : ℝ) ^ 6),
      (pow_le_pow_left₀ (sq_nonneg _) hd2 2).trans_eq
        (by ring : ((K + 1 : ℝ) ^ 2) ^ 2 = (K + 1 : ℝ) ^ 4),
      mul_le_mul hlv2 hd2 (sq_nonneg _) (by positivity)]
  · rw [norm_zero]; exact Real.sqrt_nonneg _

/-- Lipschitz bound on linear blipped mimicking outcomes `mimickingHParam sys γ ψ k ω`
when `γ ψ m k hl = ⟪ψ, feat m k hl⟫_ℝ` with features bounded by `M_feat`. -/
theorem abs_mimickingHParam_sub_le_of_inner {K p : ℕ} {Ω Cov : Type*} [MeasurableSpace Ω]
    [MeasurableSpace Cov] (sys : CoarseSNMMProcess K Ω Cov)
    (feat : ∀ m : ℕ, ℕ → (Fin (m + 1) → Cov) → EuclideanSpace ℝ (Fin p))
    {M_feat : ℝ} (hfeat : ∀ m ≤ K, ∀ k ≤ K + 1, ∀ hl, ‖feat m k hl‖ ≤ M_feat)
    {k : ℕ} (hk : k ≤ K + 1) (ω : Ω) (ψ₁ ψ₂ : EuclideanSpace ℝ (Fin p)) :
    |mimickingHParam sys (fun ψ m k' hl ↦ ⟪ψ, feat m k' hl⟫_ℝ) ψ₁ k ω -
      mimickingHParam sys (fun ψ m k' hl ↦ ⟪ψ, feat m k' hl⟫_ℝ) ψ₂ k ω| ≤
      M_feat * ‖ψ₁ - ψ₂‖ := by
  rw [mimickingHParam_def, mimickingHParam_def, mimickingH_def, mimickingH_def]; split_ifs with hTk
  · rw [show (sys.Y k ω - ⟪ψ₁, feat (sys.initTime ω) k (sys.histL (sys.initTime ω) ω)⟫_ℝ) -
      (sys.Y k ω - ⟪ψ₂, feat (sys.initTime ω) k (sys.histL (sys.initTime ω) ω)⟫_ℝ) =
      -⟪ψ₁ - ψ₂, feat (sys.initTime ω) k (sys.histL (sys.initTime ω) ω)⟫_ℝ by
      rw [inner_sub_left]; ring, abs_neg]
    exact (abs_real_inner_le_norm _ _).trans <| by
      rw [mul_comm]; exact mul_le_mul_of_nonneg_right
        (hfeat _ (Nat.lt_succ_iff.mp (hTk.trans_le hk)) k hk _) (norm_nonneg _)
  · simp only [sub_self, abs_zero]
    exact mul_nonneg ((norm_nonneg _).trans (hfeat 0 (Nat.zero_le K) k hk (sys.histL 0 ω)))
      (norm_nonneg _)

private lemma finset_prod_ge_const_pow {s : Finset ℕ} {c : ℝ} {f : ℕ → ℝ} (hc : 0 ≤ c)
    (hf : ∀ j ∈ s, c ≤ f j) : c ^ s.card ≤ ∏ j ∈ s, f j := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert j t hjt ih =>
    rw [Finset.card_insert_of_notMem hjt, pow_succ', Finset.prod_insert hjt]
    exact mul_le_mul (hf j (Finset.mem_insert_self j t))
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)) (pow_nonneg hc _)
      (hc.trans (hf j (Finset.mem_insert_self j t)))

private lemma abs_finset_prod_sub_le_sum_of_mem_Icc {s : Finset ℕ} {a b : ℕ → ℝ}
    (ha : ∀ j ∈ s, a j ∈ Set.Icc (0 : ℝ) 1) (hb : ∀ j ∈ s, b j ∈ Set.Icc (0 : ℝ) 1) :
    |∏ j ∈ s, a j - ∏ j ∈ s, b j| ≤ ∑ j ∈ s, |a j - b j| := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert j t hjt ih =>
    have ha_t : ∀ i ∈ t, a i ∈ Set.Icc (0 : ℝ) 1 := fun i hi ↦ ha i (Finset.mem_insert_of_mem hi)
    have hb_t : ∀ i ∈ t, b i ∈ Set.Icc (0 : ℝ) 1 := fun i hi ↦ hb i (Finset.mem_insert_of_mem hi)
    have hp_a : |∏ i ∈ t, a i| ≤ 1 :=
      (abs_of_nonneg (Finset.prod_nonneg fun i hi ↦ (ha_t i hi).1)).trans_le
        (Finset.prod_le_one₀ (fun i hi ↦ (ha_t i hi).1) (fun i hi ↦ (ha_t i hi).2))
    have hb_j : |b j| ≤ 1 := abs_le.mpr
      ⟨by linarith [(hb j (Finset.mem_insert_self j t)).1], (hb j (Finset.mem_insert_self j t)).2⟩
    rw [Finset.prod_insert hjt, Finset.prod_insert hjt, Finset.sum_insert hjt,
      show a j * ∏ i ∈ t, a i - b j * ∏ i ∈ t, b i =
        (a j - b j) * ∏ i ∈ t, a i + b j * (∏ i ∈ t, a i - ∏ i ∈ t, b i) by ring]
    have htri := (abs_add_le ((a j - b j) * ∏ i ∈ t, a i)
      (b j * (∏ i ∈ t, a i - ∏ i ∈ t, b i))).trans (by rw [abs_mul, abs_mul])
    linarith [mul_le_mul_of_nonneg_left hp_a (abs_nonneg (a j - b j)),
      mul_le_mul_of_nonneg_right hb_j (abs_nonneg (∏ i ∈ t, a i - ∏ i ∈ t, b i)), ih ha_t hb_t]

/-- Positivity upper bound on `ipcwWeight`: if censoring survival probabilities satisfy
`c₀ ≤ cProb j ω` (`0 < c₀ ≤ 1`) for all `j ∈ Icc (m + 1) k` with `k ≤ K + 1`, then
`|ipcwWeight cProb m k ω| ≤ c₀⁻¹ ^ (K + 1)`. -/
theorem abs_ipcwWeight_le_of_positivity {K m k : ℕ} {Ω : Type*} {cProb : ℕ → Ω → ℝ} {c₀ : ℝ}
    (hc₀_pos : 0 < c₀) (hc₀_le : c₀ ≤ 1) (hk : k ≤ K + 1) (ω : Ω)
    (hpos : ∀ j ∈ Finset.Icc (m + 1) k, c₀ ≤ cProb j ω) :
    |ipcwWeight cProb m k ω| ≤ c₀⁻¹ ^ (K + 1) := by
  rw [ipcwWeight_def]
  have hprod_ge := finset_prod_ge_const_pow hc₀_pos.le hpos
  have hc_pow_pos : 0 < c₀ ^ (Finset.Icc (m + 1) k).card := pow_pos hc₀_pos _
  rw [abs_of_nonneg (inv_nonneg.mpr (hc_pow_pos.le.trans hprod_ge))]
  exact ((inv_pow c₀ _).symm ▸ inv_anti₀ hc_pow_pos hprod_ge).trans
    (pow_le_pow_right₀ ((one_le_inv₀ hc₀_pos).mpr hc₀_le) (by rw [Nat.card_Icc]; omega))

/-- Lipschitz bound on `ipcwWeight` under positivity `c₀ ≤ cProb₁, cProb₂ ≤ 1`. -/
theorem abs_ipcwWeight_sub_le_of_positivity {K m k : ℕ} {Ω : Type*}
    {cProb₁ cProb₂ : ℕ → Ω → ℝ} {c₀ : ℝ} (hc₀_pos : 0 < c₀) (hc₀_le : c₀ ≤ 1)
    (hk : k ≤ K + 1) (ω : Ω)
    (h1 : ∀ j ∈ Finset.Icc (m + 1) k, cProb₁ j ω ∈ Set.Icc c₀ 1)
    (h2 : ∀ j ∈ Finset.Icc (m + 1) k, cProb₂ j ω ∈ Set.Icc c₀ 1) :
    |ipcwWeight cProb₁ m k ω - ipcwWeight cProb₂ m k ω| ≤
      (c₀⁻¹ ^ (K + 1)) ^ 2 * ∑ j ∈ Finset.Icc (m + 1) k, |cProb₁ j ω - cProb₂ j ω| := by
  let P₁ := ∏ j ∈ Finset.Icc (m + 1) k, cProb₁ j ω
  let P₂ := ∏ j ∈ Finset.Icc (m + 1) k, cProb₂ j ω
  have hP₁_pos : 0 < P₁ := lt_of_lt_of_le (pow_pos hc₀_pos _)
    (finset_prod_ge_const_pow hc₀_pos.le fun j hj ↦ (h1 j hj).1)
  have hP₂_pos : 0 < P₂ := lt_of_lt_of_le (pow_pos hc₀_pos _)
    (finset_prod_ge_const_pow hc₀_pos.le fun j hj ↦ (h2 j hj).1)
  have hinv_mul : (P₁ * P₂)⁻¹ ≤ (c₀⁻¹ ^ (K + 1)) ^ 2 := by
    have hinv1 := abs_ipcwWeight_le_of_positivity hc₀_pos hc₀_le hk ω fun j hj ↦ (h1 j hj).1
    have hinv2 := abs_ipcwWeight_le_of_positivity hc₀_pos hc₀_le hk ω fun j hj ↦ (h2 j hj).1
    rw [ipcwWeight_def, abs_of_pos (inv_pos.mpr hP₁_pos)] at hinv1
    rw [ipcwWeight_def, abs_of_pos (inv_pos.mpr hP₂_pos)] at hinv2
    rw [mul_inv]
    exact (mul_le_mul hinv1 hinv2 (inv_nonneg.mpr hP₂_pos.le) (by positivity)).trans_eq (by ring)
  rw [ipcwWeight_def, ipcwWeight_def,
    show (∏ j ∈ Finset.Icc (m + 1) k, cProb₁ j ω)⁻¹ = P₁⁻¹ from rfl,
    show (∏ j ∈ Finset.Icc (m + 1) k, cProb₂ j ω)⁻¹ = P₂⁻¹ from rfl,
    inv_sub_inv hP₁_pos.ne' hP₂_pos.ne', abs_div, abs_of_pos (mul_pos hP₁_pos hP₂_pos),
    div_eq_mul_inv, mul_comm, abs_sub_comm]
  exact mul_le_mul hinv_mul (abs_finset_prod_sub_le_sum_of_mem_Icc
    (fun j hj ↦ ⟨hc₀_pos.le.trans (h1 j hj).1, (h1 j hj).2⟩)
    (fun j hj ↦ ⟨hc₀_pos.le.trans (h2 j hj).1, (h2 j hj).2⟩)) (abs_nonneg _) (sq_nonneg _)

/-- Bounded covariates, bounded/Lipschitz nuisance models, and bounded weights induce a
`ProbabilityTheory.IsLipschitzCriterionFamily` on every coordinate of `estFnGStarModel` on `Θ`. -/
theorem isLipschitzCriterionFamily_estFnGStarModel_of_bounded {K p : ℕ} {Ω Cov P : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Cov] [PseudoMetricSpace P]
    (sys : CoarseSNMMProcess K Ω Cov) (Θ : Set P)
    (γ : P → EuclideanSpace ℝ (Fin p) → ∀ m : ℕ, ℕ → (Fin (m + 1) → Cov) → ℝ)
    (pMod : P → ∀ m : ℕ, (Fin (m + 1) → Cov) → ℝ)
    (eMod : P → ∀ m : ℕ, ℕ → (Fin (m + 1) → Cov) → ℝ)
    (q : P → ∀ m : ℕ, ℕ → (Fin (m + 1) → Cov) → EuclideanSpace ℝ (Fin p))
    (ψOf : P → EuclideanSpace ℝ (Fin p)) {C_H C_p C_e C_q L_H L_p L_e L_q : Ω → ℝ}
    (hC_nn : ∀ ω, 0 ≤ C_H ω ∧ 0 ≤ C_p ω ∧ 0 ≤ C_e ω ∧ 0 ≤ C_q ω)
    (hL_nn : ∀ ω, 0 ≤ L_H ω ∧ 0 ≤ L_p ω ∧ 0 ≤ L_e ω ∧ 0 ≤ L_q ω)
    (hH_bd : ∀ ω, ∀ η ∈ Θ, ∀ k ≤ K + 1, |mimickingHParam sys (γ η) (ψOf η) k ω| ≤ C_H ω)
    (hp_bd : ∀ ω, ∀ η ∈ Θ, ∀ m ≤ K, |boolInd (sys.A m ω) - pMod η m (sys.histL m ω)| ≤ C_p ω)
    (he_bd : ∀ ω, ∀ η ∈ Θ, ∀ m ≤ K, ∀ k ≤ K + 1, |eMod η m k (sys.histL m ω)| ≤ C_e ω)
    (hq_bd : ∀ ω, ∀ η ∈ Θ, ∀ m ≤ K, ∀ k ≤ K + 1, ‖q η m k (sys.histL m ω)‖ ≤ C_q ω)
    (hH_lip : ∀ ω, ∀ η₁ ∈ Θ, ∀ η₂ ∈ Θ, ∀ k ≤ K + 1,
      |mimickingHParam sys (γ η₁) (ψOf η₁) k ω - mimickingHParam sys (γ η₂) (ψOf η₂) k ω| ≤
        L_H ω * dist η₁ η₂)
    (hp_lip : ∀ ω, ∀ η₁ ∈ Θ, ∀ η₂ ∈ Θ, ∀ m ≤ K,
      |pMod η₁ m (sys.histL m ω) - pMod η₂ m (sys.histL m ω)| ≤ L_p ω * dist η₁ η₂)
    (he_lip : ∀ ω, ∀ η₁ ∈ Θ, ∀ η₂ ∈ Θ, ∀ m ≤ K, ∀ k ≤ K + 1,
      |eMod η₁ m k (sys.histL m ω) - eMod η₂ m k (sys.histL m ω)| ≤ L_e ω * dist η₁ η₂)
    (hq_lip : ∀ ω, ∀ η₁ ∈ Θ, ∀ η₂ ∈ Θ, ∀ m ≤ K, ∀ k ≤ K + 1,
      ‖q η₁ m k (sys.histL m ω) - q η₂ m k (sys.histL m ω)‖ ≤ L_q ω * dist η₁ η₂) :
    let env : Ω → ℝ := fun ω ↦ ((K + 1 : ℝ) ^ 2) *
      (((L_H ω + L_e ω) * C_p ω + (C_H ω + C_e ω) * L_p ω) * C_q ω +
        (C_H ω + C_e ω) * C_p ω * L_q ω)
    (∀ ω, ∀ η₁ ∈ Θ, ∀ η₂ ∈ Θ,
      ‖estFnGStarModel sys (γ η₁) (pMod η₁) (eMod η₁) (q η₁) (ψOf η₁) ω -
        estFnGStarModel sys (γ η₂) (pMod η₂) (eMod η₂) (q η₂) (ψOf η₂) ω‖ ≤
        env ω * dist η₁ η₂) ∧
      ∀ a : Fin p, IsLipschitzCriterionFamily Θ
        (fun ω η ↦ estFnGStarModel sys (γ η) (pMod η) (eMod η) (q η) (ψOf η) ω a) env := by
  classical
  intro env
  have henv_nn : ∀ ω, 0 ≤ env ω := fun ω ↦ by
    obtain ⟨_, _, _, _⟩ := hC_nn ω; obtain ⟨_, _, _, _⟩ := hL_nn ω; dsimp [env]; positivity
  have hnorm : ∀ ω, ∀ η₁ ∈ Θ, ∀ η₂ ∈ Θ,
      ‖estFnGStarModel sys (γ η₁) (pMod η₁) (eMod η₁) (q η₁) (ψOf η₁) ω -
        estFnGStarModel sys (γ η₂) (pMod η₂) (eMod η₂) (q η₂) (ψOf η₂) ω‖ ≤
        env ω * dist η₁ η₂ := by
    intro ω η₁ h₁ η₂ h₂
    obtain ⟨hcH, hcp, hce, hcq⟩ := hC_nn ω; obtain ⟨hlH, hlp, hle, hlq⟩ := hL_nn ω
    let Rω := ((L_H ω + L_e ω) * C_p ω + (C_H ω + C_e ω) * L_p ω) * C_q ω +
      (C_H ω + C_e ω) * C_p ω * L_q ω
    let term (η : P) (m k : ℕ) : EuclideanSpace ℝ (Fin p) :=
      (if ω ∈ sys.overlineAZero m then
        (mimickingHParam sys (γ η) (ψOf η) k ω - eMod η m k (sys.histL m ω)) *
          (boolInd (sys.A m ω) - pMod η m (sys.histL m ω)) else 0) • q η m k (sys.histL m ω)
    have hm_bound (m : ℕ) (hm : m ∈ Finset.range (K + 1)) :
        ‖∑ k ∈ Finset.Icc (m + 1) (K + 1), term η₁ m k -
          ∑ k ∈ Finset.Icc (m + 1) (K + 1), term η₂ m k‖ ≤ (K + 1 : ℝ) * Rω * dist η₁ η₂ := by
      have hmK : m ≤ K := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
      rw [← Finset.sum_sub_distrib]
      have hk_bound (k : ℕ) (hk : k ∈ Finset.Icc (m + 1) (K + 1)) :
          ‖term η₁ m k - term η₂ m k‖ ≤ Rω * dist η₁ η₂ := by
        have hkK : k ≤ K + 1 := (Finset.mem_Icc.mp hk).2; dsimp only [term]
        by_cases hmem : ω ∈ sys.overlineAZero m
        · simp only [hmem, ↓reduceIte]
          let a₁ := mimickingHParam sys (γ η₁) (ψOf η₁) k ω - eMod η₁ m k (sys.histL m ω)
          let a₂ := mimickingHParam sys (γ η₂) (ψOf η₂) k ω - eMod η₂ m k (sys.histL m ω)
          let b₁ := boolInd (sys.A m ω) - pMod η₁ m (sys.histL m ω)
          let b₂ := boolInd (sys.A m ω) - pMod η₂ m (sys.histL m ω)
          have ha₁ : |a₁| ≤ C_H ω + C_e ω :=
            (abs_sub _ _).trans (add_le_add (hH_bd ω η₁ h₁ k hkK) (he_bd ω η₁ h₁ m hmK k hkK))
          have ha₂ : |a₂| ≤ C_H ω + C_e ω :=
            (abs_sub _ _).trans (add_le_add (hH_bd ω η₂ h₂ k hkK) (he_bd ω η₂ h₂ m hmK k hkK))
          have ha_diff : |a₁ - a₂| ≤ (L_H ω + L_e ω) * dist η₁ η₂ := by
            rw [show a₁ - a₂ = (mimickingHParam sys (γ η₁) (ψOf η₁) k ω -
              mimickingHParam sys (γ η₂) (ψOf η₂) k ω) -
              (eMod η₁ m k (sys.histL m ω) - eMod η₂ m k (sys.histL m ω)) by
                dsimp [a₁, a₂]; ring, add_mul]
            exact (abs_sub _ _).trans
              (add_le_add (hH_lip ω η₁ h₁ η₂ h₂ k hkK) (he_lip ω η₁ h₁ η₂ h₂ m hmK k hkK))
          have hb_diff : |b₁ - b₂| ≤ L_p ω * dist η₁ η₂ := by
            rw [show b₁ - b₂ = -(pMod η₁ m (sys.histL m ω) - pMod η₂ m (sys.histL m ω)) by
              dsimp [b₁, b₂]; ring, abs_neg]
            exact hp_lip ω η₁ h₁ η₂ h₂ m hmK
          have hscalar : |a₁ * b₁ - a₂ * b₂| ≤
              ((L_H ω + L_e ω) * C_p ω + (C_H ω + C_e ω) * L_p ω) * dist η₁ η₂ := by
            rw [show a₁ * b₁ - a₂ * b₂ = (a₁ - a₂) * b₂ + a₁ * (b₁ - b₂) by ring]
            have htri :=
              (abs_add_le ((a₁ - a₂) * b₂) (a₁ * (b₁ - b₂))).trans (by rw [abs_mul, abs_mul])
            linarith [mul_le_mul ha_diff (hp_bd ω η₂ h₂ m hmK) (abs_nonneg _) (by positivity),
              mul_le_mul ha₁ hb_diff (abs_nonneg _) (by positivity)]
          let q₁ := q η₁ m k (sys.histL m ω)
          let q₂ := q η₂ m k (sys.histL m ω)
          change ‖(a₁ * b₁) • q₁ - (a₂ * b₂) • q₂‖ ≤ _
          rw [show (a₁ * b₁) • q₁ - (a₂ * b₂) • q₂ =
            (a₁ * b₁ - a₂ * b₂) • q₁ + (a₂ * b₂) • (q₁ - q₂) by rw [smul_sub, sub_smul]; abel]
          have hprod2 : |a₂ * b₂| ≤ (C_H ω + C_e ω) * C_p ω := by
            rw [abs_mul]; exact mul_le_mul ha₂ (hp_bd ω η₂ h₂ m hmK) (abs_nonneg _) (by positivity)
          have htri := (norm_add_le ((a₁ * b₁ - a₂ * b₂) • q₁) ((a₂ * b₂) • (q₁ - q₂))).trans
            (by rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs])
          dsimp [Rω, q₁, q₂] at htri ⊢
          linarith [
            mul_le_mul hscalar (hq_bd ω η₁ h₁ m hmK k hkK) (norm_nonneg _) (by positivity),
            mul_le_mul hprod2 (hq_lip ω η₁ h₁ η₂ h₂ m hmK k hkK) (norm_nonneg _) (by positivity)]
        · simp only [hmem, ↓reduceIte, zero_smul, sub_self, norm_zero]; positivity
      have hc : ((Finset.Icc (m + 1) (K + 1)).card : ℝ) ≤ K + 1 := by
        exact_mod_cast (by rw [Nat.card_Icc]; omega : (Finset.Icc (m + 1) (K + 1)).card ≤ K + 1)
      refine (norm_sum_le _ _).trans ((Finset.sum_le_sum hk_bound).trans ?_)
      rw [Finset.sum_const, nsmul_eq_mul]
      exact (mul_le_mul_of_nonneg_right hc (by positivity)).trans_eq (by ring)
    rw [estFnGStarModel_def, estFnGStarModel_def, ← Finset.sum_sub_distrib]
    change ‖∑ m ∈ Finset.range (K + 1), (∑ k ∈ Finset.Icc (m + 1) (K + 1), term η₁ m k -
      ∑ k ∈ Finset.Icc (m + 1) (K + 1), term η₂ m k)‖ ≤ env ω * dist η₁ η₂
    refine (norm_sum_le _ _).trans ((Finset.sum_le_sum hm_bound).trans ?_)
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    dsimp [env, Rω]; push_cast; ring_nf; rfl
  exact ⟨hnorm, fun a ↦ (isLipschitzCriterionFamily_iff).mpr ⟨henv_nn, fun ω η₁ h₁ η₂ h₂ ↦
    (abs_coord_le_norm _ _ a).trans (hnorm ω η₁ h₁ η₂ h₂)⟩⟩

/-- Coordinate projection map extracting the first `p` coordinates from a stacked parameter
vector in `EuclideanSpace ℝ (Fin (p + m))`. -/
def projLeftMatrix (p m : ℕ) : Matrix (Fin p) (Fin (p + m)) ℝ :=
  Matrix.of fun i j ↦ if Fin.castAdd m i = j then 1 else 0

/-- Action of `projLeftMatrix p m` on `EuclideanSpace ℝ (Fin (p + m))` extracts the first `p`
coordinates via `Fin.castAdd m`. -/
lemma projLeftMatrix_mulVec (p m : ℕ) (x : EuclideanSpace ℝ (Fin (p + m))) (i : Fin p) :
    (projLeftMatrix p m).mulVec x.ofLp i = x (Fin.castAdd m i) := by
  simp [projLeftMatrix, Matrix.mulVec, dotProduct]

/-- Stacked estimating-equation Huber sandwich normality and marginal projection onto the target
parameter `ψ` (covering `(G^*, \tilde{G}, J, U)` jointly). -/
theorem stackedCoarseSNMM_huber_sandwich_and_projection {Ω E : Type*} [MeasurableSpace Ω]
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
    {η_hat : ℕ → Ω → EuclideanSpace ℝ (Fin (p + m))} (hΘ : IsCompact Θ) (hη₀ : η₀ ∈ Θ)
    (hB_sub : Metric.closedBall η₀ δ₀ ⊆ Θ) (hη_mem : ∀ n ω, η_hat n ω ∈ Θ)
    (hη_meas : ∀ n, AEMeasurable (η_hat n) μ) (hindep : iIndepFun X μ)
    (hident : ∀ k, IdentDistrib (X k) (X 0) μ μ) (henv_nonneg : ∀ e, 0 ≤ env e)
    (henvD_nonneg : ∀ e, 0 ≤ envD e)
    (hΦ_lip : ∀ e, ∀ η₁ ∈ Θ, ∀ η₂ ∈ Θ,
      ‖toLp 2 (Fin.append (GStar e η₁).ofLp (nuisanceScore e η₁).ofLp) -
        toLp 2 (Fin.append (GStar e η₂).ofLp (nuisanceScore e η₂).ofLp)‖ ≤ env e * dist η₁ η₂)
    (hΦ_meas : ∀ η ∈ Θ, Measurable (fun e ↦
      toLp 2 (Fin.append (GStar e η).ofLp (nuisanceScore e η).ofLp)))
    (henv_meas : Measurable env)
    (hΦ_int : ∀ η ∈ Θ, Integrable (fun ω ↦
      toLp 2 (Fin.append (GStar (X 0 ω) η).ofLp (nuisanceScore (X 0 ω) η).ofLp)) μ)
    (henv_int : Integrable (fun ω ↦ env (X 0 ω)) μ)
    (hΦ_Lp : MemLp (fun ω ↦
      toLp 2 (Fin.append (GStar (X 0 ω) η₀).ofLp (nuisanceScore (X 0 ω) η₀).ofLp)) 2 μ)
    (hdiff_Φ : ∀ e, ∀ η ∈ Metric.closedBall η₀ δ₀,
      HasFDerivAt (fun η' ↦ toLp 2 (Fin.append (GStar e η').ofLp (nuisanceScore e η').ofLp))
        (DΦ e η) η)
    (hdiff_Ψ : ∀ η ∈ Metric.closedBall η₀ δ₀, HasFDerivAt Ψ (DΨ η) η)
    (hDΦ_lip : ∀ e, ∀ η₁ ∈ Metric.closedBall η₀ δ₀, ∀ η₂ ∈ Metric.closedBall η₀ δ₀,
      ‖DΦ e η₁ - DΦ e η₂‖ ≤ envD e * dist η₁ η₂)
    (hDΨ_cont : ContinuousOn DΨ (Metric.closedBall η₀ δ₀))
    (hDΦ_meas : ∀ η ∈ Metric.closedBall η₀ δ₀, Measurable (fun e ↦ DΦ e η))
    (henvD_meas : Measurable envD)
    (hDΦ_int : ∀ η ∈ Metric.closedBall η₀ δ₀, Integrable (fun ω ↦ DΦ (X 0 ω) η) μ)
    (henvD_int : Integrable (fun ω ↦ envD (X 0 ω)) μ)
    (hΨ_eq : ∀ η ∈ Θ, Ψ η = ∫ ω',
      toLp 2 (Fin.append (GStar (X 0 ω') η).ofLp (nuisanceScore (X 0 ω') η).ofLp) ∂μ)
    (hDΨ_eq : ∀ η ∈ Metric.closedBall η₀ δ₀, DΨ η = ∫ ω', DΦ (X 0 ω') η ∂μ)
    (hid : HasIdentifiableZero (fun η : Θ ↦ Ψ η.1) ⟨η₀, hη₀⟩)
    (hV_unit : IsUnit ((Matrix.toEuclideanCLM (𝕜 := ℝ)).symm (DΨ η₀)).det)
    (hZ_rate : IsApproxZEstimatorAtRate atTop (fun _ ↦ μ) (fun (n : ℕ) ↦ √(n : ℝ))
      (fun n ω (η : Θ) ↦ sampleAvgVec (fun e ↦
        toLp 2 (Fin.append (GStar e η.1).ofLp (nuisanceScore e η.1).ofLp)) X n ω)
      (fun n ω ↦ ⟨η_hat n ω, hη_mem n ω⟩)) :
    let Φ : E → EuclideanSpace ℝ (Fin (p + m)) → EuclideanSpace ℝ (Fin (p + m)) :=
      fun e η ↦ toLp 2 (Fin.append (GStar e η).ofLp (nuisanceScore e η).ofLp)
    let V : Matrix (Fin (p + m)) (Fin (p + m)) ℝ := (Matrix.toEuclideanCLM (𝕜 := ℝ)).symm (DΨ η₀)
    let S : Matrix (Fin (p + m)) (Fin (p + m)) ℝ :=
      TauCeti.covMatrix (μ.map (fun ω ↦ Φ (X 0 ω) η₀))
    let SigmaJoint : Matrix (Fin (p + m)) (Fin (p + m)) ℝ := V⁻¹ * S * V⁻¹.transpose
    let D : Matrix (Fin p) (Fin (p + m)) ℝ := projLeftMatrix p m
    let proj : EuclideanSpace ℝ (Fin (p + m)) → EuclideanSpace ℝ (Fin p) :=
      fun η ↦ toLp 2 (fun i ↦ η (Fin.castAdd m i))
    TendstoInDistribution (fun (n : ℕ) ω ↦ √(n : ℝ) • (η_hat n ω - η₀)) atTop id (fun _ ↦ μ)
        (multivariateGaussian 0 SigmaJoint) ∧
      TendstoInDistribution (fun (n : ℕ) ω ↦ √(n : ℝ) • (proj (η_hat n ω) - proj η₀)) atTop id
        (fun _ ↦ μ) (multivariateGaussian 0 (D * SigmaJoint * D.transpose)) := by
  intro Φ V S SigmaJoint D proj
  have hmain := zEstimator_bahadur_and_huber_sandwich_of_c1_iid hδ₀ hΘ hη₀ hB_sub hη_mem hη_meas
    hindep hident henv_nonneg henvD_nonneg hΦ_lip hΦ_meas henv_meas hΦ_int henv_int hΦ_Lp
    hdiff_Φ hdiff_Ψ hDΦ_lip hDΨ_cont hDΦ_meas henvD_meas hDΦ_int henvD_int hΨ_eq hDΨ_eq
    hid hV_unit hZ_rate
  let L := LinearMap.toContinuousLinearMap D.toEuclideanLin
  have hproj_eq : proj = ⇑L := by ext η i; simp [proj, L, D, projLeftMatrix_mulVec]
  exact ⟨hmain.2.2, tendstoInDistribution_smul_sub_multivariateGaussian_toEuclideanLin
    (posSemidef_mul_mul_transpose (posSemidef_covMatrix_map hΦ_Lp) V⁻¹)
    (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop) hmain.2.2 HasLaw.id
    (fun n ↦ (hproj_eq ▸ L.measurable).comp_aemeasurable (hη_meas n))
    (hproj_eq ▸ L.hasFDerivAt) HasLaw.id⟩

end CoarseSNMMRegularity

end Papers.arxiv_2106_12677

end

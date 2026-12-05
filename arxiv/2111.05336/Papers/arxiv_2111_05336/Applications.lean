module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Caleb Deen Bastian, Grzegorz Rempala,
   Herschel Rabitz, "The Jacobi Theta Distribution", arXiv:2111.05336,
   https://arxiv.org/abs/2111.05336. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Probability.Distributions.Exponential
public import Papers.arxiv_2111_05336.GravityHarmonic
public import Papers.arxiv_2111_05336.ProductMoments
public import Papers.arxiv_2111_05336.ThetaKernel
public import TauCeti.Probability.Distributions.LogNormal.Basic
public import TauCeti.Probability.Distributions.Uniform.Basic

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Probability.Independence.Integration
import Papers.arxiv_2111_05336.RandomMeasure
import TauCeti.Probability.Distributions.Exponential.Basic
import TauCeti.Probability.Moments.LaplaceDeterminacy.Basic
import TauCeti.Probability.Moments.Variance

/-!
# Applications of the Jacobi Theta Distribution

Formalization of Section 5 (``, lines 321–364) of Caleb Deen Bastian,
Grzegorz A. Rempala, and Herschel Rabitz, *"The Jacobi theta distribution"*, `arXiv:2111.05336`,
in Lean 4 under standard Lean axioms.

## Main declarations

- **Infinite inverse-square exponential superposition bridge**:
  `ProbabilityTheory.invSqSuperposition`,
  `ProbabilityTheory.hasLaw_invSqSuperposition_jacobiThetaMeasure`,
  `ProbabilityTheory.integrable_invSqSuperposition_of_hasLaw_expMeasure`,
  `ProbabilityTheory.memLp_two_invSqSuperposition_of_hasLaw_expMeasure`,
  `ProbabilityTheory.integral_invSqSuperposition_of_hasLaw_expMeasure`,
  `ProbabilityTheory.variance_invSqSuperposition_of_hasLaw_expMeasure`,
  `ProbabilityTheory.hasLaw_and_moments_invSqSuperposition_of_rate`,
  `ProbabilityTheory.hasLaw_and_moments_tsum_div_mul_nat_add_one_sq`,
  `ProbabilityTheory.hasLaw_invSqSuperposition_iidExpMeasure`.
- **Section 5.2 (Radio-frequency interference field and log-normal SINR)**:
  `ProbabilityTheory.rfInterferencePower`, `ProbabilityTheory.rfInterferencePower_law_and_moments`,
  `ProbabilityTheory.rfInterferencePower_unnormalized_law_and_moments`,
  `ProbabilityTheory.integral_radialDensity_equispaced`,
  `ProbabilityTheory.integral_radialDensity_linearSpacing`,
  `ProbabilityTheory.alteredGridInterference_reduction_vs_rfInterference`,
  `ProbabilityTheory.sinrLogNormalMu`, `ProbabilityTheory.sinrLogNormalVar`,
  `ProbabilityTheory.sinrRatio`, `ProbabilityTheory.sinrLogNormal_mean_variance_and_snr`,
  `ProbabilityTheory.exists_sinrLogNormal_model`,
  `ProbabilityTheory.sinrLogNormal_mean_variance_ne_pi_pow_four_eight`.
- **Section 5.3 (Economic gravity model)**:
  `ProbabilityTheory.gravityTotalTradeFlow`,
  `ProbabilityTheory.gravityTotalTradeFlow_law_and_moments`,
  `ProbabilityTheory.gravityTotalTradeFlow_canonical_model`.
- **Section 5.4 (Electric field)**:
  `ProbabilityTheory.electricFieldCharge`,
  `ProbabilityTheory.electricFieldCharge_law_and_moments`,
  `ProbabilityTheory.electricFieldCharge_unnormalized_law_and_moments`.

## Source correspondence

Anchored to `csch.tex`, Section 5 (``,
lines 321–364):

- Line 321 (inverse-square superposition principle):
  `ProbabilityTheory.invSqSuperposition`,
  `ProbabilityTheory.hasLaw_invSqSuperposition_jacobiThetaMeasure`,
  `ProbabilityTheory.hasLaw_and_moments_invSqSuperposition_of_rate`.
- Section 5.1 (line 323, Monte Carlo comparison of estimators): pure numerical simulation
  experiment (no analytical theorem stated; the log-normal MLE formulas appear in Section 4.2).
- Section 5.2 (lines 334–358, radio-frequency interference field, planar radial densities, altered
  harmonic grid comparison, and log-normal SINR approximation):
  `ProbabilityTheory.rfInterferencePower`, `ProbabilityTheory.rfInterferencePower_law_and_moments`,
  `ProbabilityTheory.rfInterferencePower_unnormalized_law_and_moments`,
  `ProbabilityTheory.integral_radialDensity_equispaced`,
  `ProbabilityTheory.integral_radialDensity_linearSpacing`,
  `ProbabilityTheory.alteredGridInterference_reduction_vs_rfInterference`,
  `ProbabilityTheory.sinrLogNormal_mean_variance_and_snr`,
  `ProbabilityTheory.exists_sinrLogNormal_model`, and
  `ProbabilityTheory.sinrLogNormal_mean_variance_ne_pi_pow_four_eight`.
- Section 5.3 (line 361, economic gravity model):
  `ProbabilityTheory.gravityTotalTradeFlow`,
  `ProbabilityTheory.gravityTotalTradeFlow_law_and_moments`,
  `ProbabilityTheory.gravityTotalTradeFlow_canonical_model`.
- Section 5.4 (line 363, electric field):
  `ProbabilityTheory.electricFieldCharge`,
  `ProbabilityTheory.electricFieldCharge_law_and_moments`,
  `ProbabilityTheory.electricFieldCharge_unnormalized_law_and_moments`.

## Source discrepancies

- **Line 352 (SINR mean and variance powers of `π`)**: for `P_z ~ Exponential(4 π d² λ z)`
  independent of the moment-matched log-normal interference surrogate `Ĩ ~ LogNormal(μ, σ²)`
  with `μ = log((1/6) √(5/7) π² m)` and `σ² = log(7/5)`, the exact ratio moments are
  `E[P_z / Ĩ] = E[P_z] E[Ĩ⁻¹] = (1 / (4 π d² λ z)) (42 / (5 π² m)) = 21 / (10 π³ d² λ m z)` and
  `Var(P_z / Ĩ) = 3969 / (500 π⁶ d⁴ λ² m² z²)`. Line 352 of `csch.tex` prints `π⁴` and `π⁸` in
  the respective denominators instead of `π³` and `π⁶` (while the resulting signal-to-noise ratio
  `E[Q_z] / √Var(Q_z) = √5 / 3` is unaffected). Both exact formulas and the SNR are formalized in
  `ProbabilityTheory.sinrLogNormal_mean_variance_and_snr`, and the printed `π⁴`/`π⁸` formulas are
  explicitly refuted in `ProbabilityTheory.sinrLogNormal_mean_variance_ne_pi_pow_four_eight`.
- **Lines 334 and 363 (radial spacing factor `d²` in normalized vs. unnormalized weights)**: in
  Sections 5.2 and 5.4, the weights `P_x ~ Exponential(4 π d² λ)` and
  `Q_x ~ Exponential(4 π ε₀ d² λ)` already absorb the `d²` spacing factor into their rate
  parameters, so `∑_{k ≥ 0} P_k / (k + 1)²` and `∑_{k ≥ 0} Q_k / (k + 1)²` have parameter
  `m = 1 / (4 π d² λ)` and `m = 1 / (4 π ε₀ d² λ)` respectively (if unnormalized weights
  `P̃_k ~ Exponential(4 π λ)` or `Q̃_k ~ Exponential(4 π ε₀ λ)` are divided by `(d (k + 1))²`,
  the resulting series has the identical Jacobi theta law).
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal ProbabilityTheory Real Topology

namespace Papers.arxiv_2111_05336

open _root_.Real _root_.ProbabilityTheory

/-! ### 1. Infinite inverse-square exponential superposition bridge -/

namespace ProbabilityTheory

section InverseSquareSuperposition

variable {Ω : Type*}

/-- Infinite inverse-square weighted series `∑' k : ℕ, W k ω / (k + 1) ^ 2`. -/
def invSqSuperposition (W : ℕ → Ω → ℝ) (ω : Ω) : ℝ :=
  ∑' k : ℕ, W k ω / ((k : ℝ) + 1) ^ 2

/-- Defining identity for `ProbabilityTheory.invSqSuperposition`. -/
theorem invSqSuperposition_def (W : ℕ → Ω → ℝ) (ω : Ω) :
    invSqSuperposition W ω = ∑' k : ℕ, W k ω / ((k : ℝ) + 1) ^ 2 := rfl

/-- Evaluation formula for `ProbabilityTheory.invSqSuperposition`. -/
@[simp, grind =]
theorem invSqSuperposition_apply (W : ℕ → Ω → ℝ) (ω : Ω) :
    invSqSuperposition W ω = ∑' k : ℕ, W k ω / ((k : ℝ) + 1) ^ 2 := rfl

/-- Measurability of `invSqSuperposition W` when each `W k` is measurable. -/
@[fun_prop]
theorem measurable_invSqSuperposition [MeasurableSpace Ω] {W : ℕ → Ω → ℝ}
    (hW : ∀ k : ℕ, Measurable (W k)) :
    Measurable (invSqSuperposition W) :=
  Measurable.tsum fun k ↦ (hW k).div_const _

/-- Almost-everywhere measurability of `invSqSuperposition W` when each `W k` is `AEMeasurable`. -/
@[fun_prop]
theorem aemeasurable_invSqSuperposition [MeasurableSpace Ω] {P : Measure Ω} {W : ℕ → Ω → ℝ}
    (hW : ∀ k : ℕ, AEMeasurable (W k) P) :
    AEMeasurable (invSqSuperposition W) P := by
  let W' : ℕ → Ω → ℝ := fun k ↦ (hW k).mk (W k)
  have hae : invSqSuperposition W =ᵐ[P] invSqSuperposition W' := by
    have hall : ∀ᵐ ω ∂P, ∀ k : ℕ, W k ω = W' k ω :=
      ae_all_iff.mpr fun k ↦ (hW k).ae_eq_mk
    filter_upwards [hall] with ω hω
    simp only [invSqSuperposition_apply]
    refine tsum_congr fun k ↦ ?_
    rw [hω k]
  exact (measurable_invSqSuperposition fun k ↦ (hW k).measurable_mk).aemeasurable.congr
    hae.symm

private lemma integrable_and_moments_invSqSuperposition_measurable [MeasurableSpace Ω]
    {P : Measure Ω} {m : ℝ} {W : ℕ → Ω → ℝ} (hm : 0 < m)
    (hW_meas : ∀ k : ℕ, Measurable (W k)) (hind : iIndepFun W P)
    (hW : ∀ k : ℕ, HasLaw (W k) (expMeasure m⁻¹) P) :
    (∀ᵐ ω ∂P, Summable fun k : ℕ ↦ W k ω / ((k : ℝ) + 1) ^ 2) ∧
      Integrable (invSqSuperposition W) P ∧
      MemLp (invSqSuperposition W) 2 P ∧
      ∫ ω, invSqSuperposition W ω ∂P = m * (π ^ 2 / 6) ∧
      Var[invSqSuperposition W; P] = m ^ 2 * (π ^ 4 / 90) := by
  let _ := hind.isProbabilityMeasure
  have hm_inv : 0 < m⁻¹ := inv_pos.mpr hm
  let f : ℕ → ℝ := fun k ↦ 1 / ((k : ℝ) + 1) ^ 2
  have hf_nn : ∀ k : ℕ, 0 ≤ f k := fun _ ↦ by positivity
  have hW0 : ∀ k : ℕ, ∀ᵐ ω ∂P, 0 ≤ W k ω := fun k ↦ by
    filter_upwards [TauCeti.Probability.ae_pos_of_hasLaw_expMeasure (hW k)] with _ hpos
    exact hpos.le
  have hW_int : ∀ k : ℕ, Integrable (W k) P := fun k ↦
    (hW k).integrable
      ((TauCeti.Probability.integrable_pow_expMeasure hm_inv 1).congr (ae_of_all _ pow_one))
  have hW_mean : ∀ k : ℕ, ∫ ω, W k ω ∂P = m := fun k ↦ by
    rw [(hW k).integral_eq, TauCeti.Probability.integral_id_expMeasure hm_inv, inv_inv]
  have hW_norm_int : ∀ k : ℕ, ∫ ω, ‖W k ω‖ ∂P = m := by
    intro k
    have heq : (fun ω ↦ ‖W k ω‖) =ᵐ[P] W k := by
      filter_upwards [hW0 k] with ω hω
      exact Real.norm_of_nonneg hω
    rw [integral_congr_ae heq, hW_mean k]
  have hs1 : Summable fun k : ℕ ↦ (∫ ω, ‖W k ω‖ ∂P) * |f k| := by
    refine (Real.hasSum_one_div_nat_add_one_sq.summable.mul_left m).congr fun k ↦ ?_
    rw [hW_norm_int k, abs_of_nonneg (hf_nn k)]
  have hW2 : ∀ k : ℕ, MemLp (W k) 2 P := fun k ↦
    (hW k).memLp (TauCeti.Probability.memLp_id_expMeasure hm_inv)
  have hW_var : ∀ k : ℕ, Var[W k; P] = m ^ 2 := by
    intro k
    rw [(hW k).variance_eq, TauCeti.Probability.variance_id_expMeasure hm_inv, inv_pow, inv_inv]
  have hs2 : Summable fun k : ℕ ↦ Var[W k; P] * f k ^ 2 := by
    refine (Real.hasSum_one_div_nat_add_one_pow_four.summable.mul_left (m ^ 2)).congr fun k ↦ ?_
    rw [hW_var k]
    dsimp [f]
    field_simp
  have h1 := iIndepFun.integrable_tsum_fixedAtomRandomMeasure id hW_meas hind hW_int f hs1
  have hmean := iIndepFun.integral_tsum_fixedAtomRandomMeasure id hW_meas hind hW_int f hs1
  have hmem2 := iIndepFun.memLp_two_tsum_fixedAtomRandomMeasure id hW_meas hind hW2 f hs1 hs2
  have hvar := iIndepFun.variance_tsum_fixedAtomRandomMeasure id hW_meas hind hW2 f hs1 hs2
  have hfun_eq : (fun ω ↦ ∑' k : ℕ, W k ω * f (id k)) = invSqSuperposition W := by
    funext ω
    simp only [invSqSuperposition_apply, f, id_eq, mul_one_div]
  rw [hfun_eq] at h1 hmean hmem2 hvar
  have h1_sum : ∀ᵐ ω ∂P, Summable fun k : ℕ ↦ W k ω / ((k : ℝ) + 1) ^ 2 := by
    filter_upwards [h1.1] with ω hω
    simpa only [f, id_eq, mul_one_div] using hω
  refine ⟨h1_sum, h1.2, hmem2, ?_, ?_⟩
  · rw [hmean]
    simp_rw [hW_mean, f]
    rw [tsum_mul_left]
    change m * ∑' k : ℕ, 1 / ((k : ℝ) + 1) ^ 2 = m * (π ^ 2 / 6)
    rw [Real.tsum_one_div_nat_add_one_sq]
  · rw [hvar]
    have hsq : (fun k : ℕ ↦ Var[W k; P] * f (id k) ^ 2) =
        fun k : ℕ ↦ m ^ 2 * (1 / ((k : ℝ) + 1) ^ 4) := by
      funext k
      rw [hW_var k]
      dsimp [f]
      field_simp
    rw [hsq, tsum_mul_left, Real.tsum_one_div_nat_add_one_pow_four]

private lemma hasLaw_invSqSuperposition_measurable [MeasurableSpace Ω] {P : Measure Ω}
    {m : ℝ} {W : ℕ → Ω → ℝ} (hm : 0 < m)
    (hW_meas : ∀ k : ℕ, Measurable (W k)) (hind : iIndepFun W P)
    (hW : ∀ k : ℕ, HasLaw (W k) (expMeasure m⁻¹) P) :
    HasLaw (invSqSuperposition W) (jacobiThetaMeasure m) P := by
  let _ := hind.isProbabilityMeasure
  let _ : IsProbabilityMeasure (jacobiThetaMeasure m) := isProbabilityMeasure_jacobiThetaMeasure hm
  have hm_inv : 0 < m⁻¹ := inv_pos.mpr hm
  have hS_meas : Measurable (invSqSuperposition W) := measurable_invSqSuperposition hW_meas
  have hW0 : ∀ k : ℕ, ∀ᵐ ω ∂P, 0 ≤ W k ω := fun k ↦ by
    filter_upwards [TauCeti.Probability.ae_pos_of_hasLaw_expMeasure (hW k)] with _ hpos
    exact hpos.le
  have hS0 : ∀ᵐ ω ∂P, 0 ≤ invSqSuperposition W ω := by
    filter_upwards [ae_all_iff.mpr hW0] with ω hω
    exact tsum_nonneg fun k ↦ div_nonneg (hω k) (sq_nonneg _)
  have hs_ae : ∀ᵐ ω ∂P, Summable fun k : ℕ ↦ W k ω / ((k : ℝ) + 1) ^ 2 :=
    (integrable_and_moments_invSqSuperposition_measurable hm hW_meas hind hW).1
  let μ : Measure ℝ≥0 := (P.map (invSqSuperposition W)).map Real.toNNReal
  let ν : Measure ℝ≥0 := (jacobiThetaMeasure m).map Real.toNNReal
  have hμν : μ = ν := by
    refine TauCeti.Measure.ext_of_forall_integral_exp_neg_mul_eq fun α hα ↦ ?_
    have hexp_meas : AEStronglyMeasurable (fun y : ℝ≥0 ↦ Real.exp (-α * (y : ℝ))) μ :=
      (Real.continuous_exp.measurable.comp
        (measurable_const.mul measurable_coe_nnreal_real)).aestronglyMeasurable
    have hexp_meas2 : AEStronglyMeasurable (fun y : ℝ≥0 ↦ Real.exp (-α * (y : ℝ))) ν :=
      (Real.continuous_exp.measurable.comp
        (measurable_const.mul measurable_coe_nnreal_real)).aestronglyMeasurable
    have hcomp_meas : AEStronglyMeasurable (fun x : ℝ ↦ Real.exp (-α * (x.toNNReal : ℝ)))
        (P.map (invSqSuperposition W)) :=
      (Real.continuous_exp.measurable.comp
        (measurable_const.mul (measurable_coe_nnreal_real.comp
          measurable_real_toNNReal))).aestronglyMeasurable
    have hμ_int :
        ∫ y : ℝ≥0, Real.exp (-α * (y : ℝ)) ∂μ =
          ∫ ω : Ω, Real.exp (-α * invSqSuperposition W ω) ∂P := by
      dsimp [μ]
      rw [integral_map measurable_real_toNNReal.aemeasurable hexp_meas,
        integral_map hS_meas.aemeasurable hcomp_meas]
      refine integral_congr_ae ?_
      filter_upwards [hS0] with ω hω
      rw [Real.coe_toNNReal _ hω, invSqSuperposition_apply]
    have hν_int :
        ∫ y : ℝ≥0, Real.exp (-α * (y : ℝ)) ∂ν =
          ∫ x : ℝ, Real.exp (-α * x) ∂jacobiThetaMeasure m := by
      dsimp [ν]
      rw [integral_map measurable_real_toNNReal.aemeasurable hexp_meas2]
      refine integral_congr_ae ?_
      filter_upwards [ae_pos_jacobiThetaMeasure hm] with x hx
      simp only [Real.coe_toNNReal _ hx.le]
    rw [hμ_int, hν_int]
    rcases eq_or_lt_of_le hα with rfl | hα_pos
    · simp
    · rw [integral_exp_neg_mul_jacobiThetaMeasure hm hα_pos]
      let f : ℕ → ℝ := fun k ↦ α / ((k : ℝ) + 1) ^ 2
      have hf_meas : Measurable f := Measurable.of_discrete
      have hf0 : ∀ k : ℕ, 0 ≤ f k := fun _ ↦ by positivity
      have hs_f : ∀ᵐ ω ∂P, Summable fun k : ℕ ↦ W k ω * f k := by
        filter_upwards [hs_ae] with ω hω
        have heq : (fun k : ℕ ↦ W k ω * f k) = fun k ↦ α * (W k ω / ((k : ℝ) + 1) ^ 2) := by
          funext k
          dsimp [f]
          ring
        rw [heq]
        exact hω.mul_left α
      have harg_eq :
          (fun ω ↦ Real.exp (-α * invSqSuperposition W ω)) =
            fun ω ↦ Real.exp (-(∑' k : ℕ, W k ω * f (id k))) := by
        funext ω
        have hsum_eq : (∑' k : ℕ, W k ω * f (id k)) = α * invSqSuperposition W ω := by
          have hpt :
              (fun k : ℕ ↦ W k ω * f (id k)) = fun k ↦ α * (W k ω / ((k : ℝ) + 1) ^ 2) := by
            funext k
            dsimp [f]
            ring
          rw [hpt, tsum_mul_left, invSqSuperposition_apply]
        rw [hsum_eq, neg_mul]
      rw [harg_eq,
        iIndepFun.integral_exp_neg_tsum_fixedAtomRandomMeasure id hW_meas hind hW0 hf_meas hf0 hs_f]
      have hfac (k : ℕ) :
          ∫ ω, Real.exp (-f (id k) * W k ω) ∂P = (1 + α * m / ((k : ℝ) + 1) ^ 2)⁻¹ := by
        have hcomp :
            ∫ ω, Real.exp (-f (id k) * W k ω) ∂P =
              ∫ x : ℝ, Real.exp (-f (id k) * x) ∂expMeasure m⁻¹ := by
          change ∫ ω, ((fun x : ℝ ↦ Real.exp (-f (id k) * x)) ∘ W k) ω ∂P = _
          exact (hW k).integral_comp
            (Real.continuous_exp.comp (continuous_const.mul continuous_id)).aestronglyMeasurable
        have hfk_pos : 0 < f (id k) := by dsimp [f]; positivity
        rw [hcomp, show (∫ x : ℝ, Real.exp (-f (id k) * x) ∂expMeasure m⁻¹) =
              mgf id (expMeasure m⁻¹) (-f (id k)) from rfl,
          TauCeti.Probability.mgf_id_expMeasure hm_inv (by linarith)]
        dsimp [f]
        have hm_ne : m ≠ 0 := hm.ne'
        have hk_ne : ((k : ℝ) + 1) ^ 2 ≠ 0 := by positivity
        have hden_ne : ((k : ℝ) + 1) ^ 2 + m * α ≠ 0 := by positivity
        field_simp [hm_ne, hk_ne, hden_ne]
        ring
      simp_rw [hfac]
      exact Real.tprod_inv_one_add_mul_div_nat_add_one_sq hα_pos hm
  have hmap_back (ρ : Measure ℝ) (hρ : ∀ᵐ x ∂ρ, 0 ≤ x) :
      (ρ.map Real.toNNReal).map ((↑) : ℝ≥0 → ℝ) = ρ := by
    rw [Measure.map_map measurable_coe_nnreal_real measurable_real_toNNReal]
    have hae : (NNReal.toReal ∘ Real.toNNReal) =ᵐ[ρ] id := by
      filter_upwards [hρ] with x hx
      exact Real.coe_toNNReal x hx
    rw [Measure.map_congr hae, Measure.map_id]
  have hmapS : ∀ᵐ x ∂(P.map (invSqSuperposition W)), 0 ≤ x :=
    (ae_map_iff hS_meas.aemeasurable measurableSet_Ici).mpr hS0
  have hmapJ : ∀ᵐ x ∂jacobiThetaMeasure m, 0 ≤ x := by
    filter_upwards [ae_pos_jacobiThetaMeasure hm] with _ hx
    exact hx.le
  refine ⟨hS_meas.aemeasurable, ?_⟩
  rw [← hmap_back (P.map (invSqSuperposition W)) hmapS,
    ← hmap_back (jacobiThetaMeasure m) hmapJ]
  exact congrArg (Measure.map ((↑) : ℝ≥0 → ℝ)) hμν

private lemma invSqSuperposition_ae_eq_mk [MeasurableSpace Ω] {P : Measure Ω}
    {m : ℝ} {W : ℕ → Ω → ℝ} (hW : ∀ k : ℕ, HasLaw (W k) (expMeasure m⁻¹) P) :
    invSqSuperposition W =ᵐ[P] invSqSuperposition fun k ↦ (hW k).aemeasurable.mk (W k) := by
  have hall : ∀ᵐ ω ∂P, ∀ k : ℕ, W k ω = (hW k).aemeasurable.mk (W k) ω :=
    ae_all_iff.mpr fun k ↦ (hW k).aemeasurable.ae_eq_mk
  filter_upwards [hall] with ω hω
  simp only [invSqSuperposition_apply]
  refine tsum_congr fun k ↦ ?_
  rw [hω k]

/-- **Infinite inverse-square exponential superposition theorem**: if `{W_k : k : ℕ}` are mutually
independent random variables with common law `expMeasure m⁻¹` (`0 < m`), then
`∑' k : ℕ, W k ω / (k + 1) ^ 2` has law `jacobiThetaMeasure m`. -/
theorem hasLaw_invSqSuperposition_jacobiThetaMeasure [MeasurableSpace Ω] {P : Measure Ω}
    {m : ℝ} {W : ℕ → Ω → ℝ} (hm : 0 < m)
    (hind : iIndepFun W P) (hW : ∀ k : ℕ, HasLaw (W k) (expMeasure m⁻¹) P) :
    HasLaw (invSqSuperposition W) (jacobiThetaMeasure m) P := by
  let W' : ℕ → Ω → ℝ := fun k ↦ (hW k).aemeasurable.mk (W k)
  have hW'_meas : ∀ k : ℕ, Measurable (W' k) := fun k ↦ (hW k).aemeasurable.measurable_mk
  have hW'_ae : ∀ k : ℕ, W k =ᵐ[P] W' k := fun k ↦ (hW k).aemeasurable.ae_eq_mk
  exact (hasLaw_invSqSuperposition_measurable hm hW'_meas (hind.congr hW'_ae)
    fun k ↦ (hW k).congr (hW'_ae k).symm).congr (invSqSuperposition_ae_eq_mk hW)

/-- Integrability of `invSqSuperposition W` when `{W_k}` are independent `expMeasure m⁻¹` random
variables (`0 < m`). -/
theorem integrable_invSqSuperposition_of_hasLaw_expMeasure [MeasurableSpace Ω] {P : Measure Ω}
    {m : ℝ} {W : ℕ → Ω → ℝ} (hm : 0 < m)
    (hind : iIndepFun W P) (hW : ∀ k : ℕ, HasLaw (W k) (expMeasure m⁻¹) P) :
    Integrable (invSqSuperposition W) P := by
  let W' : ℕ → Ω → ℝ := fun k ↦ (hW k).aemeasurable.mk (W k)
  have hW'_meas : ∀ k : ℕ, Measurable (W' k) := fun k ↦ (hW k).aemeasurable.measurable_mk
  have hW'_ae : ∀ k : ℕ, W k =ᵐ[P] W' k := fun k ↦ (hW k).aemeasurable.ae_eq_mk
  exact (integrable_and_moments_invSqSuperposition_measurable hm hW'_meas (hind.congr hW'_ae)
    fun k ↦ (hW k).congr (hW'_ae k).symm).2.1.congr (invSqSuperposition_ae_eq_mk hW).symm

/-- Square-integrability (`MemLp _ 2`) of `invSqSuperposition W` when `{W_k}` are independent
`expMeasure m⁻¹` random variables (`0 < m`). -/
theorem memLp_two_invSqSuperposition_of_hasLaw_expMeasure [MeasurableSpace Ω] {P : Measure Ω}
    {m : ℝ} {W : ℕ → Ω → ℝ} (hm : 0 < m)
    (hind : iIndepFun W P) (hW : ∀ k : ℕ, HasLaw (W k) (expMeasure m⁻¹) P) :
    MemLp (invSqSuperposition W) 2 P := by
  let W' : ℕ → Ω → ℝ := fun k ↦ (hW k).aemeasurable.mk (W k)
  have hW'_meas : ∀ k : ℕ, Measurable (W' k) := fun k ↦ (hW k).aemeasurable.measurable_mk
  have hW'_ae : ∀ k : ℕ, W k =ᵐ[P] W' k := fun k ↦ (hW k).aemeasurable.ae_eq_mk
  exact (integrable_and_moments_invSqSuperposition_measurable hm hW'_meas (hind.congr hW'_ae)
    fun k ↦ (hW k).congr (hW'_ae k).symm).2.2.1.ae_eq (invSqSuperposition_ae_eq_mk hW).symm

/-- Mean `m * π^2 / 6` of `invSqSuperposition W` when `{W_k}` are independent `expMeasure m⁻¹`
random variables (`0 < m`). -/
theorem integral_invSqSuperposition_of_hasLaw_expMeasure [MeasurableSpace Ω] {P : Measure Ω}
    {m : ℝ} {W : ℕ → Ω → ℝ} (hm : 0 < m)
    (hind : iIndepFun W P) (hW : ∀ k : ℕ, HasLaw (W k) (expMeasure m⁻¹) P) :
    ∫ ω, invSqSuperposition W ω ∂P = m * (π ^ 2 / 6) := by
  let W' : ℕ → Ω → ℝ := fun k ↦ (hW k).aemeasurable.mk (W k)
  have hW'_meas : ∀ k : ℕ, Measurable (W' k) := fun k ↦ (hW k).aemeasurable.measurable_mk
  have hW'_ae : ∀ k : ℕ, W k =ᵐ[P] W' k := fun k ↦ (hW k).aemeasurable.ae_eq_mk
  rw [integral_congr_ae (invSqSuperposition_ae_eq_mk hW)]
  exact (integrable_and_moments_invSqSuperposition_measurable hm hW'_meas (hind.congr hW'_ae)
    fun k ↦ (hW k).congr (hW'_ae k).symm).2.2.2.1

/-- Variance `m^2 * π^4 / 90` of `invSqSuperposition W` when `{W_k}` are independent
`expMeasure m⁻¹` random variables (`0 < m`). -/
theorem variance_invSqSuperposition_of_hasLaw_expMeasure [MeasurableSpace Ω] {P : Measure Ω}
    {m : ℝ} {W : ℕ → Ω → ℝ} (hm : 0 < m)
    (hind : iIndepFun W P) (hW : ∀ k : ℕ, HasLaw (W k) (expMeasure m⁻¹) P) :
    Var[invSqSuperposition W; P] = m ^ 2 * (π ^ 4 / 90) := by
  let W' : ℕ → Ω → ℝ := fun k ↦ (hW k).aemeasurable.mk (W k)
  have hW'_meas : ∀ k : ℕ, Measurable (W' k) := fun k ↦ (hW k).aemeasurable.measurable_mk
  have hW'_ae : ∀ k : ℕ, W k =ᵐ[P] W' k := fun k ↦ (hW k).aemeasurable.ae_eq_mk
  rw [variance_congr (invSqSuperposition_ae_eq_mk hW)]
  exact (integrable_and_moments_invSqSuperposition_measurable hm hW'_meas (hind.congr hW'_ae)
    fun k ↦ (hW k).congr (hW'_ae k).symm).2.2.2.2

/-- Rate-parameterized inverse-square superposition: for `0 < r` and i.i.d. `X_k ~ expMeasure r`,
`∑' k : ℕ, X k ω / (k + 1) ^ 2` has law `jacobiThetaMeasure r⁻¹`, mean `π^2 / (6 * r)`, and
variance `π^4 / (90 * r^2)`. -/
theorem hasLaw_and_moments_invSqSuperposition_of_rate [MeasurableSpace Ω] {P : Measure Ω}
    {r : ℝ} {X : ℕ → Ω → ℝ} (hr : 0 < r)
    (hind : iIndepFun X P) (hX : ∀ k : ℕ, HasLaw (X k) (expMeasure r) P) :
    HasLaw (invSqSuperposition X) (jacobiThetaMeasure r⁻¹) P ∧
      Integrable (invSqSuperposition X) P ∧
      MemLp (invSqSuperposition X) 2 P ∧
      ∫ ω, invSqSuperposition X ω ∂P = π ^ 2 / (6 * r) ∧
      Var[invSqSuperposition X; P] = π ^ 4 / (90 * r ^ 2) := by
  have hr_inv : 0 < r⁻¹ := inv_pos.mpr hr
  have hX' : ∀ k : ℕ, HasLaw (X k) (expMeasure (r⁻¹)⁻¹) P := by
    simpa only [inv_inv] using hX
  refine ⟨hasLaw_invSqSuperposition_jacobiThetaMeasure hr_inv hind hX',
    integrable_invSqSuperposition_of_hasLaw_expMeasure hr_inv hind hX',
    memLp_two_invSqSuperposition_of_hasLaw_expMeasure hr_inv hind hX', ?_, ?_⟩
  · rw [integral_invSqSuperposition_of_hasLaw_expMeasure hr_inv hind hX']
    ring
  · rw [variance_invSqSuperposition_of_hasLaw_expMeasure hr_inv hind hX']
    ring

/-- Distance-scaled inverse-square superposition: for `0 < r`, `0 < d`, and independent
`X_k ~ expMeasure r`, `∑' k : ℕ, X k ω / (d * (k + 1)) ^ 2` has law
`jacobiThetaMeasure (1 / (r * d ^ 2))`, mean `π ^ 2 / (6 * r * d ^ 2)`, and variance
`π ^ 4 / (90 * r ^ 2 * d ^ 4)`. -/
theorem hasLaw_and_moments_tsum_div_mul_nat_add_one_sq [MeasurableSpace Ω] {P : Measure Ω}
    {r d : ℝ} {X : ℕ → Ω → ℝ} (hr : 0 < r) (hd : 0 < d)
    (hind : iIndepFun X P) (hX : ∀ k : ℕ, HasLaw (X k) (expMeasure r) P) :
    HasLaw (fun ω ↦ ∑' k : ℕ, X k ω / (d * ((k : ℝ) + 1)) ^ 2)
        (jacobiThetaMeasure (1 / (r * d ^ 2))) P ∧
      Integrable (fun ω ↦ ∑' k : ℕ, X k ω / (d * ((k : ℝ) + 1)) ^ 2) P ∧
      MemLp (fun ω ↦ ∑' k : ℕ, X k ω / (d * ((k : ℝ) + 1)) ^ 2) 2 P ∧
      ∫ ω, (∑' k : ℕ, X k ω / (d * ((k : ℝ) + 1)) ^ 2) ∂P = π ^ 2 / (6 * r * d ^ 2) ∧
      Var[fun ω ↦ ∑' k : ℕ, X k ω / (d * ((k : ℝ) + 1)) ^ 2; P] =
        π ^ 4 / (90 * r ^ 2 * d ^ 4) := by
  have _ := hind.isProbabilityMeasure
  let W : ℕ → Ω → ℝ := fun k ω ↦ X k ω / d ^ 2
  have hindW : iIndepFun W P := hind.comp (fun _ x ↦ x / d ^ 2) (fun _ ↦ by fun_prop)
  have hd_inv : 0 < (d ^ 2)⁻¹ := inv_pos.mpr (sq_pos_of_pos hd)
  have hscale : (expMeasure r).map ((d ^ 2)⁻¹ * ·) = expMeasure (r * d ^ 2) := by
    rw [TauCeti.Probability.expMeasure_map_const_mul hd_inv, div_inv_eq_mul]
  have hW : ∀ k : ℕ, HasLaw (W k) (expMeasure (r * d ^ 2)) P := fun k ↦
    ((HasLaw.mk (by fun_prop) hscale).fun_comp (hX k)).congr
      (ae_of_all _ fun ω ↦ by dsimp [W]; ring)
  have heq : (fun ω ↦ ∑' k : ℕ, X k ω / (d * ((k : ℝ) + 1)) ^ 2) = invSqSuperposition W := by
    funext ω
    simp only [invSqSuperposition_apply, W]
    refine tsum_congr fun k ↦ ?_
    have hd_ne : d ≠ 0 := hd.ne'
    field_simp [hd_ne]
  rw [heq, one_div]
  have hres :=
    hasLaw_and_moments_invSqSuperposition_of_rate (mul_pos hr (sq_pos_of_pos hd)) hindW hW
  have hr_ne : r ≠ 0 := hr.ne'
  have hd_ne : d ≠ 0 := hd.ne'
  refine ⟨hres.1, hres.2.1, hres.2.2.1, ?_, ?_⟩
  · rw [hres.2.2.2.1]
    field_simp [hr_ne, hd_ne]
  · rw [hres.2.2.2.2]
    field_simp [hr_ne, hd_ne]

/-- Canonical realization of `jacobiThetaMeasure m` (`0 < m`) as `invSqSuperposition iidExpCoord`
on `(iidExpSpace, iidExpMeasure m⁻¹)`. -/
theorem hasLaw_invSqSuperposition_iidExpMeasure {m : ℝ} (hm : 0 < m) :
    HasLaw (invSqSuperposition iidExpCoord) (jacobiThetaMeasure m) (iidExpMeasure m⁻¹) :=
  hasLaw_invSqSuperposition_jacobiThetaMeasure hm
    (iIndepFun_iidExpCoord (inv_pos.mpr hm)) (hasLaw_iidExpCoord (inv_pos.mpr hm))

end InverseSquareSuperposition

/-! ### 2. Section 5.2: Radio-frequency interference field and log-normal SINR -/

section RadioFrequencyInterference

variable {Ω : Type*}

/-- Total radio-frequency interference power `∑' k : ℕ, P_tx k ω / (k + 1) ^ 2` received at the
origin from equispaced radial interferers with normalized transmit powers `P_tx k`. -/
def rfInterferencePower (P_tx : ℕ → Ω → ℝ) (ω : Ω) : ℝ :=
  invSqSuperposition P_tx ω

/-- Defining identity for `ProbabilityTheory.rfInterferencePower`. -/
theorem rfInterferencePower_def (P_tx : ℕ → Ω → ℝ) (ω : Ω) :
    rfInterferencePower P_tx ω = ∑' k : ℕ, P_tx k ω / ((k : ℝ) + 1) ^ 2 := rfl

/-- Evaluation formula for `ProbabilityTheory.rfInterferencePower`. -/
@[simp, grind =]
theorem rfInterferencePower_apply (P_tx : ℕ → Ω → ℝ) (ω : Ω) :
    rfInterferencePower P_tx ω = ∑' k : ℕ, P_tx k ω / ((k : ℝ) + 1) ^ 2 := rfl

/-- Section 5.2 (line 334): for `0 < d`, `0 < lam`, and independent transmit powers
`P_tx k ~ expMeasure (4 * π * d ^ 2 * lam)`, the total received interference power
`rfInterferencePower P_tx` has law `jacobiThetaMeasure (1 / (4 * π * d ^ 2 * lam))`, mean
`π / (24 * lam * d ^ 2)`, and variance `π ^ 2 / (1440 * lam ^ 2 * d ^ 4)`. -/
theorem rfInterferencePower_law_and_moments [MeasurableSpace Ω] {P : Measure Ω}
    {d lam : ℝ} {P_tx : ℕ → Ω → ℝ} (hd : 0 < d) (hlam : 0 < lam)
    (hind : iIndepFun P_tx P)
    (hP : ∀ k : ℕ, HasLaw (P_tx k) (expMeasure (4 * π * d ^ 2 * lam)) P) :
    HasLaw (rfInterferencePower P_tx) (jacobiThetaMeasure (1 / (4 * π * d ^ 2 * lam))) P ∧
      Integrable (rfInterferencePower P_tx) P ∧
      MemLp (rfInterferencePower P_tx) 2 P ∧
      ∫ ω, rfInterferencePower P_tx ω ∂P = π / (24 * lam * d ^ 2) ∧
      Var[rfInterferencePower P_tx; P] = π ^ 2 / (1440 * lam ^ 2 * d ^ 4) := by
  have hres := hasLaw_and_moments_invSqSuperposition_of_rate
    (by positivity : 0 < 4 * π * d ^ 2 * lam) hind hP
  have heq : rfInterferencePower P_tx = invSqSuperposition P_tx := by
    funext ω
    simp only [rfInterferencePower_apply, invSqSuperposition_apply]
  have hpi : (π : ℝ) ≠ 0 := Real.pi_ne_zero
  rw [heq, one_div]
  refine ⟨hres.1, hres.2.1, hres.2.2.1, ?_, ?_⟩
  · rw [hres.2.2.2.1]
    field_simp [hpi]
    ring
  · rw [hres.2.2.2.2]
    field_simp [hpi]
    ring

/-- Unnormalized-power equivalent of `rfInterferencePower_law_and_moments`: for independent
transmit powers `P_raw k ~ expMeasure (4 * π * lam)` at equispaced radii `r_k = d * (k + 1)`,
`∑' k : ℕ, P_raw k ω / (d * (k + 1)) ^ 2` has law `jacobiThetaMeasure (1 / (4 * π * d ^ 2 * lam))`,
mean `π / (24 * lam * d ^ 2)`, and variance `π ^ 2 / (1440 * lam ^ 2 * d ^ 4)`. -/
theorem rfInterferencePower_unnormalized_law_and_moments [MeasurableSpace Ω] {P : Measure Ω}
    {d lam : ℝ} {P_raw : ℕ → Ω → ℝ} (hd : 0 < d) (hlam : 0 < lam)
    (hind : iIndepFun P_raw P)
    (hP : ∀ k : ℕ, HasLaw (P_raw k) (expMeasure (4 * π * lam)) P) :
    HasLaw (fun ω ↦ ∑' k : ℕ, P_raw k ω / (d * ((k : ℝ) + 1)) ^ 2)
        (jacobiThetaMeasure (1 / (4 * π * d ^ 2 * lam))) P ∧
      ∫ ω, (∑' k : ℕ, P_raw k ω / (d * ((k : ℝ) + 1)) ^ 2) ∂P = π / (24 * lam * d ^ 2) ∧
      Var[fun ω ↦ ∑' k : ℕ, P_raw k ω / (d * ((k : ℝ) + 1)) ^ 2; P] =
        π ^ 2 / (1440 * lam ^ 2 * d ^ 4) := by
  have hres := hasLaw_and_moments_tsum_div_mul_nat_add_one_sq
    (by positivity : 0 < 4 * π * lam) hd hind hP
  have hpi : (π : ℝ) ≠ 0 := Real.pi_ne_zero
  rw [show 1 / (4 * π * lam * d ^ 2) = 1 / (4 * π * d ^ 2 * lam) by ring] at hres
  refine ⟨hres.1, ?_, ?_⟩
  · rw [hres.2.2.2.1]
    field_simp [hpi]
    ring
  · rw [hres.2.2.2.2]
    field_simp [hpi]
    ring

/-- Section 5.2 (line 335): radial integration of the `1 / (π * r)` planar point density on a
disk of radius `R ≥ 0` yields `∫ r in Ioc 0 R, 2 * π * r * (1 / (π * r)) = 2 * R`. -/
theorem integral_radialDensity_equispaced {R : ℝ} (hR : 0 ≤ R) :
    ∫ r in Set.Ioc 0 R, 2 * π * r * (1 / (π * r)) = 2 * R := by
  have hcongr :
      EqOn (fun r : ℝ ↦ 2 * π * r * (1 / (π * r))) (fun _ : ℝ ↦ (2 : ℝ)) (Set.Ioc 0 R) := by
    intro r hr
    have hr0 : r ≠ 0 := hr.1.ne'
    have hpi : (π : ℝ) ≠ 0 := Real.pi_ne_zero
    field_simp [hr0, hpi]
  rw [setIntegral_congr_fun measurableSet_Ioc hcongr, setIntegral_const, smul_eq_mul,
    Real.volume_real_Ioc_of_le hR, sub_zero, mul_comm]

/-- Section 5.2 (line 343): radial integration of the constant `1 / π` planar point density on a
disk of radius `R ≥ 0` yields `∫ r in Ioc 0 R, 2 * π * r * (1 / π) = R ^ 2`. -/
theorem integral_radialDensity_linearSpacing {R : ℝ} (hR : 0 ≤ R) :
    ∫ r in Set.Ioc 0 R, 2 * π * r * (1 / π) = R ^ 2 := by
  have hcongr : EqOn (fun r : ℝ ↦ 2 * π * r * (1 / π)) (fun r : ℝ ↦ 2 * r) (Set.Ioc 0 R) := by
    intro r _
    have hpi : (π : ℝ) ≠ 0 := Real.pi_ne_zero
    field_simp [hpi]
  rw [setIntegral_congr_fun measurableSet_Ioc hcongr, integral_const_mul,
    ← intervalIntegral.integral_of_le hR, integral_id]
  ring

/-- Section 5.2 (line 343): strict interference mean and variance reduction on the finite linear
radial-spacing grid `D_t = {√(t (i + 1)) : i ∈ Fin t}` (`1 ≤ t`) compared to the infinite
equispaced Jacobi theta field `rfInterferencePower P_tx`. -/
theorem alteredGridInterference_reduction_vs_rfInterference [MeasurableSpace Ω] {P : Measure Ω}
    {t : ℕ} {d lam : ℝ} {P_grid : Fin t → Ω → ℝ} {P_tx : ℕ → Ω → ℝ}
    (ht : 1 ≤ t) (hd : 0 < d) (hlam : 0 < lam)
    (hind_grid : iIndepFun P_grid P)
    (hP_grid : ∀ i : Fin t, HasLaw (P_grid i) (expMeasure (4 * π * lam * d ^ 2)) P)
    (hind_tx : iIndepFun P_tx P)
    (hP_tx : ∀ k : ℕ, HasLaw (P_tx k) (expMeasure (4 * π * d ^ 2 * lam)) P) :
    ∫ ω, alteredGridInterference P_grid ω ∂P < ∫ ω, rfInterferencePower P_tx ω ∂P ∧
      Var[alteredGridInterference P_grid; P] < Var[rfInterferencePower P_tx; P] := by
  have hg := alteredGridInterference_moments_and_bounds ht hd hlam hind_grid hP_grid
  have hr := rfInterferencePower_law_and_moments hd hlam hind_tx hP_tx
  rw [hr.2.2.2.1, hr.2.2.2.2]
  exact ⟨hg.2.2.1, hg.2.2.2⟩

/-- Moment-matched log-normal location parameter `μ = log ((1 / 6) * √(5 / 7) * π ^ 2 * m)` for
the Jacobi theta surrogate (`\eqref{eq:first}`, line 292). -/
def sinrLogNormalMu (m : ℝ) : ℝ :=
  Real.log (1 / 6 * √(5 / 7) * π ^ 2 * m)

/-- Defining identity for `ProbabilityTheory.sinrLogNormalMu`. -/
theorem sinrLogNormalMu_def (m : ℝ) :
    sinrLogNormalMu m = Real.log (1 / 6 * √(5 / 7) * π ^ 2 * m) := rfl

/-- Evaluation formula for `ProbabilityTheory.sinrLogNormalMu`. -/
@[simp]
theorem sinrLogNormalMu_apply (m : ℝ) :
    sinrLogNormalMu m = Real.log (1 / 6 * √(5 / 7) * π ^ 2 * m) := rfl

/-- Moment-matched log-normal squared scale parameter `σ ^ 2 = log (7 / 5)` for the Jacobi theta
surrogate (`\eqref{eq:second}`, line 292). -/
def sinrLogNormalVar : ℝ≥0 :=
  ⟨Real.log (7 / 5), Real.log_nonneg (by norm_num)⟩

/-- Defining identity for `ProbabilityTheory.sinrLogNormalVar`. -/
theorem sinrLogNormalVar_def :
    sinrLogNormalVar = ⟨Real.log (7 / 5), Real.log_nonneg (by norm_num)⟩ := rfl

/-- Coercion of `ProbabilityTheory.sinrLogNormalVar` to `ℝ`. -/
@[simp]
theorem coe_sinrLogNormalVar : (sinrLogNormalVar : ℝ) = Real.log (7 / 5) := rfl

/-- Signal-to-interference-plus-noise ratio `Q_z(ω) = P_z(ω) / Ĩ(ω)` (line 352). -/
def sinrRatio (P_z I_tilde : Ω → ℝ) (ω : Ω) : ℝ :=
  P_z ω / I_tilde ω

/-- Defining identity for `ProbabilityTheory.sinrRatio`. -/
theorem sinrRatio_def (P_z I_tilde : Ω → ℝ) (ω : Ω) :
    sinrRatio P_z I_tilde ω = P_z ω / I_tilde ω := rfl

/-- Evaluation formula for `ProbabilityTheory.sinrRatio`. -/
@[simp, grind =]
theorem sinrRatio_apply (P_z I_tilde : Ω → ℝ) (ω : Ω) :
    sinrRatio P_z I_tilde ω = P_z ω / I_tilde ω := rfl

private lemma integral_rpow_neg_one_sinrLogNormal {m : ℝ} (hm : 0 < m) :
    ∫ x : ℝ, x ^ (-1 : ℝ) ∂TauCeti.Probability.logNormalMeasure
      (sinrLogNormalMu m) sinrLogNormalVar = 42 / (5 * π ^ 2 * m) := by
  rw [TauCeti.Probability.integral_rpow_logNormalMeasure, sinrLogNormalMu_apply,
    coe_sinrLogNormalVar]
  have harg : 0 < 1 / 6 * √(5 / 7) * π ^ 2 * m := by positivity
  have h75 : (0 : ℝ) < 7 / 5 := by norm_num
  have h57 : (0 : ℝ) < 5 / 7 := by norm_num
  rw [show (-1 : ℝ) * Real.log (1 / 6 * √(5 / 7) * π ^ 2 * m) +
        (-1 : ℝ) ^ 2 * Real.log (7 / 5) / 2 =
      -Real.log (1 / 6 * √(5 / 7) * π ^ 2 * m) + Real.log (7 / 5) * (1 / 2 : ℝ) by ring,
    Real.exp_add, Real.exp_neg, Real.exp_log harg, Real.exp_mul, Real.exp_log h75,
    ← Real.sqrt_eq_rpow]
  have hsqrt : √(7 / 5) / √(5 / 7) = 7 / 5 := by
    rw [← Real.sqrt_div h75.le,
      show (7 / 5 : ℝ) / (5 / 7) = (7 / 5) ^ 2 by norm_num, Real.sqrt_sq h75.le]
  have hpi : (π : ℝ) ≠ 0 := Real.pi_ne_zero
  have hm_ne : m ≠ 0 := hm.ne'
  have hs57 : √(5 / 7) ≠ 0 := (Real.sqrt_pos.mpr h57).ne'
  calc
    (1 / 6 * √(5 / 7) * π ^ 2 * m)⁻¹ * √(7 / 5)
      = (6 / (π ^ 2 * m)) * (√(7 / 5) / √(5 / 7)) := by
        field_simp [hpi, hm_ne, hs57]
    _ = (6 / (π ^ 2 * m)) * (7 / 5) := by rw [hsqrt]
    _ = 42 / (5 * π ^ 2 * m) := by ring

private lemma integral_rpow_neg_two_sinrLogNormal {m : ℝ} (hm : 0 < m) :
    ∫ x : ℝ, x ^ (-2 : ℝ) ∂TauCeti.Probability.logNormalMeasure
      (sinrLogNormalMu m) sinrLogNormalVar = 12348 / (125 * π ^ 4 * m ^ 2) := by
  rw [TauCeti.Probability.integral_rpow_logNormalMeasure, sinrLogNormalMu_apply,
    coe_sinrLogNormalVar]
  have harg : 0 < 1 / 6 * √(5 / 7) * π ^ 2 * m := by positivity
  have h75 : (0 : ℝ) < 7 / 5 := by norm_num
  have h57 : (0 : ℝ) < 5 / 7 := by norm_num
  rw [show (-2 : ℝ) * Real.log (1 / 6 * √(5 / 7) * π ^ 2 * m) +
        (-2 : ℝ) ^ 2 * Real.log (7 / 5) / 2 =
      -(2 * Real.log (1 / 6 * √(5 / 7) * π ^ 2 * m)) + 2 * Real.log (7 / 5) by ring,
    Real.exp_add, Real.exp_neg,
    show 2 * Real.log (1 / 6 * √(5 / 7) * π ^ 2 * m) =
      (2 : ℕ) * Real.log (1 / 6 * √(5 / 7) * π ^ 2 * m) by norm_num,
    show 2 * Real.log (7 / 5) = (2 : ℕ) * Real.log (7 / 5) by norm_num,
    Real.exp_nat_mul, Real.exp_nat_mul, Real.exp_log harg, Real.exp_log h75]
  have hsq_s : √(5 / 7) ^ 2 = 5 / 7 := Real.sq_sqrt h57.le
  have hpi : (π : ℝ) ≠ 0 := Real.pi_ne_zero
  have hm_ne : m ≠ 0 := hm.ne'
  calc
    ((1 / 6 * √(5 / 7) * π ^ 2 * m) ^ 2)⁻¹ * (7 / 5 : ℝ) ^ 2
      = ((1 / 36) * √(5 / 7) ^ 2 * π ^ 4 * m ^ 2)⁻¹ * (49 / 25) := by ring
    _ = ((1 / 36) * (5 / 7) * π ^ 4 * m ^ 2)⁻¹ * (49 / 25) := by rw [hsq_s]
    _ = 12348 / (125 * π ^ 4 * m ^ 2) := by
      field_simp [hpi, hm_ne]
      ring

/-- Section 5.2 (line 352): for independent signal power
`P_z ~ expMeasure (4 * π * d ^ 2 * lam * z)` and moment-matched log-normal interference surrogate
`Ĩ ~ logNormalMeasure (sinrLogNormalMu m) sinrLogNormalVar` (`0 < d`, `0 < lam`, `0 < z`, `0 < m`),
the SINR `Q_z = P_z / Ĩ` satisfies:
- `E[Q_z] = 21 / (10 * π ^ 3 * d ^ 2 * lam * m * z)`,
- `Var(Q_z) = 3969 / (500 * π ^ 6 * d ^ 4 * lam ^ 2 * m ^ 2 * z ^ 2)`,
- `E[Q_z] / √Var(Q_z) = √5 / 3`. -/
theorem sinrLogNormal_mean_variance_and_snr [MeasurableSpace Ω] {P : Measure Ω}
    {d lam z m : ℝ} {P_z I_tilde : Ω → ℝ}
    (hd : 0 < d) (hlam : 0 < lam) (hz : 0 < z) (hm : 0 < m)
    (h_indep : IndepFun P_z I_tilde P)
    (hPz : HasLaw P_z (expMeasure (4 * π * d ^ 2 * lam * z)) P)
    (hItilde : HasLaw I_tilde
      (TauCeti.Probability.logNormalMeasure (sinrLogNormalMu m) sinrLogNormalVar) P) :
    Integrable (sinrRatio P_z I_tilde) P ∧
      MemLp (sinrRatio P_z I_tilde) 2 P ∧
      ∫ ω, sinrRatio P_z I_tilde ω ∂P = 21 / (10 * π ^ 3 * d ^ 2 * lam * m * z) ∧
      Var[sinrRatio P_z I_tilde; P] = 3969 / (500 * π ^ 6 * d ^ 4 * lam ^ 2 * m ^ 2 * z ^ 2) ∧
      (∫ ω, sinrRatio P_z I_tilde ω ∂P) / √(Var[sinrRatio P_z I_tilde; P]) = √5 / 3 := by
  set rz : ℝ := 4 * π * d ^ 2 * lam * z
  have hrz : 0 < rz := by positivity
  let _ : IsProbabilityMeasure (expMeasure (4 * π * d ^ 2 * lam * z)) :=
    ProbabilityTheory.isProbabilityMeasure_expMeasure hrz
  let _ := hPz.isProbabilityMeasure
  let μln := sinrLogNormalMu m
  let vln := sinrLogNormalVar
  have hPz_int : Integrable P_z P :=
    hPz.integrable
      ((TauCeti.Probability.integrable_pow_expMeasure hrz 1).congr (ae_of_all _ pow_one))
  have hIt_inv1_int : Integrable (fun ω ↦ (I_tilde ω) ^ (-1 : ℝ)) P :=
    hItilde.integrable_comp (TauCeti.Probability.integrable_rpow_logNormalMeasure μln vln (-1))
  have h_indep1 : IndepFun P_z (fun ω ↦ (I_tilde ω) ^ (-1 : ℝ)) P :=
    h_indep.comp measurable_id (measurable_id.pow_const (-1 : ℝ))
  have hQ_eq : sinrRatio P_z I_tilde = fun ω ↦ P_z ω * (I_tilde ω) ^ (-1 : ℝ) := by
    funext ω
    simp [sinrRatio_apply, Real.rpow_neg_one, div_eq_mul_inv]
  have hQ_int : Integrable (sinrRatio P_z I_tilde) P := by
    rw [hQ_eq]
    exact ProbabilityTheory.IndepFun.integrable_mul h_indep1 hPz_int hIt_inv1_int
  have hQ_mean : ∫ ω, sinrRatio P_z I_tilde ω ∂P = 21 / (10 * π ^ 3 * d ^ 2 * lam * m * z) := by
    rw [hQ_eq, ProbabilityTheory.IndepFun.integral_fun_mul_eq_mul_integral h_indep1
      hPz_int.aestronglyMeasurable hIt_inv1_int.aestronglyMeasurable,
      hPz.integral_eq, TauCeti.Probability.integral_id_expMeasure hrz]
    have hIt_mean :
        ∫ ω, (I_tilde ω) ^ (-1 : ℝ) ∂P = 42 / (5 * π ^ 2 * m) := by
      have hpow1 : Measurable (fun x : ℝ ↦ x ^ (-1 : ℝ)) := measurable_id.pow_const (-1 : ℝ)
      change ∫ ω, ((fun x : ℝ ↦ x ^ (-1 : ℝ)) ∘ I_tilde) ω ∂P = _
      rw [hItilde.integral_comp hpow1.aestronglyMeasurable]
      exact integral_rpow_neg_one_sinrLogNormal hm
    rw [hIt_mean]
    dsimp [rz]
    have hpi : (π : ℝ) ≠ 0 := Real.pi_ne_zero
    have hd_ne : d ≠ 0 := hd.ne'
    have hlam_ne : lam ≠ 0 := hlam.ne'
    have hm_ne : m ≠ 0 := hm.ne'
    have hz_ne : z ≠ 0 := hz.ne'
    field_simp [hpi, hd_ne, hlam_ne, hm_ne, hz_ne]
    ring
  have hPz2_int : Integrable (fun ω ↦ (P_z ω) ^ 2) P :=
    hPz.integrable_comp (TauCeti.Probability.integrable_pow_expMeasure hrz 2)
  have hIt_inv2_int : Integrable (fun ω ↦ (I_tilde ω) ^ (-2 : ℝ)) P :=
    hItilde.integrable_comp (TauCeti.Probability.integrable_rpow_logNormalMeasure μln vln (-2))
  have h_indep2 : IndepFun (fun ω ↦ (P_z ω) ^ 2) (fun ω ↦ (I_tilde ω) ^ (-2 : ℝ)) P :=
    h_indep.comp (measurable_id.pow_const 2) (measurable_id.pow_const (-2 : ℝ))
  have hQ2_ae :
      (fun ω ↦ (sinrRatio P_z I_tilde ω) ^ 2) =ᵐ[P]
        fun ω ↦ (P_z ω) ^ 2 * (I_tilde ω) ^ (-2 : ℝ) := by
    have hpos : ∀ᵐ ω ∂P, 0 < I_tilde ω :=
      (hItilde.ae_iff (measurable_const.lt measurable_id)).mpr
        (TauCeti.Probability.ae_pos_logNormalMeasure μln vln)
    filter_upwards [hpos] with ω hω
    simp only [sinrRatio_apply, div_eq_mul_inv]
    rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg hω.le, Real.rpow_natCast]
    ring
  have hQ2_int : Integrable (fun ω ↦ (sinrRatio P_z I_tilde ω) ^ 2) P :=
    (ProbabilityTheory.IndepFun.integrable_mul h_indep2 hPz2_int hIt_inv2_int).congr hQ2_ae.symm
  have hQ_mem2 : MemLp (sinrRatio P_z I_tilde) 2 P :=
    (memLp_two_iff_integrable_sq hQ_int.aestronglyMeasurable).mpr hQ2_int
  have hQ2_mean :
      ∫ ω, (sinrRatio P_z I_tilde ω) ^ 2 ∂P =
        6174 / (500 * π ^ 6 * d ^ 4 * lam ^ 2 * m ^ 2 * z ^ 2) := by
    rw [integral_congr_ae hQ2_ae,
      ProbabilityTheory.IndepFun.integral_fun_mul_eq_mul_integral h_indep2
        hPz2_int.aestronglyMeasurable hIt_inv2_int.aestronglyMeasurable]
    have hPz2_val : ∫ ω, (P_z ω) ^ 2 ∂P = 2 / rz ^ 2 := by
      change ∫ ω, ((fun x : ℝ ↦ x ^ 2) ∘ P_z) ω ∂P = _
      rw [hPz.integral_comp (continuous_pow 2).aestronglyMeasurable,
        TauCeti.Probability.integral_pow_expMeasure hrz 2]
      norm_num
    have hIt2_val :
        ∫ ω, (I_tilde ω) ^ (-2 : ℝ) ∂P = 12348 / (125 * π ^ 4 * m ^ 2) := by
      have hpow2 : Measurable (fun x : ℝ ↦ x ^ (-2 : ℝ)) := measurable_id.pow_const (-2 : ℝ)
      change ∫ ω, ((fun x : ℝ ↦ x ^ (-2 : ℝ)) ∘ I_tilde) ω ∂P = _
      rw [hItilde.integral_comp hpow2.aestronglyMeasurable]
      exact integral_rpow_neg_two_sinrLogNormal hm
    rw [hPz2_val, hIt2_val]
    dsimp [rz]
    have hpi : (π : ℝ) ≠ 0 := Real.pi_ne_zero
    have hd_ne : d ≠ 0 := hd.ne'
    have hlam_ne : lam ≠ 0 := hlam.ne'
    have hm_ne : m ≠ 0 := hm.ne'
    have hz_ne : z ≠ 0 := hz.ne'
    field_simp [hpi, hd_ne, hlam_ne, hm_ne, hz_ne]
    ring
  have hQ_var :
      Var[sinrRatio P_z I_tilde; P] = 3969 / (500 * π ^ 6 * d ^ 4 * lam ^ 2 * m ^ 2 * z ^ 2) := by
    have hv := variance_eq_sub hQ_mem2
    simp only [Pi.pow_apply] at hv
    rw [hv, hQ2_mean, hQ_mean]
    have hpi : (π : ℝ) ≠ 0 := Real.pi_ne_zero
    have hd_ne : d ≠ 0 := hd.ne'
    have hlam_ne : lam ≠ 0 := hlam.ne'
    have hm_ne : m ≠ 0 := hm.ne'
    have hz_ne : z ≠ 0 := hz.ne'
    field_simp [hpi, hd_ne, hlam_ne, hm_ne, hz_ne]
    ring
  have hQ_snr :
      (∫ ω, sinrRatio P_z I_tilde ω ∂P) / √(Var[sinrRatio P_z I_tilde; P]) = √5 / 3 := by
    rw [hQ_mean, hQ_var]
    have hsqrt_var :
        √(3969 / (500 * π ^ 6 * d ^ 4 * lam ^ 2 * m ^ 2 * z ^ 2)) =
          63 / (10 * √5 * π ^ 3 * d ^ 2 * lam * m * z) := by
      have hnum : (3969 : ℝ) = 63 ^ 2 := by norm_num
      have hden : 500 * π ^ 6 * d ^ 4 * lam ^ 2 * m ^ 2 * z ^ 2 =
          (10 * √5 * π ^ 3 * d ^ 2 * lam * m * z) ^ 2 := by
        calc
          500 * π ^ 6 * d ^ 4 * lam ^ 2 * m ^ 2 * z ^ 2
            = 100 * 5 * π ^ 6 * d ^ 4 * lam ^ 2 * m ^ 2 * z ^ 2 := by norm_num
          _ = 100 * (√5 ^ 2) * π ^ 6 * d ^ 4 * lam ^ 2 * m ^ 2 * z ^ 2 := by
            rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5)]
          _ = (10 * √5 * π ^ 3 * d ^ 2 * lam * m * z) ^ 2 := by ring
      rw [hnum, hden, Real.sqrt_div (sq_nonneg 63), Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 63),
        Real.sqrt_sq (by positivity)]
    rw [hsqrt_var]
    have hpi : (π : ℝ) ≠ 0 := Real.pi_ne_zero
    have hd_ne : d ≠ 0 := hd.ne'
    have hlam_ne : lam ≠ 0 := hlam.ne'
    have hm_ne : m ≠ 0 := hm.ne'
    have hz_ne : z ≠ 0 := hz.ne'
    have hs5 : (√5 : ℝ) ≠ 0 := (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 5)).ne'
    field_simp [hpi, hd_ne, hlam_ne, hm_ne, hz_ne, hs5]
    norm_num
  exact ⟨hQ_int, hQ_mem2, hQ_mean, hQ_var, hQ_snr⟩

/-- Concrete product-measure realization of `sinrLogNormal_mean_variance_and_snr` on `ℝ × ℝ` for
every `0 < d`, `0 < lam`, `0 < z`, and `0 < m`. -/
theorem exists_sinrLogNormal_model {d lam z m : ℝ}
    (hd : 0 < d) (hlam : 0 < lam) (hz : 0 < z) (hm : 0 < m) :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (P_z I_tilde : Ω → ℝ),
      IndepFun P_z I_tilde P ∧
      HasLaw P_z (expMeasure (4 * π * d ^ 2 * lam * z)) P ∧
      HasLaw I_tilde
        (TauCeti.Probability.logNormalMeasure (sinrLogNormalMu m) sinrLogNormalVar) P ∧
      ∫ ω, sinrRatio P_z I_tilde ω ∂P = 21 / (10 * π ^ 3 * d ^ 2 * lam * m * z) ∧
      Var[sinrRatio P_z I_tilde; P] = 3969 / (500 * π ^ 6 * d ^ 4 * lam ^ 2 * m ^ 2 * z ^ 2) ∧
      (∫ ω, sinrRatio P_z I_tilde ω ∂P) / √(Var[sinrRatio P_z I_tilde; P]) = √5 / 3 := by
  let _ : IsProbabilityMeasure (expMeasure (4 * π * d ^ 2 * lam * z)) :=
    ProbabilityTheory.isProbabilityMeasure_expMeasure (by positivity)
  let P : Measure (ℝ × ℝ) :=
    (expMeasure (4 * π * d ^ 2 * lam * z)).prod
      (TauCeti.Probability.logNormalMeasure (sinrLogNormalMu m) sinrLogNormalVar)
  have hP_prob : IsProbabilityMeasure P := inferInstance
  have hind : IndepFun Prod.fst Prod.snd P :=
    ProbabilityTheory.indepFun_prod measurable_id measurable_id
  have hPz : HasLaw Prod.fst (expMeasure (4 * π * d ^ 2 * lam * z)) P :=
    MeasureTheory.measurePreserving_fst.hasLaw
  have hIt : HasLaw Prod.snd
      (TauCeti.Probability.logNormalMeasure (sinrLogNormalMu m) sinrLogNormalVar) P :=
    MeasureTheory.measurePreserving_snd.hasLaw
  have hres := sinrLogNormal_mean_variance_and_snr hd hlam hz hm hind hPz hIt
  exact ⟨ℝ × ℝ, inferInstance, P, hP_prob, Prod.fst, Prod.snd,
    hind, hPz, hIt, hres.2.2.1, hres.2.2.2.1, hres.2.2.2.2⟩

/-- Case-1 disproof for Section 5.2 (`csch.tex:352`, `arXiv:2111.05336`): under the exact SINR
model hypotheses of `sinrLogNormal_mean_variance_and_snr`, neither the printed `π ^ 4` mean
nor the printed `π ^ 8` variance holds (`1 < π`). -/
theorem sinrLogNormal_mean_variance_ne_pi_pow_four_eight [MeasurableSpace Ω] {P : Measure Ω}
    {d lam z m : ℝ} {P_z I_tilde : Ω → ℝ}
    (hd : 0 < d) (hlam : 0 < lam) (hz : 0 < z) (hm : 0 < m)
    (h_indep : IndepFun P_z I_tilde P)
    (hPz : HasLaw P_z (expMeasure (4 * π * d ^ 2 * lam * z)) P)
    (hItilde : HasLaw I_tilde
      (TauCeti.Probability.logNormalMeasure (sinrLogNormalMu m) sinrLogNormalVar) P) :
    ∫ ω, sinrRatio P_z I_tilde ω ∂P ≠ 21 / (10 * π ^ 4 * d ^ 2 * lam * m * z) ∧
      Var[sinrRatio P_z I_tilde; P] ≠
        3969 / (500 * π ^ 8 * d ^ 4 * lam ^ 2 * m ^ 2 * z ^ 2) := by
  have hres := sinrLogNormal_mean_variance_and_snr hd hlam hz hm h_indep hPz hItilde
  have hpi : (1 : ℝ) < π := by linarith [Real.pi_gt_three]
  constructor
  · rw [hres.2.2.1]
    apply ne_of_gt
    refine div_lt_div_of_pos_left (by norm_num) (by positivity) ?_
    have hden : π ^ 3 < π ^ 4 := by
      calc
        π ^ 3 = π ^ 3 * 1 := (mul_one _).symm
        _ < π ^ 3 * π := mul_lt_mul_of_pos_left hpi (by positivity)
        _ = π ^ 4 := by ring
    have hc_pos : 0 < 10 * d ^ 2 * lam * m * z := by positivity
    calc
      10 * π ^ 3 * d ^ 2 * lam * m * z
        = (10 * d ^ 2 * lam * m * z) * π ^ 3 := by ring
      _ < (10 * d ^ 2 * lam * m * z) * π ^ 4 := mul_lt_mul_of_pos_left hden hc_pos
      _ = 10 * π ^ 4 * d ^ 2 * lam * m * z := by ring
  · rw [hres.2.2.2.1]
    apply ne_of_gt
    refine div_lt_div_of_pos_left (by norm_num) (by positivity) ?_
    have hpi2 : (1 : ℝ) < π ^ 2 := by nlinarith
    have hden : π ^ 6 < π ^ 8 := by
      calc
        π ^ 6 = π ^ 6 * 1 := (mul_one _).symm
        _ < π ^ 6 * π ^ 2 := mul_lt_mul_of_pos_left hpi2 (by positivity)
        _ = π ^ 8 := by ring
    have hc_pos : 0 < 500 * d ^ 4 * lam ^ 2 * m ^ 2 * z ^ 2 := by positivity
    calc
      500 * π ^ 6 * d ^ 4 * lam ^ 2 * m ^ 2 * z ^ 2
        = (500 * d ^ 4 * lam ^ 2 * m ^ 2 * z ^ 2) * π ^ 6 := by ring
      _ < (500 * d ^ 4 * lam ^ 2 * m ^ 2 * z ^ 2) * π ^ 8 :=
          mul_lt_mul_of_pos_left hden hc_pos
      _ = 500 * π ^ 8 * d ^ 4 * lam ^ 2 * m ^ 2 * z ^ 2 := by ring

end RadioFrequencyInterference

/-! ### 3. Section 5.3: Economic gravity model -/

section EconomicGravityModel

variable {Ω : Type*}

/-- Total bilateral trade flow `T(ω) = ∑' k : ℕ, U_k(ω) * G_k(ω) / (d * (k + 1)) ^ 2` with the
origin in the economic gravity model (``, line 361). -/
def gravityTotalTradeFlow (d : ℝ) (U G : ℕ → Ω → ℝ) (ω : Ω) : ℝ :=
  ∑' k : ℕ, U k ω * G k ω / (d * ((k : ℝ) + 1)) ^ 2

/-- Defining identity for `ProbabilityTheory.gravityTotalTradeFlow`. -/
theorem gravityTotalTradeFlow_def (d : ℝ) (U G : ℕ → Ω → ℝ) (ω : Ω) :
    gravityTotalTradeFlow d U G ω = ∑' k : ℕ, U k ω * G k ω / (d * ((k : ℝ) + 1)) ^ 2 := rfl

/-- Evaluation formula for `ProbabilityTheory.gravityTotalTradeFlow`. -/
@[simp, grind =]
theorem gravityTotalTradeFlow_apply (d : ℝ) (U G : ℕ → Ω → ℝ) (ω : Ω) :
    gravityTotalTradeFlow d U G ω = ∑' k : ℕ, U k ω * G k ω / (d * ((k : ℝ) + 1)) ^ 2 := rfl

/-- Section 5.3 (line 361): for mutually independent pairs `(U_k, G_k)` (`k : ℕ`) where `U_k` and
`G_k` are independent with `U_k ~ Uniform(0, 1)` and `G_k ~ Gamma(2, lam)` (`0 < lam`, `0 < d`),
the total bilateral trade flow `gravityTotalTradeFlow d U G` has law
`jacobiThetaMeasure (1 / (lam * d ^ 2))`, mean `π ^ 2 / (6 * lam * d ^ 2)`, and variance
`π ^ 4 / (90 * lam ^ 2 * d ^ 4)`. -/
theorem gravityTotalTradeFlow_law_and_moments [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {lam d : ℝ} {U G : ℕ → Ω → ℝ}
    (hlam : 0 < lam) (hd : 0 < d)
    (hpairs : iIndepFun (fun k ω ↦ (U k ω, G k ω)) P)
    (hUG : ∀ k : ℕ, IndepFun (U k) (G k) P ∧
      HasLaw (U k) (TauCeti.Probability.uniformMeasure 0 1) P ∧
      HasLaw (G k) (gammaMeasure 2 lam) P) :
    HasLaw (gravityTotalTradeFlow d U G) (jacobiThetaMeasure (1 / (lam * d ^ 2))) P ∧
      Integrable (gravityTotalTradeFlow d U G) P ∧
      MemLp (gravityTotalTradeFlow d U G) 2 P ∧
      ∫ ω, gravityTotalTradeFlow d U G ω ∂P = π ^ 2 / (6 * lam * d ^ 2) ∧
      Var[gravityTotalTradeFlow d U G; P] = π ^ 4 / (90 * lam ^ 2 * d ^ 4) := by
  have hbase := iIndepFun_and_hasLaw_mul_uniform_gamma_two_div_sq hlam hd hpairs hUG
  let W : ℕ → Ω → ℝ := fun k ω ↦ U k ω * G k ω / d ^ 2
  have heq : gravityTotalTradeFlow d U G = invSqSuperposition W := by
    funext ω
    simp only [gravityTotalTradeFlow_apply, invSqSuperposition_apply, W]
    refine tsum_congr fun k ↦ ?_
    have hd_ne : d ≠ 0 := hd.ne'
    field_simp [hd_ne]
  rw [heq, one_div]
  have hres := hasLaw_and_moments_invSqSuperposition_of_rate
    (mul_pos hlam (sq_pos_of_pos hd)) hbase.1 hbase.2
  have hlam_ne : lam ≠ 0 := hlam.ne'
  have hd_ne : d ≠ 0 := hd.ne'
  refine ⟨hres.1, hres.2.1, hres.2.2.1, ?_, ?_⟩
  · rw [hres.2.2.2.1]
    field_simp [hlam_ne, hd_ne]
  · rw [hres.2.2.2.2]
    field_simp [hlam_ne, hd_ne]

/-- Canonical realization of the Section 5.3 economic gravity trade flow on
`(gravityModelSpace, gravityModelMeasure lam)` for `0 < lam` and `0 < d`. -/
theorem gravityTotalTradeFlow_canonical_model {lam d : ℝ} (hlam : 0 < lam) (hd : 0 < d) :
    HasLaw (gravityTotalTradeFlow d gravityUnifCoord gravityGammaCoord)
        (jacobiThetaMeasure (1 / (lam * d ^ 2))) (gravityModelMeasure lam) ∧
      Integrable (gravityTotalTradeFlow d gravityUnifCoord gravityGammaCoord)
        (gravityModelMeasure lam) ∧
      MemLp (gravityTotalTradeFlow d gravityUnifCoord gravityGammaCoord) 2
        (gravityModelMeasure lam) ∧
      ∫ ω, gravityTotalTradeFlow d gravityUnifCoord gravityGammaCoord ω
        ∂(gravityModelMeasure lam) = π ^ 2 / (6 * lam * d ^ 2) ∧
      Var[gravityTotalTradeFlow d gravityUnifCoord gravityGammaCoord;
        gravityModelMeasure lam] = π ^ 4 / (90 * lam ^ 2 * d ^ 4) := by
  have hbase := iIndepFun_and_hasLaw_gravityModelBaseFlow hlam hd
  let W : ℕ → gravityModelSpace → ℝ :=
    fun k ω ↦ gravityUnifCoord k ω * gravityGammaCoord k ω / d ^ 2
  have heq : gravityTotalTradeFlow d gravityUnifCoord gravityGammaCoord = invSqSuperposition W := by
    funext ω
    simp only [gravityTotalTradeFlow_apply, invSqSuperposition_apply, W]
    refine tsum_congr fun k ↦ ?_
    have hd_ne : d ≠ 0 := hd.ne'
    field_simp [hd_ne]
  rw [heq, one_div]
  have hres := hasLaw_and_moments_invSqSuperposition_of_rate
    (mul_pos hlam (sq_pos_of_pos hd)) hbase.1 hbase.2
  have hlam_ne : lam ≠ 0 := hlam.ne'
  have hd_ne : d ≠ 0 := hd.ne'
  refine ⟨hres.1, hres.2.1, hres.2.2.1, ?_, ?_⟩
  · rw [hres.2.2.2.1]
    field_simp [hlam_ne, hd_ne]
  · rw [hres.2.2.2.2]
    field_simp [hlam_ne, hd_ne]

end EconomicGravityModel

/-! ### 4. Section 5.4: Electric field -/

section ElectricField

variable {Ω : Type*}

/-- Total electric field / charge `∑' k : ℕ, Q k ω / (k + 1) ^ 2` at the origin from an equispaced
radial array of point charges `Q k`. -/
def electricFieldCharge (Q : ℕ → Ω → ℝ) (ω : Ω) : ℝ :=
  invSqSuperposition Q ω

/-- Defining identity for `ProbabilityTheory.electricFieldCharge`. -/
theorem electricFieldCharge_def (Q : ℕ → Ω → ℝ) (ω : Ω) :
    electricFieldCharge Q ω = ∑' k : ℕ, Q k ω / ((k : ℝ) + 1) ^ 2 := rfl

/-- Evaluation formula for `ProbabilityTheory.electricFieldCharge`. -/
@[simp, grind =]
theorem electricFieldCharge_apply (Q : ℕ → Ω → ℝ) (ω : Ω) :
    electricFieldCharge Q ω = ∑' k : ℕ, Q k ω / ((k : ℝ) + 1) ^ 2 := rfl

/-- Section 5.4 (line 363): for `0 < eps0`, `0 < d`, `0 < lam`, and independent point charges
`Q_k ~ expMeasure (4 * π * eps0 * d ^ 2 * lam)`, the total electric field / charge at the origin
`electricFieldCharge Q` has law `jacobiThetaMeasure (1 / (4 * π * eps0 * d ^ 2 * lam))`, mean
`π / (24 * eps0 * lam * d ^ 2)`, and variance `π ^ 2 / (1440 * eps0 ^ 2 * lam ^ 2 * d ^ 4)`. -/
theorem electricFieldCharge_law_and_moments [MeasurableSpace Ω] {P : Measure Ω}
    {eps0 d lam : ℝ} {Q : ℕ → Ω → ℝ}
    (heps0 : 0 < eps0) (hd : 0 < d) (hlam : 0 < lam)
    (hind : iIndepFun Q P)
    (hQ : ∀ k : ℕ, HasLaw (Q k) (expMeasure (4 * π * eps0 * d ^ 2 * lam)) P) :
    HasLaw (electricFieldCharge Q) (jacobiThetaMeasure (1 / (4 * π * eps0 * d ^ 2 * lam))) P ∧
      Integrable (electricFieldCharge Q) P ∧
      MemLp (electricFieldCharge Q) 2 P ∧
      ∫ ω, electricFieldCharge Q ω ∂P = π / (24 * eps0 * lam * d ^ 2) ∧
      Var[electricFieldCharge Q; P] = π ^ 2 / (1440 * eps0 ^ 2 * lam ^ 2 * d ^ 4) := by
  have hres := hasLaw_and_moments_invSqSuperposition_of_rate
    (by positivity : 0 < 4 * π * eps0 * d ^ 2 * lam) hind hQ
  have heq : electricFieldCharge Q = invSqSuperposition Q := by
    funext ω
    simp only [electricFieldCharge_apply, invSqSuperposition_apply]
  have hpi : (π : ℝ) ≠ 0 := Real.pi_ne_zero
  rw [heq, one_div]
  refine ⟨hres.1, hres.2.1, hres.2.2.1, ?_, ?_⟩
  · rw [hres.2.2.2.1]
    field_simp [hpi]
    ring
  · rw [hres.2.2.2.2]
    field_simp [hpi]
    ring

/-- Unnormalized-charge equivalent of `electricFieldCharge_law_and_moments`: for independent point
charges `Q_raw k ~ expMeasure (4 * π * eps0 * lam)` at equispaced distances `r_k = d * (k + 1)`,
`∑' k : ℕ, Q_raw k ω / (d * (k + 1)) ^ 2` has law
`jacobiThetaMeasure (1 / (4 * π * eps0 * d ^ 2 * lam))`, mean `π / (24 * eps0 * lam * d ^ 2)`, and
variance `π ^ 2 / (1440 * eps0 ^ 2 * lam ^ 2 * d ^ 4)`. -/
theorem electricFieldCharge_unnormalized_law_and_moments [MeasurableSpace Ω] {P : Measure Ω}
    {eps0 d lam : ℝ} {Q_raw : ℕ → Ω → ℝ}
    (heps0 : 0 < eps0) (hd : 0 < d) (hlam : 0 < lam)
    (hind : iIndepFun Q_raw P)
    (hQ : ∀ k : ℕ, HasLaw (Q_raw k) (expMeasure (4 * π * eps0 * lam)) P) :
    HasLaw (fun ω ↦ ∑' k : ℕ, Q_raw k ω / (d * ((k : ℝ) + 1)) ^ 2)
        (jacobiThetaMeasure (1 / (4 * π * eps0 * d ^ 2 * lam))) P ∧
      ∫ ω, (∑' k : ℕ, Q_raw k ω / (d * ((k : ℝ) + 1)) ^ 2) ∂P = π / (24 * eps0 * lam * d ^ 2) ∧
      Var[fun ω ↦ ∑' k : ℕ, Q_raw k ω / (d * ((k : ℝ) + 1)) ^ 2; P] =
        π ^ 2 / (1440 * eps0 ^ 2 * lam ^ 2 * d ^ 4) := by
  have hres := hasLaw_and_moments_tsum_div_mul_nat_add_one_sq
    (by positivity : 0 < 4 * π * eps0 * lam) hd hind hQ
  have hpi : (π : ℝ) ≠ 0 := Real.pi_ne_zero
  rw [show 1 / (4 * π * eps0 * lam * d ^ 2) = 1 / (4 * π * eps0 * d ^ 2 * lam) by ring] at hres
  refine ⟨hres.1, ?_, ?_⟩
  · rw [hres.2.2.2.1]
    field_simp [hpi]
    ring
  · rw [hres.2.2.2.2]
    field_simp [hpi]
    ring

end ElectricField

end ProbabilityTheory

end Papers.arxiv_2111_05336

end

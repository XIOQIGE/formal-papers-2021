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

public import PaperLib.Statistics.Estimation.Empirical.EmpiricalMeasure
public import PaperLib.Statistics.GoodnessOfFit.RankedProbabilityScore
public import Mathlib.Probability.Moments.Basic
public import Papers.arxiv_2111_05336.JacobiThetaMoments

import PaperLib.Probability.Distributions.GammaConvolution
import TauCeti.Probability.Distributions.Exponential.Basic
import TauCeti.Probability.Moments.Determinacy
import TauCeti.Probability.Moments.LaplaceDeterminacy.Basic

/-!
# Moment Determinacy, Moment Generating Function, and Exact CDF Estimator

Formalization of Proposition `` (lines 212–219) and Proposition (Estimator,
lines 229–234) of Section 3 (``) of Caleb Deen Bastian, Grzegorz A. Rempala,
and Herschel Rabitz, *"The Jacobi theta distribution"*, `arXiv:2111.05336`, proved in Lean 4
under standard Lean axioms on canonical `Mathlib`, `TauCeti`, and `PaperLib` carriers.

## Main declarations

* **Moment determinacy and exact moment generating function (``, line 215)**:
  `ProbabilityTheory.eq_jacobiThetaMeasure_of_forall_integral_pow_eq`,
  `ProbabilityTheory.integrable_exp_mul_jacobiThetaMeasure_of_lt_inv`,
  `ProbabilityTheory.mgf_id_jacobiThetaMeasure_zero`,
  `ProbabilityTheory.mgf_id_jacobiThetaMeasure_of_neg`,
  `ProbabilityTheory.mgf_id_jacobiThetaMeasure_of_pos_lt_inv`,
  `ProbabilityTheory.not_integrable_exp_mul_jacobiThetaMeasure_of_inv_le`,
  `ProbabilityTheory.mgf_id_jacobiThetaMeasure_ne_laplace`.
* **Exact CDF parameter estimator (line 232)**:
  `ProbabilityTheory.jacobiThetaCDFReal_eq_one_div`,
  `ProbabilityTheory.strictAntiOn_jacobiThetaCDFReal_param`,
  `ProbabilityTheory.continuousOn_jacobiThetaCDFReal_param`,
  `ProbabilityTheory.existsUnique_jacobiThetaCDFReal_eq`,
  `ProbabilityTheory.empiricalCdf_eq_cdf_sampleEmpiricalMeasure`,
  `ProbabilityTheory.tendsto_empiricalCdf_atBot`,
  `ProbabilityTheory.tendsto_empiricalCdf_atTop`,
  `ProbabilityTheory.integral_empiricalCdf_eq_jacobiThetaCDFReal`.

## Source correspondence

* Proposition `` and moment determinacy (lines 212–215):
  `ProbabilityTheory.eq_jacobiThetaMeasure_of_forall_integral_pow_eq`,
  `ProbabilityTheory.integrable_exp_mul_jacobiThetaMeasure_of_lt_inv`,
  `ProbabilityTheory.mgf_id_jacobiThetaMeasure_zero`,
  `ProbabilityTheory.mgf_id_jacobiThetaMeasure_of_neg`,
  `ProbabilityTheory.mgf_id_jacobiThetaMeasure_of_pos_lt_inv`,
  `ProbabilityTheory.not_integrable_exp_mul_jacobiThetaMeasure_of_inv_le`,
  `ProbabilityTheory.mgf_id_jacobiThetaMeasure_ne_laplace`.
* Proposition (Estimator, line 232):
  `ProbabilityTheory.jacobiThetaCDFReal_eq_one_div`,
  `ProbabilityTheory.strictAntiOn_jacobiThetaCDFReal_param`,
  `ProbabilityTheory.existsUnique_jacobiThetaCDFReal_eq`,
  `Statistics.empiricalCdf` (from `PaperLib.Statistics.GoodnessOfFit.RankedProbabilityScore`),
  `ProbabilityTheory.empiricalCdf_eq_cdf_sampleEmpiricalMeasure`,
  `ProbabilityTheory.integral_empiricalCdf_eq_jacobiThetaCDFReal`.

## Source discrepancies

* **Proposition `` (line 215, moment generating function)**: the paper states
  `M(t) = F(t) < ∞` for all `t ∈ ℝ`, where `F(α) = E[exp (-α Nf)]` is the Laplace transform. In
  fact, `M(t) = E[exp (t Nf)]` is finite if and only if `t < m⁻¹` (with `M(0) = 1`,
  `M(t) = F(-t) = √(-t m) π csch (√(-t m) π)` for `t < 0`, and
  `M(t) = √(t m) π / sin (√(t m) π)` for `0 < t < m⁻¹`), diverges for all `t ≥ m⁻¹`
  (`ProbabilityTheory.not_integrable_exp_mul_jacobiThetaMeasure_of_inv_le`), and satisfies
  `M(t) ≠ F(t)` for every `t ≠ 0` (`ProbabilityTheory.mgf_id_jacobiThetaMeasure_ne_laplace`).
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal ProbabilityTheory Real Topology

namespace Papers.arxiv_2111_05336

namespace ProbabilityTheory

/-! ### 1. Moment generating function and moment determinacy (``, line 215) -/

section MomentGeneratingFunction

private lemma countableGammaConv_invSq_hyps {m : ℝ} (hm : 0 < m) :
    (∀ _k : ℕ, (0 : ℝ) < 1) ∧
      (∀ _k : ℕ, 0 < m / ((_k : ℝ) + 1) ^ 2) ∧
      Summable (fun k : ℕ ↦ (1 : ℝ) * (m / ((k : ℝ) + 1) ^ 2)) ∧
      (∀ k : ℕ, m / ((k : ℝ) + 1) ^ 2 ≤ m) := by
  refine ⟨fun _ ↦ zero_lt_one, fun _ ↦ by positivity, ?_, fun k ↦ ?_⟩
  · refine (Real.hasSum_one_div_nat_add_one_sq.summable.mul_left m).congr fun k ↦ ?_
    ring
  · have hk : (1 : ℝ) ≤ ((k : ℝ) + 1) ^ 2 := by
      have hk0 : (0 : ℝ) ≤ k := k.cast_nonneg
      nlinarith
    exact div_le_self hm.le hk

private lemma jacobiThetaMeasure_eq_countableGammaConv {m : ℝ} (hm : 0 < m) :
    jacobiThetaMeasure m =
      countableGammaConv (fun _ : ℕ ↦ (1 : ℝ)) (fun k : ℕ ↦ m / ((k : ℝ) + 1) ^ 2) := by
  rcases countableGammaConv_invSq_hyps hm with ⟨hb, hc, hsum, _⟩
  let γ := countableGammaConv (fun _ : ℕ ↦ (1 : ℝ)) (fun k : ℕ ↦ m / ((k : ℝ) + 1) ^ 2)
  have hη_prob : IsProbabilityMeasure (jacobiThetaMeasure m) :=
    isProbabilityMeasure_jacobiThetaMeasure hm
  have hγ_prob : IsProbabilityMeasure γ := isProbabilityMeasure_countableGammaConv hb hc hsum
  have hη0 : ∀ᵐ x ∂jacobiThetaMeasure m, 0 ≤ x :=
    (ae_pos_jacobiThetaMeasure hm).mono fun _ hx ↦ hx.le
  have hγ0 : ∀ᵐ x ∂γ, 0 ≤ x := by
    rw [ae_iff, show {x : ℝ | ¬0 ≤ x} = Iio 0 by ext x; simp]
    exact measure_mono_null Iio_subset_Iic_self (countableGammaConv_Iic_zero hb hc hsum)
  let μ₁ : Measure ℝ≥0 := (jacobiThetaMeasure m).map Real.toNNReal
  let μ₂ : Measure ℝ≥0 := γ.map Real.toNNReal
  have hμ₁_prob : IsProbabilityMeasure μ₁ :=
    (Measure.isProbabilityMeasure_map_iff measurable_real_toNNReal.aemeasurable).mpr inferInstance
  have hμ₂_prob : IsProbabilityMeasure μ₂ :=
    (Measure.isProbabilityMeasure_map_iff measurable_real_toNNReal.aemeasurable).mpr inferInstance
  have hμ_eq : μ₁ = μ₂ := by
    refine TauCeti.Measure.ext_of_forall_integral_exp_neg_mul_eq fun t ht ↦ ?_
    have hexp_meas1 : AEStronglyMeasurable (fun y : ℝ≥0 ↦ Real.exp (-t * (y : ℝ))) μ₁ :=
      (Real.continuous_exp.measurable.comp
        (measurable_const.mul measurable_coe_nnreal_real)).aestronglyMeasurable
    have hexp_meas2 : AEStronglyMeasurable (fun y : ℝ≥0 ↦ Real.exp (-t * (y : ℝ))) μ₂ :=
      (Real.continuous_exp.measurable.comp
        (measurable_const.mul measurable_coe_nnreal_real)).aestronglyMeasurable
    have hint1 :
        ∫ y : ℝ≥0, Real.exp (-t * (y : ℝ)) ∂μ₁ =
          ∫ x : ℝ, Real.exp (-t * x) ∂jacobiThetaMeasure m := by
      dsimp [μ₁]
      rw [integral_map measurable_real_toNNReal.aemeasurable hexp_meas1]
      refine integral_congr_ae ?_
      filter_upwards [hη0] with x hx
      rw [Real.coe_toNNReal _ hx]
    have hint2 :
        ∫ y : ℝ≥0, Real.exp (-t * (y : ℝ)) ∂μ₂ =
          ∫ x : ℝ, Real.exp (-t * x) ∂γ := by
      dsimp [μ₂]
      rw [integral_map measurable_real_toNNReal.aemeasurable hexp_meas2]
      refine integral_congr_ae ?_
      filter_upwards [hγ0] with x hx
      rw [Real.coe_toNNReal _ hx]
    rw [hint1, hint2]
    rcases eq_or_lt_of_le ht with rfl | ht_pos
    · simp
    · have hlap_γ :
          ∫ x : ℝ, Real.exp (-t * x) ∂γ =
            Real.exp (∑' k : ℕ, -(1 : ℝ) * Real.log (1 + t * (m / ((k : ℝ) + 1) ^ 2))) := by
        have heq : (fun x : ℝ ↦ Real.exp (-t * x)) = fun x : ℝ ↦ Real.exp (-(t * x)) := by
          funext x; ring_nf
        rw [heq]
        exact laplace_countableGammaConv hb hc hsum ht_pos.le
      rw [integral_exp_neg_mul_jacobiThetaMeasure hm ht_pos, hlap_γ]
      let a : ℕ → ℝ := fun k ↦ (1 + t * m / ((k : ℝ) + 1) ^ 2)⁻¹
      have ha_pos : ∀ k : ℕ, 0 < a k := fun k ↦ by dsimp [a]; positivity
      have hterm :
          (fun k : ℕ ↦ -(1 : ℝ) * Real.log (1 + t * (m / ((k : ℝ) + 1) ^ 2))) =
            fun k : ℕ ↦ Real.log (a k) := by
        funext k
        dsimp [a]
        rw [Real.log_inv, mul_div_assoc]
        ring
      have hprod := Real.hasProd_inv_one_add_mul_div_nat_add_one_sq ht_pos hm
      have hsum_log : Summable fun k : ℕ ↦ Real.log (a k) := by
        have hpos_step : Summable fun k : ℕ ↦ t * m / ((k : ℝ) + 1) ^ 2 :=
          (Real.hasSum_one_div_nat_add_one_sq.summable.mul_left (t * m)).congr fun k ↦ by ring
        have hneg_sum : Summable fun k : ℕ ↦ -Real.log (a k) := by
          refine Summable.of_nonneg_of_le (fun k ↦ ?_) (fun k ↦ ?_) hpos_step
          · dsimp [a]
            rw [Real.log_inv, neg_neg]
            have h0 : 0 ≤ t * m / ((k : ℝ) + 1) ^ 2 := by positivity
            exact Real.log_nonneg (le_add_of_nonneg_right h0)
          · dsimp [a]
            rw [Real.log_inv, neg_neg]
            linarith [Real.log_le_sub_one_of_pos
              (by positivity : 0 < 1 + t * m / ((k : ℝ) + 1) ^ 2)]
        simpa using hneg_sum.neg
      have hfun : (fun k : ℕ ↦ Real.exp (Real.log (a k))) = a :=
        funext fun k ↦ Real.exp_log (ha_pos k)
      have hprod_exp : HasProd a (Real.exp (∑' k : ℕ, Real.log (a k))) := by
        have h1 := hsum_log.hasSum.exp
        rw [← Real.exp_eq_exp_ℝ] at h1
        simpa [Function.comp_def, hfun] using h1
      rw [hterm]
      exact (hprod_exp.unique hprod).symm
  have hmap_back (ν : Measure ℝ) (hν : ∀ᵐ x ∂ν, 0 ≤ x) :
      (ν.map Real.toNNReal).map ((↑) : ℝ≥0 → ℝ) = ν := by
    rw [Measure.map_map measurable_coe_nnreal_real measurable_real_toNNReal]
    have hae_id : (NNReal.toReal ∘ Real.toNNReal) =ᵐ[ν] id :=
      hν.mono fun x hx ↦ Real.coe_toNNReal x hx
    rw [Measure.map_congr hae_id, Measure.map_id]
  dsimp [γ] at hγ0
  rw [← hmap_back (jacobiThetaMeasure m) hη0, ← hmap_back _ hγ0]
  exact congrArg (Measure.map ((↑) : ℝ≥0 → ℝ)) hμ_eq

/-- **Exponential integrability on `(-∞, m⁻¹)` (``, line 215)**: for `0 < m` and
every `t < m⁻¹`, `x ↦ exp (t * x)` is integrable against `jacobiThetaMeasure m`. -/
theorem integrable_exp_mul_jacobiThetaMeasure_of_lt_inv {m t : ℝ} (hm : 0 < m) (ht : t < m⁻¹) :
    Integrable (fun x : ℝ ↦ Real.exp (t * x)) (jacobiThetaMeasure m) := by
  rcases countableGammaConv_invSq_hyps hm with ⟨hb, hc, hsum, hmax⟩
  rw [jacobiThetaMeasure_eq_countableGammaConv hm]
  have hmgf := mgf_id_countableGammaConv hb hc hsum hm hmax ht
  by_contra hnot
  have hnot' : t ∉ integrableExpSet id
      (countableGammaConv (fun _ : ℕ ↦ (1 : ℝ)) (fun k : ℕ ↦ m / ((k : ℝ) + 1) ^ 2)) := hnot
  rw [mgf_undef hnot'] at hmgf
  exact (Real.exp_pos _).ne' hmgf.symm

/-- **Moment determinacy (``, line 212)**: for `0 < m`, any measure `ν` on `ℝ`
having the same moments of all orders as `jacobiThetaMeasure m` equals `jacobiThetaMeasure m`. -/
theorem eq_jacobiThetaMeasure_of_forall_integral_pow_eq {m : ℝ} (hm : 0 < m)
    {ν : Measure ℝ}
    (hmom : ∀ n : ℕ, ∫ x : ℝ, x ^ n ∂ν = ∫ x : ℝ, x ^ n ∂jacobiThetaMeasure m) :
    ν = jacobiThetaMeasure m := by
  have _ : IsProbabilityMeasure (jacobiThetaMeasure m) := isProbabilityMeasure_jacobiThetaMeasure hm
  have hν_univ : ν univ = 1 := by
    have h0 := hmom 0
    simp only [pow_zero, integral_const, smul_eq_mul, mul_one, Measure.real, measure_univ,
      ENNReal.toReal_one] at h0
    have hnt : ν univ ≠ ⊤ := fun h ↦ by simp [h] at h0
    simpa [ENNReal.ofReal_toReal hnt] using congrArg ENNReal.ofReal h0
  have _ : IsProbabilityMeasure ν := ⟨hν_univ⟩
  have hpos_mom (k : ℕ) : 0 < ∫ x : ℝ, x ^ (2 * k) ∂jacobiThetaMeasure m := by
    rcases eq_or_ne k 0 with rfl | hk
    · simp
    · refine (integral_pos_iff_support_of_nonneg_ae (ae_of_all _ fun x ↦ by
          rw [pow_mul]; exact pow_nonneg (sq_nonneg x) k)
        (integrable_pow_jacobiThetaMeasure hm (2 * k))).mpr ?_
      have hsub : {x : ℝ | 0 < x} ⊆ Function.support (fun x : ℝ ↦ x ^ (2 * k)) := by
        intro x (hx : 0 < x)
        exact (pow_pos hx (2 * k)).ne'
      have hpos_meas : 0 < jacobiThetaMeasure m {x : ℝ | 0 < x} := by
        have hcomp : jacobiThetaMeasure m {x : ℝ | 0 < x}ᶜ = 0 :=
          ae_iff.mp (ae_pos_jacobiThetaMeasure hm)
        have huniv : jacobiThetaMeasure m {x : ℝ | 0 < x} +
            jacobiThetaMeasure m {x : ℝ | 0 < x}ᶜ = 1 :=
          (measure_add_measure_compl measurableSet_Ioi).trans measure_univ
        rw [hcomp, add_zero] at huniv
        rw [huniv]
        exact zero_lt_one
      exact lt_of_lt_of_le hpos_meas (measure_mono hsub)
  have h_even_int (k : ℕ) : Integrable (fun x : ℝ ↦ x ^ (2 * k)) ν := by
    by_contra hnot
    have h0 : ∫ x : ℝ, x ^ (2 * k) ∂ν = 0 := integral_undef hnot
    linarith [hpos_mom k, hmom (2 * k)]
  let a : ℝ := (2 * (m * π ^ 2 / 6))⁻¹
  have ha : 0 < a := by positivity
  have h_even_sum (y : ℝ) :
      HasSum (fun j : ℕ ↦ 2 * (y ^ (2 * j) / ((2 * j).factorial : ℝ)))
        (Real.exp y + Real.exp (-y)) := by
    let g : ℕ → ℝ := fun n ↦ y ^ n / (n.factorial : ℝ) + (-y) ^ n / (n.factorial : ℝ)
    have h1 : HasSum (fun n : ℕ ↦ y ^ n / (n.factorial : ℝ)) (Real.exp y) := by
      simpa only [← Real.exp_eq_exp_ℝ] using NormedSpace.expSeries_div_hasSum_exp y
    have h2 : HasSum (fun n : ℕ ↦ (-y) ^ n / (n.factorial : ℝ)) (Real.exp (-y)) := by
      simpa only [← Real.exp_eq_exp_ℝ] using NormedSpace.expSeries_div_hasSum_exp (-y)
    have hg : HasSum g (Real.exp y + Real.exp (-y)) := h1.add h2
    have he := hg.summable.comp_injective (mul_right_injective₀ (two_ne_zero' ℕ))
    have ho := hg.summable.comp_injective
      ((add_left_injective 1).comp (mul_right_injective₀ (two_ne_zero' ℕ)))
    have h_eo := he.hasSum.even_add_odd ho.hasSum
    have h_even_eq : (fun j : ℕ ↦ g (2 * j)) =
        fun j : ℕ ↦ 2 * (y ^ (2 * j) / ((2 * j).factorial : ℝ)) := by
      funext j
      dsimp [g]
      rw [neg_pow, Even.neg_one_pow ⟨j, by ring⟩, one_mul]
      ring
    have h_odd_eq : (fun j : ℕ ↦ g (2 * j + 1)) = fun _ ↦ 0 := by
      funext j
      dsimp [g]
      rw [neg_pow, Odd.neg_one_pow ⟨j, rfl⟩, neg_one_mul]
      ring
    have h_sum_ev : HasSum (fun j : ℕ ↦ 2 * (y ^ (2 * j) / ((2 * j).factorial : ℝ)))
        (∑' j : ℕ, (g ∘ fun x ↦ 2 * x) j) := by
      simpa only [Function.comp_def, h_even_eq] using he.hasSum
    have h_sum_odd : (∑' j : ℕ, (g ∘ (fun x ↦ x + 1) ∘ fun x ↦ 2 * x) j) = 0 := by
      have h0 : (g ∘ (fun x ↦ x + 1) ∘ fun x ↦ 2 * x) = fun _ ↦ 0 := h_odd_eq
      rw [h0, tsum_zero]
    rw [h_sum_odd, add_zero] at h_eo
    rw [hg.unique h_eo]
    exact h_sum_ev
  have hν_exp : ∃ a₀ : ℝ, 0 < a₀ ∧ Integrable (fun x : ℝ ↦ Real.exp (a₀ * |x|)) ν := by
    refine ⟨a, ha, ?_⟩
    refine ⟨(Real.continuous_exp.measurable.comp
        (measurable_const.mul continuous_abs.measurable)).aestronglyMeasurable, ?_⟩
    have hle_pt (x : ℝ) :
        ENNReal.ofReal (Real.exp (a * |x|)) ≤
          ∑' j : ℕ, ENNReal.ofReal (2 * ((a * x) ^ (2 * j) / ((2 * j).factorial : ℝ))) := by
      have h_real : Real.exp (a * |x|) ≤
          ∑' j : ℕ, 2 * ((a * x) ^ (2 * j) / ((2 * j).factorial : ℝ)) := by
        rw [(h_even_sum (a * x)).tsum_eq]
        rcases abs_choice x with h | h <;> rw [h]
        · linarith [Real.exp_pos (-(a * x))]
        · rw [mul_neg]
          linarith [Real.exp_pos (a * x)]
      have hnn (j : ℕ) : 0 ≤ 2 * ((a * x) ^ (2 * j) / ((2 * j).factorial : ℝ)) := by
        refine mul_nonneg zero_le_two (div_nonneg ?_ (Nat.cast_nonneg _))
        rw [pow_mul]
        exact pow_nonneg (sq_nonneg _) j
      rw [← ENNReal.ofReal_tsum_of_nonneg hnn (h_even_sum (a * x)).summable]
      exact ENNReal.ofReal_le_ofReal h_real
    have hterm_meas (j : ℕ) :
        Measurable fun x : ℝ ↦ ENNReal.ofReal (2 * ((a * x) ^ (2 * j) / ((2 * j).factorial : ℝ))) :=
      (measurable_const.mul (((measurable_const.mul measurable_id).pow_const _).div_const
        _)).ennreal_ofReal
    have h_eNorm : (fun x : ℝ ↦ ‖Real.exp (a * |x|)‖ₑ) =
        fun x : ℝ ↦ ENNReal.ofReal (Real.exp (a * |x|)) := by
      funext x
      rw [Real.eNorm_eq_ofReal_abs, abs_of_pos (Real.exp_pos _)]
    have h_geom_sum : Summable fun j : ℕ ↦ 2 * (1 / 2 : ℝ) ^ (2 * j) := by
      refine ((summable_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 4)
        (by norm_num : (1 / 4 : ℝ) < 1)).mul_left 2).congr fun j ↦ ?_
      rw [pow_mul]
      norm_num
    have h_bound :
        (∑' j : ℕ, ∫⁻ x : ℝ,
            ENNReal.ofReal (2 * ((a * x) ^ (2 * j) / ((2 * j).factorial : ℝ))) ∂ν) ≤
          ∑' j : ℕ, ENNReal.ofReal (2 * (1 / 2 : ℝ) ^ (2 * j)) := by
      refine tsum_le_tsum fun j ↦ ?_
      have h_eq_fn : (fun x : ℝ ↦ 2 * ((a * x) ^ (2 * j) / ((2 * j).factorial : ℝ))) =
          fun x : ℝ ↦ (2 * a ^ (2 * j) / ((2 * j).factorial : ℝ)) * x ^ (2 * j) := by
        funext x
        rw [mul_pow]
        ring
      have h_int_j :
          Integrable (fun x : ℝ ↦ 2 * ((a * x) ^ (2 * j) / ((2 * j).factorial : ℝ))) ν := by
        rw [h_eq_fn]
        exact (h_even_int j).const_mul _
      have h_nn_j : ∀ x : ℝ, 0 ≤ 2 * ((a * x) ^ (2 * j) / ((2 * j).factorial : ℝ)) := fun x ↦ by
        refine mul_nonneg zero_le_two (div_nonneg ?_ (Nat.cast_nonneg _))
        rw [pow_mul]
        exact pow_nonneg (sq_nonneg _) j
      rw [← ofReal_integral_eq_lintegral_ofReal h_int_j (ae_of_all _ h_nn_j)]
      refine ENNReal.ofReal_le_ofReal ?_
      rw [h_eq_fn, integral_const_mul, hmom (2 * j)]
      have h_le_mom := integral_pow_jacobiThetaMeasure_le hm (2 * j)
      have h_coeff_nn : 0 ≤ 2 * a ^ (2 * j) / ((2 * j).factorial : ℝ) := by positivity
      calc
        2 * a ^ (2 * j) / ((2 * j).factorial : ℝ) * ∫ x : ℝ, x ^ (2 * j) ∂jacobiThetaMeasure m
          ≤ 2 * a ^ (2 * j) / ((2 * j).factorial : ℝ) *
              (((2 * j).factorial : ℝ) * (m * (π ^ 2 / 6)) ^ (2 * j)) :=
            mul_le_mul_of_nonneg_left h_le_mom h_coeff_nn
        _ = 2 * (a * (m * (π ^ 2 / 6))) ^ (2 * j) := by
            have hfac_ne : ((2 * j).factorial : ℝ) ≠ 0 :=
              Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
            rw [mul_pow, mul_pow]
            field_simp [hfac_ne]
            ring
        _ = 2 * (1 / 2 : ℝ) ^ (2 * j) := by
            have ha_mul : a * (m * (π ^ 2 / 6)) = 1 / 2 := by
              dsimp [a]
              have hpi : (π : ℝ) ≠ 0 := Real.pi_ne_zero
              field_simp [hm.ne', hpi]
            rw [ha_mul]
    rw [HasFiniteIntegral, h_eNorm]
    refine (lintegral_mono hle_pt).trans_lt ?_
    rw [lintegral_tsum fun j ↦ (hterm_meas j).aemeasurable]
    exact h_bound.trans_lt h_geom_sum.tsum_ofReal_lt_top
  have hμ_exp : ∃ a : ℝ, 0 < a ∧ Integrable (fun x : ℝ ↦ Real.exp (a * |x|))
      (jacobiThetaMeasure m) := by
    refine ⟨(2 * m)⁻¹, by positivity, ?_⟩
    have hlt : (2 * m)⁻¹ < m⁻¹ := inv_strictAnti₀ hm (by linarith)
    refine (integrable_exp_mul_jacobiThetaMeasure_of_lt_inv hm hlt).congr ?_
    filter_upwards [ae_pos_jacobiThetaMeasure hm] with x hx
    rw [abs_of_pos hx]
  exact TauCeti.Measure.ext_of_forall_integral_pow_eq_of_exists_integrable_exp hν_exp hμ_exp hmom

/-- **Moment generating function at `t = 0`**: `mgf id (jacobiThetaMeasure m) 0 = 1` for `0 < m`. -/
theorem mgf_id_jacobiThetaMeasure_zero {m : ℝ} (hm : 0 < m) :
    mgf id (jacobiThetaMeasure m) 0 = 1 := by
  have _ : IsProbabilityMeasure (jacobiThetaMeasure m) := isProbabilityMeasure_jacobiThetaMeasure hm
  simp

/-- **Moment generating function for `t < 0` (``, line 215)**: for `0 < m` and
`t < 0`, `mgf id (jacobiThetaMeasure m) t = √(-t * m) * π * csch (√(-t * m) * π)`. -/
theorem mgf_id_jacobiThetaMeasure_of_neg {m t : ℝ} (hm : 0 < m) (ht : t < 0) :
    mgf id (jacobiThetaMeasure m) t =
      √(-t * m) * π * Real.csch (√(-t * m) * π) := by
  rw [mgf]
  simp only [id_eq]
  have heq : (fun x : ℝ ↦ Real.exp (t * x)) = fun x : ℝ ↦ Real.exp (-(-t) * x) := by
    funext x; ring_nf
  rw [heq, integral_exp_neg_mul_jacobiThetaMeasure hm (neg_pos.mpr ht)]

/-- **Moment generating function for `0 < t < m⁻¹` (``, line 215)**: for
`0 < m` and `0 < t < m⁻¹`, `mgf id (jacobiThetaMeasure m) t = √(t * m) * π / sin (√(t * m) * π)`. -/
theorem mgf_id_jacobiThetaMeasure_of_pos_lt_inv {m t : ℝ} (hm : 0 < m)
    (ht0 : 0 < t) (ht : t < m⁻¹) :
    mgf id (jacobiThetaMeasure m) t =
      √(t * m) * π / Real.sin (√(t * m) * π) := by
  rcases countableGammaConv_invSq_hyps hm with ⟨hb, hc, hsum, hmax⟩
  rw [jacobiThetaMeasure_eq_countableGammaConv hm, mgf_id_countableGammaConv hb hc hsum hm hmax ht]
  have htm : t * m < 1 := by
    rw [← lt_div_iff₀ hm, one_div]
    exact ht
  let a : ℕ → ℝ := fun k ↦ (1 - t * m / ((k : ℝ) + 1) ^ 2)⁻¹
  have hsub_pos : ∀ k : ℕ, 0 < 1 - t * m / ((k : ℝ) + 1) ^ 2 := fun k ↦ by
    have hk : (1 : ℝ) ≤ ((k : ℝ) + 1) ^ 2 := by
      have hk0 : (0 : ℝ) ≤ k := k.cast_nonneg
      nlinarith
    have hdiv : t * m / ((k : ℝ) + 1) ^ 2 ≤ t * m := div_le_self (mul_pos ht0 hm).le hk
    linarith
  have ha_pos : ∀ k : ℕ, 0 < a k := fun k ↦ inv_pos.mpr (hsub_pos k)
  have hterm :
      (fun k : ℕ ↦ -(1 : ℝ) * Real.log (1 - m / ((k : ℝ) + 1) ^ 2 * t)) =
        fun k : ℕ ↦ Real.log (a k) := by
    funext k
    dsimp [a]
    rw [Real.log_inv]
    have hmul : m / ((k : ℝ) + 1) ^ 2 * t = t * m / ((k : ℝ) + 1) ^ 2 := by ring
    rw [hmul]
    ring
  have hprod := Real.hasProd_inv_one_sub_mul_div_nat_add_one_sq ht0 hm htm
  have hsum_log : Summable fun k : ℕ ↦ Real.log (a k) := by
    have hpos_step : Summable fun k : ℕ ↦ 2 * (t * m) / ((k : ℝ) + 1) ^ 2 :=
      (Real.hasSum_one_div_nat_add_one_sq.summable.mul_left (2 * (t * m))).congr fun k ↦ by ring
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp
      ((Real.hasSum_one_div_nat_add_one_sq.summable.mul_left (t * m)).tendsto_atTop_zero)
      (1 / 2) (by norm_num)
    rw [← summable_nat_add_iff N] at hpos_step ⊢
    refine Summable.of_nonneg_of_le (fun k ↦ ?_) (fun k ↦ ?_) hpos_step
    · dsimp [a]
      refine Real.log_nonneg ?_
      rw [one_le_inv₀ (hsub_pos (k + N))]
      have h0 : 0 ≤ t * m / (((k + N : ℕ) : ℝ) + 1) ^ 2 := by positivity
      linarith
    · dsimp [a]
      have hu_lt : t * m / (((k + N : ℕ) : ℝ) + 1) ^ 2 < 1 / 2 := by
        have hkN := hN (k + N) (Nat.le_add_left N k)
        rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hkN
        convert hkN using 1
        push_cast
        ring
      have ha_le : (1 - t * m / (((k + N : ℕ) : ℝ) + 1) ^ 2)⁻¹ ≤
          1 + 2 * (t * m) / (((k + N : ℕ) : ℝ) + 1) ^ 2 := by
        rw [inv_le_comm₀ (hsub_pos (k + N)) (by positivity)]
        set u := t * m / (((k + N : ℕ) : ℝ) + 1) ^ 2
        have hmul_eq : 2 * (t * m) / (((k + N : ℕ) : ℝ) + 1) ^ 2 = 2 * u := by dsimp [u]; ring
        rw [hmul_eq]
        by_contra hlt_inv
        push Not at hlt_inv
        have hmul_lt := mul_lt_mul_of_pos_right hlt_inv (by positivity : 0 < 1 + 2 * u)
        rw [inv_mul_cancel₀ (by positivity)] at hmul_lt
        have hu0 : 0 ≤ u := by dsimp [u]; positivity
        nlinarith
      linarith [Real.log_le_sub_one_of_pos (ha_pos (k + N))]
  have hfun : (fun k : ℕ ↦ Real.exp (Real.log (a k))) = a :=
    funext fun k ↦ Real.exp_log (ha_pos k)
  have hprod_exp : HasProd a (Real.exp (∑' k : ℕ, Real.log (a k))) := by
    have h1 := hsum_log.hasSum.exp
    rw [← Real.exp_eq_exp_ℝ] at h1
    simpa [Function.comp_def, hfun] using h1
  rw [hterm]
  exact hprod_exp.unique hprod

/-- **Exact divergence threshold (``, line 215)**: for `0 < m` and `m⁻¹ ≤ t`,
`x ↦ exp (t * x)` is not integrable against `jacobiThetaMeasure m` (refuting the paper's claim
that `M(t) < ∞` for all `t ∈ ℝ`). -/
theorem not_integrable_exp_mul_jacobiThetaMeasure_of_inv_le {m t : ℝ}
    (hm : 0 < m) (ht : m⁻¹ ≤ t) :
    ¬ Integrable (fun x : ℝ ↦ Real.exp (t * x)) (jacobiThetaMeasure m) := by
  intro hint
  have hlaw := hasLaw_iidExp_tsum_jacobiTheta hm
  rw [← hlaw.map_eq] at hint
  have hint_P :
      Integrable (fun ω : iidExpSpace ↦
        Real.exp (t * ∑' k : ℕ, iidExpCoord k ω / ((k : ℝ) + 1) ^ 2)) (iidExpMeasure m⁻¹) :=
    (integrable_map_measure
      (Real.continuous_exp.measurable.comp
        (measurable_const.mul measurable_id)).aestronglyMeasurable
      hlaw.aemeasurable).mp hint
  have hr : 0 < m⁻¹ := inv_pos.mpr hm
  let _ : IsProbabilityMeasure (iidExpMeasure m⁻¹) := isProbabilityMeasure_iidExpMeasure_of_pos hr
  have hae_pos : ∀ᵐ ω ∂iidExpMeasure m⁻¹, ∀ k : ℕ, 0 ≤ iidExpCoord k ω :=
    ae_all_iff.mpr fun k ↦
      (TauCeti.Probability.ae_pos_of_hasLaw_expMeasure (hasLaw_iidExpCoord hr k)).mono
        fun _ h ↦ h.le
  have hdom : Summable fun k : ℕ ↦
      (∫ ω : iidExpSpace, ‖iidExpCoord k ω‖ ∂(iidExpMeasure m⁻¹)) *
        |1 / ((k : ℝ) + 1) ^ 2| := by
    refine (Real.hasSum_one_div_nat_add_one_sq.summable.mul_left m).congr fun k ↦ ?_
    have hlaw_k := hasLaw_iidExpCoord hr k
    have hae_n :
        (fun ω : iidExpSpace ↦ ‖iidExpCoord k ω‖) =ᵐ[iidExpMeasure m⁻¹]
          fun ω ↦ iidExpCoord k ω := by
      filter_upwards [TauCeti.Probability.ae_pos_of_hasLaw_expMeasure hlaw_k] with ω hω
      exact Real.norm_of_nonneg hω.le
    have hm1 : ∫ ω : iidExpSpace, iidExpCoord k ω ∂(iidExpMeasure m⁻¹) = m := by
      have heq : ∫ ω : iidExpSpace, iidExpCoord k ω ∂(iidExpMeasure m⁻¹) =
          ∫ z : ℝ, z ∂expMeasure m⁻¹ := by
        rw [← hlaw_k.map_eq]
        exact (integral_map (measurable_iidExpCoord k).aemeasurable
          measurable_id.aestronglyMeasurable).symm
      rw [heq, TauCeti.Probability.integral_id_expMeasure hr, inv_inv]
    rw [integral_congr_ae hae_n, hm1, abs_of_nonneg (by positivity)]
  have hsumm : ∀ᵐ ω ∂iidExpMeasure m⁻¹,
      Summable fun k : ℕ ↦ iidExpCoord k ω / ((k : ℝ) + 1) ^ 2 := by
    have hint_t := iIndepFun.integrable_tsum_fixedAtomRandomMeasure
      (fun k : ℕ ↦ (k : ℝ) + 1) measurable_iidExpCoord (iIndepFun_iidExpCoord hr)
      (fun k ↦ by
        have hlaw_k := hasLaw_iidExpCoord hr k
        have h1 : Integrable (fun z : ℝ ↦ z ^ 1) (expMeasure m⁻¹) :=
          TauCeti.Probability.integrable_pow_expMeasure hr 1
        rw [← hlaw_k.map_eq] at h1
        have h2 := (integrable_map_measure (continuous_pow 1).aestronglyMeasurable
          hlaw_k.aemeasurable).mp h1
        exact h2.congr (Filter.Eventually.of_forall fun ω ↦ pow_one _))
      (fun x : ℝ ↦ 1 / x ^ 2) hdom
    filter_upwards [hint_t.1] with ω hω
    exact hω.congr fun k ↦ by ring
  have hae_le :
      ∀ᵐ ω ∂iidExpMeasure m⁻¹,
        Real.exp (t * iidExpCoord 0 ω) ≤
          Real.exp (t * ∑' k : ℕ, iidExpCoord k ω / ((k : ℝ) + 1) ^ 2) := by
    filter_upwards [hae_pos, hsumm] with ω hω hsum
    have hle0 : iidExpCoord 0 ω ≤ ∑' k : ℕ, iidExpCoord k ω / ((k : ℝ) + 1) ^ 2 := by
      simpa using hsum.le_tsum 0 fun k _ ↦ div_nonneg (hω k) (sq_nonneg _)
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hle0 (hr.le.trans ht))
  have hint0_P :
      Integrable (fun ω : iidExpSpace ↦ Real.exp (t * iidExpCoord 0 ω)) (iidExpMeasure m⁻¹) := by
    refine hint_P.mono'
      (Real.continuous_exp.measurable.comp
        (measurable_const.mul (measurable_iidExpCoord 0))).aestronglyMeasurable ?_
    filter_upwards [hae_le] with ω hle
    rw [Real.norm_of_nonneg (Real.exp_pos _).le]
    exact hle
  have hlaw0 := hasLaw_iidExpCoord hr 0
  have hint0 : Integrable (fun z : ℝ ↦ Real.exp (t * z)) (expMeasure m⁻¹) := by
    rw [← hlaw0.map_eq]
    exact (integrable_map_measure
      (Real.continuous_exp.measurable.comp
        (measurable_const.mul measurable_id)).aestronglyMeasurable
      hlaw0.aemeasurable).mpr hint0_P
  have hlt : t < m⁻¹ := (TauCeti.Probability.integrable_exp_mul_expMeasure_iff hr).mp hint0
  linarith

/-- **Refutation of `M(t) = F(t)` for `t ≠ 0` (``, line 215)**: for `0 < m` and
every `t ≠ 0`, the moment generating function `mgf id (jacobiThetaMeasure m) t` differs from the
Laplace transform `∫ x, exp (-t * x) ∂jacobiThetaMeasure m`. -/
theorem mgf_id_jacobiThetaMeasure_ne_laplace {m t : ℝ} (hm : 0 < m) (ht : t ≠ 0) :
    mgf id (jacobiThetaMeasure m) t ≠
      ∫ x : ℝ, Real.exp (-t * x) ∂jacobiThetaMeasure m := by
  have hsinh {w : ℝ} (hw : 0 < w) : w < Real.sinh w := by
    have h3 : 1 + w + w ^ 2 / 2 ≤ Real.exp w := by
      have hs := Real.sum_le_exp_of_nonneg hw.le 3
      simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial,
        Nat.cast_one, pow_zero, pow_one, div_one] at hs
      linarith
    have hsq : 1 + 2 * w * Real.exp w < (Real.exp w) ^ 2 := by
      have hw4 : 0 < w ^ 4 := pow_pos hw 4
      nlinarith [sq_pos_of_pos hw]
    have hmul : Real.exp (-w) + 2 * w < Real.exp w := by
      have hpos := Real.exp_pos w
      have hlt := mul_lt_mul_of_pos_right hsq (inv_pos.mpr hpos)
      rw [Real.exp_neg]
      have h1 : (1 + 2 * w * Real.exp w) * (Real.exp w)⁻¹ = (Real.exp w)⁻¹ + 2 * w := by
        field_simp [hpos.ne']
      have h2 : (Real.exp w) ^ 2 * (Real.exp w)⁻¹ = Real.exp w := by
        field_simp [hpos.ne']
      linarith
    rw [Real.sinh_eq]
    linarith
  have hcsch_pos {w : ℝ} (hw : 0 < w) : 0 < Real.csch w := by
    rw [Real.csch_def]
    exact inv_pos.mpr (hw.trans (hsinh hw))
  have hcsch_lt_one {w : ℝ} (hw : 0 < w) : w * Real.csch w < 1 := by
    rw [Real.csch_def, ← div_eq_mul_inv, div_lt_one (hw.trans (hsinh hw))]
    exact hsinh hw
  rcases lt_or_gt_of_ne ht with ht_neg | ht_pos
  · rw [mgf_id_jacobiThetaMeasure_of_neg hm ht_neg]
    have htm : 0 < -t * m := mul_pos (neg_pos.mpr ht_neg) hm
    have hw_pos : 0 < √(-t * m) * π := mul_pos (Real.sqrt_pos.mpr htm) Real.pi_pos
    have hlt1 : √(-t * m) * π * Real.csch (√(-t * m) * π) < 1 := hcsch_lt_one hw_pos
    by_cases hint : Integrable (fun x : ℝ ↦ Real.exp (-t * x)) (jacobiThetaMeasure m)
    · have _ : IsProbabilityMeasure (jacobiThetaMeasure m) :=
        isProbabilityMeasure_jacobiThetaMeasure hm
      have hge1 : (1 : ℝ) ≤ ∫ x : ℝ, Real.exp (-t * x) ∂jacobiThetaMeasure m := by
        have h1 : (∫ _ : ℝ, (1 : ℝ) ∂jacobiThetaMeasure m) = 1 := by simp
        rw [← h1]
        refine integral_mono_ae (integrable_const 1) hint ?_
        filter_upwards [ae_pos_jacobiThetaMeasure hm] with x hx
        exact Real.one_le_exp (mul_nonneg (neg_nonneg.mpr ht_neg.le) hx.le)
      linarith
    · rw [integral_undef hint]
      exact (mul_pos hw_pos (hcsch_pos hw_pos)).ne'
  · rw [integral_exp_neg_mul_jacobiThetaMeasure hm ht_pos]
    by_cases hlt_inv : t < m⁻¹
    · rw [mgf_id_jacobiThetaMeasure_of_pos_lt_inv hm ht_pos hlt_inv]
      have hw_pos : 0 < √(t * m) * π := by positivity
      have htm : t * m < 1 := by
        rw [← lt_div_iff₀ hm, one_div]
        exact hlt_inv
      have hsqrt_lt : √(t * m) < 1 := by
        rw [show (1 : ℝ) = √1 by simp]
        exact Real.sqrt_lt_sqrt (mul_pos ht_pos hm).le htm
      have hw_lt_pi : √(t * m) * π < π := mul_lt_of_lt_one_left Real.pi_pos hsqrt_lt
      have hsin_pos : 0 < Real.sin (√(t * m) * π) := Real.sin_pos_of_pos_of_lt_pi hw_pos hw_lt_pi
      have hgt1 : 1 < √(t * m) * π / Real.sin (√(t * m) * π) :=
        (one_lt_div hsin_pos).mpr (Real.sin_lt hw_pos)
      have hlt1 : √(t * m) * π * Real.csch (√(t * m) * π) < 1 := hcsch_lt_one hw_pos
      linarith
    · push Not at hlt_inv
      have hnot : t ∉ integrableExpSet id (jacobiThetaMeasure m) :=
        not_integrable_exp_mul_jacobiThetaMeasure_of_inv_le hm hlt_inv
      rw [mgf_undef hnot]
      have hw_pos : 0 < √(t * m) * π := by positivity
      exact (mul_pos hw_pos (hcsch_pos hw_pos)).ne

end MomentGeneratingFunction

/-! ### 2. Exact CDF parameter estimator (Proposition, line 232) -/

section Estimator

/-- Scale invariance of `jacobiThetaCDFReal`: for `0 < m` and `0 < x`,
`jacobiThetaCDFReal m x = jacobiThetaCDFReal 1 (x / m)`. -/
theorem jacobiThetaCDFReal_eq_one_div {m x : ℝ} (hm : 0 < m) (hx : 0 < x) :
    jacobiThetaCDFReal m x = jacobiThetaCDFReal 1 (x / m) := by
  rw [jacobiThetaCDFReal_eq_gaussian_tsum hx,
    jacobiThetaCDFReal_eq_gaussian_tsum (div_pos hx hm)]
  have hpref : m * π / x = 1 * π / (x / m) := by field_simp [hm.ne', hx.ne']
  rw [hpref]
  refine congrArg ((2 * √(1 * π / (x / m))) * ·) (tsum_congr fun k ↦ ?_)
  congr 1
  field_simp [hm.ne', hx.ne']

/-- Strict antitonicity of `m ↦ jacobiThetaCDFReal m x` on `(0, ∞)` at any fixed `x > 0`
(Proposition, line 232). -/
theorem strictAntiOn_jacobiThetaCDFReal_param {x : ℝ} (hx : 0 < x) :
    StrictAntiOn (fun m : ℝ ↦ jacobiThetaCDFReal m x) (Ioi 0) := by
  intro m₁ (hm₁ : 0 < m₁) m₂ (hm₂ : 0 < m₂) hlt
  dsimp only
  rw [jacobiThetaCDFReal_eq_one_div hm₁ hx, jacobiThetaCDFReal_eq_one_div hm₂ hx]
  exact strictMonoOn_jacobiThetaCDFReal zero_lt_one (div_pos hx hm₂).le (div_pos hx hm₁).le
    (div_lt_div_of_pos_left hx hm₁ hlt)

/-- Continuity of `m ↦ jacobiThetaCDFReal m x` on `(0, ∞)` for any fixed `x > 0`. -/
theorem continuousOn_jacobiThetaCDFReal_param {x : ℝ} (hx : 0 < x) :
    ContinuousOn (fun m : ℝ ↦ jacobiThetaCDFReal m x) (Ioi 0) := by
  refine ((continuous_jacobiThetaCDFReal zero_lt_one).continuousOn.comp
    (f := fun m : ℝ ↦ x / m) (g := jacobiThetaCDFReal 1)
    (continuousOn_const.div continuousOn_id fun m (hm : 0 < m) ↦ hm.ne')
    (mapsTo_univ _ _)).congr fun m (hm : 0 < m) ↦ ?_
  exact jacobiThetaCDFReal_eq_one_div hm hx

/-- **Exact CDF parameter estimator (Proposition, line 232)**: for every `x > 0` and target
probability `u ∈ (0, 1)`, there exists a unique parameter `m > 0` solving
`jacobiThetaCDFReal m x = u`. -/
theorem existsUnique_jacobiThetaCDFReal_eq {x u : ℝ} (hx : 0 < x) (hu : u ∈ Ioo (0 : ℝ) 1) :
    ∃! m : ℝ, 0 < m ∧ jacobiThetaCDFReal m x = u := by
  have htend_zero : Tendsto (fun m : ℝ ↦ jacobiThetaCDFReal m x) (𝓝[>] 0) (𝓝 1) := by
    have hdiv : Tendsto (fun m : ℝ ↦ x / m) (𝓝[>] 0) atTop :=
      Tendsto.const_mul_atTop hx tendsto_inv_nhdsGT_zero
    have hcomp := (tendsto_jacobiThetaCDFReal_atTop zero_lt_one).comp hdiv
    refine hcomp.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with m (hm : 0 < m)
    exact (jacobiThetaCDFReal_eq_one_div hm hx).symm
  have htend_top : Tendsto (fun m : ℝ ↦ jacobiThetaCDFReal m x) atTop (𝓝 0) := by
    have hdiv : Tendsto (fun m : ℝ ↦ x / m) atTop (𝓝[>] 0) := by
      rw [tendsto_nhdsWithin_iff]
      refine ⟨tendsto_const_nhds.div_atTop tendsto_id, ?_⟩
      filter_upwards [Ioi_mem_atTop (0 : ℝ)] with m (hm : 0 < m)
      exact div_pos hx hm
    have hcomp := (tendsto_jacobiThetaCDFReal_nhdsGT_zero zero_lt_one).comp hdiv
    refine hcomp.congr' ?_
    filter_upwards [Ioi_mem_atTop (0 : ℝ)] with m (hm : 0 < m)
    exact (jacobiThetaCDFReal_eq_one_div hm hx).symm
  have hev1 : ∀ᶠ m : ℝ in 𝓝[>] 0, u < jacobiThetaCDFReal m x :=
    htend_zero.eventually (Ioi_mem_nhds hu.2)
  have hev2 : ∀ᶠ m : ℝ in atTop, jacobiThetaCDFReal m x < u :=
    htend_top.eventually (Iio_mem_nhds hu.1)
  rcases (hev1.and self_mem_nhdsWithin).exists with ⟨m₁, hm₁_gt, hm₁_pos⟩
  rcases (hev2.and (Ioi_mem_atTop m₁)).exists with ⟨m₂, hm₂_lt, hm₁₂⟩
  have hm₂_pos : 0 < m₂ := hm₁_pos.trans hm₁₂
  have hcont : ContinuousOn (fun m : ℝ ↦ jacobiThetaCDFReal m x) (Icc m₁ m₂) :=
    (continuousOn_jacobiThetaCDFReal_param hx).mono fun m hm ↦ hm₁_pos.trans_le hm.1
  have hmem : u ∈ Icc (jacobiThetaCDFReal m₂ x) (jacobiThetaCDFReal m₁ x) :=
    ⟨hm₂_lt.le, hm₁_gt.le⟩
  rcases intermediate_value_Icc' hm₁₂.le hcont hmem with ⟨m, hm_icc, hm_eq⟩
  refine ⟨m, ⟨hm₁_pos.trans_le hm_icc.1, hm_eq⟩, fun m' ⟨hm'_pos, hm'_eq⟩ ↦ ?_⟩
  exact (strictAntiOn_jacobiThetaCDFReal_param hx).injOn hm'_pos (hm₁_pos.trans_le hm_icc.1)
    (hm'_eq.trans hm_eq.symm)

namespace Statistics
export PaperLib.Statistics (sampleEmpiricalMeasure)
end Statistics

/-- Bridge between `Statistics.empiricalCdf Finset.univ` on `Fin n → ℝ` and the canonical CDF of
`Statistics.sampleEmpiricalMeasure x` when `0 < n`. -/
theorem empiricalCdf_eq_cdf_sampleEmpiricalMeasure {n : ℕ} (hn : 0 < n) (x : Fin n → ℝ)
    (t : ℝ) :
    Statistics.empiricalCdf Finset.univ x t = cdf (Statistics.sampleEmpiricalMeasure x) t := by
  have _ : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  rw [cdf_eq_real,
    PaperLib.Statistics.sampleEmpiricalMeasure_real_apply_eq_card_div x measurableSet_Iic,
    Fintype.card_fin, Statistics.empiricalCdf_def, Finset.card_fin]
  rfl

/-- Left boundary limit `Statistics.empiricalCdf Finset.univ x t → 0` as `t → -∞` for `0 < n`. -/
theorem tendsto_empiricalCdf_atBot {n : ℕ} (hn : 0 < n) (x : Fin n → ℝ) :
    Tendsto (Statistics.empiricalCdf Finset.univ x) atBot (𝓝 0) := by
  have hne : (Finset.univ : Finset (Fin n)).Nonempty := ⟨⟨0, hn⟩, Finset.mem_univ _⟩
  let m : ℝ := Finset.univ.inf' hne x
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [Iio_mem_atBot m] with t ht
  symm
  exact Statistics.empiricalCdf_eq_zero_of_lt fun i hi ↦ ht.trans_le (Finset.inf'_le x hi)

/-- Right boundary limit `Statistics.empiricalCdf Finset.univ x t → 1` as `t → +∞` for `0 < n`. -/
theorem tendsto_empiricalCdf_atTop {n : ℕ} (hn : 0 < n) (x : Fin n → ℝ) :
    Tendsto (Statistics.empiricalCdf Finset.univ x) atTop (𝓝 1) := by
  have hne : (Finset.univ : Finset (Fin n)).Nonempty := ⟨⟨0, hn⟩, Finset.mem_univ _⟩
  let M : ℝ := Finset.univ.sup' hne x
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [Ici_mem_atTop M] with t ht
  symm
  exact Statistics.empiricalCdf_eq_one_of_le hne fun i hi ↦ (Finset.le_sup' x hi).trans ht

/-- Unbiasedness of `Statistics.empiricalCdf Finset.univ` at every `t ∈ ℝ`: for a positive-size
sample `X : Fin n → Ω → ℝ` whose coordinates each have law `jacobiThetaMeasure m` (`0 < m`),
`E[F_n(t)] = jacobiThetaCDFReal m t` (Proposition, line 232). -/
theorem integral_empiricalCdf_eq_jacobiThetaCDFReal {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {n : ℕ} (hn : 0 < n) {m : ℝ} (hm : 0 < m)
    {X : Fin n → Ω → ℝ} (hX_law : ∀ i : Fin n, HasLaw (X i) (jacobiThetaMeasure m) P)
    (t : ℝ) :
    ∫ ω : Ω, Statistics.empiricalCdf Finset.univ (fun i : Fin n ↦ X i ω) t ∂P =
      jacobiThetaCDFReal m t := by
  have _ : IsProbabilityMeasure (jacobiThetaMeasure m) := isProbabilityMeasure_jacobiThetaMeasure hm
  have _ : IsProbabilityMeasure P := (hX_law ⟨0, hn⟩).isProbabilityMeasure
  have h_eq (ω : Ω) :
      Statistics.empiricalCdf Finset.univ (fun i : Fin n ↦ X i ω) t =
        (n : ℝ)⁻¹ * ∑ i : Fin n, (Set.Iic t).indicator (1 : ℝ → ℝ) (X i ω) := by
    rw [Statistics.empiricalCdf_eq_sum_ite, Finset.card_fin, div_eq_inv_mul]
    simp [Set.indicator]
  simp_rw [h_eq]
  rw [integral_const_mul]
  have hint_i (i : Fin n) :
      Integrable (fun ω : Ω ↦ (Set.Iic t).indicator (1 : ℝ → ℝ) (X i ω)) P := by
    have h1 : Integrable ((Set.Iic t).indicator (1 : ℝ → ℝ)) (jacobiThetaMeasure m) :=
      (integrable_const (1 : ℝ)).indicator measurableSet_Iic
    rw [← (hX_law i).map_eq] at h1
    exact (integrable_map_measure h1.aestronglyMeasurable (hX_law i).aemeasurable).mp h1
  have hsum_int :
      Integrable (fun ω : Ω ↦ ∑ i : Fin n, (Set.Iic t).indicator (1 : ℝ → ℝ) (X i ω)) P ∧
      ∫ ω : Ω, ∑ i : Fin n, (Set.Iic t).indicator (1 : ℝ → ℝ) (X i ω) ∂P =
        ∑ i : Fin n, ∫ ω : Ω, (Set.Iic t).indicator (1 : ℝ → ℝ) (X i ω) ∂P := by
    induction (Finset.univ : Finset (Fin n)) using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
      simp only [Finset.sum_insert ha]
      exact ⟨(hint_i a).add ih.1, by rw [integral_add (hint_i a) ih.1, ih.2]⟩
  rw [hsum_int.2]
  have heval_i (i : Fin n) :
      ∫ ω : Ω, (Set.Iic t).indicator (1 : ℝ → ℝ) (X i ω) ∂P = jacobiThetaCDFReal m t := by
    have hmap : ∫ z : ℝ, (Set.Iic t).indicator (1 : ℝ → ℝ) z ∂Measure.map (X i) P =
        ∫ ω : Ω, (Set.Iic t).indicator (1 : ℝ → ℝ) (X i ω) ∂P :=
      integral_map (hX_law i).aemeasurable
        (measurable_const.indicator measurableSet_Iic).aestronglyMeasurable
    rw [← hmap, (hX_law i).map_eq, integral_indicator measurableSet_Iic]
    simp only [Pi.one_apply]
    rw [setIntegral_const, smul_eq_mul, mul_one, ← cdf_eq_real, cdf_jacobiThetaMeasure_eq hm t]
  simp_rw [heval_i, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  field_simp [hn_ne]

end Estimator

end ProbabilityTheory

end Papers.arxiv_2111_05336

end

module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Lahoucine Hobbad, Éric Marchand, and Idir Ouassou, "On shrinkage estimation of a spherically
symmetric distribution for balanced loss functions", arXiv:2102.13083,
https://arxiv.org/abs/2102.13083. Original paper copyright (c) 2021 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Papers.arxiv_2102_13083.AdditiveBalancedLoss
public import Papers.arxiv_2102_13083.Defs
public import Papers.arxiv_2102_13083.KotzBenchmark

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Probability.Distributions.Beta
import Papers.arxiv_2102_13083.KieferMinimax
import Papers.arxiv_2102_13083.LossExamples
import Papers.arxiv_2102_13083.ShrinkageMoments
import TauCeti.Probability.Distributions.Beta.Basic
import TauCeti.Probability.Distributions.Uniform.Sphere.Coordinate

/-!
# Dominance and Minimaxity for the Six-Dimensional Kotz Benchmark

This module completes Section 4.3 of Hobbad, Marchand, and Ouassou (`arXiv:2102.13083`) for the
six-dimensional Kotz density `kotzSixDimDensity` on `EuclideanSpace ℝ (Fin 6)` under balanced
log-loss $\rho(t) = \log(1 + t)$ with weight $\omega = 1 / 2$. Using Beta expectation
inequalities for $\mathrm{Beta}(1/2, 5/2)$ to verify best translation equivariance of
$\delta_0(X) = X$ under log-loss, it proves that both the Baranchik estimator
(`s(t) = t / (t + 1)`, `a = 1`) and the James–Stein estimator (`s(t) = 1`, `a = 1`) strictly
dominate `id` (`DominatesUnder`) and are minimax (`IsMinimaxDetEstimator`) among all
`AdditiveBalancedIntegrable` estimators.

## Main declarations

* `Papers.arxiv_2102_13083.dominatesUnder_kotzSixDim_baranchik_and_jamesStein`: strict
  dominance over `id` and minimaxity among `AdditiveBalancedIntegrable` estimators for both the
  Baranchik (`s(t) = t / (t + 1)`, `b = 1 / 2`) and James–Stein (`s(t) = 1`, `b = 1 / 2`)
  shrinkage estimators in the Section 4.3 Kotz benchmark.

## Source correspondence

* `manuscrit.tex`, Section 4.3 (lines 519–526):
  `dominatesUnder_kotzSixDim_baranchik_and_jamesStein`.

## Formalization notes

* None.
-/

public section

noncomputable section

open MeasureTheory Set Metric
open scoped ENNReal InnerProductSpace

namespace Papers.arxiv_2102_13083

open ProbabilityTheory

/-! ### Dominance and minimaxity in the six-dimensional Kotz benchmark -/

section KotzMinimax

private lemma log_ge_sub_sq_of_half_le {x : ℝ} (hx : 1 / 2 ≤ x) :
    (x - 1) - (x - 1) ^ 2 ≤ Real.log x := by
  let g : ℝ → ℝ := fun t ↦ Real.log t - ((t - 1) - (t - 1) ^ 2)
  have hg_deriv : ∀ {t : ℝ}, 0 < t → HasDerivAt g (t⁻¹ - (1 - 2 * (t - 1))) t := fun {t} ht ↦ by
    have h1 : HasDerivAt Real.log t⁻¹ t := Real.hasDerivAt_log ht.ne'
    have h2 : HasDerivAt (fun u : ℝ ↦ u - 1) 1 t := (hasDerivAt_id t).sub_const 1
    have h3 : HasDerivAt (fun u : ℝ ↦ (u - 1) ^ 2) (2 * (t - 1)) t := by
      convert h2.pow 2 using 1
      ring
    exact h1.sub (h2.sub h3)
  have hg1 : g 1 = 0 := by simp [g]
  rcases le_or_gt x 1 with hx1 | hx1
  · have hcont : ContinuousOn g (Set.Icc (1 / 2) 1) := fun t ht ↦
      (hg_deriv (by linarith [ht.1])).continuousAt.continuousWithinAt
    have hdiff : DifferentiableOn ℝ g (interior (Set.Icc (1 / 2 : ℝ) 1)) := fun t ht ↦ by
      rw [interior_Icc] at ht
      exact (hg_deriv (by linarith [ht.1])).differentiableAt.differentiableWithinAt
    have hanti : AntitoneOn g (Set.Icc (1 / 2) 1) := by
      refine antitoneOn_of_deriv_nonpos (convex_Icc (1 / 2) 1) hcont hdiff fun t ht ↦ ?_
      rw [interior_Icc] at ht
      have ht_pos : 0 < t := by linarith [ht.1]
      rw [(hg_deriv ht_pos).deriv]
      have heq : t⁻¹ - (1 - 2 * (t - 1)) = (t - 1) * (2 * t - 1) / t := by
        field_simp [ht_pos.ne']
        ring
      rw [heq]
      exact div_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonpos_of_nonneg (by linarith [ht.2]) (by linarith [ht.1])) ht_pos.le
    have h0 : 0 ≤ g x := hg1.symm.trans_le (hanti ⟨hx, hx1⟩ ⟨by norm_num, le_rfl⟩ hx1)
    dsimp [g] at h0
    linarith
  · have hcont : ContinuousOn g (Set.Ici 1) := fun t ht ↦
      (hg_deriv (by linarith [Set.mem_Ici.mp ht])).continuousAt.continuousWithinAt
    have hdiff : DifferentiableOn ℝ g (interior (Set.Ici (1 : ℝ))) := fun t ht ↦ by
      rw [interior_Ici] at ht
      exact (hg_deriv (by linarith [Set.mem_Ioi.mp ht])).differentiableAt.differentiableWithinAt
    have hmono : MonotoneOn g (Set.Ici 1) := by
      refine monotoneOn_of_deriv_nonneg (convex_Ici 1) hcont hdiff fun t ht ↦ ?_
      rw [interior_Ici] at ht
      have ht_pos : 0 < t := by linarith [Set.mem_Ioi.mp ht]
      rw [(hg_deriv ht_pos).deriv]
      have heq : t⁻¹ - (1 - 2 * (t - 1)) = (t - 1) * (2 * t - 1) / t := by
        field_simp [ht_pos.ne']
        ring
      rw [heq]
      exact div_nonneg
        (mul_nonneg (by linarith [Set.mem_Ioi.mp ht]) (by linarith [Set.mem_Ioi.mp ht]))
        ht_pos.le
    have h0 : 0 ≤ g x :=
      hg1.symm.trans_le (hmono (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hx1.le) hx1.le)
    dsimp [g] at h0
    linarith

private lemma integrable_inv_one_sub_beta :
    Integrable (fun s : ℝ ↦ (1 - s) ^ (-1 : ℝ)) (betaMeasure (1 / 2) (5 / 2)) := by
  have h := (TauCeti.Probability.integrable_rpow_mul_one_sub_rpow_betaMeasure_iff
    (α := 1 / 2) (β := 5 / 2) (q := 0) (s := -1) (by norm_num) (by norm_num)).mpr
    ⟨by norm_num, by norm_num⟩
  simpa using h

private lemma integrable_log_beta {u : ℝ} (hu : 0 < u) :
    Integrable (fun s : ℝ ↦ Real.log ((1 - u ^ 2) ^ 2 + 4 * u ^ 2 * (1 - s)))
      (betaMeasure (1 / 2) (5 / 2)) := by
  let Pβ := betaMeasure (1 / 2) (5 / 2)
  have : IsProbabilityMeasure Pβ :=
    ProbabilityTheory.isProbabilityMeasureBeta (by norm_num) (by norm_num)
  have hinv_int : Integrable (fun s : ℝ ↦ (1 - s) ^ (-1 : ℝ)) Pβ := integrable_inv_one_sub_beta
  refine ((integrable_const ((u ^ 2 + 1) ^ 2 + |Real.log (4 * u ^ 2)| + 2)).add hinv_int).mono'
    (Real.measurable_log.comp (by fun_prop)).aestronglyMeasurable ?_
  filter_upwards [TauCeti.Probability.ae_mem_Ioo_betaMeasure (1 / 2) (5 / 2)] with s hs
  have hs0 : 0 < s := hs.1
  have hs1 : s < 1 := hs.2
  have hX_pos : 0 < (1 - u ^ 2) ^ 2 + 4 * u ^ 2 * (1 - s) := by nlinarith [sq_pos_of_pos hu]
  have hX_le : (1 - u ^ 2) ^ 2 + 4 * u ^ 2 * (1 - s) ≤ (u ^ 2 + 1) ^ 2 := by nlinarith
  have hhigh : Real.log ((1 - u ^ 2) ^ 2 + 4 * u ^ 2 * (1 - s)) ≤ (u ^ 2 + 1) ^ 2 :=
    (Real.log_le_sub_one_of_pos hX_pos).trans (by linarith)
  have hlow : Real.log (4 * u ^ 2) + (1 - (1 - s) ^ (-1 : ℝ)) ≤
      Real.log ((1 - u ^ 2) ^ 2 + 4 * u ^ 2 * (1 - s)) := by
    have h4 : 4 * u ^ 2 * (1 - s) ≤ (1 - u ^ 2) ^ 2 + 4 * u ^ 2 * (1 - s) := by nlinarith
    have hmul : Real.log (4 * u ^ 2 * (1 - s)) = Real.log (4 * u ^ 2) + Real.log (1 - s) :=
      Real.log_mul (by positivity) (by linarith)
    have h1s : 1 - (1 - s) ^ (-1 : ℝ) ≤ Real.log (1 - s) := by
      rw [Real.rpow_neg_one]
      exact Real.one_sub_inv_le_log_of_pos (by linarith)
    linarith [Real.log_le_log (by positivity) h4]
  have habs : -|Real.log (4 * u ^ 2)| ≤ Real.log (4 * u ^ 2) := neg_abs_le _
  have hinv_nn : 0 ≤ (1 - s) ^ (-1 : ℝ) := Real.rpow_nonneg (by linarith) _
  rw [Real.norm_eq_abs, abs_le]
  refine ⟨?_, ?_⟩
  · dsimp; linarith [show 0 ≤ (u ^ 2 + 1) ^ 2 by positivity]
  · dsimp; linarith [abs_nonneg (Real.log (4 * u ^ 2))]

private lemma integral_log_beta_nonneg_of_le_half {u : ℝ} (hu0 : 0 < u) (hu : u ≤ 1 / 2) :
    0 ≤ ∫ s : ℝ, Real.log ((1 - u ^ 2) ^ 2 + 4 * u ^ 2 * (1 - s))
      ∂betaMeasure (1 / 2) (5 / 2) := by
  let Pβ := betaMeasure (1 / 2) (5 / 2)
  have : IsProbabilityMeasure Pβ :=
    ProbabilityTheory.isProbabilityMeasureBeta (by norm_num) (by norm_num)
  let Q : ℝ → ℝ := fun s ↦ u ^ 2 * (2 + u ^ 2 - 4 * s) - u ^ 4 * (2 + u ^ 2 - 4 * s) ^ 2
  let c₀ : ℝ := u ^ 2 * (2 + u ^ 2) - u ^ 4 * (2 + u ^ 2) ^ 2
  let c₁ : ℝ := -4 * u ^ 2 + 8 * u ^ 4 * (2 + u ^ 2)
  let c₂ : ℝ := -16 * u ^ 4
  have h0 : Integrable (fun _ : ℝ ↦ (1 : ℝ)) Pβ := integrable_const 1
  have h1 : Integrable (fun s : ℝ ↦ s) Pβ := by
    simpa only [pow_one] using TauCeti.Probability.integrable_pow_betaMeasure
      (by norm_num) (by norm_num) 1
  have h2 : Integrable (fun s : ℝ ↦ s ^ 2) Pβ :=
    TauCeti.Probability.integrable_pow_betaMeasure (by norm_num) (by norm_num) 2
  have hQ_eq_fn : Q = fun s : ℝ ↦ c₀ * 1 + c₁ * s + c₂ * s ^ 2 := by
    ext s; dsimp [Q, c₀, c₁, c₂]; ring
  have hQ_int : Integrable Q Pβ := by
    rw [hQ_eq_fn]; exact ((h0.const_mul _).add (h1.const_mul _)).add (h2.const_mul _)
  have hae : Q ≤ᵐ[Pβ] fun s : ℝ ↦ Real.log ((1 - u ^ 2) ^ 2 + 4 * u ^ 2 * (1 - s)) := by
    filter_upwards [TauCeti.Probability.ae_mem_Ioo_betaMeasure (1 / 2) (5 / 2)] with s hs
    have hs0 : 0 < s := hs.1
    have hs1 : s < 1 := hs.2
    have hX : 1 / 2 ≤ (1 - u ^ 2) ^ 2 + 4 * u ^ 2 * (1 - s) := by nlinarith
    convert log_ge_sub_sq_of_half_le hX using 1
    dsimp [Q]; ring
  have hEs1 : ∫ s : ℝ, s ∂Pβ = 1 / 6 := by
    rw [TauCeti.Probability.integral_id_betaMeasure (by norm_num) (by norm_num)]
    norm_num
  have hEs2 : ∫ s : ℝ, s ^ 2 ∂Pβ = 1 / 16 := by
    rw [TauCeti.Probability.integral_pow_betaMeasure_eq_prod (by norm_num) (by norm_num) 2,
      Finset.prod_range_succ, Finset.prod_range_one]
    norm_num
  have hlin : ∫ s : ℝ, Q s ∂Pβ =
      (∫ _ : ℝ, c₀ ∂Pβ) + ((∫ s : ℝ, c₁ * s ∂Pβ) + ∫ s : ℝ, c₂ * s ^ 2 ∂Pβ) := by
    have h12 : Integrable (fun s : ℝ ↦ c₁ * s + c₂ * s ^ 2) Pβ :=
      (h1.const_mul c₁).add (h2.const_mul c₂)
    calc ∫ s : ℝ, Q s ∂Pβ
        = ∫ s : ℝ, c₀ + (c₁ * s + c₂ * s ^ 2) ∂Pβ := by
          refine integral_congr_ae (ae_of_all _ fun s ↦ ?_)
          dsimp [Q, c₀, c₁, c₂]; ring
      _ = (∫ _ : ℝ, c₀ ∂Pβ) + ∫ s : ℝ, c₁ * s + c₂ * s ^ 2 ∂Pβ :=
          integral_add (integrable_const c₀) h12
      _ = (∫ _ : ℝ, c₀ ∂Pβ) + ((∫ s : ℝ, c₁ * s ∂Pβ) + ∫ s : ℝ, c₂ * s ^ 2 ∂Pβ) := by
          rw [integral_add (h1.const_mul c₁) (h2.const_mul c₂)]
  have hEQ : ∫ s : ℝ, Q s ∂Pβ =
      u ^ 2 * (4 / 3 - 4 / 3 * u ^ 2 - 8 / 3 * u ^ 4 - u ^ 6) := by
    rw [hlin, integral_const_mul, integral_const_mul, integral_const, probReal_univ, one_smul,
      hEs1, hEs2]
    dsimp [c₀, c₁, c₂]
    ring
  have hQ_pos : 0 ≤ ∫ s : ℝ, Q s ∂Pβ := by
    rw [hEQ]
    have hu2 : u ^ 2 ≤ 1 / 4 := by nlinarith
    have hu4 : u ^ 4 ≤ 1 / 16 := by nlinarith
    have hu6 : u ^ 6 ≤ 1 / 64 := by nlinarith
    nlinarith [sq_pos_of_pos hu0]
  exact hQ_pos.trans (integral_mono_ae hQ_int (integrable_log_beta hu0) hae)

private lemma integral_log_beta_nonneg_of_one_le {u : ℝ} (hu : 1 ≤ u) :
    0 ≤ ∫ s : ℝ, Real.log ((1 - u ^ 2) ^ 2 + 4 * u ^ 2 * (1 - s))
      ∂betaMeasure (1 / 2) (5 / 2) := by
  let Pβ := betaMeasure (1 / 2) (5 / 2)
  have : IsProbabilityMeasure Pβ :=
    ProbabilityTheory.isProbabilityMeasureBeta (by norm_num) (by norm_num)
  have hinv_int : Integrable (fun s : ℝ ↦ (1 - s) ^ (-1 : ℝ)) Pβ := integrable_inv_one_sub_beta
  have hinv_eq : ∫ s : ℝ, (1 - s) ^ (-1 : ℝ) ∂Pβ = 4 / 3 := by
    have h := TauCeti.Probability.integral_rpow_mul_one_sub_rpow_betaMeasure
      (α := 1 / 2) (β := 5 / 2) (q := 0) (s := -1) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)
    simp only [Real.rpow_zero, one_mul, add_zero] at h
    rw [h, ProbabilityTheory.beta, ProbabilityTheory.beta]
    have h2 : (1 / 2 : ℝ) + (5 / 2 + -1) = 2 := by norm_num
    have h1 : (5 / 2 : ℝ) + -1 = 3 / 2 := by norm_num
    have h3 : (1 / 2 : ℝ) + 5 / 2 = 2 + 1 := by norm_num
    have h52 : (5 / 2 : ℝ) = 3 / 2 + 1 := by norm_num
    rw [h2, h1, h3, h52, Real.Gamma_add_one (by norm_num), Real.Gamma_add_one (by norm_num)]
    have hΓ1 : Real.Gamma (1 / 2) ≠ 0 := (Real.Gamma_pos_of_pos (by norm_num)).ne'
    have hΓ2 : Real.Gamma (3 / 2) ≠ 0 := (Real.Gamma_pos_of_pos (by norm_num)).ne'
    have hΓ3 : Real.Gamma (2 : ℝ) ≠ 0 := (Real.Gamma_pos_of_pos (by norm_num)).ne'
    field_simp [hΓ1, hΓ2, hΓ3]
    norm_num
  let G : ℝ → ℝ := fun s ↦ Real.log 4 + (1 - (1 - s) ^ (-1 : ℝ))
  have hG_int : Integrable G Pβ := (integrable_const _).add ((integrable_const 1).sub hinv_int)
  have hae : G ≤ᵐ[Pβ] fun s : ℝ ↦ Real.log ((1 - u ^ 2) ^ 2 + 4 * u ^ 2 * (1 - s)) := by
    filter_upwards [TauCeti.Probability.ae_mem_Ioo_betaMeasure (1 / 2) (5 / 2)] with s hs
    have hs0 : 0 < s := hs.1
    have hs1 : s < 1 := hs.2
    have hu2 : 0 ≤ u ^ 2 - 1 := by nlinarith
    have h4 : 4 * (1 - s) ≤ (1 - u ^ 2) ^ 2 + 4 * u ^ 2 * (1 - s) := by
      nlinarith [sq_nonneg (1 - u ^ 2), mul_nonneg hu2 (sub_pos.mpr hs1).le]
    have hlog4 : Real.log (4 * (1 - s)) = Real.log 4 + Real.log (1 - s) :=
      Real.log_mul (by norm_num) (by linarith)
    have hlog1s : 1 - (1 - s) ^ (-1 : ℝ) ≤ Real.log (1 - s) := by
      rw [Real.rpow_neg_one]
      exact Real.one_sub_inv_le_log_of_pos (by linarith)
    have hmono := Real.log_le_log (by linarith) h4
    dsimp [G]
    linarith
  have hEG : 0 ≤ ∫ s : ℝ, G s ∂Pβ := by
    have hsplit : ∫ s : ℝ, G s ∂Pβ =
        (∫ _ : ℝ, Real.log 4 ∂Pβ) +
          ((∫ _ : ℝ, (1 : ℝ) ∂Pβ) - ∫ s : ℝ, (1 - s) ^ (-1 : ℝ) ∂Pβ) := by
      calc ∫ s : ℝ, G s ∂Pβ
          = (∫ _ : ℝ, Real.log 4 ∂Pβ) + ∫ s : ℝ, 1 - (1 - s) ^ (-1 : ℝ) ∂Pβ :=
            integral_add (integrable_const _) ((integrable_const 1).sub hinv_int)
        _ = (∫ _ : ℝ, Real.log 4 ∂Pβ) +
              ((∫ _ : ℝ, (1 : ℝ) ∂Pβ) - ∫ s : ℝ, (1 - s) ^ (-1 : ℝ) ∂Pβ) := by
            rw [integral_sub (integrable_const 1) hinv_int]
    rw [hsplit, integral_const, probReal_univ, one_smul, integral_const, probReal_univ, one_smul,
      hinv_eq]
    have hlog4_gt : 1 < Real.log 4 := by
      rw [← Real.log_exp 1]
      exact Real.log_lt_log (Real.exp_pos 1) (by linarith [Real.exp_one_lt_d9])
    linarith
  exact hEG.trans (integral_mono_ae hG_int (integrable_log_beta (by linarith)) hae)

private lemma integral_log_beta_nonneg_of_half_le_one {u : ℝ} (hu1 : 1 / 2 ≤ u) (_hu2 : u ≤ 1) :
    0 ≤ ∫ s : ℝ, Real.log ((1 - u ^ 2) ^ 2 + 4 * u ^ 2 * (1 - s))
      ∂betaMeasure (1 / 2) (5 / 2) := by
  let Pβ := betaMeasure (1 / 2) (5 / 2)
  have : IsProbabilityMeasure Pβ :=
    ProbabilityTheory.isProbabilityMeasureBeta (by norm_num) (by norm_num)
  let G : ℝ → ℝ := fun s ↦
    if s ≤ 1 / 4 then (5 / 21 : ℝ)
    else if s ≤ 1 / 2 then 0
    else if s ≤ 3 / 4 then -(1 / 3 : ℝ)
    else 1 - (1 - s) ^ (-1 : ℝ)
  have hinv_int : Integrable (fun s : ℝ ↦ (1 - s) ^ (-1 : ℝ)) Pβ := integrable_inv_one_sub_beta
  have hG_meas : Measurable G := by
    dsimp [G]
    exact Measurable.ite measurableSet_Iic measurable_const
      (Measurable.ite measurableSet_Iic measurable_const
        (Measurable.ite measurableSet_Iic measurable_const (by fun_prop)))
  have hG_int : Integrable G Pβ := by
    refine ((integrable_const 2).add hinv_int).mono' hG_meas.aestronglyMeasurable ?_
    filter_upwards [TauCeti.Probability.ae_mem_Ioo_betaMeasure (1 / 2) (5 / 2)] with s hs
    have hs1 : s < 1 := hs.2
    have hinv_pos : 0 < (1 - s) ^ (-1 : ℝ) := Real.rpow_pos_of_pos (by linarith) _
    rw [Real.norm_eq_abs, abs_le]
    dsimp [G]
    split_ifs <;> refine ⟨by linarith, by linarith⟩
  have hae : G ≤ᵐ[Pβ] fun s : ℝ ↦ Real.log ((1 - u ^ 2) ^ 2 + 4 * u ^ 2 * (1 - s)) := by
    filter_upwards [TauCeti.Probability.ae_mem_Ioo_betaMeasure (1 / 2) (5 / 2)] with s hs
    have hs0 : 0 < s := hs.1
    have hs1 : s < 1 := hs.2
    dsimp [G]
    split_ifs with h1 h2 h3
    · have hu_sq : 1 / 4 ≤ u ^ 2 := by nlinarith
      have hX : 21 / 16 ≤ (1 - u ^ 2) ^ 2 + 4 * u ^ 2 * (1 - s) := by
        nlinarith [sq_nonneg (u ^ 2 - 1 / 4),
          mul_nonneg (sq_nonneg u) (show 0 ≤ (1 - s) - 3 / 4 by linarith)]
      have hlog := Real.one_sub_inv_le_log_of_pos (by linarith : 0 < (1 - u ^ 2) ^ 2 +
        4 * u ^ 2 * (1 - s))
      have hinv : ((1 - u ^ 2) ^ 2 + 4 * u ^ 2 * (1 - s))⁻¹ ≤ 16 / 21 := by
        rw [inv_le_comm₀ (by linarith) (by norm_num)]; linarith
      linarith
    · have hX : 1 ≤ (1 - u ^ 2) ^ 2 + 4 * u ^ 2 * (1 - s) := by nlinarith
      exact Real.log_nonneg hX
    · have hX : 3 / 4 ≤ (1 - u ^ 2) ^ 2 + 4 * u ^ 2 * (1 - s) := by
        nlinarith [sq_nonneg (u ^ 2 - 1 / 2),
          mul_nonneg (sq_nonneg u) (show 0 ≤ (1 - s) - 1 / 4 by linarith)]
      have hlog := Real.one_sub_inv_le_log_of_pos (by linarith : 0 < (1 - u ^ 2) ^ 2 +
        4 * u ^ 2 * (1 - s))
      have hinv : ((1 - u ^ 2) ^ 2 + 4 * u ^ 2 * (1 - s))⁻¹ ≤ 4 / 3 := by
        rw [inv_le_comm₀ (by linarith) (by norm_num)]; linarith
      linarith
    · have hu4 : 1 ≤ 4 * u ^ 2 := by nlinarith
      have hX : 1 - s ≤ (1 - u ^ 2) ^ 2 + 4 * u ^ 2 * (1 - s) := by
        nlinarith [sq_nonneg (1 - u ^ 2),
          mul_nonneg (show 0 ≤ 4 * u ^ 2 - 1 by linarith) (sub_pos.mpr hs1).le]
      have hlog := Real.one_sub_inv_le_log_of_pos (by linarith : 0 < 1 - s)
      rw [Real.rpow_neg_one]
      exact hlog.trans (Real.log_le_log (by linarith) hX)
  suffices hEG : 0 ≤ ∫ s : ℝ, G s ∂Pβ from
    hEG.trans (integral_mono_ae hG_int (integrable_log_beta (by linarith)) hae)
  -- Evaluate `∫ s, G s ∂Pβ` via the Beta density `(1 / B(1/2, 5/2)) * s^(-1/2) * (1 - s)^(3/2)` on
  -- `(0, 1)`.
  rw [TauCeti.Probability.integral_betaMeasure_eq_one_div_beta_smul (by norm_num) (by norm_num)]
  simp only [smul_eq_mul]
  have hB_pos : 0 < ProbabilityTheory.beta (1 / 2) (5 / 2) :=
    ProbabilityTheory.beta_pos (by norm_num) (by norm_num)
  refine mul_nonneg (one_div_nonneg.mpr hB_pos.le) ?_
  let w : ℝ → ℝ := fun s ↦ s ^ ((1 / 2 : ℝ) - 1) * (1 - s) ^ ((5 / 2 : ℝ) - 1)
  have hwG_int : IntegrableOn (fun s : ℝ ↦ w s * G s) (Set.Ioo 0 1) := by
    have hβ_int : Integrable (fun s : ℝ ↦ betaPDFReal (1 / 2) (5 / 2) s * G s) volume := by
      simpa [smul_eq_mul] using (TauCeti.Probability.integrable_betaMeasure_iff
        (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (0 : ℝ) < 5 / 2)).mp hG_int
    refine ((hβ_int.const_mul (ProbabilityTheory.beta (1 / 2) (5 / 2))).integrableOn).congr_fun
      ?_ measurableSet_Ioo
    intro s hs
    dsimp only [ProbabilityTheory.betaPDFReal]
    rw [ite_eq_left ⟨hs.1, hs.2⟩]
    dsimp [w]
    field_simp [hB_pos.ne']
  have hIoo1 : Set.Ioo (0 : ℝ) 1 = Set.Ioc 0 (1 / 4) ∪ Set.Ioo (1 / 4) 1 :=
    (Set.Ioc_union_Ioo_eq_Ioo (by norm_num) (by norm_num)).symm
  have hIoo2 : Set.Ioo (1 / 4 : ℝ) 1 = Set.Ioc (1 / 4) (1 / 2) ∪ Set.Ioo (1 / 2) 1 :=
    (Set.Ioc_union_Ioo_eq_Ioo (by norm_num) (by norm_num)).symm
  have hIoo3 : Set.Ioo (1 / 2 : ℝ) 1 = Set.Ioc (1 / 2) (3 / 4) ∪ Set.Ioo (3 / 4) 1 :=
    (Set.Ioc_union_Ioo_eq_Ioo (by norm_num) (by norm_num)).symm
  have hsplit : (∫ s in Set.Ioo (0 : ℝ) 1, w s * G s) =
      (∫ s in Set.Ioc (0 : ℝ) (1 / 4), w s * G s) +
        ((∫ s in Set.Ioc (1 / 4 : ℝ) (1 / 2), w s * G s) +
          ((∫ s in Set.Ioc (1 / 2 : ℝ) (3 / 4), w s * G s) +
            ∫ s in Set.Ioo (3 / 4 : ℝ) 1, w s * G s)) := by
    have h1 : IntegrableOn (fun s ↦ w s * G s) (Set.Ioo (1 / 4) 1) :=
      hwG_int.mono_set (Set.Ioo_subset_Ioo_left (by norm_num))
    have h2 : IntegrableOn (fun s ↦ w s * G s) (Set.Ioo (1 / 2) 1) :=
      hwG_int.mono_set (Set.Ioo_subset_Ioo_left (by norm_num))
    rw [hIoo1, setIntegral_union
        ((Set.Ioc_disjoint_Ioi le_rfl).mono_right Set.Ioo_subset_Ioi_self) measurableSet_Ioo
        (hwG_int.mono_set (Set.Ioc_subset_Ioo_right (by norm_num))) h1,
      hIoo2, setIntegral_union
        ((Set.Ioc_disjoint_Ioi le_rfl).mono_right Set.Ioo_subset_Ioi_self) measurableSet_Ioo
        (h1.mono_set (Set.Ioc_subset_Ioo_right (by norm_num))) h2,
      hIoo3, setIntegral_union
        ((Set.Ioc_disjoint_Ioi le_rfl).mono_right Set.Ioo_subset_Ioi_self) measurableSet_Ioo
        (h2.mono_set (Set.Ioc_subset_Ioo_right (by norm_num)))
        (h2.mono_set (Set.Ioo_subset_Ioo_left (by norm_num)))]
  have hP1 : (25 / 168 : ℝ) ≤ ∫ s in Set.Ioc (0 : ℝ) (1 / 4), w s * G s := by
    have hws_int : IntegrableOn (fun s : ℝ ↦ s ^ ((1 / 2 : ℝ) - 1)) (Set.Ioc 0 (1 / 4)) := by
      rw [← intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num)]
      exact intervalIntegral.intervalIntegrable_rpow' (by norm_num)
    have hws_val : ∫ s in Set.Ioc (0 : ℝ) (1 / 4), s ^ ((1 / 2 : ℝ) - 1) = 1 := by
      rw [← intervalIntegral.integral_of_le (by norm_num),
        integral_rpow (Or.inl (by norm_num))]
      norm_num [Real.zero_rpow (by norm_num : (1 / 2 : ℝ) ≠ 0)]
    have h34_pow : (5 / 21 : ℝ) * (3 / 4 : ℝ) ^ ((5 / 2 : ℝ) - 1) ≥ 25 / 168 := by
      have h34 : (3 / 4 : ℝ) ^ ((5 / 2 : ℝ) - 1) = (3 / 4 : ℝ) * √(3 / 4) := by
        rw [show ((5 / 2 : ℝ) - 1) = 1 + (1 / 2 : ℝ) by norm_num,
          Real.rpow_add (by norm_num), Real.rpow_one, Real.sqrt_eq_rpow]
      have hsqrt34 : (5 / 6 : ℝ) ≤ √(3 / 4) := by
        rw [Real.le_sqrt (by norm_num) (by norm_num)]
        norm_num
      rw [h34]
      nlinarith
    have hmono : ((5 / 21 : ℝ) * (3 / 4 : ℝ) ^ ((5 / 2 : ℝ) - 1)) *
        (∫ s in Set.Ioc (0 : ℝ) (1 / 4), s ^ ((1 / 2 : ℝ) - 1)) ≤
        ∫ s in Set.Ioc (0 : ℝ) (1 / 4), w s * G s := by
      rw [← integral_const_mul]
      refine setIntegral_mono_on (hws_int.const_mul _)
        (hwG_int.mono_set (Set.Ioc_subset_Ioo_right (by norm_num))) measurableSet_Ioc fun s hs ↦ ?_
      have hs0 : 0 < s := hs.1
      have hs14 : s ≤ 1 / 4 := hs.2
      have hGs : G s = 5 / 21 := by dsimp [G]; rw [ite_eq_left hs14]
      rw [hGs]
      dsimp [w]
      have h1s : (3 / 4 : ℝ) ^ ((5 / 2 : ℝ) - 1) ≤ (1 - s) ^ ((5 / 2 : ℝ) - 1) :=
        Real.rpow_le_rpow (by norm_num) (by linarith) (by norm_num)
      have hs_pos : 0 < s ^ ((1 / 2 : ℝ) - 1) := Real.rpow_pos_of_pos hs0 _
      nlinarith
    rw [hws_val, mul_one] at hmono
    linarith
  have hP2 : (∫ s in Set.Ioc (1 / 4 : ℝ) (1 / 2), w s * G s) = 0 := by
    refine setIntegral_eq_zero_of_forall_eq_zero fun s hs ↦ ?_
    have hs14 : ¬ s ≤ 1 / 4 := not_le.mpr hs.1
    have hs12 : s ≤ 1 / 2 := hs.2
    have hGs : G s = 0 := by dsimp [G]; rw [ite_eq_right hs14, ite_eq_left hs12]
    rw [hGs, mul_zero]
  have hP3 : -(1 / 24 : ℝ) ≤ ∫ s in Set.Ioc (1 / 2 : ℝ) (3 / 4), w s * G s := by
    have h1 : IntegrableOn (fun s ↦ w s * G s) (Set.Ioc (1 / 2) (3 / 4)) :=
      (hwG_int.mono_set (Set.Ioo_subset_Ioo_left (by norm_num))).mono_set
        (Set.Ioc_subset_Ioo_right (by norm_num))
    calc -(1 / 24 : ℝ)
        = ∫ _ in Set.Ioc (1 / 2 : ℝ) (3 / 4), -(1 / 6 : ℝ) := by
          rw [setIntegral_const, Measure.real, Real.volume_Ioc,
            ENNReal.toReal_ofReal (by norm_num), smul_eq_mul]
          norm_num
      _ ≤ ∫ s in Set.Ioc (1 / 2 : ℝ) (3 / 4), w s * G s := by
          refine setIntegral_mono_on (integrableOn_const measure_Ioc_lt_top.ne) h1 measurableSet_Ioc
            fun s hs ↦ ?_
          have hs12 : 1 / 2 < s := hs.1
          have hs34 : s ≤ 3 / 4 := hs.2
          have hGs : G s = -(1 / 3 : ℝ) := by
            dsimp [G]
            rw [ite_eq_right (by linarith), ite_eq_right (by linarith), ite_eq_left hs34]
          rw [hGs]
          dsimp [w]
          have h1 : s ^ ((1 / 2 : ℝ) - 1) ≤ (1 / 2 : ℝ) ^ ((1 / 2 : ℝ) - 1) :=
            Real.rpow_le_rpow_of_nonpos (by norm_num) hs12.le (by norm_num)
          have h2 : (1 - s) ^ ((5 / 2 : ℝ) - 1) ≤ (1 / 2 : ℝ) ^ ((5 / 2 : ℝ) - 1) :=
            Real.rpow_le_rpow (by linarith) (by linarith) (by norm_num)
          have hprod : (1 / 2 : ℝ) ^ ((1 / 2 : ℝ) - 1) * (1 / 2 : ℝ) ^ ((5 / 2 : ℝ) - 1) =
            1 / 2 := by
            rw [← Real.rpow_add (by norm_num)]
            norm_num
          have h1_nn : 0 ≤ s ^ ((1 / 2 : ℝ) - 1) := Real.rpow_nonneg (by linarith) _
          have h2_nn : 0 ≤ (1 - s) ^ ((5 / 2 : ℝ) - 1) := Real.rpow_nonneg (by linarith) _
          nlinarith
  have hP4 : -(1 / 12 : ℝ) ≤ ∫ s in Set.Ioo (3 / 4 : ℝ) 1, w s * G s := by
    have h1 : IntegrableOn (fun s ↦ w s * G s) (Set.Ioo (3 / 4) 1) :=
      hwG_int.mono_set (Set.Ioo_subset_Ioo_left (by norm_num))
    have hlow_int : IntegrableOn (fun s : ℝ ↦ -(1 - s) ^ (1 / 2 : ℝ)) (Set.Ioo (3 / 4) 1) :=
      (((continuous_const.sub continuous_id).rpow_const
        (fun _ ↦ Or.inr (by norm_num))).neg.continuousOn.integrableOn_Icc).mono_set
        Set.Ioo_subset_Icc_self
    have hlow_val : (∫ s in Set.Ioo (3 / 4 : ℝ) 1, -(1 - s) ^ (1 / 2 : ℝ)) = -(1 / 12 : ℝ) := by
      rw [← MeasureTheory.integral_Ioc_eq_integral_Ioo,
        ← intervalIntegral.integral_of_le (by norm_num)]
      let F : ℝ → ℝ := fun s ↦ (2 / 3 : ℝ) * (1 - s) ^ (3 / 2 : ℝ)
      have hderiv : ∀ s ∈ Set.Ioo (3 / 4 : ℝ) 1,
          HasDerivAt F (-(1 - s) ^ (1 / 2 : ℝ)) s := fun s hs ↦ by
        have hpos : 0 < 1 - s := by linarith [hs.2]
        have hinner : HasDerivAt (fun x : ℝ ↦ 1 - x) (-1) s := (hasDerivAt_id s).const_sub 1
        have hpow := (hinner.rpow_const (p := (3 / 2 : ℝ)) (Or.inl hpos.ne')).const_mul (2 / 3 : ℝ)
        refine hpow.congr_deriv ?_
        have hexp : (3 / 2 : ℝ) - 1 = 1 / 2 := by norm_num
        rw [hexp]
        ring
      have hF_cont : Continuous F :=
        continuous_const.mul ((continuous_const.sub continuous_id).rpow_const
          (fun _ ↦ Or.inr (by norm_num)))
      have hint_d : IntervalIntegrable (fun s : ℝ ↦ -(1 - s) ^ (1 / 2 : ℝ)) volume (3 / 4) 1 :=
        ((continuous_const.sub continuous_id).rpow_const
          (fun _ ↦ Or.inr (by norm_num))).neg.intervalIntegrable (3 / 4) 1
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_tendsto
        (by norm_num : (3 / 4 : ℝ) < 1) hderiv hint_d
        (hF_cont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
        (hF_cont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)]
      dsimp [F]
      have h14 : ((1 / 4 : ℝ)) ^ (3 / 2 : ℝ) = 1 / 8 := by
        rw [show (3 / 2 : ℝ) = 1 + (1 / 2 : ℝ) by norm_num, Real.rpow_add (by norm_num),
          Real.rpow_one, ← Real.sqrt_eq_rpow, show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num,
          Real.sqrt_sq (by norm_num)]
        norm_num
      rw [show (1 - (1 : ℝ)) = 0 by norm_num, Real.zero_rpow (by norm_num),
        show (1 - (3 / 4 : ℝ)) = 1 / 4 by norm_num, h14]
      norm_num
    rw [← hlow_val]
    refine setIntegral_mono_on hlow_int h1 measurableSet_Ioo fun s hs ↦ ?_
    have hs34 : 3 / 4 < s := hs.1
    have hs1 : s < 1 := hs.2
    have hGs : G s = 1 - (1 - s) ^ (-1 : ℝ) := by
      dsimp [G]
      rw [ite_eq_right (by linarith), ite_eq_right (by linarith), ite_eq_right (by linarith)]
    rw [hGs]
    dsimp [w]
    have h1s_pos : 0 < 1 - s := by linarith
    have hs_pos : 0 < s := by linarith
    have hrew : s ^ ((1 / 2 : ℝ) - 1) * (1 - s) ^ ((5 / 2 : ℝ) - 1) *
        (1 - (1 - s) ^ (-1 : ℝ)) =
        -(s ^ (1 / 2 : ℝ) * (1 - s) ^ (1 / 2 : ℝ)) := by
      have ha : (1 - s) ^ ((5 / 2 : ℝ) - 1) * (1 - (1 - s) ^ (-1 : ℝ)) =
          (1 - s) ^ (3 / 2 : ℝ) - (1 - s) ^ (1 / 2 : ℝ) := by
        rw [show ((5 / 2 : ℝ) - 1) = 3 / 2 by norm_num, mul_sub, mul_one,
          ← Real.rpow_add h1s_pos, show (3 / 2 : ℝ) + -1 = 1 / 2 by norm_num]
      have hb : (1 - s) ^ (3 / 2 : ℝ) - (1 - s) ^ (1 / 2 : ℝ) =
          -s * (1 - s) ^ (1 / 2 : ℝ) := by
        rw [show (3 / 2 : ℝ) = 1 + (1 / 2 : ℝ) by norm_num, Real.rpow_add h1s_pos,
          Real.rpow_one]
        ring
      have hc : s ^ ((1 / 2 : ℝ) - 1) * (-s) = -(s ^ (1 / 2 : ℝ)) := by
        have h1 : s ^ ((1 / 2 : ℝ) - 1) * s = s ^ (1 / 2 : ℝ) := by
          conv_rhs => rw [show (1 / 2 : ℝ) = ((1 / 2 : ℝ) - 1) + 1 by norm_num]
          exact (Real.rpow_add_one hs_pos.ne' _).symm
        nlinarith
      rw [mul_assoc, ha, hb, ← mul_assoc, hc, neg_mul]
    rw [hrew, neg_le_neg_iff]
    have hs_le1 : s ^ (1 / 2 : ℝ) ≤ 1 := Real.rpow_le_one hs_pos.le hs1.le (by norm_num)
    exact mul_le_of_le_one_left (Real.rpow_nonneg h1s_pos.le _) hs_le1
  change 0 ≤ ∫ s in Set.Ioo (0 : ℝ) 1, w s * G s
  rw [hsplit]
  linarith

private lemma integral_log_beta_nonneg {u : ℝ} (hu : 0 < u) :
    0 ≤ ∫ s : ℝ, Real.log ((1 - u ^ 2) ^ 2 + 4 * u ^ 2 * (1 - s))
      ∂betaMeasure (1 / 2) (5 / 2) := by
  rcases le_or_gt u (1 / 2) with hu1 | hu1
  · exact integral_log_beta_nonneg_of_le_half hu hu1
  · rcases le_or_gt u 1 with hu2 | hu2
    · exact integral_log_beta_nonneg_of_half_le_one hu1.le hu2
    · exact integral_log_beta_nonneg_of_one_le hu2.le

private lemma integrable_norm_sub_sq_kotzSixDim (a : EuclideanSpace ℝ (Fin 6)) :
    Integrable (fun x : EuclideanSpace ℝ (Fin 6) ↦ ‖x - a‖ ^ 2)
      (sphericalLocationMeasure kotzSixDimDensity 0) := by
  have : IsProbabilityMeasure
      (sphericalLocationMeasure kotzSixDimDensity (0 : EuclideanSpace ℝ (Fin 6))) :=
    isSphericalLocationDensity_kotzSixDimDensity.isProbabilityMeasure_zero
  refine ((integrable_norm_sq_kotzSixDimDensity.const_mul 2).add
    (integrable_const (2 * ‖a‖ ^ 2))).mono'
    (by fun_prop : Measurable fun x : EuclideanSpace ℝ (Fin 6) ↦ ‖x - a‖ ^ 2).aestronglyMeasurable
    (Filter.Eventually.of_forall fun x ↦ ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  dsimp only [Pi.add_apply]
  have hsq : ‖x - a‖ ^ 2 ≤ (‖x‖ + ‖a‖) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le x a) 2
  nlinarith [sq_nonneg (‖x‖ - ‖a‖)]

private lemma integrable_log_one_add_norm_sub_sq_kotzSixDim (a : EuclideanSpace ℝ (Fin 6)) :
    Integrable (fun x : EuclideanSpace ℝ (Fin 6) ↦ Real.log (1 + ‖x - a‖ ^ 2))
      (sphericalLocationMeasure kotzSixDimDensity 0) := by
  refine (integrable_norm_sub_sq_kotzSixDim a).mono'
    (Real.measurable_log.comp (by fun_prop)).aestronglyMeasurable
    (Filter.Eventually.of_forall fun x ↦ ?_)
  have hnn : 0 ≤ Real.log (1 + ‖x - a‖ ^ 2) := Real.log_nonneg (by linarith [sq_nonneg ‖x - a‖])
  rw [Real.norm_of_nonneg hnn]
  exact (Real.log_le_sub_one_of_pos (by positivity)).trans_eq (by ring)

private lemma sphere_integral_log_one_add_pair {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (r : ℝ) (hr : 0 < r) {a : E} (ha : a ≠ 0) :
    (∫ u : sphere (0 : E) 1, Real.log (1 + ‖r • (u : E) - a‖ ^ 2)
        ∂TauCeti.Probability.uniformSphereMeasure E) =
      (1 / 2 : ℝ) * ∫ u : sphere (0 : E) 1,
        Real.log ((1 + r ^ 2 + ‖a‖ ^ 2) ^ 2 -
          4 * r ^ 2 * ‖a‖ ^ 2 * ⟪‖a‖⁻¹ • a, (u : E)⟫_ℝ ^ 2)
        ∂TauCeti.Probability.uniformSphereMeasure E := by
  let negE : E ≃ₗᵢ[ℝ] E := LinearIsometryEquiv.neg ℝ
  let T : sphere (0 : E) 1 → sphere (0 : E) 1 :=
    Subtype.map (⇑negE) fun x hx ↦ by simpa using hx
  have hT_meas : Measurable T := negE.continuous.measurable.subtype_map _
  have hneg_map : (TauCeti.Probability.uniformSphereMeasure E).map T =
      TauCeti.Probability.uniformSphereMeasure E :=
    negE.map_uniformSphereMeasure
  have hcont_sph : Continuous (fun u : sphere (0 : E) 1 ↦
      Real.log (1 + ‖r • (u : E) - a‖ ^ 2)) :=
    Continuous.log
      (continuous_const.add
        (((continuous_const.smul continuous_subtype_val).sub continuous_const).norm.pow 2))
      (fun u ↦ (add_pos_of_pos_of_nonneg zero_lt_one (sq_nonneg _)).ne')
  have hint_sph : Integrable (fun u : sphere (0 : E) 1 ↦
      Real.log (1 + ‖r • (u : E) - a‖ ^ 2)) (TauCeti.Probability.uniformSphereMeasure E) :=
    hcont_sph.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hcont_neg : Continuous (fun u : sphere (0 : E) 1 ↦
      Real.log (1 + ‖r • (-(u : E)) - a‖ ^ 2)) :=
    Continuous.log
      (continuous_const.add
        (((continuous_const.smul continuous_subtype_val.neg).sub continuous_const).norm.pow 2))
      (fun u ↦ (add_pos_of_pos_of_nonneg zero_lt_one (sq_nonneg _)).ne')
  have hint_neg : Integrable (fun u : sphere (0 : E) 1 ↦
      Real.log (1 + ‖r • (-(u : E)) - a‖ ^ 2)) (TauCeti.Probability.uniformSphereMeasure E) :=
    hcont_neg.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hneg_int : (∫ u : sphere (0 : E) 1, Real.log (1 + ‖r • (-(u : E)) - a‖ ^ 2)
      ∂TauCeti.Probability.uniformSphereMeasure E) =
      ∫ u : sphere (0 : E) 1, Real.log (1 + ‖r • (u : E) - a‖ ^ 2)
        ∂TauCeti.Probability.uniformSphereMeasure E := by
    have hint_map : AEStronglyMeasurable
        (fun u : sphere (0 : E) 1 ↦ Real.log (1 + ‖r • (u : E) - a‖ ^ 2))
        ((TauCeti.Probability.uniformSphereMeasure E).map T) := by
      rw [hneg_map]
      exact hint_sph.aestronglyMeasurable
    calc (∫ u : sphere (0 : E) 1, Real.log (1 + ‖r • (-(u : E)) - a‖ ^ 2)
          ∂TauCeti.Probability.uniformSphereMeasure E)
        = ∫ u : sphere (0 : E) 1,
            Real.log (1 + ‖r • ((T u : sphere (0 : E) 1) : E) - a‖ ^ 2)
            ∂TauCeti.Probability.uniformSphereMeasure E := rfl
      _ = ∫ u : sphere (0 : E) 1, Real.log (1 + ‖r • (u : E) - a‖ ^ 2)
            ∂((TauCeti.Probability.uniformSphereMeasure E).map T) :=
          (integral_map hT_meas.aemeasurable hint_map).symm
      _ = ∫ u : sphere (0 : E) 1, Real.log (1 + ‖r • (u : E) - a‖ ^ 2)
            ∂TauCeti.Probability.uniformSphereMeasure E := by rw [hneg_map]
  have hsum : 2 * (∫ u : sphere (0 : E) 1, Real.log (1 + ‖r • (u : E) - a‖ ^ 2)
      ∂TauCeti.Probability.uniformSphereMeasure E) =
      ∫ u : sphere (0 : E) 1,
        (Real.log (1 + ‖r • (u : E) - a‖ ^ 2) + Real.log (1 + ‖r • (-(u : E)) - a‖ ^ 2))
        ∂TauCeti.Probability.uniformSphereMeasure E := by
    rw [two_mul]
    nth_rw 2 [← hneg_int]
    rw [← integral_add hint_sph hint_neg]
  let v : E := ‖a‖⁻¹ • a
  have ha_norm_pos : 0 < ‖a‖ := norm_pos_iff.mpr ha
  have hlog_eq : ∀ u : sphere (0 : E) 1,
      Real.log (1 + ‖r • (u : E) - a‖ ^ 2) + Real.log (1 + ‖r • (-(u : E)) - a‖ ^ 2) =
      Real.log ((1 + r ^ 2 + ‖a‖ ^ 2) ^ 2 - 4 * r ^ 2 * ‖a‖ ^ 2 * ⟪v, (u : E)⟫_ℝ ^ 2) := by
    intro u
    have hu : ‖(u : E)‖ = 1 := norm_eq_of_mem_sphere u
    have hnr : ‖r • (u : E)‖ = r := by
      rw [norm_smul, hu, mul_one, Real.norm_of_nonneg hr.le]
    have hinner_au : ‖a‖ * ⟪v, (u : E)⟫_ℝ = ⟪a, (u : E)⟫_ℝ := by
      dsimp [v]
      rw [real_inner_smul_left, ← mul_assoc, mul_inv_cancel₀ ha_norm_pos.ne', one_mul]
    have h1 : 1 + ‖r • (u : E) - a‖ ^ 2 =
        (1 + r ^ 2 + ‖a‖ ^ 2) - 2 * r * ‖a‖ * ⟪v, (u : E)⟫_ℝ := by
      rw [norm_sub_sq_real, hnr, real_inner_smul_left, real_inner_comm a (u : E), ← hinner_au]
      ring
    have h2 : 1 + ‖r • (-(u : E)) - a‖ ^ 2 =
        (1 + r ^ 2 + ‖a‖ ^ 2) + 2 * r * ‖a‖ * ⟪v, (u : E)⟫_ℝ := by
      rw [smul_neg, neg_sub_left, norm_neg, norm_add_sq_real, hnr, real_inner_smul_right,
        ← hinner_au]
      ring
    rw [← Real.log_mul (add_pos_of_pos_of_nonneg zero_lt_one (sq_nonneg _)).ne'
      (add_pos_of_pos_of_nonneg zero_lt_one (sq_nonneg _)).ne', h1, h2]
    congr 1
    ring
  simp_rw [hlog_eq] at hsum
  dsimp only [v] at hsum
  linarith

private lemma sphere_integral_log_sq_inner_eq_beta {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (hd6 : Module.finrank ℝ E = 6) (r : ℝ) {a : E} (ha : a ≠ 0) :
    Integrable
        (fun s : ℝ ↦ Real.log ((1 + r ^ 2 + ‖a‖ ^ 2) ^ 2 - 4 * r ^ 2 * ‖a‖ ^ 2 * s))
        (betaMeasure (1 / 2) (5 / 2)) ∧
      (∫ u : sphere (0 : E) 1,
          Real.log ((1 + r ^ 2 + ‖a‖ ^ 2) ^ 2 -
            4 * r ^ 2 * ‖a‖ ^ 2 * ⟪‖a‖⁻¹ • a, (u : E)⟫_ℝ ^ 2)
          ∂TauCeti.Probability.uniformSphereMeasure E) =
        ∫ s : ℝ, Real.log ((1 + r ^ 2 + ‖a‖ ^ 2) ^ 2 - 4 * r ^ 2 * ‖a‖ ^ 2 * s)
          ∂betaMeasure (1 / 2) (5 / 2) := by
  let v : E := ‖a‖⁻¹ • a
  have ha_norm_pos : 0 < ‖a‖ := norm_pos_iff.mpr ha
  have hv_norm : ‖v‖ = 1 := by
    rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ ha_norm_pos.ne']
  have hsq_law :
      (TauCeti.Probability.uniformSphereMeasure E).map
        (fun u : sphere (0 : E) 1 ↦ ⟪v, (u : E)⟫_ℝ ^ 2) =
        betaMeasure (1 / 2) (5 / 2) := by
    have hd2 : 2 ≤ Module.finrank ℝ E := by omega
    rw [TauCeti.Probability.map_sq_inner_uniformSphereMeasure hd2 v, hv_norm, hd6]
    have h52 : (((6 : ℕ) : ℝ) - 1) / 2 = 5 / 2 := by norm_num
    have hid : (fun x : ℝ ↦ (1 : ℝ) ^ 2 * x) = id := by ext x; simp
    rw [h52, hid, Measure.map_id]
  have hpos_arg : ∀ u : sphere (0 : E) 1,
      (1 + r ^ 2 + ‖a‖ ^ 2) ^ 2 -
        4 * r ^ 2 * ‖a‖ ^ 2 * ⟪v, (u : E)⟫_ℝ ^ 2 ≠ 0 := by
    intro u
    have hcs : |⟪v, (u : E)⟫_ℝ| ≤ 1 := by
      simpa [hv_norm, norm_eq_of_mem_sphere u] using abs_real_inner_le_norm v (u : E)
    have hsq_le : ⟪v, (u : E)⟫_ℝ ^ 2 ≤ 1 := by
      nlinarith [abs_le.mp hcs]
    have hge1 : 1 ≤ (1 + r ^ 2 + ‖a‖ ^ 2) ^ 2 -
        4 * r ^ 2 * ‖a‖ ^ 2 * ⟪v, (u : E)⟫_ℝ ^ 2 := by
      nlinarith [sq_nonneg (r ^ 2 - ‖a‖ ^ 2), sq_nonneg r, sq_nonneg ‖a‖,
        mul_nonneg (mul_nonneg zero_le_four (mul_nonneg (sq_nonneg r) (sq_nonneg ‖a‖)))
          (sub_nonneg.mpr hsq_le)]
    linarith
  have hcont : Continuous (fun u : sphere (0 : E) 1 ↦
      Real.log ((1 + r ^ 2 + ‖a‖ ^ 2) ^ 2 -
        4 * r ^ 2 * ‖a‖ ^ 2 * ⟪v, (u : E)⟫_ℝ ^ 2)) :=
    Continuous.log
      (continuous_const.sub
        (continuous_const.mul ((continuous_const.inner continuous_subtype_val).pow 2)))
      hpos_arg
  have hint_u : Integrable (fun u : sphere (0 : E) 1 ↦
      Real.log ((1 + r ^ 2 + ‖a‖ ^ 2) ^ 2 -
        4 * r ^ 2 * ‖a‖ ^ 2 * ⟪v, (u : E)⟫_ℝ ^ 2))
      (TauCeti.Probability.uniformSphereMeasure E) :=
    hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hm_in : Measurable (fun u : sphere (0 : E) 1 ↦ ⟪v, (u : E)⟫_ℝ ^ 2) :=
    ((continuous_const.inner continuous_subtype_val).pow 2).measurable
  have hmeas_s : Measurable (fun s : ℝ ↦
      Real.log ((1 + r ^ 2 + ‖a‖ ^ 2) ^ 2 - 4 * r ^ 2 * ‖a‖ ^ 2 * s)) :=
    Real.measurable_log.comp (measurable_const.sub (measurable_const.mul measurable_id))
  have hβ_int : Integrable
      (fun s : ℝ ↦ Real.log ((1 + r ^ 2 + ‖a‖ ^ 2) ^ 2 - 4 * r ^ 2 * ‖a‖ ^ 2 * s))
      (betaMeasure (1 / 2) (5 / 2)) := by
    rw [← hsq_law]
    exact (integrable_map_measure hmeas_s.aestronglyMeasurable hm_in.aemeasurable).mpr hint_u
  refine ⟨hβ_int, ?_⟩
  dsimp only [v] at hm_in hsq_law
  have him := integral_map (μ := TauCeti.Probability.uniformSphereMeasure E)
    (f := fun s : ℝ ↦ Real.log ((1 + r ^ 2 + ‖a‖ ^ 2) ^ 2 - 4 * r ^ 2 * ‖a‖ ^ 2 * s))
    hm_in.aemeasurable hmeas_s.aestronglyMeasurable
  rw [hsq_law] at him
  exact him.symm

private lemma sphere_log_one_add_ge {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (hd6 : Module.finrank ℝ E = 6) {r : ℝ} (hr : 0 < r) {a : E} (ha : a ≠ 0) :
    Real.log (1 + r ^ 2) ≤
      ∫ u : sphere (0 : E) 1, Real.log (1 + ‖r • (u : E) - a‖ ^ 2)
        ∂TauCeti.Probability.uniformSphereMeasure E := by
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (M := E) (by omega)
  obtain ⟨hβ_int1, hmap_eq⟩ := sphere_integral_log_sq_inner_eq_beta hd6 r ha
  rw [sphere_integral_log_one_add_pair r hr ha, hmap_eq]
  let u₀ : ℝ := ‖a‖ / √(1 + r ^ 2)
  have ha_norm_pos : 0 < ‖a‖ := norm_pos_iff.mpr ha
  have hu₀_pos : 0 < u₀ := by positivity
  have ha_sq : ‖a‖ ^ 2 = (1 + r ^ 2) * u₀ ^ 2 := by
    dsimp [u₀]
    rw [div_pow, Real.sq_sqrt (by positivity)]
    field_simp [show 1 + r ^ 2 ≠ 0 by positivity]
  let Pβ := betaMeasure (1 / 2) (5 / 2)
  have : IsProbabilityMeasure Pβ :=
    ProbabilityTheory.isProbabilityMeasureBeta (by norm_num) (by norm_num)
  have hβ_int2 : Integrable
      (fun s : ℝ ↦ 2 * Real.log (1 + r ^ 2) +
        Real.log ((1 - u₀ ^ 2) ^ 2 + 4 * u₀ ^ 2 * (1 - s))) Pβ :=
    (integrable_const _).add (integrable_log_beta hu₀_pos)
  have hae_le : (fun s : ℝ ↦ 2 * Real.log (1 + r ^ 2) +
      Real.log ((1 - u₀ ^ 2) ^ 2 + 4 * u₀ ^ 2 * (1 - s))) ≤ᵐ[Pβ]
      fun s : ℝ ↦ Real.log ((1 + r ^ 2 + ‖a‖ ^ 2) ^ 2 - 4 * r ^ 2 * ‖a‖ ^ 2 * s) := by
    filter_upwards [TauCeti.Probability.ae_mem_Ioo_betaMeasure (1 / 2) (5 / 2)] with s hs
    have hs0 : 0 < s := hs.1
    have hs1 : s < 1 := hs.2
    have hX_pos : 0 < (1 - u₀ ^ 2) ^ 2 + 4 * u₀ ^ 2 * (1 - s) := by
      nlinarith [sq_pos_of_pos hu₀_pos]
    have h1r_pos : 0 < (1 + r ^ 2) ^ 2 := by positivity
    have hdiff : ((1 + r ^ 2 + ‖a‖ ^ 2) ^ 2 - 4 * r ^ 2 * ‖a‖ ^ 2 * s) -
        (1 + r ^ 2) ^ 2 * ((1 - u₀ ^ 2) ^ 2 + 4 * u₀ ^ 2 * (1 - s)) =
        4 * ‖a‖ ^ 2 * s := by
      rw [ha_sq]; ring
    have hfac : (1 + r ^ 2) ^ 2 * ((1 - u₀ ^ 2) ^ 2 + 4 * u₀ ^ 2 * (1 - s)) ≤
        (1 + r ^ 2 + ‖a‖ ^ 2) ^ 2 - 4 * r ^ 2 * ‖a‖ ^ 2 * s := by
      linarith [mul_nonneg (mul_nonneg zero_le_four (sq_nonneg ‖a‖)) hs0.le]
    have hlog_prod : Real.log ((1 + r ^ 2) ^ 2 * ((1 - u₀ ^ 2) ^ 2 + 4 * u₀ ^ 2 * (1 - s))) =
        2 * Real.log (1 + r ^ 2) + Real.log ((1 - u₀ ^ 2) ^ 2 + 4 * u₀ ^ 2 * (1 - s)) := by
      rw [Real.log_mul h1r_pos.ne' hX_pos.ne', Real.log_pow]
      norm_num
    linarith [Real.log_le_log (mul_pos h1r_pos hX_pos) hfac]
  have hmono_int := integral_mono_ae hβ_int2 hβ_int1 hae_le
  rw [integral_add (integrable_const _) (integrable_log_beta hu₀_pos),
    integral_const, probReal_univ, one_smul] at hmono_int
  linarith [integral_log_beta_nonneg hu₀_pos]

private lemma integral_log_one_add_norm_sq_le_sub_of_finrank_eq_six
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] (hd6 : Module.finrank ℝ E = 6)
    (hf : IsSphericalLocationDensity kotzSixDimDensity E)
    (hint0 : Integrable (fun x : E ↦ Real.log (1 + ‖x‖ ^ 2))
      (sphericalLocationMeasure kotzSixDimDensity 0))
    (hinta : ∀ a : E, Integrable (fun x : E ↦ Real.log (1 + ‖x - a‖ ^ 2))
      (sphericalLocationMeasure kotzSixDimDensity 0))
    (a : E) :
    (∫ x : E, Real.log (1 + ‖x‖ ^ 2) ∂sphericalLocationMeasure kotzSixDimDensity 0) ≤
      ∫ x : E, Real.log (1 + ‖x - a‖ ^ 2) ∂sphericalLocationMeasure kotzSixDimDensity 0 := by
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (M := E) (by omega)
  rcases eq_or_ne a 0 with rfl | ha
  · simpa only [sub_zero] using le_rfl
  rw [integral_sphericalLocationMeasure_eq_integral_radialMeasure hf 0 hint0,
    integral_sphericalLocationMeasure_eq_integral_radialMeasure hf 0 (hinta a)]
  have : IsProbabilityMeasure (TauCeti.Probability.uniformSphereMeasure E) :=
    TauCeti.Probability.isProbabilityMeasure_uniformSphereMeasure
  have h0_sp := integrable_sphere_integral_radialMeasure hf 0 hint0
  have ha_sp := integrable_sphere_integral_radialMeasure hf 0 (hinta a)
  refine integral_mono_ae h0_sp ha_sp
    ((ae_pos_radialMeasure (E := E) kotzSixDimDensity).mono fun r (hr : 0 < r) ↦ ?_)
  dsimp only
  simp only [zero_add]
  have hLHS : (∫ u : sphere (0 : E) 1, Real.log (1 + ‖r • (u : E)‖ ^ 2)
      ∂TauCeti.Probability.uniformSphereMeasure E) = Real.log (1 + r ^ 2) := by
    have hcongr : (fun u : sphere (0 : E) 1 ↦ Real.log (1 + ‖r • (u : E)‖ ^ 2)) =
        fun _ ↦ Real.log (1 + r ^ 2) := by
      ext u
      rw [norm_smul, norm_eq_of_mem_sphere u, mul_one, Real.norm_of_nonneg hr.le]
    rw [hcongr, integral_const, probReal_univ, one_smul]
  rw [hLHS]
  exact sphere_log_one_add_ge hd6 hr ha

private theorem integral_log_one_add_norm_sq_le_sub (a : EuclideanSpace ℝ (Fin 6)) :
    (∫ x : EuclideanSpace ℝ (Fin 6), Real.log (1 + ‖x‖ ^ 2)
        ∂sphericalLocationMeasure kotzSixDimDensity 0) ≤
      ∫ x : EuclideanSpace ℝ (Fin 6), Real.log (1 + ‖x - a‖ ^ 2)
        ∂sphericalLocationMeasure kotzSixDimDensity 0 :=
  integral_log_one_add_norm_sq_le_sub_of_finrank_eq_six finrank_euclideanSpace_fin
    isSphericalLocationDensity_kotzSixDimDensity
    integrable_log_one_add_norm_sq_kotzSixDimDensity
    integrable_log_one_add_norm_sub_sq_kotzSixDim a

/-- **Section 4.3 Dominance and Minimaxity Benchmark (`manuscrit.tex` lines 519–526)**:
in dimension `d = 6` (`E := EuclideanSpace ℝ (Fin 6)`) with weight `ω = 1 / 2`, six-dimensional
Kotz density `kotzSixDimDensity`, and log-loss `ρ(t) = log(1 + t)`, both the Baranchik estimator
(`s(t) = t / (t + 1)`, `a = 1`, i.e. `b = 1 / 2`) and the James–Stein estimator
(`s(t) = 1`, `a = 1`, i.e. `b = 1 / 2`) strictly dominate `id` (`DominatesUnder`) and are
minimax (`IsMinimaxDetEstimator`) among `AdditiveBalancedIntegrable` estimators. -/
theorem dominatesUnder_kotzSixDim_baranchik_and_jamesStein :
    let E := EuclideanSpace ℝ (Fin 6)
    let ω : ℝ := 1 / 2
    let f : ℝ → ℝ := kotzSixDimDensity
    let ρ : ℝ → ℝ := fun t ↦ Real.log (1 + t)
    let sBar : ℝ → ℝ := fun t ↦ t / (t + 1)
    let sJS : ℝ → ℝ := fun _ ↦ 1
    let R := additiveBalancedRisk ω ρ (id : E → E) id (sphericalLocationMeasure f)
    let 𝒜 := AdditiveBalancedIntegrable ω ρ (id : E → E) id (sphericalLocationMeasure f)
    DominatesUnder R (baranchikEstimator ω 1 sBar) id ∧
      IsMinimaxDetEstimator R 𝒜 (baranchikEstimator ω 1 sBar) ∧
      DominatesUnder R (baranchikEstimator ω 1 sJS) id ∧
      IsMinimaxDetEstimator R 𝒜 (baranchikEstimator ω 1 sJS) := by
  dsimp only
  have hd : 4 ≤ Module.finrank ℝ (EuclideanSpace ℝ (Fin 6)) := by
    rw [finrank_euclideanSpace_fin]
    norm_num
  have hω : (1 / 2 : ℝ) ∈ Set.Ico (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hf := isSphericalLocationDensity_kotzSixDimDensity
  have hnorm_sq := integrable_norm_sq_kotzSixDimDensity
  have hinv_norm_sq := integrable_inv_norm_sq_kotzSixDimDensity
  have hρ := isAdditiveLossFn_log_one_add
  have hρ1 : derivWithin (fun t : ℝ ↦ Real.log (1 + t)) (Set.Ici 0) 0 = 1 := by
    have hd0 : HasDerivWithinAt (fun t : ℝ ↦ Real.log (1 + t)) 1 (Set.Ici 0) 0 := by
      simpa using (((hasDerivAt_id (0 : ℝ)).const_add 1).log (by norm_num)).hasDerivWithinAt
    exact hd0.derivWithin (uniqueDiffWithinAt_Ici 0)
  have hsBar : IsBaranchikWeight (fun t : ℝ ↦ t / (t + 1)) :=
    isBaranchikWeight_div_add zero_le_one
  have hsJS : IsBaranchikWeight (fun _ : ℝ ↦ (1 : ℝ)) := isBaranchikWeight_const_one
  have ha_lt : (1 : ℝ) < additiveCutoff₄ (1 / 2) kotzSixDimDensity
      (fun t : ℝ ↦ Real.log (1 + t)) (EuclideanSpace ℝ (Fin 6)) :=
    one_lt_additiveCutoff₄_kotzSixDimDensity_log
  have hdomBar : DominatesUnder
      (additiveBalancedRisk (1 / 2) (fun t ↦ Real.log (1 + t)) id id
        (sphericalLocationMeasure (E := EuclideanSpace ℝ (Fin 6)) kotzSixDimDensity))
      (baranchikEstimator (1 / 2) 1 (fun t : ℝ ↦ t / (t + 1))) id :=
    dominatesUnder_additiveBalancedRisk_baranchik_id_of_lt_cutoff₄ hd hω hf hnorm_sq hinv_norm_sq
      hρ hρ1 hsBar zero_lt_one ha_lt
  have hdomJS : DominatesUnder
      (additiveBalancedRisk (1 / 2) (fun t ↦ Real.log (1 + t)) id id
        (sphericalLocationMeasure (E := EuclideanSpace ℝ (Fin 6)) kotzSixDimDensity))
      (baranchikEstimator (1 / 2) 1 (fun _ : ℝ ↦ (1 : ℝ))) id :=
    dominatesUnder_additiveBalancedRisk_baranchik_id_of_lt_cutoff₄ hd hω hf hnorm_sq hinv_norm_sq
      hρ hρ1 hsJS zero_lt_one ha_lt
  have hmin_id_unbal : IsMinimaxEstimator
      (fun θ d : EuclideanSpace ℝ (Fin 6) ↦ ENNReal.ofReal (Real.log (1 + ‖d - θ‖ ^ 2)))
      (sphericalLocationKernel kotzSixDimDensity hf) (Kernel.deterministic id measurable_id) :=
    isMinimaxEstimator_id_unbalanced_of_bestEquivariant hf (by simp)
      (fun _ ht ↦ hρ.nonneg ht) hρ.monotoneOn hρ.concaveOn
      integrable_log_one_add_norm_sq_kotzSixDimDensity integral_log_one_add_norm_sq_le_sub
  have hint_all : ∀ θ : EuclideanSpace ℝ (Fin 6),
      Integrable (fun x : EuclideanSpace ℝ (Fin 6) ↦ Real.log (1 + ‖id x - θ‖ ^ 2))
        (sphericalLocationMeasure kotzSixDimDensity θ) := fun θ ↦ by
    rw [← sphericalLocationMeasure_map_add kotzSixDimDensity θ]
    refine (integrable_map_measure
      (Real.measurable_log.comp
        (by fun_prop : Measurable fun x : EuclideanSpace ℝ (Fin 6) ↦
          1 + ‖id x - θ‖ ^ 2)).aestronglyMeasurable
      (measurable_add_const θ).aemeasurable).mpr ?_
    simpa only [Function.comp_def, id_eq, add_sub_cancel_right] using
      integrable_log_one_add_norm_sq_kotzSixDimDensity
  have hbdd_id : BddAbove (Set.range (unbalancedRisk (fun t ↦ Real.log (1 + t)) id
      (sphericalLocationMeasure (E := EuclideanSpace ℝ (Fin 6)) kotzSixDimDensity) id)) := by
    refine ⟨∫ x : EuclideanSpace ℝ (Fin 6), Real.log (1 + ‖x‖ ^ 2)
      ∂sphericalLocationMeasure kotzSixDimDensity 0, ?_⟩
    refine Set.forall_mem_range.mpr fun θ ↦ ?_
    rw [unbalancedRisk_def, integral_sphericalLocationMeasure_eq_integral_zero]
    simp only [id_eq, add_sub_cancel_right, le_rfl]
  have hmemBar : baranchikEstimator (1 / 2) 1 (fun t : ℝ ↦ t / (t + 1)) ∈
      AdditiveBalancedIntegrable (1 / 2) (fun t ↦ Real.log (1 + t)) id id
        (sphericalLocationMeasure (E := EuclideanSpace ℝ (Fin 6)) kotzSixDimDensity) :=
    (baranchikEstimator_mem_additiveBalancedIntegrable hd hω hf hnorm_sq hinv_norm_sq hρ
      hsBar 1).1
  have hmemJS : baranchikEstimator (1 / 2) 1 (fun _ : ℝ ↦ (1 : ℝ)) ∈
      AdditiveBalancedIntegrable (1 / 2) (fun t ↦ Real.log (1 + t)) id id
        (sphericalLocationMeasure (E := EuclideanSpace ℝ (Fin 6)) kotzSixDimDensity) :=
    (baranchikEstimator_mem_additiveBalancedIntegrable hd hω hf hnorm_sq hinv_norm_sq hρ
      hsJS 1).1
  have hminBar : IsMinimaxDetEstimator
      (additiveBalancedRisk (1 / 2) (fun t ↦ Real.log (1 + t)) id id
        (sphericalLocationMeasure (E := EuclideanSpace ℝ (Fin 6)) kotzSixDimDensity))
      (AdditiveBalancedIntegrable (1 / 2) (fun t ↦ Real.log (1 + t)) id id
        (sphericalLocationMeasure (E := EuclideanSpace ℝ (Fin 6)) kotzSixDimDensity))
      (baranchikEstimator (1 / 2) 1 (fun t : ℝ ↦ t / (t + 1))) :=
    isMinimax_additiveBalanced_of_weaklyDominates hω hρ.measurable (by simp)
      (fun _ ht ↦ hρ.nonneg ht) measurable_id (sphericalLocationKernel kotzSixDimDensity hf)
      hmin_id_unbal hint_all hbdd_id hmemBar hdomBar.weaklyDominatesUnder
  have hminJS : IsMinimaxDetEstimator
      (additiveBalancedRisk (1 / 2) (fun t ↦ Real.log (1 + t)) id id
        (sphericalLocationMeasure (E := EuclideanSpace ℝ (Fin 6)) kotzSixDimDensity))
      (AdditiveBalancedIntegrable (1 / 2) (fun t ↦ Real.log (1 + t)) id id
        (sphericalLocationMeasure (E := EuclideanSpace ℝ (Fin 6)) kotzSixDimDensity))
      (baranchikEstimator (1 / 2) 1 (fun _ : ℝ ↦ (1 : ℝ))) :=
    isMinimax_additiveBalanced_of_weaklyDominates hω hρ.measurable (by simp)
      (fun _ ht ↦ hρ.nonneg ht) measurable_id (sphericalLocationKernel kotzSixDimDensity hf)
      hmin_id_unbal hint_all hbdd_id hmemJS hdomJS.weaklyDominatesUnder
  exact ⟨hdomBar, hminBar, hdomJS, hminJS⟩

end KotzMinimax

end Papers.arxiv_2102_13083

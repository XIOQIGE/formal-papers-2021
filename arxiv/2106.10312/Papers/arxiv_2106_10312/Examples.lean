module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Suchandan Kayal, N. Balakrishnan, "Weighted
   fractional generalized cumulative past entropy and its properties", arXiv:2106.10312 (v2),
   https://arxiv.org/abs/2106.10312. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import «Papers».arxiv_2106_10312.Basic

import PaperLib.Analysis.LaplaceTransform.Quadrant.Monomial
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Integral.Gamma
import TauCeti.Probability.Distributions.Uniform.Basic

/-!
# Examples, Closed-Form Tables, and Stochastic-Order Counterexamples for WFGCPE

Explicit evaluations and counterexamples from Section 2 of *Weighted Fractional Generalized
Cumulative Past Entropy* (`arXiv:2106.10312v2`):
- **Example 2.1**: shifted uniform distributions `Unif(a, a + 1)` and
  `Unif(a + 1, a + 2)` (`a > 0`), showing equality of unweighted `CPE_γ` and strict separation
  under linear and quadratic weights `ψ(x) = x` and `ψ(x) = x²`.
- **Table 1**: closed-form `CPE_γ^ψ(X)` for Power (`K(x) = (x / b)^c`) and
  Fréchet (`K(x) = exp(-b x^(-c))`) distributions with `ψ(x) = x` and `ψ(x) = x²`.
- **Table 2**: closed-form normalized `NCPE_γ^ψ(X)` for Power and Fréchet
  distributions, repairing the spurious `Γ(γ + 1)` denominator factor in the paper's Power and
  Fréchet entries with counterexamples at `(1, 1, 2)` and `(1, 4, 2)`.
- **Usual stochastic order counterexamples** (`manuscript.tex:362-373`): power distributions
  ordered in `≤_st` exhibiting both signs of `CPE_γ^x(X₁) - CPE_γ^x(X₂)`.

## Main declarations

- `Papers.arxiv_2106_10312.example2_1_fracCumPastEntropy_eq`,
  `Papers.arxiv_2106_10312.example2_1_linear_weight`,
  `Papers.arxiv_2106_10312.example2_1_quadratic_weight`: Example 2.1.
- `Papers.arxiv_2106_10312.powerMeasure`, `Papers.arxiv_2106_10312.frechetMeasure`:
  canonical Power and Fréchet probability measures on `ℝ`.
- `Papers.arxiv_2106_10312.table1_power_linear`,
  `Papers.arxiv_2106_10312.table1_power_quadratic`,
  `Papers.arxiv_2106_10312.table1_frechet_linear`,
  `Papers.arxiv_2106_10312.table1_frechet_quadratic`: Table 1 closed-form expressions.
- `Papers.arxiv_2106_10312.table2_power_linear_repaired`,
  `Papers.arxiv_2106_10312.table2_power_quadratic_repaired`,
  `Papers.arxiv_2106_10312.table2_power_erratum_counterexample`,
  `Papers.arxiv_2106_10312.table2_frechet_linear_repaired`,
  `Papers.arxiv_2106_10312.table2_frechet_quadratic_repaired`,
  `Papers.arxiv_2106_10312.table2_frechet_erratum_counterexample`:
  Table 2 and counterexample witnesses.
- `Papers.arxiv_2106_10312.stochOrderLe_not_implies_wfCumPastEntropy_le`:
  Section 2.1 counterexample showing `X₁ ≤_st X₂` does not imply `CPE_γ^ψ(X₁) ≤ CPE_γ^ψ(X₂)`.

## Source correspondence

Corresponds to `manuscript.tex` (`arXiv:2106.10312v2`):
- Example 2.1 (`manuscript.tex:169-177`).
- Table 1 (`manuscript.tex:222-242`).
- Table 2 (`manuscript.tex:296-316`).
- Section 2.1 stochastic-order counterexample (`manuscript.tex:362-373`).

## Formalization notes

- **Formalization note 1 (`\label{tab2}`, `manuscript.tex:305,307`)**: the Power entries print a
  spurious `Γ(γ + 1)` denominator factor (witnessed by `table2_power_erratum_counterexample` at
  `(b, c, γ) = (1, 1, 2)`), and the Fréchet entries print `1 / (Γ(γ + 1))²` instead of
  `1 / Γ(γ + 1)` because `Γ(1 + 1)^γ = Γ(2)^γ = 1` (witnessed by
  `table2_frechet_erratum_counterexample` at `(b, c, γ) = (1, 4, 2)`).
-/

public section

noncomputable section

open Filter Function InformationTheory MeasureTheory ProbabilityTheory Set
open scoped ENNReal Topology

namespace Papers.arxiv_2106_10312

/-! ### 1. Master Gamma-Logarithmic Integral and Uniform-on-`(a, b)` Reduction -/

private lemma exp_neg_image_Ioi :
    (fun t : ℝ ↦ Real.exp (-t)) '' Set.Ioi (0 : ℝ) = Set.Ioo (0 : ℝ) 1 := by
  ext u
  simp only [Set.mem_image, Set.mem_Ioi, Set.mem_Ioo]
  constructor
  · rintro ⟨t, ht, rfl⟩
    exact ⟨Real.exp_pos _, Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr ht)⟩
  · rintro ⟨hu0, hu1⟩
    refine ⟨-Real.log u, neg_pos.mpr (Real.log_neg hu0 hu1), ?_⟩
    rw [neg_neg, Real.exp_log hu0]

/-- Master fractional logarithmic moment on `(0, 1)`:
`(Γ(γ + 1))⁻¹ * ∫ u in (0, 1), u ^ β * (-log u) ^ γ = (β + 1) ^ (-(γ + 1))`
for all `β > -1` and `γ > 0`. -/
lemma inv_gamma_mul_integral_Ioo_rpow_mul_neg_log_rpow {β γ : ℝ} (hβ : -1 < β) (hγ : 0 < γ) :
    (Real.Gamma (γ + 1))⁻¹ * ∫ u in Set.Ioo (0 : ℝ) 1, u ^ β * (-Real.log u) ^ γ =
      (β + 1) ^ (-(γ + 1)) := by
  have hβ1 : 0 < β + 1 := by linarith
  have hjac : ∫ u in Set.Ioo (0 : ℝ) 1, u ^ β * (-Real.log u) ^ γ =
      ∫ t in Set.Ioi (0 : ℝ), Real.exp (-((β + 1) * t)) * t ^ γ := by
    rw [← exp_neg_image_Ioi, MeasureTheory.integral_image_eq_integral_abs_deriv_smul
      measurableSet_Ioi (fun t _ ↦ ((hasDerivAt_neg t).exp).hasDerivWithinAt)
      (fun t₁ _ t₂ _ h ↦ neg_inj.mp (Real.exp_injective h))]
    refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
    rw [mul_neg_one, abs_neg, abs_of_pos (Real.exp_pos _), smul_eq_mul, Real.log_exp, neg_neg,
      ← Real.exp_mul, ← mul_assoc, ← Real.exp_add]
    congr 2
    ring
  rw [hjac, integral_exp_neg_mul_rpow_Ioi (by linarith) hβ1, ← div_eq_inv_mul,
    div_div_cancel_left₀ (Real.Gamma_pos_of_pos (by linarith)).ne',
    Real.rpow_neg hβ1.le]

private lemma integrableOn_Ioo_rpow_mul_neg_log_rpow {β γ : ℝ} (hβ : -1 < β) (hγ : 0 < γ) :
    IntegrableOn (fun u : ℝ ↦ u ^ β * (-Real.log u) ^ γ) (Set.Ioo 0 1) := by
  have heq := inv_gamma_mul_integral_Ioo_rpow_mul_neg_log_rpow hβ hγ
  have hne : ∫ u in Set.Ioo (0 : ℝ) 1, u ^ β * (-Real.log u) ^ γ ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at heq
    exact (Real.rpow_pos_of_pos (by linarith : 0 < β + 1) _).ne' heq.symm
  by_contra hnot
  exact hne (integral_undef hnot)

private lemma integral_Ioo_rpow {β : ℝ} (hβ : -1 < β) :
    ∫ u in Set.Ioo (0 : ℝ) 1, u ^ β = (β + 1)⁻¹ := by
  have hβ1 : 0 < β + 1 := by linarith
  have hjac : ∫ u in Set.Ioo (0 : ℝ) 1, u ^ β =
      ∫ t in Set.Ioi (0 : ℝ), Real.exp (-((β + 1) * t)) * t ^ (0 : ℝ) := by
    rw [← exp_neg_image_Ioi, MeasureTheory.integral_image_eq_integral_abs_deriv_smul
      measurableSet_Ioi (fun t _ ↦ ((hasDerivAt_neg t).exp).hasDerivWithinAt)
      (fun t₁ _ t₂ _ h ↦ neg_inj.mp (Real.exp_injective h))]
    refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
    rw [mul_neg_one, abs_neg, abs_of_pos (Real.exp_pos _), smul_eq_mul, Real.rpow_zero, mul_one,
      ← Real.exp_mul, ← Real.exp_add]
    congr 1
    ring
  rw [hjac, integral_exp_neg_mul_rpow_Ioi (by norm_num) hβ1, zero_add, Real.Gamma_one,
    Real.rpow_one, one_div]

/-- General WFGCPE formula for `Unif(a, b)` with `0 ≤ a < b` and `γ > 0`. -/
lemma wfCumPastEntropy_uniformMeasure {a b γ : ℝ} (ha : 0 ≤ a) (hab : a < b) (hγ : 0 < γ)
    (ψ : ℝ → ℝ) :
    wfCumPastEntropy (TauCeti.Probability.uniformMeasure a b) ψ γ ⊤ =
      (b - a) * (Real.Gamma (γ + 1))⁻¹ *
        ∫ u in Set.Ioo (0 : ℝ) 1, ψ (a + (b - a) * u) * u * (-Real.log u) ^ γ := by
  set μ := TauCeti.Probability.uniformMeasure a b
  have hba : 0 < b - a := sub_pos.mpr hab
  rw [wfCumPastEntropy_def, supportInterval_top]
  have hset : ∫ x in Set.Ioi (0 : ℝ), ψ x * cdf μ x * (-Real.log (cdf μ x)) ^ γ =
      ∫ x in Set.Ioo a b, ψ x * ((x - a) / (b - a)) * (-Real.log ((x - a) / (b - a))) ^ γ := by
    have hae : (Set.Ioi (0 : ℝ)).indicator
        (fun x : ℝ ↦ ψ x * cdf μ x * (-Real.log (cdf μ x)) ^ γ) =ᵐ[volume]
        (Set.Ioo a b).indicator
          (fun x : ℝ ↦ ψ x * ((x - a) / (b - a)) * (-Real.log ((x - a) / (b - a))) ^ γ) := by
      filter_upwards [((Set.countable_singleton a).union (Set.countable_singleton b)).ae_notMem
        volume] with x hx
      have hxa : x ≠ a := fun h ↦ hx (Or.inl h)
      have hxb : x ≠ b := fun h ↦ hx (Or.inr h)
      by_cases hxab : x ∈ Set.Ioo a b
      · have hx0 : 0 < x := lt_of_le_of_lt ha hxab.1
        rw [Set.indicator_of_mem hx0, Set.indicator_of_mem hxab]
        have hcdf : cdf μ x = (x - a) / (b - a) := by
          rw [TauCeti.Probability.cdf_uniformMeasure hab,
            ite_eq_right (not_le.mpr hxab.1), ite_eq_right (not_le.mpr hxab.2)]
        simp [hcdf]
      · rw [Set.indicator_of_notMem hxab]
        by_cases hx0 : 0 < x
        · rw [Set.indicator_of_mem hx0]
          by_cases hxa' : x < a
          · have hcdf0 : cdf μ x = 0 := by
              rw [TauCeti.Probability.cdf_uniformMeasure hab, ite_eq_left hxa'.le]
            simp [hcdf0]
          · have hbx : b < x := by
              have h1 : a ≤ x := not_lt.mp hxa'
              have h2 : b ≤ x := not_lt.mp fun h ↦ hxab ⟨lt_of_le_of_ne h1 (Ne.symm hxa), h⟩
              exact lt_of_le_of_ne h2 (Ne.symm hxb)
            have hcdf1 : cdf μ x = 1 := by
              rw [TauCeti.Probability.cdf_uniformMeasure hab,
                ite_eq_right (not_le.mpr (hab.trans hbx)), ite_eq_left hbx.le]
            simp [hcdf1, Real.zero_rpow hγ.ne']
        · rw [Set.indicator_of_notMem hx0]
    rw [← integral_indicator measurableSet_Ioi, ← integral_indicator measurableSet_Ioo]
    exact integral_congr_ae hae
  have himg : (fun u : ℝ ↦ a + (b - a) * u) '' Set.Ioo (0 : ℝ) 1 = Set.Ioo a b := by
    ext x
    simp only [Set.mem_image, Set.mem_Ioo]
    constructor
    · rintro ⟨u, ⟨hu0, hu1⟩, rfl⟩
      exact ⟨by nlinarith, by nlinarith⟩
    · rintro ⟨hxa, hxb⟩
      refine ⟨(x - a) / (b - a), ⟨div_pos (sub_pos.mpr hxa) hba,
        (div_lt_one hba).mpr (by linarith)⟩, ?_⟩
      field_simp [hba.ne']; ring
  have hderiv : ∀ u ∈ Set.Ioo (0 : ℝ) 1,
      HasDerivWithinAt (fun u : ℝ ↦ a + (b - a) * u) (b - a) (Set.Ioo 0 1) u := by
    intro u _
    have h1 : HasDerivAt (fun x : ℝ ↦ a + (b - a) * x) (b - a) u := by
      simpa using ((hasDerivAt_id u).const_mul (b - a)).const_add a
    exact h1.hasDerivWithinAt
  have hinj : InjOn (fun u : ℝ ↦ a + (b - a) * u) (Set.Ioo (0 : ℝ) 1) := by
    intro u₁ _ u₂ _ h
    exact mul_left_cancel₀ hba.ne' (add_left_cancel h)
  rw [hset, ← himg, MeasureTheory.integral_image_eq_integral_abs_deriv_smul
    measurableSet_Ioo hderiv hinj]
  have hcongr : ∫ u in Set.Ioo (0 : ℝ) 1,
      |b - a| • (ψ (a + (b - a) * u) * (((a + (b - a) * u) - a) / (b - a)) *
        (-Real.log (((a + (b - a) * u) - a) / (b - a))) ^ γ) =
      (b - a) * ∫ u in Set.Ioo (0 : ℝ) 1, ψ (a + (b - a) * u) * u * (-Real.log u) ^ γ := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioo fun u _ ↦ ?_
    have hsub : ((a + (b - a) * u) - a) / (b - a) = u := by field_simp [hba.ne']; ring
    rw [abs_of_pos hba, smul_eq_mul, hsub]
  rw [hcongr]
  ring

/-! ### 2. Example 2.1: Shifted Uniform Distributions -/

/-- Example 2.1 (`\label{ex2.1}`, unweighted): for `a > 0` and `γ > 0`,
`CPE_γ(Unif(a, a + 1)) = 1 / 2^(γ + 1) = CPE_γ(Unif(a + 1, a + 2))`. -/
theorem example2_1_fracCumPastEntropy_eq {a γ : ℝ} (ha : 0 < a) (hγ : 0 < γ) :
    fracCumPastEntropy (TauCeti.Probability.uniformMeasure a (a + 1)) γ ⊤ =
      1 / (2 : ℝ) ^ (γ + 1) ∧
    fracCumPastEntropy (TauCeti.Probability.uniformMeasure (a + 1) (a + 2)) γ ⊤ =
      1 / (2 : ℝ) ^ (γ + 1) := by
  have heval : ∀ c : ℝ, 0 ≤ c →
      fracCumPastEntropy (TauCeti.Probability.uniformMeasure c (c + 1)) γ ⊤ =
        1 / (2 : ℝ) ^ (γ + 1) := by
    intro c hc
    rw [fracCumPastEntropy_def, wfCumPastEntropy_uniformMeasure hc (by linarith) hγ]
    have hdiff : c + 1 - c = 1 := by ring
    rw [hdiff, one_mul]
    have hfun : (fun u : ℝ ↦ (1 : ℝ) * u * (-Real.log u) ^ γ) =
        (fun u : ℝ ↦ u ^ (1 : ℝ) * (-Real.log u) ^ γ) := by
      ext u; simp
    rw [hfun, inv_gamma_mul_integral_Ioo_rpow_mul_neg_log_rpow (by norm_num) hγ,
      Real.rpow_neg (by norm_num), inv_eq_one_div]
    norm_num
  have h1 := heval a ha.le
  have h2 := heval (a + 1) (by linarith)
  rw [show a + 1 + 1 = a + 2 by ring] at h2
  exact ⟨h1, h2⟩

/-- Example 2.1 (`\label{ex2.1}`, linear weight `ψ(x) = x`):
`CPE_γ^x(Unif(a, a + 1)) = 1 / 3^(γ + 1) + a / 2^(γ + 1)`,
`CPE_γ^x(Unif(a + 1, a + 2)) = 1 / 3^(γ + 1) + (a + 1) / 2^(γ + 1)`,
and `CPE_γ^x(X₁) < CPE_γ^x(X₂)`. -/
theorem example2_1_linear_weight {a γ : ℝ} (ha : 0 < a) (hγ : 0 < γ) :
    wfCumPastEntropy (TauCeti.Probability.uniformMeasure a (a + 1)) (fun x ↦ x) γ ⊤ =
      1 / (3 : ℝ) ^ (γ + 1) + a / (2 : ℝ) ^ (γ + 1) ∧
    wfCumPastEntropy (TauCeti.Probability.uniformMeasure (a + 1) (a + 2)) (fun x ↦ x) γ ⊤ =
      1 / (3 : ℝ) ^ (γ + 1) + (a + 1) / (2 : ℝ) ^ (γ + 1) ∧
    wfCumPastEntropy (TauCeti.Probability.uniformMeasure a (a + 1)) (fun x ↦ x) γ ⊤ <
      wfCumPastEntropy (TauCeti.Probability.uniformMeasure (a + 1) (a + 2)) (fun x ↦ x) γ ⊤ := by
  have heval : ∀ c : ℝ, 0 ≤ c →
      wfCumPastEntropy (TauCeti.Probability.uniformMeasure c (c + 1)) (fun x ↦ x) γ ⊤ =
        1 / (3 : ℝ) ^ (γ + 1) + c / (2 : ℝ) ^ (γ + 1) := by
    intro c hc
    rw [wfCumPastEntropy_uniformMeasure hc (by linarith) hγ]
    have hdiff : c + 1 - c = 1 := by ring
    rw [hdiff, one_mul]
    have hcongr : ∫ u in Set.Ioo (0 : ℝ) 1, (c + 1 * u) * u * (-Real.log u) ^ γ =
        ∫ u in Set.Ioo (0 : ℝ) 1,
          (u ^ (2 : ℝ) * (-Real.log u) ^ γ + c * (u ^ (1 : ℝ) * (-Real.log u) ^ γ)) := by
      refine setIntegral_congr_fun measurableSet_Ioo fun u _ ↦ ?_
      simp only [Real.rpow_two, Real.rpow_one]; ring
    have hint2 := integrableOn_Ioo_rpow_mul_neg_log_rpow (β := 2) (by norm_num) hγ
    have hint1 := (integrableOn_Ioo_rpow_mul_neg_log_rpow (β := 1) (by norm_num) hγ).const_mul c
    rw [hcongr, integral_add hint2 hint1, integral_const_mul, mul_add,
      inv_gamma_mul_integral_Ioo_rpow_mul_neg_log_rpow (by norm_num) hγ,
      ← mul_assoc, mul_comm _ c, mul_assoc,
      inv_gamma_mul_integral_Ioo_rpow_mul_neg_log_rpow (by norm_num) hγ,
      Real.rpow_neg (by norm_num), Real.rpow_neg (by norm_num),
      inv_eq_one_div, inv_eq_one_div, ← mul_div_assoc, mul_one]
    norm_num
  have h1 := heval a ha.le
  have h2 := heval (a + 1) (by linarith)
  rw [show a + 1 + 1 = a + 2 by ring] at h2
  refine ⟨h1, h2, ?_⟩
  rw [h1, h2]
  have hpos : 0 < (2 : ℝ) ^ (γ + 1) := Real.rpow_pos_of_pos (by norm_num) _
  have hlt : a / (2 : ℝ) ^ (γ + 1) < (a + 1) / (2 : ℝ) ^ (γ + 1) :=
    div_lt_div_of_pos_right (by linarith) hpos
  linarith

/-- Example 2.1 (`\label{ex2.1}`, quadratic weight `ψ(x) = x²`):
`CPE_γ^{x²}(Unif(a, a + 1)) = 1 / 4^(γ + 1) + 2a / 3^(γ + 1) + a² / 2^(γ + 1)`,
`CPE_γ^{x²}(Unif(a + 1, a + 2)) = 1 / 4^(γ + 1) + 2(a + 1) / 3^(γ + 1) + (a + 1)² / 2^(γ + 1)`,
and `CPE_γ^{x²}(X₁) < CPE_γ^{x²}(X₂)`. -/
theorem example2_1_quadratic_weight {a γ : ℝ} (ha : 0 < a) (hγ : 0 < γ) :
    wfCumPastEntropy (TauCeti.Probability.uniformMeasure a (a + 1)) (fun x ↦ x ^ 2) γ ⊤ =
      1 / (4 : ℝ) ^ (γ + 1) + 2 * a / (3 : ℝ) ^ (γ + 1) + a ^ 2 / (2 : ℝ) ^ (γ + 1) ∧
    wfCumPastEntropy (TauCeti.Probability.uniformMeasure (a + 1) (a + 2)) (fun x ↦ x ^ 2) γ ⊤ =
      1 / (4 : ℝ) ^ (γ + 1) + 2 * (a + 1) / (3 : ℝ) ^ (γ + 1) +
        (a + 1) ^ 2 / (2 : ℝ) ^ (γ + 1) ∧
    wfCumPastEntropy (TauCeti.Probability.uniformMeasure a (a + 1)) (fun x ↦ x ^ 2) γ ⊤ <
      wfCumPastEntropy (TauCeti.Probability.uniformMeasure (a + 1) (a + 2))
        (fun x ↦ x ^ 2) γ ⊤ := by
  have heval : ∀ c : ℝ, 0 ≤ c →
      wfCumPastEntropy (TauCeti.Probability.uniformMeasure c (c + 1)) (fun x ↦ x ^ 2) γ ⊤ =
        1 / (4 : ℝ) ^ (γ + 1) + 2 * c / (3 : ℝ) ^ (γ + 1) + c ^ 2 / (2 : ℝ) ^ (γ + 1) := by
    intro c hc
    rw [wfCumPastEntropy_uniformMeasure hc (by linarith) hγ]
    have hdiff : c + 1 - c = 1 := by ring
    rw [hdiff, one_mul]
    have hcongr : ∫ u in Set.Ioo (0 : ℝ) 1, (c + 1 * u) ^ 2 * u * (-Real.log u) ^ γ =
        ∫ u in Set.Ioo (0 : ℝ) 1,
          ((u ^ (3 : ℝ) * (-Real.log u) ^ γ +
            (2 * c) * (u ^ (2 : ℝ) * (-Real.log u) ^ γ)) +
            c ^ 2 * (u ^ (1 : ℝ) * (-Real.log u) ^ γ)) := by
      refine setIntegral_congr_fun measurableSet_Ioo fun u hu ↦ ?_
      have hu3 : u ^ (3 : ℝ) = u ^ 2 * u := by
        rw [show (3 : ℝ) = 2 + 1 by norm_num, Real.rpow_add hu.1, Real.rpow_two, Real.rpow_one]
      rw [hu3, Real.rpow_two, Real.rpow_one]
      ring
    have hint3 := integrableOn_Ioo_rpow_mul_neg_log_rpow (β := 3) (by norm_num) hγ
    have hint2 :=
      (integrableOn_Ioo_rpow_mul_neg_log_rpow (β := 2) (by norm_num) hγ).const_mul (2 * c)
    have hint1 :=
      (integrableOn_Ioo_rpow_mul_neg_log_rpow (β := 1) (by norm_num) hγ).const_mul (c ^ 2)
    have hint32 : Integrable
        (fun u ↦ u ^ (3 : ℝ) * (-Real.log u) ^ γ + 2 * c * (u ^ (2 : ℝ) * (-Real.log u) ^ γ))
        (volume.restrict (Set.Ioo 0 1)) := Integrable.add hint3.integrable hint2
    rw [hcongr, integral_add hint32 hint1, integral_add hint3 hint2,
      integral_const_mul, integral_const_mul, mul_add, mul_add,
      inv_gamma_mul_integral_Ioo_rpow_mul_neg_log_rpow (by norm_num) hγ,
      ← mul_assoc, mul_comm _ (2 * c), mul_assoc,
      inv_gamma_mul_integral_Ioo_rpow_mul_neg_log_rpow (by norm_num) hγ,
      ← mul_assoc, mul_comm _ (c ^ 2), mul_assoc, mul_assoc,
      inv_gamma_mul_integral_Ioo_rpow_mul_neg_log_rpow (by norm_num) hγ,
      Real.rpow_neg (by norm_num), Real.rpow_neg (by norm_num), Real.rpow_neg (by norm_num),
      inv_eq_one_div, inv_eq_one_div, inv_eq_one_div]
    norm_num; ring
  have h1 := heval a ha.le
  have h2 := heval (a + 1) (by linarith)
  rw [show a + 1 + 1 = a + 2 by ring] at h2
  refine ⟨h1, h2, ?_⟩
  rw [h1, h2]
  have hpos3 : 0 < (3 : ℝ) ^ (γ + 1) := Real.rpow_pos_of_pos (by norm_num) _
  have hpos2 : 0 < (2 : ℝ) ^ (γ + 1) := Real.rpow_pos_of_pos (by norm_num) _
  have hlt3 : 2 * a / (3 : ℝ) ^ (γ + 1) < 2 * (a + 1) / (3 : ℝ) ^ (γ + 1) :=
    div_lt_div_of_pos_right (by linarith) hpos3
  have hlt2 : a ^ 2 / (2 : ℝ) ^ (γ + 1) < (a + 1) ^ 2 / (2 : ℝ) ^ (γ + 1) :=
    div_lt_div_of_pos_right (by nlinarith) hpos2
  linarith

/-! ### 3. Power Distribution -/

/-- Canonical Power probability measure on `ℝ` with CDF `K(x) = (x / b)^c` on `(0, b)`
(`b > 0`, `c > 0`). -/
def powerMeasure (b c : ℝ) : Measure ℝ :=
  volume.withDensity
    (fun x : ℝ ↦ ENNReal.ofReal ((Set.Ioo (0 : ℝ) b).indicator
      (fun x ↦ c / b * (x / b) ^ (c - 1)) x))

private lemma integral_Ioo_powerDensity {b c x : ℝ} (hb : 0 < b) (hc : 0 < c) (hx : 0 < x) :
    ∫ t in Set.Ioo (0 : ℝ) x, c / b * (t / b) ^ (c - 1) = (x / b) ^ c := by
  have himg : (fun u : ℝ ↦ x * u) '' Set.Ioo (0 : ℝ) 1 = Set.Ioo (0 : ℝ) x := by
    ext t
    simp only [Set.mem_image, Set.mem_Ioo]
    constructor
    · rintro ⟨u, ⟨hu0, hu1⟩, rfl⟩
      exact ⟨mul_pos hx hu0, by nlinarith⟩
    · rintro ⟨ht0, htx⟩
      refine ⟨t / x, ⟨div_pos ht0 hx, (div_lt_one hx).mpr htx⟩, ?_⟩
      field_simp [hx.ne']
  have hderiv : ∀ u ∈ Set.Ioo (0 : ℝ) 1,
      HasDerivWithinAt (fun u : ℝ ↦ x * u) x (Set.Ioo 0 1) u := fun u _ ↦ by
    simpa using ((hasDerivAt_id u).const_mul x).hasDerivWithinAt
  have hinj : InjOn (fun u : ℝ ↦ x * u) (Set.Ioo (0 : ℝ) 1) := fun _ _ _ _ h ↦
    mul_left_cancel₀ hx.ne' h
  rw [← himg, MeasureTheory.integral_image_eq_integral_abs_deriv_smul
    measurableSet_Ioo hderiv hinj]
  have hcongr : ∫ u in Set.Ioo (0 : ℝ) 1, |x| • (c / b * (x * u / b) ^ (c - 1)) =
      (c * (x / b) ^ c) * ∫ u in Set.Ioo (0 : ℝ) 1, u ^ (c - 1) := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioo fun u hu ↦ ?_
    rw [abs_of_pos hx, smul_eq_mul, show x * u / b = (x / b) * u by ring,
      Real.mul_rpow (div_nonneg hx.le hb.le) hu.1.le,
      show c = (c - 1) + 1 by ring, Real.rpow_add (div_pos hx hb), Real.rpow_one]
    ring_nf
  rw [hcongr, integral_Ioo_rpow (by linarith)]
  field_simp [hc.ne']
  ring

/-- `powerMeasure b c` is a probability measure whenever `b > 0` and `c > 0`. -/
lemma isProbabilityMeasure_powerMeasure {b c : ℝ} (hb : 0 < b) (hc : 0 < c) :
    IsProbabilityMeasure (powerMeasure b c) := by
  have hint1 := integral_Ioo_powerDensity hb hc hb
  rw [div_self hb.ne', Real.one_rpow] at hint1
  have hint_on : IntegrableOn (fun x : ℝ ↦ c / b * (x / b) ^ (c - 1)) (Set.Ioo 0 b) := by
    by_contra hnot
    exact one_ne_zero (hint1.symm.trans (integral_undef hnot))
  have hnn : ∀ x ∈ Set.Ioo (0 : ℝ) b, 0 ≤ c / b * (x / b) ^ (c - 1) := fun x hx ↦
    mul_nonneg (div_nonneg hc.le hb.le) (Real.rpow_nonneg (div_nonneg hx.1.le hb.le) _)
  refine ⟨?_⟩
  rw [powerMeasure, withDensity_apply _ MeasurableSet.univ, setLIntegral_univ]
  have hind : (fun x : ℝ ↦ ENNReal.ofReal ((Set.Ioo (0 : ℝ) b).indicator
      (fun x ↦ c / b * (x / b) ^ (c - 1)) x)) =
      (Set.Ioo (0 : ℝ) b).indicator
        (fun x ↦ ENNReal.ofReal (c / b * (x / b) ^ (c - 1))) := by
    ext x; by_cases hx : x ∈ Set.Ioo (0 : ℝ) b <;> simp [hx]
  rw [hind, lintegral_indicator measurableSet_Ioo,
    ← ofReal_integral_eq_lintegral_ofReal hint_on
      (ae_restrict_of_forall_mem measurableSet_Ioo hnn),
    hint1, ENNReal.ofReal_one]

lemma powerMeasure_Iio_zero {b c : ℝ} : powerMeasure b c (Set.Iio 0) = 0 := by
  rw [powerMeasure, withDensity_apply _ measurableSet_Iio]
  refine setLIntegral_eq_zero measurableSet_Iio fun x hx ↦ ?_
  have hnot : x ∉ Set.Ioo (0 : ℝ) b := fun h ↦ not_lt.mpr h.1.le hx
  simp [hnot]

lemma cdf_powerMeasure_of_le_zero {b c x : ℝ} (hb : 0 < b) (hc : 0 < c) (hx : x ≤ 0) :
    cdf (powerMeasure b c) x = 0 := by
  have : IsProbabilityMeasure (powerMeasure b c) := isProbabilityMeasure_powerMeasure hb hc
  rw [cdf_eq_real, Measure.real_def, powerMeasure, withDensity_apply _ measurableSet_Iic]
  have h0 : ∫⁻ t in Set.Iic x, ENNReal.ofReal ((Set.Ioo (0 : ℝ) b).indicator
      (fun t ↦ c / b * (t / b) ^ (c - 1)) t) = 0 := by
    refine setLIntegral_eq_zero measurableSet_Iic fun t ht ↦ ?_
    have hnot : t ∉ Set.Ioo (0 : ℝ) b := fun h ↦ not_lt.mpr (ht.trans hx) h.1
    simp [hnot]
  rw [h0, ENNReal.toReal_zero]

lemma cdf_powerMeasure_of_mem_Ioo {b c x : ℝ} (hb : 0 < b) (hc : 0 < c)
    (hx : x ∈ Set.Ioo (0 : ℝ) b) :
    cdf (powerMeasure b c) x = (x / b) ^ c := by
  have : IsProbabilityMeasure (powerMeasure b c) := isProbabilityMeasure_powerMeasure hb hc
  have hintx := integral_Ioo_powerDensity hb hc hx.1
  have hint_on : IntegrableOn (fun t : ℝ ↦ c / b * (t / b) ^ (c - 1)) (Set.Ioo 0 x) := by
    by_contra hnot
    have h0 : (x / b) ^ c = 0 := hintx.symm.trans (integral_undef hnot)
    exact (Real.rpow_pos_of_pos (div_pos hx.1 hb) c).ne' h0
  have hnn : ∀ t ∈ Set.Ioo (0 : ℝ) x, 0 ≤ c / b * (t / b) ^ (c - 1) := fun t ht ↦
    mul_nonneg (div_nonneg hc.le hb.le) (Real.rpow_nonneg (div_nonneg ht.1.le hb.le) _)
  rw [cdf_eq_real, Measure.real_def, powerMeasure, withDensity_apply _ measurableSet_Iic]
  have hae : (Set.Iic x).indicator (fun t : ℝ ↦ ENNReal.ofReal ((Set.Ioo (0 : ℝ) b).indicator
      (fun t ↦ c / b * (t / b) ^ (c - 1)) t)) =ᵐ[volume]
      (Set.Ioo (0 : ℝ) x).indicator
        (fun t ↦ ENNReal.ofReal (c / b * (t / b) ^ (c - 1))) := by
    filter_upwards [((Set.countable_singleton (0 : ℝ)).union
      (Set.countable_singleton x)).ae_notMem volume] with t ht
    have ht0 : t ≠ 0 := fun h ↦ ht (Or.inl h)
    have htx : t ≠ x := fun h ↦ ht (Or.inr h)
    by_cases ht0x : t ∈ Set.Ioo (0 : ℝ) x
    · have htb : t ∈ Set.Ioo (0 : ℝ) b := ⟨ht0x.1, ht0x.2.trans hx.2⟩
      simp [ht0x, ht0x.2.le, htb]
    · rw [Set.indicator_of_notMem ht0x]
      by_cases htx' : t ≤ x
      · rw [Set.indicator_of_mem htx']
        have hnot : t ∉ Set.Ioo (0 : ℝ) b := fun h ↦ ht0x ⟨h.1, lt_of_le_of_ne htx' htx⟩
        simp [hnot]
      · simp [htx']
  rw [← lintegral_indicator measurableSet_Iic, lintegral_congr_ae hae,
    lintegral_indicator measurableSet_Ioo,
    ← ofReal_integral_eq_lintegral_ofReal hint_on
      (ae_restrict_of_forall_mem measurableSet_Ioo hnn),
    hintx, ENNReal.toReal_ofReal (Real.rpow_nonneg (div_nonneg hx.1.le hb.le) c)]

lemma cdf_powerMeasure_of_ge {b c x : ℝ} (hb : 0 < b) (hc : 0 < c) (hx : b ≤ x) :
    cdf (powerMeasure b c) x = 1 := by
  have : IsProbabilityMeasure (powerMeasure b c) := isProbabilityMeasure_powerMeasure hb hc
  rw [cdf_eq_real, Measure.real_def]
  have hsub : Set.Ioo (0 : ℝ) b ⊆ Set.Iic x := fun t ht ↦ ht.2.le.trans hx
  have huniv : powerMeasure b c (Set.Iic x) = powerMeasure b c Set.univ := by
    refine le_antisymm (measure_mono (Set.subset_univ _)) ?_
    rw [powerMeasure, withDensity_apply _ measurableSet_Iic, withDensity_apply _ MeasurableSet.univ,
      setLIntegral_univ, ← lintegral_indicator measurableSet_Iic]
    refine lintegral_mono fun t ↦ ?_
    by_cases ht : t ∈ Set.Ioo (0 : ℝ) b
    · simp [ht, hsub ht]
    · simp [ht]
  rw [huniv, measure_univ, ENNReal.toReal_one]

lemma powerMeasure_absolutelyContinuous (b c : ℝ) : powerMeasure b c ≪ volume :=
  withDensity_absolutelyContinuous _ _

lemma setIntegral_powerMeasure_Ioo {c : ℝ} (hc : 0 < c) (g : ℝ → ℝ) :
    ∫ x in Set.Ioo (0 : ℝ) 1, g x ∂powerMeasure 1 c =
      ∫ x in Set.Ioo (0 : ℝ) 1, (c * x ^ (c - 1)) * g x := by
  rw [powerMeasure, restrict_withDensity measurableSet_Ioo,
    integral_withDensity_eq_integral_toReal_smul
      (by measurability : Measurable fun x : ℝ ↦
        ENNReal.ofReal ((Set.Ioo (0 : ℝ) 1).indicator (fun x ↦ c / 1 * (x / 1) ^ (c - 1)) x))
      (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
  refine setIntegral_congr_fun measurableSet_Ioo fun x hx ↦ ?_
  simp only [div_one, smul_eq_mul, Set.indicator_of_mem hx,
    ENNReal.toReal_ofReal (mul_nonneg hc.le (Real.rpow_nonneg hx.1.le (c - 1)))]

/-- General WFGCPE of `powerMeasure b c` for monomial weight `ψ(x) = x ^ k` (`k > -c`). -/
lemma wfCumPastEntropy_powerMeasure_rpow {b c k γ : ℝ} (hb : 0 < b) (hc : 0 < c)
    (hk : -c < k) (hγ : 0 < γ) :
    wfCumPastEntropy (powerMeasure b c) (fun x ↦ x ^ k) γ ⊤ =
      b ^ (k + 1) / (c * (1 + (k + 1) / c) ^ (γ + 1)) := by
  set μ := powerMeasure b c
  rw [wfCumPastEntropy_def, supportInterval_top]
  have hset : ∫ x in Set.Ioi (0 : ℝ), x ^ k * cdf μ x * (-Real.log (cdf μ x)) ^ γ =
      ∫ x in Set.Ioo (0 : ℝ) b, x ^ k * (x / b) ^ c * (-Real.log ((x / b) ^ c)) ^ γ := by
    have hae : (Set.Ioi (0 : ℝ)).indicator
        (fun x : ℝ ↦ x ^ k * cdf μ x * (-Real.log (cdf μ x)) ^ γ) =ᵐ[volume]
        (Set.Ioo (0 : ℝ) b).indicator
          (fun x : ℝ ↦ x ^ k * (x / b) ^ c * (-Real.log ((x / b) ^ c)) ^ γ) := by
      filter_upwards [(Set.countable_singleton b).ae_notMem volume] with x hxb
      by_cases hxb' : x ∈ Set.Ioo (0 : ℝ) b
      · rw [Set.indicator_of_mem hxb'.1, Set.indicator_of_mem hxb',
          cdf_powerMeasure_of_mem_Ioo hb hc hxb']
      · rw [Set.indicator_of_notMem hxb']
        by_cases hx0 : 0 < x
        · have hbx : b < x := lt_of_le_of_ne (not_lt.mp fun h ↦ hxb' ⟨hx0, h⟩) (Ne.symm hxb)
          rw [Set.indicator_of_mem hx0, cdf_powerMeasure_of_ge hb hc hbx.le]
          simp [Real.zero_rpow hγ.ne']
        · rw [Set.indicator_of_notMem hx0]
    rw [← integral_indicator measurableSet_Ioi, ← integral_indicator measurableSet_Ioo]
    exact integral_congr_ae hae
  have himg : (fun u : ℝ ↦ b * u ^ (1 / c)) '' Set.Ioo (0 : ℝ) 1 = Set.Ioo (0 : ℝ) b := by
    ext x
    simp only [Set.mem_image, Set.mem_Ioo]
    constructor
    · rintro ⟨u, ⟨hu0, hu1⟩, rfl⟩
      refine ⟨mul_pos hb (Real.rpow_pos_of_pos hu0 _), ?_⟩
      have hlt1 : u ^ (1 / c) < 1 := Real.rpow_lt_one hu0.le hu1 (one_div_pos.mpr hc)
      nlinarith
    · rintro ⟨hx0, hxb⟩
      refine ⟨(x / b) ^ c, ⟨Real.rpow_pos_of_pos (div_pos hx0 hb) c,
        Real.rpow_lt_one (div_nonneg hx0.le hb.le) ((div_lt_one hb).mpr hxb) hc⟩, ?_⟩
      rw [← Real.rpow_mul (div_nonneg hx0.le hb.le), mul_one_div_cancel hc.ne', Real.rpow_one]
      field_simp [hb.ne']
  have hderiv : ∀ u ∈ Set.Ioo (0 : ℝ) 1,
      HasDerivWithinAt (fun u : ℝ ↦ b * u ^ (1 / c))
        (b * (1 / c) * u ^ (1 / c - 1)) (Set.Ioo 0 1) u := by
    intro u hu
    have h1 : HasDerivAt (fun t : ℝ ↦ b * t ^ (1 / c))
        (b * (1 / c) * u ^ (1 / c - 1)) u := by
      simpa [mul_assoc] using (Real.hasDerivAt_rpow_const (Or.inl hu.1.ne')).const_mul b
    exact h1.hasDerivWithinAt
  have hinj : InjOn (fun u : ℝ ↦ b * u ^ (1 / c)) (Set.Ioo (0 : ℝ) 1) := by
    intro u₁ hu₁ u₂ hu₂ h
    have h1 := mul_left_cancel₀ hb.ne' h
    have h2 := congr_arg (fun z : ℝ ↦ z ^ c) h1
    rw [← Real.rpow_mul hu₁.1.le, ← Real.rpow_mul hu₂.1.le, one_div_mul_cancel hc.ne',
      Real.rpow_one, Real.rpow_one] at h2
    exact h2
  rw [hset, ← himg, MeasureTheory.integral_image_eq_integral_abs_deriv_smul
    measurableSet_Ioo hderiv hinj]
  set β : ℝ := (k + 1) / c
  have hβ : -1 < β := by
    dsimp [β]
    rw [lt_div_iff₀ hc]
    linarith
  have hcongr : ∫ u in Set.Ioo (0 : ℝ) 1,
      |b * (1 / c) * u ^ (1 / c - 1)| •
        ((b * u ^ (1 / c)) ^ k * (b * u ^ (1 / c) / b) ^ c *
          (-Real.log ((b * u ^ (1 / c) / b) ^ c)) ^ γ) =
      (b ^ (k + 1) / c) * ∫ u in Set.Ioo (0 : ℝ) 1, u ^ β * (-Real.log u) ^ γ := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioo fun u hu ↦ ?_
    have habs : |b * (1 / c) * u ^ (1 / c - 1)| = b * (1 / c) * u ^ (1 / c - 1) :=
      abs_of_pos (mul_pos (mul_pos hb (one_div_pos.mpr hc)) (Real.rpow_pos_of_pos hu.1 _))
    have hdiv : (b * u ^ (1 / c) / b) ^ c = u := by
      rw [mul_div_cancel_left₀ _ hb.ne', ← Real.rpow_mul hu.1.le,
        one_div_mul_cancel hc.ne', Real.rpow_one]
    have hpow : (b * u ^ (1 / c)) ^ k = b ^ k * u ^ (k / c) := by
      rw [Real.mul_rpow hb.le (Real.rpow_nonneg hu.1.le _), ← Real.rpow_mul hu.1.le,
        one_div, mul_comm c⁻¹ k, ← div_eq_mul_inv]
    have hubeta : u ^ (1 / c - 1) * u ^ (k / c) * u = u ^ β := by
      have hu1 : u ^ (1 : ℝ) = u := Real.rpow_one u
      calc u ^ (1 / c - 1) * u ^ (k / c) * u
          = u ^ (1 / c - 1) * u ^ (k / c) * u ^ (1 : ℝ) := by rw [hu1]
        _ = u ^ ((1 / c - 1) + k / c + 1) := by
            rw [← Real.rpow_add hu.1, ← Real.rpow_add hu.1]
        _ = u ^ β := by congr 1; dsimp [β]; ring
    have hbk : b * b ^ k = b ^ (k + 1) := by
      rw [show k + 1 = 1 + k by ring, Real.rpow_add hb, Real.rpow_one]
    rw [habs, smul_eq_mul, hdiv, hpow]
    calc b * (1 / c) * u ^ (1 / c - 1) * (b ^ k * u ^ (k / c) * u * (-Real.log u) ^ γ)
        = (b * b ^ k * (1 / c)) * ((u ^ (1 / c - 1) * u ^ (k / c) * u) * (-Real.log u) ^ γ) := by
            ring
      _ = (b ^ (k + 1) / c) * (u ^ β * (-Real.log u) ^ γ) := by
            rw [hbk, hubeta]; ring
  rw [hcongr, ← mul_assoc, mul_comm (Real.Gamma (γ + 1))⁻¹, mul_assoc,
    inv_gamma_mul_integral_Ioo_rpow_mul_neg_log_rpow hβ hγ,
    Real.rpow_neg (by linarith : 0 ≤ β + 1)]
  dsimp [β]
  rw [show (k + 1) / c + 1 = 1 + (k + 1) / c by ring]
  ring

/-- Table 1 (`\label{tab1}`, Power distribution, `ψ(x) = x`):
`CPE_γ^x(X) = b² / (c (1 + 2 / c)^{γ + 1})`. -/
theorem table1_power_linear {b c γ : ℝ} (hb : 0 < b) (hc : 0 < c) (hγ : 0 < γ) :
    wfCumPastEntropy (powerMeasure b c) (fun x ↦ x) γ ⊤ =
      b ^ 2 / (c * (1 + 2 / c) ^ (γ + 1)) := by
  have h := wfCumPastEntropy_powerMeasure_rpow hb hc (k := 1) (by linarith) hγ
  have hfun : (fun x : ℝ ↦ x ^ (1 : ℝ)) = (fun x : ℝ ↦ x) := by ext x; exact Real.rpow_one x
  rw [hfun] at h
  norm_num at h
  exact h

/-- Table 1 (`\label{tab1}`, Power distribution, `ψ(x) = x²`):
`CPE_γ^{x²}(X) = b³ / (c (1 + 3 / c)^{γ + 1})`. -/
theorem table1_power_quadratic {b c γ : ℝ} (hb : 0 < b) (hc : 0 < c) (hγ : 0 < γ) :
    wfCumPastEntropy (powerMeasure b c) (fun x ↦ x ^ 2) γ ⊤ =
      b ^ 3 / (c * (1 + 3 / c) ^ (γ + 1)) := by
  have h := wfCumPastEntropy_powerMeasure_rpow hb hc (k := 2) (by linarith) hγ
  have hfun : (fun x : ℝ ↦ x ^ (2 : ℝ)) = (fun x : ℝ ↦ x ^ 2) := by ext x; exact Real.rpow_two x
  rw [hfun] at h
  norm_num at h
  exact h

/-- Table 2 (`\label{tab2}`, Power distribution, `ψ(x) = x`, repaired denominator):
`NCPE_γ^x(X) = (c + 2)^{γ - 1} / b^{2(γ - 1)}` (the paper's printed formula has a spurious
`Γ(γ + 1)` factor in the denominator). -/
theorem table2_power_linear_repaired {b c γ : ℝ} (hb : 0 < b) (hc : 0 < c) (hγ : 0 < γ) :
    normWfCumPastEntropy (powerMeasure b c) (fun x ↦ x) γ ⊤ =
      (c + 2) ^ (γ - 1) / b ^ (2 * (γ - 1)) := by
  rw [normWfCumPastEntropy_def, weightedCumPastEntropy_def,
    table1_power_linear hb hc hγ, table1_power_linear hb hc zero_lt_one]
  have h12 : 1 + 2 / c = (c + 2) / c := by field_simp [hc.ne']
  have hpos_c2 : 0 < c + 2 := by linarith
  rw [show (1 : ℝ) + 1 = 2 by norm_num, Real.rpow_two, h12,
    Real.div_rpow hpos_c2.le hc.le,
    Real.div_rpow (sq_nonneg b) (mul_nonneg hc.le (sq_nonneg ((c + 2) / c))),
    Real.mul_rpow hc.le (sq_nonneg ((c + 2) / c)),
    ← Real.rpow_natCast b 2, ← Real.rpow_mul hb.le,
    ← Real.rpow_natCast ((c + 2) / c) 2, ← Real.rpow_mul (div_nonneg hpos_c2.le hc.le),
    Real.div_rpow hpos_c2.le hc.le]
  push_cast
  have hb_ne : b ^ ((2 : ℝ) * γ) ≠ 0 := (Real.rpow_pos_of_pos hb _).ne'
  have hc_ne : c ^ γ ≠ 0 := (Real.rpow_pos_of_pos hc _).ne'
  have hcg : c ^ (γ + 1) = c * c ^ γ := by
    rw [Real.rpow_add hc, Real.rpow_one]; ring
  have hc2_split : (c + 2) ^ (γ + 1) = (c + 2) ^ (2 * γ) * (c + 2) ^ (1 - γ) := by
    rw [← Real.rpow_add hpos_c2]; congr 1; ring
  have hc2_inv : (c + 2) ^ (γ - 1) = ((c + 2) ^ (1 - γ))⁻¹ := by
    rw [← Real.rpow_neg hpos_c2.le]; congr 1; ring
  have hb_split : b ^ (2 * (γ - 1)) = b ^ ((2 : ℝ) * γ) / b ^ 2 := by
    rw [← Real.rpow_natCast b 2, ← Real.rpow_sub hb]; congr 1; ring
  have hc_split : c ^ ((2 : ℝ) * γ) = c ^ γ * c ^ γ := by
    rw [← Real.rpow_add hc]; congr 1; ring
  rw [hcg, hc2_split, hc2_inv, hb_split, hc_split]
  field_simp [hc.ne', hb.ne', hb_ne, hc_ne,
    (Real.rpow_pos_of_pos hpos_c2 (2 * γ)).ne',
    (Real.rpow_pos_of_pos hpos_c2 (1 - γ)).ne']; norm_cast

/-- Table 2 (`\label{tab2}`, Power distribution, `ψ(x) = x²`, repaired denominator):
`NCPE_γ^{x²}(X) = (c + 3)^{γ - 1} / b^{3(γ - 1)}`. -/
theorem table2_power_quadratic_repaired {b c γ : ℝ} (hb : 0 < b) (hc : 0 < c) (hγ : 0 < γ) :
    normWfCumPastEntropy (powerMeasure b c) (fun x ↦ x ^ 2) γ ⊤ =
      (c + 3) ^ (γ - 1) / b ^ (3 * (γ - 1)) := by
  rw [normWfCumPastEntropy_def, weightedCumPastEntropy_def,
    table1_power_quadratic hb hc hγ, table1_power_quadratic hb hc zero_lt_one]
  have h13 : 1 + 3 / c = (c + 3) / c := by field_simp [hc.ne']
  have hpos_c3 : 0 < c + 3 := by linarith
  rw [show (1 : ℝ) + 1 = 2 by norm_num, Real.rpow_two, h13,
    Real.div_rpow hpos_c3.le hc.le,
    Real.div_rpow (pow_nonneg hb.le 3) (mul_nonneg hc.le (sq_nonneg ((c + 3) / c))),
    Real.mul_rpow hc.le (sq_nonneg ((c + 3) / c)),
    ← Real.rpow_natCast b 3, ← Real.rpow_mul hb.le,
    ← Real.rpow_natCast ((c + 3) / c) 2, ← Real.rpow_mul (div_nonneg hpos_c3.le hc.le),
    Real.div_rpow hpos_c3.le hc.le]
  push_cast
  have hb_ne : b ^ ((3 : ℝ) * γ) ≠ 0 := (Real.rpow_pos_of_pos hb _).ne'
  have hc_ne : c ^ γ ≠ 0 := (Real.rpow_pos_of_pos hc _).ne'
  have hcg : c ^ (γ + 1) = c * c ^ γ := by
    rw [Real.rpow_add hc, Real.rpow_one]; ring
  have hc3_split : (c + 3) ^ (γ + 1) = (c + 3) ^ (2 * γ) * (c + 3) ^ (1 - γ) := by
    rw [← Real.rpow_add hpos_c3]; congr 1; ring
  have hc3_inv : (c + 3) ^ (γ - 1) = ((c + 3) ^ (1 - γ))⁻¹ := by
    rw [← Real.rpow_neg hpos_c3.le]; congr 1; ring
  have hb_split : b ^ (3 * (γ - 1)) = b ^ ((3 : ℝ) * γ) / b ^ 3 := by
    rw [← Real.rpow_natCast b 3, ← Real.rpow_sub hb]; congr 1; ring
  have hc_split : c ^ ((2 : ℝ) * γ) = c ^ γ * c ^ γ := by
    rw [← Real.rpow_add hc]; congr 1; ring
  rw [hcg, hc3_split, hc3_inv, hb_split, hc_split]
  field_simp [hc.ne', hb.ne', hb_ne, hc_ne,
    (Real.rpow_pos_of_pos hpos_c3 (2 * γ)).ne',
    (Real.rpow_pos_of_pos hpos_c3 (1 - γ)).ne']; norm_cast

/-- Counterexample (Table 2, `manuscript.tex:305`, Power row):
at `(b, c, γ) = (1, 1, 2)` with `ψ(x) = x`, `NCPE_2^x(powerMeasure 1 1) = 3 ≠ 3 / Γ(3)`. -/
theorem table2_power_erratum_counterexample :
    normWfCumPastEntropy (powerMeasure 1 1) (fun x ↦ x) 2 ⊤ ≠
      ((1 : ℝ) + 2) ^ ((2 : ℝ) - 1) /
        (Real.Gamma ((2 : ℝ) + 1) * (1 : ℝ) ^ (2 * ((2 : ℝ) - 1))) := by
  rw [table2_power_linear_repaired zero_lt_one zero_lt_one (by norm_num)]
  have hgam3 : Real.Gamma ((2 : ℝ) + 1) = 2 := by
    rw [show (2 : ℝ) + 1 = 3 by norm_num, show (3 : ℝ) = (2 : ℕ) + 1 by norm_num,
      Real.Gamma_nat_eq_factorial]
    norm_num
  rw [hgam3]
  norm_num

/-! ### 4. Fréchet Distribution (`\label{tab1}`, and Formalization note 1) -/

/-- Canonical Fréchet probability measure on `ℝ` with CDF `K(x) = exp(-b x^(-c))` on `(0, ∞)`
(`b > 0`, `c > 0`). -/
def frechetMeasure (b c : ℝ) : Measure ℝ :=
  volume.withDensity
    (fun x : ℝ ↦ ENNReal.ofReal ((Set.Ioi (0 : ℝ)).indicator
      (fun x ↦ b * c * x ^ (-c - 1) * Real.exp (-b * x ^ (-c))) x))

private lemma frechet_change_of_variables {b c : ℝ} (hb : 0 < b) (hc : 0 < c) (g : ℝ → ℝ) :
    ∫ x in Set.Ioi (0 : ℝ), (b * c * x ^ (-c - 1) * Real.exp (-b * x ^ (-c))) * g x =
      ∫ t in Set.Ioi (0 : ℝ), Real.exp (-t) * g (b ^ (1 / c) * t ^ (-(1 / c))) := by
  set φ : ℝ → ℝ := fun t ↦ b ^ (1 / c) * t ^ (-(1 / c))
  have himg : φ '' Set.Ioi (0 : ℝ) = Set.Ioi (0 : ℝ) := by
    ext x
    simp only [Set.mem_image, Set.mem_Ioi, φ]
    constructor
    · rintro ⟨t, ht, rfl⟩
      exact mul_pos (Real.rpow_pos_of_pos hb _) (Real.rpow_pos_of_pos ht _)
    · intro hx
      refine ⟨b * x ^ (-c), mul_pos hb (Real.rpow_pos_of_pos hx _), ?_⟩
      rw [Real.mul_rpow hb.le (Real.rpow_nonneg hx.le _),
        ← mul_assoc, ← Real.rpow_add hb, add_neg_cancel, Real.rpow_zero, one_mul,
        ← Real.rpow_mul hx.le,
        show -c * -(1 / c) = 1 by field_simp [hc.ne'],
        Real.rpow_one]
  have hderiv : ∀ t ∈ Set.Ioi (0 : ℝ),
      HasDerivWithinAt φ (b ^ (1 / c) * (-(1 / c)) * t ^ (-(1 / c) - 1)) (Set.Ioi 0) t := by
    intro t ht
    have h1 := ((Real.hasDerivAt_rpow_const (p := -(1 / c)) (Or.inl ht.ne')).const_mul
      (b ^ (1 / c)))
    convert h1.hasDerivWithinAt using 1; ring
  have hinj : InjOn φ (Set.Ioi (0 : ℝ)) := by
    intro t₁ ht₁ t₂ ht₂ h
    have h1 := mul_left_cancel₀ (Real.rpow_pos_of_pos hb (1 / c)).ne' h
    have h2 := congr_arg (fun z : ℝ ↦ z ^ (-c)) h1
    rw [← Real.rpow_mul ht₁.le, ← Real.rpow_mul ht₂.le,
      show -(1 / c) * -c = 1 by field_simp [hc.ne'],
      Real.rpow_one, Real.rpow_one] at h2
    exact h2
  conv_lhs => rw [← himg]
  rw [MeasureTheory.integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi hderiv hinj]
  refine setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ ?_
  have habs : |b ^ (1 / c) * (-(1 / c)) * t ^ (-(1 / c) - 1)| =
      b ^ (1 / c) * (1 / c) * t ^ (-(1 / c) - 1) := by
    have hpos : 0 < b ^ (1 / c) * (1 / c) * t ^ (-(1 / c) - 1) :=
      mul_pos (mul_pos (Real.rpow_pos_of_pos hb _) (one_div_pos.mpr hc))
        (Real.rpow_pos_of_pos ht _)
    rw [show b ^ (1 / c) * (-(1 / c)) * t ^ (-(1 / c) - 1) =
        -(b ^ (1 / c) * (1 / c) * t ^ (-(1 / c) - 1)) by ring,
      abs_neg, abs_of_pos hpos]
  have hφ_c : (φ t) ^ (-c) = b⁻¹ * t := by
    dsimp [φ]
    rw [Real.mul_rpow (Real.rpow_nonneg hb.le _) (Real.rpow_nonneg ht.le _),
      ← Real.rpow_mul hb.le, ← Real.rpow_mul ht.le,
      show 1 / c * -c = -1 by field_simp [hc.ne'],
      show -(1 / c) * -c = 1 by field_simp [hc.ne'],
      Real.rpow_neg_one, Real.rpow_one]
  have hφ_c1 : (φ t) ^ (-c - 1) = b ^ ((-c - 1) / c) * t ^ ((c + 1) / c) := by
    dsimp [φ]
    rw [Real.mul_rpow (Real.rpow_nonneg hb.le _) (Real.rpow_nonneg ht.le _),
      ← Real.rpow_mul hb.le, ← Real.rpow_mul ht.le]
    congr 2
    · ring
    · ring
  have hb_tot : b * c * (b ^ (1 / c) * (1 / c) * b ^ ((-c - 1) / c)) = 1 := by
    have hb1 : b ^ (1 : ℝ) = b := Real.rpow_one b
    have hbr : b * b ^ (1 / c) * b ^ ((-c - 1) / c) = 1 := by
      calc b * b ^ (1 / c) * b ^ ((-c - 1) / c)
          = b ^ (1 : ℝ) * b ^ (1 / c) * b ^ ((-c - 1) / c) := by rw [hb1]
        _ = b ^ ((1 : ℝ) + 1 / c + (-c - 1) / c) := by
            rw [← Real.rpow_add hb, ← Real.rpow_add hb]
        _ = 1 := by
            rw [show (1 : ℝ) + 1 / c + (-c - 1) / c = 0 by field_simp [hc.ne']; ring,
              Real.rpow_zero]
    calc b * c * (b ^ (1 / c) * (1 / c) * b ^ ((-c - 1) / c))
        = (b * b ^ (1 / c) * b ^ ((-c - 1) / c)) * (c * (1 / c)) := by ring
      _ = 1 * 1 := by rw [hbr, mul_one_div_cancel hc.ne']
      _ = 1 := mul_one 1
  have ht_tot : t ^ (-(1 / c) - 1) * t ^ ((c + 1) / c) = 1 := by
    rw [← Real.rpow_add ht,
      show -(1 / c) - 1 + (c + 1) / c = 0 by field_simp [hc.ne']; ring,
      Real.rpow_zero]
  rw [habs, smul_eq_mul]
  change (b ^ (1 / c) * (1 / c) * t ^ (-(1 / c) - 1)) *
      (b * c * (φ t) ^ (-c - 1) * Real.exp (-b * (φ t) ^ (-c)) * g (φ t)) =
    Real.exp (-t) * g (φ t)
  rw [hφ_c, hφ_c1]
  have hexp : -b * (b⁻¹ * t) = -t := by
    rw [neg_mul, ← mul_assoc, mul_inv_cancel₀ hb.ne', one_mul]
  rw [hexp]
  calc b ^ (1 / c) * (1 / c) * t ^ (-(1 / c) - 1) *
        (b * c * (b ^ ((-c - 1) / c) * t ^ ((c + 1) / c)) * Real.exp (-t) * g (φ t))
      = (b * c * (b ^ (1 / c) * (1 / c) * b ^ ((-c - 1) / c))) *
          (t ^ (-(1 / c) - 1) * t ^ ((c + 1) / c)) * (Real.exp (-t) * g (φ t)) := by ring
    _ = Real.exp (-t) * g (φ t) := by rw [hb_tot, ht_tot, one_mul, one_mul]

/-- `frechetMeasure b c` is a probability measure whenever `b > 0` and `c > 0`. -/
lemma isProbabilityMeasure_frechetMeasure {b c : ℝ} (hb : 0 < b) (hc : 0 < c) :
    IsProbabilityMeasure (frechetMeasure b c) := by
  have hint1 : ∫ x in Set.Ioi (0 : ℝ), b * c * x ^ (-c - 1) * Real.exp (-b * x ^ (-c)) = 1 := by
    have h := frechet_change_of_variables hb hc (fun _ ↦ (1 : ℝ))
    simp only [mul_one] at h
    rw [h]
    have h0 : ∫ t in Set.Ioi (0 : ℝ), Real.exp (-t) =
        ∫ t in Set.Ioi (0 : ℝ), Real.exp (-(1 * t)) * t ^ (0 : ℝ) := by
      refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ by simp
    rw [h0, integral_exp_neg_mul_rpow_Ioi (by norm_num) zero_lt_one, zero_add, Real.Gamma_one,
      Real.rpow_one, div_one]
  have hint_on : IntegrableOn
      (fun x : ℝ ↦ b * c * x ^ (-c - 1) * Real.exp (-b * x ^ (-c))) (Set.Ioi 0) := by
    by_contra hnot
    exact one_ne_zero (hint1.symm.trans (integral_undef hnot))
  have hnn : ∀ x ∈ Set.Ioi (0 : ℝ), 0 ≤ b * c * x ^ (-c - 1) * Real.exp (-b * x ^ (-c)) :=
    fun x hx ↦ mul_nonneg (mul_nonneg (mul_nonneg hb.le hc.le) (Real.rpow_nonneg hx.le _))
      (Real.exp_pos _).le
  refine ⟨?_⟩
  rw [frechetMeasure, withDensity_apply _ MeasurableSet.univ, setLIntegral_univ]
  have hind : (fun x : ℝ ↦ ENNReal.ofReal ((Set.Ioi (0 : ℝ)).indicator
      (fun x ↦ b * c * x ^ (-c - 1) * Real.exp (-b * x ^ (-c))) x)) =
      (Set.Ioi (0 : ℝ)).indicator
        (fun x ↦ ENNReal.ofReal (b * c * x ^ (-c - 1) * Real.exp (-b * x ^ (-c)))) := by
    ext x; by_cases hx : x ∈ Set.Ioi (0 : ℝ) <;> simp [hx]
  rw [hind, lintegral_indicator measurableSet_Ioi,
    ← ofReal_integral_eq_lintegral_ofReal hint_on
      (ae_restrict_of_forall_mem measurableSet_Ioi hnn),
    hint1, ENNReal.ofReal_one]

lemma frechetMeasure_Iio_zero {b c : ℝ} : frechetMeasure b c (Set.Iio 0) = 0 := by
  rw [frechetMeasure, withDensity_apply _ measurableSet_Iio]
  refine setLIntegral_eq_zero measurableSet_Iio fun x hx ↦ ?_
  have hnot : x ∉ Set.Ioi (0 : ℝ) := not_lt.mpr hx.le
  simp [hnot]

lemma cdf_frechetMeasure_of_le_zero {b c x : ℝ} (hb : 0 < b) (hc : 0 < c) (hx : x ≤ 0) :
    cdf (frechetMeasure b c) x = 0 := by
  have : IsProbabilityMeasure (frechetMeasure b c) := isProbabilityMeasure_frechetMeasure hb hc
  rw [cdf_eq_real, Measure.real_def, frechetMeasure, withDensity_apply _ measurableSet_Iic]
  have h0 : ∫⁻ t in Set.Iic x, ENNReal.ofReal ((Set.Ioi (0 : ℝ)).indicator
      (fun t ↦ b * c * t ^ (-c - 1) * Real.exp (-b * t ^ (-c))) t) = 0 := by
    refine setLIntegral_eq_zero measurableSet_Iic fun t ht ↦ ?_
    have hnot : t ∉ Set.Ioi (0 : ℝ) := not_lt.mpr (ht.trans hx)
    simp [hnot]
  rw [h0, ENNReal.toReal_zero]

lemma cdf_frechetMeasure_of_pos {b c x : ℝ} (hb : 0 < b) (hc : 0 < c) (hx : 0 < x) :
    cdf (frechetMeasure b c) x = Real.exp (-b * x ^ (-c)) := by
  have : IsProbabilityMeasure (frechetMeasure b c) := isProbabilityMeasure_frechetMeasure hb hc
  set a : ℝ := b * x ^ (-c)
  have ha : 0 < a := mul_pos hb (Real.rpow_pos_of_pos hx _)
  have hint_shift : ∫ t in Set.Ici a, Real.exp (-t) = Real.exp (-a) := by
    have himg : (fun s : ℝ ↦ a + s) '' Set.Ioi (0 : ℝ) = Set.Ioi a := by
      ext t; simp only [Set.mem_image, Set.mem_Ioi]; constructor
      · rintro ⟨s, hs, rfl⟩; linarith
      · intro ht; exact ⟨t - a, by linarith, by ring⟩
    rw [integral_Ici_eq_integral_Ioi, ← himg,
      MeasureTheory.integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi
        (fun s _ ↦ by simpa using ((hasDerivAt_id s).const_add a).hasDerivWithinAt)
        (fun _ _ _ _ h ↦ add_left_cancel h)]
    have hcongr : ∫ s in Set.Ioi (0 : ℝ), |(1 : ℝ)| • Real.exp (-(a + s)) =
        Real.exp (-a) * ∫ s in Set.Ioi (0 : ℝ), Real.exp (-(1 * s)) * s ^ (0 : ℝ) := by
      rw [← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioi fun s _ ↦ ?_
      rw [abs_one, one_smul, Real.rpow_zero, mul_one, one_mul, ← Real.exp_add]
      congr 1; ring
    rw [hcongr, integral_exp_neg_mul_rpow_Ioi (by norm_num) zero_lt_one, zero_add, Real.Gamma_one,
      Real.rpow_one, div_one, mul_one]
  have hint_x : ∫ y in Set.Ioc (0 : ℝ) x,
      b * c * y ^ (-c - 1) * Real.exp (-b * y ^ (-c)) = Real.exp (-a) := by
    have hcov := frechet_change_of_variables hb hc ((Set.Ioc (0 : ℝ) x).indicator 1)
    have hleft : ∫ y in Set.Ioi (0 : ℝ),
        (b * c * y ^ (-c - 1) * Real.exp (-b * y ^ (-c))) *
          (Set.Ioc (0 : ℝ) x).indicator 1 y =
        ∫ y in Set.Ioc (0 : ℝ) x, b * c * y ^ (-c - 1) * Real.exp (-b * y ^ (-c)) := by
      rw [← integral_indicator measurableSet_Ioi, ← integral_indicator measurableSet_Ioc]
      congr 1; ext y
      by_cases hy : y ∈ Set.Ioc (0 : ℝ) x
      · simp [hy, hy.1]
      · simp [hy]
    have hright : ∫ t in Set.Ioi (0 : ℝ),
        Real.exp (-t) * (Set.Ioc (0 : ℝ) x).indicator 1 (b ^ (1 / c) * t ^ (-(1 / c))) =
        ∫ t in Set.Ici a, Real.exp (-t) := by
      rw [← integral_indicator measurableSet_Ioi, ← integral_indicator measurableSet_Ici]
      refine integral_congr_ae ?_
      filter_upwards [(Set.countable_singleton a).ae_notMem volume] with t _
      by_cases ht0 : 0 < t
      · have hpos_φ : 0 < b ^ (1 / c) * t ^ (-(1 / c)) :=
          mul_pos (Real.rpow_pos_of_pos hb _) (Real.rpow_pos_of_pos ht0 _)
        have hle_iff : b ^ (1 / c) * t ^ (-(1 / c)) ≤ x ↔ a ≤ t := by
          constructor
          · intro hle
            have hpow := Real.rpow_le_rpow (mul_nonneg (Real.rpow_nonneg hb.le _)
              (Real.rpow_nonneg ht0.le _)) hle hc.le
            rw [Real.mul_rpow (Real.rpow_nonneg hb.le _) (Real.rpow_nonneg ht0.le _),
              ← Real.rpow_mul hb.le, ← Real.rpow_mul ht0.le,
              one_div_mul_cancel hc.ne', Real.rpow_one,
              show -(1 / c) * c = -1 by field_simp [hc.ne'],
              Real.rpow_neg_one] at hpow
            have hmul := mul_le_mul_of_nonneg_left hpow
              (mul_nonneg ht0.le (Real.rpow_nonneg hx.le (-c)))
            rw [show t * x ^ (-c) * (b * t⁻¹) = a * (t * t⁻¹) by dsimp [a]; ring,
              mul_inv_cancel₀ ht0.ne', mul_one,
              show t * x ^ (-c) * x ^ c = t * (x ^ (-c) * x ^ c) by ring,
              ← Real.rpow_add hx, neg_add_cancel, Real.rpow_zero, mul_one] at hmul
            exact hmul
          · intro hat
            have hinv : t⁻¹ ≤ a⁻¹ := inv_anti₀ ha hat
            have hpow := Real.rpow_le_rpow (inv_nonneg.mpr ht0.le) hinv (one_div_pos.mpr hc).le
            rw [← Real.rpow_neg_one, ← Real.rpow_mul ht0.le,
              show -1 * (1 / c) = -(1 / c) by ring] at hpow
            calc b ^ (1 / c) * t ^ (-(1 / c))
                ≤ b ^ (1 / c) * a⁻¹ ^ (1 / c) :=
                  mul_le_mul_of_nonneg_left hpow (Real.rpow_nonneg hb.le _)
              _ = x := by
                  dsimp [a]
                  rw [mul_inv, Real.mul_rpow (inv_nonneg.mpr hb.le)
                    (inv_nonneg.mpr (Real.rpow_nonneg hx.le _)),
                    ← Real.rpow_neg_one b, ← Real.rpow_mul hb.le,
                    ← Real.rpow_neg_one (x ^ (-c)), ← Real.rpow_mul hx.le,
                    ← Real.rpow_mul hx.le,
                    show -1 * (1 / c) = -(1 / c) by ring,
                    show -c * -1 * (1 / c) = 1 by field_simp [hc.ne'],
                    Real.rpow_one, ← mul_assoc, ← Real.rpow_add hb,
                    add_neg_cancel, Real.rpow_zero, one_mul]
        by_cases hmem : t ∈ Set.Ici a
        · have hmem' : b ^ (1 / c) * t ^ (-(1 / c)) ∈ Set.Ioc (0 : ℝ) x :=
            ⟨hpos_φ, hle_iff.mpr hmem⟩
          rw [Set.indicator_of_mem ht0, Set.indicator_of_mem hmem', Set.indicator_of_mem hmem]
          simp
        · have hnot' : b ^ (1 / c) * t ^ (-(1 / c)) ∉ Set.Ioc (0 : ℝ) x :=
            fun h ↦ hmem (hle_iff.mp h.2)
          rw [Set.indicator_of_mem ht0, Set.indicator_of_notMem hnot', Set.indicator_of_notMem hmem]
          simp
      · have hnot_a : t ∉ Set.Ici a := fun h ↦ ht0 (ha.trans_le h)
        simp [ht0, hnot_a]
    rw [← hleft, hcov, hright, hint_shift]
  have hint_on : IntegrableOn
      (fun y : ℝ ↦ b * c * y ^ (-c - 1) * Real.exp (-b * y ^ (-c))) (Set.Ioc 0 x) := by
    by_contra hnot
    exact (Real.exp_pos (-a)).ne' (hint_x.symm.trans (integral_undef hnot))
  have hnn : ∀ y ∈ Set.Ioc (0 : ℝ) x, 0 ≤ b * c * y ^ (-c - 1) * Real.exp (-b * y ^ (-c)) :=
    fun y hy ↦ mul_nonneg (mul_nonneg (mul_nonneg hb.le hc.le) (Real.rpow_nonneg hy.1.le _))
      (Real.exp_pos _).le
  rw [cdf_eq_real, Measure.real_def, frechetMeasure, withDensity_apply _ measurableSet_Iic]
  have hae : (Set.Iic x).indicator (fun y : ℝ ↦ ENNReal.ofReal ((Set.Ioi (0 : ℝ)).indicator
      (fun y ↦ b * c * y ^ (-c - 1) * Real.exp (-b * y ^ (-c))) y)) =ᵐ[volume]
      (Set.Ioc (0 : ℝ) x).indicator
        (fun y ↦ ENNReal.ofReal (b * c * y ^ (-c - 1) * Real.exp (-b * y ^ (-c)))) := by
    filter_upwards [(Set.countable_singleton (0 : ℝ)).ae_notMem volume] with y _
    by_cases hy0x : y ∈ Set.Ioc (0 : ℝ) x
    · simp [hy0x, hy0x.1, hy0x.2]
    · rw [Set.indicator_of_notMem hy0x]
      by_cases hyx : y ≤ x
      · rw [Set.indicator_of_mem hyx]
        have hnot : y ∉ Set.Ioi (0 : ℝ) := fun h ↦ hy0x ⟨h, hyx⟩
        simp [hnot]
      · simp [hyx]
  rw [← lintegral_indicator measurableSet_Iic, lintegral_congr_ae hae,
    lintegral_indicator measurableSet_Ioc,
    ← ofReal_integral_eq_lintegral_ofReal hint_on
      (ae_restrict_of_forall_mem measurableSet_Ioc hnn),
    hint_x, ENNReal.toReal_ofReal (Real.exp_pos _).le]
  dsimp [a]; ring_nf

/-- General WFGCPE of `frechetMeasure b c` for monomial weight `ψ(x) = x ^ k`
(`k > -1` and `γ > (k + 1) / c`). -/
lemma wfCumPastEntropy_frechetMeasure_rpow {b c k γ : ℝ} (hb : 0 < b) (hc : 0 < c)
    (hk : -1 < k) (hγ : (k + 1) / c < γ) :
    wfCumPastEntropy (frechetMeasure b c) (fun x ↦ x ^ k) γ ⊤ =
      b ^ ((k + 1) / c) * Real.Gamma (γ - (k + 1) / c) / (c * Real.Gamma (γ + 1)) := by
  have hk_pos : 0 < (k + 1) / c := div_pos (by linarith) hc
  have hγ_pos : 0 < γ := hk_pos.trans hγ
  rw [wfCumPastEntropy_def, supportInterval_top]
  set g : ℝ → ℝ := fun x ↦ (b * c * x ^ (-c - 1))⁻¹ * x ^ k * (b * x ^ (-c)) ^ γ
  have hleft : ∫ x in Set.Ioi (0 : ℝ),
      x ^ k * cdf (frechetMeasure b c) x * (-Real.log (cdf (frechetMeasure b c) x)) ^ γ =
      ∫ x in Set.Ioi (0 : ℝ),
        (b * c * x ^ (-c - 1) * Real.exp (-b * x ^ (-c))) * g x := by
    refine setIntegral_congr_fun measurableSet_Ioi fun x hx ↦ ?_
    rw [cdf_frechetMeasure_of_pos hb hc hx, Real.log_exp]
    dsimp [g]
    have hne : b * c * x ^ (-c - 1) ≠ 0 :=
      (mul_pos (mul_pos hb hc) (Real.rpow_pos_of_pos hx _)).ne'
    have hneg : -(-b * x ^ (-c)) = b * x ^ (-c) := by ring
    rw [hneg]
    calc x ^ k * Real.exp (-b * x ^ (-c)) * (b * x ^ (-c)) ^ γ
        = (b * c * x ^ (-c - 1) * (b * c * x ^ (-c - 1))⁻¹) *
            (x ^ k * Real.exp (-b * x ^ (-c)) * (b * x ^ (-c)) ^ γ) := by
              rw [mul_inv_cancel₀ hne, one_mul]
      _ = (b * c * x ^ (-c - 1) * Real.exp (-b * x ^ (-c))) *
            ((b * c * x ^ (-c - 1))⁻¹ * x ^ k * (b * x ^ (-c)) ^ γ) := by ring
  rw [hleft, frechet_change_of_variables hb hc g]
  have hright : ∫ t in Set.Ioi (0 : ℝ), Real.exp (-t) * g (b ^ (1 / c) * t ^ (-(1 / c))) =
      (b ^ ((k + 1) / c) / c) *
        ∫ t in Set.Ioi (0 : ℝ), Real.exp (-(1 * t)) * t ^ (γ - (k + 1) / c - 1) := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ ?_
    dsimp [g]
    have hφ_c : b * (b ^ (1 / c) * t ^ (-(1 / c))) ^ (-c) = t := by
      rw [Real.mul_rpow (Real.rpow_nonneg hb.le _) (Real.rpow_nonneg ht.le _),
        ← Real.rpow_mul hb.le, ← Real.rpow_mul ht.le,
        show 1 / c * -c = -1 by field_simp [hc.ne'],
        show -(1 / c) * -c = 1 by field_simp [hc.ne'],
        Real.rpow_neg_one, Real.rpow_one, ← mul_assoc, mul_inv_cancel₀ hb.ne', one_mul]
    have hφ_c1 : (b ^ (1 / c) * t ^ (-(1 / c))) ^ (-c - 1) =
        b ^ ((-c - 1) / c) * t ^ ((c + 1) / c) := by
      rw [Real.mul_rpow (Real.rpow_nonneg hb.le _) (Real.rpow_nonneg ht.le _),
        ← Real.rpow_mul hb.le, ← Real.rpow_mul ht.le]
      congr 2 <;> ring
    have hφ_k : (b ^ (1 / c) * t ^ (-(1 / c))) ^ k = b ^ (k / c) * t ^ (-k / c) := by
      rw [Real.mul_rpow (Real.rpow_nonneg hb.le _) (Real.rpow_nonneg ht.le _),
        ← Real.rpow_mul hb.le, ← Real.rpow_mul ht.le]
      congr 2 <;> ring
    have hb_comb : (b * c * b ^ ((-c - 1) / c))⁻¹ * b ^ (k / c) = b ^ ((k + 1) / c) / c := by
      rw [mul_inv, mul_inv, ← Real.rpow_neg hb.le, ← Real.rpow_neg_one b]
      calc b ^ (-1 : ℝ) * c⁻¹ * b ^ (-((-c - 1) / c)) * b ^ (k / c)
          = (b ^ (-1 : ℝ) * b ^ (-((-c - 1) / c)) * b ^ (k / c)) * c⁻¹ := by ring
        _ = b ^ ((-1 : ℝ) + -((-c - 1) / c) + k / c) * c⁻¹ := by
            rw [← Real.rpow_add hb, ← Real.rpow_add hb]
        _ = b ^ ((k + 1) / c) / c := by
            have hexp : (-1 : ℝ) + -((-c - 1) / c) + k / c = (k + 1) / c := by
              field_simp [hc.ne']; ring
            rw [hexp]; ring
    have ht_comb : (t ^ ((c + 1) / c))⁻¹ * t ^ (-k / c) * t ^ γ = t ^ (γ - (k + 1) / c - 1) := by
      rw [← Real.rpow_neg ht.le, ← Real.rpow_add ht, ← Real.rpow_add ht]
      congr 1; field_simp [hc.ne']; ring
    rw [hφ_c, hφ_c1, hφ_k]
    calc Real.exp (-t) *
          ((b * c * (b ^ ((-c - 1) / c) * t ^ ((c + 1) / c)))⁻¹ *
            (b ^ (k / c) * t ^ (-k / c)) * t ^ γ)
        = (((b * c * b ^ ((-c - 1) / c))⁻¹ * b ^ (k / c)) *
            (Real.exp (-(1 * t)) * ((t ^ ((c + 1) / c))⁻¹ * t ^ (-k / c) * t ^ γ))) := by
              rw [mul_inv, mul_inv, one_mul]; ring
      _ = (b ^ ((k + 1) / c) / c) * (Real.exp (-(1 * t)) * t ^ (γ - (k + 1) / c - 1)) := by
              rw [hb_comb, ht_comb]
  have hα : -1 < γ - (k + 1) / c - 1 := by linarith
  rw [hright, integral_exp_neg_mul_rpow_Ioi hα zero_lt_one,
    show γ - (k + 1) / c - 1 + 1 = γ - (k + 1) / c by ring,
    Real.rpow_def_of_pos zero_lt_one, Real.log_one, zero_mul, Real.exp_zero, div_one]
  ring

/-- Table 1 (`\label{tab1}`, Fréchet distribution, `ψ(x) = x`):
`CPE_γ^x(X) = b^{2/c} Γ(γ - 2/c) / (c Γ(γ + 1))` for `γ > 2/c`. -/
theorem table1_frechet_linear {b c γ : ℝ} (hb : 0 < b) (hc : 0 < c) (hγ : 2 / c < γ) :
    wfCumPastEntropy (frechetMeasure b c) (fun x ↦ x) γ ⊤ =
      b ^ (2 / c) * Real.Gamma (γ - 2 / c) / (c * Real.Gamma (γ + 1)) := by
  have h := wfCumPastEntropy_frechetMeasure_rpow hb hc (k := 1) (by norm_num) (by
    convert hγ using 2; norm_num)
  have hfun : (fun x : ℝ ↦ x ^ (1 : ℝ)) = (fun x : ℝ ↦ x) := by ext x; exact Real.rpow_one x
  rw [hfun] at h
  norm_num at h
  exact h

/-- Table 1 (`\label{tab1}`, Fréchet distribution, `ψ(x) = x²`):
`CPE_γ^{x²}(X) = b^{3/c} Γ(γ - 3/c) / (c Γ(γ + 1))` for `γ > 3/c`. -/
theorem table1_frechet_quadratic {b c γ : ℝ} (hb : 0 < b) (hc : 0 < c) (hγ : 3 / c < γ) :
    wfCumPastEntropy (frechetMeasure b c) (fun x ↦ x ^ 2) γ ⊤ =
      b ^ (3 / c) * Real.Gamma (γ - 3 / c) / (c * Real.Gamma (γ + 1)) := by
  have h := wfCumPastEntropy_frechetMeasure_rpow hb hc (k := 2) (by norm_num) (by
    convert hγ using 2; norm_num)
  have hfun : (fun x : ℝ ↦ x ^ (2 : ℝ)) = (fun x : ℝ ↦ x ^ 2) := by ext x; exact Real.rpow_two x
  rw [hfun] at h
  norm_num at h
  exact h

/-- Table 2 (`\label{tab2}`, Fréchet distribution, `ψ(x) = x`, repaired denominator):
`NCPE_γ^x(X) = (1 / Γ(γ + 1)) * (c^{γ - 1} / b^{(2/c)(γ - 1)}) * (Γ(γ - 2/c) / Γ(1 - 2/c)^γ)`
for `c > max(2 / γ, 2)` and `γ > 0`. -/
theorem table2_frechet_linear_repaired {b c γ : ℝ} (hb : 0 < b) (hγ : 0 < γ)
    (hc : max (2 / γ) 2 < c) :
    normWfCumPastEntropy (frechetMeasure b c) (fun x ↦ x) γ ⊤ =
      (1 / Real.Gamma (γ + 1)) * (c ^ (γ - 1) / b ^ ((2 / c) * (γ - 1))) *
        (Real.Gamma (γ - 2 / c) / (Real.Gamma (1 - 2 / c)) ^ γ) := by
  have hc_pos : 0 < c := lt_trans zero_lt_two (lt_of_le_of_lt (le_max_right _ _) hc)
  have hc_gt2 : 2 < c := lt_of_le_of_lt (le_max_right _ _) hc
  have hc_gt2g : 2 / γ < c := lt_of_le_of_lt (le_max_left _ _) hc
  have h2c_lt1 : 2 / c < 1 := (div_lt_one hc_pos).mpr hc_gt2
  have h2c_ltg : 2 / c < γ := (div_lt_comm₀ hγ hc_pos).mp hc_gt2g
  rw [normWfCumPastEntropy_def, weightedCumPastEntropy_def,
    table1_frechet_linear hb hc_pos h2c_ltg, table1_frechet_linear hb hc_pos h2c_lt1]
  have hgam_2 : Real.Gamma ((1 : ℝ) + 1) = 1 := by
    rw [Real.Gamma_add_one zero_lt_one.ne', Real.Gamma_one, mul_one]
  rw [hgam_2, mul_one,
    Real.div_rpow (mul_nonneg (Real.rpow_nonneg hb.le _)
      (Real.Gamma_pos_of_pos (by linarith)).le) hc_pos.le,
    Real.mul_rpow (Real.rpow_nonneg hb.le _) (Real.Gamma_pos_of_pos (by linarith)).le,
    ← Real.rpow_mul hb.le]
  have hb_split : b ^ ((2 / c) * (γ - 1)) = b ^ (2 / c * γ) / b ^ (2 / c) := by
    rw [← Real.rpow_sub hb]; congr 1; ring
  have hc_split : c ^ (γ - 1) = c ^ γ / c := by
    rw [Real.rpow_sub hc_pos, Real.rpow_one]
  rw [hb_split, hc_split]
  have hgam_ne : Real.Gamma (γ + 1) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
  have hgam1_ne : (Real.Gamma (1 - 2 / c)) ^ γ ≠ 0 :=
    (Real.rpow_pos_of_pos (Real.Gamma_pos_of_pos (by linarith)) _).ne'
  have hb_ne : b ^ (2 / c * γ) ≠ 0 := (Real.rpow_pos_of_pos hb _).ne'
  have hc_ne : c ^ γ ≠ 0 := (Real.rpow_pos_of_pos hc_pos _).ne'
  field_simp [hgam_ne, hgam1_ne, hb_ne, hc_ne, hc_pos.ne', (Real.rpow_pos_of_pos hb (2 / c)).ne']

/-- Table 2 (`\label{tab2}`, Fréchet distribution, `ψ(x) = x²`, repaired denominator):
`NCPE_γ^{x²}(X) = (1 / Γ(γ + 1)) * (c^{γ - 1} / b^{(3/c)(γ - 1)}) * (Γ(γ - 3/c) / Γ(1 - 3/c)^γ)`
for `c > max(3 / γ, 3)` and `γ > 0`. -/
theorem table2_frechet_quadratic_repaired {b c γ : ℝ} (hb : 0 < b) (hγ : 0 < γ)
    (hc : max (3 / γ) 3 < c) :
    normWfCumPastEntropy (frechetMeasure b c) (fun x ↦ x ^ 2) γ ⊤ =
      (1 / Real.Gamma (γ + 1)) * (c ^ (γ - 1) / b ^ ((3 / c) * (γ - 1))) *
        (Real.Gamma (γ - 3 / c) / (Real.Gamma (1 - 3 / c)) ^ γ) := by
  have hc_pos : 0 < c := by linarith [le_max_right (3 / γ) 3]
  have hc_gt3 : 3 < c := lt_of_le_of_lt (le_max_right _ _) hc
  have hc_gt3g : 3 / γ < c := lt_of_le_of_lt (le_max_left _ _) hc
  have h3c_lt1 : 3 / c < 1 := (div_lt_one hc_pos).mpr hc_gt3
  have h3c_ltg : 3 / c < γ := (div_lt_comm₀ hγ hc_pos).mp hc_gt3g
  rw [normWfCumPastEntropy_def, weightedCumPastEntropy_def,
    table1_frechet_quadratic hb hc_pos h3c_ltg, table1_frechet_quadratic hb hc_pos h3c_lt1]
  have hgam_2 : Real.Gamma ((1 : ℝ) + 1) = 1 := by
    rw [Real.Gamma_add_one zero_lt_one.ne', Real.Gamma_one, mul_one]
  rw [hgam_2, mul_one,
    Real.div_rpow (mul_nonneg (Real.rpow_nonneg hb.le _)
      (Real.Gamma_pos_of_pos (by linarith)).le) hc_pos.le,
    Real.mul_rpow (Real.rpow_nonneg hb.le _) (Real.Gamma_pos_of_pos (by linarith)).le,
    ← Real.rpow_mul hb.le]
  have hb_split : b ^ ((3 / c) * (γ - 1)) = b ^ (3 / c * γ) / b ^ (3 / c) := by
    rw [← Real.rpow_sub hb]; congr 1; ring
  have hc_split : c ^ (γ - 1) = c ^ γ / c := by
    rw [Real.rpow_sub hc_pos, Real.rpow_one]
  rw [hb_split, hc_split]
  have hgam_ne : Real.Gamma (γ + 1) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
  have hgam1_ne : (Real.Gamma (1 - 3 / c)) ^ γ ≠ 0 :=
    (Real.rpow_pos_of_pos (Real.Gamma_pos_of_pos (by linarith)) _).ne'
  have hb_ne : b ^ (3 / c * γ) ≠ 0 := (Real.rpow_pos_of_pos hb _).ne'
  have hc_ne : c ^ γ ≠ 0 := (Real.rpow_pos_of_pos hc_pos _).ne'
  field_simp [hgam_ne, hgam1_ne, hb_ne, hc_ne, hc_pos.ne', (Real.rpow_pos_of_pos hb (3 / c)).ne']

/-- Counterexample (Table 2, `manuscript.tex:307`):
at `(b, c, γ) = (1, 4, 2)` with `ψ(x) = x`, the paper's printed formula with `(Γ(γ + 1))²` in
the denominator differs from the true value `NCPE_2^x(frechetMeasure 1 4)`. -/
theorem table2_frechet_erratum_counterexample :
    normWfCumPastEntropy (frechetMeasure 1 4) (fun x ↦ x) 2 ⊤ ≠
      (1 / (Real.Gamma ((2 : ℝ) + 1)) ^ 2) *
        ((4 : ℝ) ^ ((2 : ℝ) - 1) / (1 : ℝ) ^ ((2 / 4) * ((2 : ℝ) - 1))) *
        (Real.Gamma (2 - 2 / 4) / (Real.Gamma (1 - 2 / 4)) ^ (2 : ℝ)) := by
  rw [table2_frechet_linear_repaired zero_lt_one (by norm_num) (by norm_num)]
  have hgam3 : Real.Gamma ((2 : ℝ) + 1) = 2 := by
    rw [show (2 : ℝ) + 1 = 3 by norm_num, show (3 : ℝ) = (2 : ℕ) + 1 by norm_num,
      Real.Gamma_nat_eq_factorial]
    norm_num
  rw [hgam3]
  have hpos : 0 < ((4 : ℝ) ^ ((2 : ℝ) - 1) / (1 : ℝ) ^ ((2 / 4) * ((2 : ℝ) - 1))) *
      (Real.Gamma (2 - 2 / 4) / (Real.Gamma (1 - 2 / 4)) ^ (2 : ℝ)) := by
    refine mul_pos (div_pos (Real.rpow_pos_of_pos (by norm_num) _)
      (Real.rpow_pos_of_pos zero_lt_one _))
      (div_pos (Real.Gamma_pos_of_pos (by norm_num))
        (Real.rpow_pos_of_pos (Real.Gamma_pos_of_pos (by norm_num)) _))
  intro heq
  rw [mul_assoc, mul_assoc] at heq
  have hcancel := mul_right_cancel₀ hpos.ne' heq
  norm_num at hcancel

/-! ### 5. Section 2.1 Counterexample: `X₁ ≤_st X₂` Does Not Order `CPE_γ^ψ` -/

lemma stochOrderLe_powerMeasure {b c₁ c₂ : ℝ} (hb : 0 < b) (hc₁ : 0 < c₁) (hc₂ : 0 < c₂)
    (hle : c₁ ≤ c₂) :
    stochOrderLe (powerMeasure b c₁) (powerMeasure b c₂) := by
  rw [stochOrderLe_def]
  intro x
  by_cases hx0 : x ≤ 0
  · rw [cdf_powerMeasure_of_le_zero hb hc₁ hx0, cdf_powerMeasure_of_le_zero hb hc₂ hx0]
  · push Not at hx0
    by_cases hxb : x < b
    · rw [cdf_powerMeasure_of_mem_Ioo hb hc₁ ⟨hx0, hxb⟩,
        cdf_powerMeasure_of_mem_Ioo hb hc₂ ⟨hx0, hxb⟩]
      exact Real.rpow_le_rpow_of_exponent_ge (div_pos hx0 hb) ((div_lt_one hb).mpr hxb).le hle
    · push Not at hxb
      rw [cdf_powerMeasure_of_ge hb hc₁ hxb, cdf_powerMeasure_of_ge hb hc₂ hxb]

/-- Section 2.1 counterexample (`manuscript.tex:362-373`): for `X₁ ~ Power(1, 2)` and
`X₂ ~ Power(1, 4)`, one has `X₁ ≤_st X₂`, yet `CPE_3^x(X₁) < CPE_3^x(X₂)` while
`CPE_{1/2}^x(X₂) < CPE_{1/2}^x(X₁)`. Thus usual stochastic order does not determine the
direction of `CPE_γ^ψ`. -/
theorem stochOrderLe_not_implies_wfCumPastEntropy_le :
    ∃ (μ₁ μ₂ : Measure ℝ),
      IsProbabilityMeasure μ₁ ∧ IsProbabilityMeasure μ₂ ∧
      stochOrderLe μ₁ μ₂ ∧
      wfCumPastEntropy μ₁ (fun x ↦ x) 3 ⊤ < wfCumPastEntropy μ₂ (fun x ↦ x) 3 ⊤ ∧
      wfCumPastEntropy μ₂ (fun x ↦ x) (1 / 2) ⊤ < wfCumPastEntropy μ₁ (fun x ↦ x) (1 / 2) ⊤ := by
  refine ⟨powerMeasure 1 2, powerMeasure 1 4,
    isProbabilityMeasure_powerMeasure zero_lt_one (by norm_num),
    isProbabilityMeasure_powerMeasure zero_lt_one (by norm_num),
    stochOrderLe_powerMeasure zero_lt_one (by norm_num) (by norm_num) (by norm_num), ?_, ?_⟩
  · rw [table1_power_linear zero_lt_one (by norm_num) (by norm_num),
      table1_power_linear zero_lt_one (by norm_num) (by norm_num)]
    norm_num
  · rw [table1_power_linear zero_lt_one (by norm_num) (by norm_num),
      table1_power_linear zero_lt_one (by norm_num) (by norm_num)]
    have h1 : (1 : ℝ) ^ 2 / (2 * (1 + 2 / 2) ^ ((1 / 2 : ℝ) + 1)) =
        (2 : ℝ) ^ (-(5 / 2 : ℝ)) := by
      have h2 : (2 : ℝ) * (1 + 2 / 2) ^ ((1 / 2 : ℝ) + 1) = (2 : ℝ) ^ (5 / 2 : ℝ) := by
        have hbase : (1 : ℝ) + 2 / 2 = 2 := by norm_num
        rw [hbase, show (2 : ℝ) * (2 : ℝ) ^ ((1 / 2 : ℝ) + 1) =
          (2 : ℝ) ^ (1 : ℝ) * (2 : ℝ) ^ ((1 / 2 : ℝ) + 1) by norm_num,
          ← Real.rpow_add (by norm_num)]
        norm_num
      rw [one_pow, h2, one_div, Real.rpow_neg (by norm_num)]
    have h2 : (1 : ℝ) ^ 2 / (4 * (1 + 2 / 4) ^ ((1 / 2 : ℝ) + 1)) =
        (54 : ℝ) ^ (-(1 / 2 : ℝ)) := by
      have hbase : (1 : ℝ) + 2 / 4 = 3 / 2 := by norm_num
      have h54 : (4 : ℝ) * (3 / 2 : ℝ) ^ ((1 / 2 : ℝ) + 1) = (54 : ℝ) ^ (1 / 2 : ℝ) := by
        have hsq : ((4 : ℝ) * (3 / 2 : ℝ) ^ ((1 / 2 : ℝ) + 1)) ^ 2 = 54 := by
          rw [mul_pow, ← Real.rpow_natCast ((3 / 2 : ℝ) ^ ((1 / 2 : ℝ) + 1)) 2,
            ← Real.rpow_mul (by norm_num)]
          norm_num
        have hnn : 0 ≤ (4 : ℝ) * (3 / 2 : ℝ) ^ ((1 / 2 : ℝ) + 1) := by positivity
        rw [← Real.sqrt_sq hnn, hsq, Real.sqrt_eq_rpow]
      rw [one_pow, hbase, h54, one_div, Real.rpow_neg (by norm_num)]
    rw [h1, h2, Real.rpow_neg (by norm_num), Real.rpow_neg (by norm_num)]
    have hlt_pow : (2 : ℝ) ^ (5 / 2 : ℝ) < (54 : ℝ) ^ (1 / 2 : ℝ) := by
      have h32 : (2 : ℝ) ^ (5 / 2 : ℝ) = (32 : ℝ) ^ (1 / 2 : ℝ) := by
        rw [show (32 : ℝ) = (2 : ℝ) ^ (5 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]
        norm_num
      rw [h32]
      exact Real.rpow_lt_rpow (by norm_num) (by norm_num) (by norm_num)
    exact inv_strictAnti₀ (Real.rpow_pos_of_pos (by norm_num) _) hlt_pow

end Papers.arxiv_2106_10312

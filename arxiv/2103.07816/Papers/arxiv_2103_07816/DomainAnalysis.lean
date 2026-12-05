module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mengkun Zhu, Chuanzhong Li, Yang Chen,
   "Painlev\'e V for a Jacobi unitary ensemble with random singularities", arXiv:2103.07816
   (v1), https://arxiv.org/abs/2103.07816. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2103_07816.Defs
public import PaperLib.Analysis.OrthogonalPolynomials.SemiClassical.LadderOperator
public import PaperLib.Analysis.OrthogonalPolynomials.SemiClassical.ParamDeriv

import Mathlib.Algebra.Polynomial.Div
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.Analysis.SpecialFunctions.NonIntegrable
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Algebra.Polynomial

/-!
# Domain, Integrability, Ladder-IBP, and Parameter-Derivative Analysis (`arXiv:2103.07816v1`)

This module analyzes the weight `w(z) = (1 - z^2)^α * exp (-t / (z^2 - k^2))` of
`arXiv:2103.07816v1` across the full parameter space `(k, α, t)` inside
`namespace Papers.«arxiv-2103.07816»`:

1. **Stated domain `k ∈ [-1, 1], α > 0, t > 0` (`main.tex:88, 118`)**:
   * For every `k ∈ [-1, 1] \ {0}`, `w` (and `Q^2 * w` for every nonzero polynomial `Q`) fails
     to be integrable on `[-1, 1]` (`lintegral = ⊤`), so no monic orthogonal polynomial system
     exists (`not_exists_isMonicOrthogonalOn_singularJacobi_nonzero`).
   * For `k = 0`, `w` is integrable on `[-1, 1]` and admits a unique monic orthogonal polynomial
     sequence (`isMonicOrthogonalOn_singularJacobi_zero`), while the Theorem 2.1 parameter
     denominators `k^2` and `k^4` vanish, leaving no parameter tuple in `k ∈ [-1, 1]` with both
     orthogonal polynomials and `k ≠ 0` (`theorem_2_1_stated_domain_impossible`).
2. **Regular domain `1 < |k|, α > 0`**:
   * On the extended regular domain `1 < |k|`, `w` is continuous and strictly positive on `(-1, 1)`,
     admits a unique monic orthogonal polynomial sequence (`isMonicOrthogonalOn_singularJacobi`),
     satisfies the Chen--Ismail integration-by-parts hypotheses on `(-1, 1)`
     (`hasLadderIBP_singularJacobi`), and satisfies parameter-differentiation regularity in `t`
     (`hasWeightParamDeriv_singularJacobi`).

## Main declarations

* `setIntegral_Icc_eq_Ioo`, `integrableOn_Icc_iff_Ioo`, `isMonicOrthogonalOn_Icc_iff_Ioo`
* `not_integrableOn_polySq_mul_singularJacobiWeight`,
  `not_integrableOn_singularJacobiWeight`, `lintegral_singularJacobiWeight_eq_top`,
  `not_exists_isMonicOrthogonalOn_singularJacobi_nonzero`
* `isMonicOrthogonalOn_singularJacobi_zero`, `theorem_2_1_stated_domain_impossible`
* `continuousOn_singularJacobiWeight_regular`, `isMonicOrthogonalOn_singularJacobi`,
  `hasLadderIBP_singularJacobi`, `hasWeightParamDeriv_singularJacobi`

## Source correspondence

`main.tex` (`arXiv:2103.07816v1`):
* Weight domain `z, k ∈ [-1, 1], α, t > 0` (`main.tex:88, 118`).
* Orthogonality & ladder/parameter setup (`main.tex:125, 160-168, 183, 298-333`).
-/

public section

open Filter MeasureTheory Set
open scoped ENNReal Polynomial Topology

namespace Papers.arxiv_2103_07816

/-! ### Interval and set-integral bridges on `[-1, 1]` and `(-1, 1)` -/

/-- Set integral on `Icc (-1) 1` equals the set integral on `Ioo (-1) 1`. -/
theorem setIntegral_Icc_eq_Ioo (f : ℝ → ℝ) :
    ∫ x in Icc (-1 : ℝ) 1, f x = ∫ x in Ioo (-1 : ℝ) 1, f x := by
  rw [MeasureTheory.integral_Icc_eq_integral_Ioc, MeasureTheory.integral_Ioc_eq_integral_Ioo]

/-- Integrability on `Icc (-1) 1` is equivalent to integrability on `Ioo (-1) 1`. -/
theorem integrableOn_Icc_iff_Ioo (f : ℝ → ℝ) :
    IntegrableOn f (Icc (-1 : ℝ) 1) ↔ IntegrableOn f (Ioo (-1 : ℝ) 1) :=
  integrableOn_Icc_iff_integrableOn_Ioo

/-- `IsMonicOrthogonalOn` on `Icc (-1) 1` is equivalent to `IsMonicOrthogonalOn` on `Ioo (-1) 1`.
-/
theorem isMonicOrthogonalOn_Icc_iff_Ioo (w : ℝ → ℝ) (P : ℕ → ℝ[X]) (h : ℕ → ℝ) :
    Polynomial.IsMonicOrthogonalOn (Icc (-1 : ℝ) 1) w P h ↔
      Polynomial.IsMonicOrthogonalOn (Ioo (-1 : ℝ) 1) w P h := by
  constructor <;> intro hO
  · exact
      { monic := hO.monic
        natDegree := hO.natDegree
        integrable := fun m n ↦ (integrableOn_Icc_iff_Ioo _).mp (hO.integrable m n)
        integrable_mul_x := fun m n ↦
          (integrableOn_Icc_iff_Ioo _).mp (hO.integrable_mul_x m n)
        normSq_pos := hO.normSq_pos
        ortho := fun m n ↦ by rw [← setIntegral_Icc_eq_Ioo]; exact hO.ortho m n }
  · exact
      { monic := hO.monic
        natDegree := hO.natDegree
        integrable := fun m n ↦ (integrableOn_Icc_iff_Ioo _).mpr (hO.integrable m n)
        integrable_mul_x := fun m n ↦
          (integrableOn_Icc_iff_Ioo _).mpr (hO.integrable_mul_x m n)
        normSq_pos := hO.normSq_pos
        ortho := fun m n ↦ by rw [setIntegral_Icc_eq_Ioo]; exact hO.ortho m n }

/-! ### Non-integrability on the stated domain `k ∈ [-1, 1] \ {0}` -/

private lemma not_intervalIntegrable_inv_sub_left {a δ : ℝ} (hδ : 0 < δ) :
    ¬ IntervalIntegrable (fun y : ℝ ↦ (a - y)⁻¹) volume (a - δ) a := by
  intro hInt
  have hcomp :
      IntervalIntegrable (fun x : ℝ ↦ (a - (a - x))⁻¹) volume (a - (a - δ)) (a - a) :=
    hInt.comp_sub_left a
  have hsymm : IntervalIntegrable (fun x : ℝ ↦ (a - (a - x))⁻¹) volume 0 δ := by
    simpa [sub_sub_cancel] using hcomp.symm
  have h0d : IntervalIntegrable (fun u : ℝ ↦ u⁻¹) volume 0 δ :=
    hsymm.congr fun x _ ↦ by simp [sub_sub_cancel]
  rw [intervalIntegrable_inv_iff] at h0d
  rcases h0d with heq | hmem
  · linarith
  · exact hmem Set.left_mem_uIcc

private lemma exists_poly_lower_bound_near {Q : ℝ[X]} (hQ : Q ≠ 0) (a : ℝ) :
    ∃ (m : ℕ) (c δ : ℝ), 0 < c ∧ 0 < δ ∧
      ∀ y, dist y a < δ → c * (a - y) ^ (2 * m) ≤ (Q.eval y) ^ 2 := by
  let m : ℕ := Q.rootMultiplicity a
  obtain ⟨R, hQR⟩ := Polynomial.pow_rootMultiplicity_dvd Q a
  have hRa : R.eval a ≠ 0 := by
    intro h0
    have hdvd : Polynomial.X - Polynomial.C a ∣ R := Polynomial.dvd_iff_isRoot.mpr h0
    obtain ⟨S, rfl⟩ := hdvd
    have hdvd_succ : (Polynomial.X - Polynomial.C a) ^ (m + 1) ∣ Q := by
      refine ⟨S, ?_⟩
      rw [hQR, pow_succ]
      ring
    have hle : m ≤ m := le_rfl
    rw [Polynomial.rootMultiplicity_le_iff hQ a m] at hle
    exact hle hdvd_succ
  have hRa_pos : 0 < |R.eval a| := abs_pos.mpr hRa
  have hcont : ContinuousAt (fun y : ℝ ↦ R.eval y) a := R.continuous.continuousAt
  rw [Metric.continuousAt_iff] at hcont
  obtain ⟨δ, hδ_pos, hδ⟩ := hcont (|R.eval a| / 2) (half_pos hRa_pos)
  refine ⟨m, (R.eval a) ^ 2 / 4, δ, by positivity, hδ_pos, fun y hy ↦ ?_⟩
  have hdist : |R.eval y - R.eval a| < |R.eval a| / 2 := by
    simpa [Real.dist_eq] using hδ hy
  have hR_ge : |R.eval a| / 2 ≤ |R.eval y| := by
    have htri := abs_sub_abs_le_abs_sub (R.eval a) (R.eval y)
    rw [abs_sub_comm] at htri
    linarith
  have hR_sq : (R.eval a) ^ 2 / 4 ≤ (R.eval y) ^ 2 := by
    have h1 : (|R.eval a| / 2) ^ 2 ≤ |R.eval y| ^ 2 :=
      pow_le_pow_left₀ (by positivity) hR_ge 2
    rw [div_pow, sq_abs] at h1
    norm_num at h1 ⊢
    exact h1
  have hpow_eq : ((y - a) ^ m) ^ 2 = (a - y) ^ (2 * m) := by
    calc
      ((y - a) ^ m) ^ 2 = (y - a) ^ (m * 2) := by rw [← pow_mul]
      _ = ((y - a) ^ 2) ^ m := by rw [mul_comm m 2, pow_mul]
      _ = ((a - y) ^ 2) ^ m := by congr 1; ring
      _ = (a - y) ^ (2 * m) := by rw [← pow_mul, mul_comm 2 m]
  have hQ_eval : (Q.eval y) ^ 2 = (a - y) ^ (2 * m) * (R.eval y) ^ 2 := by
    rw [hQR, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_sub,
      Polynomial.eval_X, Polynomial.eval_C, mul_pow, hpow_eq]
  rw [hQ_eval, mul_comm ((R.eval a) ^ 2 / 4)]
  have hpow_nn : 0 ≤ (a - y) ^ (2 * m) := by
    rw [show (2 * m : ℕ) = m * 2 by ring, pow_mul]
    exact sq_nonneg _
  exact mul_le_mul_of_nonneg_left hR_sq hpow_nn

/-- For any `k ∈ [-1, 1] \ {0}`, `α > 0`, `t > 0`, and any nonzero polynomial `Q : ℝ[X]`,
`(Q(y))^2 * singularJacobiWeight k α t y` fails to be integrable on `[-1, 1]`. -/
theorem not_integrableOn_polySq_mul_singularJacobiWeight {k α t : ℝ}
    (hk : k ∈ Icc (-1 : ℝ) 1) (hk0 : k ≠ 0) (hα : 0 < α) (ht : 0 < t)
    {Q : ℝ[X]} (hQ : Q ≠ 0) :
    ¬ IntegrableOn (fun y ↦ (Q.eval y) ^ 2 * singularJacobiWeight k α t y) (Icc (-1 : ℝ) 1) := by
  intro hInt
  set a : ℝ := |k|
  have ha_pos : 0 < a := abs_pos.mpr hk0
  have ha_le : a ≤ 1 := abs_le.mpr hk
  obtain ⟨m, c, δ₀, hc_pos, hδ₀_pos, hQ_lb⟩ := exists_poly_lower_bound_near hQ a
  set δ : ℝ := min δ₀ (min a (1 / 2))
  have hδ_pos : 0 < δ := lt_min hδ₀_pos (lt_min ha_pos (by norm_num))
  have hδ_le_δ₀ : δ ≤ δ₀ := min_le_left _ _
  have hδ_le_a : δ ≤ a := (min_le_right _ _).trans (min_le_left _ _)
  have hδ_le_half : δ ≤ 1 / 2 := (min_le_right _ _).trans (min_le_right _ _)
  let N : ℕ := Nat.ceil (α + 2 * (m : ℝ) + 2)
  have hN_ge : α + 2 * (m : ℝ) + 2 ≤ (N : ℝ) := Nat.le_ceil _
  set C₀ : ℝ := c * ((t / 2) ^ N / (N.factorial : ℝ))
  have hC₀_pos : 0 < C₀ := by
    have hfac : (0 : ℝ) < (N.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos N)
    positivity
  have hsub : Ioc (a - δ) a ⊆ Icc (-1 : ℝ) 1 := by
    intro y hy
    exact ⟨by linarith [hy.1, hδ_le_a], by linarith [hy.2, ha_le]⟩
  have hInt_Ioc : IntegrableOn (fun y ↦ (Q.eval y) ^ 2 * singularJacobiWeight k α t y)
      (Ioc (a - δ) a) :=
    hInt.mono_set hsub
  have hmeas_lb : AEStronglyMeasurable (fun y : ℝ ↦ C₀ * (a - y)⁻¹)
      (volume.restrict (Ioc (a - δ) a)) :=
    (Measurable.const_mul (measurable_const.sub measurable_id).inv C₀).aestronglyMeasurable
  have hdom : ∀ᵐ y ∂(volume.restrict (Ioc (a - δ) a)),
      ‖C₀ * (a - y)⁻¹‖ ≤ ‖(Q.eval y) ^ 2 * singularJacobiWeight k α t y‖ := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with y hy
    rcases eq_or_lt_of_le hy.2 with rfl | hy_lt
    · simp only [sub_self, inv_zero, mul_zero, norm_zero]
      exact norm_nonneg _
    · have hy_mem_Icc : y ∈ Icc (-1 : ℝ) 1 := hsub hy
      have hu_pos : 0 < a - y := sub_pos.mpr hy_lt
      have hu_lt_δ : a - y < δ := by linarith [hy.1]
      have hu_le_one : a - y ≤ 1 := by linarith [hu_lt_δ, hδ_le_half]
      have hy_pos : 0 < y := by linarith [hy.1, hδ_le_a]
      have hy_dist : dist y a < δ₀ := by
        rw [Real.dist_eq, abs_sub_comm, abs_of_pos hu_pos]
        exact lt_of_lt_of_le hu_lt_δ hδ_le_δ₀
      have hQ_bound : c * (a - y) ^ (2 * m) ≤ (Q.eval y) ^ 2 := hQ_lb y hy_dist
      have h1y_ge : a - y ≤ 1 - y ^ 2 := by nlinarith
      have hrpow_w : (a - y) ^ α ≤ (1 - y ^ 2) ^ α :=
        Real.rpow_le_rpow hu_pos.le h1y_ge hα.le
      have hkz_pos : 0 < k ^ 2 - y ^ 2 := by
        have hsq : k ^ 2 = a ^ 2 := (sq_abs k).symm
        nlinarith [ha_le, hy_pos, hy_lt]
      have hkz_le : k ^ 2 - y ^ 2 ≤ 2 * (a - y) := by
        have hsq : k ^ 2 = a ^ 2 := (sq_abs k).symm
        nlinarith [ha_le, hy_pos, hy_lt]
      have hexp_arg : t / (2 * (a - y)) ≤ -(t / (y ^ 2 - k ^ 2)) := by
        have heq : -(t / (y ^ 2 - k ^ 2)) = t / (k ^ 2 - y ^ 2) := by
          have hneg : y ^ 2 - k ^ 2 = -(k ^ 2 - y ^ 2) := by ring
          rw [hneg, div_neg, neg_neg]
        rw [heq]
        exact div_le_div_of_nonneg_left ht.le hkz_pos hkz_le
      have hexp_taylor :
          (t / (2 * (a - y))) ^ N / (N.factorial : ℝ) ≤ Real.exp (-(t / (y ^ 2 - k ^ 2))) :=
        le_trans (Real.pow_div_factorial_le_exp (x := t / (2 * (a - y))) (by positivity) N)
          (Real.exp_le_exp.mpr hexp_arg)
      have hpow_rewrite :
          (t / (2 * (a - y))) ^ N / (N.factorial : ℝ) =
            ((t / 2) ^ N / (N.factorial : ℝ)) * (a - y) ^ (-(N : ℝ)) := by
        rw [show t / (2 * (a - y)) = (t / 2) * (a - y)⁻¹ by
              have hne : (2 * (a - y)) ≠ 0 := by positivity
              field_simp,
          mul_pow, Real.rpow_neg hu_pos.le, Real.rpow_natCast, inv_pow]
        ring
      rw [hpow_rewrite] at hexp_taylor
      have hC_step :
          C₀ * ((a - y) ^ (2 * m) * (a - y) ^ α * (a - y) ^ (-(N : ℝ))) ≤
            (Q.eval y) ^ 2 * singularJacobiWeight k α t y := by
        have hprod1 : c * (a - y) ^ (2 * m) * ((a - y) ^ α *
            (((t / 2) ^ N / (N.factorial : ℝ)) * (a - y) ^ (-(N : ℝ)))) ≤
            (Q.eval y) ^ 2 * ((1 - y ^ 2) ^ α * Real.exp (-(t / (y ^ 2 - k ^ 2)))) := by
          refine mul_le_mul hQ_bound
            (mul_le_mul hrpow_w hexp_taylor (by positivity)
              (Real.rpow_nonneg (by linarith [hy_mem_Icc.1, hy_mem_Icc.2]) α))
            (by positivity) (sq_nonneg _)
        rw [singularJacobiWeight_apply]
        linarith only [hprod1, show C₀ * ((a - y) ^ (2 * m) * (a - y) ^ α * (a - y) ^ (-(N : ℝ))) =
          c * (a - y) ^ (2 * m) * ((a - y) ^ α *
            (((t / 2) ^ N / (N.factorial : ℝ)) * (a - y) ^ (-(N : ℝ)))) by simp [C₀]; ring]
      have hrpow_comb :
          (a - y) ^ (2 * m) * (a - y) ^ α * (a - y) ^ (-(N : ℝ)) =
            (a - y) ^ (α + 2 * (m : ℝ) - (N : ℝ)) := by
        rw [← Real.rpow_natCast (a - y) (2 * m), ← Real.rpow_add hu_pos,
          ← Real.rpow_add hu_pos]
        congr 1
        push_cast
        ring
      have h_inv_le : (a - y)⁻¹ ≤ (a - y) ^ (α + 2 * (m : ℝ) - (N : ℝ)) := by
        rw [← Real.rpow_neg_one (a - y)]
        exact Real.rpow_le_rpow_of_exponent_ge hu_pos hu_le_one (by linarith)
      have h_fin : C₀ * (a - y)⁻¹ ≤ (Q.eval y) ^ 2 * singularJacobiWeight k α t y := by
        calc
          C₀ * (a - y)⁻¹ ≤ C₀ * (a - y) ^ (α + 2 * (m : ℝ) - (N : ℝ)) :=
            mul_le_mul_of_nonneg_left h_inv_le hC₀_pos.le
          _ = C₀ * ((a - y) ^ (2 * m) * (a - y) ^ α * (a - y) ^ (-(N : ℝ))) := by
            rw [hrpow_comb]
          _ ≤ (Q.eval y) ^ 2 * singularJacobiWeight k α t y := hC_step
      have hw_nonneg : 0 ≤ (Q.eval y) ^ 2 * singularJacobiWeight k α t y :=
        mul_nonneg (sq_nonneg _) (singularJacobiWeight_nonneg k α t hy_mem_Icc)
      have hlb_nonneg : 0 ≤ C₀ * (a - y)⁻¹ := by positivity
      rw [Real.norm_of_nonneg hlb_nonneg, Real.norm_of_nonneg hw_nonneg]
      exact h_fin
  have hInt_C : IntegrableOn (fun y : ℝ ↦ C₀ * (a - y)⁻¹) (Ioc (a - δ) a) :=
    MeasureTheory.Integrable.mono hInt_Ioc hmeas_lb hdom
  have hInt_inv : IntegrableOn (fun y : ℝ ↦ (a - y)⁻¹) (Ioc (a - δ) a) := by
    have hmul : IntegrableOn (fun y : ℝ ↦ C₀⁻¹ * (C₀ * (a - y)⁻¹)) (Ioc (a - δ) a) :=
      hInt_C.const_mul C₀⁻¹
    refine hmul.congr_fun (fun y _ ↦ ?_) measurableSet_Ioc
    simp [hC₀_pos.ne']
  have hII : IntervalIntegrable (fun y : ℝ ↦ (a - y)⁻¹) volume (a - δ) a :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith)).mpr hInt_inv
  exact not_intervalIntegrable_inv_sub_left hδ_pos hII

/-- For `k ∈ [-1, 1] \ {0}`, `α > 0`, and `t > 0`, the weight `singularJacobiWeight k α t`
itself is not integrable on `[-1, 1]`. -/
theorem not_integrableOn_singularJacobiWeight {k α t : ℝ}
    (hk : k ∈ Icc (-1 : ℝ) 1) (hk0 : k ≠ 0) (hα : 0 < α) (ht : 0 < t) :
    ¬ IntegrableOn (singularJacobiWeight k α t) (Icc (-1 : ℝ) 1) := by
  have h := not_integrableOn_polySq_mul_singularJacobiWeight hk hk0 hα ht (Q := 1) one_ne_zero
  simpa only [Polynomial.eval_one, one_pow, one_mul] using h

/-- For `k ∈ [-1, 1] \ {0}`, `α > 0`, and `t > 0`, the Lebesgue integral of
`singularJacobiWeight k α t` on `[-1, 1]` is `⊤`. -/
theorem lintegral_singularJacobiWeight_eq_top {k α t : ℝ}
    (hk : k ∈ Icc (-1 : ℝ) 1) (hk0 : k ≠ 0) (hα : 0 < α) (ht : 0 < t) :
    ∫⁻ y in Icc (-1 : ℝ) 1, ENNReal.ofReal (singularJacobiWeight k α t y) = ⊤ := by
  have hnot := not_integrableOn_singularJacobiWeight hk hk0 hα ht
  have hmeas : Measurable (singularJacobiWeight k α t) := by
    have h1 : Measurable fun y : ℝ ↦ (1 - y ^ 2) ^ α :=
      (measurable_const.sub (measurable_id.pow_const 2)).pow_const α
    have h2 : Measurable fun y : ℝ ↦ Real.exp (-(t / (y ^ 2 - k ^ 2))) :=
      Real.measurable_exp.comp
        ((measurable_const.div ((measurable_id.pow_const 2).sub measurable_const)).neg)
    have heq : singularJacobiWeight k α t =
        fun y ↦ (1 - y ^ 2) ^ α * Real.exp (-(t / (y ^ 2 - k ^ 2))) :=
      singularJacobiWeight_def k α t
    rw [heq]
    exact h1.mul h2
  by_contra hne
  have hfin :
      HasFiniteIntegral (singularJacobiWeight k α t) (volume.restrict (Icc (-1 : ℝ) 1)) := by
    rw [MeasureTheory.hasFiniteIntegral_iff_norm]
    have hcongr :
        (∫⁻ y in Icc (-1 : ℝ) 1, ENNReal.ofReal ‖singularJacobiWeight k α t y‖) =
          ∫⁻ y in Icc (-1 : ℝ) 1, ENNReal.ofReal (singularJacobiWeight k α t y) := by
      refine MeasureTheory.setLIntegral_congr_fun measurableSet_Icc (fun y hy ↦ ?_)
      rw [Real.norm_of_nonneg (singularJacobiWeight_nonneg k α t hy)]
    rw [hcongr]
    exact lt_top_iff_ne_top.mpr hne
  exact hnot ⟨hmeas.aestronglyMeasurable, hfin⟩

/-- On the stated domain `k ∈ [-1, 1] \ {0}`, `α > 0`, `t > 0`, no monic orthogonal polynomial
sequence exists for `singularJacobiWeight k α t` on `[-1, 1]`. -/
theorem not_exists_isMonicOrthogonalOn_singularJacobi_nonzero {k α t : ℝ}
    (hk : k ∈ Icc (-1 : ℝ) 1) (hk0 : k ≠ 0) (hα : 0 < α) (ht : 0 < t) :
    ¬ ∃ P h, Polynomial.IsMonicOrthogonalOn (Icc (-1 : ℝ) 1) (singularJacobiWeight k α t) P h := by
  rintro ⟨P, h, hO⟩
  have hint0 := hO.integrable 0 0
  rw [hO.poly_zero_eq_one] at hint0
  have hint : IntegrableOn (singularJacobiWeight k α t) (Icc (-1 : ℝ) 1) := by
    simpa only [Polynomial.eval_one, one_mul] using hint0
  exact not_integrableOn_singularJacobiWeight hk hk0 hα ht hint

/-! ### Case `k = 0`: existence of orthogonal polynomials vs zero denominators -/

/-- At `k = 0`, all monomial moments of `singularJacobiWeight 0 α t` are integrable on `[-1, 1]`
for `0 < α` and `0 ≤ t`. -/
theorem integrableOn_pow_mul_singularJacobi_zero {α t : ℝ} (hα : 0 < α) (ht : 0 ≤ t) (m : ℕ) :
    IntegrableOn (fun y ↦ y ^ m * singularJacobiWeight 0 α t y) (Icc (-1 : ℝ) 1) := by
  have hmeas : Measurable (fun y : ℝ ↦ y ^ m * singularJacobiWeight 0 α t y) := by
    have heq : (fun y : ℝ ↦ y ^ m * singularJacobiWeight 0 α t y) =
        fun y ↦ y ^ m * ((1 - y ^ 2) ^ α * Real.exp (-(t / (y ^ 2 - 0 ^ 2)))) := by
      ext y
      rw [singularJacobiWeight_apply]
    rw [heq]
    exact (measurable_id.pow_const m).mul
      (((measurable_const.sub (measurable_id.pow_const 2)).pow_const α).mul
        (Real.measurable_exp.comp
          ((measurable_const.div ((measurable_id.pow_const 2).sub measurable_const)).neg)))
  refine MeasureTheory.Measure.integrableOn_of_bounded (measure_Icc_lt_top.ne)
    hmeas.aestronglyMeasurable (M := 1) ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc] with y hy
  have hy_abs : |y| ≤ 1 := abs_le.mpr hy
  have h1y_nonneg : 0 ≤ 1 - y ^ 2 := by nlinarith [hy.1, hy.2]
  have h1y_le : 1 - y ^ 2 ≤ 1 := by nlinarith [sq_nonneg y]
  have hrpow_le : (1 - y ^ 2) ^ α ≤ 1 := Real.rpow_le_one h1y_nonneg h1y_le hα.le
  have hexp_le : Real.exp (-(t / (y ^ 2 - 0 ^ 2))) ≤ 1 := by
    rw [Real.exp_le_one_iff]
    have hden : 0 ≤ y ^ 2 - 0 ^ 2 := by nlinarith [sq_nonneg y]
    exact neg_nonpos.mpr (div_nonneg ht hden)
  have hw_le : singularJacobiWeight 0 α t y ≤ 1 := by
    rw [singularJacobiWeight_apply]
    calc
      (1 - y ^ 2) ^ α * Real.exp (-(t / (y ^ 2 - 0 ^ 2)))
          ≤ 1 * 1 := mul_le_mul hrpow_le hexp_le (Real.exp_pos _).le zero_le_one
      _ = 1 := one_mul 1
  have hw_nonneg : 0 ≤ singularJacobiWeight 0 α t y := singularJacobiWeight_nonneg 0 α t hy
  rw [Real.norm_eq_abs, abs_mul, abs_pow]
  calc
    |y| ^ m * |singularJacobiWeight 0 α t y|
        ≤ 1 ^ m * 1 := mul_le_mul ((pow_le_one₀ (abs_nonneg y) hy_abs).trans_eq (one_pow m).symm)
          (by rw [abs_of_nonneg hw_nonneg]; exact hw_le) (abs_nonneg _) (pow_nonneg zero_le_one m)
    _ = 1 := by simp

private lemma integrableOn_eval_mul_weight_of_pow {s : Set ℝ} {w : ℝ → ℝ}
    (hInt : ∀ m : ℕ, IntegrableOn (fun y ↦ y ^ m * w y) s) (Q : ℝ[X]) :
    IntegrableOn (fun y ↦ Q.eval y * w y) s := by
  have hfun : (fun y ↦ Q.eval y * w y) =
      fun y ↦ ∑ k ∈ Finset.range (Q.natDegree + 1), Q.coeff k * (y ^ k * w y) := by
    ext y
    rw [Q.eval_eq_sum_range, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    ring
  rw [hfun]
  exact MeasureTheory.integrable_finsetSum _ fun k _ ↦ (hInt k).const_mul (Q.coeff k)

private lemma integral_polySq_pos_of_pos_on_Ioo {w : ℝ → ℝ}
    (hInt : ∀ m : ℕ, IntegrableOn (fun y ↦ y ^ m * w y) (Icc (-1 : ℝ) 1))
    (hw_nonneg : ∀ y ∈ Icc (-1 : ℝ) 1, 0 ≤ w y)
    (hw_pos : ∀ y ∈ Ioo (-1 : ℝ) 1, 0 < w y)
    {Q : ℝ[X]} (hQ : Q ≠ 0) :
    0 < ∫ y in Icc (-1 : ℝ) 1, (Q.eval y) ^ 2 * w y := by
  have hint : IntegrableOn (fun y ↦ (Q.eval y) ^ 2 * w y) (Icc (-1 : ℝ) 1) := by
    have hfun : (fun y ↦ (Q.eval y) ^ 2 * w y) = fun y ↦ (Q * Q).eval y * w y := by
      ext y; simp [sq]
    rw [hfun]
    exact integrableOn_eval_mul_weight_of_pow hInt (Q * Q)
  have hnn : 0 ≤ᵐ[volume.restrict (Icc (-1 : ℝ) 1)] fun y ↦ (Q.eval y) ^ 2 * w y := by
    filter_upwards [ae_restrict_mem measurableSet_Icc] with y hy
    exact mul_nonneg (sq_nonneg _) (hw_nonneg y hy)
  rw [MeasureTheory.setIntegral_pos_iff_support_of_nonneg_ae hnn hint]
  have hsub : Ioo (-1 : ℝ) 1 \ (Q.roots.toFinset : Set ℝ) ⊆
      Function.support (fun y ↦ (Q.eval y) ^ 2 * w y) ∩ Icc (-1 : ℝ) 1 := by
    intro y ⟨hy_oo, hy_nroot⟩
    refine ⟨?_, Ioo_subset_Icc_self hy_oo⟩
    have hQy : Q.eval y ≠ 0 := by
      intro h0
      apply hy_nroot
      simp [Multiset.mem_toFinset, Polynomial.mem_roots hQ, h0]
    exact ne_of_gt (mul_pos (sq_pos_of_ne_zero hQy) (hw_pos y hy_oo))
  have hmeas_diff :
      0 < volume (Ioo (-1 : ℝ) 1 \ (Q.roots.toFinset : Set ℝ)) := by
    have hvol_oo : volume (Ioo (-1 : ℝ) 1) = 2 := by
      rw [Real.volume_Ioo]
      norm_num
    have hvol_fin : volume (Q.roots.toFinset : Set ℝ) = 0 :=
      Q.roots.toFinset.finite_toSet.measure_zero volume
    have hdiff_eq :
        volume (Ioo (-1 : ℝ) 1 \ (Q.roots.toFinset : Set ℝ)) = volume (Ioo (-1 : ℝ) 1) :=
      MeasureTheory.measure_sdiff_null hvol_fin
    rw [hdiff_eq, hvol_oo]
    norm_num
  exact lt_of_lt_of_le hmeas_diff (MeasureTheory.measure_mono hsub)

/-- At `k = 0`, `singularJacobiWeight 0 α t` admits a unique monic orthogonal polynomial
sequence on `[-1, 1]` for all `0 < α` and `0 ≤ t`. -/
theorem isMonicOrthogonalOn_singularJacobi_zero {α t : ℝ} (hα : 0 < α) (ht : 0 ≤ t) :
    Polynomial.IsMonicOrthogonalOn (Icc (-1 : ℝ) 1) (singularJacobiWeight 0 α t)
      (Polynomial.gramSchmidtMonicPoly (Icc (-1 : ℝ) 1) (singularJacobiWeight 0 α t))
      (Polynomial.gramSchmidtNormSq (Icc (-1 : ℝ) 1) (singularJacobiWeight 0 α t)) :=
  Polynomial.isMonicOrthogonalOn_gramSchmidt (Icc (-1 : ℝ) 1) (singularJacobiWeight 0 α t)
    (integrableOn_pow_mul_singularJacobi_zero hα ht)
    (fun _ hQ ↦ integral_polySq_pos_of_pos_on_Ioo
      (integrableOn_pow_mul_singularJacobi_zero hα ht)
      (fun _ hy ↦ singularJacobiWeight_nonneg 0 α t hy)
      (fun _ hy ↦ singularJacobiWeight_pos 0 α t hy) hQ)

/-- Joint impossibility on the paper's stated parameter domain `k ∈ [-1, 1], α > 0, t > 0`
(`main.tex:88, 118, 183`): no parameter tuple `(k, α, t)` simultaneously admits monic orthogonal
polynomials for `singularJacobiWeight k α t` on `[-1, 1]` and has `k ≠ 0` (nonzero denominators in
`ε` and `η`). -/
theorem theorem_2_1_stated_domain_impossible {k α t : ℝ}
    (hk : k ∈ Icc (-1 : ℝ) 1) (hα : 0 < α) (ht : 0 < t) :
    ¬ (k ≠ 0 ∧ ∃ P h,
      Polynomial.IsMonicOrthogonalOn (Icc (-1 : ℝ) 1) (singularJacobiWeight k α t) P h) := by
  rintro ⟨hk0, hex⟩
  exact not_exists_isMonicOrthogonalOn_singularJacobi_nonzero hk hk0 hα ht hex

/-! ### Regular domain `1 < |k|`: continuity, orthogonality, ladder IBP, and `t`-differentiability
-/

/-- On the regular domain `1 < |k|`, `0 < α`, `singularJacobiWeight k α t` is continuous on
`[-1, 1]`. -/
theorem continuousOn_singularJacobiWeight_regular {k α : ℝ} (hk : 1 < |k|) (hα : 0 < α)
    (t : ℝ) : ContinuousOn (singularJacobiWeight k α t) (Icc (-1 : ℝ) 1) := by
  have h1 : ContinuousOn (fun z : ℝ ↦ (1 - z ^ 2) ^ α) (Icc (-1 : ℝ) 1) :=
    (continuousOn_const.sub (continuousOn_id.pow 2)).rpow_const fun _ _ ↦ Or.inr hα.le
  have h2 : ContinuousOn (fun z : ℝ ↦ Real.exp (-(t / (z ^ 2 - k ^ 2)))) (Icc (-1 : ℝ) 1) :=
    ContinuousOn.rexp (ContinuousOn.neg (ContinuousOn.div continuousOn_const
      ((continuousOn_id.pow 2).sub continuousOn_const) fun z hz ↦ by
      obtain ⟨hkz, _⟩ := singularJacobiWeight_eq_exp_sub k α t hk hz
      intro h0
      have h0' : z ^ 2 - k ^ 2 = 0 := h0
      linarith))
  have heq : singularJacobiWeight k α t =
      fun z ↦ (1 - z ^ 2) ^ α * Real.exp (-(t / (z ^ 2 - k ^ 2))) :=
    singularJacobiWeight_def k α t
  rw [heq]
  exact ContinuousOn.mul h1 h2

/-- Moment integrability of `singularJacobiWeight k α t` on `[-1, 1]` for `1 < |k|`, `0 < α`. -/
theorem integrableOn_pow_mul_singularJacobi_regular {k α : ℝ} (hk : 1 < |k|) (hα : 0 < α)
    (t : ℝ) (m : ℕ) :
    IntegrableOn (fun y ↦ y ^ m * singularJacobiWeight k α t y) (Icc (-1 : ℝ) 1) :=
  ((continuousOn_id.pow m).mul (continuousOn_singularJacobiWeight_regular hk hα t)).integrableOn_Icc

/-- Strict positivity of weighted polynomial square integrals on `[-1, 1]` for `1 < |k|`, `0 < α`.
-/
theorem integral_polySq_pos_singularJacobi_regular {k α : ℝ} (hk : 1 < |k|) (hα : 0 < α)
    (t : ℝ) {Q : ℝ[X]} (hQ : Q ≠ 0) :
    0 < ∫ y in Icc (-1 : ℝ) 1, (Q.eval y) ^ 2 * singularJacobiWeight k α t y :=
  integral_polySq_pos_of_pos_on_Ioo
    (integrableOn_pow_mul_singularJacobi_regular hk hα t)
    (fun _ hy ↦ singularJacobiWeight_nonneg k α t hy)
    (fun _ hy ↦ singularJacobiWeight_pos k α t hy) hQ

/-- Existence of a unique monic orthogonal polynomial sequence on `[-1, 1]` for
`singularJacobiWeight k α t` on the regular domain `1 < |k|`, `0 < α`. -/
theorem isMonicOrthogonalOn_singularJacobi {k α : ℝ} (hk : 1 < |k|) (hα : 0 < α) (t : ℝ) :
    Polynomial.IsMonicOrthogonalOn (Icc (-1 : ℝ) 1) (singularJacobiWeight k α t)
      (Polynomial.gramSchmidtMonicPoly (Icc (-1 : ℝ) 1) (singularJacobiWeight k α t))
      (Polynomial.gramSchmidtNormSq (Icc (-1 : ℝ) 1) (singularJacobiWeight k α t)) :=
  Polynomial.isMonicOrthogonalOn_gramSchmidt (Icc (-1 : ℝ) 1) (singularJacobiWeight k α t)
    (integrableOn_pow_mul_singularJacobi_regular hk hα t)
    (fun _ hQ ↦ integral_polySq_pos_singularJacobi_regular hk hα t hQ)

/-- Integrability of `(1 - y^2)^(α - 1)` on `(-1, 1)` for all `0 < α`. -/
theorem integrableOn_one_sub_sq_rpow_pred {α : ℝ} (hα : 0 < α) :
    IntegrableOn (fun y : ℝ ↦ (1 - y ^ 2) ^ (α - 1)) (Ioo (-1 : ℝ) 1) := by
  have hr : (-1 : ℝ) < α - 1 := by linarith
  have hint_sub : IntegrableOn (fun y : ℝ ↦ (1 - y) ^ (α - 1)) (Ioc (0 : ℝ) 1) := by
    have h1 : IntervalIntegrable (fun u : ℝ ↦ u ^ (α - 1)) volume 0 1 :=
      intervalIntegral.intervalIntegrable_rpow' hr
    have h2 : IntervalIntegrable (fun y : ℝ ↦ (1 - y) ^ (α - 1)) volume 0 1 := by
      simpa using (h1.comp_sub_left 1).symm
    exact (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp h2
  have hint_add : IntegrableOn (fun y : ℝ ↦ (1 + y) ^ (α - 1)) (Ioc (-1 : ℝ) 0) := by
    have h1 : IntervalIntegrable (fun u : ℝ ↦ u ^ (α - 1)) volume 0 1 :=
      intervalIntegral.intervalIntegrable_rpow' hr
    have h2 : IntervalIntegrable (fun y : ℝ ↦ (1 + y) ^ (α - 1)) volume (-1) 0 := by
      simpa [add_comm] using h1.comp_add_right 1
    exact (intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num)).mp h2
  have hint_right : IntegrableOn (fun y : ℝ ↦ (1 - y ^ 2) ^ (α - 1)) (Ioo (0 : ℝ) 1) := by
    have hcont : ContinuousOn (fun y : ℝ ↦ (1 + y) ^ (α - 1)) (Icc (0 : ℝ) 1) :=
      (continuousOn_const.add continuousOn_id).rpow_const fun y hy ↦
        Or.inl (by change (1 : ℝ) + y ≠ 0; linarith [hy.1])
    have hmul : IntegrableOn (fun y : ℝ ↦ (1 - y) ^ (α - 1) * (1 + y) ^ (α - 1))
        (Ioc (0 : ℝ) 1) :=
      MeasureTheory.IntegrableOn.mul_continuousOn_of_subset hint_sub hcont measurableSet_Ioc
        isCompact_Icc Ioc_subset_Icc_self
    refine (hmul.mono_set Ioo_subset_Ioc_self).congr_fun (fun y hy ↦ ?_) measurableSet_Ioo
    have h1p : 0 ≤ 1 + y := by linarith [hy.1]
    have h1m : 0 ≤ 1 - y := by linarith [hy.2]
    dsimp only
    rw [← Real.mul_rpow h1m h1p]
    congr 1
    ring
  have hint_left : IntegrableOn (fun y : ℝ ↦ (1 - y ^ 2) ^ (α - 1)) (Ioo (-1 : ℝ) 0) := by
    have hcont : ContinuousOn (fun y : ℝ ↦ (1 - y) ^ (α - 1)) (Icc (-1 : ℝ) 0) :=
      (continuousOn_const.sub continuousOn_id).rpow_const fun y hy ↦
        Or.inl (by change (1 : ℝ) - y ≠ 0; linarith [hy.2])
    have hmul : IntegrableOn (fun y : ℝ ↦ (1 + y) ^ (α - 1) * (1 - y) ^ (α - 1))
        (Ioc (-1 : ℝ) 0) :=
      MeasureTheory.IntegrableOn.mul_continuousOn_of_subset hint_add hcont measurableSet_Ioc
        isCompact_Icc Ioc_subset_Icc_self
    refine (hmul.mono_set Ioo_subset_Ioc_self).congr_fun (fun y hy ↦ ?_) measurableSet_Ioo
    have h1p : 0 ≤ 1 + y := by linarith [hy.1]
    have h1m : 0 ≤ 1 - y := by linarith [hy.2]
    dsimp only
    rw [← Real.mul_rpow h1p h1m]
    congr 1
    ring
  have hmid : IntegrableOn (fun y : ℝ ↦ (1 - y ^ 2) ^ (α - 1)) ({0} : Set ℝ) := by
    simp
  have hunion :
      Ioo (-1 : ℝ) 1 ⊆ (Ioo (-1 : ℝ) 0 ∪ {0}) ∪ Ioo (0 : ℝ) 1 := by
    intro y hy
    rcases lt_trichotomy y 0 with hlt | rfl | hgt
    · exact Or.inl (Or.inl ⟨hy.1, hlt⟩)
    · exact Or.inl (Or.inr rfl)
    · exact Or.inr ⟨hgt, hy.2⟩
  exact ((hint_left.union hmid).union hint_right).mono_set hunion

private lemma integrableOn_mul_one_sub_sq_rpow_pred {α : ℝ} (hα : 0 < α) {g : ℝ → ℝ}
    (hg : ContinuousOn g (Icc (-1 : ℝ) 1)) :
    IntegrableOn (fun y : ℝ ↦ g y * (1 - y ^ 2) ^ (α - 1)) (Ioo (-1 : ℝ) 1) := by
  have hmul : IntegrableOn (fun y : ℝ ↦ (1 - y ^ 2) ^ (α - 1) * g y) (Ioo (-1 : ℝ) 1) :=
    MeasureTheory.IntegrableOn.mul_continuousOn_of_subset
      (integrableOn_one_sub_sq_rpow_pred hα) hg measurableSet_Ioo isCompact_Icc
      Ioo_subset_Icc_self
  refine hmul.congr_fun (fun y _ ↦ ?_) measurableSet_Ioo
  dsimp only
  ring

private lemma continuousOn_exp_singular_part {k : ℝ} (hk : 1 < |k|) (t : ℝ) :
    ContinuousOn (fun y : ℝ ↦ Real.exp (-(t / (y ^ 2 - k ^ 2)))) (Icc (-1 : ℝ) 1) :=
  ContinuousOn.rexp (ContinuousOn.neg (ContinuousOn.div continuousOn_const
    ((continuousOn_id.pow 2).sub continuousOn_const) fun y hy ↦ by
    obtain ⟨hkz, _⟩ := singularJacobiWeight_eq_exp_sub k 1 t hk hy
    intro h0
    have h0' : y ^ 2 - k ^ 2 = 0 := h0
    linarith))

private lemma hasDerivAt_singularJacobiWeight {k α t y : ℝ}
    (hk : 1 < |k|) (hy : y ∈ Ioo (-1 : ℝ) 1) :
    HasDerivAt (singularJacobiWeight k α t)
      (-(singularJacobiPotDeriv k α t y) * singularJacobiWeight k α t y) y := by
  have h1y_pos : 0 < 1 - y ^ 2 := by nlinarith [hy.1, hy.2]
  have hyk_ne : y ^ 2 - k ^ 2 ≠ 0 := by
    obtain ⟨hkz, _⟩ := singularJacobiWeight_eq_exp_sub k α t hk (Ioo_subset_Icc_self hy)
    linarith
  have hd_sub : HasDerivAt (fun x : ℝ ↦ 1 - x ^ 2) (-2 * y) y := by
    convert (hasDerivAt_const y (1 : ℝ)).sub (hasDerivAt_pow 2 y) using 1
    ring
  have hd_pow : HasDerivAt (fun x : ℝ ↦ (1 - x ^ 2) ^ α)
      (α * (1 - y ^ 2) ^ (α - 1) * (-2 * y)) y := by
    have hc : HasDerivAt (fun x : ℝ ↦ (fun u : ℝ ↦ u ^ α) (1 - x ^ 2))
        ((α * (1 - y ^ 2) ^ (α - 1)) * (-2 * y)) y :=
      HasDerivAt.comp y (Real.hasDerivAt_rpow_const (Or.inl h1y_pos.ne')) hd_sub
    simpa using hc
  have hpow_eq :
      α * (1 - y ^ 2) ^ (α - 1) * (-2 * y) =
        -(2 * α * y / (1 - y ^ 2)) * (1 - y ^ 2) ^ α := by
    rw [Real.rpow_sub h1y_pos, Real.rpow_one]
    field_simp [h1y_pos.ne']
  rw [hpow_eq] at hd_pow
  have hd_den : HasDerivAt (fun x : ℝ ↦ x ^ 2 - k ^ 2) (2 * y) y := by
    convert (hasDerivAt_pow 2 y).sub (hasDerivAt_const y (k ^ 2)) using 1
    ring
  have hd_frac : HasDerivAt (fun x : ℝ ↦ -(t / (x ^ 2 - k ^ 2)))
      (2 * t * y / (y ^ 2 - k ^ 2) ^ 2) y := by
    have hinv := hd_den.inv hyk_ne
    have hmul : HasDerivAt (fun x : ℝ ↦ (-t) * (x ^ 2 - k ^ 2)⁻¹)
        (0 * (y ^ 2 - k ^ 2)⁻¹ + (-t) * (-(2 * y) / (y ^ 2 - k ^ 2) ^ 2)) y :=
      (hasDerivAt_const y (-t)).mul hinv
    have hsimp : (fun x : ℝ ↦ -(t / (x ^ 2 - k ^ 2))) =
        fun x ↦ (-t) * (x ^ 2 - k ^ 2)⁻¹ := by
      ext x; ring
    have hval : 0 * (y ^ 2 - k ^ 2)⁻¹ + (-t) * (-(2 * y) / (y ^ 2 - k ^ 2) ^ 2) =
        2 * t * y / (y ^ 2 - k ^ 2) ^ 2 := by
      field_simp [hyk_ne]
      ring
    rw [hsimp]
    rwa [hval] at hmul
  have hd_exp : HasDerivAt (fun x : ℝ ↦ Real.exp (-(t / (x ^ 2 - k ^ 2))))
      (2 * t * y / (y ^ 2 - k ^ 2) ^ 2 * Real.exp (-(t / (y ^ 2 - k ^ 2)))) y := by
    simpa [Function.comp_def, mul_comm] using (Real.hasDerivAt_exp _).comp y hd_frac
  have hprod : HasDerivAt (fun x : ℝ ↦ (1 - x ^ 2) ^ α * Real.exp (-(t / (x ^ 2 - k ^ 2))))
      (-(2 * α * y / (1 - y ^ 2)) * (1 - y ^ 2) ^ α * Real.exp (-(t / (y ^ 2 - k ^ 2))) +
        (1 - y ^ 2) ^ α *
          (2 * t * y / (y ^ 2 - k ^ 2) ^ 2 * Real.exp (-(t / (y ^ 2 - k ^ 2))))) y :=
    hd_pow.mul hd_exp
  have hval :
      -(2 * α * y / (1 - y ^ 2)) * (1 - y ^ 2) ^ α * Real.exp (-(t / (y ^ 2 - k ^ 2))) +
        (1 - y ^ 2) ^ α * (2 * t * y / (y ^ 2 - k ^ 2) ^ 2 * Real.exp (-(t / (y ^ 2 - k ^ 2)))) =
        -(singularJacobiPotDeriv k α t y) * singularJacobiWeight k α t y := by
    simp only [singularJacobiPotDeriv_apply, singularJacobiWeight_apply]
    ring
  rw [hval, ← singularJacobiWeight_def k α t] at hprod
  exact hprod

/-- Chen--Ismail integration-by-parts and difference-quotient hypotheses on `Ioo (-1) 1` for
`singularJacobiWeight k α t` on the regular domain `1 < |k|`, `0 < α`. -/
theorem hasLadderIBP_singularJacobi {k α : ℝ} (hk : 1 < |k|) (hα : 0 < α) (t : ℝ) :
    Polynomial.HasLadderIBP (Ioo (-1 : ℝ) 1) (singularJacobiWeight k α t)
      (singularJacobiPotDeriv k α t) (singularJacobiKernel k α t)
      (Set.univ \ {-1, 1, -k, k}) := by
  have hexp_cont : ContinuousOn (fun y : ℝ ↦ Real.exp (-(t / (y ^ 2 - k ^ 2)))) (Icc (-1 : ℝ) 1) :=
    continuousOn_exp_singular_part hk t
  have hden_cont : ContinuousOn (fun y : ℝ ↦ (y ^ 2 - k ^ 2) ^ 2) (Icc (-1 : ℝ) 1) :=
    ((continuousOn_id.pow 2).sub continuousOn_const).pow 2
  have hden_ne : ∀ y ∈ Icc (-1 : ℝ) 1, (y ^ 2 - k ^ 2) ^ 2 ≠ 0 := fun y hy ↦ by
    obtain ⟨hkz, _⟩ := singularJacobiWeight_eq_exp_sub k α t hk hy
    exact pow_ne_zero 2 (by linarith)
  have hint_vDeriv : ∀ Q : ℝ[X],
      IntegrableOn (fun y ↦ Q.eval y * singularJacobiPotDeriv k α t y *
        singularJacobiWeight k α t y) (Ioo (-1 : ℝ) 1) := by
    intro Q
    let g₁ : ℝ → ℝ := fun y ↦ 2 * α * y * Q.eval y * Real.exp (-(t / (y ^ 2 - k ^ 2)))
    let g₂ : ℝ → ℝ := fun y ↦
      -(2 * t * y / (y ^ 2 - k ^ 2) ^ 2) * Q.eval y * singularJacobiWeight k α t y
    have hg₁ : ContinuousOn g₁ (Icc (-1 : ℝ) 1) :=
      (((continuousOn_const.mul continuousOn_id).mul Q.continuous.continuousOn)).mul hexp_cont
    have hg₂ : ContinuousOn g₂ (Icc (-1 : ℝ) 1) := by
      have hq : ContinuousOn (fun y : ℝ ↦ 2 * t * y / (y ^ 2 - k ^ 2) ^ 2) (Icc (-1 : ℝ) 1) :=
        (continuousOn_const.mul continuousOn_id).div hden_cont hden_ne
      exact ((hq.neg.mul Q.continuous.continuousOn)).mul
        (continuousOn_singularJacobiWeight_regular hk hα t)
    have hI₁ : IntegrableOn (fun y ↦ g₁ y * (1 - y ^ 2) ^ (α - 1)) (Ioo (-1 : ℝ) 1) :=
      integrableOn_mul_one_sub_sq_rpow_pred hα hg₁
    have hI₂ : IntegrableOn g₂ (Ioo (-1 : ℝ) 1) := hg₂.integrableOn_Icc.mono_set Ioo_subset_Icc_self
    refine (hI₁.add hI₂).congr_fun (fun y hy ↦ ?_) measurableSet_Ioo
    have h1y_pos : 0 < 1 - y ^ 2 := by nlinarith [hy.1, hy.2]
    have hrpow : (1 - y ^ 2) ^ α / (1 - y ^ 2) = (1 - y ^ 2) ^ (α - 1) := by
      rw [Real.rpow_sub h1y_pos, Real.rpow_one]
    simp only [g₁, g₂, singularJacobiPotDeriv_apply, singularJacobiWeight_apply]
    calc
      2 * α * y * Q.eval y * Real.exp (-(t / (y ^ 2 - k ^ 2))) * (1 - y ^ 2) ^ (α - 1) +
          -(2 * t * y / (y ^ 2 - k ^ 2) ^ 2) * Q.eval y *
            ((1 - y ^ 2) ^ α * Real.exp (-(t / (y ^ 2 - k ^ 2))))
          = 2 * α * y * Q.eval y * Real.exp (-(t / (y ^ 2 - k ^ 2))) *
              ((1 - y ^ 2) ^ α / (1 - y ^ 2)) -
            2 * t * y / (y ^ 2 - k ^ 2) ^ 2 * Q.eval y *
              ((1 - y ^ 2) ^ α * Real.exp (-(t / (y ^ 2 - k ^ 2)))) := by
        rw [hrpow]; ring
      _ = Q.eval y * (2 * α * y / (1 - y ^ 2) - 2 * t * y / (y ^ 2 - k ^ 2) ^ 2) *
            ((1 - y ^ 2) ^ α * Real.exp (-(t / (y ^ 2 - k ^ 2)))) := by
        field_simp [h1y_pos.ne']
  refine
    { nullMeasurableSet := measurableSet_Ioo.nullMeasurableSet
      kernel_mul_sub := fun z hz y hy ↦ ?_
      integrable_kernel := fun z hz Q ↦ ?_
      integrable_vDeriv := hint_vDeriv
      ibp := fun Q ↦ ?_ }
  · have hz1 : 1 - z ^ 2 ≠ 0 := by
      intro h0
      have hsq : z ^ 2 = 1 := by linarith
      rcases sq_eq_one_iff.mp hsq with rfl | rfl <;> simp at hz
    have hzk : z ^ 2 - k ^ 2 ≠ 0 := by
      intro h0
      have hsq : z ^ 2 = k ^ 2 := by linarith
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with rfl | rfl <;> simp at hz
    have hy1 : 1 - y ^ 2 ≠ 0 := by nlinarith [hy.1, hy.2]
    have hyk : y ^ 2 - k ^ 2 ≠ 0 := by
      obtain ⟨hkz, _⟩ := singularJacobiWeight_eq_exp_sub k α t hk (Ioo_subset_Icc_self hy)
      linarith
    exact singularJacobiKernel_mul_sub hz1 hy1 hzk hyk
  · have hz1 : 1 - z ^ 2 ≠ 0 := by
      intro h0
      have hsq : z ^ 2 = 1 := by linarith
      rcases sq_eq_one_iff.mp hsq with rfl | rfl <;> simp at hz
    let g₁ : ℝ → ℝ := fun y ↦
      2 * α * (1 + y * z) / (1 - z ^ 2) * Q.eval y * Real.exp (-(t / (y ^ 2 - k ^ 2)))
    let g₂ : ℝ → ℝ := fun y ↦
      -(2 * t * (k ^ 4 - y * z * (z ^ 2 + y * z + y ^ 2) + 2 * k ^ 2 * y * z) /
        ((z ^ 2 - k ^ 2) ^ 2 * (y ^ 2 - k ^ 2) ^ 2)) * Q.eval y * singularJacobiWeight k α t y
    have hg₁ : ContinuousOn g₁ (Icc (-1 : ℝ) 1) := by
      have hc : ContinuousOn (fun y : ℝ ↦ 2 * α * (1 + y * z) / (1 - z ^ 2)) (Icc (-1 : ℝ) 1) :=
        ((continuousOn_const.mul
          (continuousOn_const.add (continuousOn_id.mul continuousOn_const))).div
          continuousOn_const (fun _ _ ↦ hz1))
      exact (hc.mul Q.continuous.continuousOn).mul hexp_cont
    have hg₂ : ContinuousOn g₂ (Icc (-1 : ℝ) 1) := by
      have hnum : ContinuousOn
          (fun y : ℝ ↦ 2 * t * (k ^ 4 - y * z * (z ^ 2 + y * z + y ^ 2) + 2 * k ^ 2 * y * z))
          (Icc (-1 : ℝ) 1) := by
        refine continuousOn_const.mul ?_
        have hp : Continuous (fun y : ℝ ↦
            k ^ 4 - y * z * (z ^ 2 + y * z + y ^ 2) + 2 * k ^ 2 * y * z) := by
          fun_prop
        exact hp.continuousOn
      have hbot : ContinuousOn (fun y : ℝ ↦ (z ^ 2 - k ^ 2) ^ 2 * (y ^ 2 - k ^ 2) ^ 2)
          (Icc (-1 : ℝ) 1) :=
        continuousOn_const.mul hden_cont
      have hbot_ne : ∀ y ∈ Icc (-1 : ℝ) 1, (z ^ 2 - k ^ 2) ^ 2 * (y ^ 2 - k ^ 2) ^ 2 ≠ 0 := by
        intro y hy
        refine mul_ne_zero (pow_ne_zero 2 ?_) (hden_ne y hy)
        intro h0
        have hsq : z ^ 2 = k ^ 2 := by linarith
        rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with rfl | rfl <;> simp at hz
      exact (((hnum.div hbot hbot_ne).neg).mul Q.continuous.continuousOn).mul
        (continuousOn_singularJacobiWeight_regular hk hα t)
    have hI₁ : IntegrableOn (fun y ↦ g₁ y * (1 - y ^ 2) ^ (α - 1)) (Ioo (-1 : ℝ) 1) :=
      integrableOn_mul_one_sub_sq_rpow_pred hα hg₁
    have hI₂ : IntegrableOn g₂ (Ioo (-1 : ℝ) 1) := hg₂.integrableOn_Icc.mono_set Ioo_subset_Icc_self
    refine (hI₁.add hI₂).congr_fun (fun y hy ↦ ?_) measurableSet_Ioo
    have h1y_pos : 0 < 1 - y ^ 2 := by nlinarith [hy.1, hy.2]
    have hrpow : (1 - y ^ 2) ^ α / (1 - y ^ 2) = (1 - y ^ 2) ^ (α - 1) := by
      rw [Real.rpow_sub h1y_pos, Real.rpow_one]
    simp only [g₁, g₂, singularJacobiKernel_apply, singularJacobiWeight_apply]
    calc
      2 * α * (1 + y * z) / (1 - z ^ 2) * Q.eval y * Real.exp (-(t / (y ^ 2 - k ^ 2))) *
          (1 - y ^ 2) ^ (α - 1) +
        -(2 * t * (k ^ 4 - y * z * (z ^ 2 + y * z + y ^ 2) + 2 * k ^ 2 * y * z) /
          ((z ^ 2 - k ^ 2) ^ 2 * (y ^ 2 - k ^ 2) ^ 2)) * Q.eval y *
            ((1 - y ^ 2) ^ α * Real.exp (-(t / (y ^ 2 - k ^ 2))))
          = 2 * α * (1 + y * z) / (1 - z ^ 2) * Q.eval y * Real.exp (-(t / (y ^ 2 - k ^ 2))) *
              ((1 - y ^ 2) ^ α / (1 - y ^ 2)) -
            2 * t * (k ^ 4 - y * z * (z ^ 2 + y * z + y ^ 2) + 2 * k ^ 2 * y * z) /
              ((z ^ 2 - k ^ 2) ^ 2 * (y ^ 2 - k ^ 2) ^ 2) * Q.eval y *
              ((1 - y ^ 2) ^ α * Real.exp (-(t / (y ^ 2 - k ^ 2)))) := by
        rw [hrpow]; ring
      _ = (2 * α * (1 + y * z) / ((1 - z ^ 2) * (1 - y ^ 2)) -
            2 * t * (k ^ 4 - y * z * (z ^ 2 + y * z + y ^ 2) + 2 * k ^ 2 * y * z) /
              ((z ^ 2 - k ^ 2) ^ 2 * (y ^ 2 - k ^ 2) ^ 2)) *
            Q.eval y * ((1 - y ^ 2) ^ α * Real.exp (-(t / (y ^ 2 - k ^ 2)))) := by
        field_simp [hz1, h1y_pos.ne']
  · let F : ℝ → ℝ := fun y ↦ Q.eval y * singularJacobiWeight k α t y
    let F' : ℝ → ℝ := fun y ↦
      (Polynomial.derivative Q).eval y * singularJacobiWeight k α t y -
        Q.eval y * singularJacobiPotDeriv k α t y * singularJacobiWeight k α t y
    have hF_cont : ContinuousOn F (Icc (-1 : ℝ) 1) :=
      Q.continuous.continuousOn.mul (continuousOn_singularJacobiWeight_regular hk hα t)
    have hF_deriv : ∀ y ∈ Ioo (-1 : ℝ) 1, HasDerivAt F (F' y) y := by
      intro y hy
      have hd := (Q.hasDerivAt y).mul
        (hasDerivAt_singularJacobiWeight (α := α) (t := t) hk hy)
      have heq : (Polynomial.derivative Q).eval y * singularJacobiWeight k α t y +
          Q.eval y * (-(singularJacobiPotDeriv k α t y) * singularJacobiWeight k α t y) = F' y := by
        simp only [F']
        ring
      rwa [heq] at hd
    have hF'_int_oo : IntegrableOn F' (Ioo (-1 : ℝ) 1) := by
      have h1 : IntegrableOn (fun y ↦ (Polynomial.derivative Q).eval y *
          singularJacobiWeight k α t y) (Ioo (-1 : ℝ) 1) :=
        (((Polynomial.derivative Q).continuous.continuousOn.mul
          (continuousOn_singularJacobiWeight_regular hk hα t)).integrableOn_Icc).mono_set
          Ioo_subset_Icc_self
      exact h1.sub (hint_vDeriv Q)
    have hF'_ii : IntervalIntegrable F' volume (-1) 1 :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num)).mpr
        (((integrableOn_Icc_iff_Ioo F').mpr hF'_int_oo).mono_set Ioc_subset_Icc_self)
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (by norm_num)
      hF_cont hF_deriv hF'_ii
    have hF1 : F 1 = 0 := by
      simp [F, singularJacobiWeight_apply, Real.zero_rpow hα.ne']
    have hFm1 : F (-1) = 0 := by
      simp [F, singularJacobiWeight_apply, Real.zero_rpow hα.ne']
    rw [hF1, hFm1, sub_zero, intervalIntegral.integral_of_le (by norm_num),
      MeasureTheory.integral_Ioc_eq_integral_Ioo] at hftc
    have hsplit : ∫ y in Ioo (-1 : ℝ) 1, F' y =
        (∫ y in Ioo (-1 : ℝ) 1, (Polynomial.derivative Q).eval y * singularJacobiWeight k α t y) -
          (∫ y in Ioo (-1 : ℝ) 1, Q.eval y * singularJacobiPotDeriv k α t y *
            singularJacobiWeight k α t y) := by
      refine MeasureTheory.integral_sub ?_ (hint_vDeriv Q)
      exact (((Polynomial.derivative Q).continuous.continuousOn.mul
        (continuousOn_singularJacobiWeight_regular hk hα t)).integrableOn_Icc).mono_set
        Ioo_subset_Icc_self
    linarith

/-- On the regular domain `1 < |k|`, `0 < α`, the family `t ↦ g(y) * singularJacobiWeight k α t y`
is differentiable in `t` under the integral sign for any continuous `g` on `[-1, 1]`. -/
theorem hasDerivAt_integral_singularJacobi_mul {k α : ℝ} (hk : 1 < |k|) (hα : 0 < α)
    {g : ℝ → ℝ} (hg : ContinuousOn g (Icc (-1 : ℝ) 1)) (t₀ : ℝ) :
    HasDerivAt (fun t ↦ ∫ y in Icc (-1 : ℝ) 1, g y * singularJacobiWeight k α t y)
      (∫ y in Icc (-1 : ℝ) 1,
        g y * (-(1 / (y ^ 2 - k ^ 2)) * singularJacobiWeight k α t₀ y)) t₀ := by
  have hk_gt : (1 : ℝ) < k ^ 2 := by
    have habs : (1 : ℝ) < |k| ^ 2 := by nlinarith
    simpa [sq_abs] using habs
  have hden_pos : 0 < k ^ 2 - 1 := sub_pos.mpr hk_gt
  obtain ⟨M, hM⟩ := isCompact_Icc.bddAbove_image (hg.norm)
  let M' : ℝ := max M 0
  have hMg : ∀ y ∈ Icc (-1 : ℝ) 1, |g y| ≤ M' := fun y hy ↦ by
    have hmem : ‖g y‖ ∈ norm ∘ g '' Icc (-1 : ℝ) 1 := ⟨y, hy, rfl⟩
    exact le_trans (hM hmem) (le_max_left M 0)
  let B : ℝ := M' * ((k ^ 2 - 1)⁻¹ * Real.exp ((|t₀| + 1) / (k ^ 2 - 1)))
  have hF_meas : ∀ᶠ t in 𝓝 t₀,
      AEStronglyMeasurable (fun y ↦ g y * singularJacobiWeight k α t y)
        (volume.restrict (Icc (-1 : ℝ) 1)) :=
    Filter.Eventually.of_forall fun t ↦
      (hg.mul (continuousOn_singularJacobiWeight_regular hk hα t)).aestronglyMeasurable
        measurableSet_Icc
  have hF_int :
      Integrable (fun y ↦ g y * singularJacobiWeight k α t₀ y)
        (volume.restrict (Icc (-1 : ℝ) 1)) :=
    (hg.mul (continuousOn_singularJacobiWeight_regular hk hα t₀)).integrableOn_Icc
  have hF'_meas :
      AEStronglyMeasurable
        (fun y ↦ g y * (-(1 / (y ^ 2 - k ^ 2)) * singularJacobiWeight k α t₀ y))
        (volume.restrict (Icc (-1 : ℝ) 1)) := by
    have hden_cont : ContinuousOn (fun y : ℝ ↦ -(1 / (y ^ 2 - k ^ 2))) (Icc (-1 : ℝ) 1) :=
      (continuousOn_const.div ((continuousOn_id.pow 2).sub continuousOn_const) fun y hy ↦ by
        obtain ⟨hkz, _⟩ := singularJacobiWeight_eq_exp_sub k α t₀ hk hy
        intro h0
        have h0' : y ^ 2 - k ^ 2 = 0 := h0
        linarith).neg
    exact (hg.mul (hden_cont.mul
      (continuousOn_singularJacobiWeight_regular hk hα t₀))).aestronglyMeasurable
      measurableSet_Icc
  have h_bound : ∀ᵐ y ∂(volume.restrict (Icc (-1 : ℝ) 1)), ∀ t ∈ Metric.ball t₀ 1,
      ‖g y * (-(1 / (y ^ 2 - k ^ 2)) * singularJacobiWeight k α t y)‖ ≤ B := by
    filter_upwards [ae_restrict_mem measurableSet_Icc] with y hy t ht
    obtain ⟨hkz, _⟩ := singularJacobiWeight_eq_exp_sub k α t hk hy
    have hkz_ge : k ^ 2 - 1 ≤ k ^ 2 - y ^ 2 := by nlinarith [hy.1, hy.2]
    have hinv_le : |-(1 / (y ^ 2 - k ^ 2))| ≤ (k ^ 2 - 1)⁻¹ := by
      have heq : -(1 / (y ^ 2 - k ^ 2)) = (k ^ 2 - y ^ 2)⁻¹ := by
        have hneg : y ^ 2 - k ^ 2 = -(k ^ 2 - y ^ 2) := by ring
        rw [hneg, div_neg, neg_neg, one_div]
      rw [heq, abs_of_pos (inv_pos.mpr hkz)]
      exact inv_anti₀ hden_pos hkz_ge
    have ht_abs : |t| ≤ |t₀| + 1 := by
      have hd : |t - t₀| < 1 := by simpa [Metric.mem_ball, Real.dist_eq] using ht
      have htri := abs_sub_abs_le_abs_sub t t₀
      linarith
    have hw_le : singularJacobiWeight k α t y ≤ Real.exp ((|t₀| + 1) / (k ^ 2 - 1)) :=
      (singularJacobiWeight_le_regular hk hα.le t hy).trans
        (Real.exp_le_exp.mpr (div_le_div_of_nonneg_right ht_abs hden_pos.le))
    have hw_nn : 0 ≤ singularJacobiWeight k α t y := singularJacobiWeight_nonneg k α t hy
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg hw_nn]
    calc
      |g y| * (|-(1 / (y ^ 2 - k ^ 2))| * singularJacobiWeight k α t y)
          ≤ M' * ((k ^ 2 - 1)⁻¹ * Real.exp ((|t₀| + 1) / (k ^ 2 - 1))) := by
        refine mul_le_mul (hMg y hy)
          (mul_le_mul hinv_le hw_le hw_nn (by positivity)) (by positivity) (le_max_right M 0)
      _ = B := rfl
  have hB_int : Integrable (fun _ : ℝ ↦ B) (volume.restrict (Icc (-1 : ℝ) 1)) :=
    integrable_const B
  have h_diff : ∀ᵐ y ∂(volume.restrict (Icc (-1 : ℝ) 1)), ∀ t ∈ Metric.ball t₀ 1,
      HasDerivAt (fun s ↦ g y * singularJacobiWeight k α s y)
        (g y * (-(1 / (y ^ 2 - k ^ 2)) * singularJacobiWeight k α t y)) t := by
    filter_upwards [ae_restrict_mem measurableSet_Icc] with y hy t _
    obtain ⟨_, _⟩ := singularJacobiWeight_eq_exp_sub k α t hk hy
    have hd_arg : HasDerivAt (fun s : ℝ ↦ -(s / (y ^ 2 - k ^ 2)))
        (-(1 / (y ^ 2 - k ^ 2))) t := by
      have h : HasDerivAt (fun s : ℝ ↦ -(s / (y ^ 2 - k ^ 2)))
          (-((1 : ℝ) / (y ^ 2 - k ^ 2))) t :=
        ((hasDerivAt_id t).div_const (y ^ 2 - k ^ 2)).neg
      simpa using h
    have hd_exp : HasDerivAt (fun s : ℝ ↦ Real.exp (-(s / (y ^ 2 - k ^ 2))))
        (-(1 / (y ^ 2 - k ^ 2)) * Real.exp (-(t / (y ^ 2 - k ^ 2)))) t := by
      simpa [Function.comp_def, mul_comm] using (Real.hasDerivAt_exp _).comp t hd_arg
    have hd_w : HasDerivAt (fun s ↦ singularJacobiWeight k α s y)
        (-(1 / (y ^ 2 - k ^ 2)) * singularJacobiWeight k α t y) t := by
      have h : HasDerivAt (fun s : ℝ ↦ (1 - y ^ 2) ^ α * Real.exp (-(s / (y ^ 2 - k ^ 2))))
          ((1 - y ^ 2) ^ α *
            (-(1 / (y ^ 2 - k ^ 2)) * Real.exp (-(t / (y ^ 2 - k ^ 2))))) t :=
        hd_exp.const_mul ((1 - y ^ 2) ^ α)
      have heq : (1 - y ^ 2) ^ α * (-(1 / (y ^ 2 - k ^ 2)) * Real.exp (-(t / (y ^ 2 - k ^ 2)))) =
          -(1 / (y ^ 2 - k ^ 2)) * singularJacobiWeight k α t y := by
        simp only [singularJacobiWeight_apply]
        ring
      have hfun : (fun s : ℝ ↦ singularJacobiWeight k α s y) =
          fun s ↦ (1 - y ^ 2) ^ α * Real.exp (-(s / (y ^ 2 - k ^ 2))) := by
        ext s
        exact singularJacobiWeight_apply k α s y
      rw [hfun]
      rwa [heq] at h
    exact hd_w.const_mul (g y)
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (Metric.ball_mem_nhds t₀ one_pos)
    hF_meas hF_int hF'_meas h_bound hB_int h_diff).2

/-- Parameter-differentiability hypotheses `HasWeightParamDeriv` for `singularJacobiWeight` on
`(-1, 1)` for all `1 < |k|`, `0 < α`, and `t₀ : ℝ`. -/
theorem hasWeightParamDeriv_singularJacobi {k α : ℝ} (hk : 1 < |k|) (hα : 0 < α) (t₀ : ℝ) :
    Polynomial.HasWeightParamDeriv (Ioo (-1 : ℝ) 1)
      (fun t z ↦ singularJacobiWeight k α t z)
      (fun z ↦ -(1 / (z ^ 2 - k ^ 2)) * singularJacobiWeight k α t₀ z) t₀ := by
  refine
    { integrable_moments := Filter.Eventually.of_forall fun t m ↦
        (integrableOn_pow_mul_singularJacobi_regular hk hα t m).mono_set Ioo_subset_Icc_self
      pos_sq := Filter.Eventually.of_forall fun t Q hQ ↦ by
        rw [← setIntegral_Icc_eq_Ioo]
        exact integral_polySq_pos_singularJacobi_regular hk hα t hQ
      integrable_deriv_moments := fun m ↦ by
        have hden : ContinuousOn (fun y : ℝ ↦ y ^ m * -(1 / (y ^ 2 - k ^ 2))) (Icc (-1 : ℝ) 1) :=
          (continuousOn_id.pow m).mul
            ((continuousOn_const.div ((continuousOn_id.pow 2).sub continuousOn_const) fun y hy ↦ by
              obtain ⟨hkz, _⟩ := singularJacobiWeight_eq_exp_sub k α t₀ hk hy
              intro h0
              have h0' : y ^ 2 - k ^ 2 = 0 := h0
              linarith).neg)
        have hcont :
            ContinuousOn
              (fun y : ℝ ↦ y ^ m * -(1 / (y ^ 2 - k ^ 2)) * singularJacobiWeight k α t₀ y)
              (Icc (-1 : ℝ) 1) :=
          hden.mul (continuousOn_singularJacobiWeight_regular hk hα t₀)
        refine (hcont.integrableOn_Icc.mono_set Ioo_subset_Icc_self).congr_fun
          (fun y _ ↦ ?_) measurableSet_Ioo
        ring
      hasDerivAt_moment := fun m ↦ by
        have hraw := hasDerivAt_integral_singularJacobi_mul hk hα
          (continuousOn_id.pow m) t₀
        simpa [setIntegral_Icc_eq_Ioo, mul_assoc] using hraw }

end Papers.arxiv_2103_07816

end

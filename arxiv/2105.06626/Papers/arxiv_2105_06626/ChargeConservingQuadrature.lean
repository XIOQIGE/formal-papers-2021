module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jhih-Hong Lyu, Chiun-Chang Lee, Tai-Chia
   Lin, "Near- and far-field expansions for stationary solutions of Poisson--Nernst--Planck
   equations", arXiv:2105.06626, https://arxiv.org/abs/2105.06626, DOI:
   https://doi.org/10.1002/mma.7453. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Quadrature Integrals for Charge-Conserving Poisson--Boltzmann Solutions

This module develops the elliptic-type quadrature integrals `pbWeight`, `pbI0`, `pbIMinus`,
`pbIPlus`, and the nonlocal parameter ratio `pbRatio` governing the first-integral reduction of
the one-dimensional charge-conserving Poisson--Boltzmann boundary-value problem `(1.20)–(1.21)`,
proving strict monotonicity, joint continuity, endpoint asymptotics, and global existence and
uniqueness of the quadrature parameters `(k, U) ∈ (0, 1)²` for `0 < μ < λ`.

## Main declarations

* `Papers.arxiv_2105_06626.pbWeight`, `Papers.arxiv_2105_06626.pbI0`,
  `Papers.arxiv_2105_06626.pbIMinus`, `Papers.arxiv_2105_06626.pbIPlus`,
  `Papers.arxiv_2105_06626.pbRatio`: quadrature weight, period integrals, and ratio map.
* `Papers.arxiv_2105_06626.pbIPlus_sub_mul_pbIMinus`: algebraic antiderivative identity for
  `I₊(k, U) - k I₋(k, U)`.
* `Papers.arxiv_2105_06626.strictMonoOn_pbRatio_left`,
  `Papers.arxiv_2105_06626.strictAntiOn_pbRatio_right`,
  `Papers.arxiv_2105_06626.continuousOn_pbRatio`,
  `Papers.arxiv_2105_06626.tendsto_pbRatio_zero_right`,
  `Papers.arxiv_2105_06626.tendsto_pbRatio_one_left`: monotonicity, continuity, and boundary
  limits.
* `Papers.arxiv_2105_06626.pbParams_unique`, `Papers.arxiv_2105_06626.exists_pbParams`,
  `Papers.arxiv_2105_06626.existsUnique_pbParams`: existence and uniqueness of `(k, U) ∈ (0, 1)²`.

## Source correspondence

* Quadrature parameter system underlying existence and uniqueness in `` for
  equations `(1.20)`, `(1.21)`, and `(4.11)` in
  `Near_and_far_field_expansions_for_stationary_solutions_of_Poisson_Nernst_Planck_equations.tex`
  (`arXiv:2105.06626`).

## Formalization Notes

None.
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped intervalIntegral

namespace Papers.arxiv_2105_06626

/-! ### Quadrature reduction, monotonicity, limits, and parameter existence/uniqueness -/

/-- Quadrature weight `(2 / ((1 - u^2)(1 - k + k u^2)))^{1/2}` arising from the first
integral `(4.11)` under the substitution `u = (1 - exp v)^{1/2}`. -/
noncomputable def pbWeight (k u : ℝ) : ℝ :=
  Real.sqrt 2 / Real.sqrt ((1 - u ^ 2) * (1 - k + k * u ^ 2))

theorem pbWeight_def (k u : ℝ) :
    pbWeight k u = Real.sqrt 2 / Real.sqrt ((1 - u ^ 2) * (1 - k + k * u ^ 2)) := rfl

/-- Quadrature period integral `I₀(k, U) = ∫₀ᵁ pbWeight k u du`. -/
noncomputable def pbI0 (k U : ℝ) : ℝ := ∫ u in (0 : ℝ)..U, pbWeight k u

theorem pbI0_def (k U : ℝ) : pbI0 k U = ∫ u in (0 : ℝ)..U, pbWeight k u := rfl

@[simp] theorem pbI0_zero (k : ℝ) : pbI0 k 0 = 0 := by simp [pbI0_def]

/-- Quadrature integral `I₋(k, U) = ∫₀ᵁ (1 - u^2) pbWeight k u du`. -/
noncomputable def pbIMinus (k U : ℝ) : ℝ := ∫ u in (0 : ℝ)..U, (1 - u ^ 2) * pbWeight k u

theorem pbIMinus_def (k U : ℝ) :
    pbIMinus k U = ∫ u in (0 : ℝ)..U, (1 - u ^ 2) * pbWeight k u := rfl

@[simp] theorem pbIMinus_zero (k : ℝ) : pbIMinus k 0 = 0 := by simp [pbIMinus_def]

/-- Quadrature integral `I₊(k, U) = ∫₀ᵁ (1 - u^2)⁻¹ pbWeight k u du`. -/
noncomputable def pbIPlus (k U : ℝ) : ℝ := ∫ u in (0 : ℝ)..U, (1 - u ^ 2)⁻¹ * pbWeight k u

theorem pbIPlus_def (k U : ℝ) :
    pbIPlus k U = ∫ u in (0 : ℝ)..U, (1 - u ^ 2)⁻¹ * pbWeight k u := rfl

@[simp] theorem pbIPlus_zero (k : ℝ) : pbIPlus k 0 = 0 := by simp [pbIPlus_def]

/-- Nonlocal parameter ratio `R(k, U) = k I₋(k, U) / I₊(k, U)` equal to `μ / λ`. -/
noncomputable def pbRatio (k U : ℝ) : ℝ := k * pbIMinus k U / pbIPlus k U

theorem pbRatio_def (k U : ℝ) : pbRatio k U = k * pbIMinus k U / pbIPlus k U := rfl

@[simp] theorem pbRatio_zero (k : ℝ) : pbRatio k 0 = 0 := by simp [pbRatio_def]

private lemma pb_one_sub_sq_pos {u : ℝ} (hu : u ∈ Ioo (-1 : ℝ) 1) : 0 < 1 - u ^ 2 := by
  nlinarith [hu.1, hu.2]

private lemma pb_poly_bounds {k u : ℝ} (hk : k ∈ Ioo (0 : ℝ) 1) (hu : u ∈ Ioo (-1 : ℝ) 1) :
    1 - k ≤ 1 - k + k * u ^ 2 ∧ 1 - k + k * u ^ 2 ≤ 1 := by
  have hu2_lt : u ^ 2 < 1 := by nlinarith [hu.1, hu.2]
  constructor <;> nlinarith [hk.1, hk.2, sq_nonneg u]

private lemma pb_poly_pos {k u : ℝ} (hk : k ∈ Ioo (0 : ℝ) 1) (hu : u ∈ Ioo (-1 : ℝ) 1) :
    0 < 1 - k + k * u ^ 2 :=
  (sub_pos.mpr hk.2).trans_le (pb_poly_bounds hk hu).1

/-- For `k ∈ (0, 1)` and `u ∈ (-1, 1)`, `pbWeight k u` is strictly positive. -/
theorem pbWeight_pos {k u : ℝ} (hk : k ∈ Ioo (0 : ℝ) 1) (hu : u ∈ Ioo (-1 : ℝ) 1) :
    0 < pbWeight k u := by
  rw [pbWeight_def]
  exact div_pos (Real.sqrt_pos.mpr two_pos)
    (Real.sqrt_pos.mpr (mul_pos (pb_one_sub_sq_pos hu) (pb_poly_pos hk hu)))

/-- For `k ∈ (0, 1)`, `pbWeight k` is continuous on `(-1, 1)`. -/
theorem continuousOn_pbWeight {k : ℝ} (hk : k ∈ Ioo (0 : ℝ) 1) :
    ContinuousOn (pbWeight k) (Ioo (-1) 1) := by
  have hc : ContinuousOn (fun u ↦ (1 - u ^ 2) * (1 - k + k * u ^ 2)) (Ioo (-1) 1) :=
    ((continuousOn_const.sub (continuousOn_pow 2)).mul
      (continuousOn_const.add (continuousOn_const.mul (continuousOn_pow 2))))
  refine ContinuousOn.div continuousOn_const hc.sqrt fun u hu ↦ ?_
  exact (Real.sqrt_pos.mpr (mul_pos (pb_one_sub_sq_pos hu) (pb_poly_pos hk hu))).ne'

private lemma Icc_subset_Ioo_neg_one_one {U : ℝ} (_hU0 : 0 ≤ U) (hU1 : U < 1) :
    Icc (0 : ℝ) U ⊆ Ioo (-1) 1 := fun _ hu ↦ ⟨by linarith [hu.1], hu.2.trans_lt hU1⟩

/-- Continuity of `pbWeight k` on `[0, U]` for `k ∈ (0, 1)` and `0 ≤ U < 1`. -/
theorem continuousOn_pbWeight_Icc {k U : ℝ} (hk : k ∈ Ioo (0 : ℝ) 1)
    (hU0 : 0 ≤ U) (hU1 : U < 1) : ContinuousOn (pbWeight k) (Icc 0 U) :=
  (continuousOn_pbWeight hk).mono (Icc_subset_Ioo_neg_one_one hU0 hU1)

/-- Continuity of `(1 - u^2) pbWeight k u` on `[0, U]`. -/
theorem continuousOn_pbMinus_integrand {k U : ℝ} (hk : k ∈ Ioo (0 : ℝ) 1)
    (hU0 : 0 ≤ U) (hU1 : U < 1) :
    ContinuousOn (fun u ↦ (1 - u ^ 2) * pbWeight k u) (Icc 0 U) :=
  (continuousOn_const.sub (continuousOn_pow 2)).mul (continuousOn_pbWeight_Icc hk hU0 hU1)

/-- Continuity of `(1 - u^2)⁻¹ pbWeight k u` on `[0, U]`. -/
theorem continuousOn_pbPlus_integrand {k U : ℝ} (hk : k ∈ Ioo (0 : ℝ) 1)
    (hU0 : 0 ≤ U) (hU1 : U < 1) :
    ContinuousOn (fun u ↦ (1 - u ^ 2)⁻¹ * pbWeight k u) (Icc 0 U) :=
  ((continuousOn_const.sub (continuousOn_pow 2)).inv₀ fun _ hu ↦
    (pb_one_sub_sq_pos (Icc_subset_Ioo_neg_one_one hU0 hU1 hu)).ne').mul
      (continuousOn_pbWeight_Icc hk hU0 hU1)

private lemma integral_mul_pbWeight_pos {k U : ℝ} (hk : k ∈ Ioo (0 : ℝ) 1)
    (hU : U ∈ Ioo (0 : ℝ) 1) {ϕ : ℝ → ℝ} (hϕ_cont : ContinuousOn ϕ (Icc 0 U))
    (hϕ_pos : ∀ u ∈ Icc 0 U, 0 < ϕ u) :
    0 < ∫ u in (0 : ℝ)..U, ϕ u * pbWeight k u :=
  intervalIntegral.integral_pos hU.1 (hϕ_cont.mul (continuousOn_pbWeight_Icc hk hU.1.le hU.2))
    (fun u hu ↦ mul_nonneg (hϕ_pos u (Ioc_subset_Icc_self hu)).le
      (pbWeight_pos hk (Icc_subset_Ioo_neg_one_one hU.1.le hU.2 (Ioc_subset_Icc_self hu))).le)
    ⟨0, left_mem_Icc.mpr hU.1.le,
      mul_pos (hϕ_pos 0 (left_mem_Icc.mpr hU.1.le)) (pbWeight_pos hk ⟨by norm_num, by norm_num⟩)⟩

/-- For `k, U ∈ (0, 1)`, `pbI0 k U > 0`. -/
theorem pbI0_pos {k U : ℝ} (hk : k ∈ Ioo (0 : ℝ) 1) (hU : U ∈ Ioo (0 : ℝ) 1) :
    0 < pbI0 k U := by
  simpa [pbI0_def] using integral_mul_pbWeight_pos hk hU (ϕ := fun _ ↦ (1 : ℝ))
    continuousOn_const fun _ _ ↦ zero_lt_one

/-- For `k, U ∈ (0, 1)`, `pbIMinus k U > 0`. -/
theorem pbIMinus_pos {k U : ℝ} (hk : k ∈ Ioo (0 : ℝ) 1) (hU : U ∈ Ioo (0 : ℝ) 1) :
    0 < pbIMinus k U :=
  integral_mul_pbWeight_pos hk hU (continuousOn_const.sub (continuousOn_pow 2))
    fun _ hu ↦ pb_one_sub_sq_pos (Icc_subset_Ioo_neg_one_one hU.1.le hU.2 hu)

/-- For `k, U ∈ (0, 1)`, `pbIPlus k U > 0`. -/
theorem pbIPlus_pos {k U : ℝ} (hk : k ∈ Ioo (0 : ℝ) 1) (hU : U ∈ Ioo (0 : ℝ) 1) :
    0 < pbIPlus k U :=
  integral_mul_pbWeight_pos hk hU
    ((continuousOn_const.sub (continuousOn_pow 2)).inv₀ fun _ hu ↦
      (pb_one_sub_sq_pos (Icc_subset_Ioo_neg_one_one hU.1.le hU.2 hu)).ne')
    fun _ hu ↦ inv_pos.mpr (pb_one_sub_sq_pos (Icc_subset_Ioo_neg_one_one hU.1.le hU.2 hu))

/-- Derivative of the algebraic quadrature antiderivative on `(-1, 1)`. -/
theorem hasDerivAt_pbAux {k u : ℝ} (hk : k ∈ Ioo (0 : ℝ) 1) (hu : u ∈ Ioo (-1 : ℝ) 1) :
    HasDerivAt
      (fun x ↦ Real.sqrt 2 * x * Real.sqrt (1 - k + k * x ^ 2) / Real.sqrt (1 - x ^ 2))
      (((1 - u ^ 2)⁻¹ - k * (1 - u ^ 2)) * pbWeight k u) u := by
  have hQ_pos := pb_one_sub_sq_pos hu
  have hP_pos := pb_poly_pos hk hu
  have hsQ_pos := Real.sqrt_pos.mpr hQ_pos
  have hsP_pos := Real.sqrt_pos.mpr hP_pos
  have hP : HasDerivAt (fun x ↦ 1 - k + k * x ^ 2) (2 * k * u) u := by
    convert ((hasDerivAt_pow 2 u).const_mul k).const_add (1 - k) using 1; ring
  have hQ : HasDerivAt (fun x ↦ 1 - x ^ 2) (-2 * u) u := by
    convert (hasDerivAt_const u (1 : ℝ)).fun_sub (hasDerivAt_pow 2 u) using 1; ring
  have hsP : HasDerivAt (fun x ↦ Real.sqrt (1 - k + k * x ^ 2))
      (k * u / Real.sqrt (1 - k + k * u ^ 2)) u := by
    convert HasDerivAt.sqrt hP hP_pos.ne' using 1; ring
  have hsQ : HasDerivAt (fun x ↦ Real.sqrt (1 - x ^ 2)) (-u / Real.sqrt (1 - u ^ 2)) u := by
    convert HasDerivAt.sqrt hQ hQ_pos.ne' using 1; ring
  have hlin : HasDerivAt (fun x : ℝ ↦ Real.sqrt 2 * x) (Real.sqrt 2) u := by
    simpa using (hasDerivAt_id' u).const_mul (Real.sqrt 2)
  convert (hlin.fun_mul hsP).fun_div hsQ hsQ_pos.ne' using 1
  rw [pbWeight_def, Real.sqrt_mul hQ_pos.le]
  have hsqQ : Real.sqrt (1 - u ^ 2) ^ 2 = 1 - u ^ 2 := Real.sq_sqrt hQ_pos.le
  have hsqP : Real.sqrt (1 - k + k * u ^ 2) ^ 2 = 1 - k + k * u ^ 2 := Real.sq_sqrt hP_pos.le
  field_simp [hsQ_pos.ne', hsP_pos.ne', hQ_pos.ne']
  simp only [mul_comm (u ^ 2) k, hsqP, hsqQ]; ring

/-- Identity `I₊(k, U) - k I₋(k, U) = √2 U (1 - k + k U^2)^{1/2} / (1 - U^2)^{1/2}`. -/
theorem pbIPlus_sub_mul_pbIMinus {k U : ℝ} (hk : k ∈ Ioo (0 : ℝ) 1) (hU : U ∈ Ioo (0 : ℝ) 1) :
    pbIPlus k U - k * pbIMinus k U =
      Real.sqrt 2 * U * Real.sqrt (1 - k + k * U ^ 2) / Real.sqrt (1 - U ^ 2) := by
  have hi1 : IntervalIntegrable (fun u ↦ (1 - u ^ 2)⁻¹ * pbWeight k u) volume 0 U :=
    (continuousOn_pbPlus_integrand hk hU.1.le hU.2).intervalIntegrable_of_Icc hU.1.le
  have hi2 : IntervalIntegrable (fun u ↦ (1 - u ^ 2) * pbWeight k u) volume 0 U :=
    (continuousOn_pbMinus_integrand hk hU.1.le hU.2).intervalIntegrable_of_Icc hU.1.le
  rw [pbIPlus_def, pbIMinus_def, ← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_sub hi1 (hi2.const_mul k)]
  have heq : ∫ u in (0 : ℝ)..U, ((1 - u ^ 2)⁻¹ * pbWeight k u - k * ((1 - u ^ 2) * pbWeight k u)) =
      ∫ u in (0 : ℝ)..U, ((1 - u ^ 2)⁻¹ - k * (1 - u ^ 2)) * pbWeight k u :=
    intervalIntegral.integral_congr fun _ _ ↦ by ring
  rw [heq]
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := U)
    (fun u hu ↦ by
      rw [uIcc_of_le hU.1.le] at hu
      exact hasDerivAt_pbAux hk (Icc_subset_Ioo_neg_one_one hU.1.le hU.2 hu))
    ((((continuousOn_const.sub (continuousOn_pow 2)).inv₀ fun u hu ↦
      (pb_one_sub_sq_pos (Icc_subset_Ioo_neg_one_one hU.1.le hU.2 hu)).ne').sub
      (continuousOn_const.mul (continuousOn_const.sub (continuousOn_pow 2)))).mul
      (continuousOn_pbWeight_Icc hk hU.1.le hU.2) |>.intervalIntegrable_of_Icc hU.1.le)
  simpa using hftc

private lemma integral_cov_pos {U : ℝ} (hU : 0 < U) {f₁ f₂ g : ℝ → ℝ}
    (hf₁ : ContinuousOn f₁ (Icc 0 U)) (hf₂ : ContinuousOn f₂ (Icc 0 U))
    (hg : ContinuousOn g (Icc 0 U))
    (hmono : ∀ x ∈ Icc 0 U, ∀ y ∈ Icc 0 U, x < y → f₁ x * f₂ y < f₁ y * f₂ x)
    (hg_anti : ∀ x ∈ Icc 0 U, ∀ y ∈ Icc 0 U, x < y → g y < g x) :
    (∫ u in (0 : ℝ)..U, f₁ u * g u) * (∫ u in (0 : ℝ)..U, f₂ u) <
      (∫ u in (0 : ℝ)..U, f₁ u) * (∫ u in (0 : ℝ)..U, f₂ u * g u) := by
  let I₁ := ∫ u in (0 : ℝ)..U, f₁ u; let I₂ := ∫ u in (0 : ℝ)..U, f₂ u
  let J₁ := ∫ u in (0 : ℝ)..U, f₁ u * g u; let J₂ := ∫ u in (0 : ℝ)..U, f₂ u * g u
  have hi_f1 : IntervalIntegrable f₁ volume 0 U := hf₁.intervalIntegrable_of_Icc hU.le
  have hi_f2 : IntervalIntegrable f₂ volume 0 U := hf₂.intervalIntegrable_of_Icc hU.le
  have hi_fg1 : IntervalIntegrable (fun u ↦ f₁ u * g u) volume 0 U :=
    (hf₁.mul hg).intervalIntegrable_of_Icc hU.le
  have hi_fg2 : IntervalIntegrable (fun u ↦ f₂ u * g u) volume 0 U :=
    (hf₂.mul hg).intervalIntegrable_of_Icc hU.le
  let φ : ℝ → ℝ := fun x ↦ I₁ * (f₂ x * g x) - J₁ * f₂ x - I₂ * (f₁ x * g x) + J₂ * f₁ x
  have hH_nn : ∀ x ∈ Icc 0 U, ∀ y ∈ Icc 0 U, 0 ≤ (f₁ y * f₂ x - f₁ x * f₂ y) * (g x - g y) :=
    fun x hx y hy ↦ by
      rcases lt_trichotomy x y with hxy | rfl | hyx
      · exact mul_nonneg (sub_pos.mpr (hmono x hx y hy hxy)).le
          (sub_pos.mpr (hg_anti x hx y hy hxy)).le
      · simp
      · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr (hmono y hy x hx hyx).le)
          (sub_nonpos.mpr (hg_anti y hy x hx hyx).le)
  have hφ_eq : ∀ x : ℝ,
      φ x = ∫ y in (0 : ℝ)..U, (f₁ y * f₂ x - f₁ x * f₂ y) * (g x - g y) := fun x ↦ by
    have hexp : (fun y ↦ (f₁ y * f₂ x - f₁ x * f₂ y) * (g x - g y)) =
        fun y ↦ f₁ y * (f₂ x * g x) - (f₁ y * g y) * f₂ x - f₂ y * (f₁ x * g x) +
          (f₂ y * g y) * f₁ x := by ext y; ring
    rw [hexp, intervalIntegral.integral_add
      (((hi_f1.mul_const _).sub (hi_fg1.mul_const _)).sub (hi_f2.mul_const _))
      (hi_fg2.mul_const _),
      intervalIntegral.integral_sub ((hi_f1.mul_const _).sub (hi_fg1.mul_const _))
        (hi_f2.mul_const _),
      intervalIntegral.integral_sub (hi_f1.mul_const _) (hi_fg1.mul_const _),
      intervalIntegral.integral_mul_const, intervalIntegral.integral_mul_const,
      intervalIntegral.integral_mul_const, intervalIntegral.integral_mul_const]
  have hφ_pos0 : 0 < φ 0 := by
    rw [hφ_eq 0]
    exact intervalIntegral.integral_pos hU
      (((hf₁.mul_const _).sub (continuousOn_const.mul hf₂)).mul (continuousOn_const.sub hg))
      (fun y hy ↦ hH_nn 0 (left_mem_Icc.mpr hU.le) y (Ioc_subset_Icc_self hy))
      ⟨U, right_mem_Icc.mpr hU.le, mul_pos
        (sub_pos.mpr (hmono 0 (left_mem_Icc.mpr hU.le) U (right_mem_Icc.mpr hU.le) hU))
        (sub_pos.mpr (hg_anti 0 (left_mem_Icc.mpr hU.le) U (right_mem_Icc.mpr hU.le) hU))⟩
  have hφ_int_pos : 0 < ∫ x in (0 : ℝ)..U, φ x :=
    intervalIntegral.integral_pos hU
      ((((continuousOn_const.mul (hf₂.mul hg)).sub (continuousOn_const.mul hf₂)).sub
        (continuousOn_const.mul (hf₁.mul hg))).add (continuousOn_const.mul hf₁))
      (fun x hx ↦ by
        rw [hφ_eq x]
        exact intervalIntegral.integral_nonneg hU.le fun y hy ↦
          hH_nn x (Ioc_subset_Icc_self hx) y hy)
      ⟨0, left_mem_Icc.mpr hU.le, hφ_pos0⟩
  have hφ_int_eq : ∫ x in (0 : ℝ)..U, φ x = 2 * (I₁ * J₂ - J₁ * I₂) := by
    dsimp only [φ]
    rw [intervalIntegral.integral_add
      (((hi_fg2.const_mul _).sub (hi_f2.const_mul _)).sub (hi_fg1.const_mul _)) (hi_f1.const_mul _),
      intervalIntegral.integral_sub ((hi_fg2.const_mul _).sub (hi_f2.const_mul _))
        (hi_fg1.const_mul _),
      intervalIntegral.integral_sub (hi_fg2.const_mul _) (hi_f2.const_mul _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
    dsimp only [I₁, I₂, J₁, J₂]; ring
  rw [hφ_int_eq] at hφ_int_pos; linarith

/-- For fixed `U ∈ (0, 1)`, `k ↦ pbRatio k U` is strictly increasing on `(0, 1)`. -/
theorem strictMonoOn_pbRatio_left {U : ℝ} (hU : U ∈ Ioo (0 : ℝ) 1) :
    StrictMonoOn (fun k ↦ pbRatio k U) (Ioo 0 1) := by
  intro k₁ hk₁ k₂ hk₂ hk₁₂
  let f₁ : ℝ → ℝ := fun u ↦ (1 - u ^ 2)⁻¹ * pbWeight k₁ u
  let f₂ : ℝ → ℝ := fun u ↦ (1 - u ^ 2)⁻¹ * pbWeight k₂ u
  let g : ℝ → ℝ := fun u ↦ (1 - u ^ 2) ^ 2
  have hcov : (∫ u in (0 : ℝ)..U, f₁ u * g u) * (∫ u in (0 : ℝ)..U, f₂ u) <
      (∫ u in (0 : ℝ)..U, f₁ u) * (∫ u in (0 : ℝ)..U, f₂ u * g u) := by
    refine integral_cov_pos hU.1 (continuousOn_pbPlus_integrand hk₁ hU.1.le hU.2)
      (continuousOn_pbPlus_integrand hk₂ hU.1.le hU.2)
      ((continuousOn_const.sub (continuousOn_pow 2)).pow 2) ?_ ?_
    · intro x hx y hy hxy
      have hQx := pb_one_sub_sq_pos (Icc_subset_Ioo_neg_one_one hU.1.le hU.2 hx)
      have hQy := pb_one_sub_sq_pos (Icc_subset_Ioo_neg_one_one hU.1.le hU.2 hy)
      have hPx1 := pb_poly_pos hk₁ (Icc_subset_Ioo_neg_one_one hU.1.le hU.2 hx)
      have hPy1 := pb_poly_pos hk₁ (Icc_subset_Ioo_neg_one_one hU.1.le hU.2 hy)
      have hPx2 := pb_poly_pos hk₂ (Icc_subset_Ioo_neg_one_one hU.1.le hU.2 hx)
      have hPy2 := pb_poly_pos hk₂ (Icc_subset_Ioo_neg_one_one hU.1.le hU.2 hy)
      have hxy2 : x ^ 2 < y ^ 2 := sq_lt_sq' (by linarith [hx.1, hy.1]) hxy
      have hrad : Real.sqrt ((1 - y ^ 2) * (1 - k₁ + k₁ * y ^ 2)) *
            Real.sqrt ((1 - x ^ 2) * (1 - k₂ + k₂ * x ^ 2)) <
          Real.sqrt ((1 - x ^ 2) * (1 - k₁ + k₁ * x ^ 2)) *
            Real.sqrt ((1 - y ^ 2) * (1 - k₂ + k₂ * y ^ 2)) := by
        rw [← Real.sqrt_mul (mul_pos hQy hPy1).le, ← Real.sqrt_mul (mul_pos hQx hPx1).le]
        refine Real.sqrt_lt_sqrt (mul_pos (mul_pos hQy hPy1) (mul_pos hQx hPx2)).le ?_
        have hpoly : (1 - k₁ + k₁ * y ^ 2) * (1 - k₂ + k₂ * x ^ 2) <
            (1 - k₁ + k₁ * x ^ 2) * (1 - k₂ + k₂ * y ^ 2) := by nlinarith
        nlinarith [mul_pos hQx hQy]
      have hw : pbWeight k₁ x * pbWeight k₂ y < pbWeight k₁ y * pbWeight k₂ x := by
        simp only [pbWeight_def]
        rw [div_mul_div_comm, div_mul_div_comm, div_lt_div_iff₀
          (mul_pos (Real.sqrt_pos.mpr (mul_pos hQx hPx1)) (Real.sqrt_pos.mpr (mul_pos hQy hPy2)))
          (mul_pos (Real.sqrt_pos.mpr (mul_pos hQy hPy1)) (Real.sqrt_pos.mpr (mul_pos hQx hPx2)))]
        have h2p : 0 < Real.sqrt 2 * Real.sqrt 2 :=
          mul_pos (Real.sqrt_pos.mpr two_pos) (Real.sqrt_pos.mpr two_pos)
        calc Real.sqrt 2 * Real.sqrt 2 * _
            < Real.sqrt 2 * Real.sqrt 2 * _ := mul_lt_mul_of_pos_left hrad h2p
          _ = _ := by ring
      dsimp only [f₁, f₂]
      calc (1 - x ^ 2)⁻¹ * pbWeight k₁ x * ((1 - y ^ 2)⁻¹ * pbWeight k₂ y)
          = ((1 - x ^ 2)⁻¹ * (1 - y ^ 2)⁻¹) * (pbWeight k₁ x * pbWeight k₂ y) := by ring
        _ < ((1 - x ^ 2)⁻¹ * (1 - y ^ 2)⁻¹) * (pbWeight k₁ y * pbWeight k₂ x) :=
            mul_lt_mul_of_pos_left hw (mul_pos (inv_pos.mpr hQx) (inv_pos.mpr hQy))
        _ = (1 - y ^ 2)⁻¹ * pbWeight k₁ y * ((1 - x ^ 2)⁻¹ * pbWeight k₂ x) := by ring
    · intro x hx y hy hxy
      have hQy := pb_one_sub_sq_pos (Icc_subset_Ioo_neg_one_one hU.1.le hU.2 hy)
      have hxy2 : x ^ 2 < y ^ 2 := sq_lt_sq' (by linarith [hx.1, hy.1]) hxy
      dsimp only [g]; nlinarith
  have hfg : ∀ {k}, k ∈ Ioo (0 : ℝ) 1 →
      ∫ u in (0 : ℝ)..U, ((1 - u ^ 2)⁻¹ * pbWeight k u) * g u = pbIMinus k U := fun _ ↦ by
    rw [pbIMinus_def]; refine intervalIntegral.integral_congr fun u hu ↦ ?_
    rw [uIcc_of_le hU.1.le] at hu
    have hne := (pb_one_sub_sq_pos (Icc_subset_Ioo_neg_one_one hU.1.le hU.2 hu)).ne'
    dsimp only [g]; field_simp [hne]
  rw [hfg hk₁, hfg hk₂, ← pbIPlus_def, ← pbIPlus_def, mul_comm (pbIPlus k₁ U)] at hcov
  have hratio_lt := (div_lt_div_iff₀ (pbIPlus_pos hk₁ hU) (pbIPlus_pos hk₂ hU)).mpr hcov
  dsimp only
  rw [pbRatio_def, pbRatio_def, mul_div_assoc, mul_div_assoc]
  exact mul_lt_mul hk₁₂ hratio_lt.le (div_pos (pbIMinus_pos hk₁ hU) (pbIPlus_pos hk₁ hU)) hk₂.1.le

/-- For fixed `k ∈ (0, 1)`, `U ↦ pbRatio k U` is strictly decreasing on `(0, 1)`. -/
theorem strictAntiOn_pbRatio_right {k : ℝ} (hk : k ∈ Ioo (0 : ℝ) 1) :
    StrictAntiOn (fun U ↦ pbRatio k U) (Ioo 0 1) := by
  intro U₁ hU₁ U₂ hU₂ hU₁₂
  let f : ℝ → ℝ := fun u ↦ (1 - u ^ 2)⁻¹ * pbWeight k u
  let g : ℝ → ℝ := fun u ↦ (1 - u ^ 2) ^ 2
  have hf_cont := continuousOn_pbPlus_integrand hk hU₂.1.le hU₂.2
  have hfg_cont := continuousOn_pbMinus_integrand hk hU₂.1.le hU₂.2
  have hf_int1 : IntervalIntegrable f volume 0 U₁ :=
    (hf_cont.mono (Icc_subset_Icc_right hU₁₂.le)).intervalIntegrable_of_Icc hU₁.1.le
  have hf_int2 : IntervalIntegrable f volume U₁ U₂ :=
    (hf_cont.mono (Icc_subset_Icc_left hU₁.1.le)).intervalIntegrable_of_Icc hU₁₂.le
  have hfg_int1 : IntervalIntegrable (fun u ↦ (1 - u ^ 2) * pbWeight k u) volume 0 U₁ :=
    (hfg_cont.mono (Icc_subset_Icc_right hU₁₂.le)).intervalIntegrable_of_Icc hU₁.1.le
  have hfg_int2 : IntervalIntegrable (fun u ↦ (1 - u ^ 2) * pbWeight k u) volume U₁ U₂ :=
    (hfg_cont.mono (Icc_subset_Icc_left hU₁.1.le)).intervalIntegrable_of_Icc hU₁₂.le
  have hQU1 := pb_one_sub_sq_pos (u := U₁) ⟨by linarith [hU₁.1], hU₁.2⟩
  have hlow : g U₁ * pbIPlus k U₁ < pbIMinus k U₁ := by
    rw [pbIPlus_def, pbIMinus_def, ← intervalIntegral.integral_const_mul, ← sub_pos,
      ← intervalIntegral.integral_sub hfg_int1 (hf_int1.const_mul (g U₁))]
    refine intervalIntegral.integral_pos hU₁.1
      ((hfg_cont.mono (Icc_subset_Icc_right hU₁₂.le)).sub
        (continuousOn_const.mul (hf_cont.mono (Icc_subset_Icc_right hU₁₂.le))))
      (fun u hu ↦ ?_) ⟨0, left_mem_Icc.mpr hU₁.1.le, ?_⟩
    · have hu' := Ioc_subset_Icc_self hu
      have hQ := pb_one_sub_sq_pos (Icc_subset_Ioo_neg_one_one hU₁.1.le hU₁.2 hu')
      have hw := pbWeight_pos hk (Icc_subset_Ioo_neg_one_one hU₁.1.le hU₁.2 hu')
      have hu2 : u ^ 2 ≤ U₁ ^ 2 := sq_le_sq' (by linarith [hu'.1, hU₁.1]) hu'.2
      rw [show (1 - u ^ 2) * pbWeight k u - g U₁ * f u =
          ((1 - u ^ 2) ^ 2 - (1 - U₁ ^ 2) ^ 2) * f u by dsimp only [f, g]; field_simp [hQ.ne']]
      exact mul_nonneg (by nlinarith [hQU1]) (mul_nonneg (inv_nonneg.mpr hQ.le) hw.le)
    · have hw0 := pbWeight_pos hk (u := 0) ⟨by norm_num, by norm_num⟩
      rw [show (1 - (0 : ℝ) ^ 2) * pbWeight k 0 - g U₁ * f 0 =
          (1 - (1 - U₁ ^ 2) ^ 2) * pbWeight k 0 by dsimp only [f, g]; ring]
      exact mul_pos (by nlinarith [hQU1, sq_pos_of_pos hU₁.1]) hw0
  have hhigh : ∫ u in U₁..U₂, (1 - u ^ 2) * pbWeight k u < g U₁ * ∫ u in U₁..U₂, f u := by
    rw [← intervalIntegral.integral_const_mul, ← sub_pos,
      ← intervalIntegral.integral_sub (hf_int2.const_mul (g U₁)) hfg_int2]
    refine intervalIntegral.integral_pos hU₁₂
      ((continuousOn_const.mul (hf_cont.mono (Icc_subset_Icc_left hU₁.1.le))).sub
        (hfg_cont.mono (Icc_subset_Icc_left hU₁.1.le)))
      (fun u hu ↦ ?_) ⟨U₂, right_mem_Icc.mpr hU₁₂.le, ?_⟩
    · have hu1 : u ∈ Icc 0 U₂ := ⟨hU₁.1.le.trans hu.1.le, hu.2⟩
      have hQ := pb_one_sub_sq_pos (Icc_subset_Ioo_neg_one_one hU₂.1.le hU₂.2 hu1)
      have hw := pbWeight_pos hk (Icc_subset_Ioo_neg_one_one hU₂.1.le hU₂.2 hu1)
      have hu2 : U₁ ^ 2 ≤ u ^ 2 := sq_le_sq' (by linarith [hU₁.1, hu.1]) hu.1.le
      rw [show g U₁ * f u - (1 - u ^ 2) * pbWeight k u =
          ((1 - U₁ ^ 2) ^ 2 - (1 - u ^ 2) ^ 2) * f u by dsimp only [f, g]; field_simp [hQ.ne']]
      exact mul_nonneg (by nlinarith [hQ]) (mul_nonneg (inv_nonneg.mpr hQ.le) hw.le)
    · have hQ2 := pb_one_sub_sq_pos (u := U₂) ⟨by linarith [hU₂.1], hU₂.2⟩
      have hw2 := pbWeight_pos hk ⟨by linarith [hU₂.1], hU₂.2⟩
      rw [show g U₁ * f U₂ - (1 - U₂ ^ 2) * pbWeight k U₂ =
          ((1 - U₁ ^ 2) ^ 2 - (1 - U₂ ^ 2) ^ 2) * f U₂ by dsimp only [f, g]; field_simp [hQ2.ne']]
      have hsq : U₁ ^ 2 < U₂ ^ 2 := sq_lt_sq' (by linarith [hU₁.1, hU₂.1]) hU₁₂
      exact mul_pos (by nlinarith [hQ2]) (mul_pos (inv_pos.mpr hQ2) hw2)
  have hA2_pos : 0 < ∫ u in U₁..U₂, f u :=
    intervalIntegral.integral_pos hU₁₂ (hf_cont.mono (Icc_subset_Icc_left hU₁.1.le))
      (fun u hu ↦ by
        have hu1 := Icc_subset_Ioo_neg_one_one hU₂.1.le hU₂.2 ⟨hU₁.1.le.trans hu.1.le, hu.2⟩
        exact mul_nonneg (inv_nonneg.mpr (pb_one_sub_sq_pos hu1).le) (pbWeight_pos hk hu1).le)
      ⟨U₁, left_mem_Icc.mpr hU₁₂.le, mul_pos (inv_pos.mpr hQU1)
        (pbWeight_pos hk ⟨by linarith [hU₁.1], hU₁.2⟩)⟩
  have hcross : (∫ u in U₁..U₂, (1 - u ^ 2) * pbWeight k u) * pbIPlus k U₁ <
      pbIMinus k U₁ * (∫ u in U₁..U₂, f u) :=
    calc (∫ u in U₁..U₂, (1 - u ^ 2) * pbWeight k u) * pbIPlus k U₁
        ≤ (g U₁ * ∫ u in U₁..U₂, f u) * pbIPlus k U₁ :=
          mul_le_mul_of_nonneg_right hhigh.le (pbIPlus_pos hk hU₁).le
      _ = (g U₁ * pbIPlus k U₁) * (∫ u in U₁..U₂, f u) := by ring
      _ < pbIMinus k U₁ * (∫ u in U₁..U₂, f u) := mul_lt_mul_of_pos_right hlow hA2_pos
  have hsp_p : pbIPlus k U₂ = pbIPlus k U₁ + ∫ u in U₁..U₂, f u := by
    rw [pbIPlus_def, pbIPlus_def]
    exact (intervalIntegral.integral_add_adjacent_intervals hf_int1 hf_int2).symm
  have hsp_m : pbIMinus k U₂ = pbIMinus k U₁ + ∫ u in U₁..U₂, (1 - u ^ 2) * pbWeight k u := by
    rw [pbIMinus_def, pbIMinus_def]
    exact (intervalIntegral.integral_add_adjacent_intervals hfg_int1 hfg_int2).symm
  have hdiv : pbIMinus k U₂ / pbIPlus k U₂ < pbIMinus k U₁ / pbIPlus k U₁ :=
    (div_lt_div_iff₀ (pbIPlus_pos hk hU₂) (pbIPlus_pos hk hU₁)).mpr (by rw [hsp_m, hsp_p]; linarith)
  dsimp only
  rw [pbRatio_def, pbRatio_def, mul_div_assoc, mul_div_assoc]
  exact mul_lt_mul_of_pos_left hdiv hk.1

private lemma continuousOn_pbWeight_prod :
    ContinuousOn (fun p : ℝ × ℝ ↦ pbWeight p.1 p.2) (Ioo 0 1 ×ˢ Ioo (-1) 1) := by
  have hc : ContinuousOn (fun p : ℝ × ℝ ↦ (1 - p.2 ^ 2) * (1 - p.1 + p.1 * p.2 ^ 2))
      (Ioo 0 1 ×ˢ Ioo (-1) 1) :=
    ((continuousOn_const.sub (continuousOn_snd.pow 2)).mul
      ((continuousOn_const.sub continuousOn_fst).add
        (continuousOn_fst.mul (continuousOn_snd.pow 2))))
  refine ContinuousOn.div continuousOn_const hc.sqrt fun p hp ↦ ?_
  exact (Real.sqrt_pos.mpr (mul_pos (pb_one_sub_sq_pos hp.2) (pb_poly_pos hp.1 hp.2))).ne'

/-- Joint continuity of `(k, U) ↦ ∫₀ᵁ ϕ(u) pbWeight k u du` on `(0, 1) × [0, 1)`. -/
theorem continuousOn_integral_mul_pbWeight {ϕ : ℝ → ℝ}
    (hϕ_cont : ContinuousOn ϕ (Ico 0 1)) :
    ContinuousOn (fun p : ℝ × ℝ ↦ ∫ u in (0 : ℝ)..p.2, ϕ u * pbWeight p.1 u)
      (Ioo 0 1 ×ˢ Ico 0 1) := by
  intro ⟨k₀, U₀⟩ ⟨hk₀, hU₀⟩
  let a := k₀ / 2; let b := (k₀ + 1) / 2; let Umax := (U₀ + 1) / 2
  have ha : 0 < a := half_pos hk₀.1
  have hb : b < 1 := by dsimp [b]; linarith [hk₀.2]
  have hU0_nn : 0 ≤ Umax := by dsimp [Umax]; linarith [hU₀.1]
  have hUmax_lt : Umax < 1 := by dsimp [Umax]; linarith [hU₀.2]
  have hab : a ≤ b := by dsimp [a, b]; linarith [hk₀.1, hk₀.2]
  let ck : ℝ → ℝ := fun k ↦ max a (min b k)
  let cu : ℝ → ℝ := fun u ↦ max 0 (min Umax u)
  have hck_mem : ∀ k, ck k ∈ Icc a b := fun _ ↦ ⟨le_max_left _ _, max_le hab (min_le_left _ _)⟩
  have hcu_mem : ∀ u, cu u ∈ Icc 0 Umax := fun _ ↦
    ⟨le_max_left _ _, max_le hU0_nn (min_le_left _ _)⟩
  have hck_id : ∀ k ∈ Icc a b, ck k = k := fun k hk ↦ by simp [ck, hk.1, hk.2]
  have hcu_id : ∀ u ∈ Icc 0 Umax, cu u = u := fun u hu ↦ by simp [cu, hu.1, hu.2]
  let Fc : ℝ → ℝ → ℝ := fun k u ↦ ϕ (cu u) * pbWeight (ck k) (cu u)
  have hFc_cont : Continuous Fc.uncurry := by
    have h1 : Continuous (fun p : ℝ × ℝ ↦ ϕ (cu p.2)) :=
      hϕ_cont.comp_continuous (continuous_const.max (continuous_const.min continuous_snd))
        fun p ↦ ⟨(hcu_mem p.2).1, (hcu_mem p.2).2.trans_lt hUmax_lt⟩
    have h2 : Continuous (fun p : ℝ × ℝ ↦ pbWeight (ck p.1) (cu p.2)) :=
      continuousOn_pbWeight_prod.comp_continuous
        ((continuous_const.max (continuous_const.min continuous_fst)).prodMk
          (continuous_const.max (continuous_const.min continuous_snd)))
        fun p ↦ ⟨⟨ha.trans_le (hck_mem p.1).1, (hck_mem p.1).2.trans_lt hb⟩,
          Icc_subset_Ioo_neg_one_one hU0_nn hUmax_lt (hcu_mem p.2)⟩
    exact h1.mul h2
  have hp_cont := intervalIntegral.continuous_parametric_primitive_of_continuous
    (μ := volume) (a₀ := 0) hFc_cont
  have hnhds : Icc a b ×ˢ Icc 0 Umax ∈ 𝓝[Ioo 0 1 ×ˢ Ico 0 1] (k₀, U₀) := by
    have ha0 : a < k₀ := by dsimp [a]; linarith [hk₀.1]
    have hb0 : k₀ < b := by dsimp [b]; linarith [hk₀.2]
    have hUm : U₀ < Umax := by dsimp [Umax]; linarith [hU₀.2]
    refine mem_nhdsWithin.mpr ⟨Ioo a b ×ˢ Iio Umax, isOpen_Ioo.prod isOpen_Iio,
      ⟨⟨ha0, hb0⟩, hUm⟩, fun ⟨k, U⟩ ⟨⟨hk, hU⟩, _, hU'⟩ ↦ ⟨⟨hk.1.le, hk.2.le⟩, ⟨hU'.1, hU.le⟩⟩⟩
  refine (hp_cont.continuousAt.continuousWithinAt (s := Ioo 0 1 ×ˢ Ico 0 1)).congr_of_eventuallyEq
    (eventually_of_mem hnhds fun ⟨k, U⟩ ⟨hk, hU⟩ ↦ ?_) ?_
  · refine intervalIntegral.integral_congr fun u hu ↦ ?_
    rw [uIcc_of_le hU.1] at hu
    dsimp [Fc]; rw [hck_id k hk, hcu_id u ⟨hu.1, hu.2.trans hU.2⟩]
  · refine intervalIntegral.integral_congr fun u hu ↦ ?_
    rw [uIcc_of_le hU₀.1] at hu
    have hk0' : k₀ ∈ Icc a b := ⟨by dsimp [a]; linarith [hk₀.1], by dsimp [b]; linarith [hk₀.2]⟩
    have hU0' : U₀ ∈ Icc 0 Umax := ⟨hU₀.1, by dsimp [Umax]; linarith [hU₀.2]⟩
    dsimp [Fc]; rw [hck_id k₀ hk0', hcu_id u ⟨hu.1, hu.2.trans hU0'.2⟩]

/-- Joint continuity of `pbI0` on `(0, 1) × [0, 1)`. -/
theorem continuousOn_pbI0 :
    ContinuousOn (fun p : ℝ × ℝ ↦ pbI0 p.1 p.2) (Ioo 0 1 ×ˢ Ico 0 1) :=
  (continuousOn_integral_mul_pbWeight (ϕ := fun _ ↦ (1 : ℝ)) continuousOn_const).congr
    fun _ _ ↦ by simp [pbI0_def]

/-- Joint continuity of `pbIMinus` on `(0, 1) × [0, 1)`. -/
theorem continuousOn_pbIMinus :
    ContinuousOn (fun p : ℝ × ℝ ↦ pbIMinus p.1 p.2) (Ioo 0 1 ×ˢ Ico 0 1) :=
  (continuousOn_integral_mul_pbWeight (ϕ := fun u ↦ 1 - u ^ 2)
    (continuousOn_const.sub (continuousOn_pow 2))).congr fun _ _ ↦ by simp [pbIMinus_def]

/-- Joint continuity of `pbIPlus` on `(0, 1) × [0, 1)`. -/
theorem continuousOn_pbIPlus :
    ContinuousOn (fun p : ℝ × ℝ ↦ pbIPlus p.1 p.2) (Ioo 0 1 ×ˢ Ico 0 1) :=
  (continuousOn_integral_mul_pbWeight (ϕ := fun u ↦ (1 - u ^ 2)⁻¹)
    ((continuousOn_const.sub (continuousOn_pow 2)).inv₀ fun u hu ↦
      (pb_one_sub_sq_pos ⟨by linarith [hu.1], hu.2⟩).ne')).congr
    fun _ _ ↦ by simp [pbIPlus_def]

/-- Joint continuity of `pbRatio` on `(0, 1) × (0, 1)`. -/
theorem continuousOn_pbRatio :
    ContinuousOn (fun p : ℝ × ℝ ↦ pbRatio p.1 p.2) (Ioo 0 1 ×ˢ Ioo 0 1) := by
  have hsub : (Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1) ⊆ (Ioo 0 1 ×ˢ Ico 0 1) :=
    Set.prod_mono Subset.rfl Ioo_subset_Ico_self
  exact ((continuousOn_fst.mul (continuousOn_pbIMinus.mono hsub)).div
    (continuousOn_pbIPlus.mono hsub) fun p hp ↦ (pbIPlus_pos hp.1 hp.2).ne').congr
    fun _ _ ↦ by simp [pbRatio_def]

/-- For fixed `U ∈ (0, 1)`, `k ↦ pbRatio k U` is continuous on `(0, 1)`. -/
theorem continuousOn_pbRatio_left {U : ℝ} (hU : U ∈ Ioo (0 : ℝ) 1) :
    ContinuousOn (fun k ↦ pbRatio k U) (Ioo 0 1) :=
  continuousOn_pbRatio.comp (continuous_id.prodMk continuous_const).continuousOn fun _ hk ↦ ⟨hk, hU⟩

/-- For fixed `k ∈ (0, 1)`, `U ↦ pbRatio k U` is continuous on `(0, 1)`. -/
theorem continuousOn_pbRatio_right {k : ℝ} (hk : k ∈ Ioo (0 : ℝ) 1) :
    ContinuousOn (fun U ↦ pbRatio k U) (Ioo 0 1) :=
  continuousOn_pbRatio.comp (continuous_const.prodMk continuous_id).continuousOn fun _ hU ↦ ⟨hk, hU⟩

/-- For fixed `U ∈ (0, 1)`, `pbRatio k U → 0` as `k → 0⁺`. -/
theorem tendsto_pbRatio_zero_right {U : ℝ} (hU : U ∈ Ioo (0 : ℝ) 1) :
    Tendsto (fun k ↦ pbRatio k U) (𝓝[>] 0) (𝓝 0) := by
  let C := Real.sqrt 2 / Real.sqrt ((1 - U ^ 2) * (1 / 2))
  have hQ_pos := pb_one_sub_sq_pos ⟨by linarith [hU.1], hU.2⟩
  have hlin : Tendsto (fun k : ℝ ↦ k * (C / Real.sqrt 2)) (𝓝[>] 0) (𝓝 0) := by
    have hc : ContinuousAt (fun k : ℝ ↦ k * (C / Real.sqrt 2)) 0 :=
      continuousAt_id.mul continuousAt_const
    simpa using hc.tendsto.mono_left nhdsWithin_le_nhds
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlin ?_ ?_
  · filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2)] with k hk
    have hk_ioo : k ∈ Ioo (0 : ℝ) 1 := ⟨hk.1, hk.2.trans (by norm_num)⟩
    exact (div_pos (mul_pos hk.1 (pbIMinus_pos hk_ioo hU)) (pbIPlus_pos hk_ioo hU)).le
  · filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2)] with k hk
    have hk_ioo : k ∈ Ioo (0 : ℝ) 1 := ⟨hk.1, hk.2.trans (by norm_num)⟩
    have hm_le : pbIMinus k U ≤ U * C := by
      rw [pbIMinus_def]
      calc ∫ u in (0 : ℝ)..U, (1 - u ^ 2) * pbWeight k u ≤ ∫ _ in (0 : ℝ)..U, C := by
            refine intervalIntegral.integral_mono_on hU.1.le
              ((continuousOn_pbMinus_integrand hk_ioo hU.1.le hU.2).intervalIntegrable_of_Icc
                hU.1.le) intervalIntegrable_const fun u hu ↦ ?_
            have hu_ioo := Icc_subset_Ioo_neg_one_one hU.1.le hU.2 hu
            have hw_le : pbWeight k u ≤ C := by
              rw [pbWeight_def]
              refine div_le_div_of_nonneg_left (Real.sqrt_nonneg 2)
                (Real.sqrt_pos.mpr (mul_pos hQ_pos (by norm_num))) (Real.sqrt_le_sqrt ?_)
              have hu2 : u ^ 2 ≤ U ^ 2 := sq_le_sq' (by linarith [hu.1, hU.1]) hu.2
              exact mul_le_mul (by linarith) (by linarith [hk.2, (pb_poly_bounds hk_ioo hu_ioo).1])
                (by norm_num) (pb_one_sub_sq_pos hu_ioo).le
            exact (mul_le_of_le_one_left (pbWeight_pos hk_ioo hu_ioo).le
              (by linarith [sq_nonneg u])).trans hw_le
        _ = U * C := by simp [smul_eq_mul]
    have hp_ge : U * Real.sqrt 2 ≤ pbIPlus k U := by
      rw [pbIPlus_def]
      calc U * Real.sqrt 2 = ∫ _ in (0 : ℝ)..U, Real.sqrt 2 := by simp [smul_eq_mul]
        _ ≤ ∫ u in (0 : ℝ)..U, (1 - u ^ 2)⁻¹ * pbWeight k u :=
          intervalIntegral.integral_mono_on hU.1.le intervalIntegrable_const
            ((continuousOn_pbPlus_integrand hk_ioo hU.1.le hU.2).intervalIntegrable_of_Icc
              hU.1.le) fun u hu ↦ by
            have hu_ioo := Icc_subset_Ioo_neg_one_one hU.1.le hU.2 hu
            have hQu := pb_one_sub_sq_pos hu_ioo
            have hinv : 1 ≤ (1 - u ^ 2)⁻¹ := (one_le_inv₀ hQu).mpr (by linarith [sq_nonneg u])
            have hw : Real.sqrt 2 ≤ pbWeight k u := by
              rw [pbWeight_def]
              refine (le_div_iff₀
                (Real.sqrt_pos.mpr (mul_pos hQu (pb_poly_pos hk_ioo hu_ioo)))).mpr ?_
              have hprod : (1 - u ^ 2) * (1 - k + k * u ^ 2) ≤ 1 := by
                have hP := (pb_poly_bounds hk_ioo hu_ioo).2
                have hP0 := (pb_poly_pos hk_ioo hu_ioo).le
                nlinarith [sq_nonneg u]
              calc Real.sqrt 2 * Real.sqrt ((1 - u ^ 2) * (1 - k + k * u ^ 2))
                  ≤ Real.sqrt 2 * Real.sqrt 1 :=
                    mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hprod) (Real.sqrt_nonneg 2)
                _ = Real.sqrt 2 := by simp
            calc Real.sqrt 2 = 1 * Real.sqrt 2 := (one_mul _).symm
              _ ≤ (1 - u ^ 2)⁻¹ * pbWeight k u :=
                  mul_le_mul hinv hw (Real.sqrt_nonneg 2) (inv_nonneg.mpr hQu.le)
    have hC_nn : 0 ≤ C := div_nonneg (Real.sqrt_nonneg 2) (Real.sqrt_nonneg _)
    rw [pbRatio_def]
    calc k * pbIMinus k U / pbIPlus k U ≤ k * (U * C) / (U * Real.sqrt 2) :=
          div_le_div₀ (mul_nonneg hk.1.le (mul_nonneg hU.1.le hC_nn))
            (mul_le_mul_of_nonneg_left hm_le hk.1.le)
            (mul_pos hU.1 (Real.sqrt_pos.mpr two_pos)) hp_ge
      _ = k * (C / Real.sqrt 2) := by field_simp [hU.1.ne']

/-- For fixed `U ∈ (0, 1)`, `pbRatio k U → 1` as `k → 1⁻`. -/
theorem tendsto_pbRatio_one_left {U : ℝ} (hU : U ∈ Ioo (0 : ℝ) 1) :
    Tendsto (fun k ↦ pbRatio k U) (𝓝[<] 1) (𝓝 1) := by
  have hQ_pos := pb_one_sub_sq_pos ⟨by linarith [hU.1], hU.2⟩
  let M := Real.sqrt 2 * U / Real.sqrt (1 - U ^ 2)
  have hlog_top : Tendsto (fun k : ℝ ↦
      ((1 - U ^ 2) * Real.sqrt 2 / 2) * Real.log (1 + U / Real.sqrt (1 - k))) (𝓝[<] 1) atTop := by
    have hc1 : ContinuousAt (fun k : ℝ ↦ 1 - k) 1 := continuousAt_const.fun_sub continuousAt_id
    have h1mk : Tendsto (fun k : ℝ ↦ 1 - k) (𝓝[<] 1) (𝓝[>] 0) :=
      tendsto_nhdsWithin_iff.mpr ⟨by simpa using hc1.tendsto.mono_left nhdsWithin_le_nhds,
        eventually_nhdsWithin_of_forall fun _ hk ↦ sub_pos.mpr hk⟩
    have hc2 : ContinuousAt (fun k : ℝ ↦ Real.sqrt (1 - k)) 1 :=
      (Real.continuous_sqrt.continuousAt).comp hc1
    have hsqrt : Tendsto (fun k : ℝ ↦ Real.sqrt (1 - k)) (𝓝[<] 1) (𝓝[>] 0) :=
      tendsto_nhdsWithin_iff.mpr ⟨by simpa using hc2.tendsto.mono_left nhdsWithin_le_nhds,
        eventually_nhdsWithin_of_forall fun _ hk ↦ Real.sqrt_pos.mpr (sub_pos.mpr hk)⟩
    exact Filter.Tendsto.const_mul_atTop (by positivity) (Real.tendsto_log_atTop.comp
      (tendsto_const_nhds.add_atTop (Filter.Tendsto.const_mul_atTop hU.1
        (tendsto_inv_nhdsGT_zero.comp hsqrt))))
  have hp_top : Tendsto (fun k ↦ pbIPlus k U) (𝓝[<] 1) atTop := by
    refine tendsto_atTop_mono' (𝓝[<] 1) ?_ hlog_top
    filter_upwards [Ioo_mem_nhdsLT (by norm_num : (1 / 2 : ℝ) < 1)] with k hk
    have hk_ioo : k ∈ Ioo (0 : ℝ) 1 := ⟨(by norm_num : (0 : ℝ) < 1 / 2).trans hk.1, hk.2⟩
    let ε := Real.sqrt (1 - k)
    have hε_pos : 0 < ε := Real.sqrt_pos.mpr (sub_pos.mpr hk.2)
    have hinv_int : IntervalIntegrable (fun u ↦ (ε + u)⁻¹) volume 0 U :=
      ((continuousOn_const.add continuousOn_id).inv₀ fun u (hu : u ∈ Icc 0 U) ↦
        (add_pos_of_pos_of_nonneg hε_pos hu.1).ne').intervalIntegrable_of_Icc hU.1.le
    have hlog_eq : ∫ u in (0 : ℝ)..U, (ε + u)⁻¹ = Real.log (1 + U / ε) := by
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := U)
        (f := fun u ↦ Real.log (ε + u)) (f' := fun u ↦ (ε + u)⁻¹)
        (fun u hu ↦ by
          rw [uIcc_of_le hU.1.le] at hu
          simpa using
            ((hasDerivAt_id u).const_add ε).log (add_pos_of_pos_of_nonneg hε_pos hu.1).ne')
        hinv_int
      rw [hftc, add_zero, ← Real.log_div (add_pos hε_pos hU.1).ne' hε_pos.ne']
      congr 1; field_simp [hε_pos.ne']
    have hm_ge : (1 - U ^ 2) * Real.sqrt 2 * Real.log (1 + U / ε) ≤ pbIMinus k U := by
      rw [← hlog_eq, ← intervalIntegral.integral_const_mul, pbIMinus_def]
      refine intervalIntegral.integral_mono_on hU.1.le
        (hinv_int.const_mul _)
        ((continuousOn_pbMinus_integrand hk_ioo hU.1.le hU.2).intervalIntegrable_of_Icc hU.1.le)
        fun u hu ↦ ?_
      have hu_ioo := Icc_subset_Ioo_neg_one_one hU.1.le hU.2 hu
      have hQu := pb_one_sub_sq_pos hu_ioo
      have hP_le : 1 - k + k * u ^ 2 ≤ (ε + u) ^ 2 := by
        have hε2 : ε ^ 2 = 1 - k := Real.sq_sqrt (sub_pos.mpr hk.2).le
        have hku2 : k * u ^ 2 ≤ u ^ 2 := mul_le_of_le_one_left (sq_nonneg u) hk.2.le
        nlinarith [mul_nonneg hε_pos.le hu.1]
      have hrad : Real.sqrt ((1 - u ^ 2) * (1 - k + k * u ^ 2)) ≤ ε + u :=
        (Real.sqrt_le_sqrt (mul_le_mul (by linarith [sq_nonneg u]) hP_le
          (pb_poly_pos hk_ioo hu_ioo).le zero_le_one)).trans_eq
          (by rw [one_mul, Real.sqrt_sq (add_nonneg hε_pos.le hu.1)])
      have hw_ge : Real.sqrt 2 * (ε + u)⁻¹ ≤ pbWeight k u := by
        rw [pbWeight_def, ← div_eq_mul_inv]
        exact div_le_div_of_nonneg_left (Real.sqrt_nonneg 2)
          (Real.sqrt_pos.mpr (mul_pos hQu (pb_poly_pos hk_ioo hu_ioo))) hrad
      have hQu_ge : 1 - U ^ 2 ≤ 1 - u ^ 2 := by
        have : u ^ 2 ≤ U ^ 2 := sq_le_sq' (by linarith [hu.1, hU.1]) hu.2; linarith
      calc (1 - U ^ 2) * Real.sqrt 2 * (ε + u)⁻¹
          = (1 - U ^ 2) * (Real.sqrt 2 * (ε + u)⁻¹) := by ring
        _ ≤ (1 - u ^ 2) * pbWeight k u :=
          mul_le_mul hQu_ge hw_ge
            (mul_nonneg (Real.sqrt_nonneg 2) (inv_nonneg.mpr (add_nonneg hε_pos.le hu.1))) hQu.le
    have hdiff_pos : 0 ≤ pbIPlus k U - k * pbIMinus k U := by
      rw [pbIPlus_sub_mul_pbIMinus hk_ioo hU]
      exact div_nonneg (mul_nonneg (mul_nonneg (Real.sqrt_nonneg 2) hU.1.le) (Real.sqrt_nonneg _))
        (Real.sqrt_nonneg _)
    calc ((1 - U ^ 2) * Real.sqrt 2 / 2) * Real.log (1 + U / ε)
        = (1 / 2) * ((1 - U ^ 2) * Real.sqrt 2 * Real.log (1 + U / ε)) := by ring
      _ ≤ k * pbIMinus k U := mul_le_mul hk.1.le hm_ge
          (mul_nonneg (mul_nonneg hQ_pos.le (Real.sqrt_nonneg 2))
            (Real.log_nonneg (by linarith [div_nonneg hU.1.le hε_pos.le]))) hk_ioo.1.le
      _ ≤ pbIPlus k U := by linarith
  have hrem : Tendsto (fun k ↦ 1 - pbRatio k U) (𝓝[<] 1) (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      ((tendsto_const_nhds (x := M)).div_atTop hp_top) ?_ ?_
    · filter_upwards [Ioo_mem_nhdsLT (by norm_num : (0 : ℝ) < 1)] with k hk
      have hp_pos := pbIPlus_pos hk hU
      rw [pbRatio_def, show 1 - k * pbIMinus k U / pbIPlus k U =
          (pbIPlus k U - k * pbIMinus k U) / pbIPlus k U by field_simp [hp_pos.ne'],
        pbIPlus_sub_mul_pbIMinus hk hU]
      exact div_nonneg (div_nonneg
        (mul_nonneg (mul_nonneg (Real.sqrt_nonneg 2) hU.1.le) (Real.sqrt_nonneg _))
        (Real.sqrt_nonneg _)) hp_pos.le
    · filter_upwards [Ioo_mem_nhdsLT (by norm_num : (0 : ℝ) < 1)] with k hk
      have hp_pos := pbIPlus_pos hk hU
      rw [pbRatio_def, show 1 - k * pbIMinus k U / pbIPlus k U =
          (pbIPlus k U - k * pbIMinus k U) / pbIPlus k U by field_simp [hp_pos.ne'],
        pbIPlus_sub_mul_pbIMinus hk hU]
      exact div_le_div_of_nonneg_right (div_le_div_of_nonneg_right
        (mul_le_of_le_one_right (mul_nonneg (Real.sqrt_nonneg 2) hU.1.le) (Real.sqrt_le_one.mpr
          (pb_poly_bounds hk ⟨by linarith [hU.1], hU.2⟩).2)) (Real.sqrt_nonneg _)) hp_pos.le
  simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hrem

private lemma strictMonoOn_integral_mul_pbWeight_left {U : ℝ} (hU : U ∈ Ioo (0 : ℝ) 1)
    {ϕ : ℝ → ℝ} (hϕ_cont : ContinuousOn ϕ (Icc 0 U)) (hϕ_pos : ∀ u ∈ Icc 0 U, 0 < ϕ u) :
    StrictMonoOn (fun k ↦ ∫ u in (0 : ℝ)..U, ϕ u * pbWeight k u) (Ioo 0 1) := by
  intro k₁ hk₁ k₂ hk₂ hk₁₂
  have hc1 := hϕ_cont.mul (continuousOn_pbWeight_Icc hk₁ hU.1.le hU.2)
  have hc2 := hϕ_cont.mul (continuousOn_pbWeight_Icc hk₂ hU.1.le hU.2)
  dsimp only
  rw [← sub_pos, ← intervalIntegral.integral_sub
    (hc2.intervalIntegrable_of_Icc (μ := volume) hU.1.le :
      IntervalIntegrable (fun u ↦ ϕ u * pbWeight k₂ u) volume 0 U)
    (hc1.intervalIntegrable_of_Icc (μ := volume) hU.1.le :
      IntervalIntegrable (fun u ↦ ϕ u * pbWeight k₁ u) volume 0 U)]
  refine intervalIntegral.integral_pos hU.1 (hc2.sub hc1) (fun u hu ↦ ?_)
    ⟨0, left_mem_Icc.mpr hU.1.le, ?_⟩
  · have hu' := Ioc_subset_Icc_self hu
    have hu_ioo := Icc_subset_Ioo_neg_one_one hU.1.le hU.2 hu'
    have hQu := pb_one_sub_sq_pos hu_ioo
    have hw : pbWeight k₁ u ≤ pbWeight k₂ u := by
      rw [pbWeight_def, pbWeight_def]
      refine div_le_div_of_nonneg_left (Real.sqrt_nonneg 2)
        (Real.sqrt_pos.mpr (mul_pos hQu (pb_poly_pos hk₂ hu_ioo))) (Real.sqrt_le_sqrt ?_)
      have hu2 : u ^ 2 ≤ 1 := by nlinarith [hu_ioo.1, hu_ioo.2]
      have hpoly : 1 - k₂ + k₂ * u ^ 2 ≤ 1 - k₁ + k₁ * u ^ 2 := by nlinarith [hk₁₂]
      exact mul_le_mul_of_nonneg_left hpoly hQu.le
    rw [sub_nonneg]; exact mul_le_mul_of_nonneg_left hw (hϕ_pos u hu').le
  · simp only [sub_pos]
    refine mul_lt_mul_of_pos_left ?_ (hϕ_pos 0 (left_mem_Icc.mpr hU.1.le))
    rw [pbWeight_def, pbWeight_def]
    refine div_lt_div_of_pos_left (Real.sqrt_pos.mpr two_pos)
      (Real.sqrt_pos.mpr (by simp [sub_pos.mpr hk₂.2])) (Real.sqrt_lt_sqrt (by linarith [hk₂.2]) ?_)
    linarith [hk₁₂]

/-- Strict monotonicity in `U ∈ [0, 1)` of `U ↦ ∫₀ᵁ ϕ(u) pbWeight k u du` for positive `ϕ`. -/
theorem strictMonoOn_integral_mul_pbWeight_right {k : ℝ} (hk : k ∈ Ioo (0 : ℝ) 1)
    {ϕ : ℝ → ℝ} (hϕ_cont : ContinuousOn ϕ (Ico 0 1)) (hϕ_pos : ∀ u ∈ Ico 0 1, 0 < ϕ u) :
    StrictMonoOn (fun U ↦ ∫ u in (0 : ℝ)..U, ϕ u * pbWeight k u) (Ico 0 1) := by
  intro U₁ hU₁ U₂ hU₂ hU₁₂
  have hc : ContinuousOn (fun u ↦ ϕ u * pbWeight k u) (Icc 0 U₂) :=
    (hϕ_cont.mono fun _ (hx : _ ∈ Icc 0 U₂) ↦ ⟨hx.1, hx.2.trans_lt hU₂.2⟩).mul
      (continuousOn_pbWeight_Icc hk hU₂.1 hU₂.2)
  have hsub := intervalIntegral.integral_interval_sub_left
    (hc.intervalIntegrable_of_Icc (μ := volume) hU₂.1)
    ((hc.mono (Icc_subset_Icc_right hU₁₂.le)).intervalIntegrable_of_Icc (μ := volume) hU₁.1)
  dsimp only
  rw [← sub_pos, hsub]
  refine intervalIntegral.integral_pos hU₁₂ (hc.mono (Icc_subset_Icc_left hU₁.1))
    (fun u hu ↦ by
      have hu2 : u ∈ Ico 0 1 := ⟨hU₁.1.trans hu.1.le, hu.2.trans_lt hU₂.2⟩
      exact mul_nonneg (hϕ_pos u hu2).le (pbWeight_pos hk ⟨by linarith [hu2.1], hu2.2⟩).le)
    ⟨U₁, left_mem_Icc.mpr hU₁₂.le,
      mul_pos (hϕ_pos U₁ hU₁) (pbWeight_pos hk ⟨by linarith [hU₁.1], hU₁.2⟩)⟩

/-- Uniqueness of quadrature parameters `(k, U) ∈ (0, 1)^2` solving the nonlocal system for
given `μ, λ`. -/
theorem pbParams_unique {mu lam k₁ U₁ k₂ U₂ : ℝ}
    (hk₁ : k₁ ∈ Ioo (0 : ℝ) 1) (hU₁ : U₁ ∈ Ioo (0 : ℝ) 1)
    (hk₂ : k₂ ∈ Ioo (0 : ℝ) 1) (hU₂ : U₂ ∈ Ioo (0 : ℝ) 1)
    (hlam₁ : pbI0 k₁ U₁ * pbIPlus k₁ U₁ = lam) (hmu₁ : k₁ * pbI0 k₁ U₁ * pbIMinus k₁ U₁ = mu)
    (hlam₂ : pbI0 k₂ U₂ * pbIPlus k₂ U₂ = lam) (hmu₂ : k₂ * pbI0 k₂ U₂ * pbIMinus k₂ U₂ = mu) :
    k₁ = k₂ ∧ U₁ = U₂ := by
  have hr1 : pbRatio k₁ U₁ = mu / lam := by
    rw [pbRatio_def, ← hlam₁, ← hmu₁]
    field_simp [(pbI0_pos hk₁ hU₁).ne', (pbIPlus_pos hk₁ hU₁).ne']
  have hr2 : pbRatio k₂ U₂ = mu / lam := by
    rw [pbRatio_def, ← hlam₂, ← hmu₂]
    field_simp [(pbI0_pos hk₂ hU₂).ne', (pbIPlus_pos hk₂ hU₂).ne']
  have hk_eq : k₁ = k₂ := by
    wlog hk12 : k₁ ≤ k₂ with hsym
    · exact (hsym hk₂ hU₂ hk₁ hU₁ hlam₂ hmu₂ hlam₁ hmu₁ hr2 hr1 (le_of_not_ge hk12)).symm
    rcases hk12.eq_or_lt with rfl | hlt
    · rfl
    · exfalso
      have hr_lt : pbRatio k₁ U₂ < pbRatio k₂ U₂ := strictMonoOn_pbRatio_left hU₂ hk₁ hk₂ hlt
      have hU12 : U₁ < U₂ := by
        by_contra hle; push Not at hle
        rcases hle.eq_or_lt with rfl | hU21
        · exact hr_lt.ne (hr1.trans hr2.symm)
        · have := strictAntiOn_pbRatio_right hk₁ hU₂ hU₁ hU21; linarith
      have hI0_left : pbI0 k₁ U₁ < pbI0 k₂ U₁ := by
        simpa [pbI0_def] using strictMonoOn_integral_mul_pbWeight_left hU₁ continuousOn_const
          (fun _ _ ↦ zero_lt_one) hk₁ hk₂ hlt
      have hIp_left : pbIPlus k₁ U₁ < pbIPlus k₂ U₁ :=
        strictMonoOn_integral_mul_pbWeight_left hU₁
          ((continuousOn_const.sub (continuousOn_pow 2)).inv₀ fun u hu ↦
            (pb_one_sub_sq_pos (Icc_subset_Ioo_neg_one_one hU₁.1.le hU₁.2 hu)).ne')
          (fun u hu ↦ inv_pos.mpr
            (pb_one_sub_sq_pos (Icc_subset_Ioo_neg_one_one hU₁.1.le hU₁.2 hu)))
          hk₁ hk₂ hlt
      have hI0_right : pbI0 k₂ U₁ < pbI0 k₂ U₂ := by
        simpa [pbI0_def] using strictMonoOn_integral_mul_pbWeight_right hk₂ continuousOn_const
          (fun _ _ ↦ zero_lt_one) (Ioo_subset_Ico_self hU₁) (Ioo_subset_Ico_self hU₂) hU12
      have hIp_right : pbIPlus k₂ U₁ < pbIPlus k₂ U₂ :=
        strictMonoOn_integral_mul_pbWeight_right hk₂
          ((continuousOn_const.sub (continuousOn_pow 2)).inv₀ fun u hu ↦
            (pb_one_sub_sq_pos ⟨by linarith [hu.1], hu.2⟩).ne')
          (fun u hu ↦ inv_pos.mpr (pb_one_sub_sq_pos ⟨by linarith [hu.1], hu.2⟩))
          (Ioo_subset_Ico_self hU₁) (Ioo_subset_Ico_self hU₂) hU12
      have h1 : pbI0 k₁ U₁ * pbIPlus k₁ U₁ < pbI0 k₂ U₁ * pbIPlus k₂ U₁ :=
        mul_lt_mul'' hI0_left hIp_left (pbI0_pos hk₁ hU₁).le (pbIPlus_pos hk₁ hU₁).le
      have h2 : pbI0 k₂ U₁ * pbIPlus k₂ U₁ < pbI0 k₂ U₂ * pbIPlus k₂ U₂ :=
        mul_lt_mul'' hI0_right hIp_right (pbI0_pos hk₂ hU₁).le (pbIPlus_pos hk₂ hU₁).le
      linarith
  subst hk_eq
  exact ⟨rfl, (strictAntiOn_pbRatio_right hk₁).injOn hU₁ hU₂ (hr1.trans hr2.symm)⟩

private lemma exists_pbRatio_eq {mu lam U : ℝ} (hmu : 0 < mu) (hmul : mu < lam)
    (hU : U ∈ Ioo (0 : ℝ) 1) :
    ∃ k ∈ Ioo (0 : ℝ) 1, pbRatio k U = mu / lam := by
  have hlam : 0 < lam := hmu.trans hmul
  obtain ⟨k₁, hk₁, hk₁_mem⟩ :=
    ((tendsto_pbRatio_zero_right hU).eventually (Iio_mem_nhds (div_pos hmu hlam))).and
      (Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1)) |>.exists
  obtain ⟨k₂, hk₂, hk₂_mem⟩ :=
    ((tendsto_pbRatio_one_left hU).eventually
      (Ioi_mem_nhds ((div_lt_one hlam).mpr hmul))).and
      (Ioo_mem_nhdsLT (by norm_num : (0 : ℝ) < 1)) |>.exists
  have hk₁₂ : k₁ < k₂ := by
    by_contra hle; push Not at hle
    rcases hle.eq_or_lt with rfl | hk21
    · linarith
    · have := strictMonoOn_pbRatio_left hU hk₂_mem hk₁_mem hk21; linarith
  obtain ⟨k, hk_sub, hk_eq⟩ := intermediate_value_Ioo hk₁₂.le
    ((continuousOn_pbRatio_left hU).mono (Icc_subset_Ioo hk₁_mem.1 hk₂_mem.2)) ⟨hk₁, hk₂⟩
  exact ⟨k, ⟨hk₁_mem.1.trans hk_sub.1, hk_sub.2.trans hk₂_mem.2⟩, hk_eq⟩

private noncomputable def pbKFn (mu lam U : ℝ) : ℝ := by
  classical
  exact if hU : 0 < mu ∧ mu < lam ∧ U ∈ Ioo (0 : ℝ) 1
    then (exists_pbRatio_eq hU.1 hU.2.1 hU.2.2).choose else 1 / 2

private lemma pbKFn_spec {mu lam U : ℝ} (hmu : 0 < mu) (hmul : mu < lam)
    (hU : U ∈ Ioo (0 : ℝ) 1) :
    pbKFn mu lam U ∈ Ioo (0 : ℝ) 1 ∧ pbRatio (pbKFn mu lam U) U = mu / lam := by
  unfold pbKFn; classical
  rw [dite_eq_left_of_eq_true (eq_true ⟨hmu, hmul, hU⟩)]
  exact (exists_pbRatio_eq hmu hmul hU).choose_spec

private lemma pbKFn_strictMonoOn {mu lam : ℝ} (hmu : 0 < mu) (hmul : mu < lam) :
    StrictMonoOn (pbKFn mu lam) (Ioo 0 1) := fun U₁ hU₁ U₂ hU₂ hU₁₂ ↦ by
  obtain ⟨hk1, heq1⟩ := pbKFn_spec hmu hmul hU₁
  obtain ⟨hk2, heq2⟩ := pbKFn_spec hmu hmul hU₂
  have h1 : pbRatio (pbKFn mu lam U₁) U₂ < pbRatio (pbKFn mu lam U₂) U₂ := by
    rw [heq2, ← heq1]; exact strictAntiOn_pbRatio_right hk1 hU₁ hU₂ hU₁₂
  by_contra hle; push Not at hle
  rcases hle.eq_or_lt with heq | hk21
  · rw [heq] at h1; exact h1.false
  · have := strictMonoOn_pbRatio_left hU₂ hk2 hk1 hk21; linarith

private lemma pbKFn_continuousOn {mu lam : ℝ} (hmu : 0 < mu) (hmul : mu < lam) :
    ContinuousOn (pbKFn mu lam) (Ioo 0 1) := by
  intro U₀ hU₀
  rw [ContinuousWithinAt, Metric.tendsto_nhdsWithin_nhds]
  intro ε hε
  obtain ⟨hk0, heq0⟩ := pbKFn_spec hmu hmul hU₀
  let k_lo := max (pbKFn mu lam U₀ / 2) (pbKFn mu lam U₀ - ε / 2)
  let k_hi := min ((pbKFn mu lam U₀ + 1) / 2) (pbKFn mu lam U₀ + ε / 2)
  have hk_lo_mem : k_lo ∈ Ioo (0 : ℝ) 1 :=
    ⟨lt_max_of_lt_left (half_pos hk0.1), max_lt (by linarith [hk0.2]) (by linarith [hk0.2, hε])⟩
  have hk_hi_mem : k_hi ∈ Ioo (0 : ℝ) 1 :=
    ⟨lt_min (by linarith [hk0.1]) (by linarith [hk0.1, hε]),
      (min_le_left _ _).trans_lt (by linarith [hk0.2])⟩
  have hr_lo : pbRatio k_lo U₀ < mu / lam := by
    rw [← heq0]
    exact strictMonoOn_pbRatio_left hU₀ hk_lo_mem hk0
      (max_lt (half_lt_self hk0.1) (sub_lt_self _ (half_pos hε)))
  have hr_hi : mu / lam < pbRatio k_hi U₀ := by
    rw [← heq0]
    exact strictMonoOn_pbRatio_left hU₀ hk0 hk_hi_mem
      (lt_min (by linarith [hk0.2]) (lt_add_of_pos_right _ (half_pos hε)))
  obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := Metric.tendsto_nhdsWithin_nhds.mp
    (continuousOn_pbRatio_right hk_lo_mem U₀ hU₀).tendsto (mu / lam - pbRatio k_lo U₀)
    (sub_pos.mpr hr_lo)
  obtain ⟨δ₂, hδ₂_pos, hδ₂⟩ := Metric.tendsto_nhdsWithin_nhds.mp
    (continuousOn_pbRatio_right hk_hi_mem U₀ hU₀).tendsto (pbRatio k_hi U₀ - mu / lam)
    (sub_pos.mpr hr_hi)
  refine ⟨min δ₁ δ₂, lt_min hδ₁_pos hδ₂_pos, fun U hU hdist ↦ ?_⟩
  have h1 := hδ₁ hU (hdist.trans_le (min_le_left _ _))
  have h2 := hδ₂ hU (hdist.trans_le (min_le_right _ _))
  rw [Real.dist_eq, abs_lt] at h1 h2
  obtain ⟨hkU, heqU⟩ := pbKFn_spec hmu hmul hU
  have hkU_gt : k_lo < pbKFn mu lam U := by
    by_contra hle; push Not at hle
    have hbad : pbRatio (pbKFn mu lam U) U ≤ pbRatio k_lo U := by
      rcases hle.eq_or_lt with heq | hklt
      · rw [heq]
      · exact (strictMonoOn_pbRatio_left hU hkU hk_lo_mem hklt).le
    rw [heqU] at hbad; linarith
  have hkU_lt : pbKFn mu lam U < k_hi := by
    by_contra hle; push Not at hle
    have hbad : pbRatio k_hi U ≤ pbRatio (pbKFn mu lam U) U := by
      rcases hle.eq_or_lt with heq | hklt
      · rw [heq]
      · exact (strictMonoOn_pbRatio_left hU hk_hi_mem hkU hklt).le
    rw [heqU] at hbad; linarith
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith [le_max_right (pbKFn mu lam U₀ / 2) (pbKFn mu lam U₀ - ε / 2),
    min_le_right ((pbKFn mu lam U₀ + 1) / 2) (pbKFn mu lam U₀ + ε / 2)]

private lemma pbI0_mul_pbIPlus_ge_div_sqrt {k U : ℝ} (hk : k ∈ Ioo (0 : ℝ) 1)
    (hU_half : 1 / 2 ≤ U) (hU_lt : U < 1) :
    U / Real.sqrt (1 - U ^ 2) ≤ pbI0 k U * pbIPlus k U := by
  have hU_mem : U ∈ Ioo (0 : ℝ) 1 := ⟨by linarith, hU_lt⟩
  have hI0_ge : Real.sqrt 2 / 2 ≤ pbI0 k U := by
    calc Real.sqrt 2 / 2 = ∫ _ in (0 : ℝ)..(1 / 2), Real.sqrt 2 := by simp [smul_eq_mul]; ring
      _ ≤ pbI0 k (1 / 2) := by
          rw [pbI0_def]
          refine intervalIntegral.integral_mono_on (by norm_num) intervalIntegrable_const
            ((continuousOn_pbWeight_Icc hk (by norm_num) (by norm_num)).intervalIntegrable_of_Icc
              (by norm_num)) fun u hu ↦ ?_
          have hu_ioo := Icc_subset_Ioo_neg_one_one (by norm_num) (by norm_num) hu
          have hQu := pb_one_sub_sq_pos hu_ioo
          rw [pbWeight_def]
          refine (le_div_iff₀ (Real.sqrt_pos.mpr (mul_pos hQu (pb_poly_pos hk hu_ioo)))).mpr ?_
          have hprod : (1 - u ^ 2) * (1 - k + k * u ^ 2) ≤ 1 := by
            have hP := (pb_poly_bounds hk hu_ioo).2
            have hP0 := (pb_poly_pos hk hu_ioo).le
            nlinarith [sq_nonneg u]
          calc Real.sqrt 2 * Real.sqrt ((1 - u ^ 2) * (1 - k + k * u ^ 2))
              ≤ Real.sqrt 2 * Real.sqrt 1 :=
                mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hprod) (Real.sqrt_nonneg 2)
            _ = Real.sqrt 2 := by simp
      _ ≤ pbI0 k U := by
          rcases hU_half.eq_or_lt with heq | hlt
          · rw [heq]
          · simpa [pbI0_def] using (strictMonoOn_integral_mul_pbWeight_right hk
              continuousOn_const (fun _ _ ↦ zero_lt_one) ⟨by norm_num, by norm_num⟩
              (Ioo_subset_Ico_self hU_mem) hlt).le
  have hftc : ∫ u in (0 : ℝ)..U, ((1 - u ^ 2) * Real.sqrt (1 - u ^ 2))⁻¹ =
      U / Real.sqrt (1 - U ^ 2) := by
    have hint : IntervalIntegrable (fun u ↦ ((1 - u ^ 2) * Real.sqrt (1 - u ^ 2))⁻¹)
        volume 0 U :=
      (((continuousOn_const.sub (continuousOn_pow 2)).mul
        (continuousOn_const.sub (continuousOn_pow 2)).sqrt).inv₀ fun u hu ↦ by
          have hQu := pb_one_sub_sq_pos (Icc_subset_Ioo_neg_one_one hU_mem.1.le hU_lt hu)
          exact (mul_pos hQu (Real.sqrt_pos.mpr hQu)).ne').intervalIntegrable_of_Icc hU_mem.1.le
    simpa using intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun x ↦ x / Real.sqrt (1 - x ^ 2)) (a := 0) (b := U) (fun u hu ↦ by
        rw [uIcc_of_le hU_mem.1.le] at hu
        have hQu := pb_one_sub_sq_pos (Icc_subset_Ioo_neg_one_one hU_mem.1.le hU_lt hu)
        have hsQ_pos := Real.sqrt_pos.mpr hQu
        have hQ : HasDerivAt (fun x : ℝ ↦ 1 - x ^ 2) (-2 * u) u := by
          convert (hasDerivAt_const u (1 : ℝ)).fun_sub (hasDerivAt_pow 2 u) using 1; ring
        have hsQ : HasDerivAt (fun x : ℝ ↦ Real.sqrt (1 - x ^ 2))
            (-u / Real.sqrt (1 - u ^ 2)) u := by
          convert HasDerivAt.sqrt hQ hQu.ne' using 1; ring
        convert (hasDerivAt_id' u).fun_div hsQ hsQ_pos.ne' using 1
        have hsqQ : Real.sqrt (1 - u ^ 2) ^ 2 = 1 - u ^ 2 := Real.sq_sqrt hQu.le
        field_simp [hsQ_pos.ne', hQu.ne']; rw [hsqQ]; ring) hint
  have hIp_ge : Real.sqrt 2 * U / Real.sqrt (1 - U ^ 2) ≤ pbIPlus k U := by
    rw [show Real.sqrt 2 * U / Real.sqrt (1 - U ^ 2) =
        Real.sqrt 2 * (U / Real.sqrt (1 - U ^ 2)) by ring,
      ← hftc, ← intervalIntegral.integral_const_mul, pbIPlus_def]
    have hint_l : IntervalIntegrable
        (fun u ↦ Real.sqrt 2 * ((1 - u ^ 2) * Real.sqrt (1 - u ^ 2))⁻¹) volume 0 U :=
      (continuousOn_const.mul (((continuousOn_const.sub (continuousOn_pow 2)).mul
        (continuousOn_const.sub (continuousOn_pow 2)).sqrt).inv₀ fun u hu ↦ by
          have hQu := pb_one_sub_sq_pos (Icc_subset_Ioo_neg_one_one hU_mem.1.le hU_lt hu)
          exact (mul_pos hQu (Real.sqrt_pos.mpr hQu)).ne')).intervalIntegrable_of_Icc hU_mem.1.le
    refine intervalIntegral.integral_mono_on hU_mem.1.le hint_l
      ((continuousOn_pbPlus_integrand hk hU_mem.1.le hU_lt).intervalIntegrable_of_Icc
        hU_mem.1.le) fun u hu ↦ ?_
    have hu_ioo := Icc_subset_Ioo_neg_one_one hU_mem.1.le hU_lt hu
    have hQu := pb_one_sub_sq_pos hu_ioo
    have hw_ge : Real.sqrt 2 / Real.sqrt (1 - u ^ 2) ≤ pbWeight k u := by
      rw [pbWeight_def]
      exact div_le_div_of_nonneg_left (Real.sqrt_nonneg 2)
        (Real.sqrt_pos.mpr (mul_pos hQu (pb_poly_pos hk hu_ioo)))
        (Real.sqrt_le_sqrt (mul_le_of_le_one_right hQu.le (pb_poly_bounds hk hu_ioo).2))
    calc Real.sqrt 2 * ((1 - u ^ 2) * Real.sqrt (1 - u ^ 2))⁻¹
        = (1 - u ^ 2)⁻¹ * (Real.sqrt 2 / Real.sqrt (1 - u ^ 2)) := by
          rw [mul_inv, ← mul_assoc]; ring
      _ ≤ (1 - u ^ 2)⁻¹ * pbWeight k u := mul_le_mul_of_nonneg_left hw_ge (inv_nonneg.mpr hQu.le)
  have hsq2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt zero_le_two
  calc U / Real.sqrt (1 - U ^ 2)
      = (Real.sqrt 2 / 2) * (Real.sqrt 2 * U / Real.sqrt (1 - U ^ 2)) := by
        calc U / Real.sqrt (1 - U ^ 2)
            = ((Real.sqrt 2 * Real.sqrt 2) / 2) * (U / Real.sqrt (1 - U ^ 2)) := by
              rw [hsq2]; ring
          _ = (Real.sqrt 2 / 2) * (Real.sqrt 2 * U / Real.sqrt (1 - U ^ 2)) := by ring
    _ ≤ pbI0 k U * pbIPlus k U := mul_le_mul hI0_ge hIp_ge (by positivity) (pbI0_pos hk hU_mem).le

private lemma exists_pbParams_lo {mu lam : ℝ} (hmu : 0 < mu) (hmul : mu < lam) :
    ∃ U_lo ∈ Ioo (0 : ℝ) 1,
      pbI0 (pbKFn mu lam U_lo) U_lo * pbIPlus (pbKFn mu lam U_lo) U_lo < lam := by
  have hlam : 0 < lam := hmu.trans hmul
  have hhalf_mem : (1 / 2 : ℝ) ∈ Ioo (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  let kh := pbKFn mu lam (1 / 2)
  have hkh := (pbKFn_spec hmu hmul hhalf_mem).1
  let C₀ := Real.sqrt 2 / Real.sqrt ((3 / 4) * (1 - kh))
  have hC₀_pos : 0 < C₀ :=
    div_pos (Real.sqrt_pos.mpr two_pos)
      (Real.sqrt_pos.mpr (mul_pos (by norm_num) (sub_pos.mpr hkh.2)))
  let C_lo := (4 / 3 : ℝ) * C₀ ^ 2 + 1
  let U_lo := min (1 / 2) (lam / (2 * C_lo))
  have hU_lo_mem : U_lo ∈ Ioo (0 : ℝ) 1 :=
    ⟨lt_min (by norm_num) (div_pos hlam (by positivity)), (min_le_left _ _).trans_lt (by norm_num)⟩
  have hkU := (pbKFn_spec hmu hmul hU_lo_mem).1
  have hk_le : pbKFn mu lam U_lo ≤ kh := by
    rcases (min_le_left (1 / 2) (lam / (2 * C_lo))).eq_or_lt with heq | hlt
    · dsimp only [U_lo]; rw [heq]
    · exact (pbKFn_strictMonoOn hmu hmul hU_lo_mem hhalf_mem hlt).le
  have hw_bd : ∀ u ∈ Icc (0 : ℝ) U_lo, pbWeight (pbKFn mu lam U_lo) u ≤ C₀ := fun u hu ↦ by
    have hu_ioo := Icc_subset_Ioo_neg_one_one hU_lo_mem.1.le hU_lo_mem.2 hu
    have hQu : (3 / 4 : ℝ) ≤ 1 - u ^ 2 := by
      have : u ≤ 1 / 2 := hu.2.trans (min_le_left _ _); nlinarith [hu.1]
    rw [pbWeight_def]
    exact div_le_div_of_nonneg_left (Real.sqrt_nonneg 2)
      (Real.sqrt_pos.mpr (mul_pos (by norm_num) (sub_pos.mpr hkh.2)))
      (Real.sqrt_le_sqrt (mul_le_mul hQu (by linarith [hk_le, (pb_poly_bounds hkU hu_ioo).1])
        (sub_pos.mpr hkh.2).le (pb_one_sub_sq_pos hu_ioo).le))
  have hI0_bd : pbI0 (pbKFn mu lam U_lo) U_lo ≤ U_lo * C₀ := by
    rw [pbI0_def]
    calc ∫ u in (0 : ℝ)..U_lo, pbWeight (pbKFn mu lam U_lo) u ≤ ∫ _ in (0 : ℝ)..U_lo, C₀ :=
          intervalIntegral.integral_mono_on hU_lo_mem.1.le
            ((continuousOn_pbWeight_Icc hkU hU_lo_mem.1.le hU_lo_mem.2).intervalIntegrable_of_Icc
              hU_lo_mem.1.le) intervalIntegrable_const hw_bd
      _ = U_lo * C₀ := by simp [smul_eq_mul]
  have hIp_bd : pbIPlus (pbKFn mu lam U_lo) U_lo ≤ U_lo * ((4 / 3 : ℝ) * C₀) := by
    rw [pbIPlus_def]
    calc ∫ u in (0 : ℝ)..U_lo, (1 - u ^ 2)⁻¹ * pbWeight (pbKFn mu lam U_lo) u
        ≤ ∫ _ in (0 : ℝ)..U_lo, (4 / 3 : ℝ) * C₀ :=
          intervalIntegral.integral_mono_on hU_lo_mem.1.le
            ((continuousOn_pbPlus_integrand hkU hU_lo_mem.1.le
              hU_lo_mem.2).intervalIntegrable_of_Icc hU_lo_mem.1.le)
            intervalIntegrable_const fun u hu ↦ by
              have hQu : (3 / 4 : ℝ) ≤ 1 - u ^ 2 := by
                have : u ≤ 1 / 2 := hu.2.trans (min_le_left _ _); nlinarith [hu.1]
              exact mul_le_mul ((inv_le_iff_one_le_mul₀ (by linarith)).mpr (by linarith))
                (hw_bd u hu) (pbWeight_pos hkU
                  (Icc_subset_Ioo_neg_one_one hU_lo_mem.1.le hU_lo_mem.2 hu)).le (by norm_num)
      _ = U_lo * ((4 / 3 : ℝ) * C₀) := by simp [smul_eq_mul]; ring
  refine ⟨U_lo, hU_lo_mem, ?_⟩
  have hC_ge : (4 / 3 : ℝ) * C₀ ^ 2 ≤ C_lo := le_add_of_nonneg_right zero_le_one
  calc pbI0 (pbKFn mu lam U_lo) U_lo * pbIPlus (pbKFn mu lam U_lo) U_lo
      ≤ (U_lo * C₀) * (U_lo * ((4 / 3 : ℝ) * C₀)) :=
        mul_le_mul hI0_bd hIp_bd (pbIPlus_pos hkU hU_lo_mem).le
          (mul_nonneg hU_lo_mem.1.le hC₀_pos.le)
    _ = U_lo * (U_lo * ((4 / 3 : ℝ) * C₀ ^ 2)) := by ring
    _ ≤ U_lo * (1 * C_lo) :=
        mul_le_mul_of_nonneg_left (mul_le_mul hU_lo_mem.2.le hC_ge (by positivity) zero_le_one)
          hU_lo_mem.1.le
    _ ≤ (lam / (2 * C_lo)) * C_lo := by
        rw [one_mul]; exact mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity)
    _ = lam / 2 := by field_simp [show C_lo ≠ 0 by positivity]
    _ < lam := half_lt_self hlam

/-- Existence of quadrature parameters `(k, U) ∈ (0, 1)^2` solving the nonlocal system for
`0 < μ < λ`. -/
theorem exists_pbParams {mu lam : ℝ} (hmu : 0 < mu) (hmul : mu < lam) :
    ∃ k ∈ Ioo (0 : ℝ) 1, ∃ U ∈ Ioo (0 : ℝ) 1,
      pbI0 k U * pbIPlus k U = lam ∧ k * pbI0 k U * pbIMinus k U = mu := by
  have hlam : 0 < lam := hmu.trans hmul
  let F : ℝ → ℝ := fun U ↦ pbI0 (pbKFn mu lam U) U * pbIPlus (pbKFn mu lam U) U
  have hF_cont : ContinuousOn F (Ioo 0 1) :=
    (continuousOn_pbI0.comp ((pbKFn_continuousOn hmu hmul).prodMk continuousOn_id)
      fun U hU ↦ ⟨(pbKFn_spec hmu hmul hU).1, Ioo_subset_Ico_self hU⟩).mul
    (continuousOn_pbIPlus.comp ((pbKFn_continuousOn hmu hmul).prodMk continuousOn_id)
      fun U hU ↦ ⟨(pbKFn_spec hmu hmul hU).1, Ioo_subset_Ico_self hU⟩)
  obtain ⟨U_lo, hU_lo_mem, hF_lo⟩ := exists_pbParams_lo hmu hmul
  let δ := 1 / (8 * (lam + 1) ^ 2 + 4)
  let U_hi := max ((max U_lo (1 / 2) + 1) / 2) (1 - δ)
  have hδ_pos : 0 < δ := by positivity
  have hmax_lt1 : max U_lo (1 / 2) < 1 := max_lt hU_lo_mem.2 (by norm_num)
  have hU_hi_gt : max U_lo (1 / 2) < U_hi := lt_of_lt_of_le (by linarith) (le_max_left _ _)
  have hU_hi_ge_half : 1 / 2 ≤ U_hi := (le_max_right U_lo (1 / 2)).trans hU_hi_gt.le
  have hU_hi_mem : U_hi ∈ Ioo (0 : ℝ) 1 :=
    ⟨lt_of_lt_of_le (by norm_num) hU_hi_ge_half, max_lt (by linarith) (by linarith)⟩
  have h1mU_le : 1 - U_hi ^ 2 ≤ 2 * δ := by
    have h1U : 1 - U_hi ≤ δ := by linarith [le_max_right ((max U_lo (1 / 2) + 1) / 2) (1 - δ)]
    calc 1 - U_hi ^ 2 = (1 - U_hi) * (1 + U_hi) := by ring
      _ ≤ δ * 2 := mul_le_mul h1U (by linarith [hU_hi_mem.2]) (by linarith [hU_hi_mem.1]) hδ_pos.le
      _ = 2 * δ := by ring
  have hF_hi : lam < F U_hi := by
    have hsq_pos := pb_one_sub_sq_pos ⟨by linarith [hU_hi_mem.1], hU_hi_mem.2⟩
    have hlam_sq : lam ^ 2 * (1 - U_hi ^ 2) < 1 / 4 := by
      calc lam ^ 2 * (1 - U_hi ^ 2) ≤ lam ^ 2 * (2 * δ) :=
            mul_le_mul_of_nonneg_left h1mU_le (sq_nonneg lam)
        _ = 2 * lam ^ 2 / (8 * (lam + 1) ^ 2 + 4) := by dsimp [δ]; ring
        _ < 1 / 4 := by rw [div_lt_div_iff₀ (by positivity) (by norm_num)]; nlinarith [hlam]
    have hprod_lt : lam * Real.sqrt (1 - U_hi ^ 2) < 1 / 2 := by
      rw [← Real.sqrt_sq hlam.le, ← Real.sqrt_mul (sq_nonneg lam)]
      calc Real.sqrt (lam ^ 2 * (1 - U_hi ^ 2)) < Real.sqrt ((1 / 2) ^ 2) :=
            Real.sqrt_lt_sqrt (mul_nonneg (sq_nonneg lam) hsq_pos.le) (by linarith)
        _ = 1 / 2 := Real.sqrt_sq (by norm_num)
    have hgt : lam < U_hi / Real.sqrt (1 - U_hi ^ 2) :=
      (lt_div_iff₀ (Real.sqrt_pos.mpr hsq_pos)).mpr (by linarith)
    exact hgt.trans_le (pbI0_mul_pbIPlus_ge_div_sqrt (pbKFn_spec hmu hmul hU_hi_mem).1
      hU_hi_ge_half hU_hi_mem.2)
  have hU_lo_lt_hi : U_lo < U_hi := (le_max_left U_lo (1 / 2)).trans_lt hU_hi_gt
  obtain ⟨U_star, hU_star_sub, hF_eq⟩ := intermediate_value_Ioo hU_lo_lt_hi.le
    (hF_cont.mono (Icc_subset_Ioo hU_lo_mem.1 hU_hi_mem.2)) ⟨hF_lo, hF_hi⟩
  have hU_star_mem : U_star ∈ Ioo (0 : ℝ) 1 :=
    ⟨hU_lo_mem.1.trans hU_star_sub.1, hU_star_sub.2.trans hU_hi_mem.2⟩
  obtain ⟨hk_star_mem, hratio_eq⟩ := pbKFn_spec hmu hmul hU_star_mem
  have hF_eq' : pbI0 (pbKFn mu lam U_star) U_star * pbIPlus (pbKFn mu lam U_star) U_star = lam :=
    hF_eq
  have hmu_eq : pbKFn mu lam U_star * pbI0 (pbKFn mu lam U_star) U_star *
      pbIMinus (pbKFn mu lam U_star) U_star = mu := by
    rw [pbRatio_def] at hratio_eq
    have hIp_ne := (pbIPlus_pos hk_star_mem hU_star_mem).ne'
    calc pbKFn mu lam U_star * pbI0 (pbKFn mu lam U_star) U_star *
            pbIMinus (pbKFn mu lam U_star) U_star
        = (pbKFn mu lam U_star * pbIMinus (pbKFn mu lam U_star) U_star /
              pbIPlus (pbKFn mu lam U_star) U_star) *
            (pbI0 (pbKFn mu lam U_star) U_star * pbIPlus (pbKFn mu lam U_star) U_star) := by
          field_simp [hIp_ne]
      _ = (mu / lam) * lam := by rw [hratio_eq, hF_eq']
      _ = mu := by field_simp [hlam.ne']
  exact ⟨pbKFn mu lam U_star, hk_star_mem, U_star, hU_star_mem, hF_eq', hmu_eq⟩

/-- Existence and uniqueness of quadrature parameters `(k, U) ∈ (0, 1)^2` for `0 < μ < λ`. -/
theorem existsUnique_pbParams {mu lam : ℝ} (hmu : 0 < mu) (hmul : mu < lam) :
    ∃! p : ℝ × ℝ, p.1 ∈ Ioo (0 : ℝ) 1 ∧ p.2 ∈ Ioo (0 : ℝ) 1 ∧
      pbI0 p.1 p.2 * pbIPlus p.1 p.2 = lam ∧ p.1 * pbI0 p.1 p.2 * pbIMinus p.1 p.2 = mu := by
  obtain ⟨k, hk, U, hU, hlam, hmu_eq⟩ := exists_pbParams hmu hmul
  refine ⟨(k, U), ⟨hk, hU, hlam, hmu_eq⟩, fun ⟨k', U'⟩ ⟨hk', hU', hlam', hmu'⟩ ↦ ?_⟩
  obtain ⟨rfl, rfl⟩ := pbParams_unique hk' hU' hk hU hlam' hmu' hlam hmu_eq
  rfl

end Papers.arxiv_2105_06626

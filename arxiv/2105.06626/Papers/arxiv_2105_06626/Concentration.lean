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

public import Papers.arxiv_2105_06626.SingleIonSolution

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Papers.arxiv_2105_06626.AsymptoticTheta
import TauCeti.Analysis.Calculus.Taylor.Basic

/-!
# Charge-Density Asymptotics, Thresholds, and Boundary Concentration

This module develops the far-field and near-field asymptotic expansions of the single-ion net
charge density `Papers.arxiv_2105_06626.singleIonDensity`, the critical threshold behavior of
`λ⁻¹ ρ_λ` and `λ⁻¹ (u_λ')²` at the boundary-layer scales `r_{p, α}^λ = 1 - p / λ ^ α`, and the
Dirac boundary concentration of both `λ⁻¹ ρ_λ` and `(2 λ)⁻¹ (u_λ')²` at `r = 1`.

## Main declarations

* `Papers.arxiv_2105_06626.densityFarFieldFirstCoeff`, `_def`, `_zero`, `_ge`, `_pos`, `_half`:
  repaired `λ⁻¹` far-field coefficient `2 π² sec² (π r / 2) + π³ r sec² (π r / 2) tan (π r / 2)`.
* `Papers.arxiv_2105_06626.densityFarField_uniform_bound`, `densityFarField_uniform_isBigO`,
  `corollary_2_3_a`, `tendsto_density_firstOrder`, `eq_2_12_counterexample`: uniform `O(1 / λ²)`
  far-field expansion `(2.12)` on compact `K ⊆ [0, 1)` and explicit counterexample at `r = 1 / 2`
  to the paper's formula omitting `r` on the `π³` term.
* `Papers.arxiv_2105_06626.singleIonDensity_pos`, `singleIonDensity_strictMonoOn`,
  `singleIonDensity_monotoneOn`, `derivWithin_sq_div_two_eq`, `derivWithin_sq_strictMonoOn`,
  `derivWithin_sq_monotoneOn`, `sSup_density_div_lam_Icc`, `sSup_derivWithin_sq_div_lam_Icc`:
  positivity, strict monotonicity on `[0, 1]`, and first-integral identity.
* `Papers.arxiv_2105_06626.corollary_2_3_b_gt_one`, `corollary_2_3_b_eq_one`,
  `corollary_2_3_b_lt_one`: near-field charge-density expansions `(2.13)` across `α > 1`, `α = 1`,
  and `0 < α < 1`.
* `Papers.arxiv_2105_06626.density_threshold_lt_half`, `sup_density_threshold_lt_half`,
  `density_threshold_eq_half`, `sup_density_threshold_eq_half`, `density_threshold_gt_half`,
  `sup_density_threshold_gt_half`, `derivSq_threshold_lt_half`, `sup_derivSq_threshold_lt_half`,
  `derivSq_threshold_eq_half`, `sup_derivSq_threshold_eq_half`, `derivSq_threshold_gt_half`,
  `sup_derivSq_threshold_gt_half`: critical threshold asymptotics at `α = 1 / 2`.
* `Papers.arxiv_2105_06626.singleIonDensity_integral_div_lam`,
  `singleIonDensity_integral_tail_tendsto`, `corollary_2_3_c_density`,
  `corollary_2_3_c_derivSq`, `corollary_2_3_c_deriv_sq`: Dirac concentration `(2.14)–(2.15)` at
  `r = 1`.

## Source correspondence

* ``, `(2.12)`, `(2.13)`, `(2.14)`, `(2.15)`, `(3.27)`, `(3.29)`, `(3.30)`,
  `(3.32)`, and the threshold assertions preceding `` in
  `Near_and_far_field_expansions_for_stationary_solutions_of_Poisson_Nernst_Planck_equations.tex`
  (`arXiv:2105.06626`).

## Formalization Notes

* In `(2.12)` and its proof (lines 472 and 728 of the compiled source for `arXiv:2105.06626`),
  the `λ⁻¹` bracket omits the factor `r` on the `π³` term, writing
  `2 π² sec² (π r / 2) + π³ sec² (π r / 2) tan (π r / 2)` instead of
  `2 π² sec² (π r / 2) + π³ r sec² (π r / 2) tan (π r / 2)`. Evaluating at `r = 1 / 2` on
  `singleIonSol` yields `λ (ρ_λ(1 / 2) - (π² / 2) sec² (π / 4)) → -(4 π² + π³)`, which differs
  from `-(4 π² + 2 π³)` required by the formula without `r`; `eq_2_12_counterexample` proves this
  refutation and `corollary_2_3_a` proves the sharp corrected expansion.
-/

@[expose] public section

open Asymptotics MeasureTheory Set Filter Topology
open scoped intervalIntegral

namespace Papers.arxiv_2105_06626

/-! ### Far-field expansion of `singleIonDensity` (`eq:2.12`) -/

/-- Repaired first-order (`λ⁻¹`) far-field coefficient
`2 π² sec² (π r / 2) + π³ r sec² (π r / 2) tan (π r / 2)` for `singleIonDensity` in `(2.12)`. -/
noncomputable def densityFarFieldFirstCoeff (r : ℝ) : ℝ :=
  2 * Real.pi ^ 2 * (Real.cos (Real.pi / 2 * r))⁻¹ ^ 2 +
    Real.pi ^ 3 * r * (Real.cos (Real.pi / 2 * r))⁻¹ ^ 2 * Real.tan (Real.pi / 2 * r)

theorem densityFarFieldFirstCoeff_def (r : ℝ) :
    densityFarFieldFirstCoeff r =
      2 * Real.pi ^ 2 * (Real.cos (Real.pi / 2 * r))⁻¹ ^ 2 +
        Real.pi ^ 3 * r * (Real.cos (Real.pi / 2 * r))⁻¹ ^ 2 * Real.tan (Real.pi / 2 * r) :=
  rfl

@[simp]
theorem densityFarFieldFirstCoeff_zero :
    densityFarFieldFirstCoeff 0 = 2 * Real.pi ^ 2 := by
  simp [densityFarFieldFirstCoeff_def]

private lemma cos_pos_of_mem_Ioo_pi_div_two {t : ℝ}
    (ht : t ∈ Ioo (-Real.pi / 2) (Real.pi / 2)) : 0 < Real.cos t :=
  Real.cos_pos_of_mem_Ioo ⟨by linarith [ht.1], ht.2⟩

private lemma cos_pi_div_two_mul_pos_of_Ico {r : ℝ} (hr : r ∈ Ico (0 : ℝ) 1) :
    0 < Real.cos (Real.pi / 2 * r) := by
  apply cos_pos_of_mem_Ioo_pi_div_two
  refine ⟨?_, ?_⟩ <;> nlinarith [Real.pi_pos, hr.1, hr.2]

/-- Uniform lower bound `2 π² ≤ densityFarFieldFirstCoeff r` for `r ∈ [0, 1)`. -/
theorem densityFarFieldFirstCoeff_ge {r : ℝ} (hr : r ∈ Ico (0 : ℝ) 1) :
    2 * Real.pi ^ 2 ≤ densityFarFieldFirstCoeff r := by
  have hcos_pos := cos_pi_div_two_mul_pos_of_Ico hr
  have hsec2_ge : 1 ≤ (Real.cos (Real.pi / 2 * r))⁻¹ ^ 2 :=
    one_le_pow₀ ((one_le_inv₀ hcos_pos).mpr (Real.cos_le_one _))
  have htan_nonneg : 0 ≤ Real.tan (Real.pi / 2 * r) :=
    Real.tan_nonneg_of_nonneg_of_le_pi_div_two
      (mul_nonneg Real.pi_div_two_pos.le hr.1) (by nlinarith [Real.pi_pos, hr.2])
  have hterm2_nonneg : 0 ≤ Real.pi ^ 3 * r * (Real.cos (Real.pi / 2 * r))⁻¹ ^ 2 *
      Real.tan (Real.pi / 2 * r) := by
    have hr0 : 0 ≤ r := hr.1
    positivity
  rw [densityFarFieldFirstCoeff_def]
  nlinarith [sq_nonneg Real.pi]

/-- Strict positivity `0 < densityFarFieldFirstCoeff r` for `r ∈ [0, 1)`. -/
theorem densityFarFieldFirstCoeff_pos {r : ℝ} (hr : r ∈ Ico (0 : ℝ) 1) :
    0 < densityFarFieldFirstCoeff r :=
  lt_of_lt_of_le (by positivity) (densityFarFieldFirstCoeff_ge hr)

/-- Exact evaluation `densityFarFieldFirstCoeff (1 / 2) = 4 π² + π³`. -/
theorem densityFarFieldFirstCoeff_half :
    densityFarFieldFirstCoeff (1 / 2) = 4 * Real.pi ^ 2 + Real.pi ^ 3 := by
  rw [densityFarFieldFirstCoeff_def, show Real.pi / 2 * (1 / 2 : ℝ) = Real.pi / 4 by ring]
  have hsec2 : (Real.cos (Real.pi / 4))⁻¹ ^ 2 = 2 := by
    rw [Real.cos_pi_div_four, inv_div, div_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  rw [hsec2, Real.tan_pi_div_four]
  ring

private lemma secSq_contDiffOn :
    ContDiffOn ℝ 2 (fun t : ℝ ↦ (Real.cos t)⁻¹ ^ 2) (Ioo (-Real.pi / 2) (Real.pi / 2)) :=
  ((Real.contDiff_cos.contDiffOn).inv fun _ ht ↦
    (cos_pos_of_mem_Ioo_pi_div_two ht).ne').pow 2

private lemma taylorWithinEval_secSq {t : ℝ} (ht : t ∈ Ioo (-Real.pi / 2) (Real.pi / 2))
    (y : ℝ) :
    taylorWithinEval (fun x ↦ (Real.cos x)⁻¹ ^ 2) 1 univ t y =
      (Real.cos t)⁻¹ ^ 2 + 2 * (Real.cos t)⁻¹ ^ 2 * Real.tan t * (y - t) := by
  rw [taylorWithinEval_succ, taylor_within_zero_eval, iteratedDerivWithin_univ,
    iteratedDeriv_one]
  have hc : Real.cos t ≠ 0 := (cos_pos_of_mem_Ioo_pi_div_two ht).ne'
  have hd := ((Real.hasDerivAt_cos t).inv hc).pow 2
  have hd_eq : deriv (fun x ↦ (Real.cos x)⁻¹ ^ 2) t = 2 * (Real.cos t)⁻¹ ^ 2 * Real.tan t := by
    change deriv (Real.cos⁻¹ ^ 2) t = _
    rw [hd.deriv, Real.tan_eq_sin_div_cos]
    simp only [Pi.inv_apply, Nat.cast_ofNat, Nat.add_one_sub_one, pow_one, neg_neg, inv_pow]
    field_simp [hc]
  simp only [Nat.cast_zero, zero_add, mul_one, Nat.factorial_zero, Nat.cast_one, inv_one,
    one_mul, pow_one, smul_eq_mul]
  rw [hd_eq]
  ring

private lemma secSq_taylor_bound {b : ℝ} (hb0 : 0 ≤ b) (hb1 : b < Real.pi / 2) :
    ∃ B ≥ 0, ∀ x₀ ∈ Icc 0 b, ∀ x ∈ Icc 0 b,
      |(Real.cos x)⁻¹ ^ 2 -
        ((Real.cos x₀)⁻¹ ^ 2 + 2 * (Real.cos x₀)⁻¹ ^ 2 * Real.tan x₀ * (x - x₀))| ≤
        B * |x - x₀| ^ 2 / 2 := by
  have hsub_oo : Icc 0 b ⊆ Ioo (-Real.pi / 2) (Real.pi / 2) := fun t ht ↦
    ⟨by linarith [Real.pi_pos, ht.1], ht.2.trans_lt hb1⟩
  have hc_within : ContinuousOn
      (iteratedDerivWithin 2 (fun x ↦ (Real.cos x)⁻¹ ^ 2) (Ioo (-Real.pi / 2) (Real.pi / 2)))
      (Ioo (-Real.pi / 2) (Real.pi / 2)) :=
    secSq_contDiffOn.continuousOn_iteratedDerivWithin (n := 2) (m := 2) le_rfl
      isOpen_Ioo.uniqueDiffOn
  have heq : EqOn
      (iteratedDerivWithin 2 (fun x ↦ (Real.cos x)⁻¹ ^ 2) (Ioo (-Real.pi / 2) (Real.pi / 2)))
      (iteratedDeriv 2 (fun x ↦ (Real.cos x)⁻¹ ^ 2)) (Ioo (-Real.pi / 2) (Real.pi / 2)) :=
    fun t ht ↦ iteratedDerivWithin_eq_iteratedDeriv isOpen_Ioo.uniqueDiffOn
      (secSq_contDiffOn.contDiffAt (isOpen_Ioo.mem_nhds ht)) ht
  obtain ⟨t₀, _, ht₀_max⟩ := isCompact_Icc.exists_isMaxOn ⟨0, left_mem_Icc.mpr hb0⟩
    (((hc_within.congr heq.symm).mono hsub_oo).abs)
  refine ⟨|iteratedDeriv 2 (fun x ↦ (Real.cos x)⁻¹ ^ 2) t₀|, abs_nonneg _,
    fun x₀ hx₀ x hx ↦ ?_⟩
  have hsub : uIcc x₀ x ⊆ Icc 0 b := uIcc_subset_Icc hx₀ hx
  have hstay := TauCeti.abs_sub_taylorWithinEval_le
    (f := fun t ↦ (Real.cos t)⁻¹ ^ 2) (n := 1)
    (M := |iteratedDeriv 2 (fun x ↦ (Real.cos x)⁻¹ ^ 2) t₀|) (x₀ := x₀) (x := x)
    (fun t ht ↦ secSq_contDiffOn.contDiffAt (isOpen_Ioo.mem_nhds (hsub_oo (hsub ht))))
    (fun t ht ↦ ht₀_max (hsub (uIoo_subset_uIcc_self ht)))
  rw [taylorWithinEval_secSq (hsub_oo hx₀)] at hstay
  simpa [Nat.factorial] using hstay

private lemma exists_mem_Ico_subset_Icc_of_isCompact {K : Set ℝ}
    (hK : IsCompact K) (hsub : K ⊆ Ico 0 1) :
    ∃ M ∈ Ico (0 : ℝ) 1, K ⊆ Icc 0 M := by
  rcases K.eq_empty_or_nonempty with rfl | hne
  · exact ⟨0, left_mem_Ico.mpr zero_lt_one, empty_subset _⟩
  · obtain ⟨M, hMK, hMmax⟩ := hK.exists_isMaxOn hne continuousOn_id
    exact ⟨M, hsub hMK, fun r hr ↦ ⟨(hsub hr).1, hMmax hr⟩⟩

private lemma eventually_abs_le_inv_pow {f : ℝ → ℝ} {n : ℕ}
    (hf : f =O[atTop] fun lam ↦ 1 / lam ^ n) :
    ∃ C ≥ 0, ∀ᶠ lam in atTop, |f lam| ≤ C / lam ^ n := by
  obtain ⟨C, hC⟩ := isBigO_iff.mp hf
  refine ⟨max C 0, le_max_right C 0, ?_⟩
  filter_upwards [hC, eventually_gt_atTop (0 : ℝ)] with lam hle hlam
  rw [Real.norm_eq_abs, Real.norm_of_nonneg (by positivity)] at hle
  calc
    |f lam| ≤ C * (1 / lam ^ n) := hle
    _ ≤ max C 0 * (1 / lam ^ n) := mul_le_mul_of_nonneg_right (le_max_left C 0) (by positivity)
    _ = max C 0 / lam ^ n := mul_one_div _ _

private lemma tan_nonneg_le_of_mem_Icc {b t : ℝ} (hb : b < Real.pi / 2) (ht : t ∈ Icc 0 b) :
    0 ≤ Real.tan t ∧ Real.tan t ≤ Real.tan b := by
  have hb0 : 0 ≤ b := ht.1.trans ht.2
  have hmono : MonotoneOn Real.tan (Ioo (-Real.pi / 2) (Real.pi / 2)) := by
    rw [neg_div]; exact Real.strictMonoOn_tan.monotoneOn
  refine ⟨?_, hmono ⟨by linarith [Real.pi_pos, ht.1], ht.2.trans_lt hb⟩
    ⟨by linarith [Real.pi_pos, hb0], hb⟩ ht.2⟩
  simpa using hmono ⟨by linarith [Real.pi_pos], Real.pi_div_two_pos⟩
    ⟨by linarith [Real.pi_pos, ht.1], ht.2.trans_lt hb⟩ ht.1

private lemma cos_inv_sq_le_of_mem_Icc {b t : ℝ} (hb : b < Real.pi / 2) (ht : t ∈ Icc 0 b) :
    (Real.cos t)⁻¹ ^ 2 ≤ (Real.cos b)⁻¹ ^ 2 := by
  have hcb_pos : 0 < Real.cos b :=
    cos_pos_of_mem_Ioo_pi_div_two ⟨by linarith [Real.pi_pos, ht.1, ht.2], hb⟩
  have hct_pos : 0 < Real.cos t :=
    cos_pos_of_mem_Ioo_pi_div_two ⟨by linarith [Real.pi_pos, ht.1], ht.2.trans_lt hb⟩
  have hle : Real.cos b ≤ Real.cos t :=
    Real.strictAntiOn_cos.antitoneOn
      ⟨ht.1, ht.2.trans (by linarith [hb, Real.pi_pos])⟩
      ⟨ht.1.trans ht.2, by linarith [hb, Real.pi_pos]⟩ ht.2
  exact pow_le_pow_left₀ (inv_nonneg.mpr hct_pos.le) (inv_anti₀ hcb_pos hle) 2

private lemma densityFarField_uniform_bound_Icc {M : ℝ} (hM : M ∈ Ico (0 : ℝ) 1)
    {u : ℝ → ℝ → ℝ} (hu : ∀ᶠ lam in atTop, IsSingleIonSol lam (u lam)) :
    ∃ C ≥ 0, ∀ᶠ lam in atTop, ∀ r ∈ Icc 0 M,
      |singleIonDensity lam (u lam) r -
        (Real.pi ^ 2 / 2 * (Real.cos (Real.pi / 2 * r))⁻¹ ^ 2 -
          densityFarFieldFirstCoeff r / lam)| ≤ C / lam ^ 2 := by
  let b : ℝ := Real.pi / 2 * M
  have hb0 : 0 ≤ b := mul_nonneg Real.pi_div_two_pos.le hM.1
  have hb1 : b < Real.pi / 2 := by dsimp only [b]; nlinarith [Real.pi_pos, hM.2]
  obtain ⟨B, hB, hTay⟩ := secSq_taylor_bound hb0 hb1
  obtain ⟨C₁, hC₁, hδ1⟩ :=
    eventually_abs_le_inv_pow (n := 1) (by simpa only [pow_one] using isBigO_singleIonDelta_inv)
  obtain ⟨C₁', hC₁', hδ_sub⟩ := eventually_abs_le_inv_pow singleIonDelta_sub_one_isBigO
  have hJ1_ev : ∀ᶠ lam in atTop,
      |lam * (singleIonChargeRatio lam (u lam) - Real.pi ^ 2 / 2)| ≤ 3 * Real.pi ^ 2 := by
    have hlt : ‖-2 * Real.pi ^ 2‖ < 3 * Real.pi ^ 2 := by
      rw [Real.norm_eq_abs, abs_mul, abs_neg, show |(2 : ℝ)| = 2 by norm_num,
        abs_of_nonneg (sq_nonneg Real.pi)]
      nlinarith [Real.pi_pos]
    exact ((tendsto_chargeRatio_firstOrder hu).norm.eventually (Iio_mem_nhds hlt)).mono
      fun _ h ↦ h.le
  have hJ2_ev : ∀ᶠ lam in atTop,
      |lam ^ 2 * (singleIonChargeRatio lam (u lam) -
        (Real.pi ^ 2 / 2 - 2 * Real.pi ^ 2 / lam))| ≤ 7 * Real.pi ^ 2 := by
    have hlt : ‖6 * Real.pi ^ 2‖ < 7 * Real.pi ^ 2 := by
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]; nlinarith [Real.pi_pos]
    exact ((tendsto_chargeRatio_secondOrder hu).norm.eventually (Iio_mem_nhds hlt)).mono
      fun _ h ↦ h.le
  have htb : 0 ≤ Real.tan b := (tan_nonneg_le_of_mem_Icc hb1 ⟨hb0, le_rfl⟩).1
  let K₁ : ℝ := Real.pi ^ 2 * B * C₁ ^ 2 / 4
  let K₂ : ℝ := 6 * Real.pi ^ 2 * (Real.cos b)⁻¹ ^ 2 * Real.tan b * C₁
  let K₃ : ℝ := Real.pi ^ 2 * (Real.cos b)⁻¹ ^ 2 * Real.tan b * C₁'
  let K₄ : ℝ := 7 * Real.pi ^ 2 * (Real.cos b)⁻¹ ^ 2
  refine ⟨K₁ + K₂ + K₃ + K₄, by positivity, ?_⟩
  filter_upwards [hu, eventually_gt_atTop (0 : ℝ), hδ1, hδ_sub, hJ1_ev, hJ2_ev]
    with lam hsol hlam h1 hsub1 hJ1 hJ2
  simp only [pow_one] at h1
  intro r hr
  have hr_Icc : r ∈ Icc (0 : ℝ) 1 := ⟨hr.1, hr.2.trans hM.2.le⟩
  have hθ := singleIonTheta_mem_Ioo hlam
  set t₀ : ℝ := Real.pi / 2 * r
  set t₁ : ℝ := singleIonTheta lam * r
  set δ : ℝ := singleIonDelta lam
  set J : ℝ := singleIonChargeRatio lam (u lam)
  set J₀ : ℝ := Real.pi ^ 2 / 2 - 2 * Real.pi ^ 2 / lam
  have ht₀ : t₀ ∈ Icc 0 b :=
    ⟨mul_nonneg Real.pi_div_two_pos.le hr.1, mul_le_mul_of_nonneg_left hr.2 Real.pi_div_two_pos.le⟩
  have ht₁ : t₁ ∈ Icc 0 b :=
    ⟨mul_nonneg hθ.1.le hr.1, (mul_le_mul_of_nonneg_right hθ.2.le hr.1).trans ht₀.2⟩
  have ht_diff : t₁ - t₀ = -δ * r := by dsimp only [t₁, t₀, δ]; rw [singleIonDelta_def]; ring
  have hJ_pos : 0 < J := hsol.singleIonChargeRatio_pos hlam
  have hJ_lt : J < Real.pi ^ 2 / 2 := hsol.singleIonChargeRatio_lt hlam
  have hdens : singleIonDensity lam (u lam) r = J * (Real.cos t₁)⁻¹ ^ 2 := by
    rw [hsol.singleIonDensity_eq_formula hlam hr_Icc]
    have hJe : J = 2 * singleIonTheta lam ^ 2 := hsol.singleIonChargeRatio_eq hlam
    rw [hJe]
  have hid : singleIonDensity lam (u lam) r -
      (Real.pi ^ 2 / 2 * (Real.cos t₀)⁻¹ ^ 2 - densityFarFieldFirstCoeff r / lam) =
      J * ((Real.cos t₁)⁻¹ ^ 2 -
        ((Real.cos t₀)⁻¹ ^ 2 + 2 * (Real.cos t₀)⁻¹ ^ 2 * Real.tan t₀ * (t₁ - t₀))) +
      (J - Real.pi ^ 2 / 2) * (2 * (Real.cos t₀)⁻¹ ^ 2 * Real.tan t₀ * (-δ * r)) +
      (Real.pi ^ 2 / 2) * (2 * (Real.cos t₀)⁻¹ ^ 2 * Real.tan t₀) * (Real.pi / lam - δ) * r +
      (J - J₀) * (Real.cos t₀)⁻¹ ^ 2 := by
    rw [hdens, densityFarFieldFirstCoeff_def]
    change J * (Real.cos t₁)⁻¹ ^ 2 -
        (Real.pi ^ 2 / 2 * (Real.cos t₀)⁻¹ ^ 2 -
          (2 * Real.pi ^ 2 * (Real.cos t₀)⁻¹ ^ 2 +
            Real.pi ^ 3 * r * (Real.cos t₀)⁻¹ ^ 2 * Real.tan t₀) / lam) = _
    rw [ht_diff]; dsimp only [J₀]; ring
  obtain ⟨hr0, _⟩ := hr
  have hr1 : r ≤ 1 := hr_Icc.2
  obtain ⟨htan0, htanb⟩ := tan_nonneg_le_of_mem_Icc hb1 ht₀
  have hcos_le := cos_inv_sq_le_of_mem_Icc hb1 ht₀
  have hJ1_bd : |J - Real.pi ^ 2 / 2| ≤ 3 * Real.pi ^ 2 / lam := by
    rw [abs_mul, abs_of_pos hlam] at hJ1; exact (le_div_iff₀' hlam).mpr hJ1
  have hJ2_bd : |J - J₀| ≤ 7 * Real.pi ^ 2 / lam ^ 2 := by
    rw [abs_mul, abs_of_pos (pow_pos hlam 2)] at hJ2; exact (le_div_iff₀' (pow_pos hlam 2)).mpr hJ2
  have hp1 : |J * ((Real.cos t₁)⁻¹ ^ 2 -
      ((Real.cos t₀)⁻¹ ^ 2 + 2 * (Real.cos t₀)⁻¹ ^ 2 * Real.tan t₀ * (t₁ - t₀)))| ≤
      K₁ / lam ^ 2 := by
    have hdiff_le : |t₁ - t₀| ≤ C₁ / lam := by
      rw [ht_diff, abs_mul, abs_neg, abs_of_nonneg hr0]
      simpa using mul_le_mul h1 hr1 hr0 (by positivity)
    rw [abs_mul, abs_of_pos hJ_pos]
    calc
      J * |(Real.cos t₁)⁻¹ ^ 2 - _| ≤ (Real.pi ^ 2 / 2) * (B * |t₁ - t₀| ^ 2 / 2) :=
        mul_le_mul hJ_lt.le (hTay t₀ ht₀ t₁ ht₁) (abs_nonneg _) (by positivity)
      _ ≤ (Real.pi ^ 2 / 2) * (B * (C₁ / lam) ^ 2 / 2) := by gcongr
      _ = K₁ / lam ^ 2 := by dsimp only [K₁]; ring
  have hp2 : |(J - Real.pi ^ 2 / 2) * (2 * (Real.cos t₀)⁻¹ ^ 2 * Real.tan t₀ * (-δ * r))| ≤
      K₂ / lam ^ 2 := by
    simp only [abs_mul, abs_neg, show |(2 : ℝ)| = 2 by norm_num,
      abs_of_nonneg (sq_nonneg ((Real.cos t₀)⁻¹)), abs_of_nonneg htan0, abs_of_nonneg hr0]
    calc
      |J - Real.pi ^ 2 / 2| * (2 * (Real.cos t₀)⁻¹ ^ 2 * Real.tan t₀ * (|δ| * r))
          ≤ (3 * Real.pi ^ 2 / lam) *
              (2 * (Real.cos b)⁻¹ ^ 2 * Real.tan b * ((C₁ / lam) * 1)) := by gcongr
      _ = K₂ / lam ^ 2 := by dsimp only [K₂]; ring
  have hp3 : |(Real.pi ^ 2 / 2) * (2 * (Real.cos t₀)⁻¹ ^ 2 * Real.tan t₀) *
      (Real.pi / lam - δ) * r| ≤ K₃ / lam ^ 2 := by
    have hδ_sym : |Real.pi / lam - δ| ≤ C₁' / lam ^ 2 := by simpa only [abs_sub_comm] using hsub1
    simp only [abs_mul, abs_of_pos (by positivity : 0 < Real.pi ^ 2 / 2),
      show |(2 : ℝ)| = 2 by norm_num, abs_of_nonneg (sq_nonneg ((Real.cos t₀)⁻¹)),
      abs_of_nonneg htan0, abs_of_nonneg hr0]
    calc
      Real.pi ^ 2 / 2 * (2 * (Real.cos t₀)⁻¹ ^ 2 * Real.tan t₀) * |Real.pi / lam - δ| * r
          ≤ Real.pi ^ 2 / 2 * (2 * (Real.cos b)⁻¹ ^ 2 * Real.tan b) * (C₁' / lam ^ 2) * 1 := by
            gcongr
      _ = K₃ / lam ^ 2 := by dsimp only [K₃]; ring
  have hp4 : |(J - J₀) * (Real.cos t₀)⁻¹ ^ 2| ≤ K₄ / lam ^ 2 := by
    rw [abs_mul, abs_of_nonneg (sq_nonneg ((Real.cos t₀)⁻¹))]
    calc
      |J - J₀| * (Real.cos t₀)⁻¹ ^ 2 ≤ (7 * Real.pi ^ 2 / lam ^ 2) * (Real.cos b)⁻¹ ^ 2 := by
        gcongr
      _ = K₄ / lam ^ 2 := by dsimp only [K₄]; ring
  rw [hid]
  set E₁ := J * ((Real.cos t₁)⁻¹ ^ 2 -
    ((Real.cos t₀)⁻¹ ^ 2 + 2 * (Real.cos t₀)⁻¹ ^ 2 * Real.tan t₀ * (t₁ - t₀)))
  set E₂ := (J - Real.pi ^ 2 / 2) * (2 * (Real.cos t₀)⁻¹ ^ 2 * Real.tan t₀ * (-δ * r))
  set E₃ := (Real.pi ^ 2 / 2) * (2 * (Real.cos t₀)⁻¹ ^ 2 * Real.tan t₀) * (Real.pi / lam - δ) * r
  set E₄ := (J - J₀) * (Real.cos t₀)⁻¹ ^ 2
  calc
    |E₁ + E₂ + E₃ + E₄| ≤ |E₁ + E₂ + E₃| + |E₄| := abs_add_le _ _
    _ ≤ |E₁ + E₂| + |E₃| + |E₄| := by linarith [abs_add_le (E₁ + E₂) E₃]
    _ ≤ |E₁| + |E₂| + |E₃| + |E₄| := by linarith [abs_add_le E₁ E₂]
    _ ≤ K₁ / lam ^ 2 + K₂ / lam ^ 2 + K₃ / lam ^ 2 + K₄ / lam ^ 2 :=
        add_le_add (add_le_add (add_le_add hp1 hp2) hp3) hp4
    _ = (K₁ + K₂ + K₃ + K₄) / lam ^ 2 := by ring

/-- Uniform pointwise `O(1 / λ ^ 2)` error bound for `singleIonDensity lam (u lam)` against
`(π ^ 2 / 2) sec² (π r / 2) - densityFarFieldFirstCoeff r / lam` on any compact subset
`K ⊆ [0, 1)`. -/
theorem densityFarField_uniform_bound {K : Set ℝ} (hK : IsCompact K) (hsub : K ⊆ Ico 0 1)
    {u : ℝ → ℝ → ℝ} (hu : ∀ᶠ lam in atTop, IsSingleIonSol lam (u lam)) :
    ∃ C ≥ 0, ∀ᶠ lam in atTop, ∀ r ∈ K,
      |singleIonDensity lam (u lam) r -
        (Real.pi ^ 2 / 2 * (Real.cos (Real.pi / 2 * r))⁻¹ ^ 2 -
          densityFarFieldFirstCoeff r / lam)| ≤ C / lam ^ 2 := by
  obtain ⟨M, hM, hKM⟩ := exists_mem_Ico_subset_Icc_of_isCompact hK hsub
  obtain ⟨C, hC, hbd⟩ := densityFarField_uniform_bound_Icc hM hu
  exact ⟨C, hC, hbd.mono fun lam h r hr ↦ h r (hKM hr)⟩

/-- Uniform `O(1 / λ ^ 2)` supremum error bound for `singleIonDensity` on any compact subset
`K ⊆ [0, 1)`. -/
theorem densityFarField_uniform_isBigO {K : Set ℝ} (hK : IsCompact K) (hsub : K ⊆ Ico 0 1)
    {u : ℝ → ℝ → ℝ} (hu : ∀ᶠ lam in atTop, IsSingleIonSol lam (u lam)) :
    (fun lam ↦ sSup ((fun r ↦ |singleIonDensity lam (u lam) r -
      (Real.pi ^ 2 / 2 * (Real.cos (Real.pi / 2 * r))⁻¹ ^ 2 -
        densityFarFieldFirstCoeff r / lam)|) '' K)) =O[atTop]
      fun lam ↦ 1 / lam ^ 2 := by
  obtain ⟨C, hC, hbd⟩ := densityFarField_uniform_bound hK hsub hu
  refine isBigO_iff.mpr ⟨C, ?_⟩
  filter_upwards [hbd, eventually_gt_atTop (0 : ℝ)] with lam hlam_bd hlam
  have hnn : 0 ≤ sSup ((fun r ↦ |singleIonDensity lam (u lam) r -
      (Real.pi ^ 2 / 2 * (Real.cos (Real.pi / 2 * r))⁻¹ ^ 2 -
        densityFarFieldFirstCoeff r / lam)|) '' K) :=
    Real.sSup_nonneg fun _ ⟨_, _, hy⟩ ↦ hy ▸ abs_nonneg _
  have hle : sSup ((fun r ↦ |singleIonDensity lam (u lam) r -
      (Real.pi ^ 2 / 2 * (Real.cos (Real.pi / 2 * r))⁻¹ ^ 2 -
        densityFarFieldFirstCoeff r / lam)|) '' K) ≤ C / lam ^ 2 :=
    Real.sSup_le (fun _ ⟨r, hr, hy⟩ ↦ hy ▸ hlam_bd r hr) (by positivity)
  rw [Real.norm_of_nonneg hnn, Real.norm_of_nonneg (by positivity), mul_one_div]
  exact hle

/-- Corrected far-field charge-density expansion `(2.12)`: on any compact subset `K ⊆ [0, 1)`,
`ρ_λ(r) = (π ^ 2 / 2) sec² (π r / 2) - densityFarFieldFirstCoeff r / lam * (1 + o lam r)` with
`sup_{r ∈ K} |o lam r| → 0` as `λ → ∞`. -/
theorem corollary_2_3_a {K : Set ℝ} (hK : IsCompact K) (hsub : K ⊆ Ico 0 1)
    {u : ℝ → ℝ → ℝ} (hu : ∀ᶠ lam in atTop, IsSingleIonSol lam (u lam)) :
    ∃ o : ℝ → ℝ → ℝ,
      Tendsto (fun lam ↦ sSup ((fun r ↦ |o lam r|) '' K)) atTop (𝓝 0) ∧
      ∀ᶠ lam in atTop, ∀ r ∈ K,
        singleIonDensity lam (u lam) r =
          Real.pi ^ 2 / 2 * (Real.cos (Real.pi / 2 * r))⁻¹ ^ 2 -
            densityFarFieldFirstCoeff r / lam * (1 + o lam r) := by
  obtain ⟨C, hC, hbd⟩ := densityFarField_uniform_bound hK hsub hu
  let o : ℝ → ℝ → ℝ := fun lam r ↦
    -lam * (singleIonDensity lam (u lam) r -
      (Real.pi ^ 2 / 2 * (Real.cos (Real.pi / 2 * r))⁻¹ ^ 2 -
        densityFarFieldFirstCoeff r / lam)) / densityFarFieldFirstCoeff r
  have ho_tend : Tendsto (fun lam ↦ sSup ((fun r ↦ |o lam r|) '' K)) atTop (𝓝 0) := by
    have h0 : Tendsto (fun lam : ℝ ↦ C / (2 * Real.pi ^ 2 * lam)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_id.const_mul_atTop (by positivity))
    refine squeeze_zero' (Eventually.of_forall fun _ ↦
      Real.sSup_nonneg fun _ ⟨_, _, hy⟩ ↦ hy ▸ abs_nonneg _) ?_ h0
    filter_upwards [hbd, eventually_gt_atTop (0 : ℝ)] with lam hlam_bd hlam
    refine Real.sSup_le ?_ (by positivity)
    rintro _ ⟨r, hr, rfl⟩
    have hge := densityFarFieldFirstCoeff_ge (hsub hr)
    have hpos := densityFarFieldFirstCoeff_pos (hsub hr)
    dsimp only [o]
    rw [abs_div, abs_mul, abs_neg, abs_of_pos hlam, abs_of_pos hpos]
    calc
      lam * |singleIonDensity lam (u lam) r - _| / densityFarFieldFirstCoeff r
          ≤ lam * (C / lam ^ 2) / (2 * Real.pi ^ 2) := by gcongr; exact hlam_bd r hr
      _ = C / (2 * Real.pi ^ 2 * lam) := by have hne : lam ≠ 0 := hlam.ne'; field_simp [hne]
  refine ⟨o, ho_tend, ?_⟩
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with lam hlam r hr
  have hc_ne := (densityFarFieldFirstCoeff_pos (hsub hr)).ne'
  have hlam_ne : lam ≠ 0 := hlam.ne'
  dsimp only [o]
  field_simp [hc_ne, hlam_ne]
  ring

/-- First-order far-field charge-density remainder limit at any `r ∈ [0, 1)`:
`lam * (singleIonDensity lam (u lam) r - π ^ 2 / 2 * (cos (π / 2 * r))⁻¹ ^ 2)` converges to
`-densityFarFieldFirstCoeff r` as `λ → ∞`. -/
theorem tendsto_density_firstOrder {u : ℝ → ℝ → ℝ}
    (hu : ∀ᶠ lam in atTop, IsSingleIonSol lam (u lam)) {r : ℝ} (hr : r ∈ Ico (0 : ℝ) 1) :
    Tendsto
      (fun lam ↦ lam * (singleIonDensity lam (u lam) r -
        Real.pi ^ 2 / 2 * (Real.cos (Real.pi / 2 * r))⁻¹ ^ 2))
      atTop (𝓝 (-densityFarFieldFirstCoeff r)) := by
  have hsub : ({r} : Set ℝ) ⊆ Ico 0 1 := singleton_subset_iff.mpr hr
  obtain ⟨C, _, hbd⟩ := densityFarField_uniform_bound isCompact_singleton hsub hu
  have hdiff : Tendsto
      (fun lam ↦ lam * (singleIonDensity lam (u lam) r -
        Real.pi ^ 2 / 2 * (Real.cos (Real.pi / 2 * r))⁻¹ ^ 2) +
        densityFarFieldFirstCoeff r)
      atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_ (tendsto_const_nhds.div_atTop tendsto_id :
      Tendsto (fun lam : ℝ ↦ C / lam) atTop (𝓝 0))
    filter_upwards [hbd, eventually_gt_atTop (0 : ℝ)] with lam hlam_bd hlam
    have hpt := hlam_bd r (mem_singleton r)
    have hne : lam ≠ 0 := hlam.ne'
    have hid : lam * (singleIonDensity lam (u lam) r -
        Real.pi ^ 2 / 2 * (Real.cos (Real.pi / 2 * r))⁻¹ ^ 2) + densityFarFieldFirstCoeff r =
        lam * (singleIonDensity lam (u lam) r -
          (Real.pi ^ 2 / 2 * (Real.cos (Real.pi / 2 * r))⁻¹ ^ 2 -
            densityFarFieldFirstCoeff r / lam)) := by
      field_simp [hne]; ring
    rw [Real.norm_eq_abs, hid, abs_mul, abs_of_pos hlam]
    calc
      lam * |singleIonDensity lam (u lam) r - _| ≤ lam * (C / lam ^ 2) := by gcongr
      _ = C / lam := by field_simp [hne]
  simpa using hdiff.sub_const (densityFarFieldFirstCoeff r)

/-- Counterexample refuting the paper's `(2.12)` formula without the factor `r` on the `π ^ 3`
term at `r = 1 / 2` on the canonical solution `singleIonSol`. -/
theorem eq_2_12_counterexample :
    Tendsto
      (fun lam ↦ lam * (singleIonDensity lam (singleIonSol lam) (1 / 2) -
        Real.pi ^ 2 / 2 * (Real.cos (Real.pi / 4))⁻¹ ^ 2))
      atTop (𝓝 (-(4 * Real.pi ^ 2 + Real.pi ^ 3))) ∧
    -(4 * Real.pi ^ 2 + Real.pi ^ 3) ≠ -(4 * Real.pi ^ 2 + 2 * Real.pi ^ 3) ∧
    ¬ ∃ o : ℝ → ℝ, Tendsto o atTop (𝓝 0) ∧
      ∀ᶠ lam in atTop,
        singleIonDensity lam (singleIonSol lam) (1 / 2) =
          Real.pi ^ 2 / 2 * (Real.cos (Real.pi / 2 * (1 / 2)))⁻¹ ^ 2 -
            (1 / lam) *
              (2 * Real.pi ^ 2 * (Real.cos (Real.pi / 2 * (1 / 2)))⁻¹ ^ 2 +
                Real.pi ^ 3 * (Real.cos (Real.pi / 2 * (1 / 2)))⁻¹ ^ 2 *
                  Real.tan (Real.pi / 2 * (1 / 2))) * (1 + o lam) := by
  have hsol : ∀ᶠ lam in atTop, IsSingleIonSol lam (singleIonSol lam) :=
    (eventually_gt_atTop (0 : ℝ)).mono fun _ hlam ↦ singleIonSol_isSingleIonSol hlam
  have hhalf : (1 / 2 : ℝ) ∈ Ico (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hlim_raw := tendsto_density_firstOrder hsol hhalf
  rw [densityFarFieldFirstCoeff_half] at hlim_raw
  have hlim : Tendsto
      (fun lam ↦ lam * (singleIonDensity lam (singleIonSol lam) (1 / 2) -
        Real.pi ^ 2 / 2 * (Real.cos (Real.pi / 4))⁻¹ ^ 2))
      atTop (𝓝 (-(4 * Real.pi ^ 2 + Real.pi ^ 3))) := by
    simpa only [show Real.pi / 2 * (1 / 2 : ℝ) = Real.pi / 4 by ring] using hlim_raw
  have hne : -(4 * Real.pi ^ 2 + Real.pi ^ 3) ≠ -(4 * Real.pi ^ 2 + 2 * Real.pi ^ 3) := by
    intro heq
    have hpi3 : Real.pi ^ 3 = 0 := by linarith
    exact (pow_pos Real.pi_pos 3).ne' hpi3
  refine ⟨hlim, hne, ?_⟩
  rintro ⟨o, ho, hev⟩
  have hsec2 : (Real.cos (Real.pi / 4))⁻¹ ^ 2 = 2 := by
    rw [Real.cos_pi_div_four, inv_div, div_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  have hlim_paper : Tendsto
      (fun lam ↦ lam * (singleIonDensity lam (singleIonSol lam) (1 / 2) -
        Real.pi ^ 2 / 2 * (Real.cos (Real.pi / 4))⁻¹ ^ 2))
      atTop (𝓝 (-(4 * Real.pi ^ 2 + 2 * Real.pi ^ 3))) := by
    have hadd : Tendsto (fun lam ↦ 1 + o lam) atTop (𝓝 1) := by
      simpa only [add_zero] using (tendsto_const_nhds (x := (1 : ℝ))).add ho
    have h1 : Tendsto (fun lam ↦ -(4 * Real.pi ^ 2 + 2 * Real.pi ^ 3) * (1 + o lam))
        atTop (𝓝 (-(4 * Real.pi ^ 2 + 2 * Real.pi ^ 3))) := by
      simpa only [mul_one] using hadd.const_mul (-(4 * Real.pi ^ 2 + 2 * Real.pi ^ 3))
    refine h1.congr' ?_
    filter_upwards [hev, eventually_gt_atTop (0 : ℝ)] with lam hlam_eq hlam
    rw [hlam_eq, show Real.pi / 2 * (1 / 2 : ℝ) = Real.pi / 4 by ring, hsec2, Real.tan_pi_div_four]
    have hlam_ne : lam ≠ 0 := hlam.ne'
    field_simp [hlam_ne]
    ring
  exact hne (tendsto_nhds_unique hlim hlim_paper)

/-! ### Monotonicity and energy relation on `[0, 1]` -/

/-- For `λ > 0`, `singleIonDensity lam u` is positive everywhere. -/
theorem singleIonDensity_pos {lam : ℝ} {u : ℝ → ℝ} (h : IsSingleIonSol lam u) (hlam : 0 < lam)
    (r : ℝ) : 0 < singleIonDensity lam u r := by
  rw [singleIonDensity_def]
  exact mul_pos (h.singleIonChargeRatio_pos hlam) (Real.exp_pos (-u r))

/-- For `λ > 0`, `singleIonDensity lam u` is strictly increasing on `[0, 1]`. -/
theorem singleIonDensity_strictMonoOn {lam : ℝ} {u : ℝ → ℝ}
    (h : IsSingleIonSol lam u) (hlam : 0 < lam) :
    StrictMonoOn (singleIonDensity lam u) (Icc 0 1) := by
  intro r₁ hr₁ r₂ hr₂ hlt
  rw [singleIonDensity_def, singleIonDensity_def]
  exact mul_lt_mul_of_pos_left (Real.exp_lt_exp.mpr (neg_lt_neg (h.strictAntiOn hlam hr₁ hr₂ hlt)))
    (h.singleIonChargeRatio_pos hlam)

/-- For `λ > 0`, `singleIonDensity lam u` is monotone on `[0, 1]`. -/
theorem singleIonDensity_monotoneOn {lam : ℝ} {u : ℝ → ℝ}
    (h : IsSingleIonSol lam u) (hlam : 0 < lam) :
    MonotoneOn (singleIonDensity lam u) (Icc 0 1) :=
  (singleIonDensity_strictMonoOn h hlam).monotoneOn

/-- Exact first-integral identity relating `(u')² / 2` to `ρ_λ - J_λ` on `[0, 1]`. -/
theorem derivWithin_sq_div_two_eq {lam : ℝ} {u : ℝ → ℝ} (h : IsSingleIonSol lam u)
    {r : ℝ} (hr : r ∈ Icc (0 : ℝ) 1) :
    (derivWithin u (Icc 0 1) r) ^ 2 / 2 =
      singleIonDensity lam u r - singleIonChargeRatio lam u := by
  rw [h.energy_identity hr, singleIonDensity_def]
  ring

/-- For `λ > 0`, `(derivWithin u (Icc 0 1) r) ^ 2` is strictly increasing on `[0, 1]`. -/
theorem derivWithin_sq_strictMonoOn {lam : ℝ} {u : ℝ → ℝ}
    (h : IsSingleIonSol lam u) (hlam : 0 < lam) :
    StrictMonoOn (fun r ↦ (derivWithin u (Icc 0 1) r) ^ 2) (Icc 0 1) := by
  intro r₁ hr₁ r₂ hr₂ hlt
  have hdens := singleIonDensity_strictMonoOn h hlam hr₁ hr₂ hlt
  have h1 := derivWithin_sq_div_two_eq h hr₁
  have h2 := derivWithin_sq_div_two_eq h hr₂
  linarith

/-- For `λ > 0`, `(derivWithin u (Icc 0 1) r) ^ 2` is monotone on `[0, 1]`. -/
theorem derivWithin_sq_monotoneOn {lam : ℝ} {u : ℝ → ℝ}
    (h : IsSingleIonSol lam u) (hlam : 0 < lam) :
    MonotoneOn (fun r ↦ (derivWithin u (Icc 0 1) r) ^ 2) (Icc 0 1) :=
  (derivWithin_sq_strictMonoOn h hlam).monotoneOn

/-- For `λ > 0` and `b ∈ [0, 1]`, the supremum of `λ⁻¹ ρ_λ` on `[0, b]` is attained at `b`. -/
theorem sSup_density_div_lam_Icc {lam : ℝ} {u : ℝ → ℝ}
    (h : IsSingleIonSol lam u) (hlam : 0 < lam) {b : ℝ} (hb : b ∈ Icc (0 : ℝ) 1) :
    sSup ((fun r ↦ singleIonDensity lam u r / lam) '' Icc 0 b) =
      singleIonDensity lam u b / lam := by
  refine IsGreatest.csSup_eq ⟨⟨b, ⟨hb.1, le_rfl⟩, rfl⟩, ?_⟩
  rintro _ ⟨r, hr, rfl⟩
  exact div_le_div_of_nonneg_right
    (singleIonDensity_monotoneOn h hlam ⟨hr.1, hr.2.trans hb.2⟩ hb hr.2) hlam.le

/-- For `λ > 0` and `b ∈ [0, 1]`, the supremum of `λ⁻¹ (u')²` on `[0, b]` is attained at `b`. -/
theorem sSup_derivWithin_sq_div_lam_Icc {lam : ℝ} {u : ℝ → ℝ}
    (h : IsSingleIonSol lam u) (hlam : 0 < lam) {b : ℝ} (hb : b ∈ Icc (0 : ℝ) 1) :
    sSup ((fun r ↦ (derivWithin u (Icc 0 1) r) ^ 2 / lam) '' Icc 0 b) =
      (derivWithin u (Icc 0 1) b) ^ 2 / lam := by
  refine IsGreatest.csSup_eq ⟨⟨b, ⟨hb.1, le_rfl⟩, rfl⟩, ?_⟩
  rintro _ ⟨r, hr, rfl⟩
  exact div_le_div_of_nonneg_right
    (derivWithin_sq_monotoneOn h hlam ⟨hr.1, hr.2.trans hb.2⟩ hb hr.2) hlam.le

/-! ### Near-field expansion of `singleIonDensity` (`eq:2.13`, `Corollary 2.3(b)`) -/

private noncomputable def nearFieldAngleDefect (p alpha lam : ℝ) : ℝ :=
  Real.pi / 2 - singleIonTheta lam * nearFieldPt p alpha lam

private lemma nearFieldAngleDefect_eq (p alpha lam : ℝ) :
    nearFieldAngleDefect p alpha lam =
      singleIonDelta lam * (1 - p / lam ^ alpha) + p * Real.pi / (2 * lam ^ alpha) := by
  rw [nearFieldAngleDefect, singleIonDelta_def, nearFieldPt_def]
  ring

private lemma nearFieldAngleDefect_pos_and_tendsto {p alpha : ℝ} (hp : 0 < p) (ha : 0 < alpha) :
    (∀ᶠ lam in atTop, 0 < nearFieldAngleDefect p alpha lam) ∧
      Tendsto (nearFieldAngleDefect p alpha) atTop (𝓝 0) := by
  refine ⟨?_, ?_⟩
  · filter_upwards [nearFieldPt_mem_Ioo hp ha, eventually_gt_atTop (0 : ℝ)] with lam hr hlam
    have hθ := singleIonTheta_mem_Ioo hlam
    rw [nearFieldAngleDefect]
    linarith [mul_lt_of_lt_one_right hθ.1 hr.2, hθ.2]
  · have hpt : Tendsto (nearFieldPt p alpha) atTop (𝓝 1) := by
      have hsub : Tendsto (fun lam : ℝ ↦ 1 - p / lam ^ alpha) atTop (𝓝 (1 - 0)) :=
        tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop (tendsto_rpow_atTop ha))
      simpa only [sub_zero] using hsub.congr fun lam ↦ (nearFieldPt_def p alpha lam).symm
    have hlim : Tendsto (fun lam ↦ Real.pi / 2 - singleIonTheta lam * nearFieldPt p alpha lam)
        atTop (𝓝 (Real.pi / 2 - Real.pi / 2 * 1)) :=
      tendsto_const_nhds.sub (tendsto_singleIonTheta_atTop.mul hpt)
    change Tendsto (fun lam ↦ Real.pi / 2 - singleIonTheta lam * nearFieldPt p alpha lam)
      atTop (𝓝 0)
    simpa only [mul_one, sub_self] using hlim

private lemma tendsto_sin_nearFieldAngleDefect_div {p alpha : ℝ} (hp : 0 < p) (ha : 0 < alpha) :
    Tendsto
      (fun lam ↦ Real.sin (nearFieldAngleDefect p alpha lam) / nearFieldAngleDefect p alpha lam)
      atTop (𝓝 1) := by
  obtain ⟨hpos, hzero⟩ := nearFieldAngleDefect_pos_and_tendsto hp ha
  have hslope : Tendsto (fun x : ℝ ↦ Real.sin x / x) (𝓝[>] 0) (𝓝 1) := by
    have hs := (Real.hasDerivAt_sin 0).tendsto_slope_zero_right
    simpa [slope_def_field, div_eq_inv_mul] using hs
  exact hslope.comp (tendsto_nhdsWithin_iff.mpr ⟨hzero, hpos⟩)

private lemma tendsto_lam_mul_singleIonDelta :
    Tendsto (fun lam ↦ lam * singleIonDelta lam) atTop (𝓝 Real.pi) := by
  obtain ⟨C, _, hbd⟩ := eventually_abs_le_inv_pow singleIonDelta_sub_one_isBigO
  have hdiff : Tendsto (fun lam ↦ lam * singleIonDelta lam - Real.pi) atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_ (tendsto_const_nhds.div_atTop tendsto_id :
      Tendsto (fun lam : ℝ ↦ C / lam) atTop (𝓝 0))
    filter_upwards [hbd, eventually_gt_atTop (0 : ℝ)] with lam hle hlam
    have hne : lam ≠ 0 := hlam.ne'
    have hid : lam * singleIonDelta lam - Real.pi = lam * (singleIonDelta lam - Real.pi / lam) := by
      field_simp [hne]
    rw [Real.norm_eq_abs, hid, abs_mul, abs_of_pos hlam]
    calc
      lam * |singleIonDelta lam - Real.pi / lam| ≤ lam * (C / lam ^ 2) := by gcongr
      _ = C / lam := by field_simp [hne]
  simpa using hdiff.add_const Real.pi

private lemma tendsto_density_nearField_ratio {p alpha : ℝ} (hp : 0 < p) (ha : 0 < alpha)
    {u : ℝ → ℝ → ℝ} (hu : ∀ᶠ lam in atTop, IsSingleIonSol lam (u lam))
    {L : ℝ} (hL : 0 < L) {g : ℝ → ℝ}
    (hg_pos : ∀ᶠ lam in atTop, 0 < g lam)
    (hg_lim : Tendsto (fun lam ↦ g lam * nearFieldAngleDefect p alpha lam) atTop (𝓝 L)) :
    Tendsto
      (fun lam ↦ singleIonDensity lam (u lam) (nearFieldPt p alpha lam) /
        (Real.pi ^ 2 / (2 * L ^ 2) * g lam ^ 2))
      atTop (𝓝 1) := by
  have hJ1 : Tendsto (fun lam ↦ singleIonChargeRatio lam (u lam) / (Real.pi ^ 2 / 2))
      atTop (𝓝 1) := by
    have hJ := (tendsto_singleIonChargeRatio_atTop hu).div_const (Real.pi ^ 2 / 2)
    rw [div_self (by positivity : Real.pi ^ 2 / 2 ≠ 0)] at hJ
    exact hJ
  have hratio_η : Tendsto (fun lam ↦ L / (g lam * nearFieldAngleDefect p alpha lam))
      atTop (𝓝 1) := by
    have hd := (tendsto_const_nhds (x := L)).div hg_lim hL.ne'
    rw [div_self hL.ne'] at hd
    exact hd
  have hsin := (tendsto_sin_nearFieldAngleDefect_div hp ha).inv₀ one_ne_zero
  have hprod := (hJ1.mul (hratio_η.pow 2)).mul (hsin.pow 2)
  simp only [one_pow, inv_one, mul_one] at hprod
  refine hprod.congr' ?_
  filter_upwards [hu, nearFieldPt_mem_Ioo hp ha, eventually_gt_atTop (0 : ℝ),
    (nearFieldAngleDefect_pos_and_tendsto hp ha).1, hg_pos] with lam hsol hr hlam hη hg
  rw [hsol.singleIonDensity_eq_formula hlam (Ioo_subset_Icc_self hr),
    hsol.singleIonChargeRatio_eq hlam]
  have harg : singleIonTheta lam * nearFieldPt p alpha lam =
      Real.pi / 2 - nearFieldAngleDefect p alpha lam := by
    rw [nearFieldAngleDefect]; ring
  rw [harg, Real.cos_pi_div_two_sub, ← hsol.singleIonChargeRatio_eq hlam]
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  have hLne : L ≠ 0 := hL.ne'
  have hηne : nearFieldAngleDefect p alpha lam ≠ 0 := hη.ne'
  have hgne : g lam ≠ 0 := hg.ne'
  field_simp [hpi, hLne, hηne, hgne]

private lemma exists_littleO_mul_of_tendsto_div_one {f m : ℝ → ℝ}
    (hm_pos : ∀ᶠ lam in atTop, 0 < m lam)
    (hlim : Tendsto (fun lam ↦ f lam / m lam) atTop (𝓝 1)) :
    ∃ o : ℝ → ℝ, Tendsto o atTop (𝓝 0) ∧ ∀ᶠ lam in atTop, f lam = m lam * (1 + o lam) := by
  refine ⟨fun lam ↦ f lam / m lam - 1, by simpa using hlim.sub_const 1, ?_⟩
  filter_upwards [hm_pos] with lam hm
  have hne : m lam ≠ 0 := hm.ne'
  field_simp [hne]
  ring

private lemma tendsto_nearFieldPt_sub (p : ℝ) {alpha : ℝ} (ha : 0 < alpha) :
    Tendsto (fun lam : ℝ ↦ 1 - p / lam ^ alpha) atTop (𝓝 1) := by
  simpa only [sub_zero] using (tendsto_const_nhds (x := (1 : ℝ))).sub
    (tendsto_const_nhds.div_atTop (tendsto_rpow_atTop ha))

/-- Near-field charge-density expansion `(2.13)` for `α > 1`:
`singleIonDensity lam (u lam) (nearFieldPt p alpha lam) = (lam ^ 2 / 2) * (1 + o lam)`. -/
theorem corollary_2_3_b_gt_one {p alpha : ℝ} (hp : 0 < p) (ha : 1 < alpha)
    {u : ℝ → ℝ → ℝ} (hu : ∀ᶠ lam in atTop, IsSingleIonSol lam (u lam)) :
    ∃ o : ℝ → ℝ, Tendsto o atTop (𝓝 0) ∧
      ∀ᶠ lam in atTop,
        singleIonDensity lam (u lam) (nearFieldPt p alpha lam) =
          (lam ^ 2 / 2) * (1 + o lam) := by
  have ha0 : 0 < alpha := zero_lt_one.trans ha
  have hη_lim : Tendsto (fun lam ↦ lam * nearFieldAngleDefect p alpha lam) atTop (𝓝 Real.pi) := by
    have hcomb := (tendsto_lam_mul_singleIonDelta.mul (tendsto_nearFieldPt_sub p ha0)).add
      (tendsto_const_nhds.div_atTop (tendsto_rpow_atTop (sub_pos.mpr ha)) :
        Tendsto (fun lam : ℝ ↦ p * Real.pi / 2 / lam ^ (alpha - 1)) atTop (𝓝 0))
    rw [mul_one, add_zero] at hcomb
    refine hcomb.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with lam hlam
    rw [nearFieldAngleDefect_eq, Real.rpow_sub hlam, Real.rpow_one]
    have hlam_ne : lam ≠ 0 := hlam.ne'
    have hrpow_ne : lam ^ alpha ≠ 0 := (Real.rpow_pos_of_pos hlam alpha).ne'
    field_simp [hlam_ne, hrpow_ne]
  have hratio := tendsto_density_nearField_ratio hp ha0 hu Real.pi_pos
    (eventually_gt_atTop (0 : ℝ)) hη_lim
  refine exists_littleO_mul_of_tendsto_div_one
    ((eventually_gt_atTop (0 : ℝ)).mono fun _ hlam ↦ by positivity) (hratio.congr' ?_)
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with lam _
  have hpi : Real.pi ^ 2 ≠ 0 := by positivity
  field_simp [hpi]

/-- Near-field charge-density expansion `(2.13)` for `α = 1`:
`singleIonDensity lam (u lam) (nearFieldPt p 1 lam) = (2 * lam ^ 2 / (p + 2) ^ 2) * (1 + o lam)`. -/
theorem corollary_2_3_b_eq_one {p : ℝ} (hp : 0 < p)
    {u : ℝ → ℝ → ℝ} (hu : ∀ᶠ lam in atTop, IsSingleIonSol lam (u lam)) :
    ∃ o : ℝ → ℝ, Tendsto o atTop (𝓝 0) ∧
      ∀ᶠ lam in atTop,
        singleIonDensity lam (u lam) (nearFieldPt p 1 lam) =
          (2 * lam ^ 2 / (p + 2) ^ 2) * (1 + o lam) := by
  have hη_lim : Tendsto (fun lam ↦ lam * nearFieldAngleDefect p 1 lam)
      atTop (𝓝 ((p + 2) * Real.pi / 2)) := by
    have h_inv : Tendsto (fun lam : ℝ ↦ 1 - p / lam) atTop (𝓝 1) := by
      simpa only [Real.rpow_one] using tendsto_nearFieldPt_sub p one_pos
    have hcomb := (tendsto_lam_mul_singleIonDelta.mul h_inv).add
      (tendsto_const_nhds (x := p * Real.pi / 2))
    rw [show Real.pi * 1 + p * Real.pi / 2 = (p + 2) * Real.pi / 2 by ring] at hcomb
    refine hcomb.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with lam hlam
    rw [nearFieldAngleDefect_eq, Real.rpow_one]
    have hlam_ne : lam ≠ 0 := hlam.ne'
    field_simp [hlam_ne]
  have hratio := tendsto_density_nearField_ratio hp one_pos hu
    (by positivity : 0 < (p + 2) * Real.pi / 2) (eventually_gt_atTop (0 : ℝ)) hη_lim
  refine exists_littleO_mul_of_tendsto_div_one
    ((eventually_gt_atTop (0 : ℝ)).mono fun _ hlam ↦ by positivity) (hratio.congr' ?_)
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with lam _
  have hpi : Real.pi ^ 2 ≠ 0 := by positivity
  have hp2 : (p + 2) ^ 2 ≠ 0 := by positivity
  field_simp [hpi, hp2]

/-- Near-field charge-density expansion `(2.13)` for `0 < α < 1`:
`singleIonDensity lam (u lam) (nearFieldPt p alpha lam) =`
`(2 * lam ^ (2 * alpha) / p ^ 2) * (1 + o lam)`. -/
theorem corollary_2_3_b_lt_one {p alpha : ℝ} (hp : 0 < p) (ha0 : 0 < alpha) (ha1 : alpha < 1)
    {u : ℝ → ℝ → ℝ} (hu : ∀ᶠ lam in atTop, IsSingleIonSol lam (u lam)) :
    ∃ o : ℝ → ℝ, Tendsto o atTop (𝓝 0) ∧
      ∀ᶠ lam in atTop,
        singleIonDensity lam (u lam) (nearFieldPt p alpha lam) =
          (2 * lam ^ (2 * alpha) / p ^ 2) * (1 + o lam) := by
  have hη_lim : Tendsto (fun lam ↦ lam ^ alpha * nearFieldAngleDefect p alpha lam)
      atTop (𝓝 (p * Real.pi / 2)) := by
    have h_inv_sub : Tendsto (fun lam : ℝ ↦ (1 : ℝ) / lam ^ (1 - alpha)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_rpow_atTop (sub_pos.mpr ha1))
    have hcomb := ((tendsto_lam_mul_singleIonDelta.mul h_inv_sub).mul
      (tendsto_nearFieldPt_sub p ha0)).add (tendsto_const_nhds (x := p * Real.pi / 2))
    rw [mul_zero, zero_mul, zero_add] at hcomb
    refine hcomb.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with lam hlam
    rw [nearFieldAngleDefect_eq, Real.rpow_sub hlam, Real.rpow_one]
    have hlam_ne : lam ≠ 0 := hlam.ne'
    have hrpow_ne : lam ^ alpha ≠ 0 := (Real.rpow_pos_of_pos hlam alpha).ne'
    field_simp [hlam_ne, hrpow_ne]
  have hg_pos : ∀ᶠ lam : ℝ in atTop, (0 : ℝ) < lam ^ alpha :=
    (eventually_gt_atTop (0 : ℝ)).mono fun _ hlam ↦ Real.rpow_pos_of_pos hlam alpha
  have hratio := tendsto_density_nearField_ratio hp ha0 hu
    (by positivity : 0 < p * Real.pi / 2) hg_pos hη_lim
  refine exists_littleO_mul_of_tendsto_div_one
    ((eventually_gt_atTop (0 : ℝ)).mono fun _ hlam ↦
      div_pos (mul_pos two_pos (Real.rpow_pos_of_pos hlam (2 * alpha))) (sq_pos_of_pos hp))
    (hratio.congr' ?_)
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with lam hlam
  have hsq : (lam ^ alpha) ^ 2 = lam ^ (2 * alpha) := by
    rw [← Real.rpow_natCast (lam ^ alpha) 2, ← Real.rpow_mul hlam.le, mul_comm]; norm_num
  rw [hsq]
  have hpi : Real.pi ^ 2 ≠ 0 := by positivity
  have hp2 : p ^ 2 ≠ 0 := by positivity
  field_simp [hpi, hp2]

/-! ### Critical threshold behavior at `α = 1 / 2` -/

/-- Subcritical density threshold (`0 < α < 1 / 2`): `λ⁻¹ ρ_λ(r_{p, α}^λ) → 0` as `λ → ∞`. -/
theorem density_threshold_lt_half {p alpha : ℝ} (hp : 0 < p) (ha0 : 0 < alpha)
    (ha1 : alpha < 1 / 2) {u : ℝ → ℝ → ℝ} (hu : ∀ᶠ lam in atTop, IsSingleIonSol lam (u lam)) :
    Tendsto (fun lam ↦ singleIonDensity lam (u lam) (nearFieldPt p alpha lam) / lam)
      atTop (𝓝 0) := by
  obtain ⟨o, ho, hev⟩ := corollary_2_3_b_lt_one hp ha0 (by linarith) hu
  have hinv : Tendsto (fun lam : ℝ ↦ 1 / lam ^ (1 - 2 * alpha)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_rpow_atTop (by linarith))
  have hpow := ((tendsto_const_nhds (x := 2 / p ^ 2)).mul hinv).mul
    ((tendsto_const_nhds (x := (1 : ℝ))).add ho)
  simp only [mul_zero, zero_mul] at hpow
  refine hpow.congr' ?_
  filter_upwards [hev, eventually_gt_atTop (0 : ℝ)] with lam hlam_eq hlam
  rw [hlam_eq, Real.rpow_sub hlam, Real.rpow_one]
  have hrpow_ne : lam ^ (2 * alpha) ≠ 0 := (Real.rpow_pos_of_pos hlam (2 * alpha)).ne'
  have hlam_ne : lam ≠ 0 := hlam.ne'
  have hp_ne : p ≠ 0 := hp.ne'
  field_simp [hrpow_ne, hlam_ne, hp_ne]

/-- Subcritical supremum density threshold (`0 < α < 1 / 2`):
`sup_{[0, r_{p, α}^λ]} λ⁻¹ ρ_λ → 0` as `λ → ∞`. -/
theorem sup_density_threshold_lt_half {p alpha : ℝ} (hp : 0 < p) (ha0 : 0 < alpha)
    (ha1 : alpha < 1 / 2) {u : ℝ → ℝ → ℝ} (hu : ∀ᶠ lam in atTop, IsSingleIonSol lam (u lam)) :
    Tendsto
      (fun lam ↦ sSup ((fun r ↦ singleIonDensity lam (u lam) r / lam) ''
        Icc 0 (nearFieldPt p alpha lam)))
      atTop (𝓝 0) := by
  refine (density_threshold_lt_half hp ha0 ha1 hu).congr' ?_
  filter_upwards [hu, nearFieldPt_mem_Ioo hp ha0, eventually_gt_atTop (0 : ℝ)]
    with lam hsol hr hlam
  exact (sSup_density_div_lam_Icc hsol hlam (Ioo_subset_Icc_self hr)).symm

/-- Critical density threshold (`α = 1 / 2`): `λ⁻¹ ρ_λ(r_{p, 1 / 2}^λ) → 2 / p ^ 2 ∈ (0, ∞)`. -/
theorem density_threshold_eq_half {p : ℝ} (hp : 0 < p)
    {u : ℝ → ℝ → ℝ} (hu : ∀ᶠ lam in atTop, IsSingleIonSol lam (u lam)) :
    Tendsto (fun lam ↦ singleIonDensity lam (u lam) (nearFieldPt p (1 / 2) lam) / lam)
      atTop (𝓝 (2 / p ^ 2)) := by
  obtain ⟨o, ho, hev⟩ :=
    corollary_2_3_b_lt_one hp (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1) hu
  have hlim : Tendsto (fun lam ↦ (2 / p ^ 2) * (1 + o lam)) atTop (𝓝 (2 / p ^ 2)) := by
    simpa using ((tendsto_const_nhds (x := (1 : ℝ))).add ho).const_mul (2 / p ^ 2)
  refine hlim.congr' ?_
  filter_upwards [hev, eventually_gt_atTop (0 : ℝ)] with lam hlam_eq hlam
  rw [hlam_eq, show (2 : ℝ) * (1 / 2 : ℝ) = 1 by norm_num, Real.rpow_one]
  have hlam_ne : lam ≠ 0 := hlam.ne'
  field_simp [hlam_ne]

/-- Critical supremum density threshold (`α = 1 / 2`):
`sup_{[0, r_{p, 1 / 2}^λ]} λ⁻¹ ρ_λ → 2 / p ^ 2`. -/
theorem sup_density_threshold_eq_half {p : ℝ} (hp : 0 < p)
    {u : ℝ → ℝ → ℝ} (hu : ∀ᶠ lam in atTop, IsSingleIonSol lam (u lam)) :
    Tendsto
      (fun lam ↦ sSup ((fun r ↦ singleIonDensity lam (u lam) r / lam) ''
        Icc 0 (nearFieldPt p (1 / 2) lam)))
      atTop (𝓝 (2 / p ^ 2)) := by
  refine (density_threshold_eq_half hp hu).congr' ?_
  filter_upwards [hu, nearFieldPt_mem_Ioo hp (by norm_num : (0 : ℝ) < 1 / 2),
    eventually_gt_atTop (0 : ℝ)] with lam hsol hr hlam
  exact (sSup_density_div_lam_Icc hsol hlam (Ioo_subset_Icc_self hr)).symm

private lemma eventually_one_add_ge_half {o : ℝ → ℝ} (ho : Tendsto o atTop (𝓝 0)) :
    ∀ᶠ lam in atTop, (1 / 2 : ℝ) ≤ 1 + o lam := by
  filter_upwards [ho.eventually (Ioi_mem_nhds (by norm_num : (-1 / 2 : ℝ) < 0))] with lam h
  linarith

/-- Supercritical density threshold (`α > 1 / 2`): `λ⁻¹ ρ_λ(r_{p, α}^λ) → +∞` as `λ → ∞`. -/
theorem density_threshold_gt_half {p alpha : ℝ} (hp : 0 < p) (ha : 1 / 2 < alpha)
    {u : ℝ → ℝ → ℝ} (hu : ∀ᶠ lam in atTop, IsSingleIonSol lam (u lam)) :
    Tendsto (fun lam ↦ singleIonDensity lam (u lam) (nearFieldPt p alpha lam) / lam)
      atTop atTop := by
  rcases lt_trichotomy alpha 1 with ha1 | rfl | ha1
  · obtain ⟨o, ho, hev⟩ := corollary_2_3_b_lt_one hp (by linarith) ha1 hu
    have hc : 0 < (2 / p ^ 2) * (1 / 2 : ℝ) := by positivity
    refine tendsto_atTop_mono' atTop ?_
      ((tendsto_rpow_atTop (by linarith : 0 < 2 * alpha - 1)).const_mul_atTop hc)
    filter_upwards [hev, eventually_one_add_ge_half ho, eventually_gt_atTop (0 : ℝ)]
      with lam hlam_eq ho_lam hlam
    rw [hlam_eq, Real.rpow_sub hlam, Real.rpow_one]
    have hpos_rpow : 0 < lam ^ (2 * alpha) := Real.rpow_pos_of_pos hlam (2 * alpha)
    calc
      ((2 / p ^ 2) * (1 / 2 : ℝ)) * (lam ^ (2 * alpha) / lam)
          = (2 * lam ^ (2 * alpha) / p ^ 2 / lam) * (1 / 2 : ℝ) := by ring
      _ ≤ (2 * lam ^ (2 * alpha) / p ^ 2 / lam) * (1 + o lam) :=
          mul_le_mul_of_nonneg_left ho_lam (by positivity)
      _ = 2 * lam ^ (2 * alpha) / p ^ 2 * (1 + o lam) / lam := by ring
  · obtain ⟨o, ho, hev⟩ := corollary_2_3_b_eq_one hp hu
    have hc : 0 < (2 / (p + 2) ^ 2) * (1 / 2 : ℝ) := by positivity
    refine tendsto_atTop_mono' atTop ?_ (tendsto_id.const_mul_atTop hc)
    filter_upwards [hev, eventually_one_add_ge_half ho, eventually_gt_atTop (0 : ℝ)]
      with lam hlam_eq ho_lam hlam
    rw [hlam_eq]
    have hne : lam ≠ 0 := hlam.ne'
    calc
      ((2 / (p + 2) ^ 2) * (1 / 2 : ℝ)) * lam
          ≤ ((2 / (p + 2) ^ 2) * (1 + o lam)) * lam := by gcongr
      _ = 2 * lam ^ 2 / (p + 2) ^ 2 * (1 + o lam) / lam := by field_simp [hne]
  · obtain ⟨o, ho, hev⟩ := corollary_2_3_b_gt_one hp ha1 hu
    refine tendsto_atTop_mono' atTop ?_ (tendsto_id.const_mul_atTop (by norm_num : (0 : ℝ) < 1 / 4))
    filter_upwards [hev, eventually_one_add_ge_half ho, eventually_gt_atTop (0 : ℝ)]
      with lam hlam_eq ho_lam hlam
    rw [hlam_eq]
    have hne : lam ≠ 0 := hlam.ne'
    calc
      (1 / 4 : ℝ) * lam = (1 / 2 : ℝ) * (1 / 2 : ℝ) * lam := by ring
      _ ≤ (1 / 2 : ℝ) * (1 + o lam) * lam := by gcongr
      _ = lam ^ 2 / 2 * (1 + o lam) / lam := by field_simp [hne]

/-- Supercritical supremum density threshold (`α > 1 / 2`):
`sup_{[0, r_{p, α}^λ]} λ⁻¹ ρ_λ → +∞` as `λ → ∞`. -/
theorem sup_density_threshold_gt_half {p alpha : ℝ} (hp : 0 < p) (ha : 1 / 2 < alpha)
    {u : ℝ → ℝ → ℝ} (hu : ∀ᶠ lam in atTop, IsSingleIonSol lam (u lam)) :
    Tendsto
      (fun lam ↦ sSup ((fun r ↦ singleIonDensity lam (u lam) r / lam) ''
        Icc 0 (nearFieldPt p alpha lam)))
      atTop atTop := by
  refine (density_threshold_gt_half hp ha hu).congr' ?_
  filter_upwards [hu, nearFieldPt_mem_Ioo hp (by linarith : 0 < alpha),
    eventually_gt_atTop (0 : ℝ)] with lam hsol hr hlam
  exact (sSup_density_div_lam_Icc hsol hlam (Ioo_subset_Icc_self hr)).symm

private lemma derivWithin_sq_div_lam_eq {lam : ℝ} {u : ℝ → ℝ} (h : IsSingleIonSol lam u)
    {r : ℝ} (hr : r ∈ Icc (0 : ℝ) 1) :
    (derivWithin u (Icc 0 1) r) ^ 2 / lam =
      2 * (singleIonDensity lam u r / lam) - 2 * singleIonChargeRatio lam u / lam := by
  have h1 := derivWithin_sq_div_two_eq h hr
  have hsq : (derivWithin u (Icc 0 1) r) ^ 2 =
      2 * singleIonDensity lam u r - 2 * singleIonChargeRatio lam u := by linarith
  rw [hsq]
  ring

private lemma tendsto_two_mul_chargeRatio_div_lam {u : ℝ → ℝ → ℝ}
    (hu : ∀ᶠ lam in atTop, IsSingleIonSol lam (u lam)) :
    Tendsto (fun lam ↦ 2 * singleIonChargeRatio lam (u lam) / lam) atTop (𝓝 0) := by
  refine squeeze_zero' ?_ ?_ (tendsto_const_nhds.div_atTop tendsto_id :
    Tendsto (fun lam : ℝ ↦ Real.pi ^ 2 / lam) atTop (𝓝 0))
  · filter_upwards [hu, eventually_gt_atTop (0 : ℝ)] with lam hsol hlam
    exact div_nonneg (mul_nonneg two_pos.le (hsol.singleIonChargeRatio_pos hlam).le) hlam.le
  · filter_upwards [hu, eventually_gt_atTop (0 : ℝ)] with lam hsol hlam
    exact div_le_div_of_nonneg_right (by linarith [hsol.singleIonChargeRatio_lt hlam]) hlam.le

/-- Subcritical gradient threshold (`0 < α < 1 / 2`):
`λ⁻¹ (u_λ'(r_{p, α}^λ))² → 0` as `λ → ∞`. -/
theorem derivSq_threshold_lt_half {p alpha : ℝ} (hp : 0 < p) (ha0 : 0 < alpha)
    (ha1 : alpha < 1 / 2) {u : ℝ → ℝ → ℝ} (hu : ∀ᶠ lam in atTop, IsSingleIonSol lam (u lam)) :
    Tendsto
      (fun lam ↦ (derivWithin (u lam) (Icc 0 1) (nearFieldPt p alpha lam)) ^ 2 / lam)
      atTop (𝓝 0) := by
  have hcomb : Tendsto
      (fun lam ↦ 2 * (singleIonDensity lam (u lam) (nearFieldPt p alpha lam) / lam) -
        2 * singleIonChargeRatio lam (u lam) / lam)
      atTop (𝓝 0) := by
    simpa using ((density_threshold_lt_half hp ha0 ha1 hu).const_mul 2).sub
      (tendsto_two_mul_chargeRatio_div_lam hu)
  refine hcomb.congr' ?_
  filter_upwards [hu, nearFieldPt_mem_Ioo hp ha0] with lam hsol hr
  exact (derivWithin_sq_div_lam_eq hsol (Ioo_subset_Icc_self hr)).symm

/-- Subcritical supremum gradient threshold (`0 < α < 1 / 2`):
`sup_{[0, r_{p, α}^λ]} λ⁻¹ (u_λ')² → 0` as `λ → ∞`. -/
theorem sup_derivSq_threshold_lt_half {p alpha : ℝ} (hp : 0 < p) (ha0 : 0 < alpha)
    (ha1 : alpha < 1 / 2) {u : ℝ → ℝ → ℝ} (hu : ∀ᶠ lam in atTop, IsSingleIonSol lam (u lam)) :
    Tendsto
      (fun lam ↦ sSup ((fun r ↦ (derivWithin (u lam) (Icc 0 1) r) ^ 2 / lam) ''
        Icc 0 (nearFieldPt p alpha lam)))
      atTop (𝓝 0) := by
  refine (derivSq_threshold_lt_half hp ha0 ha1 hu).congr' ?_
  filter_upwards [hu, nearFieldPt_mem_Ioo hp ha0, eventually_gt_atTop (0 : ℝ)]
    with lam hsol hr hlam
  exact (sSup_derivWithin_sq_div_lam_Icc hsol hlam (Ioo_subset_Icc_self hr)).symm

/-- Critical gradient threshold (`α = 1 / 2`):
`λ⁻¹ (u_λ'(r_{p, 1 / 2}^λ))² → 4 / p ^ 2 ∈ (0, ∞)` as `λ → ∞`. -/
theorem derivSq_threshold_eq_half {p : ℝ} (hp : 0 < p)
    {u : ℝ → ℝ → ℝ} (hu : ∀ᶠ lam in atTop, IsSingleIonSol lam (u lam)) :
    Tendsto
      (fun lam ↦ (derivWithin (u lam) (Icc 0 1) (nearFieldPt p (1 / 2) lam)) ^ 2 / lam)
      atTop (𝓝 (4 / p ^ 2)) := by
  have h2 := ((density_threshold_eq_half hp hu).const_mul 2).sub
    (tendsto_two_mul_chargeRatio_div_lam hu)
  have hcomb : Tendsto
      (fun lam ↦ 2 * (singleIonDensity lam (u lam) (nearFieldPt p (1 / 2) lam) / lam) -
        2 * singleIonChargeRatio lam (u lam) / lam)
      atTop (𝓝 (4 / p ^ 2)) := by
    simpa [show 2 * (2 / p ^ 2) - 0 = 4 / p ^ 2 by ring] using h2
  refine hcomb.congr' ?_
  filter_upwards [hu, nearFieldPt_mem_Ioo hp (by norm_num : (0 : ℝ) < 1 / 2)] with lam hsol hr
  exact (derivWithin_sq_div_lam_eq hsol (Ioo_subset_Icc_self hr)).symm

/-- Critical supremum gradient threshold (`α = 1 / 2`):
`sup_{[0, r_{p, 1 / 2}^λ]} λ⁻¹ (u_λ')² → 4 / p ^ 2`. -/
theorem sup_derivSq_threshold_eq_half {p : ℝ} (hp : 0 < p)
    {u : ℝ → ℝ → ℝ} (hu : ∀ᶠ lam in atTop, IsSingleIonSol lam (u lam)) :
    Tendsto
      (fun lam ↦ sSup ((fun r ↦ (derivWithin (u lam) (Icc 0 1) r) ^ 2 / lam) ''
        Icc 0 (nearFieldPt p (1 / 2) lam)))
      atTop (𝓝 (4 / p ^ 2)) := by
  refine (derivSq_threshold_eq_half hp hu).congr' ?_
  filter_upwards [hu, nearFieldPt_mem_Ioo hp (by norm_num : (0 : ℝ) < 1 / 2),
    eventually_gt_atTop (0 : ℝ)] with lam hsol hr hlam
  exact (sSup_derivWithin_sq_div_lam_Icc hsol hlam (Ioo_subset_Icc_self hr)).symm

/-- Supercritical gradient threshold (`α > 1 / 2`):
`λ⁻¹ (u_λ'(r_{p, α}^λ))² → +∞` as `λ → ∞`. -/
theorem derivSq_threshold_gt_half {p alpha : ℝ} (hp : 0 < p) (ha : 1 / 2 < alpha)
    {u : ℝ → ℝ → ℝ} (hu : ∀ᶠ lam in atTop, IsSingleIonSol lam (u lam)) :
    Tendsto
      (fun lam ↦ (derivWithin (u lam) (Icc 0 1) (nearFieldPt p alpha lam)) ^ 2 / lam)
      atTop atTop := by
  have h1 := (density_threshold_gt_half hp ha hu).const_mul_atTop two_pos
  have h2 : Tendsto (fun lam ↦ -(2 * singleIonChargeRatio lam (u lam) / lam)) atTop (𝓝 0) := by
    simpa only [neg_zero] using (tendsto_two_mul_chargeRatio_div_lam hu).neg
  have hcomb : Tendsto
      (fun lam ↦ 2 * (singleIonDensity lam (u lam) (nearFieldPt p alpha lam) / lam) -
        2 * singleIonChargeRatio lam (u lam) / lam)
      atTop atTop := by
    simpa only [sub_eq_add_neg] using h1.atTop_add h2
  refine hcomb.congr' ?_
  filter_upwards [hu, nearFieldPt_mem_Ioo hp (by linarith : 0 < alpha)] with lam hsol hr
  exact (derivWithin_sq_div_lam_eq hsol (Ioo_subset_Icc_self hr)).symm

/-- Supercritical supremum gradient threshold (`α > 1 / 2`):
`sup_{[0, r_{p, α}^λ]} λ⁻¹ (u_λ')² → +∞` as `λ → ∞`. -/
theorem sup_derivSq_threshold_gt_half {p alpha : ℝ} (hp : 0 < p) (ha : 1 / 2 < alpha)
    {u : ℝ → ℝ → ℝ} (hu : ∀ᶠ lam in atTop, IsSingleIonSol lam (u lam)) :
    Tendsto
      (fun lam ↦ sSup ((fun r ↦ (derivWithin (u lam) (Icc 0 1) r) ^ 2 / lam) ''
        Icc 0 (nearFieldPt p alpha lam)))
      atTop atTop := by
  refine (derivSq_threshold_gt_half hp ha hu).congr' ?_
  filter_upwards [hu, nearFieldPt_mem_Ioo hp (by linarith : 0 < alpha),
    eventually_gt_atTop (0 : ℝ)] with lam hsol hr hlam
  exact (sSup_derivWithin_sq_div_lam_Icc hsol hlam (Ioo_subset_Icc_self hr)).symm

/-! ### Dirac concentration at `r = 1` (`eq:2.14`, `eq:2.15`, `Corollary 2.3(c)`) -/

private lemma singleIonDensity_continuousOn {lam : ℝ} {u : ℝ → ℝ} (h : IsSingleIonSol lam u) :
    ContinuousOn (singleIonDensity lam u) (Icc 0 1) :=
  continuousOn_const.mul (Real.continuous_exp.comp_continuousOn h.continuousOn.neg)

private lemma intervalIntegral_density_sub {lam : ℝ} {u : ℝ → ℝ} (h : IsSingleIonSol lam u)
    {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) :
    ∫ r in a..b, singleIonDensity lam u r =
      derivWithin u (Icc 0 1) a - derivWithin u (Icc 0 1) b := by
  have hsub : Icc a b ⊆ Icc (0 : ℝ) 1 := fun x hx ↦ ⟨ha.trans hx.1, hx.2.trans hb⟩
  have hcont : ContinuousOn (fun r ↦ -derivWithin u (Icc 0 1) r) (Icc a b) :=
    ((h.contDiffOn.of_le one_le_two).continuousOn_derivWithin
      (uniqueDiffOn_Icc zero_lt_one) le_rfl |>.mono hsub).neg
  have hderiv : ∀ x ∈ Ioo a b,
      HasDerivAt (fun r ↦ -derivWithin u (Icc 0 1) r) (singleIonDensity lam u x) x := by
    intro x hx
    have hx_oo : x ∈ Ioo (0 : ℝ) 1 := ⟨ha.trans_lt hx.1, hx.2.trans_le hb⟩
    have hd := (h.hasDerivWithinAt_derivWithin (Ioo_subset_Icc_self hx_oo)).hasDerivAt
      (Icc_mem_nhds hx_oo.1 hx_oo.2)
    convert hd.neg using 1
    simp
  have hint : IntervalIntegrable (singleIonDensity lam u) volume a b := by
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le hab]
    exact ((singleIonDensity_continuousOn h).mono hsub).integrableOn_Icc
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab hcont hderiv hint
  linarith

/-- Total normalized charge conservation `(1.03)`: for `λ ≠ 0` and any `IsSingleIonSol lam u`,
`∫_0^1 (singleIonDensity lam u r / lam) dr = 1`. -/
theorem singleIonDensity_integral_div_lam {lam : ℝ} {u : ℝ → ℝ}
    (h : IsSingleIonSol lam u) (hlam : lam ≠ 0) :
    ∫ r in (0 : ℝ)..1, singleIonDensity lam u r / lam = 1 := by
  have hint := intervalIntegral_density_sub h le_rfl zero_le_one le_rfl
  rw [h.derivWithin_zero, h.derivWithin_one, zero_sub, neg_neg] at hint
  rw [intervalIntegral.integral_div, hint, div_self hlam]

/-- Boundary-layer mass concentration `(3.31)`–`(3.32)`: for any `κ ∈ (0, 1)`, the normalized
charge mass on `[1 - λ^(-κ), 1]` converges to `1` and on `[0, 1 - λ^(-κ)]` converges to `0`. -/
theorem singleIonDensity_integral_tail_tendsto {kappa : ℝ} (hk0 : 0 < kappa) (hk1 : kappa < 1)
    {u : ℝ → ℝ → ℝ} (hu : ∀ᶠ lam in atTop, IsSingleIonSol lam (u lam)) :
    Tendsto
      (fun lam ↦ ∫ r in (nearFieldPt 1 kappa lam)..1, singleIonDensity lam (u lam) r / lam)
      atTop (𝓝 1) ∧
    Tendsto
      (fun lam ↦ ∫ r in (0 : ℝ)..(nearFieldPt 1 kappa lam), singleIonDensity lam (u lam) r / lam)
      atTop (𝓝 0) := by
  obtain ⟨o, ho, hev⟩ := corollary_2_3_b_lt_one one_pos hk0 hk1 hu
  have hsq_zero : Tendsto
      (fun lam ↦ ((derivWithin (u lam) (Icc 0 1) (nearFieldPt 1 kappa lam)) / lam) ^ 2)
      atTop (𝓝 0) := by
    have hinv : Tendsto (fun lam : ℝ ↦ 1 / lam ^ (2 - 2 * kappa)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_rpow_atTop (by linarith))
    have hpow := ((tendsto_const_nhds (x := (4 : ℝ))).mul hinv).mul
      ((tendsto_const_nhds (x := (1 : ℝ))).add ho)
    have hJ : Tendsto (fun lam ↦ 2 * singleIonChargeRatio lam (u lam) / lam ^ 2) atTop (𝓝 0) :=
      ((tendsto_two_mul_chargeRatio_div_lam hu).div_atTop
        (tendsto_id : Tendsto (fun x : ℝ ↦ x) atTop atTop)).congr
          fun lam ↦ by simp only [id_eq]; ring
    simp only [mul_zero, zero_mul] at hpow
    have hcomb : Tendsto
        (fun lam ↦ 4 * (1 / lam ^ (2 - 2 * kappa)) * (1 + o lam) -
          2 * singleIonChargeRatio lam (u lam) / lam ^ 2)
        atTop (𝓝 0) := by
      simpa only [sub_zero] using hpow.sub hJ
    refine hcomb.congr' ?_
    filter_upwards [hu, hev, nearFieldPt_mem_Ioo one_pos hk0, eventually_gt_atTop (0 : ℝ)]
      with lam hsol hdens hr hlam
    have he := derivWithin_sq_div_two_eq hsol (Ioo_subset_Icc_self hr)
    have hlam_ne : lam ≠ 0 := hlam.ne'
    have hsq : ((derivWithin (u lam) (Icc 0 1) (nearFieldPt 1 kappa lam)) / lam) ^ 2 =
        2 * singleIonDensity lam (u lam) (nearFieldPt 1 kappa lam) / lam ^ 2 -
          2 * singleIonChargeRatio lam (u lam) / lam ^ 2 := by
      have h2 : (derivWithin (u lam) (Icc 0 1) (nearFieldPt 1 kappa lam)) ^ 2 =
          2 * singleIonDensity lam (u lam) (nearFieldPt 1 kappa lam) -
            2 * singleIonChargeRatio lam (u lam) := by linarith
      rw [div_pow, h2]; ring
    rw [hsq, hdens, Real.rpow_sub hlam, show (lam ^ (2 : ℝ)) = lam ^ 2 by norm_num]
    have hrpow_ne : lam ^ (2 * kappa) ≠ 0 := (Real.rpow_pos_of_pos hlam (2 * kappa)).ne'
    field_simp [hrpow_ne, hlam_ne]; ring
  have hderiv_zero : Tendsto
      (fun lam ↦ derivWithin (u lam) (Icc 0 1) (nearFieldPt 1 kappa lam) / lam)
      atTop (𝓝 0) := by
    refine tendsto_zero_iff_norm_tendsto_zero.mpr ?_
    have hsqrt := (Real.continuous_sqrt.continuousAt.tendsto.comp hsq_zero)
    rw [Real.sqrt_zero] at hsqrt
    exact hsqrt.congr fun lam ↦ by
      dsimp only [Function.comp_def]; rw [Real.norm_eq_abs, Real.sqrt_sq_eq_abs]
  have htail : Tendsto
      (fun lam ↦ ∫ r in (nearFieldPt 1 kappa lam)..1, singleIonDensity lam (u lam) r / lam)
      atTop (𝓝 1) := by
    have hlim : Tendsto
        (fun lam ↦ derivWithin (u lam) (Icc 0 1) (nearFieldPt 1 kappa lam) / lam + 1)
        atTop (𝓝 1) := by
      simpa using hderiv_zero.add_const 1
    refine hlim.congr' ?_
    filter_upwards [hu, nearFieldPt_mem_Ioo one_pos hk0, eventually_gt_atTop (0 : ℝ)]
      with lam hsol hr hlam
    have hftc := intervalIntegral_density_sub hsol hr.1.le hr.2.le le_rfl
    rw [hsol.derivWithin_one] at hftc
    rw [intervalIntegral.integral_div, hftc]
    have hne : lam ≠ 0 := hlam.ne'; field_simp [hne]; ring
  have hbulk : Tendsto
      (fun lam ↦ ∫ r in (0 : ℝ)..(nearFieldPt 1 kappa lam), singleIonDensity lam (u lam) r / lam)
      atTop (𝓝 0) := by
    have hlim : Tendsto
        (fun lam ↦ 1 - ∫ r in (nearFieldPt 1 kappa lam)..1, singleIonDensity lam (u lam) r / lam)
        atTop (𝓝 0) := by
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub htail
    refine hlim.congr' ?_
    filter_upwards [hu, nearFieldPt_mem_Ioo one_pos hk0, eventually_gt_atTop (0 : ℝ)]
      with lam hsol hr hlam
    have hftc := intervalIntegral_density_sub hsol le_rfl hr.1.le hr.2.le
    rw [hsol.derivWithin_zero, zero_sub] at hftc
    have hftc2 := intervalIntegral_density_sub hsol hr.1.le hr.2.le le_rfl
    rw [hsol.derivWithin_one] at hftc2
    rw [intervalIntegral.integral_div, intervalIntegral.integral_div, hftc, hftc2]
    have hne : lam ≠ 0 := hlam.ne'; field_simp [hne]; ring
  exact ⟨htail, hbulk⟩

private lemma intervalIntegrable_density_div_lam_mul {lam : ℝ} {u g : ℝ → ℝ}
    (h : IsSingleIonSol lam u) (hg : ContinuousOn g (Icc 0 1)) {a b : ℝ}
    (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) :
    IntervalIntegrable (fun r ↦ (singleIonDensity lam u r / lam) * g r) volume a b := by
  rw [intervalIntegrable_iff_integrableOn_Icc_of_le hab]
  exact ((((singleIonDensity_continuousOn h).div_const lam).mul hg).mono
    (Icc_subset_Icc ha hb)).integrableOn_Icc

/-- Dirac boundary concentration `(2.14)` of `λ⁻¹ ρ_λ` at `r = 1`:
for any continuous `h` on `[0, 1]`, `∫_0^1 (singleIonDensity lam (u lam) r / lam) * h r dr → h 1`
as `λ → ∞`. -/
theorem corollary_2_3_c_density {u : ℝ → ℝ → ℝ}
    (hu : ∀ᶠ lam in atTop, IsSingleIonSol lam (u lam))
    {h : ℝ → ℝ} (hh : ContinuousOn h (Icc 0 1)) :
    Tendsto
      (fun lam ↦ ∫ r in (0 : ℝ)..1, (singleIonDensity lam (u lam) r / lam) * h r)
      atTop (𝓝 (h 1)) := by
  have hk0 : (0 : ℝ) < 1 / 2 := by norm_num
  obtain ⟨_, hbulk⟩ := singleIonDensity_integral_tail_tendsto hk0 (by norm_num) hu
  obtain ⟨M₀, hM₀⟩ := isCompact_Icc.exists_bound_of_continuousOn hh
  let M : ℝ := max 1 (M₀ + |h 1|)
  have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hM_bound : ∀ r ∈ Icc (0 : ℝ) 1, |h r - h 1| ≤ M := fun r hr ↦
    (abs_sub _ _).trans (le_trans (add_le_add_left (hM₀ r hr) _) (le_max_right _ _))
  have ha_tend : Tendsto (nearFieldPt 1 (1 / 2)) atTop (𝓝 1) :=
    (tendsto_nearFieldPt_sub 1 hk0).congr fun lam ↦ (nearFieldPt_def 1 (1 / 2) lam).symm
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨δ, hδ, hδ_prop⟩ := Metric.tendsto_nhdsWithin_nhds.mp
    (hh 1 (right_mem_Icc.mpr zero_le_one)).tendsto (ε / 2) (half_pos hε)
  have ha_near : ∀ᶠ lam in atTop, 1 - nearFieldPt 1 (1 / 2) lam < δ := by
    filter_upwards [(Metric.tendsto_nhds.mp ha_tend) δ hδ,
      nearFieldPt_mem_Ioo one_pos hk0] with lam hd hr
    rwa [Real.dist_eq, abs_of_neg (sub_neg.mpr hr.2), neg_sub] at hd
  have hbulk_small : ∀ᶠ lam in atTop,
      ∫ r in (0 : ℝ)..(nearFieldPt 1 (1 / 2) lam),
        singleIonDensity lam (u lam) r / lam < ε / (2 * M) :=
    hbulk.eventually (Iio_mem_nhds (div_pos hε (mul_pos two_pos hM_pos)))
  filter_upwards [hu, nearFieldPt_mem_Ioo one_pos hk0, ha_near, hbulk_small,
    eventually_gt_atTop (0 : ℝ)] with lam hsol ha _ h_int_small hlam
  rw [Real.dist_eq]
  have htot := singleIonDensity_integral_div_lam hsol hlam.ne'
  have hh_sub : ContinuousOn (fun r ↦ h r - h 1) (Icc 0 1) := hh.sub continuousOn_const
  have hint_1 := intervalIntegrable_density_div_lam_mul hsol hh_sub le_rfl ha.1.le ha.2.le
  have hint_2 := intervalIntegrable_density_div_lam_mul hsol hh_sub ha.1.le ha.2.le le_rfl
  have hint_h := intervalIntegrable_density_div_lam_mul hsol hh le_rfl zero_le_one le_rfl
  have hint_c := intervalIntegrable_density_div_lam_mul hsol
    (continuousOn_const (c := h 1)) le_rfl zero_le_one le_rfl
  have hint_d1 := intervalIntegrable_density_div_lam_mul hsol
    (continuousOn_const (c := (1 : ℝ))) le_rfl ha.1.le ha.2.le
  have hint_d2 := intervalIntegrable_density_div_lam_mul hsol
    (continuousOn_const (c := (1 : ℝ))) ha.1.le ha.2.le le_rfl
  simp only [mul_one] at hint_d1 hint_d2
  have h_nn : ∀ r : ℝ, 0 ≤ singleIonDensity lam (u lam) r / lam := fun r ↦
    div_nonneg (singleIonDensity_pos hsol hlam r).le hlam.le
  have h_sub_eq :
      (∫ r in (0 : ℝ)..1, (singleIonDensity lam (u lam) r / lam) * h r) - h 1 =
        (∫ r in (0 : ℝ)..(nearFieldPt 1 (1 / 2) lam),
          (singleIonDensity lam (u lam) r / lam) * (h r - h 1)) +
        (∫ r in (nearFieldPt 1 (1 / 2) lam)..1,
          (singleIonDensity lam (u lam) r / lam) * (h r - h 1)) := by
    have hsplit : (fun r ↦ (singleIonDensity lam (u lam) r / lam) * (h r - h 1)) =
        fun r ↦ (singleIonDensity lam (u lam) r / lam) * h r -
          (singleIonDensity lam (u lam) r / lam) * h 1 := funext fun r ↦ by ring
    rw [intervalIntegral.integral_add_adjacent_intervals hint_1 hint_2, hsplit,
      intervalIntegral.integral_sub hint_h hint_c, intervalIntegral.integral_mul_const,
      htot, one_mul]
  have hp1 : |∫ r in (0 : ℝ)..(nearFieldPt 1 (1 / 2) lam),
      (singleIonDensity lam (u lam) r / lam) * (h r - h 1)| < ε / 2 := by
    have hmono := intervalIntegral.integral_mono_on ha.1.le hint_1.abs (hint_d1.const_mul M)
      (fun r hr ↦ by
        rw [abs_mul, abs_of_nonneg (h_nn r), mul_comm M]
        exact mul_le_mul_of_nonneg_left (hM_bound r ⟨hr.1, hr.2.trans ha.2.le⟩) (h_nn r))
    rw [intervalIntegral.integral_const_mul] at hmono
    calc
      _ ≤ M * ∫ r in (0 : ℝ)..(nearFieldPt 1 (1 / 2) lam),
          singleIonDensity lam (u lam) r / lam :=
        (intervalIntegral.abs_integral_le_integral_abs ha.1.le).trans hmono
      _ < M * (ε / (2 * M)) := mul_lt_mul_of_pos_left h_int_small hM_pos
      _ = ε / 2 := by field_simp [hM_pos.ne']
  have hp2 : |∫ r in (nearFieldPt 1 (1 / 2) lam)..1,
      (singleIonDensity lam (u lam) r / lam) * (h r - h 1)| ≤ ε / 2 := by
    have hmono := intervalIntegral.integral_mono_on ha.2.le hint_2.abs (hint_d2.const_mul (ε / 2))
      (fun r hr ↦ by
        have hd_lt : dist r 1 < δ := by
          rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hr.2), neg_sub]; linarith [hr.1]
        rw [abs_mul, abs_of_nonneg (h_nn r), mul_comm (ε / 2)]
        exact mul_le_mul_of_nonneg_left
          (by simpa [Real.dist_eq] using hδ_prop ⟨ha.1.le.trans hr.1, hr.2⟩ hd_lt :
            |h r - h 1| < ε / 2).le (h_nn r))
    rw [intervalIntegral.integral_const_mul] at hmono
    have htail_le :
        (∫ r in (nearFieldPt 1 (1 / 2) lam)..1, singleIonDensity lam (u lam) r / lam) ≤ 1 := by
      have h0_nn : 0 ≤ ∫ r in (0 : ℝ)..(nearFieldPt 1 (1 / 2) lam),
          singleIonDensity lam (u lam) r / lam :=
        intervalIntegral.integral_nonneg ha.1.le fun r _ ↦ h_nn r
      linarith [intervalIntegral.integral_add_adjacent_intervals hint_d1 hint_d2, htot]
    calc
      _ ≤ (ε / 2) * ∫ r in (nearFieldPt 1 (1 / 2) lam)..1,
          singleIonDensity lam (u lam) r / lam :=
        (intervalIntegral.abs_integral_le_integral_abs ha.2.le).trans hmono
      _ ≤ (ε / 2) * 1 := mul_le_mul_of_nonneg_left htail_le (half_pos hε).le
      _ = ε / 2 := mul_one _
  rw [h_sub_eq]
  exact (abs_add_le _ _).trans_lt (by linarith)

/-- Dirac boundary concentration `(2.15)` of `(2 λ)⁻¹ (u_λ')²` at `r = 1` using `derivWithin`:
for any continuous `h` on `[0, 1]`,
`∫_0^1 ((derivWithin (u lam) (Icc 0 1) r) ^ 2 / (2 * lam)) * h r dr → h 1` as `λ → ∞`. -/
theorem corollary_2_3_c_derivSq {u : ℝ → ℝ → ℝ}
    (hu : ∀ᶠ lam in atTop, IsSingleIonSol lam (u lam))
    {h : ℝ → ℝ} (hh : ContinuousOn h (Icc 0 1)) :
    Tendsto
      (fun lam ↦ ∫ r in (0 : ℝ)..1,
        ((derivWithin (u lam) (Icc 0 1) r) ^ 2 / (2 * lam)) * h r)
      atTop (𝓝 (h 1)) := by
  have hint_h : IntervalIntegrable h volume 0 1 := by
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le zero_le_one]; exact hh.integrableOn_Icc
  have hJ_lim : Tendsto
      (fun lam ↦ (singleIonChargeRatio lam (u lam) / lam) * ∫ r in (0 : ℝ)..1, h r)
      atTop (𝓝 0) := by
    have h1 : Tendsto (fun lam ↦ singleIonChargeRatio lam (u lam) / lam) atTop (𝓝 0) := by
      have hdiv := (tendsto_two_mul_chargeRatio_div_lam hu).div_const 2
      rw [zero_div] at hdiv
      exact hdiv.congr fun lam ↦ by ring
    simpa using h1.mul_const (∫ r in (0 : ℝ)..1, h r)
  have hcomb : Tendsto
      (fun lam ↦
        (∫ r in (0 : ℝ)..1, (singleIonDensity lam (u lam) r / lam) * h r) -
          (singleIonChargeRatio lam (u lam) / lam) * ∫ r in (0 : ℝ)..1, h r)
      atTop (𝓝 (h 1)) := by
    simpa using (corollary_2_3_c_density hu hh).sub hJ_lim
  refine hcomb.congr' ?_
  filter_upwards [hu, eventually_gt_atTop (0 : ℝ)] with lam hsol hlam
  have hint1 := intervalIntegrable_density_div_lam_mul hsol hh le_rfl zero_le_one le_rfl
  have hint2 := hint_h.const_mul (singleIonChargeRatio lam (u lam) / lam)
  have hcongr : ∫ r in (0 : ℝ)..1, ((derivWithin (u lam) (Icc 0 1) r) ^ 2 / (2 * lam)) * h r =
      ∫ r in (0 : ℝ)..1,
        ((singleIonDensity lam (u lam) r / lam) * h r -
          (singleIonChargeRatio lam (u lam) / lam) * h r) := by
    refine intervalIntegral.integral_congr fun r hr ↦ ?_
    rw [uIcc_of_le zero_le_one] at hr
    have he := derivWithin_sq_div_two_eq hsol hr
    have h2 : (derivWithin (u lam) (Icc 0 1) r) ^ 2 =
        2 * singleIonDensity lam (u lam) r - 2 * singleIonChargeRatio lam (u lam) := by linarith
    rw [h2]; have hlam_ne : lam ≠ 0 := hlam.ne'; field_simp [hlam_ne]
  rw [hcongr, intervalIntegral.integral_sub hint1 hint2, intervalIntegral.integral_const_mul]

/-- Dirac boundary concentration `(2.15)` of `(2 λ)⁻¹ (u_λ')²` at `r = 1` using ordinary
`deriv`: for any continuous `h` on `[0, 1]`,
`∫_0^1 ((deriv (u lam) r) ^ 2 / (2 * lam)) * h r dr → h 1` as `λ → ∞`. -/
theorem corollary_2_3_c_deriv_sq {u : ℝ → ℝ → ℝ}
    (hu : ∀ᶠ lam in atTop, IsSingleIonSol lam (u lam))
    {h : ℝ → ℝ} (hh : ContinuousOn h (Icc 0 1)) :
    Tendsto
      (fun lam ↦ ∫ r in (0 : ℝ)..1, ((deriv (u lam) r) ^ 2 / (2 * lam)) * h r)
      atTop (𝓝 (h 1)) := by
  refine (corollary_2_3_c_derivSq hu hh).congr fun lam ↦ ?_
  refine intervalIntegral.integral_congr_ae ?_
  filter_upwards [Measure.ae_ne volume (1 : ℝ)] with r hr1 hr_mem
  rw [uIoc_of_le zero_le_one] at hr_mem
  rw [derivWithin_Icc_eq_deriv ⟨hr_mem.1, lt_of_le_of_ne hr_mem.2 hr1⟩]

end Papers.arxiv_2105_06626

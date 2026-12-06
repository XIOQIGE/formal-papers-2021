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
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Asymptotic Expansions of the Single-Ion Parameter, Charge Ratio, and Integral

This module establishes quantitative small-argument Taylor bounds for `Real.tan` on `[0, 1 / 2]`
and derives the four-term asymptotic expansions as `λ → ∞` for the single-ion boundary defect
`Papers.arxiv_2105_06626.singleIonDelta`, the transcendental parameter
`Papers.arxiv_2105_06626.singleIonTheta`, the nonlocal charge ratio
`Papers.arxiv_2105_06626.singleIonChargeRatio`, and the normalizing exponential integral
`Papers.arxiv_2105_06626.singleIonIntegral`.

## Main declarations

* `Papers.arxiv_2105_06626.singleIonDelta`, `Papers.arxiv_2105_06626.singleIonDelta_def`,
  `Papers.arxiv_2105_06626.singleIonDelta_pos`,
  `Papers.arxiv_2105_06626.singleIonDelta_lt_pi_div_two`,
  `Papers.arxiv_2105_06626.tendsto_singleIonDelta_atTop`,
  `Papers.arxiv_2105_06626.tan_singleIonDelta_eq`: the boundary defect `δ_λ = π / 2 - θ_λ` and
  its transcendental fixed-point identity `tan δ_λ = (π - 2 δ_λ) / λ`.
* `Papers.arxiv_2105_06626.tan_sub_id_eq_integral`,
  `Papers.arxiv_2105_06626.le_tan_of_mem_Icc`,
  `Papers.arxiv_2105_06626.tan_le_two_mul_of_mem_Icc`,
  `Papers.arxiv_2105_06626.cube_div_three_le_tan_sub_id_of_mem_Icc`,
  `Papers.arxiv_2105_06626.tan_sub_id_le_four_div_three_mul_cube_of_mem_Icc`,
  `Papers.arxiv_2105_06626.tan_sub_id_sub_cube_div_three_nonneg_of_mem_Icc`,
  `Papers.arxiv_2105_06626.tan_sub_id_sub_cube_div_three_le_pow_five_of_mem_Icc`: integral
  representation and polynomial Taylor bounds for `Real.tan` on `[0, 1 / 2]`.
* `Papers.arxiv_2105_06626.isBigO_singleIonDelta_inv`,
  `Papers.arxiv_2105_06626.singleIonDelta_sub_one_isBigO`,
  `Papers.arxiv_2105_06626.singleIonDelta_sub_two_isBigO`,
  `Papers.arxiv_2105_06626.singleIonDelta_sub_three_isBigO`,
  `Papers.arxiv_2105_06626.singleIonTheta_sub_isBigO`: four-term `O(λ⁻⁴)` asymptotic expansions
  of `singleIonDelta` and `singleIonTheta`.
* `Papers.arxiv_2105_06626.singleIonChargeRatio_sub_isBigO`,
  `Papers.arxiv_2105_06626.tendsto_singleIonChargeRatio_atTop`,
  `Papers.arxiv_2105_06626.tendsto_chargeRatio_firstOrder`,
  `Papers.arxiv_2105_06626.tendsto_chargeRatio_secondOrder`,
  `Papers.arxiv_2105_06626.tendsto_chargeRatio_thirdOrder`,
  `Papers.arxiv_2105_06626.singleIonChargeRatio_expansion`,
  `Papers.arxiv_2105_06626.singleIonChargeRatio_squeezed_bounds`: four-term asymptotic
  expansion, successive remainder limits, and squeezed two-sided bounds for
  `singleIonChargeRatio`.
* `Papers.arxiv_2105_06626.singleIonIntegral_sub_isBigO`,
  `Papers.arxiv_2105_06626.singleIonIntegral_expansion`,
  `Papers.arxiv_2105_06626.tendsto_singleIonIntegral_atTop`: asymptotic expansion and
  divergence of `singleIonIntegral`.

## Source correspondence

* Equations `(1.11)`, `(2.01)`, `(3.03)`, `(6.02)`, `(6.03)`, `(6.05)`, `(6.07)`, `(6.09)`,
  `(6.10)`, Lemma `lma:3.1`, and Remark `rk-20-1111` in
  `Near_and_far_field_expansions_for_stationary_solutions_of_Poisson_Nernst_Planck_equations.tex`
  (`arXiv:2105.06626`).

## Formalization Notes

None.
-/

@[expose] public section

open Asymptotics MeasureTheory Set Filter Topology
open scoped intervalIntegral

namespace Papers.arxiv_2105_06626

/-! ### Boundary defect `singleIonDelta` and fixed-point relation -/

/-- The boundary defect `δ_λ = π / 2 - θ_λ` measuring the proximity of `singleIonTheta lam` to
`π / 2`. -/
noncomputable def singleIonDelta (lam : ℝ) : ℝ :=
  Real.pi / 2 - singleIonTheta lam

theorem singleIonDelta_def (lam : ℝ) :
    singleIonDelta lam = Real.pi / 2 - singleIonTheta lam :=
  rfl

/-- For every `λ : ℝ`, `singleIonDelta lam` is strictly positive. -/
theorem singleIonDelta_pos (lam : ℝ) : 0 < singleIonDelta lam :=
  sub_pos.mpr (singleIonTheta_lt_pi_div_two lam)

/-- For `λ > 0`, `singleIonDelta lam < π / 2`. -/
theorem singleIonDelta_lt_pi_div_two {lam : ℝ} (hlam : 0 < lam) :
    singleIonDelta lam < Real.pi / 2 := by
  rw [singleIonDelta_def]
  linarith [singleIonTheta_pos hlam]

/-- As `λ → ∞`, `singleIonDelta lam → 0`. -/
theorem tendsto_singleIonDelta_atTop :
    Tendsto singleIonDelta atTop (𝓝 0) := by
  have hfn : singleIonDelta = fun lam ↦ Real.pi / 2 - singleIonTheta lam :=
    funext singleIonDelta_def
  rw [hfn, show (0 : ℝ) = Real.pi / 2 - Real.pi / 2 by ring]
  exact tendsto_const_nhds.sub tendsto_singleIonTheta_atTop

/-- Transcendental fixed-point equation
`Real.tan (singleIonDelta lam) = (π - 2 * singleIonDelta lam) / λ` for `λ > 0`. -/
theorem tan_singleIonDelta_eq {lam : ℝ} (hlam : 0 < lam) :
    Real.tan (singleIonDelta lam) = (Real.pi - 2 * singleIonDelta lam) / lam := by
  rw [singleIonDelta_def, tan_pi_div_two_sub_singleIonTheta hlam]
  congr 1
  ring

/-! ### Quantitative Taylor bounds for `Real.tan` on `[0, 1 / 2]` -/

private lemma cos_pos_of_mem_Icc_half {x : ℝ} (hx : x ∈ Icc (0 : ℝ) (1 / 2)) :
    0 < Real.cos x :=
  Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos, hx.1], by linarith [Real.pi_gt_three, hx.2]⟩

private lemma cos_sq_ge_three_div_four_of_mem_Icc {x : ℝ} (hx : x ∈ Icc (0 : ℝ) (1 / 2)) :
    (3 : ℝ) / 4 ≤ Real.cos x ^ 2 := by
  have hc_half : Real.cos (1 / 2) ≤ Real.cos x :=
    Real.strictAntiOn_cos.antitoneOn
      ⟨hx.1, by linarith [Real.pi_gt_three, hx.2]⟩ ⟨by positivity, by linarith [Real.pi_gt_three]⟩
      hx.2
  have hc_six : Real.sqrt 3 / 2 ≤ Real.cos (1 / 2) := by
    rw [← Real.cos_pi_div_six]
    exact Real.strictAntiOn_cos.antitoneOn
      ⟨by positivity, by linarith [Real.pi_gt_three]⟩ ⟨by positivity, by linarith [Real.pi_pos]⟩
      (by linarith [Real.pi_gt_three])
  calc
    (3 : ℝ) / 4 = (Real.sqrt 3 / 2) ^ 2 := by rw [div_pow, Real.sq_sqrt (by norm_num)]; norm_num
    _ ≤ Real.cos x ^ 2 := pow_le_pow_left₀ (by positivity) (hc_six.trans hc_half) 2

private lemma tan_sq_le_one_div_three_of_mem_Icc {x : ℝ} (hx : x ∈ Icc (0 : ℝ) (1 / 2)) :
    Real.tan x ^ 2 ≤ 1 / 3 := by
  have hc_pos := cos_pos_of_mem_Icc_half hx
  have hc_sq := cos_sq_ge_three_div_four_of_mem_Icc hx
  have hid := Real.one_add_tan_sq_mul_cos_sq_eq_one hc_pos.ne'
  have h1 : 0 ≤ 1 + Real.tan x ^ 2 := by positivity
  nlinarith

private lemma continuousOn_tan_Icc {x : ℝ} (hx : x ∈ Icc (0 : ℝ) (1 / 2)) :
    ContinuousOn Real.tan (Icc 0 x) :=
  Real.continuousOn_tan.mono fun _ ht ↦
    (cos_pos_of_mem_Icc_half ⟨ht.1, ht.2.trans hx.2⟩).ne'

private lemma intervalIntegrable_tan_sq {x : ℝ} (hx : x ∈ Icc (0 : ℝ) (1 / 2)) :
    IntervalIntegrable (fun t ↦ Real.tan t ^ 2) volume 0 x := by
  rw [intervalIntegrable_iff_integrableOn_Icc_of_le hx.1]
  exact ((continuousOn_tan_Icc hx).pow 2).integrableOn_Icc

/-- Fundamental-theorem-of-calculus representation `tan x - x = ∫ t in 0..x, tan t ^ 2` for
`x ∈ [0, 1 / 2]`. -/
theorem tan_sub_id_eq_integral {x : ℝ} (hx : x ∈ Icc (0 : ℝ) (1 / 2)) :
    Real.tan x - x = ∫ t in (0 : ℝ)..x, Real.tan t ^ 2 := by
  have hcont : ContinuousOn (fun t ↦ Real.tan t - t) (Icc 0 x) :=
    (continuousOn_tan_Icc hx).sub continuousOn_id
  have hderiv : ∀ t ∈ Ioo 0 x, HasDerivAt (fun y ↦ Real.tan y - y) (Real.tan t ^ 2) t := by
    intro t ht
    have hc : Real.cos t ≠ 0 := (cos_pos_of_mem_Icc_half ⟨ht.1.le, ht.2.le.trans hx.2⟩).ne'
    have h1 : 1 / Real.cos t ^ 2 - 1 = Real.tan t ^ 2 := by
      rw [← Real.inv_one_add_tan_sq hc, one_div, inv_inv]
      ring
    rw [← h1]
    exact (Real.hasDerivAt_tan hc).sub (hasDerivAt_id t)
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hx.1 hcont hderiv
    (intervalIntegrable_tan_sq hx)
  simpa using hftc.symm

/-- For `x ∈ [0, 1 / 2]`, `x ≤ Real.tan x`. -/
theorem le_tan_of_mem_Icc {x : ℝ} (hx : x ∈ Icc (0 : ℝ) (1 / 2)) :
    x ≤ Real.tan x :=
  Real.le_tan hx.1 (by linarith [Real.pi_gt_three, hx.2])

/-- For `x ∈ [0, 1 / 2]`, `Real.tan x ≤ 2 * x`. -/
theorem tan_le_two_mul_of_mem_Icc {x : ℝ} (hx : x ∈ Icc (0 : ℝ) (1 / 2)) :
    Real.tan x ≤ 2 * x := by
  have hle : ∀ t ∈ Icc 0 x, Real.tan t ^ 2 ≤ (1 : ℝ) := fun t ht ↦
    (tan_sq_le_one_div_three_of_mem_Icc ⟨ht.1, ht.2.trans hx.2⟩).trans (by norm_num)
  have hmono := intervalIntegral.integral_mono_on hx.1 (intervalIntegrable_tan_sq hx)
    intervalIntegrable_const hle
  rw [← tan_sub_id_eq_integral hx, intervalIntegral.integral_const, sub_zero, smul_eq_mul,
    mul_one] at hmono
  linarith

/-- Lower cubic Taylor bound `x ^ 3 / 3 ≤ Real.tan x - x` on `[0, 1 / 2]`. -/
theorem cube_div_three_le_tan_sub_id_of_mem_Icc {x : ℝ} (hx : x ∈ Icc (0 : ℝ) (1 / 2)) :
    x ^ 3 / 3 ≤ Real.tan x - x := by
  have hle : ∀ t ∈ Icc 0 x, t ^ 2 ≤ Real.tan t ^ 2 := fun t ht ↦
    pow_le_pow_left₀ ht.1 (le_tan_of_mem_Icc ⟨ht.1, ht.2.trans hx.2⟩) 2
  have hmono := intervalIntegral.integral_mono_on hx.1
    ((continuous_pow 2).intervalIntegrable 0 x) (intervalIntegrable_tan_sq hx) hle
  rw [← tan_sub_id_eq_integral hx, integral_pow] at hmono
  linarith

/-- Upper cubic Taylor bound `Real.tan x - x ≤ 4 / 3 * x ^ 3` on `[0, 1 / 2]`. -/
theorem tan_sub_id_le_four_div_three_mul_cube_of_mem_Icc {x : ℝ} (hx : x ∈ Icc (0 : ℝ) (1 / 2)) :
    Real.tan x - x ≤ 4 / 3 * x ^ 3 := by
  have hle : ∀ t ∈ Icc 0 x, Real.tan t ^ 2 ≤ 4 * t ^ 2 := fun t ht ↦ by
    have ht_Icc : t ∈ Icc (0 : ℝ) (1 / 2) := ⟨ht.1, ht.2.trans hx.2⟩
    calc
      Real.tan t ^ 2 ≤ (2 * t) ^ 2 :=
        pow_le_pow_left₀ (ht.1.trans (le_tan_of_mem_Icc ht_Icc))
          (tan_le_two_mul_of_mem_Icc ht_Icc) 2
      _ = 4 * t ^ 2 := by ring
  have hmono := intervalIntegral.integral_mono_on hx.1 (intervalIntegrable_tan_sq hx)
    ((continuous_pow 2).const_mul 4 |>.intervalIntegrable 0 x) hle
  rw [← tan_sub_id_eq_integral hx, intervalIntegral.integral_const_mul, integral_pow] at hmono
  linarith

/-- Nonnegativity of the fifth-order tangent remainder `0 ≤ tan x - (x + x ^ 3 / 3)` on
`[0, 1 / 2]`. -/
theorem tan_sub_id_sub_cube_div_three_nonneg_of_mem_Icc {x : ℝ} (hx : x ∈ Icc (0 : ℝ) (1 / 2)) :
    0 ≤ Real.tan x - (x + x ^ 3 / 3) := by
  linarith [cube_div_three_le_tan_sub_id_of_mem_Icc hx]

/-- Fifth-order Taylor bound `tan x - (x + x ^ 3 / 3) ≤ x ^ 5` on `[0, 1 / 2]`. -/
theorem tan_sub_id_sub_cube_div_three_le_pow_five_of_mem_Icc {x : ℝ}
    (hx : x ∈ Icc (0 : ℝ) (1 / 2)) :
    Real.tan x - (x + x ^ 3 / 3) ≤ x ^ 5 := by
  have hint_tan := intervalIntegrable_tan_sq hx
  have hint_pow2 : IntervalIntegrable (fun t : ℝ ↦ t ^ 2) volume 0 x :=
    (continuous_pow 2).intervalIntegrable 0 x
  have hle : ∀ t ∈ Icc 0 x, Real.tan t ^ 2 - t ^ 2 ≤ 5 * t ^ 4 := fun t ht ↦ by
    have ht_Icc : t ∈ Icc (0 : ℝ) (1 / 2) := ⟨ht.1, ht.2.trans hx.2⟩
    have htan_ge := le_tan_of_mem_Icc ht_Icc
    have htan_le := tan_le_two_mul_of_mem_Icc ht_Icc
    have hcub := tan_sub_id_le_four_div_three_mul_cube_of_mem_Icc ht_Icc
    calc
      Real.tan t ^ 2 - t ^ 2 = (Real.tan t - t) * (Real.tan t + t) := by ring
      _ ≤ (4 / 3 * t ^ 3) * (3 * t) :=
        mul_le_mul hcub (by linarith) (by linarith [ht.1]) (by positivity [ht.1])
      _ = 4 * t ^ 4 := by ring
      _ ≤ 5 * t ^ 4 := by
        have ht4 : 0 ≤ t ^ 4 := by positivity
        linarith
  have hmono := intervalIntegral.integral_mono_on hx.1 (hint_tan.sub hint_pow2)
    ((continuous_pow 4).const_mul 5 |>.intervalIntegrable 0 x) hle
  rw [intervalIntegral.integral_sub hint_tan hint_pow2, ← tan_sub_id_eq_integral hx,
    integral_pow, intervalIntegral.integral_const_mul, integral_pow] at hmono
  linarith

/-! ### Four-term asymptotic expansion of `singleIonDelta` and `singleIonTheta` -/

private lemma eventually_singleIonDelta_mem_Icc_half :
    ∀ᶠ lam in atTop, singleIonDelta lam ∈ Icc (0 : ℝ) (1 / 2) := by
  filter_upwards [tendsto_singleIonDelta_atTop.eventually
    (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))] with lam hlt
  exact ⟨(singleIonDelta_pos lam).le, le_of_lt hlt⟩

private lemma singleIonDelta_le_pi_div_lam {lam : ℝ} (hlam : 0 < lam) :
    singleIonDelta lam ≤ Real.pi / lam := by
  have hδ_pos := singleIonDelta_pos lam
  have hle := Real.le_tan hδ_pos.le (singleIonDelta_lt_pi_div_two hlam)
  rw [tan_singleIonDelta_eq hlam] at hle
  exact hle.trans (div_le_div_of_nonneg_right (by linarith) hlam.le)

private lemma inv_pow_le_inv_pow_of_le {lam : ℝ} (hlam1 : 1 ≤ lam) {m n : ℕ} (hmn : m ≤ n) :
    1 / lam ^ n ≤ 1 / lam ^ m :=
  one_div_le_one_div_of_le (pow_pos (zero_lt_one.trans_le hlam1) m) (pow_le_pow_right₀ hlam1 hmn)

private lemma isBigO_inv_pow_of_le {m n : ℕ} (hmn : m ≤ n) :
    (fun lam : ℝ ↦ 1 / lam ^ n) =O[atTop] fun lam ↦ 1 / lam ^ m := by
  refine isBigO_iff.mpr ⟨1, ?_⟩
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with lam hlam1
  have hlam : 0 < lam := zero_lt_one.trans_le hlam1
  rw [one_mul, Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
  exact inv_pow_le_inv_pow_of_le hlam1 hmn

private lemma eventually_abs_le_of_isBigO_inv_pow {f : ℝ → ℝ} {n : ℕ}
    (hf : f =O[atTop] fun lam ↦ 1 / lam ^ n) :
    ∃ K ≥ 0, ∀ᶠ lam in atTop, |f lam| ≤ K * (1 / lam ^ n) := by
  obtain ⟨C, hC⟩ := isBigO_iff.mp hf
  refine ⟨max C 0, le_max_right C 0, ?_⟩
  filter_upwards [hC, eventually_gt_atTop (0 : ℝ)] with lam hle hlam
  rw [Real.norm_eq_abs, Real.norm_of_nonneg (by positivity)] at hle
  exact hle.trans (mul_le_mul_of_nonneg_right (le_max_left C 0) (by positivity))

/-- `singleIonDelta lam` is `O(1 / lam)` as `lam → ∞`. -/
theorem isBigO_singleIonDelta_inv :
    singleIonDelta =O[atTop] fun lam ↦ 1 / lam := by
  refine isBigO_iff.mpr ⟨Real.pi, ?_⟩
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with lam hlam
  rw [Real.norm_of_nonneg (singleIonDelta_pos lam).le, Real.norm_of_nonneg (by positivity),
    mul_one_div]
  exact singleIonDelta_le_pi_div_lam hlam

/-- First-order remainder bound `singleIonDelta lam - π / lam = O(1 / lam ^ 2)` as `lam → ∞`. -/
theorem singleIonDelta_sub_one_isBigO :
    (fun lam ↦ singleIonDelta lam - Real.pi / lam) =O[atTop] fun lam ↦ 1 / lam ^ 2 := by
  refine isBigO_iff.mpr ⟨2 * Real.pi + 4 / 3 * Real.pi ^ 3, ?_⟩
  filter_upwards [eventually_ge_atTop (1 : ℝ), eventually_singleIonDelta_mem_Icc_half]
    with lam hlam1 hδ_mem
  have hlam : 0 < lam := zero_lt_one.trans_le hlam1
  let δ := singleIonDelta lam
  have hδ_pos : 0 ≤ δ := hδ_mem.1
  have hδ_le : δ ≤ Real.pi / lam := singleIonDelta_le_pi_div_lam hlam
  have hid : δ - Real.pi / lam = -(2 * δ / lam) - (Real.tan δ - δ) := by
    have htan_eq : Real.tan δ = Real.pi / lam - 2 * δ / lam := by
      dsimp only [δ]
      rw [tan_singleIonDelta_eq hlam, sub_div]
    linarith
  have h1 : |-(2 * δ / lam)| ≤ 2 * Real.pi * (1 / lam ^ 2) := by
    rw [abs_neg, abs_div, abs_mul, abs_of_pos hlam, abs_of_nonneg hδ_pos,
      show |(2 : ℝ)| = 2 by norm_num]
    calc
      2 * δ / lam ≤ 2 * (Real.pi / lam) / lam := by gcongr
      _ = 2 * Real.pi * (1 / lam ^ 2) := by ring
  have h2 : |Real.tan δ - δ| ≤ 4 / 3 * Real.pi ^ 3 * (1 / lam ^ 2) := by
    rw [abs_of_nonneg (sub_nonneg.mpr (le_tan_of_mem_Icc hδ_mem))]
    calc
      Real.tan δ - δ ≤ 4 / 3 * δ ^ 3 := tan_sub_id_le_four_div_three_mul_cube_of_mem_Icc hδ_mem
      _ ≤ 4 / 3 * (Real.pi / lam) ^ 3 := by gcongr
      _ = 4 / 3 * Real.pi ^ 3 * (1 / lam ^ 3) := by ring
      _ ≤ 4 / 3 * Real.pi ^ 3 * (1 / lam ^ 2) :=
        mul_le_mul_of_nonneg_left (inv_pow_le_inv_pow_of_le hlam1 (by omega)) (by positivity)
  rw [Real.norm_eq_abs, Real.norm_of_nonneg (by positivity)]
  change |δ - Real.pi / lam| ≤ _
  rw [hid]
  calc
    |-(2 * δ / lam) - (Real.tan δ - δ)|
        ≤ |-(2 * δ / lam)| + |Real.tan δ - δ| := abs_sub _ _
    _ ≤ 2 * Real.pi * (1 / lam ^ 2) + 4 / 3 * Real.pi ^ 3 * (1 / lam ^ 2) := add_le_add h1 h2
    _ = (2 * Real.pi + 4 / 3 * Real.pi ^ 3) * (1 / lam ^ 2) := by ring

/-- Second-order remainder bound
`singleIonDelta lam - (π / lam - 2 * π / lam ^ 2) = O(1 / lam ^ 3)` as `lam → ∞`. -/
theorem singleIonDelta_sub_two_isBigO :
    (fun lam ↦ singleIonDelta lam - (Real.pi / lam - 2 * Real.pi / lam ^ 2)) =O[atTop]
      fun lam ↦ 1 / lam ^ 3 := by
  obtain ⟨K₁, hK₁_nn, hC₁⟩ := eventually_abs_le_of_isBigO_inv_pow singleIonDelta_sub_one_isBigO
  refine isBigO_iff.mpr ⟨2 * K₁ + 4 / 3 * Real.pi ^ 3, ?_⟩
  filter_upwards [eventually_gt_atTop (0 : ℝ), eventually_singleIonDelta_mem_Icc_half, hC₁]
    with lam hlam hδ_mem hrem1
  let δ := singleIonDelta lam
  have hδ_pos : 0 ≤ δ := hδ_mem.1
  have hδ_le : δ ≤ Real.pi / lam := singleIonDelta_le_pi_div_lam hlam
  have hid : δ - (Real.pi / lam - 2 * Real.pi / lam ^ 2) =
      -(2 * (δ - Real.pi / lam) / lam) - (Real.tan δ - δ) := by
    have htan_eq : Real.tan δ = Real.pi / lam - 2 * δ / lam := by
      dsimp only [δ]
      rw [tan_singleIonDelta_eq hlam, sub_div]
    have hmul : 2 * (δ - Real.pi / lam) / lam = 2 * δ / lam - 2 * Real.pi / lam ^ 2 := by
      have hne : lam ≠ 0 := hlam.ne'
      field_simp [hne]
    linarith
  have h1 : |-(2 * (δ - Real.pi / lam) / lam)| ≤ 2 * K₁ * (1 / lam ^ 3) := by
    rw [abs_neg, abs_div, abs_mul, abs_of_pos hlam, show |(2 : ℝ)| = 2 by norm_num]
    calc
      2 * |δ - Real.pi / lam| / lam ≤ 2 * (K₁ * (1 / lam ^ 2)) / lam := by gcongr
      _ = 2 * K₁ * (1 / lam ^ 3) := by ring
  have h2 : |Real.tan δ - δ| ≤ 4 / 3 * Real.pi ^ 3 * (1 / lam ^ 3) := by
    rw [abs_of_nonneg (sub_nonneg.mpr (le_tan_of_mem_Icc hδ_mem))]
    calc
      Real.tan δ - δ ≤ 4 / 3 * δ ^ 3 := tan_sub_id_le_four_div_three_mul_cube_of_mem_Icc hδ_mem
      _ ≤ 4 / 3 * (Real.pi / lam) ^ 3 := by gcongr
      _ = 4 / 3 * Real.pi ^ 3 * (1 / lam ^ 3) := by ring
  rw [Real.norm_eq_abs, Real.norm_of_nonneg (by positivity)]
  change |δ - (Real.pi / lam - 2 * Real.pi / lam ^ 2)| ≤ _
  rw [hid]
  calc
    |-(2 * (δ - Real.pi / lam) / lam) - (Real.tan δ - δ)|
        ≤ |-(2 * (δ - Real.pi / lam) / lam)| + |Real.tan δ - δ| := abs_sub _ _
    _ ≤ 2 * K₁ * (1 / lam ^ 3) + 4 / 3 * Real.pi ^ 3 * (1 / lam ^ 3) := add_le_add h1 h2
    _ = (2 * K₁ + 4 / 3 * Real.pi ^ 3) * (1 / lam ^ 3) := by ring

/-- Third-order remainder bound
`singleIonDelta lam - (π / lam - 2 * π / lam ^ 2 + (4 * π - π ^ 3 / 3) / lam ^ 3) = O(1 / lam ^ 4)`
as `lam → ∞`. -/
theorem singleIonDelta_sub_three_isBigO :
    (fun lam ↦ singleIonDelta lam -
      (Real.pi / lam - 2 * Real.pi / lam ^ 2 + (4 * Real.pi - Real.pi ^ 3 / 3) / lam ^ 3))
      =O[atTop] fun lam ↦ 1 / lam ^ 4 := by
  obtain ⟨K₁, hK₁_nn, hrem1⟩ := eventually_abs_le_of_isBigO_inv_pow singleIonDelta_sub_one_isBigO
  obtain ⟨K₂, hK₂_nn, hrem2⟩ := eventually_abs_le_of_isBigO_inv_pow singleIonDelta_sub_two_isBigO
  refine isBigO_iff.mpr ⟨2 * K₂ + Real.pi ^ 5 + Real.pi ^ 2 * K₁, ?_⟩
  filter_upwards [eventually_ge_atTop (1 : ℝ), eventually_singleIonDelta_mem_Icc_half, hrem1, hrem2]
    with lam hlam1 hδ_mem hr1 hr2
  have hlam : 0 < lam := zero_lt_one.trans_le hlam1
  let δ := singleIonDelta lam
  have hδ_pos : 0 ≤ δ := hδ_mem.1
  have hδ_le : δ ≤ Real.pi / lam := singleIonDelta_le_pi_div_lam hlam
  have hid : δ - (Real.pi / lam - 2 * Real.pi / lam ^ 2 +
        (4 * Real.pi - Real.pi ^ 3 / 3) / lam ^ 3) =
      -(2 * (δ - (Real.pi / lam - 2 * Real.pi / lam ^ 2)) / lam) -
        (Real.tan δ - (δ + δ ^ 3 / 3)) -
        (δ ^ 3 - (Real.pi / lam) ^ 3) / 3 := by
    have htan_eq : Real.tan δ = Real.pi / lam - 2 * δ / lam := by
      dsimp only [δ]
      rw [tan_singleIonDelta_eq hlam, sub_div]
    have hne : lam ≠ 0 := hlam.ne'
    have h1 : 2 * (δ - (Real.pi / lam - 2 * Real.pi / lam ^ 2)) / lam =
        2 * δ / lam - 2 * Real.pi / lam ^ 2 + 4 * Real.pi / lam ^ 3 := by
      field_simp [hne]; ring
    have h2 : (4 * Real.pi - Real.pi ^ 3 / 3) / lam ^ 3 =
        4 * Real.pi / lam ^ 3 - (Real.pi / lam) ^ 3 / 3 := by
      field_simp [hne]
    linarith
  have h_part1 : |-(2 * (δ - (Real.pi / lam - 2 * Real.pi / lam ^ 2)) / lam)| ≤
      2 * K₂ * (1 / lam ^ 4) := by
    rw [abs_neg, abs_div, abs_mul, abs_of_pos hlam, show |(2 : ℝ)| = 2 by norm_num]
    calc
      2 * |δ - (Real.pi / lam - 2 * Real.pi / lam ^ 2)| / lam
          ≤ 2 * (K₂ * (1 / lam ^ 3)) / lam := by gcongr
      _ = 2 * K₂ * (1 / lam ^ 4) := by ring
  have h_part2 : |Real.tan δ - (δ + δ ^ 3 / 3)| ≤ Real.pi ^ 5 * (1 / lam ^ 4) := by
    rw [abs_of_nonneg (tan_sub_id_sub_cube_div_three_nonneg_of_mem_Icc hδ_mem)]
    calc
      Real.tan δ - (δ + δ ^ 3 / 3) ≤ δ ^ 5 :=
        tan_sub_id_sub_cube_div_three_le_pow_five_of_mem_Icc hδ_mem
      _ ≤ (Real.pi / lam) ^ 5 := pow_le_pow_left₀ hδ_pos hδ_le 5
      _ = Real.pi ^ 5 * (1 / lam ^ 5) := by ring
      _ ≤ Real.pi ^ 5 * (1 / lam ^ 4) :=
        mul_le_mul_of_nonneg_left (inv_pow_le_inv_pow_of_le hlam1 (by omega)) (by positivity)
  have h_part3 : |(δ ^ 3 - (Real.pi / lam) ^ 3) / 3| ≤ Real.pi ^ 2 * K₁ * (1 / lam ^ 4) := by
    have hfac : δ ^ 3 - (Real.pi / lam) ^ 3 =
        (δ - Real.pi / lam) * (δ ^ 2 + δ * (Real.pi / lam) + (Real.pi / lam) ^ 2) := by ring
    have hquad_nonneg : 0 ≤ δ ^ 2 + δ * (Real.pi / lam) + (Real.pi / lam) ^ 2 := by positivity
    have hquad_le : δ ^ 2 + δ * (Real.pi / lam) + (Real.pi / lam) ^ 2 ≤
        3 * (Real.pi / lam) ^ 2 := by
      have hsq1 : δ ^ 2 ≤ (Real.pi / lam) ^ 2 := pow_le_pow_left₀ hδ_pos hδ_le 2
      have hsq2 : δ * (Real.pi / lam) ≤ (Real.pi / lam) ^ 2 := by
        calc
          δ * (Real.pi / lam) ≤ (Real.pi / lam) * (Real.pi / lam) :=
            mul_le_mul_of_nonneg_right hδ_le (by positivity)
          _ = (Real.pi / lam) ^ 2 := by ring
      linarith
    rw [hfac, abs_div, abs_mul, abs_of_nonneg hquad_nonneg, show |(3 : ℝ)| = 3 by norm_num]
    calc
      |δ - Real.pi / lam| * (δ ^ 2 + δ * (Real.pi / lam) + (Real.pi / lam) ^ 2) / 3
          ≤ (K₁ * (1 / lam ^ 2)) * (3 * (Real.pi / lam) ^ 2) / 3 := by gcongr
      _ = Real.pi ^ 2 * K₁ * (1 / lam ^ 4) := by ring
  rw [Real.norm_eq_abs, Real.norm_of_nonneg (by positivity)]
  change |δ - (Real.pi / lam - 2 * Real.pi / lam ^ 2 +
    (4 * Real.pi - Real.pi ^ 3 / 3) / lam ^ 3)| ≤ _
  rw [hid]
  set A := -(2 * (δ - (Real.pi / lam - 2 * Real.pi / lam ^ 2)) / lam)
  set B := Real.tan δ - (δ + δ ^ 3 / 3)
  set C := (δ ^ 3 - (Real.pi / lam) ^ 3) / 3
  calc
    |A - B - C| ≤ |A - B| + |C| := abs_sub _ _
    _ ≤ |A| + |B| + |C| := by linarith [abs_sub A B]
    _ ≤ 2 * K₂ * (1 / lam ^ 4) + Real.pi ^ 5 * (1 / lam ^ 4) +
          Real.pi ^ 2 * K₁ * (1 / lam ^ 4) := add_le_add (add_le_add h_part1 h_part2) h_part3
    _ = (2 * K₂ + Real.pi ^ 5 + Real.pi ^ 2 * K₁) * (1 / lam ^ 4) := by ring

/-- Four-term asymptotic expansion of `singleIonTheta`:
`singleIonTheta lam - (π / 2 - π / lam + 2 * π / lam ^ 2 - (4 * π - π ^ 3 / 3) / lam ^ 3)`
is `O(1 / lam ^ 4)` as `lam → ∞`. -/
theorem singleIonTheta_sub_isBigO :
    (fun lam ↦ singleIonTheta lam -
      (Real.pi / 2 - Real.pi / lam + 2 * Real.pi / lam ^ 2 -
        (4 * Real.pi - Real.pi ^ 3 / 3) / lam ^ 3))
      =O[atTop] fun lam ↦ 1 / lam ^ 4 := by
  have heq : (fun lam ↦ singleIonTheta lam -
      (Real.pi / 2 - Real.pi / lam + 2 * Real.pi / lam ^ 2 -
        (4 * Real.pi - Real.pi ^ 3 / 3) / lam ^ 3)) =
      fun lam ↦ -(singleIonDelta lam -
        (Real.pi / lam - 2 * Real.pi / lam ^ 2 + (4 * Real.pi - Real.pi ^ 3 / 3) / lam ^ 3)) := by
    ext lam
    rw [singleIonDelta_def]
    ring
  rw [heq]
  exact singleIonDelta_sub_three_isBigO.neg_left

/-! ### Asymptotic expansion and squeezed bounds for `singleIonChargeRatio` -/

/-- Four-term `O(1 / lam ^ 4)` asymptotic bound for `singleIonChargeRatio lam (singleIonSol lam)`
corresponding to `(3.03)`. -/
theorem singleIonChargeRatio_sub_isBigO :
    (fun lam ↦ singleIonChargeRatio lam (singleIonSol lam) -
      Real.pi ^ 2 * (1 / 2 - 2 / lam + 6 / lam ^ 2 - (48 - 2 * Real.pi ^ 2) / (3 * lam ^ 3)))
      =O[atTop] fun lam ↦ 1 / lam ^ 4 := by
  let P : ℝ → ℝ := fun lam ↦
    Real.pi / lam - 2 * Real.pi / lam ^ 2 + (4 * Real.pi - Real.pi ^ 3 / 3) / lam ^ 3
  let R : ℝ → ℝ := fun lam ↦ singleIonDelta lam - P lam
  obtain ⟨K, hK_nn, hR_bound⟩ :=
    eventually_abs_le_of_isBigO_inv_pow singleIonDelta_sub_three_isBigO
  have hP_bound : ∀ᶠ lam in atTop, |P lam| ≤ (7 * Real.pi + Real.pi ^ 3) * (1 / lam) := by
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with lam hlam1
    have hlam : 0 < lam := zero_lt_one.trans_le hlam1
    have hp2 : 1 / lam ^ 2 ≤ 1 / lam := by
      simpa using inv_pow_le_inv_pow_of_le hlam1 (m := 1) (n := 2) (by omega)
    have hp3 : 1 / lam ^ 3 ≤ 1 / lam := by
      simpa using inv_pow_le_inv_pow_of_le hlam1 (m := 1) (n := 3) (by omega)
    have h1 : |Real.pi / lam| ≤ Real.pi * (1 / lam) := by
      rw [abs_of_nonneg (by positivity), div_eq_mul_one_div]
    have h2 : |2 * Real.pi / lam ^ 2| ≤ 2 * Real.pi * (1 / lam) := by
      rw [abs_of_nonneg (by positivity), div_eq_mul_one_div]
      exact mul_le_mul_of_nonneg_left hp2 (by positivity)
    have hnum : |4 * Real.pi - Real.pi ^ 3 / 3| ≤ 4 * Real.pi + Real.pi ^ 3 :=
      (abs_sub _ _).trans (by
        rw [abs_of_pos (by positivity), abs_of_pos (by positivity)]
        have : 0 ≤ Real.pi ^ 3 := by positivity
        linarith)
    have h3 : |(4 * Real.pi - Real.pi ^ 3 / 3) / lam ^ 3| ≤
        (4 * Real.pi + Real.pi ^ 3) * (1 / lam) := by
      rw [abs_div, abs_of_pos (pow_pos hlam 3), div_eq_mul_one_div]
      exact (mul_le_mul_of_nonneg_right hnum (by positivity)).trans
        (mul_le_mul_of_nonneg_left hp3 (by positivity))
    dsimp only [P]
    calc
      |Real.pi / lam - 2 * Real.pi / lam ^ 2 + (4 * Real.pi - Real.pi ^ 3 / 3) / lam ^ 3|
          ≤ |Real.pi / lam| + |2 * Real.pi / lam ^ 2| +
              |(4 * Real.pi - Real.pi ^ 3 / 3) / lam ^ 3| := by
          linarith [abs_add_le (Real.pi / lam - 2 * Real.pi / lam ^ 2)
            ((4 * Real.pi - Real.pi ^ 3 / 3) / lam ^ 3),
            abs_sub (Real.pi / lam) (2 * Real.pi / lam ^ 2)]
      _ ≤ (7 * Real.pi + Real.pi ^ 3) * (1 / lam) := by linarith
  let c₃ := 4 * Real.pi - Real.pi ^ 3 / 3
  let M_P := 7 * Real.pi + Real.pi ^ 3
  let C_tail := 8 * Real.pi ^ 2 + 12 * Real.pi * |c₃| + 2 * |c₃| ^ 2
  refine isBigO_iff.mpr ⟨C_tail + 2 * Real.pi * K + 4 * M_P * K + 2 * K ^ 2, ?_⟩
  filter_upwards [eventually_ge_atTop (1 : ℝ), hR_bound, hP_bound] with lam hlam1 hR hP
  have hlam : 0 < lam := zero_lt_one.trans_le hlam1
  rw [singleIonChargeRatio_singleIonSol hlam]
  have hθ_eq : singleIonTheta lam = Real.pi / 2 - (P lam + R lam) := by
    dsimp only [R]; rw [singleIonDelta_def]; ring
  have hpoly_simp : 2 * (Real.pi / 2 - P lam) ^ 2 -
      Real.pi ^ 2 * (1 / 2 - 2 / lam + 6 / lam ^ 2 - (48 - 2 * Real.pi ^ 2) / (3 * lam ^ 3)) =
      (8 * Real.pi ^ 2 + 4 * Real.pi * c₃ - 8 * Real.pi * c₃ / lam + 2 * c₃ ^ 2 / lam ^ 2) /
        lam ^ 4 := by
    dsimp only [P, c₃]
    have hne : lam ≠ 0 := hlam.ne'
    field_simp [hne]; ring
  have h_decomp : 2 * singleIonTheta lam ^ 2 -
      Real.pi ^ 2 * (1 / 2 - 2 / lam + 6 / lam ^ 2 - (48 - 2 * Real.pi ^ 2) / (3 * lam ^ 3)) =
      (2 * (Real.pi / 2 - P lam) ^ 2 -
        Real.pi ^ 2 * (1 / 2 - 2 / lam + 6 / lam ^ 2 - (48 - 2 * Real.pi ^ 2) / (3 * lam ^ 3))) -
        2 * Real.pi * R lam + 4 * P lam * R lam + 2 * R lam ^ 2 := by rw [hθ_eq]; ring
  have h_tail : |2 * (Real.pi / 2 - P lam) ^ 2 -
      Real.pi ^ 2 * (1 / 2 - 2 / lam + 6 / lam ^ 2 - (48 - 2 * Real.pi ^ 2) / (3 * lam ^ 3))| ≤
      C_tail * (1 / lam ^ 4) := by
    rw [hpoly_simp, abs_div, abs_of_pos (pow_pos hlam 4), div_eq_mul_one_div]
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    have h_inner1 : |8 * Real.pi * c₃ / lam| ≤ 8 * Real.pi * |c₃| := by
      rw [abs_div, abs_mul, abs_of_pos (by positivity : 0 < 8 * Real.pi), abs_of_pos hlam]
      exact div_le_self (by positivity) hlam1
    have h_inner2 : |2 * c₃ ^ 2 / lam ^ 2| ≤ 2 * |c₃| ^ 2 := by
      rw [abs_div, abs_mul, show |(2 : ℝ)| = 2 by norm_num, abs_pow, abs_of_pos (pow_pos hlam 2)]
      exact div_le_self (by positivity) (one_le_pow₀ hlam1)
    have ha1 : |8 * Real.pi ^ 2 + 4 * Real.pi * c₃| ≤ 8 * Real.pi ^ 2 + 4 * Real.pi * |c₃| := by
      calc
        |8 * Real.pi ^ 2 + 4 * Real.pi * c₃|
            ≤ |8 * Real.pi ^ 2| + |4 * Real.pi * c₃| := abs_add_le _ _
        _ = 8 * Real.pi ^ 2 + 4 * Real.pi * |c₃| := by
            rw [abs_of_pos (by positivity), abs_mul, abs_of_pos (by positivity)]
    set U₁ := 8 * Real.pi ^ 2 + 4 * Real.pi * c₃
    set U₂ := 8 * Real.pi * c₃ / lam
    set U₃ := 2 * c₃ ^ 2 / lam ^ 2
    calc
      |U₁ - U₂ + U₃| ≤ |U₁| + |U₂| + |U₃| := by linarith [abs_add_le (U₁ - U₂) U₃, abs_sub U₁ U₂]
      _ ≤ C_tail := by dsimp only [C_tail]; linarith
  have h_r1 : |2 * Real.pi * R lam| ≤ 2 * Real.pi * K * (1 / lam ^ 4) := by
    rw [abs_mul, abs_of_pos (by positivity)]
    calc
      2 * Real.pi * |R lam| ≤ 2 * Real.pi * (K * (1 / lam ^ 4)) :=
        mul_le_mul_of_nonneg_left hR (by positivity)
      _ = 2 * Real.pi * K * (1 / lam ^ 4) := by ring
  have h_r2 : |4 * P lam * R lam| ≤ 4 * M_P * K * (1 / lam ^ 4) := by
    rw [show 4 * P lam * R lam = 4 * (P lam * R lam) by ring, abs_mul, abs_mul,
      show |(4 : ℝ)| = 4 by norm_num]
    calc
      4 * (|P lam| * |R lam|)
          ≤ 4 * ((M_P * (1 / lam)) * (K * (1 / lam ^ 4))) := by gcongr
      _ = 4 * M_P * K * (1 / lam ^ 5) := by ring
      _ ≤ 4 * M_P * K * (1 / lam ^ 4) :=
          mul_le_mul_of_nonneg_left (inv_pow_le_inv_pow_of_le hlam1 (by omega))
            (by dsimp only [M_P]; positivity)
  have h_r3 : |2 * R lam ^ 2| ≤ 2 * K ^ 2 * (1 / lam ^ 4) := by
    rw [abs_mul, show |(2 : ℝ)| = 2 by norm_num, abs_pow]
    calc
      2 * |R lam| ^ 2 ≤ 2 * (K * (1 / lam ^ 4)) ^ 2 := by gcongr
      _ = 2 * K ^ 2 * (1 / lam ^ 8) := by ring
      _ ≤ 2 * K ^ 2 * (1 / lam ^ 4) :=
          mul_le_mul_of_nonneg_left (inv_pow_le_inv_pow_of_le hlam1 (by omega)) (by positivity)
  rw [Real.norm_eq_abs, Real.norm_of_nonneg (by positivity), h_decomp]
  set A := 2 * (Real.pi / 2 - P lam) ^ 2 -
    Real.pi ^ 2 * (1 / 2 - 2 / lam + 6 / lam ^ 2 - (48 - 2 * Real.pi ^ 2) / (3 * lam ^ 3))
  calc
    |A - 2 * Real.pi * R lam + 4 * P lam * R lam + 2 * R lam ^ 2|
        ≤ |A - 2 * Real.pi * R lam + 4 * P lam * R lam| + |2 * R lam ^ 2| := abs_add_le _ _
    _ ≤ |A - 2 * Real.pi * R lam| + |4 * P lam * R lam| + |2 * R lam ^ 2| := by
        linarith [abs_add_le (A - 2 * Real.pi * R lam) (4 * P lam * R lam)]
    _ ≤ |A| + |2 * Real.pi * R lam| + |4 * P lam * R lam| + |2 * R lam ^ 2| := by
        linarith [abs_sub A (2 * Real.pi * R lam)]
    _ ≤ C_tail * (1 / lam ^ 4) + 2 * Real.pi * K * (1 / lam ^ 4) +
          4 * M_P * K * (1 / lam ^ 4) + 2 * K ^ 2 * (1 / lam ^ 4) :=
        add_le_add (add_le_add (add_le_add h_tail h_r1) h_r2) h_r3
    _ = (C_tail + 2 * Real.pi * K + 4 * M_P * K + 2 * K ^ 2) * (1 / lam ^ 4) := by ring

private lemma eventuallyEq_chargeRatio_singleIonSol {u : ℝ → ℝ → ℝ}
    (hu : ∀ᶠ lam in atTop, IsSingleIonSol lam (u lam)) :
    (fun lam ↦ singleIonChargeRatio lam (u lam)) =ᶠ[atTop]
      fun lam ↦ singleIonChargeRatio lam (singleIonSol lam) := by
  filter_upwards [hu, eventually_gt_atTop (0 : ℝ)] with lam hsol hlam
  exact singleIonChargeRatio_congr (hsol.eqOn_singleIonSol hlam)

private lemma tendsto_pow_mul_of_isBigO_inv_pow {f : ℝ → ℝ} {k : ℕ}
    (hf : f =O[atTop] fun lam ↦ 1 / lam ^ (k + 1)) :
    Tendsto (fun lam ↦ lam ^ k * f lam) atTop (𝓝 0) := by
  obtain ⟨K, _, hK⟩ := eventually_abs_le_of_isBigO_inv_pow hf
  have h0 : Tendsto (fun lam : ℝ ↦ K / lam) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  refine squeeze_zero_norm' ?_ h0
  filter_upwards [hK, eventually_gt_atTop (0 : ℝ)] with lam hle hlam
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (pow_pos hlam k)]
  calc
    lam ^ k * |f lam| ≤ lam ^ k * (K * (1 / lam ^ (k + 1))) :=
      mul_le_mul_of_nonneg_left hle (by positivity)
    _ = K / lam := by
      rw [pow_succ, div_eq_mul_inv, mul_inv]
      have hne : lam ^ k ≠ 0 := (pow_pos hlam k).ne'
      field_simp [hne]

/-- Second part of `(1.11)`: for any family `u` solving `(1.05)–(1.06)` eventually as `λ → ∞`,
the nonlocal charge ratio `singleIonChargeRatio lam (u lam)` converges to `π ^ 2 / 2`. -/
theorem tendsto_singleIonChargeRatio_atTop {u : ℝ → ℝ → ℝ}
    (hu : ∀ᶠ lam in atTop, IsSingleIonSol lam (u lam)) :
    Tendsto (fun lam ↦ singleIonChargeRatio lam (u lam)) atTop (𝓝 (Real.pi ^ 2 / 2)) := by
  refine Tendsto.congr' (eventuallyEq_chargeRatio_singleIonSol hu).symm ?_
  have hrem_o : (fun lam ↦ singleIonChargeRatio lam (singleIonSol lam) -
      Real.pi ^ 2 * (1 / 2 - 2 / lam + 6 / lam ^ 2 - (48 - 2 * Real.pi ^ 2) / (3 * lam ^ 3)))
      =O[atTop] fun lam ↦ 1 / lam ^ 1 :=
    singleIonChargeRatio_sub_isBigO.trans (isBigO_inv_pow_of_le (by omega))
  have hrem0 : Tendsto (fun lam ↦ singleIonChargeRatio lam (singleIonSol lam) -
      Real.pi ^ 2 * (1 / 2 - 2 / lam + 6 / lam ^ 2 - (48 - 2 * Real.pi ^ 2) / (3 * lam ^ 3)))
      atTop (𝓝 0) := by
    simpa using tendsto_pow_mul_of_isBigO_inv_pow (k := 0) hrem_o
  have h_inv1 : Tendsto (fun lam : ℝ ↦ 2 / lam) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  have h_inv2 : Tendsto (fun lam : ℝ ↦ 6 / lam ^ 2) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_pow_atTop (by omega))
  have h_inv3 : Tendsto (fun lam : ℝ ↦ (48 - 2 * Real.pi ^ 2) / (3 * lam ^ 3)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop ((tendsto_pow_atTop (by omega)).const_mul_atTop (by norm_num))
  have hmain : Tendsto (fun lam ↦
      Real.pi ^ 2 * (1 / 2 - 2 / lam + 6 / lam ^ 2 - (48 - 2 * Real.pi ^ 2) / (3 * lam ^ 3)))
      atTop (𝓝 (Real.pi ^ 2 / 2)) := by
    have hinner := ((tendsto_const_nhds (x := (1 / 2 : ℝ)).sub h_inv1).add h_inv2).sub h_inv3
    have hval : Real.pi ^ 2 * (1 / 2 - 0 + 0 - 0) = Real.pi ^ 2 / 2 := by ring
    rw [← hval]
    exact hinner.const_mul (Real.pi ^ 2)
  simpa using hmain.add hrem0

/-- First-order remainder limit `(6.05)`:
`lam * (singleIonChargeRatio lam (u lam) - π ^ 2 / 2) → -2 * π ^ 2` as `lam → ∞`. -/
theorem tendsto_chargeRatio_firstOrder {u : ℝ → ℝ → ℝ}
    (hu : ∀ᶠ lam in atTop, IsSingleIonSol lam (u lam)) :
    Tendsto (fun lam ↦ lam * (singleIonChargeRatio lam (u lam) - Real.pi ^ 2 / 2))
      atTop (𝓝 (-2 * Real.pi ^ 2)) := by
  have heq : (fun lam ↦ lam * (singleIonChargeRatio lam (u lam) - Real.pi ^ 2 / 2)) =ᶠ[atTop]
      fun lam ↦ lam * (singleIonChargeRatio lam (singleIonSol lam) - Real.pi ^ 2 / 2) := by
    filter_upwards [eventuallyEq_chargeRatio_singleIonSol hu] with lam h
    rw [h]
  refine Tendsto.congr' heq.symm ?_
  have hrem_o : (fun lam ↦ singleIonChargeRatio lam (singleIonSol lam) -
      Real.pi ^ 2 * (1 / 2 - 2 / lam + 6 / lam ^ 2 - (48 - 2 * Real.pi ^ 2) / (3 * lam ^ 3)))
      =O[atTop] fun lam ↦ 1 / lam ^ 2 :=
    singleIonChargeRatio_sub_isBigO.trans (isBigO_inv_pow_of_le (by omega))
  have hrem0 := tendsto_pow_mul_of_isBigO_inv_pow (k := 1) hrem_o
  have h_inv1 : Tendsto (fun lam : ℝ ↦ 6 * Real.pi ^ 2 / lam) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  have h_inv2 : Tendsto (fun lam : ℝ ↦
      Real.pi ^ 2 * (48 - 2 * Real.pi ^ 2) / (3 * lam ^ 2)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop ((tendsto_pow_atTop (by omega)).const_mul_atTop (by norm_num))
  have hlim : Tendsto (fun lam ↦
      (-2 * Real.pi ^ 2 + 6 * Real.pi ^ 2 / lam -
        Real.pi ^ 2 * (48 - 2 * Real.pi ^ 2) / (3 * lam ^ 2)) +
      lam ^ 1 * (singleIonChargeRatio lam (singleIonSol lam) -
        Real.pi ^ 2 * (1 / 2 - 2 / lam + 6 / lam ^ 2 - (48 - 2 * Real.pi ^ 2) / (3 * lam ^ 3))))
      atTop (𝓝 (-2 * Real.pi ^ 2)) := by
    simpa only [add_zero, sub_zero] using
      ((tendsto_const_nhds (x := -2 * Real.pi ^ 2) |>.add h_inv1).sub h_inv2).add hrem0
  refine hlim.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with lam hlam
  have hne : lam ≠ 0 := hlam.ne'
  field_simp [hne]; ring

/-- Second-order remainder limit `(6.07)`:
`lam ^ 2 * (singleIonChargeRatio lam (u lam) - (π ^ 2 / 2 - 2 * π ^ 2 / lam)) → 6 * π ^ 2`
as `lam → ∞`. -/
theorem tendsto_chargeRatio_secondOrder {u : ℝ → ℝ → ℝ}
    (hu : ∀ᶠ lam in atTop, IsSingleIonSol lam (u lam)) :
    Tendsto
      (fun lam ↦ lam ^ 2 *
        (singleIonChargeRatio lam (u lam) - (Real.pi ^ 2 / 2 - 2 * Real.pi ^ 2 / lam)))
      atTop (𝓝 (6 * Real.pi ^ 2)) := by
  have heq : (fun lam ↦ lam ^ 2 *
      (singleIonChargeRatio lam (u lam) - (Real.pi ^ 2 / 2 - 2 * Real.pi ^ 2 / lam))) =ᶠ[atTop]
      fun lam ↦ lam ^ 2 *
        (singleIonChargeRatio lam (singleIonSol lam) -
          (Real.pi ^ 2 / 2 - 2 * Real.pi ^ 2 / lam)) := by
    filter_upwards [eventuallyEq_chargeRatio_singleIonSol hu] with lam h; rw [h]
  refine Tendsto.congr' heq.symm ?_
  have hrem_o := singleIonChargeRatio_sub_isBigO.trans (isBigO_inv_pow_of_le (m := 3) (by omega))
  have hrem0 := tendsto_pow_mul_of_isBigO_inv_pow (k := 2) hrem_o
  have h_inv1 : Tendsto (fun lam : ℝ ↦
      Real.pi ^ 2 * (48 - 2 * Real.pi ^ 2) / (3 * lam)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_id.const_mul_atTop (by norm_num))
  have hlim : Tendsto (fun lam ↦
      (6 * Real.pi ^ 2 - Real.pi ^ 2 * (48 - 2 * Real.pi ^ 2) / (3 * lam)) +
      lam ^ 2 * (singleIonChargeRatio lam (singleIonSol lam) -
        Real.pi ^ 2 * (1 / 2 - 2 / lam + 6 / lam ^ 2 - (48 - 2 * Real.pi ^ 2) / (3 * lam ^ 3))))
      atTop (𝓝 (6 * Real.pi ^ 2)) := by
    simpa only [add_zero, sub_zero] using
      (tendsto_const_nhds (x := 6 * Real.pi ^ 2) |>.sub h_inv1).add hrem0
  refine hlim.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with lam hlam
  have hne : lam ≠ 0 := hlam.ne'
  field_simp [hne]; ring

/-- Third-order remainder limit `(6.10)`:
`lam ^ 3 * (singleIonChargeRatio lam (u lam) - (π ^ 2 / 2 - 2 * π ^ 2 / lam + 6 * π ^ 2 / lam ^ 2))`
converges to `-16 * Real.pi ^ 2 + 2 * Real.pi ^ 4 / 3` as `lam → ∞`. -/
theorem tendsto_chargeRatio_thirdOrder {u : ℝ → ℝ → ℝ}
    (hu : ∀ᶠ lam in atTop, IsSingleIonSol lam (u lam)) :
    Tendsto
      (fun lam ↦ lam ^ 3 * (singleIonChargeRatio lam (u lam) -
        (Real.pi ^ 2 / 2 - 2 * Real.pi ^ 2 / lam + 6 * Real.pi ^ 2 / lam ^ 2)))
      atTop (𝓝 (-16 * Real.pi ^ 2 + 2 * Real.pi ^ 4 / 3)) := by
  have heq : (fun lam ↦ lam ^ 3 * (singleIonChargeRatio lam (u lam) -
      (Real.pi ^ 2 / 2 - 2 * Real.pi ^ 2 / lam + 6 * Real.pi ^ 2 / lam ^ 2))) =ᶠ[atTop]
      fun lam ↦ lam ^ 3 * (singleIonChargeRatio lam (singleIonSol lam) -
        (Real.pi ^ 2 / 2 - 2 * Real.pi ^ 2 / lam + 6 * Real.pi ^ 2 / lam ^ 2)) := by
    filter_upwards [eventuallyEq_chargeRatio_singleIonSol hu] with lam h; rw [h]
  refine Tendsto.congr' heq.symm ?_
  have hrem0 := tendsto_pow_mul_of_isBigO_inv_pow (k := 3) singleIonChargeRatio_sub_isBigO
  have hlim : Tendsto (fun lam ↦
      (-16 * Real.pi ^ 2 + 2 * Real.pi ^ 4 / 3) +
      lam ^ 3 * (singleIonChargeRatio lam (singleIonSol lam) -
        Real.pi ^ 2 * (1 / 2 - 2 / lam + 6 / lam ^ 2 - (48 - 2 * Real.pi ^ 2) / (3 * lam ^ 3))))
      atTop (𝓝 (-16 * Real.pi ^ 2 + 2 * Real.pi ^ 4 / 3)) := by
    simpa only [add_zero] using
      (tendsto_const_nhds (x := -16 * Real.pi ^ 2 + 2 * Real.pi ^ 4 / 3)).add hrem0
  refine hlim.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with lam hlam
  have hne : lam ≠ 0 := hlam.ne'
  field_simp [hne]; ring

private lemma forty_eight_sub_two_pi_sq_pos : 0 < 48 - 2 * Real.pi ^ 2 := by
  have hpi : Real.pi < 4 := Real.pi_lt_four
  have hpi_pos : 0 < Real.pi := Real.pi_pos
  nlinarith

/-- Four-term asymptotic expansion `(3.03)` of `singleIonChargeRatio lam (u lam)` for any family
`u` eventually solving `(1.05)–(1.06)`. -/
theorem singleIonChargeRatio_expansion {u : ℝ → ℝ → ℝ}
    (hu : ∀ᶠ lam in atTop, IsSingleIonSol lam (u lam)) :
    ∃ o : ℝ → ℝ, Tendsto o atTop (𝓝 0) ∧
      ∀ᶠ lam in atTop, singleIonChargeRatio lam (u lam) =
        Real.pi ^ 2 * (1 / 2 - 2 / lam + 6 / lam ^ 2 -
          (48 - 2 * Real.pi ^ 2) / (3 * lam ^ 3) * (1 + o lam)) := by
  let c := -16 * Real.pi ^ 2 + 2 * Real.pi ^ 4 / 3
  have hc_eq : c = -(Real.pi ^ 2 * (48 - 2 * Real.pi ^ 2) / 3) := by
    dsimp only [c]
    ring
  have hc_ne : c ≠ 0 := by
    rw [hc_eq]
    have hpos : 0 < Real.pi ^ 2 * (48 - 2 * Real.pi ^ 2) / 3 := by
      positivity [forty_eight_sub_two_pi_sq_pos]
    exact neg_ne_zero.mpr hpos.ne'
  let c_lam : ℝ → ℝ := fun lam ↦
    lam ^ 3 * (singleIonChargeRatio lam (u lam) -
      (Real.pi ^ 2 / 2 - 2 * Real.pi ^ 2 / lam + 6 * Real.pi ^ 2 / lam ^ 2))
  let o : ℝ → ℝ := fun lam ↦ c_lam lam / c - 1
  have ho : Tendsto o atTop (𝓝 0) := by
    have ht := (tendsto_chargeRatio_thirdOrder hu).div_const c
    rw [div_self hc_ne] at ht
    simpa [o] using ht.sub_const 1
  refine ⟨o, ho, ?_⟩
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with lam hlam
  have hne : lam ≠ 0 := hlam.ne'
  have ho_eq : 1 + o lam = c_lam lam / c := by
    dsimp only [o]
    ring
  rw [ho_eq]
  have hcoeff : Real.pi ^ 2 * ((48 - 2 * Real.pi ^ 2) / (3 * lam ^ 3) * (c_lam lam / c)) =
      -(c_lam lam / lam ^ 3) := by
    have hne_den : Real.pi ^ 2 * (48 - 2 * Real.pi ^ 2) / 3 ≠ 0 := by
      positivity [forty_eight_sub_two_pi_sq_pos]
    calc
      Real.pi ^ 2 * ((48 - 2 * Real.pi ^ 2) / (3 * lam ^ 3) * (c_lam lam / c))
          = (Real.pi ^ 2 * (48 - 2 * Real.pi ^ 2) / 3 / c) * (c_lam lam / lam ^ 3) := by ring
      _ = (-1) * (c_lam lam / lam ^ 3) := by
          rw [hc_eq, div_neg, div_self hne_den]
      _ = -(c_lam lam / lam ^ 3) := by ring
  have hdist : Real.pi ^ 2 * (1 / 2 - 2 / lam + 6 / lam ^ 2 -
      (48 - 2 * Real.pi ^ 2) / (3 * lam ^ 3) * (c_lam lam / c)) =
      (Real.pi ^ 2 / 2 - 2 * Real.pi ^ 2 / lam + 6 * Real.pi ^ 2 / lam ^ 2) -
        Real.pi ^ 2 * ((48 - 2 * Real.pi ^ 2) / (3 * lam ^ 3) * (c_lam lam / c)) := by ring
  rw [hdist, hcoeff]
  dsimp only [c_lam]
  have hlam3_ne : lam ^ 3 ≠ 0 := (pow_pos hlam 3).ne'
  rw [mul_div_cancel_left₀ _ hlam3_ne]
  ring

/-- Squeezed two-sided quadratic asymptotic bounds (`rk-20-1111`) for
`singleIonChargeRatio lam (u lam)`. -/
theorem singleIonChargeRatio_squeezed_bounds {u : ℝ → ℝ → ℝ}
    (hu : ∀ᶠ lam in atTop, IsSingleIonSol lam (u lam)) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ lam in atTop,
      Real.pi ^ 2 * (1 / 2 - 2 / lam + (6 - ε) / lam ^ 2) < singleIonChargeRatio lam (u lam) ∧
        singleIonChargeRatio lam (u lam) < Real.pi ^ 2 * (1 / 2 - 2 / lam + 6 / lam ^ 2) := by
  have hlim_neg : -16 * Real.pi ^ 2 + 2 * Real.pi ^ 4 / 3 < 0 := by
    have hpos := forty_eight_sub_two_pi_sq_pos
    have hpi2 : 0 < Real.pi ^ 2 := by positivity
    nlinarith
  have hev_neg := (tendsto_chargeRatio_thirdOrder hu).eventually (Iio_mem_nhds hlim_neg)
  have hlt_eps : 6 * Real.pi ^ 2 - Real.pi ^ 2 * ε < 6 * Real.pi ^ 2 := by
    have : 0 < Real.pi ^ 2 * ε := by positivity
    linarith
  have hev_low := (tendsto_chargeRatio_secondOrder hu).eventually (Ioi_mem_nhds hlt_eps)
  filter_upwards [eventually_gt_atTop (0 : ℝ), hev_low, hev_neg] with lam hlam hlow hhigh
  have hlam2_pos : 0 < lam ^ 2 := pow_pos hlam 2
  have hlam3_pos : 0 < lam ^ 3 := pow_pos hlam 3
  constructor
  · have hlow' : 6 * Real.pi ^ 2 - Real.pi ^ 2 * ε <
        lam ^ 2 * (singleIonChargeRatio lam (u lam) - (Real.pi ^ 2 / 2 - 2 * Real.pi ^ 2 / lam)) :=
      hlow
    have hdiv : (6 * Real.pi ^ 2 - Real.pi ^ 2 * ε) / lam ^ 2 <
        singleIonChargeRatio lam (u lam) - (Real.pi ^ 2 / 2 - 2 * Real.pi ^ 2 / lam) := by
      rw [div_lt_iff₀ hlam2_pos]; linarith
    have hrew : Real.pi ^ 2 * (1 / 2 - 2 / lam + (6 - ε) / lam ^ 2) =
        (Real.pi ^ 2 / 2 - 2 * Real.pi ^ 2 / lam) +
          (6 * Real.pi ^ 2 - Real.pi ^ 2 * ε) / lam ^ 2 := by ring
    linarith
  · have hprod_neg : lam ^ 3 * (singleIonChargeRatio lam (u lam) -
        (Real.pi ^ 2 / 2 - 2 * Real.pi ^ 2 / lam + 6 * Real.pi ^ 2 / lam ^ 2)) < 0 := hhigh
    have hdiff_neg : singleIonChargeRatio lam (u lam) -
        (Real.pi ^ 2 / 2 - 2 * Real.pi ^ 2 / lam + 6 * Real.pi ^ 2 / lam ^ 2) < 0 := by
      nlinarith
    have hrew : Real.pi ^ 2 * (1 / 2 - 2 / lam + 6 / lam ^ 2) =
        Real.pi ^ 2 / 2 - 2 * Real.pi ^ 2 / lam + 6 * Real.pi ^ 2 / lam ^ 2 := by ring
    linarith

/-! ### Asymptotic expansion and divergence of `singleIonIntegral` (`eq:2.01`) -/

/-- Quadratic remainder bound `(2.01)`:
`singleIonIntegral (singleIonSol lam) - (2 / π ^ 2) * (lam + 4 + 4 / lam) = O(1 / lam ^ 2)` as
`lam → ∞`. -/
theorem singleIonIntegral_sub_isBigO :
    (fun lam ↦ singleIonIntegral (singleIonSol lam) - (2 / Real.pi ^ 2) * (lam + 4 + 4 / lam))
      =O[atTop] fun lam ↦ 1 / lam ^ 2 := by
  let Q : ℝ → ℝ := fun lam ↦
    Real.pi ^ 2 * (1 / 2 - 2 / lam + 6 / lam ^ 2 - (48 - 2 * Real.pi ^ 2) / (3 * lam ^ 3))
  let R_J : ℝ → ℝ := fun lam ↦ singleIonChargeRatio lam (singleIonSol lam) - Q lam
  obtain ⟨K, hK_nn, hRJ_bound⟩ :=
    eventually_abs_le_of_isBigO_inv_pow singleIonChargeRatio_sub_isBigO
  have hJ_lim : Tendsto (fun lam ↦ singleIonChargeRatio lam (singleIonSol lam))
      atTop (𝓝 (Real.pi ^ 2 / 2)) :=
    tendsto_singleIonChargeRatio_atTop
      ((eventually_gt_atTop (0 : ℝ)).mono fun _ hlam ↦ singleIonSol_isSingleIonSol hlam)
  have hJ_ge : ∀ᶠ lam in atTop, Real.pi ^ 2 / 4 ≤ singleIonChargeRatio lam (singleIonSol lam) := by
    have hlt : Real.pi ^ 2 / 4 < Real.pi ^ 2 / 2 := by
      have : 0 < Real.pi ^ 2 := by positivity
      linarith
    filter_upwards [hJ_lim.eventually (Ioi_mem_nhds hlt)] with lam h
    exact le_of_lt h
  let c₃ := 48 - 2 * Real.pi ^ 2
  let M_num := |2 * c₃ / 3 - 32| + (8 * c₃ / 3 + 48) + 8 * c₃ / 3 + 18 * K
  refine isBigO_iff.mpr ⟨4 / Real.pi ^ 2 * M_num, ?_⟩
  filter_upwards [eventually_ge_atTop (1 : ℝ), hRJ_bound, hJ_ge] with lam hlam1 hRJ hJ
  have hlam : 0 < lam := zero_lt_one.trans_le hlam1
  have hne : lam ≠ 0 := hlam.ne'
  have hJ_pos : 0 < singleIonChargeRatio lam (singleIonSol lam) :=
    lt_of_lt_of_le (by positivity) hJ
  have hI_eq : singleIonIntegral (singleIonSol lam) =
      lam / singleIonChargeRatio lam (singleIonSol lam) := by
    have hdef := singleIonChargeRatio_def lam (singleIonSol lam)
    have hI_pos := (singleIonSol_isSingleIonSol hlam).singleIonIntegral_pos
    rw [hdef]; field_simp [hI_pos.ne']
  rw [hI_eq]
  let J := singleIonChargeRatio lam (singleIonSol lam)
  have hJ_decomp : J = Q lam + R_J lam := by dsimp only [J, R_J]; ring
  have hnum_id : lam - (2 / Real.pi ^ 2) * (lam + 4 + 4 / lam) * J =
      ((2 * c₃ / 3 - 32) / lam ^ 2 + (8 * c₃ / 3 - 48) / lam ^ 3 + (8 * c₃ / 3) / lam ^ 4) -
        (2 / Real.pi ^ 2) * (lam + 4 + 4 / lam) * R_J lam := by
    rw [hJ_decomp]
    dsimp only [Q, c₃]
    have hpi2 : Real.pi ^ 2 ≠ 0 := by positivity
    have hcancel : 2 / Real.pi ^ 2 * (lam + 4 + 4 / lam) *
        (Real.pi ^ 2 * (1 / 2 - 2 / lam + 6 / lam ^ 2 - (48 - 2 * Real.pi ^ 2) / (3 * lam ^ 3))) =
        2 * (lam + 4 + 4 / lam) *
          (1 / 2 - 2 / lam + 6 / lam ^ 2 - (48 - 2 * Real.pi ^ 2) / (3 * lam ^ 3)) := by
      field_simp [hpi2]
    have hl : lam * lam⁻¹ = 1 := mul_inv_cancel₀ hne
    calc
      lam - 2 / Real.pi ^ 2 * (lam + 4 + 4 / lam) *
          (Real.pi ^ 2 * (1 / 2 - 2 / lam + 6 / lam ^ 2 - (48 - 2 * Real.pi ^ 2) / (3 * lam ^ 3)) +
            R_J lam)
          = (lam - 2 * (lam + 4 + 4 * lam⁻¹) *
              (1 / 2 - 2 * lam⁻¹ + 6 * (lam⁻¹) ^ 2 -
                (48 - 2 * Real.pi ^ 2) / 3 * (lam⁻¹) ^ 3)) -
              2 / Real.pi ^ 2 * (lam + 4 + 4 / lam) * R_J lam := by
          rw [mul_add, hcancel]
          simp only [div_eq_mul_inv, inv_pow, mul_inv]; ring
      _ = (4 * (lam * lam⁻¹ - 1) + 12 * (1 - lam * lam⁻¹) * lam⁻¹ +
            (16 - 48 + (2 * (48 - 2 * Real.pi ^ 2) / 3) * (lam * lam⁻¹)) * (lam⁻¹) ^ 2 +
            (8 * (48 - 2 * Real.pi ^ 2) / 3 - 48) * (lam⁻¹) ^ 3 +
            (8 * (48 - 2 * Real.pi ^ 2) / 3) * (lam⁻¹) ^ 4) -
            2 / Real.pi ^ 2 * (lam + 4 + 4 / lam) * R_J lam := by ring
      _ = ((2 * (48 - 2 * Real.pi ^ 2) / 3 - 32) / lam ^ 2 +
            (8 * (48 - 2 * Real.pi ^ 2) / 3 - 48) / lam ^ 3 +
            (8 * (48 - 2 * Real.pi ^ 2) / 3) / lam ^ 4) -
            2 / Real.pi ^ 2 * (lam + 4 + 4 / lam) * R_J lam := by
          rw [hl]; simp only [div_eq_mul_inv, inv_pow]; ring
  have hdiff_id : lam / J - (2 / Real.pi ^ 2) * (lam + 4 + 4 / lam) =
      (lam - (2 / Real.pi ^ 2) * (lam + 4 + 4 / lam) * J) / J := by
    rw [sub_div, mul_div_cancel_right₀ _ hJ_pos.ne']
  have hc3_pos : 0 < c₃ := forty_eight_sub_two_pi_sq_pos
  have hpow3 := inv_pow_le_inv_pow_of_le hlam1 (m := 2) (n := 3) (by omega)
  have hpow4 := inv_pow_le_inv_pow_of_le hlam1 (m := 2) (n := 4) (by omega)
  have hpow5 := inv_pow_le_inv_pow_of_le hlam1 (m := 2) (n := 5) (by omega)
  have hb_poly : |(2 * c₃ / 3 - 32) / lam ^ 2 + (8 * c₃ / 3 - 48) / lam ^ 3 +
      (8 * c₃ / 3) / lam ^ 4| ≤
      (|2 * c₃ / 3 - 32| + (8 * c₃ / 3 + 48) + 8 * c₃ / 3) * (1 / lam ^ 2) := by
    have ha1 : |(2 * c₃ / 3 - 32) / lam ^ 2| = |2 * c₃ / 3 - 32| * (1 / lam ^ 2) := by
      rw [abs_div, abs_of_pos (pow_pos hlam 2), div_eq_mul_one_div]
    have ha2 : |(8 * c₃ / 3 - 48) / lam ^ 3| ≤ (8 * c₃ / 3 + 48) * (1 / lam ^ 2) := by
      rw [abs_div, abs_of_pos (pow_pos hlam 3), div_eq_mul_one_div]
      have hnum : |8 * c₃ / 3 - 48| ≤ 8 * c₃ / 3 + 48 := by
        calc
          |8 * c₃ / 3 - 48| ≤ |8 * c₃ / 3| + |(48 : ℝ)| := abs_sub _ _
          _ = 8 * c₃ / 3 + 48 := by rw [abs_of_pos (by positivity), abs_of_pos (by norm_num)]
      exact (mul_le_mul_of_nonneg_right hnum (by positivity)).trans
        (mul_le_mul_of_nonneg_left hpow3 (by positivity))
    have ha3 : |(8 * c₃ / 3) / lam ^ 4| ≤ (8 * c₃ / 3) * (1 / lam ^ 2) := by
      rw [abs_of_pos (by positivity), div_eq_mul_one_div]
      exact mul_le_mul_of_nonneg_left hpow4 (by positivity)
    set T₁ := (2 * c₃ / 3 - 32) / lam ^ 2
    set T₂ := (8 * c₃ / 3 - 48) / lam ^ 3
    set T₃ := (8 * c₃ / 3) / lam ^ 4
    calc
      |T₁ + T₂ + T₃| ≤ |T₁ + T₂| + |T₃| := abs_add_le _ _
      _ ≤ |T₁| + |T₂| + |T₃| := by linarith [abs_add_le T₁ T₂]
      _ ≤ |2 * c₃ / 3 - 32| * (1 / lam ^ 2) + (8 * c₃ / 3 + 48) * (1 / lam ^ 2) +
            (8 * c₃ / 3) * (1 / lam ^ 2) := by linarith
      _ = (|2 * c₃ / 3 - 32| + (8 * c₃ / 3 + 48) + 8 * c₃ / 3) * (1 / lam ^ 2) := by ring
  have hb_rem : |(2 / Real.pi ^ 2) * (lam + 4 + 4 / lam) * R_J lam| ≤
      18 * K * (1 / lam ^ 2) := by
    have h2pi_le : 2 / Real.pi ^ 2 ≤ 2 :=
      div_le_self (by norm_num) (by have := Real.pi_gt_three; nlinarith)
    rw [abs_mul, abs_mul, abs_of_pos (by positivity), abs_of_pos (by positivity)]
    calc
      2 / Real.pi ^ 2 * (lam + 4 + 4 / lam) * |R_J lam|
          ≤ 2 * (lam + 4 + 4 / lam) * (K * (1 / lam ^ 4)) := by gcongr
      _ = 2 * K * (1 / lam ^ 3) + 8 * K * (1 / lam ^ 4) + 8 * K * (1 / lam ^ 5) := by
          field_simp [hne]; ring
      _ ≤ 2 * K * (1 / lam ^ 2) + 8 * K * (1 / lam ^ 2) + 8 * K * (1 / lam ^ 2) :=
          add_le_add (add_le_add
            (mul_le_mul_of_nonneg_left hpow3 (by positivity))
            (mul_le_mul_of_nonneg_left hpow4 (by positivity)))
            (mul_le_mul_of_nonneg_left hpow5 (by positivity))
      _ = 18 * K * (1 / lam ^ 2) := by ring
  have hnum_le : |lam - (2 / Real.pi ^ 2) * (lam + 4 + 4 / lam) * J| ≤
      M_num * (1 / lam ^ 2) := by
    rw [hnum_id]
    set S₁ := (2 * c₃ / 3 - 32) / lam ^ 2 + (8 * c₃ / 3 - 48) / lam ^ 3 + (8 * c₃ / 3) / lam ^ 4
    set S₂ := (2 / Real.pi ^ 2) * (lam + 4 + 4 / lam) * R_J lam
    calc
      |S₁ - S₂| ≤ |S₁| + |S₂| := abs_sub _ _
      _ ≤ (|2 * c₃ / 3 - 32| + (8 * c₃ / 3 + 48) + 8 * c₃ / 3) * (1 / lam ^ 2) +
            18 * K * (1 / lam ^ 2) := add_le_add hb_poly hb_rem
      _ = M_num * (1 / lam ^ 2) := by dsimp only [M_num]; ring
  rw [Real.norm_eq_abs, Real.norm_of_nonneg (by positivity)]
  change |lam / J - (2 / Real.pi ^ 2) * (lam + 4 + 4 / lam)| ≤ _
  rw [hdiff_id, abs_div, abs_of_pos hJ_pos]
  calc
    |lam - (2 / Real.pi ^ 2) * (lam + 4 + 4 / lam) * J| / J
        ≤ |lam - (2 / Real.pi ^ 2) * (lam + 4 + 4 / lam) * J| / (Real.pi ^ 2 / 4) :=
        div_le_div_of_nonneg_left (abs_nonneg _) (by positivity) hJ
    _ ≤ (M_num * (1 / lam ^ 2)) / (Real.pi ^ 2 / 4) :=
        div_le_div_of_nonneg_right hnum_le (by positivity)
    _ = 4 / Real.pi ^ 2 * M_num * (1 / lam ^ 2) := by ring

/-- Three-term asymptotic expansion `(2.01)` of `singleIonIntegral (u lam)` for any family `u`
eventually solving `(1.05)–(1.06)`. -/
theorem singleIonIntegral_expansion {u : ℝ → ℝ → ℝ}
    (hu : ∀ᶠ lam in atTop, IsSingleIonSol lam (u lam)) :
    ∃ o : ℝ → ℝ, Tendsto o atTop (𝓝 0) ∧
      ∀ᶠ lam in atTop, singleIonIntegral (u lam) =
        (2 / Real.pi ^ 2) * (lam + 4 + (4 / lam) * (1 + o lam)) := by
  let o : ℝ → ℝ := fun lam ↦
    (Real.pi ^ 2 / 8) *
      (lam * (singleIonIntegral (u lam) - (2 / Real.pi ^ 2) * (lam + 4 + 4 / lam)))
  have heq : (fun lam ↦ lam *
      (singleIonIntegral (u lam) - (2 / Real.pi ^ 2) * (lam + 4 + 4 / lam))) =ᶠ[atTop]
      fun lam ↦ lam ^ 1 *
        (singleIonIntegral (singleIonSol lam) - (2 / Real.pi ^ 2) * (lam + 4 + 4 / lam)) := by
    filter_upwards [hu, eventually_gt_atTop (0 : ℝ)] with lam hsol hlam
    rw [pow_one, singleIonIntegral_congr (hsol.eqOn_singleIonSol hlam)]
  have hrem0 : Tendsto
      (fun lam ↦ lam * (singleIonIntegral (u lam) - (2 / Real.pi ^ 2) * (lam + 4 + 4 / lam)))
      atTop (𝓝 0) :=
    (tendsto_pow_mul_of_isBigO_inv_pow (k := 1) singleIonIntegral_sub_isBigO).congr' heq.symm
  have ho : Tendsto o atTop (𝓝 0) := by
    simpa [o] using hrem0.const_mul (Real.pi ^ 2 / 8)
  refine ⟨o, ho, ?_⟩
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with lam hlam
  have hne : lam ≠ 0 := hlam.ne'
  have hpi2 : Real.pi ^ 2 ≠ 0 := by positivity
  dsimp only [o]
  have hcancel : (4 / lam) * (1 + Real.pi ^ 2 / 8 *
      (lam * (singleIonIntegral (u lam) - 2 / Real.pi ^ 2 * (lam + 4 + 4 / lam)))) =
      4 / lam + Real.pi ^ 2 / 2 *
        (singleIonIntegral (u lam) - 2 / Real.pi ^ 2 * (lam + 4 + 4 / lam)) := by
    field_simp [hne]
    ring
  rw [hcancel]
  field_simp [hpi2]
  ring

/-- Divergence `(2.01)` of `singleIonIntegral (u lam)` to `+∞` as `λ → ∞`. -/
theorem tendsto_singleIonIntegral_atTop {u : ℝ → ℝ → ℝ}
    (hu : ∀ᶠ lam in atTop, IsSingleIonSol lam (u lam)) :
    Tendsto (fun lam ↦ singleIonIntegral (u lam)) atTop atTop := by
  obtain ⟨o, ho, hev⟩ := singleIonIntegral_expansion hu
  have ho_gt : ∀ᶠ lam in atTop, -1 < o lam :=
    ho.eventually (Ioi_mem_nhds (by norm_num : (-1 : ℝ) < 0))
  have hlin : Tendsto (fun lam : ℝ ↦ (2 / Real.pi ^ 2) * lam) atTop atTop :=
    tendsto_id.const_mul_atTop (by positivity)
  refine tendsto_atTop_mono' atTop ?_ hlin
  filter_upwards [eventually_gt_atTop (0 : ℝ), hev, ho_gt] with lam hlam hform ho_lam
  rw [hform]
  have hpos_term : 0 < (4 / lam) * (1 + o lam) :=
    mul_pos (by positivity) (by linarith)
  have hc_pos : 0 < 2 / Real.pi ^ 2 := by positivity
  nlinarith

end Papers.arxiv_2105_06626

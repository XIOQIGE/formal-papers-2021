module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Molla Basir Ahamed, Vasudevarao Allu,
   "Bohr-Rogosinski and improved Bohr type inequalities for certain fully starlike harmonic
   mappings", arXiv:2104.04509, https://arxiv.org/abs/2104.04509. Original paper copyright (c)
   2021 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2104_04509.BohrRadii
public import Papers.arxiv_2104_04509.CoefficientGrowth

import PaperLib.Analysis.HarmonicMapping.BoundaryDisc
import Mathlib.Analysis.Complex.ExponentialBounds
import TauCeti.AlgebraicTopology.Singular.InvarianceOfDomain
import TauCeti.Analysis.SpecialFunctions.Log.NegLogOneSub

/-!
# Source Discrepancies and Genuine-Carrier Counterexamples for `arXiv:2104.04509`

This module formalizes counterexamples on genuine `IsClassPH0 M` harmonic mappings (including the
extremal mapping `extremalHarmonic M`) and sharp quantitative bounds refuting four compiled-source
discrepancies in Ahamed–Allu (`arXiv:2104.04509`, `Ahamed-Allu-P3-06-04-2021.tex`), proved under
standard Lean axioms.

## Main declarations

* `Papers.arxiv_2104_04509.H2Paper`,
  `Papers.arxiv_2104_04509.H2Paper_one_tenth_three_fifths_neg`,
  `Papers.arxiv_2104_04509.exists_root_H2Paper_one_tenth_gt_three_fifths`,
  `Papers.arxiv_2104_04509.extremalHarmonic_one_tenth_refutes_H2Paper`:
  refutation of the published second Bohr equation (omitted $r^2$ term) using
  `extremalHarmonic (1 / 10)` at $z = 3 / 5$.
* `Papers.arxiv_2104_04509.H4Paper`,
  `Papers.arxiv_2104_04509.H4Paper_one_tenth_three_fourths_pos`,
  `Papers.arxiv_2104_04509.existsUnique_root_H4Paper_one_tenth_lt_three_fourths`,
  `Papers.arxiv_2104_04509.refined_bohr_ineq_holds_beyond_H4Paper`:
  refutation of the published fourth Bohr equation closed form at $M = 1 / 10$ and $r = 3 / 4$.
* `Papers.arxiv_2104_04509.bohrRadius₃_one_tenth_lt_half`,
  `Papers.arxiv_2104_04509.jacobian_bohr_ineq_holds_at_half`:
  non-sharpness of `bohrRadius₃ (1 / 10)` due to the spurious $+ r$ term in `H3`.
* `Papers.arxiv_2104_04509.infDist_ge_0295_at_M_one`,
  `Papers.arxiv_2104_04509.infDist_extremalHarmonic_one_ne_distTarget`,
  `Papers.arxiv_2104_04509.bohrRogosinski_holds_beyond_bohrRadius₁_one`,
  `Papers.arxiv_2104_04509.area_bohr_holds_beyond_bohrRadius₂_one`,
  `Papers.arxiv_2104_04509.jacobian_bohr_holds_beyond_bohrRadius₃_one`,
  `Papers.arxiv_2104_04509.refined_bohr_holds_beyond_bohrRadius₄_one`:
  supercritical boundary-distance and sharpness refutations at $M = 1$.
* `Papers.arxiv_2104_04509.tendsto_H1_one_left`,
  `Papers.arxiv_2104_04509.not_tendsto_atTop_H1_one_left`,
  `Papers.arxiv_2104_04509.tendsto_norm_extremalHarmonic_one_neg_left`,
  `Papers.arxiv_2104_04509.lower_growth_extremalHarmonic_two_nine_tenths_strict_lt`:
  finite left limit of `H1 M` at $1$, failure of the radial `liminf` identity `\eqref{e-3.2}` for
  `extremalHarmonic 1` at $M = 1$, and strict gap in the lower growth bound of Lemma 1.9 for
  `extremalHarmonic 2` at `‖z‖ = 9 / 10`.

## Source correspondence

* `Ahamed-Allu-P3-06-04-2021.tex`: Lemma 1.9, `\eqref{e-2.4}`,
  `\eqref{e-2.5}`, `\eqref{e-2.6}`, `\eqref{e-3.2}`, `\eqref{e-3.8}`, and the limit assertion
  for $H_1$ at $r = 1$.

## Formalization Notes

All four compiled-source discrepancies and the finite boundary limit of $H_1$ are proved in this
module on `extremalHarmonic M` and `IsClassPH0 M`.
-/

@[expose] public section

namespace Papers.arxiv_2104_04509

open Filter MeasureTheory Metric Real Set Topology

/-! ### Parameter Benchmarks and Critical-Radius Estimates -/

section ParameterBenchmarks

/-- The parameter `M = 1 / 10` lies in the Bohr parameter range `(0, 1 / (2 * (log 4 - 1)))`. -/
theorem one_tenth_mem_bohrParamRange :
    (0 : ℝ) < 1 / 10 ∧ (1 / 10 : ℝ) < 1 / (2 * (Real.log 4 - 1)) := by
  refine ⟨by norm_num, ?_⟩
  have hlog4 : 1 < Real.log 4 := by rw [Real.log_four_eq]; linarith [Real.log_two_gt_d9]
  have hden : 0 < 2 * (Real.log 4 - 1) := by linarith
  rw [lt_div_iff₀ hden, Real.log_four_eq]
  linarith [Real.log_two_lt_d9]

/-- The parameter `M = 1 / 10` lies in the subcritical univalence range `M ≤ 1 / log 4`. -/
theorem one_tenth_le_one_div_log_four : (1 / 10 : ℝ) ≤ 1 / Real.log 4 := by
  have hlog4 : 0 < Real.log 4 := by rw [Real.log_four_eq]; linarith [Real.log_two_gt_d9]
  rw [le_div_iff₀ hlog4, Real.log_four_eq]
  linarith [Real.log_two_lt_d9]

/-- Numerical bounds `0.922741 < distTarget (1 / 10) < 0.922742`. -/
theorem distTarget_one_tenth_bounds :
    922741 / 1000000 < distTarget (1 / 10) ∧ distTarget (1 / 10) < 922742 / 1000000 := by
  rw [distTarget_def]
  constructor <;> linarith [Real.log_two_gt_d9, Real.log_two_lt_d9]

/-- The parameter `M = 1` lies in the supercritical range `(1 / log 4, 1 / (2 * (log 4 - 1)))`. -/
theorem one_mem_supercritRange :
    1 / Real.log 4 < (1 : ℝ) ∧ (1 : ℝ) < 1 / (2 * (Real.log 4 - 1)) := by
  refine ⟨?_, one_mem_bohrParamRange.2⟩
  have hlog4 : 0 < Real.log 4 := by rw [Real.log_four_eq]; linarith [Real.log_two_gt_d9]
  rw [div_lt_iff₀ hlog4, one_mul, Real.log_four_eq]
  linarith [Real.log_two_gt_d9]

/-- At `M = 1`, the univalence critical radius satisfies `3 / 5 < critRadius 1`. -/
theorem three_fifths_lt_critRadius_one : (3 / 5 : ℝ) < critRadius 1 := by
  rw [critRadius_def, lt_min_iff]
  refine ⟨by norm_num, ?_⟩
  have hexp_sq : Real.exp (1 / 2) ^ 2 = Real.exp 1 := by
    rw [sq, ← Real.exp_add]
    norm_num
  have hexp_pos : 0 < Real.exp (1 / 2) := Real.exp_pos _
  have hsq : (8 / 5 : ℝ) ^ 2 < Real.exp (1 / 2) ^ 2 := by
    rw [hexp_sq]
    linarith [Real.exp_one_gt_d9]
  have h85 : (8 / 5 : ℝ) < Real.exp (1 / 2) := by nlinarith
  linarith

end ParameterBenchmarks

/-! ### General Bohr Inequality Upper-Bound Bridges -/

section InequalityBridges

private lemma tsum_coeff_sum_le_mul_phiSeries {M : ℝ} {f : ℂ → ℂ} (hf : IsClassPH0 M f)
    {z : ℂ} {r : ℝ} (hzr : ‖z‖ ≤ r) (hr1 : r < 1) :
    ∑' n : ℕ, (‖holCoeff f (n + 2)‖ + ‖antiHolCoeff f (n + 2)‖) * ‖z‖ ^ (n + 2) ≤
      2 * M * phiSeries r := by
  have hz1 : ‖z‖ < 1 := hzr.trans_lt hr1
  have hz_ball : z ∈ ball (0 : ℂ) 1 := mem_ball_zero_iff.mpr hz1
  have hbound := hf.tsum_norm_holCoeff_add_antiHolCoeff_mul_pow_le (norm_nonneg z) hz1
  rw [← phiSeries_def] at hbound
  have hmono : phiSeries ‖z‖ ≤ phiSeries r :=
    strictMonoOn_phiSeries.monotoneOn ⟨norm_nonneg z, hz1⟩ ⟨(norm_nonneg z).trans hzr, hr1⟩ hzr
  exact hbound.trans (mul_le_mul_of_nonneg_left hmono (by linarith [hf.pos]))

/-- Upper bound on the Bohr–Rogosinski sum for `f ∈ IsClassPH0 M` on `‖z‖ ≤ r < 1` in terms of
`H1 M r + distTarget M`. -/
theorem IsClassPH0.bohrRogosinski_lhs_le_H1 {M : ℝ} {f : ℂ → ℂ} (hf : IsClassPH0 M f)
    {z : ℂ} {r : ℝ} (hzr : ‖z‖ ≤ r) (hr1 : r < 1) :
    ‖z‖ + ‖f z‖ +
        ∑' n : ℕ, (‖holCoeff f (n + 2)‖ + ‖antiHolCoeff f (n + 2)‖) * ‖z‖ ^ (n + 2) ≤
      H1 M r + distTarget M := by
  have hz1 : ‖z‖ < 1 := hzr.trans_lt hr1
  have hz_ball : z ∈ ball (0 : ℂ) 1 := mem_ball_zero_iff.mpr hz1
  have hfz := hf.norm_apply_le hz_ball
  rw [← phiSeries_def] at hfz
  have hphi_mono : phiSeries ‖z‖ ≤ phiSeries r :=
    strictMonoOn_phiSeries.monotoneOn ⟨norm_nonneg z, hz1⟩ ⟨(norm_nonneg z).trans hzr, hr1⟩ hzr
  have hcoeff := tsum_coeff_sum_le_mul_phiSeries hf hzr hr1
  rw [H1_def]
  have hM : 0 ≤ M := hf.pos.le
  nlinarith

/-- Upper bound on the area-Bohr sum (with `harmonicSubdiskArea`) for `f ∈ IsClassPH0 M` on
`‖z‖ ≤ r < 1` in terms of `H2 M r + distTarget M`. -/
theorem IsClassPH0.area_bohr_lhs_le_H2 {M : ℝ} {f : ℂ → ℂ} (hf : IsClassPH0 M f)
    {z : ℂ} {r : ℝ} (hzr : ‖z‖ ≤ r) (hr1 : r < 1) :
    ‖f z‖ +
        ∑' n : ℕ, (‖holCoeff f (n + 2)‖ + ‖antiHolCoeff f (n + 2)‖) * ‖z‖ ^ (n + 2) +
        harmonicSubdiskArea f ‖z‖ / Real.pi ≤
      H2 M r + distTarget M := by
  have hz1 : ‖z‖ < 1 := hzr.trans_lt hr1
  have hz_ball : z ∈ ball (0 : ℂ) 1 := mem_ball_zero_iff.mpr hz1
  have hfz := hf.norm_apply_le hz_ball
  rw [← phiSeries_def] at hfz
  have harea := hf.harmonicSubdiskArea_div_pi_le (norm_nonneg z) hz1
  rw [← areaSeries_def] at harea
  have hphi_mono : phiSeries ‖z‖ ≤ phiSeries r :=
    strictMonoOn_phiSeries.monotoneOn ⟨norm_nonneg z, hz1⟩ ⟨(norm_nonneg z).trans hzr, hr1⟩ hzr
  have harea_mono : areaSeries ‖z‖ ≤ areaSeries r :=
    strictMonoOn_areaSeries.monotoneOn ⟨norm_nonneg z, hz1⟩ ⟨(norm_nonneg z).trans hzr, hr1⟩ hzr
  have hcoeff := tsum_coeff_sum_le_mul_phiSeries hf hzr hr1
  have hsq : ‖z‖ ^ 2 ≤ r ^ 2 := pow_le_pow_left₀ (norm_nonneg z) hzr 2
  have hM : 0 ≤ M := hf.pos.le
  have hM2 : 0 ≤ 4 * M ^ 2 := by positivity
  rw [H2_def]
  nlinarith

/-- For `f ∈ IsClassPH0 M` and `‖z‖ < critRadius M`, the geometric subdisk volume
`(volume (f '' ball 0 ‖z‖)).toReal` equals `harmonicSubdiskArea f ‖z‖`. -/
theorem IsClassPH0.harmonicSubdiskArea_norm_eq_volume {M : ℝ} {f : ℂ → ℂ} (hf : IsClassPH0 M f)
    {z : ℂ} (hz : ‖z‖ < critRadius M) :
    harmonicSubdiskArea f ‖z‖ = (volume (f '' ball (0 : ℂ) ‖z‖)).toReal := by
  have hr1 : ‖z‖ ≤ 1 := (hz.trans_le (critRadius_le_one M)).le
  have hsub : ball (0 : ℂ) ‖z‖ ⊆ ball (0 : ℂ) (critRadius M) := ball_subset_ball hz.le
  refine hf.harmonicSubdiskArea_eq_toReal_volume_image hr1 (hf.injOn_critRadius.mono hsub)
    fun w hw ↦ ?_
  exact (hf.complexJacobian_pos_of_mem_ball_critRadius (hsub hw)).le

/-- True (corrected) upper bound on the Jacobian-Bohr sum for `f ∈ IsClassPH0 M` on `‖z‖ ≤ r < 1`.
-/
theorem IsClassPH0.jacobian_bohr_lhs_le_true {M : ℝ} {f : ℂ → ℂ} (hf : IsClassPH0 M f)
    {z : ℂ} {r : ℝ} (hzr : ‖z‖ ≤ r) (hr1 : r < 1) :
    ∑' n : ℕ, (‖holCoeff f (n + 2)‖ + ‖antiHolCoeff f (n + 2)‖) * ‖z‖ ^ (n + 2) +
        Real.sqrt |Complex.complexJacobian f z| * ‖z‖ ≤
      r + 2 * M * phiSeries r - 2 * M * r * Real.log (1 - r) := by
  have hz1 : ‖z‖ < 1 := hzr.trans_lt hr1
  have hz_ball : z ∈ ball (0 : ℂ) 1 := mem_ball_zero_iff.mpr hz1
  have hjac := hf.sqrt_abs_complexJacobian_le hz_ball le_rfl hz1
  have hjac_mul := mul_le_mul_of_nonneg_right hjac (norm_nonneg z)
  have hlog_mono : -Real.log (1 - ‖z‖) ≤ -Real.log (1 - r) := by
    have hzpos : 0 < 1 - ‖z‖ := sub_pos.mpr hz1
    have hrpos : 0 < 1 - r := sub_pos.mpr hr1
    linarith [Real.log_le_log hrpos (by linarith : 1 - r ≤ 1 - ‖z‖)]
  have hlog_nonneg : 0 ≤ -Real.log (1 - r) :=
    Real.neg_log_one_sub_nonneg ((norm_nonneg z).trans hzr) hr1.le
  have hmul_log : ‖z‖ * (-Real.log (1 - ‖z‖)) ≤ r * (-Real.log (1 - r)) :=
    mul_le_mul hzr hlog_mono (Real.neg_log_one_sub_nonneg (norm_nonneg z) hz1.le)
      ((norm_nonneg z).trans hzr)
  have hcoeff := tsum_coeff_sum_le_mul_phiSeries hf hzr hr1
  have hM2 : 0 ≤ 2 * M := by linarith [hf.pos]
  have hjac_le : Real.sqrt |Complex.complexJacobian f z| * ‖z‖ ≤
      r - 2 * M * r * Real.log (1 - r) := by
    have hmul' := mul_le_mul_of_nonneg_left hmul_log hM2
    linarith [show (1 - 2 * M * Real.log (1 - ‖z‖)) * ‖z‖ =
      ‖z‖ + 2 * M * (‖z‖ * (-Real.log (1 - ‖z‖))) by ring,
      show 2 * M * (r * (-Real.log (1 - r))) = -2 * M * r * Real.log (1 - r) by ring]
  linarith

/-- Upper bound on the Jacobian-Bohr sum for `f ∈ IsClassPH0 M` on `‖z‖ ≤ r < 1` in terms of
`H3 M r + distTarget M`. -/
theorem IsClassPH0.jacobian_bohr_lhs_le_H3 {M : ℝ} {f : ℂ → ℂ} (hf : IsClassPH0 M f)
    {z : ℂ} {r : ℝ} (hzr : ‖z‖ ≤ r) (hr1 : r < 1) :
    ∑' n : ℕ, (‖holCoeff f (n + 2)‖ + ‖antiHolCoeff f (n + 2)‖) * ‖z‖ ^ (n + 2) +
        Real.sqrt |Complex.complexJacobian f z| * ‖z‖ ≤
      H3 M r + distTarget M := by
  have hr0 : 0 ≤ r := (norm_nonneg z).trans hzr
  have htrue := hf.jacobian_bohr_lhs_le_true hzr hr1
  rw [H3_def]
  linarith

/-- Upper bound on the refined Bohr sum for `f ∈ IsClassPH0 M` on `‖z‖ ≤ r < 1` in terms of
`H4 M r + distTarget M`. -/
theorem IsClassPH0.refined_bohr_lhs_le_H4 {M : ℝ} {f : ℂ → ℂ} (hf : IsClassPH0 M f)
    {z : ℂ} {r : ℝ} (hzr : ‖z‖ ≤ r) (hr1 : r < 1) :
    ‖f z‖ ^ 2 +
        ∑' n : ℕ, (‖holCoeff f (n + 2)‖ + ‖antiHolCoeff f (n + 2)‖) * ‖z‖ ^ (n + 2) +
        (‖z‖ / (1 - ‖z‖)) *
          ∑' n : ℕ,
            (‖holCoeff f (n + 2)‖ + ‖antiHolCoeff f (n + 2)‖) ^ 2 * ‖z‖ ^ (2 * (n + 2)) ≤
      H4 M r + distTarget M := by
  have hz1 : ‖z‖ < 1 := hzr.trans_lt hr1
  have hz_ico : ‖z‖ ∈ Ico (0 : ℝ) 1 := ⟨norm_nonneg z, hz1⟩
  have hr_ico : r ∈ Ico (0 : ℝ) 1 := ⟨(norm_nonneg z).trans hzr, hr1⟩
  have hz_ball : z ∈ ball (0 : ℂ) 1 := mem_ball_zero_iff.mpr hz1
  have hfz := hf.norm_apply_le hz_ball
  rw [← phiSeries_def] at hfz
  have hfz_sq : ‖f z‖ ^ 2 ≤ (‖z‖ + 2 * M * phiSeries ‖z‖) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) hfz 2
  have hcoeff1 := hf.tsum_norm_holCoeff_add_antiHolCoeff_mul_pow_le (norm_nonneg z) hz1
  rw [← phiSeries_def] at hcoeff1
  have hmaj_ref := (hasSum_refinedSeries hz_ico).mul_left (4 * M ^ 2)
  have hterm_le : ∀ n : ℕ,
      (‖holCoeff f (n + 2)‖ + ‖antiHolCoeff f (n + 2)‖) ^ 2 * ‖z‖ ^ (2 * (n + 2)) ≤
        4 * M ^ 2 *
          (‖z‖ ^ (2 * (n + 2)) / (((n + 2 : ℕ) : ℝ) ^ 2 * ((n + 1 : ℕ) : ℝ) ^ 2)) := by
    intro n
    have hc := hf.norm_holCoeff_add_norm_antiHolCoeff_le n
    have hc_sq : (‖holCoeff f (n + 2)‖ + ‖antiHolCoeff f (n + 2)‖) ^ 2 ≤
        4 * M ^ 2 / (((n + 2 : ℕ) : ℝ) ^ 2 * ((n + 1 : ℕ) : ℝ) ^ 2) := by
      simpa [mul_pow, div_pow, show (2 : ℝ) ^ 2 = 4 by norm_num] using
        pow_le_pow_left₀ (add_nonneg (norm_nonneg _) (norm_nonneg _)) hc 2
    rw [show 4 * M ^ 2 * (‖z‖ ^ (2 * (n + 2)) /
        (((n + 2 : ℕ) : ℝ) ^ 2 * ((n + 1 : ℕ) : ℝ) ^ 2)) =
        (4 * M ^ 2 / (((n + 2 : ℕ) : ℝ) ^ 2 * ((n + 1 : ℕ) : ℝ) ^ 2)) * ‖z‖ ^ (2 * (n + 2))
      by ring]
    exact mul_le_mul_of_nonneg_right hc_sq (pow_nonneg (norm_nonneg z) _)
  have hs_sq : Summable fun n : ℕ ↦
      (‖holCoeff f (n + 2)‖ + ‖antiHolCoeff f (n + 2)‖) ^ 2 * ‖z‖ ^ (2 * (n + 2)) :=
    Summable.of_nonneg_of_le (fun _ ↦ by positivity) hterm_le hmaj_ref.summable
  have htsum_sq :
      ∑' n : ℕ, (‖holCoeff f (n + 2)‖ + ‖antiHolCoeff f (n + 2)‖) ^ 2 * ‖z‖ ^ (2 * (n + 2)) ≤
        4 * M ^ 2 * refinedSeries ‖z‖ := by
    rw [← hmaj_ref.tsum_eq]
    exact hs_sq.tsum_le_tsum hterm_le hmaj_ref.summable
  have hfac_nn : 0 ≤ ‖z‖ / (1 - ‖z‖) := div_nonneg (norm_nonneg z) (sub_pos.mpr hz1).le
  have hterm3 :
      (‖z‖ / (1 - ‖z‖)) *
          ∑' n : ℕ,
            (‖holCoeff f (n + 2)‖ + ‖antiHolCoeff f (n + 2)‖) ^ 2 * ‖z‖ ^ (2 * (n + 2)) ≤
        (4 * M ^ 2 * ‖z‖ / (1 - ‖z‖)) * refinedSeries ‖z‖ := by
    calc (‖z‖ / (1 - ‖z‖)) *
          ∑' n : ℕ,
            (‖holCoeff f (n + 2)‖ + ‖antiHolCoeff f (n + 2)‖) ^ 2 * ‖z‖ ^ (2 * (n + 2))
        ≤ (‖z‖ / (1 - ‖z‖)) * (4 * M ^ 2 * refinedSeries ‖z‖) :=
          mul_le_mul_of_nonneg_left htsum_sq hfac_nn
      _ = (4 * M ^ 2 * ‖z‖ / (1 - ‖z‖)) * refinedSeries ‖z‖ := by ring
  have hle_H4_z :
      ‖f z‖ ^ 2 +
          ∑' n : ℕ, (‖holCoeff f (n + 2)‖ + ‖antiHolCoeff f (n + 2)‖) * ‖z‖ ^ (n + 2) +
          (‖z‖ / (1 - ‖z‖)) *
            ∑' n : ℕ,
              (‖holCoeff f (n + 2)‖ + ‖antiHolCoeff f (n + 2)‖) ^ 2 * ‖z‖ ^ (2 * (n + 2)) ≤
        H4 M ‖z‖ + distTarget M := by
    rw [H4_def]
    linarith
  have hmono := strictMonoOn_H4 hf.pos.le |>.monotoneOn hz_ico hr_ico hzr
  linarith

end InequalityBridges

/-! ### (A) Omitted `r^2` Term in the Published Second Bohr Equation (`H2Paper`) -/

section AreaEquationErratum

/-- Published closed form of the second Bohr equation with the `r^2` term omitted. -/
noncomputable def H2Paper (M r : ℝ) : ℝ :=
  r + 4 * M * phiSeries r + 4 * M ^ 2 * areaSeries r - distTarget M

/-- Definitional formula for `H2Paper`. -/
lemma H2Paper_def (M r : ℝ) :
    H2Paper M r = r + 4 * M * phiSeries r + 4 * M ^ 2 * areaSeries r - distTarget M := rfl

/-- Continuity of `H2Paper M` on `[0, 1)`. -/
theorem continuousOn_H2Paper (M : ℝ) : ContinuousOn (H2Paper M) (Ico (0 : ℝ) 1) := by
  have heq : H2Paper M = fun r : ℝ ↦
      r + 4 * M * phiSeries r + 4 * M ^ 2 * areaSeries r - distTarget M :=
    funext (H2Paper_def M)
  rw [heq]
  exact (((continuousOn_id.add (continuousOn_const.mul continuousOn_phiSeries)).add
    (continuousOn_const.mul continuousOn_areaSeries)).sub continuousOn_const)

/-- Strict monotonicity of `H2Paper M` on `[0, 1)` for `0 ≤ M`. -/
theorem strictMonoOn_H2Paper {M : ℝ} (hM : 0 ≤ M) : StrictMonoOn (H2Paper M) (Ico (0 : ℝ) 1) := by
  intro r₁ hr₁ r₂ hr₂ hr₁₂
  rw [H2Paper_def, H2Paper_def]
  have hphi := (strictMonoOn_phiSeries hr₁ hr₂ hr₁₂).le
  have harea := (strictMonoOn_areaSeries hr₁ hr₂ hr₁₂).le
  have hM2 : 0 ≤ 4 * M ^ 2 := by positivity
  nlinarith

/-- At `M = 1 / 10` and `r = 3 / 5`, `H2Paper (1 / 10) (3 / 5) < 0`. -/
theorem H2Paper_one_tenth_three_fifths_neg : H2Paper (1 / 10) (3 / 5) < 0 := by
  rw [H2Paper_def]
  have hr : (3 / 5 : ℝ) ∈ Ico (0 : ℝ) 1 := by norm_num
  have hphi := phiSeries_le_sq_div_two_mul_one_sub hr
  have harea := areaSeries_le_pow_four_div_two_mul_one_sub_sq hr
  norm_num at hphi harea
  linarith [distTarget_one_tenth_bounds.1]

/-- Existence and uniqueness of the root of `H2Paper (1 / 10)` in `(0, 1)`. -/
theorem existsUnique_root_H2Paper_one_tenth :
    ∃! r₀ ∈ Ioo (0 : ℝ) 1, H2Paper (1 / 10) r₀ = 0 := by
  have hcont : ContinuousOn (H2Paper (1 / 10)) (Icc (3 / 5 : ℝ) (19 / 20)) :=
    (continuousOn_H2Paper (1 / 10)).mono fun x hx ↦ ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have hneg := H2Paper_one_tenth_three_fifths_neg
  have hpos : 0 < H2Paper (1 / 10) (19 / 20) := by
    rw [H2Paper_def]
    have hr : (19 / 20 : ℝ) ∈ Ico (0 : ℝ) 1 := by norm_num
    have hphi := phiSeries_nonneg hr
    have harea := areaSeries_nonneg hr
    linarith [distTarget_one_tenth_bounds.2]
  obtain ⟨r₀, hr₀_icc, hr₀_eq⟩ := intermediate_value_Icc (by norm_num) hcont ⟨hneg.le, hpos.le⟩
  have hr₀_ne : r₀ ≠ 3 / 5 := fun h ↦ by rw [h] at hr₀_eq; linarith
  have hr₀_mem : r₀ ∈ Ioo (0 : ℝ) 1 := ⟨by linarith [hr₀_icc.1], by linarith [hr₀_icc.2]⟩
  refine ⟨r₀, ⟨hr₀_mem, hr₀_eq⟩, fun x ⟨hx, hx_eq⟩ ↦ ?_⟩
  exact (strictMonoOn_H2Paper (by norm_num)).injOn ⟨hx.1.le, hx.2⟩ ⟨hr₀_mem.1.le, hr₀_mem.2⟩
    (hx_eq.trans hr₀_eq.symm)

/-- The root of `H2Paper (1 / 10)` in `(0, 1)` lies strictly above `3 / 5`. -/
theorem exists_root_H2Paper_one_tenth_gt_three_fifths :
    ∃ r₀ ∈ Ioo (0 : ℝ) 1, H2Paper (1 / 10) r₀ = 0 ∧ (3 / 5 : ℝ) < r₀ := by
  obtain ⟨r₀, ⟨hr₀_mem, hr₀_eq⟩, _⟩ := existsUnique_root_H2Paper_one_tenth
  have hneg := H2Paper_one_tenth_three_fifths_neg
  have hlt : (3 / 5 : ℝ) < r₀ := by
    by_contra hle
    have h0 := (strictMonoOn_H2Paper (M := 1 / 10) (by norm_num)).monotoneOn
      ⟨hr₀_mem.1.le, hr₀_mem.2⟩ ⟨by norm_num, by norm_num⟩ (not_lt.mp hle)
    linarith
  exact ⟨r₀, hr₀_mem, hr₀_eq, hlt⟩

private lemma area_bohr_extremal_one_tenth_three_fifths_ge :
    distTarget (1 / 10) <
      ‖extremalHarmonic (1 / 10) ((3 / 5 : ℝ) : ℂ)‖ +
        ∑' n : ℕ,
          (‖holCoeff (extremalHarmonic (1 / 10)) (n + 2)‖ +
            ‖antiHolCoeff (extremalHarmonic (1 / 10)) (n + 2)‖) *
            ‖((3 / 5 : ℝ) : ℂ)‖ ^ (n + 2) +
        harmonicSubdiskArea (extremalHarmonic (1 / 10)) (3 / 5) / Real.pi := by
  have hM : (0 : ℝ) < 1 / 10 := by norm_num
  have hr : (3 / 5 : ℝ) ∈ Ico (0 : ℝ) 1 := by norm_num
  have hnorm_z : ‖((3 / 5 : ℝ) : ℂ)‖ = 3 / 5 := Complex.norm_of_nonneg (by norm_num)
  have hnorm_f : ‖extremalHarmonic (1 / 10) ((3 / 5 : ℝ) : ℂ)‖ =
      3 / 5 + 2 * (1 / 10) * phiSeries (3 / 5) := by
    rw [norm_extremalHarmonic_ofReal_nonneg hM (by norm_num) (by norm_num), phiSeries_def]
  have hsum_coeff :
      (∑' n : ℕ,
        (‖holCoeff (extremalHarmonic (1 / 10)) (n + 2)‖ +
          ‖antiHolCoeff (extremalHarmonic (1 / 10)) (n + 2)‖) *
          ‖((3 / 5 : ℝ) : ℂ)‖ ^ (n + 2)) =
        2 * (1 / 10) * phiSeries (3 / 5) := by
    have hphi := (hasSum_phiSeries (r := (3 / 5 : ℝ)) (by norm_num)).mul_left (2 * (1 / 10))
    rw [← hphi.tsum_eq]
    refine tsum_congr fun n ↦ ?_
    rw [holCoeff_extremalHarmonic hM n, antiHolCoeff_extremalHarmonic hM (n + 2), norm_zero,
      add_zero, hnorm_z, norm_div,
      show (2 * (1 / 10 : ℝ) : ℂ) = ((2 * (1 / 10 : ℝ) : ℝ) : ℂ) by push_cast; rfl,
      Complex.norm_of_nonneg (by norm_num), Complex.norm_mul, Complex.norm_natCast,
      Complex.norm_natCast]
    ring
  have harea : harmonicSubdiskArea (extremalHarmonic (1 / 10)) (3 / 5) / Real.pi =
      (3 / 5 : ℝ) ^ 2 + 4 * (1 / 10) ^ 2 * areaSeries (3 / 5) := by
    rw [harmonicSubdiskArea_extremalHarmonic_div_pi_eq hM (by norm_num) (by norm_num),
      areaSeries_def]
  have hphi_ge := phiSeries_ge_sq_div_two hr
  have harea_ge := areaSeries_ge_pow_four_div_two hr
  rw [hnorm_f, hsum_coeff, harea]
  norm_num at hphi_ge harea_ge
  linarith [distTarget_one_tenth_bounds.2]

/-- Genuine-carrier refutation of the published second Bohr equation (`H2Paper`) using
`extremalHarmonic (1 / 10)` at `z = (3 / 5 : ℂ)` (where `3 / 5` lies strictly below the root of
`H2Paper (1 / 10)`). -/
theorem extremalHarmonic_one_tenth_refutes_H2Paper :
    IsClassPH0 (1 / 10) (extremalHarmonic (1 / 10)) ∧
      (0 : ℝ) < 1 / 10 ∧ (1 / 10 : ℝ) < 1 / (2 * (Real.log 4 - 1)) ∧
      Metric.infDist (extremalHarmonic (1 / 10) 0)
        (frontier (extremalHarmonic (1 / 10) '' Metric.ball (0 : ℂ) 1)) <
        ‖extremalHarmonic (1 / 10) ((3 / 5 : ℝ) : ℂ)‖ +
          ∑' n : ℕ,
            (‖holCoeff (extremalHarmonic (1 / 10)) (n + 2)‖ +
              ‖antiHolCoeff (extremalHarmonic (1 / 10)) (n + 2)‖) *
              ‖((3 / 5 : ℝ) : ℂ)‖ ^ (n + 2) +
          (MeasureTheory.volume
            (extremalHarmonic (1 / 10) '' Metric.ball (0 : ℂ) (3 / 5))).toReal / Real.pi := by
  have hM := one_tenth_mem_bohrParamRange
  have hM_le := one_tenth_le_one_div_log_four
  have hf := isClassPH0_extremalHarmonic hM.1
  have hcrit : critRadius (1 / 10) = 1 := critRadius_eq_one_of_le hM.1 hM_le
  have hvol : harmonicSubdiskArea (extremalHarmonic (1 / 10)) (3 / 5) =
      (volume (extremalHarmonic (1 / 10) '' ball (0 : ℂ) (3 / 5))).toReal := by
    have hnorm : ‖((3 / 5 : ℝ) : ℂ)‖ = 3 / 5 := Complex.norm_of_nonneg (by norm_num)
    have hlt : ‖((3 / 5 : ℝ) : ℂ)‖ < critRadius (1 / 10) := by rw [hnorm, hcrit]; norm_num
    simpa [hnorm] using hf.harmonicSubdiskArea_norm_eq_volume hlt
  have hinf := infDist_frontier_extremalHarmonic hM.1 hM_le
  rw [← distTarget_def] at hinf
  refine ⟨hf, hM.1, hM.2, ?_⟩
  rw [hinf, ← hvol]
  exact area_bohr_extremal_one_tenth_three_fifths_ge

/-- Companion `harmonicSubdiskArea` form of `extremalHarmonic_one_tenth_refutes_H2Paper`. -/
theorem extremalHarmonic_one_tenth_refutes_H2Paper_harmonicSubdiskArea :
    Metric.infDist (extremalHarmonic (1 / 10) 0)
        (frontier (extremalHarmonic (1 / 10) '' Metric.ball (0 : ℂ) 1)) <
      ‖extremalHarmonic (1 / 10) ((3 / 5 : ℝ) : ℂ)‖ +
        ∑' n : ℕ,
          (‖holCoeff (extremalHarmonic (1 / 10)) (n + 2)‖ +
            ‖antiHolCoeff (extremalHarmonic (1 / 10)) (n + 2)‖) *
            ‖((3 / 5 : ℝ) : ℂ)‖ ^ (n + 2) +
        harmonicSubdiskArea (extremalHarmonic (1 / 10)) (3 / 5) / Real.pi := by
  have hinf := infDist_frontier_extremalHarmonic one_tenth_mem_bohrParamRange.1
    one_tenth_le_one_div_log_four
  rw [← distTarget_def] at hinf
  rw [hinf]
  exact area_bohr_extremal_one_tenth_three_fifths_ge

end AreaEquationErratum

/-! ### (B) Incorrect Closed Form in the Published Fourth Bohr Equation (`H4Paper`) -/

section RefinedEquationErratum

/-- Published closed form of the fourth Bohr equation. -/
noncomputable def H4Paper (M r : ℝ) : ℝ :=
  (r + 2 * M * phiSeries r) ^ 2 + 2 * M * phiSeries r - 2 * M * r * Real.log (1 - r) -
    distTarget M

/-- Definitional formula for `H4Paper`. -/
lemma H4Paper_def (M r : ℝ) :
    H4Paper M r =
      (r + 2 * M * phiSeries r) ^ 2 + 2 * M * phiSeries r - 2 * M * r * Real.log (1 - r) -
        distTarget M := rfl

/-- Continuity of `H4Paper M` on `[0, 1)`. -/
theorem continuousOn_H4Paper (M : ℝ) : ContinuousOn (H4Paper M) (Ico (0 : ℝ) 1) := by
  have heq : H4Paper M = fun r : ℝ ↦
      (r + 2 * M * phiSeries r) ^ 2 + 2 * M * phiSeries r - 2 * M * r * Real.log (1 - r) -
        distTarget M :=
    funext (H4Paper_def M)
  rw [heq]
  have hlog : ContinuousOn (fun r : ℝ ↦ Real.log (1 - r)) (Ico (0 : ℝ) 1) :=
    (continuousOn_const.sub continuousOn_id).log fun r hr ↦ by dsimp; linarith [hr.2]
  exact ((((continuousOn_id.add (continuousOn_const.mul continuousOn_phiSeries)).pow 2).add
    (continuousOn_const.mul continuousOn_phiSeries)).sub
    ((continuousOn_const.mul continuousOn_id).mul hlog)).sub continuousOn_const

/-- Strict monotonicity of `H4Paper M` on `[0, 1)` for `0 ≤ M`. -/
theorem strictMonoOn_H4Paper {M : ℝ} (hM : 0 ≤ M) : StrictMonoOn (H4Paper M) (Ico (0 : ℝ) 1) := by
  have hmono_log : MonotoneOn (fun r : ℝ ↦ r * (-Real.log (1 - r))) (Ico (0 : ℝ) 1) := by
    intro x hx y hy hxy
    have hxpos : 0 < 1 - x := sub_pos.mpr hx.2
    have hypos : 0 < 1 - y := sub_pos.mpr hy.2
    have hlog : -Real.log (1 - x) ≤ -Real.log (1 - y) := by
      linarith [Real.log_le_log hypos (by linarith : 1 - y ≤ 1 - x)]
    exact mul_le_mul hxy hlog (Real.neg_log_one_sub_nonneg hx.1 hx.2.le) hy.1
  intro r₁ hr₁ r₂ hr₂ hr₁₂
  rw [H4Paper_def, H4Paper_def]
  have hphi := (strictMonoOn_phiSeries hr₁ hr₂ hr₁₂).le
  have hbase1 : 0 ≤ r₁ + 2 * M * phiSeries r₁ := by nlinarith [hr₁.1, phiSeries_nonneg hr₁]
  have hbase_lt : r₁ + 2 * M * phiSeries r₁ < r₂ + 2 * M * phiSeries r₂ := by nlinarith
  have hsq : (r₁ + 2 * M * phiSeries r₁) ^ 2 < (r₂ + 2 * M * phiSeries r₂) ^ 2 := by nlinarith
  have hlog := hmono_log hr₁ hr₂ hr₁₂.le
  dsimp only at hlog
  nlinarith

private lemma phiSeries_three_terms_le {r : ℝ} (hr : r ∈ Ico (0 : ℝ) 1) :
    r ^ 2 / 2 + r ^ 3 / 6 + r ^ 4 / 12 ≤ phiSeries r := by
  rw [phiSeries_eq_tsum hr]
  have hs := summable_phiSeries hr
  have hsum := hs.sum_le_tsum (Finset.range 3) fun n _ ↦
    div_nonneg (pow_nonneg hr.1 _) (by positivity)
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add] at hsum
  norm_num at hsum
  exact hsum.trans_eq (tsum_congr fun n ↦ by push_cast; rfl)

/-- At `M = 1 / 10` and `r = 3 / 4`, `0 < H4Paper (1 / 10) (3 / 4)`. -/
theorem H4Paper_one_tenth_three_fourths_pos : 0 < H4Paper (1 / 10) (3 / 4) := by
  rw [H4Paper_def]
  have hr : (3 / 4 : ℝ) ∈ Ico (0 : ℝ) 1 := by norm_num
  have hphi := phiSeries_three_terms_le hr
  have hphi_nn := phiSeries_nonneg hr
  have hsq : ((3 / 4 : ℝ) + 2 * (1 / 10) *
      ((3 / 4 : ℝ) ^ 2 / 2 + (3 / 4 : ℝ) ^ 3 / 6 + (3 / 4 : ℝ) ^ 4 / 12)) ^ 2 ≤
      ((3 / 4 : ℝ) + 2 * (1 / 10) * phiSeries (3 / 4)) ^ 2 := by
    have h0 : (0 : ℝ) ≤ 3 / 4 + 2 * (1 / 10) *
        ((3 / 4 : ℝ) ^ 2 / 2 + (3 / 4 : ℝ) ^ 3 / 6 + (3 / 4 : ℝ) ^ 4 / 12) := by norm_num
    nlinarith
  have hlog : Real.log (1 - 3 / 4 : ℝ) = -2 * Real.log 2 := by
    rw [show (1 - 3 / 4 : ℝ) = (2 : ℝ) ^ (-2 : ℤ) by norm_num, Real.log_zpow]
    norm_num
  rw [hlog]
  norm_num at hphi hsq ⊢
  linarith [Real.log_two_gt_d9, distTarget_one_tenth_bounds.2]

/-- Existence and uniqueness of the root of `H4Paper (1 / 10)` in `(0, 1)`, strictly below `3 / 4`.
-/
theorem existsUnique_root_H4Paper_one_tenth_lt_three_fourths :
    (∃! r₀ ∈ Ioo (0 : ℝ) 1, H4Paper (1 / 10) r₀ = 0) ∧
      ∀ r₀ ∈ Ioo (0 : ℝ) 1, H4Paper (1 / 10) r₀ = 0 → r₀ < 3 / 4 := by
  have h0 : H4Paper (1 / 10) 0 < 0 := by
    rw [H4Paper_def, phiSeries_zero]
    norm_num
    exact distTarget_pos one_tenth_mem_bohrParamRange.2
  have hpos := H4Paper_one_tenth_three_fourths_pos
  have hcont : ContinuousOn (H4Paper (1 / 10)) (Icc (0 : ℝ) (3 / 4)) :=
    (continuousOn_H4Paper (1 / 10)).mono fun x hx ↦ ⟨hx.1, by linarith [hx.2]⟩
  obtain ⟨r₀, hr₀_icc, hr₀_eq⟩ := intermediate_value_Icc (by norm_num) hcont ⟨h0.le, hpos.le⟩
  have hr₀_ne0 : r₀ ≠ 0 := fun h ↦ by rw [h] at hr₀_eq; linarith
  have hr₀_ne34 : r₀ ≠ 3 / 4 := fun h ↦ by rw [h] at hr₀_eq; linarith
  have hr₀_mem : r₀ ∈ Ioo (0 : ℝ) 1 :=
    ⟨lt_of_le_of_ne hr₀_icc.1 hr₀_ne0.symm, by linarith [hr₀_icc.2]⟩
  have huniq : ∃! r ∈ Ioo (0 : ℝ) 1, H4Paper (1 / 10) r = 0 := by
    refine ⟨r₀, ⟨hr₀_mem, hr₀_eq⟩, fun x ⟨hx, hx_eq⟩ ↦ ?_⟩
    exact (strictMonoOn_H4Paper (by norm_num)).injOn ⟨hx.1.le, hx.2⟩ ⟨hr₀_mem.1.le, hr₀_mem.2⟩
      (hx_eq.trans hr₀_eq.symm)
  refine ⟨huniq, fun r hr hHr ↦ ?_⟩
  by_contra hle
  have hmono := (strictMonoOn_H4Paper (M := 1 / 10) (by norm_num)).monotoneOn
    ⟨by norm_num, by norm_num⟩ ⟨hr.1.le, hr.2⟩ (not_lt.mp hle)
  linarith

/-- At `M = 1 / 10`, the true fourth Bohr equation satisfies `H4 (1 / 10) (3 / 4) < 0`. -/
theorem H4_one_tenth_three_fourths_neg : H4 (1 / 10) (3 / 4) < 0 := by
  rw [H4_def]
  have hr : (3 / 4 : ℝ) ∈ Ico (0 : ℝ) 1 := by norm_num
  have hphi := phiSeries_le_sq_add_cube_tail hr
  have href := refinedSeries_le_pow_four_add_tail hr
  have hphi0 := phiSeries_nonneg hr
  have hsq : ((3 / 4 : ℝ) + 2 * (1 / 10) * phiSeries (3 / 4)) ^ 2 ≤
      ((3 / 4 : ℝ) + 2 * (1 / 10) * ((3 / 4 : ℝ) ^ 2 / 2 +
        (3 / 4 : ℝ) ^ 3 / (6 * (1 - 3 / 4)))) ^ 2 := by
    have h0 : (0 : ℝ) ≤ 3 / 4 + 2 * (1 / 10) * phiSeries (3 / 4) := by linarith
    nlinarith
  have hfac : (0 : ℝ) ≤ 4 * (1 / 10) ^ 2 * (3 / 4) / (1 - 3 / 4) := by norm_num
  have hterm : 4 * (1 / 10) ^ 2 * (3 / 4) / (1 - 3 / 4) * refinedSeries (3 / 4) ≤
      4 * (1 / 10) ^ 2 * (3 / 4) / (1 - 3 / 4) *
        ((3 / 4 : ℝ) ^ 4 / 4 + (3 / 4 : ℝ) ^ 6 / (36 * (1 - (3 / 4 : ℝ) ^ 2))) :=
    mul_le_mul_of_nonneg_left href hfac
  norm_num at hphi href hsq hterm ⊢
  linarith [distTarget_one_tenth_bounds.1]

/-- For every `f ∈ IsClassPH0 (1 / 10)` and every `z : ℂ` with `‖z‖ ≤ 3 / 4`, the refined Bohr
inequality holds strictly below `distTarget (1 / 10)` and strictly below the boundary distance of
`f`, strictly beyond the root of `H4Paper (1 / 10)`. -/
theorem refined_bohr_ineq_holds_beyond_H4Paper {f : ℂ → ℂ} (hf : IsClassPH0 (1 / 10) f)
    {z : ℂ} (hz : ‖z‖ ≤ 3 / 4) :
    (‖f z‖ ^ 2 +
        ∑' n : ℕ, (‖holCoeff f (n + 2)‖ + ‖antiHolCoeff f (n + 2)‖) * ‖z‖ ^ (n + 2) +
        (‖z‖ / (1 - ‖z‖)) *
          ∑' n : ℕ,
            (‖holCoeff f (n + 2)‖ + ‖antiHolCoeff f (n + 2)‖) ^ 2 * ‖z‖ ^ (2 * (n + 2)) <
        distTarget (1 / 10)) ∧
      (‖f z‖ ^ 2 +
          ∑' n : ℕ, (‖holCoeff f (n + 2)‖ + ‖antiHolCoeff f (n + 2)‖) * ‖z‖ ^ (n + 2) +
          (‖z‖ / (1 - ‖z‖)) *
            ∑' n : ℕ,
              (‖holCoeff f (n + 2)‖ + ‖antiHolCoeff f (n + 2)‖) ^ 2 * ‖z‖ ^ (2 * (n + 2)) <
          Metric.infDist (f 0) (frontier (f '' Metric.ball (0 : ℂ) 1))) := by
  have hle := hf.refined_bohr_lhs_le_H4 hz (by norm_num)
  have hlt_dist :
      ‖f z‖ ^ 2 +
          ∑' n : ℕ, (‖holCoeff f (n + 2)‖ + ‖antiHolCoeff f (n + 2)‖) * ‖z‖ ^ (n + 2) +
          (‖z‖ / (1 - ‖z‖)) *
            ∑' n : ℕ,
              (‖holCoeff f (n + 2)‖ + ‖antiHolCoeff f (n + 2)‖) ^ 2 * ‖z‖ ^ (2 * (n + 2)) <
        distTarget (1 / 10) := by
    linarith [H4_one_tenth_three_fourths_neg]
  have hinf := hf.le_infDist_frontier
  rw [← distTarget_def] at hinf
  exact ⟨hlt_dist, hlt_dist.trans_le hinf⟩

end RefinedEquationErratum

/-! ### (C) Spurious `+ r` in the Published Jacobian Bohr Equation (`H3`) -/

section JacobianSharpnessErratum

/-- Exact evaluation `H3 (1 / 10) (1 / 2) = (2 / 5) * Real.log 2 - 1 / 10 > 0`. -/
theorem H3_one_tenth_half_pos : 0 < H3 (1 / 10) (1 / 2) := by
  rw [H3_def, phiSeries_def, distTarget_def]
  have hlog : Real.log (1 - 1 / 2 : ℝ) = -Real.log 2 := by
    rw [show (1 - 1 / 2 : ℝ) = 2⁻¹ by norm_num, Real.log_inv]
  rw [hlog]
  linarith [Real.log_two_gt_d9]

/-- At `M = 1 / 10 ≤ 1 / log 4`, the published Jacobian Bohr radius satisfies
`bohrRadius₃ (1 / 10) < 1 / 2`. -/
theorem bohrRadius₃_one_tenth_lt_half : bohrRadius₃ (1 / 10) < 1 / 2 := by
  have hM := one_tenth_mem_bohrParamRange
  have hr : (1 / 2 : ℝ) ∈ Ico (0 : ℝ) 1 := by norm_num
  by_contra hle
  have h0 := (bohrRadius₃_le_iff hM.1 hM.2 hr).mpr (not_lt.mp hle)
  linarith [H3_one_tenth_half_pos]

/-- For every `f ∈ IsClassPH0 (1 / 10)` and every `z : ℂ` with `‖z‖ ≤ 1 / 2`, the Jacobian Bohr
inequality holds strictly (`≤ 3 / 5 < distTarget (1 / 10) ≤ infDist`), showing `bohrRadius₃` is
not best possible even in the subcritical regime `0 < M ≤ 1 / log 4`. -/
theorem jacobian_bohr_ineq_holds_at_half {f : ℂ → ℂ} (hf : IsClassPH0 (1 / 10) f)
    {z : ℂ} (hz : ‖z‖ ≤ 1 / 2) :
    (∑' n : ℕ, (‖holCoeff f (n + 2)‖ + ‖antiHolCoeff f (n + 2)‖) * ‖z‖ ^ (n + 2) +
        Real.sqrt |Complex.complexJacobian f z| * ‖z‖ < distTarget (1 / 10)) ∧
      (∑' n : ℕ, (‖holCoeff f (n + 2)‖ + ‖antiHolCoeff f (n + 2)‖) * ‖z‖ ^ (n + 2) +
          Real.sqrt |Complex.complexJacobian f z| * ‖z‖ <
          Metric.infDist (f 0) (frontier (f '' Metric.ball (0 : ℂ) 1))) := by
  have htrue := hf.jacobian_bohr_lhs_le_true hz (by norm_num)
  have hr_eq : (1 / 2 : ℝ) + 2 * (1 / 10) * phiSeries (1 / 2) -
      2 * (1 / 10) * (1 / 2) * Real.log (1 - 1 / 2) = 3 / 5 := by
    rw [phiSeries_def]
    ring
  have hlt_dist :
      ∑' n : ℕ, (‖holCoeff f (n + 2)‖ + ‖antiHolCoeff f (n + 2)‖) * ‖z‖ ^ (n + 2) +
          Real.sqrt |Complex.complexJacobian f z| * ‖z‖ <
        distTarget (1 / 10) := by
    rw [hr_eq] at htrue
    linarith [distTarget_one_tenth_bounds.1]
  have hinf := hf.le_infDist_frontier
  rw [← distTarget_def] at hinf
  exact ⟨hlt_dist, hlt_dist.trans_le hinf⟩

end JacobianSharpnessErratum

/-! ### (D) Supercritical Boundary-Distance and Sharpness Failure at `M = 1` -/

section SupercriticalFailure

private noncomputable def altTermThreeFifths (n : ℕ) : ℝ :=
  (-1 : ℝ) ^ (n + 1) * (3 / 5 : ℝ) ^ (n + 2) / (((n + 2 : ℕ) : ℝ) * ((n + 1 : ℕ) : ℝ))

private lemma altTermThreeFifths_pair_nonneg (k : ℕ) :
    0 ≤ altTermThreeFifths (2 * k + 5) + altTermThreeFifths (2 * k + 6) := by
  dsimp only [altTermThreeFifths]
  have hsign1 : (-1 : ℝ) ^ (2 * k + 5 + 1) = 1 := by
    rw [show 2 * k + 5 + 1 = 2 * (k + 3) by ring, pow_mul]
    norm_num
  have hsign2 : (-1 : ℝ) ^ (2 * k + 6 + 1) = -1 := by
    rw [show 2 * k + 6 + 1 = 2 * (k + 3) + 1 by ring, pow_succ, pow_mul]
    norm_num
  rw [hsign1, hsign2, one_mul, neg_one_mul, neg_div, ← sub_eq_add_neg, sub_nonneg]
  have hpow : (3 / 5 : ℝ) ^ (2 * k + 6 + 2) ≤ (3 / 5 : ℝ) ^ (2 * k + 5 + 2) :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
  have hden :
      ((2 * k + 5 + 2 : ℕ) : ℝ) * ((2 * k + 5 + 1 : ℕ) : ℝ) ≤
        ((2 * k + 6 + 2 : ℕ) : ℝ) * ((2 * k + 6 + 1 : ℕ) : ℝ) := by
    push_cast
    nlinarith
  exact div_le_div₀ (by positivity) hpow (by positivity) hden

private lemma three_fifths_growth_gt_0295 :
    (295 / 1000 : ℝ) < 3 / 5 + 2 * ((3 / 5 : ℝ) - (1 + 3 / 5) * Real.log (1 + 3 / 5)) := by
  have hsum := hasSum_alternating_pow_div_mul_pred (r := (3 / 5 : ℝ)) (by norm_num)
  change HasSum altTermThreeFifths (3 / 5 - (1 + 3 / 5) * Real.log (1 + 3 / 5)) at hsum
  have hs := hsum.summable
  have hsplit := hs.sum_add_tsum_nat_add 5
  rw [hsum.tsum_eq] at hsplit
  let b : ℕ → ℝ := fun m ↦ altTermThreeFifths (m + 5)
  have hsb : Summable b := (summable_nat_add_iff 5).mpr hs
  have htail_nn : 0 ≤ ∑' m : ℕ, b m := by
    have htend : Tendsto (fun N : ℕ ↦ ∑ m ∈ Finset.range (2 * N), b m) atTop (𝓝 (∑' m : ℕ, b m)) :=
      hsb.hasSum.tendsto_sum_nat.comp (tendsto_atTop_atTop.mpr fun M ↦ ⟨M, fun n hn ↦ by omega⟩)
    refine ge_of_tendsto htend (Eventually.of_forall fun N ↦ ?_)
    have hpair : ∑ m ∈ Finset.range (2 * N), b m =
        ∑ k ∈ Finset.range N, (b (2 * k) + b (2 * k + 1)) := by
      induction N with
      | zero => simp
      | succ k ih =>
        rw [show 2 * (k + 1) = 2 * k + 2 by ring, Finset.sum_range_succ, Finset.sum_range_succ,
          ih, Finset.sum_range_succ]
        ring
    rw [hpair]
    refine Finset.sum_nonneg fun k _ ↦ ?_
    dsimp only [b]
    rw [show 2 * k + 5 = 2 * k + 5 by rfl, show 2 * k + 1 + 5 = 2 * k + 6 by ring]
    exact altTermThreeFifths_pair_nonneg k
  have hfive : ∑ n ∈ Finset.range 5, altTermThreeFifths n = -1524672 / 10000000 := by
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, altTermThreeFifths]
    norm_num
  have hge : (-1524672 / 10000000 : ℝ) ≤ (3 / 5 : ℝ) - (1 + 3 / 5) * Real.log (1 + 3 / 5) := by
    have hts : ∑' n : ℕ, altTermThreeFifths (n + 5) = ∑' m : ℕ, b m := rfl
    linarith
  linarith

/-- At `M = 1`, every `f ∈ IsClassPH0 1` covers a disk around `f 0` of radius at least `295 / 1000`,
strictly larger than `distTarget 1 < 2275 / 10000`. -/
theorem infDist_ge_0295_at_M_one {f : ℂ → ℂ} (hf : IsClassPH0 1 f) :
    295 / 1000 ≤ Metric.infDist (f 0) (frontier (f '' Metric.ball (0 : ℂ) 1)) := by
  have hfH := hf.isClassH0.isClassH
  have h35_lt_crit : (3 / 5 : ℝ) < critRadius 1 := three_fifths_lt_critRadius_one
  have h35_lt_1 : (3 / 5 : ℝ) < 1 := by norm_num
  have hsub_crit : ball (0 : ℂ) (3 / 5) ⊆ ball (0 : ℂ) (critRadius 1) :=
    ball_subset_ball h35_lt_crit.le
  have hsub_cl : closedBall (0 : ℂ) (3 / 5) ⊆ ball (0 : ℂ) 1 := closedBall_subset_ball h35_lt_1
  have hball_sub : ball (f 0) (295 / 1000) ⊆ f '' ball (0 : ℂ) (3 / 5) := by
    refine Complex.ball_subset_image_ball_of_continuousOn_of_injOn (by norm_num)
      (hfH.continuousOn.mono hsub_cl) (hf.injOn_critRadius.mono hsub_crit) fun z hz ↦ ?_
    have hz_norm : ‖z‖ = 3 / 5 := mem_sphere_zero_iff_norm.mp hz
    have hlow := hf.le_norm_apply (hsub_cl (sphere_subset_closedBall hz))
    rw [hfH.apply_zero, sub_zero]
    rw [hz_norm] at hlow
    linarith [three_fifths_growth_gt_0295]
  have hopen_crit : IsOpen (f '' ball (0 : ℂ) (critRadius 1)) :=
    isOpen_ball.image_of_continuousOn_of_injOn (E := ℂ) (F := ℂ)
      (hfH.continuousOn.mono (ball_subset_ball (critRadius_le_one 1))) hf.injOn_critRadius rfl
  have hinterior : ball (f 0) (295 / 1000) ⊆ interior (f '' ball (0 : ℂ) 1) :=
    (hball_sub.trans (image_mono hsub_crit)).trans
      (interior_maximal (image_mono (ball_subset_ball (critRadius_le_one 1))) hopen_crit)
  refine (Metric.le_infDist hf.nonempty_frontier_image).mpr fun y hy ↦ ?_
  by_contra hlt
  push Not at hlt
  exact hy.2 (hinterior (by simpa [mem_ball, dist_comm] using hlt))

/-- Refutation of the boundary-distance equality for `extremalHarmonic 1` at `M = 1`. -/
theorem infDist_extremalHarmonic_one_ne_distTarget :
    Metric.infDist (extremalHarmonic 1 0)
        (frontier (extremalHarmonic 1 '' Metric.ball (0 : ℂ) 1)) ≠
      1 + 2 * (1 : ℝ) * (1 - 2 * Real.log 2) := by
  have hge := infDist_ge_0295_at_M_one (isClassPH0_extremalHarmonic zero_lt_one)
  have hlt := distTarget_one_bounds.2
  rw [distTarget_def] at hlt
  linarith

/-- At `M = 1`, `bohrRadius₁ 1 < 12 / 100`, yet the Bohr–Rogosinski inequality holds strictly for
every `f ∈ IsClassPH0 1` and `‖z‖ ≤ 12 / 100`. -/
theorem bohrRogosinski_holds_beyond_bohrRadius₁_one :
    bohrRadius₁ 1 < 12 / 100 ∧
      ∀ (f : ℂ → ℂ), IsClassPH0 1 f → ∀ z : ℂ, ‖z‖ ≤ 12 / 100 →
        ‖z‖ + ‖f z‖ +
            ∑' n : ℕ, (‖holCoeff f (n + 2)‖ + ‖antiHolCoeff f (n + 2)‖) * ‖z‖ ^ (n + 2) <
          Metric.infDist (f 0) (frontier (f '' Metric.ball (0 : ℂ) 1)) := by
  refine ⟨bohrRadius₁_one_lt, fun f hf z hz ↦ ?_⟩
  have h1 := hf.bohrRogosinski_lhs_le_H1 hz (by norm_num)
  have h2 := H1_one_lhs_lt_0295
  have h3 := infDist_ge_0295_at_M_one hf
  linarith

/-- At `M = 1`, `bohrRadius₂ 1 < 17 / 100`, yet the area-Bohr inequality holds strictly for every
`f ∈ IsClassPH0 1` and `‖z‖ ≤ 17 / 100`. -/
theorem area_bohr_holds_beyond_bohrRadius₂_one :
    bohrRadius₂ 1 < 17 / 100 ∧
      ∀ (f : ℂ → ℂ), IsClassPH0 1 f → ∀ z : ℂ, ‖z‖ ≤ 17 / 100 →
        ‖f z‖ +
            ∑' n : ℕ, (‖holCoeff f (n + 2)‖ + ‖antiHolCoeff f (n + 2)‖) * ‖z‖ ^ (n + 2) +
            (MeasureTheory.volume (f '' Metric.ball (0 : ℂ) ‖z‖)).toReal / Real.pi <
          Metric.infDist (f 0) (frontier (f '' Metric.ball (0 : ℂ) 1)) := by
  refine ⟨bohrRadius₂_one_lt, fun f hf z hz ↦ ?_⟩
  have hlt_crit : ‖z‖ < critRadius 1 := hz.trans_lt (by linarith [three_fifths_lt_critRadius_one])
  rw [← hf.harmonicSubdiskArea_norm_eq_volume hlt_crit]
  have h1 := hf.area_bohr_lhs_le_H2 hz (by norm_num)
  have h2 := H2_one_lhs_lt_0295
  have h3 := infDist_ge_0295_at_M_one hf
  linarith

/-- Companion `harmonicSubdiskArea` form of `area_bohr_holds_beyond_bohrRadius₂_one`. -/
theorem area_bohr_harmonicSubdiskArea_holds_beyond_bohrRadius₂_one {f : ℂ → ℂ} (hf : IsClassPH0 1 f)
    {z : ℂ} (hz : ‖z‖ ≤ 17 / 100) :
    ‖f z‖ +
        ∑' n : ℕ, (‖holCoeff f (n + 2)‖ + ‖antiHolCoeff f (n + 2)‖) * ‖z‖ ^ (n + 2) +
        harmonicSubdiskArea f ‖z‖ / Real.pi <
      Metric.infDist (f 0) (frontier (f '' Metric.ball (0 : ℂ) 1)) := by
  have h1 := hf.area_bohr_lhs_le_H2 hz (by norm_num)
  have h2 := H2_one_lhs_lt_0295
  have h3 := infDist_ge_0295_at_M_one hf
  linarith

/-- At `M = 1`, `bohrRadius₃ 1 < 12 / 100`, yet the Jacobian-Bohr inequality holds strictly for
every `f ∈ IsClassPH0 1` and `‖z‖ ≤ 12 / 100`. -/
theorem jacobian_bohr_holds_beyond_bohrRadius₃_one :
    bohrRadius₃ 1 < 12 / 100 ∧
      ∀ (f : ℂ → ℂ), IsClassPH0 1 f → ∀ z : ℂ, ‖z‖ ≤ 12 / 100 →
        ∑' n : ℕ, (‖holCoeff f (n + 2)‖ + ‖antiHolCoeff f (n + 2)‖) * ‖z‖ ^ (n + 2) +
            Real.sqrt |Complex.complexJacobian f z| * ‖z‖ <
          Metric.infDist (f 0) (frontier (f '' Metric.ball (0 : ℂ) 1)) := by
  refine ⟨bohrRadius₃_one_lt, fun f hf z hz ↦ ?_⟩
  have h1 := hf.jacobian_bohr_lhs_le_H3 hz (by norm_num)
  have h2 := H3_one_lhs_lt_0295
  have h3 := infDist_ge_0295_at_M_one hf
  linarith

/-- At `M = 1`, `bohrRadius₄ 1 < 30 / 100`, yet the refined Bohr inequality holds strictly for every
`f ∈ IsClassPH0 1` and `‖z‖ ≤ 30 / 100`. -/
theorem refined_bohr_holds_beyond_bohrRadius₄_one :
    bohrRadius₄ 1 < 30 / 100 ∧
      ∀ (f : ℂ → ℂ), IsClassPH0 1 f → ∀ z : ℂ, ‖z‖ ≤ 30 / 100 →
        ‖f z‖ ^ 2 +
            ∑' n : ℕ, (‖holCoeff f (n + 2)‖ + ‖antiHolCoeff f (n + 2)‖) * ‖z‖ ^ (n + 2) +
            (‖z‖ / (1 - ‖z‖)) *
              ∑' n : ℕ,
                (‖holCoeff f (n + 2)‖ + ‖antiHolCoeff f (n + 2)‖) ^ 2 * ‖z‖ ^ (2 * (n + 2)) <
          Metric.infDist (f 0) (frontier (f '' Metric.ball (0 : ℂ) 1)) := by
  refine ⟨bohrRadius₄_one_lt, fun f hf z hz ↦ ?_⟩
  have h1 := hf.refined_bohr_lhs_le_H4 hz (by norm_num)
  have h2 := H4_one_lhs_lt_0295
  have h3 := infDist_ge_0295_at_M_one hf
  linarith

end SupercriticalFailure

/-! ### Finite Left Limit of `H1 M` at `1` -/

section BoundaryLimitNote

/-- Global continuity of `H1 M` on `ℝ`. -/
theorem continuous_H1 (M : ℝ) : Continuous (H1 M) := by
  have heq : H1 M = fun r : ℝ ↦ 2 * r + 4 * M * phiSeries r - distTarget M := funext (H1_def M)
  rw [heq]
  exact ((continuous_const.mul continuous_id).add
    (continuous_const.mul continuous_phiSeries)).sub continuous_const

/-- Boundary evaluation `H1 M 1 = 2 + 4 * M - distTarget M`. -/
@[simp]
theorem H1_one (M : ℝ) : H1 M 1 = 2 + 4 * M - distTarget M := by
  rw [H1_def, phiSeries_def]
  ring_nf

/-- Finite left-hand limit `Tendsto (H1 M) (𝓝[<] 1) (𝓝 (2 + 4 * M - distTarget M))`, refuting
the claim that `H1 M r → +∞` as `r → 1⁻`. -/
theorem tendsto_H1_one_left (M : ℝ) :
    Tendsto (H1 M) (𝓝[<] 1) (𝓝 (2 + 4 * M - distTarget M)) := by
  rw [← H1_one M]
  exact (continuous_H1 M).continuousAt.tendsto.mono_left nhdsWithin_le_nhds

/-- `H1 M` does not tend to `+∞` as `r → 1⁻`. -/
theorem not_tendsto_atTop_H1_one_left (M : ℝ) : ¬ Tendsto (H1 M) (𝓝[<] 1) atTop :=
  not_tendsto_atTop_of_tendsto_nhds (tendsto_H1_one_left M)

end BoundaryLimitNote

/-! ### Supercritical Radial Limit vs Boundary Distance and Large-`M` Growth Lower Bound -/

section RadialLiminfAndLowerBoundNotes

/-- Along the negative real axis `(-r : ℂ)` (`r → 1⁻`), `‖extremalHarmonic 1 (-r)‖` tends to
`distTarget 1 < 2275 / 10000`, which is strictly smaller than
`295 / 1000 ≤ Metric.infDist (extremalHarmonic 1 0) (frontier (extremalHarmonic 1 '' ball 0 1))`,
refuting the radial `liminf` identity for `extremalHarmonic 1` at `M = 1`. -/
theorem tendsto_norm_extremalHarmonic_one_neg_left :
    Tendsto (fun r : ℝ ↦ ‖extremalHarmonic 1 ((-r : ℝ) : ℂ)‖) (𝓝[<] 1) (𝓝 (distTarget 1)) ∧
      distTarget 1 < Metric.infDist (extremalHarmonic 1 0)
        (frontier (extremalHarmonic 1 '' ball (0 : ℂ) 1)) := by
  let g : ℝ → ℝ := fun r ↦ -r + 2 * (-r + (1 + r) * Real.log (1 + r))
  have hg_cont : ContinuousAt g 1 := by
    have h1 : ContinuousAt (fun r : ℝ ↦ 1 + r) 1 := continuousAt_const.add continuousAt_id
    have hlog : ContinuousAt (fun r : ℝ ↦ Real.log (1 + r)) 1 :=
      Real.continuousAt_log (by norm_num) |>.comp h1
    exact continuousAt_id.neg.add
      (continuousAt_const.mul (continuousAt_id.neg.add (h1.mul hlog)))
  have hg_val : g 1 = -distTarget 1 := by
    dsimp only [g]
    rw [distTarget_def, show (1 + 1 : ℝ) = 2 by ring]
    ring
  have ht_g : Tendsto (fun r : ℝ ↦ |g r|) (𝓝[<] 1) (𝓝 (distTarget 1)) := by
    have h1 : Tendsto (fun r : ℝ ↦ |g r|) (𝓝[<] 1) (𝓝 |g 1|) :=
      (continuous_abs.continuousAt.comp hg_cont).tendsto.mono_left nhdsWithin_le_nhds
    have hpos : 0 ≤ distTarget 1 := distTarget_pos one_mem_bohrParamRange.2 |>.le
    rwa [hg_val, abs_neg, abs_of_nonneg hpos] at h1
  have hev : (fun r : ℝ ↦ |g r|) =ᶠ[𝓝[<] 1]
      fun r : ℝ ↦ ‖extremalHarmonic 1 ((-r : ℝ) : ℂ)‖ := by
    filter_upwards [Ioo_mem_nhdsLT (by norm_num : (0 : ℝ) < 1)] with r hr
    have hr_abs : |-r| < 1 := by rw [abs_neg, abs_of_nonneg hr.1.le]; exact hr.2
    rw [extremalHarmonic_ofReal hr_abs, Complex.norm_real, Real.norm_eq_abs]
    simp [g, sub_neg_eq_add]
  refine ⟨ht_g.congr' hev, ?_⟩
  have hge := infDist_ge_0295_at_M_one (isClassPH0_extremalHarmonic zero_lt_one)
  have hlt := distTarget_one_bounds.2
  linarith

/-- For `M = 2 > 1 / (2 * (Real.log 4 - 1))` and `‖z‖ = 9 / 10`, the lower radial growth bound
is strictly negative, so `extremalHarmonic 2` cannot attain equality at `M = 2, ‖z‖ = 9 / 10`. -/
theorem lower_growth_extremalHarmonic_two_nine_tenths_strict_lt :
    ∀ z : ℂ, ‖z‖ = 9 / 10 →
      ‖z‖ + 2 * (2 : ℝ) * (‖z‖ - (1 + ‖z‖) * Real.log (1 + ‖z‖)) <
        ‖extremalHarmonic 2 z‖ := by
  intro z hz
  have hexp : Real.exp (3 / 5 : ℝ) < 19 / 10 := by
    have h := Real.exp_bound (x := (3 / 5 : ℝ)) (n := 4) (by norm_num)
    have h1 : |Real.exp (3 / 5 : ℝ) - ∑ m ∈ Finset.range 4, (3 / 5 : ℝ) ^ m / m.factorial| ≤
        |(3 / 5 : ℝ)| ^ 4 * ((4 + 1 : ℕ) / ((4 : ℕ).factorial * (4 : ℕ))) := by
      simpa using h
    norm_num [Finset.sum_range_succ, Nat.factorial] at h1
    linarith [(abs_le.mp h1).2]
  have hlog : (3 / 5 : ℝ) < Real.log (19 / 10) := (Real.lt_log_iff_exp_lt (by norm_num)).mpr hexp
  have hneg : ‖z‖ + 2 * (2 : ℝ) * (‖z‖ - (1 + ‖z‖) * Real.log (1 + ‖z‖)) < 0 := by
    rw [hz]
    nlinarith
  exact hneg.trans_le (norm_nonneg _)

end RadialLiminfAndLowerBoundNotes

end Papers.arxiv_2104_04509

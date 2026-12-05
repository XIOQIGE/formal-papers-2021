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

import Mathlib.Analysis.Complex.ExponentialBounds
import TauCeti.Analysis.SpecialFunctions.Log.NegLogOneSub

/-!
# Bohr-Rogosinski, Area, Jacobian, and Refined Bohr Theorems for $\mathcal{P}_{\mathcal{H}}^0(M)$

Main Bohr-type inequalities, geometric subdisk-area identifications, extremal sharpness results for
$0 < M \le 1 / \log 4$, sharp Jacobian-Bohr repair `bohrRadius₃Sharp`, and concrete non-holomorphic
instantiations on `polyWitness (1 / 2)` for `arXiv:2104.04509`.

## Main declarations

* `Papers.arxiv_2104_04509.norm_holCoeff_extremalHarmonic`,
  `Papers.arxiv_2104_04509.norm_extremalHarmonic_neg_ofReal`:
  sharpness of the coefficient bounds for `extremalHarmonic M` (`0 < M`) and lower radial
  growth sharpness at `(-r : ℂ)` (`0 < M ≤ 1 / (2 * (Real.log 4 - 1))`).
* `Papers.arxiv_2104_04509.IsClassPH0.norm_add_norm_apply_add_tsum_le_infDist`,
  `Papers.arxiv_2104_04509.bohrRadius₁_sharp_extremalHarmonic`:
  sharp Bohr-Rogosinski inequality on `‖z‖ ≤ bohrRadius₁ M` and sharpness via
  `extremalHarmonic M`.
* `Papers.arxiv_2104_04509.bohrRadius₂_lt_critRadius`,
  `Papers.arxiv_2104_04509.IsClassPH0.bohrRadius₂_lt_critRadius`,
  `Papers.arxiv_2104_04509.IsClassPH0.harmonicSubdiskArea_eq_volume_of_le_bohrRadius₂`,
  `Papers.arxiv_2104_04509.IsClassPH0.norm_apply_add_tsum_add_volume_div_pi_le_infDist`,
  `Papers.arxiv_2104_04509.IsClassPH0.norm_apply_add_tsum_add_area_div_pi_le_infDist`,
  `Papers.arxiv_2104_04509.bohrRadius₂_sharp_extremalHarmonic`:
  subdisk-area identification on `r ≤ bohrRadius₂ M`, improved Bohr inequality in both geometric
  Lebesgue volume and `harmonicSubdiskArea` forms, and sharpness via `extremalHarmonic M`.
* `Papers.arxiv_2104_04509.IsClassPH0.tsum_add_sqrt_jacobian_mul_le_infDist`,
  `Papers.arxiv_2104_04509.H3Sharp`, `Papers.arxiv_2104_04509.bohrRadius₃Sharp`,
  `Papers.arxiv_2104_04509.bohrRadius₃_lt_bohrRadius₃Sharp`,
  `Papers.arxiv_2104_04509.IsClassPH0.tsum_add_sqrt_jacobian_mul_le_infDist_sharp`,
  `Papers.arxiv_2104_04509.bohrRadius₃Sharp_sharp_extremalHarmonic`,
  `Papers.arxiv_2104_04509.bohrRadius₃_not_sharp_extremalHarmonic`:
  Jacobian-type Bohr inequality up to `bohrRadius₃ M` and its true sharp extension up to
  `bohrRadius₃Sharp M`.
* `Papers.arxiv_2104_04509.IsClassPH0.norm_apply_sq_add_tsum_add_refined_le_infDist`,
  `Papers.arxiv_2104_04509.bohrRadius₄_sharp_extremalHarmonic`:
  refined Bohr inequality on `‖z‖ ≤ bohrRadius₄ M` and sharpness via `extremalHarmonic M`.
* `Papers.arxiv_2104_04509.antiHolPart_polyWitness_half_ne_zero`,
  `Papers.arxiv_2104_04509.bohrRadii_half_pos`, and the `polyWitness_half_satisfies_*`
  instantiations at `z = (1 / 5 : ℂ)` for all four inequalities.

## Source correspondence

* `Ahamed-Allu-P3-06-04-2021.tex`: Lemma 1.8 sharpness, Lemma 1.9 lower-growth sharpness,
  Theorem 2.1, Theorem 2.3
  (`\label{th-2.3}` with `\eqref{e-3.12}`), Theorem 2.5, and Theorem 2.7
  (`\label{th-2.7}` with repaired `\eqref{e-33.23}`).

## Formalization Notes

* In Theorem 2.5 (`\eqref{e-2.5}` and `\eqref{e-3.14}`), the proof inserts a spurious `+ r`
  term into the upper bound for `∑_{n ≥ 2} (|a_n| + |b_n|) r^n`. Removing it gives `H3Sharp` and
  `bohrRadius₃Sharp M > bohrRadius₃ M`, so `bohrRadius₃ M` is not sharp for `extremalHarmonic M`,
  whereas `bohrRadius₃Sharp M` is sharp for `0 < M ≤ 1 / Real.log 4`.
* Theorems 2.3 and 2.7 use the series-derived equations `H2` and `H4` from `BohrRadii`, and
  extremal sharpness is proved for `0 < M ≤ 1 / Real.log 4` (where `critRadius M = 1`).
-/

@[expose] public section

namespace Papers.arxiv_2104_04509

open Filter MeasureTheory Metric Real Set Topology
open scoped ComplexConjugate

/-! ### Parameter Range Comparison and Extremal Series Evaluations -/

section ParameterAndExtremalHelpers

private lemma one_div_log_four_lt_bohrParamBound :
    1 / Real.log 4 < 1 / (2 * (Real.log 4 - 1)) := by
  have hlog4_pos : 1 < Real.log 4 := by
    rw [Real.log_four_eq]
    linarith [Real.log_two_gt_d9]
  have hden : 0 < 2 * (Real.log 4 - 1) := by linarith
  have hlog4_lt : Real.log 4 < 2 := by
    rw [Real.log_four_eq]
    linarith [Real.log_two_lt_d9]
  exact one_div_lt_one_div_of_lt hden (by linarith)

private lemma lt_bohrParamBound_of_le_one_div_log_four {M : ℝ} (hM : M ≤ 1 / Real.log 4) :
    M < 1 / (2 * (Real.log 4 - 1)) :=
  hM.trans_lt one_div_log_four_lt_bohrParamBound

/-- Exact radial coefficient-sum evaluation for `extremalHarmonic M` (`0 < M`, `0 ≤ r < 1`). -/
theorem tsum_coeff_extremalHarmonic_ofReal {M r : ℝ} (hM : 0 < M) (hr0 : 0 ≤ r) (hr1 : r < 1) :
    ∑' n : ℕ,
        (‖holCoeff (extremalHarmonic M) (n + 2)‖ +
          ‖antiHolCoeff (extremalHarmonic M) (n + 2)‖) * ‖(r : ℂ)‖ ^ (n + 2) =
      2 * M * phiSeries r := by
  have hr_abs : |r| < 1 := by rwa [abs_of_nonneg hr0]
  have hsum := (hasSum_phiSeries hr_abs).mul_left (2 * M)
  rw [← hsum.tsum_eq]
  refine tsum_congr fun n ↦ ?_
  rw [holCoeff_extremalHarmonic hM n, antiHolCoeff_extremalHarmonic hM (n + 2), norm_zero,
    add_zero, Complex.norm_of_nonneg hr0, norm_div,
    show (2 * M : ℂ) = ((2 * M : ℝ) : ℂ) by push_cast; rfl,
    Complex.norm_of_nonneg (by positivity), Complex.norm_mul, Complex.norm_natCast,
    Complex.norm_natCast]
  ring

/-- Exact squared radial coefficient-sum evaluation for `extremalHarmonic M`
(`0 < M`, `0 ≤ r < 1`). -/
theorem tsum_coeff_sq_extremalHarmonic_ofReal {M r : ℝ} (hM : 0 < M) (hr0 : 0 ≤ r)
    (hr1 : r < 1) :
    ∑' n : ℕ,
        (‖holCoeff (extremalHarmonic M) (n + 2)‖ +
          ‖antiHolCoeff (extremalHarmonic M) (n + 2)‖) ^ 2 * ‖(r : ℂ)‖ ^ (2 * (n + 2)) =
      4 * M ^ 2 * refinedSeries r := by
  have hsum := (hasSum_refinedSeries ⟨hr0, hr1⟩).mul_left (4 * M ^ 2)
  rw [← hsum.tsum_eq]
  refine tsum_congr fun n ↦ ?_
  rw [holCoeff_extremalHarmonic hM n, antiHolCoeff_extremalHarmonic hM (n + 2), norm_zero,
    add_zero, Complex.norm_of_nonneg hr0, norm_div,
    show (2 * M : ℂ) = ((2 * M : ℝ) : ℂ) by push_cast; rfl,
    Complex.norm_of_nonneg (by positivity), Complex.norm_mul, Complex.norm_natCast,
    Complex.norm_natCast, div_pow, mul_pow, mul_pow]
  norm_num
  ring

private lemma tsum_sq_coeff_mul_pow_le {M : ℝ} {f : ℂ → ℂ} (hf : IsClassPH0 M f) {r : ℝ}
    (hr0 : 0 ≤ r) (hr1 : r < 1) :
    ∑' n : ℕ, (‖holCoeff f (n + 2)‖ + ‖antiHolCoeff f (n + 2)‖) ^ 2 * r ^ (2 * (n + 2)) ≤
      4 * M ^ 2 * refinedSeries r := by
  have hmaj := (hasSum_refinedSeries ⟨hr0, hr1⟩).mul_left (4 * M ^ 2)
  have hle : ∀ n : ℕ,
      (‖holCoeff f (n + 2)‖ + ‖antiHolCoeff f (n + 2)‖) ^ 2 * r ^ (2 * (n + 2)) ≤
        4 * M ^ 2 * (r ^ (2 * (n + 2)) / (((n + 2 : ℕ) : ℝ) ^ 2 * ((n + 1 : ℕ) : ℝ) ^ 2)) := by
    intro n
    have hcoeff := hf.norm_holCoeff_add_norm_antiHolCoeff_le n
    have hsq : (‖holCoeff f (n + 2)‖ + ‖antiHolCoeff f (n + 2)‖) ^ 2 ≤
        (2 * M / (((n + 2 : ℕ) : ℝ) * ((n + 1 : ℕ) : ℝ))) ^ 2 :=
      pow_le_pow_left₀ (by positivity) hcoeff 2
    have hrpow : 0 ≤ r ^ (2 * (n + 2)) := pow_nonneg hr0 _
    calc
      (‖holCoeff f (n + 2)‖ + ‖antiHolCoeff f (n + 2)‖) ^ 2 * r ^ (2 * (n + 2))
          ≤ (2 * M / (((n + 2 : ℕ) : ℝ) * ((n + 1 : ℕ) : ℝ))) ^ 2 * r ^ (2 * (n + 2)) :=
        mul_le_mul_of_nonneg_right hsq hrpow
      _ = 4 * M ^ 2 * (r ^ (2 * (n + 2)) / (((n + 2 : ℕ) : ℝ) ^ 2 * ((n + 1 : ℕ) : ℝ) ^ 2)) := by
        ring
  have hs : Summable fun n : ℕ ↦
      (‖holCoeff f (n + 2)‖ + ‖antiHolCoeff f (n + 2)‖) ^ 2 * r ^ (2 * (n + 2)) :=
    Summable.of_nonneg_of_le (fun _ ↦ by positivity) hle hmaj.summable
  rw [← hmaj.tsum_eq]
  exact hs.tsum_le_tsum hle hmaj.summable

/-- Exact coefficient-sum and individual-modulus sharpness for `extremalHarmonic M` (`0 < M`). -/
theorem norm_holCoeff_extremalHarmonic {M : ℝ} (hM : 0 < M) (n : ℕ) :
    ‖holCoeff (extremalHarmonic M) (n + 2)‖ =
        2 * M / (((n + 2 : ℕ) : ℝ) * ((n + 1 : ℕ) : ℝ)) ∧
      ‖holCoeff (extremalHarmonic M) (n + 2)‖ +
          ‖antiHolCoeff (extremalHarmonic M) (n + 2)‖ =
        2 * M / (((n + 2 : ℕ) : ℝ) * ((n + 1 : ℕ) : ℝ)) ∧
      |‖holCoeff (extremalHarmonic M) (n + 2)‖ -
          ‖antiHolCoeff (extremalHarmonic M) (n + 2)‖| =
        2 * M / (((n + 2 : ℕ) : ℝ) * ((n + 1 : ℕ) : ℝ)) := by
  have ha : ‖holCoeff (extremalHarmonic M) (n + 2)‖ =
      2 * M / (((n + 2 : ℕ) : ℝ) * ((n + 1 : ℕ) : ℝ)) := by
    rw [holCoeff_extremalHarmonic hM n, norm_div,
      show (2 * M : ℂ) = ((2 * M : ℝ) : ℂ) by push_cast; rfl,
      Complex.norm_of_nonneg (by positivity), Complex.norm_mul, Complex.norm_natCast,
      Complex.norm_natCast]
  have hb : ‖antiHolCoeff (extremalHarmonic M) (n + 2)‖ = 0 := by
    rw [antiHolCoeff_extremalHarmonic hM (n + 2), norm_zero]
  refine ⟨ha, by rw [hb, add_zero, ha], ?_⟩
  rw [hb, sub_zero, abs_of_nonneg (by rw [ha]; positivity), ha]

/-- Negative real-axis lower-growth sharpness of `extremalHarmonic M` when
`0 < M ≤ 1 / (2 * (Real.log 4 - 1))` and `0 ≤ r < 1`. -/
theorem norm_extremalHarmonic_neg_ofReal {M r : ℝ} (hM0 : 0 < M)
    (hM1 : M ≤ 1 / (2 * (Real.log 4 - 1))) (hr0 : 0 ≤ r) (hr1 : r < 1) :
    ‖extremalHarmonic M ((-r : ℝ) : ℂ)‖ =
      ‖((-r : ℝ) : ℂ)‖ +
        2 * M * (‖((-r : ℝ) : ℂ)‖ - (1 + ‖((-r : ℝ) : ℂ)‖) * Real.log (1 + ‖((-r : ℝ) : ℂ)‖)) := by
  have hr_abs : |-r| < 1 := by rw [abs_neg, abs_of_nonneg hr0]; exact hr1
  have hnorm : ‖((-r : ℝ) : ℂ)‖ = r := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_neg, abs_of_nonneg hr0]
  let g : ℝ → ℝ := fun x ↦ x + 2 * M * (x - (1 + x) * Real.log (1 + x))
  have hg_zero : g 0 = 0 := by simp [g]
  have hg_one_nn : 0 ≤ g 1 := by
    have hlog4 : 1 < Real.log 4 := by rw [Real.log_four_eq]; linarith [Real.log_two_gt_d9]
    have hden : 0 < 2 * (Real.log 4 - 1) := by linarith
    have hm : M * (2 * (Real.log 4 - 1)) ≤ 1 := (le_div_iff₀ hden).mp hM1
    have hid : g 1 = 1 - M * (2 * (Real.log 4 - 1)) := by
      dsimp only [g]
      rw [show (1 + 1 : ℝ) = 2 by ring, ← Real.log_four_eq]
      ring
    linarith
  have hg_deriv : ∀ x ∈ Icc (0 : ℝ) 1,
      HasDerivAt g (1 - 2 * M * Real.log (1 + x)) x := by
    intro x hx
    have hx1 : 0 < 1 + x := by linarith [hx.1]
    have h1 : HasDerivAt (fun y : ℝ ↦ 1 + y) 1 x := (hasDerivAt_id x).const_add 1
    have hlog : HasDerivAt (fun y : ℝ ↦ Real.log (1 + y)) (1 / (1 + x)) x := by
      simpa using h1.log hx1.ne'
    have hprod : HasDerivAt (fun y : ℝ ↦ (1 + y) * Real.log (1 + y))
        (1 * Real.log (1 + x) + (1 + x) * (1 / (1 + x))) x := h1.mul hlog
    have hinner : HasDerivAt (fun y : ℝ ↦ y - (1 + y) * Real.log (1 + y))
        (1 - (1 * Real.log (1 + x) + (1 + x) * (1 / (1 + x)))) x := (hasDerivAt_id x).sub hprod
    have htot := (hasDerivAt_id x).add (hinner.const_mul (2 * M))
    have heq : 1 + 2 * M * (1 - (1 * Real.log (1 + x) + (1 + x) * (1 / (1 + x)))) =
        1 - 2 * M * Real.log (1 + x) := by
      field_simp [hx1.ne']; ring
    rwa [heq] at htot
  have hg_anti_deriv : ∀ {x y : ℝ}, x ∈ Icc (0 : ℝ) 1 → y ∈ Icc (0 : ℝ) 1 → x ≤ y →
      1 - 2 * M * Real.log (1 + y) ≤ 1 - 2 * M * Real.log (1 + x) := by
    intro x y hx hy hxy
    have hlog : Real.log (1 + x) ≤ Real.log (1 + y) :=
      Real.log_le_log (by linarith [hx.1]) (by linarith)
    nlinarith
  have hg_nn : 0 ≤ g r := by
    have hlog_ge : ∀ {a b : ℝ}, a ∈ Icc (0 : ℝ) 1 → b ∈ Icc (0 : ℝ) 1 → a < b →
        g b - g a ≥ (1 - 2 * M * Real.log (1 + b)) * (b - a) := by
      intro a b ha hb hab
      obtain ⟨c, hc, hce⟩ := exists_hasDerivAt_eq_slope g _ hab
        (fun x hx ↦ (hg_deriv x ⟨ha.1.trans hx.1, hx.2.trans hb.2⟩).continuousAt.continuousWithinAt)
        fun x hx ↦ (hg_deriv x ⟨ha.1.trans hx.1.le, hx.2.le.trans hb.2⟩)
      have hmin := hg_anti_deriv ⟨ha.1.trans hc.1.le, hc.2.le.trans hb.2⟩ hb hc.2.le
      have hba : 0 < b - a := sub_pos.mpr hab
      rw [eq_div_iff hba.ne'] at hce
      nlinarith
    have hlog_le : ∀ {a b : ℝ}, a ∈ Icc (0 : ℝ) 1 → b ∈ Icc (0 : ℝ) 1 → a < b →
        g b - g a ≤ (1 - 2 * M * Real.log (1 + a)) * (b - a) := by
      intro a b ha hb hab
      obtain ⟨c, hc, hce⟩ := exists_hasDerivAt_eq_slope g _ hab
        (fun x hx ↦ (hg_deriv x ⟨ha.1.trans hx.1, hx.2.trans hb.2⟩).continuousAt.continuousWithinAt)
        fun x hx ↦ (hg_deriv x ⟨ha.1.trans hx.1.le, hx.2.le.trans hb.2⟩)
      have hmax := hg_anti_deriv ha ⟨ha.1.trans hc.1.le, hc.2.le.trans hb.2⟩ hc.1.le
      have hba : 0 < b - a := sub_pos.mpr hab
      rw [eq_div_iff hba.ne'] at hce
      nlinarith
    rcases eq_or_lt_of_le hr0 with rfl | hr_pos
    · rw [hg_zero]
    · by_cases hder : 0 ≤ 1 - 2 * M * Real.log (1 + r)
      · have hstep := hlog_ge ⟨le_rfl, zero_le_one⟩ ⟨hr0, hr1.le⟩ hr_pos
        rw [hg_zero, sub_zero, sub_zero] at hstep
        exact le_trans (mul_nonneg hder hr0) hstep
      · have hder_lt : 1 - 2 * M * Real.log (1 + r) ≤ 0 := le_of_not_ge hder
        have hstep := hlog_le ⟨hr0, hr1.le⟩ ⟨zero_le_one, le_rfl⟩ hr1
        have hsub_np : (1 - 2 * M * Real.log (1 + r)) * (1 - r) ≤ 0 :=
          mul_nonpos_of_nonpos_of_nonneg hder_lt (by linarith)
        linarith
  have hval : extremalHarmonic M ((-r : ℝ) : ℂ) = (-g r : ℂ) := by
    rw [extremalHarmonic_ofReal hr_abs]
    simp only [g, sub_neg_eq_add]
    push_cast
    ring
  rw [hval, norm_neg, Complex.norm_of_nonneg hg_nn, hnorm]

end ParameterAndExtremalHelpers

/-! ### Sharp Bohr-Rogosinski Inequality -/

section BohrRogosinski

/-- Sharp Bohr-Rogosinski inequality for `f ∈ IsClassPH0 M` when
`M < 1 / (2 * (Real.log 4 - 1))`: for every `z` with `‖z‖ ≤ bohrRadius₁ M`,
`‖z‖ + ‖f z‖ + ∑' n, (‖a_{n+2}‖ + ‖b_{n+2}‖) * ‖z‖ ^ (n + 2)` is bounded above by
`Metric.infDist (f 0) (frontier (f '' Metric.ball (0 : ℂ) 1))`. -/
theorem IsClassPH0.norm_add_norm_apply_add_tsum_le_infDist {M : ℝ} {f : ℂ → ℂ}
    (hf : IsClassPH0 M f) (hM1 : M < 1 / (2 * (Real.log 4 - 1))) {z : ℂ}
    (hz : ‖z‖ ≤ bohrRadius₁ M) :
    ‖z‖ + ‖f z‖ +
        ∑' n : ℕ, (‖holCoeff f (n + 2)‖ + ‖antiHolCoeff f (n + 2)‖) * ‖z‖ ^ (n + 2) ≤
      Metric.infDist (f 0) (frontier (f '' ball (0 : ℂ) 1)) := by
  have hz_lt : ‖z‖ < 1 := hz.trans_lt (bohrRadius₁_spec hf.pos hM1).1.2
  have hz1 : z ∈ ball (0 : ℂ) 1 := mem_ball_zero_iff.mpr hz_lt
  have hgrowth := hf.norm_apply_le hz1
  have htsum := hf.tsum_norm_holCoeff_add_antiHolCoeff_mul_pow_le (norm_nonneg z) hz_lt
  have hH1 : H1 M ‖z‖ ≤ 0 := (bohrRadius₁_le_iff hf.pos hM1 ⟨norm_nonneg z, hz_lt⟩).mpr hz
  have hdist := hf.le_infDist_frontier
  rw [H1_def, phiSeries_def, distTarget_def] at hH1
  linarith

/-- Sharpness of `bohrRadius₁ M` via `extremalHarmonic M` when `0 < M ≤ 1 / Real.log 4`: for any
`r ∈ (bohrRadius₁ M, 1)`, the Bohr-Rogosinski sum at `z = (r : ℂ)` strictly exceeds the
boundary distance of `extremalHarmonic M '' Metric.ball (0 : ℂ) 1`. -/
theorem bohrRadius₁_sharp_extremalHarmonic {M r : ℝ} (hM0 : 0 < M) (hM : M ≤ 1 / Real.log 4)
    (hgt : bohrRadius₁ M < r) (hr1 : r < 1) :
    Metric.infDist (extremalHarmonic M 0) (frontier (extremalHarmonic M '' ball (0 : ℂ) 1)) <
      ‖(r : ℂ)‖ + ‖extremalHarmonic M (r : ℂ)‖ +
        ∑' n : ℕ,
          (‖holCoeff (extremalHarmonic M) (n + 2)‖ +
            ‖antiHolCoeff (extremalHarmonic M) (n + 2)‖) * ‖(r : ℂ)‖ ^ (n + 2) := by
  have hM1 : M < 1 / (2 * (Real.log 4 - 1)) := lt_bohrParamBound_of_le_one_div_log_four hM
  have hr0 : 0 ≤ r := ((bohrRadius₁_spec hM0 hM1).1.1.trans hgt).le
  have hpos : 0 < H1 M r := gt_bohrRadius₁_imp_pos hM0 hM1 hr1 hgt
  rw [infDist_frontier_extremalHarmonic hM0 hM,
    norm_extremalHarmonic_ofReal_nonneg hM0 hr0 hr1,
    tsum_coeff_extremalHarmonic_ofReal hM0 hr0 hr1, Complex.norm_of_nonneg hr0, ← phiSeries_def]
  rw [H1_def, distTarget_def] at hpos
  linarith

end BohrRogosinski

/-! ### Improved Bohr Inequality with Subdisk Area -/

section ImprovedAreaBohr

/-- Strict comparison `bohrRadius₂ M < critRadius M` for `0 < M < 1 / (2 * (Real.log 4 - 1))`,
ensuring every `f ∈ IsClassPH0 M` is univalent and sense-preserving on `Metric.ball 0 r` for
`r ≤ bohrRadius₂ M`. -/
theorem bohrRadius₂_lt_critRadius {M : ℝ} (hM0 : 0 < M)
    (hM1 : M < 1 / (2 * (Real.log 4 - 1))) : bohrRadius₂ M < critRadius M :=
  lt_min_iff.mpr ⟨(bohrRadius₂_spec hM0 hM1).1.2, bohrRadius₂_lt_exp_sub_one hM0 hM1⟩

/-- Dot-notation version of `bohrRadius₂_lt_critRadius` for `hf : IsClassPH0 M f`. -/
theorem IsClassPH0.bohrRadius₂_lt_critRadius {M : ℝ} {f : ℂ → ℂ} (hf : IsClassPH0 M f)
    (hM1 : M < 1 / (2 * (Real.log 4 - 1))) : bohrRadius₂ M < critRadius M :=
  Papers.arxiv_2104_04509.bohrRadius₂_lt_critRadius hf.pos hM1

/-- Geometric area identification for `f ∈ IsClassPH0 M` and `r ≤ bohrRadius₂ M`:
`(MeasureTheory.volume (f '' Metric.ball (0 : ℂ) r)).toReal = harmonicSubdiskArea f r`. -/
theorem IsClassPH0.harmonicSubdiskArea_eq_volume_of_le_bohrRadius₂ {M : ℝ} {f : ℂ → ℂ}
    (hf : IsClassPH0 M f) (hM1 : M < 1 / (2 * (Real.log 4 - 1))) {r : ℝ}
    (hr : r ≤ bohrRadius₂ M) :
    (volume (f '' ball (0 : ℂ) r)).toReal = harmonicSubdiskArea f r := by
  have hlt : r < critRadius M := hr.trans_lt (hf.bohrRadius₂_lt_critRadius hM1)
  have hr1 : r ≤ 1 := hlt.le.trans (critRadius_le_one M)
  have hsub : ball (0 : ℂ) r ⊆ ball (0 : ℂ) (critRadius M) := ball_subset_ball hlt.le
  refine (hf.harmonicSubdiskArea_eq_toReal_volume_image hr1 (hf.injOn_critRadius.mono hsub)
    fun z hz ↦ (hf.complexJacobian_pos_of_mem_ball_critRadius (hsub hz)).le).symm

/-- Improved Bohr inequality with `harmonicSubdiskArea` for `f ∈ IsClassPH0 M` when
`M < 1 / (2 * (Real.log 4 - 1))` and `‖z‖ ≤ bohrRadius₂ M`. -/
theorem IsClassPH0.norm_apply_add_tsum_add_area_div_pi_le_infDist {M : ℝ} {f : ℂ → ℂ}
    (hf : IsClassPH0 M f) (hM1 : M < 1 / (2 * (Real.log 4 - 1))) {z : ℂ}
    (hz : ‖z‖ ≤ bohrRadius₂ M) :
    ‖f z‖ + ∑' n : ℕ, (‖holCoeff f (n + 2)‖ + ‖antiHolCoeff f (n + 2)‖) * ‖z‖ ^ (n + 2) +
        harmonicSubdiskArea f ‖z‖ / Real.pi ≤
      Metric.infDist (f 0) (frontier (f '' ball (0 : ℂ) 1)) := by
  have hz_lt : ‖z‖ < 1 := hz.trans_lt (bohrRadius₂_spec hf.pos hM1).1.2
  have hz1 : z ∈ ball (0 : ℂ) 1 := mem_ball_zero_iff.mpr hz_lt
  have hgrowth := hf.norm_apply_le hz1
  have htsum := hf.tsum_norm_holCoeff_add_antiHolCoeff_mul_pow_le (norm_nonneg z) hz_lt
  have harea := hf.harmonicSubdiskArea_div_pi_le (norm_nonneg z) hz_lt
  have hH2 : H2 M ‖z‖ ≤ 0 := (bohrRadius₂_le_iff hf.pos hM1 ⟨norm_nonneg z, hz_lt⟩).mpr hz
  have hdist := hf.le_infDist_frontier
  rw [H2_def, phiSeries_def, areaSeries_def, distTarget_def] at hH2
  linarith

/-- Improved Bohr inequality with geometric Lebesgue area
`(MeasureTheory.volume (f '' Metric.ball (0 : ℂ) ‖z‖)).toReal / Real.pi` for `f ∈ IsClassPH0 M`
when `M < 1 / (2 * (Real.log 4 - 1))` and `‖z‖ ≤ bohrRadius₂ M`. -/
theorem IsClassPH0.norm_apply_add_tsum_add_volume_div_pi_le_infDist {M : ℝ} {f : ℂ → ℂ}
    (hf : IsClassPH0 M f) (hM1 : M < 1 / (2 * (Real.log 4 - 1))) {z : ℂ}
    (hz : ‖z‖ ≤ bohrRadius₂ M) :
    ‖f z‖ + ∑' n : ℕ, (‖holCoeff f (n + 2)‖ + ‖antiHolCoeff f (n + 2)‖) * ‖z‖ ^ (n + 2) +
        (volume (f '' ball (0 : ℂ) ‖z‖)).toReal / Real.pi ≤
      Metric.infDist (f 0) (frontier (f '' ball (0 : ℂ) 1)) := by
  rw [hf.harmonicSubdiskArea_eq_volume_of_le_bohrRadius₂ hM1 hz]
  exact hf.norm_apply_add_tsum_add_area_div_pi_le_infDist hM1 hz

/-- Radial-parameter form of the improved Bohr inequality with `harmonicSubdiskArea` for
`‖z‖ = r ≤ bohrRadius₂ M`. -/
theorem IsClassPH0.norm_apply_add_tsum_add_area_div_pi_le_infDist_of_norm_eq {M : ℝ} {f : ℂ → ℂ}
    (hf : IsClassPH0 M f) (hM1 : M < 1 / (2 * (Real.log 4 - 1))) {r : ℝ} {z : ℂ}
    (hzr : ‖z‖ = r) (hr : r ≤ bohrRadius₂ M) :
    ‖f z‖ + ∑' n : ℕ, (‖holCoeff f (n + 2)‖ + ‖antiHolCoeff f (n + 2)‖) * ‖z‖ ^ (n + 2) +
        harmonicSubdiskArea f r / Real.pi ≤
      Metric.infDist (f 0) (frontier (f '' ball (0 : ℂ) 1)) := by
  rw [← hzr]
  exact hf.norm_apply_add_tsum_add_area_div_pi_le_infDist hM1 (hzr.symm ▸ hr)

/-- Radial-parameter form of the improved Bohr inequality with geometric Lebesgue area for
`‖z‖ = r ≤ bohrRadius₂ M`. -/
theorem IsClassPH0.norm_apply_add_tsum_add_volume_div_pi_le_infDist_of_norm_eq {M : ℝ}
    {f : ℂ → ℂ} (hf : IsClassPH0 M f) (hM1 : M < 1 / (2 * (Real.log 4 - 1))) {r : ℝ} {z : ℂ}
    (hzr : ‖z‖ = r) (hr : r ≤ bohrRadius₂ M) :
    ‖f z‖ + ∑' n : ℕ, (‖holCoeff f (n + 2)‖ + ‖antiHolCoeff f (n + 2)‖) * ‖z‖ ^ (n + 2) +
        (volume (f '' ball (0 : ℂ) r)).toReal / Real.pi ≤
      Metric.infDist (f 0) (frontier (f '' ball (0 : ℂ) 1)) := by
  rw [← hzr]
  exact hf.norm_apply_add_tsum_add_volume_div_pi_le_infDist hM1 (hzr.symm ▸ hr)

/-- Sharpness of `bohrRadius₂ M` in `harmonicSubdiskArea` form via `extremalHarmonic M` when
`0 < M ≤ 1 / Real.log 4`. -/
theorem bohrRadius₂_sharp_extremalHarmonic_area {M r : ℝ} (hM0 : 0 < M)
    (hM : M ≤ 1 / Real.log 4) (hgt : bohrRadius₂ M < r) (hr1 : r < 1) :
    Metric.infDist (extremalHarmonic M 0) (frontier (extremalHarmonic M '' ball (0 : ℂ) 1)) <
      ‖extremalHarmonic M (r : ℂ)‖ +
        ∑' n : ℕ,
          (‖holCoeff (extremalHarmonic M) (n + 2)‖ +
            ‖antiHolCoeff (extremalHarmonic M) (n + 2)‖) * ‖(r : ℂ)‖ ^ (n + 2) +
        harmonicSubdiskArea (extremalHarmonic M) r / Real.pi := by
  have hM1 : M < 1 / (2 * (Real.log 4 - 1)) := lt_bohrParamBound_of_le_one_div_log_four hM
  have hr0 : 0 ≤ r := ((bohrRadius₂_spec hM0 hM1).1.1.trans hgt).le
  have hpos : 0 < H2 M r := gt_bohrRadius₂_imp_pos hM0 hM1 hr1 hgt
  rw [infDist_frontier_extremalHarmonic hM0 hM,
    norm_extremalHarmonic_ofReal_nonneg hM0 hr0 hr1,
    tsum_coeff_extremalHarmonic_ofReal hM0 hr0 hr1,
    harmonicSubdiskArea_extremalHarmonic_div_pi_eq hM0 hr0 hr1, ← phiSeries_def]
  rw [H2_def, areaSeries_def, distTarget_def] at hpos
  linarith

/-- Sharpness of `bohrRadius₂ M` in geometric Lebesgue volume form via `extremalHarmonic M` when
`0 < M ≤ 1 / Real.log 4` (using `critRadius M = 1`). -/
theorem bohrRadius₂_sharp_extremalHarmonic {M r : ℝ} (hM0 : 0 < M)
    (hM : M ≤ 1 / Real.log 4) (hgt : bohrRadius₂ M < r) (hr1 : r < 1) :
    Metric.infDist (extremalHarmonic M 0) (frontier (extremalHarmonic M '' ball (0 : ℂ) 1)) <
      ‖extremalHarmonic M (r : ℂ)‖ +
        ∑' n : ℕ,
          (‖holCoeff (extremalHarmonic M) (n + 2)‖ +
            ‖antiHolCoeff (extremalHarmonic M) (n + 2)‖) * ‖(r : ℂ)‖ ^ (n + 2) +
        (volume (extremalHarmonic M '' ball (0 : ℂ) r)).toReal / Real.pi := by
  have hf := isClassPH0_extremalHarmonic hM0
  have hcrit : critRadius M = 1 := critRadius_eq_one_of_le hM0 hM
  have hsub : ball (0 : ℂ) r ⊆ ball (0 : ℂ) (critRadius M) := by
    rw [hcrit]; exact ball_subset_ball hr1.le
  have hvol : (volume (extremalHarmonic M '' ball (0 : ℂ) r)).toReal =
      harmonicSubdiskArea (extremalHarmonic M) r :=
    (hf.harmonicSubdiskArea_eq_toReal_volume_image hr1.le (hf.injOn_critRadius.mono hsub)
      fun z hz ↦ (hf.complexJacobian_pos_of_mem_ball_critRadius (hsub hz)).le).symm
  rw [hvol]
  exact bohrRadius₂_sharp_extremalHarmonic_area hM0 hM hgt hr1

end ImprovedAreaBohr

/-! ### Jacobian-Type Bohr Inequality and Sharp Equation `H3Sharp` -/

section JacobianBohr

/-- Sharp Jacobian-Bohr equation functional
`H3Sharp M r = r + 2 * M * phiSeries r - 2 * M * r * Real.log (1 - r) - distTarget M` on `[0, 1)`.
-/
noncomputable def H3Sharp (M r : ℝ) : ℝ :=
  r + 2 * M * phiSeries r - 2 * M * r * Real.log (1 - r) - distTarget M

/-- Definitional formula for `H3Sharp`. -/
lemma H3Sharp_def (M r : ℝ) :
    H3Sharp M r =
      r + 2 * M * phiSeries r - 2 * M * r * Real.log (1 - r) - distTarget M := rfl

/-- Comparison `H3Sharp M r = H3 M r - r`. -/
lemma H3Sharp_eq_H3_sub (M r : ℝ) : H3Sharp M r = H3 M r - r := by
  rw [H3Sharp_def, H3_def]
  ring

/-- Series expansion of `H3Sharp M r` on `[0, 1)`. -/
theorem H3Sharp_eq_tsum (M : ℝ) {r : ℝ} (hr : r ∈ Ico (0 : ℝ) 1) :
    H3Sharp M r =
      r +
        2 * M * (∑' n : ℕ, r ^ (n + 2) / (((n + 2 : ℕ) : ℝ) * ((n + 1 : ℕ) : ℝ))) +
        2 * M * r * (∑' n : ℕ, r ^ (n + 1) / ((n + 1 : ℕ) : ℝ)) -
        distTarget M := by
  have hr_abs : |r| < 1 := by rw [abs_of_nonneg hr.1]; exact hr.2
  have hlog : Real.log (1 - r) = -∑' n : ℕ, r ^ (n + 1) / ((n + 1 : ℕ) : ℝ) := by
    have h := (hasSum_nat_add_iff' 1).mpr (Real.hasSum_pow_div_natCast hr_abs)
    simp only [Finset.sum_range_one, pow_zero, Nat.cast_zero, div_zero] at h
    linarith [h.tsum_eq]
  rw [H3Sharp_def, phiSeries_eq_tsum hr, hlog]
  ring

/-- `H3Sharp M 0 = -distTarget M`. -/
@[simp]
lemma H3Sharp_zero (M : ℝ) : H3Sharp M 0 = -distTarget M := by
  simp [H3Sharp]

/-- Strict negativity `H3Sharp M 0 < 0` for `M < 1 / (2 * (Real.log 4 - 1))`. -/
theorem H3Sharp_zero_neg {M : ℝ} (hM1 : M < 1 / (2 * (Real.log 4 - 1))) : H3Sharp M 0 < 0 := by
  rw [H3Sharp_zero]
  linarith [distTarget_pos hM1]

/-- Continuity of `H3Sharp M` on `[0, 1)`. -/
theorem continuousOn_H3Sharp (M : ℝ) : ContinuousOn (H3Sharp M) (Ico (0 : ℝ) 1) := by
  have heq : H3Sharp M = fun r : ℝ ↦ H3 M r - r := funext (H3Sharp_eq_H3_sub M)
  rw [heq]
  exact (continuousOn_H3 M).sub continuousOn_id

/-- Strict monotonicity of `H3Sharp M` on `[0, 1)` for `0 ≤ M`. -/
theorem strictMonoOn_H3Sharp {M : ℝ} (hM : 0 ≤ M) :
    StrictMonoOn (H3Sharp M) (Ico (0 : ℝ) 1) := by
  have hmono_log : MonotoneOn (fun r : ℝ ↦ r * (-Real.log (1 - r))) (Ico (0 : ℝ) 1) := by
    intro x hx y hy hxy
    have hx_nn : 0 ≤ x := hx.1
    have hlog_x_nn : 0 ≤ -Real.log (1 - x) := Real.neg_log_one_sub_nonneg hx.1 hx.2.le
    have hy_pos : 0 < 1 - y := sub_pos.mpr hy.2
    have hlog_le : -Real.log (1 - x) ≤ -Real.log (1 - y) := by
      linarith [Real.log_le_log hy_pos (by linarith : 1 - y ≤ 1 - x)]
    exact mul_le_mul hxy hlog_le hlog_x_nn (hx_nn.trans hxy)
  intro r₁ hr₁ r₂ hr₂ hr₁₂
  rw [H3Sharp_def, H3Sharp_def]
  have hphi := (strictMonoOn_phiSeries hr₁ hr₂ hr₁₂).le
  have hlog := hmono_log hr₁ hr₂ hr₁₂.le
  dsimp only at hlog
  nlinarith

/-- Positive value witness for `H3Sharp M` in `(0, 1)` when `0 < M < 1 / (2 * (Real.log 4 - 1))`. -/
theorem exists_mem_Ioo_H3Sharp_pos {M : ℝ} (hM0 : 0 < M)
    (hM1 : M < 1 / (2 * (Real.log 4 - 1))) :
    ∃ r ∈ Ioo (0 : ℝ) 1, 0 < H3Sharp M r := by
  have hd0 : 0 < distTarget M := distTarget_pos hM1
  have hd1 : distTarget M < 1 := distTarget_lt_one hM0
  let r : ℝ := (1 + distTarget M) / 2
  have hr0 : 0 < r := by dsimp only [r]; linarith
  have hr1 : r < 1 := by dsimp only [r]; linarith
  have hico : r ∈ Ico (0 : ℝ) 1 := ⟨hr0.le, hr1⟩
  refine ⟨r, ⟨hr0, hr1⟩, ?_⟩
  rw [H3Sharp_def]
  have hlog : 0 ≤ -Real.log (1 - r) := Real.neg_log_one_sub_nonneg hr0.le hr1.le
  have hterm : 0 ≤ 2 * M * r * (-Real.log (1 - r)) :=
    mul_nonneg (mul_nonneg (by positivity) hr0.le) hlog
  have hlt : distTarget M < r := by dsimp only [r]; linarith
  nlinarith [phiSeries_nonneg hico]

/-- Existence and uniqueness of the root of `H3Sharp M` in `(0, 1)` for
`0 < M < 1 / (2 * (Real.log 4 - 1))`. -/
theorem existsUnique_root_H3Sharp {M : ℝ} (hM0 : 0 < M)
    (hM1 : M < 1 / (2 * (Real.log 4 - 1))) :
    ∃! r ∈ Ioo (0 : ℝ) 1, H3Sharp M r = 0 := by
  obtain ⟨b, hb, hHb⟩ := exists_mem_Ioo_H3Sharp_pos hM0 hM1
  have h0 : H3Sharp M 0 < 0 := H3Sharp_zero_neg hM1
  have hsub : Icc (0 : ℝ) b ⊆ Ico (0 : ℝ) 1 := fun x hx ↦ ⟨hx.1, hx.2.trans_lt hb.2⟩
  obtain ⟨r, hrIcc, hr0⟩ :=
    intermediate_value_Icc hb.1.le ((continuousOn_H3Sharp M).mono hsub) ⟨h0.le, hHb.le⟩
  have hr0_lt : 0 < r := lt_of_le_of_ne hrIcc.1 fun h ↦ by rw [← h] at hr0; linarith
  have hrb_lt : r < b := lt_of_le_of_ne hrIcc.2 fun h ↦ by rw [h] at hr0; linarith
  refine ⟨r, ⟨⟨hr0_lt, hrb_lt.trans hb.2⟩, hr0⟩, fun x ⟨hx, hHx⟩ ↦ ?_⟩
  exact (strictMonoOn_H3Sharp hM0.le).injOn ⟨hx.1.le, hx.2⟩
    ⟨hr0_lt.le, hrb_lt.trans hb.2⟩ (hHx.trans hr0.symm)

/-- The true sharp Jacobian-Bohr radius, defined as the unique root of `H3Sharp M r = 0` in
`(0, 1)` for `0 < M < 1 / (2 * (Real.log 4 - 1))` (and `0` outside this range). -/
noncomputable def bohrRadius₃Sharp (M : ℝ) : ℝ := by
  classical
  exact if hM : 0 < M ∧ M < 1 / (2 * (Real.log 4 - 1)) then
    (existsUnique_root_H3Sharp hM.1 hM.2).exists.choose
  else 0

/-- Characterization of `bohrRadius₃Sharp M`. -/
theorem bohrRadius₃Sharp_spec {M : ℝ} (hM0 : 0 < M)
    (hM1 : M < 1 / (2 * (Real.log 4 - 1))) :
    bohrRadius₃Sharp M ∈ Ioo (0 : ℝ) 1 ∧ H3Sharp M (bohrRadius₃Sharp M) = 0 := by
  classical
  have hM : 0 < M ∧ M < 1 / (2 * (Real.log 4 - 1)) := ⟨hM0, hM1⟩
  unfold bohrRadius₃Sharp
  split_ifs with h'
  · exact (existsUnique_root_H3Sharp h'.1 h'.2).exists.choose_spec
  · exact absurd hM h'

/-- Uniqueness of `bohrRadius₃Sharp M` in `(0, 1)`. -/
theorem bohrRadius₃Sharp_unique {M r : ℝ} (hM0 : 0 < M)
    (hM1 : M < 1 / (2 * (Real.log 4 - 1))) (hr : r ∈ Ioo (0 : ℝ) 1) (hHr : H3Sharp M r = 0) :
    r = bohrRadius₃Sharp M :=
  (existsUnique_root_H3Sharp hM0 hM1).unique ⟨hr, hHr⟩ (bohrRadius₃Sharp_spec hM0 hM1)

/-- Sign characterization `H3Sharp M r ≤ 0 ↔ r ≤ bohrRadius₃Sharp M` on `[0, 1)`. -/
theorem bohrRadius₃Sharp_le_iff {M r : ℝ} (hM0 : 0 < M)
    (hM1 : M < 1 / (2 * (Real.log 4 - 1))) (hr : r ∈ Ico (0 : ℝ) 1) :
    H3Sharp M r ≤ 0 ↔ r ≤ bohrRadius₃Sharp M := by
  have hs := bohrRadius₃Sharp_spec hM0 hM1
  have hr₀_ico : bohrRadius₃Sharp M ∈ Ico (0 : ℝ) 1 := ⟨hs.1.1.le, hs.1.2⟩
  rw [← hs.2]
  exact (strictMonoOn_H3Sharp hM0.le).le_iff_le hr hr₀_ico

/-- Strict sign characterization `H3Sharp M r < 0 ↔ r < bohrRadius₃Sharp M` on `[0, 1)`. -/
theorem bohrRadius₃Sharp_lt_iff {M r : ℝ} (hM0 : 0 < M)
    (hM1 : M < 1 / (2 * (Real.log 4 - 1))) (hr : r ∈ Ico (0 : ℝ) 1) :
    H3Sharp M r < 0 ↔ r < bohrRadius₃Sharp M := by
  have hs := bohrRadius₃Sharp_spec hM0 hM1
  have hr₀_ico : bohrRadius₃Sharp M ∈ Ico (0 : ℝ) 1 := ⟨hs.1.1.le, hs.1.2⟩
  rw [← hs.2]
  exact (strictMonoOn_H3Sharp hM0.le).lt_iff_lt hr hr₀_ico

/-- For `bohrRadius₃Sharp M < r < 1`, `0 < H3Sharp M r`. -/
theorem gt_bohrRadius₃Sharp_imp_pos {M r : ℝ} (hM0 : 0 < M)
    (hM1 : M < 1 / (2 * (Real.log 4 - 1))) (hr1 : r < 1) (hgt : bohrRadius₃Sharp M < r) :
    0 < H3Sharp M r := by
  have hs := bohrRadius₃Sharp_spec hM0 hM1
  have hr₀_ico : bohrRadius₃Sharp M ∈ Ico (0 : ℝ) 1 := ⟨hs.1.1.le, hs.1.2⟩
  have hr_ico : r ∈ Ico (0 : ℝ) 1 := ⟨(hs.1.1.trans hgt).le, hr1⟩
  rw [← hs.2]
  exact strictMonoOn_H3Sharp hM0.le hr₀_ico hr_ico hgt

/-- Strict comparison `bohrRadius₃ M < bohrRadius₃Sharp M` for
`0 < M < 1 / (2 * (Real.log 4 - 1))`. -/
theorem bohrRadius₃_lt_bohrRadius₃Sharp {M : ℝ} (hM0 : 0 < M)
    (hM1 : M < 1 / (2 * (Real.log 4 - 1))) :
    bohrRadius₃ M < bohrRadius₃Sharp M := by
  have hs := bohrRadius₃_spec hM0 hM1
  have hneg : H3Sharp M (bohrRadius₃ M) < 0 := by
    rw [H3Sharp_eq_H3_sub, hs.2, zero_sub]
    linarith [hs.1.1]
  exact (bohrRadius₃Sharp_lt_iff hM0 hM1 ⟨hs.1.1.le, hs.1.2⟩).mp hneg

/-- Sharp Jacobian-type Bohr inequality for `f ∈ IsClassPH0 M` when
`M < 1 / (2 * (Real.log 4 - 1))`, valid on the full sharp disk `‖z‖ ≤ bohrRadius₃Sharp M`. -/
theorem IsClassPH0.tsum_add_sqrt_jacobian_mul_le_infDist_sharp {M : ℝ} {f : ℂ → ℂ}
    (hf : IsClassPH0 M f) (hM1 : M < 1 / (2 * (Real.log 4 - 1))) {z : ℂ}
    (hz : ‖z‖ ≤ bohrRadius₃Sharp M) :
    ∑' n : ℕ, (‖holCoeff f (n + 2)‖ + ‖antiHolCoeff f (n + 2)‖) * ‖z‖ ^ (n + 2) +
        Real.sqrt |Complex.complexJacobian f z| * ‖z‖ ≤
      Metric.infDist (f 0) (frontier (f '' ball (0 : ℂ) 1)) := by
  have hz_lt : ‖z‖ < 1 := hz.trans_lt (bohrRadius₃Sharp_spec hf.pos hM1).1.2
  have hz1 : z ∈ ball (0 : ℂ) 1 := mem_ball_zero_iff.mpr hz_lt
  have htsum := hf.tsum_norm_holCoeff_add_antiHolCoeff_mul_pow_le (norm_nonneg z) hz_lt
  have hjac := mul_le_mul_of_nonneg_right
    (hf.sqrt_abs_complexJacobian_le hz1 le_rfl hz_lt) (norm_nonneg z)
  have hH3 : H3Sharp M ‖z‖ ≤ 0 :=
    (bohrRadius₃Sharp_le_iff hf.pos hM1 ⟨norm_nonneg z, hz_lt⟩).mpr hz
  have hdist := hf.le_infDist_frontier
  rw [H3Sharp_def, phiSeries_def, distTarget_def] at hH3
  linarith

/-- Jacobian-type Bohr inequality for `f ∈ IsClassPH0 M` when `M < 1 / (2 * (Real.log 4 - 1))`
on `‖z‖ ≤ bohrRadius₃ M`. -/
theorem IsClassPH0.tsum_add_sqrt_jacobian_mul_le_infDist {M : ℝ} {f : ℂ → ℂ}
    (hf : IsClassPH0 M f) (hM1 : M < 1 / (2 * (Real.log 4 - 1))) {z : ℂ}
    (hz : ‖z‖ ≤ bohrRadius₃ M) :
    ∑' n : ℕ, (‖holCoeff f (n + 2)‖ + ‖antiHolCoeff f (n + 2)‖) * ‖z‖ ^ (n + 2) +
        Real.sqrt |Complex.complexJacobian f z| * ‖z‖ ≤
      Metric.infDist (f 0) (frontier (f '' ball (0 : ℂ) 1)) :=
  hf.tsum_add_sqrt_jacobian_mul_le_infDist_sharp hM1
    (hz.trans (bohrRadius₃_lt_bohrRadius₃Sharp hf.pos hM1).le)

/-- Sharpness of `bohrRadius₃Sharp M` via `extremalHarmonic M` when
`0 < M ≤ 1 / Real.log 4`. -/
theorem bohrRadius₃Sharp_sharp_extremalHarmonic {M r : ℝ} (hM0 : 0 < M)
    (hM : M ≤ 1 / Real.log 4) (hgt : bohrRadius₃Sharp M < r) (hr1 : r < 1) :
    Metric.infDist (extremalHarmonic M 0) (frontier (extremalHarmonic M '' ball (0 : ℂ) 1)) <
      ∑' n : ℕ,
          (‖holCoeff (extremalHarmonic M) (n + 2)‖ +
            ‖antiHolCoeff (extremalHarmonic M) (n + 2)‖) * ‖(r : ℂ)‖ ^ (n + 2) +
        Real.sqrt |Complex.complexJacobian (extremalHarmonic M) (r : ℂ)| * ‖(r : ℂ)‖ := by
  have hM1 : M < 1 / (2 * (Real.log 4 - 1)) := lt_bohrParamBound_of_le_one_div_log_four hM
  have hr0 : 0 ≤ r := ((bohrRadius₃Sharp_spec hM0 hM1).1.1.trans hgt).le
  have hpos : 0 < H3Sharp M r := gt_bohrRadius₃Sharp_imp_pos hM0 hM1 hr1 hgt
  have hlog_nonpos : Real.log (1 - r) ≤ 0 := Real.log_nonpos (by linarith) (by linarith)
  have hbase_nn : 0 ≤ 1 - 2 * M * Real.log (1 - r) := by nlinarith
  have hsqrt :
      Real.sqrt |Complex.complexJacobian (extremalHarmonic M) (r : ℂ)| =
        1 - 2 * M * Real.log (1 - r) := by
    rw [complexJacobian_extremalHarmonic_ofReal hM0 hr0 hr1, abs_sq, Real.sqrt_sq hbase_nn]
  rw [infDist_frontier_extremalHarmonic hM0 hM,
    tsum_coeff_extremalHarmonic_ofReal hM0 hr0 hr1, Complex.norm_of_nonneg hr0, hsqrt]
  rw [H3Sharp_def, distTarget_def] at hpos
  linarith

/-- Non-sharpness of `bohrRadius₃ M`: for every `0 < M ≤ 1 / Real.log 4` and every
`r ∈ (bohrRadius₃ M, bohrRadius₃Sharp M]`, `extremalHarmonic M` still satisfies the Jacobian-Bohr
inequality at `z = (r : ℂ)`. -/
theorem bohrRadius₃_not_sharp_extremalHarmonic {M r : ℝ} (hM0 : 0 < M)
    (hM : M ≤ 1 / Real.log 4) (hgt : bohrRadius₃ M < r) (hle : r ≤ bohrRadius₃Sharp M) :
    ∑' n : ℕ,
        (‖holCoeff (extremalHarmonic M) (n + 2)‖ +
          ‖antiHolCoeff (extremalHarmonic M) (n + 2)‖) * ‖(r : ℂ)‖ ^ (n + 2) +
      Real.sqrt |Complex.complexJacobian (extremalHarmonic M) (r : ℂ)| * ‖(r : ℂ)‖ ≤
    Metric.infDist (extremalHarmonic M 0) (frontier (extremalHarmonic M '' ball (0 : ℂ) 1)) := by
  have hM1 : M < 1 / (2 * (Real.log 4 - 1)) := lt_bohrParamBound_of_le_one_div_log_four hM
  have hr0 : 0 ≤ r := ((bohrRadius₃_spec hM0 hM1).1.1.trans hgt).le
  exact (isClassPH0_extremalHarmonic hM0).tsum_add_sqrt_jacobian_mul_le_infDist_sharp hM1
    (by rwa [Complex.norm_of_nonneg hr0])

end JacobianBohr

/-! ### Refined Bohr Inequality -/

section RefinedBohr

/-- Refined Bohr inequality for `f ∈ IsClassPH0 M` when `M < 1 / (2 * (Real.log 4 - 1))` and
`‖z‖ ≤ bohrRadius₄ M`. -/
theorem IsClassPH0.norm_apply_sq_add_tsum_add_refined_le_infDist {M : ℝ} {f : ℂ → ℂ}
    (hf : IsClassPH0 M f) (hM1 : M < 1 / (2 * (Real.log 4 - 1))) {z : ℂ}
    (hz : ‖z‖ ≤ bohrRadius₄ M) :
    ‖f z‖ ^ 2 +
        ∑' n : ℕ, (‖holCoeff f (n + 2)‖ + ‖antiHolCoeff f (n + 2)‖) * ‖z‖ ^ (n + 2) +
        (‖z‖ / (1 - ‖z‖)) *
          ∑' n : ℕ, (‖holCoeff f (n + 2)‖ + ‖antiHolCoeff f (n + 2)‖) ^ 2 * ‖z‖ ^ (2 * (n + 2)) ≤
      Metric.infDist (f 0) (frontier (f '' ball (0 : ℂ) 1)) := by
  have hz_lt : ‖z‖ < 1 := hz.trans_lt (bohrRadius₄_spec hf.pos hM1).1.2
  have hz1 : z ∈ ball (0 : ℂ) 1 := mem_ball_zero_iff.mpr hz_lt
  have hgrowth := hf.norm_apply_le hz1
  have hgrowth_sq : ‖f z‖ ^ 2 ≤ (‖z‖ + 2 * M * phiSeries ‖z‖) ^ 2 := by
    rw [phiSeries_def]
    exact pow_le_pow_left₀ (norm_nonneg _) hgrowth 2
  have htsum := hf.tsum_norm_holCoeff_add_antiHolCoeff_mul_pow_le (norm_nonneg z) hz_lt
  have href_tsum := tsum_sq_coeff_mul_pow_le hf (norm_nonneg z) hz_lt
  have hfac_nn : 0 ≤ ‖z‖ / (1 - ‖z‖) := div_nonneg (norm_nonneg z) (sub_pos.mpr hz_lt).le
  have href := mul_le_mul_of_nonneg_left href_tsum hfac_nn
  have heq_fac : (‖z‖ / (1 - ‖z‖)) * (4 * M ^ 2 * refinedSeries ‖z‖) =
      (4 * M ^ 2 * ‖z‖ / (1 - ‖z‖)) * refinedSeries ‖z‖ := by ring
  have hH4 : H4 M ‖z‖ ≤ 0 := (bohrRadius₄_le_iff hf.pos hM1 ⟨norm_nonneg z, hz_lt⟩).mpr hz
  have hdist := hf.le_infDist_frontier
  rw [← phiSeries_def] at htsum
  rw [H4_def, distTarget_def] at hH4
  linarith

/-- Sharpness of `bohrRadius₄ M` via `extremalHarmonic M` when `0 < M ≤ 1 / Real.log 4`. -/
theorem bohrRadius₄_sharp_extremalHarmonic {M r : ℝ} (hM0 : 0 < M) (hM : M ≤ 1 / Real.log 4)
    (hgt : bohrRadius₄ M < r) (hr1 : r < 1) :
    Metric.infDist (extremalHarmonic M 0) (frontier (extremalHarmonic M '' ball (0 : ℂ) 1)) <
      ‖extremalHarmonic M (r : ℂ)‖ ^ 2 +
        ∑' n : ℕ,
          (‖holCoeff (extremalHarmonic M) (n + 2)‖ +
            ‖antiHolCoeff (extremalHarmonic M) (n + 2)‖) * ‖(r : ℂ)‖ ^ (n + 2) +
        (‖(r : ℂ)‖ / (1 - ‖(r : ℂ)‖)) *
          ∑' n : ℕ,
            (‖holCoeff (extremalHarmonic M) (n + 2)‖ +
              ‖antiHolCoeff (extremalHarmonic M) (n + 2)‖) ^ 2 * ‖(r : ℂ)‖ ^ (2 * (n + 2)) := by
  have hM1 : M < 1 / (2 * (Real.log 4 - 1)) := lt_bohrParamBound_of_le_one_div_log_four hM
  have hr0 : 0 ≤ r := ((bohrRadius₄_spec hM0 hM1).1.1.trans hgt).le
  have hpos : 0 < H4 M r := gt_bohrRadius₄_imp_pos hM0 hM1 hr1 hgt
  rw [infDist_frontier_extremalHarmonic hM0 hM,
    norm_extremalHarmonic_ofReal_nonneg hM0 hr0 hr1,
    tsum_coeff_extremalHarmonic_ofReal hM0 hr0 hr1,
    tsum_coeff_sq_extremalHarmonic_ofReal hM0 hr0 hr1, Complex.norm_of_nonneg hr0]
  have heq : 2 * M * (r + (1 - r) * Real.log (1 - r)) = 2 * M * phiSeries r := by
    rw [phiSeries_def]
  have heq2 : (r / (1 - r)) * (4 * M ^ 2 * refinedSeries r) =
      (4 * M ^ 2 * r / (1 - r)) * refinedSeries r := by ring
  rw [heq, heq2]
  rw [H4_def, distTarget_def] at hpos
  linarith

end RefinedBohr

/-! ### Non-Holomorphic Polynomial Witness Instantiations -/

section PolyWitnessInstantiations

/-- Parameter membership `0 < 1 / 2 ∧ 1 / 2 < 1 / (2 * (Real.log 4 - 1))`. -/
theorem half_mem_bohrParamRange :
    (0 : ℝ) < 1 / 2 ∧ (1 / 2 : ℝ) < 1 / (2 * (Real.log 4 - 1)) := by
  refine ⟨by norm_num, lt_bohrParamBound_of_le_one_div_log_four ?_⟩
  have hlog4_pos : 0 < Real.log 4 := by
    rw [Real.log_four_eq]
    linarith [Real.log_two_gt_d9]
  have hlog4_lt : Real.log 4 < 2 := by
    rw [Real.log_four_eq]
    linarith [Real.log_two_lt_d9]
  rw [le_div_iff₀ hlog4_pos]
  linarith

/-- Explicit second antiholomorphic coefficient `antiHolCoeff (polyWitness M) 2 = M / 4`. -/
theorem antiHolCoeff_polyWitness_two {M : ℝ} (hM : 0 < M) :
    antiHolCoeff (polyWitness M) 2 = (M / 4 : ℂ) := by
  let h : ℂ → ℂ := fun z ↦ z + (M / 4 : ℂ) * z ^ 2
  let g : ℂ → ℂ := fun z ↦ (M / 4 : ℂ) * z ^ 2
  have hh_an : AnalyticOnNhd ℂ h (ball (0 : ℂ) 1) :=
    analyticOnNhd_id.add (analyticOnNhd_const.mul (analyticOnNhd_id.pow 2))
  have hg_an : AnalyticOnNhd ℂ g (ball (0 : ℂ) 1) :=
    analyticOnNhd_const.mul (analyticOnNhd_id.pow 2)
  have hfH := (isClassPH0_polyWitness hM).isClassH0.isClassH
  rw [hfH.antiHolCoeff_eq hh_an hg_an (by simp [g]) fun z _ ↦ ?_]
  · let c : ℕ → ℂ := fun k ↦ if k = 2 then (M / 4 : ℂ) else 0
    let p : FormalMultilinearSeries ℂ ℂ ℂ := FormalMultilinearSeries.ofScalars ℂ c
    have hp : HasFPowerSeriesAt g p 0 := hasFPowerSeriesAt_iff.mpr <|
      Eventually.of_forall fun z ↦ by
        rw [zero_add]
        have hsum : HasSum (fun n : ℕ ↦ c n * z ^ n) (g z) := by
          have heq : (fun n : ℕ ↦ c n * z ^ n) = fun n : ℕ ↦ if n = 2 then g z else 0 := by
            ext n
            by_cases hn : n = 2
            · subst hn; simp [c, g]
            · simp [c, hn]
          rw [heq]
          exact hasSum_ite_eq 2 (g z)
        exact hsum.congr_fun fun n ↦ by simp [p, mul_comm]
    have hcoeff := congrArg (fun q : FormalMultilinearSeries ℂ ℂ ℂ ↦ q.coeff 2)
      (hp.analyticAt.hasFPowerSeriesAt.eq_formalMultilinearSeries hp)
    simpa [p, c, Complex.taylorCoeffAtZero_def, div_eq_inv_mul, mul_comm] using hcoeff
  · simp [polyWitness_def, h, g, map_mul, map_pow, map_div₀, map_ofNat]

/-- Nonvanishing of `antiHolCoeff (polyWitness (1 / 2)) 2 = 1 / 8`. -/
theorem antiHolCoeff_polyWitness_half_two_ne_zero :
    antiHolCoeff (polyWitness (1 / 2)) 2 = (1 / 8 : ℂ) ∧
      antiHolCoeff (polyWitness (1 / 2)) 2 ≠ 0 := by
  have heq : antiHolCoeff (polyWitness (1 / 2)) 2 = (1 / 8 : ℂ) := by
    rw [antiHolCoeff_polyWitness_two (by norm_num)]
    norm_num
  exact ⟨heq, heq ▸ by norm_num⟩

/-- Nonvanishing of `antiHolPart (polyWitness (1 / 2))`, confirming genuine non-holomorphicity. -/
theorem antiHolPart_polyWitness_half_ne_zero : antiHolPart (polyWitness (1 / 2)) ≠ 0 := by
  intro h0
  have hc : antiHolCoeff (polyWitness (1 / 2)) 2 = 0 := by
    rw [antiHolCoeff_def, h0, Complex.taylorCoeffAtZero_def]
    simp
  exact antiHolCoeff_polyWitness_half_two_ne_zero.2 hc

private lemma distTarget_half_gt : (613 / 1000 : ℝ) < distTarget (1 / 2) := by
  rw [distTarget_def]
  linarith [Real.log_two_lt_d9]

/-- Explicit lower bound `1 / 5 < bohrRadius₁ (1 / 2)`. -/
theorem one_fifth_lt_bohrRadius₁_half : (1 / 5 : ℝ) < bohrRadius₁ (1 / 2) := by
  have hM := half_mem_bohrParamRange
  have hr : (1 / 5 : ℝ) ∈ Ico (0 : ℝ) 1 := by norm_num
  have hphi := phiSeries_le_sq_div_two_mul_one_sub hr
  have hH1_neg : H1 (1 / 2) (1 / 5) < 0 := by
    rw [H1_def]
    norm_num at hphi ⊢
    linarith [distTarget_half_gt]
  exact (bohrRadius₁_lt_iff hM.1 hM.2 hr).mp hH1_neg

/-- Explicit lower bound `1 / 5 < bohrRadius₂ (1 / 2)`. -/
theorem one_fifth_lt_bohrRadius₂_half : (1 / 5 : ℝ) < bohrRadius₂ (1 / 2) := by
  have hM := half_mem_bohrParamRange
  have hr : (1 / 5 : ℝ) ∈ Ico (0 : ℝ) 1 := by norm_num
  have hphi := phiSeries_le_sq_div_two_mul_one_sub hr
  have harea := areaSeries_le_pow_four_div_two_mul_one_sub_sq hr
  have hH2_neg : H2 (1 / 2) (1 / 5) < 0 := by
    rw [H2_def]
    norm_num at hphi harea ⊢
    linarith [distTarget_half_gt]
  exact (bohrRadius₂_lt_iff hM.1 hM.2 hr).mp hH2_neg

/-- Explicit lower bound `1 / 5 < bohrRadius₃ (1 / 2)`. -/
theorem one_fifth_lt_bohrRadius₃_half : (1 / 5 : ℝ) < bohrRadius₃ (1 / 2) := by
  have hM := half_mem_bohrParamRange
  have hr : (1 / 5 : ℝ) ∈ Ico (0 : ℝ) 1 := by norm_num
  have hphi := phiSeries_le_sq_div_two_mul_one_sub hr
  have hlog : -Real.log (1 - (1 / 5 : ℝ)) ≤ (1 / 5 : ℝ) / (1 - (1 / 5 : ℝ)) := by
    have hpos : (0 : ℝ) < 1 - 1 / 5 := by norm_num
    have h := Real.log_le_sub_one_of_pos (inv_pos.mpr hpos)
    rw [Real.log_inv, inv_eq_one_div, div_sub_one hpos.ne'] at h
    simpa [sub_sub_cancel] using h
  have hH3_neg : H3 (1 / 2) (1 / 5) < 0 := by
    rw [H3_def]
    norm_num at hphi hlog ⊢
    linarith [distTarget_half_gt]
  exact (bohrRadius₃_lt_iff hM.1 hM.2 hr).mp hH3_neg

/-- Explicit lower bound `1 / 5 < bohrRadius₄ (1 / 2)`. -/
theorem one_fifth_lt_bohrRadius₄_half : (1 / 5 : ℝ) < bohrRadius₄ (1 / 2) := by
  have hM := half_mem_bohrParamRange
  have hr : (1 / 5 : ℝ) ∈ Ico (0 : ℝ) 1 := by norm_num
  have hphi := phiSeries_le_sq_div_two_mul_one_sub hr
  have hphi0 := phiSeries_nonneg hr
  have href := refinedSeries_le_pow_four_div_four_mul_one_sub_sq hr
  have hsq : ((1 / 5 : ℝ) + 2 * (1 / 2) * phiSeries (1 / 5)) ^ 2 ≤
      ((1 / 5 : ℝ) + (1 / 40 : ℝ)) ^ 2 := by
    have h0 : (0 : ℝ) ≤ (1 / 5 : ℝ) + 2 * (1 / 2) * phiSeries (1 / 5) := by linarith
    nlinarith
  have hfac : (0 : ℝ) ≤ 4 * (1 / 2 : ℝ) ^ 2 * (1 / 5) / (1 - 1 / 5) := by norm_num
  have hterm : 4 * (1 / 2 : ℝ) ^ 2 * (1 / 5) / (1 - 1 / 5) * refinedSeries (1 / 5) ≤
      4 * (1 / 2 : ℝ) ^ 2 * (1 / 5) / (1 - 1 / 5) *
        ((1 / 5 : ℝ) ^ 4 / (4 * (1 - (1 / 5 : ℝ) ^ 2))) :=
    mul_le_mul_of_nonneg_left href hfac
  have hH4_neg : H4 (1 / 2) (1 / 5) < 0 := by
    rw [H4_def]
    norm_num at hphi href hsq hterm ⊢
    linarith [distTarget_half_gt]
  exact (bohrRadius₄_lt_iff hM.1 hM.2 hr).mp hH4_neg

private lemma norm_one_fifth_complex : ‖(1 / 5 : ℂ)‖ = (1 / 5 : ℝ) := by
  rw [show (1 / 5 : ℂ) = ((1 / 5 : ℝ) : ℂ) by norm_num, Complex.norm_of_nonneg (by norm_num)]

/-- Positivity of all Bohr radii at `M = 1 / 2`. -/
theorem bohrRadii_half_pos :
    0 < bohrRadius₁ (1 / 2) ∧ 0 < bohrRadius₂ (1 / 2) ∧ 0 < bohrRadius₃ (1 / 2) ∧
      0 < bohrRadius₃Sharp (1 / 2) ∧ 0 < bohrRadius₄ (1 / 2) :=
  ⟨(by norm_num : (0 : ℝ) < 1 / 5).trans one_fifth_lt_bohrRadius₁_half,
    (by norm_num : (0 : ℝ) < 1 / 5).trans one_fifth_lt_bohrRadius₂_half,
    (by norm_num : (0 : ℝ) < 1 / 5).trans one_fifth_lt_bohrRadius₃_half,
    (by norm_num : (0 : ℝ) < 1 / 5).trans
      (one_fifth_lt_bohrRadius₃_half.trans
        (bohrRadius₃_lt_bohrRadius₃Sharp half_mem_bohrParamRange.1 half_mem_bohrParamRange.2)),
    (by norm_num : (0 : ℝ) < 1 / 5).trans one_fifth_lt_bohrRadius₄_half⟩

/-- Concrete nonzero witness `z = (1 / 5 : ℂ)` satisfying the Bohr-Rogosinski inequality for the
non-holomorphic mapping `polyWitness (1 / 2)`. -/
theorem polyWitness_half_satisfies_bohrRogosinski_ineq :
    ‖(1 / 5 : ℂ)‖ + ‖polyWitness (1 / 2) (1 / 5 : ℂ)‖ +
        ∑' n : ℕ,
          (‖holCoeff (polyWitness (1 / 2)) (n + 2)‖ +
            ‖antiHolCoeff (polyWitness (1 / 2)) (n + 2)‖) * ‖(1 / 5 : ℂ)‖ ^ (n + 2) ≤
      Metric.infDist (polyWitness (1 / 2) 0) (frontier (polyWitness (1 / 2) '' ball (0 : ℂ) 1)) :=
  (isClassPH0_polyWitness half_mem_bohrParamRange.1).norm_add_norm_apply_add_tsum_le_infDist
    half_mem_bohrParamRange.2 (norm_one_fifth_complex ▸ one_fifth_lt_bohrRadius₁_half.le)

/-- Concrete nonzero witness `z = (1 / 5 : ℂ)` satisfying the improved Bohr inequality in
`harmonicSubdiskArea` form for `polyWitness (1 / 2)`. -/
theorem polyWitness_half_satisfies_subdiskArea_ineq :
    ‖polyWitness (1 / 2) (1 / 5 : ℂ)‖ +
        ∑' n : ℕ,
          (‖holCoeff (polyWitness (1 / 2)) (n + 2)‖ +
            ‖antiHolCoeff (polyWitness (1 / 2)) (n + 2)‖) * ‖(1 / 5 : ℂ)‖ ^ (n + 2) +
        harmonicSubdiskArea (polyWitness (1 / 2)) ‖(1 / 5 : ℂ)‖ / Real.pi ≤
      Metric.infDist (polyWitness (1 / 2) 0)
        (frontier (polyWitness (1 / 2) '' ball (0 : ℂ) 1)) :=
  (isClassPH0_polyWitness
    half_mem_bohrParamRange.1).norm_apply_add_tsum_add_area_div_pi_le_infDist
    half_mem_bohrParamRange.2 (norm_one_fifth_complex ▸ one_fifth_lt_bohrRadius₂_half.le)

/-- Concrete nonzero witness `z = (1 / 5 : ℂ)` satisfying the improved Bohr inequality in
geometric Lebesgue volume form for `polyWitness (1 / 2)`. -/
theorem polyWitness_half_satisfies_area_ineq :
    ‖polyWitness (1 / 2) (1 / 5 : ℂ)‖ +
        ∑' n : ℕ,
          (‖holCoeff (polyWitness (1 / 2)) (n + 2)‖ +
            ‖antiHolCoeff (polyWitness (1 / 2)) (n + 2)‖) * ‖(1 / 5 : ℂ)‖ ^ (n + 2) +
        (volume (polyWitness (1 / 2) '' ball (0 : ℂ) ‖(1 / 5 : ℂ)‖)).toReal / Real.pi ≤
      Metric.infDist (polyWitness (1 / 2) 0)
        (frontier (polyWitness (1 / 2) '' ball (0 : ℂ) 1)) :=
  (isClassPH0_polyWitness
    half_mem_bohrParamRange.1).norm_apply_add_tsum_add_volume_div_pi_le_infDist
    half_mem_bohrParamRange.2 (norm_one_fifth_complex ▸ one_fifth_lt_bohrRadius₂_half.le)

/-- Concrete nonzero witness `z = (1 / 5 : ℂ)` satisfying the Jacobian-type Bohr inequality for
`polyWitness (1 / 2)` (valid up to `bohrRadius₃ (1 / 2)` and `bohrRadius₃Sharp (1 / 2)`). -/
theorem polyWitness_half_satisfies_jacobian_ineq :
    ∑' n : ℕ,
        (‖holCoeff (polyWitness (1 / 2)) (n + 2)‖ +
          ‖antiHolCoeff (polyWitness (1 / 2)) (n + 2)‖) * ‖(1 / 5 : ℂ)‖ ^ (n + 2) +
      Real.sqrt |Complex.complexJacobian (polyWitness (1 / 2)) (1 / 5 : ℂ)| * ‖(1 / 5 : ℂ)‖ ≤
    Metric.infDist (polyWitness (1 / 2) 0)
      (frontier (polyWitness (1 / 2) '' ball (0 : ℂ) 1)) :=
  (isClassPH0_polyWitness half_mem_bohrParamRange.1).tsum_add_sqrt_jacobian_mul_le_infDist
    half_mem_bohrParamRange.2 (norm_one_fifth_complex ▸ one_fifth_lt_bohrRadius₃_half.le)

/-- Concrete nonzero witness `z = (1 / 5 : ℂ)` satisfying the sharp-radius Jacobian-type Bohr
inequality (`‖z‖ ≤ bohrRadius₃Sharp (1 / 2)`) for `polyWitness (1 / 2)`. -/
theorem polyWitness_half_satisfies_jacobian_sharp_ineq :
    ∑' n : ℕ,
        (‖holCoeff (polyWitness (1 / 2)) (n + 2)‖ +
          ‖antiHolCoeff (polyWitness (1 / 2)) (n + 2)‖) * ‖(1 / 5 : ℂ)‖ ^ (n + 2) +
      Real.sqrt |Complex.complexJacobian (polyWitness (1 / 2)) (1 / 5 : ℂ)| * ‖(1 / 5 : ℂ)‖ ≤
    Metric.infDist (polyWitness (1 / 2) 0)
      (frontier (polyWitness (1 / 2) '' ball (0 : ℂ) 1)) :=
  (isClassPH0_polyWitness half_mem_bohrParamRange.1).tsum_add_sqrt_jacobian_mul_le_infDist_sharp
    half_mem_bohrParamRange.2
    (norm_one_fifth_complex ▸ (one_fifth_lt_bohrRadius₃_half.trans
      (bohrRadius₃_lt_bohrRadius₃Sharp half_mem_bohrParamRange.1 half_mem_bohrParamRange.2)).le)

/-- Concrete nonzero witness `z = (1 / 5 : ℂ)` satisfying the refined Bohr inequality for
`polyWitness (1 / 2)`. -/
theorem polyWitness_half_satisfies_refined_ineq :
    ‖polyWitness (1 / 2) (1 / 5 : ℂ)‖ ^ 2 +
        ∑' n : ℕ,
          (‖holCoeff (polyWitness (1 / 2)) (n + 2)‖ +
            ‖antiHolCoeff (polyWitness (1 / 2)) (n + 2)‖) * ‖(1 / 5 : ℂ)‖ ^ (n + 2) +
        (‖(1 / 5 : ℂ)‖ / (1 - ‖(1 / 5 : ℂ)‖)) *
          ∑' n : ℕ,
            (‖holCoeff (polyWitness (1 / 2)) (n + 2)‖ +
              ‖antiHolCoeff (polyWitness (1 / 2)) (n + 2)‖) ^ 2 *
              ‖(1 / 5 : ℂ)‖ ^ (2 * (n + 2)) ≤
      Metric.infDist (polyWitness (1 / 2) 0)
        (frontier (polyWitness (1 / 2) '' ball (0 : ℂ) 1)) :=
  (isClassPH0_polyWitness half_mem_bohrParamRange.1).norm_apply_sq_add_tsum_add_refined_le_infDist
    half_mem_bohrParamRange.2 (norm_one_fifth_complex ▸ one_fifth_lt_bohrRadius₄_half.le)

end PolyWitnessInstantiations

end Papers.arxiv_2104_04509

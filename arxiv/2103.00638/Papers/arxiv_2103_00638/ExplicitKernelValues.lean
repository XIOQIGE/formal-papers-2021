module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Adel Khalfallah, Fathi Haggui, Miodrag Mateljević, "Khavinson conjecture for hyperbolic harmonic
functions on the unit ball", arXiv:2103.00638 (v1), https://arxiv.org/abs/2103.00638. Original
paper copyright (c) 2021 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
README.md. -/

public import PaperLib.Analysis.SpecialFunctions.Racah
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.OrdinaryHypergeometric
public import Mathlib.Probability.Distributions.Beta
public import Papers.arxiv_2103_00638.KhavinsonIntegral

import PaperLib.Analysis.SpecialFunctions.Hypergeometric.Quadratic
import PaperLib.MeasureTheory.Integral.CodimSphereSlice
import Mathlib.Analysis.Analytic.Binomial
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import TauCeti.Analysis.SpecialFunctions.Beta.Basic
import TauCeti.Analysis.SpecialFunctions.OrdinaryHypergeometric

/-!
# Explicit Evaluations of the Khavinson Integral and Errata Counterexamples

This module formalizes Section 3 of Adel Khalfallah, Fathi Haggui, and Miodrag Mateljević,
*Khavinson conjecture for hyperbolic harmonic functions on the unit ball*, `arXiv:2103.00638v1`,
computing explicit closed-form and hypergeometric expressions for the Khavinson directional
integral $\mathcal{K}_p(x; \ell)$ across the four regimes $p = \infty$, $p = n$, $1 < p < n$,
and $n < p \le \infty$, together with repaired statements and concrete counterexamples for the
normalization discrepancies in Subsection 3.4.

## Main declarations

- Subsection 3.1 ($p = \infty$):
  `khavinsonIntegral_top_eq_vol`, `khavinsonIntegral_top_eq_gamma`,
  `khavinsonIntegral_top_dim_two`, `khavinsonIntegral_top_dim_three`.
- Subsection 3.2 ($p = n$):
  `khavinsonIntegral_eq_dim_beta`, `khavinsonIntegral_eq_dim_gamma`.
- Subsection 3.3 ($1 < p < n$, radial direction via ${}_3F_2$):
  `khavinsonIntegral_axis_zero_eq_hypergeometric_3F2`,
  `khavinsonIntegral_radial_eq_hypergeometric_3F2`.
- Subsection 3.4 ($n < p \le \infty$, Lemma 6, Remark 3.1, tangential direction via ${}_2F_1$ and
  Kummer's quadratic transformation, and errata counterexamples):
  `integral_sphere_coord0_odd_mul_abs_coord1_rpow`,
  `integral_sphere_coord0_even_mul_abs_coord1_rpow_beta`,
  `integral_sphere_coord0_even_mul_abs_coord1_rpow_gamma`,
  `integral_circle_coord0_even_mul_abs_coord1_rpow`,
  `khavinsonIntegral_tangential_eq_hypergeometric_2F1_u`,
  `khavinsonIntegral_tangential_eq_hypergeometric_2F1`,
  `erratum_lemma6_counterexample`, `erratum_remark_circle_counterexample`,
  `erratum_case_gt_dim_counterexample`.

## Source correspondence

- Subsection 3.1 (`main.tex`, lines 547–560):
  `khavinsonIntegral_top_eq_vol`, `khavinsonIntegral_top_eq_gamma`,
  `khavinsonIntegral_top_dim_two`, `khavinsonIntegral_top_dim_three`.
- Subsection 3.2 (`main.tex`, lines 580–605):
  `khavinsonIntegral_eq_dim_beta`, `khavinsonIntegral_eq_dim_gamma`.
- Subsection 3.3 (`main.tex`, lines 606–697):
  `khavinsonIntegral_axis_zero_eq_hypergeometric_3F2`,
  `khavinsonIntegral_radial_eq_hypergeometric_3F2`.
- Subsection 3.4 (`main.tex`, lines 705–770):
  `integral_sphere_coord0_odd_mul_abs_coord1_rpow`,
  `integral_sphere_coord0_even_mul_abs_coord1_rpow_beta`,
  `integral_sphere_coord0_even_mul_abs_coord1_rpow_gamma`,
  `integral_circle_coord0_even_mul_abs_coord1_rpow`,
  `khavinsonIntegral_tangential_eq_hypergeometric_2F1_u`,
  `khavinsonIntegral_tangential_eq_hypergeometric_2F1`,
  `erratum_lemma6_counterexample`, `erratum_remark_circle_counterexample`,
  `erratum_case_gt_dim_counterexample`.

## Formalization Notes

See `README.md#formalization-notes` for the factor-of-$2$ discrepancy in Subsection 3.4
(Lemma 6(2), lines 712, 724, 745, 755, 768, 769) and the missing $1 / \pi$ normalization factor
in Remark 3.1 (line 730) of `arXiv:2103.00638v1`, witnessed here by
`erratum_lemma6_counterexample`, `erratum_remark_circle_counterexample`, and
`erratum_case_gt_dim_counterexample`.
-/

public section

open Filter MeasureTheory Metric Polynomial Set
open scoped ENNReal Nat RealInnerProductSpace Topology Interval

namespace Papers.arxiv_2103_00638

/-! ### Private Beta, trigonometric, Gamma, and binomial-series helpers -/

private lemma integral_one_sub_sq_rpow_mul_rpow {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    (∫ r in (0 : ℝ)..1, (1 - r ^ 2) ^ (a - 1) * r ^ (2 * b - 1)) =
      (1 / 2 : ℝ) * ProbabilityTheory.beta a b := by
  let w : ℝ → ℝ := fun t ↦ |t| ^ (2 * b - 1) * (1 - t ^ 2) ^ (a - 1)
  have hw_all : IntervalIntegrable w volume (-1) 1 :=
    Real.intervalIntegrable_abs_rpow_mul_one_sub_sq_rpow (by linarith) (by linarith)
  have hw_neg : IntervalIntegrable w volume (-1) 0 :=
    hw_all.mono_set (uIcc_subset_uIcc left_mem_uIcc (by norm_num [uIcc_of_le]))
  have hw_pos : IntervalIntegrable w volume 0 1 :=
    hw_all.mono_set (uIcc_subset_uIcc (by norm_num [uIcc_of_le]) right_mem_uIcc)
  have hfold : (∫ t in (-1 : ℝ)..0, w t) = ∫ t in (0 : ℝ)..1, w t := by
    simpa only [neg_zero, w, abs_neg, neg_sq] using
      (intervalIntegral.integral_comp_neg (a := (0 : ℝ)) (b := 1) w).symm
  have hsym : (∫ t in (-1 : ℝ)..1, w t) = 2 * ∫ t in (0 : ℝ)..1, w t := by
    rw [← intervalIntegral.integral_add_adjacent_intervals hw_neg hw_pos, hfold, two_mul]
  have hbeta := Real.integral_abs_rpow_mul_one_sub_sq_rpow
    (a := 2 * b - 1) (b := a - 1) (by linarith) (by linarith)
  have hhalf : (∫ t in (0 : ℝ)..1, w t) = (1 / 2 : ℝ) * ProbabilityTheory.beta a b := by
    have h1 : ((2 * b - 1) + 1) / 2 = b := by ring
    have h2 : a - 1 + 1 = a := by ring
    change (∫ t in (-1 : ℝ)..1, w t) = _ at hbeta
    rw [h1, h2, ProbabilityTheory.beta_comm b a] at hbeta
    linarith
  rw [← hhalf]
  refine intervalIntegral.integral_congr fun r hr ↦ ?_
  rw [uIcc_of_le zero_le_one] at hr
  dsimp [w]
  rw [abs_of_nonneg hr.1, mul_comm]

private lemma image_sin_Ioo_zero_pi_div_two :
    Real.sin '' Ioo (0 : ℝ) (Real.pi / 2) = Ioo (0 : ℝ) 1 := by
  ext t
  simp only [mem_image, mem_Ioo]
  constructor
  · rintro ⟨θ, ⟨h0, hpi⟩, rfl⟩
    have h1 : Real.sin 0 < Real.sin θ :=
      Real.strictMonoOn_sin ⟨by linarith [Real.pi_pos], by positivity⟩
        ⟨by linarith [h0, Real.pi_pos], hpi.le⟩ h0
    have h2 : Real.sin θ < Real.sin (Real.pi / 2) :=
      Real.strictMonoOn_sin ⟨by linarith [h0, Real.pi_pos], hpi.le⟩
        ⟨by linarith [Real.pi_pos], le_rfl⟩ hpi
    rw [Real.sin_zero] at h1
    rw [Real.sin_pi_div_two] at h2
    exact ⟨h1, h2⟩
  · rintro ⟨ht0, ht1⟩
    refine ⟨Real.arcsin t, ⟨Real.arcsin_pos.mpr ht0, Real.arcsin_lt_pi_div_two.mpr ht1⟩,
      Real.sin_arcsin (by linarith) ht1.le⟩

private lemma integral_cos_rpow_mul_sin_rpow_zero_pi_div_two {a b : ℝ}
    (ha : -1 < a) (hb : -1 < b) :
    (∫ θ in (0 : ℝ)..(Real.pi / 2), Real.cos θ ^ a * Real.sin θ ^ b) =
      (1 / 2 : ℝ) * ProbabilityTheory.beta ((a + 1) / 2) ((b + 1) / 2) := by
  let H : ℝ → ℝ := fun t ↦ (1 - t ^ 2) ^ ((a + 1) / 2 - 1) * t ^ (2 * ((b + 1) / 2) - 1)
  have hinj : InjOn Real.sin (Ioo (0 : ℝ) (Real.pi / 2)) :=
    Real.strictMonoOn_sin.injOn.mono
      (Ioo_subset_Icc_self.trans (Icc_subset_Icc_left (by linarith [Real.pi_pos])))
  have hchg := MeasureTheory.integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo
    (fun θ _ ↦ (Real.hasDerivAt_sin θ).hasDerivWithinAt) hinj H
  rw [image_sin_Ioo_zero_pi_div_two] at hchg
  have hrad := integral_one_sub_sq_rpow_mul_rpow (a := (a + 1) / 2) (b := (b + 1) / 2)
    (by linarith) (by linarith)
  rw [intervalIntegral.integral_of_le (by positivity : (0 : ℝ) ≤ Real.pi / 2),
    MeasureTheory.integral_Ioc_eq_integral_Ioo, ← hrad,
    intervalIntegral.integral_of_le zero_le_one, MeasureTheory.integral_Ioc_eq_integral_Ioo]
  change _ = ∫ t in Ioo (0 : ℝ) 1, H t
  rw [hchg]
  refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioo fun θ hθ ↦ ?_
  have hcos_pos : 0 < Real.cos θ :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [hθ.1, Real.pi_pos], hθ.2⟩
  dsimp only [H]
  rw [smul_eq_mul, abs_of_pos hcos_pos, ← Real.cos_sq' θ,
    show 2 * ((b + 1) / 2) - 1 = b by ring,
    ← Real.rpow_natCast (Real.cos θ) 2, ← Real.rpow_mul hcos_pos.le,
    show ((2 : ℕ) : ℝ) * ((a + 1) / 2 - 1) = a - 1 by push_cast; ring, ← mul_assoc]
  congr 1
  rw [show Real.cos θ * Real.cos θ ^ (a - 1) = Real.cos θ ^ (1 : ℝ) * Real.cos θ ^ (a - 1) by
      rw [Real.rpow_one],
    ← Real.rpow_add hcos_pos, show (1 : ℝ) + (a - 1) = a by ring]

private lemma integral_cos_even_mul_abs_sin_rpow_neg_pi_pi (k : ℕ) {q : ℝ} (hq : 0 ≤ q) :
    (∫ θ in (-Real.pi)..Real.pi, Real.cos θ ^ (2 * k) * |Real.sin θ| ^ q) =
      2 * ProbabilityTheory.beta ((k : ℝ) + 1 / 2) ((q + 1) / 2) := by
  let c : ℝ → ℝ := fun θ ↦ Real.cos θ ^ (2 * k) * |Real.sin θ| ^ q
  have hc : Continuous c :=
    (Real.continuous_cos.pow _).mul ((Real.continuous_sin.abs).rpow_const fun _ ↦ Or.inr hq)
  have h1 : (∫ θ in (-Real.pi)..Real.pi, c θ) = 2 * ∫ θ in (0 : ℝ)..Real.pi, c θ := by
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (hc.intervalIntegrable (-Real.pi) 0) (hc.intervalIntegrable 0 Real.pi)]
    have hneg : (∫ θ in (-Real.pi)..0, c θ) = ∫ θ in (0 : ℝ)..Real.pi, c θ := by
      calc
        (∫ θ in (-Real.pi)..0, c θ) = ∫ θ in (-Real.pi)..(-(0 : ℝ)), c θ := by
          congr 1; ring
        _ = ∫ θ in (0 : ℝ)..Real.pi, c (-θ) :=
          (intervalIntegral.integral_comp_neg (a := 0) (b := Real.pi) c).symm
        _ = ∫ θ in (0 : ℝ)..Real.pi, c θ := by
          congr 1; ext θ; simp [c, Real.cos_neg, Real.sin_neg]
    rw [hneg]; ring
  have h2 : (∫ θ in (0 : ℝ)..Real.pi, c θ) = 2 * ∫ θ in (0 : ℝ)..(Real.pi / 2), c θ := by
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (hc.intervalIntegrable 0 (Real.pi / 2)) (hc.intervalIntegrable (Real.pi / 2) Real.pi)]
    have hsub : (∫ θ in (Real.pi / 2)..Real.pi, c θ) = ∫ θ in (0 : ℝ)..(Real.pi / 2), c θ := by
      calc
        (∫ θ in (Real.pi / 2)..Real.pi, c θ)
          = ∫ θ in (Real.pi - Real.pi / 2)..(Real.pi - 0), c θ := by congr 1 <;> ring
        _ = ∫ θ in (0 : ℝ)..(Real.pi / 2), c (Real.pi - θ) :=
          (intervalIntegral.integral_comp_sub_left (a := 0) (b := Real.pi / 2) c Real.pi).symm
        _ = ∫ θ in (0 : ℝ)..(Real.pi / 2), c θ := by
          congr 1; ext θ
          simp only [c, Real.cos_pi_sub, Real.sin_pi_sub, (even_two_mul k).neg_pow]
    rw [hsub]; ring
  have h3 : (∫ θ in (0 : ℝ)..(Real.pi / 2), c θ) =
      ∫ θ in (0 : ℝ)..(Real.pi / 2), Real.cos θ ^ ((2 * k : ℕ) : ℝ) * Real.sin θ ^ q := by
    refine intervalIntegral.integral_congr fun θ hθ ↦ ?_
    rw [uIcc_of_le (by positivity : (0 : ℝ) ≤ Real.pi / 2)] at hθ
    dsimp [c]
    rw [Real.rpow_natCast, abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi hθ.1
      (by linarith [hθ.2, Real.pi_pos]))]
  have h4 := integral_cos_rpow_mul_sin_rpow_zero_pi_div_two
    (a := ((2 * k : ℕ) : ℝ)) (b := q) (by linarith [Nat.cast_nonneg (α := ℝ) (2 * k)])
    (by linarith)
  have hk_cast : (((2 * k : ℕ) : ℝ) + 1) / 2 = (k : ℝ) + 1 / 2 := by push_cast; ring
  rw [hk_cast] at h4
  calc
    (∫ θ in (-Real.pi)..Real.pi, c θ) = 4 * ∫ θ in (0 : ℝ)..(Real.pi / 2), c θ := by
      rw [h1, h2]; ring
    _ = 4 * ((1 / 2 : ℝ) * ProbabilityTheory.beta ((k : ℝ) + 1 / 2) ((q + 1) / 2)) := by
      rw [h3, h4]
    _ = 2 * ProbabilityTheory.beta ((k : ℝ) + 1 / 2) ((q + 1) / 2) := by ring

private lemma gamma_add_nat_eq_ascPochhammer_mul {x : ℝ} (hx : 0 < x) (k : ℕ) :
    Real.Gamma (x + k) = (ascPochhammer ℝ k).eval x * Real.Gamma x := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.cast_succ, ← add_assoc, Real.Gamma_add_one (by positivity), ih, ascPochhammer_succ_eval]
    ring

private lemma neg_one_pow_mul_ringChoose_neg (α : ℝ) (m : ℕ) :
    (-1 : ℝ) ^ m * Ring.choose (-α) m = (ascPochhammer ℝ m).eval α / (m ! : ℝ) := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hprev : (-1 : ℝ) ^ m * Ring.choose (-α) m * (m ! : ℝ) = (ascPochhammer ℝ m).eval α :=
      (eq_div_iff (Nat.cast_ne_zero.mpr m.factorial_ne_zero)).mp ih
    have hchoose : ((m + 1 : ℕ) : ℝ) * Ring.choose (-α) (m + 1) =
        Ring.choose (-α) m * (-α - m) := by
      simpa only [Nat.choose_succ_self_right, Nat.add_sub_cancel_left, Ring.choose_one_right,
        nsmul_eq_mul] using Ring.choose_smul_choose (-α) (Nat.le_add_right m 1)
    rw [eq_div_iff (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)), pow_succ,
      ascPochhammer_succ_eval, Nat.factorial_succ, Nat.cast_mul]
    linear_combination (-1 : ℝ) ^ m * (m ! : ℝ) * (-hchoose) + (α + (m : ℝ)) * hprev

private lemma hasSum_one_sub_rpow_neg (α : ℝ) {y : ℝ} (hy : |y| < 1) :
    HasSum (fun m : ℕ ↦ (ascPochhammer ℝ m).eval α / (m ! : ℝ) * y ^ m) ((1 - y) ^ (-α)) := by
  have hy_ball : -y ∈ Metric.eball (0 : ℝ) 1 := by
    rw [Metric.mem_eball, edist_dist, Real.dist_eq, sub_zero, abs_neg]
    exact ENNReal.ofReal_lt_one.mpr hy
  have h := (Real.one_add_rpow_hasFPowerSeriesOnBall_zero (a := -α)).hasSum hy_ball
  rw [zero_add, ← sub_eq_add_neg] at h
  refine h.congr_fun fun m ↦ ?_
  simp only [binomialSeries_apply, List.ofFn_const, List.prod_replicate, smul_eq_mul]
  rw [neg_eq_neg_one_mul y, mul_pow, ← mul_assoc, mul_comm (Ring.choose (-α) m),
    neg_one_pow_mul_ringChoose_neg]

private lemma summable_norm_binomial (α : ℝ) {u : ℝ} (hu : |u| < 1) :
    Summable (fun m : ℕ ↦ ‖(ascPochhammer ℝ m).eval α / (m ! : ℝ) * u ^ m‖) := by
  have hrad := TauCeti.one_le_radius_ordinaryHypergeometricSeries ℝ α 1 1
  have hmem : |u| ∈ Metric.eball (0 : ℝ) (ordinaryHypergeometricSeries ℝ α 1 1).radius :=
    Metric.eball_subset_eball hrad (by
      rw [Metric.mem_eball, edist_dist, dist_zero_right, Real.norm_eq_abs, abs_abs]
      exact ENNReal.ofReal_lt_one.mpr hu)
  refine ((ordinaryHypergeometricSeries ℝ α 1 1).summable_norm_apply hmem).congr fun m ↦ ?_
  have hm_pos : (0 : ℝ) < m ! := Nat.cast_pos.mpr m.factorial_pos
  simp only [ordinaryHypergeometricSeries_apply_eq, smul_eq_mul, Real.norm_eq_abs,
    ascPochhammer_eval_one, abs_mul, abs_inv, abs_div, abs_pow, abs_abs, abs_of_pos hm_pos]
  field_simp [hm_pos.ne']

private lemma abs_two_mul_div_one_add_sq_lt_one {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) :
    |2 * ρ / (1 + ρ ^ 2)| < 1 := by
  have hpos : 0 < 1 + ρ ^ 2 := by positivity
  rw [abs_of_nonneg (div_nonneg (by positivity) hpos.le), div_lt_one hpos]
  nlinarith [sq_pos_of_pos (sub_pos.mpr hρ1)]

private lemma abs_coord_le_one_of_mem_sphere {n : ℕ}
    (η : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1) (i : Fin n) :
    |(η : EuclideanSpace ℝ (Fin n)) i| ≤ 1 := by
  calc
    |(η : EuclideanSpace ℝ (Fin n)) i| = ‖(η : EuclideanSpace ℝ (Fin n)) i‖ :=
      (Real.norm_eq_abs _).symm
    _ ≤ ‖(η : EuclideanSpace ℝ (Fin n))‖ := PiLp.norm_apply_le _ i
    _ = 1 := norm_eq_of_mem_sphere η

/-! ### Part 1: Subsection 3.1 (`p = ∞`) -/

private lemma khavinsonIntegral_top_eq_coord0_integral {n : ℕ} (hn : 2 ≤ n)
    (x : EuclideanSpace ℝ (Fin n)) {l : EuclideanSpace ℝ (Fin n)} (hl : l ∈ Metric.sphere 0 1) :
    khavinsonIntegral n ⊤ x l =
      (TauCeti.roundSphereVolume (n - 2) / TauCeti.roundSphereVolume (n - 1)) *
        (2 / ((n : ℝ) - 1)) := by
  have : NeZero n := ⟨by omega⟩
  have h0_eq : (⟨0, by omega⟩ : Fin n) = 0 := Fin.ext rfl
  have hshift : khavinsonIntegral n ⊤ x l =
      khavinsonIntegral n ⊤ 0 (planarAngleDir hn 0) := by
    calc
      khavinsonIntegral n ⊤ x l = khavinsonIntegral n ⊤ 0 l := by
        rw [khavinsonIntegral_top, khavinsonIntegral_top]
      _ = khavinsonIntegral n ⊤ (‖(0 : EuclideanSpace ℝ (Fin n))‖ •
            EuclideanSpace.single ⟨0, by omega⟩ 1) (planarAngleDir hn 0) :=
        khavinsonIntegral_eq_axis hn ⊤ 0 hl ⟨le_rfl, Real.pi_pos.le⟩ (by simp)
      _ = khavinsonIntegral n ⊤ 0 (planarAngleDir hn 0) := by simp
  rw [hshift, khavinsonIntegral_top]
  have hinner : ∀ η : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
      |inner ℝ (η : EuclideanSpace ℝ (Fin n)) (planarAngleDir hn 0)| =
        |(η : EuclideanSpace ℝ (Fin n)) 0| := fun η ↦ by
    rw [planarAngleDir_zero, EuclideanSpace.inner_single_right, h0_eq]
    simp
  simp_rw [hinner]
  rw [MeasureTheory.integral_uniformSphereMeasure_coord0_of_continuousOn hn
    (f := fun t : ℝ ↦ |t|) continuous_abs.continuousOn]
  congr 1
  have hn' : (2 : ℝ) ≤ (n : ℝ) := Nat.ofNat_le_cast.mpr hn
  have hint :
      (∫ t in (-1 : ℝ)..1, (1 - t ^ 2) ^ (((n : ℝ) - 3) / 2) * |t|) =
        ∫ t in (-1 : ℝ)..1, |t| ^ (1 : ℝ) * (1 - t ^ 2) ^ (((n : ℝ) - 3) / 2) :=
    intervalIntegral.integral_congr fun t _ ↦ by rw [Real.rpow_one, mul_comm]
  rw [hint, Real.integral_abs_rpow_mul_one_sub_sq_rpow (by norm_num) (by linarith),
    show ((1 : ℝ) + 1) / 2 = 1 by norm_num,
    show ((n : ℝ) - 3) / 2 + 1 = ((n : ℝ) - 1) / 2 by ring,
    ProbabilityTheory.beta_one_left (by linarith)]
  field_simp [(show (n : ℝ) - 1 ≠ 0 by linarith)]

/-- Subsection 3.1 (equation line 558): for $n \ge 2$, $x \in \mathbb{R}^n$, and
$\ell \in \mathbb{S}^{n-1}$,
$$\mathcal{K}_\infty(x; \ell) = \frac{2}{n} \frac{V(\mathbb{B}^{n-1})}{V(\mathbb{B}^n)}.$$ -/
theorem khavinsonIntegral_top_eq_vol {n : ℕ} (hn : 2 ≤ n) (x : EuclideanSpace ℝ (Fin n))
    {l : EuclideanSpace ℝ (Fin n)} (hl : l ∈ Metric.sphere 0 1) :
    khavinsonIntegral n ⊤ x l =
      (2 / (n : ℝ)) *
        (MeasureTheory.volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin (n - 1))) 1) /
          MeasureTheory.volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1)) := by
  have hn' : (2 : ℝ) ≤ (n : ℝ) := Nat.ofNat_le_cast.mpr hn
  rw [khavinsonIntegral_top_eq_coord0_integral hn x hl,
    MeasureTheory.roundSphereVolume_sub_two_div_sub_one hn]
  have hn0 : (n : ℝ) ≠ 0 := by linarith
  have hn1 : (n : ℝ) - 1 ≠ 0 := by linarith
  field_simp [hn0, hn1]

/-- Subsection 3.1 (Gamma form): for $n \ge 2$, $x \in \mathbb{R}^n$, and
$\ell \in \mathbb{S}^{n-1}$,
$$\mathcal{K}_\infty(x; \ell) =
  \frac{\Gamma(n / 2)}{\sqrt{\pi}\,\Gamma((n + 1) / 2)}.$$ -/
theorem khavinsonIntegral_top_eq_gamma {n : ℕ} (hn : 2 ≤ n) (x : EuclideanSpace ℝ (Fin n))
    {l : EuclideanSpace ℝ (Fin n)} (hl : l ∈ Metric.sphere 0 1) :
    khavinsonIntegral n ⊤ x l =
      Real.Gamma ((n : ℝ) / 2) / (Real.sqrt Real.pi * Real.Gamma (((n : ℝ) + 1) / 2)) := by
  have hn' : (2 : ℝ) ≤ (n : ℝ) := Nat.ofNat_le_cast.mpr hn
  have hhalf_pos : 0 < ((n : ℝ) - 1) / 2 := by linarith
  rw [khavinsonIntegral_top_eq_coord0_integral hn x hl,
    MeasureTheory.roundSphereVolume_sub_two_div_sub_one_eq_gamma hn,
    show ((n : ℝ) + 1) / 2 = ((n : ℝ) - 1) / 2 + 1 by ring,
    Real.Gamma_add_one hhalf_pos.ne']
  have hG : Real.Gamma (((n : ℝ) - 1) / 2) ≠ 0 := (Real.Gamma_pos_of_pos hhalf_pos).ne'
  have hpi : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
  have hn1 : (n : ℝ) - 1 ≠ 0 := by linarith
  field_simp [hG, hpi, hn1]

/-- Specialization of $\mathcal{K}_\infty(x; \ell)$ to dimension $n = 2$:
$\mathcal{K}_\infty(x; \ell) = 2 / \pi$. -/
theorem khavinsonIntegral_top_dim_two (x : EuclideanSpace ℝ (Fin 2))
    {l : EuclideanSpace ℝ (Fin 2)} (hl : l ∈ Metric.sphere 0 1) :
    khavinsonIntegral 2 ⊤ x l = 2 / Real.pi := by
  rw [khavinsonIntegral_top_eq_gamma (by omega) x hl]
  norm_num only [Nat.cast_ofNat]
  rw [Real.Gamma_one, show (3 / 2 : ℝ) = 1 / 2 + 1 by norm_num, Real.Gamma_add_one (by norm_num),
    Real.Gamma_one_half_eq]
  have hsq : Real.sqrt Real.pi * Real.sqrt Real.pi = Real.pi := Real.mul_self_sqrt Real.pi_pos.le
  field_simp [(Real.sqrt_pos.mpr Real.pi_pos).ne', Real.pi_ne_zero]
  linarith

/-- Specialization of $\mathcal{K}_\infty(x; \ell)$ to dimension $n = 3$:
$\mathcal{K}_\infty(x; \ell) = 1 / 2$. -/
theorem khavinsonIntegral_top_dim_three (x : EuclideanSpace ℝ (Fin 3))
    {l : EuclideanSpace ℝ (Fin 3)} (hl : l ∈ Metric.sphere 0 1) :
    khavinsonIntegral 3 ⊤ x l = 1 / 2 := by
  rw [khavinsonIntegral_top_eq_gamma (by omega) x hl]
  norm_num only [Nat.cast_ofNat]
  rw [show (3 / 2 : ℝ) = 1 / 2 + 1 by norm_num, Real.Gamma_add_one (by norm_num),
    Real.Gamma_one_half_eq, show (2 : ℝ) = 1 + 1 by norm_num, Real.Gamma_add_one one_ne_zero,
    Real.Gamma_one]
  field_simp [(Real.sqrt_pos.mpr Real.pi_pos).ne']

/-! ### Part 2: Subsection 3.2 (`p = n`) -/

/-- Subsection 3.2 (equation line 602): for $n \ge 3$, $x \in \mathbb{R}^n$, and
$\ell \in \mathbb{S}^{n-1}$, with $q = \frac{n}{n - 1}$,
$$\mathcal{K}_n(x; \ell) =
  \frac{n - 2}{2\pi} \mathrm{B}\!\left(\frac{n}{2} - 1, \frac{q}{2} + 1\right)
    \mathrm{B}\!\left(\frac{1 + q}{2}, \frac{1}{2}\right) (1 + \|x\|^2).$$ -/
theorem khavinsonIntegral_eq_dim_beta {n : ℕ} (hn : 3 ≤ n) (x : EuclideanSpace ℝ (Fin n))
    {l : EuclideanSpace ℝ (Fin n)} (hl : l ∈ Metric.sphere 0 1) :
    khavinsonIntegral n (n : ℝ≥0∞) x l =
      (((n : ℝ) - 2) / (2 * Real.pi)) *
        ProbabilityTheory.beta ((n : ℝ) / 2 - 1) (conjugateExpReal (n : ℝ≥0∞) / 2 + 1) *
        ProbabilityTheory.beta ((1 + conjugateExpReal (n : ℝ≥0∞)) / 2) (1 / 2) *
        (1 + ‖x‖ ^ 2) := by
  have hp1 : (1 : ℝ≥0∞) < (n : ℝ≥0∞) := by exact_mod_cast (by omega : 1 < n)
  have hq_eq : conjugateExpReal (n : ℝ≥0∞) = (n : ℝ) / ((n : ℝ) - 1) :=
    (conjugateExpReal_eq_div_pred_iff (by omega) hp1).mpr rfl
  have hq_pos : 0 < conjugateExpReal (n : ℝ≥0∞) := conjugateExpReal_pos hp1
  obtain ⟨γ, hγ, hinner⟩ := exists_mem_Icc_zero_pi_inner_eq x hl
  rw [khavinsonIntegral_eq_slice_integral hn hp1 x hl hγ hinner]
  have hker : ∀ r : ℝ,
      khavinsonAngularKernel n (conjugateExpReal (n : ℝ≥0∞)) r ‖x‖ γ =
        2 * (1 + ‖x‖ ^ 2) *
          ProbabilityTheory.beta ((1 + conjugateExpReal (n : ℝ≥0∞)) / 2) (1 / 2) := fun r ↦ by
    rw [hq_eq, khavinsonAngularKernel_div_pred_eq (by omega) r ‖x‖ γ, ← hq_eq]
    have hcos := integral_cos_rpow_mul_sin_rpow_zero_pi_div_two
      (a := conjugateExpReal (n : ℝ≥0∞)) (b := 0) (by linarith) (by norm_num)
    simp only [Real.rpow_zero, mul_one, zero_add] at hcos
    rw [hcos, add_comm (conjugateExpReal (n : ℝ≥0∞)) 1]
    ring
  simp_rw [hker]
  rw [intervalIntegral.integral_mul_const]
  have hn' : (3 : ℝ) ≤ (n : ℝ) := Nat.ofNat_le_cast.mpr hn
  have hrad := integral_one_sub_sq_rpow_mul_rpow
    (a := (n : ℝ) / 2 - 1) (b := conjugateExpReal (n : ℝ≥0∞) / 2 + 1)
    (by linarith) (by linarith)
  have hexp1 : (n : ℝ) / 2 - 1 - 1 = ((n : ℝ) - 4) / 2 := by ring
  have hexp2 : 2 * (conjugateExpReal (n : ℝ≥0∞) / 2 + 1) - 1 =
      conjugateExpReal (n : ℝ≥0∞) + 1 := by ring
  rw [hexp1, hexp2] at hrad
  rw [hrad]
  ring

/-- Subsection 3.2 (equation line 603): Gamma-function form of $\mathcal{K}_n(x; \ell)$ for
$n \ge 3$, $x \in \mathbb{R}^n$, and $\ell \in \mathbb{S}^{n-1}$. -/
theorem khavinsonIntegral_eq_dim_gamma {n : ℕ} (hn : 3 ≤ n) (x : EuclideanSpace ℝ (Fin n))
    {l : EuclideanSpace ℝ (Fin n)} (hl : l ∈ Metric.sphere 0 1) :
    khavinsonIntegral n (n : ℝ≥0∞) x l =
      (((n : ℝ) - 2) / (2 * Real.sqrt Real.pi)) *
        (Real.Gamma ((n : ℝ) / 2 - 1) * Real.Gamma ((conjugateExpReal (n : ℝ≥0∞) + 1) / 2) /
          Real.Gamma (((n : ℝ) + conjugateExpReal (n : ℝ≥0∞)) / 2)) *
        (1 + ‖x‖ ^ 2) := by
  have hp1 : (1 : ℝ≥0∞) < (n : ℝ≥0∞) := by exact_mod_cast (by omega : 1 < n)
  have hq_pos : 0 < conjugateExpReal (n : ℝ≥0∞) := conjugateExpReal_pos hp1
  rw [khavinsonIntegral_eq_dim_beta hn x hl, ProbabilityTheory.beta, ProbabilityTheory.beta,
    show ((n : ℝ) / 2 - 1) + (conjugateExpReal (n : ℝ≥0∞) / 2 + 1) =
      ((n : ℝ) + conjugateExpReal (n : ℝ≥0∞)) / 2 by ring,
    show (1 + conjugateExpReal (n : ℝ≥0∞)) / 2 + 1 / 2 =
      conjugateExpReal (n : ℝ≥0∞) / 2 + 1 by ring,
    add_comm (1 : ℝ) (conjugateExpReal (n : ℝ≥0∞)), Real.Gamma_one_half_eq]
  have hGq : Real.Gamma (conjugateExpReal (n : ℝ≥0∞) / 2 + 1) ≠ 0 :=
    (Real.Gamma_pos_of_pos (by linarith)).ne'
  have hGn : Real.Gamma (((n : ℝ) + conjugateExpReal (n : ℝ≥0∞)) / 2) ≠ 0 :=
    (Real.Gamma_pos_of_pos (by positivity)).ne'
  field_simp [hGq, hGn, (Real.sqrt_pos.mpr Real.pi_pos).ne', Real.pi_ne_zero]
  rw [Real.sq_sqrt Real.pi_pos.le]
  ring

/-! ### Part 3: Subsection 3.3 (`1 < p < n`, radial `${}_3F_2$` evaluation) -/

/-- Subsection 3.3 (equations lines 695–696) in axis-aligned form: for $n \ge 2$,
$p \in (1, \infty]$, and $x \in \mathbb{B}^n$,
$$\mathcal{K}_p(\|x\| e_0; \ell_0) =
  (1 + \|x\|^2)^{(n - 1)(q - 1)}
  \frac{\Gamma(\frac{q + 1}{2}) \Gamma(\frac{n}{2})}{\Gamma(\frac{q + n}{2}) \sqrt{\pi}}\,
  {}_3F_2\!\left(\frac{(n-1)(1-q)}{2}, \frac{(n-1)(1-q)+1}{2}, \frac{q+1}{2};
    \frac{1}{2}, \frac{q+n}{2}; \frac{4\|x\|^2}{(1+\|x\|^2)^2}\right).$$ -/
theorem khavinsonIntegral_axis_zero_eq_hypergeometric_3F2 {n : ℕ} (hn : 2 ≤ n)
    {p : ℝ≥0∞} (hp : 1 < p) {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ Metric.ball 0 1) :
    khavinsonIntegral n p (‖x‖ • EuclideanSpace.single ⟨0, by omega⟩ 1) (planarAngleDir hn 0) =
      (1 + ‖x‖ ^ 2) ^ (((n : ℝ) - 1) * (conjugateExpReal p - 1)) *
        (Real.Gamma ((conjugateExpReal p + 1) / 2) * Real.Gamma ((n : ℝ) / 2) /
          (Real.Gamma ((conjugateExpReal p + (n : ℝ)) / 2) * Real.sqrt Real.pi)) *
        Hypergeometric.generalized
          ![((n : ℝ) - 1) * (1 - conjugateExpReal p) / 2,
            (((n : ℝ) - 1) * (1 - conjugateExpReal p) + 1) / 2,
            (conjugateExpReal p + 1) / 2]
          ![1 / 2, (conjugateExpReal p + (n : ℝ)) / 2]
          (4 * ‖x‖ ^ 2 / (1 + ‖x‖ ^ 2) ^ 2) := by
  have : NeZero n := ⟨by omega⟩
  have h0_eq : (⟨0, by omega⟩ : Fin n) = 0 := Fin.ext rfl
  let q : ℝ := conjugateExpReal p
  let α : ℝ := ((n : ℝ) - 1) * (1 - q)
  let u : ℝ := 2 * ‖x‖ / (1 + ‖x‖ ^ 2)
  have hq1 : 1 ≤ q := one_le_conjugateExpReal hp
  have hx_lt : ‖x‖ < 1 := mem_ball_zero_iff.mp hx
  have h1x_pos : 0 < 1 + ‖x‖ ^ 2 := by positivity
  have hu_lt : |u| < 1 := abs_two_mul_div_one_add_sq_lt_one (norm_nonneg x) hx_lt
  have h1ut_pos : ∀ t ∈ Icc (-1 : ℝ) 1, 0 < 1 - u * t := fun t ht ↦ by
    have hut : |u * t| < 1 := by
      rw [abs_mul]
      exact (mul_le_of_le_one_right (abs_nonneg u) (abs_le.mpr ht)).trans_lt hu_lt
    linarith [(abs_lt.mp hut).2]
  have hint_eq : ∀ η : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
      ‖(η : EuclideanSpace ℝ (Fin n)) - ‖x‖ • EuclideanSpace.single ⟨0, by omega⟩ 1‖ ^
          (2 * ((n : ℝ) - 1) * (q - 1)) *
        |inner ℝ (η : EuclideanSpace ℝ (Fin n)) (planarAngleDir hn 0)| ^ q =
      (1 + ‖x‖ ^ 2) ^ (-α) *
        ((1 - u * (η : EuclideanSpace ℝ (Fin n)) 0) ^ (-α) *
          |(η : EuclideanSpace ℝ (Fin n)) 0| ^ q) := fun η ↦ by
    have he0 : ‖EuclideanSpace.single (⟨0, by omega⟩ : Fin n) (1 : ℝ)‖ = 1 :=
      (EuclideanSpace.orthonormal_single (𝕜 := ℝ) (ι := Fin n)).1 ⟨0, by omega⟩
    have hnorm_sq :
        ‖(η : EuclideanSpace ℝ (Fin n)) - ‖x‖ • EuclideanSpace.single ⟨0, by omega⟩ 1‖ ^ 2 =
          (1 + ‖x‖ ^ 2) * (1 - u * (η : EuclideanSpace ℝ (Fin n)) 0) := by
      rw [norm_sub_sq_real, norm_eq_of_mem_sphere η, norm_smul, Real.norm_of_nonneg (norm_nonneg x),
        he0, mul_one, inner_smul_right, EuclideanSpace.inner_single_right, h0_eq]
      simp only [one_mul, starRingEnd_apply, star_trivial]
      dsimp [u]
      field_simp [h1x_pos.ne']
      ring
    have hη0_Icc : (η : EuclideanSpace ℝ (Fin n)) 0 ∈ Icc (-1 : ℝ) 1 :=
      abs_le.mp (abs_coord_le_one_of_mem_sphere η 0)
    have hinner0 :
        inner ℝ (η : EuclideanSpace ℝ (Fin n)) (planarAngleDir hn 0) =
          (η : EuclideanSpace ℝ (Fin n)) 0 := by
      rw [planarAngleDir_zero, EuclideanSpace.inner_single_right, h0_eq]
      simp
    rw [show 2 * ((n : ℝ) - 1) * (q - 1) = (2 : ℝ) * (-α) by dsimp [α]; ring,
      Real.rpow_mul (norm_nonneg _), Real.rpow_two, hnorm_sq,
      Real.mul_rpow h1x_pos.le (h1ut_pos _ hη0_Icc).le, hinner0, mul_assoc]
  rw [khavinsonIntegral_def]
  change (∫ η : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
      ‖(η : EuclideanSpace ℝ (Fin n)) - ‖x‖ • EuclideanSpace.single ⟨0, by omega⟩ 1‖ ^
          (2 * ((n : ℝ) - 1) * (q - 1)) *
        |inner ℝ (η : EuclideanSpace ℝ (Fin n)) (planarAngleDir hn 0)| ^ q
      ∂TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin n))) = _
  rw [integral_congr_ae (ae_of_all _ hint_eq), integral_const_mul]
  have hf_cont : ContinuousOn (fun t : ℝ ↦ (1 - u * t) ^ (-α) * |t| ^ q) (Icc (-1 : ℝ) 1) :=
    ((continuousOn_const.sub (continuousOn_const.mul continuousOn_id)).rpow_const fun t ht ↦
      Or.inl (h1ut_pos t ht).ne').mul
      (continuousOn_id.abs.rpow_const fun _ _ ↦ Or.inr (by linarith))
  rw [MeasureTheory.integral_uniformSphereMeasure_coord0_of_continuousOn hn hf_cont]
  have hn' : (2 : ℝ) ≤ (n : ℝ) := Nat.ofNat_le_cast.mpr hn
  have hreord :
      (∫ t in (-1 : ℝ)..1, (1 - t ^ 2) ^ (((n : ℝ) - 3) / 2) * ((1 - u * t) ^ (-α) * |t| ^ q)) =
        ∫ t in (-1 : ℝ)..1, (1 - u * t) ^ (-α) * |t| ^ q * (1 - t ^ 2) ^ (((n : ℝ) - 3) / 2) :=
    intervalIntegral.integral_congr fun _ _ ↦ by ring
  rw [hreord, Real.integral_one_sub_mul_rpow_neg_abs_rpow_mul_one_sub_sq_rpow α
    (by linarith) (by linarith) hu_lt,
    MeasureTheory.roundSphereVolume_sub_two_div_sub_one_eq_gamma hn,
    ProbabilityTheory.beta,
    show ((n : ℝ) - 3) / 2 + 1 = ((n : ℝ) - 1) / 2 by ring,
    show (q + 1) / 2 + ((n : ℝ) - 1) / 2 = (q + (n : ℝ)) / 2 by ring,
    show (q + 3) / 2 + ((n : ℝ) - 3) / 2 = (q + (n : ℝ)) / 2 by ring]
  have hu_sq : u ^ 2 = 4 * ‖x‖ ^ 2 / (1 + ‖x‖ ^ 2) ^ 2 := by dsimp [u]; rw [div_pow]; ring
  have hneg_α : -α = ((n : ℝ) - 1) * (q - 1) := by dsimp [α]; ring
  rw [hu_sq, hneg_α]
  have hGnm1 : Real.Gamma (((n : ℝ) - 1) / 2) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
  have hGqn : Real.Gamma ((conjugateExpReal p + (n : ℝ)) / 2) ≠ 0 :=
    (Real.Gamma_pos_of_pos (by linarith)).ne'
  have hpi : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
  dsimp only [α, q]
  field_simp [hGnm1, hGqn, hpi]

/-- Subsection 3.3 (equations lines 695–696): radial-direction ${}_3F_2$ evaluation of
$\mathcal{K}_p(x; n_x)$ for $n \ge 2$, $p \in (1, \infty]$, and
$x \in \mathbb{B}^n \setminus \{0\}$. -/
theorem khavinsonIntegral_radial_eq_hypergeometric_3F2 {n : ℕ} (hn : 2 ≤ n)
    {p : ℝ≥0∞} (hp : 1 < p) {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ Metric.ball 0 1)
    (hx0 : x ≠ 0) :
    khavinsonIntegral n p x (radialUnitVec x) =
      (1 + ‖x‖ ^ 2) ^ (((n : ℝ) - 1) * (conjugateExpReal p - 1)) *
        (Real.Gamma ((conjugateExpReal p + 1) / 2) * Real.Gamma ((n : ℝ) / 2) /
          (Real.Gamma ((conjugateExpReal p + (n : ℝ)) / 2) * Real.sqrt Real.pi)) *
        Hypergeometric.generalized
          ![((n : ℝ) - 1) * (1 - conjugateExpReal p) / 2,
            (((n : ℝ) - 1) * (1 - conjugateExpReal p) + 1) / 2,
            (conjugateExpReal p + 1) / 2]
          ![1 / 2, (conjugateExpReal p + (n : ℝ)) / 2]
          (4 * ‖x‖ ^ 2 / (1 + ‖x‖ ^ 2) ^ 2) := by
  rw [khavinsonIntegral_radial_eq_axis_zero hn p hx0,
    khavinsonIntegral_axis_zero_eq_hypergeometric_3F2 hn hp hx]

/-! ### Part 4: Subsection 3.4 (Lemma 6, Remark 3.1, `${}_2F_1$` & Kummer, and Errata) -/

/-- Lemma 6(1) (`main.tex` line 711): for every $n \ge 2$, $k \in \mathbb{N}$, and
$q \in \mathbb{R}$,
$$\int_{\mathbb{S}^{n-1}} \eta_0^{2k + 1} |\eta_1|^q \, d\sigma(\eta) = 0.$$ -/
theorem integral_sphere_coord0_odd_mul_abs_coord1_rpow {n : ℕ} (hn : 2 ≤ n) (k : ℕ) (q : ℝ) :
    ∫ η : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
        ((η : EuclideanSpace ℝ (Fin n)) ⟨0, by omega⟩) ^ (2 * k + 1) *
          |(η : EuclideanSpace ℝ (Fin n)) ⟨1, by omega⟩| ^ q
        ∂TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin n)) = 0 := by
  let E := EuclideanSpace ℝ (Fin n)
  let i₀ : Fin n := ⟨0, by omega⟩
  let i₁ : Fin n := ⟨1, by omega⟩
  have hi01 : i₁ ≠ i₀ := by simp [i₀, i₁, Fin.ext_iff]
  let R : E ≃ₗᵢ[ℝ] E :=
    { toFun := fun v ↦ WithLp.toLp 2 (fun i ↦ if i = i₀ then -(v i) else v i)
      invFun := fun v ↦ WithLp.toLp 2 (fun i ↦ if i = i₀ then -(v i) else v i)
      map_add' := fun u v ↦ by
        ext i
        change (if i = i₀ then -(u i + v i) else u i + v i) =
          (if i = i₀ then -(u i) else u i) + (if i = i₀ then -(v i) else v i)
        by_cases h : i = i₀
        · simp [h]; ring
        · simp [h]
      map_smul' := fun c v ↦ by
        ext i
        change (if i = i₀ then -(c * v i) else c * v i) =
          c * (if i = i₀ then -(v i) else v i)
        by_cases h : i = i₀ <;> simp [h]
      left_inv := fun v ↦ by
        ext i
        change (if i = i₀ then -(if i = i₀ then -(v i) else v i)
          else if i = i₀ then -(v i) else v i) = v i
        by_cases h : i = i₀ <;> simp [h]
      right_inv := fun v ↦ by
        ext i
        change (if i = i₀ then -(if i = i₀ then -(v i) else v i)
          else if i = i₀ then -(v i) else v i) = v i
        by_cases h : i = i₀ <;> simp [h]
      norm_map' := fun v ↦ by
        rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _),
          EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        change ‖if i = i₀ then -(v i) else v i‖ ^ 2 = ‖v i‖ ^ 2
        by_cases h : i = i₀ <;> simp [h] }
  let ψ : Metric.sphere (0 : E) 1 → Metric.sphere (0 : E) 1 :=
    Subtype.map R fun _ hη ↦ by simpa using hη
  let g : Metric.sphere (0 : E) 1 → ℝ := fun η ↦
    ((η : E) i₀) ^ (2 * k + 1) * |(η : E) i₁| ^ q
  have hg_meas : Measurable g :=
    (((PiLp.continuous_apply 2 _ i₀).comp continuous_subtype_val).pow _).measurable.mul
      ((((PiLp.continuous_apply 2 _ i₁).comp continuous_subtype_val).abs).measurable.pow_const _)
  have hsym : (∫ η, g η ∂TauCeti.Probability.uniformSphereMeasure E) =
      -(∫ η, g η ∂TauCeti.Probability.uniformSphereMeasure E) := by
    calc
      (∫ η, g η ∂TauCeti.Probability.uniformSphereMeasure E)
        = ∫ η, g (ψ η) ∂TauCeti.Probability.uniformSphereMeasure E := by
          conv_lhs =>
            rw [← R.map_uniformSphereMeasure,
              integral_map (R.continuous.measurable.subtype_map _).aemeasurable
                hg_meas.aestronglyMeasurable]
      _ = ∫ η, -(g η) ∂TauCeti.Probability.uniformSphereMeasure E := by
          refine integral_congr_ae (ae_of_all _ fun η ↦ ?_)
          dsimp [g, ψ]
          rw [Subtype.map_coe]
          have h0 : R (η : E) i₀ = -((η : E) i₀) := by simp [R]
          have h1 : R (η : E) i₁ = (η : E) i₁ := by simp [R, hi01]
          rw [h0, h1, Odd.neg_pow ⟨k, rfl⟩, neg_mul]
      _ = -(∫ η, g η ∂TauCeti.Probability.uniformSphereMeasure E) := integral_neg _
  linarith

/-- Lemma 6(2) repaired (Beta form, `main.tex` line 712): for $n \ge 3$, $k \in \mathbb{N}$, and
$q \ge 0$,
$$\int_{\mathbb{S}^{n-1}} \eta_0^{2k} |\eta_1|^q \, d\sigma(\eta) =
  \frac{n - 2}{2\pi}\, \mathrm{B}\!\left(\frac{n}{2} - 1, k + \frac{q}{2} + 1\right)
    \mathrm{B}\!\left(k + \frac{1}{2}, \frac{q + 1}{2}\right).$$ -/
theorem integral_sphere_coord0_even_mul_abs_coord1_rpow_beta {n : ℕ} (hn : 3 ≤ n) (k : ℕ)
    {q : ℝ} (hq : 0 ≤ q) :
    ∫ η : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
        ((η : EuclideanSpace ℝ (Fin n)) ⟨0, by omega⟩) ^ (2 * k) *
          |(η : EuclideanSpace ℝ (Fin n)) ⟨1, by omega⟩| ^ q
        ∂TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin n)) =
      (((n : ℝ) - 2) / (2 * Real.pi)) *
        ProbabilityTheory.beta ((n : ℝ) / 2 - 1) ((k : ℝ) + q / 2 + 1) *
        ProbabilityTheory.beta ((k : ℝ) + 1 / 2) ((q + 1) / 2) := by
  have : NeZero n := ⟨by omega⟩
  have h0_eq : (⟨0, by omega⟩ : Fin n) = 0 := Fin.ext rfl
  have h1_eq : (⟨1, by omega⟩ : Fin n) = 1 :=
    Fin.ext ((Fin.val_one' _).trans (Nat.mod_eq_of_lt (by omega))).symm
  let f : EuclideanSpace ℝ (Fin 2) → ℝ := fun z ↦ (z 0) ^ (2 * k) * |z 1| ^ q
  have hf_cont : Continuous f :=
    ((PiLp.continuous_apply 2 _ 0).pow _).mul
      (((PiLp.continuous_apply 2 _ 1).abs).rpow_const fun _ ↦ Or.inr hq)
  have hpol := MeasureTheory.integral_uniformSphereMeasure_coord01_polar_of_continuousOn
    hn hf_cont.continuousOn
  have hrewrite :
      (∫ η : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
          ((η : EuclideanSpace ℝ (Fin n)) ⟨0, by omega⟩) ^ (2 * k) *
            |(η : EuclideanSpace ℝ (Fin n)) ⟨1, by omega⟩| ^ q
          ∂TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin n))) =
        ∫ η : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
          f (WithLp.toLp 2 ![(η : EuclideanSpace ℝ (Fin n)) 0,
            (η : EuclideanSpace ℝ (Fin n)) 1])
          ∂TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin n)) := by
    refine integral_congr_ae (ae_of_all _ fun η ↦ ?_)
    dsimp [f]
    rw [h0_eq, h1_eq]
  rw [hrewrite, hpol]
  have hrad_inner :
      (∫ r in (0 : ℝ)..1, (1 - r ^ 2) ^ (((n : ℝ) - 4) / 2) * r *
          ∫ θ in (-Real.pi)..Real.pi, f (WithLp.toLp 2 ![r * Real.cos θ, r * Real.sin θ])) =
        (∫ r in (0 : ℝ)..1,
          (1 - r ^ 2) ^ (((n : ℝ) - 4) / 2) * r ^ (2 * ((k : ℝ) + q / 2 + 1) - 1)) *
        (2 * ProbabilityTheory.beta ((k : ℝ) + 1 / 2) ((q + 1) / 2)) := by
    rw [← intervalIntegral.integral_mul_const]
    refine intervalIntegral.integral_congr fun r hr ↦ ?_
    rw [uIcc_of_le zero_le_one] at hr
    have hr0 : 0 ≤ r := hr.1
    have hθ :
        (∫ θ in (-Real.pi)..Real.pi, f (WithLp.toLp 2 ![r * Real.cos θ, r * Real.sin θ])) =
          (r ^ (2 * k) * r ^ q) *
            (2 * ProbabilityTheory.beta ((k : ℝ) + 1 / 2) ((q + 1) / 2)) := by
      rw [← integral_cos_even_mul_abs_sin_rpow_neg_pi_pi k hq,
        ← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun θ _ ↦ ?_
      dsimp [f]
      rw [mul_pow, abs_mul, abs_of_nonneg hr0, Real.mul_rpow hr0 (abs_nonneg _)]
      ring
    have hrpow : r * (r ^ (2 * k) * r ^ q) = r ^ (2 * ((k : ℝ) + q / 2 + 1) - 1) := by
      rcases hr0.eq_or_lt with rfl | hr_pos
      · rw [zero_mul, Real.zero_rpow (by linarith [Nat.cast_nonneg (α := ℝ) k])]
      · rw [← Real.rpow_natCast r (2 * k), ← Real.rpow_add hr_pos,
          show r * r ^ (((2 * k : ℕ) : ℝ) + q) = r ^ (1 : ℝ) * r ^ (((2 * k : ℕ) : ℝ) + q) by
            rw [Real.rpow_one],
          ← Real.rpow_add hr_pos]
        congr 1; push_cast; ring
    rw [hθ]
    calc
      (1 - r ^ 2) ^ (((n : ℝ) - 4) / 2) * r *
          ((r ^ (2 * k) * r ^ q) * (2 * ProbabilityTheory.beta ((k : ℝ) + 1 / 2) ((q + 1) / 2)))
        = (1 - r ^ 2) ^ (((n : ℝ) - 4) / 2) * (r * (r ^ (2 * k) * r ^ q)) *
            (2 * ProbabilityTheory.beta ((k : ℝ) + 1 / 2) ((q + 1) / 2)) := by ring
      _ = _ := by rw [hrpow]
  have hn' : (3 : ℝ) ≤ (n : ℝ) := Nat.ofNat_le_cast.mpr hn
  have hrad := integral_one_sub_sq_rpow_mul_rpow
    (a := (n : ℝ) / 2 - 1) (b := (k : ℝ) + q / 2 + 1) (by linarith) (by positivity)
  rw [show (n : ℝ) / 2 - 1 - 1 = ((n : ℝ) - 4) / 2 by ring] at hrad
  rw [hrad_inner, hrad]
  ring

/-- Lemma 6(2) repaired (Gamma form, `main.tex` line 724): for $n \ge 3$, $k \in \mathbb{N}$, and
$q \ge 0$,
$$\int_{\mathbb{S}^{n-1}} \eta_0^{2k} |\eta_1|^q \, d\sigma(\eta) =
  \frac{n - 2}{2\pi}\, \Gamma\!\left(\frac{n - 2}{2}\right) \Gamma\!\left(\frac{q + 1}{2}\right)
    \frac{\Gamma(k + \frac{1}{2})}{\Gamma(k + \frac{q + n}{2})}.$$ -/
theorem integral_sphere_coord0_even_mul_abs_coord1_rpow_gamma {n : ℕ} (hn : 3 ≤ n) (k : ℕ)
    {q : ℝ} (hq : 0 ≤ q) :
    ∫ η : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
        ((η : EuclideanSpace ℝ (Fin n)) ⟨0, by omega⟩) ^ (2 * k) *
          |(η : EuclideanSpace ℝ (Fin n)) ⟨1, by omega⟩| ^ q
        ∂TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin n)) =
      (((n : ℝ) - 2) / (2 * Real.pi)) * Real.Gamma (((n : ℝ) - 2) / 2) *
        Real.Gamma ((q + 1) / 2) *
        (Real.Gamma ((k : ℝ) + 1 / 2) / Real.Gamma ((k : ℝ) + (q + (n : ℝ)) / 2)) := by
  rw [integral_sphere_coord0_even_mul_abs_coord1_rpow_beta hn k hq,
    ProbabilityTheory.beta, ProbabilityTheory.beta,
    show (n : ℝ) / 2 - 1 = ((n : ℝ) - 2) / 2 by ring,
    show ((n : ℝ) - 2) / 2 + ((k : ℝ) + q / 2 + 1) = (k : ℝ) + (q + (n : ℝ)) / 2 by ring,
    show ((k : ℝ) + 1 / 2) + (q + 1) / 2 = (k : ℝ) + q / 2 + 1 by ring]
  have hGkq : Real.Gamma ((k : ℝ) + q / 2 + 1) ≠ 0 := (Real.Gamma_pos_of_pos (by positivity)).ne'
  have hGkn : Real.Gamma ((k : ℝ) + (q + (n : ℝ)) / 2) ≠ 0 :=
    (Real.Gamma_pos_of_pos (by
      have hn' : (3 : ℝ) ≤ (n : ℝ) := Nat.ofNat_le_cast.mpr hn; positivity)).ne'
  field_simp [hGkq, hGkn, Real.pi_ne_zero]

/-- Remark 3.1 repaired (`main.tex` line 730): on the unit circle $\mathbb{S}^1$ with normalized
probability measure $\sigma$, for every $k \in \mathbb{N}$ and $q \ge 0$,
$$\int_{\mathbb{S}^1} \eta_0^{2k} |\eta_1|^q \, d\sigma(\eta) =
  \frac{1}{\pi}\, \mathrm{B}\!\left(k + \frac{1}{2}, \frac{q + 1}{2}\right).$$ -/
theorem integral_circle_coord0_even_mul_abs_coord1_rpow (k : ℕ) {q : ℝ} (hq : 0 ≤ q) :
    ∫ η : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1,
        ((η : EuclideanSpace ℝ (Fin 2)) 0) ^ (2 * k) *
          |(η : EuclideanSpace ℝ (Fin 2)) 1| ^ q
        ∂TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin 2)) =
      (1 / Real.pi) * ProbabilityTheory.beta ((k : ℝ) + 1 / 2) ((q + 1) / 2) := by
  let f : ℝ → ℝ := fun t ↦ t ^ (2 * k) * (1 - t ^ 2) ^ (q / 2)
  have hf_cont : ContinuousOn f (Icc (-1 : ℝ) 1) :=
    ((continuousOn_id.pow _).mul
      ((continuousOn_const.sub (continuousOn_id.pow 2)).rpow_const fun _ _ ↦
        Or.inr (by linarith)))
  have hint_eq : ∀ η : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1,
      ((η : EuclideanSpace ℝ (Fin 2)) 0) ^ (2 * k) * |(η : EuclideanSpace ℝ (Fin 2)) 1| ^ q =
        f ((η : EuclideanSpace ℝ (Fin 2)) 0) := fun η ↦ by
    have hnorm := congrArg (· ^ 2) (norm_eq_of_mem_sphere η)
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, one_pow] at hnorm
    have hnorm' : ‖(η : EuclideanSpace ℝ (Fin 2)) 0‖ ^ 2 +
        ‖(η : EuclideanSpace ℝ (Fin 2)) 1‖ ^ 2 = 1 := hnorm
    rw [Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs] at hnorm'
    have h1 : |(η : EuclideanSpace ℝ (Fin 2)) 1| ^ 2 =
        1 - ((η : EuclideanSpace ℝ (Fin 2)) 0) ^ 2 := by
      rw [sq_abs]; linarith
    have habs : |(η : EuclideanSpace ℝ (Fin 2)) 1| ^ q =
        (1 - ((η : EuclideanSpace ℝ (Fin 2)) 0) ^ 2) ^ (q / 2) := by
      rw [← h1, ← Real.rpow_natCast |(η : EuclideanSpace ℝ (Fin 2)) 1| 2,
        ← Real.rpow_mul (abs_nonneg _), show ((2 : ℕ) : ℝ) * (q / 2) = q by push_cast; ring]
    dsimp [f]
    rw [habs]
  rw [integral_congr_ae (ae_of_all _ hint_eq),
    MeasureTheory.integral_uniformSphereMeasure_coord0_of_continuousOn (n := 2) le_rfl hf_cont]
  simp only [Nat.sub_self, Nat.reduceSub, MeasureTheory.roundSphereVolume_zero_div_one,
    Nat.cast_ofNat]
  congr 1
  have h1 : (∫ t in (-1 : ℝ)..1, (1 - t ^ 2) ^ (((2 : ℝ) - 3) / 2) * f t) =
      ∫ t in (-1 : ℝ)..1, |t| ^ ((2 * k : ℕ) : ℝ) * (1 - t ^ 2) ^ ((q - 1) / 2) := by
    rw [intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1),
      intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1),
      MeasureTheory.integral_Ioc_eq_integral_Ioo, MeasureTheory.integral_Ioc_eq_integral_Ioo]
    refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioo fun t ht ↦ ?_
    have h1mt2 : 0 < 1 - t ^ 2 := by nlinarith [ht.1, ht.2]
    dsimp [f]
    rw [show |t| ^ ((2 * k : ℕ) : ℝ) = t ^ (2 * k) by
        rw [Real.rpow_natCast, pow_mul, sq_abs, ← pow_mul],
      mul_left_comm, ← Real.rpow_add h1mt2]
    congr 2; ring
  rw [h1, Real.integral_abs_rpow_mul_one_sub_sq_rpow
    (by linarith [Nat.cast_nonneg (α := ℝ) (2 * k)]) (by linarith)]
  congr 1 <;> [push_cast; skip] <;> ring

/-- Subsection 3.4 repaired (`main.tex` line 755): tangential-direction ${}_2F_1$ formula in the
variable $u^2 = 4 \|x\|^2 / (1 + \|x\|^2)^2$. For $n \ge 3$, $p \in (1, \infty]$,
$x \in \mathbb{B}^n$, and $t \in \mathbb{S}^{n-1}$ orthogonal to $x$, with
$q = \mathrm{conjugateExpReal}\, p$ and $\alpha = (n - 1)(1 - q)$,
$$\mathcal{K}_p(x; t) =
  \frac{n - 2}{2\sqrt{\pi}} \frac{\Gamma(\frac{n-2}{2})\Gamma(\frac{q+1}{2})}{\Gamma(\frac{q+n}{2})}
  (1 + \|x\|^2)^{-\alpha}\,
  {}_2F_1\!\left(\frac{\alpha}{2}, \frac{\alpha + 1}{2}; \frac{q + n}{2};
    \frac{4\|x\|^2}{(1 + \|x\|^2)^2}\right).$$ -/
theorem khavinsonIntegral_tangential_eq_hypergeometric_2F1_u {n : ℕ} (hn : 3 ≤ n)
    {p : ℝ≥0∞} (hp : 1 < p) {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ Metric.ball 0 1)
    {t : EuclideanSpace ℝ (Fin n)} (ht : t ∈ Metric.sphere 0 1) (horth : inner ℝ t x = 0) :
    khavinsonIntegral n p x t =
      (((n : ℝ) - 2) / (2 * Real.sqrt Real.pi)) *
        (Real.Gamma (((n : ℝ) - 2) / 2) * Real.Gamma ((conjugateExpReal p + 1) / 2) /
          Real.Gamma ((conjugateExpReal p + (n : ℝ)) / 2)) *
        (1 + ‖x‖ ^ 2) ^ (-(((n : ℝ) - 1) * (1 - conjugateExpReal p))) *
        ordinaryHypergeometric
          ((((n : ℝ) - 1) * (1 - conjugateExpReal p)) / 2)
          (((((n : ℝ) - 1) * (1 - conjugateExpReal p)) + 1) / 2)
          ((conjugateExpReal p + (n : ℝ)) / 2)
          (4 * ‖x‖ ^ 2 / (1 + ‖x‖ ^ 2) ^ 2) := by
  let E := EuclideanSpace ℝ (Fin n)
  let μ := TauCeti.Probability.uniformSphereMeasure E
  let i₀ : Fin n := ⟨0, by omega⟩
  let i₁ : Fin n := ⟨1, by omega⟩
  let q : ℝ := conjugateExpReal p
  let α : ℝ := ((n : ℝ) - 1) * (1 - q)
  let u : ℝ := 2 * ‖x‖ / (1 + ‖x‖ ^ 2)
  have hq1 : 1 ≤ q := one_le_conjugateExpReal hp
  have hq0 : 0 ≤ q := by linarith
  have hx_lt : ‖x‖ < 1 := mem_ball_zero_iff.mp hx
  have h1x_pos : 0 < 1 + ‖x‖ ^ 2 := by positivity
  have hu_lt : |u| < 1 := abs_two_mul_div_one_add_sq_lt_one (norm_nonneg x) hx_lt
  have hn' : (3 : ℝ) ≤ (n : ℝ) := Nat.ofNat_le_cast.mpr hn
  have hqn_pos : 0 < (q + (n : ℝ)) / 2 := by linarith
  have hu_η_lt : ∀ η : Metric.sphere (0 : E) 1, |u * (η : E) i₀| < 1 := fun η ↦ by
    rw [abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg u)
      (abs_coord_le_one_of_mem_sphere η i₀)).trans_lt hu_lt
  rw [khavinsonIntegral_tangential_eq_axis_pi_div_two (by omega) p x ht horth,
    khavinsonIntegral_def]
  have hpull :
      (∫ η : Metric.sphere (0 : E) 1,
          ‖(η : E) - ‖x‖ • EuclideanSpace.single i₀ 1‖ ^ (2 * ((n : ℝ) - 1) * (q - 1)) *
            |inner ℝ (η : E) (planarAngleDir (by omega) (Real.pi / 2))| ^ q ∂μ) =
        (1 + ‖x‖ ^ 2) ^ (-α) *
          ∫ η : Metric.sphere (0 : E) 1,
            (1 - u * (η : E) i₀) ^ (-α) * |(η : E) i₁| ^ q ∂μ := by
    rw [← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun η ↦ ?_)
    have he0 : ‖EuclideanSpace.single i₀ (1 : ℝ)‖ = 1 :=
      (EuclideanSpace.orthonormal_single (𝕜 := ℝ) (ι := Fin n)).1 i₀
    have hnorm_sq :
        ‖(η : E) - ‖x‖ • EuclideanSpace.single i₀ 1‖ ^ 2 =
          (1 + ‖x‖ ^ 2) * (1 - u * (η : E) i₀) := by
      rw [norm_sub_sq_real, norm_eq_of_mem_sphere η, norm_smul, Real.norm_of_nonneg (norm_nonneg x),
        he0, mul_one, inner_smul_right, EuclideanSpace.inner_single_right]
      simp only [one_mul, starRingEnd_apply, star_trivial]
      dsimp [u]; field_simp [h1x_pos.ne']; ring
    have h1u_pos : 0 < 1 - u * (η : E) i₀ := by linarith [(abs_lt.mp (hu_η_lt η)).2]
    have hinner1 :
        inner ℝ (η : E) (planarAngleDir (by omega) (Real.pi / 2)) = (η : E) i₁ := by
      rw [planarAngleDir_pi_div_two, EuclideanSpace.inner_single_right]
      simp [i₁]
    dsimp only
    rw [show 2 * ((n : ℝ) - 1) * (q - 1) = (2 : ℝ) * (-α) by dsimp [α]; ring,
      Real.rpow_mul (norm_nonneg _), Real.rpow_two, hnorm_sq,
      Real.mul_rpow h1x_pos.le h1u_pos.le, hinner1, mul_assoc]
  change (∫ η : Metric.sphere (0 : E) 1,
      ‖(η : E) - ‖x‖ • EuclideanSpace.single i₀ 1‖ ^ (2 * ((n : ℝ) - 1) * (q - 1)) *
        |inner ℝ (η : E) (planarAngleDir (by omega) (Real.pi / 2))| ^ q ∂μ) = _
  rw [hpull]
  let F : ℕ → Metric.sphere (0 : E) 1 → ℝ := fun m η ↦
    ((ascPochhammer ℝ m).eval α / (m ! : ℝ) * u ^ m) * (((η : E) i₀) ^ m * |(η : E) i₁| ^ q)
  let bound : ℕ → Metric.sphere (0 : E) 1 → ℝ := fun m _ ↦
    ‖(ascPochhammer ℝ m).eval α / (m ! : ℝ) * u ^ m‖
  have hF_meas : ∀ m, AEStronglyMeasurable (F m) μ := fun m ↦
    (continuous_const.mul ((((PiLp.continuous_apply 2 _ i₀).comp continuous_subtype_val).pow m).mul
      ((((PiLp.continuous_apply 2 _ i₁).comp continuous_subtype_val).abs).rpow_const
        fun _ ↦ Or.inr hq0))).aestronglyMeasurable
  have hF_bound : ∀ m, ∀ᵐ η ∂μ, ‖F m η‖ ≤ bound m η := fun m ↦
    ae_of_all _ fun η ↦ by
      dsimp [F, bound]
      rw [abs_mul]
      have hright : |((η : E) i₀) ^ m * |(η : E) i₁| ^ q| ≤ 1 := by
        rw [abs_mul, abs_pow, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
        have h0 : |(η : E) i₀| ^ m ≤ 1 := pow_le_one₀ (abs_nonneg _)
          (abs_coord_le_one_of_mem_sphere η i₀)
        have h1 : |(η : E) i₁| ^ q ≤ 1 :=
          (Real.rpow_le_rpow (abs_nonneg _) (abs_coord_le_one_of_mem_sphere η i₁) hq0).trans_eq
            (Real.one_rpow q)
        exact (mul_le_mul h0 h1 (Real.rpow_nonneg (abs_nonneg _) _) zero_le_one).trans_eq
          (mul_one 1)
      exact mul_le_of_le_one_right (abs_nonneg _) hright
  have hbound_int : Integrable (fun η ↦ ∑' m : ℕ, bound m η) μ :=
    integrable_const (∑' m : ℕ, ‖(ascPochhammer ℝ m).eval α / (m ! : ℝ) * u ^ m‖)
  have hsum_int : HasSum (fun m : ℕ ↦ ∫ η, F m η ∂μ)
      (∫ η : Metric.sphere (0 : E) 1, (1 - u * (η : E) i₀) ^ (-α) * |(η : E) i₁| ^ q ∂μ) :=
    MeasureTheory.hasSum_integral_of_dominated_convergence bound hF_meas hF_bound
      (ae_of_all _ fun _ ↦ summable_norm_binomial α hu_lt) hbound_int
      (ae_of_all _ fun η ↦ ((hasSum_one_sub_rpow_neg α (hu_η_lt η)).mul_right _).congr_fun
        fun m ↦ by dsimp [F]; rw [mul_pow]; ring)
  have hvanish : ∀ m ∉ Set.range (fun k : ℕ ↦ 2 * k), (∫ η, F m η ∂μ) = 0 := fun m hm ↦ by
    obtain ⟨k, rfl⟩ : Odd m := Nat.not_even_iff_odd.mp fun ⟨k, hk⟩ ↦ hm ⟨k, by dsimp only; omega⟩
    dsimp [F]
    rw [integral_const_mul, integral_sphere_coord0_odd_mul_abs_coord1_rpow (by omega) k q, mul_zero]
  have heven : HasSum (fun k : ℕ ↦ ∫ η, F (2 * k) η ∂μ)
      (∫ η : Metric.sphere (0 : E) 1, (1 - u * (η : E) i₀) ^ (-α) * |(η : E) i₁| ^ q ∂μ) :=
    ((mul_right_injective₀ two_ne_zero).hasSum_iff hvanish).mpr hsum_int
  let C : ℝ := (((n : ℝ) - 2) / (2 * Real.sqrt Real.pi)) *
    (Real.Gamma (((n : ℝ) - 2) / 2) * Real.Gamma ((q + 1) / 2) / Real.Gamma ((q + (n : ℝ)) / 2))
  have hterm : ∀ k : ℕ, (∫ η, F (2 * k) η ∂μ) =
      C * (((k !⁻¹ : ℝ) * (ascPochhammer ℝ k).eval (α / 2) *
        (ascPochhammer ℝ k).eval ((α + 1) / 2) *
        ((ascPochhammer ℝ k).eval ((q + (n : ℝ)) / 2))⁻¹) • (u ^ 2) ^ k) := fun k ↦ by
    dsimp [F, C]
    rw [integral_const_mul, integral_sphere_coord0_even_mul_abs_coord1_rpow_gamma hn k hq0,
      Real.ascPochhammer_eval_two_mul_div_factorial α k,
      show (k : ℝ) + 1 / 2 = (1 / 2 : ℝ) + (k : ℝ) by ring,
      show (k : ℝ) + (q + (n : ℝ)) / 2 = (q + (n : ℝ)) / 2 + (k : ℝ) by ring,
      gamma_add_nat_eq_ascPochhammer_mul (by positivity) k, Real.Gamma_one_half_eq,
      gamma_add_nat_eq_ascPochhammer_mul hqn_pos k, ← pow_mul]
    have hhalf_ne : (ascPochhammer ℝ k).eval (1 / 2 : ℝ) ≠ 0 :=
      (ascPochhammer_pos k (1 / 2 : ℝ) (by positivity)).ne'
    have hqn_poch : (ascPochhammer ℝ k).eval ((q + (n : ℝ)) / 2) ≠ 0 :=
      (ascPochhammer_pos k ((q + (n : ℝ)) / 2) hqn_pos).ne'
    have hGqn : Real.Gamma ((q + (n : ℝ)) / 2) ≠ 0 := (Real.Gamma_pos_of_pos hqn_pos).ne'
    have hfac : (k ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr k.factorial_ne_zero
    field_simp [hhalf_ne, hqn_poch, hGqn, hfac, (Real.sqrt_pos.mpr Real.pi_pos).ne',
      Real.pi_ne_zero]
    rw [Real.sq_sqrt Real.pi_pos.le]
    ring
  have heq_int :
      (∫ η : Metric.sphere (0 : E) 1, (1 - u * (η : E) i₀) ^ (-α) * |(η : E) i₁| ^ q ∂μ) =
        C * ordinaryHypergeometric (α / 2) ((α + 1) / 2) ((q + (n : ℝ)) / 2) (u ^ 2) := by
    rw [← heven.tsum_eq]
    simp_rw [hterm, tsum_mul_left, ordinaryHypergeometric_eq_tsum]
  have hu_sq : u ^ 2 = 4 * ‖x‖ ^ 2 / (1 + ‖x‖ ^ 2) ^ 2 := by dsimp [u]; rw [div_pow]; ring
  rw [heq_int, hu_sq]
  dsimp [C, α, q]
  ring

/-- Subsection 3.4 repaired (`main.tex` lines 768–769): Kummer-transformed ${}_2F_1$ formula for
$\mathcal{K}_p(x; t)$ in the variable $\|x\|^2$. For $n \ge 3$, $p \in (1, \infty]$,
$x \in \mathbb{B}^n$, and $t \in \mathbb{S}^{n-1}$ orthogonal to $x$,
$$\mathcal{K}_p(x; t) =
  \frac{n - 2}{2\sqrt{\pi}}
    \frac{\Gamma(\frac{n-2}{2})\Gamma(\frac{q+1}{2})}{\Gamma(\frac{q+n}{2})}\,
  {}_2F_1\!\left((n - 1)(1 - q), \frac{n}{2} + q\left(\frac{1}{2} - n\right);
    \frac{q + n}{2}; \|x\|^2\right).$$ -/
theorem khavinsonIntegral_tangential_eq_hypergeometric_2F1 {n : ℕ} (hn : 3 ≤ n)
    {p : ℝ≥0∞} (hp : 1 < p) {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ Metric.ball 0 1)
    {t : EuclideanSpace ℝ (Fin n)} (ht : t ∈ Metric.sphere 0 1) (horth : inner ℝ t x = 0) :
    khavinsonIntegral n p x t =
      (((n : ℝ) - 2) / (2 * Real.sqrt Real.pi)) *
        (Real.Gamma (((n : ℝ) - 2) / 2) * Real.Gamma ((conjugateExpReal p + 1) / 2) /
          Real.Gamma ((conjugateExpReal p + (n : ℝ)) / 2)) *
        ordinaryHypergeometric
          (((n : ℝ) - 1) * (1 - conjugateExpReal p))
          ((n : ℝ) / 2 + conjugateExpReal p * (1 / 2 - (n : ℝ)))
          ((conjugateExpReal p + (n : ℝ)) / 2)
          (‖x‖ ^ 2) := by
  let q : ℝ := conjugateExpReal p
  let α : ℝ := ((n : ℝ) - 1) * (1 - q)
  have hq1 : 1 ≤ q := one_le_conjugateExpReal hp
  have hn' : (3 : ℝ) ≤ (n : ℝ) := Nat.ofNat_le_cast.mpr hn
  have hc : ∀ k : ℕ, (q + (n : ℝ)) / 2 + (k : ℝ) ≠ 0 := fun k ↦ by
    linarith [Nat.cast_nonneg (α := ℝ) k]
  have hx_lt : ‖x‖ < 1 := mem_ball_zero_iff.mp hx
  have hv_lt : ‖x‖ ^ 2 < 1 := by nlinarith [norm_nonneg x]
  have hkummer := Real.ordinaryHypergeometric_quadratic_kummer_of_nonneg (α / 2) hc
    (sq_nonneg ‖x‖) hv_lt
  have hα_half : α / 2 + 1 / 2 = (α + 1) / 2 := by ring
  have hα_two : 2 * (α / 2) = α := by ring
  have hα_b : α - (q + (n : ℝ)) / 2 + 1 = (n : ℝ) / 2 + q * (1 / 2 - (n : ℝ)) := by
    dsimp [α]; ring
  rw [hα_half, hα_two, hα_b] at hkummer
  rw [khavinsonIntegral_tangential_eq_hypergeometric_2F1_u hn hp hx ht horth]
  change _ = _
  rw [show ((((n : ℝ) - 1) * (1 - conjugateExpReal p)) / 2) = α / 2 by rfl,
    show (((((n : ℝ) - 1) * (1 - conjugateExpReal p)) + 1) / 2) = (α + 1) / 2 by rfl,
    show (conjugateExpReal p + (n : ℝ)) / 2 = (q + (n : ℝ)) / 2 by rfl,
    show -(((n : ℝ) - 1) * (1 - conjugateExpReal p)) = -α by rfl, hkummer]
  have h1x_pos : 0 < 1 + ‖x‖ ^ 2 := by positivity
  have hcancel : (1 + ‖x‖ ^ 2) ^ (-α) * (1 + ‖x‖ ^ 2) ^ α = 1 := by
    rw [← Real.rpow_add h1x_pos, neg_add_cancel, Real.rpow_zero]
  calc
    (((n : ℝ) - 2) / (2 * Real.sqrt Real.pi)) *
        (Real.Gamma (((n : ℝ) - 2) / 2) * Real.Gamma ((conjugateExpReal p + 1) / 2) /
          Real.Gamma ((q + (n : ℝ)) / 2)) *
        (1 + ‖x‖ ^ 2) ^ (-α) *
        ((1 + ‖x‖ ^ 2) ^ α *
          ordinaryHypergeometric α ((n : ℝ) / 2 + q * (1 / 2 - (n : ℝ))) ((q + (n : ℝ)) / 2)
            (‖x‖ ^ 2))
      = (((n : ℝ) - 2) / (2 * Real.sqrt Real.pi)) *
          (Real.Gamma (((n : ℝ) - 2) / 2) * Real.Gamma ((conjugateExpReal p + 1) / 2) /
            Real.Gamma ((q + (n : ℝ)) / 2)) *
          ((1 + ‖x‖ ^ 2) ^ (-α) * (1 + ‖x‖ ^ 2) ^ α) *
          ordinaryHypergeometric α ((n : ℝ) / 2 + q * (1 / 2 - (n : ℝ))) ((q + (n : ℝ)) / 2)
            (‖x‖ ^ 2) := by ring
    _ = _ := by rw [hcancel, mul_one]

/-! ### Compiling Counterexamples for Subsection 3.4 Errata (`arXiv:2103.00638v1`) -/

/-- Counterexample for Subsection 3.4, Lemma 6(2) (`arXiv:2103.00638v1`, line 712): at
$n = 3$, $k = 1 \ge 1$, $q = 1$, the true sphere integral evaluates to $1 / 8$, whereas the printed
formula with $(n - 2) / \pi$ evaluates to $1 / 4$. -/
theorem erratum_lemma6_counterexample :
    (∫ η : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
        ((η : EuclideanSpace ℝ (Fin 3)) ⟨0, by omega⟩) ^ (2 * 1) *
          |(η : EuclideanSpace ℝ (Fin 3)) ⟨1, by omega⟩| ^ (1 : ℝ)
        ∂TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin 3)) = 1 / 8) ∧
    ((((3 : ℝ) - 2) / Real.pi) *
        ProbabilityTheory.beta ((3 : ℝ) / 2 - 1) ((1 : ℕ) + 1 / 2 + 1) *
        ProbabilityTheory.beta ((1 : ℕ) + 1 / 2) ((1 + 1) / 2) = 1 / 4) ∧
    (∫ η : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
        ((η : EuclideanSpace ℝ (Fin 3)) ⟨0, by omega⟩) ^ (2 * 1) *
          |(η : EuclideanSpace ℝ (Fin 3)) ⟨1, by omega⟩| ^ (1 : ℝ)
        ∂TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin 3))) ≠
      (((3 : ℝ) - 2) / Real.pi) *
        ProbabilityTheory.beta ((3 : ℝ) / 2 - 1) ((1 : ℕ) + 1 / 2 + 1) *
        ProbabilityTheory.beta ((1 : ℕ) + 1 / 2) ((1 + 1) / 2) := by
  have hB1 : ProbabilityTheory.beta (1 / 2 : ℝ) (5 / 2 : ℝ) = 3 * Real.pi / 8 := by
    rw [ProbabilityTheory.beta, show (5 / 2 : ℝ) = 3 / 2 + 1 by norm_num,
      show (3 / 2 : ℝ) = 1 / 2 + 1 by norm_num,
      show (1 / 2 : ℝ) + (1 / 2 + 1 + 1) = 2 + 1 by norm_num,
      show (2 : ℝ) = 1 + 1 by norm_num,
      Real.Gamma_add_one (by norm_num), Real.Gamma_add_one (by norm_num),
      Real.Gamma_add_one (by norm_num), Real.Gamma_add_one one_ne_zero,
      show (1 : ℝ) / (1 + 1) = 1 / 2 by norm_num,
      Real.Gamma_one_half_eq, Real.Gamma_one]
    have hsq : Real.sqrt Real.pi * Real.sqrt Real.pi = Real.pi := Real.mul_self_sqrt Real.pi_pos.le
    nlinarith
  have hB2 : ProbabilityTheory.beta (3 / 2 : ℝ) 1 = 2 / 3 := by
    rw [ProbabilityTheory.beta_one_right (by positivity)]
    norm_num
  have htrue :
      (∫ η : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
          ((η : EuclideanSpace ℝ (Fin 3)) ⟨0, by omega⟩) ^ (2 * 1) *
            |(η : EuclideanSpace ℝ (Fin 3)) ⟨1, by omega⟩| ^ (1 : ℝ)
          ∂TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin 3))) = 1 / 8 := by
    have h := integral_sphere_coord0_even_mul_abs_coord1_rpow_beta (n := 3) (by omega) 1
      (q := 1) zero_le_one
    norm_num only [Nat.cast_ofNat, Nat.cast_one] at h
    rw [h, hB1, hB2]
    field_simp [Real.pi_ne_zero]
  have hprinted :
      (((3 : ℝ) - 2) / Real.pi) *
        ProbabilityTheory.beta ((3 : ℝ) / 2 - 1) ((1 : ℕ) + 1 / 2 + 1) *
        ProbabilityTheory.beta ((1 : ℕ) + 1 / 2) ((1 + 1) / 2) = 1 / 4 := by
    norm_num only [Nat.cast_one]
    rw [hB1, hB2]
    field_simp [Real.pi_ne_zero]
    norm_num
  refine ⟨htrue, hprinted, ?_⟩
  rw [htrue, hprinted]
  norm_num

/-- Counterexample for Subsection 3.4, Remark 3.1 (`arXiv:2103.00638v1`, line 730): at
$n = 2$, $k = 1 \ge 1$, $q = 1$, the normalized circle integral evaluates to $2 / (3\pi)$, whereas
the printed Beta expression without $1 / \pi$ evaluates to $2 / 3$. -/
theorem erratum_remark_circle_counterexample :
    (∫ η : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1,
        ((η : EuclideanSpace ℝ (Fin 2)) 0) ^ (2 * 1) *
          |(η : EuclideanSpace ℝ (Fin 2)) 1| ^ (1 : ℝ)
        ∂TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin 2)) =
        2 / (3 * Real.pi)) ∧
    (ProbabilityTheory.beta ((1 : ℕ) + 1 / 2) ((1 + 1) / 2) = 2 / 3) ∧
    (∫ η : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1,
        ((η : EuclideanSpace ℝ (Fin 2)) 0) ^ (2 * 1) *
          |(η : EuclideanSpace ℝ (Fin 2)) 1| ^ (1 : ℝ)
        ∂TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin 2))) ≠
      ProbabilityTheory.beta ((1 : ℕ) + 1 / 2) ((1 + 1) / 2) := by
  have hB : ProbabilityTheory.beta ((1 : ℕ) + 1 / 2) ((1 + 1) / 2) = 2 / 3 := by
    norm_num only [Nat.cast_one]
    rw [ProbabilityTheory.beta_one_right (by positivity)]
    norm_num
  have htrue :
      (∫ η : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1,
          ((η : EuclideanSpace ℝ (Fin 2)) 0) ^ (2 * 1) *
            |(η : EuclideanSpace ℝ (Fin 2)) 1| ^ (1 : ℝ)
          ∂TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin 2))) =
        2 / (3 * Real.pi) := by
    rw [integral_circle_coord0_even_mul_abs_coord1_rpow 1 zero_le_one, hB]
    ring
  refine ⟨htrue, hB, ?_⟩
  rw [htrue, hB]
  intro heq
  have hpi1 : Real.pi = 1 := by
    have hmul := (div_eq_iff (mul_ne_zero (by norm_num : (3 : ℝ) ≠ 0) Real.pi_ne_zero)).mp heq
    linarith
  linarith [Real.two_le_pi]

/-- Counterexample for Subsection 3.4 (`arXiv:2103.00638v1`, lines 768–769): at $n = 3$,
$p = 4 > 3$, the nonzero interior point $x = \frac{1}{2} e_0 \in \mathbb{B}^3 \setminus \{0\}$,
and tangential unit vector $t = e_1 \in \mathbb{S}^2$ ($\langle t, x\rangle = 0$),
$0 < \mathcal{K}_4(x; t)$ and the printed formula with prefactor $(n - 2) / \sqrt{\pi}$ equals
$2\,\mathcal{K}_4(x; t) \ne \mathcal{K}_4(x; t)$. -/
theorem erratum_case_gt_dim_counterexample :
    let x : EuclideanSpace ℝ (Fin 3) := (1 / 2 : ℝ) • EuclideanSpace.single 0 1
    let t : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 1 1
    x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) 1 ∧
      x ≠ 0 ∧
      t ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ∧
      inner ℝ t x = 0 ∧
      0 < khavinsonIntegral 3 (4 : ℝ≥0∞) x t ∧
      (((3 : ℝ) - 2) / Real.sqrt Real.pi) *
          (Real.Gamma (((3 : ℝ) - 2) / 2) * Real.Gamma ((conjugateExpReal (4 : ℝ≥0∞) + 1) / 2) /
            Real.Gamma ((conjugateExpReal (4 : ℝ≥0∞) + 3) / 2)) *
          ordinaryHypergeometric
            (((3 : ℝ) - 1) * (1 - conjugateExpReal (4 : ℝ≥0∞)))
            ((3 : ℝ) / 2 + conjugateExpReal (4 : ℝ≥0∞) * (1 / 2 - 3))
            ((conjugateExpReal (4 : ℝ≥0∞) + 3) / 2)
            (‖x‖ ^ 2) =
        2 * khavinsonIntegral 3 (4 : ℝ≥0∞) x t ∧
      khavinsonIntegral 3 (4 : ℝ≥0∞) x t ≠
        (((3 : ℝ) - 2) / Real.sqrt Real.pi) *
          (Real.Gamma (((3 : ℝ) - 2) / 2) * Real.Gamma ((conjugateExpReal (4 : ℝ≥0∞) + 1) / 2) /
            Real.Gamma ((conjugateExpReal (4 : ℝ≥0∞) + 3) / 2)) *
          ordinaryHypergeometric
            (((3 : ℝ) - 1) * (1 - conjugateExpReal (4 : ℝ≥0∞)))
            ((3 : ℝ) / 2 + conjugateExpReal (4 : ℝ≥0∞) * (1 / 2 - 3))
            ((conjugateExpReal (4 : ℝ≥0∞) + 3) / 2)
            (‖x‖ ^ 2) := by
  intro x t
  have he0_norm : ‖(EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin 3))‖ = 1 :=
    (EuclideanSpace.orthonormal_single (𝕜 := ℝ) (ι := Fin 3)).1 0
  have hx_norm : ‖x‖ = 1 / 2 := by
    dsimp [x]; rw [norm_smul, he0_norm, mul_one, Real.norm_eq_abs]; norm_num
  have hx : x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) 1 := by
    rw [mem_ball_zero_iff, hx_norm]; norm_num
  have hx0 : x ≠ 0 := by
    intro h; rw [h, norm_zero] at hx_norm; norm_num at hx_norm
  have ht : t ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 := by
    rw [mem_sphere_zero_iff_norm]
    exact (EuclideanSpace.orthonormal_single (𝕜 := ℝ) (ι := Fin 3)).1 1
  have horth : inner ℝ t x = 0 := by
    dsimp [t, x]
    rw [inner_smul_right,
      (EuclideanSpace.orthonormal_single (𝕜 := ℝ) (ι := Fin 3)).2 (by decide), mul_zero]
  have hpos : 0 < khavinsonIntegral 3 (4 : ℝ≥0∞) x t :=
    khavinsonIntegral_pos (by omega) (by norm_num) hx ht
  have htrue := khavinsonIntegral_tangential_eq_hypergeometric_2F1 (n := 3) (by omega)
    (p := (4 : ℝ≥0∞)) (by norm_num) hx ht horth
  norm_num only [Nat.cast_ofNat] at htrue
  have hprinted :
      (((3 : ℝ) - 2) / Real.sqrt Real.pi) *
          (Real.Gamma (((3 : ℝ) - 2) / 2) * Real.Gamma ((conjugateExpReal (4 : ℝ≥0∞) + 1) / 2) /
            Real.Gamma ((conjugateExpReal (4 : ℝ≥0∞) + 3) / 2)) *
          ordinaryHypergeometric
            (((3 : ℝ) - 1) * (1 - conjugateExpReal (4 : ℝ≥0∞)))
            ((3 : ℝ) / 2 + conjugateExpReal (4 : ℝ≥0∞) * (1 / 2 - 3))
            ((conjugateExpReal (4 : ℝ≥0∞) + 3) / 2)
            (‖x‖ ^ 2) =
        2 * khavinsonIntegral 3 (4 : ℝ≥0∞) x t := by
    rw [htrue]
    ring
  refine ⟨hx, hx0, ht, horth, hpos, hprinted, ?_⟩
  rw [hprinted]
  linarith

end Papers.arxiv_2103_00638

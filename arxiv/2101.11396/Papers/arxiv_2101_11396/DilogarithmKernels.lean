module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiaowei Wang, "Some estimates of the
   generalized beukers integral with techniques of partial fraction decomposition",
   arXiv:2101.11396, https://arxiv.org/abs/2101.11396. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/


public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.IntegrableOn
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Papers.arxiv_2101_11396.IntegralSeries
import Papers.arxiv_2101_11396.ZetaFiveAnalytic
import TauCeti.MeasureTheory.Integral.RpowLaplace

/-!
# One-Dimensional Dilogarithmic and Logarithmic-Square Kernel Identities

This module formalizes the one-dimensional Euler and dilogarithmic kernel evaluations on
$(0, 1)$ used in Section 4 of Xiaowei Wang, *Some estimates of the generalized beukers integral
with techniques of partial fraction decomposition* (`arXiv:2101.11396`) in Lean with standard
axioms:

1. $\int_0^1 \frac{\log(v(1 - z)/(z(1 - v)))}{v - z}\,\mathrm{d}z =
   \frac{\pi^2}{2} + \frac{1}{2} \log^2\!\left(\frac{v}{1 - v}\right)$ for $v \in (0, 1)$.
2. $\int_0^1 \frac{\log^2(v/(1 - v))}{1 - (1 - c) v}\,\mathrm{d}v =
   \frac{-(\log c)^3 - \pi^2 \log c}{3(1 - c)}$ for $c \in (0, 1)$.

## Main declarations

* `Papers.«arxiv-2101.11396».integral_log_ratio_div_sub`
* `Papers.«arxiv-2101.11396».integral_log_ratio_sq_div_one_sub`
* `Papers.«arxiv-2101.11396».integrableOn_log_ratio_sq`
* `Papers.«arxiv-2101.11396».integral_one_div_one_sub_mul_Ioo`
* `Papers.«arxiv-2101.11396».integrableOn_logRatioKernel_left`
* `Papers.«arxiv-2101.11396».log_div_sub_le_inv_sqrt`
-/

public section

namespace Papers.arxiv_2101_11396

open Filter Finset MeasureTheory Set
open scoped Topology Interval

/-! ### 1. One-Dimensional Dilogarithmic and Logarithmic-Square Kernel Identities -/

private noncomputable abbrev unitIoo : Measure ℝ := volume.restrict (Set.Ioo (0 : ℝ) 1)

private lemma hasDerivAt_one_sub (u : ℝ) : HasDerivAt (fun t : ℝ ↦ 1 - t) (-1) u := by
  simpa using (hasDerivAt_id u).const_sub 1

private lemma hasDerivAt_one_sub_mul (c u : ℝ) : HasDerivAt (fun t : ℝ ↦ 1 - c * t) (-c) u := by
  simpa using ((hasDerivAt_id u).const_mul c).const_sub 1

private lemma integrableOn_and_integral_one_sub_Ioo (f : ℝ → ℝ) :
    (IntegrableOn (fun r : ℝ ↦ f (1 - r)) (Set.Ioo (0 : ℝ) 1) volume ↔
      IntegrableOn f (Set.Ioo (0 : ℝ) 1) volume) ∧
    (∫ r in Set.Ioo (0 : ℝ) 1, f (1 - r) = ∫ u in Set.Ioo (0 : ℝ) 1, f u) := by
  have himg : (fun r : ℝ ↦ 1 - r) '' Set.Ioo (0 : ℝ) 1 = Set.Ioo (0 : ℝ) 1 := by
    simp [Set.image_const_sub_Ioo]
  have hd : ∀ r ∈ Set.Ioo (0 : ℝ) 1, HasDerivWithinAt (fun t : ℝ ↦ 1 - t) (-1) (Set.Ioo 0 1) r :=
    fun r _ ↦ (hasDerivAt_one_sub r).hasDerivWithinAt
  have hinj : InjOn (fun r : ℝ ↦ 1 - r) (Set.Ioo (0 : ℝ) 1) := fun _ _ _ _ h ↦ by linarith
  refine ⟨?_, ?_⟩
  · conv_rhs => rw [← himg]
    rw [integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioo hd hinj]
    exact integrableOn_congr_fun (fun _ _ ↦ by simp) measurableSet_Ioo
  · conv_rhs => rw [← himg]
    rw [integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo hd hinj]
    exact setIntegral_congr_fun measurableSet_Ioo fun _ _ ↦ by simp

private lemma integrableOn_neg_log_pow_mul_pow_Ioo (q c : ℕ) :
    IntegrableOn (fun u : ℝ ↦ (-Real.log u) ^ q * u ^ c) (Set.Ioo (0 : ℝ) 1) volume ∧
      ∫ u in Set.Ioo (0 : ℝ) 1, (-Real.log u) ^ q * u ^ c =
        (q.factorial : ℝ) / ((c : ℝ) + 1) ^ (q + 1) := by
  let e : ℝ → ℝ := fun t ↦ Real.exp (-t)
  have himg : e '' Set.Ioi (0 : ℝ) = Set.Ioo (0 : ℝ) 1 := by
    ext u; refine ⟨?_, fun hu ↦ ⟨-Real.log u, neg_pos.mpr (Real.log_neg hu.1 hu.2), by
      dsimp [e]; rw [neg_neg, Real.exp_log hu.1]⟩⟩
    rintro ⟨t, ht, rfl⟩; exact ⟨Real.exp_pos _, Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr ht)⟩
  have hd : ∀ t ∈ Set.Ioi (0 : ℝ), HasDerivWithinAt e (-e t) (Set.Ioi 0) t := fun t _ ↦
    (((hasDerivAt_neg t).exp).congr_deriv (by dsimp [e]; ring)).hasDerivWithinAt
  have hinj : InjOn e (Set.Ioi 0) := fun _ _ _ _ h ↦ neg_injective (Real.exp_injective h)
  have hcongr : EqOn (fun t : ℝ ↦ |-e t| • ((-Real.log (e t)) ^ q * (e t) ^ c))
      (fun t : ℝ ↦ t ^ ((q : ℝ) + 1 - 1) * Real.exp (-(((c : ℝ) + 1) * t))) (Set.Ioi 0) := by
    intro t _; dsimp only [e]
    rw [abs_neg, abs_of_pos (Real.exp_pos _), smul_eq_mul, Real.log_exp, neg_neg,
      add_sub_cancel_right, Real.rpow_natCast, ← Real.exp_nat_mul, mul_comm (Real.exp (-t)),
      mul_assoc, ← Real.exp_add]; congr 1; ring_nf
  refine ⟨?_, ?_⟩
  · rw [← himg, integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioi hd hinj]
    exact (TauCeti.integrableOn_rpow_mul_exp_neg_mul_Ioi (a := (q : ℝ) + 1) (r := (c : ℝ) + 1)
      (by positivity) (by positivity)).congr_fun hcongr.symm measurableSet_Ioi
  · rw [← himg, integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi hd hinj,
      setIntegral_congr_fun measurableSet_Ioi hcongr,
      Real.integral_rpow_mul_exp_neg_mul_Ioi (by positivity) (by positivity),
      show ((q : ℝ) + 1) = ((q + 1 : ℕ) : ℝ) by push_cast; ring, Real.rpow_natCast, one_div_pow,
      Nat.cast_add, Nat.cast_one, Real.Gamma_nat_eq_factorial, mul_comm, mul_one_div]

private lemma integral_neg_log_div_one_sub :
    ∫ r in Set.Ioo (0 : ℝ) 1, (-Real.log r) / (1 - r) = Real.pi ^ 2 / 6 := by
  have h1 := beukersIntegral1_eq_hurwitzZeta (m := 1) le_rfl 0
  rw [beukersIntegral1_def, show (1 + 1 : ℕ) = 2 by rfl, Nat.cast_zero, zero_add,
    realHurwitzZeta_one (by norm_num : 2 ≤ 2), Nat.cast_ofNat, Harmonic.riemannZeta_two_re] at h1
  rw [← h1, Nat.factorial_one, Nat.cast_one, pow_one, ← integral_const_mul]
  exact setIntegral_congr_fun measurableSet_Ioo fun _ _ ↦ by ring

private lemma integral_log_div_one_add :
    ∫ r in Set.Ioo (0 : ℝ) 1, Real.log (1 + r) / r = Real.pi ^ 2 / 12 := by
  have hsub : EqOn (fun r : ℝ ↦ Real.log (1 + r) / r)
      (fun r : ℝ ↦ (-Real.log (1 - r)) / r - (-Real.log (1 - r ^ 2)) / r) (Set.Ioo 0 1) := by
    intro r hr; dsimp only; rw [show 1 - r ^ 2 = (1 - r) * (1 + r) by ring,
      Real.log_mul (sub_pos.mpr hr.2).ne' (by linarith [hr.1] : 0 < 1 + r).ne']; ring
  have himg2 : (fun r : ℝ ↦ r ^ 2) '' Set.Ioo (0 : ℝ) 1 = Set.Ioo (0 : ℝ) 1 := by
    ext u; refine ⟨?_, fun hu ↦ ⟨Real.sqrt u, ⟨Real.sqrt_pos.mpr hu.1,
      (Real.sqrt_lt_sqrt hu.1.le hu.2).trans_eq Real.sqrt_one⟩, Real.sq_sqrt hu.1.le⟩⟩
    rintro ⟨r, hr, rfl⟩; exact ⟨sq_pos_of_pos hr.1, by nlinarith [hr.1, hr.2]⟩
  have h1 := integrableOn_and_integral_one_sub_Ioo (fun r ↦ (-Real.log r) / (1 - r))
  have hint1 : IntegrableOn (fun u : ℝ ↦ (-Real.log (1 - u)) / u) (Set.Ioo (0 : ℝ) 1) volume :=
    (h1.1.mpr ((integrableOn_beukersIntegral1 (m := 1) le_rfl 0).neg.congr_fun
      (fun _ _ ↦ by simp; ring) measurableSet_Ioo)).congr_fun (fun _ _ ↦ by simp) measurableSet_Ioo
  have hval1 : ∫ u in Set.Ioo (0 : ℝ) 1, (-Real.log (1 - u)) / u = Real.pi ^ 2 / 6 := by
    rw [← integral_neg_log_div_one_sub, ← h1.2]
    exact setIntegral_congr_fun measurableSet_Ioo fun _ _ ↦ by simp
  have hd2 : ∀ r ∈ Set.Ioo (0 : ℝ) 1,
      HasDerivWithinAt (fun x : ℝ ↦ x ^ 2) (2 * r) (Set.Ioo 0 1) r := fun r _ ↦
    ((hasDerivAt_pow 2 r).congr_deriv
      (by simp [Nat.cast_ofNat, show (2 : ℕ) - 1 = 1 by rfl, pow_one])).hasDerivWithinAt
  have hinj2 : InjOn (fun r : ℝ ↦ r ^ 2) (Set.Ioo (0 : ℝ) 1) :=
    fun _ ha _ hb h' ↦ sq_eq_sq₀ ha.1.le hb.1.le |>.mp h'
  have hint_sq : IntegrableOn (fun r : ℝ ↦ (-Real.log (1 - r ^ 2)) / r)
      (Set.Ioo (0 : ℝ) 1) volume := by
    have hchg := (integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioo hd2 hinj2
      (g := fun u ↦ (-Real.log (1 - u)) / u)).mp (by rwa [himg2])
    refine IntegrableOn.congr_fun (hchg.const_mul (1 / 2 : ℝ)) (fun r hr ↦ ?_) measurableSet_Ioo
    simp only [smul_eq_mul, abs_of_pos (mul_pos two_pos hr.1)]; field_simp [hr.1.ne']
  have hval_sq : ∫ r in Set.Ioo (0 : ℝ) 1, (-Real.log (1 - r ^ 2)) / r =
      (1 / 2 : ℝ) * (Real.pi ^ 2 / 6) := by
    rw [← hval1]; conv_rhs => rw [← himg2]
    rw [integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo hd2 hinj2, ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioo fun r hr ↦ ?_
    simp only [smul_eq_mul, abs_of_pos (mul_pos two_pos hr.1)]; field_simp [hr.1.ne']
  rw [setIntegral_congr_fun measurableSet_Ioo hsub, integral_sub hint1 hint_sq, hval1, hval_sq]
  ring

/-- Integrability and value $\pi^2 / 3$ of $\log^2(w / (1 - w))$ on $(0, 1)$. -/
theorem integrableOn_log_ratio_sq_and_integral :
    IntegrableOn (fun w : ℝ ↦ (Real.log (w / (1 - w))) ^ 2) (Set.Ioo (0 : ℝ) 1) volume ∧
      ∫ w in Set.Ioo (0 : ℝ) 1, (Real.log (w / (1 - w))) ^ 2 = Real.pi ^ 2 / 3 := by
  have hint_log2 : IntegrableOn (fun w : ℝ ↦ (Real.log w) ^ 2) (Set.Ioo (0 : ℝ) 1) volume :=
    (integrableOn_neg_log_pow_mul_pow_Ioo 2 0).1.congr_fun
      (fun _ _ ↦ by simp [even_two.neg_pow]) measurableSet_Ioo
  have hval_log2 : ∫ w in Set.Ioo (0 : ℝ) 1, (Real.log w) ^ 2 = 2 := by
    rw [setIntegral_congr_fun measurableSet_Ioo (fun x _ ↦ show (Real.log x) ^ 2 =
        (-Real.log x) ^ 2 * x ^ 0 by rw [even_two.neg_pow]; simp),
      (integrableOn_neg_log_pow_mul_pow_Ioo 2 0).2]; norm_num [Nat.factorial]
  have hint_1w2 :=
    (integrableOn_and_integral_one_sub_Ioo (fun w ↦ (Real.log w) ^ 2)).1.mpr hint_log2
  have hint_prod : IntegrableOn (fun w : ℝ ↦ Real.log w * Real.log (1 - w))
      (Set.Ioo (0 : ℝ) 1) volume := by
    refine ((hint_log2.add hint_1w2).const_mul (1 / 2 : ℝ)).mono' (by fun_prop) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with w _
    dsimp only [Pi.add_apply]; rw [Real.norm_eq_abs, abs_mul]
    nlinarith [sq_nonneg (|Real.log w| - |Real.log (1 - w)|), sq_abs (Real.log w),
      sq_abs (Real.log (1 - w))]
  have hval_prod : ∫ w in Set.Ioo (0 : ℝ) 1, Real.log w * Real.log (1 - w) =
      2 - Real.pi ^ 2 / 6 := by
    let F : ℕ → ℝ → ℝ := fun k w ↦ (-Real.log w) * (w ^ (k + 1) / ((k : ℝ) + 1))
    have hF_int : ∀ k, Integrable (F k) unitIoo := fun k ↦
      IntegrableOn.congr_fun ((integrableOn_neg_log_pow_mul_pow_Ioo 1 (k + 1)).1.mul_const
        (((k : ℝ) + 1)⁻¹)) (fun _ _ ↦ by dsimp [F]; ring) measurableSet_Ioo
    have hF_val : ∀ k : ℕ,
        ∫ w, F k w ∂unitIoo = 1 / (((k : ℝ) + 1) * ((k : ℝ) + 2) ^ 2) := fun k ↦ by
      rw [show (∫ w, F k w ∂unitIoo) =
          (1 / ((k : ℝ) + 1)) * ∫ w in Set.Ioo (0 : ℝ) 1, (-Real.log w) ^ 1 * w ^ (k + 1) by
            rw [← integral_const_mul]; exact setIntegral_congr_fun measurableSet_Ioo fun _ _ ↦ by
              dsimp [F]; ring,
        (integrableOn_neg_log_pow_mul_pow_Ioo 1 (k + 1)).2, Nat.factorial_one, Nat.cast_one,
        Nat.cast_add, Nat.cast_one, show (k : ℝ) + 1 + 1 = (k : ℝ) + 2 by ring]; field_simp
    have hseries : ∀ {w : ℝ}, w ∈ Set.Ioo (0 : ℝ) 1 →
        HasSum (fun k ↦ F k w) (Real.log w * Real.log (1 - w)) := fun {w} hw ↦ by
      simpa [F] using (Real.hasSum_pow_div_log_of_abs_lt_one (x := w)
        (by rw [abs_of_pos hw.1]; exact hw.2)).mul_left (-Real.log w)
    have hhasSum : HasSum (fun k ↦ ∫ w, F k w ∂unitIoo)
        (∫ w in Set.Ioo (0 : ℝ) 1, Real.log w * Real.log (1 - w)) := by
      refine MeasureTheory.hasSum_integral_of_dominated_convergence (bound := F)
        (fun k ↦ (hF_int k).aestronglyMeasurable) (fun k ↦ ?_) ?_ ?_ ?_
      · filter_upwards [ae_restrict_mem measurableSet_Ioo] with w hw
        have := neg_nonneg.mpr (Real.log_nonpos hw.1.le hw.2.le); have := hw.1
        dsimp [F]; rw [abs_of_nonneg (by positivity)]
      · filter_upwards [ae_restrict_mem measurableSet_Ioo] with _ hw; exact (hseries hw).summable
      · refine hint_prod.congr_fun (fun w hw ↦ (hseries hw).tsum_eq.symm) measurableSet_Ioo
      · filter_upwards [ae_restrict_mem measurableSet_Ioo] with _ hw; exact hseries hw
    simp_rw [hF_val] at hhasSum
    have htel : HasSum (fun k : ℕ ↦ 1 / ((k : ℝ) + 1) - 1 / ((k : ℝ) + 2)) 1 := by
      rw [hasSum_iff_tendsto_nat_of_nonneg fun k ↦
        sub_nonneg.mpr (one_div_le_one_div_of_le (by positivity) (by linarith))]
      have hsr : ∀ N : ℕ, (∑ k ∈ Finset.range N, (1 / ((k : ℝ) + 1) - 1 / ((k : ℝ) + 2))) =
          1 - 1 / ((N : ℝ) + 1) := fun N ↦ by
        induction N with
        | zero => simp
        | succ N ih => rw [Finset.sum_range_succ, ih]; push_cast; ring
      simp_rw [hsr]
      simpa using tendsto_const_nhds.sub (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
    have hzeta_shift : HasSum (fun k : ℕ ↦ 1 / ((k : ℝ) + 2) ^ 2) (Real.pi ^ 2 / 6 - 1) := by
      have hz := (hasSum_nat_add_iff' 1).mpr
        (Harmonic.hasSum_one_div_nat_add_one_pow (n := 2) (by norm_num))
      rw [Nat.cast_ofNat, Harmonic.riemannZeta_two_re, Finset.sum_range_one] at hz
      have hshift_eq : (fun k : ℕ ↦ 1 / ((k : ℝ) + 2) ^ 2) =
          (fun k : ℕ ↦ 1 / (((k + 1 : ℕ) : ℝ) + 1) ^ 2) := by
        ext k; push_cast; ring_nf
      rw [hshift_eq]; convert hz using 1; norm_num
    have hsum_eq : (fun k : ℕ ↦ 1 / (((k : ℝ) + 1) * ((k : ℝ) + 2) ^ 2)) =
        (fun k : ℕ ↦ (1 / ((k : ℝ) + 1) - 1 / ((k : ℝ) + 2)) - 1 / ((k : ℝ) + 2) ^ 2) := by
      ext k; have : (k : ℝ) + 1 ≠ 0 := by positivity
      have : (k : ℝ) + 2 ≠ 0 := by positivity
      field_simp; ring
    exact hhasSum.unique (by rw [hsum_eq]; convert htel.sub hzeta_shift using 1; ring)
  have hexpand : EqOn (fun w : ℝ ↦ (Real.log (w / (1 - w))) ^ 2)
      (fun w : ℝ ↦ ((Real.log w) ^ 2 + (Real.log (1 - w)) ^ 2) -
        2 * (Real.log w * Real.log (1 - w))) (Set.Ioo 0 1) := fun w hw ↦ by
    dsimp only; rw [Real.log_div hw.1.ne' (sub_pos.mpr hw.2).ne']; ring
  have h12 : IntegrableOn (fun w : ℝ ↦ (Real.log w) ^ 2 + (Real.log (1 - w)) ^ 2)
      (Set.Ioo (0 : ℝ) 1) volume := hint_log2.add hint_1w2
  refine ⟨IntegrableOn.congr_fun (h12.sub (hint_prod.const_mul 2)) hexpand.symm measurableSet_Ioo,
    ?_⟩
  rw [setIntegral_congr_fun measurableSet_Ioo hexpand, integral_sub h12 (hint_prod.const_mul 2),
    integral_add hint_log2 hint_1w2, integral_const_mul,
    (integrableOn_and_integral_one_sub_Ioo (fun w ↦ (Real.log w) ^ 2)).2, hval_log2,
    hval_prod]; ring

/-- Logarithmic mean inequality $\log(A / B) / (A - B) \le 1 / \sqrt{A B}$ for $A, B > 0$. -/
theorem log_div_sub_le_inv_sqrt {A B : ℝ} (hA : 0 < A) (hB : 0 < B) :
    Real.log (A / B) / (A - B) ≤ 1 / Real.sqrt (A * B) := by
  have hgt : ∀ {a b : ℝ}, 0 < a → 0 < b → b < a →
      Real.log (a / b) / (a - b) ≤ 1 / Real.sqrt (a * b) := by
    intro a b ha hb hba; let t := Real.sqrt (a / b)
    have ht1 : 1 < t :=
      (Real.lt_sqrt zero_le_one).mpr (by rw [one_pow]; exact (one_lt_div hb).mpr hba)
    have ht0 : 0 < t := lt_trans one_pos ht1
    have ht2 : t ^ 2 = a / b := Real.sq_sqrt (div_pos ha hb).le
    have hmv : 2 * Real.log t ≤ t - t⁻¹ := by
      let φt : ℝ → ℝ := fun x ↦ x - x⁻¹ - 2 * Real.log x
      have hd : ∀ x ∈ Set.Icc (1 : ℝ) t, HasDerivAt φt (1 - -(x ^ 2)⁻¹ - 2 * x⁻¹) x := fun x hx ↦
        ((hasDerivAt_id x).sub (hasDerivAt_inv (lt_of_lt_of_le one_pos hx.1).ne')).sub
          ((Real.hasDerivAt_log (lt_of_lt_of_le one_pos hx.1).ne').const_mul 2)
      obtain ⟨c, hc, hslope⟩ := exists_deriv_eq_slope φt ht1
        (fun x hx ↦ (hd x hx).continuousAt.continuousWithinAt)
        (fun x hx ↦ (hd x (Set.Ioo_subset_Icc_self hx)).differentiableAt.differentiableWithinAt)
      have hc0 : 0 < c := lt_trans one_pos hc.1
      rw [(hd c (Set.Ioo_subset_Icc_self hc)).deriv, show φt 1 = 0 by simp [φt], sub_zero] at hslope
      have hnn : 0 ≤ φt t / (t - 1) := by
        rw [← hslope, show 1 - -(c ^ 2)⁻¹ - 2 * c⁻¹ = ((c - 1) / c) ^ 2 by
          field_simp [hc0.ne']; ring]; exact sq_nonneg _
      rw [le_div_iff₀ (sub_pos.mpr ht1), zero_mul] at hnn; dsimp [φt] at hnn; linarith
    rw [show t - t⁻¹ = (t ^ 2 - 1) / t by field_simp [ht0.ne'], le_div_iff₀ ht0] at hmv
    rw [show Real.log (a / b) = 2 * Real.log t by rw [← ht2, Real.log_pow]; ring,
      show a - b = b * (t ^ 2 - 1) by rw [ht2]; field_simp [hb.ne'],
      show Real.sqrt (a * b) = b * t by
        rw [show a * b = b ^ 2 * (a / b) by field_simp [hb.ne'],
          Real.sqrt_mul (sq_nonneg b), Real.sqrt_sq hb.le],
      div_le_div_iff₀ (mul_pos hb (by nlinarith)) (mul_pos hb ht0)]; nlinarith
  rcases lt_trichotomy B A with hBA | rfl | hAB
  · exact hgt hA hB hBA
  · rw [div_self hB.ne', Real.log_one, zero_div]; positivity
  · rw [show A / B = (B / A)⁻¹ by rw [inv_div], Real.log_inv,
      show A - B = -(B - A) by ring, neg_div_neg_eq, mul_comm A B]; exact hgt hB hA hAB

/-- Evaluation $\int_0^1 (1 - f s)^{-1}\,\mathrm{d}s = (-\log(1 - f)) / f$ for
$f \in (0, 1)$. -/
theorem integral_one_div_one_sub_mul_Ioo {f : ℝ} (hf0 : 0 < f) (hf1 : f < 1) :
    ∫ s in Set.Ioo (0 : ℝ) 1, 1 / (1 - f * s) = (-Real.log (1 - f)) / f := by
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one]
  have hd : ∀ s ∈ ([[0, 1]] : Set ℝ),
      HasDerivAt (fun t : ℝ ↦ (-Real.log (1 - f * t)) / f) (1 / (1 - f * s)) s := by
    intro s hs; rw [Set.uIcc_of_le zero_le_one] at hs
    have hpos : 0 < 1 - f * s := by nlinarith [hs.1, hs.2]
    exact (((hasDerivAt_one_sub_mul f s).log hpos.ne').neg.div_const f).congr_deriv
      (by field_simp [hf0.ne', hpos.ne'])
  have hi : IntervalIntegrable (fun s : ℝ ↦ 1 / (1 - f * s)) volume 0 1 := by
    refine ContinuousOn.intervalIntegrable ?_; rw [Set.uIcc_of_le zero_le_one]
    exact continuousOn_const.div (continuousOn_const.sub (continuousOn_const.mul continuousOn_id))
      fun s hs ↦ (by nlinarith [hs.1, hs.2] : 0 < 1 - f * s).ne'
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hi]; simp

/-- Integrability of $z \mapsto \log(u(1 - z)/(z(1 - u))) / (u - z)$ on $(0, 1)$ for
$u \in (0, 1)$. -/
theorem integrableOn_logRatioKernel_left {u : ℝ} (hu : u ∈ Set.Ioo (0 : ℝ) 1) :
    IntegrableOn (fun z : ℝ ↦ Real.log (u * (1 - z) / (z * (1 - u))) / (u - z))
      (Set.Ioo (0 : ℝ) 1) volume := by
  have hu0 := hu.1; have h1u := sub_pos.mpr hu.2
  have hb := integrableOn_canonicalIntegral (f := 0) (a := -1 / 2) (b := -1 / 2) (m := 0)
    zero_lt_one (by norm_num) (by norm_num)
  refine (hb.const_mul (u ^ (-1 / 2 : ℝ) * (1 - u) ^ (-1 / 2 : ℝ))).mono'
    (by fun_prop : Measurable _).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with z hz
  have hz0 := hz.1; have h1z := sub_pos.mpr hz.2
  have hnonneg : 0 ≤ Real.log (u * (1 - z) / (z * (1 - u))) / (u - z) := by
    rcases lt_trichotomy u z with hlt | rfl | hgt
    · exact div_nonneg_of_nonpos (Real.log_nonpos (by positivity)
        ((div_lt_one (mul_pos hz0 h1u)).mpr (by nlinarith [hu0, hu.2, hz0, hz.2])).le) (by linarith)
    · simp
    · exact div_nonneg
        (Real.log_nonneg ((one_le_div (mul_pos hz0 h1u)).mpr (by nlinarith))) (by linarith)
  rw [Real.norm_eq_abs, abs_of_nonneg hnonneg, show u - z = u * (1 - z) - z * (1 - u) by ring]
  refine (log_div_sub_le_inv_sqrt (mul_pos hu0 h1z) (mul_pos hz0 h1u)).trans_eq ?_
  rw [one_div, Real.sqrt_eq_rpow,
    show (u * (1 - z)) * (z * (1 - u)) = (u * (1 - u)) * (z * (1 - z)) by ring,
    Real.mul_rpow (mul_nonneg hu0.le h1u.le) (mul_nonneg hz0.le h1z.le),
    Real.mul_rpow hu0.le h1u.le, Real.mul_rpow hz0.le h1z.le, mul_inv, mul_inv, mul_inv,
    ← Real.rpow_neg hu0.le, ← Real.rpow_neg h1u.le, ← Real.rpow_neg hz0.le,
    ← Real.rpow_neg h1z.le]; norm_num

/-- Exact evaluation of the one-dimensional logarithmic ratio integral on $(0, 1)$:
for $v \in (0, 1)$,
$\int_0^1 \frac{\log(v(1 - z)/(z(1 - v)))}{v - z}\,\mathrm{d}z =
\frac{\pi^2}{2} + \frac{1}{2} \log^2\!\left(\frac{v}{1 - v}\right)$. -/
theorem integral_log_ratio_div_sub {v : ℝ} (hv : v ∈ Set.Ioo (0 : ℝ) 1) :
    ∫ z in Set.Ioo (0 : ℝ) 1, Real.log (v * (1 - z) / (z * (1 - v))) / (v - z) =
      Real.pi ^ 2 / 2 + (1 / 2 : ℝ) * (Real.log (v / (1 - v))) ^ 2 := by
  let K : ℝ → ℝ → ℝ := fun u z ↦ Real.log (u * (1 - z) / (z * (1 - u))) / (u - z)
  let φ₁ : ℝ → ℝ := fun u ↦ ∫ r in Set.Ioo (0 : ℝ) 1, Real.log ((1 - u * r) / (1 - u)) / (1 - r)
  let φ : ℝ → ℝ := fun u ↦ φ₁ u + φ₁ (1 - u)
  have hker_bnd : ∀ {w r : ℝ}, w ∈ Set.Ioo (0 : ℝ) 1 → r ∈ Set.Ioo (0 : ℝ) 1 →
      0 ≤ Real.log ((1 - w * r) / (1 - w)) / (1 - r) ∧
        Real.log ((1 - w * r) / (1 - w)) / (1 - r) ≤ w / (1 - w) := by
    intro w r hw hr; have h1w := sub_pos.mpr hw.2; have h1r := sub_pos.mpr hr.2
    have h1wr : 0 < 1 - w * r := by nlinarith [hw.1, hw.2, hr.1, hr.2]
    have hlog_le := Real.log_le_sub_one_of_pos (div_pos h1wr h1w)
    rw [show (1 - w * r) / (1 - w) - 1 = w * (1 - r) / (1 - w) by
      field_simp [h1w.ne']; ring] at hlog_le
    refine ⟨div_nonneg (Real.log_nonneg ((one_le_div h1w).mpr (by nlinarith [hw.1, hr.2]))) h1r.le,
      (div_le_iff₀ h1r).mpr ?_⟩
    linarith [show w * (1 - r) / (1 - w) = w / (1 - w) * (1 - r) by ring]
  have hsplit : ∀ u ∈ Set.Ioo (0 : ℝ) 1,
      (∫ z in Set.Ioo (0 : ℝ) 1, K u z) = Real.pi ^ 2 / 3 + φ u := by
    intro u hu; have hu0 := hu.1; have h1u := sub_pos.mpr hu.2
    have hK_int := integrableOn_logRatioKernel_left hu
    have h_ivl : (∫ z in Set.Ioo (0 : ℝ) 1, K u z) =
        (∫ z in Set.Ioo (0 : ℝ) u, K u z) + (∫ z in Set.Ioo u 1, K u z) := by
      have hi1 := (intervalIntegrable_iff_integrableOn_Ioo_of_le hu0.le).mpr
        (hK_int.mono_set (Set.Ioo_subset_Ioo_right hu.2.le))
      have hi2 := (intervalIntegrable_iff_integrableOn_Ioo_of_le hu.2.le).mpr
        (hK_int.mono_set (Set.Ioo_subset_Ioo_left hu0.le))
      simpa only [intervalIntegral.integral_of_le zero_le_one,
        intervalIntegral.integral_of_le hu0.le, intervalIntegral.integral_of_le hu.2.le,
        integral_Ioc_eq_integral_Ioo] using
        (intervalIntegral.integral_add_adjacent_intervals hi1 hi2).symm
    have hl_eq : ∀ w ∈ Set.Ioo (0 : ℝ) 1, ∫ z in Set.Ioo (0 : ℝ) w, K w z =
        ∫ r in Set.Ioo (0 : ℝ) 1,
          ((-Real.log r) / (1 - r) + Real.log ((1 - w * r) / (1 - w)) / (1 - r)) := by
      intro w hw; have hw0 := hw.1; have h1w := sub_pos.mpr hw.2
      have himg : (fun r : ℝ ↦ w * r) '' Set.Ioo (0 : ℝ) 1 = Set.Ioo (0 : ℝ) w := by
        ext z; refine ⟨?_, fun hz ↦ ⟨z / w, ⟨div_pos hz.1 hw0, (div_lt_one hw0).mpr hz.2⟩,
          mul_div_cancel₀ z hw0.ne'⟩⟩
        rintro ⟨r, hr, rfl⟩; exact ⟨mul_pos hw0 hr.1, by nlinarith [hr.2]⟩
      rw [← himg, integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo
        (fun r _ ↦ (by simpa using (hasDerivAt_id r).const_mul w :
          HasDerivAt (fun t ↦ w * t) w r).hasDerivWithinAt)
        (fun _ _ _ _ h' ↦ mul_left_cancel₀ hw0.ne' h')]
      refine setIntegral_congr_fun measurableSet_Ioo fun r hr ↦ ?_
      have h1wr : 0 < 1 - w * r := by nlinarith [hw0, hw.2, hr.1, hr.2]
      dsimp only [K, smul_eq_mul]; rw [abs_of_pos hw0,
        show w * (1 - w * r) / (w * r * (1 - w)) = r⁻¹ * ((1 - w * r) / (1 - w)) by
          field_simp [hw0.ne', hr.1.ne', h1w.ne'],
        Real.log_mul (inv_pos.mpr hr.1).ne' (div_pos h1wr h1w).ne', Real.log_inv,
        show w - w * r = w * (1 - r) by ring]; field_simp [hw0.ne', (sub_pos.mpr hr.2).ne']
    have hr_eq : ∫ z in Set.Ioo u 1, K u z = ∫ z in Set.Ioo (0 : ℝ) (1 - u), K (1 - u) z := by
      have himg : (fun z : ℝ ↦ 1 - z) '' Set.Ioo u 1 = Set.Ioo (0 : ℝ) (1 - u) := by
        ext r; refine ⟨?_, fun hr ↦ ⟨1 - r, ⟨by linarith [hr.2], by linarith [hr.1]⟩, by ring⟩⟩
        rintro ⟨z, hz, rfl⟩; exact ⟨by linarith [hz.2], by linarith [hz.1]⟩
      rw [← himg, integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo
        (fun r _ ↦ (hasDerivAt_one_sub r).hasDerivWithinAt) (fun _ _ _ _ h ↦ by linarith)]
      refine setIntegral_congr_fun measurableSet_Ioo fun z hz ↦ ?_
      have hz0 : 0 < z := lt_trans hu0 hz.1; have h1z : 0 < 1 - z := sub_pos.mpr hz.2
      dsimp only [K, smul_eq_mul]; simp only [abs_neg, abs_one, one_mul]
      rw [show (1 - u) * (1 - (1 - z)) / ((1 - z) * (1 - (1 - u))) =
          (u * (1 - z) / (z * (1 - u)))⁻¹ by field_simp [hu0.ne', h1u.ne', hz0.ne', h1z.ne']; ring,
        Real.log_inv]
      by_cases huz : u = z
      · subst huz; simp
      · have hne : u - z ≠ 0 := sub_ne_zero.mpr huz
        have hne' : (1 - u) - (1 - z) ≠ 0 := sub_ne_zero.mpr fun h ↦ huz (by linarith)
        field_simp [hne, hne']; ring
    have hint_nlog : IntegrableOn (fun r : ℝ ↦ (-Real.log r) / (1 - r))
        (Set.Ioo (0 : ℝ) 1) volume :=
      (integrableOn_beukersIntegral1 (m := 1) le_rfl 0).neg.congr_fun
        (fun _ _ ↦ by simp; ring) measurableSet_Ioo
    have hint_part : ∀ w ∈ Set.Ioo (0 : ℝ) 1,
        IntegrableOn (fun r : ℝ ↦ Real.log ((1 - w * r) / (1 - w)) / (1 - r))
          (Set.Ioo (0 : ℝ) 1) volume := fun w hw ↦ by
      refine (integrableOn_const (C := w / (1 - w)) (hs := by simp)).mono'
        (by fun_prop : Measurable _).aestronglyMeasurable ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
      rw [Real.norm_eq_abs, abs_of_nonneg (hker_bnd hw hr).1]; exact (hker_bnd hw hr).2
    have hw_symm : 1 - u ∈ Set.Ioo (0 : ℝ) 1 := ⟨h1u, by linarith⟩
    rw [h_ivl, hr_eq, hl_eq u hu, hl_eq (1 - u) hw_symm,
      integral_add hint_nlog (hint_part u hu), integral_add hint_nlog (hint_part (1 - u) hw_symm),
      integral_neg_log_div_one_sub]; dsimp [φ, φ₁]; ring
  have hphi₁_deriv : ∀ u ∈ Set.Ioo (0 : ℝ) 1,
      HasDerivAt φ₁ (∫ r in Set.Ioo (0 : ℝ) 1, 1 / ((1 - u) * (1 - u * r))) u := by
    intro u₀ hu₀; let δ : ℝ := min u₀ (1 - u₀) / 2
    have hδ : 0 < δ := half_pos (lt_min hu₀.1 (sub_pos.mpr hu₀.2))
    have hδ1 : 2 * δ ≤ u₀ := by dsimp [δ]; linarith [min_le_left u₀ (1 - u₀)]
    have hδ2 : 2 * δ ≤ 1 - u₀ := by dsimp [δ]; linarith [min_le_right u₀ (1 - u₀)]
    let G : ℝ → ℝ → ℝ := fun u r ↦ Real.log ((1 - u * r) / (1 - u)) / (1 - r)
    let G' : ℝ → ℝ → ℝ := fun u r ↦ 1 / ((1 - u) * (1 - u * r))
    have hG_meas : ∀ u : ℝ, AEStronglyMeasurable (G u) unitIoo := fun _ ↦
      (by fun_prop : Measurable _).aestronglyMeasurable
    have hG_int : Integrable (G u₀) unitIoo := by
      refine (integrableOn_const (C := 1 / δ) (hs := by simp)).mono' (hG_meas u₀) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
      dsimp only [G]; rw [Real.norm_eq_abs, abs_of_nonneg (hker_bnd hu₀ hr).1]
      exact (hker_bnd hu₀ hr).2.trans
        (div_le_div₀ zero_le_one hu₀.2.le hδ (by linarith [sub_pos.mpr hu₀.2]))
    refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F' := G')
      (Ioo_mem_nhds (sub_lt_self u₀ hδ) (lt_add_of_pos_right u₀ hδ))
      (Eventually.of_forall hG_meas) hG_int (by fun_prop : Measurable _).aestronglyMeasurable
      (bound := fun _ ↦ 1 / δ ^ 2) ?_ (integrableOn_const (hs := by simp)) ?_).2
    · filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr u hu
      have h1u : δ < 1 - u := by linarith [hu.2]
      have h1ur : δ < 1 - u * r := by nlinarith [hu.1, hu.2, hr.1, hr.2]
      have hsq : δ ^ 2 ≤ (1 - u) * (1 - u * r) := by nlinarith
      change ‖G' u r‖ ≤ 1 / δ ^ 2; dsimp only [G']
      rw [Real.norm_eq_abs, abs_of_pos (one_div_pos.mpr (lt_of_lt_of_le (sq_pos_of_pos hδ) hsq))]
      exact one_div_le_one_div_of_le (sq_pos_of_pos hδ) hsq
    · filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr u hu
      have hu_pos : 0 < u := by linarith [hu.1]
      have h1u : 0 < 1 - u := by linarith [hu.2]
      have h1ur : 0 < 1 - u * r := by nlinarith [hu_pos, h1u, hr.1, hr.2]
      have h1ur' : 1 - r * u ≠ 0 := by linarith
      have hd1 : HasDerivAt (fun t ↦ 1 - t * r) (-r) u := by
        simpa using ((hasDerivAt_id u).mul_const r).const_sub 1
      refine (((hd1.log h1ur.ne').sub ((hasDerivAt_one_sub u).log h1u.ne')).div_const
        (1 - r)).congr_of_eventuallyEq ?_ |>.congr_deriv ?_
      · filter_upwards [Ioo_mem_nhds hu_pos (by linarith : u < 1)] with t ht
        dsimp only [G, Pi.sub_apply]
        rw [Real.log_div (by nlinarith [ht.1, ht.2, hr.1, hr.2]) (sub_pos.mpr ht.2).ne']
      · dsimp [G']; field_simp [(sub_pos.mpr hr.2).ne', h1u.ne', h1ur.ne', h1ur']; ring
  have hphi_deriv : ∀ u ∈ Set.Ioo (0 : ℝ) 1,
      HasDerivAt φ (Real.log (u / (1 - u)) / (u * (1 - u))) u := by
    intro u₀ hu₀; have hu0 := hu₀.1; have h1u0 := sub_pos.mpr hu₀.2
    have hscale : ∀ w ∈ Set.Ioo (0 : ℝ) 1,
        (∫ r in Set.Ioo (0 : ℝ) 1, 1 / ((1 - w) * (1 - w * r))) =
          (-Real.log (1 - w)) / (w * (1 - w)) := fun w hw ↦ by
      have hw0 := hw.1; have h1w := sub_pos.mpr hw.2
      rw [show (∫ r in Set.Ioo (0 : ℝ) 1, 1 / ((1 - w) * (1 - w * r))) =
          (1 / (1 - w)) * ∫ r in Set.Ioo (0 : ℝ) 1, 1 / (1 - w * r) by
            rw [← integral_const_mul]; refine setIntegral_congr_fun measurableSet_Ioo fun r hr ↦ ?_
            have : 1 - r * w ≠ 0 := by nlinarith [hr.1, hr.2, hw0, h1w]
            field_simp [h1w.ne', this],
        integral_one_div_one_sub_mul_Ioo hw0 hw.2]; field_simp [hw0.ne', h1w.ne']
    refine ((hphi₁_deriv u₀ hu₀).add
      ((hphi₁_deriv (1 - u₀) ⟨h1u0, by linarith⟩).comp u₀ (hasDerivAt_one_sub u₀))).congr_deriv ?_
    rw [mul_neg_one, hscale u₀ hu₀, hscale (1 - u₀) ⟨h1u0, by linarith⟩,
      show 1 - (1 - u₀) = u₀ by ring, Real.log_div hu0.ne' h1u0.ne']
    field_simp [hu0.ne', h1u0.ne']; ring
  let ψ : ℝ → ℝ := fun u ↦ Real.pi ^ 2 / 6 + (1 / 2 : ℝ) * (Real.log (u / (1 - u))) ^ 2
  have hpsi_deriv : ∀ u ∈ Set.Ioo (0 : ℝ) 1,
      HasDerivAt ψ (Real.log (u / (1 - u)) / (u * (1 - u))) u := by
    intro u hu; have hu0 := hu.1; have h1u := sub_pos.mpr hu.2
    have hlog_d : HasDerivAt (fun t ↦ Real.log (t / (1 - t))) (1 / (u * (1 - u))) u := by
      refine (((Real.hasDerivAt_log hu0.ne').sub
        ((hasDerivAt_one_sub u).log h1u.ne')).congr_of_eventuallyEq ?_).congr_deriv ?_
      · filter_upwards [Ioo_mem_nhds hu0 hu.2] with t ht
        exact Real.log_div ht.1.ne' (sub_pos.mpr ht.2).ne'
      · field_simp [hu0.ne', h1u.ne']; ring
    refine (((hlog_d.pow 2).const_mul (1 / 2 : ℝ)).const_add (Real.pi ^ 2 / 6)).congr_deriv ?_
    rw [Nat.cast_ofNat, show (2 : ℕ) - 1 = 1 by rfl, pow_one]; field_simp [hu0.ne', h1u.ne']
  have hhalf : φ (1 / 2) = ψ (1 / 2) := by
    dsimp [φ, φ₁, ψ]; rw [show (1 / 2 : ℝ) / (1 - 1 / 2) = 1 by norm_num, Real.log_one]
    simp only [zero_pow two_ne_zero, mul_zero, add_zero, show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num]
    rw [← two_mul, setIntegral_congr_fun measurableSet_Ioo
        (fun r _ ↦ show Real.log ((1 - 1 / 2 * r) / (1 / 2 : ℝ)) / (1 - r) =
          Real.log (1 + (1 - r)) / (1 - r) by
            rw [show (1 - 1 / 2 * r) / (1 / 2 : ℝ) = 1 + (1 - r) by ring]),
      (integrableOn_and_integral_one_sub_Ioo (fun u ↦ Real.log (1 + u) / u)).2,
      integral_log_div_one_add]; ring
  have heq_on : EqOn φ ψ (Set.Ioo 0 1) :=
    isOpen_Ioo.eqOn_of_deriv_eq (convex_Ioo 0 1).isPreconnected
      (fun u hu ↦ (hphi_deriv u hu).differentiableAt.differentiableWithinAt)
      (fun u hu ↦ (hpsi_deriv u hu).differentiableAt.differentiableWithinAt)
      (fun u hu ↦ by rw [(hphi_deriv u hu).deriv, (hpsi_deriv u hu).deriv])
      (by norm_num : (1 / 2 : ℝ) ∈ Set.Ioo 0 1) hhalf
  rw [hsplit v hv, heq_on hv]; dsimp [ψ]; ring

/-! ### 2. Weighted Logarithmic-Square Kernel Identity on $(0, 1)$ -/

private noncomputable def cayleyChart (t : ℝ) : ℝ := t / (1 + t)

private lemma cayleyChart_ratio {t : ℝ} (ht : t ∈ Set.Ioi (0 : ℝ)) :
    cayleyChart t / (1 - cayleyChart t) = t := by
  have h1t : 1 + t ≠ 0 := by linarith [show (0 : ℝ) < t from ht]
  dsimp [cayleyChart]; field_simp [h1t]; ring

private lemma integrableOn_and_integral_Ioo_eq_cayleyChart (f : ℝ → ℝ) :
    (IntegrableOn f (Set.Ioo (0 : ℝ) 1) volume ↔
      IntegrableOn (fun t : ℝ ↦ (1 / (1 + t) ^ 2) * f (cayleyChart t))
        (Set.Ioi (0 : ℝ)) volume) ∧
    (∫ v in Set.Ioo (0 : ℝ) 1, f v =
      ∫ t in Set.Ioi (0 : ℝ), (1 / (1 + t) ^ 2) * f (cayleyChart t)) := by
  have himg : cayleyChart '' Set.Ioi (0 : ℝ) = Set.Ioo (0 : ℝ) 1 := by
    ext v; refine ⟨?_, fun hv ↦ ⟨v / (1 - v), div_pos hv.1 (sub_pos.mpr hv.2), by
      have h1v := (sub_pos.mpr hv.2).ne'; dsimp [cayleyChart]; field_simp [h1v]; ring⟩⟩
    rintro ⟨t, ht, rfl⟩; have ht0 : 0 < t := ht
    exact ⟨div_pos ht0 (by linarith), (div_lt_one (by linarith)).mpr (by linarith)⟩
  have hinj : InjOn cayleyChart (Set.Ioi (0 : ℝ)) := fun a ha b hb h ↦ by
    dsimp [cayleyChart] at h
    rw [div_eq_div_iff (by linarith [show (0 : ℝ) < a from ha])
      (by linarith [show (0 : ℝ) < b from hb])] at h; linarith
  have hd : ∀ t ∈ Set.Ioi (0 : ℝ),
      HasDerivWithinAt cayleyChart (1 / (1 + t) ^ 2) (Set.Ioi 0) t := fun t ht ↦ by
    have h1t : 1 + t ≠ 0 := by linarith [show (0 : ℝ) < t from ht]
    exact (((hasDerivAt_id t).div ((hasDerivAt_id t).const_add 1) h1t).congr_deriv
      (by simp only [id_eq]; field_simp [h1t]; ring)).hasDerivWithinAt
  have hsmul : ∀ t ∈ Set.Ioi (0 : ℝ), |1 / (1 + t) ^ 2| • f (cayleyChart t) =
      (1 / (1 + t) ^ 2) * f (cayleyChart t) := fun t (ht : 0 < t) ↦ by
    simp only [smul_eq_mul, abs_of_pos (one_div_pos.mpr (sq_pos_of_pos (by linarith : 0 < 1 + t)))]
  refine ⟨?_, ?_⟩
  · rw [← himg, integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioi hd hinj]
    exact integrableOn_congr_fun hsmul measurableSet_Ioi
  · conv_lhs => rw [← himg]
    rw [integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi hd hinj]
    exact setIntegral_congr_fun measurableSet_Ioi hsmul

private lemma integrableOn_and_integral_inv_one_add_sq_Ioi :
    IntegrableOn (fun t : ℝ ↦ 1 / (1 + t) ^ 2) (Set.Ioi (0 : ℝ)) volume ∧
      ∫ t in Set.Ioi (0 : ℝ), 1 / (1 + t) ^ 2 = 1 := by
  have hv : ∫ v in Set.Ioo (0 : ℝ) 1, (1 : ℝ) = 1 := by
    rw [setIntegral_const, Measure.real, Real.volume_Ioo]; simp
  refine ⟨by simpa using ((integrableOn_and_integral_Ioo_eq_cayleyChart fun _ ↦ (1 : ℝ)).1.mp
      (integrableOn_const (hs := by simp))),
    by simpa using ((integrableOn_and_integral_Ioo_eq_cayleyChart fun _ ↦ (1 : ℝ)).2.symm.trans
      hv)⟩

private lemma integrableOn_and_integral_log_div_one_add_sq_Ioi :
    IntegrableOn (fun t : ℝ ↦ Real.log t / (1 + t) ^ 2) (Set.Ioi (0 : ℝ)) volume ∧
      ∫ t in Set.Ioi (0 : ℝ), Real.log t / (1 + t) ^ 2 = 0 := by
  have hint_l : IntegrableOn (fun v : ℝ ↦ Real.log v) (Set.Ioo (0 : ℝ) 1) volume :=
    (integrableOn_neg_log_pow_mul_pow_Ioo 1 0).1.neg.congr_fun (fun _ _ ↦ by simp) measurableSet_Ioo
  have hval_l : ∫ v in Set.Ioo (0 : ℝ) 1, Real.log v = -1 := by
    have h := (integrableOn_neg_log_pow_mul_pow_Ioo 1 0).2; norm_num [Nat.factorial] at h
    rw [show (∫ v in Set.Ioo (0 : ℝ) 1, Real.log v) = -(∫ v in Set.Ioo (0 : ℝ) 1, -Real.log v) by
      rw [← integral_neg]; exact setIntegral_congr_fun measurableSet_Ioo fun _ _ ↦ by simp, h]
  have h1 := integrableOn_and_integral_one_sub_Ioo (fun v ↦ Real.log v)
  have hcongr_v : EqOn (fun v : ℝ ↦ Real.log (v / (1 - v)))
      (fun v : ℝ ↦ Real.log v - Real.log (1 - v)) (Set.Ioo 0 1) := fun v hv ↦
    Real.log_div hv.1.ne' (sub_pos.mpr hv.2).ne'
  have hcongr_t : EqOn
      (fun t : ℝ ↦ (1 / (1 + t) ^ 2) * Real.log (cayleyChart t / (1 - cayleyChart t)))
      (fun t : ℝ ↦ Real.log t / (1 + t) ^ 2) (Set.Ioi 0) := fun t ht ↦ by
    dsimp only; rw [cayleyChart_ratio ht]; ring
  refine ⟨((integrableOn_and_integral_Ioo_eq_cayleyChart _).1.mp
    ((hint_l.sub (h1.1.mpr hint_l)).congr_fun hcongr_v.symm measurableSet_Ioo)).congr_fun
    hcongr_t measurableSet_Ioi, ?_⟩
  rw [← setIntegral_congr_fun measurableSet_Ioi hcongr_t,
    ← (integrableOn_and_integral_Ioo_eq_cayleyChart (fun v ↦ Real.log (v / (1 - v)))).2,
    setIntegral_congr_fun measurableSet_Ioo hcongr_v, integral_sub hint_l (h1.1.mpr hint_l),
    h1.2, hval_l]; ring

private lemma integrableOn_and_integral_log_sq_div_one_add_sq_Ioi :
    IntegrableOn (fun t : ℝ ↦ (Real.log t) ^ 2 / (1 + t) ^ 2) (Set.Ioi (0 : ℝ)) volume ∧
      ∫ t in Set.Ioi (0 : ℝ), (Real.log t) ^ 2 / (1 + t) ^ 2 = Real.pi ^ 2 / 3 := by
  have hcongr_t : EqOn
      (fun t : ℝ ↦ (1 / (1 + t) ^ 2) * (Real.log (cayleyChart t / (1 - cayleyChart t))) ^ 2)
      (fun t : ℝ ↦ (Real.log t) ^ 2 / (1 + t) ^ 2) (Set.Ioi 0) := fun t ht ↦ by
    dsimp only; rw [cayleyChart_ratio ht]; ring
  refine ⟨((integrableOn_and_integral_Ioo_eq_cayleyChart _).1.mp
      integrableOn_log_ratio_sq_and_integral.1).congr_fun hcongr_t measurableSet_Ioi, ?_⟩
  rw [← setIntegral_congr_fun measurableSet_Ioi hcongr_t,
    ← (integrableOn_and_integral_Ioo_eq_cayleyChart (fun v ↦ (Real.log (v / (1 - v))) ^ 2)).2,
    integrableOn_log_ratio_sq_and_integral.2]

private lemma integrableOn_and_integral_mul_Ioi {s : ℝ} (hs : 0 < s) (g : ℝ → ℝ)
    (hg : IntegrableOn g (Set.Ioi (0 : ℝ)) volume) :
    IntegrableOn (fun t : ℝ ↦ g (s * t)) (Set.Ioi (0 : ℝ)) volume ∧
      ∫ t in Set.Ioi (0 : ℝ), g (s * t) = s⁻¹ * ∫ u in Set.Ioi (0 : ℝ), g u := by
  have himg : (fun t : ℝ ↦ s * t) '' Set.Ioi (0 : ℝ) = Set.Ioi (0 : ℝ) := by
    ext u; refine ⟨?_, fun hu ↦ ⟨u / s, div_pos hu hs, mul_div_cancel₀ u hs.ne'⟩⟩
    rintro ⟨t, ht, rfl⟩; exact mul_pos hs ht
  have hd : ∀ t ∈ Set.Ioi (0 : ℝ), HasDerivWithinAt (fun x : ℝ ↦ s * x) s (Set.Ioi 0) t :=
    fun t _ ↦ (by simpa using (hasDerivAt_id t).const_mul s :
      HasDerivAt (fun x ↦ s * x) s t).hasDerivWithinAt
  have hinj : InjOn (fun t : ℝ ↦ s * t) (Set.Ioi (0 : ℝ)) :=
    fun _ _ _ _ h ↦ mul_left_cancel₀ hs.ne' h
  have h1 : IntegrableOn (fun t : ℝ ↦ s * g (s * t)) (Set.Ioi (0 : ℝ)) volume := by
    rw [← himg] at hg; simpa only [smul_eq_mul, abs_of_pos hs] using
      (integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioi hd hinj (g := g)).mp hg
  refine ⟨IntegrableOn.congr_fun (h1.const_mul s⁻¹) (fun _ _ ↦ by
    rw [← mul_assoc, inv_mul_cancel₀ hs.ne', one_mul]) measurableSet_Ioi, ?_⟩
  conv_rhs => rw [← himg]
  rw [integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi hd hinj, ← integral_const_mul]
  exact setIntegral_congr_fun measurableSet_Ioi fun _ _ ↦ by
    simp only [smul_eq_mul, abs_of_pos hs, ← mul_assoc, inv_mul_cancel₀ hs.ne', one_mul]

private lemma integrableOn_and_integral_log_sq_div_one_add_mul_sq_Ioi {s : ℝ} (hs : 0 < s) :
    IntegrableOn (fun t : ℝ ↦ (Real.log t) ^ 2 / (1 + s * t) ^ 2) (Set.Ioi (0 : ℝ)) volume ∧
      ∫ t in Set.Ioi (0 : ℝ), (Real.log t) ^ 2 / (1 + s * t) ^ 2 =
        (Real.pi ^ 2 / 3 + (Real.log s) ^ 2) / s := by
  have hi2 :=
    integrableOn_and_integral_mul_Ioi hs _ integrableOn_and_integral_log_sq_div_one_add_sq_Ioi.1
  have hi1 :=
    integrableOn_and_integral_mul_Ioi hs _ integrableOn_and_integral_log_div_one_add_sq_Ioi.1
  have hi0 := integrableOn_and_integral_mul_Ioi hs _ integrableOn_and_integral_inv_one_add_sq_Ioi.1
  have hexp : EqOn (fun t : ℝ ↦ (Real.log t) ^ 2 / (1 + s * t) ^ 2)
      (fun t : ℝ ↦ ((Real.log (s * t)) ^ 2 / (1 + s * t) ^ 2 -
        2 * Real.log s * (Real.log (s * t) / (1 + s * t) ^ 2)) +
          (Real.log s) ^ 2 * (1 / (1 + s * t) ^ 2)) (Set.Ioi 0) := fun t ht ↦ by
    dsimp only; rw [Real.log_mul hs.ne' (show (0 : ℝ) < t from ht).ne']; ring
  have hi12 : IntegrableOn (fun t : ℝ ↦ (Real.log (s * t)) ^ 2 / (1 + s * t) ^ 2 -
      2 * Real.log s * (Real.log (s * t) / (1 + s * t) ^ 2)) (Set.Ioi (0 : ℝ)) volume :=
    hi2.1.sub (hi1.1.const_mul (2 * Real.log s))
  refine ⟨IntegrableOn.congr_fun (hi12.add (hi0.1.const_mul ((Real.log s) ^ 2)))
    hexp.symm measurableSet_Ioi, ?_⟩
  rw [setIntegral_congr_fun measurableSet_Ioi hexp,
    integral_add hi12 (hi0.1.const_mul ((Real.log s) ^ 2)),
    integral_sub hi2.1 (hi1.1.const_mul (2 * Real.log s)), integral_const_mul, integral_const_mul,
    hi2.2, hi1.2, hi0.2, integrableOn_and_integral_log_sq_div_one_add_sq_Ioi.2,
    integrableOn_and_integral_log_div_one_add_sq_Ioi.2,
    integrableOn_and_integral_inv_one_add_sq_Ioi.2]; field_simp [hs.ne']; ring

private lemma integrableOn_log_sq_div_prod_linear_Ioi {c : ℝ} (hc0 : 0 < c) (hc1 : c ≤ 1) :
    IntegrableOn (fun t : ℝ ↦ (Real.log t) ^ 2 / ((1 + t) * (1 + c * t)))
      (Set.Ioi (0 : ℝ)) volume := by
  refine (integrableOn_and_integral_log_sq_div_one_add_sq_Ioi.1.const_mul c⁻¹).mono'
    (by fun_prop : Measurable _).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 0 < t)
  have h1t : 0 < 1 + t := by linarith
  have h1ct : 0 < 1 + c * t := by nlinarith
  have hle : c * (1 + t) ≤ 1 + c * t := by nlinarith
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  calc (Real.log t) ^ 2 / ((1 + t) * (1 + c * t))
      ≤ (Real.log t) ^ 2 / ((1 + t) * (c * (1 + t))) := by gcongr
    _ = c⁻¹ * ((Real.log t) ^ 2 / (1 + t) ^ 2) := by field_simp [hc0.ne', h1t.ne']

/-- Exact evaluation of the weighted logarithmic-square integral on $(0, 1)$:
for $c \in (0, 1)$,
$\int_0^1 \frac{\log^2(v/(1 - v))}{1 - (1 - c) v}\,\mathrm{d}v =
\frac{-(\log c)^3 - \pi^2 \log c}{3(1 - c)}$. -/
theorem integral_log_ratio_sq_div_one_sub {c : ℝ} (hc : c ∈ Set.Ioo (0 : ℝ) 1) :
    ∫ v in Set.Ioo (0 : ℝ) 1, (Real.log (v / (1 - v))) ^ 2 / (1 - (1 - c) * v) =
      (-(Real.log c) ^ 3 - Real.pi ^ 2 * Real.log c) / (3 * (1 - c)) := by
  have hcayley : ∀ s : ℝ, 0 < s →
      ∫ v in Set.Ioo (0 : ℝ) 1, (Real.log (v / (1 - v))) ^ 2 / (1 - (1 - s) * v) =
        ∫ t in Set.Ioi (0 : ℝ), (Real.log t) ^ 2 / ((1 + t) * (1 + s * t)) := by
    intro s hs; rw [(integrableOn_and_integral_Ioo_eq_cayleyChart _).2]
    refine setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ ?_
    have h1t : 1 + t ≠ 0 := by linarith [show (0 : ℝ) < t from ht]
    have h1st : 1 + s * t ≠ 0 := by nlinarith [show (0 : ℝ) < t from ht]
    rw [cayleyChart_ratio ht]; dsimp only [cayleyChart]
    rw [show 1 - (1 - s) * (t / (1 + t)) = (1 + s * t) / (1 + t) by field_simp [h1t]; ring]
    field_simp [h1t, h1st]
  let μIoi : Measure ℝ := volume.restrict (Set.Ioi (0 : ℝ))
  let H : ℝ → ℝ → ℝ := fun s t ↦ (Real.log t) ^ 2 * (1 - s) / ((1 + t) * (1 + s * t))
  let F : ℝ → ℝ := fun s ↦ ∫ t, H s t ∂μIoi
  have hH_meas : ∀ s : ℝ, AEStronglyMeasurable (H s) μIoi := fun _ ↦
    (by fun_prop : Measurable _).aestronglyMeasurable
  have hF_deriv : ∀ s ∈ Set.Ioo (0 : ℝ) 1,
      HasDerivAt F (-((Real.pi ^ 2 / 3 + (Real.log s) ^ 2) / s)) s := by
    intro s₀ hs₀; let δ : ℝ := min s₀ (1 - s₀) / 2
    have hδ : 0 < δ := half_pos (lt_min hs₀.1 (sub_pos.mpr hs₀.2))
    have hδ1 : 2 * δ ≤ s₀ := by dsimp [δ]; linarith [min_le_left s₀ (1 - s₀)]
    have hδ_le1 : δ ≤ 1 := by linarith [hs₀.2]
    let H' : ℝ → ℝ → ℝ := fun s t ↦ -((Real.log t) ^ 2 / (1 + s * t) ^ 2)
    have hdiff := hasDerivAt_integral_of_dominated_loc_of_deriv_le (F' := H')
      (Ioo_mem_nhds (sub_lt_self s₀ hδ) (lt_add_of_pos_right s₀ hδ))
      (Eventually.of_forall hH_meas)
      (IntegrableOn.congr_fun
        ((integrableOn_log_sq_div_prod_linear_Ioi hs₀.1 hs₀.2.le).const_mul (1 - s₀))
        (fun _ _ ↦ by dsimp [H]; ring) measurableSet_Ioi)
      (by fun_prop : Measurable _).aestronglyMeasurable
      ?_ (integrableOn_and_integral_log_sq_div_one_add_sq_Ioi.1.const_mul (1 / δ ^ 2)) ?_
    · refine hdiff.2.congr_deriv ?_
      change ∫ t in Set.Ioi (0 : ℝ), -((Real.log t) ^ 2 / (1 + s₀ * t) ^ 2) = _
      rw [integral_neg, (integrableOn_and_integral_log_sq_div_one_add_mul_sq_Ioi hs₀.1).2]
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 0 < t) s hs
      have hδs : δ ≤ s := by linarith [hs.1]
      have hs_pos : 0 < s := by linarith
      have h1t : 0 < 1 + t := by linarith
      have h1st : 0 < 1 + s * t := by nlinarith
      have hle : δ * (1 + t) ≤ 1 + s * t := by nlinarith
      change ‖H' s t‖ ≤ (1 / δ ^ 2) * ((Real.log t) ^ 2 / (1 + t) ^ 2)
      dsimp only [H']; rw [Real.norm_eq_abs, abs_neg, abs_of_nonneg (by positivity)]
      calc (Real.log t) ^ 2 / (1 + s * t) ^ 2
          ≤ (Real.log t) ^ 2 / (δ * (1 + t)) ^ 2 := by gcongr
        _ = (1 / δ ^ 2) * ((Real.log t) ^ 2 / (1 + t) ^ 2) := by field_simp [hδ.ne', h1t.ne']
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 0 < t) s hs
      have hs_pos : 0 < s := by linarith [hs.1]
      have h1t : 0 < 1 + t := by linarith
      have h1st : 0 < 1 + s * t := by nlinarith
      exact (((hasDerivAt_one_sub s).const_mul ((Real.log t) ^ 2)).div
        ((((hasDerivAt_id s).mul_const t).const_add 1).const_mul (1 + t))
        (mul_pos h1t h1st).ne').congr_deriv (by dsimp [H']; field_simp [h1t.ne', h1st.ne']; ring)
  let Φ : ℝ → ℝ := fun s ↦ -(Real.pi ^ 2 / 3) * Real.log s - (1 / 3 : ℝ) * (Real.log s) ^ 3
  have hΦ_deriv : ∀ s ∈ Set.Ioo (0 : ℝ) 1,
      HasDerivAt Φ (-((Real.pi ^ 2 / 3 + (Real.log s) ^ 2) / s)) s := fun s hs ↦ by
    have hd2 : HasDerivAt (fun x : ℝ ↦ (1 / 3 : ℝ) * (Real.log x) ^ 3)
        ((Real.log s) ^ 2 * s⁻¹) s := by
      refine (((Real.hasDerivAt_log hs.1.ne').pow 3).const_mul (1 / 3 : ℝ)).congr_deriv ?_
      simp only [Nat.cast_ofNat, show (3 : ℕ) - 1 = 2 by rfl]; ring
    exact (((Real.hasDerivAt_log hs.1.ne').const_mul (-(Real.pi ^ 2 / 3))).sub hd2).congr_deriv
      (by field_simp [hs.1.ne']; ring)
  have hdiff_const : ∀ s ∈ Set.Ioo (0 : ℝ) 1, F s - Φ s = F (1 / 2) - Φ (1 / 2) :=
    fun s hs ↦ isOpen_Ioo.eqOn_of_deriv_eq (convex_Ioo 0 1).isPreconnected
      (fun u hu ↦ ((hF_deriv u hu).sub (hΦ_deriv u hu)).differentiableAt.differentiableWithinAt)
      (fun u _ ↦
        (hasDerivAt_const u (F (1 / 2) - Φ (1 / 2))).differentiableAt.differentiableWithinAt)
      (fun u hu ↦ by
        rw [((hF_deriv u hu).sub (hΦ_deriv u hu)).deriv, sub_self,
          (hasDerivAt_const u (F (1 / 2) - Φ (1 / 2))).deriv])
      (by norm_num : (1 / 2 : ℝ) ∈ Set.Ioo 0 1) rfl hs
  let seq : ℕ → ℝ := fun k ↦ 1 - 1 / ((k : ℝ) + 2)
  have hseq_mem : ∀ k : ℕ, seq k ∈ Set.Ioo (0 : ℝ) 1 := fun k ↦
    ⟨by dsimp [seq]; rw [sub_pos, div_lt_one (by positivity)]; linarith,
      by dsimp [seq]; linarith [show (0 : ℝ) < 1 / ((k : ℝ) + 2) by positivity]⟩
  have hseq_tendsto : Tendsto seq atTop (𝓝 (1 : ℝ)) := by
    have h0 : Tendsto (fun k : ℕ ↦ 1 / ((k : ℝ) + 2)) atTop (𝓝 0) := by
      simpa [Function.comp_def, Nat.cast_add, Nat.cast_one, add_assoc, one_add_one_eq_two] using
        (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp (tendsto_add_atTop_nat 1)
    simpa [seq] using tendsto_const_nhds.sub h0
  have hΦ_tendsto : Tendsto (fun k : ℕ ↦ Φ (seq k)) atTop (𝓝 0) := by
    have hcont : ContinuousAt Φ 1 :=
      (continuousAt_const.mul (Real.continuousAt_log one_ne_zero)).sub
        (continuousAt_const.mul ((Real.continuousAt_log one_ne_zero).pow 3))
    rw [← (by simp [Φ] : Φ 1 = 0)]
    exact (hcont.tendsto.comp hseq_tendsto : Tendsto (Φ ∘ seq) atTop (𝓝 (Φ 1)))
  have hF_tendsto : Tendsto (fun k : ℕ ↦ F (seq k)) atTop (𝓝 0) := by
    rw [← integral_zero ℝ ℝ]
    refine tendsto_integral_of_dominated_convergence
      (fun t : ℝ ↦ 2 * ((Real.log t) ^ 2 / (1 + t) ^ 2)) (fun k ↦ hH_meas (seq k))
      (integrableOn_and_integral_log_sq_div_one_add_sq_Ioi.1.const_mul 2) (fun k ↦ ?_) ?_
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 0 < t)
      have hs0 := (hseq_mem k).1; have hs1 := (hseq_mem k).2
      have hsh : (1 / 2 : ℝ) ≤ seq k := by
        dsimp [seq]; linarith [one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 2)
          (by linarith [Nat.cast_nonneg (α := ℝ) k] : (2 : ℝ) ≤ (k : ℝ) + 2)]
      have h1t : 0 < 1 + t := by linarith
      have h1st : 0 < 1 + seq k * t := by nlinarith
      have hden : (1 / 2 : ℝ) * (1 + t) ≤ 1 + seq k * t := by nlinarith
      dsimp only [H]; rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      calc (Real.log t) ^ 2 * (1 - seq k) / ((1 + t) * (1 + seq k * t))
          ≤ (Real.log t) ^ 2 * 1 / ((1 + t) * ((1 / 2 : ℝ) * (1 + t))) := by gcongr; linarith
        _ = 2 * ((Real.log t) ^ 2 / (1 + t) ^ 2) := by field_simp [h1t.ne']
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 0 < t)
      have h1t : 0 < 1 + t := by linarith
      dsimp only [H]
      have hlim : Tendsto (fun k ↦ (Real.log t) ^ 2 * (1 - seq k) / ((1 + t) * (1 + seq k * t)))
          atTop (𝓝 ((Real.log t) ^ 2 * (1 - 1) / ((1 + t) * (1 + 1 * t)))) :=
        Tendsto.div (tendsto_const_nhds.mul (tendsto_const_nhds.sub hseq_tendsto))
          (tendsto_const_nhds.mul (tendsto_const_nhds.add (hseq_tendsto.mul tendsto_const_nhds)))
          (by positivity : 0 < (1 + t) * (1 + 1 * t)).ne'
      simpa only [sub_self, mul_zero, one_mul, zero_div] using hlim
  have hC0 : F (1 / 2) - Φ (1 / 2) = 0 := by
    have hlim_diff := hF_tendsto.sub hΦ_tendsto
    simp_rw [fun k ↦ hdiff_const (seq k) (hseq_mem k)] at hlim_diff
    rw [sub_zero] at hlim_diff; exact tendsto_nhds_unique tendsto_const_nhds hlim_diff
  have h1c : 1 - c ≠ 0 := (sub_pos.mpr hc.2).ne'
  have hpull : F c = (1 - c) *
      ∫ t in Set.Ioi (0 : ℝ), (Real.log t) ^ 2 / ((1 + t) * (1 + c * t)) := by
    dsimp [F, H]; rw [← integral_const_mul]
    exact setIntegral_congr_fun measurableSet_Ioi fun _ _ ↦ by ring
  rw [hcayley c hc.1]
  have hsolve : ∫ t in Set.Ioi (0 : ℝ), (Real.log t) ^ 2 / ((1 + t) * (1 + c * t)) =
      Φ c / (1 - c) := by rw [eq_div_iff h1c, mul_comm, ← hpull]; linarith [hdiff_const c hc]
  rw [hsolve]; dsimp [Φ]; field_simp [h1c]; ring


end Papers.arxiv_2101_11396

module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: James David Nixon, "A Family of Bounded and
   Analytic Hyper-Operators", arXiv:2106.03935, https://arxiv.org/abs/2106.03935. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2106_03935.Defs

import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.Complex.TaylorSeries
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Papers.arxiv_2106_03935.GammaResidues
import TauCeti.Analysis.SpecialFunctions.Pow.Complex

/-!
# Euler's Analytic Continuation for Ray Differintegrals (`arXiv:2106.03935v1`, Section 2)

This module formalizes Euler's analytic continuation theorem (`thmEUL`) from Section 2 of James
David Nixon, *A Family of Bounded and Analytic Hyper-Operators* (`arXiv:2106.03935v1`), exhibiting
two counterexamples to the literal statement and proving the repaired identity and meromorphic
continuation to `{z : ℂ | z.re < 1}` under standard Lean axioms.

## Main declarations

* `exp_neg_literalInS`, `exp_neg_not_integrableOn_reflected`,
  `exp_neg_not_integrableOn_rayIntegral`, `eul_literal_S_counterexample`: counterexample showing
  `LiteralInS` does not imply integrability of `f (w - t * c)`.
* `exp_neg_sq_literalInS`, `exp_neg_sq_reflectedInS`, `eul_literal_sum_counterexample`:
  counterexample along `c = 2` showing the omitted `γ(1)^z` factor renders the literal series
  equality false.
* `eul_split_integral_eq`, `eul_tail_integrableOn`, `eul_repaired_eq`,
  `eul_repaired_eq_of_reflectedInS`: sharp repaired continuation identities for `0 < z.re ≤ 1`.
* `rayIntegralContinuation`, `eul_splitSum_differentiableOn`, `eul_tail_differentiableOn`,
  `rayIntegralContinuation_eq_rayIntegral`, `eul_analyticContinuation_tendsto_neg_nat`,
  `eul_analyticContinuation_differentiableOn`: analytic continuation across `{z : ℂ | z.re < 1}`
  removing the simple poles at nonpositive integers.

## Source correspondence

* `arXiv:2106.03935v1`, Section 2 (`main.tex` lines 136–168): `\label{thmEUL}`.

* `thmEUL` (`main.tex:137-156`) uses `LiteralInS` instead of `ReflectedInS` and omits `γ(1)^z` in
  the local series; both discrepancies are exhibited and repaired.
-/

public section

open Filter Set Topology MeasureTheory
open scoped Real

namespace Papers.arxiv_2106_03935

private lemma ofReal_mul_cpow_of_pos {t : ℝ} (ht : 0 < t) (c s : ℂ) :
    ((t : ℂ) * c) ^ s = (t : ℂ) ^ s * c ^ s :=
  TauCeti.ofReal_mul_cpow ht.le c s

private lemma cpow_sub_one_mul_self {c : ℂ} (hc : c ≠ 0) (z : ℂ) : c ^ (z - 1) * c = c ^ z := by
  nth_rw 2 [← Complex.cpow_one c]; rw [← Complex.cpow_add _ _ hc, sub_add_cancel]

private lemma mem_nhds_re_lt {a : ℝ} (z : ℂ) (hz : z.re < a) : {w : ℂ | w.re < a} ∈ 𝓝 z :=
  (isOpen_lt Complex.continuous_re continuous_const).mem_nhds hz

private lemma log_ofReal_mul {t : ℝ} (ht : 0 < t) {c : ℂ} (hc : c ≠ 0) :
    Complex.log ((t : ℂ) * c) = (Real.log t : ℂ) + Complex.log c := by
  refine Complex.ext ?_ ?_ <;>
    simp [Complex.log_re, Complex.log_im, Complex.norm_real, Real.norm_of_nonneg ht.le,
      Real.log_mul ht.ne' (norm_pos_iff.mpr hc).ne', Complex.arg_real_mul _ ht]

private lemma continuousOn_mul_cpow_Ioi (c s : ℂ) :
    ContinuousOn (fun t : ℝ ↦ ((t : ℂ) * c) ^ s) (Set.Ioi 0) :=
  continuousOn_of_forall_continuousAt fun _ (ht : 0 < _) ↦
    ((Complex.continuousAt_ofReal_cpow_const _ _ (Or.inr ht.ne')).mul continuousAt_const).congr
      (eventually_of_mem (Ioi_mem_nhds ht) fun _ h ↦ (ofReal_mul_cpow_of_pos h c s).symm)

private lemma not_integrableOn_Ioi_of_one_le {a : ℝ} {f : ℝ → ℂ}
    (h : ∀ t ∈ Set.Ioi a, (1 : ℝ) ≤ ‖f t‖) : ¬ IntegrableOn f (Set.Ioi a) := by
  intro hint
  have h1 : IntegrableOn (fun _ : ℝ ↦ (1 : ℝ)) (Set.Ioi a) := hint.norm.mono' (by fun_prop)
    (by filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht; simpa using h t ht)
  rw [integrableOn_const_iff] at h1
  exact h1.elim (fun h0 ↦ by norm_num at h0) fun hlt ↦ (Real.volume_Ioi.symm.trans_lt hlt).false

/-- `f(w) = exp(-w)` belongs to `LiteralInS (π / 4)`. -/
theorem exp_neg_literalInS : LiteralInS (Real.pi / 4) (fun w : ℂ ↦ Complex.exp (-w)) := by
  rw [literalInS_iff]; refine ⟨by fun_prop, fun φ hφ ↦ ?_⟩
  have h := abs_lt.mp hφ
  have hcos : 0 < Real.cos φ :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  have hcont : Continuous (fun t : ℝ ↦ Complex.exp (-rayPoint φ t)) := by
    simp_rw [rayPoint_apply]; fun_prop
  refine (integrableOn_exp_mul_Ioi (a := -Real.cos φ) (neg_lt_zero.mpr hcos) 0).mono'
    hcont.aestronglyMeasurable.restrict ?_
  filter_upwards with t
  rw [Complex.norm_exp, rayPoint_apply]
  simp [Complex.exp_ofReal_mul_I_re, mul_comm t]

/-- Along `φ = 0`, `t ↦ exp(-(-rayPoint 0 t))` (`= exp t`) is not integrable on `(0, ∞)`. -/
theorem exp_neg_not_integrableOn_reflected :
    ¬ IntegrableOn (fun t : ℝ ↦ Complex.exp (-(-rayPoint 0 t))) (Set.Ioi 0) :=
  not_integrableOn_Ioi_of_one_le fun t (ht : 0 < t) ↦ by
    simpa [rayPoint_apply] using Real.one_le_exp ht.le

/-- Along `φ = 0` at `w = 0` and `z = 1 / 2`, the ray-differintegral integrand of `f(w) = exp(-w)`
is not integrable on `(0, ∞)`. -/
theorem exp_neg_not_integrableOn_rayIntegral :
    ¬ IntegrableOn (fun t : ℝ ↦
      Complex.exp (-(0 - (t : ℂ) * rayPoint 0 1)) *
        ((t : ℂ) * rayPoint 0 1) ^ ((1 / 2 : ℂ) - 1) * rayPoint 0 1) (Set.Ioi 0) := by
  intro hint
  refine not_integrableOn_Ioi_of_one_le (a := 1) (fun t (ht1 : 1 < t) ↦ ?_)
    (hint.mono_set (Set.Ioi_subset_Ioi zero_le_one))
  have ht0 : 0 < t := zero_lt_one.trans ht1
  rw [show rayPoint 0 1 = 1 by simp [rayPoint_apply], mul_one, zero_sub, neg_neg, mul_one,
    norm_mul, Complex.norm_exp, Complex.ofReal_re, Complex.norm_cpow_eq_rpow_re_of_pos ht0,
    show ((1 / 2 : ℂ) - 1).re = -(1 / 2 : ℝ) by norm_num]
  have hrt : t ^ (1 / 2 : ℝ) ≤ t := by
    simpa using Real.rpow_le_rpow_of_exponent_le ht1.le (by norm_num : (1 / 2 : ℝ) ≤ 1)
  have hexp : t ^ (1 / 2 : ℝ) ≤ Real.exp t :=
    hrt.trans ((le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp t))
  calc (1 : ℝ) = t ^ (1 / 2 : ℝ) * t ^ (-(1 / 2 : ℝ)) := by rw [← Real.rpow_add ht0]; norm_num
    _ ≤ Real.exp t * t ^ (-(1 / 2 : ℝ)) :=
        mul_le_mul_of_nonneg_right hexp (Real.rpow_nonneg ht0.le _)

/-- Counterexample showing `LiteralInS` does not imply `ReflectedInS`: `f(w) = exp(-w)` lies in
`LiteralInS (π / 4)` while failing `ReflectedInS (π / 4)`. -/
theorem eul_literal_S_counterexample :
    ∃ θ : ℝ, 0 < θ ∧ ∃ f : ℂ → ℂ, LiteralInS θ f ∧ ¬ ReflectedInS θ f :=
  ⟨Real.pi / 4, by positivity, fun w ↦ Complex.exp (-w), exp_neg_literalInS, fun h ↦
    exp_neg_not_integrableOn_reflected ((reflectedInS_iff.mp h).2 0 (by rw [abs_zero]; positivity))⟩

/-- `f(w) = exp(-w ^ 2)` belongs to `LiteralInS (π / 8)`. -/
theorem exp_neg_sq_literalInS : LiteralInS (Real.pi / 8) (fun w : ℂ ↦ Complex.exp (-w ^ 2)) := by
  rw [literalInS_iff]; refine ⟨by fun_prop, fun φ hφ ↦ ?_⟩
  have h := abs_lt.mp hφ
  have hcos : 0 < Real.cos (2 * φ) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  have hcont : Continuous (fun t : ℝ ↦ Complex.exp (-rayPoint φ t ^ 2)) := by
    simp_rw [rayPoint_apply]; fun_prop
  refine (integrable_exp_neg_mul_sq hcos).integrableOn (s := Set.Ioi 0) |>.mono'
    hcont.aestronglyMeasurable.restrict ?_
  filter_upwards with t
  have hsq : ((t : ℂ) * Complex.exp ((φ : ℂ) * Complex.I)) ^ 2 =
      ((t ^ 2 : ℝ) : ℂ) * Complex.exp (((2 * φ : ℝ) : ℂ) * Complex.I) := by
    rw [mul_pow, ← Complex.exp_nat_mul]; push_cast; ring_nf
  rw [Complex.norm_exp, rayPoint_apply, hsq, Complex.neg_re, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, Complex.exp_ofReal_mul_I_re, zero_mul, sub_zero, neg_mul]
  ring_nf; rfl

/-- `f(w) = exp(-w ^ 2)` belongs to `ReflectedInS (π / 8)`. -/
theorem exp_neg_sq_reflectedInS :
    ReflectedInS (Real.pi / 8) (fun w : ℂ ↦ Complex.exp (-w ^ 2)) := by
  have h := literalInS_iff.mp exp_neg_sq_literalInS
  exact reflectedInS_iff.mpr ⟨h.1, fun φ hφ ↦ by simpa only [neg_sq] using h.2 φ hφ⟩

private lemma summable_norm_taylorTerm {f : ℂ → ℂ} (hf : Differentiable ℂ f) (w c : ℂ) :
    Summable (fun n : ℕ ↦ ‖iteratedDeriv n f w * (-c) ^ n / (n.factorial : ℂ)‖) := by
  by_cases hc : c = 0
  · subst hc; exact summable_of_ne_finset_zero (s := {0}) fun n hn ↦ by
      simp [Finset.mem_singleton.not.mp hn]
  have hlim : Tendsto (fun n : ℕ ↦
      ((n.factorial : ℂ)⁻¹ • (w - 2 * c - w) ^ n • iteratedDeriv n f w)) atTop (𝓝 0) := by
    rw [← Nat.cofinite_eq_atTop]
    exact (Complex.hasSum_taylorSeries_of_entire hf w (w - 2 * c)).summable.tendsto_cofinite_zero
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hlim 1 one_pos
  refine Summable.of_norm_bounded_eventually (summable_geometric_of_lt_one (by norm_num)
    (by norm_num : (1 / 2 : ℝ) < 1)) ?_
  rw [Nat.cofinite_eq_atTop]; filter_upwards [eventually_ge_atTop N] with n hn
  have hlt := hN n hn
  rw [dist_zero_right, smul_eq_mul, smul_eq_mul, show w - 2 * c - w = -2 * c by ring,
    ← mul_assoc] at hlt
  have hsplit : (n.factorial : ℂ)⁻¹ * (-2 * c) ^ n * iteratedDeriv n f w =
      (iteratedDeriv n f w * (-c) ^ n / (n.factorial : ℂ)) * (2 : ℂ) ^ n := by
    rw [div_eq_mul_inv, show (-2 * c) ^ n = (2 : ℂ) ^ n * (-c) ^ n by
      rw [← mul_pow]; congr 1; ring]; ring
  rw [Real.norm_of_nonneg (norm_nonneg _),
    show ‖iteratedDeriv n f w * (-c) ^ n / (n.factorial : ℂ)‖ =
      ‖(n.factorial : ℂ)⁻¹ * (-2 * c) ^ n * iteratedDeriv n f w‖ * (1 / 2 : ℝ) ^ n by
    rw [hsplit, norm_mul, Complex.norm_pow, Complex.norm_ofNat, mul_assoc, ← mul_pow]; norm_num]
  exact mul_le_of_le_one_left (by positivity) hlt.le

private lemma summable_splitSum_term {f : ℂ → ℂ} (hf : Differentiable ℂ f) (w c z : ℂ) :
    Summable (fun n : ℕ ↦
      iteratedDeriv n f w * (-c) ^ n / ((n.factorial : ℂ) * ((n : ℂ) + z))) := by
  obtain ⟨N, hN⟩ := exists_nat_gt (‖z‖ + 1)
  refine Summable.of_norm_bounded_eventually (summable_norm_taylorTerm hf w c) ?_
  rw [Nat.cofinite_eq_atTop]; filter_upwards [eventually_ge_atTop N] with n hn
  have hgt : ‖z‖ + 1 < (n : ℝ) := hN.trans_le (by exact_mod_cast hn)
  have htri := norm_sub_norm_le (n : ℂ) (-z)
  rw [sub_neg_eq_add, norm_neg, Complex.norm_natCast] at htri
  rw [← div_div, norm_div]; exact div_le_self (norm_nonneg _) (by linarith)

private lemma eul_split_integrableOn {f : ℂ → ℂ} (hf : Differentiable ℂ f) {c z : ℂ}
    (hc : c ≠ 0) (hz : 0 < z.re) (w : ℂ) :
    IntegrableOn (fun t : ℝ ↦ f (w - (t : ℂ) * c) * ((t : ℂ) * c) ^ (z - 1) * c) (Set.Ioc 0 1) := by
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn
    (hf.continuous.comp (by fun_prop : Continuous fun t : ℝ ↦ w - (t : ℂ) * c)).continuousOn
  refine ((intervalIntegral.intervalIntegrable_rpow'
    (by linarith : (-1 : ℝ) < z.re - 1)).1.const_mul (M * ‖c ^ z‖)).mono'
    ((((hf.continuous.comp (by fun_prop)).continuousOn.mul
      ((continuousOn_mul_cpow_Ioi c (z - 1)).mono fun _ (h : _ ∈ Set.Ioc (0 : ℝ) 1) ↦ h.1)).mul
      continuousOn_const).aestronglyMeasurable measurableSet_Ioc) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
  rw [mul_assoc, ofReal_mul_cpow_of_pos ht.1, mul_assoc, cpow_sub_one_mul_self hc, norm_mul,
    norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos ht.1, show (z - 1).re = z.re - 1 by simp]
  exact le_trans (mul_le_mul_of_nonneg_right (hM t ⟨ht.1.le, ht.2⟩)
    (mul_nonneg (Real.rpow_nonneg ht.1.le _) (norm_nonneg _))) (le_of_eq (by ring))

/-- Repaired local split integral for Euler's continuation: for any entire `f`, `c ≠ 0`, and
`0 < z.re`,
`∫ t in Set.Ioc 0 1, f (w - t * c) * (t * c) ^ (z - 1) * c = rayIntegralSplitSum c z f w`. -/
theorem eul_split_integral_eq {f : ℂ → ℂ} (hf : Differentiable ℂ f) {c z : ℂ}
    (hc : c ≠ 0) (hz : 0 < z.re) (w : ℂ) :
    (∫ t : ℝ in Set.Ioc 0 1, f (w - (t : ℂ) * c) * ((t : ℂ) * c) ^ (z - 1) * c) =
      rayIntegralSplitSum c z f w := by
  let a : ℕ → ℂ := fun n ↦ iteratedDeriv n f w * (-c) ^ n / (n.factorial : ℂ)
  let g : ℕ → ℝ → ℂ := fun n t ↦ a n * c ^ z * (t : ℂ) ^ ((n : ℂ) + z - 1)
  have hterm : ∀ t ∈ Set.Ioc (0 : ℝ) 1,
      HasSum (fun n : ℕ ↦ g n t) (f (w - (t : ℂ) * c) * ((t : ℂ) * c) ^ (z - 1) * c) := by
    intro t ht; have htc0 : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht.1.ne'; rw [mul_assoc]
    refine ((Complex.hasSum_taylorSeries_of_entire hf w (w - (t : ℂ) * c)).mul_right
      (((t : ℂ) * c) ^ (z - 1) * c)).congr_fun fun n ↦ ?_
    dsimp only [g, a]
    rw [smul_eq_mul, smul_eq_mul, show w - (t : ℂ) * c - w = (t : ℂ) * (-c) by ring, mul_pow,
      ← Complex.cpow_natCast (t : ℂ) n, ofReal_mul_cpow_of_pos ht.1, mul_assoc ((t : ℂ) ^ (z - 1)),
      cpow_sub_one_mul_self hc, div_eq_mul_inv, show (n : ℂ) + z - 1 = (n : ℂ) + (z - 1) by ring,
      Complex.cpow_add _ _ htc0]; ring
  have hmeas : ∀ n : ℕ, AEStronglyMeasurable (g n) (volume.restrict (Set.Ioc 0 1)) := fun n ↦
    ((continuousOn_const (s := Set.Ioc (0 : ℝ) 1)).mul
      (continuousOn_of_forall_continuousAt fun _ ht ↦
        Complex.continuousAt_ofReal_cpow_const _ _ (Or.inr ht.1.ne'))).aestronglyMeasurable
      measurableSet_Ioc
  have hnorm_g : ∀ (n : ℕ) {t : ℝ}, 0 < t →
      ‖g n t‖ = ‖a n * c ^ z‖ * t ^ ((n : ℝ) + z.re - 1) :=
    fun n {_} ht ↦ by simp [g, Complex.norm_cpow_eq_rpow_re_of_pos ht]
  have htsum_ne_top : (∑' n : ℕ, ∫⁻ t : ℝ in Set.Ioc 0 1, ‖g n t‖ₑ) ≠ ⊤ := by
    have hs : Summable (fun n : ℕ ↦ ‖a n * c ^ z‖ * (z.re)⁻¹) := by
      simpa only [norm_mul] using
        ((summable_norm_taylorTerm hf w c).mul_right (‖c ^ z‖ * (z.re)⁻¹)).congr fun n ↦ by ring
    refine ne_top_of_le_ne_top (by
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity) hs]; exact ENNReal.ofReal_ne_top)
      (tsum_le_tsum fun n ↦ ?_)
    have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    have hr_gt : (-1 : ℝ) < (n : ℝ) + z.re - 1 := by linarith
    have hint_g : IntegrableOn (g n) (Set.Ioc 0 1) :=
      ((intervalIntegral.intervalIntegrable_rpow' hr_gt).1.const_mul ‖a n * c ^ z‖).mono'
        (hmeas n) (by
          filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht; rw [hnorm_g n ht.1])
    rw [← ofReal_integral_norm_eq_lintegral_eNorm hint_g]; refine ENNReal.ofReal_le_ofReal ?_
    rw [setIntegral_congr_fun measurableSet_Ioc fun t ht ↦ hnorm_g n ht.1, integral_const_mul,
      ← intervalIntegral.integral_of_le zero_le_one, integral_rpow (Or.inl hr_gt),
      Real.one_rpow, Real.zero_rpow (by linarith), sub_zero,
      show (n : ℝ) + z.re - 1 + 1 = (n : ℝ) + z.re by ring, one_div]
    exact mul_le_mul_of_nonneg_left (inv_anti₀ hz (by linarith)) (norm_nonneg _)
  rw [setIntegral_congr_fun measurableSet_Ioc fun t ht ↦ (hterm t ht).tsum_eq.symm,
    MeasureTheory.integral_tsum hmeas htsum_ne_top]
  have hterm_int : ∀ n : ℕ, (∫ t : ℝ in Set.Ioc 0 1, g n t) = a n * c ^ z * ((n : ℂ) + z)⁻¹ := by
    intro n; have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n; dsimp only [g]
    rw [integral_const_mul, ← intervalIntegral.integral_of_le zero_le_one,
      integral_cpow (Or.inl (by simp; linarith))]
    have hne : ((n : ℂ) + z - 1 + 1) ≠ 0 := fun h0 ↦ by
      have hre := congrArg Complex.re h0; simp at hre; linarith
    rw [Complex.ofReal_one, Complex.one_cpow, Complex.ofReal_zero, Complex.zero_cpow hne,
      sub_zero, one_div]; ring_nf
  simp_rw [hterm_int]; rw [rayIntegralSplitSum_def, ← tsum_mul_left]
  exact tsum_congr fun n ↦ by dsimp only [a]; rw [div_eq_mul_inv, div_eq_mul_inv, mul_inv]; ring

/-- Tail integrability on `(1, ∞)` for `z.re ≤ 1` whenever `t ↦ f (w - t * c)` is integrable
on `(0, ∞)`. -/
theorem eul_tail_integrableOn {f : ℂ → ℂ} (hf : Differentiable ℂ f) {c z : ℂ}
    (hc : c ≠ 0) (hz : z.re ≤ 1) (w : ℂ)
    (hInt : IntegrableOn (fun t : ℝ ↦ f (w - (t : ℂ) * c)) (Set.Ioi 0)) :
    IntegrableOn (fun t : ℝ ↦ f (w - (t : ℂ) * c) * ((t : ℂ) * c) ^ (z - 1) * c) (Set.Ioi 1) := by
  have hmeas : AEStronglyMeasurable
      (fun t : ℝ ↦ f (w - (t : ℂ) * c) * ((t : ℂ) * c) ^ (z - 1) * c)
      (volume.restrict (Set.Ioi 1)) :=
    (((hf.continuous.comp (by fun_prop)).continuousOn.mul
      ((continuousOn_mul_cpow_Ioi c (z - 1)).mono fun _ h ↦ zero_lt_one.trans h)).mul
      continuousOn_const).aestronglyMeasurable measurableSet_Ioi
  refine ((hInt.mono_set (Set.Ioi_subset_Ioi zero_le_one)).norm.const_mul ‖c ^ z‖).mono' hmeas ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht1 : 1 < t)
  have ht0 : 0 < t := zero_lt_one.trans ht1
  rw [mul_assoc, ofReal_mul_cpow_of_pos ht0, mul_assoc, cpow_sub_one_mul_self hc, norm_mul,
    norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos ht0]
  have hrpow : t ^ (z - 1).re ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos ht1.le (by simp [hz])
  exact le_trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hrpow (norm_nonneg _))
    (norm_nonneg _)) (le_of_eq (by ring))

/-- Repaired Euler continuation identity on `0 < z.re ≤ 1`:
`Gamma z * rayIntegral c z f w = rayIntegralSplitSum c z f w + rayIntegralTail c z f w`. -/
theorem eul_repaired_eq {f : ℂ → ℂ} (hf : Differentiable ℂ f) {c z : ℂ}
    (hc : c ≠ 0) (hz0 : 0 < z.re) (hz1 : z.re ≤ 1) (w : ℂ)
    (hInt : IntegrableOn (fun t : ℝ ↦ f (w - (t : ℂ) * c)) (Set.Ioi 0)) :
    Complex.Gamma z * rayIntegral c z f w =
      rayIntegralSplitSum c z f w + rayIntegralTail c z f w := by
  rw [rayIntegral_def, ← mul_assoc, mul_inv_cancel₀ (Complex.Gamma_ne_zero_of_re_pos hz0), one_mul,
    ← Set.Ioc_union_Ioi_eq_Ioi (a := (0 : ℝ)) (b := 1) zero_le_one,
    MeasureTheory.setIntegral_union Set.Ioc_disjoint_Ioi_same measurableSet_Ioi
      (eul_split_integrableOn hf hc hz0 w) (eul_tail_integrableOn hf hc hz1 w hInt),
    eul_split_integral_eq hf hc hz0 w, rayIntegralTail_def]

/-- Repaired Euler continuation identity at `w = 0` from `ReflectedInS θ f`. -/
theorem eul_repaired_eq_of_reflectedInS {θ : ℝ} {f : ℂ → ℂ} (hf : ReflectedInS θ f)
    {φ : ℝ} (hφ : |φ| < θ) {z : ℂ} (hz0 : 0 < z.re) (hz1 : z.re ≤ 1) :
    Complex.Gamma z * rayIntegral (rayPoint φ 1) z f 0 =
      rayIntegralSplitSum (rayPoint φ 1) z f 0 + rayIntegralTail (rayPoint φ 1) z f 0 := by
  have hc : rayPoint φ 1 ≠ 0 := by
    rw [rayPoint_apply, Complex.ofReal_one, one_mul]; exact Complex.exp_ne_zero _
  have hrf := reflectedInS_iff.mp hf
  exact eul_repaired_eq hrf.1 hc hz0 hz1 0 ((hrf.2 φ hφ).congr_fun
    (fun t _ ↦ by simp only [zero_sub, rayPoint_apply, Complex.ofReal_one, one_mul])
    measurableSet_Ioi)

/-- Counterexample showing the literal Euler continuation formula omitting `c ^ z` is false for
`f(w) = exp(-w^2)` along the ray `c = 2` at `z = 1 / 2`, `w = 0`. -/
theorem eul_literal_sum_counterexample :
    let f : ℂ → ℂ := fun w ↦ Complex.exp (-w ^ 2)
    LiteralInS (Real.pi / 8) f ∧ ReflectedInS (Real.pi / 8) f ∧
      Complex.Gamma (1 / 2) * rayIntegral 2 (1 / 2) f 0 ≠
        rayIntegralLiteralSum 2 (1 / 2) f 0 + rayIntegralTail 2 (1 / 2) f 0 := by
  intro f; refine ⟨exp_neg_sq_literalInS, exp_neg_sq_reflectedInS, ?_⟩
  have hf_diff : Differentiable ℂ f := by dsimp only [f]; fun_prop
  have hInt : IntegrableOn (fun t : ℝ ↦ f (0 - (t : ℂ) * 2)) (Set.Ioi 0) :=
    ((integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 4)).integrableOn
      (s := Set.Ioi 0)).mono' (hf_diff.continuous.comp (by fun_prop)).aestronglyMeasurable.restrict
      (Filter.Eventually.of_forall fun t ↦ by
        dsimp only [f]; rw [show -(0 - (t : ℂ) * 2) ^ 2 = ((-4 * t ^ 2 : ℝ) : ℂ) by
          push_cast; ring, Complex.norm_exp, Complex.ofReal_re])
  rw [eul_repaired_eq hf_diff (by norm_num) (by norm_num) (by norm_num) 0 hInt]
  have hsplit_eq : rayIntegralSplitSum 2 (1 / 2) f 0 =
      (2 : ℂ) ^ (1 / 2 : ℂ) * rayIntegralLiteralSum 2 (1 / 2) f 0 := by
    rw [rayIntegralSplitSum_def, rayIntegralLiteralSum_def]
  have hlit_ne : rayIntegralLiteralSum 2 (1 / 2) f 0 ≠ 0 := fun h0 ↦ by
    have hs0 : rayIntegralSplitSum 2 (1 / 2) f 0 = 0 := by rw [hsplit_eq, h0, mul_zero]
    rw [← eul_split_integral_eq hf_diff (by norm_num) (by norm_num) 0] at hs0
    have hint := eul_split_integrableOn hf_diff (c := 2) (z := 1 / 2) (by norm_num) (by norm_num) 0
    have hre0 : ∫ t : ℝ in Set.Ioc 0 1,
        (f (0 - (t : ℂ) * 2) * ((t : ℂ) * 2) ^ ((1 / 2 : ℂ) - 1) * 2).re = 0 := by
      have hcomm := Complex.reCLM.integral_comp_comm hint
      rw [hs0, map_zero] at hcomm
      simpa using hcomm
    have hset_le : ∫ _ : ℝ in Set.Ioc (0 : ℝ) 1, Real.exp (-4) * (2 : ℝ) ^ (-(1 / 2 : ℝ)) * 2 ≤
        ∫ t : ℝ in Set.Ioc 0 1,
          (f (0 - (t : ℂ) * 2) * ((t : ℂ) * 2) ^ ((1 / 2 : ℂ) - 1) * 2).re := by
      refine setIntegral_mono_ae_restrict (integrableOn_const (by simp))
        (Complex.reCLM.integrable_comp hint) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
      have hreal : f (0 - (t : ℂ) * 2) * ((t : ℂ) * 2) ^ ((1 / 2 : ℂ) - 1) * 2 =
          ((Real.exp (-4 * t ^ 2) * (2 * t) ^ (-(1 / 2 : ℝ)) * 2 : ℝ) : ℂ) := by
        dsimp only [f]
        rw [show -(0 - (t : ℂ) * 2) ^ 2 = ((-4 * t ^ 2 : ℝ) : ℂ) by push_cast; ring,
          ← Complex.ofReal_exp, show (t : ℂ) * 2 = ((2 * t : ℝ) : ℂ) by push_cast; ring,
          show (1 / 2 : ℂ) - 1 = ((-(1 / 2 : ℝ) : ℝ) : ℂ) by push_cast; norm_num,
          ← Complex.ofReal_cpow (by linarith [ht.1] : 0 ≤ 2 * t)]; push_cast; rfl
      rw [hreal, Complex.ofReal_re]
      exact mul_le_mul_of_nonneg_right (mul_le_mul (Real.exp_le_exp.mpr (by nlinarith [ht.1, ht.2]))
        (Real.rpow_le_rpow_of_nonpos (by positivity [ht.1]) (by linarith [ht.2]) (by norm_num))
        (by positivity) (Real.exp_pos _).le) zero_le_two
    have hpos : 0 < ∫ _ : ℝ in Set.Ioc (0 : ℝ) 1,
        Real.exp (-4) * (2 : ℝ) ^ (-(1 / 2 : ℝ)) * 2 := by
      rw [setIntegral_const, smul_eq_mul, Real.volume_real_Ioc_of_le zero_le_one]; positivity
    linarith
  have h2ne1 : (2 : ℂ) ^ (1 / 2 : ℂ) ≠ 1 := fun h ↦ by
    have hn := congrArg norm h
    nth_rw 1 [show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_cast] at hn
    rw [Complex.norm_cpow_eq_rpow_re_of_pos (by norm_num), norm_one,
      show (1 / 2 : ℂ).re = 1 / 2 by norm_num] at hn
    linarith [Real.one_lt_rpow (by norm_num : (1 : ℝ) < 2) (by norm_num : (0 : ℝ) < 1 / 2)]
  intro heq
  have hdiff : rayIntegralSplitSum 2 (1 / 2) f 0 = rayIntegralLiteralSum 2 (1 / 2) f 0 :=
    add_right_cancel heq
  rw [hsplit_eq] at hdiff
  exact (mul_eq_zero.mp (by linear_combination hdiff :
    ((2 : ℂ) ^ (1 / 2 : ℂ) - 1) * rayIntegralLiteralSum 2 (1 / 2) f 0 = 0)).elim
    (fun h ↦ h2ne1 (sub_eq_zero.mp h)) hlit_ne

private lemma half_le_norm_nat_add_of_mem_ball {n k : ℕ} (hnk : n ≠ k) {z : ℂ}
    (hz : z ∈ Metric.ball (-(k : ℂ)) (1 / 2)) : (1 / 2 : ℝ) ≤ ‖(n : ℂ) + z‖ := by
  rw [Metric.mem_ball, dist_eq_norm, sub_neg_eq_add] at hz
  have hdist : (1 : ℝ) ≤ ‖(n : ℂ) - (k : ℂ)‖ := by
    rw [show (n : ℂ) - (k : ℂ) = (((n : ℝ) - (k : ℝ) : ℝ) : ℂ) by push_cast; rfl,
      Complex.norm_real, Real.norm_eq_abs]
    rcases lt_or_gt_of_ne hnk with hlt | hgt
    · have : (n : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hlt
      rw [abs_of_neg (by linarith)]; linarith
    · have : (k : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hgt
      rw [abs_of_nonneg (by linarith)]; linarith
  have h := norm_sub_norm_le ((n : ℂ) - (k : ℂ)) (-(z + (k : ℂ)))
  rw [show ((n : ℂ) - (k : ℂ)) - (-(z + (k : ℂ))) = (n : ℂ) + z by ring, norm_neg] at h
  linarith

private lemma exists_ball_lower_bound_nat_add {z₀ : ℂ} (hz₀ : ∀ n : ℕ, z₀ ≠ -(n : ℂ)) :
    ∃ r > 0, ∀ (n : ℕ) (z : ℂ), z ∈ Metric.ball z₀ r → r ≤ ‖(n : ℂ) + z‖ := by
  obtain ⟨k, hk⟩ := exists_nat_gt (‖z₀‖ + 1)
  let r₀ : ℝ := (Finset.range (k + 1)).inf' ⟨0, Finset.mem_range.mpr (Nat.succ_pos k)⟩
    (fun n ↦ ‖(n : ℂ) + z₀‖ / 2)
  have hr₀ : 0 < r₀ := (Finset.lt_inf'_iff _).mpr fun n _ ↦
    half_pos (norm_pos_iff.mpr fun h0 ↦ hz₀ n (by linear_combination h0))
  refine ⟨min (1 / 2) r₀, lt_min (by norm_num) hr₀, fun n z hz ↦ ?_⟩
  rw [Metric.mem_ball, dist_eq_norm] at hz
  have htri : ‖(n : ℂ) + z₀‖ - ‖z - z₀‖ ≤ ‖(n : ℂ) + z‖ := by
    have h := norm_sub_norm_le ((n : ℂ) + z₀) (z₀ - z)
    rwa [show ((n : ℂ) + z₀) - (z₀ - z) = (n : ℂ) + z by ring, norm_sub_rev] at h
  rcases lt_or_ge n (k + 1) with hlt | hge
  · have hinf : r₀ ≤ ‖(n : ℂ) + z₀‖ / 2 := Finset.inf'_le _ (Finset.mem_range.mpr hlt)
    exact (min_le_right _ _).trans (by linarith [hz.trans_le (min_le_right _ _)])
  · have hk1 : ‖z₀‖ + 1 < (n : ℝ) := hk.trans_le (by exact_mod_cast Nat.le_of_succ_le hge)
    have htri₀ := norm_sub_norm_le (n : ℂ) (-z₀)
    rw [sub_neg_eq_add, norm_neg, Complex.norm_natCast] at htri₀
    exact (min_le_left _ _).trans (by linarith [hz.trans_le (min_le_left _ _)])

private lemma taylorTerm_tsum_differentiableAt {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    {c w z₀ : ℂ} {r : ℝ} (hr : 0 < r) (skip : Option ℕ)
    (hlo : ∀ n : ℕ, some n ≠ skip → ∀ z ∈ Metric.ball z₀ r, r ≤ ‖(n : ℂ) + z‖) :
    DifferentiableAt ℂ (fun z : ℂ ↦ ∑' n : ℕ, if some n = skip then (0 : ℂ) else
      iteratedDeriv n f w * (-c) ^ n / ((n.factorial : ℂ) * ((n : ℂ) + z))) z₀ := by
  let F : ℕ → ℂ → ℂ := fun n z ↦ if some n = skip then 0 else
    iteratedDeriv n f w * (-c) ^ n / ((n.factorial : ℂ) * ((n : ℂ) + z))
  have hF_diff : ∀ n : ℕ, DifferentiableOn ℂ (F n) (Metric.ball z₀ r) := fun n ↦ by
    by_cases hnk : some n = skip
    · exact (differentiableOn_const 0).congr fun _ _ ↦ ite_eq_left_iff.mpr fun h ↦ absurd hnk h
    · refine ((differentiableOn_const _).div (((differentiable_const (n.factorial : ℂ)).mul
          ((differentiable_const (n : ℂ)).add differentiable_id)).differentiableOn)
        fun z hz h0 ↦ ?_).congr fun _ _ ↦ ite_eq_right_iff.mpr fun h ↦ absurd h hnk
      have hge := hlo n hnk z hz
      have hnz : (n : ℂ) + z = 0 :=
        (mul_eq_zero.mp h0).resolve_left (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n))
      rw [hnz, norm_zero] at hge; linarith
  have hF_le : ∀ n : ℕ, ∀ z ∈ Metric.ball z₀ r,
      ‖F n z‖ ≤ ‖iteratedDeriv n f w * (-c) ^ n / (n.factorial : ℂ)‖ / r := fun n z hz ↦ by
    by_cases hnk : some n = skip
    · simp only [F, hnk, ite_true, norm_zero]; positivity
    · dsimp only [F]; rw [ite_eq_right_iff.mpr fun h ↦ absurd h hnk, div_mul_eq_div_div, norm_div]
      exact div_le_div_of_nonneg_left (norm_nonneg _) hr (hlo n hnk z hz)
  exact (Complex.differentiableOn_tsum_of_summable_norm
    ((summable_norm_taylorTerm hf w c).div_const r) hF_diff Metric.isOpen_ball
    hF_le).differentiableAt (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hr))

/-- Holomorphicity of `rayIntegralSplitSum c · f w` on `ℂ \ {-(n : ℂ) | n : ℕ}`. -/
theorem eul_splitSum_differentiableOn {f : ℂ → ℂ} (hf : Differentiable ℂ f) {c : ℂ}
    (hc : c ≠ 0) (w : ℂ) :
    DifferentiableOn ℂ (fun z : ℂ ↦ rayIntegralSplitSum c z f w)
      (Set.univ \ Set.range (fun n : ℕ ↦ -(n : ℂ))) := by
  intro z₀ hz₀
  obtain ⟨r, hr, hlo⟩ := exists_ball_lower_bound_nat_add fun n h ↦ hz₀.2 ⟨n, h.symm⟩
  have hsum := taylorTerm_tsum_differentiableAt hf (c := c) (w := w) hr none
    fun n _ z hz ↦ hlo n z hz
  simp only [Option.some_ne_none, ite_false] at hsum
  rw [show (fun z ↦ rayIntegralSplitSum c z f w) = fun z ↦ c ^ z * ∑' n : ℕ,
    iteratedDeriv n f w * (-c) ^ n / ((n.factorial : ℂ) * ((n : ℂ) + z)) from
    funext fun z ↦ rayIntegralSplitSum_def c z f w]
  exact ((differentiable_id.const_cpow (Or.inl hc)).differentiableAt.mul
    hsum).differentiableWithinAt

/-- Holomorphicity of the tail integral `rayIntegralTail c · f w` on `{z : ℂ | z.re < 1}`. -/
theorem eul_tail_differentiableOn {f : ℂ → ℂ} (hf : Differentiable ℂ f) {c : ℂ}
    (hc : c ≠ 0) (w : ℂ)
    (hInt : IntegrableOn (fun t : ℝ ↦ f (w - (t : ℂ) * c)) (Set.Ioi 0)) :
    DifferentiableOn ℂ (fun z : ℂ ↦ rayIntegralTail c z f w) {z : ℂ | z.re < 1} := by
  intro z₀ (hz₀ : z₀.re < 1)
  let r : ℝ := (1 - z₀.re) / 2; let σ₁ : ℝ := (z₀.re + 1) / 2; let δ : ℝ := 1 - σ₁
  have hr : 0 < r := by dsimp only [r]; linarith
  have hδ : 0 < δ := by dsimp only [δ, σ₁]; linarith
  let C_c : ℝ := Real.exp (|Real.log ‖c‖| * (|z₀.re| + r + 1) + Real.pi * (|z₀.im| + r))
  have hz_ri : ∀ z ∈ Metric.ball z₀ r, |z.re - z₀.re| ≤ r ∧ |z.im - z₀.im| ≤ r := fun z hz ↦ by
    rw [Metric.mem_ball, dist_eq_norm] at hz
    exact ⟨(Complex.abs_re_le_norm _).trans hz.le, (Complex.abs_im_le_norm _).trans hz.le⟩
  have hc_pow_bd : ∀ z ∈ Metric.ball z₀ r, ‖c ^ (z - 1)‖ ≤ C_c := fun z hz ↦ by
    obtain ⟨hre, him⟩ := hz_ri z hz
    have hre_b := abs_le.mp hre; have him_b := abs_le.mp him
    have hre1 : |(z - 1).re| ≤ |z₀.re| + r + 1 := abs_le.mpr
      ⟨by simp; linarith [neg_abs_le z₀.re], by simp; linarith [le_abs_self z₀.re]⟩
    have him1 : |(z - 1).im| ≤ |z₀.im| + r := abs_le.mpr
      ⟨by simp; linarith [neg_abs_le z₀.im], by simp; linarith [le_abs_self z₀.im]⟩
    rw [Complex.cpow_def_of_ne_zero hc, Complex.norm_exp, Complex.mul_re, Complex.log_re,
      Complex.log_im]
    exact Real.exp_le_exp.mpr <| add_le_add
      ((le_abs_self _).trans <| by
        rw [abs_mul]; exact mul_le_mul_of_nonneg_left hre1 (abs_nonneg _))
      ((neg_le_abs _).trans <| by
        rw [abs_mul]; exact mul_le_mul (Complex.abs_arg_le_pi c) him1 (abs_nonneg _) Real.pi_pos.le)
  let F : ℂ → ℝ → ℂ := fun z t ↦ f (w - (t : ℂ) * c) * ((t : ℂ) * c) ^ (z - 1) * c
  let F' : ℂ → ℝ → ℂ := fun z t ↦
    f (w - (t : ℂ) * c) * (Complex.log ((t : ℂ) * c) * ((t : ℂ) * c) ^ (z - 1)) * c
  let K : ℝ := (1 / δ + ‖Complex.log c‖) * C_c * ‖c‖
  have hF_int : ∀ z ∈ Metric.ball z₀ r, Integrable (F z) (volume.restrict (Set.Ioi 1)) :=
    fun z hz ↦ eul_tail_integrableOn hf hc
      (by have := (abs_le.mp (hz_ri z hz).1).2; dsimp only [r] at *; linarith) w hInt
  have hF'_meas : AEStronglyMeasurable (F' z₀) (volume.restrict (Set.Ioi 1)) := by
    refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioi
    have hlog_c : ContinuousOn (fun s : ℝ ↦ Complex.log ((s : ℂ) * c)) (Set.Ioi 1) :=
      ContinuousOn.congr ((Complex.continuous_ofReal.continuousOn.comp
        (Real.continuousOn_log.mono fun s hs ↦
          Set.mem_compl_singleton_iff.mpr (zero_lt_one.trans hs).ne')
        (Set.mapsTo_univ _ _)).add continuousOn_const) fun s (hs : 1 < s) ↦
        log_ofReal_mul (zero_lt_one.trans hs) hc
    exact ((hf.continuous.comp (by fun_prop)).continuousOn.mul
      (hlog_c.mul ((continuousOn_mul_cpow_Ioi c (z₀ - 1)).mono fun _ h ↦
        zero_lt_one.trans h))).mul continuousOn_const
  have hd_main := (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := volume.restrict (Set.Ioi 1)) (F := F) (F' := F')
    (bound := fun t : ℝ ↦ K * ‖f (w - (t : ℂ) * c)‖) (Metric.ball_mem_nhds z₀ hr)
    (eventually_of_mem (Metric.ball_mem_nhds z₀ hr) fun z hz ↦ (hF_int z hz).aestronglyMeasurable)
    (hF_int z₀ (Metric.mem_ball_self hr)) hF'_meas
    (ae_restrict_of_forall_mem measurableSet_Ioi fun t (ht1 : 1 < t) z hz ↦ by
      have ht0 : 0 < t := zero_lt_one.trans ht1
      have hz_re : z.re ≤ σ₁ := by
        have := (abs_le.mp (hz_ri z hz).1).2; dsimp only [σ₁, r] at *; linarith
      have hlog_bd : ‖Complex.log ((t : ℂ) * c)‖ ≤ Real.log t + ‖Complex.log c‖ := by
        rw [log_ofReal_mul ht0 hc]; exact (norm_add_le _ _).trans
          (by rw [Complex.norm_real, Real.norm_of_nonneg (Real.log_nonneg ht1.le)])
      have hpow_t_le : ‖(t : ℂ) ^ (z - 1)‖ ≤ t ^ (-δ) := by
        rw [Complex.norm_cpow_eq_rpow_re_of_pos ht0, Complex.sub_re, Complex.one_re]
        exact Real.rpow_le_rpow_of_exponent_le ht1.le (by dsimp only [δ]; linarith)
      have hlog_t_le : Real.log t * t ^ (-δ) ≤ 1 / δ := by
        have h1 : Real.log t ≤ (1 / δ) * t ^ δ := by
          rw [one_div, inv_mul_eq_div, le_div_iff₀ hδ, mul_comm, ← Real.log_rpow ht0]
          exact (Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos ht0 δ)).trans (by linarith)
        exact (mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg ht0.le _)).trans_eq
          (by rw [mul_assoc, ← Real.rpow_add ht0, add_neg_cancel, Real.rpow_zero, mul_one])
      have ht1' : t ^ (-δ) ≤ 1 :=
        Real.rpow_le_one_of_one_le_of_nonpos ht1.le (neg_nonpos.mpr hδ.le)
      have hprod_le : ‖Complex.log ((t : ℂ) * c) * ((t : ℂ) * c) ^ (z - 1)‖ ≤
          (1 / δ + ‖Complex.log c‖) * C_c := by
        rw [norm_mul, ofReal_mul_cpow_of_pos ht0 c (z - 1), norm_mul]
        calc ‖Complex.log ((t : ℂ) * c)‖ * (‖(t : ℂ) ^ (z - 1)‖ * ‖c ^ (z - 1)‖)
            ≤ (Real.log t + ‖Complex.log c‖) * (t ^ (-δ) * C_c) := mul_le_mul hlog_bd
                (mul_le_mul hpow_t_le (hc_pow_bd z hz) (norm_nonneg _) (Real.rpow_nonneg ht0.le _))
                (by positivity) (add_nonneg (Real.log_nonneg ht1.le) (norm_nonneg _))
          _ = (Real.log t * t ^ (-δ) + ‖Complex.log c‖ * t ^ (-δ)) * C_c := by ring
          _ ≤ (1 / δ + ‖Complex.log c‖ * 1) * C_c := mul_le_mul_of_nonneg_right
                (add_le_add hlog_t_le (mul_le_mul_of_nonneg_left ht1' (norm_nonneg _)))
                (Real.exp_pos _).le
          _ = (1 / δ + ‖Complex.log c‖) * C_c := by ring
      dsimp only [F', K]; rw [norm_mul, norm_mul]
      exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hprod_le (norm_nonneg _))
        (norm_nonneg _)).trans_eq (by ring))
    ((hInt.mono_set (Set.Ioi_subset_Ioi zero_le_one)).norm.const_mul K)
    (ae_restrict_of_forall_mem measurableSet_Ioi fun t ht z _ ↦ by
      have htc0 : (t : ℂ) * c ≠ 0 :=
        mul_ne_zero (Complex.ofReal_ne_zero.mpr (zero_lt_one.trans ht).ne') hc
      have hd_pow : HasDerivAt (fun s : ℂ ↦ ((t : ℂ) * c) ^ (s - 1))
          (Complex.log ((t : ℂ) * c) * ((t : ℂ) * c) ^ (z - 1)) z := by
        have h2 := (((hasDerivAt_id z).sub_const 1).const_mul (Complex.log ((t : ℂ) * c))).cexp
        dsimp only [id_eq] at h2
        rw [show (fun s : ℂ ↦ ((t : ℂ) * c) ^ (s - 1)) =
          fun s : ℂ ↦ Complex.exp (Complex.log ((t : ℂ) * c) * (s - 1)) from
          funext fun s ↦ Complex.cpow_def_of_ne_zero htc0 (s - 1)]
        convert h2 using 1; rw [Complex.cpow_def_of_ne_zero htc0 (z - 1)]; ring
      simpa only [F, F'] using (hd_pow.const_mul (f (w - (t : ℂ) * c))).mul_const c)).2
  simpa only [rayIntegralTail_def, F] using hd_main.differentiableAt.differentiableWithinAt

/-- Analytic continuation of `rayIntegral c z f w` to `{z : ℂ | z.re < 1}`, filling the
removable singularities at nonpositive integers `-n` with `iteratedDeriv n f w`. -/
noncomputable def rayIntegralContinuation (c z : ℂ) (f : ℂ → ℂ) (w : ℂ) : ℂ :=
  @dite ℂ (∃ n : ℕ, z = -(n : ℂ)) (Classical.propDecidable _)
    (fun h ↦ iteratedDeriv (Classical.choose h) f w)
    (fun _ ↦ (Complex.Gamma z)⁻¹ * (rayIntegralSplitSum c z f w + rayIntegralTail c z f w))

/-- Definitional unfolding of `rayIntegralContinuation`. -/
theorem rayIntegralContinuation_def (c z : ℂ) (f : ℂ → ℂ) (w : ℂ) :
    rayIntegralContinuation c z f w =
      @dite ℂ (∃ n : ℕ, z = -(n : ℂ)) (Classical.propDecidable _)
        (fun h ↦ iteratedDeriv (Classical.choose h) f w)
        (fun _ ↦
          (Complex.Gamma z)⁻¹ * (rayIntegralSplitSum c z f w + rayIntegralTail c z f w)) := by
  rfl

/-- Evaluation of `rayIntegralContinuation` at a nonpositive integer `-(n : ℂ)`. -/
@[simp, grind =]
theorem rayIntegralContinuation_apply_neg_nat (c : ℂ) (n : ℕ) (f : ℂ → ℂ) (w : ℂ) :
    rayIntegralContinuation c (-(n : ℂ)) f w = iteratedDeriv n f w := by
  classical
  rw [rayIntegralContinuation_def]; split_ifs with h
  · congr 1; exact (Nat.cast_injective (neg_inj.mp (Classical.choose_spec h))).symm
  · exact absurd ⟨n, rfl⟩ h

/-- Evaluation of `rayIntegralContinuation` away from nonpositive integers. -/
theorem rayIntegralContinuation_apply_of_ne_neg_nat {c z : ℂ} (hz : ∀ n : ℕ, z ≠ -(n : ℂ))
    (f : ℂ → ℂ) (w : ℂ) :
    rayIntegralContinuation c z f w =
      (Complex.Gamma z)⁻¹ * (rayIntegralSplitSum c z f w + rayIntegralTail c z f w) := by
  classical
  rw [rayIntegralContinuation_def]; split_ifs with h
  · exact absurd h (not_exists.mpr hz)
  · rfl

/-- On the strip `0 < z.re ≤ 1`, `rayIntegralContinuation` agrees with `rayIntegral`. -/
theorem rayIntegralContinuation_eq_rayIntegral {f : ℂ → ℂ} (hf : Differentiable ℂ f) {c z : ℂ}
    (hc : c ≠ 0) (hz0 : 0 < z.re) (hz1 : z.re ≤ 1) (w : ℂ)
    (hInt : IntegrableOn (fun t : ℝ ↦ f (w - (t : ℂ) * c)) (Set.Ioi 0)) :
    rayIntegralContinuation c z f w = rayIntegral c z f w := by
  have hne : ∀ n : ℕ, z ≠ -(n : ℂ) := fun n h0 ↦ by
    have hre := congrArg Complex.re h0; simp at hre; linarith [Nat.cast_nonneg (α := ℝ) n]
  rw [rayIntegralContinuation_apply_of_ne_neg_nat hne, ← eul_repaired_eq hf hc hz0 hz1 w hInt,
    ← mul_assoc, inv_mul_cancel₀ (Complex.Gamma_ne_zero_of_re_pos hz0), one_mul]

/-- Removable-singularity limit at `-(k : ℂ)` (`k : ℕ`):
`(Gamma z)⁻¹ * (rayIntegralSplitSum c z f w + rayIntegralTail c z f w) → iteratedDeriv k f w`
as `z → -(k : ℂ)`. -/
theorem eul_analyticContinuation_tendsto_neg_nat {f : ℂ → ℂ} (hf : Differentiable ℂ f) {c : ℂ}
    (hc : c ≠ 0) (w : ℂ)
    (hInt : IntegrableOn (fun t : ℝ ↦ f (w - (t : ℂ) * c)) (Set.Ioi 0)) (k : ℕ) :
    Tendsto (fun z : ℂ ↦
      (Complex.Gamma z)⁻¹ * (rayIntegralSplitSum c z f w + rayIntegralTail c z f w))
      (𝓝[≠] (-(k : ℂ))) (𝓝 (iteratedDeriv k f w)) := by
  let S_rest : ℂ → ℂ := fun z ↦ c ^ z * ∑' n : ℕ,
    if some n = some k then (0 : ℂ) else
      iteratedDeriv n f w * (-c) ^ n / ((n.factorial : ℂ) * ((n : ℂ) + z))
  have hpow_diff : Differentiable ℂ (fun z : ℂ ↦ c ^ z) := differentiable_id.const_cpow (Or.inl hc)
  have hS_rest_cont : ContinuousAt S_rest (-(k : ℂ)) :=
    (hpow_diff.differentiableAt.mul (taylorTerm_tsum_differentiableAt hf (c := c) (w := w)
      (z₀ := -(k : ℂ)) (by norm_num) (some k) fun n hnk z hz ↦
        half_le_norm_nat_add_of_mem_ball (by simpa using hnk) hz)).continuousAt
  have htail_cont : ContinuousAt (fun z : ℂ ↦ rayIntegralTail c z f w) (-(k : ℂ)) :=
    ((eul_tail_differentiableOn hf hc w hInt).differentiableAt (mem_nhds_re_lt (-(k : ℂ))
      (by simp; linarith [Nat.cast_nonneg (α := ℝ) k]))).continuousAt
  have hgam_inv_zero : Tendsto (fun z : ℂ ↦ (Complex.Gamma z)⁻¹) (𝓝 (-(k : ℂ))) (𝓝 0) := by
    simpa [Complex.Gamma_neg_nat_eq_zero] using
      (Complex.differentiable_one_div_Gamma (-(k : ℂ))).continuousAt.tendsto
  have hrest_zero : Tendsto (fun z : ℂ ↦
      (Complex.Gamma z)⁻¹ * (S_rest z + rayIntegralTail c z f w)) (𝓝[≠] (-(k : ℂ))) (𝓝 0) := by
    simpa using (hgam_inv_zero.mono_left (nhdsWithin_le_nhds (s := {-(k : ℂ)}ᶜ))).mul
      ((hS_rest_cont.tendsto.add htail_cont.tendsto).mono_left
        (nhdsWithin_le_nhds (s := {-(k : ℂ)}ᶜ)))
  have hmain_lim : Tendsto (fun z : ℂ ↦ (Complex.Gamma z)⁻¹ *
      (c ^ z * (iteratedDeriv k f w * (-c) ^ k / ((k.factorial : ℂ) * ((k : ℂ) + z)))))
      (𝓝[≠] (-(k : ℂ))) (𝓝 (iteratedDeriv k f w)) := by
    have hfac : (k.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
    have hinv_res := (tendsto_add_natCast_mul_Gamma k).inv₀ <|
      div_ne_zero (pow_ne_zero k (by norm_num)) hfac
    have hprod := (((hpow_diff (-(k : ℂ))).continuousAt.tendsto.mono_left
      (nhdsWithin_le_nhds (s := {-(k : ℂ)}ᶜ))).mul hinv_res).const_mul
      (iteratedDeriv k f w * (-c) ^ k / (k.factorial : ℂ))
    have hc_inv_pow : c ^ (-(k : ℂ)) * c ^ k = 1 := by
      rw [← Complex.cpow_natCast c k, ← Complex.cpow_add _ _ hc, neg_add_cancel, Complex.cpow_zero]
    have htarget : (iteratedDeriv k f w * (-c) ^ k / (k.factorial : ℂ)) *
        (c ^ (-(k : ℂ)) * ((-1 : ℂ) ^ k / (k.factorial : ℂ))⁻¹) = iteratedDeriv k f w := by
      rw [show (-c) ^ k = (-1 : ℂ) ^ k * c ^ k by rw [show -c = (-1 : ℂ) * c by ring, mul_pow]]
      field_simp [pow_ne_zero k (by norm_num : (-1 : ℂ) ≠ 0), hfac]
      rw [mul_assoc (iteratedDeriv k f w), mul_comm (c ^ k), hc_inv_pow, mul_one]
    rw [htarget] at hprod
    refine hprod.congr' (eventually_of_mem self_mem_nhdsWithin fun z _ ↦ ?_)
    dsimp only; rw [mul_inv, div_eq_mul_inv, div_eq_mul_inv, mul_inv, add_comm z (k : ℂ)]; ring
  simpa only [add_zero] using (hmain_lim.add hrest_zero).congr'
    (eventually_of_mem self_mem_nhdsWithin fun z _ ↦ by
      have hsplit_decompose : rayIntegralSplitSum c z f w =
          c ^ z * (iteratedDeriv k f w * (-c) ^ k / ((k.factorial : ℂ) * ((k : ℂ) + z))) +
            S_rest z := by
        rw [rayIntegralSplitSum_def]; dsimp only [S_rest]; rw [← mul_add]; congr 1
        simpa only [Option.some.injEq] using
          (summable_splitSum_term hf w c z).tsum_eq_add_tsum_ite k
      rw [hsplit_decompose]; ring)

/-- Holomorphicity of the Euler analytic continuation `rayIntegralContinuation c · f w` across
`{z : ℂ | z.re < 1}`, including the removable poles `-n` (`n : ℕ`). -/
theorem eul_analyticContinuation_differentiableOn {f : ℂ → ℂ} (hf : Differentiable ℂ f) {c : ℂ}
    (hc : c ≠ 0) (w : ℂ)
    (hInt : IntegrableOn (fun t : ℝ ↦ f (w - (t : ℂ) * c)) (Set.Ioi 0)) :
    DifferentiableOn ℂ (fun z : ℂ ↦ rayIntegralContinuation c z f w) {z : ℂ | z.re < 1} := by
  let g : ℂ → ℂ := fun z ↦
    (Complex.Gamma z)⁻¹ * (rayIntegralSplitSum c z f w + rayIntegralTail c z f w)
  have hsub1 : ({z : ℂ | z.re < 1} \ Set.range (fun n : ℕ ↦ -(n : ℂ))) ⊆
      Set.univ \ Set.range (fun n : ℕ ↦ -(n : ℂ)) := fun _ h ↦ ⟨Set.mem_univ _, h.2⟩
  have hsub2 : ({z : ℂ | z.re < 1} \ Set.range (fun n : ℕ ↦ -(n : ℂ))) ⊆ {z : ℂ | z.re < 1} :=
    fun _ h ↦ h.1
  have hg_diff : DifferentiableOn ℂ g ({z : ℂ | z.re < 1} \ Set.range (fun n : ℕ ↦ -(n : ℂ))) :=
    (Complex.differentiable_one_div_Gamma.differentiableOn.mono fun _ _ ↦ Set.mem_univ _).mul
      (((eul_splitSum_differentiableOn hf hc w).mono hsub1).add
        ((eul_tail_differentiableOn hf hc w hInt).mono hsub2))
  intro z₀ hz₀
  by_cases hpole : ∃ k : ℕ, z₀ = -(k : ℂ)
  · obtain ⟨k, rfl⟩ := hpole
    have htend := eul_analyticContinuation_tendsto_neg_nat hf hc w hInt k
    have hbdd_ev : ∀ᶠ z in 𝓝[≠] (-(k : ℂ)), ‖g z‖ ≤ ‖iteratedDeriv k f w‖ + 1 :=
      (htend.norm.eventually (gt_mem_nhds (lt_add_one ‖iteratedDeriv k f w‖))).mono fun _ hz ↦ hz.le
    rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hbdd_ev
    obtain ⟨r, hr0, hr_bd⟩ := hbdd_ev
    let r' : ℝ := min r (1 / 2); have hr'0 : 0 < r' := lt_min hr0 (by norm_num)
    have hsub : Metric.ball (-(k : ℂ)) r' \ {-(k : ℂ)} ⊆
        {z : ℂ | z.re < 1} \ Set.range (fun n : ℕ ↦ -(n : ℂ)) := by
      rintro z ⟨hz_ball, hz_ne⟩
      have hz_ball' := Metric.ball_subset_ball (min_le_right _ _) hz_ball
      have hre_lt : z.re < 1 := by
        rw [Metric.mem_ball, dist_eq_norm, sub_neg_eq_add] at hz_ball'
        have h2 := (abs_lt.mp ((Complex.abs_re_le_norm _).trans_lt hz_ball')).2
        rw [Complex.add_re, Complex.natCast_re] at h2; linarith [Nat.cast_nonneg (α := ℝ) k]
      refine ⟨hre_lt, fun ⟨n, hn⟩ ↦ ?_⟩
      by_cases hnk : n = k
      · exact hz_ne (by simpa [hnk] using hn.symm)
      · have hge := half_le_norm_nat_add_of_mem_ball hnk hz_ball'
        rw [show (n : ℂ) + z = 0 by linear_combination -hn, norm_zero] at hge; linarith
    have hupd_diff := Complex.differentiableOn_update_limUnder_of_bddAbove
      (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hr'0)) (hg_diff.mono hsub)
      ⟨‖iteratedDeriv k f w‖ + 1, by
        rintro _ ⟨z, ⟨hzb, hzn⟩, rfl⟩
        exact hr_bd (Metric.ball_subset_ball (min_le_left _ _) hzb) hzn⟩
    have heq_on : Set.EqOn (fun z : ℂ ↦ rayIntegralContinuation c z f w)
        (Function.update g (-(k : ℂ)) ((𝓝[≠] (-(k : ℂ))).limUnder g))
        (Metric.ball (-(k : ℂ)) r') := fun z hz_ball ↦ by
      dsimp only
      by_cases hzk : z = -(k : ℂ)
      · subst hzk
        rw [Function.update_self, htend.limUnder_eq, rayIntegralContinuation_apply_neg_nat]
      · rw [Function.update_of_ne hzk, rayIntegralContinuation_apply_of_ne_neg_nat
          (fun n hn ↦ (hsub ⟨hz_ball, hzk⟩).2 ⟨n, hn.symm⟩)]
    exact ((hupd_diff.congr heq_on).differentiableAt
      (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hr'0))).differentiableWithinAt
  · have hopen : IsOpen ({z : ℂ | z.re < 1} \ Set.range (fun n : ℕ ↦ -(n : ℂ))) := by
      refine (isOpen_lt Complex.continuous_re continuous_const).sdiff ?_
      rw [← isOpen_compl_iff]; refine isOpen_iff_mem_nhds.mpr fun z hz ↦ ?_
      obtain ⟨r, hr, hlo⟩ := exists_ball_lower_bound_nat_add fun n hn ↦ hz ⟨n, hn.symm⟩
      exact Metric.mem_nhds_iff.mpr ⟨r, hr, fun u hu ⟨n, hn⟩ ↦ by
        have hge := hlo n u hu; rw [← hn, add_neg_cancel, norm_zero] at hge; linarith⟩
    have hmem : z₀ ∈ {z : ℂ | z.re < 1} \ Set.range (fun n : ℕ ↦ -(n : ℂ)) :=
      ⟨hz₀, fun ⟨n, hn⟩ ↦ not_exists.mp hpole n hn.symm⟩
    have hev : (fun z : ℂ ↦ rayIntegralContinuation c z f w) =ᶠ[𝓝 z₀] g := by
      filter_upwards [hopen.mem_nhds hmem] with z hz
      exact rayIntegralContinuation_apply_of_ne_neg_nat (fun n h ↦ hz.2 ⟨n, h.symm⟩) f w
    exact ((hg_diff.differentiableAt (hopen.mem_nhds hmem)).congr_of_eventuallyEq
      hev).differentiableWithinAt

end Papers.arxiv_2106_03935

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: M. R. Formica, E. Ostrovsky, L. Sirota,
   "Modulus of continuity for superlacunar trigonometric series and continuity of Gaussian
   stationary random processes", arXiv:2110.01998, https://arxiv.org/abs/2110.01998. Public
   domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2110_01998.Basic
public import Papers.arxiv_2110_01998.Examples
public import Papers.arxiv_2110_01998.GaussianProcess
public import Papers.arxiv_2110_01998.GaussianSpace
public import Papers.arxiv_2110_01998.PhaseAlignment
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Fernique Integral Failure and Arbitrarily Rough Continuous Stationary Gaussian Covariances

This module formalizes the Fernique integral divergence and rough-covariance synthesis results of
Section 3 of Formica, Ostrovsky, and Sirota, "Modulus of continuity for superlacunar trigonometric
series and continuity of Gaussian stationary random processes" (`arXiv:2110.01998`).

## Main declarations

* `Papers.arxiv_2110_01998.FerniqueIntegralFinite`: finiteness predicate for Fernique's
  integral `\int_0^\infty \omega^{1/2}[r](\exp(-x^2 / 2))\,dx`.
* `Papers.arxiv_2110_01998.not_ferniqueIntegralFinite_of_log_abs_log_rpow_le`: any function
  whose modulus of continuity dominates `c * (log |log δ|)^{-2Δ}` for small `δ > 0` fails
  Fernique's integral condition.
* `Papers.arxiv_2110_01998.exists_lower_modCont_cosCovFun_of_superlacunar_ge`,
  `Papers.arxiv_2110_01998.not_ferniqueIntegralFinite_cosCovFun_of_superlacunar_ge`,
  `Papers.arxiv_2110_01998.not_ferniqueIntegralFinite_stationaryCosCov_of_superlacunar_ge`:
  lower modulus bound and Fernique integral failure for every `Δ > 1 / 2` and every strictly
  increasing positive frequency sequence dominating `2 ^ (2 ^ k)` eventually.
* `Papers.arxiv_2110_01998.not_ferniqueIntegralFinite_superlacunarCosCov` and
  `Papers.arxiv_2110_01998.not_ferniqueIntegralFinite_superlacunarCov`: failure of Fernique's
  integral condition for `superlacunarCosCov Δ` and `superlacunarCov Δ` for every `Δ > 1 / 2`.
* `Papers.arxiv_2110_01998.exists_superlacunar_realGaussProcess_cov_ge`: for any `Δ > 1` and
  any target modulus rate `ψ(δ) → 0` as `δ → 0⁺`, existence of an odd superlacunar frequency
  sequence `n` whose associated stationary centered real Gaussian process `realGaussProcess n Δ`
  has a.s. continuous `2π`-periodic sample paths while its covariance modulus dominates `ψ` near
  `0` and its Fernique integral diverges.

## Source correspondence

* `main.tex`, Section 3 (`\label{cond Fernique}`,
  `\label{covar fun}`, `\label{covar fun  very}`).
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter ProbabilityTheory Set
open scoped ENNReal NNReal Topology Real Complex

namespace Papers.arxiv_2110_01998

section FerniqueCondition

/-- Fernique's integral condition `\int_0^\infty \omega^{1/2}[r](\exp(-x^2 / 2))\,dx < \infty`
for a real function `r : ℝ → ℝ`. -/
def FerniqueIntegralFinite (r : ℝ → ℝ) : Prop :=
  IntegrableOn (fun x : ℝ ↦ (modCont (fun t ↦ (r t : ℂ)) (Real.exp (-x ^ 2 / 2))) ^ (1 / 2 : ℝ))
    (Set.Ioi 0) volume

/-- Unfolding lemma for `FerniqueIntegralFinite`. -/
theorem ferniqueIntegralFinite_def (r : ℝ → ℝ) :
    FerniqueIntegralFinite r ↔
      IntegrableOn
        (fun x : ℝ ↦ (modCont (fun t ↦ (r t : ℂ)) (Real.exp (-x ^ 2 / 2))) ^ (1 / 2 : ℝ))
        (Set.Ioi 0) volume :=
  Iff.rfl

private lemma rpow_neg_log_nonintegrableOn_Ici (a : ℝ) (ha : 0 < a) (Δ : ℝ) :
    ¬ IntegrableOn (fun x : ℝ ↦ (Real.log x) ^ (-Δ)) (Set.Ici a) volume := by
  intro hint
  have h_cmp : ∀ᶠ x in atTop, x ^ (-1 : ℝ) ≤ (Real.log x) ^ (-Δ) := by
    by_cases hΔ : Δ ≤ 0
    · filter_upwards [eventually_ge_atTop (max a (Real.exp 1))] with x hx
      have hx1 : 1 ≤ x := by linarith [le_trans (le_max_right _ _) hx, Real.exp_one_gt_two]
      have hlog1 : 1 ≤ Real.log x := by
        simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) (le_trans (le_max_right _ _) hx)
      have hx_inv : x ^ (-1 : ℝ) ≤ 1 := by
        rw [Real.rpow_neg_one]; exact inv_le_one_of_one_le₀ hx1
      exact hx_inv.trans (Real.one_le_rpow hlog1 (by linarith))
    · push Not at hΔ
      let k : ℕ := Nat.ceil Δ + 1
      have hΔ_le : Δ ≤ (k : ℝ) := (Nat.le_ceil Δ).trans (by exact_mod_cast Nat.le_succ _)
      have htend : Tendsto (fun x : ℝ ↦ x / (Real.log x) ^ k) atTop atTop := by
        have hcomp := (Real.tendsto_exp_div_pow_atTop k).comp Real.tendsto_log_atTop
        refine hcomp.congr' ?_
        filter_upwards [eventually_gt_atTop 0] with x hx
        simp only [Function.comp_apply, Real.exp_log hx]
      filter_upwards [eventually_ge_atTop (max a (Real.exp 1)),
        (tendsto_atTop.mp htend) 1] with x hx hratio
      have hx_pos : 0 < x := by linarith [le_trans (le_max_left _ _) hx]
      have hlog1 : 1 ≤ Real.log x := by
        simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) (le_trans (le_max_right _ _) hx)
      have hlog_pos : 0 < Real.log x := by linarith
      have hdiv : (Real.log x) ^ k ≤ x := (one_le_div (pow_pos hlog_pos k)).mp hratio
      have hrpow_le : (Real.log x) ^ Δ ≤ x := by
        calc (Real.log x) ^ Δ ≤ (Real.log x) ^ (k : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le hlog1 hΔ_le
          _ = (Real.log x) ^ k := Real.rpow_natCast _ k
          _ ≤ x := hdiv
      rw [Real.rpow_neg hx_pos.le, Real.rpow_one, Real.rpow_neg hlog_pos.le]
      exact inv_anti₀ (Real.rpow_pos_of_pos hlog_pos Δ) hrpow_le
  obtain ⟨M, hM⟩ := eventually_atTop.mp h_cmp
  let b : ℝ := max a M
  have hb_pos : 0 < b := lt_of_lt_of_le ha (le_max_left a M)
  have hint_b : IntegrableOn (fun x : ℝ ↦ (Real.log x) ^ (-Δ)) (Set.Ioi b) volume :=
    hint.mono_set (Set.Ioi_subset_Ici (le_max_left a M))
  have hcont_inv : ContinuousOn (fun x : ℝ ↦ x ^ (-1 : ℝ)) (Set.Ioi b) := fun x hx ↦
    (ContinuousAt.rpow continuousAt_id continuousAt_const
      (Or.inl (show x ≠ 0 by linarith [Set.mem_Ioi.mp hx]))).continuousWithinAt
  have hint_inv : IntegrableOn (fun x : ℝ ↦ x ^ (-1 : ℝ)) (Set.Ioi b) volume := by
    refine hint_b.mono' (hcont_inv.aestronglyMeasurable measurableSet_Ioi) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    have hx_pos : 0 < x := by linarith [Set.mem_Ioi.mp hx]
    rw [Real.norm_of_nonneg (Real.rpow_nonneg hx_pos.le _)]
    exact hM x (le_trans (le_max_right a M) (Set.mem_Ioi.mp hx).le)
  exact ((integrableOn_Ioi_rpow_iff hb_pos).not.mpr (by norm_num : ¬ (-1 : ℝ) < -1)) hint_inv

/-- Any function `r : ℝ → ℝ` whose modulus of continuity dominates `c * (log |log δ|)^{-2Δ}`
for small `δ > 0` fails `FerniqueIntegralFinite r`. -/
theorem not_ferniqueIntegralFinite_of_log_abs_log_rpow_le {r : ℝ → ℝ}
    {Δ c δ₀ : ℝ} (hc : 0 < c) (hδ₀ : 0 < δ₀)
    (hbound : ∀ δ : ℝ, 0 < δ → δ < δ₀ →
      c * (Real.log |Real.log δ|) ^ (-2 * Δ) ≤ modCont (fun t ↦ (r t : ℂ)) δ) :
    ¬ FerniqueIntegralFinite r := by
  intro hfin
  let B : ℝ := max 4 (max (Real.sqrt (2 * Real.exp 1) + 1)
    (Real.sqrt (2 * Real.exp (Real.exp 1)) + 1 +
      (if δ₀ < 1 then Real.sqrt (2 * |Real.log δ₀|) else 0)))
  have hB4 : 4 ≤ B := le_max_left _ _
  have hfin_Ici : IntegrableOn
      (fun x : ℝ ↦ (modCont (fun t ↦ (r t : ℂ)) (Real.exp (-x ^ 2 / 2))) ^ (1 / 2 : ℝ))
      (Set.Ici B) volume :=
    hfin.mono_set (Set.Ici_subset_Ioi.mpr (by linarith))
  let Δ' : ℝ := max Δ 0
  have h_lower : ∀ x ∈ Set.Ici B,
      Real.sqrt c * (2 : ℝ) ^ (-Δ') * (Real.log x) ^ (-Δ') ≤
        (modCont (fun t ↦ (r t : ℂ)) (Real.exp (-x ^ 2 / 2))) ^ (1 / 2 : ℝ) := by
    intro x hx
    have hx4 : 4 ≤ x := hB4.trans hx
    have hx2_gt : 2 * Real.exp 1 < x ^ 2 := by
      have h1 : Real.sqrt (2 * Real.exp 1) + 1 ≤ x :=
        (le_trans (le_max_left _ _) (le_max_right _ _)).trans hx
      have h2 : Real.sqrt (2 * Real.exp 1) < x := by linarith
      calc 2 * Real.exp 1 = (Real.sqrt (2 * Real.exp 1)) ^ 2 :=
          (Real.sq_sqrt (by positivity)).symm
        _ < x ^ 2 := pow_lt_pow_left₀ h2 (Real.sqrt_nonneg _) two_ne_zero
    have hδ_lt_δ0 : Real.exp (-x ^ 2 / 2) < δ₀ := by
      by_cases hδ1 : δ₀ < 1
      · have h1 : Real.sqrt (2 * |Real.log δ₀|) + 1 ≤ x := by
          have hle := (le_trans (le_max_right _ _) (le_max_right _ _)).trans hx
          have hnn : 0 ≤ Real.sqrt (2 * Real.exp (Real.exp 1)) := Real.sqrt_nonneg _
          split_ifs at hle; linarith
        have hsq : 2 * |Real.log δ₀| < x ^ 2 := by
          calc 2 * |Real.log δ₀| = (Real.sqrt (2 * |Real.log δ₀|)) ^ 2 :=
              (Real.sq_sqrt (by positivity)).symm
            _ < x ^ 2 := pow_lt_pow_left₀ (by linarith) (Real.sqrt_nonneg _) two_ne_zero
        have h_abs : |Real.log δ₀| = -Real.log δ₀ := abs_of_neg (Real.log_neg hδ₀ hδ1)
        simpa [Real.exp_log hδ₀] using Real.exp_lt_exp.mpr (by linarith : -x ^ 2 / 2 < Real.log δ₀)
      · push Not at hδ1
        exact (Real.exp_lt_one_iff.mpr (by nlinarith)).trans_le hδ1
    have hmod := hbound (Real.exp (-x ^ 2 / 2)) (Real.exp_pos _) hδ_lt_δ0
    have h_abs_log : |Real.log (Real.exp (-x ^ 2 / 2))| = x ^ 2 / 2 := by
      rw [Real.log_exp, abs_of_neg (by nlinarith)]; ring
    have h_log_le : Real.log |Real.log (Real.exp (-x ^ 2 / 2))| ≤ 2 * Real.log x := by
      rw [h_abs_log]
      calc Real.log (x ^ 2 / 2) ≤ Real.log (x ^ 2) := Real.log_le_log (by positivity) (by nlinarith)
        _ = 2 * Real.log x := by rw [Real.log_pow]; norm_num
    have h_log_pos1 : 1 < Real.log |Real.log (Real.exp (-x ^ 2 / 2))| := by
      rw [h_abs_log]
      simpa [Real.log_exp] using
        Real.log_lt_log (Real.exp_pos 1) (by linarith : Real.exp 1 < x ^ 2 / 2)
    have h_logx_pos : 0 < Real.log x := Real.log_pos (by linarith)
    have h_base : c * (2 * Real.log x) ^ (-2 * Δ') ≤
        modCont (fun t ↦ (r t : ℂ)) (Real.exp (-x ^ 2 / 2)) := by
      by_cases hΔ0 : 0 ≤ Δ
      · have h_rpow_le : (2 * Real.log x) ^ (-2 * Δ) ≤
            (Real.log |Real.log (Real.exp (-x ^ 2 / 2))|) ^ (-2 * Δ) :=
          Real.rpow_le_rpow_of_nonpos (by linarith) h_log_le (by linarith)
        have hΔ' : Δ' = Δ := max_eq_left hΔ0
        rw [hΔ']
        exact (mul_le_mul_of_nonneg_left h_rpow_le hc.le).trans hmod
      · push Not at hΔ0
        have hΔ' : Δ' = 0 := max_eq_right hΔ0.le
        rw [hΔ']
        simp only [mul_zero, Real.rpow_zero, mul_one]
        have h_one_le : 1 ≤ (Real.log |Real.log (Real.exp (-x ^ 2 / 2))|) ^ (-2 * Δ) :=
          Real.one_le_rpow h_log_pos1.le (by linarith)
        exact (le_mul_of_one_le_right hc.le h_one_le).trans hmod
    have h_rpow_half := Real.rpow_le_rpow (by positivity) h_base (by norm_num : (0 : ℝ) ≤ 1 / 2)
    have h_lhs_eq : (c * (2 * Real.log x) ^ (-2 * Δ')) ^ (1 / 2 : ℝ) =
        Real.sqrt c * (2 : ℝ) ^ (-Δ') * (Real.log x) ^ (-Δ') := by
      rw [Real.mul_rpow hc.le (Real.rpow_nonneg (by positivity) _),
        ← Real.rpow_mul (by positivity), show (-2 * Δ') * (1 / 2 : ℝ) = -Δ' by ring,
        Real.mul_rpow (by norm_num) h_logx_pos.le, Real.sqrt_eq_rpow, mul_assoc]
    exact h_lhs_eq ▸ h_rpow_half
  have hint_log : IntegrableOn (fun x : ℝ ↦ (Real.log x) ^ (-Δ')) (Set.Ici B) volume := by
    have hconst_pos : 0 < Real.sqrt c * (2 : ℝ) ^ (-Δ') := by positivity
    have hcont_f : ContinuousOn (fun x : ℝ ↦ Real.sqrt c * (2 : ℝ) ^ (-Δ') * (Real.log x) ^ (-Δ'))
        (Set.Ici B) := fun x hx ↦
      (continuousAt_const.mul (ContinuousAt.rpow
        (Real.continuousAt_log (by linarith [hB4.trans hx])) continuousAt_const
        (Or.inl (Real.log_pos (by linarith [hB4.trans hx])).ne'))).continuousWithinAt
    have h_scaled : IntegrableOn (fun x : ℝ ↦ Real.sqrt c * (2 : ℝ) ^ (-Δ') * (Real.log x) ^ (-Δ'))
        (Set.Ici B) volume := by
      refine hfin_Ici.mono' (hcont_f.aestronglyMeasurable measurableSet_Ici) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ici] with x hx
      have hlogx_pos : 0 < Real.log x := Real.log_pos (by linarith [hB4.trans hx])
      rw [Real.norm_of_nonneg (mul_nonneg hconst_pos.le (Real.rpow_nonneg hlogx_pos.le _))]
      exact h_lower x hx
    exact (IntegrableOn.congr_fun
      (show IntegrableOn (fun x ↦ (Real.sqrt c * (2 : ℝ) ^ (-Δ'))⁻¹ *
          (Real.sqrt c * (2 : ℝ) ^ (-Δ') * (Real.log x) ^ (-Δ'))) (Set.Ici B) volume from
        Integrable.const_mul h_scaled _)
      (fun x _ ↦ by field_simp [hconst_pos.ne']) measurableSet_Ici)
  exact rpow_neg_log_nonintegrableOn_Ici B (by linarith) Δ' hint_log

/-- Lower modulus-of-continuity bound for any strictly increasing positive frequency sequence
`n : ℕ+ → ℤ` satisfying `2 ^ (2 ^ k) ≤ n k` eventually. -/
theorem exists_lower_modCont_cosCovFun_of_superlacunar_ge {n : ℕ+ → ℤ}
    (hpos : ∀ k : ℕ+, 0 < n k) (hmono : StrictMono n)
    {k₀ : ℕ+} (hge : ∀ k : ℕ+, k₀ ≤ k → (superlacunarNatFreq k : ℤ) ≤ n k)
    {Δ : ℝ} (hΔ : 1 / 2 < Δ) :
    ∃ C : ℝ, 0 < C ∧ ∀ δ : ℝ, 0 < δ → δ < Real.exp (-Real.exp 1) →
      C * (Real.log |Real.log δ|) ^ (-2 * Δ) ≤ modCont (fun t ↦ (cosCovFun n Δ t : ℂ)) δ := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlogpi : 0 < Real.log Real.pi := Real.log_pos (by linarith [Real.pi_gt_three])
  have h2_lt_pi : (2 : ℝ) < Real.pi := by linarith [Real.pi_gt_three]
  let B1 : ℝ := Real.log ((Real.log Real.pi + 1) / Real.log 2)
  have hB1 : 0 < B1 := Real.log_pos <| (one_lt_div hlog2).mpr
    (by linarith [Real.log_lt_log (by norm_num : (0 : ℝ) < 2) h2_lt_pi])
  let B : ℝ := (B1 + 1) / Real.log 2 + 1 + (k₀ : ℝ)
  have hB : 0 < B := by positivity
  refine ⟨2 * B ^ (-2 * Δ), by positivity, fun δ hδ0 hδ1 ↦ ?_⟩
  have hlogδ_lt : Real.log δ < -Real.exp 1 := by
    simpa [Real.log_exp] using Real.log_lt_log hδ0 hδ1
  have hx_gt : Real.exp 1 < |Real.log δ| := by
    rw [abs_of_neg (by linarith [Real.exp_pos 1])]; linarith
  have hx1 : 1 < |Real.log δ| := lt_trans (by linarith [Real.exp_one_gt_two]) hx_gt
  have hy_gt : 1 < Real.log |Real.log δ| := by
    simpa [Real.log_exp] using Real.log_lt_log (Real.exp_pos 1) hx_gt
  have h4_lt : 4 < Real.pi / δ := by
    have hexp2 : (4 : ℝ) < Real.exp (Real.exp 1) := by
      have h2e : (4 : ℝ) < Real.exp 2 := by
        rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]; nlinarith [Real.exp_one_gt_two]
      exact h2e.trans (Real.exp_lt_exp.mpr Real.exp_one_gt_two)
    have hδ_inv : δ < 1 / 4 := hδ1.trans <| by
      rw [Real.exp_neg]; exact inv_lt_of_inv_lt₀ (by positivity) (by norm_num; exact hexp2)
    rw [lt_div_iff₀ hδ0]; nlinarith [Real.pi_gt_three, hδ0]
  have hratio1_gt : 2 < Real.log (Real.pi / δ) / Real.log 2 := by
    rw [lt_div_iff₀ hlog2, show 2 * Real.log 2 = Real.log 4 by
      rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, Real.log_pow]; norm_num]
    exact Real.log_lt_log (by norm_num) h4_lt
  have hratio2_gt : 1 < Real.log (Real.log (Real.pi / δ) / Real.log 2) / Real.log 2 :=
    (one_lt_div hlog2).mpr (Real.log_lt_log (by norm_num) hratio1_gt)
  let m : ℕ := Nat.ceil (Real.log (Real.log (Real.pi / δ) / Real.log 2) / Real.log 2)
  have hm_pos : 0 < m := Nat.ceil_pos.mpr (lt_trans zero_lt_one hratio2_gt)
  let k : ℕ := max m (k₀ : ℕ)
  have hk_pos : 0 < k := lt_of_lt_of_le hm_pos (le_max_left _ _)
  let kp : ℕ+ := ⟨k, hk_pos⟩
  have hk0_le : k₀ ≤ kp := show (k₀ : ℕ) ≤ k from le_max_right _ _
  have hk_real_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk_pos
  have hm_le_k : (m : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr (le_max_left _ _)
  have hpow1_ge : Real.log (Real.pi / δ) / Real.log 2 ≤ (2 : ℝ) ^ k := by
    have hexp := Real.exp_le_exp.mpr ((div_le_iff₀ hlog2).mp
      ((Nat.le_ceil _ : _ ≤ (m : ℝ)).trans hm_le_k))
    rw [Real.exp_log (by linarith)] at hexp
    rwa [← Real.rpow_natCast, Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2), mul_comm]
  have hpow2_ge : Real.pi / δ ≤ (2 : ℝ) ^ (2 ^ k) := by
    have hmul : Real.log (Real.pi / δ) ≤ ((2 ^ k : ℕ) : ℝ) * Real.log 2 := by
      push_cast; exact (div_le_iff₀ hlog2).mp hpow1_ge
    have hexp := Real.exp_le_exp.mpr hmul
    rw [Real.exp_log (div_pos Real.pi_pos hδ0)] at hexp
    rwa [← Real.rpow_natCast, Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2), mul_comm]
  have hsuper_ge : (2 : ℝ) ^ (2 ^ k) ≤ (n kp : ℝ) := by
    have h := hge kp hk0_le
    rw [superlacunarNatFreq_def] at h
    exact_mod_cast h
  have hpi_div_le : Real.pi / (n kp : ℝ) ≤ δ := by
    have hpi_div_pow : Real.pi / (2 : ℝ) ^ (2 ^ k) ≤ δ := by
      rw [div_le_iff₀ (by positivity), mul_comm]
      exact (div_le_iff₀ hδ0).mp hpow2_ge
    exact (div_le_div_of_nonneg_left Real.pi_pos.le (by positivity) hsuper_ge).trans hpi_div_pow
  have hcoeff := norm_coeff_le_half_modCont_cosCovFun hpos hmono hΔ kp
  have hper : Function.Periodic (fun t ↦ (cosCovFun n Δ t : ℂ)) (2 * Real.pi) := fun t ↦ by
    dsimp only; rw [periodic_cosCovFun n Δ t]
  have hcont : Continuous (fun t ↦ (cosCovFun n Δ t : ℂ)) :=
    Complex.continuous_ofReal.comp (continuous_cosCovFun n hΔ)
  have hmono_mod := modCont_mono_of_periodic_continuous hper hcont hpi_div_le
  have hmod_ge : 2 * (k : ℝ) ^ (-2 * Δ) ≤ modCont (fun t ↦ (cosCovFun n Δ t : ℂ)) δ := by
    change 2 * (kp : ℝ) ^ (-2 * Δ) ≤ _ at *; linarith
  have hm_lt_add :
      (m : ℝ) < Real.log (Real.log (Real.pi / δ) / Real.log 2) / Real.log 2 + 1 :=
    Nat.ceil_lt_add_one (lt_trans zero_lt_one hratio2_gt).le
  have hlog_pi_div : Real.log (Real.pi / δ) = Real.log Real.pi + |Real.log δ| := by
    rw [Real.log_div Real.pi_ne_zero hδ0.ne', abs_of_neg (by linarith [Real.exp_pos 1])]; ring
  have hratio1_le : Real.log (Real.pi / δ) / Real.log 2 ≤
      ((Real.log Real.pi + 1) / Real.log 2) * |Real.log δ| := by
    rw [hlog_pi_div, div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right
      (by linarith [le_mul_of_one_le_right hlogpi.le hx1.le]) hlog2.le
  have hlog_ratio1_le : Real.log (Real.log (Real.pi / δ) / Real.log 2) ≤
      B1 + Real.log |Real.log δ| := by
    calc Real.log (Real.log (Real.pi / δ) / Real.log 2)
        ≤ Real.log (((Real.log Real.pi + 1) / Real.log 2) * |Real.log δ|) :=
          Real.log_le_log (by linarith) hratio1_le
      _ = B1 + Real.log |Real.log δ| :=
          Real.log_mul (by positivity : ((Real.log Real.pi + 1) / Real.log 2) ≠ 0) (by linarith)
  have hk_le_B : (k : ℝ) ≤ B * Real.log |Real.log δ| := by
    have hnum : B1 + Real.log |Real.log δ| ≤ (B1 + 1) * Real.log |Real.log δ| := by
      linarith [le_mul_of_one_le_right hB1.le hy_gt.le]
    have hd : (B1 + Real.log |Real.log δ|) / Real.log 2 ≤
        ((B1 + 1) / Real.log 2) * Real.log |Real.log δ| := by
      rw [div_mul_eq_mul_div]; exact div_le_div_of_nonneg_right hnum hlog2.le
    have hk_le_add : (k : ℝ) ≤ (m : ℝ) + (k₀ : ℝ) := by
      change ((max m (k₀ : ℕ) : ℕ) : ℝ) ≤ _; push_cast
      exact max_le (le_add_of_nonneg_right (Nat.cast_nonneg _))
        (le_add_of_nonneg_left (Nat.cast_nonneg _))
    have hk0_mul : (k₀ : ℝ) ≤ (k₀ : ℝ) * Real.log |Real.log δ| :=
      le_mul_of_one_le_right (Nat.cast_nonneg _) hy_gt.le
    have hm_bound : (m : ℝ) < ((B1 + 1) / Real.log 2) * Real.log |Real.log δ| + 1 := by
      have hdiv_step : Real.log (Real.log (Real.pi / δ) / Real.log 2) / Real.log 2 ≤
          (B1 + Real.log |Real.log δ|) / Real.log 2 :=
        div_le_div_of_nonneg_right hlog_ratio1_le hlog2.le
      linarith
    have hmul_dist : B * Real.log |Real.log δ| =
        ((B1 + 1) / Real.log 2) * Real.log |Real.log δ| + Real.log |Real.log δ| +
          (k₀ : ℝ) * Real.log |Real.log δ| := by
      dsimp [B]; ring
    linarith
  have hrpow_ge : B ^ (-2 * Δ) * (Real.log |Real.log δ|) ^ (-2 * Δ) ≤ (k : ℝ) ^ (-2 * Δ) := by
    rw [← Real.mul_rpow hB.le (by linarith : 0 ≤ Real.log |Real.log δ|)]
    exact Real.rpow_le_rpow_of_nonpos hk_real_pos hk_le_B (by linarith)
  calc 2 * B ^ (-2 * Δ) * (Real.log |Real.log δ|) ^ (-2 * Δ)
      = 2 * (B ^ (-2 * Δ) * (Real.log |Real.log δ|) ^ (-2 * Δ)) := by ring
    _ ≤ 2 * (k : ℝ) ^ (-2 * Δ) := by gcongr
    _ ≤ modCont (fun t ↦ (cosCovFun n Δ t : ℂ)) δ := hmod_ge

/-- Fernique's integral diverges for `cosCovFun n Δ` whenever `Δ > 1 / 2` and `n : ℕ+ → ℤ`
is positive, strictly increasing, and dominates `2 ^ (2 ^ k)` eventually. -/
theorem not_ferniqueIntegralFinite_cosCovFun_of_superlacunar_ge {n : ℕ+ → ℤ}
    (hpos : ∀ k : ℕ+, 0 < n k) (hmono : StrictMono n)
    {k₀ : ℕ+} (hge : ∀ k : ℕ+, k₀ ≤ k → (superlacunarNatFreq k : ℤ) ≤ n k)
    {Δ : ℝ} (hΔ : 1 / 2 < Δ) :
    ¬ FerniqueIntegralFinite (cosCovFun n Δ) := by
  obtain ⟨C, hC, hbound⟩ := exists_lower_modCont_cosCovFun_of_superlacunar_ge hpos hmono hge hΔ
  exact not_ferniqueIntegralFinite_of_log_abs_log_rpow_le hC (Real.exp_pos _) hbound

/-- Fernique's integral diverges for `stationaryCosCov n Δ` whenever `Δ > 1 / 2` and
`n : ℕ+ → ℤ` is positive, strictly increasing, and dominates `2 ^ (2 ^ k)` eventually. -/
theorem not_ferniqueIntegralFinite_stationaryCosCov_of_superlacunar_ge {n : ℕ+ → ℤ}
    (hpos : ∀ k : ℕ+, 0 < n k) (hmono : StrictMono n)
    {k₀ : ℕ+} (hge : ∀ k : ℕ+, k₀ ≤ k → (superlacunarNatFreq k : ℤ) ≤ n k)
    {Δ : ℝ} (hΔ : 1 / 2 < Δ) :
    ¬ FerniqueIntegralFinite (stationaryCosCov n Δ) := by
  simpa only [stationaryCosCov_def, cosCovFun_def] using
    not_ferniqueIntegralFinite_cosCovFun_of_superlacunar_ge hpos hmono hge hΔ

/-- Fernique's integral diverges for `superlacunarCosCov Δ` for every `Δ > 1 / 2`. -/
theorem not_ferniqueIntegralFinite_superlacunarCosCov {Δ : ℝ} (hΔ : 1 / 2 < Δ) :
    ¬ FerniqueIntegralFinite (superlacunarCosCov Δ) := by
  obtain ⟨C₃, hC₃, hbound⟩ := exists_lower_modCont_superlacunarCosCov hΔ
  exact not_ferniqueIntegralFinite_of_log_abs_log_rpow_le hC₃ (Real.exp_pos _) hbound

/-- Fernique's integral diverges for `superlacunarCov Δ` for every `Δ > 1 / 2`. -/
theorem not_ferniqueIntegralFinite_superlacunarCov {Δ : ℝ} (hΔ : 1 / 2 < Δ) :
    ¬ FerniqueIntegralFinite (superlacunarCov Δ) := by
  have h_eq : superlacunarCov Δ = superlacunarCosCov Δ := by
    ext t; simp [superlacunarCov_apply, superlacunarCosCov_apply, superlacunarFreqReal_eq_natCast]
  rw [h_eq]
  exact not_ferniqueIntegralFinite_superlacunarCosCov hΔ

end FerniqueCondition

section RoughCovarianceSynthesis

private noncomputable def fastScaleNat (δOf : ℕ → ℝ) : ℕ → ℕ
  | 0 => 4
  | k + 1 =>
    let prev := fastScaleNat δOf k
    let b : ℕ := Nat.ceil (Real.pi / min (δOf (k + 1)) (Real.exp (-(k + 1 : ℝ)))) + 1
    max (max ((k + 2) * prev) (superlacunarNatFreq (k + 1))) b

private lemma fastScaleNat_pos (δOf : ℕ → ℝ) (k : ℕ) : 0 < fastScaleNat δOf k := by
  cases k with
  | zero => simp [fastScaleNat]
  | succ k =>
    simp only [fastScaleNat]
    exact lt_of_lt_of_le (superlacunarNatFreq_pos (k + 1))
      (le_trans (le_max_right _ _) (le_max_left _ _))

private lemma fastScaleNat_step (δOf : ℕ → ℝ) (k : ℕ) :
    (k + 2) * fastScaleNat δOf k ≤ fastScaleNat δOf (k + 1) := by
  simp only [fastScaleNat]
  exact le_trans (le_max_left _ _) (le_max_left _ _)

private lemma superlacunarNatFreq_le_fastScaleNat (δOf : ℕ → ℝ) (k : ℕ) :
    superlacunarNatFreq k ≤ fastScaleNat δOf k := by
  cases k with
  | zero => simp [fastScaleNat, superlacunarNatFreq_def]
  | succ k =>
    simp only [fastScaleNat]
    exact le_trans (le_max_right _ _) (le_max_left _ _)

private lemma pi_div_fastScaleNat_le (δOf : ℕ → ℝ) {k : ℕ} (hk : 1 ≤ k)
    (hpos : 0 < δOf k) :
    Real.pi / (fastScaleNat δOf k : ℝ) ≤ δOf k := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.mp hk)
  have hb_nat :
      Nat.ceil (Real.pi / min (δOf (m + 1)) (Real.exp (-(m + 1 : ℝ)))) + 1 ≤
        fastScaleNat δOf (m + 1) := le_max_right _ _
  have hb_le :
      (Nat.ceil (Real.pi / min (δOf (m + 1)) (Real.exp (-(m + 1 : ℝ)))) : ℝ) + 1 ≤
        (fastScaleNat δOf (m + 1) : ℝ) := by
    exact_mod_cast hb_nat
  have hmin_pos : 0 < min (δOf (m + 1)) (Real.exp (-(m + 1 : ℝ))) :=
    lt_min hpos (Real.exp_pos _)
  have hceil : Real.pi / min (δOf (m + 1)) (Real.exp (-(m + 1 : ℝ))) ≤
      (fastScaleNat δOf (m + 1) : ℝ) :=
    (Nat.le_ceil _).trans (by linarith)
  have hle_min : Real.pi / (fastScaleNat δOf (m + 1) : ℝ) ≤
      min (δOf (m + 1)) (Real.exp (-(m + 1 : ℝ))) := by
    rw [div_le_iff₀ (Nat.cast_pos.mpr (fastScaleNat_pos δOf (m + 1))), mul_comm]
    exact (div_le_iff₀ hmin_pos).mp hceil
  exact hle_min.trans (min_le_left _ _)

private def fastOddFreq (δOf : ℕ → ℝ) (k : ℤ) : ℤ :=
  if k = 0 then 0 else Int.sign k * (fastScaleNat δOf k.natAbs : ℤ)

private lemma fastOddFreq_pos (δOf : ℕ → ℝ) (k : ℕ+) :
    fastOddFreq δOf (k : ℤ) = (fastScaleNat δOf (k : ℕ) : ℤ) := by
  have hs : Int.sign (k : ℤ) = 1 := Int.sign_eq_one_iff_pos.mpr (Int.natCast_pos.mpr k.pos)
  simp [fastOddFreq, hs]

private lemma fastOddFreq_neg (δOf : ℕ → ℝ) (k : ℕ+) :
    fastOddFreq δOf (-(k : ℤ)) = -fastOddFreq δOf (k : ℤ) := by
  have hk0 : -(k : ℤ) ≠ 0 := neg_ne_zero.mpr (Int.natCast_ne_zero.mpr k.ne_zero)
  have hs : Int.sign (-(k : ℤ)) = -1 :=
    Int.sign_eq_neg_one_iff_neg.mpr (neg_lt_zero.mpr (Int.natCast_pos.mpr k.pos))
  rw [fastOddFreq_pos]
  simp [fastOddFreq, hk0, hs]

private lemma isStrictFreqSeq_fastOddFreq (δOf : ℕ → ℝ) : IsStrictFreqSeq (fastOddFreq δOf) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · have h1 : fastOddFreq δOf 1 = (fastScaleNat δOf 1 : ℤ) := by
      simpa using fastOddFreq_pos δOf 1
    have hp := fastScaleNat_pos δOf 1
    omega
  · have h1 : fastOddFreq δOf (-1) = -(fastOddFreq δOf 1) := by
      simpa using fastOddFreq_neg δOf 1
    have hpos1 : fastOddFreq δOf 1 = (fastScaleNat δOf 1 : ℤ) := by
      simpa using fastOddFreq_pos δOf 1
    have hp := fastScaleNat_pos δOf 1
    omega
  · intro k hk
    have hk0 : k ≠ 0 := by omega
    have hk10 : k + 1 ≠ 0 := by omega
    have hs1 : Int.sign k = 1 := Int.sign_eq_one_iff_pos.mpr (by omega)
    have hs2 : Int.sign (k + 1) = 1 := Int.sign_eq_one_iff_pos.mpr (by omega)
    have hnat_eq : (k + 1).natAbs = k.natAbs + 1 := by omega
    have hstep := fastScaleNat_step δOf k.natAbs
    have hpos_k : 0 < fastScaleNat δOf k.natAbs := fastScaleNat_pos δOf k.natAbs
    have hlt : fastScaleNat δOf k.natAbs < fastScaleNat δOf (k.natAbs + 1) := by
      have : 2 * fastScaleNat δOf k.natAbs ≤ (k.natAbs + 2) * fastScaleNat δOf k.natAbs :=
        Nat.mul_le_mul_right _ (by omega)
      omega
    simp only [fastOddFreq, hk0, ↓reduceIte, hk10, hs1, hs2, one_mul, hnat_eq]
    exact_mod_cast hlt
  · intro k hk
    have hk0 : k ≠ 0 := by omega
    have hk10 : k - 1 ≠ 0 := by omega
    have hs1 : Int.sign k = -1 := Int.sign_eq_neg_one_iff_neg.mpr hk
    have hs2 : Int.sign (k - 1) = -1 := Int.sign_eq_neg_one_iff_neg.mpr (by omega)
    have hnat_eq : (k - 1).natAbs = k.natAbs + 1 := by omega
    have hstep := fastScaleNat_step δOf k.natAbs
    have hpos_k : 0 < fastScaleNat δOf k.natAbs := fastScaleNat_pos δOf k.natAbs
    have hlt : fastScaleNat δOf k.natAbs < fastScaleNat δOf (k.natAbs + 1) := by
      have : 2 * fastScaleNat δOf k.natAbs ≤ (k.natAbs + 2) * fastScaleNat δOf k.natAbs :=
        Nat.mul_le_mul_right _ (by omega)
      omega
    simp only [fastOddFreq, hk0, ↓reduceIte, hk10, hs1, hs2, neg_one_mul, hnat_eq]
    omega

private lemma isSuperlacunarFreqSeq_fastOddFreq (δOf : ℕ → ℝ) :
    IsSuperlacunarFreqSeq (fastOddFreq δOf) := by
  refine ⟨(isStrictFreqSeq_fastOddFreq δOf).isAdmFreqSeq, ?_, ?_⟩
  · have htend : Tendsto (fun k : ℕ ↦ (k + 3 : ℝ)) atTop atTop :=
      tendsto_atTop_add_const_right atTop 3 tendsto_natCast_atTop_atTop
    refine tendsto_atTop_mono (fun k ↦ ?_) htend
    have hk1 : (k : ℤ) + 1 ≠ 0 := by omega
    have hk2 : (k : ℤ) + 2 ≠ 0 := by omega
    have hs1 : Int.sign ((k : ℤ) + 1) = 1 := Int.sign_eq_one_iff_pos.mpr (by omega)
    have hs2 : Int.sign ((k : ℤ) + 2) = 1 := Int.sign_eq_one_iff_pos.mpr (by omega)
    have ha1 : ((k : ℤ) + 1).natAbs = k + 1 := by omega
    have ha2 : ((k : ℤ) + 2).natAbs = k + 2 := by omega
    simp only [fastOddFreq, hk1, hk2, ↓reduceIte, hs1, hs2, one_mul, ha1, ha2, Int.cast_natCast]
    have hpos1 : (0 : ℝ) < (fastScaleNat δOf (k + 1) : ℝ) :=
      Nat.cast_pos.mpr (fastScaleNat_pos δOf (k + 1))
    rw [le_div_iff₀ hpos1]
    exact_mod_cast fastScaleNat_step δOf (k + 1)
  · have htend : Tendsto (fun k : ℕ ↦ (k + 3 : ℝ)) atTop atTop :=
      tendsto_atTop_add_const_right atTop 3 tendsto_natCast_atTop_atTop
    refine tendsto_atTop_mono (fun k ↦ ?_) htend
    have hk1 : -((k : ℤ) + 1) ≠ 0 := by omega
    have hk2 : -((k : ℤ) + 2) ≠ 0 := by omega
    have hs1 : Int.sign (-((k : ℤ) + 1)) = -1 := Int.sign_eq_neg_one_iff_neg.mpr (by omega)
    have hs2 : Int.sign (-((k : ℤ) + 2)) = -1 := Int.sign_eq_neg_one_iff_neg.mpr (by omega)
    have ha1 : (-((k : ℤ) + 1)).natAbs = k + 1 := by omega
    have ha2 : (-((k : ℤ) + 2)).natAbs = k + 2 := by omega
    rw [show -(k + 2 : ℤ) = -((k : ℤ) + 2) by ring,
      show -(k + 1 : ℤ) = -((k : ℤ) + 1) by ring]
    simp only [fastOddFreq, hk1, hk2, ↓reduceIte, hs1, hs2, neg_one_mul, ha1, ha2, Int.cast_neg,
      Int.cast_natCast, abs_neg, Nat.abs_cast]
    have hpos1 : (0 : ℝ) < (fastScaleNat δOf (k + 1) : ℝ) :=
      Nat.cast_pos.mpr (fastScaleNat_pos δOf (k + 1))
    rw [le_div_iff₀ hpos1]
    exact_mod_cast fastScaleNat_step δOf (k + 1)

private noncomputable def decSeq (ηOf : ℕ → ℝ) : ℕ → ℝ
  | 0 => min (ηOf 0) (1 / 2)
  | k + 1 => min (decSeq ηOf k / 2) (ηOf (k + 1))

private lemma decSeq_pos {ηOf : ℕ → ℝ} (hpos : ∀ k, 0 < ηOf k) (k : ℕ) : 0 < decSeq ηOf k := by
  induction k with
  | zero => exact lt_min (hpos 0) (by norm_num)
  | succ k ih => exact lt_min (by linarith) (hpos (k + 1))

private lemma decSeq_le_self (ηOf : ℕ → ℝ) (k : ℕ) : decSeq ηOf k ≤ ηOf k := by
  cases k with
  | zero => exact min_le_left _ _
  | succ k => exact min_le_right _ _

private lemma decSeq_le_half_pow (ηOf : ℕ → ℝ) (k : ℕ) :
    decSeq ηOf k ≤ (1 / 2 : ℝ) ^ (k + 1) := by
  induction k with
  | zero => simp [decSeq]
  | succ k ih =>
    have h1 : decSeq ηOf (k + 1) ≤ decSeq ηOf k / 2 := min_le_left _ _
    calc decSeq ηOf (k + 1) ≤ decSeq ηOf k / 2 := h1
      _ ≤ ((1 / 2 : ℝ) ^ (k + 1)) / 2 := by linarith
      _ = (1 / 2 : ℝ) ^ (k + 2) := by rw [pow_succ]; ring

/-- For any target rate `ψ : ℝ → ℝ` with `ψ(δ) → 0` as `δ → 0⁺` and any `Δ > 1`, there exists
an odd superlacunar frequency sequence `n : ℤ → ℤ` such that the stationary centered real
Gaussian process `realGaussProcess n Δ` has almost surely continuous `2π`-periodic paths, while
its covariance `r` satisfies `ψ(δ) ≤ modCont r δ` for small `δ > 0` and fails Fernique's integral
condition. -/
theorem exists_superlacunar_realGaussProcess_cov_ge {Δ : ℝ} (hΔ : 1 < Δ)
    {ψ : ℝ → ℝ} (hψ_tend : Tendsto ψ (𝓝[>] 0) (𝓝 0)) :
    ∃ n : ℤ → ℤ,
      IsSuperlacunarFreqSeq n ∧
      (∀ k : ℕ+, n (-(k : ℤ)) = -n (k : ℤ)) ∧
      (IsGaussianProcess (fun t ω ↦ realGaussProcess n Δ t ω) gaussMeasure) ∧
      (∀ t : ℝ, ∫ ω, realGaussProcess n Δ t ω ∂gaussMeasure = 0) ∧
      (∀ t s : ℝ, cov[realGaussProcess n Δ (t + s), realGaussProcess n Δ s; gaussMeasure] =
        stationaryCosCov (fun k ↦ n (k : ℤ)) Δ t) ∧
      (∀ᵐ ω ∂gaussMeasure, Continuous (fun t : ℝ ↦ realGaussProcess n Δ t ω)) ∧
      (∀ᵐ ω ∂gaussMeasure,
        Function.Periodic (fun t : ℝ ↦ realGaussProcess n Δ t ω) (2 * Real.pi)) ∧
      (¬ FerniqueIntegralFinite (stationaryCosCov (fun k ↦ n (k : ℤ)) Δ)) ∧
      (∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ δ : ℝ, 0 < δ → δ < δ₀ →
        ψ δ ≤ modCont (fun t ↦ (stationaryCosCov (fun k ↦ n (k : ℤ)) Δ t : ℂ)) δ) := by
  classical
  have hΔ_half : 1 / 2 < Δ := by linarith
  have hη : ∀ k : ℕ, ∃ η : ℝ, 0 < η ∧
      ∀ x : ℝ, 0 < x → x < η → ψ x ≤ 2 * ((k + 2 : ℝ) ^ (-2 * Δ)) := by
    intro k
    have hε : (0 : ℝ) < 2 * ((k + 2 : ℝ) ^ (-2 * Δ)) := by positivity
    obtain ⟨η, hη0, hη_bound⟩ := (Metric.tendsto_nhdsWithin_nhds.mp hψ_tend) _ hε
    refine ⟨η, hη0, fun x hx0 hxη ↦ ?_⟩
    have hdist : dist x 0 < η := by rwa [Real.dist_eq, sub_zero, abs_of_pos hx0]
    have hdist_ψ := hη_bound hx0 hdist
    rw [Real.dist_eq, sub_zero] at hdist_ψ
    exact (le_abs_self _).trans hdist_ψ.le
  choose ηOf hη_pos hη_bound using hη
  let δOf : ℕ → ℝ := decSeq ηOf
  have hδ_pos : ∀ k, 0 < δOf k := decSeq_pos hη_pos
  have hδ_tend : Tendsto δOf atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      ((tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).comp
        (tendsto_add_atTop_nat 1))
      (fun k ↦ (hδ_pos k).le) (fun k ↦ decSeq_le_half_pow ηOf k)
  let n : ℤ → ℤ := fastOddFreq δOf
  let nPos : ℕ+ → ℤ := fun k ↦ n (k : ℤ)
  have hpos_n : ∀ k : ℕ+, 0 < nPos k := fun k ↦ by
    dsimp [nPos, n]; rw [fastOddFreq_pos]; exact_mod_cast fastScaleNat_pos δOf (k : ℕ)
  have hmono_n : StrictMono nPos := fun a b hab ↦
    (isStrictFreqSeq_fastOddFreq δOf).isAdmFreqSeq.strictMono_pos
      (by exact_mod_cast a.pos) (by exact_mod_cast hab)
  have hge_super : ∀ k : ℕ+, (1 : ℕ+) ≤ k → (superlacunarNatFreq k : ℤ) ≤ nPos k := fun k _ ↦ by
    dsimp [nPos, n]; rw [fastOddFreq_pos]
    exact_mod_cast superlacunarNatFreq_le_fastScaleNat δOf (k : ℕ)
  refine ⟨n, isSuperlacunarFreqSeq_fastOddFreq δOf, fun k ↦ fastOddFreq_neg δOf k,
    isGaussianProcess_realGaussProcess n hΔ_half,
    fun t ↦ integral_realGaussProcess_eq_zero n hΔ_half t,
    fun t s ↦ covariance_realGaussProcess n hΔ_half t s,
    ae_continuous_realGaussProcess n hΔ,
    ae_periodic_realGaussProcess n hΔ,
    not_ferniqueIntegralFinite_stationaryCosCov_of_superlacunar_ge hpos_n hmono_n hge_super hΔ_half,
    ⟨δOf 1, hδ_pos 1, fun δ hδ0 hδ1 ↦ ?_⟩⟩
  let r : ℝ → ℝ := stationaryCosCov nPos Δ
  have hr_eq : (fun t ↦ (r t : ℂ)) = fun t ↦ (cosCovFun nPos Δ t : ℂ) := rfl
  have hper : Function.Periodic (fun t ↦ (r t : ℂ)) (2 * Real.pi) := fun t ↦ by
    dsimp only [r]; rw [periodic_stationaryCosCov nPos Δ t]
  have hcont : Continuous (fun t ↦ (r t : ℂ)) :=
    Complex.continuous_ofReal.comp (continuous_stationaryCosCov nPos hΔ_half)
  have h_exists_m : ∃ m : ℕ, 1 ≤ m ∧ δOf m ≤ δ := by
    obtain ⟨M, hM⟩ := Metric.tendsto_atTop.mp hδ_tend δ hδ0
    refine ⟨max M 1, le_max_right _ _, ?_⟩
    have hdist := hM (max M 1) (le_max_left _ _)
    rw [Real.dist_eq, sub_zero, abs_of_pos (hδ_pos _)] at hdist
    exact hdist.le
  let m : ℕ := Nat.find h_exists_m
  have hm_spec : 1 ≤ m ∧ δOf m ≤ δ := Nat.find_spec h_exists_m
  have hm_ge2 : 2 ≤ m := by
    by_contra hm_lt
    have hm1 : m = 1 := by omega
    rw [hm1] at hm_spec
    linarith [hm_spec.2]
  have hm1_pos : 1 ≤ m - 1 := by omega
  have hδ_lt_prev : δ < δOf (m - 1) := by
    by_contra hle
    push Not at hle
    exact Nat.find_min h_exists_m (by omega : m - 1 < m) ⟨hm1_pos, hle⟩
  have hδ_lt_η : δ < ηOf (m - 1) := hδ_lt_prev.trans_le (decSeq_le_self ηOf (m - 1))
  have hψ_le : ψ δ ≤ 2 * ((m : ℝ) ^ (-2 * Δ)) := by
    have h := hη_bound (m - 1) δ hδ0 hδ_lt_η
    have hm_cast : ((m - 1 : ℕ) + 2 : ℝ) = (m : ℝ) + 1 := by
      have : (m - 1 : ℕ) + 1 = m := Nat.sub_add_cancel hm_spec.1
      exact_mod_cast congrArg (· + 1) this
    have hle_pow : ((m - 1 : ℕ) + 2 : ℝ) ^ (-2 * Δ) ≤ (m : ℝ) ^ (-2 * Δ) := by
      have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm_spec.1
      exact Real.rpow_le_rpow_of_nonpos hm_pos (by linarith) (by linarith)
    linarith
  let mp : ℕ+ := ⟨m, hm_spec.1⟩
  have h_pi_le : Real.pi / (nPos mp : ℝ) ≤ δ := by
    have hpi := pi_div_fastScaleNat_le δOf hm_spec.1 (hδ_pos m)
    have h_eq : nPos mp = (fastScaleNat δOf m : ℤ) := by
      simpa [nPos, n, mp] using fastOddFreq_pos δOf mp
    rw [h_eq]
    exact hpi.trans hm_spec.2
  have hcoeff := norm_coeff_le_half_modCont_cosCovFun hpos_n hmono_n hΔ_half mp
  have hmono_mod := modCont_mono_of_periodic_continuous hper hcont h_pi_le
  have hmod_ge : 2 * (m : ℝ) ^ (-2 * Δ) ≤ modCont (fun t ↦ (r t : ℂ)) δ := by
    have hcoeff' : (m : ℝ) ^ (-2 * Δ) ≤
        (1 / 2 : ℝ) * modCont (fun t ↦ (r t : ℂ)) (Real.pi / (nPos mp : ℝ)) := by
      simpa [hr_eq, mp] using hcoeff
    linarith
  exact hψ_le.trans hmod_ge

end RoughCovarianceSynthesis

end Papers.arxiv_2110_01998

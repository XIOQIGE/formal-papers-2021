module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Addea Gupta, "Diophantus Equations and
   Partially Ordered Sets", arXiv:2105.10710, https://arxiv.org/abs/2105.10710. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Nat.Factorial.Basic

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Gamma.BohrMollerup
import Mathlib.Analysis.SpecialFunctions.Gamma.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import «Papers».arxiv_2105_10710.GammaBounds

/-!
# Factorial Ratio Monotonicity (Theorem 3.2(i)–(ii))

This file formalizes the sequences `x! / x^x` and `x / ((x - 1)!)^(1/(x - 1))` and proves strict
decrease of their consecutive ratios, used in Theorem 3.2(i)–(ii) of Addea Gupta, *Diophantus
Equations and Partially Ordered Sets* (`arXiv:2105.10710`).

## Main declarations

* `Papers.arxiv_2105_10710.factorialDivSelfPow`,
  `Papers.arxiv_2105_10710.strictAnti_ratio_factorialDivSelfPow`:
  strict decrease of consecutive ratios for `x ↦ x! / x^x` (`f(0) = 1`).
* `Papers.arxiv_2105_10710.selfDivFactorialRoot`,
  `Papers.arxiv_2105_10710.strictAnti_ratio_selfDivFactorialRoot`:
  strict decrease of consecutive ratios for `x ↦ x / ((x - 1)!)^(1/(x - 1))`.
-/

public section

noncomputable section

namespace Papers.arxiv_2105_10710

open scoped Nat Real Topology
open Set Filter

private theorem differentiableAt_real_Gamma_of_pos {x : ℝ} (hx : 0 < x) :
    DifferentiableAt ℝ Real.Gamma x :=
  Real.differentiableAt_Gamma fun m ↦ by linarith [Nat.cast_nonneg (α := ℝ) m]

private theorem differentiableAt_log_Gamma_of_pos {x : ℝ} (hx : 0 < x) :
    DifferentiableAt ℝ (Real.log ∘ Real.Gamma) x :=
  (differentiableAt_real_Gamma_of_pos hx).log (Real.Gamma_pos_of_pos hx).ne'

/-! ### Sequence 1: `x! / x^x` (Theorem 3.2(i)) -/

/-- The sequence `f(0) = 1`, `f(x) = x! / x^x` for `x ≥ 1` (Theorem 3.2(i)). -/
@[nolint defsWithUnderscore]
def factorialDivSelfPow (x : ℕ) : ℝ :=
  if x = 0 then 1 else (x ! : ℝ) / (x : ℝ) ^ x

theorem factorialDivSelfPow_def (x : ℕ) :
    factorialDivSelfPow x = if x = 0 then 1 else (x ! : ℝ) / (x : ℝ) ^ x := by
  rw [factorialDivSelfPow]

@[simp] theorem factorialDivSelfPow_zero : factorialDivSelfPow 0 = 1 := by
  simp [factorialDivSelfPow]

@[simp] theorem factorialDivSelfPow_one : factorialDivSelfPow 1 = 1 := by
  simp [factorialDivSelfPow]

theorem factorialDivSelfPow_of_pos {x : ℕ} (hx : 0 < x) :
    factorialDivSelfPow x = (x ! : ℝ) / (x : ℝ) ^ x := by simp [factorialDivSelfPow, hx.ne']

theorem factorialDivSelfPow_pos (x : ℕ) : 0 < factorialDivSelfPow x := by
  rcases Nat.eq_zero_or_pos x with rfl | hx
  · simp
  · rw [factorialDivSelfPow_of_pos hx]; positivity

private theorem ratio_factorialDivSelfPow_eq_exp {x : ℕ} (hx : 1 ≤ x) :
    factorialDivSelfPow (x + 1) / factorialDivSelfPow x =
      Real.exp ((x : ℝ) * Real.log (1 - 1 / ((x : ℝ) + 1))) := by
  have hx_pos : (0 : ℝ) < x := by exact_mod_cast (by omega : 0 < x)
  have hx1_pos : (0 : ℝ) < (x : ℝ) + 1 := by linarith
  rw [factorialDivSelfPow_of_pos (by omega : 0 < x + 1), factorialDivSelfPow_of_pos hx]
  have hfac : ((x + 1)! : ℝ) = ((x : ℝ) + 1) * (x ! : ℝ) := by
    rw [Nat.factorial_succ]; push_cast; ring
  have hpow : ((x + 1 : ℕ) : ℝ) ^ (x + 1) = ((x : ℝ) + 1) * ((x : ℝ) + 1) ^ x := by
    push_cast; rw [pow_succ']
  have hratio :
      (((x + 1)! : ℝ) / ((x + 1 : ℕ) : ℝ) ^ (x + 1)) / ((x ! : ℝ) / (x : ℝ) ^ x) =
        (1 - 1 / ((x : ℝ) + 1)) ^ x := by
    rw [hfac, hpow]
    have h1 : 1 - 1 / ((x : ℝ) + 1) = (x : ℝ) / ((x : ℝ) + 1) := by field_simp [hx1_pos.ne']; ring
    rw [h1, div_pow]
    field_simp [hx_pos.ne', hx1_pos.ne', (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero x))]
  rw [hratio, ← Real.rpow_natCast, Real.rpow_def_of_pos]
  · ring_nf
  · have : (1 : ℝ) / ((x : ℝ) + 1) < 1 := by rw [div_lt_one hx1_pos]; linarith
    linarith

private theorem strictAntiOn_log_ratio_model :
    StrictAntiOn (fun t : ℝ ↦ (t - 1) * Real.log (1 - 1 / t)) (Ici (2 : ℝ)) := by
  let h : ℝ → ℝ := fun t ↦ (t - 1) * Real.log (1 - 1 / t)
  refine strictAntiOn_of_deriv_neg (convex_Ici (2 : ℝ)) ?_ ?_
  · intro t ht
    have ht2 : (2 : ℝ) ≤ t := mem_Ici.mp ht
    have hpos : 0 < 1 - 1 / t := by rw [sub_pos, div_lt_one (by linarith)]; linarith
    exact ((continuousAt_id.sub continuousAt_const).mul
      ((continuousAt_const.sub (continuousAt_const.div₀ continuousAt_id
        (by dsimp; linarith))).log hpos.ne')).continuousWithinAt
  · intro t ht
    rw [interior_Ici] at ht
    have ht2 : (2 : ℝ) < t := mem_Ioi.mp ht
    have ht_pos : 0 < t := by linarith
    have hpos : 0 < 1 - 1 / t := by rw [sub_pos, div_lt_one ht_pos]; linarith
    have hne1 : 1 - 1 / t ≠ 1 := by have : 0 < 1 / t := one_div_pos.mpr ht_pos; linarith
    have hd_sub : HasDerivAt (fun u : ℝ ↦ 1 - 1 / u) (1 / t ^ 2) t := by
      refine (((hasDerivAt_const t (1 : ℝ)).sub
        ((hasDerivAt_id' t).inv ht_pos.ne')).congr_of_eventuallyEq
          (Eventually.of_forall fun u ↦ by simp [one_div])).congr_deriv ?_
      ring
    have hd_h : HasDerivAt h (Real.log (1 - 1 / t) + 1 / t) t := by
      dsimp only [h]
      refine (((hasDerivAt_id' t).sub_const (1 : ℝ)).mul
        ((Real.hasDerivAt_log hpos.ne').comp t hd_sub)).congr_deriv ?_
      dsimp only [Function.comp_apply]
      have h1t : 1 - 1 / t = (t - 1) / t := by field_simp [ht_pos.ne']
      rw [h1t]; field_simp [ht_pos.ne', (show t - 1 ≠ 0 by linarith)]
    rw [hd_h.deriv]
    linarith [Real.log_lt_sub_one_of_pos hpos hne1]

/-- Consecutive ratios `f(x + 1) / f(x)` of `factorialDivSelfPow` are strictly decreasing. -/
theorem strictAnti_ratio_factorialDivSelfPow :
    StrictAnti fun x : ℕ ↦ factorialDivSelfPow (x + 1) / factorialDivSelfPow x := by
  refine strictAnti_nat_of_succ_lt fun x ↦ ?_
  rcases eq_or_ne x 0 with rfl | hx
  · simp only [Nat.reduceAdd, factorialDivSelfPow_zero, factorialDivSelfPow_one,
      factorialDivSelfPow_of_pos (by decide : 0 < 2)]
    norm_num
  · have hx1 : 1 ≤ x := Nat.one_le_iff_ne_zero.mpr hx
    have hxR : (1 : ℝ) ≤ x := by exact_mod_cast hx1
    rw [ratio_factorialDivSelfPow_eq_exp hx1,
      ratio_factorialDivSelfPow_eq_exp (by omega : 1 ≤ x + 1), Real.exp_lt_exp]
    have h1 : ((x + 1 : ℕ) : ℝ) * Real.log (1 - 1 / (((x + 1 : ℕ) : ℝ) + 1)) =
        (((x : ℝ) + 2) - 1) * Real.log (1 - 1 / ((x : ℝ) + 2)) := by
      push_cast; congr 1
      · ring
      · congr 2; ring
    have h2 : (x : ℝ) * Real.log (1 - 1 / ((x : ℝ) + 1)) =
        (((x : ℝ) + 1) - 1) * Real.log (1 - 1 / ((x : ℝ) + 1)) := by ring_nf
    rw [h1, h2]
    exact strictAntiOn_log_ratio_model (mem_Ici.mpr (by linarith)) (mem_Ici.mpr (by linarith))
      (by linarith)

/-! ### Sequence 2: `x / ((x - 1)!)^(1/(x - 1))` (Theorem 3.2(ii)) -/

/-- The sequence `f(0) = 1`, `f(1) = 3/2`, `f(x) = x / ((x - 1)!)^(1/(x - 1))` for `x ≥ 2`
(Theorem 3.2(ii)). -/
@[nolint defsWithUnderscore]
def selfDivFactorialRoot (x : ℕ) : ℝ :=
  if x = 0 then 1 else if x = 1 then 3 / 2 else (x : ℝ) / ((x - 1)! : ℝ) ^ (1 / ((x : ℝ) - 1))

theorem selfDivFactorialRoot_def (x : ℕ) :
    selfDivFactorialRoot x =
      if x = 0 then 1 else if x = 1 then 3 / 2 else
        (x : ℝ) / ((x - 1)! : ℝ) ^ (1 / ((x : ℝ) - 1)) := by
  rw [selfDivFactorialRoot]

@[simp] theorem selfDivFactorialRoot_zero : selfDivFactorialRoot 0 = 1 := by
  simp [selfDivFactorialRoot]

@[simp] theorem selfDivFactorialRoot_one : selfDivFactorialRoot 1 = 3 / 2 := by
  simp [selfDivFactorialRoot]

theorem selfDivFactorialRoot_of_two_le {x : ℕ} (hx : 2 ≤ x) :
    selfDivFactorialRoot x = (x : ℝ) / ((x - 1)! : ℝ) ^ (1 / ((x : ℝ) - 1)) := by
  have hx0 : x ≠ 0 := by omega
  have hx1 : x ≠ 1 := by omega
  simp [selfDivFactorialRoot, hx0, hx1]

theorem selfDivFactorialRoot_pos (x : ℕ) : 0 < selfDivFactorialRoot x := by
  rcases eq_or_ne x 0 with rfl | hx0
  · simp
  · rcases eq_or_ne x 1 with rfl | hx1
    · norm_num
    · rw [selfDivFactorialRoot_of_two_le (by omega)]; positivity

private theorem real_ineq_selfDivFactorialRoot {m : ℕ} (hm : 3 ≤ m) :
    (((m + 1 : ℝ) * (m + 3)) ^ (m * (m + 1) * (m + 2))) *
        ((m + 1 : ℝ) ^ (m * (m + 3))) <
      ((m + 2 : ℝ) ^ (m * (m + 1) * (2 * m + 5))) * ((m ! : ℝ) ^ 2) := by
  by_cases hm9 : m ≤ 9
  · norm_cast
    have h_of_ratio {a b : ℕ} (hb : 0 < b)
        (h1 : ((m + 1) * (m + 3)) ^ (m + 2) * (m + 1) * a ≤ b * (m + 2) ^ (2 * m + 5))
        (h2 : b ^ (m * (m + 1)) * (m + 1) ^ (2 * m) < a ^ (m * (m + 1)) * (m !) ^ 2) :
        ((m + 1) * (m + 3)) ^ (m * (m + 1) * (m + 2)) * (m + 1) ^ (m * (m + 3)) <
          (m + 2) ^ (m * (m + 1) * (2 * m + 5)) * (m !) ^ 2 := by
      have hp := Nat.pow_le_pow_left h1 (m * (m + 1))
      simp only [Nat.mul_pow, ← pow_mul] at hp
      rw [show (m + 2) * (m * (m + 1)) = m * (m + 1) * (m + 2) by ring,
        show (2 * m + 5) * (m * (m + 1)) = m * (m + 1) * (2 * m + 5) by ring] at hp
      have hmul := Nat.mul_lt_mul_of_le_of_lt hp h2 (by positivity)
      rw [show m * (m + 3) = m * (m + 1) + 2 * m by ring, pow_add,
        Nat.mul_pow (m + 1) (m + 3)]
      refine Nat.lt_of_mul_lt_mul_right (a := a ^ (m * (m + 1)) * b ^ (m * (m + 1))) ?_
      linarith
    rcases eq_or_ne m 3 with rfl | _
    · norm_num
    rcases eq_or_ne m 4 with rfl | _
    · exact h_of_ratio (a := 7) (b := 5) (by decide) (by decide) (by decide)
    rcases eq_or_ne m 5 with rfl | _
    · exact h_of_ratio (a := 4) (b := 3) (by decide) (by decide) (by decide)
    rcases eq_or_ne m 6 with rfl | _
    · exact h_of_ratio (a := 9) (b := 7) (by decide) (by decide) (by decide)
    rcases eq_or_ne m 7 with rfl | _
    · exact h_of_ratio (a := 5) (b := 4) (by decide) (by decide) (by decide)
    rcases eq_or_ne m 8 with rfl | _
    · exact h_of_ratio (a := 11) (b := 9) (by decide) (by decide) (by decide)
    have hm_eq9 : m = 9 := by omega
    subst hm_eq9; exact h_of_ratio (a := 6) (b := 5) (by decide) (by decide) (by decide)
  · have hm10 : 10 ≤ m := by omega
    have hmR : (10 : ℝ) ≤ m := Nat.cast_le.mpr hm10
    have hm_pos : (0 : ℝ) < m := by linarith
    have hm1 : (0 : ℝ) < (m : ℝ) + 1 := by linarith
    have hm2 : (0 : ℝ) < (m : ℝ) + 2 := by linarith
    have hfac_pos : (0 : ℝ) < (m ! : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos m)
    have h09 : (0.9 : ℝ) < Real.log (2 * Real.pi) / 2 := by
      have he95 : Real.exp (9 / 5) < 2 * Real.pi := by
        have hpow : (Real.exp (9 / 5)) ^ 5 < (2 * Real.pi) ^ 5 := by
          calc (Real.exp (9 / 5)) ^ 5 = (Real.exp 1) ^ 9 := by
                rw [← Real.exp_nat_mul, ← Real.exp_nat_mul]; norm_num
            _ ≤ (2.72 : ℝ) ^ 9 := pow_le_pow_left₀ (Real.exp_pos 1).le
                (by linarith [Real.exp_one_lt_d9]) 9
            _ < (6.28 : ℝ) ^ 5 := by norm_num
            _ ≤ (2 * Real.pi) ^ 5 := pow_le_pow_left₀ (by norm_num)
                (by linarith [Real.pi_gt_d2]) 5
        exact lt_of_pow_lt_pow_left₀ 5 (by positivity) hpow
      linarith [Real.log_lt_log (Real.exp_pos _) he95, Real.log_exp (9 / 5 : ℝ)]
    have hfac_pow :
        ((m + 1 : ℝ) ^ (2 * m)) * (m : ℝ) <
          Real.exp (2 * (m : ℝ) + 0.2) * ((m ! : ℝ) ^ 2) := by
      have hG := log_Gamma_nat_ge_stirling (by omega : 2 ≤ m)
      have hfac_eq : (m ! : ℝ) = (m : ℝ) * Real.Gamma m := by
        rw [← Real.Gamma_nat_eq_factorial, Real.Gamma_add_one hm_pos.ne']
      have hlog_fac : Real.log (m ! : ℝ) = Real.log m + Real.log (Real.Gamma m) := by
        rw [hfac_eq, Real.log_mul hm_pos.ne' (Real.Gamma_pos_of_pos hm_pos).ne']
      have hlog_step : Real.log ((m : ℝ) + 1) - Real.log m ≤ 1 / (m : ℝ) := by
        rw [← Real.log_div hm1.ne' hm_pos.ne']
        have hle := Real.log_le_sub_one_of_pos (div_pos hm1 hm_pos)
        have hsub : ((m : ℝ) + 1) / (m : ℝ) - 1 = 1 / (m : ℝ) := by field_simp [hm_pos.ne']; ring
        linarith
      have hmul_step : (m : ℝ) * (Real.log ((m : ℝ) + 1) - Real.log m) ≤ 1 := by
        calc (m : ℝ) * (Real.log ((m : ℝ) + 1) - Real.log m)
            ≤ (m : ℝ) * (1 / (m : ℝ)) := mul_le_mul_of_nonneg_left hlog_step hm_pos.le
          _ = 1 := mul_one_div_cancel hm_pos.ne'
      have hmul2 : Real.log ((m : ℝ) + 1) * (2 * (m : ℝ)) ≤ 2 * ((m : ℝ) * Real.log m) + 2 := by
        nlinarith
      have hG2 : 2 * ((m : ℝ) * Real.log m) - Real.log m - 2 * (m : ℝ) + 1.8 <
          2 * Real.log (Real.Gamma m) := by nlinarith
      have hlog_ineq :
          Real.log ((m : ℝ) + 1) * ((2 * m : ℕ) : ℝ) <
            (2 * (m : ℝ) + 0.2 - Real.log m) + Real.log (m ! : ℝ) * ((2 : ℕ) : ℝ) := by
        push_cast; linarith
      have hexp_lt := Real.exp_lt_exp.mpr hlog_ineq
      rw [← Real.rpow_def_of_pos hm1, Real.rpow_natCast, Real.exp_add, Real.exp_sub,
        Real.exp_log hm_pos, ← Real.rpow_def_of_pos hfac_pos, Real.rpow_natCast,
        div_mul_eq_mul_div] at hexp_lt
      exact (lt_div_iff₀ hm_pos).mp hexp_lt
    have hq1 :
        (((m + 1 : ℝ) * (m + 3)) / (m + 2) ^ 2) ^ (m * (m + 1) * (m + 2)) ≤
          Real.exp (-((m : ℝ) * ((m : ℝ) + 1) / ((m : ℝ) + 2))) := by
      have hbase : ((m + 1 : ℝ) * (m + 3)) / (m + 2) ^ 2 ≤ Real.exp (-(1 / ((m : ℝ) + 2) ^ 2)) := by
        rw [show ((m + 1 : ℝ) * (m + 3)) / (m + 2) ^ 2 = 1 + -(1 / ((m : ℝ) + 2) ^ 2) by
          field_simp [hm2.ne']; ring]
        linarith [Real.add_one_le_exp (-(1 / ((m : ℝ) + 2) ^ 2))]
      have hpow := pow_le_pow_left₀ (by positivity) hbase (m * (m + 1) * (m + 2))
      rw [← Real.exp_nat_mul] at hpow
      refine hpow.trans (Real.exp_le_exp.mpr ?_)
      push_cast; field_simp [hm2.ne']; nlinarith
    have hq2 :
        ((m + 1 : ℝ) / ((m : ℝ) + 2)) ^ (m * (m + 1)) ≤
          Real.exp (-((m : ℝ) * ((m : ℝ) + 1) / ((m : ℝ) + 2))) := by
      have hbase : (m + 1 : ℝ) / ((m : ℝ) + 2) ≤ Real.exp (-(1 / ((m : ℝ) + 2))) := by
        rw [show (m + 1 : ℝ) / ((m : ℝ) + 2) = 1 + -(1 / ((m : ℝ) + 2)) by
          field_simp [hm2.ne']; ring]
        linarith [Real.add_one_le_exp (-(1 / ((m : ℝ) + 2)))]
      have hpow := pow_le_pow_left₀ (by positivity) hbase (m * (m + 1))
      rw [← Real.exp_nat_mul] at hpow
      refine hpow.trans (Real.exp_le_exp.mpr ?_)
      push_cast; field_simp [hm2.ne']; nlinarith
    have hexp_bound :
        Real.exp (-((m : ℝ) * ((m : ℝ) + 1) / ((m : ℝ) + 2))) *
          (Real.exp (-((m : ℝ) * ((m : ℝ) + 1) / ((m : ℝ) + 2))) *
            Real.exp (2 * (m : ℝ) + 0.2)) < (m : ℝ) := by
      rw [← Real.exp_add, ← Real.exp_add]
      have harg :
          -((m : ℝ) * ((m : ℝ) + 1) / ((m : ℝ) + 2)) +
            (-((m : ℝ) * ((m : ℝ) + 1) / ((m : ℝ) + 2)) + (2 * (m : ℝ) + 0.2)) < 11 / 5 := by
        field_simp [hm2.ne']; linarith
      have he272 : Real.exp 1 ≤ 2.72 := by linarith [Real.exp_one_lt_d9]
      have hfifth : (Real.exp (11 / 5)) ^ 5 < (m : ℝ) ^ 5 := by
        calc (Real.exp (11 / 5)) ^ 5 = Real.exp 11 := by rw [← Real.exp_nat_mul]; norm_num
          _ = (Real.exp 1) ^ 11 := by rw [← Real.exp_nat_mul]; norm_num
          _ ≤ (2.72 : ℝ) ^ 11 := pow_le_pow_left₀ (Real.exp_pos 1).le he272 11
          _ < (10 : ℝ) ^ 5 := by norm_num
          _ ≤ (m : ℝ) ^ 5 := pow_le_pow_left₀ (by norm_num) hmR 5
      exact (Real.exp_lt_exp.mpr harg).trans (lt_of_pow_lt_pow_left₀ 5 hm_pos.le hfifth)
    have hmain :
        (((m + 1 : ℝ) * (m + 3)) / (m + 2) ^ 2) ^ (m * (m + 1) * (m + 2)) *
          (((m + 1 : ℝ) / ((m : ℝ) + 2)) ^ (m * (m + 1)) * Real.exp (2 * (m : ℝ) + 0.2)) <
        (m : ℝ) := by
      have hprod2 :
          ((m + 1 : ℝ) / ((m : ℝ) + 2)) ^ (m * (m + 1)) * Real.exp (2 * (m : ℝ) + 0.2) ≤
            Real.exp (-((m : ℝ) * ((m : ℝ) + 1) / ((m : ℝ) + 2))) *
              Real.exp (2 * (m : ℝ) + 0.2) := mul_le_mul_of_nonneg_right hq2 (by positivity)
      exact (mul_le_mul hq1 hprod2 (by positivity) (by positivity)).trans_lt hexp_bound
    rw [show m * (m + 1) * (2 * m + 5) = 2 * (m * (m + 1) * (m + 2)) + m * (m + 1) by ring,
      pow_add, pow_mul ((m + 2 : ℝ)) 2,
      show m * (m + 3) = m * (m + 1) + 2 * m by ring, pow_add]
    refine lt_of_mul_lt_mul_right ?_ hm_pos.le
    have hstep1 :
        (((m + 1 : ℝ) * (m + 3)) ^ (m * (m + 1) * (m + 2))) *
            (((m + 1 : ℝ) ^ (m * (m + 1))) * (((m + 1 : ℝ) ^ (2 * m)) * (m : ℝ))) <
          (((m + 1 : ℝ) * (m + 3)) ^ (m * (m + 1) * (m + 2))) *
            (((m + 1 : ℝ) ^ (m * (m + 1))) *
              (Real.exp (2 * (m : ℝ) + 0.2) * ((m ! : ℝ) ^ 2))) := by gcongr
    rw [div_pow, div_pow] at hmain
    field_simp [hm2.ne'] at hmain
    have hmul_fac := mul_lt_mul_of_pos_right hmain (pow_pos hfac_pos 2)
    calc
      _ = (((m + 1 : ℝ) * (m + 3)) ^ (m * (m + 1) * (m + 2))) *
            (((m + 1 : ℝ) ^ (m * (m + 1))) * (((m + 1 : ℝ) ^ (2 * m)) * (m : ℝ))) := by ring
      _ < (((m + 1 : ℝ) * (m + 3)) ^ (m * (m + 1) * (m + 2))) *
            (((m + 1 : ℝ) ^ (m * (m + 1))) *
              (Real.exp (2 * (m : ℝ) + 0.2) * ((m ! : ℝ) ^ 2))) := hstep1
      _ = (((m + 1 : ℝ) * (m + 3)) ^ (m * (m + 1) * (m + 2)) *
            (m + 1 : ℝ) ^ (m * (m + 1)) * Real.exp ((m : ℝ) * 2 + 0.2)) * ((m ! : ℝ) ^ 2) := by
          ring_nf
      _ < ((m : ℝ) * ((m + 2 : ℝ) ^ 2) ^ (m * (m + 1) * (m + 2)) *
            (m + 2 : ℝ) ^ (m * (m + 1))) * ((m ! : ℝ) ^ 2) := hmul_fac
      _ = _ := by ring

private theorem ratio_selfDivFactorialRoot_succ_lt_of_le_24 {x : ℕ} (_hx : x ≤ 24) :
    selfDivFactorialRoot (x + 2) / selfDivFactorialRoot (x + 1) <
      selfDivFactorialRoot (x + 1) / selfDivFactorialRoot x := by
  rw [div_lt_div_iff₀ (selfDivFactorialRoot_pos (x + 1)) (selfDivFactorialRoot_pos x)]
  rcases eq_or_ne x 0 with rfl | hx0
  · simp only [Nat.reduceAdd, selfDivFactorialRoot_zero, selfDivFactorialRoot_one,
      selfDivFactorialRoot_of_two_le le_rfl]
    norm_num
  · rcases eq_or_ne x 1 with rfl | hx1
    · simp only [Nat.reduceAdd, selfDivFactorialRoot_one, selfDivFactorialRoot_of_two_le le_rfl,
        selfDivFactorialRoot_of_two_le (by decide : 2 ≤ 3)]
      norm_num; rw [← Real.sqrt_eq_rpow]
      have hsqrt_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr zero_lt_two
      have hmul : 3 / Real.sqrt 2 * (3 / 2) < 4 ↔ 9 < 8 * Real.sqrt 2 := by
        rw [div_mul_div_comm, div_lt_iff₀ (by positivity)]; ring_nf
      rw [hmul]
      have hsq : (9 : ℝ) ^ 2 < (8 * Real.sqrt 2) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt zero_le_two]; norm_num
      nlinarith
    · set m : ℕ := x - 1
      have hm_nat : 0 < m := by omega
      rw [(by omega : x + 2 = m + 3), (by omega : x + 1 = m + 2), (by omega : x = m + 1),
        selfDivFactorialRoot_of_two_le (by omega : 2 ≤ m + 1),
        selfDivFactorialRoot_of_two_le (by omega : 2 ≤ m + 2),
        selfDivFactorialRoot_of_two_le (by omega : 2 ≤ m + 3),
        show m + 3 - 1 = m + 2 by omega, show m + 2 - 1 = m + 1 by omega,
        show m + 1 - 1 = m by omega,
        (by push_cast; ring : ((m + 1 : ℕ) : ℝ) - 1 = (m : ℝ)),
        (by push_cast; ring : ((m + 2 : ℕ) : ℝ) - 1 = (m : ℝ) + 1),
        (by push_cast; ring : ((m + 3 : ℕ) : ℝ) - 1 = (m : ℝ) + 2)]
      have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm_nat
      have hm1_pos : (0 : ℝ) < (m : ℝ) + 1 := by linarith
      have hm2_pos : (0 : ℝ) < (m : ℝ) + 2 := by linarith
      let P : ℕ := m * (m + 1) * (m + 2)
      suffices hpow :
          (((m + 3 : ℕ) : ℝ) / ((m + 2)! : ℝ) ^ (1 / ((m : ℝ) + 2)) *
            (((m + 1 : ℕ) : ℝ) / (m ! : ℝ) ^ (1 / (m : ℝ)))) ^ P <
          (((m + 2 : ℕ) : ℝ) / ((m + 1)! : ℝ) ^ (1 / ((m : ℝ) + 1)) *
            (((m + 2 : ℕ) : ℝ) / ((m + 1)! : ℝ) ^ (1 / ((m : ℝ) + 1)))) ^ P from
        lt_of_pow_lt_pow_left₀ P (by positivity) hpow
      have hpow0 : ((m ! : ℝ) ^ (1 / (m : ℝ))) ^ P = ((m ! : ℝ) ^ ((m + 1) * (m + 2))) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity), ← Real.rpow_natCast]
        congr 1; dsimp [P]; push_cast; rw [one_div_mul_eq_div, div_eq_iff hm_pos.ne']; ring
      have hpow1 :
          (((m + 1)! : ℝ) ^ (1 / ((m : ℝ) + 1))) ^ P = (((m + 1)! : ℝ) ^ (m * (m + 2))) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity), ← Real.rpow_natCast]
        congr 1; dsimp [P]; push_cast; rw [one_div_mul_eq_div, div_eq_iff hm1_pos.ne']; ring
      have hpow2 :
          (((m + 2)! : ℝ) ^ (1 / ((m : ℝ) + 2))) ^ P = (((m + 2)! : ℝ) ^ (m * (m + 1))) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity), ← Real.rpow_natCast]
        congr 1; dsimp [P]; push_cast; field_simp [hm2_pos.ne']
      simp only [mul_pow, div_pow, hpow0, hpow1, hpow2]
      rw [div_mul_div_comm, div_mul_div_comm, div_lt_div_iff₀ (by positivity) (by positivity)]
      norm_cast
      have hfac1 : (m + 1)! = (m + 1) * m ! := Nat.factorial_succ m
      rw [hfac1, show (m + 2)! = (m + 2) * ((m + 1) * m !) by rw [Nat.factorial_succ, hfac1]]
      simp only [Nat.mul_pow]
      rcases eq_or_ne m 1 with hm1 | _; · dsimp only [P]; rw [hm1]; norm_num
      rcases eq_or_ne m 2 with hm2 | _; · dsimp only [P]; rw [hm2]; norm_num
      have hcore : ((m + 1) * (m + 3)) ^ (m * (m + 1) * (m + 2)) * (m + 1) ^ (m * (m + 3)) <
          (m + 2) ^ (m * (m + 1) * (2 * m + 5)) * (m !) ^ 2 := by
        exact_mod_cast real_ineq_selfDivFactorialRoot (by omega)
      dsimp only [P]
      have h1 : (m + 1) ^ (m * (m + 1) * (m + 2)) *
            ((m + 1) ^ (m * (m + 2)) * (m + 1) ^ (m * (m + 2))) =
          (m + 1) ^ (m * (m + 1) * (m + 2)) *
            ((m + 1) ^ (m * (m + 3)) * (m + 1) ^ (m * (m + 1))) := by
        rw [← pow_add, ← pow_add, ← pow_add, ← pow_add]; congr 1; ring
      have h2 : (m !) ^ (m * (m + 2)) * (m !) ^ (m * (m + 2)) = (m !) ^ (2 * (m * (m + 2))) := by
        rw [← pow_add, ← two_mul]
      have h3 : (m + 2) ^ (m * (m + 1) * (m + 2)) * (m + 2) ^ (m * (m + 1) * (m + 2)) *
            (m + 2) ^ (m * (m + 1)) = (m + 2) ^ (m * (m + 1) * (2 * m + 5)) := by
        rw [← pow_add, ← pow_add]; congr 1; ring
      have h4 : (m !) ^ (m * (m + 1)) * (m !) ^ ((m + 1) * (m + 2)) =
          (m !) ^ 2 * (m !) ^ (2 * (m * (m + 2))) := by rw [← pow_add, ← pow_add]; congr 1; ring
      rw [← Nat.mul_pow (m + 3) (m + 1), mul_comm (m + 3) (m + 1)]
      calc
        _ = (((m + 1) * (m + 3)) ^ (m * (m + 1) * (m + 2)) * (m + 1) ^ (m * (m + 3))) *
              ((m !) ^ (2 * (m * (m + 2))) * (m + 1) ^ (m * (m + 1))) := by
            linear_combination (m + 3) ^ (m * (m + 1) * (m + 2)) * h1 +
              (m + 1) ^ (m * (m + 1) * (m + 2)) * (m + 1) ^ (m * (m + 3)) *
                (m + 1) ^ (m * (m + 1)) * h2
        _ < ((m + 2) ^ (m * (m + 1) * (2 * m + 5)) * (m !) ^ 2) *
              ((m !) ^ (2 * (m * (m + 2))) * (m + 1) ^ (m * (m + 1))) :=
            Nat.mul_lt_mul_of_pos_right hcore (by positivity)
        _ = _ := by
            linear_combination -((m !) ^ (2 * (m * (m + 2))) * (m + 1) ^ (m * (m + 1)) * h3) -
              (m + 2) ^ (m * (m + 1) * (2 * m + 5)) * (m + 1) ^ (m * (m + 1)) * h4

private theorem log_selfDivFactorialRoot_eq {n : ℕ} (hn : 2 ≤ n) :
    Real.log (selfDivFactorialRoot n) = Real.log n - Real.log (Real.Gamma n) / ((n : ℝ) - 1) := by
  rw [selfDivFactorialRoot_of_two_le hn]
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hfac_pos : (0 : ℝ) < ((n - 1)! : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
  have hGamma : Real.Gamma n = ((n - 1)! : ℝ) := by
    rw [show (n : ℝ) = ((n - 1 : ℕ) : ℝ) + 1 by
      have : n = (n - 1) + 1 := by omega
      conv_lhs => rw [this]
      push_cast; ring, Real.Gamma_nat_eq_factorial]
  rw [Real.log_div hn_pos.ne' (Real.rpow_pos_of_pos hfac_pos _).ne',
    Real.log_rpow hfac_pos, hGamma]; ring

private theorem log_Gamma_gt_stirling_plus {x : ℝ} (hx : 25 ≤ x) :
    (x - 1 / 2) * Real.log x - x + 0.82 < Real.log (Real.Gamma x) := by
  have h2pi : (0.89 : ℝ) < Real.log (2 * Real.pi) / 2 := by
    have hlog6 : (1.79 : ℝ) < Real.log 6 := by
      rw [show (6 : ℝ) = 2 * 3 by norm_num, Real.log_mul two_ne_zero three_ne_zero]
      linarith [Real.log_two_gt_d9, Real.log_three_gt_d9]
    linarith [Real.log_lt_log (by norm_num) (by linarith [Real.pi_gt_d2] : (6 : ℝ) < 2 * Real.pi)]
  exact log_Gamma_gt_stirling_offset (c := 25) (b := 0.82)
    (by norm_num) hx (by linarith [h2pi])

private theorem strictMonoOn_phi_diff :
    StrictMonoOn
      (fun t : ℝ ↦
        (Real.log t - Real.log (Real.Gamma t) / (t - 1)) -
          (Real.log (t + 1) - Real.log (Real.Gamma (t + 1)) / t))
      (Ici (25 : ℝ)) := by
  have hf_hasDeriv {t : ℝ} (ht : 1 < t) :
      HasDerivAt (fun u : ℝ ↦ Real.log u - Real.log (Real.Gamma u) / (u - 1))
        (1 / t - (deriv Real.Gamma t / Real.Gamma t) / (t - 1) +
          Real.log (Real.Gamma t) / (t - 1) ^ 2) t := by
    have ht_pos : 0 < t := zero_lt_one.trans ht
    have ht1 : t - 1 ≠ 0 := by linarith
    have hlogG : HasDerivAt (Real.log ∘ Real.Gamma) (deriv Real.Gamma t / Real.Gamma t) t := by
      have hd := (differentiableAt_log_Gamma_of_pos ht_pos).hasDerivAt
      rwa [Function.comp_def, deriv.log (differentiableAt_real_Gamma_of_pos ht_pos)
        (Real.Gamma_pos_of_pos ht_pos).ne'] at hd
    refine ((Real.hasDerivAt_log ht_pos.ne').sub
      (hlogG.div ((hasDerivAt_id' t).sub_const (1 : ℝ)) ht1)).congr_deriv ?_
    dsimp; field_simp [ht_pos.ne', ht1]; ring
  have hg_hasDeriv {t : ℝ} (ht : 1 < t) :
      HasDerivAt
        (fun u : ℝ ↦
          (Real.log u - Real.log (Real.Gamma u) / (u - 1)) -
            (Real.log (u + 1) - Real.log (Real.Gamma (u + 1)) / u))
        (1 / (t * (t + 1)) + Real.log (Real.Gamma t) * ((2 * t - 1) / (t ^ 2 * (t - 1) ^ 2)) -
          (deriv Real.Gamma t / Real.Gamma t) * (1 / (t * (t - 1))) -
          Real.log t / t ^ 2 + 1 / t ^ 2) t := by
    have ht_pos : 0 < t := zero_lt_one.trans ht
    have ht1_pos : 0 < t + 1 := by linarith
    have ht_sub : t - 1 ≠ 0 := by linarith
    have hd1 := hf_hasDeriv ht
    have hd2 :
        HasDerivAt (fun u : ℝ ↦ Real.log (u + 1) - Real.log (Real.Gamma (u + 1)) / u)
          ((1 / (t + 1) - (deriv Real.Gamma (t + 1) / Real.Gamma (t + 1)) / (t + 1 - 1) +
            Real.log (Real.Gamma (t + 1)) / (t + 1 - 1) ^ 2) * 1) t :=
      ((hf_hasDeriv (by linarith : 1 < t + 1)).comp t
        ((hasDerivAt_id' t).add_const (1 : ℝ))).congr_of_eventuallyEq
          (Eventually.of_forall fun u ↦ by simp [add_sub_cancel_right])
    have hrec_eq : deriv Real.Gamma (t + 1) / Real.Gamma (t + 1) =
        1 / t + deriv Real.Gamma t / Real.Gamma t := by
      have hev : (fun u : ℝ ↦ Real.log (Real.Gamma (u + 1))) =ᶠ[𝓝 t]
          fun u : ℝ ↦ Real.log u + Real.log (Real.Gamma u) := by
        filter_upwards [eventually_gt_nhds ht_pos] with u hu
        rw [Real.Gamma_add_one hu.ne',
          Real.log_mul hu.ne' (Real.Gamma_pos_of_pos hu).ne']
      have hd_lhs : HasDerivAt (fun u : ℝ ↦ Real.log (Real.Gamma (u + 1)))
          (deriv Real.Gamma (t + 1) / Real.Gamma (t + 1)) t := by
        have h := ((differentiableAt_log_Gamma_of_pos ht1_pos).hasDerivAt.comp t
          ((hasDerivAt_id' t).add_const (1 : ℝ)))
        simp only [Function.comp_def] at h
        rw [deriv.log (differentiableAt_real_Gamma_of_pos ht1_pos)
          (Real.Gamma_pos_of_pos ht1_pos).ne', mul_one] at h
        exact h
      have hd_rhs : HasDerivAt (fun u : ℝ ↦ Real.log u + Real.log (Real.Gamma u))
          (1 / t + deriv Real.Gamma t / Real.Gamma t) t := by
        have h2 := (differentiableAt_log_Gamma_of_pos ht_pos).hasDerivAt
        rw [Function.comp_def, deriv.log (differentiableAt_real_Gamma_of_pos ht_pos)
          (Real.Gamma_pos_of_pos ht_pos).ne'] at h2
        convert (Real.hasDerivAt_log ht_pos.ne').add h2 using 1
        simp [one_div]
      exact (hd_lhs.congr_of_eventuallyEq hev.symm).unique hd_rhs
    have hG_add : Real.log (Real.Gamma (t + 1)) = Real.log t + Real.log (Real.Gamma t) := by
      rw [Real.Gamma_add_one ht_pos.ne', Real.log_mul ht_pos.ne' (Real.Gamma_pos_of_pos ht_pos).ne']
    refine (hd1.sub hd2).congr_deriv ?_
    rw [hrec_eq, hG_add, show t + 1 - 1 = t by ring, mul_one]
    field_simp [ht_pos.ne', ht1_pos.ne', ht_sub]; ring
  refine strictMonoOn_of_deriv_pos (convex_Ici (25 : ℝ))
    (fun t ht ↦
      (hg_hasDeriv (by linarith [mem_Ici.mp ht])).differentiableAt.continuousAt.continuousWithinAt)
    fun t ht ↦ ?_
  rw [interior_Ici] at ht
  have ht25 : (25 : ℝ) < t := mem_Ioi.mp ht
  have ht1 : 1 < t := by linarith
  rw [(hg_hasDeriv ht1).deriv]
  have hc1 : 0 < (2 * t - 1) / (t ^ 2 * (t - 1) ^ 2) := by
    have : 0 < 2 * t - 1 := by linarith
    have : 0 < t - 1 := by linarith
    positivity
  have hc2 : 0 < 1 / (t * (t - 1)) := by
    have : 0 < t - 1 := by linarith
    positivity
  have h1 := mul_lt_mul_of_pos_right (log_Gamma_gt_stirling_plus ht25.le) hc1
  have h2 := mul_lt_mul_of_pos_right (logDeriv_Gamma_lt_log (zero_lt_one.trans ht1)) hc2
  have hlogt : 2.77 < Real.log t := by
    have h16 : Real.log (16 : ℝ) < Real.log t := Real.log_lt_log (by norm_num) (by linarith)
    have h2_4 : (16 : ℝ) = (2 : ℝ) ^ (4 : ℕ) := by norm_num
    rw [h2_4, Real.log_pow] at h16
    push_cast at h16; linarith [Real.log_two_gt_d9]
  have hnum_pos : 0 < 2 * t ^ 2 + t - 1 := by nlinarith
  have hden_pos : 0 < 2 * t ^ 2 * (t - 1) ^ 2 * (t + 1) := by
    have : 0 < t - 1 := by linarith
    positivity
  have halg :
      1 / (t * (t + 1)) +
          ((t - 1 / 2) * Real.log t - t + 0.82) * ((2 * t - 1) / (t ^ 2 * (t - 1) ^ 2)) -
          Real.log t * (1 / (t * (t - 1))) - Real.log t / t ^ 2 + 1 / t ^ 2 =
        ((2 * t ^ 2 + t - 1) * (Real.log t + 1.64) - 8 * t ^ 2 + 2 * t + 2) /
          (2 * t ^ 2 * (t - 1) ^ 2 * (t + 1)) := by
    field_simp [hden_pos.ne', (show t ≠ 0 by linarith), (show t - 1 ≠ 0 by linarith),
      (show t + 1 ≠ 0 by linarith)]
    ring
  have hquot_pos :
      0 < ((2 * t ^ 2 + t - 1) * (Real.log t + 1.64) - 8 * t ^ 2 + 2 * t + 2) /
        (2 * t ^ 2 * (t - 1) ^ 2 * (t + 1)) := by
    refine div_pos ?_ hden_pos
    nlinarith
  linarith

/-- Consecutive ratios `f(x + 1) / f(x)` of `selfDivFactorialRoot` are strictly decreasing. -/
theorem strictAnti_ratio_selfDivFactorialRoot :
    StrictAnti fun x : ℕ ↦ selfDivFactorialRoot (x + 1) / selfDivFactorialRoot x := by
  refine strictAnti_nat_of_succ_lt fun x ↦ ?_
  by_cases hx24 : x ≤ 24
  · exact ratio_selfDivFactorialRoot_succ_lt_of_le_24 hx24
  · have hx25 : 25 ≤ x := by omega
    rw [div_lt_div_iff₀ (selfDivFactorialRoot_pos (x + 1)) (selfDivFactorialRoot_pos x),
      ← Real.log_lt_log_iff
        (mul_pos (selfDivFactorialRoot_pos (x + 2)) (selfDivFactorialRoot_pos x))
        (mul_pos (selfDivFactorialRoot_pos (x + 1)) (selfDivFactorialRoot_pos (x + 1))),
      Real.log_mul (selfDivFactorialRoot_pos (x + 2)).ne' (selfDivFactorialRoot_pos x).ne',
      Real.log_mul (selfDivFactorialRoot_pos (x + 1)).ne' (selfDivFactorialRoot_pos (x + 1)).ne',
      log_selfDivFactorialRoot_eq (by omega : 2 ≤ x),
      log_selfDivFactorialRoot_eq (by omega : 2 ≤ x + 1),
      log_selfDivFactorialRoot_eq (by omega : 2 ≤ x + 2)]
    have hstep := strictMonoOn_phi_diff
      (mem_Ici.mpr (by exact_mod_cast hx25 : (25 : ℝ) ≤ x))
      (mem_Ici.mpr (by exact_mod_cast (by omega : 25 ≤ x + 1) : (25 : ℝ) ≤ ((x + 1 : ℕ) : ℝ)))
      (by exact_mod_cast (Nat.lt_succ_self x))
    push_cast at hstep ⊢
    have h1 : (x : ℝ) + 1 - 1 = (x : ℝ) := by ring
    have h3 : (x : ℝ) + 1 + 1 = (x : ℝ) + 2 := by ring
    have h4 : (x : ℝ) + 2 - 1 = (x : ℝ) + 1 := by ring
    rw [h1] at hstep ⊢
    rw [h3] at hstep
    rw [h4]
    linarith

end Papers.arxiv_2105_10710
